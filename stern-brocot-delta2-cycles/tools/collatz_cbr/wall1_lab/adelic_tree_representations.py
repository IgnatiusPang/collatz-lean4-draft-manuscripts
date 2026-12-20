"""Complementary polymorphic `AbstractAdelicTree` representations for Collatz analysis.

Extends `ExactAdelicPrunedTree` (`L <= 16`) with three scalable tree representations:
1. `SymbolicBallotCompletionDAG` (`O(L^2)` compressed prefix/suffix DP DAG, `L <= 2000+`,
   zero quadratic dict copies, full & boundary-excised interior Fourier transforms).
2. `SyracuseRunPairTree` (atomic `(u_j, r_j)` run-pair corridor tree with exact odd-quotient
   transitions, `h_min`, `r_j <= 2` streaks, polynomial-tube pruning, & `#596` cycle stripping).
3. `BidirectionalAdelicMITMTree` (forward strict-ballot tree paired with backward inverse-Collatz
   preimage tree inside `#594`'s tube, computing multi-cut CRT interior locks & null controls).
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import lru_cache, reduce
from itertools import chain, groupby
import math
import random
from typing import Dict, Sequence, Tuple

from .adelic_tree_geometry import AbstractAdelicTree, ExactAdelicPrunedTree, PrunedTreeNode
from .models import ShortcutMap
from .post598_algebra_primitives import RunPairChainExtractor


def ballot_min_m(depth_t: int, a_val: int = 3) -> int:
    """Return smallest `m` with `2^depth_t < a^m` (matching Lean `ballotMinM` for `a = 3`)."""
    if depth_t <= 0:
        return 0
    target = 1 << depth_t

    def _step(cur: Tuple[int, int], _i: int) -> Tuple[int, int]:
        m_v, p_a = cur
        return (m_v, p_a) if target < p_a else (m_v + 1, p_a * a_val)

    return reduce(_step, range(depth_t + 2), (0, 1))[0]


def is_free_depth(depth_t: int, a_val: int = 3) -> bool:
    """Return True iff `2^(depth_t + 1) < a^(ballot_min_m(depth_t, a_val))`."""
    return (1 << (depth_t + 1)) < (a_val ** ballot_min_m(depth_t, a_val))


def forced_ones_step(t_v: int, m_v: int, pow_a: Sequence[int]) -> int:
    """Return forced `1`-steps (`0`, `1`, or `2`) to reach an interior strict-ballot node."""
    if pow_a[m_v] > (1 << (t_v + 1)):
        return 0
    if pow_a[m_v + 1] > (1 << (t_v + 2)):
        return 1
    return 2


def inv_a_pows(a_val: int, mod_val: int, count: int) -> Tuple[int, ...]:
    """Return `(1, a^{-1}, a^{-2}, ..., a^{-count}) mod mod_val` loop-free via `reduce`."""
    inv_a = pow(a_val, -1, mod_val)

    def _step(acc: Tuple[Tuple[int, ...], int], _i: int) -> Tuple[Tuple[int, ...], int]:
        items, cur = acc
        nxt = (cur * inv_a) % mod_val
        return (items + (nxt,), nxt)

    return reduce(_step, range(count), ((1,), 1))[0]


@dataclass(frozen=True)
class BallotDAGLayer:
    """Immutable compressed count layer at depth `depth_t` inside `SymbolicBallotCompletionDAG`."""

    depth_t: int
    m_min: int
    is_free_step: bool
    prefix_counts: Tuple[Tuple[int, int], ...]
    suffix_counts: Tuple[Tuple[int, int], ...]
    boundary_count: int

    def prefix_dict(self) -> Dict[int, int]:
        return dict(self.prefix_counts)

    def suffix_dict(self) -> Dict[int, int]:
        return dict(self.suffix_counts)


@dataclass(frozen=True)
class SymbolicBallotCompletionDAG(AbstractAdelicTree):
    """Exact `O(L^2)` compressed strict-ballot prefix/suffix DP DAG scaling to `L = 2000+`."""

    _horizon_l: int
    _a_val: int
    _c_val: int
    layers: Tuple[BallotDAGLayer, ...]

    @property
    def horizon_l(self) -> int:
        return self._horizon_l

    @property
    def a_val(self) -> int:
        return self._a_val

    @property
    def c_val(self) -> int:
        return self._c_val

    @property
    def leaf_count(self) -> int:
        return sum(map(lambda kv: kv[1], self.layers[self._horizon_l].prefix_counts))

    def node_count_at(self, depth_t: int) -> int:
        eff_t = max(0, min(self._horizon_l, int(depth_t)))
        return len(self.layers[eff_t].prefix_counts)

    def free_depths(self) -> Tuple[int, ...]:
        return tuple(
            map(
                lambda lay: lay.depth_t,
                filter(lambda lay: lay.depth_t >= 1 and lay.is_free_step, self.layers),
            )
        )

    def pruned_depths(self) -> Tuple[int, ...]:
        return tuple(
            map(
                lambda lay: lay.depth_t,
                filter(lambda lay: lay.depth_t >= 1 and not lay.is_free_step, self.layers),
            )
        )

    def prune_events_by_depth(self) -> Tuple[Dict[str, object], ...]:
        def _row(t_idx: int) -> Dict[str, object]:
            cur = self.layers[t_idx]
            nxt = self.layers[t_idx + 1]
            cur_d = cur.prefix_dict()
            n_tot = sum(cur_d.values())
            n_pruned = cur_d.get(nxt.m_min - 1, 0) if not nxt.is_free_step else 0
            return {
                "depth_t": t_idx,
                "next_depth": t_idx + 1,
                "nodes": len(cur_d),
                "total_prefix_words": n_tot,
                "pruned_boundary_words": n_pruned,
                "is_pure_free_step": bool(nxt.is_free_step),
            }

        return tuple(map(_row, range(self._horizon_l)))

    def hamming_slice_counts(self, depth_t: int) -> Dict[int, int]:
        eff_t = max(0, min(self._horizon_l, int(depth_t)))
        return self.layers[eff_t].prefix_dict()

    def prefix_table(self) -> Tuple[Dict[int, int], ...]:
        """Return exact prefix count table `tbl[t][m]` for `0 <= t <= horizon_l`."""
        return tuple(map(lambda lay: lay.prefix_dict(), self.layers))

    def completion_table(self) -> Tuple[Dict[int, int], ...]:
        """Return exact suffix completion table `D_L(t, m)` for `0 <= t <= horizon_l`."""
        return tuple(map(lambda lay: lay.suffix_dict(), self.layers))

    def boundary_slice_fraction(self, depth_t: int | None = None) -> float:
        """Return fraction of surviving words sitting on minimal-`m` boundary `m == m_min(t)`."""
        eff_t = self._horizon_l if depth_t is None else max(0, min(self._horizon_l, int(depth_t)))
        lay = self.layers[eff_t]
        tot = sum(map(lambda kv: kv[1], lay.prefix_counts))
        return (float(lay.boundary_count) / float(tot)) if tot > 0 else 0.0

    def exact_weighted_carry_ratio(self) -> Tuple[int, float]:
        """Return `(ballot_count, exact_E_CL[C_L / a^{m_L}])` in `O(L^2)` with zero dict copies."""
        a_f = float(self._a_val)
        pow_a_f = tuple(map(lambda m_v: a_f ** m_v, range(self._horizon_l + 2)))
        m_mins = tuple(map(lambda lay: lay.m_min, self.layers))

        def _step(
            cur: Dict[int, Tuple[int, float]],
            t_v: int,
        ) -> Dict[int, Tuple[int, float]]:
            p2_step = float(1 << t_v)
            m_lo = m_mins[t_v + 1]

            def _cell(m_v: int) -> Tuple[int, Tuple[int, float]]:
                c0, s0 = cur.get(m_v, (0, 0.0))
                c1, s1 = cur.get(m_v - 1, (0, 0.0))
                step_add = float(c1) * (p2_step / pow_a_f[m_v]) if c1 > 0 else 0.0
                return (m_v, (c0 + c1, s0 + s1 + step_add))

            return dict(map(_cell, range(m_lo, t_v + 2)))

        final_map = reduce(_step, range(self._horizon_l), {0: (1, 0.0)})
        tot_cnt = sum(map(lambda pair: pair[0], final_map.values()))
        tot_carry = sum(map(lambda pair: pair[1], final_map.values()))
        return (int(tot_cnt), float(tot_carry) / float(max(1, tot_cnt)))

    def exact_ballot_fourier(
        self,
        r_val: int,
        exclude_boundary: bool = False,
    ) -> complex:
        """Evaluate exact normalised `nu_L(r)` (or boundary-excised `nu_{L,int}(r)`) in `O(L^2)`."""
        eff_l = self._horizon_l
        a_v = self._a_val
        r_int = int(r_val)
        m_min_l = self.layers[eff_l].m_min
        end_keys = tuple(
            filter(
                lambda m_v: (not exclude_boundary) or (m_v > m_min_l),
                map(lambda kv: kv[0], self.layers[eff_l].prefix_counts),
            )
        )
        end_pref = self.layers[eff_l].prefix_dict()
        denom = float(sum(map(lambda m_v: end_pref[m_v], end_keys))) if exclude_boundary else float(self.leaf_count)
        if denom <= 0.0:
            return 0.0 + 0.0j
        f_init: Dict[int, complex] = dict(
            map(
                lambda kv: (kv[0], (1.0 + 0.0j) if ((not exclude_boundary) or kv[0] > m_min_l) else 0.0j),
                self.layers[eff_l].prefix_counts,
            )
        )
        d_tbl = self.completion_table()

        def _bwd(cur_f: Dict[int, complex], t_v: int) -> Dict[int, complex]:
            n_rem = eff_l - t_v
            mod_val = 1 << n_rem
            inv_ap = inv_a_pows(a_v, mod_val, t_v + 2)
            two_pi = -2j * math.pi / float(mod_val)
            d_nxt = d_tbl[t_v + 1]

            def _node(m_v: int) -> Tuple[int, complex]:
                val = 0.0 + 0.0j
                if m_v in d_nxt:
                    val += cur_f.get(m_v, 0.0j)
                if (m_v + 1) in d_nxt:
                    u_v = (r_int * inv_ap[m_v + 1]) % mod_val
                    val += cmath.exp(two_pi * float(u_v)) * cur_f.get(m_v + 1, 0.0j)
                return (m_v, val)

            return dict(map(_node, d_tbl[t_v].keys()))

        # Note: forward-weighted sum divided by `denom` avoids per-node division rounding.
        def _bwd_scaled(cur_f: Dict[int, complex], t_v: int) -> Dict[int, complex]:
            n_rem = eff_l - t_v
            mod_val = 1 << n_rem
            inv_ap = inv_a_pows(a_v, mod_val, t_v + 2)
            two_pi = -2j * math.pi / float(mod_val)
            d_cur = d_tbl[t_v]
            d_nxt = d_tbl[t_v + 1]
            if not exclude_boundary:
                def _node_n(mc: Tuple[int, int]) -> Tuple[int, complex]:
                    m_v, cnt = mc
                    val = 0.0 + 0.0j
                    if m_v in d_nxt:
                        val += (float(d_nxt[m_v]) / float(cnt)) * cur_f[m_v]
                    if (m_v + 1) in d_nxt:
                        u_v = (r_int * inv_ap[m_v + 1]) % mod_val
                        val += (float(d_nxt[m_v + 1]) / float(cnt)) * cmath.exp(two_pi * float(u_v)) * cur_f[m_v + 1]
                    return (m_v, val)

                return dict(map(_node_n, d_cur.items()))
            return _bwd(cur_f, t_v)

        if not exclude_boundary:
            return reduce(_bwd_scaled, range(eff_l - 1, -1, -1), f_init)[0]
        # Exact integer-weighted backward recurrence for boundary-excised interior subset.
        tot_sum = reduce(_bwd, range(eff_l - 1, -1, -1), f_init)[0]
        return tot_sum / denom

    def eval_adaptive_u2(
        self,
        r_odd: int,
        l_eff: int | None = None,
        t_stop: int | None = None,
    ) -> float:
        """Evaluate `#603`/`#604` truncated adaptive supermartingale `ballotAdaptU2Stop` at root."""
        h_len = self._horizon_l
        eff_l = h_len if l_eff is None else int(l_eff)
        eff_stop = h_len if t_stop is None else int(t_stop)
        d_tbl = self.completion_table()
        pow_a = tuple(map(lambda k_v: self._a_val ** k_v, range(h_len + 5)))
        v_end = dict(map(lambda m_v: (m_v, 1.0), d_tbl[h_len].keys()))

        def _step(
            v_tail: Tuple[Dict[int, float], ...],
            t_v: int,
        ) -> Tuple[Dict[int, float], ...]:
            def _node(mc: Tuple[int, int]) -> Tuple[int, float]:
                m_v, cnt = mc
                if (t_v + 16 > eff_stop) or (eff_stop > eff_l) or (eff_l > h_len):
                    return (m_v, 1.0)
                b_val = forced_ones_step(t_v, m_v, pow_a)
                t1, m1 = t_v + b_val, m_v + b_val
                t2 = t1 + 2
                d00 = d_tbl[t2].get(m1, 0)
                d01 = d_tbl[t2].get(m1 + 1, 0)
                d11 = d_tbl[t2].get(m1 + 2, 0)
                n_eff = eff_l - t1
                mod_eff = 1 << n_eff
                u_v = (int(r_odd) * pow(self._a_val, -(m1 + 1), mod_eff)) % mod_eff
                c_val = abs(math.cos(math.pi * float(u_v) / float(mod_eff)))
                v_t2 = v_tail[t2 - t_v - 1]
                v0 = v_t2.get(m1, 0.0) if pow_a[m1] > (1 << t2) else 0.0
                val = (
                    float(d00) * v0
                    + 2.0 * float(d01) * c_val * v_t2[m1 + 1]
                    + float(d11) * v_t2[m1 + 2]
                ) / float(cnt)
                return (m_v, val)

            return (dict(map(_node, d_tbl[t_v].items())),) + v_tail

        return float(reduce(_step, range(h_len - 1, -1, -1), (v_end,))[0][0])

    @classmethod
    def build(
        cls,
        horizon_l: int,
        a_val: int = 3,
        c_val: int = 1,
    ) -> SymbolicBallotCompletionDAG:
        """Build or retrieve a memoised `O(L^2)` compressed strict-ballot DAG."""
        eff_l = max(1, int(horizon_l))
        return _build_dag_cached(eff_l, int(a_val), int(c_val))

    @classmethod
    def clear_cache(cls) -> None:
        """Clear the memoised `SymbolicBallotCompletionDAG` cache."""
        _build_dag_cached.cache_clear()

    @classmethod
    def cache_info(cls) -> object:
        """Return `functools._CacheInfo` for `SymbolicBallotCompletionDAG`."""
        return _build_dag_cached.cache_info()

    @classmethod
    def build_stratified(
        cls,
        horizon_l: int,
        a_val: int = 3,
        c_val: int = 1,
        max_00_count: int | None = None,
        max_zero_run_len: int | None = None,
    ) -> object:
        """Build a memoised `StratifiedBallotDAG` for Sub-wall A traversal."""
        from .adelic_tree_subwall_adapters import StratifiedBallotDAG

        return StratifiedBallotDAG.build(
            horizon_l=horizon_l,
            a_val=a_val,
            c_val=c_val,
            max_00_count=max_00_count,
            max_zero_run_len=max_zero_run_len,
        )


@lru_cache(maxsize=64)
def _build_dag_cached(
    eff_l: int,
    a_i: int,
    c_i: int,
) -> SymbolicBallotCompletionDAG:
    """Cached pure-functional builder for `SymbolicBallotCompletionDAG`."""
    m_mins = (0,) + tuple(map(lambda t_v: ballot_min_m(t_v, a_i), range(1, eff_l + 1)))

    def _fwd(acc: Tuple[Dict[int, int], ...], t_v: int) -> Tuple[Dict[int, int], ...]:
        prev = acc[-1]
        m_lo = m_mins[t_v + 1]
        cur = dict(map(lambda m_v: (m_v, prev.get(m_v, 0) + prev.get(m_v - 1, 0)), range(m_lo, t_v + 2)))
        return acc + (cur,)

    pref_tables = reduce(_fwd, range(eff_l), ({0: 1},))
    d_end = dict(map(lambda m_v: (m_v, 1), range(m_mins[eff_l], eff_l + 1)))

    def _bwd(acc: Tuple[Dict[int, int], ...], t_v: int) -> Tuple[Dict[int, int], ...]:
        nxt = acc[0]
        cur = dict(map(lambda m_v: (m_v, nxt.get(m_v, 0) + nxt.get(m_v + 1, 0)), range(m_mins[t_v], t_v + 1)))
        return (cur,) + acc

    suf_tables = reduce(_bwd, range(eff_l - 1, -1, -1), (d_end,))

    def _mk_layer(t_v: int) -> BallotDAGLayer:
        p_map = pref_tables[t_v]
        s_map = suf_tables[t_v]
        m_lo = m_mins[t_v]
        free_flag = (m_lo == m_mins[t_v - 1]) if t_v >= 1 else True
        return BallotDAGLayer(
            depth_t=t_v,
            m_min=m_lo,
            is_free_step=free_flag,
            prefix_counts=tuple(sorted(p_map.items())),
            suffix_counts=tuple(sorted(s_map.items())),
            boundary_count=int(p_map.get(m_lo, 0)),
        )

    layers = tuple(map(_mk_layer, range(eff_l + 1)))
    return SymbolicBallotCompletionDAG(_horizon_l=eff_l, _a_val=a_i, _c_val=c_i, layers=layers)


@dataclass(frozen=True)
class RunPairTreeNode:
    """One atomic run-pair beam leaf tracking exact quotient transitions & `#596` aperiodicity."""

    z_address: int
    x_state: int
    depth_t: int
    odd_steps_m: int
    word_bits: Tuple[int, ...]
    is_aperiodic: bool
    h_min: int
    r_le2_fraction: float
    num_pairs: int
    max_r_le2_streak: int

    def affine_monoid_word(self, a_val: int = 3, c_val: int = 1) -> Tuple[Tuple[int, int, int], ...]:
        """Return tuple of `2 x 2` upper-triangular affine matrices `(a^{u_j}, c*(2^{r_j} - 1), 2^{r_j + u_{j+1}})`."""
        orb = ShortcutMap(a_val, c_val).orbit(self.z_address, self.depth_t)
        chain_obj = RunPairChainExtractor.extract(orb)
        return tuple(
            map(
                lambda jr: (a_val ** chain_obj.u_vals[jr[0]], c_val * ((1 << jr[1]) - 1), 1 << (jr[1] + chain_obj.u_vals[jr[0] + 1])),
                enumerate(chain_obj.r_vals),
            )
        )


@dataclass(frozen=True)
class SyracuseRunPairTree(AbstractAdelicTree):
    """Pure-functional beam-walk corridor tree compressing orbits into atomic `(u_j, r_j)` edges."""

    _horizon_l: int
    _a_val: int
    _c_val: int
    beam_width: int
    aperiodic_only: bool
    leaves: Tuple[RunPairTreeNode, ...]
    level_counts: Tuple[int, ...]
    free_step_flags: Tuple[bool, ...]

    @property
    def horizon_l(self) -> int:
        return self._horizon_l

    @property
    def a_val(self) -> int:
        return self._a_val

    @property
    def c_val(self) -> int:
        return self._c_val

    @property
    def leaf_count(self) -> int:
        return len(self.leaves)

    @property
    def min_aperiodic_z(self) -> int:
        aper = tuple(filter(lambda n: n.is_aperiodic, self.leaves))
        return min(map(lambda n: n.z_address, aper)) if aper else 0

    def node_count_at(self, depth_t: int) -> int:
        eff_t = max(0, min(self._horizon_l, int(depth_t)))
        return self.level_counts[eff_t] if eff_t < len(self.level_counts) else 0

    def free_depths(self) -> Tuple[int, ...]:
        return tuple(
            map(lambda tf: tf[0] + 1, filter(lambda tf: tf[1], enumerate(self.free_step_flags)))
        )

    def pruned_depths(self) -> Tuple[int, ...]:
        return tuple(
            map(lambda tf: tf[0] + 1, filter(lambda tf: not tf[1], enumerate(self.free_step_flags)))
        )

    def prune_events_by_depth(self) -> Tuple[Dict[str, object], ...]:
        return tuple(
            map(
                lambda t_i: {
                    "depth_t": t_i,
                    "next_depth": t_i + 1,
                    "nodes": self.level_counts[t_i],
                    "next_nodes": self.level_counts[t_i + 1],
                    "is_pure_free_step": bool(self.free_step_flags[t_i]),
                },
                range(min(self._horizon_l, len(self.free_step_flags))),
            )
        )

    def hamming_slice_counts(self, depth_t: int) -> Dict[int, int]:
        _ = depth_t
        ms = sorted(map(lambda n: n.odd_steps_m, self.leaves))
        return dict(map(lambda kg: (kg[0], len(tuple(kg[1]))), groupby(ms)))

    def global_carry_geometry(self, max_leaves: int = 16) -> object:
        """Analyse simultaneous base-2/base-3 carries and global `+1`/`-1` LLL shift norms."""
        from .adelic_tree_subwall_adapters import GlobalCarryGeometryAdapter

        return GlobalCarryGeometryAdapter.analyse_tree(self, max_leaves=max_leaves)

    @classmethod
    def build_corridor(
        cls,
        horizon_l: int,
        a_val: int = 3,
        c_val: int = 1,
        beam_width: int = 64,
        aperiodic_only: bool = True,
    ) -> SyracuseRunPairTree:
        """Beam-walk low-`z` strict-ballot survivors up to `horizon_l` (pure functional)."""
        eff_l = max(12, int(horizon_l))
        eff_beam = max(8, int(beam_width))
        a_i, c_i = int(a_val), int(c_val)
        sm = ShortcutMap(a_i, c_i)

        def _is_aper(z_v: int, depth_v: int) -> bool:
            if z_v <= 0:
                return False
            orb = sm.orbit(z_v, depth_v)
            return len(set(orb.states)) == len(orb.states)

        def _expand_beam(
            state: Tuple[Tuple[Tuple[int, int, int, int], ...], Tuple[int, ...], Tuple[bool, ...]],
            t_idx: int,
        ) -> Tuple[Tuple[Tuple[int, int, int, int], ...], Tuple[int, ...], Tuple[bool, ...]]:
            beam, counts, flags = state
            nxt_t = t_idx + 1
            p2_step = 1 << t_idx
            p2_nxt = 1 << nxt_t

            def _children(item: Tuple[int, int, int, int]) -> Tuple[Tuple[int, int, int, int], ...]:
                z_v, x_v, m_v, _flag = item
                b0 = x_v & 1
                m0 = m_v + b0
                x0_n = ((a_i * x_v + c_i) >> 1) if b0 else (x_v >> 1)
                x1_in = x_v + (a_i ** m_v)
                b1 = x1_in & 1
                m1 = m_v + b1
                x1_n = ((a_i * x1_in + c_i) >> 1) if b1 else (x1_in >> 1)
                out0 = ((z_v, x0_n, m0, 0),) if (a_i ** m0) > p2_nxt else ()
                out1 = ((z_v | p2_step, x1_n, m1, 0),) if (a_i ** m1) > p2_nxt else ()
                return out0 + out1

            raw = tuple(chain.from_iterable(map(_children, beam)))
            is_free = len(raw) == 2 * len(beam) and len(beam) > 0
            # Keep smallest positive z addresses; filter cycles once horizon is deep enough.
            pos_raw = tuple(sorted(filter(lambda it: it[0] > 0, raw), key=lambda it: it[0]))
            if aperiodic_only and nxt_t >= 10:
                filt = tuple(filter(lambda it: _is_aper(it[0], nxt_t), pos_raw[: eff_beam * 3]))
                chosen = (filt if filt else pos_raw)[:eff_beam]
            else:
                chosen = pos_raw[:eff_beam]
            return (chosen, counts + (len(chosen),), flags + (is_free,))

        init_beam: Tuple[Tuple[int, int, int, int], ...] = ((0, 0, 0, 0),)
        final_beam, counts, flags = reduce(_expand_beam, range(eff_l), (init_beam, (1,), ()))

        def _build_node(item: Tuple[int, int, int, int]) -> RunPairTreeNode:
            z_v, x_v, m_v, _f = item
            orb = sm.orbit(z_v, eff_l)
            bits = tuple(map(orb.word.bit, range(orb.word.length)))
            aper = len(set(orb.states)) == len(orb.states)
            chain_obj = RunPairChainExtractor.extract(orb)
            le2_flags = tuple(map(lambda r_v: 1 if r_v <= 2 else 0, chain_obj.r_vals))
            max_strk = max(
                map(
                    lambda kg: len(tuple(kg[1])) if kg[0] == 1 else 0,
                    groupby(le2_flags),
                ),
                default=0,
            )
            return RunPairTreeNode(
                z_address=z_v,
                x_state=x_v,
                depth_t=eff_l,
                odd_steps_m=m_v,
                word_bits=bits,
                is_aperiodic=aper,
                h_min=chain_obj.h_min,
                r_le2_fraction=round(chain_obj.atomic_r_le2_fraction, 6),
                num_pairs=chain_obj.num_pairs,
                max_r_le2_streak=int(max_strk),
            )

        nodes = tuple(map(_build_node, final_beam))
        return cls(
            _horizon_l=eff_l,
            _a_val=a_i,
            _c_val=c_i,
            beam_width=eff_beam,
            aperiodic_only=bool(aperiodic_only),
            leaves=nodes,
            level_counts=counts,
            free_step_flags=flags,
        )


@dataclass(frozen=True)
class BackwardPreimageNode:
    """Single vertex in the backward inverse-Collatz preimage tree."""

    depth_from_end: int
    y_state: int
    ones_suffix: int


@dataclass(frozen=True)
class MITMLockMatch:
    """Interior cut lock summary comparing `r_3(w_{<=t}) = x_t = r_2(w_{>t})` vs. random odd null."""

    cut_depth_t: int
    forward_nodes: int
    backward_nodes: int
    exact_intersection_count: int
    branching_product: int
    random_expected_collisions: float


@dataclass(frozen=True)
class BidirectionalAdelicMITMTree(AbstractAdelicTree):
    """Forward strict-ballot tree paired with a backward inverse-Collatz preimage tree."""

    forward_tree: ExactAdelicPrunedTree
    backward_levels: Tuple[Tuple[BackwardPreimageNode, ...], ...]
    target_y_max: int

    @property
    def horizon_l(self) -> int:
        return self.forward_tree.horizon_l

    @property
    def a_val(self) -> int:
        return self.forward_tree.a_val

    @property
    def c_val(self) -> int:
        return self.forward_tree.c_val

    @property
    def leaf_count(self) -> int:
        return self.forward_tree.leaf_count

    def node_count_at(self, depth_t: int) -> int:
        return self.forward_tree.node_count_at(depth_t)

    def free_depths(self) -> Tuple[int, ...]:
        return self.forward_tree.free_depths()

    def pruned_depths(self) -> Tuple[int, ...]:
        return self.forward_tree.pruned_depths()

    def prune_events_by_depth(self) -> Tuple[Dict[str, object], ...]:
        return self.forward_tree.prune_events_by_depth()

    def hamming_slice_counts(self, depth_t: int) -> Dict[int, int]:
        return self.forward_tree.hamming_slice_counts(depth_t)

    def mitm_interior_locks(
        self,
        cut_depths: Tuple[int, ...] | None = None,
        seed: int = 42,
    ) -> Tuple[MITMLockMatch, ...]:
        """Measure exact forward-backward interior intersection vs. matched random odd null."""
        eff_l = self.horizon_l
        cuts = (
            cut_depths
            if cut_depths is not None
            else tuple(sorted(set((max(2, eff_l // 3), max(2, eff_l // 2), max(2, (2 * eff_l) // 3)))))
        )

        def _audit_cut(t_cut: int) -> MITMLockMatch:
            eff_t = max(1, min(eff_l - 1, int(t_cut)))
            fwd = self.forward_tree.levels[eff_t]
            bwd_idx = eff_l - eff_t
            bwd = self.backward_levels[bwd_idx] if bwd_idx < len(self.backward_levels) else ()
            fwd_x = set(map(lambda n: n.coord.x_state, fwd))
            bwd_y = set(map(lambda n: n.y_state, bwd))
            inter = len(fwd_x.intersection(bwd_y))
            max_dom = max(1, self.target_y_max, max(fwd_x) if fwd_x else 1)
            n_f, n_b = len(fwd_x), len(bwd_y)
            exp_rnd = (float(n_f) * float(n_b)) / float(max(1, max_dom))
            return MITMLockMatch(
                cut_depth_t=eff_t,
                forward_nodes=len(fwd),
                backward_nodes=len(bwd),
                exact_intersection_count=inter,
                branching_product=len(fwd) * len(bwd),
                random_expected_collisions=round(exp_rnd, 4),
            )

        return tuple(map(_audit_cut, cuts))

    @classmethod
    def build(
        cls,
        horizon_l: int,
        a_val: int = 3,
        c_val: int = 1,
        target_y_max: int = 64,
        max_bwd_per_level: int = 256,
    ) -> BidirectionalAdelicMITMTree:
        """Build paired forward strict-ballot tree & backward inverse-Collatz preimage tree."""
        fwd_tree = ExactAdelicPrunedTree.build(horizon_l, a_val, c_val)
        eff_l = fwd_tree.horizon_l
        a_i, c_i = int(a_val), int(c_val)
        cap_y = max(4, int(target_y_max))
        # Seed backward tree from surviving forward leaf states inside [1, target_y_max] (or odd grid).
        leaf_ys = tuple(
            sorted(set(filter(lambda y: 0 < y <= cap_y, map(lambda n: n.coord.x_state, fwd_tree.leaves))))
        )
        seed_ys = leaf_ys if leaf_ys else tuple(range(1, min(cap_y + 1, 33), 2))
        lvl0 = tuple(map(lambda y: BackwardPreimageNode(0, y, 0), seed_ys[:max_bwd_per_level]))

        def _bwd_step(
            acc: Tuple[Tuple[BackwardPreimageNode, ...], ...],
            step_i: int,
        ) -> Tuple[Tuple[BackwardPreimageNode, ...], ...]:
            cur = acc[-1]
            nxt_d = step_i + 1

            def _preimages(node: BackwardPreimageNode) -> Tuple[BackwardPreimageNode, ...]:
                y_cur = node.y_state
                ev_pre = (BackwardPreimageNode(nxt_d, 2 * y_cur, node.ones_suffix),)
                num = 2 * y_cur - c_i
                odd_pre: Tuple[BackwardPreimageNode, ...] = ()
                if num > 0 and (num % a_i == 0):
                    cand = num // a_i
                    if cand > 0 and (cand & 1) == 1:
                        odd_pre = (BackwardPreimageNode(nxt_d, cand, node.ones_suffix + 1),)
                return ev_pre + odd_pre

            raw = tuple(chain.from_iterable(map(_preimages, cur)))
            uniq_sorted = tuple(
                sorted(
                    dict(map(lambda nd: ((nd.y_state, nd.ones_suffix), nd), raw)).values(),
                    key=lambda nd: (nd.y_state, nd.ones_suffix),
                )
            )
            return acc + (uniq_sorted[:max_bwd_per_level],)

        bwd_levels = reduce(_bwd_step, range(eff_l), (lvl0,))
        return cls(forward_tree=fwd_tree, backward_levels=bwd_levels, target_y_max=cap_y)


__all__ = [
    "BackwardPreimageNode",
    "BallotDAGLayer",
    "BidirectionalAdelicMITMTree",
    "MITMLockMatch",
    "RunPairTreeNode",
    "SymbolicBallotCompletionDAG",
    "SyracuseRunPairTree",
    "ballot_min_m",
    "forced_ones_step",
    "inv_a_pows",
    "is_free_depth",
]

# APAF Bioinformatics | adelic_tree_representations.py | Approved | 2026-12-21
