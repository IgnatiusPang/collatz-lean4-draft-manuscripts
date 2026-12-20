"""Sub-wall A, B, and C adapters extending `AbstractAdelicTree` without duplicating DP code.

Provides three focused, zero-loop OOP adapters:
1. Sub-wall A (`StratifiedBallotDAG`): memoised exact DP stratified by `(m_ones, consec_zeros, k_00)`
   with optional `max_00_count` and `max_zero_run_len` caps plus exact stratified Fourier sums.
2. Sub-wall B (`SignedRayExtractor`): exact signed `(Re, Im)` composite-ray profiles along
   `r = a * 3^v mod 2^L` for `+1`, `-1`, and `1^K`-excised trees without collapsing to `|.|`.
3. Sub-wall C (`GlobalCarryGeometryAdapter`): simultaneous base-2/base-3 carry traces and exact
   `3 x 3` inhomogeneous LLL shift-lattice comparison (`+1` vs `-1`) on `SyracuseRunPairTree`.
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import lru_cache, reduce
from itertools import chain, groupby
import math
from typing import Dict, Sequence, Tuple

from .adelic_tree_geometry import AbstractAdelicTree, ExactAdelicPrunedTree, PrunedTreeNode
from .adelic_tree_representations import SyracuseRunPairTree, ballot_min_m, inv_a_pows
from .domain_base import word_c_from_bits
from .math_primitives import Base3BitOps
from .models import ShortcutMap
from .probes import lll_reduce

StratState = Tuple[int, int, int]


def _sum_counts_by_key(pairs: Sequence[Tuple[StratState, int]]) -> Dict[StratState, int]:
    """Aggregate `(state, count)` pairs functionally using `sorted` + `groupby`."""
    sorted_pairs = sorted(pairs, key=lambda kv: kv[0])
    return dict(
        map(
            lambda kg: (kg[0], sum(map(lambda item: item[1], kg[1]))),
            groupby(sorted_pairs, key=lambda kv: kv[0]),
        )
    )


def _step_zero_state(
    st: StratState,
    max_00_count: int | None,
    max_zero_run_len: int | None,
    track_k00: bool,
) -> StratState | None:
    """Return successor state after appending bit `0`, or `None` if forbidden by caps."""
    m_v, z_run, k00 = st
    nxt_z = (z_run + 1) if max_zero_run_len is not None else min(3, z_run + 1)
    if max_zero_run_len is not None and nxt_z > max_zero_run_len:
        return None
    add_00 = 1 if z_run >= 1 else 0
    nxt_00 = (k00 + add_00) if track_k00 else 0
    if max_00_count is not None and nxt_00 > max_00_count:
        return None
    return (m_v, nxt_z, nxt_00)


def _runlength_edge_w0(
    z_run: int,
    h_above: int,
    z2: float,
    z3: float,
    z4: float,
    height_layer_h: int | None,
) -> float:
    """Return edge weight for appending bit `0` from state `(h_above, z_run)`."""
    if z_run == 0 or (height_layer_h is not None and h_above > height_layer_h):
        return 1.0
    if z_run == 1:
        return float(z2)
    return float(z3) if z_run == 2 else float(z4)


def _rl_step_zero(
    m_v: int,
    z_run: int,
    m_lo_cur: int,
    m_lo_nxt: int,
    z_cap: int | None,
    z2: float,
    z3: float,
    z4: float,
    height_layer_h: int | None,
) -> Tuple[int, int, float] | None:
    """Return `(m_dst, z_dst, edge_w)` for appending `0` in 4-state DP, or `None`."""
    if m_v < m_lo_nxt:
        return None
    nxt_z = (z_run + 1) if z_cap is not None else min(3, z_run + 1)
    if z_cap is not None and nxt_z > z_cap:
        return None
    w0 = _runlength_edge_w0(z_run, m_v - m_lo_cur, z2, z3, z4, height_layer_h)
    return (m_v, min(3, nxt_z), w0) if w0 > 0.0 else None


def _build_rl4_backward_tables(
    eff_l: int,
    m_mins: Tuple[int, ...],
    z_cap: int | None,
    z2: float,
    z3: float,
    z4: float,
    y_tilt: float,
    height_layer_h: int | None,
    pref_keys: Tuple[Tuple[Tuple[int, int], ...], ...],
) -> Tuple[Tuple[Dict[Tuple[int, int], float], ...], Tuple[float, ...]]:
    """Build per-layer max-normalised backward weight tables `W_norm[t]` and `log_scale[t]`."""
    end_w = dict(map(lambda ms: (ms, 1.0), pref_keys[eff_l]))

    def _bwd(
        acc: Tuple[Tuple[Dict[Tuple[int, int], float], ...], Tuple[float, ...]],
        t_v: int,
    ) -> Tuple[Tuple[Dict[Tuple[int, int], float], ...], Tuple[float, ...]]:
        w_tail, ls_tail = acc
        w_nxt = w_tail[0]
        m_lo_cur, m_lo_nxt = m_mins[t_v], m_mins[t_v + 1]

        def _raw(ms: Tuple[int, int]) -> Tuple[Tuple[int, int], float]:
            m_v, z_run = ms
            tot = 0.0
            s0 = _rl_step_zero(m_v, z_run, m_lo_cur, m_lo_nxt, z_cap, z2, z3, z4, height_layer_h)
            if s0 is not None:
                tot += s0[2] * w_nxt.get((s0[0], s0[1]), 0.0)
            if (m_v + 1) >= m_lo_nxt and y_tilt > 0.0:
                tot += y_tilt * w_nxt.get((m_v + 1, 0), 0.0)
            return (ms, tot)

        raw_items = tuple(map(_raw, pref_keys[t_v]))
        mx = max(map(lambda kv: kv[1], raw_items), default=0.0)
        if mx > 0.0:
            inv_mx = 1.0 / mx
            norm_d = dict(map(lambda kv: (kv[0], kv[1] * inv_mx), raw_items))
            return ((norm_d,) + w_tail, (ls_tail[0] + math.log(mx),) + ls_tail)
        return ((dict(raw_items),) + w_tail, (ls_tail[0],) + ls_tail)

    return reduce(_bwd, range(eff_l - 1, -1, -1), ((end_w,), (0.0,)))


@dataclass(frozen=True)
class StratifiedBallotLayer:
    """Immutable compressed count layer at `depth_t` inside `StratifiedBallotDAG`."""

    depth_t: int
    m_min: int
    is_free_step: bool
    state_counts: Tuple[Tuple[StratState, int], ...]
    suffix_counts: Tuple[Tuple[StratState, int], ...]
    boundary_count: int

    def prefix_dict(self) -> Dict[StratState, int]:
        return dict(self.state_counts)

    def suffix_dict(self) -> Dict[StratState, int]:
        return dict(self.suffix_counts)


@lru_cache(maxsize=64)
def _build_stratified_dag_cached(
    eff_l: int,
    a_i: int,
    c_i: int,
    max_00_count: int | None,
    max_zero_run_len: int | None,
) -> StratifiedBallotDAG:
    """Cached exact DP builder for `StratifiedBallotDAG`."""
    track_k00 = (max_00_count is not None) or (eff_l <= 60)
    m_mins = (0,) + tuple(map(lambda t_v: ballot_min_m(t_v, a_i), range(1, eff_l + 1)))

    def _expand_state(
        item: Tuple[StratState, int],
        m_lo: int,
    ) -> Tuple[Tuple[StratState, int], ...]:
        st, cnt = item
        m_v, _z_run, k00 = st
        out0: Tuple[Tuple[StratState, int], ...] = ()
        if m_v >= m_lo:
            nxt0 = _step_zero_state(st, max_00_count, max_zero_run_len, track_k00)
            if nxt0 is not None:
                out0 = ((nxt0, cnt),)
        nxt1: StratState = (m_v + 1, 0, k00)
        out1: Tuple[Tuple[StratState, int], ...] = ((nxt1, cnt),) if (m_v + 1) >= m_lo else ()
        return out0 + out1

    def _fwd(
        acc: Tuple[Dict[StratState, int], ...],
        t_v: int,
    ) -> Tuple[Dict[StratState, int], ...]:
        prev = acc[-1]
        m_lo = m_mins[t_v + 1]
        emitted = tuple(chain.from_iterable(map(lambda kv: _expand_state(kv, m_lo), prev.items())))
        return acc + (_sum_counts_by_key(emitted),)

    pref_tables = reduce(_fwd, range(eff_l), ({(0, 0, 0): 1},))
    d_end = dict(map(lambda st: (st, 1), pref_tables[eff_l].keys()))

    def _bwd(
        acc: Tuple[Dict[StratState, int], ...],
        t_v: int,
    ) -> Tuple[Dict[StratState, int], ...]:
        nxt = acc[0]
        m_lo = m_mins[t_v + 1]

        def _suf_val(st: StratState) -> Tuple[StratState, int]:
            m_v, _z_run, k00 = st
            c0 = 0
            if m_v >= m_lo:
                nxt0 = _step_zero_state(st, max_00_count, max_zero_run_len, track_k00)
                if nxt0 is not None:
                    c0 = nxt.get(nxt0, 0)
            c1 = nxt.get((m_v + 1, 0, k00), 0) if (m_v + 1) >= m_lo else 0
            return (st, c0 + c1)

        cur_d = dict(map(_suf_val, pref_tables[t_v].keys()))
        return (cur_d,) + acc

    suf_tables = reduce(_bwd, range(eff_l - 1, -1, -1), (d_end,))

    def _mk_layer(t_v: int) -> StratifiedBallotLayer:
        p_map, s_map, m_lo = pref_tables[t_v], suf_tables[t_v], m_mins[t_v]
        bd_cnt = sum(map(lambda kv: kv[1] if kv[0][0] == m_lo else 0, p_map.items()))
        free_flag = (m_lo == m_mins[t_v - 1]) if t_v >= 1 else True
        return StratifiedBallotLayer(depth_t=t_v, m_min=m_lo, is_free_step=free_flag, state_counts=tuple(sorted(p_map.items())), suffix_counts=tuple(sorted(s_map.items())), boundary_count=int(bd_cnt))

    return StratifiedBallotDAG(_horizon_l=eff_l, _a_val=a_i, _c_val=c_i, max_00_count=max_00_count, max_zero_run_len=max_zero_run_len, tracks_exact_k00=track_k00, layers=tuple(map(_mk_layer, range(eff_l + 1))))


@dataclass(frozen=True)
class StratifiedBallotDAG(AbstractAdelicTree):
    """Exact memoised DP DAG stratified by `(m_ones, consec_zeros, count_00)` for Sub-wall A."""

    _horizon_l: int
    _a_val: int
    _c_val: int
    max_00_count: int | None
    max_zero_run_len: int | None
    tracks_exact_k00: bool
    layers: Tuple[StratifiedBallotLayer, ...]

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
        return sum(map(lambda kv: kv[1], self.layers[self._horizon_l].state_counts))

    def node_count_at(self, depth_t: int) -> int:
        eff_t = max(0, min(self._horizon_l, int(depth_t)))
        return len(self.layers[eff_t].state_counts)

    def free_depths(self) -> Tuple[int, ...]:
        return tuple(map(lambda lay: lay.depth_t, filter(lambda lay: lay.depth_t >= 1 and lay.is_free_step, self.layers)))

    def pruned_depths(self) -> Tuple[int, ...]:
        return tuple(map(lambda lay: lay.depth_t, filter(lambda lay: lay.depth_t >= 1 and not lay.is_free_step, self.layers)))

    def prune_events_by_depth(self) -> Tuple[Dict[str, object], ...]:
        def _row(t_idx: int) -> Dict[str, object]:
            cur, nxt = self.layers[t_idx], self.layers[t_idx + 1]
            n_tot = sum(map(lambda kv: kv[1], cur.state_counts))
            n_pruned = sum(map(lambda kv: kv[1] if kv[0][0] == nxt.m_min - 1 else 0, cur.state_counts)) if not nxt.is_free_step else 0
            return {"depth_t": t_idx, "next_depth": t_idx + 1, "nodes": len(cur.state_counts), "total_prefix_words": n_tot, "pruned_boundary_words": n_pruned, "is_pure_free_step": bool(nxt.is_free_step)}
        return tuple(map(_row, range(self._horizon_l)))

    def hamming_slice_counts(self, depth_t: int) -> Dict[int, int]:
        eff_t = max(0, min(self._horizon_l, int(depth_t)))
        items = sorted(self.layers[eff_t].state_counts, key=lambda kv: kv[0][0])
        return dict(map(lambda kg: (kg[0], sum(map(lambda kv: kv[1], kg[1]))), groupby(items, key=lambda kv: kv[0][0])))

    def boundary_slice_fraction(self, depth_t: int | None = None) -> float:
        """Return fraction of surviving words sitting on `m == m_min(depth_t)`."""
        eff_t = self._horizon_l if depth_t is None else max(0, min(self._horizon_l, int(depth_t)))
        lay = self.layers[eff_t]
        tot = sum(map(lambda kv: kv[1], lay.state_counts))
        return (float(lay.boundary_count) / float(tot)) if tot > 0 else 0.0

    def count_by_k00(self, depth_t: int | None = None) -> Dict[int, int]:
        """Return mapping `count_00 -> surviving_word_count` at `depth_t`."""
        eff_t = self._horizon_l if depth_t is None else max(0, min(self._horizon_l, int(depth_t)))
        items = sorted(self.layers[eff_t].state_counts, key=lambda kv: kv[0][2])
        return dict(map(lambda kg: (kg[0], sum(map(lambda kv: kv[1], kg[1]))), groupby(items, key=lambda kv: kv[0][2])))

    def run_length_state_counts(self, depth_t: int | None = None) -> Dict[int, int]:
        """Return mapping `clipped_z_run (0..3) -> surviving_word_count` at `depth_t`."""
        eff_t = self._horizon_l if depth_t is None else max(0, min(self._horizon_l, int(depth_t)))
        items = sorted(self.layers[eff_t].state_counts, key=lambda kv: min(3, kv[0][1]))
        return dict(map(lambda kg: (kg[0], sum(map(lambda kv: kv[1], kg[1]))), groupby(items, key=lambda kv: min(3, kv[0][1]))))

    def _rl4_pref_keys(self) -> Tuple[Tuple[Tuple[int, int], ...], ...]:
        return tuple(map(lambda lay: tuple(sorted(set(map(lambda kv: (kv[0][0], min(3, kv[0][1])), lay.state_counts)))), self.layers))

    def exact_runlength_weighted_fourier(
        self,
        r_val: int,
        z2: float = 1.0,
        z3: float = 1.0,
        z4: float = 1.0,
        y_tilt: float = 1.0,
        height_layer_h: int | None = None,
    ) -> Tuple[complex, float, float]:
        """Return `(nu_W(r), bd_frac_W, log_Z_L)` on the overflow-safe 4-state `(m, z_run)` DAG."""
        eff_l, a_v, r_int = self._horizon_l, self._a_val, int(r_val)
        m_mins = tuple(map(lambda lay: lay.m_min, self.layers))
        z_cap, yt = self.max_zero_run_len, float(y_tilt)
        pref_keys = self._rl4_pref_keys()
        w_tbl, ls_tbl = _build_rl4_backward_tables(eff_l, m_mins, z_cap, float(z2), float(z3), float(z4), yt, height_layer_h, pref_keys)
        log_z = ls_tbl[0] + math.log(max(1e-300, w_tbl[0].get((0, 0), 0.0)))
        # Forward weighted mass for exact boundary fraction.
        def _fwd(acc: Tuple[Dict[Tuple[int, int], float], float], t_v: int) -> Tuple[Dict[Tuple[int, int], float], float]:
            cur, lsf = acc
            m_lc, m_ln = m_mins[t_v], m_mins[t_v + 1]
            def _em(kv: Tuple[Tuple[int, int], float]) -> Tuple[Tuple[Tuple[int, int], float], ...]:
                (m_v, zr), wt = kv
                s0 = _rl_step_zero(m_v, zr, m_lc, m_ln, z_cap, float(z2), float(z3), float(z4), height_layer_h)
                o0 = (((s0[0], s0[1]), wt * s0[2]),) if s0 is not None else ()
                o1 = (((m_v + 1, 0), wt * yt),) if ((m_v + 1) >= m_ln and yt > 0.0) else ()
                return o0 + o1
            pairs = sorted(chain.from_iterable(map(_em, cur.items())), key=lambda p: p[0])
            agg = tuple(map(lambda kg: (kg[0], sum(map(lambda p: p[1], kg[1]))), groupby(pairs, key=lambda p: p[0])))
            mx = max(map(lambda p: p[1], agg), default=0.0)
            if mx > 0.0:
                return (dict(map(lambda p: (p[0], p[1] / mx), agg)), lsf + math.log(mx))
            return ({}, lsf)
        end_fwd, _lsf = reduce(_fwd, range(eff_l), ({(0, 0): 1.0}, 0.0))
        tot_f = sum(end_fwd.values())
        bd_f = sum(map(lambda kv: kv[1] if kv[0][0] == m_mins[eff_l] else 0.0, end_fwd.items()))
        bd_frac = (bd_f / tot_f) if tot_f > 0.0 else 0.0
        # Backward normalised Fourier expectation.
        f_end = dict(map(lambda ms: (ms, 1.0 + 0.0j), pref_keys[eff_l]))
        def _bwd_f(f_nxt: Dict[Tuple[int, int], complex], t_v: int) -> Dict[Tuple[int, int], complex]:
            n_rem = eff_l - t_v
            mod_val = 1 << n_rem
            inv_ap = inv_a_pows(a_v, mod_val, t_v + 2)
            two_pi = -2j * math.pi / float(mod_val)
            m_lc, m_ln = m_mins[t_v], m_mins[t_v + 1]
            w_cur, w_nxt = w_tbl[t_v], w_tbl[t_v + 1]
            def _nd(ms: Tuple[int, int]) -> Tuple[Tuple[int, int], complex]:
                m_v, zr = ms
                wc = w_cur.get(ms, 0.0)
                if wc <= 0.0:
                    return (ms, 0.0j)
                num, den = 0.0j, 0.0
                s0 = _rl_step_zero(m_v, zr, m_lc, m_ln, z_cap, float(z2), float(z3), float(z4), height_layer_h)
                if s0 is not None and w_nxt.get((s0[0], s0[1]), 0.0) > 0.0:
                    wt0 = s0[2] * w_nxt[(s0[0], s0[1])]
                    num += wt0 * f_nxt[(s0[0], s0[1])]
                    den += wt0
                if (m_v + 1) >= m_ln and yt > 0.0 and w_nxt.get((m_v + 1, 0), 0.0) > 0.0:
                    wt1 = yt * w_nxt[(m_v + 1, 0)]
                    u_v = (r_int * inv_ap[m_v + 1]) % mod_val
                    num += wt1 * cmath.exp(two_pi * float(u_v)) * f_nxt[(m_v + 1, 0)]
                    den += wt1
                return (ms, (num / den) if den > 0.0 else 0.0j)
            return dict(map(_nd, pref_keys[t_v]))
        nu_val = reduce(_bwd_f, range(eff_l - 1, -1, -1), f_end).get((0, 0), 0.0j)
        return (nu_val, bd_frac, log_z)

    def eval_adaptive_u3_runlength(
        self,
        r_odd: int,
        z2: float = 1.0,
        z3: float = 1.0,
        z4: float = 1.0,
        y_tilt: float = 1.0,
        height_layer_h: int | None = None,
        t_stop: int | None = None,
    ) -> float:
        """Evaluate sound 3-step `011 + 101` adaptive supermartingale `U_3(r)` on 4-state DAG."""
        eff_l, a_v, r_int = self._horizon_l, self._a_val, int(r_odd)
        eff_stop = eff_l if t_stop is None else max(0, min(eff_l, int(t_stop)))
        m_mins = tuple(map(lambda lay: lay.m_min, self.layers))
        z_cap, yt = self.max_zero_run_len, float(y_tilt)
        pref_keys = self._rl4_pref_keys()
        w_tbl, _ls = _build_rl4_backward_tables(eff_l, m_mins, z_cap, float(z2), float(z3), float(z4), yt, height_layer_h, pref_keys)
        v_end = dict(map(lambda ms: (ms, 1.0), pref_keys[eff_l]))
        bits3 = ((0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1))

        def _trace3(m0: int, z0: int, t0: int, pat: Tuple[int, int, int]) -> Tuple[int, int, float] | None:
            def _st(acc: Tuple[int, int, float] | None, k_b: Tuple[int, int]) -> Tuple[int, int, float] | None:
                if acc is None:
                    return None
                k_i, bit = k_b
                mk, zk, pk = acc
                t_k = t0 + k_i
                if bit == 1:
                    return (mk + 1, 0, pk * yt) if ((mk + 1) >= m_mins[t_k + 1] and yt > 0.0) else None
                s0 = _rl_step_zero(mk, zk, m_mins[t_k], m_mins[t_k + 1], z_cap, float(z2), float(z3), float(z4), height_layer_h)
                return (s0[0], s0[1], pk * s0[2]) if s0 is not None else None
            return reduce(_st, enumerate(pat), (m0, z0, 1.0))

        def _step(v_tail: Tuple[Dict[Tuple[int, int], float], ...], t_v: int) -> Tuple[Dict[Tuple[int, int], float], ...]:
            if t_v + 4 > eff_stop:
                return (dict(map(lambda ms: (ms, 1.0), pref_keys[t_v])),) + v_tail
            mod_eff = 1 << (eff_l - t_v)
            inv_ap = inv_a_pows(a_v, mod_eff, t_v + 2)
            v_nxt, v_t3 = v_tail[0], v_tail[2]
            w_t3 = w_tbl[t_v + 3]

            def _node(ms: Tuple[int, int]) -> Tuple[Tuple[int, int], float]:
                m_v, zr = ms
                if _rl_step_zero(m_v, zr, m_mins[t_v], m_mins[t_v + 1], z_cap, float(z2), float(z3), float(z4), height_layer_h) is None:
                    return (ms, v_nxt.get((m_v + 1, 0), 1.0))
                traced = tuple(map(lambda pat: _trace3(m_v, zr, t_v, pat), bits3))
                wts = tuple(map(lambda tr: (tr[2] * w_t3.get((tr[0], tr[1]), 0.0)) if tr is not None else 0.0, traced))
                tot_w = sum(wts)
                if tot_w <= 0.0:
                    return (ms, 1.0)
                w011, w101 = wts[3], wts[5]
                u_v = (r_int * inv_ap[m_v + 1]) % mod_eff
                cos_v = math.cos(math.pi * float(u_v) / float(mod_eff))
                pair_amp = math.sqrt((w011 - w101) * (w011 - w101) + 4.0 * w011 * w101 * cos_v * cos_v)
                pair_term = pair_amp * v_t3.get((m_v + 2, 0), 1.0) if (w011 + w101) > 0.0 else 0.0
                other_term = sum(
                    map(
                        lambda idx: (wts[idx] * v_t3.get((traced[idx][0], traced[idx][1]), 1.0)) if (traced[idx] is not None and wts[idx] > 0.0) else 0.0,  # type: ignore[index]
                        (0, 1, 2, 4, 6, 7),
                    )
                )
                return (ms, min(1.0, (pair_term + other_term) / tot_w))

            return (dict(map(_node, pref_keys[t_v])),) + v_tail

        return float(reduce(_step, range(eff_l - 1, -1, -1), (v_end,))[0].get((0, 0), 1.0))

    def exact_stratified_fourier(self, r_val: int, exact_00_count: int | None = None) -> complex:
        """Evaluate exact normalised signed `nu_L(r)` over matching `(m, z_run, k_00)` states."""
        eff_l, a_v, r_int = self._horizon_l, self._a_val, int(r_val)
        m_mins = tuple(map(lambda lay: lay.m_min, self.layers))
        end_states = tuple(map(lambda kv: kv[0], self.layers[eff_l].state_counts))
        w_end = dict(map(lambda st: (st, 1 if (exact_00_count is None or st[2] == exact_00_count) else 0), end_states))
        f_end = dict(map(lambda st: (st, (1.0 + 0.0j) if w_end[st] == 1 else 0.0j), end_states))

        def _bwd(pair_wf: Tuple[Dict[StratState, int], Dict[StratState, complex]], t_v: int) -> Tuple[Dict[StratState, int], Dict[StratState, complex]]:
            w_nxt, f_nxt = pair_wf
            mod_val = 1 << (eff_l - t_v)
            inv_ap = inv_a_pows(a_v, mod_val, t_v + 2)
            two_pi = -2j * math.pi / float(mod_val)
            m_lo = m_mins[t_v + 1]
            cur_states = tuple(map(lambda kv: kv[0], self.layers[t_v].state_counts))

            def _eval_node(st: StratState) -> Tuple[StratState, int, complex]:
                m_v, _z_run, k00 = st
                w0, f0 = 0, 0.0j
                if m_v >= m_lo:
                    nxt0 = _step_zero_state(st, self.max_00_count, self.max_zero_run_len, self.tracks_exact_k00)
                    if nxt0 is not None and nxt0 in w_nxt:
                        w0 = w_nxt[nxt0]
                        f0 = f_nxt[nxt0] if w0 > 0 else 0.0j
                w1, f1 = 0, 0.0j
                nxt1: StratState = (m_v + 1, 0, k00)
                if (m_v + 1) >= m_lo and nxt1 in w_nxt:
                    w1 = w_nxt[nxt1]
                    f1 = (cmath.exp(two_pi * float((r_int * inv_ap[m_v + 1]) % mod_val)) * f_nxt[nxt1]) if w1 > 0 else 0.0j
                w_tot = w0 + w1
                return (st, 0, 0.0j) if w_tot == 0 else (st, w_tot, ((float(w0) * f0) + (float(w1) * f1)) / float(w_tot))

            evaluated = tuple(map(_eval_node, cur_states))
            return (dict(map(lambda tr: (tr[0], tr[1]), evaluated)), dict(map(lambda tr: (tr[0], tr[2]), evaluated)))

        w_root, f_root = reduce(_bwd, range(eff_l - 1, -1, -1), (w_end, f_end))
        return 0.0j if w_root.get((0, 0, 0), 0) == 0 else f_root[(0, 0, 0)]

    @classmethod
    def build(
        cls,
        horizon_l: int,
        a_val: int = 3,
        c_val: int = 1,
        max_00_count: int | None = None,
        max_zero_run_len: int | None = None,
    ) -> StratifiedBallotDAG:
        """Build or retrieve a memoised `StratifiedBallotDAG`."""
        eff_l = max(1, int(horizon_l))
        k00_cap = int(max_00_count) if max_00_count is not None else None
        z_cap = int(max_zero_run_len) if max_zero_run_len is not None else None
        return _build_stratified_dag_cached(eff_l, int(a_val), int(c_val), k00_cap, z_cap)

    @classmethod
    def clear_cache(cls) -> None:
        """Clear the memoised `StratifiedBallotDAG` cache."""
        _build_stratified_dag_cached.cache_clear()

    @classmethod
    def cache_info(cls) -> object:
        """Return `functools._CacheInfo` for `StratifiedBallotDAG`."""
        return _build_stratified_dag_cached.cache_info()


@dataclass(frozen=True)
class SignedRayPoint:
    """Exact phase-preserving signed Fourier evaluation along `r = a * 3^v mod 2^L`."""

    odd_a: int
    v_exp: int
    freq_r: int
    pos_re: float
    pos_im: float
    neg_re: float
    neg_im: float
    excised_re: float
    excised_im: float
    imag_asymmetry_gap: float
    excised_imag_shift: float
    reflection_err: float

    def to_dict(self) -> Dict[str, object]:
        return {
            "odd_a": self.odd_a, "v_exp": self.v_exp, "freq_r": self.freq_r,
            "pos_re": round(self.pos_re, 10), "pos_im": round(self.pos_im, 10),
            "neg_re": round(self.neg_re, 10), "neg_im": round(self.neg_im, 10),
            "excised_re": round(self.excised_re, 10), "excised_im": round(self.excised_im, 10),
            "imag_asymmetry_gap": round(self.imag_asymmetry_gap, 10),
            "excised_imag_shift": round(self.excised_imag_shift, 10),
            "reflection_err": round(self.reflection_err, 14),
        }


def _normalised_signed_fourier(leaves: Sequence[PrunedTreeNode], freq_r: int, mod_l: int) -> complex:
    """Compute exact normalised sum `E[exp(2 pi i r z / 2^L)]` preserving `(Re, Im)`."""
    if not leaves:
        return 0.0j
    scale = (2.0 * math.pi) / float(mod_l)
    inv_n = 1.0 / float(len(leaves))

    def _term(node: PrunedTreeNode) -> complex:
        ang = scale * float((freq_r * node.coord.z_address) % mod_l)
        return cmath.rect(1.0, ang)

    tot = sum(map(_term, leaves), 0.0j)
    return tot * inv_n


class SignedRayExtractor:
    """Sub-wall B extractor evaluating composite rays `r = a * 3^v` without unsigned norms."""

    @staticmethod
    def extract(
        pos_tree: ExactAdelicPrunedTree,
        odd_a: int,
        v_range: Sequence[int],
        excise_prefix_ones: int | None = None,
    ) -> Tuple[SignedRayPoint, ...]:
        """Return signed `(Re, Im)` ray points for `+1`, `-1`, and `1^K`-excised trees."""
        eff_l = pos_tree.horizon_l
        mod_l = 1 << eff_l
        neg_tree = ExactAdelicPrunedTree.build(eff_l, pos_tree.a_val, -pos_tree.c_val)
        k_exc = max(2, eff_l // 2) if excise_prefix_ones is None else max(1, min(eff_l, int(excise_prefix_ones)))
        pos_leaves = pos_tree.leaves
        neg_leaves = neg_tree.leaves
        excised_leaves = tuple(
            filter(lambda n: not all(map(lambda b: b == 1, n.coord.word_bits[:k_exc])), pos_leaves)
        )

        def _eval_v(v_exp: int) -> SignedRayPoint:
            freq_r = (int(odd_a) * (3 ** int(v_exp))) % mod_l
            pos_v = _normalised_signed_fourier(pos_leaves, freq_r, mod_l)
            neg_v = _normalised_signed_fourier(neg_leaves, freq_r, mod_l)
            exc_v = _normalised_signed_fourier(excised_leaves, freq_r, mod_l)
            refl_err = abs(pos_v.real - neg_v.real) + abs(pos_v.imag + neg_v.imag)
            return SignedRayPoint(
                odd_a=int(odd_a), v_exp=int(v_exp), freq_r=int(freq_r),
                pos_re=pos_v.real, pos_im=pos_v.imag, neg_re=neg_v.real, neg_im=neg_v.imag,
                excised_re=exc_v.real, excised_im=exc_v.imag,
                imag_asymmetry_gap=pos_v.imag - neg_v.imag,
                excised_imag_shift=exc_v.imag - pos_v.imag, reflection_err=refl_err,
            )

        return tuple(map(_eval_v, v_range))


def _det3(rows: Sequence[Sequence[int]]) -> int:
    """Exact `3 x 3` integer determinant via cofactor expansion."""
    r0, r1, r2 = rows[0], rows[1], rows[2]
    return (
        r0[0] * (r1[1] * r2[2] - r1[2] * r2[1])
        - r0[1] * (r1[0] * r2[2] - r1[2] * r2[0])
        + r0[2] * (r1[0] * r2[1] - r1[1] * r2[0])
    )


def _pearson_corr(xs: Sequence[float], ys: Sequence[float]) -> float:
    """Loop-free Pearson correlation returning `0.0` when variance vanishes."""
    n = len(xs)
    if n < 2:
        return 0.0
    mx = sum(xs) / float(n)
    my = sum(ys) / float(n)
    dxs = tuple(map(lambda x: x - mx, xs))
    dys = tuple(map(lambda y: y - my, ys))
    num = sum(map(lambda p: p[0] * p[1], zip(dxs, dys)))
    vx = sum(map(lambda d: d * d, dxs))
    vy = sum(map(lambda d: d * d, dys))
    denom = math.sqrt(vx * vy)
    return (num / denom) if denom > 1e-12 else 0.0


@dataclass(frozen=True)
class LeafCarryGeometry:
    """Base-2/base-3 carry trace & `3 x 3` inhomogeneous LLL shift norms for one leaf."""

    z_address: int
    odd_steps_m: int
    base2_carries: int
    base3_carry_delta: int
    carry_corr_2_3: float
    pos_lll_short_norm: float
    neg_lll_short_norm: float
    lll_pos_over_neg_ratio: float
    det_viol: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "z_address": self.z_address, "odd_steps_m": self.odd_steps_m,
            "base2_carries": self.base2_carries, "base3_carry_delta": self.base3_carry_delta,
            "carry_corr_2_3": round(self.carry_corr_2_3, 6),
            "pos_lll_short_norm": round(self.pos_lll_short_norm, 6),
            "neg_lll_short_norm": round(self.neg_lll_short_norm, 6),
            "lll_pos_over_neg_ratio": round(self.lll_pos_over_neg_ratio, 6),
            "det_viol": self.det_viol,
        }


@dataclass(frozen=True)
class GlobalCarryGeometryReport:
    """Aggregate Sub-wall C report over aperiodic leaves of a `SyracuseRunPairTree`."""

    horizon_l: int
    a_val: int
    c_val: int
    leaves_audited: int
    mean_carry_corr_2_3: float
    mean_pos_lll_norm: float
    mean_neg_lll_norm: float
    mean_lll_ratio: float
    exact_viols: int
    leaf_rows: Tuple[LeafCarryGeometry, ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "horizon_l": self.horizon_l, "a_val": self.a_val, "c_val": self.c_val,
            "leaves_audited": self.leaves_audited,
            "mean_carry_corr_2_3": round(self.mean_carry_corr_2_3, 6),
            "mean_pos_lll_norm": round(self.mean_pos_lll_norm, 6),
            "mean_neg_lll_norm": round(self.mean_neg_lll_norm, 6),
            "mean_lll_ratio": round(self.mean_lll_ratio, 6),
            "exact_viols": self.exact_viols,
            "leaf_rows": list(map(lambda r: r.to_dict(), self.leaf_rows)),
        }


class GlobalCarryGeometryAdapter:
    """Sub-wall C adapter coupling base-2/base-3 carries with global `+1` vs `-1` LLL shifts."""

    @staticmethod
    def analyse_leaf_spec(
        horizon_l: int,
        a_val: int,
        c_val: int,
        z_address: int,
        word_bits: Tuple[int, ...],
        odd_steps_m: int,
    ) -> LeafCarryGeometry:
        """Compute carry correlation & global `3 x 3` LLL shift norms for one leaf."""
        sm = ShortcutMap(a_val, c_val)
        orb = sm.orbit(z_address, horizon_l)
        c_abs = abs(c_val)

        def _odd_carry_pair(idx: int) -> Tuple[int, int]:
            x_t = orb.states[idx]
            ax = a_val * x_t
            val_next = ax + c_val
            if val_next < 0:
                return (0, 0)
            c_bits = (ax ^ c_abs) ^ val_next
            b2 = Base3BitOps.pop2(c_bits)
            b3 = Base3BitOps.sum_digits_base3(val_next) - Base3BitOps.sum_digits_base3(x_t)
            return (b2, b3)

        odd_indices = tuple(filter(lambda i: word_bits[i] == 1, range(min(len(word_bits), len(orb.states) - 1))))
        pairs = tuple(map(_odd_carry_pair, odd_indices))
        b2_seq = tuple(map(lambda p: float(p[0]), pairs))
        b3_seq = tuple(map(lambda p: float(p[1]), pairs))
        tot_b2 = sum(map(lambda p: p[0], pairs))
        tot_b3 = sum(map(lambda p: p[1], pairs))
        corr = _pearson_corr(b2_seq, b3_seq)

        mod_l = 1 << horizon_l
        w_scale = 1 << max(1, horizon_l // 2)
        wc = word_c_from_bits(word_bits, a_val=a_val)
        am_mod = pow(a_val, odd_steps_m, mod_l)
        shift_pos = (c_val * wc) % mod_l
        shift_neg = (-c_val * wc) % mod_l
        expected_det = mod_l * w_scale

        pos_basis = ((mod_l, 0, 0), (am_mod, 1, 0), (shift_pos, 0, w_scale))
        neg_basis = ((mod_l, 0, 0), (am_mod, 1, 0), (shift_neg, 0, w_scale))
        pos_red = lll_reduce(pos_basis)
        neg_red = lll_reduce(neg_basis)
        det_v = 0 if (abs(_det3(pos_red)) == expected_det and abs(_det3(neg_red)) == expected_det) else 1

        def _short_norm(mat: Sequence[Sequence[int]]) -> float:
            return min(map(lambda row: math.sqrt(float(row[0] * row[0] + row[1] * row[1] + row[2] * row[2])), mat))

        n_pos = _short_norm(pos_red)
        n_neg = _short_norm(neg_red)
        ratio = (n_pos / n_neg) if n_neg > 1e-12 else 0.0
        return LeafCarryGeometry(
            z_address=int(z_address), odd_steps_m=int(odd_steps_m),
            base2_carries=int(tot_b2), base3_carry_delta=int(tot_b3),
            carry_corr_2_3=corr, pos_lll_short_norm=n_pos, neg_lll_short_norm=n_neg,
            lll_pos_over_neg_ratio=ratio, det_viol=det_v,
        )

    @classmethod
    def analyse_tree(cls, tree: SyracuseRunPairTree, max_leaves: int = 16) -> GlobalCarryGeometryReport:
        """Analyse up to `max_leaves` aperiodic leaves of a `SyracuseRunPairTree`."""
        aper = tuple(filter(lambda n: n.is_aperiodic, tree.leaves))
        chosen = (aper if aper else tree.leaves)[: max(1, int(max_leaves))]
        rows = tuple(map(lambda nd: cls.analyse_leaf_spec(tree.horizon_l, tree.a_val, tree.c_val, nd.z_address, nd.word_bits, nd.odd_steps_m), chosen))
        n_rows = max(1, len(rows))
        return GlobalCarryGeometryReport(
            horizon_l=tree.horizon_l, a_val=tree.a_val, c_val=tree.c_val, leaves_audited=len(rows),
            mean_carry_corr_2_3=sum(map(lambda r: r.carry_corr_2_3, rows)) / float(n_rows),
            mean_pos_lll_norm=sum(map(lambda r: r.pos_lll_short_norm, rows)) / float(n_rows),
            mean_neg_lll_norm=sum(map(lambda r: r.neg_lll_short_norm, rows)) / float(n_rows),
            mean_lll_ratio=sum(map(lambda r: r.lll_pos_over_neg_ratio, rows)) / float(n_rows),
            exact_viols=sum(map(lambda r: r.det_viol, rows)), leaf_rows=rows,
        )


__all__ = [
    "GlobalCarryGeometryAdapter",
    "GlobalCarryGeometryReport",
    "LeafCarryGeometry",
    "SignedRayExtractor",
    "SignedRayPoint",
    "StratifiedBallotDAG",
    "StratifiedBallotLayer",
]

# APAF Bioinformatics | adelic_tree_subwall_adapters.py | Approved | 2026-12-21
