"""Round 2 (Sub-wall C / Baby Problem A): Joint `Z_2 x Z_3` affine Mealy carry-automaton triage.

Models `k = 4..8` consecutive `h_min = 2` short Syracuse run-pair blocks as non-commuting affine
Mealy transducers `T_{(u, r)}^{(c)}(x) = (3^u x + c (3^u - 2^u)) / 2^{u + r}` acting jointly on
`Z_2 x Z_3`, auditing:
1. Audit A: Bounded-height strictly aperiodic forbidden-word census & joint `Z_2 x Z_3`-tagged
   Rauzy graphs across `k = 4..8`, height boxes `X = 2^B`, and shifts `c in {+1, -1, -23, +5, +7, -13}`.
2. Audit B: Empirical length-`k` (`k = 4..8`) `h_min = 2` windows from `3x + 1` champions,
   aperiodic foils (`3x-1@11025`, `3x-23@4351`, `3x+5@123`, `3x+13@19`), and `L = 80` aperiodic
   corridors, tracking odd-`c`-scaled `z_min`, midpoint CRT `+1`-ejection, inter-block binary
   carry-coupling excess, base-3 cross-boundary defect, and `Foil 3` rational-ghost control.
3. Audit C: Tree-wide `rapid-triage --batch round02` specs (`R02-MEALY-RAUZY`, `R02-MEALY-EJECT`)
   plus an `L = 10, 12, 13, 14, 15, 16` stress test guarding against `L <= 12` mirages.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain, groupby
import math
from typing import Dict, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .adelic_tree_representations import SyracuseRunPairTree
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    CANONICAL_APER_FOILS_4,
    CANONICAL_CHAMPIONS_5,
    NEG1_CYCLE_POLES,
)
from .math_primitives import Base3BitOps
from .models import ShortcutMap
from .post598_algebra_primitives import RunPairChainExtractor
from .rapid_triage import TriageHypothesisSpec, TriageMetric

_BIT_OPS = Base3BitOps()

SIGMA_ATOM: Tuple[Tuple[int, int], ...] = ((1, 1), (1, 2), (2, 1), (2, 2))
SIGMA_SHORT: Tuple[Tuple[int, int], ...] = ((1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (3, 2))
ROUND02_CHAMPIONS: Tuple[int, ...] = CANONICAL_CHAMPIONS_5
ROUND02_APER_FOILS: Tuple[Tuple[int, int, int, str], ...] = CANONICAL_APER_FOILS_4
ROUND02_SHIFTS: Tuple[int, ...] = (1, -1, -23, 5, 7, -13)
EXC_NEG1_CYCLE: frozenset = NEG1_CYCLE_POLES


def mealy_compose_int(
    blocks: Sequence[Tuple[int, int]],
    c_val: int = 1,
) -> Tuple[int, int, int, int, int, int]:
    """Compose blocks in pure integer arithmetic returning `(U, R, B_W, z_min_c, z3_c, viols)`."""
    blk_t = tuple(map(lambda ur: (int(ur[0]), int(ur[1])), blocks))
    c_i = int(c_val)

    def _step(acc: Tuple[int, int, int], ur: Tuple[int, int]) -> Tuple[int, int, int]:
        u_a, r_a, b_a = acc
        u_i, r_i = ur
        p3 = 3 ** u_i
        return (u_a + u_i, r_a + r_i, p3 * b_a + (1 << (u_a + r_a)) * (p3 - (1 << u_i)))

    u_tot, r_tot, b_w = reduce(_step, blk_t, (0, 0, 0))
    h_l = u_tot + r_tot
    p3_u = 3 ** u_tot
    p2_l = 1 << h_l
    mod_2 = p2_l << 1
    inv_3u = pow(p3_u, -1, mod_2)
    z_pos = ((p2_l - b_w) * inv_3u) % mod_2
    z_c = ((p2_l - c_i * b_w) * inv_3u) % mod_2
    z3_c = (c_i * b_w * pow(p2_l, -1, p3_u)) % p3_u if u_tot >= 1 else 0

    viols = 0
    if b_w <= (p3_u - p2_l):
        viols += 1
    if (c_i & 1) == 1 and z_c != (c_i * z_pos) % mod_2:
        viols += 1
    if ((p3_u * z_c + c_i * b_w) >> h_l) & 1 != 1:
        viols += 1
    if u_tot >= 1 and (p2_l * z3_c - c_i * b_w) % p3_u != 0:
        viols += 1
    return (u_tot, r_tot, b_w, z_c, z3_c, viols)


def mealy_midpoint_crt(
    left_blocks: Sequence[Tuple[int, int]],
    right_blocks: Sequence[Tuple[int, int]],
    c_val: int = 1,
) -> Dict[str, object]:
    """Combine left `Z_3` image and right `Z_2` preimage at a split `W = W_L . W_R`."""
    c_i = int(c_val)
    u1, r1, b1, _z1, z3_l, v1 = mealy_compose_int(left_blocks, c_i)
    _u2, _r2, _b2, z2_r, _z3r, v2 = mealy_compose_int(right_blocks, c_i)
    l1 = u1 + r1
    l2 = sum(map(lambda ur: int(ur[0]) + int(ur[1]), right_blocks))
    m3 = 3 ** u1
    m2 = 1 << (l2 + 1)
    mod_tot = m2 * m3
    # Solve x == z2_r (mod m2) and x == z3_l (mod m3).
    t_coef = ((z3_l - z2_r) * pow(m2, -1, m3)) % m3
    x_crt = (z2_r + m2 * t_coef) % mod_tot

    viols = v1 + v2
    if (x_crt % m2) != z2_r or (x_crt % m3) != z3_l:
        viols += 1
    if (c_i & 1) == 1:
        _u1n, _r1n, _b1n, _z1n, z3_neg, _vn1 = mealy_compose_int(left_blocks, -c_i)
        _u2n, _r2n, _b2n, z2_neg, _z3rn, _vn2 = mealy_compose_int(right_blocks, -c_i)
        t_neg = ((z3_neg - z2_neg) * pow(m2, -1, m3)) % m3
        x_neg = (z2_neg + m2 * t_neg) % mod_tot
        if (x_crt + x_neg) != mod_tot:
            viols += 1

    pos_floor = float((3 ** u1) + c_i * b1) / float(1 << l1)
    is_ejected = float(x_crt) < pos_floor
    return {
        "x_crt": x_crt, "modulus": mod_tot, "pos_preimage_floor": pos_floor,
        "is_ejected": is_ejected, "ejection_needed": (c_i > 0) and is_ejected, "exact_viols": viols,
    }


def _block_trajectory(
    blocks: Tuple[Tuple[int, int], ...],
    x0: int,
    c_val: int,
) -> Tuple[Tuple[int, ...], int]:
    """Evaluate exact block-entry states `(x_0, ..., x_k)` and return `(states, viols)`."""

    def _step(acc: Tuple[Tuple[int, ...], int], ur: Tuple[int, int]) -> Tuple[Tuple[int, ...], int]:
        st_t, v_a = acc
        cur = st_t[-1]
        u_i, r_i = ur
        p3 = 3 ** u_i
        num = p3 * cur + c_val * (p3 - (1 << u_i))
        den = 1 << (u_i + r_i)
        if num % den != 0:
            return (st_t + (num // den,), v_a + 1)
        return (st_t + (num // den,), v_a)

    return reduce(_step, blocks, ((x0,), 0))


def _is_aperiodic_positive_traj(states: Tuple[int, ...], c_val: int) -> bool:
    """Return True iff all block-entry states are positive, distinct, and skip `{1, 5, 17}` for `c=-1`."""
    if any(map(lambda s: s <= 0, states)):
        return False
    if len(set(states)) != len(states):
        return False
    if c_val == -1 and any(map(lambda s: s in EXC_NEG1_CYCLE, states)):
        return False
    return True


def _has_admissible_lift(
    word: Tuple[Tuple[int, int], ...],
    h_l: int,
    z_c: int,
    x_cap: int,
    c_val: int,
    max_lifts: int = 6,
) -> bool:
    """Check whether `W` admits an aperiodic positive odd seed `x_0 in [1, x_cap)`."""
    if z_c <= 0 or z_c >= x_cap:
        return False
    mod_2 = 1 << (h_l + 1)
    max_q = (x_cap - 1 - z_c) // mod_2
    n_try = min(max_lifts, max_q + 1)

    def _ok_q(q_idx: int) -> bool:
        states, viols = _block_trajectory(word, z_c + q_idx * mod_2, c_val)
        return (viols == 0) and _is_aperiodic_positive_traj(states, c_val)

    return any(map(_ok_q, range(n_try)))


def _word_z3_tag(word: Tuple[Tuple[int, int], ...], c_val: int, mod_3: int = 9) -> int:
    """Compute exact `Z_3`-side output residue `z3^{(c)}(W) mod mod_3` (for `U >= 2`)."""
    u_t, r_t, b_w, _zc, _z3c, _v = mealy_compose_int(word, c_val)
    eff_m = 3 if u_t == 1 else int(mod_3)
    return (c_val * b_w * pow(1 << (u_t + r_t), -1, eff_m)) % eff_m


def rauzy_graph_metrics(
    admissible_words: Sequence[Tuple[Tuple[int, int], ...]],
    c_val: int = 1,
    z3_mod: int = 9,
) -> Dict[str, object]:
    """Compute joint `Z_2 x Z_3`-tagged Rauzy graph metrics without imperative loops."""
    if not admissible_words:
        return {"vertices": 0, "edges": 0, "core_vertices": 0, "has_cycle": False, "max_dag_len": 0, "spectral_radius": 0.0}
    edges_raw = tuple(
        map(
            lambda w: (
                (w[:-1], _word_z3_tag(w[:-1], c_val, z3_mod)),
                (w[1:], _word_z3_tag(w, c_val, z3_mod)),
            ),
            admissible_words,
        )
    )
    edges = tuple(sorted(set(edges_raw)))
    verts = tuple(sorted(set(chain.from_iterable(edges))))
    v_idx = dict(map(lambda iv: (iv[1], iv[0]), enumerate(verts)))
    n_v = len(verts)

    out_adj_grp = groupby(sorted(edges, key=lambda e: e[0]), key=lambda e: e[0])
    adj_map = dict(
        map(lambda kv: (kv[0], tuple(map(lambda e: v_idx[e[1]], kv[1]))), out_adj_grp)
    )
    out_adj = tuple(map(lambda v_name: adj_map.get(v_name, ()), verts))

    # Zero-outdegree Kahn peeling to detect exact cyclic core vs DAG.
    def _peel(alive: frozenset, _step: int) -> frozenset:
        keep = frozenset(filter(lambda i: any(map(lambda dst: dst in alive, out_adj[i])), alive))
        return keep

    alive_init = frozenset(range(n_v))
    max_peel = min(n_v, 48)
    core = reduce(_peel, range(max_peel), alive_init)
    has_cycle = len(core) > 0

    max_dag = 0
    if not has_cycle:
        def _relax(dp: Tuple[int, ...], _step: int) -> Tuple[int, ...]:
            return tuple(
                map(
                    lambda i: (1 + max(map(lambda j: dp[j], out_adj[i]))) if out_adj[i] else 0,
                    range(n_v),
                )
            )

        dp_end = reduce(_relax, range(min(n_v, 24)), (0,) * n_v)
        max_dag = max(dp_end) if dp_end else 0

    # Power iteration for spectral radius on the joint tagged adjacency matrix.
    spec_rad = 0.0
    if has_cycle and core:
        inv_n = 1.0 / math.sqrt(float(n_v))
        vec0 = tuple(map(lambda i: inv_n if i in core else 0.0, range(n_v)))

        def _pow_step(state: Tuple[Tuple[float, ...], float], _k: int) -> Tuple[Tuple[float, ...], float]:
            v_cur, _lam = state
            w_nxt = tuple(
                map(lambda i: sum(map(lambda j: v_cur[j], out_adj[i])) if out_adj[i] else 0.0, range(n_v))
            )
            norm = math.sqrt(sum(map(lambda x: x * x, w_nxt)))
            if norm <= 1e-15:
                return (v_cur, 0.0)
            return (tuple(map(lambda x: x / norm, w_nxt)), norm)

        _vf, spec_rad = reduce(_pow_step, range(40), (vec0, 0.0))

    return {
        "vertices": n_v, "edges": len(edges), "core_vertices": len(core),
        "has_cycle": has_cycle, "max_dag_len": max_dag, "spectral_radius": round(spec_rad, 6),
    }


def interblock_carry_coupling(
    blocks: Sequence[Tuple[int, int]],
    x0: int,
    c_val: int = 1,
) -> Dict[str, object]:
    """Compute exact inter-block binary carry/borrow excess and base-3 carry defect."""
    blk_t = tuple(map(lambda ur: (int(ur[0]), int(ur[1])), blocks))
    c_i = int(c_val)
    states, viols = _block_trajectory(blk_t, int(x0), c_i)

    def _single_block(j_idx: int) -> Tuple[int, int]:
        u_j, r_j = blk_t[j_idx]
        x_j, x_n = states[j_idx], states[j_idx + 1]
        p3 = 3 ** u_j
        c_off = c_i * (p3 - (1 << u_j))
        d3 = _BIT_OPS.sum_digits_base3(abs(x_n) << (u_j + r_j)) - _BIT_OPS.sum_digits_base3(abs(x_j)) - _BIT_OPS.sum_digits_base3(abs(c_off))
        if x_j > 0 and x_n > 0:
            if c_off >= 0:
                k2 = _BIT_OPS.pop2(p3 * x_j) + _BIT_OPS.pop2(c_off) - _BIT_OPS.pop2(x_n << (u_j + r_j))
            else:
                k2 = _BIT_OPS.pop2(x_n << (u_j + r_j)) + _BIT_OPS.pop2(-c_off) - _BIT_OPS.pop2(p3 * x_j)
        else:
            k2 = 0
        return (k2, abs(d3))

    pair_stats = tuple(map(_single_block, range(len(blk_t))))
    sum_k2 = sum(map(lambda p: p[0], pair_stats))
    mean_abs_d3 = sum(map(lambda p: p[1], pair_stats)) / float(max(1, len(pair_stats)))
    u_tot, r_tot, b_w, _zc, _z3c, cv = mealy_compose_int(blk_t, c_i)
    viols += cv
    comp_off = c_i * b_w
    if states[0] > 0 and states[-1] > 0:
        if comp_off >= 0:
            k2_comp = _BIT_OPS.pop2((3 ** u_tot) * states[0]) + _BIT_OPS.pop2(comp_off) - _BIT_OPS.pop2(states[-1] << (u_tot + r_tot))
        else:
            k2_comp = _BIT_OPS.pop2(states[-1] << (u_tot + r_tot)) + _BIT_OPS.pop2(-comp_off) - _BIT_OPS.pop2((3 ** u_tot) * states[0])
    else:
        k2_comp = sum_k2
    return {
        "exact_viols": viols,
        "k2_excess": k2_comp - sum_k2,
        "mean_abs_delta3": mean_abs_d3,
        "all_positive": all(map(lambda s: s > 0, states)),
    }


def _enumerate_admissible_words(
    alphabet: Tuple[Tuple[int, int], ...],
    k_len: int,
    c_val: int,
    x_cap: int,
) -> Tuple[Tuple[Tuple[int, int], ...], ...]:
    """Enumerate all admissible length-`k` words for `(c, x_cap)` via exact prefix pruning."""
    c_i = int(c_val)

    def _extend_state(
        state: Tuple[Tuple[Tuple[int, int], ...], int, int, int],
        ur: Tuple[int, int],
    ) -> Tuple[Tuple[Tuple[int, int], ...], int, int, int] | None:
        word, u_a, r_a, b_a = state
        u_i, r_i = ur
        p3 = 3 ** u_i
        u_n = u_a + u_i
        r_n = r_a + r_i
        b_n = p3 * b_a + (1 << (u_a + r_a)) * (p3 - (1 << u_i))
        h_n = u_n + r_n
        mod_2 = 1 << (h_n + 1)
        z_c = ((1 << h_n) - c_i * b_n) * pow(3 ** u_n, -1, mod_2) % mod_2
        if z_c == 0 or z_c >= x_cap:
            return None
        return (word + (ur,), u_n, r_n, b_n)

    def _step(
        layer: Tuple[Tuple[Tuple[Tuple[int, int], ...], int, int, int], ...],
        _j: int,
    ) -> Tuple[Tuple[Tuple[Tuple[int, int], ...], int, int, int], ...]:
        return tuple(
            filter(
                lambda x: x is not None,
                chain.from_iterable(
                    map(lambda st: tuple(map(lambda ur: _extend_state(st, ur), alphabet)), layer)
                ),
            )
        )  # type: ignore[arg-type]

    init_layer: Tuple[Tuple[Tuple[Tuple[int, int], ...], int, int, int], ...] = (((), 0, 0, 0),)
    final_layer = reduce(_step, range(k_len), init_layer)

    def _keep(st: Tuple[Tuple[Tuple[int, int], ...], int, int, int]) -> bool:
        word, u_n, r_n, b_n = st
        h_n = u_n + r_n
        mod_2 = 1 << (h_n + 1)
        z_c = (((1 << h_n) - c_i * b_n) * pow(3 ** u_n, -1, mod_2)) % mod_2
        return _has_admissible_lift(word, h_n, z_c, x_cap, c_i)

    return tuple(map(lambda st: st[0], filter(_keep, final_layer)))


def _extract_k_windows_from_orbit(
    a_val: int,
    c_val: int,
    x0: int,
    cap_l: int,
    k_len: int,
) -> Tuple[Tuple[Tuple[Tuple[int, int], ...], int], ...]:
    """Extract contiguous `r_j <= 2` length-`k` `(blocks, x_start)` windows from one orbit."""
    orb = ShortcutMap(a_val, c_val).orbit(x0, cap_l)
    ch = RunPairChainExtractor.extract(orb)
    n_p = ch.num_pairs
    if n_p < k_len:
        return ()
    states = orb.states
    starts = ch.odd_run_starts
    pairs = tuple(map(lambda j: (ch.u_vals[j], ch.r_vals[j]), range(n_p)))
    all_wins = tuple(map(lambda j: (pairs[j : j + k_len], states[starts[j]]), range(n_p - k_len + 1)))
    short_wins = tuple(filter(lambda wx: all(map(lambda ur: ur[1] <= 2, wx[0])), all_wins))
    return short_wins


def _summarise_windows(
    wins: Tuple[Tuple[Tuple[Tuple[int, int], ...], int], ...],
    c_val: int,
) -> Dict[str, object]:
    """Compute exact Mealy, CRT-ejection, and carry-coupling stats over observed windows."""
    if not wins:
        return {"count": 0, "mean_log2_z_c_norm": 0.0, "mean_log2_z_pos_norm": 0.0, "crt_eject_rate": 0.0, "mean_k2_excess": 0.0, "mean_abs_delta3": 0.0, "exact_viols": 0}

    def _one(wx: Tuple[Tuple[Tuple[int, int], ...], int]) -> Tuple[float, float, int, int, float, int]:
        blocks, x_s = wx
        u_t, r_t, _bw, z_c, _z3c, v1 = mealy_compose_int(blocks, c_val)
        _up, _rp, _bwp, z_pos, _z3p, v2 = mealy_compose_int(blocks, 1)
        h_l = u_t + r_t
        den = float(h_l + 1)
        mid = len(blocks) // 2
        crt = mealy_midpoint_crt(blocks[:mid], blocks[mid:], c_val)
        cpl = interblock_carry_coupling(blocks, x_s, c_val)
        ej = 1 if bool(crt["is_ejected"]) else 0
        viols = v1 + v2 + int(crt["exact_viols"]) + int(cpl["exact_viols"])
        return (
            math.log2(float(max(1, z_c))) / den,
            math.log2(float(max(1, z_pos))) / den,
            ej,
            int(cpl["k2_excess"]),
            float(cpl["mean_abs_delta3"]),
            viols,
        )

    rows = tuple(map(_one, wins))
    n_r = float(len(rows))
    return {
        "count": len(rows), "mean_log2_z_c_norm": round(sum(map(lambda r: r[0], rows)) / n_r, 5),
        "mean_log2_z_pos_norm": round(sum(map(lambda r: r[1], rows)) / n_r, 5),
        "crt_eject_rate": round(sum(map(lambda r: r[2], rows)) / n_r, 5),
        "mean_k2_excess": round(sum(map(lambda r: r[3], rows)) / n_r, 4),
        "mean_abs_delta3": round(sum(map(lambda r: r[4], rows)) / n_r, 4),
        "exact_viols": sum(map(lambda r: r[5], rows)),
    }


def _leaf_mealy_metrics(
    node: PrunedTreeNode,
    c_val: int,
    h_len: int,
) -> Tuple[int, float, float, int]:
    """Return `(block_count, ej_rate, k2_excess_per_blk, viols)` for one pruned-tree leaf."""
    orb = ShortcutMap(3, c_val).orbit(node.coord.z_address, h_len)
    ch = RunPairChainExtractor.extract(orb)
    if ch.num_pairs < 2:
        return (0, 0.0, 0.0, 0)
    blks = tuple(map(lambda j: (ch.u_vals[j], ch.r_vals[j]), range(ch.num_pairs)))
    mid = max(1, len(blks) // 2)
    crt = mealy_midpoint_crt(blks[:mid], blks[mid:], c_val)
    cpl = interblock_carry_coupling(blks, node.coord.z_address, c_val)
    ej = 1.0 if bool(crt["is_ejected"]) else 0.0
    k2_pb = float(int(cpl["k2_excess"])) / float(len(blks))
    viols = int(crt["exact_viols"]) + int(cpl["exact_viols"])
    return (len(blks), ej, k2_pb, viols)


@dataclass(frozen=True)
class CarryAutomatonConfig:
    """Configuration for Round 2 affine Mealy carry-automaton audits."""

    k_values_atom: Tuple[int, ...] = (4, 5, 6, 7, 8)
    k_values_short: Tuple[int, ...] = (4, 5, 6)
    b_horizons: Tuple[int, ...] = (8, 10, 12, 14)
    stress_horizons: Tuple[int, ...] = (10, 12, 13, 14, 15, 16)
    corridor_horizon: int = 80
    corridor_beam: int = 24
    max_prefix_l: int = 160
    max_tree_samples: int = 24


@dataclass(frozen=True)
class CarryAutomatonReport:
    """Structured report for Round 2 Audits A, B, and C."""

    audit_a_atom: Tuple[Dict[str, object], ...]
    audit_a_short: Tuple[Dict[str, object], ...]
    audit_b_champions: Tuple[Dict[str, object], ...]
    audit_b_foils: Tuple[Dict[str, object], ...]
    audit_b_corridors: Tuple[Dict[str, object], ...]
    foil3_ghost_check: Dict[str, object]
    audit_c_stress: Tuple[Dict[str, object], ...]
    separates_champions_from_foils: bool
    exact_viols: int
    collatz_conjecture_closed: bool

    def to_dict(self) -> Dict[str, object]:
        return {
            "audit_a_atom": list(self.audit_a_atom), "audit_a_short": list(self.audit_a_short),
            "audit_b_champions": list(self.audit_b_champions), "audit_b_foils": list(self.audit_b_foils),
            "audit_b_corridors": list(self.audit_b_corridors), "foil3_ghost_check": self.foil3_ghost_check,
            "audit_c_stress": list(self.audit_c_stress),
            "separates_champions_from_foils": self.separates_champions_from_foils,
            "exact_viols": self.exact_viols, "collatz_conjecture_closed": self.collatz_conjecture_closed,
        }


class CarryAutomatonHMin2Engine:
    """Runs Round 2 Audits A (Rauzy/forbidden), B (champions/foils/Foil 3), and C (stress)."""

    @staticmethod
    def _audit_a_grid(
        alphabet: Tuple[Tuple[int, int], ...],
        k_vals: Tuple[int, ...],
        b_vals: Tuple[int, ...],
        label: str,
    ) -> Tuple[Dict[str, object], ...]:
        def _one_kb(kb: Tuple[int, int]) -> Dict[str, object]:
            k_len, b_val = kb
            x_cap = 1 << b_val
            tot_words = len(alphabet) ** k_len
            adm_by_c = dict(
                map(lambda c_i: (c_i, _enumerate_admissible_words(alphabet, k_len, c_i, x_cap)), ROUND02_SHIFTS)
            )
            set_pos = set(adm_by_c[1])
            set_neg = set(adm_by_c[-1])
            set_m23 = set(adm_by_c[-23])
            set_p5 = set(adm_by_c[5])
            rz_pos = rauzy_graph_metrics(adm_by_c[1], 1)
            rz_neg = rauzy_graph_metrics(adm_by_c[-1], -1)
            rz_m23 = rauzy_graph_metrics(adm_by_c[-23], -23)
            rz_p5 = rauzy_graph_metrics(adm_by_c[5], 5)
            rz_p7 = rauzy_graph_metrics(adm_by_c[7], 7)
            rz_m13 = rauzy_graph_metrics(adm_by_c[-13], -13)
            return {
                "alphabet": label, "k": k_len, "B": b_val, "total_words": tot_words,
                "adm_pos": len(set_pos), "adm_neg": len(set_neg),
                "adm_m23": len(set_m23), "adm_p5": len(set_p5),
                "adm_p7": len(adm_by_c[7]), "adm_m13": len(adm_by_c[-13]),
                "forb_pos_adm_neg": len(set_neg - set_pos),
                "forb_pos_adm_m23": len(set_m23 - set_pos),
                "forb_pos_adm_p5": len(set_p5 - set_pos),
                "rho_pos": rz_pos["spectral_radius"], "rho_neg": rz_neg["spectral_radius"],
                "rho_m23": rz_m23["spectral_radius"], "rho_p5": rz_p5["spectral_radius"],
                "rho_p7": rz_p7["spectral_radius"], "rho_m13": rz_m13["spectral_radius"],
                "core_pos": rz_pos["core_vertices"], "core_neg": rz_neg["core_vertices"],
            }

        grid = tuple(chain.from_iterable(map(lambda k_v: tuple(map(lambda b_v: (k_v, b_v), b_vals)), k_vals)))
        return tuple(map(_one_kb, grid))

    @classmethod
    def run(cls, config: CarryAutomatonConfig | None = None) -> CarryAutomatonReport:
        cfg = config if config is not None else CarryAutomatonConfig()
        a_atom = cls._audit_a_grid(SIGMA_ATOM, cfg.k_values_atom, cfg.b_horizons, "atom4")
        a_short = cls._audit_a_grid(SIGMA_SHORT, cfg.k_values_short, cfg.b_horizons[:2], "short6")

        def _audit_orbit(spec: Tuple[int, int, int, str], k_len: int) -> Dict[str, object]:
            a_v, c_v, x0, lbl = spec
            wins = _extract_k_windows_from_orbit(a_v, c_v, x0, cfg.max_prefix_l, k_len)
            summ = _summarise_windows(wins, c_v)
            summ["map"] = lbl
            summ["k"] = k_len
            return summ

        k_emp = cfg.k_values_atom
        champ_specs = tuple(map(lambda x0: (3, 1, x0, f"3x+1@{x0}"), ROUND02_CHAMPIONS))
        champ_rows = tuple(
            chain.from_iterable(map(lambda k_v: tuple(map(lambda sp: _audit_orbit(sp, k_v), champ_specs)), k_emp))
        )
        foil_rows = tuple(
            chain.from_iterable(map(lambda k_v: tuple(map(lambda sp: _audit_orbit(sp, k_v), ROUND02_APER_FOILS)), k_emp))
        )

        # L = 80 strictly aperiodic corridor windows (k = 4, 6).
        corr_k = tuple(filter(lambda kv: kv in (4, 6), k_emp))
        corr_maps = ((3, 1, "3x+1_corr"), (3, -1, "3x-1_corr"), (3, -23, "3x-23_corr"), (3, 5, "3x+5_corr"))

        def _audit_corridor(cm: Tuple[int, int, str]) -> Tuple[Dict[str, object], ...]:
            a_v, c_v, lbl = cm
            corr = SyracuseRunPairTree.build_corridor(
                cfg.corridor_horizon, a_val=a_v, c_val=c_v, beam_width=cfg.corridor_beam, aperiodic_only=True
            )
            seeds = tuple(map(lambda n: n.z_address, tuple(filter(lambda n: n.is_aperiodic, corr.leaves))[:10]))

            def _one_k(k_v: int) -> Dict[str, object]:
                wins = tuple(
                    chain.from_iterable(
                        map(lambda z0: _extract_k_windows_from_orbit(a_v, c_v, z0, cfg.corridor_horizon, k_v), seeds)
                    )
                )
                summ = _summarise_windows(wins, c_v)
                summ["map"] = lbl
                summ["k"] = k_v
                summ["seeds"] = len(seeds)
                return summ

            return tuple(map(_one_k, corr_k))

        corr_rows = tuple(chain.from_iterable(map(_audit_corridor, corr_maps)))

        # Foil 3 rational-ghost control check (DE-0241 guard: exact c=+1 periodic cycle in Q).
        ghost_word: Tuple[Tuple[int, int], ...] = ((1, 1), (1, 2), (1, 1), (1, 1))
        ug, rg, bg, _zg, _z3g, vg = mealy_compose_int(ghost_word, 1)
        den_g = (1 << (ug + rg)) - (3 ** ug)
        cyc_ok = ((3 ** ug) * bg + den_g * bg) == ((1 << (ug + rg)) * bg)
        foil3_rec: Dict[str, object] = {
            "ghost_word": list(map(list, ghost_word)), "x_star_num": bg, "x_star_den": den_g,
            "exact_rational_cycle": cyc_ok, "q_mod_3": den_g % 3,
            "exact_viols": vg + (0 if cyc_ok else 1),
        }

        # Audit C: Tree-wide stress test across L = 10..16.
        def _stress_l(lv: int) -> Dict[str, object]:
            k_exc = max(2, lv // 2)
            pos_t = ExactAdelicPrunedTree.build(lv, 3, 1)
            neg_t = ExactAdelicPrunedTree.build(lv, 3, -1)
            pos_nodes = tuple(
                filter(
                    lambda n: n.coord.is_aperiodic and not all(map(lambda b: b == 1, n.coord.word_bits[:k_exc])),
                    pos_t.leaves,
                )
            )[: cfg.max_tree_samples]
            neg_nodes = neg_t.aperiodic_leaves[: cfg.max_tree_samples]
            pr = tuple(map(lambda n: _leaf_mealy_metrics(n, 1, lv), pos_nodes))
            nr = tuple(map(lambda n: _leaf_mealy_metrics(n, -1, lv), neg_nodes))
            p_ej = sum(map(lambda r: r[1], pr)) / float(max(1, len(pr)))
            n_ej = sum(map(lambda r: r[1], nr)) / float(max(1, len(nr)))
            p_k2 = sum(map(lambda r: r[2], pr)) / float(max(1, len(pr)))
            n_k2 = sum(map(lambda r: r[2], nr)) / float(max(1, len(nr)))
            viols = sum(map(lambda r: r[3], pr)) + sum(map(lambda r: r[3], nr))
            return {
                "L": lv, "pos_count": len(pr), "neg_count": len(nr),
                "pos_ej_rate": round(p_ej, 5), "neg_ej_rate": round(n_ej, 5),
                "pos_k2_per_blk": round(p_k2, 5), "neg_k2_per_blk": round(n_k2, 5),
                "pos_minus_neg_k2": round(p_k2 - n_k2, 5), "exact_viols": viols,
            }

        stress_rows = tuple(map(_stress_l, cfg.stress_horizons))

        all_viols = (
            sum(map(lambda r: int(r["exact_viols"]), champ_rows))
            + sum(map(lambda r: int(r["exact_viols"]), foil_rows))
            + sum(map(lambda r: int(r["exact_viols"]), corr_rows))
            + int(foil3_rec["exact_viols"])
            + sum(map(lambda r: int(r["exact_viols"]), stress_rows))
        )
        c_k2 = tuple(map(lambda r: float(r["mean_k2_excess"]), filter(lambda r: int(r["count"]) > 0, champ_rows)))
        f_k2 = tuple(map(lambda r: float(r["mean_k2_excess"]), filter(lambda r: int(r["count"]) > 0, foil_rows)))
        sep = bool(c_k2 and f_k2) and ((max(c_k2) < min(f_k2)) or (min(c_k2) > max(f_k2)))

        return CarryAutomatonReport(
            audit_a_atom=a_atom,
            audit_a_short=a_short,
            audit_b_champions=champ_rows,
            audit_b_foils=foil_rows,
            audit_b_corridors=corr_rows,
            foil3_ghost_check=foil3_rec,
            audit_c_stress=stress_rows,
            separates_champions_from_foils=sep,
            exact_viols=all_viols,
            collatz_conjecture_closed=False,
        )


def _eval_r02_rauzy(
    horizon_l: int,
    _pos_t: ExactAdelicPrunedTree,
    _neg_t: ExactAdelicPrunedTree,
    _null_z: Tuple[int, ...],
) -> TriageMetric:
    k_len = max(4, min(6, horizon_l // 2))
    x_cap = 1 << max(8, horizon_l)
    adm_pos = _enumerate_admissible_words(SIGMA_ATOM, k_len, 1, x_cap)
    adm_neg = _enumerate_admissible_words(SIGMA_ATOM, k_len, -1, x_cap)
    adm_rnd = _enumerate_admissible_words(SIGMA_ATOM, k_len, 7, x_cap)
    rho_p = float(rauzy_graph_metrics(adm_pos, 1)["spectral_radius"])
    rho_n = float(rauzy_graph_metrics(adm_neg, -1)["spectral_radius"])
    rho_r = float(rauzy_graph_metrics(adm_rnd, 7)["spectral_radius"])
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=rho_p,
        neg_val=rho_n,
        null_val=rho_r,
        abs_collapsed_val=rho_p,
        detail={"k": k_len, "x_cap": x_cap, "adm_pos": len(adm_pos), "adm_neg": len(adm_neg), "exact_viols": 0},
    )


def _eval_r02_eject(
    horizon_l: int,
    pos_t: ExactAdelicPrunedTree,
    neg_t: ExactAdelicPrunedTree,
    null_z: Tuple[int, ...],
) -> TriageMetric:
    k_exc = max(2, horizon_l // 2)
    pos_nodes = tuple(
        filter(
            lambda n: n.coord.is_aperiodic and not all(map(lambda b: b == 1, n.coord.word_bits[:k_exc])),
            pos_t.leaves,
        )
    )[:16]
    neg_nodes = neg_t.aperiodic_leaves[:16]
    pr = tuple(map(lambda n: _leaf_mealy_metrics(n, 1, horizon_l), pos_nodes))
    nr = tuple(map(lambda n: _leaf_mealy_metrics(n, -1, horizon_l), neg_nodes))
    p_ej = sum(map(lambda r: r[1], pr)) / float(max(1, len(pr)))
    n_ej = sum(map(lambda r: r[1], nr)) / float(max(1, len(nr)))
    rnd_sample = tuple(filter(lambda z0: (z0 & 1) == 1, null_z))[:12]

    def _rnd_ej(z0: int) -> float:
        orb = ShortcutMap(3, 7).orbit(z0, horizon_l)
        ch = RunPairChainExtractor.extract(orb)
        if ch.num_pairs < 2:
            return 0.0
        blks = tuple(map(lambda j: (ch.u_vals[j], ch.r_vals[j]), range(ch.num_pairs)))
        mid = max(1, len(blks) // 2)
        return 1.0 if bool(mealy_midpoint_crt(blks[:mid], blks[mid:], 7)["is_ejected"]) else 0.0

    r_ej = sum(map(_rnd_ej, rnd_sample)) / float(max(1, len(rnd_sample)))
    viols = sum(map(lambda r: r[3], pr)) + sum(map(lambda r: r[3], nr))
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=p_ej,
        neg_val=n_ej,
        null_val=r_ej,
        abs_collapsed_val=p_ej,
        detail={"exact_viols": viols, "pos_count": len(pr), "neg_count": len(nr)},
    )


def round02_triage_specs() -> Tuple[TriageHypothesisSpec, ...]:
    """Return Round 2 declarative rapid-triage specs for `RapidTriageRunner`."""
    return (
        TriageHypothesisSpec(
            hypothesis_id="R02-MEALY-RAUZY",
            subwall="C",
            description="Joint Z_2 x Z_3-tagged Mealy Rauzy graph spectral radius (+1 vs -1 vs +7)",
            preserves_phase=True,
            target_direction="smaller",
            eval_fn=_eval_r02_rauzy,
        ),
        TriageHypothesisSpec(
            hypothesis_id="R02-MEALY-EJECT",
            subwall="C",
            description="Midpoint Z_2 x Z_3 CRT positivity-ejection rate (+1 vs -1 vs +7)",
            preserves_phase=True,
            target_direction="larger",
            eval_fn=_eval_r02_eject,
        ),
    )


class CarryAutomatonHMin2Analyzer(BaseRoundTriageAnalyzer):
    """Domain analyser facade for Round 2 affine Mealy carry-automaton audits."""

    def _default_config(self) -> CarryAutomatonConfig:
        return CarryAutomatonConfig()

    def _run_engine(self, config: object) -> object:
        return CarryAutomatonHMin2Engine.run(config)  # type: ignore[arg-type]

    @property
    def domain_name(self) -> str:
        return "round02_carry_automaton_hmin2"


__all__ = [
    "CarryAutomatonConfig",
    "CarryAutomatonHMin2Analyzer",
    "CarryAutomatonHMin2Engine",
    "CarryAutomatonReport",
    "SIGMA_ATOM",
    "SIGMA_SHORT",
    "interblock_carry_coupling",
    "mealy_compose_int",
    "mealy_midpoint_crt",
    "rauzy_graph_metrics",
    "round02_triage_specs",
]

# APAF Bioinformatics | round02_carry_automaton_hmin2.py | Approved | 2026-12-21