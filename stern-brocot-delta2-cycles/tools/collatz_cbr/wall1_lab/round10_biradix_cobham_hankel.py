"""Round 10 (Sub-wall C / Baby Problem C): 2D joint `(base-2, base-3)` trajectory matrices.

Constructs joint binary/ternary trajectory sheets `M^{(2)} in F_2^{(L+1) x W_2}` and
`M^{(3)} in F_3^{(L+1) x W_3}` across `L in [6B, 21B]` and `C_L^{aper}`, testing whether
exact bit-sliced `GF(2)`/`GF(3)` scalar/block-Hankel rank deficits or parity-stratified,
permutation-corrected cross-radix carry/digit mutual information separate `3x + 1` from
`{1, 5, 17}`-excised `3x - 1`, `3x - 23`, `3x + 5`, `3x + 13`, deep primitive (`m > 306`)
foils, `Foil 3` (`c = 9, 27`), and height-parity-matched nulls (`Null R1`, `Null R2`).
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from functools import reduce
from itertools import chain
import math
import random
from typing import Dict, Optional, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .domain_base import rref_rank_mod_or_frac, word_c_from_bits
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    BaseSymbolicTriageEngine,
    CANONICAL_APER_FOILS_4,
    CANONICAL_CHAMPIONS_9,
    DEEP_PRIMITIVE_FOILS_4,
    FOIL2_CONTROL,
    FOIL3_SCALED_CONTROLS,
    NEG1_CYCLE_POLES,
    mean_float as _mean_f,
    sample_c_map_word_z_pairs as _sample_c_map_nodes,
)
from .grid2d import base3_digits, v2, v3
from .math_primitives import Base3BitOps, InformationMetrics
from .rapid_triage import TriageHypothesisSpec, TriageMetric
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    from sympy.polys.domains import GF
    from sympy.polys.matrices import DomainMatrix
else:  # pragma: no cover - verified via dual-interpreter runs
    GF = DomainMatrix = None

EXC_NEG1_CYCLE: frozenset = NEG1_CYCLE_POLES
ROUND10_CHAMPIONS: Tuple[Tuple[int, str], ...] = CANONICAL_CHAMPIONS_9
ROUND10_CANONICAL_FOILS: Tuple[Tuple[int, int, int, str], ...] = CANONICAL_APER_FOILS_4
ROUND10_DEEP_PRIMITIVE_FOILS: Tuple[Tuple[int, int, int, str], ...] = DEEP_PRIMITIVE_FOILS_4
ROUND10_FOIL3_CONTROLS: Tuple[Tuple[int, int, int, str], ...] = FOIL3_SCALED_CONTROLS
ROUND10_FOIL2_CONTROL: Tuple[int, int, int, str] = FOIL2_CONTROL





def _pop2(val: int) -> int:
    return Base3BitOps.pop2(abs(int(val)))


def _sum3(val: int) -> int:
    return Base3BitOps.sum_digits_base3(abs(int(val)))


def _trit_width(states: Sequence[int]) -> int:
    max_x = max(states) if states else 1
    if max_x <= 0:
        return 1
    digits = base3_digits(max_x, max(1, int(math.ceil(max_x.bit_length() * 0.631)) + 2))
    return max(1, reduce(lambda best, it: (it[0] + 1) if it[1] != 0 else best, enumerate(digits), 1))


def _gf3_add(a0: int, a1: int, b0: int, b1: int) -> Tuple[int, int]:
    """Exact bit-sliced `F_3` addition: `0=(0,0), 1=(1,0), 2=(0,1)`."""
    return ((a0 & (~b0) & (~b1)) | (b0 & (~a0) & (~a1)) | (a1 & b1), (a1 & (~b0) & (~b1)) | (b1 & (~a0) & (~a1)) | (a0 & b0))


def _pack_gf3_lo_hi(digits: Sequence[int]) -> Tuple[int, int]:
    """Pack a sequence of `0/1/2` trits into `(lo, hi)` `F_3` bitmasks."""
    def _step(acc: Tuple[int, int], item: Tuple[int, int]) -> Tuple[int, int]:
        m = item[1] % 3
        return (acc[0] | (1 << item[0]), acc[1]) if m == 1 else ((acc[0], acc[1] | (1 << item[0])) if m == 2 else acc)
    return reduce(_step, enumerate(digits), (0, 0))


def gf2_rank_bitmasks(row_masks: Tuple[int, ...], n_cols: int) -> int:
    """Return exact `GF(2)` matrix rank via loop-free XOR Gaussian elimination."""
    if not row_masks or n_cols <= 0:
        return 0
    def _elim(acc: Tuple[int, Tuple[int, ...]], col: int) -> Tuple[int, Tuple[int, ...]]:
        rk, rows = acc
        bit = 1 << col
        piv_i = next(filter(lambda i: (rows[i] & bit) != 0, range(len(rows))), None)
        if piv_i is None:
            return acc
        piv = rows[piv_i]
        nxt = tuple(map(lambda r: (r ^ piv) if (r & bit) != 0 else r, map(lambda i: rows[i], filter(lambda i: i != piv_i, range(len(rows))))))
        return (rk + 1, nxt)
    return int(reduce(_elim, range(n_cols - 1, -1, -1), (0, row_masks))[0])


def gf3_rank_bitsliced(rows_lo_hi: Tuple[Tuple[int, int], ...], n_cols: int) -> int:
    """Return exact `GF(3)` matrix rank via loop-free 2-bit-per-trit Gaussian elimination."""
    if not rows_lo_hi or n_cols <= 0:
        return 0
    def _elim(acc: Tuple[int, Tuple[Tuple[int, int], ...]], col: int) -> Tuple[int, Tuple[Tuple[int, int], ...]]:
        rk, rows = acc
        bit = 1 << col
        piv_i = next(filter(lambda i: ((rows[i][0] | rows[i][1]) & bit) != 0, range(len(rows))), None)
        if piv_i is None:
            return acc
        rp0, rp1 = rows[piv_i]
        p0, p1 = (rp1, rp0) if (rp1 & bit) != 0 else (rp0, rp1)
        def _upd(rp: Tuple[int, int]) -> Tuple[int, int]:
            return _gf3_add(rp[0], rp[1], p1, p0) if (rp[0] & bit) else (_gf3_add(rp[0], rp[1], p0, p1) if (rp[1] & bit) else rp)
        return (rk + 1, tuple(map(lambda i: _upd(rows[i]), filter(lambda i: i != piv_i, range(len(rows))))))
    return int(reduce(_elim, range(n_cols - 1, -1, -1), (0, rows_lo_hi))[0])


def hankel_rank_gf2(seq: Sequence[int]) -> Tuple[int, int, float]:
    """Return `(rank, max_rank, deficit)` for the balanced `GF(2)` Hankel matrix of `seq`."""
    n = len(seq)
    if n == 0:
        return (0, 0, 0.0)
    nr, nc = (n + 1) // 2, n + 1 - ((n + 1) // 2)
    masks = tuple(map(lambda i: reduce(lambda a, j: a | ((int(seq[i + j]) & 1) << j), range(nc), 0), range(nr)))
    rk, mx = gf2_rank_bitmasks(masks, nc), min(nr, nc)
    return (rk, mx, 1.0 - (float(rk) / float(max(1, mx))))


def hankel_rank_gf3(seq: Sequence[int]) -> Tuple[int, int, float]:
    """Return `(rank, max_rank, deficit)` for the balanced `GF(3)` Hankel matrix of `seq`."""
    n = len(seq)
    if n == 0:
        return (0, 0, 0.0)
    nr, nc = (n + 1) // 2, n + 1 - ((n + 1) // 2)
    rk, mx = gf3_rank_bitsliced(tuple(map(lambda i: _pack_gf3_lo_hi(seq[i : i + nc]), range(nr))), nc), min(nr, nc)
    return (rk, mx, 1.0 - (float(rk) / float(max(1, mx))))


def block_hankel_rank_gf2(vec_seq: Sequence[Tuple[int, ...]]) -> Tuple[int, int, float]:
    """Return `(rank, max_rank, deficit)` for balanced multi-channel `GF(2)` block-Hankel."""
    n = len(vec_seq)
    if n == 0 or not vec_seq[0]:
        return (0, 0, 0.0)
    d = len(vec_seq[0])
    nr = max(1, min(n, (d * (n + 1)) // (d + 1)))
    nc = d * (n + 1 - nr)
    flat = tuple(chain.from_iterable(vec_seq))
    masks = tuple(map(lambda i: reduce(lambda a, k: a | ((int(flat[i * d + k]) & 1) << k), range(nc), 0), range(nr)))
    rk, mx = gf2_rank_bitmasks(masks, nc), min(nr, nc)
    return (rk, mx, 1.0 - (float(rk) / float(max(1, mx))))


def block_hankel_rank_gf3(vec_seq: Sequence[Tuple[int, ...]]) -> Tuple[int, int, float]:
    """Return `(rank, max_rank, deficit)` for balanced multi-channel `GF(3)` block-Hankel."""
    n = len(vec_seq)
    if n == 0 or not vec_seq[0]:
        return (0, 0, 0.0)
    d = len(vec_seq[0])
    nr = max(1, min(n, (d * (n + 1)) // (d + 1)))
    nc = d * (n + 1 - nr)
    flat = tuple(chain.from_iterable(vec_seq))
    rk, mx = gf3_rank_bitsliced(tuple(map(lambda i: _pack_gf3_lo_hi(flat[i * d : i * d + nc]), range(nr))), nc), min(nr, nc)
    return (rk, mx, 1.0 - (float(rk) / float(max(1, mx))))


@dataclass(frozen=True)
class BiRadixTrajectoryMatrix:
    """Exact 2D joint `(base-2, base-3)` shortcut trajectory matrix and step-carry vectors."""

    a_val: int; c_val: int; x0: int; horizon_l: int
    states: Tuple[int, ...]; word_bits: Tuple[int, ...]
    w2: int; w3: int; k0_v3c: int
    bin_rows: Tuple[int, ...]; ter_rows: Tuple[Tuple[int, ...], ...]
    k2_carries: Tuple[int, ...]; k3_div2_carries: Tuple[int, ...]; k3_add_carries: Tuple[int, ...]
    exact_viols: int; foil2_broken: bool


def _step_carries_exact(a_val: int, c_val: int, x_cur: int, x_nxt: int) -> Tuple[int, int, int, int]:
    """Return `(k2_carry, k3_div2_carry, k3_add_carry, viols)` for one shortcut step."""
    num_d2 = 2 * _sum3(x_nxt) - _sum3(2 * x_nxt)
    viols = 0 if (num_d2 >= 0 and (num_d2 % 2) == 0) else 1
    k3_d2 = max(0, num_d2 // 2)
    if (x_cur & 1) == 0:
        return (0, k3_d2, 0, viols)
    ax, axc = a_val * x_cur, a_val * x_cur + c_val
    k2_mul = 2 * _pop2(x_cur) - _pop2(ax)
    k2_add = (_pop2(ax) + _pop2(c_val) - _pop2(axc)) if c_val > 0 else (_pop2(axc) + _pop2(-c_val) - _pop2(ax))
    viols += int(k2_mul < 0 or k2_add < 0)
    k2_tot = max(0, k2_mul + k2_add)
    if a_val != 3:
        return (k2_tot, k3_d2, 0, viols)
    num_k3 = (_sum3(ax) + _sum3(c_val) - _sum3(axc)) if c_val > 0 else (_sum3(axc) + _sum3(-c_val) - _sum3(ax))
    viols += int(num_k3 < 0 or (num_k3 % 2) != 0)
    k3_a = max(0, num_k3 // 2)
    if c_val == 1 and (k3_a != 0 or 2 * k3_d2 != 2 * _sum3(x_nxt) - (_sum3(x_cur) + 1)):
        viols += 1
    if c_val == -1 and k3_a != (1 + v3(x_cur)):
        viols += 1
    return (k2_tot, k3_d2, k3_a, viols)


def _assemble_biradix_matrix(a_val: int, c_val: int, states: Tuple[int, ...], check_laws: bool = True) -> BiRadixTrajectoryMatrix:
    h_l = max(0, len(states) - 1)
    bits = tuple(map(lambda x: x & 1, states[:-1]))
    w2, w3 = max(1, max(map(lambda x: max(1, x.bit_length()), states))), _trit_width(states)
    k0 = v3(abs(c_val)) if (a_val == 3 and c_val != 0) else 0
    ter_rows = tuple(map(lambda x: base3_digits(x, w3), states))
    carries = tuple(map(lambda t: _step_carries_exact(a_val, c_val, states[t], states[t + 1]), range(h_l)))
    viols, f2_brk = sum(map(lambda c4: c4[3], carries)), False
    if check_laws:
        viols += sum(map(lambda t: int((states[t] & 1) != (sum(ter_rows[t]) & 1)), range(len(states))))
        if a_val == 3:
            cb = ((1 - c_val) // 2) & 1
            viols += sum(map(lambda t: int(((states[t] >> 1) & 1) != ((states[t + 1] & 1) ^ (cb if bits[t] == 1 else 0))), range(h_l)))
            viols += sum(map(lambda t: int(ter_rows[t + 1][0] != (((2 * c_val) % 3) if bits[t] == 1 else ((2 * ter_rows[t][0]) % 3))), range(h_l)))
        else:
            f2_brk = any(map(lambda t: bits[t] == 1 and ter_rows[t + 1][0] != ((2 * c_val) % 3), range(h_l)))
    return BiRadixTrajectoryMatrix(
        a_val=a_val, c_val=c_val, x0=states[0], horizon_l=h_l, states=states, word_bits=bits,
        w2=w2, w3=w3, k0_v3c=k0, bin_rows=states, ter_rows=ter_rows,
        k2_carries=tuple(map(lambda c4: c4[0], carries)), k3_div2_carries=tuple(map(lambda c4: c4[1], carries)),
        k3_add_carries=tuple(map(lambda c4: c4[2], carries)), exact_viols=int(viols), foil2_broken=bool(f2_brk),
    )


def build_biradix_trajectory_matrix(a_val: int, c_val: int, x0: int, max_steps: int = 650) -> BiRadixTrajectoryMatrix:
    """Build exact positive, aperiodic-until-return shortcut 2D `(base-2, base-3)` matrix."""
    def _step(acc: Tuple[int, list, set, bool], _t: int) -> Tuple[int, list, set, bool]:
        x_cur, out, seen, alive = acc
        if not alive:
            return acc
        x_nxt = ((a_val * x_cur + c_val) >> 1) if (x_cur & 1) == 1 else (x_cur >> 1)
        if x_nxt <= 0 or x_nxt in seen:
            return (x_nxt, out, seen, False)
        out.append(x_nxt)
        seen.add(x_nxt)
        return (x_nxt, out, seen, True)
    _, st_list, _, _ = reduce(_step, range(max(0, int(max_steps))), (int(x0), [int(x0)], {int(x0)}, True))
    return _assemble_biradix_matrix(int(a_val), int(c_val), tuple(st_list), check_laws=True)


def _rand_with_bl_and_parity(bl: int, par: int, rng: random.Random) -> int:
    return (1 if par == 1 else 2) if bl <= 1 else ((1 << (bl - 1)) + (rng.randrange(1 << (bl - 2)) << 1) + (par & 1))


def _clamp_bl_and_parity(val: int, bl: int, par: int) -> int:
    return (1 if par == 1 else 2) if bl <= 1 else ((max(1 << (bl - 1), min((1 << bl) - 1, val)) & (~1)) | (par & 1))


def build_matched_null_trajectories(mat: BiRadixTrajectoryMatrix, seed: int = 42) -> Tuple[BiRadixTrajectoryMatrix, BiRadixTrajectoryMatrix]:
    """Build height- and parity-matched `Null R1` (independent) and `Null R2` (Markov walk)."""
    base_s = seed + mat.x0 % 100003 + mat.c_val * 31
    rng1, rng2 = random.Random(base_s), random.Random(base_s + 7919)
    bls, pars = tuple(map(lambda x: max(1, x.bit_length()), mat.states)), tuple(map(lambda x: x & 1, mat.states))
    r1_st = tuple(map(lambda bp: _rand_with_bl_and_parity(bp[0], bp[1], rng1), zip(bls, pars)))
    def _r2_step(acc: Tuple[int, list], idx: int) -> Tuple[int, list]:
        raw = ((3 * acc[0] + rng2.choice((-3, -1, 1, 3, 5))) >> 1) if (acc[0] & 1) == 1 else (acc[0] >> 1)
        yn = _clamp_bl_and_parity(raw, bls[idx], pars[idx])
        acc[1].append(yn)
        return (yn, acc[1])
    _, r2_list = reduce(_r2_step, range(1, len(bls)), (r1_st[0], [r1_st[0]]))
    return (_assemble_biradix_matrix(3, 1, r1_st, check_laws=False), _assemble_biradix_matrix(3, 1, tuple(r2_list), check_laws=False))


def _pair_mi(xs: Sequence[object], ys: Sequence[object]) -> Tuple[float, float]:
    if len(xs) <= 1:
        return (0.0, 0.0)
    hx = InformationMetrics.shannon_entropy_counts(Counter(xs))
    hy = InformationMetrics.shannon_entropy_counts(Counter(ys))
    hxy = InformationMetrics.shannon_entropy_counts(Counter(zip(xs, ys)))
    mi = max(0.0, hx + hy - hxy)
    return (mi, mi / max(1e-12, min(hx, hy)) if min(hx, hy) > 1e-12 else 0.0)


def _cond_mi_strata(xs: Sequence[object], ys: Sequence[object], strata: Sequence[int]) -> Tuple[float, float]:
    n_tot = len(xs)
    if n_tot <= 1:
        return (0.0, 0.0)
    groups: Dict[int, list] = {}
    _ = tuple(map(lambda i: groups.setdefault(strata[i], []).append(i), range(n_tot)))
    parts = tuple(map(lambda idxs: (float(len(idxs)) / float(n_tot), _pair_mi(tuple(map(lambda i: xs[i], idxs)), tuple(map(lambda i: ys[i], idxs)))), groups.values()))
    return (sum(map(lambda p: p[0] * p[1][0], parts)), sum(map(lambda p: p[0] * p[1][1], parts)))


def shannon_mi_and_perm_excess(
    xs: Sequence[object], ys: Sequence[object], strata: Optional[Sequence[int]] = None,
    n_perms: int = 16, seed: int = 42,
) -> Dict[str, float]:
    """Compute exact (optionally stratified) Shannon MI minus permutation-null MI."""
    n_len = len(xs)
    if n_len <= 1:
        return {"mi": 0.0, "nmi": 0.0, "perm_null_mi": 0.0, "mi_excess": 0.0}
    if strata is None:
        mi_obs, nmi_obs = _pair_mi(xs, ys)
        def _perm_one(p_idx: int) -> float:
            y_sh = list(ys)
            random.Random(seed + p_idx * 997).shuffle(y_sh)
            return _pair_mi(xs, y_sh)[0]
        p_null = _mean_f(tuple(map(_perm_one, range(max(1, n_perms)))))
    else:
        mi_obs, nmi_obs = _cond_mi_strata(xs, ys, strata)
        groups: Dict[int, list] = {}
        _ = tuple(map(lambda i: groups.setdefault(strata[i], []).append(i), range(n_len)))
        g_vals = tuple(groups.values())
        def _perm_strat(p_idx: int) -> float:
            rng, y_sh = random.Random(seed + p_idx * 997), list(ys)
            def _shuf_g(idxs: list) -> None:
                sub = list(map(lambda i: ys[i], idxs))
                rng.shuffle(sub)
                _ = tuple(map(lambda kv: y_sh.__setitem__(idxs[kv[0]], kv[1]), enumerate(sub)))
            _ = tuple(map(_shuf_g, g_vals))
            return _cond_mi_strata(xs, y_sh, strata)[0]
        p_null = _mean_f(tuple(map(_perm_strat, range(max(1, n_perms)))))
    return {"mi": round(mi_obs, 6), "nmi": round(nmi_obs, 6), "perm_null_mi": round(p_null, 6), "mi_excess": round(mi_obs - p_null, 6)}


def _b_msb(x_val: int, off: int) -> int:
    pos = x_val.bit_length() - 1 - off
    return ((x_val >> pos) & 1) if pos >= 0 else 0


def _d_msb_pair(d_row: Tuple[int, ...]) -> Tuple[int, int]:
    hi_i = reduce(lambda best, it: it[0] if it[1] != 0 else best, enumerate(d_row), 0)
    return (d_row[hi_i], d_row[hi_i - 1] if hi_i >= 1 else 0)


def _three_bin(vals: Sequence[int]) -> Tuple[int, ...]:
    if not vals:
        return ()
    sv = sorted(vals)
    q1, q2 = sv[len(sv) // 3], sv[(2 * len(sv)) // 3]
    return tuple(map(lambda v: 0 if v < q1 else (1 if v <= q2 else 2), vals))


def _raw_biradix_metrics(mat: BiRadixTrajectoryMatrix, seed: int) -> Dict[str, float]:
    h_l = mat.horizon_l
    if h_l < 4:
        return {
            "gf2_w0_def": 0.0, "gf2_b2_def": 0.0, "gf2_b3_def": 0.0, "gf2_msb1_def": 0.0, "gf2_k2_def": 0.0, "gf2_int_def": 0.0,
            "gf3_d0_def": 0.0, "gf3_d1_def": 0.0, "gf3_d2_def": 0.0, "gf3_msb0_def": 0.0, "gf3_k3_def": 0.0, "gf3_int_def": 0.0,
            "gf2_joint_blk_def": 0.0, "gf3_joint_blk_def": 0.0, "gf2_msb_blk_def": 0.0, "gf3_msb_blk_def": 0.0,
            "sheet2_ratio": 1.0, "sheet3_ratio": 1.0, "carry_mi_excess": 0.0, "carry_mod_mi_excess": 0.0,
            "int_digit_mi_excess": 0.0, "lag1_digit_mi_excess": 0.0, "msb_mi_raw": 0.0, "msb_mi_excess": 0.0,
        }
    k0 = mat.k0_v3c
    def _trit(t: int, off: int) -> int:
        return mat.ter_rows[t][k0 + off] if (k0 + off) < mat.w3 else 0
    b2, b3 = tuple(map(lambda t: (mat.states[t] >> 2) & 1, range(h_l))), tuple(map(lambda t: (mat.states[t] >> 3) & 1, range(h_l)))
    bm1, bm2 = tuple(map(lambda t: _b_msb(mat.states[t], 1), range(h_l))), tuple(map(lambda t: _b_msb(mat.states[t], 2), range(h_l)))
    d0, d1, d2 = tuple(map(lambda t: _trit(t, 0), range(h_l))), tuple(map(lambda t: _trit(t, 1), range(h_l))), tuple(map(lambda t: _trit(t, 2), range(h_l)))
    dp = tuple(map(lambda t: _d_msb_pair(mat.ter_rows[t]), range(h_l)))
    dm0 = tuple(map(lambda p: p[0], dp))
    g2_cols = tuple(map(lambda j: hankel_rank_gf2(tuple(map(lambda t: (mat.states[t] >> j) & 1, range(h_l))))[2], range(2, min(mat.w2, 6))))
    g3_cols = tuple(map(lambda k: hankel_rank_gf3(tuple(map(lambda t: _trit(t, k), range(h_l))))[2], range(1, min(max(2, mat.w3 - k0), 5))))
    s2_rk = gf2_rank_bitmasks(mat.bin_rows, mat.w2)
    s3_rk = gf3_rank_bitsliced(tuple(map(_pack_gf3_lo_hi, mat.ter_rows)), mat.w3)
    odd_idx = tuple(filter(lambda t: mat.word_bits[t] == 1, range(h_l)))
    k2_odd, k3_odd = tuple(map(lambda t: mat.k2_carries[t], odd_idx)), tuple(map(lambda t: mat.k3_div2_carries[t], odd_idx))
    c_mi = shannon_mi_and_perm_excess(_three_bin(k2_odd), _three_bin(k3_odd), None, 16, seed)
    cm_mi = shannon_mi_and_perm_excess(tuple(map(lambda v: v & 1, k2_odd)), tuple(map(lambda v: v % 3, k3_odd)), None, 16, seed + 13)
    b23 = tuple(map(lambda t: b2[t] + 2 * b3[t], range(h_l)))
    i_mi = shannon_mi_and_perm_excess(b23, d1, mat.word_bits, 16, seed + 29)
    l_mi = shannon_mi_and_perm_excess(b23[:-1], d1[1:], mat.word_bits[:-1], 16, seed + 43)
    m_mi = shannon_mi_and_perm_excess(tuple(map(lambda t: bm1[t] + 2 * bm2[t], range(h_l))), tuple(map(lambda p: (max(1, p[0]) - 1) * 3 + p[1], dp)), mat.word_bits, 16, seed + 61)
    return {
        "gf2_w0_def": hankel_rank_gf2(mat.word_bits)[2], "gf2_b2_def": hankel_rank_gf2(b2)[2], "gf2_b3_def": hankel_rank_gf2(b3)[2],
        "gf2_msb1_def": hankel_rank_gf2(bm1)[2], "gf2_k2_def": hankel_rank_gf2(tuple(map(lambda v: v & 1, mat.k2_carries)))[2], "gf2_int_def": _mean_f(g2_cols),
        "gf3_d0_def": hankel_rank_gf3(d0)[2], "gf3_d1_def": hankel_rank_gf3(d1)[2], "gf3_d2_def": hankel_rank_gf3(d2)[2],
        "gf3_msb0_def": hankel_rank_gf3(dm0)[2], "gf3_k3_def": hankel_rank_gf3(tuple(map(lambda v: v % 3, mat.k3_div2_carries)))[2], "gf3_int_def": _mean_f(g3_cols),
        "gf2_joint_blk_def": block_hankel_rank_gf2(tuple(map(lambda t: (b2[t], d1[t] & 1), range(h_l))))[2],
        "gf3_joint_blk_def": block_hankel_rank_gf3(tuple(map(lambda t: (d1[t], b2[t]), range(h_l))))[2],
        "gf2_msb_blk_def": block_hankel_rank_gf2(tuple(map(lambda t: (bm1[t], dm0[t] & 1), range(h_l))))[2],
        "gf3_msb_blk_def": block_hankel_rank_gf3(tuple(map(lambda t: (dm0[t], bm1[t]), range(h_l))))[2],
        "sheet2_ratio": float(s2_rk) / float(max(1, min(len(mat.states), mat.w2))), "sheet3_ratio": float(s3_rk) / float(max(1, min(len(mat.states), mat.w3))),
        "carry_mi_excess": float(c_mi["mi_excess"]), "carry_mod_mi_excess": float(cm_mi["mi_excess"]),
        "int_digit_mi_excess": float(i_mi["mi_excess"]), "lag1_digit_mi_excess": float(l_mi["mi_excess"]),
        "msb_mi_raw": float(m_mi["mi"]), "msb_mi_excess": float(m_mi["mi_excess"]),
    }


def evaluate_biradix_metrics(mat: BiRadixTrajectoryMatrix, seed: int = 42) -> Dict[str, object]:
    """Evaluate all Round 10 bi-radix metrics alongside `Null R1` and `Null R2` deltas."""
    obs = _raw_biradix_metrics(mat, seed)
    r1_mat, r2_mat = build_matched_null_trajectories(mat, seed)
    r1, r2 = _raw_biradix_metrics(r1_mat, seed + 101), _raw_biradix_metrics(r2_mat, seed + 211)
    d_keys = ("gf3_joint_blk_def", "gf3_msb_blk_def", "sheet2_ratio", "sheet3_ratio", "carry_mi_excess", "int_digit_mi_excess", "msb_mi_raw")
    out: Dict[str, object] = {k: round(v, 6) for k, v in obs.items()}
    _ = tuple(map(lambda k: out.__setitem__(f"vs_r1_{k}", round(obs[k] - r1[k], 6)), d_keys))
    _ = tuple(map(lambda k: out.__setitem__(f"vs_r2_{k}", round(obs[k] - r2[k], 6)), d_keys))
    out.update({"r1_msb_mi_raw": round(r1["msb_mi_raw"], 6), "r2_msb_mi_raw": round(r2["msb_mi_raw"], 6), "r1_gf3_msb_blk_def": round(r1["gf3_msb_blk_def"], 6), "r2_gf3_msb_blk_def": round(r2["gf3_msb_blk_def"], 6)})
    return out


@dataclass(frozen=True)
class CobhamBiRadixSymbolicResult:
    """Exact verification receipt for bit-sliced `GF(2)`/`GF(3)` ranks and `K1`--`K4` laws."""

    horizon_l: int; n_aper_leaves: int; has_sympy: bool
    gf2_bitsliced_viols: int; gf3_bitsliced_viols: int; bit1_lock_viols: int
    twos_comp_refl_viols: int; trit0_scalar_hankel_viols: int; threes_comp_refl_viols: int
    parity_sum_viols: int; kummer_step_viols: int; foil2_broken: bool
    cobham_pow2_bin_rk: int; cobham_pow2_ter_rk: int; cobham_pow2_witness_ok: bool; exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "horizon_l": self.horizon_l, "n_aper_leaves": self.n_aper_leaves, "has_sympy": self.has_sympy,
            "gf2_bitsliced_viols": self.gf2_bitsliced_viols, "gf3_bitsliced_viols": self.gf3_bitsliced_viols,
            "bit1_lock_viols": self.bit1_lock_viols, "twos_comp_refl_viols": self.twos_comp_refl_viols,
            "trit0_scalar_hankel_viols": self.trit0_scalar_hankel_viols, "threes_comp_refl_viols": self.threes_comp_refl_viols,
            "parity_sum_viols": self.parity_sum_viols, "kummer_step_viols": self.kummer_step_viols,
            "foil2_broken": self.foil2_broken, "cobham_pow2_bin_rk": self.cobham_pow2_bin_rk,
            "cobham_pow2_ter_rk": self.cobham_pow2_ter_rk, "cobham_pow2_witness_ok": self.cobham_pow2_witness_ok,
            "exact_viols": self.exact_viols,
        }


def _states_from_word_z(bits: Tuple[int, ...], z_val: int, c_val: int) -> Tuple[int, ...]:
    def _step(acc: Tuple[int, list], b_t: int) -> Tuple[int, list]:
        xn = ((3 * acc[0] + c_val) >> 1) if b_t == 1 else (acc[0] >> 1)
        acc[1].append(xn)
        return (xn, acc[1])
    return tuple(reduce(_step, bits, (int(z_val), [int(z_val)]))[1])


class CobhamBiRadixSymbolicEngine(BaseSymbolicTriageEngine):
    """Surgical SymPy/stdlib verifier for bit-sliced `GF(2)`/`GF(3)` ranks & `K1`--`K4`."""

    @staticmethod
    def analyse(horizon_l: int = 8) -> CobhamBiRadixSymbolicResult:
        h_l = max(6, min(10, int(horizon_l)))
        pos_map = dict(
            map(
                lambda nd: (nd.coord.word_bits, nd),
                filter(lambda nd: nd.coord.word_bits != (1,) * h_l, ExactAdelicPrunedTree.build(h_l, 3, 1).aperiodic_leaves),
            )
        )
        neg_map = dict(
            map(
                lambda nd: (nd.coord.word_bits, nd),
                filter(lambda nd: nd.coord.z_address not in EXC_NEG1_CYCLE, ExactAdelicPrunedTree.build(h_l, 3, -1).aperiodic_leaves),
            )
        )
        common = tuple(sorted(set(pos_map.keys()) & set(neg_map.keys())))
        rng = random.Random(20261221 + h_l)
        def _chk_mat(idx: int) -> Tuple[int, int]:
            rows, cols = 6 + (idx % 4), 7 + (idx % 3)
            raw_r = tuple(map(lambda _r: tuple(map(lambda _c: rng.randrange(3), range(cols))), range(rows)))
            r2_ref = rref_rank_mod_or_frac(tuple(map(lambda r: tuple(map(lambda v: v & 1, r)), raw_r)), cols, mod_p=2)[0]
            r2_bs = gf2_rank_bitmasks(tuple(map(lambda r: reduce(lambda a, j: a | ((r[j] & 1) << j), range(cols), 0), raw_r)), cols)
            r3_ref = rref_rank_mod_or_frac(raw_r, cols, mod_p=3)[0]
            r3_bs = gf3_rank_bitsliced(tuple(map(_pack_gf3_lo_hi, raw_r)), cols)
            sp2_b, sp3_b = 0, 0
            if HAS_SYMPY and DomainMatrix is not None and GF is not None:
                f2, f3 = GF(2), GF(3)
                sp2_b = int(DomainMatrix(list(map(lambda r: list(map(lambda v: f2(v & 1), r)), raw_r)), (rows, cols), f2).rank() != r2_bs)
                sp3_b = int(DomainMatrix(list(map(lambda r: list(map(lambda v: f3(v), r)), raw_r)), (rows, cols), f3).rank() != r3_bs)
            return (int(r2_ref != r2_bs) + sp2_b, int(r3_ref != r3_bs) + sp3_b)
        m_chks = tuple(map(_chk_mat, range(6)))
        g2_v, g3_v = sum(map(lambda p: p[0], m_chks)), sum(map(lambda p: p[1], m_chks))
        def _chk_leaf(wb: Tuple[int, ...]) -> Tuple[int, int, int, int, int, int]:
            sp_st = _states_from_word_z(wb, pos_map[wb].coord.z_address, 1)
            sn_st = _states_from_word_z(wb, neg_map[wb].coord.z_address, -1)
            mp, mn = _assemble_biradix_matrix(3, 1, sp_st, True), _assemble_biradix_matrix(3, -1, sn_st, True)
            tw_v = sum(map(lambda t: sum(map(lambda j: int(((sn_st[t] >> j) & 1) != (((sp_st[t] >> j) & 1) ^ (1 if j > v2(sp_st[t]) else 0))), range(h_l - t))), range(h_l)))
            t0_v = int(hankel_rank_gf3(tuple(map(lambda r: r[0], mp.ter_rows[1:])))[0] != hankel_rank_gf3(tuple(map(lambda r: r[0], mn.ter_rows[1:])))[0])
            def _t_th(t: int) -> int:
                mt = sum(wb[:t])
                if mt < 2:
                    return 0
                dp, dn = base3_digits(sp_st[t], mt), base3_digits(sn_st[t], mt)
                return sum(map(lambda k: int(dn[k] != (2 - dp[k])), range(1, mt)))
            th_v = sum(map(_t_th, range(1, h_l + 1)))
            pa_v = sum(map(lambda t: int((sp_st[t] & 1) != (sum(base3_digits(sp_st[t], mp.w3)) & 1)), range(h_l + 1)))
            ku_v = sum(map(lambda t: _step_carries_exact(3, 1, sp_st[t], sp_st[t + 1])[3], range(h_l)))
            return (mp.exact_viols + mn.exact_viols, tw_v, t0_v, th_v, pa_v, ku_v)
        l_chks = tuple(map(_chk_leaf, common))
        f2_m = build_biradix_trajectory_matrix(5, 1, 7, 120)
        p2_bin_rk = hankel_rank_gf2(tuple(map(lambda t: ((1 << t) >> t) & 1, range(20))))[0]
        p2_ter_rk = hankel_rank_gf3(base3_digits(1 << 20, _trit_width((1 << 20,))))[0]
        p2_ok = bool(p2_bin_rk == 1 and p2_ter_rk >= 5)
        b1_t, tw_t, t0_t = sum(map(lambda x: x[0], l_chks)), sum(map(lambda x: x[1], l_chks)), sum(map(lambda x: x[2], l_chks))
        th_t, pa_t, ku_t = sum(map(lambda x: x[3], l_chks)), sum(map(lambda x: x[4], l_chks)), sum(map(lambda x: x[5], l_chks)) + f2_m.exact_viols
        tot_v = g2_v + g3_v + b1_t + tw_t + t0_t + th_t + pa_t + ku_t + int(not p2_ok) + int(not f2_m.foil2_broken)
        return CobhamBiRadixSymbolicResult(
            horizon_l=h_l, n_aper_leaves=len(common), has_sympy=HAS_SYMPY,
            gf2_bitsliced_viols=g2_v, gf3_bitsliced_viols=g3_v, bit1_lock_viols=b1_t,
            twos_comp_refl_viols=tw_t, trit0_scalar_hankel_viols=t0_t, threes_comp_refl_viols=th_t,
            parity_sum_viols=pa_t, kummer_step_viols=ku_t, foil2_broken=f2_m.foil2_broken,
            cobham_pow2_bin_rk=p2_bin_rk, cobham_pow2_ter_rk=p2_ter_rk, cobham_pow2_witness_ok=p2_ok, exact_viols=tot_v,
        )


def orbit_cobham_biradix_trace(a_val: int, c_val: int, x0: int, max_steps: int = 650, seed: int = 42) -> Dict[str, object]:
    """Build 2D bi-radix trajectory matrix and matched-null audit for one orbit."""
    mat = build_biradix_trajectory_matrix(a_val, c_val, x0, max_steps=max_steps)
    return dict(
        evaluate_biradix_metrics(mat, seed=seed),
        a_val=a_val, c_val=c_val, x0=x0, horizon_l=mat.horizon_l, w2=mat.w2, w3=mat.w3, k0_v3c=mat.k0_v3c,
        k3_add_mean=round(_mean_f(tuple(map(float, mat.k3_add_carries))), 6), exact_viols=mat.exact_viols, foil2_broken=mat.foil2_broken,
    )





def _agg_tree_group(pairs: Sequence[Tuple[Tuple[int, ...], int]], c_val: int, seed: int) -> Dict[str, object]:
    if not pairs:
        return {"n": 0, "gf3_blk": 0.0, "gf2_blk": 0.0, "gf3_msb_blk": 0.0, "carry_mi_ex": 0.0, "int_mi_ex": 0.0, "msb_mi_raw": 0.0, "vs_r1_msb_mi": 0.0, "vs_r1_gf3_msb": 0.0, "sheet3": 0.0, "exact_viols": 0}
    def _one(ip: Tuple[int, Tuple[Tuple[int, ...], int]]) -> Tuple[Dict[str, object], int]:
        mat = _assemble_biradix_matrix(3, c_val, _states_from_word_z(ip[1][0], ip[1][1], c_val), check_laws=False)
        return (evaluate_biradix_metrics(mat, seed=seed + ip[0] * 17), mat.exact_viols)
    res = tuple(map(_one, enumerate(pairs)))
    evs = tuple(map(lambda p: p[0], res))
    def _avg(k: str) -> float:
        return round(_mean_f(tuple(map(lambda d: float(d[k]), evs))), 6)
    return {
        "n": len(evs), "gf3_blk": _avg("gf3_joint_blk_def"), "gf2_blk": _avg("gf2_joint_blk_def"), "gf3_msb_blk": _avg("gf3_msb_blk_def"),
        "carry_mi_ex": _avg("carry_mi_excess"), "int_mi_ex": _avg("int_digit_mi_excess"), "msb_mi_raw": _avg("msb_mi_raw"),
        "vs_r1_msb_mi": _avg("vs_r1_msb_mi_raw"), "vs_r1_gf3_msb": _avg("vs_r1_gf3_msb_blk_def"), "sheet3": _avg("sheet3_ratio"),
        "exact_viols": sum(map(lambda p: p[1], res)),
    }


def tree_cobham_biradix_audit(horizons: Sequence[int] = (8, 10, 12, 14, 16, 18), max_sample: int = 128, seed: int = 42) -> Dict[str, object]:
    """Audit `C_L^{aper}` and low-`z_L` tubes across `L = 8..18` against matched nulls."""
    rng = random.Random(seed)
    def _one_h(h_l: int) -> Dict[str, object]:
        pos, neg = _sample_c_map_nodes(1, h_l, max_sample, rng, False), _sample_c_map_nodes(-1, h_l, max_sample, rng, True)
        f23, f5, f13 = _sample_c_map_nodes(-23, h_l, max_sample, rng), _sample_c_map_nodes(5, h_l, max_sample, rng), _sample_c_map_nodes(13, h_l, max_sample, rng)
        rnd = tuple(map(lambda p: (p[0], (rng.randrange(1 << (h_l - 1)) << 1) | 1), pos))
        cut = 1 << (h_l // 2)
        b_s = seed + h_l * 100
        return {
            "L": h_l, "pos_ap": _agg_tree_group(pos, 1, b_s), "neg_ap": _agg_tree_group(neg, -1, b_s + 1),
            "f23_ap": _agg_tree_group(f23, -23, b_s + 2), "f5_ap": _agg_tree_group(f5, 5, b_s + 3),
            "f13_ap": _agg_tree_group(f13, 13, b_s + 4), "rnd_odd": _agg_tree_group(rnd, 1, b_s + 5),
            "pos_lowz": _agg_tree_group(tuple(filter(lambda p: p[1] < cut, pos)), 1, b_s + 6),
            "neg_lowz": _agg_tree_group(tuple(filter(lambda p: p[1] < cut, neg)), -1, b_s + 7),
        }
    rows = tuple(map(_one_h, horizons))
    return {"horizons": list(horizons), "rows": list(rows), "exact_viols": sum(map(lambda r: int(r["pos_ap"]["exact_viols"]) + int(r["neg_ap"]["exact_viols"]), rows))}


@dataclass(frozen=True)
class CobhamBiRadixConfig:
    """Configuration for full-scale Round 10 2D bi-radix synchronisation audit."""

    tree_horizons: Tuple[int, ...] = (8, 10, 12, 14, 16, 18)
    max_sample: int = 128; include_deep_foils: bool = True; max_orbit_steps: int = 650; seed: int = 42


@dataclass(frozen=True)
class CobhamBiRadixReport:
    """Structured Round 10 report payload."""

    symbolic: Dict[str, object]; champions: Tuple[Dict[str, object], ...]
    canonical_foils: Tuple[Dict[str, object], ...]; deep_foils: Tuple[Dict[str, object], ...]
    foil3_controls: Tuple[Dict[str, object], ...]; foil2_control: Dict[str, object]
    tree_audit: Dict[str, object]; foil2_separated: bool; separates_champions_from_foils: bool
    exact_viols: int; collatz_conjecture_closed: bool = False

    def to_dict(self) -> Dict[str, object]:
        return {
            "symbolic": self.symbolic, "champions": list(self.champions), "canonical_foils": list(self.canonical_foils),
            "deep_foils": list(self.deep_foils), "foil3_controls": list(self.foil3_controls), "foil2_control": self.foil2_control,
            "tree_audit": self.tree_audit, "foil2_separated": self.foil2_separated,
            "separates_champions_from_foils": self.separates_champions_from_foils,
            "exact_viols": self.exact_viols, "collatz_conjecture_closed": self.collatz_conjecture_closed,
        }


class CobhamBiRadixEngine:
    """Full-scale orchestrator for Round 10 2D `(base-2, base-3)` Cobham audits."""

    @staticmethod
    def run(config: CobhamBiRadixConfig | None = None) -> CobhamBiRadixReport:
        cfg = config if config is not None else CobhamBiRadixConfig()
        sym = CobhamBiRadixSymbolicEngine.analyse(8)
        champs = tuple(map(lambda cs: dict(orbit_cobham_biradix_trace(3, 1, cs[0], cfg.max_orbit_steps, cfg.seed), label=cs[1]), ROUND10_CHAMPIONS))
        c_foils = tuple(map(lambda fs: dict(orbit_cobham_biradix_trace(fs[0], fs[1], fs[2], cfg.max_orbit_steps, cfg.seed), label=fs[3]), ROUND10_CANONICAL_FOILS))
        d_foils = tuple(map(lambda fs: dict(orbit_cobham_biradix_trace(fs[0], fs[1], fs[2], cfg.max_orbit_steps, cfg.seed), label=fs[3]), ROUND10_DEEP_PRIMITIVE_FOILS)) if cfg.include_deep_foils else ()
        f3 = tuple(map(lambda fs: dict(orbit_cobham_biradix_trace(fs[0], fs[1], fs[2], cfg.max_orbit_steps, cfg.seed), label=fs[3]), ROUND10_FOIL3_CONTROLS))
        f2 = dict(orbit_cobham_biradix_trace(ROUND10_FOIL2_CONTROL[0], ROUND10_FOIL2_CONTROL[1], ROUND10_FOIL2_CONTROL[2], min(200, cfg.max_orbit_steps), cfg.seed), label=ROUND10_FOIL2_CONTROL[3])
        t_aud = tree_cobham_biradix_audit(cfg.tree_horizons, max_sample=cfg.max_sample, seed=cfg.seed)
        viols = sym.exact_viols + int(t_aud["exact_viols"]) + sum(map(lambda o: int(o["exact_viols"]), champs + c_foils + d_foils + f3 + (f2,)))
        cv, fv = tuple(map(lambda o: float(o["gf3_joint_blk_def"]), champs)), tuple(map(lambda o: float(o["gf3_joint_blk_def"]), c_foils + d_foils))
        sep = bool(cv and fv and (max(cv) < min(fv) or min(cv) > max(fv)))
        return CobhamBiRadixReport(
            symbolic=sym.to_dict(), champions=champs, canonical_foils=c_foils, deep_foils=d_foils,
            foil3_controls=f3, foil2_control=f2, tree_audit=t_aud, foil2_separated=bool(f2["foil2_broken"]),
            separates_champions_from_foils=sep, exact_viols=viols, collatz_conjecture_closed=False,
        )


class CobhamBiRadixAnalyzer(BaseRoundTriageAnalyzer):
    """Domain analyser facade for Round 10 2D `(base-2, base-3)` Cobham trajectory audits."""

    def _default_config(self) -> CobhamBiRadixConfig:
        return CobhamBiRadixConfig()

    def _run_engine(self, config: object) -> object:
        return CobhamBiRadixEngine.run(config)  # type: ignore[arg-type]

    @property
    def domain_name(self) -> str:
        return "round10_biradix_cobham_hankel"


def _triage_r10_metric(l_v: int, pos_tree: ExactAdelicPrunedTree, neg_tree: ExactAdelicPrunedTree, null_zs: Tuple[int, ...], mode: str) -> TriageMetric:
    pos_p = tuple(filter(lambda p: p[0] != (1,) * l_v, map(lambda nd: (nd.coord.word_bits, nd.coord.z_address), pos_tree.aperiodic_leaves)))
    neg_p = tuple(filter(lambda p: p[1] not in EXC_NEG1_CYCLE, map(lambda nd: (nd.coord.word_bits, nd.coord.z_address), neg_tree.aperiodic_leaves)))
    if mode == "lowz_msb":
        cut = 1 << (l_v // 2)
        pos_p, neg_p = tuple(filter(lambda p: p[1] < cut, pos_p)), tuple(filter(lambda p: p[1] < cut, neg_p))
    cap, rng = 64, random.Random(1000 + l_v * 17)
    p_use = tuple(rng.sample(list(pos_p), cap)) if len(pos_p) > cap else pos_p
    n_use = tuple(rng.sample(list(neg_p), cap)) if len(neg_p) > cap else neg_p
    r_use = tuple(zip(map(lambda p: p[0], p_use), null_zs[: len(p_use)])) if (p_use and null_zs) else ()
    def _sc(pair: Tuple[Tuple[int, ...], int], c_v: int, idx: int) -> float:
        ev = evaluate_biradix_metrics(_assemble_biradix_matrix(3, c_v, _states_from_word_z(pair[0], pair[1], c_v), False), seed=1000 + l_v * 31 + idx)
        return float(ev["gf3_joint_blk_def"]) if mode == "gf3_blk" else (float(ev["carry_mi_excess"]) if mode == "carry_mi" else float(ev["vs_r1_gf3_msb_blk_def"]) + float(ev["vs_r1_msb_mi_raw"]))
    pv, nv, rv = _mean_f(tuple(map(lambda ip: _sc(ip[1], 1, ip[0]), enumerate(p_use)))), _mean_f(tuple(map(lambda ip: _sc(ip[1], -1, ip[0]), enumerate(n_use)))), _mean_f(tuple(map(lambda ip: _sc(ip[1], 1, ip[0]), enumerate(r_use))))
    return TriageMetric(horizon_l=l_v, pos_val=pv, neg_val=nv, null_val=rv, abs_collapsed_val=abs(pv - nv), detail={"n_pos": len(p_use), "n_neg": len(n_use)})


def round10_triage_specs() -> Tuple[TriageHypothesisSpec, ...]:
    """Return the 3 Round 10 rapid-triage hypothesis specifications."""
    return (
        TriageHypothesisSpec(hypothesis_id="R10-COBHAM-GF3-BLOCK-HANKEL", subwall="C", description="Joint GF(3) block-Hankel rank deficit of (d_t(k0+1), b_t(2)) across C_L^{aper}", preserves_phase=True, target_direction="larger", eval_fn=lambda l_v, pt, nt, nz: _triage_r10_metric(l_v, pt, nt, nz, "gf3_blk")),
        TriageHypothesisSpec(hypothesis_id="R10-COBHAM-CARRY-MI", subwall="C", description="Parity-stratified permutation-corrected cross-radix carry MI excess across C_L^{aper}", preserves_phase=True, target_direction="larger", eval_fn=lambda l_v, pt, nt, nz: _triage_r10_metric(l_v, pt, nt, nz, "carry_mi")),
        TriageHypothesisSpec(hypothesis_id="R10-COBHAM-LOWZ-MSB-SYNC", subwall="C", description="Low-z_L tube MSB joint block-Hankel deficit & MSB MI excess over Null R1", preserves_phase=True, target_direction="larger", eval_fn=lambda l_v, pt, nt, nz: _triage_r10_metric(l_v, pt, nt, nz, "lowz_msb")),
    )


__all__ = [
    "BiRadixTrajectoryMatrix", "CobhamBiRadixAnalyzer", "CobhamBiRadixConfig", "CobhamBiRadixEngine",
    "CobhamBiRadixReport", "CobhamBiRadixSymbolicEngine", "CobhamBiRadixSymbolicResult",
    "EXC_NEG1_CYCLE", "ROUND10_CANONICAL_FOILS", "ROUND10_CHAMPIONS", "ROUND10_DEEP_PRIMITIVE_FOILS",
    "ROUND10_FOIL2_CONTROL", "ROUND10_FOIL3_CONTROLS", "block_hankel_rank_gf2", "block_hankel_rank_gf3",
    "build_biradix_trajectory_matrix", "build_matched_null_trajectories", "evaluate_biradix_metrics",
    "gf2_rank_bitmasks", "gf3_rank_bitsliced", "hankel_rank_gf2", "hankel_rank_gf3",
    "orbit_cobham_biradix_trace", "round10_triage_specs", "shannon_mi_and_perm_excess", "tree_cobham_biradix_audit",
]

# APAF Bioinformatics | round10_biradix_cobham_hankel.py | Approved | 2026-12-21
