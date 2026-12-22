"""Reusable zero-loop NAF_2 and balanced-ternary (BT_3) numeration and transfer-LP primitives.

AST-auditable zero-loop, Python 3.9.6-safe (`bin().count("1")`, no `slots=True`), and guards
optional `sympy`/`scipy` imports so `/usr/bin/python3` passes cleanly without third-party packages.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain, takewhile
import math
import random
from typing import Dict, List, Optional, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree
from .bit_polytope_cuts_ops import (
    HAS_NUMPY_SCIPY,
    HAS_SCIPY,
    HAS_SYMPY,
    exact_frac_farkas_verify,
    solve_polytope_lp_robust,
)
from .grid2d import v2, v3
from .math_primitives import InformationMetrics
from .overnight_common import pearson_corr as _oc_pearson_corr, pop2 as _pop2
from .round_triage_common import BaseSymbolicTriageEngine, NEG1_CYCLE_POLES, mean_float

if HAS_SYMPY:
    from sympy import Matrix, Rational
else:  # pragma: no cover - verified via dual-interpreter runs
    Matrix = Rational = None  # type: ignore[assignment]

LOG2_3: float = math.log2(3.0)
INV_LOG2_3: float = 1.0 / LOG2_3
QUANT_SCALE: int = 10000
FLOAT_LP_MARGIN_FLOOR: float = 1e-4

CORE_FEATURE_NAMES: Tuple[str, ...] = (
    "dw_naf", "dw_bt", "sig_naf_int_norm", "sig_bt_int_norm", "naf_opp_frac",
    "bt_ann_frac", "naf_gap_mean", "bt_odd_even_gap_diff", "naf_w_dens", "bt_w_dens",
)

SIGNED_DIGIT_STRIPPED_ORBIT_METRICS: Tuple[str, ...] = (
    "dw_naf_mean", "dw_bt_mean", "dw_naf_slope", "dw_bt_slope", "corr_dw_naf_bt",
    "corr_step_dw_naf_bt", "sig_naf_int_mean", "sig_bt_int_mean", "corr_sig_int_naf_bt",
    "prod_sig_int_mean", "odd_wave_flux_mean", "naf_gap_mean", "naf_gap_entropy",
    "naf_opp_frac", "bt_gap_mean", "bt_odd_even_gap_diff", "bt_ann_frac", "corr_gap_naf_bt",
)

NULL_DELTA_KEYS: Tuple[str, ...] = (
    "dw_naf_mean", "dw_bt_mean", "corr_dw_naf_bt", "sig_naf_int_mean", "sig_bt_int_mean",
    "corr_sig_int_naf_bt", "odd_wave_flux_mean", "naf_gap_mean", "bt_odd_even_gap_diff", "bt_ann_frac",
)

__all__ = (
    "CORE_FEATURE_NAMES", "HAS_NUMPY_SCIPY", "HAS_SCIPY", "HAS_SYMPY", "NULL_DELTA_KEYS",
    "SIGNED_DIGIT_STRIPPED_ORBIT_METRICS", "SignedDigitSymbolicEngine", "SignedDigitSymbolicResult",
    "analyse_signed_digit_orbit", "bt3_div2_carry_trace", "bt3_zero_gaps",
    "build_matched_null_states", "extract_state_signed_features", "from_bt3", "from_naf2",
    "naf2_zero_gaps", "orbit_feature_matrix", "signed_digit_karp_mean_cycle",
    "signed_digit_state_id", "solve_signed_digit_descent_lp", "solve_signed_digit_transfer_lp",
    "to_bt3", "to_naf2",
)


def _strip_trailing_zeros(digits: Sequence[int]) -> Tuple[int, ...]:
    hi = reduce(lambda best, it: it[0] if it[1] != 0 else best, enumerate(digits), -1)
    return tuple(digits[: hi + 1]) if hi >= 0 else ()


def to_naf2(n: int) -> Tuple[int, ...]:
    """Return exact LSB-first Non-Adjacent Form `NAF_2(n)` in `{-1, 0, +1}` via Proth bit diff."""
    val = int(n)
    if val == 0:
        return ()
    mag = abs(val)
    a_val, b_val = (3 * mag) >> 1, mag >> 1
    sgn = 1 if val > 0 else -1
    raw = tuple(map(lambda i: sgn * (((a_val >> i) & 1) - ((b_val >> i) & 1)), range(a_val.bit_length())))
    return _strip_trailing_zeros(raw)


def from_naf2(digits: Sequence[int]) -> int:
    """Reconstruct signed integer from LSB-first `NAF_2` digits."""
    return reduce(lambda acc, it: acc + (int(it[1]) << it[0]), enumerate(digits), 0)


def to_bt3(n: int) -> Tuple[int, ...]:
    """Return exact LSB-first balanced ternary `BT_3(n)` in `{-1, 0, +1}` (loop-free)."""
    val = int(n)
    if val == 0:
        return ()
    mag = abs(val)
    sgn = 1 if val > 0 else -1
    max_len = int(math.ceil(mag.bit_length() * INV_LOG2_3)) + 4

    def _step(st: Tuple[int, int], _idx: int) -> Tuple[int, int]:
        cur = st[0]
        if cur == 0:
            return (0, -9)
        rem = cur % 3
        if rem == 2:
            return ((cur + 1) // 3, -1)
        return ((cur - rem) // 3, rem)

    stream = takewhile(lambda st: st[1] != -9, list(accumulate(range(max_len), _step, initial=(mag, 0)))[1:])
    return tuple(map(lambda st: sgn * st[1], stream))


def from_bt3(digits: Sequence[int]) -> int:
    """Reconstruct signed integer from LSB-first balanced ternary digits."""
    return reduce(lambda acc, d: acc * 3 + int(d), reversed(digits), 0)


def _bt3_div2_step(st: Tuple[int, int], trit: int) -> Tuple[int, int]:
    """One LSB-to-MSB step of `2 s_j + c_j = t_j + 3 c_{j+1}` returning `(carry_out, s_j)`."""
    rhs = int(trit) - st[0]
    if rhs == -1:
        return (1, 1)
    if rhs == 1:
        return (-1, -1)
    return (0, rhs // 2)


def _bt3_gap_stats_raw(digits: Sequence[int]) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], int, int]:
    """Return `(all_gaps, odd_gaps, even_gaps, opp_ann_pairs, total_pairs)` over nonzero positions."""
    nz = tuple(filter(lambda it: it[1] != 0, enumerate(digits)))
    if len(nz) < 2:
        return ((), (), (), 0, 0)
    all_gaps = tuple(map(lambda i: nz[i + 1][0] - nz[i][0] - 1, range(len(nz) - 1)))
    odd_gaps = tuple(map(lambda i: all_gaps[i], range(0, len(all_gaps), 2)))
    even_gaps = tuple(map(lambda i: all_gaps[i], range(1, len(all_gaps), 2)))
    n_pairs = len(nz) // 2
    opp_ann = sum(map(lambda p: int(nz[2 * p + 1][1] == -nz[2 * p][1]), range(n_pairs)))
    return (all_gaps, odd_gaps, even_gaps, opp_ann, n_pairs)


def bt3_div2_carry_trace(bt_digits: Sequence[int]) -> Dict[str, object]:
    """Trace the exact 3-state `BT_3` division-by-2 LSB-to-MSB carry transducer."""
    raw = list(accumulate(bt_digits, _bt3_div2_step, initial=(0, 0)))[1:]
    carries = tuple(map(lambda st: st[0], raw))
    quot_raw = tuple(map(lambda st: st[1], raw))
    quot_digits = _strip_trailing_zeros(quot_raw)
    final_carry = carries[-1] if carries else 0
    nz = tuple(filter(lambda it: it[1] != 0, enumerate(bt_digits)))
    all_gaps, odd_gaps, even_gaps, opp_ann, n_pairs = _bt3_gap_stats_raw(bt_digits)
    sig_in = sum(map(int, bt_digits))
    pred_dw = sum(odd_gaps) - opp_ann
    ds_shift = sum(map(lambda p: (-nz[2 * p][1]) * (odd_gaps[p] + 1), range(n_pairs)))
    pred_dsigma = (-(sig_in // 2) + ds_shift) if (final_carry == 0 and (sig_in & 1) == 0) else 0
    return {
        "quot_digits": quot_digits, "carries": carries, "final_carry": final_carry,
        "carry_flux": sum(carries), "all_gaps": all_gaps, "odd_gaps": odd_gaps,
        "even_gaps": even_gaps, "opp_sign_annihilations": opp_ann, "n_pairs": n_pairs,
        "pred_dw_bt": pred_dw, "pred_dsigma_bt": pred_dsigma,
    }


def naf2_zero_gaps(naf_digits: Sequence[int]) -> Tuple[Tuple[int, ...], float]:
    """Return `(zero_gaps, opp_sign_frac)` between consecutive nonzero `NAF_2` digits."""
    nz = tuple(filter(lambda it: it[1] != 0, enumerate(naf_digits)))
    if len(nz) < 2:
        return ((), 0.0)
    gaps = tuple(map(lambda i: nz[i + 1][0] - nz[i][0] - 1, range(len(nz) - 1)))
    opp = sum(map(lambda i: int(nz[i + 1][1] == -nz[i][1]), range(len(nz) - 1)))
    return (gaps, float(opp) / float(len(nz) - 1))


def bt3_zero_gaps(bt_digits: Sequence[int], strip_k0: int = 0) -> Dict[str, object]:
    """Return `BT_3` zero-gap spectra after stripping `strip_k0` leading zero trits."""
    core = bt_digits[strip_k0:] if (strip_k0 > 0 and strip_k0 < len(bt_digits)) else tuple(bt_digits)
    all_gaps, odd_gaps, even_gaps, opp_ann, n_pairs = _bt3_gap_stats_raw(core)
    m_odd = mean_float(tuple(map(float, odd_gaps)))
    m_even = mean_float(tuple(map(float, even_gaps)))
    return {
        "all_gaps": all_gaps, "odd_gaps": odd_gaps, "even_gaps": even_gaps,
        "gap_mean": mean_float(tuple(map(float, all_gaps))), "odd_minus_even_gap": m_odd - m_even,
        "opp_sign_ann_frac": (float(opp_ann) / float(n_pairs)) if n_pairs > 0 else 0.0,
    }


def _rand_with_bl_and_parity(bl: int, par: int, rng: random.Random) -> int:
    return (1 if par == 1 else 2) if bl <= 1 else ((1 << (bl - 1)) + (rng.randrange(1 << (bl - 2)) << 1) + (par & 1))


def _clamp_bl_and_parity(val: int, bl: int, par: int) -> int:
    return (1 if par == 1 else 2) if bl <= 1 else ((max(1 << (bl - 1), min((1 << bl) - 1, val)) & (~1)) | (par & 1))


def build_matched_null_states(
    states: Tuple[int, ...],
    c_val: int,
    seed: int = 42,
) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    """Build height- and parity-matched `Null R1` (independent) and `Null R2` (Markov walk)."""
    if not states:
        return ((), ())
    base_s = seed + (states[0] % 100003) + c_val * 31
    rng1, rng2 = random.Random(base_s), random.Random(base_s + 7919)
    bls = tuple(map(lambda x: max(1, x.bit_length()), states))
    pars = tuple(map(lambda x: x & 1, states))
    r1_st = tuple(map(lambda bp: _rand_with_bl_and_parity(bp[0], bp[1], rng1), zip(bls, pars)))

    def _r2_step(acc: Tuple[int, list], idx: int) -> Tuple[int, list]:
        raw = ((3 * acc[0] + rng2.choice((-3, -1, 1, 3, 5))) >> 1) if (acc[0] & 1) == 1 else (acc[0] >> 1)
        yn = _clamp_bl_and_parity(raw, bls[idx], pars[idx])
        acc[1].append(yn)
        return (yn, acc[1])

    _, r2_list = reduce(_r2_step, range(1, len(bls)), (r1_st[0], [r1_st[0]]))
    return (r1_st, tuple(r2_list))


def _linear_slope(ys: Sequence[float]) -> float:
    n = len(ys)
    if n < 2:
        return 0.0
    mx = 0.5 * float(n - 1)
    my = sum(ys) / float(n)
    num = sum(map(lambda iy: (float(iy[0]) - mx) * (iy[1] - my), enumerate(ys)))
    den = sum(map(lambda i: (float(i) - mx) ** 2, range(n)))
    return (num / den) if den > 1e-18 else 0.0


def _naf_weight_and_int_sig(naf: Sequence[int]) -> Tuple[int, int, int]:
    """Return `(weight, raw_sigma, interior_sigma)` stripping LSB `d_0` and MSB `+1`."""
    w_naf = sum(map(abs, naf))
    raw_s = sum(naf)
    d0 = naf[0] if naf else 0
    return (w_naf, raw_s, raw_s - d0 - 1)


def _bt3_weight_and_int_sig(bt: Sequence[int], strip_k0: int = 0) -> Tuple[int, int, int]:
    """Return `(weight, raw_sigma, interior_sigma)` stripping `strip_k0` zeros, `t_{k0}`, and MSB `+1`."""
    core = bt[strip_k0:] if (strip_k0 > 0 and strip_k0 < len(bt)) else tuple(bt)
    w_bt = sum(map(abs, core))
    raw_s = sum(core)
    t0 = core[0] if core else 0
    return (w_bt, raw_s, raw_s - t0 - 1)


def extract_state_signed_features(x_val: int, k0_v3c: int = 0) -> Dict[str, float]:
    """Extract the 10 `K1`--`K4`-stripped joint `(NAF_2, BT_3)` features for one positive integer."""
    xv = max(1, int(x_val))
    l2 = math.log2(float(xv))
    l3 = max(0.0, l2 * INV_LOG2_3 - float(k0_v3c))
    naf = to_naf2(xv)
    bt = to_bt3(xv)
    w_naf, _, sig_naf_int = _naf_weight_and_int_sig(naf)
    w_bt, _, sig_bt_int = _bt3_weight_and_int_sig(bt, k0_v3c)
    naf_gaps, naf_opp = naf2_zero_gaps(naf)
    bt_g = bt3_zero_gaps(bt, k0_v3c)
    len_n = float(max(1, len(naf)))
    len_b = float(max(1, len(bt) - k0_v3c))
    return {
        "dw_naf": float(w_naf) - (l2 / 3.0),
        "dw_bt": float(w_bt) - (2.0 * l3 / 3.0),
        "sig_naf_int_norm": float(sig_naf_int) / math.sqrt(max(1.0, l2)),
        "sig_bt_int_norm": float(sig_bt_int) / math.sqrt(max(1.0, l3)),
        "naf_opp_frac": float(naf_opp),
        "bt_ann_frac": float(bt_g["opp_sign_ann_frac"]),
        "naf_gap_mean": mean_float(tuple(map(float, naf_gaps))),
        "bt_odd_even_gap_diff": float(bt_g["odd_minus_even_gap"]),
        "naf_w_dens": float(w_naf) / len_n,
        "bt_w_dens": float(w_bt) / len_b,
    }


def orbit_feature_matrix(states: Sequence[int], k0_v3c: int = 0) -> Tuple[Tuple[float, ...], ...]:
    """Return tuple of 10-dim stripped signed-digit feature vectors along `states`."""
    def _vec(xv: int) -> Tuple[float, ...]:
        f = extract_state_signed_features(xv, k0_v3c)
        return tuple(map(lambda k: f[k], CORE_FEATURE_NAMES))

    return tuple(map(_vec, states))


def signed_digit_state_id(x_val: int, k0_v3c: int = 0) -> int:
    """Map state to compact 24-state id `(d_0 in {-1,+1}, t_{k0} in {-1,0,+1}, sgn_naf, sgn_bt)`."""
    naf = to_naf2(x_val)
    bt = to_bt3(x_val)
    core = bt[k0_v3c:] if (k0_v3c > 0 and k0_v3c < len(bt)) else bt
    d0_idx = 1 if (naf and naf[0] > 0) else 0
    t0 = core[0] if core else 0
    t0_idx = t0 + 1
    sn_idx = 1 if _naf_weight_and_int_sig(naf)[2] >= 0 else 0
    sb_idx = 1 if _bt3_weight_and_int_sig(bt, k0_v3c)[2] >= 0 else 0
    return ((d0_idx * 3 + t0_idx) * 2 + sn_idx) * 2 + sb_idx


def _raw_orbit_signed_metrics(
    states: Tuple[int, ...],
    k0_v3c: int,
) -> Dict[str, float]:
    n_st = len(states)
    if n_st == 0:
        return dict(map(lambda k: (k, 0.0), SIGNED_DIGIT_STRIPPED_ORBIT_METRICS + ("raw_odd_sig_naf", "raw_sig_bt")))
    nafs = tuple(map(to_naf2, states))
    bts = tuple(map(to_bt3, states))
    feats = tuple(map(lambda x: extract_state_signed_features(x, k0_v3c), states))
    dw_n = tuple(map(lambda f: f["dw_naf"], feats))
    dw_b = tuple(map(lambda f: f["dw_bt"], feats))
    sn_i = tuple(map(lambda f: f["sig_naf_int_norm"], feats))
    sb_i = tuple(map(lambda f: f["sig_bt_int_norm"], feats))
    g_n = tuple(map(lambda f: f["naf_gap_mean"], feats))
    g_b = tuple(map(lambda b: float(bt3_zero_gaps(b, k0_v3c)["gap_mean"]), bts))
    all_ng = tuple(chain.from_iterable(map(lambda nf: naf2_zero_gaps(nf)[0], nafs)))
    ng_ent = InformationMetrics.shannon_entropy_counts(Counter(all_ng)) if all_ng else 0.0
    odd_idxs = tuple(filter(lambda t: (states[t] & 1) == 1, range(max(0, n_st - 1))))
    raw_odd_sn = mean_float(tuple(map(lambda t: float(sum(nafs[t])), odd_idxs)))
    raw_sb = mean_float(tuple(map(lambda b: float(sum(b[k0_v3c:] if k0_v3c < len(b) else b)), bts)))

    def _wave_flux(t: int) -> float:
        bt_even = to_bt3(2 * states[t + 1])
        tr = bt3_div2_carry_trace(bt_even)
        core_len = float(max(1, len(bt_even) - k0_v3c))
        return float(tr["carry_flux"]) / core_len

    odd_flux = mean_float(tuple(map(_wave_flux, odd_idxs)))
    step_dwn = tuple(map(lambda t: dw_n[t + 1] - dw_n[t], range(max(0, n_st - 1))))
    step_dwb = tuple(map(lambda t: dw_b[t + 1] - dw_b[t], range(max(0, n_st - 1))))
    return {
        "raw_odd_sig_naf": raw_odd_sn, "raw_sig_bt": raw_sb,
        "dw_naf_mean": mean_float(dw_n), "dw_bt_mean": mean_float(dw_b),
        "dw_naf_slope": _linear_slope(dw_n), "dw_bt_slope": _linear_slope(dw_b),
        "corr_dw_naf_bt": _oc_pearson_corr(dw_n, dw_b, min_len=3), "corr_step_dw_naf_bt": _oc_pearson_corr(step_dwn, step_dwb, min_len=3),
        "sig_naf_int_mean": mean_float(sn_i), "sig_bt_int_mean": mean_float(sb_i),
        "corr_sig_int_naf_bt": _oc_pearson_corr(sn_i, sb_i, min_len=3),
        "prod_sig_int_mean": mean_float(tuple(map(lambda p: p[0] * p[1], zip(sn_i, sb_i)))),
        "odd_wave_flux_mean": odd_flux, "naf_gap_mean": mean_float(g_n), "naf_gap_entropy": float(ng_ent),
        "naf_opp_frac": mean_float(tuple(map(lambda f: f["naf_opp_frac"], feats))),
        "bt_gap_mean": mean_float(g_b),
        "bt_odd_even_gap_diff": mean_float(tuple(map(lambda f: f["bt_odd_even_gap_diff"], feats))),
        "bt_ann_frac": mean_float(tuple(map(lambda f: f["bt_ann_frac"], feats))),
        "corr_gap_naf_bt": _oc_pearson_corr(g_n, g_b, min_len=3),
    }


def _check_orbit_step_laws(a_val: int, c_val: int, states: Tuple[int, ...]) -> Tuple[int, float, bool]:
    """Check exact `NAF_2`/`BT_3` step identities; return `(exact_viols, bt_add_carry_rate, foil2_broken)`."""
    h_l = max(0, len(states) - 1)
    if h_l == 0:
        return (0, 0.0, False)
    odd_idxs = tuple(filter(lambda t: (states[t] & 1) == 1, range(h_l)))

    def _chk_step(t: int) -> Tuple[int, int, int]:
        xc, xn = states[t], states[t + 1]
        viols = 0
        if from_naf2(to_naf2(xc)) != xc or from_bt3(to_bt3(xc)) != xc:
            viols += 1
        if (xc & 1) == 0:
            tr = bt3_div2_carry_trace(to_bt3(xc))
            if int(tr["final_carry"]) != 0 or from_bt3(tr["quot_digits"]) != xn:  # type: ignore[arg-type]
                viols += 1
            return (viols, 0, 0)
        if a_val == 3 and c_val in (1, -1):
            naf_c = to_naf2(xc)
            expected_pop_diff = sum(naf_c) - (v2(xn) if c_val == 1 else 1)
            if (_pop2(xn) - _pop2(xc)) != expected_pop_diff:
                viols += 1
            expected_bt = (1 if c_val == 1 else -1,) + to_bt3(xc)
            if to_bt3(2 * xn) != expected_bt:
                viols += 1
            return (viols, 0, 0)
        if a_val == 3:
            bt_axc = to_bt3(2 * xn)
            bt_ax_add = (1 if c_val > 0 else -1,) + to_bt3(xc)
            add_carry = int(bt_axc != bt_ax_add)
            return (viols, add_carry, 0)
        f2_brk = int(to_bt3(2 * xn) != (1,) + to_bt3(xc))
        return (viols, 1, f2_brk)

    rows = tuple(map(_chk_step, range(h_l)))
    v_tot = sum(map(lambda r: r[0], rows))
    c_rate = float(sum(map(lambda r: r[1], rows))) / float(max(1, len(odd_idxs)))
    f2_b = any(map(lambda r: r[2] > 0, rows))
    return (v_tot, c_rate, f2_b)


def analyse_signed_digit_orbit(
    a_val: int,
    c_val: int,
    x0: int,
    states: Tuple[int, ...],
    seed: int = 42,
    include_nulls: bool = True,
    check_laws: bool = True,
) -> Dict[str, object]:
    """Compute exact `NAF_2`/`BT_3` orbit summary with `K1`--`K4` stripping and matched nulls."""
    k0 = v3(abs(c_val)) if (a_val == 3 and c_val != 0) else 0
    obs = _raw_orbit_signed_metrics(states, k0)
    viols, c_rate, f2_brk = _check_orbit_step_laws(a_val, c_val, states) if check_laws else (0, 0.0, False)
    out: Dict[str, object] = dict(map(lambda kv: (kv[0], round(kv[1], 6)), obs.items()))
    out.update({
        "a_val": int(a_val), "c_val": int(c_val), "x0": int(x0), "bit_length_x0": int(x0).bit_length(),
        "horizon_l": max(0, len(states) - 1), "k0_v3c": k0, "bt_add_carry_rate": round(c_rate, 6),
        "exact_viols": viols, "foil2_broken": f2_brk,
    })
    if include_nulls and states:
        r1_st, r2_st = build_matched_null_states(states, c_val, seed=seed)
        r1_m = _raw_orbit_signed_metrics(r1_st, k0)
        r2_m = _raw_orbit_signed_metrics(r2_st, k0)
        _ = tuple(map(lambda k: out.__setitem__(f"vs_r1_{k}", round(obs[k] - r1_m[k], 6)), NULL_DELTA_KEYS))
        _ = tuple(map(lambda k: out.__setitem__(f"vs_r2_{k}", round(obs[k] - r2_m[k], 6)), NULL_DELTA_KEYS))
        out["r1_odd_wave_flux_mean"] = round(r1_m["odd_wave_flux_mean"], 6)
        out["r2_odd_wave_flux_mean"] = round(r2_m["odd_wave_flux_mean"], 6)
    return out


def _quant_frac(val: float, scale: int = QUANT_SCALE) -> Fraction:
    return Fraction(int(round(float(val) * scale)), scale)


def _eval_affine_frac(theta: Sequence[Fraction], bias: Fraction, vec: Sequence[Fraction]) -> Fraction:
    return sum(map(lambda tv: tv[0] * tv[1], zip(theta, vec)), bias)


def _farkas_certify_ub(
    ub_q: Sequence[Tuple[Dict[int, Fraction], Fraction]],
    ub_f: Sequence[Tuple[List[Tuple[int, float]], float]],
    n_vars: int,
    lb: Sequence[float],
    ub: Sequence[float],
    max_denom: int,
) -> Tuple[bool, str]:
    aux_ub = tuple(map(lambda r: (r[0] + [(n_vars, -1.0)], r[1]), ub_f))
    st_a, _, obj_a, res_a = solve_polytope_lp_robust((), aux_ub, n_vars + 1, [0.0] * n_vars + [1.0], list(lb) + [0.0], list(ub) + [1e6])
    if st_a != "OPTIMAL" or obj_a <= 1e-10 or res_a is None or res_a.ineqlin is None:  # type: ignore[attr-defined]
        return (False, "no_dual")
    m_raw = res_a.ineqlin.marginals  # type: ignore[attr-defined]
    ok1, gp1 = exact_frac_farkas_verify((), ub_q, n_vars, lb, ub, (), tuple(map(lambda v: max(0.0, -float(v)), m_raw)), max_denom=max_denom)
    return (ok1, gp1) if ok1 else exact_frac_farkas_verify((), ub_q, n_vars, lb, ub, (), tuple(map(lambda v: max(0.0, float(v)), m_raw)), max_denom=max_denom)


def solve_signed_digit_transfer_lp(
    pos_vecs: Sequence[Tuple[float, ...]],
    foil_vecs: Sequence[Tuple[float, ...]],
    max_denom: int = 1000000,
) -> Dict[str, object]:
    """Solve hyperplane-separation LP with exact `Fraction` primal or Farkas dual certification."""
    if not pos_vecs or not foil_vecs:
        return {"status": "EMPTY", "separable": False, "exact_verified": True, "verify_error": False, "margin_exact": "0/1"}
    if not HAS_NUMPY_SCIPY:
        return {"status": "SKIPPED_NO_SCIPY", "separable": False, "exact_verified": False, "verify_error": False, "margin_exact": "0/1"}
    dim = len(pos_vecs[0])
    pos_q = tuple(map(lambda v: tuple(map(_quant_frac, v)), pos_vecs))
    foil_q = tuple(map(lambda v: tuple(map(_quant_frac, v)), foil_vecs))
    pos_f = tuple(map(lambda v: tuple(map(float, v)), pos_q))
    foil_f = tuple(map(lambda v: tuple(map(float, v)), foil_q))
    ub_pos = tuple(map(lambda u: (list(map(lambda j: (j, -u[j]), range(dim))) + [(dim, -1.0), (dim + 1, 1.0)], 0.0), pos_f))
    ub_foil = tuple(map(lambda v: (list(map(lambda j: (j, v[j]), range(dim))) + [(dim, 1.0), (dim + 1, 1.0)], 0.0), foil_f))
    st, x_sol, f_obj, _ = solve_polytope_lp_robust((), ub_pos + ub_foil, dim + 2, [0.0] * dim + [0.0, -1.0], [-1.0] * dim + [-100.0, 0.0], [1.0] * dim + [100.0, 10.0])
    if st == "OPTIMAL" and x_sol is not None and (-f_obj) >= FLOAT_LP_MARGIN_FLOOR:
        th_q = tuple(map(lambda v: Fraction(v).limit_denominator(max_denom), x_sol[:dim]))
        b_q = Fraction(x_sol[dim]).limit_denominator(max_denom)
        gap = min(map(lambda u: _eval_affine_frac(th_q, b_q, u), pos_q)) - max(map(lambda v: _eval_affine_frac(th_q, b_q, v), foil_q))
        ok = gap > 0
        return {
            "status": "SEPARABLE_EXACT_FRAC" if ok else "SEPARABLE_VERIFY_FAIL",
            "separable": ok, "exact_verified": ok, "verify_error": not ok,
            "margin_float": round(-f_obj, 6), "margin_exact": f"{gap.numerator}/{gap.denominator}",
            "theta": list(map(lambda v: round(float(v), 5), th_q)), "bias": round(float(b_q), 5),
            "n_pos": len(pos_vecs), "n_foil": len(foil_vecs),
        }
    mf_q = Fraction(1, 10000)
    mf_f = float(mf_q)
    ub_p1_q = (
        tuple(map(lambda u: (dict(tuple(map(lambda j: (j, -u[j]), range(dim))) + ((dim, Fraction(-1)),)), -mf_q), pos_q))
        + tuple(map(lambda v: (dict(tuple(map(lambda j: (j, v[j]), range(dim))) + ((dim, Fraction(1)),)), -mf_q), foil_q))
    )
    ub_p1_f = (
        tuple(map(lambda u: (list(map(lambda j: (j, -u[j]), range(dim))) + [(dim, -1.0)], -mf_f), pos_f))
        + tuple(map(lambda v: (list(map(lambda j: (j, v[j]), range(dim))) + [(dim, 1.0)], -mf_f), foil_f))
    )
    fk_ok, fk_gap = _farkas_certify_ub(ub_p1_q, ub_p1_f, dim + 1, [-1.0] * dim + [-100.0], [1.0] * dim + [100.0], max_denom)
    return {
        "status": "INSEPARABLE_FARKAS_CERTIFIED" if fk_ok else "INSEPARABLE_NUMERICAL",
        "separable": False, "exact_verified": fk_ok, "verify_error": not fk_ok,
        "margin_float": round(max(0.0, -f_obj) if st == "OPTIMAL" else 0.0, 6),
        "margin_exact": fk_gap, "n_pos": len(pos_vecs), "n_foil": len(foil_vecs),
    }


def solve_signed_digit_descent_lp(
    pos_deltas: Sequence[Tuple[float, ...]],
    max_denom: int = 1000000,
) -> Dict[str, object]:
    """Test if any nonzero `theta in [-1, 1]^d` yields strict descent `theta . du <= -1e-4` on all deltas."""
    if not pos_deltas:
        return {"status": "EMPTY", "strict_descent": False, "exact_verified": True, "verify_error": False}
    if not HAS_NUMPY_SCIPY:
        return {"status": "SKIPPED_NO_SCIPY", "strict_descent": False, "exact_verified": False, "verify_error": False}
    dim = len(pos_deltas[0])
    dq = tuple(map(lambda v: tuple(map(_quant_frac, v)), pos_deltas))
    df = tuple(map(lambda v: tuple(map(float, v)), dq))
    ub_rows = tuple(map(lambda u: (list(map(lambda j: (j, u[j]), range(dim))) + [(dim, 1.0)], 0.0), df))
    st, x_sol, f_obj, _ = solve_polytope_lp_robust((), ub_rows, dim + 1, [0.0] * dim + [-1.0], [-1.0] * dim + [0.0], [1.0] * dim + [10.0])
    if st == "OPTIMAL" and x_sol is not None and (-f_obj) >= FLOAT_LP_MARGIN_FLOOR:
        th_q = tuple(map(lambda v: Fraction(v).limit_denominator(max_denom), x_sol[:dim]))
        max_dot = max(map(lambda u: sum(map(lambda tv: tv[0] * tv[1], zip(th_q, u)), Fraction(0)), dq))
        ok = max_dot < 0
        return {
            "status": "DESCENT_EXACT_FRAC" if ok else "DESCENT_VERIFY_FAIL",
            "strict_descent": ok, "exact_verified": ok, "verify_error": not ok,
            "margin_exact": f"{(-max_dot).numerator}/{(-max_dot).denominator}",
            "theta": list(map(lambda v: round(float(v), 5), th_q)), "n_deltas": len(pos_deltas),
        }
    mf_q = Fraction(1, 10000)
    ub_q = tuple(map(lambda u: (dict(map(lambda j: (j, u[j]), range(dim))), -mf_q), dq))
    ub_f = tuple(map(lambda u: (list(map(lambda j: (j, u[j]), range(dim))), -float(mf_q)), df))
    fk_ok, fk_gap = _farkas_certify_ub(ub_q, ub_f, dim, [-1.0] * dim, [1.0] * dim, max_denom)
    return {
        "status": "NO_DESCENT_FARKAS_CERTIFIED" if fk_ok else "NO_DESCENT_NUMERICAL",
        "strict_descent": False, "exact_verified": fk_ok, "verify_error": not fk_ok,
        "margin_exact": fk_gap, "n_deltas": len(pos_deltas),
    }


def signed_digit_karp_mean_cycle(
    state_transitions: Sequence[Tuple[int, int, float]],
    n_states: int,
) -> float:
    """Pure-stdlib loop-free Karp maximum mean-weight cycle value over directed weighted edges."""
    if not state_transitions or n_states <= 0:
        return 0.0
    neg_inf = float("-inf")
    init_row = tuple(0.0 for _ in range(n_states))

    def _relax_step(table: Tuple[Tuple[float, ...], ...], _k: int) -> Tuple[Tuple[float, ...], ...]:
        prev = table[-1]
        cur: List[float] = [neg_inf] * n_states

        def _upd(e: Tuple[int, int, float]) -> None:
            u, v, w = e
            if 0 <= u < n_states and 0 <= v < n_states and prev[u] > neg_inf:
                cand = prev[u] + float(w)
                if cand > cur[v]:
                    cur[v] = cand

        _ = tuple(map(_upd, state_transitions))
        return table + (tuple(cur),)

    dp = reduce(_relax_step, range(n_states), (init_row,))
    top = dp[n_states]

    def _vertex_val(v: int) -> float:
        if top[v] <= neg_inf:
            return neg_inf
        ratios = tuple(
            map(
                lambda k: (top[v] - dp[k][v]) / float(n_states - k),
                filter(lambda k: dp[k][v] > neg_inf, range(n_states)),
            )
        )
        return min(ratios) if ratios else neg_inf

    best = max(map(_vertex_val, range(n_states)))
    return float(best) if best > neg_inf else 0.0


@dataclass(frozen=True)
class SignedDigitSymbolicResult:
    """Exact verification receipt for `NAF_2` and `BT_3` identities and Markov stationary laws."""

    horizon_l: int
    n_checked_ints: int
    n_common_aper: int
    has_sympy: bool
    naf_law_viols: int
    bt3_law_viols: int
    bt3_div2_viols: int
    foil3_bt3_shift_viols: int
    aper_tree_viols: int
    sympy_stationary_viols: int
    foil2_broken: bool
    exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "horizon_l": self.horizon_l, "n_checked_ints": self.n_checked_ints,
            "n_common_aper": self.n_common_aper, "has_sympy": self.has_sympy,
            "naf_law_viols": self.naf_law_viols, "bt3_law_viols": self.bt3_law_viols,
            "bt3_div2_viols": self.bt3_div2_viols, "foil3_bt3_shift_viols": self.foil3_bt3_shift_viols,
            "aper_tree_viols": self.aper_tree_viols, "sympy_stationary_viols": self.sympy_stationary_viols,
            "foil2_broken": self.foil2_broken, "exact_viols": self.exact_viols,
        }


def _verify_sympy_markov() -> int:
    if not HAS_SYMPY or Matrix is None or Rational is None:
        return 0
    # NAF_2 prev_nonzero in {0, 1}: P = [[1/2, 1/2], [1, 0]], pi = [2/3, 1/3].
    p_naf = Matrix([[Rational(1, 2), Rational(1, 2)], [Rational(1, 1), Rational(0, 1)]])
    pi_naf = Matrix([[Rational(2, 3), Rational(1, 3)]])
    v_naf = int(pi_naf * p_naf != pi_naf or sum(pi_naf) != Rational(1, 1))
    # BT_3 div-2 carry in {-1, 0, +1}: pi = [1/4, 1/2, 1/4].
    p_bt = Matrix([
        [Rational(1, 3), Rational(2, 3), Rational(0, 1)],
        [Rational(1, 3), Rational(1, 3), Rational(1, 3)],
        [Rational(0, 1), Rational(2, 3), Rational(1, 3)],
    ])
    pi_bt = Matrix([[Rational(1, 4), Rational(1, 2), Rational(1, 4)]])
    v_bt = int(pi_bt * p_bt != pi_bt or sum(pi_bt) != Rational(1, 1))
    # Bulk geometric gap E[g_p] = (1/3) / (2/3) = 1/2 = E[1[opp]].
    v_gap = int(Rational(1, 3) / Rational(2, 3) != Rational(1, 2))
    return v_naf + v_bt + v_gap


class SignedDigitSymbolicEngine(BaseSymbolicTriageEngine):
    """Verify exact `K1`--`K4` `NAF_2`/`BT_3` identities, transducer laws, and SymPy stationary vectors."""

    @staticmethod
    def analyse(horizon_l: int = 8) -> SignedDigitSymbolicResult:
        h_l = max(6, min(10, int(horizon_l)))

        def _chk_int(x: int) -> Tuple[int, int, int, int]:
            naf = to_naf2(x)
            nv = int(from_naf2(naf) != x)
            nv += int(any(map(lambda i: naf[i] != 0 and naf[i + 1] != 0, range(max(0, len(naf) - 1)))))
            nv += int(sum(naf) != _pop2((3 * x) >> 1) - _pop2(x >> 1))
            if (x & 1) == 1:
                tp, tm = (3 * x + 1) >> 1, (3 * x - 1) >> 1
                nv += int(_pop2(tp) - _pop2(x) != sum(naf) - v2(tp))
                nv += int(_pop2(tm) - _pop2(x) != sum(naf) - 1)
            bt = to_bt3(x)
            bv = int(from_bt3(bt) != x)
            bv += int((x & 1) != (sum(map(abs, bt)) & 1) or (x & 1) != (sum(bt) & 1))
            bv += int(to_bt3(3 * x + 1) != (1,) + bt or to_bt3(3 * x - 1) != (-1,) + bt)
            dv = 0
            if (x & 1) == 0:
                tr = bt3_div2_carry_trace(bt)
                bh = to_bt3(x >> 1)
                dv += int(int(tr["final_carry"]) != 0 or tuple(tr["quot_digits"]) != bh)  # type: ignore[arg-type]
                dv += int(sum(map(abs, bh)) - sum(map(abs, bt)) != int(tr["pred_dw_bt"]))
                dv += int(sum(bh) - sum(bt) != int(tr["pred_dsigma_bt"]))
            f3v = int(to_bt3(9 * x) != (0, 0) + bt or to_bt3(27 * x) != (0, 0, 0) + bt)
            return (nv, bv, dv, f3v)

        rows = tuple(map(_chk_int, range(1, 513)))
        nv_tot = sum(map(lambda r: r[0], rows))
        bv_tot = sum(map(lambda r: r[1], rows))
        dv_tot = sum(map(lambda r: r[2], rows))
        f3_tot = sum(map(lambda r: r[3], rows))

        pos_map = dict(
            map(
                lambda nd: (nd.coord.word_bits, nd.coord.z_address),
                filter(lambda nd: nd.coord.word_bits != (1,) * h_l, ExactAdelicPrunedTree.build(h_l, 3, 1).aperiodic_leaves),
            )
        )
        neg_map = dict(
            map(
                lambda nd: (nd.coord.word_bits, nd.coord.z_address),
                filter(lambda nd: nd.coord.z_address not in NEG1_CYCLE_POLES, ExactAdelicPrunedTree.build(h_l, 3, -1).aperiodic_leaves),
            )
        )
        common = tuple(sorted(set(pos_map.keys()) & set(neg_map.keys())))

        def _chk_leaf(wb: Tuple[int, ...]) -> int:
            def _trace(z0: int, cv: int) -> Tuple[int, ...]:
                return tuple(
                    reduce(
                        lambda acc, bt_w: (
                            ((3 * acc[0] + cv) >> 1) if bt_w == 1 else (acc[0] >> 1),
                            acc[1] + (((3 * acc[0] + cv) >> 1) if bt_w == 1 else (acc[0] >> 1),),
                        ),
                        wb,
                        (z0, (z0,)),
                    )[1]
                )

            return _check_orbit_step_laws(3, 1, _trace(pos_map[wb], 1))[0] + _check_orbit_step_laws(3, -1, _trace(neg_map[wb], -1))[0]

        ap_v = sum(map(_chk_leaf, common))
        f2_st = tuple(
            reduce(
                lambda acc, _t: (
                    ((5 * acc[0] + 1) >> 1) if (acc[0] & 1) else (acc[0] >> 1),
                    acc[1] + (((5 * acc[0] + 1) >> 1) if (acc[0] & 1) else (acc[0] >> 1),),
                ),
                range(24),
                (7, (7,)),
            )[1]
        )
        f2_brk = _check_orbit_step_laws(5, 1, f2_st)[2]
        sym_v = _verify_sympy_markov()
        tot_v = nv_tot + bv_tot + dv_tot + f3_tot + ap_v + sym_v + int(not f2_brk)
        return SignedDigitSymbolicResult(
            horizon_l=h_l,
            n_checked_ints=512,
            n_common_aper=len(common),
            has_sympy=HAS_SYMPY,
            naf_law_viols=nv_tot,
            bt3_law_viols=bv_tot,
            bt3_div2_viols=dv_tot,
            foil3_bt3_shift_viols=f3_tot,
            aper_tree_viols=ap_v,
            sympy_stationary_viols=sym_v,
            foil2_broken=f2_brk,
            exact_viols=tot_v,
        )

# APAF Bioinformatics | signed_digit_bt_ops.py | Approved | 2026-12-22
