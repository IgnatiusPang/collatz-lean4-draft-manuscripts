"""Zero-loop Wall 2 two-prime `(2^T, 3^J)` primitive fourth-moment & 4-piece separation probe (`wall2_twoprime_fourpiece_probe`).

Extends `wall2_effective_power3_excision` to test `W2-TwoPrimeFourPiece-Effective`:
1. Exact quantitative comparison of unconditional Stewart-Yu (2001) logarithmic radical bounds
   vs. conjectural effective `abc` for `collatz_448`-style 4-piece separation.
2. Exact Cramér-tilted joint `(r_2(w) mod 2^T, r_3(w) mod 3^J)` distribution over all `2^T`
   shortcut parity words (restricted cleanly to `|w| >= J` where `T_c^[T](x) mod 3^J` depends
   solely on `x mod 2^T`), cross-checked against pure-stdlib `int` arithmetic.
3. Single-prime `2^T` (`M_2^(4)`), single-prime `3^J` (`M_3^(4)`), and joint two-prime
   `(2^T, 3^J)` primitive fourth moments (`M_{2,3}^(4)` via 2D FFT), testing directly whether
   adding `3^J` destroys `PT #339` / `DE-0684` dyadic coset twins `+- (2^{T-k} - 3^r)` or
   creates coupled two-prime resonant ridges `eta / 3^J + xi * 3^k / 2^T == 0 (mod 1)`.
4. Full multi-foil screening across `3x+1`, `3x-1`, `3x+5`, `3x+45` (gauge), and `5x+1`.

Zero imperative loops (`for`/`while`), zero multi/filtered comprehensions, Python `3.9.6`-safe,
`HAS_NUMPY`-guarded with pure-stdlib fallback, and zero `*Analyzer` classes.
"""

from __future__ import annotations

import cmath
from functools import reduce
import math
from typing import Dict, List, Sequence, Tuple

from .disjoint_q1_primitives import HAS_NUMPY
from .wall2_effective_power3_excision import (
    COSET_SATELLITE_GROWTH_EXP,
    LAM_S,
    LOG2_THREE,
    P_CRAMER,
    c_eff_from_normalized_m4_avg,
    c_eff_from_normalized_m4_sum,
    identify_dyadic_power3_twin,
)
from .wall2_maynard_shmerkin_falsifier import CRAMER_CEILING_PT336

if HAS_NUMPY:
    import numpy as np


def stewart_yu_vs_abc_four_piece_audit(log2_x_scales: Sequence[int] = (64, 128, 256, 512, 1024)) -> Dict[str, object]:
    """Compare unconditional Stewart-Yu (2001) radical bits against power-saving `abc` needs."""
    # Stewart-Yu (2001): log(max(a,b,c)) < C_SY * R^(1/3) * (log R)^3
    # => log2(R) >= 3 * log2(log X) - O(log2 log2 log X), strictly o(log2 X) (0 asymptotic exponent).
    # Conjectural effective abc (1 - eps): log2(R) >= (1 - eps) * log2(X) (linear in log2 X).
    def _row(bits: int) -> Dict[str, float]:
        ln_x = float(bits) * math.log(2.0)
        sy_log2_r_asymp = max(0.0, 3.0 * math.log2(max(ln_x, 2.0)))
        sy_eff_exp_ratio = sy_log2_r_asymp / float(bits)
        abc_power_bits = 0.066556 * float(bits)
        wu_k9_log2_gap = 9.0 * math.log2(max(float(bits), 2.0))
        return {
            "log2_X": float(bits),
            "stewart_yu_rad_bits_order": round(sy_log2_r_asymp, 4),
            "stewart_yu_exp_ratio_to_log2X": round(sy_eff_exp_ratio, 6),
            "wu_kappa9_log2_deficit_bits": round(wu_k9_log2_gap, 4),
            "target_0066556_bits": round(abc_power_bits, 4),
            "sy_reaches_power_saving": False,
        }

    rows = list(map(_row, log2_x_scales))
    return {
        "unconditional_stewart_yu_gives_power_saving_alone": False,
        "reason": (
            "Unconditional Stewart-Yu (2001) yields rad(abc) >= c (log X / (log log X)^3)^3 "
            "(strictly O(log log X) bits, 0.000 asymptotic power exponent in X). Any genuine "
            "effective power saving > c_* = 0.05004447 without conjectural abc must come from "
            "two-prime primitive moments (or non-Fourier arithmetic cancellation), with Stewart-Yu "
            "clearing only O((log X)^A) small-radical degeneracies."
        ),
        "scales": rows,
    }


def _shortcut_step_exact_tuple(
    xs: Tuple[int, ...],
    ks: Tuple[int, ...],
    a_val: int,
    c_val: int,
) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    """Advance `(x, odd_count)` by 1 shortcut step `n/2` or `(a*n + c)/2` in pure stdlib `int`."""
    pairs = tuple(
        map(
            lambda xk: ((xk[0] >> 1), xk[1]) if (xk[0] & 1) == 0 else (((a_val * xk[0] + c_val) >> 1), xk[1] + 1),
            zip(xs, ks),
        )
    )
    return (tuple(map(lambda p: p[0], pairs)), tuple(map(lambda p: p[1], pairs)))


def joint_twoprime_exact_stdlib(
    t_len: int,
    j_len: int,
    a_val: int = 3,
    c_val: int = 1,
    p_tilt: float = P_CRAMER,
) -> Dict[str, object]:
    """Pure-stdlib exact reference computing `(2^T, 3^J)` Cramér-tilted moments (small `T, J`)."""
    mod2 = 1 << t_len
    mod3 = 3 ** j_len
    xs0 = tuple(range(mod2))
    ks0 = tuple(map(lambda _i: 0, range(mod2)))
    ys, ks = reduce(lambda acc, _s: _shortcut_step_exact_tuple(acc[0], acc[1], a_val, c_val), range(t_len), (xs0, ks0))
    # Weight each x in [0, 2^T) by Cramér tilt p^k * (1 - p)^(T - k)
    raw_w = tuple(map(lambda k: (p_tilt ** k) * ((1.0 - p_tilt) ** (t_len - k)), ks))
    live_idx = tuple(filter(lambda i: ks[i] >= j_len, range(mod2)))
    mass_ge_j = sum(map(lambda i: raw_w[i], live_idx))
    norm_w = tuple(map(lambda i: (i, ys[i] % mod3, raw_w[i] / mass_ge_j), live_idx))

    # Single-prime 3^J marginal pmf and additive DFT
    def _accum_m3(acc: Dict[int, float], item: Tuple[int, int, float]) -> Dict[int, float]:
        acc[item[1]] = acc.get(item[1], 0.0) + item[2]
        return acc

    m3_map = reduce(_accum_m3, norm_w, {})
    m3_vec = tuple(map(lambda r: m3_map.get(r, 0.0), range(mod3)))

    def _dft3_mag4(eta: int) -> float:
        step = -2.0 * math.pi * float(eta) / float(mod3)
        val = sum(map(lambda rv: rv[1] * cmath.exp(complex(0.0, step * float(rv[0]))), enumerate(m3_vec)))
        return abs(val) ** 4

    prim_etas = tuple(filter(lambda e: (e % 3) != 0, range(mod3)))
    m3_prim_m4_sum = sum(map(_dft3_mag4, prim_etas))
    m3_prim_max4 = max(map(_dft3_mag4, prim_etas)) if prim_etas else 0.0
    m3_l2_sq = float(mod3) * sum(map(lambda v: v * v, m3_vec))
    return {
        "T": t_len,
        "J": j_len,
        "a": a_val,
        "c": c_val,
        "mass_ge_J": round(mass_ge_j, 8),
        "m3_prim_m4_sum": round(m3_prim_m4_sum, 8),
        "m3_prim_m4_avg": round(m3_prim_m4_sum / float(len(prim_etas)), 10),
        "m3_prim_max4": round(m3_prim_max4, 8),
        "m3_l2_norm": round(math.sqrt(m3_l2_sq), 6),
    }


def joint_twoprime_fourth_moments_np(
    t_len: int,
    j_len: int,
    a_val: int = 3,
    c_val: int = 1,
    p_tilt: float = P_CRAMER,
    max_ram_mb: float = 512.0,
) -> Dict[str, object]:
    """Compute exact 1D (`2^T`, `3^J`) & 2D joint `(2^T, 3^J)` primitive fourth moments via FFT."""
    if not HAS_NUMPY:
        return joint_twoprime_exact_stdlib(t_len, j_len, a_val=a_val, c_val=c_val, p_tilt=p_tilt)
    mod2 = 1 << t_len
    mod3 = 3 ** j_len
    est_mb = float(mod2 * mod3 * 24) / (1024.0 * 1024.0)
    if est_mb > max_ram_mb:
        raise MemoryError(f"2D FFT table ({mod2} x {mod3}) requires {est_mb:.1f} MB > {max_ram_mb:.1f} MB.")

    # Exact vectorised T-step shortcut iteration in Python-safe int64 (for T <= 20, a <= 5, y < 5^20 -> use object if a==5 and T>18)
    x_init = np.arange(mod2, dtype=np.int64)
    k_init = np.zeros(mod2, dtype=np.int64)

    def _step_np(acc: Tuple["np.ndarray", "np.ndarray"], _s: int) -> Tuple["np.ndarray", "np.ndarray"]:
        x_cur, k_cur = acc
        odd = (x_cur & 1) == 1
        x_next = np.where(odd, (a_val * x_cur + c_val) >> 1, x_cur >> 1)
        k_next = k_cur + odd.astype(np.int64)
        return (x_next, k_next)

    y_end, k_end = reduce(_step_np, range(t_len), (x_init, k_init))
    # Cramér weights w(x) = p^k (1 - p)^(T - k)
    raw_w = np.power(p_tilt, k_end.astype(np.float64)) * np.power(1.0 - p_tilt, (t_len - k_end).astype(np.float64))
    live_mask = k_end >= j_len
    mass_ge_j = float(np.sum(raw_w[live_mask]))
    weights = np.where(live_mask, raw_w / mass_ge_j, 0.0)
    r3_idx = (y_end % mod3).astype(np.int64)

    # Build exact 2D probability grid P[r2, r3] of shape (2^T, 3^J)
    grid = np.zeros((mod2, mod3), dtype=np.float64)
    live_x = x_init[live_mask]
    grid[live_x, r3_idx[live_mask]] = weights[live_mask]

    # Single-prime 2^T marginal (sum over r3) and 3^J marginal (sum over r2)
    m2_pmf = np.sum(grid, axis=1)
    m3_pmf = np.sum(grid, axis=0)
    f2_hat = np.fft.fft(m2_pmf)
    f3_hat = np.fft.fft(m3_pmf)
    f23_hat = np.fft.fft2(grid)

    odd_xi = np.arange(1, mod2, 2, dtype=np.int64)
    eta_all = np.arange(mod3, dtype=np.int64)
    prim_eta = eta_all[(eta_all % 3) != 0]

    # 1. Single-prime 2^T primitive fourth moment (odd xi)
    p4_2 = np.abs(f2_hat[odd_xi]) ** 4
    m2_sum = float(np.sum(p4_2))
    m2_avg = float(np.mean(p4_2))
    m2_max = float(np.max(p4_2))
    c_eff_2_avg = c_eff_from_normalized_m4_avg(m2_avg, t_len, LAM_S)
    c_eff_2_sum = c_eff_from_normalized_m4_sum(m2_sum, t_len, LAM_S)

    # 2. Single-prime 3^J primitive fourth moment (3 nmid eta)
    p4_3 = np.abs(f3_hat[prim_eta]) ** 4
    m3_sum = float(np.sum(p4_3))
    m3_avg = float(np.mean(p4_3))
    m3_max = float(np.max(p4_3))
    top3_pos = int(np.argmax(p4_3))
    top3_eta = int(prim_eta[top3_pos])
    # Measure pure power-of-2 ridge share on mod 3^J: {+- 2^s mod 3^J : 0 <= s < 2*3^(J-1)}
    max_s3 = min(4 * t_len, 2 * (3 ** max(0, j_len - 1)))
    pow2_3 = reduce(lambda acc, _i: acc + ((acc[-1] * 2) % mod3,), range(max_s3), (1,))
    ridge3_set = frozenset(pow2_3).union(frozenset(map(lambda v: (-v) % mod3, pow2_3)))
    ridge3_mask = np.isin(prim_eta, np.array(sorted(ridge3_set), dtype=np.int64))
    m3_pow2_ridge_share = float(np.sum(p4_3[ridge3_mask]) / max(m3_sum, 1e-30))
    m3_l2_norm = float(math.sqrt(float(mod3) * float(np.sum(m3_pmf * m3_pmf))))

    # 3. Joint two-prime (odd xi, 3 nmid eta) primitive fourth moment
    p4_23 = np.abs(f23_hat[np.ix_(odd_xi, prim_eta)]) ** 4
    m23_sum = float(np.sum(p4_23))
    m23_avg = float(np.mean(p4_23))
    m23_max = float(np.max(p4_23))
    flat_top = int(np.argmax(p4_23))
    top_xi_i, top_eta_i = divmod(flat_top, int(prim_eta.shape[0]))
    top_joint_xi = int(odd_xi[top_xi_i])
    top_joint_eta = int(prim_eta[top_eta_i])
    top_joint_xi_signed = top_joint_xi - mod2 if top_joint_xi > (mod2 // 2) else top_joint_xi
    top_joint_twin = identify_dyadic_power3_twin(top_joint_xi_signed, t_len)

    # Compare joint fourth moment against product of marginals (independence benchmark M2_avg * M3_avg)
    indep_ratio = m23_avg / max(m2_avg * m3_avg, 1e-30)
    # Effective quartic gain over single-prime 2^T: -0.25 * log2(m23_avg / m2_avg) / T
    # Plus combined 2D Parseval-scaled saving per bit: log2(m23_avg) / (T + J*log2(3))
    extra_3adic_gain_per_bit = -0.25 * math.log2(max(m23_avg / max(m2_avg, 1e-30), 1e-30)) / float(t_len)
    joint_log2_avg_per_total_bit = math.log2(max(m23_avg, 1e-30)) / (float(t_len) + float(j_len) * LOG2_THREE)

    # Check exact dyadic coset twin xi_* = (2^{T-1} - 3^r) mod 2^T slice across primitive eta!
    r_mid = max(1, int(round(float(t_len - 1) / LOG2_THREE)))
    xi_twin = ((1 << (t_len - 1)) - (3 ** r_mid)) % mod2
    twin_row_idx = (xi_twin - 1) // 2
    twin_m2_val = float(p4_2[twin_row_idx])
    twin_joint_sum = float(np.sum(p4_23[twin_row_idx, :]))
    twin_joint_max = float(np.max(p4_23[twin_row_idx, :]))
    twin_3adic_attenuation = twin_joint_max / max(twin_m2_val, 1e-30)

    return {
        "T": t_len,
        "J": j_len,
        "a": a_val,
        "c": c_val,
        "mass_ge_J": round(mass_ge_j, 8),
        "m2_prim_m4_sum": round(m2_sum, 8),
        "m2_prim_m4_avg": round(m2_avg, 12),
        "m2_prim_max4": round(m2_max, 8),
        "c_eff_2_avg": round(c_eff_2_avg, 6),
        "c_eff_2_sum": round(c_eff_2_sum, 6),
        "m3_prim_m4_sum": round(m3_sum, 8),
        "m3_prim_m4_avg": round(m3_avg, 12),
        "m3_prim_max4": round(m3_max, 8),
        "m3_top_eta": top3_eta,
        "m3_pow2_ridge_share": round(m3_pow2_ridge_share, 6),
        "m3_l2_norm": round(m3_l2_norm, 6),
        "m23_prim_m4_sum": round(m23_sum, 8),
        "m23_prim_m4_avg": round(m23_avg, 12),
        "m23_prim_max4": round(m23_max, 8),
        "m23_over_m2_times_m3": round(indep_ratio, 6),
        "top_joint_xi": top_joint_xi,
        "top_joint_xi_signed": top_joint_xi_signed,
        "top_joint_eta": top_joint_eta,
        "top_joint_twin_id": top_joint_twin,
        "extra_3adic_gain_per_T_bit": round(extra_3adic_gain_per_bit, 6),
        "joint_log2_avg_per_total_bit": round(joint_log2_avg_per_total_bit, 6),
        "coset_twin_xi": xi_twin,
        "coset_twin_m2_val": round(twin_m2_val, 10),
        "coset_twin_joint_max": round(twin_joint_max, 10),
        "coset_twin_joint_sum": round(twin_joint_sum, 10),
        "coset_twin_3adic_max_ratio": round(twin_3adic_attenuation, 6),
    }


def run_track2_twoprime_campaign(max_ram_mb: float = 512.0) -> Dict[str, object]:
    """Run Track 2 two-prime `(2^T, 3^J)` fourth-moment & multi-foil audit campaign."""
    sy_audit = stewart_yu_vs_abc_four_piece_audit()
    # Sweep matched aspect ratio J ~ floor(T / (2 log_2 3)) and fixed J = 3, 4, 5
    tj_pairs: Tuple[Tuple[int, int], ...] = (
        (8, 2),
        (8, 3),
        (10, 3),
        (10, 4),
        (12, 3),
        (12, 4),
        (12, 5),
        (14, 4),
        (14, 5),
        (14, 6),
        (16, 4),
        (16, 5),
    )
    sweep_3xp1 = list(
        map(lambda tj: joint_twoprime_fourth_moments_np(tj[0], tj[1], 3, 1, P_CRAMER, max_ram_mb), tj_pairs)
    )
    # Multi-foil comparison at T = 12, J = 4 across 3x+1, 3x-1, 3x+5, 3x+45 (gauge), and 5x+1
    foil_specs: Tuple[Tuple[str, int, int], ...] = (
        ("3x+1", 3, 1),
        ("3x-1", 3, -1),
        ("3x+5", 3, 5),
        ("3x+45_gauge", 3, 45),
        ("5x+1_foil", 5, 1),
    )
    foils_t12_j4 = dict(
        map(
            lambda sp: (sp[0], joint_twoprime_fourth_moments_np(12, 4, sp[1], sp[2], P_CRAMER, max_ram_mb)),
            foil_specs,
        )
    )
    # Pure-stdlib exact parity check at T = 8, J = 3
    ex_ref = joint_twoprime_exact_stdlib(8, 3, 3, 1, P_CRAMER)
    np_ref = joint_twoprime_fourth_moments_np(8, 3, 3, 1, P_CRAMER, max_ram_mb)
    parity_err = max(
        abs(float(ex_ref["m3_prim_m4_sum"]) - float(np_ref["m3_prim_m4_sum"])),
        abs(float(ex_ref["m3_prim_max4"]) - float(np_ref["m3_prim_max4"])),
        abs(float(ex_ref["m3_l2_norm"]) - float(np_ref["m3_l2_norm"])),
    )
    return {
        "campaign": "Track2_Wall2_TwoPrime_FourPiece_Effective_Audit",
        "ansatz_family": "W2-TwoPrimeFourPiece-Effective",
        "collatz_conjecture_closed": False,
        "unconditional_c_prime_gt_cramer_achieved": False,
        "cramer_ceiling_pt336": round(CRAMER_CEILING_PT336, 12),
        "pt339_coset_satellite_growth": round(COSET_SATELLITE_GROWTH_EXP, 8),
        "exact_stdlib_parity_err": parity_err,
        "stewart_yu_vs_abc_audit": sy_audit,
        "sweep_3xp1": sweep_3xp1,
        "foils_T12_J4": foils_t12_j4,
    }


__all__ = [
    "joint_twoprime_exact_stdlib",
    "joint_twoprime_fourth_moments_np",
    "run_track2_twoprime_campaign",
    "stewart_yu_vs_abc_four_piece_audit",
]

# APAF Bioinformatics | wall2_twoprime_fourpiece_probe.py | Approved | 2027-01-01
