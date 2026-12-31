"""Zero-loop Wall 2 Maynard l1 Riesz-product and Shmerkin-Wu L^q flattening falsifier (`wall2_maynard_shmerkin_falsifier`).

Extends `wall1_lab` (`fourier_2adic.exact_mu_table_ac`, `grid2d.CRAMER_TILT`) to run exact
numerical falsification tests across `T = 6..16` for:
1. `W2-MaynardL1RieszSieve`: compares the exact Cramér-tilted carry-residue Fourier `l^1` sum
   `L_1(T, eta) = sum_{1 <= |xi| <= 2^(eta T)} |mu_hat_T(xi)|` against Cauchy-Schwarz/Parseval,
   independent digit-by-digit Riesz-product factorisation, and the `3x - 1` / `3x + 5` / `5x + 1`
   foils.
2. `W2-ShmerkinWuLqFlattening`: computes exact pushforward Haar densities `H_T` on `Z / 2^T Z`,
   self-convolutions `H_T * H_T`, and `x3`-rescaled cross-convolutions `H_T * (3^k . H_T)` for
   `q in {1.25, 1.5, 2.0}`, testing `+1` vs `-1` symmetry blindness and effective flattening
   ceilings against `PT #336` (`0.05004447`) and `collatz_498` (`0.07014`).

Strictly zero imperative loops (`for`/`while`), zero multi-clause or filtered comprehensions,
Python `3.9.6`-safe, `HAS_NUMPY`-guarded with pure-stdlib fallbacks, and zero `*Analyzer` classes.
"""

from __future__ import annotations

import cmath
from functools import reduce
import math
from typing import Dict, List, Sequence, Tuple

from .disjoint_q1_primitives import HAS_NUMPY
from .fourier_2adic import exact_mu_table_ac
from .grid2d import CRAMER_TILT

if HAS_NUMPY:
    import numpy as np

CRAMER_CEILING_PT336: float = 0.050044472812
COLLATZ_498_CEILING: float = 0.07014


def exact_mu_spectrum_np(
    t_len: int,
    p_val: float,
    a_val: int,
    c_val: int,
) -> "np.ndarray":
    """Compute exact Cramér-tilted 2-adic spectrum `mu_T^(a, c)` via vectorized transfer (zero loops)."""
    q0_val = 1.0 - p_val

    def _step(prev_mu: "np.ndarray", _idx: int) -> "np.ndarray":
        half = int(prev_mu.shape[0])
        mod = 2 * half
        mask_half = half - 1
        mask_mod = mod - 1
        inv_a = pow(a_val, -1, mod)
        r_vec = np.arange(mod, dtype=np.int64)
        r0 = r_vec & mask_half
        ri = (r_vec * inv_a) & mask_mod
        ang = ((c_val * ri) & mask_mod).astype(np.float64) * (-2.0 * math.pi / float(mod))
        phase = np.cos(ang) + 1j * np.sin(ang)
        return q0_val * prev_mu[r0] + p_val * phase * prev_mu[ri & mask_half]

    return reduce(_step, range(t_len), np.array([1.0 + 0.0j], dtype=np.complex128))


def independent_riesz_l1_benchmark(
    t_len: int,
    p_val: float,
    eta_val: float,
) -> Dict[str, float]:
    """Compute exact carry-decoupled single-step Riesz product `prod_{j<T} |q0 + p0 e^{-2pi i xi 2^j / 2^T}|`."""
    mod = 1 << t_len
    k_max = max(1, min((mod // 2) - 1, int(math.floor(2.0 ** (eta_val * float(t_len))))))
    q0_val = 1.0 - p_val
    if HAS_NUMPY:
        xi_pos = np.arange(1, k_max + 1, dtype=np.int64)
        shifts = (1 << np.arange(t_len, dtype=np.int64))
        ang = ((xi_pos[:, None] * shifts[None, :]) & (mod - 1)).astype(np.float64) * (
            -2.0 * math.pi / float(mod)
        )
        mags = np.abs(q0_val + p_val * (np.cos(ang) + 1j * np.sin(ang)))
        prod_vals = np.prod(mags, axis=1)
        l1_sum = 2.0 * float(np.sum(prod_vals))
        l2_sq = 2.0 * float(np.sum(prod_vals * prod_vals))
        max_mag = float(np.max(prod_vals))
    else:
        def _riesz_xi(xi: int) -> float:
            def _mul(acc: float, j: int) -> float:
                ang = (-2.0 * math.pi * float((xi * (1 << j)) & (mod - 1))) / float(mod)
                return acc * abs(q0_val + p_val * cmath.exp(1j * ang))

            return reduce(_mul, range(t_len), 1.0)

        vals = tuple(map(_riesz_xi, range(1, k_max + 1)))
        l1_sum = 2.0 * sum(vals)
        l2_sq = 2.0 * sum(map(lambda v: v * v, vals))
        max_mag = max(vals)
    cs_bench = math.sqrt(float(2 * k_max) * l2_sq)
    return {
        "k_max": float(k_max),
        "riesz_l1_sum": l1_sum,
        "riesz_cs_bench": cs_bench,
        "riesz_l1_over_cs": l1_sum / cs_bench if cs_bench > 0.0 else 0.0,
        "riesz_max_mag": max_mag,
    }


def maynard_l1_sieve_horizon_audit(
    t_len: int,
    a_val: int = 3,
    c_val: int = 1,
    p_val: float = CRAMER_TILT.p,
    etas: Sequence[float] = (0.05, 0.07014, 0.10, 0.25, 0.50),
) -> Dict[str, object]:
    """Run exact Maynard `l^1` Fourier sum vs Parseval/CS & Riesz product at horizon `t_len`."""
    mod = 1 << t_len
    if HAS_NUMPY:
        spec = exact_mu_spectrum_np(t_len, p_val, a_val, c_val)
        mags = np.abs(spec)
        # Check exact symmetry against -c_val on the same (a_val, p_val):
        spec_neg = exact_mu_spectrum_np(t_len, p_val, a_val, -c_val)
        sym_max_diff = float(np.max(np.abs(mags - np.abs(spec_neg))))
        total_l1_nonzero = float(np.sum(mags[1:]))
        total_l2_sq_nonzero = float(np.sum(mags[1:] * mags[1:]))

        def _eta_row(eta: float) -> Dict[str, object]:
            k_max = max(1, min((mod // 2) - 1, int(math.floor(2.0 ** (eta * float(t_len))))))
            # Symmetric window 1 <= |xi| <= k_max uses indices 1..k_max and mod-k_max..mod-1
            pos_m = mags[1 : k_max + 1]
            neg_m = mags[mod - k_max : mod]
            l1_win = float(np.sum(pos_m) + np.sum(neg_m))
            l2_sq_win = float(np.sum(pos_m * pos_m) + np.sum(neg_m * neg_m))
            cs_win = math.sqrt(float(2 * k_max) * l2_sq_win)
            max_win = float(max(float(np.max(pos_m)), float(np.max(neg_m))))
            riesz = independent_riesz_l1_benchmark(t_len, p_val, eta)
            return {
                "eta": eta,
                "k_max": k_max,
                "l1_win": round(l1_win, 8),
                "cs_bench_win": round(cs_win, 8),
                "l1_over_cs": round(l1_win / cs_win, 6) if cs_win > 0.0 else 0.0,
                "l1_log2_rate": round(math.log2(max(l1_win, 1e-300)) / float(t_len), 6),
                "max_abs_coeff_win": round(max_win, 8),
                "riesz_l1_sum": round(riesz["riesz_l1_sum"], 8),
                "carry_over_riesz_l1": round(
                    l1_win / riesz["riesz_l1_sum"], 6
                )
                if riesz["riesz_l1_sum"] > 1e-300
                else 0.0,
            }
    else:
        spec_t = exact_mu_table_ac(t_len, p_val, a_val, c_val)
        spec_neg_t = exact_mu_table_ac(t_len, p_val, a_val, -c_val)
        mags_t = tuple(map(abs, spec_t))
        mags_neg_t = tuple(map(abs, spec_neg_t))
        sym_max_diff = max(map(lambda pair: abs(pair[0] - pair[1]), zip(mags_t, mags_neg_t)))
        total_l1_nonzero = sum(mags_t[1:])
        total_l2_sq_nonzero = sum(map(lambda v: v * v, mags_t[1:]))

        def _eta_row(eta: float) -> Dict[str, object]:
            k_max = max(1, min((mod // 2) - 1, int(math.floor(2.0 ** (eta * float(t_len))))))
            pos_m = mags_t[1 : k_max + 1]
            neg_m = mags_t[mod - k_max : mod]
            l1_win = sum(pos_m) + sum(neg_m)
            l2_sq_win = sum(map(lambda v: v * v, pos_m)) + sum(map(lambda v: v * v, neg_m))
            cs_win = math.sqrt(float(2 * k_max) * l2_sq_win)
            max_win = max(max(pos_m), max(neg_m))
            riesz = independent_riesz_l1_benchmark(t_len, p_val, eta)
            return {
                "eta": eta,
                "k_max": k_max,
                "l1_win": round(l1_win, 8),
                "cs_bench_win": round(cs_win, 8),
                "l1_over_cs": round(l1_win / cs_win, 6) if cs_win > 0.0 else 0.0,
                "l1_log2_rate": round(math.log2(max(l1_win, 1e-300)) / float(t_len), 6),
                "max_abs_coeff_win": round(max_win, 8),
                "riesz_l1_sum": round(riesz["riesz_l1_sum"], 8),
                "carry_over_riesz_l1": round(
                    l1_win / riesz["riesz_l1_sum"], 6
                )
                if riesz["riesz_l1_sum"] > 1e-300
                else 0.0,
            }

    return {
        "T": t_len,
        "a": a_val,
        "c": c_val,
        "p_tilt": round(p_val, 8),
        "pm_c_symmetry_max_abs_diff": sym_max_diff,
        "total_l1_nonzero": round(total_l1_nonzero, 6),
        "total_l1_log2_rate": round(math.log2(max(total_l1_nonzero, 1e-300)) / float(t_len), 6),
        "total_l2_rms": round(math.sqrt(total_l2_sq_nonzero), 8),
        "eta_rows": list(map(_eta_row, etas)),
    }


def shmerkin_wu_lq_flattening_horizon_audit(
    t_len: int,
    a_val: int = 3,
    c_val: int = 1,
    p_val: float = CRAMER_TILT.p,
    q_values: Sequence[float] = (1.25, 1.5, 2.0),
) -> Dict[str, object]:
    """Audit exact Haar `L^q` norms of `H_T`, `H_T * H_T`, and `H_T * (3^k . H_T)` on `Z / 2^T Z`."""
    mod = 1 << t_len
    k_shift = max(1, int(round(float(t_len) * p_val)))
    mult_ak = pow(a_val, k_shift, mod)
    if HAS_NUMPY:
        spec = exact_mu_spectrum_np(t_len, p_val, a_val, c_val)
        spec_neg = exact_mu_spectrum_np(t_len, p_val, a_val, -c_val)
        # Note: exact_mu_spectrum_np computes sum_x mu(x) e^{-2pi i xi x / 2^T} = FFT(mu),
        # so H_T = 2^T * mu = 2^T * IFFT(spec) = FFT_unnorm_inv(spec) * 2^T.
        h_pos = np.maximum(0.0, np.real(np.fft.ifft(spec)) * float(mod))
        h_neg = np.maximum(0.0, np.real(np.fft.ifft(spec_neg)) * float(mod))
        mass_err = abs(float(np.mean(h_pos)) - 1.0)
        # Self-convolution H_T * H_T has spectrum spec^2:
        h_self = np.maximum(0.0, np.real(np.fft.ifft(spec * spec)) * float(mod))
        h_self_neg = np.maximum(0.0, np.real(np.fft.ifft(spec_neg * spec_neg)) * float(mod))
        # Rescaled x3^k pushforward spectrum is spec[(xi * a^k) mod 2^T]:
        idx = np.arange(mod, dtype=np.int64)
        spec_scaled = spec[(idx * mult_ak) & (mod - 1)]
        h_cross = np.maximum(0.0, np.real(np.fft.ifft(spec * spec_scaled)) * float(mod))
        # Exact Haar L^q norm: (mean(H^q))^(1/q)
        def _q_row(q_val: float) -> Dict[str, object]:
            lq_base = float(np.mean(np.power(h_pos, q_val)) ** (1.0 / q_val))
            lq_base_neg = float(np.mean(np.power(h_neg, q_val)) ** (1.0 / q_val))
            lq_self = float(np.mean(np.power(h_self, q_val)) ** (1.0 / q_val))
            lq_self_neg = float(np.mean(np.power(h_self_neg, q_val)) ** (1.0 / q_val))
            lq_cross = float(np.mean(np.power(h_cross, q_val)) ** (1.0 / q_val))
            drop_self_exp = -math.log2(lq_self / lq_base) / float(t_len) if lq_base > 0.0 else 0.0
            drop_cross_exp = -math.log2(lq_cross / lq_base) / float(t_len) if lq_base > 0.0 else 0.0
            # Dimension exponent log_2(||H||_q) / T (measures deviation from Haar flat = 0):
            excess_base = math.log2(max(lq_base, 1e-300)) / float(t_len)
            excess_self = math.log2(max(lq_self, 1e-300)) / float(t_len)
            excess_cross = math.log2(max(lq_cross, 1e-300)) / float(t_len)
            return {
                "q": q_val,
                "lq_base": round(lq_base, 8),
                "lq_self_conv": round(lq_self, 8),
                "lq_cross_ak_conv": round(lq_cross, 8),
                "pm_c_base_diff": abs(lq_base - lq_base_neg),
                "pm_c_self_diff": abs(lq_self - lq_self_neg),
                "excess_exp_base": round(excess_base, 6),
                "excess_exp_self": round(excess_self, 6),
                "excess_exp_cross": round(excess_cross, 6),
                "flattening_drop_self_exp": round(drop_self_exp, 6),
                "flattening_drop_cross_exp": round(drop_cross_exp, 6),
            }
    else:
        # Pure-stdlib exact DFT inversion (safe for small T <= 10 in unit tests without NumPy)
        spec_t = exact_mu_table_ac(t_len, p_val, a_val, c_val)
        spec_neg_t = exact_mu_table_ac(t_len, p_val, a_val, -c_val)
        spec_sq = tuple(map(lambda z: z * z, spec_t))
        spec_neg_sq = tuple(map(lambda z: z * z, spec_neg_t))
        spec_cross = tuple(map(lambda i: spec_t[i] * spec_t[(i * mult_ak) & (mod - 1)], range(mod)))

        def _inv_h(sp: Tuple[complex, ...]) -> Tuple[float, ...]:
            two_pi_over = 2.0 * math.pi / float(mod)

            def _at_x(x: int) -> float:
                val = sum(
                    map(
                        lambda xi: (sp[xi] * cmath.exp(1j * two_pi_over * float((xi * x) & (mod - 1)))).real,
                        range(mod),
                    )
                )
                return max(0.0, val)

            return tuple(map(_at_x, range(mod)))

        h_pos_t = _inv_h(spec_t)
        h_neg_t = _inv_h(spec_neg_t)
        h_self_t = _inv_h(spec_sq)
        h_self_neg_t = _inv_h(spec_neg_sq)
        h_cross_t = _inv_h(spec_cross)
        mass_err = abs((sum(h_pos_t) / float(mod)) - 1.0)

        def _lq_std(vals: Tuple[float, ...], q_val: float) -> float:
            return (sum(map(lambda v: v ** q_val, vals)) / float(mod)) ** (1.0 / q_val)

        def _q_row(q_val: float) -> Dict[str, object]:
            lq_base = _lq_std(h_pos_t, q_val)
            lq_base_neg = _lq_std(h_neg_t, q_val)
            lq_self = _lq_std(h_self_t, q_val)
            lq_self_neg = _lq_std(h_self_neg_t, q_val)
            lq_cross = _lq_std(h_cross_t, q_val)
            return {
                "q": q_val,
                "lq_base": round(lq_base, 8),
                "lq_self_conv": round(lq_self, 8),
                "lq_cross_ak_conv": round(lq_cross, 8),
                "pm_c_base_diff": abs(lq_base - lq_base_neg),
                "pm_c_self_diff": abs(lq_self - lq_self_neg),
                "excess_exp_base": round(math.log2(max(lq_base, 1e-300)) / float(t_len), 6),
                "excess_exp_self": round(math.log2(max(lq_self, 1e-300)) / float(t_len), 6),
                "excess_exp_cross": round(math.log2(max(lq_cross, 1e-300)) / float(t_len), 6),
                "flattening_drop_self_exp": round(-math.log2(lq_self / lq_base) / float(t_len), 6),
                "flattening_drop_cross_exp": round(-math.log2(lq_cross / lq_base) / float(t_len), 6),
            }

    return {
        "T": t_len,
        "a": a_val,
        "c": c_val,
        "k_shift": k_shift,
        "mass_conservation_err": mass_err,
        "q_rows": list(map(_q_row, q_values)),
    }


def run_phase2b_maynard_shmerkin_falsifier(
    horizons: Sequence[int] = (6, 8, 10, 12, 14, 16),
) -> Dict[str, object]:
    """Run full Phase 2B multi-foil audit of `W2-MaynardL1RieszSieve` and `W2-ShmerkinWuLqFlattening`."""
    regimes: Tuple[Tuple[str, int, int, float], ...] = (
        ("3x+1", 3, 1, CRAMER_TILT.p),
        ("3x-1", 3, -1, CRAMER_TILT.p),
        ("3x+5", 3, 5, CRAMER_TILT.p),
        ("5x+1", 5, 1, 1.0 / math.log2(5.0)),
    )

    def _run_regime(item: Tuple[str, int, int, float]) -> Tuple[str, Dict[str, object]]:
        label, a_v, c_v, p_v = item
        maynard_rows = list(map(lambda t: maynard_l1_sieve_horizon_audit(t, a_v, c_v, p_v), horizons))
        shmerkin_rows = list(map(lambda t: shmerkin_wu_lq_flattening_horizon_audit(t, a_v, c_v, p_v), horizons))
        return (label, {"maynard_l1": maynard_rows, "shmerkin_lq": shmerkin_rows})

    by_regime = dict(map(_run_regime, regimes))
    max_sym_l1 = max(map(lambda r: float(r["pm_c_symmetry_max_abs_diff"]), by_regime["3x+1"]["maynard_l1"]))
    max_sym_lq = max(
        map(
            lambda r: max(map(lambda qr: max(float(qr["pm_c_base_diff"]), float(qr["pm_c_self_diff"])), r["q_rows"])),
            by_regime["3x+1"]["shmerkin_lq"],
        )
    )
    return {
        "phase": "Phase2B",
        "tracks": ["W2-MaynardL1RieszSieve", "W2-ShmerkinWuLqFlattening"],
        "collatz_conjecture_closed": False,
        "unconditional_c_prime_gt_cramer_achieved": False,
        "cramer_ceiling_pt336": CRAMER_CEILING_PT336,
        "collatz_498_ceiling": COLLATZ_498_CEILING,
        "numpy_used": HAS_NUMPY,
        "horizons": list(horizons),
        "pm_c_symmetry_max_diff_l1": max_sym_l1,
        "pm_c_symmetry_max_diff_lq": max_sym_lq,
        "by_regime": by_regime,
    }


__all__ = [
    "COLLATZ_498_CEILING",
    "CRAMER_CEILING_PT336",
    "exact_mu_spectrum_np",
    "independent_riesz_l1_benchmark",
    "maynard_l1_sieve_horizon_audit",
    "run_phase2b_maynard_shmerkin_falsifier",
    "shmerkin_wu_lq_flattening_horizon_audit",
]

# APAF Bioinformatics | wall2_maynard_shmerkin_falsifier.py | Approved | 2026-12-31
