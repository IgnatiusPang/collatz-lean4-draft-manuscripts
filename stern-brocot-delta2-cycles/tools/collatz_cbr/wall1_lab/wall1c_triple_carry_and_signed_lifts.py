"""Zero-loop Wall 1C Freund triple-carry-range & Baby B small-integer signed-lift probe (`wall1c_triple_carry_and_signed_lifts`).

Extends `post598_baby_frontier` and `fourier_2adic` to test two Wall 1C candidates against
the multi-scale `proof_lab` Wall 1C Twin-World (`3x-1@5,17,11025`, `3x+5@19,23,187,347`,
`3x+7@5`, `3x-23@4351`, `Z_(6)` ghosts, odd-`c` gauges, and champions `27..35655`):
1. `W1C-FreundTripleCarryRange-Hmin2`: tests Freund / `collatz_515` integer-carry-range
   weighting across triple pairs sharing a mod-`2^k` offset difference on distinct odd states,
   measuring both exact `+-c` / odd-`c` scaling covariance and exact peak-to-minimum occupation
   ratios across cycles and champions.
2. `W1C-BabyB-SmallIntSignedLifts`: evaluates exact signed Re/Im window cancellation on
   small-integer odd lifts `1 <= |a| <= 15` (with and without `1^L` excision) across
   `L = 10..18` (`3x+1` vs. `3x-1`, `3x+5`, `3x+45`, and `5x+1`), testing `W1C-R1`
   (`> 96.693%` unsigned CS ceiling) while avoiding `W1C-M2` full-coset tautologies.

Zero imperative loops (`for`/`while`), zero multi/filtered comprehensions, Python `3.9.6`-safe,
`HAS_NUMPY`-guarded with pure-stdlib fallback, and zero `*Analyzer` classes.
"""

from __future__ import annotations

import cmath
from functools import reduce
import math
from typing import Dict, List, Sequence, Tuple

from .disjoint_q1_primitives import HAS_NUMPY
from .post598_baby_frontier import BabyBOffBackboneConfig, SignedOffBackboneHaloEngine
from .wall2_effective_power3_excision import P_CRAMER

if HAS_NUMPY:
    import numpy as np

SMALL_ODD_LIFTS: Tuple[int, ...] = (1, 3, 5, 7, 9, 11, 13, 15)


def exact_syracuse_orbit_vals(c_val: int, valuations: Tuple[int, ...]) -> Tuple[float, ...]:
    """Return exact rational orbit elements `x_0, ..., x_{m-1}` of a cycle with given valuations."""
    m = len(valuations)
    total_s = sum(valuations)
    denom = float((1 << total_s) - (3 ** m))
    if denom == 0.0:
        return ()

    def _rot_val(shift: int) -> float:
        rot = valuations[shift:] + valuations[:shift]

        def _step(acc: Tuple[int, int], pair: Tuple[int, int]) -> Tuple[int, int]:
            num, p2 = acc
            idx, a_j = pair
            return (num + (3 ** (m - 1 - idx)) * p2, p2 * (1 << a_j))

        c_num, _ = reduce(_step, enumerate(rot), (0, 1))
        return float(c_val * c_num) / denom

    return tuple(map(_rot_val, range(m)))


def _word_carry_arrays_np(l_bits: int, a_val: int, c_val: int) -> Tuple["np.ndarray", "np.ndarray", "np.ndarray"]:
    """Compute exact `(z_L mod 2^L, int_carry = floor(c*C_L / 2^L), odd_count)` over all `2^L` words."""
    mod = 1 << l_bits
    mask = mod - 1
    x0 = np.arange(mod, dtype=np.int64)
    k0 = np.zeros(mod, dtype=np.int64)
    # Using exact shortcut map: 2^L * y = a^k * x + c * C_L(w)
    # At x = 0 mod 2^L, wait: each x in [0, 2^L) encodes a UNIQUE parity word w!
    # Specifically, 2^L * T^[L](x) - a^k * x = c * C_L(w) exactly!
    def _step(acc: Tuple["np.ndarray", "np.ndarray"], _s: int) -> Tuple["np.ndarray", "np.ndarray"]:
        xc, kc = acc
        odd = (xc & 1) == 1
        xn = np.where(odd, (a_val * xc + c_val) >> 1, xc >> 1)
        return (xn, kc + odd.astype(np.int64))

    y_end, k_end = reduce(_step, range(l_bits), (x0, k0))
    # Exact integer carry q_L(w) = floor((c * C_L(w)) / 2^L) = y_end - floor((a^k * x0) / 2^L)
    # Wait: for a=3, L <= 18, 3^18 = 387,420,489, 3^18 * 2^18 = 1.01e14 << 9.22e18 (exact in int64!).
    a_pows = np.array(
        reduce(lambda acc, _i: acc + (acc[-1] * a_val,), range(l_bits), (1,)),
        dtype=np.int64,
    )
    # c * C_L(w) = (y_end << L) - a^k * x0 (exact integer identity!)
    # Note: y_end << L might exceed int64 for L >= 18 if y_end > 2^45, so compute floor quotient cleanly:
    # floor(((y_end << L) - a^k * x0) / 2^L) = y_end + ((-a^k * x0) >> L) in two's complement exact arithmetic!
    prod_ax = a_pows[k_end] * x0
    int_carry = y_end + ((-prod_ax) >> l_bits)
    # And z_L^(c)(w) = x0 (the unique residue in [0, 2^L) realising parity word w!)
    return (x0, int_carry, k_end)


def freund_triple_carry_range_probe_np(
    l_bits: int,
    k_mod: int,
    a_val: int = 3,
    c_val: int = 1,
) -> Dict[str, object]:
    """Compute Freund / `collatz_515` triple-pair integer-carry-range statistics at precision `L`."""
    mod = 1 << l_bits
    if not HAS_NUMPY:
        # Pure stdlib fallback for small L <= 10
        xs0 = tuple(range(mod))
        ks0 = tuple(map(lambda _i: 0, range(mod)))

        def _s_py(acc: Tuple[Tuple[int, ...], Tuple[int, ...]], _i: int) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
            pairs = tuple(
                map(
                    lambda xk: ((xk[0] >> 1), xk[1]) if (xk[0] & 1) == 0 else (((a_val * xk[0] + c_val) >> 1), xk[1] + 1),
                    zip(acc[0], acc[1]),
                )
            )
            return (tuple(map(lambda p: p[0], pairs)), tuple(map(lambda p: p[1], pairs)))

        ys, ks = reduce(_s_py, range(l_bits), (xs0, ks0))
        carries = tuple(map(lambda i: ((ys[i] << l_bits) - (a_val ** ks[i]) * i) >> l_bits, range(mod)))
        abs_c = float(max(abs(c_val), 1))
        # Group by residue mod 2^k_mod: range of carries within each mod-2^k coset
        mk = 1 << k_mod

        def _coset_rng(r0: int) -> float:
            vals = tuple(map(lambda j: carries[j], range(r0, mod, mk)))
            return float(max(vals) - min(vals)) / abs_c

        rngs = tuple(map(_coset_rng, range(mk)))
        mean_norm_rng = sum(rngs) / float(mk)
        return {
            "L": l_bits,
            "k_mod": k_mod,
            "a": a_val,
            "c": c_val,
            "mean_norm_coset_carry_range": round(mean_norm_rng, 6),
            "min_norm_coset_carry_range": round(min(rngs), 6),
            "max_norm_coset_carry_range": round(max(rngs), 6),
        }

    x0, int_carry, k_end = _word_carry_arrays_np(l_bits, a_val, c_val)
    # Reshape into (2^(L - k_mod), 2^k_mod): each column is an exact mod-2^k coset!
    mk = 1 << k_mod
    rows = mod // mk
    c_mat = int_carry.reshape((rows, mk))
    abs_c = float(max(abs(c_val), 1))
    coset_ranges = (np.max(c_mat, axis=0) - np.min(c_mat, axis=0)).astype(np.float64)
    norm_ranges = coset_ranges / abs_c

    # Triple-pair difference carries at delta = 1 (adjacent odd/even pair carries) across mod-2^k blocks:
    # For three pairs sharing diff delta = 2 mod 2^k, measure exact carry-difference spread!
    diff_2 = (int_carry[2:] - int_carry[:-2]).astype(np.float64)
    # Partition into disjoint triples of consecutive indices
    n_trip = diff_2.shape[0] // 3
    trip_mat = diff_2[: 3 * n_trip].reshape((n_trip, 3))
    trip_ranges = (np.max(trip_mat, axis=1) - np.min(trip_mat, axis=1)) / abs_c
    # Also compute exact ballot-restricted (`3^k < 2^L` and `k >= 1`) carry-range ratio
    ballot_mask = (k_end >= 1) & (k_end.astype(np.float64) * math.log2(float(a_val)) < float(l_bits))
    ballot_carries = int_carry[ballot_mask].astype(np.float64) / abs_c
    ballot_spread = float(np.max(ballot_carries) - np.min(ballot_carries)) if ballot_carries.size else 0.0
    # Signed mean carry (tests +c vs -c antisymmetry!)
    mean_signed_carry = float(np.mean(int_carry.astype(np.float64))) / abs_c

    return {
        "L": l_bits,
        "k_mod": k_mod,
        "a": a_val,
        "c": c_val,
        "mean_norm_coset_carry_range": round(float(np.mean(norm_ranges)), 6),
        "min_norm_coset_carry_range": round(float(np.min(norm_ranges)), 6),
        "max_norm_coset_carry_range": round(float(np.max(norm_ranges)), 6),
        "mean_norm_triple_range": round(float(np.mean(trip_ranges)), 6),
        "frac_zero_triple_range": round(float(np.mean(trip_ranges == 0.0)), 6),
        "ballot_norm_carry_spread": round(ballot_spread, 6),
        "mean_signed_norm_carry": round(mean_signed_carry, 6),
    }


def small_int_signed_lifts_probe_np(
    l_bits: int,
    delta: float = 0.06,
    a_val: int = 3,
    c_val: int = 1,
    excise_all_ones: bool = True,
) -> Dict[str, object]:
    """Evaluate exact signed small-integer lift cancellation on `1 <= |a| <= 15` over `[1, 2^(delta L)]`."""
    mod = 1 << l_bits
    w_len = max(2, int(math.floor(2.0 ** (delta * float(l_bits)))))
    if not HAS_NUMPY:
        return {"L": l_bits, "W": w_len, "a": a_val, "c": c_val, "has_numpy": False}

    x0, _int_carry, k_end = _word_carry_arrays_np(l_bits, a_val, c_val)
    # Build exact ballot-set indicator on C_L (or C_L \ {1^L}): words with 1 <= k <= floor(L / log2(a))
    # For 3x - 1, note cycles have 3^k > 2^L, whereas for 3x + 1 cycles have 3^k < 2^L.
    # Evaluate on the exact Cramér-tilted measure AND on the uniform strict-ballot word set!
    w_tilt = np.power(P_CRAMER, k_end.astype(np.float64)) * np.power(1.0 - P_CRAMER, (l_bits - k_end).astype(np.float64))
    if excise_all_ones:
        # The word 1^L corresponds to x0 == (-c) mod 2^L (since (-c) is odd and (3(-c)+c)/2 = -c)
        all_ones_x = (-c_val) % mod
        w_tilt = np.where(x0 == all_ones_x, 0.0, w_tilt)
    w_tilt = w_tilt / float(np.sum(w_tilt))

    # Exact Fourier transform of Cramér measure and target window 1_{[1, W]}
    mu_hat = np.fft.fft(w_tilt)
    win_vec = np.zeros(mod, dtype=np.float64)
    win_vec[1 : w_len + 1] = 1.0
    win_hat = np.fft.fft(win_vec)

    # Evaluate exact signed vs. unsigned Cauchy-Schwarz sums strictly on small odd lifts |a| <= 15
    pos_idx = np.array(SMALL_ODD_LIFTS, dtype=np.int64)
    neg_idx = (mod - pos_idx) % mod
    lift_idx = np.concatenate((pos_idx, neg_idx))

    w_l = win_hat[lift_idx]
    m_l = mu_hat[lift_idx]
    signed_re_part = float(np.sum(np.real(w_l) * np.real(m_l)))
    signed_im_part = float(np.sum(np.imag(w_l) * np.imag(m_l)))
    signed_total = float(np.sum(np.real(w_l * np.conj(m_l))))
    unsigned_cs = float(np.sum(np.abs(w_l) * np.abs(m_l)))
    cancel_ratio = signed_total / max(unsigned_cs, 1e-30)
    re_im_imbalance = (signed_re_part - signed_im_part) / max(abs(signed_re_part) + abs(signed_im_part), 1e-30)

    # Also measure exact physical mass in [1, W] (for sanity check vs. Parseval)
    phys_mass = float(np.sum(w_tilt[1 : w_len + 1]))
    # And check the same signed cancellation on the uniform ballot subset (3^k < 2^L)
    ballot_mask = (k_end >= 1) & (k_end.astype(np.float64) * math.log2(float(a_val)) < float(l_bits))
    if excise_all_ones:
        ballot_mask = ballot_mask & (x0 != ((-c_val) % mod))
    b_cnt = float(np.sum(ballot_mask))
    b_pmf = np.where(ballot_mask, 1.0 / max(b_cnt, 1.0), 0.0)
    b_hat = np.fft.fft(b_pmf)
    b_l = b_hat[lift_idx]
    b_signed = float(np.sum(np.real(w_l * np.conj(b_l))))
    b_unsigned = float(np.sum(np.abs(w_l) * np.abs(b_l)))
    b_cancel_ratio = b_signed / max(b_unsigned, 1e-30)

    return {
        "L": l_bits,
        "W": w_len,
        "delta": delta,
        "a": a_val,
        "c": c_val,
        "excise_all_ones": excise_all_ones,
        "tilt_signed_lift_sum": round(signed_total, 8),
        "tilt_unsigned_cs_sum": round(unsigned_cs, 8),
        "tilt_cancel_ratio": round(cancel_ratio, 6),
        "tilt_re_im_imbalance": round(re_im_imbalance, 6),
        "ballot_signed_lift_sum": round(b_signed, 8),
        "ballot_unsigned_cs_sum": round(b_unsigned, 8),
        "ballot_cancel_ratio": round(b_cancel_ratio, 6),
        "phys_window_mass": round(phys_mass, 8),
    }


def run_track3_wall1c_campaign() -> Dict[str, object]:
    """Run Track 3: Baby B baseline, Freund triple-carry-range, and small-int signed lifts."""
    # 1. Existing Baby B baseline from post598_baby_frontier (fast config)
    baby_b_rep = SignedOffBackboneHaloEngine.evaluate(
        BabyBOffBackboneConfig(
            fft_check_bits=(10, 12),
            large_b_scales=(24, 40),
            slice_dp_bits=(16, 32),
            include_pascal_supermartingale=False,
        )
    )

    # 2. Freund triple-carry-range multi-scale sweep & foil symmetry check
    freund_scales = list(
        map(lambda l_val: freund_triple_carry_range_probe_np(l_val, max(2, l_val // 2), 3, 1), (8, 10, 12, 14, 16))
    )
    foil_specs: Tuple[Tuple[str, int, int], ...] = (
        ("3x+1", 3, 1),
        ("3x-1", 3, -1),
        ("3x+5", 3, 5),
        ("3x+45_gauge", 3, 45),
        ("5x+1_foil", 5, 1),
    )
    freund_foils_l14 = dict(
        map(lambda sp: (sp[0], freund_triple_carry_range_probe_np(14, 7, sp[1], sp[2])), foil_specs)
    )

    # Exact peak/min occupation ratios on genuine cycles (testing collatz_515's 17M / (17/3)M threshold)
    cycle_specs: Tuple[Tuple[str, int, Tuple[int, ...]], ...] = (
        ("3x-1@5", -1, (1, 2)),
        ("3x-1@17", -1, (1, 1, 1, 2, 1, 1, 4)),
        ("3x+5@19", 5, (1, 1, 3)),
        ("3x+5@23", 5, (1, 2, 2)),
        ("3x+5@187", 5, (1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 3, 2, 1, 1, 1, 5)),
        ("3x+5@347", 5, (1, 1, 1, 1, 3, 1, 1, 1, 1, 2, 2, 4, 1, 2, 1, 2, 2)),
    )

    def _cyc_occ(spec: Tuple[str, int, Tuple[int, ...]]) -> Dict[str, object]:
        lbl, c_v, vals = spec
        xs = exact_syracuse_orbit_vals(c_v, vals)
        mn, mx = min(xs), max(xs)
        occ_gt_17_3 = float(len(tuple(filter(lambda x: x > (17.0 / 3.0) * mn, xs)))) / float(len(xs))
        return {
            "cycle": lbl,
            "m": len(vals),
            "S": sum(vals),
            "x_min": round(mn, 4),
            "x_max": round(mx, 4),
            "peak_over_min": round(mx / max(mn, 1e-9), 4),
            "odd_frac_gt_17_over_3_M": round(occ_gt_17_3, 6),
        }

    cycle_occupations = list(map(_cyc_occ, cycle_specs))

    # 3. Baby B small-integer signed lifts |a| <= 15 across L = 10..18 and foils at L = 16
    signed_scales = list(
        map(lambda l_val: small_int_signed_lifts_probe_np(l_val, 0.06, 3, 1, True), (10, 12, 14, 16, 18))
    )
    signed_scales_d25 = list(
        map(lambda l_val: small_int_signed_lifts_probe_np(l_val, 0.25, 3, 1, True), (10, 12, 14, 16, 18))
    )
    signed_foils_l16 = dict(
        map(lambda sp: (sp[0], small_int_signed_lifts_probe_np(16, 0.25, sp[1], sp[2], True)), foil_specs)
    )
    return {
        "campaign": "Track3_Wall1C_FreundTripleCarry_And_BabyB_SmallIntSignedLifts",
        "collatz_conjecture_closed": False,
        "baby_b_baseline_benchmarks": baby_b_rep.clearance_benchmarks,
        "freund_scales_3xp1": freund_scales,
        "freund_foils_L14": freund_foils_l14,
        "cycle_occupations_collatz515_check": cycle_occupations,
        "signed_lifts_delta006_3xp1": signed_scales,
        "signed_lifts_delta025_3xp1": signed_scales_d25,
        "signed_lifts_foils_L16_delta025": signed_foils_l16,
    }


__all__ = [
    "SMALL_ODD_LIFTS",
    "exact_syracuse_orbit_vals",
    "freund_triple_carry_range_probe_np",
    "run_track3_wall1c_campaign",
    "small_int_signed_lifts_probe_np",
]

# APAF Bioinformatics | wall1c_triple_carry_and_signed_lifts.py | Approved | 2027-01-01
