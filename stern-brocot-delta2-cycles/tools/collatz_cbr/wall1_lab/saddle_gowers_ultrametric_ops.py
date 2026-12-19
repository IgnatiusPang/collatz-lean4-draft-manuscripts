"""Reusable complex saddle-circle, Gowers U^3 quadratic, & 2-adic ultrametric branching ops."""

from __future__ import annotations

from dataclasses import dataclass

import cmath
from collections import Counter
from functools import reduce
from itertools import combinations, product
import math
from typing import Dict, Sequence, Tuple

from .fourier_2adic import radix2_fft
from .grid2d import LOG2_DIV_LOG3, LOG2_DIV_LOG5, v2
from .toeplitz_sieve_slice_ops import (
    hermitian_toeplitz_selberg_bound,
    vaaler_and_fejerq_majorant_scan,
)

from .math_primitives import (
    delta_from_mu as _delta_from_spec,
    radix2_forward_dft as _radix2_forward_dft,
)


_NORM_EPS = 1e-10
_WEYL_QUADRATIC_MULTIPLIERS = (1, 2, 3, 4, 5, 7, 9, 15, 27)






def saddle_circle_transfer_spectrum(
    b_len: int,
    theta: float,
    p_val: float = LOG2_DIV_LOG3,
    a_val: int = 3,
    c_val: int = 1,
) -> Tuple[complex, ...]:
    """Build exact 1-step complex saddle-circle transfer `M_B(r; theta)` (`O(2^B)`)."""
    if b_len < 1:
        raise ValueError("saddle_circle_transfer_spectrum requires b_len >= 1")
    q0_val = 1.0 - float(p_val)
    z_tilt = float(p_val) * cmath.exp(1j * float(theta))

    def _step(prev_m: Tuple[complex, ...], _b: int) -> Tuple[complex, ...]:
        half = len(prev_m)
        mod = half << 1
        mask_half = half - 1
        mask_mod = mod - 1
        inv_a = pow(a_val, -1, mod)
        two_pi = -2j * math.pi / float(mod)

        def _eval_r(r_val: int) -> complex:
            r0 = r_val & mask_half
            ri = (r_val * inv_a) & mask_mod
            ang = (c_val * ri) & mask_mod
            return q0_val * prev_m[r0] + z_tilt * cmath.exp(two_pi * float(ang)) * prev_m[ri & mask_half]

        return tuple(map(_eval_r, range(mod)))

    return reduce(_step, range(b_len), (1.0 + 0.0j,))


def _extract_hamming_slice_spectrum(
    circle_specs: Tuple[Tuple[complex, ...], ...],
    thetas: Tuple[float, ...],
    b_len: int,
    m0: int,
    p_val: float,
    q0_val: float,
) -> Tuple[Tuple[complex, ...], float, float, float]:
    """Extract exact fixed-Hamming slice `nu_{B, m0}` via root-of-unity Cauchy integral."""
    n_pts = len(circle_specs)
    mod_b = len(circle_specs[0])
    scale = 1.0 / (
        float(math.comb(b_len, m0))
        * (q0_val ** (b_len - m0))
        * (p_val ** m0)
        * float(n_pts)
    )
    phase_w = tuple(cmath.exp(-1j * float(m0) * th) for th in thetas)

    def _eval_r(r_val: int) -> Tuple[complex, float, float]:
        raw = sum(phase_w[j] * circle_specs[j][r_val] for j in range(n_pts))
        abs_sum = sum(abs(circle_specs[j][r_val]) for j in range(n_pts))
        cancel = abs(raw) / abs_sum if abs_sum > 0.0 else 0.0
        return raw * scale, cancel, 1.0 if abs_sum > 0.0 else 0.0

    rows = tuple(map(_eval_r, range(mod_b)))
    nu_hat = tuple(row[0] for row in rows)
    odd_rows = tuple(rows[r] for r in range(1, mod_b, 2))
    mean_odd_cancel = sum(row[1] for row in odd_rows) / float(len(odd_rows))
    return nu_hat, rows, mean_odd_cancel


def saddle_circle_hamming_majorant_profile(
    b_len: int,
    k_bits: int,
    a_val: int = 3,
    c_val: int = 1,
    include_toeplitz: bool = True,
) -> Dict[str, object]:
    """Extract Mersenne-free fixed-Hamming slice `nu_{B, m0}` & test Vaaler/Fejer-q/Toeplitz bounds."""
    if b_len < 6 or k_bits < 2 or k_bits >= b_len:
        raise ValueError("saddle_circle_hamming_majorant_profile requires b_len >= 6 and 2 <= k_bits < b_len")
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    p_val = LOG2_DIV_LOG3 if a_val == 3 else (LOG2_DIV_LOG5 if a_val == 5 else math.log(2.0) / math.log(float(a_val)))
    q0_val = 1.0 - p_val
    m0 = int(math.floor(float(b_len) * p_val))
    n_pts = b_len + 1
    thetas = tuple(2.0 * math.pi * float(j) / float(n_pts) for j in range(n_pts))

    circle_specs = tuple(
        saddle_circle_transfer_spectrum(b_len, th, p_val=p_val, a_val=a_val, c_val=c_val)
        for th in thetas
    )

    def _circle_parseval_err(idx: int) -> float:
        spec = circle_specs[idx]
        th = thetas[idx]
        lhs = sum(abs(spec[r]) ** 2 for r in range(1, mod_b, 2)) / float(mod_b >> 1)
        rhs = (abs(complex(q0_val) - p_val * cmath.exp(1j * th)) ** 2) * ((q0_val * q0_val + p_val * p_val) ** (b_len - 1))
        return abs(lhs - rhs)

    parseval_circle_err = max(map(_circle_parseval_err, range(n_pts)))

    nu_hat, raw_rows, mean_odd_cancel = _extract_hamming_slice_spectrum(
        circle_specs, thetas, b_len, m0, p_val, q0_val
    )
    nu_phys = tuple(v.real / float(mod_b) for v in radix2_fft(nu_hat))
    n_slice = math.comb(b_len, m0)
    atom_wt = 1.0 / float(n_slice)
    slice_phys_err = max(min(abs(v), abs(v - atom_wt)) for v in nu_phys)
    max_atom_mult = round(max(nu_phys) * float(n_slice))
    mersenne_res = c_val & mask_b
    mersenne_zero_err = abs(nu_phys[mersenne_res])
    nu_mass_err = abs(sum(nu_phys) - 1.0)

    # Check exact reflection `x <-> -x` for c -> -c across the saddle circle.
    neg_specs = tuple(
        saddle_circle_transfer_spectrum(b_len, th, p_val=p_val, a_val=a_val, c_val=-c_val)
        for th in thetas
    )
    neg_hat, _nr, _nm = _extract_hamming_slice_spectrum(neg_specs, thetas, b_len, m0, p_val, q0_val)
    neg_phys = tuple(v.real / float(mod_b) for v in radix2_fft(neg_hat))
    refl_err = max(abs(neg_phys[x] - nu_phys[(-x) & mask_b]) for x in range(mod_b))

    delta_nu = _delta_from_spec(nu_hat)
    odd_b = tuple(range(1, mod_b, 2))
    n_ik = len(range(1, 1 << k_bits, 2))
    top_cs = math.sqrt(0.5 * float(n_ik) * sum(abs(delta_nu[r]) ** 2 for r in odd_b))

    nonzero_odd = tuple(x for x in odd_b if nu_phys[x] > 0.5 * atom_wt)
    worst_odd_x0 = nonzero_odd[0] if nonzero_odd else 1
    vf_x1 = vaaler_and_fejerq_majorant_scan(b_len, k_bits, nu_hat, nu_phys, 1)
    vf_odd = vaaler_and_fejerq_majorant_scan(b_len, k_bits, nu_hat, nu_phys, worst_odd_x0)
    vaaler_best = min(vf_odd["vaaler_rows"], key=lambda r: float(r["odd_delta_l1_ratio"]))
    fejer_best = min(vf_odd["fejer_rows"], key=lambda r: float(r["odd_delta_l1_ratio"]))

    all_vf = vf_x1["vaaler_rows"] + vf_x1["fejer_rows"] + vf_odd["vaaler_rows"] + vf_odd["fejer_rows"]
    maj_viols = sum(int(r["maj_viol"]) + int(r["neg_viol"]) for r in all_vf)
    spec_id_err = max(float(r["spec_id_err"]) for r in all_vf)

    r_pow = pow(a_val, m0, mod_b)
    r_prev = pow(a_val, max(0, m0 - 1), mod_b)
    r_pow_cancel = float(raw_rows[r_pow][1])
    r_prev_cancel = float(raw_rows[r_prev][1])

    out: Dict[str, object] = {
        "b_len": b_len,
        "k_bits": k_bits,
        "m0": m0,
        "a_val": a_val,
        "c_val": c_val,
        "n_slice": n_slice,
        "parseval_circle_err": parseval_circle_err,
        "slice_phys_err": slice_phys_err,
        "nu_mass_err": nu_mass_err,
        "mersenne_zero_err": mersenne_zero_err,
        "refl_err": refl_err,
        "max_atom_mult": max_atom_mult,
        "worst_odd_x0": worst_odd_x0,
        "top_cs": top_cs,
        "maj_viols": maj_viols,
        "spec_id_err": spec_id_err,
        "vaaler_min_odd_delta": float(vaaler_best["odd_delta_l1_ratio"]),
        "vaaler_signed_worst": float(vf_odd["vaaler_rows"][-1]["signed_ratio"]),
        "vaaler_signed_x1": float(vf_x1["vaaler_rows"][-1]["signed_ratio"]),
        "fejer_min_odd_delta": float(fejer_best["odd_delta_l1_ratio"]),
        "fejer_q_best": int(fejer_best["q"]),
        "fejer_signed_q4": float(vf_odd["fejer_rows"][-1]["signed_ratio"]),
        "r_pow": r_pow,
        "r_pow_abs_nu": abs(nu_hat[r_pow]),
        "r_pow_cancel": r_pow_cancel,
        "r_prev_abs_nu": abs(nu_hat[r_prev]),
        "r_prev_cancel": r_prev_cancel,
        "mean_odd_cancel": mean_odd_cancel,
    }

    if include_toeplitz:
        max_r = min(128, (mod_b >> 1) - 1, max(1, n_slice // 2))
        t_x1 = hermitian_toeplitz_selberg_bound(nu_hat, 1, max_r, ridge=1e-11)
        t_odd = hermitian_toeplitz_selberg_bound(nu_hat, worst_odd_x0, max_r, ridge=1e-11)
        t_neg = hermitian_toeplitz_selberg_bound(neg_hat, (-worst_odd_x0) & mask_b, max_r, ridge=1e-11)
        out.update(
            {
                "toeplitz_max_r": max_r,
                "toep_maj_viols": int(t_x1["majorant_viol"]) + int(t_odd["majorant_viol"]),
                "toep_solve_err": max(float(t_x1["solve_err"]), float(t_odd["solve_err"])),
                "toep_expect_err": max(float(t_x1["exact_expectation_err"]), float(t_odd["exact_expectation_err"])),
                "toep_phi0_err": max(float(t_x1["phi_at_x0_err"]), float(t_odd["phi_at_x0_err"])),
                "toep_refl_err": abs(float(t_odd["selberg_bound"]) - float(t_neg["selberg_bound"])),
                "toep_x1_selberg_scaled": float(mod_b) * float(t_x1["selberg_bound"]),
                "toep_odd_selberg_scaled": float(mod_b) * float(t_odd["selberg_bound"]),
                "toep_odd_true_scaled": float(mod_b) * float(t_odd["true_mass"]),
            }
        )
    return out


def _strict_ballot_survivors_with_traces(
    b_len: int,
    horizons: Tuple[int, ...],
    a_val: int,
    c_val: int,
) -> Tuple[int, Dict[int, Tuple[Tuple[int, int, int], ...]]]:
    """Enumerate `[2^B, 2^{B+1})` strict-ballot survivors keeping `(x0, word_bits, m_tot)`."""
    ambient = 1 << b_len
    max_h = max(horizons)
    h_set = set(horizons)
    pow_a = tuple(a_val ** m for m in range(max_h + 1))
    # Frontier state tuple: `(x0, x_cur, m_cur, cw_cur, word_bits)`.
    init_active = tuple((x0, x0, 0, 0, 0) for x0 in range(ambient + 1, ambient << 1, 2))

    def _step(
        acc: Tuple[Tuple[Tuple[int, int, int, int, int], ...], int, Dict[int, Tuple[Tuple[int, int, int], ...]]],
        t_idx: int,
    ) -> Tuple[Tuple[Tuple[int, int, int, int, int], ...], int, Dict[int, Tuple[Tuple[int, int, int], ...]]]:
        active, alg_v, rec = acc
        t1 = t_idx + 1
        pow2_t1 = 1 << t1
        pow2_t = 1 << t_idx

        def _adv(st: Tuple[int, int, int, int, int]) -> Tuple[Tuple[int, int, int, int, int], int]:
            x0, x_cur, m_cur, cw_cur, w_bits = st
            bit = x_cur & 1
            x_nxt = (a_val * x_cur + c_val) >> 1 if bit == 1 else (x_cur >> 1)
            m_nxt = m_cur + bit
            cw_nxt = (a_val * cw_cur + pow2_t) if bit == 1 else cw_cur
            w_nxt = w_bits | (bit << t_idx)
            bad = 0 if (x_nxt << t1) == (pow_a[m_nxt] * x0 + c_val * cw_nxt) else 1
            return (x0, x_nxt, m_nxt, cw_nxt, w_nxt), bad

        stepped = tuple(map(_adv, active))
        step_bad = sum(row[1] for row in stepped)
        surv_next = tuple(row[0] for row in stepped if pow_a[row[0][2]] > pow2_t1)
        if t1 in h_set:
            rec[t1] = tuple((row[0], row[4], row[2]) for row in surv_next)
        return surv_next, alg_v + step_bad, rec

    _, alg_viols, recorded = reduce(_step, range(max_h), (init_active, 0, {}))
    return alg_viols, recorded


def _exact_additive_energy(vals: Tuple[int, ...], mask_n: int) -> int:
    """Compute exact integer additive energy `E_+(S) = sum_d r_{S-S}(d)^2` loop-free."""
    n_s = len(vals)
    if n_s == 0:
        return 0
    if n_s == 1:
        return 1
    diffs = Counter((a - b) & mask_n for a, b in product(vals, vals))
    return sum(cnt * cnt for cnt in diffs.values())


def _gowers_horizon_stats(
    n_mod: int,
    shifts: Tuple[int, ...],
    horizon: int,
    check_direct_u3_fft: bool,
) -> Dict[str, object]:
    """Compute exact Gowers U^2, U^3, 3-APs, & quadratic Weyl/Gauss bias for one horizon."""
    mask_n = n_mod - 1
    n_s = len(shifts)
    delta = float(n_s) / float(n_mod)
    if n_s == 0:
        return {
            "horizon": horizon,
            "n_surv": 0,
            "delta": 0.0,
            "eplus_fft_err": 0.0,
            "u3_fft_err": 0.0,
            "ap3_fft_err": 0.0,
            "mono_viol": 0,
            "u2_over_u1": 1.0,
            "u3_over_u2": 1.0,
            "centred_u2_bias": 0.0,
            "centred_u3_bias": 0.0,
            "ap3_cyc_ratio": 1.0,
            "ap3_int_ratio": 1.0,
            "ap3_int_count": 0,
            "max_quad_weyl_bias": 0.0,
            "argmax_quad_a": 1,
        }

    s_set = frozenset(shifts)
    ind = [0.0j] * n_mod

    def _set_one(buf: list, xv: int) -> list:
        buf[xv] = 1.0 + 0.0j
        return buf

    ind_vec = reduce(_set_one, shifts, ind)
    f_hat = _radix2_forward_dft(ind_vec)

    # Exact U^2 additive energy and FFT Parseval cross-check (relative error for float64 stability).
    e_plus = _exact_additive_energy(shifts, mask_n)
    e_plus_fft = sum(abs(v) ** 4 for v in f_hat) / float(n_mod)
    eplus_fft_err = abs(float(e_plus) - e_plus_fft) / max(1.0, float(e_plus))

    u1_norm = delta
    u2_norm = (float(e_plus) / float(n_mod * n_mod * n_mod)) ** 0.25
    centred_e2 = float(e_plus_fft - float(n_s ** 4) / float(n_mod))
    centred_u2 = (max(0.0, centred_e2) / float(n_mod * n_mod * n_mod)) ** 0.25
    centred_u2_bias = centred_u2 / delta if delta > 0.0 else 0.0

    # Exact sparse integer Q_3(S) = sum_{h in S - S} E_+(S cap (S - h)).
    uniq_h = tuple(sorted({(a - b) & mask_n for a, b in product(shifts, shifts)}))

    def _eh(h_val: int) -> int:
        s_h = tuple(x for x in shifts if ((x + h_val) & mask_n) in s_set)
        return _exact_additive_energy(s_h, mask_n)

    q3_int = sum(map(_eh, uniq_h))
    n4 = float(n_mod ** 4)
    u3_norm = (float(q3_int) / n4) ** 0.125

    u3_fft_err = 0.0
    centred_u3_bias = 0.0
    if check_direct_u3_fft and n_mod <= 256:
        inv_n = 1.0 / float(n_mod)

        def _u3_fft_h(h_val: int) -> Tuple[float, float]:
            dh_raw = tuple(
                complex(
                    (1.0 if (x in s_set and ((x + h_val) & mask_n) in s_set) else 0.0),
                    0.0,
                )
                for x in range(n_mod)
            )
            dh_cen = tuple(
                complex(
                    ((1.0 if x in s_set else 0.0) - delta)
                    * ((1.0 if ((x + h_val) & mask_n) in s_set else 0.0) - delta),
                    0.0,
                )
                for x in range(n_mod)
            )
            fh_raw = _radix2_forward_dft(dh_raw)
            fh_cen = _radix2_forward_dft(dh_cen)
            return sum(abs(v) ** 4 for v in fh_raw), sum(abs(v) ** 4 for v in fh_cen)

        h_pairs = tuple(map(_u3_fft_h, range(n_mod)))
        q3_fft = sum(r[0] for r in h_pairs) * inv_n
        q3_cen = sum(r[1] for r in h_pairs) * inv_n
        u3_fft_err = abs(float(q3_int) - q3_fft) / max(1.0, float(q3_int))
        centred_u3 = (max(0.0, q3_cen) / n4) ** 0.125
        centred_u3_bias = centred_u3 / delta if delta > 0.0 else 0.0

    mono_viol = 1 if (u1_norm > u2_norm + 1e-12 or u2_norm > u3_norm + 1e-12) else 0

    # Cyclic 3-AP exact count (bijection `(x, d) <-> (x, y = x + d)`) & Fourier check + integer 3-APs.
    cyc_ap3_int = sum(1 for x, y in product(shifts, shifts) if ((2 * y - x) & mask_n) in s_set)
    cyc_ap3_fft = (
        sum((f_hat[r] * f_hat[r] * f_hat[(2 * n_mod - 2 * r) & mask_n]).real for r in range(n_mod))
        / float(n_mod)
    )
    ap3_fft_err = abs(float(cyc_ap3_int) - cyc_ap3_fft) / max(1.0, float(cyc_ap3_int))
    exp_cyc_ap3 = (delta ** 3) * float(n_mod * n_mod)
    ap3_cyc_ratio = float(cyc_ap3_int) / exp_cyc_ap3 if exp_cyc_ap3 > 0.0 else 1.0

    odd_shifts = tuple(x for x in shifts if x & 1)
    ap3_int_count = sum(
        1 for x, z in combinations(odd_shifts, 2) if ((x + z) >> 1) in s_set
    )
    exp_int_ap3_exact = (delta ** 3) * float(n_mod * max(0, n_mod - 4)) * 0.5
    ap3_int_ratio = float(ap3_int_count) / exp_int_ap3_exact if exp_int_ap3_exact > 0.0 else 1.0

    # Quadratic Weyl/Gauss bias across odd/small quadratic multipliers `a`.
    inv_n = 1.0 / float(n_mod)
    two_pi_i = -2j * math.pi * inv_n

    def _weyl_a(a_mult: int) -> Tuple[int, float]:
        q_buf = [0.0j] * n_mod

        def _mark_q(buf: list, xv: int) -> list:
            buf[xv] = cmath.exp(two_pi_i * float((a_mult * xv * xv) & mask_n))
            return buf

        q_vec = reduce(_mark_q, shifts, q_buf)
        # radix2_fft gives sum_x q_vec[x] e(+r x / N), sweeping all linear shifts b in [0, N).
        spec_b = radix2_fft(q_vec)
        return a_mult, max(abs(v) for v in spec_b) / float(n_s)

    weyl_rows = tuple(map(_weyl_a, _WEYL_QUADRATIC_MULTIPLIERS))
    best_weyl = max(weyl_rows, key=lambda r: r[1])

    return {
        "horizon": horizon,
        "n_surv": n_s,
        "delta": delta,
        "eplus_fft_err": eplus_fft_err,
        "u3_fft_err": u3_fft_err,
        "ap3_fft_err": ap3_fft_err,
        "mono_viol": mono_viol,
        "u1_norm": u1_norm,
        "u2_norm": u2_norm,
        "u3_norm": u3_norm,
        "u2_over_u1": u2_norm / u1_norm if u1_norm > 0.0 else 1.0,
        "u3_over_u2": u3_norm / u2_norm if u2_norm > 0.0 else 1.0,
        "centred_u2_bias": centred_u2_bias,
        "centred_u3_bias": centred_u3_bias,
        "cyc_ap3_int": cyc_ap3_int,
        "ap3_cyc_ratio": ap3_cyc_ratio,
        "ap3_int_count": ap3_int_count,
        "ap3_int_ratio": ap3_int_ratio,
        "max_quad_weyl_bias": float(best_weyl[1]),
        "argmax_quad_a": int(best_weyl[0]),
    }


def gowers_u3_and_quadratic_bias_profile(
    b_len: int,
    horizons: Sequence[int] = (16, 24),
    a_val: int = 3,
    c_val: int = 1,
    check_direct_u3_fft: bool = False,
) -> Dict[str, object]:
    """Audit Gowers `U^2`/`U^3`, cyclic & integer 3-APs, & quadratic Weyl/Gauss bias on `W_B(L)`."""
    if b_len < 4 or not horizons:
        raise ValueError("gowers_u3_and_quadratic_bias_profile requires b_len >= 4 and non-empty horizons")
    h_tuple = tuple(sorted(set(int(h) for h in horizons)))
    n_mod = 1 << b_len
    alg_viols, recorded = _strict_ballot_survivors_with_traces(b_len, h_tuple, a_val, c_val)

    def _run_h(l_tot: int) -> Dict[str, object]:
        rows = recorded.get(l_tot, ())
        shifts = tuple(row[0] - n_mod for row in rows)
        return _gowers_horizon_stats(n_mod, shifts, l_tot, check_direct_u3_fft)

    h_rows = tuple(map(_run_h, h_tuple))
    l2b = next((r for r in h_rows if int(r["horizon"]) == 2 * b_len), h_rows[0])
    return {
        "b_len": b_len,
        "a_val": a_val,
        "c_val": c_val,
        "alg_viols": alg_viols,
        "eplus_fft_err": max(float(r["eplus_fft_err"]) for r in h_rows),
        "u3_fft_err": max(float(r["u3_fft_err"]) for r in h_rows),
        "ap3_fft_err": max(float(r["ap3_fft_err"]) for r in h_rows),
        "mono_viols": sum(int(r["mono_viol"]) for r in h_rows),
        "horizon_rows": list(h_rows),
        "l2b_row": l2b,
        "last_row": h_rows[-1],
    }


def _trace_prefix_arrays(x0: int, depth: int, a_val: int, c_val: int) -> Dict[str, object]:
    """Precompute `(x_s, m_s, cw_s, w_bits)` up to `depth` steps once per survivor."""
    def _step(
        acc: Tuple[int, int, int, int, list, list, list],
        t_idx: int,
    ) -> Tuple[int, int, int, int, list, list, list]:
        x_cur, m_cur, cw_cur, w_bits, xs, ms, cws = acc
        bit = x_cur & 1
        x_nxt = (a_val * x_cur + c_val) >> 1 if bit == 1 else (x_cur >> 1)
        m_nxt = m_cur + bit
        cw_nxt = (a_val * cw_cur + (1 << t_idx)) if bit == 1 else cw_cur
        w_nxt = w_bits | (bit << t_idx)
        xs.append(x_nxt)
        ms.append(m_nxt)
        cws.append(cw_nxt)
        return x_nxt, m_nxt, cw_nxt, w_nxt, xs, ms, cws

    _xc, _mc, _cc, w_bits, xs, ms, cws = reduce(
        _step, range(depth), (x0, 0, 0, 0, [x0], [0], [0])
    )
    return {
        "x0": x0,
        "w_bits": w_bits,
        "xs": tuple(xs),
        "ms": tuple(ms),
        "cws": tuple(cws),
    }


def _ultrametric_baseline_constants(b_len: int, pow2_half: Tuple[float, ...]) -> Tuple[float, float]:
    """Compute exact uniform odd-seed `[2^B, 2^{B+1})` baselines for `2^{v2/2}` & `(dx/2^B)^{-1/2}`."""
    n_odd = 1 << (b_len - 1)
    if n_odd < 2:
        return 1.0, 1.0
    n_pairs = float(n_odd * (n_odd - 1) // 2)
    # Exact unordered odd-pair sum of `2^{v_2(2d)/2}`: count of `v_2 == s` (`1<=s<=B-1`) is `2^{B-2} * 2^{B-1-s}`?
    # Check: total unordered pairs with `v_2(y - x) == s` among `2^{B-1}` odd numbers is `2^{B-1} * 2^{B-1-s} / 2 = 2^{2B-3-s}`.
    r2_sum = sum(float(1 << (2 * b_len - 3 - s)) * pow2_half[s] for s in range(1, b_len))
    # Exact unordered odd-pair sum of `((2*d) / 2^B)^{-1/2}` for `d = 1..2^{B-1}-1`.
    amb_sqrt = math.sqrt(float(1 << b_len))
    rinf_sum = amb_sqrt * sum(float(n_odd - d) / math.sqrt(float(2 * d)) for d in range(1, n_odd))
    return r2_sum / n_pairs, rinf_sum / n_pairs


def _eval_ultrametric_horizon(
    b_len: int,
    a_val: int,
    c_val: int,
    horizon: int,
    traces: Tuple[Dict[str, object], ...],
    pow_a: Tuple[int, ...],
    pow2_half: Tuple[float, ...],
    base_r2: float,
    base_rinf: float,
) -> Dict[str, object]:
    """Verify exact 2-adic branching laws and compute Riesz energies over unordered survivor pairs."""
    n_s = len(traces)
    ambient = 1 << b_len
    if n_s < 2:
        return {
            "horizon": horizon,
            "n_surv": n_s,
            "n_pairs": 0,
            "split_viols": 0,
            "diff_law_viols": 0,
            "even_margin_viols": 0,
            "neg_c_ca_viols": 0,
            "s0_pairs": 0,
            "s1_pairs": 0,
            "s2_pairs": 0,
            "carry_assisted_pairs": 0,
            "mean_v2": 0.0,
            "riesz_2adic_ratio": 1.0,
            "riesz_arch_ratio": 1.0,
            "min_gap_ratio": 1.0,
            "depth_hist": {},
        }

    def _pair_check(pair: Tuple[Dict[str, object], Dict[str, object]]) -> Tuple[int, int, int, int, int, int, float, float, int]:
        ta, tb = pair
        xa = int(ta["x0"])
        xb = int(tb["x0"])
        dx = xb - xa
        s_val = v2(dx)
        q_odd = dx >> s_val
        mask_s = (1 << s_val) - 1
        wa_pref = int(ta["w_bits"]) & mask_s
        wb_pref = int(tb["w_bits"]) & mask_s
        w_a_s = (int(ta["w_bits"]) >> s_val) & 1
        w_b_s = (int(tb["w_bits"]) >> s_val) & 1
        bad_split = 0 if (wa_pref == wb_pref and w_a_s != w_b_s) else 1

        xs_a = ta["xs"][s_val]
        xs_b = tb["xs"][s_val]
        ms_val = int(ta["ms"][s_val])
        bad_diff = 0 if (xs_b - xs_a) == (pow_a[ms_val] * q_odd) else 1

        t_ev = ta if w_a_s == 0 else tb
        x_ev = int(t_ev["x0"])
        cs_val = int(t_ev["cws"][s_val])
        margin = (pow_a[ms_val] - (1 << (s_val + 1))) * x_ev + c_val * cs_val
        bad_margin = 1 if margin < 0 else 0
        is_ca = 1 if pow_a[ms_val] < (1 << (s_val + 1)) else 0
        bad_neg_ca = 1 if (c_val < 0 and is_ca == 1 and margin >= 0) else 0
        r2_term = pow2_half[s_val]
        rinf_term = math.sqrt(float(ambient) / float(dx))
        return bad_split, bad_diff, bad_margin, bad_neg_ca, s_val, is_ca, r2_term, rinf_term, dx

    pair_rows = tuple(map(_pair_check, combinations(traces, 2)))
    n_pairs = len(pair_rows)
    s_hist = Counter(row[4] for row in pair_rows)
    sorted_x = tuple(int(t["x0"]) for t in traces)
    min_gap = min(sorted_x[i + 1] - sorted_x[i] for i in range(n_s - 1))
    avg_gap = float(ambient) / float(n_s)

    r2_mean = sum(row[6] for row in pair_rows) / float(n_pairs)
    rinf_mean = sum(row[7] for row in pair_rows) / float(n_pairs)

    return {
        "horizon": horizon,
        "n_surv": n_s,
        "n_pairs": n_pairs,
        "split_viols": sum(row[0] for row in pair_rows),
        "diff_law_viols": sum(row[1] for row in pair_rows),
        "even_margin_viols": sum(row[2] for row in pair_rows),
        "neg_c_ca_viols": sum(row[3] for row in pair_rows),
        "s0_pairs": int(s_hist.get(0, 0)),
        "s1_pairs": int(s_hist.get(1, 0)),
        "s2_pairs": int(s_hist.get(2, 0)),
        "carry_assisted_pairs": sum(row[5] for row in pair_rows),
        "mean_v2": float(sum(row[4] for row in pair_rows)) / float(n_pairs),
        "riesz_2adic_ratio": r2_mean / base_r2 if base_r2 > 0.0 else 1.0,
        "riesz_arch_ratio": rinf_mean / base_rinf if base_rinf > 0.0 else 1.0,
        "min_gap_ratio": float(min_gap) / avg_gap if avg_gap > 0.0 else 1.0,
        "depth_hist": {int(k): int(v) for k, v in sorted(s_hist.items())},
    }


def ultrametric_branching_and_riesz_profile(
    b_len: int,
    horizons: Sequence[int] = (16, 24),
    a_val: int = 3,
    c_val: int = 1,
) -> Dict[str, object]:
    """Audit exact 2-adic ultrametric ballot-trie branching laws & Riesz pair-correlation."""
    if b_len < 4 or not horizons:
        raise ValueError("ultrametric_branching_and_riesz_profile requires b_len >= 4 and non-empty horizons")
    h_tuple = tuple(sorted(set(int(h) for h in horizons)))
    alg_viols, recorded = _strict_ballot_survivors_with_traces(b_len, h_tuple, a_val, c_val)
    pow_a = tuple(a_val ** m for m in range(b_len + 2))
    pow2_half = tuple(math.sqrt(float(1 << s)) for s in range(b_len + 1))
    base_r2, base_rinf = _ultrametric_baseline_constants(b_len, pow2_half)

    def _run_h(l_tot: int) -> Dict[str, object]:
        rows = recorded.get(l_tot, ())
        traces = tuple(
            _trace_prefix_arrays(row[0], min(b_len, l_tot), a_val, c_val)
            for row in sorted(rows, key=lambda r: r[0])
        )
        return _eval_ultrametric_horizon(
            b_len, a_val, c_val, l_tot, traces, pow_a, pow2_half, base_r2, base_rinf
        )

    h_rows = tuple(map(_run_h, h_tuple))
    l2b = next((r for r in h_rows if int(r["horizon"]) == 2 * b_len), h_rows[0])
    s01_viols = (
        sum(int(r["s0_pairs"]) + int(r["s1_pairs"]) for r in h_rows)
        if a_val == 3
        else 0
    )
    return {
        "b_len": b_len,
        "a_val": a_val,
        "c_val": c_val,
        "alg_viols": alg_viols,
        "split_viols": sum(int(r["split_viols"]) for r in h_rows),
        "diff_law_viols": sum(int(r["diff_law_viols"]) for r in h_rows),
        "even_margin_viols": sum(int(r["even_margin_viols"]) for r in h_rows),
        "neg_c_ca_viols": sum(int(r["neg_c_ca_viols"]) for r in h_rows),
        "s01_a3_viols": s01_viols,
        "horizon_rows": list(h_rows),
        "l2b_row": l2b,
        "last_row": h_rows[-1],
    }


@dataclass(frozen=True)
class SaddleGowersAnalyzer:
    """Immutable OOP facade over saddle-circle Hamming, Gowers U^3, & ultrametric branching profiles."""

    saddle_circle_transfer_spectrum = staticmethod(saddle_circle_transfer_spectrum)
    saddle_circle_hamming_majorant_profile = staticmethod(saddle_circle_hamming_majorant_profile)
    gowers_u3_and_quadratic_bias_profile = staticmethod(gowers_u3_and_quadratic_bias_profile)
    ultrametric_branching_and_riesz_profile = staticmethod(ultrametric_branching_and_riesz_profile)

__all__ = [
    "SaddleGowersAnalyzer",
    "gowers_u3_and_quadratic_bias_profile",
    "saddle_circle_hamming_majorant_profile",
    "saddle_circle_transfer_spectrum",
    "ultrametric_branching_and_riesz_profile",
]

# APAF Bioinformatics | saddle_gowers_ultrametric_ops.py | Approved | 2026-12-19