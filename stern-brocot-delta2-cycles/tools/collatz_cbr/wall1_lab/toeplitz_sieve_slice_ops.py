"""Reusable Selberg-Lambda^2 Toeplitz, Vaaler/Fejer-q majorant, Large Sieve, & v-slice ops."""

from __future__ import annotations

from dataclasses import dataclass

import cmath
from functools import reduce
from itertools import islice, product
import math
from typing import Dict, Sequence, Tuple

from .fourier_2adic import interval_fourier_coeff, radix2_fft
from .grid2d import (
    LOG2_DIV_LOG3,
    LOG2_DIV_LOG5,
    is_odd_prime,
    strict_ballot_word_counts,
    strict_ballot_words_exact,
    v2,
)

from .math_primitives import (
    ballot_mu_and_weights as _ballot_mu_spec,
    delta_from_mu as _delta_from_mu,
)


_NORM_EPS = 1e-10


def _mu_spec_ac(b_len: int, p_val: float, a_val: int, c_val: int) -> Tuple[complex, ...]:
    """Build exact Cramer-tilted spectrum `mu_B^{(a, c)}` via O(2^B) transfer."""
    q0_val = 1.0 - p_val

    def _step(prev_mu: Tuple[complex, ...], _b: int) -> Tuple[complex, ...]:
        half = len(prev_mu)
        mod = 2 * half
        mask_half = half - 1
        mask_mod = mod - 1
        inv_a = pow(a_val, -1, mod)
        two_pi = -2j * math.pi / float(mod)

        def _eval_r(r_val: int) -> complex:
            r0 = r_val & mask_half
            ri = (r_val * inv_a) & mask_mod
            ang = (c_val * ri) & mask_mod
            return q0_val * prev_mu[r0] + p_val * cmath.exp(two_pi * float(ang)) * prev_mu[ri & mask_half]

        return tuple(map(_eval_r, range(mod)))

    return reduce(_step, range(b_len), (1.0 + 0.0j,))








def hermitian_toeplitz_selberg_bound(
    mu_spec: Sequence[complex],
    x0: int,
    degree_r: int,
    ridge: float = 1e-12,
) -> Dict[str, object]:
    """Compute exact Selberg-Lambda^2 Toeplitz extremal bound `(1^T T_R^{-1} 1)^{-1}` via Levinson-Durbin."""
    n_mod = len(mu_spec)
    if n_mod < 2 or (n_mod & (n_mod - 1)) != 0:
        raise ValueError("hermitian_toeplitz_selberg_bound requires power-of-two spectrum length >= 2")
    eff_r = max(1, min(int(degree_r), n_mod - 1))
    two_pi_x = -2j * math.pi * float(x0 % n_mod) / float(n_mod)

    c0_raw = complex(mu_spec[0]).real
    c0_eff = c0_raw + float(ridge)

    def _c_entry(d_idx: int) -> complex:
        if d_idx == 0:
            return complex(c0_eff, 0.0)
        return cmath.exp(two_pi_x * float(d_idx)) * complex(mu_spec[d_idx]).conjugate()

    c_vec = tuple(map(_c_entry, range(eff_r + 1)))

    # Levinson-Durbin maintaining T_m a^{(m)} = (E_m, 0..0)^T and T_m y^{(m)} = 1_{m+1}.
    def _ld_step(
        state: Tuple[Tuple[complex, ...], float, Tuple[complex, ...], float, float],
        m_ord: int,
    ) -> Tuple[Tuple[complex, ...], float, Tuple[complex, ...], float, float]:
        a_vec, e_cur, y_vec, min_e, max_kap = state
        delta = sum(c_vec[m_ord + 1 - j] * a_vec[j] for j in range(m_ord + 1))
        kappa = -delta / e_cur
        kap_sq = kappa.real * kappa.real + kappa.imag * kappa.imag
        e_nxt = max(1e-15, e_cur * max(1e-15, 1.0 - kap_sq))
        mid_a = tuple(a_vec[j] + kappa * a_vec[m_ord + 1 - j].conjugate() for j in range(1, m_ord + 1))
        a_nxt = (1.0 + 0.0j,) + mid_a + (kappa,)
        eta = sum(c_vec[m_ord + 1 - j] * y_vec[j] for j in range(m_ord + 1))
        alpha = (1.0 - eta) / e_nxt
        y_pref = tuple(y_vec[j] + alpha * a_nxt[m_ord + 1 - j].conjugate() for j in range(m_ord + 1))
        y_nxt = y_pref + (alpha,)
        return (
            a_nxt,
            e_nxt,
            y_nxt,
            min(min_e, e_nxt),
            max(max_kap, math.sqrt(kap_sq)),
        )

    init_ld = ((1.0 + 0.0j,), c0_eff, (1.0 / c0_eff + 0.0j,), c0_eff, 0.0)
    _a_fin, szego_e, y_fin, min_e, max_kappa = reduce(_ld_step, range(eff_r), init_ld)

    # Direct verification: max_r |(T_R y)_r - 1|.
    def _row_residual(r_idx: int) -> float:
        lhs = sum(
            (c_vec[r_idx - k] if r_idx >= k else c_vec[k - r_idx].conjugate()) * y_fin[k]
            for k in range(eff_r + 1)
        )
        return abs(lhs - 1.0)

    solve_err = max(map(_row_residual, range(eff_r + 1)))
    sum_y = sum(y_fin)
    selberg_bound = (1.0 / sum_y).real
    lam_star = tuple(v / sum_y for v in y_fin)
    lam_norm2 = sum((v.real * v.real + v.imag * v.imag) for v in lam_star)

    # Fejer kernel uniform vector (1/(R+1), ..., 1/(R+1)).
    fejer_sum = c0_raw * float(eff_r + 1) + 2.0 * sum(
        float(eff_r + 1 - d) * c_vec[d].real for d in range(1, eff_r + 1)
    )
    fejer_bound = fejer_sum / float((eff_r + 1) ** 2)

    # Pointwise non-negative majorant Phi*(x) = |sum_{k=0}^R conj(lam_k) e(k(x-x0)/N)|^2.
    poly_coeffs = tuple(
        lam_star[k].conjugate() * cmath.exp(two_pi_x * float(k)) if k <= eff_r else 0.0j
        for k in range(n_mod)
    )
    p_vals = radix2_fft(poly_coeffs)
    phi_vals = tuple((v.real * v.real + v.imag * v.imag) for v in p_vals)
    phi_at_x0_err = abs(phi_vals[x0 % n_mod] - 1.0)

    mu_phys = tuple(v.real / float(n_mod) for v in radix2_fft(mu_spec))
    true_mass = mu_phys[x0 % n_mod]
    raw_expect = sum(mu_phys[x] * phi_vals[x] for x in range(n_mod))
    expect_with_ridge = raw_expect + float(ridge) * lam_norm2
    exact_expectation_err = abs(expect_with_ridge - selberg_bound)
    majorant_viol = 1 if (selberg_bound + _NORM_EPS) < true_mass else 0

    return {
        "n_mod": n_mod,
        "x0": x0 % n_mod,
        "degree_r": eff_r,
        "ridge": float(ridge),
        "true_mass": true_mass,
        "selberg_bound": selberg_bound,
        "fejer_bound": fejer_bound,
        "szego_e_r": szego_e,
        "min_ld_e": min_e,
        "max_kappa": max_kappa,
        "solve_err": solve_err,
        "phi_at_x0_err": phi_at_x0_err,
        "exact_expectation_err": exact_expectation_err,
        "majorant_viol": majorant_viol,
    }


def _vaaler_interval_fourier(mod_n: int, x0: int, width: int, deg_r: int) -> Tuple[complex, ...]:
    """Build Vaaler degree-`R` band-limited majorant coeffs `c_r` of `1_{[x0, x0+width)}` on `Z/NZ`."""
    alpha = (float(x0) - 0.5) / float(mod_n)
    beta = (float(x0 + width) - 0.5) / float(mod_n)
    r1 = float(deg_r + 1)

    def _coeff(r_val: int) -> complex:
        if r_val == 0:
            return complex(float(width) / float(mod_n) + 1.0 / r1, 0.0)
        u = float(r_val) / r1
        w_u = (math.pi * u * (1.0 - u) / math.tan(math.pi * u)) + u
        ker_u = (1.0 - u) / (2.0 * r1)
        saw_u = 1j * w_u / (2.0 * math.pi * float(r_val))
        e_b = cmath.exp(-2j * math.pi * float(r_val) * beta)
        e_a = cmath.exp(-2j * math.pi * float(r_val) * alpha)
        return (saw_u + ker_u) * e_b + (-saw_u + ker_u) * e_a

    return tuple(map(_coeff, range(deg_r + 1)))


def _eval_band_limited_real(mod_n: int, coeffs: Tuple[complex, ...]) -> Tuple[float, ...]:
    """Evaluate `c_0 + 2 Re sum_{r>=1} c_r e(r x / N)` at all `x in Z/NZ` via `radix2_fft`."""
    folded = [0.0j] * mod_n
    folded[0] += coeffs[0]

    def _add_r(buf: list, r_val: int) -> list:
        cr = coeffs[r_val]
        buf[r_val % mod_n] += cr
        buf[(-r_val) % mod_n] += cr.conjugate()
        return buf

    spec_folded = reduce(_add_r, range(1, len(coeffs)), folded)
    return tuple(v.real for v in radix2_fft(spec_folded))


def _fejer_kernel_hat(mod_n: int, h_val: int, r_val: int) -> float:
    """Return Fourier eigenvalue of discrete triangle Fejer kernel `K_H` at frequency `r`."""
    r_red = r_val % mod_n
    if r_red == 0:
        return 1.0
    num = math.sin(math.pi * float(r_red * h_val) / float(mod_n))
    den = float(h_val) * math.sin(math.pi * float(r_red) / float(mod_n))
    ratio = num / den
    return ratio * ratio


def _eval_majorant_metrics(
    mod_b: int,
    mu_spec: Tuple[complex, ...],
    mu_phys: Tuple[float, ...],
    delta_b: Tuple[complex, ...],
    width: int,
    x0: int,
    phi_hat: Tuple[complex, ...],
    phi_phys: Tuple[float, ...],
) -> Dict[str, float]:
    """Verify pointwise majorisation `Phi >= 1_W` and compute main/signed/odd-L1 ratios."""
    in_w = tuple(1.0 if ((x - x0) % mod_b) < width else 0.0 for x in range(mod_b))
    maj_viol = 1 if any(phi_phys[x] + _NORM_EPS < in_w[x] for x in range(mod_b)) else 0
    neg_viol = 1 if any(phi_phys[x] < -_NORM_EPS for x in range(mod_b)) else 0
    target_dens = float(width) / float(mod_b)

    signed_phys = sum(mu_phys[x] * phi_phys[x] for x in range(mod_b))
    signed_spec = (sum(phi_hat[r].conjugate() * mu_spec[r] for r in range(mod_b))).real
    spec_id_err = abs(signed_phys - signed_spec)

    odd_mu_l1 = sum(abs(phi_hat[r]) * abs(mu_spec[r]) for r in range(1, mod_b, 2))
    odd_delta_l1 = sum(abs(phi_hat[r]) * abs(delta_b[r]) for r in range(1, mod_b, 2))
    main_term = phi_hat[0].real
    return {
        "maj_viol": maj_viol,
        "neg_viol": neg_viol,
        "spec_id_err": spec_id_err,
        "main_ratio": main_term / target_dens,
        "signed_ratio": signed_phys / target_dens,
        "odd_mu_l1_ratio": odd_mu_l1 / target_dens,
        "odd_delta_l1_ratio": odd_delta_l1 / target_dens,
    }


def vaaler_and_fejerq_majorant_scan(
    b_len: int,
    k_bits: int,
    mu_spec: Tuple[complex, ...],
    mu_phys: Tuple[float, ...],
    x0: int,
) -> Dict[str, object]:
    """Run Vaaler band-limited majorant & Fejer-q (q=1..4) smoothing on window `[x0, x0+M)`."""
    mod_b = 1 << b_len
    half_b = mod_b >> 1
    width = 1 << (b_len - k_bits)
    delta_b = _delta_from_mu(mu_spec)

    r_cuts = tuple(sorted({max(1, min(val, half_b - 1)) for val in (1 << k_bits, (1 << (b_len - 2)) - 1, half_b - 1)}))

    def _run_vaaler_r(deg_r: int) -> Dict[str, object]:
        coeffs = _vaaler_interval_fourier(mod_b, x0, width, deg_r)
        phi_phys = _eval_band_limited_real(mod_b, coeffs)
        phi_hat = tuple(
            (coeffs[r] if r <= deg_r else (coeffs[mod_b - r].conjugate() if (mod_b - r) <= deg_r else 0.0j))
            for r in range(mod_b)
        )
        m = _eval_majorant_metrics(mod_b, mu_spec, mu_phys, delta_b, width, x0, phi_hat, phi_phys)
        m["deg_r"] = deg_r
        m["band_zero_max"] = 0.0
        return m

    vaaler_rows = tuple(map(_run_vaaler_r, r_cuts))

    h_val = max(2, width // 2)
    k_hat = tuple(_fejer_kernel_hat(mod_b, h_val, r) for r in range(mod_b))

    def _run_fejer_q(q_ord: int) -> Dict[str, object]:
        pad = (q_ord - 1) * (h_val - 1)
        sup_width = min(mod_b, width + 2 * pad)
        g_hat = tuple(interval_fourier_coeff(mod_b, (x0 - pad) % mod_b, sup_width, r) for r in range(mod_b))
        pow_k = tuple((k_hat[r] ** (q_ord - 1)) if q_ord > 1 else 1.0 for r in range(mod_b))
        phi_hat = tuple(g_hat[r] * pow_k[r] for r in range(mod_b))
        phi_phys = tuple(v.real for v in radix2_fft(phi_hat))
        m = _eval_majorant_metrics(mod_b, mu_spec, mu_phys, delta_b, width, x0, phi_hat, phi_phys)
        m["q"] = q_ord
        m["h_val"] = h_val
        return m

    fejer_rows = tuple(map(_run_fejer_q, (1, 2, 3, 4)))
    return {"vaaler_rows": vaaler_rows, "fejer_rows": fejer_rows}


def selberg_toeplitz_and_fejerq_profile(
    b_len: int,
    k_bits: int,
    a_val: int = 3,
    c_val: int = 1,
    include_toeplitz: bool = True,
    include_ballot: bool = False,
) -> Dict[str, object]:
    """Audit signed Selberg-Lambda^2 Toeplitz, Vaaler band-limited, & Fejer-q majorants."""
    if b_len < 6 or k_bits < 2 or k_bits >= b_len:
        raise ValueError("selberg_toeplitz_and_fejerq_profile requires b_len>=6 and 2<=k_bits<b_len")
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    width = 1 << (b_len - k_bits)
    p_val = LOG2_DIV_LOG3 if a_val == 3 else (LOG2_DIV_LOG5 if a_val == 5 else math.log(2.0) / math.log(float(a_val)))

    mu_spec = _mu_spec_ac(b_len, p_val, a_val, c_val)
    mu_phys = tuple(v.real / float(mod_b) for v in radix2_fft(mu_spec))
    delta_b = _delta_from_mu(mu_spec)
    odd_b = tuple(range(1, mod_b, 2))
    n_ik = len(range(1, 1 << k_bits, 2))
    top_cs = math.sqrt(0.5 * float(n_ik) * sum(abs(delta_b[r]) ** 2 for r in odd_b))
    worst_odd_x0 = max(odd_b, key=lambda xv: mu_phys[xv])

    vf_x1 = vaaler_and_fejerq_majorant_scan(b_len, k_bits, mu_spec, mu_phys, 1)
    vf_odd = vaaler_and_fejerq_majorant_scan(b_len, k_bits, mu_spec, mu_phys, worst_odd_x0)
    vaaler_best = min(vf_x1["vaaler_rows"], key=lambda r: float(r["odd_delta_l1_ratio"]))
    fejer_best = min(vf_x1["fejer_rows"], key=lambda r: float(r["odd_delta_l1_ratio"]))

    maj_viols = sum(int(r["maj_viol"]) + int(r["neg_viol"]) for r in vf_x1["vaaler_rows"] + vf_x1["fejer_rows"] + vf_odd["vaaler_rows"] + vf_odd["fejer_rows"])
    spec_id_err = max(float(r["spec_id_err"]) for r in vf_x1["vaaler_rows"] + vf_x1["fejer_rows"] + vf_odd["vaaler_rows"] + vf_odd["fejer_rows"])

    out: Dict[str, object] = {
        "b_len": b_len,
        "k_bits": k_bits,
        "width": width,
        "a_val": a_val,
        "c_val": c_val,
        "worst_odd_x0": worst_odd_x0,
        "top_cs": top_cs,
        "maj_viols": maj_viols,
        "spec_id_err": spec_id_err,
        "vaaler_rows": list(vf_x1["vaaler_rows"]),
        "fejer_rows": list(vf_x1["fejer_rows"]),
        "vaaler_min_odd_delta": float(vaaler_best["odd_delta_l1_ratio"]),
        "vaaler_signed_at_best": float(vaaler_best["signed_ratio"]),
        "vaaler_signed_worst_odd": float(vf_odd["vaaler_rows"][-1]["signed_ratio"]),
        "fejer_min_odd_delta": float(fejer_best["odd_delta_l1_ratio"]),
        "fejer_q_best": int(fejer_best["q"]),
        "fejer_signed_q4": float(vf_x1["fejer_rows"][-1]["signed_ratio"]),
        "fejer_odd_delta_q4": float(vf_x1["fejer_rows"][-1]["odd_delta_l1_ratio"]),
    }

    if include_toeplitz:
        mu_neg = _mu_spec_ac(b_len, p_val, a_val, -c_val)
        r_toep = tuple(sorted({max(1, min(val, 128, (mod_b >> 1) - 1)) for val in (mod_b >> 4, mod_b >> 3, mod_b >> 2, (mod_b >> 1) - 1)}))
        toep_pts = (0, 1, worst_odd_x0)

        def _eval_t(item: Tuple[int, int]) -> Dict[str, object]:
            pt_x, r_deg = item
            res = hermitian_toeplitz_selberg_bound(mu_spec, pt_x, r_deg, ridge=1e-12)
            return {
                "x0": pt_x,
                "deg_r": r_deg,
                "true_scaled": float(mod_b) * float(res["true_mass"]),
                "selberg_scaled": float(mod_b) * float(res["selberg_bound"]),
                "fejer_scaled": float(mod_b) * float(res["fejer_bound"]),
                "szego_e": float(res["szego_e_r"]),
                "solve_err": float(res["solve_err"]),
                "phi_at_x0_err": float(res["phi_at_x0_err"]),
                "expect_err": float(res["exact_expectation_err"]),
                "majorant_viol": int(res["majorant_viol"]),
            }

        t_grid = tuple(product(toep_pts, r_toep))
        t_rows = tuple(map(_eval_t, t_grid))
        max_r = r_toep[-1]
        ref_pos = hermitian_toeplitz_selberg_bound(mu_spec, 1, max_r, ridge=1e-12)
        ref_neg = hermitian_toeplitz_selberg_bound(mu_neg, (-1) & mask_b, max_r, ridge=1e-12)
        refl_toep_err = abs(float(ref_pos["selberg_bound"]) - float(ref_neg["selberg_bound"]))

        best_x1 = next(r for r in t_rows if int(r["x0"]) == 1 and int(r["deg_r"]) == max_r)
        best_odd = next(r for r in t_rows if int(r["x0"]) == worst_odd_x0 and int(r["deg_r"]) == max_r)
        out.update(
            {
                "toeplitz_max_r": max_r,
                "toep_solve_err": max(float(r["solve_err"]) for r in t_rows),
                "toep_expect_err": max(float(r["expect_err"]) for r in t_rows),
                "toep_phi0_err": max(float(r["phi_at_x0_err"]) for r in t_rows),
                "toep_maj_viols": sum(int(r["majorant_viol"]) for r in t_rows),
                "toep_refl_err": refl_toep_err,
                "toep_x1_selberg_scaled": float(best_x1["selberg_scaled"]),
                "toep_x1_fejer_scaled": float(best_x1["fejer_scaled"]),
                "toep_x1_true_scaled": float(best_x1["true_scaled"]),
                "toep_odd_selberg_scaled": float(best_odd["selberg_scaled"]),
                "toep_odd_true_scaled": float(best_odd["true_scaled"]),
            }
        )

    if include_ballot and a_val == 3:
        bal_spec, bal_phys, n_bal = _ballot_mu_spec(b_len, c_val)
        bal_worst_odd = max(odd_b, key=lambda xv: bal_phys[xv])
        vf_bal = vaaler_and_fejerq_majorant_scan(b_len, k_bits, bal_spec, bal_phys, bal_worst_odd)
        bal_v_best = min(vf_bal["vaaler_rows"], key=lambda r: float(r["odd_delta_l1_ratio"]))
        bal_f_best = min(vf_bal["fejer_rows"], key=lambda r: float(r["odd_delta_l1_ratio"]))
        bal_maj_v = sum(int(r["maj_viol"]) + int(r["neg_viol"]) for r in vf_bal["vaaler_rows"] + vf_bal["fejer_rows"])
        bal_id_err = max(float(r["spec_id_err"]) for r in vf_bal["vaaler_rows"] + vf_bal["fejer_rows"])
        out.update(
            {
                "bal_n_words": n_bal,
                "bal_worst_odd_x0": bal_worst_odd,
                "bal_maj_viols": bal_maj_v,
                "bal_spec_id_err": bal_id_err,
                "bal_vaaler_min_odd_delta": float(bal_v_best["odd_delta_l1_ratio"]),
                "bal_vaaler_signed_worst": float(vf_bal["vaaler_rows"][-1]["signed_ratio"]),
                "bal_fejer_min_odd_delta": float(bal_f_best["odd_delta_l1_ratio"]),
            }
        )
        if b_len <= 10:
            r_bal = max(1, min(128, (mod_b >> 1) - 1))
            bal_toep = hermitian_toeplitz_selberg_bound(bal_spec, bal_worst_odd, r_bal, ridge=1e-12)
            out.update(
                {
                    "bal_toep_r": r_bal,
                    "bal_toep_solve_err": float(bal_toep["solve_err"]),
                    "bal_toep_maj_viol": int(bal_toep["majorant_viol"]),
                    "bal_toep_selberg_scaled": float(mod_b) * float(bal_toep["selberg_bound"]),
                    "bal_toep_true_scaled": float(mod_b) * float(bal_toep["true_mass"]),
                }
            )
    return out


def _prime_ls_stats(
    vals: Tuple[int, ...],
    primes: Tuple[int, ...],
    ambient_size: int,
) -> Dict[str, object]:
    """Compute Montgomery Large Sieve energy, hypergeometric chi2/df, & missing residues `omega(p)`."""
    n_a = len(vals)
    if n_a == 0:
        return {
            "n_a": 0,
            "e_ls_total": 0,
            "e_rand_total": 0.0,
            "chi2_df": 0.0,
            "max_p_chi2_df": 0.0,
            "max_p_at": primes[0] if primes else 3,
            "mv_denom": 1.0,
            "omega_sum": sum(primes),
        }

    def _prime_row(p_val: int) -> Tuple[int, int, float, int, float]:
        counts = [0] * p_val

        def _inc(buf: list, xv: int) -> list:
            buf[xv % p_val] += 1
            return buf

        hist = reduce(_inc, vals, counts)
        sum_sq = sum(c * c for c in hist)
        e_p = p_val * sum_sq - (n_a * n_a)
        omega_p = sum(1 for c in hist if c == 0)
        e_rand_p = float(n_a) * float(p_val - 1) * float(max(0, ambient_size - n_a)) / float(max(1, ambient_size - 1))
        chi2_p_df = float(e_p) / (float(n_a) * float(p_val - 1)) if n_a > 0 else 0.0
        return p_val, e_p, e_rand_p, omega_p, chi2_p_df

    p_rows = tuple(map(_prime_row, primes))
    e_ls_total = sum(r[1] for r in p_rows)
    e_rand_total = sum(r[2] for r in p_rows)
    chi2_df = float(e_ls_total) / e_rand_total if e_rand_total > 0.0 else 0.0
    max_row = max(p_rows, key=lambda r: r[4])
    mv_denom = 1.0 + sum(float(r[3]) / float(r[0] - r[3]) for r in p_rows if r[3] < r[0])
    omega_sum = sum(r[3] for r in p_rows)
    return {
        "n_a": n_a,
        "e_ls_total": e_ls_total,
        "e_rand_total": e_rand_total,
        "chi2_df": chi2_df,
        "max_p_chi2_df": float(max_row[4]),
        "max_p_at": int(max_row[0]),
        "mv_denom": mv_denom,
        "omega_sum": omega_sum,
    }


def _gallagher_bound(vals: Tuple[int, ...], primes: Tuple[int, ...], ambient_size: int) -> float:
    """Compute Gallagher's Larger Sieve upper bound `E_G(Q)` (when denominator > 0)."""
    if not vals:
        return 0.0
    log_n = math.log(float(ambient_size))

    def _prime_term(p_val: int) -> Tuple[float, float]:
        occ = len(set(xv % p_val for xv in vals))
        return math.log(float(p_val)), math.log(float(max(1, occ)))

    terms = tuple(map(_prime_term, primes))
    denom = sum(t[0] - t[1] for t in terms) - log_n
    if denom <= 1e-12:
        return float("inf")
    numer = sum(t[0] for t in terms) - log_n
    return max(1.0, numer / denom)


def large_sieve_prime_survivor_profile(
    b_len: int,
    horizons: Sequence[int],
    max_prime: int = 53,
    a_val: int = 3,
    c_val: int = 1,
) -> Dict[str, object]:
    """Audit Montgomery Large Sieve, prime chi2/df, Gallagher, & mod-3 polarity on W_B(L)."""
    if b_len < 4 or not horizons:
        raise ValueError("large_sieve_prime_survivor_profile requires b_len>=4 and non-empty horizons")
    h_tuple = tuple(sorted(set(int(h) for h in horizons)))
    max_h = max(h_tuple)
    h_set = set(h_tuple)
    primes = tuple(p for p in range(3, max_prime + 1, 2) if is_odd_prime(p))
    ambient = 1 << b_len
    pow_a = tuple(a_val ** m for m in range(max_h + 1))

    # Active strict-ballot frontier evolution across t = 1..max_h: tuple `(x0, x_cur, m_cur, cw_cur, last_bit)`.
    init_active = tuple((x0, x0, 0, 0, 0) for x0 in range(ambient + 1, 1 << (b_len + 1), 2))

    def _step_frontier(
        acc: Tuple[Tuple[Tuple[int, int, int, int, int], ...], int, Dict[int, Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]]],
        t_idx: int,
    ) -> Tuple[Tuple[Tuple[int, int, int, int, int], ...], int, Dict[int, Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]]]:
        active, alg_v, rec = acc
        t1 = t_idx + 1
        pow2_t1 = 1 << t1
        pow2_t = 1 << t_idx

        def _adv(st: Tuple[int, int, int, int, int]) -> Tuple[Tuple[int, int, int, int, int], int]:
            x0, x_cur, m_cur, cw_cur, _lb = st
            bit = x_cur & 1
            x_nxt = (a_val * x_cur + c_val) >> 1 if bit == 1 else (x_cur >> 1)
            m_nxt = m_cur + bit
            cw_nxt = (a_val * cw_cur + pow2_t) if bit == 1 else cw_cur
            bad_alg = 0 if (x_nxt << t1) == (pow_a[m_nxt] * x0 + c_val * cw_nxt) else 1
            return (x0, x_nxt, m_nxt, cw_nxt, bit), bad_alg

        stepped = tuple(map(_adv, active))
        step_alg_v = sum(row[1] for row in stepped)
        surv_next = tuple(row[0] for row in stepped if pow_a[row[0][2]] > pow2_t1)
        if t1 in h_set:
            seeds = tuple(row[0] for row in surv_next)
            y_all = tuple(row[1] for row in surv_next)
            y_odd = tuple(row[1] for row in surv_next if row[4] == 1)
            rec[t1] = (seeds, y_all, y_odd)
        return surv_next, alg_v + step_alg_v, rec

    _, alg_viols, recorded = reduce(_step_frontier, range(max_h), (init_active, 0, {}))
    expected_mod3_odd = (2 * c_val) % 3

    def _eval_h(l_tot: int) -> Dict[str, object]:
        seeds, y_all, y_odd = recorded.get(l_tot, ((), (), ()))
        n_surv = len(seeds)
        ls_seed = _prime_ls_stats(seeds, primes, ambient)
        ls_bound = (ambient - 1 + max_prime * max_prime) * n_surv
        ls_viol = 1 if int(ls_seed["e_ls_total"]) > ls_bound else 0

        ls_end = _prime_ls_stats(y_all, primes, ambient)
        mod3_odd_viol = (
            1
            if (a_val == 3 and any((yv % 3) != expected_mod3_odd for yv in y_odd))
            else 0
        )
        occ_3 = len(set(yv % 3 for yv in y_all))
        occ_9 = len(set(yv % 9 for yv in y_all))
        occ_27 = len(set(yv % 27 for yv in y_all))
        mv_bound = float(ambient + max_prime * max_prime) / float(ls_seed["mv_denom"])
        gal_bound = _gallagher_bound(seeds, primes, ambient)
        return {
            "horizon": l_tot,
            "n_surv": n_surv,
            "ls_viol": ls_viol,
            "mod3_odd_viol": mod3_odd_viol,
            "seed_chi2_df": float(ls_seed["chi2_df"]),
            "seed_max_p_chi2": float(ls_seed["max_p_chi2_df"]),
            "seed_max_p": int(ls_seed["max_p_at"]),
            "seed_ls_ratio_mont": float(ls_seed["e_ls_total"]) / float(ls_bound) if ls_bound > 0 else 0.0,
            "seed_mv_ratio_ambient": mv_bound / float(ambient),
            "seed_gal_ratio_ambient": (gal_bound / float(ambient)) if math.isfinite(gal_bound) else 1.0,
            "end_chi2_df": float(ls_end["chi2_df"]),
            "end_max_p_chi2": float(ls_end["max_p_chi2_df"]),
            "n_y_odd": len(y_odd),
            "occ_3": occ_3,
            "occ_9": occ_9,
            "occ_27": occ_27,
        }

    h_rows = tuple(map(_eval_h, h_tuple))
    return {
        "b_len": b_len,
        "a_val": a_val,
        "c_val": c_val,
        "max_prime": max_prime,
        "expected_mod3_odd": expected_mod3_odd,
        "alg_viols": alg_viols,
        "ls_viols": sum(int(r["ls_viol"]) for r in h_rows),
        "mod3_odd_viols": sum(int(r["mod3_odd_viol"]) for r in h_rows),
        "horizon_rows": list(h_rows),
        "l2b_row": h_rows[1] if len(h_rows) > 1 else h_rows[0],
        "last_row": h_rows[-1],
    }


def _slice_counts_for_c(
    b_len: int,
    k_len: int,
    a_val: int,
    c_val: int,
    min_m_needed: Tuple[int, ...],
) -> Dict[str, object]:
    """Compute exact prefixes `U_B^{(c)}` and slice counts `N_{B, K}^{(c)}(v)` across `v in [0, 2^K)`."""
    mod_b = 1 << b_len
    mod_k = 1 << k_len
    mask_k = mod_k - 1
    pow_a = tuple(a_val ** m for m in range(b_len + k_len + 2))

    # Active strict-ballot B-step prefixes `(u, x_cur, m_cur, cw_cur)`.
    init_u = tuple((u, u, 0, 0) for u in range(mod_b))

    def _step_u(acc: Tuple[Tuple[Tuple[int, int, int, int], ...], int], t_idx: int) -> Tuple[Tuple[Tuple[int, int, int, int], ...], int]:
        cur, dv_v = acc
        t1 = t_idx + 1
        pow2_t = 1 << t_idx
        pow2_t1 = 1 << t1

        def _adv(st: Tuple[int, int, int, int]) -> Tuple[Tuple[int, int, int, int], int]:
            u0, x_cur, m_cur, cw_cur = st
            bit = x_cur & 1
            x_nxt = (a_val * x_cur + c_val) >> 1 if bit == 1 else (x_cur >> 1)
            m_nxt = m_cur + bit
            cw_nxt = (a_val * cw_cur + pow2_t) if bit == 1 else cw_cur
            bad = 0 if (x_nxt << t1) == (pow_a[m_nxt] * u0 + c_val * cw_nxt) else 1
            return (u0, x_nxt, m_nxt, cw_nxt), bad

        stepped = tuple(map(_adv, cur))
        bad_sum = sum(r[1] for r in stepped)
        surv = tuple(r[0] for r in stepped if pow_a[r[0][2]] > pow2_t1)
        return surv, dv_v + bad_sum

    u_prefixes, prefix_div_viols = reduce(_step_u, range(b_len), (init_u, 0))
    u_even_viols = sum(1 for row in u_prefixes if (row[0] & 1) == 0)

    # Group by m_B and count `N_{B,K}(v)` over `v in [0, 2^K)`.
    m_groups: Dict[int, Tuple[int, ...]] = {}

    def _reg_u(d: Dict[int, list], row: Tuple[int, int, int, int]) -> Dict[int, list]:
        d.setdefault(row[2], []).append(row[1])
        return d

    raw_groups = reduce(_reg_u, u_prefixes, {})
    m_keys = tuple(sorted(raw_groups.keys()))
    m_y0_tuples = {m: tuple(raw_groups[m]) for m in m_keys}

    y0_all = tuple(row[1] for row in u_prefixes)
    y0_modk = tuple(y & mask_k for y in y0_all)
    y0_collisions = len(y0_modk) - len(set(y0_modk))

    flat_uy = tuple((row[2], row[1]) for row in u_prefixes)

    def _count_v(v_val: int) -> int:
        return sum(1 for m_u, y0 in flat_uy if m_u >= min_m_needed[(y0 + pow_a[m_u] * v_val) & mask_k])

    slice_counts = tuple(map(_count_v, range(mod_k)))
    return {
        "u_prefixes": u_prefixes,
        "prefix_div_viols": prefix_div_viols,
        "u_even_viols": u_even_viols,
        "m_keys": m_keys,
        "m_y0_tuples": m_y0_tuples,
        "y0_collisions": y0_collisions,
        "slice_counts": slice_counts,
    }


def _min_m_needed_table(b_len: int, k_len: int, a_val: int, c_val: int) -> Tuple[int, ...]:
    """Compute exact `min_m_needed[z]` over all `z in [0, 2^K)` in one pass."""
    mod_k = 1 << k_len
    total_h = b_len + k_len
    max_m = total_h + 2
    pow_a = tuple(a_val ** m for m in range(max_m + 1))

    # req_m[T] = smallest m >= 0 with a^m > 2^T.
    def _req_for_t(t_val: int) -> int:
        pow2_t = 1 << t_val
        return next(m for m in range(max_m + 1) if pow_a[m] > pow2_t)

    req_m = tuple(map(_req_for_t, range(total_h + 1)))

    def _for_z(z0: int) -> int:
        def _step_s(acc: Tuple[int, int, int], s_idx: int) -> Tuple[int, int, int]:
            z_cur, m_s, req = acc
            bit = z_cur & 1
            z_nxt = (a_val * z_cur + c_val) >> 1 if bit == 1 else (z_cur >> 1)
            m_nxt = m_s + bit
            need = req_m[b_len + s_idx + 1] - m_nxt
            return z_nxt, m_nxt, (need if need > req else req)

        _, _, max_req = reduce(_step_s, range(k_len), (z0, 0, 0))
        return max_req

    return tuple(map(_for_z, range(mod_k)))


def two_horizon_vslice_bilinear_profile(
    b_len: int,
    k_len: int,
    a_val: int = 3,
    c_val: int = 1,
    check_reflection: bool = True,
) -> Dict[str, object]:
    """Certify exact two-horizon `v`-slice affine law, reflection symmetry, & bilinear FFT factorisation."""
    if b_len < 1 or k_len < 2:
        raise ValueError("two_horizon_vslice_bilinear_profile requires b_len>=1 and k_len>=2")
    mod_b = 1 << b_len
    mod_k = 1 << k_len
    mask_k = mod_k - 1
    pow_a = tuple(a_val ** m for m in range(b_len + k_len + 2))

    min_m_pos = _min_m_needed_table(b_len, k_len, a_val, c_val)
    pos_res = _slice_counts_for_c(b_len, k_len, a_val, c_val, min_m_pos)
    slice_counts = pos_res["slice_counts"]
    u_prefixes = pos_res["u_prefixes"]
    m_keys = pos_res["m_keys"]
    m_y0_tuples = pos_res["m_y0_tuples"]

    # Spot-check exact affine law x_B(u + 2^B v) = y0(u) + a^{m_B(u)} v + direct (B+K)-step ballot parity.
    pow2_bk = tuple(1 << t for t in range(b_len + k_len + 1))

    def _spot_affine(v_chk: int) -> int:
        def _chk_u(row: Tuple[int, int, int, int]) -> int:
            u0, y0_u, m_u, _cwu = row
            x0 = u0 + mod_b * v_chk
            def _run(acc: Tuple[int, int, int], t_idx: int) -> Tuple[int, int, int]:
                x_c, m_c, ok = acc
                bit = x_c & 1
                x_n = (a_val * x_c + c_val) >> 1 if bit == 1 else (x_c >> 1)
                m_n = m_c + bit
                still_ok = ok & (1 if pow_a[m_n] > pow2_bk[t_idx + 1] else 0)
                return x_n, m_n, still_ok
            x_b, _mb, ok_b = reduce(_run, range(b_len), (x0, 0, 1))
            if ok_b != 1 or x_b != (y0_u + pow_a[m_u] * v_chk):
                return 1
            return 0

        return sum(map(_chk_u, islice(u_prefixes, 16)))

    v_checks = (0, 1, max(0, mod_k - 2), mod_k - 1)
    affine_viols = sum(map(_spot_affine, v_checks))

    total_surv = sum(slice_counts)
    expected_ck = strict_ballot_word_counts(b_len + k_len, a_val)[-1]
    cons_viols = 0 if total_surv == expected_ck else 1

    if check_reflection:
        min_m_neg = _min_m_needed_table(b_len, k_len, a_val, -c_val)
        neg_res = _slice_counts_for_c(b_len, k_len, a_val, -c_val, min_m_neg)
        neg_slices = neg_res["slice_counts"]
        refl_viols = sum(
            1 for v_idx in range(mod_k) if neg_slices[v_idx] != slice_counts[mod_k - 1 - v_idx]
        )
    else:
        refl_viols = 0

    # Bilinear Fourier identity: N_hat(xi) = sum_m Psi_B(xi; m) * 1_{C_{B,K}(m)}_hat(a^{-m} xi).
    fft_n = radix2_fft(tuple(complex(float(n_v), 0.0) for n_v in slice_counts))
    n_hat_direct = tuple(v.conjugate() for v in fft_n)

    def _m_channel(m_val: int) -> Tuple[Tuple[complex, ...], Tuple[complex, ...], Tuple[int, ...]]:
        p_vec = [0.0] * mod_k

        def _add_p(buf: list, y0_val: int) -> list:
            buf[y0_val & mask_k] += 1.0
            return buf

        p_hist = reduce(_add_p, m_y0_tuples[m_val], p_vec)
        psi_raw = radix2_fft(tuple(complex(v, 0.0) for v in p_hist))

        c_ind = tuple(complex(1.0 if m_val >= min_m_needed_z else 0.0, 0.0) for min_m_needed_z in min_m_pos)
        c_fft = radix2_fft(c_ind)
        c_hat = tuple(v.conjugate() for v in c_fft)

        inv_am = pow(a_val, -m_val, mod_k)
        # Re-index by xi: term_m[xi] = psi_raw[a^{-m}*xi mod 2^K] * c_hat[a^{-m}*xi mod 2^K].
        etas = tuple((inv_am * xi) & mask_k for xi in range(mod_k))
        terms = tuple(psi_raw[etas[xi]] * c_hat[etas[xi]] for xi in range(mod_k))
        return terms, psi_raw, etas

    m_terms = tuple(map(_m_channel, m_keys))

    def _bilin_at_xi(xi: int) -> complex:
        return sum(ch[0][xi] for ch in m_terms)

    def _msq_at_xi(xi: int) -> float:
        return sum(abs(ch[0][xi]) ** 2 for ch in m_terms)

    n_hat_bilin = tuple(map(_bilin_at_xi, range(mod_k)))
    bilin_fft_err = max(abs(n_hat_direct[xi] - n_hat_bilin[xi]) for xi in range(mod_k))

    mean_s = float(total_surv) / float(mod_k)
    var_n = sum((float(n_v) - mean_s) ** 2 for n_v in slice_counts) / float(mod_k)
    parseval_var = sum(abs(n_hat_direct[xi]) ** 2 for xi in range(1, mod_k)) / float(mod_k * mod_k)
    parseval_err = abs(var_n - parseval_var)

    fano_var_over_mean = var_n / mean_s if mean_s > 0.0 else 0.0
    l1_over_mean = sum(abs(n_hat_direct[xi]) for xi in range(1, mod_k)) / (float(mod_k) * mean_s) if mean_s > 0.0 else 0.0
    sum_m_abs_sq = sum(map(_msq_at_xi, range(1, mod_k)))
    actual_non0_sq = sum(abs(n_hat_direct[xi]) ** 2 for xi in range(1, mod_k))
    cross_m_cancel_ratio = actual_non0_sq / sum_m_abs_sq if sum_m_abs_sq > 0.0 else 0.0
    odd_xi_sq = sum(abs(n_hat_direct[xi]) ** 2 for xi in range(1, mod_k, 2))
    top_v2_0_energy_share = odd_xi_sq / actual_non0_sq if actual_non0_sq > 0.0 else 0.0

    max_n = max(slice_counts)
    argmax_v = slice_counts.index(max_n)
    empty_frac = float(sum(1 for n_v in slice_counts if n_v == 0)) / float(mod_k)

    return {
        "b_len": b_len,
        "k_len": k_len,
        "a_val": a_val,
        "c_val": c_val,
        "n_u_prefixes": len(u_prefixes),
        "total_surv": total_surv,
        "expected_ck": expected_ck,
        "mean_s": mean_s,
        "sub_unit_mean": mean_s < 1.0,
        "prefix_div_viols": int(pos_res["prefix_div_viols"]),
        "u_even_viols": int(pos_res["u_even_viols"]),
        "affine_viols": affine_viols,
        "cons_viols": cons_viols,
        "refl_viols": refl_viols,
        "bilin_fft_err": bilin_fft_err,
        "parseval_err": parseval_err,
        "empty_frac": empty_frac,
        "max_n": max_n,
        "argmax_v": argmax_v,
        "n_v0": int(slice_counts[0]),
        "n_v1": int(slice_counts[1]),
        "n_v_neg1_mirror": int(slice_counts[mod_k - 2]),
        "fano_var_over_mean": fano_var_over_mean,
        "y0_collisions": int(pos_res["y0_collisions"]),
        "l1_over_mean": l1_over_mean,
        "cross_m_cancel_ratio": cross_m_cancel_ratio,
        "top_v2_0_energy_share": top_v2_0_energy_share,
    }


@dataclass(frozen=True)
class ToeplitzSieveSliceAnalyzer:
    """Immutable OOP facade over Selberg-Toeplitz, Fejer-q, prime Large Sieve, & v-slice profiles."""

    hermitian_toeplitz_selberg_bound = staticmethod(hermitian_toeplitz_selberg_bound)
    vaaler_and_fejerq_majorant_scan = staticmethod(vaaler_and_fejerq_majorant_scan)
    selberg_toeplitz_and_fejerq_profile = staticmethod(selberg_toeplitz_and_fejerq_profile)
    large_sieve_prime_survivor_profile = staticmethod(large_sieve_prime_survivor_profile)
    two_horizon_vslice_bilinear_profile = staticmethod(two_horizon_vslice_bilinear_profile)

__all__ = [
    "ToeplitzSieveSliceAnalyzer",
    "hermitian_toeplitz_selberg_bound",
    "large_sieve_prime_survivor_profile",
    "selberg_toeplitz_and_fejerq_profile",
    "two_horizon_vslice_bilinear_profile",
    "vaaler_and_fejerq_majorant_scan",
]

# APAF Bioinformatics | toeplitz_sieve_slice_ops.py | Approved | 2026-12-19
