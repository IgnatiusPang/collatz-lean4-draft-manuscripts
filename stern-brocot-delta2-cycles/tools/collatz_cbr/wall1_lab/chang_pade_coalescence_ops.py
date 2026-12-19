"""Chang-Riesz large-spectrum/Croot-Sisask, 2-adic Pade lattice/CF, & coalescence-forest ops."""

from __future__ import annotations

from dataclasses import dataclass

from functools import reduce
from itertools import accumulate, chain
import math
from typing import Dict, Sequence, Tuple

from .fourier_2adic import dlog_g5_shell, exact_mu_table_ac, radix2_fft
from .grid2d import (
    LOG2_DIV_LOG3,
    LOG2_DIV_LOG5,
    foil2_continuation_separation,
    strict_ballot_words_exact,
)

from .math_primitives import (
    Lattice2DReducer,
    corr_fft as _corr_fft,
    default_foil_map_specs as _foil_map_specs,
    ifft_real_from_fft as _ifft_real_from_fft,
)

def gauss_lagrange_reduce_2d(v1, v2):
    """Exact integer Gauss-Lagrange reduction on a 2D lattice basis."""
    return Lattice2DReducer(weight_sq=1).reduce(v1, v2)


_FOIL3_GHOST_CASES_B12: Tuple[Tuple[str, int, int, int], ...] = (
    ("foil3_p5_49", 49, 65, 12),
    ("foil3_p8_29", 29, 35, 12),
    ("foil3_ktop_m5", 1, 5, 12),
)




def _direct_pair_energy(items: Tuple[int, ...], mask_n: int, multiplicative: bool) -> int:
    """Compute exact additive or multiplicative 4-tuple energy by direct pair histogram."""
    def _add_r1(acc: Dict[int, int], r1: int) -> Dict[int, int]:
        def _add_r2(d_cur: Dict[int, int], r2: int) -> Dict[int, int]:
            key = ((r1 * r2) & mask_n) if multiplicative else ((r1 + r2) & mask_n)
            d_cur[key] = d_cur.get(key, 0) + 1
            return d_cur

        return reduce(_add_r2, items, acc)

    counts = reduce(_add_r1, items, {})
    return sum(cnt * cnt for cnt in counts.values())








def _shift_l2_l4_errors(
    f_vec: Tuple[float, ...],
    check_direct: bool,
) -> Tuple[Tuple[float, ...], Tuple[float, ...], int]:
    """Compute exact normalised L^2 & L^4 shift profiles `d2(t), d4(t)` via 3 FFTs."""
    mod_n = len(f_vec)
    mask_n = mod_n - 1
    f2 = tuple(v * v for v in f_vec)
    f3 = tuple(v2_val * v for v2_val, v in zip(f2, f_vec))
    f4 = tuple(v2_val * v2_val for v2_val in f2)
    sum_f2 = sum(f2)
    sum_f4 = sum(f4)

    fft_f = radix2_fft(tuple(complex(v, 0.0) for v in f_vec))
    fft_f2 = radix2_fft(tuple(complex(v, 0.0) for v in f2))
    fft_f3 = radix2_fft(tuple(complex(v, 0.0) for v in f3))

    corr_11 = _ifft_real_from_fft(tuple(z * z.conjugate() for z in fft_f))
    corr_31 = _ifft_real_from_fft(tuple(z3 * z1.conjugate() for z3, z1 in zip(fft_f3, fft_f)))
    corr_22 = _ifft_real_from_fft(tuple(z2 * z2.conjugate() for z2 in fft_f2))
    corr_13 = _ifft_real_from_fft(tuple(z1 * z3.conjugate() for z1, z3 in zip(fft_f, fft_f3)))

    norm_2 = math.sqrt(max(1e-30, sum_f2))
    norm_4 = (max(1e-30, sum_f4)) ** 0.25

    def _d2(t_val: int) -> float:
        if t_val == 0:
            return 0.0
        raw2 = 2.0 * sum_f2 - 2.0 * corr_11[t_val]
        return 0.0 if raw2 <= 1e-13 * sum_f2 else math.sqrt(raw2) / norm_2

    def _d4(t_val: int) -> float:
        if t_val == 0:
            return 0.0
        raw4 = 2.0 * sum_f4 - 4.0 * corr_31[t_val] + 6.0 * corr_22[t_val] - 4.0 * corr_13[t_val]
        return 0.0 if raw4 <= 1e-12 * sum_f4 else (raw4 ** 0.25) / norm_4

    d2_vec = tuple(map(_d2, range(mod_n)))
    d4_vec = tuple(map(_d4, range(mod_n)))
    viols = 1 if (abs(d2_vec[0]) > 1e-10 or abs(d4_vec[0]) > 1e-10) else 0
    if check_direct:
        test_ts = tuple(sorted(set((0, 1, 3, mod_n >> 2, (mod_n >> 1) - 1))))

        def _dir_bad(t_val: int) -> int:
            s2_dir = sum((f_vec[(x + t_val) & mask_n] - f_vec[x]) ** 2 for x in range(mod_n))
            s4_dir = sum((f_vec[(x + t_val) & mask_n] - f_vec[x]) ** 4 for x in range(mod_n))
            d2_dir = math.sqrt(s2_dir) / norm_2
            d4_dir = (s4_dir ** 0.25) / norm_4
            l4_pow_err = abs((d4_dir ** 4) - (d4_vec[t_val] ** 4))
            return 1 if (abs(d2_dir - d2_vec[t_val]) > 1e-9 or l4_pow_err > 1e-11) else 0

        viols += sum(map(_dir_bad, test_ts))
    return (d2_vec, d4_vec, viols)


def _eval_chang_croot_measure(
    mu_hat: Tuple[complex, ...],
    nu_pos: Tuple[float, ...],
    b_len: int,
    k_val: int,
    label: str,
    check_direct: bool,
) -> Tuple[Dict[str, object], Dict[str, int]]:
    """Evaluate Chang-Riesz KL, additive/multiplicative energy, & Croot-Sisask L2/L4 AP."""
    mod_n = 1 << b_len
    mask_n = mod_n - 1
    odd_specs = tuple((r_val, abs(mu_hat[r_val])) for r_val in range(1, mod_n, 2))
    rms_odd = math.sqrt(sum(mag * mag for _, mag in odd_specs) / float(len(odd_specs)))
    tau = 2.0 * rms_odd
    hi_pos = tuple(
        sorted(
            (r_val for r_val in range(1, mod_n >> 1, 2) if abs(mu_hat[r_val]) >= tau),
            key=lambda r_val: (-abs(mu_hat[r_val]), r_val),
        )
    )
    if not hi_pos:
        top_pos = tuple(
            sorted(
                range(1, mod_n >> 1, 2),
                key=lambda r_val: (-abs(mu_hat[r_val]), r_val),
            )[: min(16, mod_n >> 2)]
        )
        hi_pos = top_pos
    lambda_set = frozenset(chain.from_iterable((r_v, mod_n - r_v) for r_v in hi_pos))
    lambda_sorted = tuple(sorted(lambda_set))

    # Greedy 3-dissociated subset `D` (|D| <= 8) via exact +/-1 sumset exclusion.
    def _diss_step(
        acc: Tuple[Tuple[int, ...], frozenset],
        r_val: int,
    ) -> Tuple[Tuple[int, ...], frozenset]:
        chosen, sums = acc
        if len(chosen) >= 8 or r_val in sums:
            return acc
        plus = frozenset((s_v + r_val) & mask_n for s_v in sums)
        minus = frozenset((s_v - r_val) & mask_n for s_v in sums)
        return (chosen + (r_val,), sums | plus | minus)

    diss_set, _ = reduce(_diss_step, hi_pos, ((), frozenset((0,))))

    # Riesz product R_lam(x) = prod_{r in D} (1 + 0.5 cos(2 pi r x / N - phi_r)).
    lam = 0.5
    two_pi_n = 2.0 * math.pi / float(mod_n)
    phis = tuple(math.atan2(mu_hat[r_v].imag, mu_hat[r_v].real) for r_v in diss_set)

    def _eval_riesz_x(x_val: int) -> float:
        def _mul(prod: float, item: Tuple[int, float]) -> float:
            r_v, phi_r = item
            return prod * (1.0 + lam * math.cos(two_pi_n * float((r_v * x_val) & mask_n) - phi_r))

        return reduce(_mul, zip(diss_set, phis), 1.0)

    riesz_vals = tuple(map(_eval_riesz_x, range(mod_n)))
    riesz_mean = sum(riesz_vals) / float(mod_n)
    riesz_norm_viol = 1 if abs(riesz_mean - 1.0) > 1e-9 else 0

    d_kl = sum(
        p_v * math.log(float(mod_n) * p_v)
        for p_v in nu_pos
        if p_v > 1e-15
    )
    e_log_riesz = sum(
        p_v * math.log(max(1e-30, r_v))
        for p_v, r_v in zip(nu_pos, riesz_vals)
        if p_v > 1e-15
    )
    chang_kl_viol = 1 if (e_log_riesz > d_kl + 1e-9 or d_kl < -1e-9) else 0
    riesz_kl_ratio = e_log_riesz / max(1e-12, d_kl)

    # Exact additive energy E_+(Lambda) via radix-2 FFT.
    ind_add = tuple((1.0 + 0.0j) if (r_v in lambda_set) else 0.0j for r_v in range(mod_n))
    fft_add = radix2_fft(ind_add)
    e_add = int(round(sum((abs(z) ** 4) for z in fft_add) / float(mod_n)))
    l_card = len(lambda_sorted)
    add_viol = 1 if (e_add < l_card * l_card or e_add > l_card ** 3) else 0

    # Exact multiplicative energy E_x(Lambda) on Z/2Z x Z/2^{B-2}Z via dlog_g5_shell.
    _reps5, dlog_pm = dlog_g5_shell(b_len)
    n_ord = 1 << (b_len - 2)
    buf0 = [0.0j] * n_ord
    buf1 = [0.0j] * n_ord

    def _fill_mult(acc: Tuple[list, list], r_val: int) -> Tuple[list, list]:
        b0, b1 = acc
        idx = dlog_pm[r_val]
        if (r_val & 3) == 1:
            b0[idx] = 1.0 + 0.0j
        else:
            b1[idx] = 1.0 + 0.0j
        return (b0, b1)

    c0_list, c1_list = reduce(_fill_mult, lambda_sorted, (buf0, buf1))
    f0 = radix2_fft(c0_list)
    f1 = radix2_fft(c1_list)
    e_mult_num = sum((abs(z0 + z1) ** 4) + (abs(z0 - z1) ** 4) for z0, z1 in zip(f0, f1))
    e_mult = int(round(e_mult_num / float(2 * n_ord)))
    mult_viol = 1 if (e_mult < l_card * l_card or e_mult > l_card ** 3) else 0

    if check_direct:
        if _direct_pair_energy(lambda_sorted, mask_n, multiplicative=False) != e_add:
            add_viol += 1
        if _direct_pair_energy(lambda_sorted, mask_n, multiplicative=True) != e_mult:
            mult_viol += 1

    # Croot-Sisask L^2 and L^4 almost-periodicity of F_{B, k} = nu_B * 1_{-I_k}.
    box_w = 1 << max(0, b_len - k_val)
    box_lo = box_w
    box_hi = min(mod_n, box_w << 1)
    ind_box = tuple((1.0 + 0.0j) if (box_lo <= x_v < box_hi) else 0.0j for x_v in range(mod_n))
    fft_box_conj = tuple(z.conjugate() for z in radix2_fft(ind_box))
    f_pos = _corr_fft(nu_pos, fft_box_conj)
    nu_neg = tuple(nu_pos[(-x_v) & mask_n] for x_v in range(mod_n))
    f_neg = _corr_fft(nu_neg, fft_box_conj)
    f_sgn = tuple(fp - fn for fp, fn in zip(f_pos, f_neg))

    fft_nu = radix2_fft(tuple(complex(v, 0.0) for v in nu_pos))
    parseval_rhs = sum((abs(za) ** 2) * (abs(zb) ** 2) for za, zb in zip(fft_nu, fft_box_conj)) / float(mod_n)
    conv_parseval_viol = 1 if abs(sum(v * v for v in f_pos) - parseval_rhs) > 1e-9 else 0

    d2_pos, d4_pos, viol_pos = _shift_l2_l4_errors(f_pos, check_direct=check_direct)
    d2_sgn, _d4_sgn, viol_sgn = _shift_l2_l4_errors(f_sgn, check_direct=check_direct)

    t2_shifts_set = frozenset(t_v for t_v in range(mod_n) if d2_pos[t_v] <= 0.5)
    t2_shifts = t2_shifts_set
    ap2_frac = float(len(t2_shifts_set)) / float(mod_n)
    ap4_frac = float(sum(1 for d_v in d4_pos if d_v <= 0.5)) / float(mod_n)
    sgn_ap2_frac = float(sum(1 for d_v in d2_sgn if d_v <= 0.5)) / float(mod_n)

    mean_box = max(1e-15, float(box_hi - box_lo) / float(mod_n))
    raw_box_max = max(abs(v - mean_box) / mean_box for v in f_pos)
    inv_t2 = 1.0 / float(max(1, len(t2_shifts)))

    ind_t2 = tuple((inv_t2 + 0.0j) if (t_v in t2_shifts) else 0.0j for t_v in range(mod_n))
    fft_t2_conj = tuple(z.conjugate() for z in radix2_fft(ind_t2))
    smoothed_f = _corr_fft(f_pos, fft_t2_conj)
    cs_smooth_max = max(abs(sv - mean_box) / mean_box for sv in smoothed_f)

    l_sq = float(max(1, l_card * l_card))
    row: Dict[str, object] = {
        "regime": label, "b": b_len, "k": k_val, "lambda_size": l_card, "diss_dim": len(diss_set),
        "d_kl": round(d_kl, 5), "riesz_kl_ratio": round(riesz_kl_ratio, 5),
        "add_norm": round(float(e_add) / l_sq, 4), "mult_norm": round(float(e_mult) / l_sq, 4),
        "mult_add_ratio": round(float(e_mult) / float(max(1, e_add)), 5),
        "ap2_frac": round(ap2_frac, 6), "ap4_frac": round(ap4_frac, 6), "sgn_ap2_frac": round(sgn_ap2_frac, 6),
        "raw_box_max": round(raw_box_max, 5), "cs_smooth_max": round(cs_smooth_max, 5),
    }
    viols = {
        "riesz_norm_viols": riesz_norm_viol, "chang_kl_viols": chang_kl_viol,
        "add_energy_viols": add_viol, "mult_energy_viols": mult_viol,
        "conv_parseval_viols": conv_parseval_viol, "cs_l4_fft_viols": viol_pos + viol_sgn,
    }
    return (row, viols)


def _eval_cramer_chang_row(b_len: int, k_val: int, p_val: float, a_val: int, label: str, check_direct: bool) -> Tuple[Dict[str, object], Dict[str, int]]:
    """Build exact Cramér measure & evaluate Chang-Riesz / Croot-Sisask metrics."""
    mu_pos = exact_mu_table_ac(b_len, p_val, a_val, 1)
    inv_n = 1.0 / float(1 << b_len)
    nu_pos = tuple(max(0.0, z.real * inv_n) for z in radix2_fft(mu_pos))
    return _eval_chang_croot_measure(mu_pos, nu_pos, b_len, k_val, label, check_direct)


def _eval_ballot_chang_row(b_len: int, k_val: int, check_direct: bool) -> Tuple[Dict[str, object], Dict[str, int]]:
    """Build exact strict-ballot measure & evaluate Chang-Riesz / Croot-Sisask metrics."""
    words = strict_ballot_words_exact(b_len)
    mod_n = 1 << b_len
    inv_n = 1.0 / float(max(1, len(words)))

    def _accum(buf: list, item: Tuple[int, int, int]) -> list:
        buf[item[2]] += inv_n
        return buf

    nu_pos = tuple(reduce(_accum, words, [0.0] * mod_n))
    nu_cx = tuple(complex(v, 0.0) for v in nu_pos)
    mu_bal = tuple(z.conjugate() for z in radix2_fft(nu_cx))
    return _eval_chang_croot_measure(mu_bal, nu_pos, b_len, k_val, "ballot_3x+1", check_direct)


def large_spectrum_chang_croot_profile(
    max_bits: int = 14,
    max_ballot_bits: int = 12,
    foil_bit: int = 12,
) -> Dict[str, object]:
    """Audit Chang-Riesz dissociated rank, add/mult energies, & Croot-Sisask L2/L4 AP."""
    b_vals = tuple(range(6, max(6, max_bits) + 1, 2))
    bal_vals = tuple(range(6, max(6, max_ballot_bits) + 1, 2))
    f5_bits = tuple(sorted(set((min(10, foil_bit), foil_bit))))

    cram_b2 = tuple(_eval_cramer_chang_row(b_v, b_v - 2, LOG2_DIV_LOG3, 3, "cramer_b2", b_v <= 8) for b_v in b_vals)
    cram_half = tuple(_eval_cramer_chang_row(b_v, max(1, b_v // 2), LOG2_DIV_LOG3, 3, "cramer_half", False) for b_v in b_vals)
    bal_b2 = tuple(_eval_ballot_chang_row(b_v, b_v - 2, b_v <= 8) for b_v in bal_vals)
    f5_pairs = tuple(_eval_cramer_chang_row(b_v, b_v - 2, LOG2_DIV_LOG5, 5, "cramer_5x+1", b_v <= 8) for b_v in f5_bits)

    all_viols = (
        tuple(p[1] for p in cram_b2)
        + tuple(p[1] for p in cram_half)
        + tuple(p[1] for p in bal_b2)
        + tuple(p[1] for p in f5_pairs)
    )
    _sep_rows, foil2_sep = foil2_continuation_separation()

    cram_b2_rows = tuple(p[0] for p in cram_b2)
    cram_half_rows = tuple(p[0] for p in cram_half)
    bal_b2_rows = tuple(p[0] for p in bal_b2)
    f5_rows = tuple(p[0] for p in f5_pairs)
    last_cram = cram_b2_rows[-1]
    last_half = cram_half_rows[-1]
    last_bal = bal_b2_rows[-1]
    return {
        "riesz_norm_viols": sum(v["riesz_norm_viols"] for v in all_viols),
        "chang_kl_viols": sum(v["chang_kl_viols"] for v in all_viols),
        "add_energy_viols": sum(v["add_energy_viols"] for v in all_viols),
        "mult_energy_viols": sum(v["mult_energy_viols"] for v in all_viols),
        "conv_parseval_viols": sum(v["conv_parseval_viols"] for v in all_viols),
        "cs_l4_fft_viols": sum(v["cs_l4_fft_viols"] for v in all_viols),
        "foil2_separated": foil2_sep, "foil2_rows": _sep_rows,
        "last_b": last_cram["b"], "last_cram_diss_dim": last_cram["diss_dim"],
        "last_cram_riesz_kl_ratio": last_cram["riesz_kl_ratio"],
        "last_cram_mult_add": last_cram["mult_add_ratio"],
        "last_cram_ap2": last_cram["ap2_frac"], "last_cram_ap4": last_cram["ap4_frac"],
        "last_cram_raw_max": last_cram["raw_box_max"], "last_cram_cs_max": last_cram["cs_smooth_max"],
        "last_half_cs_max": last_half["cs_smooth_max"], "last_bal_b": last_bal["b"],
        "last_bal_raw_max": last_bal["raw_box_max"], "last_bal_cs_max": last_bal["cs_smooth_max"],
        "last_bal_ap2": last_bal["ap2_frac"],
        "cramer_b2_rows": cram_b2_rows, "cramer_half_rows": cram_half_rows,
        "ballot_b2_rows": bal_b2_rows, "f5_rows": f5_rows,
    }


def _continued_fraction_exact(num: int, den: int) -> Tuple[int, ...]:
    """Return exact Euclidean continued fraction `[a0; a1, ..., ak]` of `num / den` loop-free."""
    if den <= 0:
        raise ValueError(f"Denominator must be positive, got {den}")
    max_steps = max(8, 2 * max(num.bit_length(), den.bit_length()) + 8)

    def _step(acc: Tuple[int, int, Tuple[int, ...]], _idx: int) -> Tuple[int, int, Tuple[int, ...]]:
        a_cur, b_cur, cf = acc
        if b_cur == 0:
            return acc
        q_val, r_val = divmod(a_cur, b_cur)
        return (b_cur, r_val, cf + (q_val,))

    _, _, cf_out = next(
        filter(
            lambda s: s[1] == 0,
            accumulate(range(max_steps), _step, initial=(num, den, ())),
        ),
        (0, 0, ()),
    )
    return cf_out


def _cf_convergent_fraction(cf_terms: Sequence[int]) -> Tuple[int, int]:
    """Reconstruct exact `(p, q)` rational from continued fraction terms loop-free."""
    def _step(acc: Tuple[int, int, int, int], a_i: int) -> Tuple[int, int, int, int]:
        p_prev, p_cur, q_prev, q_cur = acc
        return (p_cur, a_i * p_cur + p_prev, q_cur, a_i * q_cur + q_prev)

    _, p_out, _, q_out = reduce(_step, cf_terms, (0, 1, 1, 0))
    return (p_out, q_out)


def _trace_pade_rt_sequence(
    x0: int,
    a_val: int,
    c_val: int,
    horizon_l: int,
    t_max: int,
) -> Optional[Tuple[Tuple[int, ...], Tuple[int, ...]]]:
    """Trace strict-ballot survival through `horizon_l` & return `(r_0..r_{t_max}, xs)` if survivor."""
    def _step(
        acc: Tuple[bool, Tuple[int, ...], Tuple[int, ...], int, int],
        t_idx: int,
    ) -> Tuple[bool, Tuple[int, ...], Tuple[int, ...], int, int]:
        ok, xs, rs, m_cur, c_cur = acc
        if not ok:
            return acc
        x_cur = xs[-1]
        if (x_cur & 1) == 1:
            m_nxt = m_cur + 1
            c_nxt = a_val * c_cur + (1 << t_idx)
            x_nxt = (a_val * x_cur + c_val) >> 1
        else:
            m_nxt = m_cur
            c_nxt = c_cur
            x_nxt = x_cur >> 1
        t_nxt = t_idx + 1
        pow2_nxt = 1 << t_nxt
        if t_nxt <= horizon_l and ((a_val ** m_nxt) <= pow2_nxt or x_nxt <= 0):
            return (False, xs, rs, m_nxt, c_nxt)
        inv_am = pow(pow(a_val, m_nxt, pow2_nxt), -1, pow2_nxt)
        r_nxt = (-c_val * c_nxt * inv_am) & (pow2_nxt - 1)
        return (True, xs + (x_nxt,), rs + (r_nxt,), m_nxt, c_nxt)

    ok_out, xs_out, rs_out, _, _ = reduce(_step, range(t_max), (True, (x0,), (0,), 0, 0))
    if not ok_out:
        return None
    return (rs_out, xs_out)


def _eval_pade_lattice_system(
    b_len: int,
    a_val: int,
    c_val: int,
    label: str,
    lo_seed: int,
    hi_seed: int,
    shell_threshold: int,
) -> Tuple[Dict[str, object], Dict[str, int]]:
    """Audit 2-adic Pade Gauss-Lagrange lattice reduction & CF on strict-ballot survivors."""
    horizon_l = 2 * b_len
    t_max = 2 * b_len + 4
    t_grid = tuple(range(2, t_max + 1, 2))
    t_lock_check = 2 * b_len + 3
    first_odd = lo_seed if (lo_seed & 1) == 1 else (lo_seed + 1)

    det_viols = 0
    cong_viols = 0
    mink_viols = 0
    lock_in_viols = 0
    cf_recon_viols = 0

    def _inspect_seed(
        acc: Tuple[int, int, int, int, int, int, int, float, float, float, float, int, int, int, int],
        x0: int,
    ) -> Tuple[int, int, int, int, int, int, int, float, float, float, float, int, int, int, int]:
        (
            d_v, c_v, m_v, lk_v, cf_v, surv_cnt, lock2b_cnt,
            sum_tlock, sum_gap2b, sum_gap2b4, sum_log_cf, cf_terms_cnt, a1_cnt, max_a, ext_cnt,
        ) = acc
        traced = _trace_pade_rt_sequence(x0, a_val, c_val, horizon_l, t_max)
        if traced is None:
            return acc
        rs, _xs = traced

        def _eval_t(
            t_acc: Tuple[int, int, int, int, float, float],
            t_val: int,
        ) -> Tuple[int, int, int, int, float, float]:
            dv, cv, mv, t_lk, g2b, g2b4 = t_acc
            mod_t = 1 << t_val
            mask_t = mod_t - 1
            r_t = rs[t_val]
            u1, u2 = gauss_lagrange_reduce_2d((mod_t, 0), (r_t, 1))
            det_u = abs(u1[0] * u2[1] - u1[1] * u2[0])
            n1 = u1[0] * u1[0] + u1[1] * u1[1]
            n2 = u2[0] * u2[0] + u2[1] * u2[1]
            dv_nxt = dv + (0 if det_u == mod_t else 1)
            cv_nxt = cv + (0 if (
                (r_t == (x0 & mask_t))
                and ((u1[0] - u1[1] * r_t) & mask_t) == 0
                and ((u2[0] - u2[1] * r_t) & mask_t) == 0
            ) else 1)
            mink_rhs = (2.0 / math.sqrt(3.0)) * float(mod_t) + 1e-6
            mv_nxt = mv + (0 if (n1 <= n2 and float(n1) <= mink_rhs) else 1)
            is_locked = (abs(u1[1]) == 1) and ((u1[0] * u1[1]) == x0)
            t_lk_nxt = t_val if (t_lk == 0 and is_locked) else t_lk
            gap_bits = 0.5 * math.log2(float(max(1, n2)) / float(max(1, n1)))
            g2b_nxt = gap_bits if t_val == horizon_l else g2b
            g2b4_nxt = gap_bits if t_val == t_max else g2b4
            return (dv_nxt, cv_nxt, mv_nxt, t_lk_nxt, g2b_nxt, g2b4_nxt)

        d_add, c_add, m_add, t_lk_out, gap_2b, gap_2b4 = reduce(
            _eval_t, t_grid, (0, 0, 0, 0, 0.0, 0.0)
        )
        # Certify unconditional integer-pole lock at t_check = 2*B + 3 when x0 < 2^{B+1}.
        mod_lk = 1 << t_lock_check
        v1_lk, v2_lk = gauss_lagrange_reduce_2d((mod_lk, 0), (rs[t_lock_check], 1))
        det_lk = abs(v1_lk[0] * v2_lk[1] - v1_lk[1] * v2_lk[0])
        lk_bad = 0 if (
            det_lk == mod_lk
            and (
                (x0 >= (1 << (b_len + 1)))
                or (abs(v1_lk[1]) == 1 and (v1_lk[0] * v1_lk[1]) == x0)
            )
        ) else 1

        # Continued fraction of r_{2B} / 2^{2B}.
        r_2b = rs[horizon_l]
        mod_2b = 1 << horizon_l
        g_2b = math.gcd(r_2b, mod_2b)
        cf_terms = _continued_fraction_exact(r_2b, mod_2b)
        p_cf, q_cf = _cf_convergent_fraction(cf_terms)
        cf_bad = 0 if (p_cf == (r_2b // g_2b) and q_cf == (mod_2b // g_2b)) else 1
        pq_terms = cf_terms[1:]
        s_log = sum(math.log(float(a_i)) for a_i in pq_terms if a_i > 0)
        cnt_a1 = sum(1 for a_i in pq_terms if a_i == 1)
        m_a = max(pq_terms) if pq_terms else 0

        is_in_ext = 1 if (abs(v1_lk[1]) == 1 and (v1_lk[0] * v1_lk[1]) >= shell_threshold) else 0
        return (
            d_v + d_add, c_v + c_add, m_v + m_add, lk_v + lk_bad, cf_v + cf_bad,
            surv_cnt + 1, lock2b_cnt + (1 if (t_lk_out > 0 and t_lk_out <= horizon_l) else 0),
            sum_tlock + (float(t_lk_out) if t_lk_out > 0 else float(t_max + 2)),
            sum_gap2b + gap_2b, sum_gap2b4 + gap_2b4, sum_log_cf + s_log,
            cf_terms_cnt + len(pq_terms), a1_cnt + cnt_a1, max(max_a, m_a), ext_cnt + is_in_ext,
        )

    (
        det_viols, cong_viols, mink_viols, lock_in_viols, cf_recon_viols,
        surv_cnt, lock2b_cnt, sum_tlock, sum_gap2b, sum_gap2b4,
        sum_log_cf, cf_terms_cnt, a1_cnt, max_a, ext_cnt,
    ) = reduce(_inspect_seed, range(first_odd, hi_seed, 2), (0, 0, 0, 0, 0, 0, 0, 0.0, 0.0, 0.0, 0.0, 0, 0, 0, 0))

    denom_surv = float(max(1, surv_cnt))
    denom_cf = float(max(1, cf_terms_cnt))
    row: Dict[str, object] = {
        "system": label, "b": b_len, "surv": surv_cnt,
        "t_lock_over_2b": round((sum_tlock / denom_surv) / float(horizon_l), 5),
        "lock_at_2b_frac": round(float(lock2b_cnt) / denom_surv, 5),
        "mean_gap_2b": round(sum_gap2b / denom_surv, 5),
        "mean_gap_2b4": round(sum_gap2b4 / denom_surv, 5),
        "khinchin_gm": round(math.exp(sum_log_cf / denom_cf), 5) if cf_terms_cnt > 0 else 0.0,
        "gk_a1_frac": round(float(a1_cnt) / denom_cf, 5),
        "max_cf_a": max_a, "in_shell_pole_frac": round(float(ext_cnt) / denom_surv, 5),
    }
    viols = {
        "det_viols": det_viols, "cong_viols": cong_viols, "mink_viols": mink_viols,
        "lock_in_viols": lock_in_viols, "cf_recon_viols": cf_recon_viols,
    }
    return (row, viols)


def _uniform_ballot_int_pole_density(b_len: int) -> float:
    """Measure exact uniform strict-ballot word integer-pole fraction at `t = 2B`."""
    words = strict_ballot_words_exact(b_len)
    if not words:
        return 0.0
    mod_b = 1 << b_len
    cap_hi = 1 << (b_len + 1)

    def _is_target_pole(item: Tuple[int, int, int]) -> int:
        _mask, _m, r_val = item
        v1, _v2 = gauss_lagrange_reduce_2d((mod_b, 0), (r_val, 1))
        if abs(v1[1]) == 1 and (v1[0] * v1[1]) > 0 and abs(v1[0]) < cap_hi:
            return 1
        return 0

    return float(sum(map(_is_target_pole, words))) / float(len(words))


def pade_lattice_cf_profile(
    max_bits: int = 14,
    foil_bit: int = 12,
    uniform_max_bits: int = 6,
) -> Dict[str, object]:
    """Audit 2-adic Pade Gauss-Lagrange lattice lock, CF statistics, & Foil 3 denominator gap."""
    b_vals = tuple(range(4, max(4, max_bits) + 1, 2))
    b_pairs = tuple(
        _eval_pade_lattice_system(b_v, 3, 1, "3x+1", 1 << b_v, 1 << (b_v + 1), 1 << b_v)
        for b_v in b_vals
    )
    map_specs = _foil_map_specs(foil_bit, 1 << foil_bit)
    map_pairs = tuple(
        _eval_pade_lattice_system(foil_bit, a_v, c_v, lbl, lo_s, hi_s, sh_thr)
        for a_v, c_v, lbl, lo_s, hi_s, sh_thr in map_specs
    )

    # Rational Foil 3 ghost separation check at t = 2*B + 3.
    def _eval_ghost(spec: Tuple[str, int, int, int]) -> Tuple[str, int, int, bool]:
        g_name, d_den, c_num, g_b = spec
        t_chk = 2 * g_b + 3
        mod_chk = 1 << t_chk
        r_ghost = (-c_num * pow(d_den, -1, mod_chk)) & (mod_chk - 1)
        u1, _u2 = gauss_lagrange_reduce_2d((mod_chk, 0), (r_ghost, 1))
        separated = (abs(u1[1]) > 1) or (u1[0] * u1[1] < (1 << g_b)) or (abs(u1[0]) >= (1 << (g_b + 1)))
        return (g_name, u1[0], u1[1], separated)

    ghost_rows = tuple(map(_eval_ghost, _FOIL3_GHOST_CASES_B12))
    ghost_sep_frac = float(sum(1 for r in ghost_rows if r[3])) / float(len(ghost_rows))

    unif_bits = tuple(b_v for b_v in (4, min(6, uniform_max_bits)) if b_v >= 4)
    unif_dens = tuple((b_v, round(_uniform_ballot_int_pole_density(b_v), 5)) for b_v in unif_bits)

    all_viols = tuple(p[1] for p in b_pairs) + tuple(p[1] for p in map_pairs)
    b_rows = tuple(p[0] for p in b_pairs)
    map_rows = tuple(p[0] for p in map_pairs)
    _sep_rows, foil2_sep = foil2_continuation_separation()
    last_b = b_rows[-1]
    return {
        "det_viols": sum(v["det_viols"] for v in all_viols),
        "cong_viols": sum(v["cong_viols"] for v in all_viols),
        "mink_viols": sum(v["mink_viols"] for v in all_viols),
        "lock_in_viols": sum(v["lock_in_viols"] for v in all_viols),
        "cf_recon_viols": sum(v["cf_recon_viols"] for v in all_viols),
        "foil2_separated": foil2_sep, "foil_bit": foil_bit,
        "last_b": last_b["b"], "last_surv": last_b["surv"],
        "last_t_lock_over_2b": last_b["t_lock_over_2b"],
        "last_lock_at_2b_frac": last_b["lock_at_2b_frac"],
        "last_mean_gap_2b": last_b["mean_gap_2b"], "last_mean_gap_2b4": last_b["mean_gap_2b4"],
        "last_khinchin_gm": last_b["khinchin_gm"], "last_gk_a1_frac": last_b["gk_a1_frac"],
        "foil3_ghost_q_gt_1_frac": ghost_sep_frac, "uniform_int_pole_dens": unif_dens,
        "ghost_rows": ghost_rows, "b_rows": b_rows, "map_rows": map_rows,
    }


def _shortcut_in_degree_law(y_val: int, a_val: int, c_val: int) -> Tuple[int, int]:
    """Return `(in_deg(y), odd_preimage_bad)` certifying exact odd/even preimage formula."""
    num = 2 * y_val - c_val
    if num > 0 and (num % a_val) == 0:
        x_odd = num // a_val
        bad = 0 if ((x_odd & 1) == 1 and ((a_val * x_odd + c_val) >> 1) == y_val) else 1
        return (2, bad)
    return (1, 0)


def _trace_high_altitude_path(
    x0: int,
    a_val: int,
    c_val: int,
    floor_val: int,
    max_steps: int,
) -> Tuple[Tuple[int, ...], int, int, int, int]:
    """Trace forward path while `x >= floor_val`; return `(nodes, exit_next, is_cyc, law_bad, odd_bad)`."""
    seen_set = {x0}

    def _step(
        acc: Tuple[bool, Tuple[int, ...], int, int, int, int],
        t_v: int,
    ) -> Tuple[bool, Tuple[int, ...], int, int, int, int]:
        done, path, exit_next, _cyc, bad_law_acc, bad_odd_acc = acc
        if done:
            return acc
        x_cur = path[-1]
        _deg, bad_y = _shortcut_in_degree_law(x_cur, a_val, c_val)
        bad_odd = 0
        if (x_cur & 1) == 1:
            y_nxt = (a_val * x_cur + c_val) >> 1
            deg_nxt, bad_ynxt = _shortcut_in_degree_law(y_nxt, a_val, c_val)
            if deg_nxt != 2 or bad_ynxt != 0:
                bad_odd = 1
        else:
            y_nxt = x_cur >> 1
        tot_law = bad_law_acc + bad_y
        tot_odd = bad_odd_acc + bad_odd
        if y_nxt < floor_val or y_nxt <= 0:
            return (True, path, y_nxt, 0, tot_law, tot_odd)
        if y_nxt in seen_set:
            return (True, path, y_nxt, 1, tot_law, tot_odd)
        seen_set.add(y_nxt)
        path_nxt = path + (y_nxt,)
        return (t_v + 1 >= max_steps, path_nxt, exit_next, 0, tot_law, tot_odd)

    _dn, nodes, exit_next, is_cyc, law_bad, odd_bad = next(
        filter(lambda s: s[0], accumulate(range(max_steps), _step, initial=(False, (x0,), 0, 0, 0, 0)))
    )
    return (nodes, exit_next, is_cyc, law_bad, odd_bad)


def _eval_coalescence_system(
    b_len: int,
    a_val: int,
    c_val: int,
    label: str,
    lo_seed: int,
    hi_seed: int,
    floor_val: int,
) -> Tuple[Dict[str, object], Dict[str, int]]:
    """Audit directed high-altitude coalescence forest, preimage degree law, & Horton-Strahler."""
    horizon_l = 2 * b_len
    first_odd = lo_seed if (lo_seed & 1) == 1 else (lo_seed + 1)
    max_steps = 40 * b_len

    def _collect_surv(
        acc: Tuple[Tuple[int, ...], Dict[int, int], Dict[int, int], int, int, float],
        x0: int,
    ) -> Tuple[Tuple[int, ...], Dict[int, int], Dict[int, int], int, int, float]:
        survs, next_map, root_flag, law_bad, odd_bad, sum_indeg2 = acc
        traced = _trace_pade_rt_sequence(x0, a_val, c_val, horizon_l, horizon_l)
        if traced is None:
            return acc
        _rs, bal_xs = traced
        step_degs = tuple(_shortcut_in_degree_law(xv, a_val, c_val)[0] for xv in bal_xs[1:])
        indeg2_share = float(sum(1 for d_v in step_degs if d_v == 2)) / float(max(1, len(step_degs)))

        nodes, exit_next, is_cyc, p_law_bad, p_odd_bad = _trace_high_altitude_path(
            x0, a_val, c_val, floor_val, max_steps
        )
        pairs = zip(nodes[:-1], nodes[1:])

        def _add_edge(nm: Dict[int, int], pair: Tuple[int, int]) -> Dict[int, int]:
            nm[pair[0]] = pair[1]
            return nm

        nm_upd = reduce(_add_edge, pairs, next_map)
        last_node = nodes[-1]
        if last_node not in nm_upd:
            if is_cyc == 1:
                nm_upd[last_node] = exit_next
                root_flag[last_node] = -1
            else:
                root_flag[last_node] = 1
        return (
            survs + (x0,),
            nm_upd,
            root_flag,
            law_bad + p_law_bad,
            odd_bad + p_odd_bad,
            sum_indeg2 + indeg2_share,
        )

    survs, next_map, root_flag, pre_law_viols, odd_indeg_bad, sum_indeg2 = reduce(
        _collect_surv, range(first_odd, hi_seed, 2), ((), {}, {}, 0, 0, 0.0)
    )
    all_nodes = tuple(sorted(set(next_map.keys()) | set(root_flag.keys())))
    if not survs or not all_nodes:
        row_empty = {
            "system": label, "b": b_len, "surv": 0, "nodes": 0, "roots": 0,
            "hi_merge_frac": 0.0, "roots_per_surv": 0.0, "max_cluster": 0,
            "strahler": 0, "merge_alt_over_b": 0.0, "indeg2_frac": 0.0, "cyc_surv": 0,
        }
        viols_empty = {
            "preimage_law_viols": 0, "odd_step_indeg2_viols": 0,
            "euler_forest_viols": 0, "leaf_merge_viols": 0,
        }
        return (row_empty, viols_empty)

    # Resolve terminal root or cycle marker in O(|V|) using shared memoization + short-circuiting.
    cap_walk = len(all_nodes) + 4

    def _resolve_with_memo(
        resolved: Dict[int, Tuple[bool, int, int]],
        start_v: int,
    ) -> Dict[int, Tuple[bool, int, int]]:
        if start_v in resolved:
            return resolved
        seen_local = {start_v}

        def _wstep(acc: Tuple[int, Tuple[int, ...], int], k_v: int) -> Tuple[int, Tuple[int, ...], int]:
            status, chain_t, _term = acc
            if status != 0:
                return acc
            cur = chain_t[-1]
            if cur in resolved:
                return (1, chain_t, cur)
            nxt = next_map.get(cur)
            if nxt is None or (k_v + 1 >= cap_walk):
                return (2, chain_t, cur)
            if nxt in seen_local:
                return (3, chain_t, nxt)
            seen_local.add(nxt)
            return (0, chain_t + (nxt,), 0)

        status, chain_out, term = next(
            filter(lambda s: s[0] != 0, accumulate(range(cap_walk), _wstep, initial=(0, (start_v,), 0)))
        )
        end_i = len(chain_out) - 1
        if status in (1, 2):
            is_ac, rep, base_d = resolved[term] if status == 1 else (True, term, 0)
            resolved.update(
                (u, (is_ac, rep, (base_d + (end_i - idx)) if is_ac else 0))
                for idx, u in enumerate(chain_out)
            )
            return resolved
        cyc_rep = -min(chain_out[chain_out.index(term):])
        resolved.update((u, (False, cyc_rep, 0)) for u in chain_out)
        return resolved

    node_info = reduce(_resolve_with_memo, all_nodes, {})
    acyc_nodes = tuple(v for v in all_nodes if node_info[v][0])
    acyc_set = frozenset(acyc_nodes)
    acyc_edges = tuple((u, next_map[u]) for u in acyc_nodes if u in next_map and next_map[u] in acyc_set)
    acyc_roots = tuple(v for v in acyc_nodes if v not in next_map)

    def _build_children(acc: Dict[int, Tuple[int, ...]], edge: Tuple[int, int]) -> Dict[int, Tuple[int, ...]]:
        u, v = edge
        acc[v] = acc.get(v, ()) + (u,)
        return acc

    children_map = reduce(_build_children, acyc_edges, {})
    acyc_leaves = tuple(v for v in acyc_nodes if v not in children_map)
    indeg_map = {v: len(children_map.get(v, ())) for v in acyc_nodes}

    euler_viol = 1 if (len(acyc_nodes) - len(acyc_edges) != len(acyc_roots)) else 0
    merge_excess = sum(max(0, indeg_map[v] - 1) for v in acyc_nodes)
    leaf_merge_viol = 1 if (merge_excess != (len(acyc_leaves) - len(acyc_roots))) else 0

    # Horton-Strahler order in descending distance-to-root order.
    topo_nodes = tuple(sorted(acyc_nodes, key=lambda v: -node_info[v][2]))

    def _strahler_step(s_map: Dict[int, int], v: int) -> Dict[int, int]:
        kids = children_map.get(v, ())
        if not kids:
            s_map[v] = 1
            return s_map
        k_ords = tuple(s_map[k] for k in kids)
        mx = max(k_ords)
        cnt_mx = sum(1 for o_v in k_ords if o_v == mx)
        s_map[v] = (mx + 1) if cnt_mx >= 2 else mx
        return s_map

    strahler_map = reduce(_strahler_step, topo_nodes, {})
    max_strahler = max((strahler_map[r_v] for r_v in acyc_roots), default=0)

    # Cluster counts across survivors sharing root/cycle id.
    surv_reps = tuple((x0, node_info[x0][1], node_info[x0][0]) for x0 in survs)
    cyc_surv = sum(1 for _x0, _rep, is_ac in surv_reps if not is_ac)

    def _count_rep(acc: Dict[int, int], item: Tuple[int, int, bool]) -> Dict[int, int]:
        acc[item[1]] = acc.get(item[1], 0) + 1
        return acc

    rep_counts = reduce(_count_rep, surv_reps, {})
    hi_merged_surv = sum(1 for _x0, rep, _is_ac in surv_reps if rep_counts[rep] >= 2)
    max_cluster = max(rep_counts.values(), default=0)

    merge_nodes = tuple(v for v in acyc_nodes if indeg_map[v] >= 2)
    mean_merge_alt = (
        sum(math.log2(float(v)) for v in merge_nodes) / float(len(merge_nodes) * b_len)
        if merge_nodes
        else 0.0
    )

    denom_surv = float(len(survs))
    row: Dict[str, object] = {
        "system": label, "b": b_len, "surv": len(survs), "nodes": len(all_nodes),
        "roots": len(acyc_roots), "hi_merge_frac": round(float(hi_merged_surv) / denom_surv, 5),
        "roots_per_surv": round(float(len(acyc_roots)) / denom_surv, 5),
        "max_cluster": max_cluster, "strahler": max_strahler,
        "merge_alt_over_b": round(mean_merge_alt, 5), "indeg2_frac": round(sum_indeg2 / denom_surv, 5),
        "cyc_surv": cyc_surv,
    }
    viols = {
        "preimage_law_viols": pre_law_viols, "odd_step_indeg2_viols": odd_indeg_bad,
        "euler_forest_viols": euler_viol, "leaf_merge_viols": leaf_merge_viol,
    }
    return (row, viols)


def coalescence_forest_preimage_profile(
    max_bits: int = 14,
    foil_bit: int = 12,
) -> Dict[str, object]:
    """Audit directed high-altitude coalescence forest, Horton-Strahler order, & preimage law."""
    b_vals = tuple(range(4, max(4, max_bits) + 1, 2))
    b_pairs = tuple(
        _eval_coalescence_system(b_v, 3, 1, "3x+1", 1 << b_v, 1 << (b_v + 1), 1 << b_v)
        for b_v in b_vals
    )
    map_specs = _foil_map_specs(foil_bit, 4 << foil_bit)
    map_pairs = tuple(
        _eval_coalescence_system(foil_bit, a_v, c_v, lbl, lo_s, hi_s, fl_v)
        for a_v, c_v, lbl, lo_s, hi_s, fl_v in map_specs
    )
    all_viols = tuple(p[1] for p in b_pairs) + tuple(p[1] for p in map_pairs)
    b_rows = tuple(p[0] for p in b_pairs)
    map_rows = tuple(p[0] for p in map_pairs)
    _sep_rows, foil2_sep = foil2_continuation_separation()
    last_b = b_rows[-1]
    return {
        "preimage_law_viols": sum(v["preimage_law_viols"] for v in all_viols),
        "odd_step_indeg2_viols": sum(v["odd_step_indeg2_viols"] for v in all_viols),
        "euler_forest_viols": sum(v["euler_forest_viols"] for v in all_viols),
        "leaf_merge_viols": sum(v["leaf_merge_viols"] for v in all_viols),
        "foil2_separated": foil2_sep, "foil_bit": foil_bit,
        "last_b": last_b["b"], "last_surv": last_b["surv"], "last_nodes": last_b["nodes"],
        "last_roots": last_b["roots"], "last_hi_merge_frac": last_b["hi_merge_frac"],
        "last_roots_per_surv": last_b["roots_per_surv"], "last_max_cluster": last_b["max_cluster"],
        "last_strahler": last_b["strahler"], "last_merge_alt_over_b": last_b["merge_alt_over_b"],
        "last_indeg2_frac": last_b["indeg2_frac"], "b_rows": b_rows, "map_rows": map_rows,
    }


@dataclass(frozen=True)
class ChangPadeCoalescenceAnalyzer:
    """Immutable OOP facade over Chang/Croot-Sisask, Padé lattice CF, & coalescence forests."""

    gauss_lagrange_reduce_2d = staticmethod(gauss_lagrange_reduce_2d)
    large_spectrum_chang_croot_profile = staticmethod(large_spectrum_chang_croot_profile)
    pade_lattice_cf_profile = staticmethod(pade_lattice_cf_profile)
    coalescence_forest_preimage_profile = staticmethod(coalescence_forest_preimage_profile)


__all__ = [
    "ChangPadeCoalescenceAnalyzer",
    "coalescence_forest_preimage_profile",
    "gauss_lagrange_reduce_2d",
    "large_spectrum_chang_croot_profile",
    "pade_lattice_cf_profile",
]

# APAF Bioinformatics | chang_pade_coalescence_ops.py | Approved | 2026-12-19
