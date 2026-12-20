"""Rational Farey unwrapping halo, Postnikov log barriers, signed Mellin, VdC & van der Put."""

from __future__ import annotations

from dataclasses import dataclass

import cmath
from functools import reduce
from itertools import accumulate, product
import math
from typing import Dict, Optional, Sequence, Tuple

from .domain_base import BaseDomainAnalyzer
from .fourier_2adic import (
    dlog_g5_shell,
    dlog_shell_reps,
    exact_mu_table_ac,
    radix2_fft,
)
from .grid2d import (
    CRAMER_TILT,
    LOG2_DIV_LOG3,
    LOG2_DIV_LOG5,
    is_odd_prime,
    signed_mod,
)


def is_exact_cramer_hit(
    r_val: int,
    a_max: int,
    b_max: int,
    pow3_full: Tuple[int, ...],
) -> bool:
    """Return True iff `b * r_val == a * 3^m` in exact integers for odd `a <= a_max, b <= b_max`."""
    def _chk(pair: Tuple[int, int]) -> bool:
        b_val, p3 = pair
        prod_br = b_val * r_val
        if (prod_br % p3) != 0:
            return False
        a_quot = prod_br // p3
        return (1 <= a_quot <= a_max) and ((a_quot & 1) == 1)

    return any(map(_chk, product(range(1, b_max + 1, 2), pow3_full)))


def build_rational_unwrapping_halo(
    b_len: int,
    alpha: float,
    beta: float,
    gamma: float,
    max_m: Optional[int] = None,
) -> Dict[str, object]:
    """Build proportional rational-Farey unwrapping halo `H_B^{rat}(alpha, beta, gamma)` loop-free."""
    n_bits = max(2, min(b_len, int(math.floor((1.0 - alpha) * float(b_len)))))
    mod_n = 1 << n_bits
    mask_n = mod_n - 1
    a_max = max(1, int(math.floor(2.0 ** (gamma * float(b_len)))))
    b_max = max(1, int(math.floor(2.0 ** (beta * float(b_len)))))
    m_hi = int(math.floor(float(b_len) * LOG2_DIV_LOG3)) if max_m is None else int(max_m)
    odd_a = tuple(range(1, a_max + 1, 2))
    inv_bs = tuple(pow(b_val, -1, mod_n) for b_val in range(1, b_max + 1, 2))
    pow3_tbl = tuple(pow(3, m_val, mod_n) for m_val in range(0, m_hi + 1))

    def _residue(quad: Tuple[int, int, int, int]) -> int:
        sgn, a_val, inv_b, p3 = quad
        return (sgn * a_val * p3 * inv_b) & mask_n

    base_residues = frozenset(map(_residue, product((1, -1), odd_a, inv_bs, pow3_tbl)))
    halo_size = len(base_residues) * (1 << max(0, b_len - n_bits))
    odd_shell_size = 1 << max(0, b_len - 1)
    halo_density = (float(halo_size) / float(odd_shell_size)) if odd_shell_size > 0 else 0.0
    return {
        "b_len": b_len,
        "alpha": alpha,
        "beta": beta,
        "gamma": gamma,
        "n_bits": n_bits,
        "mod_n": mod_n,
        "mask_n": mask_n,
        "a_max": a_max,
        "b_max": b_max,
        "m_hi": m_hi,
        "base_residues_mod_n": base_residues,
        "halo_size": halo_size,
        "odd_shell_size": odd_shell_size,
        "halo_density": halo_density,
    }

def off_halo_moment_profile(
    mu_b: Sequence[complex],
    b_len: int,
    halo_info: Dict[str, object],
    top_k: int = 5,
) -> Dict[str, object]:
    """Compute exact half-shell `S2, S4, S8, L_inf, S4_diff` split into halo vs. off-halo bulk."""
    mod_b = 1 << b_len
    n_ord = 1 << max(0, b_len - 2)
    half_n = n_ord >> 1
    mask_n = int(halo_info["mask_n"])
    base_res = halo_info["base_residues_mod_n"]
    reps, _ = dlog_shell_reps(b_len)

    def _entry(pair: Tuple[int, int]) -> Tuple[int, int, float, float, bool]:
        m_idx, r_val = pair
        amp = abs(mu_b[r_val])
        sq = amp * amp
        in_h = (r_val & mask_n) in base_res
        return (m_idx, r_val, amp, sq, in_h)

    entries = tuple(map(_entry, enumerate(reps)))
    g_all = tuple(row[3] for row in entries)
    g_halo = tuple(row[3] if row[4] else 0.0 for row in entries)
    g_bulk = tuple(0.0 if row[4] else row[3] for row in entries)

    s2_all = sum(g_all)
    s2_halo = sum(g_halo)
    s2_bulk = sum(g_bulk)
    s4_all = sum(v * v for v in g_all)
    s4_halo = sum(v * v for v in g_halo)
    s4_bulk = sum(v * v for v in g_bulk)
    s8_all = sum((v * v) ** 2 for v in g_all)
    s8_bulk = sum((v * v) ** 2 for v in g_bulk)
    linf_all = max((row[2] for row in entries), default=0.0)
    bulk_entries = tuple(filter(lambda row: not row[4], entries))
    linf_bulk = max((row[2] for row in bulk_entries), default=0.0)

    def _top_fmt(row: Tuple[int, int, float, float, bool]) -> Dict[str, object]:
        m_idx, r_val, amp, sq, _ = row
        r_signed = signed_mod(r_val, mod_b)
        return {
            "r": r_val,
            "r_signed": r_signed,
            "dlog_m": m_idx,
            "amp": amp,
            "sq": sq,
        }

    top_sorted = sorted(bulk_entries, key=lambda row: row[3], reverse=True)[:top_k]
    top_bulk_spikes = tuple(map(_top_fmt, top_sorted))

    s4_diff_all = sum((g_all[m] - g_all[m + half_n]) ** 2 for m in range(half_n))
    s4_diff_bulk = sum((g_bulk[m] - g_bulk[m + half_n]) ** 2 for m in range(half_n))
    e_hat_bulk = radix2_fft(tuple(complex(v, 0.0) for v in g_bulk))
    odd_fft_sq = sum(abs(e_hat_bulk[u]) ** 2 for u in range(1, n_ord, 2))
    s4_diff_bulk_fft_err = abs((odd_fft_sq / float(half_n)) - s4_diff_bulk) if half_n > 0 else 0.0

    return {
        "b_len": b_len,
        "n_ord": n_ord,
        "bulk_count": len(bulk_entries),
        "halo_half_count": n_ord - len(bulk_entries),
        "s2_all": s2_all,
        "s2_halo": s2_halo,
        "s2_bulk": s2_bulk,
        "s4_all": s4_all,
        "s4_halo": s4_halo,
        "s4_bulk": s4_bulk,
        "s4_bulk_share": (s4_bulk / s4_all) if s4_all > 0.0 else 0.0,
        "s8_all": s8_all,
        "s8_bulk": s8_bulk,
        "linf_all": linf_all,
        "linf_bulk": linf_bulk,
        "s4_diff_all": s4_diff_all,
        "s4_diff_bulk": s4_diff_bulk,
        "s4_diff_bulk_share": (s4_diff_bulk / s4_diff_all) if s4_diff_all > 0.0 else 0.0,
        "s4_diff_bulk_fft_err": s4_diff_bulk_fft_err,
        "top_bulk_spikes": top_bulk_spikes,
    }

def signed_mellin_halo_bulk_split(
    mu_b: Sequence[complex],
    b_len: int,
    k_win: int,
    halo_info: Dict[str, object],
) -> Dict[str, object]:
    """Decompose `#593` Mellin conductor shells into signed halo vs. off-halo bulk terms."""
    n_ord = 1 << max(0, b_len - 2)
    mask_n = int(halo_info["mask_n"])
    base_res = halo_info["base_residues_mod_n"]
    reps, dlog = dlog_shell_reps(b_len)

    g_all = tuple(abs(mu_b[r_val]) ** 2 for r_val in reps)
    g_halo = tuple((abs(mu_b[r_val]) ** 2 if ((r_val & mask_n) in base_res) else 0.0) for r_val in reps)
    g_bulk = tuple((0.0 if ((r_val & mask_n) in base_res) else (abs(mu_b[r_val]) ** 2)) for r_val in reps)

    def _mark(buf: list, r_val: int) -> list:
        buf[dlog[r_val]] += 1.0 + 0.0j
        return buf

    c_vec = reduce(_mark, range(1, 1 << k_win, 2), [0.0j] * n_ord)
    e_all = radix2_fft(tuple(complex(v, 0.0) for v in g_all))
    e_halo = radix2_fft(tuple(complex(v, 0.0) for v in g_halo))
    e_bulk = radix2_fft(tuple(complex(v, 0.0) for v in g_bulk))
    c_hat = radix2_fft(c_vec)

    inv_n = 1.0 / float(n_ord)
    main_all = (e_all[0] * c_hat[0].conjugate()).real * inv_n
    main_halo = (e_halo[0] * c_hat[0].conjugate()).real * inv_n
    main_bulk = (e_bulk[0] * c_hat[0].conjugate()).real * inv_n

    def _shell_row(l_bits: int) -> Dict[str, object]:
        shift = (b_len - 2) - l_bits
        idxs = tuple(u << shift for u in range(1, 1 << l_bits, 2))
        d_all = sum((e_all[idx] * c_hat[idx].conjugate()).real for idx in idxs) * inv_n
        d_halo = sum((e_halo[idx] * c_hat[idx].conjugate()).real for idx in idxs) * inv_n
        d_bulk = sum((e_bulk[idx] * c_hat[idx].conjugate()).real for idx in idxs) * inv_n
        c_sq = sum(abs(c_hat[idx]) ** 2 for idx in idxs)
        cs_all = math.sqrt(sum(abs(e_all[idx]) ** 2 for idx in idxs) * c_sq) * inv_n
        cs_halo = math.sqrt(sum(abs(e_halo[idx]) ** 2 for idx in idxs) * c_sq) * inv_n
        cs_bulk = math.sqrt(sum(abs(e_bulk[idx]) ** 2 for idx in idxs) * c_sq) * inv_n
        return {
            "L": l_bits,
            "delta_all": d_all,
            "delta_halo": d_halo,
            "delta_bulk": d_bulk,
            "cs_all": cs_all,
            "cs_halo": cs_halo,
            "cs_bulk": cs_bulk,
        }

    shells = tuple(map(_shell_row, range(1, b_len - 1)))
    true_win_all = sum(abs(mu_b[r_val]) ** 2 for r_val in range(1, 1 << k_win, 2))
    true_win_halo = sum(
        (abs(mu_b[r_val]) ** 2 if ((r_val & mask_n) in base_res) else 0.0)
        for r_val in range(1, 1 << k_win, 2)
    )
    true_win_bulk = true_win_all - true_win_halo
    recon_all = main_all + sum(float(s["delta_all"]) for s in shells)
    recon_bulk = main_bulk + sum(float(s["delta_bulk"]) for s in shells)
    recon_err = max(abs(recon_all - true_win_all), abs(recon_bulk - true_win_bulk))

    s4_bulk = sum(v * v for v in g_bulk)
    s8_bulk = sum((v * v) ** 2 for v in g_bulk)
    n_win = float(1 << max(0, k_win - 1))
    phys_cs_bulk = math.sqrt(n_win * s4_bulk)
    phys_l8_bulk = (n_win ** 0.75) * (s8_bulk ** 0.25)

    return {
        "b_len": b_len,
        "k_win": k_win,
        "true_win_all": true_win_all,
        "true_win_halo": true_win_halo,
        "true_win_bulk": true_win_bulk,
        "main_all": main_all,
        "main_halo": main_halo,
        "main_bulk": main_bulk,
        "recon_err": recon_err,
        "phys_cs_bulk": phys_cs_bulk,
        "phys_l8_bulk": phys_l8_bulk,
        "shells": shells,
    }

def postnikov_two_adic_log_block(
    b_len: int,
    mu_b: Sequence[complex],
    k_win: int,
) -> Dict[str, object]:
    """Verify Postnikov 2-adic log linearisation & full top-shell L^p-L^{p'} Holder / band cancellation."""
    if b_len < 6:
        raise ValueError("postnikov_two_adic_log_block requires b_len >= 6")
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    n_ord = 1 << (b_len - 2)
    mask_ord = n_ord - 1
    reps, dlog_pm = dlog_shell_reps(b_len)

    # 1. Exact Postnikov 2-adic logarithm linear (j >= B/2) & quadratic (j >= B/3) congruence laws.
    j_lin = max(3, (b_len + 1) // 2)
    step_lin = 1 << j_lin
    base_lin = dlog_pm[(1 + step_lin) & mask_b]
    n_coset_lin = 1 << (b_len - j_lin)

    def _chk_lin(y_val: int) -> int:
        got = dlog_pm[(1 + y_val * step_lin) & mask_b]
        exp_val = (y_val * base_lin) & mask_ord
        return 0 if got == exp_val else 1

    linear_viols = sum(map(_chk_lin, range(n_coset_lin)))

    j_quad = max(3, (b_len + 2) // 3)
    step_quad = 1 << j_quad
    n_coset_quad = min(64, 1 << (b_len - j_quad))
    quad_seq = tuple(dlog_pm[(1 + y_val * step_quad) & mask_b] for y_val in range(n_coset_quad))
    if len(quad_seq) >= 3:
        sec_diffs = tuple(
            (quad_seq[i + 2] - 2 * quad_seq[i + 1] + quad_seq[i]) & mask_ord
            for i in range(len(quad_seq) - 2)
        )
        const_diff = sec_diffs[0]
        quad_viols = sum(1 for d_val in sec_diffs if d_val != const_diff)
    else:
        quad_viols = 0

    # 2. Top-shell (odd u) Dirichlet/Mellin spectrum & L^{2q}-L^{(2q)'} Holder bounds.
    f_sq = tuple(complex(abs(complex(mu_b[r_val])) ** 2, 0.0) for r_val in reps)
    e_hat = radix2_fft(f_sq)

    def _mark_win(buf: list, r_val: int) -> list:
        buf[dlog_pm[r_val]] += 1.0 + 0.0j
        return buf

    c_hat = radix2_fft(reduce(_mark_win, range(1, 1 << k_win, 2), [0.0j] * n_ord))
    odd_u = tuple(range(1, n_ord, 2))
    n_win = 1 << (k_win - 1)
    inv_n = 1.0 / float(n_ord)
    max_ck = max(abs(c_hat[u]) for u in odd_u)
    max_e_top = max(abs(e_hat[u]) for u in odd_u)
    l1_c = sum(abs(c_hat[u]) for u in odd_u)
    l1_e = sum(abs(e_hat[u]) for u in odd_u)
    delta_top = sum((e_hat[u] * c_hat[u].conjugate()).real for u in odd_u) * inv_n

    def _holder(p1: float) -> float:
        p2 = p1 / (p1 - 1.0)
        n1 = sum(abs(c_hat[u]) ** p1 for u in odd_u) ** (1.0 / p1)
        n2 = sum(abs(e_hat[u]) ** p2 for u in odd_u) ** (1.0 / p2)
        return (n1 * n2) * inv_n

    cs_q1 = _holder(2.0)
    holder_q2 = _holder(4.0)
    holder_q4 = _holder(8.0)
    holder_q8 = _holder(16.0)
    linf_c_l1_e = (max_ck * l1_e) * inv_n
    l1_c_linf_e = (l1_c * max_e_top) * inv_n

    # Split top-shell odd u into 4 frequency quartiles to measure signed band cancellation vs CS.
    quarter = max(1, len(odd_u) // 4)

    def _band_ratio(b_idx: int) -> float:
        lo_i = b_idx * quarter
        hi_i = len(odd_u) if b_idx == 3 else (b_idx + 1) * quarter
        band_sum = sum((e_hat[u] * c_hat[u].conjugate()).real for u in odd_u[lo_i:hi_i]) * inv_n
        return abs(band_sum) / max(1e-300, cs_q1)

    band_abs_over_cs = tuple(map(_band_ratio, range(4)))
    return {
        "b_len": b_len,
        "k_win": k_win,
        "j_lin": j_lin,
        "j_quad": j_quad,
        "linear_viols": linear_viols,
        "quad_viols": quad_viols,
        "max_ck_over_nwin": max_ck / float(n_win),
        "sqrt_nwin_inv": 1.0 / math.sqrt(float(n_win)),
        "delta_top": delta_top,
        "abs_delta_top_over_cs": abs(delta_top) / max(1e-300, cs_q1),
        "cs_q1": cs_q1,
        "holder_q2_over_cs": holder_q2 / max(1e-300, cs_q1),
        "holder_q4_over_cs": holder_q4 / max(1e-300, cs_q1),
        "holder_q8_over_cs": holder_q8 / max(1e-300, cs_q1),
        "linf_c_l1_e_over_cs": linf_c_l1_e / max(1e-300, cs_q1),
        "l1_c_linf_e_over_cs": l1_c_linf_e / max(1e-300, cs_q1),
        "band_abs_over_cs": band_abs_over_cs,
    }

def postnikov_block_cancellation_ladder(
    mu_b: Sequence[complex],
    b_len: int,
    k_win: int,
) -> Dict[str, object]:
    """Evaluate exact signed Postnikov `2`-adic block-cancellation ladder on `Delta_B(B)` across `j = 1..B-3`."""
    if b_len < 8 or not (2 <= k_win <= b_len - 2):
        raise ValueError("postnikov_block_cancellation_ladder requires b_len >= 8 and 2 <= k_win <= b_len - 2")
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    n_ord = 1 << (b_len - 2)

    def _build_f_and_dlog(
        acc: Tuple[list, Dict[int, int], int],
        m_idx: int,
    ) -> Tuple[list, Dict[int, int], int]:
        vals, dlog, r_cur = acc
        vals.append(abs(complex(mu_b[r_cur])) ** 2)
        dlog[r_cur] = m_idx
        dlog[(mod_b - r_cur) & mask_b] = m_idx
        return (vals, dlog, (r_cur * 3) & mask_b)

    f_sq_list, dlog_pm, _ = reduce(_build_f_and_dlog, range(n_ord), ([], {}, 1))
    f_sq = tuple(f_sq_list)
    ind_buf = [0.0] * n_ord
    odd_win = tuple(range(1, 1 << k_win, 2))
    m_win = tuple(dlog_pm[r_val] for r_val in odd_win)

    def _mark_ind(buf: list, m_idx: int) -> list:
        buf[m_idx] += 1.0
        return buf

    ind_vec = reduce(_mark_ind, m_win, ind_buf)
    e_hat = radix2_fft(tuple(complex(x, 0.0) for x in f_sq))
    c_hat = radix2_fft(tuple(complex(x, 0.0) for x in ind_vec))

    odd_t = tuple(range(1, n_ord, 2))
    inv_nord = 1.0 / float(n_ord)
    main_term = (e_hat[0] * c_hat[0].conjugate()).real * inv_nord
    delta_top = sum((e_hat[t_v] * c_hat[t_v].conjugate()).real for t_v in odd_t) * inv_nord
    top_cs = math.sqrt(
        sum(abs(e_hat[t_v]) ** 2 for t_v in odd_t) * sum(abs(c_hat[t_v]) ** 2 for t_v in odd_t)
    ) * inv_nord

    j_lin = (b_len + 1) // 2
    j_quad = (b_len + 2) // 3
    two_pi_over_nord = 2.0 * math.pi * inv_nord

    def _eval_depth(j_depth: int) -> Dict[str, object]:
        h_coset = n_ord >> j_depth
        n_blocks = 1 << (j_depth - 1)
        scale_j = 1.0 / float(1 << j_depth)

        def _block_sum(t0: int) -> float:
            return (
                sum(
                    (e_hat[t0 + (y_v << j_depth)] * c_hat[t0 + (y_v << j_depth)].conjugate()).real
                    for y_v in range(h_coset)
                )
                * inv_nord
            )

        block_sums = tuple(map(_block_sum, range(1, 1 << j_depth, 2)))
        signed_sum = sum(block_sums)
        l1_j = sum(abs(bs) for bs in block_sums)
        coset_ortho_err = 0.0
        if j_depth in (j_lin, j_quad):
            def _phys_m1(m1: int) -> float:
                m2_start = m1 % h_coset
                return sum(
                    f_sq[m2] * math.cos(two_pi_over_nord * float(m2 - m1))
                    for m2 in range(m2_start, n_ord, h_coset)
                )

            phys_t0_1 = scale_j * sum(map(_phys_m1, m_win))
            coset_ortho_err = abs(block_sums[0] - phys_t0_1)

        return {
            "j": j_depth,
            "n_blocks": n_blocks,
            "h_coset": h_coset,
            "signed_err": abs(signed_sum - delta_top),
            "coset_ortho_err": coset_ortho_err,
            "l1_j": l1_j,
            "l1_over_main": (l1_j / main_term) if main_term > 0.0 else 0.0,
            "l1_over_cs": (l1_j / top_cs) if top_cs > 0.0 else 0.0,
            "abs_delta_over_l1": (abs(delta_top) / l1_j) if l1_j > 0.0 else 0.0,
        }

    ladder_rows = tuple(map(_eval_depth, range(1, b_len - 2)))
    below_main_depths = tuple(int(r["j"]) for r in ladder_rows if float(r["l1_j"]) < main_term)
    j_star_below_main = max(below_main_depths) if below_main_depths else 0
    row_by_j = {int(r["j"]): r for r in ladder_rows}
    return {
        "b_len": b_len,
        "k_win": k_win,
        "main_term": main_term,
        "delta_top": delta_top,
        "abs_delta_top": abs(delta_top),
        "top_cs": top_cs,
        "j_lin": j_lin,
        "j_quad": j_quad,
        "j_star_below_main": j_star_below_main,
        "l1_over_main_lin": float(row_by_j[j_lin]["l1_over_main"]),
        "l1_over_main_quad": float(row_by_j[j_quad]["l1_over_main"]),
        "l1_over_main_top": float(row_by_j[b_len - 3]["l1_over_main"]),
        "max_signed_err": max(float(r["signed_err"]) for r in ladder_rows),
        "max_coset_ortho_err": max(float(r["coset_ortho_err"]) for r in ladder_rows),
        "rows": ladder_rows,
    }

def inter_shell_signed_mellin_and_linear_arc(
    b_len: int,
    k_win: int,
    p_val: float = CRAMER_TILT.p,
    a_val: int = 3,
    c_val: int = 1,
) -> Dict[str, object]:
    """Evaluate all signed Mellin shells (flat & Fejér) and linear `3^m` major/minor arc split."""
    if b_len < 6 or k_win < 2 or k_win > b_len - 2 or a_val < 3 or (a_val & 1) == 0:
        raise ValueError("inter_shell_signed_mellin_and_linear_arc requires b_len>=6, 2<=k_win<=b_len-2, odd a>=3")
    mod_b = 1 << b_len
    n_ord = 1 << (b_len - 2)
    mask_b = mod_b - 1
    mu_b = exact_mu_table_ac(b_len, p_val=p_val, a_val=a_val, c_val=c_val)
    mu_neg = exact_mu_table_ac(b_len, p_val=p_val, a_val=a_val, c_val=-c_val)
    conj_mirror_err = max(abs(mu_neg[r_v] - mu_b[r_v].conjugate()) for r_v in range(mod_b))

    # Exact `(Z/2^B Z)^x / {+-1}` generator `<5>` of order `2^{B-2}`.
    def _build_dlog(
        acc: Tuple[list, Dict[int, int], int],
        m_idx: int,
    ) -> Tuple[list, Dict[int, int], int]:
        vals, dlog, r_cur = acc
        vals.append(abs(mu_b[r_cur]) ** 2)
        dlog[r_cur] = m_idx
        dlog[(mod_b - r_cur) & mask_b] = m_idx
        return (vals, dlog, (r_cur * 5) & mask_b)

    f_sq_list, dlog_pm, _ = reduce(_build_dlog, range(n_ord), ([], {}, 1))
    e_hat = radix2_fft(tuple(complex(x, 0.0) for x in f_sq_list))

    mod_k = 1 << k_win
    odd_win = tuple(range(1, mod_k, 2))
    inv_2k = 1.0 / float(mod_k)

    def _acc_weights(
        acc: Tuple[list, list],
        r_val: int,
    ) -> Tuple[list, list]:
        f_buf, fj_buf = acc
        m_idx = dlog_pm[r_val]
        f_buf[m_idx] += 1.0 + 0.0j
        fj_buf[m_idx] += complex(1.0 - float(r_val) * inv_2k, 0.0)
        return (f_buf, fj_buf)

    flat_ind, fejer_ind = reduce(_acc_weights, odd_win, ([0.0j] * n_ord, [0.0j] * n_ord))
    c_flat_hat = radix2_fft(flat_ind)
    c_fejer_hat = radix2_fft(fejer_ind)

    inv_n = 1.0 / float(n_ord)
    flat_main = (e_hat[0] * c_flat_hat[0].conjugate()).real * inv_n
    fejer_main = (e_hat[0] * c_fejer_hat[0].conjugate()).real * inv_n

    def _shell_row(l_bits: int) -> Dict[str, object]:
        if l_bits == 0:
            return {"L": 0, "flat_delta": 0.0, "fejer_delta": 0.0}
        shift = (b_len - 2) - l_bits
        idxs = tuple(u << shift for u in range(1, 1 << l_bits, 2))
        d_flat = sum((e_hat[idx] * c_flat_hat[idx].conjugate()).real for idx in idxs) * inv_n
        d_fejer = sum((e_hat[idx] * c_fejer_hat[idx].conjugate()).real for idx in idxs) * inv_n
        return {"L": l_bits, "flat_delta": d_flat, "fejer_delta": d_fejer}

    shells = tuple(map(_shell_row, range(0, b_len - 1)))
    true_flat = sum(abs(mu_b[r_v]) ** 2 for r_v in odd_win)
    true_fejer = sum((1.0 - float(r_v) * inv_2k) * (abs(mu_b[r_v]) ** 2) for r_v in odd_win)
    flat_recon_err = abs((flat_main + sum(float(s["flat_delta"]) for s in shells)) - true_flat)
    fejer_recon_err = abs((fejer_main + sum(float(s["fejer_delta"]) for s in shells)) - true_fejer)

    l_cut = max(1, int(math.floor(0.9318 * float(b_len - 2))))
    top_shells = tuple(s for s in shells if int(s["L"]) >= l_cut)
    flat_top_signed = sum(float(s["flat_delta"]) for s in top_shells)
    flat_top_abs = sum(abs(float(s["flat_delta"])) for s in top_shells)
    fejer_top_signed = sum(float(s["fejer_delta"]) for s in top_shells)
    fejer_top_abs = sum(abs(float(s["fejer_delta"])) for s in top_shells)
    flat_top_last = float(shells[-1]["flat_delta"])
    fejer_top_last = float(shells[-1]["fejer_delta"])

    # Sign-sensitive linear target-shell discrepancy on `J = [2^(B-k), 2^(B-k+1))`.
    j_lo = 1 << (b_len - k_win)
    j_hi = j_lo << 1
    p_phys_hat = radix2_fft(mu_b)
    inv_2b = 1.0 / float(mod_b)
    p_target_prob = sum(p_phys_hat[z_v].real * inv_2b for z_v in range(j_lo, j_hi))
    lin_disc_direct = p_target_prob - (float(j_hi - j_lo) * inv_2b)

    ind_j = tuple(complex(1.0, 0.0) if (j_lo <= z_v < j_hi) else 0.0j for z_v in range(mod_b))
    ind_j_hat = radix2_fft(ind_j)
    lin_terms = tuple((ind_j_hat[r_v] * mu_b[r_v]).real * inv_2b for r_v in range(1, mod_b))
    lin_recon_err = abs(sum(lin_terms) - lin_disc_direct)

    def _major_step(acc: Tuple[set, int], _m: int) -> Tuple[set, int]:
        seen, p_cur = acc
        if p_cur != 0:
            seen.add(p_cur)
        neg_p = (mod_b - p_cur) & mask_b
        if neg_p != 0:
            seen.add(neg_p)
        return (seen, (p_cur * a_val) & mask_b)

    major_set, _ = reduce(_major_step, range(b_len + 1), (set(), 1))
    lin_major_arc = sum(lin_terms[r_v - 1] for r_v in major_set)
    lin_minor_arc = sum(lin_terms) - lin_major_arc
    denom_arc = abs(lin_major_arc) + abs(lin_minor_arc)

    return {
        "b_len": b_len,
        "k_win": k_win,
        "a_val": a_val,
        "c_val": c_val,
        "l_cut": l_cut,
        "flat_recon_err": flat_recon_err,
        "fejer_recon_err": fejer_recon_err,
        "conj_mirror_err": conj_mirror_err,
        "flat_main": flat_main,
        "fejer_main": fejer_main,
        "flat_delta_top": flat_top_last,
        "flat_top_signed_sum": flat_top_signed,
        "flat_top_abs_sum": flat_top_abs,
        "flat_top_signed_over_main": (abs(flat_top_signed) / flat_main) if flat_main > 0.0 else 0.0,
        "flat_top_abs_over_main": (flat_top_abs / flat_main) if flat_main > 0.0 else 0.0,
        "flat_inter_shell_cancel_ratio": (abs(flat_top_signed) / flat_top_abs) if flat_top_abs > 0.0 else 0.0,
        "fejer_delta_top": fejer_top_last,
        "fejer_top_signed_sum": fejer_top_signed,
        "fejer_top_abs_sum": fejer_top_abs,
        "fejer_top_signed_over_main": (abs(fejer_top_signed) / fejer_main) if fejer_main > 0.0 else 0.0,
        "fejer_top_abs_over_main": (fejer_top_abs / fejer_main) if fejer_main > 0.0 else 0.0,
        "fejer_inter_shell_cancel_ratio": (abs(fejer_top_signed) / fejer_top_abs) if fejer_top_abs > 0.0 else 0.0,
        "lin_disc": lin_disc_direct,
        "lin_major_arc": lin_major_arc,
        "lin_minor_arc": lin_minor_arc,
        "lin_recon_err": lin_recon_err,
        "lin_major_share": (abs(lin_major_arc) / denom_arc) if denom_arc > 0.0 else 0.0,
        "p_target_prob": p_target_prob,
        "shells": shells,
    }

def vdc_vaughan_top_shell_profile(
    b_len: int,
    k_bits: int,
    a_val: int = 3,
    c_val: int = 1,
    p_val: Optional[float] = None,
) -> Dict[str, object]:
    """Audit van der Corput A-process & multiplicative Type-II split on `#593` top conductor shell."""
    if b_len < 6 or k_bits < 2 or k_bits >= b_len or a_val < 3 or (a_val & 1) == 0 or c_val == 0 or (c_val & 1) == 0:
        raise ValueError("vdc_vaughan_top_shell_profile requires b_len>=6, 2<=k_bits<b_len, odd a>=3, nonzero odd c")
    p_use = (LOG2_DIV_LOG3 if a_val == 3 else LOG2_DIV_LOG5) if p_val is None else float(p_val)
    q0_use = 1.0 - p_use

    mu_prev = exact_mu_table_ac(b_len - 1, p_val=p_use, a_val=a_val, c_val=c_val)
    mu_cur = exact_mu_table_ac(b_len, p_val=p_use, a_val=a_val, c_val=c_val)

    mod_b = 1 << b_len
    half_b = 1 << (b_len - 1)
    mask_b = mod_b - 1
    mask_prev = half_b - 1
    n_ord = 1 << (b_len - 2)
    half_n = n_ord >> 1
    inv_a = pow(a_val, -1, mod_b)
    two_pi_b = 2j * math.pi / float(mod_b)

    i_win = tuple(range(1, 1 << k_bits, 2))
    n_k = len(i_win)

    def _eval_g(r_val: int) -> complex:
        ang = (c_val * inv_a * r_val) & mask_b
        return (
            cmath.exp(two_pi_b * float(ang))
            * mu_prev[r_val & mask_prev]
            * mu_prev[(inv_a * r_val) & mask_prev].conjugate()
        )

    g_vec = tuple(map(_eval_g, i_win))
    x_sum = sum(g_vec)
    delta_top_phys = 0.5 * sum((abs(mu_cur[r]) ** 2) - (abs(mu_cur[r + half_b]) ** 2) for r in i_win)
    delta_top_x = 2.0 * p_use * q0_use * x_sum.real
    top_id_err = abs(delta_top_phys - delta_top_x)

    if a_val == 3:
        c_b = (3 * inv_a - 1) // mod_b

        def _fac_err(r_val: int) -> float:
            ang = (c_val * inv_a * r_val) & mask_b
            lhs = cmath.exp(two_pi_b * float(ang))
            rhs = cmath.exp((2j * math.pi * float((c_val * c_b * r_val) % 3)) / 3.0) * cmath.exp(
                (2j * math.pi * float(c_val * r_val)) / (3.0 * float(mod_b))
            )
            return abs(lhs - rhs)

        phase_fac_err = max(map(_fac_err, i_win), default=0.0)
    else:
        c_b = 0
        phase_fac_err = 0.0

    # Top-conductor parity (`cond = 2^B`, odd characters in `<5>` DFT).
    reps_5, dlog_pm = dlog_g5_shell(b_len)
    f_sq = tuple(abs(mu_cur[r]) ** 2 for r in reps_5)
    e_hat = radix2_fft(tuple(complex(v, 0.0) for v in f_sq))
    ind_buf = [0.0j] * n_ord

    def _mark_ik(buf: list, r_val: int) -> list:
        buf[dlog_pm[r_val]] += 1.0 + 0.0j
        return buf

    c_hat = radix2_fft(reduce(_mark_ik, i_win, ind_buf))
    inv_n = 1.0 / float(n_ord)
    odd_us = tuple(range(1, n_ord, 2))
    mellin_top = sum((e_hat[u] * c_hat[u].conjugate()).real for u in odd_us) * inv_n
    mellin_top_err = abs(mellin_top - delta_top_phys)

    s2_odd = 2.0 * sum(f_sq)
    main_ik = (float(n_k) / float(half_b)) * s2_odd
    s4_diff = sum((f_sq[m] - f_sq[m + half_n]) ** 2 for m in range(half_n))
    e_top_sq = sum(abs(e_hat[u]) ** 2 for u in odd_us)
    c_top_sq = sum(abs(c_hat[u]) ** 2 for u in odd_us)
    cs_top = math.sqrt(e_top_sq * c_top_sq) * inv_n

    # Van der Corput A-process across spans H = 2^s <= min(N_k, 2^(floor(k/2)+1)).
    diag_0 = sum(abs(z) ** 2 for z in g_vec)
    max_h = min(n_k, 1 << max(1, (k_bits // 2) + 1))

    def _shift_corr(h_val: int) -> complex:
        return sum(g_vec[idx] * g_vec[idx + h_val].conjugate() for idx in range(n_k - h_val))

    r_corrs = tuple(map(_shift_corr, range(max_h)))
    h_pows = tuple(1 << s for s in range(max_h.bit_length()) if (1 << s) <= max_h)

    def _eval_span(h_span: int) -> Dict[str, object]:
        wt_pre = float(n_k + h_span - 1) / float(h_span)
        sgn_sum = diag_0 + 2.0 * sum((1.0 - float(h) / float(h_span)) * r_corrs[h].real for h in range(1, h_span))
        usg_sum = diag_0 + 2.0 * sum((1.0 - float(h) / float(h_span)) * abs(r_corrs[h]) for h in range(1, h_span))
        vdc_sgn_rhs = wt_pre * sgn_sum
        vdc_usg_rhs = wt_pre * usg_sum
        x_sq = abs(x_sum) ** 2
        vdc_ineq_viol = 1 if x_sq > (vdc_sgn_rhs + 1e-10) else 0
        vdc_sgn_bd = 2.0 * p_use * q0_use * math.sqrt(max(0.0, vdc_sgn_rhs))
        vdc_usg_bd = 2.0 * p_use * q0_use * math.sqrt(max(0.0, vdc_usg_rhs))
        return {
            "H": h_span,
            "vdc_ineq_viol": vdc_ineq_viol,
            "vdc_sgn_bd": vdc_sgn_bd,
            "vdc_usg_bd": vdc_usg_bd,
            "vdc_usg_over_cs": (vdc_usg_bd / cs_top) if cs_top > 0.0 else 0.0,
            "vdc_usg_over_main": (vdc_usg_bd / main_ik) if main_ik > 0.0 else 0.0,
        }

    vdc_rows = tuple(map(_eval_span, h_pows))
    best_vdc = min(vdc_rows, key=lambda row: float(row["vdc_usg_bd"]))
    vdc_ineq_viols = sum(int(row["vdc_ineq_viol"]) for row in vdc_rows)

    mod3_z = tuple(abs(r_corrs[h]) for h in range(1, max_h) if (h % 3) == 0)
    mod3_nz = tuple(abs(r_corrs[h]) for h in range(1, max_h) if (h % 3) != 0)
    r_mod3_zero_mean = (sum(mod3_z) / float(len(mod3_z))) if mod3_z else 0.0
    r_mod3_nz_mean = (sum(mod3_nz) / float(len(mod3_nz))) if mod3_nz else 0.0

    # Multiplicative Type-II bilinear convolution & Holder L^2 * L^4 * L^4 vs L^inf * L^2 * L^2.
    u_bits = max(2, k_bits // 2)
    u_box = tuple(u for u in range(1, min(1 << u_bits, 1 << k_bits), 2))
    v_lim = max(3, (1 << k_bits) // (1 << u_bits))
    v_box = tuple(range(1, min(v_lim, 1 << k_bits), 2))
    a_buf = [0.0j] * n_ord
    b_buf = [0.0j] * n_ord

    def _mark_set(buf: list, val: int) -> list:
        buf[dlog_pm[val]] += 1.0 + 0.0j
        return buf

    vec_a = reduce(_mark_set, u_box, a_buf)
    vec_b = reduce(_mark_set, v_box, b_buf)
    a_hat = radix2_fft(vec_a)
    b_hat = radix2_fft(vec_b)
    box_pairs = tuple(product(u_box, v_box))
    box_ind = reduce(lambda buf, uv: _mark_set(buf, (uv[0] * uv[1]) & mask_b), box_pairs, [0.0j] * n_ord)
    box_hat = radix2_fft(box_ind)
    max_conv_err = max(abs(box_hat[u] - a_hat[u] * b_hat[u]) for u in range(n_ord))

    delta_box_top = sum((e_hat[u] * box_hat[u].conjugate()).real for u in odd_us) * inv_n
    box_main = (float(len(box_pairs)) / float(half_b)) * s2_odd
    box_top_sq = sum(abs(box_hat[u]) ** 2 for u in odd_us)
    cs_box_l2 = math.sqrt(e_top_sq * box_top_sq) * inv_n
    e_linf_top = max((abs(e_hat[u]) for u in odd_us), default=0.0)
    a_l2_sq = sum(abs(a_hat[u]) ** 2 for u in odd_us)
    b_l2_sq = sum(abs(b_hat[u]) ** 2 for u in odd_us)
    a_l4 = sum(abs(a_hat[u]) ** 4 for u in odd_us) ** 0.25
    b_l4 = sum(abs(b_hat[u]) ** 4 for u in odd_us) ** 0.25
    type2_linf_l2_l2 = e_linf_top * math.sqrt(a_l2_sq * b_l2_sq) * inv_n
    type2_l2_l4_l4 = math.sqrt(e_top_sq) * a_l4 * b_l4 * inv_n

    # Type-I vs Type-II split on I_k by largest odd prime divisor <= 2^(floor(k/2)).
    u_thresh = 1 << (k_bits // 2)
    primes_up = tuple(u for u in range(3, u_thresh + 1, 2) if is_odd_prime(u))

    def _is_type2(r_val: int) -> int:
        return 1 if any((r_val % pr) == 0 for pr in primes_up) else 0

    type2_cnt = sum(map(_is_type2, i_win))

    return {
        "b_len": b_len,
        "k_bits": k_bits,
        "n_k": n_k,
        "a_val": a_val,
        "c_val": c_val,
        "c_b": c_b,
        "top_id_err": top_id_err,
        "phase_fac_err": phase_fac_err,
        "mellin_top_err": mellin_top_err,
        "vdc_ineq_viols": vdc_ineq_viols,
        "max_conv_err": max_conv_err,
        "delta_top_phys": delta_top_phys,
        "main_ik": main_ik,
        "cs_top": cs_top,
        "s4_diff": s4_diff,
        "best_h": int(best_vdc["H"]),
        "vdc_best_usg_bd": float(best_vdc["vdc_usg_bd"]),
        "vdc_best_over_cs": float(best_vdc["vdc_usg_over_cs"]),
        "vdc_best_over_main": float(best_vdc["vdc_usg_over_main"]),
        "vdc_hmax_over_cs": float(vdc_rows[-1]["vdc_usg_over_cs"]),
        "vdc_hmax_over_main": float(vdc_rows[-1]["vdc_usg_over_main"]),
        "r_mod3_zero_mean": r_mod3_zero_mean,
        "r_mod3_nz_mean": r_mod3_nz_mean,
        "r_mod3_ratio": (r_mod3_zero_mean / r_mod3_nz_mean) if r_mod3_nz_mean > 0.0 else 0.0,
        "type1_cnt": n_k - type2_cnt,
        "type2_cnt": type2_cnt,
        "box_card": len(box_pairs),
        "box_main": box_main,
        "delta_box_top": delta_box_top,
        "cs_box_l2": cs_box_l2,
        "type2_linf_l2_l2": type2_linf_l2_l2,
        "type2_l2_l4_l4": type2_l2_l4_l4,
        "type2_l4_over_cs_box": (type2_l2_l4_l4 / cs_box_l2) if cs_box_l2 > 0.0 else 0.0,
        "type2_l4_over_box_main": (type2_l2_l4_l4 / box_main) if box_main > 0.0 else 0.0,
        "type2_linf_over_box_main": (type2_linf_l2_l2 / box_main) if box_main > 0.0 else 0.0,
    }

def vanderput_kl_transport_profile(
    b_len: int,
    k_bits: int,
    a_val: int = 3,
    c_val: int = 1,
    p_val: Optional[float] = None,
) -> Dict[str, object]:
    """Audit physical-space 2-adic van der Put Haar Parseval, KL chain rule, & Wasserstein-1 transport."""
    if b_len < 4 or k_bits < 1 or k_bits >= b_len or a_val < 3 or (a_val & 1) == 0 or c_val == 0 or (c_val & 1) == 0:
        raise ValueError("vanderput_kl_transport_profile requires b_len>=4, 1<=k_bits<b_len, odd a>=3, nonzero odd c")
    p_use = (LOG2_DIV_LOG3 if a_val == 3 else LOG2_DIV_LOG5) if p_val is None else float(p_val)
    q0_use = 1.0 - p_use

    def _phys_step(prev_nu: Tuple[float, ...], _b: int) -> Tuple[float, ...]:
        half = len(prev_nu)
        mod = 2 * half
        mask = mod - 1

        def _val_x(x_val: int) -> float:
            if (x_val & 1) == 0:
                return q0_use * prev_nu[x_val >> 1]
            return p_use * prev_nu[((a_val * x_val + c_val) & mask) >> 1]

        return tuple(map(_val_x, range(mod)))

    nu_b = reduce(_phys_step, range(b_len), (1.0,))
    mod_b = 1 << b_len
    inv_mod = 1.0 / float(mod_b)
    mass_err = abs(sum(nu_b) - 1.0)

    mu_b = exact_mu_table_ac(b_len, p_val=p_use, a_val=a_val, c_val=c_val)
    fft_nu = radix2_fft(tuple(complex(v, 0.0) for v in nu_b))
    fft_err = max(abs(fft_nu[r] - mu_b[r]) for r in range(mod_b))

    # Build dyadic ball levels S_B .. S_0 by bottom-up folding.
    def _fold_up(acc: Tuple[Tuple[float, ...], ...], _step: int) -> Tuple[Tuple[float, ...], ...]:
        top = acc[-1]
        half = len(top) >> 1
        coarse = tuple(top[u] + top[u + half] for u in range(half))
        return acc + (coarse,)

    levels_rev = reduce(_fold_up, range(b_len), (nu_b,))
    levels = tuple(reversed(levels_rev))

    def _flow_viol_lvl(n_idx: int) -> int:
        target = 1.0 / float(1 << n_idx)
        return 1 if abs(sum(val - target for val in levels[n_idx])) > 1e-11 else 0

    flow_viols = sum(map(_flow_viol_lvl, range(b_len + 1)))

    def _haar_level(n_idx: int) -> Tuple[float, float]:
        finer = levels[n_idx + 1]
        half = len(finer) >> 1
        h_sq = sum((finer[u] - finer[u + half]) ** 2 for u in range(half))

        def _kl_term(u_idx: int) -> float:
            p0 = finer[u_idx]
            p1 = finer[u_idx + half]
            tot = p0 + p1
            if tot <= 0.0:
                return 0.0
            t0 = (p0 * math.log2((2.0 * p0) / tot)) if p0 > 0.0 else 0.0
            t1 = (p1 * math.log2((2.0 * p1) / tot)) if p1 > 0.0 else 0.0
            return t0 + t1

        return (float(1 << n_idx) * h_sq, sum(map(_kl_term, range(half))))

    haar_kl_rows = tuple(map(_haar_level, range(b_len)))
    chi2_direct = float(mod_b) * sum((x - inv_mod) ** 2 for x in nu_b)
    chi2_haar = sum(row[0] for row in haar_kl_rows)
    haar_parseval_err = abs(chi2_direct - chi2_haar)

    kl_direct = sum(x * math.log2(float(mod_b) * x) for x in nu_b if x > 0.0)
    kl_chain = sum(row[1] for row in haar_kl_rows)
    kl_chain_err = abs(kl_direct - kl_chain)

    tv_dist = 0.5 * sum(abs(x - inv_mod) for x in nu_b)
    pinsker_tv = math.sqrt(0.5 * math.log(2.0) * max(0.0, kl_direct))
    pinsker_viol = 1 if tv_dist > (pinsker_tv + 1e-11) else 0

    def _w1_level_term(n_idx: int) -> float:
        target = 1.0 / float(1 << n_idx)
        return (2.0 ** (-(n_idx + 1))) * sum(abs(v - target) for v in levels[n_idx])

    w1_2adic = sum(map(_w1_level_term, range(1, b_len))) + inv_mod * sum(abs(x - inv_mod) for x in nu_b)

    cdf_nu = tuple(accumulate(nu_b))
    cdf_diffs = tuple(abs(cdf_nu[idx] - (float(idx + 1) * inv_mod)) for idx in range(mod_b))
    w1_arch = inv_mod * sum(cdf_diffs)
    star_disc = max(cdf_diffs, default=0.0)
    star_disc_over_box = star_disc * float(1 << k_bits)

    box_width = 1 << (b_len - k_bits)
    num_boxes = 1 << k_bits
    box_masses = tuple(sum(nu_b[j * box_width : (j + 1) * box_width]) for j in range(num_boxes))
    box_plus = box_masses[0]
    box_minus = box_masses[-1]
    max_box_ratio = max(box_masses) * float(num_boxes)
    min_box_ratio = min(box_masses) * float(num_boxes)

    return {
        "b_len": b_len,
        "k_bits": k_bits,
        "a_val": a_val,
        "c_val": c_val,
        "mass_err": mass_err,
        "fft_err": fft_err,
        "flow_viols": flow_viols,
        "haar_parseval_err": haar_parseval_err,
        "kl_chain_err": kl_chain_err,
        "pinsker_viol": pinsker_viol,
        "chi2_direct": chi2_direct,
        "kl_direct": kl_direct,
        "tv_dist": tv_dist,
        "pinsker_tv": pinsker_tv,
        "w1_2adic": w1_2adic,
        "w1_arch": w1_arch,
        "star_disc": star_disc,
        "star_disc_over_box": star_disc_over_box,
        "box_plus_scaled": box_plus * float(num_boxes),
        "box_minus_scaled": box_minus * float(num_boxes),
        "max_box_ratio": max_box_ratio,
        "min_box_ratio": min_box_ratio,
    }

@dataclass(frozen=True)
class HarmonicBarrierAnalyzer(BaseDomainAnalyzer):
    """Immutable OOP facade over unwrapping halo, Postnikov, van der Corput, & van der Put barriers."""

    @property
    def domain_name(self) -> str:
        return "harmonic_barriers"

    is_exact_cramer_hit = staticmethod(is_exact_cramer_hit)
    build_rational_unwrapping_halo = staticmethod(build_rational_unwrapping_halo)
    off_halo_moment_profile = staticmethod(off_halo_moment_profile)
    signed_mellin_halo_bulk_split = staticmethod(signed_mellin_halo_bulk_split)
    postnikov_two_adic_log_block = staticmethod(postnikov_two_adic_log_block)
    postnikov_block_cancellation_ladder = staticmethod(postnikov_block_cancellation_ladder)
    inter_shell_signed_mellin_and_linear_arc = staticmethod(inter_shell_signed_mellin_and_linear_arc)
    vdc_vaughan_top_shell_profile = staticmethod(vdc_vaughan_top_shell_profile)
    vanderput_kl_transport_profile = staticmethod(vanderput_kl_transport_profile)

__all__ = [
    "HarmonicBarrierAnalyzer",
    "build_rational_unwrapping_halo",
    "inter_shell_signed_mellin_and_linear_arc",
    "is_exact_cramer_hit",
    "off_halo_moment_profile",
    "postnikov_block_cancellation_ladder",
    "postnikov_two_adic_log_block",
    "signed_mellin_halo_bulk_split",
    "vanderput_kl_transport_profile",
    "vdc_vaughan_top_shell_profile",
]

# APAF Bioinformatics | harmonic_barriers.py | Approved | 2026-12-19
