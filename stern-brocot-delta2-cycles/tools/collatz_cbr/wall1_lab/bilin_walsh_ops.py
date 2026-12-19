"""Reusable D-step bilinear unrolling, pure-MSB Walsh-Hadamard, & X_t shadow-preimage ops."""

from __future__ import annotations

from dataclasses import dataclass

import cmath
from fractions import Fraction
from functools import reduce
from itertools import chain
import math
from typing import Dict, Optional, Sequence, Tuple

from .fourier_2adic import dlog_g5_shell, exact_mu_table_ac, radix2_fft
from .grid2d import (
    CRAMER_TILT,
    LOG2_DIV_LOG3,
    LOG2_DIV_LOG5,
    word_c_from_mask,
)
from .spectral_operators import power_iteration_sigma

from .math_primitives import (
    fwht_radix2,
    mellin_top_cs as _mellin_top_cs,
)


_P_TILT = CRAMER_TILT.p




def _mark_complex_slot(buf: list, idx: int) -> list:
    buf[idx] += 1.0 + 0.0j
    return buf




def dstep_bilinear_top_shell_profile(
    b_len: int,
    k_bits: int,
    d_steps: int,
    a_val: int = 3,
    c_val: int = 1,
    p_val: Optional[float] = None,
) -> Dict[str, object]:
    """Unroll `#593` top-conductor `X_B(I_k)` by `D` transfer steps into an odd-phase bilinear kernel."""
    if b_len < 6 or d_steps < 1 or d_steps > b_len - 2 or k_bits < 2 or k_bits >= b_len:
        raise ValueError("dstep_bilinear_top_shell_profile requires 2<=k_bits<b_len and 1<=d_steps<=b_len-2")
    if a_val < 3 or (a_val & 1) == 0 or c_val == 0 or (c_val & 1) == 0:
        raise ValueError("dstep_bilinear_top_shell_profile requires odd a>=3 and odd c")

    p_use = (LOG2_DIV_LOG3 if a_val == 3 else LOG2_DIV_LOG5) if p_val is None else float(p_val)
    q0_use = 1.0 - p_use
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    half_b = 1 << (b_len - 1)
    mask_prev = half_b - 1
    base_len = (b_len - 1) - d_steps
    mask_base = (1 << base_len) - 1
    inv_a = pow(a_val, -1, mod_b)
    two_pi_b = 2j * math.pi / float(mod_b)

    mu_cur = exact_mu_table_ac(b_len, p_use, a_val, c_val)
    mu_prev = exact_mu_table_ac(b_len - 1, p_use, a_val, c_val)
    mu_base = exact_mu_table_ac(base_len, p_use, a_val, c_val)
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
    top_id_err = abs(delta_top_phys - (2.0 * p_use * q0_use * x_sum.real))

    s2_odd = sum(abs(mu_cur[r]) ** 2 for r in range(1, mod_b, 2))
    main_ik = (float(n_k) / float(half_b)) * s2_odd
    cs_top = _mellin_top_cs(mu_cur, i_win, b_len)

    # Unroll D steps of mu_{B-1} into (alpha_w, m_w, shift_w mod 2^B) and inv_a^{m_w} mod 2^B.
    inv_a_pows = tuple(pow(inv_a, m_i, mod_b) for m_i in range(d_steps + 3))
    n_words = 1 << d_steps

    def _word_info(w_mask: int) -> Tuple[float, int, int]:
        def _step(acc: Tuple[float, int, int], j_idx: int) -> Tuple[float, int, int]:
            alp, m_cnt, shf = acc
            if ((w_mask >> j_idx) & 1) == 0:
                return (alp * q0_use, m_cnt, shf)
            nxt_shf = (shf + ((1 << (j_idx + 1)) * inv_a_pows[m_cnt + 1])) & mask_b
            return (alp * p_use, m_cnt + 1, nxt_shf)

        return reduce(_step, range(d_steps), (1.0, 0, 0))

    words = tuple(map(_word_info, range(n_words)))
    sqrt_alphas = tuple(math.sqrt(w[0]) for w in words)

    def _eval_row(w_idx: int) -> Tuple[Tuple[complex, ...], Tuple[complex, ...], Tuple[int, ...], int, int]:
        alp_w, m_w, sh_w = words[w_idx]
        ia_left = inv_a_pows[m_w]

        def _eval_col(wp_idx: int) -> Tuple[complex, complex, int, int]:
            alp_wp, m_wp, sh_wp = words[wp_idx]
            phi = (inv_a - sh_w + inv_a * sh_wp) & mask_b
            odd_v = 1 if (phi & 1) == 0 else 0
            ia_right = inv_a_pows[m_wp + 1]
            c_phi = c_val * phi
            k_val = sum(
                cmath.exp(two_pi_b * float((c_phi * r_val) & mask_b))
                * mu_base[(ia_left * r_val) & mask_base]
                * mu_base[(ia_right * r_val) & mask_base].conjugate()
                for r_val in i_win
            )
            w_val = (sqrt_alphas[w_idx] * sqrt_alphas[wp_idx]) * k_val
            return k_val, w_val, phi, odd_v

        cols = tuple(map(_eval_col, range(n_words)))
        k_row = tuple(col[0] for col in cols)
        w_row = tuple(col[1] for col in cols)
        phis = tuple(col[2] for col in cols)
        odd_viols = sum(col[3] for col in cols)
        is_diag_row = 0  # tracked below via pair indices
        return k_row, w_row, phis, odd_viols, is_diag_row

    rows_data = tuple(map(_eval_row, range(n_words)))
    k_mat = tuple(row[0] for row in rows_data)
    w_mat = tuple(row[1] for row in rows_data)
    all_phis = tuple(chain.from_iterable(row[2] for row in rows_data))
    odd_phase_viols = sum(row[3] for row in rows_data)

    def _pair_contrib(w_idx: int) -> Tuple[complex, float, complex, float, complex, float]:
        alp_w, m_w, _ = words[w_idx]

        def _col_contrib(wp_idx: int) -> Tuple[complex, float, complex, float, complex, float]:
            alp_wp, m_wp, _ = words[wp_idx]
            term = (alp_w * alp_wp) * k_mat[w_idx][wp_idx]
            aterm = abs(term)
            if m_w == (m_wp + 1):
                return term, aterm, term, aterm, 0.0j, 0.0
            return term, aterm, 0.0j, 0.0, term, aterm

        cols = tuple(map(_col_contrib, range(n_words)))
        return (
            sum(c[0] for c in cols),
            sum(c[1] for c in cols),
            sum(c[2] for c in cols),
            sum(c[3] for c in cols),
            sum(c[4] for c in cols),
            sum(c[5] for c in cols),
        )

    pair_sums = tuple(map(_pair_contrib, range(n_words)))
    x_recon = sum(p[0] for p in pair_sums)
    bilin_id_err = abs(x_recon - x_sum)
    total_abs_k = sum(p[1] for p in pair_sums)
    diag_sum = sum(p[2] for p in pair_sums)
    diag_abs_sum = sum(p[3] for p in pair_sums)
    offdiag_sum = sum(p[4] for p in pair_sums)
    offdiag_abs_sum = sum(p[5] for p in pair_sums)

    scale = 2.0 * p_use * q0_use
    tri_bd = scale * total_abs_k
    k_op_norm = power_iteration_sigma(k_mat, n_iters=40)
    w_op_norm = power_iteration_sigma(w_mat, n_iters=40)
    alpha_l2_sq = sum(w[0] ** 2 for w in words)
    op_bd = scale * alpha_l2_sq * k_op_norm
    w_op_bd = scale * w_op_norm

    def _count_phi(acc: Dict[int, int], phi_val: int) -> Dict[int, int]:
        acc[phi_val] = acc.get(phi_val, 0) + 1
        return acc

    phi_counts = reduce(_count_phi, all_phis, {})
    distinct_phi_ratio = float(len(phi_counts)) / float(len(all_phis))
    max_phi_mult = max(phi_counts.values()) if phi_counts else 0

    return {
        "b_len": b_len,
        "k_bits": k_bits,
        "d_steps": d_steps,
        "a_val": a_val,
        "c_val": c_val,
        "n_k": n_k,
        "n_words": n_words,
        "top_id_err": top_id_err,
        "bilin_id_err": bilin_id_err,
        "odd_phase_viols": odd_phase_viols,
        "delta_top_phys": delta_top_phys,
        "main_ik": main_ik,
        "cs_top": cs_top,
        "tri_bd": tri_bd,
        "op_bd": op_bd,
        "w_op_bd": w_op_bd,
        "tri_over_main": (tri_bd / main_ik) if main_ik > 0.0 else 0.0,
        "op_over_main": (op_bd / main_ik) if main_ik > 0.0 else 0.0,
        "w_op_over_main": (w_op_bd / main_ik) if main_ik > 0.0 else 0.0,
        "w_op_over_cs": (w_op_bd / cs_top) if cs_top > 0.0 else 0.0,
        "diag_over_total": (abs(diag_sum) / max(abs(x_sum), 1e-15)),
        "diag_cxl": (abs(diag_sum) / max(diag_abs_sum, 1e-15)),
        "offdiag_cxl": (abs(offdiag_sum) / max(offdiag_abs_sum, 1e-15)),
        "distinct_phi_ratio": distinct_phi_ratio,
        "max_phi_mult": max_phi_mult,
    }


def _build_cramer_phys(b_len: int, a_val: int, c_val: int, p_val: float) -> Tuple[float, ...]:
    """Build Cramér physical distribution on `Z/2^B Z` loop-free."""
    q0_val = 1.0 - p_val

    def _step(prev_nu: Tuple[float, ...], _idx: int) -> Tuple[float, ...]:
        mod = 2 * len(prev_nu)
        mask = mod - 1

        def _val_x(x_val: int) -> float:
            if (x_val & 1) == 0:
                return q0_val * prev_nu[x_val >> 1]
            return p_val * prev_nu[((a_val * x_val + c_val) & mask) >> 1]

        return tuple(map(_val_x, range(mod)))

    return reduce(_step, range(b_len), (1.0,))


def _strict_ballot_word_tuples(t_len: int, a_val: int) -> Tuple[Tuple[int, int, int], ...]:
    """Enumerate all length-`t_len` strict-ballot words as `(mask, ones, word_c)` loop-free."""
    if t_len <= 0:
        return ((0, 0, 0),)
    pow_a = tuple(a_val ** m for m in range(t_len + 2))

    def _step(cur: Tuple[Tuple[int, int, int], ...], t_idx: int) -> Tuple[Tuple[int, int, int], ...]:
        pow2_t = 1 << t_idx
        pow2_next = pow2_t << 1

        def _expand(st: Tuple[int, int, int]) -> Tuple[Tuple[int, int, int], ...]:
            mask, ones, c_val = st
            b0 = ((mask, ones, c_val),) if pow_a[ones] > pow2_next else ()
            b1 = ((mask | pow2_t, ones + 1, a_val * c_val + pow2_t),) if pow_a[ones + 1] > pow2_next else ()
            return b0 + b1

        return tuple(chain.from_iterable(map(_expand, cur)))

    return reduce(_step, range(t_len), ((0, 0, 0),))


def _build_ballot_phys(
    b_len: int,
    a_val: int,
    c_val: int,
) -> Tuple[Tuple[float, ...], int, int]:
    """Build exact strict-ballot distribution on `Z/2^B Z` with `0^B` excised (`0` loops)."""
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    words = _strict_ballot_word_tuples(b_len, a_val)
    n_bal = len(words)
    wt = 1.0 / float(n_bal) if n_bal > 0 else 0.0

    def _add_word(acc: Tuple[list, int], triple: Tuple[int, int, int]) -> Tuple[list, int]:
        buf, v_cnt = acc
        mask, m_cnt, c_word = triple
        x0 = (-c_val * pow(a_val, -m_cnt, mod_b) * c_word) & mask_b

        def _trace_bit(st: Tuple[int, int], t_idx: int) -> Tuple[int, int]:
            cur_x, rec = st
            bit = cur_x & 1
            nxt_x = (cur_x >> 1) if bit == 0 else (((a_val * cur_x + c_val) & mask_b) >> 1)
            return (nxt_x, rec | (bit << t_idx))

        _, rec_mask = reduce(_trace_bit, range(b_len), (x0, 0))
        buf[x0] += wt
        return (buf, v_cnt + (0 if rec_mask == mask else 1))

    counts, bal_word_viols = reduce(_add_word, words, ([0.0] * mod_b, 0))
    return tuple(counts), n_bal, bal_word_viols


def _walsh_msb_metrics(
    nu_dist: Tuple[float, ...],
    b_len: int,
    k_bits: int,
) -> Dict[str, float]:
    """Evaluate exact pure-MSB Walsh-Hadamard reconstruction, Parseval `chi2`, & box metrics."""
    n_boxes = 1 << k_bits
    shift = b_len - k_bits
    wh_full = fwht_radix2(nu_dist)
    wh_msb = tuple(wh_full[u << shift] for u in range(n_boxes))

    def _box_mass(j_box: int) -> float:
        return sum(nu_dist[x] for x in range(j_box << shift, (j_box + 1) << shift))

    boxes = tuple(map(_box_mass, range(n_boxes)))
    box0_wh = sum(wh_msb) / float(n_boxes)
    ind_err = abs(boxes[0] - box0_wh)
    chi2_msb = float(n_boxes) * sum(val * val for val in boxes) - 1.0
    wh_nz = wh_msb[1:]
    wh_l2_nz = sum(val * val for val in wh_nz)
    parseval_err = abs(chi2_msb - wh_l2_nz)
    wh_l1_nz = sum(abs(val) for val in wh_nz)
    wh_signed_nz = sum(wh_nz)
    wh_max_nz = max((abs(val) for val in wh_nz), default=0.0)
    wh_cxl_ratio = abs(wh_signed_nz) / max(wh_l1_nz, 1e-15)
    ratios = tuple(float(n_boxes) * val for val in boxes)
    int_ratios = ratios[1 : n_boxes - 1] if n_boxes >= 4 else ratios
    return {
        "ind_err": ind_err,
        "parseval_err": parseval_err,
        "chi2_msb": chi2_msb,
        "wh_max_nz": wh_max_nz,
        "wh_l1_nz": wh_l1_nz,
        "wh_signed_nz": wh_signed_nz,
        "wh_cxl_ratio": wh_cxl_ratio,
        "box0_ratio": ratios[0],
        "boxlast_ratio": ratios[-1],
        "max_int_box_ratio": max(int_ratios),
        "box_l1_linf_bd": 1.0 + wh_l1_nz,
    }


def msb_walsh_hadamard_ballot_profile(
    b_len: int,
    k_bits: int,
    a_val: int = 3,
    c_val: int = 1,
    p_val: Optional[float] = None,
    include_ballot: bool = True,
) -> Dict[str, object]:
    """Audit pure-MSB Walsh-Hadamard discrepancy & `DE-0187` reflection on Cramér + `C_B`."""
    if b_len < 5 or k_bits < 2 or k_bits >= b_len or a_val < 3 or (a_val & 1) == 0:
        raise ValueError("msb_walsh_hadamard_ballot_profile requires b_len>=5, 2<=k_bits<b_len, odd a>=3")
    p_use = (LOG2_DIV_LOG3 if a_val == 3 else LOG2_DIV_LOG5) if p_val is None else float(p_val)
    mod_b = 1 << b_len
    mask_b = mod_b - 1

    nu_cram_pos = _build_cramer_phys(b_len, a_val, abs(c_val), p_use)
    nu_cram_neg = _build_cramer_phys(b_len, a_val, -abs(c_val), p_use)
    cram_refl_err = max(abs(nu_cram_pos[x] - nu_cram_neg[(-x) & mask_b]) for x in range(mod_b))
    nu_cram = nu_cram_pos if c_val > 0 else nu_cram_neg
    cm = _walsh_msb_metrics(nu_cram, b_len, k_bits)
    cm_neg = _walsh_msb_metrics(nu_cram_neg if c_val > 0 else nu_cram_pos, b_len, k_bits)

    mu_arch = exact_mu_table_ac(b_len, p_use, a_val, c_val)
    arch_max_nz = max(abs(mu_arch[r]) for r in range(1, mod_b))

    if include_ballot:
        nu_bal_pos, n_bal, bv_pos = _build_ballot_phys(b_len, a_val, abs(c_val))
        nu_bal_neg, _, bv_neg = _build_ballot_phys(b_len, a_val, -abs(c_val))
        bal_refl_err = max(abs(nu_bal_pos[x] - nu_bal_neg[(-x) & mask_b]) for x in range(mod_b))
        nu_bal = nu_bal_pos if c_val > 0 else nu_bal_neg
        bm = _walsh_msb_metrics(nu_bal, b_len, k_bits)
        bm_neg = _walsh_msb_metrics(nu_bal_neg if c_val > 0 else nu_bal_pos, b_len, k_bits)
        bal_word_viols = bv_pos + bv_neg
    else:
        n_bal = 0
        bal_word_viols = 0
        bal_refl_err = 0.0
        bm = cm
        bm_neg = cm_neg

    return {
        "b_len": b_len,
        "k_bits": k_bits,
        "a_val": a_val,
        "c_val": c_val,
        "n_bal": n_bal,
        "bal_word_viols": bal_word_viols,
        "cram_refl_err": cram_refl_err,
        "bal_refl_err": bal_refl_err,
        "cram_ind_err": cm["ind_err"],
        "cram_parseval_err": cm["parseval_err"],
        "cram_chi2_msb": cm["chi2_msb"],
        "cram_wh_max_nz": cm["wh_max_nz"],
        "cram_wh_l1_nz": cm["wh_l1_nz"],
        "cram_wh_cxl_ratio": cm["wh_cxl_ratio"],
        "cram_box0": cm["box0_ratio"],
        "cram_boxlast_neg": cm_neg["boxlast_ratio"],
        "cram_max_int": cm["max_int_box_ratio"],
        "arch_max_nz": arch_max_nz,
        "bal_ind_err": bm["ind_err"],
        "bal_parseval_err": bm["parseval_err"],
        "bal_chi2_msb": bm["chi2_msb"],
        "bal_wh_max_nz": bm["wh_max_nz"],
        "bal_wh_l1_nz": bm["wh_l1_nz"],
        "bal_wh_cxl_ratio": bm["wh_cxl_ratio"],
        "bal_box0": bm["box0_ratio"],
        "bal_boxlast_neg": bm_neg["boxlast_ratio"],
        "bal_max_int": bm["max_int_box_ratio"],
    }


def _word_c_a(mask: int, t_len: int, a_val: int) -> int:
    """Return exact `C_t(mask)` for multiplier `a_val` loop-free."""
    if a_val == 3:
        return word_c_from_mask(t_len, mask)[1]
    return reduce(
        lambda wc, t_idx: (a_val * wc + (1 << t_idx)) if ((mask >> t_idx) & 1) else wc,
        range(t_len),
        0,
    )


def _shadow_preimage(
    mask: int,
    t_len: int,
    m_cnt: int,
    a_val: int,
    c_val: int,
) -> Tuple[int, int, int]:
    """Return `(r_t, X_t^(c), div_rem)` for word `mask` of length `t_len` with `m_cnt` ones."""
    c_word = _word_c_a(mask, t_len, a_val)
    if m_cnt == 0:
        return 0, 0, 0
    a_pow = a_val ** m_cnt
    r_t = (c_val * pow(2, -t_len, a_pow) * c_word) % a_pow
    num = (r_t << t_len) - (c_val * c_word)
    div_rem = num % a_pow
    return r_t, num // a_pow, div_rem


def _is_strict_ballot_trace(
    x_val: int,
    l_len: int,
    a_val: int,
    c_val: int,
) -> Optional[Tuple[int, Tuple[int, ...]]]:
    """Trace `x_val` for `l_len` steps, returning `(max_syr_v2, states)` if strict ballot holds."""

    def _step(
        acc: Tuple[int, int, int, bool, int, Tuple[int, ...]],
        _t: int,
    ) -> Tuple[int, int, int, bool, int, Tuple[int, ...]]:
        cur_x, pow2, powa, ok, max_v2, sts = acc
        if not ok:
            return acc
        if (cur_x & 1) == 0:
            nxt_x = cur_x >> 1
            nxt_a = powa
            step_v2 = max_v2
        else:
            raw = a_val * cur_x + c_val
            v2_cur = ((raw & -raw).bit_length() - 1) if raw != 0 else max_v2
            nxt_x = raw >> 1
            nxt_a = powa * a_val
            step_v2 = max(max_v2, v2_cur)
        nxt_2 = pow2 << 1
        return (nxt_x, nxt_2, nxt_a, nxt_2 < nxt_a, step_v2, sts + (nxt_x,))

    _, _, _, ok, max_v2, states = reduce(_step, range(l_len), (x_val, 1, 1, True, 0, (x_val,)))
    return (max_v2, states) if ok else None


def _ghost_escape_check(a_val: int, c_val: int) -> Tuple[int, float, int]:
    """Verify non-integer rational periodic Foil 3 ghosts suffer `+2^t` jumps and escape their shell."""
    # Supercritical periodic seeds (period_len, mask, max_B_check): (5, 0b10110, ...), etc.
    if a_val == 3:
        specs = ((5, 0b01011), (7, 0b0101101), (8, 0b10101011), (10, 0b0110101101))
    else:
        specs = ((5, 0b01001), (7, 0b0101001))

    def _check_spec(spec: Tuple[int, int]) -> Tuple[int, float]:
        p_len, p_mask = spec
        m_cyc = bin(p_mask).count("1")
        denom = (1 << p_len) - (a_val ** m_cyc)
        if denom <= 0:
            return (1, 0.0)
        c_cyc = _word_c_a(p_mask, p_len, a_val)
        x_gh = Fraction(c_val * c_cyc, denom)
        if x_gh <= 0 or x_gh.denominator == 1:
            return (0, 0.0)
        b_gh = max(2, int(x_gh).bit_length() - 1)
        lo_gh = 1 << b_gh
        hi_gh = 1 << (b_gh + 1)
        t_start = b_gh + 2
        t_end = t_start + (4 * p_len)

        def _pre_t(t_val: int) -> Tuple[int, int]:
            reps = (t_val + p_len - 1) // p_len
            full_mask = reduce(lambda acc, r: acc | (p_mask << (r * p_len)), range(reps), 0)
            mask_t = full_mask & ((1 << t_val) - 1)
            m_t = bin(mask_t).count("1")
            _, x_t, rem_t = _shadow_preimage(mask_t, t_val, m_t, a_val, c_val)
            return x_t, rem_t

        xs = tuple(map(_pre_t, range(t_start, t_end + 1)))
        div_bad = sum(row[1] for row in xs)
        x_vals = tuple(row[0] for row in xs)
        jumps = sum(1 for idx in range(len(x_vals) - 1) if x_vals[idx + 1] != x_vals[idx])
        jump_frac = float(jumps) / float(max(1, len(x_vals) - 1))
        escaped = 1 if (x_vals[-1] < lo_gh or x_vals[-1] >= hi_gh) else 0
        viol = 1 if (div_bad != 0 or jumps == 0 or escaped == 0) else 0
        return (viol, jump_frac)

    checked = tuple(filter(lambda row: row[1] > 0.0 or row[0] > 0, map(_check_spec, specs)))
    viols = sum(row[0] for row in checked)
    avg_jump = (sum(row[1] for row in checked) / float(len(checked))) if checked else 0.0
    return viols, avg_jump, len(checked)


def shadow_preimage_stationarity_profile(
    b_len: int,
    l_horizon: int,
    a_val: int = 3,
    c_val: int = 1,
    max_tree_l: int = 12,
) -> Dict[str, object]:
    """Certify exact `X_t^(c)` Wall 1 equivalence, reflection, `+2^t` ejection, & Foil 3 ghost escape."""
    if b_len < 4 or l_horizon < b_len + 2 or a_val < 3 or (a_val & 1) == 0 or c_val == 0 or (c_val & 1) == 0:
        raise ValueError("shadow_preimage_stationarity_profile requires b_len>=4, l_horizon>=b_len+2, odd a>=3, odd c")

    lo_seed = 1 << b_len
    hi_seed = 1 << (b_len + 1)
    lo_odd = lo_seed + 1

    def _trace_surv(x0: int) -> Optional[Tuple[int, int, int]]:
        tr = _is_strict_ballot_trace(x0, l_horizon, a_val, c_val)
        if tr is None:
            return None
        max_v2, states = tr

        def _step_st(acc: Tuple[int, int, int, int], t_idx: int) -> Tuple[int, int, int, int]:
            m_cur, wc_cur, st_v, dv_v = acc
            bit = states[t_idx] & 1
            nxt_m = m_cur + bit
            nxt_wc = a_val * wc_cur + (1 << t_idx) if bit == 1 else wc_cur
            t1 = t_idx + 1
            if t1 >= b_len + 2 and nxt_m >= 1:
                a_m = a_val ** nxt_m
                r_dir = (c_val * pow(2, -t1, a_m) * nxt_wc) % a_m
                num = (r_dir << t1) - (c_val * nxt_wc)
                dv_add = 0 if (num % a_m) == 0 else 1
                x_dir = num // a_m
                st_add = 0 if (abs(c_val) != 1 or x_dir == x0) else 1
            else:
                dv_add = 0
                st_add = 0
            return (nxt_m, nxt_wc, st_v + st_add, dv_v + dv_add)

        _, _, st_viols, dv_viols = reduce(_step_st, range(l_horizon), (0, 0, 0, 0))
        return (st_viols, dv_viols, max_v2)

    surv_rows = tuple(filter(None, map(_trace_surv, range(lo_odd, hi_seed, 2))))
    survivor_count = len(surv_rows)
    stat_viols = sum(r[0] for r in surv_rows)
    div_viols = sum(r[1] for r in surv_rows)
    max_syr_v2 = max((r[2] for r in surv_rows), default=0)

    # Exact tree checks on C_{tree_l}: converse Wall 1 equivalence, reflection, +2^t ejection, min X_L > 0.
    tree_l = max(b_len + 2, min(max_tree_l, l_horizon)) if max_tree_l >= b_len + 2 else max_tree_l
    words_t = _strict_ballot_word_tuples(tree_l, a_val)
    n_words = len(words_t)
    two_t = 1 << tree_l
    pow2_next = two_t << 1

    def _eval_word(triple: Tuple[int, int, int]) -> Tuple[int, int, int, int, int, int]:
        mask, m_cnt, _c_word = triple
        r_pos, x_pos, rem_p = _shadow_preimage(mask, tree_l, m_cnt, a_val, c_val)
        _, x_neg, _ = _shadow_preimage(mask, tree_l, m_cnt, a_val, -c_val)
        refl_v = 1 if (abs(c_val) == 1 and (x_pos + x_neg) != two_t) else 0
        nz_r_v = 1 if (abs(c_val) == 1 and r_pos <= 0) else 0

        def _check_ext(bit: int) -> int:
            ext_m = m_cnt + bit
            if (a_val ** ext_m) <= pow2_next or abs(c_val) != 1:
                return 0
            ext_mask = mask | (bit << tree_l)
            _, x_ext, rem_ext = _shadow_preimage(ext_mask, tree_l + 1, ext_m, a_val, c_val)
            expected_jump = two_t if ((r_pos & 1) != bit) else 0
            return 1 if (rem_ext != 0 or (x_ext - x_pos) != expected_jump) else 0

        ej_v = _check_ext(0) + _check_ext(1)
        hit_shell = 1 if (lo_seed <= x_pos < hi_seed and (x_pos & 1) == 1) else 0
        return (x_pos, rem_p, refl_v, nz_r_v, ej_v, hit_shell)

    w_rows = tuple(map(_eval_word, words_t))
    div_viols += sum(1 for r in w_rows if r[1] != 0)
    refl_viols = sum(r[2] for r in w_rows)
    nz_r_viols = sum(r[3] for r in w_rows)
    eject_viols = sum(r[4] for r in w_rows)
    pos_xs = tuple(r[0] for r in w_rows if r[0] > 0)
    nonpos_count = n_words - len(pos_xs)
    min_pos_x = min(pos_xs) if pos_xs else 0
    min_pos_log2_over_l = (math.log2(float(min_pos_x)) / float(tree_l)) if min_pos_x > 0 else 0.0
    shell_hits_from_tree = sum(r[5] for r in w_rows)

    # Converse equivalence check against ballotWitnessFinset at horizon tree_l (when tree_l >= b_len + 2).
    if abs(c_val) == 1 and tree_l >= b_len + 2:
        dir_survs = tuple(
            x0 for x0 in range(lo_odd, hi_seed, 2) if _is_strict_ballot_trace(x0, tree_l, a_val, c_val) is not None
        )
        inv_xs = tuple(sorted(set(r[0] for r in w_rows if r[5] == 1)))
        equiv_viols = 0 if inv_xs == dir_survs else 1
    else:
        equiv_viols = 0

    ghost_viols, ghost_jump_frac, ghost_checked = _ghost_escape_check(a_val, c_val)

    return {
        "b_len": b_len,
        "l_horizon": l_horizon,
        "tree_l": tree_l,
        "a_val": a_val,
        "c_val": c_val,
        "survivor_count": survivor_count,
        "n_words": n_words,
        "stat_viols": stat_viols,
        "div_viols": div_viols,
        "equiv_viols": equiv_viols,
        "refl_viols": refl_viols,
        "nz_r_viols": nz_r_viols,
        "eject_viols": eject_viols,
        "ghost_escape_viols": ghost_viols,
        "ghost_checked": ghost_checked,
        "ghost_jump_frac": ghost_jump_frac,
        "max_syr_v2": max_syr_v2,
        "min_pos_x": min_pos_x,
        "min_pos_log2_over_l": min_pos_log2_over_l,
        "nonpos_count": nonpos_count,
        "shell_hits_from_tree": shell_hits_from_tree,
        "shell_hit_frac": float(shell_hits_from_tree) / float(max(1, n_words)),
    }


@dataclass(frozen=True)
class BilinWalshAnalyzer:
    """Immutable OOP facade over d-step bilinear, MSB Walsh-Hadamard, & shadow stationarity profiles."""

    fwht_radix2 = staticmethod(fwht_radix2)
    dstep_bilinear_top_shell_profile = staticmethod(dstep_bilinear_top_shell_profile)
    msb_walsh_hadamard_ballot_profile = staticmethod(msb_walsh_hadamard_ballot_profile)
    shadow_preimage_stationarity_profile = staticmethod(shadow_preimage_stationarity_profile)

__all__ = [
    "BilinWalshAnalyzer",
    "dstep_bilinear_top_shell_profile",
    "fwht_radix2",
    "msb_walsh_hadamard_ballot_profile",
    "shadow_preimage_stationarity_profile",
]


# APAF Bioinformatics | bilin_walsh_ops.py | Approved | 2026-12-19
