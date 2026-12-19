"""Reusable v_3-renormalisation peeling, dyadic Erdos-Turan discrepancy, & ballot repulsion ops."""

from __future__ import annotations

from dataclasses import dataclass

import cmath
from functools import reduce
from itertools import accumulate, chain, takewhile
import math
from typing import Dict, Optional, Sequence, Tuple

from .fourier_2adic import interval_fourier_coeff, radix2_fft
from .grid2d import (
    LOG2_DIV_LOG3,
    LOG2_DIV_LOG5,
    strict_ballot_word_counts,
    strict_ballot_words_exact,
    v2,
    v3,
)

from .math_primitives import (
    ballot_delta_vec as _ballot_delta_vec,
    delta_from_mu as _delta_from_mu,
    mu_step_ac as _mu_step_ac,
    mu_tower_ac as _mu_tower_ac,
)


_NORM_EPS = 1e-11


def _va_exact(n_val: int, a_val: int) -> int:
    """Return exact `a_val`-adic valuation `v_a(n_val)` for positive `n_val` loop-free."""
    if n_val <= 0:
        return 0
    if a_val == 3:
        return v3(n_val)
    lim = abs(n_val).bit_length() + 1
    return sum(
        1
        for _ in takewhile(
            lambda v: v > 0 and (v % a_val) == 0,
            accumulate(range(lim + 1), lambda acc, _x: acc // a_val, initial=abs(n_val)),
        )
    )








def _odd_r_phys_density(delta_b: Tuple[complex, ...]) -> Tuple[float, ...]:
    """Invert odd-`r` top-conductor spectrum `delta_B` to zero-mean physical density on `Z/2^B Z`."""
    mod_b = len(delta_b)
    spec_odd = tuple(delta_b[r] if (r & 1) else 0.0j for r in range(mod_b))
    inv_n = 1.0 / float(mod_b)
    return tuple(v.real * inv_n for v in radix2_fft(spec_odd))


def _window_norm_fluctuation(
    phys_vec: Tuple[float, ...],
    prefix_sums: Tuple[float, ...],
    x0: int,
    width: int,
    mod_b: int,
) -> float:
    """Compute `(2^B / W) * sum_{x in [x0, x0 + W) mod 2^B} phys_vec[x]` in O(1)."""
    start = x0 % mod_b
    end = start + width
    scale = float(mod_b) / float(width)
    if end <= mod_b:
        raw_sum = prefix_sums[end] - prefix_sums[start]
    else:
        raw_sum = (prefix_sums[mod_b] - prefix_sums[start]) + prefix_sums[end - mod_b]
    return raw_sum * scale






def _all_shifted_windows(
    phys_vec: Tuple[float, ...],
    width: int,
    mod_b: int,
) -> Tuple[Tuple[float, ...], Tuple[float, ...]]:
    """Return `(prefix_sums, all_windows)` of length `mod_b + 1` and `mod_b`."""
    prefix_sums = tuple(accumulate(phys_vec, initial=0.0))
    all_wins = tuple(
        _window_norm_fluctuation(phys_vec, prefix_sums, x0, width, mod_b) for x0 in range(mod_b)
    )
    return prefix_sums, all_wins


def _fourier_window_sum(
    delta_b: Tuple[complex, ...],
    odd_b: Tuple[int, ...],
    mod_b: int,
    x0: int,
    width: int,
) -> float:
    """Evaluate exact Fourier representation of `Delta_B^{phys}(x0; W)` via `interval_fourier_coeff`."""
    scale = float(mod_b) / float(width)
    val = sum(
        delta_b[r] * interval_fourier_coeff(mod_b, x0, width, r).conjugate() * scale
        for r in odd_b
    )
    return float(val.real)


def _bit_reverse_b(val: int, b_len: int) -> int:
    """Reverse lower `b_len` bits of `val` loop-free via reduce."""
    return reduce(lambda acc, i: (acc << 1) | ((val >> i) & 1), range(b_len), 0)


def v3_renorm_peeling_and_shifted_phys_profile(
    b_len: int,
    k_bits: int,
    a_val: int = 3,
    c_val: int = 1,
    p_val: Optional[float] = None,
    include_ballot: bool = False,
) -> Dict[str, object]:
    """Certify v_a(r)-stratified first-wrap peeling, self-similar renorm, & shifted phys windows."""
    if b_len < 6 or k_bits < 2 or k_bits >= b_len:
        raise ValueError("v3_renorm_peeling_and_shifted_phys_profile requires b_len>=6 and 2<=k_bits<b_len")
    if a_val < 3 or (a_val & 1) == 0 or c_val == 0 or (c_val & 1) == 0:
        raise ValueError("v3_renorm_peeling_and_shifted_phys_profile requires odd a>=3 and odd c")

    p_use = (LOG2_DIV_LOG3 if a_val == 3 else LOG2_DIV_LOG5) if p_val is None else float(p_val)
    q0_use = 1.0 - p_use
    levels = _mu_tower_ac(b_len, p_use, a_val, c_val)
    deltas = tuple(map(_delta_from_mu, levels))
    delta_b = deltas[b_len]

    levels_neg = _mu_tower_ac(b_len, p_use, a_val, -c_val)
    delta_neg = _delta_from_mu(levels_neg[b_len])

    mod_b = 1 << b_len
    mask_b = mod_b - 1
    odd_b = tuple(range(1, mod_b, 2))
    inv_a_tbl = tuple(pow(a_val, -1, 1 << m) for m in range(b_len + 1))

    def _peel_va_r(r_val: int) -> Tuple[complex, complex, complex, int, int]:
        v_a = _va_exact(r_val, a_val)

        def _smooth_step(
            acc: Tuple[int, float, complex],
            i_idx: int,
        ) -> Tuple[int, float, complex]:
            cur_r, phi_cur, smooth_sum = acc
            m_lvl = b_len - i_idx
            mod_i = 1 << m_lvl
            mask_i = mod_i - 1
            ri = (cur_r * inv_a_tbl[m_lvl]) & mask_i
            phi_nxt = phi_cur + float((c_val * ri) & mask_i) / float(mod_i)
            r_half = ri & ((1 << (m_lvl - 1)) - 1)
            r_sub = ri & ((1 << (m_lvl - 2)) - 1)
            wt = q0_use * (p_use ** (i_idx + 1))
            term = wt * cmath.exp(-2j * math.pi * phi_nxt) * levels[m_lvl - 2][r_sub]
            return r_half, phi_nxt, smooth_sum + term

        r_u, phi_u, smooth_acc = reduce(_smooth_step, range(v_a), (r_val, 0.0, 0.0j))
        expected_u = r_val // (a_val ** v_a)
        nw_viol = 0 if r_u == expected_u else 1

        # First-wrap boundary at step i = v_a (j = v_a + 1).
        m_wrap = b_len - v_a
        mod_wrap = 1 << m_wrap
        mask_wrap = mod_wrap - 1
        ri_w = (r_u * inv_a_tbl[m_wrap]) & mask_wrap
        phi_w = phi_u + float((c_val * ri_w) & mask_wrap) / float(mod_wrap)
        r_wh = ri_w & ((1 << (m_wrap - 1)) - 1)
        r_wsub = ri_w & ((1 << (m_wrap - 2)) - 1)
        phase_w = cmath.exp(-2j * math.pi * phi_w)
        p_w = p_use ** (v_a + 1)
        w1_term = q0_use * p_w * phase_w * levels[m_wrap - 2][r_wsub]
        rem_term = p_w * phase_w * deltas[m_wrap - 1][r_wh]
        recon = smooth_acc + w1_term + rem_term
        return recon, w1_term, rem_term, nw_viol, v_a

    peeled_all = tuple(map(_peel_va_r, odd_b))
    v_peel_id_err = max(abs(delta_b[r] - peeled_all[idx][0]) for idx, r in enumerate(odd_b))
    nonwrap_viols = sum(row[3] for row in peeled_all)

    # Self-similar a | r renormalisation on I_k^odd.
    i_win = tuple(range(1, 1 << k_bits, 2))
    n_ik = len(i_win)
    i_v0 = tuple(r for r in i_win if (r % a_val) != 0)
    i_vge1 = tuple(r for r in i_win if (r % a_val) == 0)

    sum_delta_v0 = sum(delta_b[r] for r in i_v0)
    sum_delta_vge1 = sum(delta_b[r] for r in i_vge1)
    sum_delta_all = sum_delta_v0 + sum_delta_vge1

    two_pi_b = -2j * math.pi / float(mod_b)
    mask_bm2 = (1 << (b_len - 2)) - 1

    def _renorm_term(r_val: int) -> Tuple[complex, complex]:
        rp = r_val // a_val
        ph = cmath.exp(two_pi_b * float((c_val * rp) & mask_b))
        t_mu = p_use * q0_use * ph * levels[b_len - 2][rp & mask_bm2]
        t_del = p_use * ph * deltas[b_len - 1][rp]
        return t_mu, t_del

    renorm_pairs = tuple(map(_renorm_term, i_vge1))
    vge1_mu_sum = sum(item[0] for item in renorm_pairs)
    vge1_delta_sum = sum(item[1] for item in renorm_pairs)
    renorm_rhs = vge1_mu_sum + vge1_delta_sum
    renorm_id_err = abs(sum_delta_vge1 - renorm_rhs)

    v0_w1_sum = sum(peeled_all[r >> 1][1] for r in i_v0)
    v0_rem_sum = sum(peeled_all[r >> 1][2] for r in i_v0)
    v_strat_tri = abs(sum_delta_v0) + abs(sum_delta_vge1)
    sum_delta_sq = sum(abs(delta_b[r]) ** 2 for r in odd_b)
    top_cs = math.sqrt(0.5 * float(n_ik) * sum_delta_sq)

    # Physical-space shifted windows Delta_B^phys(x_0; W), W = 2^{B-k}.
    width = 1 << (b_len - k_bits)
    phys_pos = _odd_r_phys_density(delta_b)
    pref_pos, wins_pos = _all_shifted_windows(phys_pos, width, mod_b)
    phys_neg = _odd_r_phys_density(delta_neg)
    _, wins_neg = _all_shifted_windows(phys_neg, width, mod_b)

    check_pts = (0, 1, mod_b >> 1)
    phys_id_err = max(
        abs(wins_pos[x0] - _fourier_window_sum(delta_b, odd_b, mod_b, x0, width))
        for x0 in check_pts
    )
    refl_win_err = max(
        abs(wins_neg[x0] - wins_pos[(-x0 - width + 1) & mask_b]) for x0 in range(mod_b)
    )

    abs_pos = tuple(abs(v) for v in wins_pos)
    abs_neg = tuple(abs(v) for v in wins_neg)
    max_phys_all = max(abs_pos)
    argmax_x0_all = abs_pos.index(max_phys_all)
    max_phys_nz = max(abs_pos[1:])
    argmax_x0_nz = abs_pos[1:].index(max_phys_nz) + 1
    max_phys_neg = max(abs_neg)
    single_window_f1a_diff = abs(abs(wins_pos[1]) - abs(wins_neg[1]))
    global_max_f1a_diff = abs(max_phys_all - max_phys_neg)

    out: Dict[str, object] = {
        "b_len": b_len,
        "k_bits": k_bits,
        "width": width,
        "a_val": a_val,
        "c_val": c_val,
        "n_ik": n_ik,
        "n_v0": len(i_v0),
        "n_vge1": len(i_vge1),
        "v_peel_id_err": v_peel_id_err,
        "nonwrap_viols": nonwrap_viols,
        "renorm_id_err": renorm_id_err,
        "v0_abs": abs(sum_delta_v0),
        "vge1_abs": abs(sum_delta_vge1),
        "v0_w1_abs": abs(v0_w1_sum),
        "v0_rem_abs": abs(v0_rem_sum),
        "vge1_mu_sub_abs": abs(vge1_mu_sum),
        "vge1_delta_sub_abs": abs(vge1_delta_sum),
        "v_strat_tri": v_strat_tri,
        "signed_unshifted_abs": abs(sum_delta_all),
        "top_cs": top_cs,
        "phys_id_err": phys_id_err,
        "refl_win_err": refl_win_err,
        "delta_x0_0": wins_pos[0],
        "delta_x0_1": wins_pos[1],
        "delta_x0_half": wins_pos[mod_b >> 1],
        "max_phys_all": max_phys_all,
        "argmax_x0_all": argmax_x0_all,
        "max_phys_nz": max_phys_nz,
        "argmax_x0_nz": argmax_x0_nz,
        "single_window_f1a_diff": single_window_f1a_diff,
        "global_max_f1a_diff": global_max_f1a_diff,
    }

    if include_ballot:
        delta_bal, n_bal = _ballot_delta_vec(b_len, a_val, c_val)
        delta_bal_neg, _ = _ballot_delta_vec(b_len, a_val, -c_val)
        phys_bal = _odd_r_phys_density(delta_bal)
        _, wins_bal = _all_shifted_windows(phys_bal, width, mod_b)
        phys_bal_neg = _odd_r_phys_density(delta_bal_neg)
        _, wins_bal_neg = _all_shifted_windows(phys_bal_neg, width, mod_b)
        bal_phys_id_err = max(
            abs(wins_bal[x0] - _fourier_window_sum(delta_bal, odd_b, mod_b, x0, width))
            for x0 in check_pts
        )
        bal_refl_err = max(
            abs(wins_bal_neg[x0] - wins_bal[(-x0 - width + 1) & mask_b]) for x0 in range(mod_b)
        )
        abs_bal = tuple(abs(v) for v in wins_bal)
        out.update(
            {
                "bal_n_words": n_bal,
                "bal_phys_id_err": bal_phys_id_err,
                "bal_refl_err": bal_refl_err,
                "bal_delta_x0_0": wins_bal[0],
                "bal_delta_x0_1": wins_bal[1],
                "bal_max_phys_all": max(abs_bal),
                "bal_max_phys_nz": max(abs_bal[1:]),
            }
        )
    return out


def _discrepancy_bundle(
    delta_vec: Tuple[complex, ...],
    b_len: int,
    k_bits: int,
    a_val: int,
    c_val: int,
) -> Dict[str, object]:
    """Compute physical discrepancy, interval-kernel L^1, dyadic CS, ET sum, & maximal sum."""
    mod_b = 1 << b_len
    width = 1 << (b_len - k_bits)
    half_b = mod_b >> 1
    scale = float(mod_b) / float(width)

    phys = _odd_r_phys_density(delta_vec)
    pref_sums, wins = _all_shifted_windows(phys, width, mod_b)
    max_phys_all = max(abs(v) for v in wins)
    d_top = max(pref_sums) - min(pref_sums)
    d_top_box = d_top * float(1 << k_bits)

    odd_b = tuple(range(1, mod_b, 2))
    l1_ker = sum(
        abs(delta_vec[r]) * abs(interval_fourier_coeff(mod_b, 0, width, r)) * scale
        for r in odd_b
    )
    ker_dom_viol = 1 if max_phys_all > (l1_ker + _NORM_EPS) else 0

    odd_half = tuple(range(1, half_b, 2))

    def _shell_stats(j_idx: int) -> Tuple[int, float, float, float]:
        lo_r = 1 << (j_idx - 1)
        hi_r = 1 << j_idx
        s_j = tuple(r for r in odd_half if lo_r <= r < hi_r)
        if not s_j:
            return j_idx, 0.0, 0.0, 0.0
        e_j = sum(abs(delta_vec[r]) ** 2 for r in s_j)
        w_j = max(abs(interval_fourier_coeff(mod_b, 0, width, r)) * scale for r in s_j)
        term_j = 2.0 * w_j * math.sqrt(float(len(s_j)) * e_j)
        return j_idx, e_j, w_j, term_j

    shells = tuple(map(_shell_stats, range(1, b_len)))
    e_tot_half = sum(row[1] for row in shells)
    cs_dyad = sum(row[3] for row in shells)
    e_et = 2.0 * sum(
        abs(delta_vec[r]) * min(1.0, float(1 << k_bits) / (math.pi * float(r)))
        for r in odd_half
    )
    top_shell_share = (shells[-1][1] / max(e_tot_half, 1e-30)) if shells else 0.0

    i_win = tuple(range(1, 1 << k_bits, 2))
    n_ik = len(i_win)
    sum_delta_sq = sum(abs(delta_vec[r]) ** 2 for r in odd_b)
    top_cs = math.sqrt(0.5 * float(n_ik) * sum_delta_sq)

    partials = tuple(accumulate((delta_vec[r] for r in i_win), initial=0.0j))
    m_max = max(abs(v) for v in partials)
    signed_unshifted = abs(partials[-1])

    return {
        "b_len": b_len,
        "k_bits": k_bits,
        "a_val": a_val,
        "c_val": c_val,
        "d_top": d_top,
        "d_top_box": d_top_box,
        "max_phys_all": max_phys_all,
        "l1_ker": l1_ker,
        "ker_dom_viol": ker_dom_viol,
        "cs_dyad": cs_dyad,
        "e_et": e_et,
        "top_cs": top_cs,
        "m_max": m_max,
        "signed_unshifted": signed_unshifted,
        "top_shell_share": top_shell_share,
    }


def dyadic_et_discrepancy_and_maximal_profile(
    b_len: int,
    k_bits: int,
    a_val: int = 3,
    c_val: int = 1,
    p_val: Optional[float] = None,
    include_ballot: bool = False,
) -> Dict[str, object]:
    """Measure physical discrepancy D_top(B), interval-kernel L^1, dyadic CS, ET sum, & maximal sum."""
    if b_len < 6 or k_bits < 2 or k_bits >= b_len:
        raise ValueError("dyadic_et_discrepancy_and_maximal_profile requires b_len>=6 and 2<=k_bits<b_len")
    p_use = (LOG2_DIV_LOG3 if a_val == 3 else LOG2_DIV_LOG5) if p_val is None else float(p_val)
    levels = _mu_tower_ac(b_len, p_use, a_val, c_val)
    delta_b = _delta_from_mu(levels[b_len])
    levels_neg = _mu_tower_ac(b_len, p_use, a_val, -c_val)
    delta_neg = _delta_from_mu(levels_neg[b_len])

    pos_res = _discrepancy_bundle(delta_b, b_len, k_bits, a_val, c_val)
    neg_res = _discrepancy_bundle(delta_neg, b_len, k_bits, a_val, -c_val)
    pos_res["f1a_disc_err"] = abs(float(pos_res["d_top"]) - float(neg_res["d_top"]))
    pos_res["f1a_l1ker_err"] = abs(float(pos_res["l1_ker"]) - float(neg_res["l1_ker"]))

    if include_ballot:
        delta_bal, n_bal = _ballot_delta_vec(b_len, a_val, c_val)
        bal_res = _discrepancy_bundle(delta_bal, b_len, k_bits, a_val, c_val)
        pos_res.update(
            {
                "bal_n_words": n_bal,
                "bal_d_top": bal_res["d_top"],
                "bal_d_top_box": bal_res["d_top_box"],
                "bal_max_phys_all": bal_res["max_phys_all"],
                "bal_l1_ker": bal_res["l1_ker"],
                "bal_ker_dom_viol": bal_res["ker_dom_viol"],
                "bal_cs_dyad": bal_res["cs_dyad"],
                "bal_top_cs": bal_res["top_cs"],
                "bal_m_max": bal_res["m_max"],
            }
        )
    return pos_res


def _trace_seed_shell_stats(
    x0: int,
    max_h: int,
    a_val: int,
    c_val: int,
) -> Tuple[int, int, int, int, int, Dict[int, Tuple[int, int]]]:
    """Trace one seed up to `max_h`: `(alg_v, pos_stop_v, early_stop, exit_t, stop_t, surv_map)`."""
    pow_a = tuple(a_val ** m for m in range(max_h + 1))

    def _step(
        acc: Tuple[int, int, int, Optional[int], Optional[int], int, int, int, Dict[int, Tuple[int, int]]],
        t_idx: int,
    ) -> Tuple[int, int, int, Optional[int], Optional[int], int, int, int, Dict[int, Tuple[int, int]]]:
        x_cur, m_cur, cw_cur, ex_t, st_t, av, psv, in_bal, s_map = acc
        bit = x_cur & 1
        x_nxt = (a_val * x_cur + c_val) >> 1 if bit == 1 else (x_cur >> 1)
        m_nxt = m_cur + bit
        cw_nxt = (a_val * cw_cur + (1 << t_idx)) if bit == 1 else cw_cur
        t1 = t_idx + 1

        lhs = x_nxt << t1
        rhs = pow_a[m_nxt] * x0 + c_val * cw_nxt
        av_nxt = av + (0 if lhs == rhs else 1)

        in_bal_nxt = 1 if (in_bal == 1 and pow_a[m_nxt] > (1 << t1)) else 0
        ex_nxt = ex_t if ex_t is not None else (t1 if in_bal_nxt == 0 else None)
        st_nxt = st_t if st_t is not None else (t1 if x_nxt < x0 else None)

        psv_nxt = psv + (1 if (c_val > 0 and in_bal_nxt == 1 and x_nxt < x0) else 0)
        if in_bal_nxt == 1:
            s_map[t1] = (m_nxt, cw_nxt)
        return x_nxt, m_nxt, cw_nxt, ex_nxt, st_nxt, av_nxt, psv_nxt, in_bal_nxt, s_map

    init_state = (x0, 0, 0, None, None, 0, 0, 1, {})
    _, _, _, ex_t, st_t, alg_v, pos_stop_v, _, surv_map = reduce(_step, range(max_h), init_state)
    eff_ex = ex_t if ex_t is not None else (max_h + 1)
    eff_st = st_t if st_t is not None else (max_h + 1)
    early_stop = 1 if eff_st < eff_ex else 0
    return alg_v, pos_stop_v, early_stop, eff_ex, eff_st, surv_map


def _subshell_fano_and_repulsion(
    surv_pairs: Tuple[Tuple[int, int, int], ...],
    b_len: int,
    l_tot: int,
    a_val: int,
    c_val: int,
) -> Dict[str, object]:
    """Compute sub-shell Fano factor, min gap, max pair v_2, & defect margin on `W_B(L)`."""
    n_surv = len(surv_pairs)
    lo_shell = 1 << b_len
    bin_shift = max(0, b_len - 3)

    def _bin_acc(bins: list, row: Tuple[int, int, int]) -> list:
        b_idx = min(7, (row[0] - lo_shell) >> bin_shift)
        bins[b_idx] += 1
        return bins

    bins_8 = reduce(_bin_acc, surv_pairs, [0] * 8)
    mean_bin = float(n_surv) / 8.0
    if mean_bin > 0.0:
        var_bin = sum((float(cnt) - mean_bin) ** 2 for cnt in bins_8) / 8.0
        fano_8 = var_bin / mean_bin
    else:
        fano_8 = 0.0

    xs_sorted = tuple(row[0] for row in surv_pairs)
    if n_surv >= 2:
        min_arch_gap = min(xs_sorted[i + 1] - xs_sorted[i] for i in range(n_surv - 1))
        xs_bitrev = tuple(sorted(xs_sorted, key=lambda xv: _bit_reverse_b(xv - lo_shell, b_len)))
        max_pair_v2 = max(v2(xs_bitrev[i + 1] - xs_bitrev[i]) for i in range(n_surv - 1))
        v2_bound_viol = 1 if max_pair_v2 >= b_len else 0
    else:
        min_arch_gap = 0
        max_pair_v2 = 0
        v2_bound_viol = 0

    pow2_l = 1 << l_tot

    def _def_ratio(row: Tuple[int, int, int]) -> float:
        x0, m_l, cw_l = row
        denom = ((a_val ** m_l) - pow2_l) * x0
        return float(abs(c_val) * cw_l) / float(denom) if denom > 0 else 0.0

    max_defect_margin = max((_def_ratio(row) for row in surv_pairs), default=0.0)
    return {
        "n_surv": n_surv,
        "fano_8": fano_8,
        "min_arch_gap": min_arch_gap,
        "max_pair_v2": max_pair_v2,
        "v2_bound_viol": v2_bound_viol,
        "max_defect_margin": max_defect_margin,
    }


def ballot_survivor_gap_and_repulsion_profile(
    b_len: int,
    horizons: Sequence[int],
    a_val: int = 3,
    c_val: int = 1,
) -> Dict[str, object]:
    """Exhaustively scan `[2^B, 2^{B+1})` for stopping dominance, Poisson density, & pair repulsion."""
    if b_len < 4 or not horizons:
        raise ValueError("ballot_survivor_gap_and_repulsion_profile requires b_len>=4 and non-empty horizons")
    h_tuple = tuple(sorted(set(int(h) for h in horizons)))
    max_h = max(h_tuple)
    lo_seed = 1 << b_len
    hi_seed = 1 << (b_len + 1)
    seeds = tuple(range(lo_seed, hi_seed))

    traces = tuple((x0,) + _trace_seed_shell_stats(x0, max_h, a_val, c_val) for x0 in seeds)
    alg_viols = sum(row[1] for row in traces)
    pos_stop_viols = sum(row[2] for row in traces)
    early_subballot_stops = sum(row[3] for row in traces)
    max_exit_t = max(row[4] for row in traces)

    word_counts = strict_ballot_word_counts(max_h, a_val)

    def _horizon_row(l_tot: int) -> Dict[str, object]:
        surv_rows = tuple(
            (row[0], row[6][l_tot][0], row[6][l_tot][1])
            for row in traces
            if l_tot in row[6]
        )
        c_l = int(word_counts[l_tot])
        exp_bal = float(lo_seed) * float(c_l) / float(1 << l_tot)
        stats = _subshell_fano_and_repulsion(surv_rows, b_len, l_tot, a_val, c_val)
        n_surv = int(stats["n_surv"])
        obs_over_exp = float(n_surv) / exp_bal if exp_bal > 0.0 else 0.0
        return {
            "horizon": l_tot,
            "n_surv": n_surv,
            "c_l": c_l,
            "exp_bal": exp_bal,
            "obs_over_exp": obs_over_exp,
            "fano_8": stats["fano_8"],
            "min_arch_gap": stats["min_arch_gap"],
            "max_pair_v2": stats["max_pair_v2"],
            "v2_bound_viol": stats["v2_bound_viol"],
            "max_defect_margin": stats["max_defect_margin"],
        }

    h_rows = tuple(map(_horizon_row, h_tuple))
    v2_bound_viols = sum(int(r["v2_bound_viol"]) for r in h_rows)
    return {
        "b_len": b_len,
        "a_val": a_val,
        "c_val": c_val,
        "horizons": list(h_tuple),
        "alg_viols": alg_viols,
        "pos_stop_viols": pos_stop_viols,
        "early_subballot_stops": early_subballot_stops,
        "max_exit_t": max_exit_t,
        "v2_bound_viols": v2_bound_viols,
        "horizon_rows": list(h_rows),
        "l2b_row": h_rows[1] if len(h_rows) > 1 else h_rows[0],
        "last_row": h_rows[-1],
    }


@dataclass(frozen=True)
class RenormDiscrepancyAnalyzer:
    """Immutable OOP facade over v3-renorm peeling, dyadic ET discrepancy, & survivor gap profiles."""

    v3_renorm_peeling_and_shifted_phys_profile = staticmethod(v3_renorm_peeling_and_shifted_phys_profile)
    dyadic_et_discrepancy_and_maximal_profile = staticmethod(dyadic_et_discrepancy_and_maximal_profile)
    ballot_survivor_gap_and_repulsion_profile = staticmethod(ballot_survivor_gap_and_repulsion_profile)

__all__ = [
    "RenormDiscrepancyAnalyzer",
    "ballot_survivor_gap_and_repulsion_profile",
    "dyadic_et_discrepancy_and_maximal_profile",
    "v3_renorm_peeling_and_shifted_phys_profile",
]

# APAF Bioinformatics | renorm_discrepancy_ops.py | Approved | 2026-12-19
