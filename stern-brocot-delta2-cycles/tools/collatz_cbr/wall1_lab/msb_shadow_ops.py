"""Reusable MSB KL/Jensen-Shannon, mod-6/A^2 van der Corput, & 3-adic shadow domain primitives."""

from __future__ import annotations

from dataclasses import dataclass

import cmath
from functools import reduce
from itertools import chain
import math
from typing import Dict, Optional, Tuple

from .fourier_2adic import dlog_g5_shell, exact_mu_table_ac, radix2_fft
from .grid2d import CRAMER_TILT, LOG2_DIV_LOG3, LOG2_DIV_LOG5

from .math_primitives import (
    kl_pair as _kl_pair,
    kl_uniform as _kl_uniform,
    mellin_top_cs as _mellin_top_cs,
)


_P_TILT = CRAMER_TILT.p


def _phys_distribution_step(
    prev_nu: Tuple[float, ...],
    a_val: int,
    c_val: int,
    p_val: float,
) -> Tuple[float, ...]:
    """Advance physical distribution `nu_{B-1}` on `Z/2^{B-1}Z` by one shortcut step."""
    half = len(prev_nu)
    mod = 2 * half
    mask = mod - 1
    q0_val = 1.0 - p_val

    def _val_x(x_val: int) -> float:
        if (x_val & 1) == 0:
            return q0_val * prev_nu[x_val >> 1]
        return p_val * prev_nu[((a_val * x_val + c_val) & mask) >> 1]

    return tuple(map(_val_x, range(mod)))


def _build_phys_pair(
    b_len: int,
    a_val: int,
    c_val: int,
    p_val: float,
) -> Tuple[Tuple[float, ...], Tuple[float, ...]]:
    """Build exact physical probability vectors `(nu_{B-1}, nu_B)` loop-free."""
    nu_prev = reduce(
        lambda cur, _idx: _phys_distribution_step(cur, a_val, c_val, p_val),
        range(b_len - 1),
        (1.0,),
    )
    nu_cur = _phys_distribution_step(nu_prev, a_val, c_val, p_val)
    return nu_prev, nu_cur


def _msb_branch_marginals(
    nu_prev: Tuple[float, ...],
    nu_cur: Tuple[float, ...],
    b_len: int,
    k_bits: int,
    a_val: int,
    c_val: int,
    p_val: float,
) -> Tuple[Tuple[float, ...], Tuple[float, ...], Tuple[float, ...], Tuple[float, ...]]:
    """Return `(nu_prev_msb, f0_msb, f1_msb, nu_cur_msb)` on `2^k` Archimedean MSB boxes."""
    n_boxes = 1 << k_bits
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    shift_cur = b_len - k_bits
    shift_prev = (b_len - 1) - k_bits
    half_b = 1 << (b_len - 1)

    def _bin_vec(acc: list, idx_val: Tuple[int, float]) -> list:
        idx, wt = idx_val
        acc[idx >> shift_prev] += wt
        return acc

    nu_prev_msb = tuple(reduce(_bin_vec, enumerate(nu_prev), [0.0] * n_boxes))

    def _bin_even(acc: list, j_box: int) -> list:
        acc[j_box] = sum(nu_cur[x] for x in range(j_box << shift_cur, (j_box + 1) << shift_cur, 2))
        return acc

    q0_val = 1.0 - p_val
    even_masses = tuple(reduce(_bin_even, range(n_boxes), [0.0] * n_boxes))
    f0_msb = tuple(val / q0_val for val in even_masses)

    def _bin_odd(j_box: int) -> float:
        lo = (j_box << shift_cur) + 1
        hi = (j_box + 1) << shift_cur
        return sum(nu_prev[((a_val * x + c_val) & mask_b) >> 1] for x in range(lo, hi, 2))

    f1_msb = tuple(map(_bin_odd, range(n_boxes)))
    if len(nu_cur) != mod_b or len(nu_prev) != half_b:
        raise ValueError("Physical distribution dimensions mismatch b_len")
    nu_cur_msb = tuple(q0_val * f0_msb[j] + p_val * f1_msb[j] for j in range(n_boxes))
    return nu_prev_msb, f0_msb, f1_msb, nu_cur_msb


def _vdc_a1_bound(seq: Tuple[complex, ...]) -> Dict[str, object]:
    """Apply exact van der Corput A-process across dyadic spans `H <= N` loop-free."""
    n_len = len(seq)
    if n_len == 0:
        return {
            "n_len": 0,
            "best_h": 1,
            "sgn_bd": 0.0,
            "usg_bd": 0.0,
            "ineq_viol": 0,
            "r_corrs": (0.0j,),
        }
    diag_0 = sum(abs(z) ** 2 for z in seq)
    x_sum = sum(seq)
    x_sq = abs(x_sum) ** 2
    max_h = min(n_len, 1 << max(1, (n_len.bit_length() // 2) + 1))

    def _shift_corr(h_val: int) -> complex:
        return sum(seq[idx] * seq[idx + h_val].conjugate() for idx in range(n_len - h_val))

    r_corrs = tuple(map(_shift_corr, range(max_h)))
    h_pows = tuple(1 << s for s in range(max_h.bit_length()) if (1 << s) <= max_h)

    def _eval_h(h_span: int) -> Tuple[int, float, float, int]:
        wt_pre = float(n_len + h_span - 1) / float(h_span)
        sgn_rhs = wt_pre * (
            diag_0 + 2.0 * sum((1.0 - float(h) / float(h_span)) * r_corrs[h].real for h in range(1, h_span))
        )
        usg_rhs = wt_pre * (
            diag_0 + 2.0 * sum((1.0 - float(h) / float(h_span)) * abs(r_corrs[h]) for h in range(1, h_span))
        )
        viol = 1 if x_sq > (sgn_rhs + 1e-10) else 0
        return (
            h_span,
            math.sqrt(max(0.0, sgn_rhs)),
            math.sqrt(max(0.0, usg_rhs)),
            viol,
        )

    rows = tuple(map(_eval_h, h_pows))
    best_row = min(rows, key=lambda item: item[2])
    return {
        "n_len": n_len,
        "best_h": best_row[0],
        "sgn_bd": best_row[1],
        "usg_bd": best_row[2],
        "ineq_viol": sum(item[3] for item in rows),
        "r_corrs": r_corrs,
    }


def _vdc_a2_bound(seq: Tuple[complex, ...]) -> Dict[str, object]:
    """Apply iterated van der Corput `A^2`-process (`H_1`, then `H_2` on each `h_1` shift) loop-free."""
    n_len = len(seq)
    if n_len == 0:
        return {"best_h1": 1, "sgn_a2_bd": 0.0, "usg_a2_bd": 0.0, "a2_viol": 0}
    diag_0 = sum(abs(z) ** 2 for z in seq)
    x_sq = abs(sum(seq)) ** 2
    max_h1 = min(n_len, 1 << max(1, (n_len.bit_length() // 2) + 1))
    h1_pows = tuple(1 << s for s in range(1, max_h1.bit_length()) if (1 << s) <= max_h1)
    if not h1_pows:
        h1_pows = (1,)

    def _bound_shift(h1_val: int) -> Tuple[float, float, int]:
        w_seq = tuple(seq[idx] * seq[idx + h1_val].conjugate() for idx in range(n_len - h1_val))
        inner = _vdc_a1_bound(w_seq)
        return float(inner["sgn_bd"]), float(inner["usg_bd"]), int(inner["ineq_viol"])

    inner_bds = tuple(map(_bound_shift, range(max_h1)))
    inner_viols = sum(item[2] for item in inner_bds)

    def _eval_h1(h1_span: int) -> Tuple[int, float, float, int]:
        wt_pre = float(n_len + h1_span - 1) / float(h1_span)
        rhs_sgn = wt_pre * (
            diag_0
            + 2.0 * sum((1.0 - float(h) / float(h1_span)) * inner_bds[h][0] for h in range(1, h1_span))
        )
        rhs_usg = wt_pre * (
            diag_0
            + 2.0 * sum((1.0 - float(h) / float(h1_span)) * inner_bds[h][1] for h in range(1, h1_span))
        )
        viol = 1 if x_sq > (rhs_sgn + 1e-10) else 0
        return (h1_span, math.sqrt(max(0.0, rhs_sgn)), math.sqrt(max(0.0, rhs_usg)), viol)

    rows = tuple(map(_eval_h1, h1_pows))
    best_row = min(rows, key=lambda item: item[2])
    return {
        "best_h1": best_row[0],
        "sgn_a2_bd": best_row[1],
        "usg_a2_bd": best_row[2],
        "a2_viol": inner_viols + sum(item[3] for item in rows),
    }


def mod6_vdc_a2_and_branch_overlap_profile(
    b_len: int,
    k_bits: int,
    a_val: int = 3,
    c_val: int = 1,
    p_val: Optional[float] = None,
) -> Dict[str, object]:
    """Audit mod-6 decimated Weyl differencing, iterated VdC `A^2`, & `T_0`/`T_1` MSB branch overlap."""
    if b_len < 6 or k_bits < 2 or k_bits >= b_len or a_val < 3 or (a_val & 1) == 0 or c_val == 0 or (c_val & 1) == 0:
        raise ValueError("mod6_vdc_a2_and_branch_overlap_profile requires b_len>=6, 2<=k_bits<b_len, odd a>=3, odd c")
    p_use = (LOG2_DIV_LOG3 if a_val == 3 else LOG2_DIV_LOG5) if p_val is None else float(p_val)
    q0_use = 1.0 - p_use

    mu_prev = exact_mu_table_ac(b_len - 1, p_val=p_use, a_val=a_val, c_val=c_val)
    mu_cur = exact_mu_table_ac(b_len, p_val=p_use, a_val=a_val, c_val=c_val)
    mod_b = 1 << b_len
    half_b = 1 << (b_len - 1)
    mask_b = mod_b - 1
    mask_prev = half_b - 1
    inv_a = pow(a_val, -1, mod_b)
    two_pi_b = 2j * math.pi / float(mod_b)

    i_win = tuple(range(1, 1 << k_bits, 2))
    n_k = len(i_win)

    def _pair_bare_and_full(r_val: int) -> Tuple[complex, complex]:
        bare = mu_prev[r_val & mask_prev] * mu_prev[(inv_a * r_val) & mask_prev].conjugate()
        ang = (c_val * inv_a * r_val) & mask_b
        full = cmath.exp(two_pi_b * float(ang)) * bare
        return bare, full

    paired = tuple(map(_pair_bare_and_full, i_win))
    bare_vec = tuple(item[0] for item in paired)
    g_vec = tuple(item[1] for item in paired)

    x_sum = sum(g_vec)
    delta_top_phys = 0.5 * sum((abs(mu_cur[r]) ** 2) - (abs(mu_cur[r + half_b]) ** 2) for r in i_win)
    top_id_err = abs(delta_top_phys - (2.0 * p_use * q0_use * x_sum.real))

    s2_odd = sum(abs(mu_cur[r]) ** 2 for r in range(1, mod_b, 2))
    main_ik = (float(n_k) / float(half_b)) * s2_odd
    cs_top = _mellin_top_cs(mu_cur, i_win, b_len)

    # Full A1 & bare vs full mod-3 shift ratio diagnostics.
    a1_full = _vdc_a1_bound(g_vec)
    a1_bare = _vdc_a1_bound(bare_vec)
    full_r_corrs = a1_full["r_corrs"]
    bare_r_corrs = a1_bare["r_corrs"]

    def _mod3_ratio(corrs: Tuple[complex, ...]) -> float:
        z_list = tuple(abs(corrs[h]) for h in range(1, len(corrs)) if (h % 3) == 0)
        nz_list = tuple(abs(corrs[h]) for h in range(1, len(corrs)) if (h % 3) != 0)
        z_mean = (sum(z_list) / float(len(z_list))) if z_list else 0.0
        nz_mean = (sum(nz_list) / float(len(nz_list))) if nz_list else 0.0
        return (z_mean / nz_mean) if nz_mean > 0.0 else 0.0

    full_r_mod3 = _mod3_ratio(full_r_corrs)
    bare_r_mod3 = _mod3_ratio(bare_r_corrs)
    a2_full = _vdc_a2_bound(g_vec)

    # Mod-6 residue decimation (splits r = 1, 3, 5 mod 6 -> Weyl step q = 3 inside each class).
    def _filter_mod6(res: int) -> Tuple[complex, ...]:
        return tuple(g_vec[j] for j in range(n_k) if (i_win[j] % 6) == res)

    mod6_classes = tuple(map(_filter_mod6, (1, 3, 5)))
    mod6_split_err = abs(sum(sum(cls_seq) for cls_seq in mod6_classes) - x_sum)
    cls_a1 = tuple(map(_vdc_a1_bound, mod6_classes))
    cls_a2 = tuple(map(_vdc_a2_bound, mod6_classes))

    scale = 2.0 * p_use * q0_use
    vdc_a1_full = scale * float(a1_full["usg_bd"])
    vdc_a1_mod6 = scale * sum(float(row["usg_bd"]) for row in cls_a1)
    vdc_a2_full = scale * float(a2_full["usg_a2_bd"])
    vdc_a2_mod6 = scale * sum(float(row["usg_a2_bd"]) for row in cls_a2)
    vdc_a2_sgn_mod6 = scale * sum(float(row["sgn_a2_bd"]) for row in cls_a2)
    vdc_viols = (
        int(a1_full["ineq_viol"])
        + int(a1_bare["ineq_viol"])
        + int(a2_full["a2_viol"])
        + sum(int(row["ineq_viol"]) for row in cls_a1)
        + sum(int(row["a2_viol"]) for row in cls_a2)
    )

    # Physical-space T_0/T_1 MSB-k branch-overlap parity identity.
    nu_prev, nu_cur = _build_phys_pair(b_len, a_val, c_val, p_use)
    nu_prev_msb, f0_msb, f1_msb, nu_cur_msb = _msb_branch_marginals(
        nu_prev, nu_cur, b_len, k_bits, a_val, c_val, p_use
    )
    f0_id_err = max(abs(nu_prev_msb[j] - f0_msb[j]) for j in range(1 << k_bits))

    def _msb_bin_cur(j_box: int) -> float:
        shift_cur = b_len - k_bits
        return sum(nu_cur[x] for x in range(j_box << shift_cur, (j_box + 1) << shift_cur))

    direct_cur_msb = tuple(map(_msb_bin_cur, range(1 << k_bits)))
    msb_conv_err = max(abs(direct_cur_msb[j] - nu_cur_msb[j]) for j in range(1 << k_bits))

    n_boxes = float(1 << k_bits)
    chi2_f0 = n_boxes * sum(val * val for val in f0_msb) - 1.0
    chi2_f1 = n_boxes * sum(val * val for val in f1_msb) - 1.0
    chi2_cur = n_boxes * sum(val * val for val in nu_cur_msb) - 1.0
    u_mass = 1.0 / n_boxes
    branch_inner = 2.0 * p_use * q0_use * n_boxes * sum(
        (f0_msb[j] - u_mass) * (f1_msb[j] - u_mass) for j in range(1 << k_bits)
    )
    chi2_expand = (q0_use ** 2) * chi2_f0 + (p_use ** 2) * chi2_f1 + branch_inner
    branch_cross_err = abs(chi2_cur - chi2_expand)

    return {
        "b_len": b_len,
        "k_bits": k_bits,
        "n_k": n_k,
        "a_val": a_val,
        "c_val": c_val,
        "top_id_err": top_id_err,
        "mod6_split_err": mod6_split_err,
        "f0_id_err": f0_id_err,
        "msb_conv_err": msb_conv_err,
        "branch_cross_err": branch_cross_err,
        "vdc_viols": vdc_viols,
        "delta_top_phys": delta_top_phys,
        "main_ik": main_ik,
        "cs_top": cs_top,
        "full_r_mod3": full_r_mod3,
        "bare_r_mod3": bare_r_mod3,
        "vdc_a1_full_over_main": (vdc_a1_full / main_ik) if main_ik > 0.0 else 0.0,
        "vdc_mod6_over_main": (vdc_a1_mod6 / main_ik) if main_ik > 0.0 else 0.0,
        "vdc_mod6_over_cs": (vdc_a1_mod6 / cs_top) if cs_top > 0.0 else 0.0,
        "vdc_a2_full_over_main": (vdc_a2_full / main_ik) if main_ik > 0.0 else 0.0,
        "vdc_a2_mod6_over_main": (vdc_a2_mod6 / main_ik) if main_ik > 0.0 else 0.0,
        "vdc_a2_sgn_mod6_over_main": (vdc_a2_sgn_mod6 / main_ik) if main_ik > 0.0 else 0.0,
        "vdc_a2_mod6_over_cs": (vdc_a2_mod6 / cs_top) if cs_top > 0.0 else 0.0,
        "branch_inner": branch_inner,
        "chi2_cur_msb": chi2_cur,
    }




def _mark_slot(buf: list, idx: int) -> list:
    buf[idx] += 1.0 + 0.0j
    return buf






def msb_kl_js_tripling_profile(
    b_len: int,
    k_bits: int,
    a_val: int = 3,
    c_val: int = 1,
    p_val: Optional[float] = None,
) -> Dict[str, object]:
    """Audit High-Bit MSB `KL`, Jensen-Shannon contraction, `L^2` defect, & `x3` tripling cost."""
    if b_len < 5 or k_bits < 2 or k_bits >= b_len or a_val < 3 or (a_val & 1) == 0 or c_val == 0 or (c_val & 1) == 0:
        raise ValueError("msb_kl_js_tripling_profile requires b_len>=5, 2<=k_bits<b_len, odd a>=3, odd c")
    p_use = (LOG2_DIV_LOG3 if a_val == 3 else LOG2_DIV_LOG5) if p_val is None else float(p_val)
    q0_use = 1.0 - p_use

    nu_prev, nu_cur = _build_phys_pair(b_len, a_val, c_val, p_use)
    nu_prev_msb, f0_msb, f1_msb, nu_cur_msb = _msb_branch_marginals(
        nu_prev, nu_cur, b_len, k_bits, a_val, c_val, p_use
    )
    f0_id_err = max(abs(nu_prev_msb[j] - f0_msb[j]) for j in range(1 << k_bits))

    n_boxes = 1 << k_bits
    n_f = float(n_boxes)
    kl_f0 = _kl_uniform(f0_msb)
    kl_f1 = _kl_uniform(f1_msb)
    kl_cur = _kl_uniform(nu_cur_msb)
    js_p = q0_use * _kl_pair(f0_msb, nu_cur_msb) + p_use * _kl_pair(f1_msb, nu_cur_msb)
    kl_js_id_err = abs(kl_cur - (q0_use * kl_f0 + p_use * kl_f1 - js_p))
    tripling_cost = p_use * (kl_f1 - kl_f0)
    net_kl_delta = kl_cur - kl_f0
    js_over_cost = (js_p / tripling_cost) if abs(tripling_cost) > 1e-12 else 0.0

    chi2_f0 = n_f * sum(v * v for v in f0_msb) - 1.0
    chi2_f1 = n_f * sum(v * v for v in f1_msb) - 1.0
    chi2_cur = n_f * sum(v * v for v in nu_cur_msb) - 1.0
    l2_defect = p_use * q0_use * n_f * sum((f0_msb[j] - f1_msb[j]) ** 2 for j in range(n_boxes))
    chi2_id_err = abs(chi2_cur - (q0_use * chi2_f0 + p_use * chi2_f1 - l2_defect))
    net_chi2_delta = chi2_cur - chi2_f0

    msb_hat = radix2_fft(tuple(complex(v, 0.0) for v in nu_cur_msb))
    chi2_fft = sum(abs(msb_hat[r]) ** 2 for r in range(1, n_boxes))
    msb_parseval_err = abs(chi2_cur - chi2_fft)

    inv_n = 1.0 / n_f
    msb_tv = 0.5 * sum(abs(v - inv_n) for v in nu_cur_msb)
    pinsker_rhs = math.sqrt(0.5 * math.log(2.0) * max(0.0, kl_cur))
    msb_pinsker_viol = 1 if msb_tv > (pinsker_rhs + 1e-11) else 0

    ratios = tuple(v * n_f for v in nu_cur_msb)
    max_box_ratio = max(ratios)
    box0_ratio = ratios[0]
    box_last_ratio = ratios[-1]

    if n_boxes >= 4:
        int_raw = nu_cur_msb[1 : n_boxes - 1]
        int_sum = sum(int_raw)
        int_norm = tuple(v / int_sum for v in int_raw) if int_sum > 0.0 else int_raw
        int_kl = _kl_uniform(int_norm)
        int_chi2 = float(len(int_norm)) * sum(v * v for v in int_norm) - 1.0
        int_max_ratio = max(v * float(len(int_norm)) for v in int_norm)
    else:
        int_kl = kl_cur
        int_chi2 = chi2_cur
        int_max_ratio = max_box_ratio

    return {
        "b_len": b_len,
        "k_bits": k_bits,
        "a_val": a_val,
        "c_val": c_val,
        "f0_id_err": f0_id_err,
        "kl_js_id_err": kl_js_id_err,
        "chi2_id_err": chi2_id_err,
        "msb_parseval_err": msb_parseval_err,
        "msb_pinsker_viol": msb_pinsker_viol,
        "kl_f0": kl_f0,
        "kl_f1": kl_f1,
        "kl_cur": kl_cur,
        "js_p": js_p,
        "tripling_cost": tripling_cost,
        "net_kl_delta": net_kl_delta,
        "js_over_cost": js_over_cost,
        "chi2_f0": chi2_f0,
        "chi2_f1": chi2_f1,
        "chi2_cur": chi2_cur,
        "l2_defect": l2_defect,
        "net_chi2_delta": net_chi2_delta,
        "msb_tv": msb_tv,
        "max_box_ratio": max_box_ratio,
        "box0_ratio": box0_ratio,
        "box_last_ratio": box_last_ratio,
        "int_kl": int_kl,
        "int_chi2": int_chi2,
        "int_max_ratio": int_max_ratio,
    }


def _strict_ballot_shadow_tree(max_l: int, a_val: int, c_val: int) -> Tuple[Tuple[int, int, int, int, int], ...]:
    """Enumerate all length-`max_l` strict-ballot words as `(ones, word_c, r_shadow, streak_lock, pow_a)`."""
    pow_a = tuple(a_val ** m for m in range(max_l + 2))

    def _expand(state: Tuple[int, int, int, int, int], pow2_t: int, pow2_next: int) -> Tuple[Tuple[int, int, int, int, int], ...]:
        ones, wc_val, r_sh, streak, cur_pa = state
        out = ()
        if pow_a[ones] > pow2_next:
            r0 = (r_sh + (cur_pa if (r_sh & 1) else 0)) >> 1 if ones > 0 else 0
            nxt_s0 = (streak + 1) if (r_sh & 1) == 0 else 0
            out = out + ((ones, wc_val, r0, nxt_s0, cur_pa),)
        if pow_a[ones + 1] > pow2_next:
            nxt_pa = cur_pa * a_val
            val = a_val * r_sh + c_val
            r1 = ((val + (nxt_pa if (val & 1) else 0)) >> 1) % nxt_pa
            nxt_s1 = (streak + 1) if (r_sh & 1) == 1 else 0
            out = out + ((ones + 1, a_val * wc_val + pow2_t, r1, nxt_s1, nxt_pa),)
        return out

    def _step(cur: Tuple[Tuple[int, int, int, int, int], ...], t_idx: int) -> Tuple[Tuple[int, int, int, int, int], ...]:
        pow2_t = 1 << t_idx
        pow2_next = pow2_t << 1
        return tuple(chain.from_iterable(map(lambda st: _expand(st, pow2_t, pow2_next), cur)))

    return reduce(_step, range(max_l), ((0, 0, 0, 0, 1),))


def _is_strict_ballot_seed(x_val: int, l_len: int, a_val: int, c_val: int) -> Optional[Tuple[int, ...]]:
    """Return shortcut state sequence `[x_0, ..., x_L]` if `x_val` stays in strict ballot through `l_len`."""

    def _step(acc: Tuple[int, int, int, bool, Tuple[int, ...]], _t: int) -> Tuple[int, int, int, bool, Tuple[int, ...]]:
        cur_x, pow2, powa, ok, sts = acc
        if not ok:
            return acc
        if (cur_x & 1) == 0:
            nxt_x = cur_x >> 1
            nxt_a = powa
        else:
            nxt_x = (a_val * cur_x + c_val) >> 1
            nxt_a = powa * a_val
        nxt_2 = pow2 << 1
        return (nxt_x, nxt_2, nxt_a, nxt_2 < nxt_a, sts + (nxt_x,))

    _cx, _p2, _pa, ok, states = reduce(_step, range(l_len), (x_val, 1, 1, True, (x_val,)))
    return states if ok else None


def three_adic_shadow_nowrap_profile(
    b_len: int,
    l_len: int,
    a_val: int = 3,
    c_val: int = 1,
    max_word_l: int = 10,
) -> Dict[str, object]:
    """Audit `q_t = 0` shadow lock on `[2^B, 2^{B+1})`, `+1`/`-1` anti-correlation, & `C_L` MSB-3 entropy."""
    if b_len < 4 or l_len < b_len + 2 or a_val < 3 or (a_val & 1) == 0 or c_val == 0 or (c_val & 1) == 0:
        raise ValueError("three_adic_shadow_nowrap_profile requires b_len>=4, l_len>=b_len+2, odd a>=3, odd c")

    lo_seed = (1 << b_len) + 1
    hi_seed = 1 << (b_len + 1)

    def _check_seed(x_val: int) -> Optional[Tuple[int, int, int, int, int]]:
        states = _is_strict_ballot_seed(x_val, l_len, a_val, c_val)
        if states is None:
            return None

        def _trace_step(acc: Tuple[int, int, int, int, int, int, int], t_idx: int) -> Tuple[int, int, int, int, int, int, int]:
            m_cur, wc_cur, r_cur, qt_v, cap_v, sh_v, ac_v = acc
            y_t = states[t_idx]
            bit = y_t & 1
            nxt_m = m_cur + bit
            nxt_wc = a_val * wc_cur + (1 << t_idx) if bit == 1 else wc_cur
            a_m = a_val ** nxt_m
            t1 = t_idx + 1
            r_dir = (c_val * pow(2, -t1, a_m) * nxt_wc) % a_m if nxt_m > 0 else 0
            r_neg = (-c_val * pow(2, -t1, a_m) * nxt_wc) % a_m if nxt_m > 0 else 0
            if bit == 0:
                r_step = (r_cur + (a_m if (r_cur & 1) else 0)) >> 1 if nxt_m > 0 else 0
            else:
                val = a_val * r_cur + c_val
                r_step = ((val + (a_m if (val & 1) else 0)) >> 1) % a_m
            sh_add = 1 if r_step != r_dir else 0
            y_next = states[t1]
            qt_add = 1 if (t1 >= b_len + 2 and abs(c_val) == 1 and y_next != r_dir) else 0
            cap_add = 1 if (t1 >= b_len + 2 and nxt_m >= 1 and 2 * nxt_wc >= nxt_m * a_m) else 0
            ac_add = (
                1
                if (t1 >= b_len + 2 and nxt_m >= 1 and r_dir > 0 and ((r_dir + r_neg) != a_m or ((r_dir ^ r_neg) & 1) == 0))
                else 0
            )
            return (nxt_m, nxt_wc, r_dir, qt_v + qt_add, cap_v + cap_add, sh_v + sh_add, ac_v + ac_add)

        res = reduce(_trace_step, range(l_len), (0, 0, 0, 0, 0, 0, 0))
        return (1, res[3], res[4], res[5], res[6])

    seed_rows = tuple(filter(None, map(_check_seed, range(lo_seed, hi_seed, 2))))
    survivor_count = len(seed_rows)
    qt0_viols = sum(row[1] for row in seed_rows)
    ct_cap_viols = sum(row[2] for row in seed_rows)
    shadow_step_viols = sum(row[3] for row in seed_rows)
    anticorr_viols = sum(row[4] for row in seed_rows)

    # Part B: Full strict-ballot tree C_L at word length max_word_l.
    words = _strict_ballot_shadow_tree(max_word_l, a_val, c_val)
    n_words = len(words)
    def _frac_lock(d_step: int) -> float:
        return sum(1 for w in words if w[3] >= d_step) / float(n_words)

    lock_d_fracs = tuple(map(_frac_lock, (1, 2, 3, 4)))
    bins_3 = a_val ** 2

    def _bin_base3(acc: list, st: Tuple[int, int, int, int, int]) -> list:
        _ones, _wc, r_sh, _stk, pow_a = st
        idx = min(bins_3 - 1, (bins_3 * r_sh) // max(1, pow_a))
        acc[idx] += 1
        return acc

    counts_3 = tuple(reduce(_bin_base3, words, [0] * bins_3))
    probs_3 = tuple(float(cnt) / float(n_words) for cnt in counts_3)
    msb3_kl = _kl_uniform(probs_3)
    msb3_chi2 = float(bins_3) * sum(v * v for v in probs_3) - 1.0
    msb3_max_ratio = max(v * float(bins_3) for v in probs_3)

    return {
        "b_len": b_len,
        "l_len": l_len,
        "a_val": a_val,
        "c_val": c_val,
        "max_word_l": max_word_l,
        "survivor_count": survivor_count,
        "qt0_viols": qt0_viols,
        "ct_cap_viols": ct_cap_viols,
        "shadow_step_viols": shadow_step_viols,
        "anticorr_viols": anticorr_viols,
        "n_words": n_words,
        "lock_d1": lock_d_fracs[0],
        "lock_d2": lock_d_fracs[1],
        "lock_d3": lock_d_fracs[2],
        "lock_d4": lock_d_fracs[3],
        "lock_d2_over_qtr": lock_d_fracs[1] / 0.25,
        "lock_d4_over_16th": lock_d_fracs[3] / 0.0625,
        "msb3_kl": msb3_kl,
        "msb3_chi2": msb3_chi2,
        "msb3_max_ratio": msb3_max_ratio,
    }


@dataclass(frozen=True)
class MsbShadowAnalyzer:
    """Immutable OOP facade over mod-6 vdC, MSB KL/JS tripling, & 3-adic shadow profiles."""

    mod6_vdc_a2_and_branch_overlap_profile = staticmethod(mod6_vdc_a2_and_branch_overlap_profile)
    msb_kl_js_tripling_profile = staticmethod(msb_kl_js_tripling_profile)
    three_adic_shadow_nowrap_profile = staticmethod(three_adic_shadow_nowrap_profile)

__all__ = [
    "MsbShadowAnalyzer",
    "mod6_vdc_a2_and_branch_overlap_profile",
    "msb_kl_js_tripling_profile",
    "three_adic_shadow_nowrap_profile",
]


# APAF Bioinformatics | msb_shadow_ops.py | Approved | 2026-12-19
