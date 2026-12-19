"""Reusable 1-branch top-conductor peeling, top-Mellin Holder, & shadow record-floor primitives."""

from __future__ import annotations

from dataclasses import dataclass

import cmath
from functools import reduce
from itertools import chain
import math
from typing import Dict, Optional, Sequence, Tuple

from .fourier_2adic import dlog_g5_shell, radix2_fft
from .grid2d import LOG2_DIV_LOG3, LOG2_DIV_LOG5, strict_ballot_words_exact

from .math_primitives import (
    ballot_delta_vec as _shared_ballot_delta_vec,
    delta_from_mu as _delta_from_mu,
    mu_step_ac as _mu_step_ac,
    mu_tower_ac as _mu_all_levels_ac,
    torus_dist as _torus_dist,
)

def _build_ballot_delta_vec(b_len: int, a_val: int, c_val: int):
    delta_bal, n_bal = _shared_ballot_delta_vec(b_len, a_val, c_val)
    return delta_bal, n_bal, 0


_P_TILT = LOG2_DIV_LOG3
_RECORD_HORIZONS = (6, 10, 12, 20, 30, 40, 50, 59, 60)










def top_conductor_peeling_profile(
    b_len: int,
    d_depth: int,
    k_bits: int,
    a_val: int = 3,
    c_val: int = 1,
    p_val: Optional[float] = None,
) -> Dict[str, object]:
    """Certify 1-branch `D`-term peeling of `delta_B`, mod-`a^j` phase stability, & cancellation."""
    if b_len < 6 or d_depth < 1 or d_depth > b_len - 2 or k_bits < 2 or k_bits >= b_len:
        raise ValueError("top_conductor_peeling_profile requires b_len>=6, 1<=d<=b_len-2, 2<=k<b_len")
    if a_val < 3 or (a_val & 1) == 0 or c_val == 0 or (c_val & 1) == 0:
        raise ValueError("top_conductor_peeling_profile requires odd a>=3 and odd c")

    p_use = (LOG2_DIV_LOG3 if a_val == 3 else LOG2_DIV_LOG5) if p_val is None else float(p_val)
    q0_use = 1.0 - p_use
    levels = _mu_all_levels_ac(b_len, p_use, a_val, c_val)
    deltas = tuple(map(_delta_from_mu, levels))
    delta_b = deltas[b_len]

    levels_neg = _mu_all_levels_ac(b_len, p_use, a_val, -c_val)
    delta_neg = _delta_from_mu(levels_neg[b_len])
    mod_b = 1 << b_len
    odd_b = tuple(range(1, mod_b, 2))
    f1a_sym_err = max(abs(abs(delta_b[r]) - abs(delta_neg[r])) for r in odd_b)

    inv_a_b = pow(a_val, -1, mod_b)
    inv_a_pows = tuple(pow(inv_a_b, idx, mod_b) for idx in range(d_depth + 2))
    masks = tuple((1 << (b_len - idx)) - 1 for idx in range(d_depth + 2))
    p_pows = tuple(p_use ** idx for idx in range(d_depth + 2))

    def _peel_r(r_val: int) -> Tuple[complex, Tuple[complex, ...], complex]:
        def _step(
            acc: Tuple[float, Tuple[complex, ...]],
            i_idx: int,
        ) -> Tuple[float, Tuple[complex, ...]]:
            phi_cur, terms_cur = acc
            m_lvl = b_len - i_idx
            mod_i = 1 << m_lvl
            r_next = (r_val * inv_a_pows[i_idx + 1]) & masks[i_idx]
            theta_i = float((c_val * r_next) & masks[i_idx]) / float(mod_i)
            phi_nxt = phi_cur + theta_i
            j_lvl = i_idx + 1
            mu_sub = levels[b_len - j_lvl - 1][r_next & masks[j_lvl + 1]]
            term_j = q0_use * p_pows[j_lvl] * cmath.exp(-2j * math.pi * phi_nxt) * mu_sub
            return phi_nxt, terms_cur + (term_j,)

        phi_d, t_tuple = reduce(_step, range(d_depth), (0.0, ()))
        r_tail = (r_val * inv_a_pows[d_depth]) & masks[d_depth]
        rem_d = p_pows[d_depth] * cmath.exp(-2j * math.pi * phi_d) * deltas[b_len - d_depth][r_tail]
        return sum(t_tuple) + rem_d, t_tuple, rem_d

    peel_odd = tuple(map(_peel_r, odd_b))
    peel_id_err = max(abs(delta_b[r] - peel_odd[idx][0]) for idx, r in enumerate(odd_b))

    # Target window I_k = {1, 3, ..., 2^k - 1}. Main Cramér constant term = 1.0.
    i_win = tuple(range(1, 1 << k_bits, 2))
    n_ik = len(i_win)
    signed_top = sum(delta_b[r] for r in i_win)
    sum_delta_sq = sum(abs(delta_b[r]) ** 2 for r in odd_b)
    top_cs = math.sqrt(0.5 * float(n_ik) * sum_delta_sq)

    def _term_sum(j_idx: int) -> complex:
        return sum(peel_win[pos][1][j_idx] for pos in range(n_ik))

    peel_win = tuple(peel_odd[r >> 1] for r in i_win)
    term_sums = tuple(map(_term_sum, range(d_depth)))
    rem_sum = sum(peel_win[pos][2] for pos in range(n_ik))
    peel_tri = sum(abs(v) for v in term_sums) + abs(rem_sum)
    t1_sum = term_sums[0]

    # Exact mod-a^j piecewise-constant phase approximation at j_mod = min(d_depth, 3).
    j_mod = min(d_depth, 3)
    mod_a_pows = tuple(a_val ** (i_idx + 1) for i_idx in range(j_mod))
    inv2_mods = tuple(pow((1 << (b_len - i_idx)) % mod_a_pows[i_idx], -1, mod_a_pows[i_idx]) for i_idx in range(j_mod))

    def _phase_err_r(r_val: int) -> float:
        def _err_i(i_idx: int) -> float:
            m_lvl = b_len - i_idx
            mod_i = 1 << m_lvl
            r_next = (r_val * inv_a_pows[i_idx + 1]) & (mod_i - 1)
            exact_th = float((c_val * r_next) & (mod_i - 1)) / float(mod_i)
            mod_aj = mod_a_pows[i_idx]
            k_res = (-(c_val * r_val) * inv2_mods[i_idx]) % mod_aj
            const_th = float(k_res) / float(mod_aj)
            return _torus_dist(exact_th, const_th)

        return sum(map(_err_i, range(j_mod)))

    mod_aj_max_phase_err = max(map(_phase_err_r, i_win)) if i_win else 0.0
    max_r_win = float((1 << k_bits) - 1)
    mod_aj_theory_cap = sum(
        (float(abs(c_val)) * max_r_win) / float(mod_a_pows[i_idx] * (1 << (b_len - i_idx)))
        for i_idx in range(j_mod)
    ) + 1e-12
    mod_aj_cap_viol = 1 if mod_aj_max_phase_err > mod_aj_theory_cap else 0

    def _class_t1(u_cls: int) -> complex:
        return sum(peel_win[pos][1][0] for pos in range(n_ik) if (i_win[pos] % a_val) == u_cls)

    class_t1_vals = tuple(map(_class_t1, range(a_val)))
    class_t1_abs_sum = sum(abs(v) for v in class_t1_vals)
    u0_share_t1 = abs(class_t1_vals[0]) / max(abs(t1_sum), 1e-15)
    mod_a_class_cancel_ratio = abs(t1_sum) / max(class_t1_abs_sum, 1e-15)

    return {
        "b_len": b_len,
        "d_depth": d_depth,
        "k_bits": k_bits,
        "a_val": a_val,
        "c_val": c_val,
        "n_ik": n_ik,
        "peel_id_err": peel_id_err,
        "f1a_sym_err": f1a_sym_err,
        "mod_aj_max_phase_err": mod_aj_max_phase_err,
        "mod_aj_theory_cap": mod_aj_theory_cap,
        "mod_aj_cap_viol": mod_aj_cap_viol,
        "signed_top_abs": abs(signed_top),
        "main_ik": 1.0,
        "top_cs": top_cs,
        "peel_tri": peel_tri,
        "tail_abs": abs(rem_sum),
        "t1_abs": abs(t1_sum),
        "signed_over_main": abs(signed_top),
        "top_cs_over_main": top_cs,
        "peel_tri_over_main": peel_tri,
        "peel_tri_over_cs": peel_tri / max(top_cs, 1e-15),
        "tail_over_main": abs(rem_sum),
        "u0_share_t1": u0_share_t1,
        "mod_a_class_cancel_ratio": mod_a_class_cancel_ratio,
    }


def _full_mellin_hat(
    vec_mod_2b: Sequence[complex],
    b_len: int,
    reps_5: Tuple[int, ...],
) -> Tuple[Tuple[complex, ...], Tuple[complex, ...]]:
    """Return exact full Mellin DFT `(hat_even, hat_odd)` over `(Z/2^B Z)^x` via radix-2 FFT."""
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    ev_in = tuple((vec_mod_2b[r] + vec_mod_2b[(mod_b - r) & mask_b]).conjugate() for r in reps_5)
    od_in = tuple((vec_mod_2b[r] - vec_mod_2b[(mod_b - r) & mask_b]).conjugate() for r in reps_5)
    hat_even = tuple(v.conjugate() for v in radix2_fft(ev_in))
    hat_odd = tuple(v.conjugate() for v in radix2_fft(od_in))
    return hat_even, hat_odd




def _holder_metrics(
    i_vals: Tuple[complex, ...],
    d_vals: Tuple[complex, ...],
    phi_b: int,
    n_ik: int,
) -> Dict[str, float]:
    """Compute multiplicative top-conductor Hölder ladder `p in {1, 4/3, 2, 4, inf}` & flatness."""
    n_top = len(i_vals)
    inv_phi = 1.0 / float(phi_b)
    i_abs = tuple(abs(v) for v in i_vals)
    d_abs = tuple(abs(v) for v in d_vals)
    i_max = max(i_abs)
    d_max = max(d_abs)
    i_l1 = sum(i_abs)
    d_l1 = sum(d_abs)
    i_l2 = math.sqrt(sum(v * v for v in i_abs))
    d_l2 = math.sqrt(sum(v * v for v in d_abs))
    i_l4 = sum((v * v) ** 2 for v in i_abs) ** 0.25
    d_l4 = sum((v * v) ** 2 for v in d_abs) ** 0.25
    i_l43 = sum(v ** (4.0 / 3.0) for v in i_abs) ** 0.75
    d_l43 = sum(v ** (4.0 / 3.0) for v in d_abs) ** 0.75

    h1 = (i_l1 * d_max) * inv_phi
    h43 = (i_l43 * d_l4) * inv_phi
    h2 = (i_l2 * d_l2) * inv_phi
    h4 = (i_l4 * d_l43) * inv_phi
    hinf = (i_max * d_l1) * inv_phi

    burgess_ratio = i_max / math.sqrt(float(max(1, n_ik)))
    mellin_loc = d_l1 / max(math.sqrt(float(n_top)) * d_l2, 1e-15)
    mellin_ipr = (float(n_top) * (d_l4 ** 4)) / max(d_l2 ** 4, 1e-30)

    return {
        "h1": h1,
        "h43": h43,
        "h2": h2,
        "h4": h4,
        "hinf": hinf,
        "h1_over_h2": h1 / max(h2, 1e-15),
        "h43_over_h2": h43 / max(h2, 1e-15),
        "h4_over_h2": h4 / max(h2, 1e-15),
        "hinf_over_h2": hinf / max(h2, 1e-15),
        "burgess_ratio": burgess_ratio,
        "mellin_loc_l1_l2": mellin_loc,
        "mellin_ipr": mellin_ipr,
    }


def mellin_top_holder_burgess_profile(
    b_len: int,
    k_bits: int,
    a_val: int = 3,
    c_val: int = 1,
    include_ballot: bool = False,
    p_val: Optional[float] = None,
) -> Dict[str, object]:
    """Audit multiplicative `Top_B` Mellin `L^p x L^{p'}` Hölder ladder & unitary Gauss transfer."""
    if b_len < 6 or k_bits < 2 or k_bits >= b_len or a_val < 3 or (a_val & 1) == 0 or c_val == 0 or (c_val & 1) == 0:
        raise ValueError("mellin_top_holder_burgess_profile requires b_len>=6, 2<=k<b_len, odd a>=3, odd c")

    p_use = (LOG2_DIV_LOG3 if a_val == 3 else LOG2_DIV_LOG5) if p_val is None else float(p_val)
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    phi_b = 1 << (b_len - 1)
    phi_prev = 1 << (b_len - 2)
    n_ord = 1 << (b_len - 2)
    n_ord_prev = 1 << (b_len - 3)

    levels = _mu_all_levels_ac(b_len, p_use, a_val, c_val)
    mu_prev = levels[b_len - 1]
    mu_cur = levels[b_len]
    delta_cur = _delta_from_mu(mu_cur)

    levels_neg = _mu_all_levels_ac(b_len, p_use, a_val, -c_val)
    delta_neg = _delta_from_mu(levels_neg[b_len])

    i_win = tuple(range(1, 1 << k_bits, 2))
    n_ik = len(i_win)
    ind_buf = [0.0 + 0.0j] * mod_b

    def _mark_ind(buf: list, r_val: int) -> list:
        buf[r_val] = 1.0 + 0.0j
        return buf

    ind_vec = tuple(reduce(_mark_ind, i_win, ind_buf))
    reps_5, _dlog_pm = dlog_g5_shell(b_len)
    i_ev, i_od = _full_mellin_hat(ind_vec, b_len, reps_5)
    d_ev, d_od = _full_mellin_hat(delta_cur, b_len, reps_5)
    dn_ev, dn_od = _full_mellin_hat(delta_neg, b_len, reps_5)

    odd_ts = tuple(range(1, n_ord, 2))
    i_top = tuple(i_ev[t] for t in odd_ts) + tuple(i_od[t] for t in odd_ts)
    d_top = tuple(d_ev[t] for t in odd_ts) + tuple(d_od[t] for t in odd_ts)
    dn_top = tuple(dn_ev[t] for t in odd_ts) + tuple(dn_od[t] for t in odd_ts)

    odd_b = tuple(range(1, mod_b, 2))
    sum_delta_sq = sum(abs(delta_cur[r]) ** 2 for r in odd_b)
    parseval_top = sum(abs(v) ** 2 for v in d_top) / float(phi_b)
    mellin_top_parseval_err = abs(parseval_top - sum_delta_sq)

    signed_direct = sum(delta_cur[r] for r in i_win)
    signed_mellin = sum(i_top[idx].conjugate() * d_top[idx] for idx in range(len(i_top))) / float(phi_b)
    mellin_inner_err = abs(signed_mellin - signed_direct)
    f1a_mellin_sym_err = max(abs(abs(d_top[idx]) - abs(dn_top[idx])) for idx in range(len(d_top)))

    # Unitary Gauss-sum coupling check: G_c(eps, u) via full Mellin DFT of r -> e(-c*r/2^B).
    two_pi_neg = -2j * math.pi / float(mod_b)
    exp_vec = tuple(cmath.exp(two_pi_neg * float((c_val * r) & mask_b)) if (r & 1) else 0.0j for r in range(mod_b))
    g_raw_ev, g_raw_od = _full_mellin_hat(exp_vec, b_len, reps_5)
    # _full_mellin_hat computes sum f(r) conj(chi(r)), whereas G_c(chi) = sum chi(r) e(-cr/2^B): invert index u -> -u.
    g_ev = tuple(g_raw_ev[(n_ord - u) & (n_ord - 1)] for u in range(n_ord))
    g_od = tuple(g_raw_od[(n_ord - u) & (n_ord - 1)] for u in range(n_ord))
    target_mag = math.sqrt(float(mod_b))
    gauss_mod_err = max(
        max(abs(abs(g_ev[t]) - target_mag) for t in odd_ts),
        max(abs(abs(g_od[t]) - target_mag) for t in odd_ts),
    )

    reps_prev, dlog_prev = dlog_g5_shell(b_len - 1)
    m_ev, m_od = _full_mellin_hat(mu_prev, b_len - 1, reps_prev)
    a_red = a_val & mask_b
    a_neg_flag = (mod_b - a_red) & mask_b
    m_a = next(m for m in range(n_ord) if reps_5[m] == a_red or reps_5[m] == a_neg_flag)
    chi_sign_a = 1.0 if reps_5[m_a] == a_red else -1.0
    ang_a = -2j * math.pi / float(n_ord)
    inv_phi_prev = p_use / float(phi_prev)
    _unused_dlog = dlog_prev  # explicit from dlog_g5_shell signature

    t_check_list = odd_ts if b_len <= 10 else odd_ts[:: max(1, len(odd_ts) // 8)]

    def _check_gauss_chi(eps_chi: int, t_chi: int) -> float:
        chi_bar_a = (1.0 if eps_chi == 0 else chi_sign_a) * cmath.exp(ang_a * float((t_chi * m_a) % n_ord))

        def _sum_psi(tp: int) -> complex:
            u_idx = (2 * tp - t_chi) & (n_ord - 1)
            # eps_psi = 0 gives eps_prod = eps_chi; eps_psi = 1 gives 1 - eps_chi.
            g0 = g_ev[u_idx] if eps_chi == 0 else g_od[u_idx]
            g1 = g_od[u_idx] if eps_chi == 0 else g_ev[u_idx]
            return m_ev[tp] * g0 + m_od[tp] * g1

        rhs = inv_phi_prev * chi_bar_a * sum(map(_sum_psi, range(n_ord_prev)))
        lhs = d_ev[t_chi] if eps_chi == 0 else d_od[t_chi]
        return abs(lhs - rhs)

    gauss_transfer_err = max(
        max(_check_gauss_chi(0, t_c) for t_c in t_check_list),
        max(_check_gauss_chi(1, t_c) for t_c in t_check_list),
    )

    cram_m = _holder_metrics(i_top, d_top, phi_b, n_ik)

    if include_ballot and b_len <= 12:
        delta_bal, n_bal, bal_viols = _build_ballot_delta_vec(b_len, a_val, c_val)
        db_ev, db_od = _full_mellin_hat(delta_bal, b_len, reps_5)
        db_top = tuple(db_ev[t] for t in odd_ts) + tuple(db_od[t] for t in odd_ts)
        bal_m = _holder_metrics(i_top, db_top, phi_b, n_ik)
        bal_signed = abs(sum(delta_bal[r] for r in i_win))
    else:
        n_bal = 0
        bal_viols = 0
        bal_signed = 0.0
        bal_m = {
            "h1": 0.0,
            "h43": 0.0,
            "h2": 0.0,
            "h4": 0.0,
            "hinf": 0.0,
            "mellin_loc_l1_l2": 0.0,
            "mellin_ipr": 0.0,
        }

    return {
        "b_len": b_len,
        "k_bits": k_bits,
        "a_val": a_val,
        "c_val": c_val,
        "n_ik": n_ik,
        "n_top": len(d_top),
        "mellin_top_parseval_err": mellin_top_parseval_err,
        "mellin_inner_err": mellin_inner_err,
        "gauss_mod_err": gauss_mod_err,
        "gauss_transfer_err": gauss_transfer_err,
        "f1a_mellin_sym_err": f1a_mellin_sym_err,
        "signed_over_main": abs(signed_direct),
        "h1_over_main": cram_m["h1"],
        "h43_over_main": cram_m["h43"],
        "h2_over_main": cram_m["h2"],
        "h4_over_main": cram_m["h4"],
        "hinf_over_main": cram_m["hinf"],
        "h1_over_h2": cram_m["h1_over_h2"],
        "h43_over_h2": cram_m["h43_over_h2"],
        "h4_over_h2": cram_m["h4_over_h2"],
        "hinf_over_h2": cram_m["hinf_over_h2"],
        "burgess_ratio": cram_m["burgess_ratio"],
        "mellin_loc_l1_l2": cram_m["mellin_loc_l1_l2"],
        "mellin_ipr": cram_m["mellin_ipr"],
        "include_ballot": include_ballot and b_len <= 12,
        "n_bal": n_bal,
        "bal_viols": bal_viols,
        "bal_signed_over_main": bal_signed,
        "bal_h1_over_main": bal_m["h1"],
        "bal_h43_over_main": bal_m["h43"],
        "bal_h2_over_main": bal_m["h2"],
        "bal_h4_over_main": bal_m["h4"],
        "bal_hinf_over_main": bal_m["hinf"],
        "bal_mellin_loc": bal_m["mellin_loc_l1_l2"],
        "bal_mellin_ipr": bal_m["mellin_ipr"],
    }


def _digits_base_a(n_val: int, a_val: int) -> int:
    """Return exact base-`a_val` digit count of non-negative integer `n_val` loop-free."""
    if n_val <= 0:
        return 0
    mant, exp_2 = math.frexp(float(n_val))
    log_n = (float(exp_2) * math.log(2.0)) + math.log(mant)
    est = max(1, int(log_n / math.log(float(a_val))) + 1)
    if n_val < (a_val ** (est - 1)):
        return est - 1
    if n_val >= (a_val ** est):
        return est + 1
    return est


def _strict_ballot_tuples(t_len: int, a_val: int) -> Tuple[Tuple[int, int], ...]:
    """Enumerate length-`t_len` strict-ballot words `(m_cnt, word_c)` loop-free."""
    if a_val == 3 and t_len <= 14:
        return tuple((item[0], item[1]) for item in strict_ballot_words_exact(t_len))
    pow_a = tuple(a_val ** m for m in range(t_len + 2))

    def _step(cur: Tuple[Tuple[int, int], ...], t_idx: int) -> Tuple[Tuple[int, int], ...]:
        pow2_t = 1 << t_idx
        pow2_nxt = pow2_t << 1

        def _exp(st: Tuple[int, int]) -> Tuple[Tuple[int, int], ...]:
            ones, w_c = st
            b0 = ((ones, w_c),) if pow_a[ones] > pow2_nxt else ()
            b1 = ((ones + 1, a_val * w_c + pow2_t),) if pow_a[ones + 1] > pow2_nxt else ()
            return b0 + b1

        return tuple(chain.from_iterable(map(_exp, cur)))

    return reduce(_step, range(t_len), ((0, 0),))


def _seed_strict_ballot_state(x0: int, l_len: int, a_val: int, c_val: int) -> Optional[Tuple[int, int, int]]:
    """Return `(m_L, word_c_L, r_L)` if `x0` stays in strict ballot through `l_len`."""

    def _step(acc: Tuple[int, int, int, int, int, bool], t_idx: int) -> Tuple[int, int, int, int, int, bool]:
        cur_x, m_cnt, w_c, pow2, pow_a, ok = acc
        if not ok:
            return acc
        if (cur_x & 1) == 0:
            nxt_x = cur_x >> 1
            nxt_m = m_cnt
            nxt_wc = w_c
            nxt_pa = pow_a
        else:
            nxt_x = (a_val * cur_x + c_val) >> 1
            nxt_m = m_cnt + 1
            nxt_wc = a_val * w_c + (1 << t_idx)
            nxt_pa = pow_a * a_val
        nxt_2 = pow2 << 1
        return nxt_x, nxt_m, nxt_wc, nxt_2, nxt_pa, nxt_2 < nxt_pa

    _, m_l, wc_l, _p2, pow_a_l, ok = reduce(_step, range(l_len), (x0, 0, 0, 1, 1, True))
    if not ok:
        return None
    r_l = (c_val * pow(2, -l_len, pow_a_l) * wc_l) % pow_a_l
    return m_l, wc_l, r_l


def _seed_ballot_lifetime(x0: int, max_l: int, a_val: int, c_val: int) -> int:
    """Return exact strict-ballot survival horizon `0 <= t <= max_l` for seed `x0`."""

    def _step(acc: Tuple[int, int, int, bool, int], _t: int) -> Tuple[int, int, int, bool, int]:
        cur_x, pow2, pow_a, alive, life = acc
        if not alive:
            return acc
        if (cur_x & 1) == 0:
            nxt_x = cur_x >> 1
            nxt_pa = pow_a
        else:
            nxt_x = (a_val * cur_x + c_val) >> 1
            nxt_pa = pow_a * a_val
        nxt_2 = pow2 << 1
        if nxt_2 < nxt_pa:
            return nxt_x, nxt_2, nxt_pa, True, life + 1
        return nxt_x, nxt_2, nxt_pa, False, life

    _, _, _, _, lifetime = reduce(_step, range(max_l), (x0, 1, 1, True, 0))
    return lifetime


def shadow_record_floor_and_boundary_profile(
    b_len: int,
    l_horizon: int,
    a_val: int = 3,
    c_val: int = 1,
    max_tree_l: int = 12,
    record_search_cap: int = 16384,
) -> Dict[str, object]:
    """Audit carry-ratio cap, base-`a` leading-zero depth, `0^+`/`1^-` boundary density, & record floor."""
    if b_len < 4 or l_horizon < b_len + 2 or a_val < 3 or (a_val & 1) == 0 or c_val == 0 or (c_val & 1) == 0:
        raise ValueError("shadow_record_floor_and_boundary_profile requires b_len>=4, l_horizon>=b_len+2, odd a,c")

    tree_l = max(4, min(max_tree_l, l_horizon))
    words_t = _strict_ballot_tuples(tree_l, a_val)
    n_words = len(words_t)
    m_set = set(w[0] for w in words_t)
    inv2_cache = dict(map(lambda m: (m, pow(2, -tree_l, a_val ** m)), filter(lambda m: m >= 1, m_set)))
    eps_bnd = 1.0 / float(1 << (tree_l // 2))
    half_tau = tree_l // 2

    def _eval_word(item: Tuple[int, int]) -> Tuple[int, float, int, int, int, int, int, int, int]:
        m_cnt, w_c = item
        a_m = a_val ** m_cnt
        cap_v = 1 if (w_c <= 0 or (2 * w_c) >= (m_cnt * a_m)) else 0
        cap_ratio = float(w_c) / float(max(1, m_cnt * a_m))
        r_pos = (c_val * inv2_cache[m_cnt] * w_c) % a_m if m_cnt >= 1 else 0
        r_neg = (-c_val * inv2_cache[m_cnt] * w_c) % a_m if m_cnt >= 1 else 0
        x_pos = ((r_pos << tree_l) - (c_val * w_c)) // a_m
        u_pos = float(r_pos) / float(a_m)
        u_neg = float(r_neg) / float(a_m)
        in_0p = 1 if u_pos < eps_bnd else 0
        in_1m = 1 if (1.0 - u_pos) < eps_bnd else 0
        in_1m_neg = 1 if (1.0 - u_neg) < eps_bnd else 0
        in_j5 = 1 if any(abs(u_pos - (float(j) / 5.0)) < (0.5 * eps_bnd) for j in range(1, 5)) else 0
        in_j13 = 1 if any(abs(u_pos - (float(j) / 13.0)) < (0.5 * eps_bnd) for j in range(1, 13)) else 0
        t_last = (x_pos.bit_length() - 1) if x_pos > 0 else -1
        tau0 = (tree_l - 1) - t_last
        return cap_v, cap_ratio, in_0p, in_1m, in_1m_neg, in_j5, in_j13, tau0, 1 if tau0 >= half_tau else 0

    w_evals = tuple(map(_eval_word, words_t))
    carry_cap_viols = sum(r[0] for r in w_evals)
    max_carry_ratio_over_m = max(r[1] for r in w_evals)
    mass_0plus = float(sum(r[2] for r in w_evals)) / float(n_words)
    mass_1minus = float(sum(r[3] for r in w_evals)) / float(n_words)
    mass_1minus_neg = float(sum(r[4] for r in w_evals)) / float(n_words)
    refl_boundary_viols = 1 if (math.gcd(abs(c_val), a_val) == 1 and abs(mass_0plus - mass_1minus_neg) > 1e-12) else 0
    mass_j5 = float(sum(r[5] for r in w_evals)) / float(n_words)
    mass_j13 = float(sum(r[6] for r in w_evals)) / float(n_words)
    tau0_vals = tuple(r[7] for r in w_evals)
    max_tau0 = max(tau0_vals)
    mean_tau0 = float(sum(tau0_vals)) / float(n_words)
    frac_tau0_ge_half = float(sum(r[8] for r in w_evals)) / float(n_words)
    tau0_decay_exp = (math.log2(frac_tau0_ge_half) / float(half_tau)) if frac_tau0_ge_half > 0.0 and half_tau > 0 else -99.0

    # Survivor audit on [2^B, 2^{B+1}) at l_horizon: shadow-window containment & base-a leading zeros.
    lo_odd = (1 << b_len) + 1
    hi_seed = 1 << (b_len + 1)
    theory_z_floor = max(0, int(math.floor(float(max(0, l_horizon - b_len - 2)) * math.log(2.0, float(a_val)))))

    def _audit_surv(x0: int) -> Optional[Tuple[int, int, int]]:
        st = _seed_strict_ballot_state(x0, l_horizon, a_val, c_val)
        if st is None:
            return None
        m_l, wc_l, r_l = st
        a_m = a_val ** m_l
        diff = abs((float(r_l) / float(a_m)) - (float(x0) / float(1 << l_horizon)))
        bound = (float(abs(c_val) * m_l) / float(1 << (l_horizon + 1))) + 1e-12
        win_v = 1 if diff >= bound else 0
        # Exact leading-zero check applies cleanly when |c| = 1 and m_l >= 1.
        z_a = m_l - _digits_base_a(r_l, a_val)
        lz_v = 1 if (abs(c_val) == 1 and z_a < theory_z_floor) else 0
        return win_v, lz_v, z_a

    surv_rows = tuple(filter(None, map(_audit_surv, range(lo_odd, hi_seed, 2))))
    survivor_count = len(surv_rows)
    shadow_win_viols = sum(r[0] for r in surv_rows)
    leading_zero_viols = sum(r[1] for r in surv_rows)
    min_z_a = min((r[2] for r in surv_rows), default=theory_z_floor)

    # Record preimage floor mu_c(L) for odd x0 in [1, record_search_cap).
    max_rec_l = max(_RECORD_HORIZONS)

    def _rec_step(acc: Dict[int, int], x0: int) -> Dict[int, int]:
        life = _seed_ballot_lifetime(x0, max_rec_l, a_val, c_val)

        def _upd(l_h: int) -> None:
            if life >= l_h and l_h not in acc:
                acc[l_h] = x0

        tuple(map(_upd, _RECORD_HORIZONS))
        return acc

    rec_map = reduce(_rec_step, range(1, record_search_cap, 2), {})
    mu_record_by_l = {str(l_h): int(rec_map.get(l_h, 0)) for l_h in _RECORD_HORIZONS}
    rec_60 = int(rec_map.get(60, 0))
    mu_log2_over_l_60 = (math.log2(float(rec_60)) / 60.0) if rec_60 > 0 else 0.0

    return {
        "b_len": b_len,
        "l_horizon": l_horizon,
        "tree_l": tree_l,
        "a_val": a_val,
        "c_val": c_val,
        "n_words": n_words,
        "carry_cap_viols": carry_cap_viols,
        "max_carry_ratio_over_m": max_carry_ratio_over_m,
        "shadow_win_viols": shadow_win_viols,
        "leading_zero_viols": leading_zero_viols,
        "refl_boundary_viols": refl_boundary_viols,
        "survivor_count": survivor_count,
        "min_z_a": min_z_a,
        "theory_z_a_floor": theory_z_floor,
        "mass_0plus": mass_0plus,
        "mass_1minus": mass_1minus,
        "mass_j5": mass_j5,
        "mass_j13": mass_j13,
        "max_tau0": max_tau0,
        "mean_tau0": mean_tau0,
        "frac_tau0_ge_half": frac_tau0_ge_half,
        "tau0_decay_exp": tau0_decay_exp,
        "mu_record_by_l": mu_record_by_l,
        "mu_record_12": int(rec_map.get(12, 0)),
        "mu_record_40": int(rec_map.get(40, 0)),
        "mu_record_60": rec_60,
        "mu_log2_over_l_60": mu_log2_over_l_60,
    }


@dataclass(frozen=True)
class PeelingMellinAnalyzer:
    """Immutable OOP facade over top-conductor peeling, Holder Mellin, & shadow record-floor profiles."""

    top_conductor_peeling_profile = staticmethod(top_conductor_peeling_profile)
    mellin_top_holder_burgess_profile = staticmethod(mellin_top_holder_burgess_profile)
    shadow_record_floor_and_boundary_profile = staticmethod(shadow_record_floor_and_boundary_profile)

__all__ = [
    "PeelingMellinAnalyzer",
    "mellin_top_holder_burgess_profile",
    "shadow_record_floor_and_boundary_profile",
    "top_conductor_peeling_profile",
]


# APAF Bioinformatics | peeling_mellin_ops.py | Approved | 2026-12-19
