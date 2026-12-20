"""Reusable 3-adic FFT, hybrid 2-adic/3-adic factorisation, Syracuse Mellin, & Krasikov operators."""

from __future__ import annotations

from dataclasses import dataclass

import cmath
from functools import reduce
from itertools import accumulate, groupby, product, repeat, takewhile
import math
from typing import Callable, Dict, Optional, Sequence, Tuple

from .domain_base import BaseDomainAnalyzer
from .grid2d import (
    CRAMER_TILT,
    LOG2_3,
    LOG2_DIV_LOG3,
    base3_digits,
    strict_ballot_words_exact,
    v3,
)


def radix3_fft(vec: Sequence[complex]) -> Tuple[complex, ...]:
    """Evaluate exact forward DFT `sum_m vec[m] e(-k m / N)` for `N = 3^d` loop-free."""
    n_len = len(vec)
    if n_len <= 1:
        return tuple(complex(x) for x in vec)
    d_len = len(tuple(takewhile(lambda k: (3 ** k) <= n_len, range(40)))) - 1
    if (3 ** d_len) != n_len:
        raise ValueError("radix3_fft requires power-of-three input length")

    def _terrev_step(rev: Tuple[int, ...], _s: int) -> Tuple[int, ...]:
        p0 = tuple(map(lambda x: 3 * x, rev))
        p1 = tuple(map(lambda x: 3 * x + 1, rev))
        p2 = tuple(map(lambda x: 3 * x + 2, rev))
        return p0 + p1 + p2

    terrev_idx = reduce(_terrev_step, range(d_len), (0,))
    init_buf = tuple(complex(vec[idx]) for idx in terrev_idx)
    w3 = cmath.exp(-2j * math.pi / 3.0)
    w3_sq = w3 * w3

    def _stage(buf: Tuple[complex, ...], st: int) -> Tuple[complex, ...]:
        half = 3 ** st
        step = 3 * half
        ang = -2j * math.pi / float(step)
        tw1 = tuple(cmath.exp(ang * float(k)) for k in range(half))
        tw2 = tuple(t * t for t in tw1)

        def _bfly(idx: int) -> complex:
            block_idx, rem = divmod(idx, step)
            digit, k_val = divmod(rem, half)
            p0 = block_idx * step + k_val
            a0 = buf[p0]
            a1 = tw1[k_val] * buf[p0 + half]
            a2 = tw2[k_val] * buf[p0 + 2 * half]
            if digit == 0:
                return a0 + a1 + a2
            if digit == 1:
                return a0 + w3 * a1 + w3_sq * a2
            return a0 + w3_sq * a1 + w3 * a2

        return tuple(map(_bfly, range(n_len)))

    return reduce(_stage, range(d_len), init_buf)

def three_adic_unit_dft(vals_by_dlog2: Sequence[complex]) -> Tuple[complex, ...]:
    """Evaluate exact forward DFT `sum_t vals[t] e(-k t / N)` for `N = 2 * 3^d` loop-free."""
    n_len = len(vals_by_dlog2)
    if n_len < 2 or (n_len % 2) != 0:
        raise ValueError("three_adic_unit_dft requires length 2 * 3^d")
    half = n_len >> 1
    ev = radix3_fft(vals_by_dlog2[0::2])
    od = radix3_fft(vals_by_dlog2[1::2])
    ang = -2j * math.pi / float(n_len)
    tw = tuple(cmath.exp(ang * float(k)) for k in range(half))
    top = tuple(ev[k] + tw[k] * od[k] for k in range(half))
    bot = tuple(ev[k] - tw[k] * od[k] for k in range(half))
    return top + bot

def exact_three_adic_syracuse_table(
    max_m: int,
    q_prob: float,
    max_a: int = 48,
) -> Tuple[Tuple[complex, ...], ...]:
    """Compute exact 3-adic Syracuse IFS characteristic functions `psi_0 .. psi_{max_m}` loop-free."""
    weights = tuple(q_prob * ((1.0 - q_prob) ** (a_val - 1)) for a_val in range(1, max_a + 1))
    init: Tuple[Tuple[complex, ...], ...] = ((1.0 + 0.0j,),)

    def _step(acc: Tuple[Tuple[complex, ...], ...], m_val: int) -> Tuple[Tuple[complex, ...], ...]:
        prev = acc[-1]
        mod_m = 3 ** m_val
        prev_mod = mod_m // 3
        inv2_m = pow(2, -1, mod_m)
        inv2_pows = tuple(pow(inv2_m, a_val, mod_m) for a_val in range(1, max_a + 1))
        pairs = tuple(zip(weights, inv2_pows))
        ang = 2j * math.pi / float(mod_m)
        tw_m = tuple(cmath.exp(ang * float(k)) for k in range(mod_m))

        def _eval_xi(xi: int) -> complex:
            return sum(
                w_a * tw_m[(xi * inv2_a) % mod_m] * prev[(xi * inv2_a) % prev_mod]
                for w_a, inv2_a in pairs
            )

        return acc + (tuple(map(_eval_xi, range(mod_m))),)

    return reduce(_step, range(1, max_m + 1), init)

def exact_three_adic_hamming_table(
    max_t: int,
    max_m: int,
) -> Dict[Tuple[int, int], Tuple[complex, ...]]:
    """Compute autonomous 3-adic Hamming-slice sums `U_tilde_{T,m}[c]` for `0<=T<=max_t` loop-free."""
    init: Dict[Tuple[int, int], Tuple[complex, ...]] = {(0, 0): (1.0 + 0.0j,)}

    def _step_t(
        tbl: Dict[Tuple[int, int], Tuple[complex, ...]],
        t_len: int,
    ) -> Dict[Tuple[int, int], Tuple[complex, ...]]:
        m_cap = min(t_len, max_m)

        def _eval_m(m_ones: int) -> Tuple[Tuple[int, int], Tuple[complex, ...]]:
            if m_ones == 0:
                return ((t_len, 0), (1.0 + 0.0j,))
            mod_m = 3 ** m_ones
            prev_mod = mod_m // 3
            inv2_m = pow(2, -1, mod_m)
            ang_neg = -2j * math.pi / float(mod_m)
            tw_neg = tuple(cmath.exp(ang_neg * float(k)) for k in range(mod_m))
            prev0 = tbl.get((t_len - 1, m_ones))
            prev1 = tbl[(t_len - 1, m_ones - 1)]

            def _eval_c(c_tilde: int) -> complex:
                c_half = (c_tilde * inv2_m) % mod_m
                v0 = prev0[c_half] if prev0 is not None else 0.0j
                v1 = tw_neg[c_half] * prev1[c_half % prev_mod]
                return v0 + v1

            return ((t_len, m_ones), tuple(map(_eval_c, range(mod_m))))

        return {**tbl, **dict(map(_eval_m, range(m_cap + 1)))}

    return reduce(_step_t, range(1, max_t + 1), init)

def hybrid_2adic_3adic_decomposition(
    b_len: int,
    t_steps: int,
    r_val: int,
    mu_m_vec: Sequence[complex],
    ham3_tbl: Dict[Tuple[int, int], Tuple[complex, ...]],
    p_val: float = LOG2_DIV_LOG3,
) -> Dict[str, object]:
    """Compute exact hybrid 2-adic/3-adic factorisation of `mu_B(r)` across split `B = T + M`."""
    m_rem = b_len - t_steps
    mod_m2 = 1 << m_rem
    q0_val = 1.0 - p_val
    pow2_m_rem = 1 << m_rem

    def _term(m_ones: int) -> Tuple[complex, float, float, float]:
        comb_tm = float(math.comb(t_steps, m_ones))
        bin_prob = (p_val ** m_ones) * (q0_val ** (t_steps - m_ones)) * comb_tm
        if m_ones == 0:
            tau_hat = 1.0 + 0.0j
            r_shift = r_val % mod_m2
        else:
            p3 = 3 ** m_ones
            c_tilde = (-r_val * pow(pow2_m_rem, -1, p3)) % p3
            tau_hat = ham3_tbl[(t_steps, m_ones)][c_tilde] / comb_tm
            r_shift = (r_val * pow(3, -m_ones, mod_m2)) % mod_m2
        mu_m_val = complex(mu_m_vec[r_shift])
        tau_sq = abs(tau_hat) ** 2
        mu_sq = abs(mu_m_val) ** 2
        return (
            bin_prob * tau_hat * mu_m_val,
            bin_prob * tau_sq * mu_sq,
            bin_prob * tau_sq,
            bin_prob * mu_sq,
        )

    terms = tuple(map(_term, range(t_steps + 1)))
    approx = sum((t[0] for t in terms), 0.0j)
    cs_bilinear_sq = sum(t[1] for t in terms)
    tau_sq_avg = sum(t[2] for t in terms)
    mu_m_sq_avg = sum(t[3] for t in terms)
    err_bound = 2.0 * math.pi * (float(r_val) / float(mod_m2))
    return {
        "approx": approx,
        "cs_bilinear_sq": cs_bilinear_sq,
        "tau_sq_avg": tau_sq_avg,
        "mu_m_sq_avg": mu_m_sq_avg,
        "err_bound": err_bound,
    }

def dual_three_adic_carry_automaton_bits(
    word_mask: int,
    l_steps: int,
    c_val: int = 1,
) -> Dict[str, object]:
    """Run exact `#564` LSB-to-MSB 3-adic carry automaton emitting bits `eps_t` of `x_0`."""
    def _step(
        acc: Tuple[int, int, int, int, list],
        t_idx: int,
    ) -> Tuple[int, int, int, int, list]:
        y_cur, m_cur, p3_cur, x0_cur, bits = acc
        if (word_mask >> t_idx) & 1:
            p3_nxt = p3_cur * 3
            num = 3 * y_cur + c_val
            eps_t = num & 1
            y_nxt = (num + eps_t * p3_nxt) >> 1
            m_nxt = m_cur + 1
        else:
            eps_t = y_cur & 1
            y_nxt = (y_cur + eps_t * p3_cur) >> 1
            m_nxt = m_cur
            p3_nxt = p3_cur
        bits.append(eps_t)
        return (y_nxt, m_nxt, p3_nxt, x0_cur | (eps_t << t_idx), bits)

    y_final, m_final, p3_final, x0_recon, eps_bits = reduce(
        _step,
        range(l_steps),
        (0, 0, 1, 0, []),
    )
    if m_final > 0:
        digs_rev = base3_digits(y_final % p3_final, m_final)[::-1]
        top_zero_trits = sum(1 for _ in takewhile(lambda d: d == 0, digs_rev))
        top_two_trits = sum(1 for _ in takewhile(lambda d: d == 2, digs_rev))
    else:
        top_zero_trits = 0
        top_two_trits = 0
    return {
        "x0_recon": x0_recon,
        "y_final": y_final,
        "m_ones": m_final,
        "p3_m": p3_final,
        "eps_bits": tuple(eps_bits),
        "top_zero_trits": top_zero_trits,
        "top_two_trits": top_two_trits,
    }

def three_power_orbit_energy_step(
    mu_prev: Sequence[complex],
    mu_cur: Sequence[complex],
    b_len: int,
    k_win: int,
    orbit_len: int,
    p_val: float = LOG2_DIV_LOG3,
) -> Dict[str, object]:
    """Evaluate closed 3-power orbit energy E_n(M, k), telescoping law, & 3|r vs 3!|r cross-term split."""
    if b_len < 4 or orbit_len <= 0:
        raise ValueError("three_power_orbit_energy_step requires b_len >= 4 and orbit_len >= 1")
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    mask_prev = (1 << (b_len - 1)) - 1
    inv3 = pow(3, -1, mod_b)
    q0_val = 1.0 - p_val
    rho = (p_val * p_val) + (q0_val * q0_val)
    two_pi_over = 2j * math.pi / float(mod_b)
    odd_r = tuple(range(1, 1 << k_win, 2))
    odd_div3 = tuple(filter(lambda r: r % 3 == 0, odd_r))
    odd_cop3 = tuple(filter(lambda r: r % 3 != 0, odd_r))

    inv3_pows = tuple(
        accumulate(
            repeat(inv3, orbit_len),
            lambda a, b: (a * b) & mask_b,
            initial=1,
        )
    )

    def _w_prev_at(m_idx: int) -> float:
        inv3_m = inv3_pows[m_idx]
        return sum(abs(complex(mu_prev[(r_val * inv3_m) & mask_prev])) ** 2 for r_val in odd_r)

    def _w_cur_at(m_idx: int) -> float:
        inv3_m = inv3_pows[m_idx]
        return sum(abs(complex(mu_cur[(r_val * inv3_m) & mask_b])) ** 2 for r_val in odd_r)

    w_prev = tuple(map(_w_prev_at, range(orbit_len + 1)))
    w_cur = tuple(map(_w_cur_at, range(orbit_len)))

    def _del_cs_subset(sub_r: Tuple[int, ...], inv3_m: int, inv3_m1: int) -> Tuple[float, float, float, float]:
        if not sub_r:
            return (0.0, 0.0, 0.0, 0.0)

        def _term(r_val: int) -> Tuple[float, float, float]:
            rm = (r_val * inv3_m) & mask_b
            rm1 = (r_val * inv3_m1) & mask_b
            a_val = complex(mu_prev[rm & mask_prev])
            b_val = complex(mu_prev[rm1 & mask_prev])
            ph = cmath.exp(two_pi_over * float(rm1))
            d_val = 2.0 * p_val * q0_val * (ph * a_val * b_val.conjugate()).real
            return (d_val, abs(a_val) ** 2, abs(b_val) ** 2)

        terms = tuple(map(_term, sub_r))
        s_del = sum(t[0] for t in terms)
        wa = sum(t[1] for t in terms)
        wb = sum(t[2] for t in terms)
        cs = 2.0 * p_val * q0_val * math.sqrt(wa * wb)
        return (s_del, cs, wa, wb)

    def _del_cs_at(m_idx: int) -> Tuple[float, float]:
        s_del, cs, _, _ = _del_cs_subset(odd_r, inv3_pows[m_idx], inv3_pows[m_idx + 1])
        return (s_del, cs)

    del_cs = tuple(map(_del_cs_at, range(orbit_len)))
    dels = tuple(t[0] for t in del_cs)
    css = tuple(t[1] for t in del_cs)

    def _id_err_m(m_idx: int) -> float:
        rhs = (q0_val * q0_val) * w_prev[m_idx] + (p_val * p_val) * w_prev[m_idx + 1] + dels[m_idx]
        return abs(w_cur[m_idx] - rhs)

    id_err = max(map(_id_err_m, range(orbit_len)))
    inv_m = 1.0 / float(orbit_len)
    e_cur = sum(w_cur) * inv_m
    e_prev = sum(w_prev[:-1]) * inv_m
    del_orb = sum(dels) * inv_m
    cs_orb = sum(css) * inv_m
    flux = (p_val * p_val * inv_m) * (w_prev[-1] - w_prev[0])
    tele_err = abs(e_cur - (rho * e_prev + flux + del_orb))

    del0_div3, cs0_div3, w0_div3, _ = _del_cs_subset(odd_div3, inv3_pows[0], inv3_pows[1])
    del0_cop3, cs0_cop3, w0_cop3, _ = _del_cs_subset(odd_cop3, inv3_pows[0], inv3_pows[1])
    ratios_m = tuple((dels[m_idx] / css[m_idx]) if css[m_idx] > 0.0 else 0.0 for m_idx in range(orbit_len))
    ge1_ratios = ratios_m[1:]

    return {
        "b_len": b_len,
        "k_win": k_win,
        "orbit_len": orbit_len,
        "id_err": id_err,
        "tele_err": tele_err,
        "e_cur": e_cur,
        "e_prev": e_prev,
        "step_ratio": (e_cur / e_prev) if e_prev > 0.0 else 0.0,
        "rho": rho,
        "flux_over_eprev": (flux / e_prev) if e_prev > 0.0 else 0.0,
        "del_orb_over_eprev": (del_orb / e_prev) if e_prev > 0.0 else 0.0,
        "abs_del_orb_over_cs_orb": (abs(del_orb) / cs_orb) if cs_orb > 0.0 else 0.0,
        "signed_del_ratios_m": ratios_m,
        "del0_ratio": ratios_m[0],
        "del0_div3_ratio": (del0_div3 / cs0_div3) if cs0_div3 > 0.0 else 0.0,
        "del0_coprime3_ratio": (del0_cop3 / cs0_cop3) if cs0_cop3 > 0.0 else 0.0,
        "del0_div3_share_w": (w0_div3 / (w0_div3 + w0_cop3)) if (w0_div3 + w0_cop3) > 0.0 else 0.0,
        "del_ge1_max_abs": max(map(abs, ge1_ratios)) if ge1_ratios else 0.0,
        "del_ge1_mean": (sum(ge1_ratios) / float(len(ge1_ratios))) if ge1_ratios else 0.0,
    }

def strict_ballot_three_adic_spectrum(
    l_steps: int,
    m_ones: Optional[int] = None,
) -> Dict[str, object]:
    """Compute #577 strict-ballot 3-adic spectrum on C_{L,m}, 3x+1 vs 3x-1 phase flip, & Mellin CS."""
    if l_steps < 4:
        raise ValueError("strict_ballot_three_adic_spectrum requires l_steps >= 4")
    words = sorted(strict_ballot_words_exact(l_steps), key=lambda row: row[0])
    groups = {m_k: tuple(grp) for m_k, grp in groupby(words, key=lambda row: row[0])}
    chosen_m = max(groups.keys(), key=lambda m_k: (len(groups[m_k]), m_k)) if m_ones is None else m_ones
    grp = groups[chosen_m]
    card_c = len(grp)
    mod3 = 3 ** chosen_m
    inv2_l = pow(1 << l_steps, -1, mod3)
    inv_card = 1.0 / float(card_c)

    def _fill(acc: Tuple[list, list], row: Tuple[int, int, int]) -> Tuple[list, list]:
        bp, bm = acc
        c_val = row[1]
        yp = (c_val * inv2_l) % mod3
        ym = ((-c_val) * inv2_l) % mod3
        bp[yp] += inv_card
        bm[ym] += inv_card
        return (bp, bm)

    buf_p, buf_m = reduce(_fill, grp, ([0.0j] * mod3, [0.0j] * mod3))
    max_mult = round(max(v.real for v in buf_p) * float(card_c))
    fp = radix3_fft(buf_p)
    fm = radix3_fft(buf_m)
    conj_viols = sum(1 for xi in range(mod3) if abs(fp[xi] - fm[xi].conjugate()) > 1e-10)

    unit_xis = tuple(xi for xi in range(1, mod3) if xi % 3 != 0)
    avg_unit_l2 = sum(abs(fp[xi]) ** 2 for xi in unit_xis) / float(len(unit_xis))
    l2_collapse_err = abs(avg_unit_l2 - inv_card)

    xi_spike = pow(2, max(0, l_steps - 2), mod3)
    fp_spike = fp[xi_spike]
    fm_spike = fm[xi_spike]

    # Exact 3-adic Mellin DFT of |fp(xi)|^2 over (Z/3^m Z)^x = <2> and short-box CS.
    ord3 = 2 * (3 ** (chosen_m - 1))
    u_pows = tuple(
        accumulate(
            repeat(2, ord3 - 1),
            lambda a, b: (a * b) % mod3,
            initial=1,
        )
    )
    u_vals = tuple(complex(abs(fp[r_u]) ** 2, 0.0) for r_u in u_pows)
    e_hat_3 = three_adic_unit_dft(u_vals)
    inv_ord3_sq = 1.0 / float(ord3 * ord3)
    s4_all = sum(abs(v) ** 2 for v in e_hat_3) * inv_ord3_sq
    s4_top = sum(abs(e_hat_3[u]) ** 2 for u in range(ord3) if u % 3 != 0) * inv_ord3_sq
    s4_top_share = (s4_top / s4_all) if s4_all > 0.0 else 0.0

    # Short #564 target box y in [0, ceil(3^m / 2^{k_3})) restricted to 3 nmid y (unit coset).
    k3 = max(2, l_steps // 4)
    box_hi = max(1, (mod3 + (1 << k3) - 1) // (1 << k3))
    box_units = tuple(y_v for y_v in range(1, box_hi) if y_v % 3 != 0)
    ind_3 = tuple(1.0 + 0.0j if (r_u < box_hi) else 0.0j for r_u in u_pows)
    c_hat_3 = three_adic_unit_dft(ind_3)
    top_u3 = tuple(u for u in range(ord3) if u % 3 != 0)
    cs3_top = math.sqrt(
        sum(abs(e_hat_3[u]) ** 2 for u in top_u3) * sum(abs(c_hat_3[u]) ** 2 for u in top_u3)
    ) * inv_ord3_sq
    main_box = (float(len(box_units)) / float(ord3)) * (e_hat_3[0].real / float(ord3))
    box_hits = sum(1 for _, c_val, _ in grp if ((c_val * inv2_l) % mod3) < box_hi)
    win3 = tuple(xi for xi in range(1, min(mod3, 1 << k3)) if xi % 3 != 0)
    l1_short_win = sum(abs(fp[xi]) for xi in win3)

    return {
        "l_steps": l_steps,
        "m_ones": chosen_m,
        "card_c": card_c,
        "mod3": mod3,
        "max_mult": max_mult,
        "avg_unit_l2": avg_unit_l2,
        "inv_card": inv_card,
        "l2_collapse_err": l2_collapse_err,
        "conj_viols": conj_viols,
        "xi_spike": xi_spike,
        "fp_spike_real": fp_spike.real,
        "fp_spike_imag": fp_spike.imag,
        "fm_spike_real": fm_spike.real,
        "fm_spike_imag": fm_spike.imag,
        "spike_amp": abs(fp_spike),
        "s4_top_share": s4_top_share,
        "k3": k3,
        "box_hits": box_hits,
        "main_box": main_box,
        "cs3_top": cs3_top,
        "cs3_over_main": (cs3_top / main_box) if main_box > 0.0 else 0.0,
        "l1_short_win": l1_short_win,
    }

def v3_weighted_lyapunov_step(
    mu_prev: Sequence[complex],
    mu_cur: Sequence[complex],
    b_len: int,
    k_win: int,
    lam: float = 0.5,
    p_val: float = CRAMER_TILT.p,
) -> Dict[str, object]:
    """Evaluate `v_3(r)`-weighted 3-adic-norm Lyapunov potential `V_n(lambda, k)` & `j=0` teleportation flux."""
    if b_len < 4 or k_win < 1 or not (0.0 < lam < 1.0):
        raise ValueError("v3_weighted_lyapunov_step requires b_len >= 4, k_win >= 1, 0 < lam < 1")
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    mask_prev = (1 << (b_len - 1)) - 1
    inv3 = pow(3, -1, mod_b)
    q0_val = 1.0 - p_val
    two_pi_over = 2j * math.pi / float(mod_b)
    odd_r = tuple(range(1, 1 << k_win, 2))
    odd_j0 = tuple(filter(lambda r_val: (r_val % 3) != 0, odd_r))
    odd_ge1 = tuple(filter(lambda r_val: (r_val % 3) == 0, odd_r))

    def _wt(r_val: int) -> float:
        return lam ** v3(r_val, k_win + 1)

    v_cur_ge1 = sum(_wt(r_val) * (abs(complex(mu_cur[r_val & mask_b])) ** 2) for r_val in odd_ge1)
    v_prev_ge1 = sum(_wt(r_val) * (abs(complex(mu_prev[r_val & mask_prev])) ** 2) for r_val in odd_ge1)
    w_cur_j0 = sum(abs(complex(mu_cur[r_val & mask_b])) ** 2 for r_val in odd_j0)
    w_prev_j0 = sum(abs(complex(mu_prev[r_val & mask_prev])) ** 2 for r_val in odd_j0)
    v_cur = v_cur_ge1 + w_cur_j0
    v_prev = v_prev_ge1 + w_prev_j0

    def _j0_term(r_val: int) -> Tuple[float, float]:
        r_tele = (r_val * inv3) & mask_b
        a_val = complex(mu_prev[r_val & mask_prev])
        b_val = complex(mu_prev[r_tele & mask_prev])
        ph = cmath.exp(two_pi_over * float(r_tele))
        d_val = 2.0 * p_val * q0_val * (ph * a_val * b_val.conjugate()).real
        return (abs(b_val) ** 2, d_val)

    j0_terms = tuple(map(_j0_term, odd_j0))
    w_prev_tele = sum(t[0] for t in j0_terms)
    delta_j0 = sum(t[1] for t in j0_terms)

    contraction_rate = q0_val + p_val * lam
    j0_id_rhs = (q0_val * q0_val) * w_prev_j0 + (p_val * p_val) * w_prev_tele + delta_j0
    j0_id_err = abs(w_cur_j0 - j0_id_rhs)
    ge1_rhs = q0_val * v_prev_ge1 + p_val * lam * v_prev
    ge1_bound_viol = 0 if v_cur_ge1 <= ge1_rhs + 1e-12 else 1
    tele_flux = (p_val * p_val) * w_prev_tele + delta_j0
    j0_slack = p_val * q0_val * w_prev_j0
    net_flux = tele_flux - j0_slack
    total_rhs = contraction_rate * v_prev + net_flux
    total_bound_viol = 0 if v_cur <= total_rhs + 1e-12 else 1
    effective_k_ceiling_over_b = (
        -math.log2(contraction_rate) / (LOG2_DIV_LOG3 * math.log2(1.0 / lam))
    )
    cs_j0 = 2.0 * p_val * q0_val * math.sqrt(max(0.0, w_prev_j0 * w_prev_tele))

    return {
        "b_len": b_len,
        "k_win": k_win,
        "lam": lam,
        "contraction_rate": contraction_rate,
        "step_ratio": (v_cur / v_prev) if v_prev > 0.0 else 0.0,
        "v_cur": v_cur,
        "v_prev": v_prev,
        "v_cur_ge1": v_cur_ge1,
        "v_prev_ge1": v_prev_ge1,
        "w_cur_j0": w_cur_j0,
        "w_prev_j0": w_prev_j0,
        "w_prev_tele": w_prev_tele,
        "w_tele_over_w_j0": (w_prev_tele / w_prev_j0) if w_prev_j0 > 0.0 else 0.0,
        "delta_j0": delta_j0,
        "delta_j0_over_cs": (delta_j0 / cs_j0) if cs_j0 > 0.0 else 0.0,
        "tele_flux": tele_flux,
        "j0_slack": j0_slack,
        "net_flux": net_flux,
        "net_flux_over_vprev": (net_flux / v_prev) if v_prev > 0.0 else 0.0,
        "effective_k_ceiling_over_b": effective_k_ceiling_over_b,
        "ge1_bound_viol": ge1_bound_viol,
        "j0_id_err": j0_id_err,
        "total_bound_viol": total_bound_viol,
    }

def syracuse_ballot_three_adic_spectrum(
    m_odd: int,
    a_max_tao: Optional[int] = None,
) -> Dict[str, object]:
    """Compute Tao geometric renewal `Syr_M` & strict Syracuse ballot `B_M^{syr}` 3-adic spectra & Mellin CS."""
    if m_odd < 3:
        raise ValueError("syracuse_ballot_three_adic_spectrum requires m_odd >= 3")
    mod3 = 3 ** m_odd
    s_max = int(math.floor(float(m_odd) * LOG2_3))
    a_lim_tao = (2 * m_odd) if a_max_tao is None else a_max_tao
    max_a = max(a_lim_tao, s_max) + 1
    inv2 = pow(2, -1, mod3)
    inv2_pows = tuple(
        accumulate(repeat(inv2, max_a), lambda a, b: (a * b) % mod3, initial=1)
    )

    # 1. Tao geometric renewal measure Syr_M (truncated to a in 1..a_lim_tao, normalised).
    tao_norm = 1.0 - (0.5 ** a_lim_tao)
    tao_weights = tuple((0.5 ** a_v) / tao_norm for a_v in range(1, a_lim_tao + 1))

    def _tao_step(dist: Tuple[float, ...], _step: int) -> Tuple[float, ...]:
        nz = tuple(filter(lambda pair: pair[1] > 0.0, enumerate(dist)))
        buf = [0.0] * mod3

        def _acc(b: list, item: Tuple[Tuple[int, float], Tuple[int, float]]) -> list:
            (y_val, prob), (a_val, wt) = item
            y_nxt = ((3 * y_val + 1) * inv2_pows[a_val]) % mod3
            b[y_nxt] += prob * wt
            return b

        out_buf = reduce(_acc, product(nz, enumerate(tao_weights, start=1)), buf)
        return tuple(out_buf)

    tao_dist = reduce(_tao_step, range(m_odd), (1.0,) + (0.0,) * (mod3 - 1))

    # 2. Strict Syracuse ballot B_M^{syr}: S_j < j * log_2(3), i.e., 2^{S_j} < 3^j for j = 1..M.
    def _bal_step(
        state: Dict[Tuple[int, int], Tuple[int, float]],
        j_step: int,
    ) -> Dict[Tuple[int, int], Tuple[int, float]]:
        p3_j = 3 ** j_step
        max_sj = sum(1 for _ in takewhile(lambda s_val: (1 << s_val) < p3_j, range(2 * j_step + 4))) - 1
        nxt: Dict[Tuple[int, int], Tuple[int, float]] = {}

        def _acc_b(
            d: Dict[Tuple[int, int], Tuple[int, float]],
            pair: Tuple[Tuple[Tuple[int, int], Tuple[int, float]], int],
        ) -> Dict[Tuple[int, int], Tuple[int, float]]:
            ((s_cur, y_cur), (cnt, wt)), a_val = pair
            s_nxt = s_cur + a_val
            if s_nxt > max_sj:
                return d
            y_nxt = ((3 * y_cur + 1) * inv2_pows[a_val]) % mod3
            key = (s_nxt, y_nxt)
            prev_c, prev_w = d.get(key, (0, 0.0))
            d[key] = (prev_c + cnt, prev_w + wt * (0.5 ** a_val))
            return d

        return reduce(_acc_b, product(state.items(), range(1, max_sj + 1)), nxt)

    final_state = reduce(_bal_step, range(1, m_odd + 1), {(0, 0): (1, 1.0)})
    card_ballot = sum(val[0] for val in final_state.values())
    total_haar = sum(val[1] for val in final_state.values())
    s_mean_haar = sum(float(key[0]) * val[1] for key, val in final_state.items()) / total_haar

    def _collapse(idx_fn: Callable[[Tuple[int, float]], float], norm_val: float) -> Tuple[float, ...]:
        def _acc_y(buf: list, item: Tuple[Tuple[int, int], Tuple[int, float]]) -> list:
            buf[item[0][1]] += idx_fn(item[1]) / norm_val
            return buf

        return tuple(reduce(_acc_y, final_state.items(), [0.0] * mod3))

    bal_unif_dist = _collapse(lambda v: float(v[0]), float(card_ballot))
    bal_haar_dist = _collapse(lambda v: float(v[1]), total_haar)

    # Exact brute-force word enumeration verification at small m_odd <= 4.
    if m_odd <= 4:
        p3_prefix = tuple(3 ** j for j in range(1, m_odd + 1))

        def _enum_acc(buf: Tuple[list, list, int, float], vec: Tuple[int, ...]) -> Tuple[list, list, int, float]:
            sums = tuple(accumulate(vec))
            if not all((1 << sums[idx]) < p3_prefix[idx] for idx in range(m_odd)):
                return buf
            y_fin = reduce(
                lambda y_c, a_v: ((3 * y_c + 1) * inv2_pows[a_v]) % mod3,
                vec,
                0,
            )
            ub, hb, cnt, htot = buf
            wt_h = 0.5 ** sums[-1]
            ub[y_fin] += 1.0
            hb[y_fin] += wt_h
            return (ub, hb, cnt + 1, htot + wt_h)

        u_raw, h_raw, cnt_chk, htot_chk = reduce(
            _enum_acc,
            product(range(1, s_max + 1), repeat=m_odd),
            ([0.0] * mod3, [0.0] * mod3, 0, 0.0),
        )
        dp_word_viols = (
            (0 if cnt_chk == card_ballot else 1)
            + (0 if max(abs(u_raw[y] / float(cnt_chk) - bal_unif_dist[y]) for y in range(mod3)) <= 1e-12 else 1)
            + (0 if max(abs(h_raw[y] / htot_chk - bal_haar_dist[y]) for y in range(mod3)) <= 1e-12 else 1)
        )
    else:
        dp_word_viols = 0

    bal_minus_dist = tuple(bal_haar_dist[(mod3 - y) % mod3] for y in range(mod3))
    f_tao = radix3_fft(tuple(complex(x, 0.0) for x in tao_dist))
    f_unif = radix3_fft(tuple(complex(x, 0.0) for x in bal_unif_dist))
    f_haar = radix3_fft(tuple(complex(x, 0.0) for x in bal_haar_dist))
    f_minus = radix3_fft(tuple(complex(x, 0.0) for x in bal_minus_dist))

    conj_viols = sum(1 for xi in range(mod3) if abs(f_haar[xi] - f_minus[xi].conjugate()) > 1e-10)
    parseval_tao_err = abs((sum(abs(v) ** 2 for v in f_tao) / float(mod3)) - sum(p * p for p in tao_dist))
    parseval_haar_err = abs((sum(abs(v) ** 2 for v in f_haar) / float(mod3)) - sum(p * p for p in bal_haar_dist))
    parseval_viols = (0 if parseval_tao_err <= 1e-10 else 1) + (0 if parseval_haar_err <= 1e-10 else 1)

    unit_xis = tuple(xi for xi in range(1, mod3) if xi % 3 != 0)
    tao_unit_linf = max(abs(f_tao[xi]) for xi in unit_xis)
    bal_unif_unit_linf = max(abs(f_unif[xi]) for xi in unit_xis)
    bal_haar_unit_linf = max(abs(f_haar[xi]) for xi in unit_xis)
    bal_haar_unit_l2_avg = sum(abs(f_haar[xi]) ** 2 for xi in unit_xis) / float(len(unit_xis))

    # #564 short-interval 3-adic Mellin top-shell CS comparison between Tao Syr_M & strict ballot.
    ord3 = 2 * (3 ** (m_odd - 1))
    u_pows = tuple(accumulate(repeat(2, ord3 - 1), lambda a, b: (a * b) % mod3, initial=1))
    k3 = max(2, s_max // 4)
    box_hi = max(1, (mod3 + (1 << k3) - 1) // (1 << k3))
    box_units_cnt = sum(1 for y_v in range(1, box_hi) if y_v % 3 != 0)
    ind_3 = tuple(1.0 + 0.0j if (r_u < box_hi) else 0.0j for r_u in u_pows)
    c_hat_3 = three_adic_unit_dft(ind_3)
    top_u3 = tuple(u for u in range(ord3) if u % 3 != 0)
    c_top_sq = sum(abs(c_hat_3[u]) ** 2 for u in top_u3)
    inv_ord3_sq = 1.0 / float(ord3 * ord3)

    def _mellin_cs_ratio(f_spec: Sequence[complex]) -> Tuple[float, float, float]:
        u_vals = tuple(complex(abs(f_spec[r_u]) ** 2, 0.0) for r_u in u_pows)
        e_hat_3 = three_adic_unit_dft(u_vals)
        e_all_sq = sum(abs(v) ** 2 for v in e_hat_3)
        e_top_sq = sum(abs(e_hat_3[u]) ** 2 for u in top_u3)
        cs3 = math.sqrt(e_top_sq * c_top_sq) * inv_ord3_sq
        main_b = (float(box_units_cnt) / float(ord3)) * (e_hat_3[0].real / float(ord3))
        s4_top_sh = (e_top_sq / e_all_sq) if e_all_sq > 0.0 else 0.0
        return (cs3 / main_b if main_b > 0.0 else 0.0, s4_top_sh, cs3)

    cs3_ratio_tao, s4_top_tao, cs3_tao = _mellin_cs_ratio(f_tao)
    cs3_ratio_unif, s4_top_unif, cs3_unif = _mellin_cs_ratio(f_unif)
    cs3_ratio_haar, s4_top_haar, cs3_haar = _mellin_cs_ratio(f_haar)

    return {
        "m_odd": m_odd,
        "mod3": mod3,
        "s_max": s_max,
        "card_ballot": card_ballot,
        "s_mean_haar": s_mean_haar,
        "dp_word_viols": dp_word_viols,
        "parseval_viols": parseval_viols,
        "conj_viols": conj_viols,
        "tao_unit_linf": tao_unit_linf,
        "bal_unif_unit_linf": bal_unif_unit_linf,
        "bal_haar_unit_linf": bal_haar_unit_linf,
        "bal_haar_unit_l2_avg": bal_haar_unit_l2_avg,
        "s4_top_tao": s4_top_tao,
        "s4_top_unif": s4_top_unif,
        "s4_top_haar": s4_top_haar,
        "cs3_tao": cs3_tao,
        "cs3_unif": cs3_unif,
        "cs3_haar": cs3_haar,
        "cs3_over_main_tao": cs3_ratio_tao,
        "cs3_over_main_unif": cs3_ratio_unif,
        "cs3_over_main_haar": cs3_ratio_haar,
    }

def krasikov_mod3_backward_and_return_profile(
    shell_b: int,
    l_steps: int,
    a_val: int = 3,
    c_val: int = 1,
    mod3_pow: int = 3,
) -> Dict[str, object]:
    """Audit signed strict-ballot non-return `y_t >= x0 + 1` and Krasikov-Lagarias mod-`3^a` backward balance."""
    if shell_b < 2 or l_steps < 1 or a_val < 3 or (a_val & 1) == 0 or mod3_pow < 1:
        raise ValueError("krasikov_mod3_backward_and_return_profile requires shell_b>=2, l_steps>=1, odd a>=3, mod3_pow>=1")
    lo_b = 1 << shell_b
    hi_b = 1 << (shell_b + 1)
    mod_m = 3 ** mod3_pow
    pow_2 = tuple(1 << t for t in range(l_steps + 1))
    pow_a = tuple(a_val ** m for m in range(l_steps + 1))

    def _trace_seed(x0: int) -> Tuple[bool, bool, bool, float, int, int, int]:
        def _step(
            st: Tuple[int, int, int, bool, frozenset, bool, float, int, int],
            t_idx: int,
        ) -> Tuple[int, int, int, bool, frozenset, bool, float, int, int]:
            y_v, m_v, wc_v, alive, seen, per, min_def, id_v, ret_v = st
            if not alive:
                return st
            if y_v & 1:
                nxt_y = (a_val * y_v + c_val) >> 1
                nxt_m = m_v + 1
                nxt_wc = a_val * wc_v + pow_2[t_idx]
            else:
                nxt_y = y_v >> 1
                nxt_m = m_v
                nxt_wc = wc_v
            t1 = t_idx + 1
            if pow_2[t1] >= pow_a[nxt_m]:
                return (nxt_y, nxt_m, nxt_wc, False, seen, per, min_def, id_v, ret_v)
            lhs = pow_2[t1] * (nxt_y - x0)
            rhs = (pow_a[nxt_m] - pow_2[t1]) * x0 + c_val * nxt_wc
            nxt_id_v = id_v + (1 if lhs != rhs else 0)
            nxt_ret_v = ret_v + (1 if (c_val > 0 and nxt_y <= x0) else 0)
            cur_def = float(nxt_y - x0) / float(x0)
            nxt_min_def = cur_def if cur_def < min_def else min_def
            nxt_per = per or (nxt_y in seen)
            return (nxt_y, nxt_m, nxt_wc, True, seen | {nxt_y}, nxt_per, nxt_min_def, nxt_id_v, nxt_ret_v)

        _, _, _, alive, _, is_per, min_def, id_v, ret_v = reduce(
            _step,
            range(l_steps),
            (x0, 0, 0, True, frozenset((x0,)), False, 1e18, 0, 0),
        )
        return (alive, is_per, (min_def <= 0.0) if alive else False, min_def if alive else 0.0, id_v, ret_v, x0 % mod_m)

    traces = tuple(map(_trace_seed, range(lo_b + 1, hi_b, 2)))
    return_id_viols = sum(item[4] for item in traces)
    pos_nonreturn_viols = sum(item[5] for item in traces)
    surv_traces = tuple(item for item in traces if item[0])
    surv_cnt = len(surv_traces)
    periodic_cnt = sum(1 for item in surv_traces if item[1])
    nonperiodic_cnt = surv_cnt - periodic_cnt
    return_cnt = sum(1 for item in surv_traces if item[2])
    min_signed_return_deficit = min((item[3] for item in surv_traces), default=0.0)

    def _cnt_mod3(acc: Dict[int, int], item: Tuple[bool, bool, bool, float, int, int, int]) -> Dict[int, int]:
        acc[item[6]] = acc.get(item[6], 0) + 1
        return acc

    hist_mod3 = reduce(_cnt_mod3, surv_traces, {r: 0 for r in range(mod_m)})
    unif = 1.0 / float(mod_m)
    mod3_tv = (
        0.5 * sum(abs(float(hist_mod3[r]) / float(surv_cnt) - unif) for r in range(mod_m))
        if surv_cnt > 0
        else 0.0
    )

    # Exact Krasikov-Lagarias mod-`3^a` backward branching matrix `M_c[v, u]`.
    def _build_branch_mat(c_param: int) -> Tuple[Tuple[float, ...], ...]:
        step_lift = mod_m // 3
        inv_a_mod = pow(a_val, -1, mod_m) if (a_val % 3) != 0 else 0

        def _col_vec(u_idx: int) -> Tuple[float, ...]:
            buf = [0.0] * mod_m
            buf[(2 * u_idx) % mod_m] += 1.0
            if a_val == 3:
                if ((2 * u_idx - c_param) % 3) == 0:
                    base_v = ((2 * u_idx - c_param) // 3) % step_lift
                    buf[base_v] += 1.0 / 3.0
                    buf[(base_v + step_lift) % mod_m] += 1.0 / 3.0
                    buf[(base_v + 2 * step_lift) % mod_m] += 1.0 / 3.0
            else:
                odd_v = ((2 * u_idx - c_param) * inv_a_mod) % mod_m
                buf[odd_v] += 1.0
            return tuple(buf)

        cols = tuple(map(_col_vec, range(mod_m)))

        def _row_v(v_idx: int) -> Tuple[float, ...]:
            return tuple(cols[u][v_idx] for u in range(mod_m))

        return tuple(map(_row_v, range(mod_m)))

    mat_c = _build_branch_mat(c_val)
    mat_neg = _build_branch_mat(-c_val)
    f1a_mod3_iso_viols = sum(
        1
        for idx in range(mod_m * mod_m)
        if abs(
            mat_neg[(- (idx // mod_m)) % mod_m][(- (idx % mod_m)) % mod_m]
            - mat_c[idx // mod_m][idx % mod_m]
        )
        > 1e-12
    )

    def _matvec(vec: Tuple[float, ...]) -> Tuple[float, ...]:
        def _dot_row(row: Tuple[float, ...]) -> float:
            return sum(row[c_i] * vec[c_i] for c_i in range(mod_m))

        return tuple(map(_dot_row, mat_c))

    def _pow_iter(vec: Tuple[float, ...], _it: int) -> Tuple[float, ...]:
        nxt = _matvec(vec)
        norm = sum(nxt)
        return tuple(val / norm for val in nxt) if norm > 0.0 else vec

    eig_vec = reduce(_pow_iter, range(32), tuple(unif for _ in range(mod_m)))
    perron_eig = sum(_matvec(eig_vec))

    return {
        "shell_b": shell_b,
        "l_steps": l_steps,
        "a_val": a_val,
        "c_val": c_val,
        "mod3_pow": mod3_pow,
        "return_id_viols": return_id_viols,
        "pos_nonreturn_viols": pos_nonreturn_viols,
        "f1a_mod3_iso_viols": f1a_mod3_iso_viols,
        "surv_cnt": surv_cnt,
        "periodic_cnt": periodic_cnt,
        "nonperiodic_cnt": nonperiodic_cnt,
        "return_cnt": return_cnt,
        "min_signed_return_deficit": min_signed_return_deficit,
        "perron_eig": perron_eig,
        "mod3_tv": mod3_tv,
    }

@dataclass(frozen=True)
class ThreeAdicAnalyzer(BaseDomainAnalyzer):
    """Immutable OOP facade over 3-adic FFT, hybrid 2/3-adic, carry-automaton, and Krasikov operators."""

    @property
    def domain_name(self) -> str:
        return "three_adic"

    radix3_fft = staticmethod(radix3_fft)
    three_adic_unit_dft = staticmethod(three_adic_unit_dft)
    exact_three_adic_syracuse_table = staticmethod(exact_three_adic_syracuse_table)
    exact_three_adic_hamming_table = staticmethod(exact_three_adic_hamming_table)
    hybrid_2adic_3adic_decomposition = staticmethod(hybrid_2adic_3adic_decomposition)
    dual_three_adic_carry_automaton_bits = staticmethod(dual_three_adic_carry_automaton_bits)
    three_power_orbit_energy_step = staticmethod(three_power_orbit_energy_step)
    strict_ballot_three_adic_spectrum = staticmethod(strict_ballot_three_adic_spectrum)
    v3_weighted_lyapunov_step = staticmethod(v3_weighted_lyapunov_step)
    syracuse_ballot_three_adic_spectrum = staticmethod(syracuse_ballot_three_adic_spectrum)
    krasikov_mod3_backward_and_return_profile = staticmethod(krasikov_mod3_backward_and_return_profile)

__all__ = [
    "ThreeAdicAnalyzer",
    "dual_three_adic_carry_automaton_bits",
    "exact_three_adic_hamming_table",
    "exact_three_adic_syracuse_table",
    "hybrid_2adic_3adic_decomposition",
    "krasikov_mod3_backward_and_return_profile",
    "radix3_fft",
    "strict_ballot_three_adic_spectrum",
    "syracuse_ballot_three_adic_spectrum",
    "three_adic_unit_dft",
    "three_power_orbit_energy_step",
    "v3_weighted_lyapunov_step",
]

# APAF Bioinformatics | three_adic_ops.py | Approved | 2026-12-19
