"""Reusable 2-adic Fourier transfer, radix-2 FFT, Gauss sums, Mellin spectra, & D-step operators."""

from __future__ import annotations

from dataclasses import dataclass

import cmath
from functools import reduce
from itertools import accumulate, chain, combinations, repeat
import math
from typing import Dict, Optional, Sequence, Tuple

from .domain_base import BaseDomainAnalyzer
from .grid2d import (
    CRAMER_TILT,
    LOG2_DIV_LOG3,
    signed_mod,
    strict_ballot_words_exact,
    word_c_from_mask,
)
from .models import ParityWord


def odd_shell_l2_closed_form(b_len: int, p_val: float = LOG2_DIV_LOG3) -> float:
    """Return exact closed-form odd-shell L2 energy `(2*p - 1)^2 * (p^2 + (1-p)^2)^(B-1)`."""
    if b_len <= 0:
        return 0.0
    rho = (p_val * p_val) + ((1.0 - p_val) ** 2)
    return ((2.0 * p_val - 1.0) ** 2) * (rho ** (b_len - 1))

def exact_mu_transfer_step(prev_mu: Sequence[complex], p_val: float = LOG2_DIV_LOG3) -> Tuple[complex, ...]:
    """Advance exact Cramér-tilted 2-adic preimage spectrum from `2^(B-1)` to `2^B` loop-free."""
    half = len(prev_mu)
    mod = 2 * half
    mask_half = half - 1
    mask_mod = mod - 1
    inv3 = pow(3, -1, mod)
    q0_val = 1.0 - p_val
    two_pi_over = -2j * math.pi / float(mod)

    def _eval_r(r_val: int) -> complex:
        r0 = r_val & mask_half
        ri = (r_val * inv3) & mask_mod
        return q0_val * prev_mu[r0] + p_val * cmath.exp(two_pi_over * float(ri)) * prev_mu[ri & mask_half]

    return tuple(map(_eval_r, range(mod)))

def exact_mu_table(max_bits: int, p_val: float = LOG2_DIV_LOG3) -> Tuple[Tuple[complex, ...], ...]:
    """Build exact spectrum table `(mu_0, ..., mu_{max_bits})` loop-free via reduce."""
    init: Tuple[Tuple[complex, ...], ...] = ((1.0 + 0.0j,),)

    def _step(acc: Tuple[Tuple[complex, ...], ...], _b: int) -> Tuple[Tuple[complex, ...], ...]:
        return acc + (exact_mu_transfer_step(acc[-1], p_val=p_val),)

    return reduce(_step, range(max_bits), init)

def exact_mu_table_ac(
    b_len: int,
    p_val: float,
    a_val: int,
    c_val: int,
) -> Tuple[complex, ...]:
    """Build exact Cramér-tilted 2-adic spectrum `mu_B^{(a,c)}` at level `b_len` loop-free."""
    q0_val = 1.0 - p_val

    def _step(prev_mu: Tuple[complex, ...], _b: int) -> Tuple[complex, ...]:
        half = len(prev_mu)
        mod = 2 * half
        mask_half = half - 1
        mask_mod = mod - 1
        inv_a = pow(a_val, -1, mod)
        two_pi_over = -2j * math.pi / float(mod)

        def _eval_r(r_val: int) -> complex:
            r0 = r_val & mask_half
            ri = (r_val * inv_a) & mask_mod
            ang = (c_val * ri) & mask_mod
            return q0_val * prev_mu[r0] + p_val * cmath.exp(two_pi_over * float(ang)) * prev_mu[ri & mask_half]

        return tuple(map(_eval_r, range(mod)))

    return reduce(_step, range(b_len), (1.0 + 0.0j,))

def exact_mu_single_r(b_len: int, r_val: int, p_val: float = LOG2_DIV_LOG3) -> complex:
    """Evaluate exact Cramér-tilted 2-adic spectrum `mu_B(r)` in O(B^2) time without FFT."""
    if b_len <= 0:
        return 1.0 + 0.0j
    mod = 1 << b_len
    inv3 = pow(3, -1, mod)
    q0_val = 1.0 - p_val
    two_pi_over = 2j * math.pi / float(mod)
    init_dp = [1.0 + 0.0j] * (b_len + 2)

    def _step_t(dp_cur: list, t_idx: int) -> list:
        pow2_t = 1 << t_idx

        def _step_j(acc: Tuple[list, int], j_val: int) -> Tuple[list, int]:
            ndp, p_inv3 = acc
            p_inv3_nxt = (p_inv3 * inv3) % mod
            ang = (-r_val * pow2_t * p_inv3_nxt) % mod
            ndp[j_val] = q0_val * dp_cur[j_val] + p_val * cmath.exp(two_pi_over * float(ang)) * dp_cur[j_val + 1]
            return (ndp, p_inv3_nxt)

        ndp_out, _ = reduce(_step_j, range(t_idx + 1), ([0.0j] * (b_len + 2), 1))
        return ndp_out

    final_dp = reduce(_step_t, range(b_len - 1, -1, -1), init_dp)
    return complex(final_dp[0])

def block_coset_collision_msq(length: int, d_ones: int, v_val: int) -> float:
    """Return exact `2^(L-v)`-coset collision mean square `sum C(L-v,d1) C(v,d-d1)^2 / C(L,d)^2`."""
    if d_ones < 0 or d_ones > length or v_val < 0 or v_val > length:
        return 0.0
    total_card = math.comb(length, d_ones)
    pref_len = length - v_val
    d1_lo = max(0, d_ones - v_val)
    d1_hi = min(pref_len, d_ones)

    def _term(d1: int) -> int:
        return math.comb(pref_len, d1) * (math.comb(v_val, d_ones - d1) ** 2)

    coll_num = sum(map(_term, range(d1_lo, d1_hi + 1)))
    return float(coll_num) / float(total_card * total_card)

def hamming_slice_table(
    max_bits: int,
) -> Tuple[Tuple[Tuple[complex, ...], ...], ...]:
    """Build exact unnormalised Hamming-slice spectra `S_{B, m}(r)` for `B = 0..max_bits` loop-free."""
    init: Tuple[Tuple[Tuple[complex, ...], ...], ...] = (((1.0 + 0.0j,),),)

    def _step(
        acc: Tuple[Tuple[Tuple[complex, ...], ...], ...],
        b_len: int,
    ) -> Tuple[Tuple[Tuple[complex, ...], ...], ...]:
        prev = acc[-1]
        mod = 1 << b_len
        half = 1 << (b_len - 1)
        mask_mod = mod - 1
        mask_half = half - 1
        inv3 = pow(3, -1, mod)
        two_pi_neg = -2j * math.pi / float(mod)
        phases = tuple(cmath.exp(two_pi_neg * float((r * inv3) & mask_mod)) for r in range(mod))
        inv3_idx = tuple(((r * inv3) & mask_mod) & mask_half for r in range(mod))

        def _eval_m(m_ones: int) -> Tuple[complex, ...]:
            p0 = prev[m_ones] if m_ones < b_len else None
            p1 = prev[m_ones - 1] if m_ones > 0 else None
            if p0 is not None and p1 is not None:
                return tuple(
                    p0[r & mask_half] + phases[r] * p1[inv3_idx[r]]
                    for r in range(mod)
                )
            if p0 is not None:
                return tuple(p0[r & mask_half] for r in range(mod))
            if p1 is not None:
                return tuple(phases[r] * p1[inv3_idx[r]] for r in range(mod))
            return (0.0j,) * mod

        cur_row = tuple(map(_eval_m, range(b_len + 1)))
        return acc + (cur_row,)

    return reduce(_step, range(1, max_bits + 1), init)

def weighted_hamming_v_table(
    htbl: Tuple[Tuple[Tuple[complex, ...], ...], ...],
    p_val: float = LOG2_DIV_LOG3,
) -> Tuple[Tuple[float, ...], ...]:
    """Compute binomial-weighted Hamming generating energy `V_B(r)` across all `B` loop-free."""
    q0_val = 1.0 - p_val

    def _eval_b(b_len: int) -> Tuple[float, ...]:
        mod = 1 << b_len
        row = htbl[b_len]
        weights = tuple((p_val ** m) * (q0_val ** (b_len - m)) for m in range(b_len + 1))

        def _eval_r(r_val: int) -> float:
            return sum(
                weights[m] * (abs(row[m][r_val]) ** 2)
                for m in range(b_len + 1)
            )

        return tuple(map(_eval_r, range(mod)))

    return tuple(map(_eval_b, range(len(htbl))))

def coset_energy_q_table(
    mu_b: Sequence[complex],
    b_len: int,
    l_bits: int,
) -> Tuple[float, ...]:
    """Compute multiplicative coset-summed energy `Q_{B, L}(a)` over `m == a (mod 2^L)` loop-free."""
    if b_len < 2 or l_bits < 0 or l_bits > (b_len - 2):
        return ()
    mod_b = 1 << b_len
    n_ord = 1 << (b_len - 2)
    mod_l = 1 << l_bits
    mask_l = mod_l - 1
    mask_b = mod_b - 1

    def _step(acc: Tuple[list, int], m_idx: int) -> Tuple[list, int]:
        buf, r_cur = acc
        buf[m_idx & mask_l] += abs(mu_b[r_cur]) ** 2
        return (buf, (r_cur * 3) & mask_b)

    q_buf, _ = reduce(_step, range(n_ord), ([0.0] * mod_l, 1))
    return tuple(q_buf)

def radix2_fft(vec: Sequence[complex]) -> Tuple[complex, ...]:
    """Evaluate exact forward DFT `sum_m vec[m] e(t m / N)` for `N = 2^k` loop-free."""
    n_len = len(vec)
    if n_len <= 1:
        return tuple(complex(x) for x in vec)
    n_bits = n_len.bit_length() - 1
    if (1 << n_bits) != n_len:
        raise ValueError("radix2_fft requires power-of-two input length")

    def _bitrev_step(rev: Tuple[int, ...], _b: int) -> Tuple[int, ...]:
        even_p = tuple(map(lambda x: 2 * x, rev))
        odd_p = tuple(map(lambda x: 2 * x + 1, rev))
        return even_p + odd_p

    bitrev_idx = reduce(_bitrev_step, range(n_bits), (0,))
    init_buf = tuple(complex(vec[idx]) for idx in bitrev_idx)

    def _stage(buf: Tuple[complex, ...], st: int) -> Tuple[complex, ...]:
        half = 1 << st
        mask_half = half - 1
        step = half << 1
        ang = 2j * math.pi / float(step)
        twiddles = tuple(cmath.exp(ang * float(k)) for k in range(half))

        def _bfly(idx: int) -> complex:
            k_val = idx & mask_half
            tw = twiddles[k_val]
            if (idx >> st) & 1:
                return buf[idx - half] - tw * buf[idx]
            return buf[idx] + tw * buf[idx + half]

        return tuple(map(_bfly, range(n_len)))

    return reduce(_stage, range(n_bits), init_buf)

def mellin_alpha_crit(delta: float, p_val: float = LOG2_DIV_LOG3) -> Tuple[float, float]:
    """Return exact `(alpha_crit_mu, alpha_crit_V)` unconditional bit-clearance fractions for `k = delta*B`."""
    q0_val = 1.0 - p_val
    rho = (p_val * p_val) + (q0_val * q0_val)
    log2_rho = math.log2(rho)
    alpha_mu = (-log2_rho - 0.5 * delta) / (0.5 * (1.0 - log2_rho))
    h2_p = -p_val * math.log2(p_val) - q0_val * math.log2(q0_val)
    c_v = 2.0 * math.log2(math.sqrt(p_val) + math.sqrt(q0_val))
    alpha_v = (h2_p - 0.5 * delta) / (0.5 * (1.0 + c_v))
    return (alpha_mu, alpha_v)

def linear_mellin_even_odd(
    mu_b: Sequence[complex],
    b_len: int,
) -> Tuple[Tuple[complex, ...], Tuple[complex, ...]]:
    """Return normalised `(F_even, F_odd)` linear Mellin transforms on `(Z/2^B Z)^x` loop-free."""
    if b_len < 2:
        return ((), ())
    mod_b = 1 << b_len
    n_ord = 1 << (b_len - 2)
    mask_b = mod_b - 1

    def _step(acc: Tuple[list, list, int], _m: int) -> Tuple[list, list, int]:
        ev_buf, od_buf, r_cur = acc
        val = mu_b[r_cur]
        ev_buf.append(complex(val.real, 0.0))
        od_buf.append(complex(0.0, val.imag))
        return (ev_buf, od_buf, (r_cur * 3) & mask_b)

    ev_vec, od_vec, _ = reduce(_step, range(n_ord), ([], [], 1))
    inv_n = 1.0 / float(n_ord)
    f_even = tuple(map(lambda v: v * inv_n, radix2_fft(ev_vec)))
    f_odd = tuple(map(lambda v: v * inv_n, radix2_fft(od_vec)))
    return (f_even, f_odd)

def interval_fourier_coeff(mod_n: int, start: int, width: int, r_val: int) -> complex:
    """Return normalised Fourier coefficient `(1/mod_n) * sum_{x in [start, start+width)} e(-r*x/mod_n)`."""
    if width <= 0 or mod_n <= 0:
        return 0.0 + 0.0j
    r_red = r_val % mod_n
    if r_red == 0:
        return complex(float(width) / float(mod_n), 0.0)
    ang = -2.0 * math.pi * float(r_red) / float(mod_n)
    z = cmath.exp(1j * ang)
    z_s = cmath.exp(1j * ang * float(start % mod_n))
    z_w = cmath.exp(1j * ang * float(width % mod_n))
    return (z_s * (1.0 - z_w) / (1.0 - z)) / float(mod_n)

def two_block_yz_fourier_pair(
    n1: int,
    n2: int,
    m1: int,
    m2: Optional[int] = None,
) -> Tuple[Tuple[complex, ...], Tuple[complex, ...], int, int]:
    """Return `(hat_y, hat_z, count_w1, count_w2)` on `Z/2^n2 Z` for 2-block decoupling."""
    mod2 = 1 << n2
    mask2 = mod2 - 1
    mod3 = 3 ** m1
    inv2_n1 = pow((1 << n1) % mod3, -1, mod3) if m1 > 0 else 1

    def _c_from_pos(pos_tuple: Tuple[int, ...]) -> int:
        return reduce(lambda acc, pos: acc * 3 + (1 << pos), pos_tuple, 0)

    cnt1 = math.comb(n1, m1)
    inv_cnt1 = 1.0 / float(cnt1) if cnt1 > 0 else 0.0
    y_probs = [0.0] * mod2

    def _add_y(buf: list, pos_tuple: Tuple[int, ...]) -> list:
        c1 = _c_from_pos(pos_tuple)
        y1 = ((inv2_n1 * c1) % mod3) if m1 > 0 else 0
        buf[y1 & mask2] += inv_cnt1
        return buf

    y_dist = reduce(_add_y, combinations(range(n1), m1), y_probs)
    fft_y = radix2_fft(tuple(complex(v, 0.0) for v in y_dist))
    hat_y = tuple(v.conjugate() for v in fft_y)

    if m2 is None:
        hat_z = exact_mu_table(n2, p_val=CRAMER_TILT.p)[n2]
        return (hat_y, hat_z, cnt1, 1 << n2)

    cnt2 = math.comb(n2, m2)
    inv_cnt2 = 1.0 / float(cnt2) if cnt2 > 0 else 0.0
    inv3_m2 = pow(pow(3, m2, mod2), -1, mod2) if m2 > 0 else 1
    z_probs = [0.0] * mod2

    def _add_z(buf: list, pos_tuple: Tuple[int, ...]) -> list:
        c2 = _c_from_pos(pos_tuple)
        z2 = (-inv3_m2 * c2) & mask2
        buf[z2] += inv_cnt2
        return buf

    z_dist = reduce(_add_z, combinations(range(n2), m2), z_probs)
    fft_z = radix2_fft(tuple(complex(v, 0.0) for v in z_dist))
    hat_z = tuple(v.conjugate() for v in fft_z)
    return (hat_y, hat_z, cnt1, cnt2)

def strict_ballot_conductor_spectrum(b_len: int) -> Dict[str, object]:
    """Return full multi-shell Dirichlet conductor spectrum across `L = 1..B-2` for `C_B`."""
    words = strict_ballot_words_exact(b_len)
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    n_ord = 1 << (b_len - 2)
    k_win = b_len // 2
    inv_n = 1.0 / float(len(words))
    mod4_all_three = all((item[2] & 3) == 3 for item in words)

    def _add_z(buf: list, item: Tuple[int, int, int]) -> list:
        buf[item[2]] += inv_n
        return buf

    prob_vec = reduce(_add_z, words, [0.0] * mod_b)
    fft_c = radix2_fft(tuple(complex(v, 0.0) for v in prob_vec))
    hat_mu = tuple(v.conjugate() for v in fft_c)

    def _dlog_step(acc: Tuple[list, Dict[int, int], int], m_idx: int) -> Tuple[list, Dict[int, int], int]:
        vals, dlog, r_cur = acc
        vals.append(abs(hat_mu[r_cur]) ** 2)
        dlog[r_cur] = m_idx
        dlog[(mod_b - r_cur) & mask_b] = m_idx
        return (vals, dlog, (r_cur * 3) & mask_b)

    f_sq_list, dlog_pm, _ = reduce(_dlog_step, range(n_ord), ([], {}, 1))
    f_sq = tuple(f_sq_list)
    argmax_m = max(range(n_ord), key=lambda m_idx: f_sq[m_idx])
    max_f_sq = f_sq[argmax_m]
    argmax_r = pow(3, argmax_m, mod_b)

    e_hat = radix2_fft(tuple(complex(x, 0.0) for x in f_sq))
    ind_buf = [0.0] * n_ord

    def _mark_ind(buf: list, r_val: int) -> list:
        buf[dlog_pm[r_val]] += 1.0
        return buf

    c_hat = radix2_fft(tuple(complex(x, 0.0) for x in reduce(_mark_ind, range(1, 1 << k_win, 2), ind_buf)))

    def _eval_shell(l_shell: int) -> Dict[str, object]:
        step_u = 1 << ((b_len - 2) - l_shell)
        u_shell = range(step_u, n_ord, 2 * step_u)
        e_shell_sq = sum(abs(e_hat[u]) ** 2 for u in u_shell)
        c_shell_sq = sum(abs(c_hat[u]) ** 2 for u in u_shell)
        s4_diff_l = 2.0 * e_shell_sq / float(n_ord)
        cs_val_l = math.sqrt(e_shell_sq * c_shell_sq) / float(n_ord)
        return {
            "shell_l": l_shell,
            "conductor_exp": l_shell + 2,
            "s4_diff_l": s4_diff_l,
            "cs_val_l": cs_val_l,
        }

    shell_rows = tuple(map(_eval_shell, range(1, b_len - 1)))
    s4_odd = sum(x * x for x in f_sq)
    return {
        "B": b_len,
        "k_win": k_win,
        "ballot_count": len(words),
        "mod4_all_three": mod4_all_three,
        "s4_odd": s4_odd,
        "max_f_sq": max_f_sq,
        "argmax_m": argmax_m,
        "argmax_r": argmax_r,
        "shell_rows": shell_rows,
        "top_s4_diff": shell_rows[-1]["s4_diff_l"] if shell_rows else 0.0,
        "second_s4_diff": shell_rows[-2]["s4_diff_l"] if len(shell_rows) >= 2 else 0.0,
        "third_s4_diff": shell_rows[-3]["s4_diff_l"] if len(shell_rows) >= 3 else 0.0,
    }

def dlog_shell_reps(b_len: int, gen: int = 3) -> Tuple[Tuple[int, ...], Dict[int, int]]:
    """Return `(reps[m], dlog_pm)` generated by `gen` on `(Z/2^B Z)^x / {+-1}` loop-free."""
    mod_b = 1 << b_len
    n_ord = 1 << max(0, b_len - 2)
    mask_b = mod_b - 1

    def _step(acc: Tuple[list, Dict[int, int], int], m_idx: int) -> Tuple[list, Dict[int, int], int]:
        reps, dlog, r_cur = acc
        reps.append(r_cur)
        dlog[r_cur] = m_idx
        dlog[(mod_b - r_cur) & mask_b] = m_idx
        return (reps, dlog, (r_cur * gen) & mask_b)

    reps, dlog, _ = reduce(_step, range(n_ord), ([], {}, 1))
    return (tuple(reps), dlog)


def dlog_g5_shell(b_len: int) -> Tuple[Tuple[int, ...], Dict[int, int]]:
    """Return `(reps_5[m], dlog_pm)` generated by `5` on `(Z/2^B Z)^x / {+-1}` loop-free."""
    return dlog_shell_reps(b_len, gen=5)


def match_odd_multiple_spike(r_val: int, b_len: int) -> Optional[Tuple[int, int, int]]:
    """Decompose `r_val (mod 2^B)` as `a * 3^m (mod 2^B)` with minimal small odd `|a| <= 255`."""
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    p3_limit = min(b_len + 1, 16)

    def _scan_m(best: Optional[Tuple[int, int, int]], m_exp: int) -> Optional[Tuple[int, int, int]]:
        inv3m = pow(pow(3, m_exp, mod_b), -1, mod_b)
        a_cand = signed_mod((r_val * inv3m) & mask_b, mod_b)
        if abs(a_cand) <= 255 and (a_cand & 1):
            key_new = (abs(a_cand), m_exp, a_cand)
            if best is None or key_new < (abs(best[0]), best[1], best[0]):
                return (a_cand, m_exp, r_val)
        return best

    return reduce(_scan_m, range(p3_limit), None)


def two_adic_gauss_sum_table(
    b_len: int,
    sign: int = 1,
    even_char: bool = True,
) -> Tuple[complex, ...]:
    """Return exact 2-adic Gauss sums `tau(conj(chi_a), sign, 2^B)` across `a in 0..2^(B-2)-1`."""
    if b_len < 3:
        raise ValueError("two_adic_gauss_sum_table requires b_len >= 3")
    mod_b = 1 << b_len
    reps, _ = dlog_shell_reps(b_len)
    ang_unit = 2.0 * math.pi / float(mod_b)
    sgn_f = float(sign)

    def _entry(r_val: int) -> complex:
        ang = ang_unit * float(r_val)
        if even_char:
            return complex(2.0 * math.cos(ang), 0.0)
        return complex(0.0, 2.0 * sgn_f * math.sin(ang))

    vec_conj = tuple(_entry(r_val).conjugate() for r_val in reps)
    fft_c = radix2_fft(vec_conj)
    return tuple(v.conjugate() for v in fft_c)

def shifted_cross_spectrum_table(
    mu_tbl: Sequence[Tuple[complex, ...]],
    max_delta: int = 4,
    p_val: float = LOG2_DIV_LOG3,
) -> Dict[Tuple[int, int], Dict[str, float]]:
    """Compute shifted cross-spectra `X_{M,delta}(r) = mu_M(r)*conj(mu_M(3^{-delta} r))` & verify twin law."""
    q0_sq = (1.0 - p_val) ** 2
    p_sq = p_val * p_val

    def _for_delta(acc: Dict[Tuple[int, int], Dict[str, float]], delta: int) -> Dict[Tuple[int, int], Dict[str, float]]:
        def _step_b(
            b_acc: Tuple[Dict[Tuple[int, int], Dict[str, float]], Optional[Tuple[int, Tuple[int, ...], Dict[int, complex]]]],
            b_len: int,
        ) -> Tuple[Dict[Tuple[int, int], Dict[str, float]], Optional[Tuple[int, Tuple[int, ...], Dict[int, complex]]]]:
            out_dict, prev_info = b_acc
            mod_b = 1 << b_len
            mask_b = mod_b - 1
            half_b = 1 << (b_len - 1)
            mask_prev = half_b - 1
            inv3 = pow(3, -1, mod_b)
            inv3_d = pow(inv3, delta, mod_b)
            inv3_d1 = (inv3_d * inv3) & mask_b
            reps, _ = dlog_shell_reps(b_len)
            mu_b = mu_tbl[b_len]
            two_pi_over = 2j * math.pi / float(mod_b)

            def _x_at(r_val: int) -> complex:
                return complex(mu_b[r_val]) * complex(mu_b[(r_val * inv3_d) & mask_b]).conjugate()

            rep_vals = tuple((r_val, _x_at(r_val)) for r_val in reps)
            x_map = {r_val: val for r_val, val in rep_vals}
            # Include antipodal conjugates so prev_x lookups cover all odd residues mod 2^{B-1}.
            full_map = {**x_map, **{(mod_b - r_val) & mask_b: val.conjugate() for r_val, val in rep_vals}}

            n_reps = float(len(reps))
            amps = tuple(abs(val) for _, val in rep_vals)
            l1_mean = sum(amps) / n_reps
            l2_sq_mean = sum(a * a for a in amps) / n_reps
            linf_val = max(amps)

            if prev_info is not None and b_len >= 4:
                _, _, prev_map = prev_info

                def _chk_twin(r_val: int) -> float:
                    x_twin = _x_at((r_val + half_b) & mask_b)
                    lhs = 0.5 * (x_map[r_val] + x_twin)
                    ang = ((inv3_d1 - inv3) * r_val) & mask_b
                    phase = cmath.exp(two_pi_over * float(ang))
                    rhs = q0_sq * prev_map[r_val & mask_prev] + p_sq * phase * prev_map[(r_val * inv3) & mask_prev]
                    return abs(lhs - rhs)

                errs = tuple(map(_chk_twin, reps))
                twin_err = max(errs)
                twin_viols = sum(1 for e in errs if e > 1e-10)
            else:
                twin_err = 0.0
                twin_viols = 0

            if b_len >= 4:
                out_dict[(b_len, delta)] = {
                    "l1_mean": l1_mean,
                    "l2_sq_mean": l2_sq_mean,
                    "linf": linf_val,
                    "twin_err": twin_err,
                    "twin_viols": float(twin_viols),
                }
            return (out_dict, (b_len, reps, full_map))

        final_dict, _ = reduce(_step_b, range(3, len(mu_tbl)), (acc, None))
        return final_dict

    return reduce(_for_delta, range(0, max_delta + 1), {})

def d_step_window_transfer_split(
    mu_tbl: Sequence[Tuple[complex, ...]],
    b_len: int,
    d_steps: int,
    k_win: int,
    p_val: float = LOG2_DIV_LOG3,
) -> Dict[str, object]:
    """Verify exact D-step complex transfer on `I_k`, `#593` diagonal coset split, and teleported ratios."""
    if d_steps <= 0 or b_len - d_steps < 2:
        raise ValueError("d_step_window_transfer_split requires d_steps >= 1 and b_len - d_steps >= 2")
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    m_rem = b_len - d_steps
    mod_rem = 1 << m_rem
    mask_rem = mod_rem - 1
    inv3_b = pow(3, -1, mod_b)
    inv3_rem = pow(3, -1, mod_rem)
    q0_val = 1.0 - p_val
    two_pi_over = 2j * math.pi / float(mod_b)
    mu_b = mu_tbl[b_len]
    mu_rem = mu_tbl[m_rem]
    odd_r = tuple(range(1, 1 << k_win, 2))

    # Precompute all 2^D prefix descriptors `(m_u, p_u, z_d^(B)(u))`.
    inv3_b_pows = tuple(pow(inv3_b, m, mod_b) for m in range(d_steps + 1))
    inv3_rem_pows = tuple(pow(inv3_rem, m, mod_rem) for m in range(d_steps + 1))

    def _pref(u_mask: int) -> Tuple[int, float, int]:
        m_u, wc_u = word_c_from_mask(d_steps, u_mask)
        p_u = (p_val ** m_u) * (q0_val ** (d_steps - m_u))
        z_u = (-wc_u * inv3_b_pows[m_u]) & mask_b
        return (m_u, p_u, z_u)

    prefs = tuple(map(_pref, range(1 << d_steps)))

    def _grp_m(m_val: int) -> Tuple[Tuple[int, float, int], ...]:
        return tuple(pr for pr in prefs if pr[0] == m_val)

    prefs_by_m = tuple(map(_grp_m, range(d_steps + 1)))

    def _eval_r(r_val: int) -> Tuple[float, float, float, float, float]:
        shifted_mu = tuple(complex(mu_rem[(r_val * inv3_rem_pows[m]) & mask_rem]) for m in range(d_steps + 1))

        def _sum_group(m_val: int) -> Tuple[complex, float]:
            grp = prefs_by_m[m_val]
            s_m = shifted_mu[m_val]

            def _t(pr: Tuple[int, float, int]) -> complex:
                _, p_u, z_u = pr
                return p_u * cmath.exp(two_pi_over * float((r_val * z_u) & mask_b)) * s_m

            terms_m = tuple(map(_t, grp))
            tot_m = sum(terms_m, 0.0j)
            diag_m = sum(abs(x) ** 2 for x in terms_m)
            return (tot_m, diag_m)

        grp_res = tuple(map(_sum_group, range(d_steps + 1)))
        mu_rec = sum((g[0] for g in grp_res), 0.0j)
        rec_err = abs(complex(mu_b[r_val]) - mu_rec)
        true_sq = abs(complex(mu_b[r_val])) ** 2
        diag_sq = sum(g[1] for g in grp_res)
        eq_wt_sq = sum((abs(g[0]) ** 2) - g[1] for g in grp_res)
        return (rec_err, true_sq, diag_sq, true_sq - diag_sq, eq_wt_sq)

    r_stats = tuple(map(_eval_r, odd_r))
    recon_err = max((row[0] for row in r_stats), default=0.0)
    true_win_l2 = sum(row[1] for row in r_stats)
    coset_diag_l2 = sum(row[2] for row in r_stats)
    gap_total = sum(row[3] for row in r_stats)
    gap_eq_weight = sum(row[4] for row in r_stats)
    gap_diff_weight = gap_total - gap_eq_weight

    # Direct 2^D-coset average check for `#593` diagonal identity.
    step_coset = 1 << m_rem
    inv_2d = 1.0 / float(1 << d_steps)

    def _coset_at_r(r_val: int) -> float:
        return sum(abs(complex(mu_b[(r_val + j * step_coset) & mask_b])) ** 2 for j in range(1 << d_steps)) * inv_2d

    direct_coset_avg = sum(map(_coset_at_r, odd_r))
    coset_id_err = abs(coset_diag_l2 - direct_coset_avg)

    # Teleported-interval energies W_{B-D}(3^{-m} I_k) and Minkowski square bound.
    def _w_tele(m_val: int) -> float:
        inv3_m = inv3_rem_pows[m_val]
        return sum(abs(complex(mu_rem[(r_val * inv3_m) & mask_rem])) ** 2 for r_val in odd_r)

    w_teles = tuple(map(_w_tele, range(d_steps + 1)))
    w_base = w_teles[0]
    teleported_ratios = tuple((w_val / w_base) if w_base > 0.0 else 0.0 for w_val in w_teles)
    mink_sqrt = sum(
        float(math.comb(d_steps, m)) * (p_val ** m) * (q0_val ** (d_steps - m)) * math.sqrt(w_teles[m])
        for m in range(d_steps + 1)
    )
    minkowski_l2_sq = mink_sqrt * mink_sqrt
    cancel_ratio = (true_win_l2 / minkowski_l2_sq) if minkowski_l2_sq > 0.0 else 0.0

    return {
        "b_len": b_len,
        "d_steps": d_steps,
        "k_win": k_win,
        "recon_err": recon_err,
        "coset_id_err": coset_id_err,
        "true_win_l2": true_win_l2,
        "coset_diag_l2": coset_diag_l2,
        "gap_total": gap_total,
        "gap_eq_weight": gap_eq_weight,
        "gap_diff_weight": gap_diff_weight,
        "minkowski_l2_sq": minkowski_l2_sq,
        "cancel_ratio": cancel_ratio,
        "w_base": w_base,
        "teleported_ratios": teleported_ratios,
    }

def binomial_markov_conductor_shell_decomp(
    mu_tbl: Dict[int, Tuple[complex, ...]],
    b_len: int,
    k_win: int,
    p_val: float = CRAMER_TILT.p,
) -> Dict[str, object]:
    """Compute exact Binomial-Markov conductor-shell decomposition of `Delta_{B-d}(B)` & mod-`3` phase sectors."""
    if b_len < 6 or k_win < 2 or k_win >= b_len - 1:
        raise ValueError("binomial_markov_conductor_shell_decomp requires b_len >= 6 and 2 <= k_win < b_len - 1")
    mu_b = mu_tbl[b_len]
    q0_val = 1.0 - p_val
    n_ord = 1 << (b_len - 2)
    inv_n_ord = 1.0 / float(n_ord)
    reps, dlog_pm = dlog_shell_reps(b_len)
    f_sq = tuple(complex(abs(complex(mu_b[r_val])) ** 2, 0.0) for r_val in reps)
    e_hat = radix2_fft(f_sq)

    odd_r = tuple(range(1, 1 << k_win, 2))
    n_win = len(odd_r)

    def _mark_win(buf: list, r_val: int) -> list:
        buf[dlog_pm[r_val]] += 1.0 + 0.0j
        return buf

    c_hat = radix2_fft(reduce(_mark_win, odd_r, [0.0j] * n_ord))
    w_b_ik = sum(abs(complex(mu_b[r_val])) ** 2 for r_val in odd_r)
    d_max = b_len - k_win - 1
    m_crit = int(math.floor(float(k_win) * LOG2_DIV_LOG3))

    def _eval_depth(d_val: int) -> Dict[str, object]:
        n_bits = b_len - d_val
        mod_n = 1 << n_bits
        mask_n = mod_n - 1
        mask_prev = (1 << (n_bits - 1)) - 1
        inv3_n = pow(3, -1, mod_n)
        mu_prev = mu_tbl[n_bits - 1]
        two_pi_over = 2j * math.pi / float(mod_n)

        # Mellin shell contribution over cond(chi) = 2^(B - d) (u = (2j+1) * 2^d).
        u_count = n_ord >> (d_val + 1)
        delta_mellin_d = (
            sum(
                (e_hat[(2 * j_idx + 1) << d_val] * c_hat[(2 * j_idx + 1) << d_val].conjugate()).real
                for j_idx in range(u_count)
            )
            * inv_n_ord
        )
        inv3_pows = tuple(
            accumulate(repeat(inv3_n, d_val + 1), lambda a, b: (a * b) & mask_n, initial=1)
        )

        def _eval_m(m_idx: int) -> Dict[str, object]:
            inv3_m = inv3_pows[m_idx]
            inv3_m1 = inv3_pows[m_idx + 1]
            wt = float(math.comb(d_val, m_idx)) * (p_val ** (2 * m_idx)) * (q0_val ** (2 * (d_val - m_idx)))

            def _r_term(r_val: int) -> Tuple[int, float, float, float]:
                rm = (r_val * inv3_m) & mask_n
                rm1 = (r_val * inv3_m1) & mask_n
                a_v = complex(mu_prev[rm & mask_prev])
                b_v = complex(mu_prev[rm1 & mask_prev])
                ph = cmath.exp(two_pi_over * float(rm1))
                d_v = 2.0 * p_val * q0_val * (ph * a_v * b_v.conjugate()).real
                return (rm % 3, d_v, abs(a_v) ** 2, abs(b_v) ** 2)

            r_terms = tuple(map(_r_term, odd_r))
            del_m = sum(t[1] for t in r_terms)
            wa = sum(t[2] for t in r_terms)
            wb = sum(t[3] for t in r_terms)
            cs_m = 2.0 * p_val * q0_val * math.sqrt(max(0.0, wa * wb))
            sec_cnts = tuple(map(lambda sec: sum(1 for t in r_terms if t[0] == sec), (0, 1, 2)))
            sec_dels = tuple(map(lambda sec: sum(t[1] for t in r_terms if t[0] == sec), (0, 1, 2)))
            sector_sum_err = abs(sum(sec_dels) - del_m)
            sector_imbalance = max(abs(float(cnt) / float(n_win) - (1.0 / 3.0)) for cnt in sec_cnts)
            return {
                "m": m_idx,
                "wt": wt,
                "del_m": del_m,
                "cs_m": cs_m,
                "abs_del_over_cs": (abs(del_m) / cs_m) if cs_m > 0.0 else 0.0,
                "sector_sum_err": sector_sum_err,
                "sector_imbalance": sector_imbalance,
                "sector_cnts": sec_cnts,
                "sector_dels": sec_dels,
            }

        m_rows = tuple(map(_eval_m, range(d_val + 1)))
        recon_d = sum(float(row["wt"]) * float(row["del_m"]) for row in m_rows)
        cs_binom_d = sum(float(row["wt"]) * float(row["cs_m"]) for row in m_rows)
        shell_id_err = abs(delta_mellin_d - recon_d)
        sector_sum_err = max(float(row["sector_sum_err"]) for row in m_rows)
        return {
            "d": d_val,
            "cond_bits": n_bits,
            "delta_mellin_d": delta_mellin_d,
            "delta_phys_d": recon_d,
            "cs_binom_d": cs_binom_d,
            "abs_delta_over_cs_binom": abs(delta_mellin_d) / max(1e-300, cs_binom_d),
            "shell_id_err": shell_id_err,
            "sector_sum_err": sector_sum_err,
            "m_rows": m_rows,
        }

    depth_rows = tuple(map(_eval_depth, range(d_max)))
    all_m_rows = tuple(chain.from_iterable(row["m_rows"] for row in depth_rows))
    m0_rows = tuple(row for row in all_m_rows if int(row["m"]) == 0)
    m_pre_rows = tuple(row for row in all_m_rows if 1 <= int(row["m"]) <= m_crit)
    m_post_rows = tuple(row for row in all_m_rows if int(row["m"]) > m_crit)

    max_shell_id_err = max(float(row["shell_id_err"]) for row in depth_rows)
    max_sector_err = max(float(row["sector_sum_err"]) for row in depth_rows)
    sum_signed_top = sum(float(row["delta_mellin_d"]) for row in depth_rows)
    sum_abs_top = sum(abs(float(row["delta_mellin_d"])) for row in depth_rows)
    sum_cs_binom_top = sum(float(row["cs_binom_d"]) for row in depth_rows)
    coset_rem_mask = (1 << d_max) - 1
    coset_rem_w = sum(
        (e_hat[u] * c_hat[u].conjugate()).real * inv_n_ord
        for u in range(0, n_ord)
        if (u & coset_rem_mask) == 0
    )
    total_recon_err = abs(w_b_ik - (coset_rem_w + sum_signed_top))

    return {
        "b_len": b_len,
        "k_win": k_win,
        "d_max": d_max,
        "m_crit": m_crit,
        "w_b_ik": w_b_ik,
        "coset_rem_w": coset_rem_w,
        "sum_signed_top": sum_signed_top,
        "sum_abs_top": sum_abs_top,
        "sum_cs_binom_top": sum_cs_binom_top,
        "abs_signed_over_cs_binom": abs(sum_signed_top) / max(1e-300, sum_cs_binom_top),
        "total_recon_err": total_recon_err,
        "max_shell_id_err": max_shell_id_err,
        "max_sector_err": max_sector_err,
        "m0_max_abs_ratio": max((float(r["abs_del_over_cs"]) for r in m0_rows), default=0.0),
        "pre_crit_max_abs_ratio": max((float(r["abs_del_over_cs"]) for r in m_pre_rows), default=0.0),
        "post_crit_max_abs_ratio": max((float(r["abs_del_over_cs"]) for r in m_post_rows), default=0.0),
        "pre_crit_max_sec_imb": max((float(r["sector_imbalance"]) for r in m_pre_rows), default=0.0),
        "post_crit_max_sec_imb": max((float(r["sector_imbalance"]) for r in m_post_rows), default=0.0),
        "depth_rows": depth_rows,
    }

@dataclass(frozen=True)
class TwoAdicFourierAnalyzer(BaseDomainAnalyzer):
    """Immutable OOP facade over 2-adic Fourier transfer, Gauss-sum, and Mellin operators."""

    @property
    def domain_name(self) -> str:
        return "two_adic_fourier"

    odd_shell_l2_closed_form = staticmethod(odd_shell_l2_closed_form)
    exact_mu_transfer_step = staticmethod(exact_mu_transfer_step)
    exact_mu_table = staticmethod(exact_mu_table)
    exact_mu_table_ac = staticmethod(exact_mu_table_ac)
    exact_mu_single_r = staticmethod(exact_mu_single_r)
    radix2_fft = staticmethod(radix2_fft)
    dlog_shell_reps = staticmethod(dlog_shell_reps)
    dlog_g5_shell = staticmethod(dlog_g5_shell)
    match_odd_multiple_spike = staticmethod(match_odd_multiple_spike)
    two_adic_gauss_sum_table = staticmethod(two_adic_gauss_sum_table)
    shifted_cross_spectrum_table = staticmethod(shifted_cross_spectrum_table)
    d_step_window_transfer_split = staticmethod(d_step_window_transfer_split)
    binomial_markov_conductor_shell_decomp = staticmethod(binomial_markov_conductor_shell_decomp)

__all__ = [
    "TwoAdicFourierAnalyzer",
    "binomial_markov_conductor_shell_decomp",
    "block_coset_collision_msq",
    "coset_energy_q_table",
    "d_step_window_transfer_split",
    "dlog_g5_shell",
    "dlog_shell_reps",
    "exact_mu_single_r",
    "exact_mu_table",
    "exact_mu_table_ac",
    "exact_mu_transfer_step",
    "hamming_slice_table",
    "interval_fourier_coeff",
    "linear_mellin_even_odd",
    "match_odd_multiple_spike",
    "mellin_alpha_crit",
    "odd_shell_l2_closed_form",
    "radix2_fft",
    "shifted_cross_spectrum_table",
    "strict_ballot_conductor_spectrum",
    "two_adic_gauss_sum_table",
    "two_block_yz_fourier_pair",
    "weighted_hamming_v_table",
]

# APAF Bioinformatics | fourier_2adic.py | Approved | 2026-12-19
