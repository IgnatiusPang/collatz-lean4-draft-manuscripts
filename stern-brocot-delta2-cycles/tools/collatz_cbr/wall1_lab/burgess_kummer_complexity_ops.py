"""Multiplicative-dilation Burgess differencing, dual-base Kummer carries, & F_2 complexity ops."""

from __future__ import annotations

from dataclasses import dataclass

from functools import reduce
from itertools import accumulate, chain, starmap
import math
from typing import Dict, Optional, Sequence, Tuple

from .fourier_2adic import dlog_shell_reps, exact_mu_table_ac, radix2_fft
from .grid2d import (
    LOG2_DIV_LOG3,
    LOG2_DIV_LOG5,
    base3_digits,
    foil2_continuation_separation,
    strict_ballot_words_exact,
    v2,
    v3,
)
from .models import Orbit, ShortcutMap

from .math_primitives import (
    delta_from_mu as _delta_from_mu,
    pop2 as _pop2,
    strict_ballot_mu_table as _strict_ballot_mu_table,
    sum_digits_base3 as _sum3,
)


_SYSTEM_SPECS: Tuple[Tuple[int, int, str], ...] = (
    (3, 1, "3x+1"),
    (3, -1, "3x-1"),
    (3, 5, "3x+5"),
    (3, 13, "3x+13"),
    (5, 1, "5x+1"),
)
_PRIME_AMPLIFIERS: Tuple[int, ...] = (1, 5, 7, 11, 13, 17, 19, 23)






def _trit_len(val: int) -> int:
    """Return exact base-3 digit length of positive integer `val`."""
    if val <= 0:
        return 1
    max_t = max(2, int(math.ceil(val.bit_length() * 0.631)) + 3)
    digits = base3_digits(val, max_t)

    def _highest(best: int, item: Tuple[int, int]) -> int:
        idx, d_val = item
        return (idx + 1) if d_val != 0 else best

    return reduce(_highest, enumerate(digits), 1)


def _bin_carries_3(a_val: int, b_val: int, c_val: int) -> int:
    """Return total binary carries in exact addition `a_val + b_val + c_val` loop-free."""
    n_bits = max(a_val.bit_length(), b_val.bit_length(), c_val.bit_length()) + 3

    def _step(acc: Tuple[int, int], bit_idx: int) -> Tuple[int, int]:
        carry, total = acc
        bit_sum = ((a_val >> bit_idx) & 1) + ((b_val >> bit_idx) & 1) + ((c_val >> bit_idx) & 1) + carry
        carry_nxt = bit_sum >> 1
        return (carry_nxt, total + carry_nxt)

    _, tot = reduce(_step, range(n_bits), (0, 0))
    return tot


def _tern_carries_2(u_val: int, v_val: int) -> int:
    """Return total base-3 carries in exact addition `u_val + v_val` loop-free."""
    max_val = max(u_val, v_val, 1)
    n_trits = max(2, int(math.ceil(max_val.bit_length() * 0.631)) + 4)
    du = base3_digits(u_val, n_trits)
    dv = base3_digits(v_val, n_trits)

    def _step(acc: Tuple[int, int], idx: int) -> Tuple[int, int]:
        carry, total = acc
        s_trit = du[idx] + dv[idx] + carry
        c_nxt = 1 if s_trit >= 3 else 0
        return (c_nxt, total + c_nxt)

    _, tot = reduce(_step, range(n_trits), (0, 0))
    return tot




def _shell_ballot_survivors(b_len: int, l_len: int, a_val: int, c_val: int) -> Tuple[Tuple[int, int, int], ...]:
    """Return exact `(x0, ones_end, x_end)` for all `[2^B, 2^(B+1))_odd` survivors of `W_B(L)`."""
    base_x = 1 << b_len
    n_odd = 1 << (b_len - 1)

    def _eval_u(u_idx: int) -> Optional[Tuple[int, int, int]]:
        x_init = base_x + (u_idx << 1) + 1

        def _step(acc: Tuple[bool, int, int, int, int], _t: int) -> Tuple[bool, int, int, int, int]:
            alive, x_cur, ones_cur, p2_cur, pa_cur = acc
            if not alive:
                return acc
            w_t = x_cur & 1
            x_nxt = ((a_val * x_cur + c_val) >> 1) if w_t else (x_cur >> 1)
            ones_nxt = ones_cur + w_t
            p2_nxt = p2_cur << 1
            pa_nxt = (pa_cur * a_val) if w_t else pa_cur
            if p2_nxt >= pa_nxt:
                return (False, x_nxt, ones_nxt, p2_nxt, pa_nxt)
            return (True, x_nxt, ones_nxt, p2_nxt, pa_nxt)

        alive_end, x_end, ones_end, _p2, _pa = reduce(_step, range(l_len), (True, x_init, 0, 1, 1))
        if not alive_end:
            return None
        return (x_init, ones_end, x_end)

    return tuple(item for item in map(_eval_u, range(n_odd)) if item is not None)




def _mellin_wiener_khinchin(
    delta_b: Tuple[complex, ...],
    b_len: int,
) -> Tuple[Tuple[complex, ...], Tuple[int, ...], Dict[int, int]]:
    """Compute exact multiplicative autocorrelation `M_B(u)` over all odd `u mod 2^B` via Mellin FFT."""
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    reps_5, dlog = dlog_shell_reps(b_len, gen=5)
    n_ord = len(reps_5)
    f_plus = tuple(delta_b[r_rep] for r_rep in reps_5)
    f_minus = tuple(delta_b[(mod_b - r_rep) & mask_b] for r_rep in reps_5)
    seq_p = tuple(f_plus[m_idx] + f_minus[m_idx] for m_idx in range(n_ord))
    seq_m = tuple(f_plus[m_idx] - f_minus[m_idx] for m_idx in range(n_ord))
    fft_p = radix2_fft(seq_p)
    fft_m = radix2_fft(seq_m)
    pow_p = tuple(complex(abs(val) ** 2) for val in fft_p)
    pow_m = tuple(complex(abs(val) ** 2) for val in fft_m)
    inv_p = radix2_fft(pow_p)
    inv_m = radix2_fft(pow_m)
    scale = 0.5 / float(n_ord)
    c_pp = tuple(scale * val.conjugate() for val in inv_p)
    c_mm = tuple(scale * val.conjugate() for val in inv_m)

    out_buf = [0.0j] * mod_b

    def _fill_d(buf: list, d_idx: int) -> list:
        r_pos = reps_5[d_idx]
        r_neg = (mod_b - r_pos) & mask_b
        buf[r_pos] = c_pp[d_idx] + c_mm[d_idx]
        buf[r_neg] = c_pp[d_idx] - c_mm[d_idx]
        return buf

    filled = reduce(_fill_d, range(n_ord), out_buf)
    return (tuple(filled), reps_5, dlog)


def _burgess_interval_bounds(
    delta_b: Tuple[complex, ...],
    b_len: int,
    k_bits: int,
    u_set: Tuple[int, ...],
) -> Dict[str, object]:
    """Evaluate exact Burgess multiplicative-VdC bounds on `S_B(I_k)` for multiplier set `u_set`."""
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    k_lim = 1 << k_bits
    i_win = tuple(range(1, k_lim, 2))
    signed_sum = sum(delta_b[r_val] for r_val in i_win)
    abs_signed = abs(signed_sum)
    u_invs = tuple(pow(u_val, -1, mod_b) for u_val in u_set)
    n_u = len(u_set)

    y_counts: Dict[int, complex] = {}

    def _add_pair(acc: Dict[int, complex], item: Tuple[int, int]) -> Dict[int, complex]:
        r_val, u_idx = item
        y_val = (r_val * u_invs[u_idx]) & mask_b
        acc[y_val] = acc.get(y_val, 0.0j) + delta_b[r_val]
        return acc

    y_sums = reduce(
        _add_pair,
        chain.from_iterable(map(lambda r_val: map(lambda ui: (r_val, ui), range(n_u)), i_win)),
        y_counts,
    )
    n_y = len(y_sums)
    sum_sq_y = sum(abs(val) ** 2 for val in y_sums.values())
    burgess_exact = math.sqrt(float(n_y) * sum_sq_y) / float(n_u)

    def _pair_abs(u1_idx: int, u2_idx: int) -> float:
        ratio = (u_set[u2_idx] * u_invs[u1_idx]) & mask_b

        def _term(r_val: int) -> complex:
            r_shift = (r_val * ratio) & mask_b
            if r_shift >= k_lim:
                return 0.0j
            return delta_b[r_val] * delta_b[r_shift].conjugate()

        return abs(sum(map(_term, i_win)))

    pair_sum = sum(
        starmap(
            _pair_abs,
            chain.from_iterable(map(lambda i1: map(lambda i2: (i1, i2), range(n_u)), range(n_u))),
        )
    )
    burgess_tri = math.sqrt(float(n_y) * pair_sum) / float(n_u)

    inv_viol = 1 if (abs_signed > burgess_exact + 1e-9 or burgess_exact > burgess_tri + 1e-9) else 0
    return {
        "n_u": n_u,
        "n_y": n_y,
        "abs_signed": abs_signed,
        "burgess_exact": burgess_exact,
        "burgess_tri": burgess_tri,
        "inv_viol": inv_viol,
    }


def _eval_burgess_spectrum_row(
    b_len: int,
    delta_b: Tuple[complex, ...],
    delta_neg: Optional[Tuple[complex, ...]],
    k_bits: int,
) -> Dict[str, object]:
    """Run exact Wiener-Khinchin, H_j subgroup, prime-dilation, and `#593` comparisons."""
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    odd_b = tuple(range(1, mod_b, 2))
    m_b, _, _ = _mellin_wiener_khinchin(delta_b, b_len)

    j_sub = (b_len + 1) // 2
    n_h = 1 << (b_len - j_sub)
    h_sub = tuple((1 + (h_idx << j_sub)) & mask_b for h_idx in range(n_h))

    def _hj_bad(h1: int, h2: int) -> int:
        prod = (h_sub[h1] * h_sub[h2]) & mask_b
        summed = h_sub[(h1 + h2) & (n_h - 1)]
        return 1 if prod != summed else 0

    hj_iso_viols = sum(
        starmap(
            _hj_bad,
            chain.from_iterable(map(lambda i1: map(lambda i2: (i1, i2), range(n_h)), range(n_h))),
        )
    )

    sample_u = tuple(
        dict.fromkeys(
            (
                1,
                3 & mask_b,
                5 & mask_b,
                7 & mask_b,
                9 & mask_b,
                h_sub[1] if len(h_sub) > 1 else 1,
                h_sub[len(h_sub) // 2],
                mod_b - 1,
                pow(3, b_len // 2, mod_b),
            )
        )
    )

    def _direct_wk_err(u_val: int) -> float:
        direct_val = sum(delta_b[(u_val * r_val) & mask_b] * delta_b[r_val].conjugate() for r_val in odd_b)
        return abs(direct_val - m_b[u_val])

    wk_mellin_viols = sum(1 for u_val in sample_u if _direct_wk_err(u_val) > 1e-9)

    f1a_conj_viols = 0
    if delta_neg is not None:
        m_neg, _, _ = _mellin_wiener_khinchin(delta_neg, b_len)
        f1a_conj_viols = sum(1 for u_val in odd_b if abs(m_neg[u_val] - m_b[u_val].conjugate()) > 1e-9)

    m_diag = float(abs(m_b[1])) if abs(m_b[1]) > 0.0 else 1.0
    max_hj_off = max((abs(m_b[u_val]) for u_val in h_sub[1:]), default=0.0) / m_diag
    pow3_off = tuple(pow(3, d_exp, mod_b) for d_exp in range(1, b_len + 1))
    max_pow3_off = max((abs(m_b[u_val]) for u_val in pow3_off if u_val != 1), default=0.0) / m_diag
    primes_use = tuple(p_val for p_val in _PRIME_AMPLIFIERS if p_val < mod_b)
    max_prime_off = max((abs(m_b[p_val]) for p_val in primes_use[1:]), default=0.0) / m_diag
    max_im_ratio = max(abs(m_b[u_val].imag) for u_val in odd_b) / m_diag

    n_ik = 1 << max(0, k_bits - 1)
    top_cs = math.sqrt(0.5 * float(n_ik) * float(m_diag))
    j_ov = max(3, b_len - 4)
    n_ov = 1 << (b_len - j_ov)
    h_ov = tuple((1 + (h_idx << j_ov)) & mask_b for h_idx in range(n_ov))
    b_hj = _burgess_interval_bounds(delta_b, b_len, k_bits, h_ov)
    b_pr = _burgess_interval_bounds(delta_b, b_len, k_bits, primes_use)
    burgess_ineq_viols = int(b_hj["inv_viol"]) + int(b_pr["inv_viol"])

    return {
        "b": b_len,
        "k": k_bits,
        "n_hj_ov": b_hj["n_u"],
        "n_pr": b_pr["n_u"],
        "top_cs": top_cs,
        "abs_signed": b_hj["abs_signed"],
        "burgess_hj_exact": b_hj["burgess_exact"],
        "burgess_hj_tri": b_hj["burgess_tri"],
        "burgess_pr_exact": b_pr["burgess_exact"],
        "burgess_pr_tri": b_pr["burgess_tri"],
        "max_hj_off": max_hj_off,
        "max_pow3_off": max_pow3_off,
        "max_prime_off": max_prime_off,
        "max_im_ratio": max_im_ratio,
        "hj_iso_viols": hj_iso_viols,
        "wk_mellin_viols": wk_mellin_viols,
        "f1a_conj_viols": f1a_conj_viols,
        "burgess_ineq_viols": burgess_ineq_viols,
    }


def burgess_multiplicative_dilation_profile(
    max_bits: int = 14,
    max_ballot_bits: int = 12,
) -> Dict[str, object]:
    """Audit multiplicative-dilation Burgess differencing on `#593` Cramér and strict-ballot spectra."""
    if max_bits < 8 or max_ballot_bits < 8:
        raise ValueError("burgess_multiplicative_dilation_profile requires max_bits >= 8, max_ballot_bits >= 8")

    b_cramer = tuple(range(8, max_bits + 1, 2))
    b_ballot = tuple(range(8, max_ballot_bits + 1, 2))

    def _cramer_row(b_len: int, k_bits: int) -> Dict[str, object]:
        mu_p = exact_mu_table_ac(b_len, LOG2_DIV_LOG3, 3, 1)
        mu_m = exact_mu_table_ac(b_len, LOG2_DIV_LOG3, 3, -1)
        return _eval_burgess_spectrum_row(b_len, _delta_from_mu(mu_p), _delta_from_mu(mu_m), k_bits)

    def _ballot_row(b_len: int, k_bits: int) -> Dict[str, object]:
        mu_bal = _strict_ballot_mu_table(b_len)
        return _eval_burgess_spectrum_row(b_len, _delta_from_mu(mu_bal), None, k_bits)

    cramer_bsub2_rows = tuple(_cramer_row(b_len, b_len - 2) for b_len in b_cramer)
    cramer_half_rows = tuple(_cramer_row(b_len, b_len // 2) for b_len in b_cramer)
    ballot_bsub2_rows = tuple(_ballot_row(b_len, b_len - 2) for b_len in b_ballot)

    b_f5 = min(10, max_bits)
    mu_f5 = exact_mu_table_ac(b_f5, LOG2_DIV_LOG5, 5, 1)
    f5_row = _eval_burgess_spectrum_row(b_f5, _delta_from_mu(mu_f5), None, b_f5 - 2)
    _, foil2_sep = foil2_continuation_separation((6, 8))

    all_rows = cramer_bsub2_rows + cramer_half_rows + ballot_bsub2_rows + (f5_row,)
    return {
        "cramer_bsub2_rows": cramer_bsub2_rows,
        "cramer_half_rows": cramer_half_rows,
        "ballot_bsub2_rows": ballot_bsub2_rows,
        "f5_row": f5_row,
        "foil2_separated": foil2_sep,
        "hj_iso_viols": sum(int(r["hj_iso_viols"]) for r in all_rows),
        "wk_mellin_viols": sum(int(r["wk_mellin_viols"]) for r in all_rows),
        "f1a_conj_viols": sum(int(r["f1a_conj_viols"]) for r in all_rows),
        "burgess_ineq_viols": sum(int(r["burgess_ineq_viols"]) for r in all_rows),
    }


def _orbit_kummer_stats(
    x_init: int,
    l_len: int,
    a_val: int,
    c_val: int,
) -> Dict[str, object]:
    """Verify binary & ternary Kummer carry laws along one length-`l_len` shortcut orbit."""
    c_abs = abs(c_val)
    s3_c = _sum3(c_abs)

    def _step(acc: Tuple[int, int, int, int, int, int, int, int, int, float, int, int], _t: int):
        (
            x_cur,
            m_odd,
            k2_lhs,
            k3_lhs,
            k2_bad,
            k2_step_bad,
            k3_bad,
            k3_nz,
            ds2_sum,
            s2_den_sum,
            s3_den_sum,
            k2_self_num,
        ) = acc
        w_t = x_cur & 1
        if w_t == 0:
            x_nxt = x_cur >> 1
            k3_step = _tern_carries_2(x_nxt, x_nxt)
            return (
                x_nxt,
                m_odd,
                k2_lhs,
                k3_lhs + 2 * k3_step - (_sum3(x_cur) if _t > 0 else 0),
                k2_bad,
                k2_step_bad,
                k3_bad,
                k3_nz,
                ds2_sum,
                s2_den_sum + float(_pop2(x_cur)) / float(max(1, x_cur.bit_length())),
                s3_den_sum + float(_sum3(x_cur)) / float(_trit_len(x_cur)),
                k2_self_num,
            )

        raw_val = a_val * x_cur + c_val
        x_nxt = raw_val >> 1
        s2_x = _pop2(x_cur)
        s2_3x = _pop2(a_val * x_cur)
        s2_nxt = _pop2(x_nxt)
        k2_val = _bin_carries_3(x_cur, (a_val - 1) * x_cur, c_val if c_val > 0 else 0)
        k2_plain = _bin_carries_3(x_cur, (a_val - 1) * x_cur, 0)
        v2_raw = v2(raw_val) if raw_val != 0 else 1

        k2_b = 0
        k2_sb = 0
        if a_val == 3 and c_val == 1:
            if k2_val != 2 * s2_x + 1 - s2_nxt:
                k2_b += 1
            if (s2_3x - s2_nxt) != (v2_raw - 1):
                k2_sb += 1
        elif a_val == 3 and c_val == -1:
            if (s2_3x - s2_nxt) != 1:
                k2_sb += 1

        s3_x = _sum3(x_cur)
        s3_2nxt = _sum3(2 * x_nxt)
        k3_odd_step = _tern_carries_2(x_nxt, x_nxt)
        k3_b = 0
        if a_val == 3 and c_val == 1:
            k3_add = _tern_carries_2(3 * x_cur, 1)
            if k3_add != 0 or (s3_2nxt - s3_x) != 1:
                k3_b += 1
        elif a_val == 3 and c_val == -1:
            if (s3_2nxt - s3_x) != (1 + 2 * v3(x_cur)):
                k3_b += 1
        elif a_val == 3 and c_val > 1:
            k3_add = _tern_carries_2(3 * x_cur, c_val)
            if s3_2nxt != (s3_x + s3_c - 2 * k3_add):
                k3_b += 1

        k2_use = k2_val if c_val > 0 else k2_plain
        ds2_step = s2_3x - s2_nxt
        return (
            x_nxt,
            m_odd + 1,
            k2_lhs + (k2_use - s2_x),
            k3_lhs + 2 * k3_odd_step - (s3_x if _t > 0 else 0),
            k2_bad + k2_b,
            k2_step_bad + k2_sb,
            k3_bad + k3_b,
            k3_nz + (1 if (s3_2nxt - s3_x) != 1 else 0),
            ds2_sum + ds2_step,
            s2_den_sum + float(s2_x) / float(max(1, x_cur.bit_length())),
            s3_den_sum + float(s3_x) / float(_trit_len(x_cur)),
            k2_self_num + k2_plain,
        )

    init = (x_init, 0, 0, 0, 0, 0, 0, 0, 0, 0.0, 0.0, 0)
    (
        x_end,
        m_odd,
        k2_lhs,
        k3_lhs,
        k2_bad,
        k2_sb,
        k3_bad,
        k3_nz,
        ds2_sum,
        s2_den_sum,
        s3_den_sum,
        k2_self_num,
    ) = reduce(_step, range(l_len), init)

    k2_tele_bad = 0
    if a_val == 3 and c_val == 1:
        k2_rhs = m_odd + _pop2(x_init) - _pop2(x_end)
        k2_tele_bad = 1 if k2_lhs != k2_rhs else 0
    elif a_val == 3 and c_val == -1:
        k2_rhs = -m_odd + _pop2(x_init) - _pop2(x_end)
        k2_tele_bad = 1 if k2_lhs != k2_rhs else 0

    k3_tele_bad = 0
    if a_val == 3 and c_val == 1:
        k3_rhs = 2 * _sum3(x_end) - _sum3(x_init) - m_odd
        k3_tele_bad = 1 if k3_lhs != k3_rhs else 0

    m_f = float(max(1, m_odd))
    l_f = float(max(1, l_len))
    s2_d0 = float(_pop2(x_init)) / float(max(1, x_init.bit_length()))
    s2_dL = float(_pop2(x_end)) / float(max(1, x_end.bit_length()))
    s3_d0 = float(_sum3(x_init)) / float(_trit_len(x_init))
    s3_dL = float(_sum3(x_end)) / float(_trit_len(x_end))
    return {
        "m_odd": m_odd,
        "k2_bad": k2_bad + k2_sb,
        "k2_tele_bad": k2_tele_bad,
        "k3_bad": k3_bad,
        "k3_tele_bad": k3_tele_bad,
        "mean_ds2": float(ds2_sum) / m_f,
        "k3_nz_frac": float(k3_nz) / m_f,
        "mean_s2_den": s2_den_sum / l_f,
        "mean_s3_den": s3_den_sum / l_f,
        "s2_drift": s2_dL - s2_d0,
        "s3_drift": s3_dL - s3_d0,
        "k2_self_ratio": float(k2_self_num) / float(max(1, _pop2(x_init) * max(1, m_odd))),
        "s3_end_diff": float(_sum3(x_end) - _sum3(x_init)) / m_f,
    }


def _eval_kummer_cohort(
    seeds: Sequence[int],
    l_len: int,
    a_val: int,
    c_val: int,
) -> Dict[str, object]:
    """Evaluate aggregate dual-base Kummer carry stats across seed cohort."""
    n_s = len(seeds)
    if n_s == 0:
        return {
            "surv": 0,
            "k2_viols": 0,
            "k2_tele_viols": 0,
            "k3_viols": 0,
            "k3_tele_viols": 0,
            "mean_ds2": 0.0,
            "k3_nz_frac": 0.0,
            "mean_s2_den": 0.0,
            "mean_s3_den": 0.0,
            "mean_s2_drift": 0.0,
            "mean_s3_drift": 0.0,
            "mean_k2_self": 0.0,
            "mean_s3_step_gain": 0.0,
        }
    stats = tuple(_orbit_kummer_stats(x0, l_len, a_val, c_val) for x0 in seeds)
    inv_n = 1.0 / float(n_s)
    return {
        "surv": n_s,
        "k2_viols": sum(int(s["k2_bad"]) for s in stats),
        "k2_tele_viols": sum(int(s["k2_tele_bad"]) for s in stats),
        "k3_viols": sum(int(s["k3_bad"]) for s in stats),
        "k3_tele_viols": sum(int(s["k3_tele_bad"]) for s in stats),
        "mean_ds2": sum(float(s["mean_ds2"]) for s in stats) * inv_n,
        "k3_nz_frac": sum(float(s["k3_nz_frac"]) for s in stats) * inv_n,
        "mean_s2_den": sum(float(s["mean_s2_den"]) for s in stats) * inv_n,
        "mean_s3_den": sum(float(s["mean_s3_den"]) for s in stats) * inv_n,
        "mean_s2_drift": sum(float(s["s2_drift"]) for s in stats) * inv_n,
        "mean_s3_drift": sum(float(s["s3_drift"]) for s in stats) * inv_n,
        "mean_k2_self": sum(float(s["k2_self_ratio"]) for s in stats) * inv_n,
        "mean_s3_step_gain": sum(float(s["s3_end_diff"]) for s in stats) * inv_n,
    }


def dual_base_kummer_carry_profile(max_bits: int = 14) -> Dict[str, object]:
    """Audit base-2 and base-3 Kummer carry conservation across `[2^B, 2^(B+1))` & foils."""
    if max_bits < 6:
        raise ValueError("dual_base_kummer_carry_profile requires max_bits >= 6")

    def _row_b(b_len: int) -> Dict[str, object]:
        l_len = 2 * b_len
        surv = tuple(item[0] for item in _shell_ballot_survivors(b_len, l_len, 3, 1))
        out = dict(_eval_kummer_cohort(surv, l_len, 3, 1))
        out["b"] = b_len
        out["l"] = l_len
        return out

    b_rows = tuple(map(_row_b, range(6, max_bits + 1, 2)))

    b_cmp = min(10, max_bits)
    l_cmp = 2 * b_cmp

    def _sys_row(spec: Tuple[int, int, str]) -> Tuple[str, Dict[str, object]]:
        a_v, c_v, name = spec
        surv = tuple(item[0] for item in _shell_ballot_survivors(b_cmp, l_cmp, a_v, c_v))
        row = dict(_eval_kummer_cohort(surv, l_cmp, a_v, c_v))
        row["b"] = b_cmp
        row["l"] = l_cmp
        return (name, row)

    sys_map = dict(map(_sys_row, _SYSTEM_SPECS))
    p3_surv = tuple(item[0] + (1 << l_cmp) for item in _shell_ballot_survivors(b_cmp, l_cmp, 3, 1))
    sys_map["Foil3_shift"] = dict(_eval_kummer_cohort(p3_surv, l_cmp, 3, 1))
    _, foil2_sep = foil2_continuation_separation((6, 8))

    all_rows = b_rows + tuple(sys_map.values())
    return {
        "b_rows": b_rows,
        "cmp_bits": b_cmp,
        "system_rows": sys_map,
        "foil2_separated": foil2_sep,
        "k2_kummer_viols": sum(int(r["k2_viols"]) for r in all_rows),
        "k2_tele_viols": sum(int(r["k2_tele_viols"]) for r in all_rows),
        "k3_kummer_viols": sum(int(r["k3_viols"]) for r in all_rows),
        "k3_tele_viols": sum(int(r["k3_tele_viols"]) for r in all_rows),
    }


def _berlekamp_massey_f2(bits: Tuple[int, ...]) -> Tuple[int, int]:
    """Return exact F_2 `(linear_complexity, poly_mask)` via Berlekamp-Massey loop-free."""
    n_len = len(bits)

    def _step(acc: Tuple[int, int, int, int, int], i_idx: int) -> Tuple[int, int, int, int, int]:
        c_poly, b_poly, l_cur, m_shift, s_rev = acc
        s_nxt = (s_rev << 1) | (bits[i_idx] & 1)
        disc = _pop2(c_poly & s_nxt) & 1
        if disc == 0:
            return (c_poly, b_poly, l_cur, m_shift, s_nxt)
        t_poly = c_poly
        c_new = c_poly ^ (b_poly << (i_idx - m_shift))
        if (2 * l_cur) <= i_idx:
            return (c_new, t_poly, i_idx + 1 - l_cur, i_idx, s_nxt)
        return (c_new, b_poly, l_cur, m_shift, s_nxt)

    c_end, _b, l_end, _m, _s = reduce(_step, range(n_len), (1, 1, 0, -1, 0))
    return (l_end, c_end)


def _verify_bm_recurrence(bits: Tuple[int, ...], l_bm: int, c_poly: int) -> int:
    """Count indices `l_bm <= i < len(bits)` violating the F_2 LFSR `c_poly`."""
    n_len = len(bits)

    def _mismatch(i_idx: int) -> int:
        val = sum(((c_poly >> k_idx) & 1) * bits[i_idx - k_idx] for k_idx in range(l_bm + 1)) & 1
        return 1 if val != 0 else 0

    return sum(map(_mismatch, range(l_bm, n_len)))


def _hankel_rank_f2(bits: Tuple[int, ...]) -> int:
    """Compute exact F_2 rank of the `m x (n - m + 1)` Hankel matrix covering all `bits`."""
    n_len = len(bits)
    if n_len == 0:
        return 0
    n_rows = (n_len + 1) // 2
    n_cols = n_len + 1 - n_rows

    def _build_row(i_row: int) -> int:
        return reduce(lambda acc, j_col: acc | ((bits[i_row + j_col] & 1) << j_col), range(n_cols), 0)

    init_rows = tuple(map(_build_row, range(n_rows)))

    def _elim_col(acc: Tuple[int, Tuple[int, ...]], col: int) -> Tuple[int, Tuple[int, ...]]:
        rank_cur, rows_cur = acc
        piv_idx = next((idx for idx, r_val in enumerate(rows_cur) if (r_val >> col) & 1), -1)
        if piv_idx < 0:
            return acc
        piv = rows_cur[piv_idx]
        nxt_rows = tuple(
            (r_val ^ piv if ((r_val >> col) & 1) else r_val)
            for idx, r_val in enumerate(rows_cur)
            if idx != piv_idx
        )
        return (rank_cur + 1, nxt_rows)

    rank_end, _ = reduce(_elim_col, range(n_cols - 1, -1, -1), (0, init_rows))
    return rank_end


def _sturmian_imbalance_and_p4(bits: Tuple[int, ...]) -> Tuple[int, int]:
    """Return `(max_sturmian_imbalance, factor_complexity_d4)` loop-free."""
    n_len = len(bits)
    d_max = min(12, max(1, n_len // 2))
    pref = (0,) + tuple(accumulate(b_val & 1 for b_val in bits))

    def _imb_d(d_val: int) -> int:
        counts = tuple(pref[i + d_val] - pref[i] for i in range(n_len - d_val + 1))
        return (max(counts) - min(counts)) if counts else 0

    delta_sturm = max(map(_imb_d, range(1, d_max + 1))) if n_len >= 1 else 0
    if n_len < 4:
        return (delta_sturm, 1)
    win4 = tuple(
        (bits[i] << 3) | (bits[i + 1] << 2) | (bits[i + 2] << 1) | bits[i + 3]
        for i in range(n_len - 3)
    )
    return (delta_sturm, len(set(win4)))


def _word_bits(x_init: int, l_len: int, a_val: int, c_val: int) -> Tuple[int, ...]:
    """Extract length-`l_len` shortcut parity word for seed `x_init` loop-free."""
    def _step(acc: Tuple[int, list], _t: int) -> Tuple[int, list]:
        x_cur, out = acc
        w_t = x_cur & 1
        out.append(w_t)
        x_nxt = ((a_val * x_cur + c_val) >> 1) if w_t else (x_cur >> 1)
        return (x_nxt, out)

    _, out_bits = reduce(_step, range(l_len), (x_init, []))
    return tuple(out_bits)


def _eval_word_complexity_batch(
    word_list: Sequence[Tuple[Optional[int], Tuple[int, ...]]],
    l_len: int,
) -> Dict[str, object]:
    """Compute Berlekamp-Massey, Hankel rank, Sturmian imbalance, & XOR correlation stats."""
    n_w = len(word_list)
    if n_w == 0:
        return {
            "count": 0,
            "bm_rec_viols": 0,
            "hankel_bound_viols": 0,
            "mean_lbm_ratio": 0.0,
            "min_lbm_ratio": 0.0,
            "mean_hankel_ratio": 0.0,
            "mean_delta_sturm": 0.0,
            "le2_sturm_frac": 0.0,
            "mean_p4": 0.0,
            "mean_xor_diff": 0.0,
        }
    n_rows = (l_len + 1) // 2

    def _inspect(item: Tuple[Optional[int], Tuple[int, ...]]) -> Tuple[int, int, int, int, int, int, float]:
        x0_opt, bits = item
        l_bm, c_poly = _berlekamp_massey_f2(bits)
        rec_b = _verify_bm_recurrence(bits, l_bm, c_poly)
        hr = _hankel_rank_f2(bits)
        hb_b = 1 if (hr > l_bm or (l_bm <= n_rows and hr != l_bm)) else 0
        ds, p4 = _sturmian_imbalance_and_p4(bits)
        xor_d = 0.0
        if x0_opt is not None:
            k_xor = min(x0_opt.bit_length(), l_len)
            diffs = sum(1 for i_idx in range(k_xor) if ((x0_opt >> i_idx) & 1) != bits[i_idx])
            xor_d = float(diffs) / float(max(1, k_xor))
        return (rec_b, hb_b, l_bm, hr, ds, p4, xor_d)

    res = tuple(map(_inspect, word_list))
    inv_n = 1.0 / float(n_w)
    inv_l = 1.0 / float(max(1, l_len))
    return {
        "count": n_w,
        "bm_rec_viols": sum(r[0] for r in res),
        "hankel_bound_viols": sum(r[1] for r in res),
        "mean_lbm_ratio": sum(float(r[2]) * inv_l for r in res) * inv_n,
        "min_lbm_ratio": min(float(r[2]) * inv_l for r in res),
        "mean_hankel_ratio": sum(float(r[3]) * inv_l for r in res) * inv_n,
        "mean_delta_sturm": sum(float(r[4]) for r in res) * inv_n,
        "le2_sturm_frac": float(sum(1 for r in res if r[4] <= 2)) * inv_n,
        "mean_p4": sum(float(r[5]) for r in res) * inv_n,
        "mean_xor_diff": sum(r[6] for r in res) * inv_n,
    }


def symbolic_complexity_sturmian_profile(max_bits: int = 14) -> Dict[str, object]:
    """Audit F_2 Berlekamp-Massey linear complexity, Hankel rank, & Sturmian imbalance on W_B(2B)."""
    if max_bits < 6:
        raise ValueError("symbolic_complexity_sturmian_profile requires max_bits >= 6")

    def _row_b(b_len: int) -> Dict[str, object]:
        l_len = 2 * b_len
        surv = tuple(item[0] for item in _shell_ballot_survivors(b_len, l_len, 3, 1))
        batch = tuple((x0, _word_bits(x0, l_len, 3, 1)) for x0 in surv)
        out = dict(_eval_word_complexity_batch(batch, l_len))
        out["b"] = b_len
        out["l"] = l_len
        return out

    b_rows = tuple(map(_row_b, range(6, max_bits + 1, 2)))

    # Uniform strict-ballot C_12 baseline (`|C_12| = 1,353` exact words).
    b_unif = 6
    l_unif = 2 * b_unif
    c_words = strict_ballot_words_exact(l_unif)
    unif_batch = tuple(
        (None, _word_bits((1 << l_unif) + z_val, l_unif, 3, 1))
        for _o, _wc, z_val in c_words
    )
    unif_c12_row = dict(_eval_word_complexity_batch(unif_batch, l_unif))

    # Cross-map B_cmp (`<= 10`) comparison on W_B(2B).
    b_cmp = min(10, max_bits)
    l_cmp = 2 * b_cmp

    def _sys_row(spec: Tuple[int, int, str]) -> Tuple[str, Dict[str, object]]:
        a_v, c_v, name = spec
        surv = tuple(item[0] for item in _shell_ballot_survivors(b_cmp, l_cmp, a_v, c_v))
        batch = tuple((x0, _word_bits(x0, l_cmp, a_v, c_v)) for x0 in surv)
        out = dict(_eval_word_complexity_batch(batch, l_cmp))
        out["b"] = b_cmp
        out["l"] = l_cmp
        return (name, out)

    sys_map = dict(map(_sys_row, _SYSTEM_SPECS))

    # Canonical periodic cycle BM ceiling checks: L_BM <= exact period and p_w(4) <= exact period.
    periodic_specs = (
        (3, -1, 5),
        (3, -1, 17),
        (3, 5, 19),
        (3, 5, 23),
        (3, 13, 19),
        (3, 13, 35),
    )

    def _per_bad(item: Tuple[int, int, int]) -> int:
        a_v, c_v, x0 = item
        orb = Orbit(ShortcutMap(a_v, c_v), x0, 60)
        states = orb.states
        per = states.index(x0, 1) if x0 in states[1:] else 60
        bits = _word_bits(x0, 60, a_v, c_v)
        l_bm, poly = _berlekamp_massey_f2(bits)
        rec_b = _verify_bm_recurrence(bits, l_bm, poly)
        _, p4 = _sturmian_imbalance_and_p4(bits)
        return 1 if (rec_b != 0 or l_bm > per or p4 > per) else 0

    periodic_bm_viols = sum(map(_per_bad, periodic_specs))
    _, foil2_sep = foil2_continuation_separation((6, 8))
    all_rows = b_rows + (unif_c12_row,) + tuple(sys_map.values())
    return {
        "b_rows": b_rows,
        "unif_c12_row": unif_c12_row,
        "cmp_bits": b_cmp,
        "system_rows": sys_map,
        "foil2_separated": foil2_sep,
        "bm_rec_viols": sum(int(r["bm_rec_viols"]) for r in all_rows),
        "hankel_bound_viols": sum(int(r["hankel_bound_viols"]) for r in all_rows),
        "periodic_bm_viols": periodic_bm_viols,
    }


@dataclass(frozen=True)
class BurgessKummerAnalyzer:
    """Immutable OOP facade over Burgess dilation, Kummer carry, & Sturmian complexity profiles."""

    burgess_multiplicative_dilation_profile = staticmethod(burgess_multiplicative_dilation_profile)
    dual_base_kummer_carry_profile = staticmethod(dual_base_kummer_carry_profile)
    symbolic_complexity_sturmian_profile = staticmethod(symbolic_complexity_sturmian_profile)


__all__ = (
    "BurgessKummerAnalyzer",
    "burgess_multiplicative_dilation_profile",
    "dual_base_kummer_carry_profile",
    "symbolic_complexity_sturmian_profile",
)

# APAF Bioinformatics | burgess_kummer_complexity_ops.py | Approved | 2026-12-19
