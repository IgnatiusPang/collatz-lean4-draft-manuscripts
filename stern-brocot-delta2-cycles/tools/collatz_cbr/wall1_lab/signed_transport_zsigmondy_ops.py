"""Antisymmetric signed-measure optimal transport, Zsigmondy E_t collisions, & critical extinction ops."""

from __future__ import annotations

from dataclasses import dataclass

from functools import reduce
from itertools import accumulate, combinations
import math
from typing import Dict, Sequence, Tuple

from .fourier_2adic import exact_mu_table_ac, radix2_fft
from .grid2d import (
    LOG2_DIV_LOG3,
    LOG2_DIV_LOG5,
    foil2_continuation_separation,
    strict_ballot_word_counts,
    strict_ballot_words_exact,
    v2,
)
from .probes import fast_prime_factors

_SYSTEM_SPECS: Tuple[Tuple[int, int, str], ...] = (
    (3, 1, "3x+1"),
    (3, -1, "3x-1"),
    (3, 5, "3x+5"),
    (3, 13, "3x+13"),
    (5, 1, "5x+1"),
)


def mult_order_mod_prime(base: int, prime: int) -> int:
    """Return exact multiplicative order `ord_prime(base)` for odd `prime` coprime to `base` loop-free."""
    if prime <= 2 or (prime & 1) == 0:
        raise ValueError(f"mult_order_mod_prime requires odd prime > 2, got {prime}")
    b_mod = base % prime
    if b_mod == 0:
        raise ValueError(f"base {base} must be coprime to prime {prime}")
    if b_mod == 1:
        return 1
    p_minus_1 = prime - 1
    prime_factors = tuple(p_val for p_val, _exp in fast_prime_factors(p_minus_1))

    def _strip_prime(ord_cur: int, p_fac: int) -> int:
        max_pow = max(1, (p_minus_1.bit_length() + 1))

        def _div_step(acc: Tuple[bool, int], _idx: int) -> Tuple[bool, int]:
            done, cur = acc
            if done or (cur % p_fac) != 0:
                return (True, cur)
            cand = cur // p_fac
            if pow(b_mod, cand, prime) == 1:
                return (False, cand)
            return (True, cur)

        _, reduced = reduce(_div_step, range(max_pow), (False, ord_cur))
        return reduced

    return reduce(_strip_prime, prime_factors, p_minus_1)


def _signed_diff_measures(
    nu_pos: Tuple[float, ...],
) -> Tuple[Tuple[float, ...], Tuple[float, ...], Tuple[float, ...], Tuple[float, ...]]:
    """Build exact `(nu_neg, eps, sig, diff)` from `nu_pos` via `DE-0187` mirror `x <-> -x`."""
    mod_n = len(nu_pos)
    mask_n = mod_n - 1
    nu_neg = tuple(nu_pos[(-x_val) & mask_n] for x_val in range(mod_n))
    eps = tuple(0.5 * (nu_pos[x_val] + nu_neg[x_val]) for x_val in range(mod_n))
    sig = tuple(0.5 * (nu_pos[x_val] - nu_neg[x_val]) for x_val in range(mod_n))
    diff = tuple(nu_pos[x_val] - nu_neg[x_val] for x_val in range(mod_n))
    return (nu_neg, eps, sig, diff)


def _circular_w1_and_dual_error(
    diff: Tuple[float, ...],
    check_dual: bool,
) -> Tuple[float, int]:
    """Compute exact circular Archimedean `W_1^{(R)}` and certify its 1-Lipschitz dual witness."""
    mod_n = len(diff)
    inv_n = 1.0 / float(mod_n)
    cdf_vals = tuple(accumulate(diff))
    sorted_cdf = sorted(cdf_vals)
    half_idx = mod_n >> 1
    median_val = 0.5 * (sorted_cdf[half_idx - 1] + sorted_cdf[half_idx])
    w1_arch = inv_n * sum(abs(f_val - median_val) for f_val in cdf_vals)
    if not check_dual:
        return (w1_arch, 0)

    n_gt = sum(1 for f_val in cdf_vals if f_val > median_val)
    n_lt = sum(1 for f_val in cdf_vals if f_val < median_val)
    n_eq = mod_n - n_gt - n_lt
    tie_step = (float(n_lt - n_gt) / float(n_eq)) if n_eq > 0 else 0.0

    def _step_sign(f_val: float) -> float:
        if f_val > median_val:
            return 1.0
        if f_val < median_val:
            return -1.0
        return tie_step

    step_signs = tuple(map(_step_sign, cdf_vals))
    neg_deltas = tuple(-s_val * inv_n for s_val in step_signs[:-1])
    dual_f = (0.0,) + tuple(accumulate(neg_deltas))
    dual_obj = sum(f_val * d_val for f_val, d_val in zip(dual_f, diff))
    closure_err = abs((dual_f[-1] - step_signs[-1] * inv_n) - dual_f[0])

    def _pair_lip_bad(x_val: int) -> int:
        fx = dual_f[x_val]

        def _inner(y_val: int) -> int:
            raw_d = abs(x_val - y_val)
            dist = float(min(raw_d, mod_n - raw_d)) * inv_n
            return 1 if abs(fx - dual_f[y_val]) > dist + 1e-11 else 0

        return sum(map(_inner, range(x_val + 1, mod_n)))

    lip_viols = sum(map(_pair_lip_bad, range(mod_n)))
    obj_viol = 1 if (abs(dual_obj - w1_arch) > 1e-11 or closure_err > 1e-11) else 0
    return (w1_arch, lip_viols + obj_viol)


def _ultrametric_2adic_w1_and_dual_error(
    diff: Tuple[float, ...],
    b_len: int,
    check_dual: bool,
) -> Tuple[float, int]:
    """Compute exact 2-adic ultrametric `W_1^{(2)}` via dyadic folding and certify KR dual."""
    leaf_term = (2.0 ** (-b_len)) * sum(abs(v_val) for v_val in diff)

    def _fold_step(
        acc: Tuple[Tuple[float, ...], float, Tuple[Tuple[float, ...], ...]],
        j_level: int,
    ) -> Tuple[Tuple[float, ...], float, Tuple[Tuple[float, ...], ...]]:
        cur_vals, w1_acc, level_bins = acc
        half = 1 << j_level
        folded = tuple(cur_vals[idx] + cur_vals[idx + half] for idx in range(half))
        weight = 2.0 ** (-(j_level + 1))
        w1_next = w1_acc + weight * sum(abs(v_val) for v_val in folded)
        return (folded, w1_next, level_bins + (folded,))

    _, w1_2adic, coset_bins = reduce(
        _fold_step,
        range(b_len - 1, 0, -1),
        (diff, leaf_term, ()),
    )
    if not check_dual:
        return (w1_2adic, 0)

    def _sgn(val: float) -> float:
        if val > 0.0:
            return 1.0
        if val < 0.0:
            return -1.0
        return 0.0

    # `coset_bins[0]` has level j = B-1, ..., `coset_bins[B-2]` has level j = 1.
    leaf_weight = 2.0 ** (-b_len)

    def _eval_dual_x(x_val: int) -> float:
        high_sum = sum(
            (2.0 ** (-((b_len - 1 - pos) + 1))) * _sgn(bins[x_val & ((1 << (b_len - 1 - pos)) - 1)])
            for pos, bins in enumerate(coset_bins)
        )
        return high_sum + leaf_weight * _sgn(diff[x_val])

    dual_f = tuple(map(_eval_dual_x, range(1 << b_len)))
    dual_obj = sum(f_val * d_val for f_val, d_val in zip(dual_f, diff))

    mod_n = 1 << b_len

    def _pair_lip_bad(x_val: int) -> int:
        fx = dual_f[x_val]

        def _inner(y_val: int) -> int:
            dist = 2.0 ** (-v2(x_val ^ y_val))
            return 1 if abs(fx - dual_f[y_val]) > dist + 1e-11 else 0

        return sum(map(_inner, range(x_val + 1, mod_n)))

    lip_viols = sum(map(_pair_lip_bad, range(mod_n)))
    obj_viol = 1 if abs(dual_obj - w1_2adic) > 1e-11 else 0
    return (w1_2adic, lip_viols + obj_viol)


def _coupled_eo_step_metrics(
    mu_prev: Tuple[complex, ...],
    mu_cur: Tuple[complex, ...],
    p_val: float,
    a_val: int,
    c_val: int,
) -> Tuple[int, float]:
    """Certify exact 2x2 even-odd Fourier step recurrence & return `(rec_viols, sin_pump_share)`."""
    half = len(mu_prev)
    mod_n = 2 * half
    mask_half = half - 1
    mask_mod = mod_n - 1
    inv_a = pow(a_val, -1, mod_n)
    q0_val = 1.0 - p_val
    two_pi_neg = -2.0 * math.pi / float(mod_n)

    def _eval_r(r_val: int) -> Tuple[float, float, float, float]:
        r0 = r_val & mask_half
        ri = (r_val * inv_a) & mask_mod
        r1 = ri & mask_half
        ang = (c_val * ri) & mask_mod
        theta = two_pi_neg * float(ang)
        cos_t = math.cos(theta)
        sin_t = math.sin(theta)
        prev0 = mu_prev[r0]
        prev1 = mu_prev[r1]
        re_new = q0_val * prev0.real + p_val * (cos_t * prev1.real - sin_t * prev1.imag)
        sin_pump = p_val * sin_t * prev1.real
        cos_damp = q0_val * prev0.imag + p_val * cos_t * prev1.imag
        im_new = sin_pump + cos_damp
        err = abs(complex(re_new, im_new) - mu_cur[r_val])
        return (err, sin_pump * sin_pump, cos_damp * cos_damp, abs(mu_cur[r_val].imag))

    evals = tuple(map(_eval_r, range(mod_n)))
    max_err = max(row[0] for row in evals)
    pump_l2 = sum(row[1] for row in evals)
    damp_l2 = sum(row[2] for row in evals)
    denom = pump_l2 + damp_l2
    pump_share = (pump_l2 / denom) if denom > 0.0 else 0.0
    return (1 if max_err > 1e-11 else 0, pump_share)


def _cramer_transport_row(
    b_len: int,
    k_val: int,
    p_val: float,
    a_val: int,
    check_dual: bool,
) -> Tuple[Dict[str, object], Dict[str, int]]:
    """Compute Cramér physical signed transport & coupled 2x2 Fourier metrics at `(b_len, k_val)`."""
    mod_n = 1 << b_len
    mu_prev = exact_mu_table_ac(b_len - 1, p_val, a_val, 1)
    mu_pos = exact_mu_table_ac(b_len, p_val, a_val, 1)
    mu_neg = exact_mu_table_ac(b_len, p_val, a_val, -1)

    eo_viol, pump_share = _coupled_eo_step_metrics(mu_prev, mu_pos, p_val, a_val, 1)

    inv_raw = radix2_fft(mu_pos)
    inv_n = 1.0 / float(mod_n)
    nu_pos = tuple(z.real * inv_n for z in inv_raw)
    max_im = max(abs(z.imag) * inv_n for z in inv_raw)
    sum_nu = sum(nu_pos)
    min_nu = min(nu_pos)
    ifft_viol = 1 if (max_im > 1e-11 or abs(sum_nu - 1.0) > 1e-11 or min_nu < -1e-11) else 0

    nu_neg, _eps, sig, diff = _signed_diff_measures(nu_pos)
    inv_raw_neg = radix2_fft(mu_neg)
    nu_neg_direct = tuple(z.real * inv_n for z in inv_raw_neg)
    f1a_max_err = max(abs(a_v - b_v) for a_v, b_v in zip(nu_neg, nu_neg_direct))
    f1a_viol = 1 if (f1a_max_err > 1e-11 or abs(sum(diff)) > 1e-11) else 0

    tv_val = 0.5 * sum(abs(d_v) for d_v in diff)
    pos_mass = sum(d_v for d_v in diff if d_v > 0.0)
    sig_sum = sum(abs(s_v) for s_v in sig)
    tv_viol = 1 if (tv_val < -1e-11 or tv_val > 1.0 + 1e-11 or abs(tv_val - pos_mass) > 1e-11 or abs(tv_val - sig_sum) > 1e-11) else 0

    w1_arch, w1_arch_viol = _circular_w1_and_dual_error(diff, check_dual=check_dual)
    w1_2adic, w1_2adic_viol = _ultrametric_2adic_w1_and_dual_error(diff, b_len, check_dual=check_dual)

    box_hi = 1 << (b_len - k_val + 1)
    box_lo = box_hi >> 1
    p_plus_box = sum(nu_pos[x_v] for x_v in range(box_lo, box_hi))
    p_minus_box = sum(nu_neg[x_v] for x_v in range(box_lo, box_hi))
    box_gap_over_main = abs(p_plus_box - p_minus_box) * float(1 << k_val)
    kr_arch_bound = float(1 << k_val) * w1_arch
    odd_l2_share = sum(abs(z.imag) ** 2 for z in mu_pos) / max(1e-15, sum(abs(z) ** 2 for z in mu_pos))

    viols = {
        "ifft_prob_viols": ifft_viol,
        "eo_rec_viols": eo_viol,
        "f1a_antisym_viols": f1a_viol,
        "tv_bound_viols": tv_viol,
        "w1_arch_dual_viols": w1_arch_viol,
        "w1_2adic_dual_viols": w1_2adic_viol,
    }
    row: Dict[str, object] = {
        "b": b_len,
        "k": k_val,
        "a": a_val,
        "tv": round(tv_val, 6),
        "w1_arch": round(w1_arch, 6),
        "w1_2adic": round(w1_2adic, 6),
        "kr_arch_2k": round(kr_arch_bound, 5),
        "box_gap_main": round(box_gap_over_main, 6),
        "pump_share": round(pump_share, 5),
        "odd_l2_share": round(odd_l2_share, 5),
    }
    return (row, viols)


def _ballot_transport_row(b_len: int, k_val: int, check_dual: bool) -> Tuple[Dict[str, object], int]:
    """Compute exact strict-ballot signed optimal transport metrics at `(b_len, k_val)`."""
    words = strict_ballot_words_exact(b_len)
    mod_n = 1 << b_len
    inv_n = 1.0 / float(max(1, len(words)))

    def _accum(acc: list, item: Tuple[int, int, int]) -> list:
        acc[item[2]] += inv_n
        return acc

    nu_pos = tuple(reduce(_accum, words, [0.0] * mod_n))
    nu_neg, _eps, sig, diff = _signed_diff_measures(nu_pos)
    tv_val = 0.5 * sum(abs(d_v) for d_v in diff)
    w1_arch, viol_r = _circular_w1_and_dual_error(diff, check_dual=check_dual)
    w1_2adic, viol_2 = _ultrametric_2adic_w1_and_dual_error(diff, b_len, check_dual=check_dual)

    box_hi = 1 << (b_len - k_val + 1)
    box_lo = box_hi >> 1
    p_plus_box = sum(nu_pos[x_v] for x_v in range(box_lo, box_hi))
    p_minus_box = sum(nu_neg[x_v] for x_v in range(box_lo, box_hi))
    mu_bal = tuple(z.conjugate() for z in radix2_fft(nu_pos))
    odd_l2_share = sum(abs(z.imag) ** 2 for z in mu_bal) / max(1e-15, sum(abs(z) ** 2 for z in mu_bal))
    row: Dict[str, object] = {
        "b": b_len,
        "k": k_val,
        "n_words": len(words),
        "tv": round(tv_val, 6),
        "w1_arch": round(w1_arch, 6),
        "w1_2adic": round(w1_2adic, 6),
        "kr_arch_2k": round(float(1 << k_val) * w1_arch, 5),
        "box_gap_main": round(abs(p_plus_box - p_minus_box) * float(1 << k_val), 6),
        "odd_l2_share": round(odd_l2_share, 5),
        "sig_l1": round(2.0 * sum(abs(s_v) for s_v in sig), 6),
    }
    return (row, viol_r + viol_2)


def signed_transport_even_odd_profile(
    max_bits: int = 14,
    max_ballot_bits: int = 12,
    foil_bit: int = 10,
) -> Dict[str, object]:
    """Audit coupled even-odd Fourier transfer and Archimedean / 2-adic Wasserstein-1 on `#593`."""
    b_vals = tuple(range(6, max(6, max_bits) + 1, 2))
    bal_vals = tuple(range(6, max(6, max_ballot_bits) + 1, 2))

    cramer_b2_pairs = tuple(
        _cramer_transport_row(b_val, b_val - 2, LOG2_DIV_LOG3, 3, check_dual=(b_val <= 8))
        for b_val in b_vals
    )
    cramer_half_pairs = tuple(
        _cramer_transport_row(b_val, max(1, b_val // 2), LOG2_DIV_LOG3, 3, check_dual=False)
        for b_val in b_vals
    )
    f5_row, f5_viols = _cramer_transport_row(
        foil_bit, max(1, foil_bit - 2), LOG2_DIV_LOG5, 5, check_dual=(foil_bit <= 8)
    )
    bal_pairs = tuple(
        _ballot_transport_row(b_val, b_val - 2, check_dual=(b_val <= 8))
        for b_val in bal_vals
    )
    sep_rows, foil2_sep = foil2_continuation_separation()

    all_viols = tuple(p[1] for p in cramer_b2_pairs) + tuple(p[1] for p in cramer_half_pairs) + (f5_viols,)
    ifft_viols = sum(v["ifft_prob_viols"] for v in all_viols)
    eo_viols = sum(v["eo_rec_viols"] for v in all_viols)
    f1a_viols = sum(v["f1a_antisym_viols"] for v in all_viols)
    tv_viols = sum(v["tv_bound_viols"] for v in all_viols)
    w1_arch_viols = sum(v["w1_arch_dual_viols"] for v in all_viols) + sum(p[1] for p in bal_pairs)
    w1_2adic_viols = sum(v["w1_2adic_dual_viols"] for v in all_viols)

    cramer_b2_rows = tuple(p[0] for p in cramer_b2_pairs)
    cramer_half_rows = tuple(p[0] for p in cramer_half_pairs)
    bal_rows = tuple(p[0] for p in bal_pairs)
    last_b2 = cramer_b2_rows[-1]
    last_bal = bal_rows[-1]
    return {
        "ifft_prob_viols": ifft_viols,
        "eo_rec_viols": eo_viols,
        "f1a_antisym_viols": f1a_viols,
        "tv_bound_viols": tv_viols,
        "w1_arch_dual_viols": w1_arch_viols,
        "w1_2adic_dual_viols": w1_2adic_viols,
        "foil2_separated": foil2_sep,
        "foil2_rows": sep_rows,
        "cramer_bsub2_rows": cramer_b2_rows,
        "cramer_half_rows": cramer_half_rows,
        "ballot_bsub2_rows": bal_rows,
        "f5_row": f5_row,
        "last_b": last_b2["b"],
        "last_b2_tv": last_b2["tv"],
        "last_b2_w1_arch": last_b2["w1_arch"],
        "last_b2_w1_2adic": last_b2["w1_2adic"],
        "last_b2_kr_arch_2k": last_b2["kr_arch_2k"],
        "last_b2_pump_share": last_b2["pump_share"],
        "last_bal_b": last_bal["b"],
        "last_bal_tv": last_bal["tv"],
        "last_bal_w1_arch": last_bal["w1_arch"],
        "last_bal_w1_2adic": last_bal["w1_2adic"],
        "last_bal_kr_arch_2k": last_bal["kr_arch_2k"],
    }


def _strip_factor_2_and_a(val: int, a_val: int) -> int:
    """Strip factors of 2 and odd primes dividing `a_val` from positive integer `val` loop-free."""
    cur = abs(val) >> v2(abs(val)) if val != 0 else 0
    if cur <= 1:
        return cur
    a_primes = tuple(p for p, _exp in fast_prime_factors(abs(a_val)) if p > 2)

    def _strip_p(rem: int, p_fac: int) -> int:
        max_steps = rem.bit_length() + 2

        def _div(acc: Tuple[bool, int], _idx: int) -> Tuple[bool, int]:
            done, x_cur = acc
            if done or (x_cur % p_fac) != 0:
                return (True, x_cur)
            return (False, x_cur // p_fac)

        _, out_v = reduce(_div, range(max_steps), (False, rem))
        return out_v

    return reduce(_strip_p, a_primes, cur)


def _trace_ballot_seed_zsigmondy(
    x0: int,
    a_val: int,
    c_val: int,
    horizon: int,
) -> Optional[Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], int, int]]:
    """Trace `x0` for `horizon` steps; return exact trajectory tuples iff strictly inside ballot cone."""
    def _step(
        acc: Tuple[bool, Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], int, int],
        t_idx: int,
    ) -> Tuple[bool, Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], int, int]:
        ok, xs, ms, cs, diff_bad, gap_bad = acc
        if not ok:
            return acc
        x_cur = xs[-1]
        m_cur = ms[-1]
        c_cur = cs[-1]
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
        pow_a_nxt = a_val ** m_nxt
        if pow_a_nxt <= pow2_nxt or x_nxt <= 0:
            return (False, xs, ms, cs, diff_bad, gap_bad)
        e_nxt = pow_a_nxt - pow2_nxt
        d_bad = 1 if (pow2_nxt * (x_nxt - x0) != e_nxt * x0 + c_val * c_nxt) else 0
        g_bad = 1 if (c_val > 0 and (x_nxt <= x0 or pow2_nxt * (x_nxt - x0) <= e_nxt * x0)) else 0
        return (True, xs + (x_nxt,), ms + (m_nxt,), cs + (c_nxt,), diff_bad + d_bad, gap_bad + g_bad)

    ok_end, xs_t, ms_t, cs_t, diff_viols, gap_viols = reduce(
        _step, range(horizon), (True, (x0,), (0,), (0,), 0, 0)
    )
    if not ok_end:
        return None
    return (xs_t, ms_t, cs_t, diff_viols, gap_viols)


def _zsigmondy_shell_stats(
    b_len: int,
    a_val: int,
    c_val: int,
    shift_x0: int = 0,
    label: str = "3x+1",
) -> Tuple[Dict[str, object], Dict[str, int]]:
    """Run Zsigmondy `E_t = a^{m_t} - 2^t` & prime-collision checks on `[2^B, 2^(B+1))` survivors."""
    horizon = 2 * b_len
    lo = (1 << b_len) + 1 + shift_x0
    hi = (1 << (b_len + 1)) + shift_x0
    seeds = range(lo, hi, 2)
    pow_2 = tuple(1 << t for t in range(horizon + 1))

    # Random coprime collision rate: `1 - prod_{p > a, p <= 97}(1 - 1/p^2)`.
    small_primes = tuple(p for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97) if p != a_val)
    rand_coll = 1.0 - reduce(lambda acc, p: acc * (1.0 - 1.0 / float(p * p)), small_primes, 1.0)

    inv2_cache: Dict[int, Tuple[float, float]] = {}

    def _prime_ord_and_idx(p_val: int) -> Tuple[float, float]:
        cached = inv2_cache.get(p_val)
        if cached is not None:
            return cached
        ord_2 = mult_order_mod_prime(2, p_val)
        ord_a = mult_order_mod_prime(a_val, p_val)
        inv2 = pow(2, -1, p_val)
        ord_ratio = float(mult_order_mod_prime((a_val * inv2) % p_val, p_val)) / float(p_val - 1)
        lcm_2a = (ord_2 * ord_a) // math.gcd(ord_2, ord_a)
        sub_idx = float(p_val - 1) / float(lcm_2a)
        inv2_cache[p_val] = (ord_ratio, sub_idx)
        return (ord_ratio, sub_idx)

    pair_indices = tuple(combinations(range(horizon + 1), 2))
    mid_t = b_len

    def _eval_seed(x0: int) -> Optional[Tuple[int, int, int, int, float, float, float, float, float, float]]:
        tr = _trace_ballot_seed_zsigmondy(x0, a_val, c_val, horizon)
        if tr is None:
            return None
        xs, ms, cs, diff_bad, gap_bad = tr
        e_L = (a_val ** ms[horizon]) - pow_2[horizon]
        e_mid = (a_val ** ms[mid_t]) - pow_2[mid_t]
        lock_mid_bad = 1 if (
            math.gcd(e_mid, pow_2[mid_t] * (xs[mid_t] - x0)) != math.gcd(e_mid, c_val * cs[mid_t])
            or ((pow_2[mid_t] * (xs[mid_t] - x0) - c_val * cs[mid_t]) % e_mid) != 0
        ) else 0
        lock_L_bad = 1 if (
            math.gcd(e_L, pow_2[horizon] * (xs[horizon] - x0)) != math.gcd(e_L, c_val * cs[horizon])
            or ((pow_2[horizon] * (xs[horizon] - x0) - c_val * cs[horizon]) % e_L) != 0
        ) else 0

        def _check_pair(pair: Tuple[int, int]) -> Tuple[int, int]:
            t1, t2 = pair
            g_raw = math.gcd(xs[t1], xs[t2])
            g_odd = g_raw >> v2(g_raw)
            if g_odd <= 1:
                return (0, 0)
            c_sub = (cs[t2] - (a_val ** (ms[t2] - ms[t1])) * cs[t1]) >> t1
            bad_div = 1 if ((c_val * c_sub) % g_odd) != 0 else 0
            has_coprime_p = 1 if _strip_factor_2_and_a(g_odd, a_val) > 1 else 0
            return (bad_div, has_coprime_p)

        pair_res = tuple(map(_check_pair, pair_indices))
        p_div_bad = sum(r[0] for r in pair_res)
        coll_cnt = sum(r[1] for r in pair_res)
        coll_frac = float(coll_cnt) / float(len(pair_indices))

        g_ec = math.gcd(e_L, abs(c_val) * cs[horizon])
        gcd_sat = (math.log2(float(g_ec)) / math.log2(float(e_L))) if e_L > 1 and g_ec >= 1 else 0.0

        xl_clean = _strip_factor_2_and_a(xs[horizon], a_val)
        xl_primes = tuple(p for p, _exp in fast_prime_factors(xl_clean) if p > a_val) if xl_clean > 1 else ()
        if xl_primes:
            oi_list = tuple(map(_prime_ord_and_idx, xl_primes))
            ord_xL = sum(v[0] for v in oi_list) / float(len(oi_list))
            idx_xL = sum(v[1] for v in oi_list) / float(len(oi_list))
        else:
            ord_xL = 1.0
            idx_xL = 1.0

        el_clean = _strip_factor_2_and_a(e_L, a_val)
        el_primes = tuple(p for p, _exp in fast_prime_factors(el_clean) if p > a_val) if el_clean > 1 else ()
        if el_primes:
            pmax_el = max(el_primes)
            ord_eL, _ = _prime_ord_and_idx(pmax_el)
            pmax_log = math.log2(float(pmax_el)) / math.log2(float(e_L))
        else:
            ord_eL = 1.0
            pmax_log = 0.0

        return (
            diff_bad,
            gap_bad,
            lock_mid_bad + lock_L_bad,
            p_div_bad,
            gcd_sat,
            ord_xL,
            idx_xL,
            ord_eL,
            pmax_log,
            coll_frac,
        )

    survivors = tuple(res for res in map(_eval_seed, seeds) if res is not None)
    n_surv = len(survivors)
    denom = float(max(1, n_surv))
    viols = {
        "diff_eq_viols": sum(s[0] for s in survivors),
        "pos_gap_viols": sum(s[1] for s in survivors),
        "gcd_et_lock_viols": sum(s[2] for s in survivors),
        "prime_return_div_viols": sum(s[3] for s in survivors),
    }
    row: Dict[str, object] = {
        "system": label,
        "b": b_len,
        "horizon": horizon,
        "surv": n_surv,
        "mean_gcd_sat": round(sum(s[4] for s in survivors) / denom, 5) if n_surv else 0.0,
        "max_gcd_sat": round(max(s[4] for s in survivors), 5) if n_surv else 0.0,
        "mean_ord_xL": round(sum(s[5] for s in survivors) / denom, 5) if n_surv else 0.0,
        "mean_idx_2a": round(sum(s[6] for s in survivors) / denom, 4) if n_surv else 0.0,
        "mean_ord_EL": round(sum(s[7] for s in survivors) / denom, 5) if n_surv else 0.0,
        "pmax_EL_ratio": round(sum(s[8] for s in survivors) / denom, 5) if n_surv else 0.0,
        "coll_rate": round(sum(s[9] for s in survivors) / denom, 5) if n_surv else 0.0,
        "rand_coll": round(rand_coll, 5),
    }
    return (row, viols)


def zsigmondy_prime_collision_profile(
    max_bits: int = 14,
    foil_bit: int = 10,
) -> Dict[str, object]:
    """Audit dynamic `E_t = a^{m_t} - 2^t` Zsigmondy prime-order and pairwise collision laws."""
    b_vals = tuple(range(6, max(6, max_bits) + 1, 2))
    b_pairs = tuple(_zsigmondy_shell_stats(b_val, 3, 1, 0, "3x+1") for b_val in b_vals)

    foil_specs = (
        ("3x+1", 3, 1, 0),
        ("3x-1", 3, -1, 0),
        ("3x+5", 3, 5, 0),
        ("3x+13", 3, 13, 0),
        ("5x+1", 5, 1, 0),
        ("Foil3", 3, 1, 1 << (2 * foil_bit)),
    )
    map_pairs = tuple(
        _zsigmondy_shell_stats(foil_bit, spec[1], spec[2], spec[3], spec[0])
        for spec in foil_specs
    )
    all_v = tuple(p[1] for p in b_pairs) + tuple(p[1] for p in map_pairs)
    b_rows = tuple(p[0] for p in b_pairs)
    map_rows = tuple(p[0] for p in map_pairs)
    _, foil2_sep = foil2_continuation_separation()
    last = b_rows[-1]
    return {
        "diff_eq_viols": sum(v["diff_eq_viols"] for v in all_v),
        "pos_gap_viols": sum(v["pos_gap_viols"] for v in all_v),
        "gcd_et_lock_viols": sum(v["gcd_et_lock_viols"] for v in all_v),
        "prime_return_div_viols": sum(v["prime_return_div_viols"] for v in all_v),
        "foil2_separated": foil2_sep,
        "foil_bit": foil_bit,
        "b_rows": b_rows,
        "map_rows": map_rows,
        "last_b": last["b"],
        "last_surv": last["surv"],
        "last_mean_gcd_sat": last["mean_gcd_sat"],
        "last_max_gcd_sat": last["max_gcd_sat"],
        "last_mean_ord_xL": last["mean_ord_xL"],
        "last_mean_idx_2a": last["mean_idx_2a"],
        "last_mean_ord_EL": last["mean_ord_EL"],
        "last_coll_rate": last["coll_rate"],
        "last_rand_coll": last["rand_coll"],
    }


def _extinction_seed_metrics(
    x0: int,
    a_val: int,
    c_val: int,
    l_cap: int,
    pow_2: Tuple[int, ...],
    pow_a: Tuple[int, ...],
) -> Tuple[int, int, int, int, int, float, int]:
    """Trace one odd seed to `tau_bal` (or `l_cap`); return extinction, lag, iff, & glide stats."""
    def _step(
        acc: Tuple[int, int, int, int, int, int, int, float],
        t_idx: int,
    ) -> Tuple[int, int, int, int, int, int, int, float]:
        x_cur, m_cur, c_cur, tau_bal, sigma, end_st, iff_bad, max_x = acc
        if tau_bal <= l_cap and sigma <= l_cap:
            return acc
        if (x_cur & 1) == 1:
            m_nxt = m_cur + 1
            c_nxt = a_val * c_cur + pow_2[t_idx]
            x_nxt = (a_val * x_cur + c_val) >> 1
        else:
            m_nxt = m_cur
            c_nxt = c_cur
            x_nxt = x_cur >> 1
        t_nxt = t_idx + 1
        new_max = float(x_nxt) if float(x_nxt) > max_x else max_x
        new_sigma = t_nxt if (sigma > l_cap and x_nxt < x0) else sigma
        if tau_bal > l_cap and pow_2[t_nxt] > pow_a[m_nxt]:
            lhs_drop = x_nxt < x0
            rhs_drop = (c_val * c_nxt) < ((pow_2[t_nxt] - pow_a[m_nxt]) * x0)
            bad = 1 if lhs_drop != rhs_drop else 0
            return (x_nxt, m_nxt, c_nxt, t_nxt, new_sigma, x_nxt, iff_bad + bad, new_max)
        return (x_nxt, m_nxt, c_nxt, tau_bal, new_sigma, x_nxt if t_nxt == l_cap else end_st, iff_bad, new_max)

    _xc, _mc, _cc, tau_bal, sigma, end_st, iff_bad, max_x = reduce(
        _step, range(l_cap), (x0, 0, 0, l_cap + 1, l_cap + 1, x0, 0, float(x0))
    )
    pos_lag_bad = 1 if (c_val > 0 and sigma < tau_bal) else 0
    glide_bits = math.log2(max(1.0, max_x / float(x0)))
    return (tau_bal, sigma, pos_lag_bad, iff_bad, end_st, glide_bits, x0)


def _extinction_shell_stats(
    b_len: int,
    a_val: int,
    c_val: int,
    max_mult: int,
    shift_x0: int = 0,
    label: str = "3x+1",
) -> Tuple[Dict[str, object], Dict[str, int]]:
    """Measure full `[2^B, 2^(B+1))` extinction geometry up to `L_cap = max_mult * B`."""
    l_cap = max_mult * b_len
    dp_counts = strict_ballot_word_counts(l_cap, a_val)
    pow_2 = tuple(1 << t for t in range(l_cap + 1))
    pow_a = tuple(a_val ** m for m in range(l_cap + 1))
    dp_bad = sum(
        1
        for t in range(1, l_cap + 1)
        if dp_counts[t] < 0 or dp_counts[t] > pow_2[t] or (dp_counts[t] * pow_2[t - 1] > dp_counts[t - 1] * pow_2[t])
    )

    lo = (1 << b_len) + 1 + shift_x0
    hi = (1 << (b_len + 1)) + shift_x0
    seeds = tuple(range(lo, hi, 2))
    n_seeds = len(seeds)
    records = tuple(
        _extinction_seed_metrics(x0, a_val, c_val, l_cap, pow_2, pow_a)
        for x0 in seeds
    )
    pos_lag_viols = sum(r[2] for r in records)
    overshoot_iff_viols = sum(r[3] for r in records)

    mults = (2, 4, 6, 8, 10, 12, max_mult)
    horizons = tuple(m * b_len for m in mults)

    def _count_gt(h_val: int) -> int:
        return sum(1 for r in records if r[0] > h_val)

    surv_counts = tuple(map(_count_gt, horizons))
    exp_counts = tuple(float(n_seeds * dp_counts[h_val]) / float(pow_2[h_val - 1]) for h_val in horizons[:4])
    obs_exp = tuple(
        round(float(obs) / exp, 4) if exp > 0.0 else 0.0
        for obs, exp in zip(surv_counts[:4], exp_counts)
    )

    l_ext = max(r[0] - 1 for r in records)
    l_ext_ratio = float(l_ext) / float(b_len)
    lag_gt0_frac = sum(1 for r in records if r[1] > r[0]) / float(max(1, n_seeds))
    lag_lt0_frac = sum(1 for r in records if r[1] < r[0]) / float(max(1, n_seeds))
    mean_glide = sum(r[5] for r in records) / float(max(1, n_seeds))

    late_cut = 4 * b_len
    late_recs = tuple(r for r in records if (r[0] - 1) > late_cut)
    if len(late_recs) < 2:
        late_recs = tuple(r for r in records if (r[0] - 1) > 2 * b_len)
    if len(late_recs) >= 2:
        coal_ratio = float(len(set(r[4] for r in late_recs))) / float(len(late_recs))
        late_x0s = tuple(r[6] for r in late_recs[:40])
        pair_v2s = tuple(
            v2(pair[0] ^ pair[1])
            for pair in combinations(late_x0s, 2)
        )
        mean_late_v2 = sum(pair_v2s) / float(max(1, len(pair_v2s)))
    else:
        coal_ratio = 1.0
        mean_late_v2 = 0.0

    viols = {
        "pos_lag_viols": pos_lag_viols,
        "overshoot_iff_viols": overshoot_iff_viols,
        "dp_expect_viols": dp_bad,
    }
    row: Dict[str, object] = {
        "system": label,
        "b": b_len,
        "seeds": n_seeds,
        "l_ext": l_ext,
        "l_ext_over_b": round(l_ext_ratio, 4),
        "surv_vec": surv_counts,
        "obs_over_exp": obs_exp,
        "lag_gt0_frac": round(lag_gt0_frac, 4),
        "lag_lt0_frac": round(lag_lt0_frac, 4),
        "coal_ratio": round(coal_ratio, 4),
        "mean_late_v2": round(mean_late_v2, 4),
        "mean_glide_bits": round(mean_glide, 4),
    }
    return (row, viols)


def critical_horizon_extinction_profile(
    max_bits: int = 14,
    foil_bit: int = 10,
    max_mult: int = 21,
) -> Dict[str, object]:
    """Audit full `[2^B, 2^(B+1))` extinction up to `L = max_mult * B` across maps and shells."""
    b_vals = tuple(range(4, max(4, max_bits) + 1, 2))
    b_pairs = tuple(_extinction_shell_stats(b_val, 3, 1, max_mult, 0, "3x+1") for b_val in b_vals)

    foil_specs = (
        ("3x+1", 3, 1, 0),
        ("3x-1", 3, -1, 0),
        ("3x+5", 3, 5, 0),
        ("3x+13", 3, 13, 0),
        ("5x+1", 5, 1, 0),
        ("Foil3", 3, 1, 1 << (2 * foil_bit)),
    )
    map_pairs = tuple(
        _extinction_shell_stats(foil_bit, spec[1], spec[2], max_mult, spec[3], spec[0])
        for spec in foil_specs
    )
    all_v = tuple(p[1] for p in b_pairs) + tuple(p[1] for p in map_pairs)
    b_rows = tuple(p[0] for p in b_pairs)
    map_rows = tuple(p[0] for p in map_pairs)
    _, foil2_sep = foil2_continuation_separation()
    last = b_rows[-1]
    return {
        "pos_lag_viols": sum(v["pos_lag_viols"] for v in all_v),
        "overshoot_iff_viols": sum(v["overshoot_iff_viols"] for v in all_v),
        "dp_expect_viols": sum(v["dp_expect_viols"] for v in all_v),
        "foil2_separated": foil2_sep,
        "foil_bit": foil_bit,
        "b_rows": b_rows,
        "map_rows": map_rows,
        "last_b": last["b"],
        "last_l_ext": last["l_ext"],
        "last_l_ext_over_b": last["l_ext_over_b"],
        "last_surv_vec": last["surv_vec"],
        "last_obs_over_exp": last["obs_over_exp"],
        "last_lag_gt0_frac": last["lag_gt0_frac"],
        "last_coal_ratio": last["coal_ratio"],
    }


@dataclass(frozen=True)
class SignedTransportZsigmondyAnalyzer:
    """Immutable OOP facade over W_1 optimal transport, Zsigmondy orders, & horizon extinction."""

    mult_order_mod_prime = staticmethod(mult_order_mod_prime)
    signed_transport_even_odd_profile = staticmethod(signed_transport_even_odd_profile)
    zsigmondy_prime_collision_profile = staticmethod(zsigmondy_prime_collision_profile)
    critical_horizon_extinction_profile = staticmethod(critical_horizon_extinction_profile)


__all__ = [
    "SignedTransportZsigmondyAnalyzer",
    "critical_horizon_extinction_profile",
    "mult_order_mod_prime",
    "signed_transport_even_odd_profile",
    "zsigmondy_prime_collision_profile",
]

# APAF Bioinformatics | signed_transport_zsigmondy_ops.py | Approved | 2026-12-19
