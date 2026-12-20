"""Upward-exit censuses, convergent chords, Bernstein conjugacy, dual compression, & percolation."""

from __future__ import annotations

from dataclasses import dataclass

from functools import reduce
from itertools import accumulate, islice, repeat, takewhile
import math
from typing import Dict, Optional, Sequence, Tuple

from .domain_base import BaseDomainAnalyzer
from .grid2d import (
    LOG2_3,
    strict_ballot_word_counts,
    v2,
    v3,
)
from .models import Orbit
from .probes import fast_prime_factors


def orbit_cycle_period_and_carry(
    orbit: Orbit,
) -> Tuple[Optional[Tuple[int, int, int]], int, int]:
    """Extract first cycle `(L_per, m_per, D)` if periodic within `orbit.horizon`, plus `#567` carry-active count."""
    states = orbit.states
    word_bits = orbit.word.bits

    def _step(
        acc: Tuple[Dict[int, Tuple[int, int]], Optional[Tuple[int, int, int]], int, int],
        idx: int,
    ) -> Tuple[Dict[int, Tuple[int, int]], Optional[Tuple[int, int, int]], int, int]:
        seen, cyc, m_cur, ca_cnt = acc
        y_v = states[idx]
        nxt_cyc = cyc
        if nxt_cyc is None and (y_v in seen):
            t0, m0 = seen[y_v]
            l_per = idx - t0
            dm = m_cur - m0
            d_val = (1 << l_per) - (orbit.map.a ** dm)
            nxt_cyc = (l_per, dm, d_val)
        elif nxt_cyc is None:
            seen[y_v] = (idx, m_cur)
        is_ca = ((y_v & 1) == 1) and ((y_v & (y_v >> 1)) != 0)
        nxt_m = m_cur + (1 if (idx < orbit.word.length and ((word_bits >> idx) & 1) == 1) else 0)
        return (seen, nxt_cyc, nxt_m, ca_cnt + (1 if is_ca else 0))

    _, cycle_info, _, carry_active_cnt = reduce(
        _step,
        range(len(states) - 1),
        ({}, None, 0, 0),
    )
    return (cycle_info, carry_active_cnt, orbit.horizon)


def horizon_b_state_pair(b_len: int, ones: int, c_val: int) -> Tuple[int, int, int, int, int]:
    """Return exact `(x0_pos, y_pos, x0_neg, y_neg, eps_carry)` on `[2^B, 2^(B+1))` for `(b_len, ones, c_val)`."""
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    p3 = 3 ** ones
    inv3_b = pow(p3 % mod_b, -1, mod_b)
    z_pos = (-inv3_b * c_val) & mask_b
    x0_pos = mod_b + z_pos
    y_pos = (p3 * x0_pos + c_val) >> b_len
    x0_neg = (3 << b_len) - x0_pos
    y_neg = (p3 * x0_neg - c_val) >> b_len
    eps_carry = ((y_pos - p3) // p3) if ones >= 1 else 0
    return (x0_pos, y_pos, x0_neg, y_neg, eps_carry)

def shell_ballot_and_upward_exit_census(
    b_len: int,
    map_a: int = 3,
    map_c: int = 1,
    shell_mult: int = 1,
    max_steps: Optional[int] = None,
) -> Dict[str, object]:
    """Scan all odd seeds on `[shell_mult*2^B, (shell_mult+1)*2^B)` for strict-ballot & upward-exit depth."""
    pow_2b = 1 << b_len
    lo_bound = shell_mult * pow_2b
    hi_bound = (shell_mult + 1) * pow_2b
    step_cap = max_steps if max_steps is not None else max(140, 21 * b_len)
    horizons = (b_len, 2 * b_len, 3 * b_len, 4 * b_len)
    up_horizons = (b_len + 1, 2 * b_len, 3 * b_len, 4 * b_len)

    def _ballot_depth(x0: int) -> int:
        def _advance(st: Tuple[int, int, int, int, bool], _step: object) -> Tuple[int, int, int, int, bool]:
            t_cur, y_cur, p_a, p_2, _ok = st
            is_odd = y_cur & 1
            y_nxt = (map_a * y_cur + map_c) >> 1 if is_odd else (y_cur >> 1)
            p_a_nxt = p_a * map_a if is_odd else p_a
            p_2_nxt = p_2 << 1
            alive = (y_nxt > 0) and (p_a_nxt > p_2_nxt)
            return (t_cur + 1, y_nxt, p_a_nxt, p_2_nxt, alive)

        stream = islice(accumulate(repeat(None, step_cap), _advance, initial=(0, x0, 1, 1, True)), 1, None)
        return sum(1 for _ in takewhile(lambda st: st[4], stream))

    def _upward_depth(x0: int) -> int:
        if (map_a * x0 + map_c) < (hi_bound << 1):
            return 0

        def _advance_u(st: Tuple[int, int, bool], _step: object) -> Tuple[int, int, bool]:
            t_cur, y_cur, _ok = st
            y_nxt = (map_a * y_cur + map_c) >> 1 if (y_cur & 1) else (y_cur >> 1)
            return (t_cur + 1, y_nxt, y_nxt >= hi_bound)

        stream = islice(accumulate(repeat(None, step_cap), _advance_u, initial=(0, x0, True)), 1, None)
        return sum(1 for _ in takewhile(lambda st: st[2], stream))

    odd_seeds = range(lo_bound + 1, hi_bound, 2)

    def _scan_acc(
        acc: Tuple[int, int, int, int, int, list, list],
        x0: int,
    ) -> Tuple[int, int, int, int, int, list, list]:
        cnt, max_bl, max_seed, max_ul, max_useed, b_cnts, u_cnts = acc
        b_d = _ballot_depth(x0)
        u_d = _upward_depth(x0)
        if b_d > max_bl:
            max_bl, max_seed = b_d, x0
        if u_d > max_ul:
            max_ul, max_useed = u_d, x0
        if b_d >= horizons[0]:
            b_cnts[0] += 1
            if b_d >= horizons[1]:
                b_cnts[1] += 1
                if b_d >= horizons[2]:
                    b_cnts[2] += 1
                    if b_d >= horizons[3]:
                        b_cnts[3] += 1
        if u_d >= up_horizons[0]:
            u_cnts[0] += 1
            if u_d >= up_horizons[1]:
                u_cnts[1] += 1
                if u_d >= up_horizons[2]:
                    u_cnts[2] += 1
                    if u_d >= up_horizons[3]:
                        u_cnts[3] += 1
        return (cnt + 1, max_bl, max_seed, max_ul, max_useed, b_cnts, u_cnts)

    seed_cnt, max_bl, max_seed, max_ul, max_useed, b_cnts, u_cnts = reduce(
        _scan_acc,
        odd_seeds,
        (0, -1, lo_bound + 1, -1, lo_bound + 1, [0, 0, 0, 0], [0, 0, 0, 0]),
    )

    # Exact diagnostic trace on longest-lived strict-ballot seed max_seed.
    l_diag = min(max(max_bl, 1), step_cap)

    def _trace_clean(
        st: Tuple[int, int, int, int, float, float, float],
        _idx: object,
    ) -> Tuple[int, int, int, int, float, float, float]:
        t_cur, y_cur, m_cur, c_cur, d_plus, min_rat, max_l2 = st
        if y_cur & 1:
            y_nxt = (map_a * y_cur + map_c) >> 1
            c_nxt = map_a * c_cur + (1 << t_cur)
            denom = float(map_a * y_cur)
            d_nxt = d_plus + (math.log(1.0 + float(map_c) / denom) if (1.0 + float(map_c) / denom) > 0.0 else 0.0)
            m_nxt = m_cur + 1
        else:
            y_nxt = y_cur >> 1
            c_nxt = c_cur
            d_nxt = d_plus
            m_nxt = m_cur
        rat = float(y_nxt) / float(pow_2b)
        return (
            t_cur + 1,
            y_nxt,
            m_nxt,
            c_nxt,
            d_nxt,
            min(min_rat, rat),
            max(max_l2, math.log2(rat) if rat > 0.0 else -99.0),
        )

    _, y_end, m_end, c_end, delta_plus, min_ratio, max_log2_ratio = reduce(
        _trace_clean,
        range(l_diag),
        (0, max_seed, 0, 0, 0.0, float(max_seed) / float(pow_2b), math.log2(float(max_seed) / float(pow_2b))),
    )
    lhs_id = (1 << l_diag) * (y_end - max_seed)
    rhs_id = ((map_a ** m_end) - (1 << l_diag)) * max_seed + map_c * c_end
    dioph_gap = float(m_end) * math.log(float(map_a)) - float(l_diag) * math.log(2.0)

    return {
        "B": b_len,
        "map_a": map_a,
        "map_c": map_c,
        "shell_mult": shell_mult,
        "odd_seeds": seed_cnt,
        "step_cap": step_cap,
        "extinct_L": (max_bl + 1) if max_bl < step_cap else step_cap,
        "max_ballot_L": max_bl,
        "max_seed": max_seed,
        "extinct_L_up": (max_ul + 1) if max_ul < step_cap else step_cap,
        "max_up_L": max_ul,
        "max_up_seed": max_useed,
        "ballot_surv_B_2B_3B_4B": tuple(b_cnts),
        "up_surv_B1_2B_3B_4B": tuple(u_cnts),
        "m_end": m_end,
        "delta_plus": delta_plus,
        "dioph_gap": dioph_gap,
        "min_ratio_y_over_2B": min_ratio,
        "max_log2_ratio": max_log2_ratio,
        "ghost_sign_viol": 0 if lhs_id == rhs_id else 1,
    }

def best_2_3_convergent_chords(
    max_dt: int = 90,
    gap_cap: float = 0.22,
) -> Tuple[Tuple[int, int, float, int], ...]:
    """Return loop-free near-critical `{2, 3}` chord lengths `(dt, dm, surplus, 2^dt - 3^dm)`."""
    def _build_entry(dt: int) -> Tuple[int, int, float, int]:
        dm = max(1, int(round(float(dt) / LOG2_3)))
        surplus = float(dm) * LOG2_3 - float(dt)
        return (dt, dm, surplus, (1 << dt) - (3 ** dm))

    return tuple(
        filter(
            lambda entry: abs(entry[2]) <= gap_cap,
            map(_build_entry, range(1, max_dt + 1)),
        )
    )

def monotone_lyapunov_prefix_table(
    bits: Sequence[int],
    a_mult: int = 3,
) -> Tuple[Tuple[int, int, int, int, float], ...]:
    """Return exact `(t, m_t, word_c_t, zero_word_c_t, surplus_bits_t)` along a parity word loop-free."""
    log2_a = math.log2(float(a_mult))

    def _step(
        acc: Tuple[int, int, int, int, float],
        item: Tuple[int, int],
    ) -> Tuple[int, int, int, int, float]:
        t_cur, m_cur, wc_cur, zwc_cur, _ = acc
        t_idx, bit = item
        if bit == 1:
            m_next = m_cur + 1
            wc_next = a_mult * wc_cur + (1 << t_idx)
            zwc_next = a_mult * zwc_cur
        else:
            m_next = m_cur
            wc_next = wc_cur
            zwc_next = zwc_cur + (1 << t_idx)
        surplus_next = float(m_next) * log2_a - float(t_idx + 1)
        return (t_cur + 1, m_next, wc_next, zwc_next, surplus_next)

    return tuple(accumulate(enumerate(bits), _step, initial=(0, 0, 0, 0, 0.0)))

def two_checkpoint_chord_metrics(
    prefix_tbl: Sequence[Tuple[int, int, int, int, float]],
    states: Sequence[int],
    c_off: int,
    t1: int,
    t2: int,
) -> Dict[str, object]:
    """Compute exact inter-checkpoint chord identity, cross-determinant, and Baker-gap dilution."""
    if t1 < 0 or t2 <= t1 or t2 >= len(states) or t2 >= len(prefix_tbl):
        raise ValueError(f"Invalid checkpoint pair ({t1}, {t2}) for length {len(states)}")
    _, m1, wc1, zwc1, s1 = prefix_tbl[t1]
    _, m2, wc2, zwc2, s2 = prefix_tbl[t2]
    dt = t2 - t1
    dm = m2 - m1
    p3_dm = 3 ** dm
    p2_dt = 1 << dt
    zwc_chord = (zwc2 - p3_dm * zwc1) >> t1
    chord_eq_err = abs(
        (p2_dt * (states[t2] + c_off) - p3_dm * (states[t1] + c_off)) - c_off * zwc_chord
    )
    det_c_elim_err = abs(
        ((1 << t1) * states[t1] - (3 ** m1) * states[0]) * wc2
        - ((1 << t2) * states[t2] - (3 ** m2) * states[0]) * wc1
    )
    z_chord = float(zwc_chord) / float(p3_dm)
    denom_y1 = states[t1] + c_off
    defect_ratio = abs(float(c_off) * z_chord / float(denom_y1)) if denom_y1 != 0 else 0.0
    arch_gap = abs(float(p3_dm) / float(p2_dt) - 1.0)
    defect_over_gap = (defect_ratio / arch_gap) if arch_gap > 0.0 else 0.0
    return {
        "t1": t1,
        "t2": t2,
        "dt": dt,
        "dm": dm,
        "surplus_t1": s1,
        "surplus_t2": s2,
        "zwc_chord": zwc_chord,
        "chord_eq_err": chord_eq_err,
        "det_c_elim_err": det_c_elim_err,
        "z_chord": z_chord,
        "defect_ratio": defect_ratio,
        "arch_gap": arch_gap,
        "defect_over_gap": defect_over_gap,
        "is_repeat": states[t2] == states[t1],
    }

def bernstein_two_adic_conjugacy_orbit(
    x0: int,
    l_steps: int,
    a_val: int = 3,
    c_val: int = 1,
) -> Dict[str, object]:
    """Run shortcut orbit & verify Bernstein truncated 2-adic conjugacy `x_0 === -c sum 3^{-j-1} 2^{s_j} (mod 2^L)`."""
    if x0 < 0 or l_steps <= 0 or a_val < 3 or (a_val & 1) == 0:
        raise ValueError("bernstein_two_adic_conjugacy_orbit requires x0 >= 0, l_steps >= 1, odd a_val >= 3")
    mod_2l = 1 << l_steps
    mask_2l = mod_2l - 1
    inv_a = pow(a_val, -1, mod_2l)
    log_a_2 = math.log(2.0) / math.log(float(a_val))

    def _step(
        acc: Tuple[int, int, int, bool, int, int, int, int],
        t_idx: int,
    ) -> Tuple[int, int, int, bool, int, int, int, int]:
        y_cur, m_cur, mask_cur, ok_ballot, c_word, bern_sum, pa_cur, inva_p = acc
        pow2_t = 1 << t_idx
        if y_cur & 1:
            y_nxt = (a_val * y_cur + c_val) >> 1
            m_nxt = m_cur + 1
            mask_nxt = mask_cur | pow2_t
            c_word_nxt = a_val * c_word + pow2_t
            inva_nxt = (inva_p * inv_a) & mask_2l
            bern_nxt = (bern_sum - c_val * inva_nxt * pow2_t) & mask_2l
            pa_nxt = pa_cur * a_val
        else:
            y_nxt = y_cur >> 1
            m_nxt = m_cur
            mask_nxt = mask_cur
            c_word_nxt = c_word
            inva_nxt = inva_p
            bern_nxt = bern_sum
            pa_nxt = pa_cur
        ok_nxt = ok_ballot and (float(m_nxt) > float(t_idx + 1) * log_a_2)
        return (y_nxt, m_nxt, mask_nxt, ok_nxt, c_word_nxt, bern_nxt, pa_nxt, inva_nxt)

    y_final, m_ones, word_mask, in_strict_ballot, c_word, bern_x0, pow_a_m, _ = reduce(
        _step,
        range(l_steps),
        (x0, 0, 0, True, 0, 0, 1, 1),
    )
    exact_eq_viol = 0 if (pow_a_m * x0 + c_val * c_word == mod_2l * y_final) else 1
    bernstein_mod_viol = 0 if ((x0 & mask_2l) == bern_x0) else 1
    return {
        "x0": x0,
        "l_steps": l_steps,
        "y_l": y_final,
        "m_ones": m_ones,
        "word_mask": word_mask,
        "in_strict_ballot": in_strict_ballot,
        "bernstein_x0_mod_2l": bern_x0,
        "bernstein_mod_viol": bernstein_mod_viol,
        "exact_eq_viol": exact_eq_viol,
    }

def safe_radical_and_cofactor(n_val: int, max_exact_bits: int = 56) -> Tuple[int, bool]:
    """Compute exact radical below `max_exact_bits`, else small-prime stripped upper radical bound."""
    an = abs(n_val)
    if an <= 1:
        return (1, True)
    if an.bit_length() <= max_exact_bits:
        rad = reduce(lambda acc, pe: acc * pe[0], fast_prime_factors(an), 1)
        return (rad, True)
    small_primes = (
        5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
        101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
        193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
    )

    def _strip(acc: Tuple[int, int], p_val: int) -> Tuple[int, int]:
        rem, rad = acc
        if (rem % p_val) != 0:
            return acc
        rem_next = reduce(
            lambda r_c, _i: (r_c // p_val) if (r_c % p_val == 0) else r_c,
            range(rem.bit_length() + 1),
            rem,
        )
        return (rem_next, rad * p_val)

    rem_cof, rad_small = reduce(_strip, small_primes, (an, 1))
    return (rad_small * rem_cof, rem_cof <= 1)

def dual_quotient_abc_champion_profile(
    x0: int,
    l_steps: int,
    a_val: int = 3,
    c_val: int = 1,
    max_exact_factor_bits: int = 56,
) -> Dict[str, object]:
    """Compute exact `#564` quotient-remainder `2^L y_L = a^m (x_0 + q_L) + r_L` & coprime `abc` radical quality."""
    bern = bernstein_two_adic_conjugacy_orbit(x0, l_steps, a_val=a_val, c_val=c_val)
    y_l = int(bern["y_l"])
    m_ones = int(bern["m_ones"])
    pow_a = a_val ** m_ones
    mod_2l = 1 << l_steps
    c_term = mod_2l * y_l - pow_a * x0
    q_l, r_l = divmod(c_term, pow_a)
    quot_rem_viol = 0 if ((mod_2l * y_l == pow_a * (x0 + q_l) + r_l) and (0 <= r_l < pow_a)) else 1

    a0 = mod_2l * y_l
    b0 = pow_a * x0
    c0 = abs(c_term)
    g_val = math.gcd(math.gcd(a0, b0), c0)
    a_red = a0 // g_val
    b_red = b0 // g_val
    c_red = c0 // g_val
    coprime_eq_viol = 0 if ((abs(a_red - b_red) == c_red) and (math.gcd(a_red, b_red) == 1)) else 1

    def _strip_base(n_val: int, base: int) -> Tuple[int, bool]:
        if n_val == 0 or (n_val % base) != 0:
            return (n_val, False)
        rem = reduce(
            lambda cur, _i: (cur // base) if (cur % base == 0) else cur,
            range(n_val.bit_length() + 1),
            n_val,
        )
        return (rem, True)

    def _rad_term(n_val: int) -> Tuple[int, bool]:
        if n_val <= 1:
            return (1, True)
        v2_cnt = v2(n_val)
        n1 = n_val >> v2_cnt
        has2 = v2_cnt > 0
        n2, has_a = _strip_base(n1, a_val)
        rad_cof, is_ex = safe_radical_and_cofactor(n2, max_exact_bits=max_exact_factor_bits)
        mult = (2 if has2 else 1) * (a_val if has_a else 1)
        return (mult * rad_cof, is_ex)

    ra, ex_a = _rad_term(a_red)
    rb, ex_b = _rad_term(b_red)
    rc, ex_c = _rad_term(c_red)
    rad_abc = max(2, ra * rb * rc)
    max_term = max(a_red, b_red, c_red, 2)
    abc_quality = math.log(float(max_term)) / math.log(float(rad_abc))

    return {
        "x0": x0,
        "l_steps": l_steps,
        "m_ones": m_ones,
        "y_l": y_l,
        "q_l": q_l,
        "r_l": r_l,
        "q_over_x0": float(q_l) / float(max(1, x0)),
        "signed_shift_sign": 1 if q_l > 0 else (-1 if q_l < 0 else 0),
        "in_strict_ballot": bool(bern["in_strict_ballot"]),
        "abc_quality": abc_quality,
        "abc_is_exact": ex_a and ex_b and ex_c,
        "quot_rem_viol": quot_rem_viol + int(bern["exact_eq_viol"]),
        "coprime_eq_viol": coprime_eq_viol,
    }

def dual_compression_and_v3_shift_profile(
    x0: int,
    l_steps: int,
    a_val: int = 3,
    c_val: int = 1,
    shell_b: Optional[int] = None,
) -> Dict[str, object]:
    """Compute `#564` dual 3-adic compression margin and exact `v_3(y_t + c)` run-reset / mod-3 telemetry."""
    if l_steps < 1 or a_val < 3 or (a_val & 1) == 0:
        raise ValueError("dual_compression_and_v3_shift_profile requires l_steps >= 1 and odd a_val >= 3")
    b_eff = shell_b if shell_b is not None else max(1, x0.bit_length() - 1)
    c_mod3 = c_val % 3
    init_v3 = v3(x0 + c_val, max_steps=max(8, x0.bit_length() + 4)) if a_val == 3 else 0

    def _step(acc: Tuple[int, int, int, int, int, int, int, int, int, bool, int, int, int], t_idx: int) -> Tuple[int, int, int, int, int, int, int, int, int, bool, int, int, int]:
        (
            cur_y,
            m_ones,
            wc_val,
            cur_v3,
            max_v3,
            sum_v3,
            v3_inc_v,
            v3_rst_v,
            mod3_v,
            ballot_ok,
            pow2_t,
            powa_t,
            odd_y_cnt,
        ) = acc
        bit = cur_y & 1
        pow2_next = pow2_t << 1
        if bit == 1:
            nxt_y = (a_val * cur_y + c_val) >> 1
            nxt_m = m_ones + 1
            nxt_wc = a_val * wc_val + (1 << t_idx)
            nxt_powa = powa_t * a_val
        else:
            nxt_y = cur_y >> 1
            nxt_m = m_ones
            nxt_wc = wc_val
            nxt_powa = powa_t

        nxt_ballot = ballot_ok and (pow2_next < nxt_powa)
        if a_val == 3:
            nxt_v3 = v3(nxt_y + c_val, max_steps=max(8, nxt_y.bit_length() + l_steps + 4))
            if bit == 1:
                if nxt_v3 != cur_v3 + 1:
                    v3_inc_v += 1
                expected_mod3 = (-c_mod3) % 3
                if c_mod3 != 0 and (nxt_y % 3) != expected_mod3:
                    mod3_v += 1
            else:
                if c_mod3 != 0 and cur_v3 >= 1 and nxt_v3 != 0:
                    v3_rst_v += 1
        else:
            nxt_v3 = 0

        nxt_max_v3 = max(max_v3, nxt_v3)
        nxt_sum_v3 = sum_v3 + nxt_v3
        nxt_odd_y_cnt = odd_y_cnt + (1 if bit == 1 else 0)
        return (
            nxt_y,
            nxt_m,
            nxt_wc,
            nxt_v3,
            nxt_max_v3,
            nxt_sum_v3,
            v3_inc_v,
            v3_rst_v,
            mod3_v,
            nxt_ballot,
            pow2_next,
            nxt_powa,
            nxt_odd_y_cnt,
        )

    init_state = (x0, 0, 0, init_v3, init_v3, init_v3, 0, 0, 0, True, 1, 1, 0)
    (
        y_l,
        m_ones,
        wc_l,
        _end_v3,
        max_v3_run,
        sum_v3_run,
        v3_inc_viol,
        v3_reset_viol,
        mod3_odd_viol,
        in_strict_ballot,
        _p2,
        pow_a_m,
        _oyc,
    ) = reduce(_step, range(l_steps), init_state)

    exact_eq_viol = 0 if ((y_l << l_steps) == pow_a_m * x0 + c_val * wc_l) else 1
    shift_exp = max(0, l_steps - b_eff)
    dual_lhs = y_l << shift_exp
    dual_rhs = 3 * pow_a_m
    dual_compressed = dual_lhs < dual_rhs
    gamma_dual = (float(m_ones) * math.log2(float(a_val)) - math.log2(float(max(1, abs(y_l))))) - float(shift_exp)
    odd_mod3_class = ((-c_mod3) % 3) if (a_val == 3 and c_mod3 != 0) else -1

    return {
        "x0": x0,
        "l_steps": l_steps,
        "b_eff": b_eff,
        "a_val": a_val,
        "c_val": c_val,
        "m_ones": m_ones,
        "y_l": y_l,
        "wc_l": wc_l,
        "in_strict_ballot": in_strict_ballot,
        "dual_compressed": dual_compressed,
        "dual_ratio": (float(dual_lhs) / float(dual_rhs)) if dual_rhs > 0 else 0.0,
        "gamma_dual": gamma_dual,
        "max_v3_run": max_v3_run,
        "mean_v3_run": float(sum_v3_run) / float(l_steps + 1),
        "odd_mod3_class": odd_mod3_class,
        "exact_eq_viol": exact_eq_viol,
        "v3_inc_viol": v3_inc_viol,
        "v3_reset_viol": v3_reset_viol,
        "mod3_odd_viol": mod3_odd_viol,
    }

def upward_exit_backward_preimage_profile(
    shell_b: int,
    l_steps: int,
    a_val: int = 3,
    c_val: int = 1,
    shell_mult: int = 1,
) -> Dict[str, object]:
    """Profile `#579` upward-exit finset `U_{B,L}` backward preimages `T_{a,c}^{-1}` & first empty `L_up*`."""
    if shell_b < 4 or l_steps < 2 or a_val < 3 or (a_val & 1) == 0 or shell_mult < 1:
        raise ValueError("upward_exit_backward_preimage_profile requires shell_b>=4, l_steps>=2, odd a>=3, shell_mult>=1")
    pow_2b = 1 << shell_b
    lo_bound = shell_mult * pow_2b
    hi_bound = lo_bound + pow_2b

    def _next_step(y_v: int) -> int:
        return ((a_val * y_v + c_val) >> 1) if (y_v & 1) else (y_v >> 1)

    def _is_upward(x0: int) -> bool:
        if (x0 & 1) == 0 or ((a_val * x0 + c_val) < (hi_bound << 1)):
            return False

        def _adv(st: Tuple[int, bool], _step: object) -> Tuple[int, bool]:
            y_nxt = _next_step(st[0])
            return (y_nxt, y_nxt >= hi_bound)

        stream = islice(accumulate(repeat(None, l_steps), _adv, initial=(x0, True)), 1, None)
        return all(st[1] for st in stream)

    up_seeds = tuple(x0 for x0 in range(lo_bound + 1, hi_bound, 2) if _is_upward(x0))
    up_cnt = len(up_seeds)
    top_sixth_viols = (
        sum(1 for x0 in up_seeds if (a_val * x0 + c_val) < (hi_bound << 1))
        if (shell_mult == 1 and a_val == 3)
        else 0
    )
    expected_mod4 = (4 - (c_val % 4)) % 4
    mod4_lock_viols = (
        sum(1 for x0 in up_seeds if (x0 & 3) != expected_mod4)
        if (shell_mult == 1 and a_val == 3 and l_steps >= 2)
        else 0
    )

    def _preimages(y_v: int) -> Tuple[int, Optional[int]]:
        p_even = y_v << 1
        num = p_even - c_val
        if num > 0 and (num % a_val) == 0:
            cand = num // a_val
            if cand & 1:
                return (p_even, cand)
        return (p_even, None)

    pre_pairs = tuple(map(_preimages, up_seeds))
    even_pres = tuple(p[0] for p in pre_pairs)
    odd_pres = tuple(p[1] for p in pre_pairs if p[1] is not None)
    all_pres = even_pres + odd_pres
    inv_even_viols = sum(
        1 for idx, y_v in enumerate(up_seeds) if _next_step(even_pres[idx]) != y_v
    )
    inv_odd_viols = sum(
        1
        for idx, y_v in enumerate(up_seeds)
        if pre_pairs[idx][1] is not None and _next_step(int(pre_pairs[idx][1])) != y_v
    )
    entry_below_cnt = sum(1 for p_v in all_pres if p_v < lo_bound)
    internal_recirc_cnt = sum(1 for p_v in all_pres if lo_bound <= p_v < hi_bound)
    descent_above_cnt = sum(1 for p_v in all_pres if p_v >= hi_bound)
    odd_below_cnt = sum(1 for p_v in odd_pres if p_v < lo_bound)
    odd_internal_cnt = sum(1 for p_v in odd_pres if lo_bound <= p_v < hi_bound)
    odd_above_cnt = sum(1 for p_v in odd_pres if p_v >= hi_bound)

    # Compute exact first empty upward-exit horizon `L_up* <= 21*B` via active survivor reduction.
    max_h = 21 * shell_b
    init_active = tuple(
        (x0, _next_step(x0))
        for x0 in range(lo_bound + 1, hi_bound, 2)
        if _next_step(x0) >= hi_bound
    )

    def _step_active(
        acc: Tuple[Tuple[Tuple[int, int], ...], int, int],
        t_len: int,
    ) -> Tuple[Tuple[Tuple[int, int], ...], int, int]:
        active, l_star, cnt_1 = acc
        if not active:
            return (active, l_star, cnt_1)
        nxt = tuple(
            (pair[0], _next_step(pair[1]))
            for pair in active
            if _next_step(pair[1]) >= hi_bound
        )
        new_star = (t_len if (l_star < 0 and len(nxt) == 0) else l_star)
        return (nxt, new_star, cnt_1)

    _, l_up_star, _ = reduce(_step_active, range(2, max_h + 1), (init_active, 2 if len(init_active) == 0 else -1, len(init_active)))
    odd_cnt_total = max(1, pow_2b >> 1)

    return {
        "shell_b": shell_b,
        "l_steps": l_steps,
        "a_val": a_val,
        "c_val": c_val,
        "shell_mult": shell_mult,
        "up_cnt": up_cnt,
        "up_density": float(up_cnt) / float(odd_cnt_total),
        "top_sixth_viols": top_sixth_viols,
        "mod4_lock_viols": mod4_lock_viols,
        "inv_viols": inv_even_viols + inv_odd_viols,
        "odd_pre_cnt": len(odd_pres),
        "even_pre_cnt": len(even_pres),
        "total_pre_cnt": len(all_pres),
        "entry_below_cnt": entry_below_cnt,
        "internal_recirc_cnt": internal_recirc_cnt,
        "descent_above_cnt": descent_above_cnt,
        "odd_below_cnt": odd_below_cnt,
        "odd_internal_cnt": odd_internal_cnt,
        "odd_above_cnt": odd_above_cnt,
        "odd_preimage_frac": (float(len(odd_pres)) / float(up_cnt)) if up_cnt > 0 else 0.0,
        "entry_below_frac_of_odd": (float(odd_below_cnt) / float(len(odd_pres))) if odd_pres else 0.0,
        "internal_recirc_frac_of_odd": (float(odd_internal_cnt) / float(len(odd_pres))) if odd_pres else 0.0,
        "branching_mean": (float(len(all_pres)) / float(up_cnt)) if up_cnt > 0 else 0.0,
        "l_up_star": l_up_star,
        "l_up_star_over_b": (float(l_up_star) / float(shell_b)) if l_up_star > 0 else -1.0,
    }

def branching_percolation_and_resultant_profile(
    b_len: int,
    l_horizon: int,
    a_val: int = 3,
    c_val: int = 1,
    max_check_l: int = 6,
) -> Dict[str, object]:
    """Audit Everett-Terras shifts, #568 mirror-break decorrelation, percolation Fano, & 2-window resultants."""
    if b_len < 4 or l_horizon < (2 * b_len) or a_val < 3 or (a_val & 1) == 0 or c_val == 0 or (c_val & 1) == 0:
        raise ValueError(
            "branching_percolation_and_resultant_profile requires b_len>=4, l_horizon>=2*b_len, odd a>=3, nonzero odd c"
        )
    lo_b = 1 << b_len
    hi_b = 1 << (b_len + 1)
    two_b = 2 * b_len
    d_bins = max(1, b_len // 2)
    n_bins = 1 << d_bins
    bin_w = 1 << (b_len - d_bins)
    mask_d = n_bins - 1
    pow_2 = tuple(1 << t for t in range(l_horizon + 1))
    pow_a = tuple(a_val ** m for m in range(l_horizon + 1))

    def _trace_orbit(x_start: int, c_param: int) -> Tuple[int, int, int, int, int, int, int, int, int, int]:
        def _step(
            st: Tuple[int, int, int, bool, int, int, int, int, int, int, int],
            t_idx: int,
        ) -> Tuple[int, int, int, bool, int, int, int, int, int, int, int]:
            y_v, m_v, wc_v, alive, bal_d, yb, mb, wcb, y2b, m2b, wc2b = st
            is_odd = y_v & 1
            nxt_y = ((a_val * y_v + c_param) >> 1) if is_odd else (y_v >> 1)
            nxt_m = m_v + (1 if is_odd else 0)
            nxt_wc = (a_val * wc_v + pow_2[t_idx]) if is_odd else wc_v
            t1 = t_idx + 1
            still_ok = alive and (nxt_y > 0) and (pow_a[nxt_m] > pow_2[t1])
            nxt_d = t1 if still_ok else bal_d
            return (
                nxt_y,
                nxt_m,
                nxt_wc,
                still_ok,
                nxt_d,
                nxt_y if t1 == b_len else yb,
                nxt_m if t1 == b_len else mb,
                nxt_wc if t1 == b_len else wcb,
                nxt_y if t1 == two_b else y2b,
                nxt_m if t1 == two_b else m2b,
                nxt_wc if t1 == two_b else wc2b,
            )

        res = reduce(_step, range(l_horizon), (x_start, 0, 0, True, 0, 0, 0, 0, 0, 0, 0))
        return (x_start, res[4], res[5], res[6], res[7], res[8], res[9], res[10])

    # Trace `+c` on `[2^B, 2^{B+1})_odd`, `[0, 2^B)_odd` (for Everett shift), and `-c` on `[2^B, 2^{B+1})_odd`.
    pos_traces = tuple(map(lambda x: _trace_orbit(x, c_val), range(lo_b + 1, hi_b, 2)))
    low_b_vals = tuple(
        reduce(
            lambda st, t_i: (
                (((a_val * st[0] + c_val) >> 1) if (st[0] & 1) else (st[0] >> 1)),
                st[1] + (st[0] & 1),
            ),
            range(b_len),
            (x, 0),
        )[0]
        for x in range(1, lo_b, 2)
    )
    neg_by_x = {item[0]: item for item in map(lambda x: _trace_orbit(x, -c_val), range(lo_b + 1, hi_b, 2))}

    everett_shift_viols = sum(
        1
        for idx, item in enumerate(pos_traces)
        if (item[2] - low_b_vals[idx]) != pow_a[item[3]]
    )
    mirror_sum_viols = sum(
        1
        for item in pos_traces
        if (item[2] + neg_by_x[(3 * lo_b) - item[0]][2]) != (3 * pow_a[item[3]])
    )

    surv_b = tuple(item for item in pos_traces if item[1] >= b_len)
    surv_2b = tuple(item for item in pos_traces if item[1] >= two_b)
    neg_b_cnt = sum(1 for item in pos_traces if neg_by_x[item[0]][1] >= b_len)
    # `#568` mirror-break: pair `(x_0, +c)` against `(3 * 2^B - x_0, -c)`.
    n_odd_shell = len(pos_traces)
    p_pos_2b_given_b = (float(len(surv_2b)) / float(len(surv_b))) if surv_b else 0.0
    neg_of_surv_b = tuple(neg_by_x[(3 * lo_b) - item[0]] for item in surv_b)
    neg_surv_2b_cnt = sum(1 for n_it in neg_of_surv_b if n_it[1] >= two_b)
    joint_2b_cnt = sum(
        1
        for item in surv_b
        if item[1] >= two_b and neg_by_x[(3 * lo_b) - item[0]][1] >= two_b
    )
    p_neg_2b_given_b = (float(neg_surv_2b_cnt) / float(len(surv_b))) if surv_b else 0.0
    p_joint_2b_given_b = (float(joint_2b_cnt) / float(len(surv_b))) if surv_b else 0.0
    indep_prod = p_pos_2b_given_b * p_neg_2b_given_b
    joint_over_indep = (p_joint_2b_given_b / indep_prod) if indep_prod > 0.0 else 0.0

    # Exact Cramér-ballot expectation vs empirical percolation checkpoints.
    ballot_counts = strict_ballot_word_counts(l_horizon, a_val)
    max_k_chk = min(max_check_l, l_horizon // b_len)
    chk_ts = tuple(j * b_len for j in range(1, max_k_chk + 1))

    def _chk_row(t_chk: int) -> Dict[str, object]:
        emp_cnt = sum(1 for item in pos_traces if item[1] >= t_chk)
        exp_cnt = float(lo_b) * float(ballot_counts[t_chk]) / float(pow_2[t_chk])
        return {
            "t": t_chk,
            "emp_cnt": emp_cnt,
            "cramer_exp": exp_cnt,
            "emp_over_cramer": (float(emp_cnt) / exp_cnt) if exp_cnt > 0.0 else 0.0,
        }

    percolation_rows = tuple(map(_chk_row, chk_ts))

    def _fano(items: Tuple[Tuple[int, ...], ...], mode: str) -> float:
        counts = [0] * n_bins

        def _add_bin(buf: list, it: Tuple[int, ...]) -> list:
            x_v = it[0]
            b_idx = ((x_v - lo_b) // bin_w) if mode == "msb" else ((x_v >> 1) & mask_d)
            buf[b_idx] += 1
            return buf

        filled = reduce(_add_bin, items, counts)
        mean_c = float(len(items)) / float(n_bins)
        if mean_c <= 0.0:
            return 0.0
        var_c = sum((float(c_i) - mean_c) ** 2 for c_i in filled) / float(n_bins)
        return var_c / mean_c

    fano_msb_b = _fano(surv_b, "msb")
    fano_lsb_b = _fano(surv_b, "lsb")
    fano_msb_2b = _fano(surv_2b, "msb")
    fano_lsb_2b = _fano(surv_2b, "lsb")

    # Exact two-window `c`-eliminated resultant & strict-ballot defect cap on `surv_2b`.
    def _res_check(item: Tuple[int, int, int, int, int, int, int, int]) -> Tuple[int, int, float, int]:
        x0, _d, y_b, m_b, wc_b, y_2b, m_2b, wc_2b = item
        m_2 = m_2b - m_b
        wc_2_rem = wc_2b - pow_a[m_2] * wc_b
        if wc_2_rem < 0 or (wc_2_rem % pow_2[b_len]) != 0:
            return (1, 1, 0.0, 1)
        wc_2 = wc_2_rem >> b_len
        lhs = wc_2b * y_b
        rhs = (pow_a[m_b] * wc_2 * x0) + (pow_2[b_len] * wc_b * y_2b)
        res_v = 0 if lhs == rhs else 1
        cap_2b = (m_2b * pow_a[m_2b - 1]) if m_2b > 0 else 0
        cap_b = (m_b * pow_a[m_b - 1]) if m_b > 0 else 0
        cap_v = 0 if (wc_2b <= cap_2b and wc_b <= cap_b) else 1
        sim_def_2b = float(abs(c_val) * wc_2b) / float(pow_2[two_b])
        g_12 = math.gcd(wc_b, wc_2)
        return (res_v, cap_v, sim_def_2b, g_12)

    res_rows = tuple(map(_res_check, surv_2b))
    resultant_id_viols = sum(r[0] for r in res_rows)
    defect_cap_viols = sum(r[1] for r in res_rows)
    min_sim_def_2b = min((r[2] for r in res_rows), default=0.0)
    max_sim_def_2b = max((r[2] for r in res_rows), default=0.0)
    frac_sim_def_gt1 = (
        float(sum(1 for r in res_rows if r[2] > 1.0)) / float(len(res_rows))
        if res_rows
        else 0.0
    )
    max_gcd_c1_c2 = max((r[3] for r in res_rows), default=0)
    frac_gcd_gt1 = (
        float(sum(1 for r in res_rows if r[3] > 1)) / float(len(res_rows))
        if res_rows
        else 0.0
    )

    return {
        "b_len": b_len,
        "l_horizon": l_horizon,
        "a_val": a_val,
        "c_val": c_val,
        "n_odd_shell": n_odd_shell,
        "neg_b_cnt": neg_b_cnt,
        "surv_b_cnt": len(surv_b),
        "surv_2b_cnt": len(surv_2b),
        "everett_shift_viols": everett_shift_viols,
        "mirror_sum_viols": mirror_sum_viols,
        "resultant_id_viols": resultant_id_viols,
        "defect_cap_viols": defect_cap_viols,
        "p_pos_2b_given_b": p_pos_2b_given_b,
        "p_neg_2b_given_b": p_neg_2b_given_b,
        "p_joint_2b_given_b": p_joint_2b_given_b,
        "joint_over_indep": joint_over_indep,
        "percolation_rows": percolation_rows,
        "fano_msb_b": fano_msb_b,
        "fano_lsb_b": fano_lsb_b,
        "fano_msb_2b": fano_msb_2b,
        "fano_lsb_2b": fano_lsb_2b,
        "min_sim_def_2b": min_sim_def_2b,
        "max_sim_def_2b": max_sim_def_2b,
        "frac_sim_def_gt1": frac_sim_def_gt1,
        "max_gcd_c1_c2": max_gcd_c1_c2,
        "frac_gcd_gt1": frac_gcd_gt1,
    }

@dataclass(frozen=True)
class OrbitCensusAnalyzer(BaseDomainAnalyzer):
    """Immutable OOP facade over orbit censuses, convergent chords, Bernstein, & percolation profiles."""

    @property
    def domain_name(self) -> str:
        return "orbit_census"

    orbit_cycle_period_and_carry = staticmethod(orbit_cycle_period_and_carry)
    horizon_b_state_pair = staticmethod(horizon_b_state_pair)
    shell_ballot_and_upward_exit_census = staticmethod(shell_ballot_and_upward_exit_census)
    best_2_3_convergent_chords = staticmethod(best_2_3_convergent_chords)
    monotone_lyapunov_prefix_table = staticmethod(monotone_lyapunov_prefix_table)
    two_checkpoint_chord_metrics = staticmethod(two_checkpoint_chord_metrics)
    bernstein_two_adic_conjugacy_orbit = staticmethod(bernstein_two_adic_conjugacy_orbit)
    safe_radical_and_cofactor = staticmethod(safe_radical_and_cofactor)
    dual_quotient_abc_champion_profile = staticmethod(dual_quotient_abc_champion_profile)
    dual_compression_and_v3_shift_profile = staticmethod(dual_compression_and_v3_shift_profile)
    upward_exit_backward_preimage_profile = staticmethod(upward_exit_backward_preimage_profile)
    branching_percolation_and_resultant_profile = staticmethod(branching_percolation_and_resultant_profile)

__all__ = [
    "OrbitCensusAnalyzer",
    "bernstein_two_adic_conjugacy_orbit",
    "best_2_3_convergent_chords",
    "branching_percolation_and_resultant_profile",
    "dual_compression_and_v3_shift_profile",
    "dual_quotient_abc_champion_profile",
    "horizon_b_state_pair",
    "monotone_lyapunov_prefix_table",
    "orbit_cycle_period_and_carry",
    "safe_radical_and_cofactor",
    "shell_ballot_and_upward_exit_census",
    "two_checkpoint_chord_metrics",
    "upward_exit_backward_preimage_profile",
]

# APAF Bioinformatics | orbit_census.py | Approved | 2026-12-19
