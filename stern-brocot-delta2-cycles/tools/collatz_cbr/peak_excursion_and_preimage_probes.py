"""Functional (loop-free) probes for glide peak excursions (#575) and backward preimage rigidity (#576)."""

from __future__ import annotations

import math
from functools import reduce
from typing import Dict, FrozenSet, List, Sequence, Tuple

from .core import foil_shortcut_step, shortcut_step

EVEN_MOD9_WEIGHTS: Tuple[int, ...] = (1, 5, 7, 1, 5, 4, 1, 3, 7)
ODD_MOD9_WEIGHTS: Tuple[int, ...] = (1, 7, 10, 1, 7, 6, 1, 4, 10)
ALPHA_EXPONENT: float = 2.0 - math.log(2.0) / math.log(3.0)


def _step_fn(map_name: str):
    return shortcut_step if map_name == "3x+1" else (lambda v: foil_shortcut_step(v, map_name))


def _orbit_values_and_bits(x0: int, L: int, map_name: str = "3x+1") -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    """Return ((T^0(x0), ..., T^L(x0)), parity_bits[0..L)) recursively."""
    step = _step_fn(map_name)

    def rec(rem: int, cur: int, vals: Tuple[int, ...], bits: Tuple[int, ...]) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
        if rem == 0:
            return vals + (cur,), bits
        return rec(rem - 1, step(cur), vals + (cur,), bits + (cur & 1,))

    return rec(L, x0, (), ())


def _word_stats(L: int, bits: Tuple[int, ...]) -> Tuple[int, int, int]:
    """Return (onesTotal, wordC, zeroWordC) for parity word bits[0..L)."""

    def step(acc: Tuple[int, int, int, int], item: Tuple[int, int]) -> Tuple[int, int, int, int]:
        k, b = item
        ones, wc, zc, rem = acc
        if b:
            return (ones + 1, wc + (1 << k) * (3 ** (rem - 1)), zc, rem - 1)
        return (ones, wc, zc + (1 << k) * (3 ** rem), rem)

    total_ones = sum(bits[:L])
    ones, wc, zc, _ = reduce(step, enumerate(bits[:L]), (0, 0, 0, total_ones))
    return ones, wc, zc


def _coeff_stopping_time(x0: int, max_L: int = 300, map_name: str = "3x+1") -> int | None:
    step = _step_fn(map_name)

    def rec(t: int, cur: int, p2: int, p3: int) -> int | None:
        if t > max_L:
            return None
        np2 = p2 * 2
        np3 = p3 * 3 if (cur & 1) else p3
        if np3 < np2:
            return t
        return rec(t + 1, step(cur), np2, np3)

    return rec(1, x0, 1, 1)


def _check_all_time_glide_seed(x0: int) -> Tuple[int, int, int]:
    """Return (plus_envelope_viol, minus_envelope_viol, peak_poly_viol) for seed x0 >= 2."""
    chi_p = _coeff_stopping_time(x0, max_L=300, map_name="3x+1")
    plus_viol = 0
    poly_viol = 0
    if chi_p is not None:
        vals_p, bits_p = _orbit_values_and_bits(x0, chi_p, "3x+1")
        mp = sum(bits_p)
        p2m = 1 << mp
        p3m = 3 ** mp
        rhs = p3m * (3 * x0 + mp)
        if any(map(lambda y: 3 * p2m * y > rhs, vals_p)):
            plus_viol = 1
        if x0 >= 32 and max(vals_p) >= 2 * (x0 ** 9):
            poly_viol = 1
    chi_m = _coeff_stopping_time(x0, max_L=300, map_name="3x-1")
    minus_viol = 0
    if chi_m is not None:
        vals_m, bits_m = _orbit_values_and_bits(x0, chi_m, "3x-1")
        mm = sum(bits_m)
        p2m_m = 1 << mm
        p3m_m = 3 ** mm
        rhs_m = p3m_m * x0
        if any(map(lambda y: p2m_m * y > rhs_m, vals_m)):
            minus_viol = 1
    return plus_viol, minus_viol, poly_viol


def _superlinear_peak_witness(u: int) -> Dict[str, object]:
    """Verify constructive single-glide peak > (1/4) * x0^(2 - log 2 / log 3) for u >= 2."""
    r = (3 ** u).bit_length() - u
    t0 = u + r
    bits = tuple(map(lambda k: int(k < u), range(t0)))
    ones, wc, _zc = _word_stats(t0, bits)
    z0 = ((-wc) * pow(3, -ones, 1 << t0)) % (1 << t0)
    x0 = z0 + (1 << t0)
    vals, actual_bits = _orbit_values_and_bits(x0, t0, "3x+1")
    chi = _coeff_stopping_time(x0, max_L=t0 + 5, map_name="3x+1")
    true_stop_ok = all(map(lambda k: vals[k] > x0, range(1, t0))) and (vals[t0] < x0)
    peak_val = vals[u]
    lower_bound = 0.25 * (x0 ** ALPHA_EXPONENT)
    return {
        "u": u,
        "r": r,
        "t0": t0,
        "x0_in_3u_band": (3 ** u) < x0 < 4 * (3 ** u),
        "simultaneous_stop_ok": (actual_bits == bits) and (chi == t0) and true_stop_ok,
        "peak_exceeds_quarter_alpha": peak_val > lower_bound,
        "peak_over_x0_alpha": round(peak_val / (x0 ** ALPHA_EXPONENT), 8),
    }


def _first_one_idx(L: int, bits: Tuple[int, ...]) -> int:
    def rec(i: int) -> int:
        if i >= L or bits[i] == 1:
            return i
        return rec(i + 1)

    return rec(0)


def _trailing_ones(L: int, bits: Tuple[int, ...]) -> int:
    def rec(rem: int) -> int:
        if rem == 0 or bits[rem - 1] == 0:
            return 0
        return 1 + rec(rem - 1)

    return rec(L)


def _trailing_zeros(L: int, bits: Tuple[int, ...]) -> int:
    def rec(rem: int) -> int:
        if rem == 0 or bits[rem - 1] == 1:
            return 0
        return 1 + rec(rem - 1)

    return rec(L)


def _val2(n: int) -> int:
    return (n & -n).bit_length() - 1


def _check_phase_lock_for_L(L: int) -> Tuple[int, int, int, int]:
    """Check wordC valuation lock, mod-3 non-vanishing, opposite-sign phase lock, and 3^trailingOnes lock."""

    def check_seed(x0: int) -> Tuple[int, int, int, int]:
        vals_p, bits_p = _orbit_values_and_bits(x0, L, "3x+1")
        yp = vals_p[-1]
        mp, wcp, zcp = _word_stats(L, bits_p)
        foi = _first_one_idx(L, bits_p)
        v2_bad = int((foi == L and wcp != 0) or (foi < L and (wcp == 0 or _val2(wcp) != foi)))
        tzp = _trailing_zeros(L, bits_p)
        top = _trailing_ones(L, bits_p)
        phase_p_bad = 0
        if mp >= 1:
            if (pow(2, tzp + 1) * wcp) % 3 != pow(2, L, 3) or wcp % 3 == 0:
                phase_p_bad = 1
            if yp % 3 != (2 - (tzp % 2)):
                phase_p_bad = 1
        div3_bad = int(((yp + 1) % (3 ** top) != 0) or (zcp % (3 ** top) != 0))
        phase_m_bad = 0
        if x0 >= 1:
            vals_m, bits_m = _orbit_values_and_bits(x0, L, "3x-1")
            ym = vals_m[-1]
            mm, _wcm, _zcm = _word_stats(L, bits_m)
            tzm = _trailing_zeros(L, bits_m)
            tom = _trailing_ones(L, bits_m)
            if mm >= 1 and ym % 3 != (1 + (tzm % 2)):
                phase_m_bad = 1
            if (ym - 1) % (3 ** tom) != 0:
                phase_m_bad = 1
        return v2_bad, phase_p_bad, phase_m_bad, div3_bad

    rows = tuple(map(check_seed, range(1 << L)))
    return (
        sum(map(lambda r: r[0], rows)),
        sum(map(lambda r: r[1], rows)),
        sum(map(lambda r: r[2], rows)),
        sum(map(lambda r: r[3], rows)),
    )


def _backward_preimages(L: int, y: int) -> FrozenSet[int]:
    """Exact backward L-step shortcut preimage set of y without imperative loops."""

    def step_set(cur: FrozenSet[int]) -> FrozenSet[int]:
        def expand(z: int) -> FrozenSet[int]:
            if z >= 2 and z % 3 == 2:
                return frozenset((2 * z, (2 * z - 1) // 3))
            return frozenset((2 * z,))

        return reduce(lambda a, b: a | b, map(expand, cur), frozenset())

    return reduce(lambda cur, _i: step_set(cur), range(L), frozenset((y,)))


def _fib(n: int) -> int:
    def rec(rem: int, a: int, b: int) -> int:
        return a if rem == 0 else rec(rem - 1, b, a + b)

    return rec(n, 0, 1)


def _check_preimage_level(L: int, max_y: int) -> Dict[str, object]:
    """Verify preimage exactness, mod-3 desert, Fibonacci bounds, and half-bit mod-9 invariants."""

    def check_y(y: int) -> Tuple[int, int, int, int, int]:
        pset = _backward_preimages(L, y)
        card = len(pset)
        mod3_bad = int(y % 3 == 0 and pset != frozenset(((1 << L) * y,)))
        fib_bad = int(card > _fib(L + 2) or (L >= 4 and card >= _fib(L + 2)))
        halfbit_bad = int(card * card >= (1 << (L + 2)))
        mod9_bad = 0
        if L >= 4:
            if L % 2 == 0:
                k = L // 2
                if 4 * card > EVEN_MOD9_WEIGHTS[y % 9] * (1 << k):
                    mod9_bad = 1
            else:
                k = L // 2
                if 4 * card > ODD_MOD9_WEIGHTS[y % 9] * (1 << k):
                    mod9_bad = 1
        return card, mod3_bad, fib_bad, halfbit_bad, mod9_bad

    rows = tuple(map(check_y, range(max_y + 1)))
    return {
        "L": L,
        "max_y_checked": max_y,
        "max_preimage_card": max(map(lambda r: r[0], rows)),
        "fib_L_plus_2": _fib(L + 2),
        "mod3_desert_violations": sum(map(lambda r: r[1], rows)),
        "sub_fib_violations": sum(map(lambda r: r[2], rows)),
        "half_bit_violations": sum(map(lambda r: r[3], rows)),
        "mod9_weight_violations": sum(map(lambda r: r[4], rows)),
    }


def probe_glide_peak_excursion_and_backward_preimages(
    max_seed_envelope: int = 4096,
    max_L_phase: int = 9,
    max_L_preimage: int = 8,
    max_y_preimage: int = 300,
) -> Dict[str, object]:
    """Run Round 7 numerical verification probes for #575 and #576 without imperative loops."""
    env_rows = tuple(map(_check_all_time_glide_seed, range(2, max_seed_envelope + 1)))
    plus_env_viol = sum(map(lambda r: r[0], env_rows))
    minus_env_viol = sum(map(lambda r: r[1], env_rows))
    poly_cap_viol = sum(map(lambda r: r[2], env_rows))

    lower_pinch_rows = list(map(_superlinear_peak_witness, range(2, 13)))
    lower_pinch_viol = sum(
        map(
            lambda r: int(not (r["x0_in_3u_band"] and r["simultaneous_stop_ok"] and r["peak_exceeds_quarter_alpha"])),
            lower_pinch_rows,
        )
    )

    phase_rows = tuple(map(_check_phase_lock_for_L, range(1, max_L_phase + 1)))
    v2_wc_viol = sum(map(lambda r: r[0], phase_rows))
    phase_plus_viol = sum(map(lambda r: r[1], phase_rows))
    phase_minus_viol = sum(map(lambda r: r[2], phase_rows))
    div3_shifted_viol = sum(map(lambda r: r[3], phase_rows))

    preimage_rows = list(map(lambda L: _check_preimage_level(L, max_y_preimage), range(0, max_L_preimage + 1)))
    mod3_desert_viol = sum(map(lambda r: r["mod3_desert_violations"], preimage_rows))
    sub_fib_viol = sum(map(lambda r: r["sub_fib_violations"], preimage_rows))
    half_bit_viol = sum(map(lambda r: r["half_bit_violations"], preimage_rows))
    mod9_weight_viol = sum(map(lambda r: r["mod9_weight_violations"], preimage_rows))

    sat_cards = tuple(map(lambda L: len(_backward_preimages(L, 26)), range(4)))
    sat_26_ok = sat_cards == (1, 2, 3, 5)
    card_4_80 = len(_backward_preimages(4, 80))

    return {
        "alpha_exponent": round(ALPHA_EXPONENT, 8),
        "envelope_seeds_checked": max_seed_envelope - 1,
        "plus_all_time_envelope_violations": plus_env_viol,
        "minus_all_time_envelope_violations": minus_env_viol,
        "single_glide_poly_cap_violations": poly_cap_viol,
        "superlinear_pinch_rows": lower_pinch_rows,
        "superlinear_pinch_violations": lower_pinch_viol,
        "max_L_phase_checked": max_L_phase,
        "wordc_v2_lock_violations": v2_wc_viol,
        "mod3_phase_plus_violations": phase_plus_viol,
        "mod3_phase_minus_violations": phase_minus_viol,
        "three_pow_trailing_ones_violations": div3_shifted_viol,
        "preimage_level_rows": preimage_rows,
        "y26_saturation_cards_0_to_3": list(sat_cards),
        "y26_saturation_ok": sat_26_ok,
        "card_L4_y80": card_4_80,
        "mod3_desert_violations": mod3_desert_viol,
        "sub_fib_violations": sub_fib_viol,
        "half_bit_violations": half_bit_viol,
        "mod9_weight_violations": mod9_weight_viol,
    }
