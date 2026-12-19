"""Merged loop-free OOP legacy probes for ballot-exit, fiber collapse, peaks, & upward exits (#573-#579)."""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache, reduce
from itertools import accumulate, islice, takewhile
import math
from typing import Dict, FrozenSet, Tuple

from .core import (
    CarryRippleMap,
    coeff_stopping_time,
    fibonacci,
    foil_shortcut_step,
    is_strict_ballot,
    orbit_prefix,
    shortcut_step,
    step_fn,
    trace_ballot_orbit,
    val2,
    word_stats,
    word_trailing_ones,
    word_trailing_zeros,
)

COLLISION_X1: int = 7546248626171
COLLISION_X2: int = 7546248626175
COLLISION_L: int = 43
COLLISION_M: int = 28
COLLISION_Y: int = 19626209408962

EVEN_MOD9_WEIGHTS: Tuple[int, ...] = (1, 5, 7, 1, 5, 4, 1, 3, 7)
ODD_MOD9_WEIGHTS: Tuple[int, ...] = (1, 7, 10, 1, 7, 6, 1, 4, 10)
ALPHA_EXPONENT: float = 2.0 - math.log(2.0) / math.log(3.0)


def _first_zero_idx(length: int, bits: Tuple[int, ...]) -> int:
    return sum(map(lambda _: 1, takewhile(lambda b: b != 0, bits[:length])))


def _first_one_idx(length: int, bits: Tuple[int, ...]) -> int:
    return sum(map(lambda _: 1, takewhile(lambda b: b != 1, bits[:length])))


def _orbit_values_and_bits(x0: int, length: int, map_name: str = "3x+1") -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    step = step_fn(map_name)
    vals = tuple(accumulate(range(length), lambda cur, _: step(cur), initial=x0))
    bits = tuple(map(lambda v: v & 1, vals[:-1]))
    return vals, bits


def _iterate_trajectory(x0: int, steps: int, map_name: str = "3x+1") -> Tuple[int, ...]:
    step = step_fn(map_name)
    return tuple(accumulate(range(steps), lambda cur, _: step(cur), initial=x0))


def _strict_ballot_words_dp(length: int) -> Tuple[Tuple[int, int], ...]:
    def _expand_step(cur: Tuple[Tuple[int, int], ...], t_idx: int) -> Tuple[Tuple[int, int], ...]:
        two_t1 = 1 << (t_idx + 1)
        pow2_t = 1 << t_idx

        def _step_item(item: Tuple[int, int]) -> Tuple[Tuple[int, int], ...]:
            m_val, c_val = item
            out0 = ((m_val, c_val),) if two_t1 < (3 ** m_val) else ()
            out1 = ((m_val + 1, 3 * c_val + pow2_t),) if two_t1 < (3 ** (m_val + 1)) else ()
            return out0 + out1

        return reduce(lambda a, b: a + b, map(_step_item, cur), ())

    return reduce(_expand_step, range(length), ((0, 0),))


def _backward_set_plus(length: int, y_val: int, min_two: bool = False) -> FrozenSet[int]:
    def _step(state: FrozenSet[int]) -> FrozenSet[int]:
        def _expand(z_val: int) -> FrozenSet[int]:
            if (not min_two or z_val >= 2) and z_val % 3 == 2:
                return frozenset((2 * z_val, (2 * z_val - 1) // 3))
            return frozenset((2 * z_val,))

        return reduce(lambda a, b: a | b, map(_expand, state), frozenset())

    return reduce(lambda cur, _: _step(cur), range(length), frozenset((y_val,)))


def _backward_set_minus(length: int, y_val: int) -> FrozenSet[int]:
    def _step(state: FrozenSet[int]) -> FrozenSet[int]:
        def _expand(z_val: int) -> FrozenSet[int]:
            if z_val % 3 == 1 and (2 * z_val + 1) // 3 >= 1:
                return frozenset((2 * z_val, (2 * z_val + 1) // 3))
            return frozenset((2 * z_val,))

        return reduce(lambda a, b: a | b, map(_expand, state), frozenset())

    return reduce(lambda cur, _: _step(cur), range(length), frozenset((y_val,)))


@lru_cache(None)
def _card_plus(length: int, y_val: int) -> int:
    if length == 0 or y_val % 3 == 0:
        return 1
    return _card_plus(length - 1, 2 * y_val) + (_card_plus(length - 1, (2 * y_val - 1) // 3) if y_val % 3 == 2 else 0)


def _step_lo_mod27_zero(vec: Tuple[int, ...]) -> Tuple[int, ...]:
    def _entry(r_val: int) -> int:
        if r_val % 3 == 0:
            return 0
        if r_val % 3 == 1:
            return vec[(2 * r_val) % 27]
        b_val = (2 * r_val - 1) // 3
        return vec[(2 * r_val) % 27] + min(map(lambda k: vec[(b_val + 9 * k) % 27], (0, 1, 2)))

    return tuple(map(_entry, range(27)))


def _is_upward_exit(b_len: int, length: int, x0: int, map_name: str = "3x+1") -> bool:
    cap = 1 << (b_len + 1)
    if x0 >= cap or (map_name != "3x+1" and x0 < 1):
        return False
    step = step_fn(map_name)
    stream = islice(accumulate(range(length), lambda cur, _: step(cur), initial=x0), 1, None)
    return all(map(lambda val: val >= cap, stream))


def _upward_exit_tuple(b_len: int, length: int, map_name: str = "3x+1") -> Tuple[int, ...]:
    start = 0 if map_name == "3x+1" else 1
    return tuple(filter(lambda x: _is_upward_exit(b_len, length, x, map_name), range(start, 1 << (b_len + 1))))


def _anti_constant_drop_witness(u_val: int, r_minus_1: int) -> Dict[str, object]:
    r_val = r_minus_1 + 1
    t0 = u_val + r_val
    bits = tuple(map(lambda k: 1 if k < u_val else 0, range(t0)))
    ones, wc, zc = word_stats(t0, bits)
    assert ones == u_val
    z0 = ((-wc) * pow(3, -u_val, 1 << t0)) % (1 << t0)
    x0 = (1 << t0) + z0
    end_val, actual_bits = orbit_prefix(x0, t0, "3x+1")
    chi = coeff_stopping_time(x0, max_L=t0 + 5, map_name="3x+1")
    return {
        "u": u_val,
        "r": r_val,
        "t0": t0,
        "x0_bit_length": x0.bit_length(),
        "chi": chi,
        "strict_ballot_prefix_ok": actual_bits == bits and chi == t0,
        "dropped_below_x0": end_val < x0,
        "exit_ratio": round(end_val / x0, 8),
        "three_u_over_two_t0": round((3 ** u_val) / (1 << t0), 8),
        "zc_eq": zc == (1 << t0) - (1 << u_val),
    }


def _check_exit_sandwich_seed(x0: int) -> Tuple[int, int]:
    chi_p = coeff_stopping_time(x0, max_L=300, map_name="3x+1")
    viol_p = 0
    if chi_p is not None:
        yp, bitsp = orbit_prefix(x0, chi_p, "3x+1")
        mp = sum(bitsp)
        if 3 * (1 << chi_p) * yp > 3 * (3 ** mp) * x0 + mp * (3 ** mp):
            viol_p = 1
    chi_m = coeff_stopping_time(x0, max_L=300, map_name="3x-1")
    viol_m = 0
    if chi_m is not None:
        ym, bitsm = orbit_prefix(x0, chi_m, "3x-1")
        mm = sum(bitsm)
        if (1 << chi_m) * ym > (3 ** mm) * x0:
            viol_m = 1
    return viol_p, viol_m


def _check_shifted_identity_for_l(length: int) -> Tuple[int, int, int]:
    def _check_seed(x0: int) -> Tuple[int, int, int]:
        yp, bp = orbit_prefix(x0, length, "3x+1")
        mp, _wcp, zcp = word_stats(length, bp)
        plus_bad = int((1 << length) * (yp + 1) != (3 ** mp) * (x0 + 1) + zcp)
        minus_bad = 0
        if x0 >= 1:
            ym, bm = orbit_prefix(x0, length, "3x-1")
            mm, _wcm, zcm = word_stats(length, bm)
            minus_bad = int((1 << length) * (ym - 1) + zcm != (3 ** mm) * (x0 - 1))
        fzi = _first_zero_idx(length, bp)
        val_bad = int((fzi == length and zcp != 0) or (fzi < length and val2(zcp) != fzi))
        return plus_bad, minus_bad, val_bad

    checked = tuple(map(_check_seed, range(1 << length)))
    return (
        sum(map(lambda c: c[0], checked)),
        sum(map(lambda c: c[1], checked)),
        sum(map(lambda c: c[2], checked)),
    )


def _check_strict_ballot_shifted_bounds_l(length: int) -> Tuple[int, int, int]:
    def _check_seed(x0: int) -> Tuple[int, int, int]:
        yp, bits = orbit_prefix(x0, length, "3x+1")
        if not is_strict_ballot(bits):
            return 0, 0, 0
        m_val, _wc, zc = word_stats(length, bits)
        p3 = 3 ** m_val
        upper_bad = int(zc + m_val * p3 > length * p3 or 3 * zc >= m_val * p3)
        ratio_bad = int(not (0 < yp / p3 - x0 / (1 << length) <= length / (3 * (1 << length))))
        return 1, upper_bad, ratio_bad

    hits = tuple(map(_check_seed, range(1 << length)))
    return (
        sum(map(lambda h: h[0], hits)),
        sum(map(lambda h: h[1], hits)),
        sum(map(lambda h: h[2], hits)),
    )


def _check_high_u_evac_and_mersenne(b_len: int) -> Dict[str, int]:
    length = 21 * b_len
    x_mersenne = (1 << (b_len + 1)) - 1
    ym, _bm = orbit_prefix(x_mersenne, b_len + 1, "3x+1")
    mersenne_ok = int(ym + 1 == 3 ** (b_len + 1))
    test_u = b_len + 2
    bits = tuple(map(lambda k: 1 if (k < test_u or (k >= test_u + 3 and k % 3 == 0)) else 0, range(length)))
    m_val, wc, zc = word_stats(length, bits)
    z_val = ((-wc) * pow(3, -m_val, 1 << length)) % (1 << length)
    high_u_evac_ok = int(
        z_val >= (1 << (b_len + 1)) and _first_zero_idx(length, bits) >= b_len + 2 and val2(zc) == _first_zero_idx(length, bits)
    )
    fzi_vals = tuple(
        map(lambda x0: _first_zero_idx(length, orbit_prefix(x0, length, "3x+1")[1]), range(1 << b_len, 1 << (b_len + 1)))
    )
    max_fzi = max(fzi_vals)
    mersenne_hits = sum(map(lambda v: int(v == b_len + 1), fzi_vals))
    return {
        "B": b_len,
        "mersenne_exact_ok": mersenne_ok,
        "high_u_evac_ok": high_u_evac_ok,
        "max_shell_first_zero_idx": max_fzi,
        "mersenne_unique_in_shell": int(max_fzi == b_len + 1 and mersenne_hits == 1),
    }


@dataclass(frozen=True)
class BallotShellLegacySuite:
    """Immutable OOP suite unifying legacy ballot-exit, fiber-collapse, peak, & upward-exit probes."""

    def run_ballot_exit_and_even_defect(self, max_L_shifted: int = 10) -> Dict[str, object]:
        anti_drop_rows = list(
            map(lambda pair: _anti_constant_drop_witness(pair[0], pair[1]), ((5, 2), (8, 4), (12, 7), (17, 9), (29, 16)))
        )
        anti_drop_violations = sum(
            map(
                lambda r: int(not (r["strict_ballot_prefix_ok"] and r["dropped_below_x0"] and r["zc_eq"])),
                anti_drop_rows,
            )
        )
        seed_checks = tuple(map(_check_exit_sandwich_seed, range(2, 4096)))
        shifted_rows = tuple(map(_check_shifted_identity_for_l, range(1, max_L_shifted + 1)))
        ballot_rows = tuple(map(_check_strict_ballot_shifted_bounds_l, (8, 10, 12)))
        mersenne_rows = list(map(_check_high_u_evac_and_mersenne, (2, 3, 4)))
        mersenne_violations = sum(
            map(
                lambda r: int(not (r["mersenne_exact_ok"] and r["high_u_evac_ok"] and r["mersenne_unique_in_shell"])),
                mersenne_rows,
            )
        )
        return {
            "anti_constant_drop_rows": anti_drop_rows,
            "anti_constant_drop_violations": anti_drop_violations,
            "max_anti_drop_exit_ratio": max(map(lambda r: r["exit_ratio"], anti_drop_rows)),
            "exit_sandwich_seeds_checked": 4094,
            "plus_sandwich_violations": sum(map(lambda c: c[0], seed_checks)),
            "minus_drop_violations": sum(map(lambda c: c[1], seed_checks)),
            "max_L_shifted_checked": max_L_shifted,
            "shifted_plus_violations": sum(map(lambda r: r[0], shifted_rows)),
            "shifted_minus_violations": sum(map(lambda r: r[1], shifted_rows)),
            "valuation_lock_violations": sum(map(lambda r: r[2], shifted_rows)),
            "strict_ballot_even_bound_violations": sum(map(lambda r: r[1], ballot_rows)),
            "trajectory_ratio_violations": sum(map(lambda r: r[2], ballot_rows)),
            "mersenne_and_high_u_rows": mersenne_rows,
            "mersenne_and_high_u_violations": mersenne_violations,
        }

    def run_fiber_collapse_and_half_fib(
        self,
        max_L_inj: int = 14,
        max_L_fib: int = 10,
        max_y_fib: int = 150,
    ) -> Dict[str, object]:
        def _check_mod4_l(length: int) -> Tuple[int, int]:
            def _check_seed(x0: int) -> Tuple[int, int]:
                _, _, _, _, ok_p = trace_ballot_orbit(x0, length, "3x+1")
                p_bad = int(ok_p and (x0 % 4 != 3))
                m_bad = 0
                if x0 >= 1:
                    _, _, _, _, ok_m = trace_ballot_orbit(x0, length, "3x-1")
                    m_bad = int(ok_m and (x0 % 4 != 1))
                return p_bad, m_bad

            rows = tuple(map(_check_seed, range(min(1 << length, 256))))
            return sum(map(lambda r: r[0], rows)), sum(map(lambda r: r[1], rows))

        mod4_rows = tuple(map(_check_mod4_l, range(2, 9)))

        def _coll_at_l(length: int) -> int:
            pairs = _strict_ballot_words_dp(length)
            keys = frozenset(map(lambda item: (item[0], item[1] % (3 ** item[0])), pairs))
            return len(pairs) - len(keys)

        inj_coll = sum(map(_coll_at_l, range(1, max_L_inj + 1)))

        y1, m1, c1, w1, ok1 = trace_ballot_orbit(COLLISION_X1, COLLISION_L, "3x+1")
        y2, m2, c2, w2, ok2 = trace_ballot_orbit(COLLISION_X2, COLLISION_L, "3x+1")
        collision_ok = (
            (1 << 42) <= COLLISION_X1 < COLLISION_X2 < (1 << 43)
            and COLLISION_X2 - COLLISION_X1 == 4
            and ok1
            and ok2
            and m1 == COLLISION_M
            and m2 == COLLISION_M
            and y1 == COLLISION_Y
            and y2 == COLLISION_Y
            and w1 != w2
            and (c1 - c2) == 4 * (3 ** COLLISION_M)
        )

        def _check_shell_fiber(b_len: int) -> int:
            length = 21 * b_len

            def _collect(acc: Dict[int, list], x0: int) -> Dict[int, list]:
                yv, mv, _, _, ok = trace_ballot_orbit(x0, length, "3x+1")
                if ok:
                    acc.setdefault(yv, []).append(mv)
                return acc

            by_y = reduce(_collect, range(1 << b_len, 1 << (b_len + 1)), {})
            return sum(map(lambda ms: int(len(set(ms)) > 1 or len(ms) > 2 * b_len), by_y.values()))

        wall1_fiber_viol = sum(map(_check_shell_fiber, (6, 7)))
        init_zero = tuple(map(lambda r: 0 if r % 3 == 0 else 1, range(27)))
        hist0 = reduce(lambda h, _: h + (_step_lo_mod27_zero(h[-1]),), range(31), (init_zero,))
        superadditive_ok = all(
            map(
                lambda r: hist0[26][r] + hist0[28][r] <= hist0[30][r] and hist0[27][r] + hist0[29][r] <= hist0[31][r],
                range(27),
            )
        )

        ys = tuple(filter(lambda y: y % 3 != 0, range(1, max_y_fib + 1)))

        def _check_level(length: int) -> Tuple[int, int]:
            floor_target = fibonacci(length // 2 + 2)
            return (
                sum(map(lambda y: int(_card_plus(length, y) < floor_target), ys)),
                sum(map(lambda y: int((length == 7 or length >= 9) and _card_plus(length, y) <= floor_target), ys)),
            )

        level_rows = tuple(map(_check_level, range(max_L_fib + 1)))
        sat_cases = ((0, 1), (1, 1), (2, 1), (3, 1), (4, 5), (5, 7), (6, 7), (8, 25))
        sat_ok = all(map(lambda pair: _card_plus(pair[0], pair[1]) == fibonacci(pair[0] // 2 + 2), sat_cases))
        jump_ok = _card_plus(7, 7) == 6 and _card_plus(9, 25) == 10 and _card_plus(10, 34) == 14

        def _check_basin_layer(length: int) -> int:
            s_l = _backward_set_plus(length, 1)
            s_l1 = _backward_set_plus(length + 1, 1)
            m_l = _backward_set_minus(length, 1)
            m_l1 = _backward_set_minus(length + 1, 1)
            return int(not s_l.isdisjoint(s_l1) or len(s_l | s_l1) != len(s_l) + len(s_l1) or not m_l.issubset(m_l1) or len(m_l1) <= len(m_l))

        basin_viol = sum(map(_check_basin_layer, range(12)))

        def _check_shell_escape(b_len: int) -> int:
            w5 = 5 << (b_len - 2)
            w17 = 17 << (b_len - 4)
            lo, hi = 1 << b_len, 1 << (b_len + 1)
            shell_bad = int(not (lo <= w5 < hi and lo <= w17 < hi and w5 != w17))
            return shell_bad + sum(
                map(lambda length: int(w5 in _backward_set_minus(length, 1) or w17 in _backward_set_minus(length, 1)), range(13))
            )

        escape_viol = sum(map(_check_shell_escape, range(5, 10)))
        return {
            "plus_mod4_violations": sum(map(lambda r: r[0], mod4_rows)),
            "minus_mod4_violations": sum(map(lambda r: r[1], mod4_rows)),
            "max_L_inj_checked": max_L_inj,
            "low_weight_mod3m_collisions": inj_coll,
            "collision_witness_pair": [COLLISION_X1, COLLISION_X2],
            "collision_witness_y": COLLISION_Y,
            "collision_witness_m": COLLISION_M,
            "collision_witness_ok": collision_ok,
            "wall1_fiber_violations": wall1_fiber_viol,
            "fin27_superadditive_ok": superadditive_ok,
            "half_fib_floor_violations": sum(map(lambda r: r[0], level_rows)),
            "half_fib_jump_violations": sum(map(lambda r: r[1], level_rows)),
            "half_fib_saturation_ok": sat_ok,
            "half_fib_jump_witness_ok": jump_ok,
            "bipartite_basin_violations": basin_viol,
            "minus_escape_violations": escape_viol,
        }

    def run_glide_peak_excursion_and_backward_preimages(
        self,
        max_seed_envelope: int = 4096,
        max_L_phase: int = 9,
        max_L_preimage: int = 8,
        max_y_preimage: int = 300,
    ) -> Dict[str, object]:
        def _check_envelope_seed(x0: int) -> Tuple[int, int, int]:
            chi_p = coeff_stopping_time(x0, max_L=300, map_name="3x+1")
            p_viol = 0
            poly_viol = 0
            if chi_p is not None:
                vals_p, bits_p = _orbit_values_and_bits(x0, chi_p, "3x+1")
                mp = sum(bits_p)
                p2m, p3m = 1 << mp, 3 ** mp
                rhs = p3m * (3 * x0 + mp)
                p_viol = int(any(map(lambda y: 3 * p2m * y > rhs, vals_p)))
                poly_viol = int(x0 >= 32 and max(vals_p) >= 2 * (x0 ** 9))
            chi_m = coeff_stopping_time(x0, max_L=300, map_name="3x-1")
            m_viol = 0
            if chi_m is not None:
                vals_m, bits_m = _orbit_values_and_bits(x0, chi_m, "3x-1")
                mm = sum(bits_m)
                p2m_m, p3m_m = 1 << mm, 3 ** mm
                m_viol = int(any(map(lambda y: p2m_m * y > p3m_m * x0, vals_m)))
            return p_viol, m_viol, poly_viol

        env_rows = tuple(map(_check_envelope_seed, range(2, max_seed_envelope + 1)))

        def _pinch_row(u_val: int) -> Dict[str, object]:
            r_val = (3 ** u_val).bit_length() - u_val
            t0 = u_val + r_val
            bits = tuple(map(lambda k: int(k < u_val), range(t0)))
            ones, wc, _zc = word_stats(t0, bits)
            z0 = ((-wc) * pow(3, -ones, 1 << t0)) % (1 << t0)
            x0 = z0 + (1 << t0)
            vals, actual_bits = _orbit_values_and_bits(x0, t0, "3x+1")
            chi = coeff_stopping_time(x0, max_L=t0 + 5, map_name="3x+1")
            stop_ok = all(map(lambda k: vals[k] > x0, range(1, t0))) and (vals[t0] < x0)
            peak_val = vals[u_val]
            return {
                "u": u_val,
                "r": r_val,
                "t0": t0,
                "x0_in_3u_band": (3 ** u_val) < x0 < 4 * (3 ** u_val),
                "simultaneous_stop_ok": (actual_bits == bits) and (chi == t0) and stop_ok,
                "peak_exceeds_quarter_alpha": peak_val > 0.25 * (x0 ** ALPHA_EXPONENT),
                "peak_over_x0_alpha": round(peak_val / (x0 ** ALPHA_EXPONENT), 8),
            }

        lower_pinch_rows = list(map(_pinch_row, range(2, 13)))
        lower_pinch_viol = sum(
            map(
                lambda r: int(not (r["x0_in_3u_band"] and r["simultaneous_stop_ok"] and r["peak_exceeds_quarter_alpha"])),
                lower_pinch_rows,
            )
        )

        def _phase_for_l(length: int) -> Tuple[int, int, int, int]:
            def _seed(x0: int) -> Tuple[int, int, int, int]:
                vals_p, bits_p = _orbit_values_and_bits(x0, length, "3x+1")
                yp = vals_p[-1]
                mp, wcp, zcp = word_stats(length, bits_p)
                foi = _first_one_idx(length, bits_p)
                v2_bad = int((foi == length and wcp != 0) or (foi < length and (wcp == 0 or val2(wcp) != foi)))
                tzp = word_trailing_zeros(length, bits_p)
                top = word_trailing_ones(length, bits_p)
                phase_p_bad = 0
                if mp >= 1:
                    if (pow(2, tzp + 1) * wcp) % 3 != pow(2, length, 3) or wcp % 3 == 0:
                        phase_p_bad = 1
                    if yp % 3 != (2 - (tzp % 2)):
                        phase_p_bad = 1
                div3_bad = int(((yp + 1) % (3 ** top) != 0) or (zcp % (3 ** top) != 0))
                phase_m_bad = 0
                if x0 >= 1:
                    vals_m, bits_m = _orbit_values_and_bits(x0, length, "3x-1")
                    ym = vals_m[-1]
                    mm, _, _ = word_stats(length, bits_m)
                    tzm = word_trailing_zeros(length, bits_m)
                    tom = word_trailing_ones(length, bits_m)
                    if mm >= 1 and ym % 3 != (1 + (tzm % 2)):
                        phase_m_bad = 1
                    if (ym - 1) % (3 ** tom) != 0:
                        phase_m_bad = 1
                return v2_bad, phase_p_bad, phase_m_bad, div3_bad

            rows = tuple(map(_seed, range(1 << length)))
            return (
                sum(map(lambda r: r[0], rows)),
                sum(map(lambda r: r[1], rows)),
                sum(map(lambda r: r[2], rows)),
                sum(map(lambda r: r[3], rows)),
            )

        phase_rows = tuple(map(_phase_for_l, range(1, max_L_phase + 1)))

        def _preimage_level(length: int) -> Dict[str, object]:
            def _check_y(y_val: int) -> Tuple[int, int, int, int, int]:
                pset = _backward_set_plus(length, y_val, min_two=True)
                card = len(pset)
                mod3_bad = int(y_val % 3 == 0 and pset != frozenset(((1 << length) * y_val,)))
                fib_bad = int(card > fibonacci(length + 2) or (length >= 4 and card >= fibonacci(length + 2)))
                halfbit_bad = int(card * card >= (1 << (length + 2)))
                weights = EVEN_MOD9_WEIGHTS if length % 2 == 0 else ODD_MOD9_WEIGHTS
                mod9_bad = int(length >= 4 and 4 * card > weights[y_val % 9] * (1 << (length // 2)))
                return card, mod3_bad, fib_bad, halfbit_bad, mod9_bad

            rows = tuple(map(_check_y, range(max_y_preimage + 1)))
            return {
                "L": length,
                "max_y_checked": max_y_preimage,
                "max_preimage_card": max(map(lambda r: r[0], rows)),
                "fib_L_plus_2": fibonacci(length + 2),
                "mod3_desert_violations": sum(map(lambda r: r[1], rows)),
                "sub_fib_violations": sum(map(lambda r: r[2], rows)),
                "half_bit_violations": sum(map(lambda r: r[3], rows)),
                "mod9_weight_violations": sum(map(lambda r: r[4], rows)),
            }

        preimage_rows = list(map(_preimage_level, range(0, max_L_preimage + 1)))
        sat_cards = tuple(map(lambda length: len(_backward_set_plus(length, 26, min_two=True)), range(4)))
        return {
            "alpha_exponent": round(ALPHA_EXPONENT, 8),
            "envelope_seeds_checked": max_seed_envelope - 1,
            "plus_all_time_envelope_violations": sum(map(lambda r: r[0], env_rows)),
            "minus_all_time_envelope_violations": sum(map(lambda r: r[1], env_rows)),
            "single_glide_poly_cap_violations": sum(map(lambda r: r[2], env_rows)),
            "superlinear_pinch_rows": lower_pinch_rows,
            "superlinear_pinch_violations": lower_pinch_viol,
            "max_L_phase_checked": max_L_phase,
            "wordc_v2_lock_violations": sum(map(lambda r: r[0], phase_rows)),
            "mod3_phase_plus_violations": sum(map(lambda r: r[1], phase_rows)),
            "mod3_phase_minus_violations": sum(map(lambda r: r[2], phase_rows)),
            "three_pow_trailing_ones_violations": sum(map(lambda r: r[3], phase_rows)),
            "preimage_level_rows": preimage_rows,
            "y26_saturation_cards_0_to_3": list(sat_cards),
            "y26_saturation_ok": sat_cards == (1, 2, 3, 5),
            "card_L4_y80": len(_backward_set_plus(4, 80, min_two=True)),
            "mod3_desert_violations": sum(map(lambda r: r["mod3_desert_violations"], preimage_rows)),
            "sub_fib_violations": sum(map(lambda r: r["sub_fib_violations"], preimage_rows)),
            "half_bit_violations": sum(map(lambda r: r["half_bit_violations"], preimage_rows)),
            "mod9_weight_violations": sum(map(lambda r: r["mod9_weight_violations"], preimage_rows)),
        }

    def run_divergence_upward_exit_frequent_shell(self, max_B: int = 9) -> Dict[str, object]:
        def _check_shell(b_len: int) -> Tuple[int, int, int, int, int]:
            cap4 = 1 << (b_len + 2)
            pow_b = 1 << b_len
            ex_p = _upward_exit_tuple(b_len, 2, "3x+1")
            ex_m = _upward_exit_tuple(b_len, 2, "3x-1")
            p_viol = sum(
                map(lambda x: int(not (3 * x + 1 >= cap4 and x % 4 == 3 and shortcut_step(x) % 2 == 1)), ex_p)
            )
            m_viol = sum(
                map(
                    lambda x: int(
                        not (3 * x >= cap4 + 1 and x > pow_b and x % 4 == 1 and foil_shortcut_step(x, "3x-1") % 2 == 1)
                    ),
                    ex_m,
                )
            )
            card_viol = int(6 * len(ex_p) > pow_b + 5)
            mers_viol = int(not all(map(lambda l_val: _is_upward_exit(b_len, l_val, (1 << (b_len + 1)) - 1, "3x+1"), range(b_len + 2))))
            lin_cnt = len(_upward_exit_tuple(b_len, 21 * b_len, "3x+1")) if b_len <= 8 else 0
            return p_viol, m_viol, card_viol, mers_viol, lin_cnt

        rows = tuple(map(_check_shell, range(1, max_B + 1)))
        cyc5 = _iterate_trajectory(5, 3, "3x-1")[:3]
        cyc17 = _iterate_trajectory(17, 11, "3x-1")[:11]
        high_b_viol = sum(map(lambda b: sum(map(lambda x: int(_is_upward_exit(b, 1, x, "3x-1")), cyc5 + cyc17)), range(7, 11)))
        high_l_viol = sum(map(lambda b: sum(map(lambda x: int(_is_upward_exit(b, 11, x, "3x-1")), cyc5 + cyc17)), range(1, 8)))
        traj5 = _iterate_trajectory(7, 320, "5x+1")

        def _has_five_last_visit(b_len: int) -> bool:
            cap = 1 << (b_len + 1)
            below = tuple(filter(lambda idx: traj5[idx] < cap, range(len(traj5))))
            if not below or below[-1] >= 280:
                return False
            t_star = below[-1]
            xb = traj5[t_star]
            return bool((xb & 1) == 1 and 5 * xb + 1 >= (1 << (b_len + 2)) and all(map(lambda v: v >= cap, traj5[t_star + 1 :])))

        return {
            "max_B_checked": max_B,
            "plus_top_sixth_violations": sum(map(lambda r: r[0], rows)),
            "minus_top_sixth_violations": sum(map(lambda r: r[1], rows)),
            "card_cap_violations": sum(map(lambda r: r[2], rows)),
            "mersenne_barrier_violations": sum(map(lambda r: r[3], rows)),
            "linear_21B_upward_exits": sum(map(lambda r: r[4], rows)),
            "b5_card_L2": len(_upward_exit_tuple(5, 2, "3x+1")),
            "falsifier_L1_mod4_fired": bool(_is_upward_exit(2, 1, 5, "3x+1") and _is_upward_exit(1, 1, 3, "3x-1")),
            "falsifier_cyc17_B6_L1_fired": bool(_is_upward_exit(6, 1, 91, "3x-1")),
            "minus_cycle_high_violations": high_b_viol + high_l_viol,
            "five_divergent_shell_exits_B3_16": sum(map(lambda b: int(_has_five_last_visit(b)), range(3, 17))),
        }


def probe_ballot_exit_pinch_and_shifted_even_defect(max_L_shifted: int = 10) -> Dict[str, object]:
    """Run Round 6 numerical verification probes for #573 and #574."""
    return BallotShellLegacySuite().run_ballot_exit_and_even_defect(max_L_shifted=max_L_shifted)


def probe_three_adic_fiber_collapse_and_half_fib_basin(
    max_L_inj: int = 14,
    max_L_fib: int = 10,
    max_y_fib: int = 150,
) -> Dict[str, object]:
    """Run Round 8 numerical verification probes for #577 and #578."""
    return BallotShellLegacySuite().run_fiber_collapse_and_half_fib(
        max_L_inj=max_L_inj,
        max_L_fib=max_L_fib,
        max_y_fib=max_y_fib,
    )


def probe_glide_peak_excursion_and_backward_preimages(
    max_seed_envelope: int = 4096,
    max_L_phase: int = 9,
    max_L_preimage: int = 8,
    max_y_preimage: int = 300,
) -> Dict[str, object]:
    """Run Round 7 numerical verification probes for #575 and #576."""
    return BallotShellLegacySuite().run_glide_peak_excursion_and_backward_preimages(
        max_seed_envelope=max_seed_envelope,
        max_L_phase=max_L_phase,
        max_L_preimage=max_L_preimage,
        max_y_preimage=max_y_preimage,
    )


def probe_divergence_upward_exit_frequent_shell(max_B: int = 9) -> Dict[str, object]:
    """Verify #579 theorems and boundary falsifiers across shells `1..max_B`."""
    return BallotShellLegacySuite().run_divergence_upward_exit_frequent_shell(max_B=max_B)


# APAF Bioinformatics | legacy_ballot_shell_probes.py | Approved | 2026-12-19
