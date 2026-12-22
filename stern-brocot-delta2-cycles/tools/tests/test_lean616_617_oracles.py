"""Pure-stdlib zero-loop Python oracle tests for Lean 4 theorems #616 and #617.

Verifies:
1. (#616) Exact stars-and-bars bijection `|k00Slice L m k| = choose(m+1, L-m-k) * choose(L-m-1, k)`
   against brute-force binary-word enumeration across `L = 1..10`.
2. (#616) Exact `Fraction` certificate inequalities matching the Lean 4 proofs in
   `BoundedZeroZeroStarsAndBarsBase.lean` and `BoundedAndLinearZeroZeroDecayCore.lean`.
3. (#617) Exact `Fraction` verification that the closed-form `2/3`-stationary rational witness
   satisfies every constraint of `CollatzMod3PolytopePoint B L` across `(4, 7), (5, 25), (6, 30), (8, 40)`
   (plus `build_mod3_extended_polytope(3, 1, 4, 7)` when `wall1_lab` is importable).
4. (#617) Brute-force certification matching `no_odd_integer_survivor_B4_L7` (zero odd integers
   in `[1, 16)` survive `7` strict-ballot `3x + 1` steps).
"""
from __future__ import annotations

from fractions import Fraction
from functools import reduce
import math
import pathlib
import sys
import unittest
from typing import Callable, Dict, Tuple

TOOLS_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(TOOLS_ROOT) not in sys.path:
    sys.path.insert(0, str(TOOLS_ROOT))

try:
    from collatz_cbr.wall1_lab.proof_complexity_cuts_ops import build_mod3_extended_polytope
    HAS_WALL1_POLYTOPE = True
except Exception:
    HAS_WALL1_POLYTOPE = False


def _count_zero_zero(bits: Tuple[int, ...]) -> int:
    if len(bits) < 2:
        return 0
    return sum(map(lambda i: 1 if bits[i] == 0 and bits[i + 1] == 0 else 0, range(len(bits) - 1)))


def _int_to_bits(val: int, length: int) -> Tuple[int, ...]:
    return tuple(map(lambda i: (val >> i) & 1, range(length)))


def _slice_counts(length: int) -> Dict[Tuple[int, int], int]:
    def _acc(tbl: Dict[Tuple[int, int], int], code: int) -> Dict[Tuple[int, int], int]:
        bits = _int_to_bits(code, length)
        key = (sum(bits), _count_zero_zero(bits))
        nxt = dict(tbl)
        nxt[key] = nxt.get(key, 0) + 1
        return nxt

    return reduce(_acc, range(1 << length), {})


def _stars_and_bars(length: int, ones: int, k00: int) -> int:
    zeros = length - ones
    if zeros <= 0 or k00 > zeros - 1:
        return 0
    return math.comb(ones + 1, zeros - k00) * math.comb(zeros - 1, k00)


def _collatz_shortcut(x: int) -> int:
    return (3 * x + 1) // 2 if (x & 1) == 1 else x // 2


def _orbit_survives(x0: int, horizon: int) -> bool:
    def _step(state: Tuple[int, int, bool], t: int) -> Tuple[int, int, bool]:
        x_cur, ones, ok = state
        ones_next = ones + (1 if (x_cur & 1) == 1 else 0)
        ok_next = ok and ((1 << (t + 1)) < (3 ** ones_next))
        return (_collatz_shortcut(x_cur), ones_next, ok_next)

    return reduce(_step, range(horizon), (x0, 0, True))[2]


def _max_step_val(bits_b: int, t: int) -> int:
    return reduce(lambda acc, _j: (3 * acc + 1) // 2, range(t), (1 << bits_b) - 1)


def _bit_width(bits_b: int, t: int) -> int:
    return _max_step_val(bits_b, t).bit_length()


def _ballot_min_m(step: int) -> int:
    if step == 0:
        return 1
    p2 = 1 << step

    def _find(m: int) -> int:
        return m if (3 ** m) > p2 else _find(m + 1)

    return _find(1)


def _phantom_x(t: int, i: int) -> Fraction:
    f13, f23, f1, f0 = Fraction(1, 3), Fraction(2, 3), Fraction(1), Fraction(0)
    if t == 0:
        return (f1, f1, f23, f13)[i] if i < 4 else f0
    if t == 1:
        return (f1, f23, f23, f13, f13)[i] if i < 5 else f0
    if t == 2:
        return (f23, f13, f23, f23, f23)[i] if i < 5 else f0
    if t == 3:
        return (f23, f23, f0, f0, f0, f13)[i] if i < 6 else f0
    return f23 if i <= 1 else f0


def _phantom_s(t: int, i: int) -> Fraction:
    f16, f13, f23, f1, f0 = Fraction(1, 6), Fraction(1, 3), Fraction(2, 3), Fraction(1), Fraction(0)
    if t == 0:
        return (f1, f23, f23, f13, f13)[i] if i < 5 else f0
    if t == 1:
        return (f23, f13, f23, f23, f23)[i] if i < 5 else f0
    if t == 2:
        return (f23, f13, f13, f16, f13, f23)[i] if i < 6 else f0
    if t == 3:
        return (f1, f23, f13, f0, f13, f13)[i] if i < 6 else f0
    return (f1, f23, f13)[i] if i < 3 else f0


def _phantom_k(t: int, i: int) -> Fraction:
    f13, f23, f56, f1, f0 = Fraction(1, 3), Fraction(2, 3), Fraction(5, 6), Fraction(1), Fraction(0)
    if t == 0:
        return (f1, f1, f1, f23, f13)[i] if i < 5 else f0
    if t == 1:
        return (f1, f1, f1, f23, f13)[i] if i < 5 else f0
    if t == 2:
        return (f1, f23, f23, f56, f1, f23)[i] if i < 6 else f0
    if t == 3:
        return (f1, f23, f13)[i] if i < 3 else f0
    return (f1, f23, f13)[i] if i < 3 else f0


def _phantom_r3(t: int) -> Tuple[Fraction, Fraction, Fraction]:
    if t <= 2:
        return (Fraction(0), Fraction(0), Fraction(1))
    return (Fraction(0), Fraction(1, 3), Fraction(2, 3))


def _check_full_adder(a: Fraction, b: Fraction, k: Fraction, s: Fraction, kp: Fraction) -> bool:
    return (
        Fraction(0) <= s <= Fraction(1)
        and Fraction(0) <= kp <= Fraction(1)
        and a + b + k == s + 2 * kp
        and kp <= a + b
        and kp <= a + k
        and kp <= b + k
        and a + b - 1 <= kp
        and a + k - 1 <= kp
        and b + k - 1 <= kp
    )


def _check_mux(w: Fraction, ev: Fraction, od: Fraction, xn: Fraction) -> bool:
    return xn - ev <= w and ev - xn <= w and xn - od <= 1 - w and od - xn <= 1 - w


def _check_phantom_instance(bits_b: int, horizon_l: int) -> bool:
    widths = tuple(map(lambda t: _bit_width(bits_b, t), range(horizon_l + 1)))
    box_ok = all(
        map(
            lambda t: all(
                map(lambda i: Fraction(0) <= _phantom_x(t, i) <= Fraction(1), range(widths[t] + 2))
            ),
            range(horizon_l + 1),
        )
    )
    zero_hi_ok = all(
        map(
            lambda t: all(
                map(lambda i: _phantom_x(t, i) == 0, range(widths[t], widths[t] + 3))
            ),
            range(horizon_l + 1),
        )
    )
    fa_ok = all(
        map(
            lambda t: all(
                map(
                    lambda i: _check_full_adder(
                        _phantom_x(t, i), _phantom_x(t, i + 1), _phantom_k(t, i),
                        _phantom_s(t, i), _phantom_k(t, i + 1),
                    ),
                    range(widths[t + 1]),
                )
            ),
            range(horizon_l),
        )
    )
    mux_ok = all(
        map(
            lambda t: all(
                map(
                    lambda i: _check_mux(
                        _phantom_x(t, 0), _phantom_x(t, i + 1), _phantom_s(t, i), _phantom_x(t + 1, i),
                    ),
                    range(widths[t + 1]),
                )
            ),
            range(horizon_l),
        )
    )
    ballot_ok = all(
        map(
            lambda t: sum(map(lambda j: _phantom_x(j, 0), range(t + 1)), Fraction(0)) >= _ballot_min_m(t + 1),
            range(horizon_l),
        )
    )
    v2_one_ok = all(
        map(
            lambda t: (
                True if t + widths[t] >= horizon_l
                else sum(map(lambda j: _phantom_x(t + j, 0), range(widths[t] + 1)), Fraction(0)) <= widths[t]
            ),
            range(horizon_l),
        )
    )
    v2_pref_ok = all(
        map(
            lambda t: all(
                map(
                    lambda km: (
                        True if t + km > horizon_l
                        else all(
                            map(
                                lambda i: sum(map(lambda j: _phantom_x(t + j, 0), range(km)), Fraction(0))
                                - _phantom_x(t, i) <= km - 1,
                                range(km),
                            )
                        )
                    ),
                    range(2, widths[t] + 1),
                )
            ),
            range(horizon_l),
        )
    )
    zero_run_ok = all(
        map(
            lambda t: (
                True if t + widths[t] > horizon_l
                else sum(map(lambda j: _phantom_x(t + j, 0), range(widths[t])), Fraction(0)) >= 1
            ),
            range(horizon_l),
        )
    )
    r3_mux_ok = all(
        map(
            lambda t: (
                sum(_phantom_r3(t), Fraction(0)) == 1
                and _check_mux(_phantom_x(t, 0), _phantom_r3(t)[0], Fraction(0), _phantom_r3(t + 1)[0])
                and _check_mux(_phantom_x(t, 0), _phantom_r3(t)[2], Fraction(0), _phantom_r3(t + 1)[1])
                and _check_mux(_phantom_x(t, 0), _phantom_r3(t)[1], Fraction(1), _phantom_r3(t + 1)[2])
            ),
            range(horizon_l),
        )
    )
    q3_ok = all(
        map(
            lambda t: _check_q3_step(widths[t], t),
            range(horizon_l + 1),
        )
    )
    return (
        box_ok and zero_hi_ok and _phantom_x(0, 0) == 1
        and fa_ok and mux_ok and ballot_ok
        and v2_one_ok and v2_pref_ok and zero_run_ok
        and r3_mux_ok and q3_ok
    )


def _check_q3_step(wt: int, t: int) -> bool:
    q3_min = -wt
    q3_bits = (2 * wt + 2).bit_length()
    alt_sum = sum(
        map(lambda i: _phantom_x(t, i) if (i & 1) == 0 else -_phantom_x(t, i), range(wt)),
        Fraction(0),
    )
    r3 = _phantom_r3(t)
    q_shift = (alt_sum - (r3[1] + 2 * r3[2])) / 3 - q3_min
    q_val = q_shift / ((1 << q3_bits) - 1)
    q_recon = sum(map(lambda p: (1 << p) * q_val, range(q3_bits)), Fraction(0))
    return Fraction(0) <= q_val <= Fraction(1) and 3 * (q_recon + q3_min) + r3[1] + 2 * r3[2] == alt_sum


def _eval_lp_name(name: str, widths: Tuple[int, ...]) -> Fraction:
    parts = name.split("_")
    kind = parts[0]
    if kind == "x":
        return _phantom_x(int(parts[1]), int(parts[2]))
    if kind.startswith("m") and len(parts) == 3:
        t_idx = int(kind[1:])
        if parts[1] == "s":
            return _phantom_s(t_idx, int(parts[2]))
        if parts[1] == "k":
            return _phantom_k(t_idx, int(parts[2]))
    if kind == "s":
        return _phantom_s(int(parts[1]), int(parts[2]))
    if kind == "k":
        return _phantom_k(int(parts[1]), int(parts[2]))
    if kind == "r3":
        return _phantom_r3(int(parts[1]))[int(parts[2])]
    if kind == "q3":
        t = int(parts[1])
        wt = widths[t]
        q_min = (-(wt // 2) - 2) // 3
        q_max = ((wt + 1) // 2) // 3
        n_qb = max(1, (q_max - q_min + 1).bit_length())
        alt_sum = sum(
            map(lambda i: _phantom_x(t, i) if (i & 1) == 0 else -_phantom_x(t, i), range(wt)),
            Fraction(0),
        )
        r3 = _phantom_r3(t)
        return ((alt_sum - (r3[1] + 2 * r3[2])) / 3 - q_min) / ((1 << n_qb) - 1)
    return Fraction(0)


class TestLean616And617Oracles(unittest.TestCase):
    """Exact rational and enumerative oracle checks for `#616` and `#617`."""

    def test_lean616_exact_stars_and_bars_bijection(self) -> None:
        def _check_len(length: int) -> bool:
            counts = _slice_counts(length)
            return all(
                map(
                    lambda ones: all(
                        map(
                            lambda k00: counts.get((ones, k00), 0) == _stars_and_bars(length, ones, k00),
                            range(length),
                        )
                    ),
                    range(length),
                )
            )

        self.assertTrue(all(map(_check_len, range(1, 11))))

    def test_lean616_exact_rational_decay_certificates(self) -> None:
        self.assertLessEqual((Fraction(84, 25) ** 65) / (Fraction(7, 5) ** 100), Fraction(1575, 1000) ** 100)
        self.assertLessEqual(Fraction(1575, 1618), Fraction(39, 40))
        lin_lhs = (Fraction(23, 10) ** 60 * Fraction(103, 100) ** 35) / (Fraction(13, 10) ** 34 * Fraction(3, 100))
        self.assertLessEqual(lin_lhs, Fraction(1616, 1000) ** 95)
        self.assertLessEqual(Fraction(1616, 1618), Fraction(999, 1000))

    def test_lean617_two_thirds_phantom_exact_formal_model(self) -> None:
        cases = ((4, 7), (5, 25), (6, 30), (8, 40))
        self.assertTrue(all(map(lambda bh: _check_phantom_instance(bh[0], bh[1]), cases)))

    def test_lean617_no_odd_integer_survivor_b4_l7(self) -> None:
        odds = tuple(map(lambda m: 2 * m + 1, range(8)))
        self.assertEqual(tuple(filter(lambda x0: _orbit_survives(x0, 7), odds)), ())

    def test_lean617_phantom_matches_wall1_mod3_polytope_b4_l7(self) -> None:
        if not HAS_WALL1_POLYTOPE:
            self.skipTest("wall1_lab polytope builder not available in this interpreter")
        poly = build_mod3_extended_polytope(3, 1, 4, 7, add_v2_runs=True, add_zero_runs=True)
        names = tuple(poly["var_names"])  # type: ignore[arg-type]
        widths = tuple(poly["widths"])  # type: ignore[arg-type]
        vals = tuple(map(lambda nm: _eval_lp_name(nm, widths), names))
        box_ok = all(map(lambda v: Fraction(0) <= v <= Fraction(1), vals))
        eq_ok = all(
            map(
                lambda row: sum(map(lambda tc: Fraction(tc[1]).limit_denominator(1) * vals[tc[0]], row[0]), Fraction(0))
                == Fraction(row[1]).limit_denominator(1),
                poly["eq_rows"],  # type: ignore[arg-type]
            )
        )
        ub_ok = all(
            map(
                lambda row: sum(map(lambda tc: Fraction(tc[1]).limit_denominator(1) * vals[tc[0]], row[0]), Fraction(0))
                <= Fraction(row[1]).limit_denominator(1),
                poly["ub_rows"],  # type: ignore[arg-type]
            )
        )
        self.assertTrue(box_ok and eq_ok and ub_ok)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_lean616_617_oracles.py | Approved | 2026-12-22
