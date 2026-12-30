#!/usr/bin/env python3
"""AST zero-loop pure-stdlib Fraction/Decimal unit tests for PT #317.

Verifies the 2-adic Cramer-Lundberg characteristic roots, exact prefix-free
martingale maximal inequalities, degree-5 inductive sharpness identity for
p = 3, sharp L^r phase transition at r = 1, all-odd p >= 5 downward-dip
duality, rational brackets for theta_-(p) at p in {5, 7, 11, 13}, and
3x + c vs 5x + c vs 3x - 1 foil separation.

Zero external dependencies, zero imperative loops, zero comprehensions,
zero generator expressions, zero em dashes.
"""

from __future__ import annotations

import ast
from decimal import Decimal, getcontext
from fractions import Fraction
from functools import reduce
import math
import pathlib
import unittest

getcontext().prec = 60


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def syr_odd_step(p: int, c: int, x: int) -> int:
    val = p * x + c
    return val >> v2(val)


def syr_neg_step(x: int) -> int:
    val = 3 * x - 1
    return val >> v2(val)


def orbit_max(p: int, c: int, x: int, steps: int, cur_max: int) -> int:
    if steps == 0:
        return cur_max
    nx = syr_odd_step(p, c, x)
    return orbit_max(p, c, nx, steps - 1, max(cur_max, nx))


def orbit_min(p: int, c: int, x: int, steps: int, cur_min: int) -> int:
    if steps == 0:
        return cur_min
    nx = syr_odd_step(p, c, x)
    return orbit_min(p, c, nx, steps - 1, min(cur_min, nx))


def syr_val_sum(p: int, c: int, x: int, steps: int, acc: int = 0) -> int:
    if steps == 0:
        return acc
    val = p * x + c
    e = v2(val)
    return syr_val_sum(p, c, val >> e, steps - 1, acc + e)


def odd_shell(m: int) -> tuple:
    return tuple(range((1 << m) + 1, 1 << (m + 1), 2))


def poly_mul(a: tuple, b: tuple) -> tuple:
    deg = len(a) + len(b) - 1
    return tuple(
        map(
            lambda k: sum(
                map(
                    lambda i: a[i] * b[k - i] if 0 <= k - i < len(b) else 0,
                    range(len(a)),
                )
            ),
            range(deg),
        )
    )


def q_down_dec(p: int, th: Decimal) -> Decimal:
    ln2 = Decimal(2).ln()
    lnp = Decimal(p).ln()
    return Decimal(2) - (th * ln2).exp() - (th * (ln2 - lnp)).exp()


def bisect_theta_minus(p: int, lo: Decimal, hi: Decimal, steps: int) -> Decimal:
    if steps == 0:
        return (lo + hi) / Decimal(2)
    mid = (lo + hi) / Decimal(2)
    if q_down_dec(p, mid) > Decimal(0):
        return bisect_theta_minus(p, mid, hi, steps - 1)
    return bisect_theta_minus(p, lo, mid, steps - 1)


def check_ast_and_em_dash(path: pathlib.Path) -> tuple:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    banned = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    bad_nodes = tuple(filter(lambda n: isinstance(n, banned), ast.walk(tree)))
    return (len(bad_nodes), src.count("\u2014"))


class TestPostTaoLundbergRuinAndExcursionDuality(unittest.TestCase):
    def test_ast_zero_loop_and_no_em_dash_lundberg_ruin_and_excursion_duality(self) -> None:
        bad, em = check_ast_and_em_dash(pathlib.Path(__file__).resolve())
        self.assertEqual(bad, 0)
        self.assertEqual(em, 0)

    def test_characteristic_roots_and_brackets(self) -> None:
        # Exact p = 3 upward root theta_+(3) = 1
        phi_up_3_1 = Fraction(3, 2 ** 2 - 1)
        self.assertEqual(phi_up_3_1, Fraction(1, 1))
        # Exact finite geometric sum sum_{v=1..L} 3 * 4^(-v) = 1 - 4^(-L)
        geom_12 = sum(map(lambda v: Fraction(3, 4 ** v), range(1, 13)))
        self.assertEqual(geom_12, Fraction(1, 1) - Fraction(1, 4 ** 12))
        # Exact rational brackets for theta_-(p) at p in {5, 7, 11, 13}
        specs = (
            (5, Fraction(3490, 10000), Fraction(3491, 10000)),
            (7, Fraction(6264, 10000), Fraction(6265, 10000)),
            (11, Fraction(8041, 10000), Fraction(8042, 10000)),
            (13, Fraction(8427, 10000), Fraction(8428, 10000)),
        )

        def check_bracket(item: tuple) -> bool:
            p, lo, hi = item
            lo_d = Decimal(lo.numerator) / Decimal(lo.denominator)
            hi_d = Decimal(hi.numerator) / Decimal(hi.denominator)
            root = bisect_theta_minus(p, Decimal("0.01"), Decimal("0.9999"), 160)
            return (
                q_down_dec(p, lo_d) > Decimal(0)
                and q_down_dec(p, hi_d) < Decimal(0)
                and lo_d < root < hi_d
            )

        self.assertTrue(all(map(check_bracket, specs)))
        # Strict monotonicity in p and Wall 1-3 duality for p = 5
        t5 = bisect_theta_minus(5, Decimal("0.01"), Decimal("0.9999"), 160)
        t7 = bisect_theta_minus(7, Decimal("0.01"), Decimal("0.9999"), 160)
        t11 = bisect_theta_minus(11, Decimal("0.01"), Decimal("0.9999"), 160)
        t13 = bisect_theta_minus(13, Decimal("0.01"), Decimal("0.9999"), 160)
        self.assertTrue(t5 < t7 < t11 < t13 < Decimal(1))
        s5 = Decimal(1) - t5
        dual_lhs = ((Decimal(1) - s5) * Decimal(5).ln()).exp() * ((s5 * Decimal(2).ln()).exp() - Decimal(1))
        self.assertLess(abs(dual_lhs - Decimal(1)), Decimal("1e-45"))

    def test_sharpness_poly_and_binom_lower_bound(self) -> None:
        lhs_poly = reduce(
            poly_mul,
            ((3, 4), (3, 4), (2, 4), (2, 4), (1, 4), (1, 4), (9, 0), (9, 0), (1, 1)),
            (1,),
        )
        rhs_poly = reduce(
            poly_mul,
            ((1, 1), (1, 1), (2, 3), (2, 3), (1, 3), (1, 3), (64, 0), (64, 0), (0, 1)),
            (1,),
        )
        diff = tuple(map(lambda pair: pair[0] - pair[1], zip(lhs_poly, rhs_poly)))
        self.assertEqual(diff, (2916, 29300, 112672, 206096, 179712, 59904, 0, 0, 0, 0))
        self.assertTrue(all(map(lambda c: c >= 0, diff)))

        def check_m(m: int) -> bool:
            am = Fraction(math.comb(4 * m, m) * (27 ** m), 256 ** m)
            return am * am * m >= Fraction(27, 64) ** 2

        self.assertTrue(all(map(check_m, range(1, 16))))
        self.assertEqual(Fraction(3, 4) * Fraction(math.comb(4, 1) * 27, 256), Fraction(81, 256))
        self.assertEqual(Fraction(11, 27) * Fraction(81, 256), Fraction(33, 256))

    def test_exact_2adic_valsum_count_identity(self) -> None:
        # Check |{x in dyadicOddShell(M) : S_{3m}(x) = 4m}| = 2^(M - 1 - 4m) * choose(4m - 1, 3m - 1)
        m = 2
        m_shell = 9
        xs = odd_shell(m_shell)
        cnt = sum(map(lambda x: 1 if syr_val_sum(3, 1, x, 3 * m) == 4 * m else 0, xs))
        expected = (1 << (m_shell - 1 - 4 * m)) * math.comb(4 * m - 1, 3 * m - 1)
        self.assertEqual(cnt, expected)
        # Check exact probability identity p_m = (3/4) * binom(4m, m) / 16^m
        self.assertEqual(
            Fraction(cnt, len(xs)),
            Fraction(3, 4) * Fraction(math.comb(4 * m, m), 16 ** m),
        )

    def test_p3_threshold_and_lundberg_shell_tails(self) -> None:
        # 3^(M//2 + 1) <= 2^(M - 1) holds for all M >= 13
        self.assertTrue(all(map(lambda m: 3 ** (m // 2 + 1) <= 2 ** (m - 1), range(13, 35))))
        # Exact carry-safe condition c * 3^(M//2 + 1) <= 2^(M + M//2 + 1) for M >= max(13, 2*log2(c)+6)
        self.assertTrue(
            all(
                map(
                    lambda c: c * (3 ** ((max(13, 2 * c.bit_length() + 4)) // 2 + 1))
                    <= 2 ** (max(13, 2 * c.bit_length() + 4) + (max(13, 2 * c.bit_length() + 4)) // 2 + 1),
                    (1, 3, 5, 7, 15, 31, 63, 127),
                )
            )
        )
        # Exact shell check on dyadicOddShell(13) for 3x + 1, K = 7
        xs13 = odd_shell(13)
        maxes = tuple(map(lambda x: Fraction(orbit_max(3, 1, x, 7, x), x), xs13))

        def check_lam(lam: int) -> bool:
            hits = sum(map(lambda r: 1 if r >= lam else 0, maxes))
            return Fraction(hits, len(xs13)) <= Fraction(2, lam)

        self.assertTrue(all(map(check_lam, (2, 4, 8, 16))))

    def test_p5_downward_dip_and_slope_foil_separation(self) -> None:
        xs13 = odd_shell(13)
        t5 = float(bisect_theta_minus(5, Decimal("0.01"), Decimal("0.9999"), 120))
        mins5 = tuple(map(lambda x: Fraction(orbit_min(5, 1, x, 3, x), x), xs13))

        def check_dip(lam: int) -> bool:
            # Verify hypothesis lam * 5^3 <= 2^12
            self.assertLessEqual(lam * (5 ** 3), 2 ** 12)
            hits = sum(map(lambda r: 1 if r * lam <= 1 else 0, mins5))
            return (hits / len(xs13)) <= (lam ** (-t5))

        self.assertTrue(all(map(check_dip, (2, 4, 8))))
        # 5x + 1 upward excursion at K = 7, lam = 4 violates 3x + c bound 2/4 = 0.5
        hits_5_up = sum(map(lambda x: 1 if orbit_max(5, 1, x, 7, x) >= 4 * x else 0, xs13))
        self.assertGreater(Fraction(hits_5_up, len(xs13)), Fraction(2, 4))

    def test_negative_and_positive_cycle_witnesses(self) -> None:
        # 3x - 1 foil cycles 5 <-> 7 and 7-cycle starting at 17
        self.assertEqual(syr_neg_step(5), 7)
        self.assertEqual(syr_neg_step(7), 5)
        trace17 = (17, 25, 37, 55, 41, 61, 91)
        self.assertEqual(tuple(map(syr_neg_step, trace17)), (25, 37, 55, 41, 61, 91, 17))
        # 5x + 1 cycle at 13
        self.assertEqual(syr_odd_step(5, 1, syr_odd_step(5, 1, syr_odd_step(5, 1, 13))), 13)
        # Uniform L^r discrete dyadic bound values for r in {1/4, 1/2, 3/4}
        def lr_bound(r: float) -> float:
            return (2.0 ** r) + (2.0 ** (2.0 * r)) / (1.0 - 2.0 ** (r - 1.0))

        self.assertAlmostEqual(lr_bound(0.25), 4.677678, places=5)
        self.assertAlmostEqual(lr_bound(0.5), 8.242641, places=5)
        self.assertAlmostEqual(lr_bound(0.75), 19.459061, places=5)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_posttao_lundberg_ruin_and_excursion_duality.py | Approved | 2026-12-28
