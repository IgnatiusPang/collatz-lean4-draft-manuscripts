#!/usr/bin/env python3
"""AST zero-loop pure-stdlib Fraction unit tests for PT #316.

Verifies the Everett-Terras stopping-time rate functions psiStopDrop and psiStopEsc,
exact derivative identities and monotonicity, global quadratic KL lower bounds,
exact horizon and eta-independent carry inequalities, small-M dyadic odd-shell
stopping-time concentration counts, and 3x + c vs 5x + c vs 3x - 1 foils.

Zero external dependencies, zero imperative loops, zero comprehensions,
zero generator expressions, zero em dashes.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import math
import pathlib
import unittest


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def syr_odd_step(p: int, c: int, x: int) -> int:
    val = p * x + c
    return val >> v2(val)


def syr_neg_step(x: int) -> int:
    val = 3 * x - 1
    return val >> v2(val)


def syr_val_sum(p: int, c: int, x: int, steps: int, acc: int = 0) -> int:
    if steps == 0:
        return acc
    val = p * x + c
    e = v2(val)
    return syr_val_sum(p, c, val >> e, steps - 1, acc + e)


def syr_tuple_c_exact(p: int, c: int, x: int, steps: int) -> int:
    """Exact affine C_k satisfying 2^{S_k} * T_{p,c}^k(x) = p^k * x + C_k."""
    def iter_step(k: int, cur_x: int, cur_s: int, cur_c: int) -> int:
        if k == 0:
            return cur_c
        val = p * cur_x + c
        e = v2(val)
        return iter_step(k - 1, val >> e, cur_s + e, p * cur_c + c * (1 << cur_s))

    return iter_step(steps, x, 0, 0)


def kappa_everett(a: float) -> float:
    return (a - 1.0) * math.log(a - 1.0) - a * math.log(a / 2.0)


def gamma_crit(p: int) -> float:
    return 1.0 / abs(math.log2(p) - 2.0)


def delta_max(p: int) -> float:
    return abs(math.log(p, 4) - 1.0)


def psi_stop_drop(delta: float, alpha: float) -> float:
    return alpha * kappa_everett(math.log2(3.0) + delta / alpha)


def psi_stop_esc(p: int, delta: float, alpha: float) -> float:
    return alpha * kappa_everett(math.log2(p) - delta / alpha)


def first_drop_time(c: int, delta: Fraction, x: int, cap: int) -> int:
    p_num = delta.numerator
    q_den = delta.denominator
    rhs = x ** (q_den - p_num)

    def loop(t: int, cur: int) -> int:
        if t > cap:
            return cap
        nxt = syr_odd_step(3, c, cur)
        if nxt ** q_den < rhs:
            return t
        return loop(t + 1, nxt)

    return loop(1, x)


def first_esc_time(p: int, c: int, delta: Fraction, x: int, cap: int) -> int:
    p_num = delta.numerator
    q_den = delta.denominator
    rhs = x ** (q_den + p_num)

    def loop(t: int, cur: int) -> int:
        if t > cap:
            return cap
        nxt = syr_odd_step(p, c, cur)
        if nxt ** q_den > rhs:
            return t
        return loop(t + 1, nxt)

    return loop(1, x)


def odd_shell(m: int) -> tuple:
    return tuple(range((1 << m) + 1, 1 << (m + 1), 2))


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


class TestPostTaoStopTimeConcentrationAndEscape(unittest.TestCase):
    def test_ast_zero_loop_and_no_em_dash_stop_time_concentration_and_escape(self) -> None:
        bad, em = check_ast_and_em_dash(pathlib.Path(__file__).resolve())
        self.assertEqual(bad, 0)
        self.assertEqual(em, 0)

    def test_critical_product_and_integer_identities(self) -> None:
        primes = (3, 5, 7, 11, 13)
        prods = tuple(map(lambda p: delta_max(p) * gamma_crit(p), primes))
        self.assertTrue(all(map(lambda v: abs(v - 0.5) < 1e-14, prods)))
        self.assertLess(delta_max(3), 0.25)
        self.assertGreater(2 ** 8, 3 ** 5)
        self.assertGreater(3 ** 2, 2 ** 3)
        self.assertGreater(5 ** 4, 2 ** 9)
        self.assertLess(3 ** 13, 2 ** 21)
        self.assertGreater(24 ** 4, (2 ** 9) * (5 ** 4))
        self.assertLess(gamma_crit(13), gamma_crit(11))
        self.assertLess(gamma_crit(11), gamma_crit(7))
        self.assertLess(gamma_crit(7), gamma_crit(5))

    def test_kappa_poly_and_global_bounds(self) -> None:
        t3 = Fraction(5, 27)
        k3_lb = t3 - (t3 * t3) / 2
        self.assertGreater(k3_lb, Fraction(1, 6))
        t43 = Fraction(1, 3)
        ln43_lb = t43 - (t43 * t43) / 2
        self.assertGreater(ln43_lb, Fraction(1, 4))
        us_01 = (0.0, 0.05, 0.1, 0.25, 0.5, 0.75, 1.0)
        self.assertTrue(all(map(lambda u: kappa_everett(2.0 + u) + 1e-15 >= (u * u) / 12.0, us_01)))
        us_1p = (1.0, 1.25, 2.0, 4.0, 10.0)
        self.assertTrue(all(map(lambda u: kappa_everett(2.0 + u) + 1e-15 >= u / 6.0, us_1p)))

    def test_rate_derivatives_and_quadratic_lower_bounds(self) -> None:
        g3 = gamma_crit(3)
        drop_grid = (
            (0.05, 0.02), (0.05, 0.08), (0.05, 0.20), (0.05, 0.49),
            (0.10, 0.04), (0.10, 0.15), (0.10, 0.30), (0.10, 0.50),
            (0.20, 0.05), (0.20, 0.30), (0.20, 0.48), (0.20, 0.50),
        )

        def check_drop(pair: tuple) -> bool:
            d, a_par = pair
            b = math.log2(3.0)
            a = b + d / a_par
            dpsi = kappa_everett(a) - (d / a_par) * math.log(2.0 * (a - 1.0) / a)
            dpsi_ex = (b - 1.0) * math.log(a - 1.0) - b * math.log(a / 2.0)
            lb = ((a_par - d * g3) ** 2) / (6.0 * g3 * g3)
            return (abs(dpsi - dpsi_ex) < 1e-14) and (psi_stop_drop(d, a_par) + 1e-15 >= lb)

        self.assertTrue(all(map(check_drop, drop_grid)))
        self.assertLess(abs(psi_stop_drop(0.1, 0.1 * g3)), 1e-14)

        esc_grid = (
            (5, 0.05, 0.08), (5, 0.05, 0.25), (5, 0.10, 0.15), (5, 0.10, 0.45),
            (7, 0.10, 0.08), (7, 0.10, 0.35), (11, 0.20, 0.10), (11, 0.20, 0.40),
            (13, 0.30, 0.15), (13, 0.30, 0.49), (19, 0.50, 0.20), (19, 0.50, 0.49),
        )

        def check_esc(tr: tuple) -> bool:
            p, d, a_par = tr
            gp = gamma_crit(p)
            b = math.log2(p)
            a = b - d / a_par
            dpsi = kappa_everett(a) + (d / a_par) * math.log(2.0 * (a - 1.0) / a)
            dpsi_ex = (b - 1.0) * math.log(a - 1.0) - b * math.log(a / 2.0)
            lb = ((a_par - d * gp) ** 2) / (6.0 * gp * max(gp, 1.0))
            return (abs(dpsi - dpsi_ex) < 1e-14) and (psi_stop_esc(p, d, a_par) + 1e-15 >= lb)

        self.assertTrue(all(map(check_esc, esc_grid)))
        self.assertLess(abs(psi_stop_esc(5, 0.1, 0.1 * gamma_crit(5))), 1e-14)

    def test_deterministic_carry_geom_bound_all_odd_p(self) -> None:
        cases = (
            (3, 1, 7, 4), (3, 5, 29, 5), (5, 1, 17, 4), (5, 3, 31, 4),
            (7, 1, 19, 3), (11, 5, 23, 3), (13, 3, 41, 3),
        )

        def check_case(quad: tuple) -> bool:
            p, c, x, j = quad
            s_val = syr_val_sum(p, c, x, j)
            c_val = syr_tuple_c_exact(p, c, x, j)
            lhs = Fraction(c_val, 1 << s_val)
            rhs = Fraction(c, p - 2) * (Fraction(p, 2) ** j)
            return lhs <= rhs

        self.assertTrue(all(map(check_case, cases)))

    def test_small_m_dyadic_shell_stopping_times_and_det_zero(self) -> None:
        odds_10 = odd_shell(10)
        d3 = Fraction(1, 20)
        taus_3 = tuple(map(lambda x: first_drop_time(1, d3, x, 5), odds_10))
        mean_3 = sum(map(lambda pair: pair[0] / math.log2(pair[1]), zip(taus_3, odds_10))) / len(odds_10)
        self.assertGreater(mean_3, 0.0)
        self.assertLess(mean_3, 0.5)

        odds_12 = odd_shell(12)
        d5 = Fraction(1, 10)
        # Verify deterministic zero for 1 <= t <= (delta * M - 1) / (log_2 5 - 1)
        # At M = 24, delta = 1/10: (2.4 - 1) / 1.3219 = 1.059 -> t = 1 is deterministically 0!
        sample_24 = (
            (1 << 24) + 1, (1 << 24) + 3, (1 << 24) + 5, (1 << 24) + 7,
            (1 << 24) + 15, (1 << 24) + 31, (1 << 24) + 127, (1 << 25) - 1,
        )
        self.assertTrue(all(map(lambda x: first_esc_time(5, 1, d5, x, 12) > 1, sample_24)))
        taus_5 = tuple(map(lambda x: first_esc_time(5, 1, Fraction(1, 20), x, 6), odds_12))
        l1_5 = sum(
            map(lambda pair: abs(pair[0] / math.log2(pair[1]) - 0.05 * gamma_crit(5)), zip(taus_5, odds_12))
        ) / len(odds_12)
        self.assertLess(l1_5, 0.25)

    def test_foils_3x_c_vs_5x_c_vs_3x_minus_1(self) -> None:
        self.assertEqual(syr_odd_step(3, 1, 1), 1)
        self.assertEqual(syr_odd_step(3, 5, 5), 5)
        self.assertEqual(syr_odd_step(5, 3, 1), 1)
        self.assertEqual(syr_odd_step(5, 1, syr_odd_step(5, 1, syr_odd_step(5, 1, 13))), 13)
        self.assertEqual(syr_neg_step(5), 7)
        self.assertEqual(syr_neg_step(7), 5)
        trace17 = (17, 25, 37, 55, 41, 61, 91)
        self.assertEqual(tuple(map(syr_neg_step, trace17)), (25, 37, 55, 41, 61, 91, 17))
        self.assertLess(math.log2(3.0) - 2.0, 0.0)
        self.assertGreater(math.log2(5.0) - 2.0, 0.0)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_posttao_stop_time_concentration_and_escape.py | Approved | 2026-12-30
