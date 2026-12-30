"""Dual-interpreter exact `Fraction` tests for `PT #315` (`OddCTrajectoryTubeAndTerrasCore`)."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from math import comb, exp, log, log2
from pathlib import Path
from typing import Callable, Tuple
import unittest

try:
    from . import TOOLS_DIR
except ImportError:
    TOOLS_DIR = Path(__file__).resolve().parents[1]

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_posttao_trajectory_tube_and_terras.py"


def _pow_frac(base: Fraction, exp_n: int) -> Fraction:
    return reduce(lambda acc, _i: acc * base, range(exp_n), Fraction(1))


def _v2(n: int) -> int:
    def _rec(m: int, acc: int) -> int:
        return acc if m % 2 == 1 else _rec(m // 2, acc + 1)

    assert n > 0
    return _rec(n, 0)


def _syr_step(p: int, c: int, x: int) -> Tuple[int, int]:
    y = p * x + c
    v = _v2(y)
    return y >> v, v


def _syr_vec(p: int, c: int, x: int, k: int) -> Tuple[int, int, Tuple[int, ...]]:
    """Return `(x_k, S_k, valVec)` after `k` accelerated odd Syracuse steps."""

    def _rec(cur: int, s_sum: int, vec: Tuple[int, ...], rem: int) -> Tuple[int, int, Tuple[int, ...]]:
        if rem == 0:
            return cur, s_sum, vec
        nxt, v = _syr_step(p, c, cur)
        return _rec(nxt, s_sum + v, vec + (v,), rem - 1)

    return _rec(x, 0, (), k)


def _halve_step(p: int, c: int, n: int) -> Tuple[int, int]:
    if n % 2 == 1:
        return (p * n + c) // 2, 1
    return n // 2, 0


def _halve_iter(p: int, c: int, n: int, s: int) -> Tuple[int, int]:
    """Return `(n_s, odd_steps)` after `s` single-bit halvings."""

    def _rec(cur: int, k_acc: int, rem: int) -> Tuple[int, int]:
        if rem == 0:
            return cur, k_acc
        nxt, dk = _halve_step(p, c, cur)
        return _rec(nxt, k_acc + dk, rem - 1)

    return _rec(n, 0, s)


def _floor_float(x: float) -> int:
    q = int(x)
    return q - 1 if float(q) > x else q


def _ceil_float(x: float) -> int:
    q = int(x)
    return q + 1 if float(q) < x else q


def _kappa_everett(a: float) -> float:
    return (a - 1.0) * log(a - 1.0) - a * log(a / 2.0)


def _binary_entropy(p: float) -> float:
    return -(p * log2(p) + (1.0 - p) * log2(1.0 - p))


def _c_harm(c0: Fraction, c1: Fraction, delta_sh: Fraction) -> Fraction:
    inv = Fraction(2, 1) / delta_sh
    return c0 * inv + c1 * inv * inv


def _odds_in_range(lo: int, hi_incl: int) -> Tuple[int, ...]:
    return tuple(filter(lambda x: x % 2 == 1, range(lo, hi_incl + 1)))


def _count_if(items: Tuple[int, ...], pred: Callable[[int], bool]) -> int:
    return reduce(lambda acc, x: acc + (1 if pred(x) else 0), items, 0)


def _forbidden_ast_nodes(tree: ast.AST) -> Tuple[str, ...]:
    bad_types = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    return tuple(
        map(
            lambda node: type(node).__name__,
            filter(lambda node: isinstance(node, bad_types), ast.walk(tree)),
        )
    )


class TestPostTaoTrajectoryTubeAndTerras(unittest.TestCase):
    def test_ast_zero_loop_and_no_em_dash_trajectory_tube_and_terras(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertEqual(src.count("\u2014"), 0)
        tree = ast.parse(src, filename=str(_SELF_PATH))
        self.assertEqual(_forbidden_ast_nodes(tree), ())

    def test_two_stage_and_multi_stage_affine_bijection_and_bit_conservation(self) -> None:
        cases = (
            (3, 1, 5, 3, 4),
            (3, 5, 7, 2, 3),
            (5, 1, 3, 3, 3),
            (5, 3, 9, 2, 4),
            (7, 1, 5, 2, 3),
            (11, 5, 7, 2, 3),
        )

        def _check_case(item: Tuple[int, int, int, int, int]) -> None:
            p, c, x0, k1, s2 = item
            y0, s1, v1 = _syr_vec(p, c, x0, k1)
            mod2 = 1 << s2

            def _check_m(m: int) -> int:
                xm = x0 + (1 << (s1 + 1)) * m
                ym, sm, vm = _syr_vec(p, c, xm, k1)
                self.assertEqual(vm, v1)
                self.assertEqual(sm, s1)
                self.assertEqual(ym, y0 + 2 * (p ** k1) * m)
                return ((y0 - 1) // 2 + (p ** k1) * m) % mod2

            images = tuple(map(_check_m, range(mod2)))
            self.assertEqual(len(set(images)), mod2)

            # Halving-map affine shift and bijection mod 2^s2
            yh0, kh1 = _halve_iter(p, c, x0, s1)

            def _check_hm(m: int) -> int:
                xm = x0 + (1 << s1) * m
                ym, km = _halve_iter(p, c, xm, s1)
                self.assertEqual(km, kh1)
                self.assertEqual(ym, yh0 + (p ** kh1) * m)
                return ym % mod2

            himages = tuple(map(_check_hm, range(mod2)))
            self.assertEqual(len(set(himages)), mod2)

            # Multi-stage concatenation equivalence (3 stages: k1, 2, 1)
            y_full, s_full, v_full = _syr_vec(p, c, x0, k1 + 3)
            y_a, s_a, v_a = _syr_vec(p, c, x0, k1)
            y_b, s_b, v_b = _syr_vec(p, c, y_a, 2)
            y_c, s_c, v_c = _syr_vec(p, c, y_b, 1)
            self.assertEqual(v_full, v_a + v_b + v_c)
            self.assertEqual(s_full, s_a + s_b + s_c)
            self.assertEqual(y_full, y_c)
            x_alt = x0 + (1 << (s_full + 1)) * 3
            _, _, v_alt = _syr_vec(p, c, x_alt, k1 + 3)
            self.assertEqual(v_alt, v_full)
            self.assertEqual((x_alt - x0) % (1 << (s_full + 1)), 0)

        list(map(_check_case, cases))

    def test_kappa_everett_properties_and_binary_entropy_identity(self) -> None:
        self.assertAlmostEqual(_kappa_everett(2.0), 0.0, places=15)

        def _check_a(a: float) -> None:
            rhs = a * log(2.0) * (1.0 - _binary_entropy(1.0 / a))
            self.assertAlmostEqual(_kappa_everett(a), rhs, places=14)
            if abs(a - 2.0) > 1e-12:
                self.assertGreater(_kappa_everett(a), 0.0)

        list(map(_check_a, (1.2, 1.5, log2(3.0), 1.85, 2.0, log2(5.0), log2(7.0), log2(11.0), log2(101.0))))

        # Strict monotonicity on (1, 2] and [2, inf)
        self.assertGreater(_kappa_everett(1.3), _kappa_everett(1.5))
        self.assertGreater(_kappa_everett(1.5), _kappa_everett(log2(3.0)))
        self.assertLess(_kappa_everett(log2(5.0)), _kappa_everett(log2(7.0)))
        self.assertLess(_kappa_everett(log2(7.0)), _kappa_everett(log2(11.0)))
        self.assertLess(_kappa_everett(log2(11.0)), _kappa_everett(log2(101.0)))

        # Numerical anchors matching milestone_pt315.json
        self.assertAlmostEqual(_kappa_everett(log2(3.0)), 0.054979, places=5)
        self.assertAlmostEqual(exp(-_kappa_everett(log2(3.0))), 0.946505, places=5)
        self.assertAlmostEqual(_kappa_everett(log2(5.0)), 0.022389, places=5)
        self.assertAlmostEqual(_kappa_everett(log2(7.0)), 0.117747, places=5)
        gamma3 = 1.0 / (2.0 - log2(3.0))
        self.assertAlmostEqual(1.0 - 0.5 * (1.0 / gamma3), log(3.0) / log(4.0), places=14)

    def test_exact_fraction_terras_everett_binomial_tails(self) -> None:
        a3 = log2(3.0)
        k3 = _kappa_everett(a3)

        def _check_p3_t(t: int) -> None:
            s0 = _floor_float(t * a3) + 1
            prob = Fraction(
                reduce(lambda acc, j: acc + comb(s0 - 1, j), range(t, s0), 0),
                1 << (s0 - 1),
            )
            self.assertLessEqual(float(prob), exp(-k3 * t))

        list(map(_check_p3_t, range(1, 16)))

        def _check_p_gt5(p: int) -> None:
            ap = log2(float(p))
            kp = _kappa_everett(ap)

            def _check_t(t: int) -> None:
                s0 = _ceil_float(t * ap)
                prob = Fraction(
                    reduce(lambda acc, j: acc + comb(s0 - 1, j), range(t), 0),
                    1 << (s0 - 1),
                )
                self.assertLessEqual(float(prob), exp(-kp * t))
                self.assertLess(2.0 / ap, 1.0)

            list(map(_check_t, range(1, 12)))

        list(map(_check_p_gt5, (5, 7, 11)))

    def test_exact_tube_constants_and_c_harm_formula(self) -> None:
        expected_table = (
            (Fraction(1, 4), Fraction(75697152, 1)),
            (Fraction(1, 8), Fraction(4834996224, 1)),
            (Fraction(1, 16), Fraction(309288026112, 1)),
            (Fraction(1, 100), Fraction(18432076801920000, 1)),
        )

        def _check_row(row: Tuple[Fraction, Fraction]) -> None:
            eta, exp_val = row
            c0 = Fraction(4, 1) + Fraction(16, 1) / (eta * eta)
            c1 = Fraction(8, 1) / (eta * eta)
            d_sh = eta * eta / 24
            formula = (
                Fraction(192, 1) / (eta * eta)
                + Fraction(768, 1) / _pow_frac(eta, 4)
                + Fraction(18432, 1) / _pow_frac(eta, 6)
            )
            val = _c_harm(c0, c1, d_sh)
            self.assertEqual(val, formula)
            self.assertEqual(val, exp_val)

        list(map(_check_row, expected_table))

        # Check Lean numerical inequalities using ln 2 > 0.69
        self.assertGreater(log(2.0), 0.69)
        self.assertGreater((19.0 / 120.0) * 0.69 * 16.0, 1.0)
        self.assertGreater((5.0 / 24.0) * 0.69 * 16.0, 1.0)

    def test_empirical_finite_n_terras_everett_and_dynamical_stopping_tail(self) -> None:
        # Exact finite-N scans matching terras_everett_p3_lower_tail and p >= 5 upper escape tail
        N3 = 2000
        odds3 = _odds_in_range(1, N3)
        k3 = _kappa_everett(log2(3.0))

        def _check_p3_scan(ct: Tuple[int, int]) -> None:
            c, t = ct
            self.assertLessEqual(2 * (3 ** t), N3)
            cnt = _count_if(odds3, lambda x: (1 << _syr_vec(3, c, x, t)[1]) <= 3 ** t)
            self.assertLessEqual(cnt, N3 * exp(-k3 * t))

        list(map(_check_p3_scan, ((1, 3), (1, 5), (3, 4), (5, 5))))

        def _check_p_ge5_scan(pct: Tuple[int, int, int]) -> None:
            p, c, t = pct
            self.assertLessEqual(2 * (p ** t), N3)
            kp = _kappa_everett(log2(float(p)))
            cnt_dyn = _count_if(odds3, lambda x: _syr_vec(p, c, x, t)[0] <= x)
            cnt_val = _count_if(odds3, lambda x: p ** t <= (1 << _syr_vec(p, c, x, t)[1]))
            self.assertLessEqual(cnt_dyn, cnt_val)
            self.assertLessEqual(cnt_val, N3 * exp(-kp * t))

        list(map(_check_p_ge5_scan, ((5, 1, 3), (5, 3, 4), (7, 1, 3))))

        # Dynamical 3x+c stopping-time tail (quarter range)
        N_dyn = 4096
        odds_dyn = _odds_in_range(1, N_dyn)
        delta = 0.2
        beta = 0.5
        q = 3.0 * (2.0 ** delta) / 4.0
        self.assertLessEqual(q, 0.9)
        t_ok = 5
        self.assertLessEqual(q ** t_ok, 0.5)
        self.assertLessEqual(1 << _floor_float((2.0 + delta) * t_ok), N_dyn)
        cnt_stay = _count_if(
            odds_dyn,
            lambda x: all(map(lambda j: x <= _syr_vec(3, 1, x, j)[0], range(1, t_ok + 1))),
        )
        rhs = (
            12.0 * 1.0 * (N_dyn ** beta)
            + 2.0 * N_dyn * exp(-(delta * delta) * t_ok / 6.0)
            + t_ok * (N_dyn ** (1.0 - delta * beta / 2.0))
        )
        self.assertLessEqual(cnt_stay, rhs)

    def test_multi_prime_nonvacuity_and_foil_witnesses(self) -> None:
        self.assertLess(2 * (3 ** 8) * 4, 4 ** 8)
        self.assertLess(2 * (9 ** 7), 10 ** 7)
        self.assertEqual(_syr_step(3, 1, 1), (1, 2))
        self.assertEqual(_syr_step(3, 5, 5), (5, 2))
        self.assertEqual(_syr_step(5, 3, 1), (1, 3))
        self.assertEqual(_syr_vec(5, 1, 13, 3)[0], 13)
        self.assertEqual(_syr_step(7, 1, 1), (1, 3))
        self.assertEqual(_syr_step(11, 5, 1), (1, 4))
        self.assertEqual(_syr_step(13, 3, 1), (1, 4))
        # 3x - 1 foil fixed point at x = 1 (m = 0)
        self.assertEqual((3 * (2 * 0 + 1) - 1) // 4, 0)
        self.assertEqual((3 * 1 - 1) // 2, 1)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_posttao_trajectory_tube_and_terras.py | Approved | 2026-12-28
