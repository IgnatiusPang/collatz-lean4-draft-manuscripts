"""Dual-interpreter exact `Fraction` tests for `PT #314` (`OddCKorecOptimalScalingCore`)."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from math import comb, log
from pathlib import Path
from typing import Callable, Tuple
import unittest

try:
    from . import TOOLS_DIR
except ImportError:
    TOOLS_DIR = Path(__file__).resolve().parents[1]

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_posttao_korec_optimal_scaling.py"


def _pow_frac(base: Fraction, exp: int) -> Fraction:
    return reduce(lambda acc, _i: acc * base, range(exp), Fraction(1))


def _v2(n: int) -> int:
    def _rec(m: int, acc: int) -> int:
        return acc if m % 2 == 1 else _rec(m // 2, acc + 1)

    assert n > 0
    return _rec(n, 0)


def _syr_step(p: int, c: int, x: int) -> Tuple[int, int]:
    y = p * x + c
    v = _v2(y)
    return y >> v, v


def _syr_iter(p: int, c: int, x: int, k: int) -> Tuple[int, int, int]:
    """Return `(x_k, S_k, C_k)` satisfying `2^{S_k} * x_k = p^k * x + C_k`."""

    def _rec(cur: int, s_sum: int, c_acc: int, rem: int) -> Tuple[int, int, int]:
        if rem == 0:
            return cur, s_sum, c_acc
        nxt, v = _syr_step(p, c, cur)
        return _rec(nxt, s_sum + v, p * c_acc + c * (1 << s_sum), rem - 1)

    return _rec(x, 0, 0, k)


def _nat_log2(n: int) -> int:
    return n.bit_length() - 1


def _ceil_frac(q: Fraction) -> int:
    return -((-q.numerator) // q.denominator)


def _floor_frac(q: Fraction) -> int:
    return q.numerator // q.denominator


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


class TestPostTaoKorecOptimalScaling(unittest.TestCase):
    def test_ast_zero_loop_and_no_em_dash_korec_optimal_scaling(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertEqual(src.count("\u2014"), 0)
        tree = ast.parse(src, filename=str(_SELF_PATH))
        self.assertEqual(_forbidden_ast_nodes(tree), ())

    def test_kl_bounds_and_elementary_inequalities(self) -> None:
        deltas = (
            Fraction(1, 100),
            Fraction(1, 50),
            Fraction(1, 20),
            Fraction(1, 10),
            Fraction(1, 8),
            Fraction(1, 5),
            Fraction(1, 4),
        )

        def _check_d(d: Fraction) -> None:
            df = float(d)
            f_val = (2.0 + df) * log((2.0 + df) / 2.0) - (1.0 + df) * log(1.0 + df)
            g_val = (2.0 - df) * log((2.0 - df) / 2.0) - (1.0 - df) * log(1.0 - df)
            self.assertLessEqual(f_val, -(df * df) / 6.0)
            self.assertLessEqual(g_val, -(df * df) / 4.0)
            self.assertLessEqual(
                (2.0 + df) / (2.0 * (1.0 + df)),
                1.0 - 2.0 * df / 5.0 + 1e-15,
            )
            self.assertLessEqual(
                (2.0 + df) / (2.0 * (1.0 + df)),
                2.0 ** (-df / 3.0),
            )
            s = Fraction(1, 1) / (Fraction(1, 1) + d)
            pref_hi = s * _pow_frac(Fraction(2, 1) / (Fraction(1, 1) + s), 2)
            self.assertEqual(
                pref_hi,
                (Fraction(4, 1) * (Fraction(1, 1) + d)) / _pow_frac(Fraction(2, 1) + d, 2),
            )
            self.assertLess(pref_hi, Fraction(1, 1))
            u = (Fraction(2, 1) - d) / (Fraction(2, 1) * (Fraction(1, 1) - d))
            self.assertEqual(Fraction(2, 1) * u - Fraction(1, 1), Fraction(1, 1) / (Fraction(1, 1) - d))
            self.assertGreaterEqual(u, Fraction(1, 1) + d / 2)
            self.assertLessEqual(2.0 ** (df / 2.0), float(u) + 1e-15)

        list(map(_check_d, deltas))

    def test_exact_integer_and_rational_four_fifths_constants(self) -> None:
        self.assertLess(3 ** 4, 2 ** 7)
        self.assertLess(2 ** 4, 3 ** 3)
        self.assertLess(3 ** 4 * 2 * (10 ** 4), (9 ** 4) * (4 ** 4))
        self.assertGreater(5 ** 4, 2 ** 9)
        self.assertLess(3 ** 13, 2 ** 21)
        self.assertLess(3 ** 52, 2 ** 83)
        self.assertLessEqual(3 ** 250, 2 ** 397)

        self.assertEqual(Fraction(397, 250) - Fraction(199, 100), Fraction(-201, 500))
        self.assertEqual(Fraction(201, 500) * Fraction(100, 201), Fraction(1, 5))
        self.assertEqual(Fraction(201, 500) * Fraction(301, 201), Fraction(301, 500))
        self.assertLess(Fraction(301, 500), Fraction(1, 1))
        self.assertEqual((Fraction(2, 1) + Fraction(1, 100)) * Fraction(100, 201), Fraction(1, 1))
        self.assertEqual(_c_harm(Fraction(8, 1), Fraction(2, 1), Fraction(1, 121000)), Fraction(117129936000, 1))

        def _check_eta(eta: Fraction) -> None:
            d_sh = eta * eta / 24
            expected = Fraction(384, 1) / (eta * eta) + Fraction(4608, 1) / _pow_frac(eta, 4)
            self.assertEqual(_c_harm(Fraction(8, 1), Fraction(2, 1), d_sh), expected)
            self.assertLess(Fraction(2, 1) * (Fraction(1, 1) - eta) / 2 + eta * (Fraction(1, 1) - eta) / 2, Fraction(1, 1))

        list(map(_check_eta, (Fraction(1, 4), Fraction(1, 8), Fraction(1, 16), Fraction(1, 100))))

        list(
            map(
                lambda k: self.assertLessEqual(_ceil_frac(Fraction(199 * k, 100)), _floor_frac(Fraction(201 * k, 100))),
                range(50, 301),
            )
        )
        self.assertGreaterEqual((100 * 101) // 201, 50)
        self.assertLess(2.0 ** (101.0 / 121000.0), 2.0)

    def test_exact_fraction_binomial_chernoff(self) -> None:
        cases = (
            (20, Fraction(1, 4)),
            (40, Fraction(1, 5)),
            (50, Fraction(1, 8)),
            (60, Fraction(1, 10)),
            (80, Fraction(1, 100)),
        )

        def _check_case(kd: Tuple[int, Fraction]) -> None:
            k, d = kd
            s_hi = _floor_frac((Fraction(2, 1) + d) * k)
            s_lo = _ceil_frac((Fraction(2, 1) - d) * k)
            self.assertLessEqual(k, s_hi)
            self.assertLessEqual(k, s_lo)
            p_hi = Fraction(
                reduce(lambda a, j: a + comb(s_hi - 1, j), range(k), 0),
                1 << (s_hi - 1),
            )
            p_lo = Fraction(
                reduce(lambda a, j: a + comb(s_lo - 1, j), range(k, s_lo), 0),
                1 << (s_lo - 1),
            )
            df = float(d)
            self.assertLessEqual(float(p_hi), 2.0 ** (-(df * df * k / 6.0)))
            self.assertLessEqual(float(p_lo), 2.0 ** (-(df * df * k / 4.0)))

        list(map(_check_case, cases))

    def test_exact_affine_identity_and_multi_prime_witnesses(self) -> None:
        def _check_orbit(pcx: Tuple[int, int, int]) -> None:
            p, c, x = pcx
            xk, sk, ck = _syr_iter(p, c, x, 5)
            self.assertEqual((1 << sk) * xk, (p ** 5) * x + ck)
            self.assertEqual(xk % 2, 1)
            self.assertGreater(ck, 0)

        cases = (
            (3, 1, 5),
            (3, 3, 7),
            (3, 5, 11),
            (3, 7, 13),
            (5, 1, 3),
            (5, 3, 9),
            (7, 1, 5),
            (11, 1, 7),
            (13, 1, 9),
        )
        list(map(_check_orbit, cases))

        # Fixed-point foil witnesses: 1 is fixed for 3x+1, 1 for 5x+3, 5 for 3x+5? Check exact ones
        self.assertEqual(_syr_step(3, 1, 1), (1, 2))
        self.assertEqual(_syr_step(5, 3, 1), (1, 3))
        self.assertEqual(_syr_step(3, 5, 5), (5, 2))
        self.assertEqual(_syr_step(5, 1, 13), (33, 1))
        self.assertEqual(_syr_iter(5, 1, 13, 3)[0], 13)
        self.assertEqual(_syr_step(7, 1, 1), (1, 3))
        self.assertEqual(_syr_step(11, 5, 1), (1, 4))
        self.assertEqual(_syr_step(13, 3, 1), (1, 4))

    def test_finite_n_two_sided_tail_and_nodip_scan(self) -> None:
        N = 511
        odds = _odds_in_range(1, N)
        k = 2
        d = Fraction(1, 4)
        s_lo = _ceil_frac((Fraction(2, 1) - d) * k)
        s_hi = _floor_frac((Fraction(2, 1) + d) * k)
        self.assertLessEqual(s_hi, _nat_log2(N))
        self.assertLessEqual(s_lo, _nat_log2(N))

        def _check_pc(pc: Tuple[int, int]) -> None:
            p, c = pc
            hi_cnt = _count_if(odds, lambda x: _syr_iter(p, c, x, k)[1] >= s_hi)
            lo_cnt = _count_if(odds, lambda x: _syr_iter(p, c, x, k)[1] < s_lo)
            self.assertLessEqual(hi_cnt, N * (2.0 ** (-(float(d) ** 2 * k / 6.0))))
            self.assertLessEqual(lo_cnt, N * (2.0 ** (-(float(d) ** 2 * k / 4.0))))

        list(map(_check_pc, ((3, 1), (3, 5), (5, 1), (7, 3), (11, 1), (13, 5))))

    def test_korec_phase_transition_and_gap_closure(self) -> None:
        log4_3 = log(3.0) / log(4.0)
        log4_5 = log(5.0) / log(4.0)
        self.assertLess(log4_3, 1.0)
        self.assertGreater(log4_5, 1.0)
        self.assertGreater(7.0 / 8.0 - log4_3, 1.0 / 13.0)
        gap_closed_pct = 100.0 * (0.95 - 0.80) / (0.95 - log4_3)
        self.assertGreater(gap_closed_pct, 95.0)
        self.assertLess(gap_closed_pct, 95.5)
        fold_reduction = (0.95 - log4_3) / (0.80 - log4_3)
        self.assertGreater(fold_reduction, 20.9)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_posttao_korec_optimal_scaling.py | Approved | 2026-12-28
