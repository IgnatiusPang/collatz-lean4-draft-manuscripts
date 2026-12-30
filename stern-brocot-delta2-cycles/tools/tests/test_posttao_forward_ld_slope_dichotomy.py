"""Dual-interpreter exact `Fraction` tests for `PT #312` (`OddCForwardLargeDeviationSlopeDichotomyCore`)."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from math import comb
from pathlib import Path
from typing import Callable, Tuple
import unittest

from . import TOOLS_DIR

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_posttao_forward_ld_slope_dichotomy.py"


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


def _halve_step(p: int, c: int, n: int) -> int:
    return (p * n + c) // 2 if n % 2 == 1 else n // 2


def _odd_steps_in_halvings(p: int, c: int, s: int, n: int) -> int:
    def _rec(rem: int, cur: int, acc: int) -> int:
        if rem == 0:
            return acc
        return _rec(rem - 1, _halve_step(p, c, cur), acc + (cur % 2))

    return _rec(s, n, 0)


def _iroot_floor(n: int, d: int) -> int:
    if n <= 1:
        return n
    hi = 1 << ((n.bit_length() + d - 1) // d + 1)

    def _bisect(a: int, b: int) -> int:
        if a >= b:
            return a
        mid = (a + b + 1) // 2
        return _bisect(mid, b) if (mid ** d) <= n else _bisect(a, mid - 1)

    return _bisect(0, hi)


def _iroot_ceil(n: int, d: int) -> int:
    if n <= 1:
        return n
    hi = 1 << ((n.bit_length() + d - 1) // d + 1)

    def _bisect(a: int, b: int) -> int:
        if a >= b:
            return a
        mid = (a + b) // 2
        return _bisect(a, mid) if (mid ** d) >= n else _bisect(mid + 1, b)

    return _bisect(1, hi)


def _rat_lower_pow(x: Fraction, num: int, den: int, scale: int = 1000000) -> Fraction:
    """Greatest `m / scale` with `(m / scale)^den <= x^num`."""
    rhs_num = (x.numerator ** num) * (scale ** den)
    rhs_den = x.denominator ** num
    target = rhs_num // rhs_den
    res = Fraction(_iroot_floor(target, den), scale)
    assert _pow_frac(res, den) <= _pow_frac(x, num)
    return res


def _rat_upper_pow(x: Fraction, num: int, den: int, scale: int = 1000000) -> Fraction:
    """Least `m / scale` with `(m / scale)^den >= x^num`."""
    rhs_num = (x.numerator ** num) * (scale ** den)
    rhs_den = x.denominator ** num
    target = (rhs_num + rhs_den - 1) // rhs_den
    res = Fraction(_iroot_ceil(target, den), scale)
    assert _pow_frac(res, den) >= _pow_frac(x, num)
    return res


def _count_if(items: range, pred: Callable[[int], bool]) -> int:
    return reduce(lambda acc, i: acc + (1 if pred(i) else 0), items, 0)


def _odds_in_Icc(n_max: int) -> Tuple[int, ...]:
    return tuple(filter(lambda x: x % 2 == 1, range(1, n_max + 1)))


def _nat_log2(n: int) -> int:
    return n.bit_length() - 1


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


class TestPostTaoForwardLDSlopeDichotomy(unittest.TestCase):
    def test_ast_zero_loop_and_no_em_dash_forward_ld_slope_dichotomy(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertEqual(src.count("\u2014"), 0)
        tree = ast.parse(src, filename=str(_SELF_PATH))
        self.assertEqual(_forbidden_ast_nodes(tree), ())

    def test_affine_identity_and_halving_equivalence(self) -> None:
        def _check_case(p: int, c: int, x: int, k: int) -> None:
            xk, sk, ck = _syr_iter(p, c, x, k)
            self.assertEqual((1 << sk) * xk, (p ** k) * x + ck)
            self.assertEqual(xk % 2, 1)
            self.assertGreaterEqual(sk, k)

            def _check_s0(s0: int) -> None:
                lhs = s0 <= sk
                rhs = _odd_steps_in_halvings(p, c, s0, x) <= k
                self.assertEqual(lhs, rhs)

            list(map(_check_s0, range(0, sk + 3)))

        cases = reduce(
            lambda acc, p: acc
            + reduce(
                lambda a2, c: a2
                + reduce(
                    lambda a3, x: a3 + tuple(map(lambda k: (p, c, x, k), range(0, 5))),
                    (1, 3, 5, 7, 13, 19),
                    (),
                ),
                (1, 3, 5, 7),
                (),
            ),
            (3, 5, 7),
            (),
        )
        list(map(lambda t: _check_case(t[0], t[1], t[2], t[3]), cases))

    def test_prefix_stopping_cylinder_bijection(self) -> None:
        def _check_one(p: int, c: int, k: int, s0: int) -> None:
            m = 1 << (s0 - 1)
            obs_ge = _count_if(range(m), lambda i: _syr_iter(p, c, 2 * i + 1, k)[1] >= s0)
            exp_ge = reduce(lambda a, j: a + comb(s0 - 1, j), range(k), 0)
            self.assertEqual(obs_ge, exp_ge)
            obs_lt = _count_if(range(m), lambda i: _syr_iter(p, c, 2 * i + 1, k)[1] < s0)
            exp_lt = reduce(lambda a, j: a + comb(s0 - 1, j), range(k, s0), 0)
            self.assertEqual(obs_lt, exp_lt)

        cases = reduce(
            lambda acc, p: acc
            + reduce(
                lambda a2, c: a2
                + reduce(
                    lambda a3, k: a3 + tuple(map(lambda d: (p, c, k, k + d), range(0, 4))),
                    (1, 2, 3, 4),
                    (),
                ),
                (1, 3, 5),
                (),
            ),
            (3, 5, 7),
            (),
        )
        list(map(lambda t: _check_one(t[0], t[1], t[2], t[3]), cases))

    def test_finite_n_tail_bounds_and_chernoff(self) -> None:
        def _check_n(p: int, c: int, k: int, s0: int, n_max: int) -> None:
            odds = _odds_in_Icc(n_max)
            obs_ge = reduce(lambda a, x: a + (1 if _syr_iter(p, c, x, k)[1] >= s0 else 0), odds, 0)
            obs_lt = reduce(lambda a, x: a + (1 if _syr_iter(p, c, x, k)[1] < s0 else 0), odds, 0)
            m = 1 << (s0 - 1)
            bin_ge = reduce(lambda a, j: a + comb(s0 - 1, j), range(k), 0)
            bin_lt = reduce(lambda a, j: a + comb(s0 - 1, j), range(k, s0), 0)
            self.assertLessEqual(Fraction(obs_ge), Fraction(n_max * bin_ge, m))
            self.assertLessEqual(Fraction(obs_lt), Fraction(n_max * bin_lt, m))

        cases = (
            (3, 1, 2, 3, 8),
            (3, 1, 2, 3, 9),
            (3, 5, 2, 4, 16),
            (3, 5, 2, 4, 33),
            (5, 1, 2, 3, 8),
            (5, 3, 3, 5, 32),
            (5, 3, 3, 5, 45),
        )
        list(map(lambda t: _check_n(*t), cases))

        def _check_chernoff(n: int, k: int) -> None:
            lo_sum = Fraction(reduce(lambda a, j: a + comb(n, j), range(k), 0))
            hi_sum = Fraction(reduce(lambda a, j: a + comb(n, j), range(k, n + 1), 0))
            list(
                map(
                    lambda s: self.assertLessEqual(
                        lo_sum, _pow_frac(1 + s, n) * s / _pow_frac(s, k)
                    ),
                    (Fraction(1, 2), Fraction(3, 5), Fraction(4, 5)),
                )
            )
            list(
                map(
                    lambda t: self.assertLessEqual(
                        hi_sum, _pow_frac(1 + t, n) / _pow_frac(t, k)
                    ),
                    (Fraction(4, 3), Fraction(3, 2)),
                )
            )

        list(
            map(
                lambda nk: _check_chernoff(nk[0], nk[1]),
                ((3, 1), (4, 2), (6, 2), (8, 3), (10, 4)),
            )
        )

    def test_exact_rational_pt312_certificates(self) -> None:
        self.assertGreaterEqual(_pow_frac(Fraction(625, 512), 4), Fraction(2))
        rho5 = _pow_frac(Fraction(9, 10), 9) * _pow_frac(Fraction(5, 4), 4)
        self.assertLessEqual(_pow_frac(rho5, 16), Fraction(1, 2))
        self.assertLessEqual(_pow_frac(rho5, 20), Fraction(1, 2))
        lhs_b = _pow_frac(Fraction(4, 5), 27) * _pow_frac(Fraction(5, 3), 10)
        self.assertLessEqual(_pow_frac(lhs_b, 5), Fraction(1, 64))
        self.assertLessEqual(_pow_frac(Fraction(3, 4), 5) * _pow_frac(Fraction(5, 4), 4), Fraction(1))
        self.assertLessEqual(_pow_frac(Fraction(81, 128), 5), Fraction(1, 8))
        rho3_lo = _pow_frac(Fraction(7, 6), 7) * _pow_frac(Fraction(3, 4), 4)
        self.assertLessEqual(_pow_frac(rho3_lo, 10), Fraction(1, 2))
        self.assertLessEqual(_pow_frac(Fraction(27, 32), 5), Fraction(1, 2))
        self.assertLessEqual(_pow_frac(Fraction(4, 3), 7) * _pow_frac(Fraction(3, 5), 4), Fraction(1))
        self.assertLessEqual(_pow_frac(Fraction(3, 4), 5), Fraction(1, 4))
        self.assertLessEqual(Fraction(81, 128), _pow_frac(Fraction(9, 10), 4))
        self.assertLessEqual(Fraction(2), _pow_frac(Fraction(3, 2), 15))
        self.assertEqual(Fraction(1, 48) + Fraction(1, 20), Fraction(17, 240))
        self.assertEqual(Fraction(3, 40) - Fraction(1, 20), Fraction(1, 40))

    def test_headline_inequalities_finite_n(self) -> None:
        def _check_n_c(n_max: int, c: int) -> None:
            k = _nat_log2(n_max) // 3
            odds = _odds_in_Icc(n_max)
            fn = Fraction(n_max)
            n_1_48_lo = _rat_lower_pow(fn, 1, 48)
            n_191_192_lo = _rat_lower_pow(fn, 191, 192)
            n_24_25_lo = _rat_lower_pow(fn, 24, 25)
            n_1_20_hi = _rat_upper_pow(fn, 1, 20)
            n_1_40_lo = _rat_lower_pow(fn, 1, 40)
            n_3_40_hi = _rat_upper_pow(fn, 3, 40)
            n_119_120_lo = _rat_lower_pow(fn, 119, 120)
            n_99_100_lo = _rat_lower_pow(fn, 99, 100)
            n_17_240_hi = _rat_upper_pow(fn, 17, 240)

            bad5 = reduce(
                lambda a, x: a
                + (1 if Fraction(_syr_iter(5, c, x, k)[0]) <= Fraction(1, 4) * x * n_1_48_lo else 0),
                odds,
                0,
            )
            self.assertLessEqual(Fraction(bad5), Fraction(2) * n_191_192_lo)

            bad3 = reduce(
                lambda a, x: a
                + (
                    1
                    if Fraction(2 * x) / n_1_20_hi + Fraction(3 * c) * n_1_40_lo
                    < Fraction(_syr_iter(3, c, x, k)[0])
                    else 0
                ),
                odds,
                0,
            )
            self.assertLessEqual(Fraction(bad3), Fraction(3) * n_119_120_lo + Fraction(k) * n_99_100_lo)

            bad_ratio = reduce(
                lambda a, x: a
                + (
                    1
                    if (
                        Fraction(3 * c) * n_3_40_hi <= Fraction(x)
                        and Fraction(_syr_iter(5, c, x, k)[0])
                        <= Fraction(1, 12) * n_17_240_hi * Fraction(_syr_iter(3, c, x, k)[0])
                    )
                    else 0
                ),
                odds,
                0,
            )
            self.assertLessEqual(
                Fraction(bad_ratio),
                Fraction(2) * n_191_192_lo + Fraction(3) * n_119_120_lo + Fraction(k) * n_99_100_lo,
            )

            def _check_b(b_lim: int) -> None:
                if n_max < max(16, 4 * b_lim * b_lim):
                    return
                hits = reduce(
                    lambda a, x: a
                    + (1 if any(map(lambda t: _syr_iter(5, c, x, t)[0] <= b_lim, range(k + 1))) else 0),
                    odds,
                    0,
                )
                self.assertLessEqual(Fraction(hits), Fraction(b_lim + 1) * n_24_25_lo)

            list(map(_check_b, (1, 2, 4)))

        cases = reduce(
            lambda acc, n_max: acc + tuple(map(lambda c: (n_max, c), (1, 3, 5, 7))),
            (16, 64, 256),
            (),
        )
        list(map(lambda nc: _check_n_c(nc[0], nc[1]), cases))

    def test_nonvacuity_and_foil_witnesses(self) -> None:
        self.assertEqual(_syr_iter(3, 5, 1, 1)[0], 1)
        self.assertEqual(_syr_iter(3, 5, 5, 1)[0], 5)
        self.assertEqual(_syr_iter(3, 5, 19, 3)[0], 19)
        self.assertEqual(_syr_iter(3, 5, 23, 3)[0], 23)
        self.assertEqual(_syr_iter(5, 1, 1, 2)[0], 1)
        self.assertEqual(_syr_iter(5, 1, 13, 3)[0], 13)
        self.assertEqual(_syr_iter(5, 3, 1, 1)[0], 1)
        self.assertEqual(_syr_iter(5, 3, 7, 1)[0], 19)
        self.assertEqual(_syr_iter(5, 13, 7, 2)[0], 7)
        list(
            map(
                lambda x: (
                    self.assertEqual(_syr_step(3, 3, 3 * x)[0], 3 * _syr_step(3, 1, x)[0]),
                    self.assertEqual(_syr_step(5, 5, 5 * x)[0], 5 * _syr_step(5, 1, x)[0]),
                ),
                (1, 3, 5, 7, 11, 19, 23),
            )
        )


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_posttao_forward_ld_slope_dichotomy.py | Approved | 2026-12-28
