"""Dual-interpreter exact `Fraction` tests for `PT #313` (`OddCUniversalPAndLogDensityCore`)."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from math import comb, gcd, log
from pathlib import Path
from typing import Callable, Tuple
import unittest

from . import TOOLS_DIR

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_posttao_universal_p_and_log_density.py"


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


def _m_p(p: int) -> int:
    return _nat_log2(p) + 1


def _d_p(p: int) -> int:
    def _rec(k: int, val: int) -> int:
        return k if val == 1 else _rec(k + 1, (val * 2) % p)

    assert p >= 3 and p % 2 == 1
    return _rec(1, 2 % p)


def _alpha_sharp(p: int) -> Fraction:
    return Fraction(1, 3) + Fraction(_m_p(p) + 2, 3 * _d_p(p))


def _delta_mono(p: int) -> Fraction:
    return Fraction(1, 3) - Fraction(2, 3 * _m_p(p))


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


def _rat_lower_pow(x: Fraction, num: int, den: int, scale: int = 1000000) -> Fraction:
    rhs_num = (x.numerator ** num) * (scale ** den)
    rhs_den = x.denominator ** num
    res = Fraction(_iroot_floor(rhs_num // rhs_den, den), scale)
    assert _pow_frac(res, den) <= _pow_frac(x, num)
    return res


def _odds_in_range(lo: int, hi_incl: int) -> Tuple[int, ...]:
    return tuple(filter(lambda x: x % 2 == 1, range(lo, hi_incl + 1)))


def _count_if(items: Tuple[int, ...], pred: Callable[[int], bool]) -> int:
    return reduce(lambda acc, x: acc + (1 if pred(x) else 0), items, 0)


def _count_tuples_sum_le(t: int, q_max: int) -> int:
    if t == 0:
        return 1
    return reduce(
        lambda acc, first: acc + _count_tuples_sum_le(t - 1, q_max - first),
        range(q_max + 1),
        0,
    )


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


class TestPostTaoUniversalPAndLogDensity(unittest.TestCase):
    def test_ast_zero_loop_and_no_em_dash_universal_p_and_log_density(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertEqual(src.count("\u2014"), 0)
        tree = ast.parse(src, filename=str(_SELF_PATH))
        self.assertEqual(_forbidden_ast_nodes(tree), ())

    def test_exact_rational_and_sum_identities(self) -> None:
        def _check_wgeom(r: Fraction, k_max: int) -> None:
            lhs = (1 - r) * reduce(lambda a, m: a + Fraction(m) * _pow_frac(r, m), range(k_max), Fraction(0))
            rhs = reduce(lambda a, m: a + _pow_frac(r, m), range(1, k_max + 1), Fraction(0)) - Fraction(k_max) * _pow_frac(r, k_max)
            self.assertEqual(lhs, rhs)
            s_val = reduce(lambda a, m: a + Fraction(m) * _pow_frac(r, m), range(k_max), Fraction(0))
            self.assertLessEqual(s_val, r / _pow_frac(1 - r, 2))

        list(map(lambda rk: _check_wgeom(rk[0], rk[1]), ((Fraction(1, 2), 6), (Fraction(2, 3), 8), (Fraction(4, 5), 5))))

        def _check_harm(c0: int, c1: int, delta: Fraction, expected: int) -> None:
            val = Fraction(c0) * (Fraction(2) / delta) + Fraction(c1) * _pow_frac(Fraction(2) / delta, 2)
            self.assertEqual(val, Fraction(expected))

        _check_harm(6, 1, Fraction(1, 120), 59040)
        _check_harm(4, 0, Fraction(1, 192), 1536)
        _check_harm(2, 0, Fraction(1, 13), 52)
        _check_harm(2, 2, Fraction(1, 9), 684)
        _check_harm(10, 1, Fraction(1, 192), 151296)

        self.assertGreaterEqual(_pow_frac(Fraction(625, 512), 4), Fraction(2))
        rho5 = _pow_frac(Fraction(9, 10), 9) * _pow_frac(Fraction(5, 4), 4)
        self.assertLessEqual(_pow_frac(rho5, 16), Fraction(1, 2))
        self.assertLessEqual(_pow_frac(Fraction(27, 32), 13), Fraction(1, 8))
        self.assertLessEqual(Fraction(2), _pow_frac(Fraction(3, 2), 13))

        list(
            map(
                lambda d: self.assertLessEqual(2.0 ** (-float(d)), 1.0 - float(d) / 2.0 + 1e-15),
                (Fraction(1, 192), Fraction(1, 120), Fraction(1, 13), Fraction(1, 9), Fraction(1, 2), Fraction(1, 1)),
            )
        )

    def test_mp_dp_alpha_sharp_and_phase_transition(self) -> None:
        self.assertEqual(_d_p(3), 2)
        self.assertEqual(_alpha_sharp(3), Fraction(1, 1))
        self.assertEqual(_d_p(5), 4)
        self.assertEqual(_alpha_sharp(5), Fraction(3, 4))
        self.assertEqual(_d_p(7), 3)
        self.assertEqual(_alpha_sharp(7), Fraction(8, 9))
        self.assertEqual(_d_p(11), 10)
        self.assertEqual(_alpha_sharp(11), Fraction(8, 15))
        self.assertEqual(_d_p(13), 12)
        self.assertEqual(_alpha_sharp(13), Fraction(1, 2))

        primes_and_odds = (5, 7, 9, 11, 13, 15, 17, 23, 31, 61, 101)

        def _check_p(p: int) -> None:
            mp = _m_p(p)
            dp = _d_p(p)
            self.assertLessEqual(p + 1, 1 << mp)
            self.assertLessEqual(mp, dp)
            self.assertEqual(pow(2, dp, p), 1)
            self.assertLessEqual(_alpha_sharp(p), Fraction(2, 3) + Fraction(2, 3 * mp))
            self.assertGreaterEqual(_delta_mono(p), Fraction(1, 9))
            self.assertLessEqual(_delta_mono(p), Fraction(1) - _alpha_sharp(p))
            self.assertLess(_delta_mono(p), Fraction(1, 3))

        list(map(_check_p, primes_and_odds))
        pairs = tuple(zip(primes_and_odds[:-1], primes_and_odds[1:]))
        list(map(lambda pq: self.assertLessEqual(_delta_mono(pq[0]), _delta_mono(pq[1])), pairs))

    def test_stars_and_bars_and_coprime_residue_uniqueness(self) -> None:
        cases = ((0, 0), (0, 5), (1, 0), (1, 6), (2, 4), (3, 3), (3, 4), (4, 3))

        def _check_sb(t: int, q_max: int) -> None:
            cnt = _count_tuples_sum_le(t, q_max)
            self.assertEqual(cnt, comb(q_max + t, t))
            self.assertLessEqual(cnt, 1 << (q_max + t))

        list(map(lambda tq: _check_sb(tq[0], tq[1]), cases))

        def _check_unique(p: int, c: int) -> None:
            dp = _d_p(p)
            odds = _odds_in_range(1, 63)

            def _check_y(y: int) -> None:
                if gcd(y, p) != 1:
                    return
                res_set = set(
                    map(
                        lambda v: v % dp,
                        filter(lambda v: ((1 << v) * y - c) % p == 0, range(1, 3 * dp + 1)),
                    )
                )
                self.assertLessEqual(len(res_set), 1)

            list(map(_check_y, odds))

        list(map(lambda pc: _check_unique(pc[0], pc[1]), ((5, 1), (5, 3), (7, 1), (7, 5), (11, 7), (13, 3))))

    def test_universal_escape_and_basin_finite_n(self) -> None:
        def _check_case(p: int, c: int, n_max: int) -> None:
            k = _nat_log2(n_max) // 3
            odds = _odds_in_range(1, n_max)
            eps = (log(p) / log(2) - 2.25) / 3.0
            n_191_192 = _rat_lower_pow(Fraction(n_max), 191, 192)
            bad_esc = _count_if(
                odds,
                lambda x: float(_syr_iter(p, c, x, k)[0]) <= (2.0 / p) * x * (n_max ** eps),
            )
            self.assertLessEqual(Fraction(bad_esc), Fraction(2) * n_191_192)

            if p >= 9:
                eps_star = (log(p) / log(2) - 3.0) / 3.0
                n_12_13 = _rat_lower_pow(Fraction(n_max), 12, 13)
                bad_star = _count_if(
                    odds,
                    lambda x: float(_syr_iter(p, c, x, k)[0]) <= (1.0 / p) * x * (n_max ** eps_star),
                )
                self.assertLessEqual(Fraction(bad_star), n_12_13)

            if gcd(p, c) == 1:
                a_sh = float(_alpha_sharp(p))

                def _check_b(b_lim: int) -> None:
                    hits = _count_if(
                        odds,
                        lambda x: any(map(lambda t: _syr_iter(p, c, x, t)[0] <= b_lim, range(k + 1))),
                    )
                    self.assertLessEqual(float(hits), float(max(b_lim, c) * (k + 1)) * (n_max ** a_sh) + 1e-9)

                list(map(_check_b, (1, 3, 7)))

        grid = reduce(
            lambda acc, p: acc
            + reduce(
                lambda a2, c: a2 + tuple(map(lambda n: (p, c, n), (16, 64, 256))),
                (1, 3, 5, 7),
                (),
            ),
            (5, 7, 9, 11, 13),
            (),
        )
        list(map(lambda t: _check_case(t[0], t[1], t[2]), grid))

    def test_intrinsic_horizon_shells_and_ratio_separation(self) -> None:
        def _check_p_c(p: int, c: int) -> None:
            eps = (log(p) / log(2) - 2.25) / 3.0

            def _check_m(m: int) -> None:
                lo = 1 << m
                hi = (1 << (m + 1)) - 1
                odds = _odds_in_range(lo, hi)
                k = m // 3
                b3 = _count_if(
                    odds,
                    lambda x: float(_syr_iter(3, c, x, k)[0]) > 2.0 * (x ** 0.95) + 6.0 * c * (x ** 0.025),
                )
                self.assertLessEqual(b3 / float(lo), (6.0 + m) * (2.0 ** (-m / 120.0)) + 1e-12)

                bp = _count_if(
                    odds,
                    lambda x: float(_syr_iter(p, c, x, k)[0]) <= (2.0 / p) * (x ** (1.0 + eps)),
                )
                self.assertLessEqual(bp / float(lo), 4.0 * (2.0 ** (-m / 192.0)) + 1e-12)

                if p >= 9:
                    es = (log(p) / log(2) - 3.0) / 3.0
                    bs = _count_if(
                        odds,
                        lambda x: float(_syr_iter(p, c, x, k)[0]) <= (1.0 / p) * (x ** (1.0 + es)),
                    )
                    self.assertLessEqual(bs / float(lo), 2.0 * (2.0 ** (-m / 13.0)) + 1e-12)

                def _check_sep(x: int) -> None:
                    if x < 36 * c * c:
                        return
                    y3 = _syr_iter(3, c, x, k)[0]
                    yp = _syr_iter(p, c, x, k)[0]
                    in_3 = float(y3) <= 2.0 * (x ** 0.95) + 6.0 * c * (x ** 0.025)
                    in_p = float(yp) > (2.0 / p) * (x ** (1.0 + eps))
                    if in_3 and in_p:
                        self.assertGreater(float(yp), (2.0 / (3.0 * p)) * (x ** (0.05 + eps)) * float(y3))

                if m <= 6:
                    list(map(_check_sep, odds))

            list(map(_check_m, range(4, 9)))

        list(map(lambda pc: _check_p_c(pc[0], pc[1]), ((5, 1), (5, 3), (7, 1), (11, 1), (13, 3))))

    def test_multi_prime_nonvacuity_and_foil_witnesses_universal_p_and_log_density(self) -> None:
        self.assertEqual(_syr_iter(7, 1, 1, 1)[0], 1)
        self.assertEqual(_syr_iter(7, 3, 3, 1)[0], 3)
        self.assertEqual(_syr_iter(7, 5, 3, 2)[0], 3)
        self.assertEqual(_syr_iter(11, 5, 1, 1)[0], 1)
        self.assertEqual(_syr_iter(11, 7, 13, 2)[0], 13)
        self.assertEqual(_syr_iter(13, 3, 1, 1)[0], 1)

        list(
            map(
                lambda px: self.assertEqual(
                    _syr_step(px[0], px[0], px[0] * px[1])[0],
                    px[0] * _syr_step(px[0], 1, px[1])[0],
                ),
                reduce(
                    lambda acc, p: acc + tuple(map(lambda x: (p, x), (1, 3, 5, 7, 11))),
                    (3, 5, 7, 11, 13),
                    (),
                ),
            )
        )
        list(
            map(
                lambda px: self.assertEqual(gcd(_syr_step(px[0], 1, px[1])[0], px[0]), 1),
                reduce(
                    lambda acc, p: acc + tuple(map(lambda x: (p, x), _odds_in_range(1, 99))),
                    (3, 5, 7, 11, 13),
                    (),
                ),
            )
        )


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_posttao_universal_p_and_log_density.py | Approved | 2026-12-28
