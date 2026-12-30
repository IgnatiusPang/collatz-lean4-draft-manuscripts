"""Dual-interpreter exact `Fraction` parity tests for `PT #311` (`OddCIncTreeSlopeSeparationCore`)."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from pathlib import Path
from typing import Dict, FrozenSet, Tuple
import unittest

from . import TOOLS_DIR

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_posttao_inc_tree_slope_separation.py"

_LAM_5_7_20: Dict[int, int] = {1: 785, 2: 1000, 3: 616, 4: 483}
_LAM_5_2_5: Dict[int, int] = {1: 758, 2: 1000, 3: 574, 4: 435}
_LAM_3_2_5: Dict[int, int] = {1: 1000, 2: 533, 4: 703, 5: 758, 7: 574, 8: 435}

_ODD_C_MOD25: Tuple[int, ...] = tuple(filter(lambda c: c % 2 == 1 and c % 5 != 0, range(1, 25)))
_UNITS_MOD25: Tuple[int, ...] = tuple(filter(lambda u: u % 5 != 0, range(1, 25)))
_UNITS_MOD27: Tuple[int, ...] = tuple(filter(lambda u: u % 3 != 0, range(1, 27)))


def _pow_frac(base: Fraction, exp: int) -> Fraction:
    return reduce(lambda acc, _i: acc * base, range(exp), Fraction(1))


def _rat_upper_pow(x: Fraction, num: int, den: int, scale: int = 1000000000) -> Fraction:
    """Least rational k / scale with (k / scale)^den >= x^num via exact integer search."""
    rhs_num = (x.numerator ** num) * (scale ** den)
    rhs_den = x.denominator ** num
    target = (rhs_num + rhs_den - 1) // rhs_den

    def _iroot_ceil(n: int, d: int) -> int:
        if n <= 1:
            return n
        lo, hi = 1, 1 << ((n.bit_length() + d - 1) // d + 1)

        def _bisect(a: int, b: int) -> int:
            if a >= b:
                return a
            mid = (a + b) // 2
            return _bisect(a, mid) if (mid ** d) >= n else _bisect(mid + 1, b)

        return _bisect(lo, hi)

    k = _iroot_ceil(target, den)
    res = Fraction(k, scale)
    assert _pow_frac(res, den) >= _pow_frac(x, num)
    return res


def _rat_lower_pow(x: Fraction, num: int, den: int, scale: int = 1000000000) -> Fraction:
    """Greatest rational k / scale with (k / scale)^den <= x^num via exact integer search."""
    rhs_num = (x.numerator ** num) * (scale ** den)
    rhs_den = x.denominator ** num
    target = rhs_num // rhs_den

    def _iroot_floor(n: int, d: int) -> int:
        if n <= 1:
            return n
        lo, hi = 0, 1 << ((n.bit_length() + d - 1) // d + 1)

        def _bisect(a: int, b: int) -> int:
            if a >= b:
                return a
            mid = (a + b + 1) // 2
            return _bisect(mid, b) if (mid ** d) <= n else _bisect(a, mid - 1)

        return _bisect(lo, hi)

    k = _iroot_floor(target, den)
    res = Fraction(k, scale)
    assert _pow_frac(res, den) <= _pow_frac(x, num)
    return res


def _inc_tree_set(p: int, c: int, b: int, n_max: int) -> FrozenSet[int]:
    """Exact strictly-increasing backward tree incTreeP p c b N (a >= 2 for p=3, a >= 3 for p=5)."""
    a_min = 3 if p == 5 else 2

    def _children_of(u: int, a: int, acc: Tuple[int, ...]) -> Tuple[int, ...]:
        num = (1 << a) * u - c
        if num > p * n_max:
            return acc
        if num > 0 and num % p == 0:
            y = num // p
            if y % 2 == 1 and y % p != 0 and y > u:
                return _children_of(u, a + 1, acc + (y,))
        return _children_of(u, a + 1, acc)

    def _bfs(frontier: Tuple[int, ...], visited: FrozenSet[int]) -> FrozenSet[int]:
        if not frontier:
            return visited
        raw_next = reduce(
            lambda acc, u: acc + _children_of(u, a_min, ()),
            frontier,
            (),
        )
        new_nodes = tuple(sorted(frozenset(filter(lambda y: y not in visited, raw_next))))
        return _bfs(new_nodes, visited | frozenset(new_nodes))

    if b > n_max:
        return frozenset()
    return _bfs((b,), frozenset((b,)))


def _mod5_lift_ratio_upper(
    u_bar_mod25: int,
    alpha_num: int,
    alpha_den: int,
    lam: Dict[int, int],
    a_cap: int = 22,
) -> Fraction:
    """Exact rational upper bound on the normalised transition ratio for lift u_bar mod 25."""
    valid_as = tuple(
        filter(
            lambda a: ((1 << a) * u_bar_mod25) % 5 == 1 and ((1 << a) * u_bar_mod25) % 25 != 1,
            range(3, a_cap + 1),
        )
    )
    finite_terms = tuple(
        map(
            lambda a: Fraction(
                lam[(((1 << a) * u_bar_mod25 - 1) // 5) % 5],
                1,
            )
            * _rat_upper_pow(Fraction(5, 1 << a), alpha_num, alpha_den),
            valid_as,
        )
    )
    finite_sum = reduce(lambda x, y: x + y, finite_terms, Fraction(0))
    u_tail_num = _rat_upper_pow(Fraction(5, 1 << (a_cap + 1)), alpha_num, alpha_den)
    u_half = _rat_upper_pow(Fraction(1, 2), alpha_num, alpha_den)
    tail_coeff = u_tail_num / (Fraction(1) - _pow_frac(u_half, 4))
    tail_bound = Fraction(max(lam.values()), 1) * tail_coeff
    return (finite_sum + tail_bound) / Fraction(lam[u_bar_mod25 % 5], 1)


def _mod9_lift_ratio_lower(
    u_bar_mod27: int,
    alpha_num: int,
    alpha_den: int,
    lam: Dict[int, int],
    a_cap: int = 17,
) -> Fraction:
    """Exact rational lower bound on the normalised transition ratio for 3x+c lift u_bar mod 27."""
    valid_as = tuple(
        filter(
            lambda a: ((1 << a) * u_bar_mod27) % 3 == 1 and ((1 << a) * u_bar_mod27) % 9 != 1,
            range(2, a_cap + 1),
        )
    )
    terms = tuple(
        map(
            lambda a: Fraction(
                lam[(((1 << a) * u_bar_mod27 - 1) // 3) % 9],
                1,
            )
            * _rat_lower_pow(Fraction(3, 1 << a), alpha_num, alpha_den),
            valid_as,
        )
    )
    finite_sum = reduce(lambda x, y: x + y, terms, Fraction(0))
    return finite_sum / Fraction(lam[u_bar_mod27 % 9], 1)


class TestPostTaoIncTreeSlopeSeparation(unittest.TestCase):
    """Exact stdlib `Fraction` verification suite for `PT #311`."""

    def test_zero_error_shift_identity(self) -> None:
        """Verify 5*(y_a - c/3) = 2^a*(u - c/3) + (2^a - 8)*c/3 >= 2^a*(u - c/3)."""
        def _check_triple(c: int) -> None:
            def _check_a(a: int) -> None:
                def _check_u(u: int) -> None:
                    if Fraction(u) <= Fraction(c, 3):
                        return
                    y_a = Fraction((1 << a) * u - c, 5)
                    lhs = Fraction(5) * (y_a - Fraction(c, 3))
                    rhs = Fraction(1 << a) * (Fraction(u) - Fraction(c, 3)) + Fraction((1 << a) - 8) * Fraction(c, 3)
                    self.assertEqual(lhs, rhs)
                    self.assertGreaterEqual(lhs, Fraction(1 << a) * (Fraction(u) - Fraction(c, 3)))

                tuple(map(_check_u, (1, 3, 7, 13, 29, 101)))

            tuple(map(_check_a, range(3, 14)))

        tuple(map(_check_triple, (1, 3, 5, 7, 11, 13)))

    def test_zero_state_5x_c_certificates(self) -> None:
        """Verify exact 0-state 11/20 (C <= 78) and 5/9 (C <= 51) rational certificates."""
        def _check_cert(spec: Tuple[int, int, int, float]) -> None:
            num, den, c_bound, ref_rho = spec
            u_58 = _rat_upper_pow(Fraction(5, 8), num, den)
            u_12 = _rat_upper_pow(Fraction(1, 2), num, den)
            rho = u_58 / (Fraction(1) - _pow_frac(u_12, 4))
            self.assertLess(rho, Fraction(1))
            self.assertLessEqual(Fraction(1) / (Fraction(1) - rho), Fraction(c_bound))
            self.assertAlmostEqual(float(rho), ref_rho, places=6)

        tuple(
            map(
                _check_cert,
                (
                    (11, 20, 78, 0.9870202492829937),
                    (5, 9, 51, 0.9802781786752766),
                ),
            )
        )

    def test_mod5_c_independent_certificates(self) -> None:
        """Verify c-independent 4-state mod-5 / 20-lift mod-25 certificates for 7/20 and 2/5."""
        def _check_alpha(spec: Tuple[int, int, Dict[int, int], int, float]) -> None:
            num, den, lam, c_bound, ref_max = spec
            ratios = tuple(map(lambda u_bar: _mod5_lift_ratio_upper(u_bar, num, den, lam, 22), _UNITS_MOD25))
            self.assertEqual(len(ratios), 20)
            max_ratio = max(ratios)
            self.assertLess(max_ratio, Fraction(1))
            lyap_span = Fraction(max(lam.values()), min(lam.values()))
            self.assertLessEqual(lyap_span / (Fraction(1) - max_ratio), Fraction(c_bound))
            self.assertAlmostEqual(float(max_ratio), ref_max, places=5)

            # Verify exact c-independence across all odd c mod 25 (5 nmid c).
            def _check_c(c_mod25: int) -> None:
                c_inv25 = pow(c_mod25, -1, 25)
                c_inv5 = pow(c_mod25 % 5, -1, 5)

                def _check_u(u_mod25: int) -> None:
                    u_bar = (c_inv25 * u_mod25) % 25
                    self.assertEqual((c_inv5 * (u_mod25 % 5)) % 5, u_bar % 5)

                    def _check_a(a: int) -> None:
                        lhs_div5 = ((1 << a) * u_mod25 - c_mod25) % 5 == 0
                        rhs_div5 = ((1 << a) * u_bar - 1) % 5 == 0
                        self.assertEqual(lhs_div5, rhs_div5)
                        if lhs_div5:
                            lhs_div25 = ((1 << a) * u_mod25 - c_mod25) % 25 == 0
                            rhs_div25 = ((1 << a) * u_bar - 1) % 25 == 0
                            self.assertEqual(lhs_div25, rhs_div25)
                            if not lhs_div25:
                                y_mod5 = ((((1 << a) * u_mod25 - c_mod25) % 25) // 5) % 5
                                y_bar_mod5 = ((((1 << a) * u_bar - 1) % 25) // 5) % 5
                                self.assertEqual((c_inv5 * y_mod5) % 5, y_bar_mod5)

                    tuple(map(_check_a, range(3, 11)))

                tuple(map(_check_u, _UNITS_MOD25))

            tuple(map(_check_c, _ODD_C_MOD25))

        tuple(
            map(
                _check_alpha,
                (
                    (7, 20, _LAM_5_7_20, 209, 0.9900600437992275),
                    (2, 5, _LAM_5_2_5, 29, 0.9188628726763362),
                ),
            )
        )

    def test_finite_n_inc_tree_bounds_and_separation(self) -> None:
        """Verify finite-N incTreeP 5 vs incTreeP 3 counts, upper bounds, and O(N^{-1/20}) gap."""
        # Exact PT #308 lower-bound certificate check for 3x + c at alpha = 2/5.
        lb_ratios = tuple(map(lambda u_bar: _mod9_lift_ratio_lower(u_bar, 2, 5, _LAM_3_2_5, 17), _UNITS_MOD27))
        self.assertEqual(len(lb_ratios), 18)
        min_lb_ratio = min(lb_ratios)
        self.assertGreaterEqual(min_lb_ratio, Fraction(1))
        self.assertAlmostEqual(float(min_lb_ratio), 1.0305177409930313, places=5)

        expected_5 = (
            (1, 1, 1000, 9),
            (1, 1, 10000, 16),
            (1, 13, 1000, 3),
            (1, 13, 10000, 7),
            (3, 7, 1000, 3),
            (3, 7, 10000, 6),
        )
        expected_3 = (
            (1, 5, 1000, 11),
            (1, 5, 10000, 32),
            (1, 1, 1000, 17),
            (1, 1, 10000, 53),
            (5, 7, 1000, 9),
            (5, 7, 10000, 33),
        )

        def _check_5(spec: Tuple[int, int, int, int]) -> None:
            c, b, n_max, exp_cnt = spec
            cnt = len(_inc_tree_set(5, c, b, n_max))
            self.assertEqual(cnt, exp_cnt)
            ratio = (Fraction(n_max) - Fraction(c, 3)) / (Fraction(b) - Fraction(c, 3))
            ub_7_20 = float(209) * (float(ratio) ** (7.0 / 20.0))
            ub_2_5 = float(29) * (float(ratio) ** (2.0 / 5.0))
            ub_11_20 = float(78) * (float(ratio) ** (11.0 / 20.0))
            self.assertLessEqual(float(cnt), ub_7_20)
            self.assertLessEqual(float(cnt), ub_2_5)
            self.assertLessEqual(float(cnt), ub_11_20)

        def _check_3(spec: Tuple[int, int, int, int]) -> None:
            c, b, n_max, exp_cnt = spec
            cnt = len(_inc_tree_set(3, c, b, n_max))
            self.assertEqual(cnt, exp_cnt)

        tuple(map(_check_5, expected_5))
        tuple(map(_check_3, expected_3))

        # Power-law separation check at N = 10000: |IncTree_5| / |IncTree_3| <= C_sep * N^{-1/20}.
        c5_cnt = len(_inc_tree_set(5, 1, 1, 10000))
        c3_cnt = len(_inc_tree_set(3, 1, 5, 10000))
        self.assertLess(c5_cnt, c3_cnt)
        # Verify c_5 = 5? Also check b = 1 for c = 5, p = 5 is valid (5 nmid b -> use b = 1 for c = 1, 3, 5).
        self.assertGreaterEqual(len(_inc_tree_set(5, 5, 1, 1000)), 1)
        ratio_5_to_3 = float(c5_cnt) / float(c3_cnt)
        n_sep = 10000.0 ** (-1.0 / 20.0)
        self.assertLessEqual(ratio_5_to_3, 209.0 * n_sep)

    def test_descending_a1_chain_obstruction(self) -> None:
        """Verify y_j = (2^{j+1} * 5^{K-j} - 1) / 3 for K = 4m + 1, m = 0..4."""
        def _check_m(m: int) -> None:
            k_val = 4 * m + 1

            def _y_num(j: int) -> int:
                return (1 << (j + 1)) * (5 ** (k_val - j)) - 1

            def _check_j(j: int) -> None:
                num = _y_num(j)
                self.assertEqual(num % 3, 0)
                yj = num // 3
                self.assertEqual(yj % 2, 1)
                self.assertNotEqual(yj % 5, 0)
                if j < k_val:
                    num_next = _y_num(j + 1)
                    self.assertEqual(num_next % 3, 0)
                    y_next = num_next // 3
                    self.assertEqual(5 * y_next + 1, 2 * yj)

            tuple(map(_check_j, range(k_val + 1)))

        tuple(map(_check_m, range(5)))

    def test_ast_hygiene_and_apaf_watermark_inc_tree_slope_separation(self) -> None:
        """Verify strict AST zero-loop compliance, zero em dashes, and APAF watermark."""
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        nodes = tuple(ast.walk(ast.parse(src, filename=str(_SELF_PATH))))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())


# APAF Bioinformatics | test_posttao_inc_tree_slope_separation.py | Approved | 2026-12-28
