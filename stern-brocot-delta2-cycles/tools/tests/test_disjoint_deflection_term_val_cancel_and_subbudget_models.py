"""Dual-interpreter exact `Fraction` tests for Wave 12 deflection termination, valuation cancellation, and sub-budget converse (`SB #721`)."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from itertools import combinations
import math
from pathlib import Path
from typing import Dict, Tuple
import unittest

from . import TOOLS_DIR
from .test_disjoint_aspect_ceiling_deflection_and_prefix_inv_models import (
    _f_k_inv_rational,
    _has_unit_preimage_mod,
    _preimage_mod,
    _units_mod_pow3,
)
from .test_disjoint_samesum_injectivity_and_archimedean_models import (
    _all_pos_words_of_sum,
)
from .test_disjoint_single_speed_holder_models import (
    _inv_pos,
    _phi_prime_pow,
    _pow2_cycle,
    _pow_int,
    _sum_frac,
    _syracuse_h_chain_exact,
)
from .test_disjoint_windowed_parseval_carry_shell_models import (
    _WordTuple,
    _syr_residue,
)

_SELF_PATH = (
    Path(TOOLS_DIR)
    / "tests"
    / "test_disjoint_deflection_term_val_cancel_and_subbudget_models.py"
)


def _pow_frac(base: Fraction, exp: int) -> Fraction:
    """Exact non-negative integer power of a `Fraction` without imperative loops."""
    return reduce(lambda acc, _i: acc * base, range(exp), Fraction(1))


def _syracuse_h_chain_q_exact(
    max_m: int,
    q: Fraction,
) -> Tuple[Dict[int, Fraction], ...]:
    """Exact stationary density chain `H_m(u) = phi(3^m) * P(Y_m = u)` for general `q in (0, 1)`."""
    r_step = Fraction(1) / q
    rm1 = r_step - Fraction(1)
    d1 = 2
    cyc1 = _pow2_cycle(3, d1)
    inv1 = _inv_pos(cyc1)
    denom1 = _pow_frac(r_step, d1) - Fraction(1)
    c1 = Fraction(2) * rm1 / denom1
    b_emit = inv1[pow(2, 1, 3)]
    h1 = dict(
        map(
            lambda j: (
                cyc1[j],
                c1 * _pow_frac(r_step, d1 - (((b_emit - j) % d1) + 1)),
            ),
            range(d1),
        )
    )

    def _step(
        acc: Tuple[Dict[int, Fraction], ...],
        mm: int,
    ) -> Tuple[Dict[int, Fraction], ...]:
        pm = _pow_int(3, mm)
        pm1 = pm // 3
        d_m = _phi_prime_pow(3, mm)
        cyc = _pow2_cycle(pm, d_m)
        inv_c = _inv_pos(cyc)
        den_m = _pow_frac(r_step, d_m) - Fraction(1)
        w_lut = tuple(
            map(
                lambda k: rm1 * _pow_frac(r_step, d_m - k) / den_m,
                range(1, d_m + 1),
            )
        )
        d_prev = _phi_prime_pow(3, mm - 1)
        cyc_prev = _pow2_cycle(pm1, d_prev)
        h_prev = acc[-1]
        bi_list = tuple(
            map(lambda v: (inv_c[(3 * v + 1) % pm], h_prev[v]), cyc_prev)
        )
        h_cur = dict(
            map(
                lambda j: (
                    cyc[j],
                    _sum_frac(
                        tuple(
                            map(
                                lambda pair: pair[1]
                                * w_lut[(((pair[0] - j) % d_m) or d_m) - 1],
                                bi_list,
                            )
                        )
                    )
                    * Fraction(3),
                ),
                range(d_m),
            )
        )
        return acc + (h_cur,)

    return reduce(_step, range(2, max_m + 1), (h1,))


def _ord_mod(base: int, mod: int) -> int:
    """Exact multiplicative order of `base` modulo `mod` (assuming coprime)."""
    return next(filter(lambda k: pow(base, k, mod) == 1, range(1, mod + 1)))


def _suffix_exponents_rev(word: _WordTuple) -> Tuple[int, ...]:
    """For `word = (e_0, ..., e_{k-1})` evaluated as `word[::-1]`, return `sum(word[j+1:])` for `j = 0..k-1`."""
    k = len(word)
    return tuple(map(lambda j: sum(word[j + 1 :]), range(k)))


def _sub_budget_threshold(
    p: int,
    q: float,
    sigma: float,
    gamma: float,
    c_b: float,
    eta: float,
) -> float:
    """Exact threshold `d_0(p, q, sigma, gamma, C_B, eta)` from `SB #721` Pillar 3."""
    return (math.log(c_b) + (q / (q - 1.0)) * math.log(1.0 / eta)) / (
        (sigma - gamma) * math.log(float(p))
    )


def _mod_residue_frac(val: Fraction, mod: int) -> int:
    """Evaluate `val mod mod` when `gcd(val.denominator, mod) = 1`."""
    return (val.numerator * pow(val.denominator, -1, mod)) % mod


class TestDisjointDeflectionTermValCancelAndSubBudgetModels(unittest.TestCase):
    """Nine exact pure-stdlib `Fraction` tests covering all three pillars of `SB #721`."""

    def test_ast_zero_loop_and_no_em_dash(self) -> None:
        source = _SELF_PATH.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(_SELF_PATH))
        forbidden = (
            ast.For,
            ast.While,
            ast.ListComp,
            ast.SetComp,
            ast.DictComp,
            ast.GeneratorExp,
        )
        hits = tuple(filter(lambda node: isinstance(node, forbidden), ast.walk(tree)))
        self.assertEqual(len(hits), 0)
        # Verify zero Unicode em dashes (U+2014).
        self.assertNotIn("\u2014", source)
        # Verify zero external scientific dependencies.
        imports = tuple(
            filter(
                lambda node: isinstance(node, (ast.Import, ast.ImportFrom)),
                ast.walk(tree),
            )
        )
        banned_names = ("numpy", "scipy", "sympy", "pandas")

        def _check_import(node: ast.AST) -> None:
            if isinstance(node, ast.Import):
                tuple(
                    map(
                        lambda alias: self.assertNotIn(alias.name.split(".")[0], banned_names),
                        node.names,
                    )
                )
            elif isinstance(node, ast.ImportFrom) and node.module is not None:
                self.assertNotIn(node.module.split(".")[0], banned_names)

        tuple(map(_check_import, imports))

    def test_syrH_four_mod_nine_active_k2_escape_and_k4_annihilation(self) -> None:
        # Cross-check q = 1/2 chain against reference helper from SB #712.
        ref_half = _syracuse_h_chain_exact(3, 4, 1)
        gen_half = _syracuse_h_chain_q_exact(4, Fraction(1, 2))
        self.assertEqual(gen_half, ref_half)

        qs = (Fraction(1, 2), Fraction(1, 4), Fraction(3, 5))

        def _check_q(q: Fraction) -> None:
            chain = _syracuse_h_chain_q_exact(4, q)
            q_sq = q * q
            escape_coeff = Fraction(3) * q * (Fraction(1) - q)
            if q == Fraction(1, 2):
                self.assertEqual(escape_coeff, Fraction(3, 4))

            def _check_m(m: int) -> None:
                pm = _pow_int(3, m)
                mod_prev = _pow_int(3, m - 1)
                h_cur = chain[m - 1]
                h_prev = chain[m - 2]
                ys_4 = tuple(filter(lambda y: y % 9 == 4, _units_mod_pow3(m)))
                ys_7 = tuple(filter(lambda y: y % 9 == 7, _units_mod_pow3(m)))
                self.assertGreater(len(ys_4), 0)
                self.assertGreater(len(ys_7), 0)

                def _check_y4(y_val: int) -> None:
                    self.assertFalse(_has_unit_preimage_mod(1, y_val, mod_prev))
                    self.assertFalse(_has_unit_preimage_mod(4, y_val, mod_prev))
                    self.assertTrue(_has_unit_preimage_mod(2, y_val, mod_prev))
                    v2 = _preimage_mod(2, y_val, mod_prev)
                    self.assertEqual(v2 % 3, 2)
                    rhs = q_sq * h_cur[(4 * y_val) % pm] + escape_coeff * h_prev[v2]
                    self.assertEqual(h_cur[y_val], rhs)
                    self.assertLess(escape_coeff * h_prev[v2], h_cur[y_val])

                def _check_y7(y_val: int) -> None:
                    self.assertFalse(_has_unit_preimage_mod(1, y_val, mod_prev))
                    self.assertFalse(_has_unit_preimage_mod(2, y_val, mod_prev))
                    self.assertFalse(_has_unit_preimage_mod(3, y_val, mod_prev))
                    self.assertEqual(h_cur[y_val], (q ** 3) * h_cur[(8 * y_val) % pm])

                tuple(map(_check_y4, ys_4))
                tuple(map(_check_y7, ys_7))

            tuple(map(_check_m, (2, 3, 4)))

        tuple(map(_check_q, qs))

    def test_seven_mod_nine_f4inv_mod27_classification(self) -> None:
        ys_7 = tuple(filter(lambda y: y % 9 == 7, _units_mod_pow3(4)))
        self.assertEqual(len(ys_7), 9)

        def _check_y(y_val: int) -> None:
            pre = _preimage_mod(4, y_val, 27)
            r9 = pre % 9
            r27 = y_val % 27
            self.assertEqual(r9 == 7, r27 == 25)
            self.assertEqual(r9 == 4, r27 == 16)
            self.assertEqual(r9 == 1, r27 == 7)
            self.assertIn(r9, (1, 4, 7))

        tuple(map(_check_y, ys_7))

    def test_seventy_nine_mod_81_universal_two_step_f4inv_termination(self) -> None:
        # Confirm 565 == 79 mod 81 and 1/40 == 2023 mod 2187.
        self.assertEqual(565 % 81, 79)
        y_40_729 = pow(40, -1, 729)
        y_40_2187 = pow(40, -1, 2187)
        self.assertEqual(y_40_729, 565)
        self.assertEqual(y_40_2187, 2023)
        self.assertEqual(2023 % 81, 79)

        def _check_level(m: int) -> None:
            mod_m = _pow_int(3, m)
            mod_m1 = _pow_int(3, m - 1)
            mod_m2 = _pow_int(3, m - 2)
            ys_79 = tuple(filter(lambda y: y % 81 == 79, _units_mod_pow3(m)))
            self.assertGreater(len(ys_79), 0)
            if m == 6:
                self.assertIn(565, ys_79)
            if m == 7:
                self.assertIn(2023, ys_79)

            def _check_y(y_val: int) -> None:
                x1 = _preimage_mod(4, y_val, mod_m1)
                self.assertEqual(x1 % 27, 16)
                x2 = _preimage_mod(4, x1, mod_m2)
                self.assertEqual(x2 % 9, 4)
                self.assertEqual((16 * x2 - 1) % 9, 0)
                self.assertFalse(_has_unit_preimage_mod(4, x2, mod_m2 // 3))
                self.assertEqual((4 * x2) % 9, 7)
                self.assertTrue(_has_unit_preimage_mod(2, x2, mod_m2 // 3))

            tuple(map(_check_y, ys_79))
            _ = mod_m

        tuple(map(_check_level, (6, 7)))

    def test_one_fortieth_rational_and_zmod_deflection_termination(self) -> None:
        # Exact rational chain: 1/40 -> -1/5 -> -7/5 -> -39/5 (3 | num), and f_2^{-1}(-7/5) = -11/5.
        y0 = Fraction(1, 40)
        x1 = _f_k_inv_rational(4, y0)
        x2 = _f_k_inv_rational(4, x1)
        x3 = _f_k_inv_rational(4, x2)
        x22 = _f_k_inv_rational(2, x2)
        self.assertEqual(x1, Fraction(-1, 5))
        self.assertEqual(x2, Fraction(-7, 5))
        self.assertEqual(x3, Fraction(-39, 5))
        self.assertEqual(x3.numerator % 3, 0)
        self.assertEqual(x22, Fraction(-11, 5))

        # Modular congruence chain across M = 1..6.
        def _check_m(m: int) -> None:
            mod_m = _pow_int(3, m)
            mod_m1 = _pow_int(3, m + 1)
            mod_m2 = _pow_int(3, m + 2)
            mod_m3 = _pow_int(3, m + 3)
            y_top = pow(40, -1, mod_m3)
            xm1 = _preimage_mod(4, y_top, mod_m2)
            xm2 = _preimage_mod(4, xm1, mod_m1)
            xm22 = _preimage_mod(2, xm2, mod_m)
            self.assertEqual((5 * xm1) % mod_m2, (-1) % mod_m2)
            self.assertEqual((5 * xm2) % mod_m1, (-7) % mod_m1)
            self.assertEqual((5 * xm22) % mod_m, (-11) % mod_m)
            self.assertEqual((16 * xm2 - 1) % 9, 0)

        tuple(map(_check_m, range(1, 7)))

    def test_five_over_119_seven_mod_nine_shielded_fixed_point(self) -> None:
        y = Fraction(5, 119)
        self.assertEqual(_mod_residue_frac(y, 9), 7)
        y_f6 = _f_k_inv_rational(6, y)
        y_f1_f6 = _f_k_inv_rational(1, y_f6)
        self.assertEqual(y_f6, Fraction(67, 119))
        self.assertEqual(y_f1_f6, y)
        # Verify cycle ratio K / j = (6 + 1) / 2 = 7/2.
        self.assertEqual(Fraction(6 + 1, 2), Fraction(7, 2))
        # Verify f_4^{-1}(5/119) = -13/119 == 16 mod 27 and one more f_4^{-1} lands in 4 mod 9.
        y_f4 = _f_k_inv_rational(4, y)
        self.assertEqual(y_f4, Fraction(-13, 119))
        self.assertEqual(_mod_residue_frac(y_f4, 27), 16)
        y_f44 = _f_k_inv_rational(4, y_f4)
        self.assertEqual(y_f44, Fraction(-109, 119))
        self.assertEqual(_mod_residue_frac(y_f44, 9), 4)

        def _check_zmod(m: int) -> None:
            mod_m = _pow_int(3, m)
            mod_m1 = _pow_int(3, m + 1)
            mod_m2 = _pow_int(3, m + 2)
            ym = _mod_residue_frac(y, mod_m2)
            f6_m = _preimage_mod(6, ym, mod_m1)
            f1_f6_m = _preimage_mod(1, f6_m, mod_m)
            self.assertEqual(f6_m, _mod_residue_frac(Fraction(67, 119), mod_m1))
            self.assertEqual(f1_f6_m, ym % mod_m)
            f4_m = _preimage_mod(4, ym, mod_m1)
            self.assertEqual(f4_m, _mod_residue_frac(Fraction(-13, 119), mod_m1))
            self.assertEqual(f4_m % 27, 16)
            f44_m = _preimage_mod(4, f4_m, mod_m)
            self.assertEqual(f44_m % 9, 4)

        tuple(map(_check_zmod, range(2, 7)))

    def test_prime_square_order_valuation_criterion(self) -> None:
        cases = ((3, 6), (5, 20), (7, 21))

        def _check_case(case: Tuple[int, int]) -> None:
            p, expected_ord = case
            p_sq = p * p
            self.assertEqual(_ord_mod(2, p_sq), expected_ord)

            def _check_a(a: int) -> None:
                def _check_b(b: int) -> None:
                    dvd_sq = (_pow_int(2, a) - _pow_int(2, b)) % p_sq == 0
                    dvd_ord = (a - b) % expected_ord == 0
                    self.assertEqual(dvd_sq, dvd_ord)

                tuple(map(_check_b, range(a + 1)))

            tuple(map(_check_a, range(46)))

        tuple(map(_check_case, cases))

    def test_valuation_top_term_annihilation_k_term_collapse(self) -> None:
        configs = (
            (3, 3, 6),
            (3, 4, 8),
            (3, 5, 11),
            (5, 3, 6),
            (5, 4, 8),
            (7, 3, 6),
            (7, 4, 8),
        )

        def _check_cfg(cfg: Tuple[int, int, int]) -> None:
            p, k, total_s = cfg
            p_sq = p * p
            pk = _pow_int(p, k)
            pk_m2 = _pow_int(p, k - 2)
            words = _all_pos_words_of_sum(k, total_s)
            pairs = tuple(combinations(range(len(words)), 2))
            res_map = tuple(map(lambda w: _syr_residue(p, pk, w[::-1]), words))
            exp_map = tuple(map(_suffix_exponents_rev, words))

            def _check_pair(ij: Tuple[int, int]) -> bool:
                i, j = ij
                exps_i = exp_map[i]
                exps_j = exp_map[j]
                a_top = exps_i[k - 2]
                b_top = exps_j[k - 2]
                diff_top = _pow_int(2, a_top) - _pow_int(2, b_top)
                if diff_top % p_sq != 0:
                    return False
                # Verify leading p^{k-2} term vanishes identically mod p^k.
                self.assertEqual((pk_m2 * diff_top) % pk, 0)
                # Verify exact truncated (k - 2)-term sum (indices 0..k-3) controls mod p^k collision.
                trunc_sum = sum(
                    map(
                        lambda idx: _pow_int(p, idx)
                        * (_pow_int(2, exps_i[idx]) - _pow_int(2, exps_j[idx])),
                        range(k - 2),
                    )
                )
                coarse_col = res_map[i] == res_map[j]
                trunc_zero = trunc_sum % pk == 0
                self.assertEqual(coarse_col, trunc_zero)
                return True

            triggered = tuple(filter(bool, map(_check_pair, pairs)))
            # Ensure non-vacuous triggering on every tested (p, k).
            if k <= 4 or p == 3:
                self.assertGreater(len(triggered), 0)

        tuple(map(_check_cfg, configs))

    def test_subbudget_shrinking_converse_threshold_and_q_antitonicity(self) -> None:
        eta = 0.5
        configs = (
            (3, 1.05, 0.60, 0.40, 1.0),
            (3, 1.25, 0.60, 0.40, 1.0),
            (3, 1.50, 0.60, 0.40, 1.0),
            (3, 1.25, 0.70, 0.35, 3.0),
            (5, 1.25, 0.65, 0.35, 2.0),
            (7, 1.50, 0.75, 0.40, 4.0),
        )

        def _check_cfg(cfg: Tuple[int, float, float, float, float]) -> None:
            p, q, sigma, gamma, c_b = cfg
            d0 = _sub_budget_threshold(p, q, sigma, gamma, c_b, eta)
            d_above = d0 + 0.5
            # Bound: (p^(-(q-1)(1-gamma)d))^(1/q) * (C_B * p^((1-sigma)d))^((q-1)/q)
            exp_log = ((q - 1.0) / q) * (
                math.log(c_b) - (sigma - gamma) * d_above * math.log(float(p))
            )
            self.assertLess(math.exp(exp_log), eta)

        tuple(map(_check_cfg, configs))

        # Strict antitonicity in q: d_0(q_2) < d_0(q_1) for 1 < q_1 < q_2.
        d0_105 = _sub_budget_threshold(3, 1.05, 0.60, 0.40, 1.0, eta)
        d0_125 = _sub_budget_threshold(3, 1.25, 0.60, 0.40, 1.0, eta)
        d0_150 = _sub_budget_threshold(3, 1.50, 0.60, 0.40, 1.0, eta)
        self.assertLess(d0_150, d0_125)
        self.assertLess(d0_125, d0_105)
        # Exact ratio (1.05 / 0.05) / (1.50 / 0.50) = 21 / 3 = 7.0.
        self.assertAlmostEqual(d0_105 / d0_150, 7.0, places=12)

        # Exact unit-ring offset sigma_abs - sigma_unit = log_p(p / (p - 1)) / d across d = 2..8.
        def _check_offset(d: int) -> None:
            def _check_prime(p: int) -> None:
                b_card = float(_pow_int(p, d - 1))
                sigma_abs = 1.0 - math.log(b_card) / (d * math.log(float(p)))
                sigma_unit = math.log(
                    float((p - 1) * _pow_int(p, d - 1)) / b_card
                ) / (d * math.log(float(p)))
                expected = math.log(float(p) / float(p - 1)) / (d * math.log(float(p)))
                self.assertAlmostEqual(sigma_abs - sigma_unit, expected, places=12)
                self.assertGreater(sigma_abs - sigma_unit, 0.0)

            tuple(map(_check_prime, (3, 5, 7)))

        tuple(map(_check_offset, range(2, 9)))


# APAF Bioinformatics | test_disjoint_deflection_term_val_cancel_and_subbudget_models.py | Approved | 2026-12-27
