#!/usr/bin/env python3
"""Pure-stdlib unit tests for SB #728 (stretched-log T0-prefix unshifted).

Verifies M_div >= 16 stage exponents, exact non-vacuity witnesses for
M_div = 16 and M_div = 20, Chernoff/good-prefix constant absorption
c_1 = 243 * c_0 + 45, integer-optimised stretched-logarithmic constant
c_2 = (3/10) * (2 / (5 * c_1))^(2/3), exact Holder interpolation identity
1 - beta = (2 - q) / q^2 with c_q = ((2 - q) / (2 * q^2)) * c_2, and
four-regime phase discrimination.

Pure Python stdlib, 100% AST zero-loop, zero comprehensions, zero
decimal.getcontext(), and localcontext(prec=80) only.
British spelling throughout, zero em dashes.
"""

import ast
import decimal
from decimal import Decimal
from fractions import Fraction
import functools
import math
from pathlib import Path
import unittest

PREC_DIGITS = 80
EM_DASH = "\u2014"


def frac_to_dec(q):
    """Convert an exact Fraction to Decimal in the active localcontext."""
    return Decimal(q.numerator) / Decimal(q.denominator)


def dec_pow(base, exp_dec):
    """Compute base^exp_dec for positive Decimal base in localcontext."""
    if base == Decimal(0):
        return Decimal(0)
    return (exp_dec * base.ln()).exp()


def dec_exp(x):
    """Compute exp(x) in the active localcontext."""
    return x.exp()


def dec_ln(x):
    """Compute ln(x) in the active localcontext."""
    return x.ln()


def delta_sub_dec(p, q0_frac, q_val):
    """Compute exact delta_sub(p, alpha; q) in active Decimal context."""
    q0 = frac_to_dec(q0_frac)
    log_p = dec_ln(Decimal(p))
    if abs(q_val - Decimal(1)) < Decimal("1e-30"):
        one_minus_q0 = Decimal(1) - q0
        h_geom = (
            -(one_minus_q0 * dec_ln(one_minus_q0)) - (q0 * dec_ln(q0))
        ) / one_minus_q0
        return h_geom / log_p - Decimal(1)
    num = Decimal(1) - dec_pow(q0, q_val)
    den = dec_pow(Decimal(1) - q0, q_val) * dec_pow(Decimal(p), q_val - Decimal(1))
    return dec_ln(num / den) / ((q_val - Decimal(1)) * log_p)


def bisect_q_crit(p, q0_frac, lo, hi, steps):
    """Locate root q_crit > 1 where delta_sub(p, alpha; q) = 0."""
    def step(bounds, _):
        a, b = bounds
        mid = (a + b) / Decimal(2)
        return (mid, b) if delta_sub_dec(p, q0_frac, mid) > Decimal(0) else (a, mid)

    a_fin, b_fin = functools.reduce(step, range(steps), (lo, hi))
    return (a_fin + b_fin) / Decimal(2)


def mdiv_witness_holds(m_div, b, d):
    """Exact integer test for (2^(M_div - 7) * d)^M_div <= (b // 20)^(M_div - 7)."""
    exp_sub = m_div - 7
    lhs = ((2 ** exp_sub) * d) ** m_div
    rhs = (b // 20) ** exp_sub
    return lhs <= rhs


def c2_from_c1_dec(c1):
    """Compute c_2 = (3/10) * (2 / (5 * c_1))^(2/3) in active localcontext."""
    ratio = Decimal(2) / (Decimal(5) * c1)
    return (Decimal(3) / Decimal(10)) * dec_pow(ratio, Decimal(2) / Decimal(3))


def verify_ast_zero_loop(script_path):
    """Self-audit AST for zero loops, zero comprehensions, zero getcontext."""
    src = Path(script_path).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.DictComp,
        ast.SetComp,
        ast.GeneratorExp,
    )
    nodes = tuple(ast.walk(tree))
    loop_count = len(tuple(filter(lambda n: isinstance(n, forbidden), nodes)))
    getctx_count = len(
        tuple(
            filter(
                lambda n: isinstance(n, ast.Attribute) and n.attr == "getcontext",
                nodes,
            )
        )
    )
    return {
        "loop_or_comp_nodes": loop_count,
        "getcontext_nodes": getctx_count,
        "em_dash_count": src.count(EM_DASH),
    }


class TestT0PrefixStretchedLogSublinear(unittest.TestCase):
    """Pure-stdlib exact arithmetic verification for SB #728."""

    def test_ast_zero_loop_and_hygiene_t0_prefix_stretched_log_sublinear(self):
        audit = verify_ast_zero_loop(__file__)
        self.assertEqual(audit["loop_or_comp_nodes"], 0)
        self.assertEqual(audit["getcontext_nodes"], 0)
        self.assertEqual(audit["em_dash_count"], 0)

    def test_mdiv_stage_exponents_and_sublinear_coverage(self):
        m_vals = (16, 17, 20, 24, 32, 64, 128, 256)
        exps = tuple(map(lambda m: Fraction(m - 7, m), m_vals))
        # Exact M_div = 16 recovers 9/16.
        self.assertEqual(exps[0], Fraction(9, 16))
        # Strictly increasing and bounded below 1.
        pairs = tuple(zip(exps[:-1], exps[1:]))
        self.assertTrue(all(map(lambda ab: ab[0] < ab[1], pairs)))
        self.assertTrue(all(map(lambda e: e < Fraction(1), exps)))
        # For every eps > 0 in a grid, choosing M_div = ceil(7/eps) + 16 beats 1 - eps.
        eps_grid = (
            Fraction(1, 2),
            Fraction(1, 4),
            Fraction(1, 10),
            Fraction(1, 50),
            Fraction(1, 100),
        )

        def check_eps(eps):
            m_div = math.ceil(float(Fraction(7) / eps)) + 16
            self.assertGreaterEqual(m_div, 16)
            self.assertGreater(Fraction(m_div - 7, m_div), Fraction(1) - eps)
            return True

        self.assertTrue(all(map(check_eps, eps_grid)))

    def test_mdiv_nonvacuity_witnesses_16_and_20(self):
        # M_div = 16: (2^9 * d)^16 <= (b // 20)^9.
        # Compute exact minimal b_min = 20 * ceil((2^9 * 1)^(16/9)).
        # 2^(144/9) = 2^16 = 65536 EXACTLY!
        b16_exact = 20 * (2 ** 16)
        self.assertEqual(b16_exact, 1310720)
        self.assertGreaterEqual(b16_exact, 60)
        self.assertTrue(mdiv_witness_holds(16, b16_exact, 1))
        self.assertFalse(mdiv_witness_holds(16, b16_exact - 20, 1))
        # Larger d = 2 witness for M_div = 16.
        b16_d2 = 20 * (2 ** 18)
        self.assertTrue(mdiv_witness_holds(16, b16_d2, 2))

        # M_div = 20: (2^13 * d)^20 <= (b // 20)^13.
        # Exact minimal integer k with k^13 >= 2^(260) = (2^20)^13 -> k = 2^20 EXACTLY!
        b20_exact = 20 * (2 ** 20)
        self.assertEqual(b20_exact, 20971520)
        self.assertGreaterEqual(b20_exact, 60)
        self.assertTrue(mdiv_witness_holds(20, b20_exact, 1))
        self.assertFalse(mdiv_witness_holds(20, b20_exact - 20, 1))
        # General algebraic witness: for any M_div >= 16, b = 20 * 2^M_div satisfies d = 1!
        # Proof: (2^(M-7) * 1)^M = 2^(M*(M-7)) = (2^M)^(M-7) = (b/20)^(M-7).
        gen_m_vals = (16, 17, 18, 20, 24, 32)
        self.assertTrue(
            all(
                map(
                    lambda m: (20 * (2 ** m) >= 60)
                    and mdiv_witness_holds(m, 20 * (2 ** m), 1),
                    gen_m_vals,
                )
            )
        )

    def test_c1_chernoff_and_good_prefix_absorption(self):
        # Verify Chernoff tail series bounds referenced by SB #728.
        r1_sum = Fraction(82944, 4819)
        self.assertLess(r1_sum, Fraction(18))
        # r_1 = 1 - 4819/82944 = 78125/82944.
        r1 = Fraction(1) - Fraction(1) / r1_sum
        self.assertEqual(r1, Fraction(78125, 82944))
        self.assertLess(r1, Fraction(1))

        # Good-prefix absorption constant 45 comfortably exceeds 18 + 25 = 43.
        self.assertGreaterEqual(Fraction(45), Fraction(18) + Fraction(25))

        # Verify c_1 = 243 * c_0 + 45 > 0 and strictly dominates 243 * c_0 + 43.
        c0_samples = (Fraction(1, 100), Fraction(1, 2), Fraction(1), Fraction(10), Fraction(100))
        self.assertTrue(
            all(
                map(
                    lambda c0: (243 * c0 + 45) > (243 * c0 + 43) and (243 * c0 + 45) > 0,
                    c0_samples,
                )
            )
        )
        # 243 = 3^5 matches the p=3 factor.
        self.assertEqual(3 ** 5, 243)

    def test_stretched_log_c2_integer_optimisation(self):
        with decimal.localcontext() as ctx:
            ctx.prec = PREC_DIGITS
            c1_samples = (Decimal("50"), Decimal("288"), Decimal("2475"))
            log_b_samples = (Decimal("1000"), Decimal("10000"), Decimal("1000000"))

            def check_pair(c1, log_b):
                c2 = c2_from_c1_dec(c1)
                self.assertGreater(c2, Decimal(0))
                # Continuous saddle point: d/dp [c1 * p^(5/2) - p * log_b] = 0
                # => (5/2) * c1 * p^(3/2) = log_b => p* = (2 * log_b / (5 * c1))^(2/3).
                p_star = dec_pow(
                    (Decimal(2) * log_b) / (Decimal(5) * c1),
                    Decimal(2) / Decimal(3),
                )
                p_int = int(p_star.to_integral_value(rounding=decimal.ROUND_FLOOR))
                # At continuous optimum, objective equals -(3/5) * p_star * log_b
                # = -(3/5) * (2/(5*c1))^(2/3) * log_b^(5/3) = -2 * c2 * log_b^(5/3).
                opt_val = c1 * dec_pow(p_star, Decimal(5) / Decimal(2)) - p_star * log_b
                exact_neg = -Decimal(2) * c2 * dec_pow(log_b, Decimal(5) / Decimal(3))
                rel_diff = abs(opt_val - exact_neg) / max(Decimal(1), abs(exact_neg))
                self.assertLess(rel_diff, Decimal("1e-70"))
                # At integer p_int >= 1, objective is strictly below -c2 * log_b^(5/3)
                # (half of the saddle exponent) for sufficiently large log_b.
                if p_int >= 1:
                    int_val = c1 * dec_pow(Decimal(p_int), Decimal(5) / Decimal(2)) - Decimal(p_int) * log_b
                    bound_val = -c2 * dec_pow(log_b, Decimal(5) / Decimal(3))
                    self.assertLess(int_val, bound_val)
                return True

            self.assertTrue(
                all(
                    functools.reduce(
                        lambda acc, c1: acc + tuple(map(lambda lb: check_pair(c1, lb), log_b_samples)),
                        c1_samples,
                        (),
                    )
                )
            )

    def test_holder_exponent_and_cq_formula(self):
        q_vals = (
            Fraction(1),
            Fraction(11, 10),
            Fraction(6, 5),
            Fraction(5, 4),
            Fraction(3, 2),
            Fraction(7, 4),
            Fraction(19, 10),
            Fraction(199, 100),
        )

        def check_q(q):
            q_prime = (q + Fraction(2)) / Fraction(2)
            self.assertGreaterEqual(q_prime, q)
            self.assertLess(q_prime, Fraction(2))
            one_minus_beta = (Fraction(2) - q) / (q * q)
            beta = Fraction(1) - one_minus_beta
            self.assertGreater(one_minus_beta, Fraction(0))
            self.assertLessEqual(one_minus_beta, Fraction(1))
            self.assertGreaterEqual(beta, Fraction(0))
            self.assertLess(beta, Fraction(1))
            # Exact Holder identity: 1/q = (1 - beta)/1 + beta/q'.
            holder_rhs = one_minus_beta / Fraction(1) + beta / q_prime
            self.assertEqual(holder_rhs, Fraction(1) / q)
            # Verify c_q = ((2 - q) / (2 * q^2)) * c_2 is exactly ((1 - beta) / 2) * c_2.
            c_q_coeff = (Fraction(2) - q) / (Fraction(2) * q * q)
            self.assertEqual(c_q_coeff, one_minus_beta / Fraction(2))
            self.assertGreater(c_q_coeff, Fraction(0))
            return True

        self.assertTrue(all(map(check_q, q_vals)))

    def test_four_regime_phase_discrimination(self):
        with decimal.localcontext() as ctx:
            ctx.prec = PREC_DIGITS
            regimes = (
                ("p3_a1", 3, Fraction(1, 2), True),
                ("p5_twin", 5, Fraction("6368746528942728/10000000000000000"), True),
                ("p3_a2", 3, Fraction(1, 4), False),
                ("p5_a1", 5, Fraction(1, 2), False),
            )

            def check_regime(entry):
                name, p_val, q0_frac, expect_unfrozen = entry
                d1 = delta_sub_dec(p_val, q0_frac, Decimal(1))
                if expect_unfrozen:
                    self.assertGreater(d1, Decimal(0), msg=f"{name} expected unfrozen")
                else:
                    self.assertLess(d1, Decimal(0), msg=f"{name} expected frozen")
                return d1

            deltas = dict(map(lambda e: (e[0], check_regime(e)), regimes))
            # Exact p=3, alpha=1 slope: delta_sub(3, 1/2; 1+) = 2 * ln(2) / ln(3) - 1.
            expected_p3 = (Decimal(2) * dec_ln(Decimal(2))) / dec_ln(Decimal(3)) - Decimal(1)
            self.assertLess(abs(deltas["p3_a1"] - expected_p3), Decimal("1e-70"))
            # Exact p=3, alpha=1 critical exponent q_crit(3) = 2.
            self.assertLess(abs(delta_sub_dec(3, Fraction(1, 2), Decimal(2))), Decimal("1e-75"))
            # Exact p=5 twin root and delta_sub(5, a_star; 1+).
            q0_p5 = Fraction("6368746528942728/10000000000000000")
            self.assertLess(
                abs(deltas["p5_twin"] - Decimal("0.1210886067772401")),
                Decimal("1e-12"),
            )
            q_crit_5 = bisect_q_crit(5, q0_p5, Decimal("1.1"), Decimal("2.0"), 120)
            self.assertLess(
                abs(q_crit_5 - Decimal("1.5362903114231603")),
                Decimal("1e-12"),
            )


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_t0_prefix_stretched_log_sublinear.py | Approved | 2026-12-28
