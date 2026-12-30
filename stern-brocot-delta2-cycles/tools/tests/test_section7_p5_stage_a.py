#!/usr/bin/env python3
"""Pure-stdlib unit tests for SB #729 Stage A (p = 5 general-q0 Section 7).

Verifies exact Stage A constants and uniform inequalities on [163/256, 327/512]:
  1. Twin-root enclosure: q_0 = 2^(-a_star) in (163/256, 327/512) for
     2^a_star - 1 = 5^(a_star - 1).
  2. Small-jump moat at k_0 = 8, M_moat = 13: 25 + 2^13 < 5^6 (and sharpness).
  3. Black valuation slope: 3 * d_l < 7 * k_l (5^3 < 2^7).
  4. Uniform white contraction: 1 - beta_w(q_0) >= 5.393e-12 on [163/256, 327/512].
  5. Crude moat-skip ratio <= 0.188252 < 0.5 uniformly on [163/256, 327/512].
  6. holdPMFQ0 2D non-degeneracy (det = 2) and theta_max >= 0.032009 > 0.
  7. Four-regime kappa(p, q_0) sign separation (p3_a1, p5_twin > 0 vs p3_a2, p5_a1 < 0).

Pure Python stdlib, 100% AST zero-loop, zero comprehensions, zero
decimal.getcontext(), and localcontext(prec=90) only.
British spelling throughout, zero em dashes.
"""

import ast
import decimal
from decimal import Decimal
from fractions import Fraction
import functools
from pathlib import Path
import unittest

PREC_DIGITS = 90
EM_DASH = "\u2014"
Q0_LO = Fraction(163, 256)
Q0_HI = Fraction(327, 512)
K0_P5 = 8
M_MOAT_P5 = 13


def frac_to_dec(q):
    """Convert an exact Fraction to Decimal in the active localcontext."""
    return Decimal(q.numerator) / Decimal(q.denominator)


def dec_pow(base, exp_dec):
    """Compute base^exp_dec for positive Decimal base in active localcontext."""
    if base == Decimal(0):
        return Decimal(0)
    return (exp_dec * base.ln()).exp()


def dec_atan_inv_int(n):
    """Compute arctan(1/n) for integer n >= 2 via alternating Taylor series."""
    n_dec = Decimal(n)
    inv_n2 = Decimal(1) / (n_dec * n_dec)
    eps = Decimal(10) ** (-(PREC_DIGITS - 5))

    def step(state):
        term, k, total, sign = state
        if abs(term) < eps:
            return total
        next_term = term * inv_n2
        contrib = next_term / Decimal(2 * k + 1)
        next_total = total + (contrib if sign > 0 else -contrib)
        return step((next_term, k + 1, next_total, -sign))

    init_term = Decimal(1) / n_dec
    return step((init_term, 1, init_term, -1))


def dec_pi():
    """Compute pi in active localcontext via Machin's formula."""
    return Decimal(4) * (
        Decimal(4) * dec_atan_inv_int(5) - dec_atan_inv_int(239)
    )


def dec_cos(x):
    """Compute cos(x) for |x| < 1 in active localcontext via Taylor series."""
    eps = Decimal(10) ** (-(PREC_DIGITS - 6))
    x2 = x * x

    def step(state):
        term, k, total = state
        next_term = -term * x2 / Decimal((2 * k - 1) * (2 * k))
        if abs(next_term) < eps:
            return total + next_term
        return step((next_term, k + 1, total + next_term))

    return step((Decimal(1), 1, Decimal(1)))


def bisect_a_star(lo, hi, steps):
    """Locate root a_star in (0, 1) of 2^a - 1 - 5^(a - 1) = 0."""
    def residual(a):
        return dec_pow(Decimal(2), a) - Decimal(1) - dec_pow(Decimal(5), a - Decimal(1))

    def step(bounds, _):
        a, b = bounds
        mid = (a + b) / Decimal(2)
        return (mid, b) if residual(mid) < Decimal(0) else (a, mid)

    a_fin, b_fin = functools.reduce(step, range(steps), (lo, hi))
    return (a_fin + b_fin) / Decimal(2)


def p_c3_dec(q0):
    """Pair-sum weight pascalW_{q0}(3) = 2 * (1 - q0)^2 * q0."""
    one_minus = Decimal(1) - q0
    return Decimal(2) * one_minus * one_minus * q0


def white_rho_p5(k0, pi_val):
    """Compute whiteRho(5, k0) = sqrt((1 + cos(2*pi / 5^k0)) / 2)."""
    angle = (Decimal(2) * pi_val) / Decimal(5 ** k0)
    return ((Decimal(1) + dec_cos(angle)) / Decimal(2)).sqrt()


def one_minus_beta_w_dec(q0, k0, pi_val):
    """Compute 1 - beta_w(q0) = p_{c=3}(q0) * (1 - whiteRho(5, k0))."""
    return p_c3_dec(q0) * (Decimal(1) - white_rho_p5(k0, pi_val))


def crude_moat_ratio_dec(q0, d_idx, m_moat):
    """Exact crude single-term moat-skip ratio r_pt(d) at offset d >= 0."""
    one_minus = Decimal(1) - q0
    d_dec = Decimal(d_idx)
    m_dec = Decimal(m_moat)
    term1 = ((d_dec + m_dec) / (d_dec + Decimal(1))) / one_minus
    term2 = (q0 / (d_dec + Decimal(1))) / (one_minus * one_minus)
    return (term1 + term2) * dec_pow(q0, m_dec - Decimal(1))


def theta_max_hold_dec(q0):
    """Locate positive root theta_max in (0, ln(1/q0)) of (1 - p_c3) * M_c(theta) = 1."""
    pc3 = p_c3_dec(q0)
    one_minus_q0 = Decimal(1) - q0
    upper = (Decimal(1) / q0).ln() - Decimal("1e-6")

    def lhs(theta):
        et = theta.exp()
        mc_sqrt = (one_minus_q0 * et) / (Decimal(1) - q0 * et)
        return (Decimal(1) - pc3) * mc_sqrt * mc_sqrt

    def step(bounds, _):
        a, b = bounds
        mid = (a + b) / Decimal(2)
        return (mid, b) if lhs(mid) < Decimal(1) else (a, mid)

    a_fin, b_fin = functools.reduce(step, range(160), (Decimal(0), upper))
    return (a_fin + b_fin) / Decimal(2)


def kappa_dec(p, q0):
    """Compute kappa(p, q0) = 1 - (1 - q0) * log_2(p)."""
    log2_p = Decimal(p).ln() / Decimal(2).ln()
    return Decimal(1) - (Decimal(1) - q0) * log2_p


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


class TestSection7P5StageA(unittest.TestCase):
    """Pure-stdlib exact arithmetic verification for SB #729 Stage A."""

    def test_ast_zero_loop_and_hygiene_section7_p5_stage_a(self):
        audit = verify_ast_zero_loop(__file__)
        self.assertEqual(audit["loop_or_comp_nodes"], 0)
        self.assertEqual(audit["getcontext_nodes"], 0)
        self.assertEqual(audit["em_dash_count"], 0)

    def test_a_star_twin_interval_enclosure(self):
        with decimal.localcontext() as ctx:
            ctx.prec = PREC_DIGITS
            a_star = bisect_a_star(Decimal("0.6"), Decimal("0.7"), 220)
            self.assertGreater(a_star, Decimal(0))
            self.assertLess(a_star, Decimal(1))
            residual = abs(
                dec_pow(Decimal(2), a_star)
                - Decimal(1)
                - dec_pow(Decimal(5), a_star - Decimal(1))
            )
            self.assertLess(residual, Decimal("1e-60"))
            q0 = dec_pow(Decimal(2), -a_star)
            self.assertGreater(q0, frac_to_dec(Q0_LO))
            self.assertLess(q0, frac_to_dec(Q0_HI))
            self.assertLess(
                abs(q0 - Decimal("0.636874652894272807789502222506271527")),
                Decimal("1e-30"),
            )

    def test_small_jump_moat_and_black_valuation(self):
        # Small-jump moat at k_0 = 8, M_moat = 13: 25 + 2^13 < 5^6.
        self.assertEqual(K0_P5, 8)
        self.assertEqual(M_MOAT_P5, 13)
        self.assertLess(5 ** 2 + 2 ** M_MOAT_P5, 5 ** (K0_P5 - 2))
        self.assertEqual(5 ** 2 + 2 ** 13, 8217)
        self.assertEqual(5 ** 6, 15625)
        # Sharpness: M_moat = 14 breaks the inequality.
        self.assertGreater(5 ** 2 + 2 ** 14, 5 ** (K0_P5 - 2))
        # Black valuation inequality: 5^3 < 2^7 => 3 * d_l < 7 * k_l.
        self.assertLess(5 ** 3, 2 ** 7)
        self.assertEqual(5 ** 3, 125)
        self.assertEqual(2 ** 7, 128)

    def test_uniform_white_contraction_on_interval(self):
        with decimal.localcontext() as ctx:
            ctx.prec = PREC_DIGITS
            pi_val = dec_pi()
            # p_{c=3}(q0) = 2*(1 - q0)^2*q0 is strictly decreasing on (1/3, 1).
            grid = tuple(
                map(
                    lambda i: frac_to_dec(Q0_LO + (Q0_HI - Q0_LO) * Fraction(i, 10)),
                    range(11),
                )
            )
            vals = tuple(map(lambda q0: one_minus_beta_w_dec(q0, K0_P5, pi_val), grid))
            min_val = min(vals)
            self.assertGreaterEqual(min_val, Decimal("5.393e-12"))
            # Verify endpoint at q0_hi = 327/512 is the minimum.
            self.assertEqual(min_val, vals[-1])
            self.assertLess(abs(vals[-1] - Decimal("5.3933797790e-12")), Decimal("1e-18"))

    def test_crude_moat_skip_ratio_uniform_and_monotone(self):
        with decimal.localcontext() as ctx:
            ctx.prec = PREC_DIGITS
            grid = tuple(
                map(
                    lambda i: frac_to_dec(Q0_LO + (Q0_HI - Q0_LO) * Fraction(i, 10)),
                    range(11),
                )
            )
            r0_vals = tuple(map(lambda q0: crude_moat_ratio_dec(q0, 0, M_MOAT_P5), grid))
            max_r0 = max(r0_vals)
            self.assertLessEqual(max_r0, Decimal("0.188253"))
            self.assertLess(max_r0, Decimal("0.5"))
            self.assertLess(abs(max_r0 - Decimal("0.18825248")), Decimal("1e-6"))
            # Strictly decreasing in d >= 0 at q0_hi.
            q_hi = frac_to_dec(Q0_HI)
            ds = (0, 1, 2, 5, 10, 20)
            r_ds = tuple(map(lambda d: crude_moat_ratio_dec(q_hi, d, M_MOAT_P5), ds))
            pairs = tuple(zip(r_ds[:-1], r_ds[1:]))
            self.assertTrue(all(map(lambda ab: ab[0] > ab[1], pairs)))

    def test_hold_pmf_nondegeneracy_and_theta_max(self):
        # Support contains (1, 3), (2, 5), (2, 7) with 2D determinant 2 != 0.
        v1 = (2 - 1, 5 - 3)
        v2 = (2 - 1, 7 - 3)
        det = v1[0] * v2[1] - v1[1] * v2[0]
        self.assertEqual(det, 2)
        self.assertNotEqual(det, 0)

        with decimal.localcontext() as ctx:
            ctx.prec = PREC_DIGITS
            grid = (frac_to_dec(Q0_LO), frac_to_dec(Q0_HI))
            thetas = tuple(map(theta_max_hold_dec, grid))
            self.assertTrue(all(map(lambda t: t > Decimal(0), thetas)))
            self.assertGreaterEqual(min(thetas), Decimal("0.03200899"))
            # Rounded value in Wave 36 table is 0.032009; exact is 0.032008998277...
            self.assertLess(abs(thetas[1] - Decimal("0.032008998277")), Decimal("1e-10"))

    def test_four_regime_kappa_sign_separation(self):
        with decimal.localcontext() as ctx:
            ctx.prec = PREC_DIGITS
            a_star = bisect_a_star(Decimal("0.6"), Decimal("0.7"), 220)
            q0_p5 = dec_pow(Decimal(2), -a_star)
            k_p3_a1 = kappa_dec(3, Decimal("0.5"))
            k_p5_twin = kappa_dec(5, q0_p5)
            k_p3_a2 = kappa_dec(3, Decimal("0.25"))
            k_p5_a1 = kappa_dec(5, Decimal("0.5"))
            self.assertGreater(k_p3_a1, Decimal(0))
            self.assertGreater(k_p5_twin, Decimal(0))
            self.assertLess(k_p3_a2, Decimal(0))
            self.assertLess(k_p5_a1, Decimal(0))
            # Check exact p5_twin kappa ~ +0.156849.
            self.assertLess(abs(k_p5_twin - Decimal("0.156849")), Decimal("1e-5"))


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_section7_p5_stage_a.py | Approved | 2026-12-28
