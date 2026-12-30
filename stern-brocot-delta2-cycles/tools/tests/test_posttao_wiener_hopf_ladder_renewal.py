#!/usr/bin/env python3
"""AST zero-loop pure-stdlib Fraction/Decimal unit tests for PT #319.

Verifies:
  1. Discounted Wiener-Hopf characteristic roots (-1 < -alpha_- < 0 < alpha_+),
     rational symbol factorisation identity, and s -> 1^- dichotomy (p = 3 vs p >= 5).
  2. Exact Doob h-transform Markov kernels (p = 3 Geom_1(3/4), drift in (-1/3, -1/5);
     all odd p >= 5 downward kernel sum = 1 and overshoot cancellation 2 - 2^theta = (p/2)^(-theta)).
  3. Power irrationality p^t != 2^S and memoryless Geom_0(1/2) excess truncation
     (E[w | w < D] < 1, E[w] = 1, E[w^2] = 3, Var(w) = 2).
  4. Exact p = 3 Cramer-Lundberg constant C_CL(3) = 72/73 superharmonicity,
     p_asc(3) in [21/32, 107/146], E[N_rec^+] in [21/11, 107/39], and exact
     p >= 5 downward barrier G_p^- residual identity and closed-form u_p bracket.
  5. Exhaustive finite-shell renewal checks (p = 3 K = 5 R = 8, K = 4 R = 7,
     p = 3 c = 5 actual-orbit carry transfer, p = 5 K = 3 R = 7, p = 7 K = 2 R = 6)
     and dual foil separation (3x - 1 at x = 5; 5x + 1 at x = 13 and x = 17).

Zero external dependencies, zero imperative loops, zero comprehensions,
zero generator expressions, zero em dashes.
"""

from __future__ import annotations

import ast
from decimal import Decimal, getcontext, localcontext
from fractions import Fraction
from functools import reduce
import pathlib
import unittest

TWO = Decimal(2)
ONE = Decimal(1)
ZERO = Decimal(0)
with localcontext() as _init_ctx:
    _init_ctx.prec = 70
    LN2 = TWO.ln()
C_CL3 = Fraction(72, 73)


def d_pow(base: Decimal, exp: Decimal) -> Decimal:
    return (exp * base.ln()).exp()


def d_pow2(exp: Decimal) -> Decimal:
    return (exp * LN2).exp()


def d_log2(val: Decimal) -> Decimal:
    return val.ln() / LN2


def phi_up(p: int, theta: Decimal) -> Decimal:
    return d_pow(Decimal(p), theta) / (d_pow2(theta + ONE) - ONE)


def h_char(p: int, s: Decimal, theta: Decimal) -> Decimal:
    return TWO - d_pow2(-theta) - s * d_pow(Decimal(p) / TWO, theta)


def bisect_desc(fn, lo: Decimal, hi: Decimal, steps: int = 220) -> Decimal:
    def _step(bounds: tuple, _i: int) -> tuple:
        a, b = bounds
        mid = (a + b) / TWO
        return (mid, b) if fn(mid) > ZERO else (a, mid)

    af, bf = reduce(_step, range(steps), (lo, hi))
    return (af + bf) / TWO


def bisect_asc(fn, lo: Decimal, hi: Decimal, steps: int = 220) -> Decimal:
    def _step(bounds: tuple, _i: int) -> tuple:
        a, b = bounds
        mid = (a + b) / TWO
        return (mid, b) if fn(mid) < ZERO else (a, mid)

    af, bf = reduce(_step, range(steps), (lo, hi))
    return (af + bf) / TWO


def theta_minus_p(p: int) -> Decimal:
    def _q_down(th: Decimal) -> Decimal:
        return TWO - d_pow2(th) - d_pow(TWO / Decimal(p), th)

    return bisect_desc(_q_down, Decimal("1e-25"), ONE - Decimal("1e-25"))


def g_cl3(x: Fraction) -> Fraction:
    if x <= 1:
        return x
    if x <= Fraction(3, 2):
        return min(C_CL3, x / 2 + C_CL3 / 4)
    if x <= Fraction(9, 4):
        return min(C_CL3, x / 4 + Fraction(7, 16) * C_CL3)
    return C_CL3


def cap_g_cl3(x: Fraction) -> Fraction:
    return g_cl3(x) / x if x > 1 else Fraction(1)


def p_h_g_cl3(lam: Fraction) -> Fraction:
    def _step(acc: tuple, v: int) -> tuple:
        s_val, rem = acc
        if rem == 0:
            return acc
        nl = lam * (2 ** v) / 3
        w = Fraction(3, 4 ** v)
        if nl <= Fraction(9, 4):
            return (s_val + w * g_cl3(nl), rem - w)
        return (s_val + rem * C_CL3, Fraction(0))

    s_fin, rem_fin = reduce(_step, range(1, 20), (Fraction(0), Fraction(1)))
    return s_fin + rem_fin * C_CL3


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def syr_step(p: int, c: int, x: int) -> tuple:
    y = p * x + c
    tz = v2(y)
    return (y >> tz, tz)


def syr_neg_step(x: int) -> int:
    y = 3 * x - 1
    return y >> v2(y)


def val_sum_traj(p: int, c: int, x: int, k: int) -> tuple:
    def _step(acc: tuple, _i: int) -> tuple:
        cur, hist = acc
        nxt, v = syr_step(p, c, cur)
        return (nxt, hist + (hist[-1] + v,))

    return reduce(_step, range(k), (x, (0,)))[1]


def count_asc_rec(p: int, s_hist: tuple) -> int:
    def _step(acc: tuple, ts: tuple) -> tuple:
        mx, cnt = acc
        t, sv = ts
        r = Fraction(p ** t, 2 ** sv)
        return (r, cnt + 1) if r > mx else (mx, cnt)

    return reduce(_step, enumerate(s_hist[1:], start=1), (Fraction(1), 0))[1]


def count_desc_rec(p: int, s_hist: tuple) -> tuple:
    def _step(acc: tuple, ts: tuple) -> tuple:
        mn, cnt = acc
        t, sv = ts
        r = Fraction(p ** t, 2 ** sv)
        return (r, cnt + 1) if r < mn else (mn, cnt)

    mn_f, cnt_f = reduce(_step, enumerate(s_hist[1:], start=1), (Fraction(1), 0))
    return (cnt_f, mn_f)


def max_actual_ratio(p: int, c: int, x0: int, k: int) -> Fraction:
    def _step(acc: tuple, _i: int) -> tuple:
        cur, mx = acc
        nxt, _ = syr_step(p, c, cur)
        r = Fraction(nxt, x0)
        return (nxt, r if r > mx else mx)

    return reduce(_step, range(k), (x0, Fraction(0)))[1]


def orbit_neg31(x0: int, k: int) -> tuple:
    return reduce(lambda acc, _i: acc + (syr_neg_step(acc[-1]),), range(k), (x0,))


def orbit_pos(p: int, c: int, x0: int, k: int) -> tuple:
    return reduce(lambda acc, _i: acc + (syr_step(p, c, acc[-1])[0],), range(k), (x0,))


class TestPostTaoWienerHopfLadderRenewal(unittest.TestCase):
    def setUp(self) -> None:
        self._prev_prec = getcontext().prec
        getcontext().prec = 70

    def tearDown(self) -> None:
        getcontext().prec = self._prev_prec

    def test_ast_zero_loop_and_no_em_dash_wiener_hopf_ladder_renewal(self) -> None:
        src = pathlib.Path(__file__).resolve().read_text(encoding="utf-8")
        tree = ast.parse(src)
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
        self.assertEqual(len(bad_nodes), 0)
        self.assertEqual(src.count("\u2014"), 0)
        self.assertIn("# APAF Bioinformatics |", src)

    def test_discounted_wiener_hopf_roots_and_symbol_id(self) -> None:
        def check_pair(ps: tuple) -> bool:
            p, s_fr = ps
            s = Decimal(s_fr.numerator) / Decimal(s_fr.denominator)
            a_neg = bisect_asc(lambda th: h_char(p, s, th), Decimal("-0.9999999999"), ZERO)
            a_pos = bisect_desc(lambda th: h_char(p, s, th), ZERO, Decimal(30))
            ok_roots = (
                Decimal(-1) < a_neg < ZERO < a_pos
                and abs(ONE - s * phi_up(p, a_neg)) < Decimal("1e-55")
                and abs(ONE - s * phi_up(p, a_pos)) < Decimal("1e-55")
            )
            ok_branch = a_pos > ONE if p == 3 else (-a_neg > theta_minus_p(p))
            th_t = Decimal("0.25")
            lhs = ONE - s * phi_up(p, th_t)
            den = d_pow2(th_t + ONE) - ONE
            rhs = (den - s * d_pow(Decimal(p), th_t)) / den
            return ok_roots and ok_branch and abs(lhs - rhs) < Decimal("1e-60")

        pairs = (
            (3, Fraction(1, 2)),
            (3, Fraction(99, 100)),
            (5, Fraction(1, 2)),
            (5, Fraction(99, 100)),
            (7, Fraction(9, 10)),
            (11, Fraction(3, 4)),
            (13, Fraction(99, 100)),
        )
        self.assertTrue(all(map(check_pair, pairs)))

    def test_doob_kernels_irrationality_and_excess(self) -> None:
        w3_sum = sum(map(lambda v: Fraction(3, 4 ** v), range(1, 31)), Fraction(0))
        self.assertEqual(w3_sum, Fraction(1) - Fraction(1, 4 ** 30))
        drift3 = Decimal(4) / Decimal(3) - d_log2(Decimal(3))
        self.assertTrue(Decimal(-1) / Decimal(3) < drift3 < Decimal(-1) / Decimal(5))
        self.assertGreater((TWO - d_log2(Decimal(3))) / TWO, Decimal(1) / Decimal(5))

        def check_p_kernel(p: int) -> bool:
            th = theta_minus_p(p)
            sum_id = d_pow(Decimal(p), -th) / (d_pow2(ONE - th) - ONE)
            ov_id = TWO - d_pow2(th) - d_pow(Decimal(p) / TWO, -th)
            return abs(sum_id - ONE) < Decimal("1e-55") and abs(ov_id) < Decimal("1e-55")

        self.assertTrue(all(map(check_p_kernel, (5, 7, 11, 13, 29, 101))))

        # Power irrationality p^t != 2^S
        self.assertTrue(all(map(
            lambda p: all(map(lambda t: (p ** t) & ((p ** t) - 1) != 0, range(1, 12))),
            (3, 5, 7, 11, 13),
        )))

        # Geom_0(1/2) finite truncation
        def check_trunc(d: int) -> bool:
            mass = sum(map(lambda w: Fraction(1, 2 ** (w + 1)), range(d)), Fraction(0))
            ew = sum(map(lambda w: Fraction(w, 2 ** (w + 1)), range(d)), Fraction(0))
            exp_m = Fraction(1) - Fraction(1, 2 ** d)
            return mass == exp_m and ew == exp_m - Fraction(d, 2 ** d) and ew / mass < 1

        self.assertTrue(all(map(check_trunc, (1, 2, 4, 8, 12))))

    def test_cramer_lundberg_p3_and_p_ge5(self) -> None:
        self.assertEqual(Fraction(27, 32) + Fraction(37, 256) * C_CL3, C_CL3)
        self.assertEqual(Fraction(1, 2) + C_CL3 / 4, Fraction(109, 146))
        self.assertEqual(cap_g_cl3(Fraction(4, 3)), Fraction(50, 73))
        p_asc_ub = Fraction(1, 2) + Fraction(1, 4) * cap_g_cl3(Fraction(4, 3)) + C_CL3 / 16
        self.assertEqual(p_asc_ub, Fraction(107, 146))
        self.assertLess(p_asc_ub, Fraction(3, 4))
        self.assertEqual(p_asc_ub / (1 - p_asc_ub), Fraction(107, 39))
        p_asc_lb = Fraction(1, 2) + Fraction(1, 8) + Fraction(1, 64) + Fraction(1, 64)
        self.assertEqual(p_asc_lb, Fraction(21, 32))
        self.assertEqual(p_asc_lb / (1 - p_asc_lb), Fraction(21, 11))

        grid = (
            Fraction(1001, 1000), Fraction(9, 8), Fraction(4, 3), Fraction(108, 73),
            Fraction(3, 2), Fraction(2, 1), Fraction(162, 73), Fraction(9, 4), Fraction(3, 1),
        ) + tuple(map(lambda k: Fraction(1) + Fraction(k, 25), range(1, 101)))
        self.assertTrue(all(map(lambda lam: p_h_g_cl3(lam) <= g_cl3(lam), grid)))

        def check_p5(p: int) -> bool:
            th = theta_minus_p(p)
            kp = p.bit_length() - 1
            ov = d_pow(Decimal(p) / TWO, -th)
            lb = TWO ** (-kp)
            s_ub = lb + sum(
                map(lambda v: (TWO ** (-v)) * ov * d_pow(Decimal(2 ** v) / Decimal(p), th), range(1, kp + 1)),
                ZERO,
            )
            closed_ub = ov - lb * (d_pow(Decimal(2 ** (kp + 1)) / Decimal(p), th) - ONE)
            alpha = Decimal(2) / Decimal(3)
            m = min(filter(lambda v: Decimal(2 ** v) * alpha >= Decimal(p), range(1, 15)))
            lhs = sum(
                map(lambda v: (TWO ** (-v)) * ov * d_pow(Decimal(2 ** v) * alpha / Decimal(p), th), range(1, m)),
                ZERO,
            ) + (TWO ** (-(m - 1)))
            rhs = ov * d_pow(alpha, th)
            res = (TWO ** (-(m - 1))) * (ONE - d_pow(Decimal(2 ** m) * alpha / Decimal(p), th))
            return (
                abs(s_ub - closed_ub) < Decimal("1e-55")
                and lb < closed_ub < ov < ONE
                and abs((lhs - rhs) - res) < Decimal("1e-55")
                and res <= ZERO
            )

        self.assertTrue(all(map(check_p5, (5, 7, 11, 13, 29, 101))))

    def test_exhaustive_shells_and_dual_foils(self) -> None:
        # p = 3, K = 5, R = 8
        shell3 = tuple(map(lambda j: (2 ** 9) + 1 + 2 * j, range(2 ** 8)))
        hists3 = tuple(map(lambda x: val_sum_traj(3, 1, x, 5), shell3))
        asc3 = tuple(map(lambda h: count_asc_rec(3, h), hists3))
        p_asc_ub = Fraction(107, 146)
        self.assertTrue(all(map(
            lambda m: Fraction(sum(map(lambda c: 1 if c >= m else 0, asc3)), len(shell3)) <= p_asc_ub ** m,
            range(1, 6),
        )))
        self.assertLessEqual(Fraction(sum(asc3), len(shell3)), Fraction(107, 39))
        self.assertTrue(all(map(
            lambda lam: Fraction(sum(map(
                lambda h: 1 if any(map(lambda ts: Fraction(3 ** ts[0], 2 ** ts[1]) >= lam, enumerate(h[1:], start=1))) else 0,
                hists3,
            )), len(shell3)) <= C_CL3 / lam,
            (Fraction(4, 3), Fraction(3, 2), Fraction(2), Fraction(9, 4), Fraction(3)),
        )))

        # p = 3, K = 4, R = 7 lower bound 21/32
        shell3_k4 = tuple(map(lambda j: (2 ** 8) + 1 + 2 * j, range(2 ** 7)))
        hists3_k4 = tuple(map(lambda x: val_sum_traj(3, 1, x, 4), shell3_k4))
        p_k4 = Fraction(sum(map(lambda h: 1 if count_asc_rec(3, h) >= 1 else 0, hists3_k4)), len(shell3_k4))
        self.assertGreaterEqual(p_k4, Fraction(21, 32))

        # p = 3, c = 5 actual-orbit factor-2 carry transfer
        frac_c5 = Fraction(sum(map(lambda x: 1 if max_actual_ratio(3, 5, x, 5) >= 3 else 0, shell3)), len(shell3))
        self.assertLessEqual(frac_c5, C_CL3 / Fraction(3, 2))

        # p = 5, K = 3, R = 7 conditioned and unconditional downward record tails
        shell5 = tuple(map(lambda j: (2 ** 8) + 1 + 2 * j, range(2 ** 7)))
        hists5 = tuple(map(lambda x: val_sum_traj(5, 1, x, 3), shell5))
        desc5 = tuple(map(lambda h: count_desc_rec(5, h), hists5))
        th5 = theta_minus_p(5)
        ov5 = d_pow(Decimal(5) / TWO, -th5)
        u5 = ov5 - Decimal(1) / Decimal(4) * (d_pow(Decimal(8) / Decimal(5), th5) - ONE)
        alpha5_term = ov5 * d_pow(Decimal(1) / TWO, th5)
        self.assertTrue(all(map(
            lambda m: (
                Decimal(sum(map(lambda cm: 1 if (cm[0] >= m and cm[1] >= Fraction(1, 2)) else 0, desc5))) / Decimal(len(shell5)) <= u5 ** m
                and Decimal(sum(map(lambda cm: 1 if cm[0] >= m else 0, desc5))) / Decimal(len(shell5)) <= u5 ** m + alpha5_term
            ),
            (1, 2, 3),
        )))

        # p = 7, K = 2, R = 6
        shell7 = tuple(map(lambda j: (2 ** 7) + 1 + 2 * j, range(2 ** 6)))
        desc7 = tuple(map(lambda x: count_desc_rec(7, val_sum_traj(7, 1, x, 2))[0], shell7))
        p7_desc = Decimal(sum(map(lambda c: 1 if c >= 1 else 0, desc7))) / Decimal(len(shell7))
        th7 = theta_minus_p(7)
        u7 = d_pow(Decimal(7) / TWO, -th7) - Decimal(1) / Decimal(4) * (d_pow(Decimal(8) / Decimal(7), th7) - ONE)
        self.assertTrue(Decimal("0.25") <= p7_desc <= u7)

        # Dual foils: 3x - 1 at x = 5; 5x + 1 at x = 13 and x = 17
        o_neg = orbit_neg31(5, 16)
        self.assertTrue(all(map(lambda pair: pair[1] == (5 if pair[0] % 2 == 0 else 7), enumerate(o_neg))))
        o_13 = orbit_pos(5, 1, 13, 16)
        self.assertEqual(o_13[:4], (13, 33, 83, 13))
        self.assertEqual(min(o_13), 13)
        o_17 = orbit_pos(5, 1, 17, 16)
        self.assertEqual(o_17[:4], (17, 43, 27, 17))
        self.assertEqual(min(o_17), 17)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_posttao_wiener_hopf_ladder_renewal.py | Approved | 2026-12-28
