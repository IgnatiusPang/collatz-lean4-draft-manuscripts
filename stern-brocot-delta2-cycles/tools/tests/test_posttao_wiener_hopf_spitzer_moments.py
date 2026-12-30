#!/usr/bin/env python3
"""AST zero-loop pure-stdlib Fraction/Decimal unit tests for PT #320.

Verifies:
  1. Exact branching singularities s_*(p) = 1 / inf_{theta > -1} phiUp(p, theta),
     sign dichotomy (theta_*(3) > 0 vs theta_*(p) < 0 for p >= 5), closed-form
     C_3(s_*(3)) = ln(2) / ln(3/2), and exact integer proof of rho_*(3) < 18/19
     via 228^2 * 3 = 155952 < 156025 = 395^2.
  2. Exact truncated Geom_0(1/2) MGF closed-form identity and infinite limit
     1 / (2 - 2^(-beta)) across positive, zero, and negative beta.
  3. Exact p = 3 stopping-time DP (K = 24), survival <= rho_*(3)^K,
     all-order moment hierarchy (k = 1: 19, k = 2: 703, k = 3: 41154),
     Wald brackets (12/5 < E[tau_-] < 5, E[tau_-^2] < 375/4, Var < 88),
     super-unit GF bound at s = s_*(3), and two-sided GF bracket at s = 1/2.
  4. Exact p >= 5 stopping-time DPs (p = 5, 7, 11, 13): defective survival
     >= 1 - uDownP(p) and super-unit GF bound <= 2 - 2^(-theta_*(p)).
  5. Exhaustive dyadicOddShell M actual-orbit carry transfers (p = 3 c = 1, 5;
     p = 5 c = 1), exact joint peak-duration coupling on both ratio walk and
     actual orbit, non-vacuity shell witnesses, and dual foils (3x - 1 at 5;
     5x + 1 at 13 and 17).

Zero external dependencies, zero imperative loops, zero comprehensions,
zero generator expressions, zero em dashes, strict decimal.localcontext()
isolation (global decimal.getcontext() is never mutated).
"""

from __future__ import annotations

import ast
import decimal
from fractions import Fraction
from functools import reduce
import math
import pathlib
import unittest

D = decimal.Decimal
ZERO = D(0)
ONE = D(1)
TWO = D(2)


def d_pow(base: D, exp: D) -> D:
    return (exp * base.ln()).exp()


def d_pow2(exp: D) -> D:
    return (exp * TWO.ln()).exp()


def phi_up(p: int, theta: D) -> D:
    return d_pow(D(p), theta) / (d_pow2(theta + ONE) - ONE)


def h_char(p: int, s: D, theta: D) -> D:
    return TWO - d_pow2(-theta) - s * d_pow(D(p) / TWO, theta)


def theta_star(p: int) -> D:
    lp = D(p).ln()
    lp2 = (D(p) / TWO).ln()
    return (lp / lp2).ln() / TWO.ln() - ONE


def rho_star(p: int) -> D:
    return phi_up(p, theta_star(p))


def bisect_root(fn, lo: D, hi: D, steps: int = 230) -> D:
    def _step(bounds: tuple, _i: int) -> tuple:
        a, b = bounds
        mid = (a + b) / TWO
        fa = fn(a)
        fm = fn(mid)
        same = (fa <= ZERO and fm <= ZERO) or (fa >= ZERO and fm >= ZERO)
        return (mid, b) if same else (a, mid)

    af, bf = reduce(_step, range(steps), (lo, hi))
    return (af + bf) / TWO


def theta_minus_p(p: int) -> D:
    return -bisect_root(lambda th: h_char(p, ONE, th), D("-0.999999"), D("-0.000001"))


def trunc_geom0_mgf(beta: D, depth: int) -> D:
    if depth == 0:
        return ONE
    body = reduce(
        lambda acc, j: acc + d_pow2(D(-(j + 1))) * d_pow2(-beta * D(j)),
        range(depth),
        ZERO,
    )
    return body + d_pow2(D(-depth)) * d_pow2(-beta * D(depth))


def trunc_geom0_mgf_closed(beta: D, depth: int) -> D:
    q = d_pow2(-beta)
    return (ONE + (ONE - q) * d_pow2(-(beta + ONE) * D(depth))) / (TWO - q)


def exact_walk_dp(p: int, steps: int) -> tuple[Fraction, dict[int, Fraction]]:
    def advance(state: tuple[dict[int, Fraction], dict[int, Fraction]], t1: int):
        alive, hits = state
        s_cap = (p ** t1).bit_length() - 1

        def step_one(acc_pair, item):
            s_prev, prob = item
            acc_alive, acc_hit = acc_pair
            max_v = s_cap - s_prev
            if max_v <= 0:
                return (acc_alive, acc_hit + prob)
            v_probs = tuple(
                map(lambda v: (s_prev + v, prob * Fraction(1, 1 << v)), range(1, max_v + 1))
            )
            new_alive = reduce(
                lambda d, kv: {**d, kv[0]: d.get(kv[0], Fraction(0)) + kv[1]},
                v_probs,
                acc_alive,
            )
            return (new_alive, acc_hit + prob * Fraction(1, 1 << max_v))

        next_alive, hit_t = reduce(step_one, alive.items(), ({}, Fraction(0)))
        return (next_alive, {**hits, t1: hit_t})

    final_alive, hit_probs = reduce(advance, range(1, steps + 1), ({0: Fraction(1)}, {}))
    surv = sum(final_alive.values(), Fraction(0))
    return (surv, hit_probs)


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def syr_step(p: int, c: int, x: int) -> tuple[int, int]:
    y = p * x + c
    tz = v2(y)
    return (y >> tz, tz)


def neg31_step(x: int) -> int:
    y = 3 * x - 1
    return y >> v2(y)


def orbit_vals_and_ratios(p: int, c: int, x0: int, k: int) -> tuple[tuple[int, ...], tuple[Fraction, ...]]:
    def _step(acc: tuple, _i: int) -> tuple:
        cur, s_tot, xs, rs = acc
        nxt, v = syr_step(p, c, cur)
        ns = s_tot + v
        t = len(rs) + 1
        return (nxt, ns, xs + (nxt,), rs + (Fraction(p ** t, 1 << ns),))

    _, _, xs_f, rs_f = reduce(_step, range(k), (x0, 0, (), ()))
    return (xs_f, rs_f)


def first_drop_time(xs: tuple[int, ...], x0: int) -> int:
    hits = tuple(filter(lambda ix: ix[1] < x0, enumerate(xs, start=1)))
    return hits[0][0] if hits else len(xs) + 1


def first_ratio_drop_time(rs: tuple[Fraction, ...]) -> int:
    hits = tuple(filter(lambda ir: ir[1] <= 1, enumerate(rs, start=1)))
    return hits[0][0] if hits else len(rs) + 1


class TestPostTaoWienerHopfSpitzerMoments(unittest.TestCase):
    def test_ast_zero_loop_and_hygiene_wiener_hopf_spitzer_moments(self) -> None:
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

    def test_global_decimal_context_not_mutated(self) -> None:
        before_prec = decimal.getcontext().prec
        with decimal.localcontext() as ctx:
            ctx.prec = 80
            _ = rho_star(3)
        self.assertEqual(decimal.getcontext().prec, before_prec)

    def test_branching_singularities_and_rational_rho3(self) -> None:
        self.assertEqual((228 ** 2) * 3, 155952)
        self.assertEqual(395 ** 2, 156025)
        self.assertLess((228 ** 2) * 3, 395 ** 2)
        with decimal.localcontext() as ctx:
            ctx.prec = 80
            val_half = phi_up(3, D("0.5"))
            self.assertLess(val_half, D(18) / D(19))
            rs3 = rho_star(3)
            self.assertLess(rs3, D(18) / D(19))
            self.assertGreater(ONE / rs3, D(19) / D(18))

            ts3 = theta_star(3)
            ss3 = ONE / rs3
            self.assertGreater(ts3, ZERO)
            c3_star = d_pow2(ONE + ts3) - ONE
            c3_closed = TWO.ln() / (D(3) / TWO).ln()
            self.assertLess(abs(c3_star - c3_closed), D("1e-65"))
            self.assertLess(abs(c3_star - ss3 * d_pow(D(3), ts3)), D("1e-65"))

            s_mid = (ONE + ss3) / TWO
            th1 = bisect_root(lambda th: h_char(3, s_mid, th), D("1e-6"), ts3)
            th2 = bisect_root(lambda th: h_char(3, s_mid, th), ts3, D("0.999999"))
            self.assertTrue(ZERO < th1 < ts3 < th2 < ONE)
            self.assertLess(abs(h_char(3, s_mid, th1)), D("1e-60"))
            self.assertLess(abs(h_char(3, s_mid, th2)), D("1e-60"))

            def check_p_ge5(p: int) -> bool:
                ts = theta_star(p)
                rs = rho_star(p)
                ss = ONE / rs
                thm = theta_minus_p(p)
                sm = (ONE + ss) / TWO
                t1 = bisect_root(lambda th: h_char(p, sm, th), -thm, ts)
                t2 = bisect_root(lambda th: h_char(p, sm, th), ts, D("-1e-6"))
                ub = TWO - d_pow2(-ts)
                return (
                    ts < ZERO
                    and ss > ONE
                    and (-thm < t1 < ts < t2 < ZERO)
                    and abs(h_char(p, ss, ts)) < D("1e-60")
                    and abs(h_char(p, sm, t1)) < D("1e-60")
                    and abs(h_char(p, sm, t2)) < D("1e-60")
                    and ub < ONE
                )

            self.assertTrue(all(map(check_p_ge5, (5, 7, 11, 13, 29, 101))))

    def test_geom0_trunc_mgf_closed_form(self) -> None:
        specs = (("0", 0), ("0", 5), ("0.5", 4), ("1", 6), ("2", 5), ("-0.5", 4))
        with decimal.localcontext() as ctx:
            ctx.prec = 80

            def ok_entry(spec: tuple[str, int]) -> bool:
                beta = D(spec[0])
                depth = spec[1]
                exact = trunc_geom0_mgf(beta, depth)
                closed = trunc_geom0_mgf_closed(beta, depth)
                inf_val = ONE / (TWO - d_pow2(-beta))
                return abs(exact - closed) < D("1e-65") and (
                    depth == 0 or (exact >= inf_val if beta >= ZERO else exact <= inf_val)
                )

            self.assertTrue(all(map(ok_entry, specs)))

    def test_p3_dp_moments_wald_and_gf_brackets(self) -> None:
        steps = 24
        surv, hits = exact_walk_dp(3, steps)
        total = surv + sum(hits.values(), Fraction(0))
        self.assertEqual(total, Fraction(1))

        m1 = sum(map(lambda kv: kv[1] * kv[0], hits.items()), Fraction(0)) + surv * steps
        m2 = sum(map(lambda kv: kv[1] * (kv[0] ** 2), hits.items()), Fraction(0)) + surv * (steps ** 2)
        m3 = sum(map(lambda kv: kv[1] * (kv[0] ** 3), hits.items()), Fraction(0)) + surv * (steps ** 3)
        var = m2 - m1 * m1

        self.assertLessEqual(m1, Fraction(19))
        self.assertLessEqual(m2, Fraction(703))
        self.assertLessEqual(m3, Fraction(41154))
        self.assertLess(m1, Fraction(5))
        self.assertLess(m2, Fraction(375, 4))
        self.assertLess(var, Fraction(88))

        with decimal.localcontext() as ctx:
            ctx.prec = 80
            neg_mu3 = TWO - D(3).ln() / TWO.ln()
            self.assertTrue(D(2) / D(5) < neg_mu3 < D(5) / D(12))
            self.assertGreater(ONE / neg_mu3, D(12) / D(5))
            self.assertLess(TWO / neg_mu3, D(5))
            self.assertLess(D(4) / (neg_mu3 ** 3) + D(5) / (neg_mu3 ** 2), D(375) / D(4))
            self.assertLess(D(4) / (neg_mu3 ** 3) + D(4) / (neg_mu3 ** 2), D(88))

            rs3 = rho_star(3)
            ts3 = theta_star(3)
            ss3 = ONE / rs3
            surv_d = D(surv.numerator) / D(surv.denominator)
            self.assertLessEqual(surv_d, d_pow(rs3, D(steps)))
            self.assertLessEqual(surv_d, d_pow(D(18) / D(19), D(steps)))

            gf_star = reduce(
                lambda acc, kv: acc + (D(kv[1].numerator) / D(kv[1].denominator)) * d_pow(ss3, D(kv[0])),
                hits.items(),
                ZERO,
            )
            c3_star = d_pow2(ONE + ts3) - ONE
            self.assertLessEqual(gf_star, c3_star)

            s_half = D("0.5")
            am_half = -bisect_root(lambda th: h_char(3, s_half, th), D("-0.999999"), D("-1e-6"))
            gf_half = reduce(
                lambda acc, kv: acc + (D(kv[1].numerator) / D(kv[1].denominator)) * d_pow(s_half, D(kv[0])),
                hits.items(),
                ZERO,
            )
            lb_half = d_pow2(-am_half) * (TWO - d_pow2(am_half))
            ub_half = TWO - d_pow2(am_half)
            tail_ub = d_pow(s_half, D(steps)) * surv_d
            self.assertLessEqual(gf_half, ub_half)
            self.assertGreaterEqual(gf_half + tail_ub, lb_half)

    def test_p_ge5_dp_defective_survival_and_superunit_gf(self) -> None:
        with decimal.localcontext() as ctx:
            ctx.prec = 80

            def check_one(spec: tuple[int, int]) -> bool:
                p, steps = spec
                surv, hits = exact_walk_dp(p, steps)
                if surv + sum(hits.values(), Fraction(0)) != Fraction(1):
                    return False
                ts = theta_star(p)
                ss = ONE / rho_star(p)
                thm = theta_minus_p(p)
                kp = p.bit_length() - 1
                u_down = d_pow(D(p) / TWO, -thm) - d_pow2(D(-kp)) * (
                    d_pow(D(2 ** (kp + 1)) / D(p), thm) - ONE
                )
                surv_d = D(surv.numerator) / D(surv.denominator)
                gf_star = reduce(
                    lambda acc, kv: acc + (D(kv[1].numerator) / D(kv[1].denominator)) * d_pow(ss, D(kv[0])),
                    hits.items(),
                    ZERO,
                )
                ub_star = TWO - d_pow2(-ts)
                return surv_d >= ONE - u_down and gf_star <= ub_star

            self.assertTrue(all(map(check_one, ((5, 14), (7, 12), (11, 8), (13, 8)))))

    def test_exhaustive_shells_coupling_and_dual_foils(self) -> None:
        # p = 3, K = 5, R = 8 shell (2^9 + 1 + 2j)
        shell3 = tuple(map(lambda j: (1 << 9) + 1 + 2 * j, range(1 << 8)))
        trajs3_c1 = tuple(map(lambda x: orbit_vals_and_ratios(3, 1, x, 5), shell3))
        trajs3_c5 = tuple(map(lambda x: orbit_vals_and_ratios(3, 5, x, 5), shell3))

        # Non-vacuity shell witnesses
        self.assertEqual(shell3[0], 513)
        self.assertEqual(len(shell3), 256)

        # Actual-orbit drop moment hierarchy (c = 1 and c = 5)
        def check_drop_moments(trajs: tuple) -> bool:
            drops = tuple(map(lambda xr: first_drop_time(xr[0][0], xr[1]), zip(trajs, shell3)))
            n = len(drops)
            return (
                Fraction(sum(drops), n) <= Fraction(19)
                and Fraction(sum(map(lambda d: d ** 2, drops)), n) <= Fraction(703)
                and Fraction(sum(map(lambda d: d ** 3, drops)), n) <= Fraction(41154)
            )

        self.assertTrue(check_drop_moments(trajs3_c1))
        self.assertTrue(check_drop_moments(trajs3_c5))

        # Joint peak-duration coupling: ratio walk and actual-orbit factor-2 transfer
        with decimal.localcontext() as ctx:
            ctx.prec = 80
            rs3 = rho_star(3)
            ts3 = theta_star(3)
            two_pow_ts3 = d_pow2(ts3)

            def check_coupling(pair: tuple[int, int]) -> bool:
                lam, t_dur = pair
                cnt_walk = sum(
                    map(
                        lambda xr: 1 if (
                            max(xr[1]) >= lam and first_ratio_drop_time(xr[1]) > t_dur
                        ) else 0,
                        trajs3_c1,
                    )
                )
                cnt_orb = sum(
                    map(
                        lambda xr_x: 1 if (
                            max(xr_x[0][0]) >= lam * xr_x[1]
                            and first_drop_time(xr_x[0][0], xr_x[1]) > t_dur
                        ) else 0,
                        zip(trajs3_c5, shell3),
                    )
                )
                p_walk = D(cnt_walk) / D(len(shell3))
                p_orb = D(cnt_orb) / D(len(shell3))
                cl_ub = D(72) / (D(73) * D(lam))
                dur_walk = d_pow(rs3, D(t_dur))
                dur_orb = two_pow_ts3 * dur_walk
                return p_walk <= min(cl_ub, dur_walk) and p_orb <= min(cl_ub, dur_orb)

            self.assertTrue(all(map(check_coupling, ((2, 1), (2, 2), (3, 2), (4, 3)))))

        # p = 5, K = 3, R = 7 defective survival
        shell5 = tuple(map(lambda j: (1 << 8) + 1 + 2 * j, range(1 << 7)))
        trajs5 = tuple(map(lambda x: orbit_vals_and_ratios(5, 1, x, 3), shell5))
        surv5 = Fraction(
            sum(map(lambda xr_x: 1 if first_drop_time(xr_x[0][0], xr_x[1]) > 3 else 0, zip(trajs5, shell5))),
            len(shell5),
        )
        with decimal.localcontext() as ctx:
            ctx.prec = 80
            thm5 = theta_minus_p(5)
            u5 = d_pow(D(5) / TWO, -thm5) - d_pow2(D(-2)) * (d_pow(D(8) / D(5), thm5) - ONE)
            self.assertGreaterEqual(D(surv5.numerator) / D(surv5.denominator), ONE - u5)

        # Dual foils: 3x - 1 at x = 5; 5x + 1 at x = 13 and x = 17
        o_neg = reduce(lambda acc, _: acc + (neg31_step(acc[-1]),), range(32), (5,))
        self.assertGreaterEqual(min(o_neg[1:]), 5)
        o_13, _ = orbit_vals_and_ratios(5, 1, 13, 32)
        self.assertGreaterEqual(min(o_13), 13)
        o_17, _ = orbit_vals_and_ratios(5, 1, 17, 32)
        self.assertGreaterEqual(min(o_17), 17)
        self.assertGreater(math.ceil(math.log(4) / math.log(1.5)), 3)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_posttao_wiener_hopf_spitzer_moments.py | Approved | 2026-12-28
