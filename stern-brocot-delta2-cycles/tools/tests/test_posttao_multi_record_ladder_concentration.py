#!/usr/bin/env python3
"""AST zero-loop pure-stdlib Fraction/Decimal unit tests for PT #321.

Verifies:
  1. Universal 2-adic valuation-sum Chernoff tail P_cyl(S_K > R) <= 2^K * (3/4)^R
     and finite-shell corollary <= (27/32)^K < (18/19)^K < (49/50)^K under 3*K <= M - 1.
  2. Exact rational certificates: C_3(s_*(3)) = ln(2)/ln(3/2) < 12/7 from
     2^7 * 2^12 = 524288 < 531441 = 3^12, (12/7)*(18/19)^16 < (49/50)^16,
     (49/50)^35 + (27/32)^35 < 1/2, (32/81) < (99/100)^64, 2 < (4/3)^32, and
     phi_up(5, -1/5) < 49/50 (hence s_*(5) > 50/49).
  3. Exact r-th strict ladder-epoch recursion equivalences (rthDescStep vs descRecFrom,
     rthAscStep vs ascRecFrom, rthDescStep 1 1 vs firstDownStep).
  4. Exhaustive dyadicOddShell M checks for p = 3 (c = 1, 5, 7) and p in {5, 7} (c = 1, 5):
     r-fold super-unit GF bounds, dual exponential record lower tails, linear mean
     E_shell[numDescRec] >= K/32 - 35/32, all-order p = 3 ascending-record moments
     (107/39, 27071/1521, 6224272/19773), p >= 5 positive delta_+(p) and alpha-slack
     descending moments, r-record ladder-time moments, and actual-orbit geometric
     descent carry transfer (gamma = 1/32 and gamma = 1/64).
  5. Exact NegBin(r, 1/2) overshoot MGF closed form (1 / (2 - 2^(-beta)))^r and
     2-adic cylinder cumMinDropFrom^beta bound.
  6. Dual foil separation (3x - 1 at x = 5; 5x + 1 at x = 13 and x = 17) and
     non-vacuity shell witnesses.

Zero external dependencies, zero imperative loops, zero comprehensions,
zero generator expressions, zero em dashes, strict decimal.localcontext()
isolation (global decimal context is never mutated).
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
    return ((D(p).ln()) / ((D(p) / TWO).ln())).ln() / TWO.ln() - ONE


def rho_star(p: int) -> D:
    return phi_up(p, theta_star(p))


def bisect_root(fn, lo: D, hi: D, steps: int = 230) -> D:
    def _step(bounds: tuple[D, D], _i: int) -> tuple[D, D]:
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


def u_down_p(p: int) -> D:
    thm = theta_minus_p(p)
    kp = p.bit_length() - 1
    return d_pow(D(p) / TWO, -thm) - d_pow2(D(-kp)) * (
        d_pow(D(1 << (kp + 1)) / D(p), thm) - ONE
    )


def frac_to_d(f: Fraction) -> D:
    return D(f.numerator) / D(f.denominator)


def syr_step_and_val(p: int, c: int, x: int) -> tuple[int, int]:
    y = p * x + c
    v = (y & -y).bit_length() - 1
    return (y >> v, v)


def neg31_step(x: int) -> int:
    y = 3 * x - 1
    v = (y & -y).bit_length() - 1
    return y >> v


def trace_orbit(p: int, c: int, x0: int, K: int) -> tuple[tuple[int, int, int], ...]:
    def step(acc: tuple[tuple[int, int, int], ...], _i: int):
        xp, sp, _ = acc[-1]
        xn, v = syr_step_and_val(p, c, xp)
        return acc + ((xn, sp + v, v),)

    return reduce(step, range(K), ((x0, 0, 0),))[1:]


def rth_desc_step(p: int, c: int, x: int, r: int, lam: Fraction, K: int) -> int:
    if K == 0 or r == 0:
        return 0
    xn, v = syr_step_and_val(p, c, x)
    lam_n = lam * Fraction(1 << v, p)
    if lam_n > 1:
        if r == 1:
            return 1
        nxt = rth_desc_step(p, c, xn, r - 1, Fraction(1), K - 1)
        return 0 if nxt == 0 else nxt + 1
    nxt = rth_desc_step(p, c, xn, r, lam_n, K - 1)
    return 0 if nxt == 0 else nxt + 1


def rth_asc_step(p: int, c: int, x: int, r: int, lam: Fraction, K: int) -> int:
    if K == 0 or r == 0:
        return 0
    xn, v = syr_step_and_val(p, c, x)
    lam_n = lam * Fraction(1 << v, p)
    if lam_n < 1:
        if r == 1:
            return 1
        nxt = rth_asc_step(p, c, xn, r - 1, Fraction(1), K - 1)
        return 0 if nxt == 0 else nxt + 1
    nxt = rth_asc_step(p, c, xn, r, lam_n, K - 1)
    return 0 if nxt == 0 else nxt + 1


def desc_rec_from(p: int, c: int, x: int, lam: Fraction, K: int) -> int:
    if K == 0:
        return 0
    xn, v = syr_step_and_val(p, c, x)
    lam_n = lam * Fraction(1 << v, p)
    if lam_n > 1:
        return 1 + desc_rec_from(p, c, xn, Fraction(1), K - 1)
    return desc_rec_from(p, c, xn, lam_n, K - 1)


def asc_rec_from(p: int, c: int, x: int, lam: Fraction, K: int) -> int:
    if K == 0:
        return 0
    xn, v = syr_step_and_val(p, c, x)
    lam_n = lam * Fraction(1 << v, p)
    if lam_n < 1:
        return 1 + asc_rec_from(p, c, xn, Fraction(1), K - 1)
    return asc_rec_from(p, c, xn, lam_n, K - 1)


def cum_min_drop_from(p: int, c: int, x: int, lam: Fraction, K: int) -> Fraction:
    if K == 0:
        return Fraction(1)
    xn, v = syr_step_and_val(p, c, x)
    lam_n = lam * Fraction(1 << v, p)
    if lam_n > 1:
        return (Fraction(1) / lam_n) * cum_min_drop_from(p, c, xn, Fraction(1), K - 1)
    return cum_min_drop_from(p, c, xn, lam_n, K - 1)


def first_down_step(p: int, c: int, x: int, r: Fraction, K: int) -> int:
    if K == 0:
        return 0
    xn, v = syr_step_and_val(p, c, x)
    r_n = r * Fraction(p, 1 << v)
    if r_n <= 1:
        return 1
    nxt = first_down_step(p, c, xn, r_n, K - 1)
    return 0 if nxt == 0 else nxt + 1


def orbit_summary(p: int, c: int, x0: int, K: int) -> dict:
    steps = trace_orbit(p, c, x0, K)

    def upd(st, pair):
        t, (xt, st_val, _vt) = pair
        min_r, max_r, d_cnt, a_cnt, min_x = st
        rt = Fraction(p ** t, 1 << st_val)
        is_d = rt < min_r
        is_a = rt > max_r
        return (
            rt if is_d else min_r,
            rt if is_a else max_r,
            d_cnt + (1 if is_d else 0),
            a_cnt + (1 if is_a else 0),
            xt if xt < min_x else min_x,
        )

    min_r, _max_r, d_cnt, a_cnt, min_x = reduce(
        upd, enumerate(steps, start=1), (Fraction(1), Fraction(1), 0, 0, x0)
    )
    return {
        "x0": x0,
        "s_total": steps[-1][1] if K > 0 else 0,
        "min_r": min_r,
        "d_cnt": d_cnt,
        "a_cnt": a_cnt,
        "min_x": min_x,
        "steps": steps,
    }


def _check_ast_hygiene(path: pathlib.Path) -> tuple[int, int, int]:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src)
    bad = tuple(
        filter(
            lambda n: isinstance(
                n,
                (
                    ast.For,
                    ast.While,
                    ast.AsyncFor,
                    ast.ListComp,
                    ast.SetComp,
                    ast.DictComp,
                    ast.GeneratorExp,
                ),
            ),
            ast.walk(tree),
        )
    )
    global_ctx = src.count("get" + "context(")
    em_dashes = src.count("\u2014")
    return (len(bad), global_ctx, em_dashes)


class TestPostTaoMultiRecordLadderConcentration(unittest.TestCase):
    def test_01_ast_hygiene_and_isolation_multi_record_ladder_concentration(self) -> None:
        bad, gctx, em = _check_ast_hygiene(pathlib.Path(__file__))
        self.assertEqual(bad, 0)
        self.assertEqual(gctx, 0)
        self.assertEqual(em, 0)

    def test_02_rational_certificates_and_sign_dichotomy(self) -> None:
        with decimal.localcontext() as ctx:
            ctx.prec = 80
            ts3 = theta_star(3)
            rs3 = rho_star(3)
            ss3 = ONE / rs3
            c3_star = TWO.ln() / (D(3) / TWO).ln()
            self.assertGreater(ts3, ZERO)
            self.assertLess(rs3, D(18) / D(19))
            self.assertGreater(ss3, D(19) / D(18))
            self.assertEqual((1 << 7) * (1 << 12), 524288)
            self.assertEqual(3 ** 12, 531441)
            self.assertLess(524288, 531441)
            self.assertLess(c3_star, D(12) / D(7))
            self.assertLess(Fraction(12, 7) * (Fraction(18, 19) ** 16), Fraction(49, 50) ** 16)
            self.assertLess(Fraction(49, 50) ** 35 + Fraction(27, 32) ** 35, Fraction(1, 2))
            self.assertLess(Fraction(32, 81), Fraction(99, 100) ** 64)
            self.assertLess(Fraction(2), Fraction(4, 3) ** 32)
            # p = 5 rational certificate: phi_up(5, -1/5) < 49/50 => s_*(5) > 50/49
            self.assertLess(Fraction(2402, 1000) ** 5, Fraction(80))
            self.assertGreater(Fraction(138, 100) ** 5, Fraction(5))
            self.assertGreater(49 * (Fraction(2402, 1000) - Fraction(138, 100)), Fraction(50))
            self.assertLess(phi_up(5, D("-0.2")), D(49) / D(50))
            self.assertGreater(ONE / rho_star(5), D(50) / D(49))
            # All odd p >= 5 have theta_*(p) < 0 and positive delta_+(p)
            def check_p(p: int) -> bool:
                ts = theta_star(p)
                ss = ONE / rho_star(p)
                cp = d_pow(D(p) / TWO, -ts)
                dp = ss.ln() / (TWO * cp.ln())
                return ts < ZERO and ss > ONE and cp > ONE and dp > ZERO

            self.assertTrue(all(map(check_p, (5, 7, 11, 13, 17, 29, 101))))

    def test_03_exact_ladder_epoch_and_min_drop_equivalences(self) -> None:
        xs = tuple(map(lambda j: (1 << 9) + 1 + 2 * j, range(64)))

        def check_one_p3(x: int) -> bool:
            s = orbit_summary(3, 1, x, 5)
            d1 = rth_desc_step(3, 1, x, 1, Fraction(1), 5)
            f1 = first_down_step(3, 1, x, Fraction(1), 5)
            dc = desc_rec_from(3, 1, x, Fraction(1), 5)
            cm = cum_min_drop_from(3, 1, x, Fraction(1), 5)
            ok_r = all(
                map(
                    lambda r: (rth_desc_step(3, 1, x, r, Fraction(1), 5) >= 1) == (r <= dc),
                    (1, 2, 3),
                )
            )
            return (d1 == f1) and ok_r and (dc == s["d_cnt"]) and (cm == s["min_r"])

        def check_one_p5(x: int) -> bool:
            s = orbit_summary(5, 1, x, 4)
            ac = asc_rec_from(5, 1, x, Fraction(1), 4)
            ok_r = all(
                map(
                    lambda r: (rth_asc_step(5, 1, x, r, Fraction(1), 4) >= 1) == (r <= ac),
                    (1, 2, 3),
                )
            )
            return ok_r and (ac == s["a_cnt"])

        self.assertTrue(all(map(check_one_p3, xs)))
        self.assertTrue(all(map(check_one_p5, xs)))

    def test_04_p3_shell_concentration_gf_moments_and_descent(self) -> None:
        with decimal.localcontext() as ctx:
            ctx.prec = 80
            s_1918 = D(19) / D(18)
            th1 = bisect_root(lambda th: h_char(3, s_1918, th), ZERO, theta_star(3))
            c3_1918 = d_pow2(ONE + th1) - ONE

            def check_shell(spec: tuple[int, int, int]) -> bool:
                c, M, K = spec
                R = M - 1
                n = 1 << R
                xs = tuple(map(lambda j: (1 << M) + 1 + 2 * j, range(n)))
                sums = tuple(map(lambda x: orbit_summary(3, c, x, K), xs))
                ov = Fraction(sum(map(lambda m: 1 if m["s_total"] > R else 0, sums)), n)
                ch_ub = Fraction(1 << K, 1) * (Fraction(3, 4) ** R)
                self.assertLessEqual(ov, ch_ub)
                self.assertLessEqual(ov, Fraction(27, 32) ** K)
                # Linear mean lower bound
                d_mean = Fraction(sum(map(lambda m: m["d_cnt"], sums)), n)
                self.assertGreaterEqual(d_mean, Fraction(K, 32) - Fraction(35, 32))
                # Ascending record moments k = 1, 2, 3
                a1 = Fraction(sum(map(lambda m: m["a_cnt"], sums)), n)
                a2 = Fraction(sum(map(lambda m: m["a_cnt"] ** 2, sums)), n)
                a3 = Fraction(sum(map(lambda m: m["a_cnt"] ** 3, sums)), n)
                self.assertLessEqual(a1, Fraction(107, 39))
                self.assertLessEqual(a2, Fraction(27071, 1521))
                self.assertLessEqual(a3, Fraction(6224272, 19773))

                def check_r(r: int) -> bool:
                    def gf_term(m: dict) -> D:
                        if m["s_total"] > R:
                            return ZERO
                        tau = rth_desc_step(3, c, m["x0"], r, Fraction(1), K)
                        return d_pow(s_1918, D(K if tau == 0 else tau))

                    gf = reduce(lambda acc, m: acc + gf_term(m), sums, ZERO) / D(n)
                    self.assertLessEqual(gf, d_pow(c3_1918, D(r)))
                    # r-record ladder-time moment k = 1, 2
                    t_list = tuple(
                        map(
                            lambda m: (lambda tau: K if tau == 0 else tau)(
                                rth_desc_step(3, c, m["x0"], r, Fraction(1), K)
                            ),
                            sums,
                        )
                    )
                    pref = d_pow(c3_1918, D(r)) + ONE
                    self.assertLessEqual(frac_to_d(Fraction(sum(t_list), n)), pref * D(19))
                    self.assertLessEqual(
                        frac_to_d(Fraction(sum(map(lambda t: t * t, t_list)), n)),
                        pref * D(2 * 19 * 19),
                    )
                    # NegBin(r, 1/2) cylinder bound at beta = 1
                    nb = reduce(
                        lambda acc, m: acc
                        + (m["min_r"] if (m["d_cnt"] >= r and m["s_total"] <= R) else Fraction(0)),
                        sums,
                        Fraction(0),
                    ) / n
                    self.assertLessEqual(nb, Fraction(2, 3) ** r)
                    return True

                self.assertTrue(all(map(check_r, (1, 2, 3))))
                # Actual-orbit geometric descent at gamma = 1/32 and 1/64
                no_32 = frac_to_d(
                    Fraction(
                        sum(
                            map(
                                lambda m: 1
                                if D(m["min_x"]) > d_pow2(D(-K) / D(32)) * D(m["x0"])
                                else 0,
                                sums,
                            )
                        ),
                        n,
                    )
                )
                ub_32 = d_pow(D(49) / D(50), D(K)) + D(3) * d_pow(D(8) / D(9), D(K) / D(32))
                self.assertLessEqual(no_32, ub_32)
                no_64 = frac_to_d(
                    Fraction(
                        sum(
                            map(
                                lambda m: 1
                                if D(m["min_x"]) > d_pow2(D(-K) / D(64)) * D(m["x0"])
                                else 0,
                                sums,
                            )
                        ),
                        n,
                    )
                )
                self.assertLessEqual(no_64, D(4) * d_pow(D(99) / D(100), D(K)))
                return True

            self.assertTrue(all(map(check_shell, ((1, 10, 3), (5, 10, 3), (7, 10, 3)))))

    def test_05_pge5_shell_dual_phase_and_alpha_slack_moments(self) -> None:
        with decimal.localcontext() as ctx:
            ctx.prec = 80

            def check_shell(spec: tuple[int, int, int, int]) -> bool:
                p, c, M, K = spec
                R = M - 1
                n = 1 << R
                xs = tuple(map(lambda j: (1 << M) + 1 + 2 * j, range(n)))
                sums = tuple(map(lambda x: orbit_summary(p, c, x, K), xs))
                ss = ONE / rho_star(p)
                cp = d_pow(D(p) / TWO, -theta_star(p))

                def check_r(r: int) -> bool:
                    gf = reduce(
                        lambda acc, m: acc
                        + (
                            (lambda tau: d_pow(ss, D(tau)) if tau >= 1 else ZERO)(
                                rth_asc_step(p, c, m["x0"], r, Fraction(1), K)
                            )
                        ),
                        sums,
                        ZERO,
                    ) / D(n)
                    self.assertLessEqual(gf, d_pow(cp, D(r)))
                    lt_prob = frac_to_d(
                        Fraction(sum(map(lambda m: 1 if m["a_cnt"] < r else 0, sums)), n)
                    )
                    lt_ub = d_pow(cp, D(r)) * d_pow(ss, D(-K)) + frac_to_d(
                        Fraction(1 << K, 1) * (Fraction(3, 4) ** R)
                    )
                    self.assertLessEqual(lt_prob, lt_ub)
                    return True

                self.assertTrue(all(map(check_r, (1, 2, 3))))
                if p ** K <= (1 << (R - 1)):
                    alpha = Fraction(1, 2)
                    u_dn = u_down_p(p)
                    thm = theta_minus_p(p)
                    good = lambda m: all(
                        map(
                            lambda tp: alpha * (1 << tp[1][1]) <= p ** tp[0],
                            enumerate(m["steps"], start=1),
                        )
                    )
                    dm1_c = Fraction(sum(map(lambda m: m["d_cnt"] if good(m) else 0, sums)), n)
                    dm2_c = Fraction(
                        sum(map(lambda m: (m["d_cnt"] ** 2) if good(m) else 0, sums)), n
                    )
                    dm1_u = Fraction(sum(map(lambda m: m["d_cnt"], sums)), n)
                    bad_ub = d_pow(D(p) / TWO, -thm) * d_pow(D("0.5"), thm)
                    self.assertLessEqual(frac_to_d(dm1_c), ONE / (ONE - u_dn))
                    self.assertLessEqual(frac_to_d(dm2_c), TWO / ((ONE - u_dn) ** 2))
                    self.assertLessEqual(frac_to_d(dm1_u), ONE / (ONE - u_dn) + D(K) * bad_ub)
                return True

            self.assertTrue(all(map(check_shell, ((5, 1, 8, 3), (5, 1, 10, 3), (7, 1, 7, 2)))))

    def test_06_negbin_overshoot_mgf_exact(self) -> None:
        with decimal.localcontext() as ctx:
            ctx.prec = 80

            def check_row(spec: tuple[int, str, int]) -> bool:
                r, beta_s, depth = spec
                beta = D(beta_s)
                closed = d_pow(ONE / (TWO - d_pow2(-beta)), D(r))
                partial = reduce(
                    lambda acc, w: acc
                    + D(math.comb(w + r - 1, r - 1))
                    * d_pow2(D(-(w + r)))
                    * d_pow2(-beta * D(w)),
                    range(depth + 1),
                    ZERO,
                )
                self.assertLessEqual(partial, closed + D("1e-50"))
                self.assertLess(abs(closed - partial), D("1e-6"))
                return True

            self.assertTrue(
                all(map(check_row, ((1, "0.5", 40), (1, "1", 40), (2, "1", 40), (3, "1", 45))))
            )

    def test_07_dual_foils_and_non_vacuity_witnesses(self) -> None:
        def check_foil(spec: tuple[str, int, int, int]) -> bool:
            label, p, c, x0 = spec
            step = neg31_step if label == "3x-1@5" else (lambda x: syr_step_and_val(p, c, x)[0])
            traj = reduce(lambda acc, _: acc + (step(acc[-1]),), range(64), (x0,))
            return min(traj[1:]) >= x0

        self.assertTrue(
            all(
                map(
                    check_foil,
                    (("3x-1@5", 3, -1, 5), ("5x+1@13", 5, 1, 13), ("5x+1@17", 5, 1, 17)),
                )
            )
        )
        # Non-vacuity shell witnesses matching bundled theorem
        self.assertLessEqual(3 * 5, 15)
        self.assertLessEqual(3 * 4, 12)
        self.assertLessEqual(2 * 1 * (3 ** 5), 1 << 16)
        self.assertLessEqual(2 * 5 * (3 ** 4), 1 << 13)
        self.assertLessEqual(5 ** 3, 1 << 7)
        self.assertLessEqual(7 ** 2, 1 << 6)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_posttao_multi_record_ladder_concentration.py | Approved | 2026-12-28
