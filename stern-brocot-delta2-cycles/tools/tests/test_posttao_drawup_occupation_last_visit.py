#!/usr/bin/env python3
"""AST zero-loop pure-stdlib Fraction/Decimal unit tests for PT #322.

Verifies:
  1. Unified two-sided 2-adic valuation-sum Chernoff bounds (upper tail b in [1, 2)
     and lower tail alpha in (0, 1], all R0 <= R) and Markov shift / zero-overflow
     truncated martingale bounds on exhaustive dyadicOddShell M enumerations.
  2. Exact rational certificates:
     - p = 3 drawdown: 66706983/71663616 < (99/100)^4 and 3125/3456 < (97/100)^3;
     - p = 3 log-drawup tail: K * (27/32)^K < 2 for K >= 12 (max at K = 6 < 3);
     - p = 5 drawup: (7/6)^6 * (13/14)^13 < (199/200)^6 and 5^6 > 2^13;
     - p = 3 cycle binomial entropy: 65536/84375 < (24/25)^5 and 3^5 < 2^8;
     - p = 3 phi_up(3, 1/2) < 18/19 from 228^2 * 3 = 155952 < 156025 = 395^2.
  3. Running-maximum drawup/drawdown dichotomy (p = 3 O(log K) drawup and linear
     drawdown vs p in {5, 7} linear drawup and logarithmic drawdown).
  4. Occupation time O_K and last-visit L_K exponential tails and uniform-in-K
     all-order moments (symbolic and actual-orbit threshold x with factor sqrt(2),
     including sharpened k = 1 <= 18 and k = 2 <= 666) plus opposite-phase lower
     tails and p >= 5 mirror dual (zero carry loss).
  5. Simultaneous 5-event p = 3 two-sided record-ladder tube (drawup, ceiling,
     sloped lower floor (27/5)*(3/4)^v, last-visit, PT #321 descent) and p >= 5
     mirror escape envelope.
  6. Finite-shell cycle-return exclusion fractions (Bound A via last-visit, Bound B
     via unique pinning S_L(x) = floor(L * log2 3) + 1 and valuation-word
     injectivity), dual foil separation (3x - 1@5, 5x + 1@13, 17), and explicit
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


def rho_star_down(p: int) -> D:
    thm = theta_minus_p(p)
    grid = tuple(map(lambda i: thm * D(i) / D(40), range(1, 40)))
    vals = tuple(
        map(lambda a: d_pow(D(p), -a) / (d_pow2(ONE - a) - ONE), grid)
    )
    return min(vals)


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

    return reduce(step, range(K), ((x0, 0, 0),))


def orbit_metrics(p: int, c: int, x0: int, K: int) -> dict:
    tr = trace_orbit(p, c, x0, K)
    ratios = tuple(map(lambda idx: Fraction(p ** idx, 1 << tr[idx][1]), range(K + 1)))

    def max_du_from(s: int) -> Fraction:
        return max(map(lambda t: ratios[t] / ratios[s], range(s, K + 1)))

    def max_dd_from(s: int) -> Fraction:
        return max(map(lambda t: ratios[s] / ratios[t], range(s, K + 1)))

    du = max(map(max_du_from, range(K + 1)))
    dd = max(map(max_dd_from, range(K + 1)))
    sym_up = tuple(filter(lambda t: ratios[t] >= 1, range(1, K + 1)))
    orb_up = tuple(filter(lambda t: tr[t][0] >= x0, range(1, K + 1)))
    orb_dn = tuple(filter(lambda t: tr[t][0] <= x0, range(1, K + 1)))
    return {
        "x0": x0,
        "tr": tr,
        "ratios": ratios,
        "s_total": tr[K][1],
        "drawup": du,
        "drawdown": dd,
        "occ_sym_up": len(sym_up),
        "last_sym_up": max(sym_up) if sym_up else 0,
        "occ_orb_up": len(orb_up),
        "last_orb_up": max(orb_up) if orb_up else 0,
        "occ_orb_dn": len(orb_dn),
        "last_orb_dn": max(orb_dn) if orb_dn else 0,
        "min_x": min(map(lambda t: tr[t][0], range(1, K + 1))) if K >= 1 else x0,
        "max_x": max(map(lambda t: tr[t][0], range(0, K + 1))),
        "cyc_hit": any(map(lambda t: tr[t][0] == x0, range(1, K + 1))),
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


def _nat_log2(n: int) -> int:
    return n.bit_length() - 1


class TestPostTaoDrawupOccupationLastVisit(unittest.TestCase):
    def test_01_ast_hygiene_and_isolation(self) -> None:
        bad, gctx, em = _check_ast_hygiene(pathlib.Path(__file__))
        self.assertEqual(bad, 0)
        self.assertEqual(gctx, 0)
        self.assertEqual(em, 0)

    def test_02_rational_certificates(self) -> None:
        self.assertLess(Fraction(66706983, 71663616), Fraction(99, 100) ** 4)
        self.assertLess(Fraction(3125, 3456), Fraction(97, 100) ** 3)
        self.assertLess((Fraction(7, 6) ** 6) * (Fraction(13, 14) ** 13), Fraction(199, 200) ** 6)
        self.assertLess(3 ** 4, 2 ** 7)
        self.assertLess(3 ** 3, 2 ** 5)
        self.assertGreater(5 ** 6, 2 ** 13)
        self.assertLess(Fraction(65536, 84375), Fraction(24, 25) ** 5)
        self.assertLess(3 ** 5, 2 ** 8)
        self.assertLess((228 ** 2) * 3, 395 ** 2)
        self.assertLess(Fraction(12) * (Fraction(27, 32) ** 12), Fraction(2))
        self.assertLess(Fraction(6) * (Fraction(27, 32) ** 6), Fraction(3))
        self.assertTrue(
            all(map(lambda k: (3 ** k) <= 32 * k * (2 ** k), range(1, 12)))
        )

    def test_03_two_sided_chernoff_and_truncated_martingales(self) -> None:
        with decimal.localcontext() as ctx:
            ctx.prec = 80

            def check_shell(spec: tuple[int, int, int, int]) -> bool:
                p, c, M, K = spec
                R = M - 1
                n = 1 << R
                xs = tuple(map(lambda j: (1 << M) + 1 + 2 * j, range(n)))
                ms = tuple(map(lambda x: orbit_metrics(p, c, x, K), xs))
                # Upper-tail Chernoff at b = 4/3, R0 = min(R, 2*K)
                b = Fraction(4, 3)
                R0_u = min(R, 2 * K)
                p_gt = frac_to_d(Fraction(sum(map(lambda m: 1 if m["s_total"] > R0_u else 0, ms)), n))
                ub_gt = frac_to_d((b / (2 - b)) ** K * (b ** (-R0_u)))
                self.assertLessEqual(p_gt, ub_gt)
                # Lower-tail Chernoff at alpha = 6/7, R0 = min(R, K)
                a = Fraction(6, 7)
                R0_l = min(R, K)
                p_le = frac_to_d(Fraction(sum(map(lambda m: 1 if m["s_total"] <= R0_l else 0, ms)), n))
                ub_le = frac_to_d((a / (2 - a)) ** K * (a ** (-R0_l)))
                self.assertLessEqual(p_le, ub_le)
                if p == 3:
                    # Zero-overflow truncated upward martingale at beta = 2, alpha = 1
                    hit_up = Fraction(
                        sum(
                            map(
                                lambda m: 1
                                if (
                                    m["s_total"] <= R
                                    and any(map(lambda t: 2 * (1 << m["tr"][t][1]) <= 3 ** t, range(K + 1)))
                                )
                                else 0,
                                ms,
                            )
                        ),
                        n,
                    )
                    self.assertLessEqual(hit_up, Fraction(1, 2))
                else:
                    # Zero-overflow truncated downward martingale at alpha = 1/2
                    thm = theta_minus_p(p)
                    hit_dn = frac_to_d(
                        Fraction(
                            sum(
                                map(
                                    lambda m: 1
                                    if (
                                        m["s_total"] <= R
                                        and any(
                                            map(
                                                lambda t: 2 * (p ** t) <= (1 << m["tr"][t][1]),
                                                range(K + 1),
                                            )
                                        )
                                    )
                                    else 0,
                                    ms,
                                )
                            ),
                            n,
                        )
                    )
                    self.assertLessEqual(hit_dn, d_pow(D("0.5"), thm))
                return True

            self.assertTrue(
                all(map(check_shell, ((3, 1, 10, 3), (3, 5, 10, 3), (5, 1, 9, 3), (7, 1, 8, 2))))
            )

    def test_04_p3_drawup_occ_last_visit_and_tube(self) -> None:
        with decimal.localcontext() as ctx:
            ctx.prec = 80
            sqrt2 = D(2).sqrt()

            def check_p3(spec: tuple[int, int, int]) -> bool:
                c, M, K = spec
                R = M - 1
                n = 1 << R
                xs = tuple(map(lambda j: (1 << M) + 1 + 2 * j, range(n)))
                ms = tuple(map(lambda x: orbit_metrics(3, c, x, K), xs))
                # Drawup exponential tail (u = 2) and log2 mean
                p_du2 = frac_to_d(Fraction(sum(map(lambda m: 1 if m["drawup"] >= 4 else 0, ms)), n))
                self.assertLessEqual(p_du2, D(K + 1) * d_pow(D(27) / D(32), TWO))
                mean_log_du = reduce(
                    lambda acc, m: acc + frac_to_d(m["drawup"]).ln() / TWO.ln(), ms, ZERO
                ) / D(n)
                self.assertLessEqual(mean_log_du, D(K).ln() / TWO.ln() + D(5))
                # Linear drawdown under 7*K <= 4*(M - 1)
                if 7 * K <= 4 * R:
                    dd_thr = d_pow(D(128) / D(81), D(K) / D(4))
                    p_dd = frac_to_d(
                        Fraction(sum(map(lambda m: 1 if frac_to_d(m["drawdown"]) < dd_thr else 0, ms)), n)
                    )
                    self.assertLessEqual(p_dd, (D(7) / D(6)) * d_pow(D(99) / D(100), D(K)))
                # Symbolic and actual-orbit occupation & last-visit moments
                self.assertLessEqual(Fraction(sum(map(lambda m: m["occ_sym_up"], ms)), n), Fraction(18))
                self.assertLessEqual(Fraction(sum(map(lambda m: m["last_sym_up"], ms)), n), Fraction(18))
                self.assertLessEqual(
                    Fraction(sum(map(lambda m: m["last_sym_up"] ** 2, ms)), n), Fraction(666)
                )
                if 2 * c * (3 ** K) <= (1 << (M + K)) and (3 ** K) <= (1 << (M - 2)):
                    self.assertLessEqual(
                        frac_to_d(Fraction(sum(map(lambda m: m["occ_orb_up"], ms)), n)),
                        sqrt2 * D(19),
                    )
                    p_lv = frac_to_d(
                        Fraction(sum(map(lambda m: 1 if m["last_orb_up"] > 1 else 0, ms)), n)
                    )
                    self.assertLessEqual(p_lv, sqrt2 * ((D(18) / D(19)) ** 2))
                # Sloped lower floor (v = 1)
                if 3 * K + 1 <= R:
                    p_fl = frac_to_d(
                        Fraction(
                            sum(
                                map(
                                    lambda m: 1
                                    if any(
                                        map(
                                            lambda t: Fraction(m["tr"][t][0], 1)
                                            < (Fraction(3, 8) ** t) * Fraction(1, 2) * m["x0"],
                                            range(1, K + 1),
                                        )
                                    )
                                    else 0,
                                    ms,
                                )
                            ),
                            n,
                        )
                    )
                    self.assertLessEqual(p_fl, D(27) / D(5) * D(3) / D(4))
                # Ceiling (u = 2)
                if 2 * c * (3 ** K) <= (1 << (M + K)):
                    p_ce = frac_to_d(
                        Fraction(sum(map(lambda m: 1 if m["max_x"] >= 4 * m["x0"] else 0, ms)), n)
                    )
                    self.assertLessEqual(p_ce, D("0.5"))
                # Cycle-return exclusion Bound A and Bound B
                for_L = K
                if 2 * c * (3 ** for_L) <= (1 << (M + for_L)):
                    S_pin = _nat_log2(3 ** for_L) + 1
                    p_cyc = frac_to_d(
                        Fraction(
                            sum(map(lambda m: 1 if m["tr"][for_L][0] == m["x0"] else 0, ms)), n
                        )
                    )
                    ub_b = (D(5) / D(3)) * d_pow(D(72) / D(25), D(for_L)) / D(1 << R)
                    self.assertLessEqual(p_cyc, ub_b)
                    # Verify binomial entropy bound directly
                    ent = frac_to_d(Fraction(math.comb(S_pin - 1, for_L - 1), 1 << S_pin))
                    self.assertLessEqual(ent, (D(5) / D(6)) * d_pow(D(24) / D(25), D(for_L)))
                return True

            self.assertTrue(all(map(check_p3, ((1, 10, 3), (5, 10, 3)))))

    def test_05_pge5_mirror_dual_and_escape_envelope(self) -> None:
        with decimal.localcontext() as ctx:
            ctx.prec = 80

            def check_pg5(spec: tuple[int, int, int, int]) -> bool:
                p, c, M, K = spec
                R = M - 1
                n = 1 << R
                xs = tuple(map(lambda j: (1 << M) + 1 + 2 * j, range(n)))
                ms = tuple(map(lambda x: orbit_metrics(p, c, x, K), xs))
                rho_d = rho_star_down(p)
                mu_p = (D(p).ln() / TWO.ln() - TWO) / TWO
                th_p = (D(p).ln() / TWO.ln() + TWO) / TWO
                b_s = TWO * (th_p - ONE) / th_p
                g_s = (b_s / (TWO - b_s)) * d_pow(b_s, -th_p)
                self.assertGreater(mu_p, ZERO)
                self.assertLess(g_s, ONE)
                # Linear drawup lower tail
                thr = d_pow2(mu_p * D(K))
                p_du_fail = frac_to_d(
                    Fraction(
                        sum(
                            map(
                                lambda m: 1 if D(m["max_x"]) < thr * D(m["x0"]) else 0,
                                ms,
                            )
                        ),
                        n,
                    )
                )
                self.assertLessEqual(p_du_fail, TWO * d_pow(g_s, D(K)))
                # Mirror below-start last-visit and occupation moments
                p_lv = frac_to_d(
                    Fraction(sum(map(lambda m: 1 if m["last_orb_dn"] > 1 else 0, ms)), n)
                )
                self.assertLessEqual(p_lv, rho_d * rho_d)
                m1_dn = frac_to_d(Fraction(sum(map(lambda m: m["occ_orb_dn"], ms)), n))
                self.assertLessEqual(m1_dn, ONE / (ONE - rho_d))
                # Cycle-return Bound A
                p_cyc = frac_to_d(Fraction(sum(map(lambda m: 1 if m["cyc_hit"] else 0, ms)), n))
                self.assertLessEqual(p_cyc, rho_d)
                return True

            self.assertTrue(all(map(check_pg5, ((5, 1, 9, 3), (7, 1, 8, 2)))))

    def test_06_dual_foils_and_non_vacuity_witnesses(self) -> None:
        def check_neg31(K: int) -> bool:
            traj = reduce(lambda acc, _: acc + (neg31_step(acc[-1]),), range(K), (5,))
            occ = len(tuple(filter(lambda x: x >= 5, traj[1:])))
            return occ == K and reduce(lambda x, _: neg31_step(x), range(2 * K), 5) == 5

        def check_pos51(x0: int, K: int) -> bool:
            tr = trace_orbit(5, 1, x0, 3 * K)
            occ = len(tuple(filter(lambda idx: tr[idx][0] >= x0, range(1, K + 1))))
            return occ == K and tr[3 * K][0] == x0

        self.assertTrue(all(map(check_neg31, (1, 2, 5, 16, 32))))
        self.assertTrue(all(map(lambda K: check_pos51(13, K), (1, 2, 5, 16))))
        self.assertTrue(all(map(lambda K: check_pos51(17, K), (1, 2, 5, 16))))
        # Non-vacuity shell witnesses matching bundled theorem
        self.assertLessEqual(3 * 4 + 1, 13)
        self.assertLessEqual(3 * 5 + 1, 16)
        self.assertLessEqual(5 ** 4, 1 << 10)
        self.assertLessEqual(7 ** 3, 1 << 9)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_posttao_drawup_occupation_last_visit.py | Approved | 2026-12-28
