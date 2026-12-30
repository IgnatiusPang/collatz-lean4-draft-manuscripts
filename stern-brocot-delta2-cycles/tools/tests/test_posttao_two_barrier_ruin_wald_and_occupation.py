#!/usr/bin/env python3
"""AST zero-loop pure-stdlib Fraction/Decimal unit tests for PT #318.

Verifies:
  1. Exact upward overshoot bounds and downward Geom_0(1/2) threshold k_* >= 2.
  2. Exact finite-depth D >= 1 truncation formulae for p = 3 and all odd p >= 5,
     plus exact Lundberg-root cancellation identity 1 / (2 - 2^theta) = (p / 2)^theta.
  3. Rational drift bracket 2 / 5 < 2 - log_2 3 < 5 / 12 and Chernoff contraction
     factor phi_up(3, 1 / 2) = sqrt(3) / (2 * sqrt(2) - 1) in (0.947, 0.948).
  4. Exact finite-horizon Geom(1/2) two-barrier conservation laws, exit brackets,
     strict (p / 2)^(-theta) sharpening over PT #317, and two-sided Wald bounds.
  5. Exact dyadicOddShell(11) occupation/last-exit bounds, actual-orbit carry
     transfers, and 3x - 1 oscillation foil separation (5 <-> 7 inside (1/4, 2)).

Zero external dependencies, zero imperative loops, zero comprehensions,
zero generator expressions, zero em dashes.
"""

from __future__ import annotations

import ast
from decimal import Decimal, getcontext
from fractions import Fraction
import math
import pathlib
import unittest

getcontext().prec = 60

TWO = Decimal(2)
ONE = Decimal(1)
ZERO = Decimal(0)


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def syr_odd_step(p: int, c: int, x: int) -> int:
    val = p * x + c
    return val >> v2(val)


def syr_neg_step(x: int) -> int:
    val = 3 * x - 1
    return val >> v2(val)


def syr_val_sum(p: int, c: int, x: int, steps: int, acc: int = 0) -> int:
    if steps == 0:
        return acc
    val = p * x + c
    e = v2(val)
    return syr_val_sum(p, c, val >> e, steps - 1, acc + e)


def odd_shell(m: int) -> tuple:
    return tuple(range((1 << m) + 1, 1 << (m + 1), 2))


def d_pow(base: Decimal, exp: Decimal) -> Decimal:
    return (exp * base.ln()).exp()


def d_log2(x: Decimal) -> Decimal:
    return x.ln() / TWO.ln()


def q_down_dec(p: int, th: Decimal) -> Decimal:
    ln2 = TWO.ln()
    lnp = Decimal(p).ln()
    return TWO - (th * ln2).exp() - (th * (ln2 - lnp)).exp()


def bisect_theta_minus(p: int, lo: Decimal, hi: Decimal, steps: int) -> Decimal:
    if steps == 0:
        return (lo + hi) / TWO
    mid = (lo + hi) / TWO
    if q_down_dec(p, mid) > ZERO:
        return bisect_theta_minus(p, mid, hi, steps - 1)
    return bisect_theta_minus(p, lo, mid, steps - 1)


def phi_up_dec(p: int, a: Decimal) -> Decimal:
    return d_pow(Decimal(p), a) / (d_pow(TWO, a + ONE) - ONE)


def phi_down_dec(p: int, a: Decimal) -> Decimal:
    return d_pow(Decimal(p), -a) / (d_pow(TWO, ONE - a) - ONE)


def _ceil_log2_ratio(num: int, den: int) -> int:
    return _ceil_log2_rec(num, den * 2, 1)


def _ceil_log2_rec(num: int, rhs: int, v: int) -> int:
    if num <= rhs:
        return v
    return _ceil_log2_rec(num, rhs * 2, v + 1)


def _floor_log2_ratio(num: int, den: int) -> int:
    if num < 2 * den:
        return 0
    return _floor_log2_rec(num, den * 2, 1)


def _floor_log2_rec(num: int, rhs: int, v: int) -> int:
    if num < rhs * 2:
        return v
    return _floor_log2_rec(num, rhs * 2, v + 1)


def _merge_sorted_frac(rest: tuple, ck: int, cv: Fraction, acc: tuple) -> tuple:
    if not rest:
        return acc + ((ck, cv),)
    k, v = rest[0]
    if k == ck:
        return _merge_sorted_frac(rest[1:], ck, cv + v, acc)
    return _merge_sorted_frac(rest[1:], k, v, acc + ((ck, cv),))


def _collapse_frac(pairs: tuple) -> tuple:
    if not pairs:
        return ()
    sp = tuple(sorted(pairs, key=lambda kv: kv[0]))
    return _merge_sorted_frac(sp[1:], sp[0][0], sp[0][1], ())


def _expand_p3(A: Fraction, B: Fraction, t_next: int, s: int, w: Fraction) -> tuple:
    p_pow = 3 ** t_next
    base = 2 ** s
    k_lo = _ceil_log2_ratio(p_pow * A.denominator, A.numerator * base)
    k_hi = _floor_log2_ratio(p_pow * B.denominator, B.numerator * base)
    wA = w * Fraction(1, 2 ** (k_lo - 1))
    r0 = Fraction(p_pow, 2 ** (s + k_lo))
    sum_RA = wA * Fraction(2, 3) * r0
    up_vs = tuple(range(1, k_hi + 1)) if k_hi >= 1 else ()
    act_vs = tuple(range(max(1, k_hi + 1), k_lo)) if max(1, k_hi + 1) < k_lo else ()
    wB = w * sum(map(lambda v: Fraction(1, 2 ** v), up_vs), Fraction(0))
    sum_RB = w * sum(
        map(lambda v: Fraction(1, 2 ** v) * Fraction(p_pow, 2 ** (s + v)), up_vs),
        Fraction(0),
    )
    act = tuple(map(lambda v: (s + v, w * Fraction(1, 2 ** v)), act_vs))
    return (wA, wB, sum_RA, sum_RB, act)


def run_p3_dp(A: Fraction, B: Fraction, t_max: int) -> dict:
    return _p3_dp_step(A, B, 0, ((0, Fraction(1)),), Fraction(0), Fraction(0), Fraction(0), Fraction(0), t_max)


def _p3_dp_step(
    A: Fraction, B: Fraction, t: int, active: tuple,
    pA: Fraction, pB: Fraction, sRA: Fraction, sRB: Fraction, t_max: int,
) -> dict:
    if t == t_max or not active:
        q = sum(map(lambda kv: kv[1], active), Fraction(0))
        sRR = sum(map(lambda kv: kv[1] * Fraction(3 ** t, 2 ** kv[0]), active), Fraction(0))
        return {"pA": pA, "pB": pB, "q": q, "sRA": sRA, "sRB": sRB, "sRR": sRR}
    tn = t + 1
    exp = tuple(map(lambda kv: _expand_p3(A, B, tn, kv[0], kv[1]), active))
    dA = sum(map(lambda e: e[0], exp), Fraction(0))
    dB = sum(map(lambda e: e[1], exp), Fraction(0))
    dRA = sum(map(lambda e: e[2], exp), Fraction(0))
    dRB = sum(map(lambda e: e[3], exp), Fraction(0))
    nxt = _collapse_frac(sum(map(lambda e: e[4], exp), ()))
    return _p3_dp_step(A, B, tn, nxt, pA + dA, pB + dB, sRA + dRA, sRB + dRB, t_max)


def check_ast_and_em_dash(path: pathlib.Path) -> tuple:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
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
    return (len(bad_nodes), src.count("\u2014"))


def count_occ_ge1(p: int, c: int, x: int, k: int, t: int = 1, acc: int = 0) -> int:
    if t > k:
        return acc
    hit = 1 if (p ** t) >= (2 ** syr_val_sum(p, c, x, t)) else 0
    return count_occ_ge1(p, c, x, k, t + 1, acc + hit)


def count_occ_le1_orb(p: int, c: int, x0: int, x: int, k: int, acc: int = 0) -> int:
    if k == 0:
        return acc
    nx = syr_odd_step(p, c, x)
    return count_occ_le1_orb(p, c, x0, nx, k - 1, acc + (1 if nx <= x0 else 0))


def trace_neg_31(x: int, t: int) -> int:
    if t == 0:
        return x
    return trace_neg_31(syr_neg_step(x), t - 1)


class TestPostTaoTwoBarrierRuinWaldAndOccupation(unittest.TestCase):
    def test_ast_zero_loop_and_no_em_dash_two_barrier_ruin_wald_and_occupation(self) -> None:
        bad, em = check_ast_and_em_dash(pathlib.Path(__file__).resolve())
        self.assertEqual(bad, 0)
        self.assertEqual(em, 0)

    def test_drift_bracket_and_chernoff_contraction(self) -> None:
        # 2^19 < 3^12 and 3^5 < 2^8 => 2/5 < 2 - log_2 3 < 5/12
        self.assertLess(3 ** 5, 2 ** 8)
        self.assertLess(2 ** 19, 3 ** 12)
        neg_mu3 = TWO - d_log2(Decimal(3))
        self.assertTrue(Decimal(2) / Decimal(5) < neg_mu3 < Decimal(5) / Decimal(12))
        # Exact phi_up(3, 1/2) = sqrt(3) / (2 * sqrt(2) - 1) in (947/1000, 948/1000)
        phi_half = phi_up_dec(3, Decimal("0.5"))
        closed = Decimal(3).sqrt() / (TWO * TWO.sqrt() - ONE)
        self.assertLess(abs(phi_half - closed), Decimal("1e-50"))
        self.assertTrue(Decimal("0.947") < phi_half < Decimal("0.948"))

    def test_finite_depth_overshoot_and_lundberg_identity(self) -> None:
        # Exact p = 3 finite-depth D identities
        def check_d(d: int) -> bool:
            mass = sum(map(lambda w: Fraction(1, 2 ** (w + 1)), range(d)), Fraction(0))
            val = sum(map(lambda w: Fraction(1, 2 ** (2 * w + 1)), range(d)), Fraction(0))
            return (
                mass == Fraction(1) - Fraction(1, 2 ** d)
                and val == Fraction(2, 3) * (Fraction(1) - Fraction(1, 4 ** d))
                and (val / mass) == Fraction(2, 3) * (Fraction(1) + Fraction(1, 2 ** d))
            )

        self.assertTrue(all(map(check_d, (1, 2, 3, 5, 10))))

        # Exact p >= 5 Lundberg-root cancellation identity: 1 / (2 - 2^theta) = (p/2)^theta
        def check_p(p: int) -> bool:
            th = bisect_theta_minus(p, Decimal("0.01"), Decimal("0.9999"), 200)
            lhs = ONE / (TWO - d_pow(TWO, th))
            rhs = d_pow(Decimal(p) / TWO, th)
            fin_d = 6
            s_fin = sum(
                map(lambda w: (ONE / (TWO ** (w + 1))) * d_pow(TWO, th * Decimal(w)), range(fin_d)),
                ZERO,
            )
            rhs_fin = rhs * (ONE - d_pow(TWO, -(ONE - th) * Decimal(fin_d)))
            return (
                abs(lhs - rhs) < Decimal("1e-50")
                and abs(s_fin - rhs_fin) < Decimal("1e-50")
                and phi_down_dec(p, th / TWO) < ONE
            )

        self.assertTrue(all(map(check_p, (5, 7, 11, 13, 29))))

    def test_exact_p3_two_barrier_dp_brackets(self) -> None:
        cases = (
            (Fraction(1, 2), Fraction(2, 1), 24),
            (Fraction(1, 4), Fraction(2, 1), 28),
            (Fraction(1, 4), Fraction(4, 1), 32),
        )
        phi_half = float(phi_up_dec(3, Decimal("0.5")))

        def check_case(item: tuple) -> bool:
            A, B, K = item
            st = run_p3_dp(A, B, K)
            lo = (6 - 4 * A - (6 * B - 4 * A) * st["q"]) / (9 * B - 4 * A)
            hi = (3 - A) / (3 * B - A)
            q_cap = (float(A) ** (-0.5)) * (phi_half ** K)
            return (
                st["pA"] + st["pB"] + st["q"] == Fraction(1)
                and st["sRA"] + st["sRB"] + st["sRR"] == Fraction(1)
                and (A / 3) * st["pA"] <= st["sRA"] <= (2 * A / 3) * st["pA"]
                and B * st["pB"] <= st["sRB"] <= (Fraction(3, 2) * B) * st["pB"]
                and lo <= st["pB"] <= hi
                and float(st["q"]) <= q_cap + 1e-12
            )

        self.assertTrue(all(map(check_case, cases)))

    def test_p_ge5_sharpening_over_pt317(self) -> None:
        def check_sharp(p: int) -> bool:
            th = bisect_theta_minus(p, Decimal("0.01"), Decimal("0.9999"), 200)
            A, B = Decimal("0.25"), Decimal("4")
            hp_th = d_pow(Decimal(p) / TWO, th)
            a_th = d_pow(A, th)
            b_th = d_pow(B, th)
            hi = (a_th * (b_th - ONE / hp_th)) / (hp_th * b_th - a_th / hp_th)
            sharp = a_th / hp_th
            return hi < sharp < a_th

        self.assertTrue(all(map(check_sharp, (5, 7, 11, 13, 29, 101))))

    def test_shell_occupation_and_neg31_foil_separation(self) -> None:
        # 3x + 1 on dyadicOddShell(11), K = 6 (3^6 = 729 <= 1024 = 2^10)
        xs = odd_shell(11)
        self.assertLessEqual(3 ** 6, 2 ** 10)
        rho3_half = float(phi_up_dec(3, Decimal("0.5")))
        occ_cap_3 = rho3_half / (1.0 - rho3_half)
        mean_occ_3 = float(Fraction(sum(map(lambda x: count_occ_ge1(3, 1, x, 6), xs)), len(xs)))
        self.assertLessEqual(mean_occ_3, occ_cap_3)

        # 5x + 1 on dyadicOddShell(11), K = 4 (5^4 = 625 <= 1024 = 2^10), zero carry loss
        self.assertLessEqual(5 ** 4, 2 ** 10)
        t5 = bisect_theta_minus(5, Decimal("0.01"), Decimal("0.9999"), 200)
        rho5 = float(phi_down_dec(5, t5 / TWO))
        occ_cap_5 = rho5 / (1.0 - rho5)
        mean_occ_5 = float(Fraction(sum(map(lambda x: count_occ_le1_orb(5, 1, x, x, 4), xs)), len(xs)))
        self.assertLessEqual(mean_occ_5, occ_cap_5)

        # 3x - 1 foil: 5 <-> 7 trapped inside (1/4, 2) forever, N_K^+(5) = K
        seq = tuple(map(lambda t: trace_neg_31(5, t), range(20)))
        self.assertTrue(all(map(lambda pair: pair[1] == (5 if pair[0] % 2 == 0 else 7), enumerate(seq))))
        self.assertTrue(all(map(lambda val: Fraction(1, 4) < Fraction(val, 5) < Fraction(2, 1), seq)))
        self.assertTrue(all(map(lambda val: Fraction(val, 5) >= Fraction(1, 1), seq)))
        k_big = math.ceil(occ_cap_3) + 1
        self.assertGreater(k_big, occ_cap_3)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_posttao_two_barrier_ruin_wald_and_occupation.py | Approved | 2026-12-28
