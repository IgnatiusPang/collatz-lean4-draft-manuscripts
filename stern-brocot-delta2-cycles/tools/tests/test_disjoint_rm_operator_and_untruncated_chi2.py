"""Zero-loop pure-stdlib Fraction unit tests for SB #727 (RM operator & untruncated chi2)."""

from __future__ import annotations

import ast
import math
import pathlib
import unittest
from fractions import Fraction
from typing import Dict, Tuple

SCALE_W = 1000
SCALE_F = 100000

CERT_K2_INF_W: Tuple[int, ...] = (1004, 2007, 746, 502, 251, 1491)
CERT_K2_INF_F: Tuple[int, ...] = (
    86037, 172075, 42950, 42404, 21509, 85901, 84809, 115601, 115437,
    43018, 21202, 311804, 57800, 169618, 155902, 28900, 14450, 230875,
)
CERT_K3_INF_W: Tuple[int, ...] = (
    769, 1538, 435, 594, 192, 870, 1187, 1256, 966,
    385, 297, 2738, 628, 2374, 1369, 314, 157, 1931,
)
CERT_K3_INF_F: Tuple[int, ...] = (
    70135, 140270, 49841, 54692, 24488, 99682, 109385, 89536, 208148,
    48976, 21165, 195257, 57383, 218771, 121472, 22384, 14345, 416296,
    97952, 109721, 35711, 42331, 13715, 62085, 119884, 114766, 147742,
    35067, 27346, 242944, 44768, 169324, 97628, 28691, 11192, 137672,
    54860, 195905, 31042, 59942, 17533, 71423, 84662, 93364, 68836,
    27430, 29971, 364866, 46682, 239768, 182433, 23341, 11670, 295485,
)
CERT_K3_B1_W: Tuple[int, ...] = (
    719, 1437, 396, 594, 180, 792, 1188, 1037, 1299,
    359, 297, 2547, 519, 2375, 1274, 259, 130, 2599,
)
CERT_K3_B1_F: Tuple[int, ...] = (
    66283, 132566, 49432, 73409, 24531, 98864, 146819, 83953, 193648,
    49062, 19528, 161239, 55316, 293638, 113907, 20988, 13829, 387297,
    98125, 91039, 36101, 39056, 11379, 52758, 111264, 110633, 197576,
    33141, 36704, 227815, 41976, 156224, 80619, 27658, 10494, 125714,
    45519, 196250, 26379, 55632, 16570, 72202, 78112, 84859, 62857,
    22759, 27816, 364535, 42429, 222528, 182267, 21214, 10607, 395153,
)
CERT_K3_B2_W: Tuple[int, ...] = (
    739, 1478, 408, 598, 185, 815, 1197, 1094, 1181,
    369, 299, 2615, 547, 2394, 1308, 273, 137, 2363,
)
CERT_K3_B2_F: Tuple[int, ...] = (
    67892, 135784, 49869, 66781, 24695, 99738, 133563, 86261, 198820,
    49390, 20076, 170091, 56223, 267127, 117023, 21565, 14055, 397641,
    98780, 95858, 36022, 40152, 11982, 55232, 114259, 112446, 179955,
    33946, 33390, 234047, 43130, 160610, 85045, 28111, 10782, 129277,
    47929, 197561, 27616, 57129, 16973, 72045, 80305, 87372, 64638,
    23964, 28564, 367586, 43686, 228519, 183793, 21843, 10921, 359910,
)
P5_A1_F_INT: Tuple[int, ...] = (
    35296, 70592, 43968, 141184, 18031, 10992, 282368, 35504, 2206, 36062,
    17648, 21984, 5496, 17752, 71008, 8824, 8876, 4412, 144248, 72124,
)


def coprime_units(p: int, k: int) -> Tuple[int, ...]:
    return tuple(filter(lambda r: r % p != 0, range(p ** k)))


def idx_map(items: Tuple[int, ...], pos: int = 0) -> Dict[int, int]:
    if pos >= len(items):
        return {}
    rest = idx_map(items, pos + 1)
    rest[items[pos]] = pos
    return rest


def cycle_of(cur: int, mod_pk1: int, acc: Tuple[int, ...]) -> Tuple[int, ...]:
    if cur in acc:
        return acc
    return cycle_of((2 * cur) % mod_pk1, mod_pk1, acc + (cur,))


def eval_row(
    p: int,
    c: int,
    pk: int,
    pk1: int,
    q0: Fraction,
    scale: Fraction,
    denom: Fraction,
    w_map: Dict[int, Fraction],
    cyc: Tuple[int, ...],
    j: int,
    q_pow: Fraction,
    acc: Fraction,
) -> Fraction:
    if j >= len(cyc):
        return acc
    two_s = (2 * cyc[j]) % pk1
    c_mod_p = c % p
    c_mod_p2 = c % (p * p)
    inc = Fraction(0)
    if two_s % p == c_mod_p and two_s % (p * p) != c_mod_p2:
        y1 = (((two_s - c) // p) % pk)
        inc = scale * q_pow * w_map[y1] / denom
    return eval_row(p, c, pk, pk1, q0, scale, denom, w_map, cyc, j + 1, q_pow * q0, acc + inc)


def rm_lift_rec(
    p: int,
    c: int,
    k: int,
    q0: Fraction,
    w_map: Dict[int, Fraction],
    rk1: Tuple[int, ...],
    pos: int,
    out: Dict[int, Fraction],
) -> Dict[int, Fraction]:
    if pos >= len(rk1):
        return out
    s = rk1[pos]
    cyc = cycle_of(s, p ** (k + 1), ())
    denom = Fraction(1) - q0 ** len(cyc)
    scale = Fraction(p) * (Fraction(1) - q0)
    out[s] = eval_row(p, c, p ** k, p ** (k + 1), q0, scale, denom, w_map, cyc, 0, Fraction(1), Fraction(0))
    return rm_lift_rec(p, c, k, q0, w_map, rk1, pos + 1, out)


def rm_lift(p: int, c: int, k: int, q0: Fraction, w_map: Dict[int, Fraction]) -> Dict[int, Fraction]:
    return rm_lift_rec(p, c, k, q0, w_map, coprime_units(p, k + 1), 0, {})


def rm_inf(p: int, pk: int, f_map: Dict[int, Fraction], r: int) -> Fraction:
    return min(map(lambda t: f_map[r + t * pk], range(p)))


def rm_b1(p: int, pk: int, f_map: Dict[int, Fraction], r: int) -> Fraction:
    return Fraction(p) / sum(map(lambda t: Fraction(1) / f_map[r + t * pk], range(p)), Fraction(0))


def check_cert(
    k: int,
    w_int: Tuple[int, ...],
    f_int: Tuple[int, ...],
    lam_q: Fraction,
    mode: str,
) -> bool:
    rk = coprime_units(3, k)
    rk1 = coprime_units(3, k + 1)
    ik = idx_map(rk)
    ik1 = idx_map(rk1)
    pk = 3 ** k
    pk1 = 3 ** (k + 1)

    def res_ok(pos: int) -> bool:
        s = rk1[pos]
        two_s = (2 * s) % pk1
        w_src = w_int[ik[((two_s - 1) // 3) % pk]] if (two_s % 3 == 1 and two_s % 9 != 1) else 0
        return f_int[pos] > 0 and 2 * SCALE_W * f_int[pos] <= 3 * SCALE_F * w_src + SCALE_W * f_int[ik1[two_s]]

    def fib_ok(pos: int) -> bool:
        r = rk[pos]
        f0 = f_int[ik1[r]]
        f1 = f_int[ik1[r + pk]]
        f2 = f_int[ik1[r + 2 * pk]]
        wi = w_int[pos]
        ln = lam_q.numerator
        ld = lam_q.denominator
        if wi <= 0:
            return False
        if mode == "inf":
            return (
                ln * SCALE_F * wi <= ld * SCALE_W * f0
                and ln * SCALE_F * wi <= ld * SCALE_W * f1
                and ln * SCALE_F * wi <= ld * SCALE_W * f2
            )
        if mode == "1":
            return (f0 * f1 + f1 * f2 + f2 * f0) * ln * wi * SCALE_F <= 3 * f0 * f1 * f2 * ld * SCALE_W
        if mode == "2":
            return (
                (f0 * f0 * f1 * f1 + f1 * f1 * f2 * f2 + f2 * f2 * f0 * f0)
                * (ln * ln) * (wi * wi) * (SCALE_F * SCALE_F)
                <= 3 * (f0 * f0 * f1 * f1 * f2 * f2) * (ld * ld) * (SCALE_W * SCALE_W)
            )
        return False

    return all(map(res_ok, range(len(rk1)))) and all(map(fib_ok, range(len(rk))))


class TestSB727RMOperatorAndUntruncatedChi2(unittest.TestCase):
    def test_self_ast_zero_loop_and_no_em_dash(self) -> None:
        src = pathlib.Path(__file__).read_text(encoding="utf-8")
        tree = ast.parse(src)
        banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(len(tuple(filter(lambda n: isinstance(n, banned), ast.walk(tree)))), 0)
        self.assertEqual(src.count(chr(0x2014)), 0)

    def test_global_mean_conservation(self) -> None:
        cases = (
            (3, 1, 1, Fraction(1, 2), (Fraction(1, 4), Fraction(7, 4))),
            (3, 5, 1, Fraction(1, 2), (Fraction(1, 3), Fraction(5, 3))),
            (3, 1, 2, Fraction(1, 2), (Fraction(1, 2), Fraction(3, 2), Fraction(1, 3), Fraction(5, 3), Fraction(2, 5), Fraction(8, 5))),
            (5, 1, 1, Fraction(1, 2), (Fraction(1, 2), Fraction(3, 2), Fraction(3, 4), Fraction(5, 4))),
        )

        def check_one(item: Tuple[int, int, int, Fraction, Tuple[Fraction, ...]]) -> bool:
            p, c, k, q0, vals = item
            rk = coprime_units(p, k)
            f_map = rm_lift(p, c, k, q0, dict(zip(rk, vals)))
            lhs = sum(map(lambda s: f_map[s], coprime_units(p, k + 1)), Fraction(0))
            return lhs == Fraction(p) * sum(vals, Fraction(0))

        self.assertTrue(all(map(check_one, cases)))

    def test_p3_k1_exact_eigenpair_and_c_conjugacy(self) -> None:
        def check_qc(pair: Tuple[Fraction, int]) -> bool:
            q, c = pair
            lam = 3 * q ** 3 / (1 + q ** 2 + q ** 4)
            c1 = c % 3
            wc = {1: q if c1 == 1 else Fraction(1), 2: q if c1 == 2 else Fraction(1)}
            f_map = rm_lift(3, c, 1, q, wc)
            return lam < 1 and all(map(lambda r: rm_inf(3, 3, f_map, r) == lam * wc[r], (1, 2)))

        pairs = (
            (Fraction(1, 2), 1),
            (Fraction(1, 2), 5),
            (Fraction(1, 2), -1),
            (Fraction(1, 4), 1),
            (Fraction(1, 3), 5),
            (Fraction(2, 3), -1),
        )
        self.assertTrue(all(map(check_qc, pairs)))
        self.assertEqual(3 * Fraction(1, 2) ** 3 / (1 + Fraction(1, 2) ** 2 + Fraction(1, 2) ** 4), Fraction(2, 7))
        self.assertEqual(3 * Fraction(1, 4) ** 3 / (1 + Fraction(1, 4) ** 2 + Fraction(1, 4) ** 4), Fraction(4, 91))

    def test_p5_k1_a1_exact_and_four_regime_ordering(self) -> None:
        rk2 = coprime_units(5, 2)
        ik2 = idx_map(rk2)
        src_map = {3: 1, 18: 2, 8: 8, 23: 4}

        def res_ok(pos: int) -> bool:
            s = rk2[pos]
            w_s = src_map.get(s, 0)
            return 2 * P5_A1_F_INT[pos] == 5 * 13981 * w_s + P5_A1_F_INT[ik2[(2 * s) % 25]]

        def fib_ok(r: int) -> bool:
            w8 = {1: 1, 2: 2, 3: 8, 4: 4}[r]
            vals = tuple(map(lambda t: P5_A1_F_INT[ik2[r + t * 5]], range(5)))
            return min(vals) == 2206 * w8

        self.assertTrue(all(map(res_ok, range(len(rk2)))))
        self.assertTrue(all(map(fib_ok, (1, 2, 3, 4))))
        self.assertLess(Fraction(4, 91), Fraction(2206, 13981))
        self.assertLess(Fraction(2206, 13981), Fraction(2, 7))
        self.assertLess(Fraction(2, 7), Fraction(317, 1000))
        self.assertLess(1.0 - math.log(317 / 1000) / math.log(5), 12 / 7)

    def test_rm_induction_superadditivity(self) -> None:
        rk1 = coprime_units(3, 1)
        rk2 = coprime_units(3, 2)
        w = {1: Fraction(2, 3), 2: Fraction(4, 3)}
        w1 = rm_lift(3, 1, 1, Fraction(1, 2), w)
        w2 = rm_lift(3, 1, 2, Fraction(1, 2), w1)
        tw_b1 = dict(zip(rk1, map(lambda r: rm_b1(3, 3, w1, r), rk1)))
        tw_inf = dict(zip(rk1, map(lambda r: rm_inf(3, 3, w1, r), rk1)))
        rt_b1 = rm_lift(3, 1, 1, Fraction(1, 2), tw_b1)
        rt_inf = rm_lift(3, 1, 1, Fraction(1, 2), tw_inf)
        self.assertTrue(all(map(lambda s: rm_b1(3, 9, w2, s) >= rt_b1[s], rk2)))
        self.assertTrue(all(map(lambda s: rm_inf(3, 9, w2, s) >= rt_inf[s], rk2)))

    def test_de0578_barrier_k1_separation(self) -> None:
        def ok_pair(pair: Tuple[int, int]) -> bool:
            p, c = pair
            if c % p == 0:
                return True
            p2 = p * p
            inv2 = (p2 + 1) // 2
            s0 = (c * inv2) % p2
            s1 = ((p + c) * inv2) % p2
            return (s0 % p == s1 % p) and ((2 * s1) % p == c % p) and ((2 * s1) % p2 != c % p2) and ((2 * s0) % p2 == c % p2)

        pairs = tuple(sum(map(lambda p: tuple(map(lambda c: (p, c), (1, -1, 5, 7))), (3, 5, 7, 11, 13)), ()))
        self.assertTrue(all(map(ok_pair, pairs)))

    def test_compact_k2_k3_certificates(self) -> None:
        self.assertTrue(check_cert(2, CERT_K2_INF_W, CERT_K2_INF_F, Fraction(23, 40), "inf"))
        self.assertTrue(check_cert(3, CERT_K3_INF_W, CERT_K3_INF_F, Fraction(89, 125), "inf"))
        self.assertTrue(check_cert(3, CERT_K3_B1_W, CERT_K3_B1_F, Fraction(881, 1000), "1"))
        self.assertTrue(check_cert(3, CERT_K3_B2_W, CERT_K3_B2_F, Fraction(851, 1000), "2"))
        amax_k3 = 1.0 - math.log(89 / 125) / math.log(3)
        self.assertLess(amax_k3, 1.309189)
        self.assertLess(amax_k3, 1.821173)

    def test_untruncated_chi2_interpolation_and_sharp_foil(self) -> None:
        q0 = Fraction(1, 2)
        tau = Fraction(1, 4)
        l_val = Fraction(1, 8)
        c0 = Fraction(2)
        self.assertEqual(
            Fraction(5, 7) * (Fraction(1) / tau) * l_val + Fraction(25, 49) * c0 * Fraction(1, 2),
            (Fraction(5, 7) + Fraction(25, 49) * c0) * Fraction(1, 2),
        )
        r_cold = (Fraction(2, 7), Fraction(10, 7), Fraction(9, 7))
        chi2_cold = sum(map(lambda x: (x - 1) ** 2, r_cold), Fraction(0)) / 3
        l1_cold = sum(map(lambda x: abs(x - 1), r_cold), Fraction(0)) / 3
        self.assertEqual(chi2_cold, Fraction(38, 147))
        self.assertEqual(l1_cold, Fraction(10, 21))

        def check_m(m: int) -> bool:
            hc = Fraction(1, m * m)
            hw = (Fraction(m) - hc) / Fraction(m - 1)
            mean_h = (hc + Fraction(m - 1) * hw) / Fraction(m)
            z_half_ub = Fraction(1) + Fraction(m - 1, m)
            return (
                mean_h == 1
                and hw > 1
                and z_half_ub < 2
                and (hc * l1_cold) / m == Fraction(10, 21 * m * m * m)
                and chi2_cold / m == Fraction(38, 147 * m)
                and (m * chi2_cold) / m == Fraction(38, 147)
                and (m * m * chi2_cold) / m == Fraction(38 * m, 147)
            )

        self.assertTrue(all(map(check_m, (2, 4, 8, 16, 64))))


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_disjoint_rm_operator_and_untruncated_chi2.py | Approved | 2026-12-28
