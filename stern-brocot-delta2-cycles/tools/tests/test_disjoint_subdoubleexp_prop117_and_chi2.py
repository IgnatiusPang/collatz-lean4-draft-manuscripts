"""Zero-loop pure-stdlib unit tests for SB #726 sub-doubly-exponential Prop 1.17 & chi2 bounds.

Covers:
1. Decoupled Section 7 parameter schedule inequalities (removing S_log = L_2^14)
   and elementary induction lemma (4 * m + 3)^6 <= 2^m for m >= 64.
2. Sub-doubly-exponential cutoff scaling L_cut <= c_L * A^(3/2) and C_out <= exp(c_0 * A^(5/2)).
3. Direct log-domain L^1 step absorption (c_1 = 243 * c_0 + 50, retiring 40^9 + 205).
4. Exact saddle-point stretched-log bound exp(-c_s * (log(M + 2))^(5/3)) and warm absorption.
5. Exact Fraction 6-residue foil separating untruncated E_Haar[chi2_M] from L^1 and E_nu[chi2_M].
6. AST zero-loop hygiene (AST_BAD = 0) and zero Unicode em dashes (EM_DASH = 0).
"""

from __future__ import annotations

import ast
import math
import pathlib
import unittest
from fractions import Fraction


def _pow_4m3_six_le_two_pow(m: int) -> bool:
    if m < 64:
        return (4 * m + 3) ** 6 <= (1 << m)
    return 6 * ((4 * m + 3).bit_length()) <= m


def _pow_eight_le_two_pow(L: int) -> bool:
    if L < 64:
        return (L ** 8) <= (1 << max(0, L - 2))
    return 8 * (L.bit_length()) <= (L - 2)


def _bit_log2(n: int) -> int:
    return 0 if n <= 1 else n.bit_length() - 1


def _subde_params(A: int, K1: int, kc710: int, c1_ceil: int) -> dict[str, int]:
    R_stage = 128 * K1 * (A + 1) + 1
    P_exp = 32 * A + 32
    B_skip = P_exp + 3
    K_ep = 4 + 4 * R_stage + B_skip
    u_star = math.isqrt(32 * K_ep) + 1
    r = 4 * (u_star + 1)
    E_min = max(
        max(256, kc710 + 2),
        max(2 * (P_exp + 10 + c1_ceil), 24 * (_bit_log2(r) + 2)),
    )
    L_cut = max(max(3200, max(K_ep, c1_ceil + 2)), r * E_min)
    return {
        "A": A,
        "K1": K1,
        "kc710": kc710,
        "c1_ceil": c1_ceil,
        "R_stage": R_stage,
        "P_exp": P_exp,
        "B_skip": B_skip,
        "K_ep": K_ep,
        "u_star": u_star,
        "r": r,
        "E_min": E_min,
        "L_cut": L_cut,
    }


def _check_L2_schedule(p: dict[str, int], mult: int) -> bool:
    L2 = mult * p["L_cut"]
    r = p["r"]
    u_star = p["u_star"]
    K_ep = p["K_ep"]
    P_exp = p["P_exp"]
    kc710 = p["kc710"]
    c1_ceil = p["c1_ceil"]
    E_S = L2 // r
    E_q = E_S // 4

    ok_basic = (
        L2 >= 3200
        and L2 >= max(1000, kc710)
        and E_S >= p["E_min"]
        and E_S >= max(2, kc710)
        and K_ep <= L2
        and c1_ceil + 1 <= L2
        and 32 * K_ep < u_star * u_star
    )
    ok_L2_6 = (
        _pow_4m3_six_le_two_pow(E_q)
        and E_S <= 4 * E_q + 3
        and 6 * (_bit_log2(r) + 2) <= E_q
        and L2 <= 2 * r * E_S
    )
    ok_t4a_exp = (P_exp + 9 + c1_ceil + 2 * E_q) <= E_S
    ok_hm_exp = (1 + E_q + 2 * (u_star + 1) * (E_q + E_S)) <= (L2 - 2)
    ok_hm_scaled = 8 * (1 + E_q + 2 * (u_star + 1) * (E_q + E_S)) <= 8 * (L2 - 2)
    ok_pow8 = _pow_eight_le_two_pow(L2)
    return ok_basic and ok_L2_6 and ok_t4a_exp and ok_hm_exp and ok_hm_scaled and ok_pow8


class TestSubDoubleExpProp117AndChi2(unittest.TestCase):
    def test_ast_zero_loops_and_no_em_dash(self) -> None:
        self_path = pathlib.Path(__file__).resolve()
        src = self_path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(self_path))
        banned = (
            ast.For,
            ast.AsyncFor,
            ast.While,
            ast.ListComp,
            ast.SetComp,
            ast.DictComp,
            ast.GeneratorExp,
        )
        ast_bad = sum(map(lambda n: 1 if isinstance(n, banned) else 0, ast.walk(tree)))
        self.assertEqual(ast_bad, 0)
        self.assertEqual(src.count("\u2014"), 0)

    def test_elementary_induction_lemmas(self) -> None:
        self.assertTrue(_pow_4m3_six_le_two_pow(64))
        self.assertTrue(_pow_4m3_six_le_two_pow(100))
        self.assertTrue(10 * (4 * 65 + 3) <= 11 * (4 * 64 + 3))
        self.assertLess(11 ** 6, 2 * (10 ** 6))
        self.assertTrue(_pow_eight_le_two_pow(64))
        self.assertTrue(_pow_eight_le_two_pow(3200))
        self.assertLess(13 ** 8, 2 * (12 ** 8))

    def test_decoupled_section7_schedule(self) -> None:
        triples = ((1, 1, 1), (100, 100, 100), (10000, 10000, 10000))
        As = (1, 2, 5, 10, 50, 200)
        mults = (1, 2, 10)
        ok_all = all(
            map(
                lambda tr: all(
                    map(
                        lambda a: all(
                            map(
                                lambda m: _check_L2_schedule(
                                    _subde_params(a, tr[0], tr[1], tr[2]), m
                                ),
                                mults,
                            )
                        ),
                        As,
                    )
                ),
                triples,
            )
        )
        self.assertTrue(ok_all)

    def test_subdouble_exp_c0_bound(self) -> None:
        K1, kc710, c1_ceil = 100, 100, 100
        c_K = 1024 * K1 + 100
        c_r = 4.0 * (math.sqrt(32.0 * c_K) + 2.0)
        c_r_nat = math.ceil(c_r) + 1
        c_E = max(
            max(256, kc710 + 2),
            max(2 * (74 + c1_ceil), 24 * (_bit_log2(c_r_nat) + 4)),
        )
        c_L = max(max(3200.0, max(float(c_K), float(c1_ceil + 2))), c_r * float(c_E))
        c_0 = 16.0 * c_L + 66.0

        def _check_a(A: int) -> bool:
            p = _subde_params(A, K1, kc710, c1_ceil)
            ok_L = float(p["L_cut"]) <= c_L * (A ** 1.5)
            log_cout_ub = (16 * p["L_cut"] + 64) * A + 2
            ok_C = float(log_cout_ub) <= c_0 * (A ** 2.5)
            return ok_L and ok_C

        self.assertTrue(all(map(_check_a, (1, 2, 5, 10, 50, 100, 500))))
        self.assertGreater(c_0, 0.0)

    def test_log_domain_l1_absorption_retires_old_floor(self) -> None:
        self.assertGreater(math.exp(2.0), 7.0)
        self.assertGreater(math.exp(3.0), 16.0)
        self.assertGreater(math.exp(4.0), 52.0)
        self.assertGreater(math.exp(5.0), 60.0)
        self.assertEqual(9 ** 2 * 3, 243)
        old_floor = 40 ** 9 + 205
        self.assertEqual(old_floor, 262144000000205)

        r1 = Fraction(78125, 82944)
        r2 = (Fraction(9, 10) ** 11) * (Fraction(5, 4) ** 5)
        self.assertLessEqual(Fraction(1, 1) / (Fraction(1, 1) - r1), Fraction(18, 1))
        self.assertLessEqual(Fraction(1, 1) / (Fraction(1, 1) - r2), Fraction(25, 1))

        c0 = 3.1e7
        c1 = 243.0 * c0 + 50.0

        def _check_p(p_deg: int) -> bool:
            A = 4 * p_deg + 5
            ln_good = (
                243.0 * c0 * (p_deg ** 2.5)
                + 48.0 * p_deg
            )
            ln_bad_ub = (p_deg ** 2) + 7.0 * p_deg + 4.0
            ln_rhs = c1 * (p_deg ** 2.5)
            ln_60 = 1.0 + 5.0 * p_deg
            return (
                A <= 9 * p_deg
                and ln_bad_ub <= ln_good
                and (ln_good + 1.0) <= ln_rhs
                and ln_60 <= ln_rhs
                and (3 * (p_deg + 1) + 2) <= 8 * p_deg
            )

        self.assertTrue(all(map(_check_p, (1, 2, 5, 10, 20, 50, 100, 500))))

    def test_saddle_point_and_warm_gibbs_absorption(self) -> None:
        c1 = 7.5e9
        c_raw = 0.3 * ((2.0 / (5.0 * c1)) ** (2.0 / 3.0))
        c_s = c_raw / (2.0 ** (5.0 / 3.0))
        t0 = max(1.0, (10.0 / 3.0) ** 1.5 * (2.5 * c1))

        def _check_t(t: float) -> bool:
            p_star = (2.0 * t / (5.0 * c1)) ** (2.0 / 3.0)
            p = math.floor(p_star)
            lhs = c1 * (p ** 2.5) - p * t
            rhs = -c_raw * (t ** (5.0 / 3.0))
            return p >= 1 and p >= 0.7 * p_star and lhs <= rhs

        self.assertTrue(all(map(_check_t, (t0, 2.0 * t0, 10.0 * t0, 1000.0 * t0))))
        self.assertTrue(
            all(map(lambda M: (M + 2) <= (M + 1) ** 2, (1, 2, 3, 10, 100, 10000)))
        )

        # Verify dynamic B_M split for gibbsDelta (0 < beta < q0)
        beta, q0 = 1.0, 1.5
        u = 1e8
        B_M = (c_s / (2.0 * (beta + 1.0))) * (u ** (2.0 / 3.0))
        warm_exp = B_M * (beta + 1.0) * u - c_s * (u ** (5.0 / 3.0))
        cold_exp = -B_M * (q0 - beta) * (u / 2.0)
        c_s_prime = min(c_s / 2.0, c_s * (q0 - beta) / (4.0 * (beta + 1.0)))
        self.assertLessEqual(warm_exp, -c_s_prime * (u ** (5.0 / 3.0)) + 1e-8)
        self.assertLessEqual(cold_exp, -c_s_prime * (u ** (5.0 / 3.0)) + 1e-8)

    def test_exact_fraction_untruncated_haar_chi2_foil(self) -> None:
        r_cold = (Fraction(2, 7), Fraction(10, 7), Fraction(9, 7))
        r_warm = (Fraction(1, 1), Fraction(1, 1), Fraction(1, 1))
        self.assertTrue(
            all(map(lambda r: Fraction(2, 7) <= r <= Fraction(11, 7), r_cold + r_warm))
        )

        def _check_eps(eps: Fraction) -> bool:
            h_cold = eps
            h_warm = (Fraction(6, 1) - eps) / 5
            mean_ok = (h_cold + 5 * h_warm) / 6 == 1
            cons_cold_ok = sum(map(lambda r: h_cold * r, r_cold)) / 3 == h_cold
            cons_warm_ok = sum(map(lambda r: h_warm * r, r_warm)) / 3 == h_warm
            chi2_cold = sum(map(lambda r: (r - 1) ** 2, r_cold)) / 3
            e_haar_l1 = (sum(map(lambda r: abs(h_cold * (r - 1)), r_cold)) / 3) / 6
            e_nu_chi2 = (h_cold * chi2_cold) / 6
            e_haar_chi2 = chi2_cold / 6
            return (
                mean_ok
                and cons_cold_ok
                and cons_warm_ok
                and chi2_cold == Fraction(38, 147)
                and e_haar_l1 == Fraction(5, 63) * eps
                and e_nu_chi2 == Fraction(19, 441) * eps
                and e_haar_chi2 == Fraction(19, 441)
            )

        self.assertTrue(
            all(map(_check_eps, (Fraction(1, 10), Fraction(1, 1000), Fraction(1, 10 ** 9))))
        )

    def test_exact_factor_three_nu_chi2_cancellation(self) -> None:
        # Mirrors p3_a1_l1_and_nu_chi2_stretched_log_decay:
        # sum_{x0} H_M(x0) * chi2(x0) / |R_{1+M}| <= (5/7) * sum_{x0, j} |H_{M+1} - H_M| / |R_{2+M}|
        card_M = Fraction(2, 1)
        card_M1 = Fraction(6, 1)
        h_M = (Fraction(3, 4), Fraction(5, 4))
        ratios = (
            (Fraction(2, 7), Fraction(10, 7), Fraction(9, 7)),
            (Fraction(6, 7), Fraction(1, 1), Fraction(8, 7)),
        )

        def _row_lhs(pair: tuple[Fraction, tuple[Fraction, Fraction, Fraction]]) -> Fraction:
            h, rs = pair
            return h * (sum(map(lambda r: (r - 1) ** 2, rs)) / 3)

        def _row_l1(pair: tuple[Fraction, tuple[Fraction, Fraction, Fraction]]) -> Fraction:
            h, rs = pair
            return sum(map(lambda r: abs(h * (r - 1)), rs))

        lhs = sum(map(_row_lhs, zip(h_M, ratios))) / card_M
        rhs = Fraction(5, 7) * (sum(map(_row_l1, zip(h_M, ratios))) / card_M1)
        self.assertLessEqual(lhs, rhs)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_disjoint_subdoubleexp_prop117_and_chi2.py | Approved | 2026-12-28
