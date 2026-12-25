"""Pure-stdlib zero-loop parity oracle tests for Lean `#628` (`GeneralPrimeKakutaniCornerCore`)."""

from __future__ import annotations

import math
import unittest

from collatz_cbr import GeneralPrimeKakutaniOracleEngine


class TestLean628GeneralPrimeKakutaniOracle(unittest.TestCase):
    """Exact `Fraction` & numerical parity checks matching Lean `#628` theorems."""

    def test_fixed_point_live_coset_and_dirac_exact_s1(self) -> None:
        eng = GeneralPrimeKakutaniOracleEngine()
        primes = (3, 5, 7, 11)

        def _check_prime(p_val: int) -> None:
            y1 = eng.corner_fixed_point(p_val, 1)
            self.assertEqual((2 * y1) % p_val, 1)
            self.assertEqual((p_val * y1 - (2 * y1 - 1)) % p_val, 0)
            max_r = 4 if p_val <= 5 else 3
            caps = (1, 2, 3, p_val, p_val + 1, p_val + 3)

            def _check_cap(a_val: int) -> None:
                res = eng.verify_corner_lower_bounds_exact_s1(p_val, a_val, max_r)
                self.assertTrue(bool(res["all_ok"]), msg=f"exact s=1 failed for p={p_val}, A={a_val}")
                self.assertTrue(bool(res["dirac_ok"]), msg=f"Dirac failed for p={p_val}, A={a_val}")

            _ = tuple(map(_check_cap, caps))

        _ = tuple(map(_check_prime, primes))
        # Explicit live-coset check at p = 7: y_*(7, 1) = 4 in {1, 2, 4}.
        self.assertEqual(eng.corner_fixed_point(7, 1), 4)
        self.assertEqual(eng.corner_fixed_point(3, 4), 80)

    def test_corner_factor_dichotomy_and_thresholds(self) -> None:
        eng = GeneralPrimeKakutaniOracleEngine()

        def _check_prime(p_val: int) -> None:
            s_inf = eng.untruncated_s_sing(p_val)
            self.assertAlmostEqual(eng.untruncated_corner_factor(p_val, s_inf), 1.0, places=12)

            # 1 <= A <= p: alpha_{p, A}(s) > 1 for every s > 0.
            _ = tuple(
                map(
                    lambda a_val: self.assertGreater(
                        min(map(lambda k: eng.truncated_corner_factor(p_val, a_val, k / 50.0), range(1, 101))),
                        1.0,
                    ),
                    range(1, p_val + 1),
                )
            )

            # A >= p + 1: unique s_sing(p, A) strictly increasing toward s_sing(p).
            s_a1 = eng.truncated_s_sing(p_val, p_val + 1)
            s_a2 = eng.truncated_s_sing(p_val, p_val + 3)
            s_hi = eng.truncated_s_sing(p_val, 160)
            self.assertGreater(s_a1, 0.0)
            self.assertGreater(s_a2, s_a1)
            self.assertLess(s_a2, s_inf)
            self.assertAlmostEqual(s_hi, s_inf, places=6)
            self.assertAlmostEqual(eng.truncated_corner_factor(p_val, p_val + 1, s_a1), 1.0, places=10)

            # Float corner-bound check above and below s_inf.
            max_r = 4 if p_val <= 5 else 3
            res_lo = eng.verify_corner_lower_bounds_float(p_val, p_val + 1, 0.5 * s_inf, max_r)
            res_hi = eng.verify_corner_lower_bounds_float(p_val, p_val + 1, 1.5 * s_inf, max_r)
            self.assertTrue(bool(res_lo["trunc_ok"]) and bool(res_lo["untrunc_ok"]))
            self.assertTrue(bool(res_hi["trunc_ok"]) and bool(res_hi["untrunc_ok"]))

        _ = tuple(map(_check_prime, (3, 5, 7, 11)))
        self.assertAlmostEqual(eng.untruncated_s_sing(3), math.log(1.5) / math.log(2.0), places=12)

    def test_moment_identity_and_l2_growth_ratios(self) -> None:
        eng = GeneralPrimeKakutaniOracleEngine()
        # Exact identity Phi_{p, A}(s, q) == lambda_p^{(A)}(s * q) / lambda_p^{(A)}(s)^q.
        cases = (
            (3, 4, 0.7, 1.5),
            (5, 6, 1.0, 2.0),
            (7, 10, 0.8, 2.3),
            (11, 12, 1.2, 1.7),
        )
        _ = tuple(
            map(
                lambda c: self.assertAlmostEqual(
                    eng.moment_factor_direct(c[0], c[1], c[2], c[3]),
                    eng.moment_factor_ratio(c[0], c[1], c[2], c[3]),
                    places=12,
                ),
                cases,
            )
        )
        # Empirical E[h_{p, r}^2] growth ratio check at s = 1: p = 3 stays bounded/slow vs p = 5, 7 rising.
        r3 = eng.l2_growth_ratios_s1(3, 4)
        r5 = eng.l2_growth_ratios_s1(5, 3)
        self.assertLess(float(r3["last_ratio"]), 1.6)
        self.assertGreater(float(r5["last_ratio"]), 1.0)
        self.assertAlmostEqual(float(r5["predicted_lambda_p_2"]), 5.0 / 3.0, places=12)

    def test_operator_l2_sandwich_and_doob_kl_663_audit_exact(self) -> None:
        eng = GeneralPrimeKakutaniOracleEngine()
        audit = eng.run_operator_l2_sandwich_and_doob_kl_663_audit()
        self.assertTrue(bool(audit["frac_ok"]))
        self.assertTrue(bool(audit["float_ok"]))
        self.assertTrue(bool(audit["all_ok"]))
        self.assertFalse(bool(audit["collatz_conjecture_closed"]))
        float_cases = {int(c["p"]): c for c in audit["float_cases"]}
        self.assertTrue(bool(float_cases[3]["fmin_rising"]))
        self.assertGreater(float(float_cases[3]["rows"][-1]["max_fmin"]), 0.95)
        self.assertGreater(float(float_cases[5]["rows"][-1]["l95"]), float(float_cases[5]["rows"][-1]["l95_lb"]))
        self.assertGreater(float(float_cases[7]["rows"][-1]["l95"]), float(float_cases[7]["rows"][-1]["l95_lb"]))

    def test_doob_rank1_mixing_and_dirichlet_664_audit_exact(self) -> None:
        eng = GeneralPrimeKakutaniOracleEngine()
        audit = eng.run_doob_rank1_mixing_and_dirichlet_664_audit()
        self.assertTrue(bool(audit["frac_ok"]))
        self.assertTrue(bool(audit["float_ok"]))
        self.assertTrue(bool(audit["all_ok"]))
        self.assertFalse(bool(audit["collatz_conjecture_closed"]))
        float_cases = dict(map(lambda c: (int(c["p"]), c), audit["float_cases"]))
        self.assertLess(float(float_cases[3]["rows"][-1]["kl"]), float(float_cases[3]["rows"][-1]["b_log_inv_rho"]))
        self.assertLessEqual(float(float_cases[3]["rows"][-1]["qmax"]), float(float_cases[3]["rows"][-1]["rho_inv_b"]))
        self.assertLessEqual(float(float_cases[5]["rows"][-1]["rho"]), 39.0 / 40.0)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_lean628_general_prime_kakutani_oracle.py | Approved | 2026-12-24
