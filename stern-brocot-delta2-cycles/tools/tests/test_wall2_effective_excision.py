"""Unit tests for Track C Wall 2 effective power-of-3 quartic excision falsifier."""

from __future__ import annotations

import pathlib
import sys
import unittest

from collatz_cbr.wall1_lab import wall2_effective_power3_excision as w2e
from collatz_cbr.wall1_lab.wall2_maynard_shmerkin_falsifier import CRAMER_CEILING_PT336


class TestWall2EffectivePower3Excision(unittest.TestCase):
    """Verify PT #339 exact constants, excision sets, foil symmetry, and falsification verdict."""

    def test_pt339_exact_constants_match_lean_bounds(self) -> None:
        self.assertGreater(w2e.LAM_S, 1.70951128)
        self.assertLess(w2e.LAM_S, 1.70951130)
        self.assertLess(w2e.c_eff_trivial_fourth(w2e.LAM_S), 0.04854)
        self.assertLess(w2e.C_EFF_TRIVIAL_OPT, 0.04854)
        self.assertLess(w2e.C_EFF_TRIVIAL_OPT, CRAMER_CEILING_PT336)
        self.assertAlmostEqual(w2e.COSET_SATELLITE_GROWTH_EXP, 0.095682, places=5)
        self.assertAlmostEqual(w2e.SPIKE_AVG_GAMMA_EXPONENT, 0.808636, places=5)
        self.assertGreater(w2e.SPIKE_AVG_GAMMA_EXPONENT, w2e.GAMMA_MAX_DE0672A_PT339)
        self.assertAlmostEqual(
            w2e.c_eff_from_normalized_m4_avg(
                (1.0 + 6.0 * (w2e.LAM_S ** 2) + (w2e.LAM_S ** 4)) ** 10
                / ((1.0 + w2e.LAM_S) ** 40),
                10,
                w2e.LAM_S,
            ),
            w2e.c_eff_trivial_fourth(w2e.LAM_S),
            places=10,
        )

    def test_cofactor_excision_and_dyadic_twin_identification(self) -> None:
        e1 = w2e.build_cofactor_power3_excision_set(8, 1)
        self.assertLessEqual(len(e1), 16)
        self.assertTrue(all(map(lambda xi: (xi & 1) == 1 and 0 < xi < 256, e1)))
        self.assertIn(1, e1)
        self.assertIn(255, e1)
        self.assertIn(3, e1)
        e5 = w2e.build_cofactor_power3_excision_set(8, 5)
        self.assertTrue(set(e1).issubset(set(e5)))
        self.assertIn(5, e5)
        self.assertIn(251, e5)
        # Exact half- and quarter-period dyadic twins at T=18: 2^17 - 3^9 = 111389, 2^16 - 3^9 = 45853
        self.assertEqual(w2e.identify_dyadic_power3_twin(-111389, 18), "2^17-3^9")
        self.assertEqual(w2e.identify_dyadic_power3_twin(-45853, 18), "2^16-3^9")

    def test_pm_c_exact_invariance_and_5x1_departure(self) -> None:
        sym = w2e.check_pm_c_and_5x1_foil_symmetry(t_len=10)
        self.assertLess(sym["pointwise_m4_diff_3xp1_vs_3xm1"], 1e-12)
        self.assertLess(sym["rel_m4_diff_3xp1_vs_3xm1"], 1e-12)
        self.assertLess(sym["rel_m4_diff_3xp1_vs_3xp5"], 1e-12)
        self.assertLess(sym["rel_max_diff_3xp1_vs_3xp5"], 1e-12)
        self.assertGreater(sym["rel_m4_diff_3xp1_vs_5xp1"], 1e-2)

    def test_horizon_evaluation_and_b_monotonicity(self) -> None:
        row = w2e.evaluate_excision_horizon(16, cofactor_bounds=(1, 5, 13))
        self.assertLess(float(row["c_eff_sum_unexcised"]), CRAMER_CEILING_PT336)
        shares = tuple(map(lambda br: float(br["residual_m4_share"]), row["b_rows"]))
        self.assertGreaterEqual(shares[0], shares[1])
        self.assertGreaterEqual(shares[1], shares[2])
        self.assertGreater(float(row["b1_excised_share"]), 0.65)
        self.assertGreater(float(shares[2]), 0.25)

    def test_proof_lab_integration_when_available(self) -> None:
        lab_src = pathlib.Path("/Users/ignatiuspang/Workings/2026/proof-falsification-lab/src")
        if lab_src.is_dir() and str(lab_src) not in sys.path:
            sys.path.insert(0, str(lab_src))
        rep = w2e.run_track_c_effective_excision_audit(horizons=(12, 16, 18), cofactor_bounds=(1, 5, 13))
        self.assertFalse(rep["collatz_conjecture_closed"])
        self.assertFalse(rep["unconditional_c_prime_gt_cramer_achieved"])
        lab = rep["proof_lab_audit"]
        if lab.get("proof_lab_available"):
            self.assertEqual(lab["twin_status"], "KILLED_BY_TWIN")
            self.assertTrue(lab["auto_handle_is_redundant"])
            self.assertEqual(lab["auto_handle_decision_with_existing"], "REDUNDANT_SKIP")


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_wall2_effective_excision.py | Approved | 2027-01-01
