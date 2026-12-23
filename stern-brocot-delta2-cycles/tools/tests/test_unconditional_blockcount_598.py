"""Unit tests for Overnight W08 unconditional `0`-axiom block-count `#598` upgrade."""

from __future__ import annotations

import unittest

from collatz_cbr.wall1_lab.unconditional_blockcount_598 import (
    UnconditionalBlockCount598Analyzer,
    UnconditionalBlockCount598Config,
    build_lean622_promotion_spec,
)
from collatz_cbr.wall1_lab.unconditional_blockcount_598_ops import (
    audit_exact_ballot_tree_min_alt_runs,
    compute_explicit_elimination_thresholds,
    derive_sympy_bidirectional_contraction,
    extract_orbit_run_pairs_and_audit,
    v_p_exact,
    verify_three_adic_lte_even,
)


class TestUnconditionalBlockCount598(unittest.TestCase):
    """Dual-interpreter tests for W08 (`#622` blueprint, zero loops)."""

    def test_three_adic_lte_even_zero_violations(self) -> None:
        self.assertEqual(v_p_exact(0, 3), 0)
        self.assertEqual(v_p_exact(1, 3), 0)
        self.assertEqual(v_p_exact(54, 3), 3)
        self.assertEqual(v_p_exact(80, 2), 4)
        res = verify_three_adic_lte_even(max_r=500)
        self.assertEqual(res["lte_viols"], 0)
        self.assertEqual(res["checked_count"], 250)

    def test_bidirectional_contraction_rational_and_side_b_sharpness(self) -> None:
        sym = derive_sympy_bidirectional_contraction()
        self.assertEqual(sym["exact_rat_viols"], 0)
        self.assertEqual(sym["sympy_viols"], 0)
        self.assertTrue(sym["coeff_beats_elementary"])
        ss = sym["side_b_steady_state_adversary"]
        assert isinstance(ss, dict)
        self.assertTrue(ss["gamma_steady_gt_one"])
        thr = compute_explicit_elimination_thresholds(k_vals=(2, 4, 10), c0_vals=(0.5, 1.0))
        self.assertEqual(thr["threshold_viols"], 0)

    def test_champion_foil_sandwich_and_foil1a_foil3_separation(self) -> None:
        orb = extract_orbit_run_pairs_and_audit()
        self.assertEqual(orb["sandwich_viols"], 0)
        self.assertEqual(orb["lte_viols_pos1"], 0)
        self.assertTrue(orb["foil1a_r_eq_1"])
        self.assertTrue(orb["foil3_lte_separated"])
        self.assertTrue(orb["pos1_below_gamma_bi_sq"])

    def test_exact_ballot_tree_min_alt_runs_separation(self) -> None:
        tree = audit_exact_ballot_tree_min_alt_runs(horizons=(6, 8, 10, 12))
        self.assertTrue(tree["pos_min_r_monotone_nondec"])
        self.assertTrue(tree["neg_min_r_pinned_one"])

    def test_analyzer_and_lean622_spec_smoke(self) -> None:
        cfg = UnconditionalBlockCount598Config(max_l_tree=12, max_r_lte=200)
        metrics = UnconditionalBlockCount598Analyzer(cfg).run_all()
        self.assertEqual(metrics["verdict"], "SIDE_A_UNCONDITIONAL_BLOCKCOUNT_598_READY_NON_CLOSURE")
        self.assertEqual(metrics["exact_viols"], 0)
        self.assertEqual(metrics["sympy_viols"], 0)
        self.assertFalse(metrics["collatz_conjecture_closed"])
        spec = build_lean622_promotion_spec(metrics)
        self.assertEqual(spec["milestone"], "#622")
        self.assertFalse(spec["collatz_conjecture_closed"])
        self.assertEqual(len(spec["modules"]), 4)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_unconditional_blockcount_598.py | Approved | 2026-12-23
