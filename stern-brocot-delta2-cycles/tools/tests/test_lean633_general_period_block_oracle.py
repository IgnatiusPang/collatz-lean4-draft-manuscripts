"""Dual-interpreter unit tests for the #633 general periodic-block & Wall-2 oracle."""

from __future__ import annotations

import ast
import pathlib
import sys
import unittest

TOOLS_DIR = pathlib.Path(__file__).resolve().parents[1]
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr.wall1_lab.disjoint_general_period_block_ops import (  # noqa: E402
    GeneralPeriodBlockEngine,
    block_carry,
)


class TestLean633GeneralPeriodBlockOracle(unittest.TestCase):
    """Tests for AST zero-loop hygiene, Pillai witnesses, and all-v recurrence."""

    def test_general_period_ast_zero_loops_and_apaf_footer(self) -> None:
        target = TOOLS_DIR / "collatz_cbr" / "wall1_lab" / "disjoint_general_period_block_ops.py"
        src = target.read_text(encoding="utf-8")
        tree = ast.parse(src)
        bad_nodes = tuple(
            filter(
                lambda n: isinstance(n, (ast.For, ast.While, ast.AsyncFor))
                or (
                    isinstance(n, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp))
                    and len(n.generators) > 1
                ),
                ast.walk(tree),
            )
        )
        self.assertEqual(len(bad_nodes), 0)
        self.assertIn("# APAF Bioinformatics | disjoint_general_period_block_ops.py | Approved |", src)

    def test_block_carry_identities(self) -> None:
        self.assertEqual(block_carry((True,)), 1)
        self.assertEqual(block_carry((True, False)), 1)
        self.assertEqual(block_carry((True, True)), 5)
        self.assertEqual(block_carry((True, False, False)), 1)
        self.assertEqual(block_carry((True, False, True, False)), 7)

    def test_full_audit_passes_all_pillars(self) -> None:
        res = GeneralPeriodBlockEngine().run_full_audit(max_lm=12, max_v=5)
        self.assertEqual(res["verdict"], "GENERAL_PERIOD_BLOCK_AND_WALL2_VERIFIED")
        self.assertTrue(bool(res["pillar1_ok"]))
        self.assertTrue(bool(res["pillar2_const_val_all_v"]["all_ok"]))
        self.assertTrue(bool(res["pillar3_ok"]))
        self.assertFalse(bool(res["collatz_conjecture_closed"]))

    def test_corner_excised_bulk_and_ordp_swap_q1_audit(self) -> None:
        res = GeneralPeriodBlockEngine().run_corner_excised_bulk_and_ordp_swap_q1_audit(
            fast_mode=True
        )
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        alg = res["algebraic_swap_and_parity_check"]
        self.assertTrue(bool(alg["min_l1_dist_ge_2ord"]))
        self.assertTrue(bool(alg["p3_visit_parity_exact_ok"]))
        if bool(res["numpy_available"]):
            self.assertGreaterEqual(len(res["c1_domain"]), 2)
            self.assertGreaterEqual(len(res["c2a_swap_scaling"]), 2)
            self.assertGreaterEqual(len(res["c2b_parity"]), 1)
            self.assertTrue(
                all(map(lambda g: bool(g["all_min_l1_ge_2ord"]), res["c2a_swap_scaling"]))
            )
            p3_sh = res["c2a_swap_scaling"][0]["shells"][1]
            p3_r6 = next(iter(filter(lambda r: int(r["L0"]) == 6, p3_sh["by_radius"])))
            self.assertEqual(int(p3_r6["num_components"]), 1)
            self.assertGreater(float(p3_r6["lambda2"]), 0.0)
            p5_sh = res["c2a_swap_scaling"][1]["shells"][0]
            p5_r12 = next(iter(filter(lambda r: int(r["L0"]) == 12, p5_sh["by_radius"])))
            self.assertEqual(int(p5_r12["num_components"]), 1)
            self.assertGreater(float(p5_r12["lambda2"]), 0.0)

    def test_molchan_liu_cascade_and_doob_policy_dv_q1_audit(self) -> None:
        res = GeneralPeriodBlockEngine().run_molchan_liu_cascade_and_doob_policy_dv_q1_audit(
            fast_mode=True
        )
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        pi = res["policy_indep_frac"]
        self.assertTrue(bool(pi["all_indep_lt_B"]))
        self.assertTrue(bool(pi["p3_p5_jump_at_B"]))
        if bool(res["numpy_available"]):
            self.assertLess(float(res["b2_parity_err"]), 1e-12)
            p3_u, p3_f = res["f1_regimes"][0], res["f1_regimes"][1]
            self.assertGreater(float(p3_u["psi25_neg_log"][-1]), float(p3_f["psi25_neg_log"][-1]))
            self.assertIn("phi_over_psi", p3_u["rows"][0])
            f2a_p3 = res["f2a_doob_dv"][0]["rows"]
            self.assertTrue(all(map(lambda r: float(r["exp_doob_lb1"]) <= float(r["rho"]) + 1e-3, f2a_p3)))
            self.assertGreaterEqual(len(res["f2b_subifs"][0]["rows"]), 2)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_lean633_general_period_block_oracle.py | Approved | 2026-12-25
