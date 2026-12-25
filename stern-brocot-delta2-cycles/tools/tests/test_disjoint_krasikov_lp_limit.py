"""Dual-interpreter tests for the lift-conserving Krasikov-Lagarias LP asymptotic engine."""

from __future__ import annotations

import ast
import pathlib
import sys
import unittest

TOOLS_DIR = pathlib.Path(__file__).resolve().parents[1]
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr.wall1_lab.disjoint_krasikov_lp_ops import (  # noqa: E402
    HAS_SCIPY,
    KrasikovLagariasAsymptoticLpEngine,
)


class TestDisjointKrasikovLpLimit(unittest.TestCase):
    """Tests for AST zero-loop hygiene, odd-c invariance, exact certs, and 5x+1 cap."""

    def test_ast_zero_loops_and_apaf_footer(self) -> None:
        target = TOOLS_DIR / "collatz_cbr" / "wall1_lab" / "disjoint_krasikov_lp_ops.py"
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
        self.assertIn("# APAF Bioinformatics | disjoint_krasikov_lp_ops.py | Approved |", src)

    @unittest.skipUnless(HAS_SCIPY, "scipy HiGHS required")
    def test_k5_cert_and_oddc_invariance(self) -> None:
        eng = KrasikovLagariasAsymptoticLpEngine()
        r_pos = eng.solve_level(3, 1, 5, certify_frac=True)
        r_neg = eng.solve_level(3, -1, 5, certify_frac=True)
        r_c5 = eng.solve_level(3, 5, 5, certify_frac=True)
        self.assertGreaterEqual(float(r_pos["alpha_est"]), 0.73)
        self.assertAlmostEqual(float(r_pos["alpha_est"]), float(r_neg["alpha_est"]), delta=1e-4)
        self.assertAlmostEqual(float(r_pos["alpha_est"]), float(r_c5["alpha_est"]), delta=1e-4)
        self.assertTrue(bool(r_pos["dual_cert"].get("certified", False)))

    @unittest.skipUnless(HAS_SCIPY, "scipy HiGHS required")
    def test_foil2_5x1_capped_below_s_star(self) -> None:
        eng = KrasikovLagariasAsymptoticLpEngine()
        res = eng.run_asymptotic_audit(max_k=5)
        self.assertEqual(res["verdict"], "KL_ASYMPTOTIC_AUDIT_OK")
        self.assertTrue(bool(res["foil2_5x1_capped_ok"]))
        self.assertTrue(bool(res["odd_c_invariance_ok"]))
        self.assertTrue(bool(res["k5_ge_073_ok"]))


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_disjoint_krasikov_lp_limit.py | Approved | 2026-12-24
