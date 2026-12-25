"""Dual-interpreter tests for `KrasikovMdpPolicyEngine` (`disjoint_krasikov_mdp_ops.py`)."""

from __future__ import annotations

import ast
import pathlib
import unittest

from collatz_cbr.wall1_lab import HAS_SCIPY, KrasikovMdpPolicyEngine


class TestDisjointKrasikovMdpPolicy(unittest.TestCase):
    def test_exact_cycle_sum_identity_p3_and_p5(self) -> None:
        eng = KrasikovMdpPolicyEngine()
        specs = ((3, 1, 2, 1, 2), (3, 1, 3, 2, 3), (3, -1, 3, 1, 2), (5, 1, 2, 1, 2))
        results = tuple(map(lambda s: eng.certify_cycle_sum_exact(*s), specs))
        self.assertTrue(all(map(lambda r: bool(r["exact_ok"]), results)))

    def test_b2_collapse_and_policy_perron_parity(self) -> None:
        if not HAS_SCIPY:
            self.skipTest("SciPy unavailable in system Python interpreter")
        eng = KrasikovMdpPolicyEngine()
        b2 = eng.verify_mod2b_collapse_b2(3, 1, 3)
        self.assertTrue(bool(b2["ok"]), b2)
        p3 = eng.extract_optimal_mdp_policy(3, 1, 4)
        self.assertTrue(bool(p3["ok"]), p3)
        self.assertIsNotNone(p3["policy_gap"])
        self.assertLess(float(p3["policy_gap"]), 5e-3)

    def test_doob_tower_nilpotency_and_policy_kl_665_audit_exact(self) -> None:
        eng = KrasikovMdpPolicyEngine()
        res = eng.run_doob_tower_nilpotency_and_policy_kl_665_audit()
        self.assertEqual(res["milestone"], 665)
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        self.assertTrue(bool(res["frac_ok"]), res)
        self.assertTrue(bool(res["float_ok"]), res)
        self.assertTrue(bool(res["all_ok"]), res)

    def test_ast_zero_loop_and_apaf_hygiene(self) -> None:
        mod_path = (
            pathlib.Path(__file__).resolve().parents[1]
            / "collatz_cbr"
            / "wall1_lab"
            / "disjoint_krasikov_mdp_ops.py"
        )
        src = mod_path.read_text(encoding="utf-8")
        tree = ast.parse(src)
        loops = tuple(
            filter(lambda n: isinstance(n, (ast.For, ast.While, ast.AsyncFor)), ast.walk(tree))
        )
        self.assertEqual(loops, ())
        self.assertIn("APAF Bioinformatics | disjoint_krasikov_mdp_ops.py", src)
        self.assertLess(len(src.splitlines()), 650)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_disjoint_krasikov_mdp_policy.py | Approved | 2026-12-24
