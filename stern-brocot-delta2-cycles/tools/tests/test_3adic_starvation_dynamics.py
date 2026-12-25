"""Dual-interpreter zero-loop tests for `#641` oracle and `3`-adic starvation dynamics."""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import unittest

from collatz_cbr.wall1_lab.disjoint_3adic_starvation_dynamics_ops import (
    HAS_NUMPY,
    StarvationDynamicsEngine,
    closed_form_p3_stat_seed,
    exact_p3_sibling_check,
)

SRC_PATH = (
    Path(__file__).resolve().parent.parent
    / "collatz_cbr"
    / "wall1_lab"
    / "disjoint_3adic_starvation_dynamics_ops.py"
)


class TestThreeAdicStarvationDynamics(unittest.TestCase):
    def test_exact_p3_stat_seed_closed_form(self) -> None:
        g1 = closed_form_p3_stat_seed(1, Fraction(2))
        g2 = closed_form_p3_stat_seed(5, Fraction(2))
        self.assertEqual(g1[1], Fraction(2, 3))
        self.assertEqual(g1[2], Fraction(4, 3))
        self.assertEqual(g2[1], Fraction(4, 3))
        self.assertEqual(g2[2], Fraction(2, 3))

    def test_exact_p3_sibling_anti_starvation(self) -> None:
        res = exact_p3_sibling_check(1, 11, 1)
        self.assertTrue(res["applicable"])
        self.assertTrue(res["exact_identity_ok"])
        self.assertTrue(res["escaped_ok"])
        self.assertEqual(res["v_a_mod9"], 7)
        self.assertEqual(res["v_a2_mod9"], 2)

    def test_full_oracle_and_optional_numpy_sweep(self) -> None:
        out = StarvationDynamicsEngine().run_full_audit(max_m=5, max_b=2)
        oracle = out["exact_oracle_641"]
        self.assertTrue(oracle["all_exact_ok"])
        self.assertTrue(oracle["martingale_all_ok"])
        self.assertTrue(oracle["sibling_all_ok"])
        self.assertFalse(out["collatz_conjecture_closed"])
        if HAS_NUMPY:
            self.assertTrue(out["alpha_monotonicity"]["all_monotone_decreasing"])
            self.assertIn("capped_escape_sweep", out)

    def test_four_regime_min_h_starvation_audit_and_hygiene(self) -> None:
        text = SRC_PATH.read_text(encoding="utf-8")
        self.assertLess(len(text.splitlines()), 650)
        self.assertNotIn("\u2014", text)
        self.assertIn("APAF Bioinformatics | disjoint_3adic_starvation_dynamics_ops.py | Approved", text)
        tree = ast.parse(text)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, (ast.For, ast.While)), ast.walk(tree))), ())
        self.assertEqual(
            tuple(
                filter(
                    lambda n: isinstance(n, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp))
                    and len(n.generators) > 1,
                    ast.walk(tree),
                )
            ),
            (),
        )
        out = StarvationDynamicsEngine().run_four_regime_min_h_starvation_audit(
            regimes=(("p3_a1", 3, 1.0, 3), ("p5_a1", 5, 1.0, 2))
        )
        self.assertFalse(out["collatz_conjecture_closed"])
        regs = dict(map(lambda r: (r["regime"], r), out["regimes"]))
        self.assertAlmostEqual(float(regs["p3_a1"]["rows"][0]["min_h"]), 5.0 / 21.0, places=6)
        if HAS_NUMPY:
            self.assertEqual(regs["p3_a1"]["rows"][2]["r_star_mod_p5"], 79)
            self.assertIn("a3_summary", regs["p3_a1"])


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_3adic_starvation_dynamics.py | Approved | 2026-12-24
