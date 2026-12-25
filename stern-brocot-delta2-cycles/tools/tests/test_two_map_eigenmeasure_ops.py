"""Dual-interpreter tests for `disjoint_two_map_eigenmeasure_ops.py` (#649)."""

from __future__ import annotations

import ast
from pathlib import Path
import sys
import unittest

TOOLS_DIR = Path(__file__).resolve().parent.parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr.wall1_lab.disjoint_two_map_eigenmeasure_ops import (  # noqa: E402
    HAS_NUMPY,
    TwoMapEigenmeasureConfig,
    TwoMapEigenmeasureEngine,
)

SRC_PATH = TOOLS_DIR / "collatz_cbr" / "wall1_lab" / "disjoint_two_map_eigenmeasure_ops.py"
CLI_PATH = TOOLS_DIR / "collatz_cbr" / "cli_lab_disjoint_sets_b.py"


class TestTwoMapEigenmeasureOps(unittest.TestCase):
    def test_eigenmeasure_ast_zero_loops_and_line_caps(self) -> None:
        tuple(
            map(
                lambda p_cap: self._check_hygiene(p_cap[0], p_cap[1]),
                ((SRC_PATH, 650), (CLI_PATH, 180)),
            )
        )

    def _check_hygiene(self, path: Path, line_cap: int) -> None:
        text = path.read_text(encoding="utf-8")
        self.assertLess(len(text.splitlines()), line_cap)
        self.assertIn(f"APAF Bioinformatics | {path.name} | Approved", text)
        self.assertNotIn("\u2014", text)
        tree = ast.parse(text)
        forbidden = tuple(
            filter(lambda n: isinstance(n, (ast.For, ast.While)), ast.walk(tree))
        )
        self.assertEqual(forbidden, ())
        bad_comps = tuple(
            filter(
                lambda n: isinstance(
                    n, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
                )
                and len(n.generators) > 1,
                ast.walk(tree),
            )
        )
        self.assertEqual(bad_comps, ())

    def test_exact_649_oracle(self) -> None:
        ora = TwoMapEigenmeasureEngine().verify_exact_649_oracle()
        self.assertTrue(ora["subunit_p5_ok"])
        self.assertTrue(ora["p3_subunit_gt1_ok"])
        self.assertTrue(ora["hensel_all_ok"])
        self.assertTrue(ora["sandwich_all_ok"])
        self.assertTrue(ora["haar_exact_eq_ok"])
        self.assertTrue(ora["all_ok"])

    def test_zero_residual_bellman_eigenmeasure_sweep(self) -> None:
        cfg = TwoMapEigenmeasureConfig(
            p3_max_b=4,
            p5_max_b=3,
            p11_max_b=2,
            bellman_iters=320,
            primal_iters=2000,
        )
        res = TwoMapEigenmeasureEngine().run_full_audit(cfg)
        self.assertEqual(res["verdict"], "TWO_MAP_EIGENMEASURE_649_AUDIT_OK")
        self.assertFalse(res["collatz_conjecture_closed"])
        if HAS_NUMPY:
            self.assertLess(float(res["max_eq_err_all"]), 1e-7)
            self.assertLess(float(res["max_cyc_slack_all"]), 1e-6)
            self.assertLess(
                max(map(lambda r: float(r["max_eq_err"]), res["p3_alpha1_sweep"] + res["p5_alpha1_sweep"])),
                1e-10,
            )
            self.assertEqual(len(res["p3_alpha1_sweep"]), 3)
            self.assertEqual(len(res["p5_alpha1_sweep"]), 2)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_two_map_eigenmeasure_ops.py | Approved | 2026-12-24
