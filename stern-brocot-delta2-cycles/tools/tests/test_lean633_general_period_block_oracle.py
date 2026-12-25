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


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_lean633_general_period_block_oracle.py | Approved | 2026-12-24
