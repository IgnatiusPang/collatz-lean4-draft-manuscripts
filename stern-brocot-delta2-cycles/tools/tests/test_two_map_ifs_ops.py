"""Dual-interpreter tests for `disjoint_two_map_ifs_ops.py` (#647)."""

from __future__ import annotations

import ast
from pathlib import Path
import sys
import unittest

TOOLS_DIR = Path(__file__).resolve().parent.parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr.wall1_lab.disjoint_two_map_ifs_ops import (  # noqa: E402
    HAS_NUMPY,
    TwoMapCollatzIFSAnalyzer,
    TwoMapIFSConfig,
)

SRC_PATH = TOOLS_DIR / "collatz_cbr" / "wall1_lab" / "disjoint_two_map_ifs_ops.py"


class TestTwoMapIFSOps(unittest.TestCase):
    def test_ast_zero_loops_and_line_cap(self) -> None:
        text = SRC_PATH.read_text(encoding="utf-8")
        self.assertLess(len(text.splitlines()), 650)
        self.assertIn("APAF Bioinformatics | disjoint_two_map_ifs_ops.py | Approved", text)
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

    def test_exact_bijection_word_and_prime_iff_oracle(self) -> None:
        ora = TwoMapCollatzIFSAnalyzer().verify_bijection_and_word_oracle()
        self.assertTrue(ora["all_bijection_ok"])
        self.assertTrue(ora["all_word_ok"])
        self.assertTrue(ora["all_prime_iff_ok"])

    def test_lp_free_sweep_small(self) -> None:
        res = TwoMapCollatzIFSAnalyzer().run_lp_free_iter_sweep(max_n=5)
        sweeps = res["sweeps"]
        self.assertEqual(len(sweeps), 5)
        s081 = sweeps[0]
        self.assertEqual(s081["alpha"], 0.81)
        self.assertEqual(len(s081["rows"]), 5)

    def test_full_audit_numpy_or_stdlib(self) -> None:
        cfg = TwoMapIFSConfig(
            max_word_n=4,
            bellman_p3_max_b=3,
            bellman_p5_max_b=2,
            bellman_iters=80,
            char_p3_b=3,
            char_p5_b=2,
        )
        res = TwoMapCollatzIFSAnalyzer().run_full_audit(cfg)
        self.assertEqual(res["verdict"], "TWO_MAP_IFS_AUDIT_OK")
        self.assertFalse(res["collatz_conjecture_closed"])
        if HAS_NUMPY:
            self.assertIsNotNone(res["dirichlet_char_p3_s1"])
            self.assertIsNotNone(res["dirichlet_char_p5_s1"])
            self.assertAlmostEqual(float(res["dirichlet_char_p3_s1"]["sigma_sum"]), 1.0, places=9)
            self.assertAlmostEqual(float(res["dirichlet_char_p5_s1"]["sigma_sum"]), 1.0, places=9)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_two_map_ifs_ops.py | Approved | 2026-12-24
