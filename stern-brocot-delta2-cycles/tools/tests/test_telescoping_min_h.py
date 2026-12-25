"""Dual-interpreter unit tests for `disjoint_telescoping_min_h_ops` (zero-loop, exact Fraction)."""

from __future__ import annotations

import ast
import contextlib
import io
import json
from pathlib import Path
import unittest

from collatz_cbr import cli as cbr_cli
from collatz_cbr.wall1_lab import HAS_NUMPY, TelescopingSyracuseMinHEngine


class TestTelescopingMinH(unittest.TestCase):
    """Tests exact telescoping identity, average conservation, monotonicity, and zero-loop AST."""

    def test_ast_zero_imperative_loops_and_apaf_footer(self) -> None:
        mod_path = (
            Path(__file__).resolve().parent.parent
            / "collatz_cbr"
            / "wall1_lab"
            / "disjoint_telescoping_min_h_ops.py"
        )
        src = mod_path.read_text(encoding="utf-8")
        self.assertIn("<!-- APAF Bioinformatics |" if False else "APAF Bioinformatics |", src)
        tree = ast.parse(src)
        bad_nodes = tuple(
            filter(
                lambda node: isinstance(node, (ast.For, ast.While, ast.AsyncFor))
                or (isinstance(node, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)) and len(node.generators) > 1),
                ast.walk(tree),
            )
        )
        self.assertEqual(len(bad_nodes), 0, f"Found imperative loops/multi-clause comps: {bad_nodes}")

    def test_exact_fraction_telescoping_and_avg_conservation(self) -> None:
        eng = TelescopingSyracuseMinHEngine()
        res = eng.run_exact_fraction_checks()
        self.assertTrue(bool(res["all_exact_ok"]))
        rows = res["rows"]
        self.assertEqual(len(rows), 5)  # type: ignore[arg-type]
        self.assertTrue(all(map(lambda r: r["exact_max_telescoping_err"] == "0", rows)))  # type: ignore[arg-type]
        self.assertTrue(all(map(lambda r: r["exact_avg_conservation_err"] == "0", rows)))  # type: ignore[arg-type]

    def test_numpy_scaling_excision_and_cli(self) -> None:
        if not HAS_NUMPY:
            return
        eng = TelescopingSyracuseMinHEngine()
        sw = eng.run_min_h_scaling_sweep(prime_p=3, c_offset=1, s_exp=1.0, max_m=5)
        rows = sw["rows"]
        self.assertAlmostEqual(float(rows[-1]["h_mean"]), 1.0, places=6)  # type: ignore[index]
        exc = eng.run_spike_excision_sweep(max_m=5, run_caps_b=(2, 3), op_caps_c=(2.0, 4.0))
        self.assertTrue(bool(exc["all_mono_ok"]))
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cbr_cli.main(("lab", "disjoint-telescoping-min-h", "--max-m", "5", "--json"))
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertTrue(bool(payload["exact_checks"]["all_exact_ok"]))
        self.assertTrue(bool(payload["odd_c_min_h_invariance_ok"]))
        self.assertFalse(bool(payload["collatz_conjecture_closed"]))

    def test_laplace_negative_moment_q1_audit(self) -> None:
        eng = TelescopingSyracuseMinHEngine()
        res = eng.run_laplace_negative_moment_q1_audit(
            regimes=(
                ("p3_a1", 3, 1.0, 5),
                ("p5_twin", 5, 0.65091864, 3),
                ("p3_a2", 3, 2.0, 5),
                ("p5_a1", 5, 1.0, 3),
            )
        )
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        regs = res["regimes"]
        self.assertEqual(len(regs), 4)  # type: ignore[arg-type]
        if HAS_NUMPY:
            p3_r = regs[0]  # type: ignore[index]
            self.assertGreater(float(p3_r["beta_lap"]), 0.2)
            self.assertGreater(len(p3_r["m1b_deep_cylinders"]), 0)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_telescoping_min_h.py | Approved | 2026-12-24
