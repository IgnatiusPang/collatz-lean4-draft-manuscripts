"""Dual-interpreter tests for `#651` convolution, Dirichlet envelope, & conductor-shift lab."""

from __future__ import annotations

import ast
import json
from pathlib import Path
import subprocess
import sys
import unittest

TOOLS_DIR = Path(__file__).resolve().parents[1]
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr.wall1_lab import (  # noqa: E402
    ConvolutionConductorAnalyzer,
    ConvolutionConductorConfig,
    ConvolutionConductorEngine,
)
from collatz_cbr.wall1_lab import disjoint_convolution_conductor_ops as mod  # noqa: E402


class TestConvolutionConductorOps(unittest.TestCase):
    def test_convolution_conductor_ast_zero_loops_and_line_caps(self) -> None:
        src_path = (
            TOOLS_DIR / "collatz_cbr" / "wall1_lab" / "disjoint_convolution_conductor_ops.py"
        )
        text = src_path.read_text(encoding="utf-8")
        self.assertLess(len(text.splitlines()), 650)
        self.assertIn("APAF Bioinformatics", text.splitlines()[-1])
        tree = ast.parse(text)
        forbidden = tuple(
            filter(
                lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While)),
                ast.walk(tree),
            )
        )
        self.assertEqual(len(forbidden), 0)
        multi_comp = tuple(
            filter(
                lambda n: isinstance(n, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp))
                and len(n.generators) > 1,
                ast.walk(tree),
            )
        )
        self.assertEqual(len(multi_comp), 0)
        peer_priv = tuple(
            filter(
                lambda n: isinstance(n, ast.ImportFrom)
                and (n.level == 1)
                and any(map(lambda a: a.name.startswith("_"), n.names)),
                ast.walk(tree),
            )
        )
        self.assertEqual(len(peer_priv), 0)

    def test_convolution_conductor_exact_oracle_and_alias(self) -> None:
        self.assertTrue(issubclass(ConvolutionConductorAnalyzer, ConvolutionConductorEngine))
        eng = ConvolutionConductorEngine()
        oracle = eng.verify_exact_651_fraction_oracle()
        self.assertTrue(oracle["all_ok"])
        self.assertTrue(oracle["p3_a1_sandwich_ok"])
        self.assertTrue(all(map(lambda r: bool(r["all_ok"]), oracle["conductor_matrix_checks"])))

    @unittest.skipUnless(mod.HAS_NUMPY, "numpy not installed")
    def test_convolution_conductor_np_and_cli_json(self) -> None:
        cfg = ConvolutionConductorConfig(
            p3_max_b=4, p5_max_b=3, bellman_iters=220, primal_iters=900
        )
        res = ConvolutionConductorEngine().run_full_audit(cfg)
        self.assertEqual(res["verdict"], "CONVOLUTION_CONDUCTOR_651_AUDIT_OK")
        self.assertLess(float(res["max_conv_err_all"]), 1e-11)
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        proc = subprocess.run(
            [
                sys.executable,
                str(TOOLS_DIR / "cbr.py"),
                "lab",
                "disjoint-convolution-conductor-rigidity",
                "--p3-max-b",
                "4",
                "--p5-max-b",
                "2",
                "--bellman-iters",
                "220",
                "--primal-iters",
                "900",
                "--json",
            ],
            capture_output=True,
            text=True,
            check=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "CONVOLUTION_CONDUCTOR_651_AUDIT_OK")


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_convolution_conductor_ops.py | Approved | 2026-12-24
