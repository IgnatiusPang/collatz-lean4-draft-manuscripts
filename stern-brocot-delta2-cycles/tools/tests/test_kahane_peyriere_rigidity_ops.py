"""Dual-interpreter tests for `#650` Kahane-Peyriere, KL/JS rigidity, and `D1` probe."""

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
    HAS_NUMPY as _LAB_NP,
    KahanePeyriereRigidityAnalyzer,
    KahanePeyriereRigidityConfig,
    KahanePeyriereRigidityEngine,
)
from collatz_cbr.wall1_lab import disjoint_kahane_peyriere_rigidity_ops as mod  # noqa: E402


class TestKahanePeyriereRigidityOps(unittest.TestCase):
    def test_kp_rigidity_ast_zero_loops_and_line_caps(self) -> None:
        src_path = TOOLS_DIR / "collatz_cbr" / "wall1_lab" / "disjoint_kahane_peyriere_rigidity_ops.py"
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

    def test_kp_rigidity_exact_oracle_and_alias(self) -> None:
        self.assertTrue(issubclass(KahanePeyriereRigidityAnalyzer, KahanePeyriereRigidityEngine))
        eng = KahanePeyriereRigidityEngine()
        oracle = eng.verify_exact_650_oracle()
        self.assertTrue(oracle["all_ok"])
        self.assertTrue(oracle["p3_cutoff_exact_ok"])
        self.assertTrue(oracle["haar_exact_ok"])
        self.assertLess(float(oracle["lam3_32_sq_ub"]), 1.0)
        self.assertTrue(all(map(lambda r: bool(r["covers_100pct"]), oracle["cover4_z9_checks"])))
        self.assertTrue(all(map(lambda r: bool(r["tv_mono_ok"]), oracle["hk_and_tv_mono_checks"])))

    @unittest.skipUnless(mod.HAS_NUMPY, "numpy not installed")
    def test_kp_rigidity_kl_js_and_cli_json(self) -> None:
        cfg = KahanePeyriereRigidityConfig(p3_max_b=4, p5_max_b=3, bellman_iters=220, primal_iters=900)
        res = KahanePeyriereRigidityEngine().run_full_audit(cfg)
        self.assertEqual(res["verdict"], "KAHANE_PEYRIERE_RIGIDITY_650_AUDIT_OK")
        self.assertLess(float(res["max_kl_js_err_all"]), 1e-11)
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        proc = subprocess.run(
            [
                sys.executable,
                str(TOOLS_DIR / "cbr.py"),
                "lab",
                "disjoint-kahane-peyriere-rigidity",
                "--p3-max-b",
                "3",
                "--p5-max-b",
                "2",
                "--bellman-iters",
                "160",
                "--primal-iters",
                "600",
                "--json",
            ],
            capture_output=True,
            text=True,
            check=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "KAHANE_PEYRIERE_RIGIDITY_650_AUDIT_OK")


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_kahane_peyriere_rigidity_ops.py | Approved | 2026-12-24
