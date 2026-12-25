"""Dual-interpreter unit tests for Wall 3 Track 1 linear-Kirchhoff floor microscope."""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import unittest

TOOLS_DIR = Path(__file__).resolve().parents[1]
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr.wall1_lab import (  # noqa: E402
    LinearKirchhoffFloorConfig,
    LinearKirchhoffFloorEngine,
)
from collatz_cbr.wall1_lab import disjoint_linear_kirchhoff_floor_ops as mod  # noqa: E402


class TestLinearKirchhoffFloorOps(unittest.TestCase):
    def test_linear_kirchhoff_floor_ast_zero_loops_and_line_caps(self) -> None:
        mod_path = (
            TOOLS_DIR / "collatz_cbr" / "wall1_lab" / "disjoint_linear_kirchhoff_floor_ops.py"
        )
        cli_path = TOOLS_DIR / "collatz_cbr" / "cli_lab_disjoint_sets_b.py"
        mod_text = mod_path.read_text(encoding="utf-8")
        cli_text = cli_path.read_text(encoding="utf-8")
        self.assertLess(len(mod_text.splitlines()), 650)
        self.assertLessEqual(len(cli_text.splitlines()), 180)
        self.assertIn("APAF Bioinformatics", mod_text.splitlines()[-1])
        self.assertEqual(
            mod.__all__,
            ["LinearKirchhoffFloorConfig", "LinearKirchhoffFloorEngine"],
        )
        tree = ast.parse(mod_text)
        loops = tuple(
            filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While)), ast.walk(tree))
        )
        self.assertEqual(len(loops), 0)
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

    def test_exact_m1_oracle_and_exact_mean_one(self) -> None:
        eng = LinearKirchhoffFloorEngine()
        m1 = eng.exact_density_frac(3, 1)
        expected = {
            1: Fraction(20, 21),
            2: Fraction(40, 21),
            4: Fraction(17, 21),
            5: Fraction(10, 21),
            7: Fraction(5, 21),
            8: Fraction(34, 21),
        }
        self.assertEqual(m1, expected)
        self.assertEqual(min(m1.values()), Fraction(5, 21))
        self.assertEqual(min(m1.items(), key=lambda kv: kv[1])[0], 7)

        def _check_mean(pair: tuple) -> None:
            p, m = pair
            d = eng.exact_density_frac(p, m)
            self.assertEqual(sum(d.values(), Fraction(0)), Fraction(len(d)))

        _ = tuple(map(_check_mean, ((3, 1), (3, 2), (3, 3), (3, 4), (5, 1), (5, 2))))

    @unittest.skipUnless(mod.HAS_NUMPY, "numpy not installed")
    def test_numpy_vs_fraction_and_small_audit_cli(self) -> None:
        eng = LinearKirchhoffFloorEngine()
        l0 = eng.run_l0_oracle(96)
        self.assertTrue(bool(l0["l0_ok"]))
        self.assertLess(float(l0["max_abs_diff_vs_frac"]), 1e-12)
        self.assertLess(float(l0["max_mean_err_alpha_09"]), 1e-10)

        cfg = LinearKirchhoffFloorConfig(
            p3_max_m=6, p5_max_m=3, alphas=(0.9, 1.0), j_max=96, rational_height=12
        )
        res = eng.run_full_audit(cfg)
        self.assertEqual(res["verdict"], "LINEAR_KIRCHHOFF_FLOOR_AUDIT_OK")
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        self.assertIn("l1_alpha_grid", res)
        self.assertIn("l2_kill_stats", res)
        self.assertIn("l3_thread_scan", res)

        proc = subprocess.run(
            [
                sys.executable,
                str(TOOLS_DIR / "cbr.py"),
                "lab",
                "disjoint-linear-kirchhoff-floor",
                "--p3-max-m",
                "5",
                "--p5-max-m",
                "3",
                "--alphas",
                "0.9,1.0",
                "--json",
            ],
            capture_output=True,
            text=True,
            check=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "LINEAR_KIRCHHOFF_FLOOR_AUDIT_OK")
        self.assertFalse(bool(payload["collatz_conjecture_closed"]))

    def test_kakutani_bellman_spread_660_audit_exact(self) -> None:
        mod_path = (
            TOOLS_DIR / "collatz_cbr" / "wall1_lab" / "disjoint_linear_kirchhoff_floor_ops.py"
        )
        text = mod_path.read_text(encoding="utf-8")
        self.assertLess(len(text.splitlines()), 650)
        tree = ast.parse(text)
        loops = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While)), ast.walk(tree)))
        self.assertEqual(len(loops), 0)
        if not mod.HAS_NUMPY:
            res = mod.run_kakutani_bellman_spread_660_audit()
            self.assertTrue(bool(res["fixed_point_ok"]))
            self.assertTrue(bool(res["frac_kakutani_ok"]))
            self.assertFalse(bool(res["collatz_conjecture_closed"]))
            return
        res = mod.run_kakutani_bellman_spread_660_audit(cases=((3, 4, 1.0), (5, 3, 1.0)), iters=2000)
        self.assertTrue(bool(res["fixed_point_ok"]))
        self.assertTrue(bool(res["frac_kakutani_ok"]))
        self.assertTrue(bool(res["all_ok"]))
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        r3, r5 = res["rows"][0], res["rows"][1]
        self.assertGreaterEqual(float(r3["v_ystar_div_min"]), float(r3["lb_v"]) - 1e-6)
        self.assertGreaterEqual(float(r5["v_ystar_div_min"]), float(r5["lb_v"]) - 1e-6)
        self.assertLess(float(r3["log_vh_rate"]), float(r5["log_vh_rate"]) - 0.5)

    def test_doob_quotient_step_ratio_661_audit_exact(self) -> None:
        mod_path = (
            TOOLS_DIR / "collatz_cbr" / "wall1_lab" / "disjoint_linear_kirchhoff_floor_ops.py"
        )
        text = mod_path.read_text(encoding="utf-8")
        self.assertLess(len(text.splitlines()), 650)
        tree = ast.parse(text)
        loops = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While)), ast.walk(tree)))
        self.assertEqual(len(loops), 0)
        if not mod.HAS_NUMPY:
            res = mod.run_doob_quotient_step_ratio_661_audit()
            self.assertTrue(bool(res["frac_mono_ok"]))
            self.assertTrue(bool(res["all_ok"]))
            self.assertFalse(bool(res["collatz_conjecture_closed"]))
            return
        res = mod.run_doob_quotient_step_ratio_661_audit(cases=((3, 4, 1.0), (5, 4, 1.0)), iters=2000)
        self.assertTrue(bool(res["frac_mono_ok"]))
        self.assertTrue(bool(res["all_ok"]))
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        r3, r5 = res["rows"][0], res["rows"][1]
        self.assertLess(float(r3["doob_err"]), 1e-10)
        self.assertLess(float(r5["doob_err"]), 1e-10)
        self.assertLess(float(r3["q_spr"]), 3.0)
        self.assertLess(float(r5["max_fmin_gamma"]), 0.85)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_linear_kirchhoff_floor_ops.py | Approved | 2026-12-25
