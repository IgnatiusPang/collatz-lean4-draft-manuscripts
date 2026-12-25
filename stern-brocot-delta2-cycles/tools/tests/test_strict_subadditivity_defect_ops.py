"""Dual-interpreter zero-loop unit tests for `#654` strict subadditivity defect oracle & `N4`."""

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
    StrictSubadditivityDefectConfig,
    StrictSubadditivityDefectEngine,
)
from collatz_cbr.wall1_lab import disjoint_strict_subadditivity_defect_ops as mod  # noqa: E402


class TestStrictSubadditivityDefectOps(unittest.TestCase):
    def test_strict_subadditivity_ast_zero_loops_and_line_caps(self) -> None:
        mod_path = TOOLS_DIR / "collatz_cbr" / "wall1_lab" / "disjoint_strict_subadditivity_defect_ops.py"
        cli_path = TOOLS_DIR / "collatz_cbr" / "cli_lab_disjoint_sets_b.py"
        mod_text = mod_path.read_text(encoding="utf-8")
        cli_text = cli_path.read_text(encoding="utf-8")
        self.assertLess(len(mod_text.splitlines()), 650)
        self.assertLessEqual(len(cli_text.splitlines()), 180)
        self.assertIn("APAF Bioinformatics", mod_text.splitlines()[-1])
        self.assertEqual(mod.__all__, ["StrictSubadditivityDefectConfig", "StrictSubadditivityDefectEngine"])
        tree = ast.parse(mod_text)
        loops = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While)), ast.walk(tree)))
        self.assertEqual(len(loops), 0)
        multi_comp = tuple(filter(
            lambda n: isinstance(n, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)) and len(n.generators) > 1,
            ast.walk(tree),
        ))
        self.assertEqual(len(multi_comp), 0)
        peer_priv = tuple(filter(
            lambda n: isinstance(n, ast.ImportFrom) and (n.level == 1) and any(map(lambda a: a.name.startswith("_"), n.names)),
            ast.walk(tree),
        ))
        self.assertEqual(len(peer_priv), 0)

    def test_pure_python_two_map_recurrence_and_two_roots(self) -> None:
        err3 = mod.check_two_map_recurrence_pure(3, 2, 0.9, {1: 0.7, 2: 2.3})
        err5 = mod.check_two_map_recurrence_pure(5, 2, 1.0, {1: 0.5, 2: 1.2, 3: 2.4, 4: 0.8})
        self.assertLess(err3, 1e-13)
        self.assertLess(err5, 1e-13)

    @unittest.skipUnless(mod.HAS_NUMPY, "numpy not installed")
    def test_strict_subadditivity_numpy_audit_and_cli_json(self) -> None:
        cfg = StrictSubadditivityDefectConfig(
            p3_max_m=4, p5_max_m=3, p5_left_root_bs=(2, 3), p5_iters=300,
            n4_p3_max_m=5, n4_p5_max_m=3, n4_max_k=4,
        )
        res = StrictSubadditivityDefectEngine().run_full_audit(cfg)
        self.assertEqual(res["verdict"], "STRICT_SUBADDITIVITY_DEFECT_AUDIT_OK")
        self.assertTrue(bool(res["foil2_sign_flip_ok"]))
        self.assertFalse(bool(res["collatz_conjecture_closed"]))

        proc = subprocess.run(
            [sys.executable, str(TOOLS_DIR / "cbr.py"), "lab", "disjoint-strict-subadditivity-defect", "--p3-max-m", "4", "--p5-max-m", "3", "--n4-p3-max-m", "5", "--n4-p5-max-m", "3", "--p5-iters", "300", "--json"],
            capture_output=True, text=True, check=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "STRICT_SUBADDITIVITY_DEFECT_AUDIT_OK")
        self.assertFalse(bool(payload["collatz_conjecture_closed"]))

    @unittest.skipUnless(mod.HAS_NUMPY, "numpy not installed")
    def test_eigenmeasure_defect_e1_e3_and_cli_flag(self) -> None:
        cfg = StrictSubadditivityDefectConfig(
            e_bellman_iters=500, e_primal_iters=2500,
            e_p3_bs=(4, 5), e_p3_pairs=((0.90, 1.0),),
            e_p5_bs=(2, 3), e_p5_pairs=((0.90, 1.0),),
            e2_cases=((3, 4, 0.90, 1.0), (5, 2, 0.90, 1.0)),
        )
        eig = StrictSubadditivityDefectEngine().run_eigenmeasure_audit(cfg)
        self.assertTrue(bool(eig["g_e1_ok"]))
        self.assertLess(float(eig["max_id_residual"]), 1e-11)
        self.assertLess(float(eig["max_eig_residual"]), 1e-10)

    def test_haar_log_ratio_conservation_656_oracle(self) -> None:
        two_roots = list(map(mod._two_root_entry, (3, 5, 11, 13)))
        res = mod._haar_log_ratio_conservation_656_audit(two_roots)
        self.assertTrue(bool(res["all_ok"]))
        self.assertTrue(bool(res["haar_ok"]))
        self.assertTrue(bool(res["kink_ok"]))
        self.assertTrue(bool(res["sign_flip_ok"]))
        self.assertTrue(bool(res["foil2_81_ok"]))
        self.assertTrue(bool(res["int_bracket_ok"]))

    def test_general_weight_log_ratio_657_oracle(self) -> None:
        two_roots = list(map(mod._two_root_entry, (3, 5, 11, 13)))
        res = mod._general_weight_log_ratio_657_audit(two_roots)
        self.assertTrue(bool(res["all_ok"]))
        self.assertTrue(bool(res["master_ok"]))
        self.assertTrue(bool(res["bellman_ok"]))
        self.assertTrue(bool(res["pi1_ok"]))


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_strict_subadditivity_defect_ops.py | Approved | 2026-12-25