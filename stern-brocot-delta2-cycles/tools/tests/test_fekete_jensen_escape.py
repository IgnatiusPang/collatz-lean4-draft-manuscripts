"""Unit tests for `FeketeJensenEscapeEngine` (Lean `#638` exact oracle & `Q_B` escape probe)."""

from __future__ import annotations

from pathlib import Path
import ast
import unittest

from collatz_cbr.wall1_lab import FeketeJensenEscapeEngine, HAS_NUMPY
from collatz_cbr.wall1_lab import disjoint_fekete_jensen_escape_ops as fekete_mod


class TestFeketeJensenEscape(unittest.TestCase):
    """Fast zero-loop checks for exact `#638` oracle and `Q_B` escape metrics."""

    def test_exact_parity_oracle_all_ok(self) -> None:
        eng = FeketeJensenEscapeEngine()
        res = eng.run_audit(max_b=2, s_grid=(1.0,), run_beam=False)
        oracle = res["exact_oracle"]
        self.assertTrue(oracle["odd_c_p3_ok"])
        self.assertTrue(oracle["odd_c_p5_ok"])
        self.assertTrue(oracle["supermult_ok"])
        self.assertTrue(oracle["p7_dead_zero_ok"])
        self.assertTrue(oracle["martingale_ok"])
        self.assertEqual(oracle["martingale_err_s1"], "0")
        self.assertEqual(oracle["martingale_err_s2"], "0")
        self.assertTrue(oracle["all_exact_ok"])

    def test_jensen_and_q_escape_bounds_when_numpy(self) -> None:
        if not HAS_NUMPY:
            self.skipTest("NumPy unavailable in this interpreter.")
        eng = FeketeJensenEscapeEngine()
        res = eng.run_audit(max_b=3, s_grid=(0.85, 1.0), run_beam=False)
        self.assertTrue(res["has_numpy"])
        self.assertEqual(len(res["q_escape_sweep"]), 2)
        row_s1 = res["q_escape_sweep"][1]["rows"][1]  # B = 2
        self.assertLessEqual(row_s1["exp_psi_over_b"], row_s1["c_theta_lbs"]["th_1.00"] + 1e-6)
        self.assertLessEqual(row_s1["q_stats"]["q_mass_err"], 1e-4)

    def test_beam_search_smoke_when_numpy(self) -> None:
        if not HAS_NUMPY:
            self.skipTest("NumPy unavailable in this interpreter.")
        eng = FeketeJensenEscapeEngine()
        res = eng.run_audit(max_b=2, s_grid=(1.0,), run_beam=True)
        beam = res["beam_search"]
        self.assertGreaterEqual(len(beam["beam_history"]), 4)
        self.assertGreater(beam["beam_history"][-1]["h_beam_min"], 0.0)

    def test_martingale_quotient_l2_energy_662_audit_exact(self) -> None:
        mod_path = Path(fekete_mod.__file__).resolve()
        text = mod_path.read_text(encoding="utf-8")
        self.assertLess(len(text.splitlines()), 650)
        tree = ast.parse(text)
        loops = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While)), ast.walk(tree)))
        self.assertEqual(len(loops), 0)
        if not HAS_NUMPY:
            res = fekete_mod.run_martingale_quotient_l2_energy_662_audit()
            self.assertTrue(bool(res["frac_ok"]))
            self.assertTrue(bool(res["all_ok"]))
            self.assertFalse(bool(res["collatz_conjecture_closed"]))
            return
        res = fekete_mod.run_martingale_quotient_l2_energy_662_audit(cases=((3, 4, 1.0), (5, 4, 1.0)), iters=1800)
        self.assertTrue(bool(res["frac_ok"]))
        self.assertTrue(bool(res["all_ok"]))
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        r3, r5 = res["rows"][0], res["rows"][1]
        self.assertLess(float(r3["max_fmin"]), 1.0)
        self.assertLess(float(r5["max_fmin"]), 0.70)
        self.assertLess(float(r3["doob_err"]), 1e-10)
        self.assertLess(float(r5["doob_err"]), 1e-10)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_fekete_jensen_escape.py | Approved | 2026-12-24
