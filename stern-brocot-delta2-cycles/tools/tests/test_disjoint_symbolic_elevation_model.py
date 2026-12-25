"""Dual-interpreter tests for `Rank1OdometerElevationModel` (`W3-C1`, `W3-C2a`, `W3-B1`, `W3-A3`)."""

from __future__ import annotations

import ast
from pathlib import Path
import unittest

from . import TOOLS_DIR
from collatz_cbr import (
    CANONICAL_FOUR_REGIME_SPECS,
    FourRegimeVerifier,
    HAS_SYMPY,
    PadicTransferModel,
    RamBudgetSpec,
    Rank1OdometerElevationModel,
    apply_scalar_transfer_np,
    kahane_peyriere_f,
    negative_intercept_tau_gaps,
    pure_jensen_nogo_oracle_frac,
    rank1_odometer_pullback_check_np,
    solve_s_kp_exponent,
    weighted_amgm_sharp_prefactor,
)
from collatz_cbr.wall1_lab.disjoint_odometer_ifs_models import fft_cyclic_resolvent_np
from collatz_cbr.wall1_lab.disjoint_q1_primitives import HAS_NUMPY

if HAS_NUMPY:
    import numpy as np

_TOOLS_PATH = Path(TOOLS_DIR)

_CHECKED_FILES = (
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_symbolic_elevation_model.py",
    _TOOLS_PATH / "tests" / "test_disjoint_symbolic_elevation_model.py",
)


class TestDisjointSymbolicElevationModel(unittest.TestCase):
    """Verify ABC contract, RAM guards, exact/SymPy/NumPy layers, phase separation, and AST hygiene."""

    def test_elevation_abc_contract_and_no_analyzer(self) -> None:
        model = Rank1OdometerElevationModel()
        self.assertIsInstance(model, PadicTransferModel)
        self.assertEqual(model.model_name, "rank1_odometer_elevation")
        self.assertFalse(model.__class__.__name__.endswith("Analyzer"))

    def test_elevation_ram_budget_guard(self) -> None:
        tight = RamBudgetSpec(max_ram_mb=1.0)
        p3_a1 = CANONICAL_FOUR_REGIME_SPECS[0]
        with self.assertRaises(MemoryError):
            rank1_odometer_pullback_check_np(p3_a1, level_m=14, ram_budget=tight)

    def test_elevation_kp_roots_duality_and_helpers(self) -> None:
        self.assertAlmostEqual(kahane_peyriere_f(3, 1.0, 2.0), 0.0, places=12)
        self.assertAlmostEqual(kahane_peyriere_f(3, 2.0, 0.5), 0.0, places=12)
        self.assertAlmostEqual(solve_s_kp_exponent(3, 1.0), 2.0, places=8)
        self.assertAlmostEqual(solve_s_kp_exponent(3, 2.0), 0.5, places=8)
        skp_p5_twin = solve_s_kp_exponent(5, 0.65091864)
        skp_p5_a1 = solve_s_kp_exponent(5, 1.0)
        self.assertAlmostEqual(skp_p5_twin, 1.5362903109, places=6)
        self.assertAlmostEqual(skp_p5_a1, 0.6509186399, places=6)
        self.assertAlmostEqual(skp_p5_twin * skp_p5_a1, 1.0, places=6)
        with self.assertRaises(ValueError):
            solve_s_kp_exponent(3, 0.1)

        tau = negative_intercept_tau_gaps(3, 0.5, 0.75, 0.25)
        self.assertAlmostEqual(tau["additive_gap"], tau["expected_additive_gap"], places=12)
        self.assertAlmostEqual(tau["scaling_gap"], tau["expected_scaling_gap"], places=12)
        self.assertLess(tau["additive_gap"], 0.0)
        self.assertLess(tau["scaling_gap"], 0.0)
        self.assertAlmostEqual(weighted_amgm_sharp_prefactor(0.5, 0.5), 0.5, places=12)
        with self.assertRaises(ValueError):
            weighted_amgm_sharp_prefactor(0.0, 0.5)

    def test_elevation_exact_fraction_oracles_and_jensen_nogo(self) -> None:
        model = Rank1OdometerElevationModel()
        p3_a1, p5_twin, p3_a2, p5_a1 = CANONICAL_FOUR_REGIME_SPECS

        o_p3_a1 = model.exact_fraction_oracle(p3_a1, level_m=2)
        self.assertTrue(bool(o_p3_a1["passed"]))
        self.assertEqual(o_p3_a1["rank1_residual"], "0")
        self.assertEqual(o_p3_a1["moment_q1_residual"], "0")
        self.assertTrue(bool(o_p3_a1["d0_to_1_ok"]))
        self.assertTrue(bool(o_p3_a1["top_digit_shear_ok"]))
        self.assertTrue(bool(o_p3_a1["jensen_r1_ok"]))

        o_p3_a2 = model.exact_fraction_oracle(p3_a2, level_m=2)
        self.assertTrue(bool(o_p3_a2["passed"]))
        self.assertEqual(o_p3_a2["rank1_residual"], "0")
        self.assertEqual(o_p3_a2["moment_q1_residual"], "0")

        o_p5_a1 = model.exact_fraction_oracle(p5_a1, level_m=2)
        self.assertTrue(bool(o_p5_a1["passed"]))
        self.assertEqual(o_p5_a1["rank1_residual"], "0")
        self.assertEqual(o_p5_a1["moment_q1_residual"], "0")

        o_p5_tw = model.exact_fraction_oracle(p5_twin, level_m=2)
        self.assertTrue(bool(o_p5_tw["passed"]))
        self.assertTrue(bool(o_p5_tw["s_kp_phase_ok"]))

        j_r2 = pure_jensen_nogo_oracle_frac(p3_a1, r_steps=2, q_int=1, m_in=1)
        self.assertTrue(bool(j_r2["passed"]))
        self.assertEqual(j_r2["col_marginal_residual"], "0")
        self.assertEqual(j_r2["row_sum_residual"], "0")
        self.assertEqual(j_r2["ew_minus_mrq"], "0")
        self.assertTrue(bool(j_r2["strictly_gt_1"]))

    def test_elevation_four_regime_verifier_and_sympy_numpy(self) -> None:
        model = Rank1OdometerElevationModel()
        verdict = FourRegimeVerifier().verify_model(model, p3_level=4, p5_level=3)
        self.assertTrue(verdict.passed)
        self.assertTrue(verdict.separated)
        self.assertTrue(verdict.all_oracles_passed)
        self.assertFalse(verdict.collatz_conjecture_closed)
        self.assertGreater(verdict.unfrozen_min, 1.0)
        self.assertLess(verdict.frozen_max, 1.0)

        if HAS_SYMPY:
            sym = verdict.results[0].symbolic
            self.assertTrue(bool(sym["kp_duality_ok"]))
            self.assertTrue(bool(sym["kp_strictly_convex_ok"]))
            self.assertTrue(bool(sym["kp_d1_at_1_ok"]))
            self.assertTrue(bool(sym["kp_root_p3_a1_eq_2"]))
            self.assertTrue(bool(sym["kp_root_p3_a2_eq_half"]))
            self.assertTrue(bool(sym["kp_lam5_equiv_ok"]))
            self.assertTrue(bool(sym["garnett_jones_ok"]))
            self.assertTrue(bool(sym["tau_gaps_sympy_ok"]))
            self.assertTrue(bool(sym["amgm_tight_sympy_ok"]))
            self.assertTrue(bool(sym["jensen_d2_sympy_ok"]))

        if HAS_NUMPY:
            p3_a1 = CANONICAL_FOUR_REGIME_SPECS[0]
            f1 = fft_cyclic_resolvent_np(np.where((np.arange(3) % 3) != 0, 1.0, 0.0), p3_a1.q_odometer_float())
            f2 = apply_scalar_transfer_np(3, 1.0, 1, f1)
            self.assertEqual(f2.shape, (9,))
            self.assertAlmostEqual(float(np.mean(f2)), float(np.mean(f1)), places=12)

            chk = rank1_odometer_pullback_check_np(p3_a1, level_m=5)
            self.assertTrue(bool(chk["passed"]))
            self.assertLess(float(chk["rank1_max_err"]), 1e-12)
            self.assertLess(float(chk["moment_q1_rel_err"]), 1e-12)

    def test_elevation_modules_ast_line_cap_and_apaf(self) -> None:
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)

        def _check_one(path: Path) -> None:
            src = path.read_text(encoding="utf-8")
            self.assertLess(len(src.splitlines()), 550, f"{path.name} >= 550 lines")
            self.assertNotIn("\u2014", src, f"Em dash found in {path.name}")
            self.assertIn(f"# APAF Bioinformatics | {path.name} | Approved |", src)
            tree = ast.parse(src, filename=str(path))
            nodes = tuple(ast.walk(tree))
            self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
            self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())
            self.assertEqual(
                tuple(filter(lambda n: isinstance(n, ast.keyword) and n.arg == "slots", nodes)),
                (),
            )
            self.assertEqual(
                tuple(filter(lambda n: isinstance(n, ast.Attribute) and n.attr == "bit_count", nodes)),
                (),
            )

        tuple(map(_check_one, _CHECKED_FILES))


# APAF Bioinformatics | test_disjoint_symbolic_elevation_model.py | Approved | 2026-12-26
