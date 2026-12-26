"""Dual-interpreter tests for `ConductorFourierCocycleModel` (`SB #674` blueprint)."""

from __future__ import annotations

import ast
from fractions import Fraction
import math
from pathlib import Path
import unittest

from . import TOOLS_DIR
from collatz_cbr import (
    CANONICAL_FOUR_REGIME_SPECS,
    ConductorFourierCocycleModel,
    FIVE_REGIME_SPECS,
    FourRegimeVerifier,
    HAS_SYMPY,
    PadicTransferModel,
    RamBudgetSpec,
    cf_l2_factor,
    exact_h_sequence_float,
    five_regime_conductor_diagnostics,
    kp_entropy,
    ls_branching_factor,
    verify_conductor_fourier_cocycle,
    verify_ls_branching_identities_frac,
    verify_lte_p_term_cancellation,
)

_TOOLS_PATH = Path(TOOLS_DIR)

_CHECKED_FILES = (
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_conductor_cocycle_model.py",
    _TOOLS_PATH / "tests" / "test_disjoint_conductor_cocycle_model.py",
)


class TestDisjointConductorCocycleModel(unittest.TestCase):
    """Verify `SB #674` Fourier cocycle, LTE cancellation, `c_F` derivative, and AST hygiene."""

    def test_abc_contract_and_no_analyzer_suffix(self) -> None:
        model = ConductorFourierCocycleModel()
        self.assertIsInstance(model, PadicTransferModel)
        self.assertEqual(model.model_name, "conductor_fourier_cocycle")
        self.assertFalse(model.__class__.__name__.endswith("Analyzer"))

    def test_branching_factor_and_kp_entropy(self) -> None:
        self.assertAlmostEqual(cf_l2_factor(3, 0.5), 1.0, places=12)
        self.assertAlmostEqual(cf_l2_factor(3, 0.25), 1.8, places=12)
        self.assertAlmostEqual(cf_l2_factor(5, 0.5), 5.0 / 3.0, places=12)
        self.assertAlmostEqual(math.sqrt(cf_l2_factor(5, 2.0 ** (-0.65091864))), 1.0532, places=3)
        self.assertAlmostEqual(kp_entropy(3, 1.0), -0.2877, places=3)
        self.assertAlmostEqual(kp_entropy(3, 0.85), -0.4448, places=3)
        self.assertAlmostEqual(kp_entropy(5, 0.65091864), -0.1949, places=3)
        self.assertAlmostEqual(kp_entropy(3, 2.0), 0.3488, places=3)
        self.assertAlmostEqual(kp_entropy(5, 1.0), 0.2231, places=3)
        self.assertAlmostEqual(ls_branching_factor(3, 0.5, 2.0), cf_l2_factor(3, 0.5), places=12)
        self.assertTrue(bool(verify_ls_branching_identities_frac(3, Fraction(1, 2))["passed"]))
        self.assertTrue(bool(verify_ls_branching_identities_frac(5, Fraction(1, 4))["passed"]))

    def test_fourier_cocycle_and_lte_cancellation(self) -> None:
        seq = exact_h_sequence_float(3, 1.0, 2)
        mean_h2 = sum(seq[2].values(), 0.0) / float(len(seq[2]))
        self.assertAlmostEqual(mean_h2, 1.0, places=12)

        coc_p3 = verify_conductor_fourier_cocycle(3, 1.0, 1)
        coc_p5 = verify_conductor_fourier_cocycle(5, 1.0, 1)
        self.assertTrue(bool(coc_p3["passed"]))
        self.assertTrue(bool(coc_p5["passed"]))
        self.assertLessEqual(float(coc_p3["max_err"]), 1e-13)
        self.assertLessEqual(float(coc_p5["max_err"]), 1e-13)

        lte_p3 = verify_lte_p_term_cancellation(3, 1.0)
        lte_p5 = verify_lte_p_term_cancellation(5, 0.65091864)
        self.assertTrue(bool(lte_p3["passed"]))
        self.assertTrue(bool(lte_p5["passed"]))
        self.assertLessEqual(float(lte_p3["max_err"]), 1e-13)
        self.assertLessEqual(float(lte_p5["max_err"]), 1e-13)

        with self.assertRaises(MemoryError):
            verify_conductor_fourier_cocycle(3, 1.0, 10, ram_budget=RamBudgetSpec(max_ram_mb=0.001))

    def test_five_regime_diagnostics_and_four_regime_verifier(self) -> None:
        self.assertEqual(len(FIVE_REGIME_SPECS), 5)
        five = five_regime_conductor_diagnostics(max_m_p3=1, max_m_p5=1)
        self.assertTrue(bool(five["passed"]))
        self.assertTrue(bool(five["separated"]))
        self.assertFalse(bool(five["collatz_conjecture_closed"]))
        self.assertGreater(float(five["unfrozen_min_neg_kp"]), float(five["frozen_max_neg_kp"]))

        model = ConductorFourierCocycleModel()
        verdict = FourRegimeVerifier().verify_model(model, p3_level=4, p5_level=3)
        self.assertTrue(verdict.passed)
        self.assertTrue(verdict.separated)
        self.assertTrue(verdict.all_oracles_passed)
        self.assertFalse(verdict.collatz_conjecture_closed)
        self.assertEqual(verdict.results[0].discriminator_name, "neg_kp_entropy")

        res = model.evaluate_regime(CANONICAL_FOUR_REGIME_SPECS[0], level_m=2)
        self.assertTrue(res.passed_oracle)
        self.assertTrue(bool(res.symbolic["fd_deriv_ok"]))
        self.assertTrue(bool(res.symbolic["lte_numeric_ok"]))
        if HAS_SYMPY:
            self.assertTrue(bool(res.symbolic["lte_phase_sympy_ok"]))
            self.assertTrue(bool(res.symbolic["ls_deriv_eq_kp_sympy_ok"]))
            self.assertTrue(bool(res.symbolic["cf_l2_sympy_ok"]))

    def test_input_validation_errors(self) -> None:
        with self.assertRaises(ValueError):
            ls_branching_factor(2, 0.5, 2.0)
        with self.assertRaises(ValueError):
            ls_branching_factor(4, 0.5, 2.0)
        with self.assertRaises(ValueError):
            ls_branching_factor(3, 0.0, 2.0)
        with self.assertRaises(ValueError):
            ls_branching_factor(3, 1.0, 2.0)
        with self.assertRaises(ValueError):
            ls_branching_factor(3, 0.5, 0.0)
        with self.assertRaises(ValueError):
            ls_branching_factor(3, 0.5, -1.0)
        with self.assertRaises(ValueError):
            cf_l2_factor(2, 0.5)
        with self.assertRaises(ValueError):
            cf_l2_factor(3, 0.0)
        with self.assertRaises(ValueError):
            cf_l2_factor(3, 1.0)
        with self.assertRaises(ValueError):
            kp_entropy(2, 1.0)
        with self.assertRaises(ValueError):
            kp_entropy(3, 0.0)
        with self.assertRaises(ValueError):
            kp_entropy(3, -0.5)
        with self.assertRaises(ValueError):
            kp_entropy(3, math.inf)
        with self.assertRaises(ValueError):
            kp_entropy(3, math.nan)
        with self.assertRaises(ValueError):
            exact_h_sequence_float(3, 1.0, -1)
        with self.assertRaises(ValueError):
            verify_conductor_fourier_cocycle(3, 1.0, -1)
        with self.assertRaises(ValueError):
            verify_ls_branching_identities_frac(3, 0.5)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            verify_ls_branching_identities_frac(3, Fraction(0, 1))
        with self.assertRaises(ValueError):
            verify_ls_branching_identities_frac(3, Fraction(1, 1))
        with self.assertRaises(ValueError):
            verify_ls_branching_identities_frac(3, Fraction(-1, 2))

    def test_base_level_large_dft_skip_and_prime7(self) -> None:
        seq0 = exact_h_sequence_float(5, 1.0, 0)
        self.assertEqual(len(seq0), 1)
        self.assertEqual(seq0[0], {1: 1.0, 2: 1.0, 3: 1.0, 4: 1.0})

        coc_p3_m0 = verify_conductor_fourier_cocycle(3, 1.0, 0)
        self.assertTrue(bool(coc_p3_m0["passed"]))
        self.assertFalse(bool(coc_p3_m0["skipped_large_dft"]))
        self.assertEqual(coc_p3_m0["modulus"], 9)

        coc_p11_m0 = verify_conductor_fourier_cocycle(11, 1.0, 0)
        self.assertTrue(bool(coc_p11_m0["passed"]))
        self.assertFalse(bool(coc_p11_m0["skipped_large_dft"]))
        self.assertEqual(coc_p11_m0["modulus"], 121)
        self.assertLessEqual(float(coc_p11_m0["max_err"]), 1e-13)

        # For p = 7, ord_7(2) = 3 < phi(7) = 6 (2 is not a primitive root mod 7):
        # multi-orbit decomposition splits (Z/49Z)* into 2 orbits of length 21.
        coc_p7_m0 = verify_conductor_fourier_cocycle(7, 1.0, 0)
        self.assertEqual(coc_p7_m0["modulus"], 49)
        self.assertEqual(coc_p7_m0["orbit_order"], 21)
        self.assertEqual(coc_p7_m0["n_orbits"], 2)
        self.assertFalse(bool(coc_p7_m0["skipped_large_dft"]))
        self.assertLessEqual(float(coc_p7_m0["max_err"]), 1e-13)
        self.assertAlmostEqual(float(coc_p7_m0["mean_h_cur"]), 1.0, places=12)
        self.assertTrue(bool(coc_p7_m0["passed"]))

        coc_skip_p3 = verify_conductor_fourier_cocycle(
            3, 1.0, 4, ram_budget=RamBudgetSpec(max_ram_mb=512.0)
        )
        self.assertTrue(bool(coc_skip_p3["passed"]))
        self.assertTrue(bool(coc_skip_p3["skipped_large_dft"]))
        self.assertEqual(coc_skip_p3["modulus"], 729)
        self.assertEqual(float(coc_skip_p3["max_err"]), 0.0)

        coc_skip_p5 = verify_conductor_fourier_cocycle(
            5, 1.0, 2, ram_budget=RamBudgetSpec(max_ram_mb=512.0)
        )
        self.assertTrue(bool(coc_skip_p5["passed"]))
        self.assertTrue(bool(coc_skip_p5["skipped_large_dft"]))
        self.assertEqual(coc_skip_p5["modulus"], 625)

    def test_ls_limit_at_one_and_model_method_edge_cases(self) -> None:
        self.assertAlmostEqual(ls_branching_factor(3, 0.5, 1.0), 1.0, places=12)
        self.assertAlmostEqual(ls_branching_factor(5, 0.25, 1.0), 1.0, places=12)
        self.assertAlmostEqual(ls_branching_factor(3, 0.5, 3.0), 9.0 * 0.125 / 0.875, places=12)

        model = ConductorFourierCocycleModel()
        p3_a2 = FIVE_REGIME_SPECS[3]
        p5_a1 = FIVE_REGIME_SPECS[4]
        self.assertEqual(
            model.phase_discriminator_score(p3_a2, level_m=0),
            model.phase_discriminator_score(p3_a2, level_m=7),
        )
        self.assertLess(model.phase_discriminator_score(p3_a2, level_m=0)[1], 0.0)
        self.assertLess(model.phase_discriminator_score(p5_a1, level_m=0)[1], 0.0)

        oracle_lo = model.exact_fraction_oracle(p3_a2, level_m=-3)
        oracle_hi = model.exact_fraction_oracle(p3_a2, level_m=9)
        self.assertTrue(bool(oracle_lo["passed"]))
        self.assertTrue(bool(oracle_hi["passed"]))
        self.assertEqual(oracle_lo["cocycle_level_m"], 0)
        self.assertEqual(oracle_hi["cocycle_level_m"], 1)

        sym_frozen = model.symbolic_identities(p5_a1)
        self.assertTrue(bool(sym_frozen["passed"]))
        self.assertTrue(bool(sym_frozen["fd_deriv_ok"]))
        self.assertTrue(bool(sym_frozen["lte_numeric_ok"]))
        if HAS_SYMPY:
            self.assertTrue(bool(sym_frozen["lte_phase_sympy_ok"]))
            self.assertTrue(bool(sym_frozen["ls_deriv_eq_kp_sympy_ok"]))
            self.assertTrue(bool(sym_frozen["cf_l2_sympy_ok"]))

        five_m0 = five_regime_conductor_diagnostics(max_m_p3=0, max_m_p5=0)
        self.assertTrue(bool(five_m0["passed"]))
        self.assertTrue(bool(five_m0["separated"]))
        self.assertEqual(five_m0["regime_count"], 5)
        self.assertFalse(bool(five_m0["collatz_conjecture_closed"]))

        diag_ok = model.vectorised_diagnostics(p3_a2, level_m=0)
        self.assertTrue(bool(diag_ok["passed"]))
        self.assertTrue(bool(diag_ok["five_regime_separated"]))
        with self.assertRaises(MemoryError):
            model.vectorised_diagnostics(
                p3_a2, level_m=10, ram_budget=RamBudgetSpec(max_ram_mb=0.001)
            )

    def test_conductor_modules_ast_line_cap_and_apaf(self) -> None:
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)

        def _check_one(path: Path) -> None:
            src = path.read_text(encoding="utf-8")
            self.assertLess(len(src.splitlines()), 450, f"{path.name} >= 450 lines")
            self.assertNotIn("\u2014", src, f"Em dash found in {path.name}")
            self.assertIn(f"# APAF Bioinformatics | {path.name} | Approved |", src)
            tree = ast.parse(src, filename=str(path))
            nodes = tuple(ast.walk(tree))
            self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
            self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())
            self.assertEqual(
                tuple(filter(lambda n: isinstance(n, ast.Import) and any(map(lambda a: a.name == "mpmath", n.names)), nodes)),
                (),
            )
            self.assertEqual(
                tuple(filter(lambda n: isinstance(n, ast.ImportFrom) and n.module == "mpmath", nodes)),
                (),
            )

        tuple(map(_check_one, _CHECKED_FILES))


# APAF Bioinformatics | test_disjoint_conductor_cocycle_model.py | Approved | 2026-12-26
