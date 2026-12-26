"""Dual-interpreter tests for `TropicalDoubleShiftSymbolicModel` (`SB #672`/`#673`)."""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import unittest

from . import TOOLS_DIR
from collatz_cbr import (
    CANONICAL_FOUR_REGIME_SPECS,
    FourRegimeVerifier,
    HAS_SYMPY,
    PadicTransferModel,
    RamBudgetSpec,
    TropicalDoubleShiftSymbolicModel,
    active_subgroup_mod_p,
    doob_poisson_variance_np,
    doubling_distance_to_s0,
    exact_finite_alpha_double_shift_frac,
    is_non_wieferich_prime,
    lift_digit_bijection,
    prime_radical,
    s0_core_residues,
    verify_karp_tropical_cert_frac,
    verify_pt262_odd_c_abc_identity,
    verify_trivial_lift_subsol,
)
from collatz_cbr.wall1_lab.disjoint_q1_primitives import HAS_NUMPY

_TOOLS_PATH = Path(TOOLS_DIR)

_CHECKED_FILES = (
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_tropical_double_shift_model.py",
    _TOOLS_PATH / "tests" / "test_disjoint_tropical_double_shift_model.py",
)

_P3_B2_E = {1: 1, 2: 0, 4: 1, 5: 2, 7: 3, 8: 0}
_P3_B2_POL = {1: 2, 2: 1, 4: 0, 5: 2, 7: 2, 8: 0}
_P3_B2_CYC = ((2, 2, 2),)
_P3_B3_E = {
    1: 6, 2: 3, 4: 9, 5: 7, 7: 12, 8: 6, 10: 4, 11: 5, 13: 4,
    14: 9, 16: 10, 17: 0, 19: 8, 20: 1, 22: 3, 23: 11, 25: 14, 26: 1,
}
_P3_B3_POL = {
    1: 2, 2: 1, 4: 2, 5: 1, 7: 1, 8: 1, 10: 2, 11: 2, 13: 2,
    14: 2, 16: 0, 17: 0, 19: 2, 20: 1, 22: 1, 23: 2, 25: 2, 26: 1,
}
_P3_B3_CYC = ((11, 0, 16), (16, 5, 17), (17, 0, 11))
_P5_B2_E = {
    1: 7, 2: 6, 3: 5, 4: 5, 6: 8, 7: 7, 8: 4, 9: 7, 11: 11, 12: 7,
    13: 8, 14: 6, 16: 8, 17: 8, 18: 6, 19: 9, 21: 9, 22: 10, 23: 5, 24: 6,
}
_P5_B2_POL = {
    1: 2, 2: 4, 3: 1, 4: 3, 6: 0, 7: 0, 8: 1, 9: 2, 11: 0, 12: 0,
    13: 3, 14: 0, 16: 2, 17: 3, 18: 4, 19: 1, 21: 1, 22: 0, 23: 1, 24: 0,
}
_P5_B2_CYC = ((13, 4, 13),)


class TestDisjointTropicalDoubleShiftModel(unittest.TestCase):
    """Verify `SB #672`/`#673` exact oracles, SymPy identities, RAM guard, and AST hygiene."""

    def test_tropical_abc_contract_and_no_analyzer(self) -> None:
        model = TropicalDoubleShiftSymbolicModel()
        self.assertIsInstance(model, PadicTransferModel)
        self.assertEqual(model.model_name, "tropical_double_shift_mpg")
        self.assertFalse(model.__class__.__name__.endswith("Analyzer"))

    def test_active_subgroup_s0_cores_and_double_shift_frac(self) -> None:
        self.assertTrue(is_non_wieferich_prime(3))
        self.assertTrue(is_non_wieferich_prime(5))
        self.assertTrue(is_non_wieferich_prime(7))
        self.assertEqual(active_subgroup_mod_p(3), (1, 2))
        self.assertEqual(active_subgroup_mod_p(5), (1, 2, 3, 4))
        self.assertEqual(active_subgroup_mod_p(7), (1, 2, 4))
        self.assertEqual(s0_core_residues(3, 2, True), (2, 8))
        self.assertEqual(s0_core_residues(5, 2, True), (3, 8, 18, 23))
        self.assertNotIn(13, s0_core_residues(5, 2, True))
        self.assertEqual(s0_core_residues(7, 2, True), (4, 32, 39))
        self.assertEqual(s0_core_residues(7, 2, False), (4, 11, 18, 32, 39, 46))
        self.assertEqual(doubling_distance_to_s0(3, 2, True), 3)
        self.assertEqual(doubling_distance_to_s0(5, 2, True), 7)
        self.assertEqual(doubling_distance_to_s0(7, 2, True), 11)
        self.assertEqual(sorted(lift_digit_bijection(5, 1)), [0, 1, 2, 3, 4])

        ds3 = exact_finite_alpha_double_shift_frac(3, 2, Fraction(1, 2), True)
        ds5 = exact_finite_alpha_double_shift_frac(5, 2, Fraction(1, 2), True)
        ds7 = exact_finite_alpha_double_shift_frac(7, 2, Fraction(1, 2), True)
        self.assertTrue(bool(ds3["passed"]))
        self.assertTrue(bool(ds5["passed"]))
        self.assertTrue(bool(ds7["passed"]))
        self.assertEqual(ds3["max_tv_residual"], "0")
        self.assertEqual(ds5["max_tv_residual"], "0")
        self.assertEqual(ds7["max_tv_residual"], "0")
        self.assertEqual(ds7["shifting_count"], 18)

    def test_karp_tropical_certificates_and_monotonicity(self) -> None:
        c32 = verify_karp_tropical_cert_frac(3, 2, 2, 1, _P3_B2_E, _P3_B2_POL, _P3_B2_CYC)
        c33 = verify_karp_tropical_cert_frac(3, 3, 5, 3, _P3_B3_E, _P3_B3_POL, _P3_B3_CYC)
        c52 = verify_karp_tropical_cert_frac(5, 2, 4, 1, _P5_B2_E, _P5_B2_POL, _P5_B2_CYC)
        self.assertTrue(bool(c32["passed"]))
        self.assertTrue(bool(c33["passed"]))
        self.assertTrue(bool(c52["passed"]))
        self.assertEqual(c32["k_trop"], "2")
        self.assertEqual(c33["k_trop"], "5/3")
        self.assertEqual(c52["k_trop"], "4")
        self.assertTrue(verify_trivial_lift_subsol(3, 2, 2, 1, _P3_B2_E))
        self.assertLessEqual(Fraction(5, 3), Fraction(2, 1))

    def test_poisson_ram_guard_and_four_regime_verifier(self) -> None:
        with self.assertRaises(ValueError):
            doob_poisson_variance_np(3, 7, 1.0)
        with self.assertRaises(ValueError):
            doob_poisson_variance_np(5, 5, 1.0)
        with self.assertRaises(MemoryError):
            doob_poisson_variance_np(3, 6, 1.0, ram_budget=RamBudgetSpec(max_ram_mb=0.001))

        if HAS_NUMPY:
            diag = doob_poisson_variance_np(3, 3, 1.0)
            self.assertTrue(bool(diag["passed"]))
            self.assertLess(float(diag["poisson_res_l2"]), 1e-10)
            self.assertGreaterEqual(float(diag["kv_martingale_var"]), 0.0)

        model = TropicalDoubleShiftSymbolicModel()
        verdict = FourRegimeVerifier().verify_model(model, p3_level=4, p5_level=3)
        self.assertTrue(verdict.passed)
        self.assertTrue(verdict.separated)
        self.assertTrue(verdict.all_oracles_passed)
        self.assertFalse(verdict.collatz_conjecture_closed)
        self.assertEqual(verdict.results[0].discriminator_name, "hf_excess_gap")

        if HAS_SYMPY:
            sym = verdict.results[0].symbolic
            self.assertTrue(bool(sym["hf_dlog_rho_sympy_ok"]))
            self.assertTrue(bool(sym["kv_poisson_algebra_ok"]))
            self.assertTrue(bool(sym["double_shift_log_ok"]))
            self.assertTrue(bool(sym["tropical_telescoping_ok"]))
            self.assertTrue(bool(sym["pt262_const36_ok"]))

        ora = verdict.results[0].exact_oracle
        self.assertTrue(bool(ora["double_shift_p7_unr_ok"]))
        self.assertEqual(ora["haar_mean_L1"], "1")
        self.assertTrue(bool(ora["pt262_odd_c_ok"]))
        self.assertEqual(prime_radical(37 * 32768 * 32805), 1110)
        self.assertEqual(prime_radical(15 * 15 * 3), 15)
        self.assertTrue(bool(verify_pt262_odd_c_abc_identity(1, 2, 3, 5, 7, 11)["passed"]))
        self.assertTrue(bool(verify_pt262_odd_c_abc_identity(9, 2, 3, 5, 7, 11)["passed"]))
        self.assertTrue(bool(verify_pt262_odd_c_abc_identity(5, 1, 2, 3, 4, 5)["passed"]))

        res = model.evaluate_regime(CANONICAL_FOUR_REGIME_SPECS[0], level_m=3)
        self.assertTrue(res.passed_oracle)
        self.assertFalse(res.collatz_conjecture_closed)

    def test_tropical_modules_ast_line_cap_and_apaf(self) -> None:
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


# APAF Bioinformatics | test_disjoint_tropical_double_shift_model.py | Approved | 2026-12-26
