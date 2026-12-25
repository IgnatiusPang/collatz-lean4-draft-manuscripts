"""Dual-interpreter tests for `AllAlphaCoifmanFeffermanModel` (`#671` `S1-A` and `S1-B2`)."""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import unittest

from . import TOOLS_DIR
from collatz_cbr import (
    AllAlphaCoifmanFeffermanModel,
    CANONICAL_FOUR_REGIME_SPECS,
    FourRegimeVerifier,
    HAS_SYMPY,
    PadicTransferModel,
    RamBudgetSpec,
    cf_alpha_sharp,
    cf_layer_cake_q_star,
    denom_d3,
    empirical_rh_q_np,
    exact_level01_tree_doubling_frac,
    p3_two_branch_cmin,
    r_hi3,
    r_lo3,
    r_mid3,
)
from collatz_cbr.wall1_lab.disjoint_q1_primitives import HAS_NUMPY

_TOOLS_PATH = Path(TOOLS_DIR)

_CHECKED_FILES = (
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_all_alpha_cf_model.py",
    _TOOLS_PATH / "tests" / "test_disjoint_all_alpha_cf_model.py",
)


class TestDisjointAllAlphaCfModel(unittest.TestCase):
    """Verify S1-A ratios, S1-B2 CF formulas, RAM guard, four-regime separation, and AST hygiene."""

    def test_abc_contract_and_no_analyzer(self) -> None:
        model = AllAlphaCoifmanFeffermanModel()
        self.assertIsInstance(model, PadicTransferModel)
        self.assertEqual(model.model_name, "all_alpha_coifman_fefferman")
        self.assertFalse(model.__class__.__name__.endswith("Analyzer"))

    def test_s1a_exact_ratios_and_cmin(self) -> None:
        t2 = Fraction(2, 1)
        self.assertEqual(denom_d3(t2), Fraction(21, 1))
        self.assertEqual(r_lo3(t2), Fraction(2, 7))
        self.assertEqual(r_mid3(t2), Fraction(8, 7))
        self.assertEqual(r_hi3(t2), Fraction(11, 7))
        self.assertAlmostEqual(p3_two_branch_cmin(1.0), 3.0 / 64.0, places=15)
        self.assertAlmostEqual(p3_two_branch_cmin(2.0), 9.0 / 4096.0, places=15)
        with self.assertRaises(ValueError):
            p3_two_branch_cmin(0.0)

        p3_checks = tuple(
            map(
                lambda tv: exact_level01_tree_doubling_frac(3, tv, 1),
                (Fraction(5, 4), Fraction(3, 2), Fraction(2, 1), Fraction(4, 1)),
            )
        )
        self.assertTrue(all(map(lambda c: bool(c["passed"]), p3_checks)))
        self.assertTrue(bool(p3_checks[0]["in_2_7_to_11_7"]))
        self.assertTrue(bool(p3_checks[2]["in_2_7_to_11_7"]))
        self.assertIsNone(p3_checks[3]["in_2_7_to_11_7"])

        p5_t2 = exact_level01_tree_doubling_frac(5, Fraction(2, 1), 1)
        p5_t2_c2 = exact_level01_tree_doubling_frac(5, Fraction(2, 1), 2)
        self.assertTrue(bool(p5_t2["passed"]))
        self.assertEqual(
            sorted(p5_t2["ratios"].values()),  # type: ignore[union-attr]
            sorted(p5_t2_c2["ratios"].values()),  # type: ignore[union-attr]
        )

    def test_s1b2_cf_helpers_and_ram_guard(self) -> None:
        self.assertAlmostEqual(cf_alpha_sharp(1.5, 4.0), 1.0 / 128.0, places=15)
        self.assertAlmostEqual(cf_alpha_sharp(2.0, 4.0), 1.0 / 16.0, places=15)
        self.assertAlmostEqual(cf_layer_cake_q_star(0.5, 1.0), 1.0, places=15)
        with self.assertRaises(ValueError):
            cf_alpha_sharp(1.0, 2.0)
        with self.assertRaises(ValueError):
            cf_alpha_sharp(2.0, 0.5)
        with self.assertRaises(ValueError):
            cf_layer_cake_q_star(0.5, 2.0)

        with self.assertRaises(ValueError):
            empirical_rh_q_np(3, 1.0, 1.5, m_max=7)
        with self.assertRaises(ValueError):
            empirical_rh_q_np(5, 1.0, 1.5, m_max=5)
        with self.assertRaises(MemoryError):
            empirical_rh_q_np(3, 1.0, 1.5, m_max=6, ram_budget=RamBudgetSpec(max_ram_mb=0.001))

        if HAS_NUMPY:
            diag = empirical_rh_q_np(3, 1.0, 1.5, m_max=4)
            self.assertTrue(bool(diag["passed"]))
            self.assertGreaterEqual(float(diag["C_RH_final"]), 1.0)

    def test_four_regime_verifier_and_sympy_identities(self) -> None:
        model = AllAlphaCoifmanFeffermanModel()
        verdict = FourRegimeVerifier().verify_model(model, p3_level=4, p5_level=3)
        self.assertTrue(verdict.passed)
        self.assertTrue(verdict.separated)
        self.assertTrue(verdict.all_oracles_passed)
        self.assertFalse(verdict.collatz_conjecture_closed)

        expected_disc = "neg_c_rh_q15" if HAS_NUMPY else "neg_inv_s_kp"
        self.assertEqual(verdict.results[0].discriminator_name, expected_disc)

        if HAS_SYMPY:
            sym = verdict.results[0].symbolic
            self.assertTrue(bool(sym["s1a_lo_fac_ok"]))
            self.assertTrue(bool(sym["s1a_hi_fac_ok"]))
            self.assertTrue(bool(sym["s1a_mid_fac_ok"]))
            self.assertTrue(bool(sym["p3_cmin_sympy_ok"]))
            self.assertTrue(bool(sym["holder_conj_ok"]))
            self.assertTrue(bool(sym["sharp_exp_gain_eq_1"]))
            self.assertTrue(bool(sym["cf_q32_sympy_ok"]))
            self.assertTrue(bool(sym["cf_q2_sympy_ok"]))
            self.assertTrue(bool(sym["a_1_plus_1_over_q0_ok"]))

        p3_a1 = CANONICAL_FOUR_REGIME_SPECS[0]
        res = model.evaluate_regime(p3_a1, level_m=3)
        self.assertTrue(res.passed_oracle)
        self.assertFalse(res.collatz_conjecture_closed)

    def test_modules_ast_line_cap_and_apaf(self) -> None:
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
                tuple(filter(lambda n: isinstance(n, ast.Import) and any(map(lambda a: a.name == "mpmath", n.names)), nodes)),
                (),
            )
            self.assertEqual(
                tuple(filter(lambda n: isinstance(n, ast.ImportFrom) and n.module == "mpmath", nodes)),
                (),
            )

        tuple(map(_check_one, _CHECKED_FILES))


# APAF Bioinformatics | test_disjoint_all_alpha_cf_model.py | Approved | 2026-12-26
