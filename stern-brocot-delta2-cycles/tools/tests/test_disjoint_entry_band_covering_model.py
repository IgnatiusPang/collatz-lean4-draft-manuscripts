"""Dual-interpreter tests for `EntryBandCoveringSymbolicModel` (`SB #678`--`#681`)."""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import unittest

from . import TOOLS_DIR
from collatz_cbr import (
    CANONICAL_FOUR_REGIME_SPECS,
    CERTIFIED_GAMMA_BINOM_BRACKETS,
    EntryBandCoveringSymbolicModel,
    FourRegimeVerifier,
    HAS_SYMPY,
    PadicTransferModel,
    RamBudgetSpec,
    bin_kl_float,
    binom_entropy_float,
    de0485_balanced_two_factor_witness,
    exact_stars_and_bars_choose,
    non_wieferich_mod_p2_shell_sandwich_frac,
    p3_alpha1_m0_entry_band_oracle,
    p3_alpha1_m0_pole_exact_oracle,
    p7_dead_coset_entry_band_witness,
    parseval_support_card_floor_frac,
    pole_cond_entropy_floor_audit,
    verify_gamma_binom_brackets,
    x_slice_s_min_shift_oracle,
)

_TOOLS_PATH = Path(TOOLS_DIR)

_CHECKED_FILES = (
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_entry_band_covering_model.py",
    _TOOLS_PATH / "tests" / "test_disjoint_entry_band_covering_model.py",
)


class TestDisjointEntryBandCoveringModel(unittest.TestCase):
    """Verify `SB #678`--`#681` exact oracles, four-regime separation, and AST hygiene."""

    def test_entry_band_abc_contract_and_no_analyzer_suffix(self) -> None:
        model = EntryBandCoveringSymbolicModel()
        self.assertIsInstance(model, PadicTransferModel)
        self.assertEqual(model.model_name, "entry_band_covering")
        self.assertFalse(model.__class__.__name__.endswith("Analyzer"))

    def test_sb678_parseval_support_floor_and_de0485_witness(self) -> None:
        self.assertEqual(parseval_support_card_floor_frac(9, 3), Fraction(3, 1))
        self.assertEqual(parseval_support_card_floor_frac(25, 5), Fraction(5, 1))
        w = de0485_balanced_two_factor_witness(3, 1, 1)
        self.assertTrue(bool(w["passed"]))
        self.assertEqual(w["parseval_l2_sq_1"], "3")
        self.assertEqual(w["parseval_l2_sq_2"], "3")
        self.assertEqual(w["l2_product_sq"], "9")
        self.assertAlmostEqual(float(w["l2_product_target"]), 3.0, places=12)
        self.assertEqual(w["witness_sets"], ((0, 1, 2), (0, 3, 6)))

    def test_sb679_pole_cond_entropy_floor_and_m0_witness(self) -> None:
        p3 = pole_cond_entropy_floor_audit(3, 1.0)
        self.assertTrue(bool(p3["passed"]))
        self.assertTrue(bool(p3["above_pole_threshold"]))
        self.assertGreaterEqual(float(p3["pinsker_entropy_floor"]), 1.0 / 20.0)
        self.assertEqual(p3["pole_m2_minus_one"], 8)
        self.assertEqual(p3["pole_half_m2"], 4)

        p5_twin = pole_cond_entropy_floor_audit(5, 0.65091864)
        self.assertTrue(bool(p5_twin["passed"]))
        self.assertGreaterEqual(float(p5_twin["pinsker_entropy_floor"]), 1.0 / 100.0)

        p7 = pole_cond_entropy_floor_audit(7, 1.0)
        self.assertTrue(bool(p7["passed"]))
        self.assertGreaterEqual(float(p7["pinsker_entropy_floor"]), 1.0 / 10.0)

        self.assertAlmostEqual(bin_kl_float(1.0 / 3.0, 1.0 / 3.0), 0.0, places=12)
        m0 = p3_alpha1_m0_pole_exact_oracle()
        self.assertTrue(bool(m0["passed"]))
        self.assertEqual(m0["cond_8_given_2"], "11/21")
        self.assertEqual(m0["cond_4_given_1"], "11/21")

    def test_sb680_entry_band_sandwich_and_p7_dead_coset(self) -> None:
        e0 = p3_alpha1_m0_entry_band_oracle()
        self.assertTrue(bool(e0["passed"]))
        self.assertEqual(e0["r_min"], 7)
        self.assertEqual(e0["min_all"], "4/21")
        self.assertEqual(e0["min_entry"], "4/21")
        self.assertEqual(e0["min_exit"], "8/21")
        self.assertEqual(e0["min_shell"], "32/21")
        self.assertTrue(bool(e0["tight_lower_equality"]))

        sw = non_wieferich_mod_p2_shell_sandwich_frac(5, 1, Fraction(1, 1))
        self.assertTrue(bool(sw["passed"]))
        self.assertEqual(sw["lower_factor"], "1/128")
        self.assertEqual(sw["upper_factor"], "1/8")

        p7_m0 = p7_dead_coset_entry_band_witness(level_m=0)
        p7_m1 = p7_dead_coset_entry_band_witness(level_m=1)
        self.assertTrue(bool(p7_m0["passed"]))
        self.assertTrue(bool(p7_m1["passed"]))
        self.assertEqual(p7_m0["density_at_dead"], "0")
        self.assertEqual(p7_m1["density_at_dead"], "0")

    def test_sb681_covering_brackets_choose_and_s_min_shift(self) -> None:
        self.assertEqual(len(CERTIFIED_GAMMA_BINOM_BRACKETS), 2)
        self.assertEqual(exact_stars_and_bars_choose(7, 2), 6)
        self.assertGreater(binom_entropy_float(1.70), binom_entropy_float(1.64))
        br = verify_gamma_binom_brackets()
        self.assertTrue(bool(br["passed"]))
        self.assertTrue(bool(br["all_passed"]))

        sh = x_slice_s_min_shift_oracle(3, 8)
        self.assertTrue(bool(sh["passed"]))
        self.assertTrue(bool(sh["halving_shift_ok"]))
        self.assertTrue(bool(sh["x_max_in_entry_band"]))
        self.assertEqual(sh["s_min_7"], sh["s_min_5"] + 1)

    def test_entry_band_four_regime_verifier_and_ram_guard(self) -> None:
        model = EntryBandCoveringSymbolicModel()
        verdict = FourRegimeVerifier().verify_model(model, p3_level=4, p5_level=3)
        self.assertTrue(verdict.passed)
        self.assertTrue(verdict.separated)
        self.assertTrue(verdict.all_oracles_passed)
        self.assertFalse(verdict.collatz_conjecture_closed)
        self.assertEqual(verdict.results[0].discriminator_name, "q1_s_sim_margin")

        if HAS_SYMPY:
            sym = verdict.results[0].symbolic
            self.assertTrue(bool(sym["sb678_parseval_sympy_ok"]))
            self.assertTrue(bool(sym["sb680_sandwich_sympy_ok"]))
            self.assertTrue(bool(sym["sb681_shift_sympy_ok"]))
            self.assertTrue(bool(sym["sb681_comb_sympy_ok"]))

        with self.assertRaises(MemoryError):
            model.vectorised_diagnostics(
                CANONICAL_FOUR_REGIME_SPECS[0],
                level_m=14,
                ram_budget=RamBudgetSpec(max_ram_mb=1.0),
            )

    def test_entry_band_input_validation_errors(self) -> None:
        with self.assertRaises(ValueError):
            parseval_support_card_floor_frac(9, 0)
        with self.assertRaises(ValueError):
            de0485_balanced_two_factor_witness(2, 1, 1)
        with self.assertRaises(ValueError):
            bin_kl_float(1.1, 0.5)
        with self.assertRaises(ValueError):
            pole_cond_entropy_floor_audit(2, 1.0)
        with self.assertRaises(ValueError):
            non_wieferich_mod_p2_shell_sandwich_frac(3, 0, Fraction(1, 1))
        with self.assertRaises(ValueError):
            exact_stars_and_bars_choose(2, 3)
        with self.assertRaises(ValueError):
            binom_entropy_float(1.0)
        with self.assertRaises(ValueError):
            x_slice_s_min_shift_oracle(5, 8)

    def test_ast_line_cap_no_loops_comps_and_apaf(self) -> None:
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


# APAF Bioinformatics | test_disjoint_entry_band_covering_model.py | Approved | 2026-12-26
