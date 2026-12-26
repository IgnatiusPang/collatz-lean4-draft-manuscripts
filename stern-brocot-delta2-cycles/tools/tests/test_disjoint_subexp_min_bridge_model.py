"""Dual-interpreter tests for `SubexpMinBridgeSymbolicModel` (`SB #675`, `#676`, `#670`)."""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import unittest

from . import TOOLS_DIR
from collatz_cbr import (
    CANONICAL_FOUR_REGIME_SPECS,
    CERTIFIED_CMIN_BRANCH_FRACS,
    FourRegimeVerifier,
    HAS_SYMPY,
    PadicTransferModel,
    RamBudgetSpec,
    SubexpMinBridgeSymbolicModel,
    c_min_branch_float,
    c_min_branch_frac,
    check_p7_dead_coset_falsifier,
    lam_norm_float,
    poly_min_neg_moment_bound_frac,
    r_step_sublevel_covering_algebra_frac,
    rank1_odometer_argmin_oracle_frac,
    subexp_min_root_limit_check,
    verify_cmin_branch_certified_values,
)

_TOOLS_PATH = Path(TOOLS_DIR)

_CHECKED_FILES = (
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_subexp_min_bridge_model.py",
    _TOOLS_PATH / "tests" / "test_disjoint_subexp_min_bridge_model.py",
)


class TestDisjointSubexpMinBridgeModel(unittest.TestCase):
    """Verify `SB #675` certified `cMinBranch`, `SB #676` bridge, `#670` `argmin_r`, and AST hygiene."""

    def test_subexp_min_abc_contract_and_no_analyzer_suffix(self) -> None:
        model = SubexpMinBridgeSymbolicModel()
        self.assertIsInstance(model, PadicTransferModel)
        self.assertEqual(model.model_name, "subexp_min_bridge")
        self.assertFalse(model.__class__.__name__.endswith("Analyzer"))

    def test_sb675_certified_cmin_branch_and_covering_algebra(self) -> None:
        self.assertEqual(len(CERTIFIED_CMIN_BRANCH_FRACS), 3)
        self.assertEqual(c_min_branch_frac(3, 2, 1), Fraction(3, 64))
        self.assertEqual(c_min_branch_frac(3, 2, 2), Fraction(9, 4096))
        self.assertEqual(c_min_branch_frac(5, 4, 1), Fraction(5, 1048576))
        self.assertAlmostEqual(c_min_branch_float(3, 2, 1.0), 3.0 / 64.0, places=15)
        self.assertAlmostEqual(c_min_branch_float(3, 2, 2.0), 9.0 / 4096.0, places=15)
        self.assertAlmostEqual(c_min_branch_float(5, 4, 1.0), 5.0 / 1048576.0, places=15)
        self.assertAlmostEqual(lam_norm_float(3, 1.0), 1.0 / 3.0, places=12)
        self.assertAlmostEqual(lam_norm_float(5, 1.0), 1.0 / 5.0, places=12)

        cert = verify_cmin_branch_certified_values()
        self.assertTrue(bool(cert["passed"]))
        self.assertTrue(bool(cert["all_exact_match"]))

        cov_nonempty = r_step_sublevel_covering_algebra_frac(
            c_min=Fraction(3, 64),
            d_branch=2,
            r_steps=2,
            m0=Fraction(1, 5),
            t_val=Fraction(1, 1),
            q_exp=1,
            sublevel_p_m=Fraction(1, 3),
        )
        self.assertTrue(bool(cov_nonempty["passed"]))
        self.assertFalse(bool(cov_nonempty["empty_forced"]))
        self.assertEqual(cov_nonempty["c_min_pow_r"], str(Fraction(9, 4096)))
        self.assertEqual(cov_nonempty["mean_lower_factor"], str(Fraction(9, 1024)))
        self.assertEqual(cov_nonempty["neg_moment_slack_factor"], str(Fraction(4096, 9)))

        cov_empty = r_step_sublevel_covering_algebra_frac(
            c_min=Fraction(3, 64),
            d_branch=2,
            r_steps=2,
            m0=Fraction(1, 2),
            t_val=Fraction(1, 1),
            q_exp=1,
            sublevel_p_m=Fraction(1, 3),
        )
        self.assertTrue(bool(cov_empty["passed"]))
        self.assertTrue(bool(cov_empty["empty_forced"]))
        self.assertEqual(cov_empty["covering_upper_prob"], "0")

    def test_sb676_bridge_limits_neg_moment_and_p7_falsifier(self) -> None:
        self.assertEqual(poly_min_neg_moment_bound_frac(3, Fraction(1, 2), 2), Fraction(16, 1))
        self.assertEqual(poly_min_neg_moment_bound_frac(5, Fraction(1, 4), 2), Fraction(256, 1))

        lim_const = subexp_min_root_limit_check("const", c_val=0.25)
        lim_poly = subexp_min_root_limit_check("poly", c_val=0.5, beta=3.0)
        lim_strexp = subexp_min_root_limit_check("stretched_exp", c_val=0.5, kappa=0.4, gamma=0.5)
        self.assertTrue(bool(lim_const["passed"]))
        self.assertTrue(bool(lim_poly["passed"]))
        self.assertTrue(bool(lim_strexp["passed"]))

        p7 = check_p7_dead_coset_falsifier(1.0)
        self.assertTrue(bool(p7["passed"]))
        self.assertTrue(bool(p7["dead_coset_exists"]))
        self.assertFalse(bool(p7["subexp_min_possible"]))
        self.assertEqual(p7["ord_7_2"], 3)

    def test_sb670_rank1_odometer_argmin_exact_oracle(self) -> None:
        odo_p3_a1 = rank1_odometer_argmin_oracle_frac(3, 1, level_m=1)
        self.assertTrue(bool(odo_p3_a1["passed"]))
        self.assertEqual(odo_p3_a1["h0_min_exact"], "2/3")
        self.assertEqual(odo_p3_a1["h0_max_exact"], "4/3")
        self.assertTrue(bool(odo_p3_a1["p3_a1_tight_sandwich_ok"]))
        self.assertTrue(bool(odo_p3_a1["seed_upper_card_ok"]))
        self.assertEqual(odo_p3_a1["mean_h_exact"], "1")
        self.assertEqual(odo_p3_a1["c_min_branch_exact"], "3/64")

        odo_p3_a2 = rank1_odometer_argmin_oracle_frac(3, 2, level_m=1)
        self.assertTrue(bool(odo_p3_a2["passed"]))
        self.assertEqual(odo_p3_a2["c_min_branch_exact"], "9/4096")

        odo_p5_a1 = rank1_odometer_argmin_oracle_frac(5, 1, level_m=1)
        self.assertTrue(bool(odo_p5_a1["passed"]))
        self.assertEqual(odo_p5_a1["c_min_branch_exact"], "5/1048576")

    def test_four_regime_verifier_and_ram_guard(self) -> None:
        model = SubexpMinBridgeSymbolicModel()
        verdict = FourRegimeVerifier().verify_model(model, p3_level=4, p5_level=3)
        self.assertTrue(verdict.passed)
        self.assertTrue(verdict.separated)
        self.assertTrue(verdict.all_oracles_passed)
        self.assertFalse(verdict.collatz_conjecture_closed)
        self.assertEqual(verdict.results[0].discriminator_name, "q1_s_sim_margin")

        if HAS_SYMPY:
            sym = verdict.results[0].symbolic
            self.assertTrue(bool(sym["cmin_3_2_1_sympy_ok"]))
            self.assertTrue(bool(sym["cmin_3_2_2_sympy_ok"]))
            self.assertTrue(bool(sym["cmin_5_4_1_sympy_ok"]))
            self.assertTrue(bool(sym["poly_limit_sympy_ok"]))
            self.assertTrue(bool(sym["stretched_exp_limit_sympy_ok"]))

        with self.assertRaises(MemoryError):
            model.vectorised_diagnostics(
                CANONICAL_FOUR_REGIME_SPECS[0],
                level_m=14,
                ram_budget=RamBudgetSpec(max_ram_mb=1.0),
            )

    def test_subexp_min_input_validation_errors(self) -> None:
        with self.assertRaises(ValueError):
            c_min_branch_frac(2, 2, 1)
        with self.assertRaises(ValueError):
            c_min_branch_frac(3, 0, 1)
        with self.assertRaises(ValueError):
            c_min_branch_frac(3, 2, 0)
        with self.assertRaises(ValueError):
            c_min_branch_float(4, 2, 1.0)
        with self.assertRaises(ValueError):
            c_min_branch_float(3, 2, 0.0)
        with self.assertRaises(ValueError):
            lam_norm_float(2, 1.0)
        with self.assertRaises(ValueError):
            subexp_min_root_limit_check("unknown")
        with self.assertRaises(ValueError):
            subexp_min_root_limit_check("stretched_exp", gamma=1.0)
        with self.assertRaises(ValueError):
            poly_min_neg_moment_bound_frac(3, Fraction(0, 1), 2)
        with self.assertRaises(ValueError):
            rank1_odometer_argmin_oracle_frac(3, 1, level_m=3)

    def test_bridge_modules_ast_line_cap_and_apaf(self) -> None:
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


# APAF Bioinformatics | test_disjoint_subexp_min_bridge_model.py | Approved | 2026-12-26
