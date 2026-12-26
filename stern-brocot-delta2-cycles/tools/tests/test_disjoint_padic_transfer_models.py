"""Dual-interpreter tests for Wall 3 symbolic-first OOP p-adic transfer models."""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import unittest

from . import TOOLS_DIR
from collatz_cbr import (
    AllAlphaCoifmanFeffermanModel,
    BlockTypeCarryConvolutionModel,
    CANONICAL_FOUR_REGIME_SPECS,
    ConductorFourierCocycleModel,
    EntryBandCoveringSymbolicModel,
    FourRegimeVerifier,
    HAS_SYMPY,
    KestenSelfSimilarIFSModel,
    OdometerPullbackSymbolicModel,
    PadicRegimeSpec,
    PadicTransferModel,
    RamBudgetSpec,
    Rank1OdometerElevationModel,
    StrictnessDefectSymbolicModel,
    SubexpMinBridgeSymbolicModel,
    TropicalDoubleShiftSymbolicModel,
    compute_delta_b_strictness_np,
    exact_h0_seed_frac,
    exact_kesten_alpha_min,
    exact_kesten_similarity_dim,
    exact_shell_conservation_657_658_frac,
    fft_cyclic_resolvent_np,
    odometer_g_map_np,
    ord_p_2,
    rpow_defect_phi_exact_frac,
    sharp_jensen_defect_floor,
    solve_kesten_alpha_crit,
)
from collatz_cbr.wall1_lab.disjoint_q1_primitives import HAS_NUMPY, solve_roll_cycle_np

if HAS_NUMPY:
    import numpy as np

_TOOLS_PATH = Path(TOOLS_DIR)

_NEW_FILES = (
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_padic_transfer_base.py",
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_odometer_ifs_models.py",
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_strictness_defect_model.py",
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_symbolic_elevation_model.py",
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_all_alpha_cf_model.py",
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_tropical_double_shift_model.py",
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_conductor_cocycle_model.py",
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_subexp_min_bridge_model.py",
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_blocktype_carry_model.py",
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_entry_band_covering_model.py",
    _TOOLS_PATH / "collatz_cbr" / "cli_lab_disjoint_sets_b.py",
    _TOOLS_PATH / "tests" / "test_disjoint_padic_transfer_models.py",
    _TOOLS_PATH / "tests" / "test_disjoint_all_alpha_cf_model.py",
    _TOOLS_PATH / "tests" / "test_disjoint_tropical_double_shift_model.py",
    _TOOLS_PATH / "tests" / "test_disjoint_conductor_cocycle_model.py",
    _TOOLS_PATH / "tests" / "test_disjoint_subexp_min_bridge_model.py",
    _TOOLS_PATH / "tests" / "test_disjoint_blocktype_carry_model.py",
    _TOOLS_PATH / "tests" / "test_disjoint_entry_band_covering_model.py",
)


class TestDisjointPadicTransferModels(unittest.TestCase):
    """Verify ABC contract, exact Fraction oracles, SymPy/FFT layers, CLI, and AST hygiene."""

    def test_regime_spec_and_ram_budget_guards(self) -> None:
        self.assertEqual(len(CANONICAL_FOUR_REGIME_SPECS), 4)
        p3_a1 = CANONICAL_FOUR_REGIME_SPECS[0]
        p5_a1 = CANONICAL_FOUR_REGIME_SPECS[3]
        self.assertEqual(p3_a1.ord_p_2(), 2)
        self.assertTrue(p3_a1.is_non_wieferich())
        self.assertEqual(p3_a1.kappa_p(), 1)
        self.assertEqual(p3_a1.lam_exact(), Fraction(1, 1))
        self.assertEqual(p5_a1.ord_p_2(), 4)
        self.assertEqual(p5_a1.kappa_p(), 3)
        self.assertEqual(p5_a1.lam_exact(), Fraction(1, 1))

        with self.assertRaises(ValueError):
            PadicRegimeSpec(name="bad_even", prime_p=4, alpha=1.0, phase="unfrozen")
        with self.assertRaises(ValueError):
            PadicRegimeSpec(name="bad_phase", prime_p=3, alpha=1.0, phase="invalid")
        with self.assertRaises(ValueError):
            PadicRegimeSpec(name="bad_c", prime_p=3, alpha=1.0, phase="unfrozen", c_offset=3)

        budget = RamBudgetSpec(max_ram_mb=16.0)
        self.assertTrue(bool(budget.check(3, 8)["within_limit"]))
        with self.assertRaises(MemoryError):
            budget.require_within_limit(3, 15)

        verifier = FourRegimeVerifier(default_ram_budget=budget)
        with self.assertRaises(MemoryError):
            verifier.assert_ram_safe(p3_level=14, p5_level=3)

    def test_abc_contract_and_no_new_analyzers(self) -> None:
        with self.assertRaises(TypeError):
            PadicTransferModel()  # type: ignore[abstract]

        models = (
            OdometerPullbackSymbolicModel(),
            KestenSelfSimilarIFSModel(),
            StrictnessDefectSymbolicModel(),
            Rank1OdometerElevationModel(),
            AllAlphaCoifmanFeffermanModel(),
            TropicalDoubleShiftSymbolicModel(),
            ConductorFourierCocycleModel(),
            SubexpMinBridgeSymbolicModel(),
            BlockTypeCarryConvolutionModel(),
            EntryBandCoveringSymbolicModel(),
        )
        self.assertEqual(ord_p_2(3), 2)
        self.assertEqual(ord_p_2(5), 4)
        h0_3 = exact_h0_seed_frac(3, 1, Fraction(1, 2), Fraction(1, 1))
        self.assertEqual(h0_3[1], Fraction(2, 3))
        self.assertEqual(h0_3[2], Fraction(4, 3))
        h0_3_unnorm = exact_h0_seed_frac(3, 1, Fraction(1, 2), Fraction(3, 2))
        self.assertEqual(h0_3_unnorm[1], Fraction(1, 1))
        self.assertEqual(h0_3_unnorm[2], Fraction(2, 1))
        self.assertTrue(all(map(lambda m: isinstance(m, PadicTransferModel), models)))
        self.assertFalse(any(map(lambda m: m.__class__.__name__.endswith("Analyzer"), models)))

    def test_odometer_pullback_model_and_fft_sign(self) -> None:
        model = OdometerPullbackSymbolicModel()
        p3_a1 = CANONICAL_FOUR_REGIME_SPECS[0]
        res = model.evaluate_regime(p3_a1, level_m=3)
        self.assertTrue(res.passed_oracle)
        self.assertEqual(res.exact_oracle["e_live_c_live"], "1")
        self.assertTrue(bool(res.exact_oracle["top_digit_shear_ok"]))
        self.assertEqual(res.exact_oracle["pullback_residual"], "0")
        self.assertFalse(res.collatz_conjecture_closed)

        if HAS_SYMPY:
            self.assertTrue(bool(res.symbolic["resolvent_identity_ok"]))
            self.assertTrue(bool(res.symbolic["g_prime_ok"]))
            self.assertTrue(bool(res.symbolic["shift_shear_ok"]))
            self.assertTrue(bool(res.symbolic["g_prime_pole_ok"]))
            self.assertTrue(bool(res.symbolic["shift_pole_ok"]))

        if HAS_NUMPY:
            n_odd = 27
            vec = np.sin(np.arange(n_odd, dtype=np.float64) * 0.7) + 1.5
            q_val = 0.25
            r_fft = fft_cyclic_resolvent_np(vec, q_val)
            r_roll = solve_roll_cycle_np(vec, q_val, -1, False, n_odd)
            self.assertEqual(r_fft.shape, (n_odd,))
            self.assertLess(float(np.max(np.abs(r_fft - r_roll))), 1e-12)
            # Verify operator inverse (I - q S) r_fft == vec with S f = np.roll(f, -1).
            inv_err = float(np.max(np.abs((r_fft - q_val * np.roll(r_fft, -1)) - vec)))
            self.assertLess(inv_err, 1e-12)

            gam, g_idx, _r0, live = odometer_g_map_np(5, 2)
            self.assertEqual(int(gam.shape[0]), 25)
            self.assertEqual(int(g_idx.shape[0]), 25)
            self.assertEqual(int(np.sum(live)), 20)

    def test_kesten_self_similar_ifs_model(self) -> None:
        self.assertAlmostEqual(exact_kesten_alpha_min(3), 1.43803266, places=5)
        self.assertAlmostEqual(exact_kesten_alpha_min(5), 0.81267959, places=5)
        self.assertAlmostEqual(solve_kesten_alpha_crit(3), 1.35509075, places=5)
        self.assertAlmostEqual(solve_kesten_alpha_crit(5), 0.79422203, places=5)
        self.assertAlmostEqual(exact_kesten_similarity_dim(3, 1.0), 1.261860, places=5)
        self.assertAlmostEqual(exact_kesten_similarity_dim(5, 0.65091864), 1.121089, places=5)
        self.assertAlmostEqual(exact_kesten_similarity_dim(3, 2.0), 0.682479, places=5)
        self.assertAlmostEqual(exact_kesten_similarity_dim(5, 1.0), 0.861353, places=5)

        model = KestenSelfSimilarIFSModel()
        verdict = FourRegimeVerifier().verify_model(model, p3_level=3, p5_level=2)
        self.assertTrue(verdict.passed)
        self.assertTrue(verdict.separated)
        self.assertTrue(verdict.all_oracles_passed)
        self.assertFalse(verdict.collatz_conjecture_closed)
        if HAS_SYMPY:
            self.assertTrue(bool(verdict.results[0].symbolic["ssim_kirchhoff_id1_ok"]))
            self.assertTrue(bool(verdict.results[0].symbolic["ssim_kirchhoff_id2_ok"]))

    def test_strictness_defect_model_and_doob_bellman(self) -> None:
        self.assertEqual(rpow_defect_phi_exact_frac(Fraction(1, 2), Fraction(9, 16)), Fraction(1, 2))
        self.assertEqual(rpow_defect_phi_exact_frac(Fraction(1, 2), Fraction(16, 9)), Fraction(2, 3))
        j1 = sharp_jensen_defect_floor(0.5, 3.0 * 0.9 * 0.6931471805599453)
        self.assertGreater(j1, 0.0)
        with self.assertRaises(ValueError):
            sharp_jensen_defect_floor(1.0, 1.0)
        s2b_unif = exact_shell_conservation_657_658_frac(3, 2, 1, 1, True)
        s2b_nonunif = exact_shell_conservation_657_658_frac(3, 2, 1, 1, False)
        s2b_b3 = exact_shell_conservation_657_658_frac(3, 3, 1, 1, True)
        self.assertTrue(bool(s2b_unif["exact_ok"]))
        self.assertTrue(bool(s2b_nonunif["exact_ok"]))
        self.assertTrue(bool(s2b_b3["exact_ok"]))
        self.assertEqual(s2b_unif["const_term_cancel_exact"], "0")
        self.assertEqual(s2b_nonunif["mass_shell_scaled"], s2b_nonunif["sum_nu_K"])

        model = StrictnessDefectSymbolicModel()
        verdict = FourRegimeVerifier().verify_model(model, p3_level=3, p5_level=2)
        self.assertTrue(verdict.passed)
        self.assertTrue(verdict.separated)
        self.assertTrue(verdict.all_oracles_passed)
        self.assertTrue(bool(verdict.results[0].exact_oracle["doob_row_stochastic_b1"]))
        self.assertTrue(bool(verdict.results[0].exact_oracle["doob_row_stochastic_b2"]))
        self.assertTrue(bool(verdict.results[0].exact_oracle["s2b_shell_conservation_ok"]))
        if HAS_SYMPY:
            self.assertTrue(bool(verdict.results[0].symbolic["d1_phi_positive_witness"]))
            self.assertTrue(bool(verdict.results[0].symbolic["d2_phi_negative_witness"]))
            self.assertTrue(bool(verdict.results[0].symbolic["log_lam_strictly_convex_ok"]))
            self.assertTrue(bool(verdict.results[0].symbolic["neg_log_lam_deriv_at_1_ok"]))
            self.assertTrue(bool(verdict.results[0].symbolic["s2a_g_d2_ok"]))
            self.assertTrue(bool(verdict.results[0].symbolic["s2a_elem_identity_ok"]))
            self.assertTrue(bool(verdict.results[0].symbolic["s2b_const_cancel_ok"]))

        if HAS_NUMPY:
            diag = compute_delta_b_strictness_np(prime_p=3, level_b=3, alpha=0.9, alpha_ref=1.0, iters=180)
            self.assertLess(float(diag["decomp_err"]), 1e-10)
            self.assertGreaterEqual(float(diag["phi_bar_half"]), 0.0)
            with self.assertRaises(ValueError):
                compute_delta_b_strictness_np(prime_p=3, level_b=6, alpha=0.9)

    def test_four_regime_verifier_and_cli_round_trip(self) -> None:
        verifier = FourRegimeVerifier()
        verdict = verifier.verify_model(OdometerPullbackSymbolicModel(), p3_level=3, p5_level=2)
        self.assertTrue(verdict.passed)
        payload = verifier.to_q1_audit_payload(verdict)
        self.assertEqual(set(payload["regimes"].keys()), {"p3_a1", "p5_twin", "p3_a2", "p5_a1"})  # type: ignore[union-attr]
        self.assertTrue(bool(payload["unfrozen_vs_frozen_separated"]))
        self.assertFalse(bool(payload["collatz_conjecture_closed"]))

        proc = subprocess.run(
            [
                sys.executable,
                str(_TOOLS_PATH / "cbr.py"),
                "lab",
                "disjoint-padic-symbolic-preflight",
                "--p3-level",
                "3",
                "--p5-level",
                "2",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        cli_obj = json.loads(proc.stdout)
        self.assertTrue(bool(cli_obj["suite_passed"]))
        self.assertEqual(int(cli_obj["model_count"]), 10)
        self.assertFalse(bool(cli_obj["collatz_conjecture_closed"]))
        self.assertLess(float(cli_obj["elapsed_s"]), 20.0)

    def test_new_modules_strict_line_cap_and_zero_loops_comps(self) -> None:
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)

        def _check_file(path: Path) -> None:
            src = path.read_text(encoding="utf-8")
            self.assertLess(len(src.splitlines()), 550, f"{path.name} >= 550 lines")
            self.assertNotIn("\u2014", src, f"Em dash found in {path.name}")
            self.assertIn(f"# APAF Bioinformatics | {path.name} | Approved |", src)
            tree = ast.parse(src, filename=str(path))
            nodes = tuple(ast.walk(tree))
            self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
            self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())
            self.assertEqual(
                tuple(filter(lambda n: isinstance(n, ast.FunctionDef) and n.name == "_ord_p_2", nodes)),
                (),
            )
            self.assertEqual(
                tuple(filter(lambda n: isinstance(n, ast.Import) and any(map(lambda a: a.name == "mpmath", n.names)), nodes)),
                (),
            )
            self.assertEqual(
                tuple(filter(lambda n: isinstance(n, ast.ImportFrom) and n.module == "mpmath", nodes)),
                (),
            )

        tuple(map(_check_file, _NEW_FILES))


# APAF Bioinformatics | test_disjoint_padic_transfer_models.py | Approved | 2026-12-26
