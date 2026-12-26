"""Dual-interpreter tests for `BlockTypeCarryConvolutionModel` (`W3-R27`)."""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import unittest

from . import TOOLS_DIR
from collatz_cbr import (
    BlockTypeCarryConfig,
    BlockTypeCarryConvolutionModel,
    CANONICAL_FOUR_REGIME_SPECS,
    FourRegimeVerifier,
    HAS_SYMPY,
    PadicTransferModel,
    RamBudgetSpec,
    block_type_collision_rate,
    evaluate_carry_convolution_covering_np,
    exact_block_dp_counts_frac,
    exact_block_dp_counts_np,
    exact_r_carry_weights_np,
    exact_untruncated_carry_matrix_np,
    negbin_type_weight_float,
    negbin_type_weight_frac,
    sb677_cascade_carry_control,
    typical_block_gamma,
    verify_two_block_carry_identity_frac,
)
from collatz_cbr.wall1_lab.disjoint_q1_primitives import HAS_NUMPY, q1_fwd_step_np

if HAS_NUMPY:
    import numpy as np

_TOOLS_PATH = Path(TOOLS_DIR)


class TestDisjointBlockTypeCarryModel(unittest.TestCase):
    """Verify scalar block-type disintegration, exact carry identities, FFT parity, and CLI."""

    def test_abc_contract_config_and_analytic_helpers(self) -> None:
        model = BlockTypeCarryConvolutionModel()
        self.assertIsInstance(model, PadicTransferModel)
        self.assertEqual(model.model_name, "blocktype_carry_convolution_q1")
        self.assertFalse(model.__class__.__name__.endswith("Analyzer"))

        cfg = BlockTypeCarryConfig(block_b=5, carry_d=2)
        self.assertEqual(cfg.block_b, 5)
        with self.assertRaises(ValueError):
            BlockTypeCarryConfig(block_b=1)
        with self.assertRaises(ValueError):
            BlockTypeCarryConfig(carry_d=0)
        with self.assertRaises(ValueError):
            BlockTypeCarryConfig(eps_grid=())
        with self.assertRaises(ValueError):
            BlockTypeCarryConfig(max_ram_mb=-1.0)

        self.assertEqual(negbin_type_weight_frac(2, 1, 1), Fraction(0))
        self.assertEqual(negbin_type_weight_frac(2, 2, 1), Fraction(1, 4))
        tail_sum = sum(map(lambda s: negbin_type_weight_frac(2, s, 1), range(2, 30)), Fraction(0))
        self.assertGreater(tail_sum, Fraction(999999, 1000000))
        self.assertAlmostEqual(negbin_type_weight_float(2, 4, 1.0), float(negbin_type_weight_frac(2, 4, 1)), places=14)
        self.assertAlmostEqual(typical_block_gamma(1.0), 2.0, places=12)
        self.assertAlmostEqual(typical_block_gamma(2.0), 4.0 / 3.0, places=12)

        rates = dict(map(lambda s: (s.name, block_type_collision_rate(s.prime_p, s.alpha)), CANONICAL_FOUR_REGIME_SPECS))
        self.assertGreater(rates["p3_a1"], 0.0)
        self.assertGreater(rates["p5_twin"], 0.0)
        self.assertLess(rates["p3_a2"], 0.0)
        self.assertLess(rates["p5_a1"], 0.0)

        ctrl = sb677_cascade_carry_control(3, 2)
        self.assertAlmostEqual(ctrl["carry_supp_frac"], 1.0 / 9.0, places=14)
        self.assertAlmostEqual(ctrl["e2_carry"], 9.0, places=14)
        self.assertAlmostEqual(ctrl["e2_stat_d"], 1.5 * (10099.0 / 10000.0), places=12)
        self.assertEqual(ctrl["pigeonhole_lb"], 0.0)
        self.assertEqual(ctrl["exact_conv_min"], 0.0)

    def test_exact_two_block_identity_and_dp_partition_of_unity(self) -> None:
        id_p3 = verify_two_block_carry_identity_frac(3, block_b=2, carry_d=1, s1=4, s2=2)
        id_p5 = verify_two_block_carry_identity_frac(5, block_b=2, carry_d=1, s1=4, s2=2)
        self.assertTrue(bool(id_p3["passed"]))
        self.assertEqual(int(id_p3["mismatches"]), 0)
        self.assertTrue(bool(id_p5["passed"]))
        self.assertEqual(int(id_p5["mismatches"]), 0)

        counts = exact_block_dp_counts_frac(3, 2, 10, 2)
        tot_s6 = sum(map(lambda kv: kv[1], filter(lambda kv: kv[0][1] == 6, counts.items())))
        self.assertEqual(tot_s6, 5)
        model = BlockTypeCarryConvolutionModel()
        oracle = model.exact_fraction_oracle(CANONICAL_FOUR_REGIME_SPECS[0], level_m=2)
        self.assertTrue(bool(oracle["passed"]))
        self.assertTrue(bool(oracle["two_block_identity_ok"]))
        self.assertTrue(bool(oracle["partition_of_unity_ok"]))

    def test_untruncated_carry_matrix_fft_parity_and_covering(self) -> None:
        if not HAS_NUMPY:
            return
        with self.assertRaises(MemoryError):
            exact_untruncated_carry_matrix_np(3, 14, 2, 1.0, RamBudgetSpec(max_ram_mb=16.0))
        with self.assertRaises(MemoryError):
            exact_block_dp_counts_np(3, 3, 20, 12, RamBudgetSpec(max_ram_mb=16.0))

        # Exact b=1, u=5 mod 9 check: 32/63 for alpha = 1.0.
        nu_1, col_1 = exact_untruncated_carry_matrix_np(3, 1, 1, 1.0)
        p_vec_1 = (nu_1 * col_1[None, :]).reshape(9)
        self.assertAlmostEqual(float(np.sum(p_vec_1)), 1.0, places=13)
        self.assertAlmostEqual(float(p_vec_1[5]), 32.0 / 63.0, places=13)

        # Exact r-conditioned marginal parity and b < d guard.
        nu_r, p_ur = exact_r_carry_weights_np(3, 2, 1, 1.0)
        nu_m, col_m = exact_untruncated_carry_matrix_np(3, 2, 1, 1.0)
        mat_r = np.sum(nu_r * p_ur[:, None, :], axis=0)
        self.assertLess(float(np.max(np.abs(mat_r - nu_m * col_m[None, :]))), 1e-12)
        diag_bd = BlockTypeCarryConvolutionModel().vectorised_diagnostics(
            CANONICAL_FOUR_REGIME_SPECS[0], 2, RamBudgetSpec(max_ram_mb=256.0), carry_d=2
        )
        self.assertIn("e2_r_avg_at_coldest", diag_bd)
        self.assertGreater(float(diag_bd["e2_r_avg_at_coldest"]), 1.0)

        # Punctured-lift parity against iterated q1_fwd_step_np.
        def _check_parity(p_val: int, b_lvl: int, alpha: float) -> None:
            lam = (float(p_val) ** (alpha - 1.0)) / (2.0 ** alpha - 1.0)
            h0 = np.zeros(p_val, dtype=np.float64)
            h0[1:] = 1.0
            h_cur = h0
            for_steps = tuple(range(2, b_lvl + 2))
            h_ref = __import__("functools").reduce(
                lambda acc, lvl: q1_fwd_step_np(p_val, lvl, acc, alpha, lam),
                for_steps,
                h_cur,
            )
            nu_c, col_m = exact_untruncated_carry_matrix_np(p_val, b_lvl, 1, alpha)
            self.assertAlmostEqual(float(np.sum(col_m)), 1.0, places=12)
            mat = nu_c * col_m[None, :]
            punct = (float(p_val ** b_lvl) * (col_m[None, :] - mat)).reshape(p_val ** (b_lvl + 1))
            live = (np.arange(p_val ** (b_lvl + 1)) % p_val) != 0
            err = float(np.max(np.abs(punct[live] - h_ref[live])))
            self.assertLess(err, 1e-11)

        _check_parity(3, 2, 1.0)
        _check_parity(3, 3, 1.0)
        _check_parity(5, 2, 0.65091864)

        # Covering bounds on uniform vs Dirac carry laws.
        unif = np.full(9, 1.0 / 9.0, dtype=np.float64)
        dirac = np.zeros(9, dtype=np.float64)
        dirac[0] = 1.0
        cov_u = evaluate_carry_convolution_covering_np(unif, unif, 3, 2)
        cov_d = evaluate_carry_convolution_covering_np(dirac, dirac, 3, 2)
        self.assertAlmostEqual(cov_u["exact_conv_min"], 1.0, places=12)
        self.assertAlmostEqual(cov_u["l2_conv_lb"], 1.0, places=12)
        self.assertAlmostEqual(cov_d["carry_supp_frac"], 1.0 / 9.0, places=12)
        self.assertEqual(cov_d["pigeonhole_lb"], 0.0)
        self.assertAlmostEqual(cov_d["exact_conv_min"], 0.0, places=12)

    def test_blocktype_carry_four_regime_verifier_and_cli(self) -> None:
        model = BlockTypeCarryConvolutionModel()
        verdict = FourRegimeVerifier().verify_model(model, p3_level=3, p5_level=2)
        self.assertTrue(verdict.passed)
        self.assertTrue(verdict.separated)
        self.assertTrue(verdict.all_oracles_passed)
        self.assertFalse(verdict.collatz_conjecture_closed)
        if HAS_SYMPY:
            self.assertTrue(bool(verdict.results[0].symbolic["negbin_sum_ok"]))
            self.assertTrue(bool(verdict.results[0].symbolic["sanov_identity_ok"]))
            self.assertTrue(bool(verdict.results[0].symbolic["two_block_affine_ok"]))

        proc = subprocess.run(
            [
                sys.executable,
                str(_TOOLS_PATH / "cbr.py"),
                "lab",
                "disjoint-blocktype-carry-probe",
                "--p3-b-list",
                "4,5",
                "--p5-b-list",
                "3",
                "--carry-d",
                "1",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        obj = json.loads(proc.stdout)
        self.assertEqual(obj["model_name"], "blocktype_carry_convolution_q1")
        self.assertEqual(int(obj["carry_d"]), 1)
        self.assertTrue(bool(obj["unfrozen_vs_frozen_separated"]))
        self.assertFalse(bool(obj["collatz_conjecture_closed"]))
        self.assertLess(float(obj["max_parity_err"]), 1e-11)


# APAF Bioinformatics | test_disjoint_blocktype_carry_model.py | Approved | 2026-12-26
