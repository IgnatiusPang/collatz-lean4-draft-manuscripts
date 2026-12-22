"""Dual-interpreter pure-stdlib zero-loop unit tests for Round 9 covering systems & LLL."""

from __future__ import annotations

import contextlib
from fractions import Fraction
import io
import json
import unittest

import collatz_cbr as cbr
from collatz_cbr.cli import main as cbr_main


class TestCoveringSystem(unittest.TestCase):
    """Exact verification tests for covering systems, Korec-Znam, BBMST, LLL, and Shearer."""

    def test_covering_system_symbolic_and_k1_k6_controls(self) -> None:
        sym = cbr.CoveringSystemSymbolicEngine.run(max_l=10)
        self.assertEqual(sym["exact_viols"], 0)
        self.assertEqual(sym["k1_partition_viols"], 0)
        self.assertEqual(sym["k1_odd_c_bijection_viols"], 0)
        self.assertEqual(sym["k2_refl_viols"], 0)
        self.assertTrue(sym["k2_low_window_breaks_sym"])
        self.assertEqual(sym["k3_support_viols"], 0)
        self.assertEqual(sym["k4_zero_mod3_hits"], 0)
        self.assertTrue(sym["k4_mixed_witness_ok"])
        self.assertTrue(sym["k4_mixed_neg_ok"])
        self.assertTrue(sym["erdos_ctrl_ok"])
        self.assertTrue(sym["noncov_ctrl_ok"])
        self.assertEqual(sym["lll_cert_viols"], 0)
        self.assertEqual(sym["shearer_sound_viols"], 0)
        self.assertTrue(sym["foil2_separated"])
        self.assertTrue(sym["positive_controls_ok"])

    def test_covering_system_exact_hough_kz_and_shearer_ops(self) -> None:
        # Unclamped `L = 17` sanity check (must exceed `ExactAdelicPrunedTree`'s `L = 16` clamp!).
        s17 = cbr.build_strict_ballot_and_stopping_system(3, 1, 17, excise_poles=True)
        self.assertTrue(s17["partition_ok"])
        self.assertEqual(len(s17["raw_z"]), 4228)
        self.assertEqual(len(s17["aper_z"]), 4227)
        self.assertIn(17, s17["free_depths"])

        # Prime-implicant irredundant cover exactness on Z/60Z complement.
        res_10 = cbr.build_strict_ballot_and_stopping_system(3, 1, 10, excise_poles=True)["aper_z"]
        empty_m = tuple(map(lambda r: r not in set(map(lambda x: x % 60, res_10)), range(60)))
        pi = cbr.extract_prime_implicant_cover(empty_m, 2, 1, 5)
        self.assertEqual(pi["cover_exact_viols"], 0)
        kz = cbr.audit_korec_znam_constraints(pi["irredundant_cover"], 2, 1, 5, int(pi["empty_count"]))
        self.assertEqual(kz["f_kz"], 8)
        pk = cbr.compute_distinct_modulus_packing(empty_m, pi["pi_by_d"], 2, 1, 5)
        self.assertGreaterEqual(float(pk["rho_dist_res"]), 0.0)
        self.assertLessEqual(float(pk["rho_dist_res"]), 1.0)

        # Asymmetric LLL exact Fraction witness check on a small non-covering graph.
        g = cbr.build_crt_dependency_graph((2, 3, 5))
        lll = cbr.compute_asymmetric_lll_slack((Fraction(1, 5), Fraction(1, 7), Fraction(1, 11)), g["adj_masks"])
        self.assertEqual(lll["lll_cert_viols"], 0)
        self.assertTrue(lll["lll_holds_at_1"])

    def test_covering_system_cli_json_smoke(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cbr_main([
                "lab", "covering-system", "--mode", "all",
                "--min-l", "6", "--max-l", "10", "--json",
            ])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["domain"], "covering_system_analysis")
        self.assertEqual(payload["exact_viols"], 0)
        self.assertEqual(payload["k2_refl_viols"], 0)
        self.assertEqual(payload["cover_exact_viols"], 0)
        self.assertEqual(payload["lll_cert_viols"], 0)
        self.assertEqual(payload["shearer_sound_viols"], 0)
        self.assertTrue(payload["positive_controls_ok"])
        self.assertTrue(payload["foil2_separated"])
        self.assertFalse(payload["collatz_conjecture_closed"])
        self.assertIn(payload["verdict"], ("KILLED_FULL_FOIL_MATRIX", "CANDIDATE_SURVIVED_AUDIT_REQUIRED"))


# APAF Bioinformatics | test_covering_system.py | Approved | 2026-12-22
