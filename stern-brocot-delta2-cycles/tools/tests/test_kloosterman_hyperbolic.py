"""Dual-interpreter pure-stdlib zero-loop unit tests for Round 10 Kloosterman & hyperbolic sums."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

import collatz_cbr as cbr
from collatz_cbr.cli import main as cbr_main


class TestKloostermanHyperbolic(unittest.TestCase):
    """Exact verification tests for `K1`--`K7`, mod-2^L Kloosterman/Salie, and mod-p hyperbolic sums."""

    def test_kloosterman_hyperbolic_symbolic_k1_k7(self) -> None:
        sym = cbr.KloostermanSymbolicEngine.run(horizon_l=7)
        self.assertEqual(sym["exact_viols"], 0)
        self.assertEqual(sym["k1_rescale_viols"], 0)
        self.assertEqual(sym["k2_parseval_viols"], 0)
        self.assertEqual(sym["k3_free_depth_viols"], 0)
        self.assertEqual(sym["k4_collapse_viols"], 0)
        self.assertEqual(sym["k5_foil3_viols"], 0)
        self.assertEqual(sym["k6_weil_salie_viols"], 0)
        self.assertEqual(sym["fft_vs_direct_viols"], 0)
        self.assertTrue(sym["k5_alpha_covariant"])
        self.assertTrue(sym["k5_z_breaks_cov"])
        self.assertTrue(sym["foil2_separated"])
        self.assertTrue(sym["positive_controls_ok"])

    def test_kloosterman_hyperbolic_exact_2adic_and_modp_ops(self) -> None:
        z8 = cbr.build_strict_ballot_and_stopping_system(3, 1, 8, excise_poles=True)["aper_z"]
        spec_t = cbr.kloosterman_a_spectrum_fft(z8, 2, 8, "trivial")
        spec_s = cbr.kloosterman_a_spectrum_fft(z8, 2, 8, "chi_8")
        self.assertAlmostEqual(abs(spec_t[5] - cbr.kloosterman_eval_pair(z8, 5, 2, 8, "trivial")), 0.0, places=11)
        self.assertAlmostEqual(abs(spec_s[5] - cbr.kloosterman_eval_pair(z8, 5, 2, 8, "chi_8")), 0.0, places=11)
        eq_t = cbr.verify_kloosterman_5050_equipartition(z8, 2, 8, "trivial")
        eq_s = cbr.verify_kloosterman_5050_equipartition(z8, 2, 8, "chi_8")
        self.assertEqual(eq_t["parseval_5050_viols"], 0)
        self.assertEqual(eq_s["parseval_5050_viols"], 0)
        pl = cbr.kloosterman_plancherel_window_pairing(z8, 2, 8, "chi_8", spec_a=spec_s)
        self.assertEqual(pl["plancherel_viols"], 0)

        # Free-depth L = 9 raw annihilation for a + b odd.
        z9_raw = cbr.build_strict_ballot_and_stopping_system(3, 1, 9, excise_poles=False)["raw_z"]
        self.assertLess(abs(cbr.kloosterman_eval_pair(z9_raw, 3, 4, 9, "trivial")), 1e-12)
        self.assertLess(abs(cbr.kloosterman_eval_pair(z9_raw, 3, 4, 9, "chi_8")), 1e-12)

        # Closed-form Salie vanishes on non-squares and matches complete sum on all 8 primes.
        sal = cbr.sympy_verify_salie_identities(cbr.HYPERBOLIC_PRIMES_R10)
        self.assertEqual(sal["weil_viols"], 0)
        self.assertEqual(sal["salie_closed_viols"], 0)
        self.assertEqual(sal["sympy_salie_viols"], 0)
        self.assertLess(abs(cbr.closed_form_salie_modp(1, 2, 5)), 1e-12)

        # Geometric-v_2 Haar baseline and Foil 3 exact Syracuse invariance.
        b_p7 = cbr.syracuse_haar_geom_baseline_modp(1, 2, 1, 7, a_map=3)
        self.assertLess(abs(b_p7), 1.0)
        o1 = cbr.extract_deep_orbit_states(3, 1, 703)
        o9 = cbr.extract_deep_orbit_states(3, 9, 9 * 703)
        self.assertEqual(o1["syr_exact_viols"], 0)
        self.assertEqual(o9["syr_exact_viols"], 0)
        fps = cbr.default_modp_freq_pairs(11)["qr"]
        r1 = cbr.eval_syracuse_step_hyperbolic_modp(o1["syr_pairs"], 3, 1, 11, fps, salie_twist=True)
        r9 = cbr.eval_syracuse_step_hyperbolic_modp(o9["syr_pairs"], 3, 9, 11, fps, salie_twist=True, c_rescale=9)
        self.assertAlmostEqual(float(r1["mean_abs_excess"]), float(r9["mean_abs_excess"]), places=10)

    def test_kloosterman_hyperbolic_cli_json_smoke(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cbr_main([
                "lab", "kloosterman-hyperbolic", "--mode", "all",
                "--min-l", "8", "--max-l", "10", "--json",
            ])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["domain"], "kloosterman_hyperbolic_analysis")
        self.assertEqual(payload["exact_viols"], 0)
        self.assertEqual(payload["k1_rescale_viols"], 0)
        self.assertEqual(payload["k2_parseval_viols"], 0)
        self.assertEqual(payload["k3_free_depth_viols"], 0)
        self.assertEqual(payload["k4_collapse_viols"], 0)
        self.assertEqual(payload["k5_foil3_viols"], 0)
        self.assertEqual(payload["k6_weil_salie_viols"], 0)
        self.assertTrue(payload["positive_controls_ok"])
        self.assertTrue(payload["foil2_separated"])
        self.assertFalse(payload["collatz_conjecture_closed"])
        self.assertIn(payload["verdict"], ("KILLED_FULL_FOIL_MATRIX", "CANDIDATE_SURVIVED_AUDIT_REQUIRED"))


# APAF Bioinformatics | test_kloosterman_hyperbolic.py | Approved | 2026-12-22
