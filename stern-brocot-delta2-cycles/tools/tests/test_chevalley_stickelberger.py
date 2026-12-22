"""Dual-interpreter pure-stdlib zero-loop unit tests for Round 11 Ax-Katz & Stickelberger."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

import collatz_cbr as cbr
from collatz_cbr.cli import main as cbr_main


class TestChevalleyStickelberger(unittest.TestCase):
    """Exact verification tests for `K1`--`K7`, Ax-Katz transforms, and Stickelberger identities."""

    def test_chevalley_stickelberger_symbolic_k1_k7(self) -> None:
        sym = cbr.ChevalleyStickelbergerSymbolicEngine.run()
        self.assertEqual(sym["exact_viols"], 0)
        self.assertEqual(sym["k1_ak_viols"], 0)
        self.assertEqual(sym["k2_wrap_compl_viols"], 0)
        self.assertEqual(sym["k3_stick_viols"], 0)
        self.assertEqual(sym["k4_refl_viols"], 0)
        self.assertEqual(sym["k5_odd_c_viols"], 0)
        self.assertEqual(sym["k6_nonbool_viols"], 0)
        self.assertTrue(sym["k5_z_breaks_211_cov"])
        self.assertTrue(sym["positive_controls_ok"])
        self.assertTrue(sym["foil2_separated"])

    def test_chevalley_stickelberger_exact_ops(self) -> None:
        self.assertEqual(cbr.vp_int(72, 2), 3)
        self.assertEqual(cbr.vp_int(72, 3), 2)
        self.assertEqual(cbr.min_base_p_digits(1 << 13, 3), 9)
        self.assertEqual(cbr.min_base_p_digits(1 << 13, 5), 6)
        self.assertEqual(cbr.min_base_p_digits(1 << 13, 7), 5)

        # Planted affine subspace triggers Stickelberger bound >= 1 (p=5, codim=1) with 0 violations.
        cube, cnt = cbr.planted_affine_subspace_cube(5, 3, codim=1)
        coeffs = cbr.fp_poly_transform(cube, 5, 3)
        self.assertEqual(cbr.verify_fp_poly_transform_roundtrip(cube, coeffs, 5, 3, n_samples=25), 0)
        ak = cbr.fp_poly_degree_and_ax_katz(coeffs, 5, 3, cnt)
        self.assertEqual(ak["ak_bound_viols"], 0)
        self.assertEqual(ak["mu_stick"], 1)
        self.assertEqual(ak["vp_count"], 2)
        # p=2, m=6, codim=2 gives mu_stick == 2 and vp_count == 4.
        cube2, cnt2 = cbr.planted_affine_subspace_cube(2, 6, codim=2)
        ak2 = cbr.fp_poly_degree_and_ax_katz(cbr.fp_poly_transform(cube2, 2, 6), 2, 6, cnt2)
        self.assertEqual(ak2["ak_bound_viols"], 0)
        self.assertEqual(ak2["mu_stick"], 2)
        self.assertEqual(ak2["vp_count"], 4)

        # Balanced mod-3 counts give exact zero in Eisenstein ring without division errors.
        ez = cbr.eisenstein_reduce_exp_sum((4, 4, 4), 3, 1)
        self.assertTrue(ez["is_exact_zero"])
        self.assertIsNone(ez["v_pi"])

        # Stickelberger Gauss-sum congruences and Teichmuller filtration depth.
        self.assertEqual(cbr.verify_stickelberger_gauss_identities(5, (2, 1, 3, 0, 4), prec_k=4)["stick_viols"], 0)
        self.assertEqual(cbr.verify_stickelberger_gauss_identities(7, (1, 0, 2, 5, 3, 1, 4), prec_k=4)["stick_viols"], 0)
        # Non-trivial Teichmuller moments mod 5.
        tc = cbr.teichmuller_character_valuations((0, 3, 1, 4, 2), 5, prec_k=6)
        self.assertEqual(len(tc["vp_by_a"]), 4)
        self.assertGreaterEqual(int(tc["filtration_depth_hp"]), 0)

        # Binomial mod-16 random sampler keeps subset inside odd [1, 2^B).
        pos_zs = cbr.strict_ballot_survivor_cone(3, 1, 8, 10, excise_cycles=True)
        b_zs = cbr.sample_mod16_binom_random_cone(pos_zs, 8, seed=19)
        self.assertTrue(all(map(lambda z: (z & 1) == 1 and 1 <= z < 256, b_zs)))

    def test_chevalley_stickelberger_cli_json_smoke(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cbr_main([
                "lab", "chevalley-stickelberger", "--mode", "all",
                "--max-b", "10", "--min-l", "6", "--max-l", "10", "--json",
            ])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["domain"], "chevalley_stickelberger_analysis")
        self.assertEqual(payload["exact_viols"], 0)
        self.assertEqual(payload["ak_bound_viols"], 0)
        self.assertEqual(payload["k1_ak_viols"], 0)
        self.assertEqual(payload["k2_wrap_compl_viols"], 0)
        self.assertEqual(payload["k3_stick_viols"], 0)
        self.assertEqual(payload["k4_refl_viols"], 0)
        self.assertEqual(payload["k5_odd_c_viols"], 0)
        self.assertEqual(payload["k6_nonbool_viols"], 0)
        self.assertTrue(payload["positive_controls_ok"])
        self.assertTrue(payload["foil2_separated"])
        self.assertFalse(payload["collatz_conjecture_closed"])
        self.assertIn(payload["verdict"], ("KILLED_FULL_FOIL_MATRIX", "CANDIDATE_SURVIVED_AUDIT_REQUIRED"))


# APAF Bioinformatics | test_chevalley_stickelberger.py | Approved | 2026-12-22
