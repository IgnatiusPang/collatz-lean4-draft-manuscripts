"""Dual-interpreter pure-stdlib zero-loop unit tests for Round 13 Witt/Dwork/formal groups."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

import collatz_cbr as cbr
from collatz_cbr.cli import main as cbr_main


class TestWittDworkFormalGroup(unittest.TestCase):
    """Exact verification tests for `K1`--`K7`, Witt vectors, Dwork exp, and formal groups."""

    def test_witt_dwork_fg_symbolic_k1_k7(self) -> None:
        sym = cbr.WittDworkFormalGroupSymbolicEngine.run(horizon_l=10)
        self.assertEqual(sym["exact_viols"], 0)
        self.assertEqual(sym["k1_witt_viols"], 0)
        self.assertEqual(sym["k2_dwork_viols"], 0)
        self.assertEqual(sym["k3_fg_viols"], 0)
        self.assertEqual(sym["k4_compl_viols"], 0)
        self.assertEqual(sym["k5_pdiv_viols"], 0)
        self.assertTrue(sym["k6_wrap_breaks_cov"])
        self.assertTrue(sym["k2d_mod4_mirage_verified"])
        self.assertTrue(sym["positive_controls_ok"])
        self.assertTrue(sym["foil2_separated"])
        self.assertTrue(sym["foil3_mod3_separated"])

    def test_witt_dwork_fg_exact_ops(self) -> None:
        # 2-typical Witt sums and Collatz mod-2 reduction up to k = 14.
        s_14 = cbr.witt2_collatz_step_int(27, 3, 1, 14)
        self.assertEqual(len(s_14), 14)
        self.assertEqual(s_14[0] & 1, (3 * 27 + 1) & 1)
        self.assertEqual(cbr.witt2_carry_defect_profile(703, 3, 1, 10)["mod2_viols"], 0)
        self.assertEqual(cbr.witt2_collatz_multilinear_coeffs(3, 1, 6)["roundtrip_viols"], 0)
        w5 = cbr.witt5_coords_and_ghost(703, 4)
        self.assertEqual(w5["recon_viols"], 0)
        self.assertTrue(w5["differs_from_base5"])

        # Dwork splitting and formal-group series checks.
        self.assertEqual(cbr.dwork_theta_eval(7, 2, 12), cbr.dwork_theta_series_eval(7, 2, 12))
        self.assertEqual(cbr.dwork_theta_eval(5, 3, 8), cbr.dwork_theta_series_eval(5, 3, 8))
        self.assertEqual(cbr.dwork_theta_eval(3, 5, 6), cbr.dwork_theta_series_eval(3, 5, 6))
        self.assertEqual(cbr.elliptic_17a1_series(10)[1], (1, 1, 0, 1, 3, 0, -3, 5, 6, -17))
        self.assertEqual(
            (cbr.iwasawa_log_p(3 * 11, 5, 6) - cbr.iwasawa_log_p(3, 5, 6) - cbr.iwasawa_log_p(11, 5, 6)) % (5 ** 6),
            0,
        )
        self.assertNotEqual(cbr.formal_group_step_discrepancies(27, 3, 1, "Elliptic_17a1", 3, 8)["d_step"], 0)

    def test_witt_dwork_fg_cli_json_smoke(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cbr_main([
                "lab", "witt-dwork-formal-group", "--mode", "all",
                "--max-k", "8", "--min-l", "6", "--max-l", "10", "--max-b", "10", "--json",
            ])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["domain"], "witt_dwork_formal_group_analysis")
        self.assertEqual(payload["exact_viols"], 0)
        self.assertEqual(payload["k1_witt_viols"], 0)
        self.assertEqual(payload["k2_dwork_viols"], 0)
        self.assertEqual(payload["k3_fg_viols"], 0)
        self.assertEqual(payload["k4_compl_viols"], 0)
        self.assertEqual(payload["k5_pdiv_viols"], 0)
        self.assertTrue(payload["k6_wrap_breaks_cov"])
        self.assertTrue(payload["positive_controls_ok"])
        self.assertTrue(payload["foil2_separated"])
        self.assertTrue(payload["foil3_mod3_separated"])
        self.assertFalse(payload["collatz_conjecture_closed"])
        self.assertIn(payload["verdict"], ("KILLED_FULL_FOIL_MATRIX", "CANDIDATE_SURVIVED_AUDIT_REQUIRED"))


# APAF Bioinformatics | test_witt_dwork_formal_group.py | Approved | 2026-12-22
