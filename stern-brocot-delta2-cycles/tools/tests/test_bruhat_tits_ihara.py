"""Dual-interpreter pure-stdlib zero-loop unit tests for Round 12 Bruhat-Tits & Ihara zeta."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

import collatz_cbr as cbr
from collatz_cbr.cli import main as cbr_main


class TestBruhatTitsIhara(unittest.TestCase):
    """Exact verification tests for `K1`--`K7`, Bruhat-Tits drifts, and Hashimoto/Ihara identities."""

    def test_bruhat_tits_ihara_symbolic_k1_k7(self) -> None:
        sym = cbr.BruhatTitsIharaSymbolicEngine.run()
        self.assertEqual(sym["exact_viols"], 0)
        self.assertEqual(sym["k1_conj_viols"], 0)
        self.assertEqual(sym["k2_borel_viols"], 0)
        self.assertEqual(sym["k3_iso_viols"], 0)
        self.assertEqual(sym["k4_bass_viols"], 0)
        self.assertEqual(sym["k5_twist_viols"], 0)
        self.assertTrue(sym["k6_wrap_breaks_cov"])
        self.assertTrue(sym["positive_controls_ok"])
        self.assertTrue(sym["foil2_separated"])
        self.assertTrue(sym["foil3_mod3_separated"])

    def test_bruhat_tits_ihara_exact_ops(self) -> None:
        # Conjugacy D_c^{-1} M_{3,c,v} D_c == M_{3,1,v} and parabolic commutator audit.
        m_neg = cbr.syracuse_pgl2_matrix(3, -1, 2)
        m_pos = cbr.syracuse_pgl2_matrix(3, 1, 2)
        self.assertEqual(cbr.pgl2_conjugate_diag_c(m_neg, -1), m_pos)
        self.assertEqual(cbr.bt_commutator_audit(3, 1, 1, 3)["comm_viols"], 0)
        self.assertEqual(cbr.bt_commutator_audit(3, 9, 2, 4)["comm_viols"], 0)

        # Syracuse orbit Bruhat-Tits drift checks (3x+1@27 vs 5x+1@7).
        o3 = cbr.syracuse_orbit_bt_trajectory(3, 1, 27, max_syr_steps=20)
        o5 = cbr.syracuse_orbit_bt_trajectory(5, 1, 7, max_syr_steps=20)
        self.assertEqual(o3["exact_viols"], 0)
        self.assertEqual(o5["exact_viols"], 0)
        self.assertAlmostEqual(float(o3["t3_drift_rate"]), 1.0)
        self.assertAlmostEqual(float(o5["t3_drift_rate"]), 0.0)

        # Quotient graph isomorphism laws and exact integer Hashimoto traces.
        self.assertTrue(cbr.verify_debruijn_parity_isomorphism(5, 1, 5))
        self.assertTrue(cbr.verify_phi_c_digraph_isomorphism(3, -1, 36))
        self.assertFalse(cbr.verify_phi_c_digraph_isomorphism(3, 9, 27))
        tr3 = cbr.directed_hashimoto_traces_exact(cbr.build_modq_collatz_digraph(3, 1, 16), k_max=6)
        tr5 = cbr.directed_hashimoto_traces_exact(cbr.build_modq_collatz_digraph(5, 1, 16), k_max=6)
        self.assertEqual(tr3, tr5)

        # Bass-Ihara determinant and planted positive controls.
        bass = cbr.verify_bass_ihara_identity_exact(cbr.build_modq_collatz_digraph(3, 1, 12), 12)
        self.assertLess(float(bass["bass_err"]), 1e-10)
        self.assertTrue(bool(cbr.build_planted_ihara_controls()["positive_controls_ok"]))

    def test_bruhat_tits_ihara_cli_json_smoke(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cbr_main([
                "lab", "bruhat-tits-ihara", "--mode", "all",
                "--max-q", "36", "--min-l", "6", "--max-l", "10", "--max-b", "10", "--json",
            ])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["domain"], "bruhat_tits_ihara_analysis")
        self.assertEqual(payload["exact_viols"], 0)
        self.assertEqual(payload["k1_conj_viols"], 0)
        self.assertEqual(payload["k2_borel_viols"], 0)
        self.assertEqual(payload["k3_iso_viols"], 0)
        self.assertEqual(payload["k4_bass_viols"], 0)
        self.assertEqual(payload["k5_twist_viols"], 0)
        self.assertTrue(payload["positive_controls_ok"])
        self.assertTrue(payload["foil2_separated"])
        self.assertTrue(payload["foil3_mod3_separated"])
        self.assertFalse(payload["collatz_conjecture_closed"])
        self.assertIn(payload["verdict"], ("KILLED_FULL_FOIL_MATRIX", "CANDIDATE_SURVIVED_AUDIT_REQUIRED"))


# APAF Bioinformatics | test_bruhat_tits_ihara.py | Approved | 2026-12-22
