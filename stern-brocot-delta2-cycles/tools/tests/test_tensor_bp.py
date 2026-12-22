"""Dual-interpreter pure-stdlib zero-loop unit tests for Round 7 MPS & Bethe BP."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

import collatz_cbr as cbr
from collatz_cbr.cli import main as cbr_main


class TestTensorBP(unittest.TestCase):
    """Exact verification tests for spatial/temporal MPS, MPO, GAC/WP, and Bethe BP."""

    def test_tensor_bp_symbolic_and_controls(self) -> None:
        sym = cbr.TensorNetworkBPSymbolicEngine.run(horizon_l=8)
        self.assertEqual(sym["k1_compl_viols"], 0)
        self.assertEqual(sym["exact_viols"], 0)
        self.assertTrue(sym["k2_foil2_separated"])
        self.assertTrue(sym["positive_controls_ok"])
        self.assertEqual(sym["bp_controls"]["exact_viols"], 0)

    def test_tensor_bp_mps_and_factor_graph_exact(self) -> None:
        pos_zs = cbr.strict_ballot_survivor_cone(3, 1, 8, 10, excise_cycles=True)
        pos_qs = cbr.zs_to_codewords(pos_zs)
        sp = cbr.spatial_mps_bipartition_spectrum(pos_qs, 7, compute_exact_frac_purity=True)
        sp_c = cbr.spatial_mps_bipartition_spectrum(cbr.complement_code(pos_qs, 7), 7)
        self.assertEqual(sp["exact_viols"], 0)
        self.assertEqual(sp["chis"], sp_c["chis"])
        self.assertAlmostEqual(float(sp["svn_mid"]), float(sp_c["svn_mid"]), places=8)

        fg = cbr.build_collatz_factor_graph(3, 1, 5, 20, dyadic_shell=False, add_v2_runs=True, beta_w=0.0)
        self.assertEqual(cbr.verify_orbit_satisfies_factor_graph(fg, 3, 1, 27), 0)
        gac = cbr.run_factor_graph_gac_wp(fg)
        self.assertFalse(gac["gac_unsat"])
        bp = cbr.run_damped_loopy_bp_and_bethe(fg, damping=0.5, max_iters=30, init_mode="uniform")
        self.assertNotEqual(bp["bp_status"], "CONVERGED_UNSAT_GAC")

    def test_tensor_bp_cli_json_smoke(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cbr_main([
                "lab", "tensor-bp", "--mode", "all",
                "--max-b-mps", "8", "--max-b-bp", "4", "--bp-iters", "40", "--json",
            ])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["domain"], "tensor_network_bp_analysis")
        self.assertEqual(payload["exact_viols"], 0)
        self.assertEqual(payload["spatial_compl_viols"], 0)
        self.assertEqual(payload["post_b_k3_viols"], 0)
        self.assertEqual(payload["factor_orbit_viols"], 0)
        self.assertEqual(payload["false_refutes"], 0)
        self.assertFalse(payload["collatz_conjecture_closed"])
        self.assertIn(payload["verdict"], ("KILLED_FULL_FOIL_MATRIX", "CANDIDATE_SURVIVED_AUDIT_REQUIRED"))


# APAF Bioinformatics | test_tensor_bp.py | Approved | 2026-12-22
