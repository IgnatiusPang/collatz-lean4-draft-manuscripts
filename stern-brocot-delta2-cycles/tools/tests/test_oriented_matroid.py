"""Dual-interpreter pure-stdlib zero-loop unit tests for Round 8 oriented matroids & chirotopes."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

import collatz_cbr as cbr
from collatz_cbr.cli import main as cbr_main


class TestOrientedMatroid(unittest.TestCase):
    """Exact verification tests for chirotopes, GP syzygies, QQ cocircuits, and sign elimination."""

    def test_oriented_matroid_symbolic_and_k1_k5_controls(self) -> None:
        sym = cbr.OrientedMatroidSymbolicEngine.run(max_b=4)
        self.assertEqual(sym["exact_viols"], 0)
        self.assertEqual(sym["gp_axiom_viols"], 0)
        self.assertEqual(sym["ortho_viols"], 0)
        self.assertEqual(sym["sound_viols"], 0)
        self.assertTrue(sym["k1_sat_no_pos_cocirc"])
        self.assertTrue(sym["k2_collapse"]["k2_confirmed"])
        self.assertTrue(sym["k3_synthetic_gp_caught"])
        self.assertTrue(sym["k3_lv_1flip_caught"])
        self.assertTrue(sym["k4_c_in_pos1_eq_17"])
        self.assertEqual(sym["k4_reorient_viols"], 0)
        self.assertTrue(sym["foil2_separated"])
        self.assertTrue(sym["positive_controls_ok"])

    def test_oriented_matroid_chirotope_gp_and_sign_elim_exact(self) -> None:
        arr = cbr.build_compact_carry_ballot_arrangement(3, 1, 4, 7, dyadic_shell=False)
        self.assertEqual(arr["gp_axiom_viols"], 0)
        self.assertEqual(arr["ortho_viols"], 0)
        self.assertEqual(arr["cfg1a_reorient_viols"], 0)
        self.assertTrue(arr["lv_phantom_valid"])
        self.assertTrue(arr["lv_1flip_caught"])

        poly = cbr.build_bit_adder_polytope(3, 1, 3, 6, dyadic_shell=False)
        eq_i, ub_i = cbr.poly_to_exact_int_rows(poly)
        self.assertEqual(cbr.verify_orbit_satisfies_cocircuits(poly, (), 3, 1, 7), 0)
        prop = cbr.run_om_complementary_prop(eq_i, ub_i, int(poly["n_vars"]), {})
        self.assertNotEqual(prop["status"], "CONFLICT")
        rr = cbr.exact_qq_rref_and_nullspace(
            tuple(map(lambda r: r[0] + (((int(poly["n_vars"]), -r[1]),) if r[1] != 0 else ()), eq_i)),
            int(poly["n_vars"]) + 1,
            compute_nullspace=False,
        )
        self.assertEqual(rr["rank"], len(eq_i))

    def test_oriented_matroid_cli_json_smoke(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cbr_main([
                "lab", "oriented-matroid", "--mode", "all",
                "--max-b", "4", "--max-nodes", "512", "--json",
            ])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["domain"], "oriented_matroid_analysis")
        self.assertEqual(payload["exact_viols"], 0)
        self.assertEqual(payload["gp_axiom_viols"], 0)
        self.assertEqual(payload["ortho_viols"], 0)
        self.assertEqual(payload["sound_viols"], 0)
        self.assertEqual(payload["false_refutes"], 0)
        self.assertTrue(payload["positive_controls_ok"])
        self.assertTrue(payload["foil2_separated"])
        self.assertFalse(payload["collatz_conjecture_closed"])
        self.assertIn(payload["verdict"], ("KILLED_FULL_FOIL_MATRIX", "CANDIDATE_SURVIVED_AUDIT_REQUIRED"))


# APAF Bioinformatics | test_oriented_matroid.py | Approved | 2026-12-22
