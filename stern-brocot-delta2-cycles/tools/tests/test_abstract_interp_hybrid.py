"""Dual-interpreter pure-stdlib zero-loop unit tests for Round 14 abstract interpretation & hybrid Cut-SAT."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

import collatz_cbr as cbr
from collatz_cbr.cli import main as cbr_main


class TestAbstractInterpHybrid(unittest.TestCase):
    """Exact verification tests for Octagons, WIC, Karr mod 2^k Howell, and hybrid Cut-SAT."""

    def test_abstract_interp_hybrid_symbolic_k1_k7(self) -> None:
        sym = cbr.AbstractInterpSymbolicEngine.run(max_k_karr=5)
        self.assertEqual(sym["exact_viols"], 0)
        self.assertEqual(sym["k1_oct_viols"], 0)
        self.assertEqual(sym["k2_wic_viols"], 0)
        self.assertEqual(sym["k3_karr_viols"], 0)
        self.assertEqual(sym["k4_leak_fix_viols"], 0)
        self.assertTrue(sym["positive_controls_ok"])
        self.assertTrue(sym["foil2_separated"])
        self.assertTrue(sym["foil3_mod3_separated"])

    def test_abstract_interp_hybrid_exact_ops(self) -> None:
        # Octagon integer tightening catches fractional (4.5, 3.5) and keeps (5, 3).
        d_u = cbr.octagon_top(2)
        d_u = cbr.octagon_add_constraint(d_u, 1, 0, 1, 1, 8)
        d_u = cbr.octagon_add_constraint(d_u, -1, 0, -1, 1, -8)
        d_u = cbr.octagon_add_constraint(d_u, 1, 0, -1, 1, 1)
        d_u = cbr.octagon_add_constraint(d_u, -1, 0, 1, 1, -1)
        self.assertTrue(cbr.octagon_strong_closure(d_u).is_bot)
        d_s = cbr.octagon_top(2)
        d_s = cbr.octagon_add_constraint(d_s, 1, 0, 1, 1, 8)
        d_s = cbr.octagon_add_constraint(d_s, -1, 0, -1, 1, -8)
        d_s = cbr.octagon_add_constraint(d_s, 1, 0, -1, 1, 2)
        d_s = cbr.octagon_add_constraint(d_s, -1, 0, 1, 1, -2)
        d_sc = cbr.octagon_strong_closure(d_s)
        self.assertFalse(d_sc.is_bot)
        self.assertEqual(cbr.octagon_intervals(d_sc), ((5, 5), (3, 3)))

        # Howell mod 8 catches hidden 0 == 2 (mod 8) missed mod 2.
        _, u8 = cbr.howell_form_mod2k(((2, 4, 2), (1, 2, 0)), 2, 3)
        _, s8 = cbr.howell_form_mod2k(((2, 4, 0), (1, 2, 0)), 2, 3)
        _, u2 = cbr.howell_form_mod2k(((2, 4, 2), (1, 2, 0)), 2, 1)
        self.assertTrue(u8)
        self.assertFalse(s8)
        self.assertFalse(u2)

        # Temporal O(L^2) narrowing stays sound on surviving seeds.
        oct_r = cbr.run_temporal_octagon_narrowing(3, 1, 5, 20, dyadic_shell=False)
        self.assertFalse(oct_r["is_bot"])
        self.assertEqual(cbr.verify_intervals_sound_on_orbits(oct_r["lo_by_t"], oct_r["hi_by_t"], 3, 1, (27,), 20), 0)

        # WIC K2a exact 2-adic bit loss and sparse 2-SAT closure.
        wic_r = cbr.run_wrapped_ic_fixpoint_narrowing(3, 1, 5, 8, dyadic_shell=True, init_mod2_k=4)
        self.assertTrue(wic_r["k2a_loss_ok"])
        self.assertEqual(cbr.bit_octagon_sparse_closure(((1, 2), (-1, 2), (-2,)), 2)["status"], "CONFLICT")

    def test_abstract_interp_hybrid_cli_json_smoke(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cbr_main([
                "lab", "abstract-interp-hybrid", "--mode", "all",
                "--maps", "3x+1", "3x-1_exc", "3x+17", "5x+1",
                "--max-b", "3", "--max-k-karr", "4", "--max-narrow-rounds", "2",
                "--max-conflicts", "256", "--json",
            ])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["domain"], "abstract_interp_hybrid_analysis")
        self.assertEqual(payload["exact_viols"], 0)
        self.assertEqual(payload["k1_oct_viols"], 0)
        self.assertEqual(payload["k2_wic_viols"], 0)
        self.assertEqual(payload["k3_karr_viols"], 0)
        self.assertEqual(payload["k4_leak_fix_viols"], 0)
        self.assertEqual(payload["sound_viols"], 0)
        self.assertEqual(payload["false_refutes"], 0)
        self.assertEqual(payload["proof_verify_errors"], 0)
        self.assertTrue(payload["positive_controls_ok"])
        self.assertTrue(payload["foil2_separated"])
        self.assertTrue(payload["foil3_mod3_separated"])
        self.assertFalse(payload["collatz_conjecture_closed"])
        self.assertIn(payload["verdict"], ("KILLED_FULL_FOIL_MATRIX", "CANDIDATE_SURVIVED_AUDIT_REQUIRED"))
        pos_b3 = tuple(filter(lambda r: r["map"] == "3x+1" and r["bits_b"] == 3, payload["narrowing"]["rows"]))
        self.assertEqual(len(pos_b3), 1)
        self.assertTrue(bool(pos_b3[0]["exact_farkas_valid"]))


# APAF Bioinformatics | test_abstract_interp_hybrid.py | Approved | 2026-12-22
