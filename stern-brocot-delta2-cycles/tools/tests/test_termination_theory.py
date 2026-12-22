"""Dual-interpreter pure-stdlib zero-loop unit tests for Round 6 termination theory."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

import collatz_cbr as cbr
from collatz_cbr.cli import main as cbr_main


class TestTerminationTheory(unittest.TestCase):
    """Exact verification tests for MLRF/NRF, SCT closure, and Parikh/Presburger VASS."""

    def test_termination_theory_symbolic_controls_and_k1_k6(self) -> None:
        sym = cbr.TerminationTheorySymbolicEngine().run(max_m=24, max_depth=4)
        self.assertEqual(sym["k1_expanding_ray_viols"], 0)
        self.assertEqual(sym["k2_scaling_ghost_viols"], 0)
        self.assertEqual(sym["k6_a3_iso_viols"], 0)
        self.assertTrue(sym["k6_foil2_separated"])
        self.assertTrue(sym["sct_controls_ok"])
        self.assertTrue(sym["bg_controls_ok"])
        self.assertEqual(sym["exact_viols"], 0)

    def test_termination_theory_sct_and_vass_exact(self) -> None:
        cfg = cbr.TerminationTheoryConfig(mode="sct", max_m=12, max_depth=2, max_k=2, seed=42)
        res_sct = cbr.TerminationTheoryAnalyzer().run(cfg)
        self.assertEqual(res_sct["exact_viols"], 0)
        self.assertEqual(res_sct["sct_soundness_viols"], 0)
        self.assertTrue(res_sct["foil2_separated"])
        self.assertFalse(res_sct["collatz_conjecture_closed"])

        cfg_v = cbr.TerminationTheoryConfig(mode="vass", max_m=12, max_depth=2, max_k=2, seed=42)
        res_v = cbr.TerminationTheoryAnalyzer().run(cfg_v)
        self.assertEqual(res_v["exact_viols"], 0)
        self.assertTrue(res_v["foil2_separated"])
        self.assertEqual(len(res_v["pillar3_vass"]["strat_srs_rows"]), 6)

    def test_termination_theory_cli_json_smoke(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cbr_main([
                "lab", "termination-theory", "--mode", "all",
                "--max-m", "12", "--max-depth", "2", "--max-k", "2", "--json",
            ])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["domain"], "termination_theory_analysis")
        self.assertEqual(payload["exact_viols"], 0)
        self.assertEqual(payload["sct_soundness_viols"], 0)
        self.assertFalse(payload["collatz_conjecture_closed"])
        self.assertIn(payload["verdict"], ("KILLED_FULL_FOIL_MATRIX", "CANDIDATE_SURVIVED_AUDIT_REQUIRED"))


# APAF Bioinformatics | test_termination_theory.py | Approved | 2026-12-22
