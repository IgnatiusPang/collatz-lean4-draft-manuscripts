"""Unit tests for Overnight W02 sliding-window integer-hull horizon modules."""

from __future__ import annotations

import json
import subprocess
import sys
import unittest
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parents[1]
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr.wall1_lab.sliding_window_int_hull import (
    SlidingWindowIntHullAnalyzer,
    SlidingWindowIntHullConfig,
    audit_k_equals_b_escape_scaling,
    cone_survivors_exact,
)
from collatz_cbr.wall1_lab.sliding_window_int_hull_ops import (
    HAS_SCIPY,
    propagate_sound_bit_subcube_windows,
    solve_sliding_hull_lp_exact,
    verify_orbit_satisfies_sliding_hull,
)


class TestSlidingWindowIntHull(unittest.TestCase):
    """Fast exactness, soundness, and CLI smoke tests for W02."""

    def test_exact_b3_b4_unsat_and_bitswap_phantom(self) -> None:
        if not HAS_SCIPY:
            self.skipTest("scipy unavailable")
        r3_k1 = solve_sliding_hull_lp_exact(3, 1, 3, 7, 1, time_limit=15.0)
        r3_k2 = solve_sliding_hull_lp_exact(3, 1, 3, 7, 2, time_limit=15.0)
        self.assertEqual(r3_k1["status"], "SAT_EXACT_LP")
        self.assertEqual(r3_k2["status"], "UNSAT_EXACT_LP_FARKAS")
        self.assertTrue(r3_k2["farkas_ok"])

        r4_k2 = solve_sliding_hull_lp_exact(3, 1, 4, 7, 2, time_limit=15.0)
        r4_k3 = solve_sliding_hull_lp_exact(3, 1, 4, 7, 3, time_limit=15.0)
        self.assertEqual(r4_k2["status"], "SAT_EXACT_LP")
        self.assertGreater(r4_k2["n_bitswap_events"], 0)
        self.assertEqual(r4_k3["status"], "UNSAT_EXACT_LP_FARKAS")
        self.assertTrue(r4_k3["farkas_ok"])

    def test_sat_controls_preserved_zero_violations(self) -> None:
        # 3x-1_raw at x0=1 and x0=5, 3x+1_sat at x0=15 (L=6).
        self.assertEqual(verify_orbit_satisfies_sliding_hull(3, -1, 7, 3, 1, excise_cycles=False), 0)
        self.assertEqual(verify_orbit_satisfies_sliding_hull(3, -1, 7, 4, 5, excise_cycles=False), 0)
        self.assertEqual(verify_orbit_satisfies_sliding_hull(3, 1, 6, 3, 15, excise_cycles=False), 0)
        if HAS_SCIPY:
            rs = solve_sliding_hull_lp_exact(3, -1, 4, 7, 3, excise_cycles=False, time_limit=15.0)
            self.assertEqual(rs["status"], "SAT_EXACT_LP")

    def test_sound_subcube_propagation_sound_bounds(self) -> None:
        p3 = propagate_sound_bit_subcube_windows(3, 1, 3, 7, 7, excise_cycles=False, dyadic_shell=False)
        self.assertEqual(p3["status"], "UNSAT_SUBCUBE")
        p5 = propagate_sound_bit_subcube_windows(3, 1, 5, 59, 16, excise_cycles=False, dyadic_shell=True)
        self.assertFalse(p5["any_widened"])
        self.assertIn(p5["status"], ("SURVIVED_EXACT", "UNSAT_SUBCUBE"))
        # Soundness check: true 3x+1@27 orbit up to L=10 must never be pruned.
        p_sat = propagate_sound_bit_subcube_windows(3, 1, 5, 10, 4, excise_cycles=False, dyadic_shell=False)
        self.assertNotEqual(p_sat["status"], "UNSAT_SUBCUBE")

    def test_extra_poles_and_b8_k8_escape(self) -> None:
        survs = cone_survivors_exact(3, 5, 7, 27, True, False, frozenset((123, 187)))
        self.assertEqual(len(survs), 0)
        if HAS_SCIPY:
            esc = audit_k_equals_b_escape_scaling(max_escape_b=8, time_limit=5.0)
            self.assertTrue(esc["b_ge_8_escaped"])
            b8_row = next(filter(lambda r: r["bits_b"] == 8, esc["rows"]))
            self.assertEqual(b8_row["status"], "ESCAPED")
            self.assertGreaterEqual(b8_row["esc_mass"], 0.99)

    def test_sliding_window_analyzer_smoke_and_cli_json(self) -> None:
        cfg = SlidingWindowIntHullConfig(max_b=4, time_limit=15.0, maps=("3x+1", "3x-1_exc"))
        res = SlidingWindowIntHullAnalyzer(cfg).run_all()
        self.assertEqual(res["domain"], "sliding_window_int_hull")
        self.assertEqual(res["false_refutes"], 0)
        self.assertEqual(res["sound_viols"], 0)
        self.assertFalse(res["collatz_conjecture_closed"])

        proc = subprocess.run(
            [sys.executable, str(TOOLS_DIR / "cbr.py"), "lab", "sliding-window-int-hull", "--max-b", "3", "--maps", "3x+1", "--json"],
            capture_output=True,
            text=True,
            check=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["probe"], "sliding-window-int-hull")
        self.assertEqual(payload["metrics"]["false_refutes"], 0)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_sliding_window_int_hull.py | Approved | 2026-12-23
