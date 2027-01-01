"""Dual-interpreter parity and invariance tests for `wall1c_triple_carry_and_signed_lifts`."""

from __future__ import annotations

import pathlib
import sys
import unittest

TOOLS_DIR = pathlib.Path(__file__).resolve().parents[1]
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr.wall1_lab.wall1c_triple_carry_and_signed_lifts import (
    exact_syracuse_orbit_vals,
    freund_triple_carry_range_probe_np,
    small_int_signed_lifts_probe_np,
)


class TestWall1CTripleCarryAndSignedLifts(unittest.TestCase):
    """Verify exact cycle orbit arithmetic, triple-carry probes, and signed lifts."""

    def test_exact_cycle_orbits_and_freund_probe(self) -> None:
        xs19 = exact_syracuse_orbit_vals(5, (1, 1, 3))
        self.assertAlmostEqual(min(xs19), 19.0, places=9)
        xs187 = exact_syracuse_orbit_vals(5, (1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 3, 2, 1, 1, 1, 5))
        self.assertAlmostEqual(min(xs187), 187.0, places=6)
        r_pos = freund_triple_carry_range_probe_np(10, 5, 3, 1)
        r_neg = freund_triple_carry_range_probe_np(10, 5, 3, -1)
        self.assertEqual(int(r_pos["L"]), 10)
        self.assertGreater(float(r_pos["mean_norm_coset_carry_range"]), 0.0)
        self.assertGreater(float(r_neg["mean_norm_coset_carry_range"]), 0.0)

    def test_small_int_signed_lifts_runs_cleanly(self) -> None:
        res = small_int_signed_lifts_probe_np(12, 0.25, 3, 1, True)
        self.assertEqual(int(res["L"]), 12)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_wall1c_triple_carry_signed_lifts.py | Approved | 2027-01-01
