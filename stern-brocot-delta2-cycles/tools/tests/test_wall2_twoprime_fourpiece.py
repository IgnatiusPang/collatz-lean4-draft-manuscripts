"""Dual-interpreter parity and foil checks for `wall2_twoprime_fourpiece_probe`."""

from __future__ import annotations

import pathlib
import sys
import unittest

TOOLS_DIR = pathlib.Path(__file__).resolve().parents[1]
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr.wall1_lab.wall2_twoprime_fourpiece_probe import (
    joint_twoprime_exact_stdlib,
    joint_twoprime_fourth_moments_np,
    stewart_yu_vs_abc_four_piece_audit,
)


class TestWall2TwoPrimeFourPiece(unittest.TestCase):
    """Verify exact stdlib vs NumPy parity and foil symmetry invariants."""

    def test_exact_vs_numpy_parity_t8_j3(self) -> None:
        ex = joint_twoprime_exact_stdlib(8, 3, 3, 1)
        np_r = joint_twoprime_fourth_moments_np(8, 3, 3, 1)
        self.assertAlmostEqual(float(ex["mass_ge_J"]), float(np_r["mass_ge_J"]), places=7)
        self.assertAlmostEqual(float(ex["m3_prim_m4_sum"]), float(np_r["m3_prim_m4_sum"]), places=6)
        self.assertAlmostEqual(float(ex["m3_prim_max4"]), float(np_r["m3_prim_max4"]), places=6)
        self.assertAlmostEqual(float(ex["m3_l2_norm"]), float(np_r["m3_l2_norm"]), places=5)

    def test_stewart_yu_audit_and_3xp5_foil_check(self) -> None:
        sy = stewart_yu_vs_abc_four_piece_audit()
        self.assertFalse(bool(sy["unconditional_stewart_yu_gives_power_saving_alone"]))
        r1 = joint_twoprime_fourth_moments_np(10, 3, 3, 1)
        r5 = joint_twoprime_fourth_moments_np(10, 3, 3, 5)
        self.assertAlmostEqual(float(r1["m3_prim_m4_sum"]), float(r5["m3_prim_m4_sum"]), places=6)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_wall2_twoprime_fourpiece.py | Approved | 2027-01-01
