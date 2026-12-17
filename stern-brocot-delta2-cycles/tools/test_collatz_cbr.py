"""Unit and CLI integration tests for the Carry-Ballot-Reciprocity (CBR) toolset."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import unittest

TOOLS_DIR = os.path.dirname(os.path.abspath(__file__))
if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)

from collatz_cbr import (  # noqa: E402
    analyse_orbit,
    carry_free_step,
    christoffel_word,
    cycle_sum_C,
    exact_carry,
    fwht,
    run_unified_report,
    scan_carry_filtration,
    shortcut_step,
    signed_walsh_spectrum,
    truncated_carry_step,
)


class TestCollatzCBR(unittest.TestCase):
    """Exact algebraic, spectral, and CLI checks for collatz_cbr."""

    def test_exact_carry_splitting_identity(self) -> None:
        for x in range(1, 2001):
            cf = carry_free_step(x)
            carry = exact_carry(x)
            self.assertEqual(shortcut_step(x), cf + carry)
            self.assertGreaterEqual(carry, 0)
            if x % 2 == 1:
                self.assertGreaterEqual(carry, 1)

    def test_truncated_carry_interpolation(self) -> None:
        for x in range(1, 2001, 2):
            self.assertEqual(truncated_carry_step(x, 0), carry_free_step(x))
            self.assertEqual(truncated_carry_step(x, x.bit_length() + 2), shortcut_step(x))

    def test_carry_free_bit_length_invariance(self) -> None:
        for B in range(1, 11):
            bound = 1 << B
            for x in range(bound):
                self.assertLess(carry_free_step(x), bound)

    def test_one_bit_carry_two_step_drop(self) -> None:
        self.assertEqual(truncated_carry_step(1, 1), 0)
        for x in range(2, 2001):
            y = truncated_carry_step(x, 1)
            z = truncated_carry_step(y, 1)
            self.assertTrue(y < x or z < x, f"Expected <= 2 step drop for x={x}")

    def test_orbit_27(self) -> None:
        orb = analyse_orbit(27, max_steps=150)
        self.assertEqual(orb["stopping_time"], 59)
        self.assertEqual(orb["steps_to_one"], 70)
        self.assertGreater(orb["ballot_cone_depth"], 20)

    def test_fwht_parseval_identity(self) -> None:
        vec = [1.0, 0.0, 1.0, 1.0, 0.0, 0.0, 1.0, 0.0]
        n = len(vec)
        coeffs = [c / n for c in fwht(vec)]
        l2_sq = sum(c * c for c in coeffs)
        mean_f2 = sum(v * v for v in vec) / n
        self.assertAlmostEqual(l2_sq, mean_f2, places=12)

        spec = signed_walsh_spectrum(bits=7, steps=7)
        self.assertAlmostEqual(spec["l2_norm"] ** 2, spec["parseval_mean_f2"], places=5)

    def test_christoffel_and_cycle_sum(self) -> None:
        w = christoffel_word(20, 12)
        self.assertEqual(len(w), 20)
        self.assertEqual(sum(w), 12)
        c_val = cycle_sum_C(w)
        self.assertGreater(c_val, 0)
        D = (1 << 20) - (3 ** 12)
        self.assertNotEqual(c_val % D, 0)

    def test_unified_report_and_cli_json(self) -> None:
        rep = run_unified_report(bits=8, max_r=4, S=20, m=12)
        self.assertIn("layer1_carry_filtration", rep)
        self.assertIn("layer4_witt", rep)
        r0 = rep["layer1_carry_filtration"]["rows"][0]
        r1 = rep["layer1_carry_filtration"]["rows"][1]
        self.assertLessEqual(r0["surv_B"], 1)
        self.assertEqual(r0["surv_2B"], 0)
        self.assertEqual(r0["surv_4B"], 0)
        self.assertEqual(r1["surv_B"], 0)
        self.assertEqual(rep["layer1_carry_filtration"]["critical_r"], 2)

        cli_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cli_path, "report", "--bits", "8", "--max-r", "4", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        parsed = json.loads(proc.stdout)
        self.assertEqual(parsed["layer1_carry_filtration"]["bits"], 8)


if __name__ == "__main__":
    unittest.main()
