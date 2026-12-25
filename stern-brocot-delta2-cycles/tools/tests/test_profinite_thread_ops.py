"""Dual-interpreter unit tests for `#645` `disjoint_profinite_thread_ops`."""

from __future__ import annotations

import pathlib
import sys
import unittest

TOOLS_DIR = pathlib.Path(__file__).resolve().parents[1]
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr.wall1_lab import (  # noqa: E402
    HAS_SYMPY,
    ProfiniteThreadConfig,
    ProfiniteThreadMicroscopeEngine,
)
from collatz_cbr.wall1_lab.disjoint_profinite_thread_ops import HAS_NUMPY  # noqa: E402


class TestProfiniteThreadOps(unittest.TestCase):
    """Exact oracle and NumPy sweep tests for `#645`."""

    def test_exact_farkas_and_holder_oracles(self) -> None:
        eng = ProfiniteThreadMicroscopeEngine()
        ora = eng.run_exact_oracles()
        self.assertTrue(ora["all_farkas_ok"])
        self.assertTrue(ora["p7_dead_ok"])
        self.assertTrue(ora["all_holder_ok"])
        self.assertEqual(len(ora["farkas_checks"]), 6)
        self.assertEqual(len(ora["holder_checks"]), 3)

    @unittest.skipUnless(HAS_NUMPY, "NumPy not available in this interpreter")
    def test_numpy_bellman_primal_sweep_small_b(self) -> None:
        eng = ProfiniteThreadMicroscopeEngine()
        out = eng.run_full_audit(
            ProfiniteThreadConfig(max_level_b=4, s_exp=1.0, power_iters=160, primal_iters=220)
        )
        self.assertEqual(out["verdict"], "PROFINITE_THREAD_AUDIT_OK")
        self.assertFalse(out["collatz_conjecture_closed"])
        rows = out["sweep_s1"]
        self.assertEqual(len(rows), 4)
        # Level monotonicity and exact `#643` agreement (`B = 1..4`).
        rhos = [r["rho_nl_lower"] for r in rows]
        self.assertLessEqual(rhos[0], rhos[1])
        self.assertLessEqual(rhos[1], rhos[2])
        self.assertLessEqual(rhos[2], rhos[3])
        self.assertAlmostEqual(rhos[0], 2.0 / 7.0, places=4)
        self.assertAlmostEqual(rhos[1], 0.575890, places=3)
        self.assertAlmostEqual(rhos[3], 0.771501, places=3)
        tuple(
            map(
                lambda row: (
                    self.assertGreaterEqual(row["konig_survivor_mass"], 0.49),
                    self.assertGreaterEqual(row["rho_greedy_lower"], row["rho_nl_lower"] - 1e-4),
                ),
                rows,
            )
        )
        _ = HAS_SYMPY


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_profinite_thread_ops.py | Approved | 2026-12-24
