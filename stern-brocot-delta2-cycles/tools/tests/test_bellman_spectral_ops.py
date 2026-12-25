"""Dual-interpreter unit tests for `disjoint_bellman_spectral_ops` (`#643`).

Strictly zero imperative loops (`for`/`while`), zero multi-clause comprehensions, Python `3.9.6`-safe.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
import unittest

TOOLS_DIR = Path(__file__).resolve().parents[1]
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr.wall1_lab.disjoint_bellman_spectral_ops import (
    BellmanSpectralConfig,
    BellmanSpectralEngine,
    HAS_NUMPY,
)


class TestBellmanSpectralOps(unittest.TestCase):
    """Tests for the `#643` Bellman-Fekete spectral microscope."""

    def test_audit_and_telescoping_invariants(self) -> None:
        cfg = BellmanSpectralConfig(prime_p=3, c_offset=1, max_level_b=4, power_iters=200)
        engine = BellmanSpectralEngine(cfg)
        self.assertEqual(engine.domain_name, "krasikov_bellman_spectral_643")
        report = engine.run_audit()
        self.assertFalse(bool(report["collatz_conjecture_closed"]))
        if not HAS_NUMPY:
            self.assertTrue(bool(report["odd_c_exact_match"]))
            return
        self.assertTrue(bool(report["all_telescoping_ok"]))
        self.assertLess(float(report["frac_b2_diff"]), 1e-3)
        self.assertEqual(float(report["p7_b1_rho"]), 0.0)
        odd_diffs = tuple(report["odd_c_invariance"])  # type: ignore[arg-type]
        self.assertTrue(all(map(lambda d: float(d["diff"]) < 1e-8, odd_diffs)))
        curve_s1 = tuple(report["p3_s1_curve"])  # type: ignore[arg-type]
        rhos = tuple(map(lambda row: float(row["rho_lo"]), curve_s1))
        self.assertTrue(all(map(lambda pair: pair[0] <= pair[1] + 1e-10, zip(rhos, rhos[1:]))))
        self.assertTrue(bool(json.dumps(report)))

    @unittest.skipUnless(HAS_NUMPY, "numpy not installed")
    def test_bellman_multiscale_tower_659_audit_exact(self) -> None:
        import ast
        from collatz_cbr.wall1_lab import disjoint_bellman_spectral_ops as mod

        mod_path = TOOLS_DIR / "collatz_cbr" / "wall1_lab" / "disjoint_bellman_spectral_ops.py"
        text = mod_path.read_text(encoding="utf-8")
        self.assertLess(len(text.splitlines()), 650)
        tree = ast.parse(text)
        loops = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While)), ast.walk(tree)))
        self.assertEqual(len(loops), 0)
        res = mod.run_bellman_multiscale_tower_659_audit(cases=((3, 4, 1.0), (5, 3, 1.0)), iters=2500)
        self.assertTrue(bool(res["all_ok"]))
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        r3, r5 = res["rows"][0], res["rows"][1]

        def _chk(row) -> None:
            self.assertLess(float(row["green_lb_viol"]), 1e-12)
            self.assertLess(float(row["green_ub_viol"]), 1e-12)
            self.assertLess(float(row["sup_eig_viol"]), 1e-12)
            self.assertLess(float(row["kl_iter_lb_viol"]), 1e-12)
            self.assertLess(float(row["kl_iter_ub_viol"]), 1e-12)
            self.assertLess(float(row["span_l1_viol"]), 1e-11)
            self.assertLessEqual(float(row["c1_root_lb"]), float(row["rho"]) + 1e-6)
            self.assertLessEqual(float(row["min_root_lb"]), float(row["rho"]) + 1e-6)

        _ = tuple(map(_chk, (r3, r5)))
        self.assertGreater(float(r3["min_root_lb"]), float(r5["min_root_lb"]) + 0.3)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_bellman_spectral_ops.py | Approved | 2026-12-24
