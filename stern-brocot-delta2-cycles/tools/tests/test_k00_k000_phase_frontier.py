"""Unit tests for Overnight W06 exact 2D `(k_00, k_000)` phase-transition frontier."""

from __future__ import annotations

import json
import subprocess
import sys
import unittest
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parents[1]
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr.wall1_lab.k00_k000_phase_frontier import (
    K00K000PhaseFrontierAnalyzer,
    K00K000PhaseFrontierConfig,
)
from collatz_cbr.wall1_lab.k00_k000_phase_frontier_ops import (
    audit_foil_slices_and_fourier,
    compute_corner_thresholds,
    derive_sympy_2d_phase_frontier,
    dp_000free_ballot_sweep,
    dp_2d_past_620_wedge_sweep,
    gamma_star_2d,
    rho3_crit_curve,
    verify_vandermonde_and_bruteforce,
)
from collatz_cbr.wall1_lab.symbolic import HAS_SYMPY


class TestK00K000PhaseFrontier(unittest.TestCase):
    """Fast exactness, SymPy identity, foil-covariance, and CLI smoke tests for W06."""

    def test_k00_k000_exact_three_binomial_and_vandermonde(self) -> None:
        bf = verify_vandermonde_and_bruteforce((6, 8, 10))
        self.assertEqual(bf["exact_viols"], 0)

    def test_k00_k000_sympy_universal_parabola_and_gf_identity(self) -> None:
        if not HAS_SYMPY:
            self.skipTest("sympy unavailable")
        sym = derive_sympy_2d_phase_frontier()
        self.assertTrue(sym["has_sympy"])
        self.assertEqual(sym["sympy_viols"], 0)
        self.assertTrue(sym["universal_match_ok"])
        self.assertTrue(sym["gf_saddle_exact_ok"])
        self.assertTrue(sym["affine_slope_exact_ok"])

    def test_k00_k000_corner_thresholds_and_dp_separation(self) -> None:
        corners = compute_corner_thresholds()
        by_name = dict(map(lambda r: (str(r["name"]), r), corners["thresholds"]))
        self.assertAlmostEqual(float(by_name["000_free_slice"]["rho_00"]), 0.0877002406, places=8)
        self.assertAlmostEqual(float(by_name["0000_free_1d_proj"]["rho_00"]), 0.0932365254, places=8)
        self.assertAlmostEqual(float(by_name["lean620_1d_proj"]["rho_00"]), 0.0956425305, places=8)
        self.assertAlmostEqual(float(by_name["general_clumped_ceiling"]["rho_00"]), 0.1280765251, places=8)
        self.assertAlmostEqual(gamma_star_2d(0.110, rho3_crit_curve(0.110)), 0.0, places=12)
        dp3 = dp_000free_ballot_sweep(horizons=(30, 60), alphas=(0.06, 0.15))
        self.assertEqual(dp3["stars_and_bars_viols"], 0)
        s06 = float(dp3["rows"][1]["slices"][0]["bd_frac"])
        s15 = float(dp3["rows"][1]["slices"][1]["bd_frac"])
        self.assertLess(s06, s15)
        wedge = dp_2d_past_620_wedge_sweep(horizons=(60,), rho2_cap=0.110)
        regs = dict(map(lambda r: (str(r["region"]), float(r["bd_frac"])), wedge["rows"][0]["regions"]))
        self.assertLess(regs["super_clump_075"], regs["sub_spread_035"])

    def test_k00_k000_foil_slice_invariance_and_fourier_covariance(self) -> None:
        foil = audit_foil_slices_and_fourier((10, 12))
        self.assertEqual(foil["inv_slice_viols"], 0)
        self.assertLess(float(foil["max_cov_err"]), 1e-12)
        self.assertEqual(len(foil["orbit_coords"]), 7)

    def test_k00_k000_analyzer_smoke_and_cli_json(self) -> None:
        cfg = K00K000PhaseFrontierConfig(max_l=60, fourier_max_l=10, bf_horizons=(6, 8))
        res = K00K000PhaseFrontierAnalyzer(cfg).run_all()
        self.assertEqual(res["exact_viols"], 0)
        self.assertEqual(res["sympy_viols"], 0)
        self.assertFalse(res["collatz_conjecture_closed"])
        proc = subprocess.run(
            [sys.executable, str(TOOLS_DIR / "cbr.py"), "lab", "k00-k000-phase-frontier", "--max-l", "60", "--fourier-max-l", "10", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        parsed = json.loads(proc.stdout)
        self.assertEqual(parsed["probe"], "k00-k000-phase-frontier")
        self.assertEqual(parsed["metrics"]["exact_viols"], 0)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_k00_k000_phase_frontier.py | Approved | 2026-12-23
