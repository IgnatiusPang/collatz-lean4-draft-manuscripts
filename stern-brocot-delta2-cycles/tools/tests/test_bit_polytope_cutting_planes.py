"""Dual-interpreter zero-loop unit tests for bit-polytope CG, Balas splits, and SA-2 / `N_+`."""

from __future__ import annotations

import contextlib
from fractions import Fraction
import io
import json
import unittest

from collatz_cbr.cli import main as cli_main
from collatz_cbr.wall1_lab.bit_circuit_proof_ops import HAS_SCIPY, build_bit_adder_polytope
from collatz_cbr.wall1_lab.bit_polytope_cuts_ops import (
    exact_frac_farkas_verify,
    extract_fractional_target_indices,
    run_balas_disjunctive_split_closure,
    run_cg_rank12_closure,
)
from collatz_cbr.wall1_lab.bit_polytope_lift_ops import (
    build_full_adder_sa2_lift,
    run_sa2_and_ls_nplus_cuts,
    verify_orbit_satisfies_sa2_lift,
)
from collatz_cbr.wall1_lab.proof_complexity_cuts_ops import build_strengthened_bit_polytope


class TestBitPolytopeCuttingPlanes(unittest.TestCase):
    """Verify exact Fraction soundness, SA-2 lift orbit consistency, and CLI round-trip."""

    def test_exact_farkas_targets_and_sa2_lift_orbit_soundness(self) -> None:
        # Fixed-bound exact Fraction Farkas sanity: x0 = 1, x1 = 0, x0 + x1 <= 0 -> UNSAT.
        ok, gap = exact_frac_farkas_verify(
            eq_frac=(),
            ub_frac=(({0: Fraction(1), 1: Fraction(1)}, Fraction(0)),),
            n_vars=2,
            lb=(1.0, 0.0),
            ub=(1.0, 0.0),
            lam_r=(),
            mu_r=(1.0,),
        )
        self.assertTrue(ok)
        self.assertEqual(gap, "1/1")

        # False certificate (insufficient slack) must be rejected.
        bad, _ = exact_frac_farkas_verify(
            eq_frac=(),
            ub_frac=(({0: Fraction(1)}, Fraction(1)),),
            n_vars=2,
            lb=(0.0, 0.0),
            ub=(1.0, 1.0),
            lam_r=(),
            mu_r=(1.0,),
        )
        self.assertFalse(bad)

        # Structural fractional target ordering places MSB `x_0_*` ahead of late wires.
        poly_pos = build_bit_adder_polytope(3, 1, 3, 6, dyadic_shell=False)
        x_fake = [0.0] * int(poly_pos["n_vars"])  # type: ignore[arg-type]
        names = poly_pos["var_names"]  # type: ignore[assignment]
        x_fake[names.index("x_0_1")] = 0.5
        x_fake[names.index("x_0_2")] = 0.4
        x_fake[names.index("x_5_0")] = 0.5
        top = extract_fractional_target_indices(poly_pos, x_fake, max_targets=3)
        self.assertEqual(tuple(map(lambda i: names[i], top)), ("x_0_2", "x_0_1", "x_5_0"))

        # Exact SA-2 lift must have 0 violations on surviving orbits across all four maps.
        seeds = (
            (3, 1, 3, 6, 7),
            (3, -1, 3, 7, 5),
            (3, -1, 5, 10, 17),
            (3, 5, 5, 10, 3),
            (5, 1, 4, 8, 9),
        )

        def _chk_seed(spec: tuple) -> int:
            av, cv, bb, lh, x0 = spec
            p = build_bit_adder_polytope(av, cv, bb, lh, dyadic_shell=False)
            lf = build_full_adder_sa2_lift(p, av, cv, bb, lh, max_msb_lift=4, lift_window_t=lh)
            return verify_orbit_satisfies_sa2_lift(lf, av, cv, x0)

        self.assertEqual(sum(map(_chk_seed, seeds)), 0)

    def test_p1_p2_p3_small_b_unsat_vs_sat_parity(self) -> None:
        if not HAS_SCIPY:
            poly = build_bit_adder_polytope(3, 1, 3, 7, dyadic_shell=False)
            self.assertEqual(run_cg_rank12_closure(poly, 3, 1, 3, 7)["lp_status"], "SKIPPED")
            self.assertEqual(run_balas_disjunctive_split_closure(poly, 3, 1, 3, 7)["lp_status"], "SKIPPED")
            lf = build_full_adder_sa2_lift(poly, 3, 1, 3, 7)
            self.assertEqual(run_sa2_and_ls_nplus_cuts(lf, 3, 1)["status"], "SKIPPED")
            return

        # SAT sanity: `3x+1, B=3, L=6` has genuine survivor `x0 = 7` -> must NEVER refute.
        p_sat = build_strengthened_bit_polytope(3, 1, 3, 6, dyadic_shell=False, add_v2_runs=True, add_zero_runs=True)
        cg_sat = run_cg_rank12_closure(p_sat, 3, 1, 3, 6, max_rounds=2, verify_orbits=(7,))
        sp_sat = run_balas_disjunctive_split_closure(p_sat, 3, 1, 3, 6, max_rounds=2, verify_orbits=(7,))
        lf_sat = build_full_adder_sa2_lift(p_sat, 3, 1, 3, 6, max_msb_lift=5, lift_window_t=6)
        s2_sat = run_sa2_and_ls_nplus_cuts(lf_sat, 3, 1, max_psd_rounds=6, verify_orbits=(7,))
        self.assertNotIn("UNSAT", str(cg_sat["lp_status"]))
        self.assertNotIn("UNSAT", str(sp_sat["lp_status"]))
        self.assertNotIn("UNSAT", str(s2_sat["status"]))
        self.assertEqual(cg_sat["sound_viols"], 0)
        self.assertEqual(sp_sat["sound_viols"], 0)
        self.assertEqual(s2_sat["sound_viols"], 0)

        # UNSAT check: `3x+1, B=3, L=7` has 0 surviving odd seeds.
        p_uns = build_strengthened_bit_polytope(3, 1, 3, 7, dyadic_shell=False, add_v2_runs=True, add_zero_runs=True)
        cg_u = run_cg_rank12_closure(p_uns, 3, 1, 3, 7, max_rounds=2)
        sp_u = run_balas_disjunctive_split_closure(p_uns, 3, 1, 3, 7, max_rounds=2)
        lf_u = build_full_adder_sa2_lift(p_uns, 3, 1, 3, 7, max_msb_lift=5, lift_window_t=7)
        s2_u = run_sa2_and_ls_nplus_cuts(lf_u, 3, 1, max_psd_rounds=6)
        self.assertEqual(cg_u["exact_viols"], 0)
        self.assertEqual(sp_u["exact_viols"], 0)
        self.assertEqual(s2_u["exact_viols"], 0)
        self.assertTrue("UNSAT" in str(sp_u["lp_status"]) and bool(sp_u["exact_farkas_valid"]))
        self.assertTrue("UNSAT" in str(s2_u["status"]) and bool(s2_u["exact_farkas_valid"]))

        # Foil `3x-1` raw at `B=3, L=7` has cycle `x0 = 5` -> must NEVER refute.
        p_neg = build_bit_adder_polytope(3, -1, 3, 7, dyadic_shell=False)
        lf_neg = build_full_adder_sa2_lift(p_neg, 3, -1, 3, 7, max_msb_lift=5, lift_window_t=7)
        s2_neg = run_sa2_and_ls_nplus_cuts(lf_neg, 3, -1, max_psd_rounds=4, verify_orbits=(5,))
        self.assertNotIn("UNSAT", str(s2_neg["status"]))
        self.assertEqual(s2_neg["sound_viols"], 0)

    def test_cli_json_roundtrip(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main([
                "lab", "bit-polytope-cuts", "--mode", "all",
                "--max-b", "4", "--cg-rounds", "2", "--split-rounds", "2",
                "--psd-rounds", "4", "--json",
            ])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["probe"], "bit-polytope-cuts")
        metrics = payload["metrics"]
        self.assertEqual(metrics["exact_viols"], 0)
        self.assertEqual(metrics["sound_viols"], 0)
        self.assertFalse(metrics["collatz_conjecture_closed"])


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_bit_polytope_cutting_planes.py | Approved | 2026-12-22
