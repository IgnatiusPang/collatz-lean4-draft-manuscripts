"""Dual-interpreter zero-loop unit tests for `proof_complexity_cuts` & `proof_complexity_cuts_ops`."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

from collatz_cbr import (
    HAS_SCIPY,
    ProofComplexityCutsAnalyzer,
    ProofComplexityCutsConfig,
    build_collatz_tseitin_cnf,
    build_mod3_extended_cnf,
    build_mod3_extended_polytope,
    build_strengthened_bit_polytope,
    measure_dpll_tree_and_strong_backdoor,
    run_unit_prop_and_failed_literal,
    run_width2_resolution,
    verify_farkas_exact_cuts,
    verify_orbit_satisfies_bit_polytope,
    verify_orbit_satisfies_cnf,
    verify_orbit_satisfies_mod3_polytope,
)
from collatz_cbr.cli import main as cli_main


class TestProofComplexityCuts(unittest.TestCase):
    """Verify exact soundness, pure-stdlib SAT/UP/DPLL, CLI parity, & zero violations."""

    def test_strengthened_polytope_and_mod3_soundness(self) -> None:
        # Genuine surviving orbits across 3x+1, 3x-1, 3x+5, 5x+1.
        cases = (
            (3, 1, 4, 6, 7, False),
            (3, 1, 5, 12, 27, False),
            (3, 1, 10, 20, 703, False),
            (3, -1, 5, 7, 25, True),
            (3, -1, 6, 10, 33, True),
            (3, 5, 5, 8, 27, False),
            (5, 1, 4, 7, 9, False),
        )

        def _check(c: tuple) -> None:
            av, cv, bb, hl, x0, exc = c
            ps = build_strengthened_bit_polytope(
                av, cv, bb, hl, add_v2_runs=True, add_zero_runs=True,
                add_2bit_rlt=(av == 3 and cv == 1), neg1_excised=exc,
            )
            self.assertEqual(verify_orbit_satisfies_bit_polytope(ps, av, cv, x0), 0)
            pm3 = build_mod3_extended_polytope(
                av, cv, bb, hl, add_v2_runs=True, add_zero_runs=True, add_mod9=True, neg1_excised=exc,
            )
            self.assertEqual(verify_orbit_satisfies_mod3_polytope(pm3, av, cv, x0), 0)
            cs = build_collatz_tseitin_cnf(av, cv, bb, hl, add_v2_runs=True, excise_x0=((1, 5, 17) if exc else ()))
            self.assertEqual(verify_orbit_satisfies_cnf(cs, av, cv, x0), 0)
            cm3 = build_mod3_extended_cnf(av, cv, bb, hl, add_v2_runs=True, excise_x0=((1, 5, 17) if exc else ()))
            self.assertEqual(verify_orbit_satisfies_cnf(cm3, av, cv, x0), 0)

        tuple(map(_check, cases))

    def test_farkas_exact_verifier_and_dpll_backdoor(self) -> None:
        # Infeasible toy: x0 + x1 <= 0, x0 >= 1 -> exact Farkas gap > 0.
        ok, gap = verify_farkas_exact_cuts([([(0, 1.0)], 1.0)], [([(0, 1.0), (1, 1.0)], 0.0)], 2, [-1.0], [1.0])
        self.assertTrue(ok)
        self.assertNotEqual(gap, "0/1")
        # B=3, L=7 on 3x+1 is strictly UNSAT.
        cnf = build_collatz_tseitin_cnf(3, 1, 3, 7, add_v2_runs=True)
        up_fl = run_unit_prop_and_failed_literal(cnf["clauses"], int(cnf["n_vars"]))  # type: ignore[arg-type]
        res2 = run_width2_resolution(cnf["clauses"])  # type: ignore[arg-type]
        bd = measure_dpll_tree_and_strong_backdoor(cnf, max_nodes=256, max_backdoor_b=4)
        self.assertIn(up_fl["fl_status"], ("CONFLICT", "OPEN"))
        self.assertIn(res2["res2_status"], ("CONFLICT", "OPEN"))
        self.assertIn(bd["dpll_lsb"]["status"], ("UNSAT", "CONFLICT"))
        if bd["dpll_lsb"]["status"] == "UNSAT":
            self.assertIsNotNone(bd["min_strong_up_backdoor"])

    def test_analyzer_smoke_and_cli_json(self) -> None:
        cfg = ProofComplexityCutsConfig(mode="all", max_b=4, sat_max_b=4, cg_rounds=2, milp_time_limit=2.0)
        out = ProofComplexityCutsAnalyzer(cfg).run_all()
        self.assertEqual(out["exact_viols"], 0)
        self.assertFalse(out["collatz_conjecture_closed"])
        if HAS_SCIPY:
            self.assertTrue(out["cuts_pillar"]["has_scipy"])  # type: ignore[index]
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main(["lab", "proof-complexity-cuts", "--mode", "sat-res", "--sat-max-b", "4", "--json"])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["probe"], "proof-complexity-cuts")
        self.assertEqual(parsed["metrics"]["exact_viols"], 0)


# APAF Bioinformatics | test_proof_complexity_cuts.py | Approved | 2026-12-22
