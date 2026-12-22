"""Dual-interpreter unit tests for carry-free `PC_Q`, `CS-SOS-2`, `RoundingSat`, and `CDCL` (`1-UIP`)."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

from collatz_cbr.cli import main as cli_main
from collatz_cbr.wall1_lab.algebraic_sos_pb_proof import (
    AlgebraicSosPbProofAnalyzer,
    AlgebraicSosPbProofConfig,
)
from collatz_cbr.wall1_lab.algebraic_sos_pb_proof_ops import (
    HAS_NUMPY_SCIPY,
    build_carry_free_cs_sos2_relaxation,
    build_carry_free_q_system,
    known_cycle_poles,
    run_cs_sos2_spectral_cutting_planes,
    run_pc_q_macaulay_degree_scan,
    verify_orbit_satisfies_carry_free_q,
    verify_orbit_satisfies_cs_sos2,
)
from collatz_cbr.wall1_lab.algebraic_sos_pb_solver_ops import (
    build_native_pb_collatz_instance,
    run_cdcl_1uip_cnf,
    run_roundingsat_cp_div,
    verify_orbit_satisfies_pb,
)
from collatz_cbr.wall1_lab.proof_complexity_cuts_ops import (
    build_collatz_tseitin_cnf,
    verify_orbit_satisfies_cnf,
)


class TestAlgebraicSosPbProof(unittest.TestCase):
    """Exact soundness, solver parity, and CLI round-trip tests (zero loops)."""

    def test_exact_orbit_soundness_all_pillars(self) -> None:
        seeds = (
            (3, 1, 5, 7, 27, ()),
            (3, -1, 5, 7, 25, known_cycle_poles(3, -1)),
            (3, -1, 6, 10, 33, known_cycle_poles(3, -1)),
            (3, 5, 5, 8, 27, ()),
        )

        def _chk(sc: tuple) -> int:
            av, cv, bb, hl, x0, exc = sc
            qs = build_carry_free_q_system(av, cv, bb, hl, excise_x0=exc)
            sr = build_carry_free_cs_sos2_relaxation(av, cv, bb, hl, excise_x0=exc)
            pb = build_native_pb_collatz_instance(av, cv, bb, hl, excise_x0=exc)
            cf = build_collatz_tseitin_cnf(av, cv, bb, hl, excise_x0=exc)
            return (
                verify_orbit_satisfies_carry_free_q(qs, av, cv, x0)
                + verify_orbit_satisfies_cs_sos2(sr, av, cv, x0)
                + verify_orbit_satisfies_pb(pb, av, cv, x0)
                + verify_orbit_satisfies_cnf(cf, av, cv, x0)
            )

        self.assertEqual(sum(map(_chk, seeds)), 0)

    def test_pcq_sos2_and_solvers_small_shells(self) -> None:
        q_unsat = build_carry_free_q_system(3, 1, 3, 6)
        r_q = run_pc_q_macaulay_degree_scan(q_unsat, max_deg=2)
        self.assertIn(r_q["status"], ("OPEN", "PCQ_EXACT_UNSAT", "PCQ_GFP_HIT"))

        rel = build_carry_free_cs_sos2_relaxation(3, 1, 3, 6, dense_full=True)
        r_s = run_cs_sos2_spectral_cutting_planes(rel, max_rounds=4)
        self.assertEqual(bool(r_s["has_scipy"]), HAS_NUMPY_SCIPY)

        # UNSAT check on 3x+1 B=3 L=7 (B=3 L=6 has genuine survivor x0=7).
        cnf3 = build_collatz_tseitin_cnf(3, 1, 3, 7)
        pb3 = build_native_pb_collatz_instance(3, 1, 3, 7)
        self.assertEqual(run_cdcl_1uip_cnf(cnf3, "vsids", 256)["status"], "UNSAT")
        self.assertEqual(run_roundingsat_cp_div(pb3, "lsb", 256)["status"], "UNSAT")

        # SAT check on 3x+1 B=3 L=6 (x0=7 survives) and B=5 L=7 (x0=27 survives).
        cnf_s6 = build_collatz_tseitin_cnf(3, 1, 3, 6)
        pb_s6 = build_native_pb_collatz_instance(3, 1, 3, 6)
        self.assertEqual(run_cdcl_1uip_cnf(cnf_s6, "vsids", 256)["status"], "SAT")
        self.assertEqual(run_roundingsat_cp_div(pb_s6, "lsb", 256)["status"], "SAT")
        cnf_s = build_collatz_tseitin_cnf(3, 1, 5, 7)
        pb_s = build_native_pb_collatz_instance(3, 1, 5, 7)
        self.assertEqual(run_cdcl_1uip_cnf(cnf_s, "vsids", 256)["status"], "SAT")
        self.assertEqual(run_roundingsat_cp_div(pb_s, "lsb", 256)["status"], "SAT")

    def test_analyzer_and_cli_round_trip(self) -> None:
        cfg = AlgebraicSosPbProofConfig(mode="all", pc_max_b=4, sos_max_b=4, cdcl_max_b=4, sos_rounds=3, max_conflicts=256)
        out = AlgebraicSosPbProofAnalyzer(cfg).run_all()
        self.assertEqual(out["exact_viols"], 0)
        self.assertFalse(out["collatz_conjecture_closed"])

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main([
                "lab", "algebraic-sos-pb-proof", "--mode", "cdcl-pb",
                "--cdcl-max-b", "4", "--max-conflicts", "256", "--json",
            ])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["probe"], "algebraic-sos-pb-proof")
        self.assertEqual(payload["metrics"]["exact_viols"], 0)


# APAF Bioinformatics | test_algebraic_sos_pb_proof.py | Approved | 2026-12-22
