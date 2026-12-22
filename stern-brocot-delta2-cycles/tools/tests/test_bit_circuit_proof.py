"""Unit tests for unwrapped Boolean algebra/ROBDD, `{0,1}` full-adder polytope SA-1/MILP, and F_2 PC."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import unittest

from . import TOOLS_DIR
from collatz_cbr.wall1_lab.bit_circuit_proof import (
    BitCircuitProofAnalyzer,
    BitCircuitProofConfig,
)
from collatz_cbr.wall1_lab.bit_circuit_proof_ops import (
    HAS_SCIPY,
    build_bit_adder_polytope,
    build_exact_robdd,
    build_f2_carry_polynomial_system,
    exact_shell_extinction_horizon,
    f2_annihilator_hilbert_ranks,
    f2_mobius_anf,
    forward_parity_anf_diffusion,
    m_min_strict_ballot,
    run_f2_macaulay_pc,
    run_f2_unit_xor_propagation,
    sample_mod16_matched_random_cone,
    solve_bit_polytope_sa1_and_milp,
    strict_ballot_survivor_cone,
    truncated_walsh_nonlinearity,
    verify_full_adder_convex_hull_facets,
    verify_orbit_satisfies_bit_polytope,
    verify_orbit_satisfies_f2_system,
)


class TestBitCircuitProof(unittest.TestCase):
    """Exact algebraic, polytope, F_2 ideal, and CLI smoke tests (zero imperative loops)."""

    def test_boolean_anf_walsh_hilbert_robdd(self) -> None:
        zs = strict_ballot_survivor_cone(3, 1, 8, 10, excise_cycles=True)
        self.assertGreater(len(zs), 0)
        n_vars = 7
        uset = frozenset(map(lambda z: (z - 1) >> 1, zs))
        tt = tuple(map(lambda u: 1 if u in uset else 0, range(1 << n_vars)))
        anf = f2_mobius_anf(tt, n_vars)
        # Mobius ANF transform is an exact involution over F_2.
        self.assertEqual(f2_mobius_anf(anf, n_vars), tt)
        walsh = truncated_walsh_nonlinearity(tt, n_vars)
        self.assertGreaterEqual(float(walsh["walsh_nl"]), 0.0)
        hilb = f2_annihilator_hilbert_ranks(tuple(sorted(uset)), n_vars, max_deg=2, strip_low_bits=2)
        self.assertIn("d2", hilb["by_deg"])  # type: ignore[operator]
        r_lsb = build_exact_robdd(tt, n_vars, order="lsb")
        r_msb = build_exact_robdd(tt, n_vars, order="msb")
        self.assertEqual(r_lsb["exact_viols"], 0)
        self.assertEqual(r_msb["exact_viols"], 0)
        rnd = sample_mod16_matched_random_cone(zs, 8, seed=42)
        self.assertEqual(len(rnd), len(zs))

    def test_full_adder_facets_and_exact_orbit_satisfaction(self) -> None:
        self.assertEqual(verify_full_adder_convex_hull_facets(), 0)
        self.assertEqual(m_min_strict_ballot(7), 5)
        ext3 = exact_shell_extinction_horizon(3, 1, 3, max_l=40, dyadic_shell=False)
        self.assertEqual(ext3["l_ext"], 7)
        # Check exact integer survivor satisfies EVERY polytope & F_2 ideal constraint across maps.
        specs = ((3, 1, 3, 6), (3, -1, 3, 7), (3, 5, 3, 7), (5, 1, 4, 7))

        def _check(sp: tuple) -> int:
            av, cv, bb, lh = sp
            surv = strict_ballot_survivor_cone(av, cv, bb, lh, excise_cycles=False)
            self.assertGreater(len(surv), 0)
            poly = build_bit_adder_polytope(av, cv, bb, lh, dyadic_shell=False)
            f2s = build_f2_carry_polynomial_system(av, cv, bb, lh, dyadic_shell=False)
            return verify_orbit_satisfies_bit_polytope(poly, av, cv, surv[0]) + verify_orbit_satisfies_f2_system(f2s, av, cv, surv[0])

        self.assertEqual(sum(map(_check, specs)), 0)

    def test_sa1_milp_and_f2_pc_soundness(self) -> None:
        f2_pos = build_f2_carry_polynomial_system(3, 1, 3, 6, dyadic_shell=False)
        prop_pos = run_f2_unit_xor_propagation(f2_pos)
        self.assertFalse(bool(prop_pos["unsat_unit_xor"]))
        pc2_pos = run_f2_macaulay_pc(prop_pos, max_deg=2, max_cols=1500)
        self.assertFalse(bool(pc2_pos["pc_unsat_certified"]))
        diff = forward_parity_anf_diffusion(3, 1, 8, max_t=8)
        self.assertEqual(len(diff["rows"]), 9)  # type: ignore[arg-type]

        if HAS_SCIPY:
            p_unsat = build_bit_adder_polytope(3, 1, 3, 7, dyadic_shell=False)
            r_unsat = solve_bit_polytope_sa1_and_milp(p_unsat, 3, 1, 3, 7, milp_time_limit=3.0)
            self.assertEqual(r_unsat["milp_status"], "UNSAT")
            p_neg = build_bit_adder_polytope(3, -1, 3, 7, dyadic_shell=False)
            r_neg = solve_bit_polytope_sa1_and_milp(p_neg, 3, -1, 3, 7, milp_time_limit=3.0)
            self.assertEqual(r_neg["milp_status"], "SAT")
            self.assertEqual(r_neg["exact_viols"], 0)

    def test_analyzer_and_cli_smoke(self) -> None:
        res = BitCircuitProofAnalyzer(BitCircuitProofConfig(mode="all", max_b=8, dyadic_max_b=0, seed=7, milp_time_limit=2.0)).run_all()
        self.assertEqual(res["exact_viols"], 0)
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "bit-circuit-proof", "--mode", "anf-robdd", "--max-b", "8", "--json"],
            capture_output=True,
            text=True,
            check=True,
        )
        data = json.loads(proc.stdout)
        self.assertEqual(data["probe"], "bit-circuit-proof")
        self.assertEqual(data["metrics"]["exact_viols"], 0)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_bit_circuit_proof.py | Approved | 2026-12-22
