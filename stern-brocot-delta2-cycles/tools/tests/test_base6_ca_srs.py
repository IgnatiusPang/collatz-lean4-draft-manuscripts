"""Unit tests for Kari base-6 CA, Collatz SRS natural/Arctic matrices, and base-6 Myhill-Nerode DFA."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import unittest

from . import TOOLS_DIR
from collatz_cbr.wall1_lab.adelic_tree_geometry import ExactAdelicPrunedTree
from collatz_cbr.wall1_lab.base6_ca_srs import (
    Base6CaSrsAnalyzer,
    Base6CaSrsConfig,
    Base6CellularAutomatonEngine,
    Base6MyhillNerodeDfaEngine,
    CollatzSrsMatrixInterpretationEngine,
)
from collatz_cbr.wall1_lab.base6_ca_srs_ops import (
    ARCTIC_NEG_INF,
    base6_ca_step_pm1,
    base6_carry_cascade_length,
    base6_lsb_to_int,
    build_collatz_base2_srs,
    build_collatz_base6_srs,
    int_to_base6_lsb,
    int_to_base6_msb,
    minimize_fixed_length_dfa,
    verify_arctic_matrix_interpretation,
    verify_base6_ca_laws,
    verify_binary_msb_reflection_iso,
    verify_dfa_accepts_exact,
    verify_nat_matrix_interpretation,
    verify_srs_simulation,
    SrsRule,
)


class TestBase6CaSrs(unittest.TestCase):
    """Exact algebraic, verifier, Myhill-Nerode, and CLI smoke tests (zero imperative loops)."""

    def test_base6_ca_exact_laws_and_carry_cascades(self) -> None:
        laws = verify_base6_ca_laws(max_x=300)
        self.assertEqual(laws["exact_viols"], 0)
        self.assertEqual(laws["pos_carry_dep_hits"], 0)
        self.assertEqual(laws["neg_carry_dep_hits"], 0)
        # Verify round-trip encoding and exact single-step on odd/even witnesses.
        self.assertEqual(base6_lsb_to_int(base6_ca_step_pm1(int_to_base6_lsb(27), 1)), 41)
        self.assertEqual(base6_lsb_to_int(base6_ca_step_pm1(int_to_base6_lsb(27), -1)), 40)
        self.assertEqual(base6_lsb_to_int(base6_ca_step_pm1(int_to_base6_lsb(40), 1)), 20)
        # 3x+5 triggers carry dependence; 5x+1 cascades across consecutive digits.
        self.assertGreaterEqual(base6_carry_cascade_length(35, 3, 5), 1)
        self.assertGreaterEqual(base6_carry_cascade_length(int("11111", 6), 5, 1), 3)

    def test_base2_and_base6_srs_exact_simulation(self) -> None:
        b2_checks = tuple(
            map(
                lambda ac: verify_srs_simulation(
                    build_collatz_base2_srs(ac[0], ac[1], halt_at_one=True),
                    ac[0],
                    ac[1],
                    2,
                    max_x=150,
                    halt_at_one=True,
                )["exact_viols"],
                ((3, 1), (3, -1), (3, 5), (5, 1)),
            )
        )
        self.assertEqual(sum(b2_checks), 0)
        b6_checks = tuple(
            map(
                lambda c: verify_srs_simulation(
                    build_collatz_base6_srs(c, halt_at_one=True),
                    3,
                    c,
                    6,
                    max_x=150,
                    halt_at_one=True,
                )["exact_viols"],
                (1, -1),
            )
        )
        self.assertEqual(sum(b6_checks), 0)

    def test_nat_and_arctic_matrix_verifiers(self) -> None:
        # Toy terminating SRS: a b -> b a (oriented strictly by upper-triangular matrices).
        rules = (SrsRule("swap", ("a", "b"), ("b", "a")),)
        nat_mats = {
            "a": ((1, 1), (0, 2)),
            "b": ((1, 1), (0, 1)),
        }
        # M(ba) = [[1, 3], [0, 2]] > M(ab) = [[1, 2], [0, 2]] on (0, 1) with M[0][0]=1, M[1][1]>=1.
        rev_rules = (SrsRule("swap_rev", ("b", "a"), ("a", "b")),)
        v_nat = verify_nat_matrix_interpretation(rev_rules, nat_mats, (0,))
        self.assertTrue(v_nat["valid"])
        self.assertEqual(v_nat["exact_viols"], 0)
        v_nat_bad = verify_nat_matrix_interpretation(rules, nat_mats, (0,))
        self.assertFalse(v_nat_bad["valid"])
        # Toy Arctic rule: a b -> b (M(a)=[[1,0],[-inf,0]], M(b)=[[0,-inf],[-inf,0]]).
        arc_rules = (SrsRule("drop_a", ("a", "b"), ("b",)),)
        arc_mats = {
            "a": ((1, ARCTIC_NEG_INF), (ARCTIC_NEG_INF, 0)),
            "b": ((0, ARCTIC_NEG_INF), (ARCTIC_NEG_INF, 0)),
        }
        v_arc = verify_arctic_matrix_interpretation(arc_rules, arc_mats, (0,))
        self.assertTrue(v_arc["valid"])
        self.assertEqual(v_arc["exact_viols"], 0)

    def test_myhill_nerode_minimizer_and_reflection_iso(self) -> None:
        # Binary MSB-first raw Z_L^{(+1)} and Z_L^{(-1)} are exact bit-flip isomorphic.
        z_pos = tuple(sorted(map(lambda nd: nd.coord.z_address, ExactAdelicPrunedTree.build(7, 3, 1).leaves)))
        z_neg = tuple(sorted(map(lambda nd: nd.coord.z_address, ExactAdelicPrunedTree.build(7, 3, -1).leaves)))
        iso = verify_binary_msb_reflection_iso(z_pos, z_neg, 7)
        self.assertEqual(iso["exact_viols"], 0)
        # Base-6 MSB-first exact acceptance and rejection.
        words = tuple(map(lambda z: int_to_base6_msb(z, 3), z_pos))
        zset = frozenset(z_pos)
        non_words = tuple(map(lambda z: int_to_base6_msb(z, 3), tuple(filter(lambda z: z not in zset, range(1, 128, 2)))[:20]))
        dfa = minimize_fixed_length_dfa(words, 6)
        self.assertEqual(verify_dfa_accepts_exact(dfa, words, non_words), 0)

    def test_engines_and_cli_smoke(self) -> None:
        r_ca = Base6CellularAutomatonEngine(max_x=200, seed=42).run()
        self.assertEqual(r_ca["exact_viols"], 0)
        r_srs = CollatzSrsMatrixInterpretationEngine(max_x=100, max_dim=2, seed=42).run()
        self.assertEqual(r_srs["exact_viols"], 0)
        r_dfa = Base6MyhillNerodeDfaEngine(max_l=8, seed=42).run()
        self.assertEqual(r_dfa["exact_viols"], 0)
        res = Base6CaSrsAnalyzer(Base6CaSrsConfig(mode="dfa", dfa_max_l=7)).run_all()
        self.assertFalse(res["collatz_conjecture_closed"])
        self.assertEqual(res["exact_viols"], 0)
        proc = subprocess.run(
            [
                sys.executable,
                os.path.join(TOOLS_DIR, "cbr.py"),
                "lab",
                "base6-ca-srs",
                "--mode",
                "all",
                "--dfa-max-l",
                "8",
                "--srs-max-dim",
                "2",
                "--json",
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["probe"], "base6-ca-srs")
        self.assertEqual(payload["metrics"]["exact_viols"], 0)
        self.assertFalse(payload["metrics"]["collatz_conjecture_closed"])


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_base6_ca_srs.py | Approved | 2026-12-22