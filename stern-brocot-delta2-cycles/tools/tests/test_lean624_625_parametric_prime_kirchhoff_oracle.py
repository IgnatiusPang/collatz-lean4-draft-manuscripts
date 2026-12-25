"""Pure-stdlib zero-loop exact/numerical oracle tests for Lean `#624` and `#625`."""

from __future__ import annotations

import math
import pathlib
import sys
import unittest

_TOOLS_DIR = str(pathlib.Path(__file__).resolve().parents[1])
if _TOOLS_DIR not in sys.path:
    sys.path.insert(0, _TOOLS_DIR)

from collatz_cbr.wall1_lab.disjoint_min_envelope_ops import MinEnvelopePerronEngine, ParametricKirchhoffOracleEngine


class TestLean624625ParametricPrimeKirchhoffOracle(unittest.TestCase):
    """Cross-check `#624` (parametric `3`-adic) and `#625` (general odd prime `p`)."""

    def setUp(self) -> None:
        self.oracle = ParametricKirchhoffOracleEngine()

    def test_lean624_parametric_rank1_eigenval_and_conjugacy(self) -> None:
        s_sing = math.log(1.5) / math.log(2.0)
        cases = (0.4, 0.5, s_sing, 0.7, 1.0)
        results = tuple(
            map(lambda s: self.oracle.verify_rank_one_and_eigenval(3, 1, s, 2), cases)
        )
        self.assertTrue(all(map(lambda r: r["rank1_err"] < 1e-12, results)))
        self.assertTrue(all(map(lambda r: r["eig_err"] < 1e-12, results)))
        # Odd-c conjugacy at s = 0.7, r = 2, c = 5
        pos = self.oracle.verify_rank_one_and_eigenval(3, 1, 0.7, 2)["weights"]
        c5 = self.oracle.verify_rank_one_and_eigenval(3, 5, 0.7, 2)["weights"]
        max_conj = max(map(lambda kv: abs(c5[(5 * kv[0]) % 9] - kv[1]), pos.items()))
        self.assertLess(max_conj, 1e-12)
        # Sharp corner threshold: 3 * (1 - 2^{-s}) == 1 at s_sing
        self.assertAlmostEqual(3.0 * (1.0 - (2.0 ** (-s_sing))), 1.0, places=12)
        # Corner geometric lower bound at s = 0.7, r = 2
        c0 = 2.0 * (2.0 ** 0.7) / (1.0 + (2.0 ** 0.7))
        lb = c0 * (3.0 * (1.0 - (2.0 ** (-0.7))))
        self.assertGreaterEqual(pos[8], lb - 1e-12)

    def test_lean625_general_prime_rank1_dead_cosets_and_five_x_bracket(self) -> None:
        primes = (3, 5, 7, 11)
        res = tuple(
            map(lambda p: self.oracle.verify_rank_one_and_eigenval(p, 1, 0.7, 1), primes)
        )
        self.assertTrue(all(map(lambda r: r["rank1_err"] < 1e-12, res)))
        self.assertTrue(all(map(lambda r: r["eig_err"] < 1e-12, res)))
        # Positivity for p = 3, 5 vs. dead coset {3, 5, 6} for p = 7
        w3 = res[0]["weights"]
        w5 = res[1]["weights"]
        w7 = res[2]["weights"]
        self.assertTrue(all(map(lambda v: v > 0.0, w3.values())))
        self.assertTrue(all(map(lambda v: v > 0.0, w5.values())))
        self.assertTrue(all(map(lambda y: w7[y] > 0.0, (1, 2, 4))))
        self.assertTrue(all(map(lambda y: abs(w7[y]) < 1e-12, (3, 5, 6))))
        # Critical-slope dichotomy bracket for p = 5: s_*(5) in (1/2, 2/3)
        self.assertGreater(self.oracle.eigenvalue(5, 0.5), 1.0)
        self.assertLess(self.oracle.eigenvalue(5, 2.0 / 3.0), 1.0)
        self.assertAlmostEqual(self.oracle.eigenvalue(5, 1.0), 1.0, places=12)
        # For p = 3: lambda_3(s) > 1 on (0, 1), < 1 on (1, 2), > 1 on (2, inf)
        self.assertGreater(self.oracle.eigenvalue(3, 0.5), 1.0)
        self.assertLess(self.oracle.eigenvalue(3, 1.5), 1.0)
        self.assertGreater(self.oracle.eigenvalue(3, 2.5), 1.0)

    def test_doob_adjoint_dv_and_fiber_summability_666_audit_exact(self) -> None:
        audit = MinEnvelopePerronEngine().run_doob_adjoint_dv_and_fiber_summability_666_audit()
        self.assertEqual(audit["milestone"], 666)
        self.assertTrue(audit["frac_ok"])
        self.assertTrue(audit["float_ok"])
        self.assertTrue(audit["all_ok"])
        self.assertFalse(audit["collatz_conjecture_closed"])
        ops_path = pathlib.Path(_TOOLS_DIR) / "collatz_cbr" / "wall1_lab" / "disjoint_min_envelope_ops.py"
        self.assertLess(len(ops_path.read_text(encoding="utf-8").splitlines()), 650)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_lean624_625_parametric_prime_kirchhoff_oracle.py | Approved | 2026-12-23
