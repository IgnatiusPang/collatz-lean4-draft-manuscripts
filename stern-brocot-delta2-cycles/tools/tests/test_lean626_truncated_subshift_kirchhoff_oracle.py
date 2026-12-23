"""Pure-stdlib, zero-loop parity oracle tests for Lean `#626` (`TruncatedSubshiftKirchhoffCore`)."""

from __future__ import annotations

from fractions import Fraction
import math
import unittest

from collatz_cbr import (
    ParametricKirchhoffOracleEngine,
    TruncatedSubshiftKirchhoffOracleEngine,
)


class TestLean626TruncatedSubshiftKirchhoffOracle(unittest.TestCase):
    """Exact `Fraction` & numerical parity checks matching Lean `#626` theorems."""

    def test_exact_s1_rank_one_and_eigenvalues(self) -> None:
        eng = TruncatedSubshiftKirchhoffOracleEngine()
        checks = (
            (1, 1, 1, Fraction(1, 2)),
            (1, 2, 1, Fraction(3, 4)),
            (1, 3, 1, Fraction(7, 8)),
            (1, 4, 2, Fraction(15, 16)),
            (-1, 4, 2, Fraction(15, 16)),
            (5, 4, 2, Fraction(15, 16)),
            (1, 3, 3, Fraction(7, 8)),
        )

        def _check(spec: tuple) -> None:
            c_val, a_val, r_val, expected_lam = spec
            self.assertEqual(eng.eigenvalue_exact_s1(a_val), expected_lam)
            res = eng.verify_exact_s1_rank_one(c_val, a_val, r_val)
            self.assertTrue(bool(res["rank1_ok"]))
            self.assertTrue(bool(res["eig_ok"]))

        _ = tuple(map(_check, checks))

    def test_odd_c_conjugacy_and_fibre_consistency(self) -> None:
        eng = TruncatedSubshiftKirchhoffOracleEngine()
        w_pos = eng.verify_exact_s1_rank_one(1, 4, 2)["weights"]
        w_neg = eng.verify_exact_s1_rank_one(-1, 4, 2)["weights"]
        w_five = eng.verify_exact_s1_rank_one(5, 4, 2)["weights"]
        coprime_2 = tuple(filter(lambda y: y % 3 != 0, range(1, 9)))

        def _check_conj(y: int) -> None:
            self.assertEqual(w_neg[(-y) % 9], w_pos[y])  # type: ignore[index]
            self.assertEqual(w_five[(5 * y) % 9], w_pos[y])  # type: ignore[index]

        _ = tuple(map(_check_conj, coprime_2))

        w_r3 = eng.verify_exact_s1_rank_one(1, 3, 3)["weights"]
        w_r2 = eng.verify_exact_s1_rank_one(1, 3, 2)["weights"]
        coprime_2 = tuple(filter(lambda y: y % 3 != 0, range(1, 9)))

        def _check_fibre(y: int) -> None:
            avg = (w_r3[y] + w_r3[y + 9] + w_r3[y + 18]) / 3  # type: ignore[index]
            self.assertEqual(avg, w_r2[y])  # type: ignore[index]

        _ = tuple(map(_check_fibre, coprime_2))

    def test_subshift_volume_obstruction_dichotomy_and_limit(self) -> None:
        eng = TruncatedSubshiftKirchhoffOracleEngine()
        full = ParametricKirchhoffOracleEngine()
        # A = 1, 2, 3 stay strictly below 1 across all s in (0, 1].
        _ = tuple(
            map(
                lambda a_val: self.assertLess(
                    max(map(lambda k: eng.eigenvalue(a_val, k / 200.0), range(1, 201))),
                    1.0,
                ),
                (1, 2, 3),
            )
        )
        # A = 4 bracket: 3/5 < s_*(4) < 2/3 (numerical ~0.645543).
        s4 = eng.critical_threshold(4)
        self.assertGreater(s4, 0.6)
        self.assertLess(s4, 2.0 / 3.0)
        self.assertAlmostEqual(s4, 0.645543, places=5)
        self.assertGreater(eng.eigenvalue(4, 0.6), 1.0)
        self.assertLess(eng.eigenvalue(4, 2.0 / 3.0), 1.0)
        # A = 6 ~ 0.935516 and monotone approach to 1.
        s6 = eng.critical_threshold(6)
        s8 = eng.critical_threshold(8)
        self.assertGreater(s6, 0.93)
        self.assertGreater(s8, s6)
        self.assertLess(s8, 1.0)
        # Strict dominance by full #624 eigenvalue.
        self.assertLess(eng.eigenvalue(10, 0.7), full.eigenvalue(3, 0.7))
        self.assertAlmostEqual(eng.eigenvalue(60, 0.7), full.eigenvalue(3, 0.7), places=10)
        # Exact s_sing = log_2(3/2) sanity.
        self.assertAlmostEqual(
            3.0 * (1.0 - 2.0 ** (-(math.log(1.5) / math.log(2.0)))),
            1.0,
            places=12,
        )


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_lean626_truncated_subshift_kirchhoff_oracle.py | Approved | 2026-12-23
