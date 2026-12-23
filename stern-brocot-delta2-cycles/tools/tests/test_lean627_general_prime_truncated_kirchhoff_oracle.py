"""Pure-stdlib, zero-loop parity oracle tests for Lean `#627` (`GeneralPrimeTruncatedSubshiftKirchhoffCore`)."""

from __future__ import annotations

from fractions import Fraction
import unittest

from collatz_cbr import (
    ParametricKirchhoffOracleEngine,
    TruncatedSubshiftKirchhoffOracleEngine,
)


class TestLean627GeneralPrimeTruncatedKirchhoffOracle(unittest.TestCase):
    """Exact `Fraction` & numerical parity checks matching Lean `#627` theorems."""

    def test_exact_rank_one_odd_c_and_fibre_consistency(self) -> None:
        eng = TruncatedSubshiftKirchhoffOracleEngine()
        checks = (
            (3, 1, 1, 1, 1),
            (3, 1, 3, 2, 2),
            (3, -1, 4, 2, 1),
            (3, 5, 3, 3, 1),
            (5, 1, 2, 1, 1),
            (5, 2, 5, 2, 1),
            (5, -1, 6, 2, 2),
            (7, 1, 3, 1, 1),
            (7, 2, 4, 2, 1),
            (7, -1, 3, 2, 1),
            (11, 1, 5, 1, 1),
            (11, 1, 10, 1, 2),
        )

        def _check(spec: tuple) -> None:
            p_val, c_val, a_val, r_val, s_val = spec
            res = eng.verify_prime_exact_rank_one(p_val, c_val, a_val, r_val, s_int=s_val)
            self.assertTrue(bool(res["rank1_ok"]), msg=f"rank1 failed on {spec}")
            self.assertTrue(bool(res["eig_ok"]), msg=f"eig failed on {spec}")

        _ = tuple(map(_check, checks))

        # Exact p nmid c conjugacy at p = 5, A = 5, r = 2 (A not divisible by ord_5(2) = 4).
        w_pos = eng.verify_prime_exact_rank_one(5, 1, 5, 2, s_int=1)["weights"]
        w_neg = eng.verify_prime_exact_rank_one(5, -1, 5, 2, s_int=1)["weights"]
        w_two = eng.verify_prime_exact_rank_one(5, 2, 5, 2, s_int=1)["weights"]
        coprime_5_2 = tuple(filter(lambda y: y % 5 != 0, range(1, 25)))
        _ = tuple(
            map(
                lambda y: (
                    self.assertEqual(w_neg[(-y) % 25], w_pos[y]),  # type: ignore[index]
                    self.assertEqual(w_two[(2 * y) % 25], w_pos[y]),  # type: ignore[index]
                ),
                coprime_5_2,
            )
        )

        # Top-digit fibre average consistency at p = 3, A = 3, r = 3 -> r = 2.
        w_r3 = eng.verify_prime_exact_rank_one(3, 1, 3, 3, s_int=1)["weights"]
        w_r2 = eng.verify_prime_exact_rank_one(3, 1, 3, 2, s_int=1)["weights"]
        coprime_3_2 = tuple(filter(lambda y: y % 3 != 0, range(1, 9)))
        _ = tuple(
            map(
                lambda y: self.assertEqual(
                    (w_r3[y] + w_r3[y + 9] + w_r3[y + 18]) / 3,  # type: ignore[index]
                    w_r2[y],  # type: ignore[index]
                ),
                coprime_3_2,
            )
        )

        # Exact s = 1 independence of p: lambda_p^{(A)}(1) == 1 - 2^{-A}.
        _ = tuple(
            map(
                lambda p_val: self.assertEqual(
                    eng.prime_eigenvalue_exact_s_int(p_val, 5, s_int=1),
                    Fraction(31, 32),
                ),
                (3, 5, 7, 11),
            )
        )

    def test_r1_double_dead_cosets_and_ord_divisibility_iff(self) -> None:
        eng = TruncatedSubshiftKirchhoffOracleEngine()

        def _check_prime(p_val: int) -> None:
            ord_d = eng.mult_order_two(p_val)
            _ = tuple(
                map(
                    lambda a_val: (
                        self.assertTrue(
                            bool(eng.verify_prime_r1_support_and_divisibility(p_val, a_val, 1)["support_ok"])
                        ),
                        self.assertTrue(
                            bool(eng.verify_prime_r1_support_and_divisibility(p_val, a_val, 1)["all_pos_iff_ok"])
                        ),
                        self.assertTrue(
                            bool(eng.verify_prime_r1_support_and_divisibility(p_val, a_val, 1)["divisibility_iff_ok"])
                        ),
                    ),
                    range(1, 2 * ord_d + 1),
                )
            )

        _ = tuple(map(_check_prime, (3, 5, 7, 11)))

        # Concrete witnesses matching Lean #627: (3, 1), (5, 2), and (7, A).
        w31 = eng.verify_prime_exact_rank_one(3, 1, 1, 1, s_int=1)["weights"]
        self.assertGreater(w31[2], 0)  # type: ignore[index]
        self.assertEqual(w31[1], 0)  # type: ignore[index]

        w52 = eng.verify_prime_exact_rank_one(5, 1, 2, 1, s_int=1)["weights"]
        self.assertGreater(w52[3], 0)  # type: ignore[index]
        self.assertGreater(w52[4], 0)  # type: ignore[index]
        self.assertEqual(w52[1], 0)  # type: ignore[index]
        self.assertEqual(w52[2], 0)  # type: ignore[index]

        _ = tuple(
            map(
                lambda a_val: tuple(
                    map(
                        lambda y: self.assertEqual(
                            eng.verify_prime_exact_rank_one(7, 1, a_val, 1, s_int=1)["weights"][y],  # type: ignore[index]
                            0,
                        ),
                        (3, 5, 6),
                    )
                ),
                (1, 2, 3, 6, 9),
            )
        )

    def test_universal_critical_exponent_dichotomy_and_limits(self) -> None:
        eng = TruncatedSubshiftKirchhoffOracleEngine()
        full = ParametricKirchhoffOracleEngine()

        # Subcritical A <= p strictly below 1 across all s in (0, 1].
        _ = tuple(
            map(
                lambda p_val: tuple(
                    map(
                        lambda a_val: self.assertLess(
                            max(map(lambda k: eng.prime_eigenvalue(p_val, a_val, k / 200.0), range(1, 201))),
                            1.0,
                        ),
                        range(1, p_val + 1),
                    )
                ),
                (3, 5, 7, 11),
            )
        )

        # Explicit p = 5, A = 6 bracket: 1/4 < s_*(5, 6) < 1/3 (numerical ~0.298988).
        s56 = eng.prime_critical_threshold(5, 6)
        self.assertGreater(s56, 0.25)
        self.assertLess(s56, 1.0 / 3.0)
        self.assertAlmostEqual(s56, 0.298988, places=5)
        self.assertGreater(eng.prime_eigenvalue(5, 6, 0.25), 1.0)
        self.assertLess(eng.prime_eigenvalue(5, 6, 1.0 / 3.0), 1.0)

        # Asymptotic limit dichotomy: s_*(3, A) -> 1 vs s_*(p, A) < s_*(p) < 1 for p in {5, 7, 11}.
        s3_30 = eng.prime_critical_threshold(3, 30)
        self.assertGreater(s3_30, 0.9999)
        self.assertLess(s3_30, 1.0)

        def _bisect_full(p_val: int) -> float:
            from functools import reduce

            def _step(bounds: tuple, _idx: int) -> tuple:
                lo, hi = bounds
                mid = 0.5 * (lo + hi)
                return (mid, hi) if full.eigenvalue(p_val, mid) > 1.0 else (lo, mid)

            lo, hi = reduce(_step, range(60), (1e-6, 0.999999))
            return 0.5 * (lo + hi)

        _ = tuple(
            map(
                lambda p_val: (
                    self.assertLess(eng.prime_critical_threshold(p_val, p_val + 1), _bisect_full(p_val)),
                    self.assertLess(eng.prime_critical_threshold(p_val, 24), _bisect_full(p_val)),
                    self.assertLessEqual(eng.prime_critical_threshold(p_val, 120), _bisect_full(p_val)),
                    self.assertAlmostEqual(
                        eng.prime_critical_threshold(p_val, 120),
                        _bisect_full(p_val),
                        places=5,
                    ),
                ),
                (5, 7, 11),
            )
        )


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_lean627_general_prime_truncated_kirchhoff_oracle.py | Approved | 2026-12-23
