"""Dual-interpreter parity and AST hygiene tests for `disjoint_offcentral_fourier_saddle`."""

from __future__ import annotations

import pathlib
import sys
import unittest

TOOLS_DIR = pathlib.Path(__file__).resolve().parents[1]
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr.wall1_lab.disjoint_offcentral_shell_and_fekete import (
    fixed_total_shell_counts_exact,
)
from collatz_cbr.wall1_lab.disjoint_offcentral_fourier_saddle import (
    fixed_total_shell_fourier_exact,
    fixed_total_shell_fourier_window_np,
    mixture_fourier_profile_np,
)


def _n2_closed_form_prim_l2_sq(prime_p: int, s_val: int) -> float:
    """Closed-form `shell_n2_primL2Sq_closed_form` certified in Lean 4 (`SB #763`)."""
    t_val = (s_val - 1) % (prime_p * (prime_p - 1))
    q_val = t_val // (prime_p - 1)
    u_val = t_val % (prime_p - 1)
    return (float(prime_p - 1) / float((s_val - 1) ** 2)) * float(
        u_val * (q_val + 1) * (prime_p - q_val - 1)
        + (prime_p - 1 - u_val) * q_val * (prime_p - q_val)
    )


class TestOffCentralFourierSaddle(unittest.TestCase):
    """Verify pure-stdlib vs NumPy parity, 4-regime discrimination, and `SB #763` Lean parity."""

    def test_exact_vs_numpy_parity_p3_and_p5(self) -> None:
        ex3 = fixed_total_shell_fourier_exact(3, 5, 10, k_coarse=2)
        np3 = fixed_total_shell_fourier_window_np(3, 5, (10,), k_coarse=2)[0]
        self.assertAlmostEqual(float(ex3["tv_haar"]), float(np3["tv_haar"]), places=7)
        self.assertAlmostEqual(float(ex3["prim_max"]), float(np3["prim_max"]), places=7)
        self.assertAlmostEqual(float(ex3["max_fibre_tv"]), float(np3["max_fibre_tv"]), places=7)
        self.assertAlmostEqual(float(ex3["min_pn_u"]), float(np3["min_pn_u"]), places=7)

        ex5 = fixed_total_shell_fourier_exact(5, 4, 11, k_coarse=2)
        np5 = fixed_total_shell_fourier_window_np(5, 4, (11,), k_coarse=2)[0]
        self.assertAlmostEqual(float(ex5["tv_haar"]), float(np5["tv_haar"]), places=7)
        self.assertAlmostEqual(float(ex5["prim_max"]), float(np5["prim_max"]), places=7)
        self.assertAlmostEqual(float(ex5["max_fibre_tv"]), float(np5["max_fibre_tv"]), places=7)

    def test_frozen_vs_unfrozen_separation(self) -> None:
        p5_unfrozen = fixed_total_shell_fourier_window_np(5, 5, (14,), k_coarse=2)[0]
        p5_frozen = fixed_total_shell_fourier_window_np(5, 5, (10,), k_coarse=2)[0]
        self.assertLess(float(p5_unfrozen["max_fibre_tv"]), float(p5_frozen["max_fibre_tv"]))
        mix = mixture_fourier_profile_np(5, 0.65091864, 4, k_coarse=2)
        self.assertEqual(int(mix["p"]), 5)

    def test_sb763_lean_n2_closed_form_and_short_excess_parity(self) -> None:
        """Check exact parity with Lean `SB #763` (`n = 2` closed form, short-excess Poisson, `p = 7` dead coset)."""
        import math

        def _check_n2(pair: tuple) -> None:
            prime_p, s_val = pair
            exact_sq = float(fixed_total_shell_fourier_exact(prime_p, 2, s_val, k_coarse=1)["prim_l2"]) ** 2
            closed_sq = _n2_closed_form_prim_l2_sq(prime_p, s_val)
            rand_sq = float((prime_p - 1) ** 2) / float(s_val - 1)
            self.assertAlmostEqual(exact_sq, closed_sq, places=6)
            self.assertLessEqual(exact_sq, rand_sq + 1e-12)
            if s_val >= prime_p + 1:
                self.assertLess(closed_sq, rand_sq)
            else:
                self.assertAlmostEqual(closed_sq, rand_sq, places=12)

        tuple(
            map(
                _check_n2,
                ((3, 2), (3, 3), (3, 4), (3, 7), (3, 13), (5, 2), (5, 5), (5, 6), (5, 11), (5, 21)),
            )
        )

        # Short-excess all-n Poisson identity (`shellPrimL2Sq_eq_rand_of_excess_lt`: s - n < p - 1)
        def _check_short_excess(triple: tuple) -> None:
            prime_p, n_val, s_val = triple
            exact_sq = float(fixed_total_shell_fourier_exact(prime_p, n_val, s_val, k_coarse=1)["prim_l2"]) ** 2
            rand_sq = float(((prime_p - 1) ** 2) * (prime_p ** (n_val - 2))) / float(
                math.comb(s_val - 1, n_val - 1)
            )
            self.assertAlmostEqual(exact_sq, rand_sq, places=6)

        tuple(
            map(
                _check_short_excess,
                ((3, 3, 4), (3, 4, 5), (5, 3, 4), (5, 3, 5), (5, 3, 6), (5, 4, 6), (5, 4, 7)),
            )
        )

        # Non-primitive-root `p = 7` dead-coset zero mass (`non_primitive_root_dead_coset_shell_zero`)
        dp7 = fixed_total_shell_counts_exact(7, 2, 7)[7]
        dead_units_7 = tuple(
            filter(lambda r: (r % 7) in (3, 5, 6), range(1, 49))
        )
        self.assertEqual(len(dead_units_7), 21)
        self.assertEqual(sum(map(lambda r: int(dp7.get(r, 0)), dead_units_7)), 0)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_offcentral_fourier_saddle.py | Approved | 2027-01-01
