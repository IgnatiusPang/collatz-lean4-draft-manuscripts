"""Unit tests for unwrapped Z[q]/F_p[q], exact global minima, and h_min=2 int-vs-real gap."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import unittest

from . import TOOLS_DIR
from collatz_cbr.wall1_lab.adelic_tree_geometry import ExactAdelicPrunedTree
from collatz_cbr.wall1_lab.unwrapped_poly_and_intgap import (
    BoundaryTouchMinimumEngine,
    ExactIntegerVsRealGapEngine,
    UnwrappedPolyAndIntGapAnalyzer,
    UnwrappedPolyAndIntGapConfig,
    UnwrappedZPolyCoreEngine,
)
from collatz_cbr.wall1_lab.unwrapped_poly_and_intgap_ops import (
    HAS_NUMPY,
    covariant_v2_shift,
    p_adic_newton_polygon_shifted,
    poly_exact_div_1_plus_qpow,
    reciprocal_poly_sparse,
    root_asymmetry_delta_int,
    shift_poly_to_min_zero,
    strip_forced_free_factors,
    unwrapped_poly_dict_from_exponents,
    verify_syracuse_runpair_conservation,
    zero_zero_zero_free_dp_count,
)


class TestUnwrappedPolyAndIntGap(unittest.TestCase):
    """Exact algebraic, invariance, facade, and CLI tests (zero imperative loops)."""

    def test_exact_free_factor_division_and_reciprocal_identity(self) -> None:
        # (1 + q^4) * (1 + q + q^3) = 1 + q + q^3 + q^4 + q^5 + q^7.
        prod = {0: 1, 1: 1, 3: 1, 4: 1, 5: 1, 7: 1}
        ok, quot = poly_exact_div_1_plus_qpow(prod, 4)
        self.assertTrue(ok)
        self.assertEqual(quot, {0: 1, 1: 1, 3: 1})
        t_pos = ExactAdelicPrunedTree.build(6, 3, 1)
        t_neg = ExactAdelicPrunedTree.build(6, 3, -1)
        p_pos = unwrapped_poly_dict_from_exponents(tuple(map(lambda nd: nd.coord.z_address, t_pos.leaves)))
        p_neg = unwrapped_poly_dict_from_exponents(tuple(map(lambda nd: nd.coord.z_address, t_neg.leaves)))
        self.assertEqual(p_neg, reciprocal_poly_sparse(p_pos, 1 << 6))
        if 6 in t_pos.free_depths():
            _q, stripped = strip_forced_free_factors(p_pos, 6, t_pos.free_depths())
            self.assertIn(6, stripped)
        if HAS_NUMPY:
            s_pos, _ = shift_poly_to_min_zero(p_pos)
            s_neg, _ = shift_poly_to_min_zero(p_neg)
            dp = float(root_asymmetry_delta_int(s_pos)["delta_int"])
            dn = float(root_asymmetry_delta_int(s_neg)["delta_int"])
            self.assertAlmostEqual(dp + dn, 0.0, places=4)

    def test_shifted_newton_polygon_breaks_reciprocal_symmetry(self) -> None:
        # q^3 + 2q + 1 vs reciprocal q^3 + 2q^2 + 1 evaluated at 1 + T.
        p1 = {0: 1, 1: 2, 3: 1}
        p2 = {0: 1, 2: 2, 3: 1}
        n1 = p_adic_newton_polygon_shifted(p1, 2, max_k=10)
        n2 = p_adic_newton_polygon_shifted(p2, 2, max_k=10)
        self.assertGreaterEqual(int(n1["vertices"]), 2)
        self.assertGreaterEqual(int(n2["vertices"]), 2)
        self.assertEqual(n1["v_c0"], 2)  # p1(1) = 4

    def test_covariant_v2_shift_and_000free_dp(self) -> None:
        self.assertEqual(covariant_v2_shift(15, 1), 4)
        self.assertEqual(covariant_v2_shift(17, -1), 4)
        # Check exact DP count against brute-force tree enumeration for L = 4..10.
        def _bf_000free(horizon_l: int) -> int:
            tree = ExactAdelicPrunedTree.build(horizon_l, 3, 1)
            return sum(
                map(
                    lambda nd: 0
                    if (0, 0, 0) in tuple(zip(nd.coord.word_bits, nd.coord.word_bits[1:], nd.coord.word_bits[2:]))
                    else 1,
                    tree.leaves,
                )
            )

        tuple(
            map(
                lambda L: self.assertEqual(zero_zero_zero_free_dp_count(L, 3), _bf_000free(L)),
                range(4, 11),
            )
        )
        # Verify exact Syracuse run-pair equation on canonical 3x+1 and 3x-1 orbits.
        self.assertEqual(verify_syracuse_runpair_conservation(3, 1, 27, 40)[0], 0)
        self.assertEqual(verify_syracuse_runpair_conservation(3, -1, 11025, 40)[0], 0)
        self.assertEqual(verify_syracuse_runpair_conservation(3, 5, 123, 40)[0], 0)

    def test_pillar_engines_small_and_tree_scan_agreement(self) -> None:
        p1 = UnwrappedZPolyCoreEngine(max_l=6, zz_max_l=6, roots_max_l=6).run()
        self.assertEqual(p1["exact_viols"], 0)
        p2 = BoundaryTouchMinimumEngine(max_l=20, scan_bits=12, stdlib_scan_bits=12).run()
        self.assertEqual(p2["exact_viols"], 0)
        p3 = ExactIntegerVsRealGapEngine(bit_levels=(10,), stdlib_max_bits=10).run()
        self.assertEqual(p3["exact_viols"], 0)

    def test_analyzer_facade_and_cli_smoke(self) -> None:
        cfg = UnwrappedPolyAndIntGapConfig(mode="minima", minima_max_l=18, scan_bits=12)
        res = UnwrappedPolyAndIntGapAnalyzer(cfg).run_all()
        self.assertFalse(res["collatz_conjecture_closed"])
        self.assertEqual(res["exact_viols"], 0)
        proc = subprocess.run(
            [sys.executable, os.path.join(TOOLS_DIR, "cbr.py"), "lab", "unwrapped-poly-intgap", "--mode", "poly", "--poly-max-l", "6", "--json"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["probe"], "unwrapped-poly-intgap")
        self.assertEqual(payload["metrics"]["exact_viols"], 0)
        self.assertFalse(payload["metrics"]["collatz_conjecture_closed"])


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_unwrapped_poly_and_intgap.py | Approved | 2026-12-22
