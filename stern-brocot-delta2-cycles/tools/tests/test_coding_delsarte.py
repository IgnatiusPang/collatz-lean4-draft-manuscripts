"""Dual-interpreter pure-stdlib zero-loop unit tests for Round 5 coding/Delsarte/RM."""

from __future__ import annotations

import contextlib
from fractions import Fraction
import io
import json
import unittest

from collatz_cbr.cli import main as cli_main
from collatz_cbr.wall1_lab.bit_circuit_proof_ops import strict_ballot_survivor_cone
from collatz_cbr.wall1_lab.coding_delsarte_analysis import (
    CodingDelsarteAnalyzer,
    CodingDelsarteConfig,
    CodingDelsarteSymbolicEngine,
)
from collatz_cbr.wall1_lab.coding_delsarte_ops import (
    HAS_NUMPY_SCIPY,
    complement_code,
    f2_superset_syndrome,
    fwht_exact_int,
    hamming_distance_and_macwilliams,
    mod16_coset_split_distances,
    rm1_rm2_coset_syndrome_spectrum,
    solve_delsarte_coset_block_exact_frac,
    solve_delsarte_d1_exact_frac,
    solve_delsarte_mod16_split_exact_frac,
    zs_to_codewords,
)


class TestCodingDelsarteRM(unittest.TestCase):
    """Verify exact Krawtchouk/MacWilliams, Fraction Delsarte LP, RM(1)/RM(2), and CLI."""

    def test_coding_delsarte_symbolic_and_identities(self) -> None:
        sym = CodingDelsarteSymbolicEngine.analyse(8)
        self.assertEqual(sym.exact_viols, 0)
        self.assertEqual(sym.krawtchouk_involution_viols, 0)
        self.assertEqual(sym.macwilliams_viols, 0)
        self.assertEqual(sym.k1_wrapped_compl_viols, 0)
        self.assertTrue(sym.k1_unwrapped_broken)
        self.assertEqual(sym.k3_q3_isometry_viols, 0)
        self.assertEqual(sym.k4_wrapped_dual_zero_viols, 0)
        self.assertEqual(sym.rm_orthogonality_viols, 0)
        self.assertEqual(sym.rm2_4_carlet_viols, 0)
        self.assertTrue(sym.foil2_broken)

        # FWHT involution: FWHT(FWHT(v)) == len(v) * v.
        vec = (1, 0, -3, 2, 5, -1, 0, 4)
        self.assertEqual(fwht_exact_int(fwht_exact_int(vec)), tuple(map(lambda x: 8 * x, vec)))

        # Complement isometry on exact A_j, A'_k, and GA(n,2)-invariant RM metrics.
        qs = zs_to_codewords(strict_ballot_survivor_cone(3, 1, 8, 12, excise_cycles=True))
        qc = complement_code(qs, 7)
        hm1 = hamming_distance_and_macwilliams(qs, 7)
        hm2 = hamming_distance_and_macwilliams(qc, 7)
        self.assertEqual(hm1["exact_viols"], 0)
        self.assertEqual(hm1["a_frac"], hm2["a_frac"])
        self.assertEqual(hm1["ap_frac"], hm2["ap_frac"])
        sp1 = mod16_coset_split_distances(qs, 7, full_p_counts=hm1["p_counts"])  # type: ignore[arg-type]
        self.assertTrue(sp1["supported"])
        self.assertEqual(sp1["exact_viols"], 0)

        rm1 = rm1_rm2_coset_syndrome_spectrum(qs, 7, exhaustive_deriv_max_n=7, hm_info=hm1)
        rm2 = rm1_rm2_coset_syndrome_spectrum(qc, 7, exhaustive_deriv_max_n=7, hm_info=hm2)
        self.assertEqual(rm1["rm1_nontriv_max_bias"], rm2["rm1_nontriv_max_bias"])
        self.assertEqual(rm1["rm1_walsh_l4_norm"], rm2["rm1_walsh_l4_norm"])
        self.assertEqual(rm1["rm1_max_3sum_norm"], rm2["rm1_max_3sum_norm"])
        self.assertEqual(rm1["rm2_carlet_nl2_lb_ratio"], rm2["rm2_carlet_nl2_lb_ratio"])

        # Superset zeta sanity: weight-0 mask equals total parity.
        tt = tuple(map(lambda x: 1 if x in frozenset(qs) else 0, range(128)))
        self.assertEqual(f2_superset_syndrome(tt, 7)[0], len(qs) & 1)

        # Direct Delsarte LP dual verification when SciPy is installed.
        if HAS_NUMPY_SCIPY:
            d1 = solve_delsarte_d1_exact_frac(7, hm1["missing_dists"], len(qs), actual_a_frac=hm1["a_frac"])  # type: ignore[arg-type]
            d2 = solve_delsarte_mod16_split_exact_frac(7, sp1, len(qs))
            d3 = solve_delsarte_coset_block_exact_frac(7, sp1, len(qs))
            self.assertTrue(d1["dual_valid"] and d2["dual_valid"] and d3["dual_valid"])
            self.assertEqual(d1["bound_viols"] + d2["bound_viols"] + d3["bound_viols"], 0)
            self.assertEqual(d1["primal_viols"] + d2["primal_viols"] + d3["primal_viols"], 0)
            self.assertGreaterEqual(Fraction(d1["bound_frac_str"]), Fraction(len(qs), 1))  # type: ignore[arg-type]

    def test_coding_delsarte_analyzer_fast_b8(self) -> None:
        cfg = CodingDelsarteConfig(mode="all", max_b=8, min_pos_surv=5, seed=42)
        res = CodingDelsarteAnalyzer(cfg).run_all()
        self.assertEqual(res["exact_viols"], 0)
        self.assertEqual(res["delsarte_dual_viols"], 0)
        self.assertEqual(res["complement_invariance_viols"], 0)
        self.assertTrue(res["foil2_separated"])
        self.assertFalse(res["collatz_conjecture_closed"])
        self.assertIn(res["verdict"], ("KILLED_FULL_FOIL_MATRIX", "SURVIVED_CANDIDATE"))

    def test_coding_delsarte_cli_json_roundtrip(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main(["lab", "coding-delsarte", "--mode", "symbolic", "--json"])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        m = payload["metrics"]
        self.assertEqual(m["exact_viols"], 0)
        self.assertTrue(m["foil2_separated"])
        self.assertTrue(m["symbolic"]["foil2_broken"])
        self.assertFalse(m["collatz_conjecture_closed"])


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_coding_delsarte.py | Approved | 2026-12-22
