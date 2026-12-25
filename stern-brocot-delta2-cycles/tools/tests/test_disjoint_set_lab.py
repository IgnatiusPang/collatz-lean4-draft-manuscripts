"""Dual-interpreter unit tests for Disjoint-Set, Hypercube Partition, and Cordoba-Kakeya Lab."""

from __future__ import annotations

from fractions import Fraction
import io
import json
import contextlib
import unittest

import collatz_cbr as cbr
from collatz_cbr import cli as cbr_cli
from collatz_cbr.wall1_lab import (
    BoundaryAntichainBuilder,
    CordobaKakeyaTubeAnalyzer,
    DisjointBranchSetSampler,
    DisjointPatternFormulaFitter,
    DisjointSetConfig,
    DisjointSetViewAnalyzer,
    DisjointSetViewProbe,
    DualWeightedTruncationAuditEngine,
    HypercubePartitionAnalyzer,
    MaximalBranchDecompositionEngine,
    MinEnvelopePerronEngine,
    Stage1VbarProbeEngine,
    SymbolicKirchhoffOperatorEngine,
    TruncatedSubshiftKirchhoffOracleEngine,
    random_matched_hypercube_partition,
)


def _capture_cli(argv: tuple) -> dict:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = cbr_cli.main(argv)
    if rc != 0:
        raise AssertionError(f"CLI exited with {rc}: {argv}")
    return json.loads(buf.getvalue())


class TestDisjointSetLab(unittest.TestCase):
    """Tests disjointness, Kirchhoff `#389` parity, Plancherel orthogonality, and Cordoba `L^2`."""

    def test_sampler_and_maximal_chain_disjointness(self) -> None:
        sampler = DisjointBranchSetSampler(a_mult=3, c_offset=1)
        builder = BoundaryAntichainBuilder(a_mult=3, c_offset=1)
        roots = builder.four_pow_live_roots(5)
        self.assertEqual(len(roots), 5)
        self.assertTrue(all(map(lambda r: (r & 1) == 1 and r % 3 != 0, roots)))
        part = sampler.partition_odd_cube_fast(bits=10, target_roots=roots, max_steps=300)
        dchk = sampler.verify_pairwise_disjoint(part)
        self.assertTrue(bool(dchk["pairwise_disjoint"]))
        self.assertEqual(dchk["union_size"], 512)

        decomp = MaximalBranchDecompositionEngine(a_mult=3, c_offset=1)
        chain = decomp.build_chain_for_root(11, (1 << 10) - 1)
        self.assertEqual(chain.root, 11)
        self.assertIn(11, chain.members)
        self.assertTrue(chain.live_mod3)

        # Verify 3x-1 cycle basins {1, 5, 17} are pairwise disjoint.
        neg_sampler = DisjointBranchSetSampler(a_mult=3, c_offset=-1)
        neg_part = neg_sampler.partition_odd_cube_fast(bits=10, target_roots=(1, 5, 17), max_steps=300)
        self.assertTrue(bool(neg_sampler.verify_pairwise_disjoint(neg_part)["pairwise_disjoint"]))

    def test_kirchhoff_nilpotency_and_lean389_parity(self) -> None:
        eng_pos = SymbolicKirchhoffOperatorEngine(c_offset=1)
        h1 = eng_pos.exact_martingale_weights(1)
        self.assertEqual(h1[1], Fraction(2, 3))
        self.assertEqual(h1[2], Fraction(4, 3))
        h2 = eng_pos.exact_martingale_weights(2)
        self.assertEqual(h2[1], Fraction(16, 21))
        self.assertEqual(h2[7], Fraction(4, 21))
        self.assertEqual(h2[8], Fraction(44, 21))

        certs = tuple(map(eng_pos.certify_nilpotency_and_spectrum, (1, 2, 3)))
        self.assertTrue(all(map(lambda c: bool(c["kr_equals_rank1_outer"]), certs)))
        self.assertTrue(all(map(lambda c: bool(c["kr_idempotent"]), certs)))
        self.assertTrue(all(map(lambda c: bool(c["lean389_parity_ok"]), certs)))

        eng_neg = SymbolicKirchhoffOperatorEngine(c_offset=-1)
        c2_neg = eng_neg.certify_nilpotency_and_spectrum(2)
        self.assertTrue(bool(c2_neg["kr_equals_rank1_outer"]))
        self.assertEqual(eng_neg.exact_martingale_weights(2)[1], Fraction(44, 21))

        fitter = DisjointPatternFormulaFitter(c_offset=1)
        de_prof = fitter.de0136_singularity_profile(max_level=3)
        self.assertTrue(all(map(lambda row: bool(row["satisfies_de0136"]), de_prof)))

    def test_hypercube_plancherel_hamming_and_cordoba_bounds(self) -> None:
        rand_map = random_matched_hypercube_partition((40, 50, 60), bits=9, seed=7)
        hyp = HypercubePartitionAnalyzer()
        self.assertLess(hyp.cross_set_walsh_orthogonality_defect(rand_map[0], rand_map[1], bits=9), 1e-12)
        summary = hyp.partition_cut_and_walsh_summary(rand_map, bits=9)
        self.assertLess(float(summary["max_plancherel_defect"]), 1e-12)
        self.assertGreater(int(summary["external_cut_edges"]), 0)

        # Inter-set Hamming cut edges between disjoint sets match symmetry.
        e_ab = hyp.inter_set_hamming_cut_edges(rand_map[0], rand_map[1], bits=9)
        e_ba = hyp.inter_set_hamming_cut_edges(rand_map[1], rand_map[0], bits=9)
        self.assertEqual(e_ab, e_ba)

        # Cordoba L^2 Cauchy-Schwarz inequality: lhs / rhs <= 1.0 always.
        kak = CordobaKakeyaTubeAnalyzer()
        cb = kak.cordoba_l2_bush_ratio(tuple(rand_map.values()), mod_2_bits=4, mod_3_exp=2)
        self.assertLessEqual(cb["cordoba_lhs_over_rhs"], 1.0 + 1e-12)
        self.assertGreater(cb["cordoba_lhs_over_rhs"], 0.0)

        ov = kak.shadow_overlap_matrix(rand_map, mod_2_bits=4, mod_3_exp=2)
        self.assertEqual(len(ov["matrix"]), 3)

        # Joint Walsh x mod-3^r character stays bounded in [0, 1].
        jc = hyp.joint_walsh_mod3r_character_max(rand_map[0], bits=9, r_level=2, gamma_samples=(1, 3))
        self.assertGreaterEqual(jc["max_joint_char"], 0.0)
        self.assertLessEqual(jc["max_joint_char"], 1.0 + 1e-12)

    def test_probe_and_all_four_cli_json_roundtrips(self) -> None:
        probe = DisjointSetViewProbe()
        res = probe.run(DisjointSetConfig(bits_list=(8, 10), max_kirchhoff_level=3, max_generations=8))
        self.assertTrue(bool(res.metrics["stage1_kirchhoff_ok"]))

        p1 = _capture_cli(("lab", "disjoint-branch-sample", "--bits", "10", "--json"))
        self.assertTrue(bool(p1["disjoint_check"]["pairwise_disjoint"]))

        p2 = _capture_cli(("lab", "disjoint-kirchhoff-formula", "--max-level", "3", "--json"))
        self.assertTrue(bool(p2["all_nilpotency_ok"]))
        self.assertTrue(bool(p2["all_lean389_parity_ok"]))

        p3 = _capture_cli(("lab", "disjoint-hypercube-kakeya", "--bits", "10", "--json"))
        self.assertLess(float(p3["hypercube"]["max_plancherel_defect"]), 1e-12)

        p4 = _capture_cli(("lab", "disjoint-set-audit", "--bits", "8,10", "--max-level", "3", "--json"))
        self.assertTrue(bool(p4["stage1_kirchhoff_ok"]))
        self.assertFalse(bool(p4["collatz_conjecture_closed"]))

        # Smoke test Stage 1 backward depth layers on a live root.
        sampler = DisjointBranchSetSampler(a_mult=3, c_offset=1)
        layers = sampler.sample_backward_depth_layers(root=5, bits=10, max_generations=8)
        prof = HypercubePartitionAnalyzer().mod3r_self_correction_profile(layers, r_level=2)
        self.assertGreaterEqual(int(prof["num_layers"]), 2)
        self.assertIn("DisjointSetViewAnalyzer", cbr.__all__)

    def test_stage1_vbar_probe_b1_b2_b3_and_cli_json(self) -> None:
        eng = Stage1VbarProbeEngine(c_offset=1)
        parity = eng.verify_solver_fraction_parity(max_check_k=4)
        self.assertTrue(bool(parity["parity_ok"]))
        self.assertLess(float(parity["max_abs_err"]), 1e-12)

        b1 = eng.probe_b1_vbar_and_negative_moments(max_k=6)
        self.assertTrue(bool(b1["all_neg_moments_submartingale"]))
        self.assertGreater(float(b1["min_de0142_log_floor"]), 3.0)

        b2 = eng.probe_b2_top_shell_and_fourier(bits_list=(8, 10), fourier_max_k=4)
        self.assertLess(float(b2["max_parseval_defect"]), 1e-9)
        self.assertGreater(float(b2["wiener_l1_growth_ratio"]), 1.0)

        b3 = eng.probe_b3_starvation_self_correction(bits=10, max_generations=10)
        self.assertGreaterEqual(len(b3["rows"]), 12)

        p5 = _capture_cli(
            (
                "lab",
                "disjoint-stage1-vbar-probe",
                "--max-k",
                "5",
                "--bits",
                "8,10",
                "--fourier-max-k",
                "3",
                "--max-generations",
                "8",
                "--json",
            )
        )
        self.assertTrue(bool(p5["solver_parity"]["parity_ok"]))
        self.assertFalse(bool(p5["collatz_conjecture_closed"]))

    def test_min_envelope_perron_probe_and_cli_json(self) -> None:
        eng = MinEnvelopePerronEngine()
        par2 = eng.verify_exact_fraction_parity(m_depth=2, t_cap=24)
        self.assertTrue(bool(par2["parity_ok"]))
        self.assertLess(float(par2["max_abs_err"]), 1e-12)
        par3 = eng.verify_exact_fraction_parity(m_depth=3, t_cap=24)
        self.assertTrue(bool(par3["parity_ok"]))
        self.assertLess(float(par3["max_abs_err"]), 1e-12)
        sol2 = eng.solve_min_envelope_perron(m_depth=2, iters=60, t_cap=36)
        self.assertGreater(float(sol2["rho_min"]), 0.55)
        self.assertLess(float(sol2["rho_min"]), 0.60)
        p6 = _capture_cli(("lab", "disjoint-min-envelope-probe", "--max-m", "3", "--max-r", "5", "--json"))
        self.assertFalse(bool(p6["collatz_conjecture_closed"]))
        self.assertEqual(len(p6["perron_rows"]), 2)

    def test_truncation_subshift_audit_and_cli_json(self) -> None:
        eng = DualWeightedTruncationAuditEngine()
        par = eng.verify_doubling_parity()
        self.assertTrue(bool(par["parity_ok"]))
        self.assertLess(float(par["max_abs_err"]), 1e-11)
        sub_ok = TruncatedSubshiftKirchhoffOracleEngine().run_oracle_summary()
        self.assertTrue(bool(sub_ok["exact_s1_all_ok"]))
        de141 = eng.audit_de0141_truncated_doob_balance()
        self.assertTrue(bool(de141["blocks_linear_delta_scaling"]))
        p7 = _capture_cli(
            ("lab", "disjoint-truncation-subshift-audit", "--bits", "10,12", "--max-r", "4", "--json")
        )
        self.assertTrue(bool(p7["doubling_parity"]["parity_ok"]))
        self.assertTrue(bool(p7["lean626_subshift_oracle"]["exact_s1_all_ok"]))
        self.assertFalse(bool(p7["collatz_conjecture_closed"]))

    def test_doob_geometric_kernel_and_free_energy_667_audit_exact(self) -> None:
        res = SymbolicKirchhoffOperatorEngine().run_doob_geometric_kernel_and_free_energy_667_audit()
        self.assertEqual(res["milestone"], "#667")
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        self.assertTrue(bool(res["frac_ok"]))
        self.assertTrue(bool(res["fe_ok"]))
        self.assertTrue(bool(res["all_ok"]))
        p3_b2 = next(filter(lambda r: r["p"] == 3 and r["B"] == 2 and r["alpha"] == 1.0, res["free_energy_cases"]))
        self.assertAlmostEqual(float(p3_b2["rho"]), 0.57589, places=4)
        self.assertLess(float(p3_b2["free_energy_residual"]), 1e-12)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_disjoint_set_lab.py | Approved | 2026-12-23
