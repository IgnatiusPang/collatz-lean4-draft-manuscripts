"""Dual-interpreter unit tests for Disjoint-Set, Hypercube Partition, and Cordoba-Kakeya Lab."""

from __future__ import annotations

from fractions import Fraction
import io
import json
import contextlib
import unittest

import collatz_cbr as cbr
from collatz_cbr import cli as cbr_cli
from collatz_cbr.wall1_lab.disjoint_pillai_superblock_ops import PillaiFinitenessAndSuperBlockEngine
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

    def test_random_affine_exact_and_pushforward_mixing_q1_audit(self) -> None:
        aff = SymbolicKirchhoffOperatorEngine().run_random_affine_and_parent_ratio_exact_audit()
        self.assertFalse(bool(aff["collatz_conjecture_closed"]))
        self.assertTrue(bool(aff["all_parent_ratio_exact"]))
        self.assertTrue(bool(aff["all_affine_exact"]))
        self.assertTrue(bool(aff["all_stat_exact"]))
        self.assertTrue(bool(aff["all_ok"]))

        m2 = Stage1VbarProbeEngine().run_pushforward_kernel_mixing_q1_audit(
            specs=(("p3_a1", 3, 1.0, ((3, 1), (4, 2))), ("p3_a2", 3, 2.0, ((3, 1),)))
        )
        self.assertFalse(bool(m2["collatz_conjecture_closed"]))
        if bool(m2["numpy_available"]):
            from functools import reduce
            rows = reduce(
                lambda acc, reg: acc + tuple(reg["rows"]),
                m2["regimes"],  # type: ignore[arg-type]
                (),
            )
            self.assertEqual(len(rows), 3)
            self.assertTrue(all(map(lambda r: float(r["max_mass_err"]) < 1e-10, rows)))
            self.assertTrue(all(map(lambda r: float(r["max_dot_err"]) < 1e-10, rows)))

    def test_primal_thermodynamic_phase_and_policy_dv_q1_audit(self) -> None:
        sampler = DisjointBranchSetSampler(a_mult=3, c_offset=1)
        res = sampler.run_primal_thermodynamic_phase_and_policy_dv_q1_audit(fast_mode=True)
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        b2 = res["pure_stdlib_b2_check"]
        self.assertAlmostEqual(float(b2["rho"]), 0.57589, places=4)
        self.assertLess(float(b2["free_energy_residual"]), 1e-10)
        self.assertLessEqual(float(b2["exp_lb1"]), float(b2["rho"]) + 1e-8)
        if bool(res["numpy_available"]):
            p3_reg = res["regimes"][0]
            p3_b2 = p3_reg["rows"][0]
            self.assertAlmostEqual(float(p3_b2["rho"]), float(b2["rho"]), places=5)
            self.assertLess(float(p3_b2["free_energy_residual"]), 1e-9)
            self.assertLess(float(p3_b2["bellman_res"]), 1e-7)
            self.assertLessEqual(float(p3_b2["exp_lb_B"]), float(p3_b2["rho"]) + 1e-8)
            self.assertLessEqual(float(p3_b2["exp_lb_beta"]), float(p3_b2["rho"]) + 1e-8)
            self.assertGreaterEqual(float(p3_b2["rho_greedy"]), float(p3_b2["rho"]) - 1e-8)
            self.assertLessEqual(float(p3_b2["q_max_over_pi"]), float(p3_b2["rho_pow_neg_b"]) + 1e-6)

    def test_qcusp_bootstrap_and_zech_gauss_q1_audit(self) -> None:
        res = CordobaKakeyaTubeAnalyzer().run_qcusp_bootstrap_and_zech_gauss_q1_audit(fast_mode=True)
        self.assertEqual(res["track"], "G1")
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        self.assertTrue(bool(res["stdlib_odo_isometry"]["all_ok"]))
        self.assertTrue(bool(res["stdlib_gauss_exact"]["all_ok"]))
        moms = dict(map(lambda r: (r["regime"], r), res["stdlib_moments_and_nb"]["moments"]))
        self.assertLess(float(moms["p3_a1"]["e_cq"]), 1.0)
        self.assertLess(float(moms["p5_twin"]["e_cq"]), 1.0)
        self.assertGreater(float(moms["p3_a2"]["e_cq"]), 1.0)
        self.assertGreater(float(moms["p5_a1"]["e_cq"]), 1.0)
        if bool(res["numpy_available"]):
            bar_rows = res["g1a_qcusp_barrier"]["barrier_rows"]
            self.assertTrue(all(map(lambda r: bool(r["clears_1e12"]), filter(lambda r: r["regime"] in ("p3_a1", "p5_twin"), bar_rows))))
            self.assertTrue(all(map(lambda r: float(r["t0_sign"]) > 0.0, filter(lambda r: r["regime"] in ("p3_a2", "p5_a1"), bar_rows))))
            self.assertTrue(all(map(lambda g: float(g["max_err"]) < 1e-12, res["g1c_zech_gauss_dispersion"]["gauss_matrix_checks"])))
            self.assertLess(float(res["g1d_truncated_subifs"]["full_wrap_parity_err"]), 1e-12)
            p3_boot = next(filter(lambda r: r["regime"] == "p3_a1", res["g1b_deep_bootstrap"]["regimes"]))
            self.assertGreater(float(p3_boot["min_theta_all"]), 0.5)

    def test_ultrametric_martingale_and_neg_moment_q1_audit(self) -> None:
        res = DisjointSetViewAnalyzer().run_ultrametric_martingale_and_neg_moment_q1_audit(fast_mode=True)
        self.assertEqual(res["track"], "H1")
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        std_regs = dict(map(lambda r: (r["regime"], r), res["stdlib_exact_checks"]["regimes"]))
        self.assertLess(float(std_regs["p3_a1"]["rho_q"]), 1.0)
        self.assertLess(float(std_regs["p5_twin"]["rho_q"]), 1.0)
        self.assertGreater(float(std_regs["p3_a2"]["rho_q"]), 1.0)
        self.assertGreater(float(std_regs["p5_a1"]["rho_q"]), 1.0)
        self.assertTrue(bool(res["stdlib_exact_checks"]["p3_a1_b2_orth_ok"]))
        if bool(res["numpy_available"]):
            mt_rows = res["h1a_multitype_qcusp"]["rows"]
            self.assertTrue(all(map(lambda r: bool(r["clears_1e12"]), filter(lambda r: r["regime"] in ("p3_a1", "p5_twin"), mt_rows))))
            self.assertTrue(all(map(lambda r: float(r["rho_q"]) > 1.0, filter(lambda r: r["regime"] in ("p3_a2", "p5_a1"), mt_rows))))
            p3_el = next(filter(lambda r: r["regime"] == "p3_a1", res["h1b_ultrametric_elevation"]["regimes"]))
            self.assertTrue(all(map(lambda qr: float(qr["max_orth_err"]) < 1e-10, p3_el["rows"][0]["q_rows"])))
            p3_gp = next(filter(lambda r: r["regime"] == "p3_a1", res["h1d_doubling_cycle_gaps"]["regimes"]))
            self.assertLessEqual(float(p3_gp["rows"][0]["gaps"][0]["lb"]), float(p3_gp["rows"][0]["min_h"]) + 1e-6)

    def test_laplace_powerlaw_bootstrap_and_decorrelation_q1_audit(self) -> None:
        res = DisjointSetViewAnalyzer().run_laplace_powerlaw_bootstrap_and_decorrelation_q1_audit(fast_mode=True)
        self.assertEqual(res["track"], "I1")
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        st = res["stdlib_exact_checks"]
        self.assertTrue(bool(st["exact_2branch_ok"]))
        self.assertTrue(bool(st["carry4_row_stochastic_ok"]))
        self.assertAlmostEqual(float(st["carry4_quarter_sum_abs"]), 1.0, places=9)
        kah = dict(map(lambda r: (r["regime"], float(r["kahane_ratio"])), st["kahane_rows"]))
        self.assertLess(kah["p3_a1"], 1.0)
        self.assertLess(kah["p5_twin"], 1.0)
        self.assertGreater(kah["p3_a2"], 1.0)
        self.assertGreater(kah["p5_a1"], 1.0)
        if bool(res["numpy_available"]):
            self.assertLess(float(res["i1b_h2_prime_bootstrap"]["max_dft_err"]), 1e-11)
            i1a = dict(map(lambda r: (r["regime"], r), res["i1a_h1_and_lq_martingale"]["regimes"]))
            self.assertLess(
                float(i1a["p3_a1"]["rows"][-1]["max_c_phi"]["200"]),
                float(i1a["p3_a2"]["rows"][-1]["max_c_phi"]["200"]),
            )
            self.assertTrue(bool(res["i1b_h2_prime_bootstrap"]["regimes"][0]["rows"][-1]["bootstrap_by_k0"]))
            p3_d = next(filter(lambda r: r["regime"] == "p3_a1", res["i1d_b12_doubling_gaps"]["regimes"]))
            self.assertLessEqual(float(p3_d["rows"][0]["gaps"][0]["lb"]), float(p3_d["rows"][0]["min_h"]) + 1e-6)

    def test_subquadratic_decoupling_and_general_h1_q1_audit(self) -> None:
        res = SymbolicKirchhoffOperatorEngine().run_subquadratic_decoupling_and_general_h1_q1_audit(fast_mode=True)
        self.assertEqual(res["track"], "J1")
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        st = res["stdlib_exact_checks"]
        self.assertTrue(bool(st["all_ok"]))
        self.assertEqual(st["eq_err_h_p3"], "0")
        self.assertEqual(st["eq_err_d_p3"], "0")
        self.assertEqual(st["eq_err_h_p5"], "0")
        self.assertTrue(bool(st["hellinger_cs_p3_ok"]))
        if bool(res["numpy_available"]):
            j1a = dict(map(lambda r: (r["regime"], r), res["j1a_wd_eps_and_m3"]["regimes"]))
            self.assertGreater(float(j1a["p3_a1"]["rows"][-1]["quantile_rows"][-1]["min_gamma_Lap"]), 1.5)
            self.assertGreater(float(j1a["p5_twin"]["rows"][-1]["quantile_rows"][-1]["min_gamma_Lap"]), 1.5)
            m1 = dict(map(lambda r: (r["regime"], r), res["j1b_m1_coupled_kernel"]["regimes"]))
            self.assertLess(float(m1["p3_a1"]["rows"][-1]["s2"]), 1.0)
            j1c = dict(map(lambda r: (r["regime"], r), res["j1c_general_h1_tao_kahane"]["regimes"]))
            self.assertLess(float(j1c["p3_a1"]["kahane_ratio"]), 1.0)
            self.assertLess(float(j1c["p5_twin"]["kahane_ratio"]), 1.0)
            self.assertGreater(float(j1c["p3_a2"]["kahane_ratio"]), 1.0)
            self.assertGreater(float(j1c["p5_a1"]["kahane_ratio"]), 1.0)
            self.assertLess(float(j1c["p3_a1"]["kahane_rows"][0]["eq_err_h"]), 1e-12)
            self.assertLess(float(j1c["p3_a1"]["kahane_rows"][0]["eq_err_d"]), 1e-12)

    def test_ultrametric_muckenhoupt_and_odometer_cv0_q1_audit(self) -> None:
        res = PillaiFinitenessAndSuperBlockEngine().run_ultrametric_muckenhoupt_and_odometer_cv0_q1_audit(fast_mode=True)
        self.assertEqual(res["track"], "K1")
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        st = res["stdlib_exact_checks"]
        self.assertTrue(bool(st["all_ok"]))
        self.assertEqual(st["p5_l2_fib_err"], "0")
        self.assertEqual(st["shell_scale_err"], "0")
        self.assertEqual(st["odom_ann_err"], "0")
        self.assertEqual(st["layer_cake_err"], "0")
        if bool(res["numpy_available"]):
            mk = dict(map(lambda r: (r["regime"], r), res["k1a_muckenhoupt"]["regimes"]))
            self.assertTrue(all(map(lambda r: abs(float(r["rh_diff"])) < 1e-12, mk["p3_a1"]["rows"])))
            self.assertTrue(all(map(lambda r: abs(float(r["rh_diff"])) < 1e-12, mk["p5_twin"]["rows"])))
            self.assertLess(float(mk["p3_a1"]["rows"][-1]["a_inf_max"]), float(mk["p3_a2"]["rows"][-1]["a_inf_max"]))
            self.assertLess(float(mk["p5_twin"]["rows"][-1]["a_inf_max"]), float(mk["p5_a1"]["rows"][-1]["a_inf_max"]))
            self.assertGreater(float(mk["p3_a1"]["rows"][-1]["cf_q_star"]), 0.0)

    def test_offcentral_shell_and_p5_hit_chain_bellman_fekete(self) -> None:
        from collatz_cbr.wall1_lab.disjoint_offcentral_shell_and_fekete import (
            bellman_defect_scaling_np,
            exact_fekete_interval_cert_frac,
            fixed_total_shell_summary_exact,
            fixed_total_shell_window_np,
            geometric_entropy_surplus,
            multistep_fekete_profile_np,
            sb677_mandelbrot_lq_control,
            subcritical_and_lq_regime_profile_np,
            syracuse_typical_slope,
            verify_shell_mixture_parity,
        )
        from collatz_cbr.wall1_lab.disjoint_q1_primitives import HAS_NUMPY

        self.assertAlmostEqual(syracuse_typical_slope(1.0), 2.0, places=12)
        g3 = geometric_entropy_surplus(3, 0.80)
        self.assertGreater(g3["surplus_nats"], 0.40)
        self.assertLess(g3["c2_factor"], 1.0)
        sb_ctrl = sb677_mandelbrot_lq_control(max_level=4, q_exp=1.25)
        self.assertLess(float(sb_ctrl["l2_bounded_branching_ratio_ew2_div_3"]), 1.0)
        self.assertLess(float(sb_ctrl["rows"][-1]["min_H"]), 1e-7)

        rows = fixed_total_shell_summary_exact(prime_p=3, n_steps=3, s_targets=(6, 7))
        self.assertEqual(len(rows), 2)
        self.assertEqual(int(rows[0]["s"]), 6)
        self.assertGreater(float(rows[0]["lq_phi_u"]), 1.0)

        parity = verify_shell_mixture_parity(prime_p=3, alpha=1.0, n_steps=3, s_max=18)
        self.assertLess(float(parity["max_abs_err"]), 1e-3)

        cert = exact_fekete_interval_cert_frac(
            prime_p=5,
            q_lo=Fraction(6368, 10000),
            q_hi=Fraction(6370, 10000),
            max_level=2,
        )
        self.assertEqual(int(cert["p"]), 5)
        self.assertGreater(float(cert["levels"][0]["ratio_h1_root_lo"]), 0.316)

        if HAS_NUMPY:
            win = fixed_total_shell_window_np(prime_p=3, n_steps=4, s_targets=(8, 9))
            self.assertEqual(len(win), 2)
            self.assertGreater(float(win[0]["lq_phi_u"]), 1.0)
            prof = multistep_fekete_profile_np(prime_p=5, alpha=0.6509186, max_level=4)
            self.assertEqual(len(prof), 3)
            self.assertGreater(float(prof[-1]["ratio_m1_root"]), 0.34)
            sub_p3 = subcritical_and_lq_regime_profile_np(prime_p=3, alpha=0.80, max_level=5, q_exp=1.25)
            self.assertEqual(len(sub_p3["rows"]), 5)
            self.assertLess(float(sub_p3["rows"][-1]["l2_norm"]), 2.0)
            bell = bellman_defect_scaling_np(prime_p=3, alpha=1.0, b_levels=(2, 3), iters=200)
            self.assertEqual(len(bell["rows"]), 2)
            self.assertTrue(bool(bell["rows"][-1]["converged"]))

    def test_wall2_maynard_l1_and_shmerkin_lq_falsifier(self) -> None:
        from collatz_cbr.wall1_lab.wall2_maynard_shmerkin_falsifier import (
            maynard_l1_sieve_horizon_audit,
            shmerkin_wu_lq_flattening_horizon_audit,
        )

        m8 = maynard_l1_sieve_horizon_audit(t_len=8, a_val=3, c_val=1)
        self.assertLess(float(m8["pm_c_symmetry_max_abs_diff"]), 1e-12)
        self.assertGreater(float(m8["total_l1_nonzero"]), 1.0)
        s8 = shmerkin_wu_lq_flattening_horizon_audit(t_len=8, a_val=3, c_val=1)
        self.assertLess(float(s8["mass_conservation_err"]), 1e-12)
        self.assertTrue(all(map(lambda r: float(r["pm_c_base_diff"]) < 1e-12, s8["q_rows"])))
        self.assertTrue(all(map(lambda r: float(r["pm_c_self_diff"]) < 1e-12, s8["q_rows"])))

    def test_disjoint_multinomial_type_shell_corridors(self) -> None:
        from fractions import Fraction
        from collatz_cbr.wall1_lab.disjoint_multinomial_type_shell import (
            evaluate_corridor_b_l2_ancestor,
            pin1_capped_shell_counts_exact,
            pin1_capped_shell_counts_np,
            stationary_h_np,
            summarise_pin1_shell,
            typical_p1_and_slope,
        )
        from collatz_cbr.wall1_lab.disjoint_padic_transfer_base import exact_h0_seed_frac
        from collatz_cbr.wall1_lab.disjoint_q1_primitives import HAS_NUMPY

        p1, mu = typical_p1_and_slope(1.0)
        self.assertAlmostEqual(p1, 0.5, places=12)
        self.assertAlmostEqual(mu, 2.0, places=12)

        ex_map = pin1_capped_shell_counts_exact(3, 4, 10, 2, mod_power=4)
        np_arr, tot = pin1_capped_shell_counts_np(3, 4, 10, 2, mod_power=4)
        self.assertEqual(tot, sum(ex_map.values()))
        self.assertTrue(all(map(lambda r: int(np_arr[r]) == ex_map.get(r, 0), range(81))))

        s_p3 = summarise_pin1_shell(3, 4, 9, 2)
        self.assertGreater(int(s_p3["zero_units"]), 0)
        self.assertEqual(float(s_p3["min_phiU"]), 0.0)

        if HAS_NUMPY:
            import numpy as np

            h1_ref = exact_h0_seed_frac(3, 1, Fraction(1, 2), Fraction(3, 2))
            h3, _ = stationary_h_np(3, 1.0, 3)
            obs_ratio = float(np.mean(h3[1::3])) / float(np.mean(h3[2::3]))
            self.assertAlmostEqual(obs_ratio, float(h1_ref[1] / h1_ref[2]), places=10)

            b_a050 = evaluate_corridor_b_l2_ancestor(3, 0.50, 2, 6, 20, 6)
            self.assertGreater(float(b_a050["cs_lb_units"]), 0.0)
            b_a080 = evaluate_corridor_b_l2_ancestor(3, 0.80, 2, 6, 14, 6)
            self.assertEqual(int(b_a080["min_fibre_words"]), 0)
            self.assertLess(float(b_a080["cs_lb_units"]), 0.0)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_disjoint_set_lab.py | Approved | 2027-01-01
