"""Zero-Lean sprints batch C (DE-0237+)."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import unittest

from . import TOOLS_DIR
from collatz_cbr import (
    BurgessKummerComplexityConfig,
    BurgessKummerComplexityProbe,
    ChangPadeCoalescenceConfig,
    ChangPadeCoalescenceProbe,
    CircuitPositiveExcessAndTargetAnchorHypothesis,
    DualBaseCarryAndComplexityAnchorHypothesis,
    JacobiHenselPolynomialAnchorHypothesis,
    LOG2_DIV_LOG3,
    MahlerIncidenceSyracuseConfig,
    MahlerIncidenceSyracuseProbe,
    OddJacobiNewtonConfig,
    OddJacobiNewtonProbe,
    Orbit,
    PadeCoalescenceAnchorHypothesis,
    SaddleGowersUltrametricConfig,
    SaddleGowersUltrametricProbe,
    ShortcutMap,
    SignedTransportZsigmondyConfig,
    SignedTransportZsigmondyProbe,
    SyracuseHeadroomAndBipartiteAnchorHypothesis,
    TargetBenfordCircuitConfig,
    TargetBenfordCircuitProbe,
    ToeplitzSieveSliceConfig,
    ToeplitzSieveSliceProbe,
    TwoHorizonSliceAndModulusAnchorHypothesis,
    UltrametricBranchingAndQuadraticAnchorHypothesis,
    Verdict,
    ZsigmondyExtinctionAnchorHypothesis,
    benford_furstenberg_convergent_audit,
    benford_furstenberg_convergent_profile,
    bipartite_incidence_schatten_audit,
    bipartite_incidence_schatten_profile,
    burgess_multiplicative_dilation_audit,
    burgess_multiplicative_dilation_profile,
    carry_polynomial_newton_audit,
    carry_polynomial_newton_profile,
    circuit_positive_excess_foil26_audit,
    coalescence_forest_preimage_audit,
    coalescence_forest_preimage_profile,
    critical_horizon_extinction_audit,
    critical_horizon_extinction_profile,
    dual_base_carry_foil26_audit,
    dual_base_kummer_carry_audit,
    dual_base_kummer_carry_profile,
    exact_mu_table_ac,
    gauss_lagrange_reduce_2d,
    gowers_u3_and_quadratic_bias_audit,
    gowers_u3_and_quadratic_bias_profile,
    hermitian_toeplitz_selberg_bound,
    jacobi_hensel_foil26_audit,
    jacobi_smoothness_orbit_audit,
    jacobi_smoothness_orbit_profile,
    jacobi_symbol,
    kappa_circuit_cofactor_lte_audit,
    kappa_circuit_cofactor_lte_profile,
    large_sieve_prime_survivor_audit,
    large_sieve_prime_survivor_profile,
    large_spectrum_chang_croot_audit,
    large_spectrum_chang_croot_profile,
    mahler_kkl_influence_audit,
    mahler_kkl_influence_profile,
    mult_order_mod_prime,
    odd_char_sign_asymmetry_audit,
    odd_char_sign_asymmetry_profile,
    pade_coalescence_foil26_audit,
    pade_lattice_cf_audit,
    pade_lattice_cf_profile,
    saddle_circle_hamming_majorant_audit,
    saddle_circle_hamming_majorant_profile,
    saddle_circle_transfer_spectrum,
    selberg_toeplitz_and_fejerq_audit,
    selberg_toeplitz_and_fejerq_profile,
    signed_transport_even_odd_audit,
    signed_transport_even_odd_profile,
    syracuse_headroom_foil26_audit,
    syracuse_renewal_headroom_audit,
    syracuse_renewal_headroom_profile,
    symbolic_complexity_sturmian_audit,
    symbolic_complexity_sturmian_profile,
    target_shell_conductor_spectrum_audit,
    target_shell_conductor_spectrum_profile,
    two_horizon_slice_anchor_foil26_audit,
    two_horizon_vslice_bilinear_audit,
    two_horizon_vslice_bilinear_profile,
    ultrametric_branching_and_riesz_audit,
    ultrametric_branching_and_riesz_profile,
    ultrametric_quadratic_anchor_foil26_audit,
    zsigmondy_extinction_foil26_audit,
    zsigmondy_prime_collision_audit,
    zsigmondy_prime_collision_profile,
)


class TestWall1LabSprintsC(unittest.TestCase):
    def test_toeplitz_sieve_slice_sprint(self) -> None:
        # 1. Domain ops: Levinson-Durbin Selberg-Lambda^2, Vaaler/Fejer-q, Large Sieve, & v-slice.
        mu8 = exact_mu_table_ac(8, LOG2_DIV_LOG3, 3, 1)
        t_res = hermitian_toeplitz_selberg_bound(mu8, x0=1, degree_r=31, ridge=1e-12)
        self.assertEqual(t_res["majorant_viol"], 0)
        self.assertLess(float(t_res["solve_err"]), 1e-8)
        self.assertLess(float(t_res["phi_at_x0_err"]), 1e-8)
        self.assertLess(float(t_res["exact_expectation_err"]), 1e-8)
        self.assertGreaterEqual(float(t_res["selberg_bound"]), float(t_res["true_mass"]) - 1e-10)

        p1 = selberg_toeplitz_and_fejerq_profile(
            b_len=8, k_bits=6, a_val=3, c_val=1, include_toeplitz=True, include_ballot=True
        )
        self.assertEqual(p1["maj_viols"], 0)
        self.assertLess(float(p1["spec_id_err"]), 1e-9)
        self.assertEqual(p1["toep_maj_viols"], 0)
        self.assertLess(float(p1["toep_solve_err"]), 1e-8)
        self.assertLess(float(p1["toep_expect_err"]), 1e-8)
        self.assertLess(float(p1["toep_phi0_err"]), 1e-8)
        self.assertLess(float(p1["toep_refl_err"]), 1e-9)
        self.assertEqual(p1["bal_maj_viols"], 0)
        self.assertEqual(p1["bal_toep_maj_viol"], 0)

        p2 = large_sieve_prime_survivor_profile(b_len=8, horizons=(8, 16, 24), max_prime=31, a_val=3, c_val=1)
        self.assertEqual(p2["alg_viols"], 0)
        self.assertEqual(p2["ls_viols"], 0)
        self.assertEqual(p2["mod3_odd_viols"], 0)

        p3 = two_horizon_vslice_bilinear_profile(b_len=4, k_len=8, a_val=3, c_val=1, check_reflection=True)
        self.assertEqual(p3["prefix_div_viols"], 0)
        self.assertEqual(p3["u_even_viols"], 0)
        self.assertEqual(p3["affine_viols"], 0)
        self.assertEqual(p3["cons_viols"], 0)
        self.assertEqual(p3["refl_viols"], 0)
        self.assertLess(float(p3["bilin_fft_err"]), 1e-8)
        self.assertLess(float(p3["parseval_err"]), 1e-8)

        # 2. Hypothesis & 4 sprint audits, probe, and CLI `--json` parity.
        hyp_bare = TwoHorizonSliceAndModulusAnchorHypothesis(require_unit_c=False)
        hyp_unit = TwoHorizonSliceAndModulusAnchorHypothesis(require_unit_c=True)
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(3, -1), 17, 126)))
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(5, 1), 7, 126)))
        self.assertFalse(hyp_unit.applies(Orbit(ShortcutMap(3, 13), 79, 126)))

        a1 = selberg_toeplitz_and_fejerq_audit(max_bits=10, max_toeplitz_bits=8, max_ballot_bits=8)
        self.assertEqual(a1["maj_viols"], 0)
        self.assertEqual(a1["spec_id_viols"], 0)
        self.assertEqual(a1["toep_maj_viols"], 0)
        self.assertEqual(a1["toep_solve_viols"], 0)
        self.assertEqual(a1["toep_expect_viols"], 0)
        self.assertEqual(a1["toep_phi0_viols"], 0)
        self.assertEqual(a1["toep_refl_viols"], 0)
        self.assertEqual(a1["bal_viols"], 0)
        self.assertEqual(a1["f5_viols"], 0)

        a2 = large_sieve_prime_survivor_audit(max_census_bits=8, max_prime=31)
        self.assertEqual(a2["alg_viols"], 0)
        self.assertEqual(a2["ls_viols"], 0)
        self.assertEqual(a2["mod3_odd_viols"], 0)
        self.assertTrue(a2["foil2_separated"])

        a3 = two_horizon_vslice_bilinear_audit(max_vslice_k=8)
        self.assertEqual(a3["prefix_div_viols"], 0)
        self.assertEqual(a3["u_even_viols"], 0)
        self.assertEqual(a3["affine_viols"], 0)
        self.assertEqual(a3["cons_viols"], 0)
        self.assertEqual(a3["refl_viols"], 0)
        self.assertEqual(a3["bilin_fft_viols"], 0)
        self.assertEqual(a3["parseval_viols"], 0)
        self.assertTrue(a3["foil2_separated"])

        a4 = two_horizon_slice_anchor_foil26_audit(max_foil_bits=8)
        self.assertEqual(a4["foil_div_viols"], 0)
        self.assertTrue(a4["foil2_separated"])
        self.assertEqual(a4["bare_verdict"], Verdict.KILLED.value)
        self.assertTrue(a4["unit_per_only"])

        res = ToeplitzSieveSliceProbe().run(
            ToeplitzSieveSliceConfig(
                max_bits=10,
                max_toeplitz_bits=8,
                max_ballot_bits=8,
                max_census_bits=8,
                max_prime=31,
                max_vslice_k=8,
                max_foil_bits=8,
            )
        )
        self.assertEqual(res.metrics["exact_viols"], 0)
        self.assertEqual(res.verdict, Verdict.KILLED)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "toeplitz-sieve-slice",
                "--max-bits",
                "10",
                "--max-toeplitz-bits",
                "8",
                "--max-ballot-bits",
                "8",
                "--max-census-bits",
                "8",
                "--max-prime",
                "31",
                "--max-vslice-k",
                "8",
                "--max-foil-bits",
                "8",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], res.verdict.value)
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_saddle_gowers_ultrametric_sprint(self) -> None:
        # 1. Domain ops: saddle-circle Parseval, Mersenne-free Hamming slice, Gowers U^3, & 2-adic branching.
        s8 = saddle_circle_transfer_spectrum(8, theta=0.75, a_val=3, c_val=1)
        self.assertEqual(len(s8), 256)

        p1 = saddle_circle_hamming_majorant_profile(b_len=8, k_bits=6, a_val=3, c_val=1, include_toeplitz=True)
        self.assertLess(float(p1["parseval_circle_err"]), 1e-10)
        self.assertLess(float(p1["slice_phys_err"]), 1e-10)
        self.assertLess(float(p1["mersenne_zero_err"]), 1e-11)
        self.assertLess(float(p1["refl_err"]), 1e-10)
        self.assertEqual(p1["max_atom_mult"], 1)
        self.assertEqual(p1["maj_viols"], 0)
        self.assertEqual(p1["toep_maj_viols"], 0)

        p2 = gowers_u3_and_quadratic_bias_profile(
            b_len=8, horizons=(16, 24), a_val=3, c_val=1, check_direct_u3_fft=True
        )
        self.assertEqual(p2["alg_viols"], 0)
        self.assertLess(float(p2["eplus_fft_err"]), 1e-8)
        self.assertLess(float(p2["u3_fft_err"]), 1e-8)
        self.assertLess(float(p2["ap3_fft_err"]), 1e-8)
        self.assertEqual(p2["mono_viols"], 0)

        p3 = ultrametric_branching_and_riesz_profile(b_len=8, horizons=(16, 24), a_val=3, c_val=1)
        self.assertEqual(p3["alg_viols"], 0)
        self.assertEqual(p3["split_viols"], 0)
        self.assertEqual(p3["diff_law_viols"], 0)
        self.assertEqual(p3["even_margin_viols"], 0)
        self.assertEqual(p3["s01_a3_viols"], 0)

        p3_f5 = ultrametric_branching_and_riesz_profile(b_len=8, horizons=(16,), a_val=5, c_val=1)
        self.assertGreater(int(p3_f5["l2b_row"]["s1_pairs"]), 0)

        # 2. Hypothesis & 4 sprint audits, probe, and CLI `--json` parity.
        hyp_bare = UltrametricBranchingAndQuadraticAnchorHypothesis(require_unit_c=False)
        hyp_unit = UltrametricBranchingAndQuadraticAnchorHypothesis(require_unit_c=True)
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(3, -1), 17, 126)))
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(5, 1), 7, 126)))
        self.assertFalse(hyp_unit.applies(Orbit(ShortcutMap(3, 13), 79, 126)))

        a1 = saddle_circle_hamming_majorant_audit(max_bits=10, max_toeplitz_bits=8)
        self.assertEqual(a1["parseval_viols"], 0)
        self.assertEqual(a1["slice_phys_viols"], 0)
        self.assertEqual(a1["mersenne_viols"], 0)
        self.assertEqual(a1["refl_viols"], 0)
        self.assertEqual(a1["maj_viols"], 0)
        self.assertEqual(a1["toep_maj_viols"], 0)

        a2 = gowers_u3_and_quadratic_bias_audit(max_census_bits=8, max_direct_u3_bits=8)
        self.assertEqual(a2["alg_viols"], 0)
        self.assertEqual(a2["eplus_fft_viols"], 0)
        self.assertEqual(a2["u3_fft_viols"], 0)
        self.assertEqual(a2["ap3_fft_viols"], 0)
        self.assertEqual(a2["mono_viols"], 0)

        a3 = ultrametric_branching_and_riesz_audit(max_census_bits=8)
        self.assertEqual(a3["alg_viols"], 0)
        self.assertEqual(a3["split_viols"], 0)
        self.assertEqual(a3["diff_law_viols"], 0)
        self.assertEqual(a3["even_margin_viols"], 0)
        self.assertEqual(a3["s01_a3_viols"], 0)
        self.assertTrue(a3["foil2_separated"])

        a4 = ultrametric_quadratic_anchor_foil26_audit(max_foil_bits=8)
        self.assertEqual(a4["foil_div_viols"], 0)
        self.assertTrue(a4["foil2_separated"])
        self.assertEqual(a4["bare_verdict"], Verdict.KILLED.value)
        self.assertTrue(a4["unit_per_only"])

        res = SaddleGowersUltrametricProbe().run(
            SaddleGowersUltrametricConfig(
                max_bits=10,
                max_toeplitz_bits=8,
                max_census_bits=8,
                max_direct_u3_bits=8,
                max_foil_bits=8,
            )
        )
        self.assertEqual(res.metrics["exact_viols"], 0)
        self.assertEqual(res.verdict, Verdict.KILLED)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "saddle-gowers-ultrametric",
                "--max-bits",
                "10",
                "--max-toeplitz-bits",
                "8",
                "--max-census-bits",
                "8",
                "--max-direct-u3-bits",
                "8",
                "--max-foil-bits",
                "8",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], res.verdict.value)
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_target_benford_circuit_sprint(self) -> None:
        # 1. Domain ops: multi-horizon target-shell, Benford-Furstenberg, & kappa-circuit LTE.
        p1 = target_shell_conductor_spectrum_profile(max_horizon_l=10)
        self.assertEqual(p1["low_cond_viols"], 0)
        self.assertEqual(p1["iv_viols"], 0)
        self.assertEqual(p1["shift_viols"], 0)
        self.assertEqual(p1["conj_viols"], 0)
        self.assertEqual(p1["parseval_viols"], 0)
        self.assertEqual(p1["f1a_im_viols"], 0)
        self.assertEqual(p1["f1a_re_viols"], 0)
        self.assertEqual(p1["f5_viols"], 0)
        self.assertTrue(p1["foil2_separated"])

        p2 = benford_furstenberg_convergent_profile(max_bits=8)
        self.assertEqual(p2["drift_id_viols"], 0)
        self.assertEqual(p2["drift_sign_viols"], 0)
        self.assertEqual(p2["foliation_viols"], 0)
        self.assertEqual(p2["benford_base_viols"], 0)
        self.assertTrue(p2["foil2_separated"])

        p3 = kappa_circuit_cofactor_lte_profile(max_bits=8)
        self.assertEqual(p3["cofactor_odd_viols"], 0)
        self.assertEqual(p3["coupling_viols"], 0)
        self.assertEqual(p3["sign_viols"], 0)
        self.assertEqual(p3["telescope_viols"], 0)
        self.assertEqual(p3["lte_odd_s_viols"], 0)
        self.assertEqual(p3["lte_even_s_viols"], 0)
        self.assertEqual(p3["foil2_v3_zero_viols"], 0)
        self.assertTrue(p3["foil2_separated"])

        # 2. Hypothesis & 4 sprint audits, probe, and CLI `--json` parity.
        hyp_bare = CircuitPositiveExcessAndTargetAnchorHypothesis(require_unit_nonreturn=False)
        hyp_unit = CircuitPositiveExcessAndTargetAnchorHypothesis(require_unit_nonreturn=True)
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(3, -1), 17, 126)))
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(5, 1), 7, 126)))
        self.assertFalse(hyp_unit.applies(Orbit(ShortcutMap(3, 13), 79, 126)))

        a1 = target_shell_conductor_spectrum_audit(max_horizon_l=10)
        self.assertEqual(a1["parseval_viols"], 0)
        self.assertEqual(a1["f1a_im_viols"], 0)
        a2 = benford_furstenberg_convergent_audit(max_bits=8)
        self.assertEqual(a2["drift_id_viols"], 0)
        self.assertEqual(a2["foliation_viols"], 0)
        a3 = kappa_circuit_cofactor_lte_audit(max_bits=8)
        self.assertEqual(a3["coupling_viols"], 0)
        self.assertEqual(a3["telescope_viols"], 0)
        self.assertEqual(a3["lte_even_s_viols"], 0)
        a4 = circuit_positive_excess_foil26_audit(max_foil_bits=8)
        self.assertEqual(a4["foil_tel_viols"], 0)
        self.assertTrue(a4["foil2_separated"])
        self.assertTrue(a4["unit_per_only"])

        res = TargetBenfordCircuitProbe().run(
            TargetBenfordCircuitConfig(max_horizon_l=10, max_bits=8, max_foil_bits=8)
        )
        self.assertEqual(res.metrics["exact_viols"], 0)
        self.assertEqual(res.verdict, Verdict.KILLED)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "target-benford-circuit",
                "--max-horizon-l",
                "10",
                "--max-bits",
                "8",
                "--max-foil-bits",
                "8",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], res.verdict.value)
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_mahler_incidence_syracuse_sprint(self) -> None:
        # 1. Domain library profiles: zero exact violations & Foil 2 separation.
        p1 = mahler_kkl_influence_profile(max_bits=8, max_mahler_k=6)
        self.assertEqual(p1["series_viols"], 0)
        self.assertEqual(p1["scale_viols"], 0)
        self.assertEqual(p1["flip_viols"], 0)
        self.assertEqual(p1["flip_v2_viols"], 0)
        self.assertEqual(p1["mahler_recon_viols"], 0)
        self.assertEqual(p1["parseval_viols"], 0)
        self.assertEqual(p1["inf_id_viols"], 0)
        self.assertEqual(p1["poincare_viols"], 0)
        self.assertTrue(p1["foil2_separated"])

        p2 = bipartite_incidence_schatten_profile(max_bits=8)
        self.assertEqual(p2["prefix_zero_viols"], 0)
        self.assertEqual(p2["affine_step_viols"], 0)
        self.assertEqual(p2["trace_viols"], 0)
        self.assertEqual(p2["rect_id_viols"], 0)
        self.assertEqual(p2["gram_ref_viols"], 0)
        self.assertTrue(p2["foil2_separated"])

        p3 = syracuse_renewal_headroom_profile(max_bits=8)
        self.assertEqual(p3["syr_eq_viols"], 0)
        self.assertEqual(p3["headroom_viols"], 0)
        self.assertEqual(p3["overshoot_viols"], 0)
        self.assertEqual(p3["mod3_lock_viols"], 0)
        self.assertTrue(p3["foil2_separated"])

        # 2. Hypothesis & 4 sprint audits, probe, and CLI `--json` parity.
        hyp_bare = SyracuseHeadroomAndBipartiteAnchorHypothesis(require_unit_nonreturn=False)
        hyp_unit = SyracuseHeadroomAndBipartiteAnchorHypothesis(require_unit_nonreturn=True)
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(3, -1), 17, 126)))
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(5, 1), 7, 126)))
        self.assertFalse(hyp_unit.applies(Orbit(ShortcutMap(3, 13), 79, 126)))

        a1 = mahler_kkl_influence_audit(max_bits=8, max_mahler_k=6)
        self.assertEqual(a1["mahler_recon_viols"], 0)
        self.assertEqual(a1["inf_id_viols"], 0)
        a2 = bipartite_incidence_schatten_audit(max_bits=8)
        self.assertEqual(a2["rect_id_viols"], 0)
        self.assertEqual(a2["trace_viols"], 0)
        a3 = syracuse_renewal_headroom_audit(max_bits=8)
        self.assertEqual(a3["syr_eq_viols"], 0)
        self.assertEqual(a3["mod3_lock_viols"], 0)
        a4 = syracuse_headroom_foil26_audit(max_foil_bits=8)
        self.assertEqual(a4["foil_syr_viols"], 0)
        self.assertTrue(a4["foil2_separated"])
        self.assertTrue(a4["unit_per_only"])

        res = MahlerIncidenceSyracuseProbe().run(
            MahlerIncidenceSyracuseConfig(max_bits=8, max_mahler_k=6, max_foil_bits=8)
        )
        self.assertEqual(res.metrics["exact_viols"], 0)
        self.assertEqual(res.verdict, Verdict.KILLED)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "mahler-incidence-syracuse",
                "--max-bits",
                "8",
                "--max-mahler-k",
                "6",
                "--max-foil-bits",
                "8",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], res.verdict.value)
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_burgess_kummer_complexity_sprint(self) -> None:
        # 1. Domain ops: multiplicative-dilation Burgess, dual-base Kummer carry, & F_2 complexity.
        p1 = burgess_multiplicative_dilation_profile(max_bits=8, max_ballot_bits=8)
        self.assertEqual(p1["hj_iso_viols"], 0)
        self.assertEqual(p1["wk_mellin_viols"], 0)
        self.assertEqual(p1["f1a_conj_viols"], 0)
        self.assertEqual(p1["burgess_ineq_viols"], 0)
        self.assertTrue(p1["foil2_separated"])

        p2 = dual_base_kummer_carry_profile(max_bits=8)
        self.assertEqual(p2["k2_kummer_viols"], 0)
        self.assertEqual(p2["k2_tele_viols"], 0)
        self.assertEqual(p2["k3_kummer_viols"], 0)
        self.assertEqual(p2["k3_tele_viols"], 0)
        self.assertTrue(p2["foil2_separated"])

        p3 = symbolic_complexity_sturmian_profile(max_bits=8)
        self.assertEqual(p3["bm_rec_viols"], 0)
        self.assertEqual(p3["hankel_bound_viols"], 0)
        self.assertEqual(p3["periodic_bm_viols"], 0)
        self.assertTrue(p3["foil2_separated"])

        # 2. Hypothesis, 4 sprint audits, probe, & CLI `--json` parity.
        hyp_bare = DualBaseCarryAndComplexityAnchorHypothesis(require_shell_nonreturn=False)
        hyp_unit = DualBaseCarryAndComplexityAnchorHypothesis(require_shell_nonreturn=True)
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(3, -1), 17, 126)))
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(5, 1), 7, 126)))
        self.assertFalse(hyp_unit.applies(Orbit(ShortcutMap(3, 13), 79, 126)))

        a1 = burgess_multiplicative_dilation_audit(max_bits=8, max_ballot_bits=8)
        self.assertEqual(a1["hj_iso_viols"], 0)
        self.assertEqual(a1["burgess_ineq_viols"], 0)
        a2 = dual_base_kummer_carry_audit(max_bits=8)
        self.assertEqual(a2["k2_kummer_viols"], 0)
        self.assertEqual(a2["k3_tele_viols"], 0)
        a3 = symbolic_complexity_sturmian_audit(max_bits=8)
        self.assertEqual(a3["bm_rec_viols"], 0)
        self.assertEqual(a3["hankel_bound_viols"], 0)
        a4 = dual_base_carry_foil26_audit(max_foil_bits=8)
        self.assertEqual(a4["foil_kummer_viols"], 0)
        self.assertTrue(a4["foil2_separated"])
        self.assertTrue(a4["unit_per_only"])

        res = BurgessKummerComplexityProbe().run(
            BurgessKummerComplexityConfig(max_bits=8, max_ballot_bits=8, max_foil_bits=8)
        )
        self.assertEqual(res.metrics["exact_viols"], 0)
        self.assertEqual(res.verdict, Verdict.KILLED)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "burgess-kummer-complexity",
                "--max-bits",
                "8",
                "--max-ballot-bits",
                "8",
                "--max-foil-bits",
                "8",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], res.verdict.value)
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_odd_jacobi_newton_sprint(self) -> None:
        # 1. Exact Jacobi symbol + domain ops (odd-char spectrum, Jacobi/smoothness, carry poly).
        self.assertEqual(jacobi_symbol(3, 5), -1)
        self.assertEqual(jacobi_symbol(4, 15), 1)
        self.assertEqual(jacobi_symbol(6, 15), 0)

        p1 = odd_char_sign_asymmetry_profile(max_bits=8, max_ballot_bits=8)
        self.assertEqual(p1["re_zero_viols"], 0)
        self.assertEqual(p1["mellin_id_viols"], 0)
        self.assertEqual(p1["f1a_flip_viols"], 0)
        self.assertEqual(p1["eo_parseval_viols"], 0)
        self.assertEqual(p1["win_odd_viols"], 0)
        self.assertEqual(p1["phys_split_viols"], 0)
        self.assertTrue(p1["foil2_separated"])

        p2 = jacobi_smoothness_orbit_profile(max_bits=8, foil_bit=8)
        self.assertEqual(p2["jacobi_3p1_viols"], 0)
        self.assertEqual(p2["jacobi_3m1_viols"], 0)
        self.assertEqual(p2["jacobi_gen_viols"], 0)
        self.assertEqual(p2["jacobi_global_viols"], 0)
        self.assertTrue(p2["foil2_separated"])

        p3 = carry_polynomial_newton_profile(max_bits=8, foil_bit=8, fft_size=64)
        self.assertEqual(p3["eval_viols"], 0)
        self.assertEqual(p3["hensel_odd_viols"], 0)
        self.assertEqual(p3["hensel_lift_viols"], 0)
        self.assertEqual(p3["descartes_viols"], 0)
        self.assertEqual(p3["jensen_viols"], 0)
        self.assertEqual(p3["np2_slope_viols"], 0)
        self.assertTrue(p3["foil2_separated"])

        # 2. Hypothesis, 4 sprint audits, probe, & CLI `--json` parity.
        hyp_bare = JacobiHenselPolynomialAnchorHypothesis(require_unit_nonreturn=False)
        hyp_unit = JacobiHenselPolynomialAnchorHypothesis(require_unit_nonreturn=True)
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(3, -1), 17, 126)))
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(5, 1), 7, 126)))
        self.assertFalse(hyp_unit.applies(Orbit(ShortcutMap(3, 13), 79, 126)))

        a1 = odd_char_sign_asymmetry_audit(max_bits=8, max_ballot_bits=8)
        self.assertEqual(a1["re_zero_viols"], 0)
        self.assertEqual(a1["f1a_flip_viols"], 0)
        a2 = jacobi_smoothness_orbit_audit(max_bits=8)
        self.assertEqual(a2["jacobi_3p1_viols"], 0)
        self.assertEqual(a2["jacobi_global_viols"], 0)
        a3 = carry_polynomial_newton_audit(max_bits=8, fft_size=64)
        self.assertEqual(a3["hensel_lift_viols"], 0)
        self.assertEqual(a3["descartes_viols"], 0)
        a4 = jacobi_hensel_foil26_audit(max_foil_bits=8)
        self.assertEqual(a4["foil_exact_viols"], 0)
        self.assertTrue(a4["foil2_separated"])
        self.assertTrue(a4["unit_per_only"])

        res = OddJacobiNewtonProbe().run(
            OddJacobiNewtonConfig(max_bits=8, max_ballot_bits=8, max_foil_bits=8, fft_size=64)
        )
        self.assertEqual(res.metrics["exact_viols"], 0)
        self.assertEqual(res.verdict, Verdict.KILLED)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "odd-jacobi-newton",
                "--max-bits",
                "8",
                "--max-ballot-bits",
                "8",
                "--max-foil-bits",
                "8",
                "--fft-size",
                "64",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], res.verdict.value)
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_signed_transport_zsigmondy_sprint(self) -> None:
        # 1. Exact mult_order_mod_prime + 3 domain profiles (transport, Zsigmondy, extinction).
        self.assertEqual(mult_order_mod_prime(3, 5), 4)
        self.assertEqual(mult_order_mod_prime(2, 7), 3)
        self.assertEqual(mult_order_mod_prime(2, 31), 5)

        p1 = signed_transport_even_odd_profile(max_bits=8, max_ballot_bits=8, foil_bit=8)
        self.assertEqual(p1["ifft_prob_viols"], 0)
        self.assertEqual(p1["eo_rec_viols"], 0)
        self.assertEqual(p1["f1a_antisym_viols"], 0)
        self.assertEqual(p1["tv_bound_viols"], 0)
        self.assertEqual(p1["w1_arch_dual_viols"], 0)
        self.assertEqual(p1["w1_2adic_dual_viols"], 0)
        self.assertTrue(p1["foil2_separated"])

        p2 = zsigmondy_prime_collision_profile(max_bits=8, foil_bit=8)
        self.assertEqual(p2["diff_eq_viols"], 0)
        self.assertEqual(p2["pos_gap_viols"], 0)
        self.assertEqual(p2["gcd_et_lock_viols"], 0)
        self.assertEqual(p2["prime_return_div_viols"], 0)
        self.assertTrue(p2["foil2_separated"])

        p3 = critical_horizon_extinction_profile(max_bits=8, foil_bit=8, max_mult=21)
        self.assertEqual(p3["pos_lag_viols"], 0)
        self.assertEqual(p3["overshoot_iff_viols"], 0)
        self.assertEqual(p3["dp_expect_viols"], 0)
        self.assertTrue(p3["foil2_separated"])

        # 2. Hypothesis, 4 sprint audits, probe, & CLI `--json` parity.
        hyp_bare = ZsigmondyExtinctionAnchorHypothesis(require_unit_extinction=False)
        hyp_unit = ZsigmondyExtinctionAnchorHypothesis(require_unit_extinction=True)
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(3, -1), 17, 126)))
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(5, 1), 7, 126)))
        self.assertFalse(hyp_unit.applies(Orbit(ShortcutMap(3, 13), 79, 126)))

        a1 = signed_transport_even_odd_audit(max_bits=8, max_ballot_bits=8, foil_bit=8)
        self.assertEqual(a1["w1_arch_dual_viols"], 0)
        self.assertEqual(a1["w1_2adic_dual_viols"], 0)
        a2 = zsigmondy_prime_collision_audit(max_bits=8, foil_bit=8)
        self.assertEqual(a2["prime_return_div_viols"], 0)
        a3 = critical_horizon_extinction_audit(max_bits=8, foil_bit=8, max_mult=21)
        self.assertEqual(a3["overshoot_iff_viols"], 0)
        a4 = zsigmondy_extinction_foil26_audit(max_foil_bits=8, max_mult=21)
        self.assertEqual(a4["foil_exact_viols"], 0)
        self.assertTrue(a4["foil2_separated"])
        self.assertTrue(a4["unit_per_only"])

        res = SignedTransportZsigmondyProbe().run(
            SignedTransportZsigmondyConfig(max_bits=8, max_ballot_bits=8, max_foil_bits=8, max_mult=21)
        )
        self.assertEqual(res.metrics["exact_viols"], 0)
        self.assertEqual(res.verdict, Verdict.KILLED)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "signed-transport-zsigmondy",
                "--max-bits",
                "8",
                "--max-ballot-bits",
                "8",
                "--max-foil-bits",
                "8",
                "--max-mult",
                "21",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], res.verdict.value)
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_chang_pade_coalescence_sprint(self) -> None:
        # 1. Exact 2D Gauss-Lagrange reduction & 3 domain profiles.
        u1, u2 = gauss_lagrange_reduce_2d((65536, 0), (43691, 1))
        self.assertEqual(abs(u1[0] * u2[1] - u1[1] * u2[0]), 65536)
        n1 = u1[0] * u1[0] + u1[1] * u1[1]
        n2 = u2[0] * u2[0] + u2[1] * u2[1]
        self.assertLessEqual(n1, n2)
        self.assertLessEqual(2 * abs(u1[0] * u2[0] + u1[1] * u2[1]), n1)

        p1 = large_spectrum_chang_croot_profile(max_bits=8, max_ballot_bits=8, foil_bit=8)
        self.assertEqual(p1["riesz_norm_viols"], 0)
        self.assertEqual(p1["chang_kl_viols"], 0)
        self.assertEqual(p1["add_energy_viols"], 0)
        self.assertEqual(p1["mult_energy_viols"], 0)
        self.assertEqual(p1["conv_parseval_viols"], 0)
        self.assertEqual(p1["cs_l4_fft_viols"], 0)
        self.assertTrue(p1["foil2_separated"])

        p2 = pade_lattice_cf_profile(max_bits=8, foil_bit=8, uniform_max_bits=6)
        self.assertEqual(p2["det_viols"], 0)
        self.assertEqual(p2["cong_viols"], 0)
        self.assertEqual(p2["mink_viols"], 0)
        self.assertEqual(p2["lock_in_viols"], 0)
        self.assertEqual(p2["cf_recon_viols"], 0)
        self.assertEqual(p2["foil3_ghost_q_gt_1_frac"], 1.0)
        self.assertTrue(p2["foil2_separated"])

        p3 = coalescence_forest_preimage_profile(max_bits=8, foil_bit=8)
        self.assertEqual(p3["preimage_law_viols"], 0)
        self.assertEqual(p3["odd_step_indeg2_viols"], 0)
        self.assertEqual(p3["euler_forest_viols"], 0)
        self.assertEqual(p3["leaf_merge_viols"], 0)
        self.assertTrue(p3["foil2_separated"])

        # 2. Hypothesis, 4 sprint audits, probe, & CLI `--json` parity.
        hyp_bare = PadeCoalescenceAnchorHypothesis(require_unit_acyclic=False)
        hyp_unit = PadeCoalescenceAnchorHypothesis(require_unit_acyclic=True)
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(3, -1), 17, 126)))
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(5, 1), 7, 126)))
        self.assertFalse(hyp_unit.applies(Orbit(ShortcutMap(3, 13), 35, 105)))

        a1 = large_spectrum_chang_croot_audit(max_bits=8, max_ballot_bits=8, foil_bit=8)
        self.assertEqual(a1["cs_l4_fft_viols"], 0)
        a2 = pade_lattice_cf_audit(max_bits=8, foil_bit=8, uniform_max_bits=6)
        self.assertEqual(a2["lock_in_viols"], 0)
        a3 = coalescence_forest_preimage_audit(max_bits=8, foil_bit=8)
        self.assertEqual(a3["euler_forest_viols"], 0)
        a4 = pade_coalescence_foil26_audit(max_foil_bits=8)
        self.assertEqual(a4["foil_exact_viols"], 0)
        self.assertTrue(a4["foil2_separated"])
        self.assertTrue(a4["unit_per_only"])

        res = ChangPadeCoalescenceProbe().run(
            ChangPadeCoalescenceConfig(max_bits=8, max_ballot_bits=8, max_foil_bits=8)
        )
        self.assertEqual(res.metrics["exact_viols"], 0)
        self.assertEqual(res.verdict, Verdict.KILLED)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "chang-pade-coalescence",
                "--max-bits",
                "8",
                "--max-ballot-bits",
                "8",
                "--max-foil-bits",
                "8",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], res.verdict.value)
        self.assertEqual(payload["metrics"]["exact_viols"], 0)


# APAF Bioinformatics | test_wall1_sprints_c.py | Approved | 2026-12-19
