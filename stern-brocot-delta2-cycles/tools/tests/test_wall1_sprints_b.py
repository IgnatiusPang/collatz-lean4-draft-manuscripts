"""Zero-Lean sprints batch B (DE-0226..DE-0232)."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import unittest

from . import TOOLS_DIR
from collatz_cbr import (
    AffineSpectralShmerkinConfig,
    AffineSpectralShmerkinProbe,
    BilinWalshShadowConfig,
    BilinWalshShadowProbe,
    CRAMER_TILT,
    DualCompressionMod3RunHypothesis,
    FullHaloGaussAutomatonConfig,
    FullHaloGaussAutomatonProbe,
    NonAbelianDualCompressionCarryHypothesis,
    Orbit,
    OrbitPostnikovBernsteinConfig,
    OrbitPostnikovBernsteinProbe,
    PositiveStoppingBallotAnchorHypothesis,
    RenormDiscrepancyConfig,
    RenormDiscrepancyProbe,
    ResultantPercolationHypothesis,
    ShadowPreimageStationarityHypothesis,
    ShortcutMap,
    SignedMellinModPBackwardConfig,
    SignedMellinModPBackwardProbe,
    SignedReturnFreeDualCarryHypothesis,
    SobolevSumProductReturnConfig,
    SobolevSumProductReturnProbe,
    V3LyapunovSyracuseConfig,
    V3LyapunovSyracuseProbe,
    VdcVanderputPercolationConfig,
    VdcVanderputPercolationProbe,
    Verdict,
    affine_block_operator_spectrum,
    affine_group_spectral_gap_audit,
    affine_mod_p_walk_and_divisor_profile,
    ballot_survivor_gap_and_repulsion_audit,
    ballot_survivor_gap_and_repulsion_profile,
    bernstein_conjugacy_coalescence_and_foil_gate_audit,
    bernstein_two_adic_conjugacy_orbit,
    binomial_markov_conductor_shell_decomp,
    binomial_markov_top_shell_and_cube_root_phase_audit,
    branching_percolation_and_mirror_break_audit,
    branching_percolation_and_resultant_profile,
    build_mod3_augmented_26_foil_gate,
    closed_three_power_orbit_lyapunov_audit,
    d_step_window_transfer_split,
    dstep_bilinear_top_shell_audit,
    dstep_bilinear_top_shell_profile,
    dual_compression_and_mod3_foil_gate_audit,
    dual_compression_and_v3_shift_profile,
    dual_quotient_abc_and_foil_gate_audit,
    dual_quotient_abc_champion_profile,
    dual_three_adic_carry_automaton_bits,
    dual_three_adic_parity_carry_automaton_and_foil_gate_audit,
    dyadic_et_discrepancy_and_maximal_audit,
    dyadic_et_discrepancy_and_maximal_profile,
    exact_mu_table,
    full26_foil_gate_and_horizon_extinction_audit,
    full_mhi_b_rational_halo_deflation_audit,
    fwht_radix2,
    inter_shell_signed_mellin_and_linear_arc,
    krasikov_mod3_backward_and_return_profile,
    msb_walsh_hadamard_ballot_audit,
    msb_walsh_hadamard_ballot_profile,
    multi_step_d_block_complex_window_contraction_audit,
    multiscale_lq_flattening_spectrum,
    nonabelian_dual_carry_foil_gate_and_champion_audit,
    nonabelian_modp_walk_and_cycle_divisor_audit,
    off_diagonal_gap_and_gauss_sum_cross_spectrum_audit,
    postnikov_block_cancellation_ladder,
    postnikov_block_cancellation_ladder_audit,
    postnikov_log_and_top_shell_holder_audit,
    postnikov_two_adic_log_block,
    ruelle_sobolev_archimedean_transfer_audit,
    ruelle_sobolev_transfer_profile,
    shadow_preimage_foil26_and_syracuse_audit,
    shadow_preimage_stationarity_audit,
    shadow_preimage_stationarity_profile,
    shifted_cross_spectrum_table,
    shmerkin_multiscale_lq_flattening_audit,
    signed_inter_shell_and_linear_arc_audit,
    signed_return_and_krasikov_mod3_audit,
    stopping_ballot_anchor_foil26_audit,
    strict_ballot_three_adic_mellin_audit,
    strict_ballot_three_adic_spectrum,
    sum_product_and_physical_lp_audit,
    sum_product_energy_and_physical_lp_profile,
    syracuse_ballot_three_adic_spectrum,
    syracuse_time_ballot_three_adic_mellin_audit,
    three_power_orbit_energy_step,
    two_adic_gauss_sum_table,
    two_window_resultant_and_foil26_audit,
    upward_exit_backward_preimage_profile,
    upward_exit_backward_tree_and_multishell_audit,
    v3_renorm_peeling_and_shifted_phys_audit,
    v3_renorm_peeling_and_shifted_phys_profile,
    v3_weighted_lyapunov_contraction_audit,
    v3_weighted_lyapunov_step,
    vanderput_kl_transport_audit,
    vanderput_kl_transport_profile,
    vdc_vaughan_top_shell_audit,
    vdc_vaughan_top_shell_profile,
)


class TestWall1LabSprintsB(unittest.TestCase):
    """Zero-Lean sprints batch B (DE-0226..DE-0232)."""

    def test_full_halo_gauss_sum_window_and_carry_automaton_sprint(self) -> None:
        # 1. Shared grid2d.py helpers: Gauss sums, shifted cross-spectrum, D-step split, & 3-adic automaton.
        g_even = two_adic_gauss_sum_table(6, sign=1, even_char=True)
        g_odd = two_adic_gauss_sum_table(6, sign=1, even_char=False)
        self.assertEqual(len(g_even), 16)
        self.assertEqual(len(g_odd), 16)
        def _chk_g(a_idx: int) -> None:
            exp_val = 8.0 if (a_idx & 1) else 0.0
            self.assertAlmostEqual(abs(g_even[a_idx]), exp_val, places=9)
            self.assertAlmostEqual(abs(g_odd[a_idx]), exp_val, places=9)

        _ = tuple(map(_chk_g, range(16)))

        mu_tbl = exact_mu_table(10, p_val=CRAMER_TILT.p)
        ctbl = shifted_cross_spectrum_table(mu_tbl, max_delta=3, p_val=CRAMER_TILT.p)
        self.assertEqual(sum(int(v["twin_viols"]) for v in ctbl.values()), 0)

        sp = d_step_window_transfer_split(mu_tbl, b_len=10, d_steps=3, k_win=4, p_val=CRAMER_TILT.p)
        self.assertLessEqual(float(sp["recon_err"]), 1e-11)
        self.assertLessEqual(float(sp["coset_id_err"]), 1e-11)
        self.assertLess(float(sp["cancel_ratio"]), 1.0)

        a_p = dual_three_adic_carry_automaton_bits(word_mask=3, l_steps=4, c_val=1)
        a_m = dual_three_adic_carry_automaton_bits(word_mask=3, l_steps=4, c_val=-1)
        self.assertEqual(a_p["x0_recon"], 3)
        self.assertEqual(a_m["x0_recon"], 13)
        self.assertEqual(a_p["y_final"], 2)
        self.assertEqual(a_m["y_final"], 7)

        # 2. All four DE-0226 audits at fast parameters (max_bits=12, max_auto_bits=10).
        a1 = full_mhi_b_rational_halo_deflation_audit(max_bits=12)
        self.assertEqual(a1["exact_viols"], 0)
        self.assertTrue(a1["phys_cs_diverges"])

        a2 = off_diagonal_gap_and_gauss_sum_cross_spectrum_audit(max_bits=12, max_delta=3)
        self.assertEqual(a2["exact_viols"], 0)

        a3 = multi_step_d_block_complex_window_contraction_audit(max_bits=12)
        self.assertEqual(a3["recon_viols"], 0)
        self.assertLess(a3["min_cxl_h"], 0.5)

        a4 = dual_three_adic_parity_carry_automaton_and_foil_gate_audit(max_auto_bits=10)
        self.assertEqual(a4["exact_viols"], 0)
        self.assertEqual(a4["foil_gate_24_verdict"], "KILLED")
        self.assertTrue(a4["foil2_separated"])

        # 3. Full Probe & CLI JSON round-trip.
        res = FullHaloGaussAutomatonProbe().run(
            FullHaloGaussAutomatonConfig(max_bits=12, max_auto_bits=10, max_delta=3)
        )
        self.assertEqual(res.verdict, Verdict.KILLED)
        self.assertEqual(
            res.evidence_mode,
            "de0226_dstep_l4_off_diag_gauss_and_automaton_o2b_barrier",
        )
        self.assertEqual(res.metrics["exact_viols"], 0)
        self.assertTrue(res.metrics["foil2_separated"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "halo-gauss",
                "--max-bits",
                "12",
                "--max-auto-bits",
                "10",
                "--max-delta",
                "3",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "KILLED")
        self.assertEqual(
            payload["evidence_mode"],
            "de0226_dstep_l4_off_diag_gauss_and_automaton_o2b_barrier",
        )
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_orbit_postnikov_ballot3_and_bernstein_sprint(self) -> None:
        # 1. Direct shared grid2d.py helpers: 3-power orbit step, Postnikov log, ballot 3-adic, Bernstein conjugacy.
        mu_tbl = exact_mu_table(10, p_val=CRAMER_TILT.p)
        orb = three_power_orbit_energy_step(mu_tbl[9], mu_tbl[10], b_len=10, k_win=5, orbit_len=10, p_val=CRAMER_TILT.p)
        self.assertLessEqual(float(orb["id_err"]), 1e-12)
        self.assertLessEqual(float(orb["tele_err"]), 1e-12)

        post = postnikov_two_adic_log_block(b_len=10, mu_b=mu_tbl[10], k_win=5)
        self.assertEqual(post["linear_viols"], 0)
        self.assertEqual(post["quad_viols"], 0)
        self.assertGreater(float(post["holder_q2_over_cs"]), 1.0)

        sb3 = strict_ballot_three_adic_spectrum(l_steps=8)
        self.assertEqual(sb3["max_mult"], 1)
        self.assertEqual(sb3["conj_viols"], 0)
        self.assertLessEqual(float(sb3["l2_collapse_err"]), 1e-10)

        bern_p = bernstein_two_adic_conjugacy_orbit(x0=27, l_steps=16, a_val=3, c_val=1)
        bern_m = bernstein_two_adic_conjugacy_orbit(x0=27, l_steps=16, a_val=3, c_val=-1)
        self.assertEqual(bern_p["bernstein_mod_viol"], 0)
        self.assertEqual(bern_p["exact_eq_viol"], 0)
        self.assertEqual(bern_m["bernstein_mod_viol"], 0)
        self.assertEqual(bern_m["exact_eq_viol"], 0)

        # 2. All four sprint audits at fast parameters.
        a1 = closed_three_power_orbit_lyapunov_audit(max_bits=12)
        self.assertEqual(a1["exact_viols"], 0)

        a2 = postnikov_log_and_top_shell_holder_audit(max_bits=12)
        self.assertEqual(a2["exact_viols"], 0)
        self.assertEqual(a2["holder_worse_viols"], 0)

        a3 = strict_ballot_three_adic_mellin_audit(max_l=10)
        self.assertEqual(a3["exact_viols"], 0)
        self.assertTrue(a3["foil2_separated"])

        a4 = bernstein_conjugacy_coalescence_and_foil_gate_audit(max_bits=10)
        self.assertEqual(a4["exact_viols"], 0)
        self.assertEqual(a4["total_merges"], 0)
        self.assertEqual(a4["foil_gate_verdict"], "KILLED")

        # 3. Full Probe & CLI JSON round-trip.
        res = OrbitPostnikovBernsteinProbe().run(
            OrbitPostnikovBernsteinConfig(max_bits=12, max_ballot_l=10, max_coal_bits=10)
        )
        self.assertEqual(res.verdict, Verdict.KILLED)
        self.assertEqual(
            res.evidence_mode,
            "de0227_orbit_lock_holder_ballot3_cs_and_zero_coalescence_barrier",
        )
        self.assertEqual(res.metrics["exact_viols"], 0)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "orbit-postnikov",
                "--max-bits",
                "12",
                "--max-ballot-l",
                "10",
                "--max-coal-bits",
                "10",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "KILLED")
        self.assertEqual(
            payload["evidence_mode"],
            "de0227_orbit_lock_holder_ballot3_cs_and_zero_coalescence_barrier",
        )
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_v3_lyapunov_binomial_shell_syracuse_abc_sprint(self) -> None:
        # 1. Shared grid2d.py helpers: v3-weighted Lyapunov, Binomial-Markov shell, Syracuse ballot, dual abc.
        mu_tbl = exact_mu_table(10, p_val=CRAMER_TILT.p)
        v3_st = v3_weighted_lyapunov_step(mu_tbl[9], mu_tbl[10], b_len=10, k_win=5, lam=0.5, p_val=CRAMER_TILT.p)
        self.assertEqual(v3_st["ge1_bound_viol"], 0)
        self.assertEqual(v3_st["total_bound_viol"], 0)
        self.assertLessEqual(float(v3_st["j0_id_err"]), 1e-12)
        self.assertGreater(float(v3_st["net_flux_over_vprev"]), 0.0)

        dec = binomial_markov_conductor_shell_decomp(mu_tbl, b_len=10, k_win=5, p_val=CRAMER_TILT.p)
        self.assertLessEqual(float(dec["max_shell_id_err"]), 1e-11)
        self.assertLessEqual(float(dec["total_recon_err"]), 1e-11)
        self.assertLessEqual(float(dec["max_sector_err"]), 1e-12)
        self.assertGreater(float(dec["sum_cs_binom_top"]), float(dec["w_b_ik"]))

        syr = syracuse_ballot_three_adic_spectrum(m_odd=4)
        self.assertEqual(syr["dp_word_viols"], 0)
        self.assertEqual(syr["parseval_viols"], 0)
        self.assertEqual(syr["conj_viols"], 0)
        self.assertLess(float(syr["tao_unit_linf"]), float(syr["bal_haar_unit_linf"]))

        dq_p = dual_quotient_abc_champion_profile(x0=71, l_steps=50, a_val=3, c_val=1)
        dq_m = dual_quotient_abc_champion_profile(x0=65, l_steps=17, a_val=3, c_val=-1)
        self.assertEqual(dq_p["quot_rem_viol"], 0)
        self.assertEqual(dq_p["coprime_eq_viol"], 0)
        self.assertEqual(dq_m["quot_rem_viol"], 0)
        self.assertEqual(dq_m["coprime_eq_viol"], 0)
        self.assertGreater(int(dq_p["q_l"]), 0)
        self.assertLess(int(dq_m["q_l"]), 0)
        self.assertLess(float(dq_p["abc_quality"]), 1.0)

        # 2. All four sprint audits at fast parameters.
        a1 = v3_weighted_lyapunov_contraction_audit(max_bits=12)
        self.assertEqual(a1["exact_viols"], 0)
        self.assertFalse(a1["uniform_half_contraction_ok"])

        a2 = binomial_markov_top_shell_and_cube_root_phase_audit(max_bits=12)
        self.assertEqual(a2["exact_viols"], 0)
        self.assertTrue(a2["top_cs_exceeds_w"])

        a3 = syracuse_time_ballot_three_adic_mellin_audit(max_m=6)
        self.assertEqual(a3["exact_viols"], 0)
        self.assertGreater(float(a3["last_cs3_haar_main"]), 1.0)

        a4 = dual_quotient_abc_and_foil_gate_audit(max_bits=10, max_champ_bits=8)
        self.assertEqual(a4["exact_viols"], 0)
        self.assertEqual(a4["foil_gate_verdict"], "KILLED")
        self.assertEqual(a4["foil_killed_count"], 9)

        # 3. Full Probe & CLI JSON round-trip.
        res = V3LyapunovSyracuseProbe().run(
            V3LyapunovSyracuseConfig(max_bits=12, max_m=6, max_abc_bits=10)
        )
        self.assertEqual(res.verdict, Verdict.KILLED)
        self.assertEqual(
            res.evidence_mode,
            "de0228_j0_tele_flux_binom_postcrit_syracuse_cs_and_dual_abc_barrier",
        )
        self.assertEqual(res.metrics["exact_viols"], 0)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "v3-syracuse",
                "--max-bits",
                "12",
                "--max-m",
                "6",
                "--max-abc-bits",
                "10",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "KILLED")
        self.assertEqual(
            payload["evidence_mode"],
            "de0228_j0_tele_flux_binom_postcrit_syracuse_cs_and_dual_abc_barrier",
        )
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_affine_spectral_postnikov_shmerkin_sprint(self) -> None:
        # 1. Shared grid2d helpers: affine operator, Postnikov ladder, Shmerkin L^q, & #564 mod-3 shift.
        aff_49 = affine_block_operator_spectrum(4, 9)
        self.assertLess(float(aff_49["block_id_err"]), 1e-11)
        self.assertLess(float(aff_49["fourier_block_err"]), 1e-11)
        self.assertLess(float(aff_49["kernel_id_err"]), 1e-11)
        self.assertEqual(aff_49["rayleigh_viol"], 0)
        self.assertFalse(bool(aff_49["beats_1a_thresh"]))
        self.assertGreater(float(aff_49["sigma_2"]), float(aff_49["thresh_1a"]))

        mu_10 = exact_mu_table(10)
        lad_10 = postnikov_block_cancellation_ladder(mu_10[10], 10, 5)
        self.assertLess(float(lad_10["max_signed_err"]), 1e-11)
        self.assertLess(float(lad_10["max_coset_ortho_err"]), 1e-11)
        self.assertGreater(float(lad_10["l1_over_main_top"]), 1.0)

        lq_cr = multiscale_lq_flattening_spectrum(10, 5, mode="cramer")
        self.assertLess(float(lq_cr["parseval_err"]), 1e-11)
        self.assertEqual(lq_cr["mono_viol"], 0)
        lq_bp = multiscale_lq_flattening_spectrum(10, 5, mode="strict_ballot", a_val=3, c_val=1)
        lq_bm = multiscale_lq_flattening_spectrum(10, 5, mode="strict_ballot", a_val=3, c_val=-1)
        self.assertEqual(lq_bp["counts_tuple"], tuple(reversed(lq_bm["counts_tuple"])))

        prof_27 = dual_compression_and_v3_shift_profile(27, 12, a_val=3, c_val=1)
        self.assertEqual(prof_27["exact_eq_viol"], 0)
        self.assertEqual(prof_27["v3_inc_viol"], 0)
        self.assertEqual(prof_27["v3_reset_viol"], 0)
        self.assertEqual(prof_27["mod3_odd_viol"], 0)
        self.assertTrue(bool(prof_27["dual_compressed"]))
        self.assertEqual(prof_27["odd_mod3_class"], 2)

        # 2. All four sprint audits at fast parameters & 26-case mod-3 augmented FoilGate.
        a1 = affine_group_spectral_gap_audit(max_bits=12, max_k=9)
        self.assertEqual(a1["exact_viols"], 0)
        self.assertTrue(bool(a1["unwrap_exceeds_thresh"]))
        self.assertGreater(float(a1["max_semigroup_gap"]), 0.1)

        a2 = postnikov_block_cancellation_ladder_audit(max_bits=14)
        self.assertEqual(a2["exact_viols"], 0)
        self.assertGreater(float(a2["last_half_l1_top"]), 1.0)

        a3 = shmerkin_multiscale_lq_flattening_audit(max_bits=12)
        self.assertEqual(a3["exact_viols"], 0)
        self.assertGreater(float(a3["last_ballot_int_peak"]), 1.25)

        gate26 = build_mod3_augmented_26_foil_gate()
        self.assertEqual(len(gate26.cases), 26)
        rep26 = gate26.screen(DualCompressionMod3RunHypothesis())
        self.assertEqual(rep26.verdict, Verdict.KILLED)
        self.assertEqual(len(rep26.killed_by), 2)

        a4 = dual_compression_and_mod3_foil_gate_audit(max_bits=10)
        self.assertEqual(a4["exact_viols"], 0)
        self.assertTrue(bool(a4["foil3_all_uncompressed"]))
        self.assertEqual(a4["foil_gate_24_verdict"], "PASSED")
        self.assertEqual(a4["foil_gate_26_verdict"], "KILLED")
        self.assertEqual(a4["foil_gate_26_killed_count"], 2)

        # 3. Full Probe & CLI JSON round-trip.
        res = AffineSpectralShmerkinProbe().run(
            AffineSpectralShmerkinConfig(
                max_bits=12,
                max_k=9,
                max_post_bits=14,
                max_lq_bits=12,
                max_foil_bits=10,
            )
        )
        self.assertEqual(res.verdict, Verdict.KILLED)
        self.assertEqual(
            res.evidence_mode,
            "de0229_affine_unwrap_postnikov_shmerkin_and_mod3_foil_barrier",
        )
        self.assertEqual(res.metrics["exact_viols"], 0)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "affine-spectral",
                "--max-bits",
                "12",
                "--max-k",
                "9",
                "--max-post-bits",
                "14",
                "--max-lq-bits",
                "12",
                "--max-foil-bits",
                "10",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "KILLED")
        self.assertEqual(
            payload["evidence_mode"],
            "de0229_affine_unwrap_postnikov_shmerkin_and_mod3_foil_barrier",
        )
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_signed_mellin_modp_backward_sprint(self) -> None:
        # 1. Shared grid2d primitives: signed inter-shell Mellin, mod-p walk, & #579 backward preimages.
        sm10 = inter_shell_signed_mellin_and_linear_arc(10, 5)
        self.assertLess(float(sm10["flat_recon_err"]), 1e-11)
        self.assertLess(float(sm10["fejer_recon_err"]), 1e-11)
        self.assertLess(float(sm10["lin_recon_err"]), 1e-11)
        self.assertLess(float(sm10["conj_mirror_err"]), 1e-11)

        wp13 = affine_mod_p_walk_and_divisor_profile(13, a_val=3, c_val=13, ballot_l=8)
        self.assertEqual(wp13["comm_viols"], 0)
        self.assertEqual(wp13["trap_viol"], 0)
        self.assertEqual(wp13["sig2_1step_trap_viol"], 0)
        self.assertAlmostEqual(float(wp13["sig2"]), 1.0, places=9)
        wp11 = affine_mod_p_walk_and_divisor_profile(11, a_val=3, c_val=1, ballot_l=8)
        self.assertEqual(wp11["comm_viols"], 0)
        self.assertEqual(wp11["sig2_1step_trap_viol"], 0)
        self.assertLess(float(wp11["sig2"]), 0.90)

        up8 = upward_exit_backward_preimage_profile(8, 16, a_val=3, c_val=1, shell_mult=1)
        self.assertEqual(up8["top_sixth_viols"], 0)
        self.assertEqual(up8["mod4_lock_viols"], 0)
        self.assertEqual(up8["inv_viols"], 0)
        self.assertGreater(int(up8["l_up_star"]), 16)

        # 2. All four sprint audits & 26-case FoilGate.
        a1 = signed_inter_shell_and_linear_arc_audit(max_bits=12)
        self.assertEqual(a1["exact_viols"], 0)
        self.assertTrue(bool(a1["foil2_separated"]))

        a2 = nonabelian_modp_walk_and_cycle_divisor_audit(max_ballot_l=10)
        self.assertEqual(a2["exact_viols"], 0)
        self.assertAlmostEqual(float(a2["min_sig2_p_div_c"]), 1.0, places=9)
        self.assertTrue(bool(a2["x17_d139_coprime_f1a"]))

        a3 = upward_exit_backward_tree_and_multishell_audit(max_bits=10)
        self.assertEqual(a3["exact_viols"], 0)
        self.assertEqual(a3["top_sixth_viols"], 0)
        self.assertEqual(a3["mod4_lock_viols"], 0)
        self.assertEqual(a3["inv_viols"], 0)

        gate26 = build_mod3_augmented_26_foil_gate()
        self.assertEqual(len(gate26.cases), 26)
        rep26 = gate26.screen(NonAbelianDualCompressionCarryHypothesis())
        self.assertEqual(rep26.verdict, Verdict.KILLED)
        self.assertEqual(len(rep26.killed_by), 1)
        a4 = nonabelian_dual_carry_foil_gate_and_champion_audit(max_bits=12)
        self.assertEqual(a4["exact_viols"], 0)
        self.assertGreater(int(a4["nonper_3m1_cnt"]), 0)
        self.assertGreater(int(a4["nonper_3p13_cnt"]), 0)
        self.assertTrue(bool(a4["nonperiodic_f1a_overlap"]))

        # 3. Full Probe & CLI JSON round-trip.
        res = SignedMellinModPBackwardProbe().run(
            SignedMellinModPBackwardConfig(
                max_bits=12,
                max_ballot_l=10,
                max_up_bits=10,
                max_foil_bits=10,
            )
        )
        self.assertEqual(res.verdict, Verdict.KILLED)
        self.assertEqual(res.metrics["exact_viols"], 0)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "modp-backward",
                "--max-bits",
                "12",
                "--max-ballot-l",
                "10",
                "--max-up-bits",
                "10",
                "--max-foil-bits",
                "10",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "KILLED")
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_sobolev_sumproduct_return_sprint(self) -> None:
        # 1. Exact shared `grid2d.py` primitives for `DE-0231`.
        rs_prof = ruelle_sobolev_transfer_profile(8, a_val=3, c_val=1)
        self.assertEqual(rs_prof["mono_viols"], 0)
        self.assertTrue(all(map(lambda r: r["twin_id_err"] < 1e-12 and r["win_ub_viol"] == 0, rs_prof["alpha_rows"])))

        sp_prof = sum_product_energy_and_physical_lp_profile(8, 4, a_val=3, c_val=1)
        self.assertLess(sp_prof["s90"]["add_int_err"], 1e-5)
        self.assertLess(sp_prof["s90"]["mult_int_err"], 1e-5)
        self.assertEqual(sp_prof["s90"]["bsg_viol"], 0)
        self.assertLess(sp_prof["max_imag_err"], 1e-11)
        self.assertLess(sp_prof["phys_parseval_err"], 1e-10)

        kp_pos = krasikov_mod3_backward_and_return_profile(6, 12, a_val=3, c_val=1, mod3_pow=3)
        self.assertEqual(kp_pos["return_id_viols"], 0)
        self.assertEqual(kp_pos["pos_nonreturn_viols"], 0)
        self.assertEqual(kp_pos["f1a_mod3_iso_viols"], 0)
        self.assertEqual(kp_pos["return_cnt"], 0)

        # 2. Signed non-return clears `x0 = 17` (`3x-1` Foil 1a) while periodic-filter-only holds on non-periodic seeds.
        hyp = SignedReturnFreeDualCarryHypothesis()
        self.assertFalse(hyp.applies(Orbit(ShortcutMap(3, -1), 17, 126)))

        # 3. Full sprint audits, probe, and CLI `--json` parity.
        a1 = ruelle_sobolev_archimedean_transfer_audit(max_bits=10)
        self.assertEqual(a1["twin_id_viols"], 0)
        self.assertEqual(a1["mono_viols"], 0)
        self.assertEqual(a1["f1a_sym_viols"], 0)
        a2 = sum_product_and_physical_lp_audit(max_sp_bits=10)
        self.assertEqual(a2["int_viols"], 0)
        self.assertEqual(a2["bsg_viols"], 0)
        self.assertEqual(a2["parseval_viols"], 0)
        a3 = signed_return_and_krasikov_mod3_audit(max_kras_bits=8)
        self.assertEqual(a3["return_id_viols"], 0)
        self.assertEqual(a3["pos_nonreturn_viols"], 0)
        self.assertEqual(a3["f1a_mod3_iso_viols"], 0)
        a4 = full26_foil_gate_and_horizon_extinction_audit(max_foil_bits=8)
        self.assertIn(a4["foil_gate_26_verdict"], ("PASSED", "KILLED"))

        res = SobolevSumProductReturnProbe().run(
            SobolevSumProductReturnConfig(max_bits=10, max_sp_bits=10, max_kras_bits=8, max_foil_bits=8)
        )
        self.assertEqual(res.metrics["exact_viols"], 0)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "sobolev-sumprod",
                "--max-bits",
                "10",
                "--max-sp-bits",
                "10",
                "--max-kras-bits",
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

    def test_vdc_vanderput_percolation_sprint(self) -> None:
        # 1. Exact grid2d primitives for DE-0232 sprint.
        vdc_prof = vdc_vaughan_top_shell_profile(8, 4, a_val=3, c_val=1)
        self.assertLess(vdc_prof["top_id_err"], 1e-11)
        self.assertLess(vdc_prof["phase_fac_err"], 1e-11)
        self.assertLess(vdc_prof["mellin_top_err"], 1e-11)
        self.assertEqual(vdc_prof["vdc_ineq_viols"], 0)
        self.assertLess(vdc_prof["max_conv_err"], 1e-11)

        tp_prof = vanderput_kl_transport_profile(8, 4, a_val=3, c_val=1)
        self.assertLess(tp_prof["mass_err"], 1e-11)
        self.assertLess(tp_prof["fft_err"], 1e-11)
        self.assertEqual(tp_prof["flow_viols"], 0)
        self.assertLess(tp_prof["haar_parseval_err"], 1e-9)
        self.assertLess(tp_prof["kl_chain_err"], 1e-9)
        self.assertEqual(tp_prof["pinsker_viol"], 0)

        perc_prof = branching_percolation_and_resultant_profile(6, 24, a_val=3, c_val=1, max_check_l=4)
        self.assertEqual(perc_prof["everett_shift_viols"], 0)
        self.assertEqual(perc_prof["mirror_sum_viols"], 0)
        self.assertEqual(perc_prof["resultant_id_viols"], 0)
        self.assertEqual(perc_prof["defect_cap_viols"], 0)

        # 2. Hypothesis check on low-height Foil 1a witness.
        hyp_ge1 = ResultantPercolationHypothesis(require_sub_unit_defect=False)
        self.assertFalse(hyp_ge1.applies(Orbit(ShortcutMap(3, -1), 17, 126)))

        # 3. Four sprint audits, probe, and CLI `--json` parity.
        a1 = vdc_vaughan_top_shell_audit(max_bits=10)
        self.assertEqual(a1["top_id_viols"], 0)
        self.assertEqual(a1["phase_fac_viols"], 0)
        self.assertEqual(a1["mellin_top_viols"], 0)
        self.assertEqual(a1["vdc_ineq_viols"], 0)
        self.assertEqual(a1["conv_viols"], 0)

        a2 = vanderput_kl_transport_audit(max_bits=10)
        self.assertEqual(a2["mass_viols"], 0)
        self.assertEqual(a2["fft_viols"], 0)
        self.assertEqual(a2["flow_viols"], 0)
        self.assertEqual(a2["haar_viols"], 0)
        self.assertEqual(a2["kl_viols"], 0)
        self.assertEqual(a2["pinsker_viols"], 0)

        a3 = branching_percolation_and_mirror_break_audit(max_bits=8)
        self.assertEqual(a3["everett_shift_viols"], 0)
        self.assertEqual(a3["mirror_sum_viols"], 0)
        self.assertEqual(a3["resultant_id_viols"], 0)
        self.assertEqual(a3["defect_cap_viols"], 0)

        a4 = two_window_resultant_and_foil26_audit(max_foil_bits=8)
        self.assertEqual(a4["foil_res_viols"], 0)
        self.assertIn(a4["foil26_ge1_verdict"], ("PASSED", "KILLED"))

        res = VdcVanderputPercolationProbe().run(
            VdcVanderputPercolationConfig(max_bits=10, max_tp_bits=10, max_perc_bits=8, max_foil_bits=8)
        )
        self.assertEqual(res.metrics["exact_viols"], 0)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "vdc-vanderput",
                "--max-bits",
                "10",
                "--max-tp-bits",
                "10",
                "--max-perc-bits",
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

    def test_bilin_walsh_shadow_sprint(self) -> None:
        # 1. Exact fwht_radix2 & bilin_walsh_ops primitives.
        wh = fwht_radix2((0.25, 0.5, 0.0, 0.25))
        self.assertAlmostEqual(wh[0], 1.0, places=12)
        self.assertAlmostEqual(wh[1], -0.5, places=12)
        self.assertAlmostEqual(wh[2], 0.5, places=12)
        self.assertAlmostEqual(wh[3], 0.0, places=12)

        bil_prof = dstep_bilinear_top_shell_profile(10, 8, 3, a_val=3, c_val=1)
        self.assertLess(bil_prof["top_id_err"], 1e-11)
        self.assertLess(bil_prof["bilin_id_err"], 1e-11)
        self.assertEqual(bil_prof["odd_phase_viols"], 0)

        wh_prof = msb_walsh_hadamard_ballot_profile(8, 6, a_val=3, c_val=1, include_ballot=True)
        self.assertEqual(wh_prof["bal_word_viols"], 0)
        self.assertLess(wh_prof["cram_refl_err"], 1e-11)
        self.assertLess(wh_prof["bal_refl_err"], 1e-11)
        self.assertLess(wh_prof["cram_ind_err"], 1e-11)
        self.assertLess(wh_prof["bal_ind_err"], 1e-11)
        self.assertLess(wh_prof["cram_parseval_err"], 1e-11)
        self.assertLess(wh_prof["bal_parseval_err"], 1e-11)

        sh_prof = shadow_preimage_stationarity_profile(6, 12, a_val=3, c_val=1, max_tree_l=8)
        self.assertEqual(sh_prof["stat_viols"], 0)
        self.assertEqual(sh_prof["div_viols"], 0)
        self.assertEqual(sh_prof["equiv_viols"], 0)
        self.assertEqual(sh_prof["refl_viols"], 0)
        self.assertEqual(sh_prof["nz_r_viols"], 0)
        self.assertEqual(sh_prof["eject_viols"], 0)
        self.assertEqual(sh_prof["ghost_escape_viols"], 0)

        # 2. Hypothesis check on Foil 2 (5x + 1) & Foil 1a (3x - 1).
        hyp_sc = ShadowPreimageStationarityHypothesis(require_small_offset=True)
        self.assertFalse(hyp_sc.applies(Orbit(ShortcutMap(5, 1), 7, 126)))
        self.assertTrue(hyp_sc.applies(Orbit(ShortcutMap(3, -1), 17, 126)))

        # 3. Four sprint audits, probe, and CLI `--json` parity.
        a1 = dstep_bilinear_top_shell_audit(max_bits=10, max_d=3)
        self.assertEqual(a1["top_id_viols"], 0)
        self.assertEqual(a1["bilin_id_viols"], 0)
        self.assertEqual(a1["odd_phase_viols"], 0)
        self.assertEqual(a1["f1a_sym_viols"], 0)
        self.assertEqual(a1["f5_id_viol"], 0)

        a2 = msb_walsh_hadamard_ballot_audit(max_walsh_bits=10)
        self.assertEqual(a2["bal_word_viols"], 0)
        self.assertEqual(a2["cram_refl_viols"], 0)
        self.assertEqual(a2["bal_refl_viols"], 0)
        self.assertEqual(a2["ind_viols"], 0)
        self.assertEqual(a2["parseval_viols"], 0)
        self.assertEqual(a2["f5_viol"], 0)

        a3 = shadow_preimage_stationarity_audit(max_shadow_bits=8)
        self.assertEqual(a3["stat_viols"], 0)
        self.assertEqual(a3["div_viols"], 0)
        self.assertEqual(a3["equiv_viols"], 0)
        self.assertEqual(a3["refl_viols"], 0)
        self.assertEqual(a3["nz_r_viols"], 0)
        self.assertEqual(a3["eject_viols"], 0)
        self.assertEqual(a3["ghost_escape_viols"], 0)

        a4 = shadow_preimage_foil26_and_syracuse_audit(max_foil_bits=8)
        self.assertEqual(a4["foil_div_viols"], 0)
        self.assertTrue(a4["foil2_separated"])

        res = BilinWalshShadowProbe().run(
            BilinWalshShadowConfig(max_bits=10, max_d=3, max_walsh_bits=10, max_shadow_bits=8, max_foil_bits=8)
        )
        self.assertEqual(res.metrics["exact_viols"], 0)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "bilin-walsh",
                "--max-bits",
                "10",
                "--max-d",
                "3",
                "--max-walsh-bits",
                "10",
                "--max-shadow-bits",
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

    def test_renorm_discrepancy_sprint(self) -> None:
        # 1. Domain ops: v3-renorm peeling, dyadic ET discrepancy, & survivor repulsion.
        p1 = v3_renorm_peeling_and_shifted_phys_profile(
            b_len=10, k_bits=8, a_val=3, c_val=1, include_ballot=True
        )
        self.assertLess(float(p1["v_peel_id_err"]), 1e-11)
        self.assertEqual(p1["nonwrap_viols"], 0)
        self.assertLess(float(p1["renorm_id_err"]), 1e-11)
        self.assertLess(float(p1["phys_id_err"]), 1e-11)
        self.assertLess(float(p1["refl_win_err"]), 1e-11)
        self.assertLess(float(p1["bal_phys_id_err"]), 1e-11)

        p2 = dyadic_et_discrepancy_and_maximal_profile(
            b_len=10, k_bits=8, a_val=3, c_val=1, include_ballot=True
        )
        self.assertEqual(p2["ker_dom_viol"], 0)
        self.assertEqual(p2["bal_ker_dom_viol"], 0)
        self.assertLess(float(p2["f1a_disc_err"]), 1e-11)
        self.assertLess(float(p2["f1a_l1ker_err"]), 1e-11)

        p3_pos = ballot_survivor_gap_and_repulsion_profile(b_len=8, horizons=(8, 16, 24), a_val=3, c_val=1)
        p3_neg = ballot_survivor_gap_and_repulsion_profile(b_len=8, horizons=(8, 16, 24), a_val=3, c_val=-1)
        self.assertEqual(p3_pos["alg_viols"], 0)
        self.assertEqual(p3_pos["pos_stop_viols"], 0)
        self.assertEqual(p3_pos["v2_bound_viols"], 0)
        self.assertEqual(p3_pos["early_subballot_stops"], 0)
        self.assertEqual(p3_neg["alg_viols"], 0)
        self.assertEqual(p3_neg["early_subballot_stops"], 0)

        # 2. Hypothesis & 4 sprint audits, probe, and CLI `--json` parity.
        hyp_bare = PositiveStoppingBallotAnchorHypothesis(require_scale_anchor=False)
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(3, -1), 17, 126)))
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(5, 1), 7, 126)))

        a1 = v3_renorm_peeling_and_shifted_phys_audit(max_bits=10, max_ballot_bits=8)
        self.assertEqual(a1["v_peel_viols"], 0)
        self.assertEqual(a1["nonwrap_viols"], 0)
        self.assertEqual(a1["renorm_viols"], 0)
        self.assertEqual(a1["phys_id_viols"], 0)
        self.assertEqual(a1["refl_viols"], 0)
        self.assertEqual(a1["bal_viols"], 0)
        self.assertEqual(a1["f5_viols"], 0)

        a2 = dyadic_et_discrepancy_and_maximal_audit(max_bits=10, max_ballot_bits=8)
        self.assertEqual(a2["ker_dom_viols"], 0)
        self.assertEqual(a2["f1a_disc_viols"], 0)
        self.assertEqual(a2["f1a_l1ker_viols"], 0)
        self.assertEqual(a2["bal_viols"], 0)
        self.assertEqual(a2["f5_viols"], 0)

        a3 = ballot_survivor_gap_and_repulsion_audit(max_census_bits=8)
        self.assertEqual(a3["alg_viols"], 0)
        self.assertEqual(a3["pos_stop_viols"], 0)
        self.assertEqual(a3["v2_bound_viols"], 0)
        self.assertFalse(a3["f1a_early_stop_sep"])
        self.assertTrue(a3["foil2_separated"])

        a4 = stopping_ballot_anchor_foil26_audit(max_foil_bits=8)
        self.assertEqual(a4["foil_div_viols"], 0)
        self.assertTrue(a4["foil2_separated"])

        res = RenormDiscrepancyProbe().run(
            RenormDiscrepancyConfig(max_bits=10, max_ballot_bits=8, max_census_bits=8, max_foil_bits=8)
        )
        self.assertEqual(res.metrics["exact_viols"], 0)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "renorm-discrepancy",
                "--max-bits",
                "10",
                "--max-ballot-bits",
                "8",
                "--max-census-bits",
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

# APAF Bioinformatics | test_wall1_sprints_b.py | Approved | 2026-12-19
