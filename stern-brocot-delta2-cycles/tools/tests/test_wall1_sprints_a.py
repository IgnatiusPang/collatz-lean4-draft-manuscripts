"""Lean #591-#593 & post-L2 zero-Lean sprints (DE-0219..DE-0225)."""

from __future__ import annotations

import cmath
import json
import math
import os
import subprocess
import sys
import unittest

from . import TOOLS_DIR
from collatz_cbr import (
    BilinearDecouplingSprintConfig,
    BilinearDecouplingSprintProbe,
    BoundedLyapunovShiftBanHypothesis,
    CRAMER_TILT,
    ConvergentChordCaptureBanHypothesis,
    ConvergentLyapunovSprintConfig,
    ConvergentLyapunovSprintProbe,
    CosetComplexDiamondConfig,
    CosetComplexDiamondProbe,
    DualThreeAdicTransferConfig,
    DualThreeAdicTransferProbe,
    FoilGate,
    MellinCosetConfig,
    MellinCosetProbe,
    MsbVdcShadowConfig,
    MsbVdcShadowProbe,
    PeelingMellinShadowConfig,
    PeelingMellinShadowProbe,
    PositiveSupercriticalAndUnitCycleChordHypothesis,
    PostL2SignedSprintConfig,
    PostL2SignedSprintProbe,
    RidoutHaloExcisionConfig,
    RidoutHaloExcisionProbe,
    ShortcutMap,
    TransferCosetConfig,
    TransferCosetProbe,
    Verdict,
    abs_cos_cauchy_schwarz_barrier_audit,
    adelic_shadow_foil26_and_nonperiodic_audit,
    best_2_3_convergent_chords,
    bilinear_2adic_3adic_horizon_equality_audit,
    block_coset_collision_msq,
    block_prefix_rigidity_and_coset_amgm_audit,
    block_wordc_injectivity_and_parseval_hierarchy_audit,
    build_extended_24_foil_gate,
    build_rational_unwrapping_halo,
    dyadic_valuation_zero_carry_tower_and_coset_audit,
    exact_mu_single_r,
    exact_mu_table,
    exact_three_adic_hamming_table,
    exact_three_adic_syracuse_table,
    extended_24_foil_multi_horizon_falsification_audit,
    fourier_transfer_odd_shell_and_hamming_audit,
    hamming_slice_v_conservation_and_saddle_audit,
    high_shell_extinction_and_upward_exit_audit,
    horizon_b_state_pair,
    hybrid_2adic_3adic_decomposition,
    hybrid_2adic_3adic_factorisation_and_decoupling_audit,
    interval_fourier_coeff,
    linear_mellin_even_odd,
    mellin_top_holder_burgess_audit,
    mellin_top_holder_burgess_profile,
    low_conductor_annihilation_and_coset_clearance_audit,
    lte_coset_and_markov_q_audit,
    mod6_vdc_a2_and_branch_overlap_audit,
    mod6_vdc_a2_and_branch_overlap_profile,
    monotone_lyapunov_and_chord_determinant_audit,
    monotone_lyapunov_prefix_table,
    msb_kl_js_tripling_contraction_audit,
    msb_kl_js_tripling_profile,
    multi_horizon_coupled_foil_gate_audit,
    nonperiodic_convergent_dilution_and_champion_audit,
    odd_shell_l2_closed_form,
    off_halo_l4_l2q_and_linf_decay_audit,
    off_halo_moment_profile,
    off_halo_twin_l4_contraction_and_leakage_audit,
    periodic_chord_capture_and_winding_ceiling_audit,
    radix3_fft,
    ridout_halo_disjointness_and_near_miss_audit,
    shadow_leading_zero_foil26_audit,
    shadow_record_floor_and_boundary_audit,
    shadow_record_floor_and_boundary_profile,
    shell_ballot_and_upward_exit_census,
    signed_linear_window_and_twin_reflection_audit,
    signed_mellin_cancellation_and_foil_gate_audit,
    signed_mellin_halo_bulk_split,
    spike_l4_barrier_and_foil2_audit,
    stopping_time_minkowski_and_bulk_ratio_audit,
    strict_ballot_conductor_spectrum,
    strict_ballot_extinction_and_ghost_proximity_audit,
    strict_ballot_multi_shell_conductor_audit,
    strict_ballot_words_exact,
    three_adic_mellin_conductor_clearance_audit,
    three_adic_shadow_nowrap_and_msb3_audit,
    three_adic_shadow_nowrap_profile,
    three_adic_transfer_and_spike_spectrum_audit,
    three_adic_unit_dft,
    top_shell_cs_dyadic_clone_and_foil2_audit,
    two_block_bilinear_spike_disjointness_audit,
    two_block_yz_fourier_pair,
    two_checkpoint_chord_metrics,
    two_step_coboundary_contraction_and_foil_gate_audit,
    two_step_complex_diamond_supermartingale_audit,
    unsigned_l2_ceiling_and_halo_audit,
    word_c_from_mask,
)


class TestWall1LabSprintsA(unittest.TestCase):
    """Lean #591-#593 & post-L2 zero-Lean sprints (DE-0219..DE-0225)."""

    def test_lean591_coset_complex_diamond_oracle(self) -> None:
        cos = dyadic_valuation_zero_carry_tower_and_coset_audit(b_list=(36, 48, 60))
        self.assertEqual(cos["coset_id_viols"], 0)
        self.assertEqual(cos["coset_bound_viols"], 0)
        self.assertEqual(cos["trichotomy_viols"], 0)
        self.assertEqual(cos["z4_collapse_viols"], 0)
        self.assertEqual(cos["tower_viols"], 0)
        self.assertTrue(cos["coset_rate_monotone_in_m"])
        self.assertTrue(cos["coset_m4_monotone_decay"])
        self.assertGreater(cos["coset_checks_total"], 500)

        blk = block_wordc_injectivity_and_parseval_hierarchy_audit(l_max=8)
        self.assertEqual(blk["injectivity_viols"], 0)
        self.assertEqual(blk["parseval_diag_viols"], 0)
        self.assertTrue(blk["spectra4_exact"])
        self.assertTrue(blk["ceilings_monotone"])
        self.assertGreater(blk["k4_ratio"], 0.37)

        dia = two_step_complex_diamond_supermartingale_audit(max_diamond_bits=24)
        self.assertEqual(dia["cramer_weight_viols"], 0)
        self.assertEqual(dia["diamond_fact_viols"], 0)
        self.assertEqual(dia["diamond_sup_viols"], 0)
        self.assertTrue(dia["diam2_quarter_monotone_decay"])
        self.assertTrue(dia["diam2_third_monotone_decay"])
        self.assertTrue(dia["complex_half_monotone_decay"])

        ab = abs_cos_cauchy_schwarz_barrier_audit()
        self.assertEqual(ab["minorant_c0_viols"], 0)
        self.assertEqual(ab["abscos_cs_lb_viols"], 0)
        self.assertTrue(ab["abscos_blowup_barrier_hit"])
        self.assertTrue(ab["foil2_separated"])

        res = CosetComplexDiamondProbe().run(CosetComplexDiamondConfig(max_bits=60, max_diamond_bits=24))
        self.assertEqual(res.verdict, Verdict.PASSED)
        self.assertEqual(res.evidence_mode, "coset_complex_diamond_cleared_abs_cos_cs_barrier")
        self.assertTrue(res.metrics["foil2_separated"])
        self.assertTrue(res.metrics["abscos_blowup_barrier_hit"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "coset-diamond", "--max-bits", "60", "--max-diamond-bits", "24", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_lean592_transfer_operator_coset_amgm_and_spike_barrier_oracle(self) -> None:
        tr = fourier_transfer_odd_shell_and_hamming_audit(max_fft_bits=12)
        self.assertEqual(tr["rec_viols"], 0)
        self.assertEqual(tr["scale_viols"], 0)
        self.assertEqual(tr["par_viols"], 0)
        self.assertEqual(tr["deficit_viols"], 0)
        self.assertEqual(tr["all_l2_viols"], 0)
        self.assertEqual(tr["odd_l2_viols"], 0)
        self.assertEqual(tr["ham_rec_viols"], 0)
        self.assertEqual(tr["ham_par_viols"], 0)

        st = stopping_time_minkowski_and_bulk_ratio_audit(max_fft_bits=14)
        self.assertEqual(st["st_viols"], 0)
        self.assertEqual(st["mink_viols"], 0)
        self.assertTrue(st["e_now_monotone_decay"])

        co = block_prefix_rigidity_and_coset_amgm_audit(l_max=6)
        self.assertEqual(co["prefix_rigidity_viols"], 0)
        self.assertEqual(co["diff_d1_viols"], 0)
        self.assertEqual(co["v1_inj_viols"], 0)
        self.assertEqual(co["msq_viols"], 0)
        self.assertEqual(co["ub_viols"], 0)
        self.assertTrue(co["v0_v1_all_match"])
        self.assertTrue(co["rates_monotone_to_renyi"])
        self.assertTrue(co["l4_beats_jensen_1912"])

        sp = spike_l4_barrier_and_foil2_audit(max_spike_bits=64)
        self.assertEqual(sp["l4_id_viols"], 0)
        self.assertEqual(sp["unwrap_viols"], 0)
        self.assertGreater(sp["l4_max_coeff"], 1.0)
        self.assertTrue(sp["spike_barrier_hit"])
        self.assertTrue(sp["foil2_separated"])

        tbl = exact_mu_table(8)
        self.assertAlmostEqual(abs(tbl[8][1] - exact_mu_single_r(8, 1)), 0.0, places=12)
        self.assertEqual(word_c_from_mask(4, 0b1010), (2, 14))
        self.assertAlmostEqual(block_coset_collision_msq(4, 2, 1), 1.0 / 6.0, places=12)
        self.assertGreater(odd_shell_l2_closed_form(8), 0.0)

        res = TransferCosetProbe().run(TransferCosetConfig(max_fft_bits=14, max_spike_bits=64, l_max=6))
        self.assertEqual(res.verdict, Verdict.PASSED)
        self.assertEqual(res.evidence_mode, "transfer_coset_amgm_cleared_spike_l4_barrier")
        self.assertTrue(res.metrics["foil2_separated"])
        self.assertTrue(res.metrics["spike_barrier_hit"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "transfer-coset", "--max-fft-bits", "14", "--max-spike-bits", "64", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_lean593_mellin_conductor_shell_and_top_shell_barrier_oracle(self) -> None:
        lq = lte_coset_and_markov_q_audit(max_bits=12)
        self.assertEqual(lq["lte_viols"], 0)
        self.assertEqual(lq["q_viols"], 0)
        self.assertEqual(lq["eig_viols"], 0)
        self.assertEqual(lq["src_viols"], 0)
        self.assertGreater(lq["contract_angle_frac"], 0.65)

        hm = hamming_slice_v_conservation_and_saddle_audit(max_ham_bits=12)
        self.assertEqual(hm["ham_odd_viols"], 0)
        self.assertEqual(hm["v_twin_viols"], 0)
        self.assertEqual(hm["v_mean_viols"], 0)
        self.assertEqual(hm["q_ham_viols"], 0)
        self.assertEqual(hm["saddle_viols"], 0)

        lc = low_conductor_annihilation_and_coset_clearance_audit(max_bits=12, max_ham_bits=12)
        self.assertEqual(lc["vanish_viols"], 0)
        self.assertEqual(lc["rms_viols"], 0)
        self.assertEqual(lc["recon_viols"], 0)
        self.assertEqual(lc["uncond_mu_viols"], 0)
        self.assertEqual(lc["uncond_v_viols"], 0)
        self.assertGreater(lc["alpha_mu_06"], 0.90)
        self.assertGreater(lc["alpha_v_06"], 0.92)

        tp = top_shell_cs_dyadic_clone_and_foil2_audit(max_bits=12, max_ham_bits=12)
        self.assertEqual(tp["clone_viols"], 0)
        self.assertEqual(tp["cs_id_viols"], 0)
        self.assertTrue(tp["cs_barrier_hit"])
        self.assertGreater(tp["top_cs_val"], 1.0e-2)
        self.assertGreater(tp["s4_diff_ratio_top"], 0.5)
        self.assertGreater(tp["ham_spike_sq"], 0.05)
        self.assertTrue(tp["foil2_separated"])

        res = MellinCosetProbe().run(MellinCosetConfig(max_bits=12, max_ham_bits=12))
        self.assertEqual(res.verdict, Verdict.PASSED)
        self.assertEqual(res.evidence_mode, "mellin_conductor_shell_cleared_top_shell_cs_barrier")
        self.assertTrue(res.metrics["cs_barrier_hit"])
        self.assertTrue(res.metrics["foil2_separated"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "mellin-coset", "--max-bits", "12", "--max-ham-bits", "12", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")
        self.assertEqual(payload["evidence_mode"], "mellin_conductor_shell_cleared_top_shell_cs_barrier")

    def test_post_l2_signed_sprint_and_de0219_audits(self) -> None:
        # 1. Shared grid2d helpers: strict_ballot_words_exact, linear_mellin_even_odd, interval_fourier_coeff, horizon_b_state_pair.
        words_8 = strict_ballot_words_exact(8)
        self.assertEqual(len(words_8), 19)
        def _chk_w(item) -> None:
            ones, c_val, z_val = item
            self.assertEqual(z_val % 2, 1)
            if z_val != 0:
                x0_p, y_p, x0_n, y_n, eps_c = horizon_b_state_pair(8, ones, c_val)
                self.assertEqual(y_p + y_n, 3 ** (ones + 1))
                self.assertIn(eps_c, (0, 1))
                self.assertGreater(x0_p, 1 << 8)
                self.assertLess(x0_n, 1 << 9)

        _ = tuple(map(_chk_w, words_8))

        mu_12 = exact_mu_table(12)[-1]
        f_ev, f_od = linear_mellin_even_odd(mu_12, 12)
        self.assertEqual(len(f_ev), 1 << 10)
        self.assertEqual(len(f_od), 1 << 10)
        self.assertAlmostEqual(interval_fourier_coeff(16, 4, 4, 0).real, 0.25, places=12)

        # 2. Audit 1 (DE-0219), Audit 2 (Signed + T*), Audit 3 (Bilinear + FoilGate), & Audit 4 (Extinction).
        a1 = unsigned_l2_ceiling_and_halo_audit(max_bits=14, max_ballot_bits=14)
        self.assertLess(a1["max_contract_err_even"], 1e-14)
        self.assertLess(a1["max_contract_err_odd"], 1e-14)
        self.assertLess(a1["max_top_energy_err"], 1e-14)
        self.assertEqual(a1["max_ballot_s4_diff"], 0.0)
        self.assertEqual(a1["max_free_step_s2_odd"], 0.0)
        self.assertEqual(a1["all_odd_z_viols"], 0)
        self.assertGreater(a1["max_blowup_75"], 10.0)
        self.assertGreater(a1["min_l1_cs_ratio"], 1.8)
        self.assertGreater(a1["min_s4_rem_ratio"], 0.12)

        a2 = signed_linear_window_and_twin_reflection_audit(max_bits=16, max_ballot_bits=12)
        self.assertEqual(a2["twin_reflection_viols"], 0)
        self.assertLess(a2["max_adjoint_pairing_err"], 1e-12)
        self.assertTrue(a2["sign_sep_3x1_vs_3xm1"])
        self.assertTrue(a2["adjoint_subthreshold_insufficient"])

        a3 = bilinear_2adic_3adic_horizon_equality_audit(max_ballot_bits=12)
        self.assertEqual(a3["bilinear_eq_viols"], 0)
        self.assertEqual(a3["foil_count"], 23)
        self.assertTrue(a3["both_killed_by_foils"])
        self.assertEqual(a3["carry_overflow_foil_report"]["verdict"], "KILLED")
        self.assertEqual(a3["signed_dip_foil_report"]["verdict"], "KILLED")

        a4 = strict_ballot_extinction_and_ghost_proximity_audit(max_extinct_bits=10)
        self.assertEqual([r["extinct_L_3x_p1"] for r in a4["shell_rows"]], [51, 40, 81])
        self.assertTrue(a4["all_5p1_survive"])

        # 3. Full PostL2SignedSprintProbe & CLI JSON round-trip.
        res = PostL2SignedSprintProbe().run(
            PostL2SignedSprintConfig(max_bits=16, max_ballot_bits=14, max_extinct_bits=12)
        )
        self.assertEqual(res.verdict, Verdict.KILLED)
        self.assertEqual(res.evidence_mode, "de0219_and_de0220_killed_adjoint_overflow_sprint")
        self.assertEqual(res.metrics["exact_viols"], 0)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "post-l2-sprint",
                "--max-bits",
                "16",
                "--max-ballot-bits",
                "12",
                "--max-extinct-bits",
                "10",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "KILLED")
        self.assertEqual(payload["evidence_mode"], "de0219_and_de0220_killed_adjoint_overflow_sprint")
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_bilinear_decoupling_and_ballot_conductor_sprint(self) -> None:
        # 1. Verify shared grid2d helpers: 2-block (y, z) Fourier pair, multi-shell conductor, & census.
        hat_y, hat_z, cnt1, cnt2 = two_block_yz_fourier_pair(6, 6, 4, 4)
        self.assertEqual(len(hat_y), 64)
        self.assertEqual(len(hat_z), 64)
        self.assertEqual(cnt1, 15)
        self.assertEqual(cnt2, 15)
        self.assertAlmostEqual(hat_y[0].real, 1.0, places=12)
        self.assertAlmostEqual(hat_z[0].real, 1.0, places=12)

        spec10 = strict_ballot_conductor_spectrum(10)
        self.assertTrue(spec10["mod4_all_three"])
        self.assertEqual(spec10["top_s4_diff"], 0.0)
        self.assertLessEqual(spec10["second_s4_diff"], 1e-18)

        cen8 = shell_ballot_and_upward_exit_census(8, map_a=3, map_c=1, shell_mult=1)
        self.assertEqual(cen8["ghost_sign_viol"], 0)
        self.assertEqual(cen8["extinct_L"], 40)
        self.assertEqual(cen8["extinct_L_up"], 40)

        # 2. Verify all four audits & normalised upper_half_share in [0, 1].
        a1 = two_block_bilinear_spike_disjointness_audit(max_bilin_n=16)
        self.assertEqual(a1["zero_carry_viols"], 0)
        self.assertLessEqual(a1["max_fourier_id_err"], 1e-11)
        self.assertGreater(a1["max_bilin_abs_over_main"], 1.0)

        a2 = strict_ballot_multi_shell_conductor_audit(max_ballot_bits=14)
        self.assertEqual(a2["mod4_viols"], 0)
        self.assertEqual(a2["top2_annihil_viols"], 0)
        self.assertTrue(a2["foil2_separated"])
        self.assertTrue(all(map(lambda r: 0.0 <= r["upper_half_share"] <= 1.0, a2["rows"])))

        a3 = high_shell_extinction_and_upward_exit_audit(max_census_bits=12)
        self.assertEqual(a3["ghost_sign_viols"], 0)
        self.assertTrue(a3["filter1_delta_plus_collapse"])

        a4 = multi_horizon_coupled_foil_gate_audit()
        self.assertEqual(a4["anchor_foil_verdict"], "PASSED")
        self.assertEqual(a4["upward_foil_verdict"], "KILLED")
        self.assertEqual(a4["upward_killed_count"], 4)
        self.assertTrue(a4["anchor_filter1_collapses"])

        # 3. Full BilinearDecouplingSprintProbe & CLI JSON round-trip.
        res = BilinearDecouplingSprintProbe().run(
            BilinearDecouplingSprintConfig(max_bilin_n=16, max_ballot_bits=12, max_census_bits=12)
        )
        self.assertEqual(res.verdict, Verdict.KILLED)
        self.assertEqual(
            res.evidence_mode,
            "de0221_de0222_bilinear_overlap_and_ballot_subshell_spike_sprint",
        )
        self.assertEqual(res.metrics["exact_viols"], 0)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "bilinear-decoupling",
                "--max-bilin-n",
                "16",
                "--max-ballot-bits",
                "12",
                "--max-census-bits",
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
            "de0221_de0222_bilinear_overlap_and_ballot_subshell_spike_sprint",
        )
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_multi_horizon_convergent_lyapunov_sprint_and_de0223_audits(self) -> None:
        # 1. Shared grid2d.py multi-horizon convergent-chord and monotone Lyapunov primitives.
        chords = best_2_3_convergent_chords(max_dt=84, gap_cap=0.22)
        chord_dts = {row[0] for row in chords}
        self.assertTrue(all(map(lambda dt: dt in chord_dts, (8, 19, 27, 46, 65, 84))))

        orb_c5 = ShortcutMap(3, 5).orbit(123, 28)
        tbl = monotone_lyapunov_prefix_table(orb_c5.word.as_tuple, a_mult=3)
        self.assertEqual(len(tbl), 29)
        met = two_checkpoint_chord_metrics(tbl, orb_c5.states, 5, 1, 28)
        self.assertEqual(met["chord_eq_err"], 0)
        self.assertEqual(met["det_c_elim_err"], 0)
        self.assertTrue(met["is_repeat"])
        self.assertGreater(met["defect_over_gap"], 1.0)

        # 2. All four DE-0223 audits and 24-case extended FoilGate (FoilGate.default() stays 23).
        self.assertEqual(len(FoilGate.default().cases), 23)
        gate_24 = build_extended_24_foil_gate()
        self.assertEqual(len(gate_24.cases), 24)
        self.assertEqual(gate_24.screen(PositiveSupercriticalAndUnitCycleChordHypothesis()).verdict, Verdict.PASSED)
        self.assertEqual(gate_24.screen(ConvergentChordCaptureBanHypothesis()).verdict, Verdict.KILLED)
        self.assertEqual(gate_24.screen(BoundedLyapunovShiftBanHypothesis()).verdict, Verdict.KILLED)

        a1 = monotone_lyapunov_and_chord_determinant_audit()
        self.assertEqual(a1["u_viols"], 0)
        self.assertEqual(a1["mono_viols"], 0)
        self.assertEqual(a1["chord_viols"], 0)
        self.assertEqual(a1["det_viols"], 0)

        a2 = periodic_chord_capture_and_winding_ceiling_audit()
        self.assertTrue(a2["all_target_a3_captured_by_repeat"])
        self.assertEqual(a2["winding_viols"], 0)
        self.assertEqual(a2["periodic_hyp_verdict"], "PASSED")

        a3 = nonperiodic_convergent_dilution_and_champion_audit(max_bits=14)
        self.assertTrue(a3["all_b_ge_10_nonperiodic"])
        self.assertLess(a3["max_top_b_defect_over_gap"], 0.06)
        self.assertLess(a3["max_b_ge_10_z_hover"], 4.5)
        self.assertTrue(a3["dilution_confirmed"])

        a4 = extended_24_foil_multi_horizon_falsification_audit()
        self.assertEqual(a4["foil_count"], 24)
        self.assertEqual(a4["periodic_report"]["verdict"], "PASSED")
        self.assertEqual(a4["chord_capture_report"]["verdict"], "KILLED")
        self.assertEqual(a4["bounded_lyapunov_report"]["verdict"], "KILLED")
        self.assertIn("foil1b_primitive_3x_minus_23_B10_x1671", a4["bounded_lyapunov_report"]["killed_by"])
        self.assertTrue(a4["both_nonperiodic_killed"])

        # 3. Full ConvergentLyapunovSprintProbe & CLI JSON round-trip.
        res = ConvergentLyapunovSprintProbe().run(ConvergentLyapunovSprintConfig(max_bits=14))
        self.assertEqual(res.verdict, Verdict.KILLED)
        self.assertEqual(
            res.evidence_mode,
            "de0223_killed_convergent_dilution_and_lyapunov_hover_sprint",
        )
        self.assertEqual(res.metrics["exact_viols"], 0)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "convergent-sprint",
                "--max-bits",
                "14",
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
            "de0223_killed_convergent_dilution_and_lyapunov_hover_sprint",
        )
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_ridout_halo_excision_and_off_halo_l4_sprint(self) -> None:
        # 1. Shared grid2d.py rational unwrapping halo, off-halo moments, & Mellin split primitives.
        mu_tbl = exact_mu_table(12, p_val=CRAMER_TILT.p)
        halo_10 = build_rational_unwrapping_halo(10, 0.25, 0.12, 0.18)
        self.assertEqual(halo_10["n_bits"], 7)
        self.assertGreater(halo_10["halo_density"], 0.0)
        self.assertLess(halo_10["halo_density"], 1.0)

        prof_12 = off_halo_moment_profile(
            mu_tbl[12],
            12,
            build_rational_unwrapping_halo(12, 0.25, 0.12, 0.18),
            top_k=3,
        )
        self.assertAlmostEqual(
            prof_12["s4_halo"] + prof_12["s4_bulk"],
            prof_12["s4_all"],
            places=12,
        )
        self.assertLess(prof_12["s4_diff_bulk_fft_err"], 1e-10)
        self.assertEqual(len(prof_12["top_bulk_spikes"]), 3)

        split_12 = signed_mellin_halo_bulk_split(
            mu_tbl[12],
            12,
            3,
            build_rational_unwrapping_halo(12, 0.25, 0.12, 0.18),
        )
        self.assertLess(split_12["recon_err"], 1e-10)
        self.assertAlmostEqual(
            split_12["true_win_halo"] + split_12["true_win_bulk"],
            split_12["true_win_all"],
            places=12,
        )

        # 2. All four DE-0224 audits at fast max_bits=12.
        a1 = ridout_halo_disjointness_and_near_miss_audit(max_bits=12)
        self.assertEqual(a1["twin_inv_viols"], 0)
        self.assertEqual(a1["large_b_wrap_delta"], 0)
        self.assertTrue(a1["ridout_cond_delta_ok"])

        a2 = off_halo_l4_l2q_and_linf_decay_audit(max_bits=12)
        self.assertLess(a2["max_fft_err"], 1e-10)
        self.assertTrue(a2["poly_m1_barrier_hit"])

        a3 = off_halo_twin_l4_contraction_and_leakage_audit(max_bits=12)
        self.assertEqual(a3["id_viols"], 0)
        self.assertTrue(a3["foil2_separated"])
        self.assertTrue(a3["same_mask_l4_rising"])

        a4 = signed_mellin_cancellation_and_foil_gate_audit(max_bits=12)
        self.assertEqual(a4["recon_viols"], 0)
        self.assertTrue(a4["delta_mode"]["cs_over_main_growing"])

        # 3. Full RidoutHaloExcisionProbe & CLI JSON round-trip.
        res = RidoutHaloExcisionProbe().run(RidoutHaloExcisionConfig(max_bits=12))
        self.assertEqual(res.verdict, Verdict.KILLED)
        self.assertEqual(
            res.evidence_mode,
            "de0224_off_halo_m1_poly_and_l4_boundary_leakage_barrier",
        )
        self.assertEqual(res.metrics["exact_viols"], 0)
        self.assertTrue(res.metrics["foil2_separated"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "ridout-halo",
                "--max-bits",
                "12",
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
            "de0224_off_halo_m1_poly_and_l4_boundary_leakage_barrier",
        )
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_dual_three_adic_transfer_and_hybrid_factorisation_sprint(self) -> None:
        # 1. Shared grid2d.py radix-3 FFT, unit DFT, 3-adic transfer, & hybrid decomposition.
        vec9 = tuple(complex(math.cos(0.4 * i), math.sin(0.3 * i)) for i in range(9))
        fft9 = radix3_fft(vec9)
        self.assertEqual(len(fft9), 9)
        ang9 = -2j * math.pi / 9.0
        self.assertTrue(
            all(
                map(
                    lambda k: abs(fft9[k] - sum(map(lambda t: vec9[t] * cmath.exp(ang9 * float((k * t) % 9)), range(9)))) < 1e-11,
                    range(9),
                )
            )
        )

        vec18 = tuple(complex(math.cos(0.2 * i), -math.sin(0.5 * i)) for i in range(18))
        udft18 = three_adic_unit_dft(vec18)
        self.assertEqual(len(udft18), 18)
        ang18 = -2j * math.pi / 18.0
        self.assertTrue(
            all(
                map(
                    lambda k: abs(udft18[k] - sum(map(lambda t: vec18[t] * cmath.exp(ang18 * float((k * t) % 18)), range(18)))) < 1e-11,
                    range(18),
                )
            )
        )

        psi_tbl = exact_three_adic_syracuse_table(4, CRAMER_TILT.p, max_a=40)
        self.assertEqual(len(psi_tbl[4]), 81)
        self.assertAlmostEqual(abs(psi_tbl[4][0] - 1.0), 0.0, places=10)
        ham3_tbl = exact_three_adic_hamming_table(6, 6)
        mu_tbl = exact_mu_table(10, p_val=CRAMER_TILT.p)
        dec = hybrid_2adic_3adic_decomposition(10, 3, 3, mu_tbl[7], ham3_tbl, p_val=CRAMER_TILT.p)
        self.assertLessEqual(abs(mu_tbl[10][3] - dec["approx"]), dec["err_bound"] + 1e-12)

        # 2. All four DE-0225 audits at fast parameters (max_m=6, max_bits=12, max_ham_t=8).
        a1 = three_adic_transfer_and_spike_spectrum_audit(max_m=6, max_ham_t=8)
        self.assertEqual(a1["sibling_parseval_viols"], 0)
        self.assertEqual(a1["ham3_rec_viols"], 0)
        self.assertTrue(a1["crit_3adic_spike_persists"])
        self.assertTrue(a1["prof_crit"]["last_in_pow2_locus"])

        a2 = hybrid_2adic_3adic_factorisation_and_decoupling_audit(max_bits=12, max_t=6)
        self.assertEqual(a2["hyb_err_viols"], 0)
        self.assertGreater(a2["last_quart_triv_over_target"], 1.0)

        a3 = three_adic_mellin_conductor_clearance_audit(max_m=6)
        self.assertEqual(a3["exact_viols"], 0)
        self.assertEqual(a3["q_crit"]["alpha_crit_3"], 0.0)
        self.assertGreater(a3["q_crit"]["last_cs_over_main"], 1.0)

        a4 = two_step_coboundary_contraction_and_foil_gate_audit(max_bits=12, max_ham_t=6)
        self.assertEqual(a4["coboundary_id_viols"], 0)
        self.assertEqual(a4["d0_viols"], 0)
        self.assertEqual(a4["d1_viols"], 0)
        self.assertEqual(a4["foil1a_sym_viols"], 0)
        self.assertTrue(a4["foil2_separated"])

        # 3. Full DualThreeAdicTransferProbe & CLI JSON round-trip.
        res = DualThreeAdicTransferProbe().run(
            DualThreeAdicTransferConfig(max_m=6, max_bits=12, max_ham_t=8)
        )
        self.assertEqual(res.verdict, Verdict.KILLED)
        self.assertEqual(
            res.evidence_mode,
            "de0225_3adic_qc_l2_blowup_and_hybrid_decoupling_barrier",
        )
        self.assertEqual(res.metrics["exact_viols"], 0)
        self.assertTrue(res.metrics["foil2_separated"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "dual-3adic",
                "--max-m",
                "6",
                "--max-bits",
                "12",
                "--max-ham-t",
                "8",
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
            "de0225_3adic_qc_l2_blowup_and_hybrid_decoupling_barrier",
        )
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_msb_vdc_shadow_sprint(self) -> None:
        # 1. Core domain primitives in msb_shadow_ops.py.
        p1 = mod6_vdc_a2_and_branch_overlap_profile(10, 5, a_val=3, c_val=1, p_val=CRAMER_TILT.p)
        self.assertLessEqual(float(p1["top_id_err"]), 1e-12)
        self.assertLessEqual(float(p1["mod6_split_err"]), 1e-12)
        self.assertLessEqual(float(p1["f0_id_err"]), 1e-12)
        self.assertLessEqual(float(p1["msb_conv_err"]), 1e-12)
        self.assertLessEqual(float(p1["branch_cross_err"]), 1e-12)
        self.assertEqual(int(p1["vdc_viols"]), 0)
        self.assertAlmostEqual(float(p1["full_r_mod3"]), float(p1["bare_r_mod3"]), places=10)

        p2 = msb_kl_js_tripling_profile(10, 8, a_val=3, c_val=1, p_val=CRAMER_TILT.p)
        self.assertLessEqual(float(p2["f0_id_err"]), 1e-12)
        self.assertLessEqual(float(p2["kl_js_id_err"]), 1e-12)
        self.assertLessEqual(float(p2["chi2_id_err"]), 1e-12)
        self.assertLessEqual(float(p2["msb_parseval_err"]), 1e-11)
        self.assertEqual(int(p2["msb_pinsker_viol"]), 0)

        p3 = three_adic_shadow_nowrap_profile(6, 12, a_val=3, c_val=1, max_word_l=10)
        self.assertEqual(int(p3["qt0_viols"]), 0)
        self.assertEqual(int(p3["ct_cap_viols"]), 0)
        self.assertEqual(int(p3["shadow_step_viols"]), 0)
        self.assertEqual(int(p3["anticorr_viols"]), 0)
        self.assertEqual(int(p3["survivor_count"]), 5)

        # 2. All four DE-0233 audits at fast parameters.
        a1 = mod6_vdc_a2_and_branch_overlap_audit(max_bits=12)
        self.assertEqual(a1["top_id_viols"], 0)
        self.assertEqual(a1["mod6_split_viols"], 0)
        self.assertEqual(a1["f0_id_viols"], 0)
        self.assertEqual(a1["msb_conv_viols"], 0)
        self.assertEqual(a1["branch_cross_viols"], 0)
        self.assertEqual(a1["vdc_viols"], 0)
        self.assertEqual(a1["f1a_mod6_sym_viols"], 0)
        self.assertGreater(float(a1["last_half_vdc_a2_mod6_over_main"]), 1.0)

        a2 = msb_kl_js_tripling_contraction_audit(max_msb_bits=12)
        self.assertEqual(a2["f0_viols"], 0)
        self.assertEqual(a2["kl_js_viols"], 0)
        self.assertEqual(a2["chi2_viols"], 0)
        self.assertEqual(a2["parseval_viols"], 0)
        self.assertEqual(a2["pinsker_viols"], 0)
        self.assertLess(float(a2["a90_last_net_kl"]), 0.0)
        self.assertFalse(bool(a2["msb_closes"]))

        a3 = three_adic_shadow_nowrap_and_msb3_audit(max_shadow_bits=10)
        self.assertEqual(a3["qt0_viols"], 0)
        self.assertEqual(a3["cap_viols"], 0)
        self.assertEqual(a3["step_viols"], 0)
        self.assertEqual(a3["ac_viols"], 0)
        self.assertLess(float(a3["last_p1_msb3_kl"]), 0.02)
        self.assertAlmostEqual(float(a3["last_p1_msb3_kl"]), float(a3["last_m1_msb3_kl"]), places=10)

        a4 = adelic_shadow_foil26_and_nonperiodic_audit(max_foil_bits=10)
        self.assertEqual(a4["foil_shadow_viols"], 0)
        self.assertTrue(a4["foil2_separated"])
        self.assertEqual(a4["bare_verdict"], "KILLED")
        self.assertEqual(a4["ret_verdict"], "KILLED")
        self.assertGreater(int(a4["l2b_np_3p1"]), 0)

        # 3. Full MsbVdcShadowProbe & CLI JSON round-trip.
        res = MsbVdcShadowProbe().run(
            MsbVdcShadowConfig(max_bits=12, max_msb_bits=12, max_shadow_bits=10, max_foil_bits=10)
        )
        self.assertEqual(res.verdict, Verdict.KILLED)
        self.assertEqual(
            res.evidence_mode,
            "de0233_mod6_vdc_a2_msb_tripling_and_shadow_nonperiodic_barrier",
        )
        self.assertEqual(res.metrics["exact_viols"], 0)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "msb-shadow",
                "--max-bits",
                "12",
                "--max-msb-bits",
                "12",
                "--max-shadow-bits",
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
        self.assertEqual(
            payload["evidence_mode"],
            "de0233_mod6_vdc_a2_msb_tripling_and_shadow_nonperiodic_barrier",
        )
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_peeling_mellin_shadow_sprint(self) -> None:
        from collatz_cbr import (
            top_conductor_peeling_audit,
            top_conductor_peeling_profile,
        )

        # 1. Domain ops exact identities across small B.
        p1 = top_conductor_peeling_profile(8, 3, 6, a_val=3, c_val=1)
        self.assertLess(float(p1["peel_id_err"]), 1e-11)
        self.assertLess(float(p1["f1a_sym_err"]), 1e-11)
        self.assertEqual(p1["mod_aj_cap_viol"], 0)

        p2 = mellin_top_holder_burgess_profile(8, 6, a_val=3, c_val=1, include_ballot=True)
        self.assertLess(float(p2["mellin_top_parseval_err"]), 1e-11)
        self.assertLess(float(p2["mellin_inner_err"]), 1e-11)
        self.assertLess(float(p2["gauss_mod_err"]), 1e-11)
        self.assertLess(float(p2["gauss_transfer_err"]), 1e-10)
        self.assertLess(float(p2["f1a_mellin_sym_err"]), 1e-11)
        self.assertEqual(p2["bal_viols"], 0)

        p3 = shadow_record_floor_and_boundary_profile(6, 12, a_val=3, c_val=1, max_tree_l=10, record_search_cap=256)
        self.assertEqual(p3["carry_cap_viols"], 0)
        self.assertEqual(p3["shadow_win_viols"], 0)
        self.assertEqual(p3["leading_zero_viols"], 0)
        self.assertEqual(p3["refl_boundary_viols"], 0)
        self.assertEqual(p3["mu_record_12"], 27)

        # 2. All 4 sprint audits.
        a1 = top_conductor_peeling_audit(max_bits=12, max_d=4)
        self.assertEqual(a1["peel_id_viols"], 0)
        self.assertEqual(a1["f1a_sym_viols"], 0)
        self.assertEqual(a1["mod_aj_cap_viols"], 0)

        a2 = mellin_top_holder_burgess_audit(max_bits=12, max_ballot_bits=10)
        self.assertEqual(a2["parseval_viols"], 0)
        self.assertEqual(a2["inner_viols"], 0)
        self.assertEqual(a2["gauss_mod_viols"], 0)
        self.assertEqual(a2["gauss_trans_viols"], 0)
        self.assertEqual(a2["f1a_mellin_viols"], 0)

        a3 = shadow_record_floor_and_boundary_audit(max_shadow_bits=10)
        self.assertEqual(a3["carry_cap_viols"], 0)
        self.assertEqual(a3["shadow_win_viols"], 0)
        self.assertEqual(a3["leading_zero_viols"], 0)
        self.assertEqual(a3["refl_boundary_viols"], 0)

        a4 = shadow_leading_zero_foil26_audit(max_foil_bits=10)
        self.assertEqual(a4["foil_div_viols"], 0)
        self.assertTrue(a4["foil2_separated"])

        # 3. Probe + CLI JSON round-trip.
        cfg = PeelingMellinShadowConfig(
            max_bits=12, max_d=4, max_ballot_bits=10, max_shadow_bits=10, max_foil_bits=10
        )
        res = PeelingMellinShadowProbe().run(cfg)
        self.assertEqual(res.metrics["exact_viols"], 0)
        self.assertTrue(res.metrics["foil2_separated"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "peeling-mellin",
                "--max-bits",
                "12",
                "--max-d",
                "4",
                "--max-ballot-bits",
                "10",
                "--max-shadow-bits",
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
        self.assertEqual(payload["metrics"]["exact_viols"], 0)
        self.assertIn(payload["verdict"], ("PASSED", "KILLED"))

# APAF Bioinformatics | test_wall1_sprints_a.py | Approved | 2026-12-19
