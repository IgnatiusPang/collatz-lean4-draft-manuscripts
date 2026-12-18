"""Unit and CLI integration tests for the Carry-Ballot-Reciprocity (CBR) toolset."""

from __future__ import annotations

import ast
import glob
import json
import os
import subprocess
import sys
import unittest

TOOLS_DIR = os.path.dirname(os.path.abspath(__file__))
if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)

from collatz_cbr import (  # noqa: E402
    CRAMER_TILT,
    HAS_SYMPY,
    VALID_MAPS,
    BallotSkeleton,
    BallotSwapTrapezoidConfig,
    BallotSwapTrapezoidProbe,
    Base32Config,
    Base32NumerationProbe,
    BohrL2SieveConfig,
    BohrL2SieveProbe,
    BohrSlabAnalyzer,
    CarryDigitTransducer,
    CarryQuotientUnwrapConfig,
    CarryQuotientUnwrapProbe,
    CosetComplexDiamondConfig,
    CosetComplexDiamondProbe,
    DeterminantRankConfig,
    DeterminantRankProbe,
    DeterminantValuationConfig,
    FareyVertexLoudConfig,
    FareyVertexLoudProbe,
    FoilGate,
    FrequencyRegime,
    Ghost,
    GhostScanConfig,
    GhostScanProbe,
    HomogeneityProbe,
    MultiCutTowerConfig,
    MultiCutTowerProbe,
    Orbit,
    ParityWord,
    QuietSlabCofactorProbe,
    QuietSlabConfig,
    QuotientChainConfig,
    QuotientChainHypothesis,
    QuotientChainProbe,
    Shell,
    ShortcutMap,
    SwapGrid2D,
    ThreeBlockHybridBohrConfig,
    ThreeBlockHybridBohrProbe,
    ThreeRegimeKInvariantConfig,
    ThreeRegimeKInvariantProbe,
    TransducerTwinGapKConfig,
    TransducerTwinGapKProbe,
    TwoAdicDeterminantValuationProbe,
    UpwardChainConfig,
    UpwardChainProbe,
    Verdict,
    VerticalBase3CorridorConfig,
    VerticalBase3CorridorProbe,
    analyse_orbit,
    analyse_seam2b_carry_coupling,
    analyze_homogeneity,
    carry_chain_length,
    carry_free_step,
    christoffel_word,
    compare_foil_walsh_and_carries,
    cycle_sum_C,
    exact_carry,
    foil2_continuation_separation,
    foil_shortcut_step,
    foil_truncated_carry_step,
    fwht,
    probe_a1_lsb_avalanche_and_carry_fuel,
    probe_a2_archimedean_overshoot_coupling,
    probe_b1_cyclic_minimum_polytope,
    probe_b2_2adic_positivity_and_crt_on_mplus,
    probe_backward_ifs_branching,
    probe_ballot_exit_pinch_and_shifted_even_defect,
    probe_ballot_fourier_l1,
    probe_carry_transfer_and_odd_r,
    probe_divergence_upward_exit_frequent_shell,
    probe_garner_terras_and_rational_ghost_shells,
    probe_glide_peak_excursion_and_backward_preimages,
    probe_gowers_uniformity,
    probe_horizon_extension_near_critical_bohr,
    probe_korec_phase_transition_and_ghost_topological_density,
    probe_linear_horizon_disjointness,
    probe_multiblock_checkpoint_decay,
    probe_seam2b_block_arity,
    probe_subshell_capacity_and_foil_five,
    probe_superlog_horizon_extinction,
    probe_three_adic_fiber_collapse_and_half_fib_basin,
    probe_toric_height_and_radical,
    probe_transcendental_carry_floor_and_mirror_shells,
    probe_uncoupled_prefix_suffix_cushion_barrier,
    probe_unit1_polynomial_anf_degree,
    probe_unit2_supercritical_subhorizon_evacuation,
    probe_unit3_offset_dominance_and_growing_foils,
    probe_wall2_global_lattice,
    probe_zero_wrap_two_prime_reciprocity,
    run_unified_report,
    scan_carry_filtration,
    scan_carry_phase_diagram,
    shifted_defect_symbolic,
    shortcut_step,
    signed_walsh_spectrum,
    truncated_carry_step,
)
from collatz_cbr.wall1_lab import (  # noqa: E402
    PrimitiveOnlyHypothesis,
    ScaleInvariantBallotHypothesis,
    TargetShellFixedOffsetHypothesis,
    TranslatedShellBlindHypothesis,
    abs_cos_cauchy_schwarz_barrier_audit,
    ballot_log_concavity_and_corridor_audit,
    base3_zero_block_expansion_audit,
    bezout_farey_subset_audit,
    block1_fiber_factor_audit,
    block_wordc_injectivity_and_parseval_hierarchy_audit,
    carry_quotient_unwrap_and_reciprocal_audit,
    collinearity_bad_freq_multiplicity_probe,
    conditioned_ballot_bridge_audit,
    discrete_trapezoid_transfer_audit,
    dyadic_valuation_zero_carry_tower_and_coset_audit,
    effective_two_log_iteration_audit,
    even_step_ballot_swap_audit,
    exact_four_pow_zv_and_near_half_audit,
    exponential_horizon_linear_k_floor,
    extract_odd_quotient_chain,
    from_base32_digits,
    gap_g_k_persistence_and_small_j_divisibility_audit,
    jensen_parseval_diagonal_barrier_audit,
    legacy_carry_snapshot,
    legacy_cycle_sum,
    linear_k_unwrapped_sniper_probe,
    log_concave_left_mode_and_corridor_escape_audit,
    one_run_cut_endpoints,
    prefix_injection_and_ballot_monotonicity_audit,
    pythagorean_twin_and_cross_regime_collinearity_audit,
    regime3_lattice_collinearity_audit,
    small_gamma_k_invariant_and_trap_escape_audit,
    theoretical_cut_ceilings,
    three_block_hybrid_bohr_check,
    three_regime_l2_energy_and_supermartingale_audit,
    to_base32_digits,
    transducer_2d_and_endpoint_zv_audit,
    two_block_three_adic_convolution_check,
    two_step_complex_diamond_supermartingale_audit,
    two_step_vertical_supermartingale_audit,
    universal_farey_quiet_slab_audit,
    universal_k_horizon_ceiling,
    verify_multi_cut_divisibility,
    verify_odd_quotient_recurrence,
    verify_universal_k_altitude_ceiling,
    vertex_loud_supermartingale_and_linear_k_probe,
    vertical_recurrence_and_two_adic_window_audit,
)


class TestCollatzCBR(unittest.TestCase):
    """Exact algebraic, spectral, and CLI checks for collatz_cbr."""

    def test_exact_carry_splitting_identity(self) -> None:
        for x in range(1, 2001):
            cf = carry_free_step(x)
            carry = exact_carry(x)
            self.assertEqual(shortcut_step(x), cf + carry)
            self.assertGreaterEqual(carry, 0)
            if x % 2 == 1:
                self.assertGreaterEqual(carry, 1)

    def test_truncated_carry_interpolation(self) -> None:
        for x in range(1, 2001, 2):
            self.assertEqual(truncated_carry_step(x, 0), carry_free_step(x))
            self.assertEqual(truncated_carry_step(x, x.bit_length() + 2), shortcut_step(x))

    def test_carry_free_bit_length_invariance(self) -> None:
        for B in range(1, 11):
            bound = 1 << B
            for x in range(bound):
                self.assertLess(carry_free_step(x), bound)

    def test_one_bit_carry_two_step_drop(self) -> None:
        self.assertEqual(truncated_carry_step(1, 1), 0)
        for x in range(2, 2001):
            y = truncated_carry_step(x, 1)
            z = truncated_carry_step(y, 1)
            self.assertTrue(y < x or z < x, f"Expected <= 2 step drop for x={x}")

    def test_orbit_27(self) -> None:
        orb = analyse_orbit(27, max_steps=150)
        self.assertEqual(orb["stopping_time"], 59)
        self.assertEqual(orb["steps_to_one"], 70)
        self.assertGreater(orb["ballot_cone_depth"], 20)

    def test_fwht_parseval_identity(self) -> None:
        vec = [1.0, 0.0, 1.0, 1.0, 0.0, 0.0, 1.0, 0.0]
        n = len(vec)
        coeffs = [c / n for c in fwht(vec)]
        l2_sq = sum(c * c for c in coeffs)
        mean_f2 = sum(v * v for v in vec) / n
        self.assertAlmostEqual(l2_sq, mean_f2, places=12)

        spec = signed_walsh_spectrum(bits=7, steps=7)
        self.assertAlmostEqual(spec["l2_norm"] ** 2, spec["parseval_mean_f2"], places=5)

    def test_christoffel_and_cycle_sum(self) -> None:
        w = christoffel_word(20, 12)
        self.assertEqual(len(w), 20)
        self.assertEqual(sum(w), 12)
        c_val = cycle_sum_C(w)
        self.assertGreater(c_val, 0)
        D = (1 << 20) - (3 ** 12)
        self.assertNotEqual(c_val % D, 0)

    def test_unified_report_and_cli_json(self) -> None:
        rep = run_unified_report(bits=8, max_r=4, S=20, m=12)
        self.assertIn("layer1_carry_filtration", rep)
        self.assertIn("layer4_witt", rep)
        r0 = rep["layer1_carry_filtration"]["rows"][0]
        r1 = rep["layer1_carry_filtration"]["rows"][1]
        self.assertLessEqual(r0["surv_B"], 1)
        self.assertEqual(r0["surv_2B"], 0)
        self.assertEqual(r0["surv_4B"], 0)
        self.assertEqual(r1["surv_B"], 0)
        self.assertEqual(rep["layer1_carry_filtration"]["critical_r"], 2)

        cli_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cli_path, "report", "--bits", "8", "--max-r", "4", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        parsed = json.loads(proc.stdout)
        self.assertEqual(parsed["layer1_carry_filtration"]["bits"], 8)

    def test_foil_truncated_convergence(self) -> None:
        for map_name in VALID_MAPS:
            for x in range(1, 1000):
                exact = foil_shortcut_step(x, map_name=map_name)
                r_needed = carry_chain_length(x, map_name=map_name)
                self.assertEqual(foil_truncated_carry_step(x, r_needed + 2, map_name=map_name), exact)
                if map_name == "3x+1":
                    self.assertEqual(foil_truncated_carry_step(x, 2, map_name="3x+1"), truncated_carry_step(x, 2))

    def test_carry_phase_diagram_and_3x_minus_1_cycle(self) -> None:
        res_p = scan_carry_phase_diagram(bits=6, max_r=3, max_steps=400, map_name="3x+1")
        self.assertEqual(res_p["rows"][0]["nontrivial_cycle_count"], 0)
        self.assertEqual(res_p["rows"][1]["nontrivial_cycle_count"], 0)

        res_m = scan_carry_phase_diagram(bits=6, max_r=4, max_steps=400, map_name="3x-1")
        inf_row = res_m["rows"][-1]
        mins = {c["min_val"] for c in inf_row["nontrivial_cycles"]}
        self.assertIn(5, mins)
        self.assertIn(17, mins)

    def test_foil_diff_and_seam2b_carry_and_cli(self) -> None:
        foil_res = compare_foil_walsh_and_carries(bits=6, steps=6, max_r=2)
        self.assertEqual(set(foil_res["by_map"].keys()), set(VALID_MAPS))
        self.assertEqual(len(foil_res["diff_3x_plus_1_vs_3x_minus_1"]), 4)

        s2b_res = analyse_seam2b_carry_coupling(S=16, m=10, max_words=500)
        self.assertGreater(s2b_res["words_scanned"], 100)
        self.assertIn("low_K_popcount_ratio", s2b_res["div_inside_cop_range_frac"])

        cli_path = os.path.join(TOOLS_DIR, "cbr.py")
        for subcmd in (
            ["carry-phase", "--bits", "6", "--max-r", "2", "--json"],
            ["foil-diff", "--bits", "6", "--steps", "6", "--max-r", "2", "--json"],
            ["seam2b-carry", "--S", "16", "--m", "10", "--max-words", "200", "--json"],
            ["lit-probes", "--t3-bits", "8", "--t5-bits", "8", "--gowers-bits", "6", "--seam-max-words", "100", "--json"],
        ):
            proc = subprocess.run(
                [sys.executable, cli_path] + subcmd,
                check=True,
                capture_output=True,
                text=True,
            )
            self.assertIsInstance(json.loads(proc.stdout), dict)

    def test_literature_probes_smoke(self) -> None:
        p1 = probe_carry_transfer_and_odd_r(t3_bits=8, t5_bits=8, max_r=4)
        self.assertEqual(len(p1["scans"]["T2"]["distinct_cycles"]) > 0, True)
        self.assertEqual(p1["scans"]["T3"]["extinct"], 128)
        p2 = probe_gowers_uniformity(bits=6, steps=6, max_r=3, compute_u3=True)
        self.assertEqual(set(p2["by_map"].keys()), set(VALID_MAPS))
        p3 = probe_seam2b_block_arity(cases=((16, 10),), max_words=200)
        self.assertGreater(len(p3["cases"][0]["strata_by_block_count"]), 1)
        p4 = probe_toric_height_and_radical(S=16, m=10, max_words=200)
        self.assertGreater(p4["coprime_DE0168_n_abc_q"]["count"], 0)

    def test_sign_asymmetric_probes_and_cli(self) -> None:
        from collatz_cbr.sign_asymmetric_probes import _all_cyclic_sums

        w_17 = (1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0)
        d_minus_11_7 = (3 ** 7) - (1 << 11)
        expected_shifts = [cycle_sum_C(w_17[t:] + w_17[:t]) for t in range(len(w_17))]
        self.assertEqual(_all_cyclic_sums(w_17, -d_minus_11_7), expected_shifts)

        a1 = probe_a1_lsb_avalanche_and_carry_fuel(bits_list=(8,), high_glide_seeds=(27,))
        self.assertEqual(a1["shells"][0]["bits"], 8)
        self.assertIn("3x+1", a1["shells"][0]["by_map"])
        self.assertIn("carry_fuel_cf2", a1["shells"][0]["by_map"]["3x+1"]["all_odd"])
        self.assertGreater(a1["high_glide_seeds"]["27"]["3x+1"]["L_room0"], 20)

        a2 = probe_a2_archimedean_overshoot_coupling(bits_list=(8,), u3_max_bits=8)
        self.assertIn("u3", a2["shells"][0]["by_map"]["3x+1"])
        self.assertIn("f_delta", a2["shells"][0]["diff_3p1_minus_3m1"]["u2_diff"])

        b1 = probe_b1_cyclic_minimum_polytope(
            pairs=((18, 11),), foil_pairs=((11, 7),), max_words=200
        )
        self.assertGreater(b1["positive_3p1_cases"][0]["m_plus_count"], 0)
        self.assertIn(17, b1["foil_3m1_cases"][0]["exact_D_minus_hits_min"])

        b2 = probe_b2_2adic_positivity_and_crt_on_mplus(pairs=((18, 11),), max_words=200)
        self.assertGreater(b2["cases"][0]["block_complexity_m_plus"]["count"], 0)

        cli_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cli_path,
                "sign-asymmetric",
                "--bits",
                "8",
                "--u3-max-bits",
                "8",
                "--max-words",
                "100",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        parsed = json.loads(proc.stdout)
        self.assertIn("probe_a1", parsed)
        self.assertIn("probe_b2", parsed)

    def test_superlog_and_lattice_probes_and_cli(self) -> None:
        sl = probe_superlog_horizon_extinction(bits_list=(8,), multipliers=(1.0, 2.0, 3.0))
        self.assertEqual(sl["shells"][0]["bits"], 8)
        rows_3p1 = sl["shells"][0]["by_map"]["3x+1"]
        self.assertTrue(all(r["min_above_3p1_floor"] for r in rows_3p1))

        mb = probe_multiblock_checkpoint_decay(bits_list=(8,), k_values=(2, 3))
        self.assertEqual(len(mb["shells"][0]["by_map"]["3x+1"]), 2)

        w2 = probe_wall2_global_lattice(pairs=((18, 11),), foil_pairs=((11, 7),), max_words=200)
        foil_11_7 = w2["foil_3m1_cases"][0]
        x17_sample = [s for s in foil_11_7["samples"] if s["label"] == "cycle_x17"][0]
        self.assertEqual(x17_sample["C_mod_D"], 0)
        self.assertGreater(foil_11_7["total_small_ternary_hits"], 0)
        self.assertIsNotNone(foil_11_7["cyclic_shift_lll"])
        self.assertEqual(foil_11_7["cyclic_shift_lll"]["v1_last_coord"], 0)

        cli_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cli_path,
                "superlog-lattice",
                "--bits",
                "8",
                "--multipliers",
                "1.0",
                "2.0",
                "--k-values",
                "2",
                "--max-words",
                "100",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        parsed = json.loads(proc.stdout)
        self.assertIn("superlog_horizon", parsed)
        self.assertIn("multiblock_decay", parsed)
        self.assertIn("wall2_lattice", parsed)

    def test_wall1_disjointness_and_backward_ifs_and_cli(self) -> None:
        w1 = probe_linear_horizon_disjointness(max_bits=6, word_lengths=(8, 10), seed_bits_list=(2, 3))
        self.assertEqual(set(w1["L_max_by_map"].keys()), set(VALID_MAPS))
        self.assertGreater(len(w1["modular_disjointness"]), 0)
        w3 = probe_backward_ifs_branching(depths=(6,), targets=(5, 7))
        self.assertEqual(len(w3["paths_3x_plus_1"]), 2)

        cli_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cli_path, "wall1-probes", "--max-bits", "6", "--seam-max-words", "200", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        parsed = json.loads(proc.stdout)
        self.assertIn("probe_w1_1_disjointness", parsed)
        self.assertIn("probe_w1_3_backward_ifs", parsed)

    def test_fourier_l1_probes_and_cli(self) -> None:
        fl1 = probe_ballot_fourier_l1(word_lengths=(8, 10), box_bits_list=(2, 3))
        self.assertEqual(len(fl1["rows"]), 2)
        for row in fl1["rows"]:
            self.assertLess(row["max_abs_diff_3x_plus_minus"], 1e-9)
            self.assertGreater(row["wiener_l1"], 0.0)
            for bx in row["boxes"]:
                self.assertLess(bx["plancherel_diff_err"], 1e-6)
                self.assertAlmostEqual(
                    bx["signed_imag_diff_box"],
                    bx["hits_plus"] - bx["hits_minus"],
                    places=6,
                )

        cli_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cli_path,
                "fourier-l1",
                "--lengths",
                "8,10",
                "--box-bits",
                "2,3",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        parsed = json.loads(proc.stdout)
        self.assertIn("ballot_fourier_l1", parsed)
        self.assertEqual(len(parsed["ballot_fourier_l1"]["rows"]), 2)

    def test_dual_reciprocity_probes_and_cli(self) -> None:
        zr = probe_zero_wrap_two_prime_reciprocity(
            full_word_max_L=8,
            ballot_word_lengths=(10, 12),
            split_B_list=(2, 3),
        )
        for row in zr["full_word_zero_wrap"]:
            self.assertEqual(row["zero_wrap_violations"], 0)
        for row in zr["ballot_reciprocity_and_sandwich"]:
            self.assertEqual(row["reciprocity_violations"], 0)
            self.assertEqual(row["carry_sandwich_violations"], 0)
            self.assertEqual(row["min_pos_z"], 27)
            self.assertEqual(row["neg_cycle_hits"], [-17, -5, -1])
        for row in zr["prefix_suffix_collisions"]:
            self.assertEqual(row["mismatches"], 0)

        uc = probe_uncoupled_prefix_suffix_cushion_barrier(B_list=(2, 3), L_list=(12,))
        self.assertEqual(len(uc["rows"]), 2)

        sc = probe_subshell_capacity_and_foil_five(L_list=(10, 12), shell_B_list=(2, 3))
        for wrow in sc["word_rows"]:
            self.assertEqual(wrow["witness_bijection_mismatches"], 0)
            self.assertTrue(wrow["below_nineteen_twentieths"])
            self.assertTrue(wrow["foil_five_half_bound_ok"])
        for srow in sc["shell_rows"]:
            self.assertTrue(srow["k1_below_power_saving"])

        tc = probe_transcendental_carry_floor_and_mirror_shells(L_list=(8, 10, 12), shell_B_list=(2, 3))
        for r in tc["transcendental_floor_and_reciprocity"]:
            self.assertEqual(r["mirror_reciprocity_violations"], 0)
            self.assertEqual(r["ev_le_act_violations"], 0)
            self.assertEqual(r["carry_floor_violations"], 0)
        for f in tc["foil_minus_cycle_violations"]:
            self.assertTrue(f["violates_exponential_carry_floor"])
        for s in tc["mirror_shell_bijections"]:
            self.assertEqual(s["mirror_shell_bijection_mismatches"], 0)
        for t in tc["top_shell_b6_localisation"]:
            self.assertTrue(t["in_top_shell"])
            self.assertTrue(t["is_strict_ballot"])
            self.assertTrue(t["three_adic_band_ok"])

        gt = probe_garner_terras_and_rational_ghost_shells(max_seed=20000)
        self.assertEqual(gt["garner_terras_mismatches_plus"], 0)
        self.assertEqual(gt["chi_le_sigma_violations_plus"], 0)
        self.assertEqual(gt["sigma_le_chi_violations_minus"], 0)
        self.assertEqual(gt["low_shell32_plus_witnesses_L63"], 0)
        self.assertEqual(gt["low_shell32_minus_witnesses_L63"], [1, 5, 17])
        self.assertEqual(gt["period5_witness_violations"], 0)
        self.assertTrue(gt["s8_below_tenth"])
        self.assertEqual(gt["fixed_ghost_evacuation_violations"], 0)

        kd = probe_korec_phase_transition_and_ghost_topological_density()
        self.assertEqual(kd["bijection_mismatches"], 0)
        self.assertEqual(kd["telescoping_violations"], 0)
        self.assertEqual(kd["lower_bound_violations"], 0)
        self.assertEqual(kd["midpoint_violations"], 0)
        self.assertEqual(kd["minus_upper_violations"], 0)
        self.assertEqual(kd["even_defect_violations"], 0)
        self.assertEqual(kd["single_zero_run_violations"], 0)
        self.assertEqual(kd["covered_deciles"], 10)
        self.assertEqual(kd["linear_weight_evacuation_violations"], 0)
        self.assertTrue(kd["exact_lift_witness"]["div_ok"])
        self.assertGreater(
            kd["phase_transition_rows"][-1]["subcritical_theta_065"],
            kd["phase_transition_rows"][-1]["supercritical_theta_090"],
        )

        be = probe_ballot_exit_pinch_and_shifted_even_defect(max_L_shifted=9)
        self.assertEqual(be["anti_constant_drop_violations"], 0)
        self.assertGreater(be["max_anti_drop_exit_ratio"], 0.97)
        self.assertEqual(be["plus_sandwich_violations"], 0)
        self.assertEqual(be["minus_drop_violations"], 0)
        self.assertEqual(be["shifted_plus_violations"], 0)
        self.assertEqual(be["shifted_minus_violations"], 0)
        self.assertEqual(be["valuation_lock_violations"], 0)
        self.assertEqual(be["strict_ballot_even_bound_violations"], 0)
        self.assertEqual(be["trajectory_ratio_violations"], 0)
        self.assertEqual(be["mersenne_and_high_u_violations"], 0)

        gp = probe_glide_peak_excursion_and_backward_preimages(
            max_seed_envelope=2048,
            max_L_phase=8,
            max_L_preimage=7,
            max_y_preimage=150,
        )
        self.assertGreater(gp["alpha_exponent"], 1.36)
        self.assertEqual(gp["plus_all_time_envelope_violations"], 0)
        self.assertEqual(gp["minus_all_time_envelope_violations"], 0)
        self.assertEqual(gp["single_glide_poly_cap_violations"], 0)
        self.assertEqual(gp["superlinear_pinch_violations"], 0)
        self.assertEqual(gp["wordc_v2_lock_violations"], 0)
        self.assertEqual(gp["mod3_phase_plus_violations"], 0)
        self.assertEqual(gp["mod3_phase_minus_violations"], 0)
        self.assertEqual(gp["three_pow_trailing_ones_violations"], 0)
        self.assertTrue(gp["y26_saturation_ok"])
        self.assertEqual(gp["card_L4_y80"], 7)
        self.assertEqual(gp["mod3_desert_violations"], 0)
        self.assertEqual(gp["sub_fib_violations"], 0)
        self.assertEqual(gp["half_bit_violations"], 0)
        self.assertEqual(gp["mod9_weight_violations"], 0)

        fc = probe_three_adic_fiber_collapse_and_half_fib_basin(
            max_L_inj=12,
            max_L_fib=10,
            max_y_fib=120,
        )
        self.assertEqual(fc["plus_mod4_violations"], 0)
        self.assertEqual(fc["minus_mod4_violations"], 0)
        self.assertEqual(fc["low_weight_mod3m_collisions"], 0)
        self.assertTrue(fc["collision_witness_ok"])
        self.assertEqual(fc["wall1_fiber_violations"], 0)
        self.assertTrue(fc["fin27_superadditive_ok"])
        self.assertEqual(fc["half_fib_floor_violations"], 0)
        self.assertEqual(fc["half_fib_jump_violations"], 0)
        self.assertTrue(fc["half_fib_saturation_ok"])
        self.assertTrue(fc["half_fib_jump_witness_ok"])
        self.assertEqual(fc["bipartite_basin_violations"], 0)
        self.assertEqual(fc["minus_escape_violations"], 0)

        ue = probe_divergence_upward_exit_frequent_shell(max_B=8)
        self.assertEqual(ue["plus_top_sixth_violations"], 0)
        self.assertEqual(ue["minus_top_sixth_violations"], 0)
        self.assertEqual(ue["card_cap_violations"], 0)
        self.assertEqual(ue["mersenne_barrier_violations"], 0)
        self.assertEqual(ue["linear_21B_upward_exits"], 0)
        self.assertEqual(ue["b5_card_L2"], 6)
        self.assertTrue(ue["falsifier_L1_mod4_fired"])
        self.assertTrue(ue["falsifier_cyc17_B6_L1_fired"])
        self.assertEqual(ue["minus_cycle_high_violations"], 0)
        self.assertEqual(ue["five_divergent_shell_exits_B3_16"], 14)

        hb = probe_horizon_extension_near_critical_bohr(B_dp_list=(20, 40, 60))
        self.assertEqual(hb["shell_shift_violations"], 0)
        self.assertTrue(hb["high_weight_entropy_drop_ok"])
        self.assertEqual(hb["near_critical_continuation_violations"], 0)
        self.assertEqual(hb["bohr_rigidity_violations"], 0)
        self.assertTrue(hb["falsifier_rigidity_boundary_fired"])
        self.assertTrue(hb["bohr_beats_eta1_monotone_ok"])

        cli_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cli_path,
                "dual-reciprocity",
                "--full-max-L",
                "8",
                "--lengths",
                "10,12",
                "--split-bits",
                "2,3",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        parsed = json.loads(proc.stdout)
        self.assertIn("zero_wrap_reciprocity", parsed)
        self.assertIn("uncoupled_cushion_barrier", parsed)
        self.assertIn("subshell_capacity_and_foil_five", parsed)
        self.assertIn("transcendental_carry_and_mirror_shells", parsed)
        self.assertIn("garner_terras_and_ghost_shells", parsed)
        self.assertIn("korec_and_ghost_density", parsed)
        self.assertIn("ballot_exit_and_even_defect", parsed)
        self.assertIn("glide_peak_and_backward_preimages", parsed)
        self.assertIn("fiber_collapse_and_half_fib_basin", parsed)
        self.assertIn("upward_exit_frequent_shell", parsed)
        self.assertIn("horizon_extension_near_critical_bohr", parsed)

    def test_stepping_stones_probes_and_cli(self) -> None:
        u1 = probe_unit1_polynomial_anf_degree(full_lengths=(6, 8, 10), shell_bits=(6, 8, 10))
        self.assertTrue(u1["all_live_core_saturated"])

        u2 = probe_unit2_supercritical_subhorizon_evacuation(bits_list=(2, 3, 4))
        self.assertGreater(u2["supercritical_ghosts_tested"], 1000)
        self.assertEqual(u2["evacuation_violations"], 0)
        self.assertEqual(u2["trailing_identity_violations"], 0)
        self.assertEqual(u2["witness_head_floor_violations"], 0)
        self.assertEqual(len(u2["foil3_translated_shells"]), 3)

        u3 = probe_unit3_offset_dominance_and_growing_foils(growing_bits_list=(5, 8, 12))
        self.assertEqual(u3["shifted_identity_mismatches"], 0)
        self.assertEqual(u3["foil1b_minus_k_violations"], 0)
        self.assertEqual(u3["foil1b_plus_5k_violations"], 0)
        self.assertEqual(u3["foil1a_3x_minus_1_low_cycles_in_cone"], [5, 17])

        cli_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cli_path, "stepping-stones", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        parsed = json.loads(proc.stdout)
        self.assertIn("unit1_anf_polynomial", parsed)
        self.assertIn("unit2_supercritical_evacuation", parsed)
        self.assertIn("unit3_offset_dominance_and_foils", parsed)


class TestWall1Lab(unittest.TestCase):
    """AST, Lean #580 oracle, FoilGate, SymPy, and Wall 1 Lab integration tests."""

    def test_wall1_lab_ast_zero_loops_and_apaf_hygiene(self) -> None:
        lab_dir = os.path.join(TOOLS_DIR, "collatz_cbr", "wall1_lab")
        py_files = sorted(glob.glob(os.path.join(lab_dir, "*.py")))
        self.assertGreaterEqual(len(py_files), 6)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        for path in py_files:
            with open(path, "r", encoding="utf-8") as fh:
                src = fh.read()
            self.assertNotIn("\u2014", src, f"Em dash found in {path}")
            base = os.path.basename(path)
            self.assertIn(
                f"# APAF Bioinformatics | {base} | Approved |",
                src,
                f"Missing APAF footer in {path}",
            )
            tree = ast.parse(src, filename=path)
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, (ast.For, ast.AsyncFor, ast.While), f"Loop found in {path}")
                if isinstance(node, comp_types):
                    self.assertLessEqual(len(node.generators), 1, f"Multi-clause comprehension in {path}")
                    inner = [
                        child
                        for child in ast.walk(node)
                        if child is not node and isinstance(child, comp_types)
                    ]
                    self.assertEqual(inner, [], f"Nested comprehension in {path}")

    def test_lean580_oracle_parity(self) -> None:
        # 1. Exact wordC, zeroWordC, conservation, and legacy_cycle_sum parity.
        w_sample = ParityWord.from_bits((1, 0, 1, 1, 0, 1, 1, 0, 1))
        self.assertEqual(w_sample.word_c, cycle_sum_C(w_sample.as_tuple))
        self.assertEqual(legacy_cycle_sum(w_sample), w_sample.word_c)
        self.assertEqual(
            w_sample.word_c + (1 << w_sample.length),
            (3 ** w_sample.ones) + w_sample.zero_word_c,
        )

        # 2. Exact singleZeroRunWord trailing-ones identity from Lean #580.
        for u, r, b in ((1, 2, 3), (3, 1, 7), (4, 5, 12)):
            w_run = ParityWord.single_zero_run(u, r, b)
            self.assertEqual(w_run.ones, u + b)
            self.assertEqual(w_run.zero_word_c, (3 ** b) * (1 << u) * ((1 << r) - 1))

        # 3. Universal 3x + c shifted-defect telescoping identity across odd c.
        for c_val in (1, -1, 5, -7, -53, 35):
            sm = ShortcutMap(3, c_val)
            for x0 in (5, 19, 27, 65):
                orb = sm.orbit(x0, 14)
                cp = orb.checkpoints
                lhs = (1 << cp["L2"]) * (cp["y_L2"] + c_val)
                rhs = cp["pow3_m2"] * (x0 + c_val) + c_val * cp["zero_c_L2"]
                self.assertEqual(lhs, rhs)
                if sm.legacy_map_name is not None:
                    self.assertTrue(legacy_carry_snapshot(orb)["supported"])

        # 4. #580 singleZeroRunWord supercritical evacuation at B = 2 (S <= 40).
        bits = 2
        for u in range(1, 8):
            for r in range(1, 6):
                for b in range(1, 20 * bits - u - r + 1):
                    w = ParityWord.single_zero_run(u, r, b)
                    if (3 ** w.ones) > (1 << w.length):
                        g = Ghost(word=w, B=bits, horizon_bits=21 * bits, c=1)
                        self.assertGreaterEqual(g.z_mod_2K, 1 << (bits + 1))

        # 5. Foil 1b growing-offset exact cycles (5k under 3x-k, 19k under 3x+5k).
        for k in (13, 25):
            orb_m = ShortcutMap(3, -k).orbit(5 * k, 120)
            self.assertTrue(orb_m.in_strict_ballot)
            self.assertEqual(ShortcutMap(3, -k).step(ShortcutMap(3, -k).step(ShortcutMap(3, -k).step(5 * k))), 5 * k)
            orb_p = ShortcutMap(3, 5 * k).orbit(19 * k, 5)
            self.assertTrue(orb_p.is_periodic_cycle)
            self.assertTrue(orb_p.is_forward_minimum)

    def test_foil_gate_primitive_vs_scaled_separation(self) -> None:
        gate = FoilGate.default(bits_list=(6, 8))

        rep_scale = gate.screen(ScaleInvariantBallotHypothesis())
        self.assertEqual(rep_scale.verdict, Verdict.KILLED)
        self.assertGreater(rep_scale.scaled_summary["killed"], 0)
        self.assertGreater(rep_scale.primitive_summary["killed"], 0)

        rep_prim = gate.screen(PrimitiveOnlyHypothesis())
        self.assertEqual(rep_prim.verdict, Verdict.KILLED)
        self.assertEqual(rep_prim.scaled_summary["killed"], 0)
        self.assertGreater(rep_prim.primitive_summary["killed"], 0)
        self.assertTrue(any(k.startswith("foil1b_primitive_") for k in rep_prim.killed_by))

        rep_shell = gate.screen(TranslatedShellBlindHypothesis())
        self.assertEqual(rep_shell.verdict, Verdict.KILLED)
        self.assertTrue(all(k.startswith("foil3_") for k in rep_shell.killed_by))

        rep_sharp = gate.screen(TargetShellFixedOffsetHypothesis())
        self.assertEqual(rep_sharp.verdict, Verdict.PASSED)
        self.assertEqual(rep_sharp.killed_by, ())

    def test_dual_mode_homogeneity_numeric_and_algebra(self) -> None:
        res = HomogeneityProbe().run()
        self.assertEqual(res.verdict, Verdict.PASSED)
        by_name = {r["name"]: r for r in res.metrics["reports"]}
        self.assertEqual(by_name["shifted_linear_defect_identity"]["classification"], "homogeneous")
        self.assertEqual(by_name["offset_dominance_box_bound"]["classification"], "archimedean_non_homogeneous")
        self.assertEqual(by_name["primitive_coprime_filter"]["classification"], "multiplicative_non_homogeneous")
        self.assertFalse(by_name["archimedean_plus_primitive_guard"]["is_homogeneous"])

        concrete = shifted_defect_symbolic((2, 2, 3))
        self.assertTrue(concrete["conservation_identity_ok"])
        self.assertEqual(concrete["trailing_ones"], 3)
        self.assertGreaterEqual(concrete["v3_zeroWordC"], 3)
        self.assertEqual(concrete["v2_zeroWordC"], 2)
        self.assertEqual(shifted_defect_symbolic((2, 1, 3))["v3_zeroWordC"], 3)

        rep_deg1 = analyze_homogeneity(
            "standalone_deg1_scale_fn",
            numeric_fn=lambda x0, c_v: (3 * x0 + c_v) // 2,
            sample_count=10,
        )
        self.assertTrue(rep_deg1.is_homogeneous)

        rep_nonhom = analyze_homogeneity(
            "standalone_mixed_degree_fn",
            numeric_fn=lambda x0, c_v: x0 + c_v * c_v,
            sample_count=10,
        )
        self.assertFalse(rep_nonhom.is_homogeneous)

    @unittest.skipUnless(HAS_SYMPY, "sympy not installed in this Python environment")
    def test_sympy_symbolic_mode(self) -> None:
        res = HomogeneityProbe().run()
        self.assertEqual(res.evidence_mode, "dual_sympy_and_numeric")
        by_name = {r["name"]: r for r in res.metrics["reports"]}
        self.assertTrue(by_name["shifted_linear_defect_identity"]["symbolic_checked"])
        self.assertTrue(by_name["shifted_linear_defect_identity"]["symbolic_homogeneous"])
        self.assertFalse(by_name["offset_dominance_box_bound"]["symbolic_homogeneous"])
        param = shifted_defect_symbolic(None)
        self.assertIn("zeroWordC_sympy", param["sympy"])

    def test_determinant_rank_ghost_scan_and_lab_cli(self) -> None:
        det_res = DeterminantRankProbe().run(DeterminantRankConfig(bits_list=(6,), max_degree=3, seed=7))
        self.assertIn(det_res.verdict, (Verdict.PASSED, Verdict.KILLED))
        skel = det_res.to_dead_end_skeleton("DE-9999")
        self.assertIn("DE-9999", skel)
        self.assertNotIn("\u2014", skel)

        # Exhaustive k=1 scan at B=2 must return PASSED (consistent with #580).
        gh_exh = GhostScanProbe().run(
            GhostScanConfig(bits_list=(2,), k_runs_list=(1,), exhaustive_cap=50000, sample_size=0)
        )
        self.assertEqual(gh_exh.verdict, Verdict.PASSED)
        self.assertEqual(gh_exh.evidence_mode, "exhaustive")
        self.assertEqual(gh_exh.metrics["total_target_box_hits"], 0)

        # Sampled scan with zero hits must report INCONCLUSIVE (strict verdict rule).
        gh_samp = GhostScanProbe().run(
            GhostScanConfig(
                bits_list=(4,),
                k_runs_list=(2,),
                exhaustive_cap=50,
                sample_size=25,
                strict_ballot_only=True,
                seed=11,
            )
        )
        if gh_samp.metrics["total_target_box_hits"] == 0:
            self.assertEqual(gh_samp.verdict, Verdict.INCONCLUSIVE)

        cli_path = os.path.join(TOOLS_DIR, "cbr.py")
        for subcmd in (
            ["lab", "symbolic", "--json"],
            ["lab", "foil-screen", "--bits", "6", "--json"],
            ["lab", "det-rank", "--bits", "6", "--max-degree", "3", "--json"],
            ["lab", "ghost-scan", "--bits", "2", "--k-runs", "1", "--exhaustive-cap", "50000", "--json"],
            ["lab", "multi-cut", "--bits", "2,3", "--k-max", "3", "--samples", "200", "--json"],
            ["lab", "det-val", "--bits", "6,8", "--json"],
            ["lab", "quiet-slabs", "--bits", "20,40", "--json"],
        ):
            proc = subprocess.run(
                [sys.executable, cli_path] + subcmd,
                check=True,
                capture_output=True,
                text=True,
            )
            self.assertIsInstance(json.loads(proc.stdout), dict)

    def test_lean582_multi_cut_oracle_and_track_bc_probes(self) -> None:
        # Lean #582 oracle 1: universal zeroWordC tail-split at every prefix cut S_j <= S.
        word_k2 = ParityWord.from_runs((2, 1, 2, 2, 3), start_bit=1)
        s_full = word_k2.length
        m_full = word_k2.ones
        for s_j in (2, 3, 5, 7, s_full):
            pref = word_k2.prefix(s_j)
            diff = word_k2.zero_word_c - (3 ** (m_full - pref.ones)) * pref.zero_word_c
            self.assertGreaterEqual(diff, 0)
            self.assertEqual(diff % (1 << s_j), 0)

        # Lean #582 oracle 2: verify_multi_cut_divisibility on doubleZeroRunWord ghosts & odd-c orbits.
        cuts = one_run_cut_endpoints(word_k2)
        self.assertEqual(len(cuts), 3)
        ghost_k2 = Ghost(word=word_k2, B=4, horizon_bits=84, c=1)
        ok_ghost, cut_recs = verify_multi_cut_divisibility(word_k2, ghost_k2.z_mod_2K, c_val=1)
        self.assertTrue(ok_ghost)
        self.assertEqual(len(cut_recs), 3)
        self.assertFalse(ghost_k2.in_target_box)

        for c_val in (1, -1, 5, -7):
            orb = ShortcutMap(3, c_val).orbit(27, 14)
            ok_orb, _ = verify_multi_cut_divisibility(orb.word, 27, c_val=c_val)
            self.assertTrue(ok_orb)

        # Lean #582 oracle 3 & 4: exhaustive k=2 doubleZeroRunWord evacuation at B=4 & 4-cut ceiling.
        mc_res = MultiCutTowerProbe().run(
            MultiCutTowerConfig(bits_list=(2, 3, 4), k_max=4, saturation_samples=200, seed=42)
        )
        self.assertEqual(mc_res.verdict, Verdict.PASSED)
        self.assertEqual(mc_res.metrics["real_orbit_cut_violations"], 0)
        self.assertEqual(mc_res.metrics["shifted_orbit_cut_violations"], 0)
        self.assertEqual(mc_res.metrics["k2_tower_violations"], 0)
        self.assertEqual(mc_res.metrics["k2_box_hits"], 0)
        self.assertEqual(mc_res.metrics["sat_tower_violations"], 0)
        self.assertEqual(mc_res.metrics["foil_gate_verdict"], "PASSED")

        ceilings_b6 = theoretical_cut_ceilings(6, k_stages=4)
        self.assertEqual(len(ceilings_b6), 4)
        self.assertLess(ceilings_b6[0], 20.0 * 6.0)

        # Track B (DE-0204): matched congruence-ball determinant valuation ratio fails asymptotic separation.
        dv_res = TwoAdicDeterminantValuationProbe().run(
            DeterminantValuationConfig(bits_list=(6, 8), max_points=10, degree=2, mod_ball_bits=4, seed=42)
        )
        self.assertEqual(dv_res.verdict, Verdict.KILLED)
        self.assertIn("val_3x+1=", dv_res.metrics["kill_reason"])

        # Track C (DE-0205): quiet-slab cohomology/cofactor heights scale cleanly with eq_violations == 0.
        qs_res = QuietSlabCofactorProbe().run(
            QuietSlabConfig(bits_list=(20, 40), global_xi_cap=64, seed=42)
        )
        self.assertEqual(qs_res.verdict, Verdict.KILLED)
        self.assertEqual(qs_res.metrics["eq_violations"], 0)
        self.assertTrue(qs_res.metrics["tracks_linear_k"])

    def test_lean583_new_avenues_oracle_and_cli(self) -> None:
        # Avenue 1: 2-block 3-adic carry-free convolution & Bohr L^2 probe.
        bohr_res = BohrL2SieveProbe().run(
            BohrL2SieveConfig(bits_list=(20, 40), conv_bits_list=(10,), xi_scan_cap=64, seed=42)
        )
        self.assertEqual(bohr_res.verdict, Verdict.PASSED)
        self.assertEqual(bohr_res.metrics["alg_violations"], 0)
        self.assertTrue(bohr_res.metrics["part_b_all_cs_beat"])
        conv = two_block_three_adic_convolution_check(10, 2, a_mult=3, seed=42)
        self.assertEqual(conv["alg_violations"], 0)
        self.assertTrue(conv["cs_beats_2_1plus_tau_k"])

        # Avenue 2 (DE-0206): upward-exit inter-shell chaining obeys mod-4 lock & zero Wu exits, killed by 3x-1 overlap.
        up_res = UpwardChainProbe().run(
            UpwardChainConfig(bits_list=(6, 8, 10), horizon_mults=(2,), seed=42)
        )
        self.assertEqual(up_res.verdict, Verdict.KILLED)
        self.assertEqual(up_res.metrics["mod4_lock_violations"], 0)
        self.assertEqual(up_res.metrics["wu_21B_upward_exits_B_le_12"], 0)

        # Avenue 3 (#583): odd-quotient run-pair recurrence, 3-adic lock, step ceiling, & census exclusion.
        orb = Orbit(ShortcutMap(3, 1), 27, 20)
        chain = extract_odd_quotient_chain(orb)
        self.assertEqual(len(chain), 6)
        rec = verify_odd_quotient_recurrence(orb)
        self.assertEqual(rec["recurrence_violations"], 0)
        self.assertEqual(rec["lte_v3_violations"], 0)
        qc_res = QuotientChainProbe().run(
            QuotientChainConfig(census_bits_list=(2, 3, 4, 5, 6), drift_bits=8, seed=42)
        )
        self.assertEqual(qc_res.verdict, Verdict.PASSED)
        self.assertEqual(qc_res.metrics["recurrence_violations"], 0)
        self.assertEqual(qc_res.metrics["lte_v3_violations"], 0)
        self.assertEqual(qc_res.metrics["segment_bound_violations"], 0)
        self.assertEqual(qc_res.metrics["exhaustive_census_hits"], 0)
        self.assertEqual(qc_res.metrics["foil_gate_verdict"], "PASSED")
        self.assertEqual(FoilGate.default().screen(QuotientChainHypothesis()).verdict, "PASSED")

        # Avenue 4 (DE-0207): base-3/2 digit round-trip holds while digit statistics overlap controls.
        digs = to_base32_digits(27)
        self.assertEqual(from_base32_digits(digs), 27)
        b32_res = Base32NumerationProbe().run(Base32Config(bits_list=(8, 10), seed=42))
        self.assertEqual(b32_res.verdict, Verdict.KILLED)
        self.assertEqual(b32_res.metrics["algebraic_law_violations"], 0)

        # CLI --json integration checks for all four lab subcommands.
        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        cli_cases = (
            (["lab", "bohr-l2", "--bits", "20,40", "--conv-bits", "10", "--json"], "PASSED"),
            (["lab", "upward-chain", "--bits", "6,8,10", "--json"], "KILLED"),
            (["lab", "quotient-chain", "--bits", "2,3,4,5,6", "--drift-bits", "8", "--json"], "PASSED"),
            (["lab", "base32", "--bits", "8,10", "--json"], "KILLED"),
        )
        for args, expected_verdict in cli_cases:
            proc = subprocess.run(
                [sys.executable, cbr_path, *args],
                check=True,
                capture_output=True,
                text=True,
            )
            payload = json.loads(proc.stdout)
            self.assertEqual(payload["verdict"], expected_verdict)

    def test_lean584_three_block_bohr_and_linear_zero_run_oracle(self) -> None:
        # 1. DE-0208 algebraic 100 <-> 001 equal-weight merge & unconstrained vs strict-ballot fibre audit.
        fib = block1_fiber_factor_audit((6, 8, 10, 12, 14))
        self.assertTrue(fib["merge_100_001_witness_ok"])
        self.assertEqual(fib["merge_gap_exact"], 81)
        self.assertTrue(fib["unconstrained_blowup_detected"])
        self.assertTrue(fib["strict_ballot_unit_fiber_up_to_B1_10"])

        # 2. 3-block carry-free 3-adic convolution, zero-wrap k < B2 buffer, & h != 0 shift checks.
        blk3 = three_block_hybrid_bohr_check(24, 7, 9, 6, a_mult=3)
        self.assertEqual(blk3["alg_violations"], 0)
        self.assertEqual(blk3["zero_wrap_violations"], 0)
        self.assertTrue(blk3["zero_wrap_cond_holds"])
        self.assertTrue(blk3["h0_beats_tau_crit"])
        self.assertTrue(blk3["weighted_lift_beats_tau_crit"])

        probe3 = ThreeBlockHybridBohrProbe().run(
            ThreeBlockHybridBohrConfig(
                configs=((18, 5, 7, 4), (21, 6, 8, 5), (24, 7, 9, 6)),
                fiber_bits=(6, 8, 10, 12, 14),
                seed=42,
            )
        )
        self.assertEqual(probe3.verdict, Verdict.PASSED)
        self.assertEqual(probe3.metrics["alg_violations"], 0)
        self.assertEqual(probe3.metrics["zero_wrap_violations"], 0)
        self.assertEqual(probe3.metrics["qr_injectivity_violations"], 0)
        self.assertEqual(probe3.metrics["collinearity_violations"], 0)

        # 3. Universal forall-k geometric horizon ceiling & exponential-horizon Omega(B) zero-run floor.
        self.assertLess(universal_k_horizon_ceiling(6, 4), 21.0 * 6.0)
        self.assertGreater(exponential_horizon_linear_k_floor(400), 20)
        self.assertGreater(exponential_horizon_linear_k_floor(800), exponential_horizon_linear_k_floor(400))
        k_audit = verify_universal_k_altitude_ceiling((6, 8, 10))
        self.assertEqual(k_audit["altitude_violations"], 0)
        self.assertEqual(k_audit["horizon_violations"], 0)
        self.assertTrue(k_audit["k4_below_21B_all_B_ge_6"])

        # 4. CLI --json round-trips for bohr-3block and bohr-l2 --unbounded-xi.
        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        cli_cases = (
            (["lab", "bohr-3block", "--max-bits", "24", "--json"], "PASSED"),
            (["lab", "bohr-l2", "--bits", "20,28", "--conv-bits", "10", "--unbounded-xi", "--json"], "PASSED"),
        )
        for args, expected_verdict in cli_cases:
            proc = subprocess.run(
                [sys.executable, cbr_path, *args],
                check=True,
                capture_output=True,
                text=True,
            )
            payload = json.loads(proc.stdout)
            self.assertEqual(payload["verdict"], expected_verdict)

    def test_lean585_ballot_swap_trapezoid_and_supermartingale_oracle(self) -> None:
        # 1. Even-step ballot swap-hypercube inclusion, zero boundary pinning, & 5x+1 foil separation.
        swap_res = even_step_ballot_swap_audit((3, 4, 5, 6), (4, 6, 8))
        self.assertEqual(swap_res["incl_viols"], 0)
        self.assertEqual(swap_res["pin_viols"], 0)
        self.assertEqual(swap_res["fac_viols"], 0)
        self.assertTrue(swap_res["foil2_separated"])

        # 2. Discrete two-window trapezoid covering, periodic cap <= 2, & O(|h|^-2) DFT formula.
        trap_res = discrete_trapezoid_transfer_audit((5, 6))
        self.assertTrue(trap_res["cov_ok"])
        self.assertTrue(trap_res["dft_ok"])
        self.assertTrue(trap_res["decay_ok"])
        for row in trap_res["rows"]:
            self.assertGreaterEqual(row["min_cov"], 1.0 - 1e-12)
            self.assertLessEqual(row["max_per_cov"], 2.0 + 1e-12)
            self.assertLess(row["dft_max_err"], 1e-10)
            self.assertLess(row["max_h2_const"], 1.5)

        # 3. Conditioned ballot bridge interior swap-probability floor & monotone DP decay.
        br_res = conditioned_ballot_bridge_audit((10, 20, 30), k_ext=4, xi_cap=19)
        self.assertTrue(br_res["p1_floor_ok"])
        self.assertTrue(br_res["monotone_decay_ok"])
        ubs = [float(r["max_ub_ballot"]) for r in br_res["rows"]]
        louds = [int(r["min_loud_ballot"]) for r in br_res["rows"]]
        self.assertGreater(ubs[0], ubs[-1])
        self.assertGreater(louds[-1], louds[0])

        # 4. #584-upgraded collinearity multiplicity bounds & DE-0210 linear-k window scatter.
        col_res = collinearity_bad_freq_multiplicity_probe((20, 24, 30))
        self.assertEqual(col_res["collinearity_mult_violations"], 0)

        # 5. BallotSwapTrapezoidProbe + CLI --json round-trip.
        probe5 = BallotSwapTrapezoidProbe().run(
            BallotSwapTrapezoidConfig(
                p_swap_list=(3, 4, 5),
                k_sep_list=(4, 6),
                m_trap_list=(5, 6),
                p_bridge_list=(10, 20, 30),
                collinearity_bits=(20, 24),
                seed=42,
            )
        )
        self.assertEqual(probe5.verdict, Verdict.PASSED)
        self.assertEqual(probe5.metrics["incl_viols"], 0)
        self.assertEqual(probe5.metrics["pin_viols"], 0)
        self.assertEqual(probe5.metrics["fac_viols"], 0)
        self.assertEqual(probe5.metrics["collinearity_mult_violations"], 0)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "ballot-trapezoid", "--max-p", "30", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_lean590_transducer_twin_gap_k_oracle(self) -> None:
        tr = transducer_2d_and_endpoint_zv_audit(b_list=(36, 48, 60))
        self.assertEqual(tr["exact_2d_viols"], 0)
        self.assertEqual(tr["zh_prop_viols"], 0)
        self.assertEqual(tr["bad2_zv_equiv_viols"], 0)
        self.assertEqual(tr["endpoint_zv_viols"], 0)
        self.assertGreater(tr["zh_checked_total"], 300)

        tw = pythagorean_twin_and_cross_regime_collinearity_audit(bk_list=((36, 6), (48, 8), (60, 10)), c_shell=24)
        self.assertEqual(tw["pyth_even_viols"], 0)
        self.assertEqual(tw["pyth_odd_viols"], 0)
        self.assertEqual(tw["twin_bound_viols"], 0)
        self.assertEqual(tw["cross_collin_viols"], 0)
        self.assertTrue(tw["g_half_monotone_decay"])
        self.assertTrue(tw["g_odd_monotone_decay"])
        self.assertGreater(tw["total_mixed_r2_r3"], 20)

        gp = gap_g_k_persistence_and_small_j_divisibility_audit(bk_list=((48, 8), (60, 10)), c_gap2=194)
        self.assertEqual(gp["gap2_viols"], 0)
        self.assertEqual(gp["k0_div_viols"], 0)
        self.assertGreater(gp["gap2_checked_total"], 30)
        self.assertGreater(gp["k0_div_checked_total"], 30)

        jn = jensen_parseval_diagonal_barrier_audit(b_list=(36, 48, 60))
        self.assertEqual(jn["diag_lb_viols"], 0)
        self.assertTrue(jn["l2_monotone_decay"])
        self.assertTrue(jn["jensen_plateau_barrier_hit"])
        self.assertTrue(jn["foil2_separated"])
        self.assertAlmostEqual(jn["k_jensen_ratio"], 0.191217, places=5)

        res = TransducerTwinGapKProbe().run(TransducerTwinGapKConfig(max_bits=60))
        self.assertEqual(res.verdict, Verdict.PASSED)
        self.assertEqual(res.evidence_mode, "transducer_twin_gap_k_cleared_jensen_diagonal_barrier")
        self.assertTrue(res.metrics["foil2_separated"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "twin-transducer", "--max-bits", "60", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_lean586_carry_quotient_unwrap_and_effective_two_log_oracle(self) -> None:
        """Verify carry-quotient unwrapping, ballot monotonicity, and two-log iteration against Lean #586."""
        mono = prefix_injection_and_ballot_monotonicity_audit(p_inj=(3, 4, 5), p_mono=(15,))
        self.assertEqual(mono["inj_viols"], 0)
        self.assertEqual(mono["mono_viols"], 0)
        self.assertTrue(mono["tube_p1_floor_ok"])

        tlog = effective_two_log_iteration_audit()
        self.assertEqual(tlog["iter_viols"], 0)
        self.assertTrue(tlog["monotone_growth"])

        unwrap = carry_quotient_unwrap_and_reciprocal_audit(
            bk_pairs=((24, 4), (36, 6)),
            sample_paths=4,
        )
        self.assertEqual(unwrap["wrap_id_viols"], 0)
        self.assertEqual(unwrap["inj_viols"], 0)
        self.assertEqual(unwrap["coll_bound_viols"], 0)
        self.assertEqual(unwrap["tail_viols"], 0)
        self.assertEqual(unwrap["step_cong_viols"], 0)
        self.assertLess(unwrap["parseval_max_err"], 1e-12)

        sniper = linear_k_unwrapped_sniper_probe(
            bk_pairs=((24, 4), (36, 6)),
            xi_cap=8,
            k_sep=(6, 8),
        )
        self.assertTrue(sniper["worst_e_decay_ok"])
        self.assertTrue(sniper["foil2_separated"])
        self.assertTrue(sniper["single_r_quiet_slab_barrier_hit"])

        probe = CarryQuotientUnwrapProbe().run(CarryQuotientUnwrapConfig(max_bits=36))
        self.assertEqual(probe.verdict, Verdict.PASSED)
        self.assertEqual(
            probe.evidence_mode,
            "unwrapped_reduction_cleared_single_r_quiet_slab_barrier",
        )

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "carry-unwrap", "--max-bits", "36", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_lean590_transducer_twin_gap_k_oracle(self) -> None:
        tr = transducer_2d_and_endpoint_zv_audit(b_list=(36, 48, 60))
        self.assertEqual(tr["exact_2d_viols"], 0)
        self.assertEqual(tr["zh_prop_viols"], 0)
        self.assertEqual(tr["bad2_zv_equiv_viols"], 0)
        self.assertEqual(tr["endpoint_zv_viols"], 0)
        self.assertGreater(tr["zh_checked_total"], 300)

        tw = pythagorean_twin_and_cross_regime_collinearity_audit(bk_list=((36, 6), (48, 8), (60, 10)), c_shell=24)
        self.assertEqual(tw["pyth_even_viols"], 0)
        self.assertEqual(tw["pyth_odd_viols"], 0)
        self.assertEqual(tw["twin_bound_viols"], 0)
        self.assertEqual(tw["cross_collin_viols"], 0)
        self.assertTrue(tw["g_half_monotone_decay"])
        self.assertTrue(tw["g_odd_monotone_decay"])
        self.assertGreater(tw["total_mixed_r2_r3"], 20)

        gp = gap_g_k_persistence_and_small_j_divisibility_audit(bk_list=((48, 8), (60, 10)), c_gap2=194)
        self.assertEqual(gp["gap2_viols"], 0)
        self.assertEqual(gp["k0_div_viols"], 0)
        self.assertGreater(gp["gap2_checked_total"], 30)
        self.assertGreater(gp["k0_div_checked_total"], 30)

        jn = jensen_parseval_diagonal_barrier_audit(b_list=(36, 48, 60))
        self.assertEqual(jn["diag_lb_viols"], 0)
        self.assertTrue(jn["l2_monotone_decay"])
        self.assertTrue(jn["jensen_plateau_barrier_hit"])
        self.assertTrue(jn["foil2_separated"])
        self.assertAlmostEqual(jn["k_jensen_ratio"], 0.191217, places=5)

        res = TransducerTwinGapKProbe().run(TransducerTwinGapKConfig(max_bits=60))
        self.assertEqual(res.verdict, Verdict.PASSED)
        self.assertEqual(res.evidence_mode, "transducer_twin_gap_k_cleared_jensen_diagonal_barrier")
        self.assertTrue(res.metrics["foil2_separated"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "twin-transducer", "--max-bits", "60", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_lean587_farey_vertex_loud_and_log_concavity_oracle(self) -> None:
        """Verify Farey-lifting quiet slabs, ballot log-concavity, and vertex-loud supermartingale against Lean #587."""
        bez = bezout_farey_subset_audit()
        self.assertEqual(bez["subsets_checked"], 255)
        self.assertLessEqual(bez["max_l1_bezout_norm"], 5)
        self.assertLessEqual(bez["worst_prod"], 40)
        self.assertEqual(bez["c_universal"], 1067)

        qslab = universal_farey_quiet_slab_audit(
            bk_h_list=((36, 6, 4),),
            c_thresh=1067,
        )
        self.assertEqual(qslab["fact_viols"], 0)
        self.assertEqual(qslab["step_viols"], 0)
        self.assertEqual(qslab["u_bound_viols"], 0)
        self.assertEqual(qslab["u_bound_tight_viols"], 0)
        self.assertEqual(qslab["div_viols"], 0)
        self.assertEqual(qslab["nonzero_viols"], 0)
        self.assertEqual(qslab["uf_viols"], 0)
        self.assertGreater(qslab["total_edges_checked"], 0)

        lc = ballot_log_concavity_and_corridor_audit(b_list=(40, 80))
        self.assertEqual(lc["lc_viols"], 0)
        self.assertEqual(lc["support_viols"], 0)
        self.assertEqual(lc["mode_p1_viols"], 0)
        self.assertGreater(lc["min_p1_G_global"], 0.35)

        vl = vertex_loud_supermartingale_and_linear_k_probe(
            bk_wrap=((48, 6, 2),),
            bk_lin=((36, 6), (48, 8)),
            c_wrap=26,
            k_sep=(6, 8),
        )
        self.assertEqual(vl["supermart_viols"], 0)
        self.assertEqual(vl["uncond_viols"], 0)
        self.assertTrue(vl["foil2_separated"])
        self.assertTrue(vl["linear_k_single_slab_barrier_hit"])

        probe = FareyVertexLoudProbe().run(FareyVertexLoudConfig(max_bits=36))
        self.assertEqual(probe.verdict, Verdict.PASSED)
        self.assertEqual(
            probe.evidence_mode,
            "farey_vertex_loud_cleared_linear_k_single_slab_barrier",
        )

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "farey-loud", "--max-bits", "36", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_lean590_transducer_twin_gap_k_oracle(self) -> None:
        tr = transducer_2d_and_endpoint_zv_audit(b_list=(36, 48, 60))
        self.assertEqual(tr["exact_2d_viols"], 0)
        self.assertEqual(tr["zh_prop_viols"], 0)
        self.assertEqual(tr["bad2_zv_equiv_viols"], 0)
        self.assertEqual(tr["endpoint_zv_viols"], 0)
        self.assertGreater(tr["zh_checked_total"], 300)

        tw = pythagorean_twin_and_cross_regime_collinearity_audit(bk_list=((36, 6), (48, 8), (60, 10)), c_shell=24)
        self.assertEqual(tw["pyth_even_viols"], 0)
        self.assertEqual(tw["pyth_odd_viols"], 0)
        self.assertEqual(tw["twin_bound_viols"], 0)
        self.assertEqual(tw["cross_collin_viols"], 0)
        self.assertTrue(tw["g_half_monotone_decay"])
        self.assertTrue(tw["g_odd_monotone_decay"])
        self.assertGreater(tw["total_mixed_r2_r3"], 20)

        gp = gap_g_k_persistence_and_small_j_divisibility_audit(bk_list=((48, 8), (60, 10)), c_gap2=194)
        self.assertEqual(gp["gap2_viols"], 0)
        self.assertEqual(gp["k0_div_viols"], 0)
        self.assertGreater(gp["gap2_checked_total"], 30)
        self.assertGreater(gp["k0_div_checked_total"], 30)

        jn = jensen_parseval_diagonal_barrier_audit(b_list=(36, 48, 60))
        self.assertEqual(jn["diag_lb_viols"], 0)
        self.assertTrue(jn["l2_monotone_decay"])
        self.assertTrue(jn["jensen_plateau_barrier_hit"])
        self.assertTrue(jn["foil2_separated"])
        self.assertAlmostEqual(jn["k_jensen_ratio"], 0.191217, places=5)

        res = TransducerTwinGapKProbe().run(TransducerTwinGapKConfig(max_bits=60))
        self.assertEqual(res.verdict, Verdict.PASSED)
        self.assertEqual(res.evidence_mode, "transducer_twin_gap_k_cleared_jensen_diagonal_barrier")
        self.assertTrue(res.metrics["foil2_separated"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "twin-transducer", "--max-bits", "60", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_lean588_vertical_base3_two_step_and_corridor_oracle(self) -> None:
        vert = vertical_recurrence_and_two_adic_window_audit(b_list=(24,))
        self.assertEqual(vert["v_viols"], 0)
        self.assertEqual(vert["win_viols"], 0)

        zblk = base3_zero_block_expansion_audit(b_list=(40,))
        self.assertEqual(zblk["mod_viols"], 0)
        self.assertEqual(zblk["step_viols"], 0)
        self.assertEqual(zblk["cong_viols"], 0)
        self.assertTrue(zblk["stewart_linear_zv_barrier_hit"])

        step2 = two_step_vertical_supermartingale_audit(bk_list=((36, 6),))
        self.assertEqual(step2["dich_viols"], 0)
        self.assertEqual(step2["sup2_viols"], 0)
        self.assertGreaterEqual(step2["min_R2_global"], 5)
        self.assertTrue(step2["small_gamma_shell_barrier_hit"])
        self.assertTrue(step2["foil2_separated"])

        lc = log_concave_left_mode_and_corridor_escape_audit(b_list=(40,))
        self.assertEqual(lc["kroot_viols"], 0)
        self.assertEqual(lc["cycle_viols"], 0)
        self.assertGreaterEqual(lc["min_p1_G_log_global"], 0.35)
        self.assertLessEqual(lc["max_d2_d1_G_log_global"], 1.5)

        res = VerticalBase3CorridorProbe().run(VerticalBase3CorridorConfig(max_bits=36))
        self.assertEqual(res.verdict, Verdict.PASSED)
        self.assertEqual(res.evidence_mode, "vertical_base3_cleared_stewart_and_small_gamma_barrier")
        self.assertTrue(res.metrics["foil2_separated"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "vertical-base3", "--max-bits", "36", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_lean590_transducer_twin_gap_k_oracle(self) -> None:
        tr = transducer_2d_and_endpoint_zv_audit(b_list=(36, 48, 60))
        self.assertEqual(tr["exact_2d_viols"], 0)
        self.assertEqual(tr["zh_prop_viols"], 0)
        self.assertEqual(tr["bad2_zv_equiv_viols"], 0)
        self.assertEqual(tr["endpoint_zv_viols"], 0)
        self.assertGreater(tr["zh_checked_total"], 300)

        tw = pythagorean_twin_and_cross_regime_collinearity_audit(bk_list=((36, 6), (48, 8), (60, 10)), c_shell=24)
        self.assertEqual(tw["pyth_even_viols"], 0)
        self.assertEqual(tw["pyth_odd_viols"], 0)
        self.assertEqual(tw["twin_bound_viols"], 0)
        self.assertEqual(tw["cross_collin_viols"], 0)
        self.assertTrue(tw["g_half_monotone_decay"])
        self.assertTrue(tw["g_odd_monotone_decay"])
        self.assertGreater(tw["total_mixed_r2_r3"], 20)

        gp = gap_g_k_persistence_and_small_j_divisibility_audit(bk_list=((48, 8), (60, 10)), c_gap2=194)
        self.assertEqual(gp["gap2_viols"], 0)
        self.assertEqual(gp["k0_div_viols"], 0)
        self.assertGreater(gp["gap2_checked_total"], 30)
        self.assertGreater(gp["k0_div_checked_total"], 30)

        jn = jensen_parseval_diagonal_barrier_audit(b_list=(36, 48, 60))
        self.assertEqual(jn["diag_lb_viols"], 0)
        self.assertTrue(jn["l2_monotone_decay"])
        self.assertTrue(jn["jensen_plateau_barrier_hit"])
        self.assertTrue(jn["foil2_separated"])
        self.assertAlmostEqual(jn["k_jensen_ratio"], 0.191217, places=5)

        res = TransducerTwinGapKProbe().run(TransducerTwinGapKConfig(max_bits=60))
        self.assertEqual(res.verdict, Verdict.PASSED)
        self.assertEqual(res.evidence_mode, "transducer_twin_gap_k_cleared_jensen_diagonal_barrier")
        self.assertTrue(res.metrics["foil2_separated"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "twin-transducer", "--max-bits", "60", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_lean589_three_regime_k_invariant_and_lattice_oracle(self) -> None:
        nh = exact_four_pow_zv_and_near_half_audit(b_list=(36, 48), c_shell=24)
        self.assertEqual(nh["zv4_viols"], 0)
        self.assertEqual(nh["r2_par_viols"], 0)
        self.assertEqual(nh["cov_viols"], 0)
        self.assertEqual(nh["r2_dich_viols"], 0)
        self.assertEqual(nh["half_exact_viols"], 0)
        self.assertEqual(nh["r2_tilde_k_viols"], 0)
        self.assertTrue(nh["cantor_two_thirds_barrier_hit"])

        ki = small_gamma_k_invariant_and_trap_escape_audit(bk_list=((36, 6), (48, 8)), c_shell=24)
        self.assertEqual(ki["int_viols"], 0)
        self.assertEqual(ki["size_viols"], 0)
        self.assertEqual(ki["step4_viols"], 0)
        self.assertEqual(ki["trap_escape_viols"], 0)
        self.assertEqual(ki["xi1_tv1_viols"], 0)

        lat = regime3_lattice_collinearity_audit(bk_list=((36, 6), (48, 8)), c_shell=24)
        self.assertEqual(lat["collin_viols"], 0)
        self.assertGreater(lat["total_long_pairs"], 100)
        self.assertTrue(lat["ridout_short_generator_barrier_hit"])

        l2 = three_regime_l2_energy_and_supermartingale_audit(bk_list=((36, 6), (48, 8)), c_shell=24)
        self.assertEqual(l2["sup_r1_viols"], 0)
        self.assertEqual(l2["sup_r2_viols"], 0)
        self.assertTrue(l2["l2_monotone_decay"])
        self.assertTrue(l2["foil2_separated"])

        res = ThreeRegimeKInvariantProbe().run(ThreeRegimeKInvariantConfig(max_bits=48))
        self.assertEqual(res.verdict, Verdict.PASSED)
        self.assertEqual(res.evidence_mode, "three_regime_100pct_cleared_cantor_and_ridout_barrier")
        self.assertTrue(res.metrics["foil2_separated"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "three-regime", "--max-bits", "48", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_lean590_transducer_twin_gap_k_oracle(self) -> None:
        tr = transducer_2d_and_endpoint_zv_audit(b_list=(36, 48, 60))
        self.assertEqual(tr["exact_2d_viols"], 0)
        self.assertEqual(tr["zh_prop_viols"], 0)
        self.assertEqual(tr["bad2_zv_equiv_viols"], 0)
        self.assertEqual(tr["endpoint_zv_viols"], 0)
        self.assertGreater(tr["zh_checked_total"], 300)

        tw = pythagorean_twin_and_cross_regime_collinearity_audit(bk_list=((36, 6), (48, 8), (60, 10)), c_shell=24)
        self.assertEqual(tw["pyth_even_viols"], 0)
        self.assertEqual(tw["pyth_odd_viols"], 0)
        self.assertEqual(tw["twin_bound_viols"], 0)
        self.assertEqual(tw["cross_collin_viols"], 0)
        self.assertTrue(tw["g_half_monotone_decay"])
        self.assertTrue(tw["g_odd_monotone_decay"])
        self.assertGreater(tw["total_mixed_r2_r3"], 20)

        gp = gap_g_k_persistence_and_small_j_divisibility_audit(bk_list=((48, 8), (60, 10)), c_gap2=194)
        self.assertEqual(gp["gap2_viols"], 0)
        self.assertEqual(gp["k0_div_viols"], 0)
        self.assertGreater(gp["gap2_checked_total"], 30)
        self.assertGreater(gp["k0_div_checked_total"], 30)

        jn = jensen_parseval_diagonal_barrier_audit(b_list=(36, 48, 60))
        self.assertEqual(jn["diag_lb_viols"], 0)
        self.assertTrue(jn["l2_monotone_decay"])
        self.assertTrue(jn["jensen_plateau_barrier_hit"])
        self.assertTrue(jn["foil2_separated"])
        self.assertAlmostEqual(jn["k_jensen_ratio"], 0.191217, places=5)

        res = TransducerTwinGapKProbe().run(TransducerTwinGapKConfig(max_bits=60))
        self.assertEqual(res.verdict, Verdict.PASSED)
        self.assertEqual(res.evidence_mode, "transducer_twin_gap_k_cleared_jensen_diagonal_barrier")
        self.assertTrue(res.metrics["foil2_separated"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "twin-transducer", "--max-bits", "60", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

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

    def test_grid2d_shared_model_and_no_private_peer_imports(self) -> None:
        # 1. Verify SwapGrid2D and CarryDigitTransducer structural invariants.
        grid = SwapGrid2D.build(36, 6, need_win=True)
        self.assertEqual(grid.b_len, 36)
        self.assertEqual(grid.p_pairs, 18)
        self.assertEqual(len(grid.w_win), grid.p_pairs * grid.m_ones)
        trans = grid.transducer
        for s_idx in range(grid.p_pairs - 1):
            for j_val in range(grid.m_ones - 2):
                self.assertTrue(trans.step_holds(s_idx, j_val))
                self.assertTrue(trans.v2_trichotomy_holds(s_idx + 1, j_val))
                if trans.in_z_4(s_idx + 1, j_val):
                    self.assertTrue(trans.in_z_v(s_idx, j_val))
                    self.assertEqual(grid.qh[(s_idx, j_val)], 0)

        # 2. Verify BallotSkeleton (ballot-constrained vs unballoted), FrequencyRegime, BohrSlabAnalyzer, and tilted DP.
        sk_ballot = BallotSkeleton.build(6, 8, ballot_constrained=True)
        sk_unballot = BallotSkeleton.build(6, 8, ballot_constrained=False)
        self.assertGreater(sk_unballot.total_weight, sk_ballot.total_weight)
        self.assertTrue(sk_ballot.has_state(0, 0))
        self.assertIn(0, sk_ballot.active_j(0))
        self.assertEqual(sk_ballot.active_j(1), (2, 3, 4, 5, 6, 7, 8))
        self.assertIn(0, sk_unballot.active_j(1))

        reg_counts = {1: 0, 2: 0, 3: 0}
        for r_val in range(1, grid.mod_2k):
            fr = grid.classify_frequency(r_val, 24)
            self.assertEqual(fr.as_tuple()[0], fr.regime)
            reg_counts[fr.regime] += 1
        self.assertEqual(sum(reg_counts.values()), grid.mod_2k - 1)

        bohr = BohrSlabAnalyzer(bits=20, m1=13, k_ext=4).dp_bohr_xi(1)
        self.assertGreater(bohr["min_loud_steps"], 0.0)
        dj_slab, *_ = BohrSlabAnalyzer(bits=20, m1=13, k_ext=3).largest_quiet_slab(1)
        self.assertGreaterEqual(dj_slab, 0)

        g1 = grid.tilted_g(1)
        h1 = grid.tilted_h(1)
        self.assertLessEqual(h1, g1 + 1e-12)
        c_cross, c_geom = grid.coupled_twin_cross(1)
        self.assertLessEqual(c_cross, grid.universal_odd_bound(0.5) + 1e-12)
        self.assertLessEqual(c_geom, grid.universal_odd_bound(1.0 / (2.0 ** 0.5)) + 1e-12)
        self.assertLess(grid.coset_geometric_bound(2), grid.coset_geometric_bound(1))
        self.assertLess(abs(grid.exact_complex_fourier(1)), 1.0)
        self.assertAlmostEqual(CRAMER_TILT.q0 + CRAMER_TILT.q1 + CRAMER_TILT.q2, 1.0, places=12)
        _, sep_ok = foil2_continuation_separation((6, 8))
        self.assertTrue(sep_ok)

        # 3. Architectural guard: no wall1_lab probe module may privately cross-import a sibling module.
        lab_dir = os.path.join(TOOLS_DIR, "collatz_cbr", "wall1_lab")
        for path in sorted(glob.glob(os.path.join(lab_dir, "*.py"))):
            base = os.path.basename(path)
            if base == "__init__.py":
                continue
            with open(path, "r", encoding="utf-8") as fh:
                tree = ast.parse(fh.read(), filename=path)
            for node in tree.body:
                if isinstance(node, ast.ImportFrom) and node.level == 1 and node.module:
                    bad = [alias.name for alias in node.names if alias.name.startswith("_")]
                    self.assertEqual(
                        bad,
                        [],
                        f"Private peer import {bad} from .{node.module} found in {base}; move shared symbols to grid2d.py",
                    )


if __name__ == "__main__":
    unittest.main()
