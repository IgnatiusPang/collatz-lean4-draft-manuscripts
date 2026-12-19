"""Exact algebraic, spectral, and CLI checks for collatz_cbr."""

from __future__ import annotations

from itertools import product
import json
import os
import subprocess
import sys
import unittest

from . import TOOLS_DIR
from collatz_cbr import (
    VALID_MAPS,
    analyse_orbit,
    analyse_seam2b_carry_coupling,
    carry_chain_length,
    carry_free_step,
    christoffel_word,
    compare_foil_walsh_and_carries,
    cycle_sum_C,
    exact_carry,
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
    scan_carry_phase_diagram,
    shortcut_step,
    signed_walsh_spectrum,
    truncated_carry_step,
)


class TestCollatzCBR(unittest.TestCase):
    """Exact algebraic, spectral, and CLI checks for collatz_cbr."""

    def test_exact_carry_splitting_identity(self) -> None:
        def _chk(x: int) -> None:
            cf = carry_free_step(x)
            carry = exact_carry(x)
            self.assertEqual(shortcut_step(x), cf + carry)
            self.assertGreaterEqual(carry, 0)
            if x % 2 == 1:
                self.assertGreaterEqual(carry, 1)

        _ = tuple(map(_chk, range(1, 2001)))

    def test_truncated_carry_interpolation(self) -> None:
        def _chk(x: int) -> None:
            self.assertEqual(truncated_carry_step(x, 0), carry_free_step(x))
            self.assertEqual(truncated_carry_step(x, x.bit_length() + 2), shortcut_step(x))

        _ = tuple(map(_chk, range(1, 2001, 2)))

    def test_carry_free_bit_length_invariance(self) -> None:
        def _chk_b(b_len: int) -> None:
            bound = 1 << b_len
            self.assertTrue(all(map(lambda x: carry_free_step(x) < bound, range(bound))))

        _ = tuple(map(_chk_b, range(1, 11)))

    def test_one_bit_carry_two_step_drop(self) -> None:
        self.assertEqual(truncated_carry_step(1, 1), 0)

        def _chk(x: int) -> None:
            y = truncated_carry_step(x, 1)
            z = truncated_carry_step(y, 1)
            self.assertTrue(y < x or z < x, f"Expected <= 2 step drop for x={x}")

        _ = tuple(map(_chk, range(2, 2001)))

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
        def _chk(pair) -> None:
            map_name, x = pair
            exact = foil_shortcut_step(x, map_name=map_name)
            r_needed = carry_chain_length(x, map_name=map_name)
            self.assertEqual(foil_truncated_carry_step(x, r_needed + 2, map_name=map_name), exact)
            if map_name == "3x+1":
                self.assertEqual(foil_truncated_carry_step(x, 2, map_name="3x+1"), truncated_carry_step(x, 2))

        _ = tuple(map(_chk, product(VALID_MAPS, range(1, 1000))))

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

        def _chk_cli(subcmd) -> None:
            proc = subprocess.run([sys.executable, cli_path] + subcmd, check=True, capture_output=True, text=True)
            self.assertIsInstance(json.loads(proc.stdout), dict)

        _ = tuple(
            map(
                _chk_cli,
                (
                    ["carry-phase", "--bits", "6", "--max-r", "2", "--json"],
                    ["foil-diff", "--bits", "6", "--steps", "6", "--max-r", "2", "--json"],
                    ["seam2b-carry", "--S", "16", "--m", "10", "--max-words", "200", "--json"],
                    ["lit-probes", "--t3-bits", "8", "--t5-bits", "8", "--gowers-bits", "6", "--seam-max-words", "100", "--json"],
                ),
            )
        )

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
        from collatz_cbr.sign_asymmetric_probes import all_cyclic_sums

        w_17 = (1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0)
        d_minus_11_7 = (3 ** 7) - (1 << 11)
        expected_shifts = [cycle_sum_C(w_17[t:] + w_17[:t]) for t in range(len(w_17))]
        self.assertEqual(all_cyclic_sums(w_17, -d_minus_11_7), expected_shifts)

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
        def _chk_fl1_row(row) -> None:
            self.assertLess(row["max_abs_diff_3x_plus_minus"], 1e-9)
            self.assertGreater(row["wiener_l1"], 0.0)

            def _chk_bx(bx) -> None:
                self.assertLess(bx["plancherel_diff_err"], 1e-6)
                self.assertAlmostEqual(bx["signed_imag_diff_box"], bx["hits_plus"] - bx["hits_minus"], places=6)

            _ = tuple(map(_chk_bx, row["boxes"]))

        _ = tuple(map(_chk_fl1_row, fl1["rows"]))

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
        self.assertTrue(all(map(lambda r: r["zero_wrap_violations"] == 0, zr["full_word_zero_wrap"])))
        self.assertTrue(
            all(
                map(
                    lambda r: (
                        r["reciprocity_violations"] == 0
                        and r["carry_sandwich_violations"] == 0
                        and r["min_pos_z"] == 27
                        and r["neg_cycle_hits"] == [-17, -5, -1]
                    ),
                    zr["ballot_reciprocity_and_sandwich"],
                )
            )
        )
        self.assertTrue(all(map(lambda r: r["mismatches"] == 0, zr["prefix_suffix_collisions"])))

        uc = probe_uncoupled_prefix_suffix_cushion_barrier(B_list=(2, 3), L_list=(12,))
        self.assertEqual(len(uc["rows"]), 2)

        sc = probe_subshell_capacity_and_foil_five(L_list=(10, 12), shell_B_list=(2, 3))
        self.assertTrue(
            all(
                map(
                    lambda r: r["witness_bijection_mismatches"] == 0 and r["below_nineteen_twentieths"] and r["foil_five_half_bound_ok"],
                    sc["word_rows"],
                )
            )
        )
        self.assertTrue(all(map(lambda r: r["k1_below_power_saving"], sc["shell_rows"])))

        tc = probe_transcendental_carry_floor_and_mirror_shells(L_list=(8, 10, 12), shell_B_list=(2, 3))
        self.assertTrue(
            all(
                map(
                    lambda r: r["mirror_reciprocity_violations"] == 0 and r["ev_le_act_violations"] == 0 and r["carry_floor_violations"] == 0,
                    tc["transcendental_floor_and_reciprocity"],
                )
            )
        )
        self.assertTrue(all(map(lambda f: f["violates_exponential_carry_floor"], tc["foil_minus_cycle_violations"])))
        self.assertTrue(all(map(lambda s: s["mirror_shell_bijection_mismatches"] == 0, tc["mirror_shell_bijections"])))
        self.assertTrue(
            all(
                map(
                    lambda t: t["in_top_shell"] and t["is_strict_ballot"] and t["three_adic_band_ok"],
                    tc["top_shell_b6_localisation"],
                )
            )
        )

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

# APAF Bioinformatics | test_legacy_cbr.py | Approved | 2026-12-19
