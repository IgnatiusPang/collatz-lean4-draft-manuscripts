"""Unit and CLI integration tests for the Carry-Ballot-Reciprocity (CBR) toolset."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import unittest

TOOLS_DIR = os.path.dirname(os.path.abspath(__file__))
if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)

from collatz_cbr import (  # noqa: E402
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
    probe_carry_transfer_and_odd_r,
    probe_gowers_uniformity,
    probe_multiblock_checkpoint_decay,
    probe_seam2b_block_arity,
    probe_superlog_horizon_extinction,
    probe_toric_height_and_radical,
    probe_wall2_global_lattice,
    run_unified_report,
    scan_carry_filtration,
    scan_carry_phase_diagram,
    shortcut_step,
    signed_walsh_spectrum,
    truncated_carry_step,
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


if __name__ == "__main__":
    unittest.main()
