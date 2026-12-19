"""Legacy Layer 1-4 CLI subcommands and ASCII table formatters for `collatz_cbr`."""

from __future__ import annotations

import argparse
from functools import reduce
from itertools import product
from typing import Dict, List, Sequence

from . import run_unified_report
from .carry import scan_carry_filtration, scan_carry_phase_diagram
from .cli_framework import emit_output, format_table as _format_table, parse_int_csv as _parse_int_csv
from .core import VALID_MAPS, analyse_orbit
from .dual_reciprocity_probes import run_dual_reciprocity_probes
from .legacy_fourier_bohr_probes import run_all_wall1_disjointness_probes, run_fourier_l1_probes
from .literature_probes import run_all_literature_probes
from .reciprocity import (
    analyse_seam2b_carry_coupling,
    analyse_sturmian_defect,
    analyse_witt_quotients,
)
from .sign_asymmetric_probes import run_sign_asymmetric_probes
from .stepping_stones_probes import run_all_stepping_stone_probes
from .superlog_and_lattice_probes import run_superlog_and_lattice_probes
from .walsh import compare_foil_walsh_and_carries, signed_walsh_spectrum

def _print_orbit(res: Dict[str, object], limit: int) -> None:
    print(f"=== Layer 1-2 Orbit Inspector: n = {res['n']} ===")
    print(
        f"Steps recorded: {res['steps_recorded']} | Stopping time (< n): {res['stopping_time']} "
        f"| Steps to 1: {res['steps_to_one']} | Max value: {res['max_value']}"
    )
    print(
        f"Strict ballot-cone prefix depth: {res['ballot_cone_depth']} steps | "
        f"Total carry sum: {res['total_carry']} (max single-step carry: {res['max_carry']})"
    )
    trace = res["trace"][:limit]
    table_rows = [
        [
            r["step"],
            r["x"],
            r["parity"],
            r["carry_free"],
            r["exact_carry"],
            r["next_x"],
            "yes" if r["in_ballot_cone"] else "no",
        ]
        for r in trace
    ]
    print()
    print(_format_table(["step", "x", "par", "T0(x)", "carry", "T(x)", "cone"], table_rows))
    if len(res["trace"]) > limit:
        print(f"... ({len(res['trace']) - limit} further steps omitted; pass --max-rows to expand)")
    print()
    print(
        "Interpretation: Each shortcut step splits identically as T(x) = T0(x) + carry.\n"
        "Without positive carries, T0 stays bounded below 2^B forever (Lean #552-#553)."
    )

def _print_carry_scan(res: Dict[str, object]) -> None:
    h = res["horizons"]
    lo, hi = res["room_range"]
    print(
        f"=== Layer 1 Carry-Ripple Filtration Scan (B = {res['bits']}, Room 0 [{lo}, {hi}], "
        f"{res['odd_count']} odd inputs) ==="
    )
    print(
        f"T0 max output < 2^{res['bits'] + 1}: {res['carry_free_max_output']} | "
        f"Full T max output: {res['exact_max_output']} | Critical carry depth r_c: {res['critical_r']}"
    )
    print()
    table_rows = [
        [
            row["label"],
            row["surv_B"],
            row["surv_2B"],
            row["surv_4B"],
            row["cone_B"],
            row["max_depth"],
            row["mean_depth"],
            f"{float(row['share_of_inf_B']) * 100:.1f}%",
        ]
        for row in res["rows"]
    ]
    print(
        _format_table(
            ["r", f"surv_{h['B']}", f"surv_{h['2B']}", f"surv_{h['4B']}", f"cone_{h['B']}", "max_L", "mean_L", "T_r/T_inf"],
            table_rows,
        )
    )
    print()
    print(
        "Interpretation: r = 0 is carry-free F_2[t] (Room 0 dies by step B: surv_B <= 1, surv_2B = 0).\n"
        "Single-bit carry (r = 1) still collapses completely; persistent survival switches on at r >= 2."
    )

def _print_walsh(res: Dict[str, object]) -> None:
    print(
        f"=== Layer 3 Signed Walsh Spectrum (B = {res['bits']} bits, steps = {res['steps']}, r = {res['r_label']}) ==="
    )
    print(
        f"Odd moduli N = {res['n_odd']} | Survivors: {res['survivors']} (density = {res['density']}) | "
        f"Signed sum (f(1)): {res['signed_sum']}"
    )
    print(
        f"Walsh L1 norm: {res['l1_norm']} (Parseval floor ref ~0.752) | L2 norm: {res['l2_norm']} | "
        f"Neg coeff fraction: {res['neg_fraction']}"
    )
    print()
    table_rows = [
        [
            b["wt"],
            b["mode_count"],
            b["band_signed"],
            b["band_l1"],
            b["cum_signed"],
            b["cum_l1"],
        ]
        for b in res["weight_bands"]
    ]
    print(_format_table(["wt", "modes", "band_signed", "band_L1", "cum_signed", "cum_L1"], table_rows))
    print()
    print(
        "Interpretation: Signed Walsh sums cancel down to f(x0 = 1) = indicator[0], while unsigned |w| (L1)\n"
        "accumulates in middle Hamming weights, illustrating the DE-0183 shift-invariance barrier."
    )

def _print_sturmian(res: Dict[str, object]) -> None:
    fac_str = " * ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in res["factors"])
    print(f"=== Layer 4A Sturmian Defect Transition (S = {res['S']}, m = {res['m']}, D = {res['D']} = {fac_str}) ===")
    print()
    table_rows = [
        [
            r["defect"],
            r["frontier_size"],
            r["sampled"],
            r["unique_residues"],
            r["unique_frac"],
            r["div_hits"],
        ]
        for r in res["rows"]
    ]
    print(_format_table(["defect", "frontier", "sampled", "uniq_mod_D", "uniq_frac", "D|C(w)"], table_rows))
    print()
    print(
        "Interpretation: Defect d = 0, 1 corresponds to rigid Christoffel / single-swap words.\n"
        "By d >= 2-3 swaps, unique residue coverage modulo D approaches generic pseudorandom mixing."
    )

def _print_witt(res: Dict[str, object]) -> None:
    fac_str = " * ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in res["factors"])
    print(
        f"=== Layer 4B Modulo-p^2 Witt Quotient Diagnostic (S = {res['S']}, m = {res['m']}, "
        f"D = {res['D']} = {fac_str}) ==="
    )
    print(f"Ballot words scanned: {res['words_scanned']} | Exact D | C(w) hits: {res['exact_D_hits']}")
    print()
    p_rows = [
        [p["prime"], p["hits"], p["expected_uniform"], p["distinct_witt_mod_p"]]
        for p in res["prime_stats"]
    ]
    print(_format_table(["p||D", "p|C(w)_hits", "expected(N/p)", "distinct_Witt_mod_p"], p_rows))
    if res["pair_couplings"]:
        print()
        c_rows = [
            [c["p"], c["q"], c["joint_hits"], c["expected_independent"], c["witt_quotient_agreements"]]
            for c in res["pair_couplings"]
        ]
        print(_format_table(["p", "q", "pq|C(w)_hits", "expected(N/pq)", "Layer2_Witt_eq"], c_rows))
    print()
    print(
        "Interpretation: Single-prime divisibility p | C(w) behaves roughly like uniform 1/p sampling,\n"
        "and Layer-2 Witt quotients (C(w)/p) mod p show little or no forced coupling across distinct primes."
    )

def _print_report(res: Dict[str, object]) -> None:
    print("=========================================================================")
    print("  Carry-Ballot-Reciprocity (CBR) Unified 4-Layer Diagnostic Report")
    print("=========================================================================")
    print()
    _print_carry_scan(res["layer1_carry_filtration"])
    print()
    _print_walsh(res["layer3_walsh_t0"])
    print()
    _print_walsh(res["layer3_walsh_inf"])
    print()
    _print_sturmian(res["layer4_sturmian"])
    print()
    _print_witt(res["layer4_witt"])

def _print_carry_phase(res: Dict[str, object]) -> None:
    lo, hi = res["odd_range"]
    print(
        f"=== Stage 1 Carry-Phase Diagram (map = {res['map_name']}, odd [{lo}, {hi}], "
        f"{res['odd_count']} inputs, first non-trivial r* = {res['first_nontrivial_cycle_r']}) ==="
    )
    print(f"T2 interior 4-bit law: {res['t2_local_rule']['formula']}")
    print()
    table_rows = [
        [
            row["label"],
            row["extinct_to_zero_or_one"],
            row["nontrivial_cycle_count"],
            row["unresolved_or_growing"],
            row["max_drop_steps"],
            row["max_drop_witness"],
            row["max_bit_gain"],
        ]
        for row in res["rows"]
    ]
    print(
        _format_table(
            ["r", "extinct_01", "cycles", "growing", "max_drop", "drop_wit", "max_bit_gain"],
            table_rows,
        )
    )
    def _print_nt(row: Dict[str, object]) -> None:
        if row["nontrivial_cycles"]:
            previews = "; ".join(
                map(lambda c: f"min={c['min_val']} len={c['length']} {c['preview']}", row["nontrivial_cycles"][:5])
            )
            print(f"  [r={row['label']}] Non-trivial cycles: {previews}")

    _ = tuple(map(_print_nt, res["rows"]))

def _print_foil_diff(res: Dict[str, object]) -> None:
    lo, hi = res["room_range"]
    print(
        f"=== Stage 2 Foil Walsh & Carry Comparison (B = {res['bits']}, steps = {res['steps']}, "
        f"Room 0 [{lo}, {hi}], N = {res['n_odd']}) ==="
    )
    print(f"Mean full carry chains: {res['mean_full_carry_chains']}")
    print()

    def _print_map(map_name: str) -> None:
        print(f"--- Map: {map_name} ---")
        t_rows = list(
            map(
                lambda row: [
                    row["label"], row["survivors"], row["ballot_cone_survivors"], row["l1_norm"],
                    row["neg_fraction"], row["low_wt_signed_sum"], row["mid_wt_signed_sum"],
                    row["high_wt_signed_sum"], row["mean_carry_chain"],
                ],
                res["by_map"][map_name],
            )
        )
        print(_format_table(["r", "room0_surv", "cone_surv", "L1", "neg_frac", "low_wt", "mid_wt", "high_wt", "mean_chain"], t_rows))
        print()

    _ = tuple(map(_print_map, VALID_MAPS))
    print("--- Direct Delta: (3x+1) minus (3x-1) ---")
    d_rows = list(
        map(
            lambda d: [d["label"], d["delta_survivors"], d["delta_l1"], d["delta_low_wt_signed"], d["delta_mean_carry_chain"]],
            res["diff_3x_plus_1_vs_3x_minus_1"],
        )
    )
    print(_format_table(["r", "d_surv", "d_L1", "d_low_wt", "d_chain"], d_rows))

def _print_seam2b_carry(res: Dict[str, object]) -> None:
    fac_str = " * ".join(map(lambda pe: f"{pe[0]}^{pe[1]}" if pe[1] > 1 else str(pe[0]), res["factors"]))
    print(
        f"=== Stage 3 Seam2B 2-Adic Carry Coupling (S = {res['S']}, m = {res['m']}, K = {res['K']}, "
        f"D = {res['D']} = {fac_str}) ==="
    )
    print(
        f"Words scanned: {res['words_scanned']} | Divisible (gcd > 1): {res['divisible_count']} | "
        f"Coprime (gcd = 1): {res['coprime_count']} | Exact D|C(w): {res['exact_D_hits']}"
    )
    print()

    def _m_row(metric: str) -> List[object]:
        ds = res["divisible_stats"][metric]
        cs = res["coprime_stats"][metric]
        return [metric, f"{ds['min']}..{ds['max']} ({ds['mean']})", f"{cs['min']}..{cs['max']} ({cs['mean']})", res["div_inside_cop_range_frac"][metric]]

    rows = list(map(_m_row, ("low_K_popcount_ratio", "mean_carry_chain_2adic", "total_carry_popcount")))
    print(_format_table(["metric", "div_min..max (mean)", "cop_min..max (mean)", "div_in_cop_frac"], rows))
    print()
    print(f"Reference 3x-1 integer cycles: {res['integer_3x_minus_1_cycles']}")

def _print_sign_asymmetric(res: Dict[str, object]) -> None:
    a1 = res["probe_a1"]
    print("=== Probe A1 + Track CF-2 (All Odd vs Cone Survivors) ===")

    def _a1_row(pair) -> List[object]:
        sh, m_name = pair
        ao = sh["by_map"][m_name]["all_odd"]
        cs = sh["by_map"][m_name]["cone_survivors"]
        return [
            sh["bits"], m_name, ao["mean_delta_s2"]["1"], ao["carry_fuel_cf2"]["mean_delta_a11"],
            ao["carry_fuel_cf2"]["persist_given_active"], cs.get("count", 0),
            cs.get("mean_delta_s2", {}).get("1", "-"), cs.get("carry_fuel_cf2", {}).get("mean_delta_a11", "-"),
        ]

    a1_rows = list(map(_a1_row, product(a1["shells"], VALID_MAPS)))
    print(_format_table(["B", "map", "ds2_all", "da11_all", "pers_all", "cone_n", "ds2_cone", "da11_cone"], a1_rows))
    print()

    a2 = res["probe_a2"]
    print("=== Probe A2 (Boundary Layers & Weighted Gowers Diff 3x+1 - 3x-1) ===")
    a2_rows = list(
        map(
            lambda sh: [
                sh["bits"], sh["diff_3p1_minus_3m1"]["room0_minus_cone_diff"], sh["diff_3p1_minus_3m1"]["cone_minus_room0_diff"],
                sh["diff_3p1_minus_3m1"]["u2_diff"]["f0"], sh["diff_3p1_minus_3m1"]["u2_diff"]["f_invx"],
                sh["diff_3p1_minus_3m1"]["u2_diff"]["f_delta"], sh["diff_3p1_minus_3m1"].get("u3_diff", {}).get("f_delta", "-"),
            ],
            a2["shells"],
        )
    )
    print(_format_table(["B", "r0-cone_diff", "cone-r0_diff", "u2_f0_diff", "u2_invx_diff", "u2_delta_diff", "u3_delta_diff"], a2_rows))
    print()

    b1 = res["probe_b1"]
    print("=== Probe B1 (Cyclic-Minimum Polytope M_+ vs M_-) ===")
    b1_rows = list(
        map(
            lambda c: [f"({c['S']},{c['m']})", c["D"], c["ballot_scanned"], c["m_plus_count"], c["m_plus_thinning_ratio"], c["gcd_gt_1_rate_m_plus"], c["exact_D_hits_m_plus"]],
            b1["positive_3p1_cases"],
        )
    )
    print(_format_table(["(S,m)", "D", "ballot_n", "M+_n", "M+_ratio", "gcd>1_M+", "D|C_M+"], b1_rows))
    print("3x-1 foils:", list(map(lambda f: (f["S"], f["m"], f["m_foil_min_count"], f["exact_D_minus_hits_min"]), b1["foil_3m1_cases"])))
    print()

    b2 = res["probe_b2"]
    print("=== Probe B2 (Block Complexity & x_min on M_+) ===")
    b2_rows = list(
        map(
            lambda c: [f"({c['S']},{c['m']})", c["block_complexity_all"]["mean"], c["block_complexity_m_plus"]["mean"], c["block_complexity_m_plus"]["le_2_frac"], c["x_min_m_plus"]["min"], c["x_min_m_plus"]["max"]],
            b2["cases"],
        )
    )
    print(_format_table(["(S,m)", "kblk_all", "kblk_M+", "k<=2_M+", "xmin_min", "xmin_max"], b2_rows))

def _print_superlog_lattice(res: Dict[str, object]) -> None:
    sh_data = res["superlog_horizon"]
    print(f"=== Track 1A Super-Logarithmic Horizon Extinction (critical beta < {sh_data['critical_beta_threshold']}) ===")

    def _sh_rows(pair):
        sh, m_name = pair
        b_len = sh["bits"]
        return tuple(
            map(
                lambda r: [
                    b_len, m_name, r["multiplier"], r["horizon"], r["room0_survivors"],
                    r["beta_room0"] if r["beta_room0"] is not None else "-",
                    r["mean_prefix_carry_active_density"] if r["mean_prefix_carry_active_density"] is not None else "-",
                    r["mean_tail_carry_active_density"] if r["mean_tail_carry_active_density"] is not None else "-",
                    r["min_total_carry_active_density"] if r["min_total_carry_active_density"] is not None else "-",
                ],
                sh["by_map"][m_name],
            )
        )

    rows = list(reduce(lambda a, b: a + b, map(_sh_rows, product(sh_data["shells"], VALID_MAPS)), ()))
    print(_format_table(["B", "map", "c", "L", "r0_surv", "beta_r0", "pref_act", "tail_act", "min_act"], rows))
    print()

    mb = res["multiblock_decay"]
    print("=== Track 1B Multi-Block Checkpoint Decay (L = k*B vs L = k*(B//2)) ===")

    def _mb_rows(pair):
        sh, m_name = pair
        b_len = sh["bits"]
        return tuple(
            map(
                lambda r: [
                    b_len, m_name, r["k"], r["room0_full"],
                    r["beta_room0_full"] if r["beta_room0_full"] is not None else "-",
                    r["room0_half"],
                    r["beta_room0_half"] if r["beta_room0_half"] is not None else "-",
                    r["full_below_100_201"],
                ],
                sh["by_map"][m_name],
            )
        )

    mb_rows = list(reduce(lambda a, b: a + b, map(_mb_rows, product(mb["shells"], VALID_MAPS)), ()))
    print(_format_table(["B", "map", "k", "r0_kB", "beta_kB", "r0_kB/2", "beta_kB/2", "<100/201"], mb_rows))
    print()

    w2 = res["wall2_lattice"]
    print("=== Track 3 Wall 2 Global Modular Knapsack LLL Lattice ===")
    w2_pos = list(map(lambda c: ["3x+1", f"({c['S']},{c['m']})", c["D"], c["words_analysed"], c["mean_v1_over_gh"], c["total_small_ternary_hits"], c["any_all_ones_hit"]], w2["positive_3p1_cases"]))
    w2_foil = list(map(lambda c: ["3x-1", f"({c['S']},{c['m']})", c["D_minus"], c["words_analysed"], c["mean_v1_over_gh"], c["total_small_ternary_hits"], c["any_all_ones_hit"]], w2["foil_3m1_cases"]))
    print(_format_table(["map", "(S,m)", "D", "words", "mean_v1/GH", "ternary_hits", "all_ones_hit"], w2_pos + w2_foil))

def _print_fourier_l1(res: Dict[str, object]) -> None:
    bf = res["ballot_fourier_l1"]
    print(f"=== Chow-Varju-Yu Fourier l1 Probe (H2(log_3 2) ref = {bf['entropy_ref_H2_log3_2']}) ===")
    spec_rows = list(
        map(
            lambda r: [
                r["L"], r["card"], r["entropy_exp"], r["wiener_l1"], r["gamma1"], r["wiener_l1_over_sqrt_card"],
                f"{r['max_abs_diff_3x_plus_minus']:.2e}", r["peak_m"], r["peak_slice"]["gamma1"],
            ],
            bf["rows"],
        )
    )
    box_rows = list(
        reduce(
            lambda a, b: a + b,
            map(
                lambda r: tuple(
                    map(
                        lambda bx: [
                            r["L"], bx["B"], bx["hits_plus"], bx["hits_minus"], bx["main_term"],
                            bx["unsigned_l1_err_box"], bx["fejer_main"], bx["unsigned_l1_err_fejer"],
                            bx["fejer_err_log2_over_L"], bx["low_freq_l1_share"],
                        ],
                        r["boxes"],
                    )
                ),
                bf["rows"],
            ),
            (),
        )
    )
    print(
        _format_table(
            ["L", "|A_L|", "H_exp", "W_l1", "gamma1", "W_l1/sqrt|A|", "max|f+-f-|", "m*", "pk_g1"],
            spec_rows,
        )
    )
    print()
    print("=== Dyadic Box & Fejer Coupling on Z / 2^L Z ===")
    print(
        _format_table(
            ["L", "B", "hit+", "hit-", "main", "L1err_box", "fej_main", "L1err_fej", "log2_fej/L", "low_share"],
            box_rows,
        )
    )

def _print_dual_reciprocity(res: Dict[str, object]) -> None:
    zr = res["zero_wrap_reciprocity"]
    print("=== Zero-Wrap Two-Prime Reciprocity & Carry Sandwich (#564) ===")
    fw_rows = [
        [r["L"], r["total_seeds"], r["zero_wrap_violations"], r["max_TL_over_3m"]]
        for r in zr["full_word_zero_wrap"]
    ]
    print(_format_table(["L", "2^L", "wrap_viol", "max(T^L/3^m)"], fw_rows))
    print()

    br_rows = [
        [
            r["L"],
            r["ballot_words"],
            r["reciprocity_violations"],
            r["carry_sandwich_violations"],
            r["max_3C_over_m3m"],
            r["min_pos_z"],
            r["neg_cycle_hits"],
            r["min_neg_noncycle_mag"],
            r["min_y3_over_3m"],
        ]
        for r in zr["ballot_reciprocity_and_sandwich"]
    ]
    print(
        _format_table(
            ["L", "|C_L|", "rec_v", "sand_v", "max_3C/m3^m", "min_z+", "neg_cyc", "min_z-_non", "min_y/3^m"],
            br_rows,
        )
    )
    print()

    col_rows = [
        [c["L"], c["B"], c["L1"], c["L2"], c["direct_hits"], c["collision_hits"], c["mismatches"]]
        for c in zr["prefix_suffix_collisions"]
    ]
    if col_rows:
        print("=== Exact Prefix-3-Adic == Suffix-2-Adic Collisions ===")
        print(_format_table(["L", "B", "L1", "L2", "direct", "collision", "mismatch"], col_rows))
        print()

    uc = res["uncoupled_cushion_barrier"]
    uc_rows = [
        [
            u["L"],
            u["B"],
            u["L1"],
            u["L2"],
            u["no_wrap_3L1_lt_2L2"],
            u["prefix_word_count"],
            u["unique_Y1_count"],
            u["sup_suffix_words"],
            u["sqrt_sup_suffix_parseval_floor"],
            u["coupled_hits"],
            u["uncoupled_hits"],
        ]
        for u in uc["rows"]
    ]
    print("=== Uncoupled Prefix-3-Adic / Suffix-2-Adic Cushion Barrier (DE-0199) ===")
    print(
        _format_table(
            ["L", "B", "L1", "L2", "nowrap", "|W1|", "|Y1|", "|W2_sup|", "sqrt|W2|", "coupled", "uncoupled"],
            uc_rows,
        )
    )
    sc = res.get("subshell_capacity_and_foil_five", {})
    if sc:
        print()
        print("=== Sub-Shell Capacity, k=1 Power Saving, & 5x+1 Foil (#566) ===")
        sc_rows = [
            [s["L"], s["B"], s["num_shells"], s["empty_shells"], s["actual_shell_k1_survivors"], s["foil_five_exceeds_two_shells"]]
            for s in sc.get("shell_rows", [])
        ]
        print(_format_table(["L", "B", "shells", "empty", "k1_surv", "foil5>=2*shells"], sc_rows))
    tc = res.get("transcendental_carry_and_mirror_shells", {})
    if tc:
        print()
        print("=== Transcendental Carry Floor (#567) & Mirror-Shell Reciprocity (#568) ===")
        tc_rows = [
            [
                r["L"],
                r["strict_witnesses"],
                r["mirror_reciprocity_violations"],
                r["ev_le_act_violations"],
                r["carry_floor_violations"],
            ]
            for r in tc.get("transcendental_floor_and_reciprocity", [])
        ]
        print(_format_table(["L", "witnesses", "rec_v", "ev_act_v", "floor_v"], tc_rows))
        ms_rows = [
            [
                s["L"],
                s["B"],
                s["num_shells"],
                s["mirror_shell_bijection_mismatches"],
                s["top_plus_shell_count"],
                s["bottom_minus_shell_count"],
            ]
            for s in tc.get("mirror_shell_bijections", [])
        ]
        print(_format_table(["L", "B", "shells", "bij_mism", "top+", "bot-"], ms_rows))
    gt = res.get("garner_terras_and_ghost_shells", {})
    if gt:
        print()
        print("=== Garner-Terras Stopping-Time (#569) & Rational Ghost Geometry (#570) ===")
        print(
            f"Max seed: {gt['max_seed_scanned']} | GT mismatches (+): {gt['garner_terras_mismatches_plus']} | "
            f"chi<=sigma viol (+): {gt['chi_le_sigma_violations_plus']} | sigma<=chi viol (-): {gt['sigma_le_chi_violations_minus']} | "
            f"[0,32) plus_L63: {gt['low_shell32_plus_witnesses_L63']} | [0,32) minus_L63: {gt['low_shell32_minus_witnesses_L63']}"
        )
        print(
            f"Period-5 (16/49) violations: {gt['period5_witness_violations']} | "
            f"S=8 (1^7 0) B=2 ratio: {gt['s8_interior_shell_ratio_B2']} | "
            f"Fixed-ghost evacuation violations: {gt['fixed_ghost_evacuation_violations']}"
        )
    kd = res.get("korec_and_ghost_density", {})
    if kd:
        print()
        print("=== Korec Phase Transition (#571) & Ghost [0,1] Topological Density (#572) ===")
        print(
            f"theta_c: {kd['theta_crit']} | bijection mism: {kd['bijection_mismatches']} | "
            f"telescoping viol: {kd['telescoping_violations']} | lower viol: {kd['lower_bound_violations']} | "
            f"midpoint viol: {kd['midpoint_violations']} | deciles covered: {kd['covered_deciles']}/10 | "
            f"even-defect viol: {kd['even_defect_violations']} | linear-wt evac viol: {kd['linear_weight_evacuation_violations']}"
        )
    be = res.get("ballot_exit_and_even_defect", {})
    if be:
        print()
        print("=== Diophantine Ballot-Exit Pinch (#573) & Shifted Even-Defect Lock (#574) ===")
        print(
            f"max anti-drop ratio: {be['max_anti_drop_exit_ratio']} | anti-drop viol: {be['anti_constant_drop_violations']} | "
            f"plus sandwich viol: {be['plus_sandwich_violations']} | minus drop viol: {be['minus_drop_violations']} | "
            f"shifted (+/-) viol: {be['shifted_plus_violations']}/{be['shifted_minus_violations']} | "
            f"v2 lock viol: {be['valuation_lock_violations']} | strict-ballot ratio viol: {be['trajectory_ratio_violations']} | "
            f"Mersenne/high-u viol: {be['mersenne_and_high_u_violations']}"
        )
    gp = res.get("glide_peak_and_backward_preimages", {})
    if gp:
        print()
        print("=== Glide Peak Pinch (#575) & Backward-Preimage Half-Bit / 3-Adic Lock (#576) ===")
        print(
            f"alpha: {gp['alpha_exponent']} | env viol (+/-): {gp['plus_all_time_envelope_violations']}/{gp['minus_all_time_envelope_violations']} | "
            f"poly cap viol: {gp['single_glide_poly_cap_violations']} | lower pinch viol: {gp['superlinear_pinch_violations']} | "
            f"wordC v2 viol: {gp['wordc_v2_lock_violations']} | mod-3 phase viol (+/-): {gp['mod3_phase_plus_violations']}/{gp['mod3_phase_minus_violations']} | "
            f"3^trailingOnes viol: {gp['three_pow_trailing_ones_violations']}"
        )
        print(
            f"y=26 sat(0..3): {gp['y26_saturation_cards_0_to_3']} | card(4,80): {gp['card_L4_y80']} | "
            f"mod3 desert viol: {gp['mod3_desert_violations']} | sub-Fib viol: {gp['sub_fib_violations']} | "
            f"half-bit viol: {gp['half_bit_violations']} | mod-9 viol: {gp['mod9_weight_violations']}"
        )
    fc = res.get("fiber_collapse_and_half_fib_basin", {})
    if fc:
        print()
        print("=== 3-Adic Fiber Collapse (#577) & Half-Fibonacci Bipartite Basin (#578) ===")
        print(
            f"mod-4 viol (+/-): {fc['plus_mod4_violations']}/{fc['minus_mod4_violations']} | "
            f"low-wt mod3^m coll (L<= {fc['max_L_inj_checked']}): {fc['low_weight_mod3m_collisions']} | "
            f"collision >2^42 ok: {fc['collision_witness_ok']} | wall1 fiber viol: {fc['wall1_fiber_violations']}"
        )
        print(
            f"Fin27 superadd ok: {fc['fin27_superadditive_ok']} | half-Fib floor/jump viol: {fc['half_fib_floor_violations']}/{fc['half_fib_jump_violations']} | "
            f"sat ok: {fc['half_fib_saturation_ok']} | jump ok: {fc['half_fib_jump_witness_ok']} | "
            f"bipartite/minus-esc viol: {fc['bipartite_basin_violations']}/{fc['minus_escape_violations']}"
        )
    ue = res.get("upward_exit_frequent_shell", {})
    if ue:
        print()
        print("=== Frequent-Shell Upward-Exit Divergence Split (#579) ===")
        print(
            f"top-1/6 viol (+/-): {ue['plus_top_sixth_violations']}/{ue['minus_top_sixth_violations']} | "
            f"card-cap viol: {ue['card_cap_violations']} (B=5 card={ue['b5_card_L2']}) | "
            f"Mersenne viol: {ue['mersenne_barrier_violations']} | 21B exits: {ue['linear_21B_upward_exits']}"
        )
        print(
            f"falsifiers fired (L=1 mod4 / cyc17 B=6): {ue['falsifier_L1_mod4_fired']}/{ue['falsifier_cyc17_B6_L1_fired']} | "
            f"minus-cyc high viol: {ue['minus_cycle_high_violations']} | 5x+1 x0=7 shell exits: {ue['five_divergent_shell_exits_B3_16']}"
        )
    hb = res.get("horizon_extension_near_critical_bohr", {})
    if hb:
        print()
        print("=== Track B Shell-Shift, Near-Critical Band, & Bohr Phase Rigidity (#581 / DE-0202) ===")
        print(
            f"shell-shift viol: {hb['shell_shift_violations']} | H(16/25)={hb['h_high_16_25']} < H(log3 2)={hb['h_crit_log3_2']} ({hb['high_weight_entropy_drop_ok']}) | "
            f"near-crit cont viol: {hb['near_critical_continuation_violations']}"
        )
        print(
            f"1/26 Bohr rigidity viol: {hb['bohr_rigidity_violations']} | boundary falsifier: {hb['falsifier_rigidity_boundary_fired']} | "
            f"Bohr vs eta=1 monotone sep: {hb['bohr_beats_eta1_monotone_ok']}"
        )

def _parse_int_csv(raw: str) -> Tuple[int, ...]:
    return tuple(int(x.strip()) for x in raw.split(",") if x.strip())


format_table = _format_table
parse_int_csv = _parse_int_csv


def register_legacy_subcommands(sub: argparse._SubParsersAction) -> None:
    """Register legacy Layers 1-4 CLI subcommands onto `sub`."""
    p_orb = sub.add_parser("orbit", help="Inspect one number's shortcut orbit, carries, and ballot cone")
    p_orb.add_argument("n", type=int, help="Positive integer seed")
    p_orb.add_argument("--max-steps", type=int, default=200, help="Maximum shortcut steps")
    p_orb.add_argument("--max-rows", type=int, default=30, help="Rows to display in table")
    p_orb.add_argument("--json", action="store_true", help="Emit JSON instead of ASCII tables")

    p_carry = sub.add_parser("carry-scan", help="Scan carry-ripple filtration depths r = 0..max_r and T_inf")
    p_carry.add_argument("--bits", type=int, default=10, help="Bit width B (scans odd integers in [2^(B-1)+1, 2^B-1])")
    p_carry.add_argument("--max-r", type=int, default=6, help="Maximum finite carry-ripple depth r")
    p_carry.add_argument("--json", action="store_true", help="Emit JSON instead of ASCII tables")

    p_walsh = sub.add_parser("walsh", help="Compute signed Walsh spectrum and L1 norm of ballot survivors")
    p_walsh.add_argument("--bits", type=int, default=10, help="Modulus bit width 2^bits")
    p_walsh.add_argument("--steps", type=int, default=10, help="Ballot-cone survival horizon")
    p_walsh.add_argument("--r", type=int, default=None, help="Carry depth r (omit for full Collatz T_inf)")
    p_walsh.add_argument("--json", action="store_true", help="Emit JSON instead of ASCII tables")

    p_stur = sub.add_parser("sturmian", help="Measure Sturmian adjacent-swap transition mod (2^S - 3^m)")
    p_stur.add_argument("--S", type=int, default=20, help="Even+odd word length S")
    p_stur.add_argument("--m", type=int, default=12, help="Odd-step count m (2^S > 3^m)")
    p_stur.add_argument("--max-defect", type=int, default=5, help="Maximum swap defect d")
    p_stur.add_argument("--sample-limit", type=int, default=400, help="Sample cap per defect shell")
    p_stur.add_argument("--json", action="store_true", help="Emit JSON instead of ASCII tables")

    p_witt = sub.add_parser("witt", help="Inspect p | C(w) hits and Layer-2 Witt quotients mod p^2")
    p_witt.add_argument("--S", type=int, default=20, help="Word length S")
    p_witt.add_argument("--m", type=int, default=12, help="Odd-step count m")
    p_witt.add_argument("--max-words", type=int, default=5000, help="Maximum ballot words to scan")
    p_witt.add_argument("--json", action="store_true", help="Emit JSON instead of ASCII tables")

    p_rep = sub.add_parser("report", help="Run all four CBR layers in one unified summary")
    p_rep.add_argument("--bits", type=int, default=10, help="Bit width B for Layer 1 & Layer 3")
    p_rep.add_argument("--max-r", type=int, default=6, help="Max carry depth r")
    p_rep.add_argument("--S", type=int, default=20, help="Cycle word length S for Layer 4")
    p_rep.add_argument("--m", type=int, default=12, help="Odd-step count m for Layer 4")
    p_rep.add_argument("--json", action="store_true", help="Emit JSON instead of ASCII tables")

    p_phase = sub.add_parser("carry-phase", help="Scan full orbit fate and cycles across T_r depths")
    p_phase.add_argument("--bits", type=int, default=14, help="Bit width B (scans odd [1, 2^B - 1])")
    p_phase.add_argument("--max-r", type=int, default=6, help="Maximum carry-ripple depth r")
    p_phase.add_argument("--max-steps", type=int, default=2000, help="Step cap per orbit")
    p_phase.add_argument("--map", dest="map_name", choices=VALID_MAPS, default="3x+1", help="Foil map")
    p_phase.add_argument("--json", action="store_true", help="Emit JSON instead of ASCII tables")

    p_foil = sub.add_parser("foil-diff", help="Compare Walsh spectra and carries across 3x+1, 3x-1, 5x+1")
    p_foil.add_argument("--bits", type=int, default=12, help="Room 0 bit width B")
    p_foil.add_argument("--steps", type=int, default=12, help="Horizon steps")
    p_foil.add_argument("--max-r", type=int, default=6, help="Maximum carry-ripple depth r")
    p_foil.add_argument("--json", action="store_true", help="Emit JSON instead of ASCII tables")

    p_s2b = sub.add_parser("seam2b-carry", help="Probe 2-adic carry coupling across Seam2B ballot words")
    p_s2b.add_argument("--S", type=int, default=20, help="Cycle word length S")
    p_s2b.add_argument("--m", type=int, default=12, help="Odd-step count m")
    p_s2b.add_argument("--max-words", type=int, default=5000, help="Maximum ballot words to scan")
    p_s2b.add_argument("--k-bits", type=int, default=None, help="2-adic truncation precision K (default 2S)")
    p_s2b.add_argument("--json", action="store_true", help="Emit JSON instead of ASCII tables")

    p_lit = sub.add_parser("lit-probes", help="Run the 4 Phase-0 Wall 1 & Wall 2 literature-takeaway probes")
    p_lit.add_argument("--t3-bits", type=int, default=18, help="Bit limit for T_3 scan (default 18)")
    p_lit.add_argument("--t5-bits", type=int, default=16, help="Bit limit for T_5 scan (default 16)")
    p_lit.add_argument("--gowers-bits", type=int, default=9, help="Room 0 bit width for Gowers U^2/U^3")
    p_lit.add_argument("--seam-max-words", type=int, default=4000, help="Word cap for Seam2B probes")
    p_lit.add_argument("--json", action="store_true", help="Emit JSON instead of summary text")

    p_sa = sub.add_parser(
        "sign-asymmetric",
        help="Run Phase-1 sign-asymmetric Wall 1 (A1+CF-2, A2) and Wall 2 (B1, B2) probes",
    )
    p_sa.add_argument("--bits", nargs="+", type=int, default=[10, 12, 14], help="Odd shell bit widths")
    p_sa.add_argument("--u3-max-bits", type=int, default=10, help="Max B for O(N^2 log N) Gowers U^3")
    p_sa.add_argument("--max-words", type=int, default=5000, help="Max strict ballot words for B1/B2")
    p_sa.add_argument("--json", action="store_true", help="Emit JSON instead of formatted tables")

    p_sl = sub.add_parser(
        "superlog-lattice",
        help="Run Track 1 (superlog-horizon, multiblock-decay) and Track 3 (wall2-lattice) probes",
    )
    p_sl.add_argument("--bits", nargs="+", type=int, default=[10, 12, 14, 16], help="Odd shell bit widths")
    p_sl.add_argument("--multipliers", nargs="+", type=float, default=[1.0, 1.5, 2.0, 3.0, 4.0, 6.0], help="Horizon multipliers c for L=c*B")
    p_sl.add_argument("--k-values", nargs="+", type=int, default=[2, 3, 4, 6], help="Checkpoint block counts k")
    p_sl.add_argument("--max-words", type=int, default=3000, help="Max strict ballot words for Wall 2 lattice sampling")
    p_sl.add_argument("--json", action="store_true", help="Emit JSON instead of formatted tables")

    p_w1 = sub.add_parser("wall1-probes", help="Run linear-horizon Wall 1 disjointness & backward IFS probes")
    p_w1.add_argument("--max-bits", type=int, default=16, help="Bit limit for L_max(B) scan (default 16)")
    p_w1.add_argument("--seam-max-words", type=int, default=5000, help="Word cap for B1 cyclic-minimum polytope")
    p_w1.add_argument("--json", action="store_true", help="Emit JSON")

    p_fl1 = sub.add_parser(
        "fourier-l1",
        help="Measure DFT l1 norm of strict ballot-cone preimages and dyadic box / Fejer coupling",
    )
    p_fl1.add_argument("--lengths", type=str, default="8,10,12,14,16", help="Comma-separated word lengths L (<= 18)")
    p_fl1.add_argument("--box-bits", type=str, default="2,3,4", help="Comma-separated dyadic box bit widths B")
    p_fl1.add_argument("--json", action="store_true", help="Emit JSON")

    p_dr = sub.add_parser(
        "dual-reciprocity",
        help="Verify Zero-Wrap Two-Prime Reciprocity (#564) and Uncoupled Cushion Barrier (DE-0199)",
    )
    p_dr.add_argument("--full-max-L", type=int, default=12, help="Max L for full 2^L zero-wrap check (<= 16)")
    p_dr.add_argument("--lengths", type=str, default="10,12,14,16", help="Comma-separated strict ballot word lengths L (<= 18)")
    p_dr.add_argument("--split-bits", type=str, default="2,3,4", help="Comma-separated dyadic shell indices B for prefix-suffix splits")
    p_dr.add_argument("--json", action="store_true", help="Emit JSON")

    p_ss = sub.add_parser(
        "stepping-stones",
        help="Run Phase-3 stepping-stone probes (Units 1-3 ANF degree, sub-horizon ghosts, offset dominance)",
    )
    p_ss.add_argument("--json", action="store_true", help="Emit JSON")


def dispatch_legacy_command(args: argparse.Namespace) -> bool:
    """Execute one legacy CLI command if matched, returning True if handled."""
    cmd = args.command
    if cmd == "orbit":
        res = analyse_orbit(args.n, max_steps=args.max_steps)
        emit_output(res, args.json, lambda r: _print_orbit(r, limit=args.max_rows))
    elif cmd == "carry-scan":
        emit_output(scan_carry_filtration(bits=args.bits, max_r=args.max_r), args.json, _print_carry_scan)
    elif cmd == "walsh":
        emit_output(signed_walsh_spectrum(bits=args.bits, steps=args.steps, r=args.r), args.json, _print_walsh)
    elif cmd == "sturmian":
        emit_output(
            analyse_sturmian_defect(S=args.S, m=args.m, max_defect=args.max_defect, sample_limit=args.sample_limit),
            args.json,
            _print_sturmian,
        )
    elif cmd == "witt":
        emit_output(analyse_witt_quotients(S=args.S, m=args.m, max_words=args.max_words), args.json, _print_witt)
    elif cmd == "report":
        emit_output(run_unified_report(bits=args.bits, max_r=args.max_r, S=args.S, m=args.m), args.json, _print_report)
    elif cmd == "carry-phase":
        emit_output(
            scan_carry_phase_diagram(bits=args.bits, max_r=args.max_r, max_steps=args.max_steps, map_name=args.map_name),
            args.json,
            _print_carry_phase,
        )
    elif cmd == "foil-diff":
        emit_output(compare_foil_walsh_and_carries(bits=args.bits, steps=args.steps, max_r=args.max_r), args.json, _print_foil_diff)
    elif cmd == "seam2b-carry":
        emit_output(analyse_seam2b_carry_coupling(S=args.S, m=args.m, max_words=args.max_words, k_bits=args.k_bits), args.json, _print_seam2b_carry)
    elif cmd == "lit-probes":
        res = run_all_literature_probes(t3_bits=args.t3_bits, t5_bits=args.t5_bits, gowers_bits=args.gowers_bits, seam_max_words=args.seam_max_words)
        emit_output(res, True)
    elif cmd == "sign-asymmetric":
        emit_output(run_sign_asymmetric_probes(bits_list=tuple(args.bits), u3_max_bits=args.u3_max_bits, max_words=args.max_words), args.json, _print_sign_asymmetric)
    elif cmd == "superlog-lattice":
        emit_output(
            run_superlog_and_lattice_probes(bits_list=tuple(args.bits), multipliers=tuple(args.multipliers), k_values=tuple(args.k_values), max_words=args.max_words),
            args.json,
            _print_superlog_lattice,
        )
    elif cmd == "wall1-probes":
        emit_output(run_all_wall1_disjointness_probes(max_bits=args.max_bits, seam_max_words=args.seam_max_words), True)
    elif cmd == "fourier-l1":
        emit_output(run_fourier_l1_probes(word_lengths=parse_int_csv(args.lengths), box_bits_list=parse_int_csv(args.box_bits)), args.json, _print_fourier_l1)
    elif cmd == "dual-reciprocity":
        emit_output(
            run_dual_reciprocity_probes(full_word_max_L=args.full_max_L, ballot_word_lengths=parse_int_csv(args.lengths), split_B_list=parse_int_csv(args.split_bits)),
            args.json,
            _print_dual_reciprocity,
        )
    elif cmd == "stepping-stones":
        emit_output(run_all_stepping_stone_probes(), True)
    else:
        return False
    return True


# APAF Bioinformatics | cli_legacy.py | Approved | 2026-12-19
