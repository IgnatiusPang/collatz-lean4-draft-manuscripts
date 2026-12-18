"""Command-line interface for the Carry-Ballot-Reciprocity (CBR) Collatz toolset."""

from __future__ import annotations

import argparse
import json
from typing import Dict, List, Sequence

from . import run_unified_report
from .carry import scan_carry_filtration, scan_carry_phase_diagram
from .core import VALID_MAPS, analyse_orbit
from .dual_reciprocity_probes import run_dual_reciprocity_probes
from .fourier_l1_probes import run_fourier_l1_probes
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
from .wall1_disjointness_probes import run_all_wall1_disjointness_probes
from .wall1_lab import (
    BallotSwapTrapezoidConfig,
    BallotSwapTrapezoidProbe,
    Base32Config,
    Base32NumerationProbe,
    BohrL2SieveConfig,
    BohrL2SieveProbe,
    CarryQuotientUnwrapConfig,
    CarryQuotientUnwrapProbe,
    CosetComplexDiamondConfig,
    CosetComplexDiamondProbe,
    DeterminantRankConfig,
    DeterminantRankProbe,
    DeterminantValuationConfig,
    FareyVertexLoudConfig,
    FareyVertexLoudProbe,
    GhostScanConfig,
    GhostScanProbe,
    HomogeneityProbe,
    HomogeneityProbeConfig,
    MultiCutTowerConfig,
    MultiCutTowerProbe,
    QuietSlabCofactorProbe,
    QuietSlabConfig,
    QuotientChainConfig,
    QuotientChainProbe,
    ThreeBlockHybridBohrConfig,
    ThreeBlockHybridBohrProbe,
    ThreeRegimeKInvariantConfig,
    ThreeRegimeKInvariantProbe,
    TransducerTwinGapKConfig,
    TransducerTwinGapKProbe,
    TwoAdicDeterminantValuationProbe,
    UpwardChainConfig,
    UpwardChainProbe,
    VerticalBase3CorridorConfig,
    VerticalBase3CorridorProbe,
    run_default_foil_suite,
)


def _format_table(headers: Sequence[str], rows: Sequence[Sequence[object]]) -> str:
    str_rows = [[str(cell) for cell in row] for row in rows]
    widths = [len(str(h)) for h in headers]
    for row in str_rows:
        for i, cell in enumerate(row):
            if len(cell) > widths[i]:
                widths[i] = len(cell)
    header_line = "  ".join(str(h).rjust(widths[i]) for i, h in enumerate(headers))
    sep_line = "  ".join("-" * widths[i] for i in range(len(headers)))
    body_lines = [
        "  ".join(cell.rjust(widths[i]) for i, cell in enumerate(row))
        for row in str_rows
    ]
    return "\n".join([header_line, sep_line] + body_lines)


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
    for row in res["rows"]:
        if row["nontrivial_cycles"]:
            previews = "; ".join(
                f"min={c['min_val']} len={c['length']} {c['preview']}"
                for c in row["nontrivial_cycles"][:5]
            )
            print(f"  [r={row['label']}] Non-trivial cycles: {previews}")


def _print_foil_diff(res: Dict[str, object]) -> None:
    lo, hi = res["room_range"]
    print(
        f"=== Stage 2 Foil Walsh & Carry Comparison (B = {res['bits']}, steps = {res['steps']}, "
        f"Room 0 [{lo}, {hi}], N = {res['n_odd']}) ==="
    )
    print(f"Mean full carry chains: {res['mean_full_carry_chains']}")
    print()
    for map_name in VALID_MAPS:
        print(f"--- Map: {map_name} ---")
        t_rows = [
            [
                row["label"],
                row["survivors"],
                row["ballot_cone_survivors"],
                row["l1_norm"],
                row["neg_fraction"],
                row["low_wt_signed_sum"],
                row["mid_wt_signed_sum"],
                row["high_wt_signed_sum"],
                row["mean_carry_chain"],
            ]
            for row in res["by_map"][map_name]
        ]
        print(
            _format_table(
                ["r", "room0_surv", "cone_surv", "L1", "neg_frac", "low_wt", "mid_wt", "high_wt", "mean_chain"],
                t_rows,
            )
        )
        print()
    print("--- Direct Delta: (3x+1) minus (3x-1) ---")
    d_rows = [
        [
            d["label"],
            d["delta_survivors"],
            d["delta_l1"],
            d["delta_low_wt_signed"],
            d["delta_mean_carry_chain"],
        ]
        for d in res["diff_3x_plus_1_vs_3x_minus_1"]
    ]
    print(_format_table(["r", "d_surv", "d_L1", "d_low_wt", "d_chain"], d_rows))


def _print_seam2b_carry(res: Dict[str, object]) -> None:
    fac_str = " * ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in res["factors"])
    print(
        f"=== Stage 3 Seam2B 2-Adic Carry Coupling (S = {res['S']}, m = {res['m']}, K = {res['K']}, "
        f"D = {res['D']} = {fac_str}) ==="
    )
    print(
        f"Words scanned: {res['words_scanned']} | Divisible (gcd > 1): {res['divisible_count']} | "
        f"Coprime (gcd = 1): {res['coprime_count']} | Exact D|C(w): {res['exact_D_hits']}"
    )
    print()
    rows = []
    for metric in ("low_K_popcount_ratio", "mean_carry_chain_2adic", "total_carry_popcount"):
        ds = res["divisible_stats"][metric]
        cs = res["coprime_stats"][metric]
        ov = res["div_inside_cop_range_frac"][metric]
        rows.append(
            [
                metric,
                f"{ds['min']}..{ds['max']} ({ds['mean']})",
                f"{cs['min']}..{cs['max']} ({cs['mean']})",
                ov,
            ]
        )
    print(_format_table(["metric", "div_min..max (mean)", "cop_min..max (mean)", "div_in_cop_frac"], rows))
    print()
    print(f"Reference 3x-1 integer cycles: {res['integer_3x_minus_1_cycles']}")


def _print_sign_asymmetric(res: Dict[str, object]) -> None:
    a1 = res["probe_a1"]
    print("=== Probe A1 + Track CF-2 (All Odd vs Cone Survivors) ===")
    a1_rows = []
    for sh in a1["shells"]:
        B = sh["bits"]
        for m_name in VALID_MAPS:
            ao = sh["by_map"][m_name]["all_odd"]
            cs = sh["by_map"][m_name]["cone_survivors"]
            a1_rows.append(
                [
                    B,
                    m_name,
                    ao["mean_delta_s2"]["1"],
                    ao["carry_fuel_cf2"]["mean_delta_a11"],
                    ao["carry_fuel_cf2"]["persist_given_active"],
                    cs.get("count", 0),
                    cs.get("mean_delta_s2", {}).get("1", "-"),
                    cs.get("carry_fuel_cf2", {}).get("mean_delta_a11", "-"),
                ]
            )
    print(_format_table(["B", "map", "ds2_all", "da11_all", "pers_all", "cone_n", "ds2_cone", "da11_cone"], a1_rows))
    print()

    a2 = res["probe_a2"]
    print("=== Probe A2 (Boundary Layers & Weighted Gowers Diff 3x+1 - 3x-1) ===")
    a2_rows = []
    for sh in a2["shells"]:
        d = sh["diff_3p1_minus_3m1"]
        a2_rows.append(
            [
                sh["bits"],
                d["room0_minus_cone_diff"],
                d["cone_minus_room0_diff"],
                d["u2_diff"]["f0"],
                d["u2_diff"]["f_invx"],
                d["u2_diff"]["f_delta"],
                d.get("u3_diff", {}).get("f_delta", "-"),
            ]
        )
    print(_format_table(["B", "r0-cone_diff", "cone-r0_diff", "u2_f0_diff", "u2_invx_diff", "u2_delta_diff", "u3_delta_diff"], a2_rows))
    print()

    b1 = res["probe_b1"]
    print("=== Probe B1 (Cyclic-Minimum Polytope M_+ vs M_-) ===")
    b1_rows = []
    for c in b1["positive_3p1_cases"]:
        b1_rows.append(
            [
                f"({c['S']},{c['m']})",
                c["D"],
                c["ballot_scanned"],
                c["m_plus_count"],
                c["m_plus_thinning_ratio"],
                c["gcd_gt_1_rate_m_plus"],
                c["exact_D_hits_m_plus"],
            ]
        )
    print(_format_table(["(S,m)", "D", "ballot_n", "M+_n", "M+_ratio", "gcd>1_M+", "D|C_M+"], b1_rows))
    print("3x-1 foils:", [(f["S"], f["m"], f["m_foil_min_count"], f["exact_D_minus_hits_min"]) for f in b1["foil_3m1_cases"]])
    print()

    b2 = res["probe_b2"]
    print("=== Probe B2 (Block Complexity & x_min on M_+) ===")
    b2_rows = []
    for c in b2["cases"]:
        b2_rows.append(
            [
                f"({c['S']},{c['m']})",
                c["block_complexity_all"]["mean"],
                c["block_complexity_m_plus"]["mean"],
                c["block_complexity_m_plus"]["le_2_frac"],
                c["x_min_m_plus"]["min"],
                c["x_min_m_plus"]["max"],
            ]
        )
    print(_format_table(["(S,m)", "kblk_all", "kblk_M+", "k<=2_M+", "xmin_min", "xmin_max"], b2_rows))


def _print_superlog_lattice(res: Dict[str, object]) -> None:
    sh_data = res["superlog_horizon"]
    print(f"=== Track 1A Super-Logarithmic Horizon Extinction (critical beta < {sh_data['critical_beta_threshold']}) ===")
    rows = []
    for sh in sh_data["shells"]:
        B = sh["bits"]
        for m_name in VALID_MAPS:
            for r in sh["by_map"][m_name]:
                rows.append(
                    [
                        B,
                        m_name,
                        r["multiplier"],
                        r["horizon"],
                        r["room0_survivors"],
                        r["beta_room0"] if r["beta_room0"] is not None else "-",
                        r["mean_prefix_carry_active_density"] if r["mean_prefix_carry_active_density"] is not None else "-",
                        r["mean_tail_carry_active_density"] if r["mean_tail_carry_active_density"] is not None else "-",
                        r["min_total_carry_active_density"] if r["min_total_carry_active_density"] is not None else "-",
                    ]
                )
    print(_format_table(["B", "map", "c", "L", "r0_surv", "beta_r0", "pref_act", "tail_act", "min_act"], rows))
    print()

    mb = res["multiblock_decay"]
    print("=== Track 1B Multi-Block Checkpoint Decay (L = k*B vs L = k*(B//2)) ===")
    mb_rows = []
    for sh in mb["shells"]:
        B = sh["bits"]
        for m_name in VALID_MAPS:
            for r in sh["by_map"][m_name]:
                mb_rows.append(
                    [
                        B,
                        m_name,
                        r["k"],
                        r["room0_full"],
                        r["beta_room0_full"] if r["beta_room0_full"] is not None else "-",
                        r["room0_half"],
                        r["beta_room0_half"] if r["beta_room0_half"] is not None else "-",
                        r["full_below_100_201"],
                    ]
                )
    print(_format_table(["B", "map", "k", "r0_kB", "beta_kB", "r0_kB/2", "beta_kB/2", "<100/201"], mb_rows))
    print()

    w2 = res["wall2_lattice"]
    print("=== Track 3 Wall 2 Global Modular Knapsack LLL Lattice ===")
    w2_rows = []
    for c in w2["positive_3p1_cases"]:
        w2_rows.append(
            [
                "3x+1",
                f"({c['S']},{c['m']})",
                c["D"],
                c["words_analysed"],
                c["mean_v1_over_gh"],
                c["total_small_ternary_hits"],
                c["any_all_ones_hit"],
            ]
        )
    for c in w2["foil_3m1_cases"]:
        w2_rows.append(
            [
                "3x-1",
                f"({c['S']},{c['m']})",
                c["D_minus"],
                c["words_analysed"],
                c["mean_v1_over_gh"],
                c["total_small_ternary_hits"],
                c["any_all_ones_hit"],
            ]
        )
    print(_format_table(["map", "(S,m)", "D", "words", "mean_v1/GH", "ternary_hits", "all_ones_hit"], w2_rows))


def _print_fourier_l1(res: Dict[str, object]) -> None:
    bf = res["ballot_fourier_l1"]
    print(f"=== Chow-Varju-Yu Fourier l1 Probe (H2(log_3 2) ref = {bf['entropy_ref_H2_log3_2']}) ===")
    spec_rows = []
    box_rows = []
    for r in bf["rows"]:
        pk = r["peak_slice"]
        spec_rows.append(
            [
                r["L"],
                r["card"],
                r["entropy_exp"],
                r["wiener_l1"],
                r["gamma1"],
                r["wiener_l1_over_sqrt_card"],
                f"{r['max_abs_diff_3x_plus_minus']:.2e}",
                r["peak_m"],
                pk["gamma1"],
            ]
        )
        for bx in r["boxes"]:
            box_rows.append(
                [
                    r["L"],
                    bx["B"],
                    bx["hits_plus"],
                    bx["hits_minus"],
                    bx["main_term"],
                    bx["unsigned_l1_err_box"],
                    bx["fejer_main"],
                    bx["unsigned_l1_err_fejer"],
                    bx["fejer_err_log2_over_L"],
                    bx["low_freq_l1_share"],
                ]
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


def _print_lab_symbolic(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(f"=== Wall 1 Lab Direction 1: Homogeneity & Shifted-Defect Algebra (SymPy={metrics['has_sympy']}) ===")
    print(f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']}")
    rows = tuple(
        [
            r["name"],
            r["classification"],
            r["is_homogeneous"],
            r["symbolic_homogeneous"],
            r["numeric_scaling_invariant"],
            r["archimedean_sensitive"],
            r["multiplicative_sensitive"],
        ]
        for r in metrics["reports"]
    )
    print(_format_table(["hypothesis", "classification", "homog", "sym", "num_inv", "arch", "mult"], rows))
    concrete = metrics["shifted_defect_concrete"]
    print()
    print(
        f"Concrete shifted defect runs={concrete['runs']}: S={concrete['S']}, m={concrete['m']}, "
        f"zeroWordC={concrete['zeroWordC_factored']}, conservation_ok={concrete['conservation_identity_ok']}"
    )


def _print_lab_foil_screen(res: Dict[str, object]) -> None:
    print(f"=== Wall 1 Lab Layer 6: 5-Foil Adversarial Gate ({res['foil_count']} foil cases) ===")
    rows = tuple(
        [
            r["hypothesis_name"],
            r["verdict"],
            f"{r['primitive_summary']['passed']}/{r['primitive_summary']['total']}",
            f"{r['scaled_summary']['passed']}/{r['scaled_summary']['total']}",
            len(r["killed_by"]),
            r["killed_by"][0] if r["killed_by"] else "-",
        ]
        for r in res["reports"]
    )
    print(_format_table(["hypothesis", "verdict", "prim_pass", "scaled_pass", "kills", "first_killer"], rows))


def _print_lab_det_rank(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Direction 2: DeterminantRankProbe (SymPy={metrics['has_sympy']}, "
        f"pow3={metrics['include_pow3']}, max_deg={metrics['max_degree']}) ==="
    )
    print(f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']}")
    rows = tuple(
        [
            sh["B"],
            sh["L"],
            sh["target"]["point_count"],
            sh["target"]["d_min"],
            sh["random_control"]["d_min"],
            sh["target"]["any_deficiency"],
            sh["foil1b_control"]["any_deficiency"],
            sh["foil3_control"]["any_deficiency"],
            sh["beats_random"],
        ]
        for sh in metrics["shells"]
    )
    print(_format_table(["B", "L", "pts", "d_min+", "d_min_rand", "def+", "def_f1b", "def_f3", "beats_rand"], rows))
    if metrics["kill_reason"]:
        print(f"Diagnosis: {metrics['kill_reason']}")


def _print_lab_ghost_scan(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Direction 3: GhostScanProbe (strict_ballot={metrics['strict_ballot_only']}, "
        f"seed={res['seed']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"Tested: {metrics['total_supercritical_tested']} | Box Hits: {metrics['total_target_box_hits']}"
    )
    rows = tuple(
        [
            r["B"],
            r["k_runs"],
            r["S_max"],
            r["S_exhaustive_max"],
            r["regime"],
            r["total_supercritical_tested"],
            r["target_box_hits"],
            r["closest_near_misses"][0]["bits_above_box"] if r["closest_near_misses"] else "-",
        ]
        for r in metrics["regimes"]
    )
    print(_format_table(["B", "k_runs", "S_max", "S_exh", "regime", "tested", "hits", "min_bits_above"], rows))


def _print_lab_multi_cut(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Stage 1 Track A: MultiCutTowerProbe (FoilGate={metrics['foil_gate_verdict']} "
        f"prim={metrics['foil_gate_primitive']['passed']}/{metrics['foil_gate_primitive']['total']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"Cut violations (real/shifted/k2/sat): "
        f"{metrics['real_orbit_cut_violations']}/{metrics['shifted_orbit_cut_violations']}/"
        f"{metrics['k2_tower_violations']}/{metrics['sat_tower_violations']} | "
        f"Box hits (k2/sat): {metrics['k2_box_hits']}/{metrics['sat_box_hits']}"
    )
    k2_rows = tuple(
        [
            r["B"],
            r["k2_words_tested"],
            r["tower_divisibility_violations"],
            r["box_hits"],
            r["min_bits_above_box"],
        ]
        for r in metrics["k2_rows"]
    )
    print(_format_table(["B", "k2_tested", "div_viol", "box_hits", "min_bits_above"], k2_rows))
    print()
    sat_rows = tuple(
        [
            r["B"],
            r["k_runs"],
            r["tested"],
            r["div_violations"],
            r["box_hits"],
            r["closest_near_miss"]["S"] if r["closest_near_miss"] else "-",
            r["closest_near_miss"]["bits_above_box"] if r["closest_near_miss"] else "-",
        ]
        for r in metrics["saturation_rows"]
    )
    print(_format_table(["B", "k_runs", "sat_tested", "div_viol", "box_hits", "near_S", "min_bits_above"], sat_rows))


def _print_lab_det_val(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Track B: TwoAdicDeterminantValuationProbe (deg={metrics['degree']}, mod_bits={metrics['mod_ball_bits']}) ==="
    )
    print(f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']}")
    rows = tuple(
        [
            r["B"],
            r["cluster_mod_bits"],
            r["target"]["k_dim"],
            r["target"]["valuation_share"],
            r["same_ball_random"]["valuation_share"],
            r["foil1b_control"]["valuation_share"],
            r["foil3_control"]["valuation_share"],
            r["excess_vs_same_ball_random"],
            r["beats_same_ball_random"],
        ]
        for r in metrics["shells"]
    )
    print(_format_table(["B", "mod_r", "k_dim", "val_3x+1", "val_rand", "val_f1b", "val_f3", "excess", "beats"], rows))
    if metrics["kill_reason"]:
        print(f"Diagnosis: {metrics['kill_reason']}")


def _print_lab_quiet_slabs(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Track C: QuietSlabCofactorProbe (linear_in_k={metrics['tracks_linear_k']}, "
        f"non23_cofactors={metrics['has_generic_non23_cofactors']}) ==="
    )
    print(f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | eq_violations: {metrics['eq_violations']}")
    rows = tuple(
        [
            r["B"],
            r["m1"],
            r["k"],
            r["min_path_max_dj"],
            r["global_max_dj"],
            r["global_worst_xi"],
            r["global_max_dj_over_k"],
            r["ridout_2log3_2_k"],
            r["global_worst_slab"]["c_non23_prime_count"] if r["global_worst_slab"] else 0,
            r["global_worst_slab"]["abc_quality"] if r["global_worst_slab"] else 0.0,
        ]
        for r in metrics["rows"]
    )
    print(
        _format_table(
            ["B", "m1", "k", "min_dj", "glob_dj", "xi*", "dj/k", "2log3_2*k", "non23_p", "abc_q"],
            rows,
        )
    )
    if metrics["kill_reason"]:
        print(f"Diagnosis: {metrics['kill_reason']}")


def _print_lab_bohr_l2(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(f"=== Wall 1 Lab Avenue 1: BohrL2SieveProbe (tau={metrics['tau_14_25']}, alg_viols={metrics['alg_violations']}) ===")
    print(f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']}")
    a_rows = tuple(
        [
            r["B"],
            r["delta_label"],
            r["k"],
            r["n_xi"],
            r["mean_swap_ub_sq"],
            r["est_full_D2_proxy"],
            r["tau_cap_2_tau_k"],
            r["min_loud_steps"],
            r["proxy_beats_tau_cap"],
        ]
        for r in metrics["part_a_rows"]
    )
    print(_format_table(["B", "delta", "k", "n_xi", "mean_sq", "est_D2", "2^(tau*k)", "min_loud", "beats"], a_rows))
    print()
    b_rows = tuple(
        [
            r["B"],
            r["k"],
            r["collatz_3x_plus_1"]["alg_violations"],
            r["collatz_3x_plus_1"]["D2_direct"],
            r["collatz_3x_plus_1"]["D2_random_ctrl"],
            r["collatz_3x_plus_1"]["bohr_l2_coupled_energy"],
            r["collatz_3x_plus_1"]["bohr_2block_cs_product"],
            r["collatz_3x_plus_1"]["cs_threshold_2_1plus_tau_k"],
            r["collatz_3x_plus_1"]["cs_beats_2_1plus_tau_k"],
        ]
        for r in metrics["part_b_rows"]
    )
    print(_format_table(["B", "k", "alg_v", "D2_dir", "D2_rand", "coupled", "cs_2blk", "cs_cap", "cs_ok"], b_rows))


def _print_lab_three_regime(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core #589: ThreeRegimeKInvariantProbe "
        f"(zv4/par/cov/r2d/tK/int/s4/te/col={metrics['zv4_viols']}/{metrics['r2_par_viols']}/"
        f"{metrics['cov_viols']}/{metrics['r2_dich_viols']}/{metrics['r2_tilde_k_viols']}/"
        f"{metrics['int_viols']}/{metrics['step4_viols']}/{metrics['trap_escape_viols']}/"
        f"{metrics['collin_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"edges={metrics['total_edges_checked']} | long_pairs={metrics['total_long_pairs']} | "
        f"max_r3_on_long={metrics['max_r3_on_long_global']} | l2_decay={metrics['l2_monotone_decay']}"
    )
    rows = [
        [
            r["B"],
            r["k"],
            r["sum_g"],
            r["sum_g2"],
            r["sup_r1_viols"],
            r["sup_r2_viols"],
        ]
        for r in metrics["l2_energy"]["rows"]
    ]
    print(_format_table(["B", "k", "sum_g", "sum_g2", "sup_r1_v", "sup_r2_v"], rows))


def _print_lab_twin_transducer(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core #590: TransducerTwinGapKProbe "
        f"(2d/zh/b2/end/pe/po/tb/cc/g2/k0/jlb={metrics['exact_2d_viols']}/{metrics['zh_prop_viols']}/"
        f"{metrics['bad2_zv_equiv_viols']}/{metrics['endpoint_zv_viols']}/"
        f"{metrics['pyth_even_viols']}/{metrics['pyth_odd_viols']}/{metrics['twin_bound_viols']}/"
        f"{metrics['cross_collin_viols']}/{metrics['gap2_viols']}/{metrics['k0_div_viols']}/"
        f"{metrics['diag_lb_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"zh_chk={metrics['zh_checked_total']} | mixed_r2_r3={metrics['total_mixed_r2_r3']} | "
        f"gap2_chk={metrics['gap2_checked_total']} | k_Jensen/B={metrics['k_jensen_ratio']}"
    )
    rows = [
        [
            r["B"],
            r["k"],
            r["sum_g2"],
            r["sum_h"],
            r["diag_lb"],
            r["diag_lb_viols"],
        ]
        for r in metrics["jensen_barrier"]["rows"]
    ]
    print(_format_table(["B", "k", "sum_g2", "sum_h", "diag_lb", "lb_viols"], rows))


def _print_lab_coset_diamond(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core #591: CosetComplexDiamondProbe "
        f"(cid/cbd/tri/z4/twr/inj/pdiag/cw/df/ds/mc0/cs={metrics['coset_id_viols']}/"
        f"{metrics['coset_bound_viols']}/{metrics['trichotomy_viols']}/{metrics['z4_collapse_viols']}/"
        f"{metrics['tower_viols']}/{metrics['injectivity_viols']}/{metrics['parseval_diag_viols']}/"
        f"{metrics['cramer_weight_viols']}/{metrics['diamond_fact_viols']}/{metrics['diamond_sup_viols']}/"
        f"{metrics['minorant_c0_viols']}/{metrics['abscos_cs_lb_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"k2/k4/k8/lim={metrics['k2_ratio']}/{metrics['k4_ratio']}/{metrics['k8_ratio']}/{metrics['limit_ratio']} | "
        f"k_abscos_CS={metrics['k_abscos_cs_ratio']} | k_abscos_mean={metrics['k_abscos_mean_ratio']}"
    )
    rows = [
        [
            r["regime"],
            r["B"],
            r["k"],
            r["max_diff"],
            r["sum_mu2"],
            r["sum_diam2_u2"],
            r["sum_g2"],
        ]
        for r in metrics["diamond"]["rows"]
    ]
    print(_format_table(["regime", "B", "k", "max_diff", "sum_mu2", "sum_diam2_u2", "sum_g2"], rows))


def _print_lab_vertical_base3(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core #588: VerticalBase3CorridorProbe "
        f"(v/win/mod/step/cong/dich/sup2/kr={metrics['v_viols']}/{metrics['win_viols']}/"
        f"{metrics['mod_viols']}/{metrics['step_viols']}/{metrics['cong_viols']}/"
        f"{metrics['dich_viols']}/{metrics['sup2_viols']}/{metrics['kroot_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"min_R2={metrics['min_R2_global']} | p1_Glog={metrics['min_p1_G_log_global']} | "
        f"max_pEsc*sqrtP={metrics['max_pEsc_h1_sqrtP']}"
    )
    rows = [
        [
            r["B"],
            r["k"],
            r["generic_r"],
            r["generic_frac"],
            r["dich_viols"],
            r["sup2_viols"],
            r["min_R2_uncond"],
        ]
        for r in metrics["two_step"]["rows"]
    ]
    print(_format_table(["B", "k", "gen_r", "gen_frac", "dich_v", "sup2_v", "min_R2"], rows))


def _print_lab_farey_loud(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core #587: FareyVertexLoudProbe "
        f"(step/u/div/nz/lc/sup={metrics['step_viols']}/{metrics['u_bound_viols']}/"
        f"{metrics['div_viols']}/{metrics['nonzero_viols']}/{metrics['lc_viols']}/{metrics['supermart_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"C_univ={metrics['c_universal']} | p1_G={metrics['min_p1_G_global']}"
    )
    rows = [
        [
            r["B"],
            r["k"],
            r["H0"],
            r["tested"],
            r["supermart_viols"],
            r["uncond_viols"],
            r["min_p1_G"],
            r["p_escape_G"],
            r["min_R_G"],
            r["max_Phi_wrap"],
        ]
        for r in metrics["vertex_loud"]["wrap_rows"]
    ]
    print(_format_table(["B", "k", "H0", "tested", "sup_v", "unc_v", "p1_G", "p_esc", "min_RG", "max_Phi"], rows))


def _print_lab_carry_unwrap(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core #586: CarryQuotientUnwrapProbe "
        f"(inj/mono/wrap/tail/step={metrics['inj_viols']}/{metrics['mono_viols']}/"
        f"{metrics['wrap_id_viols']}/{metrics['tail_viols']}/{metrics['step_cong_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"Foil2_sep={metrics['foil2_separated']} | p1_tube={metrics['min_p1_tube_global']}"
    )
    rows = [
        [
            r["B"],
            r["k"],
            r["exhaustive_fibres"],
            r["wrap_id_viols"],
            r["coll_bound_viols"],
            r["tail_viols"],
            r["step_cong_viols"],
            r["max_wrap_lin_ratio"],
            r["mean_coll_lin"],
        ]
        for r in metrics["carry_unwrap"]["rows"]
    ]
    print(_format_table(["B", "k", "exh", "wrap_v", "coll_v", "tail_v", "step_v", "max_rat", "mean_Coll_lin"], rows))


def _print_lab_ballot_trapezoid(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core #585: BallotSwapTrapezoidProbe "
        f"(incl/pin/fac/col_v={metrics['incl_viols']}/{metrics['pin_viols']}/"
        f"{metrics['fac_viols']}/{metrics['collinearity_mult_violations']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"Foil2_sep={metrics['foil2_separated']} | p1_floor={metrics['p1_floor_ok']}"
    )
    b_rows = [
        [
            r["P"],
            r["B"],
            r["M"],
            r["prob_H_ge_2"],
            r["min_p1_interior"],
            r["max_ub_ballot"],
            r["min_loud_ballot"],
        ]
        for r in metrics["conditioned_bridge"]["rows"]
    ]
    print(_format_table(["P", "B", "M", "P(H>=2)", "min_p1", "max_ub", "min_loud"], b_rows))


def _print_lab_bohr_3block(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core Attack: ThreeBlockHybridBohrProbe "
        f"(alg/zw/qr/col viols={metrics['alg_violations']}/{metrics['zero_wrap_violations']}/"
        f"{metrics['qr_injectivity_violations']}/{metrics['collinearity_violations']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"h0_beats={metrics['h0_top_beats_tau_crit']} | h_shift_clean={metrics['h_shift_clean']}"
    )
    fib_rows = [
        [
            r["B1"],
            r["a1"],
            r["unconstrained_card"],
            r["unconstrained_fiber"],
            r["unconstrained_max_mult"],
            r["strict_ballot_card"],
            r["strict_ballot_fiber"],
            r["strict_ballot_max_mult"],
        ]
        for r in metrics["fiber_audit"]["rows"]
    ]
    print(_format_table(["B1", "a1", "|W1|", "fib_W1", "max_W1", "|C1|", "fib_C1", "max_C1"], fib_rows))
    print()
    blk_rows = [
        [
            r["B"],
            "-".join(str(x) for x in r["split"]),
            r["k"],
            r["alg_violations"],
            r["zero_wrap_violations"],
            r["h0_max_prod23_sq"],
            r["h0_linf_proxy"],
            r["weighted_lift_sum"],
            r["adv_cone_weighted"],
            r["tau_crit_cap"],
        ]
        for r in metrics["three_block_collatz_rows"]
    ]
    print(
        _format_table(
            ["B", "split", "k", "alg_v", "zw_v", "max_p23", "h0_linf", "w_lift", "adv_cone", "tau_cap"],
            blk_rows,
        )
    )


def _print_lab_upward_chain(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Avenue 2: UpwardChainProbe (mod4_viols={metrics['mod4_lock_violations']}, "
        f"21B_exits={metrics['wu_21B_upward_exits_B_le_12']}) ==="
    )
    print(f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']}")
    rows = tuple(
        [
            r["B"],
            r["mult"],
            r["maps"]["collatz_3x+1"]["count_1shell"],
            r["maps"]["collatz_3x+1"]["count_2shell"],
            r["maps"]["collatz_3x+1"]["exp_2shell"],
            r["maps"]["foil1a_3x-1"]["exp_2shell"],
            r["maps"]["foil2_5x+1"]["exp_2shell"],
            r["maps"]["collatz_3x+1"]["mean_lag_steps"],
        ]
        for r in metrics["rows"]
    )
    print(_format_table(["B", "mult", "U1(3x+1)", "U2(3x+1)", "exp2(3+)", "exp2(3-)", "exp2(5+)", "mean_lag"], rows))
    if metrics["kill_reason"]:
        print(f"Diagnosis: {metrics['kill_reason']}")


def _print_lab_quotient_chain(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Avenue 3: QuotientChainProbe (rec/lte/seg viols="
        f"{metrics['recurrence_violations']}/{metrics['lte_v3_violations']}/{metrics['segment_bound_violations']}, "
        f"census_hits={metrics['exhaustive_census_hits']}) ==="
    )
    print(f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | FoilGate={metrics['foil_gate_verdict']}")
    c_rows = tuple(
        [r["B"], r["seeds_checked"], r["s_max"], r["supercritical_periodic_hits"], r["max_periodic_tail_match_frac"]]
        for r in metrics["census_rows"]
    )
    print(_format_table(["B", "seeds", "S_max", "hits", "max_tail_match"], c_rows))


def _print_lab_base32(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Avenue 4: Base32NumerationProbe (alg_viols={metrics['algebraic_law_violations']}) ==="
    )
    print(f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']}")
    rows = tuple(
        [
            r["B"],
            r["surv_3x+1"]["p1"],
            r["random_odd"]["p1"],
            r["surv_3x-1"]["p1"],
            r["surv_5x+1"]["p1"],
            r["max_digit_freq_gap_vs_rand"],
            r["max_digit_freq_gap_vs_3x-1"],
        ]
        for r in metrics["rows"]
    )
    print(_format_table(["B", "p1(3x+1)", "p1(rand)", "p1(3x-1)", "p1(5x+1)", "gap_rand", "gap_3x-1"], rows))
    if metrics["kill_reason"]:
        print(f"Diagnosis: {metrics['kill_reason']}")


def build_parser() -> argparse.ArgumentParser:
    """Create the argument parser for the CBR CLI."""
    parser = argparse.ArgumentParser(
        prog="cbr.py",
        description="Carry-Ballot-Reciprocity (CBR): easy-to-use Collatz research workbench.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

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
    p_fl1.add_argument(
        "--lengths",
        type=str,
        default="8,10,12,14,16",
        help="Comma-separated word lengths L (<= 18)",
    )
    p_fl1.add_argument(
        "--box-bits",
        type=str,
        default="2,3,4",
        help="Comma-separated dyadic box bit widths B",
    )
    p_fl1.add_argument("--json", action="store_true", help="Emit JSON")

    p_dr = sub.add_parser(
        "dual-reciprocity",
        help="Verify Zero-Wrap Two-Prime Reciprocity (#564) and Uncoupled Cushion Barrier (DE-0199)",
    )
    p_dr.add_argument("--full-max-L", type=int, default=12, help="Max L for full 2^L zero-wrap check (<= 16)")
    p_dr.add_argument(
        "--lengths",
        type=str,
        default="10,12,14,16",
        help="Comma-separated strict ballot word lengths L (<= 18)",
    )
    p_dr.add_argument(
        "--split-bits",
        type=str,
        default="2,3,4",
        help="Comma-separated dyadic shell indices B for prefix-suffix splits",
    )
    p_dr.add_argument("--json", action="store_true", help="Emit JSON")

    p_ss = sub.add_parser(
        "stepping-stones",
        help="Run Phase-3 stepping-stone probes (Units 1-3 ANF degree, sub-horizon ghosts, offset dominance)",
    )
    p_ss.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab = sub.add_parser(
        "lab",
        help="Run Layers 5-7 SymPy Wall 1 OOP lab subcommands",
    )
    lab_sub = p_lab.add_subparsers(dest="lab_command", required=True)

    p_lab_sym = lab_sub.add_parser("symbolic", help="Run Direction 1 homogeneity & shifted-defect symbolic probe")
    p_lab_sym.add_argument("--runs", type=str, default="2,2,3", help="Comma-separated alternating run lengths")
    p_lab_sym.add_argument("--seed", type=int, default=42, help="Seed for numeric homogeneity samples")
    p_lab_sym.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_foil = lab_sub.add_parser("foil-screen", help="Screen reference Wall 1 hypotheses through 5-Foil FoilGate")
    p_lab_foil.add_argument("--bits", type=str, default="6,8,10", help="Comma-separated Foil 1b shell bit widths")
    p_lab_foil.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_det = lab_sub.add_parser("det-rank", help="Run Direction 2 DeterminantRankProbe against matched controls")
    p_lab_det.add_argument("--bits", type=str, default="6,8,10", help="Comma-separated shell bit widths")
    p_lab_det.add_argument("--max-degree", type=int, default=5, help="Maximum polynomial degree")
    p_lab_det.add_argument("--include-pow3", action="store_true", help="Include 3^m1 as 4th coordinate")
    p_lab_det.add_argument("--live-core-only", action="store_true", help="Restrict to 4t+3 live-core seeds")
    p_lab_det.add_argument("--mod-bits", type=int, default=16, help="2-adic modular rank bit width")
    p_lab_det.add_argument("--seed", type=int, default=42, help="Deterministic seed for random control")
    p_lab_det.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_ghost = lab_sub.add_parser("ghost-scan", help="Run Direction 3 multi-run supercritical GhostScanProbe")
    p_lab_ghost.add_argument("--bits", type=str, default="2,3,4", help="Comma-separated target shell bit widths")
    p_lab_ghost.add_argument("--k-runs", type=str, default="1,2,3", help="Comma-separated zero-run counts k")
    p_lab_ghost.add_argument("--exhaustive-cap", type=int, default=35000, help="Max C(S, 2k+1) for exhaustive regime")
    p_lab_ghost.add_argument("--sample-size", type=int, default=4000, help="Sample size beyond exhaustive cap")
    p_lab_ghost.add_argument("--exhaustive-only", action="store_true", help="Disable sampling beyond cap")
    p_lab_ghost.add_argument("--strict-ballot-only", action="store_true", help="Filter to strict ballot words")
    p_lab_ghost.add_argument("--seed", type=int, default=42, help="Deterministic sampling seed")
    p_lab_ghost.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_mc = lab_sub.add_parser("multi-cut", help="Run Stage 1 Track A multi-cut divisibility & k=5,6 saturation probe")
    p_lab_mc.add_argument("--bits", type=str, default="2,3,4,5,6", help="Comma-separated target shell bit widths")
    p_lab_mc.add_argument("--k-max", type=int, default=6, help="Maximum zero-run count k for saturation scan")
    p_lab_mc.add_argument("--samples", type=int, default=3000, help="Saturation samples across B values")
    p_lab_mc.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_lab_mc.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_dv = lab_sub.add_parser("det-val", help="Run Stage 2 Track B 2-adic/3-adic determinant valuation probe")
    p_lab_dv.add_argument("--bits", type=str, default="6,8,10,12", help="Comma-separated target shell bit widths")
    p_lab_dv.add_argument("--max-points", type=int, default=10, help="Max cluster points per Vandermonde square submatrix")
    p_lab_dv.add_argument("--degree", type=int, default=2, help="Monomial basis degree")
    p_lab_dv.add_argument("--mod-ball-bits", type=int, default=4, help="Congruence ball 2-adic bit depth")
    p_lab_dv.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_lab_dv.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_qs = lab_sub.add_parser("quiet-slabs", help="Run Stage 2 Track C Bohr quiet-slab cofactor & radical probe")
    p_lab_qs.add_argument("--bits", type=str, default="20,40,60,80,100", help="Comma-separated shell bit widths")
    p_lab_qs.add_argument("--xi", type=str, default="1,5,7,11,25", help="Comma-separated Bohr frequencies xi")
    p_lab_qs.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_lab_qs.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_bl2 = lab_sub.add_parser("bohr-l2", help="Run Avenue 1 L^2 Bohr sieve & 2-block 3-adic convolution probe")
    p_lab_bl2.add_argument("--bits", type=str, default="20,40,60,80,100", help="Part A DP shell bit widths")
    p_lab_bl2.add_argument("--conv-bits", type=str, default="10,12,14", help="Part B 2-block convolution bit widths")
    p_lab_bl2.add_argument("--unbounded-xi", action="store_true", help="Scan full 1 <= xi < 2^(2k) without cap")
    p_lab_bl2.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_lab_bl2.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_b3 = lab_sub.add_parser(
        "bohr-3block",
        help="Run 3-block hybrid C1 x W2 x W3 Bohr zero-wrap, DE-0208 fibre, h!=0 shift & collinearity audit",
    )
    p_lab_b3.add_argument("--max-bits", type=int, default=27, help="Maximum total bit width B in default 3-block ladder")
    p_lab_b3.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_lab_b3.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_bt = lab_sub.add_parser(
        "ballot-trapezoid",
        help="Run #585 even-step ballot swap-hypercube, discrete trapezoid transfer, & conditioned bridge audit",
    )
    p_lab_bt.add_argument("--max-p", type=int, default=50, help="Maximum pair count P for conditioned bridge DP")
    p_lab_bt.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_lab_bt.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_cu = lab_sub.add_parser(
        "carry-unwrap",
        help="Run #586 carry-quotient unwrap, ballot monotonicity, & effective two-log audit",
    )
    p_lab_cu.add_argument("--max-bits", type=int, default=60, help="Maximum bit width B for carry unwrap & DP")
    p_lab_cu.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_lab_cu.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_fl = lab_sub.add_parser(
        "farey-loud",
        help="Run #587 universal Farey-lifting lock, ballot log-concavity, & vertex-loud supermartingale audit",
    )
    p_lab_fl.add_argument("--max-bits", type=int, default=60, help="Maximum bit width B for Farey-loud checks")
    p_lab_fl.add_argument("--c-thresh", type=int, default=1067, help="Universal quiet-slab constant C")
    p_lab_fl.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_lab_fl.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_vb = lab_sub.add_parser(
        "vertical-base3",
        help="Run #588 2D vertical recurrence, base-3 zero-block lock, & log-concave corridor audit",
    )
    p_lab_vb.add_argument("--max-bits", type=int, default=60, help="Maximum bit width B for 2D vertical checks")
    p_lab_vb.add_argument("--c-thresh", type=int, default=16, help="2-step vertical quiet threshold C")
    p_lab_vb.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_lab_vb.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_tr = lab_sub.add_parser(
        "three-regime",
        help="Run #589 100%-frequency 3-regime 2D partition, K(s,j) invariant, & 2x2 collinearity audit",
    )
    p_lab_tr.add_argument("--max-bits", type=int, default=72, help="Maximum bit width B for 3-regime checks")
    p_lab_tr.add_argument("--c-shell", type=int, default=24, help="Bohr shell threshold C_shell (C_quiet = 4*C_shell)")
    p_lab_tr.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_lab_tr.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_tt = lab_sub.add_parser(
        "twin-transducer",
        help="Run #590 2D carry transducer, Pythagorean twin pairing, gap-K persistence, & Jensen barrier audit",
    )
    p_lab_tt.add_argument("--max-bits", type=int, default=72, help="Maximum bit width B for twin/gap-K checks")
    p_lab_tt.add_argument("--c-shell", type=int, default=24, help="Bohr shell threshold C_shell")
    p_lab_tt.add_argument("--c-gap2", type=int, default=194, help="Gap-2 K-persistence threshold C_gap2")
    p_lab_tt.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_lab_tt.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_cd = lab_sub.add_parser(
        "coset-diamond",
        help="Run #591 2^m-coset cyclotomic Z_half collapse, L-bit complex diamond, & |cos| barrier audit",
    )
    p_lab_cd.add_argument("--max-bits", type=int, default=96, help="Maximum bit width B for coset checks")
    p_lab_cd.add_argument("--max-diamond-bits", type=int, default=32, help="Maximum bit width B for diamond checks")
    p_lab_cd.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_lab_cd.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_uc = lab_sub.add_parser("upward-chain", help="Run Avenue 2 inter-shell upward-exit chain probe")
    p_lab_uc.add_argument("--bits", type=str, default="6,8,10,12,14", help="Comma-separated shell bit widths")
    p_lab_uc.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_lab_uc.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_qc = lab_sub.add_parser("quotient-chain", help="Run Avenue 3 odd-quotient recurrence & exhaustive census")
    p_lab_qc.add_argument("--bits", type=str, default="2,3,4,5,6,7,8,9,10,11,12", help="Exhaustive census shell bit widths")
    p_lab_qc.add_argument("--drift-bits", type=int, default=10, help="Shell bit width for drift & peak check")
    p_lab_qc.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_lab_qc.add_argument("--json", action="store_true", help="Emit JSON")

    p_lab_b32 = lab_sub.add_parser("base32", help="Run Avenue 4 AFS base-3/2 numeration probe")
    p_lab_b32.add_argument("--bits", type=str, default="8,10,12", help="Comma-separated shell bit widths")
    p_lab_b32.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_lab_b32.add_argument("--json", action="store_true", help="Emit JSON")

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entrypoint."""
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.command == "orbit":
        res = analyse_orbit(args.n, max_steps=args.max_steps)
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            _print_orbit(res, limit=args.max_rows)
    elif args.command == "carry-scan":
        res = scan_carry_filtration(bits=args.bits, max_r=args.max_r)
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            _print_carry_scan(res)
    elif args.command == "walsh":
        res = signed_walsh_spectrum(bits=args.bits, steps=args.steps, r=args.r)
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            _print_walsh(res)
    elif args.command == "sturmian":
        res = analyse_sturmian_defect(
            S=args.S, m=args.m, max_defect=args.max_defect, sample_limit=args.sample_limit
        )
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            _print_sturmian(res)
    elif args.command == "witt":
        res = analyse_witt_quotients(S=args.S, m=args.m, max_words=args.max_words)
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            _print_witt(res)
    elif args.command == "report":
        res = run_unified_report(bits=args.bits, max_r=args.max_r, S=args.S, m=args.m)
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            _print_report(res)
    elif args.command == "carry-phase":
        res = scan_carry_phase_diagram(
            bits=args.bits, max_r=args.max_r, max_steps=args.max_steps, map_name=args.map_name
        )
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            _print_carry_phase(res)
    elif args.command == "foil-diff":
        res = compare_foil_walsh_and_carries(bits=args.bits, steps=args.steps, max_r=args.max_r)
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            _print_foil_diff(res)
    elif args.command == "seam2b-carry":
        res = analyse_seam2b_carry_coupling(
            S=args.S, m=args.m, max_words=args.max_words, k_bits=args.k_bits
        )
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            _print_seam2b_carry(res)
    elif args.command == "lit-probes":
        res = run_all_literature_probes(
            t3_bits=args.t3_bits,
            t5_bits=args.t5_bits,
            gowers_bits=args.gowers_bits,
            seam_max_words=args.seam_max_words,
        )
        print(json.dumps(res, indent=2))
    elif args.command == "sign-asymmetric":
        res = run_sign_asymmetric_probes(
            bits_list=tuple(args.bits),
            u3_max_bits=args.u3_max_bits,
            max_words=args.max_words,
        )
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            _print_sign_asymmetric(res)
    elif args.command == "superlog-lattice":
        res = run_superlog_and_lattice_probes(
            bits_list=tuple(args.bits),
            multipliers=tuple(args.multipliers),
            k_values=tuple(args.k_values),
            max_words=args.max_words,
        )
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            _print_superlog_lattice(res)
    elif args.command == "wall1-probes":
        res = run_all_wall1_disjointness_probes(
            max_bits=args.max_bits,
            seam_max_words=args.seam_max_words,
        )
        print(json.dumps(res, indent=2))
    elif args.command == "fourier-l1":
        lengths = tuple(int(x.strip()) for x in args.lengths.split(",") if x.strip())
        box_bits = tuple(int(x.strip()) for x in args.box_bits.split(",") if x.strip())
        res = run_fourier_l1_probes(word_lengths=lengths, box_bits_list=box_bits)
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            _print_fourier_l1(res)
    elif args.command == "dual-reciprocity":
        lengths = tuple(int(x.strip()) for x in args.lengths.split(",") if x.strip())
        split_bits = tuple(int(x.strip()) for x in args.split_bits.split(",") if x.strip())
        res = run_dual_reciprocity_probes(
            full_word_max_L=args.full_max_L,
            ballot_word_lengths=lengths,
            split_B_list=split_bits,
        )
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            _print_dual_reciprocity(res)
    elif args.command == "stepping-stones":
        res = run_all_stepping_stone_probes()
        print(json.dumps(res, indent=2))
    elif args.command == "lab":
        if args.lab_command == "symbolic":
            runs = _parse_int_csv(args.runs)
            out = HomogeneityProbe().run(
                HomogeneityProbeConfig(seed=args.seed, symbolic_runs=runs)
            ).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_symbolic(out)
        elif args.lab_command == "foil-screen":
            out = run_default_foil_suite(bits_list=_parse_int_csv(args.bits))
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_foil_screen(out)
        elif args.lab_command == "det-rank":
            cfg = DeterminantRankConfig(
                bits_list=_parse_int_csv(args.bits),
                max_degree=args.max_degree,
                seed=args.seed,
                include_pow3=args.include_pow3,
                mod_bits=args.mod_bits,
                live_core_only=args.live_core_only,
            )
            out = DeterminantRankProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_det_rank(out)
        elif args.lab_command == "ghost-scan":
            cfg = GhostScanConfig(
                bits_list=_parse_int_csv(args.bits),
                k_runs_list=_parse_int_csv(args.k_runs),
                exhaustive_cap=args.exhaustive_cap,
                sample_size=args.sample_size,
                seed=args.seed,
                exhaustive_only=args.exhaustive_only,
                strict_ballot_only=args.strict_ballot_only,
            )
            out = GhostScanProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_ghost_scan(out)
        elif args.lab_command == "multi-cut":
            cfg = MultiCutTowerConfig(
                bits_list=_parse_int_csv(args.bits),
                k_max=args.k_max,
                saturation_samples=args.samples,
                seed=args.seed,
            )
            out = MultiCutTowerProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_multi_cut(out)
        elif args.lab_command == "det-val":
            cfg = DeterminantValuationConfig(
                bits_list=_parse_int_csv(args.bits),
                max_points=args.max_points,
                degree=args.degree,
                mod_ball_bits=args.mod_ball_bits,
                seed=args.seed,
            )
            out = TwoAdicDeterminantValuationProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_det_val(out)
        elif args.lab_command == "quiet-slabs":
            cfg = QuietSlabConfig(
                bits_list=_parse_int_csv(args.bits),
                xi_candidates=_parse_int_csv(args.xi),
                seed=args.seed,
            )
            out = QuietSlabCofactorProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_quiet_slabs(out)
        elif args.lab_command == "bohr-l2":
            cfg = BohrL2SieveConfig(
                bits_list=_parse_int_csv(args.bits),
                conv_bits_list=_parse_int_csv(args.conv_bits),
                unbounded_xi=args.unbounded_xi,
                seed=args.seed,
            )
            out = BohrL2SieveProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_bohr_l2(out)
        elif args.lab_command == "bohr-3block":
            base_cfgs = ThreeBlockHybridBohrConfig().configs
            filtered_cfgs = tuple(c for c in base_cfgs if c[0] <= args.max_bits)
            cfg = ThreeBlockHybridBohrConfig(
                configs=filtered_cfgs if filtered_cfgs else base_cfgs[:1],
                fiber_bits=tuple(b for b in (6, 8, 10, 12, 14, 16) if b <= max(6, args.max_bits - 6)),
                seed=args.seed,
            )
            out = ThreeBlockHybridBohrProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_bohr_3block(out)
        elif args.lab_command == "ballot-trapezoid":
            base_p = BallotSwapTrapezoidConfig().p_bridge_list
            p_bridge = tuple(p for p in base_p if p <= args.max_p)
            cfg = BallotSwapTrapezoidConfig(
                p_bridge_list=p_bridge if p_bridge else base_p[:2],
                seed=args.seed,
            )
            out = BallotSwapTrapezoidProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_ballot_trapezoid(out)
        elif args.lab_command == "carry-unwrap":
            cfg = CarryQuotientUnwrapConfig(
                max_bits=args.max_bits,
                seed=args.seed,
            )
            out = CarryQuotientUnwrapProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_carry_unwrap(out)
        elif args.lab_command == "farey-loud":
            cfg = FareyVertexLoudConfig(
                max_bits=args.max_bits,
                c_thresh=args.c_thresh,
                seed=args.seed,
            )
            out = FareyVertexLoudProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_farey_loud(out)
        elif args.lab_command == "vertical-base3":
            cfg = VerticalBase3CorridorConfig(
                max_bits=args.max_bits,
                c_thresh=args.c_thresh,
                seed=args.seed,
            )
            out = VerticalBase3CorridorProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_vertical_base3(out)
        elif args.lab_command == "three-regime":
            cfg = ThreeRegimeKInvariantConfig(
                max_bits=args.max_bits,
                c_shell=args.c_shell,
                seed=args.seed,
            )
            out = ThreeRegimeKInvariantProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_three_regime(out)
        elif args.lab_command == "twin-transducer":
            cfg = TransducerTwinGapKConfig(
                max_bits=args.max_bits,
                c_shell=args.c_shell,
                c_gap2=args.c_gap2,
                seed=args.seed,
            )
            out = TransducerTwinGapKProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_twin_transducer(out)
        elif args.lab_command == "coset-diamond":
            cfg = CosetComplexDiamondConfig(
                max_bits=args.max_bits,
                max_diamond_bits=args.max_diamond_bits,
                seed=args.seed,
            )
            out = CosetComplexDiamondProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_coset_diamond(out)
        elif args.lab_command == "upward-chain":
            cfg = UpwardChainConfig(
                bits_list=_parse_int_csv(args.bits),
                seed=args.seed,
            )
            out = UpwardChainProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_upward_chain(out)
        elif args.lab_command == "quotient-chain":
            cfg = QuotientChainConfig(
                census_bits_list=_parse_int_csv(args.bits),
                drift_bits=args.drift_bits,
                seed=args.seed,
            )
            out = QuotientChainProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_quotient_chain(out)
        elif args.lab_command == "base32":
            cfg = Base32Config(
                bits_list=_parse_int_csv(args.bits),
                seed=args.seed,
            )
            out = Base32NumerationProbe().run(cfg).to_dict()
            if args.json:
                print(json.dumps(out, indent=2))
            else:
                _print_lab_base32(out)
    return 0
