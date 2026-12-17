"""Command-line interface for the Carry-Ballot-Reciprocity (CBR) Collatz toolset."""

from __future__ import annotations

import argparse
import json
from typing import Dict, List, Sequence

from . import run_unified_report
from .carry import scan_carry_filtration, scan_carry_phase_diagram
from .core import VALID_MAPS, analyse_orbit
from .reciprocity import (
    analyse_seam2b_carry_coupling,
    analyse_sturmian_defect,
    analyse_witt_quotients,
)
from .walsh import compare_foil_walsh_and_carries, signed_walsh_spectrum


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
    return 0
