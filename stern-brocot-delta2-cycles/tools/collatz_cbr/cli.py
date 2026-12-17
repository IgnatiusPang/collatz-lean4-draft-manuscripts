"""Command-line interface for the Carry-Ballot-Reciprocity (CBR) Collatz toolset."""

from __future__ import annotations

import argparse
import json
from typing import Dict, List, Sequence

from . import run_unified_report
from .carry import scan_carry_filtration
from .core import analyse_orbit
from .reciprocity import analyse_sturmian_defect, analyse_witt_quotients
from .walsh import signed_walsh_spectrum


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
    return 0
