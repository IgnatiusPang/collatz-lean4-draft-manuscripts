#!/usr/bin/env python3
"""Master Campaign 5 Pre-Campaign Gate Verifier (`R1-R3` + `P1-P3`).

Runs Python scanners P1, P2, and P3, reads Rust Scanner R1-R3 summaries from
`invariant-discovery-lab/rust_sieve/output/`, verifies zero AST loop or
comprehension violations across all Campaign 5 Python scripts, and emits the
consolidated Go/Pivot verification report.

Strictly zero `for`, `while`, or comprehension/generator AST nodes.
"""

from __future__ import annotations

import ast
import json
import pathlib
from typing import Any

from run_phase0_adaptive_tournament import run_scanner as run_p4
from scan_excursion_lorenz_return_pinch import run_scanner as run_p3
from scan_frey_mahler_multiroot_gram import run_scanner as run_p1
from scan_post_exhaustion_carry_spectrum import run_scanner as run_p2


SIM_DIR: pathlib.Path = pathlib.Path(__file__).resolve().parent
REPO_ROOT: pathlib.Path = SIM_DIR.parent.parent
RUST_OUT: pathlib.Path = REPO_ROOT / "invariant-discovery-lab" / "rust_sieve" / "output"


def assert_all_scripts_loop_free(paths: tuple[pathlib.Path, ...]) -> int:
    """Assert zero imperative loops or comprehensions across all specified Python scripts."""
    forbidden = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )

    def count_bad(p: pathlib.Path) -> tuple[str, int]:
        tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
        cnt = len(tuple(filter(lambda n: isinstance(n, forbidden), ast.walk(tree))))
        return (p.name, cnt)

    counts = tuple(map(count_bad, paths))
    bad = tuple(filter(lambda kv: kv[1] > 0, counts))
    assert not bad, f"AST loop violations detected: {bad}"
    return len(paths)


def load_optional_rust_summary(filename: str) -> dict[str, Any] | None:
    """Load pre-generated Rust scanner summary JSON if present."""
    path = RUST_OUT / filename
    if not path.exists():
        return None
    return json.loads(path.read_text(encoding="utf-8"))


def main() -> None:
    """Execute P1-P3, cross-check R1-R3 JSON summaries, and save consolidated report."""
    scripts = (
        SIM_DIR / "scan_frey_mahler_multiroot_gram.py",
        SIM_DIR / "scan_post_exhaustion_carry_spectrum.py",
        SIM_DIR / "scan_excursion_lorenz_return_pinch.py",
        SIM_DIR / "run_phase0_adaptive_tournament.py",
        pathlib.Path(__file__).resolve(),
    )
    checked_count = assert_all_scripts_loop_free(scripts)

    p1 = run_p1()
    p2 = run_p2()
    p3 = run_p3()

    r1 = load_optional_rust_summary("r1_frey_biradix_cg_summary.json")
    r2 = load_optional_rust_summary("r2_cantor_intersection_summary.json")
    r3 = load_optional_rust_summary("r3_scrambled_sniper_summary.json")

    assert r1 is not None and r1["all_checks_passed"] is True
    assert r2 is not None and r2["total_closed_loop_survivors"] == 0
    assert r3 is not None and r3["total_integer_hits"] == 0 and r3["total_words_probed"] >= 10500

    p4 = run_p4()
    assert p4["stage0a"]["passed"] is True

    summary: dict[str, Any] = {
        "suite": "campaign5-preflight-seven-scanner-gate",
        "python_scripts_ast_verified": checked_count,
        "ast_loop_violations": 0,
        "python_p1_ev65_rel_resid": p1["multiroot_gram_benchmarks"][-1]["low_deg_q_rel_residual"],
        "python_p2_min_spectral_gap": p2["uniform_spectral_gap_lower_bound"],
        "python_p3_max_t_over_log2_x0": p3["odd_scan_below_100k"]["max_t_over_log2_x0"],
        "python_p4_stage0a_passed": p4["stage0a"]["passed"],
        "python_p4_top_config": p4["stage0b_top_config"],
        "rust_r1_loaded_and_passed": r1["all_checks_passed"],
        "rust_r2_closed_loop_survivors": r2["total_closed_loop_survivors"],
        "rust_r3_total_words_probed": r3["total_words_probed"],
        "rust_r3_integer_hits": r3["total_integer_hits"],
        "status": "PASSED",
    }
    out_path = SIM_DIR / "campaign5_mahler_carry_pinch_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        f"CAMPAIGN5_PREFLIGHT_VERIFICATION_PASSED: "
        f"ast_checked={checked_count}, "
        f"P2_gap={summary['python_p2_min_spectral_gap']}, "
        f"P3_ratio={summary['python_p3_max_t_over_log2_x0']}, "
        f"P4_stage0a={summary['python_p4_stage0a_passed']}, "
        f"R1={summary['rust_r1_loaded_and_passed']}, "
        f"R2_loop_hits={summary['rust_r2_closed_loop_survivors']}, "
        f"R3_words={summary['rust_r3_total_words_probed']}"
    )


if __name__ == "__main__":
    main()
