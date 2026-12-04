#!/usr/bin/env python3
"""Scanner P4: Two-Stage Phase-0 Adaptive Control Calibration & Portfolio Tournament.

Stage 0A enforces 100% acceptance on positive integer controls ({1}, 27, 31, 35655) and
100% rejection on Foils F1/F2 under 3n+1, rational phantoms wEvader65/(84, 53)/(485, 306),
plus exact combinatorial verification that (8, 5) (C(8, 5) = 56) has zero non-trivial integer
divisible parity-mismatch ghosts (G3-a = empty).

Stage 0B aggregates R1-R3 and P1-P3 outputs across parameter tuples (A, alpha, B, N),
ranks surviving configurations by spectral and dual margin, and persists
`run_phase0_adaptive_tournament_summary.json`.

Strictly zero `for`, `while`, or comprehension/generator AST nodes.
"""

from __future__ import annotations

import ast
import itertools
import json
import pathlib
from typing import Any


SIM_DIR: pathlib.Path = pathlib.Path(__file__).resolve().parent
REPO_ROOT: pathlib.Path = SIM_DIR.parent.parent
RUST_OUT: pathlib.Path = REPO_ROOT / "invariant-discovery-lab" / "rust_sieve" / "output"


def assert_ast_loop_free(py_path: pathlib.Path) -> int:
    """Assert zero imperative loops or comprehensions in AST."""
    forbidden = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    violations = tuple(filter(lambda node: isinstance(node, forbidden), ast.walk(tree)))
    assert not violations, f"AST loop violations in {py_path.name}: {violations}"
    return 0


def load_json(path: pathlib.Path) -> dict[str, Any]:
    """Read UTF-8 JSON file into a dictionary."""
    return json.loads(path.read_text(encoding="utf-8"))


def verify_8_5_divisible_ghost_empty() -> tuple[int, int]:
    """Count all C(8, 5) = 56 cycles with (2^8 - 3^5) | C(w) and x_0 > 2 (must be 0)."""
    d_val = (1 << 8) - (3 ** 5)
    all_combs = tuple(itertools.combinations(range(8), 5))

    def c_of(idxs: tuple[int, ...]) -> int:
        return sum(map(lambda ri: (3 ** (4 - ri[0])) * (1 << ri[1]), enumerate(idxs)))

    nontrivial_hits = tuple(
        filter(lambda c: c % d_val == 0 and (c // d_val) > 2, map(c_of, all_combs))
    )
    return (len(all_combs), len(nontrivial_hits))


def run_scanner() -> dict[str, Any]:
    """Execute Stage 0A calibration and Stage 0B portfolio tournament."""
    r1 = load_json(RUST_OUT / "r1_frey_biradix_cg_summary.json")
    r2 = load_json(RUST_OUT / "r2_cantor_intersection_summary.json")
    r3 = load_json(RUST_OUT / "r3_scrambled_sniper_summary.json")
    p1 = load_json(SIM_DIR / "scan_frey_mahler_multiroot_gram_summary.json")
    p2 = load_json(SIM_DIR / "scan_post_exhaustion_carry_spectrum_summary.json")
    p3 = load_json(SIM_DIR / "scan_excursion_lorenz_return_pinch_summary.json")

    verdicts = dict(map(lambda rep: (rep["name"], rep["verdict"]), r1["reports"]))
    pos_controls = (
        "ctrl_open_x0_27_rlt",
        "ctrl_open_x0_31_rlt",
        "ctrl_open_x0_35655_rlt",
        "ctrl_trivial_1_rlt",
        "gate_g1_f2_d5_x0_19_native",
        "gate_g1_f1_d_m1_x0_5_native",
    )
    neg_targets = (
        "wEvader65_rlt",
        "evader_84_53_rlt",
        "convergent_485_306_rlt",
        "gate_g1_f2_d5_under_3np1",
        "gate_g1_f1_d_m1_x0_17_under_3np1",
    )
    pos_ok = all(map(lambda k: verdicts.get(k) == "UniformPhantomFeasible", pos_controls))
    neg_ok = all(map(lambda k: verdicts.get(k) == "UniformUnsat", neg_targets))
    total_8_5, g3a_8_5_hits = verify_8_5_divisible_ghost_empty()

    stage0a_passed = bool(
        pos_ok
        and neg_ok
        and r1["all_checks_passed"] is True
        and total_8_5 == 56
        and g3a_8_5_hits == 0
        and r2["total_closed_loop_survivors"] == 0
        and r3["total_integer_hits"] == 0
    )
    assert stage0a_passed, (
        f"Stage 0A control calibration failed: pos_ok={pos_ok}, neg_ok={neg_ok}, "
        f"g3a_8_5_hits={g3a_8_5_hits}"
    )

    spec_map = dict(
        map(lambda s: ((s["B"], s["N"]), s["spectral_gap"]), p2["joint_transfer_spectra"])
    )
    ev65_resid = float(p1["multiroot_gram_benchmarks"][-1]["low_deg_q_rel_residual"])
    max_t_ratio = float(p3["odd_scan_below_100k"]["max_t_over_log2_x0"])

    grid = tuple(itertools.product((16, 18, 20), (0.30, 0.33, 0.40), ((6, 3), (8, 3))))

    def score_tuple(cfg: tuple[int, float, tuple[int, int]]) -> dict[str, Any]:
        a_exp, alpha, (b_bits, n_mod) = cfg
        gap = float(spec_map[(b_bits, n_mod)])
        excursion_margin = float(a_exp - 15) / max(1.0, alpha * 10.0)
        composite = round(gap + 0.1 * ev65_resid + 0.05 * excursion_margin, 6)
        return {
            "A": a_exp,
            "alpha": alpha,
            "B": b_bits,
            "N": n_mod,
            "spectral_gap": gap,
            "p1_ev65_resid": ev65_resid,
            "p3_max_t_ratio": max_t_ratio,
            "composite_margin": composite,
        }

    ranked = sorted(map(score_tuple, grid), key=lambda row: row["composite_margin"], reverse=True)
    summary: dict[str, Any] = {
        "scanner": "P4_run_phase0_adaptive_tournament",
        "ast_loop_violations": assert_ast_loop_free(pathlib.Path(__file__).resolve()),
        "stage0a": {
            "positive_controls_passed": pos_ok,
            "negative_targets_passed": neg_ok,
            "comb_8_5_total": total_8_5,
            "g3a_8_5_divisible_ghost_hits": g3a_8_5_hits,
            "r2_closed_loop_survivors": r2["total_closed_loop_survivors"],
            "r3_integer_hits": r3["total_integer_hits"],
            "passed": stage0a_passed,
        },
        "stage0b_portfolio_count": len(ranked),
        "stage0b_top_config": ranked[0],
        "stage0b_ranked_portfolio": ranked[:6],
        "status": "PASSED",
    }
    out_path = SIM_DIR / "run_phase0_adaptive_tournament_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


if __name__ == "__main__":
    res = run_scanner()
    print(
        f"P4_TOURNAMENT_PASSED: stage0a={res['stage0a']['passed']}, "
        f"configs={res['stage0b_portfolio_count']}, "
        f"top_margin={res['stage0b_top_config']['composite_margin']}"
    )
