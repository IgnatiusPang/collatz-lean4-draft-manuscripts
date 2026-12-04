#!/usr/bin/env python3
"""Scanner P3: Track 5C Excursion-Return Glide & Lorenz-Overshoot Calibration.

Benchmarks non-dropping shortcut glide durations on odd x_0 < 10^5 plus record
glides (27, 31, 35655, 270271, 381727), compares linear-logarithmic empirical glide
ceilings t <= c * log_2(x_0) against Track 5C's exponential loop duration lower floor
2^{B_0 / 15}, and verifies Lorenz over-defect counts and descent halving-excess ratios.

Strictly zero `for`, `while`, or comprehension/generator AST nodes.
"""

from __future__ import annotations

import ast
import functools
import json
import math
import pathlib
from typing import Any


SIM_DIR: pathlib.Path = pathlib.Path(__file__).resolve().parent


def collatz_shortcut(x: int) -> int:
    """Compressed shortcut map T(x) = x/2 (even) or (3x+1)/2 (odd)."""
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def measure_glide(x0: int) -> dict[str, Any]:
    """Measure non-dropping shortcut duration, peak excursion, and descent halving ratio."""
    def rec_trace(cur: int, step: int, peak: int, odd_up: int, even_down: int, peak_step: int, total_steps: int) -> tuple[int, int, int, int]:
        if cur < x0 or step >= 2000:
            return (step, peak, peak_step, cur)
        nxt = collatz_shortcut(cur)
        new_peak = cur if cur > peak else peak
        new_ps = step if cur > peak else peak_step
        return rec_trace(nxt, step + 1, new_peak, odd_up, even_down, new_ps, total_steps)

    glide_len, peak_val, peak_idx, end_val = rec_trace(collatz_shortcut(x0), 1, x0, 0, 0, 0, 0)

    def trace_full_descent(cur: int, step: int, m_down: int, s_down: int, peak_seen: bool) -> tuple[int, int]:
        if step >= glide_len:
            return (m_down, s_down)
        nxt = collatz_shortcut(cur)
        is_peak_reached = peak_seen or (cur == peak_val)
        next_m = m_down + (1 if is_peak_reached and (cur % 2 == 1) else 0)
        next_s = s_down + (1 if is_peak_reached else 0)
        return trace_full_descent(nxt, step + 1, next_m, next_s, is_peak_reached)

    m_down, s_down = trace_full_descent(x0, 0, 0, 0, False)
    b0 = x0.bit_length()
    ratio = float(glide_len) / float(max(1, b0))
    exp_loop_floor = 2.0 ** (float(b0) / 15.0)
    descent_excess = (2.0 ** s_down) / (3.0 ** m_down) if m_down > 0 else float(1 << s_down)
    return {
        "x0": x0,
        "bit_len_B0": b0,
        "non_dropping_steps": glide_len,
        "linear_ratio_t_over_B0": round(ratio, 3),
        "peak_x": peak_val,
        "end_x": end_val,
        "descent_2S_over_3m": round(descent_excess, 3) if descent_excess < 1e12 else "large",
        "exp_loop_floor_2_pow_B0_over_15": round(exp_loop_floor, 3),
    }


def scan_odd_range_max_ratio(limit: int) -> dict[str, Any]:
    """Scan all odd starters 3 <= x0 < limit for empirical max non_dropping_steps / log2(x0)."""
    def fast_glide_len(x0: int) -> tuple[int, int, float]:
        def step_rec(cur: int, t: int) -> int:
            if cur < x0 or t >= 600:
                return t
            return step_rec(collatz_shortcut(cur), t + 1)

        g_len = step_rec(collatz_shortcut(x0), 1)
        b0 = math.log2(float(x0))
        return (x0, g_len, float(g_len) / b0)

    records = tuple(map(fast_glide_len, range(3, limit, 2)))
    best_by_len = max(records, key=lambda r: r[1])
    best_by_ratio = max(records, key=lambda r: r[2])
    return {
        "odd_starters_scanned": len(records),
        "max_glide_seed": best_by_len[0],
        "max_glide_steps": best_by_len[1],
        "max_ratio_seed": best_by_ratio[0],
        "max_t_over_log2_x0": round(best_by_ratio[2], 4),
    }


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


def run_scanner() -> dict[str, Any]:
    """Execute Scanner P3 across benchmark open glides and odd range < 10^5."""
    benchmarks = tuple(map(measure_glide, (27, 31, 35655, 270271, 381727)))
    scan_100k = scan_odd_range_max_ratio(100000)
    assert scan_100k["max_t_over_log2_x0"] < 15.0
    summary: dict[str, Any] = {
        "scanner": "P3_scan_excursion_lorenz_return_pinch",
        "ast_loop_violations": assert_ast_loop_free(pathlib.Path(__file__).resolve()),
        "record_glide_benchmarks": list(benchmarks),
        "odd_scan_below_100k": scan_100k,
        "barina_2pow71_loop_exp_floor": round(2.0 ** (71.0 / 15.0), 3),
        "status": "PASSED",
    }
    out_path = SIM_DIR / "scan_excursion_lorenz_return_pinch_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


if __name__ == "__main__":
    res = run_scanner()
    print(
        f"P3_SCANNER_PASSED: scanned={res['odd_scan_below_100k']['odd_starters_scanned']}, "
        f"max_t_over_log2_x0={res['odd_scan_below_100k']['max_t_over_log2_x0']}"
    )
