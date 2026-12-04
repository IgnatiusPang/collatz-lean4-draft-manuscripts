#!/usr/bin/env python3
"""Scanner P2: Track 5B Post-Exhaustion Carry-Regeneration Spectrum & delta(c) > 1 Crossover.

Constructs exact Markov carry-regeneration joint transfer operators K_{B, N} on
odd ZMod(2^B) x ZMod(3^N) across (B, N) in {(4, 2), (6, 2), (6, 3), (8, 2), (8, 3)},
computes exact non-trivial second eigenvalue |lambda_2| and spectral gap 1 - |lambda_2|,
and scans active orbits (x_s > 1) on dyadic shells k in {12, 14, 16, 18} to calibrate
-log_2(P(sigma_active > c k)) / k across slope c.

Strictly zero `for`, `while`, or comprehension/generator AST nodes.
"""

from __future__ import annotations

import ast
import functools
import itertools
import json
import math
import pathlib
from typing import Any

import numpy as np


SIM_DIR: pathlib.Path = pathlib.Path(__file__).resolve().parent


def syr_step(x: int) -> int:
    """Single deterministic odd Syracuse step `(3x + 1) >> v_2(3x + 1)`."""
    v = 3 * x + 1
    return v >> ((v & -v).bit_length() - 1)


def joint_transfer_second_eigenvalue(b_bits: int, n_mod: int) -> dict[str, Any]:
    """Build exact joint transition matrix K_{B, N} on odd ZMod(2^B) x ZMod(3^N) and measure |lambda_2|."""
    m2 = 1 << b_bits
    m3 = 3 ** n_mod
    u_odds = tuple(range(1, m2, 2))
    states = tuple(itertools.product(u_odds, range(m3)))
    idx_map = dict(map(lambda iv: (iv[1], iv[0]), enumerate(states)))
    dim = len(states)
    inv2_3 = (m3 + 1) // 2
    per = 1 if n_mod == 0 else 2 * (3 ** (n_mod - 1))
    denom_fold = float((1 << per) - 1)

    p_mat = np.zeros((dim, dim), dtype=np.float64)

    def populate_col(col_idx: int) -> None:
        u_val, v_val = states[col_idx]
        val2 = (3 * u_val + 1) % m2
        if val2 != 0:
            k_step = (val2 & -val2).bit_length() - 1
            base_u = ((3 * u_val + 1) >> k_step) % (1 << (b_bits - k_step))
            v_nxt = ((3 * v_val + 1) * pow(inv2_3, k_step, m3)) % m3
            w_prob = 1.0 / float(1 << k_step)
            shift_base = b_bits - k_step

            def set_lift(lift: int) -> None:
                u_nxt = base_u + (lift << shift_base)
                row_idx = idx_map[(u_nxt, v_nxt)]
                p_mat[row_idx, col_idx] += w_prob

            tuple(map(set_lift, range(1 << k_step)))
        else:
            half_m2 = float(m2 // 2)

            def add_folded(r_mod: int) -> None:
                prob_r = float(1 << (per - 1 - r_mod)) / denom_fold
                k_eff = b_bits + r_mod
                v_nxt = ((3 * v_val + 1) * pow(inv2_3, k_eff, m3)) % m3
                w_prob = prob_r / half_m2
                tuple(map(lambda u_nxt: p_mat.__setitem__((idx_map[(u_nxt, v_nxt)], col_idx), p_mat[idx_map[(u_nxt, v_nxt)], col_idx] + w_prob), u_odds))

            tuple(map(add_folded, range(per)))

    tuple(map(populate_col, range(dim)))
    eig_mags = sorted(map(lambda z: float(abs(z)), np.linalg.eigvals(p_mat)), reverse=True)
    lam1 = eig_mags[0]
    lam2 = eig_mags[1] if len(eig_mags) > 1 else 0.0
    assert abs(lam1 - 1.0) < 1e-6 and lam2 < 0.05
    return {
        "B": b_bits,
        "N": n_mod,
        "states": dim,
        "lam1": round(lam1, 6),
        "second_eig_abs": round(lam2, 6),
        "spectral_gap": round(1.0 - lam2, 6),
    }


def scan_dyadic_shell_cramer_crossover() -> dict[str, Any]:
    """Scan active trajectories on dyadic shells k in {12, 14, 16, 18} for delta(c) > 1 crossover."""
    slopes = (1.0, 2.0, 3.0, 4.0, 5.0, 6.0)

    def scan_shell(k_shell: int) -> tuple[str, dict[str, Any]]:
        lo = (1 << (k_shell - 1)) + 1
        hi = 1 << k_shell
        odds = range(lo, hi, 2)
        n_total = len(odds)
        max_steps = int(slopes[-1] * k_shell) + 1

        def survival_slope(x0: int) -> float:
            def step_fn(st: tuple[int, int], _i: int) -> tuple[int, int]:
                cur, last_ge = st
                if cur < x0:
                    return (cur, last_ge)
                nxt = syr_step(cur)
                return (nxt, last_ge + 1)

            _, ge_steps = functools.reduce(step_fn, range(max_steps), (x0, 0))
            return float(ge_steps) / float(k_shell)

        surv_ratios = tuple(map(survival_slope, odds))

        def eval_c(c_val: float) -> tuple[str, dict[str, float]]:
            exc = sum(map(lambda r: 1 if r > c_val else 0, surv_ratios))
            prob = float(exc) / float(n_total)
            delta_est = -math.log2(prob) / float(k_shell) if exc > 0 else float("inf")
            return (
                f"c={c_val}",
                {
                    "exceptions": exc,
                    "delta_est": round(delta_est, 4) if math.isfinite(delta_est) else "inf",
                },
            )

        return (f"k={k_shell}", dict(map(eval_c, slopes)))

    shells = dict(map(scan_shell, (12, 14, 16, 18)))
    return shells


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
    """Execute Scanner P2 and save JSON report."""
    spectra = tuple(
        map(
            lambda bn: joint_transfer_second_eigenvalue(bn[0], bn[1]),
            ((4, 2), (6, 2), (6, 3), (8, 2), (8, 3)),
        )
    )
    max_lam2 = max(map(lambda s: s["second_eig_abs"], spectra))
    cramer_shells = scan_dyadic_shell_cramer_crossover()
    summary: dict[str, Any] = {
        "scanner": "P2_scan_post_exhaustion_carry_spectrum",
        "ast_loop_violations": assert_ast_loop_free(pathlib.Path(__file__).resolve()),
        "joint_transfer_spectra": list(spectra),
        "max_second_eig_abs": max_lam2,
        "uniform_spectral_gap_lower_bound": round(1.0 - max_lam2, 6),
        "dyadic_shell_cramer_crossover": cramer_shells,
        "status": "PASSED",
    }
    out_path = SIM_DIR / "scan_post_exhaustion_carry_spectrum_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


if __name__ == "__main__":
    res = run_scanner()
    print(
        f"P2_SCANNER_PASSED: max_lam2={res['max_second_eig_abs']}, "
        f"min_gap={res['uniform_spectral_gap_lower_bound']}"
    )
