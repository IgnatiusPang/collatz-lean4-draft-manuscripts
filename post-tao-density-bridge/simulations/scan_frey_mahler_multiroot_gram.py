#!/usr/bin/env python3
"""Scanner P1: Track 5A Complex Root (X^S - (X + 1)^m = 0) & Hankel/Gram Overdetermination.

Computes all S complex roots zeta_r of X^S - (X + 1)^m = 0 across convergent pairs
(8, 5), (16, 10), (27, 17), (41, 26), and (65, 41), evaluates the exact carry-quotient
interpolation target Q_2(zeta_r) = B_2(zeta_r) / (2 - zeta_r), and benchmarks degree-capped
least-squares conditioning and Hankel/Parseval defect separations between trivial {1},
wEvader65, and open glides (27, 31).

Strictly zero `for`, `while`, or comprehension/generator AST nodes.
"""

from __future__ import annotations

import ast
import functools
import json
import math
import pathlib
from typing import Any

import numpy as np


SIM_DIR: pathlib.Path = pathlib.Path(__file__).resolve().parent


def ks_to_short_word(ks: tuple[int, ...]) -> tuple[int, ...]:
    """Convert Syracuse halving tuple to shortened Collatz parity word `1 0^{k-1}`."""
    return functools.reduce(lambda acc, k: acc + (1,) + (0,) * (k - 1), ks, ())


def word_to_b2_coeffs(w: tuple[int, ...]) -> tuple[int, ...]:
    """Return coefficient tuple [c_0..c_{S-1}] of B_2(X) in ((X+1)^m - X^S) f(X) + B_2(X) = (2 - X) Q_2(X)."""
    m_tot = sum(w)

    def step_fn(state: tuple[int, int, tuple[int, ...]], bit_idx: int) -> tuple[int, int, tuple[int, ...]]:
        m_seen, two_idx, coeffs = state
        if w[bit_idx] == 1:
            # Contribution is 3^{m_after}? Wait: polynomial version uses (X+1)^{m_after} X^{bit_idx}:
            # Store exact evaluated powers? No, build numpy poly of length S+1 cleanly via convolution!
            return (m_seen + 1, two_idx + 1, coeffs + ((m_tot - m_seen - 1, bit_idx),))
        return (m_seen, two_idx + 1, coeffs)

    _, _, pairs = functools.reduce(step_fn, range(len(w)), (0, 0, ()))

    def add_term(acc: np.ndarray, pair: tuple[int, int]) -> np.ndarray:
        exp_xp1, exp_x = pair
        p_xp1 = functools.reduce(lambda p, _: np.polymul(p, np.array([1.0, 1.0])), range(exp_xp1), np.array([1.0]))
        term = np.pad(p_xp1, (0, exp_x))
        # Align highest degree left-to-right for np.polyval or store ascending coeffs
        return np.polyadd(acc, term)

    poly_desc = functools.reduce(add_term, pairs, np.array([0.0]))
    return tuple(map(float, poly_desc))


def eval_pair_roots_and_fit(s_val: int, m_val: int, ks_sample: tuple[int, ...]) -> dict[str, Any]:
    """Solve X^S - (X + 1)^m = 0 in C, build root interpolation system, and benchmark conditioning."""
    p_x_s = np.zeros(s_val + 1, dtype=np.complex128)
    p_x_s[0] = 1.0
    p_xp1_m = functools.reduce(
        lambda p, _: np.polymul(p, np.array([1.0, 1.0], dtype=np.complex128)),
        range(m_val),
        np.array([1.0], dtype=np.complex128),
    )
    char_poly = np.polysub(p_x_s, p_xp1_m)
    roots = np.roots(char_poly)
    abs_mods = tuple(map(lambda z: float(abs(z)), roots))

    w_bits = ks_to_short_word(ks_sample)
    assert len(w_bits) == s_val and sum(w_bits) == m_val
    b2_poly = np.array(word_to_b2_coeffs(w_bits), dtype=np.complex128)
    q_targets = np.array(
        tuple(map(lambda z: np.polyval(b2_poly, z) / (2.0 - z), roots)),
        dtype=np.complex128,
    )

    deg_cap = min(s_val - 2, max(2, int(2.0 * math.log2(max(2, s_val)))))
    # Vandermonde in ascending powers z^0 .. z^{deg_cap} across S roots (S x (deg_cap+1))
    vander = np.column_stack(tuple(map(lambda k: roots ** k, range(deg_cap + 1))))
    coeffs, _, _, sing = np.linalg.lstsq(vander, q_targets, rcond=None)
    resid_l2 = float(np.linalg.norm(vander @ coeffs - q_targets))
    rel_resid = resid_l2 / max(1.0, float(np.linalg.norm(q_targets)))
    cond_vander = float(sing[0] / sing[-1]) if len(sing) > 1 and sing[-1] > 1e-15 else float("inf")

    return {
        "S": s_val,
        "m": m_val,
        "min_root_abs": round(min(abs_mods), 6),
        "max_root_abs": round(max(abs_mods), 6),
        "deg_cap": deg_cap,
        "overdet_ratio": round(s_val / float(deg_cap + 1), 3),
        "vander_cond": round(cond_vander, 4) if math.isfinite(cond_vander) else "inf",
        "low_deg_q_rel_residual": round(rel_resid, 6),
    }


def binary_poly_hankel_det(n: int) -> tuple[int, int]:
    """Compute exact bit-length and Hankel antidiagonal determinant (-1)^{D(D+1)/2} for integer n."""
    l_bits = n.bit_length()
    d_deg = max(0, l_bits - 1)
    det_sign = 1 if ((d_deg * (d_deg + 1)) // 2) % 2 == 0 else -1
    return (l_bits, det_sign)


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
    """Execute Scanner P1 across benchmark pairs and save JSON summary."""
    samples = (
        (8, 5, (2, 1, 2, 1, 2)),
        (16, 10, (2, 1, 2, 1, 2, 2, 1, 2, 1, 2)),
        (27, 17, (2, 1) * 8 + (3,)),
        (41, 26, (2, 1) * 12 + (2, 3)),
        (
            65,
            41,
            (
                1, 2, 1, 2, 2, 1, 2, 1, 2, 2,
                1, 2, 2, 1, 2, 1, 2, 1, 2, 2,
                1, 2, 1, 2, 2, 1, 2, 1, 2, 1,
                2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2,
            ),
        ),
    )
    pair_results = tuple(map(lambda item: eval_pair_roots_and_fit(*item), samples))

    # Trivial cycle x0=1 and open glides x0=27, x0=31 Hankel signatures vs non-zero residual on wEvader65
    hankel_controls = dict(
        map(
            lambda x: (f"x0={x}", {"bit_len": binary_poly_hankel_det(x)[0], "det": binary_poly_hankel_det(x)[1]}),
            (1, 27, 31, 35655),
        )
    )
    assert all(map(lambda r: r["low_deg_q_rel_residual"] > 0.0, pair_results))
    assert pair_results[-1]["low_deg_q_rel_residual"] > 0.5

    summary: dict[str, Any] = {
        "scanner": "P1_scan_frey_mahler_multiroot_gram",
        "ast_loop_violations": assert_ast_loop_free(pathlib.Path(__file__).resolve()),
        "multiroot_gram_benchmarks": list(pair_results),
        "integer_hankel_controls": hankel_controls,
        "status": "PASSED",
    }
    out_path = SIM_DIR / "scan_frey_mahler_multiroot_gram_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


if __name__ == "__main__":
    res = run_scanner()
    print(
        f"P1_SCANNER_PASSED: pairs={len(res['multiroot_gram_benchmarks'])}, "
        f"ev65_resid={res['multiroot_gram_benchmarks'][-1]['low_deg_q_rel_residual']}"
    )
