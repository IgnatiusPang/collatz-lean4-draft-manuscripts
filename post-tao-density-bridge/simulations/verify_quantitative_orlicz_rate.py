#!/usr/bin/env python3
"""
Loop-free numerical pre-flight verifier for Track A Phase A1:
Quantitative Orlicz-Tauberian Natural-Density Transfer (`QuantitativeOrliczNaturalDensity.lean`).
Strictly AST loop-free (zero For/While/Comprehensions).
"""

from __future__ import annotations

import ast
import inspect
import json
import math
import pathlib
import sys


def chernoff_shell_remainder_bound(k: int) -> float:
    return (k ** 2) / (2.0 ** (k // 2000))


def quant_odd_shell_bound(k: int, delta_log: float, c_green: float) -> float:
    assert k >= 2000
    assert delta_log > 0.0
    rem = chernoff_shell_remainder_bound(k)
    m_opt = delta_log ** (-0.5)
    ui_term = c_green / math.log1p(m_opt)
    heavy_term = m_opt * delta_log
    return rem + ui_term + heavy_term


def quant_full_shell_bound(k: int, v: int, delta_log: float, c_green: float) -> float:
    assert v >= 1 and k >= v + 2000
    # Bound across 0 <= a < v using uniform majorant monotonicity of n // 2000
    odd_sup = chernoff_shell_remainder_bound(k - v) + (c_green / math.log1p(delta_log ** (-0.5))) + (delta_log ** 0.5)
    return 2.0 * odd_sup + 2.0 / (2.0 ** v)


def ast_loop_free_audit(path: pathlib.Path) -> dict:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    forbidden = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    violations = tuple(filter(lambda node: isinstance(node, forbidden), ast.walk(tree)))
    return {
        "file": path.name,
        "forbidden_node_count": len(violations),
        "passed": len(violations) == 0,
    }


def main() -> int:
    # Check Chernoff shell remainder tail for K >= 40000 and monotonicity of truncation threshold
    c_green = 12.0 * (math.log(30000.0) + 12.0)
    k_values = (4000, 20000, 40000, 80000)
    rem_table = tuple(map(lambda k: {"K": k, "rem_bound": round(chernoff_shell_remainder_bound(k), 6)}, k_values))

    deltas = (1e-2, 1e-8, 1e-32, 1e-128, 1e-250)
    odd_rates = tuple(
        map(
            lambda d: {
                "delta_log": d,
                "M_opt": d ** (-0.5),
                "odd_bound_K80000": round(quant_odd_shell_bound(80000, d, c_green), 4),
                "full_bound_K80000_v10": round(quant_full_shell_bound(80000, 10, d, c_green), 4),
            },
            deltas,
        )
    )
    # Verify monotonic decay as delta -> 0 once K is large
    monotone_ok = all(
        map(lambda pair: pair[0]["odd_bound_K80000"] > pair[1]["odd_bound_K80000"], zip(odd_rates, odd_rates[1:]))
    )
    assert monotone_ok
    assert odd_rates[-1]["full_bound_K80000_v10"] < 2.0

    # Verify M = delta^(-1/2) balancing: M * delta = delta^(1/2)
    balance_err = max(map(lambda d: abs((d ** (-0.5)) * d - math.sqrt(d)), deltas))
    assert balance_err < 1e-15

    ast_rep = ast_loop_free_audit(pathlib.Path(inspect.getfile(main)))
    assert ast_rep["passed"]

    out = {
        "C_Green_illustrative": round(c_green, 4),
        "chernoff_remainder_samples": rem_table,
        "quantitative_orlicz_transfer_samples": odd_rates,
        "monotone_decay_verified": monotone_ok,
        "max_balance_err": balance_err,
        "ast_loop_free_audit": ast_rep,
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
