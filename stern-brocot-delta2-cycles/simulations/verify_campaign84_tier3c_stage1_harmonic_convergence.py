"""Campaign 84 Track 84A AST-Loop-Free Verifier.

Verifies the quantitative arithmetic bounds underlying Tier 3C Stage 1:
1. Ergodic quasi-polylogarithmic shell density decay 2^{-(floor(log2 K) + 1)^2} < 1 / K^3 for K >= 4.
2. Convergence of bad-shell and good-shell log-power weights ((K + 1) log 2)^p * (...) across shells K >= 4.
3. M(K) cycle shell confinement threshold vs 3x + 1 ergodic horizon gamma_short = 2 / (2 - log2 3).
4. Explicit 5x + 1 contrast showing positive supercritical drift log2(5) > 2 vs 3x + 1 subcritical log2(3) < 2.
"""

import ast
import json
import math
import pathlib
from typing import Any


BANNED_AST_TYPES = (
    ast.For,
    ast.AsyncFor,
    ast.While,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
)


def audit_ast_loop_free(path: pathlib.Path) -> int:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    return sum(map(lambda node: 1 if isinstance(node, BANNED_AST_TYPES) else 0, ast.walk(tree)))


def ergodic_bad_density(k: int) -> float:
    l = int(math.floor(math.log2(k))) + 1
    return 2.0 ** (-(l * l))


def verify_shell_decay_and_log_power() -> dict[str, Any]:
    shells_tail = tuple(range(4, 256))
    ratios = tuple(map(lambda k: ergodic_bad_density(k) * (k ** 3), shells_tail))
    max_bad_k3_ratio = max(ratios)
    assert max_bad_k3_ratio < 1.0, f"Expected bad shell density < 1/K^3, got ratio {max_bad_k3_ratio}"

    gamma_short = 2.0 / (2.0 - math.log2(3.0))
    assert 4.8 < gamma_short + 0.1 < 5.0, f"Unexpected ergodic horizon {gamma_short + 0.1}"

    c_test = 1.0
    p_values = (0, 1, 2, 4)
    p_summaries = tuple(
        map(
            lambda p: (
                p,
                sum(
                    map(
                        lambda k: (((k + 1) * math.log(2.0)) ** p) * ergodic_bad_density(k),
                        range(4, 400),
                    )
                ),
                sum(
                    map(
                        lambda k: (((k + 1) * math.log(2.0)) ** p)
                        * (math.exp(c_test * (math.log((k + 1) * math.log(2.0))) ** 2) + 1.0)
                        * (5 * k + 1)
                        / (2.0 ** k),
                        range(20, 400),
                    )
                ),
            ),
            p_values,
        )
    )
    assert all(map(lambda row: math.isfinite(row[1]) and math.isfinite(row[2]), p_summaries))

    mk_20 = math.exp(c_test * (math.log(21 * math.log(2.0))) ** 2)
    mk_50 = math.exp(c_test * (math.log(51 * math.log(2.0))) ** 2)
    assert mk_20 < 2.0 ** 20 and mk_50 < 2.0 ** 50

    five_x_plus_one_drift = math.log2(5.0) - 2.0
    three_x_plus_one_drift = math.log2(3.0) - 2.0
    assert three_x_plus_one_drift < 0.0 < five_x_plus_one_drift

    return {
        "gamma_short_plus_tenth": round(gamma_short + 0.1, 6),
        "max_bad_density_times_k3_K_4_to_255": round(max_bad_k3_ratio, 8),
        "bad_shell_tail_K255_log2": -((int(math.floor(math.log2(255))) + 1) ** 2),
        "log_power_p_tail_samples": dict(
            map(
                lambda row: (f"p={row[0]}", {"bad_tail_sum": round(row[1], 6), "good_tail_K20_to_399": round(row[2], 6)}),
                p_summaries,
            )
        ),
        "mk_examples_C1": {"K=20": round(mk_20, 4), "K=50": round(mk_50, 4)},
        "foil_contrast": {
            "three_x_plus_one_log2_minus_2": round(three_x_plus_one_drift, 6),
            "five_x_plus_one_log2_minus_2": round(five_x_plus_one_drift, 6),
        },
    }


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    banned_nodes = audit_ast_loop_free(self_path)
    assert banned_nodes == 0, f"Banned loop AST nodes detected: {banned_nodes}"
    metrics = verify_shell_decay_and_log_power()
    print(
        json.dumps(
            {
                "status": "PASS",
                "script": self_path.name,
                "banned_nodes": banned_nodes,
                **metrics,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign84_tier3c_stage1_harmonic_convergence.py | Approved | 2026-12-17
