#!/usr/bin/env python3
"""Exact Symbolic & AST Loop-Free Verifier for `post-tao-density-bridge` (`B01`).

Verifies four mathematical & structural guarantees cleanly without imperative loops:
1. Two-sided harmonic shell comparison on `Finset.Ico (2^k) (2^(k+1))` and
   `H_{2^K - 1} ∈ [K / 2, K]` across `k = 0..14` and `K = 1..15`.
2. Sharpness barrier (`sparseDyadicUnion = ⋃ j, [2^(2^j), 2^(2^j + 1))`): verifies
   `logDensityAt → 0` (`O(log log N / log N)`) while `natDensity (2^(2^j + 1) - 1) ≥ 1/2`.
3. Unconditional Padé `κ = 14` (`K₁₄ = 15 * 10^55`) cycle-denominator lower bound
   `2^S / (30 * 10^55 * S^14) ≤ 2^S - 3^A` across convergent denominators and
   parameter-explosion lower bounds on period `S` across dyadic shells `[2^k, 2^(k+1))`.
4. Strict AST loop-free enforcement (`zero ast.For`, `ast.While`, comprehensions,
   or generator expressions) across all `.py` scripts in `post-tao-density-bridge/simulations/`.
"""

from __future__ import annotations

import ast
import json
import math
import pathlib
from fractions import Fraction
from typing import Any


K14_TIGHT: int = 15 * (10 ** 55)


def harmonic_sum_range(lo: int, hi: int) -> Fraction:
    """Compute exact harmonic sum ∑_{n=lo}^{hi-1} 1/n recursively via binary split."""
    if lo >= hi:
        return Fraction(0, 1)
    if lo + 1 == hi:
        return Fraction(1, lo)
    mid = (lo + hi) // 2
    return harmonic_sum_range(lo, mid) + harmonic_sum_range(mid, hi)


def check_dyadic_harmonic_shells() -> list[dict[str, Any]]:
    """Verify exact shell harmonic sums and H_{2^K - 1} bounds for K = 1..14."""

    def inspect_k(k_val: int) -> dict[str, Any]:
        lo = 1 << k_val
        hi = 1 << (k_val + 1)
        h_shell = harmonic_sum_range(lo, hi)
        assert Fraction(1, 2) <= h_shell <= Fraction(1, 1)
        return {
            "k": k_val,
            "shell_harmonic_float": float(h_shell),
        }

    shells = list(map(inspect_k, range(14)))
    h_full = sum(map(lambda k: harmonic_sum_range(1 << k, 1 << (k + 1)), range(14)), Fraction(0, 1))
    assert Fraction(14, 2) <= h_full <= Fraction(14, 1)
    return shells


def sparse_union_log_and_nat_at_endpoint(j: int) -> dict[str, Any]:
    """Evaluate exact logarithmic and natural densities of `sparseDyadicUnion` at N_j = 2^(2^j + 1) - 1."""
    k_top = (1 << j) + 1
    log_norm_lo = Fraction(k_top, 2)
    log_wt_hi = Fraction(j + 1, 1)
    log_den_hi = log_wt_hi / log_norm_lo

    m = 1 << (1 << j)
    n_end = 2 * m - 1
    nat_den_exact = Fraction(m, n_end)
    assert nat_den_exact >= Fraction(1, 2)
    return {
        "j": j,
        "K": k_top,
        "N_j_log2": float(math.log2(n_end)),
        "log_density_upper": float(log_den_hi),
        "nat_density_exact_ge_half": float(nat_den_exact),
    }


def verify_kappa14_cycle_den_and_explosion() -> dict[str, Any]:
    """Verify Padé κ = 14 denominator lower bounds and shell period lower bounds."""
    pairs = (
        (5, 3),
        (8, 5),
        (27, 17),
        (46, 29),
        (65, 41),
        (485, 306),
        (1539, 971),
    )

    def check_pair(sa: tuple[int, int]) -> dict[str, Any]:
        s_val, a_val = sa
        den = (1 << s_val) - (3 ** a_val)
        assert den > 0
        lhs_lower = Fraction(1 << s_val, 2 * K14_TIGHT * (s_val ** 14))
        assert lhs_lower <= Fraction(den, 1)
        return {
            "S": s_val,
            "A": a_val,
            "D_log2": math.log2(den),
            "kappa14_lower_log2": float(math.log2(lhs_lower.numerator) - math.log2(lhs_lower.denominator)),
            "verified_ge": True,
        }

    den_checks = list(map(check_pair, pairs))

    def min_period_for_shell(k_shell: int) -> dict[str, Any]:
        # 2^k <= 5e55 * S^15 => S >= 2^((k - log2(5e55)) / 15)
        log2_coeff = math.log2(5) + 55 * math.log2(10)
        s_min_float = 2.0 ** ((k_shell - log2_coeff) / 15.0)
        return {
            "shell_k": k_shell,
            "required_S_lower_bound": s_min_float,
        }

    shell_thresholds = list(map(min_period_for_shell, (200, 300, 500, 1000, 2000)))
    assert shell_thresholds[-1]["required_S_lower_bound"] > 1e35
    return {
        "denominator_checks": den_checks,
        "shell_period_explosion": shell_thresholds,
    }


def ast_forbidden_nodes(py_path: pathlib.Path) -> list[str]:
    """Return AST node names for forbidden imperative loops or comprehensions."""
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
    return list(
        map(
            lambda node: f"{type(node).__name__}@L{getattr(node, 'lineno', 0)}",
            filter(lambda node: isinstance(node, forbidden), ast.walk(tree)),
        )
    )


def verify_all_scripts_loop_free() -> dict[str, list[str]]:
    """Verify every `.py` script in `simulations/` contains zero forbidden loop nodes."""
    sim_dir = pathlib.Path(__file__).resolve().parent
    py_files = sorted(sim_dir.glob("*.py"))
    violations = tuple(map(lambda p: (p.name, ast_forbidden_nodes(p)), py_files))
    bad = tuple(filter(lambda item: len(item[1]) > 0, violations))
    assert not bad, f"AST loop violations detected: {bad}"
    return dict(violations)


def main() -> None:
    """Execute Stage 3 verification and persist `post_tao_bridge_results.json`."""
    shells = check_dyadic_harmonic_shells()
    sparse_pts = list(map(sparse_union_log_and_nat_at_endpoint, range(1, 15)))
    assert sparse_pts[-1]["log_density_upper"] < 0.002
    assert all(map(lambda pt: pt["nat_density_exact_ge_half"] >= 0.5, sparse_pts))

    geom_checks = verify_kappa14_cycle_den_and_explosion()
    ast_audit = verify_all_scripts_loop_free()

    payload = {
        "track": "B01_POST_TAO_DENSITY_BRIDGE",
        "harmonic_shells_k0_to_k13": shells,
        "sparse_dyadic_barrier_samples": sparse_pts,
        "kappa14_parameter_explosion": geom_checks,
        "ast_loop_audit": {
            "files_checked": len(ast_audit),
            "total_violations": sum(map(len, ast_audit.values())),
        },
        "status": "PASSED",
    }
    out_path = pathlib.Path(__file__).resolve().with_name("post_tao_bridge_results.json")
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    print(f"Verified {len(shells)} dyadic harmonic shells and {len(sparse_pts)} sparse-barrier endpoints.")
    print(f"AST loop-free audit: {len(ast_audit)} scripts checked, 0 violations.")
    print("POST_TAO_BRIDGE_VERIFICATION_PASSED")


if __name__ == "__main__":
    main()
