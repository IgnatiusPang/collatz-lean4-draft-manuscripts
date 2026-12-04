#!/usr/bin/env python3
"""Master Runner & AST Loop-Free Enforcer for `invariant-discovery-lab`.

Runs the registry gate self-checks and all three candidate family scanners (`I1`,
`I2`, `I3`), verifies zero imperative loops (`ast.For`, `ast.While`, and all
comprehensions/generators) across every Python module in `simulations/`, and
persists a consolidated verification report.
"""

from __future__ import annotations

import ast
import json
import pathlib
from typing import Any

from registry_gate import (
    REGISTRY_MD_PATH,
    SIM_DIR,
    check_preflight,
    load_registry,
    main as registry_main,
)
from scan_carry_asymmetry import run_carry_asymmetry_scan
from scan_prime_order_conflict import run_prime_order_scan
from scan_shift_lattice import run_shift_lattice_scan
from sympy_frey_mahler_functors import run_frey_mahler_verification
from sympy_multiroot_spectral_rigidity import run_multiroot_spectral_verification
from sympy_newman_quotient_rigidity import run_newman_quotient_verification
from sympy_szego_frobenius_biradix import run_szego_frobenius_biradix_verification
from sympy_tracks_completeness_radix_affine import run_tracks_verification


def ast_forbidden_nodes(py_path: pathlib.Path) -> list[str]:
    """Return AST node labels for any imperative loop or comprehension."""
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
    """Audit every `.py` script in `invariant-discovery-lab/simulations/` for zero loops."""
    py_files = sorted(SIM_DIR.glob("*.py"))
    results = tuple(map(lambda p: (p.name, ast_forbidden_nodes(p)), py_files))
    bad = tuple(filter(lambda kv: len(kv[1]) > 0, results))
    assert not bad, f"AST loop violations detected: {bad}"
    return dict(results)


def main() -> None:
    """Execute end-to-end Part B invariant lab pipeline and verify outputs."""
    registry_main()
    i1_res = run_shift_lattice_scan()
    i2_res = run_carry_asymmetry_scan()
    i3_res = run_prime_order_scan()
    tracks_res = run_tracks_verification()
    frey_mahler_res = run_frey_mahler_verification()
    multiroot_res = run_multiroot_spectral_verification()
    newman_res = run_newman_quotient_verification()
    szego_res = run_szego_frobenius_biradix_verification()

    final_registry = load_registry()
    assert REGISTRY_MD_PATH.exists(), "FAILED_INVARIANT_REGISTRY.md was not generated"
    assert len(final_registry) >= 5

    # Re-test that newly auto-logged failures are now blocked on re-submission with tweaked constants
    retest_pop = check_preflight(
        {
            "family": "CARRY_ASYMMETRY",
            "ansatz_class": "popcount_3n_plus_1_tweaked_const",
            "ansatz_structure": {
                "operator": "popcount2_3n_plus_1_le_popcount2_n_plus_const",
                "base": 2,
                "additive_carry": True,
                "threshold": 99,
            },
        }
    )
    assert not retest_pop["allowed"], "Registry gate failed to block tweaked popcount retry!"

    ast_audit = verify_all_scripts_loop_free()
    summary: dict[str, Any] = {
        "suite": "invariant-discovery-lab",
        "registry_entries": len(final_registry),
        "ast_loop_audit": {
            "files_checked": len(ast_audit),
            "total_violations": sum(map(len, ast_audit.values())),
        },
        "I1_wEvader65_ternary_sum_over_D": i1_res["survivors"]["I1b_ternary_short_vectors"]["wEvader65"]["ratio_to_D"],
        "I2_verified_count": i2_res["survivors"]["I2a_carry_deficit_verified_count"],
        "I3_ghosts_checked": len(i3_res["F3_ghost_prime_analyses"]),
        "tracks_1_2_3_status": tracks_res["status"],
        "frey_mahler_status": frey_mahler_res["status"],
        "multiroot_spectral_status": multiroot_res["status"],
        "newman_quotient_status": newman_res["status"],
        "szego_frobenius_biradix_status": szego_res["status"],
        "status": "PASSED",
    }
    (SIM_DIR / "invariant_lab_summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    print(f"Registry entries active: {len(final_registry)}; AST check: {len(ast_audit)} scripts, 0 violations.")
    print("INVARIANT_LAB_VERIFICATION_PASSED")


if __name__ == "__main__":
    main()
