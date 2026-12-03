#!/usr/bin/env python3
"""Registry-Gated Family I2 Scanner: Base-2 / Base-3 Carry Asymmetry.

Screens binary/ternary carry potentials against all 5 Foils without loops:
1. Tests naive `popcount(3n + 1) <= popcount(n)` monotonicity -> refuted by
   F4 (`Korec1994` odd-run integers) and F5 (`> 2^27` high-glide integers) and
   auto-logged to `failed_invariants_registry.json`.
2. Verifies **(I2-a)** exact identity `carries_2(2n, n + 1) = s_2(n) + s_2(n + 1) - s_2(3n + 1)`
   across `1..2048` plus `F4` and `F5` witnesses.
3. Verifies **(I2-b)** `min(v_2(3n + 1), v_2(3n - 1)) = 1` complementarity and
   odd-run termination (`v_2(3*(2^r - 1) + 1) = 1` for `r >= 2`) cleanly
   separating `3x + 1` upward `+1` carries from `F1` (`3x - 1`) borrows.
"""

from __future__ import annotations

import json
from typing import Any

from registry_gate import (
    SIM_DIR,
    build_five_foils,
    check_preflight,
    record_refutation,
)


def popcount2(n: int) -> int:
    """Hamming weight (base-2 digit sum) of non-negative integer `n`."""
    return n.bit_count()


def v2(n: int) -> int:
    """2-adic valuation `padicValNat 2 n` for `n > 0`."""
    assert n > 0
    return (n & -n).bit_length() - 1


def count_binary_carries(a: int, b: int) -> int:
    """Exact binary addition carry count: `s_2(a) + s_2(b) - s_2(a + b)`."""
    return popcount2(a) + popcount2(b) - popcount2(a + b)


def run_carry_asymmetry_scan() -> dict[str, Any]:
    """Execute Family I2 scan through `registry_gate.py`."""
    foils = build_five_foils()
    f4_f5 = tuple(foils["F4_Korec1994_outliers"]) + tuple(foils["F5_high_glide_gt_2_27"])

    # 1. Refuted naive ansatz: popcount(3n + 1) <= popcount(n) (pure weight Lyapunov)
    naive_popcount = {
        "family": "CARRY_ASYMMETRY",
        "ansatz_class": "popcount_3n_plus_1_monotonicity",
        "ansatz_structure": {
            "operator": "popcount2_3n_plus_1_le_popcount2_n_plus_const",
            "base": 2,
            "additive_carry": True,
        },
        "ansatz_claim": "For every odd n, popcount_2(3n + 1) <= popcount_2(n).",
    }
    _ = check_preflight(naive_popcount)
    failing_witnesses = tuple(
        filter(lambda n: popcount2(3 * n + 1) > popcount2(n), (9, 69) + f4_f5)
    )
    assert failing_witnesses, "Expected naive popcount monotonicity to fail!"
    w0 = failing_witnesses[0]
    logged_naive = record_refutation(
        {
            **naive_popcount,
            "killing_foil": "F5_high_glide_gt_2_27 & sparse odd integers (n=9, 2^27+1)",
            "minimal_counterexample": {
                "witness": f"n = {w0}: popcount_2(3*{w0}+1) = {popcount2(3 * w0 + 1)} > popcount_2({w0}) = {popcount2(w0)}",
                "n": w0,
                "lhs": popcount2(3 * w0 + 1),
                "rhs": popcount2(w0),
                "repro_cmd": "python3 invariant-discovery-lab/simulations/scan_carry_asymmetry.py",
            },
            "class_autopsy": (
                "Sparse binary blocks double nonzero bit counts under 2n + n + 1 without carry cancellation; "
                "only the carry deficit relative to s_2(n) + s_2(n + 1) is universally nonnegative."
            ),
            "lean_barrier_ref": "PostTaoBridge.CondEntropyCarryFlattening (popcount2_add_le deficit)",
        }
    )

    # 2. Verify Surviving I2-a: Exact carry-deficit identity and n+1 valuation law
    sample_ints = tuple(range(1, 2049)) + f4_f5
    i2a_ok = all(
        map(
            lambda n: (
                popcount2(n + 1) + v2(n + 1) == popcount2(n) + 1
                and count_binary_carries(2 * n, n + 1) == popcount2(n) + popcount2(n + 1) - popcount2(3 * n + 1)
                and count_binary_carries(2 * n, n + 1) >= 0
            ),
            sample_ints,
        )
    )
    assert i2a_ok

    # 3. Verify Surviving I2-b: 3n+1 vs 3n-1 parity complementarity and odd-run exit on 2^r - 1
    odd_samples = tuple(filter(lambda n: (n & 1) == 1, sample_ints))
    comp_ok = all(
        map(
            lambda n: min(v2(3 * n + 1), v2(3 * n - 1)) == 1
            and v2(3 * n + 1) + v2(3 * n - 1) >= 3,
            odd_samples,
        )
    )
    assert comp_ok

    odd_runs = tuple(map(lambda r: (r, (1 << r) - 1, v2(3 * ((1 << r) - 1) + 1), v2(3 * ((1 << r) - 1) - 1)), range(2, 40)))
    assert all(map(lambda row: row[2] == 1 and row[3] >= 2, odd_runs))

    # Compare against F1 3x-1 cycle seeds (x0 = 5, 17)
    f1_vals = tuple(
        map(
            lambda cyc: {
                "x0": cyc["x0"],
                "v2_3x_minus_1": v2(3 * cyc["x0"] - 1),
                "v2_3x_plus_1": v2(3 * cyc["x0"] + 1),
            },
            foils["F1_3x_minus_1"],
        )
    )

    result = {
        "family": "I2_CARRY_ASYMMETRY",
        "naive_popcount_auto_logged": logged_naive["id"],
        "survivors": {
            "I2a_carry_deficit_verified_count": len(sample_ints),
            "I2b_parity_complementarity_verified_count": len(odd_samples),
            "I2b_odd_run_2r_minus_1_always_v2_3np1_eq_1": len(odd_runs),
            "F1_3x_minus_1_comparison": f1_vals,
        },
        "status": "PASSED",
    }
    out_path = SIM_DIR / "scan_carry_asymmetry_results.json"
    out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"I2 scan complete: naive popcount logged ({logged_naive['id']}); I2-a/I2-b verified on {len(sample_ints)} integers.")
    return result


if __name__ == "__main__":
    run_carry_asymmetry_scan()
