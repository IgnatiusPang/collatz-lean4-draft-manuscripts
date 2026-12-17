"""Layer 1: Carry-ripple filtration scanner across bit depths r = 0..max_r and T_inf."""

from __future__ import annotations

from typing import Dict, List

from .core import ballot_cone_depth, carry_free_step, room0_depth, shortcut_step, truncated_carry_step


def scan_carry_filtration(bits: int, max_r: int = 8) -> Dict[str, object]:
    """Scan all odd integers in Room 0 [2^B + 1, 2^(B+1) - 1] across carry depths r = 0..max_r and T_inf.

    Measures Room 0 forward-minimum survival (T_r^t(x0) >= x0) at horizons B, 2B, and 4B,
    the maximum Room 0 depth, and strict ballot-cone survival at horizon B.
    """
    if bits < 2 or bits > 16:
        raise ValueError("bits should be between 2 and 16 for interactive scans")
    if max_r < 0:
        raise ValueError("max_r must be non-negative")

    lo = (1 << bits) + 1
    hi = 1 << (bits + 1)
    odd_inputs = list(range(lo, hi, 2))
    horizon_b = bits
    horizon_2b = 2 * bits
    horizon_4b = 4 * bits

    levels: List[int | None] = list(range(0, max_r + 1)) + [None]
    rows: List[Dict[str, object]] = []
    critical_r: int | None = None

    for r in levels:
        surv_b = 0
        surv_2b = 0
        surv_4b = 0
        cone_b = 0
        max_step = 0
        max_x_step = odd_inputs[0]
        sum_depth = 0
        for x0 in odd_inputs:
            d = room0_depth(x0, max_steps=horizon_4b, r=r)
            cd = ballot_cone_depth(x0, max_steps=horizon_b, r=r)
            sum_depth += d
            if d >= horizon_b:
                surv_b += 1
            if d >= horizon_2b:
                surv_2b += 1
            if d >= horizon_4b:
                surv_4b += 1
            if cd >= horizon_b:
                cone_b += 1
            if d > max_step:
                max_step = d
                max_x_step = x0

        label = "inf" if r is None else str(r)
        if r is not None and r >= 1 and critical_r is None and surv_b > 1:
            critical_r = r

        rows.append(
            {
                "r": r,
                "label": label,
                "surv_B": surv_b,
                "surv_2B": surv_2b,
                "surv_4B": surv_4b,
                "cone_B": cone_b,
                "max_depth": max_step,
                "max_witness": max_x_step,
                "mean_depth": round(sum_depth / len(odd_inputs), 4),
            }
        )

    inf_surv_b = int(rows[-1]["surv_B"])
    for row in rows:
        row["share_of_inf_B"] = (
            round(int(row["surv_B"]) / inf_surv_b, 4) if inf_surv_b > 0 else 1.0
        )

    # Verify carry-free invariance below 2^(B+1) on [1, 2^(B+1)-1].
    cf_max = max(carry_free_step(x) for x in range(1, hi))
    exact_max = max(shortcut_step(x) for x in range(1, hi))
    truncated_check = all(
        truncated_carry_step(x, bits + 3) == shortcut_step(x) for x in odd_inputs[:32]
    )

    return {
        "bits": bits,
        "room_range": [lo, hi - 1],
        "odd_count": len(odd_inputs),
        "horizons": {"B": horizon_b, "2B": horizon_2b, "4B": horizon_4b},
        "critical_r": critical_r,
        "carry_free_max_output": cf_max,
        "exact_max_output": exact_max,
        "truncated_convergence_checked": truncated_check,
        "rows": rows,
    }
