"""Layer 1: Carry-ripple filtration scanner across bit depths r = 0..max_r and T_inf."""

from __future__ import annotations

from typing import Dict, List, Tuple

from .core import (
    ballot_cone_depth,
    carry_free_step,
    foil_shortcut_step,
    foil_truncated_carry_step,
    room0_depth,
    shortcut_step,
    truncated_carry_step,
)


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


def extract_t2_local_rule(map_name: str = "3x+1") -> Dict[str, object]:
    """Extract the exact 4-bit interior transition table y_k = f(x_{k+1}, x_k, x_{k-1}, x_{k-2}) for T_2."""
    table: List[Dict[str, object]] = []
    # Probe bit k = 4 on an odd number x = 1 | (b_m2 << 2) | (b_m1 << 3) | (b_0 << 4) | (b_p1 << 5) | (1 << 8).
    # For 3x+1 / 3x-1, T_2 at interior bit k >= 3 depends only on (x_{k+1}, x_k, x_{k-1}, x_{k-2}).
    for idx in range(16):
        b_p1 = (idx >> 3) & 1
        b_0 = (idx >> 2) & 1
        b_m1 = (idx >> 1) & 1
        b_m2 = idx & 1
        x = 1 | (b_m2 << 2) | (b_m1 << 3) | (b_0 << 4) | (b_p1 << 5) | (1 << 8)
        y = foil_truncated_carry_step(x, 2, map_name=map_name)
        y_k = (y >> 4) & 1
        table.append(
            {
                "bits": f"{b_p1}{b_0}{b_m1}{b_m2}",
                "x_p1": b_p1,
                "x_0": b_0,
                "x_m1": b_m1,
                "x_m2": b_m2,
                "y_k": y_k,
            }
        )
    formula = (
        "y_k = x_{k+1} XOR (x_k & NOT x_{k-1}) XOR (NOT x_k & x_{k-1} & x_{k-2})"
        if map_name in ("3x+1", "3x-1")
        else "5x+1 depends on x_{k+1}..x_{k-3}"
    )
    return {"map_name": map_name, "formula": formula, "truth_table": table}


def scan_carry_phase_diagram(
    bits: int = 14,
    max_r: int = 6,
    max_steps: int = 2000,
    map_name: str = "3x+1",
) -> Dict[str, object]:
    """Scan full orbit fate (cycles, drop times, bit-length gain) across carry depths r = 0..max_r and T_inf."""
    if bits < 2 or bits > 16:
        raise ValueError("bits should be between 2 and 16 for carry-phase scans")
    if max_r < 0:
        raise ValueError("max_r must be non-negative")
    if max_steps < 10:
        raise ValueError("max_steps must be >= 10")

    limit = 1 << bits
    ceiling = 1 << (bits + 12)
    odd_inputs = list(range(1, limit, 2))
    levels: List[int | None] = list(range(0, max_r + 1)) + [None]
    rows: List[Dict[str, object]] = []
    first_nontrivial_r: int | None = None

    for r in levels:
        step_fn = (
            (lambda v: foil_shortcut_step(v, map_name))
            if r is None
            else (lambda v, depth=r: foil_truncated_carry_step(v, depth, map_name))
        )
        # Cache maps resolved node -> (kind, cycle_min, tail_max_val)
        cache: Dict[int, Tuple[str, int, int]] = {}
        cycles_by_min: Dict[int, Dict[str, object]] = {}
        extinct_count = 0
        unresolved_count = 0
        max_drop_steps = 0
        max_drop_witness = 1
        max_bit_gain = 0
        max_bit_gain_witness = 1

        for x0 in odd_inputs:
            cur = x0
            seen: Dict[int, int] = {}
            path: List[int] = []
            dropped = x0 < 3
            drop_step = 0
            x0_bits = x0.bit_length()
            local_max = x0
            fate_kind = "unresolved"
            fate_cmin = -1
            tail_max = x0

            for t in range(max_steps):
                if cur in (0, 1):
                    fate_kind = "trivial"
                    fate_cmin = cur
                    tail_max = cur
                    break
                if cur >= ceiling:
                    fate_kind = "unresolved"
                    tail_max = cur
                    break
                if cur in cache and (dropped or x0 < 3):
                    fate_kind, fate_cmin, tail_max = cache[cur]
                    break
                if cur in seen:
                    idx = seen[cur]
                    cyc = path[idx:]
                    cmin = min(cyc)
                    cmax = max(cyc)
                    min_pos = cyc.index(cmin)
                    rotated = cyc[min_pos:] + cyc[:min_pos]
                    if cmin <= 1:
                        fate_kind = "trivial"
                    else:
                        fate_kind = "nontrivial"
                        if cmin not in cycles_by_min:
                            cycles_by_min[cmin] = {
                                "min_val": cmin,
                                "length": len(rotated),
                                "max_val": cmax,
                                "preview": rotated[:10],
                            }
                    fate_cmin = cmin
                    tail_max = cmax
                    for cnode in rotated:
                        cache[cnode] = (fate_kind, cmin, cmax)
                    break

                seen[cur] = t
                path.append(cur)
                nxt = step_fn(cur)
                if nxt > local_max:
                    local_max = nxt
                if not dropped and nxt < x0:
                    dropped = True
                    drop_step = t + 1
                cur = nxt
            else:
                fate_kind = "unresolved"
                tail_max = local_max

            overall_max = max(local_max, tail_max)
            bit_gain = overall_max.bit_length() - x0_bits
            if bit_gain > max_bit_gain:
                max_bit_gain = bit_gain
                max_bit_gain_witness = x0
            if dropped and x0 >= 3 and drop_step > max_drop_steps:
                max_drop_steps = drop_step
                max_drop_witness = x0

            if fate_kind in ("trivial", "nontrivial"):
                run_max = tail_max
                for node in reversed(path):
                    if node > run_max:
                        run_max = node
                    if node not in cache:
                        cache[node] = (fate_kind, fate_cmin, run_max)
                if fate_kind == "trivial":
                    extinct_count += 1
            else:
                unresolved_count += 1

        cyc_list = sorted(cycles_by_min.values(), key=lambda c: int(c["min_val"]))
        if (
            r is not None
            and first_nontrivial_r is None
            and (len(cyc_list) > 0 or unresolved_count > 0)
        ):
            first_nontrivial_r = r

        rows.append(
            {
                "r": r,
                "label": "inf" if r is None else str(r),
                "extinct_to_zero_or_one": extinct_count,
                "nontrivial_cycle_count": len(cyc_list),
                "nontrivial_cycles": cyc_list,
                "unresolved_or_growing": unresolved_count,
                "max_drop_steps": max_drop_steps,
                "max_drop_witness": max_drop_witness,
                "max_bit_gain": max_bit_gain,
                "max_bit_gain_witness": max_bit_gain_witness,
            }
        )

    return {
        "bits": bits,
        "map_name": map_name,
        "odd_range": [1, limit - 1],
        "odd_count": len(odd_inputs),
        "max_steps": max_steps,
        "first_nontrivial_cycle_r": first_nontrivial_r,
        "t2_local_rule": extract_t2_local_rule(map_name=map_name),
        "rows": rows,
    }
