"""Phase-3 adversarial stepping-stone probes for Units 1, 2, and 3 (Wall 1 Framework)."""

from __future__ import annotations

from typing import Dict, List, Sequence, Tuple

from .core import VALID_MAPS, ballot_cone_depth, foil_shortcut_step, shortcut_step


def _word_and_zero_defect(bits: Sequence[bool]) -> Tuple[int, int]:
    """Compute (wordC, zeroWordC) for a parity word bits: Sequence[bool]."""
    c_val = 0
    z_val = 0
    for idx, is_odd in enumerate(bits):
        if is_odd:
            c_val = 3 * c_val + (1 << idx)
            z_val = 3 * z_val
        else:
            z_val = z_val + (1 << idx)
    return c_val, z_val


def _offset_shortcut_step(y: int, c_val: int) -> int:
    """Compute generalized offset shortcut step: (3*y + c_val)/2 if odd else y/2."""
    if y % 2 == 1:
        return (3 * y + c_val) // 2
    return y // 2


def _anf_degree_and_monomial_count(truth_table: List[int]) -> Tuple[int, int]:
    """Compute exact F_2 Algebraic Normal Form degree and nonzero monomial count via Mobius transform."""
    size = len(truth_table)
    if size == 0 or (size & (size - 1)) != 0:
        raise ValueError("Truth table length must be a non-zero power of 2")
    n_vars = size.bit_length() - 1
    coeffs = list(truth_table)
    for bit_idx in range(n_vars):
        step = 1 << bit_idx
        for block in range(0, size, 2 * step):
            for offset in range(step):
                coeffs[block + step + offset] ^= coeffs[block + offset]
    max_deg = -1
    nonzero = 0
    for mask, coeff in enumerate(coeffs):
        if coeff:
            nonzero += 1
            deg = bin(mask).count("1")
            if deg > max_deg:
                max_deg = deg
    return max_deg, nonzero


def probe_unit1_polynomial_anf_degree(
    full_lengths: Sequence[int] = (6, 8, 10, 12, 14),
    shell_bits: Sequence[int] = (6, 8, 10, 12),
) -> Dict[str, object]:
    """Probe Unit 1 (Rung A): measure F_2 ANF polynomial degree on [0, 2^L) and live-core [2^B, 2^(B+1))."""
    full_rows: List[Dict[str, object]] = []
    for horizon in full_lengths:
        if horizon < 2 or horizon > 16:
            raise ValueError("Keep full_lengths in [2, 16]")
        table = [
            1 if (x0 > 0 and ballot_cone_depth(x0, max_steps=horizon) >= horizon) else 0
            for x0 in range(1 << horizon)
        ]
        live_table = [table[4 * t + 3] for t in range(1 << (horizon - 2))]
        deg_full, monos_full = _anf_degree_and_monomial_count(table)
        deg_live, monos_live = _anf_degree_and_monomial_count(live_table)
        full_rows.append(
            {
                "L": horizon,
                "ballot_count": sum(table),
                "full_deg": deg_full,
                "full_max_deg": horizon,
                "full_monomials": monos_full,
                "live_core_deg": deg_live,
                "live_core_dim": horizon - 2,
                "live_core_monomials": monos_live,
            }
        )

    shell_rows: List[Dict[str, object]] = []
    all_live_saturated = True
    for bits in shell_bits:
        if bits < 4 or bits > 14:
            raise ValueError("Keep shell_bits in [4, 14]")
        horizon = 2 * bits
        base = 1 << bits
        live_slice = [
            1 if ballot_cone_depth(base + 4 * t + 3, max_steps=horizon) >= horizon else 0
            for t in range(1 << (bits - 2))
        ]
        deg_live, monos_live = _anf_degree_and_monomial_count(live_slice)
        saturated = deg_live == (bits - 2)
        all_live_saturated = all_live_saturated and saturated
        shell_rows.append(
            {
                "B": bits,
                "L": horizon,
                "live_core_survivors": sum(live_slice),
                "live_core_size": len(live_slice),
                "live_core_deg": deg_live,
                "live_core_dim": bits - 2,
                "live_core_monomials": monos_live,
                "saturated_at_B_minus_2": saturated,
            }
        )

    return {
        "full_box_rows": full_rows,
        "live_core_shell_rows": shell_rows,
        "all_live_core_saturated": all_live_saturated,
    }


def probe_unit2_supercritical_subhorizon_evacuation(
    bits_list: Sequence[int] = (2, 3, 4, 5, 6),
    head_zero_run_cap: int = 10,
) -> Dict[str, object]:
    """Probe Unit 2 (Rung B) + Foil 3: sub-horizon supercritical 1^u 0^r 1^b evacuation and translated shells."""
    total_tested = 0
    evacuation_violations = 0
    trailing_identity_violations = 0
    witness_head_floor_violations = 0
    foil3_shell_rows: List[Dict[str, object]] = []

    for bits in bits_list:
        if bits < 2 or bits > 8:
            raise ValueError("Keep bits_list in [2, 8]")
        horizon = 21 * bits
        mod_2l = 1 << horizon
        max_head_m0 = 0
        # 1. Exhaustive sub-horizon singleZeroRunWord (S <= 20 B, supercritical 2^S < 3^m)
        for u_val in range(1, bits + 5):
            for r_val in range(1, min(head_zero_run_cap, 20 * bits - u_val)):
                for b_val in range(1, 20 * bits - u_val - r_val + 1):
                    period_s = u_val + r_val + b_val
                    weight_m = u_val + b_val
                    if (1 << period_s) >= (3**weight_m):
                        continue
                    denom_d = (3**weight_m) - (1 << period_s)
                    zero_head = ((1 << r_val) - 1) * (1 << u_val)
                    zero_full = (3**b_val) * zero_head
                    word_bits = [True] * u_val + [False] * r_val + [True] * b_val
                    c_val, z_chk = _word_and_zero_defect(word_bits)
                    if z_chk != zero_full:
                        trailing_identity_violations += 1
                    z_sol = (-c_val * pow(denom_d, -1, mod_2l)) % mod_2l
                    total_tested += 1
                    if weight_m > max_head_m0:
                        max_head_m0 = weight_m
                    if z_sol < (1 << (bits + 1)):
                        evacuation_violations += 1

        # 2. Check Foil 3 translated-shell occupancy for B <= 4 (distinct k_B in nonEmptyTranslatedShells B)
        if bits <= 4:
            top_shell = (1 << (20 * bits)) - 1
            z_minus5 = mod_2l - 5
            k_top = z_minus5 >> bits
            # Period-5 word 11110 (D = 49, C = 65) from #570
            z_49 = (-65 * pow(49, -1, mod_2l)) % mod_2l
            k_49 = z_49 >> bits
            super_shells: List[Dict[str, object]] = []
            for u_val in (1, 2, 3):
                b_val = 20 * bits - u_val - 1
                period_s = 20 * bits
                weight_m = u_val + b_val
                if (1 << period_s) < (3**weight_m):
                    denom_d = (3**weight_m) - (1 << period_s)
                    zero_full = (3**b_val) * (1 << u_val)
                    c_val = denom_d + zero_full
                    z_sol = (-c_val * pow(denom_d, -1, mod_2l)) % mod_2l
                    k_shell = z_sol >> bits
                    super_shells.append(
                        {
                            "u": u_val,
                            "m": weight_m,
                            "S": period_s,
                            "k_shell": k_shell,
                            "k_over_2_20B": round(k_shell / (1 << (20 * bits)), 6),
                        }
                    )
            foil3_shell_rows.append(
                {
                    "B": bits,
                    "k_top_expected": top_shell,
                    "k_top_hit": k_top,
                    "k_16_49_ratio": round(k_49 / (1 << (20 * bits)), 6),
                    "supercritical_ghost_shells": super_shells,
                }
            )

        # 3. Check actual target-shell witnesses x0 in [2^B, 2^(B+1)) last-zero head-weight floor (m0 > 11 B)
        if bits <= 10:
            for x0 in range((1 << bits) + 1, 1 << (bits + 1), 2):
                if ballot_cone_depth(x0, max_steps=horizon) >= horizon:
                    cur = x0
                    w_bits: List[bool] = []
                    for _ in range(horizon):
                        w_bits.append(cur % 2 == 1)
                        cur = shortcut_step(cur)
                    last_zero_end = 0
                    for idx, bit in enumerate(w_bits):
                        if not bit:
                            last_zero_end = idx + 1
                    head_m0 = sum(1 for bit in w_bits[:last_zero_end] if bit)
                    if head_m0 <= 11 * bits:
                        witness_head_floor_violations += 1

    return {
        "supercritical_ghosts_tested": total_tested,
        "evacuation_violations": evacuation_violations,
        "trailing_identity_violations": trailing_identity_violations,
        "witness_head_floor_violations": witness_head_floor_violations,
        "foil3_translated_shells": foil3_shell_rows,
    }


def probe_unit3_offset_dominance_and_growing_foils(
    growing_bits_list: Sequence[int] = (5, 8, 12, 16, 20),
) -> Dict[str, object]:
    """Probe Unit 3 (Rung C): universal 3x+c shifted-defect identity and Foils 1a, 1b, 1c, 2."""
    shifted_mismatches = 0
    for c_val in (1, -1, 5, -7, -53, 35):
        for x0 in range(1, 100, 2):
            cur = x0
            w_bits: List[bool] = []
            for _ in range(12):
                is_odd = cur % 2 == 1
                w_bits.append(is_odd)
                cur = _offset_shortcut_step(cur, c_val)
            ones = sum(1 for b in w_bits if b)
            _, zero_c = _word_and_zero_defect(w_bits)
            lhs = (1 << 12) * (cur + c_val)
            rhs = (3**ones) * (x0 + c_val) + c_val * zero_c
            if lhs != rhs:
                shifted_mismatches += 1

    # Foil 1b: 3x - k strict-ballot infinite cycles (5k, 17k) and 3x + 5k forward-min cycles (19k)
    foil1b_minus_violations = 0
    foil1b_plus5k_violations = 0
    foil1b_rows: List[Dict[str, object]] = []
    for bits in growing_bits_list:
        lo_5 = (1 << bits) // 5 + 1
        k_5 = next(k for k in range(lo_5, lo_5 + 20) if k % 2 == 1 and k % 3 != 0)
        x_5k = 5 * k_5
        cur = x_5k
        ones = 0
        ballot_ok = True
        for step in range(1, 60):
            if cur % 2 == 1:
                ones += 1
            cur = _offset_shortcut_step(cur, -k_5)
            if not ((1 << step) < (3**ones)):
                ballot_ok = False
        period3_ok = _offset_shortcut_step(
            _offset_shortcut_step(_offset_shortcut_step(x_5k, -k_5), -k_5), -k_5
        ) == x_5k
        if not (ballot_ok and period3_ok and (1 << bits) <= x_5k < (1 << (bits + 1))):
            foil1b_minus_violations += 1

        lo_19 = (1 << bits) // 19 + 1
        k_19 = next(
            k
            for k in range(lo_19, lo_19 + 40)
            if k % 2 == 1 and (bits < 6 or k % 3 != 0)
        )
        x_19k = 19 * k_19
        orbit19: List[int] = [x_19k]
        for _ in range(5):
            orbit19.append(_offset_shortcut_step(orbit19[-1], 5 * k_19))
        p5_min_ok = orbit19[5] == x_19k and min(orbit19) == x_19k
        if not (p5_min_ok and (1 << bits) <= x_19k < (1 << (bits + 1))):
            foil1b_plus5k_violations += 1

        foil1b_rows.append(
            {
                "B": bits,
                "k_5": k_5,
                "x_5k": x_5k,
                "minus_k_ballot_ok": ballot_ok and period3_ok,
                "k_19": k_19,
                "x_19k": x_19k,
                "plus_5k_forward_min_ok": p5_min_ok,
            }
        )

    # Foil 1c: fixed 3x + 5 bounded-threshold check across B = 6..12
    fixed_3x_plus_5_rows: List[Dict[str, object]] = []
    for bits in range(6, 13):
        horizon = 21 * bits
        survivors = []
        for x0 in range((1 << bits) + 1, 1 << (bits + 1), 2):
            cur = x0
            ones = 0
            survived = True
            for step in range(1, horizon + 1):
                if cur % 2 == 1:
                    ones += 1
                cur = _offset_shortcut_step(cur, 5)
                if not ((1 << step) < (3**ones)):
                    survived = False
                    break
            if survived:
                survivors.append(x0)
        fixed_3x_plus_5_rows.append({"B": bits, "L": horizon, "survivors": survivors})

    # Foil 1a (3x-1 low height) and Foil 2 (5x+1 x0=7 at B=6)
    foil1a_cycles_in_cone = [
        x0 for x0 in (5, 17) if ballot_cone_depth(x0, max_steps=126, map_name="3x-1") >= 126
    ]
    foil2_5x1_depth = ballot_cone_depth(7, max_steps=126, map_name="5x+1")

    return {
        "shifted_identity_mismatches": shifted_mismatches,
        "foil1a_3x_minus_1_low_cycles_in_cone": foil1a_cycles_in_cone,
        "foil1b_minus_k_violations": foil1b_minus_violations,
        "foil1b_plus_5k_violations": foil1b_plus5k_violations,
        "foil1b_rows": foil1b_rows,
        "foil1c_fixed_3x_plus_5_B6_to_12": fixed_3x_plus_5_rows,
        "foil2_5x_plus_1_x7_depth_cap126": foil2_5x1_depth,
    }


def run_all_stepping_stone_probes() -> Dict[str, object]:
    """Run all Phase-3 adversarial stepping-stone probes for Units 1, 2, and 3."""
    return {
        "unit1_anf_polynomial": probe_unit1_polynomial_anf_degree(),
        "unit2_supercritical_evacuation": probe_unit2_supercritical_subhorizon_evacuation(),
        "unit3_offset_dominance_and_foils": probe_unit3_offset_dominance_and_growing_foils(),
    }
