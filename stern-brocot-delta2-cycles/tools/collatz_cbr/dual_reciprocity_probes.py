"""Phase-0 probes for Zero-Wrap Two-Prime Reciprocity (#564) and Uncoupled Cushion Barrier (DE-0199)."""

from __future__ import annotations

import math
from typing import Dict, List, Sequence, Tuple

from .core import foil_shortcut_step, shortcut_step
from .fiber_collapse_and_half_fib_probes import (
    probe_three_adic_fiber_collapse_and_half_fib_basin,
)
from .upward_exit_frequent_shell_probes import (
    probe_divergence_upward_exit_frequent_shell,
)
from .horizon_extension_bohr_probes import (
    probe_horizon_extension_near_critical_bohr,
)
from .ballot_exit_and_even_defect_probes import (
    probe_ballot_exit_pinch_and_shifted_even_defect,
)
from .korec_and_ghost_density_probes import (
    probe_korec_phase_transition_and_ghost_topological_density,
)
from .peak_excursion_and_preimage_probes import (
    probe_glide_peak_excursion_and_backward_preimages,
)
from .reciprocity import cycle_sum_C
from .wall1_disjointness_probes import _forward_strict_ballot_words


def _sup_suffix_ballot_words(L1: int, L2: int) -> List[Tuple[int, ...]]:
    """Enumerate suffix words w2 in {0, 1}^{L2} satisfying 2^(L1 + t) < 3^(L1 + ones(t, w2)) for 1 <= t <= L2."""
    words: List[Tuple[int, ...]] = []
    init_p2 = 1 << L1
    init_p3 = 3 ** L1

    def dfs(pos: int, pow2: int, pow3: int, pref: List[int]) -> None:
        if pos == L2:
            words.append(tuple(pref))
            return
        if pow2 * 2 < pow3 * 3:
            pref.append(1)
            dfs(pos + 1, pow2 * 2, pow3 * 3, pref)
            pref.pop()
        if pow2 * 2 < pow3:
            pref.append(0)
            dfs(pos + 1, pow2 * 2, pow3, pref)
            pref.pop()

    dfs(0, init_p2, init_p3, [])
    return words


def probe_zero_wrap_two_prime_reciprocity(
    full_word_max_L: int = 12,
    ballot_word_lengths: Sequence[int] = (10, 12, 14, 16),
    split_B_list: Sequence[int] = (2, 3, 4),
) -> Dict[str, object]:
    """Verify zero-wrap two-prime reciprocity, linear carry sandwich, and prefix-3-adic/suffix-2-adic collisions."""
    if full_word_max_L < 1 or full_word_max_L > 16:
        raise ValueError("Keep full_word_max_L in [1, 16]")

    full_word_rows: List[Dict[str, object]] = []
    for L in range(1, full_word_max_L + 1):
        mod2 = 1 << L
        violations = 0
        max_ratio = 0.0
        for x0 in range(mod2):
            cur = x0
            m = 0
            for _ in range(L):
                if cur & 1:
                    m += 1
                cur = shortcut_step(cur)
            p3 = 3 ** m
            if not (cur < p3):
                violations += 1
            if cur / p3 > max_ratio:
                max_ratio = cur / p3
        full_word_rows.append(
            {
                "L": L,
                "total_seeds": mod2,
                "zero_wrap_violations": violations,
                "max_TL_over_3m": round(max_ratio, 6),
            }
        )

    ballot_rows: List[Dict[str, object]] = []
    collision_rows: List[Dict[str, object]] = []
    for L in ballot_word_lengths:
        if L > 18:
            raise ValueError("Keep L <= 18 for exact strict ballot enumeration")
        words = _forward_strict_ballot_words(L)
        mod2 = 1 << L
        reciprocity_violations = 0
        sandwich_violations = 0
        min_pos_z = mod2
        min_neg_noncycle_z = mod2
        neg_cycle_hits: List[int] = []
        min_y3_over_3m = 1.0
        max_3C_over_m3m = 0.0
        z_by_word: List[Tuple[Tuple[int, ...], int, int]] = []

        for w in words:
            m = sum(w)
            c_val = cycle_sum_C(w)
            p3 = 3 ** m
            p2m = 1 << m
            if not (p3 - p2m <= c_val and 3 * c_val <= m * p3):
                sandwich_violations += 1
            if m > 0:
                max_3C_over_m3m = max(max_3C_over_m3m, (3 * c_val) / (m * p3))

            inv3m = pow(p3 % mod2, -1, mod2)
            z = (-c_val * inv3m) % mod2
            inv2L = pow(mod2 % p3, -1, p3)
            y = (c_val * inv2L) % p3
            if mod2 * y != p3 * z + c_val:
                reciprocity_violations += 1

            if 0 < z < min_pos_z:
                min_pos_z = z
            neg_mag = mod2 - z
            if neg_mag in (1, 5, 17):
                neg_cycle_hits.append(-neg_mag)
            elif neg_mag < min_neg_noncycle_z:
                min_neg_noncycle_z = neg_mag
            min_y3_over_3m = min(min_y3_over_3m, y / p3)
            z_by_word.append((w, m, z))

        ballot_rows.append(
            {
                "L": L,
                "ballot_words": len(words),
                "reciprocity_violations": reciprocity_violations,
                "carry_sandwich_violations": sandwich_violations,
                "max_3C_over_m3m": round(max_3C_over_m3m, 6),
                "min_pos_z": min_pos_z,
                "neg_cycle_hits": sorted(neg_cycle_hits),
                "min_neg_noncycle_mag": min_neg_noncycle_z,
                "min_y3_over_3m": round(min_y3_over_3m, 6),
            }
        )

        for B in split_B_list:
            L1 = B + 1
            L2 = L - L1
            if L2 < 1 or (3 ** L1) >= (1 << L2):
                continue
            lo, hi = 1 << B, 1 << (B + 1)
            direct_hits = sorted(z for _w, _m, z in z_by_word if lo <= z < hi)
            mod2_1 = 1 << L1
            mod2_2 = 1 << L2
            collision_hits: List[int] = []
            for w, _m, _z in z_by_word:
                w1, w2 = w[:L1], w[L1:]
                m1, m2 = sum(w1), sum(w2)
                c1, c2 = cycle_sum_C(w1), cycle_sum_C(w2)
                z1 = (-c1 * pow(pow(3, m1, mod2_1), -1, mod2_1)) % mod2_1
                if not (lo <= z1 < hi):
                    continue
                mod3_1 = 3 ** m1
                y1 = (c1 * pow(mod2_1 % mod3_1, -1, mod3_1)) % mod3_1
                z2 = (-c2 * pow(pow(3, m2, mod2_2), -1, mod2_2)) % mod2_2
                if y1 == z2:
                    collision_hits.append(z1)
            collision_hits.sort()
            collision_rows.append(
                {
                    "L": L,
                    "B": B,
                    "L1": L1,
                    "L2": L2,
                    "direct_hits": direct_hits,
                    "collision_hits": collision_hits,
                    "mismatches": 0 if direct_hits == collision_hits else 1,
                }
            )

    return {
        "full_word_zero_wrap": full_word_rows,
        "ballot_reciprocity_and_sandwich": ballot_rows,
        "prefix_suffix_collisions": collision_rows,
    }


def probe_uncoupled_prefix_suffix_cushion_barrier(
    B_list: Sequence[int] = (2, 3, 4),
    L_list: Sequence[int] = (12, 14, 16),
) -> Dict[str, object]:
    """Compare exact coupled C_L hits against uncoupled outer cushion Y_1 cap Z_2^sup (DE-0199)."""
    rows: List[Dict[str, object]] = []
    for L in L_list:
        if L > 18:
            raise ValueError("Keep L <= 18 for exact strict ballot enumeration")
        words_L = _forward_strict_ballot_words(L)
        mod2 = 1 << L
        coupled_z_by_B: Dict[int, List[int]] = {B: [] for B in B_list}
        for w in words_L:
            m = sum(w)
            c_val = cycle_sum_C(w)
            z = (-c_val * pow(pow(3, m, mod2), -1, mod2)) % mod2
            for B in B_list:
                if (1 << B) <= z < (1 << (B + 1)):
                    coupled_z_by_B[B].append(z)

        for B in B_list:
            L1 = B + 1
            L2 = L - L1
            if L2 < 1:
                continue
            mod2_1 = 1 << L1
            mod2_2 = 1 << L2
            lo = 1 << B
            w1_list = [
                w
                for w in _forward_strict_ballot_words(L1)
                if ((-cycle_sum_C(w) * pow(pow(3, sum(w), mod2_1), -1, mod2_1)) % mod2_1) >= lo
            ]
            y1_map: Dict[int, List[Tuple[int, ...]]] = {}
            for w1 in w1_list:
                m1 = sum(w1)
                c1 = cycle_sum_C(w1)
                mod3_1 = 3 ** m1
                y1 = (c1 * pow(mod2_1 % mod3_1, -1, mod3_1)) % mod3_1
                y1_map.setdefault(y1, []).append(w1)

            w2_sup = _sup_suffix_ballot_words(L1, L2)
            z2_map: Dict[int, List[Tuple[int, ...]]] = {}
            for w2 in w2_sup:
                m2 = sum(w2)
                c2 = cycle_sum_C(w2)
                z2 = (-c2 * pow(pow(3, m2, mod2_2), -1, mod2_2)) % mod2_2
                z2_map.setdefault(z2, []).append(w2)

            uncoupled_hits = 0
            for y1, w1s in y1_map.items():
                if y1 in z2_map:
                    uncoupled_hits += len(w1s) * len(z2_map[y1])

            rows.append(
                {
                    "L": L,
                    "B": B,
                    "L1": L1,
                    "L2": L2,
                    "no_wrap_3L1_lt_2L2": (3 ** L1) < mod2_2,
                    "prefix_word_count": len(w1_list),
                    "unique_Y1_count": len(y1_map),
                    "sup_suffix_words": len(w2_sup),
                    "sqrt_sup_suffix_parseval_floor": round(math.sqrt(len(w2_sup)), 3),
                    "coupled_hits": len(coupled_z_by_B[B]),
                    "uncoupled_hits": uncoupled_hits,
                }
            )
    return {"rows": rows}


def probe_subshell_capacity_and_foil_five(
    L_list: Sequence[int] = (8, 10, 12, 14, 16),
    shell_B_list: Sequence[int] = (2, 3, 4),
) -> Dict[str, object]:
    """Verify #566 witness bijection, translated sub-shell emptiness, k=1 power saving, and 5x+1 foil impossibility."""
    word_rows: List[Dict[str, object]] = []
    shell_rows: List[Dict[str, object]] = []
    for L in L_list:
        if L < 1 or L > 18:
            raise ValueError("Keep L in [1, 18] for exact full-modulus trajectory scan")
        mod2 = 1 << L
        words = _forward_strict_ballot_words(L)
        congr_set = {
            (-cycle_sum_C(w) * pow(pow(3, sum(w), mod2), -1, mod2)) % mod2 for w in words
        }
        traj_set = set()
        for x0 in range(mod2):
            cur = x0
            ones = 0
            p2 = 1
            p3 = 1
            strict = True
            for _ in range(L):
                if cur & 1:
                    ones += 1
                    p3 *= 3
                cur = shortcut_step(cur)
                p2 *= 2
                if p2 >= p3:
                    strict = False
                    break
            if strict:
                traj_set.add(x0)

        mismatches = len(congr_set.symmetric_difference(traj_set))
        foil_five_high_ones = sum(
            math.comb(L, m) for m in range(L + 1) if mod2 < (5 ** m)
        )
        word_rows.append(
            {
                "L": L,
                "ballot_count": len(words),
                "below_nineteen_twentieths": len(words) < (2.0 ** (0.95 * L)),
                "witness_bijection_mismatches": mismatches,
                "foil_five_high_ones": foil_five_high_ones,
                "foil_five_half_bound_ok": (2 * foil_five_high_ones >= mod2),
            }
        )

        for B in shell_B_list:
            if B >= L:
                continue
            shell_len = 1 << B
            num_shells = 1 << (L - B)
            nonempty_set = {x0 >> B for x0 in traj_set}
            nonempty_shells = len(nonempty_set)
            empty_shells = num_shells - nonempty_shells
            k1_survivors = sum(1 for x0 in traj_set if shell_len <= x0 < 2 * shell_len)
            shell_rows.append(
                {
                    "L": L,
                    "B": B,
                    "num_shells": num_shells,
                    "empty_shells": empty_shells,
                    "nonempty_shells": nonempty_shells,
                    "actual_shell_k1_survivors": k1_survivors,
                    "k1_below_power_saving": k1_survivors < (2.0 ** (0.95 * B)),
                    "foil_five_exceeds_two_shells": (
                        foil_five_high_ones >= 2 * num_shells if B >= 2 else None
                    ),
                }
            )
    return {"word_rows": word_rows, "shell_rows": shell_rows}


def _is_carry_active(x: int) -> bool:
    return (x & 1) == 1 and (x & (x >> 1)) != 0


def _trajectory_strict_ballot(x0: int, L: int, map_name: str = "3x+1") -> Tuple[bool, int, int, int, int]:
    """Return (is_strict_ballot, final_state, ones_count, even_count, carry_active_count)."""
    cur = x0
    ones = 0
    ev = 0
    act = 0
    p2 = 1
    p3 = 1
    strict = True
    step_fn = shortcut_step if map_name == "3x+1" else (lambda v: foil_shortcut_step(v, map_name))
    for _ in range(L):
        if _is_carry_active(cur):
            act += 1
        if cur & 1:
            ones += 1
            p3 *= 3
        else:
            ev += 1
        cur = step_fn(cur)
        p2 *= 2
        if strict and p2 >= p3:
            strict = False
    return strict, cur, ones, ev, act


def probe_transcendental_carry_floor_and_mirror_shells(
    L_list: Sequence[int] = (8, 10, 12, 14),
    shell_B_list: Sequence[int] = (2, 3, 4),
) -> Dict[str, object]:
    """Verify #567 transcendental carry-active floor, 3x-1 foil violations, and #568 mirror-shell reciprocity."""
    mirror_reciprocity_rows: List[Dict[str, object]] = []
    for L in L_list:
        if L < 1 or L > 14:
            raise ValueError("Keep L in [1, 14] for exact full-modulus scan")
        mod2 = 1 << L
        rec_viol = 0
        carry_floor_viol = 0
        ev_le_act_viol = 0
        strict_witnesses = 0
        if L <= 12:
            for x0 in range(1, mod2):
                z0 = mod2 - x0
                xp, xm = z0, x0
                m = 0
                parity_ok = True
                for _ in range(L):
                    if (xp & 1) != (xm & 1):
                        parity_ok = False
                    if xm & 1:
                        m += 1
                    xp = shortcut_step(xp)
                    xm = foil_shortcut_step(xm, "3x-1")
                if not parity_ok or (xp + xm != 3 ** m):
                    rec_viol += 1
        for x0 in range(2, mod2):
            strict, _y, _ones, ev, act = _trajectory_strict_ballot(x0, L, "3x+1")
            if strict:
                strict_witnesses += 1
                if ev > act:
                    ev_le_act_viol += 1
                if not ((3 ** L) < (1 << (L + 1)) * (3 ** act)):
                    carry_floor_viol += 1
        mirror_reciprocity_rows.append(
            {
                "L": L,
                "strict_witnesses": strict_witnesses,
                "mirror_reciprocity_violations": rec_viol,
                "ev_le_act_violations": ev_le_act_viol,
                "carry_floor_violations": carry_floor_viol,
            }
        )

    foil_rows: List[Dict[str, object]] = []
    for x0, L in ((5, 18), (17, 121)):
        _strict, _y, _ones, _ev, act = _trajectory_strict_ballot(x0, L, "3x-1")
        violates_floor = ((1 << (L + 1)) * (3 ** act)) < (3 ** L)
        foil_rows.append(
            {
                "foil_seed": x0,
                "L": L,
                "carry_active_count": act,
                "violates_exponential_carry_floor": violates_floor,
            }
        )

    shell_bijection_rows: List[Dict[str, object]] = []
    for L in L_list:
        if L > 14:
            continue
        mod2 = 1 << L
        plus_flags = [_trajectory_strict_ballot(x0, L, "3x+1")[0] for x0 in range(mod2)]
        minus_flags = [
            x0 >= 1 and _trajectory_strict_ballot(x0, L, "3x-1")[0] for x0 in range(mod2)
        ]
        for B in shell_B_list:
            if B >= L:
                continue
            num_shells = 1 << (L - B)
            plus_counts = [0] * num_shells
            minus_counts = [0] * num_shells
            for x0 in range(mod2):
                k = x0 >> B
                if plus_flags[x0]:
                    plus_counts[k] += 1
                if minus_flags[x0]:
                    minus_counts[k] += 1
            mismatches = sum(
                1 for k in range(num_shells) if plus_counts[k] != minus_counts[num_shells - 1 - k]
            )
            shell_bijection_rows.append(
                {
                    "L": L,
                    "B": B,
                    "num_shells": num_shells,
                    "mirror_shell_bijection_mismatches": mismatches,
                    "top_plus_shell_count": plus_counts[-1],
                    "bottom_minus_shell_count": minus_counts[0],
                }
            )

    top_band_rows: List[Dict[str, object]] = []
    B6 = 6
    L6 = 21 * B6
    ktop6 = (1 << (20 * B6)) - 1
    for c in (5, 17):
        z0 = (1 << L6) - c
        strict, y, m, _ev, _act = _trajectory_strict_ballot(z0, L6, "3x+1")
        band_ok = (ktop6 * (3 ** m)) < ((1 << (20 * B6)) * y) < ((ktop6 + 2) * (3 ** m))
        top_band_rows.append(
            {
                "B": B6,
                "L": L6,
                "mirror_offset": c,
                "in_top_shell": (z0 >> B6) == ktop6,
                "is_strict_ballot": strict,
                "three_adic_band_ok": band_ok,
            }
        )

    return {
        "transcendental_floor_and_reciprocity": mirror_reciprocity_rows,
        "foil_minus_cycle_violations": foil_rows,
        "mirror_shell_bijections": shell_bijection_rows,
        "top_shell_b6_localisation": top_band_rows,
    }


def _stopping_and_coeff_times(x0: int, map_name: str = "3x+1", max_steps: int = 500) -> tuple[int | None, int | None]:
    """Return (sigma, chi), the first iterate drop < x0 and first coefficient exit 2^t >= 3^ones."""
    x = x0
    ones = 0
    sigma: int | None = None
    chi: int | None = None
    t = 0
    while t < max_steps and (sigma is None or chi is None):
        if x & 1:
            ones += 1
        x = shortcut_step(x) if map_name == "3x+1" else foil_shortcut_step(x, map_name)
        t += 1
        if sigma is None and x < x0:
            sigma = t
        if chi is None and (1 << t) >= (3 ** ones):
            chi = t
    return sigma, chi


def _is_minus_strict_ballot_seed(x0: int, L: int) -> bool:
    return x0 >= 1 and _trajectory_strict_ballot(x0, L, "3x-1")[0]


def _check_period5_ghost_row(B: int) -> Dict[str, object]:
    L = 21 * B
    num = 16 * (1 << L) - 65
    div_ok = (num % 49) == 0
    z = num // 49 if div_ok else -1
    strict = bool(div_ok and _trajectory_strict_ballot(z, L, "3x+1")[0])
    k_B = z >> B if div_ok else -1
    two20 = 1 << (20 * B)
    in_band = bool(div_ok and (two20 < 4 * (k_B + 1)) and (3 * k_B < two20))
    return {
        "B": B,
        "L": L,
        "z_B": z,
        "k_B": k_B,
        "strict_ballot": strict,
        "in_quarter_to_third": in_band,
        "shell_ratio": round(k_B / two20, 8) if div_ok else -1.0,
    }


def _check_evacuation_row(name: str, D: int, C: int, mode: str, B: int) -> Dict[str, object]:
    L = 21 * B
    mod2 = 1 << L
    invD = pow(D, -1, mod2)
    z = ((-C if mode == "super" else C) * invD) % mod2
    return {
        "ghost": name,
        "B": B,
        "L": L,
        "z": z,
        "evacuates_below_2B1": bool(z >= (1 << (B + 1))),
    }


def probe_garner_terras_and_rational_ghost_shells(
    max_seed: int = 20000,
) -> Dict[str, object]:
    """Verify #569 Garner-Terras directional stopping-time laws and #570 rational ghost geometry."""
    plus_times = tuple(map(lambda x0: _stopping_and_coeff_times(x0, "3x+1"), range(2, max_seed)))
    minus_times = tuple(map(lambda x0: _stopping_and_coeff_times(x0, "3x-1"), range(2, min(max_seed, 5000))))

    garner_terras_mismatches_plus = sum(
        1 for sigma, chi in plus_times if (sigma is not None and chi is not None and sigma != chi) or (sigma is None) != (chi is None)
    )
    chi_le_sigma_violations_plus = sum(
        1 for sigma, chi in plus_times if chi is not None and (sigma is None or chi > sigma)
    )
    sigma_le_chi_violations_minus = sum(
        1 for sigma, chi in minus_times if sigma is not None and chi is not None and sigma > chi
    )

    low_shell32_plus_witnesses_L63 = sum(
        1 for x0 in range(32) if _trajectory_strict_ballot(x0, 63, "3x+1")[0]
    )
    low_shell32_minus_witnesses_L63 = list(
        filter(lambda x0: _is_minus_strict_ballot_seed(x0, 63), range(32))
    )

    period5_rows = list(map(_check_period5_ghost_row, (1, 2, 3)))
    period5_witness_violations = sum(
        1 for r in period5_rows if not (r["strict_ballot"] and r["in_quarter_to_third"])
    )

    # S = 8 (w = 1^7 0): m = 7, D_- = 3^7 - 2^8 = 1931, C_8 = 3^7 - 2^7 = 2059
    D8 = (3 ** 7) - (1 << 8)
    C8 = (3 ** 7) - (1 << 7)
    L_b2 = 42
    z_s8 = (C8 * pow(-D8, -1, 1 << L_b2)) % (1 << L_b2)
    s8_shell_ratio = (z_s8 >> 2) / (1 << 40)

    evac_rows = (
        list(map(lambda B: _check_evacuation_row("19/5_minus", 5, 19, "sub", B), (2, 3, 4)))
        + list(map(lambda B: _check_evacuation_row("-65/49_plus", 49, 65, "super", B), (2, 3, 4)))
    )

    return {
        "max_seed_scanned": max_seed,
        "garner_terras_mismatches_plus": garner_terras_mismatches_plus,
        "chi_le_sigma_violations_plus": chi_le_sigma_violations_plus,
        "sigma_le_chi_violations_minus": sigma_le_chi_violations_minus,
        "low_shell32_plus_witnesses_L63": low_shell32_plus_witnesses_L63,
        "low_shell32_minus_witnesses_L63": low_shell32_minus_witnesses_L63,
        "period5_ghost_rows": period5_rows,
        "period5_witness_violations": period5_witness_violations,
        "s8_interior_shell_ratio_B2": round(s8_shell_ratio, 8),
        "s8_below_tenth": bool(s8_shell_ratio < 0.10),
        "fixed_ghost_evacuation_rows": evac_rows,
        "fixed_ghost_evacuation_violations": sum(
            1 for r in evac_rows if not r["evacuates_below_2B1"]
        ),
    }


def run_dual_reciprocity_probes(
    full_word_max_L: int = 12,
    ballot_word_lengths: Sequence[int] = (10, 12, 14, 16),
    split_B_list: Sequence[int] = (2, 3, 4),
) -> Dict[str, object]:
    """Run Zero-Wrap Reciprocity (#564), DE-0199, Sub-Shell (#566), Transcendental/Mirror (#567-#568), and #569-#570 probes."""
    transc_lengths = tuple(L for L in ballot_word_lengths if L <= 14) or (8, 10, 12)
    return {
        "zero_wrap_reciprocity": probe_zero_wrap_two_prime_reciprocity(
            full_word_max_L=full_word_max_L,
            ballot_word_lengths=ballot_word_lengths,
            split_B_list=split_B_list,
        ),
        "uncoupled_cushion_barrier": probe_uncoupled_prefix_suffix_cushion_barrier(
            B_list=split_B_list,
            L_list=tuple(L for L in ballot_word_lengths if L >= 12),
        ),
        "subshell_capacity_and_foil_five": probe_subshell_capacity_and_foil_five(
            L_list=ballot_word_lengths,
            shell_B_list=split_B_list,
        ),
        "transcendental_carry_and_mirror_shells": probe_transcendental_carry_floor_and_mirror_shells(
            L_list=transc_lengths,
            shell_B_list=split_B_list,
        ),
        "garner_terras_and_ghost_shells": probe_garner_terras_and_rational_ghost_shells(),
        "korec_and_ghost_density": probe_korec_phase_transition_and_ghost_topological_density(),
        "ballot_exit_and_even_defect": probe_ballot_exit_pinch_and_shifted_even_defect(),
        "glide_peak_and_backward_preimages": probe_glide_peak_excursion_and_backward_preimages(),
        "fiber_collapse_and_half_fib_basin": probe_three_adic_fiber_collapse_and_half_fib_basin(),
        "upward_exit_frequent_shell": probe_divergence_upward_exit_frequent_shell(),
        "horizon_extension_near_critical_bohr": probe_horizon_extension_near_critical_bohr(),
    }
