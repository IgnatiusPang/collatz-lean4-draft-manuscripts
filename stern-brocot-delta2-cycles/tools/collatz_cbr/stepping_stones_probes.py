"""Phase-3 loop-free OOP adversarial stepping-stone probes for Units 1, 2, and 3."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, islice, product
from typing import Dict, List, Sequence, Tuple

from .core import ballot_cone_depth, popcount, shortcut_step


def _word_and_zero_defect(bits: Sequence[bool]) -> Tuple[int, int]:
    def _fold(acc: Tuple[int, int], item: Tuple[int, bool]) -> Tuple[int, int]:
        c_val, z_val = acc
        idx, is_odd = item
        if is_odd:
            return 3 * c_val + (1 << idx), 3 * z_val
        return c_val, z_val + (1 << idx)

    return reduce(_fold, enumerate(bits), (0, 0))


def _offset_shortcut_step(y_val: int, c_val: int) -> int:
    return (3 * y_val + c_val) // 2 if (y_val & 1) else (y_val >> 1)


def _anf_degree_and_monomial_count(truth_table: Sequence[int]) -> Tuple[int, int]:
    size = len(truth_table)
    if size == 0 or (size & (size - 1)) != 0:
        raise ValueError("Truth table length must be a non-zero power of 2")
    n_vars = size.bit_length() - 1

    def _mobius_bit(cur: Tuple[int, ...], bit_idx: int) -> Tuple[int, ...]:
        step = 1 << bit_idx
        return tuple(map(lambda idx: cur[idx] ^ cur[idx ^ step] if (idx & step) else cur[idx], range(size)))

    coeffs = reduce(_mobius_bit, range(n_vars), tuple(truth_table))
    active_degs = tuple(map(popcount, filter(lambda m: coeffs[m] != 0, range(size))))
    return (max(active_degs) if active_degs else -1), len(active_degs)


@dataclass(frozen=True)
class SteppingStonesLegacySuite:
    """Immutable OOP suite unifying Phase-3 stepping-stone probes (Units 1, 2, 3)."""

    def run_unit1_polynomial_anf_degree(
        self,
        full_lengths: Sequence[int] = (6, 8, 10, 12, 14),
        shell_bits: Sequence[int] = (6, 8, 10, 12),
    ) -> Dict[str, object]:
        def _full_row(horizon: int) -> Dict[str, object]:
            if horizon < 2 or horizon > 16:
                raise ValueError("Keep full_lengths in [2, 16]")
            table = tuple(
                map(lambda x0: 1 if (x0 > 0 and ballot_cone_depth(x0, max_steps=horizon) >= horizon) else 0, range(1 << horizon))
            )
            live_table = tuple(map(lambda t: table[4 * t + 3], range(1 << (horizon - 2))))
            deg_full, monos_full = _anf_degree_and_monomial_count(table)
            deg_live, monos_live = _anf_degree_and_monomial_count(live_table)
            return {
                "L": horizon,
                "ballot_count": sum(table),
                "full_deg": deg_full,
                "full_max_deg": horizon,
                "full_monomials": monos_full,
                "live_core_deg": deg_live,
                "live_core_dim": horizon - 2,
                "live_core_monomials": monos_live,
            }

        def _shell_row(bits: int) -> Dict[str, object]:
            if bits < 4 or bits > 14:
                raise ValueError("Keep shell_bits in [4, 14]")
            horizon = 2 * bits
            base = 1 << bits
            live_slice = tuple(
                map(lambda t: 1 if ballot_cone_depth(base + 4 * t + 3, max_steps=horizon) >= horizon else 0, range(1 << (bits - 2)))
            )
            deg_live, monos_live = _anf_degree_and_monomial_count(live_slice)
            return {
                "B": bits,
                "L": horizon,
                "live_core_survivors": sum(live_slice),
                "live_core_size": len(live_slice),
                "live_core_deg": deg_live,
                "live_core_dim": bits - 2,
                "live_core_monomials": monos_live,
                "saturated_at_B_minus_2": deg_live == (bits - 2),
            }

        shell_rows = list(map(_shell_row, shell_bits))
        return {
            "full_box_rows": list(map(_full_row, full_lengths)),
            "live_core_shell_rows": shell_rows,
            "all_live_core_saturated": all(map(lambda r: bool(r["saturated_at_B_minus_2"]), shell_rows)),
        }

    def run_unit2_supercritical_subhorizon_evacuation(
        self,
        bits_list: Sequence[int] = (2, 3, 4, 5, 6),
        head_zero_run_cap: int = 10,
    ) -> Dict[str, object]:
        def _for_bits(bits: int):
            if bits < 2 or bits > 8:
                raise ValueError("Keep bits_list in [2, 8]")
            horizon = 21 * bits
            mod_2l = 1 << horizon
            triples = product(range(1, bits + 5), range(1, head_zero_run_cap), range(1, 20 * bits))

            def _check_triple(urb: Tuple[int, int, int]) -> Tuple[int, int, int]:
                u_val, r_val, b_val = urb
                if r_val >= 20 * bits - u_val or b_val > 20 * bits - u_val - r_val:
                    return 0, 0, 0
                period_s = u_val + r_val + b_val
                weight_m = u_val + b_val
                if (1 << period_s) >= (3 ** weight_m):
                    return 0, 0, 0
                denom_d = (3 ** weight_m) - (1 << period_s)
                zero_full = (3 ** b_val) * (((1 << r_val) - 1) * (1 << u_val))
                word_bits = (True,) * u_val + (False,) * r_val + (True,) * b_val
                c_val, z_chk = _word_and_zero_defect(word_bits)
                z_sol = (-c_val * pow(denom_d, -1, mod_2l)) % mod_2l
                return 1, int(z_sol < (1 << (bits + 1))), int(z_chk != zero_full)

            t_res = tuple(map(_check_triple, triples))
            foil3: Tuple[Dict[str, object], ...] = ()
            if bits <= 4:
                top_shell = (1 << (20 * bits)) - 1
                k_top = (mod_2l - 5) >> bits
                k_49 = ((-65 * pow(49, -1, mod_2l)) % mod_2l) >> bits

                def _sup_entry(u_val: int) -> Tuple[Dict[str, object], ...]:
                    b_val = 20 * bits - u_val - 1
                    period_s = 20 * bits
                    weight_m = u_val + b_val
                    if (1 << period_s) >= (3 ** weight_m):
                        return ()
                    denom_d = (3 ** weight_m) - (1 << period_s)
                    c_val = denom_d + (3 ** b_val) * (1 << u_val)
                    k_shell = ((-c_val * pow(denom_d, -1, mod_2l)) % mod_2l) >> bits
                    return (
                        {
                            "u": u_val,
                            "m": weight_m,
                            "S": period_s,
                            "k_shell": k_shell,
                            "k_over_2_20B": round(k_shell / (1 << (20 * bits)), 6),
                        },
                    )

                foil3 = (
                    {
                        "B": bits,
                        "k_top_expected": top_shell,
                        "k_top_hit": k_top,
                        "k_16_49_ratio": round(k_49 / (1 << (20 * bits)), 6),
                        "supercritical_ghost_shells": list(reduce(lambda a, b: a + b, map(_sup_entry, (1, 2, 3)), ())),
                    },
                )

            def _head_bad(x0: int) -> int:
                if ballot_cone_depth(x0, max_steps=horizon) < horizon:
                    return 0
                vals = tuple(accumulate(range(horizon), lambda cur, _: shortcut_step(cur), initial=x0))[:-1]
                w_bits = tuple(map(lambda v: (v & 1) == 1, vals))
                zero_ends = tuple(map(lambda idx: idx + 1, filter(lambda idx: not w_bits[idx], range(horizon))))
                last_z = zero_ends[-1] if zero_ends else 0
                return int(sum(w_bits[:last_z]) <= 11 * bits)

            wit_bad = sum(map(_head_bad, range((1 << bits) + 1, 1 << (bits + 1), 2))) if bits <= 10 else 0
            return (
                sum(map(lambda r: r[0], t_res)),
                sum(map(lambda r: r[1], t_res)),
                sum(map(lambda r: r[2], t_res)),
                wit_bad,
                foil3,
            )

        rows = tuple(map(_for_bits, bits_list))
        return {
            "supercritical_ghosts_tested": sum(map(lambda r: r[0], rows)),
            "evacuation_violations": sum(map(lambda r: r[1], rows)),
            "trailing_identity_violations": sum(map(lambda r: r[2], rows)),
            "witness_head_floor_violations": sum(map(lambda r: r[3], rows)),
            "foil3_translated_shells": list(reduce(lambda a, b: a + b, map(lambda r: r[4], rows), ())),
        }

    def run_unit3_offset_dominance_and_growing_foils(
        self,
        growing_bits_list: Sequence[int] = (5, 8, 12, 16, 20),
    ) -> Dict[str, object]:
        def _shift_bad(cx: Tuple[int, int]) -> int:
            c_val, x0 = cx
            vals = tuple(accumulate(range(12), lambda cur, _: _offset_shortcut_step(cur, c_val), initial=x0))
            w_bits = tuple(map(lambda v: (v & 1) == 1, vals[:-1]))
            ones = sum(w_bits)
            _, zero_c = _word_and_zero_defect(w_bits)
            return int((1 << 12) * (vals[-1] + c_val) != (3 ** ones) * (x0 + c_val) + c_val * zero_c)

        shifted_mism = sum(map(_shift_bad, product((1, -1, 5, -7, -53, 35), range(1, 100, 2))))

        def _foil1b_row(bits: int) -> Tuple[int, int, Dict[str, object]]:
            lo_5 = (1 << bits) // 5 + 1
            k_5 = next(filter(lambda k: (k & 1) == 1 and k % 3 != 0, range(lo_5, lo_5 + 20)))
            x_5k = 5 * k_5
            vals5 = tuple(accumulate(range(59), lambda cur, _: _offset_shortcut_step(cur, -k_5), initial=x_5k))

            def _check_b(acc: Tuple[bool, int], item: Tuple[int, int]) -> Tuple[bool, int]:
                ok, p3 = acc
                step_num, val = item
                np3 = p3 * 3 if (val & 1) else p3
                return ok and ((1 << step_num) < np3), np3

            ballot_ok = reduce(_check_b, enumerate(vals5, start=1), (True, 1))[0]
            p3_ok = _offset_shortcut_step(_offset_shortcut_step(_offset_shortcut_step(x_5k, -k_5), -k_5), -k_5) == x_5k
            m_bad = int(not (ballot_ok and p3_ok and (1 << bits) <= x_5k < (1 << (bits + 1))))

            lo_19 = (1 << bits) // 19 + 1
            k_19 = next(filter(lambda k: (k & 1) == 1 and (bits < 6 or k % 3 != 0), range(lo_19, lo_19 + 40)))
            x_19k = 19 * k_19
            orb19 = tuple(accumulate(range(5), lambda cur, _: _offset_shortcut_step(cur, 5 * k_19), initial=x_19k))
            p5_min_ok = orb19[5] == x_19k and min(orb19) == x_19k
            p_bad = int(not (p5_min_ok and (1 << bits) <= x_19k < (1 << (bits + 1))))
            return m_bad, p_bad, {
                "B": bits,
                "k_5": k_5,
                "x_5k": x_5k,
                "minus_k_ballot_ok": ballot_ok and p3_ok,
                "k_19": k_19,
                "x_19k": x_19k,
                "plus_5k_forward_min_ok": p5_min_ok,
            }

        f1b = tuple(map(_foil1b_row, growing_bits_list))

        def _fixed_3p5_row(bits: int) -> Dict[str, object]:
            horizon = 21 * bits

            def _surv(x0: int) -> bool:
                def _adv(st: Tuple[int, int, bool], step_num: int) -> Tuple[int, int, bool]:
                    cur, p3, ok = st
                    if not ok:
                        return st
                    np3 = p3 * 3 if (cur & 1) else p3
                    return _offset_shortcut_step(cur, 5), np3, (1 << step_num) < np3

                return reduce(_adv, range(1, horizon + 1), (x0, 1, True))[2]

            return {
                "B": bits,
                "L": horizon,
                "survivors": list(filter(_surv, range((1 << bits) + 1, 1 << (bits + 1), 2))),
            }

        foil1a_cycles = list(filter(lambda x0: ballot_cone_depth(x0, max_steps=126, map_name="3x-1") >= 126, (5, 17)))
        return {
            "shifted_identity_mismatches": shifted_mism,
            "foil1a_3x_minus_1_low_cycles_in_cone": foil1a_cycles,
            "foil1b_minus_k_violations": sum(map(lambda r: r[0], f1b)),
            "foil1b_plus_5k_violations": sum(map(lambda r: r[1], f1b)),
            "foil1b_rows": list(map(lambda r: r[2], f1b)),
            "foil1c_fixed_3x_plus_5_B6_to_12": list(map(_fixed_3p5_row, range(6, 13))),
            "foil2_5x_plus_1_x7_depth_cap126": ballot_cone_depth(7, max_steps=126, map_name="5x+1"),
        }


def probe_unit1_polynomial_anf_degree(
    full_lengths: Sequence[int] = (6, 8, 10, 12, 14),
    shell_bits: Sequence[int] = (6, 8, 10, 12),
) -> Dict[str, object]:
    """Probe Unit 1: measure `F_2` ANF polynomial degree on `[0, 2^L)` and live-core."""
    return SteppingStonesLegacySuite().run_unit1_polynomial_anf_degree(
        full_lengths=full_lengths,
        shell_bits=shell_bits,
    )


def probe_unit2_supercritical_subhorizon_evacuation(
    bits_list: Sequence[int] = (2, 3, 4, 5, 6),
    head_zero_run_cap: int = 10,
) -> Dict[str, object]:
    """Probe Unit 2 + Foil 3: sub-horizon supercritical evacuation and translated shells."""
    return SteppingStonesLegacySuite().run_unit2_supercritical_subhorizon_evacuation(
        bits_list=bits_list,
        head_zero_run_cap=head_zero_run_cap,
    )


def probe_unit3_offset_dominance_and_growing_foils(
    growing_bits_list: Sequence[int] = (5, 8, 12, 16, 20),
) -> Dict[str, object]:
    """Probe Unit 3: universal `3x+c` shifted-defect identity and Foils 1a, 1b, 1c, 2."""
    return SteppingStonesLegacySuite().run_unit3_offset_dominance_and_growing_foils(
        growing_bits_list=growing_bits_list,
    )


def run_all_stepping_stone_probes() -> Dict[str, object]:
    """Run all Phase-3 adversarial stepping-stone probes for Units 1, 2, and 3."""
    suite = SteppingStonesLegacySuite()
    return {
        "unit1_anf_polynomial": suite.run_unit1_polynomial_anf_degree(),
        "unit2_supercritical_evacuation": suite.run_unit2_supercritical_subhorizon_evacuation(),
        "unit3_offset_dominance_and_foils": suite.run_unit3_offset_dominance_and_growing_foils(),
    }


__all__ = [
    "SteppingStonesLegacySuite",
    "probe_unit1_polynomial_anf_degree",
    "probe_unit2_supercritical_subhorizon_evacuation",
    "probe_unit3_offset_dominance_and_growing_foils",
    "run_all_stepping_stone_probes",
]

# APAF Bioinformatics | stepping_stones_probes.py | Approved | 2026-12-19
