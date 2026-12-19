"""Phase-0 loop-free OOP probes for Zero-Wrap Two-Prime Reciprocity (#564) and Uncoupled Cushion Barrier."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, islice, takewhile
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .core import (
    foil_shortcut_step,
    forward_strict_ballot_words,
    is_carry_active,
    shortcut_step,
)
from .legacy_ballot_shell_probes import (
    probe_ballot_exit_pinch_and_shifted_even_defect,
    probe_divergence_upward_exit_frequent_shell,
    probe_glide_peak_excursion_and_backward_preimages,
    probe_three_adic_fiber_collapse_and_half_fib_basin,
)
from .legacy_fourier_bohr_probes import (
    probe_horizon_extension_near_critical_bohr,
    probe_korec_phase_transition_and_ghost_topological_density,
)
from .reciprocity import cycle_sum_C


def _sup_suffix_ballot_words(l1_len: int, l2_len: int) -> List[Tuple[int, ...]]:
    def _expand(states: Tuple[Tuple[Tuple[int, ...], int, int], ...], _pos: int):
        def _kids(st: Tuple[Tuple[int, ...], int, int]):
            pref, p2, p3 = st
            np2 = p2 << 1
            out1 = ((pref + (1,), np2, p3 * 3),) if np2 < p3 * 3 else ()
            out0 = ((pref + (0,), np2, p3),) if np2 < p3 else ()
            return out1 + out0

        return reduce(lambda a, b: a + b, map(_kids, states), ())

    return list(map(lambda st: st[0], reduce(_expand, range(l2_len), (((), 1 << l1_len, 3 ** l1_len),))))


def _trajectory_strict_ballot(x0: int, word_len: int, map_name: str = "3x+1") -> Tuple[bool, int, int, int, int]:
    step = shortcut_step if map_name == "3x+1" else (lambda v: foil_shortcut_step(v, map_name))

    def _adv(state: Tuple[bool, int, int, int, int, int, int], _t: int):
        strict, cur, ones, ev, act, p2, p3 = state
        is_odd = (cur & 1) == 1
        n_act = act + (1 if is_carry_active(cur) else 0)
        n_ones = ones + (1 if is_odd else 0)
        n_ev = ev + (0 if is_odd else 1)
        np2 = p2 << 1
        np3 = p3 * 3 if is_odd else p3
        return strict and (np2 < np3), step(cur), n_ones, n_ev, n_act, np2, np3

    strict, end_x, ones, ev, act, _, _ = reduce(_adv, range(word_len), (True, x0, 0, 0, 0, 1, 1))
    return strict, end_x, ones, ev, act


def _stopping_and_coeff_times(
    x0: int,
    map_name: str = "3x+1",
    max_steps: int = 500,
) -> Tuple[Optional[int], Optional[int]]:
    step = shortcut_step if map_name == "3x+1" else (lambda v: foil_shortcut_step(v, map_name))

    def _adv(state: Tuple[int, int, int, int, Optional[int], Optional[int]], t_idx: int):
        cur, p2, p3, _t, sig, chi = state
        if sig is not None and chi is not None:
            return state
        np2 = p2 << 1
        np3 = p3 * 3 if (cur & 1) else p3
        nxt = step(cur)
        step_num = t_idx + 1
        n_sig = step_num if (sig is None and nxt < x0) else sig
        n_chi = step_num if (chi is None and np2 >= np3) else chi
        return nxt, np2, np3, step_num, n_sig, n_chi

    stream = islice(accumulate(range(max_steps), _adv, initial=(x0, 1, 1, 0, None, None)), 1, None)
    hit = next(filter(lambda st: st[4] is not None and st[5] is not None, stream), None)
    if hit is None:
        last = reduce(lambda st, t: st if (st[4] is not None and st[5] is not None) else _adv(st, t), range(max_steps), (x0, 1, 1, 0, None, None))
        return last[4], last[5]
    return hit[4], hit[5]


def _check_period5_ghost_row(b_len: int) -> Dict[str, object]:
    word_len = 21 * b_len
    num = 16 * (1 << word_len) - 65
    div_ok = (num % 49) == 0
    z_val = num // 49 if div_ok else -1
    strict = bool(div_ok and _trajectory_strict_ballot(z_val, word_len, "3x+1")[0])
    k_b = z_val >> b_len if div_ok else -1
    two20 = 1 << (20 * b_len)
    return {
        "B": b_len,
        "L": word_len,
        "z_B": z_val,
        "k_B": k_b,
        "strict_ballot": strict,
        "in_quarter_to_third": bool(div_ok and (two20 < 4 * (k_b + 1)) and (3 * k_b < two20)),
        "shell_ratio": round(k_b / two20, 8) if div_ok else -1.0,
    }


def _check_evacuation_row(name: str, d_val: int, c_val: int, mode: str, b_len: int) -> Dict[str, object]:
    word_len = 21 * b_len
    mod2 = 1 << word_len
    inv_d = pow(d_val, -1, mod2)
    z_val = ((-c_val if mode == "super" else c_val) * inv_d) % mod2
    return {
        "ghost": name,
        "B": b_len,
        "L": word_len,
        "z": z_val,
        "evacuates_below_2B1": bool(z_val >= (1 << (b_len + 1))),
    }


@dataclass(frozen=True)
class DualReciprocityLegacySuite:
    """Immutable OOP suite unifying Zero-Wrap Reciprocity (#564-#570) and DE-0199 probes."""

    def run_zero_wrap_two_prime_reciprocity(
        self,
        full_word_max_L: int = 12,
        ballot_word_lengths: Sequence[int] = (10, 12, 14, 16),
        split_B_list: Sequence[int] = (2, 3, 4),
    ) -> Dict[str, object]:
        if full_word_max_L < 1 or full_word_max_L > 16:
            raise ValueError("Keep full_word_max_L in [1, 16]")

        def _full_row(word_len: int) -> Dict[str, object]:
            mod2 = 1 << word_len

            def _eval_x0(x0: int) -> Tuple[int, float]:
                def _adv(st: Tuple[int, int], _t: int) -> Tuple[int, int]:
                    cur, ones = st
                    return shortcut_step(cur), ones + (cur & 1)

                end_x, ones = reduce(_adv, range(word_len), (x0, 0))
                p3 = 3 ** ones
                return int(not (end_x < p3)), end_x / p3

            res = tuple(map(_eval_x0, range(mod2)))
            return {
                "L": word_len,
                "total_seeds": mod2,
                "zero_wrap_violations": sum(map(lambda r: r[0], res)),
                "max_TL_over_3m": round(max(map(lambda r: r[1], res)), 6),
            }

        def _ballot_and_coll(word_len: int) -> Tuple[Dict[str, object], Tuple[Dict[str, object], ...]]:
            if word_len > 18:
                raise ValueError("Keep L <= 18 for exact strict ballot enumeration")
            words = forward_strict_ballot_words(word_len)
            mod2 = 1 << word_len

            def _eval_word(w: Tuple[int, ...]):
                m_val = sum(w)
                c_val = cycle_sum_C(w)
                p3 = 3 ** m_val
                p2m = 1 << m_val
                sw_bad = int(not (p3 - p2m <= c_val and 3 * c_val <= m_val * p3))
                ratio_c = (3 * c_val) / (m_val * p3) if m_val > 0 else 0.0
                z_val = (-c_val * pow(p3 % mod2, -1, mod2)) % mod2
                y_val = (c_val * pow(mod2 % p3, -1, p3)) % p3
                rec_bad = int(mod2 * y_val != p3 * z_val + c_val)
                return w, m_val, z_val, sw_bad, rec_bad, ratio_c, y_val / p3

            recs = tuple(map(_eval_word, words))
            z_vals = tuple(map(lambda r: r[2], recs))
            pos_z = tuple(filter(lambda z: z > 0, z_vals))
            neg_mags = tuple(map(lambda z: mod2 - z, z_vals))
            neg_cycle_hits = sorted(map(lambda nm: -nm, filter(lambda nm: nm in (1, 5, 17), neg_mags)))
            neg_noncycle = tuple(filter(lambda nm: nm not in (1, 5, 17), neg_mags))
            b_row: Dict[str, object] = {
                "L": word_len,
                "ballot_words": len(words),
                "reciprocity_violations": sum(map(lambda r: r[4], recs)),
                "carry_sandwich_violations": sum(map(lambda r: r[3], recs)),
                "max_3C_over_m3m": round(max(map(lambda r: r[5], recs), default=0.0), 6),
                "min_pos_z": min(pos_z) if pos_z else mod2,
                "neg_cycle_hits": neg_cycle_hits,
                "min_neg_noncycle_mag": min(neg_noncycle) if neg_noncycle else mod2,
                "min_y3_over_3m": round(min(map(lambda r: r[6], recs), default=1.0), 6),
            }

            def _coll_for_b(b_len: int) -> Tuple[Dict[str, object], ...]:
                l1_len = b_len + 1
                l2_len = word_len - l1_len
                if l2_len < 1 or (3 ** l1_len) >= (1 << l2_len):
                    return ()
                lo, hi = 1 << b_len, 1 << (b_len + 1)
                direct_hits = sorted(filter(lambda z: lo <= z < hi, z_vals))
                mod2_1, mod2_2 = 1 << l1_len, 1 << l2_len

                def _match_split(rec) -> Optional[int]:
                    w = rec[0]
                    w1, w2 = w[:l1_len], w[l1_len:]
                    m1, m2 = sum(w1), sum(w2)
                    c1, c2 = cycle_sum_C(w1), cycle_sum_C(w2)
                    z1 = (-c1 * pow(pow(3, m1, mod2_1), -1, mod2_1)) % mod2_1
                    if not (lo <= z1 < hi):
                        return None
                    mod3_1 = 3 ** m1
                    y1 = (c1 * pow(mod2_1 % mod3_1, -1, mod3_1)) % mod3_1
                    z2 = (-c2 * pow(pow(3, m2, mod2_2), -1, mod2_2)) % mod2_2
                    return z1 if y1 == z2 else None

                coll_hits = sorted(filter(lambda v: v is not None, map(_match_split, recs)))
                return (
                    {
                        "L": word_len,
                        "B": b_len,
                        "L1": l1_len,
                        "L2": l2_len,
                        "direct_hits": direct_hits,
                        "collision_hits": coll_hits,
                        "mismatches": 0 if direct_hits == coll_hits else 1,
                    },
                )

            c_rows = reduce(lambda a, b: a + b, map(_coll_for_b, split_B_list), ())
            return b_row, c_rows

        bc_pairs = tuple(map(_ballot_and_coll, ballot_word_lengths))
        return {
            "full_word_zero_wrap": list(map(_full_row, range(1, full_word_max_L + 1))),
            "ballot_reciprocity_and_sandwich": list(map(lambda p: p[0], bc_pairs)),
            "prefix_suffix_collisions": list(reduce(lambda a, b: a + b, map(lambda p: p[1], bc_pairs), ())),
        }

    def run_uncoupled_prefix_suffix_cushion_barrier(
        self,
        B_list: Sequence[int] = (2, 3, 4),
        L_list: Sequence[int] = (12, 14, 16),
    ) -> Dict[str, object]:
        def _for_l(word_len: int) -> Tuple[Dict[str, object], ...]:
            if word_len > 18:
                raise ValueError("Keep L <= 18 for exact strict ballot enumeration")
            words_l = forward_strict_ballot_words(word_len)
            mod2 = 1 << word_len
            z_vals = tuple(
                map(lambda w: (-cycle_sum_C(w) * pow(pow(3, sum(w), mod2), -1, mod2)) % mod2, words_l)
            )

            def _for_b(b_len: int) -> Tuple[Dict[str, object], ...]:
                l1_len = b_len + 1
                l2_len = word_len - l1_len
                if l2_len < 1:
                    return ()
                mod2_1, mod2_2 = 1 << l1_len, 1 << l2_len
                lo, hi = 1 << b_len, 1 << (b_len + 1)
                coupled = sum(map(lambda z: 1 if lo <= z < hi else 0, z_vals))
                w1_list = tuple(
                    filter(
                        lambda w: ((-cycle_sum_C(w) * pow(pow(3, sum(w), mod2_1), -1, mod2_1)) % mod2_1) >= lo,
                        forward_strict_ballot_words(l1_len),
                    )
                )

                def _tally_y1(acc: Dict[int, int], w1: Tuple[int, ...]) -> Dict[int, int]:
                    m1 = sum(w1)
                    c1 = cycle_sum_C(w1)
                    mod3_1 = 3 ** m1
                    y1 = (c1 * pow(mod2_1 % mod3_1, -1, mod3_1)) % mod3_1
                    acc[y1] = acc.get(y1, 0) + 1
                    return acc

                y1_cnt = reduce(_tally_y1, w1_list, {})
                w2_sup = _sup_suffix_ballot_words(l1_len, l2_len)

                def _tally_z2(acc: Dict[int, int], w2: Tuple[int, ...]) -> Dict[int, int]:
                    m2 = sum(w2)
                    c2 = cycle_sum_C(w2)
                    z2 = (-c2 * pow(pow(3, m2, mod2_2), -1, mod2_2)) % mod2_2
                    acc[z2] = acc.get(z2, 0) + 1
                    return acc

                z2_cnt = reduce(_tally_z2, w2_sup, {})
                uncoupled = sum(map(lambda kv: kv[1] * z2_cnt.get(kv[0], 0), y1_cnt.items()))
                return (
                    {
                        "L": word_len,
                        "B": b_len,
                        "L1": l1_len,
                        "L2": l2_len,
                        "no_wrap_3L1_lt_2L2": (3 ** l1_len) < mod2_2,
                        "prefix_word_count": len(w1_list),
                        "unique_Y1_count": len(y1_cnt),
                        "sup_suffix_words": len(w2_sup),
                        "sqrt_sup_suffix_parseval_floor": round(math.sqrt(len(w2_sup)), 3),
                        "coupled_hits": coupled,
                        "uncoupled_hits": uncoupled,
                    },
                )

            return reduce(lambda a, b: a + b, map(_for_b, B_list), ())

        return {"rows": list(reduce(lambda a, b: a + b, map(_for_l, L_list), ()))}

    def run_subshell_capacity_and_foil_five(
        self,
        L_list: Sequence[int] = (8, 10, 12, 14, 16),
        shell_B_list: Sequence[int] = (2, 3, 4),
    ) -> Dict[str, object]:
        def _for_l(word_len: int) -> Tuple[Dict[str, object], Tuple[Dict[str, object], ...]]:
            if word_len < 1 or word_len > 18:
                raise ValueError("Keep L in [1, 18] for exact full-modulus trajectory scan")
            mod2 = 1 << word_len
            words = forward_strict_ballot_words(word_len)
            congr_set = frozenset(
                map(lambda w: (-cycle_sum_C(w) * pow(pow(3, sum(w), mod2), -1, mod2)) % mod2, words)
            )
            traj_set = frozenset(filter(lambda x0: _trajectory_strict_ballot(x0, word_len, "3x+1")[0], range(mod2)))
            foil_five = sum(map(lambda m: math.comb(word_len, m) if mod2 < (5 ** m) else 0, range(word_len + 1)))
            w_row: Dict[str, object] = {
                "L": word_len,
                "ballot_count": len(words),
                "below_nineteen_twentieths": len(words) < (2.0 ** (0.95 * word_len)),
                "witness_bijection_mismatches": len(congr_set.symmetric_difference(traj_set)),
                "foil_five_high_ones": foil_five,
                "foil_five_half_bound_ok": (2 * foil_five >= mod2),
            }

            def _shell_row(b_len: int) -> Tuple[Dict[str, object], ...]:
                if b_len >= word_len:
                    return ()
                shell_len = 1 << b_len
                num_shells = 1 << (word_len - b_len)
                nonempty = len(frozenset(map(lambda x0: x0 >> b_len, traj_set)))
                k1_surv = sum(map(lambda x0: 1 if shell_len <= x0 < 2 * shell_len else 0, traj_set))
                return (
                    {
                        "L": word_len,
                        "B": b_len,
                        "num_shells": num_shells,
                        "empty_shells": num_shells - nonempty,
                        "nonempty_shells": nonempty,
                        "actual_shell_k1_survivors": k1_surv,
                        "k1_below_power_saving": k1_surv < (2.0 ** (0.95 * b_len)),
                        "foil_five_exceeds_two_shells": (foil_five >= 2 * num_shells if b_len >= 2 else None),
                    },
                )

            return w_row, reduce(lambda a, b: a + b, map(_shell_row, shell_B_list), ())

        pairs = tuple(map(_for_l, L_list))
        return {
            "word_rows": list(map(lambda p: p[0], pairs)),
            "shell_rows": list(reduce(lambda a, b: a + b, map(lambda p: p[1], pairs), ())),
        }

    def run_transcendental_carry_floor_and_mirror_shells(
        self,
        L_list: Sequence[int] = (8, 10, 12, 14),
        shell_B_list: Sequence[int] = (2, 3, 4),
    ) -> Dict[str, object]:
        def _rec_row(word_len: int) -> Dict[str, object]:
            if word_len < 1 or word_len > 14:
                raise ValueError("Keep L in [1, 14] for exact full-modulus scan")
            mod2 = 1 << word_len
            rec_viol = 0
            if word_len <= 12:
                def _pair_bad(x0: int) -> int:
                    def _adv(st: Tuple[int, int, int, bool], _t: int):
                        xp, xm, m_val, ok = st
                        n_ok = ok and ((xp & 1) == (xm & 1))
                        n_m = m_val + (xm & 1)
                        return shortcut_step(xp), foil_shortcut_step(xm, "3x-1"), n_m, n_ok

                    xp, xm, m_val, ok = reduce(_adv, range(word_len), (mod2 - x0, x0, 0, True))
                    return int(not ok or (xp + xm != 3 ** m_val))

                rec_viol = sum(map(_pair_bad, range(1, mod2)))

            def _floor_eval(x0: int) -> Tuple[int, int, int]:
                strict, _, _, ev, act = _trajectory_strict_ballot(x0, word_len, "3x+1")
                if not strict:
                    return 0, 0, 0
                return 1, int(ev > act), int(not ((3 ** word_len) < (1 << (word_len + 1)) * (3 ** act)))

            f_res = tuple(map(_floor_eval, range(2, mod2)))
            return {
                "L": word_len,
                "strict_witnesses": sum(map(lambda r: r[0], f_res)),
                "mirror_reciprocity_violations": rec_viol,
                "ev_le_act_violations": sum(map(lambda r: r[1], f_res)),
                "carry_floor_violations": sum(map(lambda r: r[2], f_res)),
            }

        def _foil_row(spec: Tuple[int, int]) -> Dict[str, object]:
            x0, word_len = spec
            _, _, _, _, act = _trajectory_strict_ballot(x0, word_len, "3x-1")
            return {
                "foil_seed": x0,
                "L": word_len,
                "carry_active_count": act,
                "violates_exponential_carry_floor": ((1 << (word_len + 1)) * (3 ** act)) < (3 ** word_len),
            }

        def _shell_bij_l(word_len: int) -> Tuple[Dict[str, object], ...]:
            if word_len > 14:
                return ()
            mod2 = 1 << word_len
            plus_flags = tuple(map(lambda x0: _trajectory_strict_ballot(x0, word_len, "3x+1")[0], range(mod2)))
            minus_flags = tuple(map(lambda x0: x0 >= 1 and _trajectory_strict_ballot(x0, word_len, "3x-1")[0], range(mod2)))

            def _for_b(b_len: int) -> Tuple[Dict[str, object], ...]:
                if b_len >= word_len:
                    return ()
                num_shells = 1 << (word_len - b_len)
                p_cnts = [0] * num_shells
                m_cnts = [0] * num_shells

                def _mark(x0: int) -> None:
                    k_idx = x0 >> b_len
                    if plus_flags[x0]:
                        p_cnts[k_idx] += 1
                    if minus_flags[x0]:
                        m_cnts[k_idx] += 1

                _ = tuple(map(_mark, range(mod2)))
                mism = sum(map(lambda k: int(p_cnts[k] != m_cnts[num_shells - 1 - k]), range(num_shells)))
                return (
                    {
                        "L": word_len,
                        "B": b_len,
                        "num_shells": num_shells,
                        "mirror_shell_bijection_mismatches": mism,
                        "top_plus_shell_count": p_cnts[-1],
                        "bottom_minus_shell_count": m_cnts[0],
                    },
                )

            return reduce(lambda a, b: a + b, map(_for_b, shell_B_list), ())

        b6 = 6
        l6 = 21 * b6
        ktop6 = (1 << (20 * b6)) - 1

        def _top_band(c_val: int) -> Dict[str, object]:
            z0 = (1 << l6) - c_val
            strict, y_val, m_val, _, _ = _trajectory_strict_ballot(z0, l6, "3x+1")
            band_ok = (ktop6 * (3 ** m_val)) < ((1 << (20 * b6)) * y_val) < ((ktop6 + 2) * (3 ** m_val))
            return {
                "B": b6,
                "L": l6,
                "mirror_offset": c_val,
                "in_top_shell": (z0 >> b6) == ktop6,
                "is_strict_ballot": strict,
                "three_adic_band_ok": band_ok,
            }

        return {
            "transcendental_floor_and_reciprocity": list(map(_rec_row, L_list)),
            "foil_minus_cycle_violations": list(map(_foil_row, ((5, 18), (17, 121)))),
            "mirror_shell_bijections": list(reduce(lambda a, b: a + b, map(_shell_bij_l, L_list), ())),
            "top_shell_b6_localisation": list(map(_top_band, (5, 17))),
        }

    def run_garner_terras_and_rational_ghost_shells(self, max_seed: int = 20000) -> Dict[str, object]:
        plus_times = tuple(map(lambda x0: _stopping_and_coeff_times(x0, "3x+1"), range(2, max_seed)))
        minus_times = tuple(map(lambda x0: _stopping_and_coeff_times(x0, "3x-1"), range(2, min(max_seed, 5000))))
        gt_mism = sum(
            map(
                lambda sc: int((sc[0] is not None and sc[1] is not None and sc[0] != sc[1]) or (sc[0] is None) != (sc[1] is None)),
                plus_times,
            )
        )
        chi_le_viol = sum(map(lambda sc: int(sc[1] is not None and (sc[0] is None or sc[1] > sc[0])), plus_times))
        sig_le_viol = sum(map(lambda sc: int(sc[0] is not None and sc[1] is not None and sc[0] > sc[1]), minus_times))
        low_plus = sum(map(lambda x0: int(_trajectory_strict_ballot(x0, 63, "3x+1")[0]), range(32)))
        low_minus = list(filter(lambda x0: x0 >= 1 and _trajectory_strict_ballot(x0, 63, "3x-1")[0], range(32)))
        period5_rows = list(map(_check_period5_ghost_row, (1, 2, 3)))
        p5_viol = sum(map(lambda r: int(not (r["strict_ballot"] and r["in_quarter_to_third"])), period5_rows))
        d8 = (3 ** 7) - (1 << 8)
        c8 = (3 ** 7) - (1 << 7)
        z_s8 = (c8 * pow(-d8, -1, 1 << 42)) % (1 << 42)
        s8_ratio = (z_s8 >> 2) / (1 << 40)
        evac_rows = list(map(lambda b: _check_evacuation_row("19/5_minus", 5, 19, "sub", b), (2, 3, 4))) + list(
            map(lambda b: _check_evacuation_row("-65/49_plus", 49, 65, "super", b), (2, 3, 4))
        )
        return {
            "max_seed_scanned": max_seed,
            "garner_terras_mismatches_plus": gt_mism,
            "chi_le_sigma_violations_plus": chi_le_viol,
            "sigma_le_chi_violations_minus": sig_le_viol,
            "low_shell32_plus_witnesses_L63": low_plus,
            "low_shell32_minus_witnesses_L63": low_minus,
            "period5_ghost_rows": period5_rows,
            "period5_witness_violations": p5_viol,
            "s8_interior_shell_ratio_B2": round(s8_ratio, 8),
            "s8_below_tenth": bool(s8_ratio < 0.10),
            "fixed_ghost_evacuation_rows": evac_rows,
            "fixed_ghost_evacuation_violations": sum(map(lambda r: int(not r["evacuates_below_2B1"]), evac_rows)),
        }


def probe_zero_wrap_two_prime_reciprocity(
    full_word_max_L: int = 12,
    ballot_word_lengths: Sequence[int] = (10, 12, 14, 16),
    split_B_list: Sequence[int] = (2, 3, 4),
) -> Dict[str, object]:
    """Verify zero-wrap two-prime reciprocity and prefix/suffix collisions."""
    return DualReciprocityLegacySuite().run_zero_wrap_two_prime_reciprocity(
        full_word_max_L=full_word_max_L,
        ballot_word_lengths=ballot_word_lengths,
        split_B_list=split_B_list,
    )


def probe_uncoupled_prefix_suffix_cushion_barrier(
    B_list: Sequence[int] = (2, 3, 4),
    L_list: Sequence[int] = (12, 14, 16),
) -> Dict[str, object]:
    """Compare exact coupled `C_L` hits against uncoupled outer cushion `Y_1 cap Z_2^sup`."""
    return DualReciprocityLegacySuite().run_uncoupled_prefix_suffix_cushion_barrier(B_list=B_list, L_list=L_list)


def probe_subshell_capacity_and_foil_five(
    L_list: Sequence[int] = (8, 10, 12, 14, 16),
    shell_B_list: Sequence[int] = (2, 3, 4),
) -> Dict[str, object]:
    """Verify #566 witness bijection, translated sub-shell emptiness, and `5x+1` foil impossibility."""
    return DualReciprocityLegacySuite().run_subshell_capacity_and_foil_five(L_list=L_list, shell_B_list=shell_B_list)


def probe_transcendental_carry_floor_and_mirror_shells(
    L_list: Sequence[int] = (8, 10, 12, 14),
    shell_B_list: Sequence[int] = (2, 3, 4),
) -> Dict[str, object]:
    """Verify #567 transcendental carry-active floor and #568 mirror-shell reciprocity."""
    return DualReciprocityLegacySuite().run_transcendental_carry_floor_and_mirror_shells(
        L_list=L_list,
        shell_B_list=shell_B_list,
    )


def probe_garner_terras_and_rational_ghost_shells(max_seed: int = 20000) -> Dict[str, object]:
    """Verify #569 Garner-Terras directional stopping-time laws and #570 rational ghost geometry."""
    return DualReciprocityLegacySuite().run_garner_terras_and_rational_ghost_shells(max_seed=max_seed)


def run_dual_reciprocity_probes(
    full_word_max_L: int = 12,
    ballot_word_lengths: Sequence[int] = (10, 12, 14, 16),
    split_B_list: Sequence[int] = (2, 3, 4),
) -> Dict[str, object]:
    """Run all Zero-Wrap Reciprocity, DE-0199, and #566-#581 probes."""
    suite = DualReciprocityLegacySuite()
    transc_lengths = tuple(filter(lambda l_val: l_val <= 14, ballot_word_lengths)) or (8, 10, 12)
    return {
        "zero_wrap_reciprocity": suite.run_zero_wrap_two_prime_reciprocity(
            full_word_max_L=full_word_max_L,
            ballot_word_lengths=ballot_word_lengths,
            split_B_list=split_B_list,
        ),
        "uncoupled_cushion_barrier": suite.run_uncoupled_prefix_suffix_cushion_barrier(
            B_list=split_B_list,
            L_list=tuple(filter(lambda l_val: l_val >= 12, ballot_word_lengths)),
        ),
        "subshell_capacity_and_foil_five": suite.run_subshell_capacity_and_foil_five(
            L_list=ballot_word_lengths,
            shell_B_list=split_B_list,
        ),
        "transcendental_carry_and_mirror_shells": suite.run_transcendental_carry_floor_and_mirror_shells(
            L_list=transc_lengths,
            shell_B_list=split_B_list,
        ),
        "garner_terras_and_ghost_shells": suite.run_garner_terras_and_rational_ghost_shells(),
        "korec_and_ghost_density": probe_korec_phase_transition_and_ghost_topological_density(),
        "ballot_exit_and_even_defect": probe_ballot_exit_pinch_and_shifted_even_defect(),
        "glide_peak_and_backward_preimages": probe_glide_peak_excursion_and_backward_preimages(),
        "fiber_collapse_and_half_fib_basin": probe_three_adic_fiber_collapse_and_half_fib_basin(),
        "upward_exit_frequent_shell": probe_divergence_upward_exit_frequent_shell(),
        "horizon_extension_near_critical_bohr": probe_horizon_extension_near_critical_bohr(),
    }


__all__ = [
    "DualReciprocityLegacySuite",
    "probe_garner_terras_and_rational_ghost_shells",
    "probe_subshell_capacity_and_foil_five",
    "probe_transcendental_carry_floor_and_mirror_shells",
    "probe_uncoupled_prefix_suffix_cushion_barrier",
    "probe_zero_wrap_two_prime_reciprocity",
    "run_dual_reciprocity_probes",
]

# APAF Bioinformatics | dual_reciprocity_probes.py | Approved | 2026-12-19
