"""Phase-0 loop-free OOP probes testing Top 5 Wall 1 and Wall 2 literature takeaways."""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, islice, takewhile
import math
from typing import Dict, List, Sequence, Tuple

from .core import (
    VALID_MAPS,
    ballot_cone_depth,
    carry_chain_length,
    fast_prime_factors,
    foil_shortcut_step,
    foil_truncated_carry_step,
    popcount,
    val2,
)
from .reciprocity import cycle_sum_C, generate_ballot_words, metric_summary
from .walsh import fwht_radix2


def circular_block_count(word: Tuple[int, ...]) -> int:
    """Count circular `0 -> 1` transitions (number of maximal 1-runs on the cycle)."""
    s_len = len(word)
    if s_len == 0:
        return 0
    return sum(map(lambda i: 1 if word[i] == 0 and word[(i + 1) % s_len] == 1 else 0, range(s_len)))


def _radical(n_val: int) -> int:
    return reduce(lambda acc, pair: acc * pair[0], fast_prime_factors(n_val), 1)


def _bit_reverse(idx: int, n_bits: int) -> int:
    return reduce(lambda acc, b: (acc << 1) | ((idx >> b) & 1), range(n_bits), 0)


def _fft_complex(vec: Sequence[complex]) -> Tuple[complex, ...]:
    """Pure-Python loop-free iterative radix-2 Cooley-Tukey FFT for `len(vec) = 2^k`."""
    n_len = len(vec)
    if n_len == 0 or (n_len & (n_len - 1)) != 0:
        raise ValueError("FFT requires power-of-2 length")
    n_bits = n_len.bit_length() - 1
    reordered = tuple(map(lambda i: vec[_bit_reverse(i, n_bits)], range(n_len)))

    def _stage(cur: Tuple[complex, ...], s_idx: int) -> Tuple[complex, ...]:
        half = 1 << s_idx
        length = half << 1
        twiddles = tuple(map(lambda k: cmath.exp((-2j * math.pi * k) / length), range(half)))

        def _block(base: int) -> Tuple[complex, ...]:
            left = cur[base : base + half]
            right = tuple(map(lambda pair: pair[0] * pair[1], zip(cur[base + half : base + length], twiddles)))
            top = tuple(map(lambda pair: pair[0] + pair[1], zip(left, right)))
            bot = tuple(map(lambda pair: pair[0] - pair[1], zip(left, right)))
            return top + bot

        return reduce(lambda a, b: a + b, map(_block, range(0, n_len, length)), ())

    return reduce(_stage, range(n_bits), reordered)


def gowers_u2_from_real(vals: Sequence[float]) -> float:
    """Compute exact cyclic `Z/NZ` Gowers `U^2` norm `((sum_xi |f_hat(xi)|^4))^{1/4}`."""
    n_len = len(vals)
    spec = _fft_complex(tuple(map(lambda v: complex(v, 0.0), vals)))
    return sum(map(lambda c: (abs(c) / n_len) ** 4, spec)) ** 0.25


def gowers_u3_from_real(vals: Sequence[float]) -> float:
    """Compute exact cyclic `Z/NZ` Gowers `U^3` norm `((1/N sum_h ||Delta_h f||_{U^2}^4))^{1/8}`."""
    n_len = len(vals)

    def _shift_u2_4(h_val: int) -> float:
        shifted = tuple(map(lambda i: complex(vals[i] * vals[(i + h_val) % n_len], 0.0), range(n_len)))
        spec = _fft_complex(shifted)
        return sum(map(lambda c: (abs(c) / n_len) ** 4, spec))

    return (sum(map(_shift_u2_4, range(n_len))) / n_len) ** 0.125


def _local_rule_summary(r_val: int, map_name: str = "3x+1") -> Dict[str, object]:
    w_bits = r_val + 2
    n_cfg = 1 << w_bits
    truth = tuple(
        map(
            lambda idx: (foil_truncated_carry_step(1 | (idx << 2) | (1 << (r_val + 6)), r_val, map_name=map_name) >> (r_val + 2)) & 1,
            range(n_cfg),
        )
    )

    def _tally_gain(acc: Dict[int, int], x_val: int) -> Dict[int, int]:
        y_val = foil_truncated_carry_step(x_val, r_val, map_name=map_name)
        g_val = y_val.bit_length() - x_val.bit_length()
        acc[g_val] = acc.get(g_val, 0) + 1
        return acc

    gain_counts = reduce(_tally_gain, range(129, 256, 2), {})
    t_sum = sum(truth)
    return {
        "r": r_val,
        "window_bits": w_bits,
        "truth_weight": t_sum,
        "truth_total": n_cfg,
        "truth_density": round(t_sum / n_cfg, 4),
        "room0_8bit_gain_dist": dict(sorted(gain_counts.items())),
    }


def _scan_tr_odd_range(
    r_val: int,
    hi_pow2: int,
    max_steps: int = 2500,
    map_name: str = "3x+1",
) -> Dict[str, object]:
    limit = 1 << hi_pow2
    state: Dict[int, int] = {0: 0, 1: 0}
    seen_cycles: Dict[int, Tuple[int, ...]] = {}

    def _step_seed(acc: Tuple[int, int, int, int], x0: int) -> Tuple[int, int, int, int]:
        ext_c, cyc_c, grow_c, max_g = acc
        st0 = state.get(x0)
        if st0 is not None:
            if st0 == 0:
                return ext_c + 1, cyc_c, grow_c, max_g
            if st0 > 0:
                return ext_c, cyc_c + 1, grow_c, max_g
            return ext_c, cyc_c, grow_c + 1, max_g

        def _walk(w_state, _idx: int):
            cur, path, pos_map, local_g, done, res = w_state
            if done:
                return w_state
            known = state.get(cur)
            if known is not None:
                return cur, path, pos_map, local_g, True, known
            if cur in pos_map:
                c_start = pos_map[cur]
                cyc = tuple(path[c_start:])
                min_c = min(cyc)
                resolved = 0 if min_c <= 1 else min_c
                if min_c > 1 and min_c not in seen_cycles:
                    seen_cycles[min_c] = cyc
                _ = tuple(map(lambda nd: state.__setitem__(nd, resolved), path))
                return cur, [], pos_map, local_g, True, resolved
            pos_map[cur] = len(path)
            path.append(cur)
            nxt = foil_truncated_carry_step(cur, r_val, map_name=map_name)
            g_cur = nxt.bit_length() - cur.bit_length()
            n_g = g_cur if g_cur > local_g else local_g
            return nxt, path, pos_map, n_g, False, -2

        init_w = (x0, [], {}, max_g, False, -2)
        stream = islice(accumulate(range(max_steps), _walk, initial=init_w), 1, None)
        hit = next(filter(lambda st: st[4], stream), None)
        if hit is None:
            hit = reduce(lambda st, i: st if st[4] else _walk(st, i), range(max_steps), init_w)
        _, path, _, n_max_g, _, resolved = hit
        if resolved == -2:
            resolved = -1
        _ = tuple(map(lambda nd: state.__setitem__(nd, resolved), path))
        if resolved == 0:
            return ext_c + 1, cyc_c, grow_c, n_max_g
        if resolved > 0:
            return ext_c, cyc_c + 1, grow_c, n_max_g
        return ext_c, cyc_c, grow_c + 1, n_max_g

    ext_cnt, cyc_cnt, grow_cnt, max_bit_gain = reduce(_step_seed, range(1, limit, 2), (0, 0, 0, 0))
    adv_seeds = (
        (1 << 20) - 1,
        (1 << 24) - 1,
        int("101" * 8, 2) | 1,
        int("110" * 8, 2) | 1,
        (1 << 22) + (1 << 11) - 1,
    )

    def _trace_adv(seed: int) -> Tuple[int, int]:
        def _adv_step(w_st, step_idx: int):
            cur, vis, done, cyc_min = w_st
            if done:
                return w_st
            if cur <= 1:
                return cur, vis, True, -2
            if cur in vis:
                cs = vis[cur]
                cyc_vals = tuple(map(lambda kv: kv[0], filter(lambda kv: kv[1] >= cs, vis.items())))
                return cur, vis, True, min(cyc_vals)
            vis[cur] = step_idx
            return foil_truncated_carry_step(cur, r_val, map_name=map_name), vis, False, -1

        stream = islice(accumulate(range(4000), _adv_step, initial=(seed, {}, False, -1)), 1, None)
        hit = next(filter(lambda st: st[2], stream), (0, {}, False, -1))
        if not hit[2]:
            return 1, -1
        return 0, hit[3]

    adv_res = tuple(map(_trace_adv, adv_seeds))
    adv_unres = sum(map(lambda item: item[0], adv_res))
    adv_cycles = list(map(lambda item: item[1], filter(lambda item: item[1] >= 0, adv_res)))
    return {
        "r": r_val,
        "limit_bits": hi_pow2,
        "odd_tested": limit // 2,
        "extinct": ext_cnt,
        "in_nontrivial_cycles": cyc_cnt,
        "unresolved_growing": grow_cnt,
        "distinct_cycles": list(
            map(
                lambda kv: {"min": kv[0], "len": len(kv[1]), "sample": list(kv[1][:8])},
                sorted(seen_cycles.items()),
            )
        ),
        "max_1step_bit_gain": max_bit_gain,
        "adversarial_24bit_cycles": adv_cycles,
        "adversarial_24bit_unresolved": adv_unres,
    }


def _step_shift_transfer_gap(r_val: int, mod_bits: int = 8, map_name: str = "3x+1") -> Dict[str, object]:
    n_odd = 1 << (mod_bits - 1)
    mask = (1 << mod_bits) - 1

    def _next_pair(idx: int) -> Tuple[int, int]:
        y_val = foil_truncated_carry_step(2 * idx + 1, r_val, map_name=map_name) & mask
        if y_val == 0:
            return 0, mod_bits
        tz = val2(y_val)
        return ((y_val >> tz) - 1) >> 1, tz + 1

    pairs = tuple(map(_next_pair, range(n_odd)))
    next_odd = tuple(map(lambda p: p[0], pairs))
    mean_v2 = sum(map(lambda p: p[1], pairs)) / n_odd

    def _trace_comp(acc: Tuple[frozenset, Tuple[int, ...]], start: int):
        vis, lens = acc
        if start in vis:
            return acc

        def _walk(w_st, _i: int):
            cur, pos, done = w_st
            if done or cur in vis or cur in pos:
                return cur, pos, True
            pos[cur] = len(pos)
            return next_odd[cur], pos, False

        stream = islice(accumulate(range(n_odd + 1), _walk, initial=(start, {}, False)), 1, None)
        end_cur, pos_map, _ = next(filter(lambda st: st[2], stream))
        new_lens = lens + ((len(pos_map) - pos_map[end_cur],),) if end_cur in pos_map else lens
        return vis | frozenset(pos_map.keys()), new_lens

    _, cyc_lens = reduce(_trace_comp, range(n_odd), (frozenset(), ()))
    return {
        "r": r_val,
        "mod_bits": mod_bits,
        "n_odd": n_odd,
        "modular_cycle_count": len(cyc_lens),
        "modular_cycle_lengths": sorted(cyc_lens),
        "mean_2adic_shift": round(mean_v2, 4),
    }


def _word_monomials(word: Tuple[int, ...]) -> Tuple[int, ...]:
    ones_pos = tuple(filter(lambda idx: word[idx] == 1, range(len(word))))
    m_val = len(ones_pos)
    return tuple(map(lambda item: (3 ** (m_val - 1 - item[0])) * (1 << item[1]), enumerate(ones_pos)))


def _cycle_abc_profile(s_len: int, m_val: int, d_abs: int, c_val: int, words_list: Sequence[int]) -> Dict[str, float]:
    g_val = math.gcd(c_val, d_abs)
    u_val = c_val // g_val
    v_val = d_abs // g_val
    max_term = max((d_abs * u_val,) + tuple(map(lambda t: t * v_val, words_list)))
    rad_all = _radical(6 * d_abs * u_val * v_val)
    rad_c = _radical(c_val)
    l2_mahler = 0.5 * math.log(sum(map(lambda j: 3 ** (2 * (m_val - 1 - j)), range(m_val)))) / s_len
    return {
        "q_nterm": math.log(max_term) / math.log(rad_all),
        "c_rad_ratio": (math.log(c_val) / math.log(rad_c)) if rad_c > 1 else 1.0,
        "l2_mahler_per_step": l2_mahler,
    }


@dataclass(frozen=True)
class LiteratureLegacySuite:
    """Immutable OOP suite unifying Phase-0 literature-takeaway probes."""

    def run_carry_transfer_and_odd_r(
        self,
        t3_bits: int = 18,
        t5_bits: int = 16,
        max_r: int = 5,
    ) -> Dict[str, object]:
        if t3_bits < 6 or t3_bits > 19 or t5_bits < 6 or t5_bits > 17:
            raise ValueError("Keep t3_bits in [6, 19] and t5_bits in [6, 17] for fast verification")
        mod_traces = dict(
            map(
                lambda m_name: (
                    m_name,
                    list(map(lambda r: _step_shift_transfer_gap(r, mod_bits=8, map_name=m_name), range(max_r + 1))),
                ),
                VALID_MAPS,
            )
        )
        t2_trace = list(
            map(
                lambda x: {
                    "x": x,
                    "T2": foil_truncated_carry_step(x, 2, "3x+1"),
                    "T3": foil_truncated_carry_step(x, 3, "3x+1"),
                    "T4": foil_truncated_carry_step(x, 4, "3x+1"),
                    "Tinf": foil_shortcut_step(x, "3x+1"),
                    "carry_len": carry_chain_length(x, "3x+1"),
                },
                (7, 11, 9, 14, 43, 57, 86, 47, 71, 107),
            )
        )
        return {
            "holte_iid_n2_matrix": [[0.75, 0.25], [0.25, 0.75]],
            "rules_3x_plus_1": list(map(lambda r: _local_rule_summary(r, "3x+1"), range(1, max_r + 1))),
            "rules_3x_minus_1": list(map(lambda r: _local_rule_summary(r, "3x-1"), range(1, max_r + 1))),
            "mod8_trace_by_map": mod_traces,
            "scans": {
                "T2": _scan_tr_odd_range(2, min(t3_bits, 14), map_name="3x+1"),
                "T3": _scan_tr_odd_range(3, t3_bits, map_name="3x+1"),
                "T4": _scan_tr_odd_range(4, min(t3_bits, 14), map_name="3x+1"),
                "T5": _scan_tr_odd_range(5, t5_bits, map_name="3x+1"),
            },
            "spurious_cycle_shatter_trace": t2_trace,
        }

    def run_gowers_uniformity(
        self,
        bits: int = 9,
        steps: int = 9,
        max_r: int = 4,
        compute_u3: bool = True,
    ) -> Dict[str, object]:
        if bits < 4 or bits > 11:
            raise ValueError("bits should be in [4, 11] for exact O(N^2 log N) Gowers U^3 computation")
        n_odd = 1 << (bits - 1)
        lo = (1 << bits) + 1
        odd_inputs = tuple(map(lambda idx: lo + 2 * idx, range(n_odd)))
        levels: Tuple[int | None, ...] = tuple(range(max_r + 1)) + (None,)

        def _for_map(map_name: str) -> Tuple[str, List[Dict[str, object]]]:
            carry_par = tuple(
                map(lambda x0: 1.0 if carry_chain_length(x0, map_name=map_name) % 2 == 0 else -1.0, odd_inputs)
            )
            mean_cp = sum(carry_par) / n_odd
            c_carry = tuple(map(lambda v: v - mean_cp, carry_par))
            u2_carry = gowers_u2_from_real(c_carry)
            u3_carry = gowers_u3_from_real(c_carry) if compute_u3 else None

            def _row(r_val: int | None) -> Dict[str, object]:
                cone_ind = tuple(
                    map(
                        lambda x0: 1.0 if ballot_cone_depth(x0, max_steps=steps, r=r_val, map_name=map_name) >= steps else 0.0,
                        odd_inputs,
                    )
                )
                signed_cone = tuple(map(lambda v: 2.0 * v - 1.0, cone_ind))
                mean_sc = sum(signed_cone) / n_odd
                centred_sc = tuple(map(lambda v: v - mean_sc, signed_cone))
                walsh_c = tuple(map(lambda val: val / n_odd, fwht_radix2(cone_ind)))
                u2_cone = gowers_u2_from_real(centred_sc)
                u3_cone = gowers_u3_from_real(centred_sc) if compute_u3 else None
                return {
                    "r": "inf" if r_val is None else str(r_val),
                    "surv_frac": round(sum(cone_ind) / n_odd, 4),
                    "walsh_L1": round(sum(map(abs, walsh_c)), 4),
                    "walsh_U2": round(sum(map(lambda c: c ** 4, walsh_c)) ** 0.25, 4),
                    "cyclic_U2_centred_cone": round(u2_cone, 4),
                    "cyclic_U3_centred_cone": round(u3_cone, 4) if u3_cone is not None else None,
                    "cyclic_U2_carry_parity": round(u2_carry, 4),
                    "cyclic_U3_carry_parity": round(u3_carry, 4) if u3_carry is not None else None,
                }

            return map_name, list(map(_row, levels))

        by_map = dict(map(_for_map, VALID_MAPS))
        p1_inf = by_map["3x+1"][-1]
        m1_inf = by_map["3x-1"][-1]
        return {
            "bits": bits,
            "steps": steps,
            "n_odd": n_odd,
            "by_map": by_map,
            "r_inf_3p1_vs_3m1_u2_diff": round(
                float(p1_inf["cyclic_U2_centred_cone"]) - float(m1_inf["cyclic_U2_centred_cone"]), 5
            ),
            "r_inf_3p1_vs_3m1_u3_diff": (
                round(float(p1_inf["cyclic_U3_centred_cone"]) - float(m1_inf["cyclic_U3_centred_cone"]), 5)
                if compute_u3
                else None
            ),
        }

    def run_seam2b_block_arity(
        self,
        cases: Sequence[Tuple[int, int]] = ((18, 11), (20, 12), (21, 13), (23, 14)),
        max_words: int = 5000,
    ) -> Dict[str, object]:
        def _run_case(sm: Tuple[int, int]) -> Dict[str, object]:
            s_len, m_val = sm
            d_val = (1 << s_len) - (3 ** m_val)
            if d_val <= 0:
                raise ValueError(f"Expected 2^{s_len} - 3^{m_val} > 0, got D={d_val}")
            words = generate_ballot_words(s_len, m_val, max_words)
            log_d = math.log(d_val)

            def _tally(acc: Dict[int, Dict[str, object]], w: Tuple[int, ...]) -> Dict[int, Dict[str, object]]:
                k_blk = circular_block_count(w)
                c_val = cycle_sum_C(w)
                g_val = math.gcd(c_val, d_val)
                bkt = acc.setdefault(
                    k_blk,
                    {"k_blocks": k_blk, "words": 0, "gcd_gt_1": 0, "exact_D_hits": 0, "sum_log_gcd_frac": 0.0, "max_gcd": 1},
                )
                bkt["words"] = int(bkt["words"]) + 1
                if g_val > 1:
                    bkt["gcd_gt_1"] = int(bkt["gcd_gt_1"]) + 1
                    bkt["sum_log_gcd_frac"] = float(bkt["sum_log_gcd_frac"]) + math.log(g_val) / log_d
                    if g_val > int(bkt["max_gcd"]):
                        bkt["max_gcd"] = g_val
                if c_val % d_val == 0:
                    bkt["exact_D_hits"] = int(bkt["exact_D_hits"]) + 1
                return acc

            by_k = reduce(_tally, words, {})

            def _stratum(k_blk: int) -> Dict[str, object]:
                bkt = by_k[k_blk]
                cnt = int(bkt["words"])
                return {
                    "k_blocks": k_blk,
                    "effective_s_unit_terms": 2 * k_blk,
                    "words": cnt,
                    "gcd_gt_1": int(bkt["gcd_gt_1"]),
                    "gcd_gt_1_frac": round(int(bkt["gcd_gt_1"]) / cnt, 4),
                    "mean_log_gcd_over_log_D": round(float(bkt["sum_log_gcd_frac"]) / cnt, 5),
                    "max_gcd_over_D": round(int(bkt["max_gcd"]) / d_val, 6),
                    "exact_D_hits": int(bkt["exact_D_hits"]),
                }

            return {
                "S": s_len,
                "m": m_val,
                "D": d_val,
                "D_factors": fast_prime_factors(d_val),
                "words_scanned": len(words),
                "strata_by_block_count": list(map(_stratum, sorted(by_k))),
            }

        return {"cases": list(map(_run_case, cases))}

    def run_toric_height_and_radical(
        self,
        S: int = 20,
        m: int = 12,
        max_words: int = 1500,
    ) -> Dict[str, object]:
        d_val = (1 << S) - (3 ** m)
        if d_val <= 0:
            raise ValueError(f"Expected 2^{S} - 3^{m} > 0, got D={d_val}")
        words = generate_ballot_words(S, m, max_words)

        def _eval_w(w: Tuple[int, ...]) -> Tuple[bool, float, float]:
            c_val = cycle_sum_C(w)
            prof = _cycle_abc_profile(S, m, d_val, c_val, _word_monomials(w))
            return math.gcd(c_val, d_val) == 1, prof["q_nterm"], prof["c_rad_ratio"]

        recs = tuple(map(_eval_w, words))
        cop_q = tuple(map(lambda r: r[1], filter(lambda r: r[0], recs)))
        cop_crad = tuple(map(lambda r: r[2], filter(lambda r: r[0], recs)))
        div_q = tuple(map(lambda r: r[1], filter(lambda r: not r[0], recs)))
        div_crad = tuple(map(lambda r: r[2], filter(lambda r: not r[0], recs)))
        cyc_17 = (1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0)
        prof_5 = _cycle_abc_profile(3, 2, 1, 5, _word_monomials((1, 1, 0)))
        prof_17 = _cycle_abc_profile(11, 7, (3 ** 7) - (1 << 11), cycle_sum_C(cyc_17), _word_monomials(cyc_17))

        def _in_range_frac(xs: Sequence[float], ref: Sequence[float]) -> float:
            if not xs or not ref:
                return 0.0
            lo_r, hi_r = min(ref), max(ref)
            return round(sum(map(lambda v: 1 if lo_r <= v <= hi_r else 0, xs)) / len(xs), 4)

        return {
            "S": S,
            "m": m,
            "D": d_val,
            "words_scanned": len(words),
            "coprime_DE0168_n_abc_q": metric_summary(cop_q),
            "divisible_n_abc_q": metric_summary(div_q),
            "div_in_cop_n_abc_q_frac": _in_range_frac(div_q, cop_q),
            "coprime_C_radical_ratio": metric_summary(cop_crad),
            "divisible_C_radical_ratio": metric_summary(div_crad),
            "div_in_cop_C_rad_ratio_frac": _in_range_frac(div_crad, cop_crad),
            "genuine_3x_minus_1_x5": dict(map(lambda kv: (kv[0], round(kv[1], 4)), prof_5.items())),
            "genuine_3x_minus_1_x17": dict(map(lambda kv: (kv[0], round(kv[1], 4)), prof_17.items())),
            "browkin_brzezinski_ceiling_m_plus_1": 2 * (m + 1) - 5,
        }


def probe_carry_transfer_and_odd_r(
    t3_bits: int = 18,
    t5_bits: int = 16,
    max_r: int = 5,
) -> Dict[str, object]:
    """Probe 1: `T_r` transfer & odd/even phase transition."""
    return LiteratureLegacySuite().run_carry_transfer_and_odd_r(t3_bits=t3_bits, t5_bits=t5_bits, max_r=max_r)


def probe_gowers_uniformity(
    bits: int = 9,
    steps: int = 9,
    max_r: int = 4,
    compute_u3: bool = True,
) -> Dict[str, object]:
    """Probe 2: Exact Gowers `U^2` and `U^3` on Room 0."""
    return LiteratureLegacySuite().run_gowers_uniformity(bits=bits, steps=steps, max_r=max_r, compute_u3=compute_u3)


def probe_seam2b_block_arity(
    cases: Sequence[Tuple[int, int]] = ((18, 11), (20, 12), (21, 13), (23, 14)),
    max_words: int = 5000,
) -> Dict[str, object]:
    """Probe 3: Seam2B divisibility stratified by circular block arity."""
    return LiteratureLegacySuite().run_seam2b_block_arity(cases=cases, max_words=max_words)


def probe_toric_height_and_radical(
    S: int = 20,
    m: int = 12,
    max_words: int = 1500,
) -> Dict[str, object]:
    """Probe 4: Toric heights & n-abc on Seam2B."""
    return LiteratureLegacySuite().run_toric_height_and_radical(S=S, m=m, max_words=max_words)


def run_all_literature_probes(
    t3_bits: int = 18,
    t5_bits: int = 16,
    gowers_bits: int = 9,
    seam_max_words: int = 4000,
) -> Dict[str, object]:
    """Run all 4 Phase-0 literature-takeaway probes."""
    suite = LiteratureLegacySuite()
    return {
        "probe1_carry_transfer": suite.run_carry_transfer_and_odd_r(t3_bits=t3_bits, t5_bits=t5_bits),
        "probe2_gowers": suite.run_gowers_uniformity(bits=gowers_bits, steps=gowers_bits, max_r=4),
        "probe3_block_arity": suite.run_seam2b_block_arity(max_words=seam_max_words),
        "probe4_toric_radical": suite.run_toric_height_and_radical(S=20, m=12, max_words=min(seam_max_words, 1500)),
    }


__all__ = [
    "LiteratureLegacySuite",
    "circular_block_count",
    "fast_prime_factors",
    "gowers_u2_from_real",
    "gowers_u3_from_real",
    "probe_carry_transfer_and_odd_r",
    "probe_gowers_uniformity",
    "probe_seam2b_block_arity",
    "probe_toric_height_and_radical",
    "run_all_literature_probes",
]

# APAF Bioinformatics | literature_probes.py | Approved | 2026-12-19
