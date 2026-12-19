"""Phase-1 loop-free OOP sign-asymmetric full-carry (Track A) and cyclic-minimum polytope (Track B) probes."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, combinations, islice, takewhile
import math
from typing import Dict, List, Sequence, Tuple

from .core import (
    VALID_MAPS,
    ballot_cone_depth,
    carry_chain_length,
    fast_prime_factors,
    foil_shortcut_step,
    is_carry_active,
    popcount,
    room0_depth,
    trailing_ones_int,
    val2,
)
from .literature_probes import (
    circular_block_count,
    gowers_u2_from_real,
    gowers_u3_from_real,
)
from .reciprocity import cycle_sum_C, generate_ballot_words, metric_summary


def _a11(n_val: int) -> int:
    return popcount(n_val & (n_val >> 1))


def _mult_order(base: int, prime: int) -> int:
    if prime <= 2 or base % prime == 0:
        return 0

    def _strip_p(order: int, pf_pair: Tuple[int, int]) -> int:
        p_fac = pf_pair[0]
        stream = takewhile(
            lambda o: o % p_fac == 0 and pow(base, o // p_fac, prime) == 1,
            accumulate(range(order.bit_length() + 1), lambda o, _: o // p_fac if o % p_fac == 0 else o, initial=order),
        )
        drops = sum(map(lambda _: 1, stream))
        return order // (p_fac ** drops)

    return reduce(_strip_p, fast_prime_factors(prime - 1), prime - 1)


def all_cyclic_sums(word: Tuple[int, ...], signed_D: int) -> List[int]:
    """Compute `[C(sigma^t w) for 0 <= t < S]` in `O(S)` loop-free via `itertools.accumulate`."""
    if not word:
        return []
    c0 = cycle_sum_C(word)
    return list(
        accumulate(
            word[:-1],
            lambda c_cur, bit: (c_cur // 2) if bit == 0 else ((3 * c_cur + signed_D) // 2),
            initial=c0,
        )
    )


def _safe_mean(total: float, count: int) -> float:
    return round(total / count, 6) if count > 0 else 0.0


def _median(vals: Sequence[float]) -> float:
    if not vals:
        return 0.0
    ordered = sorted(vals)
    mid = len(ordered) // 2
    return ordered[mid] if (len(ordered) % 2 == 1) else 0.5 * (ordered[mid - 1] + ordered[mid])


def _summarise_a1_subset(
    inputs: Sequence[int],
    map_name: str,
    ks: Tuple[int, ...] = (1, 2, 4, 8),
    alphas: Tuple[float, ...] = (0.0, 0.25, 0.5, 1.0),
) -> Dict[str, object]:
    n_len = len(inputs)
    if n_len == 0:
        return {"count": 0}
    max_k = max(ks)
    k_set = frozenset(ks)

    def _init_bucket() -> Dict[str, int]:
        return {"count": 0, "delta_s2_sum": 0, "delta_a11_sum": 0, "replenish": 0, "burn": 0, "active": 0, "active_next": 0}

    def _fold_x(acc, x0: int):
        (
            ds2_sum, psi_sum, pre_t1, po_cnt, po_t1, pe_cnt, pe_tz,
            col_den, col_num, da11_sum, rep_c, burn_c, act_c, act_nxt, strata,
        ) = acc
        s0 = popcount(x0)
        l0 = math.log2(x0)
        a0 = _a11(x0)
        t1_0 = trailing_ones_int(x0)
        active0 = is_carry_active(x0)
        pre_t1 += t1_0
        if active0:
            act_c += 1

        orb = tuple(islice(accumulate(range(max_k), lambda cur, _: foil_shortcut_step(cur, map_name=map_name), initial=x0), 1, None))
        y1 = orb[0]

        def _upd_k(st_k: int) -> None:
            if st_k in k_set:
                yk = orb[st_k - 1]
                ds = popcount(yk) - s0
                dl = math.log2(yk) - l0
                ds2_sum[st_k] += ds
                _ = tuple(map(lambda a: psi_sum[st_k].__setitem__(a, psi_sum[st_k][a] + dl + a * ds), alphas))

        _ = tuple(map(_upd_k, ks))
        da11 = _a11(y1) - a0
        da11_sum += da11
        if da11 > 0:
            rep_c += 1
        elif da11 < 0:
            burn_c += 1
        if (y1 & 1) == 1:
            po_cnt += 1
            t1_1 = trailing_ones_int(y1)
            po_t1 += t1_1
            if t1_0 >= 2:
                col_den += 1
                if t1_1 < t1_0:
                    col_num += 1
        else:
            pe_cnt += 1
            pe_tz += val2(y1)
            if t1_0 >= 2:
                col_den += 1
                col_num += 1
        active1 = is_carry_active(y1)
        if active0 and active1:
            act_nxt += 1
        bk = strata[str(t1_0) if t1_0 <= 3 else ">=4"]
        bk["count"] += 1
        bk["delta_s2_sum"] += popcount(y1) - s0
        bk["delta_a11_sum"] += da11
        if da11 > 0:
            bk["replenish"] += 1
        elif da11 < 0:
            bk["burn"] += 1
        if active0:
            bk["active"] += 1
            if active1:
                bk["active_next"] += 1
        return (
            ds2_sum, psi_sum, pre_t1, po_cnt, po_t1, pe_cnt, pe_tz,
            col_den, col_num, da11_sum, rep_c, burn_c, act_c, act_nxt, strata,
        )

    init_psi = dict(map(lambda k: (k, dict(map(lambda a: (a, 0.0), alphas))), ks))
    init_ds2 = dict(map(lambda k: (k, 0), ks))
    init_strata = dict(map(lambda lbl: (lbl, _init_bucket()), ("1", "2", "3", ">=4")))
    (
        ds2_sum, psi_sum, pre_t1, po_cnt, po_t1, pe_cnt, pe_tz,
        col_den, col_num, da11_sum, rep_c, burn_c, act_c, act_nxt, strata,
    ) = reduce(_fold_x, inputs, (init_ds2, init_psi, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, init_strata))

    def _strata_row(item: Tuple[str, Dict[str, int]]) -> Tuple[str, Dict[str, object]]:
        lbl, bk = item
        cnt, act = bk["count"], bk["active"]
        return lbl, {
            "count": cnt,
            "mean_delta_s2": _safe_mean(bk["delta_s2_sum"], cnt),
            "mean_delta_a11": _safe_mean(bk["delta_a11_sum"], cnt),
            "replenish_rate": _safe_mean(bk["replenish"], cnt),
            "burn_rate": _safe_mean(bk["burn"], cnt),
            "persist_given_active": _safe_mean(bk["active_next"], act),
        }

    return {
        "count": n_len,
        "mean_delta_s2": dict(map(lambda k: (str(k), _safe_mean(ds2_sum[k], n_len)), ks)),
        "mean_delta_psi_alpha": dict(
            map(lambda k: (str(k), dict(map(lambda a: (str(a), _safe_mean(psi_sum[k][a], n_len)), alphas))), ks)
        ),
        "lsb_collapse": {
            "mean_pre_trailing_ones": _safe_mean(pre_t1, n_len),
            "post_even_frac": _safe_mean(pe_cnt, n_len),
            "mean_post_even_tz": _safe_mean(pe_tz, pe_cnt),
            "mean_post_odd_trailing_ones": _safe_mean(po_t1, po_cnt),
            "collapsed_given_t1_ge_2": _safe_mean(col_num, col_den),
        },
        "carry_fuel_cf2": {
            "mean_delta_a11": _safe_mean(da11_sum, n_len),
            "replenish_rate": _safe_mean(rep_c, n_len),
            "burn_rate": _safe_mean(burn_c, n_len),
            "carry_active_prob": _safe_mean(act_c, n_len),
            "persist_given_active": _safe_mean(act_nxt, act_c),
            "by_trailing_ones": dict(map(_strata_row, strata.items())),
        },
    }


def _trace_seed_a1(seed: int, map_name: str, max_steps: int = 300) -> Dict[str, object]:
    l_room0 = room0_depth(seed, max_steps=max_steps, r=None, map_name=map_name)
    eval_steps = max(1, min(max_steps, l_room0 if l_room0 > 0 else 50))
    vals = tuple(accumulate(range(eval_steps), lambda cur, _: foil_shortcut_step(cur, map_name=map_name), initial=seed))
    ds2_sum = popcount(vals[-1]) - popcount(vals[0])
    da11_sum = _a11(vals[-1]) - _a11(vals[0])
    max_a11 = max(map(_a11, vals))
    active_steps = sum(map(lambda v: 1 if is_carry_active(v) else 0, vals[:-1]))
    return {
        "seed": seed,
        "L_room0": l_room0,
        "eval_steps": eval_steps,
        "mean_delta1_s2": _safe_mean(ds2_sum, eval_steps),
        "mean_delta1_a11": _safe_mean(da11_sum, eval_steps),
        "max_a11": max_a11,
        "carry_active_frac": _safe_mean(active_steps, eval_steps),
    }


def _normed_u2_stats(vals: Sequence[float]) -> Dict[str, float]:
    n_len = len(vals)
    mean_v = sum(vals) / n_len
    centred = tuple(map(lambda v: v - mean_v, vals))
    l2 = (sum(map(lambda v: v * v, centred)) / n_len) ** 0.5
    u2 = gowers_u2_from_real(centred)
    return {
        "mean": round(mean_v, 6),
        "l2_centred": round(l2, 6),
        "u2": round(u2, 6),
        "u2_over_l2": round(u2 / l2, 6) if l2 > 1e-15 else 0.0,
    }


def _normed_u3_stats(vals: Sequence[float]) -> Dict[str, float]:
    n_len = len(vals)
    mean_v = sum(vals) / n_len
    centred = tuple(map(lambda v: v - mean_v, vals))
    l2 = (sum(map(lambda v: v * v, centred)) / n_len) ** 0.5
    u3 = gowers_u3_from_real(centred)
    return {"u3": round(u3, 6), "u3_over_l2": round(u3 / l2, 6) if l2 > 1e-15 else 0.0}


def _prime_subset_stats(c_vals: Sequence[int], primes: Sequence[int]) -> Dict[str, Dict[str, object]]:
    total = len(c_vals)

    def _for_p(p: int) -> Tuple[str, Dict[str, object]]:
        if total == 0:
            return str(p), {"unique_residues": 0, "coverage": 0.0, "zero_hits": 0, "zero_rate": 0.0}
        mods = tuple(map(lambda c: c % p, c_vals))
        uniq = len(frozenset(mods))
        zeros = sum(map(lambda r: 1 if r == 0 else 0, mods))
        return str(p), {
            "unique_residues": uniq,
            "coverage": round(uniq / p, 6),
            "zero_hits": zeros,
            "zero_rate": round(zeros / total, 6),
        }

    return dict(map(_for_p, primes))


def _block_stats(words: Sequence[Tuple[int, ...]]) -> Dict[str, object]:
    if not words:
        return {"count": 0, "min": 0, "mean": 0.0, "max": 0, "le_2_frac": 0.0}
    counts = tuple(map(circular_block_count, words))
    return {
        "count": len(counts),
        "min": min(counts),
        "mean": round(sum(counts) / len(counts), 4),
        "max": max(counts),
        "le_2_frac": round(sum(map(lambda c: 1 if c <= 2 else 0, counts)) / len(counts), 6),
    }


def _carry_profile_2adic(c_vals: Sequence[int], s_len: int) -> Dict[str, Dict[str, float]]:
    k_val = 2 * s_len
    mask = (1 << k_val) - 1
    lows = tuple(map(lambda c: c & mask, c_vals))
    return {
        "low_K_popcount_ratio": metric_summary(tuple(map(lambda lk: popcount(lk) / k_val, lows))),
        "low_K_a11_ratio": metric_summary(tuple(map(lambda lk: _a11(lk) / max(1, k_val - 1), lows))),
        "mean_carry_chain_2adic": metric_summary(tuple(map(lambda lk: float(carry_chain_length(lk, "3x+1")), lows))),
    }


@dataclass(frozen=True)
class SignAsymmetricLegacySuite:
    """Immutable OOP suite unifying Phase-1 Track A and Track B sign-asymmetric probes."""

    def run_a1_lsb_avalanche_and_carry_fuel(
        self,
        bits_list: Sequence[int] = (10, 12, 14),
        high_glide_seeds: Sequence[int] = (27, 31, 35655),
    ) -> Dict[str, object]:
        def _shell(b_len: int) -> Dict[str, object]:
            n_odd = 1 << (b_len - 1)
            lo = (1 << b_len) + 1
            odd_inputs = tuple(map(lambda idx: lo + 2 * idx, range(n_odd)))

            def _map_entry(map_name: str) -> Tuple[str, Dict[str, object]]:
                surv = tuple(
                    filter(lambda x0: ballot_cone_depth(x0, max_steps=b_len, r=None, map_name=map_name) >= b_len, odd_inputs)
                )
                return map_name, {
                    "all_odd": _summarise_a1_subset(odd_inputs, map_name),
                    "cone_survivors": _summarise_a1_subset(surv, map_name),
                }

            return {"bits": b_len, "n_odd": n_odd, "by_map": dict(map(_map_entry, VALID_MAPS))}

        seeds_rep = dict(
            map(
                lambda seed: (str(seed), dict(map(lambda m: (m, _trace_seed_a1(seed, m)), VALID_MAPS))),
                high_glide_seeds,
            )
        )
        return {
            "probe": "A1_LSB_Avalanche_And_Carry_Fuel_CF2",
            "bits_list": list(bits_list),
            "shells": list(map(_shell, bits_list)),
            "high_glide_seeds": seeds_rep,
        }

    def run_a2_archimedean_overshoot_coupling(
        self,
        bits_list: Sequence[int] = (10, 12, 14),
        u3_max_bits: int = 10,
    ) -> Dict[str, object]:
        def _shell(b_len: int) -> Dict[str, object]:
            n_odd = 1 << (b_len - 1)
            lo = (1 << b_len) + 1
            odd_inputs = tuple(map(lambda idx: lo + 2 * idx, range(n_odd)))
            two_pow_b = 1 << b_len

            def _map_entry(map_name: str) -> Tuple[str, Dict[str, object]]:
                mult = 5 if map_name == "5x+1" else 3

                def _eval_x(x0: int) -> Tuple[bool, bool, float, float, float]:
                    def _adv(st: Tuple[int, int, int, bool, bool], _t: int):
                        cur, p2, pm, r0_ok, cone_ok = st
                        np2 = p2 << 1
                        npm = pm * mult if (cur & 1) else pm
                        n_cone = cone_ok and (np2 < npm)
                        nxt = foil_shortcut_step(cur, map_name=map_name)
                        return nxt, np2, npm, r0_ok and (nxt >= x0), n_cone

                    cur, _, pow_m, r0_ok, cone_ok = reduce(_adv, range(b_len), (x0, 1, 1, True, True))
                    if r0_ok:
                        delta_over_x = ((cur << b_len) - pow_m * x0) / (two_pow_b * x0)
                        return r0_ok, cone_ok, 1.0, two_pow_b / x0, delta_over_x
                    return r0_ok, cone_ok, 0.0, 0.0, 0.0

                recs = tuple(map(_eval_x, odd_inputs))
                f0 = tuple(map(lambda r: r[2], recs))
                f_invx = tuple(map(lambda r: r[3], recs))
                f_delta = tuple(map(lambda r: r[4], recs))
                entry: Dict[str, object] = {
                    "room0_count": sum(map(lambda r: 1 if r[0] else 0, recs)),
                    "cone_count": sum(map(lambda r: 1 if r[1] else 0, recs)),
                    "both_count": sum(map(lambda r: 1 if (r[0] and r[1]) else 0, recs)),
                    "room0_minus_cone": sum(map(lambda r: 1 if (r[0] and not r[1]) else 0, recs)),
                    "cone_minus_room0": sum(map(lambda r: 1 if (r[1] and not r[0]) else 0, recs)),
                    "u2": {"f0": _normed_u2_stats(f0), "f_invx": _normed_u2_stats(f_invx), "f_delta": _normed_u2_stats(f_delta)},
                }
                if b_len <= u3_max_bits:
                    entry["u3"] = {"f0": _normed_u3_stats(f0), "f_invx": _normed_u3_stats(f_invx), "f_delta": _normed_u3_stats(f_delta)}
                return map_name, entry

            by_map = dict(map(_map_entry, VALID_MAPS))
            p1, m1 = by_map["3x+1"], by_map["3x-1"]
            wnames = ("f0", "f_invx", "f_delta")
            diffs: Dict[str, object] = {
                "room0_minus_cone_diff": p1["room0_minus_cone"] - m1["room0_minus_cone"],
                "cone_minus_room0_diff": p1["cone_minus_room0"] - m1["cone_minus_room0"],
                "u2_diff": dict(map(lambda w: (w, round(p1["u2"][w]["u2"] - m1["u2"][w]["u2"], 6)), wnames)),
                "u2_over_l2_diff": dict(map(lambda w: (w, round(p1["u2"][w]["u2_over_l2"] - m1["u2"][w]["u2_over_l2"], 6)), wnames)),
            }
            if b_len <= u3_max_bits:
                diffs["u3_diff"] = dict(map(lambda w: (w, round(p1["u3"][w]["u3"] - m1["u3"][w]["u3"], 6)), wnames))
                diffs["u3_over_l2_diff"] = dict(map(lambda w: (w, round(p1["u3"][w]["u3_over_l2"] - m1["u3"][w]["u3_over_l2"], 6)), wnames))
            return {"bits": b_len, "n_odd": n_odd, "by_map": by_map, "diff_3p1_minus_3m1": diffs}

        return {
            "probe": "A2_Archimedean_Overshoot_Coupling",
            "bits_list": list(bits_list),
            "u3_max_bits": u3_max_bits,
            "shells": list(map(_shell, bits_list)),
        }

    def run_b1_cyclic_minimum_polytope(
        self,
        pairs: Sequence[Tuple[int, int]] = ((18, 11), (20, 12), (21, 13), (23, 14)),
        foil_pairs: Sequence[Tuple[int, int]] = ((11, 7), (19, 12)),
        max_words: int = 5000,
    ) -> Dict[str, object]:
        def _pos_case(sm: Tuple[int, int]) -> Dict[str, object]:
            s_len, m_val = sm
            d_val = (1 << s_len) - (3 ** m_val)
            if d_val <= 0:
                raise ValueError(f"Expected 2^{s_len} - 3^{m_val} > 0, got {d_val}")
            words = generate_ballot_words(s_len, m_val, max_words=max_words)
            factors = fast_prime_factors(d_val)
            primes = tuple(map(lambda pf: pf[0], factors))

            def _eval_w(w: Tuple[int, ...]) -> Tuple[int, bool, bool]:
                shifts = all_cyclic_sums(w, d_val)
                c0 = shifts[0]
                return c0, all(map(lambda sv: sv >= c0, shifts)), all(map(lambda sv: sv <= c0, shifts))

            recs = tuple(map(_eval_w, words))
            c_all = tuple(map(lambda r: r[0], recs))
            c_mp = tuple(map(lambda r: r[0], filter(lambda r: r[1], recs)))
            c_mm = tuple(map(lambda r: r[0], filter(lambda r: r[2], recs)))
            prime_meta = list(
                map(lambda pf: {"p": pf[0], "exp": pf[1], "ord_2": _mult_order(2, pf[0]), "ord_3": _mult_order(3, pf[0])}, factors)
            )
            return {
                "S": s_len,
                "m": m_val,
                "D": d_val,
                "factors": factors,
                "prime_orders": prime_meta,
                "ballot_scanned": len(words),
                "m_plus_count": len(c_mp),
                "m_minus_count": len(c_mm),
                "m_plus_thinning_ratio": _safe_mean(len(c_mp), len(words)),
                "m_minus_thinning_ratio": _safe_mean(len(c_mm), len(words)),
                "gcd_gt_1_rate_all": _safe_mean(sum(map(lambda c: 1 if math.gcd(c, d_val) > 1 else 0, c_all)), len(words)),
                "gcd_gt_1_rate_m_plus": _safe_mean(sum(map(lambda c: 1 if math.gcd(c, d_val) > 1 else 0, c_mp)), len(c_mp)),
                "exact_D_hits_all": sum(map(lambda c: 1 if c % d_val == 0 else 0, c_all)),
                "exact_D_hits_m_plus": sum(map(lambda c: 1 if c % d_val == 0 else 0, c_mp)),
                "prime_stats_all": _prime_subset_stats(c_all, primes),
                "prime_stats_m_plus": _prime_subset_stats(c_mp, primes),
                "prime_stats_m_minus": _prime_subset_stats(c_mm, primes),
            }

        def _foil_case(sm: Tuple[int, int]) -> Dict[str, object]:
            s_len, m_val = sm
            d_minus = (3 ** m_val) - (1 << s_len)
            if d_minus <= 0:
                raise ValueError(f"Expected 3^{m_val} - 2^{s_len} > 0, got {d_minus}")
            words = generate_ballot_words(s_len, m_val, max_words=max_words)
            factors = fast_prime_factors(d_minus)

            def _eval_w(w: Tuple[int, ...]) -> Tuple[int, bool]:
                shifts = all_cyclic_sums(w, -d_minus)
                c0 = shifts[0]
                return c0, all(map(lambda sv: sv >= c0, shifts))

            recs = tuple(map(_eval_w, words))
            m_min = tuple(map(lambda r: r[0], filter(lambda r: r[1], recs)))
            hits_all = sorted(frozenset(map(lambda r: r[0] // d_minus, filter(lambda r: r[0] % d_minus == 0, recs))))
            hits_min = sorted(frozenset(map(lambda c: c // d_minus, filter(lambda c: c % d_minus == 0, m_min))))
            return {
                "S": s_len,
                "m": m_val,
                "D_minus": d_minus,
                "factors": factors,
                "ballot_scanned": len(words),
                "m_foil_min_count": len(m_min),
                "thinning_ratio": _safe_mean(len(m_min), len(words)),
                "exact_D_minus_hits_all": hits_all,
                "exact_D_minus_hits_min": hits_min,
            }

        return {
            "probe": "B1_Cyclic_Minimum_Polytope",
            "max_words": max_words,
            "positive_3p1_cases": list(map(_pos_case, pairs)),
            "foil_3m1_cases": list(map(_foil_case, foil_pairs)),
        }

    def run_b2_2adic_positivity_and_crt_on_mplus(
        self,
        pairs: Sequence[Tuple[int, int]] = ((18, 11), (20, 12), (21, 13), (23, 14)),
        max_words: int = 5000,
    ) -> Dict[str, object]:
        def _run_case(sm: Tuple[int, int]) -> Dict[str, object]:
            s_len, m_val = sm
            d_val = (1 << s_len) - (3 ** m_val)
            words = generate_ballot_words(s_len, m_val, max_words=max_words)
            primes = list(map(lambda pf: pf[0], fast_prime_factors(d_val)))

            def _eval_w(w: Tuple[int, ...]) -> Tuple[Tuple[int, ...], int, bool]:
                shifts = all_cyclic_sums(w, d_val)
                c0 = shifts[0]
                return w, c0, all(map(lambda sv: sv >= c0, shifts))

            recs = tuple(map(_eval_w, words))
            c_all = tuple(map(lambda r: r[1], recs))
            mp_recs = tuple(filter(lambda r: r[2], recs))
            mplus_words = tuple(map(lambda r: r[0], mp_recs))
            c_mplus = tuple(map(lambda r: r[1], mp_recs))
            c_div = tuple(filter(lambda c: math.gcd(c, d_val) > 1, c_mplus))
            c_cop = tuple(filter(lambda c: math.gcd(c, d_val) == 1, c_mplus))

            def _crt_row(pair: Tuple[int, int]) -> Dict[str, object]:
                p1, p2 = pair
                mod12 = p1 * p2
                uniq_all = len(frozenset(map(lambda c: c % mod12, c_all)))
                uniq_mp = len(frozenset(map(lambda c: c % mod12, c_mplus)))
                da, dm = max(1, len(c_all)), max(1, len(c_mplus))
                p1_a = sum(map(lambda c: 1 if c % p1 == 0 else 0, c_all)) / da
                p2_a = sum(map(lambda c: 1 if c % p2 == 0 else 0, c_all)) / da
                jt_a = sum(map(lambda c: 1 if c % mod12 == 0 else 0, c_all)) / da
                p1_m = sum(map(lambda c: 1 if c % p1 == 0 else 0, c_mplus)) / dm
                p2_m = sum(map(lambda c: 1 if c % p2 == 0 else 0, c_mplus)) / dm
                jt_m = sum(map(lambda c: 1 if c % mod12 == 0 else 0, c_mplus)) / dm
                return {
                    "p1": p1,
                    "p2": p2,
                    "p1_p2": mod12,
                    "within_1e6": mod12 <= 1_000_000,
                    "all_ballot_unique_mod": uniq_all,
                    "all_ballot_coverage": round(uniq_all / mod12, 6),
                    "m_plus_unique_mod": uniq_mp,
                    "m_plus_coverage": round(uniq_mp / mod12, 6),
                    "all_ballot_joint_zero": round(jt_a, 6),
                    "all_ballot_prod_marginals": round(p1_a * p2_a, 6),
                    "m_plus_joint_zero": round(jt_m, 6),
                    "m_plus_prod_marginals": round(p1_m * p2_m, 6),
                }

            x_mins = tuple(map(lambda c: c / d_val, c_mplus))
            return {
                "S": s_len,
                "m": m_val,
                "D": d_val,
                "primes": primes,
                "block_complexity_all": _block_stats(words),
                "block_complexity_m_plus": _block_stats(mplus_words),
                "crt_prime_pairs": list(map(_crt_row, combinations(primes, 2))),
                "x_min_m_plus": {
                    "count": len(x_mins),
                    "min": round(min(x_mins), 4) if x_mins else 0.0,
                    "median": round(_median(x_mins), 4),
                    "max": round(max(x_mins), 4) if x_mins else 0.0,
                },
                "carry_2adic_m_plus": {
                    "divisible_count": len(c_div),
                    "coprime_count": len(c_cop),
                    "divisible": _carry_profile_2adic(c_div, s_len),
                    "coprime": _carry_profile_2adic(c_cop, s_len),
                },
            }

        return {
            "probe": "B2_2Adic_Positivity_And_CRT_On_MPlus",
            "max_words": max_words,
            "cases": list(map(_run_case, pairs)),
        }


def probe_a1_lsb_avalanche_and_carry_fuel(
    bits_list: Sequence[int] = (10, 12, 14),
    high_glide_seeds: Sequence[int] = (27, 31, 35655),
) -> Dict[str, object]:
    """Probe A1 + Track CF-2: LSB carry-avalanche and carry-fuel asymmetry across foils."""
    return SignAsymmetricLegacySuite().run_a1_lsb_avalanche_and_carry_fuel(
        bits_list=bits_list,
        high_glide_seeds=high_glide_seeds,
    )


def probe_a2_archimedean_overshoot_coupling(
    bits_list: Sequence[int] = (10, 12, 14),
    u3_max_bits: int = 10,
) -> Dict[str, object]:
    """Probe A2: Room-0 vs strict-cone boundary layers and weighted Gowers `U^2`/`U^3` norms."""
    return SignAsymmetricLegacySuite().run_a2_archimedean_overshoot_coupling(
        bits_list=bits_list,
        u3_max_bits=u3_max_bits,
    )


def probe_b1_cyclic_minimum_polytope(
    pairs: Sequence[Tuple[int, int]] = ((18, 11), (20, 12), (21, 13), (23, 14)),
    foil_pairs: Sequence[Tuple[int, int]] = ((11, 7), (19, 12)),
    max_words: int = 5000,
) -> Dict[str, object]:
    """Probe B1: Thinning, exact divisibility, and prime-residue spectra on `M_+(S, m)` and `M_-`."""
    return SignAsymmetricLegacySuite().run_b1_cyclic_minimum_polytope(
        pairs=pairs,
        foil_pairs=foil_pairs,
        max_words=max_words,
    )


def probe_b2_2adic_positivity_and_crt_on_mplus(
    pairs: Sequence[Tuple[int, int]] = ((18, 11), (20, 12), (21, 13), (23, 14)),
    max_words: int = 5000,
) -> Dict[str, object]:
    """Probe B2: Circular block complexity, CRT prime-pair coupling, and 2-adic carries on `M_+`."""
    return SignAsymmetricLegacySuite().run_b2_2adic_positivity_and_crt_on_mplus(
        pairs=pairs,
        max_words=max_words,
    )


def run_sign_asymmetric_probes(
    bits_list: Sequence[int] = (10, 12, 14),
    u3_max_bits: int = 10,
    pairs: Sequence[Tuple[int, int]] = ((18, 11), (20, 12), (21, 13), (23, 14)),
    foil_pairs: Sequence[Tuple[int, int]] = ((11, 7), (19, 12)),
    max_words: int = 5000,
) -> Dict[str, object]:
    """Run all 4 Phase-1 sign-asymmetric Wall 1 & Wall 2 probes."""
    suite = SignAsymmetricLegacySuite()
    return {
        "probe_a1": suite.run_a1_lsb_avalanche_and_carry_fuel(bits_list=bits_list),
        "probe_a2": suite.run_a2_archimedean_overshoot_coupling(bits_list=bits_list, u3_max_bits=u3_max_bits),
        "probe_b1": suite.run_b1_cyclic_minimum_polytope(pairs=pairs, foil_pairs=foil_pairs, max_words=max_words),
        "probe_b2": suite.run_b2_2adic_positivity_and_crt_on_mplus(pairs=pairs, max_words=max_words),
    }


__all__ = [
    "SignAsymmetricLegacySuite",
    "all_cyclic_sums",
    "probe_a1_lsb_avalanche_and_carry_fuel",
    "probe_a2_archimedean_overshoot_coupling",
    "probe_b1_cyclic_minimum_polytope",
    "probe_b2_2adic_positivity_and_crt_on_mplus",
    "run_sign_asymmetric_probes",
]

# APAF Bioinformatics | sign_asymmetric_probes.py | Approved | 2026-12-19
