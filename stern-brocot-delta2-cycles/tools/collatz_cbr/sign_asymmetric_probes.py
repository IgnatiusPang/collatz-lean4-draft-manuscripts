"""Phase-1 sign-asymmetric full-carry (Track A) and cyclic-minimum polytope (Track B) probes."""

from __future__ import annotations

import math
from typing import Dict, List, Sequence, Tuple

from .core import (
    VALID_MAPS,
    ballot_cone_depth,
    carry_chain_length,
    foil_shortcut_step,
    popcount,
    room0_depth,
)
from .literature_probes import (
    _circular_block_count,
    _gowers_u2_from_real,
    _gowers_u3_from_real,
    fast_prime_factors,
)
from .reciprocity import _generate_ballot_words, _metric_summary, cycle_sum_C


def _trailing_ones(n: int) -> int:
    """Return 2-adic valuation v_2(n + 1), the length of the LSB trailing 1-bit run."""
    if n <= 0:
        return 0
    m = n + 1
    return (m & -m).bit_length() - 1


def _trailing_zeros(n: int) -> int:
    """Return 2-adic valuation v_2(n) for positive integer n."""
    if n <= 0:
        return 0
    return (n & -n).bit_length() - 1


def _a11(n: int) -> int:
    """Count adjacent 11 bit pairs in binary expansion of n."""
    return popcount(n & (n >> 1))


def _is_carry_active(n: int) -> bool:
    """Return True iff n is odd and has at least one adjacent 11 pair (exactCarry >= 3)."""
    return (n & 1) == 1 and (n & (n >> 1)) != 0


def _mult_order(base: int, prime: int) -> int:
    """Compute multiplicative order of `base` modulo odd `prime` coprime to `base`."""
    if prime <= 2 or base % prime == 0:
        return 0
    order = prime - 1
    for p_fac, _ in fast_prime_factors(prime - 1):
        while order % p_fac == 0 and pow(base, order // p_fac, prime) == 1:
            order //= p_fac
    return order


def _all_cyclic_sums(word: Tuple[int, ...], signed_D: int) -> List[int]:
    """Compute [C(sigma^t w) for 0 <= t < S] in O(S) using 2*C(sigma w) = 3*C(w) + (2^S - 3^m)."""
    c_cur = cycle_sum_C(word)
    sums: List[int] = [c_cur]
    for idx in range(len(word) - 1):
        if word[idx] == 0:
            c_cur //= 2
        else:
            c_cur = (3 * c_cur + signed_D) // 2
        sums.append(c_cur)
    return sums


def _safe_mean(total: float, count: int) -> float:
    return round(total / count, 6) if count > 0 else 0.0


def _summarise_a1_subset(
    inputs: Sequence[int],
    map_name: str,
    ks: Tuple[int, ...] = (1, 2, 4, 8),
    alphas: Tuple[float, ...] = (0.0, 0.25, 0.5, 1.0),
) -> Dict[str, object]:
    """Compute multi-step Hamming drift, Psi_alpha drift, LSB collapse, and CF-2 carry-fuel rates."""
    n = len(inputs)
    if n == 0:
        return {"count": 0}

    max_k = max(ks)
    delta_s2_sum = {k: 0 for k in ks}
    psi_drift_sum = {k: {a: 0.0 for a in alphas} for k in ks}

    pre_t1_sum = 0
    post_odd_count = 0
    post_odd_t1_sum = 0
    post_even_count = 0
    post_even_tz_sum = 0
    collapse_ge2_denom = 0
    collapse_ge2_num = 0

    delta_a11_sum = 0
    replenish_count = 0
    burn_count = 0
    carry_active_count = 0
    carry_active_next_count = 0

    strata_buckets: Dict[str, Dict[str, int]] = {
        label: {
            "count": 0,
            "delta_s2_sum": 0,
            "delta_a11_sum": 0,
            "replenish": 0,
            "burn": 0,
            "active": 0,
            "active_next": 0,
        }
        for label in ("1", "2", "3", ">=4")
    }

    for x0 in inputs:
        s0 = popcount(x0)
        l0 = math.log2(x0)
        a0 = _a11(x0)
        t1_0 = _trailing_ones(x0)
        active0 = _is_carry_active(x0)

        pre_t1_sum += t1_0
        if active0:
            carry_active_count += 1

        cur = x0
        y1 = 0
        for step in range(1, max_k + 1):
            cur = foil_shortcut_step(cur, map_name=map_name)
            if step == 1:
                y1 = cur
            if step in delta_s2_sum:
                s_k = popcount(cur)
                l_k = math.log2(cur)
                ds = s_k - s0
                dl = l_k - l0
                delta_s2_sum[step] += ds
                for alpha in alphas:
                    psi_drift_sum[step][alpha] += dl + alpha * ds

        a1 = _a11(y1)
        da11 = a1 - a0
        delta_a11_sum += da11
        if da11 > 0:
            replenish_count += 1
        elif da11 < 0:
            burn_count += 1

        if (y1 & 1) == 1:
            post_odd_count += 1
            t1_1 = _trailing_ones(y1)
            post_odd_t1_sum += t1_1
            if t1_0 >= 2:
                collapse_ge2_denom += 1
                if t1_1 < t1_0:
                    collapse_ge2_num += 1
        else:
            post_even_count += 1
            post_even_tz_sum += _trailing_zeros(y1)
            if t1_0 >= 2:
                collapse_ge2_denom += 1
                collapse_ge2_num += 1

        active1 = _is_carry_active(y1)
        if active0 and active1:
            carry_active_next_count += 1

        bucket_key = str(t1_0) if t1_0 <= 3 else ">=4"
        bk = strata_buckets[bucket_key]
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

    strata_summary = {}
    for label, bk in strata_buckets.items():
        cnt = bk["count"]
        act = bk["active"]
        strata_summary[label] = {
            "count": cnt,
            "mean_delta_s2": _safe_mean(bk["delta_s2_sum"], cnt),
            "mean_delta_a11": _safe_mean(bk["delta_a11_sum"], cnt),
            "replenish_rate": _safe_mean(bk["replenish"], cnt),
            "burn_rate": _safe_mean(bk["burn"], cnt),
            "persist_given_active": _safe_mean(bk["active_next"], act),
        }

    return {
        "count": n,
        "mean_delta_s2": {str(k): _safe_mean(delta_s2_sum[k], n) for k in ks},
        "mean_delta_psi_alpha": {
            str(k): {str(a): _safe_mean(psi_drift_sum[k][a], n) for a in alphas}
            for k in ks
        },
        "lsb_collapse": {
            "mean_pre_trailing_ones": _safe_mean(pre_t1_sum, n),
            "post_even_frac": _safe_mean(post_even_count, n),
            "mean_post_even_tz": _safe_mean(post_even_tz_sum, post_even_count),
            "mean_post_odd_trailing_ones": _safe_mean(post_odd_t1_sum, post_odd_count),
            "collapsed_given_t1_ge_2": _safe_mean(collapse_ge2_num, collapse_ge2_denom),
        },
        "carry_fuel_cf2": {
            "mean_delta_a11": _safe_mean(delta_a11_sum, n),
            "replenish_rate": _safe_mean(replenish_count, n),
            "burn_rate": _safe_mean(burn_count, n),
            "carry_active_prob": _safe_mean(carry_active_count, n),
            "persist_given_active": _safe_mean(carry_active_next_count, carry_active_count),
            "by_trailing_ones": strata_summary,
        },
    }


def _trace_seed_a1(seed: int, map_name: str, max_steps: int = 300) -> Dict[str, object]:
    """Trace LSB Hamming-weight and carry-fuel metrics on one seed over Room-0 / prefix window."""
    l_room0 = room0_depth(seed, max_steps=max_steps, r=None, map_name=map_name)
    eval_steps = max(1, min(max_steps, l_room0 if l_room0 > 0 else 50))
    cur = seed
    ds2_sum = 0
    da11_sum = 0
    max_a11 = _a11(cur)
    active_steps = 0
    for _ in range(eval_steps):
        if _is_carry_active(cur):
            active_steps += 1
        nxt = foil_shortcut_step(cur, map_name=map_name)
        ds2_sum += popcount(nxt) - popcount(cur)
        a_nxt = _a11(nxt)
        da11_sum += a_nxt - _a11(cur)
        if a_nxt > max_a11:
            max_a11 = a_nxt
        cur = nxt
    return {
        "seed": seed,
        "L_room0": l_room0,
        "eval_steps": eval_steps,
        "mean_delta1_s2": _safe_mean(ds2_sum, eval_steps),
        "mean_delta1_a11": _safe_mean(da11_sum, eval_steps),
        "max_a11": max_a11,
        "carry_active_frac": _safe_mean(active_steps, eval_steps),
    }


def probe_a1_lsb_avalanche_and_carry_fuel(
    bits_list: Sequence[int] = (10, 12, 14),
    high_glide_seeds: Sequence[int] = (27, 31, 35655),
) -> Dict[str, object]:
    """Probe A1 + Track CF-2: LSB carry-avalanche and carry-fuel asymmetry across foils."""
    shells: List[Dict[str, object]] = []
    for B in bits_list:
        n_odd = 1 << (B - 1)
        lo = (1 << B) + 1
        odd_inputs = [lo + 2 * idx for idx in range(n_odd)]
        by_map: Dict[str, object] = {}
        for map_name in VALID_MAPS:
            cone_survivors = [
                x0
                for x0 in odd_inputs
                if ballot_cone_depth(x0, max_steps=B, r=None, map_name=map_name) >= B
            ]
            by_map[map_name] = {
                "all_odd": _summarise_a1_subset(odd_inputs, map_name),
                "cone_survivors": _summarise_a1_subset(cone_survivors, map_name),
            }
        shells.append(
            {
                "bits": B,
                "n_odd": n_odd,
                "by_map": by_map,
            }
        )

    seeds_report: Dict[str, Dict[str, object]] = {}
    for seed in high_glide_seeds:
        seeds_report[str(seed)] = {
            map_name: _trace_seed_a1(seed, map_name) for map_name in VALID_MAPS
        }

    return {
        "probe": "A1_LSB_Avalanche_And_Carry_Fuel_CF2",
        "bits_list": list(bits_list),
        "shells": shells,
        "high_glide_seeds": seeds_report,
    }


def _normed_u2_stats(vals: Sequence[float]) -> Dict[str, float]:
    """Compute raw centred Gowers U^2 and L^2-normalised centred U^2."""
    n = len(vals)
    mean_v = sum(vals) / n
    centred = [v - mean_v for v in vals]
    l2 = (sum(v * v for v in centred) / n) ** 0.5
    u2 = _gowers_u2_from_real(centred)
    return {
        "mean": round(mean_v, 6),
        "l2_centred": round(l2, 6),
        "u2": round(u2, 6),
        "u2_over_l2": round(u2 / l2, 6) if l2 > 1e-15 else 0.0,
    }


def _normed_u3_stats(vals: Sequence[float]) -> Dict[str, float]:
    """Compute raw centred Gowers U^3 and L^2-normalised centred U^3."""
    n = len(vals)
    mean_v = sum(vals) / n
    centred = [v - mean_v for v in vals]
    l2 = (sum(v * v for v in centred) / n) ** 0.5
    u3 = _gowers_u3_from_real(centred)
    return {
        "u3": round(u3, 6),
        "u3_over_l2": round(u3 / l2, 6) if l2 > 1e-15 else 0.0,
    }


def probe_a2_archimedean_overshoot_coupling(
    bits_list: Sequence[int] = (10, 12, 14),
    u3_max_bits: int = 10,
) -> Dict[str, object]:
    """Probe A2: Room-0 vs strict-cone boundary layers and weighted Gowers U^2/U^3 norms."""
    shells: List[Dict[str, object]] = []
    for B in bits_list:
        n_odd = 1 << (B - 1)
        lo = (1 << B) + 1
        odd_inputs = [lo + 2 * idx for idx in range(n_odd)]
        two_pow_B = 1 << B
        by_map: Dict[str, Dict[str, object]] = {}

        for map_name in VALID_MAPS:
            mult = 5 if map_name == "5x+1" else 3
            room0_flags: List[bool] = []
            cone_flags: List[bool] = []
            f0: List[float] = []
            f_invx: List[float] = []
            f_delta: List[float] = []

            both_count = 0
            room0_minus_cone = 0
            cone_minus_room0 = 0
            room0_count = 0
            cone_count = 0

            for x0 in odd_inputs:
                cur = x0
                ones = 0
                pow2 = 1
                pow_mult = 1
                r0_ok = True
                cone_ok = True
                for _ in range(B):
                    if cur % 2 == 1:
                        ones += 1
                        pow_mult *= mult
                    pow2 *= 2
                    if not (pow2 < pow_mult):
                        cone_ok = False
                    cur = foil_shortcut_step(cur, map_name=map_name)
                    if cur < x0:
                        r0_ok = False

                room0_flags.append(r0_ok)
                cone_flags.append(cone_ok)
                if r0_ok:
                    room0_count += 1
                if cone_ok:
                    cone_count += 1
                if r0_ok and cone_ok:
                    both_count += 1
                elif r0_ok and not cone_ok:
                    room0_minus_cone += 1
                elif cone_ok and not r0_ok:
                    cone_minus_room0 += 1

                if r0_ok:
                    delta_over_x = ((cur << B) - pow_mult * x0) / (two_pow_B * x0)
                    f0.append(1.0)
                    f_invx.append(two_pow_B / x0)
                    f_delta.append(delta_over_x)
                else:
                    f0.append(0.0)
                    f_invx.append(0.0)
                    f_delta.append(0.0)

            entry: Dict[str, object] = {
                "room0_count": room0_count,
                "cone_count": cone_count,
                "both_count": both_count,
                "room0_minus_cone": room0_minus_cone,
                "cone_minus_room0": cone_minus_room0,
                "u2": {
                    "f0": _normed_u2_stats(f0),
                    "f_invx": _normed_u2_stats(f_invx),
                    "f_delta": _normed_u2_stats(f_delta),
                },
            }
            if B <= u3_max_bits:
                entry["u3"] = {
                    "f0": _normed_u3_stats(f0),
                    "f_invx": _normed_u3_stats(f_invx),
                    "f_delta": _normed_u3_stats(f_delta),
                }
            by_map[map_name] = entry

        p1 = by_map["3x+1"]
        m1 = by_map["3x-1"]
        diffs = {
            "room0_minus_cone_diff": p1["room0_minus_cone"] - m1["room0_minus_cone"],
            "cone_minus_room0_diff": p1["cone_minus_room0"] - m1["cone_minus_room0"],
            "u2_diff": {
                wname: round(p1["u2"][wname]["u2"] - m1["u2"][wname]["u2"], 6)
                for wname in ("f0", "f_invx", "f_delta")
            },
            "u2_over_l2_diff": {
                wname: round(p1["u2"][wname]["u2_over_l2"] - m1["u2"][wname]["u2_over_l2"], 6)
                for wname in ("f0", "f_invx", "f_delta")
            },
        }
        if B <= u3_max_bits:
            diffs["u3_diff"] = {
                wname: round(p1["u3"][wname]["u3"] - m1["u3"][wname]["u3"], 6)
                for wname in ("f0", "f_invx", "f_delta")
            }
            diffs["u3_over_l2_diff"] = {
                wname: round(p1["u3"][wname]["u3_over_l2"] - m1["u3"][wname]["u3_over_l2"], 6)
                for wname in ("f0", "f_invx", "f_delta")
            }

        shells.append(
            {
                "bits": B,
                "n_odd": n_odd,
                "by_map": by_map,
                "diff_3p1_minus_3m1": diffs,
            }
        )

    return {
        "probe": "A2_Archimedean_Overshoot_Coupling",
        "bits_list": list(bits_list),
        "u3_max_bits": u3_max_bits,
        "shells": shells,
    }


def _prime_subset_stats(
    c_vals: Sequence[int],
    primes: Sequence[int],
) -> Dict[str, Dict[str, object]]:
    """Compute per-prime residue coverage and zero-hit rates on a list of C(w) values."""
    total = len(c_vals)
    out: Dict[str, Dict[str, object]] = {}
    for p in primes:
        if total == 0:
            out[str(p)] = {"unique_residues": 0, "coverage": 0.0, "zero_hits": 0, "zero_rate": 0.0}
            continue
        mods = [c % p for c in c_vals]
        uniq = len(set(mods))
        zero_hits = sum(1 for r in mods if r == 0)
        out[str(p)] = {
            "unique_residues": uniq,
            "coverage": round(uniq / p, 6),
            "zero_hits": zero_hits,
            "zero_rate": round(zero_hits / total, 6),
        }
    return out


def probe_b1_cyclic_minimum_polytope(
    pairs: Sequence[Tuple[int, int]] = ((18, 11), (20, 12), (21, 13), (23, 14)),
    foil_pairs: Sequence[Tuple[int, int]] = ((11, 7), (19, 12)),
    max_words: int = 5000,
) -> Dict[str, object]:
    """Probe B1: Thinning, exact divisibility, and prime-residue spectra on M_+(S, m) and M_-."""
    positive_cases: List[Dict[str, object]] = []
    for S, m in pairs:
        D = (1 << S) - (3 ** m)
        if D <= 0:
            raise ValueError(f"Expected 2^{S} - 3^{m} > 0, got {D}")
        words = _generate_ballot_words(S, m, max_words=max_words)
        factors = fast_prime_factors(D)
        primes = [p for p, _ in factors]

        c_all: List[int] = []
        c_mplus: List[int] = []
        c_mminus: List[int] = []
        gcd_gt1_all = 0
        gcd_gt1_mplus = 0
        exact_D_all = 0
        exact_D_mplus = 0

        for w in words:
            shifts = _all_cyclic_sums(w, D)
            c0 = shifts[0]
            c_all.append(c0)
            g = math.gcd(c0, D)
            if g > 1:
                gcd_gt1_all += 1
            if c0 % D == 0:
                exact_D_all += 1
            if all(sv >= c0 for sv in shifts):
                c_mplus.append(c0)
                if g > 1:
                    gcd_gt1_mplus += 1
                if c0 % D == 0:
                    exact_D_mplus += 1
            if all(sv <= c0 for sv in shifts):
                c_mminus.append(c0)

        prime_meta = [
            {
                "p": p,
                "exp": exp,
                "ord_2": _mult_order(2, p),
                "ord_3": _mult_order(3, p),
            }
            for p, exp in factors
        ]
        positive_cases.append(
            {
                "S": S,
                "m": m,
                "D": D,
                "factors": factors,
                "prime_orders": prime_meta,
                "ballot_scanned": len(words),
                "m_plus_count": len(c_mplus),
                "m_minus_count": len(c_mminus),
                "m_plus_thinning_ratio": _safe_mean(len(c_mplus), len(words)),
                "m_minus_thinning_ratio": _safe_mean(len(c_mminus), len(words)),
                "gcd_gt_1_rate_all": _safe_mean(gcd_gt1_all, len(words)),
                "gcd_gt_1_rate_m_plus": _safe_mean(gcd_gt1_mplus, len(c_mplus)),
                "exact_D_hits_all": exact_D_all,
                "exact_D_hits_m_plus": exact_D_mplus,
                "prime_stats_all": _prime_subset_stats(c_all, primes),
                "prime_stats_m_plus": _prime_subset_stats(c_mplus, primes),
                "prime_stats_m_minus": _prime_subset_stats(c_mminus, primes),
            }
        )

    foil_cases: List[Dict[str, object]] = []
    for S, m in foil_pairs:
        D_minus = (3 ** m) - (1 << S)
        if D_minus <= 0:
            raise ValueError(f"Expected 3^{m} - 2^{S} > 0, got {D_minus}")
        signed_D = -D_minus
        words = _generate_ballot_words(S, m, max_words=max_words)
        factors = fast_prime_factors(D_minus)
        m_foil_min: List[int] = []
        exact_hits_all: List[int] = []
        exact_hits_min: List[int] = []
        for w in words:
            shifts = _all_cyclic_sums(w, signed_D)
            c0 = shifts[0]
            if c0 % D_minus == 0:
                exact_hits_all.append(c0 // D_minus)
            if all(sv >= c0 for sv in shifts):
                m_foil_min.append(c0)
                if c0 % D_minus == 0:
                    exact_hits_min.append(c0 // D_minus)
        foil_cases.append(
            {
                "S": S,
                "m": m,
                "D_minus": D_minus,
                "factors": factors,
                "ballot_scanned": len(words),
                "m_foil_min_count": len(m_foil_min),
                "thinning_ratio": _safe_mean(len(m_foil_min), len(words)),
                "exact_D_minus_hits_all": sorted(set(exact_hits_all)),
                "exact_D_minus_hits_min": sorted(set(exact_hits_min)),
            }
        )

    return {
        "probe": "B1_Cyclic_Minimum_Polytope",
        "max_words": max_words,
        "positive_3p1_cases": positive_cases,
        "foil_3m1_cases": foil_cases,
    }


def _block_stats(words: Sequence[Tuple[int, ...]]) -> Dict[str, object]:
    if not words:
        return {"count": 0, "min": 0, "mean": 0.0, "max": 0, "le_2_frac": 0.0}
    counts = [_circular_block_count(w) for w in words]
    le2 = sum(1 for c in counts if c <= 2)
    return {
        "count": len(counts),
        "min": min(counts),
        "mean": round(sum(counts) / len(counts), 4),
        "max": max(counts),
        "le_2_frac": round(le2 / len(counts), 6),
    }


def _median(vals: Sequence[float]) -> float:
    if not vals:
        return 0.0
    s = sorted(vals)
    mid = len(s) // 2
    if len(s) % 2 == 1:
        return s[mid]
    return 0.5 * (s[mid - 1] + s[mid])


def _carry_profile_2adic(c_vals: Sequence[int], S: int) -> Dict[str, Dict[str, float]]:
    """Summarise K = 2S 2-adic carry-chain length and a11/popcount statistics of C(w) mod 2^K."""
    K = 2 * S
    mask = (1 << K) - 1
    pop_ratios: List[float] = []
    a11_ratios: List[float] = []
    carry_lens: List[float] = []
    for c_val in c_vals:
        low_k = c_val & mask
        pop_ratios.append(popcount(low_k) / K)
        a11_ratios.append(_a11(low_k) / max(1, K - 1))
        carry_lens.append(float(carry_chain_length(low_k, map_name="3x+1")))
    return {
        "low_K_popcount_ratio": _metric_summary(pop_ratios),
        "low_K_a11_ratio": _metric_summary(a11_ratios),
        "mean_carry_chain_2adic": _metric_summary(carry_lens),
    }


def probe_b2_2adic_positivity_and_crt_on_mplus(
    pairs: Sequence[Tuple[int, int]] = ((18, 11), (20, 12), (21, 13), (23, 14)),
    max_words: int = 5000,
) -> Dict[str, object]:
    """Probe B2: Circular block complexity, CRT prime-pair coupling, x_min, and 2-adic carries on M_+."""
    cases: List[Dict[str, object]] = []
    for S, m in pairs:
        D = (1 << S) - (3 ** m)
        words = _generate_ballot_words(S, m, max_words=max_words)
        primes = [p for p, _ in fast_prime_factors(D)]

        mplus_words: List[Tuple[int, ...]] = []
        c_all: List[int] = []
        c_mplus: List[int] = []
        c_div: List[int] = []
        c_cop: List[int] = []

        for w in words:
            shifts = _all_cyclic_sums(w, D)
            c0 = shifts[0]
            c_all.append(c0)
            if all(sv >= c0 for sv in shifts):
                mplus_words.append(w)
                c_mplus.append(c0)
                if math.gcd(c0, D) > 1:
                    c_div.append(c0)
                else:
                    c_cop.append(c0)

        crt_pairs: List[Dict[str, object]] = []
        for idx_i in range(len(primes)):
            for idx_j in range(idx_i + 1, len(primes)):
                p1, p2 = primes[idx_i], primes[idx_j]
                mod12 = p1 * p2
                uniq_all = len({c % mod12 for c in c_all})
                uniq_mp = len({c % mod12 for c in c_mplus})
                p1_zero_all = sum(1 for c in c_all if c % p1 == 0) / max(1, len(c_all))
                p2_zero_all = sum(1 for c in c_all if c % p2 == 0) / max(1, len(c_all))
                joint_all = sum(1 for c in c_all if c % mod12 == 0) / max(1, len(c_all))
                p1_zero_mp = sum(1 for c in c_mplus if c % p1 == 0) / max(1, len(c_mplus))
                p2_zero_mp = sum(1 for c in c_mplus if c % p2 == 0) / max(1, len(c_mplus))
                joint_mp = sum(1 for c in c_mplus if c % mod12 == 0) / max(1, len(c_mplus))
                crt_pairs.append(
                    {
                        "p1": p1,
                        "p2": p2,
                        "p1_p2": mod12,
                        "within_1e6": mod12 <= 1_000_000,
                        "all_ballot_unique_mod": uniq_all,
                        "all_ballot_coverage": round(uniq_all / mod12, 6),
                        "m_plus_unique_mod": uniq_mp,
                        "m_plus_coverage": round(uniq_mp / mod12, 6),
                        "all_ballot_joint_zero": round(joint_all, 6),
                        "all_ballot_prod_marginals": round(p1_zero_all * p2_zero_all, 6),
                        "m_plus_joint_zero": round(joint_mp, 6),
                        "m_plus_prod_marginals": round(p1_zero_mp * p2_zero_mp, 6),
                    }
                )

        x_mins = [c / D for c in c_mplus]
        cases.append(
            {
                "S": S,
                "m": m,
                "D": D,
                "primes": primes,
                "block_complexity_all": _block_stats(words),
                "block_complexity_m_plus": _block_stats(mplus_words),
                "crt_prime_pairs": crt_pairs,
                "x_min_m_plus": {
                    "count": len(x_mins),
                    "min": round(min(x_mins), 4) if x_mins else 0.0,
                    "median": round(_median(x_mins), 4),
                    "max": round(max(x_mins), 4) if x_mins else 0.0,
                },
                "carry_2adic_m_plus": {
                    "divisible_count": len(c_div),
                    "coprime_count": len(c_cop),
                    "divisible": _carry_profile_2adic(c_div, S),
                    "coprime": _carry_profile_2adic(c_cop, S),
                },
            }
        )

    return {
        "probe": "B2_2Adic_Positivity_And_CRT_On_MPlus",
        "max_words": max_words,
        "cases": cases,
    }


def run_sign_asymmetric_probes(
    bits_list: Sequence[int] = (10, 12, 14),
    u3_max_bits: int = 10,
    pairs: Sequence[Tuple[int, int]] = ((18, 11), (20, 12), (21, 13), (23, 14)),
    foil_pairs: Sequence[Tuple[int, int]] = ((11, 7), (19, 12)),
    max_words: int = 5000,
) -> Dict[str, object]:
    """Run all 4 Phase-1 sign-asymmetric Wall 1 & Wall 2 probes (A1+CF-2, A2, B1, B2)."""
    return {
        "probe_a1": probe_a1_lsb_avalanche_and_carry_fuel(bits_list=bits_list),
        "probe_a2": probe_a2_archimedean_overshoot_coupling(
            bits_list=bits_list, u3_max_bits=u3_max_bits
        ),
        "probe_b1": probe_b1_cyclic_minimum_polytope(
            pairs=pairs, foil_pairs=foil_pairs, max_words=max_words
        ),
        "probe_b2": probe_b2_2adic_positivity_and_crt_on_mplus(
            pairs=pairs, max_words=max_words
        ),
    }
