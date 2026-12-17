"""Layer 4: Sturmian defect transition (d=0,1 vs d>=2) and modulo-p^2 Witt quotients."""

from __future__ import annotations

import math
from typing import Dict, List, Set, Tuple

from .core import carry_chain_length, exact_carry, popcount


def christoffel_word(S: int, m: int) -> Tuple[int, ...]:
    """Construct the canonical length-S, weight-m lower Christoffel word over {0, 1}."""
    if not (0 < m < S):
        raise ValueError("christoffel_word requires 0 < m < S")
    return tuple(
        1 if ((k + 1) * m) // S - (k * m) // S == 1 else 0
        for k in range(S)
    )


def cycle_sum_C(word: Tuple[int, ...]) -> int:
    """Compute exact Collatz cycle numerator C(w) = sum_{j=0}^{m-1} 3^{m-1-j} * 2^{A_j}."""
    ones_pos = [idx for idx, bit in enumerate(word) if bit == 1]
    m = len(ones_pos)
    total = 0
    for j, pos in enumerate(ones_pos):
        total += (3 ** (m - 1 - j)) * (1 << pos)
    return total


def factorise_int(n: int) -> List[Tuple[int, int]]:
    """Factor a positive integer into [(prime, exponent), ...] using pure stdlib."""
    if n < 1:
        raise ValueError("factorise_int expects n >= 1")
    factors: List[Tuple[int, int]] = []
    rem = n
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            exp = 0
            while rem % d == 0:
                rem //= d
                exp += 1
            factors.append((d, exp))
        d = 3 if d == 2 else d + 2
    if rem > 1:
        factors.append((rem, 1))
    return factors


def analyse_sturmian_defect(
    S: int, m: int, max_defect: int = 5, sample_limit: int = 400
) -> Dict[str, object]:
    """Measure how adjacent-swap defect d transforms C(w) mod D from Sturmian to mixed residues."""
    D = (1 << S) - (3 ** m)
    if D <= 0:
        raise ValueError(f"Expected 2^{S} - 3^{m} > 0, got D={D}")

    root = christoffel_word(S, m)
    visited: Set[Tuple[int, ...]] = {root}
    frontier: List[Tuple[int, ...]] = [root]
    rows: List[Dict[str, object]] = []

    for defect in range(max_defect + 1):
        sample = frontier[:sample_limit]
        residues = {cycle_sum_C(w) % D for w in sample}
        div_hits = sum(1 for w in sample if cycle_sum_C(w) % D == 0)
        rows.append(
            {
                "defect": defect,
                "frontier_size": len(frontier),
                "sampled": len(sample),
                "unique_residues": len(residues),
                "unique_frac": round(len(residues) / len(sample), 4) if sample else 0.0,
                "div_hits": div_hits,
            }
        )
        if defect == max_defect:
            break
        next_frontier: List[Tuple[int, ...]] = []
        for w in sample:
            for idx in range(S - 1):
                if w[idx] != w[idx + 1]:
                    nxt_list = list(w)
                    nxt_list[idx], nxt_list[idx + 1] = nxt_list[idx + 1], nxt_list[idx]
                    nxt = tuple(nxt_list)
                    if nxt not in visited:
                        visited.add(nxt)
                        next_frontier.append(nxt)
                        if len(next_frontier) >= sample_limit * 2:
                            break
            if len(next_frontier) >= sample_limit * 2:
                break
        frontier = next_frontier
        if not frontier:
            break

    return {
        "S": S,
        "m": m,
        "D": D,
        "factors": factorise_int(D),
        "max_defect": max_defect,
        "rows": rows,
    }


def _generate_ballot_words(S: int, m: int, max_words: int) -> List[Tuple[int, ...]]:
    """Generate ballot-valid cycle words of length S with m ones (`2^t < 3^{ones(t)}` for `1 <= t < S`)."""
    words: List[Tuple[int, ...]] = []

    def dfs(pos: int, ones_used: int, pow2: int, pow3: int, prefix: List[int]) -> None:
        if len(words) >= max_words:
            return
        if pos == S:
            if ones_used == m:
                words.append(tuple(prefix))
            return
        rem = S - pos
        needed = m - ones_used
        if needed < 0 or needed > rem:
            return
        # Check strict ballot condition on all proper prefixes 1 <= pos + 1 < S.
        if needed > 0 and (pos + 1 == S or pow2 * 2 < pow3 * 3):
            prefix.append(1)
            dfs(pos + 1, ones_used + 1, pow2 * 2, pow3 * 3, prefix)
            prefix.pop()
        if rem - 1 >= needed and (pos + 1 == S or pow2 * 2 < pow3):
            prefix.append(0)
            dfs(pos + 1, ones_used, pow2 * 2, pow3, prefix)
            prefix.pop()

    dfs(0, 0, 1, 1, [])
    return words


def analyse_witt_quotients(S: int, m: int, max_words: int = 5000) -> Dict[str, object]:
    """Analyse p | C(w) hits and Layer-2 Witt quotient coupling across squarefree primes p || D."""
    D = (1 << S) - (3 ** m)
    if D <= 0:
        raise ValueError(f"Expected 2^{S} - 3^{m} > 0, got D={D}")

    facs = factorise_int(D)
    sqf_primes = [p for p, exp in facs if exp == 1]
    words = _generate_ballot_words(S, m, max_words)
    c_vals = [cycle_sum_C(w) for w in words]

    prime_stats: List[Dict[str, object]] = []
    for p in sqf_primes:
        hits = [c for c in c_vals if c % p == 0]
        witt_residues = {(c // p) % p for c in hits}
        prime_stats.append(
            {
                "prime": p,
                "hits": len(hits),
                "expected_uniform": round(len(words) / p, 2),
                "distinct_witt_mod_p": len(witt_residues),
            }
        )

    pair_couplings: List[Dict[str, object]] = []
    for i in range(len(sqf_primes)):
        for j in range(i + 1, len(sqf_primes)):
            p, q = sqf_primes[i], sqf_primes[j]
            pq = p * q
            joint = [c for c in c_vals if c % pq == 0]
            # Layer-2 Witt quotient equality: (c/p) % p == (c/q) % q
            exact_witt_eq = sum(1 for c in joint if (c // p) % p == (c // q) % q)
            pair_couplings.append(
                {
                    "p": p,
                    "q": q,
                    "joint_hits": len(joint),
                    "expected_independent": round(len(words) / pq, 2),
                    "witt_quotient_agreements": exact_witt_eq,
                }
            )

    return {
        "S": S,
        "m": m,
        "D": D,
        "factors": facs,
        "squarefree_primes": sqf_primes,
        "words_scanned": len(words),
        "exact_D_hits": sum(1 for c in c_vals if c % D == 0),
        "prime_stats": prime_stats,
        "pair_couplings": pair_couplings,
    }


def _metric_summary(vals: List[float]) -> Dict[str, float]:
    if not vals:
        return {"count": 0, "min": 0.0, "max": 0.0, "mean": 0.0}
    return {
        "count": len(vals),
        "min": round(min(vals), 4),
        "max": round(max(vals), 4),
        "mean": round(sum(vals) / len(vals), 4),
    }


def _trace_2adic_carry_metrics(
    x0_ext: int, steps: int, mod2k: int, mod_ext: int, k_bits: int, map_sign: int = 1
) -> Dict[str, float]:
    """Trace S shortcut steps modulo 2^K (computed from 2^(K+S) precision) and record carry metrics."""
    mask_k = mod2k - 1
    mask_ext = mod_ext - 1
    cur_ext = x0_ext & mask_ext
    x0_k = cur_ext & mask_k
    odd_chains: List[int] = []
    carry_pop_sum = 0

    for _ in range(steps):
        cur_k = cur_ext & mask_k
        if cur_ext & 1:
            if map_sign > 0:
                odd_chains.append(carry_chain_length(cur_k, map_name="3x+1"))
                carry_pop_sum += popcount(exact_carry(cur_k) & mask_k)
                cur_ext = ((3 * cur_ext + 1) >> 1) & mask_ext
            else:
                odd_chains.append(carry_chain_length(cur_k, map_name="3x-1"))
                c_val = ((cur_k & (cur_k >> 1)) << 1) & mask_k
                carry_pop_sum += popcount(c_val)
                cur_ext = ((3 * cur_ext - 1) >> 1) & mask_ext
        else:
            cur_ext = (cur_ext >> 1) & mask_ext

    mean_chain = sum(odd_chains) / len(odd_chains) if odd_chains else 0.0
    return {
        "low_K_popcount_ratio": popcount(x0_k) / k_bits,
        "mean_carry_chain_2adic": mean_chain,
        "total_carry_popcount": float(carry_pop_sum),
    }


def analyse_seam2b_carry_coupling(
    S: int = 20,
    m: int = 12,
    max_words: int = 5000,
    k_bits: int | None = None,
) -> Dict[str, object]:
    """Probe whether 2-adic carry-chain metrics separate divisible/integer cycles from DE-0168 pseudo-cycles."""
    D = (1 << S) - (3 ** m)
    if D <= 0:
        raise ValueError(f"Expected 2^{S} - 3^{m} > 0, got D={D}")

    K = k_bits if k_bits is not None else 2 * S
    mod2k = 1 << K
    mod_ext = 1 << (K + S)
    inv_d_ext = pow(D, -1, mod_ext)
    facs = factorise_int(D)
    sqf_primes = [p for p, exp in facs if exp == 1]

    words = _generate_ballot_words(S, m, max_words)
    div_metrics: List[Dict[str, float]] = []
    cop_metrics: List[Dict[str, float]] = []
    exact_d_hits = 0
    div_carry_mod_p: Dict[int, Dict[int, int]] = {p: {} for p in sqf_primes}
    cop_carry_mod_p: Dict[int, Dict[int, int]] = {p: {} for p in sqf_primes}

    for w in words:
        c_val = cycle_sum_C(w)
        g = math.gcd(c_val, D)
        if c_val % D == 0:
            exact_d_hits += 1
        x0_ext = (c_val * inv_d_ext) % mod_ext
        met = _trace_2adic_carry_metrics(x0_ext, S, mod2k, mod_ext, K, map_sign=1)
        tcp_int = int(met["total_carry_popcount"])
        bucket = div_carry_mod_p if g > 1 else cop_carry_mod_p
        for p in sqf_primes:
            if p <= 97:
                rem = tcp_int % p
                bucket[p][rem] = bucket[p].get(rem, 0) + 1
        if g > 1:
            div_metrics.append(met)
        else:
            cop_metrics.append(met)

    def _group_stats(items: List[Dict[str, float]]) -> Dict[str, object]:
        return {
            "low_K_popcount_ratio": _metric_summary([it["low_K_popcount_ratio"] for it in items]),
            "mean_carry_chain_2adic": _metric_summary([it["mean_carry_chain_2adic"] for it in items]),
            "total_carry_popcount": _metric_summary([it["total_carry_popcount"] for it in items]),
        }

    overlap: Dict[str, float] = {}
    for key in ("low_K_popcount_ratio", "mean_carry_chain_2adic", "total_carry_popcount"):
        if div_metrics and cop_metrics:
            c_min = min(it[key] for it in cop_metrics)
            c_max = max(it[key] for it in cop_metrics)
            in_range = sum(1 for it in div_metrics if c_min <= it[key] <= c_max)
            overlap[key] = round(in_range / len(div_metrics), 4)
        else:
            overlap[key] = 0.0

    # Genuine integer 3x-1 reference cycles (5->7->10->5, 17->25->...->17)
    ref_3m1 = []
    for seed, cyc_s in ((5, 3), (17, 11)):
        m_ref = _trace_2adic_carry_metrics(seed, cyc_s, mod2k, mod_ext, K, map_sign=-1)
        ref_3m1.append(
            {
                "seed": seed,
                "S": cyc_s,
                "low_K_popcount_ratio": round(m_ref["low_K_popcount_ratio"], 4),
                "mean_carry_chain_2adic": round(m_ref["mean_carry_chain_2adic"], 4),
                "total_carry_popcount": int(m_ref["total_carry_popcount"]),
            }
        )

    prime_carry_mod_coverage = [
        {
            "prime": p,
            "div_residues_hit": len(div_carry_mod_p[p]),
            "cop_residues_hit": len(cop_carry_mod_p[p]),
        }
        for p in sqf_primes
        if p <= 97
    ]

    return {
        "S": S,
        "m": m,
        "K": K,
        "D": D,
        "factors": facs,
        "words_scanned": len(words),
        "divisible_count": len(div_metrics),
        "coprime_count": len(cop_metrics),
        "exact_D_hits": exact_d_hits,
        "divisible_stats": _group_stats(div_metrics),
        "coprime_stats": _group_stats(cop_metrics),
        "div_inside_cop_range_frac": overlap,
        "integer_3x_minus_1_cycles": ref_3m1,
        "prime_carry_mod_coverage": prime_carry_mod_coverage,
    }
