"""Layer 4: Sturmian defect transition (d=0,1 vs d>=2) and modulo-p^2 Witt quotients."""

from __future__ import annotations

from typing import Dict, List, Set, Tuple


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
