"""Layer 4: Loop-free OOP Sturmian defect transition and modulo-p^2 Witt quotient analyser."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import combinations, islice
import math
from typing import Dict, List, Optional, Sequence, Set, Tuple

from .core import carry_chain_length, exact_carry, fast_prime_factors, popcount


def christoffel_word(S: int, m: int) -> Tuple[int, ...]:
    """Construct the canonical length-`S`, weight-`m` lower Christoffel word over `{0, 1}`."""
    if not (0 < m < S):
        raise ValueError("christoffel_word requires 0 < m < S")
    return tuple(
        map(lambda k: 1 if ((k + 1) * m) // S - (k * m) // S == 1 else 0, range(S))
    )


def cycle_sum_C(word: Tuple[int, ...]) -> int:
    """Compute exact Collatz cycle numerator `C(w) = sum_{j=0}^{m-1} 3^{m-1-j} * 2^{A_j}`."""
    ones_pos = tuple(filter(lambda idx: word[idx] == 1, range(len(word))))
    m_val = len(ones_pos)
    return sum(map(lambda item: (3 ** (m_val - 1 - item[0])) * (1 << item[1]), enumerate(ones_pos)))


def factorise_int(n: int) -> List[Tuple[int, int]]:
    """Factor a positive integer into `[(prime, exponent), ...]` via shared `core.fast_prime_factors`."""
    if n < 1:
        raise ValueError("factorise_int expects n >= 1")
    return fast_prime_factors(n)


def generate_ballot_words(S: int, m: int, max_words: int) -> List[Tuple[int, ...]]:
    """Generate up to `max_words` ballot-valid cycle words of length `S` with `m` ones loop-free."""
    if max_words <= 0 or m < 0 or m > S:
        return []

    def _expand_pos(
        states: Tuple[Tuple[Tuple[int, ...], int, int, int], ...],
        pos: int,
    ) -> Tuple[Tuple[Tuple[int, ...], int, int, int], ...]:
        if not states:
            return ()
        rem = S - pos

        def _children(st: Tuple[Tuple[int, ...], int, int, int]) -> Tuple[Tuple[Tuple[int, ...], int, int, int], ...]:
            pref, ones_used, p2, p3 = st
            needed = m - ones_used
            if needed < 0 or needed > rem:
                return ()
            out: Tuple[Tuple[Tuple[int, ...], int, int, int], ...] = ()
            if needed > 0 and (pos + 1 == S or p2 * 2 < p3 * 3):
                out = out + ((pref + (1,), ones_used + 1, p2 * 2, p3 * 3),)
            if rem - 1 >= needed and (pos + 1 == S or p2 * 2 < p3):
                out = out + ((pref + (0,), ones_used, p2 * 2, p3),)
            return out

        def _accum_cap(acc: Tuple[Tuple[Tuple[int, ...], int, int, int], ...], st: Tuple[Tuple[int, ...], int, int, int]):
            if len(acc) >= max_words:
                return acc
            kids = _children(st)
            room = max_words - len(acc)
            return acc + kids[:room]

        return reduce(_accum_cap, states, ())

    final_states = reduce(_expand_pos, range(S), (((), 0, 1, 1),))
    return list(map(lambda st: st[0], filter(lambda st: st[1] == m, final_states)))


def metric_summary(vals: Sequence[float]) -> Dict[str, float]:
    """Return count/min/max/mean rounded summary for a sequence of floats."""
    if not vals:
        return {"count": 0, "min": 0.0, "max": 0.0, "mean": 0.0}
    return {
        "count": len(vals),
        "min": round(min(vals), 4),
        "max": round(max(vals), 4),
        "mean": round(sum(vals) / len(vals), 4),
    }


def _swap_neighbours(word: Tuple[int, ...], word_len: int) -> Tuple[Tuple[int, ...], ...]:
    """Return all distinct words reachable by one adjacent `01 <-> 10` swap."""
    valid_idxs = filter(lambda idx: word[idx] != word[idx + 1], range(word_len - 1))
    return tuple(
        map(
            lambda idx: word[:idx] + (word[idx + 1], word[idx]) + word[idx + 2 :],
            valid_idxs,
        )
    )


def _trace_2adic_carry_metrics(
    x0_ext: int,
    steps: int,
    mod2k: int,
    mod_ext: int,
    k_bits: int,
    map_sign: int = 1,
) -> Dict[str, float]:
    """Trace `steps` shortcut steps mod `2^K` loop-free and record carry metrics."""
    mask_k = mod2k - 1
    mask_ext = mod_ext - 1
    x0_k = x0_ext & mask_k

    def _adv(acc: Tuple[int, int, int, int], _t: int) -> Tuple[int, int, int, int]:
        cur_ext, chain_sum, odd_cnt, carry_pop = acc
        if (cur_ext & 1) == 0:
            return (cur_ext >> 1) & mask_ext, chain_sum, odd_cnt, carry_pop
        cur_k = cur_ext & mask_k
        if map_sign > 0:
            c_len = carry_chain_length(cur_k, map_name="3x+1")
            c_pop = popcount(exact_carry(cur_k) & mask_k)
            nxt = ((3 * cur_ext + 1) >> 1) & mask_ext
        else:
            c_len = carry_chain_length(cur_k, map_name="3x-1")
            c_pop = popcount(((cur_k & (cur_k >> 1)) << 1) & mask_k)
            nxt = ((3 * cur_ext - 1) >> 1) & mask_ext
        return nxt, chain_sum + c_len, odd_cnt + 1, carry_pop + c_pop

    _, chain_sum, odd_cnt, carry_pop = reduce(_adv, range(steps), (x0_ext & mask_ext, 0, 0, 0))
    mean_chain = (chain_sum / odd_cnt) if odd_cnt > 0 else 0.0
    return {
        "low_K_popcount_ratio": popcount(x0_k) / k_bits,
        "mean_carry_chain_2adic": mean_chain,
        "total_carry_popcount": float(carry_pop),
    }


@dataclass(frozen=True)
class ChristoffelReciprocityAnalyzer:
    """Immutable OOP Layer 4 Sturmian defect, Witt quotient, and Seam2B carry analyser."""

    S: int = 20
    m: int = 12

    def _denominator(self) -> int:
        d_val = (1 << self.S) - (3 ** self.m)
        if d_val <= 0:
            raise ValueError(f"Expected 2^{self.S} - 3^{self.m} > 0, got D={d_val}")
        return d_val

    def analyse_sturmian_defect(self, max_defect: int = 5, sample_limit: int = 400) -> Dict[str, object]:
        """Measure how adjacent-swap defect `d` transforms `C(w) mod D` from Sturmian to mixed residues."""
        d_val = self._denominator()
        root = christoffel_word(self.S, self.m)
        cap = sample_limit * 2

        def _expand_layer(
            state: Tuple[Set[Tuple[int, ...]], Tuple[Tuple[int, ...], ...], Tuple[Dict[str, object], ...]],
            defect: int,
        ):
            visited, frontier, rows = state
            if not frontier:
                return state
            sample = frontier[:sample_limit]
            residues = frozenset(map(lambda w: cycle_sum_C(w) % d_val, sample))
            div_hits = sum(map(lambda w: 1 if cycle_sum_C(w) % d_val == 0 else 0, sample))
            row: Dict[str, object] = {
                "defect": defect,
                "frontier_size": len(frontier),
                "sampled": len(sample),
                "unique_residues": len(residues),
                "unique_frac": round(len(residues) / len(sample), 4) if sample else 0.0,
                "div_hits": div_hits,
            }
            if defect == max_defect:
                return visited, (), rows + (row,)

            def _absorb(nxt_acc: List[Tuple[int, ...]], w: Tuple[int, ...]) -> List[Tuple[int, ...]]:
                if len(nxt_acc) >= cap:
                    return nxt_acc
                kids = _swap_neighbours(w, self.S)
                fresh = tuple(filter(lambda nw: nw not in visited, kids))
                take = fresh[: cap - len(nxt_acc)]
                visited.update(take)
                nxt_acc.extend(take)
                return nxt_acc

            next_frontier = tuple(reduce(_absorb, sample, []))
            return visited, next_frontier, rows + (row,)

        _, _, rows = reduce(_expand_layer, range(max_defect + 1), ({root}, (root,), ()))
        return {
            "S": self.S,
            "m": self.m,
            "D": d_val,
            "factors": factorise_int(d_val),
            "max_defect": max_defect,
            "rows": list(rows),
        }

    def analyse_witt_quotients(self, max_words: int = 5000) -> Dict[str, object]:
        """Analyse `p | C(w)` hits and Layer-2 Witt quotient coupling across squarefree `p || D`."""
        d_val = self._denominator()
        facs = factorise_int(d_val)
        sqf_primes = list(map(lambda item: item[0], filter(lambda item: item[1] == 1, facs)))
        words = generate_ballot_words(self.S, self.m, max_words)
        c_vals = tuple(map(cycle_sum_C, words))
        n_words = len(words)

        def _prime_stat(p: int) -> Dict[str, object]:
            hits = tuple(filter(lambda c: c % p == 0, c_vals))
            witt_res = frozenset(map(lambda c: (c // p) % p, hits))
            return {
                "prime": p,
                "hits": len(hits),
                "expected_uniform": round(n_words / p, 2),
                "distinct_witt_mod_p": len(witt_res),
            }

        def _pair_stat(pair: Tuple[int, int]) -> Dict[str, object]:
            p, q = pair
            pq = p * q
            joint = tuple(filter(lambda c: c % pq == 0, c_vals))
            eq_cnt = sum(map(lambda c: 1 if (c // p) % p == (c // q) % q else 0, joint))
            return {
                "p": p,
                "q": q,
                "joint_hits": len(joint),
                "expected_independent": round(n_words / pq, 2),
                "witt_quotient_agreements": eq_cnt,
            }

        return {
            "S": self.S,
            "m": self.m,
            "D": d_val,
            "factors": facs,
            "squarefree_primes": sqf_primes,
            "words_scanned": n_words,
            "exact_D_hits": sum(map(lambda c: 1 if c % d_val == 0 else 0, c_vals)),
            "prime_stats": list(map(_prime_stat, sqf_primes)),
            "pair_couplings": list(map(_pair_stat, combinations(sqf_primes, 2))),
        }

    def analyse_seam2b_carry_coupling(
        self,
        max_words: int = 5000,
        k_bits: Optional[int] = None,
    ) -> Dict[str, object]:
        """Probe whether 2-adic carry-chain metrics separate divisible cycles from pseudo-cycles."""
        d_val = self._denominator()
        k_val = k_bits if k_bits is not None else 2 * self.S
        mod2k = 1 << k_val
        mod_ext = 1 << (k_val + self.S)
        inv_d_ext = pow(d_val, -1, mod_ext)
        facs = factorise_int(d_val)
        sqf_primes = list(map(lambda item: item[0], filter(lambda item: item[1] == 1, facs)))
        small_primes = tuple(filter(lambda p: p <= 97, sqf_primes))
        words = generate_ballot_words(self.S, self.m, max_words)

        def _eval_word(w: Tuple[int, ...]) -> Tuple[bool, bool, Dict[str, float]]:
            c_val = cycle_sum_C(w)
            is_div = math.gcd(c_val, d_val) > 1
            is_exact = (c_val % d_val) == 0
            x0_ext = (c_val * inv_d_ext) % mod_ext
            met = _trace_2adic_carry_metrics(x0_ext, self.S, mod2k, mod_ext, k_val, map_sign=1)
            return is_div, is_exact, met

        records = tuple(map(_eval_word, words))
        div_metrics = tuple(map(lambda r: r[2], filter(lambda r: r[0], records)))
        cop_metrics = tuple(map(lambda r: r[2], filter(lambda r: not r[0], records)))
        exact_d_hits = sum(map(lambda r: 1 if r[1] else 0, records))

        def _group_stats(items: Sequence[Dict[str, float]]) -> Dict[str, object]:
            return {
                "low_K_popcount_ratio": metric_summary(tuple(map(lambda it: it["low_K_popcount_ratio"], items))),
                "mean_carry_chain_2adic": metric_summary(tuple(map(lambda it: it["mean_carry_chain_2adic"], items))),
                "total_carry_popcount": metric_summary(tuple(map(lambda it: it["total_carry_popcount"], items))),
            }

        def _overlap_for(key: str) -> Tuple[str, float]:
            if not div_metrics or not cop_metrics:
                return key, 0.0
            c_vals_k = tuple(map(lambda it: it[key], cop_metrics))
            c_min, c_max = min(c_vals_k), max(c_vals_k)
            in_range = sum(map(lambda it: 1 if c_min <= it[key] <= c_max else 0, div_metrics))
            return key, round(in_range / len(div_metrics), 4)

        overlap = dict(map(_overlap_for, ("low_K_popcount_ratio", "mean_carry_chain_2adic", "total_carry_popcount")))

        def _ref_row(spec: Tuple[int, int]) -> Dict[str, object]:
            seed, cyc_s = spec
            m_ref = _trace_2adic_carry_metrics(seed, cyc_s, mod2k, mod_ext, k_val, map_sign=-1)
            return {
                "seed": seed,
                "S": cyc_s,
                "low_K_popcount_ratio": round(m_ref["low_K_popcount_ratio"], 4),
                "mean_carry_chain_2adic": round(m_ref["mean_carry_chain_2adic"], 4),
                "total_carry_popcount": int(m_ref["total_carry_popcount"]),
            }

        ref_3m1 = list(map(_ref_row, ((5, 3), (17, 11))))

        def _prime_cov(p: int) -> Dict[str, int]:
            div_res = frozenset(map(lambda it: int(it["total_carry_popcount"]) % p, div_metrics))
            cop_res = frozenset(map(lambda it: int(it["total_carry_popcount"]) % p, cop_metrics))
            return {
                "prime": p,
                "div_residues_hit": len(div_res),
                "cop_residues_hit": len(cop_res),
            }

        return {
            "S": self.S,
            "m": self.m,
            "K": k_val,
            "D": d_val,
            "factors": facs,
            "words_scanned": len(words),
            "divisible_count": len(div_metrics),
            "coprime_count": len(cop_metrics),
            "exact_D_hits": exact_d_hits,
            "divisible_stats": _group_stats(div_metrics),
            "coprime_stats": _group_stats(cop_metrics),
            "div_inside_cop_range_frac": overlap,
            "integer_3x_minus_1_cycles": ref_3m1,
            "prime_carry_mod_coverage": list(map(_prime_cov, small_primes)),
        }


def analyse_sturmian_defect(
    S: int, m: int, max_defect: int = 5, sample_limit: int = 400
) -> Dict[str, object]:
    """Measure how adjacent-swap defect `d` transforms `C(w) mod D`."""
    return ChristoffelReciprocityAnalyzer(S=S, m=m).analyse_sturmian_defect(
        max_defect=max_defect,
        sample_limit=sample_limit,
    )


def analyse_witt_quotients(S: int, m: int, max_words: int = 5000) -> Dict[str, object]:
    """Analyse `p | C(w)` hits and Layer-2 Witt quotient coupling across squarefree `p || D`."""
    return ChristoffelReciprocityAnalyzer(S=S, m=m).analyse_witt_quotients(max_words=max_words)


def analyse_seam2b_carry_coupling(
    S: int = 20,
    m: int = 12,
    max_words: int = 5000,
    k_bits: int | None = None,
) -> Dict[str, object]:
    """Probe whether 2-adic carry-chain metrics separate divisible cycles from pseudo-cycles."""
    return ChristoffelReciprocityAnalyzer(S=S, m=m).analyse_seam2b_carry_coupling(
        max_words=max_words,
        k_bits=k_bits,
    )


# APAF Bioinformatics | reciprocity.py | Approved | 2026-12-19
