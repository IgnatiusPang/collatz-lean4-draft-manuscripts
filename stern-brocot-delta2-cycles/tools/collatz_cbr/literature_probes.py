"""Phase-0 probes testing the Top 5 Wall 1 and Wall 2 literature takeaways."""

from __future__ import annotations

import cmath
import math
import random
from typing import Dict, List, Sequence, Tuple

from .core import (
    VALID_MAPS,
    ballot_cone_depth,
    carry_chain_length,
    foil_shortcut_step,
    foil_truncated_carry_step,
    popcount,
)
from .reciprocity import _generate_ballot_words, cycle_sum_C, factorise_int
from .walsh import fwht


def _circular_block_count(word: Tuple[int, ...]) -> int:
    """Count circular 0->1 transitions (number of maximal 1-runs on the cycle)."""
    s = len(word)
    if s == 0:
        return 0
    return sum(1 for i in range(s) if word[i] == 0 and word[(i + 1) % s] == 1)


def _is_probable_prime(n: int) -> bool:
    """Deterministic Miller-Rabin primality test for n < 3.317e24."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        if a >= n:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _pollard_rho(n: int, rng: random.Random) -> int:
    """Find a non-trivial divisor of an odd composite integer n."""
    if n % 2 == 0:
        return 2
    while True:
        c = rng.randrange(1, n)
        y = rng.randrange(2, n)
        x = y
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d


def fast_prime_factors(n: int) -> List[Tuple[int, int]]:
    """Factor n >= 1 cleanly in pure Python using trial division + Miller-Rabin + Pollard rho."""
    if n < 1:
        raise ValueError("fast_prime_factors expects n >= 1")
    counts: Dict[int, int] = {}
    rem = n
    d = 2
    while d <= 1000 and d * d <= rem:
        if rem % d == 0:
            exp = 0
            while rem % d == 0:
                rem //= d
                exp += 1
            counts[d] = counts.get(d, 0) + exp
        d = 3 if d == 2 else d + 2

    rng = random.Random(20261217)
    stack = [rem] if rem > 1 else []
    while stack:
        cur = stack.pop()
        if cur <= 1:
            continue
        if cur < 1_000_000:
            for fac, exp in factorise_int(cur):
                counts[fac] = counts.get(fac, 0) + exp
            continue
        if _is_probable_prime(cur):
            counts[cur] = counts.get(cur, 0) + 1
            continue
        div = _pollard_rho(cur, rng)
        stack.append(div)
        stack.append(cur // div)
    return sorted(counts.items())


def _radical(n: int) -> int:
    rad = 1
    for p, _ in fast_prime_factors(n):
        rad *= p
    return rad


def _fft_complex(vec: Sequence[complex]) -> List[complex]:
    """Iterative radix-2 Cooley-Tukey FFT for len(vec) = 2^k in pure Python."""
    n = len(vec)
    if n == 0 or (n & (n - 1)) != 0:
        raise ValueError("FFT requires power-of-2 length")
    a = list(vec)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]

    length = 2
    while length <= n:
        half = length >> 1
        ang = -2.0 * math.pi / length
        wlen = cmath.exp(1j * ang)
        for i in range(0, n, length):
            w = 1.0 + 0.0j
            for k in range(half):
                u = a[i + k]
                v = a[i + k + half] * w
                a[i + k] = u + v
                a[i + k + half] = u - v
                w *= wlen
        length <<= 1
    return a


def _gowers_u2_from_real(vals: Sequence[float]) -> float:
    """Compute exact cyclic Z/NZ Gowers U^2 norm ((sum_xi |f_hat(xi)|^4))^{1/4}."""
    n = len(vals)
    spec = _fft_complex([complex(v, 0.0) for v in vals])
    total = sum((abs(c) / n) ** 4 for c in spec)
    return total ** 0.25


def _gowers_u3_from_real(vals: Sequence[float]) -> float:
    """Compute exact cyclic Z/NZ Gowers U^3 norm ((1/N sum_h ||Delta_h f||_{U^2}^4))^{1/8}."""
    n = len(vals)
    acc = 0.0
    for h in range(n):
        shifted = [vals[i] * vals[(i + h) % n] for i in range(n)]
        spec = _fft_complex([complex(v, 0.0) for v in shifted])
        acc += sum((abs(c) / n) ** 4 for c in spec)
    return (acc / n) ** 0.125


def _holte_iid_carry_matrix_base2(n_summands: int = 2) -> List[List[float]]:
    """Return Holte's base-2 i.i.d. carry Markov transition matrix for n_summands=2 (eigenvalues 1, 1/2)."""
    if n_summands != 2:
        raise ValueError("Only n_summands=2 implemented for direct Collatz comparison")
    # Sum of 2 uniform bits + carry_in in {0, 1} yields carry_out in {0, 1}:
    # carry_in=0 -> (00,01,10->0; 11->1) => (3/4, 1/4); carry_in=1 -> (00->0; 01,10,11->1) => (1/4, 3/4)
    return [[0.75, 0.25], [0.25, 0.75]]


def _local_rule_summary(r: int, map_name: str = "3x+1") -> Dict[str, object]:
    """Extract interior (k >= r + 1) local rule dependence and MSB bit-gain for T_r."""
    # Probe bit k = r + 3 on an odd integer x = 1 | (window << 2) | (1 << (r + 6)).
    # Interior window covers bits [k - r, k + 1], which has width w_bits = r + 2.
    w_bits = r + 2
    n_cfg = 1 << w_bits
    truth: List[int] = []
    for idx in range(n_cfg):
        x = 1 | (idx << 2) | (1 << (r + 6))
        y = foil_truncated_carry_step(x, r, map_name=map_name)
        truth.append((y >> (r + 2)) & 1)

    # Compute Hamming weight and max single-step bit_gain across 8-bit odd integers.
    gain_counts: Dict[int, int] = {}
    for x in range(129, 256, 2):
        y = foil_truncated_carry_step(x, r, map_name=map_name)
        g = y.bit_length() - x.bit_length()
        gain_counts[g] = gain_counts.get(g, 0) + 1

    return {
        "r": r,
        "window_bits": w_bits,
        "truth_weight": sum(truth),
        "truth_total": n_cfg,
        "truth_density": round(sum(truth) / n_cfg, 4),
        "room0_8bit_gain_dist": dict(sorted(gain_counts.items())),
    }


def _scan_tr_odd_range(
    r: int, hi_pow2: int, max_steps: int = 2500, map_name: str = "3x+1"
) -> Dict[str, object]:
    """Exact memoised orbit-fate scan of T_r over all odd integers in [1, 2^hi_pow2 - 1]."""
    limit = 1 << hi_pow2
    state: Dict[int, int] = {0: 0, 1: 0}
    seen_cycles: Dict[int, Tuple[int, ...]] = {}
    max_bit_gain = 0
    extinct_cnt = 0
    cycle_cnt = 0
    grow_cnt = 0

    for x0 in range(1, limit, 2):
        st0 = state.get(x0)
        if st0 is not None:
            if st0 == 0:
                extinct_cnt += 1
            elif st0 > 0:
                cycle_cnt += 1
            else:
                grow_cnt += 1
            continue

        cur = x0
        path: List[int] = []
        pos_map: Dict[int, int] = {}
        resolved = -2
        for _ in range(max_steps):
            known = state.get(cur)
            if known is not None:
                resolved = known
                break
            if cur in pos_map:
                c_start = pos_map[cur]
                cyc = tuple(path[c_start:])
                min_c = min(cyc)
                if min_c <= 1:
                    resolved = 0
                else:
                    resolved = min_c
                    if min_c not in seen_cycles:
                        seen_cycles[min_c] = cyc
                for node in path[:c_start]:
                    state[node] = resolved
                for node in cyc:
                    state[node] = resolved
                path = []
                break
            pos_map[cur] = len(path)
            path.append(cur)
            nxt = foil_truncated_carry_step(cur, r, map_name=map_name)
            gain = cur.bit_length()
            if nxt.bit_length() - gain > max_bit_gain:
                max_bit_gain = nxt.bit_length() - gain
            cur = nxt

        if resolved == -2:
            resolved = -1
        for node in path:
            state[node] = resolved

        if resolved == 0:
            extinct_cnt += 1
        elif resolved > 0:
            cycle_cnt += 1
        else:
            grow_cnt += 1

    # Check targeted high-carry adversarial bitstrings (24-bit).
    adv_seeds = [
        (1 << 20) - 1,
        (1 << 24) - 1,
        int("101" * 8, 2) | 1,
        int("110" * 8, 2) | 1,
        (1 << 22) + (1 << 11) - 1,
    ]
    adv_unresolved = 0
    adv_cycles: List[int] = []
    for seed in adv_seeds:
        cur = seed
        visited: Dict[int, int] = {}
        for step in range(4000):
            if cur <= 1:
                break
            if cur in visited:
                cyc_start = visited[cur]
                cyc_vals = [v for v, idx in visited.items() if idx >= cyc_start]
                adv_cycles.append(min(cyc_vals))
                break
            visited[cur] = step
            cur = foil_truncated_carry_step(cur, r, map_name=map_name)
        else:
            adv_unresolved += 1

    return {
        "r": r,
        "limit_bits": hi_pow2,
        "odd_tested": limit // 2,
        "extinct": extinct_cnt,
        "in_nontrivial_cycles": cycle_cnt,
        "unresolved_growing": grow_cnt,
        "distinct_cycles": [
            {"min": k, "len": len(v), "sample": list(v[:8])}
            for k, v in sorted(seen_cycles.items())
        ],
        "max_1step_bit_gain": max_bit_gain,
        "adversarial_24bit_cycles": adv_cycles,
        "adversarial_24bit_unresolved": adv_unresolved,
    }


def _step_shift_transfer_gap(r: int, mod_bits: int = 8, map_name: str = "3x+1") -> Dict[str, object]:
    """Measure Perron-Frobenius / cyclic collapse of T_r on odd residues mod 2^mod_bits (Kari-Kopra trace)."""
    n_odd = 1 << (mod_bits - 1)
    mod_val = 1 << mod_bits
    mask = mod_val - 1

    # Map odd residue index i -> T_r(2i+1) stripped of factors of 2 (mod 2^mod_bits), mirroring Syracuse!
    next_odd = [0] * n_odd
    odd_steps = [0] * n_odd
    for idx in range(n_odd):
        x = 2 * idx + 1
        y = foil_truncated_carry_step(x, r, map_name=map_name) & mask
        if y == 0:
            next_odd[idx] = 0
            odd_steps[idx] = mod_bits
        else:
            v = 1
            while (y & 1) == 0:
                y >>= 1
                v += 1
            next_odd[idx] = (y - 1) >> 1
            odd_steps[idx] = v

    # Count cycles on ZMod(2^mod_bits)^odd and mean 2-adic valuation drop
    vis = [0] * n_odd
    cyc_lens: List[int] = []
    for start in range(n_odd):
        if vis[start] != 0:
            continue
        cur = start
        path: List[int] = []
        pos: Dict[int, int] = {}
        while vis[cur] == 0 and cur not in pos:
            pos[cur] = len(path)
            path.append(cur)
            cur = next_odd[cur]
        if cur in pos:
            cyc_lens.append(len(path) - pos[cur])
        for node in path:
            vis[node] = 1

    # Also track carry-bit correlation across adjacent outputs: P(carry_bit_out == 1)
    mean_v2 = sum(odd_steps) / n_odd
    return {
        "r": r,
        "mod_bits": mod_bits,
        "n_odd": n_odd,
        "modular_cycle_count": len(cyc_lens),
        "modular_cycle_lengths": sorted(cyc_lens),
        "mean_2adic_shift": round(mean_v2, 4),
    }


def probe_carry_transfer_and_odd_r(
    t3_bits: int = 18,
    t5_bits: int = 16,
    max_r: int = 5,
) -> Dict[str, object]:
    """Probe 1 (diaconis-fulman2009 + kari-kopra2017 + holte1997): T_r transfer & odd/even phase transition."""
    if t3_bits < 6 or t3_bits > 19 or t5_bits < 6 or t5_bits > 17:
        raise ValueError("Keep t3_bits in [6, 19] and t5_bits in [6, 17] for fast verification")

    holte = _holte_iid_carry_matrix_base2(2)
    rules_3p1 = [_local_rule_summary(r, map_name="3x+1") for r in range(1, max_r + 1)]
    rules_3m1 = [_local_rule_summary(r, map_name="3x-1") for r in range(1, max_r + 1)]

    mod_traces: Dict[str, List[Dict[str, object]]] = {}
    for m_name in VALID_MAPS:
        mod_traces[m_name] = [
            _step_shift_transfer_gap(r, mod_bits=8, map_name=m_name)
            for r in range(0, max_r + 1)
        ]

    # Exact high-bit scans of odd carry depths T_3 (up to 2^t3_bits) and T_5 (up to 2^t5_bits), plus T_2/T_4.
    t2_scan = _scan_tr_odd_range(2, min(t3_bits, 14), map_name="3x+1")
    t3_scan = _scan_tr_odd_range(3, t3_bits, map_name="3x+1")
    t4_scan = _scan_tr_odd_range(4, min(t3_bits, 14), map_name="3x+1")
    t5_scan = _scan_tr_odd_range(5, t5_bits, map_name="3x+1")

    # Trace exactly why T_2 cycle [7, 11, 9, 14] and T_4 cycle [47, ...] break under T_3 / T_5
    t2_cycle_trace = [
        {
            "x": x,
            "T2": foil_truncated_carry_step(x, 2, "3x+1"),
            "T3": foil_truncated_carry_step(x, 3, "3x+1"),
            "T4": foil_truncated_carry_step(x, 4, "3x+1"),
            "Tinf": foil_shortcut_step(x, "3x+1"),
            "carry_len": carry_chain_length(x, "3x+1"),
        }
        for x in (7, 11, 9, 14, 43, 57, 86, 47, 71, 107)
    ]

    return {
        "holte_iid_n2_matrix": holte,
        "rules_3x_plus_1": rules_3p1,
        "rules_3x_minus_1": rules_3m1,
        "mod8_trace_by_map": mod_traces,
        "scans": {
            "T2": t2_scan,
            "T3": t3_scan,
            "T4": t4_scan,
            "T5": t5_scan,
        },
        "spurious_cycle_shatter_trace": t2_cycle_trace,
    }


def probe_gowers_uniformity(
    bits: int = 9,
    steps: int = 9,
    max_r: int = 4,
    compute_u3: bool = True,
) -> Dict[str, object]:
    """Probe 2 (byszewski-konieczny-mullner2023 + konieczny2019): Exact Gowers U^2 and U^3 on Room 0."""
    if bits < 4 or bits > 11:
        raise ValueError("bits should be in [4, 11] for exact O(N^2 log N) Gowers U^3 computation")
    n_odd = 1 << (bits - 1)
    lo = (1 << bits) + 1
    odd_inputs = [lo + 2 * idx for idx in range(n_odd)]
    levels: List[int | None] = list(range(0, max_r + 1)) + [None]

    by_map: Dict[str, List[Dict[str, object]]] = {}
    for map_name in VALID_MAPS:
        rows: List[Dict[str, object]] = []
        # Carry-chain parity indicator (independent of r, depends on map_name)
        carry_par = [
            1.0 if carry_chain_length(x0, map_name=map_name) % 2 == 0 else -1.0
            for x0 in odd_inputs
        ]
        mean_cp = sum(carry_par) / n_odd
        c_carry = [v - mean_cp for v in carry_par]
        u2_carry = _gowers_u2_from_real(c_carry)
        u3_carry = _gowers_u3_from_real(c_carry) if compute_u3 else None

        for r in levels:
            cone_ind = [
                1.0 if ballot_cone_depth(x0, max_steps=steps, r=r, map_name=map_name) >= steps else 0.0
                for x0 in odd_inputs
            ]
            surv_frac = sum(cone_ind) / n_odd
            # Centred +-1 signed survival function f_c in {-mean, 1-mean} * 2 - Wait: use signed +-1 centred
            signed_cone = [2.0 * v - 1.0 for v in cone_ind]
            mean_sc = sum(signed_cone) / n_odd
            centred_sc = [v - mean_sc for v in signed_cone]

            walsh_c = [val / n_odd for val in fwht(cone_ind)]
            walsh_l1 = sum(abs(c) for c in walsh_c)
            walsh_u2 = sum(c * c * c * c for c in walsh_c) ** 0.25

            u2_cone = _gowers_u2_from_real(centred_sc)
            u3_cone = _gowers_u3_from_real(centred_sc) if compute_u3 else None

            rows.append(
                {
                    "r": "inf" if r is None else str(r),
                    "surv_frac": round(surv_frac, 4),
                    "walsh_L1": round(walsh_l1, 4),
                    "walsh_U2": round(walsh_u2, 4),
                    "cyclic_U2_centred_cone": round(u2_cone, 4),
                    "cyclic_U3_centred_cone": round(u3_cone, 4) if u3_cone is not None else None,
                    "cyclic_U2_carry_parity": round(u2_carry, 4),
                    "cyclic_U3_carry_parity": round(u3_carry, 4) if u3_carry is not None else None,
                }
            )
        by_map[map_name] = rows

    # Compare 3x+1 vs 3x-1 separation at r=inf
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


def probe_seam2b_block_arity(
    cases: Sequence[Tuple[int, int]] = ((18, 11), (20, 12), (21, 13), (23, 14)),
    max_words: int = 5000,
) -> Dict[str, object]:
    """Probe 3 (levin2019 + corvaja-zannier2005): Seam2B divisibility stratified by circular block arity."""
    results: List[Dict[str, object]] = []
    for S, m in cases:
        D = (1 << S) - (3 ** m)
        if D <= 0:
            raise ValueError(f"Expected 2^{S} - 3^{m} > 0, got D={D}")
        words = _generate_ballot_words(S, m, max_words)
        log_d = math.log(D)
        by_k: Dict[int, Dict[str, object]] = {}

        for w in words:
            k_blk = _circular_block_count(w)
            c_val = cycle_sum_C(w)
            g = math.gcd(c_val, D)
            bucket = by_k.setdefault(
                k_blk,
                {"k_blocks": k_blk, "words": 0, "gcd_gt_1": 0, "exact_D_hits": 0, "sum_log_gcd_frac": 0.0, "max_gcd": 1},
            )
            bucket["words"] = int(bucket["words"]) + 1
            if g > 1:
                bucket["gcd_gt_1"] = int(bucket["gcd_gt_1"]) + 1
                bucket["sum_log_gcd_frac"] = float(bucket["sum_log_gcd_frac"]) + math.log(g) / log_d
                if g > int(bucket["max_gcd"]):
                    bucket["max_gcd"] = g
            if c_val % D == 0:
                bucket["exact_D_hits"] = int(bucket["exact_D_hits"]) + 1

        strata = []
        for k_blk in sorted(by_k):
            b = by_k[k_blk]
            cnt = int(b["words"])
            strata.append(
                {
                    "k_blocks": k_blk,
                    "effective_s_unit_terms": 2 * k_blk,
                    "words": cnt,
                    "gcd_gt_1": int(b["gcd_gt_1"]),
                    "gcd_gt_1_frac": round(int(b["gcd_gt_1"]) / cnt, 4),
                    "mean_log_gcd_over_log_D": round(float(b["sum_log_gcd_frac"]) / cnt, 5),
                    "max_gcd_over_D": round(int(b["max_gcd"]) / D, 6),
                    "exact_D_hits": int(b["exact_D_hits"]),
                }
            )

        results.append(
            {
                "S": S,
                "m": m,
                "D": D,
                "D_factors": fast_prime_factors(D),
                "words_scanned": len(words),
                "strata_by_block_count": strata,
            }
        )
    return {"cases": results}


def _cycle_abc_profile(S: int, m: int, D_abs: int, c_val: int, words_list: Sequence[int]) -> Dict[str, float]:
    """Compute Mahler L2 coefficient bound, C(w) radical ratio, and n-term abc quality."""
    g = math.gcd(c_val, D_abs)
    u = c_val // g
    v = D_abs // g
    # Coprime (m+1)-term equation: D*u - sum_{j=0}^{m-1} 3^{m-1-j} 2^{A_j} * v = 0, reduced by g.
    max_term = max([D_abs * u] + [t * v for t in words_list])
    rad_all = _radical(6 * D_abs * u * v)
    q_nterm = math.log(max_term) / math.log(rad_all)

    rad_c = _radical(c_val)
    c_rad_ratio = math.log(c_val) / math.log(rad_c) if rad_c > 1 else 1.0
    l2_mahler = 0.5 * math.log(sum((3 ** (2 * (m - 1 - j))) for j in range(m))) / S
    return {
        "q_nterm": q_nterm,
        "c_rad_ratio": c_rad_ratio,
        "l2_mahler_per_step": l2_mahler,
    }


def _word_monomials(word: Tuple[int, ...]) -> List[int]:
    ones_pos = [idx for idx, bit in enumerate(word) if bit == 1]
    m = len(ones_pos)
    return [(3 ** (m - 1 - j)) * (1 << pos) for j, pos in enumerate(ones_pos)]


def probe_toric_height_and_radical(
    S: int = 20,
    m: int = 12,
    max_words: int = 1500,
) -> Dict[str, object]:
    """Probe 4 (amoroso-viada2009 + pasten2024 + browkin-brzezinski1994): Toric heights & n-abc on Seam2B."""
    D = (1 << S) - (3 ** m)
    if D <= 0:
        raise ValueError(f"Expected 2^{S} - 3^{m} > 0, got D={D}")
    words = _generate_ballot_words(S, m, max_words)

    cop_q: List[float] = []
    cop_crad: List[float] = []
    div_q: List[float] = []
    div_crad: List[float] = []

    for w in words:
        c_val = cycle_sum_C(w)
        terms = _word_monomials(w)
        prof = _cycle_abc_profile(S, m, D, c_val, terms)
        if math.gcd(c_val, D) == 1:
            cop_q.append(prof["q_nterm"])
            cop_crad.append(prof["c_rad_ratio"])
        else:
            div_q.append(prof["q_nterm"])
            div_crad.append(prof["c_rad_ratio"])

    def _rng_stats(xs: List[float]) -> Dict[str, float]:
        if not xs:
            return {"count": 0, "min": 0.0, "max": 0.0, "mean": 0.0}
        return {
            "count": len(xs),
            "min": round(min(xs), 4),
            "max": round(max(xs), 4),
            "mean": round(sum(xs) / len(xs), 4),
        }

    # Genuine integer cycle benchmarks for 3x-1 (x0=5 -> w=(1,1,0), x0=17 -> S=11, m=7) and 5x+1 (x0=13, S=10, m=3)
    # 3x-1 x0=5: 5->7->10->5 (1,1,0) S=3, m=2, |D|=1; x0=17: 17->25->37->55->82->41->61->91->136->68->34->17
    cyc_17_3m1 = (1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0)  # S=11, m=7, 3^7 - 2^11 = 139, C = 17*139 = 2363
    prof_5 = _cycle_abc_profile(3, 2, 1, 5, _word_monomials((1, 1, 0)))
    prof_17 = _cycle_abc_profile(11, 7, (3 ** 7) - (1 << 11), cycle_sum_C(cyc_17_3m1), _word_monomials(cyc_17_3m1))

    cop_q_min, cop_q_max = (min(cop_q), max(cop_q)) if cop_q else (0.0, 0.0)
    cop_r_min, cop_r_max = (min(cop_crad), max(cop_crad)) if cop_crad else (0.0, 0.0)
    div_in_cop_q = (
        round(sum(1 for v in div_q if cop_q_min <= v <= cop_q_max) / len(div_q), 4)
        if div_q and cop_q
        else 0.0
    )
    div_in_cop_r = (
        round(sum(1 for v in div_crad if cop_r_min <= v <= cop_r_max) / len(div_crad), 4)
        if div_crad and cop_crad
        else 0.0
    )

    return {
        "S": S,
        "m": m,
        "D": D,
        "words_scanned": len(words),
        "coprime_DE0168_n_abc_q": _rng_stats(cop_q),
        "divisible_n_abc_q": _rng_stats(div_q),
        "div_in_cop_n_abc_q_frac": div_in_cop_q,
        "coprime_C_radical_ratio": _rng_stats(cop_crad),
        "divisible_C_radical_ratio": _rng_stats(div_crad),
        "div_in_cop_C_rad_ratio_frac": div_in_cop_r,
        "genuine_3x_minus_1_x5": {k: round(v, 4) for k, v in prof_5.items()},
        "genuine_3x_minus_1_x17": {k: round(v, 4) for k, v in prof_17.items()},
        "browkin_brzezinski_ceiling_m_plus_1": 2 * (m + 1) - 5,
    }


def run_all_literature_probes(
    t3_bits: int = 18,
    t5_bits: int = 16,
    gowers_bits: int = 9,
    seam_max_words: int = 4000,
) -> Dict[str, object]:
    """Run all 4 Phase-0 literature-takeaway probes and return combined JSON-ready results."""
    return {
        "probe1_carry_transfer": probe_carry_transfer_and_odd_r(t3_bits=t3_bits, t5_bits=t5_bits),
        "probe2_gowers": probe_gowers_uniformity(bits=gowers_bits, steps=gowers_bits, max_r=4),
        "probe3_block_arity": probe_seam2b_block_arity(max_words=seam_max_words),
        "probe4_toric_radical": probe_toric_height_and_radical(S=20, m=12, max_words=min(seam_max_words, 1500)),
    }
