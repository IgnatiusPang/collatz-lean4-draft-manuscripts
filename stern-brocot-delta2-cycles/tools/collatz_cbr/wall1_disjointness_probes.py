"""Phase-0 probes for Linear-Horizon Wall 1 Disjointness (W1-1) & Backward Integer IFS (W1-3)."""

from __future__ import annotations

import math
from typing import Dict, List, Sequence, Tuple

from .core import VALID_MAPS, ballot_cone_depth, popcount
from .reciprocity import cycle_sum_C
from .sign_asymmetric_probes import (
    probe_a1_lsb_avalanche_and_carry_fuel,
    probe_b1_cyclic_minimum_polytope,
)


def _forward_strict_ballot_words(L: int) -> List[Tuple[int, ...]]:
    """Enumerate all forward strict ballot words w in {0,1}^L with 2^t < 3^{ones(t)} for 1 <= t <= L."""
    words: List[Tuple[int, ...]] = []

    def dfs(pos: int, pow2: int, pow3: int, pref: List[int]) -> None:
        if pos == L:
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

    dfs(0, 1, 1, [])
    return words


def probe_linear_horizon_disjointness(
    max_bits: int = 16,
    word_lengths: Sequence[int] = (10, 12, 14, 16),
    seed_bits_list: Sequence[int] = (2, 3, 4),
) -> Dict[str, object]:
    """Probe W1-1: Scan L_max(B)/B up to 2^B and test C_L cap (-3^m)*[1, 2^B) mod 2^L."""
    if max_bits < 4 or max_bits > 18:
        raise ValueError("Keep max_bits in [4, 18] for interactive scans")

    horizon_cap = max(80, 22 * max_bits)
    depth_by_map: Dict[str, List[Dict[str, object]]] = {}
    for map_name in VALID_MAPS:
        running_max = 0
        running_wit = 1
        rows: List[Dict[str, object]] = []
        for B in range(4, max_bits + 1):
            lo = 1 if B == 4 else (1 << (B - 1)) + 1
            hi = 1 << B
            for x0 in range(lo, hi, 2):
                d = ballot_cone_depth(x0, max_steps=horizon_cap, r=None, map_name=map_name)
                if d > running_max:
                    running_max = d
                    running_wit = x0
            rows.append(
                {
                    "B": B,
                    "L_max": running_max,
                    "L_max_over_B": round(running_max / B, 4),
                    "witness_x0": running_wit,
                }
            )
        depth_by_map[map_name] = rows

    # Part B: Disjointness & top-bit Hamming weight of preimage z(w) = -C(w)*3^{-m} mod 2^L
    disjoint_rows: List[Dict[str, object]] = []
    for L in word_lengths:
        if L > 18:
            raise ValueError("Keep L <= 18 for exact full ballot-word enumeration")
        words = _forward_strict_ballot_words(L)
        mod_2l = 1 << L
        mask = mod_2l - 1
        z_vals: List[int] = []
        for w in words:
            m = sum(w)
            c_val = cycle_sum_C(w)
            inv3m = pow(pow(3, m, mod_2l), -1, mod_2l)
            z = (-c_val * inv3m) & mask
            z_vals.append(z)
        distinct_residues = len(set(z_vals))
        for B in seed_bits_list:
            bound = 1 << B
            hits = [z for z in z_vals if 1 <= z < bound]
            non_hits = [z for z in z_vals if z >= bound]
            min_top_pop = min(popcount(z >> B) for z in non_hits) if non_hits else 0
            min_z_nonhit = min(non_hits) if non_hits else 0
            disjoint_rows.append(
                {
                    "L": L,
                    "B": B,
                    "ballot_words": len(words),
                    "distinct_z_mod_2L": distinct_residues,
                    "hits_in_1_to_2B": len(hits),
                    "sample_hits": sorted(hits)[:6],
                    "min_top_bit_popcount_nonhit": min_top_pop,
                    "min_nonhit_z_over_2B": round(min_z_nonhit / bound, 3),
                }
            )

    return {
        "max_bits": max_bits,
        "lagarias_weiss_ref_L_over_B": 4.819,
        "entropy_threshold_L_over_B": 21.0,
        "L_max_by_map": depth_by_map,
        "modular_disjointness": disjoint_rows,
    }


def _count_backward_paths(
    start_y: int,
    depth: int,
    mult: int,
) -> Dict[str, object]:
    """Count integer-valid backward paths y_{t-1} under f0(y)=2y, f1(y)=(2y-1)/mult with 2^k < mult^m."""
    total_paths = 0
    cone_paths = 0
    all_prefix_cone_paths = 0
    unique_origins: set[int] = set()
    min_origin: int | None = None

    def dfs(step: int, cur: int, pow2: int, pow_m: int, all_cone: bool) -> None:
        nonlocal total_paths, cone_paths, all_prefix_cone_paths, min_origin
        if step == depth:
            total_paths += 1
            if pow2 < pow_m:
                cone_paths += 1
                unique_origins.add(cur)
                if min_origin is None or cur < min_origin:
                    min_origin = cur
                if all_cone:
                    all_prefix_cone_paths += 1
            return

        next_pow2 = pow2 * 2
        dfs(step + 1, 2 * cur, next_pow2, pow_m, all_cone and (next_pow2 < pow_m))

        if (2 * cur - 1) % mult == 0:
            prev_odd = (2 * cur - 1) // mult
            if prev_odd >= 1 and prev_odd % 2 == 1:
                next_pow_m = pow_m * mult
                dfs(step + 1, prev_odd, next_pow2, next_pow_m, all_cone and (next_pow2 < next_pow_m))

    dfs(0, start_y, 1, 1, True)
    return {
        "start_y": start_y,
        "depth": depth,
        "mult": mult,
        "total_integer_paths": total_paths,
        "endpoint_cone_paths": cone_paths,
        "all_prefix_cone_paths": all_prefix_cone_paths,
        "unique_cone_origins": len(unique_origins),
        "min_cone_origin": min_origin,
        "effective_rate_cone": round(math.log2(cone_paths) / depth, 4) if cone_paths > 0 else 0.0,
    }


def probe_backward_ifs_branching(
    depths: Sequence[int] = (8, 10, 12),
    targets: Sequence[int] = (5, 7, 11, 27),
) -> Dict[str, object]:
    """Probe W1-3: Compare integer-admissible backward f0/f1 IFS branching rate for 3x+1 vs 5x+1."""
    rows_3p1: List[Dict[str, object]] = []
    rows_5p1: List[Dict[str, object]] = []
    for k in depths:
        if k > 15:
            raise ValueError("Keep backward IFS depth <= 15")
        for y in targets:
            rows_3p1.append(_count_backward_paths(y, k, mult=3))
            rows_5p1.append(_count_backward_paths(y, k, mult=5))

    return {
        "unconstrained_ballot_exponent_3x1": 0.9500,
        "paths_3x_plus_1": rows_3p1,
        "paths_5x_plus_1": rows_5p1,
    }


def run_all_wall1_disjointness_probes(
    max_bits: int = 16,
    room0_bits: Sequence[int] = (10, 12, 14),
    seam_max_words: int = 5000,
) -> Dict[str, object]:
    """Run probes W1-1, W1-3 together with reused A1 and B1 probes."""
    return {
        "probe_w1_1_disjointness": probe_linear_horizon_disjointness(max_bits=max_bits),
        "probe_w1_2_a1_reuse": probe_a1_lsb_avalanche_and_carry_fuel(bits_list=tuple(room0_bits)),
        "probe_w1_3_backward_ifs": probe_backward_ifs_branching(),
        "probe_w2_1_b1_reuse": probe_b1_cyclic_minimum_polytope(max_words=seam_max_words),
    }
