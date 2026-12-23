"""Hypercube `Q_{B-1}` partition geometry, Stage 1 mod-`3^r` self-correction, and Cordoba-Kakeya tubes.

Embeds pairwise-disjoint odd branch sets `ReachesSeed(w) cap [1, 2^B)` into `Q_{B-1} = {0, 1}^{B-1}`
for exact Walsh-Hadamard Plancherel orthogonality, Hamming 1-bit cut boundaries, joint
Walsh x mod-`3^r` character decay past `3^k > 2^B`, and multi-scale Cordoba-Kakeya `L^2`
bi-radix tube-shadow overlaps on `(Z/2^b Z) x (Z/3^r Z)`.
"""

from __future__ import annotations

from abc import abstractmethod
import cmath
from collections import Counter
from functools import reduce
from itertools import chain, combinations
import math
import random
from typing import Dict, FrozenSet, Sequence, Tuple

from .domain_base import BaseDomainAnalyzer


def _fast_fwht_radix2(vec: Sequence[float]) -> Tuple[float, ...]:
    """O(n log n) loop-free in-order FWHT using `chain.from_iterable` (avoids O(n^2) tuple concat)."""
    n_len = len(vec)
    if n_len == 0 or (n_len & (n_len - 1)) != 0:
        raise ValueError("fwht requires length to be a positive power of 2")
    n_stages = n_len.bit_length() - 1

    def _stage(cur: Tuple[float, ...], stage_idx: int) -> Tuple[float, ...]:
        half = 1 << stage_idx
        step = half << 1

        def _butterfly(base: int) -> Tuple[float, ...]:
            left = cur[base : base + half]
            right = cur[base + half : base + step]
            return tuple(map(lambda ab: ab[0] + ab[1], zip(left, right))) + tuple(
                map(lambda ab: ab[0] - ab[1], zip(left, right))
            )

        return tuple(chain.from_iterable(map(_butterfly, range(0, n_len, step))))

    return reduce(_stage, range(n_stages), tuple(map(float, vec)))


def _odd_clipped(odd_members: FrozenSet[int], bits: int) -> FrozenSet[int]:
    cap = 1 << bits
    return frozenset(filter(lambda x: 1 <= x < cap and (x & 1) == 1, odd_members))


class DisjointGeometryEmbedding(BaseDomainAnalyzer):
    """Abstract base for geometric embeddings of disjoint odd branch sets."""

    @abstractmethod
    def embed_odd_set(self, odd_members: FrozenSet[int], bits: int) -> Tuple[int, ...]:
        """Embed odd members below `2^bits` into the active ambient representation."""


class HypercubePartitionAnalyzer(DisjointGeometryEmbedding):
    """Embeds disjoint odd branch sets into `Q_{B-1} = {0, 1}^{B-1}` for Walsh & boundary analysis."""

    @property
    def domain_name(self) -> str:
        return "hypercube_disjoint_partition"

    def embed_odd_set(self, odd_members: FrozenSet[int], bits: int) -> Tuple[int, ...]:
        """Map odd integers `2u + 1 in [1, 2^bits)` to indicator vector over `u in [0, 2^{bits-1})`."""
        dim = 1 << (bits - 1)
        clipped = _odd_clipped(odd_members, bits)
        return tuple(map(lambda u: 1 if ((u << 1) | 1) in clipped else 0, range(dim)))

    def cross_set_walsh_orthogonality_defect(
        self,
        set_a: FrozenSet[int],
        set_b: FrozenSet[int],
        bits: int,
    ) -> float:
        """Certify `-sum_{gamma != 0} f_hat(gamma) g_hat(gamma) == f_hat(0) g_hat(0)` iff disjoint."""
        fa = _fast_fwht_radix2(tuple(map(float, self.embed_odd_set(set_a, bits))))
        fb = _fast_fwht_radix2(tuple(map(float, self.embed_odd_set(set_b, bits))))
        norm = float(1 << (2 * (bits - 1)))
        dc_prod = (fa[0] * fb[0]) / norm
        ac_sum = sum(map(lambda ab: ab[0] * ab[1], zip(fa[1:], fb[1:]))) / norm
        return abs(dc_prod + ac_sum)

    def inter_set_hamming_cut_edges(
        self,
        set_a: FrozenSet[int],
        set_b: FrozenSet[int],
        bits: int,
    ) -> int:
        """Count 1-bit hypercube edges `u <-> (u ^ 2^k)` linking two disjoint odd branch sets."""
        ua = frozenset(map(lambda x: x >> 1, _odd_clipped(set_a, bits)))
        ub = frozenset(map(lambda x: x >> 1, _odd_clipped(set_b, bits)))
        n_coords = bits - 1
        return sum(
            map(
                lambda u: sum(map(lambda k: 1 if (u ^ (1 << k)) in ub else 0, range(n_coords))),
                ua,
            )
        )

    def partition_cut_and_walsh_summary(
        self,
        sets_map: Dict[int, FrozenSet[int]],
        bits: int,
    ) -> Dict[str, object]:
        """Compute pairwise Plancherel defects, inter-set Hamming cut edges, and mean Walsh `L^2` ratio."""
        items = tuple(sorted(sets_map.items()))
        keys = tuple(map(lambda kv: kv[0], items))
        members = tuple(map(lambda kv: kv[1], items))
        n_sets = len(items)
        dim = 1 << (bits - 1)
        n_coords = bits - 1
        if n_sets == 0:
            return {
                "num_sets": 0,
                "max_plancherel_defect": 0.0,
                "internal_cut_edges": 0,
                "external_cut_edges": 0,
                "edge_cut_density": 0.0,
                "expected_random_cut_edges": 0.0,
                "cut_over_random": 1.0,
                "mean_high_freq_energy_ratio": 0.0,
            }

        u_sets = tuple(map(lambda s: frozenset(map(lambda x: x >> 1, _odd_clipped(s, bits))), members))
        spectra = tuple(
            map(
                lambda s: _fast_fwht_radix2(tuple(map(float, self.embed_odd_set(s, bits)))),
                members,
            )
        )
        norm_sq = float(dim * dim)

        def _pair_defect(pair: Tuple[int, int]) -> float:
            fa, fb = spectra[pair[0]], spectra[pair[1]]
            dc_prod = (fa[0] * fb[0]) / norm_sq
            ac_sum = sum(map(lambda ab: ab[0] * ab[1], zip(fa[1:], fb[1:]))) / norm_sq
            return abs(dc_prod + ac_sum)

        def _pair_cut(pair: Tuple[int, int]) -> int:
            ua, ub = u_sets[pair[0]], u_sets[pair[1]]
            return sum(
                map(
                    lambda u: sum(map(lambda k: 1 if (u ^ (1 << k)) in ub else 0, range(n_coords))),
                    ua,
                )
            )

        pairs = tuple(combinations(range(n_sets), 2))
        max_defect = max(map(_pair_defect, pairs)) if pairs else 0.0
        ext_edges = sum(map(_pair_cut, pairs)) if pairs else 0
        sizes = tuple(map(len, u_sets))
        total_possible_edges = max(1, dim * n_coords // 2)

        def _internal_edges(u_set: FrozenSet[int]) -> int:
            return sum(
                map(
                    lambda u: sum(map(lambda k: 1 if (u ^ (1 << k)) in u_set else 0, range(n_coords))),
                    u_set,
                )
            ) // 2

        int_edges = sum(map(_internal_edges, u_sets))
        expected_random_ext = (
            float(n_coords)
            * float(sum(map(lambda p: sizes[p[0]] * sizes[p[1]], pairs)))
            / float(max(1, dim - 1))
            if pairs
            else 0.0
        )

        def _hf_ratio(spec: Tuple[float, ...]) -> float:
            total = sum(map(lambda v: v * v, spec))
            ac = total - spec[0] * spec[0]
            return (ac / total) if total > 0 else 0.0

        return {
            "num_sets": n_sets,
            "seeds": list(keys),
            "sizes": list(sizes),
            "max_plancherel_defect": max_defect,
            "internal_cut_edges": int_edges,
            "external_cut_edges": ext_edges,
            "edge_cut_density": float(ext_edges) / float(total_possible_edges),
            "expected_random_cut_edges": expected_random_ext,
            "cut_over_random": (float(ext_edges) / expected_random_ext) if expected_random_ext > 0 else 1.0,
            "mean_high_freq_energy_ratio": sum(map(_hf_ratio, spectra)) / float(n_sets),
        }

    def mod3r_self_correction_profile(
        self,
        layers: Tuple[FrozenSet[int], ...],
        r_level: int = 2,
    ) -> Dict[str, object]:
        """Measure Stage 1 mod-`3^r` residue TV & `7 mod 9` share per backward depth layer."""
        mod_q = 3 ** r_level
        live_res = tuple(filter(lambda u: u % 3 != 0, range(1, mod_q)))
        n_live = len(live_res)
        unif = 1.0 / float(n_live)

        def _layer_stats(idx_layer: Tuple[int, FrozenSet[int]]) -> Dict[str, object]:
            depth, nodes = idx_layer
            cnt = len(nodes)
            if cnt == 0:
                return {"depth": depth, "count": 0, "tv_vs_uniform": 0.0, "frac_7_mod9": 0.0}
            freqs = tuple(
                map(
                    lambda res: float(sum(map(lambda x: 1 if x % mod_q == res else 0, nodes))) / float(cnt),
                    live_res,
                )
            )
            tv = 0.5 * sum(map(lambda p: abs(p - unif), freqs))
            frac_7 = float(sum(map(lambda x: 1 if x % 9 == 7 else 0, nodes))) / float(cnt)
            return {
                "depth": depth,
                "count": cnt,
                "tv_vs_uniform": tv,
                "frac_7_mod9": frac_7,
                "frac_8_mod9": float(sum(map(lambda x: 1 if x % 9 == 8 else 0, nodes))) / float(cnt),
            }

        rows = tuple(map(_layer_stats, enumerate(layers)))
        non_empty = tuple(filter(lambda r: int(r["count"]) >= 16, rows))
        late_tv = float(non_empty[-1]["tv_vs_uniform"]) if non_empty else 0.0
        late_7 = float(non_empty[-1]["frac_7_mod9"]) if non_empty else 0.0
        return {
            "r_level": r_level,
            "num_layers": len(rows),
            "late_depth": int(non_empty[-1]["depth"]) if non_empty else 0,
            "late_count": int(non_empty[-1]["count"]) if non_empty else 0,
            "late_tv_vs_uniform": late_tv,
            "late_frac_7_mod9": late_7,
            "uniform_frac_7_mod9": 1.0 / 6.0,
            "layers": list(rows),
        }

    def joint_walsh_mod3r_character_max(
        self,
        odd_members: FrozenSet[int],
        bits: int,
        r_level: int = 2,
        gamma_samples: Tuple[int, ...] = (1, 2, 3, 5, 7),
    ) -> Dict[str, float]:
        """Evaluate max normalised `|E_{x in S}[(-1)^{<gamma, (x-1)/2>} e(j x / 3^r)]|` over `j != 0`."""
        clipped = _odd_clipped(odd_members, bits)
        if not clipped:
            return {"count": 0.0, "max_joint_char": 0.0, "max_pure_mod3r_char": 0.0}
        mod_q = 3 ** r_level
        n_inv = 1.0 / float(len(clipped))
        j_vals = tuple(range(1, mod_q))
        angle = 2.0 * math.pi / float(mod_q)
        roots_u = tuple(map(lambda k: cmath.exp(1j * angle * float(k)), range(mod_q)))
        res_counts = Counter(map(lambda x: x % mod_q, clipped))

        def _pure_mag(j_val: int) -> float:
            tot = sum(
                map(lambda rc: float(rc[1]) * roots_u[(j_val * rc[0]) % mod_q], res_counts.items()),
                0.0 + 0.0j,
            )
            return abs(tot) * n_inv

        def _joint_mag_py39(gamma: int, j_val: int) -> float:
            # Exact bucket aggregation by (parity, x mod 3^r): O(3^r) complex ops per (gamma, j).
            buckets = Counter(
                map(
                    lambda x: (bin(gamma & (x >> 1)).count("1") & 1, x % mod_q),
                    clipped,
                )
            )
            tot = sum(
                map(
                    lambda prc: (-float(prc[1]) if prc[0][0] == 1 else float(prc[1]))
                    * roots_u[(j_val * prc[0][1]) % mod_q],
                    buckets.items(),
                ),
                0.0 + 0.0j,
            )
            return abs(tot) * n_inv

        valid_gammas = tuple(filter(lambda g: 0 < g < (1 << (bits - 1)), gamma_samples))
        max_pure = max(map(_pure_mag, j_vals)) if j_vals else 0.0
        max_joint = (
            max(map(lambda g: max(map(lambda j_val: _joint_mag_py39(g, j_val), j_vals)), valid_gammas))
            if valid_gammas and j_vals
            else 0.0
        )
        return {
            "count": float(len(clipped)),
            "max_pure_mod3r_char": max_pure,
            "max_joint_char": max_joint,
        }


def random_matched_hypercube_partition(
    sizes: Sequence[int],
    bits: int,
    seed: int = 42,
) -> Dict[int, FrozenSet[int]]:
    """Sample pairwise-disjoint odd subsets of `Q_{B-1}` matching `sizes` with deterministic RNG."""
    rng = random.Random(seed)
    pool = list(range(1, 1 << bits, 2))
    rng.shuffle(pool)

    def _take(
        state: Tuple[int, Tuple[Tuple[int, FrozenSet[int]], ...]],
        idx_sz: Tuple[int, int],
    ) -> Tuple[int, Tuple[Tuple[int, FrozenSet[int]], ...]]:
        offset, pairs = state
        idx, sz = idx_sz
        take_n = max(0, min(sz, len(pool) - offset))
        subset = frozenset(pool[offset : offset + take_n])
        return (offset + take_n, pairs + ((idx, subset),))

    _end, out_pairs = reduce(_take, enumerate(sizes), (0, ()))
    return dict(out_pairs)


class CordobaKakeyaTubeAnalyzer(DisjointGeometryEmbedding):
    """Multi-scale bi-radix tube-shadow multiplicity and Cordoba `L^2` overlap analyser."""

    @property
    def domain_name(self) -> str:
        return "cordoba_kakeya_disjoint_tubes"

    def embed_odd_set(self, odd_members: FrozenSet[int], bits: int) -> Tuple[int, ...]:
        """Return sorted odd integers below `2^bits` representing a multiplicity-1 tube set."""
        return tuple(sorted(_odd_clipped(odd_members, bits)))

    def cordoba_l2_bush_ratio(
        self,
        disjoint_sets: Sequence[FrozenSet[int]],
        mod_2_bits: int,
        mod_3_exp: int,
    ) -> Dict[str, float]:
        """Project multiplicity-1 sets onto `(Z/2^b Z) x (Z/3^r Z)` and evaluate Cordoba `L^2` slack."""
        m2 = 1 << mod_2_bits
        m3 = 3 ** mod_3_exp
        shadows = tuple(map(lambda s: frozenset(map(lambda x: (x % m2, x % m3), s)), disjoint_sets))
        support = frozenset().union(*shadows) if shadows else frozenset()
        sum_sizes = float(sum(map(len, shadows)))
        diag = sum(map(len, shadows))
        pairs = tuple(combinations(shadows, 2))
        off_diag = 2 * sum(map(lambda pair: len(pair[0] & pair[1]), pairs))
        l2_energy = float(diag + off_diag)
        lhs = sum_sizes * sum_sizes
        rhs = float(len(support)) * l2_energy if l2_energy > 0 else 0.0
        n_sh = len(shadows)
        denom_pairs = float(max(1, n_sh * (n_sh - 1)))
        max_shadow_space = float((m2 // 2) * (2 * (m3 // 3))) if m2 >= 2 and m3 >= 3 else float(m2 * m3)
        return {
            "mod_2_bits": float(mod_2_bits),
            "mod_3_exp": float(mod_3_exp),
            "shadow_support": float(len(support)),
            "shadow_coverage": float(len(support)) / max(1.0, max_shadow_space),
            "cordoba_lhs_over_rhs": (lhs / rhs) if rhs > 0 else 1.0,
            "mean_pairwise_overlap": float(off_diag) / denom_pairs,
            "max_pairwise_overlap": float(max(map(lambda p: len(p[0] & p[1]), pairs))) if pairs else 0.0,
            "l2_energy": l2_energy,
        }

    def shadow_overlap_matrix(
        self,
        sets_map: Dict[int, FrozenSet[int]],
        mod_2_bits: int,
        mod_3_exp: int,
    ) -> Dict[str, object]:
        """Compute exact modular shadow-overlap matrix `O_{w,w'}^{(b,r)}` over `(Z/2^b Z) x (Z/3^r Z)`."""
        m2 = 1 << mod_2_bits
        m3 = 3 ** mod_3_exp
        items = tuple(sorted(sets_map.items()))
        seeds = tuple(map(lambda kv: kv[0], items))
        shadows = tuple(map(lambda kv: frozenset(map(lambda x: (x % m2, x % m3), kv[1])), items))
        matrix = tuple(
            map(
                lambda sa: list(map(lambda sb: len(sa & sb), shadows)),
                shadows,
            )
        )
        return {
            "seeds": list(seeds),
            "mod_2_bits": mod_2_bits,
            "mod_3_exp": mod_3_exp,
            "matrix": list(matrix),
        }


__all__ = [
    "CordobaKakeyaTubeAnalyzer",
    "DisjointGeometryEmbedding",
    "HypercubePartitionAnalyzer",
    "random_matched_hypercube_partition",
]

# APAF Bioinformatics | disjoint_hypercube_kakeya_ops.py | Approved | 2026-12-23
