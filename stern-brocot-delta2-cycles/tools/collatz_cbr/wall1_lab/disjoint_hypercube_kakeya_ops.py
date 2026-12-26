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
from itertools import chain, combinations, product
import math
import random
from typing import Dict, FrozenSet, Sequence, Tuple

from .disjoint_q1_primitives import coprime_mod_p, kirchhoff_lam, pow2_cycle_np, q1_fwd_step_np, solve_roll_cycle_np
from .domain_base import BaseDomainAnalyzer

try:
    import numpy as np

    HAS_NUMPY = True
except ImportError:
    HAS_NUMPY = False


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

    def run_qcusp_bootstrap_and_zech_gauss_q1_audit(self, fast_mode: bool = False) -> Dict[str, object]:
        """Audit Track G1: q-cusp barrier, two-regime bootstrap, Zech Gauss flatness, and 0^N-free sub-IFS."""
        std_mom = _qg_stdlib_moments_and_nb()
        std_odo = _qg_stdlib_odo_isometry()
        std_gs = _qg_stdlib_gauss_exact()
        out: Dict[str, object] = {
            "track": "G1", "numpy_available": HAS_NUMPY, "fast_mode": fast_mode,
            "stdlib_moments_and_nb": std_mom, "stdlib_odo_isometry": std_odo,
            "stdlib_gauss_exact": std_gs, "collatz_conjecture_closed": False,
        }
        if not HAS_NUMPY:
            return out
        out["g1a_qcusp_barrier"] = _qg_g1a_qcusp(fast_mode)
        out["g1b_deep_bootstrap"] = _qg_g1b_bootstrap(fast_mode)
        out["g1c_zech_gauss_dispersion"] = _qg_g1c_zech_gauss(fast_mode)
        out["g1d_truncated_subifs"] = _qg_g1d_trunc_subifs(fast_mode)
        return out


def _qg_vp(n: int, p: int) -> int:
    return int(reduce(lambda ac, _i: (ac[0] // p, ac[1] + 1) if (ac[0] != 0 and ac[0] % p == 0) else ac, range(128), (abs(n), 0))[1])

def _qg_ai_p2(p: int, alpha: float, a_max: int = 90) -> Dict[int, Tuple[Tuple[int, float, int], ...]]:
    pref, p2 = float(p) * (2.0 ** alpha - 1.0), p * p
    return dict(map(lambda r0: (r0, tuple(map(lambda a: (a, pref * (2.0 ** (-alpha * a)), (((1 << a) * r0 - 1) // p) % p), filter(lambda a: ((1 << a) * r0 - 1) % p == 0 and ((1 << a) * r0 - 1) % p2 != 0, range(1, a_max + 1))))), coprime_mod_p(p, 2)))

def _qg_branches(p: int, alpha: float, a_max: int = 90) -> Tuple[Tuple[float, ...], ...]:
    return tuple(map(lambda row: tuple(map(lambda x: x[1], row)), _qg_ai_p2(p, alpha, a_max).values()))

def _qg_delta_star(br: Tuple[Tuple[float, ...], ...]) -> float:
    mv = lambda dl: min(map(lambda cs: sum(map(lambda c: c ** dl, cs), 0.0), br))
    lo, hi = reduce(lambda bd, _i: (lambda m: (m, bd[1]) if mv(m) > 1.0 else (bd[0], m))(0.5 * (bd[0] + bd[1])), range(56), (0.01, 2.0))
    return 0.5 * (lo + hi)

def _qg_stdlib_moments_and_nb() -> Dict[str, object]:
    def _one(sp: Tuple[str, int, float, float]) -> Dict[str, object]:
        nm, p, al, q = sp; br = _qg_branches(p, al, 90); iv = 1.0 / float(len(br))
        return {"regime": nm, "p": p, "alpha": al, "q": q, "e_s": round(sum(map(sum, br)) * iv, 6), "e_c2": round(sum(map(lambda cs: sum(map(lambda c: c * c, cs)), br)) * iv, 6), "e_cq": round(sum(map(lambda cs: sum(map(lambda c: c ** q, cs)), br)) * iv, 6), "kp_drift": round(sum(map(lambda cs: sum(map(lambda c: c * math.log(c), cs)), br)) * iv, 6)}
    def _nb(sp: Tuple[str, float]) -> Dict[str, object]:
        nm, al = sp
        return {"regime": nm, "alpha": al, "rows": list(map(lambda b: (lambda n: {"B": b, "N_B": n, "keep_pow_B": round((1.0 - (2.0 ** (-al * n))) ** b, 6), "min_wt_inv_B2": round((2.0 ** (-al * n)) * (b * b), 4)})(int(math.ceil((2.0 / al) * math.log2(float(b))))), (4, 8, 16, 32, 64)))}
    return {"moments": list(map(_one, (("p3_a1", 3, 1.0, 1.45), ("p5_twin", 5, 0.65091864, 1.25), ("p3_a2", 3, 2.0, 1.15), ("p5_a1", 5, 1.0, 1.15)))), "growing_nb": list(map(_nb, (("p3_a1", 1.0), ("p5_twin", 0.65091864))))}

def _qg_stdlib_odo_isometry() -> Dict[str, object]:
    def _chk(item: Tuple[int, int, Tuple[int, ...]]) -> Dict[str, object]:
        p, b, dls = item; pm = p ** b; us = coprime_mod_p(p, b)
        ok_d = all(map(lambda dl: (lambda td, ad, tg: all(map(lambda u: _qg_vp(((td * u + ad) % pm) - u, p) == tg, filter(lambda u: (((td * u + ad) % pm) % p) != 0, us))))(1 << dl, ((1 << dl) - 1) // p % pm, _qg_vp((1 << dl) - 1, p) - 1), dls))
        return {"p": p, "B": b, "deltas": list(dls), "isometry_ok": ok_d}
    rows = list(map(_chk, ((3, 3, (2, 4, 6)), (5, 2, (4, 8)), (7, 2, (3, 6)))))
    return {"rows": rows, "all_ok": all(map(lambda r: bool(r["isometry_ok"]), rows))}

def _qg_stdlib_gauss_exact() -> Dict[str, object]:
    def _one(pb: Tuple[int, int]) -> Dict[str, object]:
        p, b = pb; pm, pk, o1 = p ** b, p ** (b + 1), p ** b; phi = (p - 1) * (p ** (b - 1))
        pows = reduce(lambda a, _i: a + ((2 * a[-1]) % pm,), range(phi - 1), (1,)); dl = dict(map(lambda iv: (iv[1], iv[0]), enumerate(pows)))
        g1 = pow(2, p - 1, pk); yc = reduce(lambda a, _i: a + ((g1 * a[-1]) % pk,), range(o1 - 1), (1,))
        vj = tuple(filter(lambda j: j % p != 0, range(o1))); kj = tuple(map(lambda j: dl[((yc[j] - 1) // p) % pm], vj))
        x1s = tuple(filter(lambda x: x % p != 0, range(1, o1))); x2s = tuple(filter(lambda x: x % p != 0, range(1, phi)))
        pred = float(p) / (float(p - 1) * (float(p) ** (0.5 * b)))
        mx = max(map(lambda pr: abs(abs(sum(map(lambda jk: cmath.exp(2j * math.pi * (pr[0] * jk[0] / o1 - pr[1] * jk[1] / phi)), zip(vj, kj)), 0j)) / float(phi) - pred), product(x1s, x2s)))
        return {"p": p, "B": b, "n_pairs": len(x1s) * len(x2s), "pred": round(pred, 6), "max_err": mx}
    rows = list(map(_one, ((3, 2), (5, 2))))
    return {"rows": rows, "all_ok": all(map(lambda r: float(r["max_err"]) < 1e-12, rows))}

def _qg_mt_delta(p: int, alpha: float) -> float:
    ai = _qg_ai_p2(p, alpha, 80); by_c = tuple(map(lambda c: tuple(map(lambda r0: ai[r0], filter(lambda r0: r0 % p == c, ai.keys()))), range(1, p)))
    def _eig(dl: float) -> float:
        _nv = lambda v: np.array(list(map(lambda gr: min(map(lambda br: sum(map(lambda acu: (acu[1] ** dl) * float(v[acu[2] - 1]), br)), gr)), by_c)), dtype=np.float64)
        vf = reduce(lambda v, _i: (lambda n: n / max(float(np.mean(n)), 1e-300))(_nv(v)), range(90), np.ones(p - 1, dtype=np.float64))
        return float(np.min(_nv(vf) / vf))
    lo, hi = reduce(lambda bd, _i: (lambda m: (m, bd[1]) if _eig(m) > 1.0 else (bd[0], m))(0.5 * (bd[0] + bd[1])), range(46), (0.01, 1.5))
    return 0.5 * (lo + hi)

def _qg_g1a_qcusp(fast_mode: bool) -> Dict[str, object]:
    tg = 10.0 ** np.linspace(-24.0, 6.0, 201 if fast_mode else 601)
    cfgs = (("p3_a1", 3, 1.0, 1.45, 0.25, 2.0), ("p3_a1", 3, 1.0, 1.45, 0.30, 3.0), ("p5_twin", 5, 0.65091864, 1.25, 0.20, 3.0), ("p5_twin", 5, 0.65091864, 1.25, 0.22, 5.0), ("p3_a2", 3, 2.0, 1.15, 0.12, 50.0), ("p5_a1", 5, 1.0, 1.15, 0.12, 50.0)) + (() if fast_mode else (("p3_mid", 3, 1.2, 1.20, 0.20, 10.0), ("p3_kp", 3, 1.36, 1.10, 0.15, 30.0)))
    def _one(cf: Tuple[str, int, float, float, float, float]) -> Dict[str, object]:
        nm, p, al, q, dl, b0 = cf; br = _qg_branches(p, al, 90); gam = (1.0 - dl) / (q - 1.0)
        gf = lambda x: x / np.power(1.0 + b0 * np.power(x, q - 1.0), gam); gv = gf(tg); b_ok = bool(np.all(gv <= tg * (1.0 + 1e-12)))
        diff = reduce(lambda ac, cs: ac + np.exp(np.clip(gv - reduce(lambda s, c: s + gf(tg * c), cs, np.zeros_like(tg)), -700.0, 50.0)), br, np.zeros_like(tg)) / float(len(br)) - 1.0
        mx_i = int(np.argmax(diff)); ecq = sum(map(lambda cs: sum(map(lambda c: c ** q, cs)), br)) / float(len(br)); mcd = min(map(lambda cs: sum(map(lambda c: c ** dl, cs)), br))
        return {"regime": nm, "p": p, "alpha": al, "q": q, "delta": dl, "b0": b0, "base_ok": b_ok, "e_cq": round(ecq, 6), "t0_sign": round(ecq - 1.0, 6), "min_c_delta": round(mcd, 5), "tinf_sign": round(mcd - 1.0, 5), "max_ratio_minus_1": float(diff[mx_i]), "t_at_max": float(tg[mx_i]), "clears_1e12": bool(b_ok and float(diff[mx_i]) <= 1e-12)}
    def _mt(sp: Tuple[str, int, float, float, float]) -> Dict[str, object]:
        nm, p, al, q, b0 = sp; d_mt = _qg_mt_delta(p, al); dl = 0.70 * d_mt; gam = (1.0 - dl) / (q - 1.0); ai = _qg_ai_p2(p, al, 80)
        gf = lambda x: x / np.power(1.0 + b0 * np.power(x, q - 1.0), gam); gv = gf(tg)
        mt_mx = float(max(map(lambda br: float(np.max(np.exp(np.clip(gv - reduce(lambda s, acu: s + gf(tg * acu[1]), br, np.zeros_like(tg)), -700.0, 50.0)) - 1.0)), ai.values())))
        return {"regime": nm, "p": p, "alpha": al, "delta_star": round(_qg_delta_star(tuple(map(lambda r: tuple(map(lambda x: x[1], r)), ai.values()))), 5), "delta_MT": round(d_mt, 5), "pred_slope_MT": round(-(1.0 - d_mt) / d_mt, 3), "mt_bar_delta": round(dl, 5), "mt_bar_sup_r_minus_1": mt_mx}
    return {"barrier_rows": list(map(_one, cfgs)), "multitype_rows": list(map(_mt, (("p3_a1", 3, 1.0, 1.45, 3.0), ("p5_twin", 5, 0.65091864, 1.25, 5.0), ("p3_a2", 3, 2.0, 1.15, 50.0), ("p5_a1", 5, 1.0, 1.15, 50.0))))}

def _qg_psi_mt_hist(p: int, alpha: float, bmax: int) -> Tuple["np.ndarray", Tuple["np.ndarray", ...]]:
    lt = np.linspace(-3.0, 4.0, 701); tg = 10.0 ** lt; ai = _qg_ai_p2(p, alpha, 70)
    by_c = tuple(map(lambda c: tuple(filter(lambda r0: r0 % p == c, ai.keys())), range(1, p)))
    def _step(st: Tuple["np.ndarray", Tuple["np.ndarray", ...]], _k: int) -> Tuple["np.ndarray", Tuple["np.ndarray", ...]]:
        pc, hs = st
        nxt = np.stack(tuple(map(lambda rl: reduce(lambda ac, r0: ac + np.exp(reduce(lambda lp, acu: lp + np.log(np.maximum(np.where(tg * acu[1] < 1e-3, np.exp(-tg * acu[1]), np.interp(np.log10(np.maximum(tg * acu[1], 1e-12)), lt, pc[acu[2] - 1], left=1.0, right=pc[acu[2] - 1, -1])), 1e-300)), ai[r0], np.zeros_like(tg))), rl, np.zeros_like(tg)) / float(len(rl)), by_c)), axis=0)
        return (nxt, hs + (np.mean(nxt, axis=0),))
    p0 = np.tile(np.exp(-tg), (p - 1, 1))
    return (lt, reduce(_step, range(bmax), (p0, (np.mean(p0, axis=0),)))[1])

def _qg_lse_mean(vals: "np.ndarray") -> float:
    mx = float(np.max(vals)); return mx + math.log(max(float(np.mean(np.exp(vals - mx))), 1e-300))

def _qg_th_k(lt: "np.ndarray", hp: "np.ndarray", rtu: "np.ndarray", r0s: Sequence[int], ai: Dict[int, Tuple[Tuple[int, float, int], ...]], p2: int, pm: int, tv: float, kb: int) -> Tuple[float, float]:
    def _r0(r0: int) -> Tuple[float, float]:
        lr = lt[(lt % p2) == r0]; ak = ai[r0][:kb]
        if len(ak) < kb:
            return (1.0, 1.0)
        hus = tuple(map(lambda acu: (acu[1], hp[rtu[(((1 << acu[0]) * lr - 1) // int(round(math.sqrt(p2)))) % pm]]), ak))
        li = sum(map(lambda ch: _qg_lse_mean(-tv * ch[0] * ch[1]), hus)); la = _qg_lse_mean(-tv * reduce(lambda s, ch: s + ch[0] * ch[1], hus, np.zeros(lr.shape[0])))
        return ((la / li if li < -1e-12 else 1.0), math.exp(min(50.0, la - li)))
    prs = tuple(map(_r0, r0s))
    return (round(min(map(lambda xy: xy[0], prs)), 4), round(max(map(lambda xy: xy[1], prs)), 4))

def _qg_g1b_bootstrap(fast_mode: bool) -> Dict[str, object]:
    specs = (("p3_a1", 3, 1.0, 4, 1.02), ("p3_a2", 3, 2.0, 4, 0.15), ("p5_twin", 5, 0.65091864, 3, 1.04), ("p5_a1", 5, 1.0, 3, 0.37)) if fast_mode else (("p3_a1", 3, 1.0, 11, 1.02), ("p3_a2", 3, 2.0, 10, 0.15), ("p5_twin", 5, 0.65091864, 7, 1.04), ("p5_a1", 5, 1.0, 6, 0.37))
    def _one_reg(sp: Tuple[str, int, float, int, float]) -> Dict[str, object]:
        nm, p, al, bmax, ceff = sp; lam = kirchhoff_lam(p, al); p2, p3 = p * p, p * p * p; pref = float(p) * (2.0 ** al - 1.0)
        ai = _qg_ai_p2(p, al, 36 if p == 3 else 44); d_star = _qg_delta_star(_qg_branches(p, al, 80))
        lt_m, psi_mt = _qg_psi_mt_hist(p, al, bmax); r0s, r3s = coprime_mod_p(p, 2), coprime_mod_p(p, 3)
        a2_r3 = dict(map(lambda r3: (r3, tuple(filter(lambda ab: (((1 << ab[0]) * r3 - 1) % p == 0) and ((((1 << ab[1]) * (((1 << ab[0]) * r3 - 1) // p) - 1) % p) == 0) and (((((1 << ab[1]) * (((1 << ab[0]) * r3 - 1) // p) - 1) // p) % p) != 0), product(range(1, 9), range(1, 9))))[:2]), r3s))
        h_seq = reduce(lambda ac, lv: ac + (q1_fwd_step_np(p, lv, ac[-1], al, lam),), range(1, bmax + 2), (np.ones(1, dtype=np.float64),))
        def _one_b(b: int) -> Dict[str, object]:
            pk, pm, pm2 = p ** (b + 1), p ** b, p ** (b - 1)
            lt = np.arange(pk, dtype=np.int64); lt = lt[(lt % p) != 0]; hb = h_seq[b + 1][lt]; hb = hb / float(np.mean(hb))
            ul = np.arange(pm, dtype=np.int64); ul = ul[(ul % p) != 0]; hp = h_seq[b][ul]; hp = hp / float(np.mean(hp))
            rtu = np.full(pm, -1, dtype=np.int64); rtu[ul] = np.arange(ul.shape[0], dtype=np.int64); mh = float(hb.min())
            t_star = min(1e4, ((3.0 * b * math.log(float(p))) / max(ceff, 1e-6)) ** (1.0 / max(d_star, 0.05)))
            anc = dict(map(lambda t0: (str(int(t0)), round(max(map(lambda c: float(np.mean(np.exp(-t0 * hb[(lt % p) == c]))), range(1, p))), 5)), (2.0, 5.0)))
            th_tbl = dict(map(lambda pr: (pr[0], dict(map(lambda k: (f"K{k}", _qg_th_k(lt, hp, rtu, r0s, ai, p2, pm, pr[1], k)[0]), (2, 3, 4)))), (("1/min", 1.0 / max(mh, 1e-12)), ("5/min", 5.0 / max(mh, 1e-12)), ("t_star", t_star))))
            c_corr_5 = _qg_th_k(lt, hp, rtu, r0s, ai, p2, pm, 5.0 / max(mh, 1e-12), 2)[1]
            m2_th = None
            if (p == 3 and 3 <= b <= 9) or (p == 5 and 3 <= b <= 6):
                u2l = np.arange(pm2, dtype=np.int64); u2l = u2l[(u2l % p) != 0]; h2 = h_seq[b - 1][u2l]; h2 = h2 / float(np.mean(h2))
                r2u = np.full(pm2, -1, dtype=np.int64); r2u[u2l] = np.arange(u2l.shape[0], dtype=np.int64); tv2 = 5.0 / max(mh, 1e-12)
                _r3 = lambda r3: (lambda lr, prs: 1.0 if (len(prs) < 2 or lr.shape[0] == 0) else (lambda hus: (lambda li: _qg_lse_mean(-tv2 * (hus[0][0] * hus[0][1] + hus[1][0] * hus[1][1])) / li if li < -1e-12 else 1.0)(sum(map(lambda ch: _qg_lse_mean(-tv2 * ch[0] * ch[1]), hus))))(tuple(map(lambda ab: ((pref * pref) * (2.0 ** (-al * (ab[0] + ab[1]))), h2[r2u[(((1 << ab[1]) * (((1 << ab[0]) * lr - 1) // p) - 1) // p) % pm2]]), prs))))(lt[(lt % p3) == r3], a2_r3[r3])
                m2_th = round(min(map(_r3, r3s)), 4)
            mt_rat = dict(map(lambda tv: (str(int(tv)) if tv != t_star else "t_star", round(float(np.mean(np.exp(-tv * hb))) / max(float(np.interp(math.log10(max(tv, 1e-3)), lt_m, psi_mt[b])), 1e-300), 4)), (10.0, 100.0, 300.0, 1000.0, t_star)))
            return {"B": b, "n_st": int(lt.shape[0]), "min_h": round(mh, 6), "min_h_root": round(mh ** (1.0 / b), 5), "t_star": round(t_star, 1), "bulk_anchor": anc, "theta_K": th_tbl, "c_corr_5min_K2": c_corr_5, "theta_m2_K2_5min": m2_th, "phi_over_psi_mt": mt_rat, "closes_union_bound": bool(float(np.mean(np.exp(-t_star * hb))) * float(lt.shape[0]) < 1.0)}
        rows = list(map(_one_b, range(2, bmax + 1)))
        return {"regime": nm, "p": p, "alpha": al, "delta_star": round(d_star, 5), "max_anchor_t2": max(map(lambda r: float(r["bulk_anchor"]["2"]), rows)), "min_theta_all": min(map(lambda r: min(map(lambda tbl: min(tbl.values()), r["theta_K"].values())), rows)), "last_phi_mt_300": rows[-1]["phi_over_psi_mt"]["300"], "rows": rows}
    return {"regimes": list(map(_one_reg, specs))}

def _qg_g1c_zech_gauss(fast_mode: bool) -> Dict[str, object]:
    gs_cases = ((3, 2), (3, 3), (5, 2)) if fast_mode else ((3, 2), (3, 3), (3, 4), (5, 2), (5, 3))
    def _one_gs(pb: Tuple[int, int]) -> Dict[str, object]:
        p, b = pb; pm, pk, o1 = p ** b, p ** (b + 1), p ** b; phi = (p - 1) * (p ** (b - 1))
        pows = pow2_cycle_np(pm, phi); dl = np.full(pm, -1, dtype=np.int64); dl[pows] = np.arange(phi, dtype=np.int64)
        yc = reduce(lambda a, _i: np.concatenate((a, (a * int(pow(pow(2, p - 1, pk), len(a), pk))) % pk))[:o1], range(max(1, (o1 - 1).bit_length())), np.array([1], dtype=np.int64))[:o1]
        jv = np.arange(o1, dtype=np.int64); vj = jv[(jv % p) != 0]; kj = dl[((yc[vj] - 1) // p) % pm]
        x1s = np.arange(o1, dtype=np.int64); x1p = x1s[(x1s % p) != 0]; x2s = np.arange(phi, dtype=np.int64); x2p = x2s[(x2s % p) != 0]
        m_mat = np.abs(np.einsum("ij,jk->ik", np.exp(2j * math.pi * np.outer(x1p, vj) / float(o1)), np.exp(-2j * math.pi * np.outer(kj, x2p) / float(phi)), optimize=False)) / float(phi)
        pred = float(p) / (float(p - 1) * (float(p) ** (0.5 * b)))
        def _npb(kc: int) -> Dict[str, object]:
            st = p ** (b - kc); b1 = x1s[(x1s % st == 0) & ((x1s // st) % p != 0)][: min(16, o1)]; b2 = x2s[(x2s % st == 0) & ((x2s // st) % p != 0)][: min(16, phi)]
            return {"cond_exp": kc, "max_norm": 0.0 if (b1.size == 0 or b2.size == 0) else round(float((np.abs(np.einsum("ij,jk->ik", np.exp(2j * math.pi * np.outer(b1, vj) / float(o1)), np.exp(-2j * math.pi * np.outer(kj, b2) / float(phi)), optimize=False)) / float(phi)).max()), 6)}
        return {"p": p, "B": b, "pred": round(pred, 6), "max_err": float(np.max(np.abs(m_mat - pred))), "n_prim": int(x1p.size * x2p.size), "non_prim_blocks": list(map(_npb, range(1, b)))}
    disp_specs = (("p3_a1", 3, 1.0, 4), ("p5_twin", 5, 0.65091864, 3)) if fast_mode else (("p3_a1", 3, 1.0, 7), ("p3_a1", 3, 1.0, 8), ("p3_a1", 3, 1.0, 9), ("p3_a2", 3, 2.0, 7), ("p3_a2", 3, 2.0, 8), ("p5_twin", 5, 0.65091864, 5), ("p5_twin", 5, 0.65091864, 6), ("p5_a1", 5, 1.0, 5))
    def _spec_s(arr: "np.ndarray") -> Tuple[float, float]:
        ac = np.abs(np.fft.rfft(arr)[1:]) ** 2; tot = float(np.sum(ac))
        return (0.0, 0.0) if tot <= 1e-30 else (round(float(np.max(ac / tot)), 5), round(float(np.sum((ac / tot) ** 2)) * float(ac.shape[0]), 2))
    _hi_res = lambda arr, keys, mk: arr - (np.bincount(keys % mk, weights=arr, minlength=mk) / np.maximum(np.bincount(keys % mk, minlength=mk), 1))[keys % mk]
    def _one_d(sp: Tuple[str, int, float, int]) -> Dict[str, object]:
        nm, p, al, b = sp; lam = kirchhoff_lam(p, al); pk, pm = p ** (b + 1), p ** b; phi_k = (p - 1) * pm
        hs = reduce(lambda ac, lv: ac + (q1_fwd_step_np(p, lv, ac[-1], al, lam),), range(1, b + 2), (np.ones(1, dtype=np.float64),))
        lk = np.arange(pk, dtype=np.int64); lk = lk[(lk % p) != 0]; hk = hs[b + 1][lk]; hk = hk / float(np.mean(hk)); hm = np.zeros(pk); hm[lk] = hk
        lu = np.arange(pm, dtype=np.int64); lu = lu[(lu % p) != 0]; hu = hs[b][lu]; hu = hu / float(np.mean(hu)); hpm = np.zeros(pm); hpm[lu] = hu
        pw = pow2_cycle_np(pk, phi_k); fv = np.exp(-50.0 * hm[pw]); vm = ((pw - 1) % p == 0) & ((pw - 1) % (p * p) != 0)
        gv = np.zeros(phi_k); gv[vm] = np.exp(-50.0 * hpm[((pw[vm] - 1) // p) % pm]); ft_t, ft_i = _spec_s(fv); gt_t, gt_i = _spec_s(gv)
        rtu = np.full(pk, -1, dtype=np.int64); rtu[lk] = np.arange(lk.shape[0], dtype=np.int64); dls = (2, 6) if p == 3 else (4, 8)
        def _ov(pr: Tuple[float, int]) -> Dict[str, object]:
            qp, dl = pr; e_m = hk <= float(np.percentile(hk, qp)); mu = float(np.mean(e_m)); td = 1 << dl; sh = (td * lk + ((td - 1) // p)) % pk; ok = (sh % p) != 0
            ov = float(np.mean(e_m[ok] & e_m[rtu[sh[ok]]])); ft = np.abs(np.fft.rfft(e_m[rtu[pw]].astype(np.float64))[1:]) ** 2
            csh = float(np.sum(ft[(np.arange(1, ft.shape[0] + 1) % (p ** (b - 1))) == 0]) / max(float(np.sum(ft)), 1e-30))
            phi_gs = float(p) / (float(p - 1) * (float(p) ** (0.5 * b))); p_ub = mu * mu + mu * (1.0 - mu) * (csh + (1.0 - csh) * phi_gs)
            return {"pct": qp, "delta": dl, "mu": round(mu, 4), "ov_act": round(ov, 6), "mu_pow_105": round(mu ** 1.05, 6), "alpha_int": round(math.log(ov) / math.log(mu), 3) if ov > 0 else None, "coarse_e_share": round(csh, 4), "parseval_ub": round(p_ub, 6), "ub_beats_105": bool(p_ub <= (mu ** 1.05))}
        return {"regime": nm, "p": p, "alpha": al, "B": b, "F_raw": [ft_t, ft_i], "G_raw": [gt_t, gt_i], "F_hi_p2": list(_spec_s(_hi_res(fv, pw, p * p))), "G_hi_p2": list(_spec_s(_hi_res(gv, pw, p * p))), "F_hi_p3": list(_spec_s(_hi_res(fv, pw, p * p * p))), "G_hi_p3": list(_spec_s(_hi_res(gv, pw, p * p * p))), "top1_ratio_F_over_G": round(ft_t / max(gt_t, 1e-12), 3), "ipr_ratio_F_over_G": round(ft_i / max(gt_i, 1e-12), 3), "level_set_parseval": list(map(_ov, product((5.0, 10.0), dls)))}
    return {"gauss_matrix_checks": list(map(_one_gs, gs_cases)), "dispersion_rows": list(map(_one_d, disp_specs))}

def _qg_fwd_trunc_np(p: int, lvl: int, g_prev: "np.ndarray", alpha: float, lam: float, n_lim: int) -> "np.ndarray":
    pk, pm, q = p ** lvl, p ** (lvl - 1), 2.0 ** (-alpha); dl = (p - 1) * pm; cyc = pow2_cycle_np(pk, dl); r2c = (2 * cyc - 1) % pk
    out = np.zeros(pk); out[cyc] = solve_roll_cycle_np(np.where((r2c % p) == 0, (((float(p) / 2.0) ** alpha) / lam) * g_prev[(r2c // p) % pm], 0.0), q, -1, False, min(dl, n_lim))
    return out

def _qg_g1d_trunc_subifs(fast_mode: bool) -> Dict[str, object]:
    lc = kirchhoff_lam(3, 1.0); par_err = float(np.max(np.abs(q1_fwd_step_np(3, 2, q1_fwd_step_np(3, 1, np.ones(1), 1.0, lc), 1.0, lc) - _qg_fwd_trunc_np(3, 2, _qg_fwd_trunc_np(3, 1, np.ones(1), 1.0, lc, 110), 1.0, lc, 110))))
    specs = (("p3_a1", 3, 1.0, 6, 4), ("p3_a1", 3, 1.0, 12, 4), ("p5_twin", 5, 0.65091864, 12, 3)) if fast_mode else (("p3_a1", 3, 1.0, 6, 9), ("p3_a1", 3, 1.0, 8, 9), ("p3_a1", 3, 1.0, 12, 9), ("p3_a2", 3, 2.0, 12, 7), ("p5_twin", 5, 0.65091864, 12, 6), ("p5_twin", 5, 0.65091864, 16, 6), ("p5_twin", 5, 0.65091864, 20, 6), ("p5_a1", 5, 1.0, 20, 5))
    _r2 = lambda xs, ys: (lambda mx, my: (lambda sxy, sxx, syy: round((sxy * sxy) / (sxx * syy), 4) if (sxx > 0 and syy > 0) else 0.0)(sum(map(lambda xy: (xy[0] - mx) * (xy[1] - my), zip(xs, ys))), sum(map(lambda x: (x - mx) ** 2, xs)), sum(map(lambda y: (y - my) ** 2, ys))))(sum(xs) / len(xs), sum(ys) / len(ys))
    def _one(sp: Tuple[str, int, float, int, int]) -> Dict[str, object]:
        nm, p, al, nl, bmax = sp; lam = kirchhoff_lam(p, al); p2 = p * p; r0s = coprime_mod_p(p, 2)
        ai = dict(map(lambda kv: (kv[0], tuple(filter(lambda acu: acu[0] <= nl, kv[1]))), _qg_ai_p2(p, al, min(nl, 36 if p == 3 else 44)).items()))
        hs = reduce(lambda ac, lv: ac + (_qg_fwd_trunc_np(p, lv, ac[-1], al, lam, nl),), range(1, bmax + 2), (np.ones(1, dtype=np.float64),))
        def _ob(b: int) -> Dict[str, object]:
            pk, pm = p ** (b + 1), p ** b; lt = np.arange(pk, dtype=np.int64); lt = lt[(lt % p) != 0]; hb = hs[b + 1][lt]; hb = hb / max(float(np.mean(hb)), 1e-300); mh = float(hb.min())
            ul = np.arange(pm, dtype=np.int64); ul = ul[(ul % p) != 0]; hp = hs[b][ul]; hp = hp / max(float(np.mean(hp)), 1e-300); rtu = np.full(pm, -1, dtype=np.int64); rtu[ul] = np.arange(ul.shape[0], dtype=np.int64); tv = 5.0 / max(mh, 1e-12)
            _bq = lambda qv: round(_qg_lse_mean(-float(qv) * np.log(np.maximum(hb, 1e-300))) / (b * math.log(float(p))), 4)
            return {"B": b, "min_h": round(mh, 6), "beta1": _bq(1), "beta2": _bq(2), "th_K2": _qg_th_k(lt, hp, rtu, r0s, ai, p2, pm, tv, 2)[0], "th_K3": _qg_th_k(lt, hp, rtu, r0s, ai, p2, pm, tv, 3)[0]}
        rows = list(map(_ob, range(2, bmax + 1))); bs = tuple(map(lambda r: float(r["B"]), rows)); lm = tuple(map(lambda r: math.log(max(float(r["min_h"]), 1e-300)), rows))
        return {"regime": nm, "p": p, "alpha": al, "N": nl, "pow_r2": _r2(tuple(map(math.log, bs)), lm), "exp_r2": _r2(bs, lm), "last_min_h": rows[-1]["min_h"], "last_beta1": rows[-1]["beta1"], "min_th_K2": min(map(lambda r: float(r["th_K2"]), rows)), "rows": rows}
    return {"full_wrap_parity_err": par_err, "cases": list(map(_one, specs))}


__all__ = [
    "CordobaKakeyaTubeAnalyzer",
    "DisjointGeometryEmbedding",
    "HypercubePartitionAnalyzer",
    "random_matched_hypercube_partition",
]

# APAF Bioinformatics | disjoint_hypercube_kakeya_ops.py | Approved | 2026-12-25
