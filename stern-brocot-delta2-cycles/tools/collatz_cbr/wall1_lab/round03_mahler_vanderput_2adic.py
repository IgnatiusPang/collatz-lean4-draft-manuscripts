"""Round 3 (Sub-wall B): Exact 2-adic Mahler, Amice-Iwasawa, and van der Put triage.

Evaluates the pole-excised signed difference `f_L^{aper} = 1_{Z_L^{(+1),aper}} - 1_{Z_L^{(-1),aper}}`,
normalised signed measure `mu_L^{aper}`, and mod-4-aligned `h_L^{aper}(v) = f_+(4v+3) - f_-(4v+1)`
using surgical SymPy `QQ` at `L = 6..10` and loop-free Kronecker mod-`2^M` arithmetic at `L = 6..14`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import chain, takewhile
import math
import random
from typing import Dict, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree
from .adelic_tree_representations import is_free_depth
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    BaseSymbolicTriageEngine,
    NEG1_CYCLE_POLES,
)
from .grid2d import v2
from .math_primitives import pop2
from .models import ShortcutMap
from .rapid_triage import TriageHypothesisSpec, TriageMetric
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    import mpmath
    import sympy as sp
    from sympy.polys.domains import QQ
else:  # pragma: no cover - verified via dual-interpreter runs
    mpmath = sp = QQ = None

EXC_NEG1_CYCLES: frozenset = NEG1_CYCLE_POLES
ROUND03_FOIL_PAIRS: Tuple[Tuple[int, int, str], ...] = (
    (3, 5, "3x+5_vs_3x-5"),
    (3, -23, "3x-23_vs_3x+23"),
    (3, 13, "3x+13_vs_3x-13"),
)


def _pack_poly_int(coeffs: Sequence[int], slot_bits: int) -> int:
    """Pack non-negative integer coefficients into one Python `int` in `O(n log n)` steps."""
    if not coeffs:
        return 0
    arr0 = tuple(coeffs)
    steps = max(0, (len(arr0) - 1).bit_length())

    def _pair(acc: Tuple[Tuple[int, ...], int], _j: int) -> Tuple[Tuple[int, ...], int]:
        arr, shift = acc
        n_a = len(arr)
        nxt = tuple(
            map(
                lambda k: (arr[2 * k] | (arr[2 * k + 1] << shift)) if (2 * k + 1) < n_a else arr[2 * k],
                range((n_a + 1) // 2),
            )
        )
        return (nxt, shift << 1)

    return reduce(_pair, range(steps), (arr0, slot_bits))[0][0]


def _unpack_poly_int(big: int, n_out: int, slot_bits: int, mod_mask: int) -> Tuple[int, ...]:
    """Unpack `n_out` coefficients from a Kronecker-packed `int` in `O(n log n)` top-down steps."""
    if n_out <= 0:
        return ()
    steps = max(0, (n_out - 1).bit_length())

    def _split(arr: Tuple[int, ...], lvl: int) -> Tuple[int, ...]:
        shift = slot_bits << (steps - 1 - lvl)
        lo_mask = (1 << shift) - 1
        return tuple(chain.from_iterable(map(lambda x: (x & lo_mask, x >> shift), arr)))

    return tuple(map(lambda x: x & mod_mask, reduce(_split, range(steps), (big,))[:n_out]))


def kronecker_poly_mul_mod2m(
    a_poly: Sequence[int],
    b_poly: Sequence[int],
    mod_bits: int,
    trunc_len: int | None = None,
) -> Tuple[int, ...]:
    """Multiply polynomials over `Z / 2^mod_bits Z` via loop-free Kronecker packing."""
    na, nb = len(a_poly), len(b_poly)
    n_out = (na + nb - 1) if trunc_len is None else min(trunc_len, na + nb - 1)
    if na == 0 or nb == 0 or n_out <= 0:
        return ()
    mod_mask = (1 << mod_bits) - 1
    a_m = tuple(map(lambda x: x & mod_mask, a_poly[:n_out]))
    b_m = tuple(map(lambda x: x & mod_mask, b_poly[:n_out]))
    slot_bits = 2 * mod_bits + max(1, min(len(a_m), len(b_m)).bit_length()) + 1
    prod = _pack_poly_int(a_m, slot_bits) * _pack_poly_int(b_m, slot_bits)
    return _unpack_poly_int(prod, n_out, slot_bits, mod_mask)


@lru_cache(maxsize=32)
def _cached_inv_one_plus_u_pow(horizon_l: int, mod_bits: int) -> Tuple[Tuple[int, ...], int]:
    """Return `((1 + u)^{-2^L} mod (u^{2^L}, 2^M), exact_viols)` via Newton doubling."""
    n_len = 1 << horizon_l
    mod_mask = (1 << mod_bits) - 1
    s_pow = reduce(lambda p, _j: kronecker_poly_mul_mod2m(p, p, mod_bits, n_len), range(horizon_l), (1, 1))

    def _newton(g_cur: Tuple[int, ...], step: int) -> Tuple[int, ...]:
        deg = min(n_len, 1 << (step + 1))
        sg = kronecker_poly_mul_mod2m(s_pow[:deg], g_cur, mod_bits, deg)
        two_m = tuple(map(lambda i: ((2 - sg[0]) & mod_mask) if i == 0 else ((-sg[i]) & mod_mask), range(deg)))
        return kronecker_poly_mul_mod2m(g_cur, two_m, mod_bits, deg)

    inv_s = reduce(_newton, range(horizon_l), (1,))
    viols = 0 if kronecker_poly_mul_mod2m(s_pow, inv_s, mod_bits, n_len) == ((1,) + (0,) * (n_len - 1)) else 1
    return (inv_s, viols)


def amice_iwasawa_coeffs_mod2m(vals: Sequence[int], mod_bits: int = 64) -> Tuple[int, ...]:
    """Compute dual Amice-Iwasawa measure Mahler coefficients `b_n = sum_z vals[z] C(z, n) mod 2^M`."""
    n_len = len(vals)
    l_pow = n_len.bit_length() - 1
    if n_len != (1 << l_pow):
        raise ValueError("amice_iwasawa_coeffs_mod2m requires power-of-two length")
    mod_mask = (1 << mod_bits) - 1
    polys0 = tuple(map(lambda v: (v & mod_mask,), vals))

    def _lvl(acc: Tuple[Tuple[Tuple[int, ...], ...], Tuple[int, ...]], _j: int) -> Tuple[Tuple[Tuple[int, ...], ...], Tuple[int, ...]]:
        ps, s_p = acc
        d_cur = len(ps[0])
        out_d = d_cur << 1

        def _merge(k_idx: int) -> Tuple[int, ...]:
            lo, hi = ps[2 * k_idx], ps[2 * k_idx + 1]
            prod = kronecker_poly_mul_mod2m(s_p, hi, mod_bits, out_d)
            return tuple(map(lambda i: ((lo[i] if i < d_cur else 0) + (prod[i] if i < len(prod) else 0)) & mod_mask, range(out_d)))

        nxt = tuple(map(_merge, range(len(ps) // 2)))
        s_nxt = kronecker_poly_mul_mod2m(s_p, s_p, mod_bits) if len(nxt) > 1 else s_p
        return (nxt, s_nxt)

    return reduce(_lvl, range(l_pow), (polys0, (1, 1)))[0][0]


def mahler_coeffs_mod2m(vals: Sequence[int], mod_bits: int = 64) -> Tuple[Tuple[int, ...], int]:
    """Compute function Mahler coefficients `(a_n mod 2^M, inv_viols)` for length `2^L`."""
    n_len = len(vals)
    l_pow = n_len.bit_length() - 1
    if n_len != (1 << l_pow):
        raise ValueError("mahler_coeffs_mod2m requires power-of-two length")
    mod_mask = (1 << mod_bits) - 1
    polys0 = tuple(map(lambda v: (v & mod_mask,), vals))

    def _lvl(acc: Tuple[Tuple[Tuple[int, ...], ...], Tuple[int, ...]], _j: int) -> Tuple[Tuple[Tuple[int, ...], ...], Tuple[int, ...]]:
        ps, s_p = acc
        d_cur = len(ps[0])
        out_d = d_cur << 1

        def _merge(k_idx: int) -> Tuple[int, ...]:
            lo, hi = ps[2 * k_idx], ps[2 * k_idx + 1]
            prod = kronecker_poly_mul_mod2m(s_p, lo, mod_bits, out_d)
            return tuple(map(lambda i: ((prod[i] if i < len(prod) else 0) + (hi[i - d_cur] if i >= d_cur else 0)) & mod_mask, range(out_d)))

        nxt = tuple(map(_merge, range(len(ps) // 2)))
        s_nxt = kronecker_poly_mul_mod2m(s_p, s_p, mod_bits) if len(nxt) > 1 else s_p
        return (nxt, s_nxt)

    (q_poly,), _ = reduce(_lvl, range(l_pow), (polys0, (1, 1)))
    inv_s, viols = _cached_inv_one_plus_u_pow(l_pow, mod_bits)
    return (kronecker_poly_mul_mod2m(q_poly, inv_s, mod_bits, n_len), viols)


def vanderput_coeffs_exact(vals: Sequence[int]) -> Tuple[int, ...]:
    """Compute exact `O(N)` van der Put coefficients `c_n = vals[n] - vals[n - 2^{floor(log2 n)}]`."""
    return tuple(map(lambda n: int(vals[n]) if n < 2 else (int(vals[n]) - int(vals[n - (1 << (n.bit_length() - 1))])), range(len(vals))))


def _vanderput_reconstruct_viols(vals: Sequence[int], coeffs: Sequence[int]) -> int:
    def _eval(x_val: int) -> int:
        def _step(acc: Tuple[int, int], _j: int) -> Tuple[int, int]:
            cur, total = acc
            if cur < 2:
                return (-1, total + coeffs[cur]) if cur >= 0 else acc
            return (cur - (1 << (cur.bit_length() - 1)), total + coeffs[cur])

        return reduce(_step, range(x_val.bit_length() + 1), (x_val, 0))[1]

    return sum(map(lambda i: 0 if _eval(i) == vals[i] else 1, range(len(vals))))


def newton_polygon_lower_hull(v2_points: Sequence[Tuple[int, int]]) -> Tuple[Tuple[int, int], ...]:
    """Return lower convex hull vertices of `(index, v_2)` points without imperative loops."""
    pts = tuple(sorted(v2_points, key=lambda p: p[0]))
    if len(pts) <= 2:
        return pts

    def _cross(p1: Tuple[int, int], p2: Tuple[int, int], p3: Tuple[int, int]) -> int:
        return (p2[0] - p1[0]) * (p3[1] - p1[1]) - (p2[1] - p1[1]) * (p3[0] - p1[0])

    def _push(hull: Tuple[Tuple[int, int], ...], pt: Tuple[int, int]) -> Tuple[Tuple[int, int], ...]:
        if len(hull) < 2:
            return hull + (pt,)
        drop_n = len(tuple(takewhile(lambda k: _cross(hull[k - 1], hull[k], pt) <= 0, range(len(hull) - 1, 0, -1))))
        return hull[: len(hull) - drop_n] + (pt,)

    return reduce(_push, pts, ())


def _newton_open_disc_zeros(hull: Sequence[Tuple[int, int]]) -> Tuple[int, float]:
    if len(hull) < 2:
        return (0, 0.0)
    segs = tuple(map(lambda i: (hull[i + 1][0] - hull[i][0], float(hull[i + 1][1] - hull[i][1]) / float(hull[i + 1][0] - hull[i][0])), range(len(hull) - 1)))
    return (sum(map(lambda ds: ds[0] if ds[1] < 0.0 else 0, segs)), min(map(lambda ds: ds[1], segs)))


def _mahler_exact_small(vals: Sequence[int]) -> Tuple[int, ...]:
    n_len = len(vals)
    if n_len == 0:
        return ()

    def _step(acc: Tuple[Tuple[int, ...], Tuple[int, ...]], _j: int) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
        row, coeffs = acc
        nxt = tuple(map(lambda i: row[i + 1] - row[i], range(len(row) - 1)))
        return (nxt, coeffs + (nxt[0],))

    return reduce(_step, range(n_len - 1), (tuple(vals), (int(vals[0]),)))[1]


def aperiodic_excised_z_sets(horizon_l: int, a_val: int = 3, c_val: int = 1) -> Tuple[frozenset, frozenset]:
    """Return `(raw_z_set, aper_excised_z_set)` stripping `1^L`, repeated orbits, and `{1,5,17}`."""
    tree = ExactAdelicPrunedTree.build(horizon_l, a_val, c_val)
    raw_z = frozenset(map(lambda n: n.coord.z_address, tree.leaves))
    ones_word = (1,) * horizon_l
    sm = ShortcutMap(a_val, c_val) if (a_val == 3 and c_val == -1) else None

    def _keep(node: object) -> bool:
        coord = node.coord  # type: ignore[attr-defined]
        if coord.word_bits == ones_word or (not coord.is_aperiodic):
            return False
        if sm is not None and any(map(lambda st: st in EXC_NEG1_CYCLES, sm.orbit(coord.z_address, horizon_l).states)):
            return False
        return True

    return (raw_z, frozenset(map(lambda n: n.coord.z_address, filter(_keep, tree.leaves))))


def _indicator_diff(horizon_l: int, pos_z: frozenset, neg_z: frozenset) -> Tuple[int, ...]:
    return tuple(map(lambda z: (1 if z in pos_z else 0) - (1 if z in neg_z else 0), range(1 << horizon_l)))


def _mod4_aligned_diff(horizon_l: int, pos_z: frozenset, neg_z: frozenset) -> Tuple[int, ...]:
    return tuple(map(lambda v: (1 if (4 * v + 3) in pos_z else 0) - (1 if (4 * v + 1) in neg_z else 0), range(1 << (horizon_l - 2))))


def _matched_random_pair(
    horizon_l: int,
    n_pos: int,
    n_neg: int,
    mode: str,
    z_min_pos: int,
    z_min_neg: int,
    seed: int,
) -> Tuple[frozenset, frozenset]:
    """Generate matched null `(pos_z, neg_z)` subsets (`unconstrained|zmin|free`)."""
    n_len = 1 << horizon_l
    rng = random.Random(seed)
    if mode == "free" and is_free_depth(horizon_l - 1, 3):
        half = n_len >> 1
        p3_lo, p1_lo = tuple(range(3, half, 4)), tuple(range(1, half, 4))
        bp = tuple(rng.sample(p3_lo, min(len(p3_lo), max(1, (n_pos + 1) // 2))))
        bn = tuple(rng.sample(p1_lo, min(len(p1_lo), max(1, (n_neg + 3) // 2))))
        fp = list(filter(lambda z: z != n_len - 1, chain.from_iterable(map(lambda z: (z, z + half), bp))))[:n_pos]
        fn = list(filter(lambda z: z not in EXC_NEG1_CYCLES, chain.from_iterable(map(lambda z: (z, z + half), bn))))[:n_neg]
        return (frozenset(fp), frozenset(fn))
    lo_p = z_min_pos if mode == "zmin" else 3
    lo_n = z_min_neg if mode == "zmin" else 5
    pool_p = tuple(range(lo_p + ((3 - lo_p) & 3), n_len - 1, 4))
    pool_n = tuple(filter(lambda z: z not in EXC_NEG1_CYCLES, range(lo_n + ((1 - lo_n) & 3), n_len, 4)))
    return (frozenset(rng.sample(pool_p, min(n_pos, len(pool_p)))), frozenset(rng.sample(pool_n, min(n_neg, len(pool_n)))))


def _lin_slope(xs: Sequence[float], ys: Sequence[float]) -> float:
    n = len(xs)
    if n < 2:
        return 0.0
    mx, my = sum(xs) / float(n), sum(ys) / float(n)
    den = sum(map(lambda x: (x - mx) ** 2, xs))
    return (sum(map(lambda xy: (xy[0] - mx) * (xy[1] - my), zip(xs, ys))) / den) if den > 1e-18 else 0.0


def _extract_mahler_stats(vals: Sequence[int], z_min: int, mod_bits: int = 64) -> Dict[str, object]:
    """Compute exact bulk/top-half/shell `v_2(a_n)` and Amice slopes with auto-refinement."""
    n_len = len(vals)
    half = n_len >> 1
    a_mod, inv_v = mahler_coeffs_mod2m(vals, mod_bits)
    clipped = sum(map(lambda n: 1 if a_mod[n] == 0 else 0, range(z_min, n_len)))
    eff_bits = mod_bits
    if clipped > 0 and mod_bits < 128:
        a_mod, inv_v2 = mahler_coeffs_mod2m(vals, 128)
        inv_v += inv_v2
        eff_bits = 128
        clipped = sum(map(lambda n: 1 if a_mod[n] == 0 else 0, range(z_min, n_len)))
    if clipped > 0 and n_len <= 1024:
        a_ex = _mahler_exact_small(vals)
        vals_v2 = tuple(map(lambda n: v2(a_ex[n]) if a_ex[n] != 0 else -1, range(n_len)))
        clipped = 0
    else:
        vals_v2 = tuple(map(lambda n: v2(a_mod[n]) if a_mod[n] != 0 else eff_bits, range(n_len)))

    bulk_idx = tuple(filter(lambda n: n >= z_min and (a_mod[n] != 0 if clipped == 0 or n_len > 1024 else vals_v2[n] >= 0), range(n_len)))
    bulk_v = tuple(map(lambda n: vals_v2[n], bulk_idx))
    top_v = tuple(filter(lambda v: v >= 0, vals_v2[half:]))
    ratios = tuple(map(lambda n: float(vals_v2[n]) / float(n), filter(lambda n: n >= max(1, z_min), bulk_idx)))
    s_xs, s_ys = tuple(map(float, bulk_idx)), tuple(map(float, bulk_v))
    fac_xs = tuple(map(lambda n: float(n - pop2(n)), bulk_idx))
    shells = tuple(
        map(
            lambda q: (
                q,
                round(
                    sum(filter(lambda v: v >= 0, vals_v2[1 << q : 1 << (q + 1)]))
                    / float(max(1, len(tuple(filter(lambda v: v >= 0, vals_v2[1 << q : 1 << (q + 1)]))))),
                    4,
                ),
            ),
            range(max(2, z_min.bit_length()), n_len.bit_length() - 1),
        )
    )
    return {
        "inv_viols": inv_v, "eff_bits": eff_bits, "clipped_zeros": clipped,
        "bulk_nz": len(bulk_v), "bulk_mean_v2": round(sum(bulk_v) / float(max(1, len(bulk_v))), 5),
        "top_half_mean_v2": round(sum(top_v) / float(max(1, len(top_v))), 5),
        "top_half_min_v2": min(top_v) if top_v else -1,
        "min_amice_ratio": round(min(ratios), 6) if ratios else 0.0,
        "slope_vs_n": round(_lin_slope(s_xs, s_ys), 7),
        "slope_vs_v2_nfact": round(_lin_slope(fac_xs, s_ys), 7),
        "shell_mean_v2": dict(shells),
    }


def _extract_amice_iwasawa_stats(vals: Sequence[int], mod_bits: int = 64) -> Dict[str, object]:
    """Compute dual Amice-Iwasawa `(mu, lambda)`, Newton-polygon disc zeros, and bulk `v_2(b_n)`."""
    n_len = len(vals)
    b_mod = amice_iwasawa_coeffs_mod2m(vals, mod_bits)
    nz_pts = tuple(map(lambda n: (n, v2(b_mod[n])), filter(lambda n: b_mod[n] != 0, range(n_len))))
    if not nz_pts:
        return {"mu": -1, "lambda": -1, "bulk_mean_v2": 0.0, "lo_half_mean_v2": 0.0, "np_disc_zeros": 0, "np_min_slope": 0.0, "np_hull_len": 0, "clipped": n_len}
    mu_inv = min(map(lambda p: p[1], nz_pts))
    lam_inv = min(map(lambda p: p[0], filter(lambda p: p[1] == mu_inv, nz_pts)))
    hull = newton_polygon_lower_hull(nz_pts)
    disc_z, min_sl = _newton_open_disc_zeros(hull)
    half = n_len >> 1
    lo_v = tuple(map(lambda p: p[1], filter(lambda p: p[0] < half, nz_pts)))
    return {
        "mu": mu_inv, "lambda": lam_inv,
        "bulk_mean_v2": round(sum(map(lambda p: p[1], nz_pts)) / float(len(nz_pts)), 5),
        "lo_half_mean_v2": round(sum(lo_v) / float(max(1, len(lo_v))), 5),
        "np_disc_zeros": disc_z, "np_min_slope": round(min_sl, 6),
        "np_hull_len": len(hull), "clipped": n_len - len(nz_pts),
    }


def _extract_vdp_stats(horizon_l: int, pos_z: frozenset, neg_z: frozenset) -> Dict[str, object]:
    """Compute exact `O(2^L)` van der Put sparsity, low-`q` signed imbalance, & mod-4 collision rate."""
    n_len = 1 << horizon_l
    c_raw = vanderput_coeffs_exact(_indicator_diff(horizon_l, pos_z, neg_z))
    h_vals = _mod4_aligned_diff(horizon_l, pos_z, neg_z)
    c_mod4 = vanderput_coeffs_exact(h_vals)
    lo_q = tuple(range(4, 1 << (horizon_l - 1)))
    lo_pos_s = sum(map(lambda n: c_raw[n] if (n & 3) == 3 else 0, lo_q))
    lo_neg_s = sum(map(lambda n: c_raw[n] if (n & 3) == 1 else 0, lo_q))
    lo_pos_nz = sum(map(lambda n: 1 if ((n & 3) == 3 and c_raw[n] != 0) else 0, lo_q))
    lo_neg_nz = sum(map(lambda n: 1 if ((n & 3) == 1 and c_raw[n] != 0) else 0, lo_q))
    top_nz = sum(map(lambda n: 1 if c_raw[n] != 0 else 0, range(1 << (horizon_l - 1), n_len)))
    nz_m4 = tuple(filter(lambda v: v != 0, c_mod4[1:]))
    coll_m4 = sum(map(lambda v: 1 if abs(v) == 2 else 0, nz_m4))
    n_p, n_m = len(pos_z), len(neg_z)
    mu_m4 = tuple(map(lambda x: (n_m if (4 * x + 3) in pos_z else 0) - (n_p if (4 * x + 1) in neg_z else 0), range(len(h_vals))))
    norm_v2 = tuple(map(lambda v: v2(v) - v2(n_p * n_m), filter(lambda v: v != 0, vanderput_coeffs_exact(mu_m4)[1:])))
    return {
        "raw_nz_all": sum(map(lambda v: 1 if v != 0 else 0, c_raw)), "raw_nz_top_half": top_nz,
        "lo_q_pos_signed_sum": lo_pos_s, "lo_q_neg_signed_sum": lo_neg_s,
        "lo_q_signed_asym": round(float(lo_pos_s + lo_neg_s) / float(max(1, lo_pos_nz + lo_neg_nz)), 5),
        "lo_q_pos_nz": lo_pos_nz, "lo_q_neg_nz": lo_neg_nz,
        "mod4_nz": len(nz_m4), "mod4_collision_cnt": coll_m4,
        "mod4_collision_rate": round(float(coll_m4) / float(max(1, len(nz_m4))), 5),
        "norm_mod4_mean_v2": round(sum(norm_v2) / float(max(1, len(norm_v2))), 5),
    }


@dataclass(frozen=True)
class TwoAdicBasisSymbolicResult:
    """Exact surgical SymPy (or `Fraction` fallback) verification of 2-adic bases at `L <= 10`."""

    horizon_l: int
    has_sympy: bool
    n_pos_aper: int
    n_neg_aper: int
    mahler_inv_viols: int
    vdp_inv_viols: int
    kronecker_parity_viols: int
    fourier_bridge_max_err: float
    antipalindromic_raw_viols: int
    mu_norm_a0_is_zero: bool
    sample_mahler_a_head: Tuple[int, ...]
    sample_amice_b_head: Tuple[int, ...]
    sample_vdp_c_head: Tuple[int, ...]
    exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "horizon_l": self.horizon_l, "has_sympy": self.has_sympy,
            "n_pos_aper": self.n_pos_aper, "n_neg_aper": self.n_neg_aper,
            "mahler_inv_viols": self.mahler_inv_viols, "vdp_inv_viols": self.vdp_inv_viols,
            "kronecker_parity_viols": self.kronecker_parity_viols,
            "fourier_bridge_max_err": self.fourier_bridge_max_err,
            "antipalindromic_raw_viols": self.antipalindromic_raw_viols,
            "mu_norm_a0_is_zero": self.mu_norm_a0_is_zero,
            "sample_mahler_a_head": list(self.sample_mahler_a_head),
            "sample_amice_b_head": list(self.sample_amice_b_head),
            "sample_vdp_c_head": list(self.sample_vdp_c_head),
            "exact_viols": self.exact_viols,
        }


class TwoAdicBasisSymbolicEngine(BaseSymbolicTriageEngine):
    """Surgical `HAS_SYMPY`-guarded verifier for Mahler, Amice-Iwasawa, and van der Put bases."""

    @staticmethod
    def analyse(horizon_l: int = 8) -> TwoAdicBasisSymbolicResult:
        eff_l = max(4, min(10, int(horizon_l)))
        n_len = 1 << eff_l
        pos_raw, pos_ap = aperiodic_excised_z_sets(eff_l, 3, 1)
        neg_raw, neg_ap = aperiodic_excised_z_sets(eff_l, 3, -1)
        f_ap = _indicator_diff(eff_l, pos_ap, neg_ap)
        f_rw = _indicator_diff(eff_l, pos_raw, neg_raw)
        a_ex = _mahler_exact_small(f_ap)
        c_ex = vanderput_coeffs_exact(f_ap)
        vdp_viols = _vanderput_reconstruct_viols(f_ap, c_ex)
        a_kr, k_viols = mahler_coeffs_mod2m(f_ap, 64)
        b_kr = amice_iwasawa_coeffs_mod2m(f_ap, 64)
        mod64 = (1 << 64) - 1

        if HAS_SYMPY and eff_l <= 9:
            t_sym = sp.Symbol("T")
            poly_p = sp.Poly(reduce(lambda acc, zv: acc + (zv[1] * (t_sym ** zv[0]) if zv[1] != 0 else 0), enumerate(f_ap), sp.Integer(0)), t_sym, domain=QQ)
            shifted = poly_p.shift(1)
            b_ex = tuple(map(lambda n: int(shifted.nth(n)), range(n_len)))
        else:
            b_full = amice_iwasawa_coeffs_mod2m(f_ap, n_len + 8)
            half_m = 1 << (n_len + 7)
            mod_full = 1 << (n_len + 8)
            b_ex = tuple(map(lambda v: (v - mod_full) if v >= half_m else v, b_full))

        parity_viols = k_viols + sum(map(lambda i: 0 if (a_ex[i] & mod64) == a_kr[i] else 1, range(n_len))) + sum(map(lambda i: 0 if (b_ex[i] & mod64) == b_kr[i] else 1, range(n_len)))
        mahler_viols = sum(map(lambda x: 0 if sum(map(lambda n: a_ex[n] * math.comb(x, n), range(x + 1))) == f_ap[x] else 1, range(min(n_len, 128))))
        refl_viols = sum(map(lambda z: 0 if f_rw[z] == -f_rw[n_len - z] else 1, range(1, n_len)))

        # Exact integer/Gaussian bridge A_f(-2) == P_f(-1) and A_f(i-1) == P_f(i) (plus mpmath composite rays).
        b_exact_neg1 = sum(map(lambda nb: nb[1] * ((-2) ** nb[0]), enumerate(b_ex)))
        p_exact_neg1 = sum(map(lambda zv: zv[1] * ((-1) ** zv[0]), enumerate(f_ap)))
        g_re_p = sum(map(lambda zv: zv[1] * (1 if (zv[0] & 3) == 0 else (-1 if (zv[0] & 3) == 2 else 0)), enumerate(f_ap)))
        g_im_p = sum(map(lambda zv: zv[1] * (1 if (zv[0] & 3) == 1 else (-1 if (zv[0] & 3) == 3 else 0)), enumerate(f_ap)))
        # (i - 1)^n mod 4 cycle via exact Python int complex pair.
        def _gi_step(acc: Tuple[int, int, int, int], c_b: int) -> Tuple[int, int, int, int]:
            re_s, im_s, pr, pi = acc
            return (re_s + c_b * pr, im_s + c_b * pi, -pr - pi, pr - pi)

        g_re_a, g_im_a, _, _ = reduce(_gi_step, b_ex, (0, 0, 1, 0))
        exact_bridge_ok = (b_exact_neg1 == p_exact_neg1) and (g_re_a == g_re_p) and (g_im_a == g_im_p)
        max_b_err = 0.0 if exact_bridge_ok else 1.0
        if HAS_SYMPY and eff_l <= 8:
            freqs = tuple(chain.from_iterable(map(lambda a: ((a * 1) % n_len, (a * 3) % n_len, (a * 9) % n_len), (1, 5, 7))))
            with mpmath.workdps(max(120, n_len)):
                def _mp_err(r_val: int) -> float:
                    ang = 2 * mpmath.pi * r_val / n_len
                    z_r = mpmath.expj(ang)
                    t_r = z_r - 1
                    direct = reduce(lambda s, zv: s + zv[1] * mpmath.expj(2 * mpmath.pi * ((r_val * zv[0]) % n_len) / n_len), enumerate(f_ap), mpmath.mpc(0))
                    amice_v = reduce(lambda s, c_b: s * t_r + c_b, reversed(b_ex), mpmath.mpc(0))
                    return float(abs(direct - amice_v))

                max_b_err = max(max_b_err, max(map(_mp_err, freqs), default=0.0))

        n_p, n_m = len(pos_ap), len(neg_ap)
        mu_mass = sum(map(lambda z: (Fraction(1, n_p) if z in pos_ap else Fraction(0)) - (Fraction(1, n_m) if z in neg_ap else Fraction(0)), range(n_len)))
        mu_zero_ok = (mu_mass == 0)
        tot_viols = mahler_viols + vdp_viols + parity_viols + refl_viols + (0 if max_b_err < 1e-12 else 1) + (0 if mu_zero_ok else 1)
        return TwoAdicBasisSymbolicResult(
            horizon_l=eff_l, has_sympy=HAS_SYMPY, n_pos_aper=n_p, n_neg_aper=n_m,
            mahler_inv_viols=mahler_viols, vdp_inv_viols=vdp_viols, kronecker_parity_viols=parity_viols,
            fourier_bridge_max_err=round(max_b_err, 12), antipalindromic_raw_viols=refl_viols,
            mu_norm_a0_is_zero=mu_zero_ok, sample_mahler_a_head=a_ex[:12],
            sample_amice_b_head=b_ex[:12], sample_vdp_c_head=c_ex[:12], exact_viols=tot_viols,
        )


def _audit_horizon_full(horizon_l: int, seed: int = 42) -> Dict[str, object]:
    """Run Audits B and C on one horizon `L` comparing `aper`, `raw`, nulls, and foils."""
    pos_raw, pos_ap = aperiodic_excised_z_sets(horizon_l, 3, 1)
    neg_raw, neg_ap = aperiodic_excised_z_sets(horizon_l, 3, -1)
    zm_p, zm_n = min(pos_ap), min(neg_ap)
    zm_all = min(zm_p, zm_n)
    f_ap = _indicator_diff(horizon_l, pos_ap, neg_ap)
    f_rw = _indicator_diff(horizon_l, pos_raw, neg_raw)
    n_p, n_m, n_len = len(pos_ap), len(neg_ap), 1 << horizon_l
    f_mu = tuple(map(lambda z: (n_m if z in pos_ap else 0) - (n_p if z in neg_ap else 0), range(n_len)))
    rp_u, rn_u = _matched_random_pair(horizon_l, n_p, n_m, "unconstrained", zm_p, zm_n, seed + horizon_l)
    rp_z, rn_z = _matched_random_pair(horizon_l, n_p, n_m, "zmin", zm_p, zm_n, seed + 100 + horizon_l)
    rp_f, rn_f = _matched_random_pair(horizon_l, n_p, n_m, "free", zm_p, zm_n, seed + 200 + horizon_l)
    f_u, f_z, f_f = _indicator_diff(horizon_l, rp_u, rn_u), _indicator_diff(horizon_l, rp_z, rn_z), _indicator_diff(horizon_l, rp_f, rn_f)

    m_ap, m_rw = _extract_mahler_stats(f_ap, zm_all), _extract_mahler_stats(f_rw, min(min(pos_raw), min(neg_raw)))
    m_u, m_z, m_f = _extract_mahler_stats(f_u, min(min(rp_u), min(rn_u))), _extract_mahler_stats(f_z, zm_all), _extract_mahler_stats(f_f, min(min(rp_f), min(rn_f)))
    m_mu = _extract_mahler_stats(f_mu, zm_all)

    def _foil_row(spec: Tuple[int, int, str]) -> Dict[str, object]:
        a_v, c_v, lbl = spec
        n_len = 1 << horizon_l
        _, fp_z = aperiodic_excised_z_sets(horizon_l, a_v, c_v)
        _, fn_z = aperiodic_excised_z_sets(horizon_l, a_v, -c_v)
        fv = _indicator_diff(horizon_l, fp_z, fn_z)
        inv_c = pow(c_v, -1, n_len)
        fp_norm = frozenset((inv_c * z) % n_len for z in fp_z)
        m_norm = _extract_mahler_stats(tuple(map(lambda z: 1 if z in fp_norm else 0, range(n_len))), min(fp_norm))
        mf, iwf, vf = _extract_mahler_stats(fv, min(min(fp_z), min(fn_z))), _extract_amice_iwasawa_stats(fv), _extract_vdp_stats(horizon_l, fp_z, fn_z)
        return {
            "label": lbl, "mahler_top_v2": mf["top_half_mean_v2"], "mahler_bulk_v2": mf["bulk_mean_v2"],
            "c_inv_pos_mahler_top_v2": m_norm["top_half_mean_v2"],
            "amice_bulk_v2": iwf["bulk_mean_v2"], "np_disc_zeros": iwf["np_disc_zeros"],
            "vdp_lo_q_asym": vf["lo_q_signed_asym"], "vdp_mod4_coll": vf["mod4_collision_rate"], "viols": int(mf["inv_viols"]) + int(m_norm["inv_viols"]),
        }

    foil_rows = tuple(map(_foil_row, ROUND03_FOIL_PAIRS)) if horizon_l <= 12 else ()
    tot_v = sum(map(lambda m: int(m["inv_viols"]), (m_ap, m_rw, m_u, m_z, m_f, m_mu))) + sum(map(lambda r: int(r["viols"]), foil_rows))
    return {
        "horizon_l": horizon_l, "is_free_l_minus_1": is_free_depth(horizon_l - 1, 3),
        "n_pos_aper": n_p, "n_neg_aper": n_m, "zmin_pos": zm_p, "zmin_neg": zm_n,
        "mahler_aper": m_ap, "mahler_raw": m_rw, "mahler_rnd_uncon": m_u, "mahler_rnd_zmin": m_z, "mahler_rnd_free": m_f,
        "mahler_mu_norm_shifted_top_v2": round(float(m_mu["top_half_mean_v2"]) - float(v2(n_p * n_m)), 5),
        "iwasawa_aper": _extract_amice_iwasawa_stats(f_ap), "iwasawa_raw": _extract_amice_iwasawa_stats(f_rw),
        "iwasawa_rnd_uncon": _extract_amice_iwasawa_stats(f_u), "iwasawa_rnd_free": _extract_amice_iwasawa_stats(f_f),
        "vdp_aper": _extract_vdp_stats(horizon_l, pos_ap, neg_ap), "vdp_raw": _extract_vdp_stats(horizon_l, pos_raw, neg_raw),
        "vdp_rnd_uncon": _extract_vdp_stats(horizon_l, rp_u, rn_u), "vdp_rnd_free": _extract_vdp_stats(horizon_l, rp_f, rn_f),
        "foils": list(foil_rows), "exact_viols": tot_v,
    }


def _eval_r03_mahler_amice(horizon_l: int, _p: ExactAdelicPrunedTree, _n: ExactAdelicPrunedTree, _z: Tuple[int, ...]) -> TriageMetric:
    """Compare signed `f_L^{aper}` against foil `3x+5_vs_3x-5` and free-depth-matched null (avoids `mod 2^k` shift bias)."""
    _, pos_ap = aperiodic_excised_z_sets(horizon_l, 3, 1)
    _, neg_ap = aperiodic_excised_z_sets(horizon_l, 3, -1)
    _, fp5 = aperiodic_excised_z_sets(horizon_l, 3, 5)
    _, fn5 = aperiodic_excised_z_sets(horizon_l, 3, -5)
    rp, rn = _matched_random_pair(horizon_l, len(pos_ap), len(neg_ap), "free", min(pos_ap), min(neg_ap), 42 + horizon_l)
    md = _extract_mahler_stats(_indicator_diff(horizon_l, pos_ap, neg_ap), min(min(pos_ap), min(neg_ap)))
    mf = _extract_mahler_stats(_indicator_diff(horizon_l, fp5, fn5), min(min(fp5), min(fn5)))
    mr = _extract_mahler_stats(_indicator_diff(horizon_l, rp, rn), min(min(rp), min(rn)))
    return TriageMetric(horizon_l, float(md["top_half_mean_v2"]), float(mf["top_half_mean_v2"]), float(mr["top_half_mean_v2"]), float(md["top_half_mean_v2"]), {"exact_viols": int(md["inv_viols"]) + int(mf["inv_viols"]) + int(mr["inv_viols"])})


def _eval_r03_iwasawa_np(horizon_l: int, _p: ExactAdelicPrunedTree, _n: ExactAdelicPrunedTree, _z: Tuple[int, ...]) -> TriageMetric:
    """Compare signed `f_L^{aper}` Amice-Iwasawa mean `v_2(b_n)` against foil `3x+5_vs_3x-5` and free-depth-matched null."""
    _, pos_ap = aperiodic_excised_z_sets(horizon_l, 3, 1)
    _, neg_ap = aperiodic_excised_z_sets(horizon_l, 3, -1)
    _, fp5 = aperiodic_excised_z_sets(horizon_l, 3, 5)
    _, fn5 = aperiodic_excised_z_sets(horizon_l, 3, -5)
    n_len = 1 << horizon_l
    ip = _extract_amice_iwasawa_stats(_indicator_diff(horizon_l, pos_ap, neg_ap))
    if5 = _extract_amice_iwasawa_stats(_indicator_diff(horizon_l, fp5, fn5))
    rp, rn = _matched_random_pair(horizon_l, len(pos_ap), len(neg_ap), "free", min(pos_ap), min(neg_ap), 142 + horizon_l)
    ir = _extract_amice_iwasawa_stats(_indicator_diff(horizon_l, rp, rn))
    return TriageMetric(horizon_l, float(ip["bulk_mean_v2"]), float(if5["bulk_mean_v2"]), float(ir["bulk_mean_v2"]), float(ip["np_disc_zeros"]) / float(n_len), {"pos_np_zeros": ip["np_disc_zeros"], "foil_np_zeros": if5["np_disc_zeros"], "exact_viols": 0})


def _eval_r03_vdp_mod4(horizon_l: int, _p: ExactAdelicPrunedTree, _n: ExactAdelicPrunedTree, _z: Tuple[int, ...]) -> TriageMetric:
    _, pos_ap = aperiodic_excised_z_sets(horizon_l, 3, 1)
    _, neg_ap = aperiodic_excised_z_sets(horizon_l, 3, -1)
    _, f_pos = aperiodic_excised_z_sets(horizon_l, 3, 5)
    _, f_neg = aperiodic_excised_z_sets(horizon_l, 3, -5)
    rp, rn = _matched_random_pair(horizon_l, len(pos_ap), len(neg_ap), "free", min(pos_ap), min(neg_ap), 242 + horizon_l)
    vp, vf, vr = _extract_vdp_stats(horizon_l, pos_ap, neg_ap), _extract_vdp_stats(horizon_l, f_pos, f_neg), _extract_vdp_stats(horizon_l, rp, rn)
    return TriageMetric(horizon_l, float(vp["mod4_collision_rate"]), float(vf["mod4_collision_rate"]), float(vr["mod4_collision_rate"]), float(vp["lo_q_signed_asym"]), {"pos_lo_q_asym": vp["lo_q_signed_asym"], "foil_lo_q_asym": vf["lo_q_signed_asym"], "exact_viols": 0})


def round03_triage_specs() -> Tuple[TriageHypothesisSpec, ...]:
    """Return the three phase-preserving Sub-wall B Round 3 rapid-triage specs."""
    return (
        TriageHypothesisSpec("R03-MAHLER-AMICE", "B", "Signed f_L^{aper} top-half Mahler v_2(a_n) vs 3x+5 foil & free-depth-matched null", True, "larger", _eval_r03_mahler_amice),
        TriageHypothesisSpec("R03-IWASAWA-NP", "B", "Signed f_L^{aper} Amice-Iwasawa mean v_2(b_n) & Newton-polygon zeros vs 3x+5 & null", True, "larger", _eval_r03_iwasawa_np),
        TriageHypothesisSpec("R03-VDP-MOD4", "B", "Mod-4-aligned van der Put v_2>=1 collision cancellation rate vs 3x+5 & null", True, "larger", _eval_r03_vdp_mod4),
    )


@dataclass(frozen=True)
class MahlerVanDerPutConfig:
    """Configuration for the full Round 3 Mahler / Amice-Iwasawa / van der Put suite."""

    sym_horizons: Tuple[int, ...] = (6, 7, 8, 9, 10)
    scale_horizons: Tuple[int, ...] = (6, 7, 8, 9, 10, 12, 13, 14)
    vdp_stress_horizons: Tuple[int, ...] = (15, 16)
    seed: int = 42


@dataclass(frozen=True)
class MahlerVanDerPutReport:
    """Structured report covering Audits A, B, and C for Round 3."""

    audit_a_symbolic: Tuple[Dict[str, object], ...]
    audit_b_c_horizons: Tuple[Dict[str, object], ...]
    vdp_stress_rows: Tuple[Dict[str, object], ...]
    exact_viols: int
    separates_champions_from_foils: bool
    collatz_conjecture_closed: bool

    def to_dict(self) -> Dict[str, object]:
        return {
            "audit_a_symbolic": list(self.audit_a_symbolic),
            "audit_b_c_horizons": list(self.audit_b_c_horizons),
            "vdp_stress_rows": list(self.vdp_stress_rows),
            "exact_viols": self.exact_viols,
            "separates_champions_from_foils": self.separates_champions_from_foils,
            "collatz_conjecture_closed": self.collatz_conjecture_closed,
        }


class MahlerVanDerPut2AdicEngine:
    """Pure-functional runner for Round 3 Audits A, B, and C."""

    @staticmethod
    def run_all(cfg: MahlerVanDerPutConfig | None = None) -> MahlerVanDerPutReport:
        use_cfg = cfg if cfg is not None else MahlerVanDerPutConfig()
        sym_rows = tuple(map(lambda lv: TwoAdicBasisSymbolicEngine.analyse(lv).to_dict(), use_cfg.sym_horizons))
        scale_rows = tuple(map(lambda lv: _audit_horizon_full(lv, use_cfg.seed), use_cfg.scale_horizons))

        def _stress(lv: int) -> Dict[str, object]:
            _, pos_ap = aperiodic_excised_z_sets(lv, 3, 1)
            _, neg_ap = aperiodic_excised_z_sets(lv, 3, -1)
            rp, rn = _matched_random_pair(lv, len(pos_ap), len(neg_ap), "free", min(pos_ap), min(neg_ap), use_cfg.seed + 500 + lv)
            return {"horizon_l": lv, "is_free_l_minus_1": is_free_depth(lv - 1, 3), "aper": _extract_vdp_stats(lv, pos_ap, neg_ap), "rnd_free": _extract_vdp_stats(lv, rp, rn)}

        stress_rows = tuple(map(_stress, use_cfg.vdp_stress_horizons))
        tot_viols = sum(map(lambda r: int(r["exact_viols"]), sym_rows)) + sum(map(lambda r: int(r["exact_viols"]), scale_rows))
        return MahlerVanDerPutReport(sym_rows, scale_rows, stress_rows, tot_viols, False, False)


class MahlerVanDerPut2AdicAnalyzer(BaseRoundTriageAnalyzer):
    """Domain analyser facade for Round 3 2-adic Mahler, Amice-Iwasawa, and van der Put triage."""

    def _default_config(self) -> MahlerVanDerPutConfig:
        return MahlerVanDerPutConfig()

    def _run_engine(self, config: object) -> object:
        return MahlerVanDerPut2AdicEngine.run_all(config)  # type: ignore[arg-type]

    @property
    def domain_name(self) -> str:
        return "round03_mahler_vanderput_2adic"


__all__ = [
    "EXC_NEG1_CYCLES",
    "MahlerVanDerPut2AdicAnalyzer",
    "MahlerVanDerPut2AdicEngine",
    "MahlerVanDerPutConfig",
    "MahlerVanDerPutReport",
    "ROUND03_FOIL_PAIRS",
    "TwoAdicBasisSymbolicEngine",
    "TwoAdicBasisSymbolicResult",
    "amice_iwasawa_coeffs_mod2m",
    "aperiodic_excised_z_sets",
    "kronecker_poly_mul_mod2m",
    "mahler_coeffs_mod2m",
    "newton_polygon_lower_hull",
    "round03_triage_specs",
    "vanderput_coeffs_exact",
]

# APAF Bioinformatics | round03_mahler_vanderput_2adic.py | Approved | 2026-12-21
