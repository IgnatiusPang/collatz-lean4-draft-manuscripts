"""Pure-functional mathematical primitives for unwrapped Z[q]/F_p[q], exact minima, and h_min=2 gaps.

Strictly enforces DE-0294 and DE-0298 guardrails:
- Excludes Mahler measure, |F_L(e^{i theta})|, quotient-ring Z[q]/(q^{2^L}-1) Adams-covariant
  sums, and |q| < 1 Laplace contours.
- Uses strictly odd-c covariant v_2(x + c) and v_2(z + c) valuations.
- Zero imperative loops, Python 3.9.6-safe, optional NumPy and SymPy guards.
"""

from __future__ import annotations

from functools import reduce
from itertools import chain
import math
import random
from typing import Dict, List, Optional, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode, make_adelic_coordinate
from .domain_base import word_c_step
from .grid2d import LOG2_DIV_LOG3, binary_entropy, v2
from .models import Orbit, ShortcutMap
from .post598_algebra_primitives import extract_general_run_pairs
from .round_triage_common import FREE_BALLOT_DEPTHS, NEG1_CYCLE_POLES

try:
    import numpy as _np  # type: ignore[import-not-found]
    HAS_NUMPY = True
except Exception:  # pragma: no cover
    _np = None  # type: ignore[assignment]
    HAS_NUMPY = False

try:
    import sympy as _sp  # type: ignore[import-not-found]
    from sympy.polys.domains import GF as _GF, ZZ as _ZZ  # type: ignore[import-not-found]
    from sympy.polys.polytools import Poly as _Poly  # type: ignore[import-not-found]
    HAS_SYMPY = True
except Exception:  # pragma: no cover
    _sp = None  # type: ignore[assignment]
    _GF = _ZZ = _Poly = None  # type: ignore[assignment]
    HAS_SYMPY = False

FOIL_SPEC_MATRIX: Tuple[Tuple[int, int, str], ...] = (
    (3, 1, "3x+1"),
    (3, -1, "3x-1"),
    (3, 5, "3x+5"),
    (3, 13, "3x+13"),
    (3, 17, "3x+17"),
    (3, -23, "3x-23"),
    (3, 25, "3x+25"),
    (3, 9, "Foil3_c9"),
    (3, 27, "Foil3_c27"),
    (5, 1, "5x+1"),
)

POLY_FOIL_SPECS: Tuple[Tuple[int, int, str], ...] = tuple(
    filter(lambda s: s[2] not in ("Foil3_c9", "Foil3_c27"), FOIL_SPEC_MATRIX)
)

RESCALE_CS: Tuple[int, ...] = (-1, 5, 17)
POISSON_RATE: float = 1.0 - binary_entropy(LOG2_DIV_LOG3)


def covariant_v2_shift(val: int, c_val: int) -> int:
    """Return odd-c covariant 2-adic valuation v_2(val + c_val) (0 if val + c_val == 0)."""
    s = int(val) + int(c_val)
    return 0 if s == 0 else v2(abs(s))


def vp_int_or_neg1(n_val: int, prime: int) -> int:
    """Return exact p-adic valuation v_p(n_val) for nonzero integer n_val via tail recursion."""
    val = abs(int(n_val))
    if val == 0:
        return -1

    def _rec(cur: int, acc: int) -> int:
        return _rec(cur // prime, acc + 1) if (cur % prime == 0) else acc

    return _rec(val, 0)


def unwrapped_poly_dict_from_exponents(exps: Sequence[int]) -> Dict[int, int]:
    """Build sparse integer coefficient dict {deg: coeff} for sum_{e in exps} q^e."""
    def _add(acc: Dict[int, int], e: int) -> Dict[int, int]:
        acc[e] = acc.get(e, 0) + 1
        return acc

    return reduce(_add, exps, {})


def shift_poly_to_min_zero(poly: Dict[int, int]) -> Tuple[Dict[int, int], int]:
    """Divide sparse polynomial by q^{min_exp} so constant term is nonzero."""
    nz = tuple(filter(lambda kv: kv[1] != 0, poly.items()))
    if not nz:
        return ({}, 0)
    z_min = min(map(lambda kv: kv[0], nz))
    return (dict(map(lambda kv: (kv[0] - z_min, kv[1]), nz)), z_min)


def poly_degree_sparse(poly: Dict[int, int]) -> int:
    """Return degree of sparse polynomial dict (-1 for zero polynomial)."""
    nz = tuple(filter(lambda kv: kv[1] != 0, poly.items()))
    return max(map(lambda kv: kv[0], nz)) if nz else -1


def poly_exact_div_1_plus_qpow(poly: Dict[int, int], step_k: int) -> Tuple[bool, Dict[int, int]]:
    """Test exact division of sparse Z[q] polynomial by (1 + q^{step_k}) without loops."""
    if not poly or step_k <= 0:
        return (False, poly)
    deg = poly_degree_sparse(poly)
    if deg < step_k:
        return (False, poly)
    # Process descending exponents so each leading term uniquely determines quotient coeff.
    sorted_exps = sorted(filter(lambda e: poly.get(e, 0) != 0, poly.keys()), reverse=True)
    rem: Dict[int, int] = dict(map(lambda e: (e, poly[e]), sorted_exps))
    quot: Dict[int, int] = {}

    def _peel(cur_state: Tuple[Dict[int, int], Dict[int, int]], _i: int) -> Tuple[Dict[int, int], Dict[int, int]]:
        r_map, q_map = cur_state
        if not r_map:
            return cur_state
        hi = max(r_map.keys())
        if hi < step_k:
            return cur_state
        coeff = r_map.pop(hi)
        if coeff == 0:
            return cur_state
        q_exp = hi - step_k
        q_map[q_exp] = q_map.get(q_exp, 0) + coeff
        lo_val = r_map.get(q_exp, 0) - coeff
        if lo_val == 0:
            r_map.pop(q_exp, None)
        else:
            r_map[q_exp] = lo_val
        return (r_map, q_map)

    max_steps = deg + 2
    r_final, q_final = reduce(_peel, range(max_steps), (rem, quot))
    ok = len(r_final) == 0
    return (ok, q_final if ok else poly)


def strip_forced_free_factors(
    poly: Dict[int, int],
    horizon_l: int,
    candidate_depths: Sequence[int] = (),
) -> Tuple[Dict[int, int], Tuple[int, ...]]:
    """Strip every (1 + q^{2^{d-1}}) factor (d <= horizon_l) that divides poly with 0 remainder."""
    depths = tuple(sorted(set(filter(lambda d: 1 <= d <= horizon_l, candidate_depths))))

    def _step(
        acc: Tuple[Dict[int, int], Tuple[int, ...]],
        depth_d: int,
    ) -> Tuple[Dict[int, int], Tuple[int, ...]]:
        cur_p, stripped = acc
        ok, quot = poly_exact_div_1_plus_qpow(cur_p, 1 << (depth_d - 1))
        return (quot, stripped + (depth_d,)) if ok else acc

    return reduce(_step, depths, (poly, ()))


def _lower_hull_slopes(points: Sequence[Tuple[int, int]]) -> Dict[str, object]:
    """Compute exact lower convex hull vertices, slopes, and area under shifted points."""
    if len(points) < 2:
        return {"vertices": len(points), "min_slope": 0.0, "max_slope": 0.0, "hull_area": 0.0}

    def _cross(o: Tuple[int, int], a: Tuple[int, int], b: Tuple[int, int]) -> int:
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    def _push(hull: Tuple[Tuple[int, int], ...], pt: Tuple[int, int]) -> Tuple[Tuple[int, int], ...]:
        def _pop(h: Tuple[Tuple[int, int], ...]) -> Tuple[Tuple[int, int], ...]:
            return _pop(h[:-1]) if (len(h) >= 2 and _cross(h[-2], h[-1], pt) <= 0) else h

        return _pop(hull) + (pt,)

    hull = reduce(_push, points, ())
    if len(hull) < 2:
        return {"vertices": len(hull), "min_slope": 0.0, "max_slope": 0.0, "hull_area": 0.0}
    segs = tuple(zip(hull[:-1], hull[1:]))
    slopes = tuple(map(lambda ab: float(ab[1][1] - ab[0][1]) / float(ab[1][0] - ab[0][0]), segs))
    # Area under lower hull relative to baseline y = 0 (trapezoid rule).
    area = sum(map(lambda ab: 0.5 * float(ab[1][0] - ab[0][0]) * float(ab[0][1] + ab[1][1]), segs))
    return {
        "vertices": len(hull),
        "min_slope": round(min(slopes), 6),
        "max_slope": round(max(slopes), 6),
        "hull_area": round(area, 4),
    }


def p_adic_newton_polygon_shifted(
    poly: Dict[int, int],
    prime: int,
    max_k: int = 256,
) -> Dict[str, object]:
    """Compute exact shifted p-adic Newton polygon of Q(1 + T) at prime p (breaks q <-> q^{-1})."""
    deg = poly_degree_sparse(poly)
    if deg <= 0:
        return {"vertices": 0, "min_slope": 0.0, "max_slope": 0.0, "hull_area": 0.0, "v_c0": -1, "truncated": False}
    k_lim = min(deg, max_k)
    items = tuple(filter(lambda kv: kv[1] != 0, sorted(poly.items())))
    # Incremental binomial update c_k = sum_{e >= k} a_e * C(e, k) using exact integer weights.
    init_weights: Tuple[Tuple[int, int], ...] = tuple(map(lambda kv: (kv[0], kv[1]), items))

    def _coeff_step(
        state: Tuple[Tuple[Tuple[int, int], ...], Tuple[Tuple[int, int], ...]],
        k_idx: int,
    ) -> Tuple[Tuple[Tuple[int, int], ...], Tuple[Tuple[int, int], ...]]:
        weights, pts = state
        ck = sum(map(lambda ew: ew[1], weights))
        vp_val = vp_int_or_neg1(ck, prime)
        new_pts = pts + ((k_idx, vp_val),) if vp_val >= 0 else pts
        if k_idx == k_lim:
            return (weights, new_pts)
        nxt_k = k_idx + 1
        new_w = tuple(
            map(
                lambda ew: (ew[0], (ew[1] * (ew[0] - k_idx)) // nxt_k),
                filter(lambda ew: ew[0] >= nxt_k, weights),
            )
        )
        return (new_w, new_pts)

    _w_end, pts = reduce(_coeff_step, range(k_lim + 1), (init_weights, ()))
    res = _lower_hull_slopes(pts)
    res["v_c0"] = pts[0][1] if (pts and pts[0][0] == 0) else -1
    res["truncated"] = deg > max_k
    return res


def root_asymmetry_delta_int(poly: Dict[int, int], tol: float = 1e-7) -> Dict[str, object]:
    """Compute strictly q <-> q^{-1} sign-flipping interior-vs-exterior root asymmetry (no Mahler)."""
    if not HAS_NUMPY:
        return {"available": False, "delta_int": 0.0, "n_in": 0, "n_out": 0, "n_unit": 0, "deg": 0}
    deg = poly_degree_sparse(poly)
    if deg <= 0:
        return {"available": True, "delta_int": 0.0, "n_in": 0, "n_out": 0, "n_unit": 0, "deg": 0}
    coeffs = _np.zeros(deg + 1, dtype=_np.float64)
    _ = tuple(map(lambda kv: coeffs.__setitem__(deg - kv[0], float(kv[1])), poly.items()))
    roots = _np.roots(coeffs)
    mags = _np.abs(roots)
    n_in = int(_np.sum(mags < (1.0 - tol)))
    n_out = int(_np.sum(mags > (1.0 + tol)))
    n_unit = int(deg - n_in - n_out)
    return {
        "available": True,
        "delta_int": round(float(n_in - n_out) / float(deg), 6),
        "n_in": n_in,
        "n_out": n_out,
        "n_unit": n_unit,
        "deg": deg,
    }


def _sparse_to_sympy_poly(poly: Dict[int, int], sym_q: object, domain: object) -> object:
    deg = poly_degree_sparse(poly)
    if deg < 0:
        return _Poly(0, sym_q, domain=domain)
    return _Poly.from_dict(dict(map(lambda kv: ((kv[0],), kv[1]), poly.items())), sym_q, domain=domain)


def _factor_summary(poly_obj: object, deg: int) -> Dict[str, object]:
    if deg <= 0:
        return {"n_factors": 0, "max_deg_frac": 0.0, "non_cyclo_factors": 0}
    _c, flist = poly_obj.factor_list()  # type: ignore[attr-defined]
    degs = tuple(chain.from_iterable(map(lambda fm: (int(fm[0].degree()),) * int(fm[1]), flist)))
    # Non-trivial irreducible factor that is not cyclotomic (skip q^d - 1 divisors: Phi_n check over ZZ only).
    non_cyc = sum(map(lambda fm: int(fm[1]) if (int(fm[0].degree()) >= 2 and not _is_palindromic_unit(fm[0])) else 0, flist))
    return {
        "n_factors": len(degs),
        "max_deg_frac": round(float(max(degs)) / float(deg), 6) if degs else 0.0,
        "non_palindromic_factors": non_cyc,
    }


def _is_palindromic_unit(poly_obj: object) -> bool:
    try:
        cs = tuple(map(int, poly_obj.all_coeffs()))  # type: ignore[attr-defined]
        return cs == tuple(reversed(cs)) or cs == tuple(map(lambda v: -v, reversed(cs)))
    except Exception:
        return False


def factor_profile_sympy(
    poly: Dict[int, int],
    prev_poly: Optional[Dict[int, int]] = None,
    zz_deg_cap: int = 260,
    fp_deg_cap: int = 1050,
) -> Dict[str, object]:
    """Compute Z[q], F_2[q], F_3[q] factorisation profiles and consecutive-depth gcd degree."""
    deg = poly_degree_sparse(poly)
    if not HAS_SYMPY or deg <= 0:
        return {"available": False, "deg": deg, "zz": None, "gf2": None, "gf3": None, "gcd_prev_deg_fp": 0}
    sym_q = _sp.Symbol("q")
    zz_res: Optional[Dict[str, object]] = None
    if deg <= zz_deg_cap:
        p_zz = _sparse_to_sympy_poly(poly, sym_q, _ZZ)
        zz_res = _factor_summary(p_zz, deg)
    gf2_res: Optional[Dict[str, object]] = None
    gf3_res: Optional[Dict[str, object]] = None
    gcd_deg = 0
    if deg <= fp_deg_cap:
        p_g2 = _sparse_to_sympy_poly(poly, sym_q, _GF(2))
        gf2_res = _factor_summary(p_g2, deg)
        p_g3 = _sparse_to_sympy_poly(poly, sym_q, _GF(3))
        gf3_res = _factor_summary(p_g3, deg)
        if prev_poly is not None and 0 < poly_degree_sparse(prev_poly) <= fp_deg_cap:
            prev_g2 = _sparse_to_sympy_poly(prev_poly, sym_q, _GF(2))
            prev_g3 = _sparse_to_sympy_poly(prev_poly, sym_q, _GF(3))
            gcd_deg = max(int(_sp.gcd(p_g2, prev_g2).degree()), int(_sp.gcd(p_g3, prev_g3).degree()))
    return {
        "available": True,
        "deg": deg,
        "zz": zz_res,
        "gf2": gf2_res,
        "gf3": gf3_res,
        "gcd_prev_deg_fp": gcd_deg,
    }


def reciprocal_poly_sparse(poly: Dict[int, int], power_cap: int) -> Dict[int, int]:
    """Return q^{power_cap} * poly(q^{-1}) for exact reciprocal identity checking."""
    return dict(map(lambda kv: (power_cap - kv[0], kv[1]), filter(lambda kv: kv[1] != 0, poly.items())))


def extend_tree_leaves_l17(a_val: int, c_val: int, excise_neg1: bool = True) -> Tuple[PrunedTreeNode, ...]:
    """Extend exact L=16 strict-ballot aperiodic leaves one exact step to L=17."""
    base_leaves = ExactAdelicPrunedTree.build(16, a_val, c_val).aperiodic_leaves
    sm = ShortcutMap(a_val, c_val)
    step_p2 = 1 << 16
    lim_p2 = 1 << 17
    all_ones = (1,) * 17

    def _expand_one(nd: PrunedTreeNode) -> Tuple[PrunedTreeNode, ...]:
        co = nd.coord
        b0 = co.x_state & 1
        m0 = co.odd_steps_m + b0
        x0_nxt = ((a_val * co.x_state + c_val) >> 1) if b0 else (co.x_state >> 1)
        x1_in = co.x_state + (a_val ** co.odd_steps_m)
        b1 = x1_in & 1
        m1 = co.odd_steps_m + b1
        x1_nxt = ((a_val * x1_in + c_val) >> 1) if b1 else (x1_in >> 1)

        def _mk(z_bit: int, b_v: int, m_v: int, x_v: int) -> Tuple[PrunedTreeNode, ...]:
            if (a_val ** m_v) <= lim_p2:
                return ()
            z_nxt = co.z_address | z_bit
            bits_nxt = co.word_bits + (b_v,)
            if c_val == 1 and bits_nxt == all_ones:
                return ()
            if c_val == -1 and excise_neg1 and z_nxt in NEG1_CYCLE_POLES:
                return ()
            orb = sm.orbit(z_nxt, 17)
            if len(set(orb.states)) != len(orb.states):
                return ()
            wc_nxt = word_c_step(co.word_c, b_v, 16, a_val)
            coord_nxt = make_adelic_coordinate(a_val, c_val, 17, m_v, z_nxt, x_v, bits_nxt, wc_nxt, True)
            return (PrunedTreeNode(coord_nxt, False, False),)

        return _mk(0, b0, m0, x0_nxt) + _mk(step_p2, b1, m1, x1_nxt)

    return tuple(chain.from_iterable(map(_expand_one, base_leaves)))


def zero_zero_zero_free_dp_count(horizon_l: int, a_val: int = 3) -> int:
    """Exact DP count of 000-free strict-ballot words of length horizon_l starting with bit 1."""
    if horizon_l <= 0:
        return 0
    if a_val <= 2:
        return 0
    # State key: (odd_steps_m, trailing_zeros_run in {0, 1, 2}).
    init: Dict[Tuple[int, int], int] = {(1, 0): 1} if (a_val > 2) else {}

    def _step(dp: Dict[Tuple[int, int], int], t_idx: int) -> Dict[Tuple[int, int], int]:
        lim_p2 = 1 << (t_idx + 1)
        nxt: Dict[Tuple[int, int], int] = {}

        def _upd(item: Tuple[Tuple[int, int], int]) -> None:
            (m_v, rz), cnt = item
            # Emit bit 1 (resets trailing zero run to 0).
            if (a_val ** (m_v + 1)) > lim_p2:
                k1 = (m_v + 1, 0)
                nxt[k1] = nxt.get(k1, 0) + cnt
            # Emit bit 0 if trailing zero run < 2 and ballot stays strictly positive.
            if rz < 2 and (a_val ** m_v) > lim_p2:
                k0 = (m_v, rz + 1)
                nxt[k0] = nxt.get(k0, 0) + cnt

        _ = tuple(map(_upd, dp.items()))
        return nxt

    final_dp = reduce(_step, range(1, horizon_l), init)
    return int(sum(final_dp.values()))


def verify_syracuse_runpair_conservation(a_val: int, c_val: int, x0: int, steps: int) -> Tuple[int, Tuple[int, ...], Tuple[int, ...]]:
    """Verify exact 2^{r_j + u_{j+1}} q_{j+1} == 3^{u_j} q_j + c*(2^{r_j} - 1) on one orbit."""
    if a_val != 3 or steps < 4:
        return (0, (), ())
    orb = ShortcutMap(a_val, c_val).orbit(int(x0), int(steps))
    _st, _tm, u_vals, r_vals, q_vals = extract_general_run_pairs(orb)
    if len(r_vals) == 0 or len(q_vals) < len(r_vals) + 1:
        return (0, u_vals, r_vals)

    def _bad(j: int) -> int:
        lhs = (1 << (r_vals[j] + u_vals[j + 1])) * q_vals[j + 1]
        rhs = (3 ** u_vals[j]) * q_vals[j] + c_val * ((1 << r_vals[j]) - 1)
        return 0 if lhs == rhs else 1

    viols = sum(map(_bad, range(len(r_vals))))
    return (viols, u_vals, r_vals)


def m_min_for_depth(a_val: int, depth_k: int) -> int:
    """Return smallest `m >= 0` with `a_val^m > 2^{depth_k}` using exact integer arithmetic."""
    target = 1 << depth_k

    def _rec(m_v: int, p_v: int) -> int:
        return m_v if p_v > target else _rec(m_v + 1, p_v * a_val)

    return _rec(0, 1)


def is_strictly_aperiodic_positive(a_val: int, c_val: int, x0: int, horizon_l: int) -> bool:
    """Return True iff `orbit(x0, horizon_l)` stays `>= 1` and has pairwise distinct states."""
    if x0 < 1:
        return False
    sts = ShortcutMap(a_val, c_val).orbit(int(x0), int(horizon_l)).states
    return (min(sts) >= 1) and (len(set(sts)) == len(sts))


def is_000_free_aperiodic_positive(a_val: int, c_val: int, x0: int, horizon_l: int) -> bool:
    """Verify exact positive, aperiodic, strict-ballot, and `000`-free orbit."""
    if x0 < 1:
        return False
    sts = ShortcutMap(a_val, c_val).orbit(int(x0), int(horizon_l)).states
    if min(sts) < 1 or len(set(sts)) != len(sts):
        return False

    def _step(acc: Tuple[int, int, bool], t_idx: int) -> Tuple[int, int, bool]:
        m_v, rz, ok = acc
        if not ok:
            return acc
        b = sts[t_idx] & 1
        m_n, rz_n = m_v + b, (0 if b == 1 else (rz + 1))
        if rz_n > 2 or (a_val ** m_n) <= (1 << (t_idx + 1)):
            return (m_n, rz_n, False)
        return (m_n, rz_n, True)

    return bool(reduce(_step, range(horizon_l), (0, 0, True))[2])


def random_matched_odd_poly(support_size: int, max_deg: int, seed: int) -> Dict[int, int]:
    """Generate a matched random `{0, 1}` polynomial with odd exponents including `0` and `max_deg`."""
    rng = random.Random(seed)
    pool = tuple(range(2, max_deg, 2))
    need = max(0, min(len(pool), support_size - 2))
    chosen = (0,) + tuple(sorted(rng.sample(pool, need))) + ((max_deg,) if max_deg > 0 else ())
    return dict(map(lambda e: (e, 1), chosen))


__all__ = [
    "FOIL_SPEC_MATRIX",
    "HAS_NUMPY",
    "HAS_SYMPY",
    "POISSON_RATE",
    "POLY_FOIL_SPECS",
    "RESCALE_CS",
    "covariant_v2_shift",
    "extend_tree_leaves_l17",
    "factor_profile_sympy",
    "p_adic_newton_polygon_shifted",
    "poly_degree_sparse",
    "poly_exact_div_1_plus_qpow",
    "reciprocal_poly_sparse",
    "root_asymmetry_delta_int",
    "shift_poly_to_min_zero",
    "strip_forced_free_factors",
    "unwrapped_poly_dict_from_exponents",
    "verify_syracuse_runpair_conservation",
    "vp_int_or_neg1",
    "is_000_free_aperiodic_positive",
    "is_strictly_aperiodic_positive",
    "m_min_for_depth",
    "random_matched_odd_poly",
    "zero_zero_zero_free_dp_count",
]

# APAF Bioinformatics | unwrapped_poly_and_intgap_ops.py | Approved | 2026-12-22
