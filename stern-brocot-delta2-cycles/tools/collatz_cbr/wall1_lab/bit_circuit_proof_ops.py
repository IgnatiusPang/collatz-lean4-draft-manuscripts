"""Exact zero-loop primitives for unwrapped Boolean algebra, `{0,1}` full-adder polytopes, and F_2 PC.

AST-auditable zero-loop, Python 3.9.6-safe (`bin().count("1")`, no `slots=True`),
and guards optional `scipy`/`sympy` imports so `/usr/bin/python3` passes cleanly.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import chain, combinations, groupby
import random
import time
from typing import Callable, Dict, FrozenSet, List, Optional, Sequence, Tuple

from .models import ShortcutMap
from .overnight_common import bit_widths_schedule as _bit_widths_by_t, odd_step_components as _odd_step_components, rows_to_csc as _rows_to_csc
from .round10_biradix_cobham_hankel import gf2_rank_bitmasks

try:
    from scipy.optimize import Bounds as _scipy_Bounds
    from scipy.optimize import LinearConstraint as _scipy_LinearConstraint
    from scipy.optimize import linprog as _scipy_linprog
    from scipy.optimize import milp as _scipy_milp
    from scipy.sparse import csc_matrix as _scipy_csc_matrix
    HAS_SCIPY = True
except Exception:
    _scipy_Bounds = _scipy_LinearConstraint = _scipy_linprog = _scipy_milp = _scipy_csc_matrix = None  # type: ignore[assignment]
    HAS_SCIPY = False

try:
    import sympy as _sp
    HAS_SYMPY = True
except Exception:
    _sp = None  # type: ignore[assignment]
    HAS_SYMPY = False

_Monom = Tuple[int, ...]
_F2Poly = FrozenSet[_Monom]
_LP_Row = Tuple[List[Tuple[int, float]], float]

_KNOWN_CYCLE_POLES: Dict[Tuple[int, int], FrozenSet[int]] = {
    (3, 1): frozenset((1,)),
    (3, -1): frozenset((1, 5, 17)),
    (3, 5): frozenset((1, 5, 19, 23)),
    (5, 1): frozenset((1, 7, 13, 17)),
}

__all__ = (
    "HAS_SCIPY", "HAS_SYMPY", "anf_degree_and_density", "build_bit_adder_polytope",
    "build_exact_robdd", "build_f2_carry_polynomial_system", "exact_shell_extinction_horizon",
    "f2_annihilator_hilbert_ranks", "f2_mobius_anf", "forward_parity_anf_diffusion",
    "m_min_strict_ballot", "popcount_int", "run_f2_macaulay_pc", "run_f2_unit_xor_propagation",
    "run_sympy_gf2_groebner_check", "sample_mod16_matched_random_cone",
    "solve_bit_polytope_sa1_and_milp", "strict_ballot_survivor_cone",
    "truncated_walsh_nonlinearity", "verify_full_adder_convex_hull_facets",
    "verify_orbit_satisfies_bit_polytope", "verify_orbit_satisfies_f2_system",
)


def popcount_int(val: int) -> int:
    """Python 3.9.6-safe population count (no `int.bit_count()`)."""
    return bin(val).count("1")


def m_min_strict_ballot(t_step: int) -> int:
    """Least integer `m >= 0` such that `3^m > 2^{t_step}`."""
    if t_step < 0:
        return 0
    target, est = 1 << t_step, int(t_step * 0.6309297535714575)
    return next(filter(lambda m: (3 ** m) > target, (max(0, est - 1), est, est + 1, est + 2)), est + 2)


def _orbit_strict_ballot_len(a_val: int, c_val: int, x0: int, max_l: int, excise_cycles: bool) -> int:
    smap = ShortcutMap(a_val, c_val)
    poles = _KNOWN_CYCLE_POLES.get((a_val, c_val), frozenset()) if excise_cycles else frozenset()
    if excise_cycles and x0 in poles:
        return -1

    def _step(acc: Tuple[int, int, int, FrozenSet[int], bool], t_step: int) -> Tuple[int, int, int, FrozenSet[int], bool]:
        x_cur, m_cur, best_t, seen, alive = acc
        if not alive:
            return acc
        x_nxt, m_nxt = smap.step(x_cur), m_cur + (x_cur & 1)
        if x_nxt <= 0 or (1 << t_step) >= (3 ** m_nxt):
            return (x_nxt, m_nxt, best_t, seen, False)
        if excise_cycles and (x_nxt in poles or x_nxt in seen):
            return (x_nxt, m_nxt, best_t, seen, False)
        return (x_nxt, m_nxt, t_step, seen | frozenset((x_nxt,)), True)

    return int(reduce(_step, range(1, max_l + 1), (x0, 0, 0, frozenset((x0,)), True))[2])


def strict_ballot_survivor_cone(
    a_val: int, c_val: int, bits_b: int, horizon_l: int, excise_cycles: bool = False, dyadic_shell: bool = False
) -> Tuple[int, ...]:
    """Enumerate odd `x0` in `[1, 2^B)` (or `[2^{B-1}, 2^B)`) surviving `horizon_l` strict-ballot steps."""
    lo, hi = (((1 << (bits_b - 1)) + 1) if dyadic_shell else 1), (1 << bits_b)
    return tuple(filter(lambda x: _orbit_strict_ballot_len(a_val, c_val, x, horizon_l, excise_cycles) >= horizon_l, range(lo, hi, 2)))


def exact_shell_extinction_horizon(
    a_val: int, c_val: int, bits_b: int, max_l: int = 120, dyadic_shell: bool = False
) -> Dict[str, object]:
    """Return exact extinction horizon `L_ext(B) = max_surv_L + 1` and champion `x0`."""
    lo, hi = (((1 << (bits_b - 1)) + 1) if dyadic_shell else 1), (1 << bits_b)
    best_l, best_x = max(map(lambda x: (_orbit_strict_ballot_len(a_val, c_val, x, max_l, False), x), range(lo, hi, 2)), key=lambda p: (p[0], -p[1]))
    return {"a_val": a_val, "c_val": c_val, "bits_b": bits_b, "dyadic_shell": dyadic_shell, "max_surv_l": best_l, "l_ext": best_l + 1, "champ_x0": best_x, "censored_at_max_l": best_l >= max_l}


# --- Pillar 1: Unwrapped Boolean Algebra (ANF, Hilbert, Walsh, ROBDD) ---

def f2_mobius_anf(truth_table: Tuple[int, ...], n_vars: int) -> Tuple[int, ...]:
    """Exact loop-free `O(n 2^n)` F_2 Mobius transform returning ANF coefficients."""
    size = 1 << n_vars
    if len(truth_table) != size:
        raise ValueError("truth_table length must equal 2^n_vars")

    def _stage(vec: Tuple[int, ...], bit_idx: int) -> Tuple[int, ...]:
        mask = 1 << bit_idx
        return tuple(map(lambda m: (vec[m] ^ vec[m ^ mask]) if (m & mask) else vec[m], range(size)))

    return reduce(_stage, range(n_vars), tuple(map(lambda v: int(v) & 1, truth_table)))


def anf_degree_and_density(anf: Tuple[int, ...], n_vars: int) -> Dict[str, object]:
    """Return algebraic degree, nonzero monomial count, and density of an ANF vector."""
    size = 1 << n_vars
    nonzero = tuple(filter(lambda m: (anf[m] & 1) != 0, range(size)))
    return {"anf_deg": max(map(popcount_int, nonzero), default=-1), "anf_nonzero": len(nonzero), "anf_density": round(float(len(nonzero)) / float(max(1, size)), 6)}


def _monomial_masks_upto(n_eff: int, max_deg: int) -> Tuple[int, ...]:
    return tuple(chain.from_iterable(map(lambda d: tuple(map(lambda c: reduce(lambda a, i: a | (1 << i), c, 0), combinations(range(n_eff), d))), range(max_deg + 1))))


def f2_annihilator_hilbert_ranks(
    points_u: Tuple[int, ...], n_vars: int, max_deg: int = 2, strip_low_bits: int = 0
) -> Dict[str, object]:
    """Exact F_2 annihilator ideal Hilbert dimensions via bit-sliced `gf2_rank_bitmasks`."""
    n_eff = max(0, n_vars - strip_low_bits)
    pts_eff = tuple(sorted(frozenset(map(lambda u: u >> strip_low_bits, points_u))))
    if not pts_eff or n_eff <= 0:
        return {"n_eff": n_eff, "n_pts": len(pts_eff), "by_deg": {}}

    def _eval_deg(deg: int) -> Tuple[str, Dict[str, object]]:
        if deg >= 3 and n_eff > 10:
            return (f"d{deg}", {"skipped": True})
        monoms = _monomial_masks_upto(n_eff, deg)
        n_m = len(monoms)
        if n_m <= len(pts_eff):
            masks = tuple(map(lambda p: reduce(lambda a, j: a | (1 << j) if (p & monoms[j]) == monoms[j] else a, range(n_m), 0), pts_eff))
            rk = gf2_rank_bitmasks(masks, n_m)
        else:
            masks = tuple(map(lambda mm: reduce(lambda a, i: a | (1 << i) if (pts_eff[i] & mm) == mm else a, range(len(pts_eff)), 0), monoms))
            rk = gf2_rank_bitmasks(masks, len(pts_eff))
        ann = n_m - rk
        return (f"d{deg}", {"n_monom": n_m, "eval_rank": rk, "ann_dim": ann, "ann_ratio": round(float(ann) / float(max(1, n_m)), 6)})

    return {"n_eff": n_eff, "n_pts": len(pts_eff), "by_deg": dict(map(_eval_deg, range(1, max_deg + 1)))}


def truncated_walsh_nonlinearity(truth_table: Tuple[int, ...], n_vars: int) -> Dict[str, object]:
    """Exact butterfly Walsh-Hadamard transform and nonlinearity on `{0, 1}^{n_vars}`."""
    size = 1 << n_vars
    if len(truth_table) != size:
        raise ValueError("truth_table length must equal 2^n_vars")

    def _stage(vec: Tuple[int, ...], bit_idx: int) -> Tuple[int, ...]:
        step = 1 << bit_idx
        return tuple(map(lambda i: (vec[i ^ step] - vec[i]) if (i & step) else (vec[i] + vec[i ^ step]), range(size)))

    spec = reduce(_stage, range(n_vars), tuple(map(lambda b: -1 if (int(b) & 1) else 1, truth_table)))
    max_nz = max(map(abs, spec[1:]), default=0)
    bent_cap, nl = (size / 2.0) - (float(1 << (n_vars // 2)) / 2.0), (size - max_nz) / 2.0
    return {"walsh_w0": int(spec[0]), "walsh_max_nz": int(max_nz), "walsh_nl": float(nl), "walsh_nl_ratio": round(float(nl) / max(1.0, bent_cap), 6)}


def build_exact_robdd(truth_table: Tuple[int, ...], n_vars: int, order: str = "lsb") -> Dict[str, object]:
    """Exact bottom-up functional ROBDD builder verified on deterministic sample inputs."""
    size = 1 << n_vars
    if order not in ("lsb", "msb"):
        raise ValueError("order must be 'lsb' or 'msb'")
    perm = tuple(range(n_vars - 1, -1, -1)) if order == "lsb" else tuple(range(n_vars))
    ordered_tt = tuple(map(lambda idx: int(truth_table[reduce(lambda a, k: a | (((idx >> (n_vars - 1 - k)) & 1) << perm[k]), range(n_vars), 0)]) & 1, range(size)))

    def _level(acc: Tuple[Tuple[int, ...], Dict[int, Tuple[int, int, int]], int, Tuple[int, ...]], lev: int) -> Tuple[Tuple[int, ...], Dict[int, Tuple[int, int, int]], int, Tuple[int, ...]]:
        ids, nodes, next_id, widths = acc
        pairs = tuple(map(lambda j: (ids[2 * j], ids[2 * j + 1]), range(len(ids) // 2)))
        distinct_new = tuple(sorted(frozenset(filter(lambda p: p[0] != p[1], pairs))))
        lmap = dict(map(lambda it: (it[1], next_id + it[0]), enumerate(distinct_new)))
        new_nodes = dict(nodes)
        new_nodes.update(map(lambda it: (next_id + it[0], (lev, it[1][0], it[1][1])), enumerate(distinct_new)))
        return (tuple(map(lambda p: p[0] if p[0] == p[1] else lmap[p], pairs)), new_nodes, next_id + len(distinct_new), (len(distinct_new),) + widths)

    root_ids, nodes, total_ids, level_widths = reduce(_level, range(n_vars - 1, -1, -1), (ordered_tt, {0: (n_vars, -1, -1), 1: (n_vars, -1, -1)}, 2, ()))
    root = root_ids[0]
    _eval = lambda u: reduce(lambda nid, _s: nid if nodes[nid][0] >= n_vars else (nodes[nid][2] if ((u >> perm[nodes[nid][0]]) & 1) else nodes[nid][1]), range(n_vars + 1), root)
    sample_idx = tuple(range(0, size, max(1, size // 64)))[:64]
    viols = sum(map(lambda u: int(_eval(u) != (int(truth_table[u]) & 1)), sample_idx))
    return {"order": order, "n_nodes_nonterm": total_ids - 2, "n_nodes_total": total_ids, "peak_width": max(level_widths, default=0), "level_widths": level_widths, "exact_viols": viols}


def sample_mod16_matched_random_cone(target_zs: Tuple[int, ...], bits_b: int, seed: int) -> Tuple[int, ...]:
    """Sample an odd subset of `[1, 2^B)` matching exact `mod 16` counts of `target_zs`."""
    rng, hi = random.Random(seed), (1 << bits_b)
    counts = dict(map(lambda kv: (kv[0], len(tuple(kv[1]))), groupby(sorted(target_zs, key=lambda z: z & 15), key=lambda z: z & 15)))
    residues = tuple(range(1, min(16, hi), 2))
    return tuple(sorted(chain.from_iterable(map(lambda r: tuple(rng.sample(range(r, hi, 16), min(counts.get(r, 0), len(range(r, hi, 16))))), residues))))


# --- Pillar 2: Bit-Level {0,1} Full-Adder Polytope, Exact Farkas, & MILP ---

def _fa_ineqs_viol(a: float, b: float, k: float, s: float, kp: float, tol: float = 1e-9) -> int:
    f_vals = (kp - a - b, kp - a - k, kp - b - k, a + b - 1.0 - kp, a + k - 1.0 - kp, b + k - 1.0 - kp)
    return int(abs((a + b + k) - (s + 2.0 * kp)) > tol) + sum(map(lambda v: int(v > tol), f_vals))


def verify_full_adder_convex_hull_facets() -> int:
    """Certify 0 violations on all 8 binary tuples and confirm `(1,0,0,0,1/2)` is cut off."""
    bin_v = sum(map(lambda m: _fa_ineqs_viol(float((m >> 2) & 1), float((m >> 1) & 1), float(m & 1), float((((m >> 2) & 1) + ((m >> 1) & 1) + (m & 1)) & 1), float((((m >> 2) & 1) + ((m >> 1) & 1) + (m & 1)) >> 1)), range(8)))
    return bin_v + (0 if _fa_ineqs_viol(1.0, 0.0, 0.0, 0.0, 0.5) > 0 else 1)


def _append_fa_lp(
    eq_rows: List[_LP_Row], ub_rows: List[_LP_Row], a_v: Optional[int], b_v: Optional[int], k_v: Optional[int], s_v: int, kp_v: Optional[int], c0: int = 0
) -> None:
    terms = [(s_v, -1.0)] + ([(a_v, 1.0)] if a_v is not None else []) + ([(b_v, 1.0)] if b_v is not None else []) + ([(k_v, 1.0)] if k_v is not None else []) + ([(kp_v, -2.0)] if kp_v is not None else [])
    eq_rows.append((terms, float(-c0)))
    if kp_v is None:
        return
    vs = tuple(filter(lambda v: v is not None, (a_v, b_v, k_v)))
    if len(vs) == 3:
        # Exact 6 majority facets for 3-variable full adder `a + b + k = s + 2 kp`.
        def _pair(u: int, v: int) -> None:
            ub_rows.append(([(kp_v, 1.0), (u, -1.0), (v, -1.0)], 0.0))
            ub_rows.append(([(u, 1.0), (v, 1.0), (kp_v, -1.0)], 1.0))
        _pair(vs[0], vs[1])  # type: ignore[arg-type]
        _pair(vs[0], vs[2])  # type: ignore[arg-type]
        _pair(vs[1], vs[2])  # type: ignore[arg-type]
    elif len(vs) == 2:
        u, v = vs[0], vs[1]
        if c0 == 0:
            # AND gate: kp = u * v
            ub_rows.append(([(kp_v, 1.0), (u, -1.0)], 0.0))  # type: ignore[list-item]
            ub_rows.append(([(kp_v, 1.0), (v, -1.0)], 0.0))  # type: ignore[list-item]
            ub_rows.append(([(u, 1.0), (v, 1.0), (kp_v, -1.0)], 1.0))  # type: ignore[list-item]
        elif c0 == 1:
            # OR gate: kp = u + v - u * v
            ub_rows.append(([(u, 1.0), (kp_v, -1.0)], 0.0))  # type: ignore[list-item]
            ub_rows.append(([(v, 1.0), (kp_v, -1.0)], 0.0))  # type: ignore[list-item]
            ub_rows.append(([(kp_v, 1.0), (u, -1.0), (v, -1.0)], 0.0))  # type: ignore[list-item]
        elif c0 == 2:
            eq_rows.append(([(kp_v, 1.0)], 1.0))
    elif len(vs) == 1:
        u = vs[0]
        if c0 == 0:
            eq_rows.append(([(kp_v, 1.0)], 0.0))
        elif c0 == 1:
            eq_rows.append(([(kp_v, 1.0), (u, -1.0)], 0.0))  # type: ignore[list-item]
        elif c0 == 2:
            eq_rows.append(([(kp_v, 1.0)], 1.0))


def _add_ripple_adder_lp(
    eq_rows: List[_LP_Row], ub_rows: List[_LP_Row], alloc: Callable[[str], int], tag: str, width: int,
    a_vs: Tuple[Optional[int], ...], b_vs: Tuple[Optional[int], ...], b_cs: Tuple[int, ...], cin: int,
) -> Tuple[int, ...]:
    def _bit(acc: Tuple[Tuple[int, ...], Optional[int], int], i: int) -> Tuple[Tuple[int, ...], Optional[int], int]:
        s_ids, k_prev, k_c = acc
        s_v, kp_v = alloc(f"{tag}_s_{i}"), (alloc(f"{tag}_k_{i+1}") if i + 1 < width else None)
        av, bv, c0 = a_vs[i], b_vs[i], b_cs[i] + k_c
        if av is None and bv is None and k_prev is None:
            eq_rows.append(([(s_v, 1.0)], float(c0 & 1)))
            if kp_v is not None:
                eq_rows.append(([(kp_v, 1.0)], float(c0 >> 1)))
            return (s_ids + (s_v,), None, c0 >> 1)
        _append_fa_lp(eq_rows, ub_rows, av, bv, k_prev, s_v, kp_v, c0=c0)
        return (s_ids + (s_v,), kp_v, 0)

    return reduce(_bit, range(width), ((), None, cin))[0]


def build_bit_adder_polytope(a_val: int, c_val: int, bits_b: int, horizon_l: int, dyadic_shell: bool = False) -> Dict[str, object]:
    """Build exact sparse `{0, 1}` full-adder polytope for unwrapped cone `[1, 2^B)`."""
    if not ((a_val == 3 and c_val >= -1 and (c_val & 1) == 1) or (a_val == 5 and c_val == 1)):
        raise ValueError(f"Unsupported map ({a_val}, {c_val})")
    widths = _bit_widths_by_t(a_val, c_val, bits_b, horizon_l)
    names: List[str] = []
    eq_rows: List[_LP_Row] = []
    ub_rows: List[_LP_Row] = []

    def alloc(nm: str) -> int:
        names.append(nm)
        return len(names) - 1

    x_vars = tuple(map(lambda t: tuple(map(lambda i: alloc(f"x_{t}_{i}"), range(widths[t]))), range(horizon_l + 1)))
    w_indices = tuple(map(lambda t: x_vars[t][0], range(horizon_l)))
    eq_rows.append(([(x_vars[0][0], 1.0)], 1.0))
    reduce(lambda _a, i: eq_rows.append(([(x_vars[0][i], 1.0)], 0.0)), range(bits_b, widths[0]), None)
    if dyadic_shell and bits_b - 1 < widths[0]:
        eq_rows.append(([(x_vars[0][bits_b - 1], 1.0)], 1.0))

    def _add_step(acc: int, t: int) -> int:
        wt_c, wt_n, xc, xn = widths[t], widths[t + 1], x_vars[t], x_vars[t + 1]
        zeros = (0,) * wt_n
        if a_val == 3:
            delta = (c_val + 1) // 2
            a_vs = tuple(map(lambda i: xc[i] if i < wt_c else None, range(wt_n)))
            b_vs = tuple(map(lambda i: xc[i + 1] if i + 1 < wt_c else None, range(wt_n)))
            mid_vs = _add_ripple_adder_lp(eq_rows, ub_rows, alloc, f"m{t}", wt_n, a_vs, b_vs, zeros, delta & 1)
            d_hi = delta & ~1
            odd_vs = _add_ripple_adder_lp(eq_rows, ub_rows, alloc, f"d{t}", wt_n, mid_vs, (None,) * wt_n, tuple(map(lambda i: (d_hi >> i) & 1, range(wt_n))), 0) if d_hi else mid_vs
        else:
            a_vs = tuple(map(lambda i: xc[i - 1] if (i >= 1 and i - 1 < wt_c) else None, range(wt_n)))
            b_vs = tuple(map(lambda i: xc[i + 1] if i + 1 < wt_c else None, range(wt_n)))
            odd_vs = _add_ripple_adder_lp(eq_rows, ub_rows, alloc, f"f{t}", wt_n, a_vs, b_vs, zeros, 1)

        wt_v = xc[0]

        def _mux(_u: None, i: int) -> None:
            xn_i, od_i, ev_i = xn[i], odd_vs[i], (xc[i + 1] if i + 1 < wt_c else None)
            if ev_i is not None:
                ub_rows.append(([(xn_i, 1.0), (ev_i, -1.0), (wt_v, -1.0)], 0.0))
                ub_rows.append(([(ev_i, 1.0), (xn_i, -1.0), (wt_v, -1.0)], 0.0))
            else:
                ub_rows.append(([(xn_i, 1.0), (wt_v, -1.0)], 0.0))
            ub_rows.append(([(xn_i, 1.0), (od_i, -1.0), (wt_v, 1.0)], 1.0))
            ub_rows.append(([(od_i, 1.0), (xn_i, -1.0), (wt_v, 1.0)], 1.0))

        reduce(_mux, range(wt_n), None)
        ub_rows.append((list(map(lambda j: (w_indices[j], -1.0), range(t + 1))), float(-m_min_strict_ballot(t + 1))))
        return acc + 1

    reduce(_add_step, range(horizon_l), 0)
    return {"a_val": a_val, "c_val": c_val, "bits_b": bits_b, "horizon_l": horizon_l, "dyadic_shell": dyadic_shell, "widths": widths, "var_names": tuple(names), "n_vars": len(names), "x_vars": x_vars, "w_indices": w_indices, "eq_rows": tuple(eq_rows), "ub_rows": tuple(ub_rows)}


def _assign_orbit_vars(poly: Dict[str, object], a_val: int, c_val: int, x0: int) -> List[int]:
    horizon_l, widths = int(poly["horizon_l"]), poly["widths"]  # type: ignore[arg-type,assignment]
    names: Tuple[str, ...] = poly["var_names"]  # type: ignore[assignment]
    nid = dict(map(lambda iv: (iv[1], iv[0]), enumerate(names)))
    vals, smap = [0] * len(names), ShortcutMap(a_val, c_val)

    def _trace_add(tag: str, wt_n: int, x_a: int, x_b: int, sh_a: int, sh_b: int, cin: int) -> None:
        def _c(k_cur: int, i: int) -> int:
            ai = ((x_a >> (i + sh_a)) & 1) if (i + sh_a) >= 0 else 0
            bi = ((x_b >> (i + sh_b)) & 1) if (i + sh_b) >= 0 else 0
            bs = ai + bi + k_cur
            vals[nid[f"{tag}_s_{i}"]] = bs & 1
            if i + 1 < wt_n:
                vals[nid[f"{tag}_k_{i+1}"]] = bs >> 1
            return bs >> 1
        reduce(_c, range(wt_n), cin)

    def _fill(x_cur: int, t: int) -> int:
        reduce(lambda _a, i: vals.__setitem__(nid[f"x_{t}_{i}"], (x_cur >> i) & 1), range(widths[t]), None)
        if t >= horizon_l:
            return x_cur
        wt_n, (_, mid_v, delta) = widths[t + 1], _odd_step_components(a_val, c_val, x_cur)
        if a_val == 3:
            _trace_add(f"m{t}", wt_n, x_cur, x_cur, 0, 1, delta & 1)
            if delta & ~1:
                _trace_add(f"d{t}", wt_n, mid_v, delta & ~1, 0, 0, 0)
        else:
            _trace_add(f"f{t}", wt_n, x_cur, x_cur, -1, 1, 1)
        return smap.step(x_cur)

    reduce(_fill, range(horizon_l + 1), x0)
    return vals


def verify_orbit_satisfies_bit_polytope(poly: Dict[str, object], a_val: int, c_val: int, x0: int) -> int:
    """Certify 0 equality/inequality violations on a genuine surviving integer orbit."""
    vals = _assign_orbit_vars(poly, a_val, c_val, x0)
    eq_rows, ub_rows = poly["eq_rows"], poly["ub_rows"]  # type: ignore[assignment]
    eq_v = sum(map(lambda r: int(abs(sum(map(lambda tv: tv[1] * vals[tv[0]], r[0])) - r[1]) > 1e-9), eq_rows))
    ub_v = sum(map(lambda r: int(sum(map(lambda tv: tv[1] * vals[tv[0]], r[0])) - r[1] > 1e-9), ub_rows))
    return eq_v + ub_v


def _verify_farkas_exact(eq_rows: Sequence[_LP_Row], ub_rows: Sequence[_LP_Row], n_vars: int, lam_r: Sequence[float], mu_r: Sequence[float]) -> Tuple[bool, str]:
    """Verify exact Fraction Farkas certificate: `mu >= 0` and `sum_{g<0} g > lam^T b_eq + mu^T b_ub`."""
    lam = tuple(map(lambda v: Fraction(v).limit_denominator(1000000), lam_r))
    mu = tuple(map(lambda v: max(Fraction(0), Fraction(v).limit_denominator(1000000)), mu_r))
    g_vec: List[Fraction] = [Fraction(0)] * n_vars
    _acc = lambda cf, terms: None if cf == 0 else reduce(lambda _a, tv: g_vec.__setitem__(tv[0], g_vec[tv[0]] + cf * Fraction(int(round(tv[1])))), terms, None)
    reduce(lambda _a, i: _acc(lam[i], eq_rows[i][0]), range(len(eq_rows)), None)
    reduce(lambda _a, i: _acc(mu[i], ub_rows[i][0]), range(len(ub_rows)), None)
    rhs = sum(map(lambda i: lam[i] * Fraction(int(round(eq_rows[i][1]))), range(len(eq_rows))), Fraction(0)) + sum(map(lambda i: mu[i] * Fraction(int(round(ub_rows[i][1]))), range(len(ub_rows))), Fraction(0))
    gap = sum(filter(lambda g: g < 0, g_vec), Fraction(0)) - rhs
    return (gap > 0, f"{gap.numerator}/{gap.denominator}")


def solve_bit_polytope_sa1_and_milp(
    poly: Dict[str, object], a_val: int, c_val: int, bits_b: int, horizon_l: int, milp_time_limit: float = 5.0
) -> Dict[str, object]:
    """Solve SA-1 LP (with exact Fraction Farkas dual if UNSAT) and `{0, 1}` MILP."""
    if not HAS_SCIPY:
        return {"has_scipy": False, "lp_status": "SKIPPED", "milp_status": "SKIPPED", "exact_viols": 0}
    n_vars = int(poly["n_vars"])  # type: ignore[arg-type]
    eq_rows, ub_rows = poly["eq_rows"], poly["ub_rows"]  # type: ignore[assignment]
    w_idx, x_vars = poly["w_indices"], poly["x_vars"]  # type: ignore[assignment]
    a_eq, b_eq = _rows_to_csc(eq_rows, n_vars), list(map(lambda r: r[1], eq_rows))
    a_ub, b_ub = _rows_to_csc(ub_rows, n_vars), list(map(lambda r: r[1], ub_rows))
    c_lp = [0.0] * n_vars
    reduce(lambda _a, wi: c_lp.__setitem__(wi, -1.0), w_idx, None)
    lp_res = _scipy_linprog(c=c_lp, A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=(0.0, 1.0), method="highs")
    out: Dict[str, object] = {"has_scipy": True, "n_vars": n_vars, "n_eq": len(eq_rows), "n_ub": len(ub_rows), "exact_viols": 0}
    if lp_res.status == 0 and lp_res.x is not None:
        xv = lp_res.x
        w_vals = tuple(map(lambda i: round(float(xv[i]), 4), w_idx))
        x0_vals = tuple(map(lambda i: round(float(xv[i]), 4), x_vars[0][:bits_b]))
        defect = max(map(lambda v: min(float(v), 1.0 - float(v)), xv), default=0.0)
        out.update({
            "lp_status": "PhantomFeasible" if defect > 1e-4 else "IntegerFeasible",
            "lp_ballot_slack": round(-float(lp_res.fun) - float(m_min_strict_ballot(horizon_l)), 6),
            "lp_boolean_defect": round(defect, 6), "lp_w_sum": round(-float(lp_res.fun), 6),
            "lp_frac_w_count": sum(map(lambda v: int(0.01 < v < 0.99), w_vals)),
            "lp_x0_bits_head": x0_vals[:min(10, len(x0_vals))], "lp_w_head": w_vals[:min(12, len(w_vals))],
            "exact_farkas_valid": False,
        })
    elif lp_res.status == 2:
        aux_ub = _rows_to_csc(tuple(map(lambda r: (r[0] + [(n_vars, -1.0)], r[1]), ub_rows)), n_vars + 1)
        aux_res = _scipy_linprog(c=[0.0] * n_vars + [1.0], A_ub=aux_ub, b_ub=b_ub, A_eq=_rows_to_csc(eq_rows, n_vars + 1), b_eq=b_eq, bounds=[(0.0, 1.0)] * n_vars + [(0.0, None)], method="highs")
        lam_r = tuple(map(lambda v: -float(v), aux_res.eqlin.marginals)) if aux_res.eqlin is not None else ()
        mu_r = tuple(map(lambda v: -float(v), aux_res.ineqlin.marginals)) if aux_res.ineqlin is not None else ()
        f_ok, f_gap = _verify_farkas_exact(eq_rows, ub_rows, n_vars, lam_r, mu_r)
        out.update({"lp_status": "LP_INFEASIBLE", "exact_farkas_valid": f_ok, "farkas_gap": f_gap})
    else:
        out.update({"lp_status": f"STATUS_{lp_res.status}", "exact_farkas_valid": False})

    t0 = time.perf_counter()
    m_res = _scipy_milp(c=[0.0] * n_vars, integrality=[1] * n_vars, bounds=_scipy_Bounds(0.0, 1.0), constraints=[_scipy_LinearConstraint(a_eq, b_eq, b_eq), _scipy_LinearConstraint(a_ub, -float("inf"), b_ub)], options={"time_limit": float(milp_time_limit)})
    elapsed = round(time.perf_counter() - t0, 4)
    if m_res.status == 0 and m_res.x is not None:
        x0_int = reduce(lambda a, i: a | ((int(round(float(m_res.x[x_vars[0][i]]))) & 1) << i), range(bits_b), 0)
        viols = 0 if _orbit_strict_ballot_len(a_val, c_val, x0_int, horizon_l, False) >= horizon_l else 1
        out.update({"milp_status": "SAT", "milp_witness_x0": x0_int, "milp_elapsed_s": elapsed, "exact_viols": viols})
    elif m_res.status == 2:
        out.update({"milp_status": "UNSAT", "milp_witness_x0": None, "milp_elapsed_s": elapsed})
    else:
        out.update({"milp_status": f"TIME_LIMIT_OR_{m_res.status}", "milp_witness_x0": None, "milp_elapsed_s": elapsed})
    return out


# --- Pillar 3: F_2 Quadratic Carry Ideal, Unit/XOR Prop, Macaulay PC, ANF ---

def _f2_add(p: _F2Poly, q: _F2Poly) -> _F2Poly:
    return p ^ q


def _f2_mul_monom(p: _F2Poly, mon: _Monom) -> _F2Poly:
    ms = frozenset(mon)
    return reduce(lambda acc, m: acc ^ frozenset((tuple(sorted(ms | frozenset(m))),)), p, frozenset())


def _f2_mul(p: _F2Poly, q: _F2Poly) -> _F2Poly:
    if not p or not q:
        return frozenset()
    p, q = (q, p) if len(p) > len(q) else (p, q)
    return reduce(lambda acc, m: acc ^ _f2_mul_monom(q, m), p, frozenset())


def _f2_const(val: int) -> _F2Poly:
    return frozenset(((),)) if (val & 1) else frozenset()


def _f2_var(idx: int) -> _F2Poly:
    return frozenset(((idx,),))


def _poly_deg(p: _F2Poly) -> int:
    return max(map(len, p), default=-1)


def _f2_eval(poly: _F2Poly, vals: Sequence[int]) -> int:
    return reduce(lambda a, m: a ^ int(all(map(lambda v: vals[v] == 1, m))), poly, 0)


def _f2_ripple_adder(polys: List[_F2Poly], alloc: Callable[[str], int], tag: str, width: int, a_ps: Tuple[_F2Poly, ...], b_ps: Tuple[_F2Poly, ...], cin: int) -> Tuple[_F2Poly, ...]:
    def _bit(acc: Tuple[Tuple[_F2Poly, ...], _F2Poly], i: int) -> Tuple[Tuple[_F2Poly, ...], _F2Poly]:
        s_seq, k_cur = acc
        ap, bp = a_ps[i], b_ps[i]
        s_p = _f2_add(_f2_add(ap, bp), k_cur)
        kp_e = _f2_add(_f2_add(_f2_mul(ap, bp), _f2_mul(ap, k_cur)), _f2_mul(bp, k_cur))
        if i + 1 >= width or len(kp_e) <= 1:
            return (s_seq + (s_p,), kp_e)
        kp_v = _f2_var(alloc(f"{tag}_k_{i+1}"))
        polys.append(_f2_add(kp_v, kp_e))
        return (s_seq + (s_p,), kp_v)
    return reduce(_bit, range(width), ((), _f2_const(cin)))[0]


def build_f2_carry_polynomial_system(a_val: int, c_val: int, bits_b: int, horizon_l: int, dyadic_shell: bool = False) -> Dict[str, object]:
    """Build exact deg <= 2 Boolean ideal over `F_2[x, k, cnt]/(v^2-v)` with unary strict-ballot counter."""
    widths = _bit_widths_by_t(a_val, c_val, bits_b, horizon_l)
    names: List[str] = []
    polys: List[_F2Poly] = []

    def alloc(nm: str) -> int:
        names.append(nm)
        return len(names) - 1

    x_vars = tuple(map(lambda t: tuple(map(lambda i: alloc(f"x_{t}_{i}"), range(widths[t]))), range(horizon_l + 1)))
    polys.append(_f2_add(_f2_var(x_vars[0][0]), _f2_const(1)))
    reduce(lambda _a, i: polys.append(_f2_var(x_vars[0][i])), range(bits_b, widths[0]), None)
    if dyadic_shell and bits_b - 1 < widths[0]:
        polys.append(_f2_add(_f2_var(x_vars[0][bits_b - 1]), _f2_const(1)))
    m_cap = m_min_strict_ballot(horizon_l)

    def _step(prev_cnt: Tuple[_F2Poly, ...], t: int) -> Tuple[_F2Poly, ...]:
        wt_c, wt_n, xc, xn = widths[t], widths[t + 1], x_vars[t], x_vars[t + 1]
        if a_val == 3:
            delta = (c_val + 1) // 2
            a_ps = tuple(map(lambda i: _f2_var(xc[i]) if i < wt_c else frozenset(), range(wt_n)))
            b_ps = tuple(map(lambda i: _f2_var(xc[i + 1]) if i + 1 < wt_c else frozenset(), range(wt_n)))
            mid_ps = _f2_ripple_adder(polys, alloc, f"m{t}", wt_n, a_ps, b_ps, delta & 1)
            d_hi = delta & ~1
            odd_ps = _f2_ripple_adder(polys, alloc, f"d{t}", wt_n, mid_ps, tuple(map(lambda i: _f2_const((d_hi >> i) & 1), range(wt_n))), 0) if d_hi else mid_ps
        else:
            a_ps = tuple(map(lambda i: _f2_var(xc[i - 1]) if (i >= 1 and i - 1 < wt_c) else frozenset(), range(wt_n)))
            b_ps = tuple(map(lambda i: _f2_var(xc[i + 1]) if i + 1 < wt_c else frozenset(), range(wt_n)))
            odd_ps = _f2_ripple_adder(polys, alloc, f"f{t}", wt_n, a_ps, b_ps, 1)
        wt_p = _f2_var(xc[0])
        reduce(lambda _a, i: polys.append(_f2_add(_f2_var(xn[i]), _f2_add(_f2_var(xc[i + 1]) if i + 1 < wt_c else frozenset(), _f2_mul(wt_p, _f2_add(odd_ps[i], _f2_var(xc[i + 1]) if i + 1 < wt_c else frozenset()))))), range(wt_n), None)

        def _upd_cnt(m: int) -> _F2Poly:
            if m == 0:
                return _f2_const(1)
            if m > t + 1:
                return frozenset()
            expr = _f2_add(prev_cnt[m], _f2_mul(wt_p, _f2_add(prev_cnt[m - 1], prev_cnt[m])))
            if len(expr) <= 1 or _poly_deg(expr) == 0:
                return expr
            cv = _f2_var(alloc(f"cnt_{t+1}_{m}"))
            polys.append(_f2_add(cv, expr))
            return cv

        nxt_cnt = tuple(map(_upd_cnt, range(m_cap + 1)))
        m_req = m_min_strict_ballot(t + 1)
        if m_req <= m_cap:
            polys.append(_f2_add(nxt_cnt[m_req], _f2_const(1)))
        return nxt_cnt

    reduce(_step, range(horizon_l), (_f2_const(1),) + (frozenset(),) * m_cap)
    clean_polys = tuple(sorted(frozenset(filter(bool, polys)), key=lambda p: (len(p), sorted(p))))
    return {"a_val": a_val, "c_val": c_val, "bits_b": bits_b, "horizon_l": horizon_l, "widths": widths, "var_names": tuple(names), "n_vars": len(names), "x_vars": x_vars, "polys": clean_polys}


def verify_orbit_satisfies_f2_system(poly_sys: Dict[str, object], a_val: int, c_val: int, x0: int) -> int:
    """Certify 0 polynomial violations on a genuine surviving integer orbit."""
    names, widths, horizon_l, polys = poly_sys["var_names"], poly_sys["widths"], int(poly_sys["horizon_l"]), poly_sys["polys"]  # type: ignore[assignment,arg-type]
    nid = dict(map(lambda iv: (iv[1], iv[0]), enumerate(names)))
    vals, smap = [0] * len(names), ShortcutMap(a_val, c_val)

    def _tk(tag: str, wt_n: int, x_a: int, x_b: int, sh_a: int, sh_b: int, cin: int) -> None:
        def _c(k_cur: int, i: int) -> int:
            ai = ((x_a >> (i + sh_a)) & 1) if (i + sh_a) >= 0 else 0
            bi = ((x_b >> (i + sh_b)) & 1) if (i + sh_b) >= 0 else 0
            kp = (ai + bi + k_cur) >> 1
            if f"{tag}_k_{i+1}" in nid:
                vals[nid[f"{tag}_k_{i+1}"]] = kp
            return kp
        reduce(_c, range(wt_n), cin)

    def _fill(acc: Tuple[int, int], t: int) -> Tuple[int, int]:
        x_cur, m_cur = acc
        reduce(lambda _a, i: vals.__setitem__(nid[f"x_{t}_{i}"], (x_cur >> i) & 1), range(widths[t]), None)
        if t >= horizon_l:
            return acc
        wt_n, (_, mid_v, delta) = widths[t + 1], _odd_step_components(a_val, c_val, x_cur)
        if a_val == 3:
            _tk(f"m{t}", wt_n, x_cur, x_cur, 0, 1, delta & 1)
            if delta & ~1:
                _tk(f"d{t}", wt_n, mid_v, delta & ~1, 0, 0, 0)
        else:
            _tk(f"f{t}", wt_n, x_cur, x_cur, -1, 1, 1)
        m_nxt = m_cur + (x_cur & 1)
        reduce(lambda _a, m: vals.__setitem__(nid[f"cnt_{t+1}_{m}"], int(m_nxt >= m)) if f"cnt_{t+1}_{m}" in nid else None, range(1, t + 2), None)
        return (smap.step(x_cur), m_nxt)

    reduce(_fill, range(horizon_l + 1), (x0, 0))
    return sum(map(lambda p: _f2_eval(p, vals), polys))


def _substitute_poly(p: _F2Poly, subst: Dict[int, _F2Poly]) -> _F2Poly:
    return reduce(lambda acc, m: acc ^ reduce(lambda a, v: _f2_mul(a, subst[v]) if v in subst else _f2_mul_monom(a, (v,)), m, _f2_const(1)), p, frozenset())


def _rref_linear_f2(lin_polys: Sequence[_F2Poly]) -> Tuple[bool, Dict[int, _F2Poly]]:
    def _elim(acc: Tuple[Dict[int, _F2Poly], bool], p_in: _F2Poly) -> Tuple[Dict[int, _F2Poly], bool]:
        pmap, bad = acc
        if bad:
            return acc
        p_red = reduce(lambda cur, kv: (cur ^ kv[1] ^ _f2_var(kv[0])) if (kv[0],) in cur else cur, pmap.items(), p_in)
        if not p_red:
            return acc
        if p_red == _f2_const(1):
            return (pmap, True)
        piv_v = max(map(lambda m: m[0], filter(bool, p_red)))
        rhs = p_red ^ _f2_var(piv_v)
        nmap = dict(map(lambda kv: (kv[0], (kv[1] ^ rhs ^ _f2_var(piv_v)) if (piv_v,) in kv[1] else kv[1]), pmap.items()))
        nmap[piv_v] = rhs
        return (nmap, False)
    out_map, is_bad = reduce(_elim, lin_polys, ({}, False))
    return (is_bad, out_map)


def run_f2_unit_xor_propagation(poly_sys: Dict[str, object], max_rounds: int = 12) -> Dict[str, object]:
    """Fixed-point linear XOR-Gaussian + unit-constant propagation on an F_2 polynomial system."""
    polys, n_vars = poly_sys["polys"], int(poly_sys["n_vars"])  # type: ignore[assignment,arg-type]

    def _round(acc: Tuple[Tuple[_F2Poly, ...], Dict[int, _F2Poly], bool, bool], _r: int) -> Tuple[Tuple[_F2Poly, ...], Dict[int, _F2Poly], bool, bool]:
        cur_p, all_sub, bad, done = acc
        if bad or done:
            return acc
        if _f2_const(1) in cur_p:
            return (cur_p, all_sub, True, True)
        lins = tuple(filter(lambda p: 0 <= _poly_deg(p) <= 1, cur_p))
        if not lins:
            return (cur_p, all_sub, False, True)
        is_bad, pmap = _rref_linear_f2(lins)
        if is_bad or not pmap:
            return (cur_p, all_sub, is_bad, True)
        nxt_p = tuple(sorted(frozenset(filter(bool, map(lambda p: _substitute_poly(p, pmap), cur_p))), key=lambda q: (len(q), sorted(q))))
        return (nxt_p, {**all_sub, **pmap}, _f2_const(1) in nxt_p, _f2_const(1) in nxt_p)

    rem_p, sub_all, is_unsat, _ = reduce(_round, range(max_rounds), (polys, {}, False, False))
    rem_vars = tuple(sorted(frozenset(chain.from_iterable(chain.from_iterable(rem_p)))))
    return {"n_vars_orig": n_vars, "n_vars_eliminated": len(sub_all), "n_vars_remaining": len(rem_vars), "rem_vars": rem_vars, "n_polys_remaining": len(rem_p), "rem_polys": rem_p, "unsat_unit_xor": is_unsat, "max_deg_remaining": max(map(_poly_deg, rem_p), default=0)}


def _row_reduces_const_one(row_masks: Tuple[int, ...], n_nonconst_cols: int) -> Tuple[int, bool]:
    def _elim(acc: Tuple[int, Tuple[int, ...], bool], col: int) -> Tuple[int, Tuple[int, ...], bool]:
        rk, rows, hit = acc
        if hit or (1 in rows):
            return (rk, rows, True)
        bit = 1 << col
        piv_i = next(filter(lambda i: (rows[i] & bit) != 0, range(len(rows))), None)
        if piv_i is None:
            return acc
        piv = rows[piv_i]
        nxt = tuple(map(lambda r: (r ^ piv) if (r & bit) != 0 else r, map(lambda i: rows[i], filter(lambda i: i != piv_i, range(len(rows))))))
        return (rk + 1, nxt, 1 in nxt)
    rk, rows_end, hit = reduce(_elim, range(n_nonconst_cols, 0, -1), (0, row_masks, 1 in row_masks))
    return (rk, hit or (1 in rows_end))


def run_f2_macaulay_pc(prop_res: Dict[str, object], max_deg: int = 2, max_cols: int = 2500) -> Dict[str, object]:
    """Exact degree <= max_deg Macaulay F_2 Polynomial Calculus refutation test."""
    if bool(prop_res["unsat_unit_xor"]):
        return {"max_deg": max_deg, "pc_unsat_certified": True, "matrix_rank": 0, "n_monomials": 1, "n_rows": 0, "skipped": False}
    rem_polys, rem_vars = prop_res["rem_polys"], prop_res["rem_vars"]  # type: ignore[assignment]
    if not rem_polys:
        return {"max_deg": max_deg, "pc_unsat_certified": False, "matrix_rank": 0, "n_monomials": 0, "n_rows": 0, "skipped": False}
    nv = len(rem_vars)
    est_rows = sum(map(lambda p: sum(map(lambda d: 1 if d == 0 else (nv if d == 1 else (nv * (nv - 1) // 2)), range(max(0, max_deg - _poly_deg(p)) + 1))), rem_polys))
    if est_rows > max_cols * 4 or (nv > 45 and max_deg >= 3):
        return {"max_deg": max_deg, "pc_unsat_certified": False, "skipped": True, "reason": "budget_exceeded", "est_rows": est_rows}
    _sh = lambda p: () if (max_deg - _poly_deg(p)) < 0 else tuple(map(lambda m: _f2_mul_monom(p, m), ((),) + tuple(chain.from_iterable(map(lambda d: tuple(combinations(rem_vars, d)), range(1, max_deg - _poly_deg(p) + 1))))))
    mac_polys = tuple(frozenset(filter(bool, chain.from_iterable(map(_sh, rem_polys)))))
    all_monoms = tuple(sorted(frozenset(chain.from_iterable(mac_polys)) - frozenset(((),)), key=lambda m: (len(m), m)))
    if len(all_monoms) + 1 > max_cols:
        return {"max_deg": max_deg, "pc_unsat_certified": False, "skipped": True, "reason": "col_cap", "n_monomials": len(all_monoms) + 1}
    midx: Dict[_Monom, int] = {(): 0}
    midx.update(map(lambda im: (im[1], im[0] + 1), enumerate(all_monoms)))
    row_masks = tuple(sorted(frozenset(map(lambda p: reduce(lambda a, m: a | (1 << midx[m]), p, 0), mac_polys))))
    rk, hit_one = _row_reduces_const_one(row_masks, len(all_monoms))
    return {"max_deg": max_deg, "pc_unsat_certified": hit_one, "matrix_rank": rk, "n_monomials": len(all_monoms) + 1, "n_rows": len(row_masks), "skipped": False}


def run_sympy_gf2_groebner_check(prop_res: Dict[str, object], max_vars: int = 28) -> Dict[str, object]:
    """Surgical `HAS_SYMPY`-guarded `sp.groebner(..., domain=sp.GF(2))` verification."""
    if not HAS_SYMPY:
        return {"has_sympy": False, "skipped": True}
    if bool(prop_res["unsat_unit_xor"]):
        return {"has_sympy": True, "skipped": False, "gb_unsat": True, "n_basis": 1}
    rem_vars, rem_polys = prop_res["rem_vars"], prop_res["rem_polys"]  # type: ignore[assignment]
    if len(rem_vars) > max_vars or not rem_vars:
        return {"has_sympy": True, "skipped": True, "n_vars_rem": len(rem_vars)}
    syms = dict(map(lambda v: (v, _sp.Symbol(f"v{v}")), rem_vars))
    slist = tuple(map(lambda v: syms[v], rem_vars))
    gens = list(map(lambda p: reduce(lambda acc, m: acc + reduce(lambda ma, v: ma * syms[v], m, _sp.Integer(1)), p, _sp.Integer(0)), rem_polys)) + list(map(lambda s: s * s - s, slist))
    gb = _sp.groebner(gens, *slist, order="grevlex", domain=_sp.GF(2))
    return {"has_sympy": True, "skipped": False, "gb_unsat": bool(len(gb.polys) == 1 and gb.polys[0].as_expr() == 1), "n_basis": len(gb.polys), "n_vars_rem": len(rem_vars)}


def forward_parity_anf_diffusion(a_val: int, c_val: int, bits_b: int, max_t: int = 16) -> Dict[str, object]:
    """Compute exact F_2 ANF degree and monomial density of `w_t(u)` on odd `x0 in [1, 2^B)`."""
    n_vars, smap = bits_b - 1, ShortcutMap(a_val, c_val)
    init_xs = tuple(map(lambda u: (u << 1) | 1, range(1 << n_vars)))

    def _step(acc: Tuple[Tuple[int, ...], Tuple[Dict[str, object], ...]], t: int) -> Tuple[Tuple[int, ...], Tuple[Dict[str, object], ...]]:
        cur_xs, hist = acc
        st = anf_degree_and_density(f2_mobius_anf(tuple(map(lambda x: x & 1, cur_xs)), n_vars), n_vars)
        return (tuple(map(lambda x: smap.step(x) if x > 0 else 0, cur_xs)), hist + ({"t": t, "anf_deg": st["anf_deg"], "anf_density": st["anf_density"]},))

    _, rows = reduce(_step, range(max_t + 1), (init_xs, ()))
    return {"a_val": a_val, "c_val": c_val, "bits_b": bits_b, "n_vars": n_vars, "rows": rows, "sat_t": next(map(lambda r: int(r["t"]), filter(lambda r: int(r["anf_deg"]) >= n_vars - 1, rows)), None)}


# APAF Bioinformatics | bit_circuit_proof_ops.py | Approved | 2026-12-22
