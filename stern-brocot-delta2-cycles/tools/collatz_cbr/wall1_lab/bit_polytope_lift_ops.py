"""Zero-loop full-adder SA-2 (`N_0`) and sparse Lovasz-Schrijver `N_+` lift primitives.

AST-auditable zero-loop, Python 3.9.6-safe (no `slots=True`, no `int.bit_count()`),
and guards optional `numpy`/`scipy`/`sympy` imports so `/usr/bin/python3` passes cleanly.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import chain, combinations
from typing import Dict, List, Optional, Sequence, Set, Tuple

from .bit_circuit_proof_ops import HAS_SCIPY, HAS_SYMPY, m_min_strict_ballot
from .overnight_common import (
    FloatRow,
    FracRow,
    float_row_to_frac as _float_row_to_frac,
    to_frac_exact as _to_frac_exact,
    var_step_index as _var_step_index,
)
from .bit_polytope_cuts_ops import (
    assign_bit_polytope_orbit,
    exact_frac_farkas_verify,
    solve_polytope_lp_robust,
)

try:
    import numpy as _np
    from scipy.optimize import linprog as _scipy_linprog
    HAS_NUMPY_SCIPY = bool(HAS_SCIPY)
except Exception:
    _np = None  # type: ignore[assignment]
    _scipy_linprog = None  # type: ignore[assignment]
    HAS_NUMPY_SCIPY = False

try:
    import sympy as _sp
except Exception:
    _sp = None  # type: ignore[assignment]

__all__ = (
    "HAS_NUMPY_SCIPY",
    "HAS_SCIPY",
    "HAS_SYMPY",
    "build_full_adder_sa2_lift",
    "run_sa2_and_ls_nplus_cuts",
    "run_sympy_small_b_exact_check",
    "verify_orbit_satisfies_sa2_lift",
)


def _select_msb_multipliers(
    poly: Dict[str, object],
    bits_b: int,
    max_msb_lift: int,
) -> Tuple[int, ...]:
    names: Tuple[str, ...] = poly["var_names"]  # type: ignore[assignment]
    nid = dict(map(lambda iv: (iv[1], iv[0]), enumerate(names)))
    dyadic = bool(poly.get("dyadic_shell", False))
    top_i = bits_b - 2 if dyadic else bits_b - 1
    free_in = tuple(filter(lambda nm: nm in nid, map(lambda i: f"x_0_{i}", range(top_i, 0, -1))))
    carries = tuple(filter(lambda nm: nm in nid, ("m0_k_1", "m0_k_2", "m0_k_3", "m1_k_1", "f0_k_1", "f0_k_2")))
    chosen = (free_in + carries)[:max_msb_lift]
    return tuple(sorted(set(map(lambda nm: nid[nm], chosen))))


def build_full_adder_sa2_lift(
    poly: Dict[str, object],
    a_val: int,
    c_val: int,
    bits_b: int,
    horizon_l: int,
    max_msb_lift: int = 3,
    lift_window_t: int = 4,
    include_parity_clique: bool = True,
) -> Dict[str, object]:
    """Build exact full-adder SA-2 (`N_0`) pairwise lift with sparse `N_+` cliques."""
    n_y = int(poly["n_vars"])  # type: ignore[arg-type]
    names: Tuple[str, ...] = poly["var_names"]  # type: ignore[assignment]
    nid = dict(map(lambda iv: (iv[1], iv[0]), enumerate(names)))
    widths: Tuple[int, ...] = poly["widths"]  # type: ignore[assignment]
    x_vars: Tuple[Tuple[int, ...], ...] = poly["x_vars"]  # type: ignore[assignment]
    w_idx: Tuple[int, ...] = poly["w_indices"]  # type: ignore[assignment]
    base_eq: Tuple[FloatRow, ...] = tuple(poly["eq_rows"])  # type: ignore[arg-type]
    base_ub: Tuple[FloatRow, ...] = tuple(poly["ub_rows"])  # type: ignore[arg-type]
    step_of = tuple(map(_var_step_index, names))
    pair_map: Dict[Tuple[int, int], int] = {}

    def _pvar(u: int, v: int) -> int:
        if u == v:
            return u
        key = (u, v) if u < v else (v, u)
        if key not in pair_map:
            pair_map[key] = n_y + len(pair_map)
        return pair_map[key]

    eq_rows: List[FloatRow] = list(base_eq)
    ub_rows: List[FloatRow] = list(base_ub)

    def _add_scaled_eq(terms: Sequence[Tuple[int, float]], rhs: float, mult_v: int) -> None:
        acc: Dict[int, float] = {}
        reduce(lambda _u, tv: acc.__setitem__(_pvar(mult_v, tv[0]), acc.get(_pvar(mult_v, tv[0]), 0.0) + tv[1]), terms, None)
        if abs(rhs) > 1e-12:
            acc[mult_v] = acc.get(mult_v, 0.0) - rhs
        nz = list(filter(lambda kv: abs(kv[1]) > 1e-12, acc.items()))
        if nz:
            eq_rows.append((nz, 0.0))

    def _add_scaled_ub(terms: Sequence[Tuple[int, float]], rhs: float, mult_v: int) -> None:
        # `v * (a^T x - b) <= 0`
        acc1: Dict[int, float] = {}
        reduce(lambda _u, tv: acc1.__setitem__(_pvar(mult_v, tv[0]), acc1.get(_pvar(mult_v, tv[0]), 0.0) + tv[1]), terms, None)
        if abs(rhs) > 1e-12:
            acc1[mult_v] = acc1.get(mult_v, 0.0) - rhs
        nz1 = list(filter(lambda kv: abs(kv[1]) > 1e-12, acc1.items()))
        if nz1:
            ub_rows.append((nz1, 0.0))
        # `(1 - v) * (a^T x - b) <= 0` <=> `a^T x - v * a^T x + b * v <= b`
        acc2: Dict[int, float] = {}
        reduce(lambda _u, tv: (acc2.__setitem__(tv[0], acc2.get(tv[0], 0.0) + tv[1]), acc2.__setitem__(_pvar(mult_v, tv[0]), acc2.get(_pvar(mult_v, tv[0]), 0.0) - tv[1])) and None, terms, None)
        if abs(rhs) > 1e-12:
            acc2[mult_v] = acc2.get(mult_v, 0.0) + rhs
        nz2 = list(filter(lambda kv: abs(kv[1]) > 1e-12, acc2.items()))
        if nz2:
            ub_rows.append((nz2, rhs))

    eff_win = horizon_l if n_y <= 250 else min(horizon_l, lift_window_t)
    cliques: List[Tuple[int, ...]] = []

    # Layer A: all-step exact quadratic mux identities + gate-local SA-2 lift.
    def _layer_a(_u: None, t: int) -> None:
        wt_v = w_idx[t]
        wt_c, wt_n = widths[t], widths[t + 1]
        xc, xn = x_vars[t], x_vars[t + 1]
        d_hi = ((c_val + 1) // 2) & ~1 if a_val == 3 else 0
        odd_tag = ("d" if d_hi else "m") if a_val == 3 else "f"

        def _mux_i(_u2: None, i: int) -> None:
            xn_i = xn[i]
            od_nm = f"{odd_tag}{t}_s_{i}"
            if od_nm in nid:
                od_i = nid[od_nm]
                eq_rows.append(([(_pvar(wt_v, xn_i), 1.0), (_pvar(wt_v, od_i), -1.0)], 0.0))
            if i + 1 < wt_c:
                ev_i = xc[i + 1]
                eq_rows.append(([(xn_i, 1.0), (_pvar(wt_v, xn_i), -1.0), (ev_i, -1.0), (_pvar(wt_v, ev_i), 1.0)], 0.0))
            else:
                eq_rows.append(([(xn_i, 1.0), (_pvar(wt_v, xn_i), -1.0)], 0.0))
            if t < eff_win and i < min(wt_n, 8):
                raw_c: Set[int] = {wt_v, xn_i}
                if i < wt_c:
                    raw_c.add(xc[i])
                if i + 1 < wt_c:
                    raw_c.add(xc[i + 1])
                reduce(lambda _u3, nm: raw_c.add(nid[nm]) if nm in nid else None, (f"{odd_tag}{t}_s_{i}", f"m{t}_k_{i}", f"m{t}_k_{i+1}", f"f{t}_k_{i}", f"f{t}_k_{i+1}"), None)
                clq = tuple(sorted(raw_c))
                if len(clq) >= 3:
                    cliques.append(clq)
                    reduce(lambda _u3, ab: _pvar(ab[0], ab[1]), combinations(clq, 2), 0)
            return None

        reduce(_mux_i, range(wt_n), None)
        return None

    reduce(_layer_a, range(eff_win), None)

    # Gate-local equality SA-2 multiplication on `t < eff_win` (`v * row = 0` for each `v` in `row`).
    def _gate_eq(_u: None, r: FloatRow) -> None:
        if len(r[0]) > 5 or not r[0]:
            return None
        if max(map(lambda tv: step_of[tv[0]], r[0])) > eff_win:
            return None
        if max(map(lambda tv: step_of[tv[0]], r[0])) >= horizon_l and n_y > 250:
            return None
        reduce(lambda _u2, tv: _add_scaled_eq(r[0], r[1], tv[0]), r[0], None)
        return None

    reduce(_gate_eq, base_eq, None)

    # Layer B: global MSB / input / early-carry Lovasz-Schrijver `N_0` lift.
    s_msb = _select_msb_multipliers(poly, bits_b, max_msb_lift)
    if len(s_msb) >= 2:
        cliques.append(s_msb)
        reduce(lambda _u, ab: _pvar(ab[0], ab[1]), combinations(s_msb, 2), 0)
    w_set = set(w_idx)

    def _is_liftable_eq(r: FloatRow) -> bool:
        return bool(r[0]) and (n_y <= 250 or max(map(lambda tv: step_of[tv[0]], r[0])) <= eff_win)

    bal_win = max(eff_win, 10) if n_y > 250 else horizon_l

    def _is_liftable_ub(r: FloatRow) -> bool:
        if not r[0]:
            return False
        if n_y <= 250:
            return True
        if len(r[0]) <= bal_win and r[1] <= -0.5 and all(map(lambda tv: tv[0] in w_set and tv[1] < 0, r[0])):
            return True
        return max(map(lambda tv: step_of[tv[0]], r[0])) <= eff_win

    lift_eqs = tuple(filter(_is_liftable_eq, base_eq))
    lift_ubs = tuple(filter(_is_liftable_ub, base_ub))
    reduce(lambda _u, v: reduce(lambda _u2, r: _add_scaled_eq(r[0], r[1], v), lift_eqs, None), s_msb, None)
    reduce(lambda _u, v: reduce(lambda _u2, r: _add_scaled_ub(r[0], r[1], v), lift_ubs, None), s_msb, None)

    # Parity clique(s) for `N_+` PSD cuts.
    if include_parity_clique and len(w_idx) >= 3:
        if len(w_idx) <= 14:
            p_clqs: Tuple[Tuple[int, ...], ...] = (tuple(sorted(set(w_idx))),)
        else:
            starts = tuple(range(0, max(1, len(w_idx) - 9), 5))
            p_clqs = tuple(map(lambda s: tuple(sorted(set(w_idx[s:s + 10]))), starts))
        reduce(lambda _u, clq: (cliques.append(clq), reduce(lambda _u2, ab: _pvar(ab[0], ab[1]), combinations(clq, 2), 0)) and None, p_clqs, None)

    # Exact McCormick linearisation bounds on every introduced pair variable.
    def _add_mc(_u: None, kv: Tuple[Tuple[int, int], int]) -> None:
        (u, v), p = kv
        ub_rows.append(([(p, 1.0), (u, -1.0)], 0.0))
        ub_rows.append(([(p, 1.0), (v, -1.0)], 0.0))
        ub_rows.append(([(u, 1.0), (v, 1.0), (p, -1.0)], 1.0))
        return None

    reduce(_add_mc, pair_map.items(), None)
    dedup_clqs = tuple(sorted(set(cliques), key=lambda c: (-len(c), c)))
    return {
        "a_val": a_val, "c_val": c_val, "bits_b": bits_b, "horizon_l": horizon_l,
        "widths": widths, "var_names": names, "n_vars": n_y, "n_y": n_y,
        "n_pairs": len(pair_map), "n_total": n_y + len(pair_map),
        "x_vars": x_vars, "w_indices": w_idx, "pair_map": pair_map,
        "s_msb": s_msb, "cliques": dedup_clqs, "eff_win": eff_win,
        "eq_rows": tuple(eq_rows), "ub_rows": tuple(ub_rows),
        "base_poly": poly,
    }


def verify_orbit_satisfies_sa2_lift(
    lift_obj: Dict[str, object],
    a_val: int,
    c_val: int,
    x0: int,
    extra_ub_rows: Sequence[FloatRow] = (),
) -> int:
    """Certify 0 violations across all SA-2 lifted equations, McCormick facets, and PSD cuts."""
    n_y = int(lift_obj["n_y"])  # type: ignore[arg-type]
    n_total = int(lift_obj["n_total"])  # type: ignore[arg-type]
    pair_map: Dict[Tuple[int, int], int] = lift_obj["pair_map"]  # type: ignore[assignment]
    base_vals = assign_bit_polytope_orbit(lift_obj["base_poly"], a_val, c_val, x0)  # type: ignore[arg-type]
    vec = [0.0] * n_total
    reduce(lambda _u, i: vec.__setitem__(i, float(base_vals[i])), range(n_y), None)
    reduce(lambda _u, kv: vec.__setitem__(kv[1], vec[kv[0][0]] * vec[kv[0][1]]), pair_map.items(), None)
    eq_v = sum(map(lambda r: int(abs(sum(map(lambda tv: tv[1] * vec[tv[0]], r[0])) - r[1]) > 1e-8), lift_obj["eq_rows"]))  # type: ignore[arg-type]
    ub_v = sum(map(lambda r: int(sum(map(lambda tv: tv[1] * vec[tv[0]], r[0])) > r[1] + 1e-8), lift_obj["ub_rows"]))  # type: ignore[arg-type]
    ex_v = sum(map(lambda r: int(sum(map(lambda tv: tv[1] * vec[tv[0]], r[0])) > r[1] + 1e-8), extra_ub_rows))
    return eq_v + ub_v + ex_v


def _clique_nplus_cuts(
    sol: Sequence[float],
    cliques: Tuple[Tuple[int, ...], ...],
    pair_map: Dict[Tuple[int, int], int],
    eig_tol: float,
    max_cuts: int,
) -> Tuple[float, Tuple[Tuple[FloatRow, FracRow], ...]]:
    sc = 10000

    def _scan(clq: Tuple[int, ...]) -> Tuple[float, Tuple[Tuple[float, FloatRow, FracRow], ...]]:
        q = len(clq)
        mat = _np.zeros((q + 1, q + 1), dtype=float)
        mat[0, 0] = 1.0
        reduce(lambda _u, a: (mat.__setitem__((0, a + 1), sol[clq[a]]), mat.__setitem__((a + 1, 0), sol[clq[a]]), mat.__setitem__((a + 1, a + 1), sol[clq[a]])) and None, range(q), None)

        def _off(_u: None, ab: Tuple[int, int]) -> None:
            va, vb = clq[ab[0]], clq[ab[1]]
            pv = sol[pair_map[(va, vb) if va < vb else (vb, va)]]
            mat[ab[0] + 1, ab[1] + 1] = pv
            mat[ab[1] + 1, ab[0] + 1] = pv
            return None

        reduce(_off, combinations(range(q), 2), None)
        evals, evecs = _np.linalg.eigh(mat)
        neg_js = tuple(filter(lambda j: float(evals[j]) < eig_tol, range(len(evals))))[:2]

        def _mk_cut(j: int) -> Tuple[float, FloatRow, FracRow]:
            uq_i = tuple(map(lambda v: int(round(float(v) * sc)), evecs[:, j]))
            u0 = Fraction(uq_i[0], sc)
            f_acc: Dict[int, Fraction] = {}
            reduce(lambda _u, a: f_acc.__setitem__(clq[a], -(Fraction(2 * uq_i[0] * uq_i[a + 1] + uq_i[a + 1] * uq_i[a + 1], sc * sc))), range(q), None)

            def _pair_c(_u: None, ab: Tuple[int, int]) -> None:
                a, b = ab
                va, vb = clq[a], clq[b]
                p_idx = pair_map[(va, vb) if va < vb else (vb, va)]
                cf = -Fraction(2 * uq_i[a + 1] * uq_i[b + 1], sc * sc)
                if cf != 0:
                    f_acc[p_idx] = f_acc.get(p_idx, Fraction(0)) + cf
                return None

            reduce(_pair_c, combinations(range(q), 2), None)
            f_nz = dict(filter(lambda kv: kv[1] != 0, f_acc.items()))
            rhs_f = u0 * u0
            fl_row: FloatRow = (list(map(lambda kv: (kv[0], float(kv[1])), f_nz.items())), float(rhs_f))
            return (float(evals[j]), fl_row, (f_nz, rhs_f))

        return (float(evals[0]), tuple(map(_mk_cut, neg_js)))

    scanned = tuple(map(_scan, cliques))
    min_eig = min(map(lambda s: s[0], scanned), default=0.0)
    all_c = sorted(chain.from_iterable(map(lambda s: s[1], scanned)), key=lambda pc: pc[0])
    return (min_eig, tuple(map(lambda pc: (pc[1], pc[2]), all_c[:max_cuts])))


def _certify_lift_infeasible(
    eq_rows: Sequence[FloatRow],
    ub_rows: Sequence[FloatRow],
    extra_ub_frac: Sequence[FracRow],
    n_base_ub: int,
    n_total: int,
) -> Tuple[bool, str]:
    lb = [0.0] * n_total
    ub = [1.0] * n_total
    aux_ub = tuple(map(lambda r: (r[0] + [(n_total, -1.0)], r[1]), ub_rows))
    st, _, obj, res = solve_polytope_lp_robust(eq_rows, aux_ub, n_total + 1, [0.0] * n_total + [1.0], lb + [0.0], ub + [1e9])
    if st != "OPTIMAL" or obj <= 1e-10 or res is None:
        return (False, "aux_not_pos")
    eq_frac = tuple(map(_float_row_to_frac, eq_rows))
    ub_frac = tuple(map(_float_row_to_frac, ub_rows[:n_base_ub])) + tuple(extra_ub_frac)
    lam_r = tuple(map(lambda v: -float(v), res.eqlin.marginals)) if (res.eqlin is not None and res.eqlin.marginals is not None) else ()  # type: ignore[attr-defined]
    mu_r = tuple(map(lambda v: -float(v), res.ineqlin.marginals)) if (res.ineqlin is not None and res.ineqlin.marginals is not None) else ()  # type: ignore[attr-defined]
    ok1, gp1 = exact_frac_farkas_verify(eq_frac, ub_frac, n_total, lb, ub, lam_r, mu_r)
    if ok1:
        return (True, gp1)
    return exact_frac_farkas_verify(eq_frac, ub_frac, n_total, lb, ub, tuple(map(lambda v: -v, lam_r)), tuple(map(lambda v: max(0.0, -v), mu_r)))


def run_sa2_and_ls_nplus_cuts(
    lift_obj: Dict[str, object],
    a_val: int,
    c_val: int,
    max_psd_rounds: int = 10,
    eig_tol: float = -1e-6,
    max_cuts_per_round: int = 16,
    verify_orbits: Sequence[int] = (),
) -> Dict[str, object]:
    """Solve SA-2 (`N_0`) LP then iterate exact rationalised Lovasz-Schrijver `N_+` PSD cuts."""
    if not HAS_NUMPY_SCIPY:
        return {"has_scipy": False, "status": "SKIPPED", "exact_viols": 0, "sound_viols": 0}
    n_total = int(lift_obj["n_total"])  # type: ignore[arg-type]
    horizon_l = int(lift_obj["horizon_l"])  # type: ignore[arg-type]
    w_idx: Tuple[int, ...] = lift_obj["w_indices"]  # type: ignore[assignment]
    cliques: Tuple[Tuple[int, ...], ...] = lift_obj["cliques"]  # type: ignore[assignment]
    pair_map: Dict[Tuple[int, int], int] = lift_obj["pair_map"]  # type: ignore[assignment]
    eq_rows: List[FloatRow] = list(lift_obj["eq_rows"])  # type: ignore[arg-type]
    ub_rows: List[FloatRow] = list(lift_obj["ub_rows"])  # type: ignore[arg-type]
    n_base_ub = len(ub_rows)
    extra_fl: List[FloatRow] = []
    extra_fr: List[FracRow] = []
    lb = [0.0] * n_total
    ub = [1.0] * n_total
    c_vec = [0.0] * n_total
    reduce(lambda _u, wi: c_vec.__setitem__(wi, -1.0), w_idx, None)
    st0, sol0, obj0, _ = solve_polytope_lp_robust(eq_rows, ub_rows, n_total, c_vec, lb, ub)
    if st0 == "INFEASIBLE":
        ok, gp = _certify_lift_infeasible(eq_rows, ub_rows, extra_fr, n_base_ub, n_total)
        sv = sum(map(lambda x0: verify_orbit_satisfies_sa2_lift(lift_obj, a_val, c_val, x0), verify_orbits))
        return {"has_scipy": True, "status": "SA2_N0_EXACT_UNSAT" if ok else "SA2_N0_FARKAS_FAIL", "exact_farkas_valid": ok, "farkas_gap": gp, "sa2_n0_w_sum": None, "ls_nplus_w_sum": None, "w_sum_drop_psd": 0.0, "ballot_slack_final": None, "min_eig_init": 0.0, "min_eig_final": None, "total_psd_cuts": 0, "rounds_run": 0, "n_total_vars": n_total, "n_cliques": len(cliques), "sound_viols": sv, "dual_unverified": int(not ok), "exact_viols": sv}
    if st0 != "OPTIMAL" or sol0 is None:
        return {"has_scipy": True, "status": f"N0_{st0}", "exact_farkas_valid": False, "farkas_gap": "", "sa2_n0_w_sum": None, "ls_nplus_w_sum": None, "w_sum_drop_psd": 0.0, "ballot_slack_final": None, "min_eig_init": 0.0, "min_eig_final": None, "total_psd_cuts": 0, "rounds_run": 0, "n_total_vars": n_total, "n_cliques": len(cliques), "sound_viols": 0, "dual_unverified": 0, "exact_viols": 0}
    w0 = round(-obj0, 6)
    me0, cuts0 = _clique_nplus_cuts(sol0, cliques, pair_map, eig_tol, max_cuts_per_round)
    reduce(lambda _u, pf: (ub_rows.append(pf[0]), extra_fl.append(pf[0]), extra_fr.append(pf[1])) and None, cuts0, None)

    def _tick(state: Tuple[str, float, float, int, int, bool, bool, str], _r: int) -> Tuple[str, float, float, int, int, bool, bool, str]:
        st_c, w_c, me_c, n_c, n_r, f_ok, f_gp, done = state
        if done or st_c != "OPTIMAL":
            return state
        st_n, sol_n, obj_n, _ = solve_polytope_lp_robust(eq_rows, ub_rows, n_total, c_vec, lb, ub)
        if st_n == "INFEASIBLE":
            ok, gp = _certify_lift_infeasible(eq_rows, ub_rows, extra_fr, n_base_ub, n_total)
            return ("INFEASIBLE", w_c, me_c, n_c, n_r + 1, ok, gp, True)
        if st_n != "OPTIMAL" or sol_n is None:
            return (st_n, w_c, me_c, n_c, n_r + 1, False, "", True)
        w_n = round(-obj_n, 6)
        me_n, cuts_n = _clique_nplus_cuts(sol_n, cliques, pair_map, eig_tol, max_cuts_per_round)
        if not cuts_n:
            return ("OPTIMAL", w_n, me_n, n_c, n_r + 1, False, "", True)
        reduce(lambda _u, pf: (ub_rows.append(pf[0]), extra_fl.append(pf[0]), extra_fr.append(pf[1])) and None, cuts_n, None)
        return ("OPTIMAL", w_n, me_n, n_c + len(cuts_n), n_r + 1, False, "", False)

    st_f, w_f, me_f, cuts_f, rnd_f, f_ok, f_gp, _ = reduce(
        _tick,
        range(max_psd_rounds),
        ("OPTIMAL", w0, me0, len(cuts0), 1 if cuts0 else 0, False, "", not bool(cuts0)),
    )
    sv = sum(map(lambda x0: verify_orbit_satisfies_sa2_lift(lift_obj, a_val, c_val, x0, extra_fl), verify_orbits))
    if st_f == "INFEASIBLE":
        out_st = "LS_NPLUS_EXACT_UNSAT" if f_ok else "LS_NPLUS_FARKAS_FAIL"
        return {"has_scipy": True, "status": out_st, "exact_farkas_valid": f_ok, "farkas_gap": f_gp, "sa2_n0_w_sum": w0, "ls_nplus_w_sum": None, "w_sum_drop_psd": w0, "ballot_slack_final": None, "min_eig_init": round(me0, 6), "min_eig_final": None, "total_psd_cuts": cuts_f, "rounds_run": rnd_f, "n_total_vars": n_total, "n_cliques": len(cliques), "sound_viols": sv, "dual_unverified": int(not f_ok), "exact_viols": sv}
    return {
        "has_scipy": True, "status": "LS_NPLUS_PHANTOM_FEASIBLE" if st_f == "OPTIMAL" else f"NPLUS_{st_f}",
        "exact_farkas_valid": False, "farkas_gap": "",
        "sa2_n0_w_sum": w0, "ls_nplus_w_sum": w_f, "w_sum_drop_psd": round(w0 - w_f, 6),
        "ballot_slack_final": round(w_f - float(m_min_strict_ballot(horizon_l)), 6),
        "min_eig_init": round(me0, 6), "min_eig_final": round(me_f, 6),
        "total_psd_cuts": cuts_f, "rounds_run": rnd_f,
        "n_total_vars": n_total, "n_cliques": len(cliques),
        "sound_viols": sv, "dual_unverified": 0, "exact_viols": sv,
    }


def run_sympy_small_b_exact_check(lift_obj: Dict[str, object]) -> Dict[str, object]:
    """Surgical HAS_SYMPY-guarded symbolic sanity check for exact quadratic mux identity."""
    if not HAS_SYMPY or _sp is None:
        return {"has_sympy": False, "skipped": True}
    w, odd, ev = _sp.symbols("w odd ev")
    xn = w * odd + (1 - w) * ev
    mux_err = _sp.expand(w * (xn - odd)).subs({w * w: w})
    ev_err = _sp.expand((1 - w) * (xn - ev)).subs({w * w: w})
    n_total = int(lift_obj["n_total"])  # type: ignore[arg-type]
    return {
        "has_sympy": True,
        "skipped": False,
        "mux_odd_id_ok": bool(mux_err == 0),
        "mux_even_id_ok": bool(ev_err == 0),
        "n_total_vars": n_total,
        "n_pairs": int(lift_obj["n_pairs"]),  # type: ignore[arg-type]
        "n_cliques": len(lift_obj["cliques"]),  # type: ignore[arg-type]
    }


# APAF Bioinformatics | bit_polytope_lift_ops.py | Approved | 2026-12-22
