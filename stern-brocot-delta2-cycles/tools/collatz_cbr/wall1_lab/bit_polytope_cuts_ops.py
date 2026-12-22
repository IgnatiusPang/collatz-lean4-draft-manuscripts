"""Zero-loop exact Fraction CG rank-1/2 and Balas disjunctive split cuts on bit polytopes.

AST-auditable zero-loop, Python 3.9.6-safe (`bin().count("1")`, no `slots=True`),
and guards optional `scipy`/`sympy` imports so `/usr/bin/python3` passes cleanly.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import chain, combinations
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .bit_circuit_proof_ops import HAS_SCIPY, HAS_SYMPY, m_min_strict_ballot
from .models import ShortcutMap
from .overnight_common import (
    FloatRow,
    FracRow,
    float_row_to_frac as _float_row_to_frac,
    rows_to_csc as _rows_to_csc,
    to_frac_exact as _to_frac_exact,
)

try:
    from scipy.optimize import linprog as _scipy_linprog
    from scipy.sparse import csc_matrix as _scipy_csc_matrix
    HAS_NUMPY_SCIPY = bool(HAS_SCIPY)
except Exception:
    _scipy_linprog = _scipy_csc_matrix = None  # type: ignore[assignment]
    HAS_NUMPY_SCIPY = False

_SplitSpec = Tuple[object, ...]

__all__ = (
    "assign_bit_polytope_orbit",
    "HAS_NUMPY_SCIPY",
    "HAS_SCIPY",
    "HAS_SYMPY",
    "derive_exact_balas_split_cut",
    "derive_exact_cg_cut_from_duals",
    "exact_frac_farkas_verify",
    "extract_fractional_target_indices",
    "run_balas_disjunctive_split_closure",
    "run_cg_rank12_closure",
    "solve_polytope_lp_robust",
    "verify_orbit_satisfies_cut_rows",
)


def _frac_row_to_float(row: FracRow) -> FloatRow:
    return (list(map(lambda kv: (kv[0], float(kv[1])), sorted(row[0].items()))), float(row[1]))


def solve_polytope_lp_robust(
    eq_rows: Sequence[FloatRow],
    ub_rows: Sequence[FloatRow],
    n_vars: int,
    c_vec: Sequence[float],
    lb: Sequence[float],
    ub: Sequence[float],
) -> Tuple[str, Optional[Sequence[float]], float, object]:
    """Solve LP via HiGHS, treating only `status == 2` as `INFEASIBLE` with `highs-ipm` fallback."""
    if not HAS_NUMPY_SCIPY:
        return ("SKIPPED", None, float("nan"), None)
    a_eq = _rows_to_csc(eq_rows, n_vars) if eq_rows else None
    b_eq = list(map(lambda r: r[1], eq_rows)) if eq_rows else None
    a_ub = _rows_to_csc(ub_rows, n_vars) if ub_rows else None
    b_ub = list(map(lambda r: r[1], ub_rows)) if ub_rows else None
    bnds = list(zip(lb, ub))
    res = _scipy_linprog(c=c_vec, A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=bnds, method="highs")
    if res.status == 0 and res.x is not None:
        return ("OPTIMAL", tuple(map(float, res.x)), float(res.fun), res)
    if res.status == 2:
        return ("INFEASIBLE", None, float("nan"), res)
    res2 = _scipy_linprog(c=c_vec, A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm")
    if res2.status == 0 and res2.x is not None:
        return ("OPTIMAL", tuple(map(float, res2.x)), float(res2.fun), res2)
    if res2.status == 2:
        return ("INFEASIBLE", None, float("nan"), res2)
    return ("UNKNOWN", None, float("nan"), res2)


def exact_frac_farkas_verify(
    eq_frac: Sequence[FracRow],
    ub_frac: Sequence[FracRow],
    n_vars: int,
    lb: Sequence[float],
    ub: Sequence[float],
    lam_r: Sequence[float],
    mu_r: Sequence[float],
    max_denom: int = 1000000,
) -> Tuple[bool, str]:
    """Certify exact Fraction Farkas refutation over `[lb, ub]^n` (handles fixed bounds)."""
    lam = tuple(map(lambda v: _to_frac_exact(v, max_denom), lam_r))
    mu = tuple(map(lambda v: max(Fraction(0), _to_frac_exact(v, max_denom)), mu_r))
    g_vec: Dict[int, Fraction] = {}

    def _acc(cf: Fraction, terms: Dict[int, Fraction]) -> None:
        if cf == 0:
            return None
        reduce(lambda _u, kv: g_vec.__setitem__(kv[0], g_vec.get(kv[0], Fraction(0)) + cf * kv[1]), terms.items(), None)
        return None

    reduce(lambda _u, i: _acc(lam[i], eq_frac[i][0]), range(min(len(lam), len(eq_frac))), None)
    reduce(lambda _u, i: _acc(mu[i], ub_frac[i][0]), range(min(len(mu), len(ub_frac))), None)
    rhs = (
        sum(map(lambda i: lam[i] * eq_frac[i][1], range(min(len(lam), len(eq_frac)))), Fraction(0))
        + sum(map(lambda i: mu[i] * ub_frac[i][1], range(min(len(mu), len(ub_frac)))), Fraction(0))
    )
    lb_f = tuple(map(lambda v: _to_frac_exact(v, max_denom), lb))
    ub_f = tuple(map(lambda v: _to_frac_exact(v, max_denom), ub))
    min_lhs = sum(map(lambda kv: kv[1] * (ub_f[kv[0]] if kv[1] < 0 else lb_f[kv[0]]), g_vec.items()), Fraction(0))
    gap = min_lhs - rhs
    return (gap > 0, f"{gap.numerator}/{gap.denominator}")


def _certify_infeasible_aux(
    eq_frac: Sequence[FracRow],
    ub_frac: Sequence[FracRow],
    eq_rows: Sequence[FloatRow],
    ub_rows: Sequence[FloatRow],
    n_vars: int,
    lb: Sequence[float],
    ub: Sequence[float],
) -> Tuple[bool, str]:
    aux_ub = tuple(map(lambda r: (r[0] + [(n_vars, -1.0)], r[1]), ub_rows))
    c_aux = [0.0] * n_vars + [1.0]
    st, _, obj, res = solve_polytope_lp_robust(eq_rows, aux_ub, n_vars + 1, c_aux, list(lb) + [0.0], list(ub) + [1e9])
    if st != "OPTIMAL" or obj <= 1e-10 or res is None:
        return (False, "aux_not_pos")
    lam_r = tuple(map(lambda v: -float(v), res.eqlin.marginals)) if (res.eqlin is not None and res.eqlin.marginals is not None) else ()  # type: ignore[attr-defined]
    mu_r = tuple(map(lambda v: -float(v), res.ineqlin.marginals)) if (res.ineqlin is not None and res.ineqlin.marginals is not None) else ()  # type: ignore[attr-defined]
    ok1, gp1 = exact_frac_farkas_verify(eq_frac, ub_frac, n_vars, lb, ub, lam_r, mu_r)
    if ok1:
        return (True, gp1)
    return exact_frac_farkas_verify(eq_frac, ub_frac, n_vars, lb, ub, tuple(map(lambda v: -v, lam_r)), tuple(map(lambda v: max(0.0, -v), mu_r)))


def assign_bit_polytope_orbit(poly: Dict[str, object], a_val: int, c_val: int, x0: int) -> List[int]:
    """Deterministically assign every variable in a bit-adder polytope along an integer orbit."""
    horizon_l = int(poly["horizon_l"])  # type: ignore[arg-type]
    widths: Tuple[int, ...] = poly["widths"]  # type: ignore[assignment]
    names: Tuple[str, ...] = poly["var_names"]  # type: ignore[assignment]
    nid = dict(map(lambda iv: (iv[1], iv[0]), enumerate(names)))
    vals, smap = [0] * len(names), ShortcutMap(a_val, c_val)

    def _trace(tag: str, wt_n: int, xa: int, xb: int, sha: int, shb: int, cin: int) -> None:
        def _c(k_cur: int, i: int) -> int:
            ai = ((xa >> (i + sha)) & 1) if (i + sha) >= 0 else 0
            bi = ((xb >> (i + shb)) & 1) if (i + shb) >= 0 else 0
            bs = ai + bi + k_cur
            vals[nid[f"{tag}_s_{i}"]] = bs & 1
            if i + 1 < wt_n and f"{tag}_k_{i+1}" in nid:
                vals[nid[f"{tag}_k_{i+1}"]] = bs >> 1
            return bs >> 1
        reduce(_c, range(wt_n), cin)

    def _fill(x_cur: int, t: int) -> int:
        reduce(lambda _u, i: vals.__setitem__(nid[f"x_{t}_{i}"], (x_cur >> i) & 1), range(widths[t]), None)
        if t >= horizon_l:
            return x_cur
        wt_n = widths[t + 1]
        if a_val == 3:
            delta = (c_val + 1) // 2
            mid_v = x_cur + (x_cur >> 1) + (delta & 1)
            _trace(f"m{t}", wt_n, x_cur, x_cur, 0, 1, delta & 1)
            if delta & ~1:
                _trace(f"d{t}", wt_n, mid_v, delta & ~1, 0, 0, 0)
        else:
            _trace(f"f{t}", wt_n, x_cur, x_cur, -1, 1, 1)
        return smap.step(x_cur)

    reduce(_fill, range(horizon_l + 1), x0)
    return vals


def verify_orbit_satisfies_cut_rows(
    poly: Dict[str, object],
    extra_ub_frac: Sequence[FracRow],
    a_val: int,
    c_val: int,
    x0: int,
) -> int:
    """Certify 0 exact Fraction violations of appended cuts along a genuine integer orbit."""
    vals = assign_bit_polytope_orbit(poly, a_val, c_val, x0)
    return sum(map(lambda r: int(sum(map(lambda kv: kv[1] * vals[kv[0]], r[0].items()), Fraction(0)) > r[1]), extra_ub_frac))


def _target_priority_key(name: str, val: float) -> Tuple[int, int, int, float]:
    parts = name.split("_")
    dist = abs(val - 0.5)
    if len(parts) == 3 and parts[0] == "x":
        t_i, b_i = int(parts[1]), int(parts[2])
        if t_i == 0:
            return (0, 0, -b_i, dist)
        if t_i <= 4:
            return (2, t_i, b_i, dist)
        return (3, t_i, b_i, dist)
    if len(parts) == 3 and parts[1] == "k":
        tag, b_i = parts[0], int(parts[2])
        t_i = int(tag[1:]) if tag[1:].isdigit() else 999
        if t_i <= 2:
            return (1, t_i, -b_i, dist)
        return (3, t_i, -b_i, dist)
    return (3, 999, 0, dist)


def extract_fractional_target_indices(
    poly: Dict[str, object],
    x_sol: Sequence[float],
    max_targets: int = 12,
) -> Tuple[int, ...]:
    """Prioritise fractional variables by role: MSB `x_0_*`, early carries, early `w_t`/state, then most-fractional."""
    names: Tuple[str, ...] = poly["var_names"]  # type: ignore[assignment]
    cands = tuple(filter(lambda i: 0.005 < x_sol[i] < 0.995, range(len(names))))
    ranked = sorted(cands, key=lambda i: _target_priority_key(names[i], x_sol[i]))
    return tuple(ranked[:max_targets])


def _gcd_tuple_ints(vals: Sequence[int]) -> int:
    return reduce(math.gcd, vals, 0)


def _try_cg_scale(
    eq_frac: Sequence[FracRow],
    ub_frac: Sequence[FracRow],
    n_vars: int,
    x_sol: Sequence[float],
    lb: Sequence[float],
    ub: Sequence[float],
    lam_r: Sequence[float],
    mu_r: Sequence[float],
    denom_cap: int,
    max_abs_coeff: int,
) -> Optional[Tuple[FracRow, FloatRow, float]]:
    lam = tuple(map(lambda v: Fraction(v).limit_denominator(denom_cap) if abs(v) > 1e-7 else Fraction(0), lam_r))
    mu = tuple(map(lambda v: max(Fraction(0), Fraction(v).limit_denominator(denom_cap)) if v > 1e-7 else Fraction(0), mu_r))
    a_raw: Dict[int, Fraction] = {}

    def _acc(cf: Fraction, terms: Dict[int, Fraction]) -> None:
        if cf == 0:
            return None
        reduce(lambda _u, kv: a_raw.__setitem__(kv[0], a_raw.get(kv[0], Fraction(0)) + cf * kv[1]), terms.items(), None)
        return None

    reduce(lambda _u, i: _acc(lam[i], eq_frac[i][0]), range(min(len(lam), len(eq_frac))), None)
    reduce(lambda _u, i: _acc(mu[i], ub_frac[i][0]), range(min(len(mu), len(ub_frac))), None)
    if not a_raw:
        return None
    beta = (
        sum(map(lambda i: lam[i] * eq_frac[i][1], range(min(len(lam), len(eq_frac)))), Fraction(0))
        + sum(map(lambda i: mu[i] * ub_frac[i][1], range(min(len(mu), len(ub_frac)))), Fraction(0))
    )

    def _round_coord(acc: Tuple[Dict[int, int], Fraction], kv: Tuple[int, Fraction]) -> Tuple[Dict[int, int], Fraction]:
        a_hat, b_acc = acc
        idx, ai = kv
        if abs(ub[idx] - lb[idx]) < 1e-12:
            return (a_hat, b_acc - ai * _to_frac_exact(lb[idx]))
        if x_sol[idx] > 0.5:
            cl = math.ceil(ai)
            if cl != 0:
                a_hat[idx] = cl
            return (a_hat, b_acc + (Fraction(cl) - ai))
        fl = math.floor(ai)
        if fl != 0:
            a_hat[idx] = fl
        return (a_hat, b_acc)

    a_int, beta_hat = reduce(_round_coord, a_raw.items(), ({}, beta))
    if not a_int or len(a_int) > min(n_vars, 80):
        return None
    rhs_int = math.floor(beta_hat)
    g = _gcd_tuple_ints(tuple(map(abs, a_int.values())))
    if g > 1:
        a_int = dict(map(lambda kv: (kv[0], kv[1] // g), a_int.items()))
        rhs_int = math.floor(Fraction(rhs_int, g))
    if max(map(abs, a_int.values()), default=0) > max_abs_coeff:
        return None
    viol = sum(map(lambda kv: float(kv[1]) * x_sol[kv[0]], a_int.items())) - float(rhs_int)
    if viol <= 1e-4:
        return None
    f_row: FracRow = (dict(map(lambda kv: (kv[0], Fraction(kv[1])), a_int.items())), Fraction(rhs_int))
    return (f_row, _frac_row_to_float(f_row), viol)


def derive_exact_cg_cut_from_duals(
    eq_frac: Sequence[FracRow],
    ub_frac: Sequence[FracRow],
    n_vars: int,
    x_sol: Sequence[float],
    lb: Sequence[float],
    ub: Sequence[float],
    lam_r: Sequence[float],
    mu_r: Sequence[float],
    max_abs_coeff: int = 64,
) -> Optional[Tuple[FracRow, FloatRow, float]]:
    """Derive a guaranteed-valid exact integer CG cut using optimal per-coordinate UP/DOWN rounding."""
    neg_lam = tuple(map(lambda v: -float(v), lam_r))
    neg_mu = tuple(map(lambda v: -float(v), mu_r))
    pos_lam = tuple(map(float, lam_r))
    pos_mu = tuple(map(float, mu_r))
    trials = (
        (neg_lam, neg_mu, 64), (neg_lam, neg_mu, 256), (neg_lam, neg_mu, 1024),
        (pos_lam, pos_mu, 64), (pos_lam, pos_mu, 256),
    )
    hits = tuple(filter(None, map(lambda tr: _try_cg_scale(eq_frac, ub_frac, n_vars, x_sol, lb, ub, tr[0], tr[1], tr[2], max_abs_coeff), trials)))
    return max(hits, key=lambda h: h[2]) if hits else None


def _cg_cut_key(f_row: FracRow) -> Tuple[Tuple[Tuple[int, int], ...], int]:
    return (tuple(sorted(map(lambda kv: (kv[0], int(kv[1].numerator)), f_row[0].items()))), int(f_row[1].numerator))


def run_cg_rank12_closure(
    poly: Dict[str, object],
    a_val: int,
    c_val: int,
    bits_b: int,
    horizon_l: int,
    max_rounds: int = 2,
    max_probes: int = 10,
    verify_orbits: Sequence[int] = (),
) -> Dict[str, object]:
    """Run multi-probe optimal UP/DOWN exact Fraction Chvatal-Gomory closure (Rank 1 -> Rank 2)."""
    if not HAS_NUMPY_SCIPY:
        return {"has_scipy": False, "lp_status": "SKIPPED", "exact_viols": 0, "sound_viols": 0}
    n_vars = int(poly["n_vars"])  # type: ignore[arg-type]
    w_idx: Tuple[int, ...] = poly["w_indices"]  # type: ignore[assignment]
    eq_rows: List[FloatRow] = list(poly["eq_rows"])  # type: ignore[arg-type]
    ub_rows: List[FloatRow] = list(poly["ub_rows"])  # type: ignore[arg-type]
    eq_frac: List[FracRow] = list(map(_float_row_to_frac, eq_rows))
    ub_frac: List[FracRow] = list(map(_float_row_to_frac, ub_rows))
    lb = [0.0] * n_vars
    ub = [1.0] * n_vars
    c_main = [0.0] * n_vars
    reduce(lambda _u, wi: c_main.__setitem__(wi, -1.0), w_idx, None)
    seen_keys: Dict[Tuple[Tuple[Tuple[int, int], ...], int], bool] = {}
    added_frac: List[FracRow] = []
    cuts_by_rank: List[int] = []
    st0, x0_sol, obj0, res0 = solve_polytope_lp_robust(eq_rows, ub_rows, n_vars, c_main, lb, ub)
    if st0 == "INFEASIBLE":
        ok, gp = _certify_infeasible_aux(eq_frac, ub_frac, eq_rows, ub_rows, n_vars, lb, ub)
        return {"has_scipy": True, "n_vars": n_vars, "lp_status": "SA1_EXACT_UNSAT" if ok else "SA1_FARKAS_FAIL", "exact_farkas_valid": ok, "farkas_gap": gp, "init_w_sum": None, "final_w_sum": None, "w_sum_drop": 0.0, "init_ballot_slack": None, "final_ballot_slack": None, "cuts_by_rank": (), "total_cg_cuts": 0, "sound_viols": 0, "dual_unverified": int(not ok), "exact_viols": 0}
    if st0 != "OPTIMAL" or x0_sol is None:
        return {"has_scipy": True, "n_vars": n_vars, "lp_status": st0, "exact_farkas_valid": False, "farkas_gap": "", "init_w_sum": None, "final_w_sum": None, "w_sum_drop": 0.0, "init_ballot_slack": None, "final_ballot_slack": None, "cuts_by_rank": (), "total_cg_cuts": 0, "sound_viols": 0, "exact_viols": 0}
    init_w = round(-obj0, 6)
    init_slack = round(init_w - float(m_min_strict_ballot(horizon_l)), 6)

    def _one_vec(idxs: Sequence[Tuple[int, float]]) -> List[float]:
        cv = [0.0] * n_vars
        reduce(lambda _u, iv: cv.__setitem__(iv[0], iv[1]), idxs, None)
        return cv

    def _run_rank(state: Tuple[str, Sequence[float], float, object, bool, str, bool], r_idx: int) -> Tuple[str, Sequence[float], float, object, bool, str, bool]:
        st_c, xc, obj_c, res_c, f_ok, f_gp, done = state
        if done or st_c != "OPTIMAL":
            return state
        targets = extract_fractional_target_indices(poly, xc, max_targets=max_probes)
        pair_cands = tuple(filter(lambda jk: 0.05 < ((xc[jk[0]] + xc[jk[1]]) % 1.0) < 0.95, combinations(targets[:6], 2)))[:4]
        probe_objs: List[Sequence[float]] = [c_main]
        reduce(lambda _u, j: probe_objs.extend((_one_vec([(j, 1.0)]), _one_vec([(j, -1.0)]))), targets[:max(2, max_probes // 2)], None)
        reduce(lambda _u, jk: probe_objs.append(_one_vec([(jk[0], -1.0), (jk[1], -1.0)])), pair_cands, None)
        if targets:
            cv_m = list(c_main)
            cv_m[targets[0]] += 1.0
            probe_objs.append(cv_m)

        def _probe_one(c_p: Sequence[float]) -> Optional[Tuple[FracRow, FloatRow, float]]:
            st_p, _, _, res_p = solve_polytope_lp_robust(eq_rows, ub_rows, n_vars, c_p, lb, ub)
            if st_p != "OPTIMAL" or res_p is None:
                return None
            lr = tuple(map(float, res_p.eqlin.marginals)) if (res_p.eqlin is not None and res_p.eqlin.marginals is not None) else ()  # type: ignore[attr-defined]
            mr = tuple(map(float, res_p.ineqlin.marginals)) if (res_p.ineqlin is not None and res_p.ineqlin.marginals is not None) else ()  # type: ignore[attr-defined]
            return derive_exact_cg_cut_from_duals(eq_frac, ub_frac, n_vars, xc, lb, ub, lr, mr)

        # Also pull dual directly from current optimum `res_c`.
        lr0 = tuple(map(float, res_c.eqlin.marginals)) if (res_c is not None and res_c.eqlin is not None and res_c.eqlin.marginals is not None) else ()  # type: ignore[attr-defined]
        mr0 = tuple(map(float, res_c.ineqlin.marginals)) if (res_c is not None and res_c.ineqlin is not None and res_c.ineqlin.marginals is not None) else ()  # type: ignore[attr-defined]
        raw_hits = tuple(filter(None, (derive_exact_cg_cut_from_duals(eq_frac, ub_frac, n_vars, xc, lb, ub, lr0, mr0),) + tuple(map(_probe_one, probe_objs))))
        new_cnt = 0

        def _keep(_u: None, hit: Tuple[FracRow, FloatRow, float]) -> None:
            nonlocal new_cnt
            k = _cg_cut_key(hit[0])
            if k not in seen_keys:
                seen_keys[k] = True
                ub_frac.append(hit[0])
                ub_rows.append(hit[1])
                added_frac.append(hit[0])
                new_cnt += 1
            return None

        reduce(_keep, sorted(raw_hits, key=lambda h: -h[2]), None)
        cuts_by_rank.append(new_cnt)
        if new_cnt == 0:
            return (st_c, xc, obj_c, res_c, f_ok, f_gp, True)
        st_n, xn, obj_n, res_n = solve_polytope_lp_robust(eq_rows, ub_rows, n_vars, c_main, lb, ub)
        if st_n == "INFEASIBLE":
            ok, gp = _certify_infeasible_aux(eq_frac, ub_frac, eq_rows, ub_rows, n_vars, lb, ub)
            return (f"CG_RANK{r_idx}_EXACT_UNSAT" if ok else f"CG_RANK{r_idx}_FARKAS_FAIL", xc, obj_c, res_n, ok, gp, True)
        if st_n != "OPTIMAL" or xn is None:
            return (st_n, xc, obj_c, res_n, False, "", True)
        return ("OPTIMAL", xn, obj_n, res_n, False, "", False)

    st_f, x_f, obj_f, _, f_ok, f_gp, _ = reduce(_run_rank, range(1, max_rounds + 1), (st0, x0_sol, obj0, res0, False, "", False))
    final_w = None if ("UNSAT" in st_f or "FARKAS" in st_f) else round(-obj_f, 6)
    final_slack = None if final_w is None else round(final_w - float(m_min_strict_ballot(horizon_l)), 6)
    defect = max(map(lambda v: min(v, 1.0 - v), x_f), default=0.0)
    out_st = st_f if st_f != "OPTIMAL" else ("PhantomFeasible" if defect > 1e-4 else "IntegerFeasible")
    sound_v = sum(map(lambda x0: verify_orbit_satisfies_cut_rows(poly, added_frac, a_val, c_val, x0), verify_orbits))
    drop = round(init_w - final_w, 6) if final_w is not None else round(init_w, 6)
    return {
        "has_scipy": True, "n_vars": n_vars, "lp_status": out_st,
        "exact_farkas_valid": f_ok, "farkas_gap": f_gp,
        "init_w_sum": init_w, "final_w_sum": final_w, "w_sum_drop": drop,
        "init_ballot_slack": init_slack, "final_ballot_slack": final_slack,
        "cuts_by_rank": tuple(cuts_by_rank), "total_cg_cuts": len(added_frac),
        "n_frac_targets_init": len(extract_fractional_target_indices(poly, x0_sol, max_targets=32)),
        "sound_viols": sound_v, "dual_unverified": int("FARKAS_FAIL" in st_f), "exact_viols": sound_v,
    }


def _exact_dual_upper_bound(
    eq_frac: Sequence[FracRow],
    ub_frac: Sequence[FracRow],
    alpha: Dict[int, Fraction],
    lb: Sequence[float],
    ub: Sequence[float],
    lam_r: Sequence[float],
    mu_r: Sequence[float],
) -> Fraction:
    """Exact valid upper bound on `max alpha^T x` over `{A_eq x = b_eq, A_ub x <= b_ub, lb <= x <= ub}`."""
    lam = tuple(map(lambda v: _to_frac_exact(v, 1000000), lam_r))
    mu = tuple(map(lambda v: max(Fraction(0), _to_frac_exact(v, 1000000)), mu_r))
    a_vec: Dict[int, Fraction] = {}

    def _acc(cf: Fraction, terms: Dict[int, Fraction]) -> None:
        if cf == 0:
            return None
        reduce(lambda _u, kv: a_vec.__setitem__(kv[0], a_vec.get(kv[0], Fraction(0)) + cf * kv[1]), terms.items(), None)
        return None

    reduce(lambda _u, i: _acc(lam[i], eq_frac[i][0]), range(min(len(lam), len(eq_frac))), None)
    reduce(lambda _u, i: _acc(mu[i], ub_frac[i][0]), range(min(len(mu), len(ub_frac))), None)
    rhs = (
        sum(map(lambda i: lam[i] * eq_frac[i][1], range(min(len(lam), len(eq_frac)))), Fraction(0))
        + sum(map(lambda i: mu[i] * ub_frac[i][1], range(min(len(mu), len(ub_frac)))), Fraction(0))
    )
    all_keys = tuple(set(alpha.keys()) | set(a_vec.keys()))
    rem = sum(
        map(
            lambda i: (alpha.get(i, Fraction(0)) - a_vec.get(i, Fraction(0))) * _to_frac_exact(ub[i] if (alpha.get(i, Fraction(0)) - a_vec.get(i, Fraction(0))) >= 0 else lb[i]),
            all_keys,
        ),
        Fraction(0),
    )
    return rhs + rem


def _branch_system(
    eq_frac: Sequence[FracRow],
    ub_frac: Sequence[FracRow],
    eq_rows: Sequence[FloatRow],
    ub_rows: Sequence[FloatRow],
    lb: Sequence[float],
    ub: Sequence[float],
    split_spec: _SplitSpec,
    side: int,
) -> Tuple[Tuple[FracRow, ...], Tuple[FracRow, ...], Tuple[FloatRow, ...], Tuple[FloatRow, ...], List[float], List[float]]:
    lb_b, ub_b = list(lb), list(ub)
    if split_spec[0] == "var":
        vi = int(split_spec[1])  # type: ignore[arg-type]
        if side == 0:
            ub_b[vi] = 0.0
        else:
            lb_b[vi] = 1.0
        return (tuple(eq_frac), tuple(ub_frac), tuple(eq_rows), tuple(ub_rows), lb_b, ub_b)
    j, k, pi0 = int(split_spec[1]), int(split_spec[2]), int(split_spec[3])  # type: ignore[arg-type]
    if side == 0:
        fr: FracRow = ({j: Fraction(1), k: Fraction(1)}, Fraction(pi0))
    else:
        fr = ({j: Fraction(-1), k: Fraction(-1)}, Fraction(-(pi0 + 1)))
    return (tuple(eq_frac), tuple(ub_frac) + (fr,), tuple(eq_rows), tuple(ub_rows) + (_frac_row_to_float(fr),), lb_b, ub_b)


def _select_balas_active_vars(
    eq_rows: Sequence[FloatRow],
    ub_rows: Sequence[FloatRow],
    n_vars: int,
    x_sol: Sequence[float],
    split_spec: _SplitSpec,
    max_active: int = 420,
) -> Tuple[int, ...]:
    if n_vars <= max_active:
        return tuple(range(n_vars))
    must = {int(split_spec[1])} if split_spec[0] == "var" else {int(split_spec[1]), int(split_spec[2])}  # type: ignore[arg-type]
    fracs = sorted(filter(lambda i: 0.002 < x_sol[i] < 0.998, range(n_vars)), key=lambda i: abs(x_sol[i] - 0.5))
    seed_set = list(sorted(must)) + list(filter(lambda i: i not in must, fracs))
    chosen = set(seed_set[:max_active])
    return tuple(sorted(chosen))


def _solve_primal_balas_sep(
    eq_rows: Sequence[FloatRow],
    ub_rows: Sequence[FloatRow],
    n_vars: int,
    x_sol: Sequence[float],
    lb: Sequence[float],
    ub: Sequence[float],
    split_spec: _SplitSpec,
    max_active: int = 420,
) -> Tuple[float, Optional[Dict[int, float]]]:
    act = _select_balas_active_vars(eq_rows, ub_rows, n_vars, x_sol, split_spec, max_active=max_active)
    k = len(act)
    loc = dict(map(lambda iv: (iv[1], iv[0]), enumerate(act)))
    sub_eq = tuple(filter(lambda r: all(map(lambda tv: tv[0] in loc, r[0])), eq_rows))
    sub_ub = tuple(filter(lambda r: all(map(lambda tv: tv[0] in loc, r[0])), ub_rows))
    lam_col = 2 * k
    sp_off = 2 * k + 1
    sn_off = 3 * k + 1
    n_sep = 4 * k + 1
    sep_eq: List[FloatRow] = []
    sep_ub: List[FloatRow] = []
    reduce(lambda _u, p: sep_eq.append(([(p, 1.0), (k + p, 1.0), (sp_off + p, 1.0), (sn_off + p, -1.0)], float(x_sol[act[p]]))), range(k), None)
    reduce(lambda _u, r: (sep_eq.append((list(map(lambda tv: (loc[tv[0]], tv[1]), r[0])) + [(lam_col, -r[1])], 0.0)), sep_eq.append((list(map(lambda tv: (k + loc[tv[0]], tv[1]), r[0])) + [(lam_col, r[1])], r[1]))) and None, sub_eq, None)
    reduce(lambda _u, r: (sep_ub.append((list(map(lambda tv: (loc[tv[0]], tv[1]), r[0])) + [(lam_col, -r[1])], 0.0)), sep_ub.append((list(map(lambda tv: (k + loc[tv[0]], tv[1]), r[0])) + [(lam_col, r[1])], r[1]))) and None, sub_ub, None)
    reduce(
        lambda _u, p: sep_ub.extend((
            ([(p, 1.0), (lam_col, -ub[act[p]])], 0.0),
            ([(p, -1.0), (lam_col, lb[act[p]])], 0.0),
            ([(k + p, 1.0), (lam_col, ub[act[p]])], ub[act[p]]),
            ([(k + p, -1.0), (lam_col, -lb[act[p]])], -lb[act[p]]),
        )),
        range(k),
        None,
    )
    if split_spec[0] == "var":
        lj = loc[int(split_spec[1])]  # type: ignore[arg-type]
        sep_eq.append(([(lj, 1.0)], 0.0))
        sep_eq.append(([(k + lj, 1.0), (lam_col, 1.0)], 1.0))
    else:
        lj, lk, pi0 = loc[int(split_spec[1])], loc[int(split_spec[2])], float(int(split_spec[3]))  # type: ignore[arg-type]
        sep_ub.append(([(lj, 1.0), (lk, 1.0), (lam_col, -pi0)], 0.0))
        sep_ub.append(([(k + lj, -1.0), (k + lk, -1.0), (lam_col, -(pi0 + 1.0))], -(pi0 + 1.0)))
    c_sep = [0.0] * n_sep
    reduce(lambda _u, p: (c_sep.__setitem__(sp_off + p, 1.0), c_sep.__setitem__(sn_off + p, 1.0)) and None, range(k), None)
    st, _, obj, res = solve_polytope_lp_robust(sep_eq, sep_ub, n_sep, c_sep, [0.0] * n_sep, [1.0] * n_sep)
    if st != "OPTIMAL" or obj <= 1e-5 or res is None or res.eqlin is None or res.eqlin.marginals is None:  # type: ignore[attr-defined]
        return (0.0 if st == "OPTIMAL" else -1.0, None)
    raw_a = tuple(map(float, res.eqlin.marginals[:k]))  # type: ignore[attr-defined]
    alpha_map = dict(filter(lambda kv: abs(kv[1]) > 1e-7, map(lambda p: (act[p], raw_a[p]), range(k))))
    return (obj, alpha_map if alpha_map else None)


def derive_exact_balas_split_cut(
    eq_frac: Sequence[FracRow],
    ub_frac: Sequence[FracRow],
    eq_rows: Sequence[FloatRow],
    ub_rows: Sequence[FloatRow],
    n_vars: int,
    x_sol: Sequence[float],
    lb: Sequence[float],
    ub: Sequence[float],
    split_spec: _SplitSpec,
    max_active: int = 420,
) -> Tuple[str, Optional[Tuple[FracRow, FloatRow, float]], str]:
    """Certify branch infeasibility or exact Fraction Balas L&P disjunctive cut on both full branches."""
    b0 = _branch_system(eq_frac, ub_frac, eq_rows, ub_rows, lb, ub, split_spec, 0)
    b1 = _branch_system(eq_frac, ub_frac, eq_rows, ub_rows, lb, ub, split_spec, 1)
    c_zero = [0.0] * n_vars
    st0, _, _, _ = solve_polytope_lp_robust(b0[2], b0[3], n_vars, c_zero, b0[4], b0[5])
    st1, _, _, _ = solve_polytope_lp_robust(b1[2], b1[3], n_vars, c_zero, b1[4], b1[5])
    if st0 == "INFEASIBLE" and st1 == "INFEASIBLE":
        ok0, gp0 = _certify_infeasible_aux(b0[0], b0[1], b0[2], b0[3], n_vars, b0[4], b0[5])
        ok1, gp1 = _certify_infeasible_aux(b1[0], b1[1], b1[2], b1[3], n_vars, b1[4], b1[5])
        return ("BOTH_UNSAT" if (ok0 and ok1) else "BOTH_FARKAS_FAIL", None, f"b0={gp0},b1={gp1}")
    if st0 == "INFEASIBLE" or st1 == "INFEASIBLE":
        infeas = b0 if st0 == "INFEASIBLE" else b1
        ok, gp = _certify_infeasible_aux(infeas[0], infeas[1], infeas[2], infeas[3], n_vars, infeas[4], infeas[5])
        if not ok:
            return ("ONE_FARKAS_FAIL", None, gp)
        if split_spec[0] == "var":
            vi = int(split_spec[1])  # type: ignore[arg-type]
            fr_fix: FracRow = ({vi: Fraction(-1)}, Fraction(-1)) if st0 == "INFEASIBLE" else ({vi: Fraction(1)}, Fraction(0))
        else:
            j, k, pi0 = int(split_spec[1]), int(split_spec[2]), int(split_spec[3])  # type: ignore[arg-type]
            fr_fix = ({j: Fraction(-1), k: Fraction(-1)}, Fraction(-(pi0 + 1))) if st0 == "INFEASIBLE" else ({j: Fraction(1), k: Fraction(1)}, Fraction(pi0))
        viol = sum(map(lambda kv: float(kv[1]) * x_sol[kv[0]], fr_fix[0].items())) - float(fr_fix[1])
        return ("FIXED_BRANCH", (fr_fix, _frac_row_to_float(fr_fix), viol), gp)
    if st0 != "OPTIMAL" or st1 != "OPTIMAL":
        return ("BRANCH_UNKNOWN", None, f"{st0},{st1}")
    sep_dist, alpha_map = _solve_primal_balas_sep(eq_rows, ub_rows, n_vars, x_sol, lb, ub, split_spec, max_active=max_active)
    if alpha_map is None or sep_dist <= 1e-5:
        return ("NO_VIOL", None, f"d={sep_dist:.6f}")

    def _cert_sign(sign: float) -> Optional[Tuple[FracRow, FloatRow, float]]:
        scaled_f = dict(filter(lambda kv: kv[1] != 0, map(lambda kv: (kv[0], Fraction(int(round(sign * kv[1] * 64.0)))), alpha_map.items())))
        if not scaled_f:
            return None
        g = _gcd_tuple_ints(tuple(map(lambda f: abs(int(f.numerator)), scaled_f.values())))
        alpha_i = dict(map(lambda kv: (kv[0], Fraction(int(kv[1].numerator) // g)), scaled_f.items())) if g > 1 else scaled_f
        c_max = [0.0] * n_vars
        reduce(lambda _u, kv: c_max.__setitem__(kv[0], -float(kv[1])), alpha_i.items(), None)
        s0, _, _, r0 = solve_polytope_lp_robust(b0[2], b0[3], n_vars, c_max, b0[4], b0[5])
        s1, _, _, r1 = solve_polytope_lp_robust(b1[2], b1[3], n_vars, c_max, b1[4], b1[5])
        if s0 != "OPTIMAL" or s1 != "OPTIMAL" or r0 is None or r1 is None:
            return None

        def _best_ub(br: Tuple[Tuple[FracRow, ...], Tuple[FracRow, ...], Tuple[FloatRow, ...], Tuple[FloatRow, ...], List[float], List[float]], rr: object) -> Fraction:
            lr = tuple(map(float, rr.eqlin.marginals)) if (rr.eqlin is not None and rr.eqlin.marginals is not None) else ()  # type: ignore[attr-defined]
            mr = tuple(map(float, rr.ineqlin.marginals)) if (rr.ineqlin is not None and rr.ineqlin.marginals is not None) else ()  # type: ignore[attr-defined]
            ub_a = _exact_dual_upper_bound(br[0], br[1], alpha_i, br[4], br[5], tuple(map(lambda v: -v, lr)), tuple(map(lambda v: -v, mr)))
            ub_b = _exact_dual_upper_bound(br[0], br[1], alpha_i, br[4], br[5], lr, mr)
            return ub_a if ub_a <= ub_b else ub_b

        b0_val = _best_ub(b0, r0)
        b1_val = _best_ub(b1, r1)
        rhs_int = math.floor(b0_val if b0_val >= b1_val else b1_val)
        viol = sum(map(lambda kv: float(kv[1]) * x_sol[kv[0]], alpha_i.items())) - float(rhs_int)
        if viol <= 1e-4:
            return None
        fr_cut: FracRow = (alpha_i, Fraction(rhs_int))
        return (fr_cut, _frac_row_to_float(fr_cut), viol)

    cand = _cert_sign(-1.0) or _cert_sign(1.0)
    return ("BALAS_CUT", cand, f"d={sep_dist:.6f}") if cand is not None else ("NO_CERT_VIOL", None, f"d={sep_dist:.6f}")


def run_balas_disjunctive_split_closure(
    poly: Dict[str, object],
    a_val: int,
    c_val: int,
    bits_b: int,
    horizon_l: int,
    max_rounds: int = 2,
    max_splits_per_round: int = 6,
    verify_orbits: Sequence[int] = (),
) -> Dict[str, object]:
    """Run exact Fraction-certified Balas Lift-and-Project disjunctive split closure (Rank 1 -> Rank 2)."""
    if not HAS_NUMPY_SCIPY:
        return {"has_scipy": False, "lp_status": "SKIPPED", "exact_viols": 0, "sound_viols": 0}
    n_vars = int(poly["n_vars"])  # type: ignore[arg-type]
    w_idx: Tuple[int, ...] = poly["w_indices"]  # type: ignore[assignment]
    eq_rows: List[FloatRow] = list(poly["eq_rows"])  # type: ignore[arg-type]
    ub_rows: List[FloatRow] = list(poly["ub_rows"])  # type: ignore[arg-type]
    eq_frac: List[FracRow] = list(map(_float_row_to_frac, eq_rows))
    ub_frac: List[FracRow] = list(map(_float_row_to_frac, ub_rows))
    lb = [0.0] * n_vars
    ub = [1.0] * n_vars
    c_main = [0.0] * n_vars
    reduce(lambda _u, wi: c_main.__setitem__(wi, -1.0), w_idx, None)
    st0, x0_sol, obj0, _ = solve_polytope_lp_robust(eq_rows, ub_rows, n_vars, c_main, lb, ub)
    if st0 == "INFEASIBLE":
        ok, gp = _certify_infeasible_aux(eq_frac, ub_frac, eq_rows, ub_rows, n_vars, lb, ub)
        return {"has_scipy": True, "n_vars": n_vars, "lp_status": "SA1_EXACT_UNSAT" if ok else "SA1_FARKAS_FAIL", "exact_farkas_valid": ok, "farkas_gap": gp, "init_w_sum": None, "final_w_sum": None, "w_sum_drop": 0.0, "init_ballot_slack": None, "final_ballot_slack": None, "n_fixed_branch": 0, "n_balas_cuts": 0, "cuts_by_rank": (), "sound_viols": 0, "dual_unverified": int(not ok), "exact_viols": 0}
    if st0 != "OPTIMAL" or x0_sol is None:
        return {"has_scipy": True, "n_vars": n_vars, "lp_status": st0, "exact_farkas_valid": False, "farkas_gap": "", "init_w_sum": None, "final_w_sum": None, "w_sum_drop": 0.0, "init_ballot_slack": None, "final_ballot_slack": None, "n_fixed_branch": 0, "n_balas_cuts": 0, "cuts_by_rank": (), "sound_viols": 0, "exact_viols": 0}
    init_w = round(-obj0, 6)
    init_slack = round(init_w - float(m_min_strict_ballot(horizon_l)), 6)
    added_frac: List[FracRow] = []
    seen_keys: Dict[Tuple[Tuple[Tuple[int, int], ...], int], bool] = {}
    counts = {"fixed": 0, "balas": 0}
    cuts_by_rank: List[int] = []

    def _run_round(state: Tuple[str, Sequence[float], float, bool, str, bool], r_idx: int) -> Tuple[str, Sequence[float], float, bool, str, bool]:
        st_c, xc, obj_c, f_ok, f_gp, done = state
        if done or st_c != "OPTIMAL":
            return state
        targets = extract_fractional_target_indices(poly, xc, max_targets=max_splits_per_round)
        if not targets:
            return (st_c, xc, obj_c, f_ok, f_gp, True)
        specs: List[_SplitSpec] = list(map(lambda j: ("var", j), targets[:max_splits_per_round]))
        pair_sp = tuple(filter(lambda jk: 0.05 < ((xc[jk[0]] + xc[jk[1]]) % 1.0) < 0.95, combinations(targets[:4], 2)))[:2]
        reduce(lambda _u, jk: specs.append(("pair", jk[0], jk[1], math.floor(xc[jk[0]] + xc[jk[1]]))), pair_sp, None)

        def _try_spec(acc: Tuple[int, bool, bool, str], sp: _SplitSpec) -> Tuple[int, bool, bool, str]:
            n_new, both_u, f_bad, gp = acc
            if both_u:
                return acc
            tag, hit, msg = derive_exact_balas_split_cut(eq_frac, ub_frac, eq_rows, ub_rows, n_vars, xc, lb, ub, sp)
            if tag == "BOTH_UNSAT":
                return (n_new, True, False, msg)
            if tag == "BOTH_FARKAS_FAIL":
                return (n_new, True, True, msg)
            if hit is not None:
                k = _cg_cut_key(hit[0])
                if k not in seen_keys:
                    seen_keys[k] = True
                    ub_frac.append(hit[0])
                    ub_rows.append(hit[1])
                    added_frac.append(hit[0])
                    if tag == "FIXED_BRANCH":
                        counts["fixed"] += 1
                    else:
                        counts["balas"] += 1
                    return (n_new + 1, False, False, gp)
            return acc

        n_new, both_u, f_bad, gp_b = reduce(_try_spec, specs, (0, False, False, f_gp))
        cuts_by_rank.append(n_new)
        if both_u:
            return (f"SPLIT_RANK{r_idx}_FARKAS_FAIL" if f_bad else f"SPLIT_RANK{r_idx}_EXACT_UNSAT", xc, obj_c, not f_bad, gp_b, True)
        if n_new == 0:
            return (st_c, xc, obj_c, f_ok, f_gp, True)
        st_n, xn, obj_n, _ = solve_polytope_lp_robust(eq_rows, ub_rows, n_vars, c_main, lb, ub)
        if st_n == "INFEASIBLE":
            ok, gp = _certify_infeasible_aux(eq_frac, ub_frac, eq_rows, ub_rows, n_vars, lb, ub)
            return (f"SPLIT_RANK{r_idx}_EXACT_UNSAT" if ok else f"SPLIT_RANK{r_idx}_FARKAS_FAIL", xc, obj_c, ok, gp, True)
        if st_n != "OPTIMAL" or xn is None:
            return (st_n, xc, obj_c, False, "", True)
        return ("OPTIMAL", xn, obj_n, False, "", False)

    st_f, x_f, obj_f, f_ok, f_gp, _ = reduce(_run_round, range(1, max_rounds + 1), (st0, x0_sol, obj0, False, "", False))
    final_w = None if ("UNSAT" in st_f or "FARKAS" in st_f) else round(-obj_f, 6)
    final_slack = None if final_w is None else round(final_w - float(m_min_strict_ballot(horizon_l)), 6)
    defect = max(map(lambda v: min(v, 1.0 - v), x_f), default=0.0)
    out_st = st_f if st_f != "OPTIMAL" else ("PhantomFeasible" if defect > 1e-4 else "IntegerFeasible")
    sound_v = sum(map(lambda x0: verify_orbit_satisfies_cut_rows(poly, added_frac, a_val, c_val, x0), verify_orbits))
    drop = round(init_w - final_w, 6) if final_w is not None else round(init_w, 6)
    return {
        "has_scipy": True, "n_vars": n_vars, "lp_status": out_st,
        "exact_farkas_valid": f_ok, "farkas_gap": f_gp,
        "init_w_sum": init_w, "final_w_sum": final_w, "w_sum_drop": drop,
        "init_ballot_slack": init_slack, "final_ballot_slack": final_slack,
        "n_fixed_branch": counts["fixed"], "n_balas_cuts": counts["balas"],
        "cuts_by_rank": tuple(cuts_by_rank), "total_split_cuts": len(added_frac),
        "sound_viols": sound_v, "dual_unverified": int("FARKAS_FAIL" in st_f), "exact_viols": sound_v,
    }


# APAF Bioinformatics | bit_polytope_cuts_ops.py | Approved | 2026-12-22
