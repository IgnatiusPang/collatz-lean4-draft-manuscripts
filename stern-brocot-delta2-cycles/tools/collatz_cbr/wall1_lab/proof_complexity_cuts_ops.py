"""Exact zero-loop primitives for cutting planes, Tseitin CNF/DPLL/backdoors, and mod-3 extended lifting.

AST-auditable zero-loop, Python 3.9.6-safe (`bin().count("1")`, no `slots=True`),
and guards optional `scipy`/`sympy` imports so `/usr/bin/python3` passes cleanly.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import chain, combinations
import math
import time
from typing import Callable, Dict, FrozenSet, List, Optional, Sequence, Tuple

from .bit_circuit_proof_ops import (
    HAS_SCIPY,
    HAS_SYMPY,
    build_bit_adder_polytope,
    m_min_strict_ballot,
    verify_orbit_satisfies_bit_polytope,
)
from .models import ShortcutMap
from .overnight_common import Clause, bit_widths_schedule as _bit_widths, rows_to_csc as _rows_to_csc

try:
    from scipy.optimize import Bounds as _scipy_Bounds
    from scipy.optimize import LinearConstraint as _scipy_LinearConstraint
    from scipy.optimize import linprog as _scipy_linprog
    from scipy.optimize import milp as _scipy_milp
    from scipy.sparse import csc_matrix as _scipy_csc_matrix
except Exception:
    _scipy_Bounds = _scipy_LinearConstraint = _scipy_linprog = _scipy_milp = _scipy_csc_matrix = None  # type: ignore[assignment]

_LP_Row = Tuple[List[Tuple[int, float]], float]

__all__ = (
    "HAS_SCIPY", "HAS_SYMPY", "build_collatz_tseitin_cnf", "build_mod3_extended_cnf",
    "build_mod3_extended_polytope", "build_strengthened_bit_polytope",
    "compare_milp_and_dpll_ablation", "measure_dpll_tree_and_strong_backdoor",
    "run_cg_and_split_cut_closure", "run_unit_prop_and_failed_literal",
    "run_width2_resolution", "verify_farkas_exact_cuts", "verify_orbit_satisfies_cnf",
    "verify_orbit_satisfies_mod3_polytope",
)


def _odd_step_mid(a_val: int, c_val: int, x_val: int) -> Tuple[int, int]:
    """Return `(mid_val, delta)` for exact odd step `(a*x+c)/2` matching `build_bit_adder_polytope`."""
    if a_val == 3 and c_val >= -1 and (c_val & 1) == 1:
        delta = (c_val + 1) // 2
        return (x_val + (x_val >> 1) + (delta & 1), delta)
    return (x_val, 0)


def _frac_from_float(v: float) -> Fraction:
    return Fraction(int(v)) if abs(v - round(v)) < 1e-12 else Fraction(v).limit_denominator(1000000)


def verify_farkas_exact_cuts(
    eq_rows: Sequence[_LP_Row], ub_rows: Sequence[_LP_Row], n_vars: int, lam_r: Sequence[float], mu_r: Sequence[float]
) -> Tuple[bool, str]:
    """Verify exact Fraction Farkas certificate for `x in [0, 1]^n`: `mu >= 0`, `sum_{g<0} g > rhs`."""
    lam = tuple(map(lambda v: Fraction(v).limit_denominator(1000000), lam_r))
    mu = tuple(map(lambda v: max(Fraction(0), Fraction(v).limit_denominator(1000000)), mu_r))
    g_vec: List[Fraction] = [Fraction(0)] * n_vars
    _acc = lambda cf, ts: None if cf == 0 else reduce(lambda _a, tv: g_vec.__setitem__(tv[0], g_vec[tv[0]] + cf * _frac_from_float(tv[1])), ts, None)
    reduce(lambda _a, i: _acc(lam[i], eq_rows[i][0]), range(len(eq_rows)), None)
    reduce(lambda _a, i: _acc(mu[i], ub_rows[i][0]), range(len(ub_rows)), None)
    rhs = sum(map(lambda i: lam[i] * _frac_from_float(eq_rows[i][1]), range(len(eq_rows))), Fraction(0)) + sum(map(lambda i: mu[i] * _frac_from_float(ub_rows[i][1]), range(len(ub_rows))), Fraction(0))
    gap = sum(filter(lambda g: g < 0, g_vec), Fraction(0)) - rhs
    return (gap > 0, f"{gap.numerator}/{gap.denominator}")


def _assign_poly_orbit(poly: Dict[str, object], a_val: int, c_val: int, x0: int) -> List[int]:
    horizon_l, widths = int(poly["horizon_l"]), poly["widths"]  # type: ignore[arg-type,assignment]
    names: Tuple[str, ...] = poly["var_names"]  # type: ignore[assignment]
    nid = dict(map(lambda iv: (iv[1], iv[0]), enumerate(names)))
    vals, smap = [0] * len(names), ShortcutMap(a_val, c_val)
    _set_if = lambda nm, v: vals.__setitem__(nid[nm], v) if nm in nid else None

    def _trace(tag: str, wt_n: int, xa: int, xb: int, sha: int, shb: int, cin: int) -> None:
        def _c(k_cur: int, i: int) -> int:
            bs = (((xa >> (i + sha)) & 1) if (i + sha) >= 0 else 0) + (((xb >> (i + shb)) & 1) if (i + shb) >= 0 else 0) + k_cur
            vals[nid[f"{tag}_s_{i}"]] = bs & 1
            _set_if(f"{tag}_k_{i+1}", bs >> 1) if i + 1 < wt_n else None
            return bs >> 1
        reduce(_c, range(wt_n), cin)

    def _fill(x_cur: int, t: int) -> int:
        wt = widths[t]
        reduce(lambda _a, i: vals.__setitem__(nid[f"x_{t}_{i}"], (x_cur >> i) & 1), range(wt), None)
        if f"r3_{t}_0" in nid:
            rm3 = x_cur % 3
            reduce(lambda _a, j: _set_if(f"r3_{t}_{j}", int(rm3 == j)), (0, 1, 2), None)
            s_alt = sum(map(lambda i: (1 if (i & 1) == 0 else -1) * ((x_cur >> i) & 1), range(wt)))
            q_min = (-(wt // 2) - 2) // 3
            qs = ((s_alt - rm3) // 3) - q_min
            n_qb = max(1, ((((wt + 1) // 2) // 3) - q_min + 1).bit_length())
            reduce(lambda _a, p: _set_if(f"q3_{t}_{p}", (qs >> p) & 1), range(n_qb), None)
        if f"r9_{t}_0" in nid:
            rm9, p2m9 = x_cur % 9, (1, 2, 4, 8, 7, 5)
            reduce(lambda _a, j: _set_if(f"r9_{t}_{j}", int(rm9 == j)), range(9), None)
            s9 = sum(map(lambda i: p2m9[i % 6] * ((x_cur >> i) & 1), range(wt)))
            qs9, n_q9 = (s9 - rm9) // 9, max(1, (sum(map(lambda i: p2m9[i % 6], range(wt))) // 9).bit_length())
            reduce(lambda _a, p: _set_if(f"q9_{t}_{p}", (qs9 >> p) & 1), range(n_q9), None)
        if t >= horizon_l:
            return x_cur
        wt_n, (mid_v, delta) = widths[t + 1], _odd_step_mid(a_val, c_val, x_cur)
        if a_val == 3:
            _trace(f"m{t}", wt_n, x_cur, x_cur, 0, 1, delta & 1)
            _trace(f"d{t}", wt_n, mid_v, delta & ~1, 0, 0, 0) if (delta & ~1) else None
        else:
            _trace(f"f{t}", wt_n, x_cur, x_cur, -1, 1, 1)
        return smap.step(x_cur)

    reduce(_fill, range(horizon_l + 1), x0)
    return vals


def _eval_row_viols(eq_rows: Sequence[_LP_Row], ub_rows: Sequence[_LP_Row], vals: Sequence[int]) -> int:
    return sum(map(lambda r: int(abs(sum(map(lambda tv: tv[1] * vals[tv[0]], r[0])) - r[1]) > 1e-8), eq_rows)) + sum(map(lambda r: int(sum(map(lambda tv: tv[1] * vals[tv[0]], r[0])) - r[1] > 1e-8), ub_rows))


# --- Pillar 1: Strengthened Bit-Adder Polytope + Exact CG / Balas Split Cuts ---


def _v2_cut_rows(x_vars: Tuple[Tuple[int, ...], ...], w_idx: Tuple[int, ...], widths: Tuple[int, ...], horizon_l: int, is_pos1: bool) -> List[_LP_Row]:
    """Exact `v_2(x_t + 1) <= W_t` (for `3x+1`) or `v_2(x_t - 1) <= W_t - 1` (for excised `3x-1`)."""
    out: List[_LP_Row] = []

    def _at_t(_u: None, t: int) -> None:
        wt = widths[t]
        if is_pos1 and t + wt < horizon_l:
            out.append((list(map(lambda j: (w_idx[t + j], 1.0), range(wt + 1))), float(wt)))
        elif (not is_pos1) and t + wt - 1 < horizon_l and wt >= 2:
            out.append((list(map(lambda j: (w_idx[t + j], 1.0), range(wt))), float(wt - 1)))
        k_lim = min(wt, horizon_l - t)
        reduce(
            lambda _u2, k: reduce(
                lambda _u3, i: out.append((list(map(lambda j: (w_idx[t + j], 1.0), range(k))) + [(x_vars[t][i], -1.0 if is_pos1 else 1.0)], float(k - 1 if is_pos1 else k))),
                range(0 if is_pos1 else 1, k), None,
            ),
            range(2, k_lim + 1), None,
        )

    reduce(_at_t, range(horizon_l), None)
    return out


def _rlt2_pos1_rows(x_vars: Tuple[Tuple[int, ...], ...], widths: Tuple[int, ...], horizon_l: int) -> List[_LP_Row]:
    """Exact `mod 8` 2-bit step convex-hull facets for `3x + 1` (`w_t, x_{t,1}, x_{t,2} -> x_{t+1,1}`)."""
    out: List[_LP_Row] = []
    _emit = lambda t: out.extend((
        ([(x_vars[t][0], 1.0), (x_vars[t][1], -1.0), (x_vars[t][2], -1.0), (x_vars[t + 1][1], -1.0)], 0.0),
        ([(x_vars[t][0], 1.0), (x_vars[t][1], -1.0), (x_vars[t][2], 1.0), (x_vars[t + 1][1], 1.0)], 2.0),
        ([(x_vars[t][0], 1.0), (x_vars[t][1], 1.0), (x_vars[t][2], -1.0), (x_vars[t + 1][1], 1.0)], 2.0),
        ([(x_vars[t][0], 1.0), (x_vars[t][1], 1.0), (x_vars[t][2], 1.0), (x_vars[t + 1][1], -1.0)], 2.0),
        ([(x_vars[t + 1][1], 1.0), (x_vars[t][2], -1.0), (x_vars[t][0], -1.0)], 0.0),
        ([(x_vars[t][2], 1.0), (x_vars[t + 1][1], -1.0), (x_vars[t][0], -1.0)], 0.0),
    )) if (widths[t] >= 3 and widths[t + 1] >= 2) else None
    reduce(lambda _u, t: _emit(t), range(horizon_l), None)
    return out


def build_strengthened_bit_polytope(
    a_val: int, c_val: int, bits_b: int, horizon_l: int,
    dyadic_shell: bool = False, add_v2_runs: bool = True, add_zero_runs: bool = True,
    add_2bit_rlt: bool = False, neg1_excised: bool = False,
) -> Dict[str, object]:
    """Extend `build_bit_adder_polytope` with `+1`-specific `v_2` run cuts, `0`-run cuts, and RLT-2."""
    base = build_bit_adder_polytope(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell)
    x_vars, w_idx, widths = base["x_vars"], base["w_indices"], base["widths"]  # type: ignore[assignment]
    ub_rows: List[_LP_Row] = list(base["ub_rows"])  # type: ignore[arg-type]
    r_v2 = _v2_cut_rows(x_vars, w_idx, widths, horizon_l, True) if (add_v2_runs and a_val == 3 and c_val == 1) else (_v2_cut_rows(x_vars, w_idx, widths, horizon_l, False) if (add_v2_runs and neg1_excised and a_val == 3 and c_val == -1) else [])
    ub_rows.extend(r_v2)
    z_rows: List[_LP_Row] = []
    if add_zero_runs:
        reduce(lambda _u, t: z_rows.append((list(map(lambda j: (w_idx[t + j], -1.0), range(widths[t]))), -1.0)) if (t + widths[t] - 1 < horizon_l) else None, range(horizon_l), None)
        ub_rows.extend(z_rows)
    r2 = _rlt2_pos1_rows(x_vars, widths, horizon_l) if (add_2bit_rlt and a_val == 3 and c_val == 1) else []
    ub_rows.extend(r2)
    return {**base, "ub_rows": tuple(ub_rows), "n_v2_cuts": len(r_v2), "n_zero_cuts": len(z_rows), "n_rlt2_cuts": len(r2), "neg1_excised": neg1_excised}


def _solve_lp_state(eq_rows: Sequence[_LP_Row], ub_rows: Sequence[_LP_Row], n_vars: int, c_lp: Sequence[float], lb: Sequence[float], ub: Sequence[float]) -> object:
    return _scipy_linprog(c=c_lp, A_ub=_rows_to_csc(ub_rows, n_vars), b_ub=list(map(lambda r: r[1], ub_rows)), A_eq=_rows_to_csc(eq_rows, n_vars), b_eq=list(map(lambda r: r[1], eq_rows)), bounds=list(zip(lb, ub)), method="highs")


def _certify_infeasible_bounds(eq_rows: Sequence[_LP_Row], ub_rows: Sequence[_LP_Row], n_vars: int, lb: Sequence[float], ub: Sequence[float]) -> Tuple[bool, str]:
    fix_eq: List[_LP_Row] = []
    reduce(lambda _u, i: fix_eq.append(([(i, 1.0)], float(lb[i]))) if abs(ub[i] - lb[i]) < 1e-12 else None, range(n_vars), None)
    all_eq = tuple(eq_rows) + tuple(fix_eq)
    aux_ub = tuple(map(lambda r: (r[0] + [(n_vars, -1.0)], r[1]), ub_rows))
    aux_res = _scipy_linprog(c=[0.0] * n_vars + [1.0], A_ub=_rows_to_csc(aux_ub, n_vars + 1), b_ub=list(map(lambda r: r[1], ub_rows)), A_eq=_rows_to_csc(all_eq, n_vars + 1), b_eq=list(map(lambda r: r[1], all_eq)), bounds=[(0.0, 1.0)] * n_vars + [(0.0, None)], method="highs")
    lam_r = tuple(map(lambda v: -float(v), aux_res.eqlin.marginals)) if aux_res.eqlin is not None else ()
    mu_r = tuple(map(lambda v: -float(v), aux_res.ineqlin.marginals)) if aux_res.ineqlin is not None else ()
    return verify_farkas_exact_cuts(all_eq, ub_rows, n_vars, lam_r, mu_r)


def _gomory_chvatal_from_row(eq_rows: Sequence[_LP_Row], ub_rows: Sequence[_LP_Row], x_cur: Sequence[float], lam: Sequence[float], mu: Sequence[float], n_vars: int) -> Optional[_LP_Row]:
    acc: Dict[int, Fraction] = {}
    _add = lambda cf, ts: None if cf == 0 else reduce(lambda _u, tv: acc.__setitem__(tv[0], acc.get(tv[0], Fraction(0)) + cf * _frac_from_float(tv[1])), ts, None)
    reduce(lambda _u, i: _add(Fraction(lam[i]).limit_denominator(1024), eq_rows[i][0]) if abs(lam[i]) > 1e-6 else None, range(len(eq_rows)), None)
    reduce(lambda _u, i: _add(max(Fraction(0), Fraction(mu[i]).limit_denominator(1024)), ub_rows[i][0]) if mu[i] > 1e-6 else None, range(len(ub_rows)), None)
    if not acc:
        return None
    rhs = sum(map(lambda i: Fraction(lam[i]).limit_denominator(1024) * _frac_from_float(eq_rows[i][1]), filter(lambda i: abs(lam[i]) > 1e-6, range(len(eq_rows)))), Fraction(0)) + sum(map(lambda i: max(Fraction(0), Fraction(mu[i]).limit_denominator(1024)) * _frac_from_float(ub_rows[i][1]), filter(lambda i: mu[i] > 1e-6, range(len(ub_rows)))), Fraction(0))
    floored = tuple(filter(lambda kv: kv[1] != 0, map(lambda kv: (kv[0], math.floor(kv[1])), acc.items())))
    rhs_fl = float(math.floor(rhs))
    if not floored or len(floored) > min(n_vars, 40):
        return None
    return (list(map(lambda kv: (kv[0], float(kv[1])), floored)), rhs_fl) if sum(map(lambda kv: float(kv[1]) * x_cur[kv[0]], floored)) > rhs_fl + 1e-4 else None


def run_cg_and_split_cut_closure(
    poly: Dict[str, object], a_val: int, c_val: int, bits_b: int, horizon_l: int,
    max_rounds: int = 6, max_split_vars: int = 6, milp_time_limit: float = 3.0, verify_orbits: Sequence[int] = (),
) -> Dict[str, object]:
    """Run LP + exact Fraction Balas variable-fixing / CG cuts + HiGHS MILP."""
    if not HAS_SCIPY:
        return {"has_scipy": False, "lp_status": "SKIPPED", "milp_status": "SKIPPED", "exact_viols": 0}
    n_vars = int(poly["n_vars"])  # type: ignore[arg-type]
    eq_rows: List[_LP_Row] = list(poly["eq_rows"])  # type: ignore[arg-type]
    ub_rows: List[_LP_Row] = list(poly["ub_rows"])  # type: ignore[arg-type]
    w_idx, x_vars = poly["w_indices"], poly["x_vars"]  # type: ignore[assignment]
    c_lp = [0.0] * n_vars
    reduce(lambda _u, wi: c_lp.__setitem__(wi, -1.0), w_idx, None)

    def _round(state: Tuple[List[float], List[float], int, int, int, str, bool, bool, Optional[Dict[str, object]], str], _r: int) -> Tuple[List[float], List[float], int, int, int, str, bool, bool, Optional[Dict[str, object]], str]:
        lb, ub, n_fix, n_cg, r_done, status, farkas_ok, done, init_snap, f_gap = state
        if done:
            return state
        res = _solve_lp_state(eq_rows, ub_rows, n_vars, c_lp, lb, ub)
        if res.status == 2:
            ok, gp = _certify_infeasible_bounds(eq_rows, ub_rows, n_vars, lb, ub)
            return (lb, ub, n_fix, n_cg, r_done + 1, "CG_SPLIT_UNSAT", ok, True, init_snap, gp)
        if res.status != 0 or res.x is None:
            return (lb, ub, n_fix, n_cg, r_done + 1, f"STATUS_{res.status}", False, True, init_snap, f_gap)
        xv = res.x
        w_vals, x0_vals = tuple(map(lambda i: round(float(xv[i]), 4), w_idx)), tuple(map(lambda i: round(float(xv[i]), 4), x_vars[0][:bits_b]))
        defect = max(map(lambda v: min(float(v), 1.0 - float(v)), xv), default=0.0)
        snap = init_snap or {"init_w_sum": round(-float(res.fun), 6), "init_ballot_slack": round(-float(res.fun) - float(m_min_strict_ballot(horizon_l)), 6), "init_boolean_defect": round(defect, 6), "init_x0_bits_head": x0_vals[:min(10, len(x0_vals))], "init_w_head": w_vals[:min(12, len(w_vals))]}
        if defect <= 1e-4:
            return (lb, ub, n_fix, n_cg, r_done + 1, "IntegerFeasible", False, True, snap, f_gap)
        fracs = sorted(filter(lambda iv: 1e-3 < iv[1] < 1.0 - 1e-3 and ub[iv[0]] - lb[iv[0]] > 0.5, enumerate(xv)), key=lambda iv: (abs(iv[1] - 0.5), iv[0]))[:max_split_vars]
        new_lb, new_ub = list(lb), list(ub)

        def _probe(acc_b: Tuple[int, bool, str], iv: Tuple[int, float]) -> Tuple[int, bool, str]:
            nf_b, f_bad, fg = acc_b
            if f_bad:
                return acc_b
            vi, ub0, lb1 = iv[0], list(new_ub), list(new_lb)
            ub0[vi], lb1[vi] = 0.0, 1.0
            r0 = _solve_lp_state(eq_rows, ub_rows, n_vars, c_lp, new_lb, ub0)
            r1 = _solve_lp_state(eq_rows, ub_rows, n_vars, c_lp, lb1, new_ub)
            if r0.status == 2 and r1.status == 2:
                ok0, gp0 = _certify_infeasible_bounds(eq_rows, ub_rows, n_vars, new_lb, ub0)
                ok1, gp1 = _certify_infeasible_bounds(eq_rows, ub_rows, n_vars, lb1, new_ub)
                return (nf_b, True, f"b0={gp0},b1={gp1}" if (ok0 and ok1) else "dual_fail")
            if r0.status == 2:
                new_lb[vi] = 1.0
                return (nf_b + 1, False, fg)
            if r1.status == 2:
                new_ub[vi] = 0.0
                return (nf_b + 1, False, fg)
            return acc_b

        nf_add, both_unsat, b_gap = reduce(_probe, fracs, (0, False, f_gap))
        if both_unsat:
            return (new_lb, new_ub, n_fix + nf_add, n_cg, r_done + 1, "CG_SPLIT_UNSAT", b_gap != "dual_fail", True, snap, b_gap)
        lam_r = tuple(map(lambda v: -float(v), res.eqlin.marginals)) if res.eqlin is not None else ()
        mu_r = tuple(map(lambda v: -float(v), res.ineqlin.marginals)) if res.ineqlin is not None else ()
        cg_cut = _gomory_chvatal_from_row(eq_rows, ub_rows, xv, lam_r, mu_r, n_vars)
        if cg_cut is not None:
            ub_rows.append(cg_cut)
        cg_add = int(cg_cut is not None)
        return (new_lb, new_ub, n_fix + nf_add, n_cg + cg_add, r_done + 1, "PhantomFeasible", False, (nf_add == 0 and cg_add == 0), snap, f_gap)

    lb_f, ub_f, n_fix_tot, n_cg_tot, r_used, status, f_ok, _, snap0, f_gap = reduce(_round, range(max_rounds + 1), ([0.0] * n_vars, [1.0] * n_vars, 0, 0, 0, "INIT", False, False, None, ""))
    final_lp = _solve_lp_state(eq_rows, ub_rows, n_vars, c_lp, lb_f, ub_f) if status == "PhantomFeasible" else None
    final_w_sum = round(-float(final_lp.fun), 6) if (final_lp is not None and final_lp.status == 0) else None
    final_slack = round(final_w_sum - float(m_min_strict_ballot(horizon_l)), 6) if final_w_sum is not None else None
    cut_viols = sum(map(lambda x0: _eval_row_viols(eq_rows, ub_rows, _assign_poly_orbit(poly, a_val, c_val, x0)), verify_orbits))
    t0 = time.perf_counter()
    a_eq, b_eq, a_ub, b_ub = _rows_to_csc(eq_rows, n_vars), list(map(lambda r: r[1], eq_rows)), _rows_to_csc(ub_rows, n_vars), list(map(lambda r: r[1], ub_rows))
    m_res = _scipy_milp(c=[0.0] * n_vars, integrality=[1] * n_vars, bounds=_scipy_Bounds(0.0, 1.0), constraints=[_scipy_LinearConstraint(a_eq, b_eq, b_eq), _scipy_LinearConstraint(a_ub, -float("inf"), b_ub)], options={"time_limit": float(milp_time_limit)})
    m_x0 = reduce(lambda a, i: a | ((int(round(float(m_res.x[x_vars[0][i]]))) & 1) << i), range(bits_b), 0) if (m_res.status == 0 and m_res.x is not None) else None
    return {
        "has_scipy": True, "n_vars": n_vars, "n_eq": len(eq_rows), "n_ub": len(ub_rows),
        "lp_status": status, "exact_farkas_valid": f_ok, "farkas_gap": f_gap, "rounds_used": r_used,
        "n_vars_fixed": n_fix_tot, "n_cg_cuts": n_cg_tot, "init_snapshot": snap0 or {},
        "final_w_sum": final_w_sum, "final_ballot_slack": final_slack,
        "milp_status": "SAT" if m_res.status == 0 else ("UNSAT" if m_res.status == 2 else f"TIME_LIMIT_{m_res.status}"),
        "milp_witness_x0": m_x0, "milp_elapsed_s": round(time.perf_counter() - t0, 4), "exact_viols": cut_viols,
    }


# --- Pillar 2: Exact Tseitin CNF, UP / FL / Res_2, DPLL, Strong UP-Backdoors ---


def _cnf_simplify_add(out: List[Clause], raw: Sequence[Tuple[int, int]]) -> None:
    if any(map(lambda vs: vs[0] == 0 and vs[1] == 1, raw)):
        return None
    lits = tuple(sorted(frozenset(map(lambda vs: vs[0] if vs[1] == 1 else -vs[0], filter(lambda vs: vs[0] != 0, raw)))))
    if any(map(lambda lt: -lt in lits, lits)):
        return None
    out.append(lits)
    return None


def _cnf_truth_encode(out: List[Clause], inputs: Tuple[Tuple[Optional[int], int], ...], pred: Callable[[Tuple[int, ...]], bool]) -> None:
    k = len(inputs)
    _row = lambda m: None if pred(tuple(map(lambda i: (m >> i) & 1, range(k)))) else _cnf_simplify_add(out, tuple(map(lambda i: (0, (1 - inputs[i][1]) if ((m >> i) & 1) else inputs[i][1]) if inputs[i][0] is None else (inputs[i][0] + 1, 0 if ((m >> i) & 1) else 1), range(k))))  # type: ignore[operator]
    reduce(lambda _u, m: _row(m), range(1 << k), None)


def _cnf_ripple_adder(clauses: List[Clause], alloc: Callable[[str], int], tag: str, width: int, a_vs: Tuple[Optional[int], ...], b_vs: Tuple[Optional[int], ...], b_cs: Tuple[int, ...], cin: int) -> Tuple[int, ...]:
    def _bit(acc: Tuple[Tuple[int, ...], Optional[int], int], i: int) -> Tuple[Tuple[int, ...], Optional[int], int]:
        s_seq, k_v, k_c = acc
        sv, av, bv, bc = alloc(f"{tag}_s_{i}"), a_vs[i], b_vs[i], b_cs[i]
        _cnf_truth_encode(clauses, ((sv, 0), (av, 0), (bv, bc), (k_v, k_c)), lambda t: t[0] == ((t[1] + t[2] + t[3]) & 1))
        if i + 1 >= width:
            return (s_seq + (sv,), None, 0)
        if av is None and bv is None:
            return (s_seq + (sv,), k_v, bc) if bc == 1 else (s_seq + (sv,), None, int(bc + k_c >= 2))
        kv_n = alloc(f"{tag}_k_{i+1}")
        _cnf_truth_encode(clauses, ((kv_n, 0), (av, 0), (bv, bc), (k_v, k_c)), lambda t: t[0] == ((t[1] + t[2] + t[3]) >> 1))
        return (s_seq + (sv,), kv_n, 0)
    return reduce(_bit, range(width), ((), None, cin))[0]


def build_collatz_tseitin_cnf(
    a_val: int, c_val: int, bits_b: int, horizon_l: int,
    dyadic_shell: bool = False, add_v2_runs: bool = True, excise_x0: Sequence[int] = (),
) -> Dict[str, object]:
    """Compile exact unwrapped B-bit strict-ballot circuit into 1-indexed CNF clauses."""
    widths, names, clauses = _bit_widths(a_val, c_val, bits_b, horizon_l), [], []
    alloc = lambda nm: (names.append(nm) or (len(names) - 1))  # type: ignore[func-returns-value]
    x_vars = tuple(map(lambda t: tuple(map(lambda i: alloc(f"x_{t}_{i}"), range(widths[t]))), range(horizon_l + 1)))
    w_idx = tuple(map(lambda t: x_vars[t][0], range(horizon_l)))
    clauses.append((x_vars[0][0] + 1,))
    reduce(lambda _u, i: clauses.append((-(x_vars[0][i] + 1),)), range(bits_b, widths[0]), None)
    clauses.append((x_vars[0][bits_b - 1] + 1,)) if (dyadic_shell and bits_b - 1 < widths[0]) else None
    reduce(lambda _u, ex: clauses.append(tuple(map(lambda i: -(x_vars[0][i] + 1) if ((ex >> i) & 1) else (x_vars[0][i] + 1), range(bits_b)))) if (0 < ex < (1 << bits_b)) else None, excise_x0, None)
    m_cap = m_min_strict_ballot(horizon_l)

    def _step(prev_cnt: Tuple[Tuple[Optional[int], int], ...], t: int) -> Tuple[Tuple[Optional[int], int], ...]:
        wt_c, wt_n, xc, xn, zeros = widths[t], widths[t + 1], x_vars[t], x_vars[t + 1], (0,) * widths[t + 1]
        if a_val == 3:
            delta = (c_val + 1) // 2
            mid_vs = _cnf_ripple_adder(clauses, alloc, f"m{t}", wt_n, tuple(map(lambda i: xc[i] if i < wt_c else None, range(wt_n))), tuple(map(lambda i: xc[i + 1] if i + 1 < wt_c else None, range(wt_n))), zeros, delta & 1)
            d_hi = delta & ~1
            odd_vs = _cnf_ripple_adder(clauses, alloc, f"d{t}", wt_n, mid_vs, (None,) * wt_n, tuple(map(lambda i: (d_hi >> i) & 1, range(wt_n))), 0) if d_hi else mid_vs
        else:
            odd_vs = _cnf_ripple_adder(clauses, alloc, f"f{t}", wt_n, tuple(map(lambda i: xc[i - 1] if (i >= 1 and i - 1 < wt_c) else None, range(wt_n))), tuple(map(lambda i: xc[i + 1] if i + 1 < wt_c else None, range(wt_n))), zeros, 1)
        wt_v = xc[0]
        reduce(lambda _u, i: _cnf_truth_encode(clauses, ((xn[i], 0), (wt_v, 0), (odd_vs[i], 0), (xc[i + 1] if i + 1 < wt_c else None, 0)), lambda tv: tv[0] == (tv[2] if tv[1] == 1 else tv[3])), range(wt_n), None)

        def _upd(m: int) -> Tuple[Optional[int], int]:
            if m == 0:
                return (None, 1)
            if m > t + 1:
                return (None, 0)
            cc, cp = prev_cnt[m], prev_cnt[m - 1]
            if cc == (None, 1) or (cc == (None, 0) and cp == (None, 0)):
                return cc
            cv = alloc(f"cnt_{t+1}_{m}")
            _cnf_truth_encode(clauses, ((cv, 0), (wt_v, 0), cc, cp), lambda tv: tv[0] == int(tv[2] == 1 or (tv[1] == 1 and tv[3] == 1)))
            return (cv, 0)

        nxt_cnt, m_req = tuple(map(_upd, range(m_cap + 1))), m_min_strict_ballot(t + 1)
        if m_req <= m_cap:
            cv_req, cval_req = nxt_cnt[m_req]
            _cnf_simplify_add(clauses, ((cv_req + 1, 1),) if cv_req is not None else ((0, cval_req),))
        return nxt_cnt

    reduce(_step, range(horizon_l), ((None, 1),) + ((None, 0),) * m_cap)
    if add_v2_runs and a_val == 3 and c_val == 1:
        reduce(lambda _u, t: clauses.append(tuple(map(lambda j: -(w_idx[t + j] + 1), range(widths[t] + 1)))) if (t + widths[t] < horizon_l) else None, range(horizon_l), None)
    dedup = tuple(sorted(frozenset(clauses), key=lambda cl: (len(cl), cl)))
    return {"a_val": a_val, "c_val": c_val, "bits_b": bits_b, "horizon_l": horizon_l, "dyadic_shell": dyadic_shell, "widths": widths, "var_names": tuple(names), "n_vars": len(names), "x_vars": x_vars, "w_indices": w_idx, "input_vars": tuple(map(lambda i: x_vars[0][i] + 1, range(1, bits_b - (1 if dyadic_shell else 0)))), "clauses": dedup, "n_clauses": len(dedup)}


def verify_orbit_satisfies_cnf(cnf_obj: Dict[str, object], a_val: int, c_val: int, x0: int) -> int:
    """Certify 0 unsatisfied CNF clauses on a genuine surviving integer orbit."""
    names, widths, horizon_l, clauses = cnf_obj["var_names"], cnf_obj["widths"], int(cnf_obj["horizon_l"]), cnf_obj["clauses"]  # type: ignore[assignment,arg-type]
    nid, vals, smap = dict(map(lambda iv: (iv[1], iv[0]), enumerate(names))), [0] * len(names), ShortcutMap(a_val, c_val)

    def _tk(tag: str, wt_n: int, xa: int, xb: int, sha: int, shb: int, cin: int) -> None:
        def _c(k_cur: int, i: int) -> int:
            bs = (((xa >> (i + sha)) & 1) if (i + sha) >= 0 else 0) + (((xb >> (i + shb)) & 1) if (i + shb) >= 0 else 0) + k_cur
            vals[nid[f"{tag}_s_{i}"]] = bs & 1
            vals.__setitem__(nid[f"{tag}_k_{i+1}"], bs >> 1) if (i + 1 < wt_n and f"{tag}_k_{i+1}" in nid) else None
            return bs >> 1
        reduce(_c, range(wt_n), cin)

    def _fill(acc: Tuple[int, int], t: int) -> Tuple[int, int]:
        x_cur, m_cur = acc
        wt = widths[t]
        reduce(lambda _u, i: vals.__setitem__(nid[f"x_{t}_{i}"], (x_cur >> i) & 1), range(wt), None)
        if f"r3_{t}_0" in nid:
            rm3 = x_cur % 3
            reduce(lambda _u, j: vals.__setitem__(nid[f"r3_{t}_{j}"], int(rm3 == j)), (0, 1, 2), None)
            if f"m3_{t}_0_0" in nid:
                def _fm3(ar: int, i: int) -> int:
                    nr = (ar + ((1 if (i & 1) == 0 else 2) * ((x_cur >> i) & 1))) % 3
                    reduce(lambda _u, j: vals.__setitem__(nid[f"m3_{t}_{i}_{j}"], int(nr == j)), (0, 1, 2), None)
                    return nr
                reduce(_fm3, range(wt), 0)
        if t >= horizon_l:
            return acc
        wt_n, (mid_v, delta) = widths[t + 1], _odd_step_mid(a_val, c_val, x_cur)
        if a_val == 3:
            _tk(f"m{t}", wt_n, x_cur, x_cur, 0, 1, delta & 1)
            _tk(f"d{t}", wt_n, mid_v, delta & ~1, 0, 0, 0) if (delta & ~1) else None
        else:
            _tk(f"f{t}", wt_n, x_cur, x_cur, -1, 1, 1)
        m_nxt = m_cur + (x_cur & 1)
        reduce(lambda _u, m: vals.__setitem__(nid[f"cnt_{t+1}_{m}"], int(m_nxt >= m)) if f"cnt_{t+1}_{m}" in nid else None, range(1, t + 2), None)
        return (smap.step(x_cur), m_nxt)

    reduce(_fill, range(horizon_l + 1), (x0, 0))
    return sum(map(lambda cl: int(not any(map(lambda lt: (vals[abs(lt) - 1] == 1) if lt > 0 else (vals[abs(lt) - 1] == 0), cl))), clauses))


def _unit_propagate(clauses: Tuple[Clause, ...], init_lits: Sequence[int]) -> Tuple[str, Dict[int, int], Tuple[Clause, ...]]:
    seed: Dict[int, int] = {}
    if reduce(lambda b, lt: True if (b or (abs(lt) in seed and seed[abs(lt)] != int(lt > 0))) else (seed.__setitem__(abs(lt), int(lt > 0)) or False), init_lits, False):
        return ("CONFLICT", seed, ())

    def _pass(state: Tuple[str, Dict[int, int], Tuple[Clause, ...], bool], _r: int) -> Tuple[str, Dict[int, int], Tuple[Clause, ...], bool]:
        st, assn, cls, done = state
        if done or st != "OPEN":
            return state
        nxt_cls: List[Clause] = []
        units: List[int] = []
        bad = False

        def _red(_u: None, cl: Clause) -> None:
            nonlocal bad
            if bad or any(map(lambda lt: abs(lt) in assn and assn[abs(lt)] == int(lt > 0), cl)):
                return None
            rem = tuple(filter(lambda lt: abs(lt) not in assn, cl))
            if not rem:
                bad = True
            elif len(rem) == 1:
                units.append(rem[0])
            else:
                nxt_cls.append(rem)
            return None

        reduce(_red, cls, None)
        if bad:
            return ("CONFLICT", assn, (), True)
        if not nxt_cls and not units:
            return ("SAT", assn, (), True)
        if not units:
            return ("OPEN", assn, tuple(nxt_cls), True)
        na = dict(assn)
        return ("CONFLICT", na, (), True) if reduce(lambda b, lt: True if (b or (abs(lt) in na and na[abs(lt)] != int(lt > 0))) else (na.__setitem__(abs(lt), int(lt > 0)) or False), units, False) else ("OPEN", na, tuple(nxt_cls), False)

    st_f, a_f, c_f, _ = reduce(_pass, range(min(180, max(4, len(clauses) + 2))), ("OPEN", seed, clauses, False))
    return (st_f, a_f, c_f)


def run_unit_prop_and_failed_literal(clauses: Tuple[Clause, ...], n_vars: int, fixed_lits: Sequence[int] = (), max_fl_vars: int = 80) -> Dict[str, object]:
    """Run fixed-point UP and 1-step Failed-Literal probing."""
    st, assn, rem = _unit_propagate(clauses, fixed_lits)
    if st != "OPEN":
        return {"up_status": st, "up_fixed": len(assn), "fl_status": st, "fl_fixed": len(assn), "rem_clauses": len(rem)}
    open_vars = tuple(sorted(frozenset(map(abs, chain.from_iterable(rem)))))[:max_fl_vars]

    def _p(acc: Tuple[List[int], bool], v: int) -> Tuple[List[int], bool]:
        forced, unsat = acc
        if unsat:
            return acc
        s1, s0 = _unit_propagate(rem, (v,))[0], _unit_propagate(rem, (-v,))[0]
        return (forced, True) if (s1 == "CONFLICT" and s0 == "CONFLICT") else ((forced + [-v], False) if s1 == "CONFLICT" else ((forced + [v], False) if s0 == "CONFLICT" else acc))

    forced, fl_unsat = reduce(_p, open_vars, ([], False))
    if fl_unsat:
        return {"up_status": "OPEN", "up_fixed": len(assn), "fl_status": "CONFLICT", "fl_fixed": n_vars, "rem_clauses": 0}
    st2, assn2, rem2 = _unit_propagate(rem, forced)
    return {"up_status": "OPEN", "up_fixed": len(assn), "fl_status": st2, "fl_fixed": len(assn) + len(assn2), "fl_new_units": len(forced), "rem_clauses": len(rem2)}


def run_width2_resolution(clauses: Tuple[Clause, ...], max_new: int = 1500) -> Dict[str, object]:
    """Exact binary-clause width-2 resolution closure followed by UP."""
    st0, _, rem0 = _unit_propagate(clauses, ())
    if st0 != "OPEN":
        return {"res2_status": st0, "n_binary_init": 0, "n_binary_final": 0}
    bins0 = frozenset(filter(lambda cl: len(cl) == 2, rem0))

    def _step(acc: Tuple[FrozenSet[Clause], bool], _r: int) -> Tuple[FrozenSet[Clause], bool]:
        cur, done = acc
        if done or len(cur) > max_new:
            return (cur, True)
        by_lit: Dict[int, List[int]] = {}
        reduce(lambda _u, cl: (by_lit.setdefault(cl[0], []).append(cl[1]), by_lit.setdefault(cl[1], []).append(cl[0])) and None, cur, None)
        derived: List[Clause] = []
        reduce(lambda _u, p: derived.extend(chain.from_iterable(map(lambda u: tuple(map(lambda v: (u, u) if u == v else tuple(sorted((u, v))), by_lit.get(-p, ()))), by_lit[p]))) if (-p in by_lit and len(derived) < max_new) else None, tuple(by_lit.keys()), None)
        nontaut = frozenset(filter(lambda cl: len(cl) == 2 and cl[0] != -cl[1], derived))
        units = tuple(map(lambda cl: cl[0], filter(lambda cl: len(cl) == 2 and cl[0] == cl[1], derived)))
        if units and _unit_propagate(rem0 + tuple(cur), units)[0] == "CONFLICT":
            return (cur | nontaut, True)
        nxt = cur | nontaut
        return (nxt, len(nxt) == len(cur))

    bins_f, _ = reduce(_step, range(8), (bins0, False))
    return {"res2_status": _unit_propagate(rem0 + tuple(bins_f), ())[0], "n_binary_init": len(bins0), "n_binary_final": len(bins_f)}


def _dpll_solve_order(clauses: Tuple[Clause, ...], order_vars: Tuple[int, ...], order_mode: str, max_nodes: int) -> Dict[str, object]:
    st0, _, rem0 = _unit_propagate(clauses, ())
    if st0 != "OPEN":
        return {"status": st0, "decisions": 0, "conflicts": int(st0 == "CONFLICT"), "capped": False}
    eff_nodes = min(max_nodes, 128) if order_mode == "max_occ" else max_nodes

    def _pick(rem: Tuple[Clause, ...]) -> int:
        open_s = frozenset(map(abs, chain.from_iterable(rem)))
        hit = next(filter(lambda v: v in open_s, order_vars), None) if order_mode in ("lsb", "msb") else None
        if hit is not None:
            return hit
        cnts: Dict[int, int] = {}
        reduce(lambda _u, lt: cnts.__setitem__(abs(lt), cnts.get(abs(lt), 0) + 1), chain.from_iterable(rem), None)
        return max(cnts.items(), key=lambda kv: (kv[1], -kv[0]))[0]

    def _tick(state: Tuple[Tuple[Tuple[Tuple[Clause, ...], Tuple[int, ...]], ...], int, int, str, bool], _i: int) -> Tuple[Tuple[Tuple[Tuple[Clause, ...], Tuple[int, ...]], ...], int, int, str, bool]:
        stk, dec, conf, res, done = state
        if done:
            return state
        if not stk:
            return (stk, dec, conf, "UNSAT", True)
        if dec >= eff_nodes:
            return (stk, dec, conf, "CAP", True)
        (cl_cur, fixed), rest = stk[-1], stk[:-1]
        st, _, rem = _unit_propagate(cl_cur, fixed)
        if st == "CONFLICT":
            return (rest, dec, conf + 1, res, False)
        if st == "SAT":
            return (rest, dec, conf, "SAT", True)
        bv = _pick(rem)
        return (rest + ((rem, (-bv,)), (rem, (bv,))), dec + 1, conf, res, False)

    _, dec_f, conf_f, status_f, done_f = reduce(_tick, range(eff_nodes * 3 + 16), (((rem0, ()),), 0, 0, "OPEN", False))
    return {"status": status_f if done_f else "CAP", "decisions": dec_f, "conflicts": conf_f, "capped": (not done_f or status_f == "CAP")}


def measure_dpll_tree_and_strong_backdoor(cnf_obj: Dict[str, object], max_nodes: int = 2048, max_backdoor_b: int = 8) -> Dict[str, object]:
    """Audit pure-functional DPLL tree sizes (`lsb`/`msb`/`max_occ`) and Strong UP-Backdoors."""
    clauses, input_vars, bits_b = cnf_obj["clauses"], cnf_obj["input_vars"], int(cnf_obj["bits_b"])  # type: ignore[assignment,arg-type]
    d_lsb = _dpll_solve_order(clauses, input_vars, "lsb", max_nodes)
    d_msb = _dpll_solve_order(clauses, tuple(reversed(input_vars)), "msb", max_nodes)
    d_occ = _dpll_solve_order(clauses, input_vars, "max_occ", min(max_nodes, 256))
    out: Dict[str, object] = {"dpll_lsb": d_lsb, "dpll_msb": d_msb, "dpll_max_occ": d_occ, "n_free_input_bits": len(input_vars)}
    if bits_b <= max_backdoor_b and d_lsb["status"] == "UNSAT":
        n_free, up_base = len(input_vars), len(_unit_propagate(clauses, ())[1])
        per_bit = tuple(map(lambda v: (v, _unit_propagate(clauses, (v,))[0] == "CONFLICT", _unit_propagate(clauses, (-v,))[0] == "CONFLICT", len(_unit_propagate(clauses, (v,))[1]) - up_base), input_vars))
        _is_strong = lambda sub: all(map(lambda mask: _unit_propagate(clauses, tuple(map(lambda i: sub[i] if ((mask >> i) & 1) else -sub[i], range(len(sub)))))[0] == "CONFLICT", range(1 << len(sub))))
        _find_k = lambda best, k: best if best is not None else ((0 if _unit_propagate(clauses, ())[0] == "CONFLICT" else None) if k == 0 else (k if (len(tuple(combinations(input_vars, k))) * (1 << k) <= 512 and any(map(_is_strong, combinations(input_vars, k)))) else None))
        bd_k = reduce(_find_k, range(n_free + 1), None)
        out.update({"min_strong_up_backdoor": bd_k, "backdoor_ratio": round(float(bd_k) / float(max(1, n_free)), 4) if bd_k is not None else None, "n_conflict_forcing_bits": sum(map(lambda p: int(p[1] or p[2]), per_bit)), "max_single_bit_up_gain": max(map(lambda p: p[3], per_bit), default=0)})
    return out


# --- Pillar 3: Gate-6 Coupled `mod 3` (and `mod 9`) Extended Lifting ---


def _mod3_transition_maps(a_val: int, c_val: int) -> Tuple[Tuple[int, int, int], Tuple[int, int, int]]:
    return ((0, 2, 1), tuple(map(lambda j: (2 * (a_val * j + c_val)) % 3, (0, 1, 2))))  # type: ignore[return-value]


def build_mod3_extended_polytope(
    a_val: int, c_val: int, bits_b: int, horizon_l: int, dyadic_shell: bool = False,
    add_v2_runs: bool = True, add_zero_runs: bool = True, add_mod9: bool = False, neg1_excised: bool = False,
) -> Dict[str, object]:
    """Adjoin exact binary-encoded ternary quotient `q3_t` and one-hot `r3_{t,0..2}` (plus optional `mod 9`)."""
    base = build_strengthened_bit_polytope(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell, add_v2_runs=add_v2_runs, add_zero_runs=add_zero_runs, neg1_excised=neg1_excised)
    names: List[str] = list(base["var_names"])  # type: ignore[arg-type]
    eq_rows: List[_LP_Row] = list(base["eq_rows"])  # type: ignore[arg-type]
    ub_rows: List[_LP_Row] = list(base["ub_rows"])  # type: ignore[arg-type]
    x_vars, widths = base["x_vars"], base["widths"]  # type: ignore[assignment]
    alloc = lambda nm: (names.append(nm) or (len(names) - 1))  # type: ignore[func-returns-value]
    r3_vars = tuple(map(lambda t: tuple(map(lambda j: alloc(f"r3_{t}_{j}"), (0, 1, 2))), range(horizon_l + 1)))
    ev_map, od_map = _mod3_transition_maps(a_val, c_val)

    def _add_r3(_u: None, t: int) -> None:
        wt, (r0, r1, r2) = widths[t], r3_vars[t]
        eq_rows.append(([(r0, 1.0), (r1, 1.0), (r2, 1.0)], 1.0))
        q_min, q_max = (-(wt // 2) - 2) // 3, ((wt + 1) // 2) // 3
        n_qb = max(1, (q_max - q_min + 1).bit_length())
        q_vs = tuple(map(lambda p: alloc(f"q3_{t}_{p}"), range(n_qb)))
        eq_rows.append((list(map(lambda i: (x_vars[t][i], 1.0 if (i & 1) == 0 else -1.0), range(wt))) + list(map(lambda p: (q_vs[p], float(-3 * (1 << p))), range(n_qb))) + [(r1, -1.0), (r2, -2.0)], float(3 * q_min)))
        if t < horizon_l:
            wt_v = x_vars[t][0]
            def _mux(_u2: None, u: int) -> None:
                ru = r3_vars[t + 1][u]
                evs = tuple(map(lambda j: (r3_vars[t][j], 1.0), filter(lambda j: ev_map[j] == u, (0, 1, 2))))
                ods = tuple(map(lambda j: (r3_vars[t][j], 1.0), filter(lambda j: od_map[j] == u, (0, 1, 2))))
                ub_rows.extend((([(ru, 1.0)] + list(map(lambda tv: (tv[0], -tv[1]), evs)) + [(wt_v, -1.0)], 0.0), (list(evs) + [(ru, -1.0), (wt_v, -1.0)], 0.0), ([(ru, 1.0)] + list(map(lambda tv: (tv[0], -tv[1]), ods)) + [(wt_v, 1.0)], 1.0), (list(ods) + [(ru, -1.0), (wt_v, 1.0)], 1.0)))
            reduce(_mux, (0, 1, 2), None)

    reduce(_add_r3, range(horizon_l + 1), None)
    if add_mod9:
        p2m9, n_m9 = (1, 2, 4, 8, 7, 5), min(horizon_l + 1, 8)
        r9_vars = tuple(map(lambda t: tuple(map(lambda j: alloc(f"r9_{t}_{j}"), range(9))), range(n_m9)))

        def _add_r9(_u: None, t: int) -> None:
            wt = widths[t]
            eq_rows.append((list(map(lambda j: (r9_vars[t][j], 1.0), range(9))), 1.0))
            n_q9 = max(1, (sum(map(lambda i: p2m9[i % 6], range(wt))) // 9).bit_length())
            q9_vs = tuple(map(lambda p: alloc(f"q9_{t}_{p}"), range(n_q9)))
            eq_rows.append((list(map(lambda i: (x_vars[t][i], float(p2m9[i % 6])), range(wt))) + list(map(lambda p: (q9_vs[p], float(-9 * (1 << p))), range(n_q9))) + list(map(lambda j: (r9_vars[t][j], float(-j)), range(1, 9))), 0.0))
            reduce(lambda _u2, u: eq_rows.append(([(r3_vars[t][u], 1.0), (r9_vars[t][u], -1.0), (r9_vars[t][u + 3], -1.0), (r9_vars[t][u + 6], -1.0)], 0.0)), (0, 1, 2), None)

        reduce(_add_r9, range(n_m9), None)
    return {**base, "var_names": tuple(names), "n_vars": len(names), "eq_rows": tuple(eq_rows), "ub_rows": tuple(ub_rows), "has_mod3_ext": True, "has_mod9_ext": add_mod9}


def verify_orbit_satisfies_mod3_polytope(poly: Dict[str, object], a_val: int, c_val: int, x0: int) -> int:
    """Certify 0 violations across all bit-adder, `v_2`, `0`-run, and `mod 3`/`mod 9` rows."""
    return _eval_row_viols(poly["eq_rows"], poly["ub_rows"], _assign_poly_orbit(poly, a_val, c_val, x0))  # type: ignore[arg-type]


def build_mod3_extended_cnf(
    a_val: int, c_val: int, bits_b: int, horizon_l: int,
    dyadic_shell: bool = False, add_v2_runs: bool = True, excise_x0: Sequence[int] = (),
) -> Dict[str, object]:
    """Adjoin exact ripple-glued `r3_{t,0..2}` parity-linked ternary residue clauses to the Tseitin CNF."""
    base = build_collatz_tseitin_cnf(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell, add_v2_runs=add_v2_runs, excise_x0=excise_x0)
    names, clauses, x_vars, widths = list(base["var_names"]), list(base["clauses"]), base["x_vars"], base["widths"]  # type: ignore[arg-type,assignment]
    alloc = lambda nm: (names.append(nm) or (len(names) - 1))  # type: ignore[func-returns-value]
    r3_vars = tuple(map(lambda t: tuple(map(lambda j: alloc(f"r3_{t}_{j}"), (0, 1, 2))), range(horizon_l + 1)))
    ev_map, od_map = _mod3_transition_maps(a_val, c_val)

    def _add_r3_cnf(_u: None, t: int) -> None:
        r0, r1, r2 = r3_vars[t]
        clauses.extend(((r0 + 1, r1 + 1, r2 + 1), (-(r0 + 1), -(r1 + 1)), (-(r0 + 1), -(r2 + 1)), (-(r1 + 1), -(r2 + 1))))

        def _rip(prev_st: Tuple[Tuple[Optional[int], int], ...], i: int) -> Tuple[Tuple[Optional[int], int], ...]:
            cur_st, wb, xv = tuple(map(lambda j: (alloc(f"m3_{t}_{i}_{j}"), 0), (0, 1, 2))), (1 if (i & 1) == 0 else 2), x_vars[t][i]
            reduce(lambda _u2, j: _cnf_truth_encode(clauses, ((cur_st[j][0], 0), (xv, 0), prev_st[j], prev_st[(j - wb) % 3]), lambda tv: tv[0] == (tv[3] if tv[1] == 1 else tv[2])), (0, 1, 2), None)
            return cur_st

        end_st = reduce(_rip, range(widths[t]), ((None, 1), (None, 0), (None, 0)))
        reduce(lambda _u2, j: _cnf_truth_encode(clauses, ((r3_vars[t][j], 0), end_st[j]), lambda tv: tv[0] == tv[1]), (0, 1, 2), None)
        if t < horizon_l:
            wv = x_vars[t][0]
            reduce(lambda _u2, j: (clauses.append((wv + 1, -(r3_vars[t][j] + 1), r3_vars[t + 1][ev_map[j]] + 1)), clauses.append((-(wv + 1), -(r3_vars[t][j] + 1), r3_vars[t + 1][od_map[j]] + 1))) and None, (0, 1, 2), None)

    reduce(_add_r3_cnf, range(horizon_l + 1), None)
    dedup = tuple(sorted(frozenset(clauses), key=lambda cl: (len(cl), cl)))
    return {**base, "var_names": tuple(names), "n_vars": len(names), "clauses": dedup, "n_clauses": len(dedup), "has_mod3_ext": True}


def compare_milp_and_dpll_ablation(
    a_val: int, c_val: int, bits_b: int, horizon_l: int,
    dyadic_shell: bool = False, excise_x0: Sequence[int] = (), cg_rounds: int = 4, milp_time_limit: float = 3.0,
    run_dpll: bool = True,
) -> Dict[str, object]:
    """Compare `base` -> `+v2_runs` -> `+mod3_ext` -> `+mod3_mod9` on LP/MILP and DPLL/backdoor."""
    neg_exc = 1 in excise_x0
    lp_base = run_cg_and_split_cut_closure(build_strengthened_bit_polytope(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell, add_v2_runs=False, add_zero_runs=False), a_val, c_val, bits_b, horizon_l, max_rounds=cg_rounds, milp_time_limit=milp_time_limit)
    lp_v2 = run_cg_and_split_cut_closure(build_strengthened_bit_polytope(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell, add_v2_runs=True, add_zero_runs=True, neg1_excised=neg_exc), a_val, c_val, bits_b, horizon_l, max_rounds=cg_rounds, milp_time_limit=milp_time_limit)
    lp_m3 = run_cg_and_split_cut_closure(build_mod3_extended_polytope(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell, add_v2_runs=True, add_zero_runs=True, add_mod9=False, neg1_excised=neg_exc), a_val, c_val, bits_b, horizon_l, max_rounds=cg_rounds, milp_time_limit=milp_time_limit)
    lp_m9 = run_cg_and_split_cut_closure(build_mod3_extended_polytope(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell, add_v2_runs=True, add_zero_runs=True, add_mod9=True, neg1_excised=neg_exc), a_val, c_val, bits_b, horizon_l, max_rounds=cg_rounds, milp_time_limit=milp_time_limit)
    d_blk: Dict[str, object] = {}
    if run_dpll and horizon_l <= 18:
        d_blk = {
            "base": measure_dpll_tree_and_strong_backdoor(build_collatz_tseitin_cnf(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell, add_v2_runs=False, excise_x0=excise_x0), max_nodes=256, max_backdoor_b=7),
            "v2_runs": measure_dpll_tree_and_strong_backdoor(build_collatz_tseitin_cnf(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell, add_v2_runs=True, excise_x0=excise_x0), max_nodes=256, max_backdoor_b=7),
            "mod3_ext": measure_dpll_tree_and_strong_backdoor(build_mod3_extended_cnf(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell, add_v2_runs=True, excise_x0=excise_x0), max_nodes=256, max_backdoor_b=7),
        }
    return {"a_val": a_val, "c_val": c_val, "bits_b": bits_b, "horizon_l": horizon_l, "dyadic_shell": dyadic_shell, "lp_milp": {"base": lp_base, "v2_runs": lp_v2, "mod3_ext": lp_m3, "mod3_mod9": lp_m9}, "dpll_backdoor": d_blk, "exact_viols": int(lp_base["exact_viols"]) + int(lp_v2["exact_viols"]) + int(lp_m3["exact_viols"]) + int(lp_m9["exact_viols"])}  # type: ignore[arg-type]


# APAF Bioinformatics | proof_complexity_cuts_ops.py | Approved | 2026-12-22
