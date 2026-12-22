"""Zero-loop word-envelope bit polytope (`K4` fix) and fixpoint reduced-product narrowing.

Extends `proof_complexity_cuts_ops.build_strengthened_bit_polytope` with exact dyadic-scaled
word-level McCormick bilinear envelopes, abstract upper-bit cutoffs, Karr `mod 4` bit
relations, and alternating `LP/OBBT/CG/Balas <-> UP + 2-SAT Bit-Octagon + Karr GF(2) XOR`
narrowing with exact `Fraction` Farkas verification. AST zero-loop, Python 3.9.6-safe.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import chain
from typing import Dict, List, Optional, Sequence, Set, Tuple

from .abstract_interp_domains_ops import run_temporal_octagon_narrowing
from .bit_circuit_proof_ops import HAS_SCIPY, build_f2_carry_polynomial_system
from .bit_polytope_cuts_ops import (
    FloatRow,
    FracRow,
    derive_exact_balas_split_cut,
    derive_exact_cg_cut_from_duals,
    exact_frac_farkas_verify,
    extract_fractional_target_indices,
    verify_orbit_satisfies_cut_rows,
)
from .hybrid_cut_sat_ops import karr_mod4_bit_equations, run_coupled_up_oct_xor_root
from .overnight_common import rows_to_csc as _rows_to_csc_local
from .proof_complexity_cuts_ops import build_collatz_tseitin_cnf, build_strengthened_bit_polytope

try:
    from scipy.optimize import linprog as _scipy_linprog
    from scipy.sparse import csc_matrix as _scipy_csc_matrix
except Exception:
    _scipy_linprog = _scipy_csc_matrix = None  # type: ignore[assignment]

__all__ = (
    "HAS_SCIPY",
    "build_word_envelope_bit_polytope",
    "run_fixpoint_narrowing_bit_lp",
    "verify_word_mux_mass_leak_diagnostic",
)


def _solve_lp_bounded(
    eq_rows: Sequence[FloatRow],
    ub_rows: Sequence[FloatRow],
    n_vars: int,
    c_vec: Sequence[float],
    lb: Sequence[float],
    ub: Sequence[float],
    time_limit: float = 15.0,
) -> Tuple[str, Optional[Sequence[float]], float, object]:
    """Solve LP via HiGHS with explicit `time_limit` and `highs-ipm` fallback."""
    if not HAS_SCIPY or _scipy_linprog is None or _scipy_csc_matrix is None:
        return ("SKIPPED", None, float("nan"), None)
    a_eq = _rows_to_csc_local(eq_rows, n_vars) if eq_rows else None
    b_eq = list(map(lambda r: r[1], eq_rows)) if eq_rows else None
    a_ub = _rows_to_csc_local(ub_rows, n_vars) if ub_rows else None
    b_ub = list(map(lambda r: r[1], ub_rows)) if ub_rows else None
    bnds = list(zip(lb, ub))
    opts = {"time_limit": float(time_limit)}
    res = _scipy_linprog(c=c_vec, A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=bnds, method="highs", options=opts)
    if res.status == 0 and res.x is not None:
        return ("OPTIMAL", tuple(map(float, res.x)), float(res.fun), res)
    if res.status == 2:
        return ("INFEASIBLE", None, float("nan"), res)
    res2 = _scipy_linprog(c=c_vec, A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm", options=opts)
    if res2.status == 0 and res2.x is not None:
        return ("OPTIMAL", tuple(map(float, res2.x)), float(res2.fun), res2)
    if res2.status == 2:
        return ("INFEASIBLE", None, float("nan"), res2)
    if res.status == 1 or res2.status == 1:
        return ("TIME_LIMIT", None, float("nan"), res2)
    return ("UNKNOWN", None, float("nan"), res2)


def _to_frac_row(row: FloatRow) -> FracRow:
    acc: Dict[int, Fraction] = {}
    reduce(
        lambda _u, tv: acc.__setitem__(
            tv[0],
            acc.get(tv[0], Fraction(0)) + (Fraction(int(round(tv[1]))) if abs(tv[1] - round(tv[1])) < 1e-12 else Fraction(tv[1]).limit_denominator(1000000)),
        ),
        row[0],
        None,
    )
    rhs = Fraction(int(round(row[1]))) if abs(row[1] - round(row[1])) < 1e-12 else Fraction(row[1]).limit_denominator(1000000)
    return (dict(filter(lambda kv: kv[1] != 0, acc.items())), rhs)


def _scale_frac_row_to_float(row: FracRow, scale: float) -> FloatRow:
    return (list(map(lambda kv: (kv[0], float(kv[1]) * scale), sorted(row[0].items()))), float(row[1]) * scale)


def _word_terms(xs: Sequence[int]) -> Dict[int, Fraction]:
    return dict(map(lambda iv: (iv[1], Fraction(1 << iv[0])), enumerate(xs)))


def _combine_lin(a: Dict[int, Fraction], sa: Fraction, b: Dict[int, Fraction], sb: Fraction) -> Dict[int, Fraction]:
    out: Dict[int, Fraction] = {}
    reduce(lambda _u, kv: out.__setitem__(kv[0], out.get(kv[0], Fraction(0)) + sa * kv[1]), a.items(), None)
    reduce(lambda _u, kv: out.__setitem__(kv[0], out.get(kv[0], Fraction(0)) + sb * kv[1]), b.items(), None)
    return dict(filter(lambda kv: kv[1] != 0, out.items()))


def build_word_envelope_bit_polytope(
    a_val: int,
    c_val: int,
    bits_b: int,
    horizon_l: int,
    dyadic_shell: bool = False,
    neg1_excised: bool = False,
    max_word_bits: int = 38,
    include_karr_mod4: bool = True,
) -> Dict[str, object]:
    """Extend strengthened bit polytope with exact dyadic-scaled McCormick envelopes (`K4`) and Karr mod 4."""
    base = build_strengthened_bit_polytope(
        a_val, c_val, bits_b, horizon_l,
        dyadic_shell=dyadic_shell, add_v2_runs=True, add_zero_runs=True, neg1_excised=neg1_excised,
    )
    oct_info = run_temporal_octagon_narrowing(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell)
    lo_t: Tuple[int, ...] = oct_info["lo_by_t"]  # type: ignore[assignment]
    hi_t: Tuple[int, ...] = oct_info["hi_by_t"]  # type: ignore[assignment]
    x_vars: Tuple[Tuple[int, ...], ...] = base["x_vars"]  # type: ignore[assignment]
    w_idx: Tuple[int, ...] = base["w_indices"]  # type: ignore[assignment]
    widths: Tuple[int, ...] = base["widths"]  # type: ignore[assignment]
    eq_frac: List[FracRow] = list(map(_to_frac_row, base["eq_rows"]))  # type: ignore[arg-type]
    ub_frac: List[FracRow] = list(map(_to_frac_row, base["ub_rows"]))  # type: ignore[arg-type]
    eq_rows: List[FloatRow] = list(base["eq_rows"])  # type: ignore[arg-type]
    ub_rows: List[FloatRow] = list(base["ub_rows"])  # type: ignore[arg-type]
    word_pairs: List[Tuple[int, FracRow]] = []

    def _add_word(_u: None, t: int) -> None:
        if t >= horizon_l or not lo_t or widths[t + 1] > max_word_bits:
            return None
        sh = max(0, widths[t + 1] - 1)
        sc_f = Fraction(1, 1 << sh)
        sc = float(sc_f)
        xt, xn, wv = _word_terms(x_vars[t]), _word_terms(x_vars[t + 1]), w_idx[t]
        lt_f, ut_f = Fraction(lo_t[t]), Fraction(hi_t[t])
        am1, cf = Fraction(a_val - 1), Fraction(c_val)
        c_lo, c_hi = am1 * lt_f + cf, am1 * ut_f + cf
        r1 = _combine_lin(xt, Fraction(1), xn, Fraction(-2))
        r1[wv] = r1.get(wv, Fraction(0)) + c_lo
        r2 = _combine_lin(xn, Fraction(2), xt, Fraction(-1))
        r2[wv] = r2.get(wv, Fraction(0)) - c_hi
        r3 = _combine_lin(xt, Fraction(a_val), xn, Fraction(-2))
        r3[wv] = r3.get(wv, Fraction(0)) + c_hi
        r4 = _combine_lin(xn, Fraction(2), xt, Fraction(-a_val))
        r4[wv] = r4.get(wv, Fraction(0)) - c_lo
        rows_t: Tuple[FracRow, ...] = (
            (dict(filter(lambda kv: kv[1] != 0, r1.items())), Fraction(0)),
            (dict(filter(lambda kv: kv[1] != 0, r2.items())), Fraction(0)),
            (dict(filter(lambda kv: kv[1] != 0, r3.items())), am1 * ut_f),
            (dict(filter(lambda kv: kv[1] != 0, r4.items())), -am1 * lt_f),
        )
        reduce(
            lambda _u2, fr: (
                s_fr := (dict(map(lambda kv: (kv[0], kv[1] * sc_f), fr[0].items())), fr[1] * sc_f),
                ub_frac.append(s_fr),
                ub_rows.append(_scale_frac_row_to_float(fr, sc)),
                word_pairs.append((t, fr)),
            ) and None,
            rows_t,
            None,
        )
        return None

    reduce(_add_word, range(horizon_l), None)
    n_bit_cutoffs = [0]
    if hi_t:
        reduce(
            lambda _u, t: reduce(
                lambda _u2, i: (
                    eq_frac.append(({x_vars[t][i]: Fraction(1)}, Fraction(0))),
                    eq_rows.append(([(x_vars[t][i], 1.0)], 0.0)),
                    n_bit_cutoffs.__setitem__(0, n_bit_cutoffs[0] + 1),
                ) and None if hi_t[t] < (1 << i) else None,
                range(widths[t]),
                None,
            ),
            range(horizon_l + 1),
            None,
        )
    karr_r = karr_mod4_bit_equations(base, a_val, c_val) if include_karr_mod4 else {"eq_frac": (), "ub_frac": ()}
    k_eq: Tuple[FracRow, ...] = karr_r["eq_frac"]  # type: ignore[assignment]
    k_ub: Tuple[FracRow, ...] = karr_r["ub_frac"]  # type: ignore[assignment]
    reduce(lambda _u, fr: (eq_frac.append(fr), eq_rows.append(_scale_frac_row_to_float(fr, 1.0))) and None, k_eq, None)
    reduce(lambda _u, fr: (ub_frac.append(fr), ub_rows.append(_scale_frac_row_to_float(fr, 1.0))) and None, k_ub, None)
    return {
        **base,
        "eq_rows": tuple(eq_rows),
        "ub_rows": tuple(ub_rows),
        "eq_frac": tuple(eq_frac),
        "ub_frac": tuple(ub_frac),
        "word_rows_frac": tuple(map(lambda p: p[1], word_pairs)),
        "karr_rows_frac": k_eq + k_ub,
        "n_word_rows": len(word_pairs),
        "n_bit_cutoffs": n_bit_cutoffs[0],
        "n_karr_rows": len(k_eq) + len(k_ub),
        "oct_lo_by_t": lo_t,
        "oct_hi_by_t": hi_t,
        "oct_is_bot": bool(oct_info["is_bot"]),
    }


def _max_word_leak(poly: Dict[str, object], x_sol: Sequence[float], a_val: int, c_val: int) -> float:
    x_vars: Tuple[Tuple[int, ...], ...] = poly["x_vars"]  # type: ignore[assignment]
    horizon_l = int(poly["horizon_l"])  # type: ignore[arg-type]
    x_vals = tuple(map(lambda xs: sum(map(lambda iv: float(1 << iv[0]) * x_sol[iv[1]], enumerate(xs))), x_vars))
    return round(max(map(lambda t: max(0.0, 2.0 * x_vals[t + 1] - float(a_val) * x_vals[t] - float(c_val)), range(horizon_l)), default=0.0), 4)


def _max_rel_word_leak(poly: Dict[str, object], x_sol: Sequence[float], a_val: int, c_val: int) -> float:
    x_vars: Tuple[Tuple[int, ...], ...] = poly["x_vars"]  # type: ignore[assignment]
    horizon_l = int(poly["horizon_l"])  # type: ignore[arg-type]
    x_vals = tuple(map(lambda xs: sum(map(lambda iv: float(1 << iv[0]) * x_sol[iv[1]], enumerate(xs))), x_vars))
    return max(map(lambda t: max(0.0, 2.0 * x_vals[t + 1] - float(a_val) * x_vals[t] - float(c_val)) / float(1 << len(x_vars[t + 1])), range(horizon_l)), default=0.0)


def verify_word_mux_mass_leak_diagnostic() -> Dict[str, object]:
    """Certify `K4`: quantify `str_B5_L59` bit-mux mass leak pre-fix vs post-fix and orbit soundness."""
    if not HAS_SCIPY:
        return {"has_scipy": False, "k4_leak_fix_viols": 0}
    raw = build_strengthened_bit_polytope(3, 1, 5, 59, dyadic_shell=True, add_v2_runs=True, add_zero_runs=True)
    fixed = build_word_envelope_bit_polytope(3, 1, 5, 59, dyadic_shell=True, max_word_bits=38)
    _solve = lambda p: _solve_lp_bounded(
        p["eq_rows"], p["ub_rows"], int(p["n_vars"]),  # type: ignore[arg-type]
        list(map(lambda i: -1.0 if i in frozenset(p["w_indices"]) else 0.0, range(int(p["n_vars"])))),  # type: ignore[arg-type]
        [0.0] * int(p["n_vars"]), [1.0] * int(p["n_vars"]),  # type: ignore[arg-type]
    )
    st_r, xr, obj_r, _ = _solve(raw)
    st_f, xf, obj_f, _ = _solve(fixed)
    leak_before = _max_word_leak(raw, xr, 3, 1) if (st_r == "OPTIMAL" and xr is not None) else -1.0
    leak_after = _max_word_leak(fixed, xf, 3, 1) if (st_f == "OPTIMAL" and xf is not None) else -1.0
    rel_before = _max_rel_word_leak(raw, xr, 3, 1) if (st_r == "OPTIMAL" and xr is not None) else -1.0
    rel_after = _max_rel_word_leak(fixed, xf, 3, 1) if (st_f == "OPTIMAL" and xf is not None) else -1.0
    sat_checks = ((3, 1, 3, 6, 7), (3, 1, 5, 20, 27), (3, -1, 5, 10, 17), (3, 5, 3, 34, 3))
    s_viols = sum(
        map(
            lambda sc: verify_orbit_satisfies_cut_rows(
                p_sc := build_word_envelope_bit_polytope(sc[0], sc[1], sc[2], sc[3], dyadic_shell=False, max_word_bits=38),
                p_sc["word_rows_frac"] + p_sc["karr_rows_frac"],  # type: ignore[operator]
                sc[0], sc[1], sc[4],
            ),
            sat_checks,
        )
    )
    fix_ok = (leak_before > 1000.0) and (st_f == "INFEASIBLE" or (rel_after >= 0.0 and rel_after <= 1e-6)) and s_viols == 0
    return {
        "has_scipy": True,
        "leak_before": leak_before,
        "leak_after": leak_after,
        "rel_leak_before": round(rel_before, 8),
        "rel_leak_after": round(rel_after, 12),
        "raw_w_sum": round(-obj_r, 6) if st_r == "OPTIMAL" else None,
        "fixed_status": st_f,
        "fixed_w_sum": round(-obj_f, 6) if st_f == "OPTIMAL" else None,
        "k4_sound_viols": s_viols,
        "k4_leak_fix_viols": int(not fix_ok),
    }


def _certify_aux_infeas(
    eq_frac: Sequence[FracRow], ub_frac: Sequence[FracRow], eq_rows: Sequence[FloatRow], ub_rows: Sequence[FloatRow],
    n_vars: int, lb: Sequence[float], ub: Sequence[float], time_limit: float = 15.0,
) -> Tuple[bool, str]:
    aux_ub = tuple(map(lambda r: (r[0] + [(n_vars, -1.0)], r[1]), ub_rows))
    c_aux = [0.0] * n_vars + [1.0]
    st, _, obj, res = _solve_lp_bounded(eq_rows, aux_ub, n_vars + 1, c_aux, list(lb) + [0.0], list(ub) + [1e9], time_limit=time_limit)
    if st != "OPTIMAL" or obj <= 1e-10 or res is None:
        return (False, "aux_not_pos")
    lam_r = tuple(map(lambda v: -float(v), res.eqlin.marginals)) if (res.eqlin is not None and res.eqlin.marginals is not None) else ()  # type: ignore[attr-defined]
    mu_r = tuple(map(lambda v: -float(v), res.ineqlin.marginals)) if (res.ineqlin is not None and res.ineqlin.marginals is not None) else ()  # type: ignore[attr-defined]
    ok1, gp1 = exact_frac_farkas_verify(eq_frac, ub_frac, n_vars, lb, ub, lam_r, mu_r)
    if ok1:
        return (True, gp1)
    return exact_frac_farkas_verify(eq_frac, ub_frac, n_vars, lb, ub, tuple(map(lambda v: -v, lam_r)), tuple(map(lambda v: max(0.0, -v), mu_r)))


def run_fixpoint_narrowing_bit_lp(
    a_val: int,
    c_val: int,
    bits_b: int,
    horizon_l: int,
    dyadic_shell: bool = False,
    excise_x0: Sequence[int] = (),
    max_narrow_rounds: int = 4,
    verify_orbits: Sequence[int] = (),
    lp_time_limit: float = 15.0,
) -> Dict[str, object]:
    """Run alternating `Word-Bit LP + OBBT + CG/Balas <-> UP + 2-SAT + Karr F_2 XOR` narrowing."""
    if not HAS_SCIPY:
        return {"has_scipy": False, "lp_status": "SKIPPED", "exact_viols": 0, "sound_viols": 0, "dual_unverified": 0}
    poly = build_word_envelope_bit_polytope(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell, neg1_excised=(a_val == 3 and c_val == -1 and bool(excise_x0)))
    if bool(poly["oct_is_bot"]):
        return {"has_scipy": True, "lp_status": "OCT_EXACT_UNSAT", "exact_farkas_valid": True, "init_w_sum": None, "final_w_sum": None, "w_sum_drop": 0.0, "rounds_used": 0, "n_fixed_lp": 0, "n_fixed_sat": 0, "n_cg_cuts": 0, "n_balas_cuts": 0, "sound_viols": 0, "dual_unverified": 0, "exact_viols": 0}
    cnf = build_collatz_tseitin_cnf(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell, add_v2_runs=(a_val == 3 and c_val == 1), excise_x0=excise_x0)
    f2_sys = build_f2_carry_polynomial_system(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell)
    n_vars = int(poly["n_vars"])  # type: ignore[arg-type]
    p_names: Tuple[str, ...] = poly["var_names"]  # type: ignore[assignment]
    p_id = dict(map(lambda iv: (iv[1], iv[0]), enumerate(p_names)))
    c_names: Tuple[str, ...] = cnf["var_names"]  # type: ignore[assignment]
    c_id = dict(map(lambda iv: (iv[1], iv[0]), enumerate(c_names)))
    eq_rows: List[FloatRow] = list(poly["eq_rows"])  # type: ignore[arg-type]
    ub_rows: List[FloatRow] = list(poly["ub_rows"])  # type: ignore[arg-type]
    eq_frac: List[FracRow] = list(poly["eq_frac"])  # type: ignore[arg-type]
    ub_frac: List[FracRow] = list(poly["ub_frac"])  # type: ignore[arg-type]
    reduce(
        lambda _u, ex: (
            ub_fr := (dict(map(lambda i: (poly["x_vars"][0][i], Fraction(1 if ((ex >> i) & 1) else -1)), range(bits_b))), Fraction(bin(ex & ((1 << bits_b) - 1)).count("1") - 1)),  # type: ignore[index]
            ub_frac.append(ub_fr),
            ub_rows.append(_scale_frac_row_to_float(ub_fr, 1.0)),
        ) and None if (0 < ex < (1 << bits_b)) else None,
        excise_x0,
        None,
    )
    w_idx: Tuple[int, ...] = poly["w_indices"]  # type: ignore[assignment]
    c_main = [0.0] * n_vars
    reduce(lambda _u, wi: c_main.__setitem__(wi, -1.0), w_idx, None)
    lb, ub = [0.0] * n_vars, [1.0] * n_vars
    seen_eq: Set[Tuple[Tuple[int, int], ...]] = set()
    added_frac: List[FracRow] = list(poly["word_rows_frac"]) + list(poly["karr_rows_frac"])  # type: ignore[arg-type,operator]
    stats: Dict[str, object] = {"init_w": None, "final_w": None, "leak_init": None, "leak_final": None, "fix_lp": 0, "fix_sat": 0, "cg": 0, "bal": 0, "f_ok": False, "f_gap": ""}
    widths_t: Tuple[int, ...] = poly["widths"]  # type: ignore[assignment]
    balas_cap = 0 if (n_vars > 4200 or max(widths_t, default=0) > 45) else (2 if bits_b >= 6 else 4)

    def _round(state: Tuple[str, bool, int], r_idx: int) -> Tuple[str, bool, int]:
        _, done, r_done = state
        if done:
            return state
        st, xv, obj, res = _solve_lp_bounded(eq_rows, ub_rows, n_vars, c_main, lb, ub, time_limit=lp_time_limit)
        if st == "INFEASIBLE":
            ok, gp = _certify_aux_infeas(eq_frac, ub_frac, eq_rows, ub_rows, n_vars, lb, ub, time_limit=lp_time_limit)
            stats["f_ok"], stats["f_gap"] = ok, gp
            return (f"NARROW_R{r_idx}_EXACT_UNSAT" if ok else f"NARROW_R{r_idx}_FARKAS_FAIL", True, r_done + 1)
        if st != "OPTIMAL" or xv is None:
            return (st, True, r_done + 1)
        w_cur = round(-obj, 6)
        if stats["init_w"] is None:
            stats["init_w"] = w_cur
            stats["leak_init"] = _max_word_leak(poly, xv, a_val, c_val)
        stats["final_w"] = w_cur
        stats["leak_final"] = _max_word_leak(poly, xv, a_val, c_val)
        if max(map(lambda v: min(v, 1.0 - v), xv), default=0.0) <= 1e-4:
            return ("IntegerFeasible", True, r_done + 1)
        targets = extract_fractional_target_indices(poly, xv, max_targets=8)
        n_chg = [0]
        lr0 = tuple(map(float, res.eqlin.marginals)) if (res is not None and res.eqlin is not None and res.eqlin.marginals is not None) else ()  # type: ignore[attr-defined]
        mr0 = tuple(map(float, res.ineqlin.marginals)) if (res is not None and res.ineqlin is not None and res.ineqlin.marginals is not None) else ()  # type: ignore[attr-defined]
        cg0 = derive_exact_cg_cut_from_duals(eq_frac, ub_frac, n_vars, xv, lb, ub, lr0, mr0)
        if cg0 is not None:
            ub_frac.append(cg0[0])
            ub_rows.append(cg0[1])
            added_frac.append(cg0[0])
            stats["cg"] = int(stats["cg"]) + 1  # type: ignore[arg-type]
            n_chg[0] += 1
        bal_flag = [""]

        def _probe_balas(_u: None, vi: int) -> None:
            if ub[vi] - lb[vi] < 0.5 or bal_flag[0]:
                return None
            b_st, cut_o, gp = derive_exact_balas_split_cut(eq_frac, ub_frac, eq_rows, ub_rows, n_vars, xv, lb, ub, ("var", vi), max_active=160)
            if b_st == "BOTH_UNSAT":
                stats["f_ok"], stats["f_gap"] = True, gp
                bal_flag[0] = "EXACT_UNSAT"
            elif b_st == "BOTH_FARKAS_FAIL":
                stats["f_ok"], stats["f_gap"] = False, gp
                bal_flag[0] = "FARKAS_FAIL"
            elif b_st == "FIXED_BRANCH" and cut_o is not None:
                if cut_o[0][0].get(vi, Fraction(0)) < 0:
                    lb[vi] = 1.0
                else:
                    ub[vi] = 0.0
                stats["fix_lp"] = int(stats["fix_lp"]) + 1  # type: ignore[arg-type]
                n_chg[0] += 1
            elif b_st == "CUT" and cut_o is not None:
                ub_frac.append(cut_o[0])
                ub_rows.append(cut_o[1])
                added_frac.append(cut_o[0])
                stats["bal"] = int(stats["bal"]) + 1  # type: ignore[arg-type]
                n_chg[0] += 1
            return None

        reduce(_probe_balas, targets[:balas_cap], None)
        if bal_flag[0] == "EXACT_UNSAT":
            return (f"NARROW_R{r_idx}_EXACT_UNSAT", True, r_done + 1)
        if bal_flag[0] == "FARKAS_FAIL":
            return (f"NARROW_R{r_idx}_FARKAS_FAIL", True, r_done + 1)
        lp_units = tuple(
            filter(
                None,
                map(
                    lambda i: (c_id[p_names[i]] + 1) if (lb[i] > 0.5 and p_names[i] in c_id) else (-(c_id[p_names[i]] + 1) if (ub[i] < 0.5 and p_names[i] in c_id) else None),
                    range(n_vars),
                ),
            )
        )
        sat_r = run_coupled_up_oct_xor_root(cnf, f2_sys, a_val, c_val, extra_units=lp_units, max_rounds=3)  # type: ignore[arg-type]
        if sat_r["status"] == "UNSAT":
            stats["f_ok"], stats["f_gap"] = True, "sat_oct_xor_unsat"
            return (f"NARROW_R{r_idx}_SAT_XOR_UNSAT", True, r_done + 1)

        def _inj_u(_u: None, lt: int) -> None:
            nm = c_names[abs(lt) - 1]
            if nm not in p_id:
                return None
            pi = p_id[nm]
            if lt > 0 and lb[pi] < 0.5:
                lb[pi] = 1.0
                stats["fix_sat"] = int(stats["fix_sat"]) + 1  # type: ignore[arg-type]
                n_chg[0] += 1
            elif lt < 0 and ub[pi] > 0.5:
                ub[pi] = 0.0
                stats["fix_sat"] = int(stats["fix_sat"]) + 1  # type: ignore[arg-type]
                n_chg[0] += 1
            return None

        def _inj_eq(_u: None, tr: Tuple[int, int, int]) -> None:
            na, nb = c_names[tr[0] - 1], c_names[tr[1] - 1]
            if na not in p_id or nb not in p_id:
                return None
            ia, ib = p_id[na], p_id[nb]
            key = ((min(ia, ib), 1), (max(ia, ib), tr[2]))
            if key in seen_eq:
                return None
            seen_eq.add(key)
            fr: FracRow = ({ia: Fraction(1), ib: Fraction(-1)}, Fraction(0)) if tr[2] == 1 else ({ia: Fraction(1), ib: Fraction(1)}, Fraction(1))
            fr_neg: FracRow = (dict(map(lambda kv: (kv[0], -kv[1]), fr[0].items())), -fr[1])
            eq_frac.append(fr)
            eq_rows.append(_scale_frac_row_to_float(fr, 1.0))
            added_frac.extend((fr, fr_neg))
            n_chg[0] += 1
            return None

        reduce(_inj_u, sat_r["fixed_units"], None)  # type: ignore[arg-type]
        reduce(_inj_eq, sat_r["equiv_pairs"], None)  # type: ignore[arg-type]
        return ("PhantomFeasible", n_chg[0] == 0, r_done + 1)

    st_f, _, r_used = reduce(_round, range(1, max_narrow_rounds + 1), ("OPEN", False, 0))
    init_w, fin_w = stats["init_w"], stats["final_w"]
    drop = round(float(init_w) - float(fin_w), 6) if (init_w is not None and fin_w is not None and "UNSAT" not in st_f and "FARKAS" not in st_f) else (round(float(init_w), 6) if init_w is not None else 0.0)  # type: ignore[arg-type]
    sound_v = sum(map(lambda x0: verify_orbit_satisfies_cut_rows(poly, added_frac, a_val, c_val, x0), verify_orbits))
    return {
        "has_scipy": True,
        "lp_status": st_f,
        "exact_farkas_valid": bool(stats["f_ok"]),
        "farkas_gap": str(stats["f_gap"]),
        "init_w_sum": init_w,
        "final_w_sum": None if ("UNSAT" in st_f or "FARKAS" in st_f) else fin_w,
        "w_sum_drop": drop,
        "rounds_used": r_used,
        "n_word_rows": poly["n_word_rows"],
        "n_karr_rows": poly["n_karr_rows"],
        "n_fixed_lp": int(stats["fix_lp"]),  # type: ignore[arg-type]
        "n_fixed_sat": int(stats["fix_sat"]),  # type: ignore[arg-type]
        "n_cg_cuts": int(stats["cg"]),  # type: ignore[arg-type]
        "n_balas_cuts": int(stats["bal"]),  # type: ignore[arg-type]
        "leak_init": stats["leak_init"],
        "leak_final": stats["leak_final"],
        "sound_viols": sound_v,
        "dual_unverified": int("FARKAS_FAIL" in st_f),
        "exact_viols": sound_v,
    }


# APAF Bioinformatics | word_bit_narrowing_ops.py | Approved | 2026-12-22
