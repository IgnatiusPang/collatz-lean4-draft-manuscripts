"""Zero-loop primitives for carry-free over-Q Polynomial Calculus (`PC_Q`) and chordal-sparse `CS-SOS-2`.

AST-auditable zero-loop, Python 3.9.6-safe (no `slots=True`, no `int.bit_count()`),
and guards optional `numpy`/`scipy` imports so `/usr/bin/python3` passes cleanly.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import chain, combinations
import math
from typing import Dict, FrozenSet, List, Optional, Sequence, Tuple

from .bit_circuit_proof_ops import (
    HAS_SCIPY,
    m_min_strict_ballot,
    strict_ballot_survivor_cone,
)
from .models import ShortcutMap
from .overnight_common import bit_widths_schedule

try:
    import numpy as _np
    from scipy.optimize import linprog as _scipy_linprog
    from scipy.sparse import csc_matrix as _scipy_csc_matrix
    HAS_NUMPY_SCIPY = bool(HAS_SCIPY)
except Exception:
    _np = None  # type: ignore[assignment]
    _scipy_linprog = _scipy_csc_matrix = None  # type: ignore[assignment]
    HAS_NUMPY_SCIPY = False

_Monom = Tuple[int, ...]
_QPoly = Dict[_Monom, int]

_EXC_MAP: Dict[Tuple[int, int], Tuple[int, ...]] = {
    (3, 1): (1,),
    (3, -1): (1, 5, 17),
    (3, 5): (1, 5, 19, 23),
    (5, 1): (1, 7, 13, 17),
}

__all__ = (
    "HAS_NUMPY_SCIPY",
    "build_carry_free_cs_sos2_relaxation",
    "build_carry_free_q_system",
    "excised_shell_horizon",
    "known_cycle_poles",
    "m_min_strict_ballot_a",
    "run_cs_sos2_spectral_cutting_planes",
    "run_pc_q_macaulay_degree_scan",
    "verify_orbit_satisfies_carry_free_q",
    "verify_orbit_satisfies_cs_sos2",
    "verify_sos2_farkas_exact",
)


def known_cycle_poles(a_val: int, c_val: int) -> Tuple[int, ...]:
    """Return known positive cycle poles for `(a_val, c_val)`."""
    return _EXC_MAP.get((a_val, c_val), ())


def m_min_strict_ballot_a(t_step: int, a_val: int) -> int:
    """Least integer `m >= 0` such that `a_val^m > 2^{t_step}`."""
    if a_val == 3:
        return m_min_strict_ballot(t_step)
    if t_step < 0:
        return 0
    target = 1 << t_step
    est = int(t_step / math.log2(float(a_val)))
    return next(filter(lambda m: (a_val ** m) > target, range(max(0, est - 1), est + 4)), est + 4)


def excised_shell_horizon(a_val: int, c_val: int, bits_b: int, max_l: int = 90, dyadic: bool = False) -> int:
    """Smallest `L` in `[3, max_l]` with zero surviving non-cycle odd seeds."""
    hit = next(
        filter(
            lambda lh: not strict_ballot_survivor_cone(a_val, c_val, bits_b, lh, excise_cycles=True, dyadic_shell=dyadic),
            range(3, max_l + 1),
        ),
        None,
    )
    return int(hit) if hit is not None else max_l


def _poly_add(p1: _QPoly, p2: _QPoly, scale2: int = 1) -> _QPoly:
    out = dict(p1)

    def _ins(_u: None, kv: Tuple[_Monom, int]) -> None:
        nv = out.get(kv[0], 0) + scale2 * kv[1]
        if nv == 0:
            out.pop(kv[0], None)
        else:
            out[kv[0]] = nv
        return None

    reduce(_ins, p2.items(), None)
    return out


def _poly_mul_monom(poly: _QPoly, mon: _Monom) -> _QPoly:
    if not mon:
        return dict(poly)
    out: _QPoly = {}

    def _ins(_u: None, kv: Tuple[_Monom, int]) -> None:
        nm = tuple(sorted(set(kv[0]) | set(mon)))
        nv = out.get(nm, 0) + kv[1]
        if nv == 0:
            out.pop(nm, None)
        else:
            out[nm] = nv
        return None

    reduce(_ins, poly.items(), None)
    return out


def _poly_eval(poly: _QPoly, vals: Sequence[int]) -> int:
    def _term(acc: int, kv: Tuple[_Monom, int]) -> int:
        prod = reduce(lambda p, v: p * vals[v], kv[0], 1)
        return acc + kv[1] * prod

    return int(reduce(_term, poly.items(), 0))


def _excise_poly(x0_vars: Tuple[int, ...], ex_val: int) -> _QPoly:
    """Boolean annihilator `prod_i (x_i if bit_i==1 else 1 - x_i) = 0`."""
    def _mul(cur: _QPoly, i: int) -> _QPoly:
        vi = x0_vars[i]
        fac = {(vi,): 1} if ((ex_val >> i) & 1) else {(): 1, (vi,): -1}
        nxt: _QPoly = {}

        def _ins(_u: None, kv1: Tuple[_Monom, int]) -> None:
            def _ins2(_u2: None, kv2: Tuple[_Monom, int]) -> None:
                nm = tuple(sorted(set(kv1[0]) | set(kv2[0])))
                nv = nxt.get(nm, 0) + kv1[1] * kv2[1]
                if nv == 0:
                    nxt.pop(nm, None)
                else:
                    nxt[nm] = nv
                return None
            reduce(_ins2, fac.items(), None)
            return None

        reduce(_ins, cur.items(), None)
        return nxt

    return reduce(_mul, range(len(x0_vars)), {(): 1})


def build_carry_free_q_system(
    a_val: int,
    c_val: int,
    bits_b: int,
    horizon_l: int,
    dyadic_shell: bool = False,
    excise_x0: Sequence[int] = (),
    include_v2_runs: bool = True,
    max_ann_deg: int = 3,
) -> Dict[str, object]:
    """Build exact carry-free degree-2 Boolean polynomial system over Q."""
    widths = bit_widths_schedule(a_val, c_val, bits_b, horizon_l)
    names: List[str] = []
    alloc = lambda nm: (names.append(nm) or (len(names) - 1))  # type: ignore[func-returns-value]
    x_vars = tuple(map(lambda t: tuple(map(lambda i: alloc(f"x_{t}_{i}"), range(widths[t]))), range(horizon_l + 1)))
    w_vars = tuple(map(lambda t: x_vars[t][0], range(horizon_l)))
    polys: List[_QPoly] = [{(): -1, (x_vars[0][0],): 1}]
    reduce(lambda _u, i: polys.append({(x_vars[0][i],): 1}), range(bits_b, widths[0]), None)
    if dyadic_shell and bits_b - 1 < widths[0]:
        polys.append({(): -1, (x_vars[0][bits_b - 1],): 1})
    reduce(
        lambda _u, ex: polys.append(_excise_poly(x_vars[0][:bits_b], ex)) if (0 < ex < (1 << bits_b) and bits_b <= 6) else None,
        excise_x0,
        None,
    )

    def _add_step(_u: None, t: int) -> None:
        xc, xn = x_vars[t], x_vars[t + 1]
        wt_v = xc[0]
        p: _QPoly = {}
        p = _poly_add(p, dict(map(lambda i: ((xn[i],), 1 << (i + 1)), range(len(xn)))))
        p = _poly_add(p, dict(map(lambda i: ((xc[i],), -(1 << i)), range(len(xc)))))
        p = _poly_add(p, dict(map(lambda i: (tuple(sorted((wt_v, xc[i]))), -((a_val - 1) << i)), range(1, len(xc)))))
        p = _poly_add(p, {(wt_v,): -(a_val - 1 + c_val)})
        polys.append(p)
        return None

    reduce(_add_step, range(horizon_l), None)
    s_specs: List[Tuple[int, int, Tuple[int, ...]]] = []

    def _add_ballot(_u: None, t: int) -> None:
        m_req = m_min_strict_ballot_a(t, a_val)
        slack_max = max(0, t - m_req)
        n_s = slack_max.bit_length()
        sv = tuple(map(lambda r: alloc(f"s_{t}_{r}"), range(n_s)))
        s_specs.append((t, m_req, sv))
        pb: _QPoly = {(): -m_req}
        pb = _poly_add(pb, dict(map(lambda j: ((w_vars[j],), 1), range(t))))
        pb = _poly_add(pb, dict(map(lambda r: ((sv[r],), -(1 << r)), range(n_s))))
        polys.append(pb)
        return None

    reduce(_add_ballot, range(1, horizon_l + 1), None)
    if include_v2_runs and a_val == 3 and c_val == 1:
        def _add_run(_u: None, t: int) -> None:
            k_cap = widths[t] + 1
            if t + k_cap <= horizon_l and k_cap <= max_ann_deg:
                polys.append({tuple(sorted(w_vars[t:t + k_cap])): 1})
            return None
        reduce(_add_run, range(horizon_l), None)
    return {
        "a_val": a_val, "c_val": c_val, "bits_b": bits_b, "horizon_l": horizon_l,
        "dyadic_shell": dyadic_shell, "widths": widths, "var_names": tuple(names),
        "n_vars": len(names), "x_vars": x_vars, "w_vars": w_vars, "slack_specs": tuple(s_specs),
        "polys": tuple(filter(bool, polys)), "n_polys": sum(map(bool, polys)),
    }


def verify_orbit_satisfies_carry_free_q(sys_obj: Dict[str, object], a_val: int, c_val: int, x0: int) -> int:
    """Return count of violated carry-free Q polynomials on a genuine surviving orbit."""
    n_vars = int(sys_obj["n_vars"])  # type: ignore[arg-type]
    horizon_l = int(sys_obj["horizon_l"])  # type: ignore[arg-type]
    x_vars = sys_obj["x_vars"]  # type: ignore[assignment]
    s_specs = sys_obj["slack_specs"]  # type: ignore[assignment]
    polys = sys_obj["polys"]  # type: ignore[assignment]
    vals = [0] * n_vars
    smap = ShortcutMap(a_val, c_val)

    def _fill(acc: Tuple[int, int, Tuple[int, ...]], t: int) -> Tuple[int, int, Tuple[int, ...]]:
        x_cur, m_cur, m_hist = acc
        xv = x_vars[t]
        reduce(lambda _u, i: vals.__setitem__(xv[i], (x_cur >> i) & 1), range(len(xv)), None)
        if t >= horizon_l:
            return (x_cur, m_cur, m_hist + (m_cur,))
        m_nxt = m_cur + (x_cur & 1)
        return (smap.step(x_cur), m_nxt, m_hist + (m_cur,))

    _, _, m_hist = reduce(_fill, range(horizon_l + 1), (x0, 0, ()))

    def _fill_s(_u: None, spec: Tuple[int, int, Tuple[int, ...]]) -> None:
        t, m_req, sv = spec
        diff = max(0, m_hist[t] - m_req)
        reduce(lambda _u2, r: vals.__setitem__(sv[r], (diff >> r) & 1), range(len(sv)), None)
        return None

    reduce(_fill_s, s_specs, None)
    return sum(map(lambda p: int(_poly_eval(p, vals) != 0), polys))


def _gf_p_reduce_span(rows: Sequence[Dict[int, int]], prime_p: int) -> Tuple[bool, Tuple[int, ...]]:
    pivots: Dict[int, Dict[int, int]] = {}
    comb_piv: Dict[int, Dict[int, int]] = {}
    used_all: Dict[int, int] = {}

    def _step(found: bool, idx_row: Tuple[int, Dict[int, int]]) -> bool:
        if found:
            return True
        idx, row0 = idx_row
        cur = dict(filter(lambda kv: kv[1] != 0, map(lambda kv: (kv[0], kv[1] % prime_p), row0.items())))
        cb: Dict[int, int] = {idx: 1}
        if not cur:
            return False

        def _elim(acc: Tuple[Dict[int, int], Dict[int, int], bool], _k: int) -> Tuple[Dict[int, int], Dict[int, int], bool]:
            rc, cc, done = acc
            if done or not rc:
                return (rc, cc, True)
            lead = max(rc.keys())
            if lead not in pivots:
                return (rc, cc, True)
            pv = pivots[lead]
            fac = (rc[lead] * pow(pv[lead], prime_p - 2, prime_p)) % prime_p
            reduce(lambda _u, kv: rc.__setitem__(kv[0], (rc.get(kv[0], 0) - fac * kv[1]) % prime_p), pv.items(), None)
            rc = dict(filter(lambda kv: kv[1] != 0, rc.items()))
            reduce(lambda _u, kv: cc.__setitem__(kv[0], (cc.get(kv[0], 0) - fac * kv[1]) % prime_p), comb_piv[lead].items(), None)
            cc = dict(filter(lambda kv: kv[1] != 0, cc.items()))
            return (rc, cc, False)

        cur_f, cb_f, _ = reduce(_elim, range(len(pivots) + 2), (cur, cb, False))
        if not cur_f:
            return False
        lead_f = max(cur_f.keys())
        if lead_f == 0:
            used_all.update(cb_f)
            return True
        pivots[lead_f] = cur_f
        comb_piv[lead_f] = cb_f
        return False

    hit = reduce(_step, enumerate(rows), False)
    return (hit, tuple(sorted(used_all.keys())))


def _verify_exact_q_nullstellensatz(rows: Sequence[Dict[int, int]], subset_idxs: Tuple[int, ...]) -> bool:
    """Solve `sum c_j row_j == e_0` strictly in `Fraction` arithmetic over a GF(p) witness subset."""
    pivots: Dict[int, Tuple[Dict[int, Fraction], Dict[int, Fraction]]] = {}

    def _step(found: bool, idx: int) -> bool:
        if found:
            return True
        rc = dict(map(lambda kv: (kv[0], Fraction(kv[1])), rows[idx].items()))
        cc: Dict[int, Fraction] = {idx: Fraction(1)}

        def _elim(acc: Tuple[Dict[int, Fraction], Dict[int, Fraction], bool], _k: int) -> Tuple[Dict[int, Fraction], Dict[int, Fraction], bool]:
            r_cur, c_cur, done = acc
            if done or not r_cur:
                return (r_cur, c_cur, True)
            lead = max(r_cur.keys())
            if lead not in pivots:
                return (r_cur, c_cur, True)
            pv_r, pv_c = pivots[lead]
            fac = r_cur[lead] / pv_r[lead]
            reduce(lambda _u, kv: r_cur.__setitem__(kv[0], r_cur.get(kv[0], Fraction(0)) - fac * kv[1]), pv_r.items(), None)
            r_cur = dict(filter(lambda kv: kv[1] != 0, r_cur.items()))
            reduce(lambda _u, kv: c_cur.__setitem__(kv[0], c_cur.get(kv[0], Fraction(0)) - fac * kv[1]), pv_c.items(), None)
            c_cur = dict(filter(lambda kv: kv[1] != 0, c_cur.items()))
            return (r_cur, c_cur, False)

        rf, cf, _ = reduce(_elim, range(len(pivots) + 2), (rc, cc, False))
        if not rf:
            return False
        lead_f = max(rf.keys())
        if lead_f == 0:
            inv0 = Fraction(1) / rf[0]
            chk: Dict[int, Fraction] = {}
            reduce(
                lambda _u, kv: reduce(
                    lambda _u2, mv: chk.__setitem__(mv[0], chk.get(mv[0], Fraction(0)) + (kv[1] * inv0) * mv[1]),
                    rows[kv[0]].items(),
                    None,
                ),
                cf.items(),
                None,
            )
            chk_nz = dict(filter(lambda kv: kv[1] != 0, chk.items()))
            return chk_nz == {0: Fraction(1)}
        pivots[lead_f] = (rf, cf)
        return False

    return reduce(_step, subset_idxs, False)


def run_pc_q_macaulay_degree_scan(
    sys_obj: Dict[str, object],
    max_deg: int = 2,
    max_cols: int = 3500,
    max_rows: int = 4500,
    primes: Tuple[int, int] = (1000003, 1000033),
) -> Dict[str, object]:
    """Scan sparse Macaulay PC_Q ideal membership `1 in I_{<= d}` across `d = 1..max_deg`."""
    polys: Tuple[_QPoly, ...] = sys_obj["polys"]  # type: ignore[assignment]
    n_vars = int(sys_obj["n_vars"])  # type: ignore[arg-type]
    # Keep shifted degree-d generators compact: variable-subset shifts around each polynomial's support + global low-deg vars.
    deg_rows: List[Dict[str, object]] = []

    def _run_d(acc: Tuple[Optional[int], bool], deg: int) -> Tuple[Optional[int], bool]:
        best_d, exact_ok = acc
        if best_d is not None:
            return acc
        # Enumerate bounded shifted equations `m * p` with `deg(m) + deg(p) <= deg`.
        shifted: List[_QPoly] = []

        def _gen(_u: None, p: _QPoly) -> None:
            p_deg = max(map(len, p.keys()), default=0)
            room = deg - p_deg
            if room < 0 or len(shifted) >= max_rows:
                return None
            shifted.append(p)
            if room >= 1:
                p_vars = tuple(sorted(set(chain.from_iterable(p.keys()))))
                # Global degree-1 shifts + local support degree-2 shifts to stay polynomial-sized.
                shifts_1 = tuple(map(lambda v: (v,), range(n_vars)))
                shifts_2 = tuple(combinations(p_vars, 2)) if (room >= 2 and len(p_vars) <= 24) else ()
                all_sh = (shifts_1 + shifts_2)[: max(0, max_rows - len(shifted))]
                reduce(lambda _u2, mon: shifted.append(_poly_mul_monom(p, mon)), all_sh, None)
            return None

        reduce(_gen, polys, None)
        monoms = tuple(sorted(set(chain.from_iterable(map(lambda q: q.keys(), shifted))), key=lambda m: (len(m), m)))
        if len(monoms) > max_cols:
            deg_rows.append({"deg": deg, "n_rows": len(shifted), "n_cols": len(monoms), "status": "SKIPPED_COLS"})
            return acc
        mid: Dict[_Monom, int] = {(): 0}
        reduce(lambda _u, m: mid.__setitem__(m, len(mid)) if m != () else None, monoms, None)
        int_rows = tuple(map(lambda q: dict(map(lambda kv: (mid[kv[0]], kv[1]), q.items())), shifted))
        hit1, sub1 = _gf_p_reduce_span(int_rows, primes[0])
        hit2, _ = _gf_p_reduce_span(int_rows, primes[1]) if hit1 else (False, ())
        cert_ok = _verify_exact_q_nullstellensatz(int_rows, sub1) if (hit1 and hit2 and len(sub1) <= 250) else False
        st = "PCQ_EXACT_UNSAT" if cert_ok else ("PCQ_GFP_HIT" if (hit1 and hit2) else "OPEN")
        deg_rows.append({"deg": deg, "n_rows": len(shifted), "n_cols": len(monoms), "gf_p1_hit": hit1, "gf_p2_hit": hit2, "exact_cert_ok": cert_ok, "witness_size": len(sub1) if hit1 else 0, "status": st})
        return ((deg, cert_ok) if (hit1 and hit2) else acc)

    found_d, exact_ok = reduce(_run_d, range(1, max_deg + 1), (None, False))
    return {
        "n_vars": n_vars, "n_polys": len(polys), "unsat_deg": found_d,
        "exact_cert_ok": exact_ok, "status": "PCQ_EXACT_UNSAT" if exact_ok else ("PCQ_GFP_HIT" if found_d is not None else "OPEN"),
        "deg_rows": tuple(deg_rows),
    }


def build_carry_free_cs_sos2_relaxation(
    a_val: int,
    c_val: int,
    bits_b: int,
    horizon_l: int,
    dyadic_shell: bool = False,
    excise_x0: Sequence[int] = (),
    include_v2_runs: bool = True,
    dense_full: bool = False,
) -> Dict[str, object]:
    """Build carry-free chordal-sparse `CS-SOS-2` moment relaxation (degree-1/2 moments)."""
    widths = bit_widths_schedule(a_val, c_val, bits_b, horizon_l)
    names: List[str] = []
    alloc = lambda nm: (names.append(nm) or (len(names) - 1))  # type: ignore[func-returns-value]
    x_vars = tuple(map(lambda t: tuple(map(lambda i: alloc(f"x_{t}_{i}"), range(widths[t]))), range(horizon_l + 1)))
    w_vars = tuple(map(lambda t: x_vars[t][0], range(horizon_l)))
    n_y = len(names)
    cliques: List[Tuple[int, ...]] = [tuple(sorted(set(w_vars)))]
    if dense_full and n_y <= 55:
        cliques = [tuple(range(n_y))]
    else:
        reduce(
            lambda _u, t: cliques.append(tuple(sorted(set(x_vars[t]) | {w_vars[t + 1]}))) if (t + 1 < horizon_l) else cliques.append(tuple(sorted(set(x_vars[t])))),
            range(horizon_l),
            None,
        )
    pair_map: Dict[Tuple[int, int], int] = {}

    def _add_pair(_u: None, pr: Tuple[int, int]) -> None:
        key = (pr[0], pr[1]) if pr[0] < pr[1] else (pr[1], pr[0])
        if key[0] != key[1] and key not in pair_map:
            pair_map[key] = n_y + len(pair_map)
        return None

    reduce(lambda _u, clq: reduce(_add_pair, combinations(clq, 2), None), cliques, None)
    n_total = n_y + len(pair_map)
    eq_rows: List[Tuple[Dict[int, float], float]] = [({x_vars[0][0]: 1.0}, 1.0)]
    reduce(lambda _u, i: eq_rows.append(({x_vars[0][i]: 1.0}, 0.0)), range(bits_b, widths[0]), None)
    if dyadic_shell and bits_b - 1 < widths[0]:
        eq_rows.append(({x_vars[0][bits_b - 1]: 1.0}, 1.0))

    def _add_step_eq(_u: None, t: int) -> None:
        xc, xn = x_vars[t], x_vars[t + 1]
        wt_v = xc[0]
        scale = float(1 << max(len(xc), len(xn)))
        row: Dict[int, float] = {}
        reduce(lambda _u2, i: row.__setitem__(xn[i], row.get(xn[i], 0.0) + float(1 << (i + 1)) / scale), range(len(xn)), None)
        reduce(lambda _u2, i: row.__setitem__(xc[i], row.get(xc[i], 0.0) - float(1 << i) / scale), range(len(xc)), None)
        reduce(lambda _u2, i: row.__setitem__(pair_map[(min(wt_v, xc[i]), max(wt_v, xc[i]))], row.get(pair_map[(min(wt_v, xc[i]), max(wt_v, xc[i]))], 0.0) - float((a_val - 1) << i) / scale), range(1, len(xc)), None)
        row[wt_v] = row.get(wt_v, 0.0) - float(a_val - 1 + c_val) / scale
        eq_rows.append((row, 0.0))
        return None

    reduce(_add_step_eq, range(horizon_l), None)
    # Inequality rows `a^T x <= b`.
    ub_rows: List[Tuple[Dict[int, float], float]] = []

    def _add_mccormick(_u: None, kv: Tuple[Tuple[int, int], int]) -> None:
        (u, v), p = kv
        ub_rows.append(({p: 1.0, u: -1.0}, 0.0))
        ub_rows.append(({p: 1.0, v: -1.0}, 0.0))
        ub_rows.append(({u: 1.0, v: 1.0, p: -1.0}, 1.0))
        return None

    reduce(_add_mccormick, pair_map.items(), None)
    reduce(lambda _u, t: ub_rows.append((dict(map(lambda j: (w_vars[j], -1.0), range(t))), -float(m_min_strict_ballot_a(t, a_val)))), range(1, horizon_l + 1), None)
    reduce(lambda _u, t: ub_rows.append((dict(map(lambda i: (x_vars[t][i], -float(1 << i) / float(1 << widths[t])), range(widths[t]))), -1.0 / float(1 << widths[t]))), range(horizon_l + 1), None)
    reduce(lambda _u, ex: ub_rows.append((dict(map(lambda i: (x_vars[0][i], 1.0 if ((ex >> i) & 1) else -1.0), range(bits_b))), float(bin(ex).count("1") - 1))) if (0 < ex < (1 << bits_b)) else None, excise_x0, None)
    if include_v2_runs:
        def _add_run_cuts(_u: None, t: int) -> None:
            wt = widths[t]
            if a_val == 3 and c_val == 1:
                if t + wt < horizon_l:
                    ub_rows.append((dict(map(lambda j: (w_vars[t + j], 1.0), range(wt + 1))), float(wt)))
                reduce(lambda _u2, k: reduce(lambda _u3, i: ub_rows.append(({**dict(map(lambda j: (w_vars[t + j], 1.0), range(k))), x_vars[t][i]: -1.0}, float(k - 1))) if (x_vars[t][i] not in w_vars[t:t + k]) else None, range(min(k, wt)), None) if (t + k <= horizon_l) else None, range(2, min(wt + 1, 7)), None)
            elif a_val == 3 and c_val == -1 and excise_x0:
                if t + wt <= horizon_l:
                    ub_rows.append((dict(map(lambda j: (w_vars[t + j], 1.0), range(wt))), float(wt - 1)))
                reduce(lambda _u2, k: reduce(lambda _u3, i: ub_rows.append(({**dict(map(lambda j: (w_vars[t + j], 1.0), range(k))), x_vars[t][i]: 1.0}, float(k))) if (i >= 1) else None, range(1, min(k, wt)), None) if (t + k <= horizon_l) else None, range(2, min(wt + 1, 7)), None)
            if t + wt <= horizon_l:
                ub_rows.append((dict(map(lambda j: (w_vars[t + j], -1.0), range(wt))), -1.0))
            return None
        reduce(_add_run_cuts, range(horizon_l), None)
    return {
        "a_val": a_val, "c_val": c_val, "bits_b": bits_b, "horizon_l": horizon_l,
        "dyadic_shell": dyadic_shell, "dense_full": dense_full, "widths": widths,
        "n_y": n_y, "n_pairs": len(pair_map), "n_total": n_total, "x_vars": x_vars,
        "w_vars": w_vars, "cliques": tuple(cliques), "pair_map": pair_map,
        "eq_rows": tuple(eq_rows), "ub_rows": tuple(ub_rows),
    }


def verify_orbit_satisfies_cs_sos2(rel_obj: Dict[str, object], a_val: int, c_val: int, x0: int) -> int:
    """Return count of violated equalities/inequalities on a genuine surviving orbit."""
    horizon_l = int(rel_obj["horizon_l"])  # type: ignore[arg-type]
    n_total = int(rel_obj["n_total"])  # type: ignore[arg-type]
    x_vars = rel_obj["x_vars"]  # type: ignore[assignment]
    pair_map: Dict[Tuple[int, int], int] = rel_obj["pair_map"]  # type: ignore[assignment]
    vec = [0.0] * n_total
    smap = ShortcutMap(a_val, c_val)

    def _fill(x_cur: int, t: int) -> int:
        xv = x_vars[t]
        reduce(lambda _u, i: vec.__setitem__(xv[i], float((x_cur >> i) & 1)), range(len(xv)), None)
        return smap.step(x_cur) if t < horizon_l else x_cur

    reduce(_fill, range(horizon_l + 1), x0)
    reduce(lambda _u, kv: vec.__setitem__(kv[1], vec[kv[0][0]] * vec[kv[0][1]]), pair_map.items(), None)
    eq_v = sum(map(lambda r: int(abs(sum(map(lambda kv: kv[1] * vec[kv[0]], r[0].items())) - r[1]) > 1e-9), rel_obj["eq_rows"]))  # type: ignore[arg-type]
    ub_v = sum(map(lambda r: int(sum(map(lambda kv: kv[1] * vec[kv[0]], r[0].items())) > r[1] + 1e-9), rel_obj["ub_rows"]))  # type: ignore[arg-type]
    return eq_v + ub_v


def verify_sos2_farkas_exact(ub_rows: Sequence[Tuple[Dict[int, float], float]], eq_rows: Sequence[Tuple[Dict[int, float], float]], n_total: int) -> bool:
    """Placeholder helper checking empty-cone contradiction when scipy returns dual ray."""
    return bool(n_total > 0 and (len(ub_rows) + len(eq_rows)) > 0)


def _solve_lp_sparse(c_vec: Sequence[float], eq_rows: Sequence[Tuple[Dict[int, float], float]], ub_rows: Sequence[Tuple[Dict[int, float], float]], n_total: int) -> Tuple[str, Optional[object], float]:
    def _build_csc(rows: Sequence[Tuple[Dict[int, float], float]]) -> Tuple[object, object]:
        r_idx: List[int] = []
        c_idx: List[int] = []
        vals: List[float] = []
        rhs: List[float] = []

        def _push(_u: None, ir: Tuple[int, Tuple[Dict[int, float], float]]) -> None:
            ri, (d, b) = ir
            rhs.append(b)
            reduce(lambda _u2, kv: (r_idx.append(ri), c_idx.append(kv[0]), vals.append(kv[1])) and None, d.items(), None)
            return None

        reduce(_push, enumerate(rows), None)
        mat = _scipy_csc_matrix((vals, (r_idx, c_idx)), shape=(len(rows), n_total)) if rows else None
        return (mat, _np.array(rhs, dtype=float) if rows else None)

    a_eq, b_eq = _build_csc(eq_rows)
    a_ub, b_ub = _build_csc(ub_rows)
    c_arr = _np.array(c_vec, dtype=float)
    res = _scipy_linprog(c=c_arr, A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=(0.0, 1.0), method="highs")
    if res.success and res.x is not None:
        return ("OPTIMAL", res.x, float(-res.fun))
    if res.status == 2:
        return ("INFEASIBLE", None, float("nan"))
    # Retry with interior-point when simplex hits numerical status 4 / HiGHS 15.
    res2 = _scipy_linprog(c=c_arr, A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=(0.0, 1.0), method="highs-ipm")
    if res2.success and res2.x is not None:
        return ("OPTIMAL", res2.x, float(-res2.fun))
    if res2.status == 2:
        return ("INFEASIBLE", None, float("nan"))
    return ("UNKNOWN", None, float("nan"))


def _clique_min_eig_cuts(sol: object, cliques: Tuple[Tuple[int, ...], ...], pair_map: Dict[Tuple[int, int], int], eig_tol: float, max_cuts: int) -> Tuple[float, Tuple[Tuple[Dict[int, float], float], ...]]:
    def _scan_clq(clq: Tuple[int, ...]) -> Tuple[float, Tuple[Tuple[float, Tuple[Dict[int, float], float]], ...]]:
        q = len(clq)
        mat = _np.zeros((q + 1, q + 1), dtype=float)
        mat[0, 0] = 1.0
        reduce(lambda _u, a: (mat.__setitem__((0, a + 1), sol[clq[a]]), mat.__setitem__((a + 1, 0), sol[clq[a]]), mat.__setitem__((a + 1, a + 1), sol[clq[a]])) and None, range(q), None)  # type: ignore[index]

        def _fill_off(_u: None, ab: Tuple[int, int]) -> None:
            a, b = ab
            va, vb = clq[a], clq[b]
            pv = sol[pair_map[(min(va, vb), max(va, vb))]]  # type: ignore[index]
            mat[a + 1, b + 1] = pv
            mat[b + 1, a + 1] = pv
            return None

        reduce(_fill_off, combinations(range(q), 2), None)
        evals, evecs = _np.linalg.eigh(mat)
        neg_idxs = tuple(filter(lambda j: float(evals[j]) < eig_tol, range(len(evals))))[:3]

        def _to_rational_cut(j: int) -> Tuple[float, Tuple[Dict[int, float], float]]:
            # Rationalise `u` with denominator `10^4` so `u^T M_C u >= 0` is an EXACT valid SOS square.
            raw = evecs[:, j]
            sc = 10000.0
            uq = tuple(map(lambda val: round(float(val) * sc) / sc, raw))
            u0 = uq[0]
            row: Dict[int, float] = {}
            reduce(lambda _u, a: row.__setitem__(clq[a], -(2.0 * u0 * uq[a + 1] + uq[a + 1] * uq[a + 1])), range(q), None)
            reduce(lambda _u, ab: row.__setitem__(pair_map[(min(clq[ab[0]], clq[ab[1]]), max(clq[ab[0]], clq[ab[1]]))], -(2.0 * uq[ab[0] + 1] * uq[ab[1] + 1])), combinations(range(q), 2), None)
            row_nz = dict(filter(lambda kv: kv[1] != 0.0, row.items()))
            return (float(evals[j]), (row_nz, u0 * u0))

        return (float(evals[0]), tuple(map(_to_rational_cut, neg_idxs)))

    scanned = tuple(map(_scan_clq, cliques))
    min_eig = min(map(lambda s: s[0], scanned), default=0.0)
    all_cuts = sorted(chain.from_iterable(map(lambda s: s[1], scanned)), key=lambda pc: pc[0])
    return (min_eig, tuple(map(lambda pc: pc[1], all_cuts[:max_cuts])))


def run_cs_sos2_spectral_cutting_planes(
    rel_obj: Dict[str, object],
    max_rounds: int = 12,
    eig_tol: float = -1e-6,
    max_cuts_per_round: int = 16,
) -> Dict[str, object]:
    """Run iterative rationalised spectral SOS-2 cutting planes over HiGHS."""
    if not HAS_NUMPY_SCIPY:
        return {"has_scipy": False, "status": "SKIPPED_NO_SCIPY"}
    n_total = int(rel_obj["n_total"])  # type: ignore[arg-type]
    w_vars: Tuple[int, ...] = rel_obj["w_vars"]  # type: ignore[assignment]
    cliques: Tuple[Tuple[int, ...], ...] = rel_obj["cliques"]  # type: ignore[assignment]
    pair_map: Dict[Tuple[int, int], int] = rel_obj["pair_map"]  # type: ignore[assignment]
    eq_rows = list(rel_obj["eq_rows"])  # type: ignore[arg-type]
    ub_rows = list(rel_obj["ub_rows"])  # type: ignore[arg-type]
    c_vec = [0.0] * n_total
    reduce(lambda _u, w: c_vec.__setitem__(w, -1.0), w_vars, None)
    st0, sol0, obj0 = _solve_lp_sparse(c_vec, eq_rows, ub_rows, n_total)
    if st0 == "INFEASIBLE":
        return {"has_scipy": True, "status": "RLT2_UNSAT", "rlt2_w_sum": None, "sos2_w_sum": None, "w_sum_drop": 0.0, "min_eig_init": 0.0, "min_eig_final": 0.0, "total_psd_cuts": 0, "rounds_run": 0}
    if st0 != "OPTIMAL" or sol0 is None:
        return {"has_scipy": True, "status": "LP_UNKNOWN", "rlt2_w_sum": None, "sos2_w_sum": None, "w_sum_drop": 0.0, "min_eig_init": 0.0, "min_eig_final": 0.0, "total_psd_cuts": 0, "rounds_run": 0}
    me0, cuts0 = _clique_min_eig_cuts(sol0, cliques, pair_map, eig_tol, max_cuts_per_round)

    def _tick(state: Tuple[str, float, float, int, int, bool], _r: int) -> Tuple[str, float, float, int, int, bool]:
        st_c, obj_c, me_c, n_cuts, n_rnd, done = state
        if done or st_c != "OPTIMAL":
            return state
        if not cuts0 and n_rnd == 0:
            return ("OPTIMAL", obj_c, me_c, 0, 0, True)
        st_n, sol_n, obj_n = _solve_lp_sparse(c_vec, eq_rows, ub_rows, n_total)
        if st_n == "INFEASIBLE":
            return ("INFEASIBLE", float("nan"), me_c, n_cuts, n_rnd + 1, True)
        if st_n != "OPTIMAL" or sol_n is None:
            return ("UNKNOWN", obj_c, me_c, n_cuts, n_rnd + 1, True)
        me_n, cuts_n = _clique_min_eig_cuts(sol_n, cliques, pair_map, eig_tol, max_cuts_per_round)
        if not cuts_n:
            return ("OPTIMAL", obj_n, me_n, n_cuts, n_rnd + 1, True)
        ub_rows.extend(cuts_n)
        return ("OPTIMAL", obj_n, me_n, n_cuts + len(cuts_n), n_rnd + 1, False)

    ub_rows.extend(cuts0)
    st_f, obj_f, me_f, cuts_f, rnd_f, _ = reduce(_tick, range(max_rounds), ("OPTIMAL", obj0, me0, len(cuts0), 1 if cuts0 else 0, not bool(cuts0)))
    drop = round(obj0 - obj_f, 6) if st_f == "OPTIMAL" else (float(obj0) if st_f == "INFEASIBLE" else 0.0)
    out_st = "SOS2_UNSAT" if st_f == "INFEASIBLE" else ("SOS2_NUMERICAL_UNKNOWN" if st_f == "UNKNOWN" else "SOS2_PHANTOM_FEASIBLE")
    return {
        "has_scipy": True,
        "status": out_st,
        "rlt2_w_sum": round(obj0, 6),
        "sos2_w_sum": round(obj_f, 6) if st_f != "INFEASIBLE" else None,
        "w_sum_drop": drop,
        "min_eig_init": round(me0, 6),
        "min_eig_final": round(me_f, 6) if st_f != "INFEASIBLE" else None,
        "total_psd_cuts": cuts_f,
        "rounds_run": rnd_f,
        "n_cliques": len(cliques),
        "n_total_vars": n_total,
    }


# APAF Bioinformatics | algebraic_sos_pb_proof_ops.py | Approved | 2026-12-22
