"""Zero-loop native exact-int `RoundingSat` (`CP+div`) Pseudo-Boolean and `CDCL` (`1-UIP`) SAT engines.

AST-auditable zero-loop, Python 3.9.6-safe, 100% pure stdlib (runs on both `/usr/bin/python3`
and `.venv/bin/python`). Uses exact Python `int` arithmetic for every PB constraint,
weakening, saturation, and ceiling-division resolution step.
"""

from __future__ import annotations

from functools import reduce
from itertools import chain
import math
import statistics
from typing import Dict, List, Optional, Sequence, Tuple

from .algebraic_sos_pb_proof_ops import m_min_strict_ballot_a
from .models import ShortcutMap
from .overnight_common import Clause, bit_widths_schedule

_PBConstraint = Tuple[Dict[int, int], int]

__all__ = (
    "audit_learned_clauses_and_scaling",
    "build_native_pb_collatz_instance",
    "run_cdcl_1uip_cnf",
    "run_roundingsat_cp_div",
    "verify_orbit_satisfies_pb",
)


def _pb_normalise(terms_raw: Dict[int, int], rhs_raw: int) -> _PBConstraint:
    """Convert any integer linear inequality `sum c_l * l >= rhs` to positive coeffs."""
    pos: Dict[int, int] = {}
    rhs = int(rhs_raw)

    def _ins(_u: None, kv: Tuple[int, int]) -> None:
        nonlocal rhs
        lit, coeff = kv
        if coeff == 0:
            return None
        if coeff < 0:
            lit, coeff, rhs = -lit, -coeff, rhs - coeff
        pos[lit] = pos.get(lit, 0) + coeff
        return None

    reduce(_ins, terms_raw.items(), None)
    vars_seen = tuple(sorted(set(map(abs, pos.keys()))))

    def _cancel(_u: None, v: int) -> None:
        nonlocal rhs
        cv, cn = pos.get(v, 0), pos.get(-v, 0)
        if cv > 0 and cn > 0:
            m = min(cv, cn)
            rhs -= m
            if cv == m:
                pos.pop(v, None)
            else:
                pos[v] = cv - m
            if cn == m:
                pos.pop(-v, None)
            else:
                pos[-v] = cn - m
        return None

    reduce(_cancel, vars_seen, None)
    if rhs <= 0:
        return ({}, 0)
    sat = dict(map(lambda kv: (kv[0], min(kv[1], rhs)), pos.items()))
    return (sat, rhs)


def _pb_weaken(con: _PBConstraint, lit: int) -> _PBConstraint:
    terms, rhs = con
    if lit not in terms:
        return con
    nt = dict(terms)
    c = nt.pop(lit)
    return _pb_normalise(nt, rhs - c)


def _pb_div_ceil(con: _PBConstraint, d: int) -> _PBConstraint:
    if d <= 1:
        return con
    terms, rhs = con
    if rhs <= 0:
        return ({}, 0)
    nt = dict(map(lambda kv: (kv[0], (kv[1] + d - 1) // d), terms.items()))
    nr = (rhs + d - 1) // d
    return _pb_normalise(nt, nr)


def _pb_add(c1: _PBConstraint, m1: int, c2: _PBConstraint, m2: int) -> _PBConstraint:
    out: Dict[int, int] = dict(map(lambda kv: (kv[0], kv[1] * m1), c1[0].items()))
    reduce(lambda _u, kv: out.__setitem__(kv[0], out.get(kv[0], 0) + kv[1] * m2), c2[0].items(), None)
    return _pb_normalise(out, c1[1] * m1 + c2[1] * m2)


def _pb_slack(con: _PBConstraint, assn: Dict[int, int]) -> int:
    terms, rhs = con
    avail = sum(map(lambda kv: kv[1] if (abs(kv[0]) not in assn or assn[abs(kv[0])] == int(kv[0] > 0)) else 0, terms.items()))
    return avail - rhs


def _pb_add_eq(pbs: List[_PBConstraint], terms: Dict[int, int], rhs: int) -> None:
    p1 = _pb_normalise(terms, rhs)
    p2 = _pb_normalise(dict(map(lambda kv: (kv[0], -kv[1]), terms.items())), -rhs)
    pbs.append(p1) if p1[1] > 0 else None
    pbs.append(p2) if p2[1] > 0 else None


def _pb_ripple_adder(
    pbs: List[_PBConstraint],
    alloc: object,
    tag: str,
    width: int,
    a_vs: Tuple[Optional[int], ...],
    b_vs: Tuple[Optional[int], ...],
    b_cs: Tuple[int, ...],
    cin: int,
) -> Tuple[int, ...]:
    def _bit(acc: Tuple[Tuple[int, ...], Tuple[Optional[int], int]], i: int) -> Tuple[Tuple[int, ...], Tuple[Optional[int], int]]:
        sums, (ck, cc) = acc
        sv = alloc(f"{tag}_s_{i}")  # type: ignore[operator]
        kv = alloc(f"{tag}_k_{i+1}") if i + 1 < width else None  # type: ignore[operator]
        terms: Dict[int, int] = {sv + 1: 1}
        rhs = b_cs[i] + cc
        if kv is not None:
            terms[kv + 1] = 2
        if a_vs[i] is not None:
            terms[a_vs[i] + 1] = terms.get(a_vs[i] + 1, 0) - 1  # type: ignore[operator]
        if b_vs[i] is not None:
            terms[b_vs[i] + 1] = terms.get(b_vs[i] + 1, 0) - 1  # type: ignore[operator]
        if ck is not None:
            terms[ck + 1] = terms.get(ck + 1, 0) - 1
        _pb_add_eq(pbs, terms, rhs)
        return (sums + (sv,), (kv, 0))

    return reduce(_bit, range(width), ((), (None, cin)))[0]


def _pb_mux(pbs: List[_PBConstraint], y_v: int, sel_v: int, a_v: int, b_opt: Optional[int]) -> None:
    """Linearise `y = a if sel else b` using exact `{0, 1}` PB constraints."""
    b_v = (b_opt + 1) if b_opt is not None else None
    # sel=1 => y=a
    pbs.append(_pb_normalise({-(sel_v + 1): 1, y_v + 1: 1, -(a_v + 1): 1}, 1))
    pbs.append(_pb_normalise({-(sel_v + 1): 1, -(y_v + 1): 1, a_v + 1: 1}, 1))
    # sel=0 => y=b
    if b_v is not None:
        pbs.append(_pb_normalise({sel_v + 1: 1, y_v + 1: 1, -b_v: 1}, 1))
        pbs.append(_pb_normalise({sel_v + 1: 1, -(y_v + 1): 1, b_v: 1}, 1))
    else:
        pbs.append(_pb_normalise({sel_v + 1: 1, -(y_v + 1): 1}, 1))


def build_native_pb_collatz_instance(
    a_val: int,
    c_val: int,
    bits_b: int,
    horizon_l: int,
    dyadic_shell: bool = False,
    excise_x0: Sequence[int] = (),
    include_v2_runs: bool = True,
) -> Dict[str, object]:
    """Compile unwrapped strict-ballot Collatz cone directly into exact `int` PB constraints."""
    widths = bit_widths_schedule(a_val, c_val, bits_b, horizon_l)
    names: List[str] = []
    alloc = lambda nm: (names.append(nm) or (len(names) - 1))  # type: ignore[func-returns-value]
    x_vars = tuple(map(lambda t: tuple(map(lambda i: alloc(f"x_{t}_{i}"), range(widths[t]))), range(horizon_l + 1)))
    w_vars = tuple(map(lambda t: x_vars[t][0], range(horizon_l)))
    pbs: List[_PBConstraint] = [_pb_normalise({x_vars[0][0] + 1: 1}, 1)]
    reduce(lambda _u, i: pbs.append(_pb_normalise({-(x_vars[0][i] + 1): 1}, 1)), range(bits_b, widths[0]), None)
    if dyadic_shell and bits_b - 1 < widths[0]:
        pbs.append(_pb_normalise({x_vars[0][bits_b - 1] + 1: 1}, 1))
    reduce(
        lambda _u, ex: pbs.append(_pb_normalise(dict(map(lambda i: (-(x_vars[0][i] + 1) if ((ex >> i) & 1) else (x_vars[0][i] + 1), 1), range(bits_b))), 1)) if (0 < ex < (1 << bits_b)) else None,
        excise_x0,
        None,
    )

    def _step(_u: None, t: int) -> None:
        wt_c, wt_n, xc, xn, zeros = widths[t], widths[t + 1], x_vars[t], x_vars[t + 1], (0,) * widths[t + 1]
        if a_val == 3:
            delta = (c_val + 1) // 2
            mid_vs = _pb_ripple_adder(pbs, alloc, f"m{t}", wt_n, tuple(map(lambda i: xc[i] if i < wt_c else None, range(wt_n))), tuple(map(lambda i: xc[i + 1] if i + 1 < wt_c else None, range(wt_n))), zeros, delta & 1)
            d_hi = delta & ~1
            odd_vs = _pb_ripple_adder(pbs, alloc, f"d{t}", wt_n, mid_vs, (None,) * wt_n, tuple(map(lambda i: (d_hi >> i) & 1, range(wt_n))), 0) if d_hi else mid_vs
        else:
            odd_vs = _pb_ripple_adder(pbs, alloc, f"f{t}", wt_n, tuple(map(lambda i: xc[i - 1] if (i >= 1 and i - 1 < wt_c) else None, range(wt_n))), tuple(map(lambda i: xc[i + 1] if i + 1 < wt_c else None, range(wt_n))), zeros, 1)
        reduce(lambda _u2, i: _pb_mux(pbs, xn[i], xc[0], odd_vs[i], xc[i + 1] if i + 1 < wt_c else None), range(wt_n), None)
        # Native strict-ballot linear counting inequality (zero unary counter variables!).
        pbs.append(_pb_normalise(dict(map(lambda j: (w_vars[j] + 1, 1), range(t + 1))), m_min_strict_ballot_a(t + 1, a_val)))
        return None

    reduce(_step, range(horizon_l), None)
    if include_v2_runs and a_val == 3 and c_val == 1:
        reduce(lambda _u, t: pbs.append(_pb_normalise(dict(map(lambda j: (-(w_vars[t + j] + 1), 1), range(widths[t] + 1))), 1)) if (t + widths[t] < horizon_l) else None, range(horizon_l), None)
    if include_v2_runs and a_val == 3 and c_val == -1 and excise_x0:
        reduce(lambda _u, t: pbs.append(_pb_normalise(dict(map(lambda j: (-(w_vars[t + j] + 1), 1), range(widths[t]))), 1)) if (t + widths[t] <= horizon_l) else None, range(horizon_l), None)
    clean = tuple(filter(lambda c: c[1] > 0, pbs))
    return {
        "a_val": a_val, "c_val": c_val, "bits_b": bits_b, "horizon_l": horizon_l,
        "dyadic_shell": dyadic_shell, "widths": widths, "var_names": tuple(names),
        "n_vars": len(names), "x_vars": x_vars, "w_vars": w_vars,
        "input_vars": tuple(map(lambda i: x_vars[0][i] + 1, range(1, bits_b - (1 if dyadic_shell else 0)))),
        "constraints": clean, "n_constraints": len(clean),
    }


def verify_orbit_satisfies_pb(pb_obj: Dict[str, object], a_val: int, c_val: int, x0: int) -> int:
    """Certify 0 violated PB constraints on a genuine surviving orbit."""
    names: Tuple[str, ...] = pb_obj["var_names"]  # type: ignore[assignment]
    widths: Tuple[int, ...] = pb_obj["widths"]  # type: ignore[assignment]
    horizon_l = int(pb_obj["horizon_l"])  # type: ignore[arg-type]
    cons: Tuple[_PBConstraint, ...] = pb_obj["constraints"]  # type: ignore[assignment]
    nid = dict(map(lambda iv: (iv[1], iv[0]), enumerate(names)))
    vals = [0] * len(names)
    smap = ShortcutMap(a_val, c_val)

    def _tk(tag: str, wt_n: int, xa: int, xb: int, sha: int, shb: int, cin: int) -> None:
        def _c(k_cur: int, i: int) -> int:
            bs = (((xa >> (i + sha)) & 1) if (i + sha) >= 0 else 0) + (((xb >> (i + shb)) & 1) if (i + shb) >= 0 else 0) + k_cur
            vals[nid[f"{tag}_s_{i}"]] = bs & 1
            vals.__setitem__(nid[f"{tag}_k_{i+1}"], bs >> 1) if (i + 1 < wt_n and f"{tag}_k_{i+1}" in nid) else None
            return bs >> 1
        reduce(_c, range(wt_n), cin)

    def _fill(x_cur: int, t: int) -> int:
        wt = widths[t]
        reduce(lambda _u, i: vals.__setitem__(nid[f"x_{t}_{i}"], (x_cur >> i) & 1), range(wt), None)
        if t >= horizon_l:
            return x_cur
        wt_n = widths[t + 1]
        if a_val == 3:
            delta = (c_val + 1) // 2
            mid_v = x_cur + (x_cur >> 1) + (delta & 1)
            _tk(f"m{t}", wt_n, x_cur, x_cur, 0, 1, delta & 1)
            _tk(f"d{t}", wt_n, mid_v, delta & ~1, 0, 0, 0) if (delta & ~1) else None
        else:
            _tk(f"f{t}", wt_n, x_cur, x_cur, -1, 1, 1)
        return smap.step(x_cur)

    reduce(_fill, range(horizon_l + 1), x0)
    return sum(map(lambda con: int(sum(map(lambda kv: kv[1] * (vals[abs(kv[0]) - 1] if kv[0] > 0 else (1 - vals[abs(kv[0]) - 1])), con[0].items())) < con[1]), cons))


def _pb_scan_one(con: _PBConstraint, assn: Dict[int, int], trail: List[int], lvls: Dict[int, int], reasons: Dict[int, Optional[_PBConstraint]], cur_lvl: int) -> Optional[_PBConstraint]:
    sl = _pb_slack(con, assn)
    if sl < 0:
        return con
    reduce(
        lambda _u, kv: (assn.__setitem__(abs(kv[0]), int(kv[0] > 0)), trail.append(kv[0]), lvls.__setitem__(abs(kv[0]), cur_lvl), reasons.__setitem__(abs(kv[0]), con)) and None if (abs(kv[0]) not in assn and kv[1] > sl) else None,
        con[0].items(),
        None,
    )
    return None


def _pb_propagate_occ(
    db: Sequence[_PBConstraint],
    occ: Dict[int, List[int]],
    assn: Dict[int, int],
    trail: List[int],
    lvls: Dict[int, int],
    reasons: Dict[int, Optional[_PBConstraint]],
    cur_lvl: int,
    q_box: List[int],
    extra_idx: Optional[int] = None,
) -> Optional[_PBConstraint]:
    """Occurrence-indexed exact-integer slack PB unit propagation."""
    if extra_idx is not None:
        c0 = _pb_scan_one(db[extra_idx], assn, trail, lvls, reasons, cur_lvl)
        if c0 is not None:
            return c0
    if q_box[0] < 0:
        q_box[0] = 0
        c_init = reduce(lambda cf, con: cf if cf is not None else _pb_scan_one(con, assn, trail, lvls, reasons, cur_lvl), db, None)
        if c_init is not None:
            return c_init

    def _pop(state: Tuple[Optional[_PBConstraint], bool], _k: int) -> Tuple[Optional[_PBConstraint], bool]:
        cf, done = state
        if done or cf is not None or q_box[0] >= len(trail):
            return (cf, True)
        lt = trail[q_box[0]]
        q_box[0] += 1
        c_hit = reduce(lambda h, ci: h if h is not None else _pb_scan_one(db[ci], assn, trail, lvls, reasons, cur_lvl), occ.get(-lt, ()), None)
        return (c_hit, c_hit is not None)

    return reduce(_pop, range(len(db) + len(assn) + 512), (None, False))[0]


def _pb_is_asserting(con: _PBConstraint, trail: Sequence[int], lvls: Dict[int, int], cur_lvl: int) -> Optional[Tuple[int, int]]:
    """Return `(backjump_lvl, unit_lit)` if `con` asserts at `cur_lvl` upon backtracking."""
    # Evaluate slack under all assignments strictly below `cur_lvl`.
    other_lvls = sorted(set(map(lambda lt: lvls[abs(lt)], filter(lambda lt: (-lt in con[0]) and lvls[abs(lt)] < cur_lvl, trail))))
    assn_below = dict(map(lambda lt: (abs(lt), int(lt > 0)), filter(lambda lt: lvls[abs(lt)] < cur_lvl, trail)))
    sl_b = _pb_slack(con, assn_below)
    # Candidate asserting lits at `cur_lvl`.
    cur_unass = tuple(filter(lambda lt: lvls[abs(lt)] == cur_lvl and (lt in con[0] or -lt in con[0]), trail))
    for_u = tuple(filter(lambda lt: (-lt in con[0]) and con[0][-lt] > sl_b, cur_unass))
    if sl_b < 0:
        return (other_lvls[-1] if other_lvls else 0, 0)
    if for_u:
        bj = other_lvls[-1] if other_lvls else 0
        # Backtrack further if possible while still forcing `-for_u[0]`.
        return (bj, -for_u[0])
    return None


def _pb_analyse_conflict(conf: _PBConstraint, trail: List[int], assn: Dict[int, int], lvls: Dict[int, int], reasons: Dict[int, Optional[_PBConstraint]], cur_lvl: int) -> Tuple[_PBConstraint, int, int]:
    """Elffers-Nordstrom `RoundingSat` conflict analysis with weakening + ceiling division."""
    cur_con = conf
    div_steps = 0

    def _step(state: Tuple[_PBConstraint, int, bool, Optional[Tuple[int, int]]], idx: int) -> Tuple[_PBConstraint, int, bool, Optional[Tuple[int, int]]]:
        nonlocal div_steps
        cc, ti, done, assrt = state
        if done or ti < 0 or cc[1] <= 0:
            return (cc, ti, True, assrt)
        lit = trail[ti]
        if -lit not in cc[0] or lvls[abs(lit)] < cur_lvl:
            return (cc, ti - 1, False, assrt)
        rsn = reasons.get(abs(lit))
        if rsn is None or lit not in rsn[0]:
            return (cc, ti - 1, True, (max(0, cur_lvl - 1), -lit))
        # Build assignment before `lit` was propagated to weaken non-false lits in `rsn`.
        pre_assn = dict(map(lambda k: (abs(trail[k]), int(trail[k] > 0)), range(ti)))
        non_false = tuple(filter(lambda l2: l2 != lit and (abs(l2) not in pre_assn or pre_assn[abs(l2)] == int(l2 > 0)), rsn[0].keys()))
        r_w = reduce(_pb_weaken, non_false, rsn)
        d = r_w[0].get(lit, 0)
        if d <= 0:
            return (cc, ti - 1, False, assrt)
        r_div = _pb_div_ceil(r_w, d)
        div_steps += int(d > 1)
        g = math.gcd(cc[0][-lit], r_div[0].get(lit, 1))
        m1 = r_div[0].get(lit, 1) // g
        m2 = cc[0][-lit] // g
        nxt = _pb_add(cc, m1, r_div, m2)
        if nxt[1] > 0 and not nxt[0]:
            return (({}, 1), ti - 1, True, (-1, 0))
        chk = _pb_is_asserting(nxt, trail[:ti], lvls, cur_lvl)
        if chk is not None:
            return (nxt, ti - 1, True, chk)
        return (nxt, ti - 1, False, None)

    c_f, _, _, res = reduce(_step, range(len(trail) + 1), (cur_con, len(trail) - 1, False, None))
    if res is None:
        return (c_f, max(0, cur_lvl - 1), div_steps)
    return (c_f, res[0], div_steps)


def run_roundingsat_cp_div(pb_obj: Dict[str, object], order_mode: str = "lsb", max_conflicts: int = 2048) -> Dict[str, object]:
    """Run exact `int` `RoundingSat` (`CP+div`) solver with slack UP, weakening, saturation, and ceil-div."""
    n_vars = int(pb_obj["n_vars"])  # type: ignore[arg-type]
    input_vars: Tuple[int, ...] = pb_obj["input_vars"]  # type: ignore[assignment]
    db: List[_PBConstraint] = list(pb_obj["constraints"])  # type: ignore[arg-type]
    occ: Dict[int, List[int]] = {}
    reduce(lambda _u, idx: reduce(lambda _u2, lt: occ.setdefault(lt, []).append(idx), db[idx][0].keys(), None), range(len(db)), None)
    q_box: List[int] = [-1]
    extra_box: List[Optional[int]] = [None]
    assn: Dict[int, int] = {}
    trail: List[int] = []
    lvls: Dict[int, int] = {}
    reasons: Dict[int, Optional[_PBConstraint]] = {}
    act: Dict[int, float] = {}
    cur_lvl = 0
    conflicts = 0
    decisions = 0
    learned = 0
    div_total = 0
    max_cbits = 0
    len_sum = 0

    def _backjump(bj: int) -> None:
        nonlocal cur_lvl
        keep_n = next(filter(lambda i: lvls[abs(trail[i])] > bj, range(len(trail))), len(trail))
        reduce(lambda _u, i: (assn.pop(abs(trail[i]), None), lvls.pop(abs(trail[i]), None), reasons.pop(abs(trail[i]), None)) and None, range(keep_n, len(trail)), None)
        del trail[keep_n:]
        q_box[0] = keep_n
        cur_lvl = bj

    def _pick() -> Optional[int]:
        if order_mode == "lsb":
            hit = next(filter(lambda v: v not in assn, input_vars), None)
            if hit is not None:
                return hit
        open_vs = tuple(filter(lambda v: v not in assn, range(1, n_vars + 1)))
        if not open_vs:
            return None
        if order_mode == "activity":
            return max(open_vs, key=lambda v: (act.get(v, 0.0), -v))
        return open_vs[0]

    def _tick(state: Tuple[str, bool], _i: int) -> Tuple[str, bool]:
        nonlocal cur_lvl, conflicts, decisions, learned, div_total, max_cbits, len_sum
        st, done = state
        if done:
            return state
        ex = extra_box[0]
        extra_box[0] = None
        conf = _pb_propagate_occ(db, occ, assn, trail, lvls, reasons, cur_lvl, q_box, ex)
        if conf is not None:
            conflicts += 1
            if cur_lvl == 0:
                return ("UNSAT", True)
            if conflicts >= max_conflicts:
                return ("CAP", True)
            l_con, bj, ds = _pb_analyse_conflict(conf, trail, assn, lvls, reasons, cur_lvl)
            div_total += ds
            if bj < 0 or (l_con[1] > 0 and not l_con[0]):
                return ("UNSAT", True)
            _backjump(bj)
            if l_con[1] > 0 and len(db) < 12000:
                idx_new = len(db)
                db.append(l_con)
                reduce(lambda _u, lt: occ.setdefault(lt, []).append(idx_new), l_con[0].keys(), None)
                extra_box[0] = idx_new
                learned += 1
                len_sum += len(l_con[0])
                max_cbits = max(max_cbits, max(map(lambda c: c.bit_length(), l_con[0].values()), default=0), l_con[1].bit_length())
                reduce(lambda _u, lt: act.__setitem__(abs(lt), act.get(abs(lt), 0.0) + 1.0), l_con[0].keys(), None)
            return ("OPEN", False)
        bv = _pick()
        if bv is None:
            return ("SAT", True)
        cur_lvl += 1
        decisions += 1
        assn[bv] = 0
        trail.append(-bv)
        lvls[bv] = cur_lvl
        reasons[bv] = None
        return ("OPEN", False)

    status, done = reduce(_tick, range(max_conflicts * 12 + n_vars * 4 + 64), ("OPEN", False))
    return {
        "status": status if done else "CAP",
        "conflicts": conflicts,
        "decisions": decisions,
        "learned_pb_count": learned,
        "div_steps": div_total,
        "max_coeff_bits": max_cbits,
        "avg_pb_len": round(float(len_sum) / float(max(1, learned)), 2),
        "capped": (not done or status == "CAP"),
    }


def _cdcl_scan_one(cl: Clause, assn: Dict[int, int], trail: List[int], lvls: Dict[int, int], reasons: Dict[int, Optional[Clause]], cur_lvl: int) -> Optional[Clause]:
    sat = False
    unass: Optional[int] = None
    n_unass = 0

    def _lit(_u: None, lt: int) -> None:
        nonlocal sat, unass, n_unass
        v = abs(lt)
        if v in assn:
            if assn[v] == int(lt > 0):
                sat = True
        else:
            unass = lt
            n_unass += 1
        return None

    reduce(_lit, cl, None)
    if sat:
        return None
    if n_unass == 0:
        return cl
    if n_unass == 1 and unass is not None:
        v = abs(unass)
        assn[v] = int(unass > 0)
        trail.append(unass)
        lvls[v] = cur_lvl
        reasons[v] = cl
    return None


def _cdcl_propagate_occ(
    db: Sequence[Clause],
    occ: Dict[int, List[int]],
    assn: Dict[int, int],
    trail: List[int],
    lvls: Dict[int, int],
    reasons: Dict[int, Optional[Clause]],
    cur_lvl: int,
    q_box: List[int],
) -> Optional[Clause]:
    """Occurrence-indexed trail-queue unit propagation for CDCL."""
    if q_box[0] < 0:
        q_box[0] = 0
        c0 = reduce(lambda h, cl: h if h is not None else (_cdcl_scan_one(cl, assn, trail, lvls, reasons, cur_lvl) if len(cl) <= 1 else None), db, None)
        if c0 is not None:
            return c0

    def _pop(state: Tuple[Optional[Clause], bool], _k: int) -> Tuple[Optional[Clause], bool]:
        cf, done = state
        if done or cf is not None or q_box[0] >= len(trail):
            return (cf, True)
        lt = trail[q_box[0]]
        q_box[0] += 1
        c_hit = reduce(lambda h, ci: h if h is not None else _cdcl_scan_one(db[ci], assn, trail, lvls, reasons, cur_lvl), occ.get(-lt, ()), None)
        return (c_hit, c_hit is not None)

    return reduce(_pop, range(len(db) + len(assn) + 512), (None, False))[0]


def _cdcl_1uip(conf: Clause, trail: Sequence[int], lvls: Dict[int, int], reasons: Dict[int, Optional[Clause]], cur_lvl: int) -> Tuple[Clause, int, int]:
    """Exact 1-UIP conflict analysis returning `(learned_clause, backjump_lvl, asserting_lit)`."""
    seen: Dict[int, bool] = {}
    cur_cnt = 0
    other: List[int] = []

    def _add_lit(_u: None, lt: int) -> None:
        nonlocal cur_cnt
        v = abs(lt)
        if v in seen:
            return None
        seen[v] = True
        if lvls.get(v, 0) == cur_lvl:
            cur_cnt += 1
        elif lvls.get(v, 0) > 0:
            other.append(lt)
        return None

    reduce(_add_lit, conf, None)

    def _step(state: Tuple[int, Optional[int], bool], _k: int) -> Tuple[int, Optional[int], bool]:
        nonlocal cur_cnt
        ti, uip_lt, done = state
        if done or ti < 0:
            return (ti, uip_lt, True)
        lt = trail[ti]
        v = abs(lt)
        if v not in seen or lvls.get(v, 0) != cur_lvl:
            return (ti - 1, uip_lt, False)
        if cur_cnt == 1:
            return (ti, -lt, True)
        rsn = reasons.get(v)
        seen.pop(v, None)
        cur_cnt -= 1
        if rsn is not None:
            reduce(_add_lit, filter(lambda l2: abs(l2) != v, rsn), None)
        return (ti - 1, uip_lt, False)

    _, uip_f, _ = reduce(_step, range(len(trail) + 1), (len(trail) - 1, None, False))
    learned = ((uip_f,) if uip_f is not None else ()) + tuple(other)
    bj = max(map(lambda lt: lvls.get(abs(lt), 0), other), default=0)
    return (learned, bj, uip_f if uip_f is not None else 0)


def run_cdcl_1uip_cnf(cnf_obj: Dict[str, object], order_mode: str = "vsids", max_conflicts: int = 2048) -> Dict[str, object]:
    """Run pure-functional `CDCL` (`1-UIP` + non-chronological backjump + VSIDS/LSB/MSB)."""
    n_vars = int(cnf_obj["n_vars"])  # type: ignore[arg-type]
    input_vars: Tuple[int, ...] = cnf_obj["input_vars"]  # type: ignore[assignment]
    db: List[Clause] = list(cnf_obj["clauses"])  # type: ignore[arg-type]
    occ: Dict[int, List[int]] = {}
    reduce(lambda _u, idx: reduce(lambda _u2, lt: occ.setdefault(lt, []).append(idx), db[idx], None), range(len(db)), None)
    q_box: List[int] = [-1]
    assn: Dict[int, int] = {}
    trail: List[int] = []
    lvls: Dict[int, int] = {}
    reasons: Dict[int, Optional[Clause]] = {}
    act: Dict[int, float] = {}
    bump = 1.0
    cur_lvl = 0
    conflicts = 0
    decisions = 0
    learned_widths: List[int] = []
    low_width_samples: List[Clause] = []

    def _backjump(bj: int) -> None:
        nonlocal cur_lvl
        keep_n = next(filter(lambda i: lvls[abs(trail[i])] > bj, range(len(trail))), len(trail))
        reduce(lambda _u, i: (assn.pop(abs(trail[i]), None), lvls.pop(abs(trail[i]), None), reasons.pop(abs(trail[i]), None)) and None, range(keep_n, len(trail)), None)
        del trail[keep_n:]
        q_box[0] = keep_n
        cur_lvl = bj

    def _pick() -> Optional[int]:
        if order_mode in ("lsb", "msb"):
            ord_v = input_vars if order_mode == "lsb" else tuple(reversed(input_vars))
            hit = next(filter(lambda v: v not in assn, ord_v), None)
            if hit is not None:
                return hit
        open_vs = tuple(filter(lambda v: v not in assn, range(1, n_vars + 1)))
        if not open_vs:
            return None
        return max(open_vs, key=lambda v: (act.get(v, 0.0), -v)) if order_mode == "vsids" else open_vs[0]

    def _tick(state: Tuple[str, bool], _i: int) -> Tuple[str, bool]:
        nonlocal cur_lvl, conflicts, decisions, bump
        st, done = state
        if done:
            return state
        conf = _cdcl_propagate_occ(db, occ, assn, trail, lvls, reasons, cur_lvl, q_box)
        if conf is not None:
            conflicts += 1
            if cur_lvl == 0:
                return ("UNSAT", True)
            if conflicts >= max_conflicts:
                return ("CAP", True)
            l_cl, bj, uip = _cdcl_1uip(conf, trail, lvls, reasons, cur_lvl)
            if not l_cl:
                return ("UNSAT", True)
            learned_widths.append(len(l_cl))
            if len(l_cl) <= 4 and len(low_width_samples) < 8:
                low_width_samples.append(l_cl)
            bump *= 1.05
            reduce(lambda _u, lt: act.__setitem__(abs(lt), act.get(abs(lt), 0.0) + bump), l_cl, None)
            if len(db) < 60000:
                idx_new = len(db)
                db.append(l_cl)
                reduce(lambda _u, lt: occ.setdefault(lt, []).append(idx_new), l_cl, None)
            _backjump(bj)
            if uip != 0 and abs(uip) not in assn:
                assn[abs(uip)] = int(uip > 0)
                trail.append(uip)
                lvls[abs(uip)] = bj
                reasons[abs(uip)] = l_cl
            return ("OPEN", False)
        bv = _pick()
        if bv is None:
            return ("SAT", True)
        cur_lvl += 1
        decisions += 1
        assn[bv] = 0
        trail.append(-bv)
        lvls[bv] = cur_lvl
        reasons[bv] = None
        return ("OPEN", False)

    status, done = reduce(_tick, range(max_conflicts * 10 + n_vars * 4 + 64), ("OPEN", False))
    return {
        "status": status if done else "CAP",
        "conflicts": conflicts,
        "decisions": decisions,
        "learned_clauses": len(learned_widths),
        "min_width": min(learned_widths) if learned_widths else 0,
        "median_width": round(float(statistics.median(learned_widths)), 2) if learned_widths else 0.0,
        "max_width": max(learned_widths) if learned_widths else 0,
        "low_width_le4_count": sum(map(lambda w: int(w <= 4), learned_widths)),
        "sample_low_width": tuple(low_width_samples[:4]),
        "capped": (not done or status == "CAP"),
    }


def audit_learned_clauses_and_scaling(rows: Sequence[Dict[str, object]]) -> Dict[str, object]:
    """Compute scaling exponents `log2(conflicts) / n_free` and compression ratios."""
    def _summ(r: Dict[str, object]) -> Dict[str, object]:
        nf = max(1, int(r["n_free"]))  # type: ignore[arg-type]
        cc = int(r["cdcl_vsids"]["conflicts"])  # type: ignore[index]
        pc = int(r["pb_lsb"]["conflicts"])  # type: ignore[index]
        dl = int(r["dpll_lsb_dec"])  # type: ignore[arg-type]
        return {
            "case": r["case"],
            "n_free": nf,
            "cdcl_exp": round(math.log2(max(1, cc)) / float(nf), 4),
            "pb_exp": round(math.log2(max(1, pc)) / float(nf), 4),
            "cdcl_vs_dpll_lsb": round(float(max(1, int(r["cdcl_vsids"]["decisions"]))) / float(max(1, dl)), 4),  # type: ignore[index]
            "pb_vs_cdcl": round(float(max(1, pc)) / float(max(1, cc)), 4),
        }

    return {"summary_rows": tuple(map(_summ, rows))}


# APAF Bioinformatics | algebraic_sos_pb_solver_ops.py | Approved | 2026-12-22
