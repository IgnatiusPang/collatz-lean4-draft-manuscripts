"""Zero-loop full-adder factor graph, GAC/WP, and damped loopy Bethe BP engine.

AST-auditable zero-loop, Python 3.9.6-safe (no `slots=True`, no `int.bit_count()`), with
vectorised NumPy gate updates when available and unrolled pure-stdlib fallback for `/usr/bin/python3`.
"""

from __future__ import annotations

from functools import reduce
from itertools import chain, groupby
import math
from typing import Callable, Dict, List, Optional, Sequence, Tuple

from .bit_circuit_proof_ops import m_min_strict_ballot
from .models import ShortcutMap
from .overnight_common import bit_widths_schedule as _bit_widths_by_t, odd_step_components as _odd_step_components

try:
    import numpy as _np
    HAS_NUMPY = True
except Exception:
    _np = None  # type: ignore[assignment]
    HAS_NUMPY = False

_GateFactor = Tuple[Tuple[int, ...], Tuple[Tuple[int, ...], ...], int]
_ClauseFactor = Tuple[Tuple[int, ...], Tuple[int, ...]]
_EPS_Z = 1e-300

__all__ = (
    "HAS_NUMPY",
    "build_collatz_factor_graph",
    "run_damped_loopy_bp_and_bethe",
    "run_factor_graph_gac_wp",
    "verify_clause_entropy_and_tree_controls",
    "verify_orbit_satisfies_factor_graph",
)


def _make_fa_factor(
    a_v: Optional[int], b_v: Optional[int], k_v: Optional[int], s_v: int, kp_v: Optional[int], c0: int, layer_t: int
) -> _GateFactor:
    in_vars = tuple(filter(lambda v: v is not None, (a_v, b_v, k_v)))
    scope = in_vars + (s_v,) + ((kp_v,) if kp_v is not None else ())
    n_in = len(in_vars)

    def _row(mask: int) -> Tuple[int, ...]:
        in_bits = tuple(map(lambda j: (mask >> j) & 1, range(n_in)))
        tot = sum(in_bits) + c0
        return in_bits + (tot & 1,) + (() if kp_v is None else (tot >> 1,))

    return (scope, tuple(map(_row, range(1 << n_in))), layer_t)  # type: ignore[return-value]


def _add_ripple_adder_fg(
    gates: List[_GateFactor], alloc: Callable[[str], int], tag: str, width: int,
    a_vs: Tuple[Optional[int], ...], b_vs: Tuple[Optional[int], ...], b_cs: Tuple[int, ...], cin: int, layer_t: int,
) -> Tuple[int, ...]:
    def _bit(acc: Tuple[Tuple[int, ...], Optional[int], int], i: int) -> Tuple[Tuple[int, ...], Optional[int], int]:
        s_ids, k_prev, k_c = acc
        s_v, kp_v = alloc(f"{tag}_s_{i}"), (alloc(f"{tag}_k_{i+1}") if i + 1 < width else None)
        av, bv, c0 = a_vs[i], b_vs[i], b_cs[i] + k_c
        gates.append(_make_fa_factor(av, bv, k_prev, s_v, kp_v, c0, layer_t))
        return (s_ids + (s_v,), None, c0 >> 1) if (av is None and bv is None and k_prev is None) else (s_ids + (s_v,), kp_v, 0)

    return reduce(_bit, range(width), ((), None, cin))[0]


def _make_mux_factor(wt_v: int, xn_i: int, od_i: int, ev_i: Optional[int], layer_t: int) -> _GateFactor:
    if ev_i is not None:
        valid = tuple(map(lambda m: (m & 1, (m >> 1) & 1, (m >> 2) & 1, ((m >> 1) & 1) if (m & 1) else ((m >> 2) & 1)), range(8)))
        return ((wt_v, od_i, ev_i, xn_i), valid, layer_t)
    return ((wt_v, od_i, xn_i), ((0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 1, 1)), layer_t)


def build_collatz_factor_graph(
    a_val: int, c_val: int, bits_b: int, horizon_l: int,
    dyadic_shell: bool = False, excise_x0: Tuple[int, ...] = (),
    add_v2_runs: bool = False, beta_w: float = 0.0,
) -> Dict[str, object]:
    """Build exact binary full-adder/mux factor graph matching `build_bit_adder_polytope`."""
    widths = _bit_widths_by_t(a_val, c_val, bits_b, horizon_l)
    names: List[str] = []
    gates: List[_GateFactor] = []
    clauses: List[_ClauseFactor] = []

    def alloc(nm: str) -> int:
        names.append(nm)
        return len(names) - 1

    x_vars = tuple(map(lambda t: tuple(map(lambda i: alloc(f"x_{t}_{i}"), range(widths[t]))), range(horizon_l + 1)))
    w_indices = tuple(map(lambda t: x_vars[t][0], range(horizon_l)))
    fixed: Dict[int, int] = {x_vars[0][0]: 1}
    reduce(lambda _a, i: fixed.__setitem__(x_vars[0][i], 0), range(bits_b, widths[0]), None)
    if dyadic_shell and bits_b - 1 < widths[0]:
        fixed[x_vars[0][bits_b - 1]] = 1

    def _add_step(_acc: int, t: int) -> int:
        wt_c, wt_n, xc, xn, zeros = widths[t], widths[t + 1], x_vars[t], x_vars[t + 1], (0,) * widths[t + 1]
        if a_val == 3:
            delta = (c_val + 1) // 2
            a_vs = tuple(map(lambda i: xc[i] if i < wt_c else None, range(wt_n)))
            b_vs = tuple(map(lambda i: xc[i + 1] if i + 1 < wt_c else None, range(wt_n)))
            mid_vs = _add_ripple_adder_fg(gates, alloc, f"m{t}", wt_n, a_vs, b_vs, zeros, delta & 1, t)
            d_hi = delta & ~1
            d_cs = tuple(map(lambda i: (d_hi >> i) & 1, range(wt_n)))
            odd_vs = _add_ripple_adder_fg(gates, alloc, f"d{t}", wt_n, mid_vs, (None,) * wt_n, d_cs, 0, t) if d_hi else mid_vs
        else:
            a_vs = tuple(map(lambda i: xc[i - 1] if (i >= 1 and i - 1 < wt_c) else None, range(wt_n)))
            b_vs = tuple(map(lambda i: xc[i + 1] if i + 1 < wt_c else None, range(wt_n)))
            odd_vs = _add_ripple_adder_fg(gates, alloc, f"f{t}", wt_n, a_vs, b_vs, zeros, 1, t)
        reduce(lambda _u, i: gates.append(_make_mux_factor(xc[0], xn[i], odd_vs[i], xc[i + 1] if i + 1 < wt_c else None, t)), range(wt_n), None)
        return t + 1

    reduce(_add_step, range(horizon_l), 0)
    lo_shell, hi_shell = ((1 << (bits_b - 1)) if dyadic_shell else 1), (1 << bits_b)
    free_in = tuple(filter(lambda i: x_vars[0][i] not in fixed, range(bits_b)))
    active_poles = tuple(filter(lambda p: lo_shell <= p < hi_shell and (p & 1) == 1, excise_x0))
    if free_in:
        reduce(lambda _u, p: clauses.append((tuple(map(lambda i: x_vars[0][i], free_in)), tuple(map(lambda i: (p >> i) & 1, free_in)))), active_poles, None)
    if add_v2_runs and a_val == 3 and c_val == 1:
        reduce(lambda _u, t: clauses.append((tuple(map(lambda j: w_indices[t + j], range(widths[t] + 1))), (1,) * (widths[t] + 1))) if (t + widths[t] < horizon_l) else None, range(horizon_l), None)
    elif add_v2_runs and a_val == 3 and c_val == -1:
        reduce(lambda _u, t: clauses.append((tuple(map(lambda j: w_indices[t + j], range(widths[t]))), (1,) * widths[t])) if (widths[t] >= 2 and t + widths[t] - 1 < horizon_l) else None, range(horizon_l), None)
    m_los = (0,) + tuple(map(m_min_strict_ballot, range(1, horizon_l + 1)))
    return {
        "a_val": a_val, "c_val": c_val, "bits_b": bits_b, "horizon_l": horizon_l,
        "dyadic_shell": dyadic_shell, "excise_x0": tuple(excise_x0), "active_poles": active_poles,
        "add_v2_runs": add_v2_runs, "beta_w": float(beta_w), "widths": widths,
        "var_names": tuple(names), "n_vars": len(names), "x_vars": x_vars, "w_indices": w_indices,
        "fixed": fixed, "gates": tuple(gates), "clauses": tuple(clauses),
        "m_los": m_los, "m_his": tuple(range(horizon_l + 1)),
    }


def _assign_fg_orbit(fg: Dict[str, object], a_val: int, c_val: int, x0: int) -> List[int]:
    horizon_l, widths = int(fg["horizon_l"]), fg["widths"]  # type: ignore[arg-type,assignment]
    names: Tuple[str, ...] = fg["var_names"]  # type: ignore[assignment]
    nid = dict(map(lambda iv: (iv[1], iv[0]), enumerate(names)))
    vals, smap = [0] * len(names), ShortcutMap(a_val, c_val)

    def _trace_add(tag: str, wt_n: int, xa: int, xb: int, sha: int, shb: int, cin: int) -> None:
        def _c(k_cur: int, i: int) -> int:
            ai = ((xa >> (i + sha)) & 1) if (i + sha) >= 0 else 0
            bi = ((xb >> (i + shb)) & 1) if (i + shb) >= 0 else 0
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


def verify_orbit_satisfies_factor_graph(fg: Dict[str, object], a_val: int, c_val: int, x0: int) -> int:
    """Certify `0` factor/clause/fixed/ballot violations on a genuine surviving integer orbit."""
    vals = _assign_fg_orbit(fg, a_val, c_val, x0)
    fixed, gates, clauses = fg["fixed"], fg["gates"], fg["clauses"]  # type: ignore[assignment]
    w_idx, m_los = fg["w_indices"], fg["m_los"]  # type: ignore[assignment]
    fix_v = sum(map(lambda kv: int(vals[kv[0]] != kv[1]), fixed.items()))
    gate_v = sum(map(lambda g: int(tuple(map(lambda v: vals[v], g[0])) not in g[1]), gates))
    cl_v = sum(map(lambda c: int(tuple(map(lambda v: vals[v], c[0])) == c[1]), clauses))
    m_seq = reduce(lambda acc, t: acc + (acc[-1] + vals[w_idx[t]],), range(len(w_idx)), (0,))
    return fix_v + gate_v + cl_v + sum(map(lambda t: int(m_seq[t] < m_los[t]), range(len(m_los))))


def run_factor_graph_gac_wp(fg: Dict[str, object], max_rounds: int = 80) -> Dict[str, object]:
    """Hard-support Generalized Arc Consistency / Warning Propagation (`K5`)."""
    n_vars, horizon_l = int(fg["n_vars"]), int(fg["horizon_l"])  # type: ignore[arg-type]
    fixed, gates, clauses = fg["fixed"], fg["gates"], fg["clauses"]  # type: ignore[assignment]
    w_idx, m_los = fg["w_indices"], fg["m_los"]  # type: ignore[assignment]
    dom = [3] * n_vars
    reduce(lambda _u, kv: dom.__setitem__(kv[0], 1 << kv[1]), fixed.items(), None)

    def _round(state: Tuple[bool, bool, int], r: int) -> Tuple[bool, bool, int]:
        changed, bad, _ = state
        if bad or (r > 0 and not changed):
            return (False, bad, r)
        chg, is_bad = False, False

        def _prop_gate(_u: None, g: _GateFactor) -> None:
            nonlocal chg, is_bad
            if is_bad:
                return
            scope, valid, _ = g
            k_a = len(scope)
            sup = [0] * k_a
            ok = False

            def _chk(_u2: None, tup: Tuple[int, ...]) -> None:
                nonlocal ok
                if all(map(lambda i: (dom[scope[i]] & (1 << tup[i])) != 0, range(k_a))):
                    ok = True
                    reduce(lambda _u3, i: sup.__setitem__(i, sup[i] | (1 << tup[i])), range(k_a), None)

            reduce(_chk, valid, None)
            if not ok:
                is_bad = True
                return

            def _upd(_u4: None, i: int) -> None:
                nonlocal chg
                nv = dom[scope[i]] & sup[i]
                if nv != dom[scope[i]]:
                    dom[scope[i]] = nv
                    chg = True

            reduce(_upd, range(k_a), None)

        reduce(_prop_gate, gates, None)

        def _prop_cl(_u: None, c: _ClauseFactor) -> None:
            nonlocal chg, is_bad
            if is_bad:
                return
            scope, forb = c
            if any(map(lambda i: (dom[scope[i]] & (1 << forb[i])) == 0, range(len(scope)))):
                return
            free_p = tuple(filter(lambda i: dom[scope[i]] == 3, range(len(scope))))
            if not free_p:
                is_bad = True
            elif len(free_p) == 1:
                dom[scope[free_p[0]]] = 1 << (1 - forb[free_p[0]])
                chg = True

        reduce(_prop_cl, clauses, None)
        if not is_bad and horizon_l >= 1:
            lo_m, hi_m = [0] * (horizon_l + 1), [0] * (horizon_l + 1)

            def _fwd(_u: None, t: int) -> None:
                nonlocal is_bad
                dw = dom[w_idx[t]]
                lo_m[t + 1] = max(m_los[t + 1], lo_m[t] + (1 if dw == 2 else 0))
                hi_m[t + 1] = min(t + 1, hi_m[t] + (0 if dw == 1 else 1))
                is_bad = is_bad or (lo_m[t + 1] > hi_m[t + 1])

            reduce(_fwd, range(horizon_l), None)

            def _bwd(_u: None, t: int) -> None:
                nonlocal chg, is_bad
                if is_bad:
                    return
                lo_m[t] = max(lo_m[t], m_los[t], lo_m[t + 1] - 1)
                hi_m[t] = min(hi_m[t], t, hi_m[t + 1])
                if lo_m[t] > hi_m[t]:
                    is_bad = True
                    return
                can0 = (lo_m[t] <= hi_m[t + 1]) and (hi_m[t] >= lo_m[t + 1])
                can1 = (lo_m[t] + 1 <= hi_m[t + 1]) and (hi_m[t] + 1 >= lo_m[t + 1])
                nv = dom[w_idx[t]] & ((1 if can0 else 0) | (2 if can1 else 0))
                if nv == 0:
                    is_bad = True
                elif nv != dom[w_idx[t]]:
                    dom[w_idx[t]] = nv
                    chg = True

            reduce(_bwd, range(horizon_l - 1, -1, -1), None)
        return (chg, is_bad, r + 1)

    _, is_unsat, n_r = reduce(_round, range(max_rounds), (True, False, 0))
    return {"gac_unsat": is_unsat, "rounds": n_r, "n_fixed_total": sum(map(lambda d: int(d in (1, 2)), dom)), "n_vars": n_vars}


def _safe_xlogx(p: float) -> float:
    return (p * math.log(p)) if p > _EPS_Z else 0.0


def _h2_nat(p: float) -> float:
    p = max(0.0, min(1.0, p))
    return -(_safe_xlogx(p) + _safe_xlogx(1.0 - p))


def _clause_entropy_exact(p_forb: Sequence[float]) -> Tuple[float, float]:
    q_prod = reduce(lambda a, p: a * p, p_forb, 1.0)
    z_c = 1.0 - q_prod
    if z_c <= 0.0:
        return (0.0, 0.0)
    h_p = sum(map(_h2_nat, p_forb))
    if q_prod < 1e-13:
        return (z_c, max(0.0, h_p))
    if z_c < 1e-9:
        ws = tuple(map(lambda p: (1.0 - p) / max(p, 1e-15), p_forb))
        ws_sum = sum(ws)
        return (z_c, max(0.0, -sum(map(lambda w: _safe_xlogx(w / ws_sum), ws)))) if ws_sum > 0.0 else (z_c, 0.0)
    return (z_c, max(0.0, math.log(z_c) + (h_p + _safe_xlogx(q_prod)) / z_c))


def _norm_pair(p0: float, p1: float) -> Tuple[float, float]:
    s = p0 + p1
    return (0.0, 0.0) if s <= 0.0 else (p0 / s, p1 / s)


def _prefix_suffix_p1(p1_list: Sequence[float]) -> Tuple[float, ...]:
    """Division-free leave-one-out probabilities `p1` from incoming `(1 - p1, p1)` messages."""
    n = len(p1_list)
    if n <= 1:
        return (0.5,) if n == 1 else ()

    def _pf(acc: Tuple[Tuple[float, float], ...], i: int) -> Tuple[Tuple[float, float], ...]:
        pr, p1 = acc[-1], p1_list[i]
        return acc + (_norm_pair(pr[0] * (1.0 - p1), pr[1] * p1),)

    def _sf(acc: Tuple[Tuple[float, float], ...], i: int) -> Tuple[Tuple[float, float], ...]:
        nx, p1 = acc[0], p1_list[i]
        return (_norm_pair(nx[0] * (1.0 - p1), nx[1] * p1),) + acc

    pref = reduce(_pf, range(n - 1), ((1.0, 1.0),))
    suff = reduce(_sf, range(n - 1, 0, -1), ((1.0, 1.0),))
    return tuple(map(lambda i: _norm_pair(pref[i][0] * suff[i][0], pref[i][1] * suff[i][1])[1], range(n)))


def _ballot_chain_bp(
    w_in_p1: Sequence[float], m_los: Tuple[int, ...], horizon_l: int, beta_w: float
) -> Tuple[bool, Tuple[float, ...], float, float]:
    """Exact forward-backward pass on the acyclic strict-ballot chain returning `(ok, out_p1, u_b, h_b)`."""
    if horizon_l == 0:
        return (True, (), 0.0, 0.0)
    eb = math.exp(beta_w)
    w_eff = tuple(map(lambda p1: (1.0 - p1, p1 * eb), w_in_p1))

    def _fwd(acc: Tuple[Tuple[List[float], ...], bool], t: int) -> Tuple[Tuple[List[float], ...], bool]:
        alphas, ok = acc
        if not ok:
            return acc
        a_c, lo_c, lo_n, (p0, p1) = alphas[-1], m_los[t], m_los[t + 1], w_eff[t]
        a_n = [0.0] * ((t + 1) - lo_n + 1)
        reduce(lambda _u, i: (a_n.__setitem__(lo_c + i - lo_n, a_n[lo_c + i - lo_n] + a_c[i] * p0) if (lo_c + i >= lo_n) else None, a_n.__setitem__(lo_c + i + 1 - lo_n, a_n[lo_c + i + 1 - lo_n] + a_c[i] * p1) if (lo_c + i + 1 >= lo_n and lo_c + i + 1 <= t + 1) else None), range(len(a_c)), None)
        s = sum(a_n)
        return (alphas, False) if s <= 0.0 else (alphas + (list(map(lambda v: v / s, a_n)),), True)

    alphas, ok = reduce(_fwd, range(horizon_l), (([1.0],), True))
    if not ok:
        return (False, (), 0.0, 0.0)

    def _bwd(acc: Tuple[Tuple[List[float], ...], Tuple[float, ...]], t: int) -> Tuple[Tuple[List[float], ...], Tuple[float, ...]]:
        betas, out_r = acc
        b_n, a_c, lo_c, lo_n, (p0, p1) = betas[0], alphas[t], m_los[t], m_los[t + 1], w_eff[t]
        b_c = [0.0] * (t - lo_c + 1)
        cs = [0.0, 0.0]

        def _am(_u: None, i: int) -> None:
            m = lo_c + i
            b0 = b_n[m - lo_n] if (m >= lo_n and m - lo_n < len(b_n)) else 0.0
            b1 = b_n[m + 1 - lo_n] if (m + 1 >= lo_n and m + 1 - lo_n < len(b_n)) else 0.0
            b_c[i] = p0 * b0 + p1 * b1
            cs[0] += a_c[i] * b0
            cs[1] += a_c[i] * b1 * eb

        reduce(_am, range(len(a_c)), None)
        sb = sum(b_c)
        return ((list(map(lambda v: v / sb, b_c)) if sb > 0.0 else b_c,) + betas, (_norm_pair(cs[0], cs[1])[1],) + out_r)

    betas, msgs_out = reduce(_bwd, range(horizon_l - 1, -1, -1), (([1.0] * len(alphas[-1]),), ()))

    def _node_ent(t: int) -> float:
        prods = tuple(map(lambda i: alphas[t][i] * betas[t][i], range(len(alphas[t]))))
        s = sum(prods)
        return (-sum(map(lambda v: _safe_xlogx(v / s), prods))) if s > 0.0 else 0.0

    def _edge_st(t: int) -> Tuple[float, float]:
        a_c, b_n, lo_c, lo_n, (p0, p1) = alphas[t], betas[t + 1], m_los[t], m_los[t + 1], w_eff[t]
        v0 = tuple(map(lambda i: (a_c[i] * p0 * b_n[lo_c + i - lo_n]) if (lo_c + i >= lo_n and lo_c + i - lo_n < len(b_n)) else 0.0, range(len(a_c))))
        v1 = tuple(map(lambda i: (a_c[i] * p1 * b_n[lo_c + i + 1 - lo_n]) if (lo_c + i + 1 >= lo_n and lo_c + i + 1 - lo_n < len(b_n)) else 0.0, range(len(a_c))))
        s = sum(v0) + sum(v1)
        return (0.0, 0.0) if s <= 0.0 else (-beta_w * (sum(v1) / s), -sum(map(lambda v: _safe_xlogx(v / s), v0)) - sum(map(lambda v: _safe_xlogx(v / s), v1)))

    es = tuple(map(_edge_st, range(horizon_l)))
    return (True, msgs_out, sum(map(lambda p: p[0], es)), sum(map(lambda p: p[1], es)) - sum(map(_node_ent, range(1, horizon_l))))


def _compile_gate_edge_index(gates: Tuple[_GateFactor, ...], clauses: Tuple[_ClauseFactor, ...], w_idx: Tuple[int, ...], n_vars: int, use_bal: bool) -> Tuple[int, Tuple[int, ...], Tuple[Tuple[int, ...], ...], Tuple[int, ...]]:
    """Flatten every factor-variable half-edge to a single integer id `eid`."""
    g_lens = tuple(map(lambda g: len(g[0]), gates))
    c_lens = tuple(map(lambda c: len(c[0]), clauses))
    offsets: List[int] = [0]
    reduce(lambda cur, l_v: (offsets.append(cur + l_v), cur + l_v)[1], g_lens + c_lens, 0)
    b_off = offsets[-1]
    n_edges = b_off + (len(w_idx) if use_bal else 0)
    var_eids: List[List[int]] = list(map(lambda _i: [], range(n_vars)))
    reduce(lambda _u, gi: reduce(lambda _u2, p: var_eids[gates[gi][0][p]].append(offsets[gi] + p), range(g_lens[gi]), None), range(len(gates)), None)
    reduce(lambda _u, ci: reduce(lambda _u2, p: var_eids[clauses[ci][0][p]].append(offsets[len(gates) + ci] + p), range(c_lens[ci]), None), range(len(clauses)), None)
    if use_bal:
        reduce(lambda _u, t: var_eids[w_idx[t]].append(b_off + t), range(len(w_idx)), None)
    return (n_edges, tuple(offsets), tuple(map(tuple, var_eids)), (b_off,))


def _batch_gates_np(gates: Tuple[_GateFactor, ...], g_offs: Sequence[int]) -> Tuple[Tuple[object, object, object, int, int], ...]:
    """Group gates by exact `(arity, valid_table)` for single-call vectorised NumPy BP updates."""
    indexed = tuple(map(lambda gi: (gates[gi][1], len(gates[gi][0]), gi), range(len(gates))))
    groups = groupby(sorted(indexed, key=lambda x: (x[1], x[0])), key=lambda x: (x[1], x[0]))

    def _pack(kv: Tuple[Tuple[int, Tuple[Tuple[int, ...], ...]], object]) -> Tuple[object, object, object, int, int]:
        (arity, vtab), grp_iter = kv
        gis = tuple(map(lambda x: x[2], grp_iter))
        eids = _np.asarray(list(map(lambda gi: list(range(g_offs[gi], g_offs[gi] + arity)), gis)), dtype=_np.intp)
        tab = _np.asarray(vtab, dtype=_np.int8)  # (M, arity)
        return (eids, tab, (1 - tab), arity, len(vtab))

    return tuple(map(_pack, groups))


def _update_gate_group_np(v2f: object, f2v: object, grp: Tuple[object, object, object, int, int], damp: float) -> Tuple[float, bool]:
    """Exact division-free vectorised BP update for a batch of gates sharing `(arity, table)`."""
    eids, tab, tab0, arity, _ = grp
    p1 = v2f[eids]  # type: ignore[index]
    sel = _np.where(tab[None, :, :] == 1, p1[:, None, :], (1.0 - p1)[:, None, :])  # type: ignore[index]
    pref, suff = _np.ones_like(sel), _np.ones_like(sel)
    reduce(lambda _u, q: pref.__setitem__((slice(None), slice(None), q), pref[:, :, q - 1] * sel[:, :, q - 1]), range(1, arity), None)
    reduce(lambda _u, q: suff.__setitem__((slice(None), slice(None), q), suff[:, :, q + 1] * sel[:, :, q + 1]), range(arity - 2, -1, -1), None)
    cav = pref * suff
    s1, s0 = _np.sum(cav * tab[None, :, :], axis=1), _np.sum(cav * tab0[None, :, :], axis=1)  # type: ignore[index]
    tot = s0 + s1
    if bool(_np.any(tot <= 0.0)):
        return (0.0, True)
    old1 = f2v[eids]  # type: ignore[index]
    nv1 = (1.0 - damp) * old1 + damp * (s1 / tot)
    f2v[eids] = nv1  # type: ignore[index]
    return (float(_np.max(_np.abs(nv1 - old1))) * 2.0, False)


def _gate_group_bh_np(v2f: object, var_bel_p1: object, gates_grp: Tuple[Tuple[object, object, object, int, int], ...], gate_eids_vars: object) -> Tuple[float, float]:
    """Compute exact total gate entropy and max L1 consistency error using vectorised NumPy."""
    def _one(grp: Tuple[object, object, object, int, int]) -> Tuple[float, float]:
        eids, tab, _, _, _ = grp
        p1 = v2f[eids]  # type: ignore[index]
        ws = _np.prod(_np.where(tab[None, :, :] == 1, p1[:, None, :], (1.0 - p1)[:, None, :]), axis=2)  # type: ignore[index]
        tot = _np.sum(ws, axis=1, keepdims=True)
        ok = (tot[:, 0] > 0.0)
        if not bool(_np.any(ok)):
            return (0.0, 0.0)
        probs = ws[ok] / tot[ok]
        safe = _np.where(probs > _EPS_Z, probs, 1.0)
        h_sum = float(-_np.sum(_np.where(probs > _EPS_Z, probs * _np.log(safe), 0.0)))
        m1 = _np.einsum("gm,ma->ga", probs, tab.astype(_np.float64))  # type: ignore[attr-defined]
        return (h_sum, float(_np.max(_np.abs(m1 - var_bel_p1[gate_eids_vars[eids[ok]]]))) * 2.0)  # type: ignore[index]

    sts = tuple(map(_one, gates_grp))
    return (sum(map(lambda x: x[0], sts)), max(map(lambda x: x[1], sts), default=0.0))


def _update_gate_stdlib(gi: int, gates: Tuple[_GateFactor, ...], g_off: int, v2f: List[float], f2v: List[float], damp: float) -> Tuple[float, bool]:
    scope, valid, _ = gates[gi]
    arity = len(scope)
    s0 = [0.0] * arity
    s1 = [0.0] * arity
    vp = tuple(map(lambda p: v2f[g_off + p], range(arity)))

    def _acc(_u: None, tup: Tuple[int, ...]) -> None:
        sel = tuple(map(lambda p: vp[p] if tup[p] else (1.0 - vp[p]), range(arity)))
        reduce(lambda _u2, p: (s1 if tup[p] else s0).__setitem__(p, (s1 if tup[p] else s0)[p] + reduce(lambda a, q: a if q == p else a * sel[q], range(arity), 1.0)), range(arity), None)

    reduce(_acc, valid, None)
    max_d = 0.0
    bad = False

    def _com(_u: None, p: int) -> None:
        nonlocal max_d, bad
        tot = s0[p] + s1[p]
        if tot <= 0.0:
            bad = True
            return
        old1 = f2v[g_off + p]
        nv1 = (1.0 - damp) * old1 + damp * (s1[p] / tot)
        max_d = max(max_d, 2.0 * abs(nv1 - old1))
        f2v[g_off + p] = nv1

    reduce(_com, range(arity), None)
    return (max_d, bad)


def _unsat_bp_record(damp: float, n_it: int, msg_delta: float) -> Dict[str, object]:
    return {
        "converged": True, "bp_status": "CONVERGED_UNSAT_GAC", "iters": n_it, "damping_used": damp,
        "msg_delta": msg_delta, "consist_err": 0.0, "F_bethe": float("inf"), "log2_Z_bethe": float("-inf"),
        "U_bethe": 0.0, "H_bethe": 0.0, "bp_w_sum": 0.0, "ballot_slack": 0.0,
        "x0_sat": 0.0, "x_mid_sat": 0.0, "x_late_sat": 0.0, "neg1_overlap": 0.0,
    }


def _batch_vars_np(var_eids: Tuple[Tuple[int, ...], ...], fixed: Dict[int, int], w_set: FrozenSet[int], use_bal: bool) -> Tuple[Tuple[int, object, bool], ...]:
    """Group non-fixed variables by `(degree, has_unary_bias)` for vectorised leave-one-out products."""
    keys = tuple(map(lambda v: (len(var_eids[v]), (not use_bal) and (v in w_set), v), filter(lambda v: v not in fixed and len(var_eids[v]) > 0, range(len(var_eids)))))
    grps = groupby(sorted(keys, key=lambda x: (x[0], x[1])), key=lambda x: (x[0], x[1]))
    return tuple(map(lambda kv: (kv[0][0], _np.asarray(list(map(lambda x: var_eids[x[2]], kv[1])), dtype=_np.intp), kv[0][1]), grps))


def _refresh_vars_np(f2v: object, v2f: object, var_grps: Tuple[Tuple[int, object, bool], ...], eb_p1: float) -> None:
    def _one(grp: Tuple[int, object, bool]) -> None:
        deg, eids, has_b = grp
        p1 = f2v[eids]  # type: ignore[index]
        p0 = 1.0 - p1
        if deg == 1:
            v2f[eids] = eb_p1 if has_b else 0.5  # type: ignore[index]
            return
        pr0, pr1 = _np.ones_like(p1), _np.ones_like(p1)
        sf0, sf1 = _np.ones_like(p1), _np.ones_like(p1)

        def _fp(_u: None, q: int) -> None:
            a0, a1 = pr0[:, q - 1] * p0[:, q - 1], pr1[:, q - 1] * p1[:, q - 1]
            s = _np.where((a0 + a1) > 0.0, a0 + a1, 1.0)
            pr0[:, q], pr1[:, q] = a0 / s, a1 / s

        def _sp(_u: None, q: int) -> None:
            a0, a1 = sf0[:, q + 1] * p0[:, q + 1], sf1[:, q + 1] * p1[:, q + 1]
            s = _np.where((a0 + a1) > 0.0, a0 + a1, 1.0)
            sf0[:, q], sf1[:, q] = a0 / s, a1 / s

        reduce(_fp, range(1, deg), None)
        reduce(_sp, range(deg - 2, -1, -1), None)
        o0, o1 = pr0 * sf0, pr1 * sf1
        if has_b:
            o0, o1 = o0 * (1.0 - eb_p1), o1 * eb_p1
        s = o0 + o1
        v2f[eids] = _np.where(s > 0.0, o1 / _np.where(s > 0.0, s, 1.0), 0.5)  # type: ignore[index]

    tuple(map(_one, var_grps))


def run_damped_loopy_bp_and_bethe(
    fg: Dict[str, object], damping: float = 0.5, max_iters: int = 200,
    init_mode: str = "uniform", fallback_damping: float = 0.2, tol: float = 1e-6,
    use_ballot_chain: bool = True,
) -> Dict[str, object]:
    """Division-free damped Sum-Product BP (vectorised NumPy + pure-stdlib fallback) with exact Bethe F."""
    n_vars, horizon_l, beta_w = int(fg["n_vars"]), int(fg["horizon_l"]), float(fg["beta_w"])  # type: ignore[arg-type]
    fixed, gates, clauses = fg["fixed"], fg["gates"], fg["clauses"]  # type: ignore[assignment]
    w_idx, m_los, x_vars = fg["w_indices"], fg["m_los"], fg["x_vars"]  # type: ignore[assignment]
    g_cnt, c_cnt = len(gates), len(clauses)
    n_edges, offs, var_eids, (b_off,) = _compile_gate_edge_index(gates, clauses, w_idx, n_vars, use_ballot_chain)
    w_set = frozenset(w_idx)
    eb_p1 = _norm_pair(1.0, math.exp(beta_w))[1]
    use_np = bool(HAS_NUMPY and _np is not None and g_cnt > 0)
    np_groups = _batch_gates_np(gates, offs) if use_np else ()
    np_var_grps = _batch_vars_np(var_eids, fixed, w_set, use_ballot_chain) if use_np else ()
    eid_to_var_list = [0] * n_edges
    reduce(lambda _u, v: reduce(lambda _u2, eid: eid_to_var_list.__setitem__(eid, v), var_eids[v], None), range(n_vars), None)
    eid_to_var_np = _np.asarray(eid_to_var_list, dtype=_np.intp) if use_np else None

    def _run_with_damp(damp: float) -> Dict[str, object]:
        v2f_list = [0.99 if init_mode == "neg1_phantom" else 0.5] * n_edges
        reduce(lambda _u, v: reduce(lambda _u2, eid: v2f_list.__setitem__(eid, float(fixed[v])), var_eids[v], None), fixed.keys(), None)
        f2v_arr = _np.asarray([0.5] * n_edges, dtype=_np.float64) if use_np else [0.5] * n_edges
        v2f_arr = _np.asarray(v2f_list, dtype=_np.float64) if use_np else v2f_list

        def _refresh_vars() -> None:
            if use_np:
                _refresh_vars_np(f2v_arr, v2f_arr, np_var_grps, eb_p1)
                return
            reduce(lambda _u, v: (None if not var_eids[v] else (reduce(lambda _u2, eid: v2f_arr.__setitem__(eid, float(fixed[v])), var_eids[v], None) if v in fixed else (lambda eids, loo: reduce(lambda _u2, i: v2f_arr.__setitem__(eids[i], _norm_pair((1.0 - eb_p1) * (1.0 - loo[i]), eb_p1 * loo[i])[1] if ((not use_ballot_chain) and v in w_set) else loo[i]), range(len(eids)), None))(var_eids[v], _prefix_suffix_p1(tuple(map(lambda eid: float(f2v_arr[eid]), var_eids[v])))))), range(n_vars), None)

        def _upd_clause(ci: int) -> Tuple[float, bool]:
            scope, forb = clauses[ci]
            r, c_off = len(scope), offs[g_cnt + ci]
            pf = tuple(map(lambda p: float(v2f_arr[c_off + p]) if forb[p] else (1.0 - float(v2f_arr[c_off + p])), range(r)))
            pref = reduce(lambda a, p: a + (a[-1] * pf[p],), range(r - 1), (1.0,))
            suff = reduce(lambda a, p: (a[0] * pf[p],) + a, range(r - 1, 0, -1), (1.0,))
            max_d, bad = 0.0, False

            def _com(_u: None, p: int) -> None:
                nonlocal max_d, bad
                mf = max(0.0, 1.0 - pref[p] * suff[p])
                nm1 = _norm_pair(mf, 1.0)[1] if forb[p] == 0 else _norm_pair(1.0, mf)[1]
                old1 = float(f2v_arr[c_off + p])
                nv1 = (1.0 - damp) * old1 + damp * nm1
                max_d = max(max_d, 2.0 * abs(nv1 - old1))
                f2v_arr[c_off + p] = nv1

            reduce(_com, range(r), None)
            return (max_d, bad)

        def _iter(state: Tuple[float, bool, bool, int], it: int) -> Tuple[float, bool, bool, int]:
            _, done, bad, _ = state
            if done or bad:
                return state
            _refresh_vars()
            max_d, is_bad = 0.0, False
            if use_np:
                for_res = tuple(map(lambda grp: _update_gate_group_np(v2f_arr, f2v_arr, grp, damp), np_groups))
                max_d = max(map(lambda x: x[0], for_res), default=0.0)
                is_bad = any(map(lambda x: x[1], for_res))
            else:
                def _do_g(_u: None, gi: int) -> None:
                    nonlocal max_d, is_bad
                    if not is_bad:
                        dv, bv = _update_gate_stdlib(gi, gates, offs[gi], v2f_arr, f2v_arr, damp)  # type: ignore[arg-type]
                        max_d, is_bad = max(max_d, dv), (is_bad or bv)
                reduce(_do_g, range(g_cnt), None)
            if not is_bad and c_cnt > 0:
                cr = tuple(map(_upd_clause, range(c_cnt)))
                max_d = max(max_d, max(map(lambda x: x[0], cr), default=0.0))
                is_bad = any(map(lambda x: x[1], cr))
            if use_ballot_chain and not is_bad:
                ok_b, outs, _, _ = _ballot_chain_bp(tuple(map(lambda t: float(v2f_arr[b_off + t]), range(horizon_l))), m_los, horizon_l, beta_w)
                if not ok_b:
                    is_bad = True
                else:
                    def _cb(_u: None, t: int) -> None:
                        nonlocal max_d
                        old1 = float(f2v_arr[b_off + t])
                        nv1 = (1.0 - damp) * old1 + damp * outs[t]
                        max_d = max(max_d, 2.0 * abs(nv1 - old1))
                        f2v_arr[b_off + t] = nv1
                    reduce(_cb, range(horizon_l), None)
            return (max_d, True, True, it + 1) if is_bad else (max_d, max_d <= tol, False, it + 1)

        msg_delta, conv, is_bad, n_it = reduce(_iter, range(max_iters), (1.0, False, False, 0))
        if is_bad:
            return _unsat_bp_record(damp, n_it, msg_delta)
        _refresh_vars()

        def _vb(v: int) -> float:
            if v in fixed:
                return float(fixed[v])
            p0, p1 = reduce(lambda a, eid: _norm_pair(a[0] * (1.0 - float(f2v_arr[eid])), a[1] * float(f2v_arr[eid])), var_eids[v], (1.0, 1.0))
            return _norm_pair(p0 * (1.0 - eb_p1), p1 * eb_p1)[1] if ((not use_ballot_chain) and v in w_set) else p1

        v_bels = tuple(map(_vb, range(n_vars)))
        h_var = sum(map(lambda v: (1.0 - float(len(var_eids[v]))) * _h2_nat(v_bels[v]), range(n_vars)))
        u_var = 0.0 if use_ballot_chain else (-beta_w * sum(map(lambda wv: v_bels[wv], w_idx)))
        if use_np:
            h_g, ce_g = _gate_group_bh_np(v2f_arr, _np.asarray(v_bels, dtype=_np.float64), np_groups, eid_to_var_np)
        else:
            ce_box = [0.0]

            def _gb_std(gi: int) -> float:
                scope, valid, _ = gates[gi]
                ws = tuple(map(lambda tup: reduce(lambda a, p: a * (float(v2f_arr[offs[gi] + p]) if tup[p] else (1.0 - float(v2f_arr[offs[gi] + p]))), range(len(scope)), 1.0), valid))
                s = sum(ws)
                if s <= 0.0:
                    return 0.0
                probs = tuple(map(lambda w: w / s, ws))
                reduce(lambda _u, p: ce_box.__setitem__(0, max(ce_box[0], 2.0 * abs(sum(map(lambda kv: kv[1] if valid[kv[0]][p] else 0.0, enumerate(probs))) - v_bels[scope[p]]))), range(len(scope)), None)
                return -sum(map(_safe_xlogx, probs))

            h_g, ce_g = sum(map(_gb_std, range(g_cnt))), ce_box[0]
        ce_c = [0.0]

        def _cb_ent(ci: int) -> float:
            scope, forb = clauses[ci]
            c_off = offs[g_cnt + ci]
            pf = tuple(map(lambda p: float(v2f_arr[c_off + p]) if forb[p] else (1.0 - float(v2f_arr[c_off + p])), range(len(scope))))
            zc, h_c = _clause_entropy_exact(pf)
            if zc > 1e-12:
                q_all = 1.0 - zc
                reduce(lambda _u, p: ce_c.__setitem__(0, max(ce_c[0], 2.0 * abs(((pf[p] - q_all) / zc if forb[p] else (1.0 - (pf[p] - q_all) / zc)) - v_bels[scope[p]]))), range(len(scope)), None)
            return h_c

        h_c = sum(map(_cb_ent, range(c_cnt)))
        u_ch, h_ch = (0.0, 0.0)
        if use_ballot_chain:
            ok_b, _, u_ch, h_ch = _ballot_chain_bp(tuple(map(lambda t: float(v2f_arr[b_off + t]), range(horizon_l))), m_los, horizon_l, beta_w)
            if not ok_b:
                return _unsat_bp_record(damp, n_it, msg_delta)
        u_tot, h_tot = u_var + u_ch, h_var + h_g + h_c + h_ch
        f_bethe = u_tot - h_tot
        w_sum = sum(map(lambda wv: v_bels[wv], w_idx))
        _sat = lambda ti: sum(map(lambda v: v_bels[v], x_vars[ti])) / float(max(1, len(x_vars[ti])))
        return {
            "converged": conv, "bp_status": "CONVERGED_BETHE_FEASIBLE" if conv else "NON_CONVERGED_BETHE",
            "iters": n_it, "damping_used": damp, "msg_delta": round(msg_delta, 8),
            "consist_err": round(max(ce_g, ce_c[0]), 8), "F_bethe": round(f_bethe, 6),
            "log2_Z_bethe": round(-f_bethe / math.log(2.0), 6), "U_bethe": round(u_tot, 6),
            "H_bethe": round(h_tot, 6), "bp_w_sum": round(w_sum, 6),
            "ballot_slack": round(w_sum - float(m_min_strict_ballot(horizon_l)), 6),
            "x0_sat": round(_sat(0), 6), "x_mid_sat": round(_sat(horizon_l // 2), 6),
            "x_late_sat": round(_sat(max(0, horizon_l - 2)), 6),
            "neg1_overlap": round(sum(map(_sat, range(horizon_l + 1))) / float(horizon_l + 1), 6),
        }

    res = _run_with_damp(damping)
    if (not bool(res["converged"])) and fallback_damping != damping:
        res2 = _run_with_damp(fallback_damping)
        if bool(res2["converged"]) or float(res2["msg_delta"]) < float(res["msg_delta"]):  # type: ignore[arg-type]
            return res2
    return res


def verify_clause_entropy_and_tree_controls() -> Dict[str, object]:
    """Verify exact closed-form clause entropy, acyclic `C_L` Bethe `Z`, and 1-step adder tree."""
    def _cl_err(ps: Tuple[float, ...]) -> float:
        r = len(ps)
        _, h_cl = _clause_entropy_exact(ps)
        raw = tuple(map(lambda m: reduce(lambda a, i: a * (ps[i] if ((m >> i) & 1) else (1.0 - ps[i])), range(r), 1.0), range((1 << r) - 1)))
        s = sum(raw)
        return abs(h_cl + sum(map(lambda w: _safe_xlogx(w / s), raw)))

    max_cl_err = max(map(_cl_err, ((0.2, 0.7), (0.3, 0.5, 0.8), (0.1, 0.4, 0.6, 0.9), (0.9999, 0.9998, 0.9997))))

    def _chk_chain(lb: Tuple[int, float]) -> float:
        hl, beta = lb
        exact_z = sum(map(lambda m: (math.exp(beta * sum(map(lambda t: (m >> t) & 1, range(hl)))) if all(map(lambda t: sum(map(lambda j: (m >> j) & 1, range(t + 1))) >= m_min_strict_ballot(t + 1), range(hl))) else 0.0), range(1 << hl)))
        ok_b, _, u_b, h_b = _ballot_chain_bp(tuple(map(lambda _t: 0.5, range(hl))), (0,) + tuple(map(m_min_strict_ballot, range(1, hl + 1))), hl, beta)
        return 1.0 if not ok_b else abs(math.exp(h_b - u_b) - exact_z) / max(1.0, exact_z)

    max_chain_err = max(map(_chk_chain, ((6, 0.0), (6, 1.0), (8, 0.0), (8, 1.0), (10, 0.0))))
    gates_a: List[_GateFactor] = []
    names_a: List[str] = []
    _al = lambda nm: (names_a.append(nm), len(names_a) - 1)[1]
    a_vs, b_vs = tuple(map(lambda i: _al(f"a_{i}"), range(4))), tuple(map(lambda i: _al(f"b_{i}"), range(4)))
    _add_ripple_adder_fg(gates_a, _al, "t", 5, a_vs + (None,), b_vs + (None,), (0,) * 5, 0, 0)
    fg_tree = {"a_val": 3, "c_val": 1, "bits_b": 4, "horizon_l": 1, "dyadic_shell": False, "excise_x0": (), "active_poles": (), "add_v2_runs": False, "beta_w": 0.0, "widths": (4, 5), "var_names": tuple(names_a), "n_vars": len(names_a), "x_vars": (a_vs, b_vs), "w_indices": (a_vs[0],), "fixed": {}, "gates": tuple(gates_a), "clauses": (), "m_los": (0, 0), "m_his": (0, 1)}
    res_tree = run_damped_loopy_bp_and_bethe(fg_tree, damping=0.5, max_iters=60, init_mode="uniform", use_ballot_chain=False)
    adder_err = abs(float(res_tree["log2_Z_bethe"]) - 8.0)  # type: ignore[arg-type]
    return {"max_clause_ent_err": max_cl_err, "max_chain_rel_z_err": max_chain_err, "adder_tree_log2_z_err": adder_err, "adder_tree_log2_z": res_tree["log2_Z_bethe"], "exact_viols": int(max_cl_err > 1e-8) + int(max_chain_err > 1e-7) + int(adder_err > 1e-6)}


# APAF Bioinformatics | factor_graph_bp_ops.py | Approved | 2026-12-22
