"""Zero-loop pure-stdlib oriented-matroid sign elimination & Boolean-complementary propagation.

AST-auditable zero-loop, zero-comprehension, Python 3.9.6-safe (`bin().count("1")`,
no `slots=True`), using exact arbitrary-precision Python `int` arithmetic only.
"""

from __future__ import annotations

from functools import reduce
from itertools import chain, combinations
import math
from typing import Dict, List, Sequence, Tuple

from .bit_polytope_cuts_ops import assign_bit_polytope_orbit

from .overnight_common import IntIneq, SparseIntRow, gcd_seq as _gcd_seq, sign_int as _sign_int

__all__ = (
    "las_vergnas_sign_eliminate",
    "poly_to_exact_int_rows",
    "run_om_complementary_branch_search",
    "run_om_complementary_prop",
    "run_om_failed_sign_probe",
    "run_row_sign_elimination_audit",
    "sign_vector_orthogonal",
    "verify_full_adder_k2_row_sign_collapse",
    "verify_orbit_satisfies_cocircuits",
)


def _normalise_int_ineq(terms: Sequence[Tuple[int, int]], rhs: int) -> IntIneq:
    acc: Dict[int, int] = {}
    reduce(lambda _u, cv: acc.__setitem__(cv[0], acc.get(cv[0], 0) + int(cv[1])), terms, None)
    nz = tuple(sorted(filter(lambda kv: kv[1] != 0, acc.items()), key=lambda kv: kv[0]))
    if not nz:
        return ((), int(rhs))
    g = _gcd_seq(tuple(map(lambda kv: kv[1], nz)))
    if g > 1:
        nz = tuple(map(lambda kv: (kv[0], kv[1] // g), nz))
        rhs_n = int(rhs) // g if (int(rhs) >= 0 or (int(rhs) % g == 0)) else (int(rhs) // g)
        # Floor division `rhs // g` is exact lower/tighter valid integer RHS for `g * lhs <= rhs`.
        return (nz, rhs_n)
    return (nz, int(rhs))


def sign_vector_orthogonal(x_sig: Sequence[int], y_sig: Sequence[int]) -> bool:
    """Exact oriented-matroid orthogonality: product support is empty or contains both `+1` and `-1`."""
    prods = tuple(filter(lambda p: p != 0, map(lambda ab: _sign_int(ab[0]) * _sign_int(ab[1]), zip(x_sig, y_sig))))
    if not prods:
        return True
    return (1 in prods) and (-1 in prods)


def las_vergnas_sign_eliminate(
    y1: Tuple[int, ...],
    y2: Tuple[int, ...],
    elem_e: int,
) -> Tuple[Tuple[int, ...], int]:
    """Compute sign-vector elimination `elim(y1, y2, e)`, marking opposite signs as `+2` (ambiguous)."""
    if len(y1) != len(y2) or y1[elem_e] * y2[elem_e] != -1:
        return (y1, 0)

    def _coord(i: int) -> int:
        if i == elem_e:
            return 0
        a, b = _sign_int(y1[i]), _sign_int(y2[i])
        if a == 0:
            return b
        if b == 0 or a == b:
            return a
        return 2

    out = tuple(map(_coord, range(len(y1))))
    return (out, sum(map(lambda v: int(v == 2), out)))


def poly_to_exact_int_rows(
    poly: Dict[str, object],
) -> Tuple[Tuple[IntIneq, ...], Tuple[IntIneq, ...]]:
    """Convert polytope float-represented exact integer rows to canonical sparse `int` tuples."""
    eq_rows = poly["eq_rows"]  # type: ignore[assignment]
    ub_rows = poly["ub_rows"]  # type: ignore[assignment]

    def _conv(row: Tuple[Sequence[Tuple[int, float]], float]) -> IntIneq:
        return _normalise_int_ineq(tuple(map(lambda tv: (tv[0], int(round(tv[1]))), row[0])), int(round(row[1])))

    return (tuple(map(_conv, eq_rows)), tuple(map(_conv, ub_rows)))


def verify_full_adder_k2_row_sign_collapse() -> Dict[str, object]:
    """Prove `K2`: raw row signs pass invalid `(1,1,1,0,1)` and `(1,1,0,1,1)` while `QQ` cocircuits kill them."""
    # Variables: (a, b, k, s, kp) with full-adder eq `a + b + k - s - 2 kp = 0`.
    raw_eq_sig = (1, 1, 1, -1, -1)

    def _fa_facets_ok(tup: Tuple[int, int, int, int, int]) -> bool:
        a, b, k, s, kp = tup
        return (
            kp - a - b <= 0 and kp - a - k <= 0 and kp - b - k <= 0
            and a + b - 1 - kp <= 0 and a + k - 1 - kp <= 0 and b + k - 1 - kp <= 0
        )

    def _qq_cocirc_ok(tup: Tuple[int, int, int, int, int]) -> bool:
        a, b, k, s, kp = tup
        ua, ub, uk, ukp = 1 - a, 1 - b, 1 - k, 1 - kp
        # Derived exact QQ cocircuits in {x, u = 1 - x} coordinates:
        # (1) `1 - u_a - u_b - u_k - s + 2 u_{k'} == 0`
        # (2) `2 k' + u_a + u_b - s - 1 == 0` -> actually `a + b + k - s - 2 kp == 0`
        return (1 - ua - ub - uk - s + 2 * ukp == 0) and (a + b + k - s - 2 * kp == 0)

    valid_8 = tuple(
        map(
            lambda m: ((m >> 2) & 1, (m >> 1) & 1, m & 1, (((m >> 2) & 1) + ((m >> 1) & 1) + (m & 1)) & 1, (((m >> 2) & 1) + ((m >> 1) & 1) + (m & 1)) >> 1),
            range(8),
        )
    )
    invalid_2 = ((1, 1, 1, 0, 1), (1, 1, 0, 1, 1))
    valid_viols = sum(map(lambda t: int(not (_fa_facets_ok(t) and _qq_cocirc_ok(t))), valid_8))
    raw_sign_leaks = sum(
        map(lambda t: int(_fa_facets_ok(t) and sign_vector_orthogonal(raw_eq_sig, tuple(map(lambda v: 1 if v else 0, t)))), invalid_2)
    )
    qq_killed = sum(map(lambda t: int(not _qq_cocirc_ok(t)), invalid_2))
    return {
        "n_valid_tuples": len(valid_8),
        "valid_viols": valid_viols,
        "n_invalid_tested": len(invalid_2),
        "raw_sign_leaks": raw_sign_leaks,
        "qq_cocirc_killed": qq_killed,
        "k2_confirmed": (valid_viols == 0 and raw_sign_leaks == 2 and qq_killed == 2),
    }


def _row_to_dense_sig(row: IntIneq, cols: Tuple[int, ...]) -> Tuple[int, ...]:
    rmap = dict(row[0])
    return tuple(map(lambda c: _sign_int(rmap.get(c, 0)), cols))


def _fm_combine_pair(r1: IntIneq, r2: IntIneq, wire: int) -> IntIneq:
    d1, d2 = dict(r1[0]), dict(r2[0])
    c1, c2 = d1[wire], d2[wire]
    if c1 < 0:
        d1, d2, r1, r2, c1, c2 = d2, d1, r2, r1, c2, c1
    # c1 > 0, c2 < 0 -> scale r1 by |c2|, r2 by c1 and add.
    m1, m2 = -c2, c1
    merged: Dict[int, int] = {}
    reduce(lambda _u, kv: merged.__setitem__(kv[0], merged.get(kv[0], 0) + m1 * kv[1]), d1.items(), None)
    reduce(lambda _u, kv: merged.__setitem__(kv[0], merged.get(kv[0], 0) + m2 * kv[1]), d2.items(), None)
    merged.pop(wire, None)
    return _normalise_int_ineq(tuple(merged.items()), m1 * r1[1] + m2 * r2[1])


def run_row_sign_elimination_audit(
    poly: Dict[str, object],
    max_elim_wires: int = 16,
    max_rows_cap: int = 450,
) -> Dict[str, object]:
    """Level 1 (`OM-FM`): Compare magnitude-stripped Las Vergnas elim vs exact int FM carry elim."""
    names: Tuple[str, ...] = poly["var_names"]  # type: ignore[assignment]
    eq_int, ub_int = poly_to_exact_int_rows(poly)
    ineqs_init: List[IntIneq] = list(ub_int)
    reduce(
        lambda _u, r: ineqs_init.extend((r, (tuple(map(lambda kv: (kv[0], -kv[1]), r[0])), -r[1]))),
        eq_int,
        None,
    )
    carry_wires = tuple(filter(lambda i: "_k_" in names[i], range(len(names))))[:max_elim_wires]

    def _elim_one(state: Tuple[Tuple[IntIneq, ...], int, int, int, int, int], wire: int) -> Tuple[Tuple[IntIneq, ...], int, int, int, int, int]:
        rows, raw_pairs, raw_ambig, ex_derived, ex_max_bits, ex_conf = state
        pos_r = tuple(filter(lambda r: dict(r[0]).get(wire, 0) > 0, rows))
        neg_r = tuple(filter(lambda r: dict(r[0]).get(wire, 0) < 0, rows))
        keep_r = tuple(filter(lambda r: dict(r[0]).get(wire, 0) == 0, rows))
        if not pos_r or not neg_r:
            return (keep_r, raw_pairs, raw_ambig, ex_derived, ex_max_bits, ex_conf)
        # Raw sign-vector elimination count on capped pairs.
        pair_list = tuple(chain.from_iterable(map(lambda pr: map(lambda nr: (pr, nr), neg_r[:8]), pos_r[:8])))[:40]

        def _raw_pair_ambig(pq: Tuple[IntIneq, IntIneq]) -> int:
            cols = tuple(sorted(frozenset(map(lambda kv: kv[0], pq[0][0])) | frozenset(map(lambda kv: kv[0], pq[1][0]))))
            w_idx = cols.index(wire)
            _, n_amb = las_vergnas_sign_eliminate(_row_to_dense_sig(pq[0], cols), _row_to_dense_sig(pq[1], cols), w_idx)
            return n_amb

        add_amb = sum(map(_raw_pair_ambig, pair_list))
        # Exact integer FM combination (keep bounded support <= 14 to stay polynomial).
        comb_raw = tuple(map(lambda pq: _fm_combine_pair(pq[0], pq[1], wire), pair_list))
        new_conf = sum(map(lambda r: int((not r[0]) and r[1] < 0), comb_raw))
        valid_new = tuple(filter(lambda r: 0 < len(r[0]) <= 14, comb_raw))
        mb = max(map(lambda r: max(map(lambda kv: abs(kv[1]).bit_length(), r[0]), default=0), valid_new), default=0)
        dedup = tuple(sorted(frozenset(keep_r + valid_new)))[:max_rows_cap]
        return (dedup, raw_pairs + len(pair_list), raw_ambig + add_amb, ex_derived + len(valid_new), max(ex_max_bits, mb), ex_conf + new_conf)

    _, rp, ra, ed, emb, ec = reduce(_elim_one, carry_wires, (tuple(ineqs_init[:max_rows_cap]), 0, 0, 0, 0, 0))
    return {
        "n_wires_eliminated": len(carry_wires),
        "raw_pairs_checked": rp,
        "raw_ambiguous_coords": ra,
        "raw_mean_ambig_per_pair": round(float(ra) / float(max(1, rp)), 4),
        "exact_derived_rows": ed,
        "exact_max_coeff_bits": emb,
        "exact_pos_conflicts": ec,
    }


def _classify_ineq_sources(
    eq_int: Sequence[IntIneq],
    ub_int: Sequence[IntIneq],
    extra_ub_int: Sequence[IntIneq],
    w_set: frozenset,
) -> Tuple[Tuple[IntIneq, ...], Tuple[str, ...]]:
    eq_fwd = tuple(eq_int)
    eq_rev = tuple(map(lambda r: (tuple(map(lambda kv: (kv[0], -kv[1]), r[0])), -r[1]), eq_int))
    eq_tags = ("adder",) * (len(eq_fwd) + len(eq_rev))
    ub_tags = tuple(
        map(
            lambda r: "ballot" if (bool(r[0]) and all(map(lambda kv: kv[0] in w_set and kv[1] < 0, r[0]))) else "adder",
            ub_int,
        )
    )
    ex_tags = ("cocircuit",) * len(extra_ub_int)
    return (eq_fwd + eq_rev + tuple(ub_int) + tuple(extra_ub_int), eq_tags + ub_tags + ex_tags)


def run_om_complementary_prop(
    eq_int: Sequence[IntIneq],
    ub_int: Sequence[IntIneq],
    n_vars: int,
    init_assign: Dict[int, int],
    extra_ub_int: Sequence[IntIneq] = (),
    w_set: frozenset = frozenset(),
    max_passes: int = 80,
) -> Dict[str, object]:
    """Level 2a (`OM-Prop`): exact integer Boolean-complementary sign propagation on `{0, 1}^n`."""
    all_rows, row_tags = _classify_ineq_sources(eq_int, ub_int, extra_ub_int, w_set)
    n_rows = len(all_rows)
    assign: Dict[int, int] = dict(init_assign)
    # Build sparse variable -> row adjacency list once.
    v_rows: List[List[int]] = list(map(lambda _i: [], range(n_vars)))
    reduce(
        lambda _u, ri: reduce(lambda _u2, kv: v_rows[kv[0]].append(ri), all_rows[ri][0], None),
        range(n_rows),
        None,
    )
    dirty_init = tuple(range(n_rows))

    def _pass(state: Tuple[str, str, int, Tuple[int, ...], bool], _p: int) -> Tuple[str, str, int, Tuple[int, ...], bool]:
        st, csrc, n_p, dirty, done = state
        if done or st != "OPEN":
            return state
        new_fixed: List[int] = []
        conflict = [False, "none"]

        def _chk_row(_u: None, ri: int) -> None:
            if conflict[0]:
                return None
            terms, rhs = all_rows[ri]
            if not terms:
                if rhs < 0:
                    conflict[0], conflict[1] = True, row_tags[ri]
                return None
            min_lhs = sum(
                map(
                    lambda kv: (kv[1] * assign[kv[0]]) if (kv[0] in assign) else (kv[1] if kv[1] < 0 else 0),
                    terms,
                )
            )
            if min_lhs > rhs:
                conflict[0], conflict[1] = True, row_tags[ri]
                return None
            slack = rhs - min_lhs

            def _force(_u2: None, kv: Tuple[int, int]) -> None:
                v_i, c_i = kv
                if (v_i in assign) or (abs(c_i) <= slack):
                    return None
                assign[v_i] = 0 if c_i > 0 else 1
                new_fixed.append(v_i)
                return None

            reduce(_force, terms, None)
            return None

        reduce(_chk_row, dirty, None)
        if conflict[0]:
            return ("CONFLICT", str(conflict[1]), n_p + 1, (), True)
        if not new_fixed:
            all_sat = len(assign) >= n_vars
            return ("SAT" if all_sat else "OPEN", "none", n_p + 1, (), True)
        nxt_dirty = tuple(sorted(frozenset(chain.from_iterable(map(lambda v: v_rows[v], new_fixed)))))
        return ("OPEN", "none", n_p + 1, nxt_dirty, False)

    st_f, csrc_f, passes_f, _, _ = reduce(_pass, range(max_passes), ("OPEN", "none", 0, dirty_init, False))
    return {
        "status": st_f,
        "conflict_source": csrc_f,
        "n_fixed": len(assign),
        "assign": assign,
        "passes": passes_f,
    }


def _prop_compiled(
    all_rows: Tuple[IntIneq, ...],
    row_tags: Tuple[str, ...],
    v_rows: Tuple[Tuple[int, ...], ...],
    n_vars: int,
    init_assign: Dict[int, int],
    max_passes: int = 80,
) -> Tuple[str, str, Dict[int, int]]:
    assign: Dict[int, int] = dict(init_assign)
    # Only scan rows touching fixed variables (plus all empty/unit rows) after root pass.
    dirty_init = tuple(range(len(all_rows)))

    def _pass(state: Tuple[str, str, Tuple[int, ...], bool], _p: int) -> Tuple[str, str, Tuple[int, ...], bool]:
        st, csrc, dirty, done = state
        if done or st != "OPEN":
            return state
        new_fixed: List[int] = []
        conflict = [False, "none"]

        def _chk(_u: None, ri: int) -> None:
            if conflict[0]:
                return None
            terms, rhs = all_rows[ri]
            min_lhs = sum(
                map(
                    lambda kv: (kv[1] * assign[kv[0]]) if (kv[0] in assign) else (kv[1] if kv[1] < 0 else 0),
                    terms,
                )
            )
            if min_lhs > rhs:
                conflict[0], conflict[1] = True, row_tags[ri]
                return None
            slack = rhs - min_lhs
            reduce(
                lambda _u2, kv: (assign.__setitem__(kv[0], 0 if kv[1] > 0 else 1), new_fixed.append(kv[0])) and None
                if ((kv[0] not in assign) and abs(kv[1]) > slack) else None,
                terms,
                None,
            )
            return None

        reduce(_chk, dirty, None)
        if conflict[0]:
            return ("CONFLICT", str(conflict[1]), (), True)
        if not new_fixed:
            return ("OPEN", "none", (), True)
        nxt_d = tuple(sorted(frozenset(chain.from_iterable(map(lambda v: v_rows[v], new_fixed)))))
        return ("OPEN", "none", nxt_d, False)

    st_f, csrc_f, _, _ = reduce(_pass, range(max_passes), ("OPEN", "none", dirty_init, False))
    return (st_f, csrc_f, assign)


def _compile_system(
    eq_int: Sequence[IntIneq],
    ub_int: Sequence[IntIneq],
    n_vars: int,
    extra_ub_int: Sequence[IntIneq],
    w_set: frozenset,
) -> Tuple[Tuple[IntIneq, ...], Tuple[str, ...], Tuple[Tuple[int, ...], ...]]:
    all_rows, row_tags = _classify_ineq_sources(eq_int, ub_int, extra_ub_int, w_set)
    v_lists: List[List[int]] = list(map(lambda _i: [], range(n_vars)))
    reduce(
        lambda _u, ri: reduce(lambda _u2, kv: v_lists[kv[0]].append(ri), all_rows[ri][0], None),
        range(len(all_rows)),
        None,
    )
    return (all_rows, row_tags, tuple(map(tuple, v_lists)))


def run_om_failed_sign_probe(
    eq_int: Sequence[IntIneq],
    ub_int: Sequence[IntIneq],
    n_vars: int,
    target_vars: Sequence[int],
    extra_ub_int: Sequence[IntIneq] = (),
    w_set: frozenset = frozenset(),
    max_probe_vars: int = 24,
) -> Dict[str, object]:
    """Level 2b (`OM-FL`): 1-step failed-sign probing on open target wires after `OM-Prop`."""
    all_rows, row_tags, v_rows = _compile_system(eq_int, ub_int, n_vars, extra_ub_int, w_set)
    st0, csrc0, assn0 = _prop_compiled(all_rows, row_tags, v_rows, n_vars, {}, max_passes=400)
    if st0 == "CONFLICT":
        return {"fl_status": "CONFLICT", "conflict_source": csrc0, "root_fixed": len(assn0), "fl_fixed": len(assn0), "fl_new_forced": 0, "assign": assn0}
    open_t = tuple(filter(lambda v: v not in assn0, target_vars))[:max_probe_vars]

    def _probe(acc: Tuple[Dict[int, int], int, bool, str], v: int) -> Tuple[Dict[int, int], int, bool, str]:
        cur_a, n_new, bad, csrc = acc
        if bad or (v in cur_a):
            return acc
        s0, cs0, _ = _prop_compiled(all_rows, row_tags, v_rows, n_vars, {**cur_a, v: 0}, max_passes=400)
        s1, cs1, _ = _prop_compiled(all_rows, row_tags, v_rows, n_vars, {**cur_a, v: 1}, max_passes=400)
        if s0 == "CONFLICT" and s1 == "CONFLICT":
            return (cur_a, n_new, True, cs0 if cs0 in ("ballot", "cocircuit") else cs1)
        if s0 == "CONFLICT":
            _, _, na = _prop_compiled(all_rows, row_tags, v_rows, n_vars, {**cur_a, v: 1}, max_passes=400)
            return (na, n_new + 1, False, csrc)
        if s1 == "CONFLICT":
            _, _, na = _prop_compiled(all_rows, row_tags, v_rows, n_vars, {**cur_a, v: 0}, max_passes=400)
            return (na, n_new + 1, False, csrc)
        return acc

    af, n_new_f, bad_f, csrc_f = reduce(_probe, open_t, (assn0, 0, False, "none"))
    return {
        "fl_status": "CONFLICT" if bad_f else ("SAT" if len(af) >= n_vars else "OPEN"),
        "conflict_source": csrc_f,
        "root_fixed": len(assn0),
        "fl_fixed": len(af),
        "fl_new_forced": n_new_f,
        "assign": af,
    }


def _branch_order_solve(
    all_rows: Tuple[IntIneq, ...],
    row_tags: Tuple[str, ...],
    v_rows: Tuple[Tuple[int, ...], ...],
    n_vars: int,
    root_assign: Dict[int, int],
    order_vars: Tuple[int, ...],
    max_nodes: int,
) -> Dict[str, object]:
    eff_passes = max(400, n_vars // 4 + 64)
    st0, csrc0, assn0 = _prop_compiled(all_rows, row_tags, v_rows, n_vars, root_assign, max_passes=eff_passes)
    if st0 == "CONFLICT":
        return {"status": "UNSAT", "decisions": 0, "conflicts": 1, "ballot_conflict_ratio": float(int(csrc0 in ("ballot", "cocircuit"))), "ballot_conflicts": int(csrc0 == "ballot"), "cocirc_conflicts": int(csrc0 == "cocircuit"), "max_depth": 0, "capped": False}
    if len(assn0) >= n_vars:
        return {"status": "SAT", "decisions": 0, "conflicts": 0, "ballot_conflict_ratio": 0.0, "ballot_conflicts": 0, "cocirc_conflicts": 0, "max_depth": 0, "capped": False}

    def _tick(
        state: Tuple[Tuple[Tuple[Dict[int, int], int], ...], int, int, int, int, int, str, bool],
        _i: int,
    ) -> Tuple[Tuple[Tuple[Dict[int, int], int], ...], int, int, int, int, int, str, bool]:
        stk, dec, conf, b_conf, c_conf, max_d, status, done = state
        if done:
            return state
        if not stk:
            return (stk, dec, conf, b_conf, c_conf, max_d, "UNSAT", True)
        if dec >= max_nodes:
            return (stk, dec, conf, b_conf, c_conf, max_d, "CAP", True)
        (cur_a, dep), rest = stk[-1], stk[:-1]
        st, csrc, na = _prop_compiled(all_rows, row_tags, v_rows, n_vars, cur_a, max_passes=eff_passes)
        if st == "CONFLICT":
            return (rest, dec, conf + 1, b_conf + int(csrc == "ballot"), c_conf + int(csrc == "cocircuit"), max(max_d, dep), status, False)
        if len(na) >= n_vars:
            return (rest, dec, conf, b_conf, c_conf, max(max_d, dep), "SAT", True)
        nxt_v = next(filter(lambda v: v not in na, order_vars), None)
        if nxt_v is None:
            nxt_v = next(filter(lambda v: v not in na, range(n_vars)), None)
        if nxt_v is None:
            return (rest, dec, conf, b_conf, c_conf, max(max_d, dep), "SAT", True)
        return (rest + (({**na, nxt_v: 0}, dep + 1), ({**na, nxt_v: 1}, dep + 1)), dec + 1, conf, b_conf, c_conf, max(max_d, dep + 1), status, False)

    _, dec_f, conf_f, bc_f, cc_f, md_f, st_f, done_f = reduce(
        _tick,
        range(max_nodes * 3 + 8),
        (((assn0, 0),), 0, 0, 0, 0, 0, "OPEN", False),
    )
    eff_st = st_f if done_f else "CAP"
    return {
        "status": eff_st,
        "decisions": dec_f,
        "conflicts": conf_f,
        "ballot_conflict_ratio": round(float(bc_f + cc_f) / float(max(1, conf_f)), 4),
        "ballot_conflicts": bc_f,
        "cocirc_conflicts": cc_f,
        "max_depth": md_f,
        "capped": (eff_st == "CAP"),
    }


def run_om_complementary_branch_search(
    poly: Dict[str, object],
    extra_ub_int: Sequence[IntIneq] = (),
    phantom_core_vars: Sequence[int] = (),
    max_nodes: int = 2048,
    max_backdoor_b: int = 7,
) -> Dict[str, object]:
    """Level 3 (`OM-Branch`): complementary-sign elimination tree and exact sign backdoor ratio."""
    n_vars = int(poly["n_vars"])  # type: ignore[arg-type]
    bits_b = int(poly["bits_b"])  # type: ignore[arg-type]
    dyadic = bool(poly.get("dyadic_shell", False))
    x_vars: Tuple[Tuple[int, ...], ...] = poly["x_vars"]  # type: ignore[assignment]
    w_idx: Tuple[int, ...] = poly["w_indices"]  # type: ignore[assignment]
    w_set = frozenset(w_idx)
    eq_int, ub_int = poly_to_exact_int_rows(poly)
    all_rows, row_tags, v_rows = _compile_system(eq_int, ub_int, n_vars, extra_ub_int, w_set)
    top_i = bits_b - 1 if dyadic else bits_b
    free_in = tuple(map(lambda i: x_vars[0][i], range(1, max(1, top_i))))
    p_core = tuple(filter(lambda v: v not in free_in, phantom_core_vars))
    ord_lsb = free_in + p_core
    ord_msb = tuple(reversed(free_in)) + p_core
    ord_ph = tuple(sorted(frozenset(phantom_core_vars))) + tuple(filter(lambda v: v not in phantom_core_vars, reversed(free_in)))
    eff_p = max(400, n_vars // 4 + 64)
    st_r, cs_r, a_r = _prop_compiled(all_rows, row_tags, v_rows, n_vars, {}, max_passes=eff_p)
    fl_res = run_om_failed_sign_probe(eq_int, ub_int, n_vars, tuple(reversed(free_in)) + p_core, extra_ub_int=extra_ub_int, w_set=w_set)
    b_lsb = _branch_order_solve(all_rows, row_tags, v_rows, n_vars, {}, ord_lsb, max_nodes)
    b_msb = _branch_order_solve(all_rows, row_tags, v_rows, n_vars, {}, ord_msb, max_nodes)
    b_ph = _branch_order_solve(all_rows, row_tags, v_rows, n_vars, {}, ord_ph, max_nodes)
    out: Dict[str, object] = {
        "n_free_input_bits": len(free_in),
        "om_prop_root_status": st_r,
        "om_prop_root_conflict_src": cs_r,
        "om_prop_root_fixed": len(a_r),
        "om_fl_status": fl_res["fl_status"],
        "om_fl_new_forced": fl_res["fl_new_forced"],
        "branch_lsb": b_lsb,
        "branch_msb": b_msb,
        "branch_phantom_core": b_ph,
        "min_sign_backdoor": None,
        "backdoor_ratio": None,
    }
    if bits_b <= max_backdoor_b and (b_lsb["status"] == "UNSAT" or b_msb["status"] == "UNSAT"):
        def _is_bd(sub: Tuple[int, ...]) -> bool:
            return all(
                map(
                    lambda mask: _prop_compiled(
                        all_rows,
                        row_tags,
                        v_rows,
                        n_vars,
                        dict(map(lambda i: (sub[i], (mask >> i) & 1), range(len(sub)))),
                        max_passes=eff_p,
                    )[0] == "CONFLICT",
                    range(1 << len(sub)),
                )
            )

        def _find_k(best: object, k: int) -> object:
            if best is not None:
                return best
            if k == 0:
                return 0 if st_r == "CONFLICT" else None
            if math.comb(len(free_in), k) * (1 << k) > 512:
                return None
            return k if any(map(_is_bd, combinations(free_in, k))) else None

        bd_k = reduce(_find_k, range(len(free_in) + 1), None)
        out["min_sign_backdoor"] = bd_k
        out["backdoor_ratio"] = round(float(bd_k) / float(max(1, len(free_in))), 4) if isinstance(bd_k, int) else None
    return out


def verify_orbit_satisfies_cocircuits(
    poly: Dict[str, object],
    extra_ub_int: Sequence[IntIneq],
    a_val: int,
    c_val: int,
    x0: int,
) -> int:
    """Certify 0 violations across all polytope rows AND derived exact cocircuit inequalities on orbit `x0`."""
    vals = assign_bit_polytope_orbit(poly, a_val, c_val, x0)
    eq_int, ub_int = poly_to_exact_int_rows(poly)
    v_eq = sum(map(lambda r: int(sum(map(lambda kv: kv[1] * vals[kv[0]], r[0])) != r[1]), eq_int))
    v_ub = sum(map(lambda r: int(sum(map(lambda kv: kv[1] * vals[kv[0]], r[0])) > r[1]), ub_int))
    v_ex = sum(map(lambda r: int(sum(map(lambda kv: kv[1] * vals[kv[0]], r[0])) > r[1]), extra_ub_int))
    return v_eq + v_ub + v_ex


# APAF Bioinformatics | sign_elim_ops.py | Approved | 2026-12-22
