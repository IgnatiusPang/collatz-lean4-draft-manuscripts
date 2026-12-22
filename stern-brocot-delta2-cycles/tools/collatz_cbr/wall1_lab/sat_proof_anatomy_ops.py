"""Pure-stdlib zero-loop primitives for Tseitin clause tagging, proof-logging CDCL, and Res_k.

AST-auditable zero-loop, Python 3.9.6-safe (no `slots=True`, no `int.bit_count()`).
Runs identically on `/usr/bin/python3` and `.venv/bin/python`.
"""

from __future__ import annotations

from collections import deque
from functools import reduce
from itertools import chain
import re
import statistics
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

from .overnight_common import Clause

ProofNode = Tuple[int, int, int, Clause]

_RE_X = re.compile(r"^x_(\d+)_(\d+)$")
_RE_ADD = re.compile(r"^[mdf](\d+)_[sk]_(\d+)$")
_RE_CNT = re.compile(r"^cnt_(\d+)_(\d+)$")

__all__ = (
    "ProofNode",
    "run_bounded_width_resolution",
    "run_proof_logging_cdcl",
    "simplify_cnf_by_up",
    "tag_tseitin_cnf_clauses",
    "verify_model_satisfies_clauses",
    "verify_resolution_proof_dag",
)


def _parse_var_meta(name: str) -> Tuple[str, int, int]:
    """Return `(kind, step_t, bit_i)` for a Tseitin variable name."""
    mx = _RE_X.match(name)
    if mx is not None:
        return ("x", int(mx.group(1)), int(mx.group(2)))
    ma = _RE_ADD.match(name)
    if ma is not None:
        return ("add", int(ma.group(1)), int(ma.group(2)))
    mc = _RE_CNT.match(name)
    if mc is not None:
        return ("cnt", int(mc.group(1)), -1)
    return ("other", -1, -1)


def tag_tseitin_cnf_clauses(cnf_obj: Dict[str, object]) -> Tuple[Dict[str, object], ...]:
    """Assign deterministic semantic gate/group tags 1-to-1 with `cnf_obj["clauses"]`."""
    var_names: Tuple[str, ...] = cnf_obj["var_names"]  # type: ignore[assignment]
    clauses: Tuple[Clause, ...] = cnf_obj["clauses"]  # type: ignore[assignment]
    bits_b = int(cnf_obj["bits_b"])  # type: ignore[arg-type]
    dyadic = bool(cnf_obj.get("dyadic_shell", False))
    parsed = tuple(map(_parse_var_meta, var_names))

    def _tag_one(idx_cl: Tuple[int, Clause]) -> Dict[str, object]:
        idx, cl = idx_cl
        metas = tuple(map(lambda lt: parsed[abs(lt) - 1], cl))
        kinds = frozenset(map(lambda m: m[0], metas))
        steps = tuple(filter(lambda t: t >= 0, map(lambda m: m[1], metas)))
        bits = tuple(filter(lambda b: b >= 0, map(lambda m: m[2], metas)))
        min_t = min(steps) if steps else -1
        max_t = max(steps) if steps else -1
        max_bi = max(bits) if bits else -1
        all_x0 = bool(cl) and all(map(lambda m: m[0] == "x" and m[1] == 0, metas))
        all_wt_neg = len(cl) >= 2 and all(map(lambda lt_m: lt_m[0] < 0 and lt_m[1][0] == "x" and lt_m[1][2] == 0, zip(cl, metas)))
        if all_x0:
            if len(cl) == 1:
                lt0 = cl[0]
                bi0 = metas[0][2]
                if lt0 > 0 and bi0 == 0:
                    gtype, gkey = "input_lsb", ("input_lsb", 0)
                elif lt0 < 0 and bi0 >= bits_b:
                    gtype, gkey = "input_msb_zero", ("input_msb_zero", 0)
                elif lt0 > 0 and dyadic and bi0 == bits_b - 1:
                    gtype, gkey = "input_dyadic_msb", ("input_dyadic_msb", 0)
                else:
                    gtype, gkey = "input_excise", ("input_excise", 0)
            else:
                gtype, gkey = "input_excise", ("input_excise", 0)
        elif all_wt_neg:
            gtype, gkey = "v2_run", ("v2_run", min_t)
        elif "cnt" in kinds:
            cnt_ts = tuple(map(lambda m: m[1], filter(lambda m: m[0] == "cnt", metas)))
            t_b = max(cnt_ts) if cnt_ts else max_t
            gtype, gkey = "ballot", ("ballot", t_b)
        elif "add" in kinds:
            add_ts = tuple(map(lambda m: m[1], filter(lambda m: m[0] == "add", metas)))
            t_a = min(add_ts) if add_ts else min_t
            has_next_x = any(map(lambda m: m[0] == "x" and m[1] == t_a + 1, metas))
            if has_next_x:
                gtype, gkey = "mux", ("mux", t_a)
            else:
                gtype, gkey = "adder", ("adder", t_a)
        elif "x" in kinds and len(steps) >= 1:
            gtype, gkey = "mux", ("mux", max(0, min_t))
        else:
            gtype, gkey = "other", ("other", max(0, min_t))
        return {
            "clause_idx": idx,
            "gate_type": gtype,
            "group_key": gkey,
            "step_min": min_t,
            "step_max": max_t,
            "step_t": gkey[1],
            "max_bit_i": max_bi,
            "is_msb_trunc": gtype == "input_msb_zero",
        }

    return tuple(map(_tag_one, enumerate(clauses)))


def verify_model_satisfies_clauses(clauses: Sequence[Clause], model: Dict[int, int]) -> int:
    """Return count of unsatisfied clauses under `model` (0 means verified SAT)."""
    return sum(
        map(
            lambda cl: int(
                not any(
                    map(
                        lambda lt: (model.get(abs(lt), 0) == 1) if lt > 0 else (model.get(abs(lt), 0) == 0),
                        cl,
                    )
                )
            ),
            clauses,
        )
    )


def _scan_clause_up(
    cl: Clause,
    ci: int,
    assn: Dict[int, int],
    trail: List[int],
    lvls: Dict[int, int],
    reasons: Dict[int, Optional[int]],
    cur_lvl: int,
) -> Optional[int]:
    sat = False
    unass: Optional[int] = None
    n_unass = 0

    def _visit(_u: None, lt: int) -> None:
        nonlocal sat, unass, n_unass
        v = abs(lt)
        if v in assn:
            if assn[v] == int(lt > 0):
                sat = True
        else:
            unass = lt
            n_unass += 1
        return None

    reduce(_visit, cl, None)
    if sat:
        return None
    if n_unass == 0:
        return ci
    if n_unass == 1 and unass is not None:
        v = abs(unass)
        assn[v] = int(unass > 0)
        trail.append(unass)
        lvls[v] = cur_lvl
        reasons[v] = ci
    return None


def _propagate_occ_ids(
    db: Sequence[Clause],
    occ: Dict[int, List[int]],
    assn: Dict[int, int],
    trail: List[int],
    lvls: Dict[int, int],
    reasons: Dict[int, Optional[int]],
    cur_lvl: int,
    q_box: List[int],
    scan_all_units: bool = False,
) -> Optional[int]:
    if q_box[0] < 0 or scan_all_units:
        q_box[0] = 0
        c0 = reduce(
            lambda h, ci: h if h is not None else (_scan_clause_up(db[ci], ci, assn, trail, lvls, reasons, cur_lvl) if len(db[ci]) <= 1 else None),
            range(len(db)),
            None,
        )
        if c0 is not None:
            return c0

    def _pop(state: Tuple[Optional[int], bool], _k: int) -> Tuple[Optional[int], bool]:
        cf, done = state
        if done or cf is not None or q_box[0] >= len(trail):
            return (cf, True)
        lt = trail[q_box[0]]
        q_box[0] += 1
        c_hit = reduce(
            lambda h, ci: h if h is not None else _scan_clause_up(db[ci], ci, assn, trail, lvls, reasons, cur_lvl),
            occ.get(-lt, ()),
            None,
        )
        return (c_hit, c_hit is not None)

    return reduce(_pop, range(len(db) + len(assn) + 1024), (None, False))[0]


def simplify_cnf_by_up(
    clauses: Sequence[Clause],
    n_vars: int,
    init_lits: Sequence[int] = (),
) -> Dict[str, object]:
    """Run exact occurrence-indexed unit propagation and return simplified residual CNF."""
    db = tuple(clauses)
    occ: Dict[int, List[int]] = {}
    reduce(lambda _u, ci: reduce(lambda _u2, lt: occ.setdefault(lt, []).append(ci), db[ci], None), range(len(db)), None)
    assn: Dict[int, int] = {}
    trail: List[int] = []
    lvls: Dict[int, int] = {}
    reasons: Dict[int, Optional[int]] = {}

    def _seed(bad: bool, lt: int) -> bool:
        if bad:
            return True
        v = abs(lt)
        val = int(lt > 0)
        if v in assn:
            return assn[v] != val
        assn[v] = val
        trail.append(lt)
        lvls[v] = 0
        reasons[v] = None
        return False

    if reduce(_seed, init_lits, False):
        return {"status": "CONFLICT", "assn": assn, "rem_clauses": (), "n_fixed": len(assn)}
    q_box = [-1]
    conf = _propagate_occ_ids(db, occ, assn, trail, lvls, reasons, 0, q_box, scan_all_units=True)
    if conf is not None:
        return {"status": "CONFLICT", "assn": assn, "rem_clauses": (), "n_fixed": len(assn)}

    def _rem_one(cl: Clause) -> Optional[Clause]:
        if any(map(lambda lt: abs(lt) in assn and assn[abs(lt)] == int(lt > 0), cl)):
            return None
        return tuple(filter(lambda lt: abs(lt) not in assn, cl))

    rem = tuple(filter(lambda c: c is not None, map(_rem_one, db)))
    if not rem:
        return {"status": "SAT", "assn": assn, "rem_clauses": (), "n_fixed": len(assn), "n_open_vars": 0}
    open_v = frozenset(map(abs, chain.from_iterable(rem)))  # type: ignore[arg-type]
    return {"status": "OPEN", "assn": assn, "rem_clauses": rem, "n_fixed": len(assn), "n_open_vars": len(open_v)}


def _resolve_clauses(cl_a: Set[int], cl_b: Sequence[int], pivot: int) -> Clause:
    merged = set(cl_a)
    merged.update(cl_b)
    merged.discard(pivot)
    merged.discard(-pivot)
    return tuple(sorted(merged))


def _resolve_lvl0_to_empty(
    conf_id: int,
    db: List[Clause],
    trail: Sequence[int],
    reason_ids: Dict[int, Optional[int]],
    proof_nodes: Dict[int, ProofNode],
) -> int:
    cur_id = conf_id
    cur_cl = set(db[conf_id])

    def _step(state: Tuple[int, int, bool], _k: int) -> Tuple[int, int, bool]:
        nonlocal cur_id, cur_cl
        ti, _, done = state
        if done or not cur_cl or ti < 0:
            return (ti, cur_id, True)
        lt = trail[ti]
        v = abs(lt)
        if -lt not in cur_cl:
            return (ti - 1, cur_id, False)
        rsn_id = reason_ids.get(v)
        if rsn_id is None:
            return (ti - 1, cur_id, True)
        res_cl = _resolve_clauses(cur_cl, db[rsn_id], v)
        new_id = len(db)
        db.append(res_cl)
        proof_nodes[new_id] = (cur_id, rsn_id, v, res_cl)
        cur_id = new_id
        cur_cl = set(res_cl)
        return (ti - 1, cur_id, not cur_cl)

    _, out_id, _ = reduce(_step, range(len(trail) + 1), (len(trail) - 1, cur_id, not cur_cl))
    return out_id


def _resolve_1uip_logged(
    conf_id: int,
    db: List[Clause],
    trail: Sequence[int],
    lvls: Dict[int, int],
    reason_ids: Dict[int, Optional[int]],
    cur_lvl: int,
    proof_nodes: Dict[int, ProofNode],
) -> Tuple[int, Clause, int, int]:
    cur_id = conf_id
    cur_cl = set(db[conf_id])
    cur_cnt = sum(map(lambda lt: int(lvls.get(abs(lt), 0) == cur_lvl), cur_cl))

    def _step(state: Tuple[int, bool], _k: int) -> Tuple[int, bool]:
        nonlocal cur_id, cur_cl, cur_cnt
        ti, done = state
        if done or ti < 0 or cur_cnt <= 1:
            return (ti, True)
        lt = trail[ti]
        v = abs(lt)
        if -lt not in cur_cl or lvls.get(v, 0) != cur_lvl:
            return (ti - 1, False)
        rsn_id = reason_ids.get(v)
        if rsn_id is None:
            return (ti - 1, True)
        res_cl = _resolve_clauses(cur_cl, db[rsn_id], v)
        new_id = len(db)
        db.append(res_cl)
        proof_nodes[new_id] = (cur_id, rsn_id, v, res_cl)
        cur_id = new_id
        cur_cl = set(res_cl)
        cur_cnt = sum(map(lambda l2: int(lvls.get(abs(l2), 0) == cur_lvl), cur_cl))
        return (ti - 1, cur_cnt <= 1)

    reduce(_step, range(len(trail) + 1), (len(trail) - 1, cur_cnt <= 1))
    final_cl = db[cur_id]
    if not final_cl:
        return (cur_id, (), -1, 0)
    uip_lits = tuple(filter(lambda lt: lvls.get(abs(lt), 0) == cur_lvl, final_cl))
    uip = uip_lits[0] if uip_lits else 0
    other_lvls = tuple(filter(lambda lv: lv > 0, map(lambda lt: lvls.get(abs(lt), 0), filter(lambda lt: lt != uip, final_cl))))
    bj = max(other_lvls, default=0)
    return (cur_id, final_cl, bj, uip)


def _stats_summary(vals: Sequence[int]) -> Dict[str, object]:
    if not vals:
        return {"count": 0, "min": 0, "median": 0.0, "max": 0, "mean": 0.0}
    return {
        "count": len(vals),
        "min": min(vals),
        "median": round(float(statistics.median(vals)), 2),
        "max": max(vals),
        "mean": round(float(sum(vals)) / float(len(vals)), 2),
    }


def run_proof_logging_cdcl(
    clauses: Sequence[Clause],
    n_vars: int,
    input_vars: Sequence[int] = (),
    w_vars: Sequence[int] = (),
    order_mode: str = "lsb",
    max_conflicts: int = 1024,
) -> Dict[str, object]:
    """Run occurrence-indexed 1-UIP CDCL logging exact resolution DAG and clause LBD."""
    orig = tuple(clauses)
    n_orig = len(orig)
    db: List[Clause] = list(orig)
    occ: Dict[int, List[int]] = {}
    reduce(lambda _u, ci: reduce(lambda _u2, lt: occ.setdefault(lt, []).append(ci), db[ci], None), range(n_orig), None)
    proof_nodes: Dict[int, ProofNode] = {}
    q_box: List[int] = [-1]
    assn: Dict[int, int] = {}
    trail: List[int] = []
    lvls: Dict[int, int] = {}
    reason_ids: Dict[int, Optional[int]] = {}
    act: Dict[int, float] = {}
    bump = 1.0
    cur_lvl = 0
    conflicts = 0
    decisions = 0
    learned_widths: List[int] = []
    lbds: List[int] = []
    empty_id: Optional[int] = None
    in_tup = tuple(filter(lambda v: v in occ or -v in occ, input_vars))
    w_tup = tuple(filter(lambda v: v in occ or -v in occ, w_vars))
    rev_in = tuple(reversed(in_tup))
    active_vars = tuple(sorted(frozenset(map(abs, occ.keys()))))

    def _backjump(bj: int) -> None:
        nonlocal cur_lvl
        keep_n = next(filter(lambda i: lvls[abs(trail[i])] > bj, range(len(trail))), len(trail))
        reduce(
            lambda _u, i: (assn.pop(abs(trail[i]), None), lvls.pop(abs(trail[i]), None), reason_ids.pop(abs(trail[i]), None)) and None,
            range(keep_n, len(trail)),
            None,
        )
        del trail[keep_n:]
        q_box[0] = keep_n
        cur_lvl = bj

    def _pick() -> Optional[int]:
        if order_mode == "lsb":
            hit = next(filter(lambda v: v not in assn, in_tup), None)
            if hit is not None:
                return hit
        elif order_mode == "msb":
            hit = next(filter(lambda v: v not in assn, rev_in), None)
            if hit is not None:
                return hit
        elif order_mode == "w_first":
            hit_w = next(filter(lambda v: v not in assn, w_tup), None)
            if hit_w is not None:
                return hit_w
            hit_i = next(filter(lambda v: v not in assn, in_tup), None)
            if hit_i is not None:
                return hit_i
        open_vs = tuple(filter(lambda v: v not in assn, active_vars))
        if not open_vs:
            return None
        return max(open_vs, key=lambda v: (act.get(v, 0.0), -v)) if order_mode in ("vsids", "w_first") else open_vs[0]

    def _tick(state: Tuple[str, bool], _i: int) -> Tuple[str, bool]:
        nonlocal cur_lvl, conflicts, decisions, bump, empty_id
        st, done = state
        if done:
            return state
        conf_id = _propagate_occ_ids(db, occ, assn, trail, lvls, reason_ids, cur_lvl, q_box)
        if conf_id is not None:
            conflicts += 1
            if cur_lvl == 0:
                empty_id = _resolve_lvl0_to_empty(conf_id, db, trail, reason_ids, proof_nodes)
                return ("UNSAT", True)
            if conflicts >= max_conflicts:
                return ("CAP", True)
            l_id, l_cl, bj, uip = _resolve_1uip_logged(conf_id, db, trail, lvls, reason_ids, cur_lvl, proof_nodes)
            if not l_cl or bj < 0:
                empty_id = l_id
                return ("UNSAT", True)
            learned_widths.append(len(l_cl))
            lbd = len(frozenset(filter(lambda lv: lv > 0, map(lambda lt: lvls.get(abs(lt), 0), l_cl))))
            lbds.append(lbd)
            bump *= 1.05
            reduce(lambda _u, lt: act.__setitem__(abs(lt), act.get(abs(lt), 0.0) + bump), l_cl, None)
            if l_id >= n_orig:
                reduce(lambda _u, lt: occ.setdefault(lt, []).append(l_id), l_cl, None)
            _backjump(bj)
            if uip != 0 and abs(uip) not in assn:
                assn[abs(uip)] = int(uip > 0)
                trail.append(uip)
                lvls[abs(uip)] = bj
                reason_ids[abs(uip)] = l_id
            return ("OPEN", False)
        bv = _pick()
        if bv is None:
            return ("SAT", True)
        cur_lvl += 1
        decisions += 1
        assn[bv] = 0
        trail.append(-bv)
        lvls[bv] = cur_lvl
        reason_ids[bv] = None
        return ("OPEN", False)

    status, done = reduce(_tick, range(max_conflicts * 40 + len(active_vars) * 4 + 256), ("OPEN", False))
    final_status = status if done else "CAP"
    model: Optional[Dict[int, int]] = None
    model_viols = 0
    if final_status == "SAT":
        model = dict(map(lambda v: (v, assn.get(v, 0)), active_vars))
        model_viols = verify_model_satisfies_clauses(orig, model)
    return {
        "status": final_status,
        "conflicts": conflicts,
        "decisions": decisions,
        "learned_count": len(learned_widths),
        "learned_width_stats": _stats_summary(learned_widths),
        "lbd_stats": _stats_summary(lbds),
        "proof_nodes": proof_nodes,
        "empty_id": empty_id,
        "model": model,
        "model_viols": model_viols,
        "capped": final_status == "CAP",
    }


def verify_resolution_proof_dag(
    orig_clauses: Sequence[Clause],
    proof_nodes: Dict[int, ProofNode],
    empty_id: Optional[int],
    tree_cap: int = 10 ** 12,
) -> Dict[str, object]:
    """Verify every reachable resolution step from `empty_id` and compute exact DAG metrics."""
    n_orig = len(orig_clauses)
    if empty_id is None:
        return {
            "proof_valid": False, "n_verify_errors": 1, "proof_core_indices": (),
            "dag_steps": 0, "active_leaves": 0, "tree_size_capped": 0,
            "dag_reuse_ratio": 0.0, "tree_overhead_ratio": 0.0, "proof_width": 0, "derived_max_width": 0,
        }

    def _cl_of(nid: int) -> Optional[Clause]:
        if 0 <= nid < n_orig:
            return orig_clauses[nid]
        nd = proof_nodes.get(nid)
        return nd[3] if nd is not None else None

    end_cl = _cl_of(empty_id)
    if end_cl is None or end_cl != ():
        return {
            "proof_valid": False, "n_verify_errors": 1, "proof_core_indices": (),
            "dag_steps": 0, "active_leaves": 0, "tree_size_capped": 0,
            "dag_reuse_ratio": 0.0, "tree_overhead_ratio": 0.0, "proof_width": 0, "derived_max_width": 0,
        }

    visited: Set[int] = {empty_id}
    queue: deque = deque((empty_id,))

    def _bfs(_u: None, _k: int) -> None:
        if not queue:
            return None
        nid = queue.popleft()
        if nid >= n_orig:
            nd = proof_nodes.get(nid)
            if nd is not None:
                reduce(lambda _a, ch: (visited.add(ch), queue.append(ch)) and None if ch not in visited else None, (nd[0], nd[1]), None)
        return None

    reduce(_bfs, range(len(proof_nodes) + n_orig + 8), None)
    active_leaves = tuple(sorted(filter(lambda nid: 0 <= nid < n_orig, visited)))
    active_derived = tuple(sorted(filter(lambda nid: nid >= n_orig, visited)))

    def _check_node(nid: int) -> int:
        nd = proof_nodes.get(nid)
        if nd is None:
            return 1
        lid, rid, piv, res_cl = nd
        cl_l, cl_r = _cl_of(lid), _cl_of(rid)
        if cl_l is None or cl_r is None or piv <= 0:
            return 1
        sl, sr = set(cl_l), set(cl_r)
        if not ((piv in sl and -piv in sr) or (-piv in sl and piv in sr)):
            return 1
        exp = tuple(sorted((sl | sr) - {piv, -piv}))
        if res_cl != exp:
            return 1
        sr_set = set(res_cl)
        return int(any(map(lambda lt: -lt in sr_set, res_cl)))

    n_errs = sum(map(_check_node, active_derived))
    tree_sz: Dict[int, int] = dict(map(lambda lid: (lid, 1), active_leaves))

    def _calc_sz(_u: None, nid: int) -> None:
        nd = proof_nodes.get(nid)
        if nd is not None:
            sv = tree_sz.get(nd[0], 1) + tree_sz.get(nd[1], 1) + 1
            tree_sz[nid] = tree_cap if sv > tree_cap else sv
        return None

    reduce(_calc_sz, active_derived, None)
    t_sz = tree_sz.get(empty_id, 0)
    dag_steps = len(active_derived)
    leaf_w = max(map(lambda lid: len(orig_clauses[lid]), active_leaves), default=0)
    der_w = max(map(lambda nid: len(proof_nodes[nid][3]) if nid in proof_nodes else 0, active_derived), default=0)
    return {
        "proof_valid": n_errs == 0,
        "n_verify_errors": n_errs,
        "proof_core_indices": active_leaves,
        "dag_steps": dag_steps,
        "active_leaves": len(active_leaves),
        "tree_size_capped": t_sz,
        "dag_reuse_ratio": round(float(t_sz) / float(max(1, dag_steps)), 2),
        "tree_overhead_ratio": round(float(t_sz) / float(max(1, 2 * dag_steps + 1)), 4),
        "proof_width": max(leaf_w, der_w),
        "derived_max_width": der_w,
    }


def _prune_subsumed(cset: FrozenSet[Clause]) -> FrozenSet[Clause]:
    ordered = sorted(cset, key=lambda cl: (len(cl), cl))
    kept: List[Tuple[Clause, FrozenSet[int]]] = []

    def _ins(_u: None, cl: Clause) -> None:
        fs = frozenset(cl)
        if not any(map(lambda kf: kf[1].issubset(fs), kept)):
            kept.append((cl, fs))
        return None

    reduce(_ins, ordered, None)
    return frozenset(map(lambda kf: kf[0], kept))


def run_bounded_width_resolution(
    clauses: Sequence[Clause],
    n_vars: int,
    max_width: int = 3,
    max_clauses: int = 3000,
    max_rounds: int = 10,
) -> Dict[str, object]:
    """Exact UP + subsumption + bounded-width `<= max_width` pairwise resolution closure."""
    up0 = simplify_cnf_by_up(clauses, n_vars)
    if up0["status"] == "CONFLICT":
        return {"status": "UNSAT", "rounds": 0, "n_init": 0, "n_final": 0, "max_width": max_width}
    if up0["status"] == "SAT":
        return {"status": "SAT", "rounds": 0, "n_init": 0, "n_final": 0, "max_width": max_width}
    rem0: Tuple[Clause, ...] = up0["rem_clauses"]  # type: ignore[assignment]
    init_set = _prune_subsumed(frozenset(filter(lambda cl: len(cl) <= max_width, rem0)))
    init_cnt = len(init_set)
    large_rem = tuple(filter(lambda cl: len(cl) > max_width, rem0))

    def _round(state: Tuple[FrozenSet[Clause], int, str, bool], _r: int) -> Tuple[FrozenSet[Clause], int, str, bool]:
        cur, rnds, st, done = state
        if done:
            return state
        if () in cur:
            return (cur, rnds, "UNSAT", True)
        by_lit: Dict[int, List[Clause]] = {}
        reduce(lambda _u, cl: reduce(lambda _u2, lt: by_lit.setdefault(lt, []).append(cl), cl, None), cur, None)
        pos_vars = tuple(sorted(filter(lambda v: v in by_lit and -v in by_lit, map(abs, by_lit.keys()))))
        derived: Set[Clause] = set()
        capped = False

        def _on_var(_u: None, v: int) -> None:
            nonlocal capped
            if capped or () in derived:
                return None
            pos_ls, neg_ls = by_lit.get(v, ()), by_lit.get(-v, ())

            def _pair(_u2: None, cp: Clause) -> None:
                nonlocal capped
                if capped or () in derived:
                    return None
                scp = set(cp)

                def _with_neg(_u3: None, cn: Clause) -> None:
                    nonlocal capped
                    if capped or len(derived) >= max_clauses:
                        capped = len(derived) >= max_clauses
                        return None
                    if len(cp) + len(cn) - 2 > max_width + 4:
                        return None
                    merged = scp | set(cn)
                    merged.discard(v)
                    merged.discard(-v)
                    if len(merged) > max_width:
                        return None
                    if any(map(lambda lt: -lt in merged, merged)):
                        return None
                    derived.add(tuple(sorted(merged)))
                    return None

                reduce(_with_neg, neg_ls, None)
                return None

            reduce(_pair, pos_ls, None)
            return None

        reduce(_on_var, pos_vars, None)
        if () in derived:
            return (cur | frozenset(((),)), rnds + 1, "UNSAT", True)
        new_only = derived - cur
        if not new_only:
            return (cur, rnds + 1, "CAP" if capped else "OPEN_EXHAUSTED", True)
        nxt_all = _prune_subsumed(cur | new_only)
        units = tuple(map(lambda cl: cl[0], filter(lambda cl: len(cl) == 1, nxt_all)))
        if units:
            upc = simplify_cnf_by_up(tuple(nxt_all) + large_rem, n_vars, units)
            if upc["status"] == "CONFLICT":
                return (nxt_all, rnds + 1, "UNSAT", True)
            if upc["status"] == "SAT":
                return (nxt_all, rnds + 1, "SAT", True)
            rem_u: Tuple[Clause, ...] = upc["rem_clauses"]  # type: ignore[assignment]
            nxt_all = _prune_subsumed(frozenset(filter(lambda cl: len(cl) <= max_width, rem_u)))
        if len(nxt_all) >= max_clauses or capped:
            return (nxt_all, rnds + 1, "CAP", True)
        return (nxt_all, rnds + 1, "OPEN", False)

    cur_f, rnds_f, st_f, done_f = reduce(_round, range(max_rounds), (init_set, 0, "OPEN", False))
    return {
        "status": st_f if done_f else "CAP",
        "rounds": rnds_f,
        "n_init": init_cnt,
        "n_final": len(cur_f),
        "max_width": max_width,
    }


# APAF Bioinformatics | sat_proof_anatomy_ops.py | Approved | 2026-12-22
