"""Pure-stdlib zero-loop primitives for primal-graph treewidth, backdoors, and exact/Group-MUS.

AST-auditable zero-loop, Python 3.9.6-safe (no `slots=True`, no `int.bit_count()`).
Runs identically on `/usr/bin/python3` and `.venv/bin/python`.
"""

from __future__ import annotations

from functools import reduce
from itertools import chain, combinations
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

from .sat_proof_anatomy_ops import (
    Clause,
    run_proof_logging_cdcl,
    simplify_cnf_by_up,
    verify_model_satisfies_clauses,
    verify_resolution_proof_dag,
)

__all__ = (
    "build_primal_graph",
    "compute_primal_treewidth_bounds",
    "dissect_mus_anatomy",
    "extract_exact_clause_mus",
    "extract_semantic_group_mus",
    "measure_expanded_strong_backdoors",
)


def build_primal_graph(clauses: Sequence[Clause]) -> Dict[int, FrozenSet[int]]:
    """Construct undirected primal interaction graph over variables in clauses of length >= 2."""
    adj: Dict[int, Set[int]] = {}

    def _add_clause(_u: None, cl: Clause) -> None:
        if len(cl) < 2:
            return None
        vs = tuple(sorted(frozenset(map(abs, cl))))
        reduce(lambda _a, v: adj.setdefault(v, set()), vs, None)
        reduce(lambda _a, p: (adj[p[0]].add(p[1]), adj[p[1]].add(p[0])) and None, combinations(vs, 2), None)
        return None

    reduce(_add_clause, clauses, None)
    return dict(map(lambda kv: (kv[0], frozenset(kv[1])), adj.items()))


def _copy_adj(graph: Dict[int, FrozenSet[int]]) -> Dict[int, Set[int]]:
    return dict(map(lambda kv: (kv[0], set(kv[1])), graph.items()))


def _degeneracy_lb(graph: Dict[int, FrozenSet[int]]) -> int:
    adj = _copy_adj(graph)

    def _peel(cur_max: int, _k: int) -> int:
        if not adj:
            return cur_max
        v = min(adj.keys(), key=lambda x: (len(adj[x]), x))
        dv = len(adj[v])
        nbs = adj.pop(v)
        reduce(lambda _u, nb: adj[nb].discard(v) if nb in adj else None, nbs, None)
        return max(cur_max, dv)

    return reduce(_peel, range(len(graph)), 0)


def _mmd_plus_lb(graph: Dict[int, FrozenSet[int]]) -> int:
    """Certified minor-min-width lower bound (`MMD+`, least-degree neighbour contraction)."""
    adj = _copy_adj(graph)

    def _step(cur_max: int, _k: int) -> int:
        if len(adj) <= 1:
            return cur_max
        v = min(adj.keys(), key=lambda x: (len(adj[x]), x))
        dv = len(adj[v])
        n_max = max(cur_max, dv)
        nbs = adj.pop(v)
        if not nbs:
            return n_max
        u = min(nbs, key=lambda x: (len(adj[x]), x))
        reduce(lambda _a, nb: adj[nb].discard(v) if nb in adj else None, nbs, None)
        # Contract v into u: connect u to all remaining neighbours of v.
        nbs_no_u = tuple(filter(lambda nb: nb != u and nb in adj, nbs))
        reduce(lambda _a, nb: (adj[u].add(nb), adj[nb].add(u)) and None, nbs_no_u, None)
        return n_max

    return reduce(_step, range(len(graph)), 0)


def _elim_ub_mindeg(graph: Dict[int, FrozenSet[int]]) -> int:
    adj = _copy_adj(graph)

    def _step(cur_max: int, _k: int) -> int:
        if not adj:
            return cur_max
        v = min(adj.keys(), key=lambda x: (len(adj[x]), x))
        nbs = tuple(adj.pop(v))
        n_max = max(cur_max, len(nbs))
        reduce(lambda _a, nb: adj[nb].discard(v) if nb in adj else None, nbs, None)
        reduce(lambda _a, p: (adj[p[0]].add(p[1]), adj[p[1]].add(p[0])) and None, combinations(nbs, 2), None)
        return n_max

    return reduce(_step, range(len(graph)), 0)


def _fill_count(adj: Dict[int, Set[int]], v: int) -> int:
    nbs = tuple(adj[v])
    if len(nbs) <= 1:
        return 0
    return sum(map(lambda p: int(p[1] not in adj[p[0]]), combinations(nbs, 2)))


def _elim_ub_minfill(graph: Dict[int, FrozenSet[int]]) -> int:
    adj = _copy_adj(graph)

    def _step(cur_max: int, _k: int) -> int:
        if not adj:
            return cur_max
        v = min(adj.keys(), key=lambda x: (_fill_count(adj, x), len(adj[x]), x))
        nbs = tuple(adj.pop(v))
        n_max = max(cur_max, len(nbs))
        reduce(lambda _a, nb: adj[nb].discard(v) if nb in adj else None, nbs, None)
        reduce(lambda _a, p: (adj[p[0]].add(p[1]), adj[p[1]].add(p[0])) and None, combinations(nbs, 2), None)
        return n_max

    return reduce(_step, range(len(graph)), 0)


def _temporal_pathwidth(clauses: Sequence[Clause], clause_steps: Sequence[int]) -> Optional[int]:
    if len(clauses) != len(clause_steps):
        return None
    spans: Dict[int, Tuple[int, int]] = {}

    def _upd(_u: None, idx_cl: Tuple[Clause, int]) -> None:
        cl, st = idx_cl
        if st < 0:
            return None

        def _v(_u2: None, lt: int) -> None:
            v = abs(lt)
            prev = spans.get(v)
            spans[v] = (st, st) if prev is None else (min(prev[0], st), max(prev[1], st))
            return None

        reduce(_v, cl, None)
        return None

    reduce(_upd, zip(clauses, clause_steps), None)
    if not spans:
        return 0
    all_t = sorted(frozenset(chain.from_iterable(spans.values())))
    if not all_t:
        return 0
    max_bag = max(map(lambda t: sum(map(lambda ab: int(ab[0] <= t <= ab[1]), spans.values())), range(all_t[0], all_t[-1] + 1)))
    return max(0, max_bag - 1)


def compute_primal_treewidth_bounds(
    clauses: Sequence[Clause],
    clause_steps: Optional[Sequence[int]] = None,
    max_minfill_vars: int = 350,
    max_mmd_vars: int = 1200,
) -> Dict[str, object]:
    """Compute certified lower bounds (`degeneracy`, `MMD+`) and upper bounds (`min-deg`, `min-fill`)."""
    graph = build_primal_graph(clauses)
    n_v = len(graph)
    n_e = sum(map(len, graph.values())) // 2
    max_d = max(map(len, graph.values()), default=0)
    deg_lb = _degeneracy_lb(graph)
    mmd_lb = _mmd_plus_lb(graph) if n_v <= max_mmd_vars else deg_lb
    ub_md = _elim_ub_mindeg(graph) if n_v <= max_mmd_vars else max_d
    mf_capped = n_v > max_minfill_vars
    ub_mf = _elim_ub_minfill(graph) if not mf_capped else None
    tw_lb = max(deg_lb, mmd_lb)
    tw_ub = min(ub_md, ub_mf) if ub_mf is not None else ub_md
    tpw = _temporal_pathwidth(clauses, clause_steps) if clause_steps is not None else None
    return {
        "n_vertices": n_v,
        "n_edges": n_e,
        "max_degree": max_d,
        "degeneracy_lb": deg_lb,
        "mmd_plus_lb": mmd_lb,
        "mmd_capped": n_v > max_mmd_vars,
        "tw_ub_mindeg": ub_md,
        "tw_ub_minfill": ub_mf,
        "minfill_capped": mf_capped,
        "tw_lb": tw_lb,
        "tw_ub": tw_ub,
        "temporal_pw": tpw,
    }


def measure_expanded_strong_backdoors(
    cnf_obj: Dict[str, object],
    core_clauses: Sequence[Clause],
    max_k: int = 6,
    max_probes: int = 512,
) -> Dict[str, object]:
    """Probe Strong UP-Backdoors across 4 variable pools (`input_vars`, `parity_w`, `mitm_mid`, `mus_hub`)."""
    n_vars = int(cnf_obj["n_vars"])  # type: ignore[arg-type]
    horizon_l = int(cnf_obj["horizon_l"])  # type: ignore[arg-type]
    var_names: Tuple[str, ...] = cnf_obj["var_names"]  # type: ignore[assignment]
    in_vars: Tuple[int, ...] = cnf_obj["input_vars"]  # type: ignore[assignment]
    in_set = frozenset(in_vars)
    n_free = max(1, len(in_vars))
    up0 = simplify_cnf_by_up(core_clauses, n_vars)
    rem_cl: Tuple[Clause, ...] = up0["rem_clauses"] if up0["status"] == "OPEN" else ()  # type: ignore[assignment]
    if up0["status"] != "OPEN":
        return {
            "base_status": up0["status"], "n_free": len(in_vars), "n_open_vars": 0,
            "pools": {}, "best_internal_bd": 0 if up0["status"] == "CONFLICT" else None,
        }
    open_set = frozenset(map(abs, chain.from_iterable(rem_cl)))
    n_open = max(1, len(open_set))
    graph = build_primal_graph(rem_cl)
    mid_t = max(1, horizon_l // 2)
    w_pool = tuple(sorted(filter(lambda v: v in open_set and var_names[v - 1].startswith("x_") and var_names[v - 1].endswith("_0") and v not in in_set, range(1, n_vars + 1))))[:12]
    mid_prefix = f"x_{mid_t}_"
    mid_pool = tuple(sorted(filter(lambda v: v in open_set and var_names[v - 1].startswith(mid_prefix) and v not in in_set, range(1, n_vars + 1))))[:12]
    hub_pool = tuple(sorted(filter(lambda v: v in open_set and v not in in_set, graph.keys()), key=lambda v: (-len(graph[v]), v)))[:12]
    pools_spec = (("input_vars", tuple(filter(lambda v: v in open_set, in_vars))), ("parity_w", w_pool), ("mitm_mid", mid_pool), ("mus_hub", hub_pool))

    def _eval_pool(name_pool: Tuple[str, Tuple[int, ...]]) -> Tuple[str, Dict[str, object]]:
        pname, pool = name_pool
        if not pool:
            return (pname, {"pool_size": 0, "k1_forcing": 0, "k1_max_fix_frac": 0.0, "min_strong_bd": None, "strong_bd_ratio": None, "refute_frac_k2": 0.0, "refute_frac_k3": 0.0})
        k1_res = tuple(
            map(
                lambda v: (
                    simplify_cnf_by_up(rem_cl, n_vars, (v,)),
                    simplify_cnf_by_up(rem_cl, n_vars, (-v,)),
                ),
                pool,
            )
        )
        k1_forcing = sum(map(lambda pr: int(pr[0]["status"] == "CONFLICT" or pr[1]["status"] == "CONFLICT"), k1_res))
        k1_max_fix = max(map(lambda pr: max(int(pr[0]["n_fixed"]), int(pr[1]["n_fixed"])), k1_res), default=0)  # type: ignore[arg-type]
        probes_used = 0
        min_bd: Optional[int] = None

        def _is_strong_subset(sub: Tuple[int, ...]) -> bool:
            nonlocal probes_used
            k_s = len(sub)

            def _chk(ok: bool, mask: int) -> bool:
                nonlocal probes_used
                if not ok:
                    return False
                probes_used += 1
                lits = tuple(map(lambda i: sub[i] if ((mask >> i) & 1) else -sub[i], range(k_s)))
                return simplify_cnf_by_up(rem_cl, n_vars, lits)["status"] == "CONFLICT"

            return reduce(_chk, range(1 << k_s), True)

        def _search_k(best: Optional[int], k: int) -> Optional[int]:
            if best is not None or k > len(pool):
                return best
            if k == 1:
                hit1 = any(map(lambda pr: pr[0]["status"] == "CONFLICT" and pr[1]["status"] == "CONFLICT", k1_res))
                return 1 if hit1 else None
            combos = tuple(combinations(pool[:min(len(pool), 8)], k))
            if probes_used + len(combos) * (1 << k) > max_probes:
                return None
            return k if any(map(_is_strong_subset, combos)) else None

        min_bd = reduce(_search_k, range(1, min(max_k, len(pool)) + 1), None)

        def _refute_frac(k_d: int) -> float:
            if len(pool) < k_d:
                return 0.0
            sub = pool[:k_d]
            hits = sum(
                map(
                    lambda mask: int(
                        simplify_cnf_by_up(rem_cl, n_vars, tuple(map(lambda i: sub[i] if ((mask >> i) & 1) else -sub[i], range(k_d))))["status"] == "CONFLICT"
                    ),
                    range(1 << k_d),
                )
            )
            return round(float(hits) / float(1 << k_d), 4)

        return (
            pname,
            {
                "pool_size": len(pool),
                "k1_forcing": k1_forcing,
                "k1_max_fix_frac": round(float(k1_max_fix) / float(n_open), 4),
                "min_strong_bd": min_bd,
                "strong_bd_ratio": round(float(min_bd) / float(n_free), 4) if min_bd is not None else None,
                "refute_frac_k2": _refute_frac(2),
                "refute_frac_k3": _refute_frac(3),
            },
        )

    pool_map = dict(map(_eval_pool, pools_spec))
    int_bds = tuple(filter(lambda v: v is not None, map(lambda p: pool_map[p]["min_strong_bd"], ("parity_w", "mitm_mid", "mus_hub"))))
    return {
        "base_status": "OPEN",
        "n_free": len(in_vars),
        "n_open_vars": len(open_set),
        "pools": pool_map,
        "best_internal_bd": min(int_bds) if int_bds else None,  # type: ignore[type-var]
    }


def extract_exact_clause_mus(
    orig_clauses: Sequence[Clause],
    core_indices: Sequence[int],
    n_vars: int,
    input_vars: Sequence[int] = (),
    w_vars: Sequence[int] = (),
    max_core_size: int = 400,
    max_conflicts: int = 512,
) -> Dict[str, object]:
    """Deletion-based irredundant clause MUS with verified SAT deletion witnesses."""
    uniq_core = tuple(sorted(frozenset(core_indices)))
    if len(uniq_core) > max_core_size:
        return {
            "status": "SKIPPED_CORE_TOO_LARGE",
            "core_size": len(uniq_core),
            "mus_indices": (),
            "n_mus_clauses": 0,
            "n_critical_verified": 0,
            "n_capped": 0,
            "crit_verify_errors": 0,
            "mus_proof_valid": False,
            "mus_proof_errors": 0,
        }
    working: List[int] = list(uniq_core)
    verified_crit: Set[int] = set()
    crit_errs = 0
    n_capped = 0

    def _try_drop(_u: None, cid: int) -> None:
        nonlocal working, crit_errs, n_capped
        if cid not in working or cid in verified_crit:
            return None
        cand_ids = tuple(filter(lambda x: x != cid, working))
        cand_cls = tuple(map(lambda x: orig_clauses[x], cand_ids))
        res = run_proof_logging_cdcl(cand_cls, n_vars, input_vars=input_vars, w_vars=w_vars, order_mode="lsb", max_conflicts=max_conflicts)
        st = str(res["status"])
        if st == "UNSAT":
            chk = verify_resolution_proof_dag(cand_cls, res["proof_nodes"], res["empty_id"])  # type: ignore[arg-type]
            if chk["proof_valid"] and chk["proof_core_indices"]:
                working = sorted(map(lambda loc_i: cand_ids[loc_i], chk["proof_core_indices"]))  # type: ignore[arg-type]
            else:
                working = list(cand_ids)
        elif st == "SAT":
            model: Dict[int, int] = res["model"]  # type: ignore[assignment]
            rest_v = verify_model_satisfies_clauses(cand_cls, model)
            drop_v = verify_model_satisfies_clauses((orig_clauses[cid],), model)
            if rest_v != 0 or drop_v != 1:
                crit_errs += 1
            verified_crit.add(cid)
        else:
            n_capped += 1
        return None

    reduce(_try_drop, reversed(uniq_core), None)
    final_ids = tuple(sorted(working))
    final_cls = tuple(map(lambda x: orig_clauses[x], final_ids))
    fin = run_proof_logging_cdcl(final_cls, n_vars, input_vars=input_vars, w_vars=w_vars, order_mode="lsb", max_conflicts=max_conflicts)
    f_chk = verify_resolution_proof_dag(final_cls, fin["proof_nodes"], fin["empty_id"]) if fin["status"] == "UNSAT" else {"proof_valid": False, "n_verify_errors": 1}  # type: ignore[arg-type]
    return {
        "status": "EXACT_MUS" if (n_capped == 0 and bool(f_chk["proof_valid"])) else "APPROX_MUS_CAPPED",
        "core_size": len(uniq_core),
        "mus_indices": final_ids,
        "n_mus_clauses": len(final_ids),
        "n_critical_verified": len(verified_crit & frozenset(final_ids)),
        "n_capped": n_capped,
        "crit_verify_errors": crit_errs,
        "mus_proof_valid": bool(f_chk["proof_valid"]),
        "mus_proof_errors": int(f_chk["n_verify_errors"]),  # type: ignore[arg-type]
    }


def extract_semantic_group_mus(
    cnf_obj: Dict[str, object],
    tagged_clauses: Sequence[Dict[str, object]],
    core_indices: Sequence[int],
    max_conflicts: int = 512,
) -> Dict[str, object]:
    """Deletion-based semantic Group-MUS across all `B = 3..8` shells with verified SAT witnesses."""
    orig_clauses: Tuple[Clause, ...] = cnf_obj["clauses"]  # type: ignore[assignment]
    n_vars = int(cnf_obj["n_vars"])  # type: ignore[arg-type]
    input_vars: Tuple[int, ...] = cnf_obj["input_vars"]  # type: ignore[assignment]
    w_vars = tuple(map(lambda i: i + 1, cnf_obj["w_indices"]))  # type: ignore[arg-type]
    by_grp: Dict[Tuple[str, int], List[int]] = {}
    reduce(lambda _u, cid: by_grp.setdefault(tagged_clauses[cid]["group_key"], []).append(cid), sorted(frozenset(core_indices)), None)  # type: ignore[arg-type]
    all_keys = tuple(sorted(by_grp.keys(), key=lambda gk: (gk[1], gk[0])))
    active_keys: Set[Tuple[str, int]] = set(all_keys)
    verified_crit: Set[Tuple[str, int]] = set()
    crit_errs = 0
    n_capped = 0

    def _try_drop_grp(_u: None, gkey: Tuple[str, int]) -> None:
        nonlocal active_keys, crit_errs, n_capped
        if gkey not in active_keys or gkey in verified_crit:
            return None
        cand_keys = tuple(sorted(active_keys - {gkey}))
        cand_ids = tuple(chain.from_iterable(map(lambda gk: by_grp[gk], cand_keys)))
        cand_cls = tuple(map(lambda x: orig_clauses[x], cand_ids))
        res = run_proof_logging_cdcl(cand_cls, n_vars, input_vars=input_vars, w_vars=w_vars, order_mode="lsb", max_conflicts=max_conflicts)
        st = str(res["status"])
        if st == "UNSAT":
            chk = verify_resolution_proof_dag(cand_cls, res["proof_nodes"], res["empty_id"])  # type: ignore[arg-type]
            if chk["proof_valid"] and chk["proof_core_indices"]:
                kept_cids = frozenset(map(lambda li: cand_ids[li], chk["proof_core_indices"]))  # type: ignore[arg-type]
                active_keys = set(filter(lambda gk: any(map(lambda c: c in kept_cids, by_grp[gk])), cand_keys))
            else:
                active_keys = set(cand_keys)
        elif st == "SAT":
            model: Dict[int, int] = res["model"]  # type: ignore[assignment]
            rest_v = verify_model_satisfies_clauses(cand_cls, model)
            drop_cls = tuple(map(lambda x: orig_clauses[x], by_grp[gkey]))
            drop_v = verify_model_satisfies_clauses(drop_cls, model)
            if rest_v != 0 or drop_v < 1:
                crit_errs += 1
            verified_crit.add(gkey)
        else:
            n_capped += 1
        return None

    reduce(_try_drop_grp, reversed(all_keys), None)
    final_keys = tuple(sorted(active_keys, key=lambda gk: (gk[1], gk[0])))
    final_ids = tuple(sorted(chain.from_iterable(map(lambda gk: by_grp[gk], final_keys))))
    final_cls = tuple(map(lambda x: orig_clauses[x], final_ids))
    fin = run_proof_logging_cdcl(final_cls, n_vars, input_vars=input_vars, w_vars=w_vars, order_mode="lsb", max_conflicts=max_conflicts)
    f_chk = verify_resolution_proof_dag(final_cls, fin["proof_nodes"], fin["empty_id"]) if fin["status"] == "UNSAT" else {"proof_valid": False, "n_verify_errors": 1}  # type: ignore[arg-type]
    return {
        "status": "EXACT_GROUP_MUS" if (n_capped == 0 and bool(f_chk["proof_valid"])) else "APPROX_GROUP_MUS_CAPPED",
        "init_groups": len(all_keys),
        "group_mus_keys": final_keys,
        "group_mus_size": len(final_keys),
        "group_clause_ids": final_ids,
        "n_group_clauses": len(final_ids),
        "n_critical_verified": len(verified_crit & active_keys),
        "n_capped": n_capped,
        "group_crit_verify_errors": crit_errs,
        "group_proof_valid": bool(f_chk["proof_valid"]),
        "group_proof_errors": int(f_chk["n_verify_errors"]),  # type: ignore[arg-type]
    }


def dissect_mus_anatomy(
    cnf_obj: Dict[str, object],
    tagged_clauses: Sequence[Dict[str, object]],
    mus_clause_indices: Sequence[int],
    group_mus_keys: Sequence[Tuple[str, int]],
) -> Dict[str, object]:
    """Compute structural anatomy metrics and primal treewidth of an extracted MUS."""
    orig_clauses: Tuple[Clause, ...] = cnf_obj["clauses"]  # type: ignore[assignment]
    bits_b = int(cnf_obj["bits_b"])  # type: ignore[arg-type]
    horizon_l = int(cnf_obj["horizon_l"])  # type: ignore[arg-type]
    n_vars = int(cnf_obj["n_vars"])  # type: ignore[arg-type]
    n_clauses = int(cnf_obj["n_clauses"])  # type: ignore[arg-type]
    cids = tuple(sorted(frozenset(mus_clause_indices)))
    mus_cls = tuple(map(lambda i: orig_clauses[i], cids))
    mus_tags = tuple(map(lambda i: tagged_clauses[i], cids))
    mus_vars = frozenset(map(abs, chain.from_iterable(mus_cls)))
    gcounts: Dict[str, int] = {}
    reduce(lambda _u, tg: gcounts.__setitem__(str(tg["gate_type"]), gcounts.get(str(tg["gate_type"]), 0) + 1), mus_tags, None)
    gkey_types = frozenset(map(lambda gk: gk[0], group_mus_keys))
    steps = tuple(sorted(frozenset(filter(lambda t: t >= 0, map(lambda tg: int(tg["step_t"]), mus_tags)))))  # type: ignore[arg-type]
    max_bi = max(map(lambda tg: int(tg["max_bit_i"]), mus_tags), default=-1)  # type: ignore[arg-type]
    c_steps = tuple(map(lambda tg: int(tg["step_t"]), mus_tags))  # type: ignore[arg-type]
    tw = compute_primal_treewidth_bounds(mus_cls, clause_steps=c_steps)
    return {
        "n_mus_clauses": len(cids),
        "mus_clause_ratio": round(float(len(cids)) / float(max(1, n_clauses)), 4),
        "n_mus_vars": len(mus_vars),
        "mus_var_ratio": round(float(len(mus_vars)) / float(max(1, n_vars)), 4),
        "n_mus_groups": len(group_mus_keys),
        "critical_gate_counts": dict(sorted(gcounts.items())),
        "critical_group_types": tuple(sorted(gkey_types)),
        "input_msb_zero_critical": "input_msb_zero" in gkey_types or gcounts.get("input_msb_zero", 0) > 0,
        "v2_run_in_mus": "v2_run" in gkey_types or gcounts.get("v2_run", 0) > 0,
        "mus_step_min": steps[0] if steps else -1,
        "mus_step_max": steps[-1] if steps else -1,
        "mus_step_span": (steps[-1] - steps[0] + 1) if steps else 0,
        "mus_step_density": round(float(len(steps)) / float(max(1, horizon_l)), 4),
        "mus_max_bit_height": max_bi,
        "mus_overflow_bits_used": (max_bi - bits_b) if max_bi >= 0 else 0,
        "mus_tw_lb": tw["tw_lb"],
        "mus_tw_ub": tw["tw_ub"],
        "mus_temporal_pw": tw["temporal_pw"],
    }


# APAF Bioinformatics | sat_treewidth_mus_ops.py | Approved | 2026-12-22
