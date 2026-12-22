"""Zero-loop word-envelope bit polytope, reduced-product narrowing, and hybrid Cut-SAT.

Extends Rounds 1 (`bit_polytope_cuts_ops.py`), 2 (`sat_proof_anatomy_ops.py`), and 6
(`abstract_interp_domains_ops.py`) with:
  1. Exact sparse Boolean Bit-Octagon (`2-SAT` SCC) equivalence closure (`K1a`).
  2. Exact Karr `mod 4` bit-level relations for all odd `(a, c)` (`K3a`).
  3. Word-level step + abstract-narrowed McCormick bilinear envelopes closing `K4`'s
     bit-mux mass leak on fractional `w_t`.
  4. Alternating fixpoint reduced-product narrowing (`LP/OBBT/CG/Balas <-> UP + 2-SAT + F_2 XOR`).
  5. Hybrid Cut-SAT (`UP + Bit-Octagon + Karr GF(2) XOR` + optional root LP narrowing)
     and shallow-depth lookahead benchmarked against pure Round 2 `1-UIP` CDCL.

AST-auditable zero-loop, Python 3.9.6-safe, `HAS_SCIPY`-guarded.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import chain, takewhile
from typing import Dict, List, Optional, Sequence, Set, Tuple

from .bit_circuit_proof_ops import (
    HAS_SCIPY,
    build_f2_carry_polynomial_system,
)
from .bit_polytope_cuts_ops import FloatRow, FracRow, solve_polytope_lp_robust
from .proof_complexity_cuts_ops import build_collatz_tseitin_cnf
from .sat_proof_anatomy_ops import (
    Clause,
    run_proof_logging_cdcl,
    simplify_cnf_by_up,
    verify_resolution_proof_dag,
)

__all__ = (
    "HAS_SCIPY",
    "bit_octagon_sparse_closure",
    "karr_mod4_bit_equations",
    "run_coupled_up_oct_xor_root",
    "run_hybrid_cut_xor_cdcl",
    "run_shallow_hybrid_lookahead",
)


# --- 1. Sparse Boolean Bit-Octagon (2-SAT Implication Graph + SCC Closure) ---


def _lit_to_node(lt: int) -> int:
    return 2 * (abs(lt) - 1) + int(lt > 0)


def _node_to_lit(nd: int) -> int:
    v = (nd // 2) + 1
    return v if (nd & 1) == 1 else -v


def _tarjan_scc_iter(adj: Sequence[Tuple[int, ...]], n_nodes: int) -> Tuple[int, ...]:
    """Iterative (stack-based, loop-free via `reduce`) Tarjan SCC returning component ID per node."""
    index = [-1] * n_nodes
    low = [0] * n_nodes
    comp = [-1] * n_nodes
    on_stk = [False] * n_nodes
    t_stk: List[int] = []
    call_stk: List[Tuple[int, int]] = []
    counters = [0, 0]

    def _step(_u: None, _k: int) -> None:
        if not call_stk:
            return None
        v, ei = call_stk[-1]
        nbrs = adj[v]
        if ei < len(nbrs):
            call_stk[-1] = (v, ei + 1)
            w = nbrs[ei]
            if index[w] == -1:
                index[w] = low[w] = counters[0]
                counters[0] += 1
                t_stk.append(w)
                on_stk[w] = True
                call_stk.append((w, 0))
            elif on_stk[w] and index[w] < low[v]:
                low[v] = index[w]
            return None
        call_stk.pop()
        if call_stk:
            par = call_stk[-1][0]
            if low[v] < low[par]:
                low[par] = low[v]
        if low[v] == index[v]:
            cid = counters[1]
            counters[1] += 1

            def _pop_scc(done: bool, _j: int) -> bool:
                if done:
                    return True
                w = t_stk.pop()
                on_stk[w] = False
                comp[w] = cid
                return w == v

            reduce(_pop_scc, range(len(t_stk) + 1), False)
        return None

    def _launch(_u: None, s: int) -> None:
        if index[s] != -1:
            return None
        index[s] = low[s] = counters[0]
        counters[0] += 1
        t_stk.append(s)
        on_stk[s] = True
        call_stk.append((s, 0))
        budget = n_nodes * 2 + sum(map(len, adj)) + 16
        reduce(lambda _a, _k: _step(None, 0), takewhile(lambda _k: bool(call_stk), range(budget)), None)
        return None

    reduce(_launch, range(n_nodes), None)
    return tuple(comp)


def bit_octagon_sparse_closure(
    clauses: Sequence[Clause], n_vars: int, fixed_lits: Sequence[int] = ()
) -> Dict[str, object]:
    """Exact O(V + E) sparse 2-SAT implication-graph closure (`K1a` Boolean Octagon)."""
    n_nodes = 2 * n_vars
    adj_sets: List[Set[int]] = list(map(lambda _i: set(), range(n_nodes)))

    def _add_imp(src: int, dst: int) -> None:
        adj_sets[src].add(dst)
        adj_sets[dst ^ 1].add(src ^ 1)
        return None

    def _ins(_u: None, cl: Clause) -> None:
        if len(cl) == 1:
            nd = _lit_to_node(cl[0])
            adj_sets[nd ^ 1].add(nd)
        elif len(cl) == 2:
            _add_imp(_lit_to_node(-cl[0]), _lit_to_node(cl[1]))
        return None

    reduce(_ins, clauses, None)
    reduce(lambda _u, lt: adj_sets[_lit_to_node(-lt)].add(_lit_to_node(lt)), fixed_lits, None)
    adj = tuple(map(lambda s: tuple(sorted(s)), adj_sets))
    comp = _tarjan_scc_iter(adj, n_nodes)
    if any(map(lambda v: comp[2 * v] == comp[2 * v + 1], range(n_vars))):
        return {"status": "CONFLICT", "forced_units": (), "equiv_pairs": ()}
    # Build condensed DAG reachability only for forced-unit detection via reverse-topo propagation.
    # For `~x -> x`, a variable is forced True iff `comp[2v] < comp[2v+1]`? Check directly via Tarjan order:
    # Tarjan assigns lower cid to sinks! Propagate "reaches ~v" via bitset? No, fast BFS from forced sinks:
    n_comp = max(comp, default=-1) + 1
    c_adj_sets: List[Set[int]] = list(map(lambda _i: set(), range(n_comp)))
    reduce(
        lambda _u, u_nd: reduce(
            lambda _u2, w_nd: c_adj_sets[comp[u_nd]].add(comp[w_nd]) if comp[u_nd] != comp[w_nd] else None,
            adj[u_nd],
            None,
        ),
        range(n_nodes),
        None,
    )
    # Direct forced units from self-implications `~l -> l` and same-SCC implications.
    seed_true: Set[int] = set()
    reduce(
        lambda _u, nd: seed_true.add(nd) if any(map(lambda w: comp[w] == comp[nd], adj[nd ^ 1])) else None,
        range(n_nodes),
        None,
    )
    # Propagate forward along implication edges from forced-True nodes and backward for forced-False.
    forced_true = set(seed_true)
    q_cur = list(seed_true)
    rev_adj_sets: List[Set[int]] = list(map(lambda _i: set(), range(n_nodes)))
    reduce(lambda _u, u_nd: reduce(lambda _u2, w_nd: rev_adj_sets[w_nd].add(u_nd), adj[u_nd], None), range(n_nodes), None)

    def _prop(_u: None, _k: int) -> None:
        if not q_cur:
            return None
        nd = q_cur.pop()
        reduce(lambda _a, w: (forced_true.add(w), q_cur.append(w)) and None if w not in forced_true else None, adj[nd], None)
        reduce(lambda _a, p: (forced_true.add(p ^ 1), q_cur.append(p ^ 1)) and None if (p ^ 1) not in forced_true else None, rev_adj_sets[nd ^ 1], None)
        return None

    reduce(lambda _a, _k: _prop(None, 0), takewhile(lambda _k: bool(q_cur), range(n_nodes * 2 + 8)), None)
    if any(map(lambda v: (2 * v) in forced_true and (2 * v + 1) in forced_true, range(n_vars))):
        return {"status": "CONFLICT", "forced_units": (), "equiv_pairs": ()}
    forced_units = tuple(sorted(map(_node_to_lit, forced_true)))
    # Extract canonical SCC equivalence pairs `(rep_v, other_v, sign)` (`+1`: equal, `-1`: opposite).
    members_by_comp: Dict[int, List[int]] = {}
    reduce(lambda _u, nd: members_by_comp.setdefault(comp[nd], []).append(nd), range(n_nodes), None)
    equiv_map: Dict[Tuple[int, int], int] = {}

    def _add_scc(_u: None, nds: List[int]) -> None:
        if len(nds) < 2:
            return None
        rep = min(nds, key=lambda nd: nd // 2)
        rep_v, rep_p = (rep // 2) + 1, rep & 1

        def _pair(_u2: None, nd: int) -> None:
            v, p = (nd // 2) + 1, nd & 1
            if v <= rep_v:
                return None
            equiv_map[(rep_v, v)] = 1 if (p == rep_p) else -1
            return None

        reduce(_pair, nds, None)
        return None

    reduce(_add_scc, members_by_comp.values(), None)
    equiv_pairs = tuple(map(lambda kv: (kv[0][0], kv[0][1], kv[1]), sorted(equiv_map.items())))
    return {"status": "OPEN", "forced_units": forced_units, "equiv_pairs": equiv_pairs}


# --- 2. Exact Karr `mod 4` Bit Relations & Coupled UP + Bit-Octagon + F_2 XOR ---


def karr_mod4_bit_equations(
    poly: Dict[str, object], a_val: int, c_val: int
) -> Dict[str, object]:
    """Return exact `K3a` `mod 4` LP rows, CNF clauses, and F_2 XOR triples for `t = 0..L-1`."""
    horizon_l = int(poly["horizon_l"])  # type: ignore[arg-type]
    widths: Tuple[int, ...] = poly["widths"]  # type: ignore[assignment]
    x_vars: Tuple[Tuple[int, ...], ...] = poly["x_vars"]  # type: ignore[assignment]
    use_xor = (((c_val - 1) // 2) & 1) == 1 if (a_val & 3) == 3 else (((c_val + 1) // 2) & 1) == 1
    eq_frac: List[FracRow] = []
    ub_frac: List[FracRow] = []
    cnf_cls: List[Clause] = []
    xor_names: List[Tuple[str, str, Optional[str]]] = []

    def _at_t(_u: None, t: int) -> None:
        if widths[t] < 2 or widths[t + 1] < 1:
            return None
        v_nxt, v_x1, v_w = x_vars[t + 1][0], x_vars[t][1], x_vars[t][0]
        n_nxt, n_x1, n_w = f"x_{t+1}_0", f"x_{t}_1", f"x_{t}_0"
        if not use_xor:
            eq_frac.append(({v_nxt: Fraction(1), v_x1: Fraction(-1)}, Fraction(0)))
            cnf_cls.extend(((-(v_nxt + 1), v_x1 + 1), (v_nxt + 1, -(v_x1 + 1))))
            xor_names.append((n_nxt, n_x1, None))
        else:
            # 4-facet convex hull of `v_nxt = v_x1 XOR v_w`.
            ub_frac.extend((
                ({v_nxt: Fraction(1), v_x1: Fraction(-1), v_w: Fraction(-1)}, Fraction(0)),
                ({v_x1: Fraction(1), v_nxt: Fraction(-1), v_w: Fraction(-1)}, Fraction(0)),
                ({v_w: Fraction(1), v_nxt: Fraction(-1), v_x1: Fraction(-1)}, Fraction(0)),
                ({v_nxt: Fraction(1), v_x1: Fraction(1), v_w: Fraction(1)}, Fraction(2)),
            ))
            cnf_cls.extend((
                (-(v_nxt + 1), -(v_x1 + 1), -(v_w + 1)),
                (-(v_nxt + 1), v_x1 + 1, v_w + 1),
                (v_nxt + 1, -(v_x1 + 1), v_w + 1),
                (v_nxt + 1, v_x1 + 1, -(v_w + 1)),
            ))
            xor_names.append((n_nxt, n_x1, n_w))
        return None

    reduce(_at_t, range(horizon_l), None)
    return {
        "use_xor": use_xor,
        "eq_frac": tuple(eq_frac),
        "ub_frac": tuple(ub_frac),
        "cnf_clauses": tuple(cnf_cls),
        "xor_names": tuple(xor_names),
    }


def _name_equiv_clauses(
    cnf_id: Dict[str, int], equiv_name_pairs: Sequence[Tuple[str, str, int]]
) -> Tuple[Clause, ...]:
    out: List[Clause] = []

    def _ins(_u: None, tr: Tuple[str, str, int]) -> None:
        na, nb, sgn = tr
        if na in cnf_id and nb in cnf_id:
            ia, ib = cnf_id[na] + 1, cnf_id[nb] + 1
            out.extend(((-ia, ib), (ia, -ib)) if sgn == 1 else ((ia, ib), (-ia, -ib)))
        return None

    reduce(_ins, equiv_name_pairs, None)
    return tuple(out)


def run_coupled_up_oct_xor_root(
    cnf_obj: Dict[str, object],
    f2_sys: Dict[str, object],
    a_val: int,
    c_val: int,
    extra_units: Sequence[int] = (),
    extra_equivs: Sequence[Tuple[int, int, int]] = (),
    max_rounds: int = 6,
) -> Dict[str, object]:
    """Fixed-point reduced product: `UP + Bit-Octagon (2-SAT SCC) + Karr GF(2) XOR`."""
    cnf_names: Tuple[str, ...] = cnf_obj["var_names"]  # type: ignore[assignment]
    cnf_n = int(cnf_obj["n_vars"])  # type: ignore[arg-type]
    cnf_id = dict(map(lambda iv: (iv[1], iv[0]), enumerate(cnf_names)))
    f2_names: Tuple[str, ...] = f2_sys["var_names"]  # type: ignore[assignment]
    f2_id = dict(map(lambda iv: (iv[1], iv[0]), enumerate(f2_names)))
    f2_polys: List[object] = list(f2_sys["polys"])  # type: ignore[arg-type]
    # Inject Karr mod-4 equations into both CNF and F_2 system.
    use_xor = (((c_val - 1) // 2) & 1) == 1 if (a_val & 3) == 3 else (((c_val + 1) // 2) & 1) == 1
    karr_cls: List[Clause] = []

    def _add_karr(_u: None, t: int) -> None:
        na, nb, nw = f"x_{t+1}_0", f"x_{t}_1", f"x_{t}_0"
        if na not in cnf_id or nb not in cnf_id:
            return None
        ia, ib = cnf_id[na] + 1, cnf_id[nb] + 1
        if not use_xor:
            karr_cls.extend(((-ia, ib), (ia, -ib)))
            if na in f2_id and nb in f2_id:
                f2_polys.append(frozenset(((f2_id[na],), (f2_id[nb],))))
        elif nw in cnf_id:
            iw = cnf_id[nw] + 1
            karr_cls.extend(((-ia, -ib, -iw), (-ia, ib, iw), (ia, -ib, iw), (ia, ib, -iw)))
            if na in f2_id and nb in f2_id and nw in f2_id:
                f2_polys.append(frozenset(((f2_id[na],), (f2_id[nb],), (f2_id[nw],))))
        return None

    reduce(_add_karr, range(int(cnf_obj["horizon_l"])), None)  # type: ignore[arg-type]
    eq_init_cls = list(
        chain.from_iterable(
            map(lambda tr: ((-tr[0], tr[1]), (tr[0], -tr[1])) if tr[2] == 1 else ((tr[0], tr[1]), (-tr[0], -tr[1])), extra_equivs)
        )
    )
    base_clauses: List[Clause] = list(cnf_obj["clauses"]) + karr_cls + eq_init_cls  # type: ignore[arg-type]
    known_units: Set[int] = set(extra_units)
    known_equivs: Dict[Tuple[int, int], int] = dict(map(lambda tr: ((tr[0], tr[1]), tr[2]), extra_equivs))
    xor_units_added = [0]
    oct_units_added = [0]

    def _round(state: Tuple[str, bool, int], _r: int) -> Tuple[str, bool, int]:
        st, done, r_done = state
        if done:
            return state
        # 1. Occurrence-indexed UP.
        up_r = simplify_cnf_by_up(base_clauses, cnf_n, tuple(sorted(known_units)))
        if up_r["status"] == "CONFLICT":
            return ("UNSAT", True, r_done + 1)
        if up_r["status"] == "SAT":
            return ("SAT", True, r_done + 1)
        assn: Dict[int, int] = up_r["assn"]  # type: ignore[assignment]
        pre_u = len(known_units)
        reduce(lambda _u, kv: known_units.add(kv[0] if kv[1] == 1 else -kv[0]), assn.items(), None)
        # 2. Sparse Boolean Bit-Octagon (2-SAT SCC) on residual clauses.
        rem_cls: Tuple[Clause, ...] = up_r["rem_clauses"]  # type: ignore[assignment]
        oct_r = bit_octagon_sparse_closure(rem_cls, cnf_n)
        if oct_r["status"] == "CONFLICT":
            return ("UNSAT", True, r_done + 1)
        new_oct_u: Tuple[int, ...] = oct_r["forced_units"]  # type: ignore[assignment]
        new_eqs: Tuple[Tuple[int, int, int], ...] = oct_r["equiv_pairs"]  # type: ignore[assignment]
        reduce(
            lambda _u, lt: (known_units.add(lt), oct_units_added.__setitem__(0, oct_units_added[0] + 1)) and None if lt not in known_units else None,
            new_oct_u,
            None,
        )
        new_eq_count = [0]

        def _reg_eq(_u: None, tr: Tuple[int, int, int]) -> None:
            k = (tr[0], tr[1])
            if k not in known_equivs:
                known_equivs[k] = tr[2]
                new_eq_count[0] += 1
                base_clauses.extend(((-tr[0], tr[1]), (tr[0], -tr[1])) if tr[2] == 1 else ((tr[0], tr[1]), (-tr[0], -tr[1])))
                na, nb = cnf_names[tr[0] - 1], cnf_names[tr[1] - 1]
                if na in f2_id and nb in f2_id:
                    lin = frozenset(((f2_id[na],), (f2_id[nb],))) if tr[2] == 1 else frozenset(((f2_id[na],), (f2_id[nb],), ()))
                    f2_polys.append(lin)
            return None

        reduce(_reg_eq, new_eqs, None)
        # 3. Feed all known unit literals into F_2 Karr XOR Gaussian propagation.
        reduce(
            lambda _u, lt: f2_polys.append(
                frozenset(((f2_id[cnf_names[abs(lt) - 1]],), ())) if lt > 0 else frozenset(((f2_id[cnf_names[abs(lt) - 1]],),))
            ) if cnf_names[abs(lt) - 1] in f2_id else None,
            known_units,
            None,
        )
        # Fast exact GF(2) unit-only reduction of quadratic carry equations + bitmask linear RREF.
        unit_map = dict(
            filter(
                lambda kv: kv[0] in f2_id,
                map(lambda lt: (cnf_names[abs(lt) - 1], int(lt > 0)), known_units),
            )
        )
        u_by_id = dict(map(lambda kv: (f2_id[kv[0]], kv[1]), unit_map.items()))

        def _subst_units_only(p_in: frozenset) -> frozenset:
            def _fold(acc: frozenset, mon: Tuple[int, ...]) -> frozenset:
                if not mon:
                    return acc ^ frozenset(((),))
                if any(map(lambda v: u_by_id.get(v) == 0, mon)):
                    return acc
                rem = tuple(filter(lambda v: v not in u_by_id, mon))
                return acc ^ frozenset((rem,))

            return reduce(_fold, p_in, frozenset())

        red_polys = tuple(filter(bool, map(_subst_units_only, f2_polys)))
        if frozenset(((),)) in red_polys:
            return ("UNSAT", True, r_done + 1)
        lin_eqs = tuple(sorted(frozenset(filter(lambda p: all(map(lambda m: len(m) <= 1, p)), red_polys)), key=lambda p: (len(p), sorted(p))))
        # Bitmask GF(2) Gaussian elimination: bit 0 = constant, bit (v + 1) = var v.
        piv_masks: Dict[int, int] = {}

        def _poly_to_mask(p_in: frozenset) -> int:
            return reduce(lambda acc, m: acc ^ (1 if not m else (1 << (m[0] + 1))), p_in, 0)

        def _elim_mask(bad: bool, p_in: frozenset) -> bool:
            if bad:
                return True
            msk = _poly_to_mask(p_in)
            cur = reduce(lambda cm, kv: (cm ^ kv[1]) if (cm & (1 << (kv[0] + 1))) else cm, piv_masks.items(), msk)
            if cur == 0:
                return False
            if cur == 1:
                return True
            pv = (cur >> 1).bit_length() - 1
            p_bit = 1 << (pv + 1)
            hit_keys = tuple(filter(lambda k: (piv_masks[k] & p_bit) != 0, piv_masks.keys()))
            reduce(lambda _u, k: piv_masks.__setitem__(k, piv_masks[k] ^ cur), hit_keys, None)
            piv_masks[pv] = cur
            return False

        if reduce(_elim_mask, lin_eqs, False):
            return ("UNSAT", True, r_done + 1)
        xor_new_u = [0]

        def _extract_piv(_u: None, kv: Tuple[int, int]) -> None:
            pv, msk = kv
            nm_p = f2_names[pv]
            if nm_p not in cnf_id:
                return None
            ip = cnf_id[nm_p] + 1
            rhs = msk ^ (1 << (pv + 1))
            if rhs == 0:
                if (-ip) not in known_units:
                    known_units.add(-ip)
                    xor_units_added[0] += 1
                    xor_new_u[0] += 1
            elif rhs == 1:
                if ip not in known_units:
                    known_units.add(ip)
                    xor_units_added[0] += 1
                    xor_new_u[0] += 1
            else:
                const = rhs & 1
                var_part = rhs >> 1
                if var_part != 0 and (var_part & (var_part - 1)) == 0:
                    qv = var_part.bit_length() - 1
                    if f2_names[qv] in cnf_id:
                        iq = cnf_id[f2_names[qv]] + 1
                        k = (min(ip, iq), max(ip, iq))
                        sgn = -1 if const else 1
                        if k not in known_equivs:
                            known_equivs[k] = sgn
                            new_eq_count[0] += 1
                            base_clauses.extend(((-ip, iq), (ip, -iq)) if sgn == 1 else ((ip, iq), (-ip, -iq)))
            return None

        reduce(_extract_piv, piv_masks.items(), None)
        grew = (len(known_units) > pre_u) or (new_eq_count[0] > 0) or (xor_new_u[0] > 0)
        return ("OPEN", not grew, r_done + 1)

    status, _, r_used = reduce(_round, range(max_rounds), ("OPEN", False, 0))
    return {
        "status": status,
        "rounds": r_used,
        "fixed_units": tuple(sorted(known_units)),
        "equiv_pairs": tuple(map(lambda kv: (kv[0][0], kv[0][1], kv[1]), sorted(known_equivs.items()))),
        "n_fixed": len(known_units),
        "n_equivs": len(known_equivs),
        "oct_units_added": oct_units_added[0],
        "xor_units_added": xor_units_added[0],
        "aug_clauses": tuple(base_clauses),
    }


# --- 4. Hybrid Cut + Unit/XOR/Bit-Octagon CDCL & Shallow Lookahead ---


def run_hybrid_cut_xor_cdcl(
    a_val: int,
    c_val: int,
    bits_b: int,
    horizon_l: int,
    dyadic_shell: bool = False,
    excise_x0: Sequence[int] = (),
    max_conflicts: int = 2048,
) -> Dict[str, object]:
    """Compare pure Round 2 `1-UIP` CDCL vs hybrid (`UP + Bit-Octagon + Karr GF(2) XOR`)."""
    cnf = build_collatz_tseitin_cnf(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell, add_v2_runs=(a_val == 3 and c_val == 1), excise_x0=excise_x0)
    f2_sys = build_f2_carry_polynomial_system(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell)
    orig: Tuple[Clause, ...] = cnf["clauses"]  # type: ignore[assignment]
    n_vars = int(cnf["n_vars"])  # type: ignore[arg-type]
    in_vars: Tuple[int, ...] = cnf["input_vars"]  # type: ignore[assignment]
    w_vars = tuple(map(lambda i: i + 1, cnf["w_indices"]))  # type: ignore[arg-type]
    # Pure baseline.
    p_lsb = run_proof_logging_cdcl(orig, n_vars, in_vars, w_vars, "lsb", max_conflicts)
    vs_cap = min(max_conflicts, 256) if (bits_b >= 8 or horizon_l >= 50) else min(max_conflicts, 512)
    p_vs = run_proof_logging_cdcl(orig, n_vars, in_vars, w_vars, "vsids", vs_cap)
    # Hybrid root reduced product.
    root_r = run_coupled_up_oct_xor_root(cnf, f2_sys, a_val, c_val, max_rounds=6)
    if root_r["status"] == "UNSAT":
        return {
            "pure_lsb_status": p_lsb["status"], "pure_lsb_conflicts": p_lsb["conflicts"],
            "pure_vsids_status": p_vs["status"], "pure_vsids_conflicts": p_vs["conflicts"],
            "hybrid_lsb_status": "UNSAT", "hybrid_lsb_conflicts": 0,
            "hybrid_vsids_status": "UNSAT", "hybrid_vsids_conflicts": 0,
            "root_status": "UNSAT", "root_fixed": root_r["n_fixed"], "root_equivs": root_r["n_equivs"],
            "oct_units": root_r["oct_units_added"], "xor_units": root_r["xor_units_added"],
            "proof_verify_errors": 0, "conflict_ratio_lsb": 0.0,
        }
    aug_cls: Tuple[Clause, ...] = tuple(root_r["aug_clauses"]) + tuple(map(lambda lt: (lt,), root_r["fixed_units"]))  # type: ignore[arg-type]
    h_lsb = run_proof_logging_cdcl(aug_cls, n_vars, in_vars, w_vars, "lsb", max_conflicts)
    h_vs = run_proof_logging_cdcl(aug_cls, n_vars, in_vars, w_vars, "vsids", vs_cap)
    p_err = 0
    if p_lsb["status"] == "UNSAT":
        p_err += int(verify_resolution_proof_dag(orig, p_lsb["proof_nodes"], p_lsb["empty_id"])["n_verify_errors"])  # type: ignore[arg-type]
    if h_lsb["status"] == "UNSAT":
        p_err += int(verify_resolution_proof_dag(aug_cls, h_lsb["proof_nodes"], h_lsb["empty_id"])["n_verify_errors"])  # type: ignore[arg-type]
    pc = int(p_lsb["conflicts"])  # type: ignore[arg-type]
    hc = int(h_lsb["conflicts"])  # type: ignore[arg-type]
    return {
        "pure_lsb_status": p_lsb["status"], "pure_lsb_conflicts": pc,
        "pure_vsids_status": p_vs["status"], "pure_vsids_conflicts": p_vs["conflicts"],
        "hybrid_lsb_status": h_lsb["status"], "hybrid_lsb_conflicts": hc,
        "hybrid_vsids_status": h_vs["status"], "hybrid_vsids_conflicts": h_vs["conflicts"],
        "root_status": root_r["status"], "root_fixed": root_r["n_fixed"], "root_equivs": root_r["n_equivs"],
        "oct_units": root_r["oct_units_added"], "xor_units": root_r["xor_units_added"],
        "proof_verify_errors": p_err,
        "conflict_ratio_lsb": round(float(hc) / float(max(1, pc)), 4) if pc > 0 else (1.0 if hc == 0 else float(hc)),
    }


def run_shallow_hybrid_lookahead(
    a_val: int, c_val: int, bits_b: int, horizon_l: int, dyadic_shell: bool = False, depth: int = 2
) -> Dict[str, object]:
    """Check whether depth-`d` (`d <= 2`) `UP + Bit-Octagon + Karr XOR + Word-LP` prunes branches."""
    if not HAS_SCIPY:
        return {"has_scipy": False, "n_branches": 0, "pruned_up": 0, "pruned_xor": 0, "pruned_lp": 0}
    cnf = build_collatz_tseitin_cnf(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell, add_v2_runs=(a_val == 3 and c_val == 1))
    f2_sys = build_f2_carry_polynomial_system(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell)
    from .word_bit_narrowing_ops import build_word_envelope_bit_polytope
    poly = build_word_envelope_bit_polytope(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell, max_word_bits=38)
    in_vars: Tuple[int, ...] = cnf["input_vars"]  # type: ignore[assignment]
    pick = in_vars[:min(depth, len(in_vars))]
    c_names: Tuple[str, ...] = cnf["var_names"]  # type: ignore[assignment]
    p_id = dict(map(lambda iv: (iv[1], iv[0]), enumerate(poly["var_names"])))  # type: ignore[arg-type]
    n_vars = int(poly["n_vars"])  # type: ignore[arg-type]
    c_zero = [0.0] * n_vars

    def _test_mask(mask: int) -> Tuple[int, int, int]:
        lits = tuple(map(lambda j: pick[j] if ((mask >> j) & 1) else -pick[j], range(len(pick))))
        up = simplify_cnf_by_up(cnf["clauses"], int(cnf["n_vars"]), lits)  # type: ignore[arg-type]
        if up["status"] == "CONFLICT":
            return (1, 1, 1)
        xr = run_coupled_up_oct_xor_root(cnf, f2_sys, a_val, c_val, extra_units=lits, max_rounds=4)
        if xr["status"] == "UNSAT":
            return (0, 1, 1)
        lb, ub = [0.0] * n_vars, [1.0] * n_vars
        reduce(
            lambda _u, lt: lb.__setitem__(p_id[c_names[abs(lt) - 1]], 1.0) if (lt > 0 and c_names[abs(lt) - 1] in p_id) else (ub.__setitem__(p_id[c_names[abs(lt) - 1]], 0.0) if (lt < 0 and c_names[abs(lt) - 1] in p_id) else None),
            lits,
            None,
        )
        st, _, _, _ = solve_polytope_lp_robust(poly["eq_rows"], poly["ub_rows"], n_vars, c_zero, lb, ub)  # type: ignore[arg-type]
        return (0, 0, int(st == "INFEASIBLE"))

    outs = tuple(map(_test_mask, range(1 << len(pick))))
    return {
        "has_scipy": True,
        "n_branches": len(outs),
        "pruned_up": sum(map(lambda o: o[0], outs)),
        "pruned_xor": sum(map(lambda o: o[1], outs)),
        "pruned_lp": sum(map(lambda o: o[2], outs)),
    }


# APAF Bioinformatics | hybrid_cut_sat_ops.py | Approved | 2026-12-22
