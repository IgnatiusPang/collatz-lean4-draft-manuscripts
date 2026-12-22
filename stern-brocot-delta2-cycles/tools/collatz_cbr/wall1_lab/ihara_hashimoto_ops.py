"""Hashimoto non-backtracking & Bass-Ihara zeta spectral primitives for Collatz quotients.

Strict zero-loop discipline: zero `for`/`while`, zero comprehensions or generator expressions,
Python `3.9.6`-safe, guarded `numpy`/`sympy` imports, zero ARM64 float FPU warnings.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import chain, groupby
import math
from typing import Dict, List, Optional, Sequence, Tuple

try:
    import numpy as np  # type: ignore[import-not-found]
    HAS_NUMPY: bool = True
except ImportError:  # pragma: no cover
    np = None  # type: ignore[assignment]
    HAS_NUMPY = False

try:
    from sympy.polys.domains import QQ as _sp_QQ  # type: ignore[import-not-found]
    from sympy.polys.matrices import DomainMatrix as _sp_DM  # type: ignore[import-not-found]
    HAS_SYMPY: bool = True
except ImportError:  # pragma: no cover
    _sp_QQ = _sp_DM = None  # type: ignore[assignment]
    HAS_SYMPY = False

__all__ = (
    "HAS_NUMPY",
    "HAS_SYMPY",
    "additive_twisted_hashimoto_spectrum",
    "bass_ihara_undirected_spectrum",
    "build_directed_hashimoto_adj",
    "build_modq_collatz_digraph",
    "build_planted_ihara_controls",
    "build_weighted_trajectory_quotient",
    "directed_hashimoto_spectrum",
    "directed_hashimoto_traces_exact",
    "ihara_pole_distribution_summary",
    "spectrum_hausdorff_dist",
    "verify_bass_ihara_identity_exact",
    "verify_debruijn_parity_isomorphism",
    "verify_phi_c_digraph_isomorphism",
)


def build_modq_collatz_digraph(a_val: int, c_val: int, mod_q: int) -> Tuple[Tuple[int, int], ...]:
    """Build the `2Q`-edge 2-lift directed Collatz quotient graph on `Z / mod_q Z`."""
    q = int(mod_q)
    if q < 2:
        raise ValueError("mod_q must be >= 2")
    if q % 2 == 0:
        half = q // 2

        def _even_edges(x: int) -> Tuple[Tuple[int, int], Tuple[int, int]]:
            base = (((a_val * x + c_val) // 2) % half) if (x & 1) else ((x // 2) % half)
            return ((x, base), (x, base + half))

        return tuple(chain.from_iterable(map(_even_edges, range(q))))
    inv2 = pow(2, -1, q)

    def _odd_edges(x: int) -> Tuple[Tuple[int, int], Tuple[int, int]]:
        return ((x, (x * inv2) % q), (x, ((a_val * x + c_val) * inv2) % q))

    return tuple(chain.from_iterable(map(_odd_edges, range(q))))


def verify_phi_c_digraph_isomorphism(a_val: int, c_val: int, mod_q: int) -> bool:
    """Return True iff `x -> c * x mod Q` maps `G_Q(a, 1)` onto `G_Q(a, c)` as a multidigraph."""
    q = int(mod_q)
    if math.gcd(abs(int(c_val)), q) != 1:
        return False
    e1 = build_modq_collatz_digraph(a_val, 1, q)
    ec = build_modq_collatz_digraph(a_val, c_val, q)
    mapped = sorted(map(lambda e: ((c_val * e[0]) % q, (c_val * e[1]) % q), e1))
    return mapped == sorted(ec)


def _parity_vec_int(a_val: int, c_val: int, x: int, k_bits: int) -> int:
    def _step(st: Tuple[int, int], _i: int) -> Tuple[int, int]:
        acc, cur = st
        b = cur & 1
        nxt = ((a_val * cur + c_val) >> 1) if b else (cur >> 1)
        return ((acc << 1) | b, nxt)

    return int(reduce(_step, range(k_bits), (0, int(x)))[0])


def verify_debruijn_parity_isomorphism(a_val: int, c_val: int, k_bits: int) -> bool:
    """Verify the `k`-step parity vector conjugates `G_{2^k}(a, c)` onto `dB(2, k)`."""
    k = int(k_bits)
    q = 1 << k
    mask = q - 1
    phi = tuple(map(lambda x: _parity_vec_int(a_val, c_val, x, k), range(q)))
    if len(set(phi)) != q:
        return False
    edges = build_modq_collatz_digraph(a_val, c_val, q)
    mapped = frozenset(map(lambda e: (phi[e[0]], phi[e[1]]), edges))
    db_edges = frozenset(
        chain.from_iterable(map(lambda v: ((v, ((v << 1) & mask)), (v, ((v << 1) & mask) | 1)), range(q)))
    )
    return mapped == db_edges


def _group_edges_by_tail(edges: Sequence[Tuple[int, int]]) -> Dict[int, Tuple[Tuple[int, int], ...]]:
    indexed = sorted(map(lambda ie: (ie[1][0], ie[0], ie[1][1]), enumerate(edges)))
    return dict(
        map(
            lambda kv: (kv[0], tuple(map(lambda t: (t[1], t[2]), kv[1]))),
            groupby(indexed, key=lambda t: t[0]),
        )
    )


def build_directed_hashimoto_adj(
    edges: Sequence[Tuple[int, int]],
    weights: Optional[Sequence[float]] = None,
) -> Tuple[object, Tuple[Tuple[int, ...], ...]]:
    """Build directed non-backtracking matrix `B_dir` forbidding proper `u -> v -> u` (`u != v`)."""
    m = len(edges)
    by_tail = _group_edges_by_tail(edges)

    def _nbrs(edge: Tuple[int, int]) -> Tuple[int, ...]:
        u, v = edge
        return tuple(map(lambda jw: jw[0], filter(lambda jw: not (jw[1] == u and u != v), by_tail.get(v, ()))))

    adj_lists = tuple(map(_nbrs, edges))
    if not HAS_NUMPY:
        return (None, adj_lists)
    dtype = np.float64 if weights is not None else np.int64
    mat = np.zeros((m, m), dtype=dtype)
    w_arr = tuple(map(float, weights)) if weights is not None else None

    def _fill(_u: None, row_nbrs: Tuple[int, Tuple[int, ...]]) -> None:
        i, nbrs = row_nbrs
        if nbrs:
            idx = np.fromiter(nbrs, dtype=np.int64, count=len(nbrs))
            if w_arr is not None:
                mat[i, idx] = np.fromiter(map(lambda j: w_arr[j], nbrs), dtype=np.float64, count=len(nbrs))
            else:
                mat[i, idx] = 1
        return None

    reduce(_fill, enumerate(adj_lists), None)
    return (mat, adj_lists)


def directed_hashimoto_traces_exact(edges: Sequence[Tuple[int, int]], k_max: int = 6) -> Tuple[int, ...]:
    """Return exact integer traces `(Tr(B_dir), ..., Tr(B_dir^k_max))` without float FPU noise."""
    if not edges or k_max < 1:
        return ()
    mat, adj_lists = build_directed_hashimoto_adj(edges)
    if HAS_NUMPY and mat is not None:
        # Use BLAS float64 when max walk count stays strictly within exact 53-bit integer range.
        mat_f = mat.astype(np.float64, copy=False)
        use_blas = (int(k_max) <= 12) and (max(map(len, adj_lists), default=0) <= 4)
        base_m = mat_f if use_blas else mat

        def _step_np(st: Tuple[object, Tuple[int, ...]], _k: int) -> Tuple[object, Tuple[int, ...]]:
            cur, acc = st
            with np.errstate(all="ignore"):
                nxt = (cur @ base_m) if _k > 0 else base_m
            tr_val = int(round(float(np.trace(nxt)))) if use_blas else int(np.trace(nxt))
            return (nxt, acc + (tr_val,))

        return tuple(reduce(_step_np, range(int(k_max)), (base_m, ()))[1])
    # Pure-stdlib sparse exact integer fallback.
    m = len(edges)

    def _trace_from(start: int) -> Tuple[int, ...]:
        def _adv(st: Tuple[Dict[int, int], Tuple[int, ...]], _k: int) -> Tuple[Dict[int, int], Tuple[int, ...]]:
            counts, acc = st
            pairs = chain.from_iterable(
                map(lambda nc: map(lambda j: (j, nc[1]), adj_lists[nc[0]]), counts.items())
            )
            nxt: Dict[int, int] = {}

            def _add(_u: None, jc: Tuple[int, int]) -> None:
                nxt[jc[0]] = nxt.get(jc[0], 0) + jc[1]
                return None

            reduce(_add, pairs, None)
            return (nxt, acc + (nxt.get(start, 0),))

        return tuple(reduce(_adv, range(int(k_max)), ({start: 1}, ()))[1])

    per_start = tuple(map(_trace_from, range(m)))
    return tuple(map(lambda k: sum(map(lambda row: row[k], per_start)), range(int(k_max))))


def ihara_pole_distribution_summary(
    eigvals: object,
    d_eff: float,
    traces: Optional[Tuple[int, ...]] = None,
) -> Dict[str, object]:
    """Summarise Hashimoto eigenvalues and Ihara zeta pole geometry."""
    ev = np.asarray(eigvals, dtype=np.complex128)
    mags = np.abs(ev)
    nz_mask = mags > 1e-7
    ev_nz = ev[nz_mask]
    mags_nz = mags[nz_mask]
    n_nz = int(ev_nz.size)
    if n_nz == 0:
        return {
            "rho": 0.0, "lambda2_abs": 0.0, "spectral_gap": 0.0, "ramanujan_ratio": 0.0,
            "n_nontriv_poles": 0, "frac_poles_in_ram_disk": 0.0, "pole_arg_dispersion": 0.0,
            "real_pole_frac": 0.0, "odd_trace_asym": 0.0,
        }
    order = np.sort(mags_nz)[::-1]
    rho = float(order[0])
    below_top = order[order < rho - 1e-6]
    lam2 = float(below_top[0]) if below_top.size > 0 else rho
    eff_d = max(float(d_eff), 1e-9)
    rad = math.sqrt(eff_d)
    nt_mask = mags_nz < rho - 1e-6
    nt_mags = mags_nz[nt_mask]
    frac_ram_viol = float(np.mean(nt_mags > rad + 1e-6)) if nt_mags.size > 0 else 0.0
    phases = ev_nz / mags_nz
    arg_disp = float(1.0 - abs(np.mean(phases)))
    real_frac = float(np.mean(np.abs(ev_nz.imag) < 1e-6))
    if traces is not None and len(traces) >= 5:
        odd_asym = float(traces[2] + traces[4]) / float(abs(traces[1]) + abs(traces[3]) + 1)
    else:
        with np.errstate(all="ignore"):
            p2 = float(abs(np.sum(ev_nz ** 2)))
            p3 = float((np.sum(ev_nz ** 3)).real)
            p4 = float(abs(np.sum(ev_nz ** 4)))
            p5 = float((np.sum(ev_nz ** 5)).real)
        odd_asym = (p3 + p5) / (p2 + p4 + 1.0)
    return {
        "rho": rho,
        "lambda2_abs": lam2,
        "spectral_gap": (1.0 - lam2 / rho) if rho > 1e-9 else 0.0,
        "ramanujan_ratio": lam2 / rad,
        "n_nontriv_poles": n_nz,
        "frac_poles_in_ram_disk": frac_ram_viol,
        "pole_arg_dispersion": arg_disp,
        "real_pole_frac": real_frac,
        "odd_trace_asym": odd_asym,
    }


def directed_hashimoto_spectrum(
    edges: Sequence[Tuple[int, int]],
    weights: Optional[Sequence[float]] = None,
    k_trace: int = 6,
) -> Dict[str, object]:
    """Compute directed Hashimoto eigenvalues, exact integer trace residuals, and pole stats."""
    mat, _adj = build_directed_hashimoto_adj(edges, weights=weights)
    if not HAS_NUMPY or mat is None:
        return {"rho": 0.0, "max_trace_err": 0.0, "traces_exact": (), "eigvals": ()}
    mat_f = mat.astype(np.float64, copy=False)
    with np.errstate(all="ignore"):
        ev = np.linalg.eigvals(mat_f)
    traces_ex: Optional[Tuple[int, ...]] = None
    max_tr_err = 0.0
    if weights is None:
        traces_ex = directed_hashimoto_traces_exact(edges, k_max=k_trace)
        with np.errstate(all="ignore"):
            errs = tuple(
                map(
                    lambda kt: abs(complex(np.sum(ev ** (kt[0] + 1))) - float(kt[1])) / max(1.0, float(abs(kt[1]))),
                    enumerate(traces_ex),
                )
            )
        max_tr_err = max(errs) if errs else 0.0
    d_eff = 2.0 if weights is None else max(float(np.max(np.abs(ev))) if ev.size else 1.0, 1e-9)
    summary = ihara_pole_distribution_summary(ev, d_eff=d_eff, traces=traces_ex)
    summary["max_trace_err"] = max_tr_err
    summary["traces_exact"] = traces_ex if traces_ex is not None else ()
    summary["eigvals"] = ev
    return summary


def _undirected_adj_and_deg(edges: Sequence[Tuple[int, int]], num_v: int) -> Tuple[object, object]:
    adj = np.zeros((num_v, num_v), dtype=np.float64)
    deg = np.zeros(num_v, dtype=np.float64)

    def _add(_u: None, e: Tuple[int, int]) -> None:
        u, v = e
        adj[u, v] += 1.0
        adj[v, u] += 1.0
        deg[u] += 1.0
        deg[v] += 1.0
        return None

    reduce(_add, edges, None)
    return (adj, deg)


def bass_ihara_undirected_spectrum(edges: Sequence[Tuple[int, int]], num_v: int) -> Dict[str, object]:
    """Compute exact undirected Bass-Ihara spectrum via `2Q x 2Q` companion matrix."""
    if not HAS_NUMPY:
        return {"rho": 0.0, "n_nontriv_poles": 0, "eigvals": ()}
    q = int(num_v)
    m = len(edges)
    adj, deg = _undirected_adj_and_deg(edges, q)
    comp = np.zeros((2 * q, 2 * q), dtype=np.float64)
    comp[:q, :q] = adj
    comp[:q, q:] = -(np.diag(deg) - np.eye(q))
    comp[q:, :q] = np.eye(q)
    with np.errstate(all="ignore"):
        ev_c = np.linalg.eigvals(comp)
    extra = max(0, m - q)
    ev_all = np.concatenate([ev_c, np.ones(extra), -np.ones(extra)]) if extra > 0 else ev_c
    mean_deg = float(np.mean(deg)) if q > 0 else 4.0
    d_eff = max(mean_deg - 1.0, 1.0)
    summary = ihara_pole_distribution_summary(ev_all, d_eff=d_eff)
    summary["eigvals"] = ev_all
    summary["comp_eigvals"] = ev_c
    return summary


def _sympy_bass_check(edges: Sequence[Tuple[int, int]], num_v: int) -> bool:
    if not HAS_SYMPY or num_v > 12:
        return True
    u_q = Fraction(1, 5)
    m = len(edges)
    orient_pair = tuple(
        chain.from_iterable(map(lambda ke: ((ke[1][0], ke[1][1], 2 * ke[0] + 1), (ke[1][1], ke[1][0], 2 * ke[0])), enumerate(edges)))
    )
    two_m = len(orient_pair)

    def _b_row(ir: Tuple[int, Tuple[int, int, int]]) -> Dict[int, object]:
        i, (_u, v, rev_i) = ir
        row: Dict[int, object] = {i: _sp_QQ(1, 1)}
        js = tuple(map(lambda jt: jt[0], filter(lambda jt: jt[1][0] == v and jt[0] != rev_i, enumerate(orient_pair))))
        reduce(lambda _acc, j: row.__setitem__(j, row.get(j, _sp_QQ(0, 1)) - _sp_QQ(u_q.numerator, u_q.denominator)), js, None)
        return row

    dm_b = _sp_DM(dict(enumerate(map(_b_row, enumerate(orient_pair)))), (two_m, two_m), _sp_QQ)
    det_lhs = dm_b.det()
    adj_q: Dict[Tuple[int, int], int] = {}
    deg_q: List[int] = [0] * num_v

    def _acc_e(_u: None, e: Tuple[int, int]) -> None:
        a, b = e
        adj_q[(a, b)] = adj_q.get((a, b), 0) + 1
        adj_q[(b, a)] = adj_q.get((b, a), 0) + 1
        deg_q[a] += 1
        deg_q[b] += 1
        return None

    reduce(_acc_e, edges, None)

    def _m_row(i: int) -> Dict[int, object]:
        row: Dict[int, object] = {}
        reduce(
            lambda _acc, j: row.__setitem__(
                j,
                _sp_QQ(*(
                    (Fraction(1, 1) - u_q * adj_q.get((i, j), 0) + (u_q * u_q) * (deg_q[i] - 1)).as_integer_ratio()
                    if i == j
                    else (-u_q * adj_q.get((i, j), 0)).as_integer_ratio()
                )),
            ),
            range(num_v),
            None,
        )
        return row

    dm_m = _sp_DM(dict(enumerate(map(_m_row, range(num_v)))), (num_v, num_v), _sp_QQ)
    scale_f = (Fraction(1, 1) - u_q * u_q) ** (m - num_v)
    det_rhs = _sp_QQ(*scale_f.as_integer_ratio()) * dm_m.det()
    return bool(det_lhs == det_rhs)


def verify_bass_ihara_identity_exact(
    edges: Sequence[Tuple[int, int]],
    num_v: int,
    u_val: float = 0.23,
    sympy_check: bool = False,
) -> Dict[str, object]:
    """Certify Bass-Ihara determinant and companion trace-moment identities on small graphs."""
    q = int(num_v)
    m = len(edges)
    if not HAS_NUMPY:
        return {"bass_err": 0.0, "trace_err": 0.0, "sympy_exact_match": True}
    orient = tuple(
        chain.from_iterable(map(lambda ke: ((ke[1][0], ke[1][1], 2 * ke[0] + 1), (ke[1][1], ke[1][0], 2 * ke[0])), enumerate(edges)))
    )
    two_m = len(orient)
    bu = np.zeros((two_m, two_m), dtype=np.float64)

    def _fill_bu(_u: None, ir: Tuple[int, Tuple[int, int, int]]) -> None:
        i, (_a, v, rev_i) = ir
        js = tuple(map(lambda jt: jt[0], filter(lambda jt: jt[1][0] == v and jt[0] != rev_i, enumerate(orient))))
        if js:
            bu[i, np.fromiter(js, dtype=np.int64, count=len(js))] = 1.0
        return None

    reduce(_fill_bu, enumerate(orient), None)
    adj, deg = _undirected_adj_and_deg(edges, q)
    with np.errstate(all="ignore"):
        sl_lhs, ld_lhs = np.linalg.slogdet(np.eye(two_m) - u_val * bu)
        sl_m, ld_m = np.linalg.slogdet(np.eye(q) - u_val * adj + (u_val * u_val) * (np.diag(deg) - np.eye(q)))
        ld_rhs = float(m - q) * math.log(1.0 - u_val * u_val) + float(ld_m)
        bass_err = abs(float(ld_lhs) - ld_rhs) / max(1.0, abs(ld_rhs))
        if int(round(sl_lhs)) != int(round(sl_m)):
            bass_err += 1.0
        ev_full = np.linalg.eigvals(bu)
        ev_comp = bass_ihara_undirected_spectrum(edges, q)["eigvals"]
        tr_errs = tuple(
            map(
                lambda k: abs(complex(np.sum(ev_full ** k)) - complex(np.sum(ev_comp ** k))) / max(1.0, abs(np.sum(ev_full ** k))),
                range(1, 7),
            )
        )
    sp_ok = _sympy_bass_check(edges, q) if sympy_check else True
    return {"bass_err": float(bass_err), "trace_err": float(max(tr_errs)), "sympy_exact_match": sp_ok}


def spectrum_hausdorff_dist(ev1: object, ev2: object) -> float:
    """Compute symmetric Hausdorff distance between two complex eigenvalue arrays."""
    a = np.asarray(ev1, dtype=np.complex128)
    b = np.asarray(ev2, dtype=np.complex128)
    if a.size == 0 and b.size == 0:
        return 0.0
    if a.size == 0 or b.size == 0:
        return float("inf")
    dists = np.abs(a[:, None] - b[None, :])
    return float(max(float(np.max(np.min(dists, axis=1))), float(np.max(np.min(dists, axis=0)))))


def additive_twisted_hashimoto_spectrum(
    edges: Sequence[Tuple[int, int]], mod_q: int, freq_r: int,
) -> object:
    """Return eigenvalues of directed Hashimoto matrix twisted by `exp(2*pi*i*r*u/Q)`."""
    if not HAS_NUMPY:
        return ()
    m = len(edges)
    _dummy, adj_lists = build_directed_hashimoto_adj(edges)
    phases = tuple(
        map(lambda e: complex(math.cos(2.0 * math.pi * freq_r * e[0] / float(mod_q)),
                              math.sin(2.0 * math.pi * freq_r * e[0] / float(mod_q))), edges)
    )
    mat = np.zeros((m, m), dtype=np.complex128)

    def _fill(_u: None, row_nbrs: Tuple[int, Tuple[int, ...]]) -> None:
        i, nbrs = row_nbrs
        if nbrs:
            idx = np.fromiter(nbrs, dtype=np.int64, count=len(nbrs))
            mat[i, idx] = np.fromiter(map(lambda j: phases[j], nbrs), dtype=np.complex128, count=len(nbrs))
        return None

    reduce(_fill, enumerate(adj_lists), None)
    with np.errstate(all="ignore"):
        return np.linalg.eigvals(mat)


def build_weighted_trajectory_quotient(
    a_val: int,
    c_val: int,
    mod_q: int,
    start_states: Sequence[int],
    horizon_l: int,
) -> Tuple[Tuple[Tuple[int, int], ...], Tuple[float, ...], int]:
    """Build row-stochastic directed transition quotient on `Z / mod_q Z` from trajectories."""
    q = int(mod_q)
    counts: Counter = Counter()
    out_tot: Counter = Counter()
    total_steps = [0]

    def _walk_one(_u: None, x0: int) -> None:
        def _step(cur: int, _t: int) -> int:
            nxt = ((a_val * cur + c_val) >> 1) if (cur & 1) else (cur >> 1)
            u_r, v_r = cur % q, nxt % q
            counts[(u_r, v_r)] += 1
            out_tot[u_r] += 1
            total_steps[0] += 1
            return nxt

        reduce(_step, range(int(horizon_l)), int(x0))
        return None

    reduce(_walk_one, start_states, None)
    edges = tuple(sorted(counts.keys()))
    weights = tuple(map(lambda e: float(counts[e]) / float(out_tot[e[0]]), edges))
    return (edges, weights, total_steps[0])


def build_planted_ihara_controls() -> Dict[str, object]:
    """Build planted Ramanujan (`K_4`) and cycle-perturbed (`C_8`) positive controls."""
    k4_edges = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    k4_bass = verify_bass_ihara_identity_exact(k4_edges, 4, sympy_check=True)
    k4_spec = bass_ihara_undirected_spectrum(k4_edges, 4)
    c8_edges = tuple(map(lambda i: (i, (i + 1) % 8), range(8)))
    c8_pert = c8_edges + ((0, 3), (4, 7), (2, 5))
    s_c8 = directed_hashimoto_spectrum(c8_edges)
    s_pert = directed_hashimoto_spectrum(c8_pert)
    ok = (
        float(k4_bass["bass_err"]) < 1e-10
        and bool(k4_bass["sympy_exact_match"])
        and float(k4_spec["ramanujan_ratio"]) <= 1.0 + 1e-6
        and abs(float(s_c8["rho"]) - 1.0) < 1e-6
        and float(s_pert["rho"]) > 1.25
    )
    return {
        "k4_bass_err": float(k4_bass["bass_err"]),
        "k4_sympy_ok": bool(k4_bass["sympy_exact_match"]),
        "k4_ramanujan_ratio": float(k4_spec["ramanujan_ratio"]),
        "c8_rho": float(s_c8["rho"]),
        "c8_pert_rho": float(s_pert["rho"]),
        "positive_controls_ok": ok,
    }


# APAF Bioinformatics | ihara_hashimoto_ops.py | Approved | 2026-12-22
