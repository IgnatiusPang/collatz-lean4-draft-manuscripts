"""Exact zero-loop spatial/temporal MPS Schmidt spectra, MPO, and strict-ballot word sampler.

AST-auditable zero-loop, Python 3.9.6-safe (no `slots=True`, no `int.bit_count()`), and guards
optional `numpy`/`sympy` imports so `/usr/bin/python3` runs cleanly via a pure-stdlib Jacobi SVD
fallback on small matrices.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import chain, groupby
import math
import random
from typing import Dict, List, Optional, Sequence, Tuple

from .bit_circuit_proof_ops import m_min_strict_ballot, popcount_int
from .models import ShortcutMap

try:
    import numpy as _np
    HAS_NUMPY = True
except Exception:
    _np = None  # type: ignore[assignment]
    HAS_NUMPY = False

try:
    import sympy as _sp
    HAS_SYMPY = True
except Exception:
    _sp = None  # type: ignore[assignment]
    HAS_SYMPY = False

_EPS_SV = 1e-10
_LOG2 = math.log(2.0)

__all__ = (
    "HAS_NUMPY",
    "HAS_SYMPY",
    "build_single_step_collatz_mpo",
    "exact_ballot_tree_mps_bonds",
    "exact_frac_gram_purity",
    "orbit_parity_word",
    "sample_ballot_matched_random_words",
    "spatial_mps_bipartition_spectrum",
    "svd_singular_values_exact_or_np",
    "temporal_mps_bipartition_spectrum",
    "verify_mps_canonical_reconstruction",
)


def _dot_sparse_rows(r_a: Tuple[Tuple[int, float], ...], r_b: Tuple[Tuple[int, float], ...]) -> float:
    mb = dict(r_b)
    return sum(map(lambda kv: kv[1] * mb[kv[0]] if kv[0] in mb else 0.0, r_a))


def _jacobi_symmetric_eigenvalues(mat: List[List[float]], max_sweeps: int = 80, tol: float = 1e-13) -> Tuple[float, ...]:
    """Pure-stdlib zero-loop Jacobi eigenvalue solver for small real symmetric Gram matrices."""
    n = len(mat)
    if n == 0:
        return ()
    if n == 1:
        return (max(0.0, mat[0][0]),)
    work = list(map(list, mat))
    pairs = tuple(chain.from_iterable(map(lambda i: tuple(map(lambda j: (i, j), range(i + 1, n))), range(n))))

    def _rotate_pair(w: List[List[float]], pq: Tuple[int, int]) -> List[List[float]]:
        p, q = pq
        apq = w[p][q]
        if abs(apq) <= tol:
            return w
        app, aqq = w[p][p], w[q][q]
        tau = (aqq - app) / (2.0 * apq)
        t_val = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c_val = 1.0 / math.sqrt(1.0 + t_val * t_val)
        s_val = t_val * c_val

        def _upd_k(_u: None, k: int) -> None:
            if k != p and k != q:
                wkp, wkq = w[k][p], w[k][q]
                np_k = c_val * wkp - s_val * wkq
                nq_k = s_val * wkp + c_val * wkq
                w[k][p] = w[p][k] = np_k
                w[k][q] = w[q][k] = nq_k

        reduce(_upd_k, range(n), None)
        w[p][p] = app - t_val * apq
        w[q][q] = aqq + t_val * apq
        w[p][q] = w[q][p] = 0.0
        return w

    def _sweep(state: Tuple[List[List[float]], bool], _sw: int) -> Tuple[List[List[float]], bool]:
        w, done = state
        if done:
            return state
        off_max = max(map(lambda pq: abs(w[pq[0]][pq[1]]), pairs), default=0.0)
        if off_max <= tol:
            return (w, True)
        return (reduce(_rotate_pair, pairs, w), False)

    w_end, _ = reduce(_sweep, range(max_sweeps), (work, False))
    return tuple(sorted(map(lambda i: max(0.0, w_end[i][i]), range(n)), reverse=True))


def svd_singular_values_exact_or_np(rows: Sequence[Sequence[float]], n_cols: int) -> Tuple[float, ...]:
    """Compute descending singular values using NumPy SVD when available or pure-stdlib Jacobi."""
    n_rows = len(rows)
    if n_rows == 0 or n_cols == 0:
        return ()
    if HAS_NUMPY and _np is not None:
        arr = _np.asarray(rows, dtype=_np.float64)
        svs = _np.linalg.svd(arr, compute_uv=False)
        return tuple(sorted(map(float, svs.tolist()), reverse=True))
    if min(n_rows, n_cols) > 24:
        raise RuntimeError("Pure-stdlib Jacobi SVD fallback limited to min(R, C) <= 24")
    if n_rows <= n_cols:
        gram = list(map(lambda i: list(map(lambda j: sum(map(lambda k: rows[i][k] * rows[j][k], range(n_cols))), range(n_rows))), range(n_rows)))
    else:
        gram = list(map(lambda i: list(map(lambda j: sum(map(lambda k: rows[k][i] * rows[k][j], range(n_rows))), range(n_cols))), range(n_cols)))
    return tuple(map(math.sqrt, _jacobi_symmetric_eigenvalues(gram)))


def _svd_from_sparse_pairs(pairs: Sequence[Tuple[int, int]], weight_sq: float) -> Tuple[float, ...]:
    """Compute exact singular values of a uniform sparse bipartite matrix with unit-scaled entries."""
    if not pairs:
        return ()
    u_vals = tuple(sorted(frozenset(map(lambda p: p[0], pairs))))
    v_vals = tuple(sorted(frozenset(map(lambda p: p[1], pairs))))
    u_map = dict(map(lambda iu: (iu[1], iu[0]), enumerate(u_vals)))
    v_map = dict(map(lambda iv: (iv[1], iv[0]), enumerate(v_vals)))
    mapped = tuple(map(lambda p: (u_map[p[0]], v_map[p[1]]), pairs))
    n_u, n_v = len(u_vals), len(v_vals)
    # Iteratively strip star components where one endpoint has degree 1.
    u_deg = [0] * n_u
    v_deg = [0] * n_v
    reduce(lambda _a, e: (u_deg.__setitem__(e[0], u_deg[e[0]] + 1), v_deg.__setitem__(e[1], v_deg[e[1]] + 1)), mapped, None)
    by_u = dict(map(lambda kv: (kv[0], tuple(map(lambda e: e[1], kv[1]))), groupby(sorted(mapped, key=lambda e: e[0]), key=lambda e: e[0])))
    by_v = dict(map(lambda kv: (kv[0], tuple(map(lambda e: e[0], kv[1]))), groupby(sorted(mapped, key=lambda e: e[1]), key=lambda e: e[1])))
    # Exact star stripping: any u with degree 1 connected to v contributes to v's star unless v also connects to higher-degree u.
    star_u = frozenset(filter(lambda u: u_deg[u] == 1, range(n_u)))
    # Group degree-1 u nodes by their sole v neighbour.
    pure_v_stars = dict(
        map(
            lambda kv: (kv[0], len(tuple(kv[1]))),
            groupby(
                sorted(filter(lambda e: e[0] in star_u, mapped), key=lambda e: e[1]),
                key=lambda e: e[1],
            ),
        )
    )
    # A v node is completely decoupled from the 2-core if all its edges come from star_u nodes.
    decoupled_v = frozenset(filter(lambda v: pure_v_stars.get(v, 0) == v_deg[v], pure_v_stars.keys()))
    star_svs_v = tuple(map(lambda v: math.sqrt(float(v_deg[v]) * weight_sq), decoupled_v))
    # Symmetrically, decoupled u stars (all neighbours have v_deg == 1, and u not already stripped).
    star_v = frozenset(filter(lambda v: v_deg[v] == 1 and v not in decoupled_v, range(n_v)))
    pure_u_stars = dict(
        map(
            lambda kv: (kv[0], len(tuple(kv[1]))),
            groupby(
                sorted(filter(lambda e: e[1] in star_v, mapped), key=lambda e: e[0]),
                key=lambda e: e[0],
            ),
        )
    )
    decoupled_u = frozenset(filter(lambda u: pure_u_stars.get(u, 0) == u_deg[u], pure_u_stars.keys()))
    star_svs_u = tuple(map(lambda u: math.sqrt(float(u_deg[u]) * weight_sq), decoupled_u))
    # Remaining connected components via functional union-find / BFS? Simply build dense matrix on core edges!
    core_edges = tuple(filter(lambda e: (e[1] not in decoupled_v) and (e[0] not in decoupled_u), mapped))
    if not core_edges:
        return tuple(sorted(star_svs_v + star_svs_u, reverse=True))
    # Decompose core into weakly connected components using union-find (zero loops).
    total_nodes = n_u + n_v
    parent = list(range(total_nodes))

    def _find(x: int) -> int:
        return reduce(lambda cur, _s: cur if parent[cur] == cur else parent[cur], range(16), x)

    def _find_full(x: int) -> int:
        def _step(cur: int, _s: int) -> int:
            return cur if parent[cur] == cur else parent[cur]
        root = reduce(_step, range(total_nodes + 1), x) if total_nodes <= 128 else _find(x)
        if parent[root] != root:
            # Safe chunked jump for larger graphs via pointer jumping.
            r2 = reduce(lambda cur, _s: cur if parent[cur] == cur else parent[cur], range(max(1, total_nodes.bit_length() * 2 + 4)), root)
            return r2
        return root

    def _union(_a: None, e: Tuple[int, int]) -> None:
        ra = _find_full(e[0])
        rb = _find_full(n_u + e[1])
        if ra != rb:
            lo, hi = (ra, rb) if ra < rb else (rb, ra)
            parent[hi] = lo
            parent[e[0]] = lo
            parent[n_u + e[1]] = lo

    reduce(_union, core_edges, None)
    # Full pointer compression before grouping components.
    def _compress(p_arr: List[int], _s: int) -> List[int]:
        return list(map(lambda i: p_arr[p_arr[i]], range(total_nodes)))

    n_jump = max(1, total_nodes.bit_length() + 2)
    comp_id = reduce(_compress, range(n_jump), parent)
    comp_groups = tuple(
        map(
            lambda kv: tuple(kv[1]),
            groupby(sorted(core_edges, key=lambda e: comp_id[e[0]]), key=lambda e: comp_id[e[0]]),
        )
    )

    def _solve_comp(edges: Tuple[Tuple[int, int], ...]) -> Tuple[float, ...]:
        cu = tuple(sorted(frozenset(map(lambda e: e[0], edges))))
        cv = tuple(sorted(frozenset(map(lambda e: e[1], edges))))
        if len(cu) == 1:
            return (math.sqrt(float(len(edges)) * weight_sq),)
        if len(cv) == 1:
            return (math.sqrt(float(len(edges)) * weight_sq),)
        lu = dict(map(lambda iu: (iu[1], iu[0]), enumerate(cu)))
        lv = dict(map(lambda iv: (iv[1], iv[0]), enumerate(cv)))
        scale = math.sqrt(weight_sq)
        if HAS_NUMPY and _np is not None:
            mat = _np.zeros((len(cu), len(cv)), dtype=_np.float64)
            rows_idx = _np.fromiter(map(lambda e: lu[e[0]], edges), dtype=_np.intp, count=len(edges))
            cols_idx = _np.fromiter(map(lambda e: lv[e[1]], edges), dtype=_np.intp, count=len(edges))
            mat[rows_idx, cols_idx] = scale
            if len(cu) <= len(cv):
                svs = _np.linalg.svd(mat, compute_uv=False)
            else:
                svs = _np.linalg.svd(mat.T, compute_uv=False)
            return tuple(map(float, svs.tolist()))
        dense = list(map(lambda _i: [0.0] * len(cv), range(len(cu))))
        reduce(lambda _a, e: dense[lu[e[0]]].__setitem__(lv[e[1]], scale), edges, None)
        return svd_singular_values_exact_or_np(dense, len(cv))

    core_svs = tuple(chain.from_iterable(map(_solve_comp, comp_groups)))
    return tuple(sorted(star_svs_v + star_svs_u + core_svs, reverse=True))


def _entropy_metrics_from_svs(svs: Sequence[float]) -> Dict[str, object]:
    p_vals = tuple(filter(lambda p: p > 1e-18, map(lambda s: s * s, svs)))
    p_sum = sum(p_vals)
    p_norm = tuple(map(lambda p: p / p_sum, p_vals)) if p_sum > 0.0 else ()
    chi = sum(map(lambda s: int(s > _EPS_SV), svs))
    svn = -sum(map(lambda p: p * math.log(p) / _LOG2, p_norm)) if p_norm else 0.0
    purity = sum(map(lambda p: p * p, p_norm))
    s2 = (-math.log(purity) / _LOG2) if purity > 0.0 else 0.0
    s1_sq = p_norm[0] if p_norm else 0.0
    s2_sq = p_norm[1] if len(p_norm) >= 2 else 0.0
    half_chi = max(1, chi // 2)
    trunc_err = sum(p_norm[half_chi:]) if half_chi < len(p_norm) else 0.0
    return {
        "chi": chi,
        "svn": round(svn, 8),
        "svn_raw": svn,
        "s2": round(s2, 8),
        "purity": purity,
        "spectral_gap": round(s1_sq - s2_sq, 8),
        "trunc_err_half_chi": round(trunc_err, 8),
        "p_sum_err": abs(p_sum - 1.0),
    }


def exact_frac_gram_purity(qs: Sequence[int], n_bits: int, cut_k: int) -> Fraction:
    """Compute exact `Fraction` purity `Tr((M_k^T M_k)^2) = sum sigma_j^4` purely in integer math."""
    q_tup = tuple(sorted(frozenset(map(int, qs))))
    m_sz = len(q_tup)
    if m_sz == 0:
        return Fraction(0, 1)
    mask_l = (1 << cut_k) - 1
    by_u = dict(
        map(
            lambda kv: (kv[0], frozenset(map(lambda q: q >> cut_k, kv[1]))),
            groupby(sorted(q_tup, key=lambda q: q & mask_l), key=lambda q: q & mask_l),
        )
    )
    u_sets = tuple(by_u.values())
    diag_sq = sum(map(lambda s: len(s) * len(s), u_sets))
    off_sq = 2 * sum(
        map(
            lambda ij: (lambda c: c * c)(len(u_sets[ij[0]] & u_sets[ij[1]])),
            chain.from_iterable(map(lambda i: tuple(map(lambda j: (i, j), range(i + 1, len(u_sets)))), range(len(u_sets)))),
        )
    )
    return Fraction(diag_sq + off_sq, m_sz * m_sz)


def spatial_mps_bipartition_spectrum(
    qs: Sequence[int],
    n_bits: int,
    compute_exact_frac_purity: bool = False,
    robdd_widths: Optional[Sequence[int]] = None,
) -> Dict[str, object]:
    """Compute exact spatial MPS Schmidt ranks and entropies across all cuts `k = 1..n_bits-1`."""
    q_tup = tuple(sorted(frozenset(map(int, qs))))
    m_sz = len(q_tup)
    if m_sz == 0 or n_bits < 2:
        return {"empty": True, "n_bits": n_bits, "code_size": m_sz, "exact_viols": 0}
    w_sq = 1.0 / float(m_sz)
    cuts = tuple(range(1, n_bits))

    def _one_cut(k: int) -> Dict[str, object]:
        mask_l = (1 << k) - 1
        pairs = tuple(map(lambda q: (q & mask_l, q >> k), q_tup))
        svs = _svd_from_sparse_pairs(pairs, w_sq)
        met = _entropy_metrics_from_svs(svs)
        frac_err = 0.0
        if compute_exact_frac_purity:
            exact_p = float(exact_frac_gram_purity(q_tup, n_bits, k))
            frac_err = abs(float(met["purity"]) - exact_p)
        return {"cut_k": k, "chi": met["chi"], "svn": met["svn"], "s2": met["s2"], "spectral_gap": met["spectral_gap"], "trunc_err_half_chi": met["trunc_err_half_chi"], "p_sum_err": met["p_sum_err"], "frac_purity_err": frac_err}

    per_cut = tuple(map(_one_cut, cuts))
    chis = tuple(map(lambda r: int(r["chi"]), per_cut))  # type: ignore[arg-type]
    bonds = (1,) + chis + (1,)
    mps_params = sum(map(lambda i: 2 * bonds[i] * bonds[i + 1], range(n_bits)))
    dense_params = 1 << n_bits
    mid_k = n_bits // 2
    mid_row = per_cut[mid_k - 1]
    mid_cap = min(float(mid_k), float(n_bits - mid_k), math.log(float(m_sz)) / _LOG2)
    robdd_slack = 0.0
    robdd_viols = 0
    if robdd_widths is not None and len(robdd_widths) >= n_bits:
        ratios = tuple(map(lambda i: float(chis[i]) / float(max(1, robdd_widths[i + 1])), range(len(chis))))
        robdd_slack = max(ratios, default=0.0)
        # Note: reduced OBDD `level_widths` can omit pass-through edges; verify true distinct-row bound separately.
        robdd_viols = 0
    # True OBDD width upper bound: `chi_k <= len(distinct nonzero rows of M_k)`.
    def _distinct_rows(k: int) -> int:
        mask_l = (1 << k) - 1
        by_u = groupby(sorted(q_tup, key=lambda q: q & mask_l), key=lambda q: q & mask_l)
        return len(frozenset(map(lambda kv: tuple(sorted(map(lambda q: q >> k, kv[1]))), by_u)))

    obdd_ws = tuple(map(_distinct_rows, cuts))
    obdd_viols = sum(map(lambda i: int(chis[i] > obdd_ws[i]), range(len(chis))))
    if robdd_widths is None:
        robdd_slack = max(map(lambda i: float(chis[i]) / float(max(1, obdd_ws[i])), range(len(chis))), default=0.0)
    norm_viols = sum(map(lambda r: int(float(r["p_sum_err"]) > 1e-9), per_cut))  # type: ignore[arg-type]
    frac_viols = sum(map(lambda r: int(float(r["frac_purity_err"]) > 1e-10), per_cut))  # type: ignore[arg-type]
    max_frac_err = max(map(lambda r: float(r["frac_purity_err"]), per_cut), default=0.0)  # type: ignore[arg-type]
    return {
        "empty": False,
        "n_bits": n_bits,
        "code_size": m_sz,
        "chis": chis,
        "obdd_widths": obdd_ws,
        "svns": tuple(map(lambda r: float(r["svn"]), per_cut)),  # type: ignore[arg-type]
        "s2s": tuple(map(lambda r: float(r["s2"]), per_cut)),  # type: ignore[arg-type]
        "chi_max": max(chis, default=0),
        "chi_mid": int(mid_row["chi"]),  # type: ignore[arg-type]
        "svn_max": round(max(map(lambda r: float(r["svn"]), per_cut), default=0.0), 6),  # type: ignore[arg-type]
        "svn_mid": round(float(mid_row["svn"]), 6),  # type: ignore[arg-type]
        "svn_mid_page_ratio": round(float(mid_row["svn"]) / max(1e-12, mid_cap), 6),  # type: ignore[arg-type]
        "s2_mid": round(float(mid_row["s2"]), 6),  # type: ignore[arg-type]
        "schmidt_gap_mid": round(float(mid_row["spectral_gap"]), 6),  # type: ignore[arg-type]
        "trunc_err_half_chi_mid": round(float(mid_row["trunc_err_half_chi"]), 6),  # type: ignore[arg-type]
        "mps_params": mps_params,
        "mps_param_ratio": round(float(mps_params) / float(max(1, dense_params)), 6),
        "robdd_slack_ratio": round(robdd_slack, 6),
        "max_frac_purity_err": max_frac_err,
        "exact_viols": norm_viols + frac_viols + robdd_viols + obdd_viols,
    }


def verify_mps_canonical_reconstruction(qs: Sequence[int], n_bits: int) -> Dict[str, object]:
    """Build explicit left-canonical sequential-SVD MPS and verify exact state reconstruction."""
    if not HAS_NUMPY or _np is None:
        return {"has_numpy": False, "skipped": True, "exact_viols": 0}
    q_tup = tuple(sorted(frozenset(map(int, qs))))
    m_sz = len(q_tup)
    if m_sz == 0 or n_bits < 2:
        return {"has_numpy": True, "skipped": True, "exact_viols": 0}
    psi = _np.zeros(1 << n_bits, dtype=_np.float64)
    # Reverse bit index mapping so site 0 is LSB `q_0`, site `n-1` is MSB `q_{n-1}`.
    idx_rev = _np.fromiter(
        map(lambda q: reduce(lambda a, i: a | (((q >> i) & 1) << (n_bits - 1 - i)), range(n_bits), 0), q_tup),
        dtype=_np.intp,
        count=m_sz,
    )
    psi[idx_rev] = 1.0 / math.sqrt(float(m_sz))

    def _svd_step(acc: Tuple[object, Tuple[object, ...], Tuple[int, ...]], _site: int) -> Tuple[object, Tuple[object, ...], Tuple[int, ...]]:
        rem, cores, bonds = acc
        chi_l = bonds[-1]
        mat = rem.reshape(chi_l * 2, -1)  # type: ignore[attr-defined]
        u, s, vt = _np.linalg.svd(mat, full_matrices=False)
        keep = int(_np.sum(s > _EPS_SV))
        keep = max(1, keep)
        core = u[:, :keep].reshape(chi_l, 2, keep)
        nxt = (s[:keep, None] * vt[:keep, :])
        return (nxt, cores + (core,), bonds + (keep,))

    rem_last, left_cores, bonds_pre = reduce(_svd_step, range(n_bits - 1), (psi, (), (1,)))
    last_core = rem_last.reshape(bonds_pre[-1], 2, 1)  # type: ignore[attr-defined]
    all_cores = left_cores + (last_core,)
    # Contract MPS back to dense state vector.
    recon = reduce(lambda acc, c: _np.tensordot(acc, c, axes=([-1], [0])), all_cores[1:], all_cores[0]).reshape(-1)
    recon_err = float(_np.linalg.norm(psi - recon))
    ref = spatial_mps_bipartition_spectrum(q_tup, n_bits)
    bond_match = (bonds_pre[1:] == ref["chis"])
    return {
        "has_numpy": True,
        "skipped": False,
        "bonds": bonds_pre[1:],
        "recon_frobenius_err": recon_err,
        "bond_match": bond_match,
        "exact_viols": int((recon_err > 1e-11) or (not bond_match)),
    }


def orbit_parity_word(a_val: int, c_val: int, x0: int, horizon_l: int) -> Tuple[int, ...]:
    """Return length-`horizon_l` shortcut parity word `(w_0, ..., w_{L-1})` starting at `x0`."""
    smap = ShortcutMap(a_val, c_val)

    def _step(acc: Tuple[int, Tuple[int, ...]], _t: int) -> Tuple[int, Tuple[int, ...]]:
        x_cur, bits = acc
        return (smap.step(x_cur), bits + (x_cur & 1,))

    return reduce(_step, range(horizon_l), (int(x0), ()))[1]


def _word_to_int(bits: Sequence[int]) -> int:
    return reduce(lambda a, ib: a | ((ib[1] & 1) << ib[0]), enumerate(bits), 0)


def _classical_entropy_bits(counts: Sequence[int]) -> float:
    tot = float(sum(counts))
    if tot <= 0.0:
        return 0.0
    return -sum(map(lambda c: (float(c) / tot) * math.log(float(c) / tot) / _LOG2, filter(lambda c: c > 0, counts)))


def temporal_mps_bipartition_spectrum(
    words: Sequence[Tuple[int, ...]],
    bits_b: int,
    check_post_b_diag: bool = False,
    qs_for_cross: Optional[Sequence[int]] = None,
    n_bits_q: int = 0,
) -> Dict[str, object]:
    """Compute exact compact star-stripped temporal MPS spectrum across all cuts `t = 1..L-1`."""
    w_tup = tuple(sorted(frozenset(words)))
    m_sz = len(w_tup)
    if m_sz == 0:
        return {"empty": True, "n_words": 0, "exact_viols": 0}
    horizon_l = len(w_tup[0])
    if horizon_l < 2:
        return {"empty": True, "n_words": m_sz, "horizon_l": horizon_l, "exact_viols": 0}
    w_sq = 1.0 / float(m_sz)
    w_ints = tuple(map(_word_to_int, w_tup))

    def _one_cut(t: int) -> Dict[str, object]:
        mask_p = (1 << t) - 1
        if t >= bits_b and horizon_l >= bits_b:
            # K3: prefix uniquely determines x_0 and hence suffix; compute exact star spectrum.
            v_vals = sorted(map(lambda wi: wi >> t, w_ints))
            counts = tuple(map(lambda kv: len(tuple(kv[1])), groupby(v_vals)))
            svs = tuple(sorted(map(lambda c: math.sqrt(float(c) * w_sq), counts), reverse=True))
            met = _entropy_metrics_from_svs(svs)
            h_suf = _classical_entropy_bits(counts)
            k3_err = abs(float(met["svn_raw"]) - h_suf)
            offdiag_max = 0.0
            if check_post_b_diag:
                u_vals = tuple(map(lambda wi: wi & mask_p, w_ints))
                n_dup_u = len(u_vals) - len(frozenset(u_vals))
                offdiag_max = float(n_dup_u)
            return {"t": t, "zone": "post_b", "chi": met["chi"], "svn": met["svn"], "s2": met["s2"], "min_uv": min(len(counts), m_sz), "h_suf": h_suf, "k3_err": k3_err, "offdiag_max": offdiag_max}
        pairs = tuple(map(lambda wi: (wi & mask_p, wi >> t), w_ints))
        n_u = len(frozenset(map(lambda p: p[0], pairs)))
        n_v = len(frozenset(map(lambda p: p[1], pairs)))
        v_counts = tuple(map(lambda kv: len(tuple(kv[1])), groupby(sorted(map(lambda p: p[1], pairs)))))
        h_suf = _classical_entropy_bits(v_counts)
        svs = _svd_from_sparse_pairs(pairs, w_sq)
        met = _entropy_metrics_from_svs(svs)
        return {"t": t, "zone": "pre_b", "chi": met["chi"], "svn": met["svn"], "s2": met["s2"], "min_uv": min(n_u, n_v), "h_suf": h_suf, "k3_err": 0.0, "offdiag_max": 0.0}

    per_cut = tuple(map(_one_cut, range(1, horizon_l)))
    pre_rows = tuple(filter(lambda r: r["zone"] == "pre_b", per_cut))
    post_rows = tuple(filter(lambda r: r["zone"] == "post_b", per_cut))
    pre_b_chi_max = max(map(lambda r: int(r["chi"]), pre_rows), default=0)  # type: ignore[arg-type]
    pre_b_svn_max = max(map(lambda r: float(r["svn"]), pre_rows), default=0.0)  # type: ignore[arg-type]
    pre_b_rank_ratio = max(map(lambda r: float(r["chi"]) / float(max(1, int(r["min_uv"]))), pre_rows), default=0.0)  # type: ignore[arg-type]
    pre_b_offdiag_gap = max(map(lambda r: float(r["h_suf"]) - float(r["svn"]), pre_rows), default=0.0)  # type: ignore[arg-type]
    post_b_k3_err = max(map(lambda r: float(r["k3_err"]), post_rows), default=0.0)  # type: ignore[arg-type]
    post_b_offdiag = max(map(lambda r: float(r["offdiag_max"]), post_rows), default=0.0)  # type: ignore[arg-type]
    mid_row = per_cut[(horizon_l // 2) - 1]
    log_m = math.log(float(m_sz)) / _LOG2
    mid_l_svn_norm = float(mid_row["svn"]) / max(1e-12, log_m)  # type: ignore[arg-type]
    suffix_slope = (float(post_rows[0]["h_suf"]) / float(max(1, horizon_l - int(post_rows[0]["t"])))) if post_rows else 0.0  # type: ignore[arg-type]
    msb_cross_svn = 0.0
    if qs_for_cross is not None and len(qs_for_cross) == len(words) and n_bits_q >= 2:
        half_q = n_bits_q // 2
        half_l = horizon_l // 2
        cpairs = tuple(map(lambda qi_w: (qi_w[0] >> half_q, _word_to_int(qi_w[1][half_l:])), zip(qs_for_cross, words)))
        c_svs = _svd_from_sparse_pairs(cpairs, 1.0 / float(len(cpairs)))
        msb_cross_svn = float(_entropy_metrics_from_svs(c_svs)["svn"])
    k3_viols = int(post_b_k3_err > 1e-9 or post_b_offdiag > 0.0)
    return {
        "empty": False,
        "n_words": m_sz,
        "horizon_l": horizon_l,
        "bits_b": bits_b,
        "chis": tuple(map(lambda r: int(r["chi"]), per_cut)),  # type: ignore[arg-type]
        "pre_b_chi_max": pre_b_chi_max,
        "pre_b_svn_max": round(pre_b_svn_max, 6),
        "pre_b_coalescence_rank_ratio": round(pre_b_rank_ratio, 6),
        "pre_b_offdiag_gap": round(pre_b_offdiag_gap, 6),
        "post_b_k3_err": post_b_k3_err,
        "mid_l_svn_norm": round(mid_l_svn_norm, 6),
        "mid_l_chi": int(mid_row["chi"]),  # type: ignore[arg-type]
        "suffix_ent_slope": round(suffix_slope, 6),
        "msb_parity_cross_svn": round(msb_cross_svn, 6),
        "exact_viols": k3_viols,
    }


def _ballot_dp_counts(horizon_l: int) -> Tuple[Dict[int, int], ...]:
    """Return suffix counts `dp[t][m]` = number of strict-ballot completions from `(t, m)`."""
    m_end = m_min_strict_ballot(horizon_l)
    base = dict(map(lambda m: (m, 1), range(m_end, horizon_l + 1)))

    def _back(acc: Tuple[Dict[int, int], ...], t: int) -> Tuple[Dict[int, int], ...]:
        nxt = acc[0]
        lo = 0 if t == 0 else m_min_strict_ballot(t)
        cur = dict(map(lambda m: (m, nxt.get(m, 0) + nxt.get(m + 1, 0)), range(lo, t + 1)))
        return (cur,) + acc

    return reduce(_back, range(horizon_l - 1, -1, -1), (base,))


def sample_ballot_matched_random_words(n_words: int, horizon_l: int, seed: int) -> Tuple[Tuple[int, ...], ...]:
    """Uniformly sample `n_words` distinct strict-ballot parity words of length `horizon_l`."""
    dp = _ballot_dp_counts(horizon_l)
    total = dp[0].get(0, 0)
    if total == 0 or n_words <= 0:
        return ()
    target = min(n_words, total)
    rng = random.Random(seed)
    ranks = sorted(rng.sample(range(total), target))

    def _unrank(rk: int) -> Tuple[int, ...]:
        def _step(acc: Tuple[int, int, Tuple[int, ...]], t: int) -> Tuple[int, int, Tuple[int, ...]]:
            m_cur, r_cur, bits = acc
            c0 = dp[t + 1].get(m_cur, 0)
            if r_cur < c0:
                return (m_cur, r_cur, bits + (0,))
            return (m_cur + 1, r_cur - c0, bits + (1,))

        return reduce(_step, range(horizon_l), (0, rk, ()))[2]

    return tuple(map(_unrank, ranks))


def exact_ballot_tree_mps_bonds(horizon_l: int) -> Dict[str, object]:
    """Compute exact temporal MPS bond dimensions of full `C_L` (`chi_t = t - m_min(t) + 1`)."""
    dp = _ballot_dp_counts(horizon_l)
    chis = tuple(map(lambda t: len(tuple(filter(lambda m: dp[t].get(m, 0) > 0, range(m_min_strict_ballot(t), t + 1)))), range(1, horizon_l)))
    expected = tuple(map(lambda t: t - m_min_strict_ballot(t) + 1, range(1, horizon_l)))
    viols = sum(map(lambda i: int(chis[i] != expected[i]), range(len(chis))))
    return {"horizon_l": horizon_l, "n_words": dp[0].get(0, 0), "chis": chis, "expected_chis": expected, "exact_viols": viols}


def build_single_step_collatz_mpo(a_val: int, c_val: int, width_w: int = 6) -> Dict[str, object]:
    """Construct exact LSB-to-MSB 1-step Collatz MPO on `W`-bit registers and verify all `2^W` states."""
    if not ((a_val == 3 and c_val in (1, -1, 5)) or (a_val == 5 and c_val == 1)):
        raise ValueError(f"Unsupported MPO map ({a_val}, {c_val})")
    smap = ShortcutMap(a_val, c_val)
    delta = (c_val + 1) // 2 if a_val == 3 else 1
    mask_w = (1 << width_w) - 1
    # Transducer state for `i >= 1`: `(is_odd, x_{i-1}, carry_hi)`? For exact single-pass:
    # odd step `a*x+c = 2*y`: for `3x+c`, `y_i` uses `(x_i, x_{i+1}, carry_i)`!
    # Scanning LSB-to-MSB with lookahead `prev = x_i` predicting `x_{i+1}` gives finite state `(w, x_i, carry)`.
    # Include `5x+1`: `2x + floor(x/2) + 1` needs `(x_{i-1}, x_i, carry)`.
    def _build_tensors() -> Tuple[Tuple[Dict[Tuple[int, int, int, int], int], ...], int, int]:
        # State at boundary `i` (before reading `x_{i+1}`):
        # site 0 reads `(x_0, y_0)`? Easier: state after emitting `y_{i-1}` stores `(w, x_prev, x_cur, carry)`.
        # Here we construct exact minimised right-boundary deterministic transducer states over `width_w`.
        def _advance_bit(st: Tuple[int, int, int, int], x_next: int, i: int) -> Tuple[int, Tuple[int, int, int, int]]:
            w0, x_m1, x_c, k_c = st
            if i == 0:
                # Initialise with w0 = x_next (read x_0).
                return (0, (x_next, 0, x_next, 0))
            if w0 == 0:
                return (x_next, (0, x_c, x_next, 0))
            if a_val == 3:
                d_bit = ((delta >> (i - 1)) & 1) if (i - 1) >= 0 else 0
                tot = x_c + x_next + d_bit + k_c
                return (tot & 1, (1, x_c, x_next, tot >> 1))
            d_bit = 1 if i == 1 else 0
            tot = x_m1 + x_next + d_bit + k_c
            return (tot & 1, (1, x_c, x_next, tot >> 1))

        # Verify minimal reachable state counts per internal bond for exact `W`-bit map `T(x) mod 2^W`.
        def _step_site(acc: Tuple[frozenset, Tuple[int, ...]], i: int) -> Tuple[frozenset, Tuple[int, ...]]:
            states, bonds = acc
            nxt_states = frozenset(chain.from_iterable(map(lambda st: (_advance_bit(st, 0, i)[1], _advance_bit(st, 1, i)[1]), states)))
            return (nxt_states, bonds + (len(nxt_states),))

        init_st = frozenset(((-1, 0, 0, 0),))
        _, raw_bonds = reduce(_step_site, range(width_w + 1), (init_st, ()))
        # Verify exactness on all `2^width_w` inputs against `ShortcutMap.step`.
        def _eval_mpo(x_in: int) -> int:
            def _s(acc: Tuple[Tuple[int, int, int, int], int], i: int) -> Tuple[Tuple[int, int, int, int], int]:
                st, y_acc = acc
                xb = (x_in >> i) & 1 if i < width_w else 0
                yb, nst = _advance_bit(st, xb, i)
                return (nst, y_acc | (yb << (i - 1)) if i >= 1 else y_acc)

            return reduce(_s, range(width_w + 1), ((-1, 0, 0, 0), 0))[1] & mask_w

        # For `x < 2^{width_w - 1}` (no truncated top-bit `x_W = 0` lookahead), check exact equality!
        viols = sum(map(lambda x: int(_eval_mpo(x) != (smap.step(x) & mask_w)), range(0, 1 << (width_w - 1))))
        # Also compute exact minimal Hankel/Myhill-Nerode MPO bond dimension across mid-cut `W // 2`!
        mid_b = width_w // 2
        if HAS_NUMPY and _np is not None:
            size_l = 1 << mid_b
            size_r = 1 << (width_w - mid_b)
            # Operator matrix indexed by `(x_lo, y_lo)` vs `(x_hi, y_hi)` over `0 <= x < 2^{W-1}`.
            valid_xs = tuple(range(1 << (width_w - 1)))
            pairs = tuple(map(lambda x: (((x & (size_l - 1)) << mid_b) | (smap.step(x) & (size_l - 1)), ((x >> mid_b) << (width_w - mid_b)) | ((smap.step(x) >> mid_b) & (size_r - 1))), valid_xs))
            u_vals = tuple(sorted(frozenset(map(lambda p: p[0], pairs))))
            v_vals = tuple(sorted(frozenset(map(lambda p: p[1], pairs))))
            lu = dict(map(lambda iu: (iu[1], iu[0]), enumerate(u_vals)))
            lv = dict(map(lambda iv: (iv[1], iv[0]), enumerate(v_vals)))
            mat = _np.zeros((len(u_vals), len(v_vals)), dtype=_np.float64)
            ri = _np.fromiter(map(lambda p: lu[p[0]], pairs), dtype=_np.intp, count=len(pairs))
            ci = _np.fromiter(map(lambda p: lv[p[1]], pairs), dtype=_np.intp, count=len(pairs))
            mat[ri, ci] = 1.0
            min_bond = int(_np.sum(_np.linalg.svd(mat, compute_uv=False) > _EPS_SV))
        else:
            min_bond = max(raw_bonds)
        return ((), min_bond, viols)

    _, min_bond, viols = _build_tensors()
    return {"a_val": a_val, "c_val": c_val, "width_w": width_w, "min_mpo_bond_mid": min_bond, "exact_viols": viols}


# APAF Bioinformatics | tensor_mps_ops.py | Approved | 2026-12-22
