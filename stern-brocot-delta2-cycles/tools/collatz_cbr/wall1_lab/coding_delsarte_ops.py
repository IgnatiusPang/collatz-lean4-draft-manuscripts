"""Exact zero-loop Krawtchouk/MacWilliams, Fraction Delsarte LP, and Reed-Muller primitives.

AST-auditable zero-loop, Python 3.9.6-safe (`bin().count("1")`, no `slots=True`), and guards
optional `scipy`/`sympy` imports so `/usr/bin/python3` passes cleanly without third-party packages.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import chain, combinations, groupby
import math
from operator import add, mul, sub
from typing import Dict, List, Optional, Sequence, Tuple

from .bit_circuit_proof_ops import (
    f2_mobius_anf,
    popcount_int,
    strict_ballot_survivor_cone,
)
from .bit_polytope_cuts_ops import HAS_NUMPY_SCIPY, HAS_SYMPY, solve_polytope_lp_robust
from .round_triage_common import mean_float

try:
    import numpy as _np
    HAS_NUMPY = True
except Exception:
    _np = None  # type: ignore[assignment]
    HAS_NUMPY = False

_PSD_TEST_VECTORS_3: Tuple[Tuple[int, int, int], ...] = (
    (1, 0, 0),
    (0, 1, 0),
    (0, 0, 1),
    (1, 1, 1),
    (1, -1, 0),
    (1, 0, -1),
    (0, 1, -1),
    (2, -1, -1),
    (1, 1, -1),
    (1, -1, 1),
    (-1, 1, 1),
)

_SYM_MAP_SPECS_9: Tuple[Tuple[str, int, int, bool], ...] = (
    ("3x+1", 3, 1, True),
    ("3x-1_raw", 3, -1, False),
    ("3x-1_exc", 3, -1, True),
    ("3x+5", 3, 5, True),
    ("3x+13", 3, 13, True),
    ("3x+17", 3, 17, True),
    ("3x-23", 3, -23, True),
    ("3x+25", 3, 25, True),
    ("5x+1", 5, 1, False),
)

from .overnight_common import FloatRow, FracRow

__all__ = (
    "HAS_NUMPY",
    "HAS_NUMPY_SCIPY",
    "HAS_SYMPY",
    "certify_delsarte_lp_dual_exact_frac",
    "codewords_to_indicator",
    "complement_code",
    "f2_superset_syndrome",
    "fwht_exact_int",
    "hamming_distance_and_macwilliams",
    "krawtchouk_int",
    "krawtchouk_matrix_int",
    "mod16_coset_split_distances",
    "rm1_rm2_coset_syndrome_spectrum",
    "solve_delsarte_coset_block_exact_frac",
    "solve_delsarte_d1_exact_frac",
    "solve_delsarte_mod16_split_exact_frac",
    "zs_to_codewords",
)


# --- Pure-Stdlib Exact Integer FWHT, Krawtchouk, and Codeword Primitives ---

def zs_to_codewords(zs: Sequence[int]) -> Tuple[int, ...]:
    """Map odd integers `x_0 = 2q + 1` to binary codewords `q`."""
    return tuple(sorted(frozenset(map(lambda z: (int(z) - 1) >> 1, zs))))


def complement_code(qs: Sequence[int], n_bits: int) -> Tuple[int, ...]:
    """Return bitwise complement `~q = ((1 << n_bits) - 1) ^ q`."""
    mask = (1 << n_bits) - 1
    return tuple(sorted(map(lambda q: mask ^ int(q), qs)))


def codewords_to_indicator(qs: Sequence[int], n_bits: int) -> Tuple[int, ...]:
    """Build exact `{0, 1}` indicator vector of length `2^n_bits`."""
    size = 1 << n_bits
    q_set = frozenset(map(int, qs))
    return tuple(map(lambda x: 1 if x in q_set else 0, range(size)))


def fwht_exact_int(vec: Sequence[int]) -> Tuple[int, ...]:
    """Compute exact arbitrary-precision integer Walsh-Hadamard transform (zero-loop, `O(n 2^n)`)."""
    n_len = len(vec)
    if n_len == 0 or (n_len & (n_len - 1)) != 0:
        raise ValueError("fwht_exact_int requires a positive power-of-2 length")
    n_stages = n_len.bit_length() - 1
    if HAS_NUMPY and _np is not None and n_len >= 64:
        max_abs = max(map(abs, vec), default=0)
        if max_abs * n_len < (1 << 60):
            def _np_stage(arr: object, stage_idx: int) -> object:
                half = 1 << stage_idx
                blk = arr.reshape(-1, 2, half)  # type: ignore[attr-defined]
                left, right = blk[:, 0, :], blk[:, 1, :]
                return _np.concatenate((left + right, left - right), axis=1).reshape(n_len)

            return tuple(reduce(_np_stage, range(n_stages), _np.asarray(vec, dtype=_np.int64)).tolist())

    def _stage(cur: List[int], stage_idx: int) -> List[int]:
        half = 1 << stage_idx
        step = half << 1
        return list(
            chain.from_iterable(
                map(
                    lambda b: list(map(add, cur[b : b + half], cur[b + half : b + step]))
                    + list(map(sub, cur[b : b + half], cur[b + half : b + step])),
                    range(0, n_len, step),
                )
            )
        )

    return tuple(reduce(_stage, range(n_stages), list(map(int, vec))))


def krawtchouk_int(k: int, x: int, n: int) -> int:
    """Exact integer binary Krawtchouk polynomial `K_k(x; n) = sum_j (-1)^j C(x, j) C(n - x, k - j)`."""
    lo = max(0, k - (n - x))
    hi = min(k, x)
    if lo > hi:
        return 0
    return sum(map(lambda j: ((-1) if (j & 1) else 1) * math.comb(x, j) * math.comb(n - x, k - j), range(lo, hi + 1)))


def krawtchouk_matrix_int(n: int) -> Tuple[Tuple[int, ...], ...]:
    """Return exact `(n + 1) x (n + 1)` Krawtchouk matrix `K[k][x] = K_k(x; n)`."""
    return tuple(map(lambda k: tuple(map(lambda x: krawtchouk_int(k, x, n), range(n + 1))), range(n + 1)))


def _bucket_sum_int(values: Sequence[int], weights: Sequence[int], n_buckets: int) -> Tuple[int, ...]:
    acc = [0] * n_buckets
    reduce(lambda _u, iw: acc.__setitem__(weights[iw[0]], acc[weights[iw[0]]] + iw[1]), enumerate(values), None)
    return tuple(acc)


def hamming_distance_and_macwilliams(
    qs: Sequence[int],
    n_bits: int,
    k_mat: Optional[Tuple[Tuple[int, ...], ...]] = None,
) -> Dict[str, object]:
    """Compute exact Hamming distance distribution `A_j`, weight `W_j`, and MacWilliams dual `A'_k`."""
    size = 1 << n_bits
    q_tup = tuple(sorted(frozenset(map(int, qs))))
    m_sz = len(q_tup)
    if m_sz == 0:
        return {"empty": True, "n_bits": n_bits, "code_size": 0, "exact_viols": 0}
    ind = codewords_to_indicator(q_tup, n_bits)
    hat_f = fwht_exact_int(ind)
    hat_sq = tuple(map(mul, hat_f, hat_f))
    raw_r = fwht_exact_int(hat_sq)
    mask = size - 1
    div_viols = sum(map(lambda v: int((v & mask) != 0), raw_r))
    autocorr_r = tuple(map(lambda v: v >> n_bits, raw_r))
    wts = tuple(map(popcount_int, range(size)))
    p_counts = _bucket_sum_int(autocorr_r, wts, n_bits + 1)
    q_counts = _bucket_sum_int(hat_sq, wts, n_bits + 1)
    w_counts = _bucket_sum_int(ind, wts, n_bits + 1)
    km = k_mat if k_mat is not None else krawtchouk_matrix_int(n_bits)
    a_frac = tuple(map(lambda p: Fraction(p, m_sz), p_counts))
    ap_frac = tuple(map(lambda q: Fraction(q, m_sz * m_sz), q_counts))
    fwd_viols = sum(
        map(
            lambda k: int(ap_frac[k] != sum(map(lambda j: a_frac[j] * km[k][j], range(n_bits + 1)), Fraction(0)) / m_sz),
            range(n_bits + 1),
        )
    )
    inv_viols = sum(
        map(
            lambda j: int(a_frac[j] != (m_sz * sum(map(lambda k: ap_frac[k] * km[j][k], range(n_bits + 1)), Fraction(0))) / size),
            range(n_bits + 1),
        )
    )
    nz_pos = tuple(filter(lambda j: p_counts[j] > 0, range(1, n_bits + 1)))
    nz_dual = tuple(filter(lambda k: q_counts[k] > 0, range(1, n_bits + 1)))
    missing = tuple(filter(lambda j: p_counts[j] == 0, range(1, n_bits + 1)))
    total_pairs_nz = sum(p_counts[1:])
    mean_d = float(sum(map(lambda j: j * p_counts[j], range(1, n_bits + 1)))) / float(max(1, total_pairs_nz))
    var_d = (
        float(sum(map(lambda j: ((j - mean_d) ** 2) * p_counts[j], range(1, n_bits + 1)))) / float(max(1, total_pairs_nz))
        if total_pairs_nz > 0
        else 0.0
    )
    dual_sum_nz = sum(q_counts[1:])
    hi_start = max(1, n_bits - 2)
    dual_hi_ratio = float(sum(q_counts[hi_start:])) / float(dual_sum_nz) if dual_sum_nz > 0 else 0.0
    return {
        "empty": False,
        "n_bits": n_bits,
        "code_size": m_sz,
        "p_counts": p_counts,
        "q_counts": q_counts,
        "w_counts": w_counts,
        "a_frac": a_frac,
        "ap_frac": ap_frac,
        "a_float": tuple(map(lambda f: round(float(f), 6), a_frac)),
        "ap_float": tuple(map(lambda f: round(float(f), 6), ap_frac)),
        "d_min": nz_pos[0] if nz_pos else (n_bits + 1),
        "d_max": nz_pos[-1] if nz_pos else 0,
        "n_missing_dists": len(missing),
        "missing_dists": missing,
        "mean_dist": round(mean_d, 6),
        "var_dist": round(var_d, 6),
        "std_dist": round(math.sqrt(max(0.0, var_d)), 6),
        "dual_dist": nz_dual[0] if nz_dual else (n_bits + 1),
        "dual_max_nz_k": nz_dual[-1] if nz_dual else 0,
        "dual_high_tail_ratio": round(dual_hi_ratio, 6),
        "a_pair_norm": round(float(p_counts[1]) / float(max(1, total_pairs_nz)), 6) if n_bits >= 1 else 0.0,
        "hat_f": hat_f,
        "autocorr_r": autocorr_r,
        "div_viols": div_viols,
        "macwilliams_viols": fwd_viols + inv_viols,
        "exact_viols": div_viols + fwd_viols + inv_viols,
    }


def _select_q3_triple(obs_res: Tuple[int, ...]) -> Tuple[bool, Tuple[int, int, int]]:
    """Deterministically orient `<= 3` low-3-bit residues as `(apex r_0, wing r_1, wing r_2)`."""
    if not obs_res:
        return (True, (7, 3, 5))
    max_d = max(
        map(lambda p: popcount_int(p[0] ^ p[1]), combinations(obs_res, 2)),
        default=0,
    )
    if len(obs_res) > 3 or max_d > 2:
        return (False, (0, 1, 2))
    if len(obs_res) == 3:
        apex = min(obs_res, key=lambda r: (sum(map(lambda s: popcount_int(r ^ s), obs_res)), r))
        wings = tuple(sorted(filter(lambda r: r != apex, obs_res)))
        return (True, (apex, wings[0], wings[1]))
    if len(obs_res) == 2:
        ra, rb = obs_res[0], obs_res[1]
        if popcount_int(ra ^ rb) == 1:
            apex, w1 = (ra, rb) if ra < rb else (rb, ra)
            w2 = min(filter(lambda x: popcount_int(x ^ apex) == 1 and popcount_int(x ^ w1) == 2, range(8)))
            return (True, (apex, w1, w2))
        apex = min(filter(lambda x: popcount_int(x ^ ra) == 1 and popcount_int(x ^ rb) == 1, range(8)))
        return (True, (apex, ra, rb))
    r0 = obs_res[0]
    w1, w2 = r0 ^ 1, r0 ^ 2
    return (True, (r0, w1, w2))


def mod16_coset_split_distances(
    qs: Sequence[int],
    n_bits: int,
    full_p_counts: Optional[Tuple[int, ...]] = None,
) -> Dict[str, object]:
    """Compute exact `3 x 3` `mod 16` coset cross-distances `B_{a, b}(j_2)` and split `A_{j_1, j_2}`."""
    q_tup = tuple(sorted(frozenset(map(int, qs))))
    m_sz = len(q_tup)
    if n_bits < 4 or m_sz == 0:
        return {"supported": False, "n_bits": n_bits, "code_size": m_sz, "exact_viols": 0}
    m_hi = n_bits - 3
    hi_size = 1 << m_hi
    hi_mask = hi_size - 1
    grouped = dict(
        map(
            lambda kv: (kv[0], tuple(sorted(map(lambda q: q >> 3, kv[1])))),
            groupby(sorted(q_tup, key=lambda q: q & 7), key=lambda q: q & 7),
        )
    )
    obs_res = tuple(sorted(grouped.keys()))
    is_q3, triple = _select_q3_triple(obs_res)
    if not is_q3:
        return {"supported": False, "n_bits": n_bits, "code_size": m_sz, "obs_res": obs_res, "exact_viols": 0}
    coset_upper = tuple(map(lambda r: grouped.get(r, ()), triple))
    coset_sizes = tuple(map(len, coset_upper))
    hat_cosets = tuple(map(lambda cu: fwht_exact_int(codewords_to_indicator(cu, m_hi)) if cu else ((0,) * hi_size), coset_upper))
    wts_hi = tuple(map(popcount_int, range(hi_size)))

    def _pair_b(a: int, b: int) -> Tuple[Tuple[int, int], Tuple[int, ...]]:
        if not coset_upper[a] or not coset_upper[b]:
            return ((a, b), (0,) * (m_hi + 1))
        raw = fwht_exact_int(tuple(map(mul, hat_cosets[a], hat_cosets[b])))
        corr = tuple(map(lambda v: v >> m_hi, raw))
        return ((a, b), _bucket_sum_int(corr, wts_hi, m_hi + 1))

    pairs = ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))
    p_ab = dict(map(lambda ab: _pair_b(ab[0], ab[1]), pairs))
    b_ab_frac = dict(map(lambda kv: (kv[0], tuple(map(lambda c: Fraction(c, m_sz), kv[1]))), p_ab.items()))
    # Split counts: j1 = 0 -> (0,0),(1,1),(2,2); j1 = 1 -> 2*(0,1)+2*(0,2); j1 = 2 -> 2*(1,2); j1 = 3 -> 0.
    split_p: Tuple[Tuple[int, ...], ...] = (
        tuple(map(lambda j2: p_ab[(0, 0)][j2] + p_ab[(1, 1)][j2] + p_ab[(2, 2)][j2], range(m_hi + 1))),
        tuple(map(lambda j2: 2 * (p_ab[(0, 1)][j2] + p_ab[(0, 2)][j2]), range(m_hi + 1))),
        tuple(map(lambda j2: 2 * p_ab[(1, 2)][j2], range(m_hi + 1))),
        (0,) * (m_hi + 1),
    )
    recon = [0] * (n_bits + 1)
    reduce(
        lambda _u, j12: recon.__setitem__(j12[0] + j12[1], recon[j12[0] + j12[1]] + split_p[j12[0]][j12[1]]),
        chain.from_iterable(map(lambda j1: tuple(map(lambda j2: (j1, j2), range(m_hi + 1))), range(4))),
        None,
    )
    split_viols = (0 if full_p_counts is None else int(tuple(recon) != tuple(full_p_counts))) + sum(split_p[3])
    dom_idx = max(range(3), key=lambda idx: (coset_sizes[idx], -idx))
    return {
        "supported": True,
        "n_bits": n_bits,
        "m_hi": m_hi,
        "code_size": m_sz,
        "obs_res": obs_res,
        "q3_triple": triple,
        "coset_sizes": coset_sizes,
        "coset_upper_qs": coset_upper,
        "dom_coset_idx": dom_idx,
        "dom_coset_res": triple[dom_idx],
        "dom_coset_frac": round(float(coset_sizes[dom_idx]) / float(m_sz), 6),
        "p_ab": p_ab,
        "b_ab_frac": b_ab_frac,
        "split_p": split_p,
        "split_a_frac": tuple(map(lambda row: tuple(map(lambda c: Fraction(c, m_sz), row)), split_p)),
        "split_recon_viols": split_viols,
        "exact_viols": split_viols,
    }


# --- Exact Fraction-Certified Delsarte LP Bounds ---

def _to_frac_rat(val: float, max_denom: int = 100000000) -> Fraction:
    return Fraction(int(round(val))) if abs(val - round(val)) < 1e-13 else Fraction(val).limit_denominator(max_denom)


def certify_delsarte_lp_dual_exact_frac(
    c_const: Fraction,
    c_vec: Sequence[Fraction],
    eq_frac: Sequence[FracRow],
    ub_frac: Sequence[FracRow],
    lam_raw: Sequence[float],
    y_raw: Sequence[float],
    code_size: int,
    max_denom: int = 100000000,
) -> Dict[str, object]:
    """Certify a maximisation LP upper bound strictly in exact `Fraction` via dual rescaling."""
    n_vars = len(c_vec)
    lam = tuple(map(lambda v: _to_frac_rat(v, max_denom), lam_raw))
    y_vec = tuple(map(lambda v: max(Fraction(0), _to_frac_rat(v, max_denom)), y_raw))
    g_vec: Dict[int, Fraction] = {}

    def _acc(cf: Fraction, terms: Dict[int, Fraction]) -> None:
        if cf == 0:
            return None
        reduce(lambda _u, kv: g_vec.__setitem__(kv[0], g_vec.get(kv[0], Fraction(0)) + cf * kv[1]), terms.items(), None)
        return None

    reduce(lambda _u, i: _acc(lam[i], eq_frac[i][0]), range(min(len(lam), len(eq_frac))), None)
    reduce(lambda _u, i: _acc(y_vec[i], ub_frac[i][0]), range(min(len(y_vec), len(ub_frac))), None)
    eps = max(
        map(lambda p: (c_vec[p] - g_vec.get(p, Fraction(0))) / c_vec[p], filter(lambda p: c_vec[p] > 0, range(n_vars))),
        default=Fraction(0),
    )
    if eps >= 1:
        return {"dual_valid": False, "bound_viols": 1, "bound_frac_str": "FAIL", "bound_float": float("inf"), "max_rc_slack": float(eps)}
    scale = (Fraction(1, 1) / (Fraction(1, 1) - eps)) if eps > 0 else Fraction(1, 1)
    lam_s = tuple(map(lambda v: v * scale, lam))
    y_s = tuple(map(lambda v: v * scale, y_vec))
    g_scaled = dict(map(lambda kv: (kv[0], kv[1] * scale), g_vec.items()))
    min_surplus = min(map(lambda p: g_scaled.get(p, Fraction(0)) - c_vec[p], range(n_vars)), default=Fraction(0))
    bound_exact = (
        c_const
        + sum(map(lambda i: lam_s[i] * eq_frac[i][1], range(min(len(lam_s), len(eq_frac)))), Fraction(0))
        + sum(map(lambda i: y_s[i] * ub_frac[i][1], range(min(len(y_s), len(ub_frac)))), Fraction(0))
    )
    ok = (min_surplus >= 0) and all(map(lambda v: v >= 0, y_s)) and (bound_exact >= Fraction(code_size, 1))
    return {
        "dual_valid": bool(min_surplus >= 0 and all(map(lambda v: v >= 0, y_s))),
        "bound_viols": 0 if ok else 1,
        "bound_exact": bound_exact,
        "bound_frac_str": f"{bound_exact.numerator}/{bound_exact.denominator}",
        "bound_float": round(float(bound_exact), 6),
        "tightness_ratio": round(float(bound_exact) / float(max(1, code_size)), 6),
        "rescale_eps": round(float(eps), 10),
    }


def _extract_max_marginals(res: object, n_eq: int, n_ub: int) -> Tuple[Tuple[float, ...], Tuple[float, ...]]:
    eq_m = getattr(getattr(res, "eqlin", None), "marginals", None)
    ub_m = getattr(getattr(res, "ineqlin", None), "marginals", None)
    lam = tuple(map(lambda v: -float(v), eq_m)) if eq_m is not None else ((0.0,) * n_eq)
    y_vec = tuple(map(lambda v: -float(v), ub_m)) if ub_m is not None else ((0.0,) * n_ub)
    return (lam, y_vec)


def _row_frac_to_float(row: FracRow) -> FloatRow:
    return (list(map(lambda kv: (kv[0], float(kv[1])), sorted(row[0].items()))), float(row[1]))


def solve_delsarte_d1_exact_frac(
    n_bits: int,
    forbidden_dists: Sequence[int],
    code_size: int,
    actual_a_frac: Optional[Sequence[Fraction]] = None,
    k_mat: Optional[Tuple[Tuple[int, ...], ...]] = None,
) -> Dict[str, object]:
    """Solve classical binary Delsarte LP on `H(n, 2)` with exact `Fraction` dual certification."""
    if not HAS_NUMPY_SCIPY:
        return {"skipped": True, "dual_valid": True, "bound_viols": 0, "primal_viols": 0}
    forb = frozenset(filter(lambda j: 1 <= j <= n_bits, forbidden_dists))
    active = tuple(filter(lambda j: j not in forb, range(1, n_bits + 1)))
    if not active:
        ok = code_size <= 1
        return {"skipped": False, "dual_valid": True, "bound_viols": 0 if ok else 1, "primal_viols": 0, "bound_float": 1.0, "tightness_ratio": round(1.0 / float(max(1, code_size)), 6), "bound_frac_str": "1/1"}
    km = k_mat if k_mat is not None else krawtchouk_matrix_int(n_bits)
    ub_frac: Tuple[FracRow, ...] = tuple(
        map(
            lambda k: (dict(filter(lambda iv: iv[1] != 0, map(lambda p: (p[0], Fraction(-km[k][p[1]], 1)), enumerate(active)))), Fraction(km[k][0], 1)),
            range(1, n_bits + 1),
        )
    )
    primal_viols = 0
    if actual_a_frac is not None:
        primal_viols = sum(
            map(lambda r: int(sum(map(lambda kv: kv[1] * actual_a_frac[active[kv[0]]], r[0].items()), Fraction(0)) > r[1]), ub_frac)
        ) + sum(map(lambda j: int(actual_a_frac[j] != 0), forb))
    c_min = [-1.0] * len(active)
    status, _x, _fun, res = solve_polytope_lp_robust(
        [], tuple(map(_row_frac_to_float, ub_frac)), len(active), c_min, [0.0] * len(active), [None] * len(active)  # type: ignore[list-item]
    )
    if status != "OPTIMAL" or res is None:
        return {"skipped": False, "status": status, "dual_valid": False, "bound_viols": 1, "primal_viols": primal_viols, "bound_float": float("inf"), "tightness_ratio": float("inf")}
    lam, y_vec = _extract_max_marginals(res, 0, len(ub_frac))
    cert = certify_delsarte_lp_dual_exact_frac(
        Fraction(1, 1), (Fraction(1, 1),) * len(active), (), ub_frac, lam, y_vec, code_size
    )
    cert.pop("bound_exact", None)
    return {"skipped": False, "status": status, "n_vars": len(active), "n_forb": len(forb), "primal_viols": primal_viols, **cert}


def solve_delsarte_mod16_split_exact_frac(
    n_bits: int,
    split_info: Dict[str, object],
    code_size: int,
) -> Dict[str, object]:
    """Solve `D2` product-scheme `H(3, 2) x H(n - 3, 2)` Delsarte LP with `Q_3` coset-mass cuts."""
    if not HAS_NUMPY_SCIPY or not bool(split_info.get("supported", False)):
        return {"skipped": True, "dual_valid": True, "bound_viols": 0, "primal_viols": 0}
    m_hi = int(split_info["m_hi"])  # type: ignore[arg-type]
    split_p: Tuple[Tuple[int, ...], ...] = split_info["split_p"]  # type: ignore[assignment]
    split_a: Tuple[Tuple[Fraction, ...], ...] = split_info["split_a_frac"]  # type: ignore[assignment]
    # Active variables: (j1, j2) with j1 in {0, 1, 2}, (j1, j2) != (0, 0), and split_p[j1][j2] > 0.
    all_pairs = tuple(chain.from_iterable(map(lambda j1: tuple(map(lambda j2: (j1, j2), range(m_hi + 1))), range(3))))
    active = tuple(filter(lambda p: p != (0, 0) and split_p[p[0]][p[1]] > 0, all_pairs))
    n_v = len(active)
    if n_v == 0:
        return {"skipped": False, "dual_valid": True, "bound_viols": 0 if code_size <= 1 else 1, "primal_viols": 0, "bound_float": 1.0, "tightness_ratio": round(1.0 / float(max(1, code_size)), 6), "bound_frac_str": "1/1"}
    k3 = krawtchouk_matrix_int(3)
    km = krawtchouk_matrix_int(m_hi)
    k_pairs = tuple(filter(lambda kk: kk != (0, 0), chain.from_iterable(map(lambda k1: tuple(map(lambda k2: (k1, k2), range(m_hi + 1))), range(4)))))
    kraw_rows: Tuple[FracRow, ...] = tuple(
        map(
            lambda kk: (
                dict(filter(lambda iv: iv[1] != 0, map(lambda ip: (ip[0], Fraction(-k3[kk[0]][ip[1][0]] * km[kk[1]][ip[1][1]], 1)), enumerate(active)))),
                Fraction(k3[kk[0]][0] * km[kk[1]][0], 1),
            ),
            k_pairs,
        )
    )
    # 3 exact Q_3 algebraic coset-mass inequalities valid for ALL (m_0, m_1, m_2) >= 0.
    row_q1: FracRow = (dict(map(lambda ip: (ip[0], Fraction(-2 if ip[1][0] == 0 else 1, 1)), enumerate(active))), Fraction(2, 1))
    row_q2: FracRow = (dict(map(lambda ip: (ip[0], Fraction(-1 if ip[1][0] in (0, 2) else 1, 1)), enumerate(active))), Fraction(1, 1))
    row_q3: FracRow = (dict(map(lambda ip: (ip[0], Fraction(-1 if ip[1][0] in (0, 1) else 1, 1)), enumerate(active))), Fraction(1, 1))
    ub_frac = kraw_rows + (row_q1, row_q2, row_q3)
    primal_viols = sum(
        map(lambda r: int(sum(map(lambda kv: kv[1] * split_a[active[kv[0]][0]][active[kv[0]][1]], r[0].items()), Fraction(0)) > r[1]), ub_frac)
    )
    status, _x, _fun, res = solve_polytope_lp_robust(
        [], tuple(map(_row_frac_to_float, ub_frac)), n_v, [-1.0] * n_v, [0.0] * n_v, [None] * n_v  # type: ignore[list-item]
    )
    if status != "OPTIMAL" or res is None:
        return {"skipped": False, "status": status, "dual_valid": False, "bound_viols": 1, "primal_viols": primal_viols, "bound_float": float("inf"), "tightness_ratio": float("inf")}
    lam, y_vec = _extract_max_marginals(res, 0, len(ub_frac))
    cert = certify_delsarte_lp_dual_exact_frac(Fraction(1, 1), (Fraction(1, 1),) * n_v, (), ub_frac, lam, y_vec, code_size)
    cert.pop("bound_exact", None)
    return {"skipped": False, "status": status, "n_vars": n_v, "n_cuts": len(ub_frac), "primal_viols": primal_viols, **cert}


def solve_delsarte_coset_block_exact_frac(
    n_bits: int,
    split_info: Dict[str, object],
    code_size: int,
) -> Dict[str, object]:
    """Compute `D3_sum` (sum of per-coset `D1` bounds) and `D3_block` (`3 x 3` block-Krawtchouk LP)."""
    if not HAS_NUMPY_SCIPY or not bool(split_info.get("supported", False)):
        return {"skipped": True, "dual_valid": True, "bound_viols": 0, "primal_viols": 0}
    m_hi = int(split_info["m_hi"])  # type: ignore[arg-type]
    coset_upper: Tuple[Tuple[int, ...], ...] = split_info["coset_upper_qs"]  # type: ignore[assignment]
    p_ab: Dict[Tuple[int, int], Tuple[int, ...]] = split_info["p_ab"]  # type: ignore[assignment]
    b_ab: Dict[Tuple[int, int], Tuple[Fraction, ...]] = split_info["b_ab_frac"]  # type: ignore[assignment]
    km = krawtchouk_matrix_int(m_hi)

    def _coset_d1(idx: int) -> Tuple[float, int, int]:
        cu = coset_upper[idx]
        if not cu:
            return (0.0, 0, 0)
        if len(cu) == 1:
            return (1.0, 0, 0)
        hm = hamming_distance_and_macwilliams(cu, m_hi, k_mat=km)
        d1 = solve_delsarte_d1_exact_frac(m_hi, hm["missing_dists"], len(cu), actual_a_frac=hm["a_frac"], k_mat=km)  # type: ignore[arg-type]
        return (float(d1["bound_float"]), int(d1["bound_viols"]) + int(not bool(d1["dual_valid"])), int(d1["primal_viols"]))  # type: ignore[arg-type]

    cs_res = tuple(map(_coset_d1, range(3)))
    d3_sum_val = sum(map(lambda r: r[0], cs_res))
    d3_sum_viols = sum(map(lambda r: r[1], cs_res)) + int(d3_sum_val + 1e-6 < float(code_size))
    d3_sum_pviols = sum(map(lambda r: r[2], cs_res))

    pairs = ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))
    all_vars = tuple(chain.from_iterable(map(lambda ab: tuple(map(lambda j2: (ab[0], ab[1], j2), range(m_hi + 1))), pairs)))
    active = tuple(filter(lambda v: p_ab[(v[0], v[1])][v[2]] > 0, all_vars))
    n_v = len(active)
    eq_row: FracRow = (
        dict(map(lambda ip: (ip[0], Fraction(1, 1)), filter(lambda ip: ip[1][0] == ip[1][1] and ip[1][2] == 0, enumerate(active)))),
        Fraction(1, 1),
    )

    def _psd_row(kw: Tuple[int, Tuple[int, int, int]]) -> FracRow:
        k_val, w = kw

        def _coef(abj: Tuple[int, int, int]) -> Fraction:
            a, b, j2 = abj
            wt_ab = (w[a] * w[b]) if a == b else (2 * w[a] * w[b])
            return Fraction(-wt_ab * km[k_val][j2], 1)

        terms = dict(filter(lambda iv: iv[1] != 0, map(lambda ip: (ip[0], _coef(ip[1])), enumerate(active))))
        return (terms, Fraction(0, 1))

    kw_list = tuple(chain.from_iterable(map(lambda k: tuple(map(lambda w: (k, w), _PSD_TEST_VECTORS_3)), range(m_hi + 1))))
    ub_frac = tuple(filter(lambda r: bool(r[0]), map(_psd_row, kw_list)))
    c_frac = tuple(map(lambda v: Fraction(1 if v[0] == v[1] else 2, 1), active))
    c_min = list(map(lambda f: -float(f), c_frac))
    eq_p_viol = int(sum(map(lambda kv: kv[1] * b_ab[(active[kv[0]][0], active[kv[0]][1])][active[kv[0]][2]], eq_row[0].items()), Fraction(0)) != eq_row[1])
    ub_p_viol = sum(
        map(lambda r: int(sum(map(lambda kv: kv[1] * b_ab[(active[kv[0]][0], active[kv[0]][1])][active[kv[0]][2]], r[0].items()), Fraction(0)) > r[1]), ub_frac)
    )
    primal_viols = d3_sum_pviols + eq_p_viol + ub_p_viol
    status, _x, _fun, res = solve_polytope_lp_robust(
        [_row_frac_to_float(eq_row)], tuple(map(_row_frac_to_float, ub_frac)), n_v, c_min, [0.0] * n_v, [None] * n_v  # type: ignore[list-item]
    )
    if status != "OPTIMAL" or res is None:
        return {"skipped": False, "status": status, "dual_valid": False, "bound_viols": 1 + d3_sum_viols, "primal_viols": primal_viols, "d3_sum_float": round(d3_sum_val, 6), "d3_sum_ratio": round(d3_sum_val / float(max(1, code_size)), 6), "bound_float": float("inf"), "tightness_ratio": float("inf")}
    lam, y_vec = _extract_max_marginals(res, 1, len(ub_frac))
    cert = certify_delsarte_lp_dual_exact_frac(Fraction(0, 1), c_frac, (eq_row,), ub_frac, lam, y_vec, code_size)
    cert.pop("bound_exact", None)
    return {
        "skipped": False,
        "status": status,
        "n_vars": n_v,
        "n_cuts": len(ub_frac),
        "d3_sum_float": round(d3_sum_val, 6),
        "d3_sum_ratio": round(d3_sum_val / float(max(1, code_size)), 6),
        "d3_sum_viols": d3_sum_viols,
        "primal_viols": primal_viols,
        "dual_valid": bool(cert["dual_valid"]) and d3_sum_viols == 0,
        "bound_viols": int(cert["bound_viols"]) + d3_sum_viols,
        "bound_frac_str": cert["bound_frac_str"],
        "bound_float": cert["bound_float"],
        "tightness_ratio": cert["tightness_ratio"],
        "rescale_eps": cert["rescale_eps"],
    }


# --- Exact Reed-Muller RM(1, n) and RM(2, n) Coset-Syndrome Primitives ---

def f2_superset_syndrome(truth_table: Sequence[int], n_vars: int) -> Tuple[int, ...]:
    """Exact `O(n 2^n)` superset-zeta transform `s_S = sum_{x supseteq S} f(x) mod 2`."""
    size = 1 << n_vars
    if len(truth_table) != size:
        raise ValueError("truth_table length must equal 2^n_vars")

    def _stage(vec: List[int], bit_idx: int) -> List[int]:
        mask = 1 << bit_idx
        return list(map(lambda m: vec[m] if (m & mask) else (vec[m] ^ vec[m | mask]), range(size)))

    return tuple(reduce(_stage, range(n_vars), list(map(lambda v: int(v) & 1, truth_table))))


def _select_invariant_deriv_shifts(qs: Tuple[int, ...], n_bits: int, autocorr_r: Tuple[int, ...], exhaustive_max_n: int) -> Tuple[int, ...]:
    size = 1 << n_bits
    if n_bits <= exhaustive_max_n:
        return tuple(range(1, size))
    w1 = tuple(map(lambda i: 1 << i, range(n_bits)))
    w2 = tuple(map(lambda ij: (1 << ij[0]) | (1 << ij[1]), combinations(range(n_bits), 2)))
    all_ones = (size - 1,)
    top_ac = tuple(
        map(lambda kv: kv[0], sorted(filter(lambda kv: kv[0] > 0 and kv[1] > 0, enumerate(autocorr_r)), key=lambda kv: (-kv[1], kv[0]))[:16])
    )
    return tuple(sorted(frozenset(w1 + w2 + all_ones + top_ac)))


def rm1_rm2_coset_syndrome_spectrum(
    qs: Sequence[int],
    n_bits: int,
    exhaustive_deriv_max_n: int = 7,
    hm_info: Optional[Dict[str, object]] = None,
) -> Dict[str, object]:
    """Compute `RM(1, n)` / `RM(2, n)` parity-check syndromes, Walsh moments, and `GA(n,2)` derivatives."""
    size = 1 << n_bits
    q_tup = tuple(sorted(frozenset(map(int, qs))))
    m_sz = len(q_tup)
    if m_sz == 0 or n_bits < 3:
        return {"empty": True, "n_bits": n_bits, "code_size": m_sz}
    ind = codewords_to_indicator(q_tup, n_bits)
    q_set = frozenset(q_tup)
    hm = hm_info if hm_info is not None else hamming_distance_and_macwilliams(q_tup, n_bits)
    hat_f: Tuple[int, ...] = hm["hat_f"]  # type: ignore[assignment]
    autocorr_r: Tuple[int, ...] = hm["autocorr_r"]  # type: ignore[assignment]
    wts = tuple(map(popcount_int, range(size)))

    syn = f2_superset_syndrome(ind, n_bits)
    rm1_idx = tuple(filter(lambda s: wts[s] <= n_bits - 2, range(size)))
    rm2_idx = tuple(filter(lambda s: wts[s] <= n_bits - 3, range(size)))
    wt1_idx = tuple(filter(lambda s: wts[s] == 1, range(size)))
    wt2_idx = tuple(filter(lambda s: wts[s] == 2, range(size)))
    rm1_syn_d = float(sum(map(lambda s: syn[s], rm1_idx))) / float(max(1, len(rm1_idx)))
    rm2_syn_d = float(sum(map(lambda s: syn[s], rm2_idx))) / float(max(1, len(rm2_idx)))
    syn_wt1_d = float(sum(map(lambda s: syn[s], wt1_idx))) / float(max(1, len(wt1_idx)))
    syn_wt2_d = float(sum(map(lambda s: syn[s], wt2_idx))) / float(max(1, len(wt2_idx)))

    anf = f2_mobius_anf(ind, n_bits)
    anf_d2_idx = tuple(filter(lambda s: wts[s] >= 2, range(size)))
    anf_d3_idx = tuple(filter(lambda s: wts[s] >= 3, range(size)))
    rm1_anf_tail = float(sum(map(lambda s: anf[s], anf_d2_idx))) / float(max(1, len(anf_d2_idx)))
    rm2_anf_tail = float(sum(map(lambda s: anf[s], anf_d3_idx))) / float(max(1, len(anf_d3_idx)))

    # RM(1, n) Walsh coset metrics (GA(n, 2)-invariant except e_0 exclusion for mod-4 parity).
    max_abs_all = max(map(abs, hat_f))
    nontriv_bias = max(map(abs, map(lambda u: hat_f[u], filter(lambda u: u not in (0, 1), range(size)))), default=0)
    walsh_l1 = float(sum(map(abs, hat_f[1:]))) / float(m_sz * max(1, size - 1))
    walsh_l4 = float(sum(map(lambda v: v ** 4, hat_f))) / float(size * (m_sz ** 3))
    rm1_min_dist = min(m_sz, max(0, (size - max(map(lambda u: abs((size if u == 0 else 0) - 2 * hat_f[u]), range(size)))) // 2))
    hat_cube = tuple(map(lambda v: v * v * v, hat_f))
    raw_3sum = fwht_exact_int(hat_cube)
    max_3sum = max(map(lambda v: v >> n_bits, raw_3sum))

    shifts = _select_invariant_deriv_shifts(q_tup, n_bits, autocorr_r, exhaustive_deriv_max_n)

    def _deriv_stats(a_shift: int) -> Tuple[int, float, float]:
        inter_qs = tuple(filter(lambda q: (q ^ a_shift) in q_set, q_tup))
        hat_inter = fwht_exact_int(codewords_to_indicator(inter_qs, n_bits)) if inter_qs else ((0,) * size)
        wt_da = 2 * (m_sz - len(inter_qs))
        if wt_da == 0:
            return (0, 0.0, 0.0)
        hat_da = tuple(
            map(
                lambda u: (((-1 if (popcount_int(u & a_shift) & 1) else 1) + 1) * hat_f[u]) - 2 * hat_inter[u],
                range(size),
            )
        )
        # Signed {-1, +1} Walsh transform of D_a 1_C: size*[u==0] - 2*hat_da[u].
        max_h = max(map(lambda u: abs((size if u == 0 else 0) - 2 * hat_da[u]), range(size)))
        nl1 = (size - max_h) // 2
        nz_bias = max(map(abs, hat_da[1:]), default=0) / float(wt_da)
        u3 = float(sum(map(lambda v: v ** 4, hat_da))) / float(size * (wt_da ** 3))
        return (nl1, nz_bias, u3)

    d_stats = tuple(map(_deriv_stats, shifts))
    max_nl1 = max(map(lambda s: s[0], d_stats), default=0)
    carlet_nl2_lb = max_nl1 / 2.0
    nz_d = tuple(filter(lambda s: s[1] > 0.0 or s[2] > 0.0, d_stats))
    return {
        "empty": False,
        "n_bits": n_bits,
        "code_size": m_sz,
        "n_deriv_shifts": len(shifts),
        "rm1_syn_density": round(rm1_syn_d, 6),
        "rm2_syn_density": round(rm2_syn_d, 6),
        "syn_wt1_density": round(syn_wt1_d, 6),
        "syn_wt2_density": round(syn_wt2_d, 6),
        "rm1_anf_tail_density": round(rm1_anf_tail, 6),
        "rm2_anf_tail_density": round(rm2_anf_tail, 6),
        "rm1_min_dist": rm1_min_dist,
        "rm1_max_abs_norm": round(float(max_abs_all) / float(m_sz), 6),
        "rm1_nontriv_max_bias": round(float(nontriv_bias) / float(m_sz), 6),
        "rm1_walsh_l1_norm": round(walsh_l1, 6),
        "rm1_walsh_l4_norm": round(walsh_l4, 6),
        "rm1_max_3sum_norm": round(float(max_3sum) / float(m_sz * m_sz), 6),
        "rm2_carlet_nl2_lb": carlet_nl2_lb,
        "rm2_carlet_nl2_lb_ratio": round(carlet_nl2_lb / float(m_sz), 6),
        "rm2_deriv_nl1_mean_ratio": round(mean_float(tuple(map(lambda s: float(s[0]) / float(m_sz), d_stats))), 6),
        "rm2_deriv_max_bias_ratio": round(mean_float(tuple(map(lambda s: s[1], nz_d))), 6) if nz_d else 0.0,
        "rm2_deriv_u3_proxy": round(mean_float(tuple(map(lambda s: s[2], nz_d))), 6) if nz_d else 0.0,
    }


# APAF Bioinformatics | coding_delsarte_ops.py | Approved | 2026-12-22
