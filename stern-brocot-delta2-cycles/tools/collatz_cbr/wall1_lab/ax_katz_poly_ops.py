"""Exact zero-loop Chevalley-Warning and Ax-Katz polynomial primitives over F_p.

Implements exact `p`-adic valuations, multidimensional reduced Lagrange/Newton polynomial
transforms over `F_p^{m_p}` (`p in {2, 3, 5, 7}`), exact Stickelberger / Moreno-Moreno and
classic Ax-Katz count-valuation lower bounds, carry-circuit overdetermination audits (raw and
post-unit/XOR over `F_2`, arithmetic vs. Boolean-constrained over `F_p`), and a binomial
`mod 16`-density random cone sampler that does not pin `#R == #S`.

AST-auditable zero-loop, Python 3.9.6-safe (no `slots=True`, no `int.bit_count()`), and guards
optional `numpy` imports so `/usr/bin/python3` passes cleanly.
"""

from __future__ import annotations

from functools import lru_cache, reduce
from itertools import chain, groupby, product
import math
import operator
import random
from typing import Dict, Sequence, Tuple

from .overnight_common import vp_int
from .bit_circuit_proof_ops import (
    build_f2_carry_polynomial_system,
    m_min_strict_ballot,
    run_f2_unit_xor_propagation,
)

try:
    import numpy as _np
    HAS_NUMPY = True
except Exception:
    _np = None  # type: ignore[assignment]
    HAS_NUMPY = False

AX_KATZ_PRIMES: Tuple[int, ...] = (2, 3, 5, 7)

__all__ = (
    "AX_KATZ_PRIMES",
    "HAS_NUMPY",
    "carry_system_ax_katz_audit",
    "fp_full_adder_nonbool_root_count",
    "fp_poly_degree_and_ax_katz",
    "fp_poly_eval_point",
    "fp_poly_transform",
    "indicator_to_fp_cube",
    "min_base_p_digits",
    "planted_affine_subspace_cube",
    "sample_mod16_binom_random_cone",
    "vandermonde_inv_mod_p",
    "verify_fp_poly_transform_roundtrip",
)


def min_base_p_digits(upper_exclusive: int, p: int) -> int:
    """Least integer `m >= 1` such that `p^m >= upper_exclusive`."""
    target = max(1, int(upper_exclusive))
    p_i = int(p)
    if p_i < 2:
        raise ValueError("prime base p must be >= 2")
    est = max(1, int(math.ceil(math.log(float(target), float(p_i)))) - 1)
    return int(next(filter(lambda m: (p_i ** m) >= target, range(est, est + 6))))


@lru_cache(maxsize=16)
def vandermonde_inv_mod_p(p: int) -> Tuple[Tuple[int, ...], ...]:
    """Exact `p x p` Lagrange interpolation matrix mapping values on `F_p` to coeffs of `y^e`.

    For any function `f: F_p -> F_p`, its unique reduced polynomial `sum_{e=0}^{p-1} c_e y^e`
    satisfies: `c_0 = f(0)`, `c_e = -sum_{y=1}^{p-1} y^{p - 1 - e} f(y) mod p` for
    `1 <= e <= p - 2`, and `c_{p-1} = -sum_{y=0}^{p-1} f(y) mod p`.
    """
    p_i = int(p)
    if p_i < 2:
        raise ValueError("prime base p must be >= 2")

    def _row(e: int) -> Tuple[int, ...]:
        if e == 0:
            return (1,) + (0,) * (p_i - 1)
        if e == p_i - 1:
            return (p_i - 1,) * p_i
        return (0,) + tuple(map(lambda y: (-pow(y, p_i - 1 - e, p_i)) % p_i, range(1, p_i)))

    return tuple(map(_row, range(p_i)))


@lru_cache(maxsize=32)
def _digit_sum_table(p: int, m_vars: int) -> Tuple[int, ...]:
    """Cached base-`p` digit-sum (total monomial degree) table of length `p^m_vars`."""
    p_i = int(p)

    def _extend(prev: Tuple[int, ...], _k: int) -> Tuple[int, ...]:
        return tuple(chain.from_iterable(map(lambda d: tuple(map(lambda s: s + d, prev)), range(p_i))))

    return reduce(_extend, range(int(m_vars)), (0,))


def _fp_poly_transform_stdlib(vals: Tuple[int, ...], p: int, m_vars: int) -> Tuple[int, ...]:
    mat = vandermonde_inv_mod_p(p)
    size = len(vals)

    def _axis_pass(cur: Tuple[int, ...], axis: int) -> Tuple[int, ...]:
        stride = p ** axis
        block = stride * p
        n_groups = size // block

        def _group(g_idx: int) -> Tuple[int, ...]:
            base = g_idx * block

            def _out_pos(idx: int) -> int:
                d_out, rem = divmod(idx, stride)
                row = mat[d_out]
                return sum(map(lambda d_in: row[d_in] * cur[base + d_in * stride + rem], range(p))) % p

            return tuple(map(_out_pos, range(block)))

        return tuple(chain.from_iterable(map(_group, range(n_groups))))

    return reduce(_axis_pass, range(m_vars), tuple(map(lambda v: int(v) % p, vals)))


def fp_poly_transform(
    truth_table: Sequence[int], p: int, m_vars: int, force_stdlib: bool = False,
) -> Tuple[int, ...]:
    """Compute unique reduced polynomial coefficients over `F_p^{m_vars}` (little-endian base `p`)."""
    p_i, m_i = int(p), int(m_vars)
    size = p_i ** m_i
    if len(truth_table) != size:
        raise ValueError(f"truth_table length {len(truth_table)} != {p_i}^{m_i} = {size}")
    if m_i == 0:
        return (int(truth_table[0]) % p_i,)
    if HAS_NUMPY and _np is not None and (not force_stdlib) and size >= 25:
        mat_np = _np.asarray(vandermonde_inv_mod_p(p_i), dtype=_np.int64)
        arr = (_np.asarray(truth_table, dtype=_np.int64) % p_i).reshape((p_i,) * m_i)

        def _np_axis(cur: object, axis_idx: int) -> object:
            # Little-endian index corresponds to axis `m_i - 1 - axis_idx` in C-order reshape.
            ax = m_i - 1 - axis_idx
            moved = _np.moveaxis(cur, ax, 0)  # type: ignore[arg-type]
            flat = moved.reshape(p_i, -1)
            trans = (mat_np @ flat) % p_i
            return _np.moveaxis(trans.reshape(moved.shape), 0, ax)

        out_arr = reduce(_np_axis, range(m_i), arr)
        return tuple(map(int, out_arr.reshape(size).tolist()))
    return _fp_poly_transform_stdlib(tuple(map(int, truth_table)), p_i, m_i)


def _index_to_digits(idx: int, p: int, m_vars: int) -> Tuple[int, ...]:
    def _step(acc: Tuple[int, Tuple[int, ...]], _k: int) -> Tuple[int, Tuple[int, ...]]:
        cur, digs = acc
        q, r = divmod(cur, p)
        return (q, digs + (r,))

    return reduce(_step, range(m_vars), (int(idx), ()))[1]


def fp_poly_eval_point(coeffs: Sequence[int], point_idx: int, p: int, m_vars: int) -> int:
    """Evaluate reduced polynomial `coeffs` over `F_p^{m_vars}` at little-endian index `point_idx`."""
    p_i, m_i = int(p), int(m_vars)
    p_digs = _index_to_digits(point_idx, p_i, m_i)
    pow_tbl = tuple(map(lambda y: tuple(map(lambda e: pow(y, e, p_i), range(p_i))), p_digs))

    def _term(mon_idx: int) -> int:
        c_v = int(coeffs[mon_idx]) % p_i
        if c_v == 0:
            return 0
        e_digs = _index_to_digits(mon_idx, p_i, m_i)
        return (c_v * reduce(operator.mul, map(lambda k: pow_tbl[k][e_digs[k]], range(m_i)), 1)) % p_i

    return sum(map(_term, range(len(coeffs)))) % p_i


def verify_fp_poly_transform_roundtrip(
    truth_table: Sequence[int], coeffs: Sequence[int], p: int, m_vars: int, n_samples: int = 32,
) -> int:
    """Return count of mismatching round-trip evaluations on evenly spaced sample points."""
    size = len(truth_table)
    if size == 0:
        return 0
    step = max(1, size // max(1, int(n_samples)))
    pts = tuple(range(0, size, step))[:n_samples]
    return sum(map(lambda idx: int(fp_poly_eval_point(coeffs, idx, p, m_vars) != (int(truth_table[idx]) % p)), pts))


def indicator_to_fp_cube(qs: Sequence[int], p: int, m_vars: int) -> Tuple[int, ...]:
    """Embed integer subset `qs subset [0, p^{m_vars})` as a `{0, 1}` indicator tuple."""
    size = int(p) ** int(m_vars)
    q_set = frozenset(map(int, qs))
    if any(map(lambda q: q < 0 or q >= size, q_set)):
        raise ValueError(f"element out of [0, {size})")
    return tuple(map(lambda idx: 1 if idx in q_set else 0, range(size)))


def planted_affine_subspace_cube(p: int, m_vars: int, codim: int) -> Tuple[Tuple[int, ...], int]:
    """Return indicator cube and exact cardinality for `{y in F_p^m : y_0 = ... = y_{codim-1} = 0}`."""
    p_i, m_i = int(p), int(m_vars)
    c_i = max(1, min(m_i, int(codim)))
    div = p_i ** c_i
    cube = tuple(map(lambda idx: 1 if (idx % div) == 0 else 0, range(p_i ** m_i)))
    return (cube, p_i ** (m_i - c_i))


def fp_poly_degree_and_ax_katz(
    coeffs: Sequence[int], p: int, m_vars: int, count_s: int,
) -> Dict[str, object]:
    """Compute exact `F_p` polynomial degree, Stickelberger/Ax-Katz bounds, and `v_p(#S)` defect."""
    p_i, m_i, cnt = int(p), int(m_vars), int(count_s)
    size = p_i ** m_i
    degs = _digit_sum_table(p_i, m_i)
    nz_indices = tuple(filter(lambda i: (int(coeffs[i]) % p_i) != 0, range(size)))
    n_nz = len(nz_indices)
    max_deg = (p_i - 1) * m_i
    poly_deg = max(map(lambda i: degs[i], nz_indices), default=-1)
    top_deg_gap = (max_deg - poly_deg) if poly_deg >= 0 else (max_deg + 1)

    if poly_deg > 0:
        mu_exp_pi = int(math.ceil(float((p_i - 1) * m_i) / float(poly_deg)))
        mu_stick = max(0, int(math.ceil(float(mu_exp_pi - 1) / float(p_i - 1))))
        mu_ak_classic = max(0, int(math.ceil(float(m_i - poly_deg) / float(poly_deg)))) if poly_deg < m_i else 0
    elif poly_deg == 0:
        mu_exp_pi = (p_i - 1) * m_i
        mu_stick = m_i
        mu_ak_classic = m_i
    else:
        mu_exp_pi = (p_i - 1) * m_i
        mu_stick = 0
        mu_ak_classic = 0

    vp_s = vp_int(cnt, p_i) if cnt > 0 else None
    ak_defect = (vp_s - mu_stick) if vp_s is not None else 0
    ak_viols = int(0 < cnt < size and vp_s is not None and vp_s < mu_stick)
    return {
        "p": p_i,
        "m_vars": m_i,
        "cube_size": size,
        "count_s": cnt,
        "poly_deg": poly_deg,
        "max_possible_deg": max_deg,
        "top_deg_gap": top_deg_gap,
        "nonzero_monoms": n_nz,
        "monom_density": round(float(n_nz) / float(max(1, size)), 6),
        "mu_exp_pi": mu_exp_pi,
        "mu_stick": mu_stick,
        "mu_ak_classic": mu_ak_classic,
        "vp_count": vp_s,
        "vp_count_capped": float(vp_s) if vp_s is not None else float(m_i + 1),
        "ak_defect": ak_defect,
        "ak_bound_viols": ak_viols,
    }


def fp_full_adder_nonbool_root_count(p: int) -> Dict[str, object]:
    """Count solutions to `a + b + k - s - 2 k' == 0 (mod p)` in `F_p^5` vs. `8` Boolean tuples."""
    p_i = int(p)
    tuples_5 = product(range(p_i), repeat=5)
    n_fp = sum(map(lambda t: int((t[0] + t[1] + t[2] - t[3] - 2 * t[4]) % p_i == 0), tuples_5))
    n_bool = sum(map(lambda t: int((t[0] + t[1] + t[2] - t[3] - 2 * t[4]) == 0), product((0, 1), repeat=5)))
    return {
        "p": p_i,
        "fp_root_count": n_fp,
        "expected_fp_roots": p_i ** 4,
        "bool_root_count": n_bool,
        "nonbool_excess": n_fp - n_bool,
        "ok": (n_fp == (p_i ** 4)) and (n_bool == 8),
    }


def carry_system_ax_katz_audit(
    a_val: int, c_val: int, bits_b: int, horizon_l: int,
) -> Dict[str, object]:
    """Audit Chevalley-Warning / Ax-Katz degree sums on unwrapped `B`-bit carry systems."""
    psys = build_f2_carry_polynomial_system(a_val, c_val, bits_b, horizon_l)
    polys = psys["polys"]  # type: ignore[assignment]
    n_raw = int(psys["n_vars"])  # type: ignore[arg-type]
    degs_raw = tuple(map(lambda poly: max(map(len, poly), default=0), polys))  # type: ignore[arg-type]
    dsum_raw = sum(degs_raw)
    dmax_raw = max(degs_raw, default=0)
    def_raw = n_raw - dsum_raw
    mu_raw = max(0, int(math.ceil(float(n_raw - dsum_raw) / float(max(1, dmax_raw))))) if dsum_raw < n_raw else 0

    prop = run_f2_unit_xor_propagation(psys)
    rem_p = prop["rem_polys"]  # type: ignore[assignment]
    n_rem = int(prop["n_vars_remaining"])  # type: ignore[arg-type]
    degs_rem = tuple(map(lambda poly: max(map(len, poly), default=0), rem_p))  # type: ignore[arg-type]
    dsum_rem = sum(degs_rem)
    dmax_rem = max(degs_rem, default=0)
    def_rem = n_rem - dsum_rem
    mu_rem = max(0, int(math.ceil(float(n_rem - dsum_rem) / float(max(1, dmax_rem))))) if dsum_rem < n_rem else 0

    # Over F_p (p >= 3), Boolean constraints v(v-1) = 0 add 2 * n_vars to sum d_j.
    dsum_fp_bool = dsum_raw + 2 * n_raw
    def_fp_bool = n_raw - dsum_fp_bool
    m_req = m_min_strict_ballot(horizon_l)
    return {
        "a_val": a_val,
        "c_val": c_val,
        "bits_b": bits_b,
        "horizon_l": horizon_l,
        "m_req": m_req,
        "f2_raw_n_vars": n_raw,
        "f2_raw_n_polys": len(polys),  # type: ignore[arg-type]
        "f2_raw_deg_sum": dsum_raw,
        "f2_raw_d_max": dmax_raw,
        "f2_raw_deficit": def_raw,
        "f2_raw_mu_ak": mu_raw,
        "f2_xor_unsat": bool(prop["unsat_unit_xor"]),
        "f2_xor_n_vars": n_rem,
        "f2_xor_n_polys": len(rem_p),  # type: ignore[arg-type]
        "f2_xor_deg_sum": dsum_rem,
        "f2_xor_d_max": dmax_rem,
        "f2_xor_deficit": def_rem,
        "f2_xor_mu_ak": mu_rem,
        "fp_bool_deg_sum": dsum_fp_bool,
        "fp_bool_deficit": def_fp_bool,
        "overdetermined_all": (def_raw < 0) and (def_rem <= 0) and (def_fp_bool < 0),
    }


def sample_mod16_binom_random_cone(
    target_zs: Sequence[int], bits_b: int, seed: int,
) -> Tuple[int, ...]:
    """Sample odd integers in `[1, 2^B)` matching per-`mod 16` density binomially (`#R` varies)."""
    rng = random.Random(int(seed))
    hi = 1 << int(bits_b)
    grouped = dict(
        map(
            lambda kv: (kv[0], len(tuple(kv[1]))),
            groupby(sorted(target_zs, key=lambda z: z & 15), key=lambda z: z & 15),
        )
    )
    residues = tuple(range(1, min(16, hi), 2))

    def _draw(r: int) -> Tuple[int, ...]:
        pool = tuple(range(r, hi, 16))
        cnt = grouped.get(r, 0)
        if cnt <= 0 or not pool:
            return ()
        prob = min(1.0, float(cnt) / float(len(pool)))
        return tuple(filter(lambda x: rng.random() < prob, pool))

    return tuple(sorted(chain.from_iterable(map(_draw, residues))))


# APAF Bioinformatics | ax_katz_poly_ops.py | Approved | 2026-12-22
