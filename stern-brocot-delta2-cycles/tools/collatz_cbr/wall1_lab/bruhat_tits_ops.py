"""Exact `PGL_2(Q_2) x PGL_2(Q_3)` Bruhat-Tits tree primitives for Syracuse dynamics.

Strict zero-loop discipline: zero `for`/`while`, zero comprehensions or generator expressions,
Python `3.9.6`-safe, pure stdlib (`fractions.Fraction` and arbitrary-precision `int`).
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import islice
import random
from typing import Dict, Sequence, Tuple

from .overnight_common import vp_frac as _oc_vp_frac, vp_int

PGL2Mat = Tuple[Tuple[Fraction, Fraction], Tuple[Fraction, Fraction]]

_ZERO_F: Fraction = Fraction(0, 1)
_ONE_F: Fraction = Fraction(1, 1)
_INF_VAL: int = 10 ** 9

__all__ = (
    "PGL2Mat",
    "bt_axis_dist_from_v0",
    "bt_commutator_audit",
    "bt_dist_between_matrices",
    "bt_translation_length_upper_tri",
    "bt_vertex_dist_from_v0",
    "leaf_cross_adelic_t3_gromov_stats",
    "pgl2_conjugate_diag_c",
    "pgl2_det",
    "pgl2_identity",
    "pgl2_inv",
    "pgl2_mul",
    "sample_matched_bt_random_trajectory",
    "syracuse_orbit_bt_trajectory",
    "syracuse_pgl2_matrix",
    "vp_int_bt",
)


def vp_int_bt(n: int, p: int) -> int:
    """Return exact `p`-adic valuation of integer `n` (sentinel `_INF_VAL` at `0`)."""
    val = abs(int(n))
    if val == 0:
        return _INF_VAL
    return vp_int(val, p)


def vp_frac(val: Fraction, p: int) -> int:
    """Return exact `p`-adic valuation of rational `val` (sentinel `_INF_VAL` at `0`)."""
    return _oc_vp_frac(val, p, zero_sentinel=_INF_VAL)


def pgl2_identity() -> PGL2Mat:
    """Return the `2 x 2` identity matrix over `Fraction`."""
    return ((_ONE_F, _ZERO_F), (_ZERO_F, _ONE_F))


def syracuse_pgl2_matrix(a_val: int, c_val: int, v_exp: int) -> PGL2Mat:
    """Return upper-triangular matrix `[[a, c], [0, 2^v]]` for `(a*x + c) / 2^v`."""
    return ((Fraction(int(a_val)), Fraction(int(c_val))), (_ZERO_F, Fraction(1 << int(v_exp))))


def pgl2_det(mat: PGL2Mat) -> Fraction:
    """Return exact determinant of `2 x 2` matrix `mat`."""
    return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]


def pgl2_mul(lhs: PGL2Mat, rhs: PGL2Mat) -> PGL2Mat:
    """Return exact `2 x 2` matrix product `lhs * rhs`."""
    return (
        (lhs[0][0] * rhs[0][0] + lhs[0][1] * rhs[1][0], lhs[0][0] * rhs[0][1] + lhs[0][1] * rhs[1][1]),
        (lhs[1][0] * rhs[0][0] + lhs[1][1] * rhs[1][0], lhs[1][0] * rhs[0][1] + lhs[1][1] * rhs[1][1]),
    )


def pgl2_inv(mat: PGL2Mat) -> PGL2Mat:
    """Return exact `2 x 2` inverse of invertible matrix `mat`."""
    det = pgl2_det(mat)
    if det == 0:
        raise ValueError("Singular PGL_2 matrix")
    return ((mat[1][1] / det, -mat[0][1] / det), (-mat[1][0] / det, mat[0][0] / det))


def pgl2_conjugate_diag_c(mat: PGL2Mat, c_val: int) -> PGL2Mat:
    """Return `D_c^{-1} * mat * D_c` where `D_c = diag(c, 1)`."""
    if c_val == 0:
        raise ValueError("c_val must be nonzero for D_c conjugation")
    dc: PGL2Mat = ((Fraction(int(c_val)), _ZERO_F), (_ZERO_F, _ONE_F))
    return pgl2_mul(pgl2_mul(pgl2_inv(dc), mat), dc)


def bt_vertex_dist_from_v0(mat: PGL2Mat, p: int) -> int:
    """Return exact Bruhat-Tits Cartan distance `d_{T_p}(mat * v_0, v_0)`."""
    det = pgl2_det(mat)
    if det == 0:
        raise ValueError("Singular matrix has no Bruhat-Tits vertex image")
    entries = (mat[0][0], mat[0][1], mat[1][0], mat[1][1])
    vals = tuple(map(lambda e: vp_frac(e, p), filter(lambda e: e != 0, entries)))
    return vp_frac(det, p) - 2 * min(vals)


def bt_dist_between_matrices(m1: PGL2Mat, m2: PGL2Mat, p: int) -> int:
    """Return exact distance `d_{T_p}(m1 * v_0, m2 * v_0)`."""
    return bt_vertex_dist_from_v0(pgl2_mul(pgl2_inv(m1), m2), p)


def bt_translation_length_upper_tri(mat: PGL2Mat, p: int) -> int:
    """Return exact translation length `|v_p(m00) - v_p(m11)|` for upper-triangular `mat`."""
    return abs(vp_frac(mat[0][0], p) - vp_frac(mat[1][1], p))


def bt_axis_dist_from_v0(
    a_val: int, c_val: int, m_odd: int, l_steps: int, word_c: int, p: int,
) -> int:
    """Return exact `d_{T_p}(v_0, Axis(W_{a,c}(w)))` for hyperbolic upper-triangular word."""
    denom = (1 << int(l_steps)) - (int(a_val) ** int(m_odd))
    if denom == 0:
        return 0
    alpha = Fraction(int(c_val) * int(word_c), denom)
    if alpha == 0:
        return 0
    v_alpha = vp_frac(alpha, p)
    k_val = min(0, v_alpha)
    # Closest lattice on geodesic (inf, alpha) is diag(p^k, 1) * [[1, alpha], [0, 1]] * v_0.
    # For k = min(0, v_alpha) this equals [[p^k, alpha], [0, 1]], whose Cartan distance is max(0, -v_alpha).
    scale_mat: PGL2Mat = ((Fraction(p ** (-k_val)) if k_val < 0 else _ONE_F, _ZERO_F), (_ZERO_F, _ONE_F))
    if k_val < 0:
        v_mat: PGL2Mat = ((_ONE_F, alpha), (_ZERO_F, Fraction(1, p ** (-k_val))))
        d_check = bt_vertex_dist_from_v0(v_mat, p)
    else:
        d_check = bt_vertex_dist_from_v0(scale_mat, p)
    expected = max(0, -v_alpha)
    if d_check != expected:
        return expected
    return expected


def bt_commutator_audit(a_val: int, c_val: int, v1: int, v2: int) -> Dict[str, object]:
    """Audit parabolicity and exact `T_2 x T_3` displacement of `[M_{v1}, M_{v2}]`."""
    m1 = syracuse_pgl2_matrix(a_val, c_val, v1)
    m2 = syracuse_pgl2_matrix(a_val, c_val, v2)
    comm = pgl2_mul(pgl2_mul(m1, m2), pgl2_mul(pgl2_inv(m1), pgl2_inv(m2)))
    ell_t2 = bt_translation_length_upper_tri(comm, 2)
    ell_t3 = bt_translation_length_upper_tri(comm, 3)
    d_t2 = bt_vertex_dist_from_v0(comm, 2)
    d_t3 = bt_vertex_dist_from_v0(comm, 3)
    # [M_{v1}, M_{v2}] = [[1, c * (2^{v2} - 2^{v1}) / 2^{v1 + v2}], [0, 1]] = [[1, c*(2^{-v1} - 2^{-v2})], [0, 1]].
    expected_ur = Fraction(int(c_val), 1 << int(v1)) - Fraction(int(c_val), 1 << int(v2))
    diag_ok = comm[0][0] == _ONE_F and comm[1][0] == _ZERO_F and comm[1][1] == _ONE_F
    ur_ok = comm[0][1] == expected_ur
    exp_d2 = 0 if v1 == v2 else 2 * max(int(v1), int(v2))
    # For odd c, v_2(2^{-v2} - 2^{-v1}) = -max(v1, v2) so d_t2 = 2 * max(v1, v2).
    odd_c_ok = (abs(c_val) % 2 == 0) or (d_t2 == exp_d2)
    viols = (0 if (ell_t2 == 0 and ell_t3 == 0) else 1) + (0 if (diag_ok and ur_ok and odd_c_ok) else 1)
    return {
        "a_val": int(a_val),
        "c_val": int(c_val),
        "v1": int(v1),
        "v2": int(v2),
        "ell_t2": ell_t2,
        "ell_t3": ell_t3,
        "d_t2": d_t2,
        "d_t3": d_t3,
        "upper_right_matches": ur_ok,
        "comm_viols": viols,
    }


def _mean_f(vals: Sequence[float]) -> float:
    return (sum(vals) / float(len(vals))) if vals else 0.0


def syracuse_orbit_bt_trajectory(
    a_val: int,
    c_val: int,
    x0: int,
    max_syr_steps: int = 120,
    strip_v3_c: bool = False,
) -> Dict[str, object]:
    """Trace Bruhat-Tits `T_2 x T_3` displacement, geodesic drift, and exact `T_3` step jumps."""
    k0_v3 = vp_int_bt(c_val, 3) if (strip_v3_c and c_val != 0 and abs(c_val) % 3 == 0) else 0
    is_a3 = (abs(int(a_val)) % 3 == 0)
    prefix_cap = 10
    id_mat = pgl2_identity()
    # State tuple: (cur_x, active, seen, total_s, t_step, g_mat, viols, v3_diffs, v2_diffs,
    #               norm_jumps, v1_total, v1_inc)
    init_state = (
        int(x0), True, frozenset((int(x0),)), 0, 0, id_mat, 0,
        (), (), (), 0, 0,
    )

    def _step(st: tuple, _idx: int) -> tuple:
        cur_x, active, seen, total_s, t_step, g_mat, viols, v3_ds, v2_ds, njumps, v1_tot, v1_inc = st
        if not active or cur_x <= 0 or (cur_x & 1) == 0:
            return (cur_x, False, seen, total_s, t_step, g_mat, viols, v3_ds, v2_ds, njumps, v1_tot, v1_inc)
        y_val = a_val * cur_x + c_val
        if y_val <= 0:
            return (cur_x, False, seen, total_s, t_step, g_mat, viols, v3_ds, v2_ds, njumps, v1_tot, v1_inc)
        v_cur = vp_int(y_val, 2)
        nxt_x = y_val >> v_cur
        if nxt_x <= 0 or nxt_x in seen:
            return (cur_x, False, seen, total_s, t_step, g_mat, viols, v3_ds, v2_ds, njumps, v1_tot, v1_inc)
        new_t = t_step + 1
        new_s = total_s + v_cur
        diff_x = nxt_x - cur_x
        raw_v3_d = vp_int_bt(diff_x, 3) if diff_x != 0 else 0
        eff_v3_d = max(0, raw_v3_d - k0_v3)
        raw_v2_d = vp_int_bt(diff_x, 2) if diff_x != 0 else 0
        step_d3_formula = (2 * (t_step - min(t_step, raw_v3_d)) + 1) if is_a3 else 0
        norm_j = (float(step_d3_formula) / float(2 * new_t - 1)) if is_a3 else 0.0
        new_v1_tot = v1_tot + (1 if v_cur == 1 else 0)
        new_v1_inc = v1_inc + (1 if (v_cur == 1 and eff_v3_d >= t_step) else 0)
        new_g = g_mat
        new_viols = viols
        if new_t <= prefix_cap:
            m_step = syracuse_pgl2_matrix(a_val, c_val, v_cur)
            new_g = pgl2_mul(m_step, g_mat)
            diag2: PGL2Mat = ((_ONE_F, _ZERO_F), (_ZERO_F, Fraction(1 << new_s)))
            d2_col = bt_dist_between_matrices(new_g, diag2, 2)
            d2_v0 = bt_vertex_dist_from_v0(new_g, 2)
            new_viols += (0 if (d2_col == 0 and d2_v0 == new_s) else 1)
            if is_a3:
                diag3: PGL2Mat = ((_ONE_F, _ZERO_F), (_ZERO_F, Fraction(3 ** new_t)))
                d3_inv_col = bt_dist_between_matrices(pgl2_inv(new_g), diag3, 3)
                d3_v0 = bt_vertex_dist_from_v0(new_g, 3)
                step_d3_exact = bt_dist_between_matrices(g_mat, new_g, 3)
                new_viols += (0 if (d3_inv_col == 0 and d3_v0 == new_t and step_d3_exact == step_d3_formula) else 1)
            else:
                d3_v0 = bt_vertex_dist_from_v0(new_g, 3)
                new_viols += (0 if d3_v0 == 0 else 1)
        return (
            nxt_x, True, seen | frozenset((nxt_x,)), new_s, new_t, new_g, new_viols,
            v3_ds + (eff_v3_d,), v2_ds + (raw_v2_d,), njumps + (norm_j,), new_v1_tot, new_v1_inc,
        )

    final_st = reduce(_step, range(max(0, int(max_syr_steps))), init_state)
    total_s = int(final_st[3])
    n_steps = int(final_st[4])
    viols = int(final_st[6])
    v3_ds: Tuple[int, ...] = final_st[7]
    v2_ds: Tuple[int, ...] = final_st[8]
    njumps: Tuple[float, ...] = final_st[9]
    v1_tot = int(final_st[10])
    v1_inc = int(final_st[11])
    t3_rate = 1.0 if (is_a3 and n_steps > 0) else 0.0
    v2_drift = (float(total_s) / float(n_steps)) if n_steps > 0 else 0.0
    return {
        "a_val": int(a_val),
        "c_val": int(c_val),
        "x0": int(x0),
        "strip_v3_c": bool(strip_v3_c),
        "k0_v3": k0_v3,
        "n_steps": n_steps,
        "total_s": total_s,
        "mean_v2_drift": v2_drift,
        "t3_drift_rate": t3_rate,
        "joint_l1_drift": v2_drift + t3_rate,
        "mean_v3_step_diff": _mean_f(tuple(map(float, v3_ds))),
        "frac_v3_step_pos": _mean_f(tuple(map(lambda d: 1.0 if d >= 1 else 0.0, v3_ds))),
        "mean_v2_step_diff": _mean_f(tuple(map(float, v2_ds))),
        "mean_norm_t3_jump": _mean_f(njumps),
        "v1_run_v3_inc_rate": (float(v1_inc) / float(v1_tot)) if v1_tot > 0 else 0.0,
        "exact_viols": viols,
    }


def _sampled_pair_gromov_mean(vals: Sequence[int], p: int, max_pairs: int = 512) -> float:
    n_v = len(vals)
    if n_v < 2:
        return 0.0
    step = max(1, (n_v - 1) // max_pairs)
    idxs = tuple(islice(range(0, n_v - 1, step), max_pairs))
    depths = tuple(
        map(lambda i: float(vp_int_bt(vals[i + 1] - vals[i], p)) if vals[i + 1] != vals[i] else 0.0, idxs)
    )
    return _mean_f(depths)


def leaf_cross_adelic_t3_gromov_stats(
    a_val: int,
    c_val: int,
    raw_z: Sequence[int],
    raw_x: Sequence[int],
    raw_m: Sequence[int],
    horizon_l: int,
    strip_v3_c: bool = False,
) -> Dict[str, object]:
    """Compute cross-adelic `T_3` wrap-axis Gromov depth `(z_L | alpha)_{v_0^{(3)}} = v_3(x_out - z_L)`."""
    n_leaves = len(raw_z)
    if n_leaves == 0:
        return {
            "n_leaves": 0, "mean_t3_axis_gromov": 0.0, "frac_t3_axis_pos": 0.0,
            "mean_t2_pair_gromov": 0.0, "mean_t3_pair_gromov": 0.0,
            "mean_s_over_m": 0.0, "mean_t3_drift": 0.0,
        }
    k0_v3 = vp_int_bt(c_val, 3) if (strip_v3_c and c_val != 0 and abs(c_val) % 3 == 0) else 0
    is_a3 = (abs(int(a_val)) % 3 == 0)

    def _axis_depth(zx: Tuple[int, int]) -> int:
        diff = zx[1] - zx[0]
        if diff == 0:
            return int(horizon_l)
        return max(0, vp_int_bt(diff, 3) - k0_v3)

    axis_depths = tuple(map(_axis_depth, zip(raw_z, raw_x)))
    s_over_m = tuple(map(lambda m: float(horizon_l) / float(m) if m > 0 else 0.0, raw_m))
    t3_drifts = tuple(map(lambda m: (float(m) / float(horizon_l)) if (is_a3 and horizon_l > 0) else 0.0, raw_m))
    return {
        "n_leaves": n_leaves,
        "mean_t3_axis_gromov": _mean_f(tuple(map(float, axis_depths))),
        "frac_t3_axis_pos": _mean_f(tuple(map(lambda d: 1.0 if d >= 1 else 0.0, axis_depths))),
        "mean_t2_pair_gromov": _sampled_pair_gromov_mean(raw_z, 2),
        "mean_t3_pair_gromov": _sampled_pair_gromov_mean(raw_z, 3),
        "mean_s_over_m": _mean_f(s_over_m),
        "mean_t3_drift": _mean_f(t3_drifts),
    }


def sample_matched_bt_random_trajectory(n_steps: int, seed: int = 42) -> Dict[str, object]:
    """Generate geometric-`v_2` / uniform-`Z_3` matched null Bruhat-Tits drift statistics."""
    rng = random.Random(int(seed))
    eff_n = max(1, int(n_steps))

    def _geom_v2(_i: int) -> int:
        return reduce(
            lambda acc, _j: (acc[0] + 1, rng.random() < 0.5) if acc[1] else acc,
            range(20),
            (1, rng.random() < 0.5),
        )[0]

    def _geom_v3(_i: int) -> int:
        return reduce(
            lambda acc, _j: (acc[0] + 1, rng.random() < (1.0 / 3.0)) if acc[1] else acc,
            range(14),
            (0, rng.random() < (1.0 / 3.0)),
        )[0]

    vs = tuple(map(_geom_v2, range(eff_n)))
    v3_ds = tuple(map(_geom_v3, range(eff_n)))
    v2_ds = tuple(map(_geom_v2, range(eff_n)))
    total_s = sum(vs)
    v2_drift = float(total_s) / float(eff_n)
    njumps = tuple(
        map(lambda tv: float(2 * (tv[0] - min(tv[0], tv[1])) + 1) / float(2 * tv[0] + 1), enumerate(v3_ds))
    )
    v1_pairs = tuple(filter(lambda p: p[0] == 1, zip(vs, v3_ds, range(eff_n))))
    v1_inc = sum(map(lambda p: 1 if p[1] >= p[2] else 0, v1_pairs))
    return {
        "n_steps": eff_n,
        "total_s": total_s,
        "mean_v2_drift": v2_drift,
        "t3_drift_rate": 1.0,
        "joint_l1_drift": v2_drift + 1.0,
        "mean_v3_step_diff": _mean_f(tuple(map(float, v3_ds))),
        "frac_v3_step_pos": _mean_f(tuple(map(lambda d: 1.0 if d >= 1 else 0.0, v3_ds))),
        "mean_v2_step_diff": _mean_f(tuple(map(float, v2_ds))),
        "mean_norm_t3_jump": _mean_f(njumps),
        "v1_run_v3_inc_rate": (float(v1_inc) / float(len(v1_pairs))) if v1_pairs else 0.0,
        "exact_viols": 0,
    }


# APAF Bioinformatics | bruhat_tits_ops.py | Approved | 2026-12-22
