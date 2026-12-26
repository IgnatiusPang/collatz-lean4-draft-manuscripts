"""Pure-stdlib zero-loop helper primitives for `disjoint_macro_chain_ops`.

Provides exact `Fraction` resolvent/Sherman-Morrison matrix checks, sparse float
nonlinear min-envelope solvers (`DE-0339`), ascending `a = 1` chain partitioning,
and small `1`-circuit Diophantine search for Lean `#629`.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import product
from typing import Dict, FrozenSet, List, Sequence, Tuple


def _coprime_states(prime_p: int, level_r: int) -> Tuple[int, ...]:
    mod_q = prime_p ** level_r
    return tuple(filter(lambda u: u % prime_p != 0, range(1, mod_q)))


def _build_exact_a_and_k_matrices(
    prime_p: int,
    level_r: int,
    c_offset: int,
    u_param: Fraction,
    q_param: Fraction,
) -> Tuple[
    Tuple[int, ...],
    Tuple[Tuple[Fraction, ...], ...],
    Tuple[Tuple[Fraction, ...], ...],
]:
    """Build exact `Fraction` matrices for `A_{p,r}` (`a = 1`) and full `K_{p,r}`."""
    states = _coprime_states(prime_p, level_r)
    mod_q = prime_p ** level_r
    period = (prime_p - 1) * mod_q
    geom_denom = Fraction(1) - (q_param ** period)
    idx_map = dict(zip(states, range(len(states))))
    n_st = len(states)
    p_inv = Fraction(1, prime_p)
    p_frac = Fraction(prime_p)

    def _row_pair(y_res: int) -> Tuple[Tuple[Fraction, ...], Tuple[Fraction, ...]]:
        a_row = [Fraction(0)] * n_st
        k_row = [Fraction(0)] * n_st

        def _add_lift(lift_j: int) -> None:
            y_hi = y_res + lift_j * mod_q

            def _add_exp(a_exp: int) -> None:
                num = ((1 << a_exp) * y_hi) - c_offset
                if num % prime_p == 0:
                    x_res = (num // prime_p) % mod_q
                    if x_res % prime_p != 0:
                        col = idx_map[x_res]
                        w_step = p_inv * (p_frac * u_param * (q_param ** a_exp))
                        k_row[col] = k_row[col] + (w_step / geom_denom)
                        if a_exp == 1:
                            a_row[col] = a_row[col] + w_step

            _ = tuple(map(_add_exp, range(1, period + 1)))

        _ = tuple(map(_add_lift, range(prime_p)))
        return (tuple(a_row), tuple(k_row))

    rows = tuple(map(_row_pair, states))
    return (states, tuple(map(lambda r: r[0], rows)), tuple(map(lambda r: r[1], rows)))


def _mat_identity_frac(dim: int) -> Tuple[Tuple[Fraction, ...], ...]:
    return tuple(
        map(
            lambda i: tuple(map(lambda j: Fraction(1) if i == j else Fraction(0), range(dim))),
            range(dim),
        )
    )


def _mat_add_frac(
    mat_a: Tuple[Tuple[Fraction, ...], ...],
    mat_b: Tuple[Tuple[Fraction, ...], ...],
    scale_b: Fraction = Fraction(1),
) -> Tuple[Tuple[Fraction, ...], ...]:
    return tuple(
        map(
            lambda row_ab: tuple(
                map(lambda xy: xy[0] + scale_b * xy[1], zip(row_ab[0], row_ab[1]))
            ),
            zip(mat_a, mat_b),
        )
    )


def _mat_scale_frac(
    mat_a: Tuple[Tuple[Fraction, ...], ...],
    factor: Fraction,
) -> Tuple[Tuple[Fraction, ...], ...]:
    return tuple(map(lambda row: tuple(map(lambda v: factor * v, row)), mat_a))


def _mat_mul_frac(
    mat_a: Tuple[Tuple[Fraction, ...], ...],
    mat_b: Tuple[Tuple[Fraction, ...], ...],
) -> Tuple[Tuple[Fraction, ...], ...]:
    cols_b = tuple(zip(*mat_b))

    def _dot(row: Tuple[Fraction, ...], col: Tuple[Fraction, ...]) -> Fraction:
        return sum(map(lambda xy: xy[0] * xy[1], zip(row, col)), Fraction(0))

    return tuple(map(lambda row: tuple(map(lambda col: _dot(row, col), cols_b)), mat_a))


def _mat_vec_frac(
    mat_a: Tuple[Tuple[Fraction, ...], ...],
    vec: Tuple[Fraction, ...],
) -> Tuple[Fraction, ...]:
    return tuple(
        map(lambda row: sum(map(lambda xy: xy[0] * xy[1], zip(row, vec)), Fraction(0)), mat_a)
    )


def _mat_pow_frac(
    mat_a: Tuple[Tuple[Fraction, ...], ...],
    exp: int,
) -> Tuple[Tuple[Fraction, ...], ...]:
    dim = len(mat_a)
    return reduce(lambda acc, _i: _mat_mul_frac(acc, mat_a), range(exp), _mat_identity_frac(dim))


def _is_rank_one_constant_rows(mat: Tuple[Tuple[Fraction, ...], ...]) -> bool:
    return all(map(lambda row: all(map(lambda val: val == row[0], row)), mat))


def _resolvent_poly_frac(
    mat_a: Tuple[Tuple[Fraction, ...], ...],
    level_r: int,
    alpha: Fraction,
) -> Tuple[Tuple[Fraction, ...], ...]:
    dim = len(mat_a)
    init = (_mat_identity_frac(dim), _mat_identity_frac(dim))

    def _step(
        acc: Tuple[Tuple[Tuple[Fraction, ...], ...], Tuple[Tuple[Fraction, ...], ...]],
        k_idx: int,
    ) -> Tuple[Tuple[Tuple[Fraction, ...], ...], Tuple[Tuple[Fraction, ...], ...]]:
        total, cur_pow = acc
        nxt_pow = _mat_mul_frac(cur_pow, mat_a)
        if k_idx < level_r - 1:
            return (_mat_add_frac(total, nxt_pow), nxt_pow)
        return (_mat_add_frac(total, nxt_pow, Fraction(1) / (Fraction(1) - alpha)), nxt_pow)

    return reduce(_step, range(level_r), init)[0]


def audit_single_exact_case(
    spec: Tuple[int, int, int, Fraction, Fraction],
) -> Dict[str, object]:
    """Certify one exact `Fraction` resolvent polynomial and Sherman-Morrison case."""
    prime_p, level_r, c_offset, u_param, q_param = spec
    states, mat_a, mat_k = _build_exact_a_and_k_matrices(
        prime_p, level_r, c_offset, u_param, q_param
    )
    dim = len(states)
    alpha = u_param * q_param
    lam = u_param * q_param / (Fraction(1) - q_param)
    mu_sherman = (lam - alpha) / (Fraction(1) - alpha)
    mu_closed = u_param * q_param * q_param / ((Fraction(1) - alpha) * (Fraction(1) - q_param))

    pow_r = _mat_pow_frac(mat_a, level_r)
    pow_r1 = _mat_mul_frac(pow_r, mat_a)
    minpoly_ok = pow_r1 == _mat_scale_frac(pow_r, alpha)

    mat_r = _resolvent_poly_frac(mat_a, level_r, alpha)
    ident = _mat_identity_frac(dim)
    i_minus_a = _mat_add_frac(ident, mat_a, Fraction(-1))
    left_inv_ok = _mat_mul_frac(mat_r, i_minus_a) == ident
    right_inv_ok = _mat_mul_frac(i_minus_a, mat_r) == ident

    mat_m = _mat_mul_frac(mat_r, _mat_add_frac(mat_k, mat_a, Fraction(-1)))
    m_pow_r = _mat_pow_frac(mat_m, level_r)
    mr_rank1_ok = _is_rank_one_constant_rows(m_pow_r)
    eig_emp = sum(map(lambda row: sum(row, Fraction(0)), m_pow_r), Fraction(0)) / Fraction(dim)
    eig_ok = (mu_sherman == mu_closed) and (eig_emp == (mu_closed ** level_r))

    ones = tuple(map(lambda _i: Fraction(1), range(dim)))
    h_k = _mat_vec_frac(_mat_pow_frac(mat_k, level_r), ones)
    h_k_norm = tuple(map(lambda v: v / (lam ** level_r), h_k))
    m_hk = _mat_vec_frac(mat_m, h_k_norm)
    fixes_h_at_eig_one_ok = (lam != Fraction(1)) or all(
        map(lambda xy: xy[0] == xy[1], zip(m_hk, h_k_norm))
    )
    return {
        "p": prime_p,
        "r": level_r,
        "c": c_offset,
        "u_p_s_minus_1": str(u_param),
        "q_2_minus_s": str(q_param),
        "alpha": str(alpha),
        "lambda": str(lam),
        "mu_closed": str(mu_closed),
        "minpoly_ok": minpoly_ok,
        "resolvent_two_sided_ok": left_inv_ok and right_inv_ok,
        "mr_rank1_ok": mr_rank1_ok,
        "eig_ok": eig_ok,
        "fixes_h_ok": fixes_h_at_eig_one_ok,
    }


def _build_float_a_and_k(
    prime_p: int,
    level_r: int,
    s_exp: float,
    t_cap: int = 64,
) -> Tuple[
    Tuple[int, ...],
    List[Tuple[Tuple[int, float], ...]],
    List[Tuple[Tuple[int, float], ...]],
]:
    states = _coprime_states(prime_p, level_r)
    mod_q = prime_p ** level_r
    period = (prime_p - 1) * mod_q
    t_lim = min(period, t_cap)
    scale = (1.0 / (1.0 - (2.0 ** (-s_exp * float(period))))) if period <= t_cap else 1.0
    idx_map = dict(zip(states, range(len(states))))
    p_pow = float(prime_p) ** (s_exp - 1.0)
    a_rows: List[Tuple[Tuple[int, float], ...]] = []
    k_rows: List[Tuple[Tuple[int, float], ...]] = []

    def _accumulate_row(y_res: int) -> None:
        a_acc: Dict[int, float] = {}
        k_acc: Dict[int, float] = {}

        def _add_lift(lift_j: int) -> None:
            y_hi = y_res + lift_j * mod_q

            def _add_exp(a_exp: int) -> None:
                num = ((1 << a_exp) * y_hi) - 1
                if num % prime_p == 0:
                    x_res = (num // prime_p) % mod_q
                    if x_res % prime_p != 0:
                        col = idx_map[x_res]
                        w_step = p_pow * (2.0 ** (-s_exp * float(a_exp)))
                        k_acc[col] = k_acc.get(col, 0.0) + (w_step * scale)
                        if a_exp == 1:
                            a_acc[col] = a_acc.get(col, 0.0) + w_step

            _ = tuple(map(_add_exp, range(1, t_lim + 1)))

        _ = tuple(map(_add_lift, range(prime_p)))
        a_rows.append(tuple(a_acc.items()))
        k_rows.append(tuple(k_acc.items()))

    _ = tuple(map(_accumulate_row, states))
    return (states, a_rows, k_rows)


def _sp_matvec(
    rows: Sequence[Tuple[Tuple[int, float], ...]],
    vec: Sequence[float],
) -> Tuple[float, ...]:
    return tuple(map(lambda row: sum(map(lambda ew: ew[1] * vec[ew[0]], row)), rows))


def _resolvent_matvec_sparse(
    a_rows: Sequence[Tuple[Tuple[int, float], ...]],
    level_r: int,
    alpha: float,
    vec: Sequence[float],
) -> Tuple[float, ...]:
    init = (tuple(vec), tuple(vec))

    def _step(
        acc: Tuple[Tuple[float, ...], Tuple[float, ...]],
        k_idx: int,
    ) -> Tuple[Tuple[float, ...], Tuple[float, ...]]:
        total, cur = acc
        nxt = _sp_matvec(a_rows, cur)
        weight = (1.0 / (1.0 - alpha)) if k_idx == level_r - 1 else 1.0
        new_total = tuple(map(lambda tc: tc[0] + weight * tc[1], zip(total, nxt)))
        return (new_total, nxt)

    return reduce(_step, range(level_r), init)[0]


def audit_single_float_case(spec: Tuple[int, int, float]) -> Dict[str, object]:
    """Verify sparse float macro-step eigenvalue and `s = 1` eigenvector ratio."""
    prime_p, level_r, s_exp = spec
    states, a_rows, k_rows = _build_float_a_and_k(prime_p, level_r, s_exp)
    n_st = len(states)
    alpha = (float(prime_p) ** (s_exp - 1.0)) * (2.0 ** (-s_exp))
    lam_k = (float(prime_p) ** (s_exp - 1.0)) / ((2.0 ** s_exp) - 1.0)
    mu_closed = (lam_k - alpha) / (1.0 - alpha)

    def _apply_m(vec: Tuple[float, ...]) -> Tuple[float, ...]:
        kv = _sp_matvec(k_rows, vec)
        av = _sp_matvec(a_rows, vec)
        diff = tuple(map(lambda ka: ka[0] - ka[1], zip(kv, av)))
        return _resolvent_matvec_sparse(a_rows, level_r, alpha, diff)

    def _power_step(
        state: Tuple[Tuple[float, ...], float],
        _idx: int,
    ) -> Tuple[Tuple[float, ...], float]:
        vec, _prev = state
        nxt = _apply_m(vec)
        mean_val = sum(nxt) / float(n_st)
        normed = tuple(map(lambda v: v / mean_val, nxt))
        return (normed, mean_val)

    v_stat, lam_emp = reduce(
        _power_step,
        range(60),
        (tuple(map(lambda _i: 1.0, range(n_st))), 1.0),
    )
    kv_stat = _sp_matvec(k_rows, v_stat)
    k_ratio_errs = tuple(map(lambda kv: abs(kv[0] - (lam_k * kv[1])), zip(kv_stat, v_stat)))
    return {
        "p": prime_p,
        "r": level_r,
        "s": s_exp,
        "lam_K": round(lam_k, 8),
        "alpha": round(alpha, 8),
        "mu_closed": round(mu_closed, 8),
        "mu_emp": round(lam_emp, 8),
        "mu_abs_err": float(abs(lam_emp - mu_closed)),
        "stat_vec_k_max_err": float(max(k_ratio_errs)),
        "v_min": round(min(v_stat), 6),
        "v_max": round(max(v_stat), 6),
    }


def _build_drop_and_a_mod3(
    m_depth: int,
    t_cap: int = 48,
) -> Tuple[
    Tuple[int, ...],
    List[Tuple[Tuple[int, float], ...]],
    Dict[int, Tuple[Tuple[Tuple[int, float], ...], ...]],
    Dict[int, Tuple[Tuple[Tuple[int, float], ...], ...]],
]:
    states = _coprime_states(3, m_depth)
    mod_q = 3 ** m_depth
    mod_hi = 3 ** (m_depth + 1)
    period = 2 * mod_q
    t_lim = min(period, t_cap)
    scale = (1.0 / (1.0 - (0.5 ** period))) if period <= t_cap else 1.0
    idx_map = dict(zip(states, range(len(states))))
    a_rows: List[Tuple[Tuple[int, float], ...]] = []
    dr_map: Dict[int, Tuple[Tuple[Tuple[int, float], ...], ...]] = {}
    full_map: Dict[int, Tuple[Tuple[Tuple[int, float], ...], ...]] = {}

    def _build_for_u(u_res: int) -> None:
        a_acc: Dict[int, float] = {}

        def _one_lift(
            lift_j: int,
        ) -> Tuple[Tuple[Tuple[int, float], ...], Tuple[Tuple[int, float], ...]]:
            d_acc: Dict[int, float] = {}
            f_acc: Dict[int, float] = {}

            def _orbit_step(state: Tuple[int, int], t_idx: int) -> Tuple[int, int]:
                cur, _dummy = state
                if cur % 3 == 2:
                    x_res = ((2 * cur - 1) // 3) % mod_q
                    if x_res % 3 != 0:
                        col = idx_map[x_res]
                        wt = scale * 3.0 / (2.0 ** (t_idx + 1))
                        f_acc[col] = f_acc.get(col, 0.0) + wt
                        if t_idx == 0:
                            a_acc[col] = a_acc.get(col, 0.0) + (wt / 3.0)
                        else:
                            d_acc[col] = d_acc.get(col, 0.0) + wt
                return ((2 * cur) % mod_hi, t_idx)

            _ = reduce(_orbit_step, range(t_lim), ((u_res + lift_j * mod_q) % mod_hi, 0))
            return (tuple(d_acc.items()), tuple(f_acc.items()))

        lifts = tuple(map(_one_lift, range(3)))
        a_rows.append(tuple(a_acc.items()))
        dr_map[u_res] = tuple(map(lambda pair: pair[0], lifts))
        full_map[u_res] = tuple(map(lambda pair: pair[1], lifts))

    _ = tuple(map(_build_for_u, states))
    return (states, a_rows, dr_map, full_map)


def solve_nonlinear_min_envelope_m(m_depth: int, iters: int = 300) -> Dict[str, object]:
    """Compare nonlinear `T_{min, macro}^(m)` against `T_min^(m)` at depth `m_depth`."""
    states, a_rows, dr_map, full_map = _build_drop_and_a_mod3(m_depth)
    n_st = len(states)
    init_v = tuple(map(lambda _i: 1.0, range(n_st)))

    def _std_step(
        state: Tuple[Tuple[float, ...], float],
        _idx: int,
    ) -> Tuple[Tuple[float, ...], float]:
        vec, _prev = state
        nxt = tuple(
            map(
                lambda u: min(
                    map(lambda lift: sum(map(lambda cw: cw[1] * vec[cw[0]], lift)), full_map[u])
                ),
                states,
            )
        )
        mean_val = sum(nxt) / float(n_st)
        return (tuple(map(lambda v: v / mean_val, nxt)), mean_val)

    def _macro_step_r_min(
        state: Tuple[Tuple[float, ...], float],
        _idx: int,
    ) -> Tuple[Tuple[float, ...], float]:
        vec, _prev = state
        w_vec = tuple(
            map(
                lambda u: min(
                    map(lambda lift: sum(map(lambda cw: cw[1] * vec[cw[0]], lift)), dr_map[u])
                ),
                states,
            )
        )
        nxt = _resolvent_matvec_sparse(a_rows, m_depth, 0.5, w_vec)
        mean_val = sum(nxt) / float(n_st)
        return (tuple(map(lambda v: v / mean_val, nxt)), mean_val)

    def _macro_step_min_r(
        state: Tuple[Tuple[float, ...], float],
        _idx: int,
    ) -> Tuple[Tuple[float, ...], float]:
        vec, _prev = state
        rv = _resolvent_matvec_sparse(a_rows, m_depth, 0.5, vec)
        nxt = tuple(
            map(
                lambda u: min(
                    map(lambda lift: sum(map(lambda cw: cw[1] * rv[cw[0]], lift)), dr_map[u])
                ),
                states,
            )
        )
        mean_val = sum(nxt) / float(n_st)
        return (tuple(map(lambda v: v / mean_val, nxt)), mean_val)

    _, rho_std = reduce(_std_step, range(iters), (init_v, 1.0))
    _, rho_macro_r_min = reduce(_macro_step_r_min, range(iters), (init_v, 1.0))
    _, rho_macro_min_r = reduce(_macro_step_min_r, range(iters), (init_v, 1.0))
    gap_std = 1.0 - rho_std
    gap_macro = 1.0 - rho_macro_r_min
    return {
        "m_depth": m_depth,
        "mod_3m": 3 ** m_depth,
        "n_states": n_st,
        "rho_std": round(rho_std, 6),
        "rho_macro_r_min": round(rho_macro_r_min, 6),
        "rho_macro_min_r": round(rho_macro_min_r, 6),
        "gap_std": round(gap_std, 6),
        "gap_macro": round(gap_macro, 6),
        "gap_amp_ratio": round(gap_macro / gap_std, 4) if gap_std > 0.0 else 0.0,
        "macro_strictly_worse": bool(rho_macro_r_min < rho_std),
    }


def partition_ascending_chains(a_mult: int, c_offset: int, bits_b: int) -> Dict[str, object]:
    """Partition odd integers in `[1, 2^B)` into maximal ascending `a = 1` chains."""
    upper = 1 << bits_b
    odds = tuple(range(1, upper, 2))

    def _is_chain_start(x_val: int) -> bool:
        num = (2 * x_val) - c_offset
        if num <= 0 or num % a_mult != 0:
            return True
        prev = num // a_mult
        return prev <= 0 or (prev & 1) == 0

    def _walk_chain(x_start: int) -> Tuple[int, int, int, bool]:
        def _step(
            state: Tuple[int, int, FrozenSet[int], bool],
            _idx: int,
        ) -> Tuple[int, int, FrozenSet[int], bool]:
            cur, length, seen, done = state
            if done:
                return state
            num = (a_mult * cur) + c_offset
            if num <= 0 or (num & 3) != 2:
                return (cur, length, seen, True)
            nxt = num >> 1
            if nxt >= upper or nxt in seen:
                return (cur, length, seen, True)
            return (nxt, length + 1, seen | frozenset((nxt,)), False)

        x_last, length, _seen, _done = reduce(
            _step,
            range(bits_b + 8),
            (x_start, 0, frozenset((x_start,)), False),
        )
        lock_ok = ((1 << length) * ((a_mult - 2) * x_last + c_offset)) == (
            (a_mult ** length) * ((a_mult - 2) * x_start + c_offset)
        )
        return (x_start, length, x_last, lock_ok)

    starts = tuple(filter(_is_chain_start, odds))
    chains = tuple(map(_walk_chain, starts))
    covered = sum(map(lambda ch: ch[1] + 1, chains))
    dead_cnt = sum(map(lambda ch: 1 if (ch[0] % a_mult) == 0 else 0, chains))
    n_chains = len(chains)
    max_len = max(map(lambda ch: ch[1], chains)) if n_chains > 0 else 0
    err_cnt = sum(map(lambda ch: 0 if ch[3] else 1, chains))
    return {
        "map": f"{a_mult}x{c_offset:+d}",
        "bits_b": bits_b,
        "odd_count": len(odds),
        "n_chains": n_chains,
        "covered_nodes": covered,
        "mean_nodes_per_chain": round(float(covered) / float(max(1, n_chains)), 4),
        "max_L": max_len,
        "dead_start_frac": round(float(dead_cnt) / float(max(1, n_chains)), 4),
        "live_start_frac": round(float(n_chains - dead_cnt) / float(max(1, n_chains)), 4),
        "endpoint_id_errors": err_cnt,
    }


def find_small_one_circuits(
    c_offset: int,
    max_l: int = 4,
    max_a: int = 5,
) -> Tuple[Dict[str, int], ...]:
    """Find small positive integer solutions to `q (2^(L+a) - 3^(L+1)) = c (2^(a-1) - 1)`."""
    pairs = tuple(product(range(max_l + 1), range(2, max_a + 1)))

    def _check(la: Tuple[int, int]) -> Tuple[Dict[str, int], ...]:
        len_l, exp_a = la
        lhs_coeff = (1 << (len_l + exp_a)) - (3 ** (len_l + 1))
        rhs = c_offset * ((1 << (exp_a - 1)) - 1)
        if lhs_coeff == 0 or rhs % lhs_coeff != 0:
            return ()
        q_val = rhs // lhs_coeff
        if q_val <= 0 or (q_val & 1) == 0:
            return ()
        x_first = ((1 << (len_l + 1)) * q_val) - c_offset
        x_last = (2 * (3 ** len_l) * q_val) - c_offset
        if x_first <= 0 or x_last <= 0:
            return ()
        return (
            {
                "c": c_offset,
                "L": len_l,
                "a": exp_a,
                "q": q_val,
                "x_first": x_first,
                "x_last": x_last,
                "coprime_3": 1 if (q_val % 3) != 0 else 0,
            },
        )

    return reduce(lambda acc, item: acc + item, map(_check, pairs), ())


__all__ = (
    "audit_single_exact_case",
    "audit_single_float_case",
    "find_small_one_circuits",
    "partition_ascending_chains",
    "solve_nonlinear_min_envelope_m",
)

# APAF Bioinformatics | disjoint_macro_chain_helpers.py | Approved | 2026-12-26
