"""Pure-stdlib zero-loop oracle for Lean `#630` (`SyracuseStepAlgebraAndAltCentreChainCore`).

Extends `collatz-disjoint-set-lab` with three audits:
1. Non-commutative Syracuse step algebra over `(Z / p^r Z)^*` (`Fraction` matrices):
   inhomogeneous `r`-fold rank-`<= 1` collapse, right-scalar absorption, `(r + 1)`-nilpotent
   zero-mean ideal, and arbitrary-threshold `0^A`-free resolvent `R^{(A)} = (I - K^{(A)})^{-1}`
   with Sherman-Morrison macro eigenvalue and `s = 1` stationary-weight invariance.
2. Nonlinear min-over-lifts `0^A`-free macro Perron rates (`A = 1, 2, 3`) versus `T_min^(m)`
   (`m = 2..4`), testing universal pointwise sub-eigenvector starvation amplification.
3. Constant-valuation `v in {1, 2, 3}` chain endpoint lock, `00`-free alternating-centre
   `+-c` block-pair identities, and multi-pair `00`-free trajectory centre-shift dispersion
   across `3x + 1`, `{1, 5, 17}`-excised `3x - 1`, and `{1, 5, 19, 23}`-excised `3x + 5`.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import product
from typing import Dict, List, Sequence, Tuple

from .domain_base import BaseDomainAnalyzer


def coprime_states(prime_p: int, level_r: int) -> Tuple[int, ...]:
    mod_q = prime_p ** level_r
    return tuple(filter(lambda u: u % prime_p != 0, range(1, mod_q)))


def mat_identity_frac(dim: int) -> Tuple[Tuple[Fraction, ...], ...]:
    return tuple(
        map(
            lambda i: tuple(map(lambda j: Fraction(1) if i == j else Fraction(0), range(dim))),
            range(dim),
        )
    )


def mat_add_frac(
    mat_a: Tuple[Tuple[Fraction, ...], ...],
    mat_b: Tuple[Tuple[Fraction, ...], ...],
    scale_b: Fraction = Fraction(1),
) -> Tuple[Tuple[Fraction, ...], ...]:
    return tuple(
        map(
            lambda rab: tuple(map(lambda xy: xy[0] + scale_b * xy[1], zip(rab[0], rab[1]))),
            zip(mat_a, mat_b),
        )
    )


def mat_scale_frac(
    mat_a: Tuple[Tuple[Fraction, ...], ...],
    factor: Fraction,
) -> Tuple[Tuple[Fraction, ...], ...]:
    return tuple(map(lambda row: tuple(map(lambda v: factor * v, row)), mat_a))


def mat_mul_frac(
    mat_a: Tuple[Tuple[Fraction, ...], ...],
    mat_b: Tuple[Tuple[Fraction, ...], ...],
) -> Tuple[Tuple[Fraction, ...], ...]:
    cols_b = tuple(zip(*mat_b))

    def _dot(row: Tuple[Fraction, ...], col: Tuple[Fraction, ...]) -> Fraction:
        return sum(map(lambda xy: xy[0] * xy[1], zip(row, col)), Fraction(0))

    return tuple(map(lambda row: tuple(map(lambda col: _dot(row, col), cols_b)), mat_a))


def mat_vec_frac(
    mat_a: Tuple[Tuple[Fraction, ...], ...],
    vec: Tuple[Fraction, ...],
) -> Tuple[Fraction, ...]:
    return tuple(
        map(lambda row: sum(map(lambda xy: xy[0] * xy[1], zip(row, vec)), Fraction(0)), mat_a)
    )


def mat_pow_frac(
    mat_a: Tuple[Tuple[Fraction, ...], ...],
    exp: int,
) -> Tuple[Tuple[Fraction, ...], ...]:
    return reduce(
        lambda acc, _i: mat_mul_frac(acc, mat_a),
        range(exp),
        mat_identity_frac(len(mat_a)),
    )


def is_const_rows(mat: Tuple[Tuple[Fraction, ...], ...]) -> bool:
    return all(map(lambda row: all(map(lambda v: v == row[0], row)), mat))


def _is_zero_mat(mat: Tuple[Tuple[Fraction, ...], ...]) -> bool:
    return all(map(lambda row: all(map(lambda v: v == 0, row)), mat))


def _build_single_exp_mat_frac(
    prime_p: int,
    level_r: int,
    c_offset: int,
    a_exp: int,
    weight: Fraction,
) -> Tuple[Tuple[Fraction, ...], ...]:
    states = coprime_states(prime_p, level_r)
    mod_q = prime_p ** level_r
    n_st = len(states)
    idx_map = dict(zip(states, range(n_st)))
    step_wt = weight / Fraction(prime_p)

    def _row(y_res: int) -> Tuple[Fraction, ...]:
        acc = [Fraction(0)] * n_st

        def _add_lift(lift_j: int) -> None:
            num = ((1 << a_exp) * (y_res + lift_j * mod_q)) - c_offset
            if num % prime_p == 0:
                x_res = (num // prime_p) % mod_q
                if x_res % prime_p != 0:
                    col = idx_map[x_res]
                    acc[col] = acc[col] + step_wt

        _ = tuple(map(_add_lift, range(prime_p)))
        return tuple(acc)

    return tuple(map(_row, states))


def build_full_k_mat_frac(
    prime_p: int,
    level_r: int,
    c_offset: int,
    u_param: Fraction,
    q_param: Fraction,
) -> Tuple[Tuple[Fraction, ...], ...]:
    states = coprime_states(prime_p, level_r)
    mod_q = prime_p ** level_r
    period = (prime_p - 1) * mod_q
    geom_denom = Fraction(1) - (q_param ** period)
    n_st = len(states)
    idx_map = dict(zip(states, range(n_st)))

    def _row(y_res: int) -> Tuple[Fraction, ...]:
        acc = [Fraction(0)] * n_st

        def _add_lift(lift_j: int) -> None:
            y_hi = y_res + lift_j * mod_q

            def _add_exp(a_exp: int) -> None:
                num = ((1 << a_exp) * y_hi) - c_offset
                if num % prime_p == 0:
                    x_res = (num // prime_p) % mod_q
                    if x_res % prime_p != 0:
                        col = idx_map[x_res]
                        w_step = u_param * (q_param ** a_exp) / geom_denom
                        acc[col] = acc[col] + w_step

            _ = tuple(map(_add_exp, range(1, period + 1)))

        _ = tuple(map(_add_lift, range(prime_p)))
        return tuple(acc)

    return tuple(map(_row, states))


def _build_trunc_k_mat_frac(
    prime_p: int,
    level_r: int,
    c_offset: int,
    bound_a: int,
    u_param: Fraction,
    q_param: Fraction,
) -> Tuple[Tuple[Fraction, ...], ...]:
    dim = len(coprime_states(prime_p, level_r))
    zero_mat = tuple(
        map(lambda _i: tuple(map(lambda _j: Fraction(0), range(dim))), range(dim))
    )

    def _acc(
        cur: Tuple[Tuple[Fraction, ...], ...],
        a_exp: int,
    ) -> Tuple[Tuple[Fraction, ...], ...]:
        wt = Fraction(prime_p) * u_param * (q_param ** a_exp)
        return mat_add_frac(cur, _build_single_exp_mat_frac(prime_p, level_r, c_offset, a_exp, wt))

    return reduce(_acc, range(1, bound_a + 1), zero_mat)


def _resolvent_poly_frac(
    mat_p: Tuple[Tuple[Fraction, ...], ...],
    level_r: int,
    alpha: Fraction,
) -> Tuple[Tuple[Fraction, ...], ...]:
    dim = len(mat_p)
    init = (mat_identity_frac(dim), mat_identity_frac(dim))

    def _step(
        acc: Tuple[Tuple[Tuple[Fraction, ...], ...], Tuple[Tuple[Fraction, ...], ...]],
        k_idx: int,
    ) -> Tuple[Tuple[Tuple[Fraction, ...], ...], Tuple[Tuple[Fraction, ...], ...]]:
        total, cur_pow = acc
        nxt_pow = mat_mul_frac(cur_pow, mat_p)
        wt = (Fraction(1) / (Fraction(1) - alpha)) if k_idx == level_r - 1 else Fraction(1)
        return (mat_add_frac(total, nxt_pow, wt), nxt_pow)

    return reduce(_step, range(level_r), init)[0]


def _audit_step_algebra_case(spec: Tuple[int, int, int]) -> Dict[str, object]:
    prime_p, level_r, c_offset = spec
    s1 = _build_single_exp_mat_frac(prime_p, level_r, c_offset, 1, Fraction(3))
    s2 = _build_single_exp_mat_frac(prime_p, level_r, c_offset, 2, Fraction(-5))
    s3 = _build_single_exp_mat_frac(prime_p, level_r, c_offset, 3, Fraction(2))
    zero_mean_n = mat_add_frac(mat_add_frac(s1, s2), s3)
    t_right = mat_add_frac(s1, _build_single_exp_mat_frac(prime_p, level_r, c_offset, 2, Fraction(4)))
    lambda_t = Fraction(7, prime_p)

    u_ops = (
        mat_add_frac(s1, s3),
        mat_add_frac(s2, s3, Fraction(-2)),
        mat_add_frac(s1, s2),
    )[:level_r]
    prod_r = reduce(mat_mul_frac, u_ops[1:], u_ops[0])
    rank1_ok = is_const_rows(prod_r)
    scalar_abs_ok = mat_mul_frac(prod_r, t_right) == mat_scale_frac(prod_r, lambda_t)
    right_annih_ok = _is_zero_mat(mat_mul_frac(prod_r, zero_mean_n))
    nilp_ok = _is_zero_mat(mat_pow_frac(zero_mean_n, level_r + 1))
    return {
        "p": prime_p,
        "r": level_r,
        "c": c_offset,
        "rank1_ok": rank1_ok,
        "scalar_abs_ok": scalar_abs_ok,
        "right_annih_ok": right_annih_ok,
        "nilp_r_plus_1_ok": nilp_ok,
    }


def _audit_subshift_resolvent_case(
    spec: Tuple[int, int, int, int, Fraction, Fraction],
) -> Dict[str, object]:
    prime_p, level_r, c_offset, bound_a, u_param, q_param = spec
    mat_k = build_full_k_mat_frac(prime_p, level_r, c_offset, u_param, q_param)
    mat_pa = _build_trunc_k_mat_frac(prime_p, level_r, c_offset, bound_a, u_param, q_param)
    dim = len(mat_k)
    lam_k = u_param * q_param / (Fraction(1) - q_param)
    lam_a = u_param * (Fraction(1) - (q_param ** bound_a)) / (Fraction(1) - q_param) * q_param
    # Note: lam_a = u * (1 - q^A) * q / (1 - q) matches #627's p^(s-1)*(1 - 2^(-sA))/(2^s - 1).
    mu_sherman = (lam_k - lam_a) / (Fraction(1) - lam_a)
    mu_closed = (u_param * (q_param ** (bound_a + 1))) / (
        (Fraction(1) - q_param) - u_param * q_param * (Fraction(1) - (q_param ** bound_a))
    )
    mat_r = _resolvent_poly_frac(mat_pa, level_r, lam_a)
    ident = mat_identity_frac(dim)
    i_minus_p = mat_add_frac(ident, mat_pa, Fraction(-1))
    inv_ok = (
        mat_mul_frac(mat_r, i_minus_p) == ident
        and mat_mul_frac(i_minus_p, mat_r) == ident
    )
    mat_m = mat_mul_frac(mat_r, mat_add_frac(mat_k, mat_pa, Fraction(-1)))
    m_pow_r = mat_pow_frac(mat_m, level_r)
    mr_rank1_ok = is_const_rows(m_pow_r)
    eig_emp = sum(map(lambda row: sum(row, Fraction(0)), m_pow_r), Fraction(0)) / Fraction(dim)
    eig_ok = (mu_sherman == mu_closed) and (eig_emp == (mu_closed ** level_r))
    ones = tuple(map(lambda _i: Fraction(1), range(dim)))
    h_k = mat_vec_frac(mat_pow_frac(mat_k, level_r), ones)
    h_k_norm = tuple(map(lambda v: v / (lam_k ** level_r), h_k))
    fixes_h_ok = (lam_k != Fraction(1)) or (
        mat_vec_frac(mat_m, h_k_norm) == h_k_norm
    )
    return {
        "p": prime_p,
        "r": level_r,
        "c": c_offset,
        "A": bound_a,
        "mu_closed": str(mu_closed),
        "inv_ok": inv_ok,
        "mr_rank1_ok": mr_rank1_ok,
        "eig_ok": eig_ok,
        "fixes_h_ok": fixes_h_ok,
    }


def _sp_matvec(
    rows: Sequence[Tuple[Tuple[int, float], ...]],
    vec: Sequence[float],
) -> Tuple[float, ...]:
    return tuple(map(lambda row: sum(map(lambda ew: ew[1] * vec[ew[0]], row)), rows))


def _resolvent_matvec_sparse(
    p_rows: Sequence[Tuple[Tuple[int, float], ...]],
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
        nxt = _sp_matvec(p_rows, cur)
        wt = (1.0 / (1.0 - alpha)) if k_idx == level_r - 1 else 1.0
        return (tuple(map(lambda tc: tc[0] + wt * tc[1], zip(total, nxt))), nxt)

    return reduce(_step, range(level_r), init)[0]


def _solve_threshold_bellman_m(m_depth: int, max_a: int, iters: int = 240) -> Dict[str, object]:
    states = coprime_states(3, m_depth)
    mod_q = 3 ** m_depth
    mod_hi = 3 ** (m_depth + 1)
    period = 2 * mod_q
    t_lim = min(period, 48)
    scale = (1.0 / (1.0 - (0.5 ** period))) if period <= 48 else 1.0
    idx_map = dict(zip(states, range(len(states))))
    n_st = len(states)
    init_v = tuple(map(lambda _i: 1.0, range(n_st)))

    def _build_for_a(
        bound_a: int,
    ) -> Tuple[
        List[Tuple[Tuple[int, float], ...]],
        Dict[int, Tuple[Tuple[Tuple[int, float], ...], ...]],
        Dict[int, Tuple[Tuple[Tuple[int, float], ...], ...]],
    ]:
        p_rows: List[Tuple[Tuple[int, float], ...]] = []
        dr_map: Dict[int, Tuple[Tuple[Tuple[int, float], ...], ...]] = {}
        full_map: Dict[int, Tuple[Tuple[Tuple[int, float], ...], ...]] = {}

        def _row_u(u_res: int) -> None:
            p_acc: Dict[int, float] = {}

            def _lift(lift_j: int) -> Tuple[Tuple[Tuple[int, float], ...], Tuple[Tuple[int, float], ...]]:
                d_acc: Dict[int, float] = {}
                f_acc: Dict[int, float] = {}

                def _step(state: Tuple[int, int], t_idx: int) -> Tuple[int, int]:
                    cur, _d = state
                    if cur % 3 == 2:
                        x_res = ((2 * cur - 1) // 3) % mod_q
                        if x_res % 3 != 0:
                            col = idx_map[x_res]
                            wt = scale * 3.0 / (2.0 ** (t_idx + 1))
                            f_acc[col] = f_acc.get(col, 0.0) + wt
                            if t_idx < bound_a:
                                p_acc[col] = p_acc.get(col, 0.0) + (wt / 3.0)
                            else:
                                d_acc[col] = d_acc.get(col, 0.0) + wt
                    return ((2 * cur) % mod_hi, t_idx)

                _ = reduce(_step, range(t_lim), ((u_res + lift_j * mod_q) % mod_hi, 0))
                return (tuple(d_acc.items()), tuple(f_acc.items()))

            lifts = tuple(map(_lift, range(3)))
            p_rows.append(tuple(p_acc.items()))
            dr_map[u_res] = tuple(map(lambda pair: pair[0], lifts))
            full_map[u_res] = tuple(map(lambda pair: pair[1], lifts))

        _ = tuple(map(_row_u, states))
        return (p_rows, dr_map, full_map)

    def _rho_std(full_map: Dict[int, Tuple[Tuple[Tuple[int, float], ...], ...]]) -> float:
        def _step(
            state: Tuple[Tuple[float, ...], float],
            _idx: int,
        ) -> Tuple[Tuple[float, ...], float]:
            vec, _prev = state
            nxt = tuple(
                map(
                    lambda u: min(
                        map(lambda lf: sum(map(lambda cw: cw[1] * vec[cw[0]], lf)), full_map[u])
                    ),
                    states,
                )
            )
            mean_val = sum(nxt) / float(n_st)
            return (tuple(map(lambda v: v / mean_val, nxt)), mean_val)

        return reduce(_step, range(iters), (init_v, 1.0))[1]

    def _rho_macro(bound_a: int) -> float:
        p_rows, dr_map, _fm = _build_for_a(bound_a)
        alpha = 1.0 - (0.5 ** bound_a)

        def _step(
            state: Tuple[Tuple[float, ...], float],
            _idx: int,
        ) -> Tuple[Tuple[float, ...], float]:
            vec, _prev = state
            w_vec = tuple(
                map(
                    lambda u: min(
                        map(lambda lf: sum(map(lambda cw: cw[1] * vec[cw[0]], lf)), dr_map[u])
                    ),
                    states,
                )
            )
            nxt = _resolvent_matvec_sparse(p_rows, m_depth, alpha, w_vec)
            mean_val = sum(nxt) / float(n_st)
            return (tuple(map(lambda v: v / mean_val, nxt)), mean_val)

        return reduce(_step, range(iters), (init_v, 1.0))[1]

    _, _, fm0 = _build_for_a(1)
    rho_std = _rho_std(fm0)
    rho_by_a = tuple(map(_rho_macro, range(1, max_a + 1)))
    all_strictly_below_std = all(map(lambda val: val < rho_std, rho_by_a))
    monotone_in_a = all(
        map(lambda pair: pair[1] < pair[0], zip(rho_by_a, rho_by_a[1:]))
    )
    return {
        "m_depth": m_depth,
        "rho_std": round(rho_std, 6),
        "rho_macro_by_A": dict(zip(map(str, range(1, max_a + 1)), map(lambda x: round(x, 6), rho_by_a))),
        "all_strictly_below_std": all_strictly_below_std,
        "monotone_strictly_worse_in_A": monotone_in_a,
    }


def _verify_const_v_and_block_pairs() -> Dict[str, object]:
    def _check_const_v(spec: Tuple[int, int, int]) -> bool:
        a_mult, c_off, v_exp = spec
        mod_w = 1 << (4 * v_exp)
        inv_diff = pow(a_mult - (1 << v_exp), -1, mod_w)
        x0 = ((-c_off * inv_diff) % mod_w) + mod_w

        def _adv(seq: Tuple[int, ...], _i: int) -> Tuple[int, ...]:
            num = a_mult * seq[-1] + c_off
            return seq + (num >> v_exp,) if num % (1 << v_exp) == 0 else seq

        seq = reduce(_adv, range(4), (x0,))
        if len(seq) != 5:
            return False
        diff = a_mult - (1 << v_exp)
        return all(
            map(
                lambda ell: (1 << (v_exp * ell)) * (diff * seq[ell] + c_off)
                == (a_mult ** ell) * (diff * seq[0] + c_off),
                range(5),
            )
        )

    def _check_pair(spec: Tuple[int, int, int]) -> bool:
        c_off, len_l, len_m = spec
        inv_3l = pow(3 ** len_l, -1, 1 << (2 * len_m))
        y_val = ((2 * c_off * inv_3l) % (1 << (2 * len_m))) + (1 << (2 * len_m))
        x0 = (1 << len_l) * y_val - c_off
        x_mid = reduce(lambda cur, _i: (3 * cur + c_off) // 2, range(len_l), x0)
        x1 = reduce(lambda cur, _i: (3 * cur + c_off) // 4, range(len_m), x_mid)
        ok_plus = (1 << (len_l + 2 * len_m)) * (x1 + c_off) == (
            (3 ** (len_l + len_m)) * (x0 + c_off)
            + 2 * c_off * (1 << len_l) * ((4 ** len_m) - (3 ** len_m))
        )
        ok_minus = (1 << (len_l + 2 * len_m)) * (x1 - c_off) == (
            (3 ** (len_l + len_m)) * (x0 - c_off)
            + 2 * c_off * (3 ** len_m) * ((3 ** len_l) - (1 << len_l))
        )
        return ok_plus and ok_minus

    const_specs = tuple(product((3, 5), (1, -1, 5, 9), (1, 2, 3)))
    pair_specs = tuple(product((1, -1, 5), range(1, 5), range(1, 5)))
    const_ok = all(map(_check_const_v, const_specs))
    pair_ok = all(map(_check_pair, pair_specs))
    return {"const_v_cases": len(const_specs), "const_v_ok": const_ok, "pair_cases": len(pair_specs), "pair_ok": pair_ok}


def _zero_zero_free_switching_stats(bits_b: int, c_off: int, excised: Tuple[int, ...]) -> Dict[str, object]:
    """Measure `00`-free (`v in {1, 2}`) switching frequency on odd seeds in `[1, 2^B)`."""
    exc_set = frozenset(excised)
    upper = 1 << bits_b
    seeds = tuple(filter(lambda x: x not in exc_set, range(1, upper, 2)))

    def _trace_seed(x_start: int) -> Tuple[int, int, int]:
        # Track (steps_in_00free, switches_1_2, cur) until leaving v in {1, 2} or capping at 32.
        def _step(
            state: Tuple[int, int, int, int, bool],
            _idx: int,
        ) -> Tuple[int, int, int, int, bool]:
            cur, steps, switches, prev_v, done = state
            if done or cur <= 0:
                return state
            num = 3 * cur + c_off
            if num <= 0:
                return (cur, steps, switches, prev_v, True)
            tz = (num & -num).bit_length() - 1
            if tz not in (1, 2):
                return (cur, steps, switches, prev_v, True)
            sw = switches + (1 if (prev_v != 0 and prev_v != tz) else 0)
            return (num >> tz, steps + 1, sw, tz, False)

        _cur, steps, switches, _pv, _done = reduce(_step, range(32), (x_start, 0, 0, 0, False))
        return (steps, switches, 1 if switches >= 2 else 0)

    traces = tuple(map(_trace_seed, seeds))
    n_tot = float(max(1, len(traces)))
    mean_steps = sum(map(lambda t: t[0], traces)) / n_tot
    mean_switches = sum(map(lambda t: t[1], traces)) / n_tot
    multi_frac = sum(map(lambda t: t[2], traces)) / n_tot
    return {
        "bits_b": bits_b,
        "c_offset": c_off,
        "n_seeds": len(traces),
        "mean_00free_steps": round(mean_steps, 4),
        "mean_12_switches": round(mean_switches, 4),
        "multi_switch_frac": round(multi_frac, 4),
    }


class SyracuseStepAlgebraEngine(BaseDomainAnalyzer):
    """Oracle and negative-result auditor for `#630` and `DE-0340`."""

    @property
    def domain_name(self) -> str:
        return "syracuse_step_algebra"

    def audit_noncommutative_step_algebra_oracle(self) -> Dict[str, object]:
        alg_specs = ((3, 2, 1), (3, 3, -1), (5, 2, 1), (7, 2, 3))
        alg_rows = tuple(map(_audit_step_algebra_case, alg_specs))
        all_alg_ok = all(
            map(
                lambda r: bool(
                    r["rank1_ok"] and r["scalar_abs_ok"] and r["right_annih_ok"] and r["nilp_r_plus_1_ok"]
                ),
                alg_rows,
            )
        )
        res_specs: Tuple[Tuple[int, int, int, int, Fraction, Fraction], ...] = (
            (3, 2, 1, 1, Fraction(1), Fraction(1, 2)),
            (3, 2, 1, 2, Fraction(1), Fraction(1, 2)),
            (3, 2, 1, 3, Fraction(1), Fraction(1, 2)),
            (3, 2, -1, 2, Fraction(1), Fraction(1, 2)),
            (5, 2, 1, 2, Fraction(1), Fraction(1, 2)),
            (7, 2, 3, 2, Fraction(1), Fraction(1, 2)),
            (3, 2, 1, 2, Fraction(3, 4), Fraction(3, 5)),
            (5, 2, 1, 2, Fraction(4, 5), Fraction(2, 3)),
        )
        res_rows = tuple(map(_audit_subshift_resolvent_case, res_specs))
        all_res_ok = all(
            map(
                lambda r: bool(r["inv_ok"] and r["mr_rank1_ok"] and r["eig_ok"] and r["fixes_h_ok"]),
                res_rows,
            )
        )
        return {
            "algebra_rows": alg_rows,
            "all_algebra_ok": all_alg_ok,
            "subshift_resolvent_rows": res_rows,
            "all_subshift_resolvent_ok": all_res_ok,
        }

    def audit_threshold_bellman_amplification(
        self,
        max_m: int = 4,
        max_a: int = 3,
    ) -> Dict[str, object]:
        rows = tuple(map(lambda m: _solve_threshold_bellman_m(m, max_a), range(2, max_m + 1)))
        return {
            "max_m": max_m,
            "max_a": max_a,
            "rows": rows,
            "all_strictly_below_std": all(
                map(lambda r: bool(r["all_strictly_below_std"]), rows)
            ),
            "monotone_in_A_from_m3": all(
                map(
                    lambda r: bool(r["monotone_strictly_worse_in_A"]),
                    filter(lambda r: int(r["m_depth"]) >= 3, rows),
                )
            ),
        }

    def audit_alt_centre_chains_and_00free_switching(
        self,
        bits_list: Sequence[int] = (10, 12, 14, 16),
    ) -> Dict[str, object]:
        id_chk = _verify_const_v_and_block_pairs()
        map_specs = ((1, (1,)), (-1, (1, 5, 17)), (5, (1, 5, 19, 23)))
        sw_rows = tuple(
            map(
                lambda bm: _zero_zero_free_switching_stats(bm[0], bm[1][0], bm[1][1]),
                product(bits_list, map_specs),
            )
        )
        top_b = max(bits_list)
        top_rows = tuple(filter(lambda r: int(r["bits_b"]) == top_b, sw_rows))
        sw_vals = tuple(map(lambda r: float(r["mean_12_switches"]), top_rows))
        max_spread = (max(sw_vals) - min(sw_vals)) if sw_vals else 0.0
        return {
            "identities": id_chk,
            "switching_rows": sw_rows,
            "top_b": top_b,
            "top_b_mean_switches_spread": round(max_spread, 4),
            "de_0340_no_linear_separation": bool(max_spread < 0.05),
        }

    def run_full_audit(
        self,
        bits_list: Sequence[int] = (10, 12, 14, 16),
        max_m: int = 4,
        max_a: int = 3,
    ) -> Dict[str, object]:
        alg = self.audit_noncommutative_step_algebra_oracle()
        bell = self.audit_threshold_bellman_amplification(max_m=max_m, max_a=max_a)
        alt = self.audit_alt_centre_chains_and_00free_switching(bits_list=bits_list)
        ok = (
            bool(alg["all_algebra_ok"])
            and bool(alg["all_subshift_resolvent_ok"])
            and bool(bell["all_strictly_below_std"])
            and bool(bell["monotone_in_A_from_m3"])
            and bool(alt["identities"]["const_v_ok"])
            and bool(alt["identities"]["pair_ok"])
        )
        return {
            "domain": self.domain_name,
            "verdict": (
                "LEAN630_CONFIRMED_AND_DE0340_NO_MULTIMAP_SWITCH_SEPARATION"
                if (ok and bool(alt["de_0340_no_linear_separation"]))
                else ("LEAN630_CONFIRMED" if ok else "AUDIT_DISCREPANCY")
            ),
            "step_algebra_oracle": alg,
            "threshold_bellman_amplification": bell,
            "alt_centre_switching": alt,
            "collatz_conjecture_closed": False,
        }


__all__ = ("SyracuseStepAlgebraEngine",)

# APAF Bioinformatics | disjoint_step_algebra_ops.py | Approved | 2026-12-24
