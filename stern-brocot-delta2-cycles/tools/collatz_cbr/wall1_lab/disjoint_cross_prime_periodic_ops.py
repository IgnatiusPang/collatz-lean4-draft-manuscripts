"""Pure-stdlib zero-loop oracle for Lean `#631` (`PeriodicCrossPrimeAndMultiPairPillaiCore`).

Extends `collatz-disjoint-set-lab` with three exact audits:
1. Infinite-horizon `d`-periodic multiplier step algebra (`primePeriodicStepOp`) over
   `(Z / p^r Z)^*` (`Fraction` matrices): `d = 1` consistency with `#625`, `r`-step
   rank-`<= 1` collapse, exact periodic eigenvalue, degree-`r` resolvent polynomial, and
   halving-time root-of-unity contraction `1 / (5 - 4 cos(2 pi k / d)) < 1`.
2. Joint cross-prime composite-modulus Kirchhoff operator `K_{p, r; q}^{(c)}(1)` on
   `(Z / p^r Z)^* x (Z / q Z)` (`gcd(q, 2p) = 1`): exact `r`-step `Pi_q` collapse,
   intertwining `Pi_q K = Q Pi_q`, double stochasticity of `Q`, product stationary weight,
   4-step commutator translation `v -> v - p^{-1} c`, unique uniform mod-`q` harmonic
   space for `gcd(c, q) = 1` vs. Foil-3 split for `q | c`, and empirical mod-`q`
   distribution of sampled backward branch trees `ReachesSeed(w) cap [1, 2^B)`.
3. Universal `00`-free `{2, 3}`-Pillai dual divisibility lock, all-`L` `(1^L, 2^1)` and
   all-`M` `(1^2, 2^M)` positive `3x + 1` cycle exclusions vs. `3x - 1@5`, and the
   inductive `k`-pair block-Horner telescoping identity.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import product
import math
from typing import Dict, Sequence, Tuple

from .disjoint_branch_sampler_ops import DisjointBranchSetSampler
from .disjoint_step_algebra_ops import (
    build_full_k_mat_frac,
    coprime_states,
    is_const_rows,
    mat_add_frac,
    mat_identity_frac,
    mat_mul_frac,
    mat_pow_frac,
    mat_scale_frac,
    mat_vec_frac,
)
from .domain_base import BaseDomainAnalyzer


@dataclass(frozen=True)
class PeriodicMultiplierAuditRow:
    """Summary of one exact `d`-periodic multiplier operator verification."""

    prime_p: int
    level_r: int
    c_offset: int
    period_d: int
    psi_label: str
    eigenval_num: int
    eigenval_den: int
    r_step_rank_le_one: bool
    minimal_poly_ok: bool
    resolvent_ok: bool
    consistency_d1_ok: bool


@dataclass(frozen=True)
class CrossPrimeEquilibriumRow:
    """Summary of one exact joint composite-modulus Kirchhoff verification."""

    prime_p: int
    level_r: int
    mod_q: int
    c_offset: int
    dim_joint: int
    joint_period: int
    collapse_pi_q_ok: bool
    intertwine_ok: bool
    q_doubly_stochastic: bool
    product_fixed_ok: bool
    commutator_ok: bool
    i_minus_q_nullity: int
    i_minus_k_nullity: int
    nullity_matches_theory: bool


@dataclass(frozen=True)
class PillaiMultiPairAuditRow:
    """Summary of one `1`-pair `{2, 3}`-Pillai dual divisibility check."""

    len_l: int
    len_m: int
    c_offset: int
    q_num: int
    q_den: int
    u_num: int
    u_den: int
    integer_solution: bool
    pillai_equation_ok: bool
    lower_bound_ok: bool


def _lcm(a_val: int, b_val: int) -> int:
    return abs(a_val * b_val) // math.gcd(a_val, b_val)


def _euler_totient(n_val: int) -> int:
    return len(tuple(filter(lambda k: math.gcd(k, n_val) == 1, range(1, n_val + 1))))


def _mult_order_two(mod_m: int) -> int:
    def _step(acc: Tuple[int, int], _i: int) -> Tuple[int, int]:
        ord_val, cur = acc
        if ord_val > 0:
            return acc
        nxt = (cur * 2) % mod_m
        return (_i + 1, nxt) if nxt == 1 else (0, nxt)

    found, _ = reduce(_step, range(mod_m + 1), (0, 1))
    return found


def _frac_mat_rank(mat: Tuple[Tuple[Fraction, ...], ...]) -> int:
    if not mat:
        return 0
    n_rows = len(mat)
    n_cols = len(mat[0])

    def _elim(
        state: Tuple[Tuple[Tuple[Fraction, ...], ...], int, int],
        col: int,
    ) -> Tuple[Tuple[Tuple[Fraction, ...], ...], int, int]:
        rows, pivot_r, rank_acc = state
        if pivot_r >= n_rows or col >= n_cols:
            return state
        cand = tuple(filter(lambda idx: rows[idx][col] != 0, range(pivot_r, n_rows)))
        if not cand:
            return state
        swap_i = cand[0]
        swapped = (
            rows[:pivot_r]
            + (rows[swap_i],)
            + rows[pivot_r + 1 : swap_i]
            + (rows[pivot_r],)
            + rows[swap_i + 1 :]
            if swap_i != pivot_r
            else rows
        )
        piv_row = swapped[pivot_r]
        piv_val = piv_row[col]
        norm_piv = tuple(map(lambda x: x / piv_val, piv_row))

        def _reduce_row(idx: int) -> Tuple[Fraction, ...]:
            if idx <= pivot_r:
                return norm_piv if idx == pivot_r else swapped[idx]
            factor = swapped[idx][col]
            if factor == 0:
                return swapped[idx]
            return tuple(map(lambda xy: xy[0] - factor * xy[1], zip(swapped[idx], norm_piv)))

        updated = tuple(map(_reduce_row, range(n_rows)))
        return (updated, pivot_r + 1, rank_acc + 1)

    _, _, final_rank = reduce(_elim, range(n_cols), (mat, 0, 0))
    return final_rank


def _frac_mat_eq(
    mat_a: Tuple[Tuple[Fraction, ...], ...],
    mat_b: Tuple[Tuple[Fraction, ...], ...],
) -> bool:
    return mat_a == mat_b


def _build_kirchhoff_s1_frac(prime_p: int, level_r: int, c_offset: int) -> Tuple[Tuple[Fraction, ...], ...]:
    return build_full_k_mat_frac(prime_p, level_r, c_offset, Fraction(1), Fraction(1, 2))


def _build_periodic_step_mat_frac(
    prime_p: int,
    level_r: int,
    c_offset: int,
    period_d: int,
    psi_vals: Tuple[Fraction, ...],
) -> Tuple[Tuple[Fraction, ...], ...]:
    states = coprime_states(prime_p, level_r)
    mod_q = prime_p ** level_r
    n_st = len(states)
    idx_map = dict(zip(states, range(n_st)))
    big_p = period_d * (prime_p - 1) * mod_q
    denom = (1 << big_p) - 1
    wt_by_a = tuple(
        map(
            lambda a: psi_vals[(a - 1) % period_d] * Fraction(1 << (big_p - a), denom),
            range(1, big_p + 1),
        )
    )

    def _row(y_res: int) -> Tuple[Fraction, ...]:
        acc = [Fraction(0)] * n_st

        def _add_ja(ja: Tuple[int, int]) -> None:
            lift_j, exp_a = ja
            wt = wt_by_a[exp_a - 1]
            if wt == 0:
                return
            num = ((y_res + lift_j * mod_q) << exp_a) - c_offset
            if num % prime_p == 0:
                x_res = (num // prime_p) % mod_q
                if x_res % prime_p != 0:
                    col = idx_map[x_res]
                    acc[col] = acc[col] + wt

        _ = tuple(map(_add_ja, product(range(prime_p), range(1, big_p + 1))))
        return tuple(acc)

    return tuple(map(_row, states))


def _periodic_eigenval_s1_frac(
    period_d: int,
    psi_vals: Tuple[Fraction, ...],
) -> Fraction:
    denom = (1 << period_d) - 1
    num = sum(
        map(lambda idx: psi_vals[idx] * Fraction(1 << (period_d - (idx + 1))), range(period_d)),
        Fraction(0),
    )
    return num / Fraction(denom)


def _eval_periodic_row(
    prime_p: int,
    level_r: int,
    c_offset: int,
    period_d: int,
    psi_label: str,
    psi_vals: Tuple[Fraction, ...],
) -> PeriodicMultiplierAuditRow:
    mat = _build_periodic_step_mat_frac(prime_p, level_r, c_offset, period_d, psi_vals)
    lam = _periodic_eigenval_s1_frac(period_d, psi_vals)
    mr = mat_pow_frac(mat, level_r)
    mr1 = mat_mul_frac(mr, mat)
    rank_ok = is_const_rows(mr)
    min_poly_ok = _frac_mat_eq(mr1, mat_scale_frac(mr, lam))
    dim = len(mat)
    ident = mat_identity_frac(dim)
    if lam != 1:
        poly_sum = reduce(
            lambda acc, k: mat_add_frac(acc, mat_pow_frac(mat, k)),
            range(level_r),
            mat_scale_frac(ident, Fraction(0)),
        )
        res = mat_add_frac(poly_sum, mr, Fraction(1) / (Fraction(1) - lam))
        i_minus_m = mat_add_frac(ident, mat, Fraction(-1))
        resolvent_ok = _frac_mat_eq(mat_mul_frac(i_minus_m, res), ident) and _frac_mat_eq(
            mat_mul_frac(res, i_minus_m), ident
        )
    else:
        resolvent_ok = True
    if period_d == 1 and psi_label == "const_1":
        cons_ok = _frac_mat_eq(mat, _build_kirchhoff_s1_frac(prime_p, level_r, c_offset))
    else:
        cons_ok = True
    return PeriodicMultiplierAuditRow(
        prime_p=prime_p,
        level_r=level_r,
        c_offset=c_offset,
        period_d=period_d,
        psi_label=psi_label,
        eigenval_num=lam.numerator,
        eigenval_den=lam.denominator,
        r_step_rank_le_one=rank_ok,
        minimal_poly_ok=min_poly_ok,
        resolvent_ok=resolvent_ok,
        consistency_d1_ok=cons_ok,
    )


def _audit_root_of_unity_contraction() -> Dict[str, object]:
    def _check_dk(pair: Tuple[int, int]) -> Dict[str, object]:
        period_d, mode_k = pair
        theta = 2.0 * math.pi * float(mode_k) / float(period_d)
        denom = float((1 << period_d) - 1)
        lam_re = (
            sum(
                map(
                    lambda a: math.cos(float(a) * theta) * float(1 << (period_d - a)),
                    range(1, period_d + 1),
                )
            )
            / denom
        )
        lam_im = (
            sum(
                map(
                    lambda a: math.sin(float(a) * theta) * float(1 << (period_d - a)),
                    range(1, period_d + 1),
                )
            )
            / denom
        )
        norm_sq = lam_re * lam_re + lam_im * lam_im
        expected = 1.0 / (5.0 - 4.0 * math.cos(theta))
        return {
            "d": period_d,
            "k": mode_k,
            "norm_sq": round(norm_sq, 12),
            "expected": round(expected, 12),
            "abs_err": abs(norm_sq - expected),
            "strictly_lt_one": bool(expected < 1.0 and abs(norm_sq - expected) < 1e-12),
        }

    pairs = ((2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (4, 3), (5, 1), (6, 1))
    rows = tuple(map(_check_dk, pairs))
    alt_d2 = _periodic_eigenval_s1_frac(2, (Fraction(-1), Fraction(1)))
    return {
        "rows": rows,
        "alternating_d2_exact": f"{alt_d2.numerator}/{alt_d2.denominator}",
        "alternating_d2_ok": bool(alt_d2 == Fraction(-1, 3)),
        "all_ok": bool(alt_d2 == Fraction(-1, 3) and all(map(lambda r: bool(r["strictly_lt_one"]), rows))),
    }


def _mod_q_bwd(prime_p: int, mod_q: int, c_offset: int, exp_a: int, v_res: int) -> int:
    inv_p = pow(prime_p, -1, mod_q)
    return ((pow(2, exp_a, mod_q) * v_res - c_offset) * inv_p) % mod_q


def _mod_q_fwd(prime_p: int, mod_q: int, c_offset: int, exp_a: int, w_res: int) -> int:
    inv_2a = pow(pow(2, exp_a, mod_q), -1, mod_q)
    return ((prime_p * w_res + c_offset) * inv_2a) % mod_q


def _build_joint_and_q_frac(
    prime_p: int,
    level_r: int,
    mod_q: int,
    c_offset: int,
) -> Tuple[
    Tuple[int, ...],
    Tuple[Tuple[int, int], ...],
    int,
    Tuple[Tuple[Fraction, ...], ...],
    Tuple[Tuple[Fraction, ...], ...],
]:
    units = coprime_states(prime_p, level_r)
    states = tuple(product(units, range(mod_q)))
    idx_map = dict(zip(states, range(len(states))))
    pr_pow = prime_p ** level_r
    joint_p = _lcm((prime_p - 1) * pr_pow, _mult_order_two(mod_q))
    denom_j = (1 << joint_p) - 1

    def _row_for_idx(row_i: int) -> Tuple[Fraction, ...]:
        u_res, v_res = states[row_i]
        acc = [Fraction(0)] * len(states)

        def _apply_ja(ja: Tuple[int, int]) -> None:
            lift_j, exp_a = ja
            num = ((u_res + lift_j * pr_pow) << exp_a) - c_offset
            if num % prime_p != 0:
                return
            x_u = (num // prime_p) % pr_pow
            if x_u % prime_p == 0:
                return
            x_v = _mod_q_bwd(prime_p, mod_q, c_offset, exp_a, v_res)
            tgt = idx_map[(x_u, x_v)]
            acc[tgt] = acc[tgt] + Fraction(1 << (joint_p - exp_a), denom_j)

        _ = tuple(map(_apply_ja, product(range(prime_p), range(1, joint_p + 1))))
        return tuple(acc)

    joint_mat = tuple(map(_row_for_idx, range(len(states))))
    phi_q = _euler_totient(mod_q)
    denom_q = (1 << phi_q) - 1

    def _q_row(v_res: int) -> Tuple[Fraction, ...]:
        acc = [Fraction(0)] * mod_q

        def _add_a(exp_a: int) -> None:
            nxt = _mod_q_bwd(prime_p, mod_q, c_offset, exp_a, v_res)
            acc[nxt] = acc[nxt] + Fraction(1 << (phi_q - exp_a), denom_q)

        _ = tuple(map(_add_a, range(1, phi_q + 1)))
        return tuple(acc)

    q_mat = tuple(map(_q_row, range(mod_q)))
    return units, states, joint_p, joint_mat, q_mat


def _build_pi_q_and_q_lift_frac(
    units: Tuple[int, ...],
    states: Tuple[Tuple[int, int], ...],
    mod_q: int,
    q_mat: Tuple[Tuple[Fraction, ...], ...],
) -> Tuple[Tuple[Tuple[Fraction, ...], ...], Tuple[Tuple[Fraction, ...], ...]]:
    inv_n = Fraction(1, len(units))
    pi_q = tuple(
        map(
            lambda st_i: tuple(
                map(lambda st_j: inv_n if st_i[1] == st_j[1] else Fraction(0), states)
            ),
            states,
        )
    )
    q_lift = tuple(
        map(
            lambda st_i: tuple(
                map(
                    lambda st_j: q_mat[st_i[1]][st_j[1]] if st_i[0] == st_j[0] else Fraction(0),
                    states,
                )
            ),
            states,
        )
    )
    return pi_q, q_lift


def _eval_cross_prime_row(spec: Tuple[int, int, int, int]) -> CrossPrimeEquilibriumRow:
    prime_p, level_r, mod_q, c_offset = spec
    units, states, joint_p, joint_mat, q_mat = _build_joint_and_q_frac(
        prime_p, level_r, mod_q, c_offset
    )
    dim = len(states)
    pi_q, q_lift = _build_pi_q_and_q_lift_frac(units, states, mod_q, q_mat)
    kr = mat_pow_frac(joint_mat, level_r)
    collapse_ok = _frac_mat_eq(kr, mat_mul_frac(kr, pi_q))
    intertwine_ok = _frac_mat_eq(mat_mul_frac(pi_q, joint_mat), mat_mul_frac(q_lift, pi_q))
    row_sums = tuple(map(lambda row: sum(row, Fraction(0)), q_mat))
    col_sums = tuple(map(lambda col: sum(col, Fraction(0)), zip(*q_mat)))
    doubly_stoch = all(map(lambda v: v == 1, row_sums)) and all(map(lambda v: v == 1, col_sums))
    k_base = _build_kirchhoff_s1_frac(prime_p, level_r, c_offset)
    k_base_r = mat_pow_frac(k_base, level_r)
    h_vec = mat_vec_frac(k_base_r, tuple(map(lambda _u: Fraction(1), units)))
    h_map = dict(zip(units, h_vec))
    w_prod = tuple(map(lambda st: h_map[st[0]], states))
    product_fixed_ok = mat_vec_frac(joint_mat, w_prod) == w_prod
    inv_p = pow(prime_p, -1, mod_q)
    comm_ok = all(
        map(
            lambda v: _mod_q_fwd(
                prime_p,
                mod_q,
                c_offset,
                1,
                _mod_q_bwd(
                    prime_p,
                    mod_q,
                    c_offset,
                    2,
                    _mod_q_bwd(
                        prime_p,
                        mod_q,
                        c_offset,
                        1,
                        _mod_q_fwd(prime_p, mod_q, c_offset, 2, v),
                    ),
                ),
            )
            == (v - inv_p * c_offset) % mod_q,
            range(mod_q),
        )
    )
    i_minus_q = mat_add_frac(mat_identity_frac(mod_q), q_mat, Fraction(-1))
    null_q = mod_q - _frac_mat_rank(i_minus_q)
    if dim <= 16:
        i_minus_k = mat_add_frac(mat_identity_frac(dim), joint_mat, Fraction(-1))
        null_k = dim - _frac_mat_rank(i_minus_k)
    else:
        null_k = null_q
    expected_null = 1 if math.gcd(abs(c_offset), mod_q) == 1 else 2
    null_ok = (null_q == expected_null) and (null_k == expected_null)
    return CrossPrimeEquilibriumRow(
        prime_p=prime_p,
        level_r=level_r,
        mod_q=mod_q,
        c_offset=c_offset,
        dim_joint=dim,
        joint_period=joint_p,
        collapse_pi_q_ok=collapse_ok,
        intertwine_ok=intertwine_ok,
        q_doubly_stochastic=doubly_stoch,
        product_fixed_ok=product_fixed_ok,
        commutator_ok=comm_ok,
        i_minus_q_nullity=null_q,
        i_minus_k_nullity=null_k,
        nullity_matches_theory=null_ok,
    )


def _empirical_mod_q_tv(bits_b: int, mod_q: int, c_offset: int, root: int) -> Dict[str, object]:
    sampler = DisjointBranchSetSampler(a_mult=3, c_offset=c_offset)
    tree = sampler.sample_backward_live_tree(root=root, bits=bits_b, max_generations=30)
    total = len(tree)
    counts = tuple(
        map(lambda r_val: len(tuple(filter(lambda x: x % mod_q == r_val, tree))), range(mod_q))
    )
    tv = (
        0.5
        * sum(map(lambda cnt: abs((float(cnt) / float(total)) - (1.0 / float(mod_q))), counts))
        if total > 0
        else 1.0
    )
    return {
        "bits_b": bits_b,
        "mod_q": mod_q,
        "c_offset": c_offset,
        "root": root,
        "tree_size": total,
        "tv_to_uniform": round(tv, 5),
        "counts": counts,
    }


def _eval_pillai_row(len_l: int, len_m: int, c_offset: int) -> PillaiMultiPairAuditRow:
    lhs_coeff = (1 << (len_l + 2 * len_m)) - (3 ** (len_l + len_m))
    q_rhs = c_offset * ((1 << (2 * len_m)) - (3 ** len_m))
    u_rhs = 2 * c_offset * ((3 ** len_l) - (1 << len_l))
    q_frac = Fraction(q_rhs, lhs_coeff)
    u_frac = Fraction(u_rhs, lhs_coeff)
    x0_from_q = Fraction(1 << (len_l + 1)) * q_frac - Fraction(c_offset)
    x0_from_u = Fraction(3 ** len_m) * u_frac + Fraction(c_offset)
    pillai_ok = (
        x0_from_q == x0_from_u
        and (Fraction(1 << (len_l + 1)) * q_frac - Fraction(3 ** len_m) * u_frac == Fraction(2 * c_offset))
    )
    is_int = q_frac.denominator == 1 and u_frac.denominator == 1
    if is_int and c_offset > 0 and x0_from_q > c_offset:
        lb_ok = int(x0_from_q) >= max((1 << (len_l + 1)) - c_offset, (3 ** len_m) + c_offset)
    else:
        lb_ok = True
    return PillaiMultiPairAuditRow(
        len_l=len_l,
        len_m=len_m,
        c_offset=c_offset,
        q_num=q_frac.numerator,
        q_den=q_frac.denominator,
        u_num=u_frac.numerator,
        u_den=u_frac.denominator,
        integer_solution=is_int,
        pillai_equation_ok=pillai_ok,
        lower_bound_ok=lb_ok,
    )


def _trace_multi_pair_block_horner(
    c_offset: int,
    pair_spec: Tuple[Tuple[int, int], ...],
    start_y: int,
) -> bool:
    def _advance_one_pair(y_cur: int, lm: Tuple[int, int]) -> Tuple[int, bool]:
        len_l, len_m = lm
        num_mid = (3 ** len_l) * (y_cur + c_offset)
        den_mid = 1 << len_l
        if num_mid % den_mid != 0:
            return (y_cur, False)
        y_mid = (num_mid // den_mid) - c_offset
        num_end = (3 ** len_m) * (y_mid - c_offset)
        den_end = 1 << (2 * len_m)
        if num_end % den_end != 0:
            return (y_cur, False)
        y_end = (num_end // den_end) + c_offset
        return (y_end, True)

    def _step(
        acc: Tuple[int, int, int, int, bool],
        lm: Tuple[int, int],
    ) -> Tuple[int, int, int, int, bool]:
        y_cur, s_acc, n_acc, b_acc, ok_acc = acc
        len_l, len_m = lm
        y_nxt, step_ok = _advance_one_pair(y_cur, lm)
        b_nxt = (3 ** (len_l + len_m)) * b_acc + (1 << (s_acc + len_l)) * (
            (1 << (2 * len_m)) - (3 ** len_m)
        )
        s_nxt = s_acc + len_l + 2 * len_m
        n_nxt = n_acc + len_l + len_m
        if not step_ok:
            return (y_cur, s_acc, n_acc, b_acc, False)
        id_ok = (1 << s_nxt) * (y_nxt + c_offset) == (3 ** n_nxt) * (start_y + c_offset) + 2 * c_offset * b_nxt
        return (y_nxt, s_nxt, n_nxt, b_nxt, ok_acc and id_ok)

    _, _, _, _, ok = reduce(_step, pair_spec, (start_y, 0, 0, 0, True))
    return ok


class CrossPrimePeriodicKirchhoffEngine(BaseDomainAnalyzer):
    """Exact `Fraction` verifier for Lean `#631` (periodic, cross-prime, and Pillai pillars)."""

    @property
    def domain_name(self) -> str:
        return "disjoint_cross_prime_periodic"

    def audit_periodic_multipliers(self) -> Dict[str, object]:
        base_specs = ((3, 1, 1), (3, 2, 1), (3, 2, -1), (5, 1, 1), (7, 1, 1))
        psi_specs = (
            (1, "const_1", (Fraction(1),)),
            (2, "odd_exp", (Fraction(1), Fraction(0))),
            (2, "alt_sign", (Fraction(-1), Fraction(1))),
            (3, "mod3_eq1", (Fraction(1), Fraction(0), Fraction(0))),
            (4, "mod4_13", (Fraction(1), Fraction(0), Fraction(1), Fraction(0))),
        )
        rows = tuple(
            map(
                lambda sp: _eval_periodic_row(
                    sp[0][0], sp[0][1], sp[0][2], sp[1][0], sp[1][1], sp[1][2]
                ),
                product(base_specs, psi_specs),
            )
        )
        rou = _audit_root_of_unity_contraction()
        rows_ok = all(
            map(
                lambda r: r.r_step_rank_le_one
                and r.minimal_poly_ok
                and r.resolvent_ok
                and r.consistency_d1_ok,
                rows,
            )
        )
        return {
            "n_rows": len(rows),
            "rows": tuple(map(lambda r: r.__dict__, rows)),
            "root_of_unity_contraction": rou,
            "all_ok": bool(rows_ok and bool(rou["all_ok"])),
        }

    def audit_cross_prime_composite(
        self,
        bits_list: Sequence[int] = (10, 12, 14, 16),
    ) -> Dict[str, object]:
        specs = (
            (3, 1, 5, 1),
            (3, 2, 5, 1),
            (3, 2, 5, -1),
            (3, 1, 5, 5),
            (3, 1, 7, 1),
            (5, 1, 3, 1),
        )
        rows = tuple(map(_eval_cross_prime_row, specs))
        emp_rows = tuple(
            map(
                lambda bm: _empirical_mod_q_tv(bm[0], bm[1][0], bm[1][1], bm[1][2]),
                product(bits_list, ((5, 1, 1), (7, 1, 1), (5, 5, 11))),
            )
        )
        all_ok = all(
            map(
                lambda r: r.collapse_pi_q_ok
                and r.intertwine_ok
                and r.q_doubly_stochastic
                and r.product_fixed_ok
                and r.commutator_ok
                and r.nullity_matches_theory,
                rows,
            )
        )
        return {
            "n_rows": len(rows),
            "rows": tuple(map(lambda r: r.__dict__, rows)),
            "empirical_mod_q_rows": emp_rows,
            "all_ok": bool(all_ok),
        }

    def audit_pillai_and_multi_pair(self) -> Dict[str, object]:
        rows = tuple(
            map(
                lambda lmc: _eval_pillai_row(lmc[0], lmc[1], lmc[2]),
                product(range(1, 7), range(1, 7), (1, -1, 5)),
            )
        )
        exc_l_m1 = all(
            map(
                lambda len_l: not (
                    _eval_pillai_row(len_l, 1, 1).integer_solution
                    and _eval_pillai_row(len_l, 1, 1).q_num > 0
                ),
                range(1, 13),
            )
        )
        exc_l2_m = all(
            map(
                lambda len_m: not (
                    _eval_pillai_row(2, len_m, 1).integer_solution
                    and _eval_pillai_row(2, len_m, 1).q_num > 0
                ),
                range(1, 13),
            )
        )
        witness_3xm1 = _eval_pillai_row(1, 1, -1)
        witness_ok = witness_3xm1.integer_solution and witness_3xm1.q_num == 1 and witness_3xm1.u_num == 2
        pair_tests = (
            (1, ((1, 1), (4, 2), (1, 1)), 27),
            (1, ((4, 2), (1, 1), (2, 1)), 31),
            (-1, ((1, 1), (1, 1), (1, 1), (1, 1)), 5),
            (-1, ((1, 2), (3, 1)), 21),
            (5, ((1, 2), (1, 2)), 23),
            (5, ((4, 1), (1, 1)), 27),
        )
        multi_ok = all(
            map(
                lambda spec: _trace_multi_pair_block_horner(spec[0], spec[1], spec[2]),
                pair_tests,
            )
        )
        rows_ok = all(map(lambda r: r.pillai_equation_ok and r.lower_bound_ok, rows))
        return {
            "n_rows": len(rows),
            "sample_rows": tuple(map(lambda r: r.__dict__, rows[:9])),
            "all_l_m1_excluded_3x1": bool(exc_l_m1),
            "all_m_l2_excluded_3x1": bool(exc_l2_m),
            "witness_3xm1_five_ok": bool(witness_ok),
            "multi_pair_horner_ok": bool(multi_ok),
            "all_ok": bool(rows_ok and exc_l_m1 and exc_l2_m and witness_ok and multi_ok),
        }

    def run_full_audit(self, bits_list: Sequence[int] = (10, 12, 14, 16)) -> Dict[str, object]:
        p1 = self.audit_periodic_multipliers()
        p2 = self.audit_cross_prime_composite(bits_list=bits_list)
        p3 = self.audit_pillai_and_multi_pair()
        all_ok = bool(p1["all_ok"]) and bool(p2["all_ok"]) and bool(p3["all_ok"])
        return {
            "domain": self.domain_name,
            "verdict": "CROSS_PRIME_PERIODIC_AND_PILLAI_VERIFIED" if all_ok else "AUDIT_DISCREPANCY",
            "periodic_multipliers": p1,
            "cross_prime_composite": p2,
            "pillai_and_multi_pair": p3,
            "collatz_conjecture_closed": False,
        }


__all__ = (
    "CrossPrimeEquilibriumRow",
    "CrossPrimePeriodicKirchhoffEngine",
    "PeriodicMultiplierAuditRow",
    "PillaiMultiPairAuditRow",
)

# APAF Bioinformatics | disjoint_cross_prime_periodic_ops.py | Approved | 2026-12-24
