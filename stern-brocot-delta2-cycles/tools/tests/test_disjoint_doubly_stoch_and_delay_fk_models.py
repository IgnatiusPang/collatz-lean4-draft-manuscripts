"""Dual-interpreter exact-oracle parity tests for `SB #699` and `SB #700`."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from itertools import product
import math
from pathlib import Path
from typing import Callable, Dict, Tuple
import unittest

from . import TOOLS_DIR
from collatz_cbr import HAS_SYMPY

if HAS_SYMPY:
    import sympy as sp

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_doubly_stoch_and_delay_fk_models.py"
_TWISTED4_L0: Tuple[Tuple[int, ...], ...] = (
    (2, 3, 1, 2),
    (1, 2, 3, 2),
    (3, 1, 2, 2),
    (2, 2, 2, 2),
)
_TWISTED4_D: Tuple[Fraction, ...] = (Fraction(1), Fraction(2), Fraction(3), Fraction(4))


def _g_pow_mod(p: int, k: int, m: int) -> int:
    return pow(2, (p - 1) * m, p ** k)


def _dlog_table(p: int, k: int) -> Dict[int, int]:
    return dict(map(lambda m: (_g_pow_mod(p, k, m), m), range(p ** (k - 1))))


def _pow2_dlog_map(p: int) -> Dict[int, int]:
    return dict(map(lambda j: (pow(2, j, p), j), range(p - 1)))


def _dst_idx_level(p: int, b: int, j: int, u_prime_val: int, dlog_tbl: Dict[int, int]) -> int:
    n_l = p ** (b - 1)
    dst = (p * ((pow(2, j, n_l) * u_prime_val) % n_l) + 1) % (p ** b)
    return (dlog_tbl[dst] + n_l - 1) % n_l


def _entry_geo_weight(p: int, d: int, n_l: int, w_e: Fraction, ku: int, dst_k: int, j: int) -> Fraction:
    exp = d * ((dst_k + n_l - (ku % n_l)) % n_l) + (d - 1 - j)
    return Fraction(p) * (Fraction(1) - w_e) * (w_e ** exp) / (Fraction(1) - (w_e ** (d * n_l)))


def _mod_p2_row_sum_a(p: int, w_e: Fraction, m: int, dlog2: Dict[int, int]) -> Fraction:
    d = p - 1
    c = pow(2, d * m, p * p) // p
    return Fraction(0) if c == 0 else Fraction(p) * (Fraction(1) - w_e) * (w_e ** (d - 1 - dlog2[c]))


def _mod_p2_row_sum(p: int, w_e: Fraction, r: int) -> Fraction:
    d, dlog2 = p - 1, _pow2_dlog_map(p)
    pref = Fraction(1) / (Fraction(1) - (w_e ** (d * p)))
    return pref * sum(
        map(lambda s: (w_e ** (d * s)) * _mod_p2_row_sum_a(p, w_e, (r + 1 + s) % p, dlog2), range(p)),
        Fraction(0),
    )


def _build_l_inf_cache(p: int, b: int, w_e: Fraction) -> Dict[Tuple[int, int], Fraction]:
    d, n_l, n_e = p - 1, p ** (b - 1), p ** (b - 2)
    dlog_b = _dlog_table(p, b)
    g_bm1 = tuple(map(lambda u: _g_pow_mod(p, b - 1, u), range(n_e)))
    dst_tbl = tuple(map(
        lambda u: tuple(map(lambda j: _dst_idx_level(p, b, j, g_bm1[u], dlog_b), range(d))),
        range(n_e),
    ))
    return dict(map(
        lambda ku_u: (
            ku_u,
            sum(map(lambda j: _entry_geo_weight(p, d, n_l, w_e, ku_u[0], dst_tbl[ku_u[1]][j], j), range(d)), Fraction(0)),
        ),
        product(range(n_l), range(n_e)),
    ))


def _build_l_unif(p: int, b: int, l_inf: Dict[Tuple[int, int], Fraction]) -> Tuple[Tuple[Fraction, ...], ...]:
    n_e = p ** (b - 2)
    return tuple(map(
        lambda u: tuple(map(
            lambda u_p: Fraction(1, p) * sum(map(lambda t: l_inf[(u + t * n_e, u_p)], range(p)), Fraction(0)),
            range(n_e),
        )),
        range(n_e),
    ))


def _build_p_unif_row(p: int, b: int, w_e: Fraction, l_unif: Tuple[Tuple[Fraction, ...], ...]) -> Tuple[Tuple[Fraction, ...], ...]:
    n_e = p ** (b - 2)
    rs = tuple(map(lambda r: _mod_p2_row_sum(p, w_e, r), range(p)))
    return tuple(map(lambda u: tuple(map(lambda u_p: l_unif[u][u_p] / rs[u % p], range(n_e))), range(n_e)))


def _rect_coarse_kernel(p: int, k: int, w_e: Fraction, a_k1: int, b_k: int) -> Fraction:
    d, pk = p - 1, p ** k
    dlog_k1, gk_b = _dlog_table(p, k + 1), _g_pow_mod(p, k, b_k)
    inv_s = Fraction(1) / _mod_p2_row_sum(p, w_e, a_k1 % p)
    inv_norm = Fraction(1) / (Fraction(1) - (w_e ** (d * pk)))
    return inv_s * sum(
        map(
            lambda j: Fraction(p) * (Fraction(1) - w_e) * inv_norm
            * (w_e ** (d * ((_dst_idx_level(p, k + 1, j, gk_b, dlog_k1) + pk - a_k1) % pk) + (d - 1 - j))),
            range(d),
        ),
        Fraction(0),
    )


def _apply_l_inf_lift(p: int, b: int, l_inf: Dict[Tuple[int, int], Fraction], u: int, t: int, f: Tuple[Fraction, ...]) -> Fraction:
    n_e = p ** (b - 2)
    return sum(map(lambda u_p: l_inf[(u + t * n_e, u_p)] * f[u_p], range(n_e)), Fraction(0))


def _apply_p_policy(p: int, b: int, rs: Tuple[Fraction, ...], l_inf: Dict[Tuple[int, int], Fraction], sigma: Callable[[int], int], f: Tuple[Fraction, ...]) -> Tuple[Fraction, ...]:
    return tuple(map(lambda u: _apply_l_inf_lift(p, b, l_inf, u, sigma(u), f) / rs[u % p], range(p ** (b - 2))))


def _apply_l_policy(p: int, b: int, l_inf: Dict[Tuple[int, int], Fraction], sigma: Callable[[int], int], f: Tuple[Fraction, ...]) -> Tuple[Fraction, ...]:
    return tuple(map(lambda u: _apply_l_inf_lift(p, b, l_inf, u, sigma(u), f), range(p ** (b - 2))))


def _det3(m: Tuple[Tuple[Fraction, ...], ...]) -> Fraction:
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def _solve_pf_3x3(l_mat: Tuple[Tuple[Fraction, ...], ...]) -> Tuple[Fraction, ...]:
    # Solve (L - I) v = 0 with v_0 + v_1 + v_2 = 3 via exact Cramer's rule.
    a = (
        (l_mat[0][0] - 1, l_mat[0][1], l_mat[0][2]),
        (l_mat[1][0], l_mat[1][1] - 1, l_mat[1][2]),
        (Fraction(1), Fraction(1), Fraction(1)),
    )
    rhs, da = (Fraction(0), Fraction(0), Fraction(3)), _det3(a)
    rep = lambda c: tuple(map(lambda r: tuple(map(lambda j: rhs[r] if j == c else a[r][j], range(3))), range(3)))
    return tuple(map(lambda c: _det3(rep(c)) / da, range(3)))


def _coarse_edge(p1: Callable[[int], int], p2: Callable[[int], int], m1: int, m2: int, mu: Tuple[Tuple[Fraction, ...], ...]) -> Tuple[Tuple[Fraction, ...], ...]:
    n = len(mu)
    return tuple(map(
        lambda a: tuple(map(
            lambda b: sum(map(lambda ij: mu[ij[0]][ij[1]] if p1(ij[0]) == a and p2(ij[1]) == b else Fraction(0), product(range(n), range(n))), Fraction(0)),
            range(m2),
        )),
        range(m1),
    ))


def _edge_kl_gen(mu: Tuple[Tuple[Fraction, ...], ...], nu: Tuple[Tuple[Fraction, ...], ...]) -> float:
    return sum(map(lambda ij: float(mu[ij[0]][ij[1]]) * math.log(float(mu[ij[0]][ij[1]] / nu[ij[0]][ij[1]])), product(range(len(mu)), range(len(mu[0])))))


def _pick_js_seq(p: int, b: int, u0: int, t_seq: Tuple[int, ...], s_pref: Tuple[int, ...]) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    mod, n_l = p ** b, p ** (b - 1)
    dlog2 = _pow2_dlog_map(p)
    def _step(acc: Tuple[int, Tuple[int, ...], Tuple[int, ...]], idx: int) -> Tuple[int, Tuple[int, ...], Tuple[int, ...]]:
        u_cur, js, ss = acc
        s0 = s_pref[idx]
        s_sel = next(filter(lambda s: ((((pow(2, (p - 1) * (s + 1), mod) * (u_cur + t_seq[idx] * n_l) - 1) % mod) // p) % p) != 0, range(s0, s0 + p)))
        g = pow(2, (p - 1) * (s_sel + 1), mod)
        w = ((g * (u_cur + t_seq[idx] * n_l) - 1) % mod) // p
        j = dlog2[w % p]
        return ((w * pow(2, -j, n_l)) % n_l, js + (j,), ss + (s_sel,))
    _, j_out, s_out = reduce(_step, range(len(t_seq)), (u0, (), ()))
    return (j_out, s_out)


def _simulate_delay_path(p: int, b: int, u0: int, t_seq: Tuple[int, ...], j_seq: Tuple[int, ...], s_seq: Tuple[int, ...]) -> Tuple[int, ...]:
    mod, n_l = p ** b, p ** (b - 1)
    def _step(acc: Tuple[int, ...], idx: int) -> Tuple[int, ...]:
        g = pow(2, (p - 1) * (s_seq[idx] + 1), mod)
        rhs = (g * (acc[-1] + t_seq[idx] * n_l) - 1) % mod
        u_next = ((rhs // p) * pow(2, -j_seq[idx], n_l)) % n_l
        if (p * (pow(2, j_seq[idx], mod) * u_next) + 1) % mod != (g * (acc[-1] + t_seq[idx] * n_l)) % mod:
            raise AssertionError(f"invalid step at idx={idx}")
        return acc + (u_next,)
    return reduce(_step, range(len(t_seq)), (u0,))


def _haar_moment(p: int, w_e: Fraction, beta: int) -> Fraction:
    return Fraction(1, p) * sum(map(lambda r: _mod_p2_row_sum(p, w_e, r) ** beta, range(p)), Fraction(0))


def _haar_moment_float(p: int, w_e: Fraction, beta: float) -> float:
    return sum(map(lambda r: float(_mod_p2_row_sum(p, w_e, r)) ** beta, range(p))) / float(p)


class TestDisjointDoublyStochAndDelayFKModels(unittest.TestCase):
    """Exact `Fraction` and SymPy parity oracles for `SB #699` and `SB #700`."""

    def test_sb699_log_sum_chain_rule_and_sb677_witness(self) -> None:
        a, b = (Fraction(2), Fraction(5), Fraction(1)), (Fraction(3), Fraction(4), Fraction(2))
        lhs = float(sum(a, Fraction(0))) * math.log(float(sum(a, Fraction(0)) / sum(b, Fraction(0))))
        rhs = sum(map(lambda i: float(a[i]) * math.log(float(a[i] / b[i])), range(3)))
        self.assertLessEqual(lhs, rhs + 1e-15)
        c = Fraction(7, 3)
        self.assertAlmostEqual(
            float(sum(map(lambda x: c * x, b), Fraction(0))) * math.log(float(c)),
            sum(map(lambda x: float(c * x) * math.log(float((c * x) / x)), b)),
            places=12,
        )

        # Twisted 4x4 kernel with exact Perron pair (rho = 8, v_i = 1/d_i, nu_i = d_i/4).
        l_mat = tuple(map(lambda i: tuple(map(lambda j: Fraction(_TWISTED4_L0[i][j]) * _TWISTED4_D[j] / _TWISTED4_D[i], range(4))), range(4)))
        rho = Fraction(8)
        v = tuple(map(lambda d: Fraction(1) / d, _TWISTED4_D))
        nu = tuple(map(lambda d: d / Fraction(4), _TWISTED4_D))
        pi = tuple(map(lambda i: nu[i] * v[i], range(4)))
        row_s = tuple(map(lambda i: sum(l_mat[i], Fraction(0)), range(4)))
        self.assertEqual(pi, (Fraction(1, 4),) * 4)
        tuple(map(lambda i: self.assertEqual(sum(map(lambda j: l_mat[i][j] * v[j], range(4)), Fraction(0)), rho * v[i]), range(4)))
        tuple(map(lambda j: self.assertEqual(sum(map(lambda i: nu[i] * l_mat[i][j], range(4)), Fraction(0)), rho * nu[j]), range(4)))
        mu = tuple(map(lambda i: tuple(map(lambda j: pi[i] * (l_mat[i][j] * v[j] / (rho * v[i])), range(4))), range(4)))
        nu_e = tuple(map(lambda i: tuple(map(lambda j: pi[i] * (l_mat[i][j] / row_s[i]), range(4))), range(4)))
        e_log_s = sum(map(lambda i: float(pi[i]) * math.log(float(row_s[i])), range(4)))

        p_coarse, p_fine = (lambda i: i // 2), (lambda i: i)
        d_cc = _edge_kl_gen(_coarse_edge(p_coarse, p_coarse, 2, 2, mu), _coarse_edge(p_coarse, p_coarse, 2, 2, nu_e)) - e_log_s
        d_fc = _edge_kl_gen(_coarse_edge(p_fine, p_coarse, 4, 2, mu), _coarse_edge(p_fine, p_coarse, 4, 2, nu_e)) - e_log_s
        d_ff = _edge_kl_gen(_coarse_edge(p_fine, p_fine, 4, 4, mu), _coarse_edge(p_fine, p_fine, 4, 4, nu_e)) - e_log_s
        self.assertLessEqual(d_cc, d_fc + 1e-12)
        self.assertLessEqual(d_fc, d_ff + 1e-12)
        self.assertAlmostEqual(d_ff, -math.log(float(rho)), places=12)
        self.assertAlmostEqual((d_fc - d_cc) + (d_ff - d_fc), d_ff - d_cc, places=12)
        # SB #677 zero-increment witness under P_raw (d_k = 0 identically).
        self.assertEqual(
            (
                _edge_kl_gen(_coarse_edge(p_coarse, p_coarse, 2, 2, nu_e), _coarse_edge(p_coarse, p_coarse, 2, 2, nu_e)),
                _edge_kl_gen(_coarse_edge(p_fine, p_coarse, 4, 2, nu_e), _coarse_edge(p_fine, p_coarse, 4, 2, nu_e)),
                _edge_kl_gen(_coarse_edge(p_fine, p_fine, 4, 4, nu_e), _coarse_edge(p_fine, p_fine, 4, 4, nu_e)),
            ),
            (0.0, 0.0, 0.0),
        )

    def test_sb699_doubly_stoch_marginals_and_pf_p3_alpha1(self) -> None:
        configs = ((3, 3, Fraction(1, 2)), (3, 4, Fraction(1, 2)), (3, 3, Fraction(1, 4)), (5, 3, Fraction(1, 2)))
        def _check_cfg(cfg: Tuple[int, int, Fraction]) -> None:
            p, b, w_e = cfg
            n_e = p ** (b - 2)
            l_unif = _build_l_unif(p, b, _build_l_inf_cache(p, b, w_e))
            p_unif = _build_p_unif_row(p, b, w_e, l_unif)
            rs = tuple(map(lambda r: _mod_p2_row_sum(p, w_e, r), range(p)))
            tuple(map(lambda u: self.assertEqual(sum(p_unif[u], Fraction(0)), Fraction(1)), range(n_e)))
            tuple(map(lambda u_p: self.assertEqual(sum(map(lambda u: p_unif[u][u_p], range(n_e)), Fraction(0)), Fraction(1)), range(n_e)))
            tuple(map(
                lambda ru: self.assertEqual(
                    sum(map(lambda u: l_unif[u][ru[1]] if u % p == ru[0] else Fraction(0), range(n_e)), Fraction(0)),
                    rs[ru[0]] / p,
                ),
                product(range(p), range(n_e)),
            ))
        tuple(map(_check_cfg, configs))

        l_unif_331 = _build_l_unif(3, 3, _build_l_inf_cache(3, 3, Fraction(1, 2)))
        v_unif = _solve_pf_3x3(l_unif_331)
        tuple(map(lambda u: self.assertEqual(sum(map(lambda u_p: l_unif_331[u][u_p] * v_unif[u_p], range(3)), Fraction(0)), v_unif[u]), range(3)))
        pi_unif = tuple(map(lambda u: Fraction(1, 3) * v_unif[u], range(3)))
        self.assertEqual(pi_unif, (Fraction(8, 21), Fraction(11, 21), Fraction(2, 21)))
        self.assertEqual(sum(pi_unif, Fraction(0)), Fraction(1))

    def test_sb699_rect_coarse_kernel_policy_indep_and_b_invariance(self) -> None:
        p, k, w_e = 3, 2, Fraction(1, 2)
        rs = tuple(map(lambda r: _mod_p2_row_sum(p, w_e, r), range(p)))
        closed = tuple(map(lambda ab: _rect_coarse_kernel(p, k, w_e, ab[0], ab[1]), product(range(p ** k), range(p ** (k - 1)))))
        tuple(map(lambda a: self.assertEqual(sum(map(lambda b_k: _rect_coarse_kernel(p, k, w_e, a, b_k), range(3)), Fraction(0)), Fraction(1)), range(9)))

        def _check_level(b: int) -> None:
            n_e = p ** (b - 2)
            l_inf = _build_l_inf_cache(p, b, w_e)
            l_unif = _build_l_unif(p, b, l_inf)
            eval_sig = lambda u, b_k, s: (Fraction(1) / rs[u % p]) * sum(map(lambda u_p: l_inf[(u + s * n_e, u_p)] if u_p % p == b_k else Fraction(0), range(n_e)), Fraction(0))
            eval_unif = lambda u, b_k: (Fraction(1) / rs[u % p]) * sum(map(lambda u_p: l_unif[u][u_p] if u_p % p == b_k else Fraction(0), range(n_e)), Fraction(0))
            pairs = tuple(product(range(min(n_e, 18)), range(3)))
            tuple(map(lambda ub: self.assertEqual(eval_sig(ub[0], ub[1], 0), closed[(ub[0] % 9) * 3 + ub[1]]), pairs))
            tuple(map(lambda ub: self.assertEqual(eval_sig(ub[0], ub[1], p - 1), closed[(ub[0] % 9) * 3 + ub[1]]), pairs))
            tuple(map(lambda ub: self.assertEqual(eval_unif(ub[0], ub[1]), closed[(ub[0] % 9) * 3 + ub[1]]), pairs))
        tuple(map(_check_level, (4, 5)))

        l_inf_3, l_inf_4 = _build_l_inf_cache(3, 3, w_e), _build_l_inf_cache(3, 4, w_e)
        tuple(map(
            lambda r: self.assertEqual(
                sum(map(lambda u_p: l_inf_3[(r, u_p)], range(3)), Fraction(0)),
                sum(map(lambda u_p: l_inf_4[(r, u_p)], range(9)), Fraction(0)),
            ),
            range(3),
        ))

    def test_sb700_delayed_control_shift_and_p5_wrong_sign_falsification(self) -> None:
        cases = (
            (3, 3, 1, 1, (1,), (0,), (0,)),
            (3, 4, 4, 2, (2, 1), (0, 2), (1, 0)),
            (3, 5, 1, 1, (1, 2, 0), (0, 2, 1), (0, 1, 0)),
            (5, 3, 1, 2, (2,), (0,), (0,)),
            (5, 4, 6, 3, (3, 1), (0, 4), (0, 1)),
        )
        def _check_case(c: Tuple[int, int, int, int, Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]) -> None:
            p, b, u0, t0, t_a, t_b, s_pref = c
            j_seq, s_seq = _pick_js_seq(p, b, u0, t_b, s_pref)
            self.assertEqual((t_a[0], t_b[0], len(j_seq)), (t0, 0, b - 2))
            path_a = _simulate_delay_path(p, b, u0, t_a, j_seq, s_seq)
            path_b = _simulate_delay_path(p, b, u0, t_b, j_seq, s_seq)
            p2 = p * p
            tuple(map(lambda m: self.assertEqual(path_a[m] % p2, path_b[m] % p2), range(b - 2)))
            sum_j = sum(j_seq)
            s_net = sum(map(lambda idx: (p - 1) * (s_seq[idx] + 1) - j_seq[idx], range(b - 2)))
            self.assertEqual((pow(2, sum_j, p2) * (path_a[b - 2] - path_b[b - 2])) % p2, (t0 * p) % p2)
            self.assertEqual(path_a[b - 2] % p2, (path_b[b - 2] + t0 * p * pow(2, -sum_j, p2)) % p2)
            self.assertEqual(path_a[b - 2] % p2, (path_b[b - 2] + t0 * p * pow(2, s_net, p2)) % p2)
        tuple(map(_check_case, cases))

        # Wrong sign 2^{+sum j_l} fails on p = 5, B = 3, j_0 = 3, t_0 = 2.
        j5, s5 = _pick_js_seq(5, 3, 1, (0,), (0,))
        self.assertNotEqual(pow(2, j5[0], 5), pow(2, -j5[0], 5))
        pa = _simulate_delay_path(5, 3, 1, (2,), j5, s5)
        pb = _simulate_delay_path(5, 3, 1, (0,), j5, s5)
        self.assertEqual(pa[1] % 25, (pb[1] + 2 * 5 * pow(2, -j5[0], 25)) % 25)
        self.assertNotEqual(pa[1] % 25, (pb[1] + 2 * 5 * pow(2, j5[0], 25)) % 25)

    def test_sb700_cb_policy_indep_bellman_degeneracy_and_z_invariance(self) -> None:
        p, b, w_e = 3, 4, Fraction(1, 2)
        n_e = p ** (b - 2)
        l_inf = _build_l_inf_cache(p, b, w_e)
        rs = tuple(map(lambda r: _mod_p2_row_sum(p, w_e, r), range(p)))
        sig1, sig2 = (lambda u: u % p), (lambda u: (2 * u + 1) % p)

        def _cb(sig: Callable[[int], int], u0: int, t0: int, r: int) -> Fraction:
            f0 = tuple(map(lambda u: Fraction(1) if u % p == r else Fraction(0), range(n_e)))
            return _apply_l_inf_lift(p, b, l_inf, u0, t0, _apply_p_policy(p, b, rs, l_inf, sig, f0)) / rs[u0 % p]
        tuple(map(lambda utr: self.assertEqual(_cb(sig1, utr[0], utr[1], utr[2]), _cb(sig2, utr[0], utr[1], utr[2])), product(range(n_e), range(p), range(p))))

        v0 = tuple(map(lambda _u: Fraction(1), range(n_e)))
        v1 = tuple(map(lambda u: _apply_l_inf_lift(p, b, l_inf, u, 0, v0), range(n_e)))
        v2 = tuple(map(lambda u: _apply_l_inf_lift(p, b, l_inf, u, 0, v1), range(n_e)))
        tuple(map(lambda ut: self.assertEqual(_apply_l_inf_lift(p, b, l_inf, ut[0], ut[1], v0), v1[ut[0]]), product(range(n_e), range(p))))
        tuple(map(lambda ut: self.assertEqual(_apply_l_inf_lift(p, b, l_inf, ut[0], ut[1], v1), v2[ut[0]]), product(range(n_e), range(p))))
        self.assertTrue(any(map(lambda ut: _apply_l_inf_lift(p, b, l_inf, ut[0], ut[1], v2) != _apply_l_inf_lift(p, b, l_inf, ut[0], 0, v2), product(range(n_e), range(1, p)))))

        f_l1 = _apply_l_policy(p, b, l_inf, sig2, v0)
        tuple(map(lambda ut: self.assertEqual(_apply_l_inf_lift(p, b, l_inf, ut[0], ut[1], f_l1), _apply_l_inf_lift(p, b, l_inf, ut[0], 0, f_l1)), product(range(n_e), range(p))))

    def test_sb700_tilted_left_eigenvector_moments_and_strict_convexity(self) -> None:
        configs = (
            (3, 3, Fraction(1, 2), Fraction(9, 7)),
            (3, 4, Fraction(1, 2), Fraction(9, 7)),
            (3, 3, Fraction(1, 4), Fraction(13, 7)),
            (5, 3, Fraction(1, 2), _haar_moment(5, Fraction(1, 2), 2)),
        )
        def _check_tilt(cfg: Tuple[int, int, Fraction, Fraction]) -> None:
            p, b, w_e, expected_m2 = cfg
            n_e = p ** (b - 2)
            p_unif = _build_p_unif_row(p, b, w_e, _build_l_unif(p, b, _build_l_inf_cache(p, b, w_e)))
            rs = tuple(map(lambda r: _mod_p2_row_sum(p, w_e, r), range(p)))
            expected = (Fraction(1), Fraction(1), expected_m2)
            def _check_beta(beta: int) -> None:
                self.assertEqual(_haar_moment(p, w_e, beta), expected[beta])
                tuple(map(lambda u_p: self.assertEqual(sum(map(lambda u: (rs[u % p] ** beta) * p_unif[u][u_p], range(n_e)), Fraction(0)), expected[beta]), range(n_e)))
            tuple(map(_check_beta, (0, 1, 2)))
            m_half = _haar_moment_float(p, w_e, 0.5)
            self.assertLess(m_half, 1.0)
            self.assertLess(math.log(m_half), 0.0)
        tuple(map(_check_tilt, configs))

        if HAS_SYMPY:
            s31 = (sp.Rational(8, 7), sp.Rational(11, 7), sp.Rational(2, 7))
            s32 = (sp.Rational(64, 91), sp.Rational(205, 91), sp.Rational(4, 91))
            self.assertEqual(sp.simplify(sum(map(lambda x: x ** 2, s31), sp.Integer(0)) / 3 - sp.Rational(9, 7)), 0)
            self.assertEqual(sp.simplify(sum(map(lambda x: x ** 2, s32), sp.Integer(0)) / 3 - sp.Rational(13, 7)), 0)

    def test_sb699_700_ast_hygiene_no_loops_comps_and_apaf(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertLess(len(src.splitlines()), 450)
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        nodes = tuple(ast.walk(ast.parse(src, filename=str(_SELF_PATH))))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, ast.ClassDef) and n.name.endswith("Analyzer"), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, ast.Import) and any(map(lambda a: a.name == "mpmath", n.names)), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, ast.ImportFrom) and n.module == "mpmath", nodes)), ())


# APAF Bioinformatics | test_disjoint_doubly_stoch_and_delay_fk_models.py | Approved | 2026-12-27
