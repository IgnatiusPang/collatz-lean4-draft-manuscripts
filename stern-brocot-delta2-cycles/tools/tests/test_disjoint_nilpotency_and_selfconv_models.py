"""Dual-interpreter exact-oracle parity tests for `SB #701` and `SB #702`."""

from __future__ import annotations

import ast
import cmath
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

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_nilpotency_and_selfconv_models.py"
_FracMat = Tuple[Tuple[Fraction, ...], ...]
_FracVec = Tuple[Fraction, ...]
_TWISTED3_L0: Tuple[Tuple[int, ...], ...] = ((2, 1, 3), (1, 3, 2), (3, 2, 1))
_TWISTED3_D: _FracVec = (Fraction(1), Fraction(2), Fraction(4))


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


def _build_p_unif_row(p: int, b: int, w_e: Fraction) -> _FracMat:
    d, n_l, n_e = p - 1, p ** (b - 1), p ** (b - 2)
    dlog_b = _dlog_table(p, b)
    g_bm1 = tuple(map(lambda u: _g_pow_mod(p, b - 1, u), range(n_e)))
    dst_tbl = tuple(map(
        lambda u: tuple(map(lambda j: _dst_idx_level(p, b, j, g_bm1[u], dlog_b), range(d))),
        range(n_e),
    ))
    l_inf = lambda ku, u_p: sum(
        map(lambda j: _entry_geo_weight(p, d, n_l, w_e, ku, dst_tbl[u_p][j], j), range(d)),
        Fraction(0),
    )
    rs = tuple(map(lambda r: _mod_p2_row_sum(p, w_e, r), range(p)))
    return tuple(map(
        lambda u: tuple(map(
            lambda u_p: (Fraction(1, p) * sum(map(lambda t: l_inf(u + t * n_e, u_p), range(p)), Fraction(0))) / rs[u % p],
            range(n_e),
        )),
        range(n_e),
    ))


def _mat_eye(n: int) -> _FracMat:
    return tuple(map(lambda i: tuple(map(lambda j: Fraction(1) if i == j else Fraction(0), range(n))), range(n)))


def _mat_mul(a: _FracMat, b: _FracMat) -> _FracMat:
    n = len(a)
    return tuple(map(
        lambda i: tuple(map(lambda j: sum(map(lambda k: a[i][k] * b[k][j], range(n)), Fraction(0)), range(n))),
        range(n),
    ))


def _mat_sub(a: _FracMat, b: _FracMat) -> _FracMat:
    n = len(a)
    return tuple(map(lambda i: tuple(map(lambda j: a[i][j] - b[i][j], range(n))), range(n)))


def _mat_scale(c: Fraction, a: _FracMat) -> _FracMat:
    return tuple(map(lambda row: tuple(map(lambda x: c * x, row)), a))


def _mat_pow(a: _FracMat, m: int) -> _FracMat:
    return reduce(lambda acc, _: _mat_mul(acc, a), range(m), _mat_eye(len(a)))


def _mat_trace(a: _FracMat) -> Fraction:
    return sum(map(lambda i: a[i][i], range(len(a))), Fraction(0))


def _mat_vec(a: _FracMat, v: _FracVec) -> _FracVec:
    return tuple(map(lambda row: sum(map(lambda ij: ij[0] * ij[1], zip(row, v)), Fraction(0)), a))


def _faddeev_leverrier_charpoly(a: _FracMat) -> Tuple[Fraction, ...]:
    """Return monic charpoly coeffs `(c_n, c_{n-1}, ..., c_0)` for `det(zI - A)`."""
    n = len(a)
    eye = _mat_eye(n)
    def _step(acc: Tuple[_FracMat, Tuple[Fraction, ...]], k: int) -> Tuple[_FracMat, Tuple[Fraction, ...]]:
        m_prev, coeffs = acc
        b_k = _mat_mul(a, m_prev)
        c_k = -_mat_trace(b_k) / Fraction(k)
        return (_mat_sub(b_k, _mat_scale(-c_k, eye)), coeffs + (c_k,))
    _, coeffs = reduce(_step, range(1, n + 1), (eye, (Fraction(1),)))
    return coeffs


def _sb677_weight(c: Fraction, t: int, d: int) -> Fraction:
    if d == 0:
        return c if t == 0 else (Fraction(3) - c) / Fraction(2)
    return Fraction(1)


def _det3(m: _FracMat) -> Fraction:
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def _solve_stationary_3x3(p_mat: _FracMat) -> _FracVec:
    # Solve (P^T - I) mu = 0 with sum mu = 1 via exact Cramer's rule.
    a: _FracMat = (
        (p_mat[0][0] - 1, p_mat[1][0], p_mat[2][0]),
        (p_mat[0][1], p_mat[1][1] - 1, p_mat[2][1]),
        (Fraction(1), Fraction(1), Fraction(1)),
    )
    rhs, da = (Fraction(0), Fraction(0), Fraction(1)), _det3(a)
    rep = lambda c: tuple(map(lambda r: tuple(map(lambda j: rhs[r] if j == c else a[r][j], range(3))), range(3)))
    return tuple(map(lambda c: _det3(rep(c)) / da, range(3)))


def _mult_order(a: int, mod: int) -> int:
    return next(filter(lambda k: pow(a, k, mod) == 1, range(1, mod + 1)))


def _geom_mod_weights(q: Fraction, order: int) -> Tuple[Fraction, ...]:
    denom = Fraction(1) - (q ** order)
    return tuple(map(lambda r: (Fraction(1) - q) * (q ** r) / denom, range(order)))


def _syracuse_nu(p: int, m: int, q: Fraction) -> Dict[int, Fraction]:
    """Exact `Fraction` Syracuse measure `nu_M` on `ZMod(p^M)` via geometric-order folding."""
    if m == 1:
        ord1 = _mult_order(2, p)
        inv2 = pow(2, -1, p)
        gw = _geom_mod_weights(q, ord1)
        out = dict(map(lambda z: (z, Fraction(0)), range(p)))
        return reduce(
            lambda acc, r: {**acc, pow(inv2, r + 1, p): acc[pow(inv2, r + 1, p)] + gw[r]},
            range(ord1),
            out,
        )
    mod = p ** m
    ord_m = _mult_order(2, mod)
    inv2 = pow(2, -1, mod)
    gw = _geom_mod_weights(q, ord_m)
    prev = _syracuse_nu(p, m - 1, q)
    def _accum(acc: Dict[int, Fraction], ru: Tuple[int, int]) -> Dict[int, Fraction]:
        r, u = ru
        w = gw[r] * prev[u]
        if w == 0:
            return acc
        z = (pow(inv2, r + 1, mod) * (1 + p * u)) % mod
        return {**acc, z: acc[z] + w}
    init = dict(map(lambda z: (z, Fraction(0)), range(mod)))
    return reduce(_accum, product(range(ord_m), range(p ** (m - 1))), init)


def _add_conv(mod: int, mu: Dict[int, Fraction], nu: Dict[int, Fraction]) -> Dict[int, Fraction]:
    return dict(map(
        lambda z: (z, sum(map(lambda x: mu[x] * nu[(z - x) % mod], range(mod)), Fraction(0))),
        range(mod),
    ))


def _add_push(mod_out: int, mu: Dict[int, Fraction]) -> Dict[int, Fraction]:
    return dict(map(
        lambda h: (h, sum(map(lambda kv: kv[1] if kv[0] % mod_out == h else Fraction(0), mu.items()), Fraction(0))),
        range(mod_out),
    ))


def _units_mod(p: int, m: int) -> Tuple[int, ...]:
    return tuple(filter(lambda u: u % p != 0, range(p ** m)))


def _mul_conv_u(p: int, m: int, mu: Dict[int, Fraction], nu: Dict[int, Fraction]) -> Dict[int, Fraction]:
    mod = p ** m
    units = _units_mod(p, m)
    return dict(map(
        lambda z: (z, sum(map(lambda x: mu[x] * nu[(pow(x, -1, mod) * z) % mod], units), Fraction(0))),
        units,
    ))


def _mul_push_u(p: int, m_out: int, mu: Dict[int, Fraction]) -> Dict[int, Fraction]:
    mod_out = p ** m_out
    return dict(map(
        lambda h: (h, sum(map(lambda kv: kv[1] if kv[0] % mod_out == h else Fraction(0), mu.items()), Fraction(0))),
        _units_mod(p, m_out),
    ))


def _dirichlet_dlog_pow2(p: int, m: int) -> Dict[int, int]:
    """Discrete log table for odd prime powers `p = 3` where `2` generates `(Z/3^m Z)*`."""
    mod, phi = p ** m, (p - 1) * (p ** (m - 1))
    return dict(map(lambda e: (pow(2, e, mod), e), range(phi)))


class TestDisjointNilpotencyAndSelfConvModels(unittest.TestCase):
    """Exact `Fraction` and SymPy parity oracles for `SB #701` and `SB #702`."""

    def test_sb701_twisted_rank1_collapse_charpoly_trace_and_fredholm(self) -> None:
        configs = (
            (3, 3, Fraction(1, 2), (Fraction(3), Fraction(5), Fraction(7))),
            (3, 4, Fraction(1, 2), (Fraction(2, 3), Fraction(5, 4), Fraction(7, 5))),
            (5, 3, Fraction(1, 2), (Fraction(2), Fraction(3), Fraction(5), Fraction(7), Fraction(11))),
        )
        def _check_cfg(cfg: Tuple[int, int, Fraction, _FracVec]) -> None:
            p, b, w_e, w_arb = cfg
            n_e = p ** (b - 2)
            p_unif = _build_p_unif_row(p, b, w_e)
            s_vec = tuple(map(lambda r: _mod_p2_row_sum(p, w_e, r), range(p)))
            weights = (
                (Fraction(1),) * p,
                s_vec,
                tuple(map(lambda x: x * x, s_vec)),
                w_arb,
            )
            def _check_weight(w: _FracVec) -> None:
                mu = sum(w, Fraction(0)) / Fraction(p)
                m_mat = tuple(map(lambda u: tuple(map(lambda u_p: w[u % p] * p_unif[u][u_p], range(n_e))), range(n_e)))
                # Exact left eigenvector: 1^T M_w = mu_w 1^T.
                tuple(map(lambda u_p: self.assertEqual(sum(map(lambda u: m_mat[u][u_p], range(n_e)), Fraction(0)), mu), range(n_e)))
                m_pow = _mat_pow(m_mat, b - 2)
                mu_pow = mu ** (b - 2)
                v_w = tuple(map(lambda u: Fraction(n_e) / mu_pow * m_pow[u][0], range(n_e)))
                tuple(map(lambda x: self.assertGreater(x, Fraction(0)), v_w))
                self.assertEqual(sum(v_w, Fraction(0)) / Fraction(n_e), Fraction(1))
                self.assertEqual(_mat_vec(m_mat, v_w), tuple(map(lambda x: mu * x, v_w)))
                # Exact (B - 2)-step rank-1 collapse and annihilation.
                tuple(map(
                    lambda uv: self.assertEqual(m_pow[uv[0]][uv[1]], mu_pow * v_w[uv[0]] / Fraction(n_e)),
                    product(range(n_e), range(n_e)),
                ))
                zero_m = tuple(map(lambda _i: (Fraction(0),) * n_e, range(n_e)))
                diff_m = _mat_sub(m_mat, _mat_scale(mu, _mat_eye(n_e)))
                self.assertEqual(_mat_mul(diff_m, m_pow), zero_m)
                self.assertEqual(_mat_mul(m_pow, diff_m), zero_m)
                # Exact trace power identities and Faddeev-LeVerrier charpoly.
                tuple(map(lambda m: self.assertEqual(_mat_trace(_mat_pow(m_mat, m)), mu ** m), (1, 2, 3, 4)))
                expected_cp = (Fraction(1), -mu) + (Fraction(0),) * (n_e - 1)
                cp = _faddeev_leverrier_charpoly(m_mat)
                self.assertEqual(cp, expected_cp)
                # Exact Fredholm determinant det(I - z M_w) = 1 - mu_w z via charpoly eval.
                z_pts = (Fraction(0), Fraction(1, 3), Fraction(-2, 5))
                fred_eval = lambda z: sum(map(lambda k: cp[k] * (z ** k), range(n_e + 1)), Fraction(0))
                tuple(map(lambda z: self.assertEqual(fred_eval(z), Fraction(1) - mu * z), z_pts))
                if HAS_SYMPY and (p, b) == (3, 3):
                    z_sym = sp.Symbol("z")
                    m_sp = sp.Matrix(tuple(map(lambda row: tuple(map(lambda x: sp.Rational(x.numerator, x.denominator), row)), m_mat)))
                    mu_sp = sp.Rational(mu.numerator, mu.denominator)
                    self.assertEqual(sp.expand((sp.eye(n_e) - z_sym * m_sp).det() - (1 - mu_sp * z_sym)), 0)
            tuple(map(_check_weight, weights))
        tuple(map(_check_cfg, configs))

    def test_sb701_sb677_det1_contrast_and_untilted_dv_jensen(self) -> None:
        c = Fraction(1, 100)
        p_mat: _FracMat = tuple(map(
            lambda u: tuple(map(lambda u_p: Fraction(1, 3) if u_p % 3 == u // 3 else Fraction(0), range(9))),
            range(9),
        ))
        l_mat: _FracMat = tuple(map(
            lambda u: tuple(map(lambda u_p: Fraction(1, 3) * _sb677_weight(c, u_p // 3, u // 3) if u_p % 3 == u // 3 else Fraction(0), range(9))),
            range(9),
        ))
        tuple(map(lambda u: self.assertEqual(sum(p_mat[u], Fraction(0)), Fraction(1)), range(9)))
        tuple(map(lambda u_p: self.assertEqual(sum(map(lambda u: p_mat[u][u_p], range(9)), Fraction(0)), Fraction(1)), range(9)))
        tuple(map(lambda u: self.assertEqual(sum(l_mat[u], Fraction(0)), Fraction(1)), range(9)))
        p_sq = _mat_pow(p_mat, 2)
        l_sq = _mat_pow(l_mat, 2)
        tuple(map(lambda uv: self.assertEqual(p_sq[uv[0]][uv[1]], Fraction(1, 9)), product(range(9), range(9))))
        self.assertEqual((l_sq[0][0], l_sq[0][1], l_sq[3][0], l_sq[3][1]),
                         (c * c / 9, (Fraction(3) - c) / 18, c / 9, Fraction(1, 9)))
        minor = l_sq[0][0] * l_sq[3][1] - l_sq[0][1] * l_sq[3][0]
        self.assertEqual(minor, -c * (Fraction(1) - c) / 54)
        self.assertEqual(minor, Fraction(-11, 60000))
        self.assertNotEqual(minor, Fraction(0))

        # Exact untilted-policy stationary DV/Jensen bound log rho >= E_mu[log S] on 3x3 cyclic kernel.
        l_tw: _FracMat = tuple(map(
            lambda i: tuple(map(lambda j: Fraction(_TWISTED3_L0[i][j]) * _TWISTED3_D[j] / _TWISTED3_D[i], range(3))),
            range(3),
        ))
        rho = Fraction(6)
        v_r = tuple(map(lambda d: Fraction(1) / d, _TWISTED3_D))
        tuple(map(lambda i: self.assertEqual(_mat_vec(l_tw, v_r)[i], rho * v_r[i]), range(3)))
        s_row = tuple(map(lambda i: sum(l_tw[i], Fraction(0)), range(3)))
        p_row: _FracMat = tuple(map(lambda i: tuple(map(lambda j: l_tw[i][j] / s_row[i], range(3))), range(3)))
        mu_stat = _solve_stationary_3x3(p_row)
        self.assertEqual(sum(mu_stat, Fraction(0)), Fraction(1))
        tuple(map(lambda j: self.assertEqual(sum(map(lambda i: mu_stat[i] * p_row[i][j], range(3)), Fraction(0)), mu_stat[j]), range(3)))
        e_log_s = sum(map(lambda i: float(mu_stat[i]) * math.log(float(s_row[i])), range(3)))
        self.assertGreaterEqual(math.log(float(rho)) + 1e-15, e_log_s)

    def test_sb702_syracuse_measure_commutation_mod3_law_and_bounds(self) -> None:
        configs = tuple(product(((3, 2), (3, 3), (5, 2)), (Fraction(1, 2), Fraction(1, 4))))
        def _check_cfg(cfg: Tuple[Tuple[int, int], Fraction]) -> None:
            (p, m), q = cfg
            mod = p ** m
            nu = _syracuse_nu(p, m, q)
            # Unit support and total mass 1.
            self.assertEqual(sum(nu.values(), Fraction(0)), Fraction(1))
            tuple(map(lambda kv: self.assertEqual(kv[1], Fraction(0)) if kv[0] % p == 0 else self.assertGreaterEqual(kv[1], Fraction(0)), nu.items()))
            # Exact projectivity down to level m - 1 and level 1.
            nu_prev = _syracuse_nu(p, m - 1, q)
            self.assertEqual(_add_push(p ** (m - 1), nu), nu_prev)
            nu1 = _syracuse_nu(p, 1, q)
            self.assertEqual(_add_push(p, nu), nu1)
            # Exact additive & multiplicative convolution-projection commutation.
            add_sq = _add_conv(mod, nu, nu)
            self.assertEqual(_add_push(p, add_sq), _add_conv(p, nu1, nu1))
            units = _units_mod(p, m)
            nu_u = dict(map(lambda u: (u, nu[u]), units))
            mul_sq = _mul_conv_u(p, m, nu_u, nu_u)
            nu_prev_u = dict(map(lambda u: (u, nu_prev[u]), _units_mod(p, m - 1)))
            self.assertEqual(_mul_push_u(p, m - 1, mul_sq), _mul_conv_u(p, m - 1, nu_prev_u, nu_prev_u))
            # Exact self-convolution energy = autocorrelation energy.
            nu_neg = dict(map(lambda z: (z, nu[(-z) % mod]), range(mod)))
            self.assertEqual(
                sum(map(lambda x: x * x, add_sq.values()), Fraction(0)),
                sum(map(lambda x: x * x, _add_conv(mod, nu, nu_neg).values()), Fraction(0)),
            )
            nu_inv = dict(map(lambda u: (u, nu_u[pow(u, -1, mod)]), units))
            self.assertEqual(
                sum(map(lambda x: x * x, mul_sq.values()), Fraction(0)),
                sum(map(lambda x: x * x, _mul_conv_u(p, m, nu_u, nu_inv).values()), Fraction(0)),
            )
            # Extremal monotonicity (additive and multiplicative).
            self.assertLessEqual(min(nu.values()), min(add_sq.values()))
            self.assertLessEqual(max(add_sq.values()), max(nu.values()))
            self.assertLessEqual(min(nu_u.values()), min(mul_sq.values()))
            self.assertLessEqual(max(mul_sq.values()), max(nu_u.values()))
            # Exact (p - 2) * p^(M - 1) * min_u^2 additive unit lower bound.
            min_u = min(nu_u.values())
            lb = Fraction((p - 2) * (p ** (m - 1))) * min_u * min_u
            tuple(map(lambda s: self.assertLessEqual(lb, add_sq[s]), range(mod)))
            # Pole-image lower bounds at 2 x_*, x_*, x_*^2.
            x_star = pow(2 - p, -1, mod)
            self.assertEqual((2 * x_star) % mod, (1 + p * x_star) % mod)
            half_x = (pow(2, -1, mod) * x_star) % mod
            self.assertLessEqual(nu[x_star] ** 2, add_sq[(2 * x_star) % mod])
            self.assertLessEqual(nu[half_x] ** 2, add_sq[x_star])
            self.assertLessEqual(nu_u[x_star] ** 2, mul_sq[(x_star * x_star) % mod])
        tuple(map(_check_cfg, configs))

        # Exact M-independent p = 3 mod-3 additive law (2q, 1, q^2) / (1 + q)^2.
        law_half = {0: Fraction(4, 9), 1: Fraction(4, 9), 2: Fraction(1, 9)}
        law_qtr = {0: Fraction(8, 25), 1: Fraction(16, 25), 2: Fraction(1, 25)}
        self.assertEqual(sum(law_half.values(), Fraction(0)), Fraction(1))
        self.assertEqual(sum(law_qtr.values(), Fraction(0)), Fraction(1))
        tuple(map(lambda m: self.assertEqual(_add_push(3, _add_conv(3 ** m, _syracuse_nu(3, m, Fraction(1, 2)), _syracuse_nu(3, m, Fraction(1, 2)))), law_half), (1, 2, 3)))
        tuple(map(lambda m: self.assertEqual(_add_push(3, _add_conv(3 ** m, _syracuse_nu(3, m, Fraction(1, 4)), _syracuse_nu(3, m, Fraction(1, 4)))), law_qtr), (1, 2, 3)))

    def test_sb702_dirichlet_char_factorisation_and_garsia_entropy(self) -> None:
        def _check_level(mq: Tuple[int, Fraction]) -> None:
            m, q = mq
            mod, phi = 3 ** m, 2 * (3 ** (m - 1))
            units = _units_mod(3, m)
            dlog = _dirichlet_dlog_pow2(3, m)
            nu_m = _syracuse_nu(3, m, q)
            nu_prev = _syracuse_nu(3, m - 1, q)
            units_prev = _units_mod(3, m - 1)
            qf = float(q)
            def _check_char(t: int) -> None:
                chi = lambda u: cmath.exp(2j * math.pi * t * dlog[u] / phi)
                lhs = sum(map(lambda z: float(nu_m[z]) * chi(z), units))
                chi2_inv = chi(2) ** (-1)
                pref = (1.0 - qf) * chi2_inv / (1.0 - qf * chi2_inv)
                expect_step = sum(map(lambda u: float(nu_prev[u]) * chi((1 + 3 * u) % mod), units_prev))
                self.assertLess(abs(lhs - pref * expect_step), 1e-13)
            tuple(map(_check_char, range(phi)))
        tuple(map(_check_level, product((2, 3), (Fraction(1, 2), Fraction(1, 4)))))

        # Exact Garsia geometric-step entropy identity H(Geom(1 - q)) and alpha bridge.
        def _check_entropy(alpha: float) -> None:
            q = 2.0 ** (-alpha)
            closed = (-(1.0 - q) * math.log(1.0 - q) - q * math.log(q)) / (1.0 - q)
            alpha_form = (q * (alpha * math.log(2.0))) / (1.0 - q) - math.log(1.0 - q)
            series = sum(map(lambda k: -((1.0 - q) * (q ** k)) * math.log((1.0 - q) * (q ** k)), range(200)))
            self.assertAlmostEqual(closed, alpha_form, places=14)
            self.assertAlmostEqual(closed, series, places=13)
        tuple(map(_check_entropy, (1.0, 2.0)))

    def test_sb701_702_ast_hygiene_no_loops_comps_and_apaf(self) -> None:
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


# APAF Bioinformatics | test_disjoint_nilpotency_and_selfconv_models.py | Approved | 2026-12-27
