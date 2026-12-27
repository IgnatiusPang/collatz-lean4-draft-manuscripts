"""Dual-interpreter exact-oracle parity tests for `SB #703`, `SB #704`, `SB #705`, and `PT #303`."""

from __future__ import annotations

import ast
from decimal import Decimal, getcontext
from fractions import Fraction
from functools import reduce
from itertools import product
import math
from pathlib import Path
from typing import Callable, Dict, Tuple
import unittest

from . import TOOLS_DIR

getcontext().prec = 40

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_carry_split_and_rstep_dv_models.py"
_FracMat = Tuple[Tuple[Fraction, ...], ...]
_FracVec = Tuple[Fraction, ...]


def _dlog_pow2_mod(p: int, k: int) -> Dict[int, int]:
    return dict(map(lambda m: (pow(2, (p - 1) * m, p ** k), m), range(p ** (k - 1))))

def _mult_order(a: int, mod: int) -> int:
    return next(filter(lambda k: pow(a, k, mod) == 1, range(1, mod + 1)))


def _geom_mod_weights(q: Fraction, order: int) -> Tuple[Fraction, ...]:
    denom = Fraction(1) - (q ** order)
    return tuple(map(lambda r: (Fraction(1) - q) * (q ** r) / denom, range(order)))


def _syr_step_val(p: int, mod: int, x: int, a: int) -> int:
    inv2 = pow(2, -1, mod)
    return ((1 + p * x) * pow(inv2, a + 1, mod)) % mod


def _syr_joint_dist(p: int, length: int, r_mod: int, mod: int, q: Fraction) -> Dict[Tuple[int, int], Fraction]:
    """Exact `Fraction` distribution of `(syrZModVal, stepWordSum mod r_mod)` on `ZMod(mod)`."""
    ord_m = _mult_order(2, mod)
    gw = _geom_mod_weights(q, ord_m)

    def _one_step(dist: Dict[Tuple[int, int], Fraction], _idx: int) -> Dict[Tuple[int, int], Fraction]:
        def _accum(acc: Dict[Tuple[int, int], Fraction], item: Tuple[Tuple[Tuple[int, int], Fraction], int]) -> Dict[Tuple[int, int], Fraction]:
            ((x, r), prob), a = item
            w = prob * gw[a]
            if w == 0:
                return acc
            key = (_syr_step_val(p, mod, x, a), (r + a + 1) % r_mod)
            return {**acc, key: acc.get(key, Fraction(0)) + w}

        return reduce(_accum, product(dist.items(), range(ord_m)), {})

    return reduce(_one_step, range(length), {(0, 0): Fraction(1)})


def _syr_prob_dist(p: int, length: int, q: Fraction) -> Dict[int, Fraction]:
    mod = p ** length
    joint = _syr_joint_dist(p, length, 1, mod, q)
    return dict(map(lambda u: (u, joint.get((u, 0), Fraction(0))), range(mod)))


def _syr_const_word_val(p: int, m: int, l1: int, l2: int) -> int:
    mod = p ** (l1 + l2)
    return reduce(lambda x, _i: _syr_step_val(p, mod, x, m - 1), range(l1), 0)


def _units_mod(p: int, k: int) -> Tuple[int, ...]:
    return tuple(filter(lambda u: u % p != 0, range(p ** k)))


def _sb677_w_hi(p: int, c: Fraction) -> Fraction:
    return (Fraction(p) - c) / Fraction(p - 1)


def _sb677_cold_tail(p: int, m: int, j0: int) -> int:
    return sum(map(lambda j: math.comb(m, j) * ((p - 1) ** (m - j)), range(j0, m + 1)))


def _sb677_neg_moment_exact(p: int, m: int, c: Fraction, q: int) -> Fraction:
    w_hi = _sb677_w_hi(p, c)
    base = ((c ** (-q)) + Fraction(p - 1) * (w_hi ** (-q))) / Fraction(p)
    return base ** m


def _sb677_det1_weight(c: Fraction, t: int, d: int) -> Fraction:
    if d == 0:
        return c if t == 0 else (Fraction(3) - c) / Fraction(2)
    return Fraction(1)


def _entry_geo_weight(p: int, d: int, n_l: int, w_e: Fraction, ku: int, dst_k: int, j: int) -> Fraction:
    exp = d * ((dst_k + n_l - (ku % n_l)) % n_l) + (d - 1 - j)
    return Fraction(p) * (Fraction(1) - w_e) * (w_e ** exp) / (Fraction(1) - (w_e ** (d * n_l)))

def _dst_idx_level(p: int, b: int, j: int, u_prime_val: int, dlog_tbl: Dict[int, int]) -> int:
    n_l = p ** (b - 1)
    return (dlog_tbl[(p * ((pow(2, j, n_l) * u_prime_val) % n_l) + 1) % (p ** b)] + n_l - 1) % n_l

def _build_entry_kernels(p: int, b: int, w_e: Fraction) -> Tuple[_FracMat, Callable[[Tuple[int, ...]], _FracMat]]:
    d, n_l, n_e = p - 1, p ** (b - 1), p ** (b - 2)
    dlog_b = _dlog_pow2_mod(p, b)
    g_bm1 = tuple(map(lambda u: pow(2, d * u, n_l), range(n_e)))
    dst_tbl = tuple(map(lambda u: tuple(map(lambda j: _dst_idx_level(p, b, j, g_bm1[u], dlog_b), range(d))), range(n_e)))
    l_inf = lambda ku, u_p: sum(map(lambda j: _entry_geo_weight(p, d, n_l, w_e, ku, dst_tbl[u_p][j], j), range(d)), Fraction(0))
    l_unif: _FracMat = tuple(map(lambda u: tuple(map(lambda u_p: Fraction(1, p) * sum(map(lambda t: l_inf(u + t * n_e, u_p), range(p)), Fraction(0)), range(n_e))), range(n_e)))
    l_policy = lambda sigma: tuple(map(lambda u: tuple(map(lambda u_p: l_inf(u + sigma[u] * n_e, u_p), range(n_e))), range(n_e)))
    return l_unif, l_policy


def _mat_eye(n: int) -> _FracMat:
    return tuple(map(lambda i: tuple(map(lambda j: Fraction(1) if i == j else Fraction(0), range(n))), range(n)))

def _mat_mul(a: _FracMat, b: _FracMat) -> _FracMat:
    n = len(a)
    return tuple(map(lambda i: tuple(map(lambda j: sum(map(lambda k: a[i][k] * b[k][j], range(n)), Fraction(0)), range(n))), range(n)))

def _mat_pow(a: _FracMat, m: int) -> _FracMat:
    return reduce(lambda acc, _: _mat_mul(acc, a), range(m), _mat_eye(len(a)))


def _power_iter_pf(mat: _FracMat, steps: int = 80) -> Tuple[float, Tuple[float, ...], Tuple[float, ...]]:
    """Compute Perron `(rho, v_right, nu_left)` normalised so `sum(v*nu) = 1` and `sum(nu) = 1`."""
    n = len(mat)
    mf = tuple(map(lambda r: tuple(map(float, r)), mat))

    def _step_r(vec: Tuple[float, ...], _k: int) -> Tuple[float, ...]:
        w = tuple(map(lambda row: sum(map(lambda xy: xy[0] * xy[1], zip(row, vec))), mf))
        s = sum(w)
        return tuple(map(lambda x: x / s, w))

    def _step_l(vec: Tuple[float, ...], _k: int) -> Tuple[float, ...]:
        w = tuple(map(lambda j: sum(map(lambda i: vec[i] * mf[i][j], range(n))), range(n)))
        s = sum(w)
        return tuple(map(lambda x: x / s, w))

    vr = reduce(_step_r, range(steps), tuple(map(lambda _: 1.0 / n, range(n))))
    nu = reduce(_step_l, range(steps), tuple(map(lambda _: 1.0 / n, range(n))))
    av = tuple(map(lambda row: sum(map(lambda xy: xy[0] * xy[1], zip(row, vr))), mf))
    rho = sum(map(lambda xy: xy[0] * xy[1], zip(nu, av))) / sum(map(lambda xy: xy[0] * xy[1], zip(nu, vr)))
    dot = sum(map(lambda xy: xy[0] * xy[1], zip(vr, nu)))
    return rho, tuple(map(lambda x: x / dot, vr)), nu


def _collatz_shortcut_c(c: int, n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + c) // 2


def _five_shortcut(n: int) -> int:
    return n // 2 if n % 2 == 0 else (5 * n + 1) // 2


def _orbit_min_c(c: int, n: int, steps: int = 400) -> int:
    def _step(acc: Tuple[int, int], _k: int) -> Tuple[int, int]:
        cur, best = acc
        nxt = _collatz_shortcut_c(c, cur)
        return (nxt, nxt if nxt < best else best)

    return reduce(_step, range(steps), (n, n))[1]


def _iterate_fn(fn: Callable[[int], int], steps: int, x: int) -> int:
    return reduce(lambda cur, _k: fn(cur), range(steps), x)


class TestDisjointCarrySplitAndRStepDVModels(unittest.TestCase):
    """Exact `Fraction`/`Decimal` parity tests for `SB #703`, `SB #704`, `SB #705`, and `PT #303`."""

    def test_sb703_carry_split_conv_pigeonhole_and_fermat_atom(self) -> None:
        def _check_conv(cfg: Tuple[int, int, int, Fraction]) -> None:
            p, l1, l2, q = cfg
            m1, m2, mt = p ** l1, p ** l2, p ** (l1 + l2)
            phi2 = (p - 1) * (p ** (l2 - 1))
            nu1, nu2, nut = _syr_prob_dist(p, l1, q), _syr_prob_dist(p, l2, q), _syr_prob_dist(p, l1 + l2, q)
            joint = _syr_joint_dist(p, l1, phi2, mt, q)
            # Exact unit-mean check for Haar-normalised density H_k.
            units1 = _units_mod(p, l1)
            phi1 = len(units1)
            self.assertEqual(sum(map(lambda u: Fraction(phi1) * nu1[u], units1), Fraction(0)) / Fraction(phi1), Fraction(1))
            # Exact marginal recovery and carry-split convolution for all (u0, t).
            def _check_u0_t(u0t: Tuple[int, int]) -> None:
                u0, t = u0t
                marg = sum(map(lambda cr: joint.get((u0 + m1 * cr[0], cr[1]), Fraction(0)), product(range(m2), range(phi2))), Fraction(0))
                self.assertEqual(marg, nu1[u0])
                rhs = sum(
                    map(
                        lambda cr: joint.get((u0 + m1 * cr[0], cr[1]), Fraction(0)) * (
                            nu2[(pow(2, cr[1], m2) * ((t - cr[0]) % m2)) % m2] if ((t - cr[0]) % m2) % p != 0 else Fraction(0)
                        ),
                        product(range(m2), range(phi2)),
                    ),
                    Fraction(0),
                )
                self.assertEqual(nut[u0 + m1 * t], rhs)
                if nu1[u0] > 0:
                    phi_t = (p - 1) * (p ** (l1 + l2 - 1))
                    h_lhs = Fraction(phi_t) * nut[u0 + m1 * t]
                    h_u0 = Fraction(phi1) * nu1[u0]
                    h_rhs = Fraction(p, p - 1) * h_u0 * sum(
                        map(
                            lambda cr: (joint.get((u0 + m1 * cr[0], cr[1]), Fraction(0)) / nu1[u0]) * (
                                Fraction(phi2) * nu2[(pow(2, cr[1], m2) * ((t - cr[0]) % m2)) % m2]
                                if ((t - cr[0]) % m2) % p != 0
                                else Fraction(0)
                            ),
                            product(range(m2), range(phi2)),
                        ),
                        Fraction(0),
                    )
                    self.assertEqual(h_lhs, h_rhs)

            tuple(map(_check_u0_t, product(range(m1), range(m2))))

        tuple(map(_check_conv, ((3, 1, 1, Fraction(1, 2)), (3, 1, 1, Fraction(1, 4)), (3, 2, 1, Fraction(1, 2)))))

        # Exact pure-pigeonhole covering ceiling and SB #677 non-unit contrast.
        def _check_pigeonhole(cfg: Tuple[int, int, int]) -> None:
            p, l2, min_c = cfg
            mod = p ** l2
            units = frozenset(_units_mod(p, l2))
            self.assertEqual(len(units), (p - 1) * (p ** (l2 - 1)))
            self.assertGreater(min_c, p ** (l2 - 1))
            self.assertGreater(Fraction(min_c, mod), Fraction(1, p))
            c_set = frozenset(range(min_c))
            self.assertGreater(len(c_set) + len(units), mod)
            tuple(map(lambda t: self.assertGreaterEqual(sum(map(lambda c: 1 if (t - c) % mod in units else 0, c_set)), 1), range(mod)))

        tuple(map(_check_pigeonhole, ((3, 2, 4), (5, 2, 6))))
        ratios = ((3, 1, Fraction(4, 3)), (3, 2, Fraction(10, 9)), (3, 3, Fraction(28, 27)), (5, 1, Fraction(6, 5)), (5, 2, Fraction(26, 25)))
        tuple(map(lambda r: self.assertEqual(Fraction(1) + Fraction(1, r[0] ** r[1]), r[2]), ratios))

        # Certified Fermat-prime Kakutani carry-atom witnesses: c_* = 2^{-m L1} - 1 mod p^{L2}.
        atoms = ((3, 1, 5, 3, 242, 10), (3, 1, 6, 3, 728, 18), (3, 1, 5, 4, 242, 37), (5, 2, 3, 3, 124, 83))
        def _check_atom(spec: Tuple[int, int, int, int, int, int]) -> None:
            p, m, l1, l2, u0_exp, c_exp = spec
            x = _syr_const_word_val(p, m, l1, l2)
            m1, m2 = p ** l1, p ** l2
            self.assertEqual(x % m1, u0_exp)
            self.assertEqual(x % m1, m1 - 1)
            self.assertEqual(x // m1, c_exp)
            self.assertEqual((pow(2, m * l1, m2) * (c_exp + 1)) % m2, 1)
            self.assertEqual((pow(2, -m * l1, m2) - 1) % m2, c_exp)

        tuple(map(_check_atom, atoms))
        # Exact single-atom mass floor at (p=3, m=1, L1=2, L2=1, q=1/2).
        q0 = Fraction(1, 2)
        joint21 = _syr_joint_dist(3, 2, 2, 27, q0)
        nu21 = _syr_prob_dist(3, 2, q0)
        mass = ((Fraction(1) - q0) ** 2) * (q0 ** 0)
        c_star = (pow(2, -2, 3) - 1) % 3
        self.assertLessEqual(mass, joint21[(8 + 9 * c_star, 2 % 2)])
        self.assertLessEqual(mass, nu21[8])

    def test_sb704_binomial_cold_counts_legendre_and_branching(self) -> None:
        c = Fraction(1, 100)
        self.assertEqual(_sb677_w_hi(3, c), Fraction(299, 200))
        self.assertEqual(_sb677_w_hi(5, c), Fraction(499, 400))
        # Exact cylinder sum = p^M, mean = 1, and negative-moment generating function.
        def _check_mgf(cfg: Tuple[int, int]) -> None:
            p, m = cfg
            w_hi = _sb677_w_hi(p, c)
            counts = tuple(map(lambda j: math.comb(m, j) * ((p - 1) ** (m - j)), range(m + 1)))
            self.assertEqual(sum(counts), p ** m)
            mean = sum(map(lambda j: Fraction(counts[j]) * (c ** j) * (w_hi ** (m - j)), range(m + 1)), Fraction(0)) / Fraction(p ** m)
            self.assertEqual(mean, Fraction(1))
            tuple(
                map(
                    lambda q: self.assertEqual(
                        sum(map(lambda j: Fraction(counts[j]) * ((c ** j) * (w_hi ** (m - j))) ** (-q), range(m + 1)), Fraction(0)) / Fraction(p ** m),
                        _sb677_neg_moment_exact(p, m, c, q),
                    ),
                    (0, 1, 2),
                )
            )

        tuple(map(_check_mgf, ((3, 3), (3, 4), (5, 3))))

        # Exact SB #677 det1 binomial tail counts and exact f_4(3) = 1/2.
        cases = (
            (3, 3, Fraction(3), 2, 7),
            (3, 4, Fraction(3), 3, 9),
            (3, 6, Fraction(3), 4, 73),
            (5, 3, Fraction(5, 2), 2, 13),
            (5, 4, Fraction(3), 3, 17),
        )
        def _check_tail(spec: Tuple[int, int, Fraction, int, int]) -> None:
            p, m, gamma, j0, expected = spec
            w_hi = _sb677_w_hi(p, c)
            thr = Decimal(p) ** (-(Decimal(gamma.numerator) / Decimal(gamma.denominator) - Decimal(1)) * Decimal(m))
            sat = tuple(filter(
                lambda j: (lambda fr: Decimal(fr.numerator) / Decimal(fr.denominator))((c ** j) * (w_hi ** (m - j))) <= thr,
                range(m + 1),
            ))
            self.assertEqual(sat, tuple(range(j0, m + 1)))
            self.assertEqual(_sb677_cold_tail(p, m, j0), expected)
            # Exact negative-moment Markov bound for q in {0, 1, 2}.
            tuple(
                map(
                    lambda q: self.assertLessEqual(
                        Decimal(expected) / Decimal(p ** m),
                        (Decimal(p) ** (-(Decimal(gamma.numerator) / Decimal(gamma.denominator) - Decimal(1)) * Decimal(q) * Decimal(m)))
                        * (Decimal(_sb677_neg_moment_exact(p, m, c, q).numerator) / Decimal(_sb677_neg_moment_exact(p, m, c, q).denominator)),
                    ),
                    (0, 1, 2),
                )
            )

        tuple(map(_check_tail, cases))
        f4_3 = math.log(9) / (4 * math.log(3))
        self.assertAlmostEqual(f4_3, 0.5, places=15)

        # Exact cold-tree branching identity on Fin 4 -> Fin 3 (p=3, M=3->4, gamma=3).
        s_prev = frozenset(filter(lambda v: v.count(0) >= 2, product(range(3), repeat=3)))
        s_next = frozenset(filter(lambda v: v.count(0) >= 3, product(range(3), repeat=4)))
        self.assertEqual((len(s_prev), len(s_next)), (7, 9))
        children_sum = sum(map(lambda u0: sum(map(lambda v: 1 if v[:3] == u0 else 0, s_next)), s_prev))
        births = sum(map(lambda v: 1 if v[:3] not in s_prev else 0, s_next))
        self.assertEqual(len(s_next), children_sum + births)
        self.assertEqual(births, 0)

    def test_sb705_rstep_dv_bounds_asymptote_and_sb677_zero_contrast(self) -> None:
        w_e = Fraction(1, 2)
        l_unif, l_policy = _build_entry_kernels(3, 3, w_e)
        n = 3
        lu_pow1 = _mat_pow(l_unif, 1)
        v_unif = tuple(map(lambda u: Fraction(n) * lu_pow1[u][0], range(n)))
        self.assertEqual(sum(v_unif, Fraction(0)), Fraction(n))
        pi_unif = tuple(map(lambda u: float(v_unif[u] / Fraction(n)), range(n)))
        # Exact r >= B - 2 rank-1 collapse of L_unif^r and P_unif_Doob^r.
        def _check_unif_r(r: int) -> None:
            lr = _mat_pow(l_unif, r)
            tuple(map(lambda uv: self.assertEqual(lr[uv[0]][uv[1]], v_unif[uv[0]] / Fraction(n)), product(range(n), range(n))))
            p_doob: _FracMat = tuple(map(lambda u: tuple(map(lambda up: l_unif[u][up] * v_unif[up] / v_unif[u], range(n))), range(n)))
            pd_r = _mat_pow(p_doob, r)
            tuple(map(lambda uv: self.assertEqual(pd_r[uv[0]][uv[1]], v_unif[uv[1]] / Fraction(n)), product(range(n), range(n))))

        tuple(map(_check_unif_r, (1, 2, 3)))

        # Non-circular r-step product-measure, swapped, and Haar DV lower bounds for policies.
        def _check_policy(sigma: Tuple[int, ...]) -> None:
            l_sig = l_policy(sigma)
            rho, v_sig, nu_sig = _power_iter_pf(l_sig, steps=180)
            log_rho = math.log(rho)
            def _check_r(r: int) -> None:
                ar = _mat_pow(l_sig, r)
                dv_prod = (1.0 / r) * sum(map(lambda uv: pi_unif[uv[0]] * pi_unif[uv[1]] * math.log(float(ar[uv[0]][uv[1]]) / pi_unif[uv[1]]), product(range(n), range(n))))
                dv_swap = (1.0 / r) * sum(map(lambda uv: pi_unif[uv[0]] * pi_unif[uv[1]] * math.log(n * float(ar[uv[0]][uv[1]]) / float(v_unif[uv[0]])), product(range(n), range(n))))
                dv_haar = (1.0 / r) * (1.0 / (n * n)) * sum(map(lambda uv: math.log(n * float(ar[uv[0]][uv[1]])), product(range(n), range(n))))
                self.assertAlmostEqual(dv_prod, dv_swap, places=13)
                self.assertLessEqual(dv_prod, log_rho + 1e-12)
                self.assertLessEqual(dv_haar, log_rho + 1e-12)

            tuple(map(_check_r, (1, 2, 3, 4)))
            asymp_target = sum(map(lambda j: pi_unif[j] * math.log(pi_unif[j] / nu_sig[j]), range(n))) - sum(map(lambda i: pi_unif[i] * math.log(v_sig[i]), range(n)))
            ar_big = _mat_pow(l_sig, 180)
            dv_big = (1.0 / 180.0) * sum(map(lambda uv: pi_unif[uv[0]] * pi_unif[uv[1]] * math.log(float(ar_big[uv[0]][uv[1]]) / pi_unif[uv[1]]), product(range(n), range(n))))
            self.assertAlmostEqual(180.0 * (log_rho - dv_big), asymp_target, places=6)

        tuple(map(_check_policy, ((0, 0, 0), (0, 1, 2))))

        # Certified SB #677 zero-entry contrast at p = 3, B = 4 (N = 9).
        def _sb677_pol_mat(c_val: Fraction, sigma: Tuple[int, ...]) -> _FracMat:
            return tuple(map(
                lambda u: tuple(map(
                    lambda up: _sb677_det1_weight(c_val, sigma[u], u // 3) if up == (u // 3) + 3 * sigma[u] else Fraction(0),
                    range(9),
                )),
                range(9),
            ))

        sample_sigmas = ((0,) * 9, (1,) * 9, (2,) * 9, tuple(map(lambda u: u % 3, range(9))), tuple(map(lambda u: (2 - u) % 3, range(9))))
        c100 = Fraction(1, 100)
        def _check_zero_cnt(sigma: Tuple[int, ...]) -> None:
            sq = _mat_pow(_sb677_pol_mat(c100, sigma), 2)
            row_zeros = tuple(map(lambda u: sum(map(lambda x: 1 if x == 0 else 0, sq[u])), range(9)))
            tuple(map(lambda z: self.assertGreaterEqual(z, 8), row_zeros))
            self.assertGreaterEqual(sum(row_zeros), 72)

        tuple(map(_check_zero_cnt, sample_sigmas))
        self.assertEqual(_mat_pow(_sb677_pol_mat(c100, (0,) * 9), 2)[0][1], Fraction(0))
        l_unif0: _FracMat = tuple(map(
            lambda u: tuple(map(lambda up: Fraction(1, 3) * _sb677_det1_weight(Fraction(0), up // 3, u // 3) if up % 3 == u // 3 else Fraction(0), range(9))),
            range(9),
        ))
        self.assertEqual(_mat_pow(l_unif0, 2)[0][0], Fraction(0))

    def test_pt303_cesaro_moments_markov_and_foils(self) -> None:
        # Exact 3x+5 trap-cycle minima {1, 5, 19, 23}.
        tuple(map(lambda x: self.assertEqual(_orbit_min_c(5, x), x), (1, 5, 19, 23)))
        # Exact quantitative Cesaro splits and Markov converses across c in {1, 5, 7, 17, 25}.
        n_max, delta, lam, r_exp, m_cut = 25, 0.5, 0.5, 1.5, 1.2
        def _check_c(c_val: int) -> None:
            mins = tuple(map(lambda n: _orbit_min_c(c_val, n), range(1, n_max + 1)))
            ratio_mom = sum(map(lambda nm: (nm[1] / nm[0]) ** delta, zip(range(1, n_max + 1), mins))) / n_max
            log_mom = sum(map(lambda mn: math.log(mn + 1) ** r_exp, mins)) / n_max
            # Markov converse for ratio threshold lam * n.
            exc_ratio = sum(map(lambda nm: 1 if nm[1] > lam * nm[0] else 0, zip(range(1, n_max + 1), mins))) / n_max
            self.assertLessEqual(exc_ratio, (lam ** (-delta)) * ratio_mom + 1e-12)
            # Markov converse for log threshold exp(M) - 1.
            exc_log = sum(map(lambda mn: 1 if mn > math.exp(m_cut) - 1.0 else 0, mins)) / n_max
            self.assertLessEqual(exc_log, (m_cut ** (-r_exp)) * log_mom + 1e-12)
            # Exact finite-N split upper bounds with f(n) = exp((log n)^(1/2)).
            f_vals = tuple(map(lambda n: math.exp(math.log(n) ** 0.5), range(1, n_max + 1)))
            exc_f = sum(map(lambda nmf: 1 if nmf[1] > nmf[2] else 0, zip(range(1, n_max + 1), mins, f_vals))) / n_max
            rhs_ratio = exc_f + sum(map(lambda nf: min(1.0, nf[1] / nf[0]) ** delta, zip(range(1, n_max + 1), f_vals))) / n_max
            rhs_log = (math.log(f_vals[-1] + 1.0) ** r_exp) + exc_f * (math.log(n_max + 1.0) ** r_exp)
            self.assertLessEqual(ratio_mom, rhs_ratio + 1e-12)
            self.assertLessEqual(log_mom, rhs_log + 1e-12)

        tuple(map(_check_c, (1, 5, 7, 17, 25)))
        # Exact 3x+5 trap lower bounds at N = 25, tau = 1/2.
        mins5 = tuple(map(lambda n: _orbit_min_c(5, n), range(1, n_max + 1)))
        ratio5 = sum(map(lambda nm: (nm[1] / nm[0]) ** delta, zip(range(1, n_max + 1), mins5))) / n_max
        log5 = sum(map(lambda mn: math.log(mn + 1) ** r_exp, mins5)) / n_max
        self.assertGreaterEqual(ratio5, 4.0 / n_max - 1e-12)
        self.assertGreaterEqual(log5, sum(map(lambda x: math.log(x + 1) ** r_exp, (1, 5, 19, 23))) / n_max - 1e-12)
        log_norm = sum(map(lambda n: 1.0 / n, range(1, n_max + 1)))
        exc5_set = tuple(filter(lambda n: mins5[n - 1] > math.exp(math.log(n) ** 0.5), range(1, n_max + 1)))
        self.assertGreaterEqual(sum(map(lambda n: 1.0 / n, exc5_set)) / log_norm, (1.0 / 5 + 1.0 / 19 + 1.0 / 23) / log_norm - 1e-12)
        self.assertGreaterEqual(len(exc5_set) / n_max, 3.0 / n_max - 1e-12)
        # 3x+3 invariant ideal and 5x+1 positive-drift period-5 / period-7 witnesses.
        tuple(map(lambda k: self.assertEqual(_collatz_shortcut_c(3, 3 * k), 3 * _collatz_shortcut_c(1, k)), range(1, 10)))
        tuple(map(lambda k: self.assertTrue(_orbit_min_c(3, 3 * k) >= 3 and _orbit_min_c(3, 3 * k) % 3 == 0), range(1, 10)))
        self.assertEqual(_iterate_fn(_five_shortcut, 5, 1), 1)
        self.assertEqual(_iterate_fn(_five_shortcut, 7, 13), 13)

    def test_ast_hygiene_no_loops_comps_and_apaf(self) -> None:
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


# APAF Bioinformatics | test_disjoint_carry_split_and_rstep_dv_models.py | Approved | 2026-12-27
