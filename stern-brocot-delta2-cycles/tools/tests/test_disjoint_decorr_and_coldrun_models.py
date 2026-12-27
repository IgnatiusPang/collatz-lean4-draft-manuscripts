"""Dual-interpreter exact-oracle parity tests for `SB #706` and `SB #707`."""

from __future__ import annotations

import ast
from decimal import Decimal, getcontext
from fractions import Fraction
from functools import reduce
from itertools import product
import math
from pathlib import Path
from typing import Dict, Tuple
import unittest

from . import TOOLS_DIR

getcontext().prec = 50

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_decorr_and_coldrun_models.py"
_FracVec = Tuple[Fraction, ...]


def _mult_order(a: int, mod: int) -> int:
    return next(filter(lambda k: pow(a, k, mod) == 1, range(1, mod + 1)))


def _padic_val(p: int, n: int) -> int:
    def _step(acc: Tuple[int, int], _i: int) -> Tuple[int, int]:
        val, v = acc
        return (val // p, v + 1) if val > 0 and val % p == 0 else (val, v)

    return reduce(_step, range(n.bit_length() + 1), (n, 0))[1]


def _affine_shift_mod(p: int, m: int, delta: int, v: int) -> int:
    mod = p ** m
    return (pow(2, delta, mod) * v + ((2 ** delta - 1) // p)) % mod


def _branch_g(p: int, m: int, k: int, u: int) -> int:
    return ((2 ** k * u - 1) // p) % (p ** m)


def _odometer_iter_nat(p: int, d: int, j: int, v: int) -> int:
    c = (2 ** d - 1) // p
    return reduce(lambda cur, _i: (2 ** d) * cur + c, range(j), v)


def _odometer_iter_mod(p: int, m: int, d: int, j: int, v: int) -> int:
    mod = p ** m
    return reduce(lambda cur, _i: _affine_shift_mod(p, m, d, cur), range(j), v % mod)


def _geom_mod_weights(q: Fraction, order: int) -> _FracVec:
    denom = Fraction(1) - (q ** order)
    return tuple(map(lambda r: (Fraction(1) - q) * (q ** r) / denom, range(order)))


def _syr_step_val(p: int, mod: int, x: int, a: int) -> int:
    inv2 = pow(2, -1, mod)
    return ((1 + p * x) * pow(inv2, a + 1, mod)) % mod


def _syr_haar_density(p: int, m: int, alpha: int) -> Dict[int, Fraction]:
    """Independent Syracuse Haar-normalised density `H_m` (exact mean `1` over units)."""
    mod = p ** m
    q = Fraction(1, 2 ** alpha)
    ord_m = _mult_order(2, mod)
    gw = _geom_mod_weights(q, ord_m)

    def _one_step(dist: Dict[int, Fraction], _idx: int) -> Dict[int, Fraction]:
        def _accum(acc: Dict[int, Fraction], item: Tuple[Tuple[int, Fraction], int]) -> Dict[int, Fraction]:
            (x, prob), a = item
            w = prob * gw[a]
            if w == 0:
                return acc
            key = _syr_step_val(p, mod, x, a)
            return {**acc, key: acc.get(key, Fraction(0)) + w}

        return reduce(_accum, product(dist.items(), range(ord_m)), {})

    nu = reduce(_one_step, range(m), {0: Fraction(1)})
    phi = (p - 1) * (p ** (m - 1))
    return dict(map(lambda u: (u, Fraction(phi) * nu.get(u, Fraction(0)) if u % p != 0 else Fraction(0)), range(mod)))


def _td_cycle_sum_next(p: int, m_prev: int, d: int, alpha: int, h_prev: Dict[int, Fraction]) -> Dict[int, Fraction]:
    """Exact `T_d`-cycle sum density `H_{m_prev + 1}` on `ZMod(p^{m_prev + 1})`."""
    mod_prev, mod_next = p ** m_prev, p ** (m_prev + 1)
    r_step = Fraction(1, 2 ** (alpha * d))
    factor_p = Fraction(p) * (Fraction(2 ** alpha) - Fraction(1))
    denom = Fraction(1) - (r_step ** mod_prev)

    def _eval_u(u: int) -> Tuple[int, Fraction]:
        if u % p == 0:
            return (u, Fraction(0))
        k0 = next(filter(lambda k: (pow(2, k, p) * u - 1) % p == 0, range(1, d + 1)))
        v0 = ((2 ** k0 * u - 1) // p) % mod_prev
        s = sum(
            map(lambda j: (r_step ** j) * h_prev.get(_odometer_iter_mod(p, m_prev, d, j, v0), Fraction(0)), range(mod_prev)),
            Fraction(0),
        )
        return (u, factor_p * Fraction(1, 2 ** (alpha * k0)) * s / denom)

    return dict(map(_eval_u, range(mod_next)))


def _exact_escape_lb(p: int, alpha: int, d: int, tau: Fraction, j_max: int) -> Fraction:
    base = Fraction(1, 2 ** (alpha * d))
    return Fraction(p * (2 ** alpha - 1)) * base * tau * (base ** j_max)


def _exact_window_avg_lb(p: int, alpha: int, d: int, j_len: int, w_min: Fraction) -> Fraction:
    return Fraction(p * (2 ** alpha - 1)) * Fraction(1, 2 ** (alpha * d * j_len)) * Fraction(j_len) * w_min


def _sb677_w_hi(p: int, c: Fraction) -> Fraction:
    return (Fraction(p) - c) / Fraction(p - 1)


def _sb677_base_kappa(p: int, c: Fraction, r: int) -> Fraction:
    w_hi = _sb677_w_hi(p, c)
    num = ((c ** (-r)) + Fraction(p - 1) * (w_hi ** (-r))) / Fraction(p)
    den = (((c ** (-1)) + Fraction(p - 1) * (w_hi ** (-1))) / Fraction(p)) ** r
    return num / den


def _sb677_kappa_exact(p: int, m: int, c: Fraction, r: int) -> Fraction:
    w_hi = _sb677_w_hi(p, c)
    weights = tuple(map(lambda u: reduce(lambda acc, d: acc * (c if d == 0 else w_hi), u, Fraction(1)), product(range(p), repeat=m - 1)))
    num = sum(map(lambda w: w ** (-r), weights), Fraction(0)) / Fraction(len(weights))
    den = (sum(map(lambda w: w ** (-1), weights), Fraction(0)) / Fraction(len(weights))) ** r
    return num / den


def _kappa_pair_q2(h_prev: _FracVec, g1: Tuple[int, ...], g2: Tuple[int, ...]) -> Fraction:
    avg_pair = sum(map(lambda i: Fraction(1) / (h_prev[g1[i]] * h_prev[g2[i]]), range(len(g1))), Fraction(0)) / Fraction(len(g1))
    avg_single = sum(map(lambda h: Fraction(1) / h, h_prev), Fraction(0)) / Fraction(len(h_prev))
    return avg_pair / (avg_single ** 2)


def _dec(fr: Fraction) -> Decimal:
    return Decimal(fr.numerator) / Decimal(fr.denominator)


def _dec_log(fr: Fraction) -> Decimal:
    return _dec(fr).ln()


class TestDisjointDecorrAndColdrunModels(unittest.TestCase):
    """Exact `Fraction`/`Decimal` parity tests for `SB #706` and `SB #707`."""

    def test_sb706_amgm_bound_and_geom_mean_equality(self) -> None:
        # Exact rational AM-GM bound and geometric-mean equality for r = 2, q = 2.
        h_prev: _FracVec = (Fraction(2, 3), Fraction(4, 3), Fraction(1, 2), Fraction(3, 2))
        g1: Tuple[int, ...] = (0, 1, 2, 3)
        g2: Tuple[int, ...] = (1, 0, 3, 2)
        w1, w2 = Fraction(3, 16), Fraction(5, 16)
        h_next = tuple(map(lambda i: w1 * h_prev[g1[i]] + w2 * h_prev[g2[i]] + Fraction(1, 10), range(4)))
        # Pointwise rational AM-GM: 4 w1 w2 h1 h2 <= h_next^2.
        def _check_pt(i: int) -> None:
            h1, h2, hn = h_prev[g1[i]], h_prev[g2[i]], h_next[i]
            self.assertLessEqual(Fraction(4) * w1 * w2 * h1 * h2, hn * hn)
            self.assertLessEqual(Fraction(1) / (hn * hn), (Fraction(1) / (Fraction(4) * w1 * w2)) * (Fraction(1) / (h1 * h2)))

        tuple(map(_check_pt, range(4)))
        # Equal-weight W_2 = 1/2, r = 2, q = 2 bound: E[H_next^{-2}] <= W_2^{-2} * kappa * E[H^{-1}]^2.
        w_eq = Fraction(1, 4)
        w2_tot = Fraction(1, 2)
        h_eq = tuple(map(lambda i: w_eq * (h_prev[g1[i]] + h_prev[g2[i]]) + Fraction(1, 12), range(4)))
        lhs = sum(map(lambda h: Fraction(1) / (h * h), h_eq), Fraction(0)) / Fraction(4)
        kap = _kappa_pair_q2(h_prev, g1, g2)
        e_single = sum(map(lambda h: Fraction(1) / h, h_prev), Fraction(0)) / Fraction(4)
        rhs = (w2_tot ** (-2)) * kap * (e_single ** 2)
        self.assertLessEqual(lhs, rhs)
        # Exact geometric-mean equality when H_next = W_2 * sqrt(H(g1 u) * H(g2 u)).
        lhs_gm = sum(map(lambda i: Fraction(1) / ((w2_tot ** 2) * h_prev[g1[i]] * h_prev[g2[i]]), range(4)), Fraction(0)) / Fraction(4)
        self.assertEqual(lhs_gm, rhs)

    def test_sb706_participation_ratio_identity(self) -> None:
        # Exact same-space and cross-space identity at q = 2 (pure rational ratio + Decimal log check).
        h_prev: _FracVec = (Fraction(2, 3), Fraction(4, 3), Fraction(1, 5), Fraction(7, 4))
        g1: Tuple[int, ...] = (0, 2, 1, 3)
        g2: Tuple[int, ...] = (2, 1, 3, 0)
        q = Decimal(2)
        fs = tuple(map(lambda h: Fraction(1) / h, h_prev))
        fp = tuple(map(lambda i: Fraction(1) / (h_prev[g1[i]] * h_prev[g2[i]]), range(len(g1))))
        e_s = sum(fs, Fraction(0)) / Fraction(len(fs))
        e_p = sum(fp, Fraction(0)) / Fraction(len(fp))
        max_s, max_p = max(fs), max(fp)
        n_eff_s = Fraction(len(fs)) * e_s / max_s
        n_eff_p = Fraction(len(fp)) * e_p / max_p
        # Exact participation-ratio bounds 1 <= N_eff <= |U|.
        self.assertTrue(Fraction(1) <= n_eff_s <= Fraction(len(fs)))
        self.assertTrue(Fraction(1) <= n_eff_p <= Fraction(len(fp)))
        kap = _kappa_pair_q2(h_prev, g1, g2)
        min_log_s = min(map(_dec_log, h_prev))
        min_log_p = min(map(lambda i: (_dec_log(h_prev[g1[i]]) + _dec_log(h_prev[g2[i]])) / Decimal(2), range(len(g1))))
        pair_gap = min_log_p - min_log_s
        self.assertGreaterEqual(pair_gap, Decimal(0))
        lhs_log = _dec_log(kap)
        rhs_log = _dec_log(Fraction(len(h_prev))) + (_dec_log(n_eff_p) - Decimal(2) * _dec_log(n_eff_s)) - q * pair_gap
        self.assertLess(abs(lhs_log - rhs_log), Decimal("1e-45"))
        # Collapse lower bound: log |U| - 2 log N_eff_single - q * pairGap <= log kappa.
        collapse = _dec_log(Fraction(len(h_prev))) - Decimal(2) * _dec_log(n_eff_s) - q * pair_gap
        self.assertLessEqual(collapse, lhs_log + Decimal("1e-45"))

    def test_sb706_affine_shift_bijection_and_disjointness(self) -> None:
        def _check_prime(spec: Tuple[int, int, int, int]) -> None:
            p, d, m, forbid = spec
            mod1, mod2, mod_m = p, p * p, p ** m
            self.assertEqual(_mult_order(2, p), d)
            self.assertEqual((2 ** d - 1) % p, 0)
            self.assertNotEqual((2 ** d - 1) % mod2, 0)
            # Bijectivity of A_Delta on ZMod(p^m) for Delta = d and Delta = p * d.
            tuple(map(
                lambda delta: self.assertEqual(
                    frozenset(map(lambda v: _affine_shift_mod(p, m, delta, v), range(mod_m))),
                    frozenset(range(mod_m)),
                ),
                (d, p * d, 2 * d),
            ))
            # Exact mod p disjointness at d and 0-skipping recovery at 2*d.
            def _check_modp(v: int) -> None:
                v1 = _affine_shift_mod(p, m, d, v)
                v2 = _affine_shift_mod(p, m, 2 * d, v)
                self.assertNotEqual(v1 % mod1, v % mod1)
                if v1 % mod1 == 0:
                    self.assertNotEqual(v2 % mod1, 0)
                    self.assertNotEqual(v2 % mod1, v % mod1)

            tuple(map(_check_modp, range(mod_m)))
            # Exact non-Wieferich mod p^2 disjointness, mod p preservation, and anti-adjacency at p * d.
            def _check_modp2(v: int) -> None:
                vp = _affine_shift_mod(p, m, p * d, v)
                self.assertEqual(vp % mod1, v % mod1)
                self.assertNotEqual(vp % mod2, v % mod2)
                self.assertFalse((v % mod2 == forbid) and (vp % mod2 == forbid))

            tuple(map(_check_modp2, range(mod_m)))
            # Exact branch-shift identity branchG p m (k + d) u = A_d(branchG p m k u).
            u_vals = tuple(filter(lambda u: u % p != 0, range(1, mod_m + 1)))
            def _check_branch(u: int) -> None:
                k0 = next(filter(lambda k: (2 ** k * u - 1) % p == 0, range(1, d + 1)))
                self.assertEqual(_branch_g(p, m, k0 + d, u), _affine_shift_mod(p, m, d, _branch_g(p, m, k0, u)))
                self.assertEqual(_branch_g(p, m, k0 + p * d, u), _affine_shift_mod(p, m, p * d, _branch_g(p, m, k0, u)))

            tuple(map(_check_branch, u_vals))

        tuple(map(_check_prime, ((3, 2, 2, 7), (3, 2, 3, 7), (5, 4, 2, 11))))

    def test_sb706_sb677_certified_base_kappa_and_blowup(self) -> None:
        certified = (
            (3, Fraction(1, 100), 2, Fraction(29803, 10201)),
            (3, Fraction(1, 4), 2, Fraction(43, 25)),
            (3, Fraction(1, 100), 3, Fraction(8910305, 1030301)),
            (5, Fraction(1, 100), 2, Fraction(49813, 10609)),
            (5, Fraction(1, 100), 5, Fraction(6187749501319, 11592740743)),
        )
        def _check_base(spec: Tuple[int, Fraction, int, Fraction]) -> None:
            p, c, r, exp_val = spec
            base = _sb677_base_kappa(p, c, r)
            self.assertEqual(base, exp_val)
            self.assertGreater(base, Fraction(1))

        tuple(map(_check_base, certified))
        # Exact cascade identity kappa_{M, r} = base^{M - 1} and strict monotonicity.
        k_vals_3 = tuple(map(lambda m: _sb677_kappa_exact(3, m, Fraction(1, 100), 2), (1, 2, 3, 4)))
        b3 = Fraction(29803, 10201)
        self.assertEqual(k_vals_3, (Fraction(1), b3, b3 ** 2, b3 ** 3))
        tuple(map(lambda i: self.assertLess(k_vals_3[i], k_vals_3[i + 1]), range(3)))
        k_vals_5 = tuple(map(lambda m: _sb677_kappa_exact(5, m, Fraction(1, 100), 2), (1, 2, 3)))
        b5 = Fraction(49813, 10609)
        self.assertEqual(k_vals_5, (Fraction(1), b5, b5 ** 2))

    def test_sb707_full_period_lte_and_closed_form(self) -> None:
        # Exact M = 1 and M = 2 orbits certified in SB #707.
        self.assertEqual(tuple(map(lambda j: _odometer_iter_nat(3, 2, j, 0) % 3, range(3))), (0, 1, 2))
        self.assertEqual(tuple(map(lambda j: _odometer_iter_nat(3, 2, j, 0) % 9, range(9))), (0, 1, 5, 3, 4, 8, 6, 7, 2))
        self.assertEqual(tuple(map(lambda j: _odometer_iter_nat(5, 4, j, 0) % 5, range(5))), (0, 3, 1, 4, 2))
        self.assertEqual(
            tuple(map(lambda j: _odometer_iter_nat(5, 4, j, 0) % 25, range(25))),
            (0, 3, 1, 19, 7, 15, 18, 16, 9, 22, 5, 8, 6, 24, 12, 20, 23, 21, 14, 2, 10, 13, 11, 4, 17),
        )

        def _check_level(pm: Tuple[int, int, int]) -> None:
            p, d, m = pm
            mod, mod_succ = p ** m, p ** (m + 1)
            # Exact LTE valuation padicValNat p (2^{d * p^{m-1}} - 1) = m and multiplicative order p^m.
            self.assertEqual(_padic_val(p, 2 ** (d * (p ** (m - 1))) - 1), m)
            self.assertEqual(_mult_order(pow(2, d, mod_succ), mod_succ), mod)
            # Full-period bijection and closed form T_d^[j](0) = ((2^{dj} mod p^{m+1}) - 1) / p.
            orbit_mod = tuple(map(lambda j: _odometer_iter_mod(p, m, d, j, 0), range(mod)))
            orbit_cf = tuple(map(lambda j: (pow(2, d * j, mod_succ) - 1) // p, range(mod)))
            self.assertEqual(orbit_mod, orbit_cf)
            self.assertEqual(frozenset(orbit_mod), frozenset(range(mod)))
            self.assertEqual(_odometer_iter_mod(p, m, d, mod, 0), 0)

        specs_p3 = tuple(map(lambda m: (3, 2, m), (1, 2, 3, 4)))
        specs_p5 = tuple(map(lambda m: (5, 4, m), (1, 2, 3)))
        tuple(map(_check_level, specs_p3 + specs_p5))

    def test_sb707_pr_transversal_and_unit_to_all_cold_run_bound(self) -> None:
        def _check_transversal(spec: Tuple[int, int, int, int]) -> None:
            p, d, m, v0 = spec
            mod = p ** m
            def _check_r(r: int) -> None:
                mod_r = p ** r
                win = tuple(map(lambda j: _odometer_iter_mod(p, m, d, j, v0) % mod_r, range(mod_r)))
                self.assertEqual(frozenset(win), frozenset(range(mod_r)))

            tuple(map(_check_r, range(1, m + 1)))
            # Exact r = 1 block counts: 1 non-unit and p - 1 units.
            blk = tuple(map(lambda j: _odometer_iter_mod(p, m, d, j, v0) % p, range(p)))
            self.assertEqual(sum(map(lambda x: 1 if x == 0 else 0, blk)), 1)
            self.assertEqual(sum(map(lambda x: 1 if x != 0 else 0, blk)), p - 1)
            # Sharp unit-to-all cold-run bound (p - 1) * J <= p * J_u + (p - 1) for all J <= p^m.
            def _check_j(j_len: int) -> None:
                j_u = sum(map(lambda j: 1 if _odometer_iter_mod(p, m, d, j, v0) % p != 0 else 0, range(j_len)))
                self.assertLessEqual((p - 1) * j_len, p * j_u + (p - 1))
                self.assertLessEqual(j_len, j_u + (j_u + p - 2) // (p - 1) + 1)

            tuple(map(_check_j, range(min(mod, 25) + 1)))

        tuple(map(_check_transversal, ((3, 2, 3, 0), (3, 2, 3, 7), (5, 4, 2, 0), (5, 4, 2, 11))))

    def test_sb707_td_sum_vs_syracuse_and_escape_witnesses(self) -> None:
        # Exact mean = 1 and T_d-cycle sum parity vs independent Syracuse H_{M+1}.
        def _check_syr_td(spec: Tuple[int, int, int, int]) -> None:
            p, d, alpha, m_prev = spec
            h_prev = _syr_haar_density(p, m_prev, alpha)
            h_next_ind = _syr_haar_density(p, m_prev + 1, alpha)
            h_next_td = _td_cycle_sum_next(p, m_prev, d, alpha, h_prev)
            units_prev = tuple(filter(lambda u: u % p != 0, range(p ** m_prev)))
            units_next = tuple(filter(lambda u: u % p != 0, range(p ** (m_prev + 1))))
            self.assertEqual(sum(map(lambda u: h_prev[u], units_prev), Fraction(0)) / Fraction(len(units_prev)), Fraction(1))
            self.assertEqual(sum(map(lambda u: h_next_ind[u], units_next), Fraction(0)) / Fraction(len(units_next)), Fraction(1))
            self.assertEqual(h_next_ind, h_next_td)

        tuple(map(_check_syr_td, ((3, 2, 1, 1), (3, 2, 1, 2), (3, 2, 2, 1), (3, 2, 2, 2), (5, 4, 1, 1))))

        # Certified SB #707 exact rational Syracuse values and escape lower bounds.
        h3_a1_m2 = _syr_haar_density(3, 2, 1)
        h3_a1_m3 = _syr_haar_density(3, 3, 1)
        h3_a2_m2 = _syr_haar_density(3, 2, 2)
        h5_a1_m2 = _syr_haar_density(5, 2, 1)
        self.assertEqual(h3_a1_m2[7], Fraction(4, 21))
        self.assertEqual(h5_a1_m2[11], Fraction(8824, 209715))
        escape_cases = (
            (3, 1, 2, Fraction(1, 2), 1, Fraction(3, 32), h3_a1_m2[7]),
            (3, 1, 2, Fraction(1, 4), 1, Fraction(3, 64), h3_a1_m2[7]),
            (3, 1, 2, Fraction(1, 10), 1, Fraction(3, 160), h3_a1_m2[7]),
            (3, 1, 2, Fraction(1, 2), 2, Fraction(3, 128), Fraction(3196, 29127)),
            (3, 1, 2, Fraction(1, 2), 4, Fraction(3, 2048), Fraction(64458682283584, 667199944795629)),
            (3, 2, 2, Fraction(1, 2), 2, Fraction(9, 8192), Fraction(8, 455)),
            (3, 2, 2, Fraction(1, 4), 1, Fraction(9, 1024), Fraction(8, 455)),
            (3, 2, 2, Fraction(1, 2), 4, Fraction(9, 2097152), Fraction(605576, 195781985)),
            (5, 1, 4, Fraction(1, 2), 1, Fraction(5, 512), h5_a1_m2[11]),
            (5, 1, 4, Fraction(1, 10), 1, Fraction(1, 512), h5_a1_m2[11]),
            (5, 1, 4, Fraction(1, 2), 3, Fraction(5, 131072), Fraction(346466249868752283930298624, 50706024009129176059868128215)),
            (5, 1, 4, Fraction(1, 10), 2, Fraction(1, 8192), Fraction(346466249868752283930298624, 50706024009129176059868128215)),
        )
        tuple(map(lambda c: self.assertEqual(_exact_escape_lb(c[0], c[1], c[2], c[3], c[4]), c[5]), escape_cases))
        tuple(map(lambda c: self.assertLessEqual(c[5], c[6]), escape_cases))
        # Exact 1-step escape and window-average lower bounds on concrete M = 2 -> 3 (p = 3, alpha = 1).
        h3_a1_m1 = _syr_haar_density(3, 1, 1)
        self.assertLessEqual(_exact_window_avg_lb(3, 1, 2, 3, sum(map(lambda j: h3_a1_m1[_odometer_iter_mod(3, 1, 2, j, 0)], range(3)), Fraction(0)) / Fraction(3)), h3_a1_m2[7])
        self.assertEqual(min(map(lambda u: h3_a1_m3[u], filter(lambda u: u % 3 != 0, range(27)))), min(filter(lambda x: x > 0, h3_a1_m3.values())))
        w_min_3 = sum(map(lambda j: h3_a1_m2[_odometer_iter_mod(3, 2, 2, j, 0)], range(3)), Fraction(0)) / Fraction(3)
        u_test = next(filter(lambda u: u % 3 != 0 and ((4 * u - 1) // 3) % 9 == 0, range(27)))
        self.assertLessEqual(_exact_window_avg_lb(3, 1, 2, 3, w_min_3), h3_a1_m3[u_test])
        self.assertEqual(min(map(lambda u: h3_a2_m2[u], filter(lambda u: u % 3 != 0, range(9)))), Fraction(8, 455))

    def test_decorr_and_coldrun_ast_hygiene_and_apaf(self) -> None:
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


# APAF Bioinformatics | test_disjoint_decorr_and_coldrun_models.py | Approved | 2026-12-27
