"""Dual-interpreter exact `Fraction` tests for Wave 6 multi-window Holder and anti-collision (`SB #716`)."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from itertools import product
from pathlib import Path
from typing import Dict, Tuple
import unittest

from . import TOOLS_DIR
from .test_disjoint_offdiag_carry_covariance_models import (
    _exact_joint_sum_dp,
    _exact_ord_pow,
    _ramanujan_shell_char_sum,
)
from .test_disjoint_single_speed_holder_models import (
    _inv_pos,
    _phi_prime_pow,
    _pow2_cycle,
    _pow_int,
    _sum_frac,
)
from .test_disjoint_windowed_parseval_carry_shell_models import (
    _WordTuple,
    _geom_word_raw,
    _syr_residue,
    _v_p,
)

_SELF_PATH = (
    Path(TOOLS_DIR)
    / "tests"
    / "test_disjoint_multiwindow_and_laststep_anticollision_models.py"
)


def _windowed_geom_lag(q0: Fraction, r: int, lo: int, hi: int, t: int) -> Fraction:
    """Exact unnormalised lag-`t*r` geometric autocorrelation on integers `[lo, hi]`."""
    gap = t * r
    if lo + gap > hi:
        return Fraction(0)
    one_m = Fraction(1) - q0
    pref = one_m * one_m * (q0 ** (2 * (lo - 1) + gap))
    count = hi - lo - gap + 1
    q2 = q0 * q0
    return pref * (Fraction(1) - (q2 ** count)) / (Fraction(1) - q2)


def _exact_lcp_shell_ratio(p: int, x: Fraction, e: int) -> Fraction:
    """Closed-form unwindowed `lcp = b - 1` shell `b + e` ratio at `x = q_0^{ord_p(2)}`."""
    x_prev = x ** _pow_int(p, e - 1)
    x_cur = x ** _pow_int(p, e)
    term = -(x_prev / (Fraction(1) - x_prev)) + Fraction(p) * (x_cur / (Fraction(1) - x_cur))
    return (Fraction(2, p - 1)) * term


def _exact_lcp_total_ratio(p: int, x: Fraction, d: int) -> Fraction:
    """Closed-form unwindowed `lcp = b - 1` total `d`-level off-diagonal ratio."""
    pd_inv = Fraction(1, _pow_int(p, d))
    x_d = x ** _pow_int(p, d)
    term = -pd_inv * (x / (Fraction(1) - x)) + (x_d / (Fraction(1) - x_d))
    return (Fraction(2) / (Fraction(1) - pd_inv)) * term


def _min_bulk_width(pmf: Tuple[Tuple[int, Fraction], ...], target: Fraction) -> int:
    """Exact minimum contiguous interval width `hi - lo` capturing mass `>= target`."""
    vals = tuple(sorted(pmf, key=lambda kv: kv[0]))
    n = len(vals)
    indices = tuple(range(n))

    def _best_from(i: int) -> int:
        ends = tuple(range(i, n))
        valid = tuple(
            filter(
                lambda j: _sum_frac(tuple(map(lambda kv: kv[1], vals[i : j + 1]))) >= target,
                ends,
            )
        )
        if not valid:
            return 10**9
        return vals[valid[0]][0] - vals[i][0]

    return min(map(_best_from, indices))


def _min_two_window_width(pmf: Tuple[Tuple[int, Fraction], ...], target: Fraction) -> int:
    """Exact minimum combined width `(w_1 + w_2)` of two disjoint intervals with mass `>= target`."""
    vals = tuple(sorted(pmf, key=lambda kv: kv[0]))
    n = len(vals)
    intervals = tuple(
        filter(
            lambda ij: ij[0] <= ij[1],
            product(range(n), repeat=2),
        )
    )
    iv_data = tuple(
        map(
            lambda ij: (
                ij[0],
                ij[1],
                vals[ij[1]][0] - vals[ij[0]][0],
                _sum_frac(tuple(map(lambda kv: kv[1], vals[ij[0] : ij[1] + 1]))),
            ),
            intervals,
        )
    )
    single_ok = tuple(map(lambda x: x[2], filter(lambda x: x[3] >= target, iv_data)))
    best_single = min(single_ok) if single_ok else 10**9
    pair_ok = tuple(
        map(
            lambda ab: ab[0][2] + ab[1][2],
            filter(
                lambda ab: ab[0][1] < ab[1][0] and ab[0][3] + ab[1][3] >= target,
                product(iv_data, repeat=2),
            ),
        )
    )
    best_pair = min(pair_ok) if pair_ok else 10**9
    return min(best_single, best_pair)


class TestDisjointMultiwindowAndLaststepAnticollisionModels(unittest.TestCase):
    """Exact `Fraction` unit tests for Wave 6 multi-window Holder and anti-collision (`SB #716`)."""

    def test_universal_decrement_anticollision_inequality(self) -> None:
        primes = (2, 3, 5, 7)
        depths = (1, 2)
        n_val = 4

        def _check_seq(p: int, d: int, g_fn, expect_strict: bool, expect_eq: bool) -> None:
            pd = _pow_int(p, d)
            p_n = p * n_val
            pd_n = pd * n_val
            lhs_p = Fraction(p - 1) * _sum_frac(tuple(map(lambda j: g_fn(p * j), range(1, n_val + 1))))
            rhs_p = _sum_frac(
                tuple(map(g_fn, filter(lambda t: t % p != 0, range(1, p_n + 1))))
            )
            self.assertLessEqual(lhs_p, rhs_p)
            if expect_strict:
                self.assertLess(lhs_p, rhs_p)
            if expect_eq:
                self.assertEqual(lhs_p, rhs_p)

            lhs_pd = Fraction(pd) * _sum_frac(tuple(map(lambda j: g_fn(pd * j), range(1, n_val + 1))))
            rhs_pd = _sum_frac(tuple(map(g_fn, range(1, pd_n + 1))))
            self.assertLessEqual(lhs_pd, rhs_pd)
            if expect_strict:
                self.assertLess(lhs_pd, rhs_pd)
            if expect_eq:
                self.assertEqual(lhs_pd, rhs_pd)

            p_prev = _pow_int(p, d - 1)
            shell_lhs = Fraction(p - 1) * _sum_frac(
                tuple(map(lambda j: g_fn(pd * j), range(1, n_val + 1)))
            )
            shell_rhs = _sum_frac(
                tuple(
                    map(
                        lambda s: g_fn(p_prev * s),
                        filter(lambda s: s % p != 0, range(1, p_n + 1)),
                    )
                )
            )
            self.assertLessEqual(shell_lhs - shell_rhs, Fraction(0))

        def _check_pd(cfg: Tuple[int, int]) -> None:
            p, d = cfg
            m_cap = _pow_int(p, d) * n_val
            _check_seq(p, d, lambda t: Fraction(1, 1) / (Fraction(2) ** t), True, False)
            _check_seq(p, d, lambda t: Fraction(m_cap - t + 1), True, False)
            _check_seq(p, d, lambda t: Fraction(1) if t <= p - 1 else Fraction(0), True, False)
            _check_seq(p, d, lambda _t: Fraction(3, 7), False, True)

        tuple(map(_check_pd, product(primes, depths)))

    def test_windowed_geom_lag_antitone_and_exact_lcp_b_minus_1_sign(self) -> None:
        q_vals = (Fraction(1, 2), Fraction(1, 4), Fraction(2, 3))
        r_vals = (2, 4)
        intervals = ((1, 4), (1, 7), (2, 8), (3, 11))

        def _check_cfg(cfg: Tuple[Fraction, int, Tuple[int, int]]) -> None:
            q0, r, (lo, hi) = cfg
            t_max = ((hi - lo) // r) + 2
            lags = tuple(map(lambda t: _windowed_geom_lag(q0, r, lo, hi, t), range(1, t_max + 1)))
            # Non-negative and antitone in t >= 1.
            tuple(map(lambda x: self.assertGreaterEqual(x, Fraction(0)), lags))
            tuple(
                map(
                    lambda idx: self.assertGreaterEqual(lags[idx], lags[idx + 1]),
                    range(len(lags) - 1),
                )
            )
            p = 3 if r == 2 else 5
            d = 2

            def _check_shell(e: int) -> None:
                pe = _pow_int(p, e)
                pe1 = pe // p
                n_s = (t_max // pe) + 1
                sum_div = _sum_frac(
                    tuple(map(lambda j: _windowed_geom_lag(q0, r, lo, hi, pe * j), range(1, n_s + 1)))
                )
                sum_ndiv = _sum_frac(
                    tuple(
                        map(
                            lambda s: _windowed_geom_lag(q0, r, lo, hi, pe1 * s),
                            filter(lambda s: s % p != 0, range(1, p * n_s + 1)),
                        )
                    )
                )
                val = Fraction(2) * (Fraction(p - 1) * sum_div - sum_ndiv)
                self.assertLessEqual(val, Fraction(0))
                if e == 1 and hi - lo >= r:
                    self.assertLess(val, Fraction(0))

            tuple(map(_check_shell, (1, 2)))

            pd = _pow_int(p, d)
            n_tot = (t_max // pd) + 1
            sum_all = _sum_frac(
                tuple(map(lambda t: _windowed_geom_lag(q0, r, lo, hi, t), range(1, pd * n_tot + 1)))
            )
            sum_pd = _sum_frac(
                tuple(map(lambda j: _windowed_geom_lag(q0, r, lo, hi, pd * j), range(1, n_tot + 1)))
            )
            tot_val = Fraction(2) * (sum_pd - sum_all / Fraction(pd))
            self.assertLessEqual(tot_val, Fraction(0))
            if hi - lo >= r:
                self.assertLess(tot_val, Fraction(0))

        tuple(map(_check_cfg, product(q_vals, r_vals, intervals)))

    def test_exact_nonwieferich_lte_p3_and_p5(self) -> None:
        # p = 3, r = 2, t = 1..27, e = 0..3.
        def _check_p3(te: Tuple[int, int]) -> None:
            t, e = te
            mod = _pow_int(3, 1 + e)
            lhs = pow(2, t * 2, mod) == 1
            rhs = t % _pow_int(3, e) == 0
            self.assertEqual(lhs, rhs)

        tuple(map(_check_p3, product(range(1, 28), range(4))))

        # p = 5, r = 4, t = 1..25, e = 0..2.
        def _check_p5(te: Tuple[int, int]) -> None:
            t, e = te
            mod = _pow_int(5, 1 + e)
            lhs = pow(2, t * 4, mod) == 1
            rhs = t % _pow_int(5, e) == 0
            self.assertEqual(lhs, rhs)

        tuple(map(_check_p5, product(range(1, 26), range(3))))

        # Wieferich prime p = 1093 breaks v_p(2^r - 1) = 1: 1093^2 | 2^364 - 1.
        self.assertEqual(pow(2, 364, 1093), 1)
        self.assertNotEqual(pow(2, 182, 1093), 1)
        self.assertNotEqual(pow(2, 52, 1093), 1)
        self.assertNotEqual(pow(2, 28, 1093), 1)
        self.assertEqual(pow(2, 364, 1093 * 1093), 1)

    def test_exact_closed_form_lcp_b_minus_1_four_regime_and_sb677(self) -> None:
        sh_p3_a1_e1 = _exact_lcp_shell_ratio(3, Fraction(1, 4), 1)
        sh_p3_a1_e2 = _exact_lcp_shell_ratio(3, Fraction(1, 4), 2)
        tot_p3_a1_d1 = _exact_lcp_total_ratio(3, Fraction(1, 4), 1)
        tot_p3_a1_d2 = _exact_lcp_total_ratio(3, Fraction(1, 4), 2)
        self.assertEqual(sh_p3_a1_e1, Fraction(-2, 7))
        self.assertEqual(tot_p3_a1_d1, Fraction(-2, 7))
        self.assertEqual(
            sh_p3_a1_e2,
            Fraction(-1, 63) + Fraction(3, _pow_int(4, 9) - 1),
        )
        # Exact weighted average identity connecting shells e = 1, 2 to total d = 2.
        self.assertEqual(
            tot_p3_a1_d2,
            Fraction(1, 4) * sh_p3_a1_e1 + Fraction(3, 4) * sh_p3_a1_e2,
        )
        self.assertLess(sh_p3_a1_e2, Fraction(0))
        self.assertLess(tot_p3_a1_d2, Fraction(0))

        # Four-regime ordering: p3_a1 < p3_a2 < 0 and p5_a1 < 0.
        sh_p3_a2_e1 = _exact_lcp_shell_ratio(3, Fraction(1, 16), 1)
        sh_p5_a1_e1 = _exact_lcp_shell_ratio(5, Fraction(1, 16), 1)
        self.assertLess(sh_p3_a1_e1, sh_p3_a2_e1)
        self.assertLess(sh_p3_a2_e1, Fraction(0))
        self.assertLess(sh_p5_a1_e1, Fraction(0))

        # SB #677 zero-carry positive contrast: +2 x / (1 - x) > 0 (+2/3 at x = 1/4).
        x_val = Fraction(1, 4)
        sb677_ratio = Fraction(2) * x_val / (Fraction(1) - x_val)
        self.assertEqual(sb677_ratio, Fraction(2, 3))
        self.assertGreater(sb677_ratio, Fraction(0))

    def test_exact_syracuse_prefix_word_lcp_b_minus_1_matches_theory(self) -> None:
        q0 = Fraction(1, 2)

        def _check_word_family(
            p: int, b: int, d: int, fixed: _WordTuple, lo: int, hi: int, vary_first: bool,
        ) -> None:
            r = (2 if p == 3 else 4) if vary_first else _exact_ord_pow(p, b)
            pb = _pow_int(p, b)
            pd = _pow_int(p, d)
            mod = pb * pd
            fix_wt = _geom_word_raw(q0, fixed)
            ks = tuple(range(lo, hi + 1))
            words = tuple(map(lambda k: ((k,) + fixed) if vary_first else (fixed + (k,)), ks))
            weights = tuple(map(lambda w: _geom_word_raw(q0, w), words))
            fine_imgs = tuple(map(lambda w: _syr_residue(p, mod, w), words))
            coarse_imgs = tuple(map(lambda y: y % pb, fine_imgs))
            idx_pairs = tuple(
                filter(lambda ij: ij[0] != ij[1], product(range(len(words)), repeat=2))
            )

            # Non-mod-r differences do not even collide mod p^b.
            non_mod_r = tuple(filter(lambda ij: (ks[ij[0]] - ks[ij[1]]) % r != 0, idx_pairs))
            tuple(
                map(
                    lambda ij: self.assertNotEqual(coarse_imgs[ij[0]], coarse_imgs[ij[1]]),
                    non_mod_r,
                )
            )

            # Exact total off-diagonal carry sum matches windowed_geom_lag.
            exact_tot = _sum_frac(
                tuple(
                    map(
                        lambda ij: weights[ij[0]]
                        * weights[ij[1]]
                        * (
                            (Fraction(1) if fine_imgs[ij[0]] == fine_imgs[ij[1]] else Fraction(0))
                            - Fraction(1, pd)
                        ),
                        filter(
                            lambda ij: coarse_imgs[ij[0]] == coarse_imgs[ij[1]],
                            idx_pairs,
                        ),
                    )
                )
            )
            t_hi = ((hi - lo) // r) + 1
            sum_all = _sum_frac(
                tuple(map(lambda t: _windowed_geom_lag(q0, r, lo, hi, t), range(1, t_hi + 1)))
            )
            sum_pd = _sum_frac(
                tuple(
                    map(
                        lambda j: _windowed_geom_lag(q0, r, lo, hi, pd * j),
                        range(1, (t_hi // pd) + 2),
                    )
                )
            )
            theory_tot = (fix_wt * fix_wt) * Fraction(2) * (sum_pd - sum_all / Fraction(pd))
            self.assertEqual(exact_tot, theory_tot)
            self.assertLess(exact_tot, Fraction(0))

            # Per-shell exact match for every e = 1..d.
            def _check_shell(e: int) -> None:
                k_shell = b + e
                pe = _pow_int(p, e)
                pe1 = pe // p
                phi_prev = _phi_prime_pow(p, k_shell - 1)
                exact_sh = _sum_frac(
                    tuple(
                        map(
                            lambda ij: weights[ij[0]]
                            * weights[ij[1]]
                            * _ramanujan_shell_char_sum(
                                p, k_shell, fine_imgs[ij[0]], fine_imgs[ij[1]]
                            ),
                            filter(
                                lambda ij: coarse_imgs[ij[0]] == coarse_imgs[ij[1]],
                                idx_pairs,
                            ),
                        )
                    )
                )
                sh_div = _sum_frac(
                    tuple(
                        map(
                            lambda j: _windowed_geom_lag(q0, r, lo, hi, pe * j),
                            range(1, (t_hi // pe) + 2),
                        )
                    )
                )
                sh_ndiv = _sum_frac(
                    tuple(
                        map(
                            lambda s: _windowed_geom_lag(q0, r, lo, hi, pe1 * s),
                            filter(lambda s: s % p != 0, range(1, (t_hi // pe1) + 2)),
                        )
                    )
                )
                theory_sh = (
                    (fix_wt * fix_wt)
                    * Fraction(2 * phi_prev)
                    * (Fraction(p - 1) * sh_div - sh_ndiv)
                )
                self.assertEqual(exact_sh, theory_sh)
                self.assertLess(exact_sh, Fraction(0))

            tuple(map(_check_shell, range(1, d + 1)))

        # SB #715/#716 alignment: varying the p^{b-1}-coefficient step (k,) + suffix has period r = ord_p(2).
        _check_word_family(3, 3, 1, (1, 2), 5, 9, True)
        _check_word_family(3, 3, 2, (1, 2), 5, 13, True)
        _check_word_family(3, 3, 1, (2, 1), 4, 12, True)
        _check_word_family(3, 3, 2, (2, 1), 4, 12, True)
        _check_word_family(5, 2, 1, (1,), 4, 12, True)
        # Complement: varying the global last step prefix + (k,) has period ord_{p^b}(2).
        _check_word_family(3, 3, 1, (1, 2), 5, 45, False)
        _check_word_family(3, 3, 2, (1, 2), 5, 65, False)
        _check_word_family(3, 2, 1, (1,), 4, 24, False)
        _check_word_family(3, 2, 2, (2,), 4, 26, False)
        _check_word_family(5, 2, 1, (1,), 4, 48, False)

    def test_bulk_mode_holder_escape_on_bimodal_pmf(self) -> None:
        pmf = ((6, Fraction(1, 2)), (16, Fraction(1, 2)))
        self.assertEqual(_sum_frac(tuple(map(lambda kv: kv[1], pmf))), Fraction(1))
        # Single-interval 27/28 coverage must span width 10 ([6, 16]).
        w1 = _min_bulk_width(pmf, Fraction(27, 28))
        self.assertEqual(w1, 10)
        # Bulk window [16, 16] has c_bulk = 1/2 and width 0.
        c_bulk = pmf[1][1]
        self.assertEqual(c_bulk, Fraction(1, 2))
        self.assertEqual(_min_bulk_width(pmf, c_bulk), 0)

        # Concrete carry-escape check on I_bulk with H_d >= 0 discarding pole peak.
        h_b_x0 = Fraction(1, 5)
        tau = Fraction(1, 4)
        mu_bulk = (Fraction(3, 4), Fraction(1, 4))
        h_d_vals = (Fraction(1, 3) * h_b_x0, Fraction(0))
        bad_mass = mu_bulk[1]
        self.assertLessEqual(bad_mass, c_bulk / 2)
        bulk_sum = _sum_frac(tuple(map(lambda mh: mh[0] * mh[1], zip(mu_bulk, h_d_vals))))
        # Even if pole contributes 0, H_{b+d} >= c_bulk * bulk_sum >= (c_bulk / 2) * tau * H_b(x_0).
        h_bd_lower = c_bulk * bulk_sum
        self.assertGreaterEqual(h_bd_lower, (c_bulk / 2) * tau * h_b_x0)

    def test_multi_window_union_holder_escape_factor_k(self) -> None:
        # Union bad-set cardinality bound for K = 2 shifted copies of B_d.
        b_d = frozenset((1, 4, 7))
        shift_1 = frozenset(map(lambda u: (u + 2) % 9, b_d))
        shift_2 = frozenset(map(lambda u: (u + 5) % 9, b_d))
        self.assertLessEqual(len(shift_1.union(shift_2)), 2 * len(b_d))

        # Exact rational K^{1/q'} check at K = 2, q = 3/2, q' = 3: 2^{1/3} < 1.26.
        self.assertLess(Fraction(2), Fraction(126, 100) ** 3)

        # Bimodal PMF: K = 1 fails width < 10, while K = 2 covers 100% with width 0.
        pmf = ((6, Fraction(1, 2)), (16, Fraction(1, 2)))
        self.assertEqual(_min_bulk_width(pmf, Fraction(27, 28)), 10)
        self.assertEqual(_min_two_window_width(pmf, Fraction(27, 28)), 0)

        # Exact union Holder escape bound with K = 2 and constant factor 2^{1/q'}.
        c0 = Fraction(1)
        delta0 = Fraction(1, 28)
        tau = Fraction(1, 4)
        h_b_x0 = Fraction(1, 5)
        bad_mass_union = Fraction(1, 4)
        self.assertLessEqual(bad_mass_union, (c0 - delta0) / 2)
        h_bd_lower = (c0 - delta0 - bad_mass_union) * tau * h_b_x0
        self.assertGreaterEqual(h_bd_lower, ((c0 - delta0) / 2) * tau * h_b_x0)

    def test_exact_b4_b5_syracuse_pmf_jbulk_and_j2_escapes(self) -> None:
        p, b, q0 = 3, 4, Fraction(1, 2)
        mod = _pow_int(p, b)
        inv2 = pow(2, -1, mod)
        s_max = 16
        dp = _exact_joint_sum_dp(p, b, s_max + 1, q0)

        # Exact zero-truncation m0 mass for every unit mod 3^b via cyclic pushforward.
        length = _phi_prime_pow(p, b)
        cyc = _pow2_cycle(mod, length)
        inv_c = _inv_pos(cyc)
        w_lut = tuple(
            map(
                lambda r: (Fraction(1) - q0) * (q0 ** (r - 1)) / (Fraction(1) - (q0 ** length)),
                range(1, length + 1),
            )
        )

        def _m0_step(dist: Dict[int, Fraction], _i: int) -> Dict[int, Fraction]:
            def _upd_u(acc: Dict[int, Fraction], u: int) -> Dict[int, Fraction]:
                pu = dist[u]
                j0 = inv_c[(p * u + 1) % mod]

                def _upd_r(inner: Dict[int, Fraction], r: int) -> Dict[int, Fraction]:
                    dst = cyc[(j0 - r) % length]
                    inner[dst] = inner.get(dst, Fraction(0)) + pu * w_lut[r - 1]
                    return inner

                return reduce(_upd_r, range(1, length + 1), acc)

            return reduce(_upd_u, cyc, dict(map(lambda v: (v, Fraction(0)), cyc)))

        m0_map = reduce(
            _m0_step,
            range(b),
            dict(map(lambda v: (v, Fraction(1) if v == 1 else Fraction(0)), cyc)),
        )
        self.assertEqual(_sum_frac(tuple(m0_map.values())), Fraction(1))

        def _cond_pmf(u: int, cap: int) -> Tuple[Tuple[int, Fraction], ...]:
            mu = m0_map[u]
            body = tuple(
                map(lambda s: (s, dp.get((u, s), Fraction(0)) / mu), range(b, cap + 1))
            )
            rem = Fraction(1) - _sum_frac(tuple(map(lambda kv: kv[1], body)))
            self.assertGreaterEqual(rem, Fraction(0))
            return body

        off_shell = tuple(filter(lambda u: u % p != 1, cyc))

        def _check_off(u: int) -> Tuple[int, int]:
            u_half = (u * inv2) % mod
            self.assertEqual(m0_map[u_half], q0 * m0_map[u])
            pmf_u = _cond_pmf(u, s_max)
            pmf_h = _cond_pmf(u_half, s_max + 1)
            # Exact +1 shift of conditional PMF body on off-shell halving.
            tuple(
                map(
                    lambda s: self.assertEqual(
                        dp.get((u_half, s + 1), Fraction(0)) / m0_map[u_half],
                        dp.get((u, s), Fraction(0)) / m0_map[u],
                    ),
                    range(b, s_max + 1),
                )
            )
            mass_u = _sum_frac(tuple(map(lambda kv: kv[1], pmf_u)))
            hit_bulk = 0
            hit_two = 0
            if mass_u >= Fraction(1, 2):
                hit_bulk = 1
                self.assertEqual(
                    _min_bulk_width(pmf_h, Fraction(1, 2)),
                    _min_bulk_width(pmf_u, Fraction(1, 2)),
                )
            if mass_u >= Fraction(27, 28):
                hit_two = 1
                self.assertEqual(
                    _min_two_window_width(pmf_h, Fraction(27, 28)),
                    _min_two_window_width(pmf_u, Fraction(27, 28)),
                )
            return hit_bulk, hit_two

        hits = tuple(map(_check_off, off_shell))
        self.assertGreater(sum(map(lambda h: h[0], hits)), 0)
        self.assertGreater(sum(map(lambda h: h[1], hits)), 0)

    def test_ast_zero_loop_and_hygiene(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        nodes = tuple(ast.walk(ast.parse(src, filename=str(_SELF_PATH))))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())


# APAF Bioinformatics | test_disjoint_multiwindow_and_laststep_anticollision_models.py | Approved | 2026-12-27
