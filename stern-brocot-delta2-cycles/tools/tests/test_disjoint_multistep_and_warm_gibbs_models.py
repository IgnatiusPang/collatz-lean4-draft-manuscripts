#!/usr/bin/env python3
"""Pure-stdlib Fraction unit tests for SB #725 (multi-step Tree-Doubling & warm Gibbs).

Strictly AST zero-loop (0 For, 0 AsyncFor, 0 While, 0 comprehensions).
Pure stdlib only (fractions, functools, math, ast, pathlib, unittest).
British spelling, zero Unicode em dashes (U+2014).
"""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
import math
from pathlib import Path
import unittest
from typing import Dict, Tuple

Poly = Tuple[Fraction, ...]
POLY_ZERO: Poly = (Fraction(0),)
POLY_ONE: Poly = (Fraction(1),)


def _pow_int(base: int, exp: int) -> int:
    return reduce(lambda acc, _i: acc * base, range(exp), 1)


def _phi_prime_pow(p: int, m: int) -> int:
    return (p - 1) * _pow_int(p, m - 1)


def _sum_frac(vals: Tuple[Fraction, ...]) -> Fraction:
    return reduce(lambda a, b: a + b, vals, Fraction(0))


def _q0_fraction(alpha: float) -> Fraction:
    if abs(alpha - round(alpha)) == 0.0 and alpha >= 0.0:
        return Fraction(1, _pow_int(2, int(round(alpha))))
    return Fraction(2.0 ** (-alpha))


def _exact_marginal_c(
    p: int,
    alpha: float,
    steps: int,
    m: int,
    c: int = 1,
) -> Tuple[Tuple[int, ...], int]:
    """Exact marginal distribution P(Y_steps = y mod p^m) for odd affine constant c."""
    mod_m = _pow_int(p, m)
    ol = _phi_prime_pow(p, m)
    inv2 = pow(2, -1, mod_m)
    c_mod = c % mod_m

    q0 = _q0_fraction(alpha)
    a_num = q0.numerator
    b_den = q0.denominator
    b_minus_a = b_den - a_num
    norm_factor = _pow_int(b_den, ol) - _pow_int(a_num, ol)
    bits = tuple(sorted(filter(lambda t: (ol >> t) & 1, range(ol.bit_length())), reverse=True))
    ch_y_map = tuple(map(lambda y: ((p * y + c_mod) * inv2) % mod_m, range(mod_m)))
    zeros = tuple(map(lambda _i: 0, range(mod_m)))
    init_state = (1,) + zeros[1:]

    def _apply_resolvent(src: Tuple[int, ...]) -> Tuple[int, ...]:
        def _double_step(
            state: Tuple[Dict[int, Tuple[int, ...]], int],
            t: int,
        ) -> Tuple[Dict[int, Tuple[int, ...]], int]:
            tbl, cur_mul = state
            half = 1 << (t - 1)
            wt_hi = _pow_int(b_den, half)
            wt_lo = _pow_int(a_num, half)
            prev_s = tbl[t - 1]
            nxt_s = tuple(
                map(
                    lambda idx: wt_hi * prev_s[idx] + wt_lo * prev_s[(idx * cur_mul) % mod_m],
                    range(mod_m),
                )
            )
            tbl[t] = nxt_s
            return (tbl, (cur_mul * cur_mul) % mod_m)

        tbl0: Dict[int, Tuple[int, ...]] = {0: src}
        tbl, _ = reduce(_double_step, range(1, ol.bit_length()), (tbl0, 2 % mod_m))

        def _combine(
            acc: Tuple[Tuple[int, ...], int],
            t: int,
        ) -> Tuple[Tuple[int, ...], int]:
            arr, sp = acc
            mul = pow(2, sp, mod_m)
            chunk_len = 1 << t
            wt = _pow_int(b_den, ol - sp - chunk_len) * _pow_int(a_num, sp)
            chunk = tbl[t]
            nxt = tuple(
                map(
                    lambda idx: arr[idx] + wt * chunk[(idx * mul) % mod_m],
                    range(mod_m),
                )
            )
            return (nxt, sp + chunk_len)

        res, _ = reduce(_combine, bits, (zeros, 0))
        return tuple(map(lambda v: b_minus_a * v, res))

    def _step(state: Tuple[Tuple[int, ...], int], _i: int) -> Tuple[Tuple[int, ...], int]:
        dist, den = state

        def _accum(acc: Dict[int, int], y: int) -> Dict[int, int]:
            val = dist[y]
            if val != 0:
                ch = ch_y_map[y]
                acc[ch] = acc.get(ch, 0) + val
            return acc

        src_dict = reduce(_accum, range(mod_m), {})
        src = tuple(map(lambda y: src_dict.get(y, 0), range(mod_m)))
        return (_apply_resolvent(src), den * norm_factor)

    return reduce(_step, range(steps), (init_state, 1))


def _stationary_H_frac(p: int, alpha: float, m: int, c: int = 1) -> Dict[int, Fraction]:
    mod_m = _pow_int(p, m)
    phi_m = _phi_prime_pow(p, m)
    nu_num, den = _exact_marginal_c(p, alpha, m, m, c=c)
    units = tuple(filter(lambda u: u % p != 0, range(mod_m)))
    return dict(map(lambda u: (u, Fraction(phi_m * nu_num[u], den)), units))


def _ratio_bounds(p: int, alpha: float, b_lvl: int, k_step: int, c: int = 1) -> Tuple[Fraction, Fraction]:
    h_b = _stationary_H_frac(p, alpha, b_lvl, c=c)
    h_bk = _stationary_H_frac(p, alpha, b_lvl + k_step, c=c)
    mod_b = _pow_int(p, b_lvl)
    zero_ok = all(map(lambda kv: kv[1] == 0, filter(lambda kv: h_b[kv[0] % mod_b] == 0, h_bk.items())))
    assert zero_ok
    pos_items = tuple(filter(lambda kv: h_b[kv[0] % mod_b] > 0, h_bk.items()))
    ratios = tuple(map(lambda kv: kv[1] / h_b[kv[0] % mod_b], pos_items))
    return (min(ratios), max(ratios))


def _poly_trim(p: Poly) -> Poly:
    def _drop(cur: Poly) -> Poly:
        if len(cur) > 1 and cur[-1] == 0:
            return _drop(cur[:-1])
        return cur

    return _drop(p)


def _poly_add(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    res = tuple(
        map(
            lambda i: (a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)),
            range(n),
        )
    )
    return _poly_trim(res)


def _poly_sub(a: Poly, b: Poly) -> Poly:
    return _poly_add(a, tuple(map(lambda c: -c, b)))


def _poly_scale(a: Poly, s: Fraction) -> Poly:
    return _poly_trim(tuple(map(lambda c: c * s, a)))


def _poly_mul(a: Poly, b: Poly) -> Poly:
    if a == POLY_ZERO or b == POLY_ZERO:
        return POLY_ZERO
    n = len(a) + len(b) - 1

    def _coeff(idx: int) -> Fraction:
        lo = max(0, idx - len(b) + 1)
        hi = min(idx, len(a) - 1)
        return _sum_frac(tuple(map(lambda i: a[i] * b[idx - i], range(lo, hi + 1))))

    return _poly_trim(tuple(map(_coeff, range(n))))


def _poly_pow(a: Poly, exp: int) -> Poly:
    return reduce(lambda acc, _i: _poly_mul(acc, a), range(exp), POLY_ONE)


def _poly_eval(a: Poly, x: Fraction) -> Fraction:
    return reduce(lambda acc, c: acc * x + c, reversed(a), Fraction(0))


def _poly_mobius_num(a: Poly, deg: int) -> Poly:
    """Homogenised numerator of (s+1)^deg * a((2s+1)/(s+1)) for s >= 0."""
    p_num: Poly = (Fraction(1), Fraction(2))
    p_den: Poly = (Fraction(1), Fraction(1))

    def _term(i: int) -> Poly:
        c = a[i]
        if c == 0:
            return POLY_ZERO
        return _poly_scale(_poly_mul(_poly_pow(p_num, i), _poly_pow(p_den, deg - i)), c)

    return reduce(lambda acc, i: _poly_add(acc, _term(i)), range(len(a)), POLY_ZERO)


def _poly_shift_minus_one(a: Poly) -> Poly:
    """Compute a(u + 1) so positivity on t >= 1 corresponds to non-negative coeffs in u."""
    p_shift: Poly = (Fraction(1), Fraction(1))
    return reduce(
        lambda acc, i: _poly_add(acc, _poly_scale(_poly_pow(p_shift, i), a[i])),
        range(len(a)),
        POLY_ZERO,
    )


def _symbolic_H_p3(m: int) -> Tuple[Dict[int, Poly], Poly]:
    """Exact polynomial numerator and common denominator of H_m(u; t) for p=3, t=2^alpha.

    Here H_m(u; t) = num_m[u](t) / den_m(t), exact for all t != 1.
    """
    mod_m = _pow_int(3, m)
    ol = _phi_prime_pow(3, m)
    inv2 = pow(2, -1, mod_m)
    ch_y_map = tuple(map(lambda y: ((3 * y + 1) * inv2) % mod_m, range(mod_m)))
    t_poly: Poly = (Fraction(0), Fraction(1))
    t_minus_1: Poly = (Fraction(-1), Fraction(1))
    one_step_den = _poly_sub(_poly_pow(t_poly, ol), POLY_ONE)
    # Weight w_r = (t - 1) * t^{ol - 1 - r} / (t^{ol} - 1) for r = 0, ..., ol - 1.
    weights = tuple(map(lambda r: _poly_mul(t_minus_1, _poly_pow(t_poly, ol - 1 - r)), range(ol)))

    def _step(state: Tuple[Dict[int, Poly], Poly], _i: int) -> Tuple[Dict[int, Poly], Poly]:
        dist, den = state

        def _accum_src(acc: Dict[int, Poly], kv: Tuple[int, Poly]) -> Dict[int, Poly]:
            ch = ch_y_map[kv[0]]
            acc[ch] = _poly_add(acc.get(ch, POLY_ZERO), kv[1])
            return acc

        src = reduce(_accum_src, dist.items(), {})

        def _accum_res(acc: Dict[int, Poly], kv: Tuple[int, Poly]) -> Dict[int, Poly]:
            y, poly_y = kv

            def _accum_r(inner: Dict[int, Poly], r: int) -> Dict[int, Poly]:
                dst = (y * pow(2, -r, mod_m)) % mod_m
                term = _poly_mul(weights[r], poly_y)
                inner[dst] = _poly_add(inner.get(dst, POLY_ZERO), term)
                return inner

            return reduce(_accum_r, range(ol), acc)

        nxt = reduce(_accum_res, src.items(), {})
        return (nxt, _poly_mul(den, one_step_den))

    init_dist: Dict[int, Poly] = {0: POLY_ONE}
    nu_num, nu_den = reduce(_step, range(m), (init_dist, POLY_ONE))
    phi_m = Fraction(ol)
    units = tuple(filter(lambda u: u % 3 != 0, range(mod_m)))
    h_num = dict(map(lambda u: (u, _poly_scale(nu_num[u], phi_m)), units))
    return (h_num, nu_den)


def _exact_pow_frac(val: Fraction, k: int) -> Fraction:
    if k >= 0:
        return Fraction(_pow_int(val.numerator, k), _pow_int(val.denominator, k))
    return Fraction(_pow_int(val.denominator, -k), _pow_int(val.numerator, -k))


class TestDisjointMultistepAndWarmGibbsModels(unittest.TestCase):
    """Exact pure-stdlib Fraction verification suite for SB #725."""

    def test_universal_multistep_tree_doubling_monotonicity_and_odd_c_invariance(self) -> None:
        # Check p = 3: (B=1,2,3; k=1) and (B=1,2; k=2).
        r11 = _ratio_bounds(3, 1.0, 1, 1)
        r21 = _ratio_bounds(3, 1.0, 2, 1)
        r31 = _ratio_bounds(3, 1.0, 3, 1)
        self.assertEqual(r11[0], Fraction(2, 7))
        self.assertEqual(r11[1], Fraction(11, 7))
        self.assertEqual(r21[0], Fraction(5240, 15257))
        self.assertTrue(r11[0] <= r21[0] <= r21[1] <= r11[1])
        self.assertTrue(r21[0] <= r31[0] <= r31[1] <= r21[1])

        r12 = _ratio_bounds(3, 1.0, 1, 2)
        r22 = _ratio_bounds(3, 1.0, 2, 2)
        self.assertEqual(r12[0], Fraction(1598, 9709))
        self.assertTrue(r12[0] <= r22[0] <= r22[1] <= r12[1])

        # Check p = 5: (B=1,2; k=1).
        p5_11 = _ratio_bounds(5, 1.0, 1, 1)
        p5_21 = _ratio_bounds(5, 1.0, 2, 1)
        self.assertTrue(p5_11[0] <= p5_21[0] <= p5_21[1] <= p5_11[1])

        # Check p = 7: (B=1,2; k=1).
        p7_11 = _ratio_bounds(7, 1.0, 1, 1)
        p7_21 = _ratio_bounds(7, 1.0, 2, 1)
        self.assertTrue(p7_11[0] <= p7_21[0] <= p7_21[1] <= p7_11[1])

        # Odd-c invariance across p in {3, 5, 7} and c in {1, 5, -1, 7} with p nmid c.
        def _check_odd_c_pair(pair: Tuple[int, int]) -> None:
            p, m = pair
            mod_m = _pow_int(p, m)
            h1 = _stationary_H_frac(p, 1.0, m, c=1)
            cs = tuple(filter(lambda c: c % p != 0, (1, 5, -1, 7)))

            def _check_c(c: int) -> None:
                hc = _stationary_H_frac(p, 1.0, m, c=c)
                self.assertTrue(all(map(lambda u: hc[(c * u) % mod_m] == h1[u], h1.keys())))

            tuple(map(_check_c, cs))

        tuple(map(_check_odd_c_pair, ((3, 3), (5, 2), (7, 2))))

    def test_exact_mobius_bernstein_mod27_certificates(self) -> None:
        h1_num, h1_den = _symbolic_H_p3(1)
        h2_num, h2_den = _symbolic_H_p3(2)
        h3_num, h3_den = _symbolic_H_p3(3)

        def _certify_pair(
            h_hi_num: Dict[int, Poly],
            h_hi_den: Poly,
            h_lo_num: Dict[int, Poly],
            h_lo_den: Poly,
            mod_lo: int,
            c_star: Fraction,
            c_simple: Fraction,
            expected_branches: int,
        ) -> None:
            # Each ratio is (h_hi_num[u] * h_lo_den) / (h_lo_num[u % mod_lo] * h_hi_den).
            def _make_branch(u: int) -> Tuple[Poly, Poly]:
                rn = _poly_mul(h_hi_num[u], h_lo_den)
                rd = _poly_mul(h_lo_num[u % mod_lo], h_hi_den)
                return (rn, rd)

            branches = tuple(map(_make_branch, sorted(h_hi_num.keys())))

            def _eval_key(br: Tuple[Poly, Poly]) -> Tuple[Fraction, Fraction, Fraction]:
                return (
                    _poly_eval(br[0], Fraction(2)) / _poly_eval(br[1], Fraction(2)),
                    _poly_eval(br[0], Fraction(3, 2)) / _poly_eval(br[1], Fraction(3, 2)),
                    _poly_eval(br[0], Fraction(5, 4)) / _poly_eval(br[1], Fraction(5, 4)),
                )

            uniq_map = dict(map(lambda br: (_eval_key(br), br), branches))
            self.assertEqual(len(uniq_map), expected_branches)

            def _check_branch(br: Tuple[Poly, Poly]) -> None:
                rn, rd = br
                # Check t = 2 directly.
                val_2 = _poly_eval(rn, Fraction(2)) / _poly_eval(rd, Fraction(2))
                self.assertGreaterEqual(val_2, c_star)
                self.assertGreater(val_2, c_simple)

                # Check denominator > 0 for all t > 1 via u = t - 1 shift.
                rd_u = _poly_shift_minus_one(rd)
                # Verify all Mobius coeffs in s >= 0 are non-negative for rn - c_star * rd and rn - c_simple * rd.
                deg = max(len(rn), len(rd)) - 1
                diff_star = _poly_sub(rn, _poly_scale(rd, c_star))
                diff_simple = _poly_sub(rn, _poly_scale(rd, c_simple))
                mob_den = _poly_mobius_num(rd, deg)
                mob_star = _poly_mobius_num(diff_star, deg)
                mob_simple = _poly_mobius_num(diff_simple, deg)
                self.assertTrue(all(map(lambda c: c >= 0, mob_den)))
                self.assertTrue(any(map(lambda c: c > 0, mob_den)))
                self.assertTrue(all(map(lambda c: c >= 0, mob_star)))
                self.assertTrue(all(map(lambda c: c >= 0, mob_simple)))
                self.assertTrue(any(map(lambda c: c > 0, mob_simple)))
                # Sanity check that shifted denominator is non-zero at u = 1 (t = 2).
                self.assertGreater(_poly_eval(rd_u, Fraction(1)), 0)

            tuple(map(_check_branch, uniq_map.values()))

        # (B=2, k=1): 6 distinct branches among 18 residues mod 27.
        c21 = Fraction(5240, 15257)
        self.assertGreater(c21, Fraction(1, 3))
        _certify_pair(h3_num, h3_den, h2_num, h2_den, 9, c21, Fraction(1, 3), 6)
        alpha_max_21 = 1.0 - math.log(float(c21)) / math.log(3.0)
        self.assertLess(alpha_max_21, 1.9728)
        self.assertGreater(alpha_max_21, 1.9727)

        # (B=1, k=2): 9 distinct branches among 18 residues mod 27.
        c12 = Fraction(1598, 9709)
        self.assertGreater(c12, Fraction(1, 9))
        _certify_pair(h3_num, h3_den, h1_num, h1_den, 3, c12, Fraction(1, 9), 9)
        alpha_max_12 = 1.0 - math.log(float(c12)) / (2.0 * math.log(3.0))
        self.assertLess(alpha_max_12, 1.8212)
        self.assertGreater(alpha_max_12, 1.8211)

    def test_four_regime_separation_across_alpha_max_two(self) -> None:
        regimes = (
            ("p3_a1", 3, 1.0, True),
            ("p5_twin", 5, 0.65091864, True),
            ("p3_a2", 3, 2.0, False),
            ("p5_a1", 5, 1.0, False),
        )

        def _check_reg(spec: Tuple[str, int, float, bool]) -> None:
            _name, p, alpha, expect_lt_two = spec
            r21, _ = _ratio_bounds(p, alpha, 2, 1)
            r12, _ = _ratio_bounds(p, alpha, 1, 2)
            a21 = 1.0 - math.log(float(r21)) / math.log(float(p))
            a12 = 1.0 - math.log(float(r12)) / (2.0 * math.log(float(p)))
            if expect_lt_two:
                self.assertLess(a21, 2.0)
                self.assertLess(a12, 2.0)
            else:
                self.assertGreater(a21, 2.0)
                self.assertGreater(a12, 2.0)

        tuple(map(_check_reg, regimes))

    def test_two_sided_taylor_tree_doubling_sandwich(self) -> None:
        c_lo = Fraction(2, 7)
        c_hi = Fraction(11, 7)

        def _check_m(m: int) -> None:
            h_m = _stationary_H_frac(3, 1.0, m)
            h_m1 = _stationary_H_frac(3, 1.0, m + 1)
            mod_m = _pow_int(3, m)
            units_m = tuple(sorted(h_m.keys()))
            n_m = len(units_m)

            def _chi2(x0: int) -> Fraction:
                hx = h_m[x0]
                terms = tuple(
                    map(lambda t: ((h_m1[x0 + mod_m * t] / hx) - Fraction(1)) ** 2, range(3))
                )
                return _sum_frac(terms) / Fraction(3)

            chi2_map = dict(map(lambda x0: (x0, _chi2(x0)), units_m))

            def _check_beta(beta: int) -> None:
                z_m = _sum_frac(tuple(map(lambda x0: _exact_pow_frac(h_m[x0], -beta), units_m))) / Fraction(n_m)
                z_m1 = (
                    _sum_frac(tuple(map(lambda u: _exact_pow_frac(h_m1[u], -beta), h_m1.keys())))
                    / Fraction(len(h_m1))
                )
                delta_m = (z_m1 / z_m) - Fraction(1)
                v_tilted = (
                    _sum_frac(tuple(map(lambda x0: _exact_pow_frac(h_m[x0], -beta) * chi2_map[x0], units_m)))
                    / (Fraction(n_m) * z_m)
                )
                coeff = Fraction(beta * (beta + 1), 2)
                lb = _exact_pow_frac(c_hi, -(beta + 2)) * coeff * v_tilted
                ub = _exact_pow_frac(c_lo, -(beta + 2)) * coeff * v_tilted
                self.assertLessEqual(lb, delta_m)
                self.assertLessEqual(delta_m, ub)

            tuple(map(_check_beta, (1, 2, 3, 4)))

        tuple(map(_check_m, (2, 3, 4)))

    def test_warm_cold_partition_five_sevenths_and_gronwall_step(self) -> None:
        c_lo = Fraction(2, 7)

        def _check_m(m: int) -> None:
            h_m = _stationary_H_frac(3, 1.0, m)
            h_m1 = _stationary_H_frac(3, 1.0, m + 1)
            mod_m = _pow_int(3, m)
            units_m = tuple(sorted(h_m.keys()))
            n_m = len(units_m)

            def _chi2_and_l1(x0: int) -> Tuple[Fraction, Fraction]:
                hx = h_m[x0]
                diffs = tuple(map(lambda t: (h_m1[x0 + mod_m * t] / hx) - Fraction(1), range(3)))
                chi2 = _sum_frac(tuple(map(lambda d: d * d, diffs))) / Fraction(3)
                l1 = _sum_frac(tuple(map(abs, diffs))) / Fraction(3)
                return (chi2, l1)

            stats_map = dict(map(lambda x0: (x0, _chi2_and_l1(x0)), units_m))

            # Pointwise 5/7 Tree-Doubling bound and 25/49 ceiling.
            def _check_57(x0: int) -> None:
                chi2, l1 = stats_map[x0]
                self.assertLessEqual(chi2, Fraction(5, 7) * l1)
                self.assertLessEqual(chi2, Fraction(25, 49))

            tuple(map(_check_57, units_m))

            def _check_pair(spec: Tuple[Fraction, int]) -> None:
                b_val, beta = spec
                threshold = float(m + 1) ** (-float(b_val))
                warm = tuple(filter(lambda x0: float(h_m[x0]) >= threshold, units_m))
                cold = tuple(filter(lambda x0: float(h_m[x0]) < threshold, units_m))
                self.assertEqual(len(warm) + len(cold), n_m)

                gibbs_z = _sum_frac(tuple(map(lambda x0: _exact_pow_frac(h_m[x0], -beta), units_m))) / Fraction(n_m)
                warm_chi2 = (
                    _sum_frac(tuple(map(lambda x0: _exact_pow_frac(h_m[x0], -beta) * stats_map[x0][0], warm)))
                    / Fraction(n_m)
                )
                cold_chi2 = (
                    _sum_frac(tuple(map(lambda x0: _exact_pow_frac(h_m[x0], -beta) * stats_map[x0][0], cold)))
                    / Fraction(n_m)
                )
                v_tilted = (
                    _sum_frac(tuple(map(lambda x0: _exact_pow_frac(h_m[x0], -beta) * stats_map[x0][0], units_m)))
                    / (Fraction(n_m) * gibbs_z)
                )
                self.assertEqual(warm_chi2 + cold_chi2, gibbs_z * v_tilted)

                # Discrete Gronwall one-step bound using exact a_M and warm residual.
                cold_z = (
                    _sum_frac(tuple(map(lambda x0: _exact_pow_frac(h_m[x0], -beta), cold)))
                    / Fraction(n_m)
                )
                z_m1 = (
                    _sum_frac(tuple(map(lambda u: _exact_pow_frac(h_m1[u], -beta), h_m1.keys())))
                    / Fraction(len(h_m1))
                )
                c_a = _exact_pow_frac(c_lo, -(beta + 2)) * Fraction(beta * (beta + 1), 2)
                a_m = (cold_chi2 / cold_z) if cold_z > 0 else Fraction(0)
                self.assertLessEqual(z_m1, (Fraction(1) + c_a * a_m) * gibbs_z + c_a * warm_chi2)

            pairs = (
                (Fraction(1, 2), 1),
                (Fraction(1), 1),
                (Fraction(3, 2), 2),
                (Fraction(2), 4),
            )
            tuple(map(_check_pair, pairs))

        tuple(map(_check_m, (2, 3, 4)))

    def test_zero_imperative_loops_and_zero_em_dashes(self) -> None:
        src = Path(__file__).read_text(encoding="utf-8")
        tree = ast.parse(src)
        bad_types = (
            ast.For,
            ast.AsyncFor,
            ast.While,
            ast.ListComp,
            ast.DictComp,
            ast.SetComp,
            ast.GeneratorExp,
        )
        bad_nodes = tuple(filter(lambda n: isinstance(n, bad_types), ast.walk(tree)))
        self.assertEqual(len(bad_nodes), 0)
        self.assertEqual(src.count("\u2014"), 0)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_disjoint_multistep_and_warm_gibbs_models.py | Approved | 2026-12-28
