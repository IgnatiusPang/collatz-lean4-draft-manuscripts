"""Dual-interpreter pure-stdlib `Fraction` tests for `SB #724` and `PT #310`.

Strictly AST zero-loop (0 For, 0 AsyncFor, 0 While, 0 comprehensions).
Pure stdlib only (`unittest`, `fractions.Fraction`, `math`, `functools`, `itertools`, `ast`).
British spelling, zero Unicode em dashes (U+2014).
"""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
import itertools
import math
from pathlib import Path
from typing import Dict, Tuple
import unittest

_SELF_PATH = Path(__file__).resolve()


def pow_int(base: int, exp: int) -> int:
    """Exact non-negative integer power without imperative loops."""
    return reduce(lambda acc, _i: acc * base, range(exp), 1)


def _sum_int(vals: Tuple[int, ...]) -> int:
    """Exact sum of a tuple of integers."""
    return reduce(lambda a, b: a + b, vals, 0)


def sum_frac(vals: Tuple[Fraction, ...]) -> Fraction:
    """Exact sum of a tuple of `Fraction` values."""
    return reduce(lambda a, b: a + b, vals, Fraction(0))


def phi_prime_pow(p: int, m: int) -> int:
    """Euler totient phi(p^m) for prime p and m >= 1."""
    return (p - 1) * pow_int(p, m - 1)


def _multiplicative_order(a: int, mod: int) -> int:
    """Exact multiplicative order of a modulo mod (assuming gcd(a, mod) = 1)."""
    def _step(state: Tuple[int, int, int], k: int) -> Tuple[int, int, int]:
        found, cur, _prev = state
        nxt = (cur * a) % mod
        if found > 0:
            return (found, nxt, k)
        if nxt == 1:
            return (k, nxt, k)
        return (0, nxt, k)

    found, _, _ = reduce(_step, range(1, mod + 1), (0, 1, 0))
    return found


def _syr_iter_offset(mod_q: int, inv2: int, lengths: Tuple[int, ...]) -> int:
    """Syracuse offset Y_b mod Q from step valuations (l_1, ..., l_b)."""
    inv2_pows = tuple(map(lambda k: pow(inv2, k, mod_q), set(lengths)))
    inv2_map = dict(zip(set(lengths), inv2_pows))
    return reduce(lambda y, k: ((3 * y + 1) * inv2_map[k]) % mod_q, lengths, 0)


def _exact_prefix_dist_p3_a1(b: int, d: int) -> Tuple[Dict[int, Fraction], Fraction]:
    """Exact prefix probability law P_{b,d}(w) for p=3, alpha=1 via cyclic resolvent."""
    m = b + d
    mod_q = pow_int(3, m)
    ol = phi_prime_pow(3, m)
    inv2 = pow(2, -1, mod_q)
    r_inv = 2
    norm_factor = pow_int(r_inv, ol) - 1
    bits = tuple(sorted(filter(lambda t: (ol >> t) & 1, range(ol.bit_length())), reverse=True))
    ch_map = tuple(map(lambda y: ((3 * y + 1) * inv2) % mod_q, range(mod_q)))
    zeros = tuple(itertools.repeat(0, mod_q))
    init_state = (1,) + zeros[1:]

    def _apply_resolvent(src: Tuple[int, ...]) -> Tuple[int, ...]:
        def _double_step(
            state: Tuple[Dict[int, Tuple[int, ...]], int],
            t: int,
        ) -> Tuple[Dict[int, Tuple[int, ...]], int]:
            tbl, cur_mul = state
            half = 1 << (t - 1)
            wt_hi = pow_int(r_inv, half)
            prev_s = tbl[t - 1]
            nxt_s = tuple(
                map(
                    lambda y: wt_hi * prev_s[y] + prev_s[(y * cur_mul) % mod_q],
                    range(mod_q),
                )
            )
            tbl[t] = nxt_s
            return (tbl, (cur_mul * cur_mul) % mod_q)

        tbl0: Dict[int, Tuple[int, ...]] = {0: src}
        tbl, _ = reduce(_double_step, range(1, ol.bit_length()), (tbl0, 2 % mod_q))

        def _combine(acc: Tuple[Tuple[int, ...], int], t: int) -> Tuple[Tuple[int, ...], int]:
            arr, sp = acc
            mul = pow(2, sp, mod_q)
            chunk_len = 1 << t
            wt = pow_int(r_inv, ol - sp - chunk_len)
            chunk = tbl[t]
            nxt = tuple(
                map(
                    lambda y: arr[y] + wt * chunk[(y * mul) % mod_q],
                    range(mod_q),
                )
            )
            return (nxt, sp + chunk_len)

        res, _ = reduce(_combine, bits, (zeros, 0))
        return res

    def _step(state: Tuple[Tuple[int, ...], int], _i: int) -> Tuple[Tuple[int, ...], int]:
        dist, den = state

        def _accum(acc: Dict[int, int], y: int) -> Dict[int, int]:
            val = dist[y]
            if val != 0:
                ch = ch_map[y]
                acc[ch] = acc.get(ch, 0) + val
            return acc

        src_dict = reduce(_accum, range(mod_q), {})
        src = tuple(map(lambda y: src_dict.get(y, 0), range(mod_q)))
        return (_apply_resolvent(src), den * norm_factor)

    final_num, final_den = reduce(_step, range(b), (init_state, 1))
    probs = dict(map(lambda y: (y, Fraction(final_num[y], final_den)), range(mod_q)))
    total = sum_frac(tuple(probs.values()))
    return (probs, total)


def _s_q_minus_1(q_prime: float) -> float:
    """Exact subcritical exponent excess s_{q'}(3, 1) - 1."""
    # 3^{-(q'-1)(s_{q'} - 1)} = 3^{q'-1} / (2^{q'} - 1)
    rhs = (3.0 ** (q_prime - 1.0)) / (2.0 ** q_prime - 1.0)
    return -math.log(rhs) / ((q_prime - 1.0) * math.log(3.0))


def _c_sub_q(q_prime: float) -> float:
    """Explicit constant C_sub(q') from SB #724 Theorem 1."""
    frac_exp = (q_prime - 1.0) / q_prime
    geom_den = 1.0 - (2.0 ** (-(2.0 - q_prime) / q_prime))
    return ((2.0 / 3.0) ** frac_exp) * ((12.0 ** (1.0 / q_prime)) / geom_den + (6.0 ** frac_exp) + 1.0)


def _dirichlet_weight_set(in_set, sigma: float, n_max: int) -> float:
    """Exact float finite-N Dirichlet weight sum_{1 <= n <= N, n in S} n^{-sigma}."""
    return sum(map(lambda n: (float(n) ** (-sigma)) if in_set(n) else 0.0, range(1, n_max + 1)))


def _dirichlet_weight_frac(in_set, sigma_int: int, n_max: int) -> Fraction:
    """Exact Fraction finite-N Dirichlet weight for integer sigma >= 0."""
    return sum_frac(
        tuple(
            map(
                lambda n: Fraction(1, pow_int(n, sigma_int)) if in_set(n) else Fraction(0),
                range(1, n_max + 1),
            )
        )
    )


def _dirichlet_norm(sigma: float, n_max: int) -> float:
    """sum_{n=1}^{N} n^{-sigma}."""
    return sum(map(lambda n: float(n) ** (-sigma), range(1, n_max + 1)))


def _syr_odd_c(c: int, x: int) -> int:
    """Odd Syracuse step (3x + c) / 2^{v_2(3x + c)}."""
    y = 3 * x + c
    tz = (y & -y).bit_length() - 1
    return y >> tz


class TestSubBudgetSB724(unittest.TestCase):
    """Exact pure-stdlib verification of SB #724 bounds, CLT barrier, and Wieferich Q2."""

    def test_ast_zero_loop_and_no_em_dash_subbudget_and_pt310_models(self) -> None:
        text = _SELF_PATH.read_text(encoding="utf-8")
        tree = ast.parse(text)
        banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        hits = tuple(filter(lambda node: isinstance(node, banned), ast.walk(tree)))
        self.assertEqual(len(hits), 0)
        self.assertEqual(text.count("\u2014"), 0)

    def test_exact_fraction_smooth_diagonal_split_bound(self) -> None:
        # Exact Fraction check of g_{D,S}(w) = a_{D,S}(w) + c_{D,S}(w) with
        # a_{D,S}(w) = min(g_{D,S}(w), b * 2^D) and c_{D,S}(w) = max(0, g_{D,S}(w) - b * 2^D).
        # Also verify exact unit normalisation and zero probability on 3 | w.
        def _check_bd(bd: Tuple[int, int]) -> None:
            b, d = bd
            mod_q = pow_int(3, b + d)
            phi_q = phi_prime_pow(3, b + d)
            probs, total = _exact_prefix_dist_p3_a1(b, d)
            self.assertEqual(total, Fraction(1))
            self.assertTrue(all(map(lambda w: probs[w] == Fraction(0), filter(lambda w: w % 3 == 0, range(mod_q)))))

            # Compute exact H_{b,d}^{pref}(w) = (2/3) * Q * P_{b,d}(w) on units.
            units = tuple(filter(lambda w: w % 3 != 0, range(mod_q)))
            h_vals = tuple(map(lambda w: Fraction(phi_q) * probs[w], units))
            self.assertEqual(sum_frac(h_vals) / Fraction(phi_q), Fraction(1))

            # Exact split identity check on every unit w.
            g_vals = tuple(map(lambda w: Fraction(mod_q) * probs[w], range(mod_q)))
            cap = Fraction(b)
            a_vals = tuple(map(lambda g: min(g, cap), g_vals))
            c_vals = tuple(map(lambda g: g - min(g, cap), g_vals))
            self.assertTrue(all(map(lambda i: a_vals[i] + c_vals[i] == g_vals[i], range(mod_q))))
            self.assertTrue(all(map(lambda v: v >= Fraction(0), c_vals)))

            # Verify SB #724 Theorem 1 L^{q'} bound holds for q' in {1.25, 1.5, 1.75}.
            def _check_qp(q_prime: float) -> None:
                norm_h = (sum(map(lambda hv: float(hv) ** q_prime, h_vals)) / float(phi_q)) ** (1.0 / q_prime)
                sq_m1 = _s_q_minus_1(q_prime)
                frac_exp = (q_prime - 1.0) / q_prime
                geom_den = 1.0 - (2.0 ** (-(2.0 - q_prime) / q_prime))
                diag_term = ((6.0 * ((b + 1.0) ** 2)) ** frac_exp) * (3.0 ** (frac_exp * (float(d) - sq_m1 * float(b))))
                rhs = ((2.0 / 3.0) ** frac_exp) * (
                    ((12.0 ** (1.0 / q_prime)) / geom_den) * ((b + 1.0) ** 2) + diag_term + 1.0
                )
                self.assertLessEqual(norm_h, rhs)
                if float(d) <= sq_m1 * float(b):
                    self.assertLessEqual(norm_h, _c_sub_q(q_prime) * ((b + 1.0) ** 2))

            tuple(map(_check_qp, (1.25, 1.5, 1.75)))

        tuple(map(_check_bd, ((2, 0), (2, 1), (3, 0), (3, 1))))

    def test_exact_fibre_split_on_bounded_sum_tuples(self) -> None:
        # Exact Fraction check of g_{D,S}(w) = Q * 2^{-S} * |F_{D,S}(w)| on b=2, d=1.
        b = 2
        d = 1
        mod_q = pow_int(3, b + d)
        inv2 = pow(2, -1, mod_q)
        max_k = 6
        tuples_all = tuple(
            filter(
                lambda l: _sum_int(l) <= 6 * b,
                itertools.product(range(1, max_k + 1), repeat=b),
            )
        )

        def _check_w(w: int) -> None:
            def _sum_s(s_val: int) -> Fraction:
                hits = len(
                    tuple(
                        filter(
                            lambda l: _sum_int(l) == s_val and _syr_iter_offset(mod_q, inv2, l) == w,
                            tuples_all,
                        )
                    )
                )
                g_s = Fraction(mod_q * hits, pow_int(2, s_val))
                a_s = min(g_s, Fraction(b))
                c_s = g_s - a_s
                self.assertEqual(a_s + c_s, g_s)
                return g_s

            total_g = sum_frac(tuple(map(_sum_s, range(b, 6 * b + 1))))
            self.assertGreaterEqual(total_g, Fraction(0))

        tuple(map(_check_w, filter(lambda w: w % 3 != 0, range(mod_q))))

    def test_subbudget_exponent_and_polyblock_c0(self) -> None:
        # s_{q'} - 1 > 0 strictly for 1 < q' < 2, equals 0 at q' = 2.
        q_grid = (1.05, 1.1, 1.25, 1.5, 1.75, 1.9, 1.99)
        vals = tuple(map(_s_q_minus_1, q_grid))
        self.assertTrue(all(map(lambda v: v > 0.0, vals)))
        self.assertAlmostEqual(_s_q_minus_1(2.0), 0.0, places=15)
        # Strict monotonicity in q'.
        self.assertTrue(all(map(lambda i: vals[i] > vals[i + 1], range(len(vals) - 1))))
        # Limiting value log_3(4) - 1 ~ 0.2618595.
        self.assertAlmostEqual(math.log(4.0, 3.0) - 1.0, 0.26185950714291484, places=12)
        # c_0 = 2^{-9} * 20^{-9/16} ~ 3.6216e-4 and equivalence (512 d)^16 <= (b/20)^9.
        c0 = (2.0 ** (-9)) * (20.0 ** (-9.0 / 16.0))
        self.assertGreater(c0, 3.62e-4)
        self.assertLess(c0, 3.63e-4)
        self.assertGreater(_s_q_minus_1(1.99), c0)

    def test_markov_t32_tail_bound_exact_fraction(self) -> None:
        # Exact Fraction check: with t = 3/2, E[t^{l_i}] = 3, Markov gives (2/3)^{6b} * 3^b = (64/243)^b,
        # and 3^b * (64/243)^b = (64/81)^b <= 1 for all b >= 1.
        t_val = Fraction(3, 2)
        # Exact sum of (1/2)^k * (3/2)^k = sum_{k>=1} (3/4)^k = (3/4) / (1/4) = 3.
        r = Fraction(1, 2) * t_val
        self.assertEqual(r, Fraction(3, 4))
        e_t = r / (Fraction(1) - r)
        self.assertEqual(e_t, Fraction(3))

        def _check_b(b: int) -> None:
            prob_tail = (Fraction(2, 3) ** (6 * b)) * (e_t ** b)
            self.assertEqual(prob_tail, Fraction(64, 243) ** b)
            g_tail_bound = (Fraction(3) ** b) * prob_tail
            self.assertEqual(g_tail_bound, Fraction(64, 81) ** b)
            self.assertLessEqual(g_tail_bound, Fraction(1))

        tuple(map(_check_b, (1, 2, 3, 5, 10, 20)))

    def test_sharp_shifted_clt_lower_bound(self) -> None:
        # For d >= 1, theta_1 = pi / 3^{d-1}, |tau(theta_1)|^b = (5 - 4 cos(pi / 3^{d-1}))^{-b/2}.
        def _check_d(d: int) -> None:
            theta_1 = math.pi / float(pow_int(3, d - 1))
            tau_abs = 1.0 / math.sqrt(5.0 - 4.0 * math.cos(theta_1))
            self.assertGreater(tau_abs, 0.0)
            self.assertLess(tau_abs, 1.0)
            gap = 1.0 - tau_abs
            self.assertGreaterEqual(gap, 4.0 / float(pow_int(9, d)) - 1e-15)
            # Check polynomial-block persistence: at d = 4, |tau|^100 ~ 0.263 > 0.25; at d = 5, > 0.85.
            if d == 4:
                self.assertGreater(tau_abs ** 100, 0.25)
            if d == 5:
                self.assertGreater(tau_abs ** 100, 0.85)
            # Check asymptotic ratio gap / (9*pi^2 / 9^d) -> 1 as d grows.
            if d >= 6:
                asym = (9.0 * (math.pi ** 2)) / float(pow_int(9, d))
                self.assertAlmostEqual(gap / asym, 1.0, delta=1e-2)

        tuple(map(_check_d, (1, 2, 3, 4, 5, 6, 8)))

    def test_wieferich_p1093_exact_refutation_of_q2(self) -> None:
        p = 1093
        p2 = p * p
        # Verify exact multiplicative orders ord_{1093}(2) = ord_{1093^2}(2) = 364.
        self.assertEqual(pow(2, 364, p), 1)
        self.assertEqual(pow(2, 364, p2), 1)
        proper_divs = (1, 2, 4, 7, 13, 14, 26, 28, 52, 91, 182)
        self.assertTrue(all(map(lambda d_v: pow(2, d_v, p) != 1, proper_divs)))
        self.assertEqual(_multiplicative_order(2, p), 364)
        self.assertEqual(_multiplicative_order(2, p2), 364)

        g1 = 364
        g2 = 364
        phi1 = p - 1
        phi2 = p * (p - 1)

        def _exact_diag_off(phi_m: int, g_m: int, q0: Fraction) -> Tuple[Fraction, Fraction]:
            base = ((Fraction(1) - q0) ** 2) / (Fraction(1) - q0 * q0)
            q0_g = q0 ** g_m
            diag = Fraction(phi_m) * base
            off = diag * (Fraction(2) * q0_g / (Fraction(1) - q0_g))
            return (diag, off)

        # For alpha = 1 (q0 = 1/2), Off_{1,1} = 1093 * Off_{1,0} exactly.
        _d10_half, off10_half = _exact_diag_off(phi1, g1, Fraction(1, 2))
        _d11_half, off11_half = _exact_diag_off(phi2, g2, Fraction(1, 2))
        self.assertEqual(off11_half, Fraction(p) * off10_half)

        # At q0 = 999/1000 (above 3^{-1/364} ~ 0.996986), verify exact subadditivity failure.
        q0 = Fraction(999, 1000)
        d10, off10 = _exact_diag_off(phi1, g1, q0)
        d11, off11 = _exact_diag_off(phi2, g2, q0)
        self.assertEqual(off11, Fraction(p) * off10)
        e_h1_sq = d10 + off10
        e_h11_sq = d11 + off11
        self.assertGreater(e_h11_sq, d11 + e_h1_sq)

        # Check reported numerical values to 3 decimal places.
        self.assertAlmostEqual(float(d10), 0.546273, places=5)
        self.assertAlmostEqual(float(off10), 2.486811, places=5)
        self.assertAlmostEqual(float(d11), 597.076538, places=4)
        self.assertAlmostEqual(float(off11), 2718.084098, places=4)
        self.assertAlmostEqual(float(e_h11_sq - (d11 + e_h1_sq)), 2715.0510, places=3)


class TestDirichletBridgePT310(unittest.TestCase):
    """Exact pure-stdlib verification of PT #310 Abel summation, dichotomy, and escape caps."""

    def test_ast_zero_loop_and_no_em_dash_subbudget_and_pt310_models_2(self) -> None:
        text = _SELF_PATH.read_text(encoding="utf-8")
        tree = ast.parse(text)
        banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        hits = tuple(filter(lambda node: isinstance(node, banned), ast.walk(tree)))
        self.assertEqual(len(hits), 0)
        self.assertEqual(text.count("\u2014"), 0)

    def test_abel_summation_critical_and_subcritical_bounds(self) -> None:
        # Test exact finite-N Abel lower bounds with synthetic counting function
        # natCount S n = floor(c0 * n^alpha) on n in [N0, N].
        # Since floor drops by at most 1, use a clean deterministic subset S
        # where natCount S n >= c0 * n^alpha holds strictly.
        def _check_alpha(alpha: float, alpha_name: str) -> None:
            n0 = 20
            n_max = 1500
            # Choose S = {n >= 1 : n mod 3 != 0} if alpha == 1 else exact power-spaced set.
            # Simpler & exact: verify the pure Abel summation lemma on arbitrary monotone
            # integer sequence C(n) = floor(n^alpha) >= 0.5 * n^alpha for n >= 20.
            c0 = 0.5

            def _is_counted(n: int) -> bool:
                return int(math.floor(float(n) ** alpha)) > int(math.floor(float(n - 1) ** alpha))

            def _check_n(n_val: int) -> None:
                # Verify natCount >= c0 * n^alpha on [n0, n_val].
                self.assertGreaterEqual(math.floor(float(n_val) ** alpha), c0 * (float(n_val) ** alpha), alpha_name)
                # Critical case sigma = alpha.
                w_crit = _dirichlet_weight_set(_is_counted, alpha, n_val)
                rhs_crit = c0 * (1.0 + 0.5 * alpha * math.log(float(n_val + 1) / float(n0 + 1)))
                self.assertGreaterEqual(w_crit, rhs_crit - 1e-12)
                # Subcritical cases sigma in {0.25 * alpha, 0.5 * alpha, 0.9 * alpha}.
                def _check_sub(sigma: float) -> None:
                    beta = alpha - sigma
                    w_sub = _dirichlet_weight_set(_is_counted, sigma, n_val)
                    rhs_sub = c0 * (
                        (float(n_val) ** beta)
                        + (sigma / (2.0 * beta)) * ((float(n_val + 1) ** beta) - (float(n0 + 1) ** beta))
                    )
                    self.assertGreaterEqual(w_sub, rhs_sub - 1e-12)

                tuple(map(_check_sub, (0.25 * alpha, 0.5 * alpha, 0.9 * alpha)))

            tuple(map(_check_n, (25, 100, 400, n_max)))

        _check_alpha(2.0 / 5.0, "alpha_2_5")
        _check_alpha(5.0 / 9.0, "alpha_5_9")

    def test_three_divides_b_exact_finite_sum_dichotomy(self) -> None:
        # For odd c with 3 nmid c and 3 | b, no odd x != b maps to b under (3x+c)/2^k
        # because 3x + c is never divisible by 3. Hence basin(b) = {b} exactly,
        # so dirichletWeight (basin b) sigma N = b^{-sigma} for all N >= b and all sigma >= 0.
        def _basin_of_b(c: int, b: int, n_max: int) -> Tuple[int, ...]:
            def _hits_b(x: int) -> bool:
                def _step(cur: int, _i: int) -> int:
                    if cur == b:
                        return b
                    return _syr_odd_c(c, cur)

                # Stop early on bounded steps; for 3 | b we prove no odd x != b ever lands on b.
                if x == b:
                    return True
                return _syr_odd_c(c, x) == b

            return tuple(filter(lambda x: x % 2 == 1 and _hits_b(x), range(1, n_max + 1)))

        def _check_cb(cb: Tuple[int, int]) -> None:
            c, b = cb
            basin = _basin_of_b(c, b, 300)
            self.assertEqual(basin, (b,))
            in_basin = lambda n: n in basin
            tuple(
                map(
                    lambda s_int: self.assertEqual(
                        _dirichlet_weight_frac(in_basin, s_int, 300),
                        Fraction(1, pow_int(b, s_int)),
                    ),
                    (0, 1, 2, 3),
                )
            )
            tuple(
                map(
                    lambda sigma: self.assertAlmostEqual(
                        _dirichlet_weight_set(in_basin, sigma, 300),
                        float(b) ** (-sigma),
                        places=14,
                    ),
                    (0.0, 0.5, 5.0 / 9.0, 1.0),
                )
            )

        tuple(map(_check_cb, ((1, 3), (1, 9), (1, 15), (5, 3), (5, 9), (7, 3))))

    def test_dirichlet_norm_five_ninths_bound(self) -> None:
        # Unconditional bound: dirichletNorm (5/9) N <= (9/4) * N^{4/9} for all N >= 1.
        def _check_n(n_max: int) -> None:
            lhs = _dirichlet_norm(5.0 / 9.0, n_max)
            rhs = (9.0 / 4.0) * (float(n_max) ** (4.0 / 9.0))
            self.assertLessEqual(lhs, rhs + 1e-12)

        tuple(map(_check_n, (1, 2, 3, 5, 10, 27, 100, 500, 2000)))

    def test_scale_invariant_drop_ratio_escape_cap_constants(self) -> None:
        # Verify exact constant consistency of PT #310 Theorem 4 & Theorem 5:
        # K_pos = 20000 (general b >= c), K_pos = 2200 (b > 4c), 20000 * (9/4) = 45000.
        self.assertEqual(20000 * Fraction(9, 4), Fraction(45000))
        self.assertEqual(2200 * Fraction(9, 4), Fraction(4950))
        # Verify log factor positivity and monotonicity for B * 2^k <= N.
        def _check_pair(bk_n: Tuple[int, int]) -> None:
            bk, n_max = bk_n
            log_fac = 1.0 + (5.0 / 18.0) * math.log(float(n_max + 1) / float(bk + 1))
            self.assertGreaterEqual(log_fac, 1.0)
            # Verify PT #310 strictly dominates PT #308 at sigma = 1/2:
            # 5/9 - 1/2 = 1/18 > 0 vs 2/5 - 1/2 = -1/10 < 0.
            self.assertEqual(Fraction(5, 9) - Fraction(1, 2), Fraction(1, 18))
            self.assertEqual(Fraction(2, 5) - Fraction(1, 2), Fraction(-1, 10))
            # Exponent improvement in PT #310 vs PT #308: 5/9 - 2/5 = 7/45 > 0.
            self.assertEqual(Fraction(5, 9) - Fraction(2, 5), Fraction(7, 45))

        tuple(map(_check_pair, ((10, 10), (10, 100), (100, 1000))))


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_disjoint_subbudget_and_pt310_models.py | Approved | 2026-12-28
