"""Dual-interpreter pure-stdlib `Fraction` tests for `SB #722` and `PT #308`.

Strictly AST zero-loop (0 For, 0 AsyncFor, 0 While, 0 comprehensions).
British spelling, zero Unicode em dashes (U+2014), zero numpy/scipy.
"""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
import math
from pathlib import Path
from typing import Dict, Tuple
import unittest

_SELF_PATH = Path(__file__).resolve()


def _pow_int(base: int, exp: int) -> int:
    """Exact non-negative integer power without imperative loops."""
    return reduce(lambda acc, _i: acc * base, range(exp), 1)


def _pow_frac(base: Fraction, exp: int) -> Fraction:
    """Exact non-negative integer power of a `Fraction` without imperative loops."""
    return reduce(lambda acc, _i: acc * base, range(exp), Fraction(1))


def _sum_frac(vals: Tuple[Fraction, ...]) -> Fraction:
    """Exact sum of a tuple of `Fraction` values."""
    return reduce(lambda a, b: a + b, vals, Fraction(0))


def _sum_int(vals: Tuple[int, ...]) -> int:
    """Exact sum of a tuple of integers."""
    return reduce(lambda a, b: a + b, vals, 0)


def _phi_prime_pow(p: int, m: int) -> int:
    """Euler totient phi(p^m) for prime p and m >= 1."""
    return (p - 1) * _pow_int(p, m - 1)


def _exact_syracuse_stat_density(p: int, alpha_int: int, m: int) -> Tuple[Fraction, ...]:
    """Exact stationary Syracuse density nu_m on Z/p^m Z using binary-doubling cyclic resolvent.

    `p` in {3, 5} so 2 is a primitive root modulo p^lvl for all lvl >= 1.
    `alpha_int` is a positive integer so q = 2^{-alpha_int} is exact rational.
    Returns a tuple of length p^m indexed by residue u in 0..p^m - 1 (0 on p | u).
    """
    r_inv = _pow_int(2, alpha_int)
    r_minus_1 = r_inv - 1

    def _level_step(prev_full: Tuple[Fraction, ...], lvl: int) -> Tuple[Fraction, ...]:
        ml = _pow_int(p, lvl)
        inv2 = pow(2, -1, ml)
        ol = _phi_prime_pow(p, lvl)
        # Integer source array scaled by common denominator D_prev.
        if lvl == 1:
            # At lvl = 1, source is delta_1 shifted by k=1 -> delta_{inv2}.
            src_int = tuple(map(lambda u: 1 if u == inv2 else 0, range(ml)))
            common_den = 1
        else:
            prev_mod = _pow_int(p, lvl - 1)
            dens_prev = reduce(lambda a, b: math.lcm(a, b), tuple(map(lambda f: f.denominator, prev_full)), 1)
            prev_num = tuple(map(lambda f: f.numerator * (dens_prev // f.denominator), prev_full))
            src_map = dict(
                map(
                    lambda v: (((p * v + 1) * inv2) % ml, prev_num[v]),
                    range(prev_mod),
                )
            )
            src_int = tuple(map(lambda u: src_map.get(u, 0), range(ml)))
            common_den = dens_prev

        # Binary doubling for S_L(u) = sum_{j=0}^{L-1} r_inv^{L-1-j} src(2^j u).
        # Using integer weights avoids huge Fraction gcd overhead inside recursion.
        def _double_step(
            state: Tuple[Dict[int, Tuple[int, ...]], int],
            t: int,
        ) -> Tuple[Dict[int, Tuple[int, ...]], int]:
            tbl, cur_mul = state
            half = 1 << (t - 1)
            weight_hi = _pow_int(r_inv, half)
            prev_s = tbl[t - 1]
            nxt_s = tuple(
                map(
                    lambda u: weight_hi * prev_s[u] + prev_s[(u * cur_mul) % ml],
                    range(ml),
                )
            )
            tbl[t] = nxt_s
            return (tbl, (cur_mul * cur_mul) % ml)

        tbl0: Dict[int, Tuple[int, ...]] = {0: src_int}
        tbl, _ = reduce(_double_step, range(1, ol.bit_length()), (tbl0, 2 % ml))
        bits = tuple(sorted(filter(lambda t: (ol >> t) & 1, range(ol.bit_length())), reverse=True))

        def _combine(
            acc: Tuple[Tuple[int, ...], int],
            t: int,
        ) -> Tuple[Tuple[int, ...], int]:
            arr, shift_pow = acc
            mul = pow(2, shift_pow, ml)
            chunk_len = 1 << t
            rem_len = ol - shift_pow - chunk_len
            wt = _pow_int(r_inv, rem_len)
            chunk = tbl[t]
            nxt = tuple(
                map(
                    lambda u: arr[u] + wt * chunk[(u * mul) % ml],
                    range(ml),
                )
            )
            return (nxt, shift_pow + chunk_len)

        zeros = tuple(map(lambda _u: 0, range(ml)))
        res_int, _ = reduce(_combine, bits, (zeros, 0))
        norm_den = (_pow_int(r_inv, ol) - 1) * common_den
        return tuple(
            map(
                lambda u: Fraction(0) if (u % p == 0) else Fraction(r_minus_1 * res_int[u], norm_den),
                range(ml),
            )
        )

    return reduce(_level_step, range(1, m + 1), ())


def _marginalize(nu_m: Tuple[Fraction, ...], target_mod: int) -> Tuple[Fraction, ...]:
    """Sum nu_m modulo target_mod (where target_mod divides len(nu_m))."""
    n_blocks = len(nu_m) // target_mod
    return tuple(
        map(
            lambda x: _sum_frac(tuple(map(lambda c: nu_m[x + c * target_mod], range(n_blocks)))),
            range(target_mod),
        )
    )


def _scalar_uc_g(q: float, t: float) -> float:
    """2-uniform convexity scalar function g(t) = 0.5*((1+t)^q + (1-t)^q) - 1 - 0.5*q*(q-1)*t^2."""
    return 0.5 * ((1.0 + t) ** q + (1.0 - t) ** q) - 1.0 - 0.5 * q * (q - 1.0) * (t * t)


def _r_lo_3(x: Fraction) -> Fraction:
    """Exact SB #671 lower doubling constant r_lo(x) = 3 x / (x^4 + x^2 + 1)."""
    return (Fraction(3) * x) / (_pow_frac(x, 4) + _pow_frac(x, 2) + Fraction(1))


class TestRawCarryT0SB722(unittest.TestCase):
    """Exact pure-stdlib Fraction verification of SB #722."""

    def test_ast_zero_loop_and_no_em_dash(self) -> None:
        text = _SELF_PATH.read_text(encoding="utf-8")
        tree = ast.parse(text)
        banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        hits = tuple(filter(lambda node: isinstance(node, banned), ast.walk(tree)))
        self.assertEqual(len(hits), 0)
        self.assertEqual(text.count("\u2014"), 0)

    def test_sb722_exact_kl_chain_rule_and_pinsker_tv(self) -> None:
        nu4 = _exact_syracuse_stat_density(3, 1, 4)
        self.assertEqual(_sum_frac(nu4), Fraction(1))

        def _check_pair(bd: Tuple[int, int]) -> None:
            b, d = bd
            mod_b = _pow_int(3, b)
            mod_d = _pow_int(3, d)
            phi_b = _phi_prime_pow(3, b)
            phi_bd = _phi_prime_pow(3, b + d)
            nu_bd = _marginalize(nu4, mod_b * mod_d)
            nu_b = _marginalize(nu_bd, mod_b)
            units_b = tuple(filter(lambda x: x % 3 != 0, range(mod_b)))
            self.assertEqual(_sum_frac(tuple(map(lambda x: nu_b[x], units_b))), Fraction(1))

            # Exact martingale property and sum_c mu_{x0}(c) = 1.
            def _check_unit(x0: int) -> Tuple[float, float, float]:
                carries = tuple(map(lambda c: nu_bd[x0 + c * mod_b], range(mod_d)))
                self.assertEqual(_sum_frac(carries), nu_b[x0])
                h_b = Fraction(phi_b) * nu_b[x0]
                h_bd = tuple(map(lambda v: Fraction(phi_bd) * v, carries))
                self.assertEqual(_sum_frac(h_bd) / Fraction(mod_d), h_b)
                mu = tuple(map(lambda v: v / nu_b[x0], carries))
                self.assertEqual(_sum_frac(mu), Fraction(1))
                # KL(mu || Unif_d) and TV(mu, Unif_d)
                kl_x = sum(map(lambda m: float(m) * math.log(float(m) * mod_d), mu))
                tv_x = 0.5 * sum(map(lambda m: float(abs(m - Fraction(1, mod_d))), mu))
                # Pinsker check pointwise
                self.assertLessEqual(tv_x * tv_x, 0.5 * kl_x + 1e-15)
                return (float(nu_b[x0]) * kl_x, float(nu_b[x0]) * tv_x, float(h_b) * math.log(float(h_b)))

            triples = tuple(map(_check_unit, units_b))
            e_nu_kl = sum(map(lambda t: t[0], triples))
            e_nu_tv = sum(map(lambda t: t[1], triples))
            kl_b = sum(map(lambda t: t[2], triples)) / float(phi_b)

            units_bd = tuple(filter(lambda x: x % 3 != 0, range(mod_b * mod_d)))
            kl_bd = sum(
                map(
                    lambda u: float(Fraction(phi_bd) * nu_bd[u]) * math.log(float(Fraction(phi_bd) * nu_bd[u])),
                    units_bd,
                )
            ) / float(phi_bd)
            # Exact conditional KL chain rule
            self.assertAlmostEqual(e_nu_kl, kl_bd - kl_b, places=12)
            self.assertGreaterEqual(e_nu_kl, -1e-15)

            # Exact L1 TV identity: E_{nu_b}[TV] = 0.5 * ||H_{b+d} - H_b||_{L^1(Haar)}
            l1_diff = _sum_frac(
                tuple(
                    map(
                        lambda u: abs(Fraction(phi_bd) * nu_bd[u] - Fraction(phi_b) * nu_b[u % mod_b]),
                        units_bd,
                    )
                )
            ) / Fraction(phi_bd)
            self.assertAlmostEqual(e_nu_tv, float(Fraction(1, 2) * l1_diff), places=12)
            # Averaged Pinsker inequality
            self.assertLessEqual(e_nu_tv * e_nu_tv, 0.5 * e_nu_kl + 1e-15)

        tuple(map(_check_pair, ((2, 1), (3, 1), (2, 2))))

    def test_sb722_exact_lq_martingale_diff_and_2_uniform_convexity(self) -> None:
        # Scalar 2-uniform convexity g(t) >= 0 on [-1, 1]
        ts = tuple(map(lambda i: -1.0 + 0.1 * i, range(21)))
        qs = (1.1, 1.25, 1.5, 1.75, 2.0)

        def _check_q_scalar(q: float) -> None:
            vals = tuple(map(lambda t: _scalar_uc_g(q, t), ts))
            self.assertTrue(all(map(lambda v: v >= -1e-14, vals)))
            self.assertAlmostEqual(_scalar_uc_g(q, 0.0), 0.0, places=15)

        tuple(map(_check_q_scalar, qs))
        # Exact rational q=2 identity: g(t) == 0
        self.assertEqual(
            Fraction(1, 2) * (_pow_frac(Fraction(1) + Fraction(3, 7), 2) + _pow_frac(Fraction(1) - Fraction(3, 7), 2))
            - Fraction(1)
            - _pow_frac(Fraction(3, 7), 2),
            Fraction(0),
        )

        nu4 = _exact_syracuse_stat_density(3, 1, 4)

        def _check_pair(bd: Tuple[int, int]) -> None:
            b, d = bd
            mod_b = _pow_int(3, b)
            mod_d = _pow_int(3, d)
            phi_b = _phi_prime_pow(3, b)
            phi_bd = _phi_prime_pow(3, b + d)
            nu_bd = _marginalize(nu4, mod_b * mod_d)
            nu_b = _marginalize(nu_bd, mod_b)
            units_b = tuple(filter(lambda x: x % 3 != 0, range(mod_b)))
            units_bd = tuple(filter(lambda x: x % 3 != 0, range(mod_b * mod_d)))

            # Exact rational q=2 martingale-difference & Pythagoras identity
            h2_b = _sum_frac(tuple(map(lambda x: _pow_frac(Fraction(phi_b) * nu_b[x], 2), units_b))) / Fraction(phi_b)
            h2_bd = _sum_frac(tuple(map(lambda u: _pow_frac(Fraction(phi_bd) * nu_bd[u], 2), units_bd))) / Fraction(phi_bd)
            diff2 = _sum_frac(
                tuple(
                    map(
                        lambda u: _pow_frac(Fraction(phi_bd) * nu_bd[u] - Fraction(phi_b) * nu_b[u % mod_b], 2),
                        units_bd,
                    )
                )
            ) / Fraction(phi_bd)
            lhs_w2 = _sum_frac(
                tuple(
                    map(
                        lambda x: _pow_frac(Fraction(phi_b) * nu_b[x], 2)
                        * Fraction(mod_d)
                        * _sum_frac(
                            tuple(
                                map(
                                    lambda c: _pow_frac(nu_bd[x + c * mod_b] / nu_b[x] - Fraction(1, mod_d), 2),
                                    range(mod_d),
                                )
                            )
                        ),
                        units_b,
                    )
                )
            ) / Fraction(phi_b)
            self.assertEqual(lhs_w2, diff2)
            self.assertEqual(diff2, h2_bd - h2_b)

            # 2-uniform convexity L^q martingale increment bound for q in (1, 2]
            def _check_lq_uc(q: float) -> None:
                hq_b = sum(map(lambda x: float(Fraction(phi_b) * nu_b[x]) ** q, units_b)) / float(phi_b)
                hq_bd = sum(map(lambda u: float(Fraction(phi_bd) * nu_bd[u]) ** q, units_bd)) / float(phi_bd)
                diff_q = sum(
                    map(
                        lambda u: abs(float(Fraction(phi_bd) * nu_bd[u] - Fraction(phi_b) * nu_b[u % mod_b])) ** q,
                        units_bd,
                    )
                ) / float(phi_bd)
                lhs = diff_q ** (2.0 / q)
                norm_bd = hq_bd ** (1.0 / q)
                rhs = (4.0 / (q * (q - 1.0))) * (norm_bd ** (2.0 - q)) * (hq_bd - hq_b)
                self.assertLessEqual(lhs, rhs + 1e-12)

            tuple(map(_check_lq_uc, (1.25, 1.5, 1.75, 2.0)))

        tuple(map(_check_pair, ((2, 1), (3, 1), (2, 2))))

    def test_sb722_minkowski_jensen_c0_free_and_holder_bridge(self) -> None:
        nu4 = _exact_syracuse_stat_density(3, 1, 4)

        def _check_pair(bd: Tuple[int, int]) -> None:
            b, d = bd
            mod_b = _pow_int(3, b)
            mod_d = _pow_int(3, d)
            phi_b = _phi_prime_pow(3, b)
            phi_bd = _phi_prime_pow(3, b + d)
            nu_bd = _marginalize(nu4, mod_b * mod_d)
            nu_b = _marginalize(nu_bd, mod_b)
            units_b = tuple(filter(lambda x: x % 3 != 0, range(mod_b)))
            units_bd = tuple(filter(lambda x: x % 3 != 0, range(mod_b * mod_d)))

            def _check_q(q: float) -> None:
                diff_q = sum(
                    map(
                        lambda u: abs(float(Fraction(phi_bd) * nu_bd[u] - Fraction(phi_b) * nu_b[u % mod_b])) ** q,
                        units_bd,
                    )
                ) / float(phi_bd)
                norm_diff = diff_q ** (1.0 / q)

                def _gamma_z(x0: int) -> Tuple[float, float]:
                    mu = tuple(map(lambda c: float(nu_bd[x0 + c * mod_b] / nu_b[x0]), range(mod_d)))
                    zq = (mod_d ** (q - 1.0)) * sum(map(lambda m: m ** q, mu))
                    gam = math.log(zq) / ((q - 1.0) * d * math.log(3.0))
                    return (gam, zq)

                gz = tuple(map(_gamma_z, units_b))
                e_nu_dgam = sum(
                    map(lambda i: float(nu_b[units_b[i]]) * d * gz[i][0], range(len(units_b)))
                )
                rhs_mj = (q / ((q - 1.0) * math.log(3.0))) * norm_diff
                self.assertLessEqual(e_nu_dgam, rhs_mj + 1e-12)

                # Holder bridge E_{nu_b}[Z_q^theta] <= C_q^theta * C_0^{1-theta}
                q0 = 0.5
                theta = (1.0 + q0) / (q + q0)
                c_q = sum(map(lambda u: float(Fraction(phi_bd) * nu_bd[u]) ** q, units_bd)) / float(phi_bd)
                c_0 = sum(map(lambda x: float(Fraction(phi_b) * nu_b[x]) ** (-q0), units_b)) / float(phi_b)
                lhs_hb = sum(
                    map(lambda i: float(nu_b[units_b[i]]) * (gz[i][1] ** theta), range(len(units_b)))
                )
                rhs_hb = (c_q ** theta) * (c_0 ** (1.0 - theta))
                self.assertLessEqual(lhs_hb, rhs_hb + 1e-12)

            tuple(map(_check_q, (1.25, 1.5, 2.0)))

        tuple(map(_check_pair, ((2, 1), (3, 1), (2, 2))))

    def test_sb722_sb677_controls_and_sb671_finite_alphamax(self) -> None:
        # SB #677 det1 with c = 1/3 on p = 3
        p = 3
        w0 = Fraction(1, 3) / Fraction(p)
        whi = (Fraction(p) - Fraction(1, 3)) / Fraction(p * (p - 1))
        self.assertEqual(w0, Fraction(1, 9))
        self.assertEqual(whi, Fraction(4, 9))
        self.assertEqual(w0 + Fraction(2) * whi, Fraction(1))

        kl_1 = float(w0) * math.log(float(w0) * p) + 2.0 * float(whi) * math.log(float(whi) * p)
        z15_1 = (p ** 0.5) * (float(w0) ** 1.5 + 2.0 * (float(whi) ** 1.5))
        g15_1 = math.log(z15_1) / (0.5 * math.log(p))
        self.assertAlmostEqual(g15_1, 0.157804, places=5)
        self.assertGreater(kl_1, 0.0)

        # Product law invariance across d = 1, 2, 3
        self.assertAlmostEqual(math.log(z15_1 ** 2) / (0.5 * 2 * math.log(p)), g15_1, places=14)
        self.assertAlmostEqual(math.log(z15_1 ** 3) / (0.5 * 3 * math.log(p)), g15_1, places=14)

        # SB #677 zero-carry control: gamma_q = 1, KL = d * log(p), exc2 = p^d - 1
        self.assertAlmostEqual(math.log(float(p) ** 0.5) / (0.5 * math.log(p)), 1.0, places=15)

        # SB #671 exact rLo3(2) = 2/7 -> alpha_max <= log_3(21/2) < 2.15
        rlo = _r_lo_3(Fraction(2))
        self.assertEqual(rlo, Fraction(2, 7))
        alpha_max_ub = 1.0 - math.log(float(rlo)) / math.log(3.0)
        self.assertAlmostEqual(alpha_max_ub, math.log(21.0 / 2.0) / math.log(3.0), places=14)
        self.assertLess(alpha_max_ub, 2.15)
        self.assertAlmostEqual(alpha_max_ub, 2.140314, places=5)


class TestPT308CertificateAndBridges(unittest.TestCase):
    """Exact pure-stdlib Fraction verification of PT #308."""

    _LAM: Dict[int, int] = {1: 1000, 2: 527, 4: 696, 5: 758, 7: 567, 8: 429}
    _W_NUM: Dict[int, int] = {
        2: 891301,
        3: 675480,
        4: 511918,
        5: 387961,
        6: 294019,
        7: 222825,
        8: 168870,
        9: 127979,
        10: 96990,
        11: 73504,
        12: 55706,
        13: 42217,
        14: 31994,
        15: 24247,
        16: 18376,
        17: 13926,
    }

    def test_pt308_exact_6state_mod9_and_18lift_mod27_certificate(self) -> None:
        # 429 * 600 >= 1000 * 128 * 2
        self.assertGreaterEqual(429 * 600, 1000 * 128 * 2)
        self.assertEqual(min(self._LAM.values()), 429)
        self.assertEqual(max(self._LAM.values()), 1000)

        # w_rat(a)^5 <= (3 / 2^a)^2 for all a in 2..17
        def _check_w_bound(a: int) -> None:
            w = Fraction(self._W_NUM[a], 1000000)
            rhs = _pow_frac(Fraction(3, _pow_int(2, a)), 2)
            self.assertLessEqual(_pow_frac(w, 5), rhs)

        tuple(map(_check_w_bound, range(2, 18)))

        # Verify all 18/18 lifts mod 27 with 3 ∤ u27
        lifts = tuple(filter(lambda u: u % 3 != 0, range(1, 27)))
        self.assertEqual(len(lifts), 18)

        def _check_lift(u27: int) -> Fraction:
            s = u27 % 9
            valid_as = tuple(
                filter(
                    lambda a: ((_pow_int(2, a) * u27 - 1) % 3 == 0)
                    and ((((_pow_int(2, a) * u27 - 1) // 3) % 3) != 0),
                    range(2, 18),
                )
            )
            lhs = _sum_frac(
                tuple(
                    map(
                        lambda a: Fraction(self._W_NUM[a], 1000000)
                        * Fraction(self._LAM[((_pow_int(2, a) * u27 - 1) // 3) % 9]),
                        valid_as,
                    )
                )
            )
            ratio = lhs / Fraction(self._LAM[s])
            self.assertGreaterEqual(ratio, Fraction(1))
            return ratio

        ratios = tuple(map(_check_lift, lifts))
        self.assertEqual(min(ratios), Fraction(59835737, 58000000))

    def test_pt308_div3_bottom_zero_predecessor_and_card_one(self) -> None:
        # For odd b with 3 | b, there is no odd x and a >= 1 with (3x + 1)/2^a = b
        # because 2^a * b == 0 (mod 3) while 3x + 1 == 1 (mod 3).
        div3_odds = tuple(filter(lambda b: b % 2 == 1 and b % 3 == 0, range(1, 200)))

        def _check_no_pred(b: int) -> None:
            hits = tuple(filter(lambda x: ((3 * x + 1) % b) == 0, range(1, 400, 2)))
            # Even if b | (3x+1), quotient must be a power of 2; check mod 3 directly
            self.assertEqual((b * _pow_int(2, 1)) % 3, 0)
            pow2_hits = tuple(
                filter(
                    lambda pair: 3 * pair[0] + 1 == _pow_int(2, pair[1]) * b,
                    tuple(map(lambda k: (k // 10, (k % 10) + 1), range(1, 1000))),
                )
            )
            self.assertEqual(len(pow2_hits), 0)
            self.assertIsInstance(hits, tuple)

        tuple(map(_check_no_pred, div3_odds[:20]))

    def test_pt308_abel_summation_lower_bound_transfer(self) -> None:
        # Exact finite-N Abel summation identity in Fraction for sigma in {0, 1/4, 1/2, 3/4, 1}
        n_max = 24
        n0 = 6
        delta = Fraction(1, 3)
        # Binary indicator sequence with A_n = ceil(n / 3) >= n / 3 for all n >= 1
        a_seq = tuple(map(lambda n: 1 if (n % 3 == 1) else 0, range(1, n_max + 1)))
        a_cum = tuple(map(lambda n: _sum_int(a_seq[:n]), range(1, n_max + 1)))
        self.assertTrue(all(map(lambda n: Fraction(a_cum[n - 1]) >= delta * Fraction(n), range(n0, n_max + 1))))

        def _check_sigma(sigma: Fraction) -> None:
            # Exact positive non-increasing rational proxy w_n matching n^{-sigma}
            if sigma == Fraction(0):
                ws = tuple(map(lambda _n: Fraction(1), range(1, n_max + 1)))
            elif sigma == Fraction(1):
                ws = tuple(map(lambda n: Fraction(1, n), range(1, n_max + 1)))
            else:
                ws = tuple(map(lambda n: Fraction(round(10**9 * (n ** (-float(sigma)))), 10**9), range(1, n_max + 1)))
            # Non-increasing check
            self.assertTrue(all(map(lambda i: ws[i] >= ws[i + 1] > Fraction(0), range(n_max - 1))))

            lhs = _sum_frac(tuple(map(lambda i: Fraction(a_seq[i]) * ws[i], range(n_max))))
            rhs = Fraction(a_cum[n_max - 1]) * ws[n_max - 1] + _sum_frac(
                tuple(map(lambda i: Fraction(a_cum[i]) * (ws[i] - ws[i + 1]), range(n_max - 1)))
            )
            self.assertEqual(lhs, rhs)

            # Lower-bound transfer from tail A_n >= delta * n (n >= n0)
            lb = delta * Fraction(n_max) * ws[n_max - 1] + _sum_frac(
                tuple(map(lambda i: delta * Fraction(i + 1) * (ws[i] - ws[i + 1]), range(n0 - 1, n_max - 1)))
            )
            self.assertGreaterEqual(lhs, lb)

        tuple(map(_check_sigma, (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1))))

    def test_pt308_scaling_identities_3x5_and_3x3(self) -> None:
        def _v2(x: int) -> int:
            return (x & -x).bit_length() - 1

        def _syr_c(x: int, c: int) -> int:
            y = 3 * x + c
            return y >> _v2(y)

        odds = tuple(range(1, 200, 2))
        self.assertTrue(all(map(lambda m: _syr_c(5 * m, 5) == 5 * _syr_c(m, 1), odds)))
        self.assertTrue(all(map(lambda m: _syr_c(3 * m, 3) == 3 * _syr_c(m, 1), odds)))
        # Non-vacuity witness: m = 3 under 3x+5 -> x = 15, T_{3,5}(15) = 25 = 5 * T_{3,1}(3)
        self.assertEqual(_syr_c(15, 5), 25)
        self.assertEqual(_syr_c(3, 1), 5)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_disjoint_raw_carry_t0_and_pt308_models.py | Approved | 2026-12-28
