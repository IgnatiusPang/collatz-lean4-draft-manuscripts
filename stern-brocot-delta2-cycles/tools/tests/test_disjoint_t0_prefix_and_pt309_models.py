"""Dual-interpreter pure-stdlib `Fraction` tests for `SB #723` and `PT #309`.

Strictly AST zero-loop (0 For, 0 AsyncFor, 0 While, 0 comprehensions).
British spelling, zero Unicode em dashes (U+2014), zero numpy/scipy.
"""

from __future__ import annotations

import ast
import cmath
from fractions import Fraction
from functools import reduce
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


def _exact_joint_prefix_law(
    p: int,
    alpha_int: int,
    b: int,
    d: int,
) -> Tuple[Tuple[Tuple[int, ...], ...], int, int]:
    """Exact joint distribution of (Y_b mod p^{b+d}, S_b mod phi(p^d)).

    Returns (table[y][s], common_den, phi_d) using pure exact integer numerators.
    """
    m = b + d
    mod_bd = pow_int(p, m)
    ol = phi_prime_pow(p, m)
    phi_d = phi_prime_pow(p, d)
    inv2 = pow(2, -1, mod_bd)
    r_inv = pow_int(2, alpha_int)
    r_minus_1 = r_inv - 1
    norm_factor = pow_int(r_inv, ol) - 1
    bits = tuple(sorted(filter(lambda t: (ol >> t) & 1, range(ol.bit_length())), reverse=True))

    ch_map = tuple(map(lambda y: ((p * y + 1) * inv2) % mod_bd, range(mod_bd)))
    zeros_s = tuple(map(lambda _s: 0, range(phi_d)))
    zeros_ys = tuple(map(lambda _y: zeros_s, range(mod_bd)))
    init_y0 = (1,) + zeros_s[1:]
    init_state: Tuple[Tuple[int, ...], ...] = (init_y0,) + zeros_ys[1:]

    def _add_rows(r1: Tuple[int, ...], r2: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple(map(lambda i: r1[i] + r2[i], range(phi_d)))

    def _shift_scale_row(row: Tuple[int, ...], s_shift: int, wt: int) -> Tuple[int, ...]:
        return tuple(map(lambda s: wt * row[(s - s_shift) % phi_d], range(phi_d)))

    def _apply_joint_resolvent(src: Tuple[Tuple[int, ...], ...]) -> Tuple[Tuple[int, ...], ...]:
        def _double_step(
            state: Tuple[Dict[int, Tuple[Tuple[int, ...], ...]], int, int],
            t: int,
        ) -> Tuple[Dict[int, Tuple[Tuple[int, ...], ...]], int, int]:
            tbl, cur_mul, cur_sh = state
            half = 1 << (t - 1)
            wt_hi = pow_int(r_inv, half)
            prev_s = tbl[t - 1]
            nxt_s = tuple(
                map(
                    lambda y: _add_rows(
                        tuple(map(lambda s: wt_hi * prev_s[y][s], range(phi_d))),
                        tuple(
                            map(
                                lambda s: prev_s[(y * cur_mul) % mod_bd][(s - cur_sh) % phi_d],
                                range(phi_d),
                            )
                        ),
                    ),
                    range(mod_bd),
                )
            )
            tbl[t] = nxt_s
            return (tbl, (cur_mul * cur_mul) % mod_bd, (cur_sh + cur_sh) % phi_d)

        tbl0: Dict[int, Tuple[Tuple[int, ...], ...]] = {0: src}
        tbl, _, _ = reduce(_double_step, range(1, ol.bit_length()), (tbl0, 2 % mod_bd, 1 % phi_d))

        def _combine(
            acc: Tuple[Tuple[Tuple[int, ...], ...], int],
            t: int,
        ) -> Tuple[Tuple[Tuple[int, ...], ...], int]:
            arr, sp = acc
            mul = pow(2, sp, mod_bd)
            sh = sp % phi_d
            chunk_len = 1 << t
            wt = pow_int(r_inv, ol - sp - chunk_len)
            chunk = tbl[t]
            nxt = tuple(
                map(
                    lambda y: _add_rows(
                        arr[y],
                        _shift_scale_row(chunk[(y * mul) % mod_bd], sh, wt),
                    ),
                    range(mod_bd),
                )
            )
            return (nxt, sp + chunk_len)

        res, _ = reduce(_combine, bits, (zeros_ys, 0))
        return tuple(
            map(
                lambda y: tuple(map(lambda s: r_minus_1 * res[y][s], range(phi_d))),
                range(mod_bd),
            )
        )

    def _step(
        state: Tuple[Tuple[Tuple[int, ...], ...], int],
        _m: int,
    ) -> Tuple[Tuple[Tuple[int, ...], ...], int]:
        dist, den = state

        def _accum(acc: Dict[int, Tuple[int, ...]], y: int) -> Dict[int, Tuple[int, ...]]:
            row = dist[y]
            if any(row):
                ch = ch_map[y]
                shifted = tuple(map(lambda s: row[(s - 1) % phi_d], range(phi_d)))
                acc[ch] = _add_rows(acc.get(ch, zeros_s), shifted)
            return acc

        src_dict = reduce(_accum, range(mod_bd), {})
        src = tuple(map(lambda y: src_dict.get(y, zeros_s), range(mod_bd)))
        return (_apply_joint_resolvent(src), den * norm_factor)

    final_dist, final_den = reduce(_step, range(b), (init_state, 1))
    return (final_dist, final_den, phi_d)


def _dft_vec(vals: Tuple[float, ...], mod_d: int) -> Tuple[complex, ...]:
    """Compute discrete Fourier transform on Z/mod_d Z."""
    two_pi_over_n = 2.0 * math.pi / float(mod_d)
    return tuple(
        map(
            lambda eta: reduce(
                lambda acc, c: acc + vals[c] * cmath.exp(complex(0.0, two_pi_over_n * float((eta * c) % mod_d))),
                range(mod_d),
                0.0 + 0.0j,
            ),
            range(mod_d),
        )
    )


def _ramanujan_norm(p: int, d: int, eta: int) -> float:
    """Exact c_{p^d}(eta) / phi(p^d) closed form."""
    mod_d = pow_int(p, d)
    mod_dm1 = pow_int(p, d - 1)
    if eta % mod_d == 0:
        return 1.0
    if eta % mod_dm1 == 0:
        return -1.0 / float(p - 1)
    return 0.0


def _w_q_uniform(vals: Tuple[float, ...], q: float) -> float:
    """Excess L^q energy W_q(pi) = N^{q-1} sum_i |pi_i - 1/N|^q."""
    n = float(len(vals))
    inv_n = 1.0 / n
    return (n ** (q - 1.0)) * sum(map(lambda v: abs(v - inv_n) ** q, vals))


def _syr_odd_c(c: int, x: int) -> int:
    """Odd Syracuse step (3x + c) / 2^{v_2(3x + c)}."""
    y = 3 * x + c
    tz = (y & -y).bit_length() - 1
    return y >> tz


# Exact PT #309 certificate tables (K = 3, K_tail = 2, alpha = 5/9, SCALE = 10000).
_PT309_CERT_LAM: Dict[int, int] = {
    1: 391,
    2: 188,
    4: 276,
    5: 216,
    7: 181,
    8: 100,
    10: 318,
    11: 323,
    13: 157,
    14: 266,
    16: 147,
    17: 123,
    19: 353,
    20: 265,
    22: 237,
    23: 240,
    25: 163,
    26: 111,
}

_PT309_WEIGHTS: Tuple[Tuple[int, int, int], ...] = (
    (1, 2, 8522), (1, 3, 5798), (1, 4, 3945), (1, 5, 2684), (1, 6, 1826),
    (1, 7, 1242), (1, 8, 845), (1, 9, 575), (1, 10, 391), (1, 11, 266),
    (1, 12, 181), (1, 13, 123), (1, 14, 83), (1, 15, 57), (1, 16, 38),
    (1, 17, 26), (1, 18, 17),
    (2, 4, 7264), (2, 5, 4942), (2, 6, 3362), (2, 7, 2288), (2, 8, 1556),
    (2, 9, 1059), (2, 10, 720), (2, 11, 490), (2, 12, 333), (2, 13, 227),
    (2, 14, 154), (2, 15, 105), (2, 16, 71), (2, 17, 48), (2, 18, 33),
    (2, 19, 22),
    (3, 5, 9099), (3, 6, 6191), (3, 7, 4212), (3, 8, 2866), (3, 9, 1950),
    (3, 10, 1326), (3, 11, 902), (3, 12, 614), (3, 13, 417), (3, 14, 284),
    (3, 15, 193), (3, 16, 131), (3, 17, 89), (3, 18, 60), (3, 19, 41),
    (3, 20, 28),
)

_PT309_W_MAP: Dict[Tuple[int, int], int] = dict(map(lambda e: ((e[0], e[1]), e[2]), _PT309_WEIGHTS))


def _pt309_valid_children(u729: int) -> Tuple[Tuple[int, int, int], ...]:
    """Return valid (d, s, child_s27) macro-steps W = (a, 1^{d-1}) from u729 mod 729."""
    a_vals = tuple(range(2, 19))
    d_vals = (1, 2, 3)

    def _from_a(a: int) -> Tuple[Tuple[int, int, int], ...]:
        def _check_d(d: int) -> Tuple[Tuple[int, int, int], ...]:
            s = a + d - 1
            p3d = pow_int(3, d)
            p2s = pow_int(2, s)
            if p2s <= p3d:
                return ()
            num = p2s * u729 - (p3d - pow_int(2, d))
            if num % p3d != 0:
                return ()
            w_mod = num // p3d
            # Check intermediate w_j non-divisible by 3 for j = 0..d-1.
            def _inter_ok(j: int) -> bool:
                dj = j + 1
                p3j = pow_int(3, dj)
                num_j = pow_int(2, a + j) * u729 - (p3j - pow_int(2, dj))
                return (num_j % p3j == 0) and ((num_j // p3j) % 3 != 0)

            if not all(map(_inter_ok, range(d))):
                return ()
            return ((d, s, w_mod % 27),)

        return reduce(lambda acc, d: acc + _check_d(d), d_vals, ())

    return reduce(lambda acc, a: acc + _from_a(a), a_vals, ())


class TestT0PrefixSB723(unittest.TestCase):
    """Exact pure-stdlib verification of SB #723 identities and inequalities."""

    def test_ast_zero_loop_and_no_em_dash_t0_prefix_and_pt309_models(self) -> None:
        text = _SELF_PATH.read_text(encoding="utf-8")
        tree = ast.parse(text)
        banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        hits = tuple(filter(lambda node: isinstance(node, banned), ast.walk(tree)))
        self.assertEqual(len(hits), 0)
        self.assertEqual(text.count("\u2014"), 0)

    def test_ramanujan_annihilation_d_ge_2_and_zero_coupling_counterexample(self) -> None:
        # Verify average over s in G_d matches c_{p^d}(eta) / phi(p^d) exactly for d = 1,2,3 (p=3) and d = 1,2 (p=5).
        def _check_pd(pd: Tuple[int, int]) -> None:
            p, d = pd
            mod_d = pow_int(p, d)
            phi_d = phi_prime_pow(p, d)
            joint, den, _ = _exact_joint_prefix_law(p, 1, 1, d)
            nu_d = tuple(
                map(
                    lambda u: float(
                        Fraction(
                            reduce(lambda acc, q_i: acc + _sum_int(joint[u + q_i * mod_d]), range(p), 0),
                            den,
                        )
                    ),
                    range(mod_d),
                )
            )
            hat = _dft_vec(nu_d, mod_d)
            inv2_pow = tuple(map(lambda s: pow(2, -s, mod_d), range(phi_d)))

            def _check_eta(eta: int) -> None:
                avg = sum(map(lambda r: hat[(eta * r) % mod_d], inv2_pow)) / float(phi_d)
                expected = _ramanujan_norm(p, d, eta)
                self.assertAlmostEqual(avg.real, expected, places=12)
                self.assertAlmostEqual(avg.imag, 0.0, places=12)
                if d >= 2 and eta % pow_int(p, d - 1) != 0:
                    self.assertLess(abs(avg), 1e-12)

            tuple(map(_check_eta, range(mod_d)))

        tuple(map(_check_pd, ((3, 1), (3, 2), (3, 3), (5, 1), (5, 2))))

        # Explicit zero-coupling counterexample at p = 3, d = 2, alpha = 1:
        # kt(c) = (1 + cos(2*pi*c/9)) / 9 => DFT supported on {0, 1, 8}, where nu_bar = 0.
        mod_2 = 9
        phi_2 = 6
        joint2, den2, _ = _exact_joint_prefix_law(3, 1, 1, 2)
        nu2 = tuple(
            map(
                lambda u: float(
                    Fraction(
                        reduce(lambda acc, q_i: acc + _sum_int(joint2[u + q_i * mod_2]), range(3), 0),
                        den2,
                    )
                ),
                range(mod_2),
            )
        )
        kt = tuple(map(lambda c: (1.0 + math.cos(2.0 * math.pi * float(c) / 9.0)) / 9.0, range(mod_2)))
        self.assertAlmostEqual(sum(kt), 1.0, places=15)
        mu = tuple(
            map(
                lambda c: sum(
                    map(
                        lambda s: sum(
                            map(
                                lambda u: nu2[u] * kt[(c - pow(2, -s, mod_2) * u) % mod_2],
                                filter(lambda u: u % 3 != 0, range(mod_2)),
                            )
                        ) / float(phi_2),
                        range(phi_2),
                    )
                ),
                range(mod_2),
            )
        )
        max_mu_dev = max(map(lambda v: abs(v - 1.0 / 9.0), mu))
        tv_kt = 0.5 * sum(map(lambda v: abs(v - 1.0 / 9.0), kt))
        gamma15_kt = math.log((9.0 ** 0.5) * sum(map(lambda v: v ** 1.5, kt))) / (0.5 * 2.0 * math.log(3.0))
        self.assertLess(max_mu_dev, 1e-15)
        self.assertGreater(tv_kt, 0.31)
        self.assertGreater(gamma15_kt, 0.16)

    def test_d1_parity_twist_identity(self) -> None:
        # At p = 3, d = 1, alpha = 1: nu_1(1) = 1/3, nu_1(2) = 2/3.
        joint1, den1, phi1 = _exact_joint_prefix_law(3, 1, 2, 1)
        self.assertEqual(phi1, 2)
        nu1_1 = Fraction(_sum_int(tuple(map(lambda q_i: _sum_int(joint1[1 + 3 * q_i]), range(9)))), den1)
        nu1_2 = Fraction(_sum_int(tuple(map(lambda q_i: _sum_int(joint1[2 + 3 * q_i]), range(9)))), den1)
        self.assertEqual(nu1_1, Fraction(1, 3))
        self.assertEqual(nu1_2, Fraction(2, 3))
        # Exact Fourier value nu_hat_1(1) = -1/2 - i*sqrt(3)/6.
        nu_hat_1 = _dft_vec((0.0, float(nu1_1), float(nu1_2)), 3)[1]
        self.assertAlmostEqual(nu_hat_1.real, -0.5, places=15)
        self.assertAlmostEqual(nu_hat_1.imag, -math.sqrt(3.0) / 6.0, places=15)
        # Verify exact parity-twist decomposition for every unit x0 mod 9:
        # mu_hat_{x0}(1) = -0.5 * kt_hat_{x0}(1) - (i*sqrt(3)/6) * E_{pi_{x0}}[(-1)^{S_b} e(c/3)].
        omega = cmath.exp(complex(0.0, 2.0 * math.pi / 3.0))
        nu_b = tuple(
            map(
                lambda x0: sum(map(lambda c: _sum_int(joint1[x0 + 9 * c]), range(3))),
                range(9),
            )
        )
        units_b = tuple(filter(lambda x0: x0 % 3 != 0, range(9)))

        def _check_unit(x0: int) -> None:
            mass = float(nu_b[x0])
            pi = tuple(
                map(
                    lambda c: tuple(map(lambda s: float(joint1[x0 + 9 * c][s]) / mass, range(2))),
                    range(3),
                )
            )
            kt_c = tuple(map(lambda c: pi[c][0] + pi[c][1], range(3)))
            kt_hat_1 = _dft_vec(kt_c, 3)[1]
            parity_exp = sum(
                map(
                    lambda c: (pi[c][0] - pi[c][1]) * (omega ** c),
                    range(3),
                )
            )
            # Raw carry mu_{x0}(c) = sum_{s, u} pi(c - 2^{-s} u, s) * nu_1(u)
            mu_c = tuple(
                map(
                    lambda c: sum(
                        map(
                            lambda s: sum(
                                map(
                                    lambda u_pair: pi[(c - pow(2, -s, 3) * u_pair[0]) % 3][s] * float(u_pair[1]),
                                    ((1, nu1_1), (2, nu1_2)),
                                )
                            ),
                            range(2),
                        )
                    ),
                    range(3),
                )
            )
            mu_hat_1 = _dft_vec(mu_c, 3)[1]
            rhs = -0.5 * kt_hat_1 - complex(0.0, math.sqrt(3.0) / 6.0) * parity_exp
            self.assertAlmostEqual(mu_hat_1.real, rhs.real, places=14)
            self.assertAlmostEqual(mu_hat_1.imag, rhs.imag, places=14)

        tuple(map(_check_unit, units_b))

    def test_step_char_gap_and_subgap_arithmetic(self) -> None:
        # 1 - |tau(theta_j)| >= 4 / 9^d for all d in 1..4 and 1 <= j < phi(3^d).
        def _check_d(d: int) -> None:
            phi_d = phi_prime_pow(3, d)
            rhs = 4.0 / float(pow_int(9, d))

            def _check_j(j: int) -> None:
                theta = 2.0 * math.pi * float(j) / float(phi_d)
                tau_mod = 1.0 / math.sqrt(5.0 - 4.0 * math.cos(theta))
                self.assertGreaterEqual(1.0 - tau_mod, rhs - 1e-15)

            tuple(map(_check_j, range(1, phi_d)))

        tuple(map(_check_d, (1, 2, 3, 4)))

        # Lemma 2 slack check: 35 * floor(19*b/20) >= 32 * (b + d) for b >= 60, d <= b // 40.
        def _check_b(b: int) -> None:
            j0 = (19 * b) // 20
            d_max = b // 40
            self.assertGreaterEqual(35 * j0, 32 * (b + d_max))

        tuple(map(_check_b, (60, 61, 79, 80, 100, 200, 1000)))

    def test_shifted_carry_data_processing_and_martingale(self) -> None:
        qs = (1.25, 1.5, 1.75, 2.0)

        def _check_bd(bd: Tuple[int, int]) -> None:
            b, d = bd
            mod_b = pow_int(3, b)
            mod_d = pow_int(3, d)
            phi_b = phi_prime_pow(3, b)
            phi_bd = phi_prime_pow(3, b + d)
            joint, den, phi_d = _exact_joint_prefix_law(3, 1, b, d)
            units_b = tuple(filter(lambda x: x % 3 != 0, range(mod_b)))

            def _check_unit(x0: int) -> None:
                mass = _sum_int(tuple(map(lambda c: _sum_int(joint[x0 + c * mod_b]), range(mod_d))))
                h_b = Fraction(phi_b * mass, den)
                h_pref_c = tuple(
                    map(
                        lambda c: Fraction(phi_bd * _sum_int(joint[x0 + c * mod_b]), den),
                        range(mod_d),
                    )
                )
                # Exact martingale identity: (1 / 3^d) sum_c H_{b,d}^{pref}(x0 + 3^b c) = H_b(x0).
                self.assertEqual(sum_frac(h_pref_c) / Fraction(mod_d), h_b)

                # Joint carry distribution of size 3^d * phi(3^d).
                kt_joint = tuple(
                    reduce(
                        lambda acc, c: acc + tuple(map(lambda s: float(joint[x0 + c * mod_b][s]) / float(mass), range(phi_d))),
                        range(mod_d),
                        (),
                    )
                )
                self.assertAlmostEqual(sum(kt_joint), 1.0, places=14)

                # For every shift a in Z/3^d Z, pushforward nu_tilde_{x0, a}(v) = sum_s kt_joint(a - 2^{-s} v, s).
                def _check_a(a: int) -> None:
                    nu_tilde = tuple(
                        map(
                            lambda v: sum(
                                map(
                                    lambda s: float(joint[x0 + ((a - pow(2, -s, mod_d) * v) % mod_d) * mod_b][s]) / float(mass),
                                    range(phi_d),
                                )
                            ),
                            range(mod_d),
                        )
                    )
                    self.assertAlmostEqual(sum(nu_tilde), 1.0, places=14)
                    tuple(
                        map(
                            lambda q: self.assertLessEqual(
                                _w_q_uniform(nu_tilde, q),
                                _w_q_uniform(kt_joint, q) + 1e-12,
                            ),
                            qs,
                        )
                    )

                tuple(map(_check_a, range(mod_d)))

            tuple(map(_check_unit, units_b))

        tuple(map(_check_bd, ((2, 1), (2, 2))))


class TestMacroOneTailPT309(unittest.TestCase):
    """Exact integer verification of PT #309 certificate, closed forms, and foils."""

    def test_ast_zero_loop_and_no_em_dash_t0_prefix_and_pt309_models_2(self) -> None:
        text = _SELF_PATH.read_text(encoding="utf-8")
        tree = ast.parse(text)
        banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        hits = tuple(filter(lambda node: isinstance(node, banned), ast.walk(tree)))
        self.assertEqual(len(hits), 0)
        self.assertEqual(text.count("\u2014"), 0)

    def test_pt309_weight_table_49_exact_bounds(self) -> None:
        self.assertEqual(len(_PT309_WEIGHTS), 49)
        scale9 = pow_int(10, 36)

        def _check_entry(entry: Tuple[int, int, int]) -> None:
            d, s, w = entry
            p2 = pow_int(2, 5 * s)
            rhs = pow_int(3, 5 * d) * scale9
            self.assertLessEqual(pow_int(w, 9) * p2, rhs)
            self.assertLess(rhs, pow_int(w + 1, 9) * p2)

        tuple(map(_check_entry, _PT309_WEIGHTS))

    def test_pt309_all_486_lifts_exact_int(self) -> None:
        lifts = tuple(filter(lambda u: u % 3 != 0, range(729)))
        self.assertEqual(len(lifts), 486)
        self.assertEqual(len(_PT309_CERT_LAM), 18)

        def _eval_lift(u729: int) -> Tuple[Fraction, int, int, int, int]:
            s27 = u729 % 27
            lam_u = _PT309_CERT_LAM[s27]
            lhs = 10000 * lam_u
            children = _pt309_valid_children(u729)
            rhs = _sum_int(tuple(map(lambda ch: _PT309_W_MAP[(ch[0], ch[1])] * _PT309_CERT_LAM[ch[2]], children)))
            self.assertGreaterEqual(rhs, lhs, f"lift u729={u729} failed: {rhs} < {lhs}")
            return (Fraction(rhs, lhs), u729, s27, lhs, rhs)

        results = tuple(map(_eval_lift, lifts))
        min_res = min(results, key=lambda r: r[0])
        self.assertEqual(min_res[0], Fraction(47861, 46250))
        self.assertEqual(min_res[1], 215)
        self.assertEqual(min_res[2], 26)
        self.assertEqual(min_res[3], 1110000)
        self.assertEqual(min_res[4], 1148664)

    def test_pt309_closed_form_u_gt_4c_and_root_escape(self) -> None:
        # Closed-form identity 3^{k+1} w_k = 2^{a+k} u - (3^{k+1} - 2^{k+1}) c
        # and boundary u > 4c for all k in {0, 1, 2}, a >= 2 with 2^{a+k} > 3^{k+1}.
        def _check_ak(ak: Tuple[int, int]) -> None:
            a, k = ak
            p3 = pow_int(3, k + 1)
            p2 = pow_int(2, a + k)
            if p2 <= p3:
                return
            coeff_u = p2 - p3
            coeff_c = p3 - pow_int(2, k + 1)
            self.assertGreaterEqual(4 * coeff_u, coeff_c)

        pairs = reduce(
            lambda acc, k: acc + tuple(map(lambda a: (a, k), range(2, 19))),
            (0, 1, 2),
            (),
        )
        tuple(map(_check_ak, pairs))

        # Tightest case (a=3, k=2): 5u > 19c holds for u > 4c since 4*5 = 20 > 19.
        self.assertEqual(pow_int(2, 5) - pow_int(3, 3), 5)
        self.assertEqual(pow_int(3, 3) - pow_int(2, 3), 19)

        # Base bound and clean K_pos constants (C_scale = 1).
        self.assertGreaterEqual(pow_int(557, 9) * pow_int(3, 5), pow_int(2, 90))
        self.assertLessEqual(pow_int(43, 5), pow_int(9, 9))
        self.assertLessEqual(391 * 557, 2200 * 100)
        self.assertLessEqual(391 * 557 * 9, 20000 * 100)

        # Root escape a_0 in {4, 5, 6, 7} for every odd (c mod 27, b mod 27) with 3 nmid c, 3 nmid b.
        units_27 = tuple(filter(lambda x: x % 3 != 0, range(27)))
        a0s = (4, 5, 6, 7)

        def _check_b(b27: int) -> None:
            def _ok_for_c(c27: int) -> bool:
                return any(
                    map(
                        lambda a0: ((pow_int(2, a0) * b27 - c27) % 3 == 0)
                        and (((pow_int(2, a0) * b27 - c27) // 3) % 3 != 0),
                        a0s,
                    )
                )

            self.assertTrue(all(map(_ok_for_c, units_27)))

        tuple(map(_check_b, units_27))

    def test_pt309_separation_foils(self) -> None:
        # 3x + 5 scaling foil: syr_5(5 * m) = 5 * syr_1(m)
        self.assertTrue(all(map(lambda m: _syr_odd_c(5, 5 * m) == 5 * _syr_odd_c(1, m), range(1, 50, 2))))
        # 3x + 3 scaling foil and b=3 basin {3, 15}
        self.assertTrue(all(map(lambda m: _syr_odd_c(3, 3 * m) == 3 * _syr_odd_c(1, m), range(1, 50, 2))))
        self.assertEqual(_syr_odd_c(3, 3), 3)
        self.assertEqual(_syr_odd_c(3, 15), 3)
        # 5x + 1 odd cycles: 1 (length 2) and 13 (length 3)
        def _syr5(x: int) -> int:
            y = 5 * x + 1
            tz = (y & -y).bit_length() - 1
            return y >> tz

        self.assertEqual(_syr5(_syr5(1)), 1)
        self.assertEqual(_syr5(_syr5(_syr5(13))), 13)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_disjoint_t0_prefix_and_pt309_models.py | Approved | 2026-12-28
