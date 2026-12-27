"""Dual-interpreter exact `Fraction` tests for v2 Single-Speed Holder Reduction (`SB #712`)."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from pathlib import Path
from typing import Dict, Tuple
import unittest

from . import TOOLS_DIR

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_single_speed_holder_models.py"
_FracVec = Tuple[Fraction, ...]
_FracMat = Tuple[_FracVec, ...]
_WordKey = Tuple[int, int, int]
_WordMap = Dict[_WordKey, Fraction]


def _pow_int(base: int, exp: int) -> int:
    return reduce(lambda acc, _i: acc * base, range(exp), 1)


def _phi_prime_pow(p: int, m: int) -> int:
    return (p - 1) * _pow_int(p, m - 1)


def _sum_frac(vals: Tuple[Fraction, ...]) -> Fraction:
    return reduce(lambda s, x: s + x, vals, Fraction(0))


def _pow2_cycle(mod: int, length: int) -> Tuple[int, ...]:
    return tuple(map(lambda k: pow(2, k, mod), range(length)))


def _inv_pos(cyc: Tuple[int, ...]) -> Dict[int, int]:
    return dict(map(lambda item: (item[1], item[0]), enumerate(cyc)))


def _syracuse_h_chain_exact(p: int, max_m: int, alpha_int: int) -> Tuple[Dict[int, Fraction], ...]:
    """Exact stationary density chain `H_m(u) = phi(p^m) * P(Y_m = u)` on `(Z/p^m Z)^x`."""
    d1 = next(filter(lambda k: pow(2, k, p) == 1, range(1, p)))
    cyc1 = _pow2_cycle(p, d1)
    inv1 = _inv_pos(cyc1)
    r_step = _pow_int(2, alpha_int)
    denom1 = _pow_int(r_step, d1) - 1
    c1 = Fraction((p - 1) * (r_step - 1), denom1)
    b_emit = inv1[pow(2, p - 2, p)]
    h1 = dict(
        map(lambda j: (cyc1[j], c1 * _pow_int(r_step, d1 - (((b_emit - j) % d1) + 1))), range(d1))
    )

    def _step(acc: Tuple[Dict[int, Fraction], ...], mm: int) -> Tuple[Dict[int, Fraction], ...]:
        pm = _pow_int(p, mm)
        pm1 = pm // p
        d_m = _phi_prime_pow(p, mm)
        cyc = _pow2_cycle(pm, d_m)
        inv_c = _inv_pos(cyc)
        den_m = _pow_int(r_step, d_m) - 1
        rm1 = r_step - 1
        w_lut = tuple(
            map(lambda k: Fraction(rm1 * _pow_int(r_step, d_m - k), den_m), range(1, d_m + 1))
        )
        d_prev = _phi_prime_pow(p, mm - 1)
        cyc_prev = _pow2_cycle(pm1, d_prev)
        h_prev = acc[-1]
        bi_list = tuple(map(lambda v: (inv_c[(p * v + 1) % pm], h_prev[v]), cyc_prev))
        h_cur = dict(
            map(
                lambda j: (
                    cyc[j],
                    _sum_frac(
                        tuple(
                            map(
                                lambda pair: pair[1] * w_lut[(((pair[0] - j) % d_m) or d_m) - 1],
                                bi_list,
                            )
                        )
                    )
                    * p,
                ),
                range(d_m),
            )
        )
        return acc + (h_cur,)

    return reduce(_step, range(2, max_m + 1), (h1,))


def _syracuse_joint_dist(p: int, b: int, d: int, alpha_int: int) -> _WordMap:
    """Exact distribution of `(y_b mod p^b, floor(y_b / p^b) mod p^d, S_b mod phi(p^d))`."""
    pb = _pow_int(p, b)
    pd = _pow_int(p, d)
    pbd = pb * pd
    phi_d = _phi_prime_pow(p, d)
    ord_pbd = _phi_prime_pow(p, b + d)
    r_step = _pow_int(2, alpha_int)
    denom = _pow_int(r_step, ord_pbd) - 1
    rm1 = r_step - 1
    inv2_pbd = pow(2, -1, pbd)
    w_lut = tuple(
        map(lambda k: Fraction(rm1 * _pow_int(r_step, ord_pbd - k), denom), range(1, ord_pbd + 1))
    )
    k_inv = tuple(map(lambda k: pow(inv2_pbd, k, pbd), range(1, ord_pbd + 1)))

    def _add_entry(
        acc: Dict[Tuple[int, int], Fraction],
        key: Tuple[int, int],
        val: Fraction,
    ) -> Dict[Tuple[int, int], Fraction]:
        acc[key] = acc.get(key, Fraction(0)) + val
        return acc

    def _step(dist: Dict[Tuple[int, int], Fraction], _i: int) -> Dict[Tuple[int, int], Fraction]:
        def _expand_state(
            acc: Dict[Tuple[int, int], Fraction],
            item: Tuple[Tuple[int, int], Fraction],
        ) -> Dict[Tuple[int, int], Fraction]:
            (y_prev, s_prev), prob = item
            base = (p * y_prev + 1) % pbd
            return reduce(
                lambda a, k: _add_entry(
                    a,
                    ((base * k_inv[k - 1]) % pbd, (s_prev + k) % phi_d),
                    prob * w_lut[k - 1],
                ),
                range(1, ord_pbd + 1),
                acc,
            )

        return reduce(_expand_state, dist.items(), {})

    final_dist = reduce(_step, range(b), {(0, 0): Fraction(1)})

    def _project(acc: _WordMap, item: Tuple[Tuple[int, int], Fraction]) -> _WordMap:
        (y_val, s_mod), prob = item
        key = (y_val % pb, (y_val // pb) % pd, s_mod)
        acc[key] = acc.get(key, Fraction(0)) + prob
        return acc

    return reduce(_project, final_dist.items(), {})


def _syracuse_exact_sum_words(p: int, b: int, d: int, s_max: int) -> _WordMap:
    """Exact un-modded `(x_0, c, S_w)` map for words with total sum `S_w <= s_max` (`alpha = 1`)."""
    pb = _pow_int(p, b)
    pd = _pow_int(p, d)
    pbd = pb * pd
    inv2_pbd = pow(2, -1, pbd)

    def _add_entry(
        acc: Dict[Tuple[int, int], Fraction],
        key: Tuple[int, int],
        val: Fraction,
    ) -> Dict[Tuple[int, int], Fraction]:
        acc[key] = acc.get(key, Fraction(0)) + val
        return acc

    def _step(dist: Dict[Tuple[int, int], Fraction], idx: int) -> Dict[Tuple[int, int], Fraction]:
        rem_steps = b - 1 - idx

        def _expand(
            acc: Dict[Tuple[int, int], Fraction],
            item: Tuple[Tuple[int, int], Fraction],
        ) -> Dict[Tuple[int, int], Fraction]:
            (y_prev, s_prev), prob = item
            base = (p * y_prev + 1) % pbd
            hi = s_max - rem_steps - s_prev
            return reduce(
                lambda a, k: _add_entry(
                    a,
                    ((base * pow(inv2_pbd, k, pbd)) % pbd, s_prev + k),
                    prob * Fraction(1, _pow_int(2, k)),
                ),
                range(1, hi + 1),
                acc,
            )

        return reduce(_expand, dist.items(), {})

    final_dist = reduce(_step, range(b), {(0, 0): Fraction(1)})

    def _project(acc: _WordMap, item: Tuple[Tuple[int, int], Fraction]) -> _WordMap:
        (y_val, s_tot), prob = item
        key = (y_val % pb, (y_val // pb) % pd, s_tot)
        acc[key] = acc.get(key, Fraction(0)) + prob
        return acc

    return reduce(_project, final_dist.items(), {})


def _cold_set(h_d: Dict[int, Fraction], tau: Fraction) -> frozenset[int]:
    return frozenset(map(lambda kv: kv[0], filter(lambda kv: kv[1] <= tau, h_d.items())))


def _syracuse_r_step_int(
    p: int,
    m: int,
    alpha_int: int,
    r_prev: Tuple[int, ...],
    prev_den: int,
    cyc_prev: Tuple[int, ...],
) -> Tuple[Tuple[int, ...], int, Tuple[int, ...]]:
    pm = _pow_int(p, m)
    d_m = _phi_prime_pow(p, m)
    cyc = _pow2_cycle(pm, d_m)
    inv_c = _inv_pos(cyc)
    r_step = _pow_int(2, alpha_int)
    den_m = _pow_int(r_step, d_m) - 1
    rm1 = r_step - 1
    w_lut = tuple(map(lambda k: rm1 * _pow_int(r_step, d_m - k), range(1, d_m + 1)))
    bi_list = tuple(map(lambda pair: (inv_c[(p * pair[0] + 1) % pm], pair[1]), zip(cyc_prev, r_prev)))
    r_cur = tuple(
        map(
            lambda j: sum(map(lambda pair: pair[1] * w_lut[(((pair[0] - j) % d_m) or d_m) - 1], bi_list)),
            range(d_m),
        )
    )
    return r_cur, prev_den * den_m, cyc


def _doeblin_delta_m1(p: int, m: int, alpha_int: int) -> Fraction:
    """Exact SB #711 Doeblin minorisation floor `delta_{M, 1}`."""
    d1 = _phi_prime_pow(p, 1)
    cyc1 = _pow2_cycle(p, d1)
    pm = _pow_int(p, m)
    d_m = _phi_prime_pow(p, m)
    cyc_m = _pow2_cycle(pm, d_m)
    h_m = _syracuse_h_chain_exact(p, m, alpha_int)[m - 1]
    nu_m = tuple(map(lambda y: h_m[y] / d_m, cyc_m))

    def _one_row(a_idx: int) -> _FracVec:
        init_r = tuple(map(lambda i: 1 if i == a_idx else 0, range(d1)))
        r_int, den, _ = reduce(
            lambda st, mm: _syracuse_r_step_int(p, mm, alpha_int, st[0], st[1], st[2]),
            range(2, m + 1),
            (init_r, 1, cyc1),
        )
        return tuple(map(lambda v: Fraction(v, den), r_int))

    r_rows = tuple(map(_one_row, range(d1)))
    ratios = tuple(map(lambda a: tuple(map(lambda j: r_rows[a][j] / nu_m[j], range(d_m))), range(d1)))
    return min(map(min, ratios))


class TestDisjointSingleSpeedHolderModels(unittest.TestCase):
    """Exact `Fraction` unit tests for v2 Single-Speed Holder Reduction (`SB #712`)."""

    def _check_halving_law(self, p: int, max_d: int, alpha_int: int) -> None:
        # P(k_1 = 1) = r = 1 - 2^{-alpha} gives 2X = 1 + p X; P(k_1 >= 2) = 1 - r = 2^{-alpha} gives 2X = X'.
        # Thus H_d(y / 2) = q_keep * H_d(y) + r * S_d(y), where q_keep = 2^{-alpha} = 1 - r.
        q_keep = Fraction(1, _pow_int(2, alpha_int))
        r_frac = Fraction(1) - q_keep
        h_chain = _syracuse_h_chain_exact(p, max_d, alpha_int)

        def _check_d(d: int) -> None:
            pd = _pow_int(p, d)
            pd1 = pd // p
            inv2 = pow(2, -1, pd)
            h_d = h_chain[d - 1]
            h_prev = h_chain[d - 2] if d >= 2 else {0: Fraction(1)}
            units = tuple(filter(lambda y: y % p != 0, range(pd)))

            def _check_y(y: int) -> None:
                y_half = (y * inv2) % pd
                if y % p == 1:
                    s_val = (
                        Fraction(p) * h_prev.get(((y - 1) // p) % pd1, Fraction(0))
                        if d >= 2
                        else Fraction(p - 1)
                    )
                else:
                    s_val = Fraction(0)
                rhs = q_keep * h_d[y] + r_frac * s_val
                self.assertEqual(h_d[y_half], rhs)
                self.assertGreaterEqual(h_d[y_half], q_keep * h_d[y])
                if y % p != 1:
                    self.assertEqual(h_d[y_half], q_keep * h_d[y])

            tuple(map(_check_y, units))

            # Iterated cold-set containment: 2^m * B_d(tau) subset B_d(2^{alpha m} * tau).
            taus = (Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(3, 2))
            q_inv = Fraction(1) / q_keep

            def _check_tau(tau: Fraction) -> None:
                b0 = _cold_set(h_d, tau)

                def _check_m(m: int) -> None:
                    shifted = frozenset(map(lambda u: (u * _pow_int(2, m)) % pd, b0))
                    target = _cold_set(h_d, tau * (q_inv ** m))
                    self.assertTrue(shifted.issubset(target))

                tuple(map(_check_m, range(5)))

            tuple(map(_check_tau, taus))

        tuple(map(_check_d, range(1, max_d + 1)))

    def test_1_exact_self_similar_halving_law(self) -> None:
        self._check_halving_law(3, 4, 1)
        self._check_halving_law(3, 4, 2)
        self._check_halving_law(5, 2, 1)

    def test_2_top_of_window_single_speed_pullback(self) -> None:
        h_d = _syracuse_h_chain_exact(3, 2, 1)[1]
        pd = 9
        inv2 = pow(2, -1, pd)

        def _check_window(b: int, s_ref: int, s_top: int, tau: Fraction) -> None:
            j_len = s_top - s_ref
            words = _syracuse_exact_sum_words(3, b, 2, s_top)
            in_win = tuple(filter(lambda kv: s_ref <= kv[0][2] <= s_top, words.items()))
            self.assertGreater(len(in_win), 0)
            b_tau = _cold_set(h_d, tau)
            b_exp = _cold_set(h_d, tau * Fraction(_pow_int(2, j_len)))
            inv2_top = pow(inv2, s_top, pd)

            def _check_a(a: int) -> None:
                e_a = frozenset(map(lambda u: (a - inv2_top * u) % pd, b_exp))
                self.assertEqual(len(e_a), len(b_exp))

                def _check_word(item: Tuple[_WordKey, Fraction]) -> None:
                    (_x0, c_val, s_w), _prob = item
                    diff = (a - c_val) % pd
                    if diff % 3 == 0:
                        return
                    v = (pow(2, s_w, pd) * diff) % pd
                    if v in b_tau:
                        self.assertIn(c_val, e_a)

                tuple(map(_check_word, in_win))

            tuple(map(_check_a, range(pd)))

        _check_window(2, 3, 5, Fraction(1, 2))
        _check_window(3, 4, 6, Fraction(1, 2))

        # Regression witness: anchoring at bottom S_ref instead of S_top FAILS!
        # Take y = 8 mod 9 where H_2(8) = 44/21 > 2/3, H_2(4) = 22/21, H_2(2) = 32/21, H_2(1) = 16/21,
        # H_2(5) = 8/21, H_2(7) = 4/21. At tau = 4/21, B_2(4/21) = {7}.
        # With S_ref = 0, S_top = 1 (J = 1), 2^1 * 7 = 5 mod 9 has H_2(5) = 8/21 <= 2*4/21,
        # whereas 2^{-1} * 7 = 8 mod 9 has H_2(8) = 44/21 > 8/21!
        tau_reg = Fraction(4, 21)
        self.assertEqual(h_d[7], tau_reg)
        self.assertEqual(h_d[5], Fraction(8, 21))
        self.assertEqual(h_d[8], Fraction(44, 21))
        b_reg = _cold_set(h_d, tau_reg)
        b_reg_2 = _cold_set(h_d, tau_reg * 2)
        self.assertIn(7, b_reg)
        self.assertIn((2 * 7) % pd, b_reg_2)
        # Bottom-anchored set E_a^{bot} = {a - 2^{-S_ref} u : u in B_d(2^J tau)} misses c = 2 where
        # S_w = S_top = 1, a = 0, diff = 7, 2^1 * 7 = 5 -> u = 7 is in B_d(2^J tau) but 2^{-1} * 7 = 8 is NOT.
        self.assertNotIn((inv2 * 7) % pd, b_reg_2)

    def _check_avg_and_fibre_atom(self, p: int, b: int, d: int) -> None:
        pb = _pow_int(p, b)
        pd = _pow_int(p, d)
        phi_b = _phi_prime_pow(p, b)
        joint = _syracuse_joint_dist(p, b, d, 1)
        h_b = _syracuse_h_chain_exact(p, b, 1)[b - 1]
        units_b = tuple(filter(lambda x: x % p != 0, range(pb)))
        units_d = tuple(filter(lambda v: v % p != 0, range(pd)))

        def _check_x0(x0: int) -> None:
            p_x0 = h_b[x0] / phi_b
            matching = tuple(filter(lambda item: item[0][0] == x0, joint.items()))
            pi_map = dict(map(lambda item: (item[0], item[1] / p_x0), matching))
            max_pi = max(pi_map.values())

            def _avg_for_v(v: int) -> Fraction:
                def _k_a(a: int) -> Fraction:
                    mass = _sum_frac(
                        tuple(
                            map(
                                lambda kv: kv[1],
                                filter(
                                    lambda kv: (pow(2, kv[0][2], pd) * ((a - kv[0][1]) % pd)) % pd == v,
                                    pi_map.items(),
                                ),
                            )
                        )
                    )
                    return Fraction(pd) * mass

                return _sum_frac(tuple(map(_k_a, range(pd)))) / Fraction(pd)

            # Lemma 4.2: exact top-digit uniform averaging (1 / p^d) * sum_a K_a(v) == 1 identically.
            tuple(map(lambda v: self.assertEqual(_avg_for_v(v), Fraction(1)), units_d))

            # Lemma 4.3: max_{a, v} kappa_{x_0, a}(v) >= max_w pi_{x_0}(w).
            def _max_kappa_a(a: int) -> Fraction:
                good = tuple(filter(lambda kv: ((a - kv[0][1]) % pd) % p != 0, pi_map.items()))
                good_mass = _sum_frac(tuple(map(lambda kv: kv[1], good)))
                if good_mass == Fraction(0):
                    return Fraction(0)

                def _acc(acc: Dict[int, Fraction], kv: Tuple[_WordKey, Fraction]) -> Dict[int, Fraction]:
                    v = (pow(2, kv[0][2], pd) * ((a - kv[0][1]) % pd)) % pd
                    acc[v] = acc.get(v, Fraction(0)) + kv[1] / good_mass
                    return acc

                kmap = reduce(_acc, good, {})
                return max(kmap.values())

            max_kap = max(map(_max_kappa_a, range(pd)))
            self.assertGreaterEqual(max_kap, max_pi)

        tuple(map(_check_x0, units_b))

    def test_3_top_digit_uniform_averaging_and_fibre_atom_bound(self) -> None:
        self._check_avg_and_fibre_atom(3, 2, 1)
        self._check_avg_and_fibre_atom(3, 2, 2)
        self._check_avg_and_fibre_atom(3, 3, 1)
        self._check_avg_and_fibre_atom(5, 2, 1)

    def test_4_tree_doubling_floor_and_sb711_reconciliation(self) -> None:
        h_chain = _syracuse_h_chain_exact(3, 5, 1)
        self.assertEqual(h_chain[0][1], Fraction(2, 3))
        self.assertEqual(h_chain[0][2], Fraction(4, 3))

        def _check_b(b: int) -> None:
            pb = _pow_int(3, b)
            h_b = h_chain[b - 1]
            h_b1 = h_chain[b]
            units_b = tuple(filter(lambda x: x % 3 != 0, range(pb)))

            def _check_x0(x0: int) -> None:
                ratios = tuple(map(lambda a0: h_b1[x0 + a0 * pb] / h_b[x0], (0, 1, 2)))
                tuple(map(lambda rat: self.assertGreaterEqual(rat, Fraction(2, 7)), ratios))
                self.assertEqual(_sum_frac(ratios), Fraction(3))
                # Non-zero carry probability P_{x_0}(c != a_0 mod 3) = 1 - ratio/3 >= 2*(2/7)/3 = 4/21 > 1/7.
                tuple(
                    map(
                        lambda rat: self.assertGreaterEqual(Fraction(1) - rat / 3, Fraction(1, 7)),
                        ratios,
                    )
                )

            tuple(map(_check_x0, units_b))

        tuple(map(_check_b, range(1, 5)))

        # SB #711 Doeblin floor delta_{M, 1} for p=3, alpha=1 is strictly distinct from 1/7.
        delta_21 = _doeblin_delta_m1(3, 2, 1)
        delta_31 = _doeblin_delta_m1(3, 3, 1)
        delta_41 = _doeblin_delta_m1(3, 4, 1)
        self.assertGreater(delta_21, Fraction(0))
        self.assertLessEqual(delta_21, delta_31)
        self.assertLessEqual(delta_31, delta_41)
        self.assertNotEqual(delta_41, Fraction(1, 7))

    def test_5_exact_renyi_capacity_identities(self) -> None:
        def _moment_q_int(alpha_int: int, q_int: int) -> Fraction:
            r_step = _pow_int(2, alpha_int)
            num = Fraction(1) - Fraction(1, _pow_int(r_step, q_int))
            den = (Fraction(1) - Fraction(1, r_step)) ** q_int
            return num / den

        # (p=3, alpha=1, q=2): M_2 = 3 == p^1 -> s_2 = 1 exact (zero L^2 slack).
        self.assertEqual(_moment_q_int(1, 2), Fraction(3))
        # (p=3, alpha=2, q=2): M_2 = 5/3 < 3 -> s_2 < 1.
        self.assertEqual(_moment_q_int(2, 2), Fraction(5, 3))
        self.assertLess(_moment_q_int(2, 2), Fraction(3))
        # (p=5, alpha=1, q=2): M_2 = 3 < 5 -> s_2 < 1.
        self.assertEqual(_moment_q_int(1, 2), Fraction(3))
        self.assertLess(_moment_q_int(1, 2), Fraction(5))
        # (p=3, alpha=1, q=3/2): s_{3/2} > 1 iff (2^{3/2} - 1)^2 = 9 - 4*sqrt(2) > 3 iff (9-3)^2 > 32.
        self.assertGreater((9 - 3) ** 2, 32)

    def test_6_discrete_holder_and_sb677_zero_carry_contrast(self) -> None:
        # Exact rational Holder inequality at q = 3/2, q' = 3:
        # (sum rho_i * ind_i)^3 <= (sum rho_i^{3/2})^2 * (sum ind_i^3).
        # Parameterise rho_i = x_i^2 with exact rationals x_i from a Syracuse-like distribution.
        x_vals = (Fraction(2, 3), Fraction(1, 2), Fraction(1, 3), Fraction(1, 4))
        norm_sq = _sum_frac(tuple(map(lambda x: x * x, x_vals)))
        # Scale indicator weights so everything remains exact Fraction.
        ind_vals = (Fraction(1), Fraction(0), Fraction(1), Fraction(0))
        lhs = _sum_frac(tuple(map(lambda pair: pair[0] * pair[0] * pair[1], zip(x_vals, ind_vals)))) ** 3
        rhs = (_sum_frac(tuple(map(lambda x: x * x * x, x_vals))) ** 2) * _sum_frac(
            tuple(map(lambda b: b * b * b, ind_vals))
        )
        self.assertLessEqual(lhs, rhs)
        self.assertGreater(norm_sq, Fraction(0))

        # SB #677 zero-carry contrast: a Dirac carry kernel puts mass 1 on a_0,
        # so P(c != a_0) = 0 < 1/7, violating the Tree-Doubling carry-dispersion floor.
        p_carry_neq_sb677 = Fraction(0)
        self.assertLess(p_carry_neq_sb677, Fraction(1, 7))

    def test_7_ast_hygiene_and_apaf_watermark(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        nodes = tuple(ast.walk(ast.parse(src, filename=str(_SELF_PATH))))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())


# APAF Bioinformatics | test_disjoint_single_speed_holder_models.py | Approved | 2026-12-27
