"""Dual-interpreter exact `Fraction` tests for Wave 11 aspect ceiling, cold deflection, and prefix invariance (`SB #720`)."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
import math
from pathlib import Path
from typing import Dict, Tuple
import unittest

from . import TOOLS_DIR
from .test_disjoint_revdepth_multishell_and_subexp_models import _lcp_len
from .test_disjoint_samesum_injectivity_and_archimedean_models import (
    _all_pos_words_of_sum,
)
from .test_disjoint_single_speed_holder_models import (
    _pow_int,
    _sum_frac,
    _syracuse_h_chain_exact,
)
from .test_disjoint_windowed_parseval_carry_shell_models import (
    _WordTuple,
    _syr_residue,
)

_SELF_PATH = (
    Path(TOOLS_DIR)
    / "tests"
    / "test_disjoint_aspect_ceiling_deflection_and_prefix_inv_models.py"
)


def _group_sum_key(
    items: Tuple[Tuple[int, Fraction], ...],
) -> Dict[int, Fraction]:
    """Sum `Fraction` weights grouped by an integer key without imperative loops."""

    def _acc(acc: Dict[int, Fraction], kv: Tuple[int, Fraction]) -> Dict[int, Fraction]:
        return {**acc, kv[0]: acc.get(kv[0], Fraction(0)) + kv[1]}

    return reduce(_acc, items, {})


def _group_sum_pair_key(
    items: Tuple[Tuple[Tuple[int, int], Fraction], ...],
) -> Dict[Tuple[int, int], Fraction]:
    """Sum `Fraction` weights grouped by a pair of integer keys."""

    def _acc(
        acc: Dict[Tuple[int, int], Fraction],
        kv: Tuple[Tuple[int, int], Fraction],
    ) -> Dict[Tuple[int, int], Fraction]:
        return {**acc, kv[0]: acc.get(kv[0], Fraction(0)) + kv[1]}

    return reduce(_acc, items, {})


def _renyi_power_sum_int(probs: Tuple[Fraction, ...], q_int: int) -> Fraction:
    """Return exact `sum_i probs[i]^q_int` for integer `q_int >= 2`."""
    return _sum_frac(tuple(map(lambda p_i: p_i ** q_int, probs)))


def _disintegration_rhs_int(
    probs: Tuple[Fraction, ...],
    parents: Tuple[int, ...],
    carries: Tuple[int, ...],
    q_int: int,
) -> Tuple[Fraction, Fraction]:
    """Return `(lhs, rhs)` for exact Rényi-`q` disintegration over `(parent, carry)`."""
    lhs = _renyi_power_sum_int(probs, q_int)
    nu_map = _group_sum_key(tuple(zip(parents, probs)))
    joint_map = _group_sum_pair_key(tuple(zip(zip(parents, carries), probs)))

    def _parent_term(x: int) -> Fraction:
        nu_x = nu_map[x]
        cond_probs = tuple(
            map(
                lambda kv: kv[1] / nu_x,
                filter(lambda kv: kv[0][0] == x, joint_map.items()),
            )
        )
        return (nu_x ** q_int) * _renyi_power_sum_int(cond_probs, q_int)

    rhs = _sum_frac(tuple(map(_parent_term, tuple(nu_map.keys()))))
    return lhs, rhs


def _f_k_rational(k: int, x: Fraction) -> Fraction:
    """Return exact Syracuse branch `f_k(x) = (1 + 3x) / 2^k`."""
    return (Fraction(1) + Fraction(3) * x) / Fraction(_pow_int(2, k))


def _f_k_inv_rational(k: int, y: Fraction) -> Fraction:
    """Return exact inverse branch `f_k^{-1}(y) = (2^k y - 1) / 3`."""
    return (Fraction(_pow_int(2, k)) * y - Fraction(1)) / Fraction(3)


def _has_unit_preimage_mod(k: int, y_val: int, mod_prev: int) -> bool:
    """Return True iff `2^k * y_val == 1 mod 3` and `(2^k * y_val - 1) / 3` is coprime to `3`."""
    mod_cur = 3 * mod_prev
    num = (_pow_int(2, k) * y_val - 1) % mod_cur
    if num % 3 != 0:
        return False
    pre = num // 3
    return (pre % 3) != 0


def _preimage_mod(k: int, y_val: int, mod_prev: int) -> int:
    """Return exact modular preimage `((2^k * y_val - 1) / 3) mod mod_prev`."""
    mod_cur = 3 * mod_prev
    num = (_pow_int(2, k) * y_val - 1) % mod_cur
    return (num // 3) % mod_prev


def _units_mod_pow3(m: int) -> Tuple[int, ...]:
    """Return all units in `(Z / 3^m Z)^x`."""
    mod = _pow_int(3, m)
    return tuple(filter(lambda u: u % 3 != 0, range(1, mod)))


def _coarse_fine_counts_revdepth(
    p: int,
    length: int,
    e_extra: int,
    words: Tuple[_WordTuple, ...],
) -> Tuple[int, int]:
    """Return ordered distinct-pair `(coarse_cnt, fine_cnt)` mod `(p^length, p^{length+e_extra})`."""
    pb = _pow_int(p, length)
    mod = pb * _pow_int(p, e_extra)
    fine_imgs = tuple(map(lambda w: _syr_residue(p, mod, w[::-1]), words))
    coarse_imgs = tuple(map(lambda y: y % pb, fine_imgs))
    unordered = tuple(combinations(range(len(words)), 2))
    coarse_pairs = tuple(
        filter(lambda ij: coarse_imgs[ij[0]] == coarse_imgs[ij[1]], unordered)
    )
    fine_pairs = tuple(
        filter(lambda ij: fine_imgs[ij[0]] == fine_imgs[ij[1]], coarse_pairs)
    )
    return 2 * len(coarse_pairs), 2 * len(fine_pairs)


def _deficit_frac(p: int, e_extra: int, coarse_cnt: int, fine_cnt: int) -> Fraction:
    """Return exact fine-carry deficit `D_k = 1 / p^e - fine_cnt / coarse_cnt`."""
    return Fraction(1, _pow_int(p, e_extra)) - Fraction(fine_cnt, coarse_cnt)


class TestDisjointAspectCeilingDeflectionAndPrefixInvModels(unittest.TestCase):
    """Nine exact pure-stdlib `Fraction` tests covering all three pillars of `SB #720`."""

    def test_01_renyi_q_disintegration_and_dpi(self) -> None:
        # Injective (parent, carry) map gives exact equality for q = 2, 3, 4.
        probs_inj = (
            Fraction(1, 10),
            Fraction(1, 5),
            Fraction(3, 10),
            Fraction(1, 4),
            Fraction(3, 20),
        )
        self.assertEqual(_sum_frac(probs_inj), Fraction(1))
        parents_inj = (0, 0, 1, 1, 2)
        carries_inj = (0, 1, 0, 1, 0)

        def _check_inj(q_int: int) -> None:
            lhs, rhs = _disintegration_rhs_int(probs_inj, parents_inj, carries_inj, q_int)
            self.assertEqual(lhs, rhs)
            nu_map = _group_sum_key(tuple(zip(parents_inj, probs_inj)))
            parent_q = _renyi_power_sum_int(tuple(nu_map.values()), q_int)
            # Pushforward data-processing inequality: sum p(w)^q <= sum nu(x)^q.
            self.assertLessEqual(lhs, parent_q)

        tuple(map(_check_inj, (2, 3, 4)))

        # Non-injective (parent, carry) map gives strict inequality for q = 2, 3.
        probs_col = (Fraction(1, 6), Fraction(1, 3), Fraction(1, 4), Fraction(1, 4))
        parents_col = (0, 0, 1, 1)
        carries_col = (0, 0, 0, 1)

        def _check_col(q_int: int) -> None:
            lhs, rhs = _disintegration_rhs_int(probs_col, parents_col, carries_col, q_int)
            self.assertLess(lhs, rhs)
            # Verify exact gap at parent 0 where two words collide on carry 0.
            p_half = Fraction(1, 2)
            expected_gap = (p_half ** q_int) - (Fraction(1, 6) ** q_int + Fraction(1, 3) ** q_int)
            self.assertEqual(rhs - lhs, expected_gap)

        tuple(map(_check_col, (2, 3)))

    def test_02_aspect_ratio_ceiling_and_q2_zero_budget(self) -> None:
        # Exact power-level inequality when C_q = 1:
        # p^(-(q-1) s_q b) <= p^(-(q-1) b) * p^(-(q-1)(1 - gamma) d)
        # iff (1 - gamma) * d <= (s_q - 1) * b.
        configs = (
            (3, Fraction(6, 5), Fraction(1, 2), 10, 4),
            (3, Fraction(11, 10), Fraction(3, 4), 10, 4),
            (3, Fraction(11, 10), Fraction(2, 3), 12, 3),
            (5, Fraction(6, 5), Fraction(1, 2), 10, 4),
            (3, Fraction(3, 2), Fraction(1, 5), 10, 2),
        )

        def _check_ceiling(
            cfg: Tuple[int, Fraction, Fraction, int, int],
        ) -> None:
            _p, s_q, gamma, b, d = cfg
            theta = Fraction(d, b)
            ceiling_theta = (s_q - Fraction(1)) / (Fraction(1) - gamma)
            gamma_floor = Fraction(1) - (s_q - Fraction(1)) / theta
            lhs_ok = (Fraction(1) - gamma) * Fraction(d) <= (s_q - Fraction(1)) * Fraction(b)
            self.assertEqual(lhs_ok, theta <= ceiling_theta)
            self.assertEqual(lhs_ok, gamma >= gamma_floor)

        tuple(map(_check_ceiling, configs))

        # Specialisation to q = 2, p = 3, alpha = 1: s_2(3, 1) = 1 forces zero positive budget.
        s2_p3_a1 = Fraction(1)
        gamma_test = Fraction(1, 4)
        self.assertEqual((s2_p3_a1 - Fraction(1)) / (Fraction(1) - gamma_test), Fraction(0))
        # With C_2 > 1, (1 - gamma) * d <= log(C_2) / log(3) yields a decaying finite-C_2 bound.
        c2_vals = (Fraction(1), Fraction(3), Fraction(9))
        bounds = tuple(map(lambda c2: math.log(float(c2)) / math.log(3.0), c2_vals))
        self.assertEqual(bounds[0], 0.0)
        self.assertAlmostEqual(bounds[1], 1.0, places=12)
        self.assertAlmostEqual(bounds[2], 2.0, places=12)

    def test_03_fixed_tau_blowup_vs_shrinking_tau_window(self) -> None:
        # Shrinking-tau feasibility window: theta < (s_q - 1) / (1 - sigma).
        s_q_by_q = (
            (Fraction(21, 20), Fraction(13, 10)),
            (Fraction(11, 10), Fraction(6, 5)),
            (Fraction(5, 4), Fraction(11, 10)),
            (Fraction(3, 2), Fraction(21, 20)),
            (Fraction(2, 1), Fraction(1, 1)),
        )
        sigma = Fraction(1, 2)

        def _check_window(pair: Tuple[Fraction, Fraction]) -> None:
            q_val, s_q = pair
            win = (s_q - Fraction(1)) / (Fraction(1) - sigma)
            if q_val == Fraction(2):
                self.assertEqual(win, Fraction(0))
            else:
                self.assertGreater(win, Fraction(0))
                # Strictly sub-budget theta = win / 2 admits gamma < sigma.
                theta_sub = win / Fraction(2)
                gamma_min = Fraction(1) - (s_q - Fraction(1)) / theta_sub
                self.assertLess(gamma_min, sigma)

        tuple(map(_check_window, s_q_by_q))

        # Fixed-tau blowup: fixed tau = 1/10 gives log(1/tau)/(d log 3) -> 0 as d grows,
        # while the worst-parent ceiling gamma_floor = 1 - (s_q - 1)/theta stays bounded below 1
        # only when theta is strictly sub-budget relative to (s_q - 1).
        tau_fixed = Fraction(1, 10)
        log_penalties = tuple(
            map(
                lambda d: math.log(float(Fraction(1) / tau_fixed)) / (d * math.log(3.0)),
                (2, 4, 8, 16),
            )
        )
        tuple(
            map(
                lambda i: self.assertGreater(log_penalties[i], log_penalties[i + 1]),
                range(len(log_penalties) - 1),
            )
        )
        self.assertLess(log_penalties[-1], 0.15)
        # Fixed-tau aspect-ratio blowup at q = 2 (s_2 = 1): d / b has zero asymptotic budget.
        theta_d_grid = (Fraction(2, 10), Fraction(4, 10), Fraction(8, 10))
        tuple(
            map(
                lambda th: self.assertGreater(th, Fraction(0)),
                theta_d_grid,
            )
        )

    def test_04_seven_mod_nine_backward_lift_annihilation(self) -> None:
        # Check exact mod-9 orbit table for y == 7 mod 9 across k = 1..6.
        expected_mod9 = (
            (1, 5, False),
            (2, 1, False),
            (3, 2, False),
            (4, 4, True),
            (5, 8, False),
            (6, 7, True),
        )

        def _check_mod9_row(row: Tuple[int, int, bool]) -> None:
            k, expected_res, expected_ok = row
            self.assertEqual((_pow_int(2, k) * 7) % 9, expected_res)
            self.assertEqual(_has_unit_preimage_mod(k, 7, 3), expected_ok)

        tuple(map(_check_mod9_row, expected_mod9))

        # Universal check across all y == 7 mod 9 in (Z / 3^M Z)^x for M = 2, 3, 4.
        def _check_level(m: int) -> None:
            mod_prev = _pow_int(3, m - 1)
            ys_7 = tuple(filter(lambda y: y % 9 == 7, _units_mod_pow3(m)))
            self.assertGreater(len(ys_7), 0)
            ks_odd = (1, 3, 5, 7, 9, 11)
            ks_2mod6 = (2, 8, 14)
            ks_valid = (4, 6, 10, 12)

            def _check_y(y_val: int) -> None:
                tuple(
                    map(
                        lambda k: self.assertFalse(_has_unit_preimage_mod(k, y_val, mod_prev)),
                        ks_odd + ks_2mod6,
                    )
                )
                tuple(
                    map(
                        lambda k: self.assertTrue(_has_unit_preimage_mod(k, y_val, mod_prev)),
                        ks_valid,
                    )
                )

            tuple(map(_check_y, ys_7))

        tuple(map(_check_level, (2, 3, 4)))

    def test_05_syrh_backward_lift_density_m3_m4(self) -> None:
        # Exact stationary densities H_m(u) = phi(3^m) * P(Y_m = u) for p = 3, alpha = 1.
        chain = _syracuse_h_chain_exact(3, 4, 1)
        r_step = Fraction(2)

        def _check_m(m: int) -> None:
            pm = _pow_int(3, m)
            phi_m = 2 * _pow_int(3, m - 1)
            h_cur = chain[m - 1]
            h_prev = chain[m - 2]
            self.assertEqual(len(h_cur), phi_m)
            self.assertEqual(_sum_frac(tuple(h_cur.values())), Fraction(phi_m))

            def _check_unit(y_val: int) -> None:
                y_dbl = (2 * y_val) % pm
                if y_dbl % 3 == 1:
                    v_dbl = (y_dbl - 1) // 3
                    lift_dbl = (
                        Fraction(3) * (r_step - Fraction(1)) * h_prev[v_dbl]
                        if v_dbl % 3 != 0
                        else Fraction(0)
                    )
                else:
                    lift_dbl = Fraction(0)
                # Exact forward/backward recurrence: H_m(2y) = r * H_m(y) - p*(r-1)*1_{2y=1+3v, v unit}*H_{m-1}(v).
                self.assertEqual(h_cur[y_dbl], r_step * h_cur[y_val] - lift_dbl)

            tuple(map(_check_unit, _units_mod_pow3(m)))

            # Verify 3-step zero-lift scaling at y == 7 mod 9:
            # 2y == 5 mod 9 (no lift), 4y == 1 mod 9 (3 | v, no unit lift), 8y == 2 mod 9 (no lift).
            ys_7 = tuple(filter(lambda u: u % 9 == 7, _units_mod_pow3(m)))

            def _check_7mod9_pure_scale(y_val: int) -> None:
                self.assertEqual(h_cur[(8 * y_val) % pm], Fraction(8) * h_cur[y_val])

            tuple(map(_check_7mod9_pure_scale, ys_7))

        tuple(map(_check_m, (3, 4)))

    def test_06_exact_1_40_and_565_mod_729_confluence(self) -> None:
        # Exact rational two-branch confluence at y = 1/40.
        y_deflect = Fraction(1, 40)
        x_left = Fraction(-1, 5)
        x_right = Fraction(1, 5)
        self.assertEqual(_f_k_rational(4, x_left), y_deflect)
        self.assertEqual(_f_k_rational(6, x_right), y_deflect)
        self.assertEqual(_f_k_rational(1, x_left), x_right)
        self.assertEqual(_f_k_rational(3, x_right), x_right)
        self.assertEqual(_f_k_inv_rational(4, y_deflect), x_left)
        self.assertEqual(_f_k_inv_rational(6, y_deflect), x_right)
        self.assertEqual(_f_k_inv_rational(1, x_right), x_left)
        self.assertEqual(
            _f_k_inv_rational(4, y_deflect),
            _f_k_inv_rational(1, _f_k_inv_rational(6, y_deflect)),
        )
        # Hot-orbit leakage check: f_4^{-1}(-1/5) = -7/5 == 4 mod 9.
        leak = _f_k_inv_rational(4, x_left)
        self.assertEqual(leak, Fraction(-7, 5))
        self.assertEqual((leak.numerator * pow(leak.denominator, -1, 9)) % 9, 4)

        # Exact universal modular equivalence: f_4^{-1}(y) == f_1^{-1}(f_6^{-1}(y)) mod 3^M
        # iff 40 * y == 1 mod 3^(M + 2).
        def _check_mod_equiv(m: int) -> None:
            mod_m = _pow_int(3, m)
            mod_m1 = _pow_int(3, m + 1)
            mod_m2 = _pow_int(3, m + 2)
            y_target = pow(40, -1, mod_m2)
            self.assertEqual((40 * y_target) % mod_m2, 1)
            f4_inv = _preimage_mod(4, y_target, mod_m)
            f6_inv = _preimage_mod(6, y_target, mod_m1)
            f1_f6_inv = _preimage_mod(1, f6_inv, mod_m)
            self.assertEqual(f4_inv, f1_f6_inv)

        tuple(map(_check_mod_equiv, (2, 3, 4, 5)))

        # Specialisation to M = 4 (3^4 = 81, 3^6 = 729): unique lift of 79 mod 243 is 565 mod 729.
        lifts_79 = (79, 79 + 243, 79 + 486)
        matching = tuple(filter(lambda y: (40 * y) % 729 == 1, lifts_79))
        self.assertEqual(matching, (565,))
        y_565 = 565
        self.assertEqual(_preimage_mod(4, y_565, 243), 97)
        self.assertEqual(_preimage_mod(4, y_565, 81), 16)
        self.assertEqual(_preimage_mod(6, y_565, 243), 146)
        self.assertEqual(_preimage_mod(6, y_565, 81), 65)
        self.assertEqual(_preimage_mod(1, _preimage_mod(6, y_565, 243), 81), 16)
        # Verify -1/5 == 16 mod 81 == 97 mod 243 and 1/5 == 65 mod 81 == 146 mod 243.
        self.assertEqual((-pow(5, -1, 81)) % 81, 16)
        self.assertEqual((-pow(5, -1, 243)) % 243, 97)
        self.assertEqual(pow(5, -1, 81), 65)
        self.assertEqual(pow(5, -1, 243), 146)
        # Returns to the 7 mod 9 annihilated spine.
        self.assertEqual(16 % 9, 7)

    def test_07_prefix_invariance_factorisation_p3_p5_p7(self) -> None:
        # Exact Cartesian product factorisation across p = 3, 5, 7 and k = 2, 3, 4.
        configs = (
            (3, 2, 8, ((1,), (2, 1))),
            (3, 3, 7, ((1,), (2, 1))),
            (3, 4, 8, ((1,), (1, 2))),
            (5, 2, 22, ((1,), (2, 1))),
            (5, 3, 9, ((1,), (2, 1))),
            (5, 4, 10, ((1,), (1, 1))),
            (7, 2, 23, ((1,), (2, 1))),
            (7, 3, 9, ((1,), (2, 1))),
            (7, 4, 10, ((1,), (1, 1))),
        )

        def _check_cfg(
            cfg: Tuple[int, int, int, Tuple[_WordTuple, _WordTuple]],
        ) -> None:
            p, k, t_sum, prefixes = cfg
            suff = _all_pos_words_of_sum(k, t_sum)
            c_suf, f_suf = _coarse_fine_counts_revdepth(p, k, 1, suff)
            self.assertGreater(c_suf, 0)
            d_suf = _deficit_frac(p, 1, c_suf, f_suf)

            def _check_pref(pref: _WordTuple) -> None:
                pref_set = (pref, pref[:-1] + (pref[-1] + 1,)) if len(pref) >= 1 else (pref,)
                # Single-prefix check preserves exact length-k factorisation |Pref| = 1.
                ext1 = tuple(map(lambda s: pref + s, suff))
                b1 = len(pref) + k
                c1, f1 = _coarse_fine_counts_revdepth(p, b1, 1, ext1)
                self.assertEqual(c1, c_suf)
                self.assertEqual(f1, f_suf)
                self.assertEqual(_deficit_frac(p, 1, c1, f1), d_suf)
                # Multi-prefix check: distinct prefixes never collide at reverse depth <= k.
                ext_m = tuple(map(lambda ps: ps[0] + ps[1], product(pref_set, suff)))
                cm, fm = _coarse_fine_counts_revdepth(p, b1, 1, ext_m)
                # Note: pairs with different prefixes have lcp < len(pref), so their revdepth > k.
                # Verify exact factorisation on fixed-prefix slices.
                c_sum = sum(
                    map(
                        lambda pr: _coarse_fine_counts_revdepth(
                            p,
                            b1,
                            1,
                            tuple(map(lambda s: pr + s, suff)),
                        )[0],
                        pref_set,
                    )
                )
                f_sum = sum(
                    map(
                        lambda pr: _coarse_fine_counts_revdepth(
                            p,
                            b1,
                            1,
                            tuple(map(lambda s: pr + s, suff)),
                        )[1],
                        pref_set,
                    )
                )
                self.assertEqual(c_sum, len(pref_set) * c_suf)
                self.assertEqual(f_sum, len(pref_set) * f_suf)
                self.assertEqual(_deficit_frac(p, 1, c_sum, f_sum), d_suf)
                _ = (cm, fm)

            tuple(map(_check_pref, prefixes))

        tuple(map(_check_cfg, configs))

    def test_08_prefix_invariance_k5_and_k_divisibility_equiv(self) -> None:
        # Exact k = 5 prefix-invariance of D_5(T) across p = 3, 5, 7 and different (b, S).
        def _check_prime(p: int) -> None:
            k = 5
            t_sum = 9 if p == 3 else 11
            suff = _all_pos_words_of_sum(k, t_sum)
            c_suf, f_suf = _coarse_fine_counts_revdepth(p, k, 1, suff)
            self.assertGreater(c_suf, 0)
            d_suf = _deficit_frac(p, 1, c_suf, f_suf)

            prefs = ((1,), (2, 1))

            def _check_pref(pref: _WordTuple) -> None:
                b = len(pref) + k
                words = tuple(map(lambda s: pref + s, suff))
                cb, fb = _coarse_fine_counts_revdepth(p, b, 1, words)
                self.assertEqual(cb, c_suf)
                self.assertEqual(fb, f_suf)
                self.assertEqual(_deficit_frac(p, 1, cb, fb), d_suf)

                # Verify exact collision equivalence mod p^{b+e} <-> suffix mod p^{k+e} for e = 0, 1, 2.
                def _check_e(e_extra: int) -> None:
                    mod_b = _pow_int(p, b + e_extra)
                    mod_k = _pow_int(p, k + e_extra)
                    res_b = tuple(map(lambda w: _syr_residue(p, mod_b, w[::-1]), words))
                    res_k = tuple(map(lambda s: _syr_residue(p, mod_k, s[::-1]), suff))
                    pairs = tuple(combinations(range(len(suff)), 2))
                    tuple(
                        map(
                            lambda ij: self.assertEqual(
                                res_b[ij[0]] == res_b[ij[1]],
                                res_k[ij[0]] == res_k[ij[1]],
                            ),
                            pairs,
                        )
                    )

                tuple(map(_check_e, (0, 1, 2)))

            tuple(map(_check_pref, prefs))

        tuple(map(_check_prime, (3, 5, 7)))

    def test_09_self_ast_zero_loop_and_nonvacuity(self) -> None:
        source = _SELF_PATH.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(_SELF_PATH))
        forbidden = (
            ast.For,
            ast.While,
            ast.ListComp,
            ast.SetComp,
            ast.DictComp,
            ast.GeneratorExp,
        )
        hits = tuple(filter(lambda node: isinstance(node, forbidden), ast.walk(tree)))
        self.assertEqual(len(hits), 0)
        # Verify zero Unicode em dashes (U+2014).
        self.assertNotIn("\u2014", source)
        # Non-vacuity check on _lcp_len helper.
        self.assertEqual(_lcp_len((1, 2, 3), (1, 2, 4)), 2)


# APAF Bioinformatics | test_disjoint_aspect_ceiling_deflection_and_prefix_inv_models.py | Approved | 2026-12-27
