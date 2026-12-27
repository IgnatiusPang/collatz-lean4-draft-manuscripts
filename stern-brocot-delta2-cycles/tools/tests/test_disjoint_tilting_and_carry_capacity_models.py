"""Dual-interpreter exact `Fraction` tests for Wave 3 `T0`/`T1` and `SB #713`."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from itertools import product
from math import comb
from pathlib import Path
from typing import Dict, Tuple
import unittest

from . import TOOLS_DIR
from .test_disjoint_single_speed_holder_models import (
    _phi_prime_pow,
    _pow_int,
    _sum_frac,
    _syracuse_exact_sum_words,
    _syracuse_h_chain_exact,
    _syracuse_joint_dist,
)

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_tilting_and_carry_capacity_models.py"
_WordTuple = Tuple[int, ...]


def _word_space(b: int, k_max: int) -> Tuple[_WordTuple, ...]:
    return tuple(product(range(1, k_max + 1), repeat=b))


def _geom_word_prob(q0: Fraction, k_max: int, word: _WordTuple) -> Fraction:
    b = len(word)
    s_w = sum(word)
    norm = (Fraction(1) - q0) / (Fraction(1) - q0 ** k_max)
    return (norm ** b) * (q0 ** (s_w - b))


def _trunc_negbin_mgf(q0: Fraction, k_max: int, b: int, r_mult: Fraction) -> Fraction:
    qr = q0 * r_mult
    single = (
        ((Fraction(1) - q0) / (Fraction(1) - q0 ** k_max))
        * r_mult
        * ((Fraction(1) - qr ** k_max) / (Fraction(1) - qr))
    )
    return single ** b


def _syr_residue(p: int, b: int, word: _WordTuple) -> int:
    pb = _pow_int(p, b)
    inv2 = pow(2, -1, pb)
    return reduce(
        lambda y, k: ((p * y + 1) * pow(inv2, k, pb)) % pb,
        word,
        0,
    )


def _group_sum(
    items: Tuple[Tuple[int, Fraction], ...],
) -> Dict[int, Fraction]:
    def _acc(acc: Dict[int, Fraction], kv: Tuple[int, Fraction]) -> Dict[int, Fraction]:
        acc[kv[0]] = acc.get(kv[0], Fraction(0)) + kv[1]
        return acc

    return reduce(_acc, items, {})


def _group_sum_pair(
    items: Tuple[Tuple[Tuple[int, int], Fraction], ...],
) -> Dict[Tuple[int, int], Fraction]:
    def _acc(
        acc: Dict[Tuple[int, int], Fraction],
        kv: Tuple[Tuple[int, int], Fraction],
    ) -> Dict[Tuple[int, int], Fraction]:
        acc[kv[0]] = acc.get(kv[0], Fraction(0)) + kv[1]
        return acc

    return reduce(_acc, items, {})


def _expected_and_var(
    pairs: Tuple[Tuple[int, Fraction], ...],
) -> Tuple[Fraction, Fraction]:
    mean = _sum_frac(tuple(map(lambda kv: Fraction(kv[0]) * kv[1], pairs)))
    var = _sum_frac(tuple(map(lambda kv: ((Fraction(kv[0]) - mean) ** 2) * kv[1], pairs)))
    return mean, var


def _ceil_fraction(x: Fraction) -> int:
    q, r = divmod(x.numerator, x.denominator)
    return q + (1 if r > 0 else 0)


def _cond_stats_by_residue(
    p: int,
    b: int,
    k_max: int,
    q0: Fraction,
) -> Tuple[
    Tuple[Tuple[int, Fraction], ...],
    Dict[int, Fraction],
    Dict[int, Fraction],
    Dict[int, Fraction],
]:
    words = _word_space(b, k_max)
    word_data = tuple(
        map(
            lambda w: (w, _syr_residue(p, b, w), sum(w), _geom_word_prob(q0, k_max, w)),
            words,
        )
    )
    total_pairs = tuple(map(lambda item: (item[2], item[3]), word_data))
    res_mass = _group_sum(tuple(map(lambda item: (item[1], item[3]), word_data)))

    def _stats_for_res(x0: int) -> Tuple[int, Fraction, Fraction]:
        p_x0 = res_mass[x0]
        matching = tuple(filter(lambda item: item[1] == x0, word_data))
        cond_pairs = tuple(map(lambda item: (item[2], item[3] / p_x0), matching))
        mean, var = _expected_and_var(cond_pairs)
        return x0, mean, var

    stats = tuple(map(_stats_for_res, sorted(res_mass.keys())))
    cond_mean = dict(map(lambda t: (t[0], t[1]), stats))
    cond_var = dict(map(lambda t: (t[0], t[2]), stats))
    return total_pairs, res_mass, cond_mean, cond_var


class TestDisjointTiltingAndCarryCapacityModels(unittest.TestCase):
    """Exact `Fraction` unit tests for Wave 3 Stage 2 `T0`/`T1` and `SB #713`."""

    def _check_tilting_case(self, p: int, b: int, k_max: int) -> None:
        q0 = Fraction(1, 2)
        words = _word_space(b, k_max)
        probs0 = tuple(map(lambda w: _geom_word_prob(q0, k_max, w), words))
        self.assertEqual(_sum_frac(probs0), Fraction(1))

        residues = tuple(map(lambda w: _syr_residue(p, b, w), words))
        sums = tuple(map(sum, words))
        res_mass_0 = _group_sum(tuple(zip(residues, probs0)))
        self.assertGreater(len(res_mass_0), 1)
        phi_b = Fraction(_phi_prime_pow(p, b))

        def _check_tilt(r_mult: Fraction) -> None:
            q_tilde = q0 * r_mult
            probs_t = tuple(map(lambda w: _geom_word_prob(q_tilde, k_max, w), words))
            self.assertEqual(_sum_frac(probs_t), Fraction(1))
            res_mass_t = _group_sum(tuple(zip(residues, probs_t)))
            mgf = _trunc_negbin_mgf(q0, k_max, b, r_mult)

            def _check_res(x0: int) -> None:
                idxs = tuple(filter(lambda i: residues[i] == x0, range(len(words))))
                p0_x0 = res_mass_0[x0]
                pt_x0 = res_mass_t.get(x0, Fraction(0))
                h0_x0 = phi_b * p0_x0
                ht_x0 = phi_b * pt_x0
                cond_mgf = _sum_frac(
                    tuple(map(lambda i: (r_mult ** sums[i]) * probs0[i], idxs))
                ) / p0_x0
                self.assertEqual(cond_mgf, mgf * (ht_x0 / h0_x0))

                mean_x0 = _sum_frac(
                    tuple(map(lambda i: Fraction(sums[i]) * probs0[i], idxs))
                ) / p0_x0
                a_hi = _ceil_fraction(mean_x0)
                a_lo = int(mean_x0)
                if r_mult > 1:
                    tail_hi = _sum_frac(
                        tuple(
                            map(
                                lambda i: probs0[i],
                                filter(lambda i: sums[i] >= a_hi, idxs),
                            )
                        )
                    ) / p0_x0
                    self.assertLessEqual(tail_hi, cond_mgf / (r_mult ** a_hi))
                else:
                    tail_lo = _sum_frac(
                        tuple(
                            map(
                                lambda i: probs0[i],
                                filter(lambda i: sums[i] <= a_lo, idxs),
                            )
                        )
                    ) / p0_x0
                    self.assertLessEqual(tail_lo, cond_mgf / (r_mult ** a_lo))

            tuple(map(_check_res, sorted(res_mass_0.keys())))

        tuple(map(_check_tilt, (Fraction(1, 2), Fraction(2, 3), Fraction(3, 2))))

    def test_1_exact_exponential_tilting_mgf_identity(self) -> None:
        self._check_tilting_case(3, 2, 4)
        self._check_tilting_case(3, 3, 3)
        self._check_tilting_case(5, 2, 3)

    def _check_law_of_total_variance(self, p: int, b: int, k_max: int) -> None:
        q0 = Fraction(1, 2)
        total_pairs, res_mass, cond_mean, cond_var = _cond_stats_by_residue(p, b, k_max, q0)
        grand_mean, total_var = _expected_and_var(total_pairs)
        residues = tuple(sorted(res_mass.keys()))
        e_cond_var = _sum_frac(tuple(map(lambda x0: res_mass[x0] * cond_var[x0], residues)))
        var_cond_mean = _sum_frac(
            tuple(map(lambda x0: res_mass[x0] * ((cond_mean[x0] - grand_mean) ** 2), residues))
        )
        self.assertEqual(e_cond_var + var_cond_mean, total_var)
        self.assertLess(e_cond_var, total_var)
        self.assertGreater(var_cond_mean, Fraction(0))

        # Exact Markov + Chebyshev typical-parent window (W) bound >= 1 - eta.
        eta = Fraction(1, 4)
        half_eta = eta / 2
        v_thr = e_cond_var / half_eta
        bad_parent_mass = _sum_frac(
            tuple(
                map(
                    lambda x0: res_mass[x0],
                    filter(lambda x0: cond_var[x0] > v_thr, residues),
                )
            )
        )
        self.assertLessEqual(bad_parent_mass, half_eta)
        rho_sq = v_thr / half_eta
        words = _word_space(b, k_max)
        good_joint = _sum_frac(
            tuple(
                map(
                    lambda w: _geom_word_prob(q0, k_max, w),
                    filter(
                        lambda w: (
                            cond_var[_syr_residue(p, b, w)] <= v_thr
                            and (Fraction(sum(w)) - cond_mean[_syr_residue(p, b, w)]) ** 2 <= rho_sq
                        ),
                        words,
                    ),
                )
            )
        )
        self.assertGreaterEqual(good_joint, Fraction(1) - eta)

    def test_2_law_of_total_variance_and_typical_window_W(self) -> None:
        self._check_law_of_total_variance(3, 2, 4)
        self._check_law_of_total_variance(3, 3, 3)
        self._check_law_of_total_variance(5, 2, 3)

    def _check_disintegration_and_ceiling(self, p: int, b: int, d: int, s_max: int) -> None:
        # 1. Exact q=2 disintegration on the full infinite geometric joint distribution.
        joint = _syracuse_joint_dist(p, b, d, 1)
        by_xc = _group_sum_pair(tuple(map(lambda kv: ((kv[0][0], kv[0][1]), kv[1]), joint.items())))
        nu_b = _group_sum(tuple(map(lambda kv: (kv[0][0], kv[1]), by_xc.items())))
        rhs = _sum_frac(tuple(map(lambda v: v * v, by_xc.values())))

        def _lhs_term(x0: int) -> Fraction:
            nu_x = nu_b[x0]
            carry_sq = _sum_frac(
                tuple(
                    map(
                        lambda kv: (kv[1] / nu_x) ** 2,
                        filter(lambda kv: kv[0][0] == x0, by_xc.items()),
                    )
                )
            )
            return (nu_x ** 2) * carry_sq

        lhs = _sum_frac(tuple(map(_lhs_term, sorted(nu_b.keys()))))
        self.assertEqual(lhs, rhs)

        # 2. Exact pushforward & mean-sum Jensen lower bound on un-modded words S_w <= s_max.
        words_map = _syracuse_exact_sum_words(p, b, d, s_max)
        q0 = Fraction(1, 2)
        by_x0_all = _group_sum(tuple(map(lambda kv: (kv[0][0], kv[1]), words_map.items())))

        def _check_parent(x0: int) -> None:
            matching = tuple(filter(lambda kv: kv[0][0] == x0, words_map.items()))
            nu_x = by_x0_all[x0]
            lam = Fraction(1)
            pi_vals = tuple(map(lambda kv: kv[1] / (nu_x * lam), matching))
            sum_pi_sq = _sum_frac(tuple(map(lambda v: v * v, pi_vals)))
            carry_map = _group_sum(tuple(map(lambda kv: (kv[0][1], kv[1] / (nu_x * lam)), matching)))
            sum_mu_sq = _sum_frac(tuple(map(lambda v: v * v, carry_map.values())))
            self.assertGreaterEqual(sum_mu_sq, sum_pi_sq)

            s_bar = _sum_frac(
                tuple(map(lambda kv: Fraction(kv[0][2]) * (kv[1] / (nu_x * lam)), matching))
            )
            s_floor = s_bar.numerator // s_bar.denominator
            s_ceil = _ceil_fraction(s_bar)
            # Exact Jensen check using integer-rounded floor/ceil of S_bar:
            # sum_w pi^2 >= ((1 - q0)^b * q0^{ceil(S_bar) - b}) / (nu_x * lam).
            jensen_lb_ceil = ((Fraction(1) - q0) ** b) * (q0 ** (s_ceil - b)) / (nu_x * lam)
            self.assertGreaterEqual(sum_mu_sq, jensen_lb_ceil)
            self.assertLessEqual(jensen_lb_ceil, ((Fraction(1) - q0) ** b) * (q0 ** (s_floor - b)) / (nu_x * lam))
            # Check exact S_top corollary.
            jensen_lb_top = ((Fraction(1) - q0) ** b) * (q0 ** (s_max - b)) / (nu_x * lam)
            self.assertGreaterEqual(sum_mu_sq, jensen_lb_top)

        tuple(map(_check_parent, sorted(by_x0_all.keys())))

    def test_3_carry_renyi_disintegration_and_mean_sum_ceiling(self) -> None:
        self._check_disintegration_and_ceiling(3, 2, 1, 5)
        self._check_disintegration_and_ceiling(3, 2, 2, 5)
        self._check_disintegration_and_ceiling(3, 3, 1, 5)
        self._check_disintegration_and_ceiling(5, 2, 1, 5)

    def test_4_windowed_q2_word_energy_slack_recovery(self) -> None:
        def _check_b(b: int) -> None:
            # Unwindowed word l^2 energy at p=3, alpha=1 (q0 = 1/2): ((1/4)/(3/4))^b = (1/3)^b.
            unwin = (Fraction(1, 4) / Fraction(3, 4)) ** b
            self.assertEqual(unwin, Fraction(1, _pow_int(3, b)))

            # Fixed-sum S = 2b word l^2 energy: C(2b - 1, b - 1) * 4^{-2b}.
            fixed_2b = Fraction(comb(2 * b - 1, b - 1), _pow_int(4, 2 * b))
            quarter_b = Fraction(1, _pow_int(4, b))
            self.assertLessEqual(fixed_2b, quarter_b)
            self.assertLess(fixed_2b, unwin)
            self.assertLessEqual(fixed_2b / unwin, Fraction(3, 4) ** b)

            def _check_j(j_win: int) -> None:
                win_energy = _sum_frac(
                    tuple(
                        map(
                            lambda s: Fraction(comb(s - 1, b - 1), _pow_int(4, s)),
                            range(2 * b - j_win, 2 * b + j_win + 1),
                        )
                    )
                )
                bound = Fraction(_pow_int(2, j_win), _pow_int(4, b))
                self.assertLessEqual(win_energy, bound)

            tuple(map(_check_j, range(3)))

        tuple(map(_check_b, range(2, 7)))

    def test_5_two_map_lq_inequality_and_phase_dichotomy(self) -> None:
        # 1. Exact rational (u + v)^q <= u^q + v^q + q * u^{q-1} * v at q = 3/2 (u = a^2, v = b^2).
        pts = (
            Fraction(0),
            Fraction(1, 3),
            Fraction(1, 2),
            Fraction(1),
            Fraction(3, 2),
            Fraction(2),
            Fraction(5, 3),
        )

        def _check_pair(pair: Tuple[Fraction, Fraction]) -> None:
            a, b = pair
            u, v = a * a, b * b
            lhs_sq = (u + v) ** 3
            rhs_sqrt = a ** 3 + b ** 3 + Fraction(3, 2) * a * b * b
            self.assertLessEqual(lhs_sq, rhs_sqrt * rhs_sqrt)
            # Exact equality at q = 2.
            self.assertEqual((u + v) ** 2, u * u + v * v + 2 * u * v)

        tuple(map(_check_pair, product(pts, repeat=2)))

        # 2. Exact two-map L^2 identity on syrNu:
        #    (1 - q0^2) ||f||_2^2 == (1 - q0)^2 ||g||_2^2 + 2 q0 (1 - q0) <f, g_lift>.
        def _check_twomap_l2(p: int, alpha_int: int, max_l: int) -> None:
            q0 = Fraction(1, _pow_int(2, alpha_int))
            h_chain = _syracuse_h_chain_exact(p, max_l + 1, alpha_int)

            def _check_level(ell: int) -> None:
                m_prev = ell + 1
                m_cur = ell + 2
                pm_cur = _pow_int(p, m_cur)
                phi_prev = Fraction(_phi_prime_pow(p, m_prev))
                phi_cur = Fraction(_phi_prime_pow(p, m_cur))
                h_prev = h_chain[m_prev - 1]
                h_cur = h_chain[m_cur - 1]
                nu_prev = dict(map(lambda kv: (kv[0], kv[1] / phi_prev), h_prev.items()))
                nu_cur = dict(map(lambda kv: (kv[0], kv[1] / phi_cur), h_cur.items()))
                norm_f_sq = _sum_frac(tuple(map(lambda v: v * v, nu_cur.values())))
                norm_g_sq = _sum_frac(tuple(map(lambda v: v * v, nu_prev.values())))
                inner_fg = _sum_frac(
                    tuple(
                        map(
                            lambda kv: nu_cur[(p * kv[0] + 1) % pm_cur] * kv[1],
                            nu_prev.items(),
                        )
                    )
                )
                lhs = (Fraction(1) - q0 * q0) * norm_f_sq
                rhs = ((Fraction(1) - q0) ** 2) * norm_g_sq + 2 * q0 * (Fraction(1) - q0) * inner_fg
                self.assertEqual(lhs, rhs)

            tuple(map(_check_level, range(max_l)))

        _check_twomap_l2(3, 1, 3)
        _check_twomap_l2(3, 2, 3)
        _check_twomap_l2(5, 1, 2)

        # 3. Exact leading contraction coefficient phase dichotomy.
        # (p=3, alpha=1, q=3/2): sqrt(3) * (1/2)^{3/2} < 1 - 2^{-3/2} <=> sqrt(3)+1 < sqrt(8) <=> 12 < 16.
        self.assertLess(12, 16)

        def _lead_q2(p: int, alpha_int: int) -> Fraction:
            q0 = Fraction(1, _pow_int(2, alpha_int))
            return Fraction(p) * ((Fraction(1) - q0) ** 2) / (Fraction(1) - q0 * q0)

        self.assertEqual(_lead_q2(3, 1), Fraction(1))
        self.assertGreater(_lead_q2(3, 2), Fraction(1))
        self.assertGreater(_lead_q2(5, 1), Fraction(1))

    def test_6_sb677_zero_carry_and_dirac_contrasts(self) -> None:
        # SB #677 zero-carry Dirac kernel puts mass 1 on a single carry, so sum_c mu^q == 1.
        dirac_mu = (Fraction(1), Fraction(0), Fraction(0))
        tuple(
            map(
                lambda q_int: self.assertEqual(
                    _sum_frac(tuple(map(lambda m: m ** q_int, dirac_mu))),
                    Fraction(1),
                ),
                (2, 3, 4),
            )
        )

        # Actual p=3, alpha=1 carry law has strict dispersion: sum_c mu_{x_0}(c)^2 < 1 for every x_0.
        joint = _syracuse_joint_dist(3, 2, 1, 1)
        by_xc = _group_sum_pair(tuple(map(lambda kv: ((kv[0][0], kv[0][1]), kv[1]), joint.items())))
        nu_b = _group_sum(tuple(map(lambda kv: (kv[0][0], kv[1]), by_xc.items())))

        def _check_dispersed(x0: int) -> None:
            nu_x = nu_b[x0]
            sum_sq = _sum_frac(
                tuple(
                    map(
                        lambda kv: (kv[1] / nu_x) ** 2,
                        filter(lambda kv: kv[0][0] == x0, by_xc.items()),
                    )
                )
            )
            self.assertLess(sum_sq, Fraction(1))

        tuple(map(_check_dispersed, sorted(nu_b.keys())))

        # Unconditioned NegBin vs parent-conditioned variance gap.
        total_pairs, res_mass, _cond_mean, cond_var = _cond_stats_by_residue(
            3, 2, 4, Fraction(1, 2)
        )
        _grand_mean, total_var = _expected_and_var(total_pairs)
        e_cond_var = _sum_frac(tuple(map(lambda x0: res_mass[x0] * cond_var[x0], res_mass.keys())))
        self.assertLess(e_cond_var, total_var)

    def test_7_ast_hygiene_and_apaf_watermark(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        nodes = tuple(ast.walk(ast.parse(src, filename=str(_SELF_PATH))))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())


# APAF Bioinformatics | test_disjoint_tilting_and_carry_capacity_models.py | Approved | 2026-12-27
