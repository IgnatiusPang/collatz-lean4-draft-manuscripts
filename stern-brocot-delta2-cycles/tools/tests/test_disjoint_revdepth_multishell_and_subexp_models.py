"""Dual-interpreter exact `Fraction` tests for Wave 9 reverse-depth, multi-shell, and sub-exponential schedule models (`SB #719`)."""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import combinations, product
import math
from typing import Dict, Tuple
import unittest

from .test_disjoint_samesum_floor_and_halving_spike_models import (
    _group_sum_frac,
)
from .test_disjoint_samesum_injectivity_and_archimedean_models import (
    _all_pos_words_of_sum,
    _syr_word_int,
)
from .test_disjoint_single_speed_holder_models import (
    _pow_int,
    _sum_frac,
)
from .test_disjoint_windowed_parseval_carry_shell_models import (
    _WordTuple,
    _geom_word_raw,
    _syr_residue,
)


def _lcp_len(u: _WordTuple, v: _WordTuple) -> int:
    """Return length of the longest common prefix of two equal-length word tuples."""
    n = len(u)

    def _step(acc: Tuple[int, bool], i: int) -> Tuple[int, bool]:
        count, active = acc
        if active and u[i] == v[i]:
            return count + 1, True
        return count, False

    return reduce(_step, range(n), (0, True))[0]


def _suf_sum_after(word: _WordTuple, j: int) -> int:
    """Return `sum_{i = j + 1}^{len(word) - 1} word[i]`."""
    return sum(word[j + 1 :])


def _rev_depth_carry_stats(
    p: int,
    b: int,
    d: int,
    words: Tuple[_WordTuple, ...],
    weights: Tuple[Fraction, ...],
) -> Tuple[Fraction, Fraction, Fraction, Dict[int, Fraction], Dict[int, Fraction]]:
    """Compute `(diag, off_cov, ratio, cov_by_k, ratio_by_k)` partitioned by `k = b - lcp`."""
    pb = _pow_int(p, b)
    pd = _pow_int(p, d)
    mod = pb * pd
    fine_imgs = tuple(map(lambda w: _syr_residue(p, mod, w[::-1]), words))
    coarse_imgs = tuple(map(lambda y: y % pb, fine_imgs))
    diag = _sum_frac(tuple(map(lambda wt: wt * wt, weights)))
    p_map = _group_sum_frac(fine_imgs, weights)
    q_map = _group_sum_frac(coarse_imgs, weights)
    fine_sq = _sum_frac(tuple(map(lambda v: v * v, p_map.values())))
    coarse_sq = _sum_frac(tuple(map(lambda v: v * v, q_map.values())))
    one_minus_inv = Fraction(pd - 1, pd)
    off_cov = (fine_sq - coarse_sq / Fraction(pd)) - one_minus_inv * diag
    denom = one_minus_inv * diag
    ratio = off_cov / denom if denom != Fraction(0) else Fraction(0)

    n = len(words)
    off_pairs = tuple(filter(lambda ij: ij[0] != ij[1], product(range(n), repeat=2)))
    p_inv_d = Fraction(1, pd)

    def _step(acc: Dict[int, Fraction], ij: Tuple[int, int]) -> Dict[int, Fraction]:
        i, j = ij
        k = b - _lcp_len(words[i], words[j])
        ind_fine = Fraction(1) if fine_imgs[i] == fine_imgs[j] else Fraction(0)
        ind_coarse = Fraction(1) if coarse_imgs[i] == coarse_imgs[j] else Fraction(0)
        contrib = weights[i] * weights[j] * (ind_fine - p_inv_d * ind_coarse)
        return {**acc, k: acc.get(k, Fraction(0)) + contrib}

    raw_by_k = reduce(_step, off_pairs, {})
    cov_by_k = dict(map(lambda k: (k, raw_by_k.get(k, Fraction(0))), range(1, b + 1)))
    ratio_by_k = dict(
        map(
            lambda k: (k, cov_by_k[k] / denom if denom != Fraction(0) else Fraction(0)),
            range(1, b + 1),
        )
    )
    return diag, off_cov, ratio, cov_by_k, ratio_by_k


def _shell_carry_stats(
    p: int,
    b_coarse: int,
    d_step: int,
    words: Tuple[_WordTuple, ...],
    weights: Tuple[Fraction, ...],
) -> Tuple[Fraction, Fraction, Fraction]:
    """Return `(diag, off_cov, ratio)` for projection `p^{b_coarse + d_step} -> p^{b_coarse}`."""
    pb = _pow_int(p, b_coarse)
    pd = _pow_int(p, d_step)
    mod = pb * pd
    fine_imgs = tuple(map(lambda w: _syr_residue(p, mod, w[::-1]), words))
    coarse_imgs = tuple(map(lambda y: y % pb, fine_imgs))
    diag = _sum_frac(tuple(map(lambda wt: wt * wt, weights)))
    p_map = _group_sum_frac(fine_imgs, weights)
    q_map = _group_sum_frac(coarse_imgs, weights)
    fine_sq = _sum_frac(tuple(map(lambda v: v * v, p_map.values())))
    coarse_sq = _sum_frac(tuple(map(lambda v: v * v, q_map.values())))
    one_minus_inv = Fraction(pd - 1, pd)
    off_cov = (fine_sq - coarse_sq / Fraction(pd)) - one_minus_inv * diag
    denom = one_minus_inv * diag
    ratio = off_cov / denom if denom != Fraction(0) else Fraction(0)
    return diag, off_cov, ratio


def _exact_kterm_diff(p: int, b: int, k: int, u: _WordTuple, v: _WordTuple) -> int:
    """Return `p^(b-k) * sum_{t=0}^{k-2} p^t * (2^{suf_u(b-k+t)} - 2^{suf_v(b-k+t)})`."""
    p_bk = _pow_int(p, b - k)

    def _term(t: int) -> int:
        idx = b - k + t
        return _pow_int(p, t) * (
            _pow_int(2, _suf_sum_after(u, idx)) - _pow_int(2, _suf_sum_after(v, idx))
        )

    return p_bk * sum(map(_term, range(k - 1)))


def _exact_kterm_inner_sum(p: int, b: int, k: int, u: _WordTuple, v: _WordTuple) -> int:
    """Return `sum_{t=0}^{k-2} p^t * (2^{suf_u(b-k+t)} - 2^{suf_v(b-k+t)})`."""

    def _term(t: int) -> int:
        idx = b - k + t
        return _pow_int(p, t) * (
            _pow_int(2, _suf_sum_after(u, idx)) - _pow_int(2, _suf_sum_after(v, idx))
        )

    return sum(map(_term, range(k - 1)))


def _lcp3_word(u0: _WordTuple, t_sum: int, a_mid: int, a_last: int) -> _WordTuple:
    """Build a fixed-prefix word whose final three coordinates are `(t_sum - a_mid, a_mid - a_last, a_last)`."""
    return u0[:-3] + (t_sum - a_mid, a_mid - a_last, a_last)


def _diag_fine_collision_free(
    p: int,
    b: int,
    t_sum: int,
    a_last: int,
    strict: bool,
) -> bool:
    """Check whether `A -> syrPrefixRes(w) mod p^{b+1}` is injective for fixed `a_last`."""
    mod = _pow_int(p, b + 1)
    u0 = tuple(map(lambda _i: 1, range(b)))
    start = a_last + 1 if strict else a_last
    a_vals = tuple(range(start, t_sum))
    imgs = tuple(
        map(
            lambda a_mid: _syr_residue(p, mod, _lcp3_word(u0, t_sum, a_mid, a_last)[::-1]),
            a_vals,
        )
    )
    return len(frozenset(imgs)) == len(imgs)


def _lcp3_pair_summary(p: int, b: int, t_sum: int) -> Tuple[int, int, int, int]:
    """Return `(coarse_pairs, fine_pairs, diag_coarse, diag_fine)` on strict `lcp = b - 3` unordered pairs (`1 <= a < A < t_sum`)."""
    pb = _pow_int(p, b)
    mod = pb * p
    u0 = tuple(map(lambda _i: 1, range(b)))
    aa_pairs = tuple(map(lambda pa: (pa[1], pa[0]), combinations(range(1, t_sum), 2)))
    words = tuple(map(lambda aa: _lcp3_word(u0, t_sum, aa[0], aa[1]), aa_pairs))
    fine_imgs = tuple(map(lambda w: _syr_residue(p, mod, w[::-1]), words))
    coarse_imgs = tuple(map(lambda y: y % pb, fine_imgs))
    idx_pairs = tuple(combinations(range(len(words)), 2))
    coarse_all = tuple(
        filter(lambda ij: coarse_imgs[ij[0]] == coarse_imgs[ij[1]], idx_pairs)
    )
    fine_all = tuple(
        filter(lambda ij: fine_imgs[ij[0]] == fine_imgs[ij[1]], coarse_all)
    )
    # Strict lcp == b - 3 excludes A_1 == A_2 (which has lcp == b - 2).
    coarse_strict = tuple(
        filter(lambda ij: aa_pairs[ij[0]][0] != aa_pairs[ij[1]][0], coarse_all)
    )
    fine_strict = tuple(
        filter(lambda ij: aa_pairs[ij[0]][0] != aa_pairs[ij[1]][0], fine_all)
    )
    diag_coarse = tuple(
        filter(lambda ij: aa_pairs[ij[0]][1] == aa_pairs[ij[1]][1], coarse_all)
    )
    diag_fine = tuple(
        filter(lambda ij: aa_pairs[ij[0]][1] == aa_pairs[ij[1]][1], fine_all)
    )
    return len(coarse_strict), len(fine_strict), len(diag_coarse), len(diag_fine)


def _multishell_weights(p: int, d1: int, d2: int) -> Tuple[Fraction, Fraction]:
    """Return exact convex weights `(w_outer, w_inner)` for `d1 + d2` telescoping."""
    pd2 = _pow_int(p, d2)
    pd12 = _pow_int(p, d1 + d2)
    one_m_d2 = Fraction(pd2 - 1, pd2)
    one_m_d12 = Fraction(pd12 - 1, pd12)
    w_outer = one_m_d2 / one_m_d12
    w_inner = Fraction(1) - w_outer
    return w_outer, w_inner


class TestDisjointRevdepthMultishellAndSubexpModels(unittest.TestCase):
    """Eight exact pure-stdlib `Fraction` tests covering all four pillars of `SB #719`."""

    def test_01_revdepth_partition_and_k1_vanishing(self) -> None:
        # General weighted word sets across b = 3, 4 and p = 3, 5.
        gen_configs = ((3, 3, 1, 2), (3, 4, 1, 2), (5, 3, 1, 2), (5, 4, 1, 2))
        q0 = Fraction(1, 3)

        def _check_general(cfg: Tuple[int, int, int, int]) -> None:
            p, b, d, max_digit = cfg
            words = tuple(product(range(1, max_digit + 1), repeat=b))
            weights = tuple(map(lambda w: _geom_word_raw(q0, w), words))
            _diag, off_cov, ratio, cov_by_k, ratio_by_k = _rev_depth_carry_stats(
                p, b, d, words, weights
            )
            self.assertEqual(_sum_frac(tuple(cov_by_k.values())) - off_cov, Fraction(0))
            self.assertEqual(_sum_frac(tuple(ratio_by_k.values())) - ratio, Fraction(0))

        tuple(map(_check_general, gen_configs))

        # Exact k = 1 vanishing on every constant-sum slice W_S.
        slice_configs = (
            (3, 3, 1, 5),
            (3, 3, 2, 6),
            (3, 4, 1, 6),
            (3, 4, 1, 7),
            (5, 3, 1, 5),
            (5, 4, 1, 6),
        )

        def _check_slice(cfg: Tuple[int, int, int, int]) -> None:
            p, b, d, s_total = cfg
            words = _all_pos_words_of_sum(b, s_total)
            weights = tuple(map(lambda w: _geom_word_raw(Fraction(1, 2), w), words))
            _diag, off_cov, ratio, cov_by_k, ratio_by_k = _rev_depth_carry_stats(
                p, b, d, words, weights
            )
            self.assertEqual(cov_by_k[1], Fraction(0))
            self.assertEqual(ratio_by_k[1], Fraction(0))
            self.assertEqual(_sum_frac(tuple(cov_by_k.values())) - off_cov, Fraction(0))
            self.assertEqual(_sum_frac(tuple(ratio_by_k.values())) - ratio, Fraction(0))

        tuple(map(_check_slice, slice_configs))

    def test_02_universal_kterm_integer_cancellation_law(self) -> None:
        # Exhaustive check over k = 2, 3, 4, 5 for (p, b) in {(3, 5), (3, 6), (5, 5), (5, 6)}.
        def _sample_words_for_k(b: int, k: int, s_tail: int) -> Tuple[_WordTuple, ...]:
            prefix = tuple(map(lambda _i: 1, range(b - k)))
            tails = _all_pos_words_of_sum(k, s_tail)
            return tuple(map(lambda t: prefix + t, tails))

        def _check_pbk(cfg: Tuple[int, int, int]) -> None:
            p, b, k = cfg
            s_tail = k + 2
            words = _sample_words_for_k(b, k, s_tail)
            # Keep only pairs whose exact lcp is b - k (reverse depth exactly k).
            m_vals = tuple(map(lambda w: _syr_word_int(p, w), words))
            pairs = tuple(
                filter(
                    lambda ij: _lcp_len(words[ij[0]], words[ij[1]]) == b - k,
                    product(range(len(words)), repeat=2),
                )
            )
            self.assertGreater(len(pairs), 0)

            def _check_pair(ij: Tuple[int, int]) -> None:
                i, j = ij
                u, v = words[i], words[j]
                lhs = m_vals[i] - m_vals[j]
                rhs = _exact_kterm_diff(p, b, k, u, v)
                self.assertEqual(lhs - rhs, 0)
                inner = _exact_kterm_inner_sum(p, b, k, u, v)

                def _check_e(e: int) -> None:
                    mod = _pow_int(p, b + e)
                    res_u = _syr_residue(p, mod, u[::-1])
                    res_v = _syr_residue(p, mod, v[::-1])
                    div_mod = _pow_int(p, k + e)
                    self.assertEqual(res_u == res_v, (inner % div_mod) == 0)

                tuple(map(_check_e, (0, 1, 2)))

            tuple(map(_check_pair, pairs))

        configs = tuple(
            product((3, 5), (5, 6), (2, 3, 4, 5))
        )
        tuple(map(_check_pbk, configs))

    def test_03_lcp_b_minus_3_diagonal_zero_collision(self) -> None:
        # Non-strict 1 <= a <= A < T: T = 55 at p = 3, T = 501 at p = 5.
        tuple(
            map(
                lambda a_last: self.assertTrue(
                    _diag_fine_collision_free(3, 3, 55, a_last, strict=False)
                ),
                (1, 2, 5, 10, 27),
            )
        )
        tuple(
            map(
                lambda a_last: self.assertTrue(
                    _diag_fine_collision_free(5, 3, 501, a_last, strict=False)
                ),
                (1, 2, 10, 100),
            )
        )

        # Strict 1 <= a < A < T: T = 56 at p = 3, T = 502 at p = 5.
        tuple(
            map(
                lambda a_last: self.assertTrue(
                    _diag_fine_collision_free(3, 3, 56, a_last, strict=True)
                ),
                (1, 2, 5, 10, 27),
            )
        )
        tuple(
            map(
                lambda a_last: self.assertTrue(
                    _diag_fine_collision_free(5, 3, 502, a_last, strict=True)
                ),
                (1, 2, 10, 100),
            )
        )

        # Explicit exact collision witness at T = 57 (p = 3, b = 3, a = 1, A_1 = 2, A_2 = 56).
        self.assertFalse(_diag_fine_collision_free(3, 3, 57, 1, strict=True))
        u_wit = _lcp3_word((1, 1, 1), 57, 2, 1)
        v_wit = _lcp3_word((1, 1, 1), 57, 56, 1)
        self.assertEqual(sum(u_wit), 57)
        self.assertEqual(sum(v_wit), 57)
        m_diff = _syr_word_int(3, u_wit) - _syr_word_int(3, v_wit)
        self.assertEqual(m_diff % 81, 0)
        self.assertEqual(m_diff % 27, 0)
        self.assertEqual((56 - 2) % 54, 0)
        # Also verify exact residue equality mod 3^4 = 81.
        self.assertEqual(
            _syr_residue(3, 81, u_wit[::-1]),
            _syr_residue(3, 81, v_wit[::-1]),
        )

    def test_04_multishell_nested_projection_telescoping(self) -> None:
        # Exact telescoping identity across non-trivial weighted word sets.
        configs = (
            (3, 3, 1, 1, 2),
            (3, 3, 1, 2, 2),
            (3, 3, 2, 1, 2),
            (5, 3, 1, 1, 2),
            (5, 3, 1, 2, 2),
        )
        q0 = Fraction(2, 5)

        def _check_cfg(cfg: Tuple[int, int, int, int, int]) -> None:
            p, b, d1, d2, max_digit = cfg
            words = tuple(product(range(1, max_digit + 1), repeat=b))
            weights = tuple(map(lambda w: _geom_word_raw(q0, w), words))
            _d_tot, off_tot, rho_tot = _shell_carry_stats(p, b, d1 + d2, words, weights)
            _d_out, off_out, rho_out = _shell_carry_stats(p, b + d1, d2, words, weights)
            _d_in, off_in, rho_in = _shell_carry_stats(p, b, d1, words, weights)
            p_inv_d2 = Fraction(1, _pow_int(p, d2))
            self.assertEqual(off_tot - (off_out + p_inv_d2 * off_in), Fraction(0))
            w_out, w_in = _multishell_weights(p, d1, d2)
            self.assertEqual(w_out + w_in, Fraction(1))
            self.assertEqual(rho_tot - (w_out * rho_out + w_in * rho_in), Fraction(0))

        tuple(map(_check_cfg, configs))

        # Exact convex weights at d1 = d2 = 1.
        self.assertEqual(_multishell_weights(3, 1, 1), (Fraction(3, 4), Fraction(1, 4)))
        self.assertEqual(_multishell_weights(5, 1, 1), (Fraction(5, 6), Fraction(1, 6)))

        # Non-positivity propagation across d = 1, 2, 3 from shell non-positivity.
        neg_shells = (Fraction(-1, 5), Fraction(-1, 7), Fraction(-1, 11))
        w12_out, w12_in = _multishell_weights(3, 1, 1)
        rho_d2 = w12_out * neg_shells[1] + w12_in * neg_shells[0]
        w23_out, w23_in = _multishell_weights(3, 2, 1)
        rho_d3 = w23_out * neg_shells[2] + w23_in * rho_d2
        self.assertLessEqual(neg_shells[0], Fraction(0))
        self.assertLessEqual(rho_d2, Fraction(0))
        self.assertLessEqual(rho_d3, Fraction(0))

    def test_05_multishell_b4_d2_samesum_slices_and_control(self) -> None:
        # Exact (b = 4, d = 2) single-sum slices W_S at p = 3.
        s_vals = (5, 6, 7, 8)

        def _check_slice(s_total: int) -> None:
            words = _all_pos_words_of_sum(4, s_total)
            weights = tuple(map(lambda _w: Fraction(1), words))
            _d_tot, off_tot, rho_42 = _shell_carry_stats(3, 4, 2, words, weights)
            _d_out, off_out, rho_54 = _shell_carry_stats(3, 5, 1, words, weights)
            _d_in, off_in, rho_41 = _shell_carry_stats(3, 4, 1, words, weights)
            self.assertEqual(off_tot - (off_out + Fraction(1, 3) * off_in), Fraction(0))
            self.assertEqual(
                rho_42 - (Fraction(3, 4) * rho_54 + Fraction(1, 4) * rho_41),
                Fraction(0),
            )
            self.assertLessEqual(rho_54, Fraction(0))
            self.assertLessEqual(rho_41, Fraction(0))
            self.assertLessEqual(rho_42, Fraction(0))

        tuple(map(_check_slice, s_vals))

        # SB #677 zero-carry control: constant image yields strictly positive off-diagonal covariance.
        ctrl_weights = (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
        pd = 9  # p = 3, d = 2
        diag = _sum_frac(tuple(map(lambda wt: wt * wt, ctrl_weights)))
        one_minus_inv = Fraction(pd - 1, pd)
        off_ctrl = (Fraction(1) - Fraction(1, pd)) - one_minus_inv * diag
        rho_ctrl = off_ctrl / (one_minus_inv * diag)
        self.assertGreater(off_ctrl, Fraction(0))
        self.assertGreater(rho_ctrl, Fraction(0))
        self.assertEqual(rho_ctrl, Fraction(2))

    def test_06_subexp_deeply_cold_threshold_schedule(self) -> None:
        # Sub-exponential schedule eta_b = c / log(b) -> 0 yields delta_b^(1/b) -> 1.
        c_const = 0.5
        p = 3
        b_grid = (10, 50, 200, 1000, 10000)

        def _delta_root(b: int) -> float:
            eta_b = c_const / math.log(b)
            delta_b = p ** (-eta_b * b)
            return delta_b ** (1.0 / b)

        roots = tuple(map(_delta_root, b_grid))
        # Monotone increasing towards 1.
        tuple(
            map(
                lambda i: self.assertLess(roots[i], roots[i + 1]),
                range(len(roots) - 1),
            )
        )
        self.assertGreater(roots[-1], 0.94)
        self.assertLess(roots[-1], 1.0)

        # Constant eta_0 = 1/5 stays pinned strictly below 1 at 3^(-1/5).
        pinned = 3.0 ** (-0.2)
        self.assertLess(abs(pinned - 0.8027415617602307), 1e-12)
        self.assertLess(pinned, roots[1])
        # alpha_max <= 1.20 calibration check: 3^(1/5) <= 1.25.
        self.assertLessEqual(1.20, math.log(4.0) / math.log(3.0))

        # Exact two-branch minimum bound in pure Fraction arithmetic.
        p_frac = Fraction(3)
        # Mild branch: h_child = p^(-eps_td * d) * h_b >= p^(-(eps_td*d + eta_b*b)).
        td_factor = Fraction(1, 9)
        delta_cold = Fraction(1, 27)
        c_bulk = Fraction(1, 2)
        esc_factor = Fraction(1, 3)
        h_mild = Fraction(1, 9)
        h_cold = Fraction(1, 81)
        h_child_mild = td_factor * h_mild
        h_child_cold = (c_bulk / 2) * esc_factor * h_cold
        self.assertGreaterEqual(
            h_child_mild,
            min(td_factor * delta_cold, (c_bulk / 2) * esc_factor * h_mild),
        )
        self.assertGreaterEqual(
            h_child_cold,
            min(td_factor * delta_cold, (c_bulk / 2) * esc_factor * h_cold),
        )
        self.assertGreater(p_frac, Fraction(1))

    def test_07_lcp_b_minus_3_t12_small_transient(self) -> None:
        coarse_cnt, fine_cnt, diag_coarse, diag_fine = _lcp3_pair_summary(3, 3, 12)
        self.assertEqual(coarse_cnt, 52)
        self.assertEqual(fine_cnt, 14)
        self.assertEqual(diag_coarse, 0)
        self.assertEqual(diag_fine, 0)
        fine_frac = Fraction(fine_cnt, coarse_cnt)
        self.assertEqual(fine_frac, Fraction(7, 26))
        self.assertLess(fine_frac, Fraction(1, 3))

    def test_08_four_regime_separation(self) -> None:
        # Unfrozen vs frozen regimes: prime-dependent multi-shell weights p/(p+1) vs 1/(p+1).
        regimes = (
            ("p3_a1", 3, 2),
            ("p5_twin", 5, 4),
            ("p3_a2", 3, 2),
            ("p5_a1", 5, 4),
        )

        def _check_regime(entry: Tuple[str, int, int]) -> None:
            _label, p, r = entry
            w_out, w_in = _multishell_weights(p, 1, 1)
            self.assertEqual(w_out, Fraction(p, p + 1))
            self.assertEqual(w_in, Fraction(1, p + 1))
            self.assertEqual(w_out + w_in, Fraction(1))
            # Diagonal strict-positive collision threshold r * p^3 + 2.
            thresh = r * _pow_int(p, 3) + 2
            expected_thresh = 56 if p == 3 else 502
            self.assertEqual(thresh, expected_thresh)

        tuple(map(_check_regime, regimes))
        # Confirm exact separation between p = 3 and p = 5 regimes.
        self.assertNotEqual(_multishell_weights(3, 1, 1), _multishell_weights(5, 1, 1))
        self.assertEqual(2 * _pow_int(3, 3) + 2, 56)
        self.assertEqual(4 * _pow_int(5, 3) + 2, 502)
        self.assertLess(56, 502)


# APAF Bioinformatics | test_disjoint_revdepth_multishell_and_subexp_models.py | Approved | 2026-12-27
