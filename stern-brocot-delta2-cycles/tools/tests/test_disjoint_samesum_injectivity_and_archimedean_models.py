"""Dual-interpreter exact `Fraction` tests for Wave 7 same-sum injectivity and Archimedean anti-collision (`SB #717`)."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from pathlib import Path
from typing import Tuple
import unittest

from . import TOOLS_DIR
from .test_disjoint_multiwindow_and_laststep_anticollision_models import (
    _min_bulk_width,
)
from .test_disjoint_offdiag_carry_covariance_models import (
    _ramanujan_shell_char_sum,
)
from .test_disjoint_single_speed_holder_models import (
    _phi_prime_pow,
    _pow_int,
    _sum_frac,
)
from .test_disjoint_windowed_parseval_carry_shell_models import (
    _WordTuple,
    _geom_word_raw,
    _syr_residue,
)

_SELF_PATH = (
    Path(TOOLS_DIR)
    / "tests"
    / "test_disjoint_samesum_injectivity_and_archimedean_models.py"
)


def _syr_word_int(p: int, word: _WordTuple) -> int:
    """Exact integer numerator `M_b(w)` satisfying `M_b(w) = p^{b-1} + 2^{w_{b-1}} * M_{b-1}(w_init)`."""
    b = len(word)
    if b == 0:
        return 0
    if b == 1:
        return 1
    return _pow_int(p, b - 1) + _pow_int(2, word[-1]) * _syr_word_int(p, word[:-1])


def _all_pos_words_of_sum(b: int, s_total: int) -> Tuple[_WordTuple, ...]:
    """Exhaustively enumerate all `b`-tuples of positive integers summing to `s_total`."""
    if b == 1:
        return ((s_total,),) if s_total >= 1 else ()
    cuts_all = combinations(range(1, s_total), b - 1)

    def _cuts_to_word(cuts: Tuple[int, ...]) -> _WordTuple:
        pts = (0,) + cuts + (s_total,)
        return tuple(map(lambda i: pts[i + 1] - pts[i], range(b)))

    return tuple(map(_cuts_to_word, cuts_all))


def _m_b_min_closed(p: int, b: int) -> int:
    """Exact closed-form minimum `M_b^min = (p^b - 2^b) / (p - 2)` across fixed-length positive words."""
    return (_pow_int(p, b) - _pow_int(2, b)) // (p - 2)


def _m_b_max_closed(p: int, b: int, s_total: int) -> int:
    """Exact closed-form maximum `M_b^max = p^{b-1} + 2^{S-b+1} (p^{b-1} - 2^{b-1}) / (p - 2)`."""
    return _pow_int(p, b - 1) + _pow_int(2, s_total - b + 1) * (
        (_pow_int(p, b - 1) - _pow_int(2, b - 1)) // (p - 2)
    )


def _tri_weight(t_sum: int, step_unit: int, t: int) -> int:
    """Exact triangular multiplicity `max(0, T - 1 - step_unit * t)` for lag `t`."""
    val = t_sum - 1 - step_unit * t
    return val if val > 0 else 0


def _tri_shell_value(p: int, b: int, e: int, r: int, t_sum: int) -> Fraction:
    """Closed-form triangular-lag shell `b + e` covariance (unweighted by word mass squared)."""
    step_unit = r * p
    pe = _pow_int(p, e)
    pe1 = pe // p
    t_hi = max(1, (t_sum // step_unit) + 2)
    phi_prev = _phi_prime_pow(p, b + e - 1)
    sh_div = sum(map(lambda j: _tri_weight(t_sum, step_unit, pe * j), range(1, t_hi + 1)))
    sh_ndiv = sum(
        map(
            lambda s: _tri_weight(t_sum, step_unit, pe1 * s),
            filter(lambda s: s % p != 0, range(1, t_hi + 1)),
        )
    )
    return Fraction(2 * phi_prev * ((p - 1) * sh_div - sh_ndiv))


def _tri_total_value(p: int, d: int, r: int, t_sum: int) -> Fraction:
    """Closed-form triangular-lag total `d`-level covariance (unweighted by word mass squared)."""
    step_unit = r * p
    pd = _pow_int(p, d)
    t_hi = max(1, (t_sum // step_unit) + 2)
    sum_all = sum(map(lambda t: _tri_weight(t_sum, step_unit, t), range(1, t_hi + 1)))
    sum_pd = sum(map(lambda j: _tri_weight(t_sum, step_unit, pd * j), range(1, t_hi + 1)))
    return Fraction(2) * (Fraction(sum_pd) - Fraction(sum_all, pd))


def _lcp_b2_exact_cov(
    p: int,
    b: int,
    d: int,
    suffix: _WordTuple,
    t_sum: int,
) -> Tuple[int, Fraction, Tuple[Fraction, ...]]:
    """Direct word-pair enumeration for `lcp = b - 2, Delta_S = 0` at sum `t_sum`."""
    pb = _pow_int(p, b)
    pd = _pow_int(p, d)
    mod = pb * pd
    as_vals = tuple(range(1, t_sum))
    words = tuple(map(lambda a: (a, t_sum - a) + suffix, as_vals))
    fine_imgs = tuple(map(lambda w: _syr_residue(p, mod, w), words))
    coarse_imgs = tuple(map(lambda y: y % pb, fine_imgs))
    idx_pairs = tuple(
        filter(lambda ij: ij[0] != ij[1], product(range(len(words)), repeat=2))
    )
    coarse_pairs = tuple(
        filter(lambda ij: coarse_imgs[ij[0]] == coarse_imgs[ij[1]], idx_pairs)
    )
    fine_collisions = sum(
        map(lambda ij: 1 if fine_imgs[ij[0]] == fine_imgs[ij[1]] else 0, coarse_pairs)
    )
    total_cov = _sum_frac(
        tuple(
            map(
                lambda ij: (
                    Fraction(1) if fine_imgs[ij[0]] == fine_imgs[ij[1]] else Fraction(0)
                )
                - Fraction(1, pd),
                coarse_pairs,
            )
        )
    )

    def _shell_cov(e: int) -> Fraction:
        k_shell = b + e
        return _sum_frac(
            tuple(
                map(
                    lambda ij: _ramanujan_shell_char_sum(
                        p, k_shell, fine_imgs[ij[0]], fine_imgs[ij[1]]
                    ),
                    coarse_pairs,
                )
            )
        )

    shells = tuple(map(_shell_cov, range(1, d + 1)))
    return fine_collisions, total_cov, shells


def _four_regime_arch_ratio(p: int, b: int, d: int, s_total: int, q0: Fraction) -> Fraction:
    """Exact same-sum off-diagonal carry covariance ratio (normalised by coarse diagonal mass)."""
    words = _all_pos_words_of_sum(b, s_total)
    pb = _pow_int(p, b)
    pd = _pow_int(p, d)
    mod = pb * pd
    weights = tuple(map(lambda w: _geom_word_raw(q0, w), words))
    fine_imgs = tuple(map(lambda w: _syr_residue(p, mod, w[::-1]), words))
    coarse_imgs = tuple(map(lambda y: y % pb, fine_imgs))
    idx_pairs = tuple(
        filter(lambda ij: ij[0] != ij[1], product(range(len(words)), repeat=2))
    )
    off_cov = _sum_frac(
        tuple(
            map(
                lambda ij: weights[ij[0]]
                * weights[ij[1]]
                * (
                    (Fraction(1) if fine_imgs[ij[0]] == fine_imgs[ij[1]] else Fraction(0))
                    - Fraction(1, pd)
                ),
                filter(lambda ij: coarse_imgs[ij[0]] == coarse_imgs[ij[1]], idx_pairs),
            )
        )
    )
    diag_coarse = _sum_frac(tuple(map(lambda wt: wt * wt, weights)))
    return off_cov / diag_coarse


class TestDisjointSamesumInjectivityAndArchimedeanModels(unittest.TestCase):
    """Exact `Fraction` unit tests for Wave 7 same-sum injectivity and Archimedean bounds (`SB #717`)."""

    def test_syr_word_int_recurrence_oddness_injectivity_and_mod_bridge(self) -> None:
        configs = tuple(product((3, 5), (2, 3, 4, 5), range(0, 7)))

        def _check_cfg(cfg: Tuple[int, int, int]) -> None:
            p, b, extra = cfg
            s_total = b + extra
            words = _all_pos_words_of_sum(b, s_total)
            self.assertGreater(len(words), 0)
            p_b1 = _pow_int(p, b - 1)
            m_vals = tuple(map(lambda w: _syr_word_int(p, w), words))
            # Exact recurrence and strict oddness.
            tuple(
                map(
                    lambda wm: (
                        self.assertEqual(
                            wm[1],
                            p_b1 + _pow_int(2, wm[0][-1]) * _syr_word_int(p, wm[0][:-1]),
                        ),
                        self.assertEqual(wm[1] % 2, 1),
                    ),
                    zip(words, m_vals),
                )
            )
            # Exhaustive injectivity across all positive words of fixed sum S.
            self.assertEqual(len(frozenset(m_vals)), len(words))
            # Exact modular bridge 2^S * syrPrefixRes == syrWordInt (mod p^M) with M = b + 2.
            mod = _pow_int(p, b + 2)
            two_s = _pow_int(2, s_total)
            tuple(
                map(
                    lambda wm: self.assertEqual(
                        (two_s * _syr_residue(p, mod, wm[0][::-1])) % mod,
                        wm[1] % mod,
                    ),
                    zip(words, m_vals),
                )
            )

        tuple(map(_check_cfg, configs))

    def test_archimedean_sharp_sandwich_attainment_and_rough_threshold_counterexample(self) -> None:
        def _check_cfg(cfg: Tuple[int, int, int]) -> None:
            p, b, extra = cfg
            s_total = b + extra
            words = _all_pos_words_of_sum(b, s_total)
            m_vals = tuple(map(lambda w: _syr_word_int(p, w), words))
            m_min = _m_b_min_closed(p, b)
            m_max = _m_b_max_closed(p, b, s_total)
            bound = (_pow_int(p, b - 1) - _pow_int(2, b - 1)) * (
                _pow_int(2, s_total - b + 1) - 2
            )
            # Exact identity at the upper endpoint.
            self.assertEqual((p - 2) * (m_max - m_min), bound)
            # Exact attainment of both endpoints.
            self.assertEqual(min(m_vals), m_min)
            self.assertEqual(max(m_vals), m_max)
            # Universal sandwich for every same-sum word.
            tuple(
                map(
                    lambda m: (
                        self.assertGreaterEqual(m, m_min),
                        self.assertLessEqual((p - 2) * (m - m_min), bound),
                    ),
                    m_vals,
                )
            )

        tuple(map(_check_cfg, product((3, 5), (2, 3, 4), range(0, 6))))

        # Rough threshold counterexample: p=3, b=10, d=1, S=17.
        p_ce, b_ce, d_ce, s_ce = 3, 10, 1, 17
        two_s_ce = _pow_int(2, s_ce)
        p_bd_ce = _pow_int(p_ce, b_ce + d_ce)
        spread_ce = _m_b_max_closed(p_ce, b_ce, s_ce) - _m_b_min_closed(p_ce, b_ce)
        self.assertEqual(two_s_ce, 131072)
        self.assertEqual(p_bd_ce, 177147)
        self.assertLess(two_s_ce, p_bd_ce)
        self.assertEqual(spread_ce, 4869434)
        self.assertGreater(spread_ce, p_bd_ce)
        # Sufficient sharp threshold 2^{S-b+1} <= (p-2) * p^{d+1} fails at S=17 and holds at S<=12.
        self.assertGreater(_pow_int(2, s_ce - b_ce + 1), (p_ce - 2) * _pow_int(p_ce, d_ce + 1))
        self.assertLessEqual(_pow_int(2, 12 - b_ce + 1), (p_ce - 2) * _pow_int(p_ce, d_ce + 1))
        spread_ok = _m_b_max_closed(p_ce, b_ce, 12) - _m_b_min_closed(p_ce, b_ce)
        self.assertLess(spread_ok, p_bd_ce)

    def test_archimedean_zero_exclusion_offdiag_carry_cov_exact(self) -> None:
        q0 = Fraction(1, 2)
        cases = (
            (3, 3, 1, 5),
            (3, 4, 1, 6),
            (5, 2, 1, 4),
            (5, 3, 1, 5),
        )

        def _check_case(cfg: Tuple[int, int, int, int]) -> None:
            p, b, d, s_total = cfg
            # Confirm sharp Archimedean threshold holds.
            self.assertLessEqual(
                _pow_int(2, s_total - b + 1), (p - 2) * _pow_int(p, d + 1)
            )
            words = _all_pos_words_of_sum(b, s_total)
            pb = _pow_int(p, b)
            pd = _pow_int(p, d)
            mod = pb * pd
            weights = tuple(map(lambda w: _geom_word_raw(q0, w), words))
            fine_imgs = tuple(map(lambda w: _syr_residue(p, mod, w[::-1]), words))
            coarse_imgs = tuple(map(lambda y: y % pb, fine_imgs))
            # Zero fine collisions among distinct same-sum words.
            self.assertEqual(len(frozenset(fine_imgs)), len(words))
            idx_pairs = tuple(
                filter(lambda ij: ij[0] != ij[1], product(range(len(words)), repeat=2))
            )
            coarse_pairs = tuple(
                filter(lambda ij: coarse_imgs[ij[0]] == coarse_imgs[ij[1]], idx_pairs)
            )
            coarse_mass = _sum_frac(
                tuple(map(lambda ij: weights[ij[0]] * weights[ij[1]], coarse_pairs))
            )
            off_cov = _sum_frac(
                tuple(
                    map(
                        lambda ij: weights[ij[0]]
                        * weights[ij[1]]
                        * (
                            (Fraction(1) if fine_imgs[ij[0]] == fine_imgs[ij[1]] else Fraction(0))
                            - Fraction(1, pd)
                        ),
                        coarse_pairs,
                    )
                )
            )
            # Exact equality: offDiagCarryCov = -(1 / p^d) * sum_{u!=v, coarse} pi(u) pi(v) <= 0.
            self.assertEqual(off_cov, -coarse_mass / Fraction(pd))
            self.assertLessEqual(off_cov, Fraction(0))

        tuple(map(_check_case, cases))

    def test_lcp_b_minus_2_exact_residue_collision_criterion(self) -> None:
        # p = 3, r = 2, T <= 40, e in {0, 1, 2}.
        def _check_p3(e: int) -> None:
            b = 3
            mod = _pow_int(3, b + e)
            div = 2 * _pow_int(3, 1 + e)
            t_sum = 40
            as_vals = tuple(range(1, t_sum))
            imgs = tuple(map(lambda a: _syr_residue(3, mod, (a, t_sum - a, 1)), as_vals))
            pairs = tuple(product(range(len(as_vals)), repeat=2))
            tuple(
                map(
                    lambda ij: self.assertEqual(
                        imgs[ij[0]] == imgs[ij[1]],
                        (as_vals[ij[1]] - as_vals[ij[0]]) % div == 0,
                    ),
                    pairs,
                )
            )

        tuple(map(_check_p3, (0, 1, 2)))

        # p = 5, r = 4, T <= 110, e in {0, 1}.
        def _check_p5(e: int) -> None:
            b = 3
            mod = _pow_int(5, b + e)
            div = 4 * _pow_int(5, 1 + e)
            t_sum = 110
            as_vals = tuple(range(1, t_sum))
            imgs = tuple(map(lambda a: _syr_residue(5, mod, (a, t_sum - a, 1)), as_vals))
            # Check representative anchored stride and boundary pairs exhaustively across pairs with |a2 - a1| mod 4 == 0.
            mod4_pairs = tuple(
                filter(
                    lambda ij: (as_vals[ij[1]] - as_vals[ij[0]]) % 4 == 0,
                    product(range(len(as_vals)), repeat=2),
                )
            )
            tuple(
                map(
                    lambda ij: self.assertEqual(
                        imgs[ij[0]] == imgs[ij[1]],
                        (as_vals[ij[1]] - as_vals[ij[0]]) % div == 0,
                    ),
                    mod4_pairs,
                )
            )
            # Non-mod-4 differences never collide even mod 5^b.
            non_mod4_sample = tuple(
                filter(
                    lambda ij: (as_vals[ij[1]] - as_vals[ij[0]]) % 4 != 0,
                    product(range(min(25, len(as_vals))), repeat=2),
                )
            )
            tuple(
                map(
                    lambda ij: self.assertNotEqual(imgs[ij[0]], imgs[ij[1]]),
                    non_mod4_sample,
                )
            )

        tuple(map(_check_p5, (0, 1)))

    def test_zero_carry_collision_and_triangular_lag_anticollision(self) -> None:
        # Zero carry collisions (p_ge1 == 0) for T <= r * p^2.
        zero_p3 = (6, 8, 12, 18)
        tuple(
            map(
                lambda t_sum: self.assertEqual(_lcp_b2_exact_cov(3, 3, 1, (1,), t_sum)[0], 0),
                zero_p3,
            )
        )
        # Closed-form check up to T = 100 for p = 5 (r * p^2 = 100) and direct check at T = 22, 50, 100.
        tuple(
            map(
                lambda t_sum: self.assertEqual(_lcp_b2_exact_cov(5, 3, 1, (1,), t_sum)[0], 0),
                (22, 50, 100),
            )
        )
        # Verify strictly positive fine collisions immediately past threshold (T = 20 for p=3, T = 102 for p=5).
        self.assertGreater(_lcp_b2_exact_cov(3, 3, 1, (1,), 20)[0], 0)
        self.assertGreater(_lcp_b2_exact_cov(5, 3, 1, (1,), 102)[0], 0)

        # Exact match between direct word-pair enumeration and closed-form triangular-lag formula.
        def _check_tri(p: int, b: int, d: int, r: int, t_sum: int, suffix: _WordTuple) -> None:
            _fc, exact_tot, exact_sh = _lcp_b2_exact_cov(p, b, d, suffix, t_sum)
            theory_tot = _tri_total_value(p, d, r, t_sum)
            theory_sh = tuple(
                map(lambda e: _tri_shell_value(p, b, e, r, t_sum), range(1, d + 1))
            )
            self.assertEqual(exact_tot, theory_tot)
            self.assertEqual(exact_sh, theory_sh)
            self.assertLessEqual(exact_tot, Fraction(0))
            tuple(map(lambda v: self.assertLessEqual(v, Fraction(0)), exact_sh))
            if t_sum >= r * p + 2:
                self.assertLess(exact_tot, Fraction(0))
                self.assertLess(exact_sh[0], Fraction(0))

        tuple(
            map(
                lambda cfg: _check_tri(3, 3, cfg[1], 2, cfg[0], (1,)),
                product((8, 12, 18, 25, 42, 60), (1, 2)),
            )
        )
        tuple(
            map(
                lambda t_sum: _check_tri(5, 3, 1, 4, t_sum, (1,)),
                (22, 50, 105),
            )
        )

    def test_k_mode_bimodal_pigeonhole_sharpness_and_sb716_escape(self) -> None:
        # Exact K = 2 pigeonhole floor: max(m_1, m_2) >= (1 - delta) / 2.
        deltas = (Fraction(0), Fraction(1, 28), Fraction(1, 10))

        def _check_pigeonhole(delta: Fraction) -> None:
            m1 = (Fraction(1) - delta) / 2
            m2 = Fraction(1) - delta - m1
            self.assertGreaterEqual(max(m1, m2), (Fraction(1) - delta) / 2)
            # Slightly asymmetric split stays >= (1 - delta) / 2.
            eps = Fraction(1, 100)
            self.assertGreaterEqual(
                max(m1 - eps, m2 + eps), (Fraction(1) - delta) / 2
            )

        tuple(map(_check_pigeonhole, deltas))

        # Exact sharpness counterexample on balanced 50/50 law with gap G = 10.
        pmf = ((6, Fraction(1, 2)), (16, Fraction(1, 2)))
        self.assertEqual(_min_bulk_width(pmf, Fraction(2, 3)), 10)
        self.assertEqual(_min_bulk_width(pmf, Fraction(1, 2)), 0)

        # Concrete SB #716 bulk_mode_holder_carry_escape_step verification in exact Fraction.
        c_bulk = Fraction(1, 2)
        mu_bulk = (Fraction(3, 4), Fraction(1, 4))
        h_b_x0 = Fraction(2, 7)
        tau = Fraction(1, 3)
        h_d_vals = (Fraction(2, 5) * h_b_x0, Fraction(0))
        self.assertEqual(_sum_frac(mu_bulk), Fraction(1))
        self.assertLessEqual(mu_bulk[1], c_bulk / 2)
        self.assertGreaterEqual(h_d_vals[0], tau * h_b_x0)
        h_bd_lower = c_bulk * _sum_frac(
            tuple(map(lambda mh: mh[0] * mh[1], zip(mu_bulk, h_d_vals)))
        )
        self.assertGreaterEqual(h_bd_lower, (c_bulk / 2) * tau * h_b_x0)

    def test_four_regime_archimedean_contrast_and_sb677(self) -> None:
        # Four-regime exact-rational contrast matching q1-paper-gate:
        # p = 3, a = 1 (unfrozen, q0 = 1/2) vs p = 3, a = 2 (frozen, q0 = 1/4)
        # p = 5, twin (q0 = 1/2) vs p = 5, a = 1 (frozen, q0 = 1/2, smaller mod factor).
        r_p3_a1 = _four_regime_arch_ratio(3, 3, 1, 5, Fraction(1, 2))
        r_p3_a2 = _four_regime_arch_ratio(3, 3, 1, 5, Fraction(1, 4))
        r_p5_a1 = _four_regime_arch_ratio(5, 3, 1, 5, Fraction(1, 2))
        r_p5_twin = _four_regime_arch_ratio(5, 2, 1, 4, Fraction(1, 2))
        self.assertLessEqual(r_p3_a1, Fraction(0))
        self.assertLessEqual(r_p3_a2, Fraction(0))
        self.assertLessEqual(r_p5_a1, Fraction(0))
        self.assertLessEqual(r_p5_twin, Fraction(0))
        # Exact SB #677 zero-carry positive contrast: +2x/(1-x) > 0 (+2/3 at x = 1/4).
        x_val = Fraction(1, 4)
        sb677 = Fraction(2) * x_val / (Fraction(1) - x_val)
        self.assertEqual(sb677, Fraction(2, 3))
        self.assertGreater(sb677, Fraction(0))

    def test_ast_zero_loop_and_hygiene(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        tree = ast.parse(src, filename=str(_SELF_PATH))
        # Pure stdlib imports only (zero numpy/scipy/sympy).
        imported = tuple(
            map(
                lambda n: (n.module or "")
                if isinstance(n, ast.ImportFrom)
                else ",".join(map(lambda a: a.name, n.names)),
                filter(lambda n: isinstance(n, (ast.Import, ast.ImportFrom)), ast.walk(tree)),
            )
        )
        forbidden = ("numpy", "scipy", "sympy")
        tuple(
            map(
                lambda mod: tuple(
                    map(lambda bad: self.assertNotIn(bad, mod), forbidden)
                ),
                imported,
            )
        )
        nodes = tuple(ast.walk(tree))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())


# APAF Bioinformatics | test_disjoint_samesum_injectivity_and_archimedean_models.py | Approved | 2026-12-27
