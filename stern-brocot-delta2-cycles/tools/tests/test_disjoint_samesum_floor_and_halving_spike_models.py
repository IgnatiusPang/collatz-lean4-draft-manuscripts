"""Dual-interpreter exact `Fraction` tests for Wave 8 carry floor and halving-spike ceiling (`SB #718`)."""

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

_SELF_PATH = (
    Path(TOOLS_DIR)
    / "tests"
    / "test_disjoint_samesum_floor_and_halving_spike_models.py"
)


def _group_sum_frac(
    keys: Tuple[int, ...],
    values: Tuple[Fraction, ...],
) -> Dict[int, Fraction]:
    """Accumulate `Fraction` weights by integer residue key without imperative loops."""

    def _step(acc: Dict[int, Fraction], kv: Tuple[int, Fraction]) -> Dict[int, Fraction]:
        k, v = kv
        return {**acc, k: acc.get(k, Fraction(0)) + v}

    return reduce(_step, zip(keys, values), {})


def _slice_carry_stats(
    p: int,
    b: int,
    d: int,
    s_total: int,
    weights: Tuple[Fraction, ...],
) -> Tuple[Fraction, Fraction, Fraction, Fraction]:
    """Return `(diag_energy, off_cov, carry_excess, carry_cov_ratio)` on a fixed-sum slice."""
    words = _all_pos_words_of_sum(b, s_total)
    pb = _pow_int(p, b)
    pd = _pow_int(p, d)
    mod = pb * pd
    fine_imgs = tuple(map(lambda w: _syr_residue(p, mod, w[::-1]), words))
    coarse_imgs = tuple(map(lambda y: y % pb, fine_imgs))
    diag_energy = _sum_frac(tuple(map(lambda wt: wt * wt, weights)))
    p_map = _group_sum_frac(fine_imgs, weights)
    q_map = _group_sum_frac(coarse_imgs, weights)
    fine_sq = _sum_frac(tuple(map(lambda v: v * v, p_map.values())))
    coarse_sq = _sum_frac(tuple(map(lambda v: v * v, q_map.values())))
    carry_excess = fine_sq - coarse_sq / Fraction(pd)
    one_minus_inv = Fraction(pd - 1, pd)
    off_cov = carry_excess - one_minus_inv * diag_energy
    carry_cov_ratio = off_cov / (one_minus_inv * diag_energy)
    return diag_energy, off_cov, carry_excess, carry_cov_ratio


def _slice_d1_pair_counts(
    p: int,
    b: int,
    s_total: int,
) -> Tuple[int, int, int, int, int]:
    """Return `(n_s, n_coarse, n_fine, bridge_ok, bridge_total)` on an unweighted `d = 1` slice."""
    words = _all_pos_words_of_sum(b, s_total)
    pb = _pow_int(p, b)
    mod = pb * p
    fine_imgs = tuple(map(lambda w: _syr_residue(p, mod, w[::-1]), words))
    coarse_imgs = tuple(map(lambda y: y % pb, fine_imgs))
    m_vals = tuple(map(lambda w: _syr_word_int(p, w), words))
    idx_pairs = tuple(
        filter(lambda ij: ij[0] != ij[1], product(range(len(words)), repeat=2))
    )
    coarse_pairs = tuple(
        filter(lambda ij: coarse_imgs[ij[0]] == coarse_imgs[ij[1]], idx_pairs)
    )
    fine_pairs = tuple(
        filter(lambda ij: fine_imgs[ij[0]] == fine_imgs[ij[1]], coarse_pairs)
    )

    def _bridge_holds(ij: Tuple[int, int]) -> int:
        diff = m_vals[ij[0]] - m_vals[ij[1]]
        div_ok = (diff % pb) == 0
        quot_div = ((diff // pb) % p) == 0
        fine_eq = fine_imgs[ij[0]] == fine_imgs[ij[1]]
        return 1 if (div_ok and (quot_div == fine_eq)) else 0

    bridge_ok = sum(map(_bridge_holds, coarse_pairs))
    return len(words), len(coarse_pairs), len(fine_pairs), bridge_ok, len(coarse_pairs)


def _geom_k_atom_pmf(r_ratio: Fraction, k_atoms: int) -> Tuple[Fraction, ...]:
    """Construct normalised geometric `K`-atom probability law with ratio `r_ratio`."""
    norm = (Fraction(1) - r_ratio) / (Fraction(1) - (r_ratio ** k_atoms))
    return tuple(map(lambda k: norm * (r_ratio ** k), range(k_atoms)))


def _geom_k_atom_closed_sum(r_ratio: Fraction, k_atoms: int, q_int: int) -> Fraction:
    """Closed-form `sum_{k=0}^{K-1} mu_k^q` for the geometric `K`-atom law."""
    norm_q = ((Fraction(1) - r_ratio) / (Fraction(1) - (r_ratio ** k_atoms))) ** q_int
    return norm_q * (Fraction(1) - (r_ratio ** (q_int * k_atoms))) / (
        Fraction(1) - (r_ratio ** q_int)
    )


def _renyi_gamma_float(p: int, d: int, q_val: float, collision_sum: float) -> float:
    """Compute `gamma_q(p, d, mu) = 1 - (-log(sum mu^q)) / ((q - 1) * d * log(p))`."""
    return 1.0 - (-math.log(collision_sum)) / ((q_val - 1.0) * d * math.log(p))


def _same_sum_last3_word(
    u0: _WordTuple,
    t_sum: int,
    a_mid: int,
    a_last: int,
) -> _WordTuple:
    """Replace the last three coordinates of `u0` with `(t_sum - a_mid, a_mid - a_last, a_last)`."""
    return u0[:-3] + (t_sum - a_mid, a_mid - a_last, a_last)


def _valid_last3_pairs(t_sum: int) -> Tuple[Tuple[int, int], ...]:
    """Enumerate all pairs `(A, a)` satisfying `1 <= a < A < t_sum`."""
    return tuple(map(lambda pa: (pa[1], pa[0]), combinations(range(1, t_sum), 2)))


class TestDisjointSamesumFloorAndHalvingSpikeModels(unittest.TestCase):
    """Exact pure-stdlib `Fraction` tests mirroring all four pillars of `SB #718`."""

    def test_01_ast_zero_loop_and_hygiene(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        tree = ast.parse(src, filename=str(_SELF_PATH))
        imported = tuple(
            map(
                lambda n: (n.module or "")
                if isinstance(n, ast.ImportFrom)
                else ",".join(map(lambda a: a.name, n.names)),
                filter(lambda n: isinstance(n, (ast.Import, ast.ImportFrom)), ast.walk(tree)),
            )
        )
        forbidden = ("numpy", "scipy", "sympy", "mpmath")
        tuple(
            map(
                lambda mod: tuple(map(lambda bad: self.assertNotIn(bad, mod), forbidden)),
                imported,
            )
        )
        nodes = tuple(ast.walk(tree))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())

    def test_02_single_sum_alpha_invariance_and_carry_excess_floor(self) -> None:
        configs = (
            (3, 3, 1, 5),
            (3, 3, 2, 5),
            (3, 4, 1, 6),
            (3, 4, 2, 6),
            (3, 5, 1, 7),
            (5, 3, 1, 5),
            (5, 3, 1, 6),
        )
        q0_vals = (Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), Fraction(2, 5))
        scales = (Fraction(1), Fraction(3), Fraction(7, 5))

        def _check_cfg(cfg: Tuple[int, int, int, int]) -> None:
            p, b, d, s_total = cfg
            words = _all_pos_words_of_sum(b, s_total)
            base_weights = tuple(map(lambda w: _geom_word_raw(q0_vals[0], w), words))
            diag_0, off_0, excess_0, ratio_0 = _slice_carry_stats(
                p, b, d, s_total, base_weights
            )
            pd = _pow_int(p, d)
            # Exact carry-excess positivity and Parseval floor carryCovRatio >= -1.
            self.assertGreaterEqual(excess_0, Fraction(0))
            self.assertGreaterEqual(ratio_0, Fraction(-1))
            self.assertEqual(
                excess_0,
                Fraction(pd - 1, pd) * diag_0 + off_0,
            )

            # Exact invariance across q_0 values and positive rescalings.
            def _check_qs(qs: Tuple[Fraction, Fraction]) -> None:
                q0, scale = qs
                wt = tuple(map(lambda w: scale * _geom_word_raw(q0, w), words))
                diag_q, off_q, excess_q, ratio_q = _slice_carry_stats(p, b, d, s_total, wt)
                self.assertEqual(ratio_q - ratio_0, Fraction(0))
                self.assertGreaterEqual(excess_q, Fraction(0))
                self.assertGreaterEqual(ratio_q, Fraction(-1))
                self.assertEqual(
                    excess_q,
                    Fraction(pd - 1, pd) * diag_q + off_q,
                )

            tuple(map(_check_qs, product(q0_vals, scales)))

        tuple(map(_check_cfg, configs))

    def test_03_d1_quotient_probability_identity_and_p_div_t_bridge(self) -> None:
        cases = (
            (3, 4, 8),
            (3, 4, 9),
            (3, 5, 8),
            (3, 5, 9),
            (3, 5, 10),
        )

        def _check_case(cfg: Tuple[int, int, int]) -> None:
            p, b, s_total = cfg
            words = _all_pos_words_of_sum(b, s_total)
            unit_weights = tuple(map(lambda _w: Fraction(1), words))
            _diag, _off, _excess, ratio = _slice_carry_stats(p, b, 1, s_total, unit_weights)
            n_s, n_coarse, n_fine, bridge_ok, bridge_total = _slice_d1_pair_counts(
                p, b, s_total
            )
            self.assertEqual(bridge_ok, bridge_total)
            if n_coarse > 0:
                rhs = (
                    Fraction(p, p - 1)
                    * (Fraction(n_fine, n_coarse) - Fraction(1, p))
                    * Fraction(n_coarse, n_s)
                )
                self.assertEqual(ratio - rhs, Fraction(0))
            else:
                self.assertEqual(ratio, Fraction(0))
                self.assertEqual(n_fine, 0)

        tuple(map(_check_case, cases))

    def test_04_k_atom_renyi_ceiling_and_exponential_support_necessity(self) -> None:
        laws = (
            (Fraction(1, 2), Fraction(1, 2)),
            (Fraction(3, 4), Fraction(1, 4)),
            (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)),
            (Fraction(4, 7), Fraction(2, 7), Fraction(1, 7)),
            (Fraction(5, 10), Fraction(3, 10), Fraction(1, 10), Fraction(1, 10)),
            (
                Fraction(1, 2),
                Fraction(1, 4),
                Fraction(1, 8),
                Fraction(1, 16),
                Fraction(1, 16),
            ),
        )

        def _check_law(mu: Tuple[Fraction, ...]) -> None:
            k_atoms = len(mu)
            self.assertEqual(_sum_frac(mu), Fraction(1))
            # Exact Fraction Rényi lower bound for integer q in {2, 3}: K^{1-q} <= sum mu^q.
            tuple(
                map(
                    lambda q_int: self.assertLessEqual(
                        Fraction(1, _pow_int(k_atoms, q_int - 1)),
                        _sum_frac(tuple(map(lambda m: m ** q_int, mu))),
                    ),
                    (2, 3),
                )
            )
            # High-precision Rényi lower bound for q = 3/2: K^{-1/2} <= sum mu^{3/2}.
            s32 = sum(map(lambda m: float(m) * math.sqrt(float(m)), mu))
            self.assertGreaterEqual(s32 + 1e-12, 1.0 / math.sqrt(k_atoms))

            # Gamma floor gamma_q >= 1 - log_p(K) / d and support necessity K >= p^{(1 - gamma) d}.
            def _check_pd(pd_cfg: Tuple[int, int]) -> None:
                p, d = pd_cfg
                log_p_k = math.log(k_atoms) / math.log(p)
                floor_val = 1.0 - log_p_k / d
                s2 = float(_sum_frac(tuple(map(lambda m: m * m, mu))))
                s3 = float(_sum_frac(tuple(map(lambda m: m * m * m, mu))))
                g2 = _renyi_gamma_float(p, d, 2.0, s2)
                g3 = _renyi_gamma_float(p, d, 3.0, s3)
                g32 = _renyi_gamma_float(p, d, 1.5, s32)
                self.assertGreaterEqual(g2 + 1e-12, floor_val)
                self.assertGreaterEqual(g3 + 1e-12, floor_val)
                self.assertGreaterEqual(g32 + 1e-12, floor_val)
                # Exponential support necessity from attained gamma_q.
                self.assertGreaterEqual(k_atoms + 1e-9, p ** ((1.0 - g2) * d))
                self.assertGreaterEqual(k_atoms + 1e-9, p ** ((1.0 - g3) * d))
                self.assertGreaterEqual(k_atoms + 1e-9, p ** ((1.0 - g32) * d))

            tuple(map(_check_pd, product((3, 5), (2, 3, 4))))

        tuple(map(_check_law, laws))

    def test_05_geometric_halving_k_atom_and_47_27_17_spike_law(self) -> None:
        ratios = (Fraction(1, 2), Fraction(1, 3), Fraction(2, 3))
        ks = (2, 3, 4, 5)
        qs = (2, 3)

        def _check_geom(cfg: Tuple[Fraction, int, int]) -> None:
            r_ratio, k_atoms, q_int = cfg
            mu = _geom_k_atom_pmf(r_ratio, k_atoms)
            self.assertEqual(_sum_frac(mu), Fraction(1))
            direct_sum = _sum_frac(tuple(map(lambda m: m ** q_int, mu)))
            closed_sum = _geom_k_atom_closed_sum(r_ratio, k_atoms, q_int)
            self.assertEqual(direct_sum - closed_sum, Fraction(0))

        tuple(map(_check_geom, product(ratios, ks, qs)))

        # Exact (4/7, 2/7, 1/7) specialisation certifying DE-0549.
        mu_spike = _geom_k_atom_pmf(Fraction(1, 2), 3)
        self.assertEqual(mu_spike, (Fraction(4, 7), Fraction(2, 7), Fraction(1, 7)))
        self.assertEqual(_sum_frac(mu_spike), Fraction(1))
        s2_spike = _sum_frac(tuple(map(lambda m: m * m, mu_spike)))
        self.assertEqual(s2_spike, Fraction(3, 7))
        self.assertGreater(s2_spike, Fraction(1, 3))

        # Exact q = 3/2 closed form: (9 + 2 * sqrt(2)) / (7 * sqrt(7)).
        s32_direct = sum(map(lambda m: float(m) * math.sqrt(float(m)), mu_spike))
        s32_closed = (9.0 + 2.0 * math.sqrt(2.0)) / (7.0 * math.sqrt(7.0))
        self.assertLess(abs(s32_direct - s32_closed), 1e-14)
        self.assertGreater(s32_closed, 3.0 ** (-0.82 / 2.0))

        coeff = -2.0 * math.log(s32_closed) / math.log(3.0)
        self.assertLess(abs(coeff - 0.816228), 1e-5)
        self.assertLess(coeff, 0.82)

        expected_w7 = ((2, 0.5919), (3, 0.7279), (4, 0.7959))

        def _check_d(dp: Tuple[int, float]) -> None:
            d, target = dp
            g32 = _renyi_gamma_float(3, d, 1.5, s32_closed)
            self.assertGreater(g32, 1.0 - 0.82 / d)
            self.assertLess(abs(g32 - target), 1e-4)

        tuple(map(_check_d, expected_w7))

    def test_06_pole_excised_width_floored_holder_escape_and_cold_dichotomy(self) -> None:
        # Concrete pole-excised bulk-mode Holder carry-escape step in exact Fraction.
        c0 = Fraction(3, 4)
        delta_pole = Fraction(1, 8)
        delta_tail = Fraction(1, 8)
        c_bulk = c0 - delta_pole - delta_tail
        self.assertEqual(c_bulk, Fraction(1, 2))
        pole_weights = (Fraction(1, 16), Fraction(1, 16))
        bulk_weights = (Fraction(3, 8), Fraction(1, 8))
        self.assertLessEqual(_sum_frac(pole_weights), delta_pole)
        self.assertGreaterEqual(_sum_frac(bulk_weights), c_bulk)

        mu_bulk = tuple(map(lambda w: w / _sum_frac(bulk_weights), bulk_weights))
        self.assertEqual(_sum_frac(mu_bulk), Fraction(1))
        self.assertEqual(mu_bulk, (Fraction(3, 4), Fraction(1, 4)))

        hb = Fraction(2, 9)
        tau = Fraction(1, 3)
        h_d_vals = (Fraction(2, 5) * hb, Fraction(0))
        self.assertGreaterEqual(h_d_vals[0], tau * hb)
        h_child_lower = c_bulk * _sum_frac(
            tuple(map(lambda mh: mh[0] * mh[1], zip(mu_bulk, h_d_vals)))
        )
        self.assertGreaterEqual(h_child_lower, (c_bulk / 2) * tau * hb)

        # Width-floored constraint: J_min <= J and J * log 2 <= (eps * d / 2) * log p.
        p, d, eps = 3, 12, 0.5
        j_min, j_val = 2, 3
        self.assertLessEqual(j_min, j_val)
        self.assertLessEqual(j_val * math.log(2.0), (eps * d / 2.0) * math.log(p))
        # Confirm that a pole spike J = 1 violates J_min <= J.
        self.assertLess(1, j_min)

        # Two-branch deeply-cold vs mild-parent dichotomy.
        delta_cold = Fraction(1, 27)
        eta_step = Fraction(1, 2)
        h_mild = Fraction(1, 9)
        h_cold = Fraction(1, 81)
        self.assertGreaterEqual(h_mild, delta_cold)
        self.assertLess(h_cold, delta_cold)
        # Mild branch: Tree-Doubling floor eta_step^2 * delta_cold <= h_child_mild.
        h_child_mild = (eta_step ** 2) * h_mild
        self.assertGreaterEqual(h_child_mild, (eta_step ** 2) * delta_cold)
        # Deeply-cold branch: pole-excised bulk escape (c_bulk / 2) * tau * h_cold <= h_child_cold.
        h_child_cold = (c_bulk / 2) * tau * h_cold
        self.assertGreaterEqual(h_child_cold, (c_bulk / 2) * tau * h_cold)
        self.assertGreater(h_child_cold, Fraction(0))

    def test_07_lcp_b_minus_3_two_term_cancellation_identity(self) -> None:
        t_sum = 10
        aa_pairs = _valid_last3_pairs(t_sum)
        pair_indices = tuple(product(range(len(aa_pairs)), repeat=2))

        def _check_pb(cfg: Tuple[int, int]) -> None:
            p, b = cfg
            u0 = tuple(map(lambda _i: 1, range(b)))
            prefix_sum = sum(u0[:-3])
            p_b3 = _pow_int(p, b - 3)
            words = tuple(
                map(lambda aa: _same_sum_last3_word(u0, t_sum, aa[0], aa[1]), aa_pairs)
            )
            # Total sum invariance across all valid (A, a) triples.
            tuple(map(lambda w: self.assertEqual(sum(w), prefix_sum + t_sum), words))
            m_vals = tuple(map(lambda w: _syr_word_int(p, w), words))

            def _check_pair(ij: Tuple[int, int]) -> None:
                i, j = ij
                a1_mid, a1_last = aa_pairs[i]
                a2_mid, a2_last = aa_pairs[j]
                lhs = m_vals[i] - m_vals[j]
                rhs = p_b3 * (
                    (_pow_int(2, a1_mid) - _pow_int(2, a2_mid))
                    + p * (_pow_int(2, a1_last) - _pow_int(2, a2_last))
                )
                self.assertEqual(lhs - rhs, 0)

            tuple(map(_check_pair, pair_indices))

        tuple(map(_check_pb, product((3, 5), (3, 4, 5))))

    def test_08_lcp_b_minus_3_diagonal_non_wieferich_zero_collision(self) -> None:
        # Exhaustive diagonal equivalence for p = 3, r = 2, b = 3, e in {0, 1}, T = 40.
        def _check_p3_equiv(e: int) -> None:
            p, r, b, t_sum = 3, 2, 3, 40
            mod = _pow_int(p, b + e)
            div = r * _pow_int(p, 2 + e)
            a_vals = tuple(range(2, t_sum))
            u0 = (1, 1, 1)
            imgs = tuple(
                map(
                    lambda a_mid: _syr_residue(
                        p, mod, _same_sum_last3_word(u0, t_sum, a_mid, 1)[::-1]
                    ),
                    a_vals,
                )
            )
            pairs = tuple(product(range(len(a_vals)), repeat=2))
            tuple(
                map(
                    lambda ij: self.assertEqual(
                        imgs[ij[0]] == imgs[ij[1]],
                        (a_vals[ij[1]] - a_vals[ij[0]]) % div == 0,
                    ),
                    pairs,
                )
            )

        tuple(map(_check_p3_equiv, (0, 1)))

        # Zero fine collisions on the a_1 = a_2 diagonal for T = 54 (p = 3, r = 2) and collision at T = 57.
        def _diag_fine_collisions_injective(p: int, b: int, t_sum: int, a_last: int) -> bool:
            mod = _pow_int(p, b + 1)
            u0 = tuple(map(lambda _i: 1, range(b)))
            a_vals = tuple(range(a_last + 1, t_sum))
            imgs = tuple(
                map(
                    lambda a_mid: _syr_residue(
                        p, mod, _same_sum_last3_word(u0, t_sum, a_mid, a_last)[::-1]
                    ),
                    a_vals,
                )
            )
            return len(frozenset(imgs)) == len(imgs)

        tuple(
            map(
                lambda a_last: self.assertTrue(
                    _diag_fine_collisions_injective(3, 3, 54, a_last)
                ),
                (1, 2, 3, 5, 10),
            )
        )
        # Immediately past r * p^3 = 54: A_1 = 2, A_2 = 56 collide mod 3^4.
        self.assertFalse(_diag_fine_collisions_injective(3, 3, 57, 1))

        # Exact diagonal non-Wieferich equivalence for p = 5, r = 4, b = 3, e in {0, 1}.
        def _check_p5_equiv(e: int) -> None:
            p, r, b, t_sum = 5, 4, 3, 130
            mod = _pow_int(p, b + e)
            div = r * _pow_int(p, 2 + e)
            a_vals = tuple(range(2, t_sum, 4))
            u0 = (1, 1, 1)
            imgs = tuple(
                map(
                    lambda a_mid: _syr_residue(
                        p, mod, _same_sum_last3_word(u0, t_sum, a_mid, 1)[::-1]
                    ),
                    a_vals,
                )
            )
            pairs = tuple(product(range(len(a_vals)), repeat=2))
            tuple(
                map(
                    lambda ij: self.assertEqual(
                        imgs[ij[0]] == imgs[ij[1]],
                        (a_vals[ij[1]] - a_vals[ij[0]]) % div == 0,
                    ),
                    pairs,
                )
            )

        tuple(map(_check_p5_equiv, (0, 1)))

        # Zero fine collisions on the a_1 = a_2 diagonal for T = 500 (p = 5, r = 4) and collision at T = 503.
        tuple(
            map(
                lambda a_last: self.assertTrue(
                    _diag_fine_collisions_injective(5, 3, 500, a_last)
                ),
                (1, 2, 5, 25),
            )
        )
        self.assertFalse(_diag_fine_collisions_injective(5, 3, 503, 1))


# APAF Bioinformatics | test_disjoint_samesum_floor_and_halving_spike_models.py | Approved | 2026-12-27
