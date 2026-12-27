"""Dual-interpreter exact `Fraction`/`Decimal` parity tests for `SB #709`."""

from __future__ import annotations

import ast
from decimal import Decimal, getcontext
from fractions import Fraction
from functools import reduce
from itertools import product
from pathlib import Path
from typing import Tuple
import unittest

from . import TOOLS_DIR

getcontext().prec = 50

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_bridged_gibbs_models.py"
_DecVec = Tuple[Decimal, ...]
_TOL = Decimal("1e-42")


def _dec(fr: Fraction) -> Decimal:
    return Decimal(fr.numerator) / Decimal(fr.denominator)


def _fin_shannon(probs: _DecVec) -> Decimal:
    return -sum(map(lambda p: Decimal(0) if p == 0 else p * p.ln(), probs), Decimal(0))


def _fin_expect(probs: _DecVec, vals: _DecVec) -> Decimal:
    return sum(map(lambda pv: pv[0] * pv[1], zip(probs, vals)), Decimal(0))


def _fin_kl(q_probs: _DecVec, p_probs: _DecVec) -> Decimal:
    return sum(
        map(lambda qp: Decimal(0) if qp[0] == 0 else qp[0] * (qp[0] / qp[1]).ln(), zip(q_probs, p_probs)),
        Decimal(0),
    )


def _gibbs_weights(c_val: Decimal, beta: Decimal, actions: _DecVec) -> _DecVec:
    return tuple(map(lambda s: c_val * (-beta * s).exp(), actions))


def _gibbs_z(c_val: Decimal, beta: Decimal, actions: _DecVec) -> Decimal:
    return sum(_gibbs_weights(c_val, beta, actions), Decimal(0))


def _gibbs_post(c_val: Decimal, beta: Decimal, actions: _DecVec) -> _DecVec:
    ws = _gibbs_weights(c_val, beta, actions)
    z_val = sum(ws, Decimal(0))
    return tuple(map(lambda w: w / z_val, ws))


def _local_dim(p_base: int, depth: int, z_val: Decimal) -> Decimal:
    return Decimal(1) - z_val.ln() / (Decimal(depth) * Decimal(p_base).ln())


def _path_entropy_rate(p_base: int, depth: int, ent: Decimal) -> Decimal:
    return ent / (Decimal(depth) * Decimal(p_base).ln())


def _energy_cost_dim(p_base: int, depth: int, c_val: Decimal, beta: Decimal, e_s: Decimal) -> Decimal:
    return Decimal(1) - (c_val.ln() - beta * e_s) / (Decimal(depth) * Decimal(p_base).ln())


def _sb677_w_hi(p_base: int, c_fr: Fraction) -> Fraction:
    return (Fraction(p_base) - c_fr) / Fraction(p_base - 1)


def _sb677_prod_weight(p_base: int, c_fr: Fraction, word: Tuple[int, ...]) -> Fraction:
    w_hi = _sb677_w_hi(p_base, c_fr)
    return reduce(lambda acc, d: acc * (c_fr if d == 0 else w_hi), word, Fraction(1))


def _bellman_backup(p_row: _DecVec, shifts: Tuple[Tuple[int, ...], ...], pot: _DecVec, tau: int) -> Decimal:
    shifted = shifts[tau]
    return sum(map(lambda i: p_row[i] * pot[shifted[i]].exp(), range(len(p_row))), Decimal(0)).ln()


def _saddle_obj(
    p_row: _DecVec, shifts: Tuple[Tuple[int, ...], ...], pot: _DecVec, pi_vec: _DecVec, mu_vec: _DecVec
) -> Decimal:
    s_val = sum(p_row, Decimal(0))
    p_norm = tuple(map(lambda x: x / s_val, p_row))
    v_term = sum(
        map(
            lambda tau: mu_vec[tau]
            * sum(map(lambda w: pi_vec[w] * pot[shifts[tau][w]], range(len(p_row))), Decimal(0)),
            range(len(mu_vec)),
        ),
        Decimal(0),
    )
    return s_val.ln() - _fin_kl(pi_vec, p_norm) + v_term


class TestDisjointBridgedGibbsModels(unittest.TestCase):
    """Exact `Fraction`/`Decimal` parity tests for `SB #709`."""

    def test_sb709_finite_fibre_gibbs_variational_dim_split_and_mixture(self) -> None:
        c_val = Decimal(1) / Decimal(3)
        beta = Decimal("1.25")
        actions = (Decimal("0.4"), Decimal("1.1"), Decimal("2.3"), Decimal("0.9"))
        z_val = _gibbs_z(c_val, beta, actions)
        post = _gibbs_post(c_val, beta, actions)
        self.assertLess(abs(sum(post, Decimal(0)) - Decimal(1)), _TOL)

        # Exact Gibbs equality: log Z = H(p) + log C - beta * E_p[S].
        ent_p = _fin_shannon(post)
        exp_p = _fin_expect(post, actions)
        self.assertLess(abs(z_val.ln() - (ent_p + c_val.ln() - beta * exp_p)), _TOL)

        # Gibbs variational identity & strict inequality (equality iff q = p).
        def _check_q(q_vec: _DecVec, is_opt: bool) -> None:
            lhs = _fin_shannon(q_vec) + c_val.ln() - beta * _fin_expect(q_vec, actions)
            kl_qp = _fin_kl(q_vec, post)
            self.assertLess(abs(lhs - (z_val.ln() - kl_qp)), _TOL)
            if is_opt:
                self.assertLess(abs(kl_qp), _TOL)
                self.assertLess(abs(lhs - z_val.ln()), _TOL)
            else:
                self.assertGreater(kl_qp, Decimal("1e-6"))
                self.assertLess(lhs, z_val.ln())

        _check_q(post, True)
        _check_q((Decimal("0.25"), Decimal("0.25"), Decimal("0.25"), Decimal("0.25")), False)
        _check_q((Decimal("0.5"), Decimal("0.5"), Decimal(0), Decimal(0)), False)

        # Local dimension split: d_M = E_M - h_path (general & Syracuse specialisation).
        self.assertLess(
            abs(_local_dim(3, 4, z_val) - (_energy_cost_dim(3, 4, c_val, beta, exp_p) - _path_entropy_rate(3, 4, ent_p))),
            _TOL,
        )
        alpha, m_depth = Decimal(1), 5
        c_syr = (Decimal(2) ** alpha - Decimal(1)) ** m_depth
        b_syr = alpha * Decimal(2).ln()
        z_syr = _gibbs_z(c_syr, b_syr, actions)
        p_syr = _gibbs_post(c_syr, b_syr, actions)
        rhs_syr = (
            _fin_shannon(p_syr)
            + Decimal(m_depth) * (Decimal(2) ** alpha - Decimal(1)).ln()
            - b_syr * _fin_expect(p_syr, actions)
        )
        self.assertLess(abs(z_syr.ln() - rhs_syr), _TOL)
        self.assertLess(
            abs(
                _local_dim(5, m_depth, z_syr)
                - (
                    _energy_cost_dim(5, m_depth, c_syr, b_syr, _fin_expect(p_syr, actions))
                    - _path_entropy_rate(5, m_depth, _fin_shannon(p_syr))
                )
            ),
            _TOL,
        )

        # 1-step forward mixture entropy chain rule & expected action recursion.
        p_b = (Decimal("0.3"), Decimal("0.7"))
        p_c = ((Decimal("0.2"), Decimal("0.8")), (Decimal("0.5"), Decimal("0.1"), Decimal("0.4")))
        steps = (Decimal("1.5"), Decimal("0.7"))
        s_c = ((Decimal("0.2"), Decimal("0.9")), (Decimal("1.0"), Decimal("0.3"), Decimal("0.6")))
        mix_p = reduce(lambda acc, k: acc + tuple(map(lambda pw: p_b[k] * pw, p_c[k])), range(2), ())
        mix_s = reduce(lambda acc, k: acc + tuple(map(lambda sw: steps[k] + sw, s_c[k])), range(2), ())
        rhs_h = _fin_shannon(p_b) + sum(map(lambda k: p_b[k] * _fin_shannon(p_c[k]), range(2)), Decimal(0))
        rhs_e = sum(map(lambda k: p_b[k] * (steps[k] + _fin_expect(p_c[k], s_c[k])), range(2)), Decimal(0))
        self.assertLess(abs(_fin_shannon(mix_p) - rhs_h), _TOL)
        self.assertLess(abs(_fin_expect(mix_p, mix_s) - rhs_e), _TOL)

        # Exact geometric-tail Gibbs identity & truncated partial-sum parity.
        q_g, m_stride = Decimal(1) / Decimal(2), 2
        r_g = q_g ** m_stride
        g_mean = Decimal(m_stride) * r_g / (Decimal(1) - r_g)
        g_ent = -(Decimal(1) - r_g).ln() - r_g * r_g.ln() / (Decimal(1) - r_g)
        self.assertLess(abs((Decimal(1) / (Decimal(1) - r_g)).ln() - (g_ent + q_g.ln() * g_mean)), _TOL)
        p_sum = sum(map(lambda j: (Decimal(1) - r_g) * (r_g ** j), range(100)), Decimal(0))
        m_sum = sum(map(lambda j: (Decimal(1) - r_g) * (r_g ** j) * Decimal(j * m_stride), range(100)), Decimal(0))
        h_sum = sum(
            map(lambda j: -((Decimal(1) - r_g) * (r_g ** j)) * ((Decimal(1) - r_g) * (r_g ** j)).ln(), range(100)),
            Decimal(0),
        )
        self.assertLess(abs(p_sum - Decimal(1)), _TOL)
        self.assertLess(abs(m_sum - g_mean), _TOL)
        self.assertLess(abs(h_sum - g_ent), _TOL)

    def test_sb709_sb677_singleton_fibre_zero_entropy_p3_p5(self) -> None:
        c_fr = Fraction(1, 100)
        self.assertEqual(_sb677_w_hi(3, c_fr), Fraction(299, 200))
        self.assertEqual(_sb677_w_hi(5, c_fr), Fraction(499, 400))

        def _check_tree(spec: Tuple[int, int]) -> None:
            p_base, m_depth = spec
            words = tuple(product(range(p_base), repeat=m_depth))
            denom = Fraction(p_base ** m_depth)
            self.assertEqual(sum(map(lambda w: _sb677_prod_weight(p_base, c_fr, w) / denom, words), Fraction(0)), Fraction(1))

            def _check_singleton(w: Tuple[int, ...]) -> None:
                wt_dec = _dec(_sb677_prod_weight(p_base, c_fr, w))
                act = (-wt_dec.ln(),)
                post = _gibbs_post(Decimal(1), Decimal(1), act)
                self.assertEqual(post, (Decimal(1),))
                ent = _fin_shannon(post)
                self.assertEqual(ent, Decimal(0))
                self.assertEqual(_path_entropy_rate(p_base, m_depth, ent), Decimal(0))
                self.assertLess(
                    abs(_local_dim(p_base, m_depth, wt_dec) - _energy_cost_dim(p_base, m_depth, Decimal(1), Decimal(1), _fin_expect(post, act))),
                    _TOL,
                )

            tuple(map(_check_singleton, words))

        tuple(map(_check_tree, ((3, 4), (5, 3))))

    def test_sb709_top_digit_lift_symmetry_sion_dual_and_mod9_baseline(self) -> None:
        # (1) Odd-prime top-digit cyclic-shift symmetry on ZMod (p^k).
        def _check_prime_level(spec: Tuple[int, int]) -> None:
            p_base, k_lvl = spec
            mod_pk, stride = p_base ** k_lvl, p_base ** (k_lvl - 1)
            units = tuple(filter(lambda v: v % p_base != 0, range(1, mod_pk)))

            def _check_unit(v: int) -> None:
                v_inv = pow(v, -1, p_base)
                b_exp = next(filter(lambda b: (pow(2, b, p_base) * v) % p_base == 1, range(1, p_base)))
                self.assertEqual(tuple(sorted(map(lambda t: (t * v_inv) % p_base, range(p_base)))), tuple(range(p_base)))
                base_num = (1 << b_exp) * v - 1
                self.assertEqual(base_num % p_base, 0)
                base_child = base_num // p_base

                def _check_lift(t_val: int) -> None:
                    lift_num = (1 << b_exp) * (v + t_val * mod_pk) - 1
                    self.assertEqual(lift_num % p_base, 0)
                    lift_child = lift_num // p_base
                    self.assertEqual(lift_child % mod_pk, (base_child + t_val * v_inv * stride) % mod_pk)
                    self.assertEqual(lift_child % stride, base_child % stride)
                    self.assertEqual(lift_child % p_base, base_child % p_base)

                tuple(map(_check_lift, range(p_base)))

            tuple(map(_check_unit, units))

        tuple(map(_check_prime_level, ((3, 2), (3, 3), (5, 2), (5, 3))))

        # (2) Sion weak duality, exact Gibbs attainment, and log-sum-exp convexity.
        p_kernel = (
            (Decimal("0.4"), Decimal("0.5"), Decimal("0.242857142857142857142857142857142857142857")),
            (Decimal("0.6"), Decimal("0.5"), Decimal("0.471428571428571428571428571428571428571429")),
            (Decimal("0.1"), Decimal("0.1"), Decimal("0.085714285714285714285714285714285714285714")),
        )
        shifts = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
        pot = (Decimal("0.10"), Decimal("-0.05"), Decimal("-0.05"))
        mu_adv = (Decimal("0.2"), Decimal("0.5"), Decimal("0.3"))
        pi_test = (Decimal("0.3"), Decimal("0.4"), Decimal("0.3"))

        def _check_sion_state(v: int) -> None:
            p_row = p_kernel[v]
            f_vec = tuple(map(lambda w: sum(map(lambda tau: mu_adv[tau] * pot[shifts[tau][w]], range(3)), Decimal(0)), range(3)))
            lse_mu = sum(map(lambda w: p_row[w] * f_vec[w].exp(), range(3)), Decimal(0)).ln()
            s_val = sum(p_row, Decimal(0))
            p_norm = tuple(map(lambda x: x / s_val, p_row))
            pi_star = _gibbs_post(s_val, Decimal(1), tuple(map(lambda w: -(p_norm[w].ln() + f_vec[w]), range(3))))
            self.assertLess(abs(_saddle_obj(p_row, shifts, pot, pi_star, mu_adv) - lse_mu), _TOL)
            self.assertLessEqual(_saddle_obj(p_row, shifts, pot, pi_test, mu_adv), lse_mu + _TOL)
            g_ext = min(
                map(
                    lambda tau: _saddle_obj(
                        p_row, shifts, pot, pi_test, tuple(map(lambda s: Decimal(1) if s == tau else Decimal(0), range(3)))
                    ) - pot[v],
                    range(3),
                )
            )
            self.assertLessEqual(g_ext + pot[v], lse_mu + _TOL)
            rhs_conv = sum(map(lambda tau: mu_adv[tau] * _bellman_backup(p_row, shifts, pot, tau), range(3)), Decimal(0))
            self.assertLessEqual(lse_mu, rhs_conv + _TOL)

        tuple(map(_check_sion_state, range(3)))

        # (3) Finite-memory backward-policy all-M inductive lower bound (M = 2..6).
        g_bell = min(
            map(lambda vt: _bellman_backup(p_kernel[vt[0]], shifts, pot, vt[1]) - pot[vt[0]], product(range(3), range(3)))
        )
        h_init = (Decimal("0.8"), Decimal("1.1"), Decimal("0.9"))
        c0 = min(map(lambda w: h_init[w].ln() - pot[w], range(3)))

        def _check_step(h_prev: _DecVec, d_idx: int) -> _DecVec:
            tau = d_idx % 3
            h_cur = tuple(map(lambda u: sum(map(lambda w: p_kernel[u][w] * h_prev[shifts[tau][w]], range(3)), Decimal(0)), range(3)))
            tuple(map(lambda u: self.assertLessEqual(Decimal(d_idx) * g_bell + pot[u] + c0, h_cur[u].ln() + _TOL), range(3)))
            return h_cur

        reduce(_check_step, range(1, 6), h_init)

        # (4) Certified p = 3, alpha = 1 mod 9 rational baseline witness.
        row_sums = (Fraction(8, 7), Fraction(11, 7), Fraction(2, 7))
        self.assertTrue(all(map(lambda x: x > 0, row_sums)))
        self.assertEqual(sum(row_sums, Fraction(0)) / Fraction(3), Fraction(1))
        self.assertEqual(min(row_sums), Fraction(2, 7))
        prod_q = reduce(lambda a, b: a * b, row_sums, Fraction(1))
        self.assertEqual(prod_q, Fraction(176, 343))
        self.assertLess(Fraction(4, 5) ** 3, prod_q)
        self.assertGreater(_dec(prod_q) ** (Decimal(1) / Decimal(3)), Decimal("0.8"))

    def test_bridged_gibbs_ast_hygiene_and_apaf(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertLess(len(src.splitlines()), 360)
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        nodes = tuple(ast.walk(ast.parse(src, filename=str(_SELF_PATH))))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, ast.ClassDef) and n.name.endswith("Analyzer"), nodes)), ())


# APAF Bioinformatics | test_disjoint_bridged_gibbs_models.py | Approved | 2026-12-27
