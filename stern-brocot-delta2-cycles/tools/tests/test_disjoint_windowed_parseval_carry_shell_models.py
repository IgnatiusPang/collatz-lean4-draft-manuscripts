"""Dual-interpreter exact `Fraction` tests for Wave 4 Parseval carry shells and `SB #714`."""

from __future__ import annotations

import ast
import cmath
from fractions import Fraction
from functools import reduce
from itertools import product
import math
from pathlib import Path
from typing import Dict, Tuple
import unittest

from . import TOOLS_DIR
from .test_disjoint_single_speed_holder_models import (
    _inv_pos,
    _phi_prime_pow,
    _pow2_cycle,
    _pow_int,
    _sum_frac,
    _syracuse_joint_dist,
)

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_windowed_parseval_carry_shell_models.py"
_WordTuple = Tuple[int, ...]


def _word_space(b: int, k_max: int) -> Tuple[_WordTuple, ...]:
    return tuple(product(range(1, k_max + 1), repeat=b))


def _geom_word_raw(q0: Fraction, word: _WordTuple) -> Fraction:
    b = len(word)
    return ((Fraction(1) - q0) ** b) * (q0 ** (sum(word) - b))


def _syr_residue(p: int, mod: int, word: _WordTuple) -> int:
    inv2 = pow(2, -1, mod)
    return reduce(lambda y, k: ((p * y + 1) * pow(inv2, k, mod)) % mod, word, 0)


def _group_sum(items: Tuple[Tuple[int, Fraction], ...]) -> Dict[int, Fraction]:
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


def _v_p(n: int, p: int) -> int:
    if n == 0:
        return 10**9
    if n % p != 0:
        return 0
    return 1 + _v_p(n // p, p)


def _dft_values(vals: Tuple[float, ...]) -> Tuple[complex, ...]:
    n = len(vals)
    two_pi_over_n = -2.0 * math.pi / n

    def _hat(xi: int) -> complex:
        return reduce(
            lambda acc, idx: acc + vals[idx] * cmath.exp(complex(0.0, two_pi_over_n * xi * idx)),
            range(n),
            0.0j,
        )

    return tuple(map(_hat, range(n)))


def _coarse_carry_split_exact(
    p: int,
    b: int,
    d: int,
    dist_y: Dict[int, Fraction],
) -> Tuple[Fraction, Fraction, Fraction, Fraction, Fraction]:
    """Return `(e_total, e_coarse, e_carry, weighted_var, csr_2)` for a probability map on mod `p^{b+d}`."""
    pb = _pow_int(p, b)
    pd = _pow_int(p, d)
    p_inv_d = Fraction(1, pd)
    sum_p_sq = _sum_frac(tuple(map(lambda v: v * v, dist_y.values())))
    nu_map = _group_sum(tuple(map(lambda kv: (kv[0] % pb, kv[1]), dist_y.items())))
    sum_nu_sq = _sum_frac(tuple(map(lambda v: v * v, nu_map.values())))
    e_coarse = p_inv_d * sum_nu_sq
    e_carry = sum_p_sq - e_coarse

    def _fibre_var(x0: int) -> Fraction:
        nu_x = nu_map[x0]
        c_probs = tuple(
            map(lambda kv: kv[1] / nu_x, filter(lambda kv: kv[0] % pb == x0, dist_y.items()))
        )
        return (nu_x * nu_x) * (_sum_frac(tuple(map(lambda m: m * m, c_probs))) - p_inv_d)

    weighted_var = _sum_frac(tuple(map(_fibre_var, sorted(nu_map.keys()))))
    csr_2 = e_carry / e_coarse
    return sum_p_sq, e_coarse, e_carry, weighted_var, csr_2


def _syracuse_unit_dist_exact(p: int, b: int, d: int, alpha_int: int) -> Dict[int, Fraction]:
    """Exact marginal distribution `P(y mod p^{b+d})` from the stationary Syracuse joint law."""
    pb = _pow_int(p, b)
    joint = _syracuse_joint_dist(p, b, d, alpha_int)
    by_y = _group_sum(tuple(map(lambda kv: (kv[0][0] + pb * kv[0][1], kv[1]), joint.items())))
    total = _sum_frac(tuple(by_y.values()))
    return dict(map(lambda kv: (kv[0], kv[1] / total), by_y.items()))


def _exact_moment_step(
    cyc: Tuple[int, ...],
    inv_c: Dict[int, int],
    p: int,
    mod: int,
    q0: Fraction,
    m0: Dict[int, Fraction],
    m1: Dict[int, Fraction],
    m2: Dict[int, Fraction],
) -> Tuple[Dict[int, Fraction], Dict[int, Fraction], Dict[int, Fraction]]:
    """One exact zero-truncation cyclic-orbit moment pushforward `(M_0, M_1, M_2)`."""
    length = len(cyc)
    q_l = q0 ** length
    one_minus_ql = Fraction(1) - q_l
    s0 = Fraction(1) / one_minus_ql
    s1 = q_l / (one_minus_ql * one_minus_ql)
    s2 = q_l * (Fraction(1) + q_l) / (one_minus_ql ** 3)
    one_minus_q = Fraction(1) - q0

    def _w_tuple(r: int) -> Tuple[Fraction, Fraction, Fraction]:
        fac = one_minus_q * (q0 ** (r - 1))
        w0 = fac * s0
        w1 = fac * (r * s0 + length * s1)
        w2 = fac * (r * r * s0 + 2 * r * length * s1 + length * length * s2)
        return w0, w1, w2

    w_lut = tuple(map(_w_tuple, range(1, length + 1)))

    def _update_u(
        acc: Tuple[Dict[int, Fraction], Dict[int, Fraction], Dict[int, Fraction]],
        u: int,
    ) -> Tuple[Dict[int, Fraction], Dict[int, Fraction], Dict[int, Fraction]]:
        mu0, mu1, mu2 = m0[u], m1[u], m2[u]
        j0 = inv_c[(p * u + 1) % mod]

        def _update_r(
            inner: Tuple[Dict[int, Fraction], Dict[int, Fraction], Dict[int, Fraction]],
            r: int,
        ) -> Tuple[Dict[int, Fraction], Dict[int, Fraction], Dict[int, Fraction]]:
            n0, n1, n2 = inner
            dst = cyc[(j0 - r) % length]
            w0, w1, w2 = w_lut[r - 1]
            n0[dst] = n0[dst] + mu0 * w0
            n1[dst] = n1[dst] + mu1 * w0 + mu0 * w1
            n2[dst] = n2[dst] + mu2 * w0 + 2 * mu1 * w1 + mu0 * w2
            return n0, n1, n2

        return reduce(_update_r, range(1, length + 1), acc)

    init = (
        dict(map(lambda v: (v, Fraction(0)), cyc)),
        dict(map(lambda v: (v, Fraction(0)), cyc)),
        dict(map(lambda v: (v, Fraction(0)), cyc)),
    )
    return reduce(_update_u, cyc, init)


class TestDisjointWindowedParsevalCarryShellModels(unittest.TestCase):
    """Exact `Fraction` unit tests for Wave 4 Parseval carry shells and `SB #714`."""

    def _check_additive_case(self, p: int, b: int, d: int) -> None:
        mod = _pow_int(p, b + d)
        pd = _pow_int(p, d)
        dist_y = _syracuse_unit_dist_exact(p, b, d, 1)
        self.assertEqual(_sum_frac(tuple(dist_y.values())), Fraction(1))

        sum_p_sq, e_coarse, e_carry, weighted_var, csr_2 = _coarse_carry_split_exact(
            p, b, d, dist_y
        )
        self.assertEqual(e_carry, weighted_var)
        self.assertGreaterEqual(e_carry, Fraction(0))
        nu_map = _group_sum(tuple(map(lambda kv: (kv[0] % _pow_int(p, b), kv[1]), dist_y.items())))
        sum_nu_sq = _sum_frac(tuple(map(lambda v: v * v, nu_map.values())))
        self.assertEqual(csr_2, Fraction(pd) * (sum_p_sq / sum_nu_sq) - Fraction(1))

        # Exact additive DFT check across conductor shells k = 0..b+d.
        vec = tuple(map(lambda y: float(dist_y.get(y, Fraction(0))), range(mod)))
        hats = _dft_values(vec)
        energies = tuple(map(lambda h: (h.real * h.real + h.imag * h.imag) / float(mod), hats))

        def _shell_k(xi: int) -> int:
            return 0 if xi == 0 else (b + d) - min(_v_p(xi, p), b + d)

        shell_sums = tuple(
            map(
                lambda k: reduce(
                    lambda s, xi: s + (energies[xi] if _shell_k(xi) == k else 0.0),
                    range(mod),
                    0.0,
                ),
                range(b + d + 1),
            )
        )
        coarse_dft = sum(shell_sums[: b + 1])
        carry_dft = sum(shell_sums[b + 1 :])
        self.assertLess(abs((coarse_dft + carry_dft) - float(sum_p_sq)), 1e-13)
        self.assertLess(abs(coarse_dft - float(e_coarse)), 1e-13)
        self.assertLess(abs(carry_dft - float(e_carry)), 1e-13)

    def test_additive_coarse_carry_pythagoras_and_weighted_var(self) -> None:
        self._check_additive_case(3, 1, 2)
        self._check_additive_case(3, 2, 2)

    def _check_multiplicative_case(self, p: int, b: int, d: int) -> None:
        mod = _pow_int(p, b + d)
        pd = _pow_int(p, d)
        phi_m = _phi_prime_pow(p, b + d)
        # g = 2 is a primitive root mod 3^k and mod 5^k for all k >= 1.
        cyc = _pow2_cycle(mod, phi_m)
        dist_y = _syracuse_unit_dist_exact(p, b, d, 1)
        self.assertEqual(set(dist_y.keys()).issubset(set(cyc)), True)

        sum_p_sq, e_coarse, e_carry, _wvar, csr_add = _coarse_carry_split_exact(p, b, d, dist_y)
        vec = tuple(map(lambda y: float(dist_y.get(y, Fraction(0))), cyc))
        hats = _dft_values(vec)
        energies = tuple(map(lambda h: (h.real * h.real + h.imag * h.imag) / float(phi_m), hats))

        coarse_mul = reduce(
            lambda s, r: s + (energies[r] if r % pd == 0 else 0.0),
            range(phi_m),
            0.0,
        )
        carry_mul = reduce(
            lambda s, r: s + (energies[r] if r % pd != 0 else 0.0),
            range(phi_m),
            0.0,
        )
        self.assertLess(abs((coarse_mul + carry_mul) - float(sum_p_sq)), 1e-13)
        self.assertLess(abs(coarse_mul - float(e_coarse)), 1e-13)
        self.assertLess(abs(carry_mul - float(e_carry)), 1e-13)
        csr_mul = carry_mul / coarse_mul
        self.assertLess(abs(csr_mul - float(csr_add)), 1e-13)

    def test_multiplicative_dirichlet_carry_shell_pythagoras(self) -> None:
        self._check_multiplicative_case(3, 1, 2)
        self._check_multiplicative_case(5, 1, 1)

    def test_word_pushforward_diag_offdiag_split(self) -> None:
        q0 = Fraction(1, 2)
        p, b, k_max = 3, 2, 3
        mod = _pow_int(p, b + 1)
        all_words = _word_space(b, k_max)
        win_words = tuple(filter(lambda w: sum(w) >= 4, all_words))
        raw_weights = tuple(map(lambda w: _geom_word_raw(q0, w), win_words))
        z_win = _sum_frac(raw_weights)
        norm_weights = tuple(map(lambda wt: wt / z_win, raw_weights))
        images = tuple(map(lambda w: _syr_residue(p, mod, w), win_words))

        push = _group_sum(tuple(zip(images, norm_weights)))
        self.assertEqual(_sum_frac(tuple(push.values())), Fraction(1))
        lhs = _sum_frac(tuple(map(lambda v: v * v, push.values())))
        diag = _sum_frac(tuple(map(lambda wt: wt * wt, norm_weights)))
        idx_pairs = tuple(product(range(len(win_words)), repeat=2))
        offdiag = _sum_frac(
            tuple(
                map(
                    lambda ij: norm_weights[ij[0]] * norm_weights[ij[1]],
                    filter(lambda ij: ij[0] != ij[1] and images[ij[0]] == images[ij[1]], idx_pairs),
                )
            )
        )
        self.assertEqual(lhs - (diag + offdiag), Fraction(0))
        self.assertGreaterEqual(offdiag, Fraction(0))
        # Exact raw scaling invariance.
        raw_push = _group_sum(tuple(zip(images, raw_weights)))
        raw_lhs = _sum_frac(tuple(map(lambda v: v * v, raw_push.values())))
        raw_diag = _sum_frac(tuple(map(lambda wt: wt * wt, raw_weights)))
        self.assertEqual(raw_lhs / (z_win * z_win), lhs)
        self.assertEqual(raw_diag / (z_win * z_win), diag)

    def test_general_windowed_q2_diag_bound_and_four_regime_shannon_cap(self) -> None:
        p, q0, b, k_max, j_win = 3, Fraction(1, 2), 2, 3, 1
        words = _word_space(b, k_max)
        # Window threshold: S_w >= b / (1 - q0) - J = 4 - 1 = 3.
        win_words = tuple(filter(lambda w: sum(w) >= 3, words))
        lhs_raw = _sum_frac(tuple(map(lambda w: _geom_word_raw(q0, w) ** 2, win_words)))
        # With s_1 = 1 (certified since 4 > 3) and exact q0^{-J} * p^{-s_1 * b}.
        rhs_bound = (q0 ** (-j_win)) * (Fraction(1, _pow_int(p, b)))
        self.assertLessEqual(lhs_raw, rhs_bound)
        # Stronger factor 4^{-b} (since ((1-q0)*q0)^2 / (1-q0^2) at fixed window matches 4^{-b}).
        self.assertLessEqual(lhs_raw, (q0 ** (-j_win)) * Fraction(1, _pow_int(4, b)))

        # Four SB #714 shannonCap regime inequalities:
        # (i) (3, 1): 4 > 3 => s_1 > 1.
        self.assertGreater(4, 3)
        # (ii) (5, 65/100): 5^20 < 2^47 and 8^8 > 3^3 * 5^8 => s_1(5, 0.65) > 1.
        self.assertLess(5**20, 2**47)
        self.assertGreater(8**8, (3**3) * (5**8))
        # (iii) (3, 2): 2^8 = 256 < 729 = 3^6 => s_1(3, 2) < 1.
        self.assertEqual(2**8, 256)
        self.assertEqual(3**6, 729)
        self.assertLess(2**8, 3**6)
        # (iv) (5, 1): 4 < 5 => s_1(5, 1) < 1.
        self.assertLess(4, 5)

    def _check_csr_to_renyi2_and_markov(
        self,
        nu_map: Dict[int, Fraction],
        carry_map: Dict[int, Tuple[Fraction, ...]],
        pd: int,
    ) -> None:
        p_inv_d = Fraction(1, pd)
        parents = tuple(sorted(nu_map.keys()))
        sum_nu_sq = _sum_frac(tuple(map(lambda x0: nu_map[x0] ** 2, parents)))
        e_coarse = p_inv_d * sum_nu_sq
        excess_by_x = dict(
            map(
                lambda x0: (x0, _sum_frac(tuple(map(lambda m: m * m, carry_map[x0]))) - p_inv_d),
                parents,
            )
        )
        e_carry = _sum_frac(tuple(map(lambda x0: (nu_map[x0] ** 2) * excess_by_x[x0], parents)))
        eps_c = e_carry / e_coarse
        weighted_renyi2 = _sum_frac(
            tuple(
                map(
                    lambda x0: (nu_map[x0] ** 2) * _sum_frac(tuple(map(lambda m: m * m, carry_map[x0]))),
                    parents,
                )
            )
        ) / sum_nu_sq
        self.assertEqual(weighted_renyi2, (Fraction(1) + eps_c) / pd)
        self.assertLessEqual(weighted_renyi2, (Fraction(1) + eps_c) / pd)

        # Tilted-nu^2 Markov good-parent mass floor >= 1 - eta.
        eta = Fraction(1, 3)
        theta = (eps_c / pd) / eta
        good_mass = _sum_frac(
            tuple(
                map(
                    lambda x0: (nu_map[x0] ** 2) / sum_nu_sq,
                    filter(lambda x0: excess_by_x[x0] <= theta, parents),
                )
            )
        )
        self.assertGreaterEqual(good_mass, Fraction(1) - eta)

    def test_carry_shell_ratio_to_renyi2_and_markov_good_parents(self) -> None:
        # Synthetic non-uniform fibres.
        syn_nu = {1: Fraction(1, 2), 2: Fraction(1, 3), 4: Fraction(1, 6)}
        syn_carry = {
            1: (Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)),
            2: (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)),
            4: (Fraction(3, 5), Fraction(1, 5), Fraction(1, 5)),
        }
        self._check_csr_to_renyi2_and_markov(syn_nu, syn_carry, 3)

        # Syracuse-derived fibres on Z/3^3 Z (b=1, d=2).
        dist_y = _syracuse_unit_dist_exact(3, 1, 2, 1)
        nu_syr = _group_sum(tuple(map(lambda kv: (kv[0] % 3, kv[1]), dist_y.items())))
        carry_syr = dict(
            map(
                lambda x0: (
                    x0,
                    tuple(
                        map(
                            lambda kv: kv[1] / nu_syr[x0],
                            filter(lambda kv: kv[0] % 3 == x0, dist_y.items()),
                        )
                    ),
                ),
                sorted(nu_syr.keys()),
            )
        )
        self._check_csr_to_renyi2_and_markov(nu_syr, carry_syr, 9)

    def test_sb677_zero_carry_max_excess_vs_uniform_zero_excess(self) -> None:
        def _check_pair(p: int, b: int, d: int) -> None:
            pd = _pow_int(p, d)
            pb = _pow_int(p, b)
            parents = tuple(filter(lambda x: x % p != 0, range(1, pb)))
            nu_weights = tuple(map(lambda x: Fraction(x), parents))
            z_nu = _sum_frac(nu_weights)
            nu_map = dict(map(lambda x: (x, Fraction(x) / z_nu), parents))

            # Deterministic SB #677 zero-carry: mass 1 on c = 0.
            det_dist = dict(map(lambda x: (x, nu_map[x]), parents))
            _s_d, ec_d, ex_d, wv_d, csr_d = _coarse_carry_split_exact(p, b, d, det_dist)
            self.assertEqual(ex_d, Fraction(pd - 1) * ec_d)
            self.assertEqual(wv_d, ex_d)
            self.assertEqual(csr_d, Fraction(pd - 1))

            # Uniform carry: mass 1/p^d on every c in 0..p^d - 1.
            unif_dist = dict(
                map(
                    lambda xc: (xc[0] + pb * xc[1], nu_map[xc[0]] / pd),
                    product(parents, range(pd)),
                )
            )
            _s_u, _ec_u, ex_u, wv_u, csr_u = _coarse_carry_split_exact(p, b, d, unif_dist)
            self.assertEqual(ex_u, Fraction(0))
            self.assertEqual(wv_u, Fraction(0))
            self.assertEqual(csr_u, Fraction(0))

        _check_pair(3, 1, 2)
        _check_pair(5, 1, 1)

    def test_exact_cyclic_orbit_moment_recurrence_and_ltv(self) -> None:
        def _check_q(q0: Fraction) -> None:
            p, b = 3, 2
            mod = _pow_int(p, b)
            length = _phi_prime_pow(p, b)
            cyc = _pow2_cycle(mod, length)
            inv_c = _inv_pos(cyc)
            m0_init = dict(map(lambda v: (v, Fraction(1) if v == 1 else Fraction(0)), cyc))
            m1_init = dict(map(lambda v: (v, Fraction(0)), cyc))
            m2_init = dict(map(lambda v: (v, Fraction(0)), cyc))

            m0, m1, m2 = reduce(
                lambda state, _step: _exact_moment_step(
                    cyc, inv_c, p, mod, q0, state[0], state[1], state[2]
                ),
                range(b),
                (m0_init, m1_init, m2_init),
            )
            sum_m0 = _sum_frac(tuple(m0.values()))
            sum_m1 = _sum_frac(tuple(m1.values()))
            sum_m2 = _sum_frac(tuple(m2.values()))
            exp_mean = Fraction(b) / (Fraction(1) - q0)
            exp_var = Fraction(b) * q0 / ((Fraction(1) - q0) ** 2)
            self.assertEqual(sum_m0, Fraction(1))
            self.assertEqual(sum_m1, exp_mean)
            self.assertEqual(sum_m2 - sum_m1 * sum_m1, exp_var)

            # Exact Law of Total Variance: E[Var(S_b|x)] + Var(E[S_b|x]) == Var(S_b).
            e_cond_var = _sum_frac(
                tuple(
                    map(
                        lambda v: m2[v] - (m1[v] * m1[v]) / m0[v],
                        filter(lambda v: m0[v] > 0, cyc),
                    )
                )
            )
            var_cond_mean = _sum_frac(
                tuple(
                    map(
                        lambda v: m0[v] * ((m1[v] / m0[v] - exp_mean) ** 2),
                        filter(lambda v: m0[v] > 0, cyc),
                    )
                )
            )
            self.assertEqual(e_cond_var + var_cond_mean, exp_var)

        _check_q(Fraction(1, 2))
        _check_q(Fraction(1, 4))

    def test_ast_hygiene_and_apaf_watermark(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        nodes = tuple(ast.walk(ast.parse(src, filename=str(_SELF_PATH))))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())


# APAF Bioinformatics | test_disjoint_windowed_parseval_carry_shell_models.py | Approved | 2026-12-27
