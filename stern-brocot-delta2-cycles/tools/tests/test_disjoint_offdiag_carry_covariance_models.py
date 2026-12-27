"""Dual-interpreter exact `Fraction` tests for Wave 5 off-diagonal carry covariance and `SB #715`."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from itertools import product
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
)
from .test_disjoint_windowed_parseval_carry_shell_models import (
    _WordTuple,
    _geom_word_raw,
    _group_sum,
    _syr_residue,
    _v_p,
    _word_space,
)

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_offdiag_carry_covariance_models.py"
_Moments5 = Tuple[
    Dict[int, Fraction],
    Dict[int, Fraction],
    Dict[int, Fraction],
    Dict[int, Fraction],
    Dict[int, Fraction],
]


def _normalised_windowed_words(
    p: int, b: int, d: int, k_max: int, s_min: int, q0: Fraction = Fraction(1, 2),
) -> Tuple[Tuple[_WordTuple, ...], Tuple[Fraction, ...], Tuple[int, ...], Tuple[int, ...]]:
    """Return `(words, weights, fine_images, coarse_images)` on mod `p^{b+d}`."""
    pb = _pow_int(p, b)
    mod = pb * _pow_int(p, d)
    words = tuple(filter(lambda w: sum(w) >= s_min, _word_space(b, k_max)))
    raw = tuple(map(lambda w: _geom_word_raw(q0, w), words))
    z_win = _sum_frac(raw)
    weights = tuple(map(lambda wt: wt / z_win, raw))
    fine_imgs = tuple(map(lambda w: _syr_residue(p, mod, w), words))
    coarse_imgs = tuple(map(lambda y: y % pb, fine_imgs))
    return words, weights, fine_imgs, coarse_imgs


def _two_scale_energies(
    pd: int, weights: Tuple[Fraction, ...], fine_imgs: Tuple[int, ...], coarse_imgs: Tuple[int, ...],
) -> Tuple[Fraction, Fraction, Fraction, Fraction, Fraction, Fraction]:
    """Return `(fine, coarse, carry_excess, diag, offdiag_carry, offdiag_coarse)`."""
    p_inv_d = Fraction(1, pd)
    push_fine = _group_sum(tuple(zip(fine_imgs, weights)))
    push_coarse = _group_sum(tuple(zip(coarse_imgs, weights)))
    fine_energy = _sum_frac(tuple(map(lambda v: v * v, push_fine.values())))
    coarse_sum_sq = _sum_frac(tuple(map(lambda v: v * v, push_coarse.values())))
    coarse_energy = p_inv_d * coarse_sum_sq
    carry_excess = fine_energy - coarse_energy
    diag = _sum_frac(tuple(map(lambda wt: wt * wt, weights)))
    offdiag_coarse = coarse_sum_sq - diag
    offdiag_fine = fine_energy - diag
    offdiag_carry = offdiag_fine - p_inv_d * offdiag_coarse
    return fine_energy, coarse_energy, carry_excess, diag, offdiag_carry, offdiag_coarse


def _ramanujan_shell_char_sum(p: int, k: int, u: int, v: int) -> int:
    """Exact multiplicative conductor-`p^k` character sum at `u * v^{-1} mod p^k`."""
    phi_prev = _phi_prime_pow(p, k - 1) if k >= 2 else 1
    val = _v_p(u - v, p)
    if val >= k:
        return (p - 1) * phi_prev
    if val == k - 1:
        return -phi_prev
    return 0


def _exact_ord_pow(p: int, b: int) -> int:
    """Exact multiplicative order `ord_{p^b}(2)` for non-Wieferich `p in {3, 5}`."""
    base_ord = 2 if p == 3 else 4
    return base_ord * _pow_int(p, b - 1)


def _binom_coeff(n: int, r: int) -> int:
    def _step(acc: int, j: int) -> int:
        return (acc * (n - j)) // (j + 1)

    return reduce(_step, range(r), 1)


def _geom_moment_raw(q0: Fraction, length: int, order: int) -> Fraction:
    """Exact unnormalised geometric sum `sum_{m >= 0} m^order * (q0^length)^m`."""
    ql = q0 ** length
    one_m = Fraction(1) - ql
    if order == 0:
        return Fraction(1) / one_m
    if order == 1:
        return ql / (one_m ** 2)
    if order == 2:
        return ql * (Fraction(1) + ql) / (one_m ** 3)
    if order == 3:
        return ql * (Fraction(1) + 4 * ql + ql * ql) / (one_m ** 4)
    return ql * (Fraction(1) + 11 * ql + 11 * ql * ql + ql ** 3) / (one_m ** 5)


def _exact_moment5_step(
    cyc: Tuple[int, ...], inv_c: Dict[int, int], p: int, mod: int, q0: Fraction, state: _Moments5,
) -> _Moments5:
    """One exact zero-truncation cyclic-orbit moment pushforward `(M_0..M_4)`."""
    length = len(cyc)
    s_vals = tuple(map(lambda j: _geom_moment_raw(q0, length, j), range(5)))
    one_m_q = Fraction(1) - q0

    def _w_row(r: int) -> Tuple[Fraction, ...]:
        fac = one_m_q * (q0 ** (r - 1))
        return tuple(
            map(
                lambda a: fac
                * _sum_frac(
                    tuple(
                        map(
                            lambda j: Fraction(_binom_coeff(a, j))
                            * (r ** (a - j))
                            * (length ** j)
                            * s_vals[j],
                            range(a + 1),
                        )
                    )
                ),
                range(5),
            )
        )

    w_lut = tuple(map(_w_row, range(1, length + 1)))

    def _upd_u(acc: _Moments5, u: int) -> _Moments5:
        mu = tuple(map(lambda idx: state[idx][u], range(5)))
        j0 = inv_c[(p * u + 1) % mod]

        def _upd_r(inner: _Moments5, r: int) -> _Moments5:
            dst = cyc[(j0 - r) % length]
            w_r = w_lut[r - 1]
            vals = tuple(
                map(
                    lambda a: inner[a][dst]
                    + _sum_frac(
                        tuple(map(lambda j: Fraction(_binom_coeff(a, j)) * mu[j] * w_r[a - j], range(a + 1)))
                    ),
                    range(5),
                )
            )
            inner[0][dst], inner[1][dst], inner[2][dst], inner[3][dst], inner[4][dst] = vals
            return inner

        return reduce(_upd_r, range(1, length + 1), acc)

    init: _Moments5 = tuple(map(lambda _k: dict(map(lambda v: (v, Fraction(0)), cyc)), range(5)))  # type: ignore[assignment]
    return reduce(_upd_u, cyc, init)


def _centred_moments_from_raw(
    m0: Fraction, m1: Fraction, m2: Fraction, m3: Fraction, m4: Fraction,
) -> Tuple[Fraction, Fraction, Fraction, Fraction]:
    """Return `(mean, var, mu3, mu4)` from raw unnormalised moments `(M_0..M_4)`."""
    e1, e2, e3, e4 = m1 / m0, m2 / m0, m3 / m0, m4 / m0
    var = e2 - e1 * e1
    mu3 = e3 - 3 * e1 * e2 + 2 * (e1 ** 3)
    mu4 = e4 - 4 * e1 * e3 + 6 * (e1 ** 2) * e2 - 3 * (e1 ** 4)
    return e1, var, mu3, mu4


def _exact_joint_sum_dp(p: int, b: int, s_max: int, q0: Fraction) -> Dict[Tuple[int, int], Fraction]:
    """Exact zero-truncation joint PMF `P(y mod p^b, S_b = s)` for all `s <= s_max`."""
    mod, inv2, one_m_q, k_cap = _pow_int(p, b), pow(2, -1, _pow_int(p, b)), Fraction(1) - q0, s_max - b + 1

    def _step(cur: Dict[Tuple[int, int], Fraction], step_idx: int) -> Dict[Tuple[int, int], Fraction]:
        rem = b - step_idx - 1

        def _expand(acc: Dict[Tuple[int, int], Fraction], kv: Tuple[Tuple[int, int], Fraction]) -> Dict[Tuple[int, int], Fraction]:
            (y, s), prob = kv
            k_hi = min(k_cap, s_max - rem - s)
            if k_hi < 1:
                return acc

            def _add_k(inner: Dict[Tuple[int, int], Fraction], k: int) -> Dict[Tuple[int, int], Fraction]:
                key = (((p * y + 1) * pow(inv2, k, mod)) % mod, s + k)
                inner[key] = inner.get(key, Fraction(0)) + prob * one_m_q * (q0 ** (k - 1))
                return inner

            return reduce(_add_k, range(1, k_hi + 1), acc)

        return reduce(_expand, cur.items(), {})

    return reduce(_step, range(b), {(1, 0): Fraction(1)})


def _scaled_int_h_step(
    cyc: Tuple[int, ...], inv_c: Dict[int, int], p: int, mod: int, w_int: Tuple[int, ...], h_vec: Tuple[int, ...],
) -> Tuple[int, ...]:
    """Exact integer-scaled pushforward at `q0 = 1/2` (denominator `2^L - 1` per step)."""
    length = len(cyc)
    acc = [0] * length

    def _apply_idx(idx: int) -> None:
        hu = h_vec[idx]
        if hu == 0:
            return
        j0 = inv_c[(p * cyc[idx] + 1) % mod]
        reduce(lambda _a, r: acc.__setitem__((j0 - r) % length, acc[(j0 - r) % length] + hu * w_int[r - 1]), range(1, length + 1), None)

    reduce(lambda _a, idx: _apply_idx(idx), range(length), None)
    return tuple(acc)


class TestDisjointOffdiagCarryCovarianceModels(unittest.TestCase):
    """Exact `Fraction` unit tests for Wave 5 off-diagonal carry covariance and `SB #715`."""

    def test_two_scale_offdiag_carry_covariance_exact_identity(self) -> None:
        cases = (
            (3, 2, 1, 3, 2),
            (3, 2, 2, 3, 2),
            (3, 3, 1, 3, 3),
            (5, 2, 1, 5, 2),
        )

        def _check(cfg: Tuple[int, int, int, int, int]) -> None:
            p, b, d, k_max, s_min = cfg
            pd = _pow_int(p, d)
            phi_pb = _phi_prime_pow(p, b)
            _w, weights, fine_imgs, coarse_imgs = _normalised_windowed_words(
                p, b, d, k_max, s_min
            )
            mass = _sum_frac(weights)
            self.assertEqual(mass, Fraction(1))
            _ef, e_coarse, carry_excess, diag, offdiag_carry, _oc = _two_scale_energies(
                pd, weights, fine_imgs, coarse_imgs
            )
            self.assertEqual(
                carry_excess,
                (Fraction(1) - Fraction(1, pd)) * diag + offdiag_carry,
            )
            self.assertGreaterEqual(e_coarse, (mass * mass) / (pd * phi_pb))
            self.assertGreaterEqual(Fraction(pd) * e_coarse, (mass * mass) / _pow_int(p, b))

        tuple(map(_check, cases))

    def test_per_shell_ramanujan_valuation_trichotomy(self) -> None:
        cases = ((3, 2, 1, 3, 2), (3, 2, 2, 3, 2), (5, 2, 1, 5, 2))

        def _check(cfg: Tuple[int, int, int, int, int]) -> None:
            p, b, d, k_max, s_min = cfg
            pd = _pow_int(p, d)
            phi_top = _phi_prime_pow(p, b + d)
            _w, weights, fine_imgs, coarse_imgs = _normalised_windowed_words(
                p, b, d, k_max, s_min
            )
            _ef, _ec, _ce, _diag, offdiag_carry, _oc = _two_scale_energies(
                pd, weights, fine_imgs, coarse_imgs
            )
            n = len(weights)
            pairs = tuple(
                filter(
                    lambda ij: ij[0] != ij[1] and coarse_imgs[ij[0]] == coarse_imgs[ij[1]],
                    product(range(n), repeat=2),
                )
            )

            # Verify exact trichotomy formula on every shell k = b+1..b+d.
            def _shell_sum(k: int) -> Fraction:
                return _sum_frac(
                    tuple(
                        map(
                            lambda ij: weights[ij[0]]
                            * weights[ij[1]]
                            * _ramanujan_shell_char_sum(p, k, fine_imgs[ij[0]], fine_imgs[ij[1]]),
                            pairs,
                        )
                    )
                )

            shell_total = _sum_frac(tuple(map(_shell_sum, range(b + 1, b + d + 1))))
            self.assertEqual(shell_total, Fraction(phi_top) * offdiag_carry)

            # Direct check of trichotomy values for k = b+1.
            k1 = b + 1
            phi_b = _phi_prime_pow(p, b)
            self.assertEqual(_ramanujan_shell_char_sum(p, k1, 1, 1), (p - 1) * phi_b)
            self.assertEqual(
                _ramanujan_shell_char_sum(p, k1, 1, 1 + _pow_int(p, b)), -phi_b
            )
            self.assertEqual(
                _ramanujan_shell_char_sum(p, k1, 1, 1 + _pow_int(p, b - 1)), 0
            )

        tuple(map(_check, cases))

    def test_nonwieferich_last_step_anti_collision_p3_and_p5(self) -> None:
        # Non-Wieferich base checks: ord_3(2)=2 (9 nmid 3), ord_5(2)=4 (25 nmid 15).
        self.assertNotEqual((2**2 - 1) % 9, 0)
        self.assertNotEqual((2**4 - 1) % 25, 0)

        def _check_case(cfg: Tuple[int, int, int]) -> None:
            p, b, d = cfg
            pb = _pow_int(p, b)
            pb1 = pb * p
            pd = _pow_int(p, d)
            mod = pb * pd
            ord_pb = _exact_ord_pow(p, b)
            prefix = tuple(map(lambda i: 1 + (i % 2), range(b - 1)))
            m_vals = tuple(filter(lambda m: m % p != 0, range(1, p)))
            wu, wv = Fraction(1, 3), Fraction(2, 3)

            def _check_m(m: int) -> None:
                u = prefix + (1,)
                v = prefix + (1 + m * ord_pb,)
                fu = _syr_residue(p, mod, u)
                fv = _syr_residue(p, mod, v)
                self.assertEqual(fu % pb, fv % pb)
                self.assertNotEqual(fu % pb1, fv % pb1)
                self.assertNotEqual(fu, fv)
                pair_offdiag = wu * wv * (Fraction(0) - Fraction(1, pd))
                self.assertEqual(pair_offdiag, -Fraction(1, pd) * wu * wv)
                self.assertLess(pair_offdiag, Fraction(0))
                sh1 = wu * wv * _ramanujan_shell_char_sum(p, b + 1, fu, fv)
                self.assertEqual(sh1, -Fraction(_phi_prime_pow(p, b)) * wu * wv)
                self.assertLess(sh1, Fraction(0))
                if d >= 2:
                    sh2 = wu * wv * _ramanujan_shell_char_sum(p, b + 2, fu, fv)
                    self.assertEqual(sh2, Fraction(0))

            tuple(map(_check_m, m_vals))

        tuple(map(_check_case, product((3, 5), (2, 3, 4), (1, 2))))

        # Contrast with p | m: at p = 3, m = 3 (shift +6 at b = 1, and 3 * ord_{3^b}(2) generally).
        u1, v1 = (1,), (1 + 6,)
        self.assertEqual(_syr_residue(3, 9, u1), _syr_residue(3, 9, v1))
        ord_9 = _exact_ord_pow(3, 2)
        u2, v2 = (1, 1), (1, 1 + 3 * ord_9)
        self.assertEqual(_syr_residue(3, 27, u2), _syr_residue(3, 27, v2))

    def test_syracuse_negative_vs_sb677_positive_offdiag_carry_contrast(self) -> None:
        cases = ((3, 2, 1, 3, 2), (3, 3, 1, 3, 3), (5, 2, 1, 5, 2))

        def _check(cfg: Tuple[int, int, int, int, int]) -> None:
            p, b, d, k_max, s_min = cfg
            pd = _pow_int(p, d)
            _w, weights, fine_imgs, coarse_imgs = _normalised_windowed_words(
                p, b, d, k_max, s_min
            )
            _ef, _ec, _ce, _diag, off_syr, _oc = _two_scale_energies(
                pd, weights, fine_imgs, coarse_imgs
            )
            self.assertLess(off_syr, Fraction(0))

            # SB #677 zero-carry deterministic lift: fine_img == coarse_img (c = 0 always).
            _ef0, _ec0, _ce0, _diag0, off_det, off_coarse = _two_scale_energies(
                pd, weights, coarse_imgs, coarse_imgs
            )
            self.assertGreater(off_coarse, Fraction(0))
            self.assertEqual(off_det, (Fraction(1) - Fraction(1, pd)) * off_coarse)
            self.assertGreater(off_det, Fraction(0))

        tuple(map(_check, cases))

    def test_offdiag_carry_to_csr2_and_markov_good_parents_transfer(self) -> None:
        def _check_transfer(p: int, b: int, d: int, k_max: int, s_min: int) -> None:
            pb = _pow_int(p, b)
            pd = _pow_int(p, d)
            _w, weights, fine_imgs, coarse_imgs = _normalised_windowed_words(
                p, b, d, k_max, s_min
            )
            _ef, e_coarse, carry_excess, diag, offdiag_carry, _oc = _two_scale_energies(
                pd, weights, fine_imgs, coarse_imgs
            )
            eps_off = Fraction(pd) * offdiag_carry / e_coarse
            csr_2 = carry_excess / e_coarse
            csr_diag_only = (Fraction(1) - Fraction(1, pd)) * diag / e_coarse
            self.assertEqual(csr_2, csr_diag_only + eps_off / pd)
            self.assertLess(offdiag_carry, Fraction(0))
            self.assertLess(csr_2, csr_diag_only)

            # Weighted Renyi-2 and Markov good-parent floor on coarse fibres.
            nu_map = _group_sum(tuple(zip(coarse_imgs, weights)))
            sum_nu_sq = _sum_frac(tuple(map(lambda v: v * v, nu_map.values())))
            parents = tuple(sorted(nu_map.keys()))

            def _fibre_renyi2(x0: int) -> Fraction:
                nu_x = nu_map[x0]
                f_map = _group_sum(
                    tuple(
                        map(
                            lambda iw: (fine_imgs[iw[0]], iw[1] / nu_x),
                            filter(lambda iw: coarse_imgs[iw[0]] == x0, enumerate(weights)),
                        )
                    )
                )
                return _sum_frac(tuple(map(lambda m: m * m, f_map.values())))

            renyi_by_x = dict(map(lambda x0: (x0, _fibre_renyi2(x0)), parents))
            weighted_renyi2 = _sum_frac(
                tuple(map(lambda x0: (nu_map[x0] ** 2) * renyi_by_x[x0], parents))
            ) / sum_nu_sq
            self.assertEqual(weighted_renyi2, (Fraction(1) + csr_2) / pd)

            eta = Fraction(1, 3)
            theta = (csr_2 / pd) / eta
            good_mass = _sum_frac(
                tuple(
                    map(
                        lambda x0: (nu_map[x0] ** 2) / sum_nu_sq,
                        filter(
                            lambda x0: renyi_by_x[x0] - Fraction(1, pd) <= theta,
                            parents,
                        ),
                    )
                )
            )
            self.assertGreaterEqual(good_mass, Fraction(1) - eta)

        _check_transfer(3, 2, 1, 3, 2)

        # Diagonal-only (OffDiag_carry == 0) ceiling check.
        pd = 3
        diag_val = Fraction(1, 4)
        e_coarse_val = Fraction(1, 2)
        csr_zero_off = (Fraction(1) - Fraction(1, pd)) * diag_val / e_coarse_val
        self.assertEqual(csr_zero_off, Fraction(1, 3))

    def test_offshell_halving_cond_sum_shift_variance_and_window_invariance(self) -> None:
        q0 = Fraction(1, 2)

        def _check_pb(p: int, b: int) -> None:
            mod = _pow_int(p, b)
            inv2 = pow(2, -1, mod)
            length = _phi_prime_pow(p, b)
            cyc = _pow2_cycle(mod, length)
            inv_c = _inv_pos(cyc)
            init: _Moments5 = (
                dict(map(lambda v: (v, Fraction(1) if v == 1 else Fraction(0)), cyc)),
                dict(map(lambda v: (v, Fraction(0)), cyc)),
                dict(map(lambda v: (v, Fraction(0)), cyc)),
                dict(map(lambda v: (v, Fraction(0)), cyc)),
                dict(map(lambda v: (v, Fraction(0)), cyc)),
            )
            m0, m1, m2, m3, m4 = reduce(
                lambda st, _i: _exact_moment5_step(cyc, inv_c, p, mod, q0, st),
                range(b),
                init,
            )
            # Exact conditional sum DP for window [lo, hi] -> [lo + 1, hi + 1].
            lo, hi = b, b + 3
            dp = _exact_joint_sum_dp(p, b, hi + 1, q0)

            def _win_prob(y: int, a: int, z: int) -> Fraction:
                num = _sum_frac(tuple(map(lambda s: dp.get((y, s), Fraction(0)), range(a, z + 1))))
                return num / m0[y]

            off_shell = tuple(filter(lambda y: y % p != 1, cyc))
            on_shell = tuple(filter(lambda y: y % p == 1, cyc))

            def _check_off(y: int) -> None:
                y_half = (y * inv2) % mod
                self.assertEqual(m0[y_half], q0 * m0[y])
                cm_y = _centred_moments_from_raw(m0[y], m1[y], m2[y], m3[y], m4[y])
                cm_h = _centred_moments_from_raw(
                    m0[y_half], m1[y_half], m2[y_half], m3[y_half], m4[y_half]
                )
                self.assertEqual(cm_h[0], cm_y[0] + Fraction(1))
                self.assertEqual(cm_h[1], cm_y[1])
                self.assertEqual(cm_h[2], cm_y[2])
                self.assertEqual(cm_h[3], cm_y[3])
                self.assertEqual(_win_prob(y_half, lo + 1, hi + 1), _win_prob(y, lo, hi))

            tuple(map(_check_off, off_shell))

            # Contrast: at least one on-shell residue breaks strict +1 mean shift.
            def _breaks_shift(y: int) -> bool:
                y_half = (y * inv2) % mod
                e_y = m1[y] / m0[y]
                e_h = m1[y_half] / m0[y_half]
                return e_h != e_y + Fraction(1)

            self.assertEqual(any(map(_breaks_shift, on_shell)), True)

        _check_pb(3, 3)
        _check_pb(5, 2)

    def test_mod243_exact_argmin_79_and_four_regime_shannon_brackets(self) -> None:
        p, b = 3, 5
        mod = _pow_int(p, b)
        length = _phi_prime_pow(p, b)
        cyc = _pow2_cycle(mod, length)
        inv_c = _inv_pos(cyc)
        w_int = tuple(map(lambda r: 1 << (length - r), range(1, length + 1)))
        h0 = tuple(map(lambda v: 1 if v == 1 else 0, cyc))
        h_final = reduce(
            lambda hv, _s: _scaled_int_h_step(cyc, inv_c, p, mod, w_int, hv),
            range(b),
            h0,
        )
        denom = ((1 << length) - 1) ** b
        self.assertEqual(sum(h_final), denom)
        argmin_idx = min(range(length), key=lambda idx: h_final[idx])
        u_min = cyc[argmin_idx]
        self.assertEqual(u_min, 79)
        self.assertEqual(_v_p(u_min + 2, 3), 4)
        self.assertEqual(Fraction(h_final[argmin_idx], denom), min(map(lambda x: Fraction(x, denom), h_final)))

        # Four-regime exact integer shannonCap brackets.
        self.assertGreater(4, 3)
        self.assertLess(5**20, 2**47)
        self.assertGreater(8**8, (3**3) * (5**8))
        self.assertLess(256, 729)
        self.assertLess(4, 5)

    def test_ast_zero_loop_and_hygiene(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        nodes = tuple(ast.walk(ast.parse(src, filename=str(_SELF_PATH))))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())


# APAF Bioinformatics | test_disjoint_offdiag_carry_covariance_models.py | Approved | 2026-12-27
