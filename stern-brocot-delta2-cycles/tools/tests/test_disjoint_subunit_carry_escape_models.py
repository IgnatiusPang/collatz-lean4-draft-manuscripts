"""Dual-interpreter exact `Fraction` parity tests for Stage 2 / `SB #712` and `DE-0545`."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from math import comb
from pathlib import Path
from typing import Dict, Tuple
import unittest

from . import TOOLS_DIR

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_subunit_carry_escape_models.py"
_FracVec = Tuple[Fraction, ...]
_JointKey = Tuple[int, int, int]
_JointMap = Dict[_JointKey, Fraction]


def _pow_int(base: int, exp: int) -> int:
    return reduce(lambda acc, _i: acc * base, range(exp), 1)


def _phi_prime_pow(p: int, m: int) -> int:
    return (p - 1) * _pow_int(p, m - 1)


def _sum_frac(vals: Tuple[Fraction, ...]) -> Fraction:
    return reduce(lambda s, x: s + x, vals, Fraction(0))


def _syracuse_joint_dist(p: int, b: int, d: int, alpha_int: int) -> _JointMap:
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

    def _add_entry(acc: Dict[Tuple[int, int], Fraction], key: Tuple[int, int], val: Fraction) -> Dict[Tuple[int, int], Fraction]:
        acc[key] = acc.get(key, Fraction(0)) + val
        return acc

    def _step(dist: Dict[Tuple[int, int], Fraction], _i: int) -> Dict[Tuple[int, int], Fraction]:
        def _expand_state(acc: Dict[Tuple[int, int], Fraction], item: Tuple[Tuple[int, int], Fraction]) -> Dict[Tuple[int, int], Fraction]:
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

    def _project(acc: _JointMap, item: Tuple[Tuple[int, int], Fraction]) -> _JointMap:
        (y_val, s_mod), prob = item
        key = (y_val % pb, (y_val // pb) % pd, s_mod)
        acc[key] = acc.get(key, Fraction(0)) + prob
        return acc

    return reduce(_project, final_dist.items(), {})


def _syracuse_h_map(p: int, m: int, alpha_int: int) -> Dict[int, Fraction]:
    """Exact stationary density `H_m(u) = phi(p^m) * P(Y_m = u)` on `(Z/p^m Z)^x`."""
    pm = _pow_int(p, m)
    phi_m = _phi_prime_pow(p, m)
    r_step = _pow_int(2, alpha_int)
    denom = _pow_int(r_step, phi_m) - 1
    rm1 = r_step - 1
    inv2_pm = pow(2, -1, pm)
    w_lut = tuple(
        map(lambda k: Fraction(rm1 * _pow_int(r_step, phi_m - k), denom), range(1, phi_m + 1))
    )
    k_inv = tuple(map(lambda k: pow(inv2_pm, k, pm), range(1, phi_m + 1)))

    def _add_prob(acc: Dict[int, Fraction], u: int, val: Fraction) -> Dict[int, Fraction]:
        acc[u] = acc.get(u, Fraction(0)) + val
        return acc

    def _step(dist: Dict[int, Fraction], _i: int) -> Dict[int, Fraction]:
        def _expand(acc: Dict[int, Fraction], item: Tuple[int, Fraction]) -> Dict[int, Fraction]:
            y_prev, prob = item
            base = (p * y_prev + 1) % pm
            return reduce(
                lambda a, k: _add_prob(a, (base * k_inv[k - 1]) % pm, prob * w_lut[k - 1]),
                range(1, phi_m + 1),
                acc,
            )

        return reduce(_expand, dist.items(), {})

    prob_map = reduce(_step, range(m), {0: Fraction(1)})
    return dict(map(lambda item: (item[0], item[1] * phi_m), prob_map.items()))


def _syracuse_h_chain_exact(p: int, max_m: int, alpha_int: int) -> Tuple[Dict[int, Fraction], ...]:
    """Fast exact `H_m` chain via cyclic convolution along the `<2>` doubling orbit."""
    def _pow2_cyc(mod: int, length: int) -> Tuple[int, ...]:
        return tuple(map(lambda k: pow(2, k, mod), range(length)))

    def _inv_pos(cyc: Tuple[int, ...]) -> Dict[int, int]:
        return dict(map(lambda pair: (pair[1], pair[0]), enumerate(cyc)))

    d1 = next(filter(lambda k: pow(2, k, p) == 1, range(1, p)))
    cyc1 = _pow2_cyc(p, d1)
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
        cyc = _pow2_cyc(pm, d_m)
        inv_c = _inv_pos(cyc)
        den_m = _pow_int(r_step, d_m) - 1
        rm1 = r_step - 1
        w_lut = tuple(
            map(lambda k: Fraction(rm1 * _pow_int(r_step, d_m - k), den_m), range(1, d_m + 1))
        )
        d_prev = _phi_prime_pow(p, mm - 1)
        cyc_prev = _pow2_cyc(pm1, d_prev)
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


def _carry_conditional_for_x(
    p: int,
    b: int,
    d: int,
    joint: _JointMap,
    pb_prob: Dict[int, Fraction],
    x: int,
) -> Tuple[Fraction, Dict[int, Fraction]]:
    """Compute exact `(eta_b(x), kappa_{b,d}^{neq}(x))` for residue `x mod p^{b+d}`."""
    pb = _pow_int(p, b)
    pd = _pow_int(p, d)
    x0 = x % pb
    t = (x // pb) % pd
    p_x0 = pb_prob[x0]
    matching = tuple(filter(lambda item: item[0][0] == x0, joint.items()))

    def _accum_good(
        acc: Tuple[Fraction, Dict[int, Fraction]],
        item: Tuple[_JointKey, Fraction],
    ) -> Tuple[Fraction, Dict[int, Fraction]]:
        (_x0, c_val, s_mod), prob = item
        diff = (t - c_val) % pd
        if diff % p == 0:
            return acc
        v = (pow(2, s_mod, pd) * diff) % pd
        mass_sum, kmap = acc
        kmap[v] = kmap.get(v, Fraction(0)) + prob
        return mass_sum + prob, kmap

    good_mass, raw_k = reduce(_accum_good, matching, (Fraction(0), {}))
    eta = good_mass / p_x0
    kappa = dict(map(lambda kv: (kv[0], kv[1] / good_mass), raw_k.items()))
    return eta, kappa


def _y_l_exact_mod(l_len: int, mod: int) -> Dict[int, int]:
    """Exact multiplicity map of `Y_L mod mod` over the `C(2L-1, L-1)` words with `S_L = 2L`."""
    inv2 = pow(2, -1, mod)

    def _add_count(acc: Dict[Tuple[int, int], int], key: Tuple[int, int], val: int) -> Dict[Tuple[int, int], int]:
        acc[key] = acc.get(key, 0) + val
        return acc

    def _step(state: Dict[Tuple[int, int], int], i: int) -> Dict[Tuple[int, int], int]:
        max_sum = 2 * l_len - (l_len - 1 - i)

        def _expand(acc: Dict[Tuple[int, int], int], item: Tuple[Tuple[int, int], int]) -> Dict[Tuple[int, int], int]:
            (y_prev, s_prev), cnt = item
            base = (3 * y_prev + 1) % mod
            hi = max_sum - s_prev
            return reduce(
                lambda a, k: _add_count(a, ((base * pow(inv2, k, mod)) % mod, s_prev + k), cnt),
                range(1, hi + 1),
                acc,
            )

        return reduce(_expand, state.items(), {})

    final_state = reduce(_step, range(l_len), {(0, 0): 1})
    return reduce(
        lambda a, item: (a.__setitem__(item[0][0], a.get(item[0][0], 0) + item[1]) or a)
        if item[0][1] == 2 * l_len
        else a,
        final_state.items(),
        {},
    )


def _pole_word_residue(p: int, b: int) -> int:
    """Residue of the constant word `1^b` in `ZMod(p^b)`."""
    pb = _pow_int(p, b)
    inv2 = pow(2, -1, pb)
    return reduce(lambda y, _i: ((p * y + 1) * inv2) % pb, range(b), 0)


class TestDisjointSubUnitCarryEscapeModels(unittest.TestCase):
    """Exact `Fraction` parity tests for Stage 2 / `SB #712` and `DE-0545`."""

    def _check_two_scale_case(self, p: int, b: int, d: int, alpha_int: int) -> Tuple[Fraction, Dict[int, Fraction]]:
        pb = _pow_int(p, b)
        pd = _pow_int(p, d)
        pbd = pb * pd
        joint = _syracuse_joint_dist(p, b, d, alpha_int)
        h_b = _syracuse_h_map(p, b, alpha_int)
        h_d = _syracuse_h_map(p, d, alpha_int)
        h_bd = _syracuse_h_map(p, b + d, alpha_int)
        phi_b = _phi_prime_pow(p, b)
        pb_prob = dict(map(lambda kv: (kv[0], kv[1] / phi_b), h_b.items()))
        pref = Fraction(p, p - 1)
        units_bd = tuple(filter(lambda x: x % p != 0, range(pbd)))

        def _check_x(min_eta: Fraction, x: int) -> Fraction:
            eta, kappa = _carry_conditional_for_x(p, b, d, joint, pb_prob, x)
            self.assertGreater(eta, Fraction(0))
            self.assertEqual(_sum_frac(tuple(kappa.values())), Fraction(1))
            exp_hd = _sum_frac(tuple(map(lambda vk: vk[1] * h_d[vk[0]], kappa.items())))
            rhs = pref * eta * h_b[x % pb] * exp_hd
            self.assertEqual(h_bd[x] - rhs, Fraction(0))
            return eta if eta < min_eta else min_eta

        min_eta = reduce(_check_x, units_bd, Fraction(1))
        return min_eta, h_b

    def test_1_exact_two_scale_factorisation(self) -> None:
        cases = ((3, 2, 1, 1), (3, 2, 2, 1), (3, 3, 1, 1), (3, 3, 2, 1), (5, 1, 1, 1), (5, 2, 1, 1))
        tuple(map(lambda c: self._check_two_scale_case(c[0], c[1], c[2], c[3]), cases))

    def test_2_h1_values_and_unconditional_eta_floor(self) -> None:
        h1 = _syracuse_h_map(3, 1, 1)
        self.assertEqual(h1[1], Fraction(2, 3))
        self.assertEqual(h1[2], Fraction(4, 3))
        floor_1_7 = Fraction(1, 7)
        eta_21, _ = self._check_two_scale_case(3, 2, 1, 1)
        eta_31, _ = self._check_two_scale_case(3, 3, 1, 1)
        self.assertGreaterEqual(eta_21, floor_1_7)
        self.assertGreaterEqual(eta_31, floor_1_7)

    def test_3_subunit_parent_pole_word_exclusion(self) -> None:
        h_chain = _syracuse_h_chain_exact(3, 5, 1)

        def _check_b(b: int) -> None:
            pole_u = _pole_word_residue(3, b)
            self.assertGreater(h_chain[b - 1][pole_u], Fraction(1))
            # H_b(x_0) <= 1 implies 2^{-S_b} <= (3/2) * 3^{-b}.
            pb = _pow_int(3, b)
            bound = Fraction(3, 2) / pb
            min_s = next(filter(lambda s: Fraction(1, _pow_int(2, s)) <= bound, range(1, 20)))
            if b >= 2:
                self.assertGreater(min_s, b)
            else:
                self.assertEqual(min_s, 1)

        tuple(map(_check_b, range(1, 6)))

    def test_4_sb677_zero_carry_dirac_contrast(self) -> None:
        # On a zero-carry Dirac kernel kappa puts mass 1 on a single cold atom, so esc1 = 0 and R2_max = phi(p^d).
        def _check_dirac(spec: Tuple[int, int]) -> None:
            p, d = spec
            phi_d = _phi_prime_pow(p, d)
            kappa_dirac = tuple(map(lambda i: Fraction(1) if i == 0 else Fraction(0), range(phi_d)))
            r2_norm = Fraction(phi_d) * _sum_frac(tuple(map(lambda v: v * v, kappa_dirac)))
            esc1 = _sum_frac(kappa_dirac[1:])
            self.assertEqual(esc1, Fraction(0))
            self.assertEqual(r2_norm, Fraction(phi_d))

        tuple(map(_check_dirac, ((3, 1), (3, 2), (3, 3), (5, 1), (5, 2))))

    def test_5_theorem_b1_block_mass_and_y2_mod9(self) -> None:
        expected = (
            (2, Fraction(3, 16)),
            (3, Fraction(5, 32)),
            (4, Fraction(35, 256)),
            (5, Fraction(63, 512)),
        )
        tuple(
            map(
                lambda pair: self.assertEqual(
                    Fraction(comb(2 * pair[0] - 1, pair[0] - 1), _pow_int(4, pair[0])),
                    pair[1],
                ),
                expected,
            )
        )
        y2_counts = _y_l_exact_mod(2, 9)
        total = sum(y2_counts.values())
        self.assertEqual(total, 3)
        self.assertEqual(len(y2_counts), 3)
        phi_9 = _phi_prime_pow(3, 2)
        self.assertEqual(Fraction(len(y2_counts), phi_9), Fraction(1, 2))
        sum_sq = sum(map(lambda c: c * c, y2_counts.values()))
        e2 = Fraction(phi_9 * sum_sq, total * total)
        self.assertEqual(e2 - Fraction(1), Fraction(1))

    def test_6_de0545_hot_pole_spike_witness(self) -> None:
        h_chain = _syracuse_h_chain_exact(3, 5, 1)
        h5_205 = h_chain[4][205]
        self.assertLessEqual(h5_205, Fraction(1))
        # Reverse-step minimal words (1, 1, 1, 2, 4) [s=9] and (1, 1, 1, 1, 6) [s=10] both hit x_0 = 205 mod 243
        # and map to the single hot-pole residue v = 8 = -1 mod 9 at (b=5, d=2, t=27 mod 9=0).
        pb = _pow_int(3, 5)
        pd = _pow_int(3, 2)
        pbd = pb * pd
        inv2 = pow(2, -1, pbd)
        y_s9 = reduce(lambda y, k: ((3 * y + 1) * pow(inv2, k, pbd)) % pbd, (1, 1, 1, 2, 4), 0)
        y_s10 = reduce(lambda y, k: ((3 * y + 1) * pow(inv2, k, pbd)) % pbd, (1, 1, 1, 1, 6), 0)
        y_b11 = reduce(lambda y, k: ((3 * y + 1) * pow(inv2, k, pbd)) % pbd, (3, 1, 1, 2, 4), 0)
        y_b12 = reduce(lambda y, k: ((3 * y + 1) * pow(inv2, k, pbd)) % pbd, (3, 1, 1, 1, 6), 0)
        self.assertEqual(y_s9 % pb, 205)
        self.assertEqual(y_s10 % pb, 205)
        self.assertEqual(y_b11 % pb, 205)
        self.assertEqual(y_b12 % pb, 205)
        c_s9, c_s10 = (y_s9 // pb) % pd, (y_s10 // pb) % pd
        c_b11, c_b12 = (y_b11 // pb) % pd, (y_b12 // pb) % pd
        self.assertEqual((c_s9, c_s10, c_b11, c_b12), (8, 4, 6, 3))
        self.assertEqual((pow(2, 9, pd) * ((27 - c_s9) % pd)) % pd, 8)
        self.assertEqual((pow(2, 10, pd) * ((27 - c_s10) % pd)) % pd, 8)
        self.assertEqual(((27 - c_b11) % pd) % 3, 0)
        self.assertEqual(((27 - c_b12) % pd) % 3, 0)
        phi_5 = _phi_prime_pow(3, 5)
        p_x0 = h5_205 / phi_5
        w_v8 = Fraction(1, _pow_int(2, 9)) + Fraction(1, _pow_int(2, 10))
        w_bad = Fraction(1, _pow_int(2, 11)) + Fraction(1, _pow_int(2, 12))
        # Since good_mass = p_x0 - p_bad <= p_x0 - w_bad, w_v8 / (p_x0 - w_bad) is an exact lower bound
        # on kappa_{5,2}^{neq}(x)(v = -1 mod 9).
        self.assertGreater(w_v8 / (p_x0 - w_bad), Fraction(80, 100))

    def test_7_ast_hygiene_and_apaf_watermark(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        nodes = tuple(ast.walk(ast.parse(src, filename=str(_SELF_PATH))))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())


# APAF Bioinformatics | test_disjoint_subunit_carry_escape_models.py | Approved | 2026-12-27
