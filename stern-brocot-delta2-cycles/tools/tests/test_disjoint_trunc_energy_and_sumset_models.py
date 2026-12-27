"""Dual-interpreter exact-oracle parity tests for `SB #694`--`#696`."""

from __future__ import annotations

import ast
import cmath
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import product
import math
from pathlib import Path
from typing import Callable, Dict, FrozenSet, Tuple
import unittest

from . import TOOLS_DIR
from collatz_cbr import HAS_SYMPY, coprime_mod_p

if HAS_SYMPY:
    import sympy as sp

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_trunc_energy_and_sumset_models.py"
_S7_BALLOT_PREFIX8 = frozenset((
    9, 27, 31, 39, 41, 47, 55, 63, 71, 79,
    91, 95, 103, 105, 107, 111, 121, 123, 127,
))


def _padic_val(p: int, n: int) -> int:
    if n == 0:
        raise ValueError("p-adic valuation of 0 is undefined")

    def _step(acc: Tuple[int, int], _: int) -> Tuple[int, int]:
        val, v = acc
        return (val // p, v + 1) if val % p == 0 else (val, v)

    return reduce(_step, range(n.bit_length() + 1), (abs(n), 0))[1]


def _add_energy_mod(mod: int, subset: FrozenSet[int]) -> int:
    counts = Counter(map(lambda ab: (ab[0] + ab[1]) % mod, product(subset, subset)))
    return sum(map(lambda c: c * c, counts.values()))


def _mul_energy_mod(mod: int, subset: FrozenSet[int]) -> int:
    counts = Counter(map(lambda ab: (ab[0] * ab[1]) % mod, product(subset, subset)))
    return sum(map(lambda c: c * c, counts.values()))


def _add_sumset_mod(mod: int, subset: FrozenSet[int]) -> FrozenSet[int]:
    return frozenset(map(lambda ab: (ab[0] + ab[1]) % mod, product(subset, subset)))


def _mul_prodset_mod(mod: int, subset: FrozenSet[int]) -> FrozenSet[int]:
    return frozenset(map(lambda ab: (ab[0] * ab[1]) % mod, product(subset, subset)))


def _norm_add_energy_rand(p: int, m: int, subset: FrozenSet[int]) -> Fraction:
    mod = p ** m
    return Fraction(_add_energy_mod(mod, subset) * mod, len(subset) ** 4)


def _norm_mul_energy_rand(p: int, m: int, subset: FrozenSet[int]) -> Fraction:
    mod = p ** m
    phi = (p - 1) * (p ** (m - 1))
    return Fraction(_mul_energy_mod(mod, subset) * phi, len(subset) ** 4)


def _add_padic_ball(p: int, m: int, k: int, u0: int) -> FrozenSet[int]:
    mod = p ** m
    step = p ** k
    return frozenset(map(lambda t: (u0 + step * t) % mod, range(mod)))


def _mul_padic_ball(p: int, m: int, k: int, u0: int) -> FrozenSet[int]:
    mod = p ** m
    step = p ** k
    return frozenset(map(lambda t: (u0 * (1 + step * t)) % mod, range(mod)))


def _trunc_weight(p: int, k_max: int, q: Fraction, k: int) -> Fraction:
    return Fraction(p) * (Fraction(1) - q) * (q ** (k - 1)) / (Fraction(1) - (q ** k_max))


def _valid_step_pairs(p: int, k_max: int) -> Tuple[Tuple[int, int], ...]:
    d = p - 1
    t_lim = (k_max + p - 2) // d + 1
    return tuple(filter(
        lambda jt: 1 <= d * (jt[1] + 1) - jt[0] <= k_max,
        product(range(d), range(t_lim)),
    ))


def _active_branches_mod_p2(p: int, k_max: int, u2: int) -> FrozenSet[Tuple[int, int]]:
    d = p - 1
    p2 = p * p

    def _is_active(jt: Tuple[int, int]) -> bool:
        j, t = jt
        w2 = (pow(2, d * (t + 1), p2) * u2) % p2
        y2 = (w2 - 1) // p
        return (y2 % p != 0) and (pow(2, j, p) == y2 % p)

    return frozenset(filter(_is_active, _valid_step_pairs(p, k_max)))


def _sb682_row_sum(p: int, k_max: int, q: Fraction, u2: int) -> Fraction:
    d = p - 1
    return sum(
        map(lambda jt: _trunc_weight(p, k_max, q, d * (jt[1] + 1) - jt[0]),
            _active_branches_mod_p2(p, k_max, u2)),
        Fraction(0),
    )


def _prehalving_row_sum(p: int, k_max: int, q: Fraction, u2: int) -> Fraction:
    p2 = p * p

    def _term(k: int) -> Fraction:
        w2 = (pow(2, k, p2) * u2) % p2
        return _trunc_weight(p, k_max, q, k) if (w2 % p == 1 and ((w2 - 1) // p) % p != 0) else Fraction(0)

    return sum(map(_term, range(1, k_max + 1)), Fraction(0))


def _lift_preds(p: int, b: int, k_max: int, u: int) -> FrozenSet[int]:
    d = p - 1
    mod_b = p ** b
    mod_bm1 = p ** (b - 1)
    inv2 = pow(2, -1, mod_bm1)
    branches = _active_branches_mod_p2(p, k_max, u % (p * p))

    def _pred(jt: Tuple[int, int]) -> int:
        j, t = jt
        w = (pow(2, d * (t + 1), mod_b) * u) % mod_b
        y = (w - 1) // p
        return (pow(inv2, j, mod_bm1) * y) % mod_bm1

    return frozenset(map(_pred, branches))


def _zero_prop_step(p: int, b: int, k_max: int, zset: FrozenSet[int]) -> FrozenSet[int]:
    mod_bm1 = p ** (b - 1)
    entries = tuple(range(1, mod_bm1, p))

    def _killed(i: int) -> bool:
        return any(map(lambda r: _lift_preds(p, b, k_max, i + r * mod_bm1).issubset(zset), range(p)))

    return zset | frozenset(filter(_killed, entries))


def _steps_to_univ(p: int, b: int, k_max: int, i0: int) -> Tuple[int, FrozenSet[int]]:
    n_total = p ** (b - 2)

    def _step(acc: Tuple[int, FrozenSet[int]], step_idx: int) -> Tuple[int, FrozenSet[int]]:
        steps, cur = acc
        if len(cur) == n_total:
            return acc
        nxt = _zero_prop_step(p, b, k_max, cur)
        return (step_idx, nxt)

    return reduce(_step, range(1, n_total + 1), (0, frozenset((i0,))))


def _carry_bit_t(j: int, x: int, c: int) -> int:
    def _step(carry: int, i: int) -> int:
        return (((x >> i) & 1) + ((c >> i) & 1) + carry) >> 1

    return reduce(_step, range(j), 0)


def _carry_word_t(length: int, x: int, c: int) -> int:
    return sum(map(lambda j: _carry_bit_t(j + 1, x, c) << j, range(length)))


def _carry_state_q(j: int, x: int, c: int) -> int:
    def _step(q: int, i: int) -> int:
        return (3 * ((x >> i) & 1) + ((c >> i) & 1) + q) >> 1

    return reduce(_step, range(j), 0)


def _ternary_carry_word_q(length: int, x: int, c: int) -> int:
    return sum(map(lambda j: (1 << j) if _carry_state_q(j + 1, x, c) >= 1 else 0, range(length)))


def _s_add_word(length: int, x: int, c: int) -> int:
    return (x + _carry_word_t(length, x, c)) % (1 << length)


def _add_char_mod(mod: int, x: int) -> complex:
    return cmath.exp(2j * math.pi * (x % mod) / mod)


def _dft_mod(mod: int, f_map: Callable[[int], complex], r: int) -> complex:
    return sum(map(lambda u: f_map(u) * _add_char_mod(mod, r * u), range(mod)), 0j)


def _sumset_avoids_zero(mod: int, subset: FrozenSet[int]) -> bool:
    return all(map(lambda ab: (ab[0] + ab[1]) % mod != 0, product(subset, subset)))


class TestDisjointTruncEnergyAndSumsetModels(unittest.TestCase):
    """Exact `Fraction`, complex DFT, and SymPy parity oracles for `SB #694`--`#696`."""

    def test_sb694_unit_group_energies_and_norm_ratios(self) -> None:
        specs = ((3, 1), (3, 2), (3, 3), (5, 1), (5, 2))

        def _check(pm: Tuple[int, int]) -> None:
            p, m = pm
            mod = p ** m
            units = frozenset(coprime_mod_p(p, m))
            expected_add = (p ** (3 * m - 3)) * (p - 1) * (p * p - 3 * p + 3)
            expected_mul = (p ** (3 * m - 3)) * ((p - 1) ** 3)
            self.assertEqual(_add_energy_mod(mod, units), expected_add)
            self.assertEqual(_mul_energy_mod(mod, units), expected_mul)
            self.assertEqual(_norm_add_energy_rand(p, m, units), Fraction(1) + Fraction(1, (p - 1) ** 3))
            self.assertEqual(_norm_mul_energy_rand(p, m, units), Fraction(1))

        tuple(map(_check, specs))
        self.assertEqual(Fraction(1) + Fraction(1, 2 ** 3), Fraction(9, 8))
        self.assertEqual(Fraction(1) + Fraction(1, 4 ** 3), Fraction(65, 64))
        self.assertEqual(Fraction(1) + Fraction(1, 6 ** 3), Fraction(217, 216))

    def test_sb694_ball_coincidence_linearised_and_sharpness(self) -> None:
        # Simultaneous additive/multiplicative ball coincidence and valuation equivalence.
        def _check_ball(spec: Tuple[int, int, int, int]) -> None:
            p, m, k, u0 = spec
            mod = p ** m
            b_add = _add_padic_ball(p, m, k, u0)
            b_mul = _mul_padic_ball(p, m, k, u0)
            self.assertEqual(b_add, b_mul)
            self.assertEqual(len(b_add), p ** (m - k))
            self.assertEqual(_add_energy_mod(mod, b_add), len(b_add) ** 3)
            self.assertEqual(_mul_energy_mod(mod, b_add), len(b_add) ** 3)
            self.assertEqual(len(_add_sumset_mod(mod, b_add)), len(b_add))
            self.assertEqual(len(_mul_prodset_mod(mod, b_add)), len(b_add))
            ratio = _norm_add_energy_rand(p, m, b_add) / _norm_mul_energy_rand(p, m, b_add)
            self.assertEqual(ratio, Fraction(p, p - 1))
            units = coprime_mod_p(p, m)
            tuple(map(
                lambda xy: self.assertEqual(
                    (xy[0] - xy[1]) % (p ** k) == 0,
                    ((xy[0] * pow(xy[1], -1, mod)) - 1) % (p ** k) == 0,
                ),
                product(units, units),
            ))

        tuple(map(_check_ball, ((3, 2, 1, 2), (3, 3, 2, 5), (5, 2, 1, 3))))

        # Linearised regime (2k >= M): subset energy and doubling equality.
        lin_sub = frozenset((1, 10, 19))  # inside 1 + 9 Z/27Z (p=3, M=3, k=2)
        self.assertTrue(lin_sub.issubset(_add_padic_ball(3, 3, 2, 1)))
        self.assertEqual(_add_energy_mod(27, lin_sub), _mul_energy_mod(27, lin_sub))
        self.assertEqual(len(_add_sumset_mod(27, lin_sub)), len(_mul_prodset_mod(27, lin_sub)))
        self.assertEqual(
            _norm_add_energy_rand(3, 3, lin_sub) / _norm_mul_energy_rand(3, 3, lin_sub),
            Fraction(3, 2),
        )

        # Sharpness k = 0: {1, -1} mod odd N >= 3.
        tuple(map(
            lambda n: self.assertEqual(
                (
                    _add_energy_mod(n, frozenset((1, n - 1))),
                    _mul_energy_mod(n, frozenset((1, n - 1))),
                    len(_add_sumset_mod(n, frozenset((1, n - 1)))),
                    len(_mul_prodset_mod(n, frozenset((1, n - 1)))),
                ),
                (6, 8, 3, 2),
            ),
            (3, 5, 7, 9),
        ))

    def test_sb695_zero_closure_certified_collapse(self) -> None:
        certs = (
            (3, 4, 3, 7, 2),
            (3, 4, 4, 25, 5),
            (3, 4, 5, 25, 7),
            (3, 4, 6, 187, 11),
            (5, 8, 3, 11, 2),
        )

        def _check_cert(spec: Tuple[int, int, int, int, int]) -> None:
            p, k_max, b, i0, expected_steps = spec
            n_total = p ** (b - 2)
            steps, zfinal = _steps_to_univ(p, b, k_max, i0)
            self.assertEqual(steps, expected_steps)
            self.assertEqual(len(zfinal), n_total)
            alive = frozenset(range(1, p ** (b - 1), p)) - zfinal
            self.assertEqual(alive, frozenset())

        tuple(map(_check_cert, certs))

    def test_sb695_fixed_point_caps_and_sb682_dichotomy(self) -> None:
        # Normalised weight sums to p.
        tuple(map(
            lambda pkq: self.assertEqual(
                sum(map(lambda k: _trunc_weight(pkq[0], pkq[1], pkq[2], k), range(1, pkq[1] + 1)), Fraction(0)),
                Fraction(pkq[0]),
            ),
            ((3, 4, Fraction(1, 2)), (3, 4, Fraction(1, 4)), (5, 8, Fraction(1, 2)), (5, 10, Fraction(1, 2))),
        ))
        # Certified 1-branch rational fixed-point caps.
        self.assertEqual(pow(13, -1, 9), 7)
        self.assertEqual(_active_branches_mod_p2(3, 4, 7), frozenset(((0, 1),)))
        self.assertEqual(_trunc_weight(3, 4, Fraction(1, 2), 4), Fraction(1, 5))
        self.assertEqual(_trunc_weight(3, 4, Fraction(1, 4), 4), Fraction(3, 85))

        self.assertEqual(pow(216, -1, 25), 11)
        self.assertEqual(_active_branches_mod_p2(5, 8, 11), frozenset(((3, 1),)))
        self.assertEqual(_active_branches_mod_p2(5, 10, 11), frozenset(((3, 1),)))
        self.assertEqual(_trunc_weight(5, 8, Fraction(1, 2), 5), Fraction(8, 51))
        self.assertEqual(_trunc_weight(5, 10, Fraction(1, 2), 5), Fraction(160, 1023))

        # SB #682 K=5 folding (9/31) vs. DE-0523 pre-halving (6/31) dichotomy.
        half = Fraction(1, 2)
        self.assertEqual(_active_branches_mod_p2(3, 5, 7), frozenset(((0, 1), (1, 2))))
        self.assertEqual(_sb682_row_sum(3, 5, half, 7), Fraction(9, 31))
        self.assertEqual(_prehalving_row_sum(3, 5, half, 7), Fraction(6, 31))
        self.assertEqual(_sb682_row_sum(3, 6, half, 7), Fraction(2, 7))
        self.assertEqual(_prehalving_row_sum(3, 6, half, 7), Fraction(5, 21))
        self.assertEqual(_prehalving_row_sum(3, 5, half, 5), Fraction(15, 31))
        self.assertEqual(_active_branches_mod_p2(5, 12, 11), frozenset(((0, 2), (3, 1))))
        self.assertEqual(_sb682_row_sum(5, 12, half, 11), Fraction(43, 273))

        if HAS_SYMPY:
            p_s, q_s = sp.symbols("p q", positive=True)
            k_sum = sum(map(lambda i: p_s * (1 - q_s) * (q_s ** i) / (1 - q_s ** 4), range(4)))
            self.assertEqual(sp.simplify(k_sum - p_s), 0)

    def test_sb696_equipartition_carry_words_and_s7(self) -> None:
        # Universal p-adic sumset-avoidance #615 Re/Im equipartition with complex weights.
        def _check_equip(spec: Tuple[int, int, int, FrozenSet[int], Dict[int, complex]]) -> None:
            p, m, k, s_set, weights = spec
            mod = p ** m
            mod_k = p ** k
            self.assertTrue(_sumset_avoids_zero(mod_k, s_set))
            self.assertTrue(all(map(lambda u: u % mod_k in s_set, weights)))
            f_fn = lambda u: weights.get(u, 0j)
            r_prim = tuple(filter(lambda r: r % p != 0, range(mod)))
            r_dvd = tuple(filter(lambda r: r % p == 0, range(mod)))

            def _assert_band(band: Tuple[int, ...]) -> None:
                vals = tuple(map(lambda r: _dft_mod(mod, f_fn, r), band))
                re_sq = sum(map(lambda z: z.real * z.real, vals))
                im_sq = sum(map(lambda z: z.imag * z.imag, vals))
                cross = sum(map(lambda z: z.real * z.imag, vals))
                self.assertAlmostEqual(re_sq, im_sq, places=10)
                self.assertAlmostEqual(cross, 0.0, places=10)

            _assert_band(r_prim)
            _assert_band(r_dvd)
            _assert_band(tuple(range(mod)))

        _check_equip((2, 4, 2, frozenset((1,)), {1: 1 + 2j, 5: -0.5 + 1j, 13: 3 - 0.5j}))
        _check_equip((3, 3, 1, frozenset((1,)), {1: 2 - 1j, 4: 0.5 + 1.5j, 19: -1 + 2j}))

        # Exact LSB carry identities: XOR, +1 avalanche, and mod-4 locking.
        tuple(map(
            lambda lxc: self.assertEqual(
                ((lxc[1] ^ lxc[2] ^ ((lxc[1] + lxc[2]) % (1 << lxc[0]))) % (1 << lxc[0])),
                (2 * _carry_word_t(lxc[0], lxc[1], lxc[2])) % (1 << lxc[0]),
            ),
            product((2, 4, 5), (3, 7, 15, 22), (1, 5, 13)),
        ))
        tuple(map(
            lambda lx: self.assertEqual(
                _carry_word_t(lx[0], lx[1], 1),
                ((1 << _padic_val(2, lx[1] + 1)) - 1) % (1 << lx[0]),
            ),
            product((3, 5), range(1, 24)),
        ))
        tuple(map(
            lambda x: self.assertEqual(_carry_word_t(5, x, 1) % 4, 3),
            range(3, 32, 4),
        ))
        tuple(map(
            lambda xc: self.assertEqual(_ternary_carry_word_q(5, xc[0], xc[1]) % 4, 3),
            product(range(3, 20, 4), (1, 3, 5, 7)),
        ))

        # Refined S_L^{add} avoidance mod 8 and mod 16, plus sharpness at c = 13.
        tuple(map(lambda x: self.assertEqual(_s_add_word(5, x, 1) % 8, 6), range(3, 32, 4)))
        tuple(map(lambda x: self.assertIn(_s_add_word(5, x, 5) % 16, (10, 14)), range(3, 32, 4)))
        c13_vals = frozenset(map(lambda u: _s_add_word(4, u, 13) % 16, (3, 7, 11, 15)))
        self.assertEqual(c13_vals, frozenset((2, 6, 10, 14)))

        # Exact 19-element S_7 ballot prefix-8 set avoids 0 in S_7 + S_7 mod 128.
        self.assertEqual(len(_S7_BALLOT_PREFIX8), 19)
        self.assertTrue(_sumset_avoids_zero(128, _S7_BALLOT_PREFIX8))

        # Sharpness witness: S = {1, 3} mod 4, f = 1_{u=1} + 1_{u=7} on ZMod 8 -> 8 > 0.
        self.assertFalse(_sumset_avoids_zero(4, frozenset((1, 3))))
        f_sharp = lambda u: 1 + 0j if u in (1, 7) else 0j
        sharp_vals = tuple(map(lambda r: _dft_mod(8, f_sharp, r), (1, 3, 5, 7)))
        self.assertAlmostEqual(sum(map(lambda z: z.real * z.real, sharp_vals)), 8.0, places=10)
        self.assertAlmostEqual(sum(map(lambda z: z.imag * z.imag, sharp_vals)), 0.0, places=10)

    def test_sb694_696_ast_hygiene_no_loops_comps_and_apaf(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertLess(len(src.splitlines()), 450)
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        tree = ast.parse(src, filename=str(_SELF_PATH))
        nodes = tuple(ast.walk(tree))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, ast.ClassDef) and n.name.endswith("Analyzer"), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, ast.Import) and any(map(lambda a: a.name == "mpmath", n.names)), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, ast.ImportFrom) and n.module == "mpmath", nodes)), ())


# APAF Bioinformatics | test_disjoint_trunc_energy_and_sumset_models.py | Approved | 2026-12-27
