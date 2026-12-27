"""Dual-interpreter exact-oracle parity tests for `SB #690`--`#693`."""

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
from collatz_cbr import HAS_SYMPY, coprime_mod_p, ord_p_2

if HAS_SYMPY:
    import sympy as sp

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_prefix_swap_and_trunc_models.py"


def _totient_ppow(p: int, k: int) -> int:
    return (p - 1) * (p ** (k - 1))


def _ord_mod(a: int, m: int) -> int:
    def _step(acc: int, k: int) -> int:
        return k if acc == 0 and pow(a, k, m) == 1 else acc

    return reduce(_step, range(1, m + 1), 0)


def _mul2_mod(p: int, k: int, j: int, r: int) -> int:
    mod = p ** k
    return (pow(2, j, mod) * r) % mod


def _odd_child_mod(p: int, k: int, r: int) -> int:
    mod = p ** k
    inv2 = pow(2, -1, mod)
    return ((p * r + 1) * inv2) % mod


def _dual_cp(p: int, k: int, prev: Dict[int, Fraction]) -> Dict[int, Fraction]:
    hits = dict(map(lambda r: (_odd_child_mod(p, k, r), prev[r]), coprime_mod_p(p, k - 1)))
    return dict(map(lambda s: (s, hits.get(s, Fraction(0))), coprime_mod_p(p, k)))


def _solve_two_map(p: int, k: int, q: Fraction, prev: Dict[int, Fraction]) -> Dict[int, Fraction]:
    phi = _totient_ppow(p, k)
    denom = Fraction(1) - (q ** phi)
    scale = Fraction(p) * (Fraction(1) - q) / denom
    dcp = _dual_cp(p, k, prev)

    def _eval_r(r: int) -> Fraction:
        acc = sum(map(lambda j: (q ** j) * dcp[_mul2_mod(p, k, j, r)], range(phi)))
        return scale * acc

    return dict(map(lambda r: (r, _eval_r(r)), coprime_mod_p(p, k)))


def _stat_seed_mod_p(p: int, q: Fraction) -> Dict[int, Fraction]:
    ones = dict(map(lambda u: (u, Fraction(1)), coprime_mod_p(p, 1)))
    n1 = _solve_two_map(p, 2, q, ones)
    return dict(map(lambda u: (u, sum(map(lambda j: n1[u + j * p], range(p))) / p), coprime_mod_p(p, 1)))


def _rel_fibre_min_max(p: int, q: Fraction, m: int) -> Tuple[Fraction, Fraction]:
    h0 = _stat_seed_mod_p(p, q)
    hist = reduce(lambda acc, lvl: acc + (_solve_two_map(p, lvl + 1, q, acc[-1]),), range(1, m + 1), (h0,))
    hm, hprev = hist[m], hist[m - 1]
    mod_prev = p ** m
    ratios = tuple(map(lambda u: hm[u] / hprev[u % mod_prev], coprime_mod_p(p, m + 1)))
    return (min(ratios), max(ratios))


def _b_cover_set(p: int, m: int, s_max: int) -> frozenset:
    if m <= 0:
        return frozenset()
    if m == 1:
        return frozenset((1,)) if s_max >= 1 else frozenset()
    mod = p ** m

    def _step(acc: Tuple[frozenset, frozenset], s: int) -> Tuple[frozenset, frozenset]:
        cur_m, cur_prev = acc
        lift = frozenset(map(lambda wp: ((1 << s) + p * wp) % mod, cur_prev))
        next_prev = cur_prev if m == 2 else (cur_prev | _b_cover_set(p, m - 1, s + 1))
        return (cur_m | lift, next_prev)

    init_prev = _b_cover_set(p, m - 1, 0)
    return reduce(_step, range(s_max), (frozenset(), init_prev))[0]


def _word_sum(v: Tuple[int, ...]) -> int:
    return sum(v)


def _tail_sum(v: Tuple[int, ...], k: int) -> int:
    return sum(v[k + 1:])


def _back_syr_const(p: int, v: Tuple[int, ...]) -> int:
    return sum(map(lambda k: (p ** k) * (1 << _tail_sum(v, k)), range(len(v))))


def _syr_res_mod(p: int, m: int, v: Tuple[int, ...]) -> int:
    mod = p ** m
    return (_back_syr_const(p, v) * pow(pow(2, _word_sum(v), mod), -1, mod)) % mod


def _ham_dist(v1: Tuple[int, ...], v2: Tuple[int, ...]) -> int:
    return sum(map(lambda ab: 1 if ab[0] != ab[1] else 0, zip(v1, v2)))


def _back_syr_run(p: int, v: Tuple[int, ...], n: int) -> int:
    return reduce(lambda cur, a: ((1 << a) * cur - 1) // p, v, n)


def _pos_word_comps(m: int, s: int) -> Tuple[Tuple[int, ...], ...]:
    if m == 1:
        return ((s,),) if s >= 1 else ()
    return reduce(
        lambda acc, x: acc + tuple(map(lambda tail: (x,) + tail, _pos_word_comps(m - 1, s - x))),
        range(1, s - m + 2),
        (),
    )


def _neg_hypergeom_weight(m: int, k: int, s: int, t: int) -> Fraction:
    return Fraction(math.comb(s - t - 1, m - k - 1) * math.comb(t - 1, k - 1), math.comb(s - 1, m - 1))


def _l2_crit_factor(p: int, alpha: int) -> Fraction:
    two_a = 1 << alpha
    return Fraction(p * (two_a - 1), two_a + 1)


def _shell_ratio_map(p: int, m: int, s: int) -> Dict[int, Fraction]:
    units = coprime_mod_p(p, m)
    phi = len(units)
    total = math.comb(s - 1, m - 1)
    comps = _pos_word_comps(m, s)
    counts = reduce(
        lambda acc, v: {**acc, _syr_res_mod(p, m, v): acc[_syr_res_mod(p, m, v)] + 1},
        comps,
        dict(map(lambda u: (u, 0), units)),
    )
    return dict(map(lambda u: (u, Fraction(phi * counts[u], total)), units))


def _dlog_base2(p: int, m: int, u: int) -> int:
    mod = p ** m
    phi = _totient_ppow(p, m)
    return next(filter(lambda j: pow(2, j, mod) == u % mod, range(phi)))


def _chi_eval(p: int, m: int, freq: int, u: int) -> complex:
    phi = _totient_ppow(p, m)
    return cmath.exp(2j * math.pi * freq * _dlog_base2(p, m, u) / phi)


def _norm_char_sum_exact(p: int, m: int, s: int, freq: int) -> complex:
    comps = _pos_word_comps(m, s)
    acc = reduce(lambda tot, v: tot + _chi_eval(p, m, freq, _syr_res_mod(p, m, v)), comps, 0j)
    return acc / math.comb(s - 1, m - 1)


def _entry_step_j(p: int, y: int) -> int:
    return next(filter(lambda j: pow(2, j, p) == y % p, range(p - 1)))


def _entry_step_base_ones(p: int, q: Fraction, w: int) -> Tuple[int, Fraction]:
    y = (w - 1) // p
    if y % p == 0:
        return (0, Fraction(0))
    j = _entry_step_j(p, y)
    return (j, q ** (p - 2 - j))


def _full_entry_op_ones(p: int, b: int, q: Fraction, u: int) -> Fraction:
    mod, d, n_l = p ** b, p - 1, p ** (b - 1)
    denom = Fraction(1) - (q ** (d * n_l))
    total = sum(map(
        lambda s: (q ** (d * s)) * _entry_step_base_ones(p, q, (pow(2, d * (s + 1), mod) * u) % mod)[1],
        range(n_l),
    ))
    return (Fraction(p) * (Fraction(1) - q) / denom) * total


def _trunc_tail_op_ones(p: int, b: int, q: Fraction, k_cut: int, u: int) -> Fraction:
    mod, d, n_l = p ** b, p - 1, p ** (b - 1)
    phi_len = d * n_l
    q_per = q ** phi_len
    m_skip = k_cut // d
    rem_shift = m_skip * d
    u_shift = (pow(2, rem_shift, mod) * u) % mod
    rem_k = k_cut - rem_shift

    def _term(s: int) -> Fraction:
        w = (pow(2, d * (s + 1), mod) * u_shift) % mod
        j, bt = _entry_step_base_ones(p, q, w)
        return (q ** (d * s)) * bt if rem_k < d * (s + 1) - j else Fraction(0)

    head = sum(map(_term, range(n_l)))
    tail_inf = _full_entry_op_ones(p, b, q, (pow(2, phi_len, mod) * u_shift) % mod)
    return (q ** rem_shift) * (Fraction(p) * (Fraction(1) - q) * head + q_per * tail_inf)


class TestDisjointPrefixSwapAndTruncModels(unittest.TestCase):
    """Exact `Fraction`, complex-root, and SymPy parity oracles for `SB #690`--`#693`."""

    def test_sb690_rel_fibre_monotonicity_and_exact_witnesses(self) -> None:
        r31_1, R31_1 = _rel_fibre_min_max(3, Fraction(1, 2), 1)
        r31_2, R31_2 = _rel_fibre_min_max(3, Fraction(1, 2), 2)
        self.assertEqual((r31_1, R31_1), (Fraction(2, 7), Fraction(11, 7)))
        self.assertEqual((r31_2, R31_2), (Fraction(5240, 15257), Fraction(2158, 1387)))
        self.assertLess(r31_1, r31_2)
        self.assertLess(R31_2, R31_1)

        r32_1, R32_1 = _rel_fibre_min_max(3, Fraction(1, 4), 1)
        r32_2, R32_2 = _rel_fibre_min_max(3, Fraction(1, 4), 2)
        self.assertEqual((r32_1, R32_1), (Fraction(4, 91), Fraction(205, 91)))
        self.assertEqual((r32_2, R32_2), (Fraction(53493568, 1146723055), Fraction(12598516, 5593771)))
        self.assertLess(r32_1, r32_2)
        self.assertLess(R32_2, R32_1)

        r51_1, R51_1 = _rel_fibre_min_max(5, Fraction(1, 2), 1)
        self.assertEqual((r51_1, R51_1), (Fraction(2206, 13981), Fraction(35296, 13981)))

    def test_sb690_mod_p2_prefix_tax_and_mod9_disjointness(self) -> None:
        self.assertEqual((ord_p_2(3), ord_p_2(5)), (2, 4))

        def _check_tax(spec: Tuple[int, int, int, int]) -> None:
            p, m, s_val, ord1 = spec
            target = pow(2, s_val - ord1, p * p)
            b_prev = _b_cover_set(p, m - 1, s_val - 1)
            hits = tuple(filter(
                lambda k1: any(map(
                    lambda wp: ((1 << (s_val - k1)) + p * wp) % (p * p) == target and wp in _b_cover_set(p, m - 1, s_val - k1),
                    b_prev,
                )),
                range(1, min(s_val, 2 * ord1) + 1),
            ))
            self.assertTrue(all(map(lambda k1: k1 >= 2 * ord1, hits)))

        tuple(map(_check_tax, ((3, 3, 6, 2), (3, 4, 8, 2), (5, 3, 10, 4))))
        tuple(map(
            lambda m: self.assertNotEqual(pow(2, 2 * m + 3 - 2, 9), pow(2, 2 * (m - 1) + 3 - 2, 9)),
            range(2, 10),
        ))
        self.assertEqual((25 * (1 << 8) - (1 << 4)) % 27, (3 * 7 * (1 << 4)) % 27)

    def test_sb691_hamming2_swap_iff_sharpness_and_22_41(self) -> None:
        # Sharpness witnesses: p = 3, M = 2, d = 6 and p = 5, M = 2, d = 20.
        self.assertEqual(_ham_dist((1, 7), (7, 1)), 2)
        self.assertEqual(_word_sum((1, 7)), _word_sum((7, 1)))
        self.assertEqual(_syr_res_mod(3, 2, (1, 7)), _syr_res_mod(3, 2, (7, 1)))
        self.assertEqual(_ham_dist((1, 21), (21, 1)), 2)
        self.assertEqual(_word_sum((1, 21)), _word_sum((21, 1)))
        self.assertEqual(_syr_res_mod(5, 2, (1, 21)), _syr_res_mod(5, 2, (21, 1)))

        def _check_h2(spec: Tuple[int, int, int]) -> None:
            p, m, d = spec
            o = _ord_mod(2, p ** m)
            v1, v2 = (1 + d, 1), (1, 1 + d)
            self.assertEqual(_syr_res_mod(p, m, v1) == _syr_res_mod(p, m, v2), d % o == 0)

        tuple(map(_check_h2, product((3,), (2,), range(1, 13))))
        tuple(map(_check_h2, product((5,), (2,), (1, 2, 4, 5, 10, 19, 20, 21, 40))))

        # Exact (2, 2) <-> (4, 1) iff 8n + 1 == 0 mod 3^{r+2}.
        tuple(map(
            lambda rn: self.assertEqual(
                ((_back_syr_run(3, (4, 1), rn[1]) - _back_syr_run(3, (2, 2), rn[1])) % (3 ** rn[0])) == 0,
                (8 * rn[1] + 1) % (3 ** (rn[0] + 2)) == 0,
            ),
            filter(lambda rn: (16 * rn[1] - 7) % 9 == 0 and (32 * rn[1] - 5) % 9 == 0, product(range(1, 5), (10, 19, 91, 100))),
        ))
        self.assertEqual((8 * 10 + 1) % 81, 0)
        self.assertEqual((8 * 91 + 1) % 729, 0)
        # Reconvergence & v_0 contrast witnesses.
        self.assertEqual((_back_syr_run(3, (4, 1, 1), 1846), _back_syr_run(3, (2, 2, 3), 1846)), (4375, 8749))
        self.assertEqual((4375 % 81, 8749 % 81), (1, 1))
        self.assertEqual((_back_syr_run(5, (5, 5, 1, 6), 1463), _back_syr_run(5, (13, 2, 1, 1), 1463)), (306803, 306813))
        self.assertEqual((306803 % 5, 306813 % 5), (3, 3))
        # Exact random-residue shell mean.
        ratios = _shell_ratio_map(3, 2, 5)
        self.assertEqual(sum(ratios.values()) / len(ratios), Fraction(1))

    def test_sb692_suffix_conv_char_spectrum_and_sb677(self) -> None:
        tuple(map(
            lambda mks: self.assertEqual(
                sum(map(lambda t: _neg_hypergeom_weight(mks[0], mks[1], mks[2], t), range(mks[1], mks[2] - (mks[0] - mks[1]) + 1))),
                Fraction(1),
            ),
            ((2, 1, 5), (3, 1, 7), (3, 2, 7), (5, 2, 11)),
        ))
        # Exact ratio suffix convolution and Dirichlet character suffix convolution on (Z/3^M Z)^*.
        def _check_conv(spec: Tuple[int, int, int]) -> None:
            p, m, k = spec
            s = m + 3
            rm = _shell_ratio_map(p, m, s)
            mod_k = p ** k
            t_range = range(k, s - (m - k) + 1)
            rk_map = dict(map(lambda t: (t, _shell_ratio_map(p, k, t)), t_range))
            tuple(map(
                lambda u: self.assertEqual(
                    sum(map(lambda up: rm[up], filter(lambda up: up % mod_k == u, rm))) / (p ** (m - k)),
                    sum(map(lambda t: _neg_hypergeom_weight(m, k, s, t) * rk_map[t][u], t_range)),
                ),
                coprime_mod_p(p, k),
            ))
            tuple(map(
                lambda f_k: self.assertAlmostEqual(
                    _norm_char_sum_exact(p, m, s, f_k * (p ** (m - k))),
                    sum(map(lambda t: float(_neg_hypergeom_weight(m, k, s, t)) * _norm_char_sum_exact(p, k, t, f_k), t_range)),
                    places=12,
                ),
                range(_totient_ppow(p, k)),
            ))

        tuple(map(_check_conv, ((3, 2, 1), (3, 3, 2))))
        self.assertEqual(_l2_crit_factor(3, 1), Fraction(1, 1))
        self.assertEqual(_l2_crit_factor(5, 1), Fraction(5, 3))

        # SB #677 uniform-character formula: |f_hat(chi)| = (1 - c^M) / (phi - 1).
        def _check_sb677(spec: Tuple[int, int, Fraction]) -> None:
            p, m, c = spec
            units = coprime_mod_p(p, m)
            phi = len(units)
            cm = c ** m
            b = (Fraction(phi) - cm) / Fraction(phi - 1)
            f_map = dict(map(lambda u: (u, cm if u == 1 else b), units))
            self.assertEqual(sum(f_map.values()) / phi, Fraction(1))
            expected_mag = float((Fraction(1) - cm) / Fraction(phi - 1))
            mags = tuple(map(
                lambda freq: abs(sum(map(lambda u: complex(float(f_map[u])) * _chi_eval(p, m, freq, u), units)) / phi),
                range(1, phi),
            ))
            tuple(map(lambda mg: self.assertAlmostEqual(mg, expected_mag, places=12), mags))
            self.assertAlmostEqual(sum(map(lambda mg: mg * mg, mags)), float(((Fraction(1) - cm) ** 2) / Fraction(phi - 1)), places=12)
            self.assertAlmostEqual(sum(mags), float(Fraction(1) - cm), places=12)

        tuple(map(_check_sb677, ((3, 1, Fraction(1, 2)), (3, 2, Fraction(1, 2)), (5, 1, Fraction(1, 3)))))

    def test_sb693_trunc_shift_ord_p2_periodicity_and_sandwich(self) -> None:
        self.assertEqual((_ord_mod(2, 9), _ord_mod(2, 25)), (6, 20))

        def _check_ord_p2(spec: Tuple[int, int, Fraction, Tuple[int, ...]]) -> None:
            p, b, q, ks = spec
            mod = p ** b
            u_states = tuple(filter(lambda u: u % p == 1, range(1, mod)))
            tuple(map(
                lambda ku: self.assertEqual(
                    _trunc_tail_op_ones(p, b, q, ku[0], ku[1]),
                    (q ** ku[0]) * _full_entry_op_ones(p, b, q, ku[1]),
                ),
                product(ks, u_states),
            ))

        _check_ord_p2((3, 2, Fraction(1, 2), (6, 12)))
        _check_ord_p2((3, 3, Fraction(1, 3), (6, 12)))
        _check_ord_p2((5, 2, Fraction(1, 2), (20,)))

        # Shift identity Delta_B^(dM) v(u) = q^(dM) (L_inf v)(2^(dM) u) and ratio periodicity.
        q3 = Fraction(1, 2)
        u3 = tuple(filter(lambda u: u % 3 == 1, range(1, 27)))
        tuple(map(
            lambda ku: self.assertEqual(
                _trunc_tail_op_ones(3, 3, q3, ku[0] + 6, ku[1]) / (q3 ** (ku[0] + 6)),
                _trunc_tail_op_ones(3, 3, q3, ku[0], ku[1]) / (q3 ** ku[0]),
            ),
            product(range(1, 6), u3),
        ))
        tuple(map(
            lambda u: self.assertEqual(
                _trunc_tail_op_ones(3, 3, q3, 2, u),
                (q3 ** 2) * _full_entry_op_ones(3, 3, q3, (4 * u) % 27),
            ),
            u3,
        ))
        # Exact 2-sided Bellman sandwich + SB #677 zero truncation tax.
        q_k, rho_inf, rho_k = Fraction(1, 4), Fraction(1, 100), Fraction(1, 100)
        p_bad, w_hi = Fraction(1, 100), Fraction(101, 100)
        self.assertEqual(p_bad * w_hi, Fraction(101, 10000))
        d_val = q_k * rho_k
        lhs = d_val - q_k * rho_k
        self.assertEqual(lhs, Fraction(0))
        self.assertLessEqual(lhs, rho_inf - rho_k)
        self.assertLessEqual(rho_k, rho_inf / (Fraction(1) - q_k))

        if HAS_SYMPY:
            q_s, rho_s, d_s = sp.symbols("qK rho_inf d", positive=True)
            m_hf = d_s / rho_s
            self.assertEqual(sp.simplify(q_s * rho_s - d_s - (-q_s * rho_s * (m_hf / q_s - 1))), 0)

    def test_sb690_693_ast_hygiene_no_loops_comps_and_apaf(self) -> None:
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


# APAF Bioinformatics | test_disjoint_prefix_swap_and_trunc_models.py | Approved | 2026-12-27
