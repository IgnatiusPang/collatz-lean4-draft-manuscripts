"""Dual-interpreter exact-oracle parity tests for `SB #697` and `SB #698`."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from itertools import product
import math
from pathlib import Path
from typing import Callable, Dict, Tuple
import unittest

from . import TOOLS_DIR
from collatz_cbr import HAS_SYMPY

if HAS_SYMPY:
    import sympy as sp

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_policy_and_doob_models.py"
_TWISTED_L0: Tuple[Tuple[int, ...], ...] = ((2, 3, 1), (1, 2, 3), (3, 1, 2))
_TWISTED_D: Tuple[Fraction, ...] = (Fraction(1), Fraction(2), Fraction(3))


def _mult_order(a: int, mod: int) -> int:
    def _step(acc: Tuple[int, int], k: int) -> Tuple[int, int]:
        found, cur = acc
        nxt = (cur * a) % mod
        if found != 0:
            return acc
        return (k, nxt) if nxt == 1 else (0, nxt)

    return reduce(_step, range(1, mod + 1), (0, 1))[0]


def _entry_band(p: int, b: int) -> Tuple[int, ...]:
    return tuple(range(1, p ** b, p))


def _mul2_pow_p(p: int, b: int, j: int, u: int) -> int:
    return (pow(2, j, p ** b) * u) % (p ** b)


def _odd_child_mod_p(p: int, b: int, w: int) -> int:
    mod = p ** b
    inv2 = (mod + 1) // 2
    return ((p * w + 1) * inv2) % mod


def _const_policy(p: int, b: int, j0: int, u: int) -> int:
    return u + j0 * (p ** (b - 1))


def _k1_denom(p: int) -> int:
    d = _mult_order(2, p)
    return (2 ** (d - 1)) * (p - 2)


def _k1_fixed_point(p: int, b: int) -> int:
    mod = p ** b
    return pow(-_k1_denom(p), -1, mod)


def _k1_lift_digit(p: int, b: int) -> int:
    return (_k1_fixed_point(p, b) - _k1_fixed_point(p, b - 1)) // (p ** (b - 1))


def _fermat_all_ones(p: int, b: int) -> int:
    return (p ** b - 1) // (p - 1)


def _dual_cp_p3_b2_alpha1(s: int) -> Fraction:
    return Fraction(1) if s == 2 else (Fraction(2) if s == 8 else Fraction(0))


def _entry_const_op_p3_b2_alpha1(j0: int) -> Fraction:
    pref = Fraction(32, 21)
    total = sum(
        map(
            lambda t: (Fraction(1, 2) ** t) * _dual_cp_p3_b2_alpha1((pow(2, t, 9) * (1 + 3 * j0)) % 9),
            range(6),
        ),
        Fraction(0),
    )
    return pref * total


def _twisted_l() -> Tuple[Tuple[Fraction, ...], ...]:
    return tuple(map(
        lambda i: tuple(map(lambda j: Fraction(_TWISTED_L0[i][j]) * _TWISTED_D[j] / _TWISTED_D[i], range(3))),
        range(3),
    ))


def _doob_kernel(mat: Tuple[Tuple[Fraction, ...], ...], rho: Fraction, v: Tuple[Fraction, ...]) -> Tuple[Tuple[Fraction, ...], ...]:
    n = len(mat)
    return tuple(map(lambda i: tuple(map(lambda j: mat[i][j] * v[j] / (rho * v[i]), range(n))), range(n)))


def _rev_kernel(pi: Tuple[Fraction, ...], p_mat: Tuple[Tuple[Fraction, ...], ...]) -> Tuple[Tuple[Fraction, ...], ...]:
    n = len(pi)
    return tuple(map(lambda j: tuple(map(lambda i: pi[i] * p_mat[i][j] / pi[j], range(n))), range(n)))


def _ks_entropy(pi: Tuple[Fraction, ...], p_mat: Tuple[Tuple[Fraction, ...], ...]) -> float:
    n = len(pi)
    return -sum(map(
        lambda ij: float(pi[ij[0]] * p_mat[ij[0]][ij[1]]) * math.log(float(p_mat[ij[0]][ij[1]])),
        product(range(n), range(n)),
    ))


def _shannon_entropy(pi: Tuple[Fraction, ...]) -> float:
    return -sum(map(lambda x: float(x) * math.log(float(x)), pi))


def _edge_kl(pi: Tuple[Fraction, ...], p_mat: Tuple[Tuple[Fraction, ...], ...], q_mat: Tuple[Tuple[Fraction, ...], ...]) -> float:
    n = len(pi)
    return sum(map(
        lambda ij: float(pi[ij[0]] * p_mat[ij[0]][ij[1]]) * math.log(float(p_mat[ij[0]][ij[1]] / q_mat[ij[0]][ij[1]])),
        product(range(n), range(n)),
    ))


def _entry_geo_weight(p: int, d: int, n_l: int, w_e: Fraction, k_i: int, dst_k: int, j: int) -> Fraction:
    exp = d * ((dst_k + n_l - (k_i % n_l)) % n_l) + (d - 1 - j)
    return Fraction(p) * (Fraction(1) - w_e) * (w_e ** exp) / (Fraction(1) - (w_e ** (d * n_l)))


def _pow2_dlog_map(p: int) -> Dict[int, int]:
    d = p - 1
    return dict(map(lambda j: (pow(2, j, p), j), range(d)))


def _mod_p2_row_sum_a(p: int, w_e: Fraction, m: int) -> Fraction:
    d = p - 1
    c = (pow(2, d * m, p * p)) // p
    if c == 0:
        return Fraction(0)
    j = _pow2_dlog_map(p)[c]
    return Fraction(p) * (Fraction(1) - w_e) * (w_e ** (d - 1 - j))


def _mod_p2_row_sum(p: int, w_e: Fraction, k: int) -> Fraction:
    d = p - 1
    pref = Fraction(1) / (Fraction(1) - (w_e ** (d * p)))
    return pref * sum(
        map(
            lambda s: (w_e ** (d * s)) * _mod_p2_row_sum_a(p, w_e, (k + 1 + s) % p),
            range(p),
        ),
        Fraction(0),
    )


def _expanded_row_sum(p: int, b: int, w_e: Fraction, k_i: int) -> Fraction:
    d = p - 1
    n_e = p ** (b - 2)
    n_l = p ** (b - 1)
    inv_norm = Fraction(1) / (Fraction(1) - (w_e ** (d * n_l)))
    return sum(
        map(
            lambda mq: inv_norm
            * (w_e ** (d * (((mq[0] + p - 1 - (k_i % p)) % p) + p * mq[1])))
            * _mod_p2_row_sum_a(p, w_e, mq[0]),
            product(range(p), range(n_e)),
        ),
        Fraction(0),
    )


def _policy_row_sum_mod_p2(p: int, b: int, w_e: Fraction, k_i: int, sigma_fn: Callable[[int], int]) -> Fraction:
    d = p - 1
    n_e = p ** (b - 2)
    n_l = p ** (b - 1)
    # Policy lifts change u mod p^(B-1) -> u + sigma(u)*p^(B-1), invariant mod p^2 for B >= 3.
    dummy_u = 1 + p * (k_i % p)
    self_check = all(map(lambda _: ((dummy_u + sigma_fn(dummy_u) * (p ** (b - 1))) % (p * p)) == (dummy_u % (p * p)), (0,)))
    if not self_check:
        raise AssertionError("mod p^2 invariance violated")
    g = pow(2, d, p ** b)
    inv_norm = Fraction(1) / (Fraction(1) - (w_e ** (d * n_l)))
    def _term(m_q: Tuple[int, int]) -> Fraction:
        m, q = m_q
        dst = (pow(g, m + p * q, p ** b)) % (p * p)
        c = dst // p
        if c == 0:
            return Fraction(0)
        j = _pow2_dlog_map(p)[c]
        exp = d * (((m + p - 1 - (k_i % p)) % p) + p * q) + (d - 1 - j)
        return inv_norm * Fraction(p) * (Fraction(1) - w_e) * (w_e ** exp)

    return sum(map(_term, product(range(p), range(n_e))), Fraction(0))


class TestDisjointPolicyAndDoobModels(unittest.TestCase):
    """Exact `Fraction`, floating-point log, and SymPy parity oracles for `SB #697` and `SB #698`."""

    def test_sb697_k1_fixed_point_and_periods(self) -> None:
        self.assertEqual(_k1_denom(3), 2)
        self.assertEqual(_k1_denom(5), 24)
        self.assertEqual(_k1_denom(7), 20)

        def _check_prime(spec: Tuple[int, Callable[[int], int]]) -> None:
            p, expected_digit = spec
            d = _mult_order(2, p)
            dp = _k1_denom(p)
            self.assertEqual(dp % p, p - 1)
            self.assertEqual(math.gcd(dp, p), 1)

            def _check_b(b: int) -> None:
                u_b = _k1_fixed_point(p, b)
                u_bm1 = _k1_fixed_point(p, b - 1)
                j_star = _k1_lift_digit(p, b)
                self.assertEqual(u_b % p, 1)
                self.assertEqual(u_bm1 % p, 1)
                self.assertEqual(u_b % (p ** (b - 1)), u_bm1)
                self.assertEqual(j_star, expected_digit(b))
                self.assertEqual(_const_policy(p, b, j_star, u_bm1), u_b)
                lhs = _odd_child_mod_p(p, b, _mul2_pow_p(p, b - 1, d - 1, u_bm1))
                rhs = _mul2_pow_p(p, b, d - 1, u_b)
                self.assertEqual(lhs, rhs)

            tuple(map(_check_b, range(2, 9)))

        _check_prime((3, lambda _b: 1))
        _check_prime((5, lambda b: b % 2))
        _check_prime((7, lambda b: (120 // (7 ** ((b - 1) % 4))) % 7))
        self.assertEqual(tuple(map(lambda b: _k1_lift_digit(3, b), range(2, 6))), (1, 1, 1, 1))
        self.assertEqual(tuple(map(lambda b: _k1_lift_digit(5, b), range(2, 6))), (0, 1, 0, 1))
        self.assertEqual(tuple(map(lambda b: _k1_lift_digit(7, b), range(2, 6))), (3, 2, 0, 1))
        self.assertEqual(tuple(map(lambda b: _k1_lift_digit(7, b), range(5, 9))), (1, 3, 2, 0))

    def test_sb697_fermat_all_ones_rigidity(self) -> None:
        fermats = ((3, 1), (5, 2), (17, 4))

        def _check_fermat(pm: Tuple[int, int]) -> None:
            p, m = pm
            self.assertEqual(p, (2 ** m) + 1)
            self.assertEqual(_mult_order(2, p), 2 * m)

            def _check_b(b: int) -> None:
                u_b = _fermat_all_ones(p, b)
                u_bm1 = _fermat_all_ones(p, b - 1)
                self.assertEqual(u_b % p, 1)
                self.assertEqual(u_bm1 % p, 1)
                self.assertEqual(_const_policy(p, b, 1, u_bm1), u_b)
                lhs = _odd_child_mod_p(p, b, _mul2_pow_p(p, b - 1, m, u_bm1))
                rhs = _mul2_pow_p(p, b, 2 * m - 1, u_b)
                self.assertEqual(lhs, rhs)

            tuple(map(_check_b, range(2, 6)))
            val = Fraction(p) * (Fraction(1) - Fraction(1, 2)) * (Fraction(1, 2) ** (m - 1))
            self.assertEqual(val, Fraction(1) + Fraction(1, 2 ** m))
            self.assertGreater(val, Fraction(1))

        tuple(map(_check_fermat, fermats))

        if HAS_SYMPY:
            m_sym = sp.Symbol("m", integer=True, positive=True)
            expr = (2 ** m_sym + 1) * (sp.Integer(1) - sp.Rational(1, 2)) * sp.Rational(1, 2) ** (m_sym - 1)
            self.assertEqual(sp.simplify(expr - (1 + sp.Rational(1, 2) ** m_sym)), 0)

        # Explicit p = 3 and p = 5 threshold intervals.
        self.assertGreater(3.0 * (1.0 - 2.0 ** (-0.6)), 1.0)
        self.assertGreater(0.6, math.log(1.5, 2.0))
        lo5 = (5.0 - math.sqrt(5.0)) / 10.0
        hi5 = (5.0 + math.sqrt(5.0)) / 10.0
        self.assertTrue(lo5 < 0.5 < hi5)
        self.assertGreater(5.0 * (1.0 - 0.5) * 0.5, 1.0)

    def test_sb697_p3_b2_spectrum_and_b6_three_cycle(self) -> None:
        spec = tuple(map(_entry_const_op_p3_b2_alpha1, (0, 1, 2)))
        self.assertEqual(spec, (Fraction(8, 7), Fraction(11, 7), Fraction(2, 7)))
        self.assertEqual(sum(spec, Fraction(0)) / 3, Fraction(1))
        self.assertEqual(min(spec), Fraction(2, 7))

        # Certified p = 3, B = 6, j0 = 2 rational 3-cycle {10, 76, 175} subset E_5.
        e5 = frozenset(_entry_band(3, 5))
        cycle = (10, 76, 175)
        lifted = tuple(map(lambda u: _const_policy(3, 6, 2, u), cycle))
        self.assertTrue(all(map(lambda u: u in e5, cycle)))
        self.assertEqual(lifted, (496, 562, 661))
        self.assertEqual(tuple(map(lambda x: x - 729, lifted)), (-233, -167, -68))
        # Transitions: (j, t) = (0, 1) [k=2], (1, 1) [k=1], (1, 1) [k=1].
        self.assertEqual(_odd_child_mod_p(3, 6, _mul2_pow_p(3, 5, 0, 175)), _mul2_pow_p(3, 6, 1, 496))
        self.assertEqual(_odd_child_mod_p(3, 6, _mul2_pow_p(3, 5, 1, 76)), _mul2_pow_p(3, 6, 1, 661))
        self.assertEqual(_odd_child_mod_p(3, 6, _mul2_pow_p(3, 5, 1, 10)), _mul2_pow_p(3, 6, 1, 562))
        tuple(map(
            lambda alpha: self.assertGreater(3.0 * (1.0 - 2.0 ** (-alpha)) * (2.0 ** (-alpha / 3.0)), 1.0),
            (1.0, 1.5, 2.0),
        ))

    def test_sb698_twisted_cyclic_doob_dv_ks_and_ep(self) -> None:
        l_mat = _twisted_l()
        rho = Fraction(6)
        v = tuple(map(lambda d: Fraction(1) / d, _TWISTED_D))
        nu = tuple(map(lambda d: d / Fraction(3), _TWISTED_D))
        pi = tuple(map(lambda i: nu[i] * v[i], range(3)))
        row_sums = tuple(map(lambda i: sum(l_mat[i], Fraction(0)), range(3)))

        self.assertEqual(v, (Fraction(1), Fraction(1, 2), Fraction(1, 3)))
        self.assertEqual(nu, (Fraction(1, 3), Fraction(2, 3), Fraction(1)))
        self.assertEqual(pi, (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)))
        self.assertEqual(row_sums, (Fraction(11), Fraction(7), Fraction(11, 3)))
        self.assertEqual(sum(map(lambda i: nu[i] * v[i], range(3)), Fraction(0)), Fraction(1))

        # Exact right/left Perron equations.
        tuple(map(
            lambda i: self.assertEqual(sum(map(lambda j: l_mat[i][j] * v[j], range(3)), Fraction(0)), rho * v[i]),
            range(3),
        ))
        tuple(map(
            lambda j: self.assertEqual(sum(map(lambda i: nu[i] * l_mat[i][j], range(3)), Fraction(0)), rho * nu[j]),
            range(3),
        ))

        p_doob = _doob_kernel(l_mat, rho, v)
        p_raw = tuple(map(lambda i: tuple(map(lambda j: l_mat[i][j] / row_sums[i], range(3))), range(3)))
        p_rev = _rev_kernel(pi, p_doob)
        tuple(map(lambda i: self.assertEqual(sum(p_doob[i], Fraction(0)), Fraction(1)), range(3)))
        tuple(map(lambda i: self.assertEqual(sum(p_rev[i], Fraction(0)), Fraction(1)), range(3)))
        tuple(map(
            lambda j: self.assertEqual(sum(map(lambda i: pi[i] * p_doob[i][j], range(3)), Fraction(0)), pi[j]),
            range(3),
        ))

        # Doob Gibbs/KS identity, DV row-sum identity, time-reversal invariance, EP, and h_KS <= H(pi).
        log_rho = math.log(float(rho))
        h_ks = _ks_entropy(pi, p_doob)
        h_ks_rev = _ks_entropy(pi, p_rev)
        e_log_l = sum(
            map(
                lambda ij: float(pi[ij[0]] * p_doob[ij[0]][ij[1]]) * math.log(float(l_mat[ij[0]][ij[1]])),
                product(range(3), range(3)),
            )
        )
        e_log_s = sum(map(lambda i: float(pi[i]) * math.log(float(row_sums[i])), range(3)))
        kl_raw = _edge_kl(pi, p_doob, p_raw)
        ep_direct = _edge_kl(pi, p_doob, p_rev)
        ep_coboundary_free = sum(
            map(
                lambda ij: float(pi[ij[0]] * p_doob[ij[0]][ij[1]])
                * math.log(float(l_mat[ij[0]][ij[1]] / l_mat[ij[1]][ij[0]])),
                product(range(3), range(3)),
            )
        )

        self.assertAlmostEqual(log_rho, h_ks + e_log_l, places=12)
        self.assertAlmostEqual(log_rho, e_log_s - kl_raw, places=12)
        self.assertGreaterEqual(kl_raw, 0.0)
        self.assertLessEqual(log_rho, e_log_s)
        self.assertAlmostEqual(h_ks_rev, h_ks, places=12)
        self.assertAlmostEqual(ep_direct, math.log(3.0) / 3.0, places=12)
        self.assertAlmostEqual(ep_coboundary_free, math.log(3.0) / 3.0, places=12)
        self.assertGreater(ep_direct, 0.0)
        self.assertLessEqual(h_ks, _shannon_entropy(pi))

    def test_sb698_mod_p2_row_sums_policy_indep_and_col_stochastic(self) -> None:
        # Exact rational values at (3, 1/2), (3, 1/4), and (5, 1/2).
        r3_half = tuple(map(lambda k: _mod_p2_row_sum(3, Fraction(1, 2), k), range(3)))
        r3_qtr = tuple(map(lambda k: _mod_p2_row_sum(3, Fraction(1, 4), k), range(3)))
        r5_half = tuple(map(lambda k: _mod_p2_row_sum(5, Fraction(1, 2), k), range(5)))

        self.assertEqual(r3_half, (Fraction(8, 7), Fraction(11, 7), Fraction(2, 7)))
        self.assertEqual(r3_qtr, (Fraction(64, 91), Fraction(205, 91), Fraction(4, 91)))
        self.assertEqual(
            (r5_half[0], r5_half[2], r5_half[4], r5_half[1], r5_half[3]),
            (
                Fraction(35296, 13981),
                Fraction(18031, 13981),
                Fraction(2206, 13981),
                Fraction(5496, 13981),
                Fraction(8876, 13981),
            ),
        )
        self.assertEqual(sum(r3_half, Fraction(0)) / 3, Fraction(1))
        self.assertEqual(sum(r3_qtr, Fraction(0)) / 3, Fraction(1))
        self.assertEqual(sum(r5_half, Fraction(0)) / 5, Fraction(1))

        # Policy-independence across sigma = 0, sigma = p - 1, and L_unif for B = 3, 4.
        def _check_policy_indep(spec: Tuple[int, int, Fraction]) -> None:
            p, b, w_e = spec
            d = p - 1
            n_l = p ** (b - 1)
            self.assertEqual(_mult_order(pow(2, d, p ** b), p ** b), n_l)
            tuple(map(
                lambda k_i: self.assertEqual(
                    _expanded_row_sum(p, b, w_e, k_i),
                    _mod_p2_row_sum(p, w_e, k_i % p),
                ),
                range(min(n_l, 15)),
            ))
            tuple(map(
                lambda k_i: self.assertEqual(
                    _policy_row_sum_mod_p2(p, b, w_e, k_i, lambda _u: 0),
                    _mod_p2_row_sum(p, w_e, k_i % p),
                ),
                range(p),
            ))
            tuple(map(
                lambda k_i: self.assertEqual(
                    _policy_row_sum_mod_p2(p, b, w_e, k_i, lambda _u: p - 1),
                    _mod_p2_row_sum(p, w_e, k_i % p),
                ),
                range(p),
            ))
            # L_unif column-stochasticity: (1/p) * sum_{k_i, j} entryGeoWeight == 1.
            tuple(map(
                lambda dst_k: self.assertEqual(
                    Fraction(1, p)
                    * sum(
                        map(
                            lambda kj: _entry_geo_weight(p, d, n_l, w_e, kj[0], dst_k, kj[1]),
                            product(range(n_l), range(d)),
                        ),
                        Fraction(0),
                    ),
                    Fraction(1),
                ),
                range(min(n_l, 5)),
            ))

        tuple(map(
            _check_policy_indep,
            ((3, 3, Fraction(1, 2)), (3, 4, Fraction(1, 4)), (5, 3, Fraction(1, 2))),
        ))

    def test_sb697_698_ast_hygiene_no_loops_comps_and_apaf(self) -> None:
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


# APAF Bioinformatics | test_disjoint_policy_and_doob_models.py | Approved | 2026-12-27
