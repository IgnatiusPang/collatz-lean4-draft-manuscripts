"""Dual-interpreter exact `Fraction`/`Decimal` parity tests for `PT #305`."""

from __future__ import annotations

import ast
from decimal import Decimal, getcontext
from fractions import Fraction
from functools import reduce
from itertools import product
import math
from pathlib import Path
from typing import Callable, Tuple
import unittest

from . import TOOLS_DIR

getcontext().prec = 60

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_posttao_dyadic_dirichlet_models.py"
_Pred = Callable[[int], bool]


def _dec(fr: Fraction) -> Decimal:
    return Decimal(fr.numerator) / Decimal(fr.denominator)


def _dec_rpow(base: Decimal, exp: Decimal) -> Decimal:
    return (exp * base.ln()).exp()


def _c1_rate(tau_f: Fraction) -> Decimal:
    return Decimal(2).ln() * _dec_rpow(Decimal(3), -_dec(tau_f) / Decimal(2))


def _c_sh_rate(tau_f: Fraction) -> Decimal:
    t = _dec(tau_f) / Decimal(2)
    return _dec_rpow(Decimal(2).ln(), Decimal(1) - t) * _dec_rpow(Decimal(16) / Decimal(17), t)


def _shortcut_c(c: int, n: int) -> int:
    return (n // 2) if (n % 2 == 0) else ((3 * n + c) // 2)


def _five_shortcut(n: int) -> int:
    return (n // 2) if (n % 2 == 0) else ((5 * n + 1) // 2)


def _iterate_int(fn: Callable[[int], int], steps: int, start: int) -> int:
    return reduce(lambda cur, _i: fn(cur), range(steps), start)


def _orbit_min_periodic(c: int, start: int, period: int) -> Tuple[int, int]:
    fn: Callable[[int], int] = lambda u: _shortcut_c(c, u)
    vals = tuple(map(lambda t: _iterate_int(fn, t, start), range(period)))
    return min(vals), _iterate_int(fn, period, start)


def _dyadic_shell_density(pred: _Pred, k: int) -> Fraction:
    lo = 1 << k
    cnt = sum(map(lambda n: 1 if pred(n) else 0, range(lo, 1 << (k + 1))))
    return Fraction(cnt, lo)


def _dyadic_interval_density(pred: _Pred, n_val: int) -> Fraction:
    cnt = sum(map(lambda n: 1 if pred(n) else 0, range(n_val + 1, 2 * n_val + 1)))
    return Fraction(cnt, n_val)


def _nat_density(pred: _Pred, n_max: int) -> Fraction:
    return Fraction(sum(map(lambda n: 1 if pred(n) else 0, range(1, n_max + 1))), n_max)


def _dirichlet_norm(sigma: Decimal, n_max: int) -> Decimal:
    return sum(map(lambda n: _dec_rpow(Decimal(n), -sigma), range(1, n_max + 1)), Decimal(0))


def _dirichlet_weight(pred: _Pred, sigma: Decimal, n_max: int) -> Decimal:
    return sum(
        map(lambda n: _dec_rpow(Decimal(n), -sigma) if pred(n) else Decimal(0), range(1, n_max + 1)),
        Decimal(0),
    )


def _dirichlet_density_at(pred: _Pred, sigma: Decimal, n_max: int) -> Decimal:
    return _dirichlet_weight(pred, sigma, n_max) / _dirichlet_norm(sigma, n_max)


def _dirichlet_shell_sum(sigma: Decimal, k: int) -> Decimal:
    return sum(map(lambda n: _dec_rpow(Decimal(n), -sigma), range(1 << k, 1 << (k + 1))), Decimal(0))


def _log_density_at(pred: _Pred, n_max: int) -> Decimal:
    return _dirichlet_density_at(pred, Decimal(1), n_max)


def _in_sparse_dyadic_union(n: int) -> bool:
    if n < 2:
        return False
    k = n.bit_length() - 1
    return (k & (k - 1)) == 0


class TestPostTaoDyadicDirichletModels(unittest.TestCase):
    """Exact `Fraction`/`Decimal` parity tests for `PT #305`."""

    def test_pt305_dirichlet_endpoints_bounds_and_complement(self) -> None:
        pred: _Pred = lambda n: (n % 3 == 1) or (n % 5 == 0)
        pred_comp: _Pred = lambda n: not pred(n)
        tol = Decimal("1e-52")

        def _check_n(n_max: int) -> None:
            self.assertLess(abs(_dirichlet_density_at(pred, Decimal(0), n_max) - _dec(_nat_density(pred, n_max))), tol)
            self.assertLess(abs(_dirichlet_density_at(pred, Decimal(1), n_max) - _log_density_at(pred, n_max)), tol)

            def _check_sigma(sig_f: Fraction) -> None:
                sig = _dec(sig_f)
                d_val = _dirichlet_density_at(pred, sig, n_max)
                d_comp = _dirichlet_density_at(pred_comp, sig, n_max)
                self.assertGreaterEqual(d_val, Decimal(0))
                self.assertLessEqual(d_val, Decimal(1))
                self.assertLess(abs(d_val + d_comp - Decimal(1)), tol)

            tuple(map(_check_sigma, (Fraction(0, 1), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1, 1), Fraction(2, 1))))

        tuple(map(_check_n, (1, 5, 17, 48)))

    def test_pt305_two_shell_covering_and_rate_sharpening(self) -> None:
        pred_mod: _Pred = lambda n: (n % 7 == 0) or (n % 11 == 3)

        def _check_interval(n_val: int) -> None:
            k = n_val.bit_length() - 1
            self.assertTrue((1 << k) <= n_val < (1 << (k + 1)))
            self.assertLess(2 * n_val, 1 << (k + 2))
            eta = max(_dyadic_shell_density(pred_mod, k), _dyadic_shell_density(pred_mod, k + 1))
            self.assertLessEqual(_dyadic_interval_density(pred_mod, n_val), Fraction(3) * eta)

        tuple(map(_check_interval, (1, 2, 5, 13, 31, 64, 97)))

        # Verify c_sh(tau) > c_1(tau) and 2-shell exponent comparison.
        taus = (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(9, 10))
        half, quarter, one = Decimal("0.5"), Decimal("0.25"), Decimal(1)

        def _check_tau(tau_f: Fraction) -> None:
            c1 = _c1_rate(tau_f)
            c_sh = _c_sh_rate(tau_f)
            self.assertGreater(c1, quarter)
            self.assertLess(c1, one)
            self.assertGreater(c_sh, half)
            self.assertLess(c_sh, one)
            self.assertGreater(c_sh, c1)
            tau_dec = _dec(tau_f)

            def _check_n_large(n_val: int) -> None:
                k = n_val.bit_length() - 1
                eta_k = _dec_rpow(Decimal(2), -_dec_rpow(Decimal(k), tau_dec / Decimal(2)))
                eta_k1 = _dec_rpow(Decimal(2), -_dec_rpow(Decimal(k + 1), tau_dec / Decimal(2)))
                two_shell_ratio = (Decimal(1 << k) * eta_k + Decimal(1 << (k + 1)) * eta_k1) / Decimal(n_val)
                lhs = Decimal(3) * eta_k
                rhs = Decimal(3) * (-c_sh * _dec_rpow(Decimal(n_val).ln(), tau_dec / Decimal(2))).exp()
                self.assertLessEqual(two_shell_ratio, lhs)
                self.assertLessEqual(lhs, rhs)

            tuple(map(_check_n_large, (1 << 16, (1 << 17) - 1, 100000, 1000000)))

        tuple(map(_check_tau, taus))

    def test_pt305_geometric_cancellation_and_telescoping_tails(self) -> None:
        two = Decimal(2)

        def _check_transfer(spec: Tuple[Fraction, int, int]) -> None:
            sigma_f, l_lvl, m_cut = spec
            s = _dec(sigma_f)
            one_m_s = Decimal(1) - s
            # Shell weight bounds for k = 0..5.
            tuple(
                map(
                    lambda k: self.assertTrue(
                        _dec_rpow(two, -s) * _dec_rpow(two, one_m_s * Decimal(k))
                        <= _dirichlet_shell_sum(s, k)
                        <= _dec_rpow(two, one_m_s * Decimal(k))
                    ),
                    range(6),
                )
            )
            n_val = (1 << l_lvl) + 17
            dnorm = _dirichlet_norm(s, n_val)
            geom_l = sum(map(lambda k: _dec_rpow(two, one_m_s * Decimal(k)), range(l_lvl)), Decimal(0))
            geom_l1 = sum(map(lambda k: _dec_rpow(two, one_m_s * Decimal(k)), range(l_lvl + 1)), Decimal(0))
            geom_m = sum(map(lambda k: _dec_rpow(two, one_m_s * Decimal(k)), range(m_cut)), Decimal(0))
            norm_lb = _dec_rpow(two, -s) * geom_l
            norm_ub = _dec_rpow(Decimal(n_val), one_m_s) / (Decimal(1) - _dec_rpow(two, -one_m_s))
            self.assertLessEqual(norm_lb, dnorm)
            self.assertLessEqual(dnorm, norm_ub)
            # Exact (2^(1 - sigma) - 1) cancellation: (a - 1)/(a*b - 1) <= 1/b.
            a_val = _dec_rpow(two, one_m_s * Decimal(m_cut))
            b_val = _dec_rpow(two, one_m_s * Decimal(l_lvl - m_cut))
            self.assertLessEqual((a_val - Decimal(1)) / (a_val * b_val - Decimal(1)), Decimal(1) / b_val)
            head_ratio = geom_m / norm_lb
            head_bound = Decimal(2) * _dec_rpow(two, -one_m_s * Decimal(l_lvl - m_cut))
            self.assertLessEqual(head_ratio, head_bound)
            self.assertLessEqual(geom_l1 / norm_lb, Decimal(4))
            eta = Decimal("0.05")
            self.assertLessEqual((geom_m + eta * geom_l1) / dnorm, head_bound + Decimal(4) * eta)

        tuple(
            map(
                _check_transfer,
                (
                    (Fraction(0, 1), 8, 4),
                    (Fraction(1, 4), 8, 4),
                    (Fraction(1, 2), 8, 4),
                    (Fraction(3, 4), 8, 4),
                    (Fraction(9, 10), 8, 4),
                    (Fraction(1, 2), 10, 5),
                ),
            )
        )

        # Super-one norm upper bound: dirichletNorm sigma N <= 1 / (1 - 2^(1 - sigma)).
        tuple(
            map(
                lambda sig_f: self.assertLessEqual(
                    _dirichlet_norm(_dec(sig_f), 64),
                    Decimal(1) / (Decimal(1) - _dec_rpow(two, Decimal(1) - _dec(sig_f))),
                ),
                (Fraction(3, 2), Fraction(2, 1), Fraction(3, 1)),
            )
        )

        # Sigma-uniform exponent comparison for L in [32, 127].
        ln2 = two.ln()
        self.assertTrue(
            all(
                map(
                    lambda lv: Decimal(lv - lv // 2) * ln2 >= Decimal((1 << (lv + 1)) - 1).ln() / Decimal(3),
                    range(32, 128),
                )
            )
        )

        # Telescoping sum_{j=0}^{m-1} 1/(K + j)^2 <= 1/(K - 1) - 1/(K + m - 1) <= 2/K.
        def _check_tele(spec: Tuple[int, int]) -> None:
            k_val, m_len = spec
            tele_sum = sum(map(lambda j: Fraction(1, (k_val + j) ** 2), range(m_len)), Fraction(0))
            tele_ub = Fraction(1, k_val - 1) - Fraction(1, k_val + m_len - 1)
            self.assertLessEqual(tele_sum, tele_ub)
            self.assertLessEqual(tele_ub, Fraction(2, k_val))

        tuple(map(_check_tele, ((2, 40), (16, 200), (32, 100))))
        self.assertTrue(all(map(lambda k: k <= 3 * (k // 2) and Fraction(12, k // 2) <= 1, range(32, 200))))
        self.assertTrue(all(map(lambda k: Fraction(2, k) <= 1, range(16, 200))))

        # Log-space Borel-Cantelli inequality 2^(-(1/4) k^(tau/2)) <= 1 / k^2 at k_req and 2*k_req.
        def _check_bc_tau(tau_f: Fraction) -> None:
            tau_dec = _dec(tau_f)
            k_req = int(math.ceil((12416.0 / (float(tau_f) ** 2)) ** (4.0 / float(tau_f))))
            tuple(
                map(
                    lambda k_val: self.assertGreaterEqual(
                        Decimal("0.25") * _dec_rpow(Decimal(k_val), tau_dec / Decimal(2)) * ln2,
                        Decimal(2) * Decimal(k_val).ln(),
                    ),
                    (k_req, 2 * k_req),
                )
            )

        tuple(map(_check_bc_tau, (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(9, 10))))

    def test_pt305_sparse_dyadic_union_and_foils(self) -> None:
        two = Decimal(2)

        def _check_sparse(spec: Tuple[Fraction, int]) -> None:
            sig_f, j_val = spec
            s = _dec(sig_f)
            k_j = 1 << j_val
            n_j = (1 << (k_j + 1)) - 1
            claimed_lb = (Decimal(1) - _dec_rpow(two, -(Decimal(1) - s))) / _dec_rpow(two, s)
            self.assertGreater(claimed_lb, Decimal(0))
            actual_d = _dirichlet_density_at(_in_sparse_dyadic_union, s, n_j)
            top_ratio = _dirichlet_shell_sum(s, k_j) / _dirichlet_norm(s, n_j)
            self.assertLessEqual(claimed_lb, top_ratio)
            self.assertLessEqual(top_ratio, actual_d)

        tuple(
            map(
                _check_sparse,
                (
                    (Fraction(0, 1), 1),
                    (Fraction(0, 1), 2),
                    (Fraction(1, 4), 2),
                    (Fraction(1, 2), 2),
                    (Fraction(1, 2), 3),
                    (Fraction(3, 4), 2),
                ),
            )
        )

        # 3x + 5 trap-cycle witnesses {1, 5, 19, 23} and phase transition across sigma.
        self.assertEqual(_orbit_min_periodic(5, 1, 3), (1, 1))
        self.assertEqual(_orbit_min_periodic(5, 5, 2), (5, 5))
        self.assertEqual(_orbit_min_periodic(5, 19, 5), (19, 19))
        self.assertEqual(_orbit_min_periodic(5, 23, 5), (23, 23))
        self.assertEqual(Fraction(1, 5) + Fraction(1, 19) + Fraction(1, 23), Fraction(647, 2185))
        pred_5_traps: _Pred = lambda n: n in frozenset((1, 5, 19, 23))
        self.assertGreaterEqual(_dyadic_interval_density(pred_5_traps, 4), Fraction(1, 4))
        self.assertGreaterEqual(_dyadic_interval_density(pred_5_traps, 18), Fraction(1, 9))
        s_sub, s_sup, n_test = Decimal("0.5"), Decimal(2), 64
        w5_sub = _dec_rpow(Decimal(5), -s_sub) + _dec_rpow(Decimal(19), -s_sub) + _dec_rpow(Decimal(23), -s_sub)
        lb_sub = (Decimal(1) - _dec_rpow(two, -(Decimal(1) - s_sub))) * w5_sub * _dec_rpow(Decimal(n_test), -(Decimal(1) - s_sub))
        self.assertGreaterEqual(_dirichlet_density_at(pred_5_traps, s_sub, n_test), lb_sub)
        w5_sup = _dec_rpow(Decimal(5), -s_sup) + _dec_rpow(Decimal(19), -s_sup) + _dec_rpow(Decimal(23), -s_sup)
        lb_sup = (Decimal(1) - _dec_rpow(two, Decimal(1) - s_sup)) * w5_sup
        self.assertGreater(lb_sup, Decimal(0))
        self.assertGreaterEqual(_dirichlet_density_at(pred_5_traps, s_sup, n_test), lb_sup)

        # 3x + 3 invariant ideal: T_3(3k) = 3*T_1(k), shell >= 1/4, D_sigma >= (1 - 2^(-(1 - sigma)))/6.
        self.assertTrue(all(map(lambda k: _shortcut_c(3, 3 * k) == 3 * _shortcut_c(1, k), range(1, 50))))
        pred_div3: _Pred = lambda n: n % 3 == 0
        self.assertTrue(all(map(lambda k: _dyadic_shell_density(pred_div3, k) >= Fraction(1, 4), range(2, 10))))
        tuple(
            map(
                lambda pair: self.assertGreaterEqual(
                    _dirichlet_density_at(pred_div3, _dec(pair[0]), pair[1]),
                    (Decimal(1) - _dec_rpow(two, -(Decimal(1) - _dec(pair[0])))) / Decimal(6),
                ),
                ((Fraction(1, 2), 3), (Fraction(1, 2), 4), (Fraction(1, 2), 23), (Fraction(4, 5), 10), (Fraction(1, 4), 10)),
            )
        )

        # 5x + 1 positive-drift period-5 (1) and period-7 (13).
        self.assertGreater(Fraction(5, 4), Fraction(1))
        self.assertGreater(Decimal("0.5") * _dec(Fraction(5, 4)).ln(), Decimal(0))
        self.assertEqual(_iterate_int(_five_shortcut, 5, 1), 1)
        self.assertEqual(_iterate_int(_five_shortcut, 7, 13), 13)
        tuple(
            map(
                lambda tau_f: self.assertLess(_dec_rpow(Decimal(13).ln(), _dec(tau_f)).exp(), Decimal(13)),
                (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)),
            )
        )

    def test_pt305_ast_hygiene_and_apaf_watermark(self) -> None:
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


# APAF Bioinformatics | test_posttao_dyadic_dirichlet_models.py | Approved | 2026-12-27
