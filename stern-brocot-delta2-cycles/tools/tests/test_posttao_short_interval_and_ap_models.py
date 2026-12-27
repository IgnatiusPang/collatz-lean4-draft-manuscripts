"""Dual-interpreter exact-oracle parity tests for `PT #304`."""

from __future__ import annotations

import ast
from decimal import Decimal, getcontext
from fractions import Fraction
from functools import reduce
from itertools import product
from pathlib import Path
from typing import Callable, FrozenSet, Tuple
import unittest

from . import TOOLS_DIR

getcontext().prec = 60

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_posttao_short_interval_and_ap_models.py"
_Pred = Callable[[int], bool]


def _dec(fr: Fraction) -> Decimal:
    return Decimal(fr.numerator) / Decimal(fr.denominator)


def _dec_rpow(base: Decimal, exp: Decimal) -> Decimal:
    return (exp * base.ln()).exp()


def _c1_of_tau(tau: Fraction) -> Decimal:
    return Decimal(2).ln() * _dec_rpow(Decimal(3), -_dec(tau) / Decimal(2))


def _ap_finset(q: int, a: int, n_max: int) -> FrozenSet[int]:
    rem = a % q
    return frozenset(filter(lambda n: n % q == rem, range(1, n_max + 1)))


def _ap_size_cf(q: int, a: int, n_max: int) -> int:
    rem = a % q
    if rem == 0:
        return n_max // q
    if n_max < rem:
        return 0
    return (n_max - rem) // q + 1


def _ap_count(pred: _Pred, q: int, a: int, n_max: int) -> int:
    return sum(map(lambda n: 1 if pred(n) else 0, _ap_finset(q, a, n_max)))


def _ap_density(pred: _Pred, q: int, a: int, n_max: int) -> Fraction:
    return Fraction(_ap_count(pred, q, a, n_max), len(_ap_finset(q, a, n_max)))


def _nat_count(pred: _Pred, n_max: int) -> int:
    return sum(map(lambda n: 1 if pred(n) else 0, range(1, n_max + 1)))


def _nat_density(pred: _Pred, n_max: int) -> Fraction:
    return Fraction(_nat_count(pred, n_max), n_max)


def _short_int_finset(n_lo: int, h_len: int) -> FrozenSet[int]:
    return frozenset(range(n_lo + 1, n_lo + h_len + 1))


def _short_int_count(pred: _Pred, n_lo: int, h_len: int) -> int:
    return sum(map(lambda n: 1 if pred(n) else 0, _short_int_finset(n_lo, h_len)))


def _short_int_density(pred: _Pred, n_lo: int, h_len: int) -> Fraction:
    return Fraction(_short_int_count(pred, n_lo, h_len), h_len)


def _ap_short_int_finset(q: int, a: int, n_lo: int, h_len: int) -> FrozenSet[int]:
    rem = a % q
    return frozenset(filter(lambda n: n % q == rem, _short_int_finset(n_lo, h_len)))


def _ap_short_int_count(pred: _Pred, q: int, a: int, n_lo: int, h_len: int) -> int:
    return sum(map(lambda n: 1 if pred(n) else 0, _ap_short_int_finset(q, a, n_lo, h_len)))


def _ap_short_int_density(pred: _Pred, q: int, a: int, n_lo: int, h_len: int) -> Fraction:
    return Fraction(_ap_short_int_count(pred, q, a, n_lo, h_len), len(_ap_short_int_finset(q, a, n_lo, h_len)))


def _collatz_shortcut_c(c: int, n: int) -> int:
    return (n // 2) if (n % 2 == 0) else ((3 * n + c) // 2)


def _five_shortcut(n: int) -> int:
    return (n // 2) if (n % 2 == 0) else ((5 * n + 1) // 2)


def _iterate_int(fn: Callable[[int], int], steps: int, start: int) -> int:
    return reduce(lambda cur, _i: fn(cur), range(steps), start)


def _collatz_orbit_min_c(c: int, n: int, steps: int = 250) -> int:
    def _step(acc: Tuple[int, int], _i: int) -> Tuple[int, int]:
        cur, best = acc
        nxt = _collatz_shortcut_c(c, cur)
        return (nxt, nxt if nxt < best else best)

    return reduce(_step, range(steps), (n, n))[1]


def _exp_log_pow_val(n: int, tau: Fraction) -> Decimal:
    return _dec_rpow(Decimal(n).ln(), _dec(tau)).exp()


class TestPostTaoShortIntervalAndApModels(unittest.TestCase):
    """Exact `Fraction`/`Decimal` parity tests for `PT #304`."""

    def test_pt304_ap_closed_form_partition_complement_and_transfer(self) -> None:
        pred_mix: _Pred = lambda n: (n % 3 == 0) or (n % 7 == 2)
        pred_comp: _Pred = lambda n: not pred_mix(n)

        def _check_closed_form(spec: Tuple[int, int, int]) -> None:
            q, a, n_max = spec
            sz = len(_ap_finset(q, a, n_max))
            self.assertEqual(sz, _ap_size_cf(q, a, n_max))
            self.assertTrue((n_max // q) <= sz <= (n_max // q) + 1)
            if q <= n_max:
                self.assertGreaterEqual(sz, 1)
                self.assertLessEqual(Fraction(n_max, 2 * q), Fraction(sz))
                self.assertEqual(
                    _ap_density(pred_comp, q, a, n_max),
                    Fraction(1) - _ap_density(pred_mix, q, a, n_max),
                )
                ap_d = _ap_density(pred_mix, q, a, n_max)
                nat_d = _nat_density(pred_mix, n_max)
                sharp_rhs = Fraction(n_max, sz) * nat_d
                coarse_rhs = Fraction(2 * q) * nat_d
                self.assertLessEqual(ap_d, sharp_rhs)
                self.assertLessEqual(sharp_rhs, coarse_rhs)
                # Sharp equality attainment at E = apFinset q a N.
                ap_set = _ap_finset(q, a, n_max)
                pred_sharp: _Pred = lambda n: n in ap_set
                self.assertEqual(
                    _ap_density(pred_sharp, q, a, n_max),
                    Fraction(n_max, sz) * _nat_density(pred_sharp, n_max),
                )

        specs = tuple(product((1, 2, 3, 5, 7), (0, 1, 2, 4, 6), (1, 3, 5, 11, 24)))
        tuple(map(_check_closed_form, specs))

        # Partition sum over residue classes modulo q.
        def _check_partition(spec: Tuple[int, int]) -> None:
            q, n_max = spec
            self.assertEqual(sum(map(lambda a: len(_ap_finset(q, a, n_max)), range(q))), n_max)
            self.assertEqual(
                sum(map(lambda a: _ap_count(pred_mix, q, a, n_max), range(q))),
                _nat_count(pred_mix, n_max),
            )

        tuple(map(_check_partition, product((1, 2, 3, 5, 7), (0, 5, 19, 31))))

        # Short-interval arithmetic progression cardinality bounds and transfer.
        def _check_ap_short(spec: Tuple[int, int, int, int]) -> None:
            q, a, n_lo, h_len = spec
            sz = len(_ap_short_int_finset(q, a, n_lo, h_len))
            self.assertTrue((h_len // q) <= sz <= (h_len // q) + 1)
            if q <= h_len:
                self.assertGreaterEqual(sz, 1)
                self.assertLessEqual(Fraction(h_len, 2 * q), Fraction(sz))
                lhs = _ap_short_int_density(pred_mix, q, a, n_lo, h_len)
                rhs = Fraction(2 * q * (n_lo + h_len), h_len) * _nat_density(pred_mix, n_lo + h_len)
                self.assertLessEqual(lhs, rhs)

        tuple(map(_check_ap_short, product((1, 2, 3, 5), (0, 1, 4), (0, 7, 15), (1, 5, 12))))

    def test_pt304_short_interval_bridges_transfer_and_pigeonhole_gaps(self) -> None:
        pred_ev: _Pred = lambda n: (n % 2 == 0) or (n % 5 == 0)

        def _check_interval(spec: Tuple[int, int]) -> None:
            n_lo, h_len = spec
            si_cnt = _short_int_count(pred_ev, n_lo, h_len)
            self.assertEqual(len(_short_int_finset(n_lo, h_len)), h_len)
            self.assertEqual(si_cnt, _nat_count(pred_ev, n_lo + h_len) - _nat_count(pred_ev, n_lo))
            closed_cnt = sum(map(lambda n: 1 if pred_ev(n) else 0, range(n_lo, n_lo + h_len + 1)))
            self.assertLessEqual(closed_cnt, si_cnt + 1)
            si_d = _short_int_density(pred_ev, n_lo, h_len)
            nat_d = _nat_density(pred_ev, n_lo + h_len)
            self.assertLessEqual(si_d, Fraction(n_lo + h_len, h_len) * nat_d)
            if h_len <= n_lo:
                self.assertLessEqual(si_d, Fraction(2 * n_lo, h_len) * nat_d)
            if si_cnt < h_len:
                witness = next(filter(lambda n: not pred_ev(n), _short_int_finset(n_lo, h_len)))
                self.assertTrue(n_lo < witness <= n_lo + h_len)
                self.assertLess(si_d, Fraction(1))

        tuple(map(_check_interval, product((0, 4, 10, 20), (1, 3, 6, 10))))

        # Exact pigeonhole triggers for natCount, natDensity * (N + H), and contrapositive run.
        pred_run: _Pred = lambda n: n in frozenset((11, 12, 13, 14))
        self.assertGreaterEqual(_short_int_count(pred_run, 10, 4), 4)
        self.assertGreaterEqual(_nat_count(pred_run, 14), 4)
        self.assertLess(_nat_count(pred_run, 20), 6)
        self.assertLess(Fraction(20) * _nat_density(pred_run, 20), Fraction(6))
        good_n = next(filter(lambda n: not pred_run(n), _short_int_finset(14, 6)))
        self.assertTrue(14 < good_n <= 20)

        # Arithmetic-progression short-interval pigeonhole witness.
        self.assertLess(_nat_count(pred_run, 25), 15 // 3)
        good_ap = next(filter(lambda n: not pred_run(n), _ap_short_int_finset(3, 1, 10, 15)))
        self.assertEqual(good_ap % 3, 1)
        self.assertFalse(pred_run(good_ap))

    def test_pt304_c1_of_tau_bounds_and_gap_threshold(self) -> None:
        taus = (
            Fraction(1, 16),
            Fraction(1, 8),
            Fraction(1, 4),
            Fraction(1, 2),
            Fraction(3, 4),
            Fraction(63, 64),
        )
        c1_vals = tuple(map(_c1_of_tau, taus))
        ln2 = Decimal(2).ln()
        quarter, one = Decimal("0.25"), Decimal(1)

        def _check_tau(idx: int) -> None:
            tau = taus[idx]
            c1 = c1_vals[idx]
            self.assertGreater(c1, quarter)
            self.assertLess(c1, one)
            cancel = c1 * _dec_rpow(Decimal(3), _dec(tau) / Decimal(2))
            self.assertLess(abs(cancel - ln2), Decimal("1e-55"))
            if idx + 1 < len(taus):
                self.assertGreater(c1, c1_vals[idx + 1])
            # Exact threshold check: 3 * exp(-c1 * 2^18) < 1/4.
            e_big = (-c1 * Decimal(2 ** 18)).exp()
            self.assertLess(Decimal(3) * e_big, quarter)
            # Exact C' = 4 gap inequality check when H = 4 * N * exp(-c1 * L^(tau/2)).
            n_val = Decimal(10 ** 12)
            l_pow = Decimal(120)
            nd_ub = Decimal(3) * (-c1 * l_pow).exp()
            self.assertLess(nd_ub, quarter)
            h_val = Decimal(4) * n_val * (-c1 * l_pow).exp()
            self.assertLess((n_val + h_val) * nd_ub, h_val)
            # Exact stretched-exp AP/short-interval exponent cancellation for c2 = c1 / 2.
            c2 = c1 / Decimal(2)
            lhs_prod = (Decimal(2) * (c2 * l_pow).exp()) * (Decimal(3) * (-c1 * l_pow).exp())
            rhs_prod = Decimal(6) * (-(c1 - c2) * l_pow).exp()
            self.assertLess(abs(lhs_prod - rhs_prod), Decimal("1e-55") * rhs_prod)

        tuple(map(_check_tau, range(len(taus))))

    def test_pt304_empirical_orbit_minima_and_foil_witnesses(self) -> None:
        n_range = tuple(range(1, 61))
        # Exact empirical orbit minima bounds across c in {1, 5, 7, 17, 25}.
        def _check_c(c: int) -> None:
            mins = tuple(map(lambda n: _collatz_orbit_min_c(c, n), n_range))
            tuple(map(lambda pair: self.assertTrue(1 <= pair[1] <= pair[0]), zip(n_range, mins)))
            if c == 1:
                self.assertEqual(mins, tuple(map(lambda _n: 1, n_range)))

        tuple(map(_check_c, (1, 5, 7, 17, 25)))

        # 3x + 5 trap-cycle witnesses {1, 5, 19, 23}.
        traps_5 = (1, 5, 19, 23)
        self.assertEqual(tuple(map(lambda x: _collatz_orbit_min_c(5, x), traps_5)), traps_5)

        def _check_trap_subexp(tau: Fraction) -> None:
            pred_e5: _Pred = lambda n: (n >= 1) and (_exp_log_pow_val(n, tau) < Decimal(_collatz_orbit_min_c(5, n)))
            tuple(map(lambda x: self.assertTrue(pred_e5(x)), (5, 19, 23)))
            tuple(map(lambda x: self.assertEqual(_short_int_density(pred_e5, x - 1, 1), Fraction(1)), (5, 19, 23)))
            tuple(
                map(
                    lambda pair: self.assertLessEqual(
                        Fraction(1, len(_ap_finset(pair[0], pair[1], 30))),
                        _ap_density(pred_e5, pair[0], pair[1], 30),
                    ),
                    product((1, 2, 3, 5), (5, 19, 23)),
                )
            )

        tuple(map(_check_trap_subexp, (Fraction(1, 2), Fraction(3, 4))))

        def _check_trap_log(exp_a: Fraction) -> None:
            pred_l5: _Pred = lambda n: (n >= 1) and (
                (Decimal(0) if n == 1 else _dec_rpow(Decimal(n).ln(), _dec(exp_a)))
                < Decimal(_collatz_orbit_min_c(5, n))
            )
            tuple(map(lambda x: self.assertTrue(pred_l5(x)), traps_5))

        tuple(map(_check_trap_log, (Fraction(1, 2), Fraction(1))))

        # 3x + 3 invariant-ideal obstruction: apDensity == 1 on 3m, 3r.
        pred_e3: _Pred = lambda n: (n >= 1) and (2 < _collatz_orbit_min_c(3, n))
        tuple(
            map(
                lambda pair: self.assertEqual(_ap_density(pred_e3, 3 * pair[0], 3 * pair[1], 60), Fraction(1)),
                product((1, 2, 3), (0, 1, 2)),
            )
        )
        tuple(
            map(
                lambda nh: self.assertLessEqual(Fraction(nh[1] // 3, nh[1]), _short_int_density(pred_e3, nh[0], nh[1])),
                product((0, 7, 19), (1, 3, 10, 17)),
            )
        )
        tuple(
            map(
                lambda tau: self.assertLess(_exp_log_pow_val(3, tau), Decimal(_collatz_orbit_min_c(3, 3))),
                (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)),
            )
        )

        # 5x + 1 positive-drift period-5 (1) and period-7 (13) foil witnesses.
        self.assertGreater(Fraction(5, 4), Fraction(1))
        self.assertGreater(Decimal("0.5") * _dec(Fraction(5, 4)).ln(), Decimal(0))
        self.assertEqual(_iterate_int(_five_shortcut, 5, 1), 1)
        self.assertEqual(_iterate_int(_five_shortcut, 7, 13), 13)
        tuple(
            map(
                lambda tau: self.assertLess(_exp_log_pow_val(13, tau), Decimal(13)),
                (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)),
            )
        )

    def test_pt304_ast_hygiene_and_apaf_watermark(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertLess(len(src.splitlines()), 380)
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        nodes = tuple(ast.walk(ast.parse(src, filename=str(_SELF_PATH))))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, ast.ClassDef) and n.name.endswith("Analyzer"), nodes)), ())


# APAF Bioinformatics | test_posttao_short_interval_and_ap_models.py | Approved | 2026-12-27
