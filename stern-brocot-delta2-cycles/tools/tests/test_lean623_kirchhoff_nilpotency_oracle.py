"""Pure-stdlib zero-loop Python oracle tests for Lean 4 theorem #623.

Independently verifies all five universal theorems of `KirchhoffOperatorNilpotencyBase`
and `KirchhoffOperatorNilpotencyCore` in exact `Fraction` arithmetic across `r = 1..3`
and `c in {1, -1, 5, -7}`:
1. Top-trit fibre factorisation (`K_r^(c) f = K_r^(c) (F_r f)`).
2. Projection commutation (`F_r (K_r^(c) f) = K_{r-1}^(c) (F_r f)`).
3. `r`-step rank-1 nilpotency, idempotency, mean conservation, and `{1, 0}` spectrum.
4. Odd-`c` automorphism conjugacy (`K_r^(c) f (c y mod 3^r) = K_r^(+1) (f o (c * .)) y`).
5. Exact `#389` bridge `h_r^(+1)(y) = (2 / 21) * towerEigVec r y` and `DE-0136` growth.
"""

from __future__ import annotations

from fractions import Fraction
from functools import lru_cache, reduce
from typing import Callable, Tuple
import unittest


def _int_mod_3pow(r_level: int, n_val: int) -> int:
    return n_val % (3 ** r_level)


def _mul_mod_3pow(c_val: int, r_level: int, y_val: int) -> int:
    return _int_mod_3pow(r_level, c_val * y_val)


def _coprime_classes(r_level: int) -> Tuple[int, ...]:
    return tuple(filter(lambda u: u % 3 != 0, range(1, 3 ** r_level)))


def _coprime_mean(r_level: int, fn: Callable[[int], Fraction]) -> Fraction:
    cls = _coprime_classes(r_level)
    return sum(map(fn, cls), Fraction(0)) / Fraction(len(cls))


def _kirchhoff_op(c_val: int, r_level: int, fn: Callable[[int], Fraction]) -> Callable[[int], Fraction]:
    q_int = 3 ** r_level
    period = 2 * q_int
    denom = (1 << period) - 1

    def _eval(y_val: int) -> Fraction:
        ym = y_val % q_int

        def _for_j(j_val: int) -> Fraction:
            y_hi = ym + j_val * q_int

            def _for_a(a_val: int) -> Fraction:
                num = (y_hi << a_val) - c_val
                if num % 3 != 0:
                    return Fraction(0)
                x_rep = _int_mod_3pow(r_level, num // 3)
                if x_rep % 3 == 0:
                    return Fraction(0)
                wt = Fraction(3 * (1 << (period - a_val)), denom)
                return wt * fn(x_rep)

            return sum(map(_for_a, range(1, period + 1)), Fraction(0))

        return Fraction(1, 3) * sum(map(_for_j, range(3)), Fraction(0))

    table = dict(map(lambda y: (y, _eval(y)), _coprime_classes(r_level)))
    return lambda y_val: table.get(y_val % q_int, Fraction(0))


def _fibre_avg(r_level: int, fn: Callable[[int], Fraction]) -> Callable[[int], Fraction]:
    q_prev = 3 ** (r_level - 1)

    def _eval(x_val: int) -> Fraction:
        x0 = x_val % q_prev
        return Fraction(1, 3) * (fn(x0) + fn(x0 + q_prev) + fn(x0 + 2 * q_prev))

    return _eval


def _iter_op(
    c_val: int,
    r_level: int,
    steps: int,
    fn: Callable[[int], Fraction],
) -> Callable[[int], Fraction]:
    return reduce(lambda acc, _i: _kirchhoff_op(c_val, r_level, acc), range(steps), fn)


@lru_cache(maxsize=None)
def _tower_eigvec_exact(k_level: int, r_val: int) -> Fraction:
    if k_level <= 0 or r_val % 3 == 0:
        return Fraction(0)
    if k_level == 1:
        return Fraction(7 if r_val % 3 == 1 else 14)
    mod_cur = 3 ** k_level
    mod_prev = 3 ** (k_level - 1)
    period = 2 * mod_prev
    scale = Fraction(1 << period, (1 << period) - 1)

    def _rhs(rm: int) -> Fraction:
        rm_m = rm % mod_cur
        if rm_m % 3 == 2 and ((2 * rm_m - 1) // 3) % 3 != 0:
            return Fraction(3, 2) * _tower_eigvec_exact(k_level - 1, ((2 * rm_m - 1) // 3) % mod_prev)
        return Fraction(0)

    return scale * sum(
        map(lambda t: Fraction(1, 1 << t) * _rhs((r_val << t) % mod_cur), range(period)),
        Fraction(0),
    )


def _probe_fn(x_val: int) -> Fraction:
    return Fraction((x_val * x_val + 3 * x_val + 5) % 19 + 1, 7)


class TestLean623KirchhoffNilpotencyOracle(unittest.TestCase):
    """Exact `Fraction` oracle for all five universal identities in `#623`."""

    def test_fibre_factorisation_and_commutation(self) -> None:
        def _check_case(pair: Tuple[int, int]) -> None:
            c_val, r_level = pair
            cls = _coprime_classes(r_level)
            k_f = _kirchhoff_op(c_val, r_level, _probe_fn)
            f_avg = _fibre_avg(r_level, _probe_fn)
            k_ff = _kirchhoff_op(c_val, r_level, f_avg)
            lhs_comm = _fibre_avg(r_level, k_f)
            rhs_comm = _kirchhoff_op(c_val, r_level - 1, f_avg)
            self.assertTrue(all(map(lambda y: k_f(y) == k_ff(y), cls)))
            self.assertTrue(all(map(lambda y: lhs_comm(y) == rhs_comm(y), cls)))

        cases = ((1, 2), (-1, 2), (5, 2), (-7, 2), (1, 3), (-1, 3))
        tuple(map(_check_case, cases))

    def test_nilpotency_mean_conservation_and_idempotency(self) -> None:
        def _check_case(pair: Tuple[int, int]) -> None:
            c_val, r_level = pair
            cls = _coprime_classes(r_level)
            mean_f = _coprime_mean(r_level, _probe_fn)
            k_f = _kirchhoff_op(c_val, r_level, _probe_fn)
            self.assertEqual(_coprime_mean(r_level, k_f), mean_f)

            h_r = _iter_op(c_val, r_level, r_level, lambda _x: Fraction(1))
            k_r_f = _iter_op(c_val, r_level, r_level, _probe_fn)
            k_r1_f = _iter_op(c_val, r_level, r_level + 1, _probe_fn)
            self.assertEqual(_coprime_mean(r_level, h_r), Fraction(1))
            self.assertTrue(all(map(lambda y: k_r_f(y) == h_r(y) * mean_f, cls)))
            self.assertTrue(all(map(lambda y: k_r1_f(y) == k_r_f(y), cls)))

        cases = ((1, 1), (-1, 1), (5, 1), (1, 2), (-1, 2), (5, 2), (-7, 2), (1, 3), (-1, 3))
        tuple(map(_check_case, cases))

    def test_odd_c_conjugacy_and_lean389_bridge(self) -> None:
        def _check_conj(pair: Tuple[int, int]) -> None:
            c_val, r_level = pair
            cls = _coprime_classes(r_level)
            k_c_f = _kirchhoff_op(c_val, r_level, _probe_fn)
            k_1_cf = _kirchhoff_op(1, r_level, lambda x: _probe_fn(_mul_mod_3pow(c_val, r_level, x)))
            h_c = _iter_op(c_val, r_level, r_level, lambda _x: Fraction(1))
            h_1 = _iter_op(1, r_level, r_level, lambda _x: Fraction(1))
            self.assertTrue(all(map(lambda y: k_c_f(_mul_mod_3pow(c_val, r_level, y)) == k_1_cf(y), cls)))
            self.assertTrue(all(map(lambda y: h_c(_mul_mod_3pow(c_val, r_level, y)) == h_1(y), cls)))
            if r_level >= 2:
                floor = Fraction(44, 21) * (Fraction(3, 2) ** (r_level - 2))
                max_h = max(map(h_c, cls))
                self.assertGreaterEqual(max_h, floor)

        cases = ((-1, 1), (5, 1), (-7, 1), (-1, 2), (5, 2), (-7, 2), (-1, 3), (5, 3))
        tuple(map(_check_conj, cases))

        def _check_bridge(r_level: int) -> None:
            cls = _coprime_classes(r_level)
            h_1 = _iter_op(1, r_level, r_level, lambda _x: Fraction(1))
            self.assertTrue(
                all(map(lambda y: h_1(y) == Fraction(2, 21) * _tower_eigvec_exact(r_level, y), cls))
            )

        tuple(map(_check_bridge, (1, 2, 3)))


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_lean623_kirchhoff_nilpotency_oracle.py | Approved | 2026-12-23
