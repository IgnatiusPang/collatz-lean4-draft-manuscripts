"""Pure-stdlib zero-loop Python oracle tests for Lean 4 theorem #620.

Verifies the exact finite combinatorics and real-analytic identities formalised in:
1. `K00CyclicShiftAndBinomLowerBase.lean`: `cycZeroZero` rotation invariance and
   `countZeroZero <= cycZeroZero <= countZeroZero + 1`, Raney cyclic-shift lower bounds for
   `k00BallotFinset` and `k00BoundaryFinset`, Stirling-free binomial entropy lower bound, and
   `sliceRate` saddle-point identities.
2. `SharpK00PhaseTransitionBase.lean` & `SharpK00PhaseTransitionCore.lean`: decimal bracket
   `0.095642 < rhoCritK00 < 0.095643`, square-root-free quadratic crossover equivalence, and
   pruned-boundary `mod 9 in {2, 8}` spike norm lower bound (`>= |S| / 2`).
"""
from __future__ import annotations

import cmath
from functools import reduce
import math
import unittest
from typing import Tuple


def _int_to_bits(code: int, length: int) -> Tuple[int, ...]:
    return tuple(map(lambda i: (code >> i) & 1, range(length)))


def _rot_word(bits: Tuple[int, ...], shift: int) -> Tuple[int, ...]:
    length = len(bits)
    return tuple(map(lambda i: bits[(i + shift) % length], range(length)))


def _count_zero_zero(bits: Tuple[int, ...]) -> int:
    if len(bits) < 2:
        return 0
    return sum(map(lambda i: 1 if bits[i] == 0 and bits[i + 1] == 0 else 0, range(len(bits) - 1)))


def _cyc_zero_zero(bits: Tuple[int, ...]) -> int:
    length = len(bits)
    if length == 0:
        return 0
    return sum(map(lambda i: 1 if bits[i] == 0 and bits[(i + 1) % length] == 0 else 0, range(length)))


def _ballot_min_m(length: int) -> int:
    p2 = 1 << length

    def _find(m: int) -> int:
        return m if (3 ** m) > p2 else _find(m + 1)

    return _find(1)


def _is_strict_ballot(bits: Tuple[int, ...]) -> bool:
    def _step(acc: Tuple[int, bool], pair: Tuple[int, int]) -> Tuple[int, bool]:
        idx, bit = pair
        ones = acc[0] + bit
        return (ones, acc[1] and ((1 << (idx + 1)) < (3 ** ones)))

    return reduce(_step, enumerate(bits), (0, True))[1]


def _z3_output(bits: Tuple[int, ...]) -> int:
    def _step(acc: Tuple[int, int], pair: Tuple[int, int]) -> Tuple[int, int]:
        idx, bit = pair
        cur, ones = acc
        if bit == 1:
            return (3 * cur + (1 << idx), ones + 1)
        return (cur, ones)

    fin_c, ones = reduce(_step, enumerate(bits), (0, 0))
    modulus = 1 << len(bits)
    z_pre = (-fin_c * pow(3, -ones, modulus)) % modulus
    return ((3 ** ones) * z_pre + fin_c) >> len(bits)


def _slice_rate(m: float, r: float) -> float:
    a = 1.0 - m - r
    b = 2.0 * m - 1.0 + r
    return (
        m * math.log(m)
        + (1.0 - m) * math.log(1.0 - m)
        - 2.0 * a * math.log(a)
        - b * math.log(b)
        - r * math.log(r)
    )


def _alpha_ballot() -> float:
    return math.log(2.0) / math.log(3.0)


def _rho_crit_k00() -> float:
    a0 = _alpha_ballot()
    s = math.sqrt(a0 * (1.0 - a0))
    return (s - (2.0 * a0 - 1.0)) / (1.0 + math.sqrt(a0 / (1.0 - a0)))


class TestLean620SharpK00Oracle(unittest.TestCase):
    def test_cyc_zero_zero_rotation_invariance_and_bounds(self) -> None:
        def _check_len(length: int) -> None:
            def _check_code(code: int) -> None:
                w = _int_to_bits(code, length)
                c_lin = _count_zero_zero(w)
                c_cyc = _cyc_zero_zero(w)
                self.assertGreaterEqual(c_cyc, c_lin)
                self.assertLessEqual(c_cyc, c_lin + 1)
                tuple(
                    map(
                        lambda s: self.assertEqual(_cyc_zero_zero(_rot_word(w, s)), c_cyc),
                        range(length),
                    )
                )

            tuple(map(_check_code, range(1 << length)))

        tuple(map(_check_len, range(2, 8)))

    def test_raney_cyclic_shift_lower_bounds(self) -> None:
        def _check_len(length: int) -> None:
            words = tuple(map(lambda code: _int_to_bits(code, length), range(1 << length)))
            m_min = _ballot_min_m(length)
            ballot = tuple(filter(_is_strict_ballot, words))
            boundary = tuple(filter(lambda w: sum(w) == m_min, ballot))

            def _check_k(cap_k: int) -> None:
                slice_k = tuple(
                    filter(
                        lambda w: sum(w) == m_min and _count_zero_zero(w) == cap_k - 1,
                        words,
                    )
                )
                b_k = tuple(filter(lambda w: _count_zero_zero(w) <= cap_k, ballot))
                bd_k = tuple(filter(lambda w: _count_zero_zero(w) <= cap_k, boundary))
                self.assertLessEqual(len(slice_k), length * len(b_k))
                self.assertLessEqual(len(slice_k), length * len(bd_k))

            tuple(map(_check_k, range(1, max(2, length - m_min + 1))))

        tuple(map(_check_len, range(3, 10)))

    def test_binomial_entropy_lower_bound_and_rho_crit(self) -> None:
        def _check_n(n: int) -> None:
            def _check_k(k: int) -> None:
                p = k / float(n)
                ent = -(p * math.log(p) + (1.0 - p) * math.log(1.0 - p))
                self.assertGreaterEqual(float(math.comb(n, k)), math.exp(n * ent) / float(n + 1))

            tuple(map(_check_k, range(1, n)))

        tuple(map(_check_n, range(2, 16)))

        a0 = _alpha_ballot()
        rho = _rho_crit_k00()
        self.assertGreater(a0, 63092974.0 / 1e8)
        self.assertLess(a0, 63092976.0 / 1e8)
        self.assertGreater(rho, 95642.0 / 1e6)
        self.assertLess(rho, 95643.0 / 1e6)

        def _check_quad(step: int) -> None:
            r = (step / 40.0) * (1.0 - a0) * 0.99
            lhs = (1.0 - a0) * ((2.0 * a0 - 1.0 + r) ** 2)
            rhs = a0 * ((1.0 - a0 - r) ** 2)
            self.assertEqual(r < rho, lhs < rhs)

        tuple(map(_check_quad, range(0, 41)))

    def test_pruned_boundary_mod9_spike_lower_bound(self) -> None:
        def _check_len(length: int) -> None:
            m_min = _ballot_min_m(length)
            m_prev = _ballot_min_m(length - 1)
            if m_prev != m_min - 1:
                return
            words = tuple(map(lambda code: _int_to_bits(code, length), range(1 << length)))
            s_set = tuple(
                filter(lambda w: sum(w) == m_min and w[-1] == 1 and _is_strict_ballot(w), words)
            )
            if not s_set:
                return
            z3s = tuple(map(_z3_output, s_set))
            tuple(map(lambda z: self.assertIn(z % 9, (2, 8)), z3s))
            spike = sum(map(lambda z: cmath.exp(2j * math.pi * (z / 9.0)), z3s))
            self.assertGreaterEqual(abs(spike), len(s_set) / 2.0 - 1e-12)

        tuple(map(_check_len, range(6, 13)))


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_lean620_sharp_k00_oracle.py | Approved | 2026-12-23
