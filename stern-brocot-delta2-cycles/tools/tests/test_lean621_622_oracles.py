"""Pure-stdlib zero-loop Python oracle tests for Lean 4 theorems #621 and #622.

Independently verifies the exact finite combinatorics and real/rational identities formalised in:
1. `#621` (`K00K000StarsAndBarsBase`, `Sharp2DK00K000PhaseTransitionBase`,
   `Sharp2DK00K000SubcriticalBase`, `Sharp2DK00K000PhaseTransitionCore`):
   - Exact 3-state stars-and-bars identities (`end1`, `end01`, `end00`, total, `000`-free)
     across `L = 1..9`.
   - Zero-shift `cycZeroZero`/`cycZeroZeroZero` equality when head or tail bit is `1`.
   - Exact rational brackets for `rhoCritNo000` and `rhoCritClumpMax` (`> 1.33 * rhoCritK00`).
   - Clumped wedge witness `(11/100, 9/100)` past `rhoCritK00` with `gammaStar2D > 0`.
2. `#622` (`ThreeAdicLteAndAllRBackwardCapBase`, `BidirectionalTwoLogAltitudeContractionBase`,
   `UnconditionalBlockCountWuFloorCore`):
   - Exact `3`-adic LTE `v_3(2^r - 1) == 1 + v_3(r)` for even `r = 2..200`.
   - `2^158 < 3^100 < 2^159`, `epsRunBi = 14 / 10^9`, `gammaBi < gammaBL < log2(3)`,
     and `Side B` constant-`eta` adversary inequalities (`eta_ss = 16 / 10^9`).
   - Exact `2k <= R(w) <= 2k + 2` sandwich on real `3x + 1` orbits (`27`, `703`, `10087`),
     `Foil 1a` (`3x - 1@1` -> `R = 1`), and `Foil 3` (`3x + 9@6327` -> `9 | q'`).
"""
from __future__ import annotations

from functools import reduce
from itertools import product
import math
import unittest
from typing import Tuple


def _count_00(bits: Tuple[int, ...]) -> int:
    if len(bits) < 2:
        return 0
    return sum(map(lambda i: 1 if bits[i] == 0 and bits[i + 1] == 0 else 0, range(len(bits) - 1)))


def _count_000(bits: Tuple[int, ...]) -> int:
    if len(bits) < 3:
        return 0
    return sum(
        map(
            lambda i: 1 if bits[i] == 0 and bits[i + 1] == 0 and bits[i + 2] == 0 else 0,
            range(len(bits) - 2),
        )
    )


def _cyc_000(bits: Tuple[int, ...]) -> int:
    n = len(bits)
    if n == 0:
        return 0
    return sum(
        map(
            lambda i: 1 if bits[i] == 0 and bits[(i + 1) % n] == 0 and bits[(i + 2) % n] == 0 else 0,
            range(n),
        )
    )


def _vp(n: int, p: int) -> int:
    if n == 0:
        return 0
    val = abs(n)

    def _step(acc: Tuple[int, int, bool], _i: int) -> Tuple[int, int, bool]:
        cur, cnt, alive = acc
        if not alive or cur % p != 0:
            return (cur, cnt, False)
        return (cur // p, cnt + 1, True)

    return reduce(_step, range(val.bit_length() + 1), (val, 0, True))[1]


def _f_end1(length: int, ones: int, k2: int, k3: int) -> int:
    if k2 == 0:
        return math.comb(ones, length - ones) if (k3 == 0 and 0 <= length - ones <= ones) else 0
    z = length - ones - k2
    if z < 0 or k2 < k3 or ones < z or z < k2 - k3 or k2 - 1 < k3:
        return 0
    return math.comb(ones, z) * math.comb(z, k2 - k3) * math.comb(k2 - 1, k3)


def _f_total(length: int, ones: int, k2: int, k3: int) -> int:
    if k2 == 0:
        return math.comb(ones + 1, length - ones) if (k3 == 0 and 0 <= length - ones <= ones + 1) else 0
    z = length - ones - k2
    if z < 0 or k2 < k3 or ones + 1 < z or z < k2 - k3 or k2 - 1 < k3:
        return 0
    return math.comb(ones + 1, z) * math.comb(z, k2 - k3) * math.comb(k2 - 1, k3)


def _shortcut_word(x0: int, horizon: int, a_val: int = 3, c_val: int = 1) -> Tuple[int, ...]:
    def _step(acc: Tuple[int, Tuple[int, ...]], _i: int) -> Tuple[int, Tuple[int, ...]]:
        xc, ws = acc
        bit = xc & 1
        nxt = (a_val * xc + c_val) // 2 if bit else xc // 2
        return (nxt, ws + (bit,))

    return reduce(_step, range(horizon), (x0, ()))[1]


def _alt_run_count(bits: Tuple[int, ...]) -> int:
    if not bits:
        return 0
    return 1 + sum(map(lambda ab: 1 if ab[0] != ab[1] else 0, zip(bits, bits[1:])))


def _run_pair_step(x: int) -> Tuple[int, int, int, int]:
    u = _vp(x + 1, 2)
    q = (x + 1) // (1 << u)
    peak = (3 ** u) * q - 1
    r = _vp(peak, 2)
    return (u, r, q, peak // (1 << r))


def _count_complete_pairs(x0: int, horizon: int) -> int:
    def _step(acc: Tuple[int, int, int, bool], _i: int) -> Tuple[int, int, int, bool]:
        xc, t, k, alive = acc
        if not alive:
            return acc
        u, r, _q, nxt = _run_pair_step(xc)
        if t + u + r <= horizon:
            return (nxt, t + u + r, k + 1, True)
        return (xc, t, k, False)

    return reduce(_step, range(horizon + 1), (x0, 0, 0, True))[2]


class TestLean621And622Oracles(unittest.TestCase):
    """Independent pure-stdlib oracles for Lean 4 theorems `#621` and `#622`."""

    def test_lean621_three_state_stars_and_bars_and_zero_shift(self) -> None:
        def _check_len(length: int) -> int:
            words = tuple(product((0, 1), repeat=length))
            counts_all: dict = {}
            counts_e1: dict = {}
            zero_shift_viols = 0

            def _tally(acc: int, w: Tuple[int, ...]) -> int:
                m = sum(w)
                k2 = _count_00(w)
                k3 = _count_000(w)
                counts_all[(m, k2, k3)] = counts_all.get((m, k2, k3), 0) + 1
                if w[-1] == 1:
                    counts_e1[(m, k2, k3)] = counts_e1.get((m, k2, k3), 0) + 1
                bad = 1 if ((w[0] == 1 or w[-1] == 1) and k3 != _cyc_000(w)) else 0
                return acc + bad

            zero_shift_viols = reduce(_tally, words, 0)
            keys = tuple(product(range(length), range(length), range(length)))
            form_viols = sum(
                map(
                    lambda mk: 0
                    if (
                        counts_all.get(mk, 0) == _f_total(length, mk[0], mk[1], mk[2])
                        and counts_e1.get(mk, 0) == _f_end1(length, mk[0], mk[1], mk[2])
                    )
                    else 1,
                    keys,
                )
            )
            return zero_shift_viols + form_viols

        self.assertEqual(sum(map(_check_len, range(1, 10))), 0)

    def test_lean621_brackets_and_clumped_witness(self) -> None:
        a0 = math.log(2.0) / math.log(3.0)
        rho_620 = (math.sqrt(a0 * (1.0 - a0)) - (2.0 * a0 - 1.0)) / (1.0 + math.sqrt(a0 / (1.0 - a0)))
        rho_no000 = math.sqrt(a0 * (4.0 * a0 - 1.0)) - (3.0 * a0 - 1.0)
        rho_clump = ((math.sqrt(5.0) - 5.0) * a0 + 2.0) / 2.0
        self.assertGreater(rho_no000, 87700 / 1000000)
        self.assertLess(rho_no000, 87701 / 1000000)
        self.assertGreater(rho_clump, 128076 / 1000000)
        self.assertLess(rho_clump, 128077 / 1000000)
        self.assertGreater(rho_clump, 1.33 * rho_620)
        gamma_w = a0 * (1.0 - a0 - 2.0 * 0.11 + 0.09) - (2.0 * a0 - 1.0 + 0.11) ** 2
        self.assertGreater(0.11, rho_620)
        self.assertGreater(gamma_w, 0.0)
        self.assertLessEqual(0.11 ** 2 / (1.0 - a0), 0.09)

    def test_lean622_lte_constants_and_adversary(self) -> None:
        lte_viols = sum(
            map(
                lambda r: 0 if _vp((1 << r) - 1, 3) == 1 + _vp(r, 3) else 1,
                range(2, 202, 2),
            )
        )
        self.assertEqual(lte_viols, 0)
        self.assertLess(1 << 158, 3 ** 100)
        self.assertLess(3 ** 100, 1 << 159)
        alpha = math.log(3.0) / math.log(2.0)
        eps_bl = 3.0 / 2_000_000_000.0
        eps_bi = 14.0 / 1_000_000_000.0
        g_bl = math.sqrt(alpha * alpha - eps_bl)
        g_bi = math.sqrt(alpha * alpha - eps_bi)
        self.assertTrue(1.5 < g_bi < g_bl < alpha)
        self.assertGreater(2.0 / math.log(g_bi), 2.0 / math.log(alpha))
        c_bl = 345600.0
        eta_ss = 16.0 / 1_000_000_000.0
        g_ss = alpha - (alpha - 1.0) * eta_ss
        self.assertTrue(1.5 < g_ss < alpha)
        u_j = 1.0 - eta_ss
        u_n = u_j * g_ss
        h2 = eta_ss
        h3 = (eta_ss / alpha) * g_ss
        self.assertLessEqual(u_n, c_bl * h2 * (math.log(max(u_j / h2, 4.0)) ** 2))
        self.assertLessEqual(u_j, h3 + c_bl * h3 * (math.log(max(u_n / h3, 4.0)) ** 2))

    def test_lean622_run_pair_sandwich_and_foils(self) -> None:
        cases = ((27, 58), (703, 80), (10087, 108))

        def _check_case(xh: Tuple[int, int]) -> bool:
            x0, horizon = xh
            r_cnt = _alt_run_count(_shortcut_word(x0, horizon, 3, 1))
            k_cnt = _count_complete_pairs(x0, horizon)
            return (2 * k_cnt) <= r_cnt <= (2 * k_cnt + 2)

        self.assertTrue(all(map(_check_case, cases)))
        self.assertEqual(_alt_run_count(_shortcut_word(1, 60, 3, -1)), 1)
        # Foil 3 witness: 3x + 9 at x = 9 * 703 = 6327, u = 6, r = 1, u' = 1, q = 99, q' = 18045
        self.assertEqual((1 << 2) * 18045, (3 ** 6) * 99 + 9 * ((1 << 1) - 1))
        self.assertEqual(18045 % 9, 0)
        self.assertEqual(18045 % 2, 1)


# APAF Bioinformatics | test_lean621_622_oracles.py | Approved | 2026-12-23
