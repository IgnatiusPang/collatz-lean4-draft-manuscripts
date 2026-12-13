#!/usr/bin/env python3
"""
Campaign 46 Verification Companion:
Damped Ballot-Suffix Bridge 1, Global Bounded-Orbit Antichain & beta=1 Collapse,
and Universal c=1 Valley-Harmonic Core.

Strictly AST-loop-free (0 For/While/ListComp/SetComp/DictComp/GeneratorExp nodes):
all sweeps use map/filter/reduce/itertools pipelines.
"""

from __future__ import annotations

import ast
import functools
import itertools
import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, Tuple


def check_ast_loop_free(path: Path) -> int:
    """Verify zero imperative loop or comprehension AST nodes in this script."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    banned = (ast.For, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    bad = tuple(filter(lambda n: isinstance(n, banned), ast.walk(tree)))
    assert len(bad) == 0, f"Banned AST loop/comprehension nodes found: {len(bad)}"
    return 0


def cramer_params() -> Tuple[float, float, float]:
    p0 = 1.0 / math.log2(3.0)
    q0 = 1.0 - p0
    h2 = -p0 * math.log2(p0) - q0 * math.log2(q0)
    return p0, q0, h2


def srem(M: int, x: int) -> int:
    mod = 1 << M
    r = x % mod
    return r - mod if 2 * r >= mod else r


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def v3(n: int) -> int:
    if n == 0:
        return 10**9
    n = abs(n)

    def step(k: int) -> int:
        return 0 if k % 3 != 0 else 1 + step(k // 3)

    return step(n)


def syr_step(n: int) -> int:
    y = 3 * n + 1
    return y >> v2(y)


def run_dp_damped_check(L: int, xi: int) -> Tuple[float, float, float]:
    """Compute exact (swap3TransferDP, damped_endpoint_sum, R=L//6 slice mass)."""
    p0, q0, h2 = cramer_params()
    inv3_L = pow(3, -1, 1 << L)
    num_blocks = L // 3
    rem_bits = L - 3 * num_blocks
    R = L // 6

    def block_step(dp: Dict[int, float], r: int) -> Dict[int, float]:
        M = L - 3 * r
        mask = (1 << M) - 1
        two_3r1 = 1 << (3 * r + 1)
        two_3r2 = 1 << (3 * r + 2)
        two_3r3 = 1 << (3 * r + 3)

        def weight_for(a: int, b0: int, b1: int, b2: int) -> float:
            s = b0 + b1 + b2
            if s == 1 and two_3r2 < (3**a):
                z = (xi * pow(inv3_L, a + 1, 1 << L)) & mask
                ang = 2.0 * math.pi * z / (1 << M)
                return math.hypot(1.0 + math.cos(-ang) + math.cos(-3.0 * ang), math.sin(-ang) + math.sin(-3.0 * ang)) / 3.0
            if s == 2 and two_3r1 < (3**a):
                z = (xi * pow(inv3_L, a + 2, 1 << L)) & mask
                ang = 2.0 * math.pi * z / (1 << M)
                return math.hypot(1.0 + math.cos(-2.0 * ang) + math.cos(-5.0 * ang), math.sin(-2.0 * ang) + math.sin(-5.0 * ang)) / 3.0
            return 1.0

        def add_from_state(acc: Dict[int, float], item: Tuple[int, float]) -> Dict[int, float]:
            a, val = item

            def add_bit3(acc2: Dict[int, float], bits: int) -> Dict[int, float]:
                b0 = (bits >> 0) & 1
                b1 = (bits >> 1) & 1
                b2 = (bits >> 2) & 1
                valid = (two_3r1 < 3 ** (a + b0)) and (two_3r2 < 3 ** (a + b0 + b1)) and (two_3r3 < 3 ** (a + b0 + b1 + b2))
                if not valid:
                    return acc2
                s = b0 + b1 + b2
                a2 = a + s
                bw = weight_for(a, b0, b1, b2)
                w_tilt = (p0**s) * (q0 ** (3 - s)) * bw
                nxt = dict(acc2)
                nxt[a2] = nxt.get(a2, 0.0) + val * w_tilt
                return nxt

            return functools.reduce(add_bit3, range(8), acc)

        return functools.reduce(add_from_state, dp.items(), {})

    dp_R = functools.reduce(block_step, range(R), {0: 1.0})
    dp_end = functools.reduce(block_step, range(R, num_blocks), dp_R)

    def tail_step(dp: Dict[int, float], m: int) -> Dict[int, float]:
        t = 3 * num_blocks + m

        def add_t(acc: Dict[int, float], item: Tuple[int, float]) -> Dict[int, float]:
            a, val = item

            def add_b(acc2: Dict[int, float], b: int) -> Dict[int, float]:
                if (1 << (t + 1)) >= 3 ** (a + b):
                    return acc2
                w = p0 if b == 1 else q0
                nxt = dict(acc2)
                nxt[a + b] = nxt.get(a + b, 0.0) + val * w
                return nxt

            return functools.reduce(add_b, (0, 1), acc)

        return functools.reduce(add_t, dp.items(), {})

    dp_final = functools.reduce(tail_step, range(rem_bits), dp_end)
    valid_a = tuple(filter(lambda item: (1 << L) < (3 ** item[0]), dp_final.items()))
    swap_from_tilt = (2.0 ** (h2 * L)) * sum(
        map(lambda item: ((q0 / p0) ** (item[0] - L * p0)) * item[1], valid_a)
    )

    def raw_block_step(dp: Dict[int, float], r: int) -> Dict[int, float]:
        M = L - 3 * r
        mask = (1 << M) - 1
        two_3r1 = 1 << (3 * r + 1)
        two_3r2 = 1 << (3 * r + 2)
        two_3r3 = 1 << (3 * r + 3)

        def add_from_state(acc: Dict[int, float], item: Tuple[int, float]) -> Dict[int, float]:
            a, val = item

            def add_bit3(acc2: Dict[int, float], bits: int) -> Dict[int, float]:
                b0 = (bits >> 0) & 1
                b1 = (bits >> 1) & 1
                b2 = (bits >> 2) & 1
                if not ((two_3r1 < 3 ** (a + b0)) and (two_3r2 < 3 ** (a + b0 + b1)) and (two_3r3 < 3 ** (a + b0 + b1 + b2))):
                    return acc2
                s = b0 + b1 + b2
                bw = 1.0
                if s == 1 and two_3r2 < (3**a):
                    z = (xi * pow(inv3_L, a + 1, 1 << L)) & mask
                    ang = 2.0 * math.pi * z / (1 << M)
                    bw = math.hypot(1.0 + math.cos(-ang) + math.cos(-3.0 * ang), math.sin(-ang) + math.sin(-3.0 * ang)) / 3.0
                elif s == 2 and two_3r1 < (3**a):
                    z = (xi * pow(inv3_L, a + 2, 1 << L)) & mask
                    ang = 2.0 * math.pi * z / (1 << M)
                    bw = math.hypot(1.0 + math.cos(-2.0 * ang) + math.cos(-5.0 * ang), math.sin(-2.0 * ang) + math.sin(-5.0 * ang)) / 3.0
                nxt = dict(acc2)
                nxt[a + s] = nxt.get(a + s, 0.0) + val * bw
                return nxt

            return functools.reduce(add_bit3, range(8), acc)

        return functools.reduce(add_from_state, dp.items(), {})

    def raw_tail_step(dp: Dict[int, float], m: int) -> Dict[int, float]:
        t = 3 * num_blocks + m
        return functools.reduce(
            lambda acc, item: functools.reduce(
                lambda acc2, b: acc2
                if (1 << (t + 1)) >= 3 ** (item[0] + b)
                else {**acc2, item[0] + b: acc2.get(item[0] + b, 0.0) + item[1]},
                (0, 1),
                acc,
            ),
            dp.items(),
            {},
        )

    dp_raw = functools.reduce(raw_tail_step, range(rem_bits), functools.reduce(raw_block_step, range(num_blocks), {0: 1.0}))
    swap_direct = sum(dp_raw.values())
    return swap_direct, swap_from_tilt, sum(dp_R.values())


def check_track46a_damped_suffix_and_q_repulsion() -> None:
    """Verify exact damped identity, Bernoulli Binomial peak bound, & q-repulsion."""
    p0, q0, _ = cramer_params()

    def check_L_xi(pair: Tuple[int, int]) -> bool:
        L, xi = pair
        direct, damped, slice_m = run_dp_damped_check(L, xi)
        rel_err = abs(direct - damped) / max(1.0, abs(direct))
        return rel_err < 1e-10 and slice_m >= 0.0

    assert all(map(check_L_xi, ((30, 1), (30, 5), (60, 1), (60, 3))))

    def check_binom_peak(N: int) -> bool:
        max_b = max(
            map(
                lambda k: math.comb(N, k) * (p0**k) * (q0 ** (N - k)),
                range(N + 1),
            )
        )
        return max_b <= 7.0 / math.sqrt(N)

    assert all(map(check_binom_peak, (1, 10, 50, 100, 200, 400)))

    def check_q_repulsion_pair(L: int, r: int, xi: int, T: int) -> bool:
        M = L - 3 * r
        inv3_M = pow(3, -1, 1 << M)
        pts = tuple(
            filter(
                lambda item: item[1] != 0 and 160 * (1 << T) * abs(item[1]) <= (1 << M),
                map(
                    lambda a: (a, srem(M, (xi * pow(inv3_M, a + 1, 1 << M)) & ((1 << M) - 1))),
                    range(int(math.floor(math.log(xi) / math.log(3.0))) + 1, 3 * r + 1),
                ),
            )
        )
        pairs = itertools.combinations(pts, 2)
        return all(
            map(
                lambda pr: (pr[0][1] == (3 ** (pr[1][0] - pr[0][0])) * pr[1][1])
                or (80 * (1 << T) <= 3 ** (pr[1][0] - pr[0][0])),
                pairs,
            )
        )

    assert all(map(lambda r: check_q_repulsion_pair(180, r, 5, 2), range(10, 28)))
    print("Track 46A checks PASSED (exact damped suffix identity, Binom peak <= 7/sqrt(N), q-repulsion).")


def check_track46b_global_bounded_orbit_and_kirchhoff() -> None:
    """Verify globalBoundedOddSet invariance, containment, & Kirchhoff mean eigenvalue."""

    def is_reach_one_bounded(x: int, M: int) -> bool:
        def go(cur: int, seen: frozenset) -> bool:
            if cur == 1:
                return True
            if cur > M or cur in seen:
                return False
            nxt = cur >> 1 if cur % 2 == 0 else (3 * cur + 1) >> 1
            return go(nxt, seen | {cur})

        return go(x, frozenset())

    def is_global_syr_bounded(x: int, M: int) -> bool:
        def go(cur: int, seen: frozenset) -> bool:
            if cur > M:
                return False
            if cur in seen:
                return True
            return go(syr_step(cur), seen | {cur})

        return go(x, frozenset())

    def check_M(M: int) -> bool:
        odds = tuple(range(1, M + 1, 2))
        fm = frozenset(filter(lambda x: is_global_syr_bounded(x, M), odds))
        bm = frozenset(filter(lambda x: is_reach_one_bounded(x, M), odds))
        forward_inv = all(map(lambda x: syr_step(x) in fm, fm))
        contains = bm.issubset(fm)
        return forward_inv and contains and len(fm) > 0

    assert all(map(check_M, (500, 2000, 10000)))

    def kirchhoff_mean_eig(beta: float) -> float:
        return (3.0 ** (beta - 1.0)) / ((2.0**beta) - 1.0)

    assert abs(kirchhoff_mean_eig(1.0) - 1.0) < 1e-12
    assert all(map(lambda b: kirchhoff_mean_eig(b) > 1.0, (0.2, 0.6, 0.81, 0.95, 0.99)))
    assert all(map(lambda b: kirchhoff_mean_eig(b) < 1.0, (1.01, 1.2, 1.5)))
    print("Track 46B checks PASSED (F_M forward-invariant, B_M <= F_M, Kirchhoff eig(1)=1).")


def extract_f2_cycles(c: int, bound_start: int = 1500) -> Tuple[Tuple[Tuple[int, ...], Tuple[int, ...]], ...]:
    """Find scale-matched primitive odd cycles (x_min > c) cleanly without loops."""

    def syr_c(x: int) -> Tuple[int, int]:
        y = 3 * x + c
        a = v2(y)
        return y >> a, a

    def trace_from(start: int) -> Tuple[Tuple[int, ...], Tuple[int, ...]] | None:
        if start % 3 == 0:
            return None

        def step(state: Tuple[int, Tuple[Tuple[int, int], ...], Dict[int, int]]) -> Tuple[Tuple[int, ...], Tuple[int, ...]] | None:
            x, path, pos = state
            if len(path) >= 200 or x > 500000:
                return None
            if x in pos:
                cyc = path[pos[x] :]
                xs = tuple(map(lambda p: p[0], cyc))
                as_ = tuple(map(lambda p: p[1], cyc))
                if min(xs) <= c:
                    return None
                mi = xs.index(min(xs))
                return xs[mi:] + xs[:mi], as_[mi:] + as_[:mi]
            nx, a = syr_c(x)
            npos = {**pos, x: len(path)}
            return step((nx, path + ((x, a),), npos))

        return step((start, (), {}))

    raw = filter(lambda res: res is not None, map(trace_from, range(c + 2, bound_start, 2)))
    dedup = functools.reduce(lambda acc, item: {**acc, item[0]: item}, raw, {})
    return tuple(dedup.values())


def check_track46c_valley_harmonic_and_resonance() -> None:
    """Verify F2 harmonic separation, non-resonant 3-adic forcing, & modular coupling."""

    def inspect_cycle(c: int, cyc: Tuple[Tuple[int, ...], Tuple[int, ...]]) -> Tuple[bool, bool, bool]:
        xs, as_ = cyc
        m = len(xs)
        P = sum(as_)
        valleys = tuple(filter(lambda t: as_[(t - 1) % m] >= 2, range(m)))
        V = len(valleys)

        def valley_data(i: int) -> Tuple[int, int, int, int, int, int]:
            v = valleys[i]
            nxt = valleys[(i + 1) % V]
            h = (nxt - v) % m or m
            d = as_[(nxt - 1) % m] - 1
            u = (xs[v] + c) >> h
            return v, nxt, h, d, u, v3(u)

        vdata = tuple(map(valley_data, range(V)))
        coupling_ok = all(
            map(lambda row: ((1 << row[3]) * xs[row[1]] + c) % (3 ** row[2]) == 0, vdata)
        )
        has_res = any(map(lambda row: row[3] % 2 == 0 and row[2] + row[5] == 1 + v3(row[3] // 2), vdata))
        max_r = max(map(lambda row: row[5], vdata))
        max_d = max(map(lambda row: row[3], vdata))
        res_forcing_ok = has_res or max_r == 0 or (2 * (3 ** (max_r - 1)) <= max_d and max_d <= P - m)
        harm_sum = sum(map(lambda row: (1.0 - 2.0 ** (-row[3])) / xs[row[1]], vdata))
        defect = P * math.log(2.0) - m * math.log(3.0)
        return coupling_ok, res_forcing_ok, (defect > harm_sum)

    f2_5_cyc = ((19, 31, 49), (1, 1, 3))
    c5_coup, c5_res, c5_viol = inspect_cycle(5, f2_5_cyc)
    assert c5_coup and c5_res and c5_viol

    f2_13_cyc = (
        (131, 203, 311, 473, 179, 275, 419, 635, 959, 1445, 1087, 1637, 1231, 1853, 1393),
        (1, 1, 1, 3, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 5),
    )
    c13_coup, c13_res, c13_viol = inspect_cycle(13, f2_13_cyc)
    assert c13_coup and c13_res and c13_viol

    all_c_checks = tuple(
        map(
            lambda c: all(
                map(
                    lambda cyc: (lambda r: r[0] and r[1])(inspect_cycle(c, cyc)),
                    extract_f2_cycles(c, 1200),
                )
            ),
            filter(lambda c: c % 3 != 0, range(5, 50, 2)),
        )
    )
    assert all(all_c_checks)
    print("Track 46C checks PASSED (modular valley coupling, resonance forcing, F2 harmonic separation).")


def main() -> int:
    check_ast_loop_free(Path(__file__))
    check_track46a_damped_suffix_and_q_repulsion()
    check_track46b_global_bounded_orbit_and_kirchhoff()
    check_track46c_valley_harmonic_and_resonance()
    print("CAMPAIGN46_PYTHON_COMPANION_PASS (ast_loop_free=true, banned_nodes=0)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
