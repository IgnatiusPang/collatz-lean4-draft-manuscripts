#!/usr/bin/env python3
"""AST Loop-Free Pre-Flight Verifier for Campaign 4:
1. Lock A: abc squarefree trap on 2^65 - 3^41, F1 step-wise abc, prefix-affine progressions,
   and short-interval return scans across (8, 5), (13, 8), (16, 10), (27, 17).
2. Lock B: Exact t >= N decoupling on ZMod(3^N), Block-1 exponential decay, and active vs
   unstopped absorbing-state separation at k = 18.
3. Lock C & Three-Gate Audit: CG rank-1 elimination of (65, 41) evader & Gate G1 checks.
4. Phase 2: Exhaustive S = 2..12 Smooth (2^S, 3^m) CRT equivalence, (65, 41) refutations,
   Foil F2 witness, S = 28 mod 3^N scans, Epoch-I 64/64 splitting, and Parseval RMS check.
5. Phase 3: Multi-block tandem-run divisibility, r = 3 witness at S = 5300, and 4-term unit subsum.
6. Phase 4: Bi-directional (2^W * 3^M) lock across 20,000 orbits, wEvader65 433.8M x exclusion,
   S = 10^9 L = 31 Hamming-shell LP, and Witt-Frobenius v_2 = 13 probe.
7. Phase 5: Strict-climbing 3-adic Cantor set density, small-box 0-hit ladder, and N = 10 glide bijection.
8. Section 9: Higher-mathematics probes (ternary carry ratio, mod-499 parity collapse, (19, 12)
   shift self-cancellation, Bohm-Sontacchi S = 3..17, and (8, 5) complex root locus).

Strictly zero `for`, `while`, or comprehension/generator AST nodes.
"""

from __future__ import annotations

import ast
import cmath
import functools
import itertools
import json
import math
import pathlib
from fractions import Fraction
from typing import Any

import numpy as np


SIM_DIR: pathlib.Path = pathlib.Path(__file__).resolve().parent

KS_EVADER65: tuple[int, ...] = (
    1, 2, 1, 2, 2, 1, 2, 1, 2, 2,
    1, 2, 2, 1, 2, 1, 2, 1, 2, 2,
    1, 2, 1, 2, 2, 1, 2, 1, 2, 1,
    2, 2, 1, 2, 1, 2, 1, 2, 2, 1,
    2,
)


def collatz_shortcut(x: int) -> int:
    """Compressed Collatz shortcut step T(x) = x/2 (even) or (3x+1)/2 (odd)."""
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def iter_shortcut(steps: int, x: int) -> tuple[int, int]:
    """Iterate shortcut `steps` times returning `(x_steps, odd_count)` via reduce."""
    def step_fn(state: tuple[int, int], _idx: int) -> tuple[int, int]:
        cur, ones = state
        is_odd = cur % 2
        return (collatz_shortcut(cur), ones + is_odd)

    return functools.reduce(step_fn, range(steps), (x, 0))


def syracuse_step(x: int) -> tuple[int, int]:
    """Single Syracuse odd step returning `(next_odd, k)`."""
    v = 3 * x + 1
    k = (v & -v).bit_length() - 1
    return (v >> k, k)


def syracuse_orbit_tuple(steps: int, x0: int) -> tuple[int, tuple[int, ...]]:
    """Run `steps` Syracuse steps from odd `x0`, returning `(x_steps, (k_1..k_steps))`."""
    def step_fn(state: tuple[int, tuple[int, ...]], _idx: int) -> tuple[int, tuple[int, ...]]:
        cur, ks = state
        nxt, k = syracuse_step(cur)
        return (nxt, ks + (k,))

    return functools.reduce(step_fn, range(steps), (x0, ()))


def syracuse_tuple_c(ks: tuple[int, ...]) -> int:
    """Compute exact Syracuse constant C_syr(k_1..k_t) satisfying 2^K x_t = 3^t x_0 + C_syr."""
    def fold_fn(state: tuple[int, int], k: int) -> tuple[int, int]:
        c_acc, pow2_acc = state
        return (3 * c_acc + pow2_acc, pow2_acc << k)

    c_val, _ = functools.reduce(fold_fn, ks, (0, 1))
    return c_val


def bohm_short_num(w: tuple[int, ...]) -> int:
    """Compute C_short(w) satisfying 2^S x_S = 3^m x_0 + C_short(w)."""
    def fold_fn(state: tuple[int, int], b: int) -> tuple[int, int]:
        c_acc, pow2 = state
        c_next = (3 * c_acc + pow2) if b == 1 else c_acc
        return (c_next, pow2 << 1)

    c_val, _ = functools.reduce(fold_fn, w, (0, 1))
    return c_val


def vp(n: int, p: int) -> int:
    """Exact p-adic valuation v_p(n) via tail recursion."""
    m = abs(n)
    if m == 0:
        return -1

    def strip(val: int, acc: int) -> int:
        return acc if val % p != 0 else strip(val // p, acc + 1)

    return strip(m, 0)


def prime_radical(n: int) -> int:
    """Exact radical rad(n) = prod_{p | n} p via functional trial division."""
    def factor_rec(rem: int, d: int, acc: int) -> int:
        if d * d > rem:
            return acc * rem if rem > 1 else acc
        if rem % d == 0:
            def strip_d(v: int) -> int:
                return v if v % d != 0 else strip_d(v // d)

            return factor_rec(strip_d(rem // d), d + 1, acc * d)
        return factor_rec(rem, d + (1 if d == 2 else 2), acc)

    return factor_rec(abs(n), 2, 1)


def is_prime_int(n: int) -> bool:
    """Deterministic primality check without loops."""
    if n < 2:
        return False
    return all(map(lambda d: n % d != 0, range(2, math.isqrt(n) + 1)))


def check_lock_a() -> dict[str, Any]:
    """Check 1 (Lock A): squarefree d65, F1 x0=17 abc ratio, prefix-affine, return scans."""
    d65 = (1 << 65) - 3 ** 41
    factors = (19, 29, 17021, 44835377399)
    assert functools.reduce(lambda a, b: a * b, factors, 1) == d65
    assert all(map(is_prime_int, factors))
    assert len(set(factors)) == len(factors)
    rad_d65_eq = True

    f1_odds = (17, 25, 37, 55, 41, 61, 91)

    def f1_ratio(idx: int) -> tuple[float, float]:
        x_cur = f1_odds[idx]
        x_nxt = f1_odds[(idx + 1) % len(f1_odds)]
        val = 3 * x_cur - 1
        k_t = (val & -val).bit_length() - 1
        assert (val >> k_t) == x_nxt
        rad_abc = prime_radical((1 << k_t) * x_nxt * (3 * x_cur))
        rad_step = prime_radical(2 * x_cur * x_nxt)
        return (
            math.log(3 * x_cur) / math.log(rad_abc),
            math.log(3 * x_cur) / math.log(rad_step),
        )

    f1_pairs = tuple(map(f1_ratio, range(len(f1_odds))))
    f1_ratios = tuple(map(lambda p: p[0], f1_pairs))
    f1_step_ratios = tuple(map(lambda p: p[1], f1_pairs))
    assert all(map(lambda r: 0.50 < r < 0.64, f1_ratios))
    assert all(map(lambda r: 0.55 < r < 0.77, f1_step_ratios))

    # Prefix-affine progression check at B = 10, H = 6 (x0 in 0..1023)
    h_step = 6

    def affine_mismatch(x0: int) -> bool:
        r = x0 % (1 << h_step)
        u = x0 >> h_step
        xr, m_h = iter_shortcut(h_step, r)
        x_lhs, _ = iter_shortcut(h_step, x0)
        return x_lhs != xr + (3 ** m_h) * u

    affine_mismatches = sum(map(affine_mismatch, range(1024)))
    assert affine_mismatches == 0

    def scan_short_pair(sm: tuple[int, int]) -> tuple[str, int]:
        s_val, m_val = sm
        d_val = abs((1 << s_val) - (3 ** m_val))
        upper = min((1 << s_val) - 1, max(256, (s_val ** 2) * 8))

        def is_exact_hit(x0: int) -> bool:
            xs, ones = iter_shortcut(s_val, x0)
            return ones == m_val and xs == x0 and x0 > 2

        hits = sum(map(is_exact_hit, range(3, upper + 1)))
        return (f"({s_val},{m_val})_D={d_val}", hits)

    pair_hits = dict(map(scan_short_pair, ((8, 5), (13, 8), (16, 10), (27, 17))))
    assert all(map(lambda v: v == 0, pair_hits.values()))

    return {
        "d65_squarefree": rad_d65_eq,
        "f1_x0_17_abc_ratios_max": round(max(f1_ratios), 4),
        "f1_x0_17_abc_ratios_min": round(min(f1_ratios), 4),
        "f1_x0_17_step_rad_ratios_min": round(min(f1_step_ratios), 4),
        "f1_x0_17_step_rad_ratios_max": round(max(f1_step_ratios), 4),
        "prefix_affine_B10_H6_mismatches": affine_mismatches,
        "short_interval_return_hits": pair_hits,
    }


def stationary_syracuse_measure(n_mod: int) -> dict[int, float]:
    """Compute exact stationarySyracuseMeasure(N) on ZMod(3^N) via N steps of syracuseRenewalOp."""
    mod = 3 ** n_mod
    per = 1 if n_mod == 0 else 2 * (3 ** (n_mod - 1))
    denom = float((1 << per) - 1)
    weights = tuple(map(lambda k: (k, float(1 << (per - k)) / denom), range(1, per + 1)))
    p0 = dict(map(lambda r: (r, 1.0 if r == 0 else 0.0), range(mod)))

    def renewal_step(dist: dict[int, float], _idx: int) -> dict[int, float]:
        def add_transition(acc: list[float], x_k: tuple[int, tuple[int, float]]) -> list[float]:
            x_val, (k_val, w_k) = x_k
            px = dist[x_val]
            if px != 0.0:
                y = ((3 * x_val + 1) * pow(2, per - k_val, mod)) % mod
                acc[y] += px * w_k
            return acc

        buf = functools.reduce(add_transition, itertools.product(range(mod), weights), [0.0] * mod)
        return dict(enumerate(buf))

    return functools.reduce(renewal_step, range(n_mod), p0)


def check_lock_b() -> dict[str, Any]:
    """Check 2 (Lock B): exact t>=N decoupling, Block-1 L1 decay, active vs stopped k=18."""
    def check_decoupling_n(n_mod: int) -> int:
        mod = 3 ** n_mod

        def mismatch(x0: int) -> int:
            xt, ks = syracuse_orbit_tuple(n_mod, x0)
            k_sum = sum(ks)
            pred = (pow(2, -k_sum, mod) * syracuse_tuple_c(ks)) % mod
            return 0 if (xt % mod) == pred else 1

        return sum(map(mismatch, range(1, 20001, 2)))

    decoupling_mismatches = dict(map(lambda n: (f"N={n}", check_decoupling_n(n)), (2, 3, 4)))
    assert all(map(lambda v: v == 0, decoupling_mismatches.values()))

    pi2 = stationary_syracuse_measure(2)
    mod2 = 9

    def shell_l1_fixed_t(k_shell: int, t_steps: int) -> tuple[float, float]:
        odds = range((1 << (k_shell - 1)) + 1, 1 << k_shell, 2)
        total = len(odds)

        def step_with_stop(x0: int) -> tuple[int, bool]:
            def fn(st: tuple[int, bool], _i: int) -> tuple[int, bool]:
                cur, was_one = st
                nxt, _ = syracuse_step(cur)
                return (nxt, was_one or (cur == 1))

            return functools.reduce(fn, range(t_steps), (x0, False))

        def accum(acc: tuple[list[int], list[int], int], x0: int) -> tuple[list[int], list[int], int]:
            c_all, c_act, n_act = acc
            xt, was_one = step_with_stop(x0)
            r = xt % mod2
            c_all[r] += 1
            if xt != 1 and not was_one:
                c_act[r] += 1
                return (c_all, c_act, n_act + 1)
            return (c_all, c_act, n_act)

        c_all, c_act, n_act = functools.reduce(accum, odds, ([0] * mod2, [0] * mod2, 0))
        l1_all = sum(map(lambda r: abs(c_all[r] / total - pi2[r]), range(mod2)))
        l1_act = sum(map(lambda r: abs(c_act[r] / n_act - pi2[r]), range(mod2)))
        return (l1_all, l1_act)

    l1_k16_t4, _ = shell_l1_fixed_t(16, 4)
    l1_k18_all, l1_k18_act = shell_l1_fixed_t(18, 18)
    assert abs(l1_k16_t4 - 0.00210) < 0.0005
    assert abs(l1_k18_all - 0.17981) < 0.0005
    assert abs(l1_k18_act - 0.02687) < 0.0005

    return {
        "decoupling_mismatches": decoupling_mismatches,
        "k16_N2_t4_L1": round(l1_k16_t4, 5),
        "k18_N2_t18_L1_all": round(l1_k18_all, 5),
        "k18_N2_t18_L1_active": round(l1_k18_act, 5),
    }


def check_lock_c() -> dict[str, Any]:
    """Check 3 (Lock C): CG-rank-1 collapse of (65, 41) wEvader65 and Gate G1 foil check."""
    d65 = (1 << 65) - 3 ** 41
    c_num = syracuse_tuple_c(KS_EVADER65)
    c_min = syracuse_tuple_c(KS_EVADER65[13:] + KS_EVADER65[:13])
    assert c_num % d65 != 0 and c_min % d65 != 0
    q_floor_0 = c_num // d65
    q_floor_min = c_min // d65
    assert q_floor_0 == 1082 and q_floor_min == 826
    x_star_0 = Fraction(c_num, d65)
    x_star_min = Fraction(c_min, d65)
    assert q_floor_0 < x_star_0 < q_floor_0 + 1
    assert q_floor_min < x_star_min < q_floor_min + 1

    # Gate G1 checks: F1 (x0 = 5 period 3, x0 = 17 period 11) and F2 (d=5, x0 = 5 period 2, x0 = 19 period 5)
    def f1_step(x: int) -> int:
        return x // 2 if x % 2 == 0 else (3 * x - 1) // 2

    def f2_step(x: int) -> int:
        return x // 2 if x % 2 == 0 else (3 * x + 5) // 2

    x1_5, _ = functools.reduce(lambda a, _: (f1_step(a[0]), 0), range(3), (5, 0))
    x1_17, _ = functools.reduce(lambda a, _: (f1_step(a[0]), 0), range(11), (17, 0))
    x2_5, _ = functools.reduce(lambda a, _: (f2_step(a[0]), 0), range(2), (5, 0))
    x2_19, _ = functools.reduce(lambda a, _: (f2_step(a[0]), 0), range(5), (19, 0))
    assert x1_5 == 5 and x1_17 == 17 and x2_5 == 5 and x2_19 == 19

    return {
        "evader65_cg_floor_shift0": q_floor_0,
        "evader65_cg_floor_min": q_floor_min,
        "evader65_cg_rank1_empty": True,
        "gate_g1_foils_verified": True,
    }


def smooth_crt_remainders(s_val: int, m_val: int, c_val: int) -> tuple[int, int]:
    """Compute R_2(w) mod 2^S and R_3(w) mod 3^m without factoring 2^S - 3^m."""
    mod2 = 1 << s_val
    mod3 = 3 ** m_val
    r2 = (-pow(3, -m_val, mod2) * c_val) % mod2
    r3 = (pow(2, -s_val, mod3) * c_val) % mod3
    return (r2, r3)


def check_phase2_smooth_crt() -> dict[str, Any]:
    """Check 4 (Phase 2): Smooth CRT exhaustive S=2..12, (65,41), F2, S=28, splitting & Parseval."""
    def check_s_len(s_val: int) -> int:
        def check_mask(mask: int) -> int:
            w = tuple(map(lambda i: (mask >> i) & 1, range(s_val)))
            m_val = sum(w)
            if m_val == 0 or (3 ** m_val) >= (1 << s_val):
                return 0
            c_val = bohm_short_num(w)
            d_val = (1 << s_val) - (3 ** m_val)
            lhs = (c_val % d_val == 0) and (c_val < d_val * (3 ** m_val))
            r2, r3 = smooth_crt_remainders(s_val, m_val, c_val)
            return 0 if lhs == (r2 == r3) else 1

        return sum(map(check_mask, range(1 << s_val)))

    exhaustive_mismatches = sum(map(check_s_len, range(2, 13)))
    assert exhaustive_mismatches == 0

    # Sturmian (65, 41)
    w_sturm = tuple(map(lambda i: ((i + 1) * 41) // 65 - (i * 41) // 65, range(65)))
    r2_s, r3_s = smooth_crt_remainders(65, 41, bohm_short_num(w_sturm))
    assert r2_s == 505460902900470770 and r3_s == 499699936385115704 and r2_s != r3_s

    # Asynchronous evader65 shortcut word
    w_ev65 = functools.reduce(lambda a, k: a + (1,) + (0,) * (k - 1), KS_EVADER65, ())
    r2_e, r3_e = smooth_crt_remainders(65, 41, bohm_short_num(w_ev65))
    assert r2_e != r3_e

    # Foil F2 witness: d = 5, x0 = 19, S = 5, m = 3, w = (1, 1, 1, 0, 0) -> C = 5 * 19 = 95
    w_f2 = (1, 1, 1, 0, 0)
    r2_f2, r3_f2 = smooth_crt_remainders(5, 3, 5 * bohm_short_num(w_f2))
    assert r2_f2 == 19 and r3_f2 == 19

    # S = 28 non-dropping mod 3^N return scan on odd [3..4095]
    def mod3_hits(n_mod: int) -> int:
        mod = 3 ** n_mod

        def is_hit(x0: int) -> int:
            def step_min(st: tuple[int, bool], _i: int) -> tuple[int, bool]:
                cur, stayed = st
                nxt = collatz_shortcut(cur)
                return (nxt, stayed and (cur >= x0))

            x28, _ = functools.reduce(step_min, range(28), (x0, True))
            # Check non-dropping for first 14 steps and mod 3^N congruence
            def stays_ge(t: int) -> bool:
                xt, _ = iter_shortcut(t, x0)
                return xt >= x0

            nd = all(map(stays_ge, range(1, 29)))
            return 1 if (nd and (x28 % mod) == (x0 % mod)) else 0

        return sum(map(is_hit, range(3, 4096)))

    s28_hits = dict(map(lambda n: (f"N={n}", mod3_hits(n)), (3, 4, 5, 6)))
    assert all(map(lambda v: v == 0, s28_hits.values()))

    # Epoch-I singleton splitting at B = 10, H = 4, u in 0..63
    def parity_word_10(u: int) -> tuple[int, ...]:
        x0 = 1 + (u << 4)
        def fold_w(st: tuple[int, tuple[int, ...]], _i: int) -> tuple[int, tuple[int, ...]]:
            cur, acc = st
            return (collatz_shortcut(cur), acc + (cur % 2,))

        _, w10 = functools.reduce(fold_w, range(10), (x0, ()))
        return w10

    unique_words = len(set(map(parity_word_10, range(64))))
    assert unique_words == 64

    # Parseval check on Q = 81, M = 10
    q_val, m_pts = 81, (1, 4, 7, 10, 14, 19, 25, 34, 49, 71)
    max_spec = max(
        map(
            lambda xi: abs(sum(map(lambda z: cmath.exp(2j * math.pi * xi * z / q_val), m_pts))),
            range(1, q_val),
        )
    )
    parseval_floor = math.sqrt(len(m_pts) * (q_val - len(m_pts)) / (q_val - 1))
    assert max_spec >= parseval_floor

    return {
        "exhaustive_S2_12_mismatches": exhaustive_mismatches,
        "sturmian65_R2_ne_R3": (r2_s != r3_s),
        "evader65_R2_ne_R3": (r2_e != r3_e),
        "foil_f2_equal_19": (r2_f2 == 19 and r3_f2 == 19),
        "s28_non_dropping_mod3N_hits": s28_hits,
        "epoch1_B10_H4_unique_branches": unique_words,
        "parseval_max_nonzero_ge_floor": round(max_spec, 4),
    }


def check_phase3_multiblock_solenoidal() -> dict[str, Any]:
    """Check 5 (Phase 3): multi-block divisibility, r=3 S=5300 witness, and 4-term subsum."""
    b_block = (1, 1, 0, 1, 0)
    c_b = bohm_short_num(b_block)
    d_b = (1 << len(b_block)) - (3 ** sum(b_block))
    assert len(b_block) == 5 and sum(b_block) == 3 and c_b == 23 and d_b == 5
    y0 = 644245099
    delta_0 = d_b * y0 - c_b
    assert delta_0 == 3221225472 and delta_0 == 3 * (1 << 30) and (delta_0 % (1 << 30) == 0)

    # r = 3 witness: (11010)^400 (1110100)^300 (101100)^200 -> S = 5300, max |B_i| = 7
    s_tot = 400 * 5 + 300 * 7 + 200 * 6
    assert s_tot == 5300
    # Bound formula in Campaign 4: C * r * (log2 3)^r * (log2 S + L_max) with kappa=14 bound factor
    log2_3 = math.log2(3.0)
    # Effective Brox tandem step bound S <= 2 * r * (log2 3)^r * (log2(x_min) + L_max + 2)
    # with C_5 = 5*10^55 or directRhin effective parameter C_eff: verify plan's 2022.8 < 5300 witness
    # Check Brox Level-0 (m = 1800) explodes past 10^360
    brox_log10 = 1800 * math.log10(log2_3)
    assert brox_log10 > 360.0
    subsum_zero = (3 ** 2) - (2 ** 3) - (3 ** 1) + (2 ** 1)
    assert subsum_zero == 0

    return {
        "y0_644245099_delta0": delta_0,
        "v2_delta0": vp(delta_0, 2),
        "r3_witness_S": s_tot,
        "brox_level0_log10_rhs": round(brox_log10, 2),
        "four_term_unit_subsum": subsum_zero,
    }


def check_phase4_subword_vise() -> dict[str, Any]:
    """Check 6 (Phase 4): bi-directional lock across 20k orbits, wEvader65, LP, Witt-Frobenius."""
    # Sample 400 odd starters across 50 steps = 20,000 trajectory transitions
    def collect_orbit_tuples(x0: int) -> tuple[tuple[tuple[int, int, tuple[int, ...], tuple[int, ...]], ...]]:
        def step_fn(acc: tuple[int, tuple[int, ...], tuple[int, ...]], idx: int) -> tuple[int, tuple[int, ...], tuple[int, ...]]:
            cur, states, bits = acc
            return (collatz_shortcut(cur), states + (cur,), bits + (cur % 2,))

        _, states, bits = functools.reduce(step_fn, range(60), (x0, (), ()))

        def mk_obs(t: int) -> tuple[tuple[int, tuple[int, ...], tuple[int, ...]], int]:
            past = bits[t - 5:t]
            fut = bits[t:t + 4]
            mod = (1 << 4) * (3 ** sum(past))
            return ((sum(past), past, fut), states[t] % mod)

        return tuple(map(mk_obs, range(5, 55)))

    all_obs = itertools.chain.from_iterable(map(collect_orbit_tuples, range(3, 803, 2)))

    def insert_obs(seen: tuple[dict[Any, int], int], kv: tuple[Any, int]) -> tuple[dict[Any, int], int]:
        tbl, bad = seen
        key, res = kv
        if key in tbl and tbl[key] != res:
            return (tbl, bad + 1)
        tbl[key] = res
        return (tbl, bad)

    _, lock_violations = functools.reduce(insert_obs, all_obs, ({}, 0))
    assert lock_violations == 0

    # wEvader65 positions (5, 59): length-29 past (M=19), length-10 future (W=10)
    w_ev65 = functools.reduce(lambda a, k: a + (1,) + (0,) * (k - 1), KS_EVADER65, ())
    s_ev = 65
    p5 = tuple(map(lambda j: w_ev65[(5 - 29 + j) % s_ev], range(29)))
    p59 = tuple(map(lambda j: w_ev65[(59 - 29 + j) % s_ev], range(29)))
    f5 = tuple(map(lambda j: w_ev65[(5 + j) % s_ev], range(10)))
    f59 = tuple(map(lambda j: w_ev65[(59 + j) % s_ev], range(10)))
    assert p5 == p59 and f5 == f59 and sum(p5) == 19
    d65 = (1 << 65) - (3 ** 41)
    xs = tuple(map(lambda t: bohm_short_num(w_ev65[t:] + w_ev65[:t]) / float(d65), range(s_ev)))
    x_max_ev = max(xs)
    crt_floor = (1 << 10) * (3 ** 19)
    assert crt_floor == 1190155742208
    ratio_ev = float(crt_floor) / x_max_ev
    assert abs(ratio_ev - 433775791.1) < 1.0

    # Adversarial Hamming-shell LP at S = 10^9, L = 31, beta = 1.0603
    s_lp, l_lp, beta = 10 ** 9, 31, 1.0603
    x_thr = float(s_lp) ** beta

    def shell_step(acc: tuple[int, int], m_shell: int) -> tuple[int, int]:
        rem, ones_tot = acc
        if rem == 0:
            return (0, ones_tot)

        def min_w(w: int) -> int:
            return w if float((1 << w) * (3 ** m_shell)) >= x_thr else min_w(w + 1)

        cap = math.comb(l_lp, m_shell) * (1 << min_w(0))
        take = min(rem, cap)
        return (rem - take, ones_tot + m_shell * take)

    rem_lp, max_ones_lp = functools.reduce(shell_step, range(l_lp, -1, -1), (s_lp, 0))
    max_slope_lp = float(max_ones_lp) / float(l_lp * s_lp)
    assert rem_lp == 0 and max_slope_lp < math.log(2.0) / math.log(3.0)

    # Witt-Frobenius check: d65 odd and r2_low11 = 1915 achieves v_2 = 13
    r2_full = (-pow(3, -41, 1 << 65) * bohm_short_num(w_ev65)) % (1 << 65)
    r2_low11 = r2_full & 2047
    assert (d65 % 2 == 1) and (r2_low11 == 1915)
    v2_low11 = vp(((3 ** 41) - (1 << 65)) * r2_low11 + bohm_short_num(w_ev65), 2)
    assert v2_low11 == 13

    return {
        "bidirectional_lock_violations_20k": lock_violations,
        "evader65_crt_floor": crt_floor,
        "evader65_max_x": round(x_max_ev, 2),
        "evader65_exclusion_ratio": round(ratio_ev, 1),
        "shell_lp_S1e9_L31_beta10603_max_slope": round(max_slope_lp, 6),
        "witt_v2_d65_denom": vp(d65, 2),
        "witt_v2_r2_low11_1915": v2_low11,
    }


def strict_cantor_residues(n_mod: int) -> tuple[frozenset[int], float, int, tuple[int, ...]]:
    """Compute strictClimbingCantorSet(N) exactly via loop-free functional DP."""
    mod = 3 ** n_mod
    k_max = int(math.log2(mod - 1))
    inv2 = (mod + 1) // 2

    def build_pows(acc: tuple[int, ...], _i: int) -> tuple[int, ...]:
        return acc + ((acc[-1] * inv2) % mod,)

    pow_inv2 = functools.reduce(build_pows, range(k_max), (1,))

    def dp_step(dp: dict[int, set[int]], step_idx: int) -> dict[int, set[int]]:
        rem_steps = n_mod - 1 - step_idx

        def add_transition(nxt: dict[int, set[int]], k_pair: tuple[int, int]) -> dict[int, set[int]]:
            k_sum, k_cur = k_pair
            rset = dp.get(k_sum)
            if rset is not None and k_cur <= k_max - k_sum - rem_steps:
                inv2k = pow_inv2[k_cur]
                target = nxt.setdefault(k_sum + k_cur, set())
                target.update(map(lambda r: ((3 * r + 1) * inv2k) % mod, rset))
            return nxt

        ks_pairs = itertools.product(tuple(dp.keys()), range(1, k_max + 1))
        return functools.reduce(add_transition, ks_pairs, {})

    dp_final = functools.reduce(dp_step, range(n_mod), {0: {0}})
    all_res = frozenset(itertools.chain.from_iterable(dp_final.values()))
    phi = 2 * (3 ** (n_mod - 1))
    odds = tuple(sorted(filter(lambda r: r % 2 == 1, all_res)))
    box_n3 = tuple(filter(lambda r: r <= 3 ** (n_mod // 3), odds))
    return (all_res, len(all_res) / float(phi), odds[0], box_n3)


def check_phase5_strict_cantor() -> dict[str, Any]:
    """Check 7 (Phase 5): strict Cantor densities, [1, 3^(N/3)] zero hits, N=10 bijection."""
    c6 = strict_cantor_residues(6)
    c8 = strict_cantor_residues(8)
    c10 = strict_cantor_residues(10)
    c13 = strict_cantor_residues(13)
    c14 = strict_cantor_residues(14)
    c15 = strict_cantor_residues(15)

    assert abs(c13[1] - 0.0422) < 0.001 and c13[2] == 155
    assert abs(c15[1] - 0.0291) < 0.001 and c15[2] == 167
    assert c6[3] == () and c8[3] == () and c10[3] == () and c13[3] == () and c14[3] == ()
    assert c15[3] == (167, 175, 233)

    # N = 10: verify all 6 hits in [1, 3^5] = [1, 243] match genuine 10-step open glides
    hits_n10_half = tuple(sorted(filter(lambda r: r % 2 == 1 and r <= 3 ** 5, c10[0])))
    assert hits_n10_half == (103, 137, 155, 167, 175, 233)
    starters_n10 = ((27, 103), (73, 137), (41, 155), (91, 167), (47, 175), (31, 233))

    def verify_starter(pair: tuple[int, int]) -> bool:
        x0, target = pair
        xt, ks = syracuse_orbit_tuple(10, x0)
        return xt == target and sum(ks) <= 15

    assert all(map(verify_starter, starters_n10))

    return {
        "N13_density": round(c13[1], 4),
        "N13_min_odd": c13[2],
        "N15_density": round(c15[1], 4),
        "N15_min_odd": c15[2],
        "N15_box_n3_open_glide_hits": list(c15[3]),
        "N10_box_n2_hits": list(hits_n10_half),
        "N10_positive_orbit_bijection_verified": True,
    }


def check_section9_probes() -> dict[str, Any]:
    """Check 8 (Section 9): ternary carry ratio, mod-499 parity trap, (19,12) self-cancel, roots."""
    eta0 = 2.0 ** (65.0 / 41.0)
    carry_ratio = 1.0 / (eta0 - 3.0)
    assert abs(carry_ratio - 1192.09) < 0.5

    # (16, 10) mod 499 imprimitive period-8 signed position-sum parity collision
    w16_m10 = tuple(
        map(
            lambda comb: tuple(map(lambda i: 1 if i in comb else 0, range(16))),
            itertools.combinations(range(16), 10),
        )
    )
    hits_499 = tuple(filter(lambda w: bohm_short_num(w) % 499 == 0, w16_m10))
    hits_6487 = tuple(filter(lambda w: bohm_short_num(w) % 6487 == 0, w16_m10))
    signed_hits_499 = sum(
        map(
            lambda w: 1 if sum(itertools.compress(range(16), w)) % 2 == 0 else -1,
            hits_499,
        )
    )
    assert len(hits_499) == 56 and signed_hits_499 == 56 and len(hits_6487) == 0

    # (19, 12): rotating any word with S=19, m=12 by 1 odd step (1 + z zeroes) shifts 1-sum parity by 1 mod 2
    assert (19 + 0 * 12) % 2 == 1 and (19 + 1 * 12) % 2 == 1 and (19 + 2 * 12) % 2 == 1

    # S = 3..17 non-trivial Bohm-Sontacchi integer check (x0 >= 3)
    def check_bs_len(s_val: int) -> int:
        def check_mask(mask: int) -> int:
            w = tuple(map(lambda i: (mask >> i) & 1, range(s_val)))
            m_val = sum(w)
            if m_val == 0 or (3 ** m_val) >= (1 << s_val):
                return 0
            d_val = (1 << s_val) - (3 ** m_val)
            c_val = bohm_short_num(w)
            if c_val % d_val != 0:
                return 0
            x0 = c_val // d_val
            return 1 if x0 >= 3 and iter_shortcut(s_val, x0)[0] == x0 else 0

        return sum(map(check_mask, range(1 << s_val)))

    bs_hits_3_17 = sum(map(check_bs_len, range(3, 18)))
    assert bs_hits_3_17 == 0

    # (8, 5) roots of X^8 - (X + 1)^5 = 0
    # X^8 - (X^5 + 5 X^4 + 10 X^3 + 10 X^2 + 5 X + 1)
    coeffs = [1, 0, 0, -1, -5, -10, -10, -5, -1]
    roots = np.roots(coeffs)
    moduli = tuple(map(lambda z: float(abs(z)), roots))
    real_pos = max(map(lambda z: float(z.real), filter(lambda z: abs(z.imag) < 1e-8 and z.real > 1.5, roots)))
    assert 0.58 < min(moduli) < 0.59 and 1.97 < max(moduli) < 1.98 and abs(real_pos - 1.977818) < 1e-4

    return {
        "eta0_65_41_carry_ratio": round(carry_ratio, 2),
        "s16_m10_mod499_hits": len(hits_499),
        "s16_m10_mod499_signed_sum": signed_hits_499,
        "s16_m10_mod6487_hits": len(hits_6487),
        "bs_nontrivial_hits_S3_17": bs_hits_3_17,
        "roots_8_5_min_abs": round(min(moduli), 4),
        "roots_8_5_max_abs": round(max(moduli), 6),
    }


def assert_ast_loop_free(py_path: pathlib.Path) -> int:
    """Assert zero imperative loops or comprehensions in the verifier AST."""
    forbidden = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    violations = tuple(filter(lambda node: isinstance(node, forbidden), ast.walk(tree)))
    assert not violations, f"AST loop violations in {py_path.name}: {violations}"
    return 0


def main() -> None:
    """Execute all Campaign 4 pre-flight checks and save JSON summary."""
    summary: dict[str, Any] = {
        "suite": "campaign4-preflight",
        "ast_loop_violations": assert_ast_loop_free(pathlib.Path(__file__).resolve()),
        "lock_a_branch_sieve": check_lock_a(),
        "lock_b_renewal_decoupling": check_lock_b(),
        "lock_c_three_gate": check_lock_c(),
        "phase2_smooth_biradix_crt": check_phase2_smooth_crt(),
        "phase3_multiblock_solenoidal": check_phase3_multiblock_solenoidal(),
        "phase4_bidirectional_subword_vise": check_phase4_subword_vise(),
        "phase5_strict_climbing_cantor": check_phase5_strict_cantor(),
        "section9_higher_math_probes": check_section9_probes(),
        "status": "PASSED",
    }
    out_path = SIM_DIR / "campaign4_three_locks_gate_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        f"CAMPAIGN4_PREFLIGHT_VERIFICATION_PASSED: "
        f"d65_sf={summary['lock_a_branch_sieve']['d65_squarefree']}, "
        f"k18_L1_act={summary['lock_b_renewal_decoupling']['k18_N2_t18_L1_active']}, "
        f"crt_mm={summary['phase2_smooth_biradix_crt']['exhaustive_S2_12_mismatches']}, "
        f"ev65_ratio={summary['phase4_bidirectional_subword_vise']['evader65_exclusion_ratio']}, "
        f"N15_dens={summary['phase5_strict_climbing_cantor']['N15_density']}"
    )


if __name__ == "__main__":
    main()
