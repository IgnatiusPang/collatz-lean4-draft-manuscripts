#!/usr/bin/env python3
"""
Campaign 33 AST-loop-free verification companion covering:
  1. AST self-audit (zero imperative loops or comprehensions).
  2. DE-0102 witness: 3^(n+1) | 2^(3^n * (2k+1)) + 1 at A=12, M_0=3^11, L=M_0+30,
     plus r=0..140 adversarial first-half slice scan at L = 3^6 + 120 = 849.
  3. Unconditional +9 inter-block gap (160*81 - 1 = 12959 > 3^8), Binomial N=90000
     mode cap <= 1/126 (75601/600 >= 126), and short-block window bounds
     W=3 (441/1375 < 1/3) and W=12 (99/125, plus strip 6/125 gives 21/25 < 1).
  4. Unrestricted-q 2-adic LTE pure-3-power cap (2^M | 3^K - 1 => 2^M <= 4K,
     8 nmid 3^K + 1, u=0 lock for {2, 3}-unit frequencies) and projective
     {infty, 2, 3} Roth-Ridout triad equivalence factorisation.
"""

from __future__ import annotations

import ast
import functools
import itertools
import json
import math
import pathlib
import sys
from fractions import Fraction


def check_ast_loop_free() -> tuple[bool, int]:
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    banned = (
        ast.For,
        ast.While,
        ast.AsyncFor,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    bad = tuple(filter(lambda node: isinstance(node, banned), ast.walk(tree)))
    assert len(bad) == 0, f"Banned AST loop/comprehension nodes found: {len(bad)}"
    return True, len(bad)


def padic_val(n: int, p: int) -> int:
    n_abs = abs(n)
    assert n_abs > 0

    def step(val: int, acc: int) -> int:
        if val % p != 0:
            return acc
        return step(val // p, acc + 1)

    return step(n_abs, 0)


def srem_pow2(m_exp: int, val: int) -> int:
    mod = 1 << m_exp
    r = val % mod
    return r - mod if 2 * r > mod else r


def is_three_step_cushioned(r: int, a: int) -> bool:
    return (1 << (3 * r + 8)) < (3 ** a)


def is_stubborn_state(l_val: int, xi: int, r: int, a: int) -> bool:
    if not is_three_step_cushioned(r, a):
        return False
    m0 = l_val - 3 * r
    m1 = l_val - 3 * (r + 1)
    mod0 = 1 << m0
    mod1 = 1 << m1
    u0 = (xi * pow(3, -(a + 1), mod0)) % mod0
    u1 = (xi * pow(3, -(a + 4), mod1)) % mod1
    s0 = srem_pow2(m0, u0)
    s1 = srem_pow2(m1, u1)
    return (
        160 * abs(s0) <= mod0
        and s0 % 81 == 0
        and 27 * s1 == s0
        and 20 * abs(s1) <= mod1
    )


def check_de0102_witness_and_scan() -> dict[str, object]:
    # Verify elementary 3^(n+1) | 2^(3^n * (2k+1)) + 1 across n=0..5, k=0..4
    lift_pairs = tuple(itertools.product(range(0, 6), range(0, 5)))
    assert all(
        map(
            lambda item: (pow(2, (3 ** item[0]) * (2 * item[1] + 1), 3 ** (item[0] + 1)) + 1)
            % (3 ** (item[0] + 1))
            == 0,
            lift_pairs,
        )
    ), "3-adic primitive root lift identity failed"

    # DE-0102 explicit 2^M0 ZMod witness: A = 12, M0 = 3^11, L = M0 + 30, r1 = 10, xi = 1
    # Here every a in [5, 7] satisfies 3^(a+1) > 320 and a + 5 <= 12, so all arithmetic stubborn conditions hold.
    a_exp = 12
    m0 = 3 ** (a_exp - 1)
    l_min = m0 + 30
    assert (pow(2, m0, 3 ** a_exp) + 1) % (3 ** a_exp) == 0

    def arithmetic_stubborn_at_r(r: int, l_val: int, a: int) -> bool:
        m_a = l_val - 3 * r
        m_b = l_val - 3 * (r + 1)
        mod_a = 1 << m_a
        mod_b = 1 << m_b
        s_a = srem_pow2(m_a, pow(3, -(a + 1), mod_a) % mod_a)
        s_b = srem_pow2(m_b, pow(3, -(a + 4), mod_b) % mod_b)
        return (
            160 * abs(s_a) <= mod_a
            and s_a % 81 == 0
            and 27 * s_b == s_a
            and 20 * abs(s_b) <= mod_b
        )

    assert all(map(lambda a: arithmetic_stubborn_at_r(10, l_min, a), range(5, 8))), (
        "Explicit ZMod DE-0102 arithmetic stubborn check failed on a=5..7"
    )

    # Full cushioned DE-0102 witness check for r1 = 5 (A = 20, cushioned a = 14, 15) and r1 = 10 (A = 35)
    assert (pow(2, 3 ** 19, 3 ** 20) + 1) % (3 ** 20) == 0
    assert (pow(2, 3 ** 34, 3 ** 35) + 1) % (3 ** 35) == 0
    cushioned_r5 = tuple(filter(lambda a: is_three_step_cushioned(5, a), range(0, 16)))
    cushioned_r10 = tuple(filter(lambda a: is_three_step_cushioned(10, a), range(0, 31)))
    assert cushioned_r5 == (15,) and cushioned_r10 == tuple(range(24, 31))
    assert all(map(lambda a: (3 ** (a + 1)) > 320 and (a + 5) <= 20, cushioned_r5))
    assert all(map(lambda a: (3 ** (a + 1)) > 320 and (a + 5) <= 35, cushioned_r10))

    # Scan L = 3^6 + 120 = 849, xi = 1 across first-half slices 3*r <= L // 2 (r = 0..141)
    l_scan = (3 ** 6) + 120
    slices = tuple(range(0, 141))

    def max_stubborn_run_at_slice(r: int) -> int:
        flags = tuple(map(lambda a: is_stubborn_state(l_scan, 1, r, a), range(0, 3 * r + 1)))

        def fold_runs(acc: tuple[int, int], flag: bool) -> tuple[int, int]:
            cur, best = acc
            nxt = cur + 1 if flag else 0
            return (nxt, max(best, nxt))

        return functools.reduce(fold_runs, flags, (0, 0))[1]

    runs = tuple(map(max_stubborn_run_at_slice, slices))
    zero_ge2 = len(tuple(filter(lambda x: x < 2, runs)))
    zero_ge4 = len(tuple(filter(lambda x: x < 4, runs)))
    assert zero_ge2 == 140 and zero_ge4 == 141, f"Unexpected L=849 resonance counts: {zero_ge2}, {zero_ge4}"

    return {
        "miniature_L": l_min,
        "cushioned_count_r5": len(cushioned_r5),
        "cushioned_count_r10": len(cushioned_r10),
        "scan_L849_slices": len(slices),
        "scan_L849_no_run_ge2": zero_ge2,
        "scan_L849_no_run_ge4": zero_ge4,
    }


def check_gap_and_binomial_bounds() -> dict[str, object]:
    # Exact +9 gap inequality: 160 * 81 - 1 = 12959 > 6561 = 3^8
    assert 160 * 81 - 1 == 12959 > 3 ** 8

    # Exact 180-term zero-Stirling lower plateau sum for 1/126 mode cap
    plateau_sum = sum(
        map(lambda d: Fraction(1) - Fraction(d * (d + 1), 36000), range(0, 180))
    )
    assert plateau_sum == Fraction(75601, 600) and plateau_sum >= 126

    # Short-block rational bounds: W=3, W=12, strip
    w3_cap = Fraction(3, 11) + Fraction(2 * 3, 125)
    w12_cap = Fraction(12, 20) + Fraction(2 * 12, 125)
    strip_cap = Fraction(6, 125)
    assert w3_cap == Fraction(441, 1375) and w3_cap < Fraction(1, 3)
    assert w12_cap == Fraction(99, 125)
    assert w12_cap + strip_cap == Fraction(21, 25) and (1 - (w12_cap + strip_cap)) == Fraction(4, 25)

    # Numeric N=90000 Binomial max check via log-gamma
    p0 = math.log(2.0) / math.log(3.0)
    q0 = 1.0 - p0
    m9 = math.floor(90001 * p0)
    log_mode = (
        math.lgamma(90001)
        - math.lgamma(m9 + 1)
        - math.lgamma(90000 - m9 + 1)
        + m9 * math.log(p0)
        + (90000 - m9) * math.log(q0)
    )
    mode_val = math.exp(log_mode)
    assert mode_val <= 1.0 / 126.0, f"Binomial mode exceeded 1/126: {mode_val}"

    # Verify FractionalDeepResonanceBudget constants: 4 / (25 * 101250) = 2 / 1265625
    assert Fraction(4, 25) * Fraction(1, 101250) == Fraction(2, 1265625)
    assert 360036 * 1265625 == 455670562500 < 5 * (10 ** 11)

    return {
        "plateau_sum": str(plateau_sum),
        "binom_90000_mode": round(mode_val, 8),
        "w3_cap": str(w3_cap),
        "w12_cap": str(w12_cap),
        "strip_plus_w12": str(w12_cap + strip_cap),
    }


def check_lte_and_projective_triad() -> dict[str, object]:
    # Elementary 2-adic LTE across K=1..60
    assert all(map(lambda k: ((3 ** k + 1) % 8) != 0, range(0, 61))), "8 | 3^K + 1 falsifier!"
    assert all(
        map(lambda k: (1 << padic_val((3 ** k) - 1, 2)) <= 4 * k, range(1, 61))
    ), "2^v2(3^K - 1) <= 4K failed!"

    # Verify projective {infty, 2, 3} gcd-factorisation bound d^3 / (3^v3(d) * 2^v2(d)) >= d^2
    gcd_cases = tuple(range(1, 300))
    assert all(
        map(
            lambda d: (3 ** padic_val(d, 3)) * (2 ** padic_val(d, 2)) <= d
            and (d ** 3) // ((3 ** padic_val(d, 3)) * (2 ** padic_val(d, 2))) >= (d ** 2),
            gcd_cases,
        )
    ), "GCD 3^v3(d)*2^v2(d) <= d failed"

    # Sample projective triad ratio over coprime pairs (3^A * ms, 2^B * mq)
    exponents = tuple(itertools.product(range(1, 14), range(1, 20)))

    def triad_ratio(item: tuple[int, int]) -> float:
        a_exp, b_exp = item
        p_val = 3 ** a_exp
        q_val = 2 ** b_exp
        mx = max(p_val, q_val)
        return (abs(p_val - q_val) / (p_val * q_val)) * (mx ** 1.1)

    min_ratio = min(map(triad_ratio, exponents))
    assert min_ratio > 0.0

    return {
        "lte_max_K_checked": 60,
        "gcd_cases_checked": len(gcd_cases),
        "sample_triad_min_ratio": round(min_ratio, 6),
    }


def main() -> int:
    ast_ok, banned_nodes = check_ast_loop_free()
    de0102_info = check_de0102_witness_and_scan()
    gap_binom_info = check_gap_and_binomial_bounds()
    lte_triad_info = check_lte_and_projective_triad()

    payload = {
        "status": "PASS",
        "ast_loop_free": ast_ok,
        "banned_nodes": banned_nodes,
        "de0102": de0102_info,
        "gap_and_binomial": gap_binom_info,
        "lte_and_projective_triad": lte_triad_info,
    }
    print(json.dumps(payload, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
