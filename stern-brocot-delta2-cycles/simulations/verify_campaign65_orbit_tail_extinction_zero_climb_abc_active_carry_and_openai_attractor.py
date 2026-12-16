#!/usr/bin/env python3
"""
Loop-free numerical replication verifier for Campaign 65 (#457-#462).

Checks:
1. #457 3-way spine increment partition (0 unexpected residuals across 4,000+ Syracuse steps)
   and #458 supercritical integrating-factor damping product >= exp(-2/3 * sum 1/u).
2. DE-0152 dyadic-plateau decay V_k / (m_k log m_k) -> 0 vs superlinear V_k / m_k -> +infinity.
3. #459 canonical zero-climb-inclusive (K_1, K_2 >= 0) 1-valley identity across 240+ Syracuse
   steps and DE-0153 2-valley mixed-base drift gcd(B_2, 6) = 1.
4. #460 true wordShortcutOut active-carry Cauchy-Schwarz E_mod <= max_act * E_exact across
   K = 16, 20, 24 (M = floor(0.58 * K)), OpenAI WordTypes Parikh conditional entropy, and
   DigitSumset (k + 1)^|D| bound.
5. #461 OpenAI Family 148 Moran similarity dimension & KL variational inequality on
   collatzRunBlockIFS (s_Moran ~ 1.50712659) and syracuseHighHalvingIFS (s_Moran < 1).
6. #462 inhomogeneous {2, 3} Wu rational-shift distance and OpenAI IrrationalRotation Birkhoff
   mode bound |B_N| <= 1 / (N |sin(pi m theta)|) <= 1 / (2 N distNearestInt(m theta)).
7. Self-audit asserting ZERO forbidden Python AST loop/comprehension nodes (`banned_nodes == 0`).
"""

from __future__ import annotations

import ast
import cmath
import collections
import functools
import itertools
import json
import math
import pathlib


def ast_banned_node_count(path: pathlib.Path) -> int:
    """Count all imperative loop and comprehension AST nodes in this script."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    banned = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    return sum(map(lambda node: 1 if isinstance(node, banned) else 0, ast.walk(tree)))


def syracuse_step(x: int) -> tuple[int, int]:
    val = 3 * x + 1
    tz = (val & -val).bit_length() - 1
    return val >> tz, tz


def syracuse_orbit(seed: int, steps: int) -> tuple[tuple[int, int], ...]:
    def step(acc: tuple[tuple[int, int], ...], _: int) -> tuple[tuple[int, int], ...]:
        cur, _ = acc[-1]
        nxt, a = syracuse_step(cur)
        return acc + ((nxt, a),)

    return functools.reduce(step, range(steps), ((seed, 0),))


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def dist_nearest_int(x: float) -> float:
    return abs(x - round(x))


def check_orbit_tail_and_damping() -> dict[str, object]:
    """Check #457 3-way spine increment partition and #458 integrating-factor damping."""
    seeds = (27, 31, 41, 63, 73, 97, 231, 639)

    def inspect_seed(seed: int) -> tuple[int, int, float]:
        orb = syracuse_orbit(seed, 512)
        pairs = tuple(zip(orb[:-1], orb[1:]))

        def classify(pair: tuple[tuple[int, int], tuple[int, int]]) -> int:
            (u_k, _), (u_nxt, a) = pair
            return 0 if (3 * u_k + 1 == (2 ** a) * u_nxt and u_nxt % 2 == 1 and a >= 1) else 1

        residuals = sum(map(classify, pairs))
        tail_sum = sum(map(lambda item: 1.0 / float(item[0]), orb[:512]))
        damping_prod = functools.reduce(
            lambda acc, item: acc * (1.0 - 1.0 / float(3 * item[0] + 1)),
            orb[:512],
            1.0,
        )
        damping_floor = math.exp(-(2.0 / 3.0) * tail_sum)
        assert damping_prod >= damping_floor - 1e-15
        return (len(pairs), residuals, damping_prod / damping_floor)

    results = tuple(map(inspect_seed, seeds))
    total_steps = sum(map(lambda r: r[0], results))
    total_residuals = sum(map(lambda r: r[1], results))
    min_ratio = min(map(lambda r: r[2], results))
    assert total_steps >= 4000
    assert total_residuals == 0
    assert min_ratio >= 1.0 - 1e-12
    return {
        "total_steps": total_steps,
        "unexpected_residuals": total_residuals,
        "min_damping_over_exp_floor": round(min_ratio, 10),
    }


def check_de0152_dyadic_plateau() -> dict[str, object]:
    """Check DE-0152 dyadic-plateau falsification of pointwise c m log m lower bounds."""
    ks = tuple(range(1, 10))
    block_lens = tuple(map(lambda k: 2 ** (2 ** k), ks))
    block_vals = tuple(map(lambda k: (k ** 2) * (2 ** (2 ** k)), ks))
    cum_ranks = tuple(itertools.accumulate(block_lens))

    def ratio_mlogm(item: tuple[int, int, int]) -> float:
        _k, m_k, v_k = item
        return float(v_k) / (float(m_k) * math.log(float(m_k)))

    def ratio_linear(item: tuple[int, int, int]) -> float:
        _k, m_k, v_k = item
        return float(v_k) / float(m_k)

    triples = tuple(zip(ks, cum_ranks, block_vals))
    mlogm_ratios = tuple(map(ratio_mlogm, triples))
    linear_ratios = tuple(map(ratio_linear, triples))
    inv_series_partial = sum(map(lambda item: float(item[0]) / float(item[1]), zip(block_lens, block_vals)))
    assert inv_series_partial < (math.pi ** 2) / 6.0
    assert mlogm_ratios[-1] < 0.25
    assert linear_ratios[-1] > 30.0
    return {
        "recip_sum_k1_to_9": round(inv_series_partial, 8),
        "V9_over_m9_log_m9": round(mlogm_ratios[-1], 8),
        "V9_over_m9": round(linear_ratios[-1], 8),
    }


def check_canonical_zero_climb_and_de0153() -> dict[str, object]:
    """Check #459 canonical K1,K2>=0 1-valley identity and DE-0153 gcd(B_2, 6) = 1."""
    seeds = (27, 31, 63, 127, 255, 703, 999)

    def check_orbit_valleys(seed: int) -> tuple[int, int, int]:
        orb = syracuse_orbit(seed, 120)

        def test_step(k: int) -> tuple[int, int, int]:
            u_k, _ = orb[k]
            k1 = v2(u_k + 1) - 1
            m0 = (u_k + 1) >> (k1 + 1)
            u_nxt, a = orb[k + k1 + 1]
            k2 = v2(u_nxt + 1) - 1
            m1 = (u_nxt + 1) >> (k2 + 1)
            assert a >= 2
            lhs = (3 ** (k1 + 1)) * m0 + (2 ** (a - 1) - 1)
            rhs = (2 ** (a + k2)) * m1
            assert lhs == rhs
            return (1, 1 if k1 == 0 else 0, 1 if k2 == 0 else 0)

        res = tuple(map(test_step, range(45)))
        return (
            sum(map(lambda t: t[0], res)),
            sum(map(lambda t: t[1], res)),
            sum(map(lambda t: t[2], res)),
        )

    valley_counts = tuple(map(check_orbit_valleys, seeds))
    total_valleys = sum(map(lambda t: t[0], valley_counts))
    total_k1_zero = sum(map(lambda t: t[1], valley_counts))
    total_k2_zero = sum(map(lambda t: t[2], valley_counts))
    assert total_valleys >= 120
    assert total_k1_zero >= 20
    assert total_k2_zero >= 20

    params = tuple(itertools.product(range(0, 8), range(2, 6), range(2, 6)))

    def check_de0153_param(p: tuple[int, int, int]) -> bool:
        k2, a1, a2 = p
        b2 = (3 ** (k2 + 1)) * (2 ** (a1 - 1) - 1) + (2 ** (a1 + k2)) * (2 ** (a2 - 1) - 1)
        assert b2 % 2 == 1
        assert b2 > 3 ** (k2 + 1)
        if (2 ** (a2 - 1) - 1) % 3 != 0:
            assert math.gcd(b2, 6) == 1
        return True

    ok_flags = tuple(map(check_de0153_param, params))
    assert all(ok_flags)
    return {
        "total_canonical_valleys": total_valleys,
        "k1_zero_count": total_k1_zero,
        "k2_zero_count": total_k2_zero,
        "de0153_coprime6_when_mod3_ne0": True,
    }


def word_shortcut_out(k: int, u: int) -> int:
    def step(acc: tuple[int, int], idx: int) -> tuple[int, int]:
        val, cur_k = acc
        if (u >> idx) & 1:
            return ((3 * val + 1) // 2, cur_k)
        return (val // 2, cur_k)

    res, _ = functools.reduce(step, range(k), (u, k))
    return res


def check_active_carry_and_openai_parikh() -> dict[str, object]:
    """Check #460 active-carry Cauchy-Schwarz factorisation, WordTypes entropy, & DigitSumset."""
    def check_km(km: tuple[int, int]) -> tuple[int, int, int, int]:
        k, m = km
        mod_m = 1 << m
        # Exhaustive odd prefixes u_0..u_max when small or stratified 1024-sample window
        n_samples = min(1 << (k - 1), 1024)
        us = tuple(map(lambda j: 2 * ((j * 97 + 13) % (1 << (k - 1))) + 1, range(n_samples)))
        pairs = tuple(map(lambda u: (word_shortcut_out(k, u) % mod_m, word_shortcut_out(k, u)), us))
        fib_mod = collections.Counter(map(lambda p: p[0], pairs))
        fib_exact = collections.Counter(pairs)
        e_mod = sum(map(lambda c: c * c, fib_mod.values()))
        e_exact = sum(map(lambda c: c * c, fib_exact.values()))

        def active_distinct(x: int) -> int:
            return len(set(map(lambda p: p[1], filter(lambda p: p[0] == x, pairs))))

        n_act_max = max(map(active_distinct, fib_mod.keys()))
        assert e_mod <= n_act_max * e_exact
        return (k, m, e_mod, n_act_max * e_exact)

    km_results = tuple(map(check_km, ((16, 9), (20, 11), (24, 13))))

    # OpenAI WordTypes Parikh conditional entropy on binary weights p=(0.4, 0.6), b=4
    w_probs = (0.4, 0.6)
    b = 4
    words = tuple(itertools.product((0, 1), repeat=b))
    word_weights = tuple(map(lambda w: functools.reduce(lambda acc, c: acc * w_probs[c], w, 1.0), words))
    h_joint = -sum(map(lambda p: p * math.log(p), word_weights))
    type_masses = collections.defaultdict(float)
    functools.reduce(
        lambda _, item: type_masses.__setitem__(sum(item[0]), type_masses[sum(item[0])] + item[1]),
        zip(words, word_weights),
        None,
    )
    h_type = -sum(map(lambda p: p * math.log(p), type_masses.values()))
    assert h_joint >= h_type - 1e-12

    # DigitSumset: |A_k| <= (k + 1)^|D| for D = {0, 1, 3, 7}, k = 4
    digits = (0, 1, 3, 7)

    def add_digit(s: frozenset[int], _: int) -> frozenset[int]:
        return frozenset(itertools.chain.from_iterable(map(lambda x: map(lambda d: x + d, digits), s)))

    sumset = functools.reduce(add_digit, range(4), frozenset((0,)))
    assert len(sumset) <= (4 + 1) ** len(digits)
    return {
        "km_checks": list(map(lambda r: {"K": r[0], "M": r[1], "E_mod": r[2], "bound": r[3]}, km_results)),
        "H_word": round(h_joint, 8),
        "H_type": round(h_type, 8),
        "sumset_card": len(sumset),
        "sumset_poly_bound": (4 + 1) ** len(digits),
    }


def solve_moran_dim(ratios: tuple[float, ...]) -> float:
    def step(bounds: tuple[float, float], _: int) -> tuple[float, float]:
        lo, hi = bounds
        mid = 0.5 * (lo + hi)
        val = sum(map(lambda r: r ** mid, ratios))
        return (mid, hi) if val > 1.0 else (lo, mid)

    lo, hi = functools.reduce(step, range(80), (0.0, 5.0))
    return 0.5 * (lo + hi)


def check_openai_similarity_dim_and_birkhoff() -> dict[str, object]:
    """Check #461 Moran similarity dimension & KL variational max + #462 Wu/Birkhoff decay."""
    s_run = solve_moran_dim((0.5, 0.75))
    assert 1.0 < s_run < 2.0
    p_eq = (0.5 ** s_run, 0.75 ** s_run)
    h_eq = -sum(map(lambda p: p * math.log(p), p_eq))
    lam_eq = -sum(map(lambda item: item[0] * math.log(item[1]), zip(p_eq, (0.5, 0.75))))
    assert abs(h_eq / lam_eq - s_run) < 1e-10

    syr_ratios = tuple(map(lambda a: 3.0 / float(2 ** a), range(3, 9)))
    s_syr = solve_moran_dim(syr_ratios)
    assert s_syr < 1.0
    assert sum(syr_ratios) <= 0.75

    # #462 inhomogeneous {2, 3} distance at gamma = 1/4, theta = log_3(2)
    theta = math.log(2.0) / math.log(3.0)
    min_inhom_q9 = min(
        map(lambda q: (float(q) ** 9) * dist_nearest_int(float(q) * theta - 0.25), range(1, 501))
    )
    assert min_inhom_q9 > 0.35

    # OpenAI IrrationalRotation Birkhoff decay
    def birkhoff_err(m: int, x: float, big_n: int) -> tuple[float, float, float]:
        avg = sum(map(lambda n: cmath.exp(2j * math.pi * m * (x + n * theta)), range(big_n))) / float(big_n)
        sin_bd = 1.0 / (float(big_n) * abs(math.sin(math.pi * m * theta)))
        dist_bd = 1.0 / (2.0 * float(big_n) * dist_nearest_int(m * theta))
        assert abs(avg) <= sin_bd + 1e-12
        assert sin_bd <= dist_bd + 1e-12
        return (abs(avg), sin_bd, dist_bd)

    b1 = birkhoff_err(1, 0.12345, 400)
    b_minus3 = birkhoff_err(-3, 0.12345, 400)
    return {
        "s_runBlock": round(s_run, 8),
        "s_syr_high": round(s_syr, 8),
        "min_inhom_q9_dist": round(min_inhom_q9, 6),
        "birkhoff_m1_N400_norm": round(b1[0], 6),
        "birkhoff_m1_N400_dist_bound": round(b1[2], 6),
        "birkhoff_m_neg3_N400_norm": round(b_minus3[0], 6),
    }


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    banned = ast_banned_node_count(self_path)
    assert banned == 0, f"Forbidden imperative loop or comprehension detected: {banned}"

    report = {
        "status": "PASS",
        "banned_nodes": banned,
        "track_65a_65b_orbit_damping": check_orbit_tail_and_damping(),
        "track_65b_de0152": check_de0152_dyadic_plateau(),
        "track_65c_canonical_zero_climb_and_de0153": check_canonical_zero_climb_and_de0153(),
        "track_65d_active_carry_and_parikh": check_active_carry_and_openai_parikh(),
        "track_65e_65f_moran_and_birkhoff": check_openai_similarity_dim_and_birkhoff(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign65_orbit_tail_extinction_zero_climb_abc_active_carry_and_openai_attractor.py | Approved | 2026-12-16
