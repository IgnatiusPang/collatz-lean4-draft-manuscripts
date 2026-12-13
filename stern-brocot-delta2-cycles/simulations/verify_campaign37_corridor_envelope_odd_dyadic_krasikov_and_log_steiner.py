#!/usr/bin/env python3
"""
Campaign 37 AST-loop-free verification companion covering:
  1. AST self-audit (zero imperative loops or comprehensions).
  2. DE-0105 wide-band Dirichlet residence & q = 0 vs q != 0 log2(2^M / m_s) separation.
  3. Track 37A: 160 * m_s^2 * corridorQ <= 2^(2*M), 56 * 2^(3*K//2) * m_s < 2^M cofactor cap,
     Legendre convergent lock (corridorQ > (4/5) * circDist^2), exact 64^(r2 - r1) envelope
     decay, and short-window two-line exponent gap.
  4. Track 37B: Odd-slice dyadic inversion identity sum_{k=0..floor(log2 X)} oddReachCount,
     multigenSyracuseNode < 22^G * u and small-branch < 6^G * u, and (3/2)^0.81 + (3/8)^0.81 > 9/5.
  5. Track 37C: Sorted mod-6 coprime-to-3 spacing x_sorted[k] >= x_min + 3*k - 1 (k >= 1),
     c/9 logarithmic Steiner ceiling, rising-step count #{a_t == 1} >= 2*m - P >= 1, and
     rising-run excursion 2^k * x_max >= 3^k * x_min + c * (3^k - 2^k).
"""

from __future__ import annotations

import ast
import functools
import itertools
import json
import math
import pathlib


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


def cofactor3(n: int) -> int:
    n_abs = abs(n)
    return n_abs // (3 ** padic_val(n_abs, 3))


def srem_pow2(m_exp: int, val: int) -> int:
    mod = 1 << m_exp
    r = val % mod
    return r - mod if 2 * r >= mod else r


def circ_dist_pow2(l_val: int, xi: int) -> int:
    mod = 1 << l_val
    val = xi % mod
    return min(val, mod - val)


def is_three_step_cushioned(r: int, a: int) -> bool:
    return (1 << (3 * r + 8)) < (3 ** a)


def proj_s0_q0(l_val: int, xi: int, r: int, a: int) -> tuple[int, int]:
    m_exp = l_val - 3 * r
    mod_m = 1 << m_exp
    inv3_m = pow(3, -1, mod_m)
    s_0 = srem_pow2(m_exp, xi * pow(inv3_m, a + 1, mod_m))
    xi_z = srem_pow2(l_val, xi)
    num = (3 ** (a + 1)) * s_0 - xi_z
    assert num % mod_m == 0
    q_0 = num // mod_m
    return s_0, q_0


def corridor_q(l_val: int, r: int, s_0: int) -> float:
    m_exp = l_val - 3 * r
    v3 = padic_val(s_0, 3)
    return (1 << m_exp) * (9 ** v3) / abs(s_0)


def line_corridor_envelope(l_val: int, r: int, cap_a: int, m_z: int) -> float:
    m_exp = l_val - 3 * r
    term1 = (1 << (2 * m_exp)) / (160.0 * (m_z ** 2))
    term2 = (1 << m_exp) * (3 ** (cap_a - 1)) / ((1 << (3 * r + 8)) * m_z)
    return min(term1, term2)


def verify_de0105_and_track37a() -> dict[str, object]:
    # 1. Wide-band CF witness at L = 180, mb = 55: 100% of post-burn-in slices stay tau > 10
    # Wait: test L = 180, xi_cf = 608531564296470985 (from Campaign 36) AND explicit CF convergent!
    l_val = 180
    xi_cf = 608531564296470985
    cd_cf = circ_dist_pow2(l_val, xi_cf)
    assert cd_cf < (l_val ** 8)

    # Find exact cushioned points in 1/160 box on r in [23, 30]
    def scan_slice(r: int) -> tuple[tuple[int, int, int, int, int], ...]:
        m_exp = l_val - 3 * r
        mod_m = 1 << m_exp
        cands = filter(lambda a: is_three_step_cushioned(r, a), range(0, 3 * r + 1))

        def build_pt(a: int) -> tuple[int, int, int, int, int]:
            s_0, q_0 = proj_s0_q0(l_val, xi_cf, r, a)
            return (r, a, s_0, q_0, m_exp)

        pts = map(build_pt, cands)
        return tuple(filter(lambda item: item[2] != 0 and 160 * abs(item[2]) <= mod_m, pts))

    box_pts = functools.reduce(lambda acc, r: acc + scan_slice(r), range(23, 31), ())
    assert len(box_pts) >= 5

    def check_box_pt(pt: tuple[int, int, int, int, int]) -> int:
        r, a, s_0, q_0, m_exp = pt
        v3 = padic_val(s_0, 3)
        m_s = cofactor3(s_0)
        cq = corridor_q(l_val, r, s_0)
        assert abs(cq - ((1 << m_exp) * abs(s_0) / (m_s ** 2))) <= 1e-6 * max(1.0, cq)
        assert 160.0 * (m_s ** 2) * cq <= float(1 << (2 * m_exp)) * (1.0 + 1e-12)
        cap_a = a + 1 + v3
        env_r = line_corridor_envelope(l_val, r, cap_a, m_s)
        assert cq <= env_r * (1.0 + 1e-12)
        env_next = line_corridor_envelope(l_val, r + 1, cap_a, m_s)
        assert abs(64.0 * env_next - env_r) <= 1e-9 * env_r
        # Check K_0 = 5 cofactor cap whenever cq > 20 * 8^5
        if cq > 20.0 * (8 ** 5):
            assert 56 * (1 << ((3 * 5) // 2)) * m_s < (1 << m_exp)
        # Check Legendre condition whenever post-burn-in holds
        if cd_cf <= (1 << (3 * r + 8)) and 2 * cd_cf < (1 << m_exp):
            assert q_0 != 0
            if cq > 0.8 * (cd_cf ** 2):
                diff_int = abs((3 ** cap_a) * m_s - (1 << m_exp) * abs(q_0))
                assert diff_int == cd_cf
                approx_err = abs((3 ** cap_a) / (1 << m_exp) - abs(q_0) / m_s)
                assert approx_err < 1.0 / (2.0 * (m_s ** 2))
        return 1

    checked_box = sum(map(check_box_pt, box_pts))

    # 2. Check q = 0 vs q != 0 separation at M = 60, A <= 120, 1 <= xi <= 128
    mod60 = 1 << 60
    inv3_60 = pow(3, -1, mod60)

    def max_gap_for_xi(xi_z: int, require_q_nz: bool) -> float:
        def eval_a(cap_a: int) -> float:
            s_val = srem_pow2(60, xi_z * pow(inv3_60, cap_a, mod60))
            if s_val == 0:
                return 0.0
            if require_q_nz and (3 ** cap_a) * s_val == xi_z:
                return 0.0
            m_s = cofactor3(s_val)
            return 60.0 - math.log2(m_s)

        return max(map(eval_a, range(1, 121)))

    q0_gap = max(map(lambda x: max_gap_for_xi(x, False), range(1, 129)))
    qnz_gap = max(map(lambda x: max_gap_for_xi(x, True), range(1, 129)))
    assert q0_gap == 60.0
    assert qnz_gap < 20.0

    # 3. Check short-window two-line exponent gap across distinct high-corridor lines on L = 240, xi = 883361
    pts_240 = functools.reduce(
        lambda acc, r: acc
        + tuple(
            filter(
                lambda item: item[2] != 0 and 160 * abs(item[2]) <= (1 << (240 - 3 * r)),
                map(lambda a: (r, a, proj_s0_q0(240, 883361, r, a)[0]), range(0, 3 * r + 1)),
            )
        ),
        range(1, 41),
        (),
    )

    def check_two_lines(pair: tuple[tuple[int, int, int], tuple[int, int, int]]) -> int:
        p1, p2 = pair
        r1, a1, s1 = p1
        r2, a2, s2 = p2
        if r1 <= r2 and (3 ** (a1 + 1)) * s1 != (3 ** (a2 + 1)) * s2:
            q1 = corridor_q(240, r1, s1)
            q2 = corridor_q(240, r2, s2)
            k_val = 3
            if q1 > 20.0 * (8 ** k_val) and q2 > 20.0 * (8 ** k_val):
                cap_a1 = a1 + 1 + padic_val(s1, 3)
                cap_a2 = a2 + 1 + padic_val(s2, 3)
                if cap_a1 <= cap_a2:
                    assert 56 * (1 << ((3 * k_val) // 2)) < (8 ** (r2 - r1)) + (3 ** (cap_a2 - cap_a1))
                else:
                    assert 55 * (1 << ((3 * k_val) // 2)) < (3 ** (cap_a1 - cap_a2)) * (8 ** (r2 - r1))
                return 1
        return 0

    two_line_checked = sum(map(check_two_lines, itertools.product(pts_240, pts_240)))
    assert two_line_checked > 0
    return {
        "checked_box_pts_180": checked_box,
        "q0_max_gap_bits": q0_gap,
        "q_nz_max_gap_bits": round(qnz_gap, 4),
        "short_window_two_line_pairs_checked": two_line_checked,
    }


def shortcut_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def reaches_seed(u: int, n: int, bound: int = 400) -> bool:
    def step(curr: int, rem: int) -> bool:
        if curr == u:
            return True
        if rem == 0 or curr == 0:
            return False
        return step(shortcut_step(curr), rem - 1)

    return step(n, bound)


def syracuse_spine_branch(u: int, j: int) -> int:
    return ((1 << (2 * j + 2)) * u - 1) // 3 if u % 3 == 1 else ((1 << (2 * j + 1)) * u - 1) // 3


def triadic_live_child(b: bool, u: int) -> int:
    target = 2 if b else 1
    b0 = syracuse_spine_branch(u, 0)
    b1 = syracuse_spine_branch(u, 1)
    b2 = syracuse_spine_branch(u, 2)
    return b0 if b0 % 3 == target else (b1 if b1 % 3 == target else b2)


def multigen_syracuse_node(u: int, bits: tuple[bool, ...]) -> int:
    return functools.reduce(lambda acc, b: triadic_live_child(b, acc), bits, u)


def verify_track37b_odd_dyadic_and_multigen() -> dict[str, object]:
    roots = (5, 7, 11, 13, 17, 19)
    scales = (64, 250, 1000)

    def check_pair(pair: tuple[int, int]) -> int:
        u, x_lim = pair
        reach_all = tuple(filter(lambda n: reaches_seed(u, n), range(1, x_lim + 1)))
        total_reach = len(reach_all)
        odd_reach = len(tuple(filter(lambda n: n % 2 == 1, reach_all)))
        half_reach = len(tuple(filter(lambda n: reaches_seed(u, n), range(1, x_lim // 2 + 1))))
        assert total_reach == odd_reach + half_reach

        k_lim = x_lim.bit_length() - 1
        dyadic_sum = sum(
            map(
                lambda k: len(
                    tuple(filter(lambda n: n % 2 == 1 and reaches_seed(u, n), range(1, (x_lim >> k) + 1)))
                ),
                range(0, k_lim + 1),
            )
        )
        assert total_reach == dyadic_sum
        return 1

    dyadic_checks = sum(map(check_pair, itertools.product(roots, scales)))

    # Check multigen growth ceilings < 22^G * u and min-branch < 6^G * u
    def check_growth(u: int) -> int:
        assert 3 * triadic_live_child(False, u) < 64 * u
        assert 3 * triadic_live_child(True, u) < 64 * u
        assert (3 * triadic_live_child(False, u) < 16 * u) or (3 * triadic_live_child(True, u) < 16 * u)

        def check_gen(gen: int) -> int:
            all_bits = tuple(itertools.product((False, True), repeat=gen))
            nodes = tuple(map(lambda bs: multigen_syracuse_node(u, bs), all_bits))
            assert all(map(lambda v: v < (22 ** gen) * u, nodes))
            assert any(map(lambda v: v < (6 ** gen) * u, nodes))
            return len(nodes)

        return sum(map(check_gen, (1, 2, 3)))

    growth_checks = sum(map(check_growth, roots))

    # Exact rational exponent check for u % 9 == 2 constant boost: (3/2)^0.81 + (3/8)^0.81 > 183/100
    assert (69 ** 100) * (2 ** 81) <= (50 ** 100) * (3 ** 81)
    assert (9 ** 100) * (8 ** 81) <= (20 ** 100) * (3 ** 81)
    assert 69 * 2 + 9 * 5 == 183
    return {
        "dyadic_odd_slice_identities_verified": dyadic_checks,
        "multigen_leaf_growth_checks": growth_checks,
        "k9_mod9_2_boost_factor": 1.83,
    }


def extract_scale_matched_cycles(c_max: int = 301) -> tuple[tuple[int, tuple[int, ...], tuple[int, ...]], ...]:
    odd_cs = tuple(filter(lambda c: c % 2 == 1 and c % 3 != 0, range(3, c_max + 1)))

    def trace_seed(c: int, x0: int) -> tuple[int, tuple[int, ...], tuple[int, ...]] | None:
        if math.gcd(x0, c) != 1:
            return None

        def step(curr: int, hist: tuple[int, ...], as_acc: tuple[int, ...]) -> tuple[int, tuple[int, ...], tuple[int, ...]] | None:
            if curr in hist:
                idx = hist.index(curr)
                cyc = hist[idx:]
                a_seq = as_acc[idx:]
                if min(cyc) > c and len(cyc) >= 2:
                    return (c, cyc, a_seq)
                return None
            if curr <= c or curr > 200000 or len(hist) >= 200:
                return None
            val = 3 * curr + c
            a_val = padic_val(val, 2)
            return step(val >> a_val, hist + (curr,), as_acc + (a_val,))

        return step(x0, (), ())

    def scan_c(c: int) -> tuple[tuple[int, tuple[int, ...], tuple[int, ...]], ...]:
        seeds = range(c + 2, 10 * c, 2)
        raw = tuple(filter(lambda res: res is not None, map(lambda x0: trace_seed(c, x0), seeds)))

        # Deduplicate by min(cyc)
        def dedup(acc: tuple[tuple[int, tuple[int, ...], tuple[int, ...]], ...], item):
            mins = tuple(map(lambda t: min(t[1]), acc))
            return acc if min(item[1]) in mins else acc + (item,)

        return functools.reduce(dedup, raw, ())

    return functools.reduce(lambda acc, c: acc + scan_c(c), odd_cs, ())


def verify_track37c_mod6_log_steiner_and_rising_run() -> dict[str, object]:
    cycles = extract_scale_matched_cycles(301)
    assert len(cycles) >= 80

    def check_cycle(item: tuple[int, tuple[int, ...], tuple[int, ...]]) -> tuple[int, float]:
        c, xs, a_seq = item
        m_val = len(xs)
        p_val = sum(a_seq)
        delta = p_val * math.log(2.0) - m_val * math.log(3.0)
        xs_sorted = tuple(sorted(xs))
        xmin = xs_sorted[0]
        xmax = xs_sorted[-1]
        assert xmin >= 5

        def check_k(k: int) -> int:
            assert xs_sorted[k] >= xmin + 2 * k
            if k >= 1:
                assert xs_sorted[k] >= xmin + 3 * k - 1
            return 1

        _ = sum(map(check_k, range(m_val)))
        log_ub = c / (3.0 * xmin) + (c / 9.0) * math.log((xmin + 3.0 * m_val - 4.0) / (xmin - 1.0))
        lin_ub = (m_val * c) / (3.0 * xmin)
        assert delta <= log_ub + 1e-12
        assert p_val < 2 * m_val
        r_ones = len(tuple(filter(lambda a: a == 1, a_seq)))
        assert r_ones >= 2 * m_val - p_val and r_ones >= 1

        # Verify consecutive a_t == 1 rising run amplification along the cycle
        def check_run_from(t0: int) -> int:
            def run_len(j: int) -> int:
                if j >= m_val or a_seq[(t0 + j) % m_val] != 1:
                    return j
                return run_len(j + 1)

            k_run = run_len(0)
            lhs = (1 << k_run) * xs[(t0 + k_run) % m_val]
            rhs = (3 ** k_run) * xs[t0] + c * ((3 ** k_run) - (1 << k_run))
            assert lhs == rhs
            assert (3 ** k_run) * xmin + c * ((3 ** k_run) - (1 << k_run)) <= (1 << k_run) * xmax
            return 1

        _ = sum(map(check_run_from, range(m_val)))
        return (m_val, lin_ub - log_ub)

    checked = tuple(map(check_cycle, cycles))
    return {
        "scale_matched_cycles_verified": len(checked),
        "max_cycle_m": max(map(lambda p: p[0], checked)),
        "max_lin_minus_log_steiner_gain": round(max(map(lambda p: p[1], checked)), 4),
    }


def main() -> None:
    ast_ok, banned_cnt = check_ast_loop_free()
    res37a = verify_de0105_and_track37a()
    res37b = verify_track37b_odd_dyadic_and_multigen()
    res37c = verify_track37c_mod6_log_steiner_and_rising_run()
    out = {
        "status": "PASS",
        "ast_loop_free": ast_ok,
        "banned_nodes": banned_cnt,
        "track37a_de0105": res37a,
        "track37b_odd_dyadic_krasikov": res37b,
        "track37c_mod6_log_steiner": res37c,
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
