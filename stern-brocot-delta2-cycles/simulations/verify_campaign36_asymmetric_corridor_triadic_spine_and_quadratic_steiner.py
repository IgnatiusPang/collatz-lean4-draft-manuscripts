#!/usr/bin/env python3
"""
Campaign 36 AST-loop-free verification companion covering:
  1. AST self-audit (zero imperative loops or comprehensions).
  2. DE-0104 burn-in (xi = 3^26, L = 420) & post-burn-in CF convergent
     (xi = 608531564296470985 < 180^8, L = 180) witnesses + r >= r_burn(L) q_0 != 0 lock.
  3. Asymmetric on-slice gap (a_1 + v_3(|s_1|) + 5 <= a_2 without requiring 3^v_1 | s_2) and
     cross-slice 2^M_2 divisibility dichotomy across synthetic and CF slices.
  4. Mod-9 triadic (1 dead : 2 live) Syracuse spine bijection across all odd u < 200 (3 nmid u)
     and generation G = 3 (2^3 = 8 leaves) pairwise-disjoint odd coprime-to-3 subtrees.
  5. Excursion-split (3 * x_min * x_max * delta <= c * ((m - 1) * x_max + x_min)) and quadratic
     Taylor bounds (u - u^2/2 <= log(1 + u) <= u - u^2/(2*(1 + u))) across primitive
     scale-matched 3x + c cycles.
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


def r_burn(l_val: int) -> int:
    return 3 * l_val.bit_length()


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


def corridor_tau(l_val: int, r: int, s_0: int) -> float:
    m_exp = l_val - 3 * r
    v3 = padic_val(s_0, 3)
    log2_q = m_exp + 2 * v3 * math.log2(3) - math.log2(20 * abs(s_0))
    return log2_q / 3.0


def verify_de0104_and_post_burnin_q_lock() -> dict[str, object]:
    # 1. Unburned-in pure-3-power witness: L = 420, xi = 3^26, r = 5, a = 15 -> q_0 = 0
    s_burn, q_burn = proj_s0_q0(420, 3 ** 26, 5, 15)
    assert is_three_step_cushioned(5, 15)
    assert q_burn == 0
    tau_burn = corridor_tau(420, 5, s_burn)
    assert tau_burn > 138.0

    # 2. Post-burn-in continued-fraction convergent: L = 180, xi = 608531564296470985 < 180^8
    l_cf = 180
    xi_cf = 608531564296470985
    assert xi_cf < (l_cf ** 8)
    assert circ_dist_pow2(l_cf, xi_cf) <= (1 << (3 * 23 + 8))
    s_cf, q_cf = proj_s0_q0(l_cf, xi_cf, 23, 53)
    assert is_three_step_cushioned(23, 53)
    assert q_cf != 0
    assert (1 << (l_cf - 3 * 23)) <= 2 * (3 ** 54) * abs(s_cf)
    tau_cf = corridor_tau(l_cf, 23, s_cf)
    assert tau_cf > 41.0

    # 3. Exhaustive post-burn-in lock on L = 180 across r in [r_burn(180), L // 6]
    def check_cf_slice(r: int) -> int:
        assert circ_dist_pow2(l_cf, xi_cf) <= (1 << (3 * r + 8))
        assert 2 * circ_dist_pow2(l_cf, xi_cf) <= (1 << (l_cf - 3 * r))
        cush_as = tuple(filter(lambda a: is_three_step_cushioned(r, a), range(0, 3 * r + 1)))

        def check_a(a: int) -> int:
            s_0, q_0 = proj_s0_q0(l_cf, xi_cf, r, a)
            assert s_0 != 0 and q_0 != 0
            assert (1 << (l_cf - 3 * r)) <= 2 * (3 ** (a + 1)) * abs(s_0)
            return 1

        return sum(map(check_a, cush_as))

    rb_180 = r_burn(l_cf)
    checked_pairs = sum(map(check_cf_slice, range(rb_180, l_cf // 6 + 1)))
    assert checked_pairs > 50
    return {
        "burn_in_witness_q0": q_burn,
        "burn_in_witness_tau": round(tau_burn, 4),
        "cf_witness_q0": q_cf,
        "cf_witness_tau": round(tau_cf, 4),
        "r_burn_180": rb_180,
        "post_burnin_cushioned_pairs_verified": checked_pairs,
    }


def verify_asymmetric_on_and_cross_slice_gaps() -> dict[str, object]:
    cases = (
        (180, 608531564296470985, tuple(range(23, 31))),
        (120, 1, tuple(range(8, 21))),
        (96, 5, tuple(range(6, 17))),
    )

    def collect_box_points(l_val: int, xi: int, r_vals: tuple[int, ...]) -> tuple[tuple[int, int, int, int], ...]:
        def scan_r(r: int) -> tuple[tuple[int, int, int, int], ...]:
            m_exp = l_val - 3 * r
            mod_m = 1 << m_exp
            pts = map(lambda a: (r, a, proj_s0_q0(l_val, xi, r, a)[0]), range(0, 3 * r + 1))
            box = filter(lambda item: 160 * abs(item[2]) <= mod_m and item[2] != 0, pts)
            return tuple(map(lambda item: (item[0], item[1], item[2], padic_val(item[2], 3)), box))

        return functools.reduce(lambda acc, r: acc + scan_r(r), r_vals, ())

    def check_case(case: tuple[int, int, tuple[int, ...]]) -> tuple[int, int]:
        l_val, xi, r_vals = case
        pts = collect_box_points(l_val, xi, r_vals)
        pairs = itertools.product(pts, pts)

        def check_on_slice(pair: tuple[tuple[int, int, int, int], tuple[int, int, int, int]]) -> int:
            p1, p2 = pair
            r1, a1, s1, v1 = p1
            r2, a2, s2, _v2 = p2
            if r1 == r2 and a1 <= a2 and s1 != (3 ** (a2 - a1)) * s2:
                assert a1 + v1 + 5 <= a2
                return 1
            return 0

        def check_cross_slice(pair: tuple[tuple[int, int, int, int], tuple[int, int, int, int]]) -> int:
            p1, p2 = pair
            r1, a1, s1, v1 = p1
            r2, a2, s2, v2 = p2
            if r1 < r2 and (3 ** (a1 + 1)) * s1 != (3 ** (a2 + 1)) * s2:
                c1 = 159 * (3 ** (a2 + v2)) <= (8 ** (r2 - r1)) * (3 ** a1)
                c2 = 80 * (3 ** v1) <= (8 ** (r2 - r1))
                c3 = a1 + v1 + 4 <= a2
                assert c1 or c2 or c3
                return 1
            return 0

        pair_list = tuple(pairs)
        on_cnt = sum(map(check_on_slice, pair_list))
        cross_cnt = sum(map(check_cross_slice, pair_list))
        return on_cnt, cross_cnt

    res = tuple(map(check_case, cases))
    # Also test two synthetic multi-corridor slices constructed explicitly by CRT
    mod_syn = 1 << 70
    xi_syn = ((3 ** 20) * (3 ** 6 * 5) - (mod_syn // 16) * 7) % mod_syn
    syn_pts = collect_box_points(70, xi_syn, (0, 1, 2, 3, 4))
    syn_res = check_case((70, xi_syn, (0, 1, 2, 3, 4)))
    total_on = sum(map(lambda item: item[0], res)) + syn_res[0]
    total_cross = sum(map(lambda item: item[1], res)) + syn_res[1]
    assert total_cross >= 10
    assert len(syn_pts) >= 1
    return {
        "on_slice_pairs_checked": total_on,
        "cross_slice_pairs_checked": total_cross,
    }


def verify_triadic_syracuse_spine_and_multigen() -> dict[str, object]:
    def syr_branch(u: int, j: int) -> int:
        if u % 3 == 1:
            return ((1 << (2 * j + 2)) * u - 1) // 3
        return ((1 << (2 * j + 1)) * u - 1) // 3

    odd_coprime3 = tuple(filter(lambda u: u % 2 == 1 and u % 3 != 0, range(1, 200)))

    def check_u_m(um: tuple[int, int]) -> int:
        u, m = um
        residues = frozenset(map(lambda r: syr_branch(u, 3 * m + r) % 3, (0, 1, 2)))
        assert residues == frozenset((0, 1, 2))
        return 1

    bijection_checks = sum(map(check_u_m, itertools.product(odd_coprime3, range(0, 12))))
    assert bijection_checks == len(odd_coprime3) * 12

    def live_child(b: int, u: int) -> int:
        target = 2 if b == 1 else 1
        hits = tuple(filter(lambda r: syr_branch(u, r) % 3 == target, (0, 1, 2)))
        assert len(hits) == 1
        return syr_branch(u, hits[0])

    def multigen_node(u: int, path: tuple[int, ...]) -> int:
        return functools.reduce(lambda cur, b: live_child(b, cur), path, u)

    x_lim = 4096

    def shortcut_orbit_set(n: int) -> frozenset[int]:
        def step(x: int, steps_left: int, acc: frozenset[int]) -> frozenset[int]:
            nxt_acc = acc | {x}
            if steps_left == 0 or x == 1:
                return nxt_acc | ({2} if x == 1 else set())
            nxt_x = (x >> 1) if (x & 1 == 0) else ((3 * x + 1) >> 1)
            return step(nxt_x, steps_left - 1, nxt_acc)

        return step(n, 300, frozenset())

    orb_sets = tuple(map(shortcut_orbit_set, range(1, x_lim + 1)))

    def reach_set(target: int) -> frozenset[int]:
        pairs = filter(lambda item: target in item[1], zip(range(1, x_lim + 1), orb_sets))
        return frozenset(map(lambda item: item[0], pairs))

    g_depth = 3
    paths = tuple(itertools.product((0, 1), repeat=g_depth))

    def check_root(u: int) -> dict[str, int]:
        leaves = tuple(map(lambda p: multigen_node(u, p), paths))
        assert len(set(leaves)) == 8
        assert all(map(lambda v: v % 2 == 1 and v % 3 != 0, leaves))
        leaf_sets = tuple(map(reach_set, leaves))
        root_set = reach_set(u)
        assert all(map(lambda s: s.issubset(root_set), leaf_sets))
        disj_checks = itertools.starmap(
            lambda i, j: leaf_sets[i].isdisjoint(leaf_sets[j]),
            itertools.combinations(range(len(leaves)), 2),
        )
        assert all(disj_checks)
        leaf_sum = sum(map(len, leaf_sets))
        assert leaf_sum <= len(root_set)
        return {"u": u, "leaf_sum": leaf_sum, "root_count": len(root_set)}

    multigen_stats = list(map(check_root, (5, 7, 11, 13)))
    return {
        "bijection_checks": bijection_checks,
        "generation": g_depth,
        "multigen_trees": multigen_stats,
    }


def verify_excursion_split_and_quadratic_steiner() -> dict[str, object]:
    def find_cycle_from(c: int, x0: int) -> tuple[int, ...]:
        def step(x: int, path: tuple[int, ...], left: int) -> tuple[int, ...]:
            if left == 0 or x > 2000 * c:
                return ()
            if x in path:
                idx = path.index(x)
                return path[idx:]
            v = 3 * x + c
            nxt = v >> ((v & -v).bit_length() - 1)
            return step(nxt, path + (x,), left - 1)

        return step(x0, (), 220)

    def scan_c(c: int) -> tuple[tuple[int, int, int, int, float, float, float], ...]:
        seeds = tuple(
            filter(
                lambda x0: x0 % 3 != 0 and math.gcd(x0, c) == 1,
                range(1, 20 * c + 2, 2),
            )
        )
        raw_cycles = tuple(filter(lambda cyc: len(cyc) >= 1, map(lambda x0: find_cycle_from(c, x0), seeds)))

        def dedup(acc: dict[tuple[int, int], tuple[int, ...]], cyc: tuple[int, ...]) -> dict[tuple[int, int], tuple[int, ...]]:
            mn = min(cyc)
            if mn <= c or not all(map(lambda y: math.gcd(y, c) == 1, cyc)):
                return acc
            key = (len(cyc), mn)
            if key in acc:
                return acc
            nxt = dict(acc)
            nxt[key] = cyc
            return nxt

        unique_map = functools.reduce(dedup, raw_cycles, {})

        def check_cyc(cyc: tuple[int, ...]) -> tuple[int, int, int, int, float, float, float]:
            m = len(cyc)
            mn = min(cyc)
            mx = max(cyc)
            p_sum = sum(map(lambda y: ((3 * y + c) & -(3 * y + c)).bit_length() - 1, cyc))
            delta = p_sum * math.log(2) - m * math.log(3)

            def check_step(y: int) -> None:
                u = c / (3.0 * y)
                lg = math.log1p(u)
                assert u - 0.5 * u * u <= lg + 1e-15
                assert lg <= u - (u * u) / (2.0 * (1.0 + u)) + 1e-15

            tuple(map(check_step, cyc))

            excursion_lhs = 3.0 * mn * mx * delta
            excursion_rhs = c * ((m - 1) * mx + mn)
            assert excursion_lhs <= excursion_rhs + 1e-12

            quad_ub = (m * c) / (3.0 * mn) - (m * c * c) / (2.0 * (3.0 * mx + c) ** 2)
            assert delta <= quad_ub + 1e-12

            quad_lb = sum(map(lambda y: c / (3.0 * y), cyc)) - (m * c * c) / (18.0 * mn * mn)
            assert quad_lb <= delta + 1e-12

            return (c, m, mn, mx, excursion_lhs / excursion_rhs, delta / quad_ub, quad_lb / delta)

        return tuple(map(check_cyc, unique_map.values()))

    c_vals = tuple(filter(lambda c: c % 3 != 0, range(5, 120, 2)))
    checked = functools.reduce(lambda acc, c: acc + scan_c(c), c_vals, ())
    assert len(checked) >= 20
    max_excursion_ratio = max(map(lambda row: row[4], checked))
    max_quad_ub_ratio = max(map(lambda row: row[5], checked))
    min_quad_lb_ratio = min(map(lambda row: row[6], checked))
    assert max_excursion_ratio <= 1.0 + 1e-12
    assert max_quad_ub_ratio <= 1.0 + 1e-12
    assert min_quad_lb_ratio <= 1.0 + 1e-12
    return {
        "scale_matched_cycles_checked": len(checked),
        "max_excursion_lhs_rhs": round(max_excursion_ratio, 6),
        "max_quad_ub_ratio": round(max_quad_ub_ratio, 6),
        "min_quad_lb_ratio": round(min_quad_lb_ratio, 6),
    }


def main() -> None:
    ast_ok, banned_count = check_ast_loop_free()
    de0104 = verify_de0104_and_post_burnin_q_lock()
    corridors = verify_asymmetric_on_and_cross_slice_gaps()
    spine = verify_triadic_syracuse_spine_and_multigen()
    steiner = verify_excursion_split_and_quadratic_steiner()
    payload = {
        "status": "PASS",
        "ast_loop_free": ast_ok,
        "banned_nodes": banned_count,
        "de0104_post_burnin": de0104,
        "asymmetric_corridors": corridors,
        "triadic_syracuse_spine": spine,
        "quadratic_steiner": steiner,
    }
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign36_asymmetric_corridor_triadic_spine_and_quadratic_steiner.py | Approved | 2026-12-12
