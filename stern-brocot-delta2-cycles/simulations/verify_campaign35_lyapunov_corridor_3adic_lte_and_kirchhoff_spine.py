#!/usr/bin/env python3
"""
Campaign 35 AST-loop-free verification companion covering:
  1. AST self-audit (zero imperative loops or comprehensions).
  2. DE-0103 arithmetic verification: [0]^25 [1] deep density 6/26 > 2/25 and L=849, xi=1
     max_tau = 6.379 across 1/142 slices.
  3. Boundary-strip 3-step Cramer contraction <= 1 - q_0^9 < 1 - 1/19683 < 1 - 1/101250
     across r = 0..45, plus (2*K + 5)-slice Lyapunov block factor 1 - 1/303753.
  4. Dual 3-adic LTE bound 3^v3(2^k +- 1) <= 3*k across k = 1..500, and DE-0102 j = 0 (100%
     hits) vs j = 1..4 (0 hits) on 2^(M_0) == -1 (mod 3^400).
  5. Multiple-of-3 pure-dyadic backward-tree counts (m in {3, 9, 15, 21} at X = 4096) and
     D = 4 Syracuse spine Kirchhoff conservation (u in {5, 7, 11, 13} at X = 4096).
  6. Two-sided scale-matched affine Steiner bracket (c <= (3*x_min + c)*delta,
     3*delta*x_min <= m*c, m*c <= (3*x_max + c)*delta) across primitive 3x + c cycles (c <= 101).
"""

from __future__ import annotations

import ast
import functools
import itertools
import json
import math
import pathlib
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
    return r - mod if 2 * r >= mod else r


def is_three_step_cushioned(r: int, a: int) -> bool:
    return (1 << (3 * r + 8)) < (3 ** a)


def verify_de0103_and_tau_scan() -> dict[str, object]:
    # [0]^25 [1] window density: 6 positions in each period of 26 have >= 20 trailing zeros
    assert Fraction(6, 26) > Fraction(2, 25)

    l_val = 849
    xi = 1
    tot_slices = l_val // 6 + 1

    def slice_tau_stats(r: int) -> tuple[bool, float]:
        m0 = l_val - 3 * r
        m1 = l_val - 3 * (r + 1)
        mod0 = 1 << m0
        mod1 = 1 << m1
        inv3_0 = pow(3, -1, mod0)
        inv3_1 = pow(3, -1, mod1)
        a_min = int((3 * (r + 2) + 2) * math.log(2) / math.log(3)) + 1

        def check_a(a: int) -> float:
            if not is_three_step_cushioned(r, a):
                return 0.0
            s0 = srem_pow2(m0, xi * pow(inv3_0, a + 1, mod0))
            if 160 * abs(s0) <= mod0 and s0 % 81 == 0:
                s1 = srem_pow2(m1, xi * pow(inv3_1, a + 4, mod1))
                if 27 * s1 == s0 and 20 * abs(s1) <= mod1:
                    log2_q = m0 + 2 * padic_val(s0, 3) * math.log2(3) - math.log2(20 * abs(s0))
                    return log2_q / 3.0
            return 0.0

        taus = tuple(map(check_a, range(a_min, 3 * r + 1)))
        mx = max(taus, default=0.0)
        return mx > 0.0, mx

    res = tuple(map(slice_tau_stats, range(0, tot_slices)))
    stub_slices = sum(map(lambda item: 1 if item[0] else 0, res))
    max_tau = max(map(lambda item: item[1], res), default=0.0)
    assert stub_slices == 1 and tot_slices == 142
    assert abs(max_tau - 6.379) < 0.01
    return {
        "bounded_block_density": "6/26 > 2/25",
        "l849_stub_slices": stub_slices,
        "l849_tot_slices": tot_slices,
        "l849_max_tau": round(max_tau, 4),
    }


def verify_strip_and_lyapunov_contraction() -> dict[str, object]:
    p0 = math.log(2) / math.log(3)
    q0 = 1.0 - p0
    assert (q0 ** 9) > (1.0 / 19683.0) > (1.0 / 101250.0)
    triples = tuple(itertools.product((0, 1), (0, 1), (0, 1)))

    def block_valid3(r: int, a: int, b0: int, b1: int, b2: int) -> bool:
        return (
            (1 << (3 * r + 1)) < (3 ** (a + b0))
            and (1 << (3 * r + 2)) < (3 ** (a + b0 + b1))
            and (1 << (3 * r + 3)) < (3 ** (a + b0 + b1 + b2))
        )

    def step_mat_max(r: int, a: int) -> dict[int, float]:
        def add_t(acc: dict[int, float], t: tuple[int, int, int]) -> dict[int, float]:
            if not block_valid3(r, a, t[0], t[1], t[2]):
                return acc
            w = t[0] + t[1] + t[2]
            nxt = dict(acc)
            nxt[a + w] = nxt.get(a + w, 0.0) + (p0 ** w) * (q0 ** (3 - w))
            return nxt

        return functools.reduce(add_t, triples, {})

    def row_sum3(r: int, a: int) -> float:
        d1 = step_mat_max(r, a)

        def expand(dist: dict[int, float], step_r: int) -> dict[int, float]:
            def add_state(acc: dict[int, float], kv: tuple[int, float]) -> dict[int, float]:
                mat = step_mat_max(step_r, kv[0])

                def add_child(acc2: dict[int, float], ckv: tuple[int, float]) -> dict[int, float]:
                    nxt = dict(acc2)
                    nxt[ckv[0]] = nxt.get(ckv[0], 0.0) + kv[1] * ckv[1]
                    return nxt

                return functools.reduce(add_child, mat.items(), acc)

            return functools.reduce(add_state, dist.items(), {})

        d3 = expand(expand(d1, r + 1), r + 2)
        return sum(d3.values())

    strip_states = tuple(
        filter(
            lambda ra: not is_three_step_cushioned(ra[0], ra[1]),
            functools.reduce(
                lambda acc, r: acc + tuple(map(lambda a: (r, a), range(0, 3 * r + 1))),
                range(0, 46),
                (),
            ),
        )
    )
    max_strip_row_sum = max(map(lambda ra: row_sum3(ra[0], ra[1]), strip_states))
    assert max_strip_row_sum <= 1.0 - (q0 ** 9) + 1e-14

    # Check exact (2*K + 5) Lyapunov arithmetic: (2*K + 3) + 303750 * (K + 1) <= 303753 * (K + 3) - (K + 3)
    k_vals = tuple(range(0, 50))
    assert all(
        map(
            lambda k: (2 * k + 3) + 303750 * (k + 1) <= 303753 * (k + 3) - (k + 3),
            k_vals,
        )
    )
    return {
        "max_strip_row_sum": round(max_strip_row_sum, 10),
        "one_minus_q0_pow9": round(1.0 - (q0 ** 9), 10),
        "lyapunov_block_factor": "1 - 1/303753",
    }


def verify_three_adic_lte_and_de0102_repulsion() -> dict[str, object]:
    ks = tuple(range(1, 501))
    assert all(
        map(
            lambda k: (3 ** padic_val((1 << k) - 1, 3)) <= 3 * k
            and (3 ** padic_val((1 << k) + 1, 3)) <= 3 * k,
            ks,
        )
    )

    n_trits = 400
    mod3 = 3 ** n_trits

    def to_trits(val: int, count: int) -> tuple[int, ...]:
        def step(rem: int, left: int, acc: tuple[int, ...]) -> tuple[int, ...]:
            if left == 0:
                return acc
            return step(rem // 3, left - 1, acc + (rem % 3,))

        return step(val, count, ())

    def count_deep16_trit_runs(j: int) -> int:
        alpha_j = pow(2, 90009 * j, mod3)
        trits = to_trits(alpha_j, n_trits)

        def step(acc: tuple[int, int, int, int], item: tuple[int, int]) -> tuple[int, int, int, int]:
            idx, t = item
            r0, r2, hits = acc[0], acc[1], acc[2]
            nr0 = r0 + 1 if t == 0 else 0
            nr2 = r2 + 1 if t == 2 else 0
            nhits = hits + (1 if (idx >= 20 and (nr0 >= 20 or nr2 >= 20)) else 0)
            return (nr0, nr2, nhits, 0)

        return functools.reduce(step, enumerate(trits), (0, 0, 0, 0))[2]

    hits_j0 = count_deep16_trit_runs(0)
    hits_j1_4 = tuple(map(count_deep16_trit_runs, range(1, 5)))
    assert hits_j0 == n_trits - 20
    assert all(map(lambda h: h == 0, hits_j1_4))
    return {
        "lte_3adic_max_k": 500,
        "de0102_j0_hits": hits_j0,
        "de0102_j1_to_4_hits": list(hits_j1_4),
    }


def verify_div3_dyadic_and_kirchhoff_spine() -> dict[str, object]:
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

    def reaches_count(target: int) -> int:
        return sum(map(lambda s: 1 if target in s else 0, orb_sets))

    div3_targets = (3, 9, 15, 21)
    assert all(
        map(
            lambda m: reaches_count(m) == int(math.log2(x_lim // m)) + 1,
            div3_targets,
        )
    )

    d_depth = 4

    def syr_parent(u: int, j: int) -> int:
        if u % 3 == 1:
            return ((1 << (2 * j + 2)) * u - 1) // 3
        return ((1 << (2 * j + 1)) * u - 1) // 3

    def check_u(u: int) -> tuple[int, int, int, int]:
        parents = tuple(map(lambda j: syr_parent(u, j), range(0, d_depth)))
        spine_hits = sum(map(lambda k: 1 if (1 << k) * u <= x_lim else 0, range(0, 2 * d_depth)))
        branch_sum = sum(map(reaches_count, parents))
        tail_count = reaches_count((1 << (2 * d_depth)) * u)
        tot = reaches_count(u)
        assert tot == spine_hits + branch_sum + tail_count
        return (u, tot, spine_hits, branch_sum + tail_count)

    u_results = tuple(map(check_u, (5, 7, 11, 13)))
    return {
        "x_lim": x_lim,
        "div3_pure_dyadic_checked": list(div3_targets),
        "syracuse_spine_d4": list(map(lambda row: {"u": row[0], "tot": row[1], "spine": row[2], "trees": row[3]}, u_results)),
    }


def verify_two_sided_affine_steiner_bracket() -> dict[str, object]:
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
            assert delta > 0.0
            assert c <= (3 * mn + c) * delta + 1e-12
            assert 3 * mn * delta <= m * c + 1e-12
            assert m * c <= (3 * mx + c) * delta + 1e-12
            return (c, m, p_sum, mn, (3 * mn + c) * delta / c, 3 * mn * delta / (m * c), (3 * mx + c) * delta / (m * c))

        return tuple(map(check_cyc, unique_map.values()))

    c_vals = tuple(filter(lambda c: c % 3 != 0, range(1, 102, 2)))
    checked = functools.reduce(lambda acc, c: acc + scan_c(c), c_vals, ())
    assert len(checked) >= 10
    min_lb_ratio = min(map(lambda row: row[4], checked))
    max_mid_ratio = max(map(lambda row: row[5], checked))
    min_ub_ratio = min(map(lambda row: row[6], checked))
    assert min_lb_ratio >= 1.0 - 1e-12
    assert max_mid_ratio <= 1.0 + 1e-12
    assert min_ub_ratio >= 1.0 - 1e-12
    return {
        "scale_matched_cycles_checked": len(checked),
        "min_lb_ratio": round(min_lb_ratio, 6),
        "max_mid_ratio": round(max_mid_ratio, 6),
        "min_ub_ratio": round(min_ub_ratio, 6),
    }


def main() -> None:
    ast_ok, banned_count = check_ast_loop_free()
    de0103 = verify_de0103_and_tau_scan()
    lyap = verify_strip_and_lyapunov_contraction()
    lte = verify_three_adic_lte_and_de0102_repulsion()
    kirch = verify_div3_dyadic_and_kirchhoff_spine()
    steiner = verify_two_sided_affine_steiner_bracket()
    payload = {
        "status": "PASS",
        "ast_loop_free": ast_ok,
        "banned_nodes": banned_count,
        "de0103": de0103,
        "lyapunov_block": lyap,
        "three_adic_lte": lte,
        "kirchhoff_spine": kirch,
        "affine_steiner_bracket": steiner,
    }
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
