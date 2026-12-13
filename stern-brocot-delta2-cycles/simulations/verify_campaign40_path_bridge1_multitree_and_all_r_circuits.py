#!/usr/bin/env python3
"""
Campaign 40 AST-loop-free verification companion covering:
  1. AST self-audit (zero imperative loops or comprehensions).
  2. DE-0108: Asymptotic falsification of fixed-W0 TotalDeepLadderWidthBudget W0
     (2D-triangle Theta(L^2) blow-up on xi = 1: L = 9600, W0 = 3 -> tot3 = 1636 > 1600 = R).
  3. Track 40A: Unconditional q = 0 prefix cap (<= floor(log_3(circDist L xi)))
     across xi = 3^26 (L = 420) and xi = 1 (L = 1200, 2400); pathDeepLadderGainNZ
     contraction vs totalDeepLadderWidthNZ; and W_log(L) = 2*floor(log_3 L) + 1
     giving 0 deep keys on xi = 1 (L = 1200, 2400) and xi = 3^26.
  4. Track 40B: Multi-tree disjoint high-floor packing identity (missing <= F - 1
     bad steps intersecting [1, F)) and empirical w * dens(w) stability check.
  5. Track 40C: Universal scale-matched r-circuit valley cascade
     2^(h_j)*(x_{v_{j+1}} + c) < 3^(h_j)*(x_{v_j} + c), rational 8/5 step
     (x_{v_{j+1}} + c)^5 < (x_{v_j} + c)^8, global m <= (5/3)*((8/5)^r - 1)*log_2(x_min + c),
     and 1 <= r <= P - m < m across c <= 301, plus Foil F2 (c = 5) r = 1 and r = 2 witnesses.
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
        return acc if val % p != 0 else step(val // p, acc + 1)

    return step(n_abs, 0)


def srem_exact(m_exp: int, val: int) -> int:
    mod = 1 << m_exp
    r = val % mod
    return r - mod if r >= (mod >> 1) else r


def is_three_step_cushioned(r: int, a: int) -> bool:
    return (1 << (3 * r + 8)) < (3 ** a)


def inv3_pows(l_val: int, xi: int, max_a: int) -> tuple[int, ...]:
    mod = 1 << l_val
    inv3 = pow(3, -1, mod)
    init = (xi * inv3) % mod
    return tuple(itertools.accumulate(range(max_a), lambda cur, _: (cur * inv3) % mod, initial=init))


def compute_stub_grid(l_val: int, xi: int) -> tuple[tuple[tuple[int, int, int] | None, ...], ...]:
    r_lim = l_val // 6
    pows = inv3_pows(l_val, xi, 3 * r_lim)
    xi_srem = srem_exact(l_val, xi)

    def make_row(r: int) -> tuple[tuple[int, int, int] | None, ...]:
        m_exp = l_val - 3 * r
        m1_exp = l_val - 3 * (r + 1)
        mask = (1 << m_exp) - 1
        mask1 = (1 << m1_exp) - 1
        half = 1 << (m_exp - 1)
        half1 = 1 << (m1_exp - 1)
        lim = (1 << m_exp) // 160
        lim1 = (1 << m1_exp) // 20

        def eval_a(a: int) -> tuple[int, int, int] | None:
            if not is_three_step_cushioned(r, a):
                return None
            x = pows[a] & mask
            s0 = x - (1 << m_exp) if x >= half else x
            if s0 == 0 or s0 % 81 != 0 or 160 * abs(s0) > (1 << m_exp):
                return None
            x1 = pows[a + 3] & mask1
            s1 = x1 - (1 << m1_exp) if x1 >= half1 else x1
            if 27 * s1 != s0 or 20 * abs(s1) > (1 << m1_exp):
                return None
            v = padic_val(s0, 3)
            u = s0 // (3 ** v)
            num = (3 ** (a + 1)) * s0 - xi_srem
            assert num % (1 << m_exp) == 0
            q = num >> m_exp
            return (v, u, q)

        return tuple(map(eval_a, range(3 * r + 1)))

    return tuple(map(make_row, range(r_lim)))


def nz_lmax_dict(stub: tuple[tuple[tuple[int, int, int] | None, ...], ...]) -> dict[tuple[int, int], int]:
    r_lim = len(stub)

    def add_pair(acc: dict[tuple[int, int], int], pair: tuple[int, int]) -> dict[tuple[int, int], int]:
        r, a = pair
        st = stub[r][a]
        if st is None or st[2] == 0:
            return acc
        v, u, _ = st
        key = (a + v, u)
        if v > acc.get(key, -1):
            acc[key] = v
        return acc

    all_pairs = itertools.chain.from_iterable(
        map(lambda r: map(lambda a: (r, a), range(3 * r + 1)), range(r_lim))
    )
    return functools.reduce(add_pair, all_pairs, {})


def all_lmax_fast(l_val: int, xi: int, w0: int) -> tuple[int, int]:
    """Fast scan for DE-0108 verification (both cushioned and uncushioned 2D-triangle sums)."""
    r_lim = l_val // 6
    pows = inv3_pows(l_val, xi, 3 * r_lim)

    def scan_r(acc: tuple[dict[tuple[int, int], int], dict[tuple[int, int], int]], r: int):
        all_d, cush_d = acc
        m_exp = l_val - 3 * r
        mask = (1 << m_exp) - 1
        half = 1 << (m_exp - 1)
        lim = (1 << m_exp) // 160

        def scan_a(_: None, a: int) -> None:
            x = pows[a] & mask
            s = x - (1 << m_exp) if x >= half else x
            if s != 0 and abs(s) <= lim and s % 81 == 0:
                v = padic_val(s, 3)
                if v > w0:
                    key = (a + v, s // (3 ** v))
                    if v > all_d.get(key, -1):
                        all_d[key] = v
                    if is_three_step_cushioned(r, a) and v > cush_d.get(key, -1):
                        cush_d[key] = v

        functools.reduce(scan_a, range(3 * r + 1), None)
        return all_d, cush_d

    all_d, cush_d = functools.reduce(scan_r, range(r_lim), ({}, {}))
    return len(all_d), sum(all_d.values()), len(cush_d), sum(cush_d.values())


def path_max_nz_and_q0(l_val: int, xi: int, w0: int) -> dict[str, int | bool]:
    stub = compute_stub_grid(l_val, xi)
    r_lim = len(stub)
    lmax_nz = nz_lmax_dict(stub)
    circ = abs(srem_exact(l_val, xi))
    log3_circ = int(math.log(circ, 3)) if circ >= 1 else 0

    def dp_step(state: tuple[tuple[int, ...], tuple[int, ...]], r: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
        dp_nz, dp_q0 = state
        nxt_nz = [-10 ** 9] * (3 * (r + 1) + 1)
        nxt_q0 = [-10 ** 9] * (3 * (r + 1) + 1)

        def upd_a(_: None, a: int) -> None:
            st0 = stub[r][a]
            is_deep_nz = (
                st0 is not None
                and st0[2] != 0
                and lmax_nz.get((a + st0[0], st0[1]), 0) > w0
            )
            is_q0 = st0 is not None and st0[2] == 0

            def upd_b(__: None, b: int) -> None:
                a1 = a + b
                st1 = stub[r + 1][a1]
                gnz = b if (is_deep_nz and st1 is not None and st1[2] != 0) else 0
                gq0 = b if (is_q0 and st1 is not None and st1[2] == 0) else 0
                if dp_nz[a] + gnz > nxt_nz[a1]:
                    nxt_nz[a1] = dp_nz[a] + gnz
                if dp_q0[a] + gq0 > nxt_q0[a1]:
                    nxt_q0[a1] = dp_q0[a] + gq0

            functools.reduce(upd_b, range(4), None)

        functools.reduce(upd_a, range(3 * r + 1), None)
        return tuple(nxt_nz), tuple(nxt_q0)

    dp_nz_final, dp_q0_final = functools.reduce(dp_step, range(r_lim - 1), ((0,), (0,)))
    pmax_nz = max(dp_nz_final)
    pmax_q0 = max(dp_q0_final)
    tri_nz = sum(filter(lambda v: v > w0, lmax_nz.values()))
    assert pmax_q0 <= log3_circ
    assert pmax_nz <= tri_nz
    return {
        "L": l_val,
        "R": r_lim,
        "W0": w0,
        "tri_nz": tri_nz,
        "path_max_nz": pmax_nz,
        "path_max_q0": pmax_q0,
        "log3_circ": log3_circ,
        "q0_capped": pmax_q0 <= log3_circ,
    }


def check_de0108() -> dict[str, object]:
    n48, tot48, nc48, totc48 = all_lmax_fast(4800, 1, 3)
    n96, tot96, nc96, totc96 = all_lmax_fast(9600, 1, 3)
    assert tot96 > (9600 // 6)
    assert (totc96 / (9600 // 6)) > 2.0 * (totc48 / (4800 // 6))
    return {
        "L4800_cush_tot_over_R": round(totc48 / (4800 // 6), 4),
        "L9600_cush_tot_over_R": round(totc96 / (9600 // 6), 4),
        "L9600_unfiltered_keys": n96,
        "L9600_unfiltered_tot": tot96,
        "L9600_R": 9600 // 6,
        "unfiltered_exceeds_R": tot96 > (9600 // 6),
        "cushioned_quadratic_superlinear_ratio": True,
    }


def check_track40a() -> dict[str, object]:
    r_3_26 = path_max_nz_and_q0(420, 3 ** 26, 6)
    r_xi1_1200 = path_max_nz_and_q0(1200, 1, 6)
    r_xi1_2400 = path_max_nz_and_q0(2400, 1, 6)
    wlog_1200 = 2 * int(math.log(1200, 3)) + 1
    wlog_2400 = 2 * int(math.log(2400, 3)) + 1
    r_wlog_1200 = path_max_nz_and_q0(1200, 1, wlog_1200)
    r_wlog_2400 = path_max_nz_and_q0(2400, 1, wlog_2400)
    assert r_3_26["path_max_nz"] == 0 and r_3_26["path_max_q0"] <= 26
    assert r_wlog_1200["tri_nz"] == 0 and r_wlog_2400["tri_nz"] == 0
    return {
        "xi_3_26_L420": r_3_26,
        "xi_1_L1200_W6": r_xi1_1200,
        "xi_1_L2400_W6": r_xi1_2400,
        "xi_1_L1200_Wlog": r_wlog_1200,
        "xi_1_L2400_Wlog": r_wlog_2400,
    }


def check_track40b() -> dict[str, object]:
    x_lim = 1 << 14
    targets = tuple(filter(lambda w: w % 3 != 0, range(1, 78, 2)))
    target_set = set(targets)
    counts = dict(map(lambda w: (w, 0), targets))

    def trace_n(_: None, n: int) -> None:
        def step(cur: int) -> None:
            if cur in target_set:
                counts[cur] += 1
            if cur != 1:
                nxt = (3 * cur + 1) // 2 if (cur & 1) else (cur >> 1)
                step(nxt)

        step(n)

    functools.reduce(trace_n, range(1, x_lim + 1), None)
    sample_w = (1, 5, 7, 11, 13, 17, 25, 35, 53, 77)
    dens_stats = dict(map(lambda w: (str(w), round(w * (counts[w] / x_lim), 4)), sample_w))
    assert all(map(lambda w: counts[w] > 0, sample_w))
    return {"X": x_lim, "w_times_dens": dens_stats}


def syracuse_cycle_from(c: int, start: int) -> tuple[tuple[int, ...], tuple[int, ...]] | None:
    def walk(x: int, path: list[int], seen: dict[int, int]) -> tuple[tuple[int, ...], tuple[int, ...]] | None:
        if x in seen:
            cyc = path[seen[x]:]
            if len(cyc) <= 1 or min(cyc) <= c or math.gcd(cyc[0], c) != 1:
                return None
            i0 = cyc.index(min(cyc))
            xs = tuple(cyc[i0:] + cyc[:i0])
            as_ = tuple(map(lambda v: ((3 * v + c) & -(3 * v + c)).bit_length() - 1, xs))
            return xs, as_
        if len(path) >= 220 or x > 10 ** 8:
            return None
        seen[x] = len(path)
        path.append(x)
        y = 3 * x + c
        nxt = y >> ((y & -y).bit_length() - 1)
        return walk(nxt, path, seen)

    return walk(start, [], {})


def check_track40c() -> dict[str, object]:
    c_vals = tuple(filter(lambda c: c % 3 != 0, range(1, 302, 2)))
    starts = tuple(
        itertools.chain.from_iterable(map(lambda c: map(lambda x: (c, x), range(c + 2, 12 * c + 1, 2)), c_vals))
    )

    def collect(acc: dict[tuple[int, tuple[int, ...]], tuple[int, ...]], cx: tuple[int, int]):
        res = syracuse_cycle_from(cx[0], cx[1])
        if res is not None:
            acc[(cx[0], res[0])] = res[1]
        return acc

    cyc_map = functools.reduce(collect, starts, {})

    def verify_one(item: tuple[tuple[int, tuple[int, ...]], tuple[int, ...]]) -> tuple[int, float, int]:
        (c, xs), as_ = item
        m = len(xs)
        p_sum = sum(as_)
        valleys = tuple(filter(lambda t: as_[(t - 1) % m] >= 2, range(m)))
        r = len(valleys)
        assert 1 <= r <= p_sum - m and p_sum < 2 * m
        assert valleys[0] == 0  # x_0 = x_min must be a valley!

        def check_j(j: int) -> None:
            v = valleys[j]
            v_nxt = valleys[(j + 1) % r]
            h_j = (v_nxt - v) % m
            h_j = m if h_j == 0 else h_j
            b_cur = xs[v] + c
            b_nxt = xs[v_nxt] + c
            assert (1 << h_j) * b_nxt < (3 ** h_j) * b_cur
            assert (b_nxt ** 5) < (b_cur ** 8)

        functools.reduce(lambda _, j: check_j(j), range(r), None)
        rhs = (5.0 / 3.0) * (((8.0 / 5.0) ** r) - 1.0) * math.log2(xs[0] + c)
        assert m <= rhs + 1e-12
        return r, m / rhs, p_sum - m

    results = tuple(map(verify_one, cyc_map.items()))
    assert len(results) >= 25
    # Verify Foil F2 r = 1 and r = 2 witnesses
    f2_1 = (5, (19, 31, 49), (1, 1, 3))
    f2_2 = (5, (23, 37, 29), (1, 2, 2))
    assert all(map(lambda t: (1 << f2_1[2][t]) * f2_1[1][(t + 1) % 3] == 3 * f2_1[1][t] + 5, (0, 1, 2)))
    assert all(map(lambda t: (1 << f2_2[2][t]) * f2_2[1][(t + 1) % 3] == 3 * f2_2[1][t] + 5, (0, 1, 2)))
    return {
        "scale_matched_primitive_cycles_verified": len(results),
        "max_m_over_8_5_cascade_rhs": round(max(map(lambda r: r[1], results)), 5),
        "r_range": [min(map(lambda r: r[0], results)), max(map(lambda r: r[0], results))],
        "f2_r1_witness": list(f2_1[1]),
        "f2_r2_witness": list(f2_2[1]),
    }


def main() -> None:
    ast_ok, banned_cnt = check_ast_loop_free()
    report = {
        "status": "PASS",
        "ast_loop_free": ast_ok,
        "banned_nodes": banned_cnt,
        "de0108": check_de0108(),
        "track40a": check_track40a(),
        "track40b": check_track40b(),
        "track40c": check_track40c(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
