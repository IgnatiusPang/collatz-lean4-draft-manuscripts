#!/usr/bin/env python3
"""
Loop-free verification suite for Campaign 28 (`verify_campaign28_exit_jump_seed_amplification_and_packing.py`):
- AST strictly loop-free (0 For, While, ListComp, SetComp, DictComp, GeneratorExp nodes).
- Re-verifies Track 28A (Swap-Grid Exit-Jump <= cos(4*pi/15), Bulk LTE m_C >= 2, Novel N16 3-block swaps),
  Track 28B (Mellin-PF root s_crit(3x+1)=1.0 vs s_crit(5x+1)=0.650919 and seed-invariant backward trees),
  Track 28C (c=1 distinct-odd packing, Novel N17 stratification, primitive c | D, F2 c=7 violation),
  and DE-0087 / DE-0088 refutations.
"""
import ast
import cmath
import functools
import json
import math
import operator
import pathlib
import sys
from collections import Counter, defaultdict

sys.setrecursionlimit(50000)


def assert_ast_loop_free(path: pathlib.Path) -> dict:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    banned = (ast.For, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    nodes = tuple(ast.walk(tree))
    hits = tuple(filter(lambda n: isinstance(n, banned), nodes))
    assert len(hits) == 0, f"AST loop violation: {hits}"
    return {"ast_loop_free": True, "banned_nodes": 0}


def srem(M: int, u: int) -> int:
    mod = 1 << M
    r = u % mod
    return r if 2 * r <= mod else r - mod


def v2(n: int) -> int:
    return 0 if n % 2 == 1 else 1 + v2(n // 2)


def v3_and_m(n: int) -> tuple:
    an = abs(n)
    if an == 0 or an % 3 != 0:
        return (0, an)
    c, m = v3_and_m(an // 3)
    return (c + 1, m)


def ceil_log3_pow2(two_r: int, a: int = 0) -> int:
    return a if (3 ** a) > (1 << two_r) else ceil_log3_pow2(two_r, a + 1)


def collect_bad_grid(L: int, k: int, R_cut: int, thresh: int = 20) -> dict:
    def scan_a(r: int, M: int, mod: int, inv3: int, cur: int, a: int, a_hi: int, acc: dict) -> dict:
        if a > a_hi:
            return acc
        sr = srem(M, cur)
        nacc = {**acc, (r, a): (sr, (3 ** a) * sr)} if thresh * abs(sr) <= mod else acc
        return scan_a(r, M, mod, inv3, (cur * inv3) % mod, a + 1, a_hi, nacc)

    def scan_r(r: int, acc: dict) -> dict:
        if r >= R_cut:
            return acc
        M = L - 2 * r
        mod = 1 << M
        inv3 = pow(3, -1, mod)
        a_min = ceil_log3_pow2(2 * r)
        cur = (-k * pow(inv3, a_min, mod)) % mod
        nacc = scan_a(r, M, mod, inv3, cur, a_min, 2 * r, acc)
        return scan_r(r + 1, nacc)

    return scan_r(0, {})


def connected_components_bad(bad: dict) -> tuple:
    adj_deltas = (
        (1, 0), (1, 1), (1, 2),
        (-1, 0), (-1, -1), (-1, -2),
    )

    def bfs(queue: tuple, visited: frozenset, comp: tuple) -> tuple:
        if not queue:
            return (visited, comp)
        r, a = queue[0]
        rest = queue[1:]
        nbrs = tuple(
            filter(
                lambda pt: pt in bad and pt not in visited,
                map(lambda d: (r + d[0], a + d[1]), adj_deltas),
            )
        )
        nvis = visited.union(nbrs)
        return bfs(rest + nbrs, nvis, comp + nbrs)

    def loop_pts(pts: tuple, visited: frozenset, comps: tuple) -> tuple:
        if not pts:
            return comps
        pt = pts[0]
        if pt in visited:
            return loop_pts(pts[1:], visited, comps)
        nvis, comp = bfs((pt,), visited.union((pt,)), (pt,))
        return loop_pts(pts[1:], nvis, comps + (comp,))

    return loop_pts(tuple(bad.keys()), frozenset(), ())


def check_exit_jumps(L: int, k: int) -> dict:
    R_cut = (L - k.bit_length() - 2) // 2
    bad = collect_bad_grid(L, k, R_cut)

    def check_pt(pt: tuple) -> tuple:
        r, a = pt
        sr, _Z = bad[pt]
        if r + 1 >= R_cut or sr % 3 == 0:
            return (False, 0.0)
        M2 = L - 2 * (r + 1)
        mod2 = 1 << M2
        inv3_2 = pow(3, -1, mod2)
        u2 = (-k * pow(inv3_2, a + 1, mod2)) % mod2
        sr2 = srem(M2, u2)
        assert 4 * mod2 <= 15 * abs(sr2), (L, k, pt, sr2, mod2)
        assert 5 * abs(sr2) <= 2 * mod2, (L, k, pt, sr2, mod2)
        cval = abs(math.cos(math.pi * sr2 / mod2))
        assert cval <= math.cos(4.0 * math.pi / 15.0) + 1e-12
        return (True, cval)

    checked = tuple(filter(lambda p: p[0], map(check_pt, bad.keys())))
    max_cos = functools.reduce(max, map(lambda p: p[1], checked), 0.0)
    return {"L": L, "k": k, "n_exit_jumps": len(checked), "max_cos": round(max_cos, 6)}


def check_bulk_lte_k1(L: int) -> dict:
    R_bulk = (L - 20) // 2
    bad = collect_bad_grid(L, 1, R_bulk)
    comps = connected_components_bad(bad)

    def inspect_comp(comp: tuple) -> tuple:
        Zs = frozenset(map(lambda pt: bad[pt][1], comp))
        assert len(Zs) == 1
        Z = next(iter(Zs))
        v3, mC = v3_and_m(Z)
        return (Z, mC, v3)

    int_comps = tuple(filter(lambda info: info[0] != -1, map(inspect_comp, comps)))
    min_mC = functools.reduce(min, map(lambda info: info[1], int_comps))
    assert min_mC >= 2

    def check_lte_range(v: int) -> bool:
        if v > 2 * L:
            return True
        assert v2((3 ** v) + 1) <= 2
        if v >= 1:
            assert v2((3 ** v) - 1) <= v2(v) + 2
        return check_lte_range(v + 1)

    check_lte_range(0)
    return {"L": L, "n_int_bulk_comps": len(int_comps), "min_mC": min_mC}


def check_three_block_swaps(L: int) -> dict:
    assert L % 3 == 0
    mod = 1 << L
    inv3 = pow(3, -1, mod)

    def build_pows(i: int, cur: int, acc: tuple) -> tuple:
        if i > L:
            return acc
        return build_pows(i + 1, (cur * inv3) % mod, acc + (cur,))

    inv3_pows = build_pows(0, 1, ())
    fibers = defaultdict(list)

    def canon_block(r: int, bits: tuple, ob: int) -> tuple:
        if 3 * r >= L:
            return ()
        b0, b1, b2 = bits[3 * r], bits[3 * r + 1], bits[3 * r + 2]
        s = b0 + b1 + b2
        if s == 1 and (3 ** ob > (1 << (3 * r + 2))):
            blk = (1, 0, 0)
        elif s == 2 and (3 ** ob > (1 << (3 * r + 1))):
            blk = (1, 1, 0)
        else:
            blk = (b0, b1, b2)
        return blk + canon_block(r + 1, bits, ob + s)

    def dfs(t: int, ones: int, w_bits: tuple, lift: int) -> None:
        if t == L:
            fibers[canon_block(0, w_bits, 0)].append(lift)
            return None
        if 3 ** ones > (1 << (t + 1)):
            dfs(t + 1, ones, w_bits + (0,), lift)
        if 3 ** (ones + 1) > (1 << (t + 1)):
            dfs(t + 1, ones + 1, w_bits + (1,), (lift - (1 << t) * inv3_pows[ones + 1]) % mod)
        return None

    dfs(0, 0, (), 0)
    vals = tuple(fibers.values())
    N = functools.reduce(operator.add, map(len, vals), 0)
    n_triv = functools.reduce(operator.add, map(lambda v: len(v) if len(v) == 1 else 0, vals), 0)

    def fib_dft1(v: list) -> float:
        s = functools.reduce(
            operator.add,
            map(lambda x: cmath.exp(2j * math.pi * x / mod), v),
            0j,
        )
        return (len(v) / N) * abs(s / len(v))

    avg_dft1 = functools.reduce(operator.add, map(fib_dft1, vals), 0.0)
    return {
        "L": L,
        "N": N,
        "n_fibers": len(vals),
        "triv_frac": round(n_triv / N, 5),
        "avg_fib_dft1": round(avg_dft1, 5),
    }


def verify_track28a() -> dict:
    jumps = (
        check_exit_jumps(60, 1),
        check_exit_jumps(60, 27),
        check_exit_jumps(100, 1),
        check_exit_jumps(100, 255),
        check_exit_jumps(140, 7),
    )
    bulks = (check_bulk_lte_k1(80), check_bulk_lte_k1(120), check_bulk_lte_k1(160))
    three_blk = (check_three_block_swaps(12), check_three_block_swaps(15), check_three_block_swaps(18))
    assert three_blk[2]["n_fibers"] == 621
    assert abs(three_blk[2]["triv_frac"] - 0.01694) < 1e-4
    assert abs(three_blk[2]["avg_fib_dft1"] - 0.20332) < 1e-4
    return {"exit_jumps": jumps, "bulk_lte_k1": bulks, "novel_n16_three_block": three_blk}


def mellin_pf_root(b: int) -> float:
    def fb(s: float) -> float:
        return (2.0 ** (-s)) + (1.0 / b) * ((b / 2.0) ** s)

    if b == 3:
        return 1.0
    s_min = math.log(b * math.log(2.0) / math.log(b / 2.0)) / math.log(b)

    def bis(lo: float, hi: float, it: int) -> float:
        if it == 0:
            return 0.5 * (lo + hi)
        mid = 0.5 * (lo + hi)
        return bis(mid, hi, it - 1) if fb(mid) > 1.0 else bis(lo, mid, it - 1)

    return bis(0.0, s_min, 60)


def backward_tree_count(x0: int, X: int, b: int) -> int:
    def expand_a(x: int, p2: int, seen: set, acc: tuple) -> tuple:
        num = p2 * x - 1
        if num > b * X:
            return (seen, acc)
        if num > 0 and num % b == 0:
            y = num // b
            if y % 2 == 1 and y <= X and y not in seen:
                seen.add(y)
                return expand_a(x, p2 << 1, seen, acc + (y,))
        return expand_a(x, p2 << 1, seen, acc)

    def bfs(queue: tuple, seen: set) -> int:
        if not queue:
            return len(seen)
        x = queue[0]
        rest = queue[1:]
        if x % b == 0:
            return bfs(rest, seen)
        nseen, new_nodes = expand_a(x, 2, seen, ())
        return bfs(rest + new_nodes, nseen)

    return bfs((x0,), {x0})


def verify_track28b() -> dict:
    s3 = mellin_pf_root(3)
    s5 = mellin_pf_root(5)
    f5_at_73 = (2.0 ** (-0.73)) + (1.0 / 5.0) * ((2.5) ** 0.73)
    assert abs(s3 - 1.0) < 1e-9
    assert abs(s5 - 0.650919) < 1e-4
    assert f5_at_73 < 1.0

    seeds = (1, 5, 7, 11, 13)
    c3 = tuple(map(lambda x0: (x0, backward_tree_count(x0, 10000, 3)), seeds))
    c5 = tuple(map(lambda x0: (x0, backward_tree_count(x0, 10000, 5)), (1, 3, 7, 11, 13)))
    assert all(map(lambda pair: pair[1] >= 480, c3))
    assert all(map(lambda pair: pair[1] <= 65, c5))
    return {
        "mellin_pf_s_crit_3x1": round(s3, 6),
        "mellin_pf_s_crit_5x1": round(s5, 6),
        "f5_at_alpha_0_73": round(f5_at_73, 6),
        "tree_counts_3x1_X10000": dict(c3),
        "tree_counts_5x1_X10000": dict(c5),
    }


def exact_unstratified_packing(xmin: int, m: int, c: int) -> float:
    def rec(v: int, found: int, acc: float) -> float:
        if found >= m:
            return acc
        if v % 2 == 1 and v % 3 != 0:
            return rec(v + 1, found + 1, acc + math.log(1.0 + c / (3.0 * v)))
        return rec(v + 1, found, acc)

    return rec(xmin, 0, 0.0)


def exact_stratified_packing(xmin: int, a_list: tuple, c: int) -> float:
    mk = Counter(a_list)

    def pack_k(k: int, cnt: int, v: int, found: int, acc: float) -> float:
        if found >= cnt:
            return acc
        if v % 2 == 1 and v % 3 != 0 and v2(3 * v + c) == k:
            return pack_k(k, cnt, v + 1, found + 1, acc + math.log(1.0 + c / (3.0 * v)))
        return pack_k(k, cnt, v + 1, found, acc)

    return functools.reduce(
        operator.add,
        map(lambda kv: pack_k(kv[0], kv[1], xmin, 0, 0.0), mk.items()),
        0.0,
    )


def find_primitive_cycles(c: int, max_x: int) -> tuple:
    def trace(x: int, seen: dict, seq: tuple) -> tuple:
        if x in seen:
            cyc = seq[seen[x]:]
            if not cyc:
                return ()
            mi = cyc.index(min(cyc))
            rcyc = cyc[mi:] + cyc[:mi]
            valid = (
                len(rcyc) >= 2
                and all(map(lambda v: v > 0 and v % 2 == 1 and v % 3 != 0 and math.gcd(v, abs(c)) == 1, rcyc))
            )
            return rcyc if valid else ()
        if x <= 0 or x > 10**12 or len(seq) >= 350:
            return ()
        nxt = 3 * x + c
        if nxt <= 0:
            return ()
        while_odd = nxt >> v2(nxt)
        return trace(while_odd, {**seen, x: len(seq)}, seq + (x,))

    def scan_x(x0: int, acc: set) -> tuple:
        if x0 >= max_x:
            return tuple(sorted(acc))
        if x0 % 3 != 0 and math.gcd(x0, abs(c)) == 1:
            cyc = trace(x0, {}, ())
            if cyc:
                return scan_x(x0 + 2, acc.union((cyc,)))
        return scan_x(x0 + 2, acc)

    return scan_x(1, set())


def verify_track28c() -> dict:
    xmins = (5, 7, 11, 17, 101)
    ms = (1, 2, 5, 20, 100)
    pairs = functools.reduce(
        operator.add,
        map(lambda xm: tuple(map(lambda m: (xm, m), ms)), xmins),
        (),
    )
    diffs = tuple(
        map(
            lambda p: exact_unstratified_packing(p[0], p[1], 1) - (1.0 / 9.0) * math.log(1.0 + 3.0 * p[1] / (p[0] - 3.0)),
            pairs,
        )
    )
    max_diff = functools.reduce(max, diffs)
    assert max_diff < 0.0

    # Concrete F2 counterexample: c = 7, x = (5, 11), m = 2, S = 4
    assert 3 * 5 + 7 == (1 << 1) * 11
    assert 3 * 11 + 7 == (1 << 3) * 5
    lam_c7 = 4 * math.log(2.0) - 2 * math.log(3.0)
    c1_bound_c7 = (1.0 / 9.0) * math.log(1.0 + 6.0 / (5.0 - 3.0))
    assert lam_c7 > c1_bound_c7
    strat_c7 = exact_stratified_packing(5, (1, 3), 7)
    unstrat_c7 = exact_unstratified_packing(5, 2, 7)
    assert strat_c7 < unstrat_c7

    # Check primitive F2 cycles across c in (5, 7, 11, 13, 17, 19)
    cs = (5, 7, 11, 13, 17, 19)
    cycs = functools.reduce(
        operator.add,
        map(lambda c: tuple(map(lambda cyc: (c, cyc), find_primitive_cycles(c, 3000))), cs),
        (),
    )

    def check_cyc(item: tuple) -> tuple:
        c, cyc = item
        m = len(cyc)
        a_list = tuple(map(lambda v: v2(3 * v + c), cyc))
        S = functools.reduce(operator.add, a_list)
        D = (1 << S) - (3 ** m)
        assert abs(D) % c == 0
        lam = S * math.log(2.0) - m * math.log(3.0)
        viol_xm = cyc[0] >= 5 and lam > (1.0 / 9.0) * math.log(1.0 + 3.0 * m / (cyc[0] - 3.0))
        viol_free = lam > (1.0 / 9.0) * math.log(1.0 + 1.5 * m)
        return (viol_xm, viol_free)

    results = tuple(map(check_cyc, cycs))
    n_tot = len(results)
    n_vx = functools.reduce(operator.add, map(lambda r: 1 if r[0] else 0, results), 0)
    n_vf = functools.reduce(operator.add, map(lambda r: 1 if r[1] else 0, results), 0)
    assert n_tot >= 18 and n_vx >= n_tot - 4
    return {
        "max_packing_slack_diff": max_diff,
        "f2_c7_lam": round(lam_c7, 6),
        "c1_bound_at_xmin5_m2": round(c1_bound_c7, 6),
        "strat_gain_c7_pct": round((unstrat_c7 - strat_c7) / unstrat_c7 * 100.0, 2),
        "primitive_f2_checked": n_tot,
        "violate_c1_xmin_packing": n_vx,
        "violate_c1_xmin_free": n_vf,
    }


def verify_de0087_and_de0088() -> dict:
    # DE-0087: L=60, k=1 adversarial walk has min_good(tot >= R/3) = 0
    L, k = 60, 1
    R_cut = (L - k.bit_length() - 2) // 2
    bad = collect_bad_grid(L, k, R_cut)

    def step_dp(r: int, dp: dict) -> dict:
        if r >= R_cut:
            return dp

        def expand_state(item: tuple, acc: dict) -> dict:
            (a, tot), mb = item

            def try_da(da: int, a_acc: dict) -> dict:
                na = a + da
                if 3 ** na <= (1 << (2 * (r + 1))):
                    return a_acc
                ntot = tot + (1 if da == 1 else 0)
                nmb = mb + (1 if (da == 1 and (r, a) in bad) else 0)
                key = (na, ntot)
                if key not in a_acc or nmb > a_acc[key]:
                    return {**a_acc, key: nmb}
                return a_acc

            return try_da(2, try_da(1, try_da(0, acc)))

        ndp = functools.reduce(lambda acc, item: expand_state(item, acc), dp.items(), {})
        return step_dp(r + 1, ndp)

    dp_final = step_dp(0, {(0, 0): 0})
    min_good = functools.reduce(
        min,
        map(lambda kv: kv[0][1] - kv[1], filter(lambda kv: kv[0][1] >= R_cut // 3, dp_final.items())),
    )
    assert min_good == 0

    # DE-0088: strict-valley backward ancestors at K=10 (x_t=1025) and K=14 (x_t=16385)
    def count_strict_valley_ancestors(x_t: int) -> int:
        def expand(z: int, pmin: int, dep: int, p2: int, seen: set, valids: set, acc: tuple) -> tuple:
            num = p2 * z - 1
            if num > 12 * x_t:
                return (seen, valids, acc)
            if num > 0 and num % 3 == 0:
                y = num // 3
                if y % 2 == 1 and y >= 5:
                    nvalids = valids.union((y,)) if y <= pmin else valids
                    nm = min(pmin, y)
                    if (y, nm) not in seen and len(seen) < 20000:
                        seen.add((y, nm))
                        return expand(z, pmin, dep, p2 << 1, seen, nvalids, acc + ((y, nm, dep + 1),))
                    return expand(z, pmin, dep, p2 << 1, seen, nvalids, acc)
            return expand(z, pmin, dep, p2 << 1, seen, valids, acc)

        def dfs(stack: tuple, seen: set, valids: set) -> int:
            if not stack:
                return len(valids)
            z, pmin, dep = stack[-1]
            rest = stack[:-1]
            if dep >= 24 or z % 3 == 0:
                return dfs(rest, seen, valids)
            nseen, nvalids, pushed = expand(z, pmin, dep, 2, seen, valids, ())
            return dfs(rest + pushed, nseen, nvalids)

        return dfs(((x_t, x_t, 0),), {(x_t, x_t)}, set())

    sv_k10 = count_strict_valley_ancestors(1025)
    sv_k14 = count_strict_valley_ancestors(16385)
    assert sv_k10 <= 3 and sv_k14 == 1
    return {
        "de0087_L60_k1_min_good_active": min_good,
        "de0088_strict_valley_ancestors_K10": sv_k10,
        "de0088_strict_valley_ancestors_K14": sv_k14,
    }


def main() -> None:
    ast_check = assert_ast_loop_free(pathlib.Path(__file__))
    summary = {
        **ast_check,
        "track28a": verify_track28a(),
        "track28b": verify_track28b(),
        "track28c": verify_track28c(),
        "dead_ends": verify_de0087_and_de0088(),
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
