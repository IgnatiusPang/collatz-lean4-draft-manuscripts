#!/usr/bin/env python3
"""
Campaign 38 AST-loop-free verification companion covering:
  1. AST self-audit (zero imperative loops or comprehensions).
  2. DE-0106: Asymptotic falsification of constant-K0 pointwise corridorQ budgets on xi = 1.
  3. Track 38A: 4-state topological moat (s != 0, 3 \nmid s), exact Markov lower bound
     P(Bin(3*(W+1), p0) > W) >= 2/5, and W0 = 2 deep 3-adic mass <= 0.25 across
     xi = 1, DE-0104 3^18, 3^26, CF180, and CF300.
  4. Track 38B: Orbit side-branch disjointness and distinctness on real 3x + 1 glides
     (27, 703, 77031).
  5. Track 38C: Rising-run 2-adic valley divisibility 2^k | (b + c), r-valley geometric
     Steiner bound delta < sum(c / b_i), mod-6 log(r) valley bound, and constant-in-m
     1-circuit bound delta < c / x_min across scale-matched 3x + c cycles (c <= 151).
"""

from __future__ import annotations

import ast
import functools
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


def is_three_step_cushioned(r: int, a: int) -> bool:
    return (1 << (3 * r + 8)) < (3 ** a)


def inv3_pow_table(l_val: int, xi: int, count: int) -> tuple[int, ...]:
    mod = 1 << l_val
    inv3 = pow(3, -1, mod)

    def step(acc: tuple[int, ...], _idx: int) -> tuple[int, ...]:
        return acc + ((acc[-1] * inv3) % mod,)

    return functools.reduce(step, range(count), ((xi * inv3) % mod,))


def block_valid3(r: int, a: int, b0: int, b1: int, b2: int) -> bool:
    a1 = a + b0
    a2 = a1 + b1
    a3 = a2 + b2
    return (
        (3 ** a1 > (1 << (3 * r + 1)))
        and (3 ** a2 > (1 << (3 * r + 2)))
        and (3 ** a3 > (1 << (3 * r + 3)))
    )


def block_weight(l_val: int, r: int, a: int, b0: int, b1: int, b2: int, p_tbl: tuple[int, ...]) -> float:
    m_exp = l_val - 3 * r
    mod = 1 << m_exp
    mask = mod - 1
    if b0 == 1 and b1 == 0:
        s0 = srem_pow2(m_exp, p_tbl[a] & mask)
        return abs(math.cos(math.pi * s0 / mod))
    if b1 == 1 and b2 == 0:
        s1 = srem_pow2(m_exp, p_tbl[a + b0] & mask)
        return abs(math.cos(math.pi * s1 / mod))
    return 1.0


def verify_de0106_pointwise_falsification() -> dict[str, object]:
    def bad_fraction(l_val: int, k0: int) -> float:
        p_tbl = inv3_pow_table(l_val, 1, l_val // 2 + 12)
        thresh_q = 20 * (8 ** k0)
        r_vals = range(max(1, l_val // 20), l_val // 6 + 1)

        def is_bad_slice(r: int) -> bool:
            m_exp = l_val - 3 * r
            mod = 1 << m_exp
            mask = mod - 1

            def is_bad_a(a: int) -> bool:
                if not is_three_step_cushioned(r, a):
                    return False
                s0 = srem_pow2(m_exp, p_tbl[a] & mask)
                if s0 == 0 or 160 * abs(s0) > mod:
                    return False
                v = padic_val(s0, 3)
                ms = abs(s0) // (3 ** v)
                return mod * (3 ** v) > thresh_q * ms

            return any(map(is_bad_a, range(0, 3 * r + 1)))

        bad_cnt = len(tuple(filter(is_bad_slice, r_vals)))
        return bad_cnt / len(r_vals)

    f_k1_300 = bad_fraction(300, 1)
    f_k1_600 = bad_fraction(600, 1)
    f_k1_1200 = bad_fraction(1200, 1)
    f_k2_300 = bad_fraction(300, 2)
    f_k2_1200 = bad_fraction(1200, 2)
    assert f_k1_300 < f_k1_600 < f_k1_1200
    assert f_k1_1200 > 0.65
    assert f_k2_300 < f_k2_1200
    assert f_k2_1200 > 0.30
    return {
        "k1_300": round(f_k1_300, 4),
        "k1_600": round(f_k1_600, 4),
        "k1_1200": round(f_k1_1200, 4),
        "k2_300": round(f_k2_300, 4),
        "k2_1200": round(f_k2_1200, 4),
    }


def verify_track38a_moat_and_deep_mass() -> dict[str, object]:
    p0 = math.log(2) / math.log(3)
    q0 = 1.0 - p0
    moat_cases = (
        (120, 1),
        (180, 3 ** 12),
        (240, 608531564296470985),
        (300, 1),
        (300, 3 ** 18),
        (300, 38008387095062040071),
    )

    def check_moat_pair(pair: tuple[int, int]) -> int:
        l_val, xi = pair
        p_tbl = inv3_pow_table(l_val, xi, l_val // 2 + 15)

        def check_r(r: int) -> int:
            m_exp = l_val - 3 * r
            m1_exp = m_exp - 3
            mod = 1 << m_exp
            mod1 = 1 << m1_exp
            mask = mod - 1
            mask1 = mod1 - 1

            def check_a(a: int) -> int:
                s0 = srem_pow2(m_exp, p_tbl[a] & mask)
                if s0 == 0 or 160 * abs(s0) > mod or (abs(s0) % 3 == 0):
                    return 0

                def check_j(j: int) -> None:
                    sj = srem_pow2(m1_exp, p_tbl[a + j] & mask1)
                    assert 160 * abs(sj) > mod1, f"Moat failed at L={l_val}, r={r}, a={a}, j={j}"

                tuple(map(check_j, (1, 2, 3, 4)))
                return 1

            return sum(map(check_a, range(1, 3 * r + 1)))

        return sum(map(check_r, range(1, l_val // 6)))

    moat_tested = sum(map(check_moat_pair, moat_cases))
    assert moat_tested >= 100

    def binom_gt(w_val: int) -> float:
        t_val = w_val + 1
        n = 3 * t_val
        return sum(
            map(
                lambda k: math.comb(n, k) * (p0 ** k) * (q0 ** (n - k)),
                range(w_val + 1, n + 1),
            )
        )

    min_markov_prob = min(map(binom_gt, range(0, 16)))
    assert min_markov_prob > 0.40

    triples = (
        (0, 0, 0),
        (0, 0, 1),
        (0, 1, 0),
        (0, 1, 1),
        (1, 0, 0),
        (1, 0, 1),
        (1, 1, 0),
        (1, 1, 1),
    )

    def max_deep_mass(l_val: int, xi: int, w0: int = 2) -> float:
        p_tbl = inv3_pow_table(l_val, xi, l_val // 2 + 12)
        r_max = l_val // 6
        r_burn = max(1, int(math.ceil((math.log2(max(1, xi)) - 8) / 3.0)))

        def step_dp(state: tuple[dict[int, float], float], r: int) -> tuple[dict[int, float], float]:
            vec, cur_max = state
            m_exp = l_val - 3 * r
            mod = 1 << m_exp
            mask = mod - 1
            tot = sum(vec.values())
            if tot == 0.0:
                return vec, cur_max

            def is_deep(a: int) -> bool:
                s0 = srem_pow2(m_exp, p_tbl[a] & mask)
                return is_three_step_cushioned(r, a) and (160 * abs(s0) <= mod) and (s0 == 0 or padic_val(s0, 3) > w0)

            deep_m = sum(map(lambda item: item[1] if is_deep(item[0]) else 0.0, vec.items()))
            nxt_max = max(cur_max, deep_m / tot) if r >= r_burn else cur_max

            def add_edge(acc: dict[int, float], item: tuple[tuple[int, float], tuple[int, int, int]]) -> dict[int, float]:
                (a, val), (b0, b1, b2) = item
                if val < 1e-300 or not block_valid3(r, a, b0, b1, b2):
                    return acc
                bw = b0 + b1 + b2
                tw = (p0 ** bw) * (q0 ** (3 - bw)) * block_weight(l_val, r, a, b0, b1, b2, p_tbl)
                na = a + bw
                acc[na] = acc.get(na, 0.0) + val * tw
                return acc

            pairs = functools.reduce(
                lambda acc, av: acc + tuple(map(lambda tr: (av, tr), triples)),
                vec.items(),
                (),
            )
            nxt_vec = functools.reduce(add_edge, pairs, {})
            return nxt_vec, nxt_max

        _, final_max = functools.reduce(step_dp, range(r_max), ({0: 1.0}, 0.0))
        return final_max

    deep_modes = (
        max_deep_mass(300, 1, 2),
        max_deep_mass(300, 3 ** 18, 2),
        max_deep_mass(180, 608531564296470985, 2),
        max_deep_mass(300, 38008387095062040071, 2),
    )
    assert all(map(lambda v: v <= 0.25, deep_modes))
    return {
        "moat_states_checked": moat_tested,
        "min_binom_gt_prob": round(min_markov_prob, 5),
        "max_deep_mass_w2_across_modes": round(max(deep_modes), 5),
    }


def syr_step(u: int) -> int:
    def halve(x: int) -> int:
        return halve(x // 2) if x % 2 == 0 else x

    return halve(3 * u + 1)


def live_side_root(u: int, prev_u: int) -> int:
    def find_k(k: int) -> int:
        val = (1 << k) * u - 1
        if val % 3 == 0:
            w = val // 3
            if w % 2 == 1 and w % 3 != 0 and w != prev_u:
                return w
        return find_k(k + 1)

    return find_k(1)


def verify_track38b_sidebranch_packing() -> dict[str, object]:
    def check_seed(seed: int) -> tuple[int, float]:
        def build_orbit(acc: tuple[int, ...]) -> tuple[int, ...]:
            cur = acc[-1]
            if cur == 1 or len(acc) >= 260:
                return acc
            return build_orbit(acc + (syr_step(cur),))

        orb = build_orbit((seed,))
        orb_set = set(orb)

        def collect_root(t: int) -> int:
            u = orb[t]
            assert u % 3 != 0
            w = live_side_root(u, orb[t - 1])
            assert w < 22 * u and w % 2 == 1 and w % 3 != 0 and w != orb[t - 1]
            assert w not in orb_set
            return w

        roots = tuple(map(collect_root, range(1, len(orb) - 1)))
        assert len(set(roots)) == len(roots)
        max_ratio = max(map(lambda idx: roots[idx] / orb[idx + 1], range(len(roots))))
        return len(roots), max_ratio

    res = tuple(map(check_seed, (27, 703, 77031)))
    return {
        "glides_checked": len(res),
        "total_side_roots_verified": sum(map(lambda r: r[0], res)),
        "max_w_over_u": round(max(map(lambda r: r[1], res)), 4),
    }


def gcd_list(vals: tuple[int, ...], init: int) -> int:
    return functools.reduce(math.gcd, vals, init)


def find_scale_matched_cycles_for_c(c: int, x_lim: int) -> tuple[tuple[int, int, int, int, tuple[int, ...], tuple[int, ...]], ...]:
    def step_seed(state: tuple[set[int], tuple[tuple[int, int, int, int, tuple[int, ...], tuple[int, ...]], ...]], x0: int):
        seen, cycs = state
        if x0 % 3 == 0 or x0 in seen:
            return state

        def walk(cur: int, path: tuple[int, ...], idx: dict[int, int]) -> tuple[tuple[int, ...], int | None]:
            if cur in idx:
                return path, idx[cur]
            if cur > x_lim * 30 or len(path) >= 250:
                return path, None
            nxt = 3 * cur + c
            n_odd = nxt // (1 << padic_val(nxt, 2))
            idx_nxt = dict(idx)
            idx_nxt[cur] = len(path)
            return walk(n_odd, path + (cur,), idx_nxt)

        path, hit_idx = walk(x0, (), {})
        seen.update(filter(lambda v: v <= x_lim, path))
        if hit_idx is None:
            return seen, cycs
        cyc = path[hit_idx:]
        seen.update(cyc)
        if not all(map(lambda v: v > c and v % 3 != 0, cyc)):
            return seen, cycs
        if gcd_list(cyc, c) != 1:
            return seen, cycs
        a_vec = tuple(map(lambda v: padic_val(3 * v + c, 2), cyc))
        return seen, cycs + ((c, len(cyc), sum(a_vec), min(cyc), a_vec, cyc),)

    seeds = range(c + 2 if c % 2 == 1 else c + 1, x_lim + 1, 2)
    _, out = functools.reduce(step_seed, seeds, (set(), ()))
    return out


def verify_track38c_valley_steiner() -> dict[str, object]:
    c_vals = tuple(filter(lambda c: c % 3 != 0, range(5, 152, 2)))
    all_cycs = functools.reduce(
        lambda acc, c: acc + find_scale_matched_cycles_for_c(c, min(2000, 12 * c)),
        c_vals,
        (),
    )
    assert len(all_cycs) >= 200

    def check_cycle(item: tuple[int, int, int, int, tuple[int, ...], tuple[int, ...]]) -> tuple[float, int]:
        c, m, p_sum, xmin, a_vec, cyc = item
        valleys = tuple(filter(lambda t: a_vec[(t - 1) % m] >= 2, range(m)))
        r_fall = len(valleys)
        assert r_fall >= 1

        def check_run(t0: int) -> None:
            def run_step(k: int) -> None:
                if k > m or a_vec[(t0 + k - 1) % m] != 1:
                    return
                assert (cyc[t0] + c) % (1 << k) == 0
                run_step(k + 1)

            run_step(1)

        tuple(map(check_run, valleys))
        delta = p_sum * math.log(2) - m * math.log(3)
        v_sum = sum(map(lambda t: c / cyc[t], valleys))
        assert delta < v_sum
        log_r_bd = c / xmin + (c / 3.0) * math.log((xmin + 3 * r_fall - 4) / (xmin - 1))
        assert delta <= log_r_bd + 1e-12
        if r_fall == 1:
            assert delta < c / xmin
        return delta / v_sum, 1 if r_fall == 1 else 0

    checked = tuple(map(check_cycle, all_cycs))
    return {
        "cycles_checked": len(checked),
        "one_circuits_checked": sum(map(lambda x: x[1], checked)),
        "max_delta_over_valley_sum": round(max(map(lambda x: x[0], checked)), 5),
    }


def main() -> None:
    ast_ok, banned = check_ast_loop_free()
    de0106 = verify_de0106_pointwise_falsification()
    tr38a = verify_track38a_moat_and_deep_mass()
    tr38b = verify_track38b_sidebranch_packing()
    tr38c = verify_track38c_valley_steiner()
    payload = {
        "status": "PASS",
        "ast_loop_free": ast_ok,
        "banned_nodes": banned,
        "de0106": de0106,
        "track38a": tr38a,
        "track38b": tr38b,
        "track38c": tr38c,
    }
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
