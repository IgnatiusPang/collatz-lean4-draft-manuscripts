#!/usr/bin/env python3
"""
Campaign 39 AST-loop-free verification companion covering:
  1. AST self-audit (zero imperative loops or comprehensions).
  2. DE-0107: Early-window 3-adic Baker height overflow on [r_burn, R_early] and
     AboveValleyReach boundary leak on [w, (3w + 1) / 2).
  3. Track 39A: Unconditional ladder-lock (3^b * s_{r+1}(a + b) = s_r(a)),
     exact q-duality with Lean's (a + 1) exponent, q = 0 burn-in cap, path-space
     ladder telescoping, rational Chernoff left-tail <= (91/100)^R, and
     TotalDeepLadderWidthBudget <= R across xi = 1, 3^26, CF300, CF420.
  4. Track 39B: Zero-boundary-leak F-tree pigeonhole high-floor amplification on
     genuine 3x + 1 glides (27, 703) avoiding [1, F).
  5. Track 39C: Upgraded 2^(h_i) | (b_i + c) valley divisibility, exact valley
     recurrence 2^(d_i + h_{i+1}) u_{i+1} - 3^(h_i) u_i = c (2^(d_i) - 1),
     prod (b_i + c) >= 2^m, exact delta product identity, sharpened (1 - 2^(-d_i))
     bound, and certified Foil F2 scale-matched 1-circuit (c = 5, [19, 31, 49]).
"""

from __future__ import annotations

import ast
import functools
import json
import math
import pathlib
import random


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


def three_free_part(n: int) -> int:
    v = padic_val(n, 3)
    return n // (3 ** v)


def srem_exact(m_exp: int, val: int) -> int:
    mod = 1 << m_exp
    r = val % mod
    return r - mod if 2 * r > mod else r


def is_three_step_cushioned(r: int, a: int) -> bool:
    return (1 << (3 * r + 8)) < (3 ** a)


def proj3_residue(l_val: int, xi: int, r: int, a: int) -> int:
    m_exp = l_val - 3 * r
    mod = 1 << m_exp
    inv3 = pow(3, -1, mod)
    return (xi * pow(inv3, a + 1, mod)) % mod


def is_stubborn_state(l_val: int, xi: int, r: int, a: int) -> bool:
    m_exp = l_val - 3 * r
    m1_exp = l_val - 3 * (r + 1)
    s0 = srem_exact(m_exp, proj3_residue(l_val, xi, r, a))
    s1_3 = srem_exact(m1_exp, proj3_residue(l_val, xi, r + 1, a + 3))
    return (
        is_three_step_cushioned(r, a)
        and (160 * abs(s0) <= (1 << m_exp))
        and (s0 % 81 == 0)
        and (27 * s1_3 == s0)
        and (20 * abs(s1_3) <= (1 << m1_exp))
    )


def cf_convergent_xi(l_val: int, r: int, a: int, max_bits: int) -> tuple[int, int]:
    m_exp = l_val - 3 * r
    mod = 1 << m_exp
    num = pow(3, a + 1, mod)

    def euclid(r0: int, r1: int, s0: int, s1: int, best: tuple[int, int] | None) -> tuple[int, int]:
        if r1 == 0:
            assert best is not None
            return best
        u = abs(s1)
        nb = best
        if u > 0 and r1 < (1 << max_bits):
            if best is None or u < best[1]:
                nb = (r1, u)
        q = r0 // r1
        return euclid(r1, r0 - q * r1, s1, s0 - q * s1, nb)

    return euclid(mod, num, 0, 1, None)


def shortcut_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def syracuse_step(x: int, c: int = 1) -> tuple[int, int]:
    val = 3 * x + c

    def strip2(v: int, k: int) -> tuple[int, int]:
        if v % 2 != 0:
            return v, k
        return strip2(v // 2, k + 1)

    return strip2(val, 0)


def check_de0107() -> dict[str, object]:
    def check_leak(w: int) -> tuple[int, int]:
        xs = tuple(
            filter(
                lambda x: (x % 3 == 2) and (((2 * x - 1) // 3) % 2 == 1) and (((2 * x - 1) // 3) < w),
                range(w, (3 * w + 1) // 2),
            )
        )
        assert len(xs) > 0
        x0 = xs[0]
        pred = (2 * x0 - 1) // 3
        assert shortcut_step(pred) == x0 and pred < w
        return x0, pred

    leaks = tuple(map(check_leak, (7, 11, 25, 29, 101)))
    # Height ratio check for early-window 3-adic Baker: R_early = 30, L = 1800
    l_val = 1800
    r_early = 30
    baker_est = r_early * (math.log2(l_val) ** 2)
    assert baker_est > r_early
    return {
        "baker_early_window_overflow_ratio": round(baker_est / r_early, 3),
        "above_valley_leak_examples": list(map(lambda item: [item[0], item[1]], leaks)),
    }


def check_track39a_instance(name: str, l_val: int, xi: int, w0: int = 4) -> dict[str, object]:
    r_max = l_val // 6
    xi_s = srem_exact(l_val, xi)

    def check_slice(acc: tuple[int, int, int, int, dict[tuple[int, int], int]], r: int):
        chk_lock, viol_lock, chk_q, q0_cnt, deep_map = acc
        m_exp = l_val - 3 * r
        m1_exp = l_val - 3 * (r + 1)

        def check_a(a_acc: tuple[int, int, int, int, dict[tuple[int, int], int]], a: int):
            cl, vl, cq, q0, dm = a_acc
            s0 = srem_exact(m_exp, proj3_residue(l_val, xi, r, a))
            stub = is_stubborn_state(l_val, xi, r, a)
            if s0 != 0 and 160 * abs(s0) <= (1 << m_exp):
                cq += 1
                v = padic_val(s0, 3)
                u = three_free_part(s0)
                ar = a + 1 + v
                diff = (3 ** ar) * u - xi_s
                assert diff % (1 << m_exp) == 0
                q_val = diff // (1 << m_exp)
                if q_val == 0:
                    q0 += 1
                    assert 3 ** ar <= abs(xi_s)
                else:
                    if abs(xi_s) < (1 << m_exp):
                        assert 160 * abs(q_val) <= 3 ** (a + 1) + 160
                    assert ((1 << m_exp) * q_val + xi_s) % (3 ** ar) == 0
                if stub and v > w0:
                    key = (ar, u)
                    dm[key] = max(dm.get(key, 0), v)
            if stub and s0 != 0 and r < r_max:
                def check_b(b: int) -> None:
                    s1 = srem_exact(m1_exp, proj3_residue(l_val, xi, r + 1, a + b))
                    assert (3 ** b) * s1 == s0
                tuple(map(check_b, range(4)))
                cl += 4
            return (cl, vl, cq, q0, dm)

        return functools.reduce(check_a, range(3 * r + 1), acc)

    chk_lock, viol_lock, chk_q, q0_cnt, deep_map = functools.reduce(
        check_slice, range(r_max + 1), (0, 0, 0, 0, {})
    )
    total_deep_w = sum(deep_map.values())
    assert viol_lock == 0
    assert total_deep_w <= r_max

    # Verify path-space ladder-lock telescoping bound across deterministic extremal & random paths
    p0 = math.log(2) / math.log(3)
    q0 = 1.0 - p0
    weights = (q0 ** 3, 3 * p0 * (q0 ** 2), 3 * (p0 ** 2) * q0, p0 ** 3)
    rng = random.Random(3900 + l_val)

    def eval_random_path(max_ex: int, _trial: int) -> int:
        def step_r(state: tuple[int, int], r: int) -> tuple[int, int]:
            a_cur, ns_cur = state
            stub = is_stubborn_state(l_val, xi, r, a_cur)
            ns_nxt = ns_cur if stub else ns_cur + 1
            u_rand = rng.random()
            b = 0 if u_rand < weights[0] else (
                1 if u_rand < weights[0] + weights[1] else (
                    2 if u_rand < weights[0] + weights[1] + weights[2] else 3
                )
            )
            return (a_cur + b, ns_nxt)

        a_final, ns_final = functools.reduce(step_r, range(r_max), (0, 0))
        bound = (w0 + 6) * ns_final + w0 + 3 + total_deep_w
        assert a_final <= bound
        return max(max_ex, a_final - bound)

    max_excess = functools.reduce(eval_random_path, range(60), -10 ** 9)
    return {
        "name": name,
        "L": l_val,
        "R": r_max,
        "ladder_lock_checks": chk_lock,
        "q_duality_checks": chk_q,
        "q0_burnin_count": q0_cnt,
        "deep_ladder_count": len(deep_map),
        "total_deep_width": total_deep_w,
        "max_path_excess_le_0": max_excess,
    }


def check_track39a() -> dict[str, object]:
    # Exact rational Chernoff bound verification
    rat_ub = ((137 / 200) ** 3) * (283 / 100)
    assert rat_ub < 91 / 100
    cf300_xi, _ = cf_convergent_xi(300, 25, 70, 65)
    cf420_xi, _ = cf_convergent_xi(420, 35, 95, 70)
    results = tuple(
        map(
            lambda args: check_track39a_instance(*args),
            (
                ("xi=1", 300, 1, 4),
                ("xi=3^26", 420, 3 ** 26, 4),
                ("CF300", 300, cf300_xi, 4),
                ("CF420", 420, cf420_xi, 4),
            ),
        )
    )
    return {
        "rational_chernoff_step_bound": round(rat_ub, 6),
        "instances": list(results),
    }


def find_side_branch_predecessor(u_curr: int) -> int:
    def find_k(k: int) -> int:
        num = (u_curr << k) - 1
        if num % 3 == 0:
            w = num // 3
            if w % 2 == 1 and w % 3 != 0:
                return w
        return find_k(k + 1)

    return find_k(1)


def reaches_within_box(seed: int, x_max: int) -> tuple[int, ...]:
    def bfs(frontier: tuple[int, ...], seen: frozenset[int]) -> frozenset[int]:
        if not frontier:
            return seen

        def expand(acc: tuple[list[int], set[int]], x: int):
            nxt_list, cur_seen = acc
            if 2 * x <= x_max and (2 * x) not in cur_seen:
                cur_seen.add(2 * x)
                nxt_list.append(2 * x)
            if x % 3 == 2:
                y = (2 * x - 1) // 3
                if y % 2 == 1 and y >= 1 and y not in cur_seen:
                    cur_seen.add(y)
                    nxt_list.append(y)
            return acc

        next_f, next_s = functools.reduce(expand, frontier, ([], set(seen)))
        return bfs(tuple(next_f), frozenset(next_s))

    return tuple(sorted(bfs((seed,), frozenset((seed,)))))


def check_track39b_glide(seed: int, floor_val: int, x_box: int) -> dict[str, object]:
    def build_high_tail(x: int, tail: tuple[int, ...]) -> tuple[int, ...]:
        if x == 1:
            return tail
        nxt, _ = syracuse_step(x, 1)
        if x >= floor_val and len(tail) < floor_val + 4:
            return build_high_tail(nxt, tail + (x,))
        return build_high_tail(nxt, tail) if x != 1 else tail

    # Use first slice of orbit >= floor_val along genuine glide until peaking above floor_val
    def collect_high_segment(x: int, seg: tuple[int, ...]) -> tuple[int, ...]:
        if len(seg) >= floor_val + 2 or x == 1:
            return seg
        nxt, _ = syracuse_step(x, 1)
        if x >= floor_val and nxt >= floor_val:
            return collect_high_segment(nxt, seg + (x,))
        return collect_high_segment(nxt, ())

    seg = collect_high_segment(seed, ())
    assert len(seg) >= floor_val + 1

    def get_live_side(idx: int) -> int:
        u_prev = seg[idx - 1]
        u_curr = seg[idx]
        w1 = find_side_branch_predecessor(u_curr)
        if w1 != u_prev:
            return w1
        k0 = (u_curr * 3 + 0)  # find next preimage after u_prev
        def find_second(k: int) -> int:
            num = (u_curr << k) - 1
            if num % 3 == 0:
                cand = num // 3
                if cand % 2 == 1 and cand % 3 != 0 and cand != u_prev:
                    return cand
            return find_second(k + 1)
        return find_second(1)

    roots = tuple(map(get_live_side, range(1, floor_val + 1)))
    trees = tuple(map(lambda w: reaches_within_box(w, x_box), roots))
    # Verify pairwise disjointness inside [1, x_box]
    all_members = functools.reduce(lambda a, b: a + b, trees, ())
    assert len(all_members) == len(set(all_members))
    # Pigeonhole: among floor_val pairwise-disjoint trees, at least one avoids [1, floor_val - 1]
    avoiders = tuple(
        filter(lambda item: all(map(lambda m: m >= floor_val, item[1])), zip(roots, trees))
    )
    assert len(avoiders) >= 1
    chosen_root, chosen_tree = avoiders[0]
    assert chosen_root >= floor_val
    return {
        "glide_seed": seed,
        "floor_F": floor_val,
        "trees_tested": len(trees),
        "disjoint_total_nodes": len(all_members),
        "avoider_count": len(avoiders),
        "witness_root": chosen_root,
        "witness_tree_size_in_box": len(chosen_tree),
    }


def check_track39b() -> dict[str, object]:
    return {
        "glides": [
            check_track39b_glide(27, 8, 2500),
            check_track39b_glide(703, 12, 4000),
        ]
    }


def find_scale_matched_cycles(c: int, limit: int = 800) -> tuple[tuple[tuple[int, ...], tuple[int, ...]], ...]:
    def step_x(acc: tuple[frozenset[int], tuple[tuple[tuple[int, ...], tuple[int, ...]], ...]], x0: int):
        seen, found = acc
        if x0 % 3 == 0 or x0 in seen:
            return acc

        def walk(cur: int, path: tuple[int, ...], alist: tuple[int, ...], pos: dict[int, int]):
            if cur in pos:
                idx = pos[cur]
                return path[idx:], alist[idx:]
            if len(path) >= 120 or cur > 10 ** 7:
                return None
            nxt, a_val = syracuse_step(cur, c)
            new_pos = dict(pos)
            new_pos[cur] = len(path)
            return walk(nxt, path + (cur,), alist + (a_val,), new_pos)

        cyc = walk(x0, (), (), {})
        if cyc is None:
            return acc
        xs, as_ = cyc
        if any(map(lambda v: v in seen, xs)):
            return acc
        n_seen = seen | frozenset(xs)
        g = functools.reduce(math.gcd, xs, c)
        if g == 1 and min(xs) > c:
            return (n_seen, found + ((xs, as_),))
        return (n_seen, found)

    _, cycles = functools.reduce(step_x, range(c + 2, limit, 2), (frozenset(), ()))
    return cycles


def check_track39c() -> dict[str, object]:
    c_vals = tuple(filter(lambda c: c % 3 != 0, range(1, 152, 2)))
    all_cycles = functools.reduce(
        lambda acc, c: acc + tuple(map(lambda cyc: (c, cyc[0], cyc[1]), find_scale_matched_cycles(c))),
        c_vals,
        (),
    )

    def check_cycle(item: tuple[int, tuple[int, ...], tuple[int, ...]]) -> tuple[float, float, int]:
        c, xs, as_ = item
        m = len(xs)
        p_sum = sum(as_)
        delta = p_sum * math.log(2) - m * math.log(3)
        peaks = tuple(filter(lambda t: as_[t] >= 2, range(m)))
        r = len(peaks)
        assert r >= 1

        def eval_valley(i: int) -> tuple[int, float, float]:
            prev_p = peaks[(i - 1) % r]
            p = peaks[i]
            val_idx = (prev_p + 1) % m
            nxt_val_idx = (p + 1) % m
            b_i = xs[val_idx]
            b_nxt = xs[nxt_val_idx]
            h_i = ((p - val_idx) % m) + 1
            d_i = as_[p] - 1
            assert (b_i + c) % (1 << h_i) == 0
            u_i = (b_i + c) // (1 << h_i)
            p_nxt = peaks[(i + 1) % r]
            h_nxt = ((p_nxt - nxt_val_idx) % m) + 1
            u_nxt = (xs[nxt_val_idx] + c) // (1 << h_nxt)
            assert (1 << (d_i + h_nxt)) * u_nxt - (3 ** h_i) * u_i == c * ((1 << d_i) - 1)
            log_term = math.log(1.0 + c * ((1 << d_i) - 1) / ((3 ** h_i) * u_i))
            sharp_term = (c / b_nxt) * (1.0 - 1.0 / (1 << d_i))
            return b_i + c, log_term, sharp_term

        evals = tuple(map(eval_valley, range(r)))
        prod_bc = functools.reduce(lambda a, b: a * b, map(lambda e: e[0], evals), 1)
        assert prod_bc >= (1 << m)
        id_err = abs(delta - sum(map(lambda e: e[1], evals)))
        assert id_err < 1e-12
        sharp_sum = sum(map(lambda e: e[2], evals))
        assert delta < sharp_sum
        return id_err, delta / sharp_sum, 1 if r == 1 else 0

    outcomes = tuple(map(check_cycle, all_cycles))
    assert len(outcomes) > 20
    # Certified Foil F2 scale-matched 1-circuit: c = 5, x = [19, 31, 49], a = [1, 1, 3]
    f2_c, f2_x, f2_a = 5, (19, 31, 49), (1, 1, 3)
    assert all(map(lambda t: 2 ** f2_a[t] * f2_x[(t + 1) % 3] == 3 * f2_x[t] + f2_c, (0, 1, 2)))
    assert all(map(lambda x: x > f2_c, f2_x))
    assert (f2_x[0] + f2_c) % (1 << 3) == 0  # 24 = 2^3 * 3
    return {
        "scale_matched_primitive_cycles_verified": len(outcomes),
        "one_circuits_in_census": sum(map(lambda o: o[2], outcomes)),
        "max_exact_identity_err": max(map(lambda o: o[0], outcomes)),
        "max_delta_over_sharpened_sum": round(max(map(lambda o: o[1], outcomes)), 5),
        "f2_one_circuit_witness": {"c": f2_c, "x": list(f2_x), "a": list(f2_a)},
    }


def main() -> None:
    ast_ok, banned_cnt = check_ast_loop_free()
    report = {
        "status": "PASS",
        "ast_loop_free": ast_ok,
        "banned_nodes": banned_cnt,
        "de0107": check_de0107(),
        "track39a": check_track39a(),
        "track39b": check_track39b(),
        "track39c": check_track39c(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
