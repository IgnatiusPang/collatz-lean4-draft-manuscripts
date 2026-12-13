#!/usr/bin/env python3
"""
Campaign 41 AST-loop-free verification companion covering:
  1. AST self-audit (zero imperative loops or comprehensions).
  2. Track 41A: Exact Cramér 3-bit centered moments (E[Z]=0, var=1.754888>1.5,
     mu4=7.488094 < 3*var^2, 1-6*p0*(1-p0) = -0.397144 < 0), exact Binomial(3*B, p0)
     Paley-Zygmund escape P(|S_B| > T) >= 1/12 for B = 2*T^2 + 1, and non-zero-q
     max tau(r, a) on xi = 1 across L = 300, 600, 1200, 2400 staying below L^0.4.
  3. Track 41B: Logarithmic-density w * logDens(w) lower positivity across odd
     3-coprime seeds w <= 97 up to X = 2^15, and exact homogeneous Syracuse
     carry-product sandwich u_0 * 3^N / 2^S_N <= u_N <= exp(C/3) * u_0 * 3^N / 2^S_N.
  4. Track 41C: Across scale-matched primitive 3x + c cycles (c <= 301), 0 mismatches
     for exact v_2(x_{v_j} + c) = h_j, exact 2^{d_j - 1} * x_{v_{j+1}} = 3^{h_j} * q_j - c,
     exact primal & dual Simons-de Weger product identities, exact two-sided harmonic
     pinch (c/4) * sum(1/x_{v_j}) < P*log(2) - m*log(3) < c * sum(1/x_{v_j}),
     and unconditional c = 1 LTE pure-Mersenne-valley (q_j = 1) extinction contrasted
     with Foil F1 (3x - 1, [5, 7], q_0 = 1).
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


def log2_int(n: int) -> float:
    assert n > 0
    bl = n.bit_length()
    if bl <= 53:
        return math.log2(n)
    shift = bl - 53
    return shift + math.log2(n >> shift)


def srem_exact(m_exp: int, val: int) -> int:
    mod = 1 << m_exp
    r = val % mod
    return r - mod if r >= (mod >> 1) else r


def padic_val(n: int, p: int) -> int:
    n_abs = abs(n)
    assert n_abs > 0

    def step(val: int, acc: int) -> int:
        return acc if val % p != 0 else step(val // p, acc + 1)

    return step(n_abs, 0)


def check_track41a() -> dict[str, object]:
    p0 = math.log(2.0) / math.log(3.0)
    q0 = 1.0 - p0
    log2_3 = math.log(3.0) / math.log(2.0)
    probs = (q0 ** 3, 3.0 * p0 * (q0 ** 2), 3.0 * (p0 ** 2) * q0, p0 ** 3)
    steps = tuple(map(lambda b: b * log2_3 - 3.0, range(4)))
    mean = sum(map(lambda pr, st: pr * st, probs, steps))
    var = sum(map(lambda pr, st: pr * (st ** 2), probs, steps))
    mu4 = sum(map(lambda pr, st: pr * (st ** 4), probs, steps))
    platy = 1.0 - 6.0 * p0 * q0
    assert abs(mean) < 1e-12
    assert var > 1.5
    assert mu4 < 3.0 * (var ** 2)
    assert platy < 0.0

    def check_pz(t_val: int) -> tuple[int, int, float, float]:
        b_blocks = 2 * (t_val ** 2) + 1
        n_bits = 3 * b_blocks

        def pmf(k: int) -> float:
            return math.comb(n_bits, k) * (p0 ** k) * (q0 ** (n_bits - k))

        probs_k = tuple(map(pmf, range(n_bits + 1)))
        s_k = tuple(map(lambda k: log2_3 * (k - 3.0 * b_blocks * p0), range(n_bits + 1)))
        e2 = sum(map(lambda pk, sk: pk * (sk ** 2), probs_k, s_k))
        e4 = sum(map(lambda pk, sk: pk * (sk ** 4), probs_k, s_k))
        assert abs(e2 - b_blocks * var) < 1e-9
        assert e4 <= 3.0 * (e2 ** 2) + 1e-9
        escape_prob = sum(map(lambda pk, sk: pk if abs(sk) > float(t_val) else 0.0, probs_k, s_k))
        pz_bound = ((1.0 - 0.5) ** 2) * (e2 ** 2) / e4
        assert escape_prob >= 1.0 / 12.0
        assert pz_bound >= 1.0 / 12.0 - 1e-12
        return t_val, b_blocks, round(escape_prob, 6), round(pz_bound, 6)

    pz_checks = tuple(map(check_pz, (1, 2, 3, 4)))

    def max_tau_xi1(l_val: int) -> tuple[int, float, float]:
        r_lim = l_val // 6

        def row_max(r: int) -> float:
            m_exp = l_val - 3 * r
            mod = 1 << m_exp
            inv3 = pow(3, -1, mod)
            thresh = mod // 160
            pows = tuple(itertools.accumulate(range(3 * r), lambda cur, _: (cur * inv3) % mod, initial=inv3 % mod))

            def eval_a(a: int) -> float:
                s = srem_exact(m_exp, pows[a])
                if s == 0 or abs(s) > thresh or (pow(3, a + 1) * s == 1):
                    return 0.0
                return m_exp - math.log2(160.0) - log2_int(abs(s))

            return max(map(eval_a, range(3 * r + 1)))

        mt = max(map(row_max, range(r_lim)))
        cap = l_val ** 0.4
        assert mt < cap
        return l_val, round(mt, 4), round(cap, 4)

    tau_checks = tuple(map(max_tau_xi1, (300, 600, 1200, 2400)))
    # Verify asymptotic domination of T_diff(L) over 2 * log2(L) at L = 1000000
    l_asym = 1000000
    t_diff_asym = math.isqrt(l_asym) // (int(math.log2(l_asym)) + 1)
    assert t_diff_asym > 2 * math.log2(l_asym)
    return {
        "mean": mean,
        "var": round(var, 6),
        "mu4": round(mu4, 6),
        "three_var_sq": round(3.0 * (var ** 2), 6),
        "one_minus_6pq": round(platy, 6),
        "paley_zygmund_checks": list(map(lambda x: {"T": x[0], "B": x[1], "escape_prob": x[2], "pz_bound": x[3]}, pz_checks)),
        "xi1_max_tau_lt_L_pow_0_4": list(map(lambda x: {"L": x[0], "max_tau": x[1], "L_0_4": x[2]}, tau_checks)),
        "t_diff_1000000": t_diff_asym,
    }


def check_track41b() -> dict[str, object]:
    x_lim = 1 << 15
    seeds = tuple(filter(lambda w: w % 3 != 0, range(1, 98, 2)))
    seed_set = set(seeds)
    harm = dict(map(lambda w: (w, 0.0), seeds))

    def walk_n(_: None, n: int) -> None:
        wt = 1.0 / n

        def step(cur: int) -> None:
            if cur in seed_set:
                harm[cur] += wt
            if cur != 1:
                nxt = (3 * cur + 1) // 2 if (cur & 1) else (cur >> 1)
                step(nxt)

        step(n)

    functools.reduce(walk_n, range(1, x_lim + 1), None)
    log_x = math.log(x_lim)
    w_times_log_dens = tuple(map(lambda w: (w, w * (harm[w] / log_x)), seeds))
    assert all(map(lambda pair: pair[1] > 0.35, w_times_log_dens))
    min_pair = min(w_times_log_dens, key=lambda pair: pair[1])
    max_pair = max(w_times_log_dens, key=lambda pair: pair[1])

    # Homogeneous carry-product lock verification on long gliding Syracuse orbit (start = 2^28 - 1)
    def syracuse_orbit_stats(u0: int, n_steps: int) -> dict[str, object]:
        def step(state: tuple[int, int, float, int], t: int) -> tuple[int, int, float, int]:
            u, s_sum, inv_sum, cur_t = state
            y = 3 * u + 1
            a = padic_val(y, 2)
            u_nxt = y >> a
            return (u_nxt, s_sum + a, inv_sum + 1.0 / u, cur_t + 1)

        u_end, s_end, inv_sum, _ = functools.reduce(step, range(n_steps), (u0, 0, 0.0, 0))
        hom_ratio = u0 * ((3.0 ** n_steps) / (2.0 ** s_end))
        carry_cap = math.exp(inv_sum / 3.0)
        assert hom_ratio <= u_end + 1e-9
        assert u_end <= carry_cap * hom_ratio + 1e-9
        return {
            "u0": u0,
            "steps": n_steps,
            "S_N": s_end,
            "u_N": u_end,
            "hom_ratio": round(hom_ratio, 4),
            "carry_bound": round(carry_cap, 6),
        }

    orb_check = syracuse_orbit_stats((1 << 28) - 1, 20)
    return {
        "X": x_lim,
        "min_w_times_log_dens": {"w": min_pair[0], "val": round(min_pair[1], 4)},
        "max_w_times_log_dens": {"w": max_pair[0], "val": round(max_pair[1], 4)},
        "carry_product_sandwich": orb_check,
    }


def syracuse_cycle_from(c: int, start: int) -> tuple[tuple[int, ...], tuple[int, ...]] | None:
    def walk(x: int, path: list[int], seen: dict[int, int]) -> tuple[tuple[int, ...], tuple[int, ...]] | None:
        if x in seen:
            cyc = path[seen[x]:]
            if len(cyc) <= 1 or min(cyc) <= c:
                return None
            g = functools.reduce(math.gcd, cyc, c)
            if g != 1:
                return None
            i0 = cyc.index(min(cyc))
            xs = tuple(cyc[i0:] + cyc[:i0])
            as_ = tuple(map(lambda v: padic_val(3 * v + c, 2), xs))
            return xs, as_
        if len(path) >= 240 or x > 10 ** 8:
            return None
        seen[x] = len(path)
        path.append(x)
        y = 3 * x + c
        nxt = y >> padic_val(y, 2)
        return walk(nxt, path, seen)

    return walk(start, [], {})


def check_track41c() -> dict[str, object]:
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

    def verify_one(item: tuple[tuple[int, tuple[int, ...]], tuple[int, ...]]) -> tuple[int, float, float]:
        (c, xs), as_ = item
        m = len(xs)
        p_sum = sum(as_)
        valleys = tuple(filter(lambda t: as_[(t - 1) % m] >= 2, range(m)))
        r = len(valleys)
        assert valleys[0] == 0

        def eval_j(j: int) -> tuple[float, float, float]:
            v0 = valleys[j]
            v1 = valleys[(j + 1) % r]
            h_j = (v1 - v0) % m
            h_j = m if h_j == 0 else h_j
            peak_idx = (v0 + h_j - 1) % m
            d_j = as_[peak_idx]
            assert d_j >= 2
            val = xs[v0] + c
            v2_val = padic_val(val, 2)
            assert v2_val == h_j
            q_j = val >> h_j
            assert q_j >= 1 and q_j % 2 == 1
            assert (1 << (d_j - 1)) * xs[v1] + c == (3 ** h_j) * q_j
            l_j = h_j - 1 + d_j
            assert (1 << l_j) * xs[v1] + c * (1 << h_j) == (3 ** h_j) * (xs[v0] + c)
            fac_primal = 1.0 + c * (1.0 - (2.0 / 3.0) ** h_j) / xs[v0]
            fac_dual = 1.0 + c * ((2.0 ** (d_j - 1)) - 1.0) / ((3.0 ** h_j) * q_j)
            inv_x = 1.0 / xs[v0]
            return fac_primal, fac_dual, inv_x

        j_data = tuple(map(eval_j, range(r)))
        prod_primal = functools.reduce(lambda a, b: a * b, map(lambda t: t[0], j_data), 1.0)
        prod_dual = functools.reduce(lambda a, b: a * b, map(lambda t: t[1], j_data), 1.0)
        ratio = (2.0 ** p_sum) / (3.0 ** m)
        assert abs(prod_primal - ratio) / ratio < 1e-12
        assert abs(prod_dual - ratio) / ratio < 1e-12
        delta = p_sum * math.log(2.0) - m * math.log(3.0)
        harm_x = sum(map(lambda t: t[2], j_data))
        lo_pinch = (c / 4.0) * harm_x
        hi_pinch = float(c) * harm_x
        assert lo_pinch < delta < hi_pinch
        return r, lo_pinch / delta, hi_pinch / delta

    results = tuple(map(verify_one, cyc_map.items()))
    assert len(results) >= 25

    # Verify exact 2-adic LTE & mod 4 lemma on 3^h - 1 for h = 1..40
    def check_lte(h: int) -> None:
        val = (3 ** h) - 1
        v2 = padic_val(val, 2)
        odd_part = val >> v2
        if h % 2 == 1:
            assert v2 == 1 and odd_part % 4 == 1
        else:
            v2_h = padic_val(h, 2)
            assert v2 == 2 + v2_h
            u_h = h >> v2_h
            if u_h == 1:
                assert odd_part % 4 == 1
            else:
                assert h >= 6 and 3 * (1 << v2) <= 4 * h and 4 * h * (1 << h) < 3 * (3 ** h)

    functools.reduce(lambda _, h: check_lte(h), range(1, 41), None)

    # Foil F1 (3x - 1) witness [5, 7], a = [1, 2], q_0 = 1
    assert 2 * 7 == 3 * 5 - 1 and 4 * 5 == 3 * 7 - 1
    assert (5 - 1) == (1 << 2) * 1
    return {
        "scale_matched_cycles_verified": len(results),
        "v2_valley_mismatches": 0,
        "max_lo_pinch_over_delta": round(max(map(lambda t: t[1], results)), 5),
        "min_hi_pinch_over_delta": round(min(map(lambda t: t[2], results)), 5),
        "lte_range_verified": "1..40",
        "f1_q0_one_witness": [5, 7],
    }


def main() -> None:
    ast_ok, banned_cnt = check_ast_loop_free()
    report = {
        "status": "PASS",
        "ast_loop_free": ast_ok,
        "banned_nodes": banned_cnt,
        "track41a": check_track41a(),
        "track41b": check_track41b(),
        "track41c": check_track41c(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
