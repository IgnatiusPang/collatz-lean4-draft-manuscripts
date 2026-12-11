#!/usr/bin/env python3
"""
Loop-free verification suite for Campaign 31
(`verify_campaign31_multistep_cone_quotient_injection_and_3adic_tower.py`):
- AST strictly loop-free (0 For, While, ListComp, SetComp, DictComp, GeneratorExp nodes).
- Verifies:
  1. Track 31A: Adversarial m_C = 1 lift scan (k < 512, v < 90 -> max v2 = 15 at k=23, v=26),
     bulk (r0 < 16) d = 3, 4 cushioned cone ratios at L = 90 across Fourier modes, and
     universal d = 3 cushioned contraction < 399 / 400 on ZMod(2^12) outside 27 | srem.
  2. DE-0095: O(2^K) integer-box collision collapse from L_big = 1.50 K (44/114 at K=12;
     168/367 at K=14) down to 4/215 at L_big = 2.00 K and 0/130 at L_big = 2.50 K.
  3. Track 31B: 100% [2^K, 2^(K+1)) Archimedean box closure across K = 12 (226) and K = 15 (1295),
     exact Carry-Quotient Swap Injection Identity across all 458/458 adjacent swap pairs at
     K = 12 (q_i != 0), 100% x_K injectivity across 2^m pair fibres and 3^m triple fibres,
     and moderate-overhang bilinear continuation divisibility for L_big in (K, floor(7K/5)].
  4. Track 31C: Exact 2-class (3^(-k) density) all-ones backward run characterisation modulo
     2 * 3^(k+1) for k = 1..8 and exact forward 3-adic tree pruning through k = 13
     (3,188,646 coprime-to-6 classes modulo 2 * 3^14 = 9,565,938).
"""
import ast
import cmath
import functools
import itertools
import json
import math
import pathlib
import sys

sys.setrecursionlimit(50000)


def assert_ast_loop_free(path: pathlib.Path) -> dict:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    banned = (ast.For, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    nodes = tuple(ast.walk(tree))
    hits = tuple(filter(lambda n: isinstance(n, banned), nodes))
    assert len(hits) == 0, f"AST loop violation: {hits}"
    return {"ast_loop_free": True, "banned_nodes": 0}


def v2(n: int) -> int:
    return 0 if n == 0 or (n & 1) == 1 else 1 + v2(n >> 1)


def srem(M: int, u: int) -> int:
    mod = 1 << M
    r = u % mod
    return r if 2 * r <= mod else r - mod


@functools.lru_cache(maxsize=None)
def inv3(M: int) -> int:
    return pow(3, -1, 1 << M) if M > 0 else 0


def dict_set(d: dict, k, v):
    d[k] = v
    return d


def dict_inc(d: dict, k, v=1):
    d[k] = d.get(k, 0) + v
    return d


def word_c(K: int, w: tuple) -> int:
    return functools.reduce(
        lambda acc, tv: (3 * acc + (1 << tv[0])) if tv[1] else acc,
        enumerate(w),
        0,
    )


def ballot_words(L: int) -> tuple:
    def step(t: int, cur: tuple) -> tuple:
        if t == L:
            return cur
        thr = 1 << (t + 1)
        nxt = functools.reduce(
            lambda acc, item: (
                acc
                + (((item[0] + (0,), item[1]),) if (3 ** item[1]) > thr else ())
                + (((item[0] + (1,), item[1] + 1),) if (3 ** (item[1] + 1)) > thr else ())
            ),
            cur,
            (),
        )
        return step(t + 1, nxt)

    return tuple(map(lambda item: item[0], step(0, (((), 0),))))


def sf1_from_u(M: int, u: int) -> float:
    mod = 1 << M
    z1 = cmath.exp(-2j * math.pi * (u % mod) / mod)
    z3 = cmath.exp(-2j * math.pi * ((3 * u) % mod) / mod)
    return abs((1.0 + z1 + z3) / 3.0)


def sf2_from_u(M: int, u: int) -> float:
    mod = 1 << M
    u2 = (u * inv3(M)) % mod
    z2 = cmath.exp(-2j * math.pi * ((2 * u2) % mod) / mod)
    z5 = cmath.exp(-2j * math.pi * ((5 * u2) % mod) / mod)
    return abs((1.0 + z2 + z5) / 3.0)


def sf1(L: int, xi: int, r: int, a: int) -> float:
    mod = 1 << L
    d1 = ((1 << (3 * r)) * pow(inv3(L), a + 1, mod)) % mod
    z1 = cmath.exp(-2j * math.pi * ((xi * d1) % mod) / mod)
    z3 = cmath.exp(-2j * math.pi * ((3 * xi * d1) % mod) / mod)
    return abs((1.0 + z1 + z3) / 3.0)


def sf2(L: int, xi: int, r: int, a: int) -> float:
    mod = 1 << L
    d2 = ((1 << (3 * r)) * pow(inv3(L), a + 2, mod)) % mod
    z2 = cmath.exp(-2j * math.pi * ((2 * xi * d2) % mod) / mod)
    z5 = cmath.exp(-2j * math.pi * ((5 * xi * d2) % mod) / mod)
    return abs((1.0 + z2 + z5) / 3.0)


def multistep_cushioned_ratio(L: int, xi: int, r0: int, a0: int, d: int) -> float:
    def advance(vec: dict, j: int) -> dict:
        r = r0 + j
        def add_row(acc: dict, av: tuple) -> dict:
            a, val = av
            ws = (
                (0, 1.0 / 8.0),
                (1, 3.0 * sf1(L, xi, r, a) / 8.0),
                (2, 3.0 * sf2(L, xi, r, a) / 8.0),
                (3, 1.0 / 8.0),
            )
            return functools.reduce(
                lambda inner, daw: dict_inc(inner, a + daw[0], val * daw[1]),
                ws,
                acc,
            )
        return functools.reduce(add_row, vec.items(), {})

    final_vec = functools.reduce(advance, range(d), {a0: 1.0})
    return sum(final_vec.values())


def verify_track31a() -> dict:
    # 1. Worst-case primitive (3 \nmid k) m_C = 1 adversarial lift scan (k < 512, v < 90)
    best_kv = max(
        map(
            lambda kv: (v2((3 ** kv[1]) + kv[0]), -kv[0], -kv[1]),
            filter(lambda kv: kv[0] % 3 != 0, itertools.product(range(1, 512), range(90))),
        )
    )
    assert best_kv == (15, -23, -26), f"Unexpected worst-case m_C=1 lift: {best_kv}"
    assert v2((3 ** 26) + 23) == 15

    # 2. Bulk d = 3, 4 cushioned cone ratios at L = 90 (r0 < 16)
    L = 90
    xi_items = (
        ("1", 1),
        ("5", 5),
        ("85", 85),
        ("23", 23),
        ("-23", (1 << L) - 23),
        ("3^6", 3 ** 6),
        ("3^12", 3 ** 12),
        ("3^20", 3 ** 20),
    )

    def max_for_xi(item: tuple) -> tuple:
        name, xi = item
        pts3 = tuple(
            filter(
                lambda ra: (3 ** ra[1]) > (1 << (3 * (ra[0] + 3) + 2)),
                itertools.chain.from_iterable(
                    map(lambda r0: map(lambda a0: (r0, a0), range(3 * r0 + 1)), range(16))
                ),
            )
        )
        pts4 = tuple(
            filter(
                lambda ra: (3 ** ra[1]) > (1 << (3 * (ra[0] + 4) + 2)),
                pts3,
            )
        )
        mx3 = max(map(lambda ra: multistep_cushioned_ratio(L, xi, ra[0], ra[1], 3), pts3))
        mx4 = max(map(lambda ra: multistep_cushioned_ratio(L, xi, ra[0], ra[1], 4), pts4))
        assert mx4 < 0.311, f"d=4 ratio exceeded 0.311 at xi={name}: {mx4}"
        return (name, {"d3": round(mx3, 6), "d4": round(mx4, 6)})

    bulk_results = dict(map(max_for_xi, xi_items))
    assert abs(bulk_results["23"]["d3"] - 0.432296) < 1e-6
    assert abs(bulk_results["-23"]["d3"] - 0.432296) < 1e-6

    # 3. Universal d = 3 cushioned contraction <= 399 / 400 on ZMod(2^12) outside 27 | srem(12, u0)
    M0 = 12
    i3_0 = inv3(M0)
    i3_1 = inv3(M0 - 3)

    def d3_u0(u0: int) -> float:
        def row_u(M: int, u: int) -> tuple:
            return (
                (0, 1.0 / 8.0),
                (1, 3.0 * sf1_from_u(M, u) / 8.0),
                (2, 3.0 * sf2_from_u(M, u) / 8.0),
                (3, 1.0 / 8.0),
            )

        r0 = row_u(M0, u0)
        return sum(
            map(
                lambda s0: s0[1]
                * sum(
                    map(
                        lambda s1: s1[1]
                        * sum(
                            map(
                                lambda s2: s2[1],
                                row_u(
                                    M0 - 6,
                                    (((u0 * pow(i3_0, s0[0], 1 << M0)) % (1 << (M0 - 3)))
                                     * pow(i3_1, s1[0], 1 << (M0 - 3)))
                                    % (1 << (M0 - 6)),
                                ),
                            )
                        ),
                        row_u(M0 - 3, (u0 * pow(i3_0, s0[0], 1 << M0)) % (1 << (M0 - 3))),
                    )
                ),
                r0,
            )
        )

    u_outside27 = tuple(filter(lambda u0: srem(M0, u0) % 27 != 0, range(1 << M0)))
    max_outside27 = max(map(d3_u0, u_outside27))
    assert max_outside27 <= 399.0 / 400.0, f"d=3 universal contraction failed: {max_outside27}"

    return {
        "worst_case_mc1_lift": {"v2": best_kv[0], "k": -best_kv[1], "v": -best_kv[2]},
        "bulk_ratios_L90": bulk_results,
        "universal_d3_M12_outside_27_max": round(max_outside27, 6),
        "threshold_399_div_400": 399.0 / 400.0,
    }


def trace_box_word(Lbig: int, n: int) -> tuple:
    def step(acc: tuple, t: int) -> tuple:
        x, a, w, ok = acc
        if not ok:
            return acc
        b = x & 1
        na = a + b
        if (3 ** na) <= (1 << (t + 1)):
            return (x, na, w, False)
        nx = ((3 * x + 1) >> 1) if b == 1 else (x >> 1)
        return (nx, na, w + (b,), True)

    _, _, word, ok = functools.reduce(step, range(Lbig), (n, 0, (), True))
    return word if ok else None


def canon3_word(L: int, w: tuple) -> tuple:
    r_count = L // 3

    def step(acc: tuple, r: int) -> tuple:
        out, a = acc
        b0, b1, b2 = w[3 * r], w[3 * r + 1], w[3 * r + 2]
        s = b0 + b1 + b2
        act = (s == 1 and (3 ** a) > (1 << (3 * r + 2))) or (s == 2 and (3 ** a) > (1 << (3 * r + 1)))
        blk = ((1, 0, 0) if s == 1 else (1, 1, 0)) if (act and s in (1, 2)) else (b0, b1, b2)
        return (out + blk, a + s)

    pref, _ = functools.reduce(step, range(r_count), ((), 0))
    return pref + w[3 * r_count :]


def verify_de0095() -> dict:
    def measure_box(K: int, Lbig: int) -> tuple:
        words = tuple(filter(lambda x: x is not None, map(lambda n: trace_box_word(Lbig, n), range(1 << K, 1 << (K + 1)))))
        counts = functools.reduce(
            lambda d, cw: dict_inc(d, cw, 1),
            map(lambda w: canon3_word(Lbig, w), words),
            {},
        )
        in_ge2 = sum(filter(lambda c: c >= 2, counts.values()))
        mx_b = max(counts.values()) if counts else 0
        return (len(words), in_ge2, mx_b)

    r_12_18 = measure_box(12, 18)
    r_14_21 = measure_box(14, 21)
    r_14_28 = measure_box(14, 28)
    r_14_35 = measure_box(14, 35)
    assert r_12_18 == (114, 44, 5), f"Unexpected DE-0095 (12,18): {r_12_18}"
    assert r_14_21 == (367, 168, 11), f"Unexpected DE-0095 (14,21): {r_14_21}"
    assert r_14_28 == (215, 4, 2), f"Unexpected DE-0095 (14,28): {r_14_28}"
    assert r_14_35 == (130, 0, 1), f"Unexpected DE-0095 (14,35): {r_14_35}"
    return {
        "K12_L18": {"total": r_12_18[0], "in_ge2": r_12_18[1], "max_bucket": r_12_18[2]},
        "K14_L21": {"total": r_14_21[0], "in_ge2": r_14_21[1], "max_bucket": r_14_21[2]},
        "K14_L28": {"total": r_14_28[0], "in_ge2": r_14_28[1], "max_bucket": r_14_28[2]},
        "K14_L35": {"total": r_14_35[0], "in_ge2": r_14_35[1], "max_bucket": r_14_35[2]},
    }


def word_lift_val(K: int, w: tuple) -> int:
    mod = 1 << K
    A = sum(w)
    return (-pow(inv3(K), A, mod) * word_c(K, w)) % mod


def shortcut_exec(steps: int, n: int) -> tuple:
    def step(acc: tuple, _: int) -> tuple:
        x, par = acc
        b = x & 1
        nx = ((3 * x + 1) >> 1) if b == 1 else (x >> 1)
        return (nx, par + (b,))

    return functools.reduce(step, range(steps), (n, ()))


def verify_track31b() -> dict:
    # 1. Zero-escape [2^K, 2^(K+1)) closure across K = 12 (226) and K = 15 (1295)
    b12 = ballot_words(12)
    b15 = ballot_words(15)
    assert len(b12) == 226
    assert len(b15) == 1295

    def check_word_closure(K: int, w: tuple) -> tuple:
        A = sum(w)
        C = word_c(K, w)
        n = (1 << K) + word_lift_val(K, w)
        assert (1 << K) <= n < (1 << (K + 1))
        xK, par = shortcut_exec(K, n)
        assert par == w
        assert xK * (1 << K) == (3 ** A) * n + C
        return (w, A, n, xK)

    info12 = tuple(map(lambda w: check_word_closure(12, w), b12))
    info15 = tuple(map(lambda w: check_word_closure(15, w), b15))
    xK12_set = set(map(lambda item: item[3], info12))
    xK15_set = set(map(lambda item: item[3], info15))
    assert len(xK12_set) == len(b12)
    assert len(xK15_set) == len(b15)

    # 2. All active adjacent 10 -> 01 swap pairs at K = 12 satisfy the Carry-Quotient Identity
    map12 = dict(map(lambda item: (item[0], item), info12))

    def check_swaps_for_word(item: tuple) -> int:
        w, A, n, xK = item

        def check_bit(i: int) -> int:
            if not (w[i] == 1 and w[i + 1] == 0):
                return 0
            ai = sum(w[:i])
            if (3 ** ai) <= (1 << (i + 1)):
                return 0
            wp = w[:i] + (0, 1) + w[i + 2 :]
            assert wp in map12
            _, Ap, np, xKp = map12[wp]
            assert Ap == A
            num = (3 ** (ai + 1)) * (np - n) + (1 << i)
            assert num % (1 << 12) == 0
            qi = num // (1 << 12)
            assert qi != 0
            assert xKp - xK == (3 ** (A - ai - 1)) * qi
            return 1

        return sum(map(check_bit, range(11)))

    swap_pairs_k12 = sum(map(check_swaps_for_word, info12))
    assert swap_pairs_k12 == 458, f"Expected 458 swap pairs at K=12, got {swap_pairs_k12}"

    # 3. 3^m active-triple fiber injectivity (27/27 for m=3, 81/81 for m=4)
    def check_triple_fiber(prefix_ones: int, m: int) -> int:
        K = prefix_ones + 3 * m
        A = prefix_ones + m
        opts = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        xs = set(
            map(
                lambda ch: (
                    (3 ** A) * ((1 << K) + word_lift_val(K, (1,) * prefix_ones + tuple(itertools.chain.from_iterable(ch))))
                    + word_c(K, (1,) * prefix_ones + tuple(itertools.chain.from_iterable(ch)))
                )
                >> K,
                itertools.product(opts, repeat=m),
            )
        )
        assert len(xs) == 3 ** m
        return len(xs)

    u27 = check_triple_fiber(18, 3)
    u81 = check_triple_fiber(24, 4)

    def check_pair_fiber(prefix_ones: int, m: int) -> int:
        K = prefix_ones + 2 * m
        A = prefix_ones + m
        opts = ((1, 0), (0, 1))
        xs = set(
            map(
                lambda ch: (
                    (3 ** A) * ((1 << K) + word_lift_val(K, (1,) * prefix_ones + tuple(itertools.chain.from_iterable(ch))))
                    + word_c(K, (1,) * prefix_ones + tuple(itertools.chain.from_iterable(ch)))
                )
                >> K,
                itertools.product(opts, repeat=m),
            )
        )
        assert len(xs) == 2 ** m
        return len(xs)

    p64 = check_pair_fiber(10, 6)

    # 4. Moderate-overhang bilinear continuation split at K = 12, M = 4 (L_big = 16 <= floor(7*12/5) = 16)
    b16 = ballot_words(16)
    in_box16 = tuple(
        filter(
            lambda w: (1 << 12) <= word_lift_val(16, w) < (1 << 13),
            b16,
        )
    )

    def check_bilinear(W: tuple) -> int:
        x0 = word_lift_val(16, W)
        pre, suf = W[:12], W[12:]
        assert pre in map12
        _, _, n_pre, xK_pre = map12[pre]
        assert x0 == n_pre
        Asuf = sum(suf)
        Csuf = word_c(4, suf)
        assert ((3 ** Asuf) * xK_pre + Csuf) % (1 << 4) == 0
        x16, _ = shortcut_exec(16, x0)
        assert x16 * (1 << 4) == (3 ** Asuf) * xK_pre + Csuf
        return 1

    bilin_ok = sum(map(check_bilinear, in_box16))
    assert bilin_ok == len(in_box16) and len(in_box16) > 0

    return {
        "K12_closure": {"count": len(b12), "unique_xK": len(xK12_set), "swap_pairs": swap_pairs_k12},
        "K15_closure": {"count": len(b15), "unique_xK": len(xK15_set)},
        "pair_fiber_injectivity": {"m6": p64},
        "triple_fiber_injectivity": {"m3": u27, "m4": u81},
        "moderate_overhang_K12_M4_verified": bilin_ok,
    }


def admits_all_ones(k: int, z: int) -> bool:
    def step(acc: tuple, _: int) -> tuple:
        cur, ok = acc
        if not ok or cur % 2 == 0 or cur % 3 == 0:
            return (cur, False)
        if (2 * cur - 1) % 3 != 0:
            return (cur, False)
        prev = (2 * cur - 1) // 3
        if prev % 2 == 0 or prev % 3 == 0:
            return (prev, False)
        return (prev, True)

    _, ok = functools.reduce(step, range(k), (z, True))
    return ok


def verify_track31c() -> dict:
    # 1. Exact 2-class all-ones characterisation modulo 2 * 3^(k+1) for k = 1..8
    def check_all_ones_k(k: int) -> int:
        mod = 2 * (3 ** (k + 1))
        surv = tuple(filter(lambda z: admits_all_ones(k, z), range(mod)))
        expected = tuple(sorted((2 * (1 + (k % 2)) * (3 ** k) - 1, mod - 1)))
        assert surv == expected, f"All-ones mismatch at k={k}: {surv} vs {expected}"
        return len(surv)

    all_ones_counts = dict(map(lambda k: (str(k), check_all_ones_k(k)), range(1, 9)))

    # 2. Exact forward 3-adic tree pruning modulo 2 * 3^(k+1) through k = 13
    def critical_fraction(k: int) -> tuple:
        B = int(math.floor(k * math.log2(3.0))) + 1

        def step_j(dp: dict, j: int) -> dict:
            mod_next = 3 ** (j + 1)
            inv2 = pow(2, -1, mod_next)
            inv2_pows = tuple(
                functools.reduce(
                    lambda acc, _: acc + ((acc[-1] * inv2) % mod_next,),
                    range(B),
                    (1,),
                )
            )

            def add_state(acc: dict, item: tuple) -> dict:
                r_prev, s_prev = item
                rhs = (3 * r_prev + 1) % mod_next
                if rhs % 3 == 0:
                    return acc

                def add_a(inner: dict, a: int) -> dict:
                    r_next = (rhs * inv2_pows[a]) % mod_next
                    if r_next % 3 == 0:
                        return inner
                    ns = s_prev + a
                    if r_next not in inner or ns < inner[r_next]:
                        return dict_set(inner, r_next, ns)
                    return inner

                return functools.reduce(add_a, range(1, B - s_prev + 1), acc)

            return functools.reduce(add_state, dp.items(), {})

        final_dp = functools.reduce(step_j, range(1, k + 1), {1: 0, 2: 0})
        tot_coprime = 2 * (3 ** k)
        return (B, len(final_dp), tot_coprime)

    crit_targets = {
        1: (2, 4, 6),
        2: (4, 10, 18),
        3: (5, 17, 54),
        5: (8, 88, 486),
        10: (16, 10881, 118098),
        13: (21, 250551, 3188646),
    }

    def check_crit(kv: tuple) -> tuple:
        k, exp_triple = kv
        got = critical_fraction(k)
        assert got == exp_triple, f"Critical pruning mismatch at k={k}: {got} vs {exp_triple}"
        return (str(k), {"B": got[0], "surviving": got[1], "total": got[2], "frac": round(got[1] / got[2], 5)})

    crit_results = dict(map(check_crit, crit_targets.items()))
    return {
        "all_ones_2class_counts": all_ones_counts,
        "critical_slope_pruning": crit_results,
    }


def main() -> None:
    ast_res = assert_ast_loop_free(pathlib.Path(__file__))
    t31a = verify_track31a()
    de95 = verify_de0095()
    t31b = verify_track31b()
    t31c = verify_track31c()
    report = {
        "status": "PASS",
        "ast": ast_res,
        "track31a": t31a,
        "de0095": de95,
        "track31b": t31b,
        "track31c": t31c,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign31_multistep_cone_quotient_injection_and_3adic_tower.py | Approved | 2026-12-11
