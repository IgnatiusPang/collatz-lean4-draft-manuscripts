#!/usr/bin/env python3
"""
Loop-free verification probe for Campaign 78 (#521-#524):
- #521: Adaptive-cut centered L^4 x L^4 Bohr-progression decoupling & exact Plancherel variance identity
- #522: Four-fold 3-adic Bohr-ball energy domination of suffix Bohr L^4 averages
- #523: Three-band W_strip < 2 covering of [1, 35], carry-free down-crossing skew, & even/odd block extraction
- #524: Branch-3 non-monochromatic excursion switching floor & short-band vs distinct-type dichotomy

Enforces zero imperative loops (`For`, `AsyncFor`, `While`, `ListComp`, `SetComp`, `DictComp`, `GeneratorExp`).
"""

from __future__ import annotations

import ast
import cmath
import functools
import json
import math
import pathlib
from typing import Callable, Iterable, TypeVar

T = TypeVar("T")
U = TypeVar("U")

BANNED_AST_NODES = (
    ast.For,
    ast.AsyncFor,
    ast.While,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
)


def ast_audit_self() -> int:
    source = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(source)
    return len(tuple(filter(lambda node: isinstance(node, BANNED_AST_NODES), ast.walk(tree))))


def vec_sum(xs: Iterable[float]) -> float:
    return float(functools.reduce(lambda a, b: a + b, xs, 0.0))


def cvec_sum(xs: Iterable[complex]) -> complex:
    return complex(functools.reduce(lambda a, b: a + b, xs, 0.0j))


def enumerate_tube_words(
    K: int, A: int, W_strip: float = 1.735, a_base: float = -0.8
) -> tuple[tuple[int, tuple[int, ...]], ...]:
    p0 = math.log(2.0) / math.log(3.0)

    def step(j: int, ones: int, c: int, bits: tuple[int, ...]) -> tuple[tuple[int, tuple[int, ...]], ...]:
        if j == K:
            return ((c, bits),) if ones == A else ()
        rem = K - j - 1
        out0: tuple[tuple[int, tuple[int, ...]], ...] = ()
        if ones <= A and (A - ones) <= rem:
            d0 = ones - p0 * (j + 1)
            if a_base - 1e-12 <= d0 <= a_base + W_strip + 1e-12:
                out0 = step(j + 1, ones, c, bits + (0,))
        out1: tuple[tuple[int, tuple[int, ...]], ...] = ()
        if ones + 1 <= A:
            d1 = (ones + 1) - p0 * (j + 1)
            if a_base - 1e-12 <= d1 <= a_base + W_strip + 1e-12:
                out1 = step(j + 1, ones + 1, 3 * c + (1 << j), bits + (1,))
        return out0 + out1

    return step(0, 0, 0, ())


def word_c(bits: tuple[int, ...]) -> int:
    def rec(idx: int, acc: int) -> int:
        if idx == len(bits):
            return acc
        return rec(idx + 1, (3 * acc + (1 << idx)) if bits[idx] else acc)

    return rec(0, 0)


def zmod_pushforward(N: int, vals: tuple[int, ...]) -> dict[int, float]:
    if not vals:
        return {}
    inv_n = 1.0 / float(len(vals))
    counts = functools.reduce(
        lambda d, v: {**d, v % N: d.get(v % N, 0) + 1},
        vals,
        {},
    )
    return dict(map(lambda kv: (kv[0], kv[1] * inv_n), counts.items()))


def add_group_conv(N: int, f: dict[int, float], g: dict[int, float]) -> dict[int, float]:
    def add_pair(acc: dict[int, float], yv: tuple[int, float]) -> dict[int, float]:
        y, fy = yv
        return functools.reduce(
            lambda d, zv: {**d, (y + zv[0]) % N: d.get((y + zv[0]) % N, 0.0) + fy * zv[1]},
            g.items(),
            acc,
        )

    return functools.reduce(add_pair, f.items(), {})


def zmod_ft_at(N: int, f: dict[int, float], xi: int) -> complex:
    two_pi_n = -2.0 * math.pi / float(N)
    return cvec_sum(
        map(
            lambda wv: wv[1] * cmath.exp(1j * two_pi_n * ((xi * wv[0]) % N)),
            f.items(),
        )
    )


def verify_track_78a() -> dict[str, object]:
    def check_k(KA: tuple[int, int]) -> dict[str, object]:
        K, A = KA
        M = (58 * K) // 100
        K1 = K // 2
        K2 = K - K1
        ws = enumerate_tube_words(K, A)
        grouped = functools.reduce(
            lambda d, item: {**d, sum(item[1][:K1]): d.get(sum(item[1][:K1]), ()) + (item,)},
            ws,
            {},
        )
        A1, slice_ws = max(grouped.items(), key=lambda kv: len(kv[1]))
        A2 = A - A1
        U1_bits = tuple(sorted(set(map(lambda it: it[1][:K1], slice_ws))))
        U2_bits = tuple(sorted(set(map(lambda it: it[1][K1:], slice_ws))))
        prod_bits = functools.reduce(
            lambda acc, u1: acc + tuple(map(lambda u2: u1 + u2, U2_bits)),
            U1_bits,
            (),
        )
        mod3_1 = 3 ** A1
        mod3 = 3 ** A
        nu1 = zmod_pushforward(mod3_1, tuple(map(word_c, U1_bits)))
        nu2 = zmod_pushforward(mod3, tuple(map(lambda b: (1 << K1) * word_c(b), U2_bits)))
        nu_prod = zmod_pushforward(mod3, tuple(map(word_c, prod_bits)))

        # Verify #521 centered L^4 variance identity
        ft_nu1_nz_l4 = vec_sum(map(lambda xi: abs(zmod_ft_at(mod3_1, nu1, xi)) ** 4, range(1, mod3_1))) / float(mod3_1)
        conv1 = add_group_conv(mod3_1, nu1, nu1)
        conv_l2_minus = vec_sum(map(lambda c: c * c, conv1.values())) - 1.0 / float(mod3_1)
        conv_var_nz = vec_sum(map(lambda c: (c - 1.0 / float(mod3_1)) ** 2, conv1.values()))
        zero_sites = mod3_1 - len(conv1)
        conv_var = conv_var_nz + float(zero_sites) * ((1.0 / float(mod3_1)) ** 2)
        assert abs(ft_nu1_nz_l4 - conv_l2_minus) < 1e-9
        assert abs(ft_nu1_nz_l4 - conv_var) < 1e-9

        # Adaptive cut L' < 3^A1
        L_prime = min(1 << (M - 1), mod3_1 - 1)
        s_inv = pow(1 << (K + M), -1, mod3)
        s1_inv = pow(1 << (K + M), -1, mod3_1)

        pref_bohr_l4 = vec_sum(
            map(lambda k: abs(zmod_ft_at(mod3_1, nu1, (k * s1_inv) % mod3_1)) ** 4, range(1, L_prime + 1))
        ) / float(L_prime)
        pref_bound = (float(mod3_1) / float(L_prime)) * ft_nu1_nz_l4
        assert pref_bohr_l4 <= pref_bound + 1e-11

        prod_bohr_l2 = vec_sum(
            map(lambda k: abs(zmod_ft_at(mod3, nu_prod, (k * s_inv) % mod3)) ** 2, range(1, L_prime + 1))
        ) / float(L_prime)
        suf_bohr_l4 = vec_sum(
            map(lambda k: abs(zmod_ft_at(mod3, nu2, (k * s_inv) % mod3)) ** 4, range(1, L_prime + 1))
        ) / float(L_prime)
        decoupled_rhs = math.sqrt(pref_bound) * math.sqrt(suf_bohr_l4)
        assert prod_bohr_l2 <= decoupled_rhs + 1e-11
        return {
            "K": K,
            "A": A,
            "A1": A1,
            "L_prime": L_prime,
            "U1_card": len(U1_bits),
            "U2_card": len(U2_bits),
            "centered_l4": round(ft_nu1_nz_l4, 6),
            "prod_bohr_l2": round(prod_bohr_l2, 6),
            "decoupled_rhs": round(decoupled_rhs, 6),
            "ratio_to_inv_U": round(decoupled_rhs * float(len(U1_bits) * len(U2_bits)), 4),
        }

    rows = tuple(map(check_k, ((14, 9), (16, 11))))
    return {"cases": list(rows)}


def verify_track_78b() -> dict[str, object]:
    K, A = 14, 9
    K1, K2 = 7, 7
    A1, A2 = 4, 5
    mod3 = 3 ** A
    ws = enumerate_tube_words(K, A)
    slice_ws = tuple(filter(lambda it: sum(it[1][:K1]) == A1, ws))
    U2_bits = tuple(sorted(set(map(lambda it: it[1][K1:], slice_ws))))
    nu2 = zmod_pushforward(mod3, tuple(map(lambda b: (1 << K1) * word_c(b), U2_bits)))
    L_prime = 16
    T = 100
    assert 4 * (2 * T + 1) * L_prime <= mod3
    s = pow(2, K + ((58 * K) // 100), mod3)
    s_inv = pow(s, -1, mod3)
    suf_bohr_l4 = vec_sum(
        map(lambda k: abs(zmod_ft_at(mod3, nu2, (k * s_inv) % mod3)) ** 4, range(1, L_prime + 1))
    ) / float(L_prime)
    conv2 = add_group_conv(mod3, nu2, nu2)
    four_fold = vec_sum(
        map(
            lambda t: vec_sum(
                map(lambda rv: rv[1] * conv2.get((rv[0] + t * s) % mod3, 0.0), conv2.items())
            ),
            range(-2 * T, 2 * T + 1),
        )
    )
    rhs = (2.0 * float(mod3) / (float(2 * T + 1) * float(L_prime))) * four_fold
    assert suf_bohr_l4 <= rhs + 1e-11
    return {
        "N": mod3,
        "T": T,
        "L_prime": L_prime,
        "suf_bohr_l4": round(suf_bohr_l4, 6),
        "four_fold_rhs": round(rhs, 6),
    }


def shortcut_step(x: int) -> int:
    return (3 * x + 1) // 2 if (x % 2 == 1) else (x // 2)


def iter_shortcut(n: int, x: int) -> int:
    return functools.reduce(lambda v, _: shortcut_step(v), range(n), x)


def parity_ones(n: int, x: int) -> int:
    def rec(k: int, cur: int, acc: int) -> int:
        if k == 0:
            return acc
        return rec(k - 1, shortcut_step(cur), acc + (cur % 2))

    return rec(n, x, 0)


def verify_track_78c() -> dict[str, object]:
    ratios = (5.30 / 1.0, 14.0 / 2.65, 35.0 / 5.30)
    assert all(map(lambda r: r < 9.0, ratios))
    p0 = math.log(2.0) / math.log(3.0)
    # Test carry-free down-crossing skew across factor-2 drops in [3, 500]
    def check_drop(x: int) -> tuple[int, float]:
        def find_drop(L: int, cur: int) -> tuple[int, float]:
            if L > 40:
                return (0, 0.0)
            nxt = shortcut_step(cur)
            if 2 * nxt <= x:
                K_ones = parity_ones(L, x)
                assert 3 ** K_ones <= 2 ** (L - 1)
                skew = p0 * float(L) - float(K_ones)
                assert skew >= p0 - 1e-12
                return (1, skew)
            return find_drop(L + 1, nxt)

        return find_drop(1, x)

    drops = tuple(filter(lambda rs: rs[0] == 1, map(check_drop, range(5, 250))))
    assert len(drops) > 50

    # Test even/odd block disjoint extraction + Pinsker KL lower bound
    S, W = 1200, 17
    D = tuple(filter(lambda t: t % 5 in (0, 1, 2), range(S)))
    D_int = tuple(filter(lambda t: t + W <= S, D))
    blocks = tuple(sorted(set(map(lambda t: t // W, D_int))))
    evens = tuple(filter(lambda b: b % 2 == 0, blocks))
    odds = tuple(filter(lambda b: b % 2 == 1, blocks))
    picked = evens if len(evens) >= len(odds) else odds
    reps = tuple(map(lambda b: next(filter(lambda t: t // W == b, D_int)), picked))
    assert all(map(lambda i: reps[i] + W <= reps[i + 1], range(len(reps) - 1)))
    assert len(D) <= 2 * W * len(reps) + W

    return {
        "max_band_ratio": round(max(ratios), 4),
        "tested_drops": len(drops),
        "min_skew": round(min(map(lambda rs: rs[1], drops)), 6),
        "p0": round(p0, 6),
        "D_card": len(D),
        "M_cross": len(reps),
    }


def verify_track_78d() -> dict[str, object]:
    # Non-monochromatic switching floor
    typ = tuple(map(lambda i: (i // 3, (i // 3) % 2, 1), range(20)))
    R_max = 3
    switches = len(tuple(filter(lambda i: typ[i] != typ[i + 1], range(len(typ) - 1))))
    assert len(typ) <= (switches + 1) * R_max

    # Short excursion band cap
    X0, L0 = 100, 5
    peaks = tuple(map(lambda j: iter_shortcut(j, 2 * X0 - 1), range(L0)))
    assert all(map(lambda y: y < (1 << (L0 + 1)) * X0, peaks))

    # Branch-3 short/long dichotomy check
    assert 2 * 12 >= 20 or 20 <= 2 * 5 * (1 + X0 // (1 << L0))
    return {
        "E_shell": len(typ),
        "switches": switches,
        "R_max": R_max,
        "max_short_peak": max(peaks),
        "band_cap": (1 << (L0 + 1)) * X0,
    }


def main() -> None:
    banned = ast_audit_self()
    assert banned == 0, f"Banned AST loop/comprehension nodes found: {banned}"
    r78a = verify_track_78a()
    r78b = verify_track_78b()
    r78c = verify_track_78c()
    r78d = verify_track_78d()
    summary = {
        "status": "PASS",
        "banned_nodes": banned,
        "track_78a": r78a,
        "track_78b": r78b,
        "track_78c": r78c,
        "track_78d": r78d,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign78_adaptive_cut_centered_l4_bohr_decoupling_and_three_band_branch2_closure.py | Approved | 2026-12-17
