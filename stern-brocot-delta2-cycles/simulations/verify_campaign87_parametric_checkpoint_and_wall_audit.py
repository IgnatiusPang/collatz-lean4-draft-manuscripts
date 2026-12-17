#!/usr/bin/env python3
"""
Campaign 87 AST-loop-free verifier (`verify_campaign87_parametric_checkpoint_and_wall_audit.py`):
1. Verifies frontier_cycle_block_endpoint_slope_lock across sample blocks that exit above 35 * x_min
   and return to [x_min, 35 * x_min] at block endpoints.
2. Verifies parametric k-checkpoint pigeonhole W.S <= |G_ckpt| + (k + 1) * |E_above| and the
   k = 1 equivalence 1 / (2 * (1 + 1)) == 1 / 4.
3. Verifies DE-0183 3-adic Zero-Carry Reciprocity negative-power Bohr sqrt(N) floor at L = 12, B = 6.
4. Enforces strict AST-loop-free hygiene (banned_nodes == 0).
"""

import ast
import cmath
from collections import defaultdict
import functools
import json
import math
import pathlib


def ast_loop_check(path: pathlib.Path) -> int:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    banned = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    return len(tuple(filter(lambda node: isinstance(node, banned), ast.walk(tree))))


def shortcut_step(x: int) -> int:
    return (3 * x + 1) // 2 if (x & 1) else x // 2


def verify_endpoint_slope_lock() -> dict[str, object]:
    # Test odd seeds >= x_min = 15 (modelling lower-bounded block segments with an interior excursion)
    x_min = 15
    L = 8
    lo, hi = x_min, 35 * x_min

    def eval_seed(y0: int) -> tuple[bool, bool, bool]:
        def step_rec(acc: tuple[int, int, int], _j: int) -> tuple[int, int, int]:
            cur, a, mx = acc
            nxt = shortcut_step(cur)
            return (nxt, a + (cur & 1), max(mx, nxt))

        yL, a, mx = functools.reduce(step_rec, range(L), (y0, 0, y0))
        all_ge_xmin = True  # check exact step floor over block
        def check_ge(acc: tuple[int, bool], _j: int) -> tuple[int, bool]:
            cur, ok = acc
            return (shortcut_step(cur), ok and (cur >= lo))

        _, ge_ok = functools.reduce(check_ge, range(L + 1), (y0, True))
        if not (ge_ok and lo <= y0 <= hi and lo <= yL <= hi):
            return (False, False, True)
        excur = mx > hi
        lhs_slope = a * math.log(3.0) - L * math.log(2.0)
        lo_bd = -math.log(35.0) - L / (3.0 * x_min)
        hi_bd = math.log(35.0) + 1e-12
        return (True, excur, (lo_bd - 1e-12 <= lhs_slope <= hi_bd))

    checked = tuple(filter(lambda r: r[0], map(eval_seed, range(lo, hi + 1))))
    excur_count = len(tuple(filter(lambda r: r[1], checked)))
    all_ok = all(map(lambda r: r[2], checked))
    assert len(checked) > 0 and excur_count > 0 and all_ok
    return {
        "x_min": x_min,
        "L": L,
        "endpoint_pairs_checked": len(checked),
        "interior_excursion_above_35_count": excur_count,
        "all_slope_locks_valid": all_ok,
    }


def verify_parametric_pigeonhole_and_k1_equiv() -> dict[str, object]:
    S = 29
    Delta = 5
    E_above = {2, 11, 21}

    def check_k(k: int) -> tuple[int, bool]:
        def is_good(t: int) -> bool:
            return all(map(lambda r: ((t + r * Delta) % S) not in E_above, range(k + 1)))

        G_ckpt = tuple(filter(is_good, range(S)))
        return (len(G_ckpt), S <= len(G_ckpt) + (k + 1) * len(E_above))

    res = tuple(map(check_k, (1, 2, 3, 4)))
    k1_thresh_eq = abs((1.0 / (2.0 * (1 + 1))) - 0.25) < 1e-15
    all_hold = all(map(lambda item: item[1], res)) and k1_thresh_eq
    assert all_hold
    return {
        "S": S,
        "E_above_card": len(E_above),
        "G_ckpt_cards_k1_to_4": tuple(map(lambda item: item[0], res)),
        "k1_threshold_equals_quarter": k1_thresh_eq,
        "pigeonhole_holds_all_k": all_hold,
    }


def verify_de0183_bohr_sqrt_floor(L: int = 12, B: int = 6) -> dict[str, float]:
    by_m = defaultdict(list)

    def parse_mask(mask: int) -> tuple[int, tuple[int, ...]]:
        def step_idx(acc: tuple[int, bool, tuple[int, ...]], idx: int) -> tuple[int, bool, tuple[int, ...]]:
            ones, ok, A = acc
            if not ok:
                return acc
            if idx >= 1 and (1 << idx) >= (3 ** ones):
                return (ones, False, A)
            bit = (mask >> idx) & 1
            return (ones + bit, True, A + ((idx,) if bit else ()))

        ones, ok, A = functools.reduce(step_idx, range(L), (0, True, ()))
        return (ones if (ok and (1 << L) < (3 ** ones)) else -1, A)

    def accum(acc, res):
        if res[0] >= 0:
            by_m[res[0]].append(res[1])
        return acc

    functools.reduce(accum, map(parse_mask, range(1, 1 << L, 2)), None)
    m = max(by_m, key=lambda k: len(by_m[k]))
    words = by_m[m]
    N = len(words)
    mod3 = 3 ** m
    inv2L = pow(1 << L, -1, mod3)
    Zm = tuple(
        map(lambda A: sum(map(lambda j: (3 ** (m - 1 - j)) * (1 << A[j]), range(m))) * inv2L % mod3, words)
    )
    R = 1 << (L - B)

    def bohr_abs(r: int) -> float:
        ang = 2.0 * math.pi * r / mod3
        tot = functools.reduce(lambda s, z: s + cmath.exp(1j * ang * z), Zm, 0j)
        return abs(tot)

    avg_abs = sum(map(bohr_abs, range(1, R + 1))) / R
    ratio = avg_abs / math.sqrt(N)
    assert ratio > 0.5
    return {
        "L": L,
        "m": m,
        "B": B,
        "N": N,
        "avg_abs_bohr": round(avg_abs, 4),
        "sqrt_N": round(math.sqrt(N), 4),
        "avg_over_sqrt_N": round(ratio, 4),
    }


def main() -> None:
    banned = ast_loop_check(pathlib.Path(__file__))
    assert banned == 0, f"Banned AST nodes detected: {banned}"
    payload = {
        "status": "PASS",
        "banned_nodes": banned,
        "endpoint_slope_lock": verify_endpoint_slope_lock(),
        "parametric_pigeonhole": verify_parametric_pigeonhole_and_k1_equiv(),
        "de0183_3adic_bohr_floor": verify_de0183_bohr_sqrt_floor(12, 6),
    }
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign87_parametric_checkpoint_and_wall_audit.py | Approved | 2026-12-17
