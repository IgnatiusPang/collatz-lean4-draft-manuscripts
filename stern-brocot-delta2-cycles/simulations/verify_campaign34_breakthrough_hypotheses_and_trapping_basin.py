#!/usr/bin/env python3
"""
Campaign 34 AST-loop-free verification companion covering:
  1. AST self-audit (zero imperative loops or comprehensions).
  2. Track 34A: odd-target dyadic invariance (with even-target falsifier a=16),
     4-step odd coprime-to-3 ancestors, and exact Kirchhoff conservation (with m=2 falsifier).
  3. Track 34B: rho-orbit window non-repetition equivalence H-B2* across 3x+1, 3x+5, 3x+253,
     5x+1 contrast, and elementary pre-1 odd-frequency surplus barrier (H-B3).
  4. Track 34C: affine 3x+c trapping-basin vs scale-matched drift dichotomy (H-C1* / DE-0101),
     with deliberate trapping-basin witnesses c=19, c=3299, and c=8431.
"""

from __future__ import annotations

import ast
import functools
import itertools
import json
import math
import operator
import pathlib
import sys


def shortcut_step_c(n: int, c_add: int) -> int:
    return (3 * n + c_add) // 2 if (n & 1) else (n // 2)


def syracuse_step_c(x: int, c_add: int) -> tuple[int, int]:
    val = 3 * x + c_add
    k = (val & -val).bit_length() - 1
    return (val >> k), k


def iter_shortcut(steps: int, n: int, c_add: int = 1) -> int:
    return functools.reduce(lambda acc, _: shortcut_step_c(acc, c_add), range(steps), n)


def trace_traj(n: int, length: int, c_add: int = 1) -> tuple[int, ...]:
    return tuple(itertools.accumulate(range(length), lambda acc, _: shortcut_step_c(acc, c_add), initial=n))


def reaches_seed(target: int, n: int, horizon: int = 240) -> bool:
    return target in trace_traj(n, horizon, 1)


def odd_coprime3_ancestor_within_4(a: int) -> tuple[int, int]:
    if a % 2 == 1:
        return (a, 0)
    if a % 3 == 2:
        u1 = (2 * a - 1) // 3
        if u1 % 3 != 0:
            return (u1, 1)
        return ((8 * a - 1) // 3, 3)
    b = 2 * a
    u1 = (2 * b - 1) // 3
    if u1 % 3 != 0:
        return (u1, 2)
    return ((8 * b - 1) // 3, 4)


def rho_params_affine3(n: int, c_add: int, max_steps: int = 700) -> tuple[int, int]:
    traj = trace_traj(n, max_steps, c_add)
    seen: dict[int, int] = {}

    def step(idx: int) -> tuple[int, int]:
        if idx >= len(traj):
            raise RuntimeError(f"Trajectory for n={n}, c={c_add} did not cycle within {max_steps}")
        val = traj[idx]
        if val in seen:
            tau = seen[val]
            return (tau, idx - tau)
        seen[val] = idx
        return step(idx + 1)

    return step(0)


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


def check_track34a_backward_trees() -> dict[str, object]:
    coprime_targets = tuple(filter(lambda a: a % 3 != 0, range(1, 101)))

    def check_target(a: int) -> bool:
        u, d = odd_coprime3_ancestor_within_4(a)
        return (
            u >= 1
            and (u % 2 == 1)
            and (u % 3 != 0)
            and (d <= 4)
            and (iter_shortcut(d, u, 1) == a)
        )

    assert all(map(check_target, coprime_targets)), "4-step odd coprime-to-3 ancestor failed"
    u16, d16 = odd_coprime3_ancestor_within_4(16)
    assert (u16, d16) == (85, 4) and iter_shortcut(4, 85, 1) == 16

    dyadic_cases = itertools.product((5, 7, 11, 19, 23), range(1, 121), range(0, 5))
    assert all(
        map(lambda item: reaches_seed(item[0], (2 ** item[2]) * item[1]) == reaches_seed(item[0], item[1]), dyadic_cases)
    ), "Odd-target dyadic invariance failed"

    assert reaches_seed(16, 16) and not reaches_seed(16, 1), "Even-target falsifier failed"

    box_x = 2048
    box_range = tuple(range(1, box_x + 1))
    count_target = lambda t: sum(map(lambda n: 1 if reaches_seed(t, n) else 0, box_range))

    c8, c16, c5, c32 = count_target(8), count_target(16), count_target(5), count_target(32)
    assert c8 == c16 + c5 + 1, f"Kirchhoff split failed at m=8: {c8} vs {c16}+{c5}+1"
    assert c16 == c32 + 1, f"Kirchhoff split failed at m=16: {c16} vs {c32}+1"

    c2, c4, c1 = count_target(2), count_target(4), count_target(1)
    assert c2 < c4 + c1 + 1, f"Periodic m=2 falsifier failed: {c2} vs {c4}+{c1}+1"

    return {
        "targets_checked": len(coprime_targets),
        "worst_even_ancestor_16": [u16, d16],
        "even_falsifier_16_1": [reaches_seed(16, 16), reaches_seed(16, 1)],
        "kirchhoff_2048": {"m8": c8, "m16": c16, "m5": c5, "m32": c32, "periodic_m2": c2, "rhs_m2": c4 + c1 + 1},
    }


def check_track34b_rho_and_odd_freq() -> dict[str, object]:
    def check_rho_family(c_add: int, n_max: int, windows: tuple[tuple[int, int], ...]) -> None:
        pairs = itertools.product(range(1, n_max + 1), windows)

        def verify_pair(item: tuple[int, tuple[int, int]]) -> bool:
            n, (A, W) = item
            tau, p = rho_params_affine3(n, c_add, 700)
            traj = trace_traj(n, A + W, c_add)
            seg = traj[A : A + W + 1]
            brute_inj = len(set(seg)) == len(seg)
            closed_inj = (A + W) < max(A, tau) + p
            return brute_inj == closed_inj

        assert all(map(verify_pair, pairs)), f"Rho-orbit window equivalence failed for c={c_add}"

    check_rho_family(1, 512, ((12, 16), (24, 24), (48, 30)))
    check_rho_family(5, 512, ((12, 30), (36, 28), (60, 20)))
    check_rho_family(253, 256, ((120, 160), (120, 180), (144, 165)))

    # Transition across P = 162 for c = 253 at n = 13: tau = 0, p = 162? Wait: measure exact shortcut period at x_0 = 13
    tau253, p253 = rho_params_affine3(13, 253, 400)
    assert tau253 == 0 and p253 > 160

    # Divergent foil 5x + 1 vs 3x + 1 on [1, 4096], C = 12, B = 3 (K = 12 -> window [144, 180])
    def is_inj_map(step_fn, n: int, a: int, b: int) -> bool:
        t_seq = tuple(itertools.accumulate(range(b), lambda acc, _: step_fn(acc), initial=n))
        seg = t_seq[a : b + 1]
        return len(set(seg)) == len(seg)

    foil_inj_4096 = sum(
        map(
            lambda n: 1 if is_inj_map(lambda x: ((5 * x + 1) // 2) if (x & 1) else (x // 2), n, 144, 180) else 0,
            range(1, 4097),
        )
    )
    collatz_inj_4096 = sum(
        map(
            lambda n: 1 if is_inj_map(lambda x: shortcut_step_c(x, 1), n, 144, 180) else 0,
            range(1, 4097),
        )
    )
    assert foil_inj_4096 > 3500 and collatz_inj_4096 == 0, (
        f"5x+1 vs 3x+1 separation failed on [1, 4096]: {foil_inj_4096} vs {collatz_inj_4096}"
    )

    # Pre-1 odd-frequency window barrier (T4)
    def verify_pre_one(n: int) -> bool:
        traj = trace_traj(n, 220, 1)
        t_first = traj.index(1)
        pref_odds = tuple(
            itertools.accumulate(traj[:-1], lambda acc, x: acc + (1 if (x & 1) else 0), initial=0)
        )
        checks = itertools.product(range(0, t_first), range(t_first, min(len(traj), t_first + 7)))
        return all(
            map(
                lambda pair: (3 ** (pref_odds[pair[1]] - pref_odds[pair[0]])) < (2 ** (pair[1] - pair[0])),
                checks,
            )
        )

    assert all(map(verify_pre_one, range(2, 513))), "Pre-1 window surplus barrier failed"

    return {
        "rho_c253_seed13": {"tau": tau253, "shortcut_period": p253},
        "foil_5x1_inj_4096": foil_inj_4096,
        "collatz_inj_4096": collatz_inj_4096,
        "pre_one_verified_upto": 512,
    }


def trace_syracuse_cycle(x0: int, c_add: int, max_steps: int = 1300) -> tuple[tuple[int, ...], tuple[int, ...]]:
    def step(
        state: tuple[tuple[int, ...], tuple[int, ...], int], _: int
    ) -> tuple[tuple[int, ...], tuple[int, ...], int]:
        xs, ks, y = state
        if xs and y == x0:
            return (xs, ks, y)
        ny, k = syracuse_step_c(y, c_add)
        return (xs + (y,), ks + (k,), ny)

    xs, ks, y_end = functools.reduce(step, range(max_steps), ((), (), x0))
    assert y_end == x0 and len(xs) >= 1, f"Seed x0={x0} for 3x+{c_add} did not close cycle in {max_steps}"
    return xs, ks


def check_track34c_trapping_vs_scale_matched() -> dict[str, object]:
    def audit_cycle(c_add: int, x0: int) -> dict[str, object]:
        xs, ks = trace_syracuse_cycle(x0, c_add, 1300)
        m = len(xs)
        P = sum(ks)
        x_min = min(xs)
        assert len(set(xs)) == m, "Non-primitive cycle"
        assert all(map(lambda x: math.gcd(x, c_add) == 1, xs)), "Non-coprime cycle"
        lhs = (2 ** P) * functools.reduce(operator.mul, xs, 1)
        rhs = functools.reduce(operator.mul, map(lambda x: 3 * x + c_add, xs), 1)
        assert lhs == rhs, f"Product identity failed for c={c_add}"
        return {"c": c_add, "m": m, "P": P, "x_min": x_min, "ratio_log2_cp1": round(m / math.log2(c_add + 1), 3)}

    sm1 = audit_cycle(5, 187)
    sm2 = audit_cycle(439, 4513)
    assert sm1["x_min"] > 5 and sm1["m"] < sm1["P"] < 2 * sm1["m"]
    assert sm2["x_min"] > 439 and sm2["m"] < sm2["P"] < 2 * sm2["m"]
    assert (2 ** sm2["P"]) * (sm2["x_min"] ** sm2["m"]) <= (3 * sm2["x_min"] + 439) ** sm2["m"]

    tb1 = audit_cycle(19, 5)
    tb2 = audit_cycle(3299, 17)
    tb3 = audit_cycle(8431, 23)
    assert tb1["x_min"] <= 19 and tb1["P"] >= 2 * tb1["m"]
    assert tb2["x_min"] <= 3299 and tb2["ratio_log2_cp1"] > 80.0
    assert tb3["x_min"] <= 8431 and tb3["ratio_log2_cp1"] > 80.0

    return {
        "scale_matched_witnesses": [sm1, sm2],
        "trapping_basin_falsifiers": [tb1, tb2, tb3],
    }


def main() -> None:
    ast_ok, banned_nodes = check_ast_loop_free()
    res34a = check_track34a_backward_trees()
    res34b = check_track34b_rho_and_odd_freq()
    res34c = check_track34c_trapping_vs_scale_matched()
    summary = {
        "status": "PASS",
        "ast_loop_free": ast_ok,
        "banned_nodes": banned_nodes,
        "track34a": res34a,
        "track34b": res34b,
        "track34c": res34c,
    }
    print(json.dumps(summary, indent=2))
    sys.exit(0)


if __name__ == "__main__":
    main()
