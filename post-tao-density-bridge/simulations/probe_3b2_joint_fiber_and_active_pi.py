"""Probe 3B-2: Joint across-S_s fiber bound & active-conditioned pi_N dispersion.

Strictly loop-free AST (zero for/while/comprehensions). Tests two frontier questions:
1. Joint across-S_s fiber scaling: F_tot(y) = |{u in oddDyadicShell(m+1) : R_s(u) < 16 and T_odd^s(u) = y}|
   compared against 2^m / 2^k(y) across m = 13..19 (checking O(1) vs Omega(sqrt(s))).
2. Post-exhaustion active-conditioned (x_t > 1) TV and L^2 distance on (Z/3^N Z)^* against
   the genuine mod-3-biased geometric stationary law pi_N (DE-0026), comparing 3x+1 vs F1/F2.
"""
from __future__ import annotations

import ast
from collections import Counter
from functools import reduce
import math
import pathlib


FORBIDDEN_AST_NODES = (
    ast.For,
    ast.AsyncFor,
    ast.While,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
)


def assert_loop_free_ast(path: pathlib.Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    bad = tuple(filter(lambda n: isinstance(n, FORBIDDEN_AST_NODES), ast.walk(tree)))
    assert not bad, f"Loop/comprehension AST nodes found in {path}: {bad}"


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def syr_c_step(u: int, c_val: int) -> tuple[int, int]:
    val = 3 * u + c_val
    k = v2(val)
    return val >> k, k


def trace_t(u: int, t: int, c_val: int = 1) -> tuple[int, tuple[int, ...]]:
    return reduce(
        lambda acc, _: (lambda y, k: (y, acc[1] + (k,)))(*syr_c_step(acc[0], c_val)),
        range(t),
        (u, ()),
    )


def tuple_c(ks: tuple[int, ...]) -> int:
    return reduce(
        lambda acc, item: (acc[0] * 3 + (1 << acc[1]), acc[1] + item),
        ks,
        (0, 0),
    )[0]


def probe_joint_across_sum_fiber() -> tuple[tuple[int, int, float, int, int], ...]:
    """Measure max_y F_tot(y) * 2^k(y) / 2^m summed across ALL halving sums S_s simultaneously."""
    def check_m(cfg: tuple[int, int]) -> tuple[int, int, float, int, int]:
        m, s_steps = cfg
        odds = tuple(range((1 << m) + 1, 1 << (m + 1), 2))
        traced = tuple(map(lambda u: (u,) + trace_t(u, s_steps, 1), odds))
        good = tuple(
            filter(
                lambda row: tuple_c(row[2]) < 16 * (1 << sum(row[2])),
                traced,
            )
        )
        y_counts = Counter(map(lambda row: row[1], good))

        def norm_ratio(item: tuple[int, int]) -> float:
            y, cnt = item
            k_y = y.bit_length() - 1
            return cnt * (1 << k_y) / (1 << m)

        max_norm = max(map(norm_ratio, y_counts.items()), default=0.0)
        max_raw_cnt = max(y_counts.values(), default=0)
        return (m, s_steps, round(max_norm, 4), max_raw_cnt, len(good))

    cfgs = ((13, 5), (15, 6), (17, 7), (19, 8))
    return tuple(map(check_m, cfgs))


def stationary_pi_n(n_pow: int) -> dict[int, float]:
    """Exact empirical/stationary benchmark pi_N of geometric halving steps on (Z/3^N Z)^*."""
    q_mod = 3 ** n_pow
    # Pushforward of x in [3^(N+2), 2*3^(N+2)) coprime to 6 via long geometric-step burn-in
    # Approximate exact pi_N via transition iteration on uniform odd mod 2*3^N
    # Notice Syracuse mod 3^N on odd numbers depends on S_s, so use pre-exhaustion long word weight
    # More directly: evaluate exact stationary distribution of u -> (3u+1)/2^k with P(k)=2^-k mod 3^N
    units = tuple(filter(lambda r: r % 3 != 0, range(q_mod)))
    inv2_pows = tuple(map(lambda k: pow(2, -k, q_mod), range(1, 20)))
    w_pows = tuple(map(lambda k: 2.0 ** (-k), range(1, 20)))
    norm_w = sum(w_pows)

    def step_dist(dist: dict[int, float]) -> dict[int, float]:
        nxt: dict[int, float] = dict(map(lambda r: (r, 0.0), units))

        def add_from_r(r: int) -> None:
            pr = dist[r]
            if pr == 0.0:
                return
            num = (3 * r + 1) % q_mod

            def add_k(kw: tuple[int, float]) -> None:
                inv2k, wk = kw
                img = (num * inv2k) % q_mod
                nxt[img] += pr * (wk / norm_w)

            tuple(map(add_k, zip(inv2_pows, w_pows)))

        tuple(map(add_from_r, units))
        return nxt

    init = dict(map(lambda r: (r, 1.0 / len(units)), units))
    return reduce(lambda d, _: step_dist(d), range(2 * n_pow + 10), init)


def probe_active_pi_dispersion() -> tuple[tuple[str, int, int, int, int, float, float], ...]:
    """Measure active-conditioned (y > 1) ||mu_act - pi_N||_1 across m, t, N and 3x+1 vs F1/F2."""
    pi_cache = dict(map(lambda n_pow: (n_pow, stationary_pi_n(n_pow)), (3, 4)))

    def check_case(cfg: tuple[str, int, int, int, int]) -> tuple[str, int, int, int, int, float, float]:
        label, c_val, m, t, n_pow = cfg
        q_mod = 3 ** n_pow
        pi_n = pi_cache[n_pow]
        odds = tuple(range((1 << m) + 1, 1 << (m + 1), 2))
        active = tuple(
            filter(
                lambda y: y > 1 and y % 3 != 0,
                map(lambda u: trace_t(u, t, c_val)[0], odds),
            )
        )
        n_act = len(active)
        cnt = Counter(map(lambda y: y % q_mod, active))
        tv_dist = 0.5 * sum(
            map(lambda r: abs(cnt.get(r, 0) / max(n_act, 1) - pi_n[r]), pi_n.keys())
        )
        l2_rel = math.sqrt(
            q_mod * sum(map(lambda r: (cnt.get(r, 0) / max(n_act, 1) - pi_n[r]) ** 2, pi_n.keys()))
        )
        return (label, m, t, n_pow, n_act, round(tv_dist, 4), round(l2_rel, 4))

    cases = (
        ("3x+1", 1, 14, 20, 3),
        ("3x+1", 1, 16, 24, 3),
        ("3x+1", 1, 18, 28, 3),
        ("3x+1", 1, 16, 24, 4),
        ("3x+1", 1, 18, 28, 4),
        ("F1_3x-1", -1, 16, 24, 3),
        ("F2_3x+5", 5, 16, 24, 3),
    )
    return tuple(map(check_case, cases))


def main() -> None:
    this_file = pathlib.Path(__file__).resolve()
    joint_res = probe_joint_across_sum_fiber()
    pi_res = probe_active_pi_dispersion()
    assert_loop_free_ast(this_file)
    print(f"JOINT_ACROSS_S_FIBER (m, s, max_norm, max_raw, |good|): {joint_res}")
    print(f"ACTIVE_PI_DISPERSION (map, m, t, N, n_act, TV, sqrt(Q)*L2): {pi_res}")


if __name__ == "__main__":
    main()
