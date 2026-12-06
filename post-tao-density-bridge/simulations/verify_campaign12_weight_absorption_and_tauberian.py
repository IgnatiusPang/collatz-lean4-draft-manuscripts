"""Campaign 12 Track 12B & Phase C: Loop-free verification of DE-0036/DE-0037,
Probe 3B-dyn, multi-window dynamical Tauberian bounds, and linear stopping-time constants.
"""
from __future__ import annotations

import ast
from collections import Counter
from functools import reduce
from itertools import takewhile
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


def syr_step(x: int) -> tuple[int, int]:
    val = 3 * x + 1
    kv = v2(val)
    return val >> kv, kv


def syr_min_within(u: int, steps_budget: int) -> int:
    def step(acc: tuple[int, int], _i: int) -> tuple[int, int]:
        x, mn = acc
        if x <= 1:
            return (1, 1)
        nx, _ = syr_step(x)
        return (nx, nx if nx < mn else mn)

    return reduce(step, range(steps_budget), (u, u))[1]


def verify_de0036_comp_clumping() -> tuple[dict[str, object], ...]:
    """DE-0036: Comp(s, 2s) with R < 16 mod 3^s exhibits max/avg climbing ~ sqrt(s)."""
    def check_s(s: int) -> dict[str, object]:
        target_sum = 2 * s
        mod3 = 3 ** s
        cap = 16 << target_sum
        counts: Counter[int] = Counter()
        total_good = [0]

        def dfs(idx: int, sm: int, cv: int) -> None:
            if idx == s:
                if cv < cap:
                    counts[cv % mod3] += 1
                    total_good[0] += 1
                return
            max_k = target_sum - sm - (s - 1 - idx)
            tuple(map(lambda kv: dfs(idx + 1, sm + kv, 3 * cv + (1 << sm)), range(1, max_k + 1)))

        dfs(0, 0, 0)
        mx = max(counts.values())
        avg = total_good[0] / (2 * (3 ** (s - 1)))
        ratio_43 = mx / ((4 / 3) ** s)
        max_over_avg = mx / avg
        assert ratio_43 >= 1.33, f"Unexpectedly small clumping at s={s}: {ratio_43}"
        return {
            "s": s,
            "good": total_good[0],
            "max_hit": mx,
            "ratio_4_3": round(ratio_43, 4),
            "max_over_avg": round(max_over_avg, 3),
        }

    return tuple(map(check_s, (5, 6, 7, 8, 9)))


def verify_probe_3b_dyn() -> tuple[dict[str, object], ...]:
    """Probe 3B-dyn: On dynamically-invariant Collatz tails E(m; T), C0_emp < 1."""
    def check_m(m: int) -> dict[str, object]:
        s_steps = (10 * m) // 22
        t_tot = 2 * m
        m0_val = 1 << (m // 3)
        odds_m = tuple(range((1 << m) + 1, 1 << (m + 1), 2))
        exc_m = sum(map(lambda u: 1 if syr_min_within(u, t_tot) > m0_val else 0, odds_m))
        shell_hits = Counter(
            map(
                lambda u: reduce(lambda x, _: syr_step(x)[0], range(s_steps), u).bit_length() - 1,
                odds_m,
            )
        )
        delta_m = exc_m / len(odds_m)

        def eval_k(item: tuple[int, int]) -> tuple[float, float]:
            k, cnt = item
            pk = cnt / len(odds_m)
            odds_k = range((1 << k) + 1, 1 << (k + 1), 2)
            dk = sum(map(lambda y: 1 if syr_min_within(y, t_tot - s_steps) > m0_val else 0, odds_k)) / (
                1 << (k - 1)
            )
            return pk * dk, dk

        terms = tuple(map(eval_k, filter(lambda kv: 1 <= kv[0] <= m + 4, shell_hits.items())))
        conv_rhs = sum(map(lambda t: t[0], terms))
        unweighted_rhs = sum(map(lambda t: t[1], terms))
        c0_emp = delta_m / conv_rhs
        assert c0_emp < 1.0, f"Expected C0_emp < 1 at m={m}, got {c0_emp}"
        assert unweighted_rhs > 6.0, f"Expected unweighted sum > 6 at m={m}, got {unweighted_rhs}"
        return {
            "m": m,
            "s": s_steps,
            "delta_m": round(delta_m, 5),
            "conv_rhs": round(conv_rhs, 5),
            "C0_emp": round(c0_emp, 4),
            "unweighted_sum": round(unweighted_rhs, 4),
        }

    return tuple(map(check_m, (14, 16, 18)))


def verify_probe_12b3_de0037() -> tuple[dict[str, object], ...]:
    """Phase C Probe 12B-3 (DE-0037): Outlier S1=s1 branch stays clumped after leg 2."""
    def check_m(m: int) -> dict[str, object]:
        s1 = m // 4
        s2 = m // 4
        odds_m = tuple(range((1 << m) + 1, 1 << (m + 1), 2))

        def walk_s1(u: int) -> tuple[int, int]:
            return reduce(
                lambda acc, _: (lambda nx, kv: (nx, acc[1] + kv))(*syr_step(acc[0])),
                range(s1),
                (u, 0),
            )

        out_seeds = tuple(filter(lambda p: p[1] == s1, map(walk_s1, odds_m)))
        p1 = len(out_seeds) / len(odds_m)

        def walk_s2(y: int) -> tuple[int, int, int]:
            return reduce(
                lambda acc, _: (
                    lambda ny, kv: (ny, acc[1] * 3 + (1 << acc[2]), acc[2] + kv)
                )(*syr_step(acc[0])),
                range(s2),
                (y, 0, 0),
            )

        z_good = tuple(
            map(
                lambda tr: tr[0],
                filter(
                    lambda tr: tr[1] < (16 << tr[2]),
                    map(lambda p: walk_s2(p[0]), out_seeds),
                ),
            )
        )
        z_counts = Counter(z_good)
        max_ratio = max(
            map(
                lambda item: ((item[1] / len(odds_m)) * (1 << (item[0].bit_length() - 1))) / p1,
                z_counts.items(),
            )
        )
        assert max_ratio >= 64.0, f"Expected outlier blowup >= 64 at m={m}, got {max_ratio}"
        return {"m": m, "s1": s1, "s2": s2, "n_out": len(out_seeds), "max_cond_ratio": round(max_ratio, 2)}

    return tuple(map(check_m, (12, 14, 16)))


def verify_lean_arithmetic_constants() -> dict[str, object]:
    # 1. Stopping-time constant: a + (K - a) + 9*(K - a) <= 10*K + 10
    stop_ok = all(
        map(
            lambda K: all(map(lambda a: a + 10 * (K - a) <= 10 * K + 10, range(K + 1))),
            range(0, 60),
        )
    )
    assert stop_ok
    # 2. (16 * (v + 2))^2 <= 2^v for 20 <= v <= 45
    sqrt_ok = all(map(lambda v: (16 * (v + 2)) ** 2 <= (1 << v), range(20, 46)))
    assert sqrt_ok
    # 3. Step-confinement bound: 2^(S2 - S1) <= 6 * 3^ds and |S_i - 2*s_i| <= B => ds <= 5*B + 25
    # Since 3^ds <= 2^(8 * (ds // 5) + 7), 6 * 3^ds < 2^(8 * (ds // 5) + 10)
    pow3_ok = all(
        map(
            lambda ds: 6 * (3 ** ds) < (1 << (8 * (ds // 5) + 10)),
            range(0, 80),
        )
    )
    assert pow3_ok
    return {"stop_ok": stop_ok, "sqrt_ok": sqrt_ok, "pow3_confinement_ok": pow3_ok}


def main() -> None:
    this_file = pathlib.Path(__file__).resolve()
    de36 = verify_de0036_comp_clumping()
    probe_dyn = verify_probe_3b_dyn()
    de37 = verify_probe_12b3_de0037()
    consts = verify_lean_arithmetic_constants()
    assert_loop_free_ast(this_file)
    print(f"DE0036_COMP_CLUMPING: {de36}")
    print(f"PROBE_3B_DYN_INVARIANT: {probe_dyn}")
    print(f"PROBE_12B3_DE0037: {de37}")
    print(f"CAMPAIGN12B_CONSTANTS_OK: {consts}")
    print("VERIFY_CAMPAIGN12_WEIGHT_ABSORPTION_AND_TAUBERIAN_OK")


if __name__ == "__main__":
    main()
