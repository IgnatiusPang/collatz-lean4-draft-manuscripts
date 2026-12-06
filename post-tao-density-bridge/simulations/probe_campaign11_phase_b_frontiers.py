"""Campaign 11 Phase B: Lean-Frozen Frontier Discovery Probes (3B-3, 3A-3, 3A-4).

Strictly loop-free AST (zero for/while/comprehensions). Tests:
1. Probe 3B-3 (Polylog Barrier): Empirical multi-shell multiplier sum_k max_k(|F_tot(y)| * 2^k / 2^m)
   vs target shell count #{active k} across m = 13..19 (testing O(1) vs Omega(sqrt(m))).
2. Probe 3A-3 (v_max Bounded-Halving vs Cliff-Jump Dichotomy): Max halving v_max across
   primitive 3x+c cycles (c in [-99, 99] \\ {0}, 3 not dividing c) and whether v_max <= 4
   bounds period S or admits arbitrary-S cycles.
3. Probe 3A-4 (k-Sparse Sturmian Perturbations in D | C(w)): Exact D | C(w) hits on
   Hamming-distance <= 4 (1-swap, 2-swap) perturbations of Christoffel/Sturmian words.
"""
from __future__ import annotations

import ast
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, takewhile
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


def probe_3b3_polylog_shell_multiplier() -> tuple[dict[str, object], ...]:
    """Measure sum_k (|E_good_in_k| / 2^m) * max_{y in k} (|F_tot(y)| * 2^k / 2^m) vs unweighted."""
    def check_m(cfg: tuple[int, int]) -> dict[str, object]:
        m, s_steps = cfg
        odds = tuple(range((1 << m) + 1, 1 << (m + 1), 2))
        good = tuple(
            filter(
                lambda row: tuple_c(row[2]) < 16 * (1 << sum(row[2])),
                map(lambda u: (u,) + trace_t(u, s_steps, 1), odds),
            )
        )
        y_counts = Counter(map(lambda row: row[1], good))
        by_shell: dict[int, list[int]] = defaultdict(list)
        tuple(map(lambda item: by_shell[item[0].bit_length() - 1].append(item[1]), y_counts.items()))

        # Shell mass fraction p(k) and peak fiber ratio r(k)
        # Note worst-case target density bound sums over active y via max_{y in k} F(y) * |E_k| / 2^m;
        # unweighted sum_k max_k(|F(y)| * 2^k / 2^m) measures uniform shell bound cost!
        # Also measure collision-weighted L^2 multiplier: sum_{y} (F(y) / 2^m)^2 * 2^k(y)
        l2_mult = sum(
            map(
                lambda item: ((item[1] / (1 << m)) ** 2) * (1 << (item[0].bit_length() - 1)),
                y_counts.items(),
            )
        )
        unweighted_sum = sum(
            map(
                lambda kv: max(kv[1]) * (1 << kv[0]) / (1 << m),
                by_shell.items(),
            )
        )
        return {
            "m": m,
            "s": s_steps,
            "n_shells": len(by_shell),
            "unweighted_shell_mult": round(unweighted_sum, 3),
            "l2_weighted_mult": round(l2_mult, 4),
        }

    return tuple(map(check_m, ((13, 5), (15, 6), (17, 7), (19, 8))))


def trace_syr_cycle(c_val: int, x0: int, max_steps: int = 250) -> tuple[int, ...] | None:
    state: dict[str, object] = {"x": x0, "path": [], "idx": {}, "cyc": None}

    def step(_i: int) -> bool:
        x = int(state["x"])  # type: ignore[arg-type]
        idx: dict[int, int] = state["idx"]  # type: ignore[assignment]
        path: list[int] = state["path"]  # type: ignore[assignment]
        if state["cyc"] is not None or x <= 0 or x > 10**8:
            return False
        if x in idx:
            state["cyc"] = tuple(path[idx[x] :])
            return False
        idx[x] = len(path)
        path.append(x)
        state["x"] = syr_c_step(x, c_val)[0]
        return True

    len(tuple(takewhile(bool, map(step, range(max_steps)))))
    return state["cyc"]  # type: ignore[return-value]


def probe_3a3_vmax_bounded_halving() -> dict[str, object]:
    """Check v_max = max_j v_2(3*y_j + c) across primitive 3x+c cycles."""
    c_vals = tuple(filter(lambda c: c != 1 and c % 3 != 0, range(-99, 100, 2)))

    def cycles_for_c(c_val: int) -> tuple[dict[str, int], ...]:
        found = tuple(
            filter(
                lambda cyc: cyc is not None and min(cyc) >= 3,
                map(lambda x0: trace_syr_cycle(c_val, x0), range(3, 1200, 2)),
            )
        )

        def dedup(acc: tuple[set[int], list[dict[str, int]]], cyc: tuple[int, ...] | None) -> tuple[set[int], list[dict[str, int]]]:
            assert cyc is not None
            seen, out = acc
            xm = min(cyc)
            if xm not in seen:
                seen.add(xm)
                vs = tuple(map(lambda y: v2(3 * y + c_val), cyc))
                out.append({"c": c_val, "x_min": xm, "x_max": max(cyc), "m": len(cyc), "S": sum(vs), "v_max": max(vs)})
            return acc

        return tuple(reduce(dedup, found, (set(), []))[1])

    all_cyc = reduce(lambda a, b: a + b, map(cycles_for_c, c_vals), ())
    vmax_le4 = tuple(filter(lambda rec: rec["v_max"] <= 4, all_cyc))
    max_s_le4 = max(map(lambda r: r["S"], vmax_le4), default=0)
    top_vmax4 = sorted(vmax_le4, key=lambda r: r["S"], reverse=True)[:4]
    return {
        "total_cycles": len(all_cyc),
        "count_vmax_le4": len(vmax_le4),
        "max_S_among_vmax_le4": max_s_le4,
        "top_vmax_le4": top_vmax4,
    }


def word_c(s_len: int, ones: tuple[int, ...]) -> int:
    m_len = len(ones)
    return sum(map(lambda idx: (3 ** (m_len - 1 - idx[0])) * (1 << idx[1]), enumerate(ones)))


def probe_3a4_k_sparse_sturmian() -> tuple[dict[str, object], ...]:
    """Check D | C(w) hits across Christoffel words and k-swap perturbations (swap_dist <= 2)."""
    def check_sm(sm: tuple[int, int]) -> dict[str, object]:
        s_len, m_len = sm
        d_val = (1 << s_len) - (3 ** m_len)
        # Canonical Christoffel ones positions: indices r in [0, S) where floor((r+1)*m/S) > floor(r*m/S)
        christ_ones = tuple(
            filter(lambda r: ((r + 1) * m_len) // s_len > (r * m_len) // s_len, range(s_len))
        )
        zeros_pos = tuple(filter(lambda r: r not in christ_ones, range(s_len)))
        # 1-swap: swap 1 one (except keep 0 or drop any) with 1 zero -> count m*(S-m)
        one_swaps = tuple(
            map(
                lambda p: tuple(sorted(tuple(filter(lambda x: x != p[0], christ_ones)) + (p[1],))),
                reduce(
                    lambda a, b: a + b,
                    map(lambda o: tuple(map(lambda z: (o, z), zeros_pos)), christ_ones),
                    (),
                ),
            )
        )
        # 2-swaps: pick 2 ones & 2 zeros -> C(m,2) * C(S-m, 2)
        two_ones_pairs = tuple(combinations(christ_ones, 2))
        two_zeros_pairs = tuple(combinations(zeros_pos, 2))
        two_swaps = reduce(
            lambda acc, op: acc + tuple(
                map(
                    lambda zp: tuple(sorted(tuple(filter(lambda x: x not in op, christ_ones)) + zp)),
                    two_zeros_pairs,
                )
            ),
            two_ones_pairs,
            (),
        )

        def is_div(ones: tuple[int, ...]) -> bool:
            c_val = word_c(s_len, ones)
            return c_val % d_val == 0 and c_val > 2 * d_val

        h0 = 1 if is_div(christ_ones) else 0
        h1 = sum(map(lambda o: 1 if is_div(o) else 0, one_swaps))
        h2 = sum(map(lambda o: 1 if is_div(o) else 0, two_swaps))
        return {
            "S": s_len,
            "m": m_len,
            "D": d_val,
            "christ_hits": h0,
            "1_swap_tested": len(one_swaps),
            "1_swap_hits": h1,
            "2_swap_tested": len(two_swaps),
            "2_swap_hits": h2,
        }

    return tuple(map(check_sm, ((16, 10), (19, 12), (24, 15))))


def main() -> None:
    this_file = pathlib.Path(__file__).resolve()
    res_3b3 = probe_3b3_polylog_shell_multiplier()
    res_3a3 = probe_3a3_vmax_bounded_halving()
    res_3a4 = probe_3a4_k_sparse_sturmian()
    assert_loop_free_ast(this_file)
    print(f"PROBE_3B3_POLYLOG_MULT: {res_3b3}")
    print(f"PROBE_3A3_VMAX_DICHOTOMY: {res_3a3}")
    print(f"PROBE_3A4_K_SPARSE_STURMIAN: {res_3a4}")


if __name__ == "__main__":
    main()
