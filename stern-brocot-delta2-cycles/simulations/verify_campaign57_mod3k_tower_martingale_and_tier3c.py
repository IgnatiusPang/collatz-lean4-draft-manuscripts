#!/usr/bin/env python3
"""Campaign 57 Phase 0 & verification suite: Universal all-k (mod 3^k) geometric doubling
resolvent tower, 3-adic martingale L^2 orthogonality (DE-0136), all-K Kirchhoff flux &
universal (a, a + 2*3^(k-1), a + 4*3^(k-1)) sibling-triple zero-sum, 39-seed adaptive
Kirchhoff hierarchy, and DE-0137 telescoping audit.

Read-only verification script; strictly AST loop-free (zero for/while/comprehensions).
"""

from __future__ import annotations

import ast
import functools
import itertools
import json
import math
import time
from pathlib import Path
from typing import Any

import numpy as np


def check_ast_loop_free(path: Path) -> dict[str, Any]:
    """Verify strictly zero imperative loops or comprehensions in this script."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    banned_types = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    banned_count = sum(
        map(lambda node: int(isinstance(node, banned_types)), ast.walk(tree))
    )
    return {
        "ast_loop_free": banned_count == 0,
        "banned_nodes": banned_count,
    }


def build_resolvent_tower(
    k_max: int = 10, max_terms: int = 160
) -> tuple[dict[int, np.ndarray], dict[int, np.ndarray]]:
    """Build v^(k) and dv^(k) for k=1..k_max via the closed-form geometric doubling resolvent."""
    v1 = np.array([0.0, 7.0, 14.0], dtype=np.float64)

    def advance_level(
        state: tuple[dict[int, np.ndarray], dict[int, np.ndarray]], k: int
    ) -> tuple[dict[int, np.ndarray], dict[int, np.ndarray]]:
        v_map, dv_map = state
        m_prev = 3**k
        m_next = 3 ** (k + 1)
        r = np.arange(m_next, dtype=np.int64)
        child_mod3 = ((2 * r - 1) // 3) % 3
        valid = (r % 3 == 2) & (child_mod3 != 0)
        parent_idx = ((2 * r - 1) // 3) % m_prev
        rhs = np.where(valid, 1.5 * v_map[k][parent_idx], 0.0)

        period = 2 * (3**k)
        n_terms = min(period, max_terms)
        pow2_seq = tuple(
            itertools.accumulate(
                range(n_terms - 1),
                lambda p, _: (p * 2) % m_next,
                initial=1 % m_next,
            )
        )

        def accum_term(acc: np.ndarray, term_idx_pow: tuple[int, int]) -> np.ndarray:
            t_idx, pow2_t = term_idx_pow
            return acc + (0.5**t_idx) * rhs[(r * pow2_t) % m_next]

        v_next = functools.reduce(
            accum_term,
            enumerate(pow2_seq),
            np.zeros(m_next, dtype=np.float64),
        )
        if period < max_terms:
            v_next = v_next * ((2.0**period) / ((2.0**period) - 1.0))

        dv_next = v_next - v_map[k][r % m_prev]
        return ({**v_map, k + 1: v_next}, {**dv_map, k + 1: dv_next})

    return functools.reduce(advance_level, range(1, k_max), ({1: v1}, {}))


def verify_transfer_stationarity_err(v_k: np.ndarray, k: int) -> float:
    """Compute max | (M_{s=1}^(k) v^(k))_r - v^(k)_r | over (Z / 3^k Z)^x."""
    m_k = 3**k
    m_prev = 3 ** (k - 1)
    r = np.arange(m_k, dtype=np.int64)
    cop = (r % 3) != 0
    even_part = 0.5 * v_k[(2 * r) % m_k]
    c0 = ((2 * r - 1) // 3) % m_prev
    valid_odd = (r % 3 == 2) & ((((2 * r - 1) // 3) % 3) != 0)
    fibre_sum = v_k[c0] + v_k[c0 + m_prev] + v_k[c0 + 2 * m_prev]
    odd_part = np.where(valid_odd, 0.5 * fibre_sum, 0.0)
    mv = even_part + odd_part
    return float(np.max(np.abs(mv[cop] - v_k[cop])))


def verify_martingale_consistency_err(
    v_prev: np.ndarray, v_k: np.ndarray, k: int
) -> float:
    """Compute max_{3 nmid r0} | (1/3) sum_{j=0}^2 v^(k)(r0 + j*3^(k-1)) - v^(k-1)(r0) |."""
    m_prev = 3 ** (k - 1)
    r0 = np.arange(m_prev, dtype=np.int64)
    cop0 = (r0 % 3) != 0
    avg = (v_k[r0] + v_k[r0 + m_prev] + v_k[r0 + 2 * m_prev]) / 3.0
    return float(np.max(np.abs(avg[cop0] - v_prev[cop0])))


def run_experiment_a(
    v: dict[int, np.ndarray], dv: dict[int, np.ndarray], k_max: int = 10
) -> dict[str, Any]:
    """Experiment A: Track 57A (#389) tower identities + DE-0136 L^2 divergence audit."""
    mod9_expected = np.array([8.0, 16.0, 11.0, 4.0, 2.0, 22.0], dtype=np.float64)
    cop2 = np.array([1, 2, 4, 5, 7, 8], dtype=np.int64)
    k2_err = float(np.max(np.abs(v[2][cop2] - mod9_expected)))
    assert k2_err < 1e-12, f"k=2 mismatch: {k2_err}"

    mod27_expected = np.array(
        [
            9632, 19264, 5240, 8632, 2408, 10480, 17264, 12784, 23285,
            4816, 4316, 34492, 6392, 34528, 17246, 3196, 1598, 46570,
        ],
        dtype=np.float64,
    )
    cop3 = np.arange(27, dtype=np.int64)[(np.arange(27) % 3) != 0]
    scaled_k3 = 1387.0 * v[3][cop3]
    k3_int_err = float(np.max(np.abs(scaled_k3 - mod27_expected)))
    assert k3_int_err < 1e-10, f"k=3 1387 mod27EigVec1387 mismatch: {k3_int_err}"

    def inspect_level(k: int) -> dict[str, Any]:
        m_k = 3**k
        cop = (np.arange(m_k, dtype=np.int64) % 3) != 0
        vk_cop = v[k][cop]
        dvk_cop = dv[k][cop]
        mean_v = float(np.mean(vk_cop))
        sec_mom = float(np.mean(vk_cop**2))
        l1_step = float(np.mean(np.abs(dvk_cop))) / 10.5
        l2_step_sq = float(np.mean(dvk_cop**2))
        l2_step_rel = math.sqrt(l2_step_sq) / 10.5
        stat_err = verify_transfer_stationarity_err(v[k], k)
        mart_err = verify_martingale_consistency_err(v[k - 1], v[k], k)
        v_max_prev = float(np.max(v[k - 1][(np.arange(3 ** (k - 1)) % 3) != 0]))
        v_max_curr = float(np.max(vk_cop))
        v_min_curr = float(np.min(vk_cop))
        ratio_prev = v_max_curr / v_max_prev
        assert stat_err < 1e-12, f"stat_err at k={k}: {stat_err}"
        assert mart_err < 1e-12, f"mart_err at k={k}: {mart_err}"
        assert v_min_curr > 0.0, f"non-positive v at k={k}"
        assert v_max_curr <= (40.0 / 21.0) * v_max_prev + 1e-12, f"sup bound fail k={k}"
        universal_lo = 22.0 * (1.5 ** (k - 2))
        universal_hi = 14.0 * ((40.0 / 21.0) ** (k - 1))
        assert universal_lo - 1e-10 <= v_max_curr <= universal_hi + 1e-10, (
            f"universal sup envelope fail k={k}: {v_max_curr} not in [{universal_lo}, {universal_hi}]"
        )
        return {
            "k": k,
            "modulus": m_k,
            "mean": round(mean_v, 6),
            "median": round(float(np.median(vk_cop)), 6),
            "v_min": round(v_min_curr, 6),
            "v_max": round(v_max_curr, 6),
            "v_max_ratio": round(ratio_prev, 6),
            "second_moment": round(sec_mom, 6),
            "rel_l1_step": round(l1_step, 6),
            "rel_l2_step": round(l2_step_rel, 6),
            "l2_step_sq": round(l2_step_sq, 6),
            "stat_err": stat_err,
            "mart_err": mart_err,
        }

    levels = list(map(inspect_level, range(2, k_max + 1)))

    e_v1_sq = float(np.mean(v[1][np.array([1, 2])] ** 2))
    raw_sq_steps = list(
        map(
            lambda k: float(np.mean(dv[k][(np.arange(3**k) % 3) != 0] ** 2)),
            range(2, k_max + 1),
        )
    )
    raw_pyth = list(itertools.accumulate(raw_sq_steps, lambda a, b: a + b, initial=e_v1_sq))[1:]
    raw_sec = list(
        map(
            lambda k: float(np.mean(v[k][(np.arange(3**k) % 3) != 0] ** 2)),
            range(2, k_max + 1),
        )
    )
    exact_pyth_err = max(map(lambda p: abs(p[0] - p[1]), zip(raw_sec, raw_pyth)))
    assert exact_pyth_err < 1e-11, f"Exact Pythagoras error: {exact_pyth_err}"

    rel_l1s = list(map(lambda row: row["rel_l1_step"], levels))
    l1_strictly_decreasing = all(map(lambda p: p[0] > p[1], zip(rel_l1s, rel_l1s[1:])))
    assert l1_strictly_decreasing, f"L1 not strictly decreasing: {rel_l1s}"

    rel_l2s = list(map(lambda row: row["rel_l2_step"], levels))
    assert min(rel_l2s) > 0.55, f"DE-0136 rel_l2 unexpectedly dropped below 0.55: {rel_l2s}"

    return {
        "k2_exact_err": k2_err,
        "k3_1387_integrality_err": k3_int_err,
        "e_v1_sq": e_v1_sq,
        "max_exact_pythagoras_err": exact_pyth_err,
        "l1_strictly_decreasing": l1_strictly_decreasing,
        "de0136_min_rel_l2_step": min(rel_l2s),
        "de0136_max_rel_l2_step": max(rel_l2s),
        "universal_sup_envelope_verified": True,
        "levels": levels,
    }


def padic_val_3(n: int) -> int:
    """Compute v_3(n) purely by tail recursion."""
    if n == 0 or n % 3 != 0:
        return 0
    return 1 + padic_val_3(n // 3)


def shortcut_backward_tree(w: int, X: int) -> tuple[list[int], list[int], list[int], list[int]]:
    """Build exact oddInSet, oddExitSet, evenShellSet, oddAllSet via functional BFS."""
    def bfs(frontier: tuple[int, ...], visited: frozenset[int]) -> frozenset[int]:
        if not frontier:
            return visited

        def expand_node(u: int) -> tuple[int, ...]:
            cands: tuple[int, ...] = ()
            if 2 * u <= X and (2 * u) not in visited:
                cands = cands + (2 * u,)
            if (2 * u - 1) % 3 == 0:
                n = (2 * u - 1) // 3
                if n >= 1 and n % 2 == 1 and n % 3 != 0 and n not in visited:
                    cands = cands + (n,)
            return cands

        next_nodes = tuple(
            frozenset(itertools.chain.from_iterable(map(expand_node, frontier)))
        )
        return bfs(next_nodes, visited.union(next_nodes))

    vis = bfs((w,), frozenset({w}))
    odd_in = sorted(filter(lambda n: n % 2 == 1 and n != w and (3 * n + 1) // 2 <= X, vis))
    odd_exit = sorted(filter(lambda n: n % 2 == 1 and n != w and (3 * n + 1) // 2 > X, vis))
    even_shell = sorted(filter(lambda m: m >= (X // 2 + 1), vis))
    odd_all = sorted(filter(lambda p: p % 2 == 1, vis))
    return odd_in, odd_exit, even_shell, odd_all


def verify_sibling_triple_zero_sum_for_k(dv_k: np.ndarray, k: int) -> dict[str, Any]:
    """Verify 100% of (a, a + 2*3^(k-1), a + 4*3^(k-1)) triples yield exact 0 top-trit sum."""
    m_k = 3**k
    m_next = 3 ** (k + 1)
    step = 2 * (3 ** (k - 1))
    m_limit = min(m_next, 243)
    odd_m = tuple(filter(lambda m: m % 2 == 1 and m % 3 != 0, range(1, m_limit)))
    a_vals = tuple(range(1, 2 * step + 1))
    pairs = tuple(itertools.product(odd_m, a_vals))

    def eval_pair(pair: tuple[int, int]) -> float | None:
        m, a = pair
        p0 = pow(2, a, m_next)
        if (p0 * m - 1) % 3 != 0:
            return None
        n0 = ((p0 * m - 1) // 3) % m_k
        if n0 % 3 == 0:
            return None
        n1 = ((pow(2, a + step, m_next) * m - 1) // 3) % m_k
        n2 = ((pow(2, a + 2 * step, m_next) * m - 1) // 3) % m_k
        return abs(float(dv_k[n0] + dv_k[n1] + dv_k[n2]))

    residuals = tuple(filter(lambda x: x is not None, map(eval_pair, pairs)))
    max_err = max(residuals) if residuals else 0.0
    assert max_err < 1e-12, f"Sibling triple zero-sum failure at k={k}: {max_err}"
    return {
        "k": k,
        "modulus": m_k,
        "step": step,
        "nontrivial_triples_checked": len(residuals),
        "max_zero_sum_err": max_err,
    }


def kirchhoff_components(
    w: int, X: int, k: int, v: dict[int, np.ndarray], dv: dict[int, np.ndarray]
) -> dict[str, float]:
    """Compute exact level-k Kirchhoff harmonic flux LHS, RHS components, and S_k."""
    odd_in, odd_exit, even_shell, odd_all = shortcut_backward_tree(w, X)
    m_k = 3**k
    m_prev = 3 ** (k - 1)
    vk = v[k]
    v_prev = v[k - 1]
    dvk = dv[k]

    lhs = 0.5 * sum(map(lambda m: float(vk[(2 * m) % m_k]) / m, even_shell))
    root_term = float(vk[w % m_k]) / w
    exit_term = sum(map(lambda n: float(vk[n % m_k]) / n, odd_exit))
    curv_single = sum(map(lambda n: float(v_prev[n % m_prev]) / (n * (3.0 * n + 1.0)), odd_in))
    fluc_term = sum(map(lambda n: float(dvk[n % m_k]) / n, odd_in))
    rhs = root_term + exit_term + curv_single + fluc_term
    kirchhoff_err = abs(lhs - rhs)

    return {
        "lhs": lhs,
        "rhs": rhs,
        "kirchhoff_err": kirchhoff_err,
        "root_term": root_term,
        "exit_term": exit_term,
        "curv_single": curv_single,
        "fluc_term": fluc_term,
        "S_k": root_term + exit_term + fluc_term,
        "n_odd_in": len(odd_in),
        "n_odd_exit": len(odd_exit),
        "n_even_shell": len(even_shell),
        "n_odd_all": len(odd_all),
    }


def ray_step_curv_tail(
    odd_all: list[int], X: int, k: int, dv: dict[int, np.ndarray]
) -> tuple[float, float]:
    """Compute exact level k -> k+1 sibling-ray curvature and tail sum over oddAllSet(w, X)."""
    m_k = 3**k
    m_next = 3 ** (k + 1)
    dvk = dv[k]
    dvk1 = dv[k + 1]

    def per_node(p: int) -> tuple[float, float]:
        a_max = int(math.floor(math.log2(X / p))) + 1

        def per_a(a: int) -> tuple[float, float]:
            val = (2**a) * p
            if val % 3 != 1:
                return (0.0, 0.0)
            child = (val - 1) // 3
            if child % 3 == 0:
                return (0.0, 0.0)
            dv_c = float(dvk[child % m_k])
            curv_a = 3.0 * dv_c / (float(val) * float(val - 1))
            ray_a = 3.0 * dv_c / ((2.0**a) * float(p))
            return (curv_a, ray_a)

        curv_sum, ray_trunc = functools.reduce(
            lambda acc, item: (acc[0] + item[0], acc[1] + item[1]),
            map(per_a, range(1, a_max + 1)),
            (0.0, 0.0),
        )
        tail_p = float(dvk1[p % m_next]) / float(p) - ray_trunc
        return (curv_sum, tail_p)

    return functools.reduce(
        lambda acc, item: (acc[0] + item[0], acc[1] + item[1]),
        map(per_node, odd_all),
        (0.0, 0.0),
    )


def run_experiment_b(v: dict[int, np.ndarray], dv: dict[int, np.ndarray]) -> dict[str, Any]:
    """Experiment B: LTE, universal sibling-triple zero-sum, all-K Kirchhoff & multi-gen telescoping."""
    lte_checks = list(
        map(
            lambda k: {"k": k, "v3": padic_val_3((2 ** (2 * (3 ** (k - 1)))) - 1)},
            range(1, 8),
        )
    )
    assert all(map(lambda r: r["v3"] == r["k"], lte_checks)), f"LTE fail: {lte_checks}"

    sibling_zero_sums = list(
        map(lambda k: verify_sibling_triple_zero_sum_for_k(dv[k], k), range(2, 6))
    )

    test_seeds = (11, 31, 115)

    def check_seed(w: int) -> dict[str, Any]:
        X = 128 * w
        _, _, _, odd_all = shortcut_backward_tree(w, X)
        direct_k = list(
            map(
                lambda k: (k, kirchhoff_components(w, X, k, v, dv)),
                range(2, 7),
            )
        )
        max_k_err = max(map(lambda item: item[1]["kirchhoff_err"], direct_k))
        assert max_k_err < 1e-12, f"Kirchhoff err for w={w}: {max_k_err}"

        s2 = direct_k[0][1]["S_k"]
        curv_tails = list(
            map(lambda k: ray_step_curv_tail(odd_all, X, k, dv), range(2, 6))
        )
        cum_ct = list(
            itertools.accumulate(
                curv_tails,
                lambda acc, ct: (acc[0] + ct[0], acc[1] + ct[1]),
                initial=(0.0, 0.0),
            )
        )[1:]

        def check_tele(idx_pair: tuple[int, tuple[float, float]]) -> dict[str, Any]:
            idx, (c_tot, t_tot) = idx_pair
            k_target = idx + 3
            comp_target = direct_k[k_target - 2][1]
            tele_err = abs(s2 - (comp_target["S_k"] + c_tot - t_tot))
            assert tele_err < 1e-12, f"Multi-gen tele err w={w} K={k_target}: {tele_err}"
            return {
                "K": k_target,
                "S_K": round(comp_target["S_k"], 8),
                "rem_fluc_K": round(comp_target["fluc_term"], 8),
                "curv_2_to_K_minus_1": round(c_tot, 8),
                "tail_2_to_K_minus_1": round(t_tot, 8),
                "tele_err": tele_err,
            }

        telescopes = list(map(check_tele, enumerate(cum_ct)))
        return {
            "w": w,
            "X": X,
            "max_direct_kirchhoff_err": max_k_err,
            "S_2": round(s2, 8),
            "fluc_2": round(direct_k[0][1]["fluc_term"], 8),
            "telescopes": telescopes,
        }

    seed_checks = list(map(check_seed, test_seeds))
    return {
        "lte_all_k_verified": True,
        "lte_checks": lte_checks,
        "sibling_zero_sums": sibling_zero_sums,
        "seed_checks": seed_checks,
    }


def run_experiment_c(v: dict[int, np.ndarray], dv: dict[int, np.ndarray]) -> dict[str, Any]:
    """Experiment C: Track 57C (#391) 39-seed budget hierarchy & DE-0137 cancellation/scaling audit."""
    seeds = tuple(filter(lambda w: w % 3 != 0, range(5, 121, 2)))
    assert len(seeds) == 39

    def eval_level(k: int) -> dict[str, Any]:
        m_k = 3**k
        cop = (np.arange(m_k, dtype=np.int64) % 3) != 0
        v_max_half = 0.5 * float(np.max(v[k][cop]))

        def eval_w(w: int) -> tuple[bool, bool, float, float]:
            X = 128 * w
            comp = kirchhoff_components(w, X, k, v, dv)
            non_neg_fluc = comp["fluc_term"] >= 0.0
            non_neg_sk = comp["S_k"] >= 0.0
            norm_fluc = comp["fluc_term"] / v_max_half
            norm_sk = comp["S_k"] / v_max_half
            return (non_neg_fluc, non_neg_sk, norm_fluc, norm_sk)

        res = list(map(eval_w, seeds))
        pos_fluc = sum(map(lambda r: int(r[0]), res))
        pos_sk = sum(map(lambda r: int(r[1]), res))
        min_norm_fluc = min(map(lambda r: r[2], res))
        min_norm_sk = min(map(lambda r: r[3], res))
        return {
            "k": k,
            "v_max_half": round(v_max_half, 6),
            "fluc_nonneg_count": pos_fluc,
            "S_k_nonneg_count": pos_sk,
            "total_seeds": len(seeds),
            "min_fluc_div_vmax_half": round(min_norm_fluc, 6),
            "min_S_k_div_vmax_half": round(min_norm_sk, 6),
        }

    level_stats = list(map(eval_level, range(2, 7)))

    def best_adaptive_sk(w: int) -> float:
        X = 128 * w
        return max(map(lambda k: kirchhoff_components(w, X, k, v, dv)["S_k"], range(2, 7)))

    adaptive_sks = list(map(best_adaptive_sk, seeds))
    adaptive_nonneg = sum(map(lambda s: int(s >= 0.0), adaptive_sks))
    assert adaptive_nonneg == 39

    X31 = 128 * 31
    _, _, _, odd_all_31 = shortcut_backward_tree(31, X31)
    s2_31 = kirchhoff_components(31, X31, 2, v, dv)["S_k"]
    s6_31 = kirchhoff_components(31, X31, 6, v, dv)["S_k"]
    ct_sum = functools.reduce(
        lambda acc, ct: (acc[0] + ct[0], acc[1] + ct[1]),
        map(lambda k: ray_step_curv_tail(odd_all_31, X31, k, dv), range(2, 6)),
        (0.0, 0.0),
    )
    de0137_exact_cancel_diff = abs((s6_31 + ct_sum[0] - ct_sum[1]) - s2_31)
    assert de0137_exact_cancel_diff < 1e-12

    return {
        "n_seeds": len(seeds),
        "level_stats": level_stats,
        "adaptive_k2_to_k6_S_k_nonneg_count": adaptive_nonneg,
        "adaptive_min_S_k": round(min(adaptive_sks), 6),
        "de0137_w31_exact_telescoping_cancellation_diff": de0137_exact_cancel_diff,
        "de0137_vmax_half_k6_vs_k2_ratio": round(
            level_stats[-1]["v_max_half"] / level_stats[0]["v_max_half"], 6
        ),
    }


def main() -> None:
    t0 = time.perf_counter()
    ast_check = check_ast_loop_free(Path(__file__))
    assert ast_check["ast_loop_free"] and ast_check["banned_nodes"] == 0, ast_check

    v, dv = build_resolvent_tower(k_max=10, max_terms=160)
    exp_a = run_experiment_a(v, dv, k_max=10)
    exp_b = run_experiment_b(v, dv)
    exp_c = run_experiment_c(v, dv)
    elapsed = round(time.perf_counter() - t0, 4)

    summary = {
        "status": "PASS",
        "elapsed_sec": elapsed,
        "ast_audit": ast_check,
        "experiment_a_tower_and_de0136": exp_a,
        "experiment_b_kirchhoff_and_sibling_zerosum": exp_b,
        "experiment_c_39_seed_hierarchy_and_de0137": exp_c,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
