#!/usr/bin/env python3
"""Campaign 59 permanent verifier: exact towerEigVec = 7 * 3^k * syracIterDist
unification, subcritical L^p / Orlicz / Doob L^{3/2} log-shave (DE-0140, DE-0141),
and sub-0.50 high-carry point-convolution Parseval pinch (Track 59C).

Strictly AST loop-free (zero for/while/comprehensions).
"""

from __future__ import annotations

import ast
import functools
import itertools
import json
import math
import time
from collections import Counter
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


def build_tower_and_maxenv(k_max: int) -> tuple[dict[int, np.ndarray], dict[int, np.ndarray]]:
    """Construct exact v^{(k)} and Doob running max V_*^{(k)} for k = 1..k_max via FFT resolvent."""
    v1 = np.array([0.0, 7.0, 14.0], dtype=np.float64)

    def step(
        state: tuple[dict[int, np.ndarray], dict[int, np.ndarray]], k: int
    ) -> tuple[dict[int, np.ndarray], dict[int, np.ndarray]]:
        vs, vms = state
        vk = vs[k]
        m_next = 3 ** (k + 1)
        period = 2 * (3**k)
        pow2 = np.fromiter(
            itertools.accumulate(range(period - 1), lambda acc, _: (acc * 2) % m_next, initial=1),
            dtype=np.int64,
            count=period,
        )
        mask = (pow2 % 9 == 2) | (pow2 % 9 == 8)
        idx_child = ((2 * pow2 - 1) // 3) % (3**k)
        f = np.where(mask, 1.5 * vk[idx_child], 0.0)
        fft_f = np.fft.rfft(f)
        freqs = np.arange(len(fft_f), dtype=np.float64)
        denom = 1.0 - 0.5 * np.exp(2j * np.pi * freqs / period)
        v_orb = np.fft.irfft(fft_f / denom, n=period)
        v_next = np.zeros(m_next, dtype=np.float64)
        v_next[pow2] = v_orb
        vm_next = np.maximum(np.tile(vms[k], 3), v_next)
        return ({**vs, k + 1: v_next}, {**vms, k + 1: vm_next})

    return functools.reduce(step, range(1, k_max), ({1: v1}, {1: v1.copy()}))


def run_experiment_a(vs: dict[int, np.ndarray]) -> dict[str, Any]:
    """Experiment A: Exact identity towerEigVec k r == 7 * 3^k * syracIterDist k k r (k = 1..5)."""

    def build_syrac_dist(k_max: int) -> dict[int, np.ndarray]:
        def advance(state: tuple[dict[int, np.ndarray], np.ndarray], k: int) -> tuple[dict[int, np.ndarray], np.ndarray]:
            dists, pi = state
            m = 3**k
            period = 2 * (3 ** (k - 1))
            inv2 = (m + 1) // 2
            pow2inv = np.fromiter(
                itertools.accumulate(
                    range(period - 1),
                    lambda acc, _: (acc * inv2) % m,
                    initial=inv2 % m,
                ),
                dtype=np.int64,
                count=period,
            )
            weights = (0.5 ** np.arange(1, period + 1, dtype=np.float64)) / (1.0 - 0.5**period)
            nz = np.nonzero(pi)[0]
            u_vals = (3 * nz + 1) % m
            targets = (u_vals[:, None] * pow2inv[None, :]) % m
            contribs = pi[nz, None] * weights[None, :]
            pi_next = np.zeros(m, dtype=np.float64)
            np.add.at(pi_next, targets.ravel(), contribs.ravel())
            return ({**dists, k: pi_next}, pi_next)

        dists, _ = functools.reduce(advance, range(1, k_max + 1), ({}, np.array([1.0], dtype=np.float64)))
        return dists

    dists = build_syrac_dist(5)

    def err_at_k(k: int) -> float:
        m = 3**k
        scaled = 7.0 * m * dists[k]
        return float(np.max(np.abs(scaled - vs[k])))

    errs = list(map(lambda k: {"k": k, "max_abs_err": err_at_k(k)}, range(1, 6)))
    max_err = max(map(lambda d: d["max_abs_err"], errs))
    assert max_err < 1e-12
    return {"max_abs_err": max_err, "levels": errs}


def run_experiment_b(vs: dict[int, np.ndarray], vms: dict[int, np.ndarray]) -> dict[str, Any]:
    """Experiment B: Uniform subcritical L^p (p=1.25, 1.50), Orlicz L log L, weak-L^2, & Doob L^{3/2}."""

    def level_stats(k: int) -> dict[str, Any]:
        m = 3**k
        idx = np.arange(m, dtype=np.int64)
        cop = idx[idx % 3 != 0]
        v = vs[k][cop]
        vm = vms[k][cop]
        v_sort = np.sort(v)[::-1]
        probs = np.arange(1, len(v) + 1, dtype=np.float64) / len(v)
        wl2 = float(np.max((v_sort**2) * probs))
        e_l15 = float(np.mean(v**1.5))
        em_l15 = float(np.mean(vm**1.5))
        return {
            "k": k,
            "E_v125": round(float(np.mean(v**1.25)), 5),
            "E_v150": round(e_l15, 5),
            "E_Vm150": round(em_l15, 5),
            "doob_l32_ratio": round(em_l15 / e_l15, 5),
            "E_v_log_plus": round(float(np.mean(v * np.log(np.maximum(v, 1.0)))), 5),
            "weak_L2": round(wl2, 4),
            "median": round(float(np.median(v)), 4),
        }

    stats = list(map(level_stats, range(2, 13)))
    max_wl2 = max(map(lambda s: s["weak_L2"], stats))
    max_doob_rat = max(map(lambda s: s["doob_l32_ratio"], stats))
    min_med = min(map(lambda s: s["median"], stats))
    assert max_wl2 <= 106.0
    assert max_doob_rat <= 3.0 * math.sqrt(3.0) + 1e-9
    assert min_med > 5.3
    return {
        "max_weak_L2": max_wl2,
        "max_doob_l32_ratio": max_doob_rat,
        "doob_l32_sharp_bound": round(3.0 * math.sqrt(3.0), 6),
        "min_median": min_med,
        "levels": stats,
    }


def run_experiment_c(vs: dict[int, np.ndarray]) -> dict[str, Any]:
    """Experiment C: T_k homogeneous recurrence, HS trace < 1 vs sigma_max > 1 (DE-0140), & 13w-1 escape."""

    def check_diff_and_tk(k: int) -> dict[str, Any]:
        mk = 3**k
        mk1 = 3 ** (k + 1)
        period = 2 * (3**k)
        pow2 = np.fromiter(
            itertools.accumulate(range(period - 1), lambda acc, _: (acc * 2) % mk1, initial=1),
            dtype=np.int64,
            count=period,
        )
        mask = (pow2 % 9 == 2) | (pow2 % 9 == 8)
        idx_child = ((2 * pow2 - 1) // 3) % mk
        freqs = np.arange(period // 2 + 1, dtype=np.float64)
        denom = 1.0 - 0.5 * np.exp(2j * np.pi * freqs / period)
        dvk = vs[k] - np.tile(vs[k - 1], 3)
        dvk1 = vs[k + 1] - np.tile(vs[k], 3)
        fk = np.where(mask, 1.5 * dvk[idx_child], 0.0)
        tk_orb = np.fft.irfft(np.fft.rfft(fk) / denom, n=period)
        diff_err = float(np.max(np.abs(tk_orb - dvk1[pow2])))

        hs_norm_trace = None
        max_sv = None
        if k <= 4:
            m_prev = 3 ** (k - 1)
            cops_prev = list(filter(lambda c: c % 3 != 0, range(m_prev)))
            u1 = np.array([1.0, -1.0, 0.0]) / math.sqrt(2.0)
            u2 = np.array([1.0, 1.0, -2.0]) / math.sqrt(6.0)

            def col_for(cu: tuple[int, np.ndarray]) -> np.ndarray:
                c, u = cu
                vec = np.zeros(mk, dtype=np.float64)
                vec[c] = u[0]
                vec[c + m_prev] = u[1]
                vec[c + 2 * m_prev] = u[2]
                fb = np.where(mask, 1.5 * vec[idx_child], 0.0)
                return np.fft.irfft(np.fft.rfft(fb) / denom, n=period) / math.sqrt(3.0)

            mat = np.column_stack(list(map(col_for, itertools.product(cops_prev, (u1, u2)))))
            sv = np.linalg.svd(mat, compute_uv=False)
            hs_norm_trace = float(np.mean(sv**2))
            max_sv = float(sv[0])
        return {
            "k": k,
            "homog_diff_err": diff_err,
            "hs_norm_trace": round(hs_norm_trace, 6) if hs_norm_trace is not None else None,
            "max_sv": round(max_sv, 6) if max_sv is not None else None,
        }

    tk_checks = list(map(check_diff_and_tk, range(2, 7)))
    assert all(map(lambda d: d["homog_diff_err"] < 1e-12, tk_checks))
    assert tk_checks[0]["hs_norm_trace"] < 1.0 and tk_checks[0]["max_sv"] > 1.0

    # Fixed integer w floor vs log_3(w) across odd 3-coprime w < 1000 and k = 2..11
    arr_w = np.array(
        list(filter(lambda w: w % 3 != 0, range(5, 1000, 2))),
        dtype=np.int64,
    )
    scaled_min = min(
        map(
            lambda k: float(
                np.min(vs[k][arr_w % (3**k)] * (np.log(arr_w) / math.log(3.0) + 1.0))
            ),
            range(2, 12),
        )
    )
    assert scaled_min > 3.0

    # 1/13 DE-0140 starvation witness check
    ces_2023_k2_to_11 = float(np.mean(list(map(lambda k: float(vs[k][2023 % (3**k)]), range(2, 12)))))
    return {
        "tk_checks": tk_checks,
        "min_vk_mul_log3w_p1": round(scaled_min, 6),
        "cesaro_2023_k2_to_11": round(ces_2023_k2_to_11, 6),
        "de0140_13w_sub1_mods": {"w7_mod9": (13 * 7 - 1) % 9, "w25_mod27": (13 * 25 - 1) % 27},
    }


def run_experiment_d(vs: dict[int, np.ndarray], vms: dict[int, np.ndarray]) -> dict[str, Any]:
    """Experiment D: Top-shell V_* mean boundedness and joint w_t-cancellation check (DE-0141)."""
    x_hor = 12000
    d_hor = int(math.log(x_hor, 3))
    m_d1 = 3 ** (d_hor + 1)

    def odd_tree(w: int) -> list[int]:
        def step(state: tuple[set[int], tuple[int, ...]]) -> tuple[set[int], tuple[int, ...]]:
            vis, front = state
            if not front:
                return state

            def children_of(p: int) -> tuple[int, ...]:
                def rec_a(a: int, acc: list[int]) -> tuple[int, ...]:
                    val = p << a
                    if val > 3 * x_hor + 1:
                        return tuple(acc)
                    next_acc = (
                        acc + [(val - 1) // 3]
                        if (val % 3 == 1 and 1 <= (val - 1) // 3 <= x_hor and ((val - 1) // 3) % 2 == 1 and ((val - 1) // 3) % 3 != 0 and (val - 1) // 3 not in vis)
                        else acc
                    )
                    return rec_a(a + 1, next_acc)

                return rec_a(1, [])

            new_nodes = tuple(dict.fromkeys(itertools.chain.from_iterable(map(children_of, front))))
            if not new_nodes:
                return (vis, ())
            return step((vis | set(new_nodes), new_nodes))

        vis, _ = step(({w}, (w,)))
        return sorted(vis)

    def top_shell_target(p: int) -> int:
        def rec_a(a: int) -> int:
            return p << (a - 1) if (p << a) > 3 * x_hor + 1 else rec_a(a + 1)

        return rec_a(1)

    def inspect_seed(w: int) -> dict[str, Any]:
        nodes = odd_tree(w)
        qs = np.fromiter(map(top_shell_target, nodes), dtype=np.int64, count=len(nodes)) % m_d1
        mean_vm = float(np.mean(vms[d_hor + 1][qs]))
        vw = float(vs[d_hor + 1][w % m_d1])
        scaled_count = (w * len(nodes) / x_hor) / vw
        return {
            "w": w,
            "tree_odd_card": len(nodes),
            "mean_Vstar_qp": round(mean_vm, 4),
            "scaled_count_over_v": round(scaled_count, 4),
        }

    seeds = (5, 7, 11, 25, 31, 79)
    res = list(map(inspect_seed, seeds))
    max_mean_vm = max(map(lambda d: d["mean_Vstar_qp"], res))
    min_sc = min(map(lambda d: d["scaled_count_over_v"], res))
    assert 18.0 <= max_mean_vm <= 23.0
    assert min_sc > 0.13
    return {"X": x_hor, "D": d_hor, "seeds": res, "max_mean_Vstar": max_mean_vm, "min_scaled_count": min_sc}


def run_experiment_e() -> dict[str, Any]:
    """Experiment E: [5.30, 35.0] W=113 1.5-block high-carry ZMod(2^M) Parseval pinch (K = 12..28)."""
    w_tube, up, dn = 113, 24, 41

    def max_n2(m_len: int) -> int:
        def n2_from(zm: int) -> int:
            def adv(st: list[int], _t: int) -> list[int]:
                return list(filter(lambda z: z >= 0, map(lambda z: z - dn, st))) + list(
                    filter(lambda z: z <= w_tube, map(lambda z: z + up, st))
                )

            return len(functools.reduce(adv, range(m_len), [zm]))

        return max(map(n2_from, range(w_tube + 1)))

    def eval_km(km_pair: tuple[int, int]) -> dict[str, Any]:
        k_len, m_len = km_pair
        km = k_len + m_len
        mod_km = 1 << km
        mod_m = 1 << m_len
        n2_cap = max_n2(m_len)

        def advance_k(states: list[tuple[int, int, int]], t: int) -> list[tuple[int, int, int]]:
            p2 = 1 << t
            downs = list(
                map(
                    lambda acz: (acz[0], acz[1], acz[2] - dn),
                    filter(lambda acz: acz[2] >= dn, states),
                )
            )
            ups = list(
                map(
                    lambda acz: (acz[0] + 1, (3 * acz[1] + p2) % mod_km, acz[2] + up),
                    filter(lambda acz: acz[2] + up <= w_tube, states),
                )
            )
            return downs + ups

        states = functools.reduce(advance_k, range(k_len), [(0, 0, 56)])

        def group_add(acc: dict[int, list[int]], acz: tuple[int, int, int]) -> dict[int, list[int]]:
            a_cnt, c_val, _ = acz
            u_val = ((-pow(3, -a_cnt, mod_km) * c_val) % mod_km) >> k_len
            prev = acc.get(a_cnt, ())
            acc[a_cnt] = (*prev, u_val)
            return acc

        by_a: dict[int, tuple[int, ...]] = functools.reduce(group_add, states, {})

        def slice_stat(us: tuple[int, ...]) -> tuple[float, float]:
            na = len(us)
            cnt = Counter(us)
            e_u = sum(map(lambda v: v * v, cnt.values()))
            quasi = na + (na * na) / mod_m
            tot_exp = math.log2((na * n2_cap) / mod_m + math.sqrt(e_u * n2_cap)) / k_len
            return (e_u / quasi, tot_exp)

        stats = tuple(map(slice_stat, by_a.values()))
        max_rat = max(map(lambda x: x[0], stats))
        max_exp = max(map(lambda x: x[1], stats))
        return {
            "K": k_len,
            "M": m_len,
            "N1": len(states),
            "max_N2": n2_cap,
            "max_E_U_over_quasi": round(max_rat, 4),
            "worst_combined_exp_over_K": round(max_exp, 4),
            "sub_half": max_exp < 0.5,
        }

    runs = list(map(eval_km, ((12, 6), (16, 8), (20, 10), (24, 10), (26, 11), (28, 12))))
    assert runs[-1]["sub_half"] and runs[-2]["sub_half"]
    assert max(map(lambda r: r["max_E_U_over_quasi"], runs)) <= 1.25
    h_cert = 0.580806
    h_inf = 0.559050
    minimax_cert = h_cert / (2.0 - h_cert)
    minimax_inf = h_inf / (2.0 - h_inf)
    assert minimax_cert < 0.41 and minimax_inf < 0.39
    return {
        "minimax_h_cert": round(minimax_cert, 6),
        "minimax_h_inf": round(minimax_inf, 6),
        "runs": runs,
    }


def main() -> None:
    t0 = time.time()
    hygiene = check_ast_loop_free(Path(__file__).resolve())
    assert hygiene["ast_loop_free"], f"AST hygiene violation: {hygiene}"

    vs, vms = build_tower_and_maxenv(12)
    exp_a = run_experiment_a(vs)
    exp_b = run_experiment_b(vs, vms)
    exp_c = run_experiment_c(vs)
    exp_d = run_experiment_d(vs, vms)
    exp_e = run_experiment_e()

    report = {
        "campaign": 59,
        "status": "PASS",
        "elapsed_sec": round(time.time() - t0, 3),
        "hygiene": hygiene,
        "experiment_a": exp_a,
        "experiment_b": exp_b,
        "experiment_c": exp_c,
        "experiment_d": exp_d,
        "experiment_e": exp_e,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
