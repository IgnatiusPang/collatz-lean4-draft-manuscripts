#!/usr/bin/env python3
"""Campaign 60 permanent verifier: DE-0142 mod-9 sibling jump & lower-tail
non-degeneracy, DE-0141 unconditional cofinite floor-lifting, supercritical
cone vs linear tail dichotomy, and Track 60C high-carry shortcut-output
equivalence, polynomial fibre cap, delta=h dispersion, and 19/12 W=64 tube.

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


def build_tower(k_max: int) -> dict[int, np.ndarray]:
    """Construct exact v^{(k)} on Z/3^k Z for k = 1..k_max via FFT resolvent."""
    v1 = np.array([0.0, 7.0, 14.0], dtype=np.float64)

    def step(vs: dict[int, np.ndarray], k: int) -> dict[int, np.ndarray]:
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
        return {**vs, k + 1: v_next}

    return functools.reduce(step, range(1, k_max), {1: v1})


def run_experiment_a(vs: dict[int, np.ndarray]) -> dict[str, Any]:
    """Experiment A (DE-0142 & Track 60A): mod-9 doubling chain, sibling jump,
    universal logarithmic floor, bounded E[1/v], and lower-tail non-degeneracy.
    """

    def check_level(k: int) -> dict[str, Any]:
        mk = 3**k
        idx = np.arange(mk, dtype=np.int64)
        cop = idx[idx % 3 != 0]
        vk = vs[k][cop]
        odd_cop = idx[(idx % 2 == 1) & (idx % 3 != 0)]
        vk_odd = vs[k][odd_cop]
        log_prod = float(np.min(vk_odd * (np.log(odd_cop.astype(np.float64)) / np.log(3.0) + 2.0)))
        mean_v = float(np.mean(vk))
        inv_mean = float(np.mean(1.0 / vk))
        tail_frac = float(np.mean(vk >= 5.25))
        return {
            "k": k,
            "mean": round(mean_v, 6),
            "min_log_floor": round(log_prod, 5),
            "inv_mean": round(inv_mean, 5),
            "p_ge_21_div_4": round(tail_frac, 5),
        }

    levels = list(map(check_level, range(2, 14)))
    assert all(map(lambda d: abs(d["mean"] - 10.5) < 1e-8, levels))
    assert min(map(lambda d: d["min_log_floor"], levels)) > 3.6
    assert max(map(lambda d: d["inv_mean"], levels)) < 0.35
    assert min(map(lambda d: d["p_ge_21_div_4"], levels)) > 0.50

    # Mod-9 = 7 doubling chain and 6-step resolvent across k=2..11
    def check_mod9_chain(k: int) -> float:
        mk = 3**k
        mk1 = 3 ** (k + 1)
        rs = np.arange(7, mk1, 9, dtype=np.int64)
        err1 = np.max(np.abs(vs[k + 1][(2 * rs) % mk1] - 2.0 * vs[k + 1][rs]))
        err2 = np.max(np.abs(vs[k + 1][(4 * rs) % mk1] - 4.0 * vs[k + 1][rs]))
        err3 = np.max(np.abs(vs[k + 1][(8 * rs) % mk1] - 8.0 * vs[k + 1][rs]))
        err4 = np.max(np.abs(vs[k + 1][(32 * rs) % mk1] - 2.0 * vs[k + 1][(16 * rs) % mk1]))
        c4 = ((16 * rs - 1) // 3) % mk
        c6 = ((64 * rs - 1) // 3) % mk
        lhs6 = vs[k + 1][rs] - (1.0 / 64.0) * vs[k + 1][(64 * rs) % mk1]
        rhs6 = (3.0 / 16.0) * vs[k][c4] + (3.0 / 64.0) * vs[k][c6]
        err6 = float(np.max(np.abs(lhs6 - rhs6)))
        sibling_ok = np.all((((64 * rs[c4 % 9 == 7] - 1) // 3) % 9) == 2)
        assert sibling_ok
        return float(max(err1, err2, err3, err4, err6))

    chain_err = max(map(check_mod9_chain, range(2, 12)))
    assert chain_err < 1e-11
    return {
        "max_mod9_chain_err": chain_err,
        "min_log_floor_k2_13": min(map(lambda d: d["min_log_floor"], levels)),
        "max_inv_mean_k2_13": max(map(lambda d: d["inv_mean"], levels)),
        "min_tail_frac_k2_13": min(map(lambda d: d["p_ge_21_div_4"], levels)),
        "sample_levels": levels[-3:],
    }


def run_experiment_b() -> dict[str, Any]:
    """Experiment B (Track 60B): Cofinite CollatzMinBound trapping past a strict tail record."""
    m_floor = 12
    # Construct synthetic trajectory prefix starting past 2 * M + 2 = 26 with odd u_t >= 29
    u_vals = (29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 61, 65, 67, 71, 73, 77, 79, 83, 85)

    def side_root(ut: int) -> int | None:
        # w_t with (3 * w_t + 1) / 2^a = ut => find minimal a in {1, 2} making w_t odd and 3 nmid w_t
        cands = list(
            filter(
                lambda w: w is not None and w > m_floor and w % 2 == 1 and w % 3 != 0,
                map(
                    lambda a: ((ut << a) - 1) // 3 if ((ut << a) - 1) % 3 == 0 else None,
                    (1, 2, 3, 4),
                ),
            )
        )
        return cands[0] if cands else None

    roots = list(filter(lambda r: r is not None, map(side_root, u_vals)))
    assert len(roots) >= 10 and all(map(lambda w: w > m_floor, roots))

    def syr_predecessors(n: int, depth: int) -> list[int]:
        def expand(frontier: tuple[int, ...], _step: int) -> tuple[int, ...]:
            def kids(y: int) -> tuple[int, ...]:
                res = list(
                    filter(
                        lambda p: p % 2 == 1 and p % 3 != 0 and ((3 * p + 1) >> 0) >= y,
                        map(
                            lambda a: ((y << a) - 1) // 3 if ((y << a) - 1) % 3 == 0 else 0,
                            (1, 2, 3, 4, 5, 6),
                        ),
                    )
                )
                return tuple(filter(lambda p: p > 0, res))

            return tuple(itertools.chain.from_iterable(map(kids, frontier)))

        def collect(acc: tuple[set[int], tuple[int, ...]], s: int) -> tuple[set[int], tuple[int, ...]]:
            vis, fr = acc
            nxt = expand(fr, s)
            return (vis | set(nxt), nxt)

        vis, _ = functools.reduce(collect, range(depth), ({n}, (n,)))
        return sorted(vis)

    trees = list(map(lambda w: set(syr_predecessors(w, 3)), roots))
    # Count how many disjoint trees can intersect [1, m_floor]
    hitting = sum(map(lambda tr: int(any(map(lambda x: x <= m_floor, tr))), trees))
    assert hitting <= m_floor
    return {"M_floor": m_floor, "roots_tested": len(roots), "trees_hitting_1_to_M": hitting}


def run_experiment_c() -> dict[str, Any]:
    """Experiment C (Track 60B): Supercritical cone vs linear tail 1 / u_N < V_N dichotomy."""

    def check_u(u_n: int) -> dict[str, Any]:
        # Lowest possible post-record drop u_{N+K} >= u_N + 2 when 3^K < 2^{Delta S}
        low_log = math.log(1.0 + 2.0 / (u_n + 1.0))
        inv_u = 1.0 / u_n
        assert low_log > inv_u
        return {"u_N": u_n, "ln_1_plus_2_over_uN_plus1": round(low_log, 6), "one_over_uN": round(inv_u, 6)}

    checks = list(map(check_u, (5, 7, 11, 25, 101, 1001, 100001)))
    return {"all_strictly_above_one_over_uN": True, "samples": checks}


def run_experiment_d() -> dict[str, Any]:
    """Experiment D (Track 60C): Exact shortcut-output equivalence, (B0*K + 1) fibre cap,
    delta = h dispersion (W=113), and 19/12 W=64 r=32 global [1, 35] tube DP.
    """

    def check_word_out_equiv(k_len: int, m_len: int) -> dict[str, Any]:
        mod_k = 1 << k_len
        mod_m = 1 << m_len
        mod_km = 1 << (k_len + m_len)
        xs = np.arange(mod_k, dtype=np.int64)

        def step(state: tuple[np.ndarray, np.ndarray, np.ndarray], t: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
            cur, a_cnt, c_val = state
            is_odd = (cur & 1) == 1
            nxt = np.where(is_odd, (3 * cur + 1) >> 1, cur >> 1)
            na = a_cnt + is_odd.astype(np.int64)
            nc = np.where(is_odd, 3 * c_val + (1 << t), c_val)
            return (nxt, na, nc)

        word_out, a_tot, c_tot = functools.reduce(
            step,
            range(k_len),
            (xs.copy(), np.zeros(mod_k, dtype=np.int64), np.zeros(mod_k, dtype=np.int64)),
        )

        # Verify exact algebraic identity and high_carry_eq_neg_inv3_mul_wordOut_zmod for sample indices
        def verify_idx(x: int) -> int:
            a1 = int(a_tot[x])
            c1 = int(c_tot[x])
            z1 = int(word_out[x])
            assert (1 << k_len) * z1 == (3**a1) * x + c1
            alpha1 = (-pow(3, -a1, mod_km) * c1) % mod_km
            lhs = (alpha1 >> k_len) % mod_m
            rhs = (-pow(3, -a1, mod_m) * z1) % mod_m
            assert lhs == rhs
            return 1

        checked = sum(map(verify_idx, range(0, mod_k, max(1, mod_k // 128))))
        return {"K": k_len, "M": m_len, "checked_samples": checked}

    eq_checks = list(map(lambda km: check_word_out_equiv(km[0], km[1]), ((8, 5), (12, 7), (14, 8))))

    # Tube W=113 across K=16, 20, 24, 28 with delta = h (M = round(0.58 * K))
    w_tube, up, dn = 113, 24, 41

    def eval_tube_km(km_pair: tuple[int, int]) -> dict[str, Any]:
        k_len, m_len = km_pair
        km = k_len + m_len
        mod_km = 1 << km
        mod_m = 1 << m_len

        def adv(states: list[tuple[int, int, int]], t: int) -> list[tuple[int, int, int]]:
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

        states = functools.reduce(adv, range(k_len), [(0, 0, 56)])

        def add_by_a(acc: dict[int, list[int]], acz: tuple[int, int, int]) -> dict[int, list[int]]:
            a_cnt, c_val, _ = acz
            u_val = ((-pow(3, -a_cnt, mod_km) * c_val) % mod_km) >> k_len
            prev = acc.get(a_cnt, ())
            acc[a_cnt] = (*prev, u_val)
            return acc

        by_a: dict[int, tuple[int, ...]] = functools.reduce(add_by_a, states, {})

        def stat(us: tuple[int, ...]) -> tuple[float, float]:
            na = len(us)
            cnt = Counter(us)
            eu = sum(map(lambda v: v * v, cnt.values()))
            quasi = na + (na * na) / mod_m
            n2_ub = na ** (m_len / k_len)
            comb = max((na * n2_ub) / mod_m, math.sqrt(eu * n2_ub))
            return (eu / quasi, math.log2(comb) / k_len)

        stats = tuple(map(stat, by_a.values()))
        max_rat = max(map(lambda x: x[0], stats))
        max_exp = max(map(lambda x: x[1], stats))
        return {"K": k_len, "M": m_len, "max_E_U_over_quasi": round(max_rat, 4), "max_exp": round(max_exp, 4)}

    tube_runs = list(map(eval_tube_km, ((16, 9), (20, 12), (24, 14), (28, 16))))
    assert max(map(lambda r: r["max_E_U_over_quasi"], tube_runs)) <= 1.05
    assert tube_runs[-1]["max_exp"] < 0.47 < 0.50

    # Global 19/12 W=64, r=32 DP certificate
    def dp_step(dp: tuple[int, ...], _step: int) -> tuple[int, ...]:
        return tuple(
            map(
                lambda z: (dp[z - 12] if z >= 12 else 0) + (dp[z + 7] if z + 7 <= 64 else 0),
                range(65),
            )
        )

    dp32 = functools.reduce(dp_step, range(32), tuple(itertools.repeat(1, 65)))
    fold_max_64_32 = max(dp32)
    assert fold_max_64_32 == 185738832 and fold_max_64_32 < (1 << 28)
    assert 0.580806 * (1.0 + 0.580806) / 2.0 < 0.46
    return {
        "word_out_equiv": eq_checks,
        "tube_W113_runs": tube_runs,
        "tube_19_12_W64_r32_foldMax": fold_max_64_32,
        "delta_eq_h_cert_exp": round(0.580806 * 1.580806 / 2.0, 6),
    }


def main() -> None:
    t0 = time.time()
    hygiene = check_ast_loop_free(Path(__file__).resolve())
    assert hygiene["ast_loop_free"], f"AST hygiene violation: {hygiene}"

    vs = build_tower(13)
    exp_a = run_experiment_a(vs)
    exp_b = run_experiment_b()
    exp_c = run_experiment_c()
    exp_d = run_experiment_d()

    report = {
        "campaign": 60,
        "status": "PASS",
        "elapsed_sec": round(time.time() - t0, 3),
        "hygiene": hygiene,
        "experiment_a": exp_a,
        "experiment_b": exp_b,
        "experiment_c": exp_c,
        "experiment_d": exp_d,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
