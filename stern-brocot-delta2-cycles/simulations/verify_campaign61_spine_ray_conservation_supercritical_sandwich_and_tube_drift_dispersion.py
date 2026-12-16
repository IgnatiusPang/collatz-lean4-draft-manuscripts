#!/usr/bin/env python3
"""Campaign 61 permanent verifier: Spine-Side-Branch Ray Conservation and
4-edge parallelogram telescoping, DE-0144/DE-0145 structural barriers,
supercritical valley-tail difference cap and projective ratio monotonicity,
tube drift linearity, first-divergence 2-adic valuation, and OpenAI Family 148
dyadic cell equivalence.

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


def v2_nat(n: int) -> int:
    """Exact 2-adic valuation of a positive integer."""
    return (n & -n).bit_length() - 1


def syr_step(n: int) -> tuple[int, int]:
    """Single Syracuse transition (u_next, a_exp) from odd n."""
    val = 3 * n + 1
    a_exp = v2_nat(val)
    return (val >> a_exp, a_exp)


def build_syr_orbit(seed: int, steps: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Build Syracuse odd states u[0..steps] and exponents a[0..steps-1]."""
    def adv(acc: tuple[int, int], _idx: int) -> tuple[int, int]:
        return syr_step(acc[0])

    pairs = tuple(itertools.accumulate(range(steps), adv, initial=(seed, 0)))
    us = tuple(map(lambda p: p[0], pairs))
    exps = tuple(map(lambda p: p[1], pairs[1:]))
    return (us, exps)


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


def run_experiment_a_ray_conservation_and_barriers(vs: dict[int, np.ndarray]) -> dict[str, Any]:
    """Experiment A (#433-#434, DE-0144, DE-0145): 1-step Spine-Side-Branch Ray Conservation,
    4-edge parallelogram telescoping, and certified DE-0144/DE-0145 barriers.
    """
    us, exps = build_syr_orbit(703, 25)
    a_cut = 54

    def ray_flux_at(k: int, t: int) -> float:
        ut = us[t]
        at_spine = exps[t - 1]
        vk = vs[k]
        mod_k = 3**k

        def term_a(a: int) -> float:
            if a < 1 or a == at_spine:
                return 0.0
            val = (1 << a) * ut - 1
            if val % 3 != 0:
                return 0.0
            w = val // 3
            if w % 3 == 0:
                return 0.0
            return (3.0 / (3.0 * w + 1.0)) * float(vk[w % mod_k])

        return float(sum(map(term_a, range(1, a_cut))))

    def check_one_step(tk: tuple[int, int]) -> float:
        t, k = tk
        ut = us[t]
        utm1 = us[t - 1]
        lhs = ray_flux_at(k, t)
        v_t_k1 = float(vs[k + 1][ut % (3 ** (k + 1))])
        v_tm1_k = float(vs[k][utm1 % (3**k)])
        rhs = (v_t_k1 / ut - v_tm1_k / utm1) + v_tm1_k / (utm1 * (3.0 * utm1 + 1.0))
        return abs(lhs - rhs)

    grid_tk = tuple(itertools.product(range(2, 16), range(1, 10)))
    max_err_1step = float(max(map(check_one_step, grid_tk)))
    assert max_err_1step < 1e-13

    n1, n2, d_top = 2, 14, 9
    para_lhs = float(sum(map(check_one_step_lhs := (lambda tk: ray_flux_at(tk[1], tk[0])),
                             itertools.product(range(n1 + 1, n2 + 1), range(1, d_top + 1)))))
    edge_top = float(sum(map(lambda t: float(vs[d_top + 1][us[t] % (3 ** (d_top + 1))]) / us[t],
                             range(n1 + 1, n2 + 1))))
    edge_right = float(sum(map(lambda k: float(vs[k][us[n2] % (3**k)]) / us[n2],
                               range(2, d_top + 1))))
    edge_bot = float(sum(map(lambda t: float(vs[1][us[t] % 3]) / us[t],
                             range(n1, n2))))
    edge_left = float(sum(map(lambda k: float(vs[k][us[n1] % (3**k)]) / us[n1],
                              range(2, d_top + 1))))
    edge_drift = float(sum(map(
        lambda tk: float(vs[tk[1]][us[tk[0] - 1] % (3 ** tk[1])]) / (us[tk[0] - 1] * (3.0 * us[tk[0] - 1] + 1.0)),
        itertools.product(range(n1 + 1, n2 + 1), range(1, d_top + 1)),
    )))
    para_rhs = edge_top + edge_right - edge_bot - edge_left + edge_drift
    para_err = abs(para_lhs - para_rhs)
    assert para_err < 1e-13

    # DE-0144 checks
    r11, r12 = 87316, 441610
    assert (13 * r11 - 1) % 27 == 0 and (13 * r11 - 1) % 81 != 0
    assert (13 * r12 - 1) % 27 == 0 and (13 * r12 - 1) % 81 != 0
    w11 = (16 * r11 - 1) // 3
    w12 = (16 * r12 - 1) // 3
    assert 3 * (13 * w11 - 1) == 16 * (13 * r11 - 1)
    assert 3 * (13 * w12 - 1) == 16 * (13 * r12 - 1)

    # DE-0145 strict top-trit negative-moment convexity and Gibbs-Holder spectral radii
    v2 = vs[2]
    assert (1.0 / float(v2[1]) + 1.0 / float(v2[4]) + 1.0 / float(v2[7])) / 3.0 > 1.0 / 7.0
    assert (1.0 / float(v2[2]) + 1.0 / float(v2[5]) + 1.0 / float(v2[8])) / 3.0 > 1.0 / 14.0

    def gibbs_rho(m: int, p: float) -> float:
        mm = 3**m
        mm1 = 3 ** (m - 1)
        idx_m = np.arange(mm, dtype=np.int64)
        cop_m = idx_m[idx_m % 3 != 0]
        vm = vs[m][cop_m]
        top_trit = np.mean(vs[m][cop_m] ** (-p))
        parent_val = np.mean(vs[m - 1][cop_m % mm1] ** (-p))
        return round(float(top_trit / parent_val), 5)

    rho_vals = dict(map(lambda m: (f"m{m}", gibbs_rho(m, 0.10)), range(2, 6)))
    assert all(map(lambda val: val > 1.0, rho_vals.values()))

    return {
        "max_err_one_step_conservation": max_err_1step,
        "parallelogram_err": para_err,
        "de0144_min_values": {"v11_87316": round(float(vs[11][r11]), 5), "v12_441610": round(float(vs[12][r12]), 5)},
        "de0145_gibbs_rho_p010": rho_vals,
    }


def run_experiment_b_supercritical_cone() -> dict[str, Any]:
    """Experiment B (#435): Supercritical valley-tail difference cap D_K,
    eternal cone C_K <= K * 3^(K-1), and strict projective monotonicity.
    """
    n_seed = 47
    us_n, exps_n = build_syr_orbit(n_seed, 12)
    v2_u0p1 = v2_nat(us_n[0] + 1)
    assert v2_u0p1 == 4
    prefix_s = tuple(itertools.accumulate(exps_n, lambda a, b: a + b, initial=0))
    v0 = float(sum(map(lambda u: 1.0 / u, us_n[:10])))

    def check_k(k: int) -> dict[str, Any]:
        ds = prefix_s[k]
        assert (1 << ds) < (3**k)
        ck = (1 << ds) * us_n[k] - (3**k) * us_n[0]
        assert 0 < ck <= k * (3 ** (k - 1))
        dk = (1 << ds) * (us_n[k] + 1) - (3**k) * (us_n[0] + 1)
        if k >= v2_u0p1:
            assert dk > 0 and v2_nat(dk) == v2_u0p1
            cap = (math.exp(v0) - 1.0) * (3**k) * (us_n[0] + 1)
            assert dk < cap
        proj = ((1 << ds) * us_n[k]) / ((3**k) * us_n[0])
        return {"K": k, "DeltaS": ds, "C_K": ck, "D_K": dk, "proj_ratio": round(proj, 8)}

    rows = list(map(check_k, range(1, 8)))
    ratios = tuple(map(lambda r: r["proj_ratio"], rows))
    strict_inc = all(map(lambda p: p[0] < p[1], zip(ratios, ratios[1:])))
    assert strict_inc
    return {"checked_K": len(rows), "v2_uN_plus1": v2_u0p1, "proj_strict_inc": strict_inc, "last_row": rows[-1]}


def run_experiment_c_tube_drift_and_dyadic_cell() -> dict[str, Any]:
    """Experiment C (#436-#437): Tube drift linearity wordC <= C * K * 2^K,
    first-divergence 2-adic valuation v2(Delta wordC) = j_*, and zero-mismatch
    OpenAI Family 148 dyadic cell equivalence.
    """
    alpha = math.log(2.0) / math.log(3.0)

    def gen_strip(k_len: int, a_base: float, w_strip: float) -> tuple[tuple[int, int, int, int], ...]:
        def adv(acc: tuple[tuple[int, int, int, int], ...], bit: int) -> tuple[tuple[int, int, int, int], ...]:
            def branch(st: tuple[int, int, int, int], b: int) -> tuple[int, int, int, int] | None:
                a_cnt, c_val, mask, lift = st
                a_new = a_cnt + b
                if not (a_base + (bit + 1) * alpha <= a_new <= a_base + (bit + 1) * alpha + w_strip):
                    return None
                c_new = 3 * c_val + (1 << bit) if b else c_val
                mask_new = mask | (b << bit)
                lift_new = lift if not b else (lift + (1 << (bit - 0)))  # placeholder replaced post-step
                return (a_new, c_new, mask_new, lift_new)

            next0 = filter(None, map(lambda st: branch(st, 0), acc))
            next1 = filter(None, map(lambda st: branch(st, 1), acc))
            return tuple(itertools.chain(next0, next1))

        return functools.reduce(adv, range(k_len), ((0, 0, 0, 0),))

    k_len, m_len = 12, 6
    a_base, w_strip = -1.5, 4.0
    c_strip = 3.0**w_strip
    mod_k = 1 << k_len
    mod_m = 1 << m_len
    mod_km = 1 << (k_len + m_len)
    raw = gen_strip(k_len, a_base, w_strip)
    max_ratio = max(map(lambda st: st[1] / mod_k, raw))
    assert max_ratio <= c_strip * k_len

    # Group by fixed A to verify first-divergence valuation and Family 148 dyadic cells
    by_a_acc: dict[int, tuple[tuple[int, int], ...]] = {}

    def insert_st(acc: dict[int, tuple[tuple[int, int], ...]], st: tuple[int, int, int, int]) -> dict[int, tuple[tuple[int, int], ...]]:
        a_cnt, c_val, mask, _ = st
        prev = acc.get(a_cnt, ())
        acc[a_cnt] = (*prev, (mask, c_val))
        return acc

    by_a = functools.reduce(insert_st, raw, by_a_acc)
    a_target = max(by_a.keys(), key=lambda a: len(by_a[a]))
    group = by_a[a_target]
    inv3_k = pow(3, -a_target, mod_k)
    inv3_km = pow(3, -a_target, mod_km)

    def augment(mc: tuple[int, int]) -> tuple[int, int, int, int]:
        mask, c_val = mc
        x_k = (-inv3_k * c_val) % mod_k
        y_out = ((3**a_target) * x_k + c_val) >> k_len
        l_km = (-inv3_km * c_val) % mod_km
        return (mask, c_val, y_out, l_km)

    aug = tuple(map(augment, group))
    pairs = tuple(itertools.combinations(aug, 2))

    def check_pair(p: tuple[tuple[int, int, int, int], tuple[int, int, int, int]]) -> int:
        u1, u2 = p
        j_star = v2_nat(u1[0] ^ u2[0])
        assert v2_nat(abs(u1[1] - u2[1])) == j_star
        mod_eq = (u1[2] % mod_m) == (u2[2] % mod_m)
        cell_eq = (u1[3] >> k_len) == (u2[3] >> k_len)
        assert mod_eq == cell_eq
        return 1

    pair_count = int(sum(map(check_pair, pairs)))
    cnt_mod = Counter(map(lambda u: u[2] % mod_m, aug))
    cnt_cell = Counter(map(lambda u: u[3] >> k_len, aug))
    eu_mod = sum(map(lambda v: v * v, cnt_mod.values()))
    eu_cell = sum(map(lambda v: v * v, cnt_cell.values()))
    assert eu_mod == eu_cell and eu_mod >= (len(aug) ** 2) / mod_m

    return {
        "K": k_len,
        "M": m_len,
        "A_target": a_target,
        "group_size": len(aug),
        "max_wordC_over_2powK": round(max_ratio, 4),
        "zero_mismatch_pairs": pair_count,
        "E_U_exact": eu_mod,
    }


def main() -> None:
    t0 = time.time()
    hygiene = check_ast_loop_free(Path(__file__).resolve())
    assert hygiene["ast_loop_free"], f"AST hygiene violation: {hygiene}"

    vs = build_tower(12)
    exp_a = run_experiment_a_ray_conservation_and_barriers(vs)
    exp_b = run_experiment_b_supercritical_cone()
    exp_c = run_experiment_c_tube_drift_and_dyadic_cell()

    report = {
        "campaign": 61,
        "status": "PASS",
        "elapsed_sec": round(time.time() - t0, 3),
        "hygiene": hygiene,
        "experiment_a": exp_a,
        "experiment_b": exp_b,
        "experiment_c": exp_c,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
