#!/usr/bin/env python3
"""Campaign 62 permanent verifier: Untruncated tsum Top-Shell Tail Folding,
(C, 2) Riesz-Cesaro Parallelogram Balance, Supercritical Cone-Exit Telescoping
(DE-0146), OpenAI Family 148 Frostman [1, 3] Close-Pair Sandwich & AP Window
Disjointness, 2-Block Twisted Carry Convolution & Young Inflation (DE-0147),
and Dirichlet / G_m Curve-Period Integrals.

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


def min_exit_exp(x_bound: int, ut: int) -> int:
    """Least positive exponent a_0 such that (2^a_0 * ut - 1) / 3 > x_bound."""
    ratio = (3 * x_bound + 1) // ut
    return 1 if ratio == 0 else ratio.bit_length()


def top_shell_target(x_bound: int, ut: int) -> int:
    """Folded top-shell target 2^{a_0 - 1} * u_t for a_0 = minExitExp(X, u_t)."""
    a0 = min_exit_exp(x_bound, ut)
    return (1 << (a0 - 1)) * ut


def run_experiment_a_untruncated_tail_fold_and_riesz_c2(vs: dict[int, np.ndarray]) -> dict[str, Any]:
    """Experiment A (#439-#440): Dynamic X = 3^D top-shell tail folding,
    (C, 2) Riesz-Cesaro 4-edge parallelogram balance, and Abelian top-edge decay.
    """
    us, exps = build_syr_orbit(703, 25)
    a_tail_cut = 54

    def ray_term(k: int, t: int, a: int) -> float:
        ut = us[t]
        if a < 1 or a == exps[t - 1]:
            return 0.0
        val = (1 << a) * ut - 1
        if val % 3 != 0:
            return 0.0
        w = val // 3
        if w % 3 == 0:
            return 0.0
        vk = vs[k]
        return (3.0 / (3.0 * w + 1.0)) * float(vk[w % (3**k)])

    def folded_ray_sum(k: int, t: int, x_bound: int) -> float:
        a0 = min_exit_exp(x_bound, us[t])
        assert exps[t - 1] < a0
        prefix = float(sum(map(lambda a: ray_term(k, t, a), range(1, a0))))
        tgt = top_shell_target(x_bound, us[t])
        tail = float(vs[k + 1][tgt % (3 ** (k + 1))]) / float(tgt)
        return prefix + tail

    # Compare dynamic X = 3^D folded exact sum against high-cutoff ray sum + explicit remainder
    def check_tail_fold(tk: tuple[int, int]) -> float:
        t, k = tk
        d_scale = max(k, 4)
        x_bound = 3**d_scale
        if us[t - 1] > x_bound:
            return 0.0
        exact_folded = folded_ray_sum(k, t, x_bound)
        approx_cut = float(sum(map(lambda a: ray_term(k, t, a), range(1, a_tail_cut))))
        return abs(exact_folded - approx_cut)

    fold_errs = tuple(map(check_tail_fold, itertools.product(range(2, 10), range(1, 7))))
    max_fold_err = float(max(fold_errs))
    assert max_fold_err < 1e-13

    # Exact dynamic tail bound <= (28 / 3) * (2 / 3)^D when u_t <= 3^D
    def check_tail_exp_bound(d_scale: int) -> float:
        x_bound = 3**d_scale
        tgt = top_shell_target(x_bound, us[2])
        tail_val = float(vs[d_scale + 1][tgt % (3 ** (d_scale + 1))]) / float(tgt)
        cap = (28.0 / 3.0) * ((2.0 / 3.0) ** d_scale)
        assert tail_val <= cap + 1e-15
        return tail_val / cap

    tail_ratios = tuple(map(check_tail_exp_bound, range(4, 9)))

    # Exact (C, 2) Riesz-Cesaro 4-edge parallelogram identity over [N1 + 1, N2]
    def exact_untruncated_ray_flux(k: int, t: int) -> float:
        ut = us[t]
        utm1 = us[t - 1]
        v_t_k1 = float(vs[k + 1][ut % (3 ** (k + 1))])
        v_tm1_k = float(vs[k][utm1 % (3**k)])
        return (v_t_k1 / ut - v_tm1_k / utm1) + v_tm1_k / (utm1 * (3.0 * utm1 + 1.0))

    def spine_cesaro(r: int, d_len: int) -> float:
        if d_len < 2:
            return 0.0
        return float(sum(map(lambda k: float(vs[k][r % (3**k)]) / r, range(2, d_len + 1)))) / d_len

    def spine_full_cesaro(r: int, d_len: int) -> float:
        return float(sum(map(lambda k: float(vs[k][r % (3**k)]) / r, range(1, d_len + 1)))) / d_len

    def spine_riesz_c2(r: int, h_len: int) -> float:
        return float(sum(map(lambda d_len: spine_cesaro(r, d_len), range(1, h_len + 1)))) / h_len

    def spine_full_riesz_c2(r: int, h_len: int) -> float:
        return float(sum(map(lambda d_len: spine_full_cesaro(r, d_len), range(1, h_len + 1)))) / h_len

    n1, n2, h_top = 2, 10, 7
    c2_lhs = (
        spine_riesz_c2(us[n2], h_top)
        - spine_riesz_c2(us[n1], h_top)
        + float(sum(map(lambda t: spine_full_riesz_c2(us[t - 1], h_top) / (3.0 * us[t - 1] + 1.0),
                        range(n1 + 1, n2 + 1))))
    )
    c2_flux = float(sum(map(
        lambda d_len: float(sum(map(
            lambda tk: exact_untruncated_ray_flux(tk[1], tk[0]),
            itertools.product(range(n1 + 1, n2 + 1), range(1, d_len + 1)),
        ))) / d_len,
        range(1, h_top + 1),
    ))) / h_top
    c2_top = float(sum(map(
        lambda d_len: float(sum(map(
            lambda t: float(vs[d_len + 1][us[t] % (3 ** (d_len + 1))]) / us[t],
            range(n1 + 1, n2 + 1),
        ))) / d_len,
        range(1, h_top + 1),
    ))) / h_top
    c2_bot = (
        float(sum(map(lambda d_len: 1.0 / d_len, range(1, h_top + 1)))) / h_top
        * float(sum(map(lambda t: float(vs[1][us[t] % 3]) / us[t], range(n1, n2))))
    )
    c2_rhs = c2_flux - c2_top + c2_bot
    c2_err = abs(c2_lhs - c2_rhs)
    assert c2_err < 1e-13

    # Verify TopEdge decay in H across H = 1..8
    def top_edge_for_h(h_len: int) -> float:
        return float(sum(map(
            lambda d_len: float(sum(map(
                lambda t: float(vs[d_len + 1][us[t] % (3 ** (d_len + 1))]) / us[t],
                range(n1 + 1, n2 + 1),
            ))) / d_len,
            range(1, h_len + 1),
        ))) / h_len

    top_edges = tuple(map(lambda h_len: round(top_edge_for_h(h_len), 6), range(1, 9)))
    assert top_edges[-1] < top_edges[0]

    return {
        "max_tail_fold_err": max_fold_err,
        "max_tail_ratio_to_cap": round(float(max(tail_ratios)), 6),
        "riesz_c2_balance_err": c2_err,
        "top_edge_decay_H1_to_H8": top_edges,
    }


def radical_nat(n: int) -> int:
    """Exact squarefree kernel rad(n) via recursive trial division."""
    def strip_p(val: int, p: int, rad: int) -> tuple[int, int]:
        if val % p != 0:
            return (val, rad)

        def div_all(v: int) -> int:
            return div_all(v // p) if v % p == 0 else v

        return (div_all(val), rad * p)

    def go(val: int, p: int, rad: int) -> int:
        if val == 1:
            return rad
        if p * p > val:
            return rad * val
        v2, r2 = strip_p(val, p, rad)
        nxt = 3 if p == 2 else p + 2
        return go(v2, nxt, r2)

    return go(n, 2, 1)


def run_experiment_b_supercritical_telescoping_and_de0146() -> dict[str, Any]:
    """Experiment B (#441, DE-0146): Supercritical joint growth-starvation identity,
    finite-slice valley-tail telescoping, and DE-0146 unfiltered shifted abc witness.
    """
    us, exps = build_syr_orbit(47, 16)
    prefix_s = tuple(itertools.accumulate(exps, lambda a, b: a + b, initial=0))
    inv_tails = tuple(map(
        lambda t: float(sum(map(lambda k: 1.0 / us[k], range(t + 1, 16)))),
        range(15),
    ))
    log2, log3 = math.log(2.0), math.log(3.0)

    def check_slice(nk: tuple[int, int]) -> float:
        n_idx, k_len = nk
        if n_idx + k_len >= 15:
            return 0.0
        ds = prefix_s[n_idx + k_len] - prefix_s[n_idx]
        lhs = math.log((us[n_idx + k_len] + 1) / (us[n_idx] + 1)) - (k_len * log3 - ds * log2)
        tel_diff = inv_tails[n_idx] - inv_tails[n_idx + k_len]
        if k_len >= v2_nat(us[n_idx] + 1):
            assert lhs > 0.0
        else:
            assert lhs >= -1e-14
        assert lhs <= tel_diff + 1e-12
        return tel_diff - lhs

    margins = tuple(map(check_slice, itertools.product(range(1, 6), range(1, 8))))

    # DE-0146 unfiltered shifted differences on u_0 = 27 at N = 2 (u_2 = 31)
    us27, exps27 = build_syr_orbit(27, 20)
    prefix_s27 = tuple(itertools.accumulate(exps27, lambda a, b: a + b, initial=0))
    n_anchor = 2
    assert us27[n_anchor] == 31

    def check_de0146_k(k_len: int) -> dict[str, Any]:
        ds = prefix_s27[n_anchor + k_len] - prefix_s27[n_anchor]
        a_raw = (3**k_len) * (us27[n_anchor] + 1)
        c_raw = (1 << ds) * (us27[n_anchor + k_len] + 1)
        d_k = c_raw - a_raw
        assert d_k > 0
        g = math.gcd(a_raw, d_k)
        a_cop, b_cop, c_cop = a_raw // g, d_k // g, c_raw // g
        rad = radical_nat(a_cop) * radical_nat(b_cop) * radical_nat(c_cop)
        assert rad > c_cop
        qual = math.log(c_cop) / math.log(rad)
        assert qual < 1.0
        return {"K": k_len, "a": a_cop, "b": b_cop, "c": c_cop, "rad": rad, "q": round(qual, 4)}

    de0146_rows = tuple(map(check_de0146_k, range(5, 14)))
    assert de0146_rows[0]["a"] == 243 and de0146_rows[0]["b"] == 1 and de0146_rows[0]["rad"] == 366
    assert de0146_rows[2]["a"] == 729 and de0146_rows[2]["b"] == 7 and de0146_rows[2]["rad"] == 966
    assert 2187 + 757 == 2944 and math.gcd(2187, 757) == 1 and radical_nat(2187 * 757 * 2944) == 104466

    return {
        "max_telescoping_slack": round(float(max(margins)), 6),
        "de0146_k5": de0146_rows[0],
        "de0146_k7": de0146_rows[2],
        "de0146_cert2_rad": 104466,
        "de0146_max_q": max(map(lambda r: r["q"], de0146_rows)),
    }


def gen_strip_words(k_len: int, a_base: float, w_strip: float) -> tuple[tuple[int, int, int], ...]:
    """Generate all K-bit words in the fixed strip as (ones_count, wordC, bitmask)."""
    alpha = math.log(2.0) / math.log(3.0)

    def adv(acc: tuple[tuple[int, int, int], ...], bit: int) -> tuple[tuple[int, int, int], ...]:
        def branch(st: tuple[int, int, int], b: int) -> tuple[int, int, int] | None:
            a_cnt, c_val, mask = st
            a_new = a_cnt + b
            if not (a_base + (bit + 1) * alpha <= a_new <= a_base + (bit + 1) * alpha + w_strip):
                return None
            c_new = 3 * c_val + (1 << bit) if b else c_val
            mask_new = mask | (b << bit)
            return (a_new, c_new, mask_new)

        next0 = filter(None, map(lambda st: branch(st, 0), acc))
        next1 = filter(None, map(lambda st: branch(st, 1), acc))
        return tuple(itertools.chain(next0, next1))

    return functools.reduce(adv, range(k_len), ((0, 0, 0),))


def run_experiment_c_frostman_ap_twoblock_and_de0147() -> dict[str, Any]:
    """Experiment C (#442-#443, DE-0147): OpenAI Family 148 Frostman [1, 3] close-pair
    sandwich, AP short-window disjointness, 2-block twisted carry convolution, and DE-0147.
    """
    k_len, m_len = 12, 6
    a_base, w_strip = -1.5, 4.0
    mod_k, mod_m, mod_km = 1 << k_len, 1 << m_len, 1 << (k_len + m_len)
    raw = gen_strip_words(k_len, a_base, w_strip)

    def group_insert(acc: dict[int, tuple[tuple[int, int], ...]], st: tuple[int, int, int]) -> dict[int, tuple[tuple[int, int], ...]]:
        a_cnt, c_val, mask = st
        acc[a_cnt] = (*acc.get(a_cnt, ()), (mask, c_val))
        return acc

    by_a = functools.reduce(group_insert, raw, {})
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
    cnt_mod = Counter(map(lambda u: u[2] % mod_m, aug))
    e_mod = sum(map(lambda v: v * v, cnt_mod.values()))
    lifts = tuple(map(lambda u: u[3], aug))
    e_frost = sum(map(lambda p: int(abs(p[0] - p[1]) < mod_k), itertools.product(lifts, lifts)))
    assert e_mod <= e_frost <= 3 * e_mod

    # AP short-window disjointness under gap condition
    k_ap, m_ap = 12, 16
    a_base_ap, w_ap = 0.0, 2.5
    gap_lhs = (3.0 ** (a_base_ap + w_ap)) * ((3.0 ** (w_ap - a_base_ap)) * k_ap + 2.0)
    assert gap_lhs < (1 << m_ap)
    raw_ap = gen_strip_words(k_ap, a_base_ap, w_ap)
    by_a_ap = functools.reduce(group_insert, raw_ap, {})
    a_ap = max(by_a_ap.keys(), key=lambda a: len(by_a_ap[a]))
    grp_ap = by_a_ap[a_ap]
    assert len(grp_ap) > 10
    mod_k_ap, mod_m_ap = 1 << k_ap, 1 << m_ap
    inv3_k_ap = pow(3, -a_ap, mod_k_ap)
    width_nat = math.floor((3.0 ** (w_ap - a_base_ap)) * k_ap)

    def check_ap_word(mc: tuple[int, int]) -> tuple[int, int, int, int]:
        _mask, c_val = mc
        x_val = (-inv3_k_ap * c_val) % mod_k_ap
        y_out = ((3**a_ap) * x_val + c_val) >> k_ap
        q_quot, x_rem = divmod(y_out, mod_m_ap)
        hi = ((1 << k_ap) * (mod_m_ap * q_quot + x_rem)) // (3**a_ap)
        lo = max(0, hi - width_nat)
        assert lo <= x_val <= hi
        return (x_rem, q_quot, lo, hi)

    ap_checked = tuple(map(check_ap_word, grp_ap))
    x0_rem = ap_checked[0][0]
    disj_pairs = tuple(itertools.combinations(range(4), 2))

    def check_disjoint_q(qs: tuple[int, int]) -> int:
        q1, q2 = qs
        hi1 = ((1 << k_ap) * (mod_m_ap * q1 + x0_rem)) // (3**a_ap)
        lo1 = max(0, hi1 - width_nat)
        hi2 = ((1 << k_ap) * (mod_m_ap * q2 + x0_rem)) // (3**a_ap)
        lo2 = max(0, hi2 - width_nat)
        assert hi1 < lo2
        return 1

    ap_disjoint_pairs = int(sum(map(check_disjoint_q, disj_pairs)))

    # 2-Block concatWord twisted carry convolution at K1 = K2 = 6
    k1, k2 = 6, 6
    mod_k1, mod_k2, mod_k12 = 1 << k1, 1 << k2, 1 << (k1 + k2)
    raw1 = gen_strip_words(k1, -1.0, 2.5)[:20]
    raw2 = gen_strip_words(k2, -1.0, 2.5)[:20]

    def eval_word_c(mask: int, length: int) -> int:
        def step(acc: int, j: int) -> int:
            return (3 * acc + (1 << j)) if ((mask >> j) & 1) else acc

        return functools.reduce(step, range(length), 0)

    def check_two_block(pair: tuple[tuple[int, int, int], tuple[int, int, int]]) -> int:
        (a1, c1, m1), (a2, c2, m2) = pair
        m_full = m1 | (m2 << k1)
        c_full = eval_word_c(m_full, k1 + k2)
        assert c_full == (3**a2) * c1 + (1 << k1) * c2
        inv3_k12 = pow(3, -(a1 + a2), mod_k12)
        inv3_k1 = pow(3, -a1, mod_k1)
        inv3_k2 = pow(3, -a2, mod_k2)
        x_full = (-inv3_k12 * c_full) % mod_k12
        x1 = (-inv3_k1 * c1) % mod_k1
        x2 = (-inv3_k2 * c2) % mod_k2
        assert x_full % mod_k1 == x1
        l_pad = (-pow(3, -a1, mod_k12) * c1) % mod_k12
        lhs_hi = (x_full >> k1) % mod_k2
        rhs_hi = ((l_pad >> k1) + pow(3, -a1, mod_k2) * x2) % mod_k2
        assert lhs_hi == rhs_hi
        y_full = ((3 ** (a1 + a2)) * x_full + c_full) >> (k1 + k2)
        y1 = ((3**a1) * x1 + c1) >> k1
        assert (1 << k2) * y_full == (3 ** (a1 + a2)) * (x_full >> k1) + (3**a2) * y1 + c2
        return 1

    conv_checks = sum(map(check_two_block, itertools.product(raw1, raw2)))

    # DE-0147 numerical Young inflation certificate
    bench = 432.0 + (432.0**2) / (2.0**9)
    young_bound = (24.0**2) * 36.0
    assert 686.0 < bench
    assert young_bound > 26.0 * bench

    return {
        "frostman_E_mod": e_mod,
        "frostman_E_frost": e_frost,
        "frostman_ratio": round(e_frost / e_mod, 4),
        "ap_window_checked_words": len(ap_checked),
        "ap_disjoint_pairs_checked": ap_disjoint_pairs,
        "two_block_convolution_pairs": conv_checks,
        "de0147_benchmark": bench,
        "de0147_young_bound": young_bound,
        "de0147_inflation_ratio": round(young_bound / bench, 4),
    }


def run_experiment_d_openai_dirichlet_and_gm_periods() -> dict[str, Any]:
    """Experiment D (#444): Dirichlet rational approximations to log 2 / log 3 and
    Gauss quadrature parity for G_m period integrals log 2 and log 3.
    """
    alpha = math.log(2.0) / math.log(3.0)
    convergents = ((1, 1), (1, 2), (2, 3), (5, 8), (12, 19), (41, 65), (53, 84), (306, 485), (665, 1054))

    def check_conv(mn: tuple[int, int]) -> float:
        m, n = mn
        err = abs(alpha - m / n)
        assert err < 1.0 / (n * n)
        return err * n * n

    scaled_errs = tuple(map(lambda mn: round(check_conv(mn), 6), convergents))

    # Composite Simpson quadrature (n_sub = 2000) for G_m period integrals
    n_sub = 2000
    h = 1.0 / n_sub
    xs = np.linspace(0.0, 1.0, n_sub + 1)
    weights = np.ones(n_sub + 1, dtype=np.float64)
    weights[1:-1:2] = 4.0
    weights[2:-2:2] = 2.0

    f_log2 = 1.0 / (1.0 + xs)
    f_log3 = 2.0 / (1.0 + 2.0 * xs)
    q_log2 = float((h / 3.0) * np.dot(weights, f_log2))
    q_log3 = float((h / 3.0) * np.dot(weights, f_log3))
    err_log2 = abs(q_log2 - math.log(2.0))
    err_log3 = abs(q_log3 - math.log(3.0))
    assert err_log2 < 1e-12 and err_log3 < 1e-12

    return {
        "dirichlet_n2_scaled_errors": scaled_errs,
        "gm_log2_quad_err": err_log2,
        "gm_log3_quad_err": err_log3,
    }


def main() -> None:
    t0 = time.time()
    hygiene = check_ast_loop_free(Path(__file__).resolve())
    assert hygiene["ast_loop_free"], f"AST hygiene violation: {hygiene}"

    vs = build_tower(10)
    exp_a = run_experiment_a_untruncated_tail_fold_and_riesz_c2(vs)
    exp_b = run_experiment_b_supercritical_telescoping_and_de0146()
    exp_c = run_experiment_c_frostman_ap_twoblock_and_de0147()
    exp_d = run_experiment_d_openai_dirichlet_and_gm_periods()

    report = {
        "campaign": 62,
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

# APAF Bioinformatics | verify_campaign62_untruncated_parallelogram_riesz_balance_frostman_and_exact_openai.py | Approved | 2026-12-16
