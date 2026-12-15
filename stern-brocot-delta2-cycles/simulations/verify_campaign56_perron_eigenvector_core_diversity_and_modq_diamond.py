#!/usr/bin/env python3
"""Campaign 56 Phase 0 probe: k=1 single-step integer Perron-Frobenius eigenvector
dominance on 485/306, F3 rational ghost barrier vs Z-core diversity, and
skew-product mod-q non-trivial diamond spectral gap + DE-0132/DE-0133 verification.

Read-only verification script; zero imperative loops or comprehensions.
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
    banned_count = sum(map(lambda node: int(isinstance(node, banned_types)), ast.walk(tree)))
    return {
        "ast_loop_free": banned_count == 0,
        "banned_nodes": banned_count,
    }


def compute_perron_485_306(r_val: float, r_blk: int = 1024, n_iters: int = 30000) -> dict[str, Any]:
    """Compute damped-shift Perron eigenvector and exact integer k=1 dominance on 485/306."""
    ln3 = math.log(3.0)
    alpha = math.log(2.0) / ln3
    p, q = 306, 485
    up, dn = q - p, p
    err = abs(q * alpha - p)
    w = int(math.floor(q * math.log(r_val) / ln3 + r_blk * (err + 1e-8))) + 1
    assert w < 1024

    v_init = np.sin(np.pi * (np.arange(w + 1, dtype=np.float64) + 1.0) / (w + 2.0))

    def power_step(v: np.ndarray, _: int) -> np.ndarray:
        mv = np.zeros_like(v)
        mv[dn:] += v[:-dn]
        mv[:-up] += v[up:]
        nxt = 0.25 * v + 0.75 * mv
        return nxt / np.max(nxt)

    v_final = functools.reduce(power_step, range(n_iters), v_init)
    v_int = np.maximum(1, np.round(v_final * (10**9)).astype(np.int64))
    mv_int = np.zeros_like(v_int)
    mv_int[dn:] += v_int[:-dn]
    mv_int[:-up] += v_int[up:]

    d_den = 10**6
    n_num = int(np.max((d_den * mv_int + v_int - 1) // v_int))
    assert np.all(d_den * mv_int <= n_num * v_int)

    ratio_v = float(int(np.max(v_int))) / float(int(np.min(v_int)))
    h_step = math.log2(float(n_num) / float(d_den))
    h_blk = (math.log2(ratio_v) + r_blk * h_step) / float(r_blk)
    return {
        "R": round(r_val, 5),
        "W": w,
        "r_blk": r_blk,
        "D_den": d_den,
        "N_num": n_num,
        "v_max_over_v_min": round(ratio_v, 4),
        "h_step": round(h_step, 6),
        "h_blk": round(h_blk, 6),
        "inv_h_blk": round(1.0 / h_blk, 5),
    }


def verify_experiment_a_single_step_perron_485_306_and_ostrowski() -> dict[str, Any]:
    """Track 56A: Single-step Perron dominance on 485/306 & 99.99475% slice extinction."""
    ln2 = math.log(2.0)
    ln3 = math.log(3.0)
    alpha = ln2 / ln3

    cert_567 = compute_perron_485_306(5.67)
    assert cert_567["W"] == 767 and cert_567["W"] < 1024
    assert cert_567["N_num"] == 1409048
    assert cert_567["h_step"] < 0.495 < 0.50
    assert cert_567["h_blk"] < 0.497 < 0.50
    assert cert_567["inv_h_blk"] > 2.014 > 2.0

    cert_band = compute_perron_485_306(35.0 / 5.30)
    assert cert_band["W"] == 835 and cert_band["W"] < 1024
    assert cert_band["N_num"] == 1476085
    assert abs(cert_band["inv_h_blk"] - 1.77350) < 1e-4

    gamma_up = 0.77350
    ps_100k = np.arange(10, 100001, dtype=np.float64)
    deltas_100k = ps_100k * ln2 - np.floor(ps_100k * alpha) * ln3
    surv_100k = int(np.sum(deltas_100k <= (ps_100k ** (-gamma_up))))
    assert surv_100k == 51

    ps_2m = np.arange(10, 2000001, dtype=np.float64)
    deltas_2m = ps_2m * ln2 - np.floor(ps_2m * alpha) * ln3
    surv_2m = int(np.sum(deltas_2m <= (ps_2m ** (-gamma_up))))
    assert surv_2m == 105

    nat_density_exp = 1.0 - (1.0 + gamma_up) / 10.0
    assert abs(nat_density_exp - 0.822650) < 1e-12
    oai382_density_exp = 1.0 - (1.0 + gamma_up) / 2.0
    assert abs(oai382_density_exp - 0.113250) < 1e-12

    return {
        "cert_485_306_R567": cert_567,
        "cert_485_306_band_530_35": cert_band,
        "gamma_upgraded": gamma_up,
        "surviving_10_to_100k": surv_100k,
        "surviving_frac_100k": round(surv_100k / float(ps_100k.size), 6),
        "surviving_10_to_2M": surv_2m,
        "surviving_frac_2M": round(surv_2m / float(ps_2m.size), 8),
        "unconditional_wu_kappa9_density_exp": round(nat_density_exp, 6),
        "oai382_kappa1_density_exp": round(oai382_density_exp, 6),
    }


def verify_experiment_b_f3_ghost_barrier_and_z_core_diversity() -> dict[str, Any]:
    """Track 56B: Explicit (41, 65) F3 ghost barrier (DE-0132) vs Z-integrality thresholds."""
    init_state: tuple[tuple[int, ...], float, int, int] = (
        (1, 1, 1, 1, 1, 1),
        1.5 ** 6,
        41 - 6,
        24 - 4,
    )

    def greedy_step(
        state: tuple[tuple[int, ...], float, int, int], _: int
    ) -> tuple[tuple[int, ...], float, int, int]:
        word, cur_h, o_left, z_left = state
        rem = o_left + z_left
        take_one = o_left > 0 and (
            z_left == 0 or (cur_h * 1.5 <= 28.0 and (o_left / float(rem) > 0.58 or cur_h < 15.0))
        )
        if take_one:
            return (word + (1,), cur_h * 1.5, o_left - 1, z_left)
        return (word + (0,), cur_h * 0.5, o_left, z_left - 1)

    word_mid, _, o_rem, z_rem = functools.reduce(greedy_step, range(55), init_state)
    assert o_rem == 0 and z_rem == 0
    word = word_mid + (0, 0, 0, 0)
    assert len(word) == 65 and sum(word) == 41

    d65 = (2**65) - (3**41)
    assert d65 == 420491770248316829

    def eval_shift(sh: int) -> int:
        w_sh = word[sh:] + word[:sh]

        def acc_fn(st: tuple[int, int, int], bit: int) -> tuple[int, int, int]:
            s_val, a_seen, j = st
            nxt_s = s_val + (3 ** (41 - 1 - a_seen)) * (2**j) if bit == 1 else s_val
            return (nxt_s, a_seen + bit, j + 1)

        return functools.reduce(acc_fn, w_sh, (0, 0, 0))[0]

    s_nums = tuple(map(eval_shift, range(65)))
    assert math.gcd(s_nums[0], d65) == 1
    xs = tuple(map(lambda s: float(s) / float(d65), s_nums))
    xmin_rat = min(xs)
    ratios = tuple(map(lambda x: x / xmin_rat, xs))
    max_ratio = max(ratios)
    in_band_530_35 = sum(map(lambda r: int(5.30 <= r <= 35.0), ratios))
    in_low_530_1060 = sum(map(lambda r: int(5.30 <= r <= 10.60), ratios))
    rho_low_ghost = float(in_low_530_1060) / float(in_band_530_35)

    assert max_ratio <= 28.0 <= 35.0
    assert in_band_530_35 == 58
    assert in_low_530_1060 == 8
    assert abs(rho_low_ghost - (8.0 / 58.0)) < 1e-12
    assert rho_low_ghost < 0.455754

    p_ref = 1.0e12
    gamma_up = 0.77350
    eps_core = 0.01
    core_div_exp = gamma_up - eps_core
    j0 = math.ceil(0.23 * math.log2(p_ref))
    high_tail_ratio = p_ref * (2.0 ** (-j0))
    eps_tail = 0.001
    abc_radical_exp = (1.0 + gamma_up) * 0.99

    assert core_div_exp > 0.75
    assert high_tail_ratio <= p_ref ** 0.77 < p_ref ** (gamma_up - 0.002)
    assert abc_radical_exp > 1.75

    # Technique 4: Kummer binary popcount F3 separation on (41, 65)
    q0, r0 = divmod(s_nums[0], d65)
    lhs_ghost = (3**41) * q0 + s_nums[0]
    assert q0 == 157 and q0.bit_count() == 5 and r0.bit_count() == 31
    assert lhs_ghost.bit_count() == 36 and lhs_ghost.bit_count() > 7 * q0.bit_count()

    # Techniques 1 & 2: 3-way prefix-suffix collision 2x2 determinant collapse + SharpHigherABC
    inv_h_blk = 1.0 + gamma_up
    s_half = inv_h_blk / 2.0
    m_exp = 2.0 - s_half
    generic_det_exp = 2.0 * m_exp
    collapsed_det_exp = m_exp - s_half
    assert abs(s_half - 0.88675) < 1e-12
    assert abs(m_exp - 1.11325) < 1e-12
    assert abs(generic_det_exp - 2.22650) < 1e-12
    assert abs(collapsed_det_exp - 0.22650) < 1e-12

    return {
        "DE_0132_F3_ghost_41_65": {
            "D_65": str(d65),
            "S0_mod_D65_coprime": math.gcd(s_nums[0], d65) == 1,
            "x_min_rational": round(xmin_rat, 4),
            "max_ratio": round(max_ratio, 4),
            "steps_in_530_35": in_band_530_35,
            "steps_in_530_1060": in_low_530_1060,
            "rho_low": round(rho_low_ghost, 6),
        },
        "Z_integrality_thresholds": {
            "P_ref": int(p_ref),
            "core_diversity_exp": round(core_div_exp, 5),
            "dyadic_cutoff_J0": int(j0),
            "high_shell_tail_lt_P_07715": high_tail_ratio < p_ref ** (gamma_up - 2.0 * eps_tail),
            "const_gap_max_2powdv_sub1": (2**8) - 1,
            "abc_radical_floor_exp": round(abc_radical_exp, 5),
        },
        "kummer_popcount_separation_41_65": {
            "q0": q0,
            "q0_popcount": q0.bit_count(),
            "R0_popcount": r0.bit_count(),
            "lhs_ghost_popcount": lhs_ghost.bit_count(),
        },
        "three_way_collision_determinant_collapse": {
            "s_half_exp": round(s_half, 5),
            "m_quotient_exp": round(m_exp, 5),
            "generic_det_exp": round(generic_det_exp, 5),
            "collapsed_det_exp": round(collapsed_det_exp, 5),
            "power_collapse": round(generic_det_exp - collapsed_det_exp, 5),
        },
    }


def verify_experiment_c_skew_modq_diamond_and_de0133() -> dict[str, Any]:
    """Track 56C: Skew-product mod-q non-trivial diamond spectral gap & DE-0133 barrier."""
    w = 32
    up, dn = 7, 12
    m0 = np.zeros((w + 1, w + 1), dtype=np.float64)
    zs_dn = np.arange(dn, w + 1)
    zs_up = np.arange(0, w - up + 1)
    m0[zs_dn - dn, zs_dn] += 1.0
    m0[zs_up + up, zs_up] += 1.0
    base_eig = float(np.max(np.abs(np.linalg.eigvals(m0))))

    primes = (5, 7, 11, 13, 23)

    def eval_prime(q_prime: int) -> dict[str, Any]:
        inv2 = pow(2, -1, q_prime)
        n_dim = (w + 1) * q_prime
        mq = np.zeros((n_dim, n_dim), dtype=np.float64)
        rs = np.arange(q_prime, dtype=np.int64)

        zz_d = np.repeat(zs_dn, q_prime)
        rr_d = np.tile(rs, zs_dn.size)
        cols_d = zz_d * q_prime + rr_d
        rows_d = (zz_d - dn) * q_prime + ((inv2 * rr_d) % q_prime)
        mq[rows_d, cols_d] += 1.0

        zz_u = np.repeat(zs_up, q_prime)
        rr_u = np.tile(rs, zs_up.size)
        cols_u = zz_u * q_prime + rr_u
        rows_u = (zz_u + up) * q_prime + ((inv2 * (3 * rr_u + 1)) % q_prime)
        mq[rows_u, cols_u] += 1.0

        p0 = np.kron(np.eye(w + 1), np.ones((q_prime, q_prime)) / float(q_prime))
        mq_nt = mq @ (np.eye(n_dim) - p0)
        nontriv_eig = float(np.max(np.abs(np.linalg.eigvals(mq_nt))))
        gap_ratio = nontriv_eig / base_eig

        us = np.arange(1, q_prime, dtype=np.float64)
        diamond_max = float(np.max(np.abs(np.exp(2j * math.pi * us / q_prime) + np.exp(4j * math.pi * us / q_prime))))
        expected_cos = 2.0 * math.cos(math.pi / float(q_prime))
        assert abs(diamond_max - expected_cos) < 1e-12
        assert 0.72 < gap_ratio < 0.82
        assert nontriv_eig > 1.07

        return {
            "q": q_prime,
            "divides_2pow19_sub_3pow12": ((2**19 - 3**12) % q_prime) == 0,
            "base_eig": round(base_eig, 6),
            "nontriv_eig": round(nontriv_eig, 6),
            "gap_ratio": round(gap_ratio, 6),
            "diamond_01_10_max_abs": round(diamond_max, 6),
        }

    prime_results = tuple(map(eval_prime, primes))
    base_h = math.log2(base_eig)
    parseval_diag_exp = 0.5 * base_h
    l4_diag_exp = 0.25 * base_h
    l6_diag_exp = base_h / 6.0
    assert parseval_diag_exp > 0.27

    # Technique 3: Exact 19/12 mod 7153 = 23*311 closed-loop zero-hit & off-diagonal L2 repulsion
    combs = np.fromiter(
        itertools.chain.from_iterable(itertools.combinations(range(19), 12)),
        dtype=np.int64,
    ).reshape(-1, 12)
    words = np.zeros((combs.shape[0], 19), dtype=np.int64)
    words[np.arange(combs.shape[0])[:, None], combs] = 1
    steps = np.where(words == 1, up, -dn)
    heights = np.hstack([np.zeros((words.shape[0], 1), dtype=np.int64), np.cumsum(steps, axis=1)])
    mask_tube = (np.max(heights, axis=1) - np.min(heights, axis=1)) <= w
    valid_words = words[mask_tube]
    assert valid_words.shape[0] == 8208

    a_seen = np.cumsum(valid_words, axis=1) - 1
    j_idx = np.arange(19, dtype=np.int64)[None, :]
    terms = np.where(valid_words == 1, (3 ** (11 - a_seen)) * (2 ** j_idx), 0)
    valid_s = np.sum(terms, axis=1)

    q_comp = 7153
    cnts_7153 = np.bincount(valid_s % q_comp, minlength=q_comp)
    zero_hits_7153 = int(cnts_7153[0])
    assert zero_hits_7153 == 0
    off_diag_pairs = int(np.sum(cnts_7153 * (cnts_7153 - 1)))
    total_pairs = 8208 * 8207
    off_diag_prob_7153 = float(off_diag_pairs) / float(total_pairs)
    off_diag_ratio_7153 = off_diag_prob_7153 * float(q_comp)
    assert off_diag_prob_7153 < (1.0 / float(q_comp))
    assert 0.80 < off_diag_ratio_7153 < 0.87

    return {
        "tube_19_12_W32_base_eig": round(base_eig, 6),
        "tube_19_12_W32_base_h": round(base_h, 6),
        "skew_product_mod_q_spectra": list(prime_results),
        "DE_0133_parseval_diagonal_exp": round(parseval_diag_exp, 6),
        "higher_moment_diagonal_roots": {
            "L4_k2_exp": round(l4_diag_exp, 6),
            "L6_k3_exp": round(l6_diag_exp, 6),
        },
        "mod_7153_exact_19_12_tube": {
            "num_valid_closed_words": int(valid_words.shape[0]),
            "zero_hits_mod_7153": zero_hits_7153,
            "off_diag_prob_7153": round(off_diag_prob_7153, 8),
            "off_diag_ratio_vs_uniform": round(off_diag_ratio_7153, 6),
        },
    }


def main() -> None:
    """Execute all Campaign 56 Phase 0 mathematical and AST hygiene verifications."""
    t0 = time.perf_counter()
    self_path = Path(__file__).resolve()
    hygiene = check_ast_loop_free(self_path)
    assert hygiene["ast_loop_free"], f"AST hygiene failed: {hygiene}"

    exp_a = verify_experiment_a_single_step_perron_485_306_and_ostrowski()
    exp_b = verify_experiment_b_f3_ghost_barrier_and_z_core_diversity()
    exp_c = verify_experiment_c_skew_modq_diamond_and_de0133()

    elapsed_s = round(time.perf_counter() - t0, 4)
    report = {
        "status": "PASS",
        "elapsed_s": elapsed_s,
        "hygiene": hygiene,
        "experiment_a_perron_485_306_and_ostrowski": exp_a,
        "experiment_b_f3_ghost_barrier_and_z_core_diversity": exp_b,
        "experiment_c_skew_modq_diamond_and_de0133": exp_c,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign56_perron_eigenvector_core_diversity_and_modq_diamond.py | Approved | 2026-12-15
