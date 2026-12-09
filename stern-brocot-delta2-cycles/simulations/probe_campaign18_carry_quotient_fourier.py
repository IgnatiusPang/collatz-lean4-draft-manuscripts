#!/usr/bin/env python3
"""
Campaign 18 (Track C1) Phase 0 Probe:
  2-Leg Post-Exhaustion Carry-Quotient Fourier & Renyi-H2 Collisions vs 5x+1 Foil.
Strictly loop-free AST (0 For, AsyncFor, While, Comprehensions).
"""

import ast
import functools
import json
import math
import pathlib
import numpy as np


def assert_ast_loop_free(file_path: pathlib.Path) -> bool:
    tree = ast.parse(file_path.read_text(encoding="utf-8"))
    forbidden = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    hits = tuple(filter(lambda node: isinstance(node, forbidden), ast.walk(tree)))
    if hits:
        raise AssertionError(f"Forbidden AST nodes: {hits}")
    return True


def simulate_valley_survivors(K: int, M: int, a_mult: int = 3) -> dict:
    # All odd integers y0 in [2^K, 2^(K+1))
    y0 = np.arange((1 << K) + 1, 1 << (K + 1), 2, dtype=np.int64)
    n_tot = int(y0.size)

    def leg1_step(state, _step):
        x, y_init, alive, odd_cnt = state
        is_odd = (x & 1) == 1
        nx = np.where(is_odd, (a_mult * x + 1) >> 1, x >> 1)
        return (nx, y_init, alive & (nx > y_init), odd_cnt + is_odd.astype(np.int64))

    yK_all, _, alive1, a_cnt = functools.reduce(
        leg1_step,
        range(K),
        (y0.copy(), y0, np.ones(n_tot, dtype=bool), np.zeros(n_tot, dtype=np.int64)),
    )

    yK_surv = yK_all[alive1]
    a_surv = a_cnt[alive1]
    n1 = int(yK_surv.size)

    # Condition on odd residuals yK (or arbitrary residues mod 2^M)
    modM = 1 << M
    residues = yK_surv & (modM - 1)
    counts = np.bincount(residues, minlength=modM).astype(np.float64)
    probs = counts / max(n1, 1)
    coll_prob = float(np.sum(probs * probs))
    H2 = -math.log2(coll_prob) if coll_prob > 0.0 else 0.0

    # Exact FFT over Z / 2^M Z on empirical survivors mod 2^M
    fft_vals = np.abs(np.fft.fft(probs))
    max_nontriv_fourier = float(np.max(fft_vals[1:])) if modM > 1 else 0.0

    # Leg-2 non-dropping survivors starting from yK_surv (staying > y0 and > yK)
    def leg2_step(state, _step):
        x, al_y0, al_yK = state
        is_odd = (x & 1) == 1
        nx = np.where(is_odd, (a_mult * x + 1) >> 1, x >> 1)
        return (nx, al_y0 & (nx > y0[alive1]), al_yK & (nx > yK_surv))

    _, alive2_y0, alive2_yK = functools.reduce(
        leg2_step,
        range(M),
        (yK_surv.copy(), np.ones(n1, dtype=bool), np.ones(n1, dtype=bool)),
    )
    n2_rel_y0 = int(np.sum(alive2_y0))
    n2_rel_yK = int(np.sum(alive2_yK))

    # CS saving margin: (H2/M - 0.95) * (M/K) / 2
    cs_margin = 0.5 * (H2 / M - 0.95) * (M / K)

    return {
        "a_mult": a_mult,
        "K": K,
        "M": M,
        "n_odd_shell": n_tot,
        "n1_strict_valley": n1,
        "exp1": round(math.log2(max(n1, 1)) / K, 5),
        "n2_rel_y0": n2_rel_y0,
        "n2_rel_yK": n2_rel_yK,
        "ratio_n2_yK_over_n1": round(n2_rel_yK / max(n1, 1), 5),
        "H2_mod_2M": round(H2, 5),
        "H2_over_M": round(H2 / M, 5),
        "max_nontriv_fourier": round(max_nontriv_fourier, 5),
        "cs_2leg_delta": round(cs_margin, 5),
    }


def measure_hi_word_quotient_fourier(R: int, M: int, b: int, a_mult: int = 3) -> dict:
    # Exact fixed-weight w_hi words of length R with Hamming weight b:
    # q(w_hi) = ((-a_mult^{-a} * C(w_hi)) mod 2^(R+M)) >> R in [0, 2^M)
    words = np.arange(1 << R, dtype=np.int64)
    # Popcount vectorised over bits 0..R-1
    bits = np.arange(R, dtype=np.int64)
    word_bits = (words[:, None] >> bits[None, :]) & 1
    weights = np.sum(word_bits, axis=1)
    mask = weights == b
    w_sel = words[mask]
    n_w = int(w_sel.size)

    modRM = 1 << (R + M)
    modM = 1 << M
    # Exact Horner step computing C(w) mod 2^(R+M)
    # Starting from bit j = 0 to R-1: w_j = 1 -> 3*C + 2^j?
    # Note col_step: 2 * x' = a_mult * x + w_j  => 2^R x_R = a_mult^a x_0 + C(w)
    # Iterating C_{j+1} = a_mult^{w_j} * C_j + w_j * 2^j? Wait:
    # Recurrence: x_0, x_{j+1} = (a_mult^{w_j} x_j + w_j) / 2.
    # C_{j+1} = a_mult^{w_j} C_j + w_j * 2^j mod 2^(R+M).
    C_vals = functools.reduce(
        lambda C_arr, j: np.where(
            ((w_sel >> j) & 1) == 1,
            (a_mult * C_arr + (1 << j)) & (modRM - 1),
            C_arr,
        ),
        range(R),
        np.zeros(n_w, dtype=np.int64),
    )
    inv_a = pow(a_mult, -b, modRM)
    u_hi = ((-inv_a) * C_vals) & (modRM - 1)
    q_hi = (u_hi >> R) & (modM - 1)

    counts = np.bincount(q_hi, minlength=modM).astype(np.float64)
    probs = counts / max(n_w, 1)
    coll = float(np.sum(probs * probs))
    H2 = -math.log2(coll) if coll > 0.0 else 0.0
    fft_vals = np.abs(np.fft.fft(probs))
    max_fourier = float(np.max(fft_vals[1:])) if modM > 1 else 0.0
    return {
        "a_mult": a_mult,
        "R": R,
        "M": M,
        "b": b,
        "n_words": n_w,
        "H2_over_M": round(H2 / M, 5),
        "max_nontriv_fourier": round(max_fourier, 5),
    }


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    ast_ok = assert_ast_loop_free(self_path)
    valley_runs = tuple(
        map(
            lambda cfg: simulate_valley_survivors(cfg[0], cfg[1], cfg[2]),
            (
                (14, 8, 3),
                (16, 8, 3),
                (16, 10, 3),
                (18, 8, 3),
                (18, 10, 3),
                (16, 8, 5),
                (18, 8, 5),
            ),
        )
    )
    hi_word_runs = tuple(
        map(
            lambda cfg: measure_hi_word_quotient_fourier(cfg[0], cfg[1], cfg[2], cfg[3]),
            (
                (12, 6, 8, 3),
                (14, 6, 9, 3),
                (14, 8, 9, 3),
                (16, 8, 11, 3),
                (14, 6, 9, 5),
                (16, 8, 11, 5),
            ),
        )
    )
    print(
        json.dumps(
            {
                "ast_loop_free": ast_ok,
                "valley_survivors_mod_2M": valley_runs,
                "hi_word_quotient_fourier": hi_word_runs,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
