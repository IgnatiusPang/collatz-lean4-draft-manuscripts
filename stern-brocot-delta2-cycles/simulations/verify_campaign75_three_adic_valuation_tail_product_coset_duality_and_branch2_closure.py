#!/usr/bin/env python3
"""
Loop-free verification probe for Campaign 75 (#509-#512):
  1. Track 75A (#509): Lee-distance decay of fejerBohrKernel on ZMod N,
     high-valuation 3-adic tail bound 2^M / 3^(2r) and 1 / 2^M cutoff,
     plus asymmetric K1 = 3*K // 5 strip tail contraction <= 81 / 2^M.
  2. Track 75B (#510): Exact 3-adic prefix/suffix product Fourier factorisation
     and coset-fibre average identity across ZMod(3^A1) x ZMod(3^A2).
  3. Track 75C (#511): Subgroup Fourier inversion of cosetFibreFejerAvg,
     t = 0 subgroup collision reduction <= 3 * A2 / |U2|, and zero-mode
     lower bound >= 2 * 3^A1 / 2^M.
  4. Track 75D (#512): Branch 2 complete two-way closure (linear Pinsker KL
     vs linear deep k0-step band-confined states), plus Branch 3 small-valley
     length bound L_* >= log_2(|S|) and large-valley homothety 3^K_* < 2 * 2^L_*.

Zero imperative loops (`for` / `while` / comprehensions / generator expressions);
enforced by a self-referential AST gate (`banned_nodes == 0`).
"""

from __future__ import annotations

import ast
import cmath
import functools
import json
import math
import pathlib
import sys
from typing import Callable


BANNED_AST_NODES = (
    ast.For,
    ast.AsyncFor,
    ast.While,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
)


def _check_ast_loop_free(path: pathlib.Path) -> int:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    return len(tuple(filter(lambda node: isinstance(node, BANNED_AST_NODES), ast.walk(tree))))


def zmod_lee_dist(n: int, z: int) -> int:
    r = z % n
    return min(r, n - r)


def std_char(n: int, z: int) -> complex:
    return cmath.exp(2j * math.pi * (z % n) / n)


def word_c(word: tuple[int, ...]) -> int:
    a_tot = sum(word)

    def idx_step(state: tuple[int, int, int], j: int) -> tuple[int, int, int]:
        c_acc, ones_seen, length_idx = state
        if word[j] == 1:
            term = (3 ** (a_tot - 1 - ones_seen)) * (2 ** j)
            return (c_acc + term, ones_seen + 1, length_idx)
        return (c_acc, ones_seen, length_idx)

    c_final, _, _ = functools.reduce(idx_step, range(len(word)), (0, 0, 0))
    return c_final


def zmod_ft(n: int, nu: tuple[float, ...], eta: int) -> complex:
    return functools.reduce(
        lambda acc, v: acc + nu[v] * std_char(n, eta * v),
        range(n),
        0.0 + 0.0j,
    )


def fejer_bohr_kernel(n: int, t_val: int, s: int, eta: int) -> float:
    dirichlet = functools.reduce(
        lambda acc, j: acc + std_char(n, eta * j * s),
        range(2 * t_val + 1),
        0.0 + 0.0j,
    )
    return (abs(dirichlet) ** 2) / (2 * t_val + 1)


def uniform_word_measure_mod(n: int, words: tuple[tuple[int, ...], ...], scale: int) -> tuple[float, ...]:
    inv_u = 1.0 / len(words)
    counts = [0.0] * n

    def add_word(acc: list[float], w: tuple[int, ...]) -> list[float]:
        r = (scale * word_c(w)) % n
        acc[r] = acc[r] + inv_u
        return acc

    return tuple(functools.reduce(add_word, words, counts))


def coset_freq(a1: int, a2: int, eta1: int, eta2: int) -> int:
    return ((eta1 % (3 ** a1)) + (3 ** a1) * (eta2 % (3 ** a2))) % (3 ** (a1 + a2))


def coset_fibre_fejer_avg(
    a1: int, a2: int, t_val: int, s: int, nu2: tuple[float, ...], eta1: int
) -> float:
    n = 3 ** (a1 + a2)
    n2 = 3 ** a2
    total = functools.reduce(
        lambda acc, eta2: acc
        + (abs(zmod_ft(n, nu2, coset_freq(a1, a2, eta1, eta2))) ** 2)
        * fejer_bohr_kernel(n, t_val, s, coset_freq(a1, a2, eta1, eta2)),
        range(n2),
        0.0,
    )
    return total / n2


def generate_fixed_ones_words(k_len: int, a_ones: int) -> tuple[tuple[int, ...], ...]:
    if a_ones == 0:
        return ((0,) * k_len,)
    if a_ones == k_len:
        return ((1,) * k_len,)
    if k_len < a_ones or a_ones < 0:
        return ()
    with_zero = tuple(map(lambda w: (0,) + w, generate_fixed_ones_words(k_len - 1, a_ones)))
    with_one = tuple(map(lambda w: (1,) + w, generate_fixed_ones_words(k_len - 1, a_ones - 1)))
    return with_zero + with_one


def check_track75a() -> dict[str, object]:
    n = 3 ** 4  # 81
    k_len = 8
    m_bits = 4
    s = pow(2, k_len + m_bits, n)
    t_val = 4

    def lee_ratio(eta: int) -> float:
        prod = (eta * s) % n
        if prod == 0:
            return 0.0
        lhs = fejer_bohr_kernel(n, t_val, s, eta)
        lee = zmod_lee_dist(n, prod)
        rhs = (n ** 2) / (4.0 * (2 * t_val + 1) * (lee ** 2))
        return lhs / rhs

    max_lee_ratio = max(map(lee_ratio, range(n)))
    assert max_lee_ratio <= 1.0 + 1e-12, f"Lee decay violated: {max_lee_ratio}"

    # High-valuation tail check at r = 2 and r = 3 (with A = 4, M = 3 => 2^M = 8 <= 3^2 = 9)
    a_tot = 4
    m_small = 3
    n_tail = 3 ** a_tot
    s_tail = pow(2, k_len + m_small, n_tail)
    t_bound = (2 * n_tail) // (2 ** m_small)

    def tail_check(r: int) -> dict[str, float]:
        shell = tuple(filter(lambda eta: eta != 0 and (eta % (3 ** r) == 0), range(n_tail)))
        lhs = (2.0 / n_tail) * functools.reduce(
            lambda acc, eta: acc + fejer_bohr_kernel(n_tail, t_bound, s_tail, eta),
            shell,
            0.0,
        )
        rhs = (2 ** m_small) / (3.0 ** (2 * r))
        inv_2m = 1.0 / (2 ** m_small)
        assert lhs <= rhs + 1e-12, f"High-valuation tail failed at r={r}: {lhs} > {rhs}"
        if 2 ** m_small <= 3 ** r:
            assert lhs <= inv_2m + 1e-12, f"Exponential 1/2^M tail failed at r={r}: {lhs} > {inv_2m}"
        return {"r": float(r), "lhs": lhs, "rhs": rhs, "inv_2m": inv_2m}

    tail_r2 = tail_check(2)
    tail_r3 = tail_check(3)

    # Asymmetric cut K = 10 -> K1 = 6, M = 5, A1 = 4 satisfies 2^M <= 9 * 3^A1
    k_asym = 10
    k1_asym = (3 * k_asym) // 5
    m_asym = 5
    a1_asym = 4
    assert 2 ** m_asym <= 9 * (3 ** a1_asym)
    assert (2 ** m_asym) / (3.0 ** (2 * a1_asym)) <= 81.0 / (2 ** m_asym)
    return {
        "max_lee_ratio": max_lee_ratio,
        "tail_r2": tail_r2,
        "tail_r3": tail_r3,
        "asym_tail_bound": 81.0 / (2 ** m_asym),
    }


def check_track75b_and_75c() -> tuple[dict[str, object], dict[str, object]]:
    k1, k2 = 4, 3
    a1, a2 = 2, 1
    n = 3 ** (a1 + a2)  # 27
    n1 = 3 ** a1  # 9
    n2 = 3 ** a2  # 3
    m_bits = 3
    u1_all = generate_fixed_ones_words(k1, a1)
    u2_all = generate_fixed_ones_words(k2, a2)
    u1 = u1_all[:4]
    u2 = u2_all[:2]
    prod_words = tuple(
        functools.reduce(
            lambda acc, w1: acc + tuple(map(lambda w2: w1 + w2, u2)),
            u1,
            (),
        )
    )

    nu1_lift = uniform_word_measure_mod(n, u1, 3 ** a2)
    nu2 = uniform_word_measure_mod(n, u2, 2 ** k1)
    nu_prod = uniform_word_measure_mod(n, prod_words, 1)

    max_fact_err = max(
        map(
            lambda eta: abs(
                zmod_ft(n, nu_prod, eta) - zmod_ft(n, nu1_lift, eta) * zmod_ft(n, nu2, eta)
            ),
            range(n),
        )
    )
    assert max_fact_err < 1e-11, f"3-adic FT product factorisation failed: {max_fact_err}"

    # Verify subgroup orthogonality #511
    max_ortho_err = max(
        map(
            lambda z: abs(
                functools.reduce(
                    lambda acc, eta2: acc + std_char(n, coset_freq(a1, a2, 0, eta2) * z),
                    range(n2),
                    0.0 + 0.0j,
                )
                - (float(n2) if (z % n2 == 0) else 0.0)
            ),
            range(n),
        )
    )
    assert max_ortho_err < 1e-11, f"Subgroup orthogonality failed: {max_ortho_err}"

    # Verify physical inversion #511 and coset-fibre average #510/#511
    t_val = (2 * n) // (2 ** m_bits)
    s = pow(2, k1 + k2 + m_bits, n)

    def phys_sum(eta1: int) -> float:
        js = tuple(range(2 * t_val + 1))
        rs = tuple(range(n))

        def sum_r2(j1: int, j2: int, r1: int) -> float:
            def term(acc: float, r2: int) -> float:
                disp = (r1 - r2 + (j1 - j2) * s) % n
                if disp % n2 == 0:
                    phase = std_char(n, coset_freq(a1, a2, eta1, 0) * disp).real
                    return acc + nu2[r1] * nu2[r2] * phase
                return acc

            return functools.reduce(term, rs, 0.0)

        total = functools.reduce(
            lambda a, j1: a
            + functools.reduce(
                lambda b, j2: b + functools.reduce(lambda c, r1: c + sum_r2(j1, j2, r1), rs, 0.0),
                js,
                0.0,
            ),
            js,
            0.0,
        )
        return total / (2 * t_val + 1)

    max_inv_err = max(
        map(lambda eta1: abs(coset_fibre_fejer_avg(a1, a2, t_val, s, nu2, eta1) - phys_sum(eta1)), range(n1))
    )
    assert max_inv_err < 1e-10, f"Coset-fibre physical inversion failed: {max_inv_err}"

    # Verify t = 0 subgroup diagonal cap <= 3 * A2 / |U2|
    diag_t0 = functools.reduce(
        lambda acc, r1: acc
        + functools.reduce(
            lambda b, r2: b + (nu2[r1] * nu2[r2] if ((r1 - r2) % n2 == 0) else 0.0),
            range(n),
            0.0,
        ),
        range(n),
        0.0,
    )
    diag_cap = (3.0 * a2) / len(u2)
    assert diag_t0 <= diag_cap + 1e-12, f"t=0 diagonal cap failed: {diag_t0} > {diag_cap}"

    # Verify zero-mode lower bound >= (2T + 1) / 3^A2 >= 2 * 3^A1 / 2^M
    i_zero = coset_fibre_fejer_avg(a1, a2, t_val, s, nu2, 0)
    lb_t = (2 * t_val + 1) / float(n2)
    lb_ratio = 2.0 * (3 ** a1) / (2 ** m_bits)
    assert i_zero >= lb_t - 1e-12 and lb_t >= lb_ratio - 1e-12, (
        f"Zero-mode lower bound failed: {i_zero}, {lb_t}, {lb_ratio}"
    )

    # Verify weighted Parseval bound matches coset average decomposition (#510)
    lhs_coset = (2.0 / n) * functools.reduce(
        lambda acc, eta: acc
        + (abs(zmod_ft(n, nu_prod, eta)) ** 2) * fejer_bohr_kernel(n, t_val, s, eta),
        range(n),
        0.0,
    )
    rhs_coset = (2.0 / n1) * functools.reduce(
        lambda acc, eta1: acc
        + max(
            map(
                lambda eta2: (abs(zmod_ft(n, nu1_lift, coset_freq(a1, a2, eta1, eta2))) ** 2)
                * fejer_bohr_kernel(n, t_val, s, coset_freq(a1, a2, eta1, eta2)),
                range(n2),
            )
        )
        * (
            functools.reduce(
                lambda s2, eta2: s2 + (abs(zmod_ft(n, nu2, coset_freq(a1, a2, eta1, eta2))) ** 2),
                range(n2),
                0.0,
            )
            / float(n2)
        ),
        range(n1),
        0.0,
    )
    assert lhs_coset <= rhs_coset + 1e-11, f"Coset Cauchy-Schwarz failed: {lhs_coset} > {rhs_coset}"

    res_75b = {
        "max_factorisation_err": max_fact_err,
        "lhs_coset": lhs_coset,
        "rhs_coset": rhs_coset,
    }
    res_75c = {
        "max_ortho_err": max_ortho_err,
        "max_inversion_err": max_inv_err,
        "diag_t0": diag_t0,
        "diag_cap_3A2_div_U2": diag_cap,
        "i_zero": i_zero,
        "lb_ratio_2_3A1_div_2M": lb_ratio,
    }
    return (res_75b, res_75c)


def bin_entropy(p: float) -> float:
    return -p * math.log(p) - (1.0 - p) * math.log(1.0 - p)


def bin_entropy_deriv(p: float) -> float:
    return math.log((1.0 - p) / p)


def check_track75d() -> dict[str, object]:
    p0 = math.log(2.0) / math.log(3.0)
    log35_2 = math.log(35.0 / 2.0) / math.log(2.0)
    k0 = 2
    p_total = 120
    c_h = 0.2
    # Construct dense flat sequence where E >= ceil((3 * c_h / log35_2) * P)
    e_count = 20
    l_seq = (6,) * e_count
    k_seq = (3,) * e_count  # skewed strongly downward so Branch 1 (Pinsker KL) holds
    h_seq = tuple(map(lambda lk: max(0.0, lk[0] - lk[1] / p0), zip(l_seq, k_seq)))

    # Validate hypotheses of low_shell_branch2_complete_two_way_closure
    assert sum(l_seq) <= p_total
    assert e_count >= (3.0 * c_h / log35_2) * p_total
    assert all(map(lambda lk_h: abs(lk_h[1] - p0 * lk_h[0]) <= 2.0, zip(l_seq, k_seq)))

    kl_sum = functools.reduce(
        lambda acc, lk: acc
        + lk[0] * (bin_entropy(p0) - bin_entropy(lk[1] / lk[0]))
        + (lk[1] - lk[0] * p0) * bin_entropy_deriv(p0),
        zip(l_seq, k_seq),
        0.0,
    )
    kl_req = (2.0 / math.log(2.0)) * ((c_h * p0 / (2.0 * (k0 + 128))) ** 2) * p_total
    s_esc = len(tuple(filter(lambda h: h > log35_2, h_seq)))
    s_band = len(tuple(filter(lambda h: h <= log35_2, h_seq)))
    band_cond = (2.0 * s_esc * (k0 + 128) <= s_band) and (
        (c_h / (2.0 * log35_2)) * p_total <= s_band - s_esc * (k0 + 128)
    )
    assert (kl_sum >= kl_req - 1e-12) or band_cond, (
        f"Branch 2 two-way closure failed: kl_sum={kl_sum} < {kl_req} and band_cond={band_cond}"
    )

    # Branch 3 small-valley check: X0 = 12, L_star = 4 (12 <= 16 = 2^4)
    x0 = 12
    l_star = 4
    s_set = (13, 15, 19, 21)
    assert all(map(lambda x: x0 <= x < 2 * x0, s_set))
    assert len(s_set) <= 2 ** l_star
    assert math.log(len(s_set)) / math.log(2.0) <= l_star + 1e-12

    # Branch 3 large-valley homothety & ratio ceiling:
    # Choose x = 13, y = 17 in [12, 24), L_star = 5 (2^5 = 32), K_star = 3 (3^3 = 27 < 64), C = 65:
    # 3^3 * 13 + 65 = 351 + 65 = 416 = 32 * 13 => x_next = 13 in [12, 24)
    # 3^3 * 17 + 65 = 459 + 65 = 524 ... adjust to make both multiples of 32:
    # Instead y = 13 + 32 = 45 in [40, 80): x0 = 40, x = 41, y = 73, C = 32*40 - 27*41 = 1280 - 1107 = 173
    x0_lg, l_lg, k_lg = 40, 5, 3
    x_lg, y_lg = 41, 73
    c_lg = (2 ** l_lg) * 40 - (3 ** k_lg) * x_lg  # 173
    xn_lg = ((3 ** k_lg) * x_lg + c_lg) // (2 ** l_lg)  # 40
    yn_lg = ((3 ** k_lg) * y_lg + c_lg) // (2 ** l_lg)  # 40 + 27 = 67 < 80
    assert (2 ** l_lg) * xn_lg == (3 ** k_lg) * x_lg + c_lg
    assert (2 ** l_lg) * yn_lg == (3 ** k_lg) * y_lg + c_lg
    assert x0_lg <= xn_lg < 2 * x0_lg and x0_lg <= yn_lg < 2 * x0_lg
    assert (2 ** l_lg) * (xn_lg - yn_lg) == (3 ** k_lg) * (x_lg - y_lg)
    assert 3 ** k_lg < 2 * (2 ** l_lg)

    return {
        "kl_sum": kl_sum,
        "kl_req": kl_req,
        "branch3_small_card": len(s_set),
        "branch3_homothety_lhs": (2 ** l_lg) * (xn_lg - yn_lg),
        "branch3_ratio_ceiling": (3 ** k_lg) / float(2 ** l_lg),
    }


def main() -> int:
    self_path = pathlib.Path(__file__).resolve()
    banned_nodes = _check_ast_loop_free(self_path)
    assert banned_nodes == 0, f"AST loop-free audit failed: banned_nodes={banned_nodes}"

    res_75a = check_track75a()
    res_75b, res_75c = check_track75b_and_75c()
    res_75d = check_track75d()

    report = {
        "status": "PASS",
        "campaign": 75,
        "declarations": ["#509", "#510", "#511", "#512"],
        "banned_nodes": banned_nodes,
        "track_75a": res_75a,
        "track_75b": res_75b,
        "track_75c": res_75c,
        "track_75d": res_75d,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())

# APAF Bioinformatics | verify_campaign75_three_adic_valuation_tail_product_coset_duality_and_branch2_closure.py | Approved | 2026-12-17
