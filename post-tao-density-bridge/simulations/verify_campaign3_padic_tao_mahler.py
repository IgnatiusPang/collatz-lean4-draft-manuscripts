#!/usr/bin/env python3
"""AST Loop-Free Functional Pre-Flight Verifier for Campaign 3:
1. Lattice-reduced 2-log Pade margins across odd primes 5 <= p <= 59.
2. Exact integer Laurent interpolation matrix witness (S=6749, A=7, p=5).
3. Exact Fraction Syracuse renewal Markov operator memory erasure on ZMod(3^N).
4. Foil F2 (3n + 5) Hankel rank-5 rational worldsheet witness vs rank <= 1 (3n + 1).

Strictly zero `for`, `while`, or comprehension/generator AST nodes.
"""

from __future__ import annotations

import ast
import functools
import itertools
import json
import math
import pathlib
from fractions import Fraction
from typing import Any

import numpy as np
import sympy as sp


SIM_DIR: pathlib.Path = pathlib.Path(__file__).resolve().parent


def vp(n: int, p: int) -> int:
    """Compute exact p-adic valuation v_p(n) via tail recursion (loop-free)."""
    m = abs(n)
    if m == 0:
        return -1

    def strip(val: int, acc: int) -> int:
        if val % p != 0:
            return acc
        return strip(val // p, acc + 1)

    return strip(m, 0)


def odd_primes_5_to_59() -> tuple[int, ...]:
    """Return all odd primes in [5, 59] without loops or comprehensions."""
    def is_prime(p: int) -> bool:
        return p >= 2 and all(map(lambda d: p % d != 0, range(2, math.isqrt(p) + 1)))

    return tuple(filter(is_prime, range(5, 60, 2)))


def check_lattice_reduced_pade_margins() -> dict[str, Any]:
    """Verify 2D lattice-reduced Pade margins across odd primes 5 <= p <= 59."""
    rs_grid = tuple(
        filter(
            lambda rs: not (rs[0] == 0 and rs[1] == 0),
            itertools.product(range(-20, 21), range(-15, 16)),
        )
    )

    def frac_pow23(r: int, s: int) -> Fraction:
        num = (2 ** r if r >= 0 else 1) * (3 ** s if s >= 0 else 1)
        den = (1 if r >= 0 else 2 ** (-r)) * (1 if s >= 0 else 3 ** (-s))
        return Fraction(num, den)

    def analyse_prime(p: int) -> tuple[str, dict[str, Any]]:
        def mk_cand(rs: tuple[int, int]) -> tuple[int, int, int, Fraction] | None:
            r, s = rs
            u = frac_pow23(r, s)
            if (u.numerator - u.denominator) % p == 0 or (u.numerator + u.denominator) % p == 0:
                return (max(u.numerator, u.denominator), r, s, u)
            return None

        cands = sorted(filter(None, map(mk_cand, rs_grid)), key=lambda item: item[0])
        h1, r1, s1, u1 = cands[0]
        indep = tuple(filter(lambda item: r1 * item[2] - item[1] * s1 != 0, cands[1:]))
        h2, r2, s2, u2 = indep[0]
        max_h = max(h1, h2)
        ratio = float(p ** 3) / float(max_h)
        assert ratio >= 30.0, f"Prime p={p} ratio {ratio:.2f} < 30.0"
        return (
            str(p),
            {
                "u1": str(u1),
                "u2": str(u2),
                "r1_s1": [r1, s1],
                "r2_s2": [r2, s2],
                "max_height": max_h,
                "p_cubed": p ** 3,
                "margin_ratio": round(ratio, 4),
            },
        )

    per_prime = dict(map(analyse_prime, odd_primes_5_to_59()))
    naive_p17_fail = max(2 ** 4, 3 ** 8) > 17 ** 3
    assert naive_p17_fail
    assert per_prime["17"]["margin_ratio"] > 300.0
    assert per_prime["31"]["margin_ratio"] > 900.0
    min_ratio = min(map(lambda entry: entry["margin_ratio"], per_prime.values()))
    return {
        "primes_checked": len(per_prime),
        "min_margin_ratio": min_ratio,
        "p17_naive_single_base_fails": naive_p17_fail,
        "p17_reduced_ratio": per_prime["17"]["margin_ratio"],
        "p31_reduced_ratio": per_prime["31"]["margin_ratio"],
        "per_prime": per_prime,
    }


def check_laurent_interpolation_witness() -> dict[str, Any]:
    """Verify exact integer Laurent interpolation witness at S=6749, A=7, p=5."""
    s_val, a_val, p_val = 6749, 7, 5
    l_bound, k_bound, r_bound = 2, 3, 3
    d_val = p_val - 1
    v5_diff = vp((1 << s_val) - (3 ** a_val), p_val)
    assert v5_diff == 8, f"Expected v5(2^6749 - 3^7) = 8, got {v5_diff}"

    rows = tuple(itertools.product(range(l_bound + 1), range(l_bound + 1)))
    cols = tuple(itertools.product(range(k_bound), range(r_bound)))

    def matrix_entry(ij: tuple[int, int], kr: tuple[int, int]) -> int:
        i, j = ij
        k, r = kr
        return math.comb(i * a_val + j * s_val, k) * (((2 ** (d_val * i)) * (3 ** (d_val * j))) ** r)

    mat_rows = list(map(lambda ij: list(map(lambda kr: matrix_entry(ij, kr), cols)), rows))
    det_val = int(sp.Matrix(mat_rows).det())
    assert det_val != 0
    v5_det = vp(det_val, p_val)
    assert v5_det == 27, f"Expected v5(det M) = 27, got {v5_det}"
    log10_det = round(math.log10(abs(det_val)), 2)
    assert abs(log10_det - 69.51) < 0.02
    return {
        "S": s_val,
        "A": a_val,
        "p": p_val,
        "L": l_bound,
        "K": k_bound,
        "R": r_bound,
        "v5_two_pow_sub_three_pow": v5_diff,
        "det_nonzero": True,
        "v5_det": v5_det,
        "log10_abs_det": log10_det,
    }


def frac_matmul(a_mat: tuple[tuple[Fraction, ...], ...], b_mat: tuple[tuple[Fraction, ...], ...]) -> tuple[tuple[Fraction, ...], ...]:
    """Exact Fraction matrix multiplication without imperative loops."""
    dim = len(a_mat)
    return tuple(
        map(
            lambda i: tuple(
                map(
                    lambda j: functools.reduce(
                        lambda acc, t: acc + a_mat[i][t] * b_mat[t][j],
                        range(dim),
                        Fraction(0, 1),
                    ),
                    range(dim),
                )
            ),
            range(dim),
        )
    )


def frac_matpow(mat: tuple[tuple[Fraction, ...], ...], power: int) -> tuple[tuple[Fraction, ...], ...]:
    """Exact Fraction matrix power via repeated multiplication."""
    dim = len(mat)
    ident = tuple(map(lambda i: tuple(map(lambda j: Fraction(1 if i == j else 0, 1), range(dim))), range(dim)))
    return functools.reduce(lambda acc, _: frac_matmul(acc, mat), range(power), ident)


def build_exact_syracuse_operator(n_mod: int) -> tuple[tuple[Fraction, ...], ...]:
    """Build exact period-folded Syracuse renewal Markov matrix P_N on ZMod(3^N)."""
    mod = 3 ** n_mod
    per = 2 * (3 ** (n_mod - 1))
    denom = (1 << per) - 1

    def column_for_x(x_val: int) -> tuple[Fraction, ...]:
        def add_k(acc: tuple[Fraction, ...], k: int) -> tuple[Fraction, ...]:
            w_k = Fraction(1 << (per - k), denom)
            inv2k = pow(2, -k, mod)
            y_val = ((3 * x_val + 1) * inv2k) % mod
            return tuple(map(lambda idx: acc[idx] + (w_k if idx == y_val else Fraction(0, 1)), range(mod)))

        zeros = tuple(itertools.repeat(Fraction(0, 1), mod))
        return functools.reduce(add_k, range(1, per + 1), zeros)

    cols = tuple(map(column_for_x, range(mod)))
    return tuple(map(lambda row_idx: tuple(map(lambda col_idx: cols[col_idx][row_idx], range(mod))), range(mod)))


def compute_stationary_pi_float_and_eig(n_mod: int) -> tuple[list[float], float, float, float]:
    """Compute stationary vector and second-largest eigenvalue magnitude for N=4 via float operator."""
    mod = 3 ** n_mod
    per = 2 * (3 ** (n_mod - 1))
    inv2_base = pow(2, -1, mod)
    geom_norm = 1.0 - 2.0 ** (-per)

    def weights_inv2(k_rem: int, cur_w: float, cur_inv: int, acc: list[tuple[float, int]]) -> list[tuple[float, int]]:
        if k_rem > per:
            return acc
        return weights_inv2(k_rem + 1, cur_w * 0.5, (cur_inv * inv2_base) % mod, acc + [(cur_w, cur_inv)])

    terms = weights_inv2(1, 0.5 / geom_norm, inv2_base, [])
    mat = np.zeros((mod, mod), dtype=np.float64)

    def populate_x(x_val: int) -> None:
        base = (3 * x_val + 1) % mod
        tuple(map(lambda term: mat.__setitem__(((base * term[1]) % mod, x_val), mat[(base * term[1]) % mod, x_val] + term[0]), terms))

    tuple(map(populate_x, range(mod)))
    mat_n = np.linalg.matrix_power(mat, n_mod)
    pi_vec = mat_n[:, 0]
    eigs = sorted(map(lambda z: float(abs(z)), np.linalg.eigvals(mat)), reverse=True)
    second_eig = eigs[1]
    e2_scaled = float(mod) * float(np.sum(pi_vec ** 2))
    phi = float(2 * (3 ** (n_mod - 1)))
    entropy = float(-np.sum(np.where(pi_vec > 0.0, pi_vec * np.log(np.where(pi_vec > 0.0, pi_vec, 1.0)), 0.0)))
    norm_ent = entropy / math.log(phi)
    return (list(map(lambda x: round(float(x), 8), pi_vec[:6])), second_eig, e2_scaled, norm_ent)


def check_syracuse_renewal_memory_erasure() -> dict[str, Any]:
    """Verify exact N-step rank-1 erasure, coarse E2 floor > 5/3, and rising conditional entropy."""
    def check_exact_n(n_mod: int) -> tuple[str, dict[str, Any]]:
        mod = 3 ** n_mod
        phi = 2 * (3 ** (n_mod - 1))
        p_mat = build_exact_syracuse_operator(n_mod)
        p_pow_n = frac_matpow(p_mat, n_mod)
        pi_col = tuple(map(lambda y: p_pow_n[y][0], range(mod)))
        rank1_exact = all(map(lambda x: all(map(lambda y: p_pow_n[y][x] == pi_col[y], range(mod))), range(mod)))
        assert rank1_exact, f"P_{n_mod}^{n_mod} failed exact rank-1 collapse"
        assert sum(pi_col, Fraction(0, 1)) == Fraction(1, 1)
        assert all(map(lambda y: pi_col[y] == Fraction(0, 1) if y % 3 == 0 else True, range(mod)))
        e2_exact = sum(map(lambda c: c * c, pi_col), Fraction(0, 1))
        scaled_e2 = mod * e2_exact
        assert scaled_e2 >= Fraction(5, 3)
        entropy = -sum(map(lambda c: float(c) * math.log(float(c)), filter(lambda c: c > 0, pi_col)))
        norm_ent = entropy / math.log(float(phi))

        p_float = np.array(list(map(lambda row: list(map(float, row)), p_mat)), dtype=np.float64)
        eigs = sorted(map(lambda z: float(abs(z)), np.linalg.eigvals(p_float)), reverse=True)
        second_eig = eigs[1] if len(eigs) > 1 else 0.0
        assert second_eig < 1e-4
        return (
            f"N={n_mod}",
            {
                "exact_fraction_rank1": rank1_exact,
                "second_eig_abs": second_eig,
                "scaled_3N_E2_exact": str(scaled_e2),
                "scaled_3N_E2_float": round(float(scaled_e2), 4),
                "normalised_entropy": round(norm_ent, 4),
            },
        )

    exact_results = dict(map(check_exact_n, (1, 2, 3)))
    _, eig4, e2_4, ent4 = compute_stationary_pi_float_and_eig(4)
    assert eig4 < 1e-4
    assert e2_4 > 5.0 / 3.0
    assert exact_results["N=2"]["normalised_entropy"] < exact_results["N=3"]["normalised_entropy"] < ent4
    return {
        "exact_N1_to_N3": exact_results,
        "N=4": {
            "second_eig_abs": eig4,
            "scaled_3N_E2_float": round(e2_4, 4),
            "normalised_entropy": round(ent4, 4),
        },
        "entropy_monotone_increasing_N2_to_N4": True,
    }


def check_foil_f2_hankel_witness() -> dict[str, Any]:
    """Verify Foil F2 (d = 5) invariance chi_5(2k+1) = chi_5(6k+8) and exact Hankel rank 5."""
    def chi5(n: int) -> int:
        return 0 if n == 0 else (1 if n % 5 == 0 else 0)

    odd_inv_ok = all(map(lambda k: chi5(2 * k + 1) == chi5(6 * k + 8), range(100)))
    even_inv_ok = all(map(lambda m: chi5(2 * m) == chi5(m), range(1, 100)))
    assert odd_inv_ok and even_inv_ok and chi5(0) == 0

    h5 = sp.Matrix(list(map(lambda i: list(map(lambda j: chi5(1 + i + j), range(5))), range(5))))
    h6 = sp.Matrix(list(map(lambda i: list(map(lambda j: chi5(1 + i + j), range(6))), range(6))))
    det5 = int(h5.det())
    det6 = int(h6.det())
    assert det5 == 1 and det6 == 0
    return {
        "chi5_is_gen_collatz_invariant_d5_up_to_100": True,
        "det_H5_shifted_from_1": det5,
        "det_H6_shifted_from_1": det6,
        "exact_hankel_rank": 5,
    }


def assert_ast_loop_free(py_path: pathlib.Path) -> int:
    """Assert zero imperative loops or comprehensions in the verifier AST."""
    forbidden = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    violations = tuple(filter(lambda node: isinstance(node, forbidden), ast.walk(tree)))
    assert not violations, f"AST loop violations in {py_path.name}: {violations}"
    return 0


def main() -> None:
    """Execute all Campaign 3 pre-flight checks and save JSON report."""
    summary: dict[str, Any] = {
        "suite": "campaign3-preflight",
        "ast_loop_violations": assert_ast_loop_free(pathlib.Path(__file__).resolve()),
        "pillar1_lattice_pade_margins": check_lattice_reduced_pade_margins(),
        "pillar1_laurent_witness": check_laurent_interpolation_witness(),
        "pillar2_syracuse_renewal_erasure": check_syracuse_renewal_memory_erasure(),
        "pillar3_foil_f2_d5_hankel_rank5": check_foil_f2_hankel_witness(),
        "status": "PASSED",
    }
    out_path = SIM_DIR / "campaign3_padic_tao_mahler_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        f"CAMPAIGN3_PREFLIGHT_VERIFICATION_PASSED: "
        f"min_pade_ratio={summary['pillar1_lattice_pade_margins']['min_margin_ratio']}, "
        f"v5_det={summary['pillar1_laurent_witness']['v5_det']}, "
        f"rank1_N1_3=True, F2_hankel_rank=5"
    )


if __name__ == "__main__":
    main()
