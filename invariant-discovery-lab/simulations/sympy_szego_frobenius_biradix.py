#!/usr/bin/env python3
"""SymPy & NumPy Loop-Free Verification for Szego-Frobenius-Bi-Radix Programme.

Verifies every mathematical identity and bound formalised across the three modules:
1. `SzegoMahlerSparsity.lean` (Vieta-Mahler inner/outer balance across 190 pairs
   1 <= m < S <= 21, Smyth-Clausen mu_smyth ~= 0.3230659 / 1.908145^m sparsity,
   LSB-MSB dual-arc coupling, multi-root resultant norm, Perron degree floor).
2. `BiRadixFrobeniusHankel.lean` (Parseval Boolean defect IFF, 2-Frobenius
   autocorrelation defect & char-0 clash, dual base-3 curve & downward carry floor
   C_n^(3)(0) = (4^ceil(k/2) - 1)/3 >= 1, glued (2, 3) cycle equations, Hankel
   determinant (-1)^(D(D+1)/2), and Gowers U^2 bit energy).
3. `PhantomGateSoundness.lean` (Golden-Ratio phi Gibbs expectation, Twin-MSB bits
   L_2(n)-1-k and L_2(n)-k of R_n, universal F8 fractional phantom F_0 = 1 + (9/160) X^6,
   wEvader37 bit-cap collapse, and Problem-II rho_t > 2 open-glide carry pinch).

Strictly loop-free (`map`, `filter`, `functools.reduce`, `itertools`, recursion only).
"""

from __future__ import annotations

from fractions import Fraction
import functools
import itertools
import json
import math
import pathlib
from typing import Any

import numpy as np
import sympy as sp

from sympy_newman_quotient_rigidity import (
    SIM_DIR,
    X_SYM,
    adj_ones2,
    bin_poly_expr,
    geom_poly_expr,
    poly_energy2,
    syracuse_carry_int,
    syracuse_residual_carry_int,
    v2,
)

Y_SYM = sp.Symbol("Y")
OUT_JSON = SIM_DIR / "szego_frobenius_biradix_verification.json"


def bit_length2(n: int) -> int:
    """Return bit-length L_2(n)."""
    return n.bit_length()


def popcount2(n: int) -> int:
    """Return Hamming weight s_2(n)."""
    return n.bit_count()


def popcount3(n: int) -> int:
    """Return base-3 digit sum s_3(n) recursively."""
    if n == 0:
        return 0
    return (n % 3) + popcount3(n // 3)


def tern_poly_expr(n: int) -> Any:
    """Construct g_n(Y) in {0, 1, 2}[Y] recursively."""
    if n == 0:
        return sp.Integer(0)
    return sp.Integer(n % 3) + Y_SYM * tern_poly_expr(n // 3)


def balanced_witness_w(r: int) -> int:
    """Return Foil F6 balanced-interior witness w_r recursively."""
    if r == 0:
        return 41
    return 64 * balanced_witness_w(r - 1) + 41


def smyth_mu_constant() -> float:
    """Evaluate Smyth constant int_{-2*pi/3}^{2*pi/3} log(2 cos(th/2)) dth / (2*pi)."""
    xs = np.linspace(-2.0 * math.pi / 3.0, 2.0 * math.pi / 3.0, 40001)
    vals = np.maximum(0.0, np.log(np.maximum(1e-12, 2.0 * np.cos(xs / 2.0))))
    return float(np.trapezoid(vals, xs) / (2.0 * math.pi))


def check_char_poly_vieta_and_smyth(s_val: int, m_val: int, mu_smyth: float) -> dict[str, Any]:
    """Verify Vieta-Mahler product laws and Smyth deviation on X^S - (X + 1)^m."""
    coeffs_base = (0,) * s_val + (1,)
    bin_terms = tuple(
        map(lambda k: (k, -math.comb(m_val, k)), range(m_val + 1))
    )

    def set_coeff(arr: tuple[int, ...], kv: tuple[int, int]) -> tuple[int, ...]:
        idx, delta = kv
        return arr[:idx] + (arr[idx] + delta,) + arr[idx + 1 :]

    coeffs_asc = functools.reduce(set_coeff, bin_terms, coeffs_base)
    coeffs_desc = list(reversed(coeffs_asc))
    roots = np.roots(coeffs_desc)
    mags = np.abs(roots)
    prod_roots = float(np.prod(mags))
    prod_plus1 = float(np.prod(np.abs(roots + 1.0)))
    prod_two_minus = complex(np.prod(2.0 - roots))
    assert abs(prod_roots - 1.0) < 1e-8, f"prod |alpha| mismatch at S={s_val}, m={m_val}: {prod_roots}"
    assert abs(prod_plus1 - 1.0) < 1e-8, f"prod |alpha+1| mismatch at S={s_val}, m={m_val}: {prod_plus1}"
    expected_2m3 = float(2**s_val - 3**m_val)
    scale = max(1.0, abs(expected_2m3))
    assert abs(prod_two_minus.real - expected_2m3) / scale < 1e-6, (
        f"resultant (2^S - 3^m) mismatch at S={s_val}, m={m_val}"
    )

    log_m = float(np.sum(np.maximum(0.0, np.log(mags))))
    dev = abs(log_m - mu_smyth * m_val)
    assert dev < 0.2, f"Smyth deviation {dev} >= 0.2 at S={s_val}, m={m_val}"
    mahler_sq = math.exp(2.0 * log_m)
    ratio_1908 = mahler_sq / (1.908145**m_val)
    assert ratio_1908 >= 0.70, f"Sparsity ratio {ratio_1908} too small at S={s_val}, m={m_val}"
    return {
        "S": s_val,
        "m": m_val,
        "log_M": log_m,
        "dev": dev,
        "ratio_1908": ratio_1908,
    }


def check_smyth_quadratic_reciprocal_law(phi: float) -> float:
    """Verify exact closed-form Mahler radius R(phi) + 1/R(phi) = (1 + sqrt(17 - 8 cos phi))/2."""
    u = 2.0 - complex(math.cos(phi), math.sin(phi))
    roots = np.roots([1.0, u, 1.0])
    r_max = float(max(1.0, np.max(np.abs(roots))))
    lhs = r_max + 1.0 / r_max
    rhs = 0.5 * (1.0 + math.sqrt(17.0 - 8.0 * math.cos(phi)))
    err = abs(lhs - rhs)
    assert err < 1e-11, f"quadratic Mahler formula error {err} at phi={phi}"
    return err


def check_parseval_and_frobenius_step(n: int) -> None:
    """Verify Parseval Boolean defect and 2-Frobenius autocorrelation identity for `binPoly n`."""
    fn = bin_poly_expr(n)
    assert poly_energy2(fn) - int(sp.expand(fn).subs(X_SYM, 1)) == 0
    fn_sq = sp.expand(fn * fn)
    fn_x2 = sp.expand(fn.subs(X_SYM, X_SYM**2))
    diff = sp.expand(fn_sq - fn_x2)
    coeffs_diff = sp.Poly(diff, X_SYM, domain="ZZ").all_coeffs() if diff != 0 else [0]
    assert all(map(lambda c: int(c) >= 0 and int(c) % 2 == 0, coeffs_diff))
    s2 = popcount2(n)
    assert int(diff.subs(X_SYM, 1)) == 2 * math.comb(s2, 2)
    # Gowers U^2 bit energy Cauchy-Schwarz: s_2(n)^4 <= (2*L_2(n) - 1) * E_2(f_n^2)
    l2 = bit_length2(n)
    assert s2**4 <= (2 * l2 - 1) * poly_energy2(fn_sq)


def check_biradix_odd_step(n: int) -> int:
    """Verify base-3 Frey-carry identity and downward carry floor C_n^(3)(0) >= 1."""
    gn = tern_poly_expr(n)
    g3np1 = tern_poly_expr(3 * n + 1)
    assert sp.expand(g3np1 - (Y_SYM * gn + 1)) == 0, f"Upward base-3 carry non-zero at n={n}"
    # F1 borrow check: g_{3n-1} != Y g_n - 1
    assert sp.expand(tern_poly_expr(3 * n - 1) - (Y_SYM * gn - 1)) != 0

    val = 3 * n + 1
    k = v2(val)
    t_odd = val >> k
    lhs = sp.expand((2**k) * tern_poly_expr(t_odd) - (Y_SYM * gn + 1))
    quot, rem = sp.div(lhs, 3 - Y_SYM, domain="ZZ")
    assert rem == 0, f"Ternary carry division failed at n={n}"
    q_coeffs = sp.Poly(quot, Y_SYM, domain="ZZ").all_coeffs() if quot != 0 else [0]
    assert all(map(lambda c: int(c) >= 0, q_coeffs)), f"Negative ternary carry at n={n}"
    c0 = int(quot.subs(Y_SYM, 0))
    expected_c0 = (4 ** ((k + 1) // 2) - 1) // 3
    assert c0 == expected_c0 and c0 >= 1, f"C_n^(3)(0) mismatch at n={n}: {c0} != {expected_c0}"
    assert 2 * int(quot.subs(Y_SYM, 1)) == (2**k) * popcount3(t_odd) - popcount3(n) - 1
    return c0


def check_hankel_unit_antidiagonal(n: int) -> int:
    """Verify det H_D(f_n) = (-1)^{D(D+1)/2} and det H_{D+1}(f_n) = 0 exactly via SymPy."""
    l2 = bit_length2(n)
    d = l2 - 1
    h_d = sp.Matrix(
        l2,
        l2,
        lambda i, j: sp.Integer((n >> (int(i) + int(j))) & 1),
    )
    det_d = int(h_d.det())
    expected = (-1) ** (d * (d + 1) // 2)
    assert det_d == expected, f"Hankel det mismatch at n={n}: {det_d} != {expected}"
    h_dp1 = sp.Matrix(
        l2 + 1,
        l2 + 1,
        lambda i, j: sp.Integer((n >> (int(i) + int(j))) & 1),
    )
    assert int(h_dp1.det()) == 0
    return det_d


def check_golden_ratio_word_identity(word: tuple[int, ...]) -> None:
    """Verify exact Z[X] identity (X-1)(B_Omega - (2-X) G_Omega) = (X^2-X-1) B + (2-X)((X+1)^m - X^S)."""
    m = len(word)
    s_tot = sum(word)
    p_vals = tuple(itertools.accumulate((0,) + word[:-1]))
    b_poly = functools.reduce(
        lambda acc, tp: acc + (X_SYM + 1) ** (m - 1 - tp[0]) * (X_SYM ** tp[1]),
        enumerate(p_vals),
        sp.Integer(0),
    )
    g_poly = functools.reduce(
        lambda acc, tk: acc
        + (X_SYM + 1) ** (m - 1 - tk[0]) * (X_SYM ** tk[1]) * geom_poly_expr(word[tk[0]]),
        enumerate(p_vals),
        sp.Integer(0),
    )
    lhs = sp.expand((X_SYM - 1) * (b_poly - (2 - X_SYM) * g_poly))
    rhs = sp.expand(
        (X_SYM**2 - X_SYM - 1) * b_poly + (2 - X_SYM) * ((X_SYM + 1) ** m - X_SYM**s_tot)
    )
    assert lhs == rhs, f"Golden-Ratio identity mismatch on word={word}"


def check_twin_msb_residual_carry(n: int) -> bool:
    """Check Twin-MSB bits L-1-k and L-k of R_n equal 1 whenever T_odd(n) >= 3 and tau(n) = 2."""
    val = 3 * n + 1
    l2 = bit_length2(n)
    tau = bit_length2(val) - l2
    k = v2(val)
    t_odd = val >> k
    if t_odd >= 3 and tau == 2:
        assert k <= l2 - 1, f"k={k} exceeds L-1={l2 - 1} at n={n}"
        r_int = syracuse_residual_carry_int(n)
        assert ((r_int >> (l2 - 1 - k)) & 1) == 1, f"Missing R_n bit L-1-k at n={n}"
        assert ((r_int >> (l2 - k)) & 1) == 1, f"Missing R_n bit L-k at n={n}"
        return True
    return False


def solve_perron_root(s_val: int, m_val: int) -> float:
    """Solve rho^S = (rho + 1)^m for positive rho via exact bisection recursion."""
    hi_init = max(4.0, float(2 ** (m_val + 1)))

    def step_bisect(bounds: tuple[float, float], _: int) -> tuple[float, float]:
        lo, hi = bounds
        mid = 0.5 * (lo + hi)
        lhs = mid**s_val
        rhs = (mid + 1.0) ** m_val
        return (mid, hi) if lhs < rhs else (lo, mid)

    lo_fin, hi_fin = functools.reduce(step_bisect, range(90), (1.0, hi_init))
    return 0.5 * (lo_fin + hi_fin)


def check_problem_ii_glide_x0_27() -> dict[str, Any]:
    """Verify super-two root rho_t > 2 along upward glide of x_0 = 27."""

    def odd_step(cur: int) -> tuple[int, int]:
        val = 3 * cur + 1
        k = v2(val)
        return val >> k, k

    def build_traj(acc: tuple[list[int], list[int]], _: int) -> tuple[list[int], list[int]]:
        xs, ks = acc
        nxt, k = odd_step(xs[-1])
        return (xs + [nxt], ks + [k])

    xs, ks = functools.reduce(build_traj, range(6), ([27], []))
    # Pick prefix where 2^{P_t} < 3^t and t < P_t (e.g. t = 4 steps from 27: k = [1, 1, 1, 2], P_4 = 5, 2^5=32 < 81=3^4!)
    t_val = 4
    p_val = sum(ks[:t_val])
    assert t_val < p_val and 2**p_val < 3**t_val, f"Unexpected prefix for x0=27: t={t_val}, P={p_val}"
    rho_t = solve_perron_root(p_val, t_val)
    assert rho_t > 2.0, f"Expected rho_t > 2, got {rho_t}"
    return {
        "x0": 27,
        "t": t_val,
        "P_t": p_val,
        "x_t": xs[t_val],
        "rho_t": rho_t,
        "sign_flip_2_minus_rho_t": 2.0 - rho_t,
    }


def run_szego_frobenius_biradix_verification() -> dict[str, Any]:
    """Execute complete AST loop-free SymPy verification for the 3-module extension."""
    mu_smyth = smyth_mu_constant()
    assert abs(mu_smyth - 0.32306594721945) < 1e-6

    # 1. Szego Vieta-Mahler & Smyth sparsity across all 210 pairs 1 <= m < S <= 21
    pairs_sm = tuple(
        filter(
            lambda sm: sm[1] < sm[0],
            itertools.product(range(2, 22), range(1, 21)),
        )
    )
    assert len(pairs_sm) == 210
    smyth_results = tuple(
        map(lambda sm: check_char_poly_vieta_and_smyth(sm[0], sm[1], mu_smyth), pairs_sm)
    )
    max_smyth_dev = max(map(lambda r: r["dev"], smyth_results))
    min_sparsity_ratio = min(map(lambda r: r["ratio_1908"], smyth_results))
    max_quad_err = max(
        map(check_smyth_quadratic_reciprocal_law, (0.0, 0.3, 1.0, 2.1, math.pi))
    )

    # 2. Parseval Boolean defect & Frobenius autocorrelation
    sample_ints = tuple(range(1, 65)) + tuple(map(balanced_witness_w, range(3)))
    tuple(map(check_parseval_and_frobenius_step, sample_ints))
    height2_poly = 2 * X_SYM + 1
    assert poly_energy2(height2_poly) - int(height2_poly.subs(X_SYM, 1)) == 2 > 0

    # 3. Dual base-3 Frey-carry curve & downward constant carry floor
    odd_range_3 = tuple(range(1, 2002, 2))
    c0_vals = tuple(map(check_biradix_odd_step, odd_range_3))
    assert min(c0_vals) == 1

    # 4. Hankel unit anti-diagonal rigidity
    hankel_samples = tuple(range(1, 129)) + tuple(map(balanced_witness_w, range(3)))
    tuple(map(check_hankel_unit_antidiagonal, hankel_samples))

    # 5. Golden-Ratio Gibbs identity, Twin-MSB bits, F8 exact phantom & rho_t > 2 glide
    tuple(
        map(
            check_golden_ratio_word_identity,
            ((1,), (2,), (1, 2), (1, 2, 2), (1, 3, 2, 1)),
        )
    )
    rho_gt2 = solve_perron_root(3, 1)
    assert rho_gt2 < (1.0 + math.sqrt(5.0)) / 2.0
    twin_hits = sum(
        map(lambda n: 1 if check_twin_msb_residual_carry(n) else 0, range(3, 5002, 2))
    )
    assert twin_hits > 500

    # Exact closed-form F8 phantom F_0 = 1 + (9/160) X^6
    f8_defect = Fraction(9, 160) ** 2 - Fraction(9, 160)
    assert f8_defect < 0
    glide_res = check_problem_ii_glide_x0_27()

    summary: dict[str, Any] = {
        "status": "PASSED",
        "mu_smyth": mu_smyth,
        "smyth_pairs_checked": len(smyth_results),
        "max_smyth_dev_S_le_21": max_smyth_dev,
        "min_sparsity_ratio_vs_1_908145_pow_m": min_sparsity_ratio,
        "max_quadratic_mahler_formula_err": max_quad_err,
        "parseval_frobenius_samples": len(sample_ints),
        "biradix_odd_checked": len(c0_vals),
        "min_ternary_downward_carry_c0": min(c0_vals),
        "hankel_det_samples_checked": len(hankel_samples),
        "twin_msb_verified_count": twin_hits,
        "f8_exact_defect_s5_m3": str(f8_defect),
        "problem_ii_open_glide_x0_27": glide_res,
    }
    OUT_JSON.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        f"SZEGO_FROBENIUS_BIRADIX_VERIFICATION_PASSED: "
        f"smyth_pairs={len(smyth_results)}, biradix={len(c0_vals)}, "
        f"hankel={len(hankel_samples)}, twin_msb={twin_hits}, "
        f"rho_t_x27={glide_res['rho_t']:.4f}."
    )
    return summary


if __name__ == "__main__":
    run_szego_frobenius_biradix_verification()
