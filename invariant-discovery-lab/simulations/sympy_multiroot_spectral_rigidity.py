#!/usr/bin/env python3
"""SymPy & NumPy Loop-Free Verification for Multi-Root Spectral & Parseval Rigidity.

Covers all 8 theorems of `MultiRootSpectralRigidity.lean`:
1. Separability & exponent inequality (`m^m (S-m)^(S-m) < S^S`, `gcd(P_{S,m}, P'_{S,m}) = 1`).
2. Perron–Frobenius complex root dominance (`|alpha| <= rho_{S,m} < 2`).
3. Complete unit-circle classification (`|alpha| = 1 <=> alpha^2 + alpha + 1 = 0` with
   `2 | m` and `3 | (S + m)`, forcing Eisenstein norm `7 | (2^S - 3^m)`).
4. Bezout adjoint `A_{S,m}(X)` identity and two-sided gap sandwich on `2 - rho_{S,m}`.
5. Bohm–Sontacchi two-way cycle realisability (`(2^S - 3^m) | B_Omega(2) <=> genuine Syracuse cycle`).
6. Unit-circle Parseval / Ising `11`-correlation law (`E_2((2 - X) f_m) + 4 * adjOnes2(m) = 5 * s_2(m)`).
7. `F7` Mahler rational ghost continuation barrier on `x_0 = 1/5` (`S = 3, m = 1`) and
   unavoidable `X = 1` unit-circle pole (`M(1) = 2 != 0`).

Strictly loop-free (`map`, `filter`, `functools.reduce`, `itertools`, recursion only).
"""

from __future__ import annotations

import functools
import itertools
import json
import math
import pathlib
from typing import Any

import numpy as np
import sympy as sp

SIM_DIR = pathlib.Path(__file__).resolve().parent
OUT_JSON = SIM_DIR / "multiroot_spectral_verification.json"
X_SYM = sp.Symbol("X")


def v2(n: int) -> int:
    """Return 2-adic valuation v_2(n) for n > 0."""
    return (n & -n).bit_length() - 1 if n > 0 else 0


def adj_ones2(n: int) -> int:
    """Count overlapping adjacent `11` pairs in the binary expansion of `n`."""
    return (n & (n >> 1)).bit_count()


def bin_poly_expr(n: int) -> Any:
    """Construct the `{0, 1}[X]` binary generating polynomial `f_n(X)` recursively."""
    if n == 0:
        return sp.Integer(0)
    return sp.Integer(n & 1) + X_SYM * bin_poly_expr(n >> 1)


def poly_energy2(expr: Any) -> int:
    """Return exact Parseval l^2 energy `sum_i c_i^2` of an integer polynomial."""
    if expr == 0:
        return 0
    coeffs = sp.Poly(sp.expand(expr), X_SYM, domain="ZZ").all_coeffs()
    return int(sum(map(lambda c: int(c) ** 2, coeffs)))


def solve_perron_rho(S: int, m: int) -> float:
    """Solve `x^S = (x + 1)^m` in `(1, 2)` by functional bisection (55 steps)."""
    def step(bounds: tuple[float, float], _idx: int) -> tuple[float, float]:
        lo, hi = bounds
        mid = 0.5 * (lo + hi)
        val = (mid ** S) - ((mid + 1.0) ** m)
        return (mid, hi) if val < 0.0 else (lo, mid)

    lo_f, hi_f = functools.reduce(step, range(60), (1.0, 2.0))
    return 0.5 * (lo_f + hi_f)


def bezout_adjoint_expr(S: int, m: int) -> Any:
    """Construct `A_{S,m}(X)` satisfying `(2 - X) * A_{S,m}(X) = (2^S - 3^m) - (X^S - (X+1)^m)`."""
    term_s = functools.reduce(
        lambda acc, r: acc + (2 ** (S - 1 - r)) * (X_SYM ** r),
        range(S),
        sp.Integer(0),
    )
    term_m = functools.reduce(
        lambda acc, u: acc + (3 ** (m - 1 - u)) * ((X_SYM + 1) ** u),
        range(m),
        sp.Integer(0),
    )
    return sp.expand(term_s - term_m)


def check_separability_pair(pair: tuple[int, int]) -> int:
    """Verify exponent inequality and `gcd(P_{S,m}, P'_{S,m}) = 1` for `1 <= m < S`."""
    S, m = pair
    assert (m ** m) * ((S - m) ** (S - m)) < (S ** S), f"Exponent split failed for {(S, m)}"
    poly = sp.expand(X_SYM ** S - (X_SYM + 1) ** m)
    deriv = sp.diff(poly, X_SYM)
    g = sp.gcd(poly, deriv)
    return 0 if sp.degree(g, X_SYM) == 0 else 1


def check_perron_dominance_pair(pair: tuple[int, int]) -> int:
    """Verify all complex roots satisfy `|z| <= rho_{S,m} < 2` via `numpy.roots`."""
    S, m = pair
    if (3 ** m) >= (2 ** S):
        return 0
    rho = solve_perron_rho(S, m)
    poly = sp.Poly(sp.expand(X_SYM ** S - (X_SYM + 1) ** m), X_SYM, domain="ZZ")
    coeffs = np.array(list(map(float, poly.all_coeffs())), dtype=float)
    roots = np.roots(coeffs)
    mags = np.abs(roots)
    max_mag = float(np.max(mags))
    real_pos = roots[np.abs(roots.imag) < 1e-7]
    pos_only = real_pos[real_pos.real > 0.0]
    ok_max = max_mag <= rho + 1e-6 and rho < 2.0
    ok_pos = len(pos_only) == 1 and abs(float(pos_only[0].real) - rho) < 1e-6
    return 0 if (ok_max and ok_pos) else 1


def check_unit_circle_pair(pair: tuple[int, int]) -> tuple[int, int]:
    """Verify `(X^2 + X + 1) | P_{S,m}(X) <=> (2 | m and 3 | (S + m))` and `7 | (2^S - 3^m)`."""
    S, m = pair
    poly = sp.expand(X_SYM ** S - (X_SYM + 1) ** m)
    _, rem = sp.div(poly, X_SYM ** 2 + X_SYM + 1, domain="ZZ")
    cond = (m % 2 == 0) and ((S + m) % 3 == 0)
    ok_iff = (rem == 0) == cond
    ok_seven = (not cond) or (((2 ** S - 3 ** m) % 7) == 0)
    return (0 if (ok_iff and ok_seven) else 1, 1 if cond else 0)


def check_bezout_adjoint_pair(pair: tuple[int, int]) -> int:
    """Verify Bezout identity `(2 - X) A_{S,m}(X) = (2^S - 3^m) - P_{S,m}(X)` and gap sandwich."""
    S, m = pair
    adj = bezout_adjoint_expr(S, m)
    lhs = sp.expand((2 - X_SYM) * adj)
    rhs = sp.expand((2 ** S - 3 ** m) - (X_SYM ** S - (X_SYM + 1) ** m))
    ok_id = lhs == rhs
    if (3 ** m) >= (2 ** S):
        return 0 if ok_id else 1
    rho = solve_perron_rho(S, m)
    adj_rho = float(adj.subs(X_SYM, rho))
    lo = float(S - m) * (rho ** (S - 1))
    hi = float(S) * (2.0 ** (S - 1))
    ok_gap = abs((2.0 - rho) * adj_rho - float(2 ** S - 3 ** m)) < 1e-5
    ok_sand = (lo - 1e-6) <= adj_rho <= (hi + 1e-6)
    return 0 if (ok_id and ok_gap and ok_sand) else 1


def compositions_rec(total: int, length: int) -> tuple[tuple[int, ...], ...]:
    """Enumerate all positive compositions of `total` into `length` parts via recursion."""
    if length == 1:
        return ((total,),) if total >= 1 else ()
    first_vals = range(1, total - length + 2)
    return tuple(
        itertools.chain.from_iterable(
            map(
                lambda k0: tuple(map(lambda rest: (k0,) + rest, compositions_rec(total - k0, length - 1))),
                first_vals,
            )
        )
    )


def check_bohm_sontacchi_comp(comp: tuple[int, ...]) -> tuple[int, int]:
    """Verify Bohm–Sontacchi `(2^S - 3^m) | B(2) <=> Syracuse cycle` on halving word `comp`."""
    m = len(comp)
    S = sum(comp)
    D = (2 ** S) - (3 ** m)
    if D <= 0:
        return (0, 0)

    def prefix_step(acc: tuple[int, ...], k: int) -> tuple[int, ...]:
        return acc + (acc[-1] + k,)

    prefixes = functools.reduce(prefix_step, comp, (0,))
    B2 = sum(map(lambda t: (3 ** (m - 1 - t)) * (2 ** prefixes[t]), range(m)))
    divisible = (B2 % D) == 0
    if not divisible:
        return (0, 0)

    x0 = B2 // D

    def orbit_step(acc: tuple[int, ...], _idx: int) -> tuple[int, ...]:
        cur = acc[-1]
        return acc + ((3 * cur + 1) >> v2(3 * cur + 1),)

    orb = functools.reduce(orbit_step, range(m), (x0,))
    vals = tuple(map(lambda n: v2(3 * n + 1), orb[:-1]))
    ok_cycle = (x0 % 2 == 1) and (orb[-1] == x0) and (vals == comp) and (comp == (2,) * m)
    return (0 if ok_cycle else 1, 1)


def check_parseval_n(n: int) -> int:
    """Verify `E_2((2 - X) f_n) + 4 * adjOnes2(n) == 5 * s_2(n)` and bounds for integer `n`."""
    fn = bin_poly_expr(n)
    e_fn = poly_energy2(fn)
    e_diff = poly_energy2((2 - X_SYM) * fn)
    s2 = n.bit_count()
    adj = adj_ones2(n)
    ok_fn = e_fn == s2
    ok_ising = e_diff + 4 * adj == 5 * s2
    ok_bounds = s2 <= e_diff <= 5 * s2
    return 0 if (ok_fn and ok_ising and ok_bounds) else 1


def check_f7_mahler_barrier() -> dict[str, Any]:
    """Verify `F7` cleared-denominator rational Mahler ghost on `x_0 = 1/5` (`S = 3, m = 1`)."""
    N_expr = 1 + X_SYM ** 2 + X_SYM ** 3 - X_SYM ** 4
    M_expr = 1 + X_SYM + X_SYM ** 2 + X_SYM ** 3 - X_SYM ** 5 - X_SYM ** 6
    lhs = sp.expand((X_SYM + 1) * N_expr + (1 - X_SYM ** 4) - (X_SYM ** 3) * N_expr)
    rhs = sp.expand((2 - X_SYM) * M_expr)
    assert lhs == rhs, "Cleared-denominator Mahler F7 polynomial identity failed"

    N2 = int(N_expr.subs(X_SYM, 2))
    M2 = int(M_expr.subs(X_SYM, 2))
    den2 = int((1 - X_SYM ** 4).subs(X_SYM, 2))
    assert N2 == -3 and M2 == -81 and den2 == -15
    assert sp.Rational(N2, den2) == sp.Rational(1, 5)
    assert sp.Rational(M2, den2) == sp.Rational(27, 5)

    M1 = int(M_expr.subs(X_SYM, 1))
    N1 = int(N_expr.subs(X_SYM, 1))
    assert M1 == 2 and N1 == 2
    _, rem1 = sp.div(M_expr, 1 - X_SYM ** 4, domain="ZZ")
    assert rem1 != 0

    rho_3_1 = solve_perron_rho(3, 1)
    m_rho_val = float(M_expr.subs(X_SYM, rho_3_1)) / (1.0 - (rho_3_1 ** 4))
    assert m_rho_val > 0.0 and abs((2.0 - rho_3_1) * m_rho_val - 1.0) < 1e-6

    poly = sp.Poly(sp.expand(X_SYM ** 3 - (X_SYM + 1)), X_SYM, domain="ZZ")
    roots = np.roots(np.array(list(map(float, poly.all_coeffs())), dtype=float))
    max_root_residual = float(
        max(
            map(
                lambda z: abs((2.0 - z) * (complex(M_expr.subs(X_SYM, complex(z))) / (1.0 - (z ** 4))) - 1.0),
                roots,
            )
        )
    )
    assert max_root_residual < 1e-9

    return {
        "x0_rational": "1/5",
        "S": 3,
        "m": 1,
        "N2": N2,
        "M2": M2,
        "den2": den2,
        "Q2_value": "27/5",
        "M1_pole_numerator": M1,
        "rho_3_1": rho_3_1,
        "Q_rho_3_1": m_rho_val,
        "max_complex_root_residual": max_root_residual,
    }


def run_multiroot_spectral_verification() -> dict[str, Any]:
    """Run all loop-free SymPy & NumPy multi-root spectral checks and persist JSON report."""
    pairs_sep = tuple(
        filter(lambda p: p[1] < p[0], itertools.product(range(2, 17), range(1, 16)))
    )
    sep_violations = sum(map(check_separability_pair, pairs_sep))
    assert sep_violations == 0

    pairs_pf = tuple(
        filter(lambda p: p[1] < p[0], itertools.product(range(2, 15), range(1, 14)))
    )
    pf_violations = sum(map(check_perron_dominance_pair, pairs_pf))
    assert pf_violations == 0

    pairs_uc = tuple(
        filter(lambda p: p[1] < p[0], itertools.product(range(2, 25), range(1, 24)))
    )
    uc_results = tuple(map(check_unit_circle_pair, pairs_uc))
    uc_violations = sum(map(lambda r: r[0], uc_results))
    uc_eisenstein_hits = sum(map(lambda r: r[1], uc_results))
    assert uc_violations == 0

    pairs_bez = tuple(
        filter(lambda p: p[1] < p[0], itertools.product(range(2, 13), range(1, 12)))
    )
    bez_violations = sum(map(check_bezout_adjoint_pair, pairs_bez))
    assert bez_violations == 0

    all_comps = tuple(
        itertools.chain.from_iterable(
            map(
                lambda sm: compositions_rec(sm[0], sm[1]),
                filter(
                    lambda sm: (3 ** sm[1]) < (2 ** sm[0]),
                    itertools.product(range(2, 12), range(1, 7)),
                ),
            )
        )
    )
    bs_results = tuple(map(check_bohm_sontacchi_comp, all_comps))
    bs_violations = sum(map(lambda r: r[0], bs_results))
    bs_integral_hits = sum(map(lambda r: r[1], bs_results))
    assert bs_violations == 0

    parseval_violations = sum(map(check_parseval_n, range(0, 1024)))
    assert parseval_violations == 0

    f7_res = check_f7_mahler_barrier()

    report: dict[str, Any] = {
        "suite": "sympy_multiroot_spectral_rigidity",
        "separability_pairs_checked": len(pairs_sep),
        "separability_violations": sep_violations,
        "perron_frobenius_pairs_checked": len(pairs_pf),
        "perron_frobenius_violations": pf_violations,
        "unit_circle_pairs_checked": len(pairs_uc),
        "unit_circle_eisenstein_hits": uc_eisenstein_hits,
        "unit_circle_violations": uc_violations,
        "bezout_pairs_checked": len(pairs_bez),
        "bezout_violations": bez_violations,
        "bohm_sontacchi_compositions_checked": len(all_comps),
        "bohm_sontacchi_integral_cycles": bs_integral_hits,
        "bohm_sontacchi_violations": bs_violations,
        "parseval_integers_checked": 1024,
        "parseval_violations": parseval_violations,
        "f7_mahler_barrier": f7_res,
        "status": "PASSED",
    }
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


if __name__ == "__main__":
    res = run_multiroot_spectral_verification()
    print(
        f"MULTIROOT_SPECTRAL_VERIFICATION_PASSED: sep={res['separability_pairs_checked']}, "
        f"uc_hits={res['unit_circle_eisenstein_hits']}, bs_comps={res['bohm_sontacchi_compositions_checked']}, "
        f"parseval={res['parseval_integers_checked']}, f7_Q2={res['f7_mahler_barrier']['Q2_value']}, violations=0."
    )
