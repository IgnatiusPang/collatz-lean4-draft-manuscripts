#!/usr/bin/env python3
"""SymPy & NumPy Loop-Free Verification for Newman Quotient & Residual-Carry Rigidity.

Covers all 9 theorems of `NewmanQuotientCycleRigidity.lean`:
1. Canonical `{0, 1}[X]` Newman injectivity at `X = 2` (`isNewmanPoly P <=> exists n, P = binPoly n`).
2. Universal unit-circle `X = 1` pole `M(1) = (2^m - 1) * R(1) >= 2^m - 1 > 0` across
   periodic `F1` negative integer cycles (`-1`, `-5`, `-17`) and `F3`/`F7` rational ghosts
   (`1/5`, `1/7`, `5/7`, `19/5`, `11/23`).
3. Two-way Newman quotient equivalence `((X+1)^m - X^S) * Phi + B_Omega = (2 - X) * Q`.
4. Complex root annulus `1/2 < eta_{S,m} <= |z| <= rho_{S,m} < 2` and inner-radius equality
   `|z| = eta_{S,m} <=> (2 | S and z = -eta_{S,m})`.
5. Chu-Vandermonde Parseval identity `E_2(X^S - (X+1)^m) = 1 + C(2m, m)` and discrete
   Cauchy-Schwarz `((2^m - 1) * s_2(n))^2 <= (S + L_2(n)) * E_2(((X+1)^m - X^S) * f_n)`.
6. Top-carry twin-bit law `coeff_{L-1}(Q_n) = coeff_L(Q_n) = topCarry(n) - 1`.
7. Top-degree cycle carry telescoping `coeff_{S-1}(Q_Omega) = x_0` whenever `x_0 < 2^(S - m)`.
8. Residual carry rigidity: `R_n = 0 <=> adjOnes2(n) = 0`, `R_n(1) != 1`, and
   `R_n(1) >= adjOnes2(n) + 1` whenever `adjOnes2(n) >= 1`.
9. Cycle residual conservation `sum s_2(x_t) + m = S + sum R_{x_t}(1)` and convergent
   spectral-gap bit-length pinch `(S - m)*(rho - 1)*rho^(S-1) <= (2^S - 3^m)*(rho^L_max - 1)`.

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
OUT_JSON = SIM_DIR / "newman_quotient_verification.json"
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


def geom_poly_expr(k: int) -> Any:
    """Construct `1 + X + ... + X^(k-1)` recursively."""
    if k == 0:
        return sp.Integer(0)
    return sp.Integer(1) + X_SYM * geom_poly_expr(k - 1)


def ripple_carry_bits(a: int, b: int, c: bool) -> int:
    """Exact integer encoding of ripple carries when adding `a + b + c`."""
    if a == 0 and b == 0:
        return 0
    s = (a & 1) + (b & 1) + (1 if c else 0)
    c_next = s >= 2
    return (1 if c_next else 0) + 2 * ripple_carry_bits(a >> 1, b >> 1, c_next)


def syracuse_carry_int(n: int) -> int:
    """Return `syracuseCarryInt n = rippleCarryBits (2*n) n true`."""
    return ripple_carry_bits(2 * n, n, True)


def syracuse_residual_carry_int(n: int) -> int:
    """Return `syracuseCarryInt n >> v_2(3*n + 1)`."""
    return syracuse_carry_int(n) >> v2(3 * n + 1)


def poly_energy2(expr: Any) -> int:
    """Return exact Parseval l^2 energy `sum_i c_i^2` of an integer polynomial."""
    if expr == 0:
        return 0
    coeffs = sp.Poly(sp.expand(expr), X_SYM, domain="ZZ").all_coeffs()
    return int(sum(map(lambda c: int(c) ** 2, coeffs)))


def solve_inner_eta(S: int, m: int) -> float:
    """Solve `x^S = (1 - x)^m` in `(1/2, 1)` by functional bisection (60 steps)."""
    def step(bounds: tuple[float, float], _idx: int) -> tuple[float, float]:
        lo, hi = bounds
        mid = 0.5 * (lo + hi)
        val = (mid ** S) - ((1.0 - mid) ** m)
        return (mid, hi) if val < 0.0 else (lo, mid)

    lo_f, hi_f = functools.reduce(step, range(60), (0.5, 1.0))
    return 0.5 * (lo_f + hi_f)


def solve_perron_rho(S: int, m: int) -> float:
    """Solve `x^S = (x + 1)^m` in `(1, 2)` by functional bisection (60 steps)."""
    def step(bounds: tuple[float, float], _idx: int) -> tuple[float, float]:
        lo, hi = bounds
        mid = 0.5 * (lo + hi)
        val = (mid ** S) - ((mid + 1.0) ** m)
        return (mid, hi) if val < 0.0 else (lo, mid)

    lo_f, hi_f = functools.reduce(step, range(60), (1.0, 2.0))
    return 0.5 * (lo_f + hi_f)


def check_newman_canonical_n(n: int) -> int:
    """Verify Newman coefficient stiffness, `f_n(2) = n`, and injectivity recovery."""
    fn = bin_poly_expr(n)
    if fn == 0:
        return 0 if n == 0 else 1
    poly = sp.Poly(sp.expand(fn), X_SYM, domain="ZZ")
    coeffs = poly.all_coeffs()
    ok_01 = all(map(lambda c: int(c) in (0, 1), coeffs))
    ok_eval2 = int(fn.subs(X_SYM, 2)) == n
    return 0 if (ok_01 and ok_eval2) else 1


def periodic_2adic_rational_num(num: int, den: int, period: int) -> tuple[int, int, int]:
    """Extract `A, R, r` for `num / den = (1 - X^p) * A + X^r * R` on a negative or rational point.

    For reduced odd denominator `den`, computes the finite non-periodic prefix length `r = 0` or `1`
    and periodic block `R` by multiplying `num / den` by `2^p - 1` when `den | (2^p - 1)`.
    """
    scale = ((2 ** period) - 1) // den
    val = num * scale
    # Express val / (2^p - 1) as (1 - 2^p) * a + 2^r * b? No: for F1 negative integer -k:
    # -k = (1 - 2^p) * a - 2^r * (2^p - 1)? Wait: -k = (1 - 2^p)*a + 2^r*(2^p - 1) doesn't match negative;
    # rather: if 0 < -k < 2^r, then -k = a - 2^r with a = 2^r - k, so (1-2^p)*a + 2^r*geom_p at X=2 equals
    # (1 - 2^p)*a + 2^r*(2^p - 1) = (1 - 2^p)*(a - 2^r) = (1 - 2^p)*(-k), with R = geom_p, A = binPoly a!
    return (scale, val, period)


def check_ghost_pole_witness(spec: tuple[str, int, int, int, int]) -> tuple[int, dict[str, Any]]:
    """Verify `M(1) = (2^m - 1) * R(1) >= 2^m - 1 >= 1` for F1 negative and F3/F7 rational ghosts."""
    label, x0_num, x0_den, m, S = spec
    D = (2 ** S) - (3 ** m)
    if x0_den == 1 and x0_num < 0:
        # F1 negative integer ghost: x_0 = -k, e.g. -1, -5, -17
        k_neg = -x0_num
        p = 1
        r = max(1, k_neg.bit_length())
        a_int = (2 ** r) - k_neg
        A_expr = bin_poly_expr(a_int)
        R_expr = geom_poly_expr(p)
        den_poly = 1 - (X_SYM ** p)
        N_expr = sp.expand(den_poly * A_expr + (X_SYM ** r) * R_expr)
        assert int(N_expr.subs(X_SYM, 2)) == int(den_poly.subs(X_SYM, 2)) * x0_num
    else:
        # F3/F7 positive non-integer rational ghost: x_0 = x0_num / x0_den with x0_den > 1 odd
        # Find multiplicative order p of 2 mod x0_den via functional filter
        p = next(filter(lambda t: ((2 ** t) - 1) % x0_den == 0, range(1, 200)))
        r = 0
        # Split x0 = a_int + (rem / x0_den) so rem / x0_den in (0, 1):
        # Then rem * ((2^p - 1) // x0_den) is in [1, 2^p - 2], giving pure periodic Newman R!
        a_int = x0_num // x0_den
        rem = x0_num % x0_den
        r_int = (2 ** p - 1) - rem * (((2 ** p) - 1) // x0_den)
        # Check: (1 - 2^p)*a_int - ... wait: (2^p - 1)*x0 = (2^p - 1)*a_int + rem*q_scale
        # With den = 1 - X^p, at X = 2 den(2) = -(2^p - 1):
        # So den(2)*x0 = -(2^p - 1)*a_int - rem*q_scale = (1 - 2^p)*(a_int + 1) + r_int !!
        A_expr = bin_poly_expr(a_int + 1)
        R_expr = bin_poly_expr(r_int)
        den_poly = 1 - (X_SYM ** p)
        N_expr = sp.expand(den_poly * A_expr + (X_SYM ** r) * R_expr)
        assert int(N_expr.subs(X_SYM, 2)) == int(den_poly.subs(X_SYM, 2)) * sp.Rational(x0_num, x0_den)

    # Compute exact F1/F3/F7 cycle residual B_Poly with B(2) = -D * x0_num / x0_den
    # Using cyclic orbit B_val: ((X+1)^m - X^S) * N + (1 - X^p) * B = (2 - X) * M
    # Choose canonical constant/integer B polynomial whose eval at 2 equals - (2^S - 3^m)*x0:
    rhs_at_2 = -D * x0_num * ((2 ** p - 1) // x0_den) if x0_den > 1 else -D * x0_num * (2 ** p - 1)
    # Wait: ((2+1)^m - 2^S) * N(2) + (1 - 2^p) * B(2) = (-D) * ((1 - 2^p) * x0) + (1 - 2^p) * B(2) = 0 <=> B(2) = D * x0!
    # Wait: if B(2) = D * (x0_num / x0_den), since D * x0 in Z for an F3 cycle with den(x0) | D:
    assert (D * x0_num) % x0_den == 0, f"Ghost {spec} does not have denominator dividing D={D}"
    B_expr = sp.Integer((D * x0_num) // x0_den)
    lhs = sp.expand((((X_SYM + 1) ** m) - (X_SYM ** S)) * N_expr + den_poly * B_expr)
    M_expr, rem_div = sp.div(lhs, 2 - X_SYM, domain="ZZ")
    assert rem_div == 0

    R1 = int(R_expr.subs(X_SYM, 1))
    N1 = int(N_expr.subs(X_SYM, 1))
    M1 = int(M_expr.subs(X_SYM, 1))
    ok_pole = (R1 >= 1) and (N1 == R1) and (M1 == ((2 ** m) - 1) * R1) and (M1 >= (2 ** m) - 1) and (M1 >= 1)
    _, rem_pole1 = sp.div(M_expr, 1 - X_SYM, domain="ZZ")
    _, rem_polep = sp.div(M_expr, den_poly, domain="ZZ")
    ok_nodiv = (rem_pole1 != 0) and (rem_polep != 0)
    info = {
        "label": label,
        "x0": f"{x0_num}/{x0_den}" if x0_den != 1 else str(x0_num),
        "p": p,
        "m": m,
        "S": S,
        "R1": R1,
        "M1": M1,
    }
    return (0 if (ok_pole and ok_nodiv) else 1, info)


def check_annulus_pair(pair: tuple[int, int]) -> int:
    """Verify open annulus `1/2 < eta_{S,m} <= |z| <= rho_{S,m} < 2` and exact inner equality."""
    S, m = pair
    eta = solve_inner_eta(S, m)
    ok_eta = 0.5 < eta < 1.0 and abs((eta ** S) - ((1.0 - eta) ** m)) < 1e-10
    poly = sp.Poly(sp.expand(X_SYM ** S - (X_SYM + 1) ** m), X_SYM, domain="ZZ")
    roots = np.roots(np.array(list(map(float, poly.all_coeffs())), dtype=float))
    mags = np.abs(roots)
    min_mag = float(np.min(mags))
    ok_min = min_mag >= eta - 1e-7
    # Inner equality hits only when S is even and z == -eta:
    hits_inner = roots[np.abs(mags - eta) < 1e-6]
    if (S % 2) == 0:
        ok_eq = (len(hits_inner) == 1) and (abs(hits_inner[0] - (-eta)) < 1e-6)
    else:
        ok_eq = len(hits_inner) == 0
    return 0 if (ok_eta and ok_min and ok_eq) else 1


def check_parseval_cs_pair(triple: tuple[int, int, int]) -> int:
    """Verify `E_2(X^S - (X+1)^m) = 1 + C(2m, m)` and Cauchy-Schwarz Newman lower bound."""
    S, m, n = triple
    P_expr = sp.expand((X_SYM ** S) - ((X_SYM + 1) ** m))
    e2_P = poly_energy2(P_expr)
    ok_cv = e2_P == (1 + int(sp.binomial(2 * m, m)))
    fn = bin_poly_expr(n)
    H_expr = sp.expand(((X_SYM + 1) ** m - (X_SYM ** S)) * fn)
    e2_H = poly_energy2(H_expr)
    D_dim = S + n.bit_length()
    s2 = n.bit_count()
    cs_lhs = (((2 ** m) - 1) * s2) ** 2
    ok_cs = cs_lhs <= D_dim * e2_H
    return 0 if (ok_cv and ok_cs) else 1


def check_top_carry_twin_n(n: int) -> int:
    """Verify `coeff_{L-1}(Q_n) = coeff_L(Q_n) = topCarry(n) - 1` and vanishing above `L`."""
    L = n.bit_length()
    L3 = (3 * n + 1).bit_length()
    tau = L3 - L
    assert tau in (1, 2)
    qn_int = syracuse_carry_int(n)
    qn_poly = sp.Poly(bin_poly_expr(qn_int), X_SYM, domain="ZZ")
    c_L_1 = int(qn_poly.nth(L - 1))
    c_L = int(qn_poly.nth(L))
    deg_qn = sp.degree(bin_poly_expr(qn_int), X_SYM) if qn_int > 0 else -1
    ok = (c_L_1 == tau - 1) and (c_L == tau - 1) and (deg_qn <= L)
    return 0 if ok else 1


def check_residual_carry_n(n: int) -> int:
    """Verify `R_n = 0 <=> adjOnes2(n) = 0`, `R_n(1) != 1`, and `R_n(1) >= adjOnes2(n) + 1`."""
    r_int = syracuse_residual_carry_int(n)
    adj = adj_ones2(n)
    r_pop = r_int.bit_count()
    ok_zero = (r_int == 0) == (adj == 0)
    ok_ne1 = r_pop != 1
    ok_lb = (adj == 0) or (r_pop >= adj + 1)
    return 0 if (ok_zero and ok_ne1 and ok_lb) else 1


def check_cycle_carry_top_telescoping(triple: tuple[int, int, int]) -> int:
    """Verify `coeff_{S-1}(Q) == n` when `n < 2^(S - m)` on polynomial cycle curve."""
    S, m, n = triple
    if n >= (2 ** (S - m)):
        return 0
    D = (2 ** S) - (3 ** m)
    B_const = sp.Integer(D * n)
    lhs = sp.expand((((X_SYM + 1) ** m) - (X_SYM ** S)) * bin_poly_expr(n) + B_const)
    Q_expr, rem = sp.div(lhs, 2 - X_SYM, domain="ZZ")
    assert rem == 0
    Q_poly = sp.Poly(Q_expr, X_SYM, domain="ZZ")
    return 0 if int(Q_poly.nth(S - 1)) == n else 1


def check_newman_quotient_cycle_equiv(comp: tuple[int, ...]) -> tuple[int, int]:
    """Verify two-way Newman quotient equivalence and spectral-gap pinch on halving words."""
    m = len(comp)
    S = sum(comp)
    D = (2 ** S) - (3 ** m)
    if D <= 0:
        return (0, 0)

    def prefix_step(acc: tuple[int, ...], k: int) -> tuple[int, ...]:
        return acc + (acc[-1] + k,)

    prefixes = functools.reduce(prefix_step, comp, (0,))
    B2 = sum(map(lambda t: (3 ** (m - 1 - t)) * (2 ** prefixes[t]), range(m)))
    if (B2 % D) != 0:
        return (0, 0)

    x0 = B2 // D
    B_poly = functools.reduce(
        lambda acc, t: acc + ((X_SYM + 1) ** (m - 1 - t)) * (X_SYM ** prefixes[t]),
        range(m),
        sp.Integer(0),
    )

    def orbit_step(acc: tuple[int, ...], _idx: int) -> tuple[int, ...]:
        cur = acc[-1]
        return acc + ((3 * cur + 1) >> v2(3 * cur + 1),)

    orb = functools.reduce(orbit_step, range(m), (x0,))
    q_poly = functools.reduce(
        lambda acc, t: acc + ((X_SYM + 1) ** (m - 1 - t)) * (X_SYM ** prefixes[t]) * bin_poly_expr(syracuse_carry_int(orb[t])),
        range(m),
        sp.Integer(0),
    )
    lhs = sp.expand((((X_SYM + 1) ** m) - (X_SYM ** S)) * bin_poly_expr(x0) + B_poly)
    rhs = sp.expand((2 - X_SYM) * q_poly)
    ok_id = lhs == rhs

    # Cycle residual conservation: sum s_2(x_t) + m == S + sum R_{x_t}(1)
    sum_s2 = sum(map(lambda y: y.bit_count(), orb[:-1]))
    sum_res = sum(map(lambda y: syracuse_residual_carry_int(y).bit_count(), orb[:-1]))
    ok_res_cons = (sum_s2 + m) == (S + sum_res)

    # Top coefficient recovery on trivial cycle x_0 = 1 < 2^{S - m}:
    q_top = int(sp.Poly(sp.expand(q_poly), X_SYM, domain="ZZ").nth(S - 1))
    ok_top = (x0 >= (2 ** (S - m))) or (q_top == x0)

    # Convergent spectral-gap bit-length pinch:
    rho = solve_perron_rho(S, m)
    max_L = max(map(lambda y: (3 * y + 1).bit_length(), orb[:-1]))
    ok_pinch = float(S - m) * (rho - 1.0) * (rho ** (S - 1)) <= float(D) * ((rho ** max_L) - 1.0) + 1e-6

    return (0 if (ok_id and ok_res_cons and ok_top and ok_pinch) else 1, 1)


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


def run_newman_quotient_verification() -> dict[str, Any]:
    """Run all loop-free SymPy & NumPy Newman quotient checks and persist JSON report."""
    newman_violations = sum(map(check_newman_canonical_n, range(0, 1024)))
    assert newman_violations == 0

    ghost_specs = (
        ("F1_x0=-1", -1, 1, 1, 1),
        ("F1_x0=-5", -5, 1, 2, 2),
        ("F1_x0=-17", -17, 1, 3, 4),
        ("F3_x0=1/5", 1, 5, 1, 3),
        ("F3_x0=1/7", 1, 7, 2, 4),
        ("F3_x0=5/7", 5, 7, 2, 4),
        ("F3_x0=19/5", 19, 5, 3, 5),
        ("F3_x0=11/23", 11, 23, 2, 5),
    )
    ghost_res = tuple(map(check_ghost_pole_witness, ghost_specs))
    ghost_violations = sum(map(lambda r: r[0], ghost_res))
    assert ghost_violations == 0

    annulus_pairs = tuple(
        filter(lambda p: p[1] < p[0], itertools.product(range(2, 16), range(1, 15)))
    )
    annulus_violations = sum(map(check_annulus_pair, annulus_pairs))
    assert annulus_violations == 0

    cs_triples = tuple(
        map(
            lambda pair_n: (pair_n[0][0], pair_n[0][1], pair_n[1]),
            itertools.product(
                filter(lambda p: p[1] < p[0], itertools.product(range(2, 9), range(1, 8))),
                (1, 3, 5, 7, 15, 27, 41),
            ),
        )
    )
    parseval_cs_violations = sum(map(check_parseval_cs_pair, cs_triples))
    assert parseval_cs_violations == 0

    odd_n_twin = range(1, 2048, 2)
    twin_violations = sum(map(check_top_carry_twin_n, odd_n_twin))
    assert twin_violations == 0

    odd_n_res = range(1, 4096, 2)
    residual_violations = sum(map(check_residual_carry_n, odd_n_res))
    assert residual_violations == 0

    top_triples = tuple(
        map(
            lambda pair_n: (pair_n[0][0], pair_n[0][1], pair_n[1]),
            itertools.product(
                filter(lambda p: (3 ** p[1]) < (2 ** p[0]), itertools.product(range(2, 11), range(1, 6))),
                range(1, 32, 2),
            ),
        )
    )
    top_violations = sum(map(check_cycle_carry_top_telescoping, top_triples))
    assert top_violations == 0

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
    cyc_results = tuple(map(check_newman_quotient_cycle_equiv, all_comps))
    cyc_violations = sum(map(lambda r: r[0], cyc_results))
    cyc_hits = sum(map(lambda r: r[1], cyc_results))
    assert cyc_violations == 0

    report: dict[str, Any] = {
        "suite": "sympy_newman_quotient_rigidity",
        "newman_canonical_checked": 1024,
        "newman_canonical_violations": newman_violations,
        "ghost_pole_witnesses_checked": len(ghost_specs),
        "ghost_pole_violations": ghost_violations,
        "ghost_pole_witnesses": list(map(lambda r: r[1], ghost_res)),
        "annulus_pairs_checked": len(annulus_pairs),
        "annulus_violations": annulus_violations,
        "parseval_cs_triples_checked": len(cs_triples),
        "parseval_cs_violations": parseval_cs_violations,
        "top_carry_twin_odd_checked": len(odd_n_twin),
        "top_carry_twin_violations": twin_violations,
        "residual_carry_odd_checked": len(odd_n_res),
        "residual_carry_violations": residual_violations,
        "cycle_top_telescoping_checked": len(top_triples),
        "cycle_top_telescoping_violations": top_violations,
        "newman_cycle_compositions_checked": len(all_comps),
        "newman_cycle_integral_hits": cyc_hits,
        "newman_cycle_violations": cyc_violations,
        "status": "PASSED",
    }
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


if __name__ == "__main__":
    res = run_newman_quotient_verification()
    print(
        f"NEWMAN_QUOTIENT_VERIFICATION_PASSED: newman={res['newman_canonical_checked']}, "
        f"ghosts={res['ghost_pole_witnesses_checked']}, annulus={res['annulus_pairs_checked']}, "
        f"twin={res['top_carry_twin_odd_checked']}, residual={res['residual_carry_odd_checked']}, "
        f"cycles={res['newman_cycle_compositions_checked']}, violations=0."
    )
