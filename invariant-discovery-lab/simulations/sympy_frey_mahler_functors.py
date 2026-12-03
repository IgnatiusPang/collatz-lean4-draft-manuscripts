#!/usr/bin/env python3
"""SymPy Symbolic & Loop-Free Verification for the Frey–Carry Curve & Mahler Functors.

Covers:
1. Pillar 1 (Scheme-Theoretic `{0, 1}[X]` Frey–Carry Curve):
   Across all odd integers `n in {1, 3, ..., 1999}`:
   - Exact polynomial factorisation `(X + 1) f_n(X) + 1 - X^k f_{T(n)}(X) = (2 - X) Q_n(X)`
     in `ZZ[X]` with coefficients of `Q_n(X)` in `{0, 1}` and `Q_n(0) = 1`.
   - Multi-fibre specialisation: `Q_n(1) = c(n) + v_2(n+1) + 1`,
     `3 Q_n(-1) = 1 - (-1)^k f_{T(n)}(-1)`, and `2 Q_n(2) = (2n) ^ n ^ 1 ^ (3n + 1)`.
   - Cyclotomic prefix `Q_n(X) = sum_{j < k} X^j + X^k R_n(X)` with `R_n(X) in {0, 1}[X]` and
     exact vanishing criterion `R_n(X) == 0 <=> (k even and bit_k(n) = 0 and (n >> k) fibbinary)`.
   - Zariski tangent jet conservation at `X = 2`, plus 5-step trajectory telescoping and jet
     conservation on `{3, 7, 27, 97, 871}`.
   - Foil `F1` (`3n - 1`) fibbinary carry-free iff theorem across all odd `n < 2000`.
2. Pillar 3 (Metabelian Affine Group & `(2, 3)`-Mahler Modular Rigidity):
   Verifies connected component counts of the `r ~ 2r` and `2k+1 ~ 6k + 3 + d (mod M)`
   graph across moduli `M in 1..200` for `d in {1, 3, 9, 5, 7, 11, 35}`.

Strictly loop-free (`map`, `filter`, `functools.reduce`, `itertools`, recursion only).
"""

from __future__ import annotations

import functools
import json
import math
import pathlib
from typing import Any

import sympy as sp

SIM_DIR = pathlib.Path(__file__).resolve().parent
OUT_JSON = SIM_DIR / "frey_mahler_verification.json"
X_SYM = sp.Symbol("X")


def v2(n: int) -> int:
    """Return 2-adic valuation v_2(n) for n > 0."""
    return (n & -n).bit_length() - 1 if n > 0 else 0


def carries2(a: int, b: int) -> int:
    """Return exact binary carry count s_2(a) + s_2(b) - s_2(a + b)."""
    return a.bit_count() + b.bit_count() - (a + b).bit_count()


def bin_poly_expr(n: int) -> Any:
    """Construct the `{0, 1}[X]` binary generating polynomial f_n(X) recursively."""
    if n == 0:
        return sp.Integer(0)
    return sp.Integer(n & 1) + X_SYM * bin_poly_expr(n >> 1)


def is_fibbinary(q: int) -> bool:
    """Return True iff q has no adjacent 1-bits in binary."""
    return (q & (q >> 1)) == 0


def check_frey_single_odd(n: int) -> tuple[int, dict[str, int]]:
    """Verify all Pillar 1 identities on one odd positive integer n."""
    m = 3 * n + 1
    k = v2(m)
    tn = m >> k
    fn = bin_poly_expr(n)
    ftn = bin_poly_expr(tn)
    lhs = sp.expand((X_SYM + 1) * fn + 1 - (X_SYM**k) * ftn)
    q_expr, rem = sp.div(lhs, 2 - X_SYM, domain="ZZ")
    v_rem = 0 if rem == 0 else 1

    q_poly = sp.Poly(q_expr, X_SYM, domain="ZZ") if q_expr != 0 else None
    q_coeffs = q_poly.all_coeffs() if q_poly is not None else [0]
    v_coeff = 0 if all(map(lambda c: c in (0, 1), q_coeffs)) else 1
    v_q0 = 0 if int(q_expr.subs(X_SYM, 0)) == 1 else 1

    q1 = int(q_expr.subs(X_SYM, 1))
    expected_q1 = carries2(2 * n, n + 1) + v2(n + 1)
    v_q1 = 0 if q1 == expected_q1 else 1

    qm1 = int(q_expr.subs(X_SYM, -1))
    ftn_m1 = int(ftn.subs(X_SYM, -1))
    v_qm1 = 0 if 3 * qm1 == 1 - ((-1) ** k) * ftn_m1 else 1

    q2 = int(q_expr.subs(X_SYM, 2))
    expected_q2 = ((2 * n) ^ n ^ m) >> 1
    v_q2 = 0 if q2 == expected_q2 else 1

    geom_k = functools.reduce(lambda acc, j: acc + X_SYM**j, range(k), sp.Integer(0))
    rn_expr, rem2 = sp.div(sp.expand(q_expr - geom_k), X_SYM**k, domain="ZZ")
    v_prefix = 0 if rem2 == 0 else 1
    r_coeffs = sp.Poly(rn_expr, X_SYM, domain="ZZ").all_coeffs() if rn_expr != 0 else [0]
    v_rcoeff = 0 if all(map(lambda c: c in (0, 1), r_coeffs)) else 1

    q_shift = n >> k
    cond_r0 = (k % 2 == 0) and ((q_shift & 1) == 0) and is_fibbinary(q_shift)
    v_r0_iff = 0 if (rn_expr == 0) == cond_r0 else 1

    dfn2 = int(sp.diff(fn, X_SYM).subs(X_SYM, 2))
    dftn2 = int(sp.diff(ftn, X_SYM).subs(X_SYM, 2))
    jet_lhs = q2 + n + 3 * dfn2
    jet_rhs = k * (2 ** (k - 1)) * tn + (2**k) * dftn2
    v_jet = 0 if jet_lhs == jet_rhs else 1

    m_minus = 3 * n - 1
    k_minus = v2(m_minus)
    tn_minus = m_minus >> k_minus
    ftn_minus = bin_poly_expr(tn_minus)
    q_minus, rem_minus = sp.div(
        sp.expand((X_SYM + 1) * fn - 1 - (X_SYM**k_minus) * ftn_minus),
        2 - X_SYM,
        domain="ZZ",
    )
    v_f1_rem = 0 if rem_minus == 0 else 1
    v_f1_iff = 0 if (q_minus == 0) == is_fibbinary(n) else 1

    total_v = (
        v_rem + v_coeff + v_q0 + v_q1 + v_qm1 + v_q2 + v_prefix + v_rcoeff + v_r0_iff + v_jet + v_f1_rem + v_f1_iff
    )
    return total_v, {
        "n": n,
        "k": k,
        "T": tn,
        "Q2": q2,
        "Q1": q1,
        "Qm1": qm1,
        "R_zero": int(rn_expr == 0),
    }


def syracuse_orbit_steps(x0: int, steps: int) -> tuple[list[int], list[int]]:
    """Build (xs, ks) along `steps` odd Syracuse iterations recursively."""
    if steps == 0:
        return [x0], []
    prev_xs, prev_ks = syracuse_orbit_steps(x0, steps - 1)
    cur = prev_xs[-1]
    val = 3 * cur + 1
    k = v2(val)
    return prev_xs + [val >> k], prev_ks + [k]


def check_multistep_jet(x0: int, m: int = 5) -> dict[str, Any]:
    """Verify exact m-step polynomial and Zariski tangent jet telescoping from x0."""
    xs, ks = syracuse_orbit_steps(x0, m)
    part_s = functools.reduce(lambda acc, k: acc + [acc[-1] + k], ks, [0])
    s_total = part_s[-1]
    f0 = bin_poly_expr(xs[0])
    fm = bin_poly_expr(xs[m])
    b_m = functools.reduce(
        lambda acc, t: acc + ((X_SYM + 1) ** (m - 1 - t)) * (X_SYM ** part_s[t]),
        range(m),
        sp.Integer(0),
    )

    def step_q(t: int) -> Any:
        ft = bin_poly_expr(xs[t])
        ft1 = bin_poly_expr(xs[t + 1])
        qt, rem = sp.div(sp.expand((X_SYM + 1) * ft + 1 - (X_SYM ** ks[t]) * ft1), 2 - X_SYM, domain="ZZ")
        assert rem == 0
        return qt

    q_m = functools.reduce(
        lambda acc, t: acc + ((X_SYM + 1) ** (m - 1 - t)) * (X_SYM ** part_s[t]) * step_q(t),
        range(m),
        sp.Integer(0),
    )
    poly_zero = sp.expand((X_SYM**s_total) * fm - ((X_SYM + 1) ** m) * f0 - (b_m - (2 - X_SYM) * q_m))
    df0_2 = int(sp.diff(f0, X_SYM).subs(X_SYM, 2))
    dfm_2 = int(sp.diff(fm, X_SYM).subs(X_SYM, 2))
    db_2 = int(sp.diff(b_m, X_SYM).subs(X_SYM, 2))
    qm_2 = int(q_m.subs(X_SYM, 2))
    jet_lhs = (2**s_total) * dfm_2 - (3**m) * df0_2 - qm_2
    jet_rhs = m * (3 ** (m - 1)) * xs[0] - s_total * (2 ** (s_total - 1)) * xs[m] + db_2
    return {
        "x0": x0,
        "S": s_total,
        "poly_identity_holds": bool(poly_zero == 0),
        "jet_identity_holds": bool(jet_lhs == jet_rhs),
        "jet_lhs": jet_lhs,
    }


def strip_2_3(m: int) -> int:
    """Return maximal divisor of m coprime to 6 recursively."""
    if m % 2 == 0:
        return strip_2_3(m // 2)
    if m % 3 == 0:
        return strip_2_3(m // 3)
    return m


def modular_component_count(d: int, modulus: int) -> int:
    """Compute connected components on Z/MZ generated by r~2r and 2k+1 ~ 6k+3+d."""
    parent = list(range(modulus))

    def find(x: int) -> int:
        if parent[x] == x:
            return x
        parent[x] = find(parent[x])
        return parent[x]

    def union(a: int, b: int) -> None:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb

    list(map(lambda r: union(r, (2 * r) % modulus), range(modulus)))
    list(map(lambda k: union((2 * k + 1) % modulus, (6 * k + 3 + d) % modulus), range(modulus)))
    return len(set(map(find, range(modulus))))


def verify_mahler_for_d(d: int, max_modulus: int = 200) -> dict[str, Any]:
    """Verify exact component count == divisor_count(gcd(d, strip_2_3(M))) across M = 1..max_modulus."""
    checks = tuple(
        map(
            lambda m: (
                m,
                modular_component_count(d, m),
                int(sp.divisor_count(math.gcd(d, strip_2_3(m)))),
            ),
            range(1, max_modulus + 1),
        )
    )
    mismatches = len(tuple(filter(lambda row: row[1] != row[2], checks)))
    split_moduli = tuple(map(lambda row: row[0], filter(lambda row: row[1] > 1, checks)))
    return {
        "d": d,
        "moduli_checked": max_modulus,
        "mismatches": mismatches,
        "split_count": len(split_moduli),
        "first_splits": list(split_moduli[:6]),
    }


def run_frey_mahler_verification() -> dict[str, Any]:
    """Execute all symbolic and exact empirical checks for Pillars 1 and 3."""
    odd_checks = tuple(map(check_frey_single_odd, range(1, 2000, 2)))
    odd_violations = sum(map(lambda item: item[0], odd_checks))
    multistep_checks = tuple(map(check_multistep_jet, (3, 7, 27, 97, 871)))
    multistep_violations = len(
        tuple(filter(lambda r: not (r["poly_identity_holds"] and r["jet_identity_holds"]), multistep_checks))
    )
    mahler_checks = tuple(map(verify_mahler_for_d, (1, 3, 9, 5, 7, 11, 35)))
    mahler_violations = sum(map(lambda r: r["mismatches"], mahler_checks))

    total_violations = odd_violations + multistep_violations + mahler_violations
    summary: dict[str, Any] = {
        "suite": "frey_carry_curve_and_mahler_rigidity",
        "odd_integers_checked": len(odd_checks),
        "odd_violations": odd_violations,
        "multistep_jet_checks": list(multistep_checks),
        "multistep_violations": multistep_violations,
        "mahler_modular_transitivity": list(mahler_checks),
        "mahler_violations": mahler_violations,
        "total_violations": total_violations,
        "sample_rows": list(map(lambda item: item[1], odd_checks[:6])),
        "status": "PASSED" if total_violations == 0 else "FAILED",
    }
    OUT_JSON.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    assert total_violations == 0, f"Frey/Mahler verification failed: {summary}"
    return summary


if __name__ == "__main__":
    res = run_frey_mahler_verification()
    print(
        f"FREY_MAHLER_VERIFICATION_PASSED: {res['odd_integers_checked']} odd integers, "
        f"{len(res['multistep_jet_checks'])} multi-step trajectories, "
        f"{len(res['mahler_modular_transitivity'])} affine d-systems, 0 violations."
    )
