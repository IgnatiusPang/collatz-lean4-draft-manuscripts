#!/usr/bin/env python3
"""
Loop-free verification probe for Campaign 68 (#475-#480):
- #475: Recursive tree-potential mixed (3/2, 3) Holder energy & Goursat spine gap
- #476: Geodesic matrix scaling, linear log det, & trace-determinant AM-GM
- #477: Strong Rayleigh variance contraction & DE-0157 positive carry covariance (5/32)
- #478: Pretentious distance {2, 3}-excision (<= 5/3) & unit-circle triangle inequality
- #479: Inhomogeneous Duffin-Schaeffer totient mass & log_3(2) exclusion
- #480: Mobius cubic large-sieve amplification & strict dominance over 4/3 + (2/3)^(n+1)
"""

import ast
import functools
import json
import math
import pathlib
import sys
import numpy as np


BANNED_AST = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)


def check_ast_loop_free(path: pathlib.Path) -> int:
    tree = ast.parse(path.read_text())
    return sum(map(lambda n: 1 if isinstance(n, BANNED_AST) else 0, ast.walk(tree)))


def verify_track_475_recursive_potentials() -> dict:
    p = np.array([0.12, 0.25, 0.08, 0.19], dtype=np.float64)
    q = np.array([0.18, 0.14, 0.22, 0.11], dtype=np.float64)
    d = np.array([0.05, 0.09, 0.07, 0.04], dtype=np.float64)
    P = float(np.sqrt(np.sum(p**2)))
    Q = float(np.sqrt(np.sum(q**2)))
    Dp = float(np.sqrt(np.sum((p + d) ** 2)) - P)
    Dq = float(np.sqrt(np.sum((q + d) ** 2)) - Q)
    D = max(Dp, Dq, float(np.sqrt(np.sum(d**2))))
    child_sum = float(np.sum((d * (2 * p + d) * (2 * q + d)) ** (2.0 / 3.0)))
    parent_energy = float((D * (2 * P + D) * (2 * Q + D)) ** (2.0 / 3.0))
    assert child_sum <= parent_energy + 1e-12

    a_val, e_val, q_val = 0.06, 0.14, 0.20
    dK = a_val + e_val
    e_gap = (e_val * (2 * a_val + e_val) * (2 * q_val + e_val)) ** (2.0 / 3.0)
    e_zero = (dK**2 * (2 * q_val + dK)) ** (2.0 / 3.0)
    assert e_gap < e_zero
    return {"child_sum": child_sum, "parent_energy": parent_energy, "goursat_gap": e_zero - e_gap}


def verify_track_476_geodesic_scaling() -> dict:
    rng = np.random.default_rng(68)
    A = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
    L = A + 3.0 * np.eye(4)
    h = np.array([-0.5, -0.2, 0.1, 0.4], dtype=np.float64)
    u = 0.75
    gamma_u = L @ np.diag(np.exp(h * u)) @ L.conj().T
    det_lhs = float(np.real(np.linalg.det(gamma_u)))
    det_rhs = float(abs(np.linalg.det(L)) ** 2 * np.exp(np.sum(h) * u))
    log_err = abs(math.log(det_lhs) - math.log(det_rhs))
    assert log_err < 1e-11

    w = np.array([0.4, 0.3, 0.2, 0.1], dtype=np.float64)
    tr_avg = float(np.sum(np.exp(h * u) * w) / 4.0)
    gm_val = float((np.prod(w) * np.exp(np.sum(h) * u)) ** (1.0 / 4.0))
    assert gm_val <= tr_avg + 1e-15
    return {"log_det_err": log_err, "amgm_gap": tr_avg - gm_val}


def _de0157_eval_m(m_bits: int) -> dict:
    m = np.arange(1 << (m_bits - 1), dtype=np.int64)
    x = 2 * m + 1
    c3 = ((x % 8) + ((2 * x) % 8) + 1) // 8
    c4 = ((x % 16) + ((2 * x) % 16) + 1) // 16
    p00 = float(np.mean((c3 == 0) & (c4 == 0)))
    p01 = float(np.mean((c3 == 0) & (c4 == 1)))
    p10 = float(np.mean((c3 == 1) & (c4 == 0)))
    p11 = float(np.mean((c3 == 1) & (c4 == 1)))
    cov = p11 * p00 - p01 * p10
    assert abs(p00 - 0.25) < 1e-15
    assert abs(p01 - 0.0) < 1e-15
    assert abs(p10 - 0.125) < 1e-15
    assert abs(p11 - 0.625) < 1e-15
    assert abs(cov - 5.0 / 32.0) < 1e-15
    return {"M": m_bits, "p00": p00, "p01": p01, "p10": p10, "p11": p11, "cov": cov}


def verify_track_477_strong_rayleigh_and_de0157() -> dict:
    p_sr = (0.15, 0.35, 0.35, 0.15)
    cov_sr = p_sr[3] * p_sr[0] - p_sr[1] * p_sr[2]
    assert cov_sr <= 0.0
    m_rows = list(map(_de0157_eval_m, range(4, 15)))
    return {"sr_cov_example": cov_sr, "de0157_checked_M": [4, 14], "cov_c3_c4": m_rows[0]["cov"]}


def _sieve_primes(n: int) -> np.ndarray:
    arr = np.arange(2, n + 1, dtype=np.int64)
    is_p = np.ones(n - 1, dtype=bool)
    check = np.arange(2, int(math.isqrt(n)) + 1, dtype=np.int64)
    mask_mat = (arr[:, None] % check[None, :] == 0) & (arr[:, None] > check[None, :])
    is_p = ~np.any(mask_mat, axis=1)
    return arr[is_p]


def verify_track_478_pretentious_distance() -> dict:
    primes = _sieve_primes(200)
    angles_f = np.sin(primes * 0.31)
    angles_g = np.cos(primes * 0.47)
    angles_h = np.sin(primes * 0.73)
    f = np.exp(1j * angles_f)
    g = np.exp(1j * angles_g)
    h = np.exp(1j * angles_h)
    b = f.copy()
    b[primes == 2] = -f[primes == 2]
    b[primes == 3] = 1j * f[primes == 3]

    d2_fg = float(np.sum((1.0 - np.real(f * np.conj(g))) / primes))
    d2_gh = float(np.sum((1.0 - np.real(g * np.conj(h))) / primes))
    d2_fh = float(np.sum((1.0 - np.real(f * np.conj(h))) / primes))
    d2_bg = float(np.sum((1.0 - np.real(b * np.conj(g))) / primes))
    excision_shift = abs(d2_bg - d2_fg)
    assert excision_shift <= 5.0 / 3.0 + 1e-12
    assert math.sqrt(d2_fh) <= math.sqrt(d2_fg) + math.sqrt(d2_gh) + 1e-12
    return {"excision_shift": excision_shift, "triangle_slack": math.sqrt(d2_fg) + math.sqrt(d2_gh) - math.sqrt(d2_fh)}


def _totient(q: int) -> int:
    k = np.arange(1, q + 1, dtype=np.int64)
    return int(np.sum(np.gcd(k, q) == 1))


def verify_track_479_duffin_schaeffer() -> dict:
    q = 30
    phi_q = _totient(q)
    psi_q = 0.05
    mass = (phi_q / q) * psi_q
    row_rad = psi_q / q
    assert abs(2.0 * mass - phi_q * (2.0 * row_rad)) < 1e-15

    alpha = math.log(2.0) / math.log(3.0)
    qs = np.arange(1, 51, dtype=np.int64)
    dists = np.abs(qs * alpha - np.round(qs * alpha))
    min_q_dist = float(np.min(dists))
    assert min_q_dist > 0.0
    return {"q": q, "phi_q": phi_q, "totient_mass": mass, "min_q_log3_2_dist": min_q_dist}


def verify_track_480_mobius_amplification() -> dict:
    def improve(xi: float) -> float:
        return (6.0 * xi - 4.0) / (3.0 * xi - 1.0)

    def geom(n: int) -> float:
        return 4.0 / 3.0 + (2.0 / 3.0) ** (n + 1)

    seq = functools.reduce(lambda acc, _: acc + [improve(acc[-1])], range(10), [2.0])
    strict_flags = list(map(lambda k: (4.0 / 3.0) < seq[k] < geom(k), range(1, 11)))
    assert all(strict_flags)
    xi = 1.6
    M, N = 1000.0, 200.0
    alpha = (6.0 * xi - 5.0) / (3.0 * xi - 1.0)
    P = max(M, N**alpha)
    lhs = P + (P * N) ** (2.0 / 3.0) + (P ** (1.0 - xi)) * (N ** (2.0 * xi - 1.0)) + N
    rhs = 4.0 * (M + (M * N) ** (2.0 / 3.0) + N ** improve(xi))
    assert lhs <= rhs + 1e-9
    assert P * N <= (M * N) ** 2 + 1e-9
    return {"mobius_step1": seq[1], "geom_step1": geom(1), "mobius_step10": seq[10], "geom_step10": geom(10)}


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    banned = check_ast_loop_free(self_path)
    assert banned == 0, f"Forbidden imperative loops/comprehensions detected: {banned}"

    results = {
        "status": "PASS",
        "banned_nodes": banned,
        "track_475": verify_track_475_recursive_potentials(),
        "track_476": verify_track_476_geodesic_scaling(),
        "track_477_de0157": verify_track_477_strong_rayleigh_and_de0157(),
        "track_478": verify_track_478_pretentious_distance(),
        "track_479": verify_track_479_duffin_schaeffer(),
        "track_480": verify_track_480_mobius_amplification(),
    }
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
