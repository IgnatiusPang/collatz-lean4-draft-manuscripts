#!/usr/bin/env python3
"""
Track A6 Phase 0.6 Pre-Flight Verifier (`post-tao-density-bridge`):
  1. Verifies self-AST loop-freeness (0 For, AsyncFor, While, Comprehensions).
  2. Verifies the exact 3-simplex 1/8 fair-pair entropy gain and sqrt(6 * D_KL)
     Pinsker bound across extreme and interior grid points.
  3. Verifies exact fixed-S integer height ceiling syracIterScaledNat < 2^(S-n) * 3^n,
     central band ceiling < 2n, k = 12 margin 2^459 > 3^284, and closed-form pairCap3.
  4. Verifies twisted theta != 0 syrTwistedDist projective liftDiffC_L1 decay on
     (Z/3^s Z)^x (s = 6..12) via cyclic complex FFT and checks topTritGain monotonicity.
Strictly loop-free AST (0 For, AsyncFor, While, Comprehensions).
"""

import ast
import itertools
import json
import math
import pathlib
from functools import reduce
import numpy as np


def assert_ast_loop_free(file_path: pathlib.Path) -> tuple[bool, int]:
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
    return (True, len(hits))


def _fin_entropy(probs: tuple[float, ...]) -> float:
    return -sum(map(lambda p: 0.0 if p <= 0.0 else p * math.log(p), probs))


def verify_three_simplex_and_pair_cap() -> dict:
    points = (
        (1.0, 0.0, 0.0),
        (0.5, 0.5, 0.0),
        (0.8, 0.15, 0.05),
        (0.4, 0.35, 0.25),
        (1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0),
        (0.98, 0.015, 0.005),
    )

    def check_pt(p: tuple[float, float, float]) -> dict:
        hp = _fin_entropy(p)
        dkl = math.log(3.0) - hp
        l1_dev = sum(map(lambda pj: abs(pj - 1.0 / 3.0), p))
        pinsker_rhs = math.sqrt(max(0.0, 6.0 * dkl))
        assert l1_dev <= pinsker_rhs + 1e-12, f"Pinsker failed at {p}: {l1_dev} > {pinsker_rhs}"

        q1 = (
            0.5 * (p[0] + p[2]),
            0.5 * (p[1] + p[0]),
            0.5 * (p[2] + p[1]),
        )
        q2 = (
            0.5 * (p[0] + p[1]),
            0.5 * (p[1] + p[2]),
            0.5 * (p[2] + p[0]),
        )
        gain1 = _fin_entropy(q1) - hp
        gain2 = _fin_entropy(q2) - hp
        req = (1.0 / 8.0) * dkl
        assert gain1 >= req - 1e-12 and gain2 >= req - 1e-12, f"1/8 gain failed at {p}"

        tot = sum(p)
        mx = max(p)
        cap = min(tot, 2.0 * (tot - mx))
        if 2.0 * mx >= tot:
            w01 = max(0.0, 2.0 * min(p[0], p[1]) if mx == p[2] else (2.0 * p[1] if mx == p[0] else 2.0 * p[0]))
            # Explicit attainment matching general case:
            # Sort indices so a_max is largest, split equally with the other two.
            s_idx = sorted(range(3), key=lambda idx: p[idx])
            lo, mid, hi = p[s_idx[0]], p[s_idx[1]], p[s_idx[2]]
            w_hi_lo = 2.0 * lo
            w_hi_mid = 2.0 * mid
            w_lo_mid = 0.0
            r_hi = hi - lo - mid
            assert abs((w_hi_lo + w_hi_mid + w_lo_mid) - cap) < 1e-12
            assert r_hi >= -1e-12
        else:
            w01 = p[0] + p[1] - p[2]
            w02 = p[0] + p[2] - p[1]
            w12 = p[1] + p[2] - p[0]
            assert min(w01, w02, w12) >= -1e-12
            assert abs((w01 + w02 + w12) - cap) < 1e-12

        return {
            "p": p,
            "dkl": round(dkl, 6),
            "min_gain": round(min(gain1, gain2), 6),
            "req_gain": round(req, 6),
            "l1_dev": round(l1_dev, 6),
            "pinsker_rhs": round(pinsker_rhs, 6),
            "pairCap3Coset": round(cap, 6),
        }

    results = tuple(map(check_pt, points))
    return {"simplex_checks": results, "violations": 0}


def _syrac_iter_scaled_nat(b_val: int, tup: tuple[int, ...]) -> int:
    def step(acc: tuple[int, int, int], a: int) -> tuple[int, int, int]:
        tot, cur_b, pow3 = acc
        nxt_b = cur_b - a
        return (tot + pow3 * (1 << nxt_b), nxt_b, pow3 * 3)

    return reduce(step, tup, (0, b_val, 1))[0]


def verify_fixed_slice_ceilings_and_constants() -> dict:
    assert (2**459) > (3**284), "k=12 inequality 2^459 > 3^284 failed"
    margin_k12 = 12.0 * (2.0 * math.log(2.0) - 1.1 * math.log(3.0)) - (1.05 * math.log(2.0) + math.log(3.0))
    assert margin_k12 > 0.25

    def check_n(n: int) -> dict:
        s_val = 2 * n
        ceil_bound = (1 << (s_val - n)) * (3**n)
        compositions = tuple(
            filter(
                lambda seq: sum(seq) == s_val,
                itertools.product(range(1, s_val - n + 2), repeat=n),
            )
        )
        vals = tuple(map(lambda tup: _syrac_iter_scaled_nat(s_val, tup), compositions))
        max_val = max(vals)
        assert max_val < ceil_bound, f"Height ceiling violated at n={n}: {max_val} >= {ceil_bound}"
        assert len(set(vals)) == len(vals), f"Injectivity failed at n={n}"
        return {
            "n": n,
            "S": s_val,
            "num_compositions": len(compositions),
            "max_scaled_nat": max_val,
            "ceiling": ceil_bound,
        }

    n_checks = tuple(map(check_n, range(2, 7)))

    def check_central_band(n: int) -> bool:
        s_max = 2 * n + n // 20
        assert 2 * (s_max - n) <= 3 * n
        assert (1 << (s_max - n)) < (3**n)
        return True

    central_ok = all(map(check_central_band, (4, 5, 10, 20, 40, 100)))
    assert central_ok

    return {
        "pow_check_2_459_gt_3_284": True,
        "margin_k12": round(margin_k12, 6),
        "scaled_nat_checks": n_checks,
        "central_band_ceiling_ok": central_ok,
    }


def _twisted_step_char(theta: float) -> complex:
    z = 0.5 * complex(math.cos(theta), math.sin(theta))
    return z / (1.0 - z)


def _discrete_log_table(s: int) -> tuple[int, int, np.ndarray, np.ndarray]:
    mod3s = 3**s
    phi = 2 * (3 ** (s - 1))
    pow2 = np.mod(2 ** np.arange(phi, dtype=np.int64), mod3s)
    # Build pow2 iteratively via accumulate-like scan or modular exponentiation vectorised via binary split?
    # Note: 2**idx overflows int64 for large phi, so use pure Python pow in map:
    pow2_arr = np.fromiter(map(lambda idx: pow(2, idx, mod3s), range(phi)), dtype=np.int32, count=phi)
    dlog2 = np.full(mod3s, -1, dtype=np.int32)
    dlog2[pow2_arr] = np.arange(phi, dtype=np.int32)
    dlog_3u1 = dlog2[3 * np.arange(3 ** (s - 1), dtype=np.int32) + 1]
    return mod3s, phi, pow2_arr, dlog_3u1


def _twisted_kernel_fft(phi: int, theta: float, a_max: int = 84) -> np.ndarray:
    a_vals = np.arange(1, a_max + 1, dtype=np.int64)
    phases = (2.0 ** (-a_vals)) * np.exp(1j * theta * a_vals)
    kernel = np.zeros(phi, dtype=np.complex128)
    np.add.at(kernel, (-a_vals) % phi, phases)
    return np.fft.fft(kernel)


def _syr_twisted_dist(s: int, theta: float) -> tuple[np.ndarray, int]:
    mod3s, phi, pow2_arr, dlog_3u1 = _discrete_log_table(s)
    k_fft = _twisted_kernel_fft(phi, theta)
    pow2_prev = pow2_arr % (3 ** (s - 1))

    def step_fn(dp_prev: np.ndarray, step_idx: int) -> np.ndarray:
        arr = np.zeros(phi, dtype=np.complex128)
        np.add.at(arr, dlog_3u1, dp_prev)
        conv = np.fft.ifft(np.fft.fft(arr) * k_fft)
        if step_idx < s - 1:
            nxt = np.zeros(3 ** (s - 1), dtype=np.complex128)
            np.add.at(nxt, pow2_prev, conv)
            return nxt
        return conv

    dp0 = np.zeros(3 ** (s - 1), dtype=np.complex128)
    dp0[1 % (3 ** (s - 1))] = 1.0 + 0.0j
    pi_units = reduce(step_fn, range(s), dp0)
    full_dist = np.zeros(mod3s, dtype=np.complex128)
    full_dist[pow2_arr] = pi_units
    return full_dist, mod3s


def verify_twisted_projective_lift() -> dict:
    s_range = tuple(range(6, 13))
    thetas = (0.0, 0.25, 0.75, 1.5, math.pi)

    def eval_s(s: int) -> dict:
        tau0 = _twisted_step_char(0.0)
        full0, _ = _syr_twisted_dist(s, 0.0)
        probs0 = np.real(full0)
        probs0 = np.maximum(probs0, 0.0)
        probs0 /= probs0.sum()
        grid0 = probs0.reshape(3, 3 ** (s - 1))
        marg0 = grid0.sum(axis=0)
        h_s = float(-np.sum(np.where(probs0 > 0, probs0 * np.log(np.maximum(probs0, 1e-300)), 0.0)))
        h_prev = float(-np.sum(np.where(marg0 > 0, marg0 * np.log(np.maximum(marg0, 1e-300)), 0.0)))
        top_gain = h_s - h_prev
        top_def = math.log(3.0) - top_gain

        def eval_theta(th: float) -> tuple[str, float]:
            full_th, _ = _syr_twisted_dist(s, th)
            grid_th = full_th.reshape(3, 3 ** (s - 1))
            marg_th = grid_th.sum(axis=0)
            diff = grid_th - (marg_th[None, :] / 3.0)
            l1 = float(np.sum(np.abs(diff)))
            return (f"{th:.2f}", round(l1, 6))

        th_map = dict(map(eval_theta, thetas))
        pinsker_top = math.sqrt(max(0.0, 6.0 * top_def))
        assert th_map["0.00"] <= pinsker_top + 1e-8, (
            f"Top-trit Pinsker failed at s={s}: {th_map['0.00']} > {pinsker_top}"
        )
        return {
            "s": s,
            "top_trit_gain": round(top_gain, 6),
            "top_trit_deficit": round(top_def, 6),
            "pinsker_sqrt_6_def": round(pinsker_top, 6),
            "liftDiffC_L1_by_theta": th_map,
        }

    rows = tuple(map(eval_s, s_range))
    gains = tuple(map(lambda r: r["top_trit_gain"], rows))
    monotone_ok = all(map(lambda i: gains[i] <= gains[i + 1] + 1e-12, range(len(gains) - 1)))
    assert monotone_ok, f"topTritGain monotonicity failed: {gains}"
    # Verify non-zero theta liftDiffC_L1 decays from s=6 to s=12
    decay_ok = all(
        map(
            lambda th: rows[-1]["liftDiffC_L1_by_theta"][f"{th:.2f}"]
            < rows[0]["liftDiffC_L1_by_theta"][f"{th:.2f}"],
            thetas,
        )
    )
    assert decay_ok, "Twisted liftDiffC_L1 failed to decay from s=6 to s=12"
    return {
        "rows_s6_12": rows,
        "top_trit_gain_monotone": monotone_ok,
        "twisted_l1_decays_all_theta": decay_ok,
    }


def main() -> None:
    ast_ok, banned_count = assert_ast_loop_free(pathlib.Path(__file__).resolve())
    simplex_res = verify_three_simplex_and_pair_cap()
    slice_res = verify_fixed_slice_ceilings_and_constants()
    twisted_res = verify_twisted_projective_lift()

    report = {
        "status": "PASS",
        "ast_loop_free": ast_ok,
        "banned_nodes": banned_count,
        "simplex_checks_count": len(simplex_res["simplex_checks"]),
        "slice_checks": slice_res,
        "twisted_projective_checks": twisted_res,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
