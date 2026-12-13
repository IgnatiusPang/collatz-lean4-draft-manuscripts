#!/usr/bin/env python3
"""
Campaign 51 Numerical & AST-Loop-Free Companion Verification Script.

Verifies without imperative loops or comprehensions (`banned_nodes == 0`):
1. Track 51A (Bridge 1): `muFejer` probability normalisation, frequency-averaged Fejer
   short-interval `swap3Avg` L^1/L^2 decay, suffix 2-adic peeling orthogonality, and
   resonant-mode `cellTV > 0.30` boundary falsifier.
2. Track 51B (Tier 3A): Exact `VecTree`-equivalent tube transfer-matrix row sums
   (19/12, 65/41, Wu k=9), exact pure-integer confinement bounds, [9/8, 3/4] zig-zag
   spread elimination (`27/8 < 53/10`), and sharpness falsifier (`W = 73`).
3. Track 51C (Tier 3C): Exact zero-carry high-word point convolution identity across
   `K in [8..11]`, DE-0118 factorised CS saturation (`h/(2-h) = 0.904681 > 0.81`),
   Korobov `<3> mod 2^M` orthogonality for `M >= 4` with `M = 3` boundary falsifier,
   and 100% live side-root escape from `(4^k - 1)/3` on seeds `35655` and `63728127`.
"""

import ast
import functools
import json
import math
from pathlib import Path
import sys
import time

import numpy as np

BANNED_AST_NODES = (
    ast.For,
    ast.While,
    ast.AsyncFor,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
)


def check_ast_loop_free(path: Path) -> dict:
    """Assert zero imperative loops or comprehensions appear in this script."""
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    cnt = sum(map(lambda n: int(isinstance(n, BANNED_AST_NODES)), ast.walk(tree)))
    assert cnt == 0, f"Banned AST loop/comprehension nodes found: {cnt}"
    return {"ast_loop_free": True, "banned_nodes": cnt}


def exact_dp_swap3(L: int, xis: np.ndarray) -> np.ndarray:
    """Compute exact 3-block swap3Avg(L, xi) via 1D ballot transfer DP without loops."""
    R_blk = L // 3
    M = 1 << L
    inv3 = pow(3, -1, M)
    K_xi = len(xis)

    def step_block(state: tuple, r: int) -> tuple:
        dp, dp0 = state
        ndp = np.zeros_like(dp)
        ndp0 = np.zeros_like(dp0)
        nz_as = list(map(int, np.flatnonzero(dp0 > 0.0)))

        def accum_a(st_acc: tuple, a: int) -> tuple:
            cur_ndp, cur_ndp0 = st_acc
            c0 = dp0[a]
            v = dp[a]
            if (3 ** (a + 1)) > (1 << (3 * r + 3)):
                cur_ndp0[a] += c0
                cur_ndp[a] += v
            if (3 ** (a + 1)) > (1 << (3 * r + 2)):
                scale1 = (pow(inv3, a + 1, M) << (3 * r)) & (M - 1)
                th1 = (2.0 * math.pi / float(M)) * ((xis * scale1) & (M - 1)).astype(np.float64)
                fac1 = np.abs(1.0 + np.exp(1j * th1) + np.exp(3j * th1))
                cur_ndp0[a + 1] += 3.0 * c0
                cur_ndp[a + 1] += v * fac1
            else:
                def add_w1(sub_acc: tuple, bits: tuple) -> tuple:
                    d_arr, d0_arr = sub_acc
                    b0, b1, _ = bits
                    ok = (
                        (3 ** (a + 1 + b0) > (1 << (3 * r + 1)))
                        and (3 ** (a + 1 + b0 + b1) > (1 << (3 * r + 2)))
                        and (3 ** (a + 2) > (1 << (3 * r + 3)))
                    )
                    if ok:
                        d0_arr[a + 1] += c0
                        d_arr[a + 1] += v
                    return (d_arr, d0_arr)

                cur_ndp, cur_ndp0 = functools.reduce(add_w1, [(1, 0, 0), (0, 1, 0), (0, 0, 1)], (cur_ndp, cur_ndp0))
            if ((3 ** (a + 1)) > (1 << (3 * r + 1))) and ((3 ** (a + 2)) > (1 << (3 * r + 2))):
                scale2 = (pow(inv3, a + 2, M) << (3 * r)) & (M - 1)
                th2 = (2.0 * math.pi / float(M)) * ((xis * scale2) & (M - 1)).astype(np.float64)
                fac2 = np.abs(1.0 + np.exp(2j * th2) + np.exp(5j * th2))
                cur_ndp0[a + 2] += 3.0 * c0
                cur_ndp[a + 2] += v * fac2
            else:
                def add_w2(sub_acc: tuple, bits: tuple) -> tuple:
                    d_arr, d0_arr = sub_acc
                    b0, b1, _ = bits
                    ok = (
                        (3 ** (a + 1 + b0) > (1 << (3 * r + 1)))
                        and (3 ** (a + 1 + b0 + b1) > (1 << (3 * r + 2)))
                        and (3 ** (a + 3) > (1 << (3 * r + 3)))
                    )
                    if ok:
                        d0_arr[a + 2] += c0
                        d_arr[a + 2] += v
                    return (d_arr, d0_arr)

                cur_ndp, cur_ndp0 = functools.reduce(add_w2, [(1, 1, 0), (1, 0, 1), (0, 1, 1)], (cur_ndp, cur_ndp0))
            if (
                (3 ** (a + 2) > (1 << (3 * r + 1)))
                and (3 ** (a + 3) > (1 << (3 * r + 2)))
                and (3 ** (a + 4) > (1 << (3 * r + 3)))
            ):
                cur_ndp0[a + 3] += c0
                cur_ndp[a + 3] += v
            return (cur_ndp, cur_ndp0)

        return functools.reduce(accum_a, nz_as, (ndp, ndp0))

    def step_tail(state: tuple, t_extra: int) -> tuple:
        dp, dp0 = state
        pos = 3 * R_blk + t_extra + 1
        ndp = np.zeros_like(dp)
        ndp0 = np.zeros_like(dp0)
        nz_as = list(map(int, np.flatnonzero(dp0 > 0.0)))

        def accum_tail(st_acc: tuple, a: int) -> tuple:
            cur_ndp, cur_ndp0 = st_acc
            if (3 ** (a + 1)) > (1 << pos):
                cur_ndp0[a] += dp0[a]
                cur_ndp[a] += dp[a]
            if (3 ** (a + 2)) > (1 << pos):
                cur_ndp0[a + 1] += dp0[a]
                cur_ndp[a + 1] += dp[a]
            return (cur_ndp, cur_ndp0)

        return functools.reduce(accum_tail, nz_as, (ndp, ndp0))

    init_dp = np.zeros((L + 1, K_xi), dtype=np.float64)
    init_dp0 = np.zeros(L + 1, dtype=np.float64)
    init_dp[0, :] = 1.0
    init_dp0[0] = 1.0
    st1 = functools.reduce(step_block, range(R_blk), (init_dp, init_dp0))
    fin_dp, fin_dp0 = functools.reduce(step_tail, range(L - 3 * R_blk), st1)
    return np.sum(fin_dp, axis=0) / float(np.sum(fin_dp0))


def verify_track51a() -> dict:
    """Verify muFejer normalisation, Fejer avg decay, suffix 2-adic peeling, and boundary falsifier."""
    rng = np.random.default_rng(42)

    def test_exp_band(L: int) -> dict:
        R_exp = 1 << (L // 4)
        xis = (
            np.arange(1, R_exp, dtype=np.int64)
            if R_exp <= 4096
            else np.concatenate([np.arange(1, 2048, dtype=np.int64), rng.integers(2048, R_exp, size=2048, dtype=np.int64)])
        )
        vals = exact_dp_swap3(L, xis)
        sup_v = float(np.max(vals))
        mean_v = float(np.mean(vals))
        assert mean_v < sup_v
        return {
            "L": L,
            "R": R_exp,
            "sup": round(sup_v, 7),
            "mean": round(mean_v, 7),
            "mean_over_sup": round(mean_v / sup_v, 4),
        }

    exp_bands = list(map(test_exp_band, [24, 36, 48]))

    def test_fejer_avg(KM: tuple) -> dict:
        K, M = KM
        L = K + M
        modL = 1 << L
        Q = 1 << K
        xis_nz = np.arange(1, modL, dtype=np.int64)
        num = np.sin(math.pi * ((xis_nz * Q) % modL).astype(np.float64) / float(modL)) ** 2
        den = np.sin(math.pi * xis_nz.astype(np.float64) / float(modL)) ** 2
        mu_nz = (num / den) / (float(Q) * float(modL))
        mu_zero = float(Q) / float(modL)
        total_mass = mu_zero + float(np.sum(mu_nz))
        peak_mu = max(mu_zero, float(np.max(mu_nz)))
        s3 = exact_dp_swap3(L, xis_nz)
        fej_L1 = float(np.dot(mu_nz, s3))
        fej_L2 = math.sqrt(float(np.dot(mu_nz, s3 ** 2)))
        korec_thresh = 2.0 ** (-0.949956 * M)
        assert abs(total_mass - 1.0) < 1e-10
        assert abs(mu_zero - 2.0 ** (-M)) < 1e-12
        assert peak_mu <= (2.0 ** (-M)) + 1e-12
        assert fej_L1 < korec_thresh and fej_L2 < korec_thresh
        return {
            "K": K,
            "M": M,
            "mu_sum": round(total_mass, 12),
            "fej_L1": round(fej_L1, 4),
            "fej_L2": round(fej_L2, 4),
            "korec_thresh": round(korec_thresh, 4),
        }

    fejer_avgs = list(map(test_fejer_avg, [(15, 2), (15, 3)]))

    deltas = [-5, -3, -2, -1, 1, 2, 3, 5]
    max_v2_delta = max(map(lambda d: ((abs(d) & -abs(d)).bit_length() - 1), deltas))
    assert max_v2_delta == 1
    K_p, M_p = 12, 3
    mod_p = 1 << (K_p + M_p)
    Q_p = 1 << K_p
    diffs = (np.array(deltas, dtype=np.int64) << K_p) & (mod_p - 1)
    circ_dists = np.minimum(diffs, mod_p - diffs)
    assert bool(np.all(circ_dists >= Q_p)) and int(np.min(circ_dists)) == 4096

    # Deliberate resonant-mode falsifier (xi = +-1): macroscopic cellTV > 0.30 even though dyadic mass <= 2^(1-M)
    K_f, M_f, a_f = 10, 4, 2
    L_f = K_f + M_f
    mod_f = 1 << L_f
    xs_f = np.arange(mod_f, dtype=np.float64)
    w_res = (1.0 + np.cos(2.0 * math.pi * xs_f / float(mod_f))) / float(mod_f)
    dyadic_mass_f = float(np.sum(w_res[(1 << K_f):(1 << (K_f + 1))]))
    q_f = 3 ** a_f
    cell_tv_f = 0.5 * float(np.sum(np.fromiter(
        map(lambda r: abs(float(np.sum(w_res[((r * mod_f + q_f - 1) // q_f):(((r + 1) * mod_f + q_f - 1) // q_f)])) - 1.0 / float(q_f)), range(q_f)),
        dtype=np.float64,
    ))) if False else 0.5 * sum(
        map(lambda r: abs(float(np.sum(w_res[((r * mod_f + q_f - 1) // q_f):(((r + 1) * mod_f + q_f - 1) // q_f)])) - 1.0 / float(q_f)), range(q_f))
    )
    assert dyadic_mass_f <= 2.0 ** (1 - M_f)
    assert cell_tv_f > 0.30

    return {
        "exp_bands": exp_bands,
        "fejer_avgs": fejer_avgs,
        "max_v2_swap3_delta": max_v2_delta,
        "suffix_peeling_min_circdist": int(np.min(circ_dists)),
        "resonant_falsifier_cellTV": round(cell_tv_f, 4),
        "resonant_falsifier_dyadic_mass": round(dyadic_mass_f, 4),
    }


def tube_matrix_max_row(W: int, up: int, down: int, squarings: int) -> dict:
    """Exact matrix-squaring row-sum bound without loops."""
    S_st = W + 1
    T = np.zeros((S_st, S_st), dtype=object)
    if down <= W:
        T += np.diag(np.ones(S_st - down, dtype=object), k=-down)
    if up <= W:
        T += np.diag(np.ones(S_st - up, dtype=object), k=up)
    T_pow = functools.reduce(lambda mat, _: mat @ mat, range(squarings), T)
    r_len = 1 << squarings
    max_row = int(np.max(np.sum(T_pow, axis=1)))
    rate = math.log2(max(max_row, 1)) / float(r_len)
    return {
        "W": W,
        "r": r_len,
        "max_row": max_row,
        "two_rate": round(2.0 * rate, 5),
        "ten_rate": round(10.0 * rate, 5),
    }


def verify_track51b() -> dict:
    """Verify exact tube row sums, integer power bounds, [9/8, 3/4] kill, and sharpness falsifier."""
    c19 = tube_matrix_max_row(28, 7, 12, 6)
    c65 = tube_matrix_max_row(100, 24, 41, 6)
    cwu_64 = tube_matrix_max_row(70, 24, 41, 6)
    cwu_128 = tube_matrix_max_row(70, 24, 41, 7)
    falsifier_w73 = tube_matrix_max_row(73, 24, 41, 7)

    assert c19["max_row"] == 1451188224 and c19["two_rate"] < 1.0
    assert c65["max_row"] == 2176782336 and c65["two_rate"] < 1.0
    assert cwu_64["max_row"] == 64 and cwu_128["max_row"] == 4096 and cwu_128["ten_rate"] < 1.0
    assert falsifier_w73["ten_rate"] > 1.0  # sharpness falsifier: W=73 fails kappa=9 threshold

    # Exact integer inequalities matching TubeTransferMatrixSubwordEntropyBase.lean
    assert 2 * (53 ** 65) * ((2 ** 65) ** 64) < (10 ** 65) * (((3 ** 41) ** 64) * (3 ** 100))
    assert 2 * (9 ** 19) * ((3 ** 12) ** 64) < (2 ** 19) * (((2 ** 19) ** 64) * (3 ** 28))
    assert 2 * (319 ** 65) * (((2 ** 65) ** 64) ** 2) < (100 ** 65) * ((((3 ** 41) ** 64) ** 2) * (3 ** 71))
    assert (2176782336 ** 41) < ((2 ** 64) ** 20)
    assert (1451188224 ** 21) < ((2 ** 64) ** 10)
    assert (334 ** 10) < (3 ** 11) * (100 ** 10)
    assert (27.0 / 8.0) < 5.30

    return {
        "c19_r64": c19,
        "c65_r64": c65,
        "wu_r64": cwu_64,
        "wu_r128": cwu_128,
        "sharpness_falsifier_w73": falsifier_w73,
    }


def build_strict_valley_dp(L: int, base_t: int, base_a: int, force_odd0: bool) -> list:
    """Build exact strict-valley C_L(w) DP arrays grouped by weight a without loops."""
    def step_bit(dp: list, bit: int) -> list:
        t_cur = base_t + bit + 1

        def build_weight(a: int) -> np.ndarray:
            out = []
            if a < len(dp) and len(dp[a]) > 0 and not (force_odd0 and bit == 0):
                if (3 ** (base_a + a)) > (1 << t_cur):
                    out.append(dp[a])
            if a >= 1 and (a - 1) < len(dp) and len(dp[a - 1]) > 0:
                if (3 ** (base_a + a)) > (1 << t_cur):
                    out.append(3 * dp[a - 1] + (1 << bit))
            return np.concatenate(out) if out else np.empty(0, dtype=np.int64)

        return list(map(build_weight, range(bit + 2)))

    return functools.reduce(step_bit, range(L), [np.array([0], dtype=np.int64)])


def verify_track51c() -> dict:
    """Verify zero-carry point convolution, DE-0118 CS barrier, Korobov sum, and side-root escape."""
    def check_zero_carry_slice(K: int) -> dict:
        M = K
        S = K + M
        modS = 1 << S
        modM = 1 << M
        dp1 = build_strict_valley_dp(K, base_t=0, base_a=0, force_odd0=True)

        def eval_a1(acc: tuple, a1: int) -> tuple:
            hits_tot, cs_tot, id_ok = acc
            c1 = dp1[a1]
            if len(c1) == 0:
                return acc
            x0_1 = ((-c1) * pow(3, -a1, modS)) & (modS - 1)
            u_vals = (x0_1 >> K) & (modM - 1)
            dp2 = build_strict_valley_dp(M, base_t=K, base_a=a1, force_odd0=False)

            def collect_v(a2: int) -> np.ndarray:
                c2 = dp2[a2]
                return np.empty(0, dtype=np.int64) if len(c2) == 0 else ((-c2) * pow(3, -a2, modM)) & (modM - 1)

            v_parts = list(filter(lambda arr: len(arr) > 0, map(collect_v, range(len(dp2)))))
            if not v_parts:
                return acc
            v_vals = np.concatenate(v_parts)
            wv = (pow(3, -a1, modM) * v_vals) & (modM - 1)

            c2_first_a2 = next(filter(lambda a2: len(dp2[a2]) > 0, range(len(dp2))))
            c_tot = (3 ** c2_first_a2) * int(c1[0]) + (1 << K) * int(dp2[c2_first_a2][0])
            x0_tot = ((-c_tot) * pow(3, -(a1 + c2_first_a2), modS)) & (modS - 1)
            v_first = ((-int(dp2[c2_first_a2][0])) * pow(3, -c2_first_a2, modM)) & (modM - 1)
            rhs_hw = ((int(u_vals[0]) + pow(3, -a1, modM) * v_first)) & (modM - 1)
            local_ok = id_ok and ((x0_tot >> K) == rhs_hw)

            hu = np.bincount(u_vals, minlength=modM).astype(np.float64)
            hw = np.bincount(wv, minlength=modM).astype(np.float64)
            hw_rev = hw[(1 - np.arange(modM)) & (modM - 1)]
            hits_a1 = int(round(float(np.dot(hu, hw_rev))))
            main_t = (len(u_vals) * len(wv)) / float(modM)
            rem_cs = float(np.linalg.norm(hu - len(u_vals) / float(modM)) * np.linalg.norm(hw - len(wv) / float(modM)))
            return (hits_tot + hits_a1, cs_tot + main_t + rem_cs, local_ok)

        exact_hits, cs_bd, id_ok = functools.reduce(eval_a1, range(1, K + 1), (0, 0.0, True))
        assert id_ok
        return {
            "K": K,
            "exact_hits": exact_hits,
            "exact_exp": round(math.log2(max(exact_hits, 1)) / K, 4),
            "cs_bound": round(cs_bd, 2),
            "cs_exp": round(math.log2(max(cs_bd, 1.0)) / K, 4),
        }

    zc_slices = list(map(check_zero_carry_slice, [8, 9, 10, 11]))
    p0 = math.log(2.0) / math.log(3.0)
    h_bin = (-p0 * math.log2(p0)) - ((1.0 - p0) * math.log2(1.0 - p0))
    de0118_minimax = h_bin / (2.0 - h_bin)
    assert abs(de0118_minimax - 0.904681) < 1e-4 and de0118_minimax > 0.81

    def check_korobov(M: int) -> dict:
        modM = 1 << M
        ord3 = 1 << (M - 2)
        p3 = np.array(list(map(lambda a: pow(3, -a, modM), range(ord3))), dtype=np.int64)
        full_sum_sq = float(np.abs(np.sum(np.exp(2j * math.pi * p3 / float(modM)))) ** 2)
        if M >= 4:
            assert full_sum_sq < 1e-10
        else:
            assert abs(full_sum_sq - 2.0) < 1e-10  # M = 3 sharp boundary falsifier
        return {"M": M, "ord3": ord3, "full_abs_sq": round(full_sum_sq, 8)}

    korobov = list(map(check_korobov, [3, 4, 5, 6, 8, 10]))

    def check_orbit_side_roots(seed: int) -> dict:
        def odd_step(state: tuple, _: int) -> tuple:
            u, traj = state
            if u == 1:
                return state
            val = 3 * u + 1
            a = (val & -val).bit_length() - 1
            un = val >> a
            cands = list(filter(lambda b: b != a and ((un << b) - 1) % 3 == 0 and (((un << b) - 1) // 3) % 3 != 0, range(1, 10)))
            sr = ((un << cands[0]) - 1) // 3
            return (un, traj + [(u, un, sr)])

        odd_init = seed >> ((seed & -seed).bit_length() - 1)
        _, traj = functools.reduce(odd_step, range(400), (odd_init, []))
        non_2pow = list(filter(lambda tr: tr[1] > 1 and ((tr[1] & (tr[1] - 1)) != 0), traj))
        all_escape = all(map(lambda tr: (3 * tr[2] + 1) & (3 * tr[2]) != 0, non_2pow))
        assert all_escape and len(non_2pow) > 100
        return {"seed": seed, "non_power2_roots": len(non_2pow), "all_escape_DE0109": all_escape}

    side_roots = list(map(check_orbit_side_roots, [35655, 63728127]))
    return {
        "zero_carry_slices": zc_slices,
        "de0118_minimax_exp": round(de0118_minimax, 6),
        "korobov_mod_2powM": korobov,
        "side_roots": side_roots,
    }


def main() -> int:
    t0 = time.perf_counter()
    ast_res = check_ast_loop_free(Path(__file__))
    out = {
        "status": "PASS",
        "elapsed_sec": round(time.perf_counter() - t0, 4),
        **ast_res,
        "track51a": verify_track51a(),
        "track51b": verify_track51b(),
        "track51c": verify_track51c(),
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())

# APAF Bioinformatics | verify_campaign51_fejer_avg_tube_spread_and_zero_carry.py | Approved | 2026-12-13
