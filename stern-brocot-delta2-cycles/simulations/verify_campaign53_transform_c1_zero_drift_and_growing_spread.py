"""Loop-free companion verifier for Campaign 53 (Tracks 53A-I, 53A-II, 53B, 53C & DE-0123..DE-0126)."""

import ast
import functools
import json
import math
import time
from pathlib import Path

import numpy as np


def check_ast_loop_free(path: Path) -> dict:
    """Assert zero imperative loops or comprehensions appear in this script."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    banned = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    cnt = sum(map(lambda n: int(isinstance(n, banned)), ast.walk(tree)))
    return {"ast_loop_free": cnt == 0, "banned_nodes": cnt}


def bin_entropy(p: float) -> float:
    """Binary entropy H_2(p)."""
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


def build_orbit(c: int, x0: int, m: int) -> tuple:
    """Build m-step affine Syracuse orbit (xs, a_vals) without loops."""

    def step(acc: list, _: int) -> list:
        x = acc[-1][0]
        v = 3 * x + c
        a = (v & -v).bit_length() - 1
        return acc + [(v >> a, a)]

    pairs = functools.reduce(step, range(m), [(x0, 0)])
    assert pairs[-1][0] == x0, f"Orbit starting at {x0} for 3x+{c} did not close in {m} steps"
    xs = np.array(list(map(lambda p: p[0], pairs[:-1])), dtype=np.int64)
    a_vals = np.array(list(map(lambda p: p[1], pairs[1:])), dtype=np.int64)
    return xs, a_vals


def extract_valleys(c: int, xs: np.ndarray, a_vals: np.ndarray) -> list:
    """Extract valley parameters (x_v, h_v, d_v, u_v, u_mod8, x_next, mod_2d_c1) without loops."""
    m = len(xs)
    prev_a = np.roll(a_vals, 1)
    v_idx = np.nonzero(prev_a >= 2)[0]

    def valley_record(k: int) -> dict:
        idx = int(v_idx[k])
        nxt = int(v_idx[(k + 1) % len(v_idx)])
        h_v = (nxt - idx) % m
        h_v = m if h_v == 0 else h_v
        peak_idx = (idx + h_v - 1) % m
        d_v = int(a_vals[peak_idx]) - 1
        u_v = (int(xs[idx]) + c) >> h_v
        x_next = int(xs[nxt])
        lhs = (1 << d_v) * x_next + c
        rhs = (3 ** h_v) * u_v
        assert lhs == rhs, f"Valley equation failed: {lhs} != {rhs}"
        assert ((1 << h_v) * u_v - c) == int(xs[idx])
        assert (int(xs[peak_idx]) + c) == 2 * (3 ** (h_v - 1)) * u_v
        return {
            "x_v": int(xs[idx]),
            "x_peak": int(xs[peak_idx]),
            "x_next": x_next,
            "h_v": h_v,
            "d_v": d_v,
            "u_v": u_v,
            "u_mod8": u_v % 8,
            "mod_2d_c1": (rhs - 1) % (1 << d_v),
        }

    return list(map(valley_record, range(len(v_idx))))


def verify_track_53a_i_rising_run_and_growing_spread() -> dict:
    """Verify Track 53A-I: rising-run peak identity, growing beta=1/32 spread, and DE-0123."""
    xs5, a5 = build_orbit(5, 19, 3)
    v5 = extract_valleys(5, xs5, a5)
    assert len(v5) == 1 and v5[0]["x_peak"] == 49 and v5[0]["h_v"] == 3 and v5[0]["u_v"] == 3
    assert v5[0]["x_peak"] + 5 == 54 == 2 * (3 ** 2) * 3
    assert len(xs5) <= len(v5) * (math.log((v5[0]["x_peak"] + 5) / 2.0, 3.0) + 1.0) + 1e-12

    p0 = math.log(2.0) / math.log(3.0)
    h_p0 = bin_entropy(p0)
    hp_p0_abs = abs((math.log(1.0 - p0) - math.log(p0)) / math.log(2.0))
    beta_tangent_max = (1.0 - h_p0) / (h_p0 + p0 * hp_p0_abs)
    beta_cert = 1.0 / 32.0
    subword_exp = (1.0 + beta_cert) * h_p0 + beta_cert * p0 * hp_p0_abs
    xlow_exp = (1.0 - beta_cert * p0 * hp_p0_abs) / h_p0 - beta_cert
    assert beta_cert < beta_tangent_max
    assert subword_exp < 0.995
    assert xlow_exp > 1.0053

    # DE-0123 [1, 8] fast-return bounce foil on 65/41 drift grid (up=24, dn=41, W8=123)
    up, dn = 24, 41
    w8 = int(math.ceil(dn * math.log2(8.0)))

    def eval_l_ret(l_ret: int) -> dict:
        v0 = np.ones((w8 + 1, l_ret), dtype=np.float64)

        def matvec(v: np.ndarray) -> np.ndarray:
            nv = np.zeros_like(v)
            z_up_hi = w8 + 1 - up
            cut_up = max(0, min(z_up_hi, 42 - up))
            if cut_up > 0:
                nv[up : up + cut_up, 0] += np.sum(v[:cut_up, :], axis=1)
            if cut_up < z_up_hi:
                nv[up + cut_up :, 1:] += v[cut_up:z_up_hi, :-1]
            cut_dn = min(w8 + 1, 42 + dn)
            if dn < cut_dn:
                nv[: cut_dn - dn, 0] += np.sum(v[dn:cut_dn, :], axis=1)
            if cut_dn <= w8:
                nv[cut_dn - dn : w8 + 1 - dn, 1:] += v[cut_dn:, :-1]
            return nv

        def lazy_step(v: np.ndarray, _: int) -> np.ndarray:
            nv = 0.5 * v + 0.5 * matvec(v)
            m = float(np.max(nv))
            return nv / m if m > 0.0 else nv

        v_final = functools.reduce(lazy_step, range(450), v0)
        rho = float(np.sum(matvec(v_final)) / np.sum(v_final))
        ht = math.log2(rho)
        assert ht > 0.50, f"DE-0123 foil check failed at L_ret={l_ret}: {ht}"
        return {"L_ret": l_ret, "h_top": round(ht, 6)}

    return {
        "f2_c5_peak_rhs": 54,
        "beta_tangent_max": round(beta_tangent_max, 6),
        "subword_exp_at_beta_cert": round(subword_exp, 6),
        "xlow_exp_at_beta_cert": round(xlow_exp, 6),
        "de0123_checks": list(map(eval_l_ret, (6, 8, 12, 16))),
    }


def verify_track_53a_ii_transforms_a2_a3_a4() -> dict:
    """Verify Track 53A-II: A2 <3> lock + LTE, A3 shortcut-strip + DE-0126, A4 diff + DE-0125."""
    xs13, a13 = build_orbit(13, 131, 15)
    v13 = extract_valleys(13, xs13, a13)
    hit_1393 = list(filter(lambda v: v["x_v"] == 1393, v13))[0]
    assert (hit_1393["h_v"], hit_1393["d_v"], hit_1393["u_v"]) == (1, 4, 703)
    assert hit_1393["u_mod8"] == 7 and hit_1393["mod_2d_c1"] == 12

    def check_lock(flat_idx: int) -> bool:
        h_v = 4 + (flat_idx // 10)
        d_v = 3 + (flat_idx % 10)
        u_u = pow(3, -h_v, 1 << d_v)
        x_n = ((3 ** h_v) * u_u - 1) >> d_v
        return (3 ** h_v) > x_n

    assert all(map(check_lock, range(150)))

    def check_mersenne_lte(d_v: int) -> dict:
        ord_2 = 1 << (d_v - 2)
        val_diff = (3 ** ord_2) - 1
        assert val_diff % (1 << d_v) == 0 and val_diff % (1 << (d_v + 1)) != 0
        return {"d_v": d_v, "ord_mod_2d": ord_2}

    mersenne_lte = list(map(check_mersenne_lte, range(3, 11)))

    # A4 identical-(h, d) divisibility
    pair_hits = list(
        filter(
            lambda p: p[0]["x_v"] < p[1]["x_v"] and p[0]["h_v"] == p[1]["h_v"] and p[0]["d_v"] == p[1]["d_v"],
            map(lambda k: (v13[k // len(v13)], v13[k % len(v13)]), range(len(v13) ** 2)),
        )
    )
    assert len(pair_hits) == 1
    va, vb = pair_hits[0]
    dx = vb["x_v"] - va["x_v"]
    dx_next = vb["x_next"] - va["x_next"]
    mod_hd = 1 << (va["h_v"] + va["d_v"])
    assert (va["x_v"], vb["x_v"], va["h_v"], va["d_v"], dx, mod_hd) == (1087, 1231, 2, 1, 144, 8)
    assert dx % mod_hd == 0 and mod_hd * dx_next == (3 ** va["h_v"]) * dx

    de0125_qs = list(
        map(
            lambda p: round((p[2] + p[1]) / (2.0 * p[1] + p[2]), 4),
            ((60, 10, 30), (60, 20, 30), (60, 5, 40), (100, 2, 50)),
        )
    )
    assert all(map(lambda q: q < 1.0, de0125_qs))

    def shortcut_htop(m_sp: float) -> float:
        up_s, dn_s = 179, 306
        w_s = int(math.ceil(dn_s * math.log2(m_sp))) + 2
        v0_s = np.ones(w_s + 1, dtype=np.float64)

        def mv_s(v: np.ndarray) -> np.ndarray:
            nv = np.zeros_like(v)
            if up_s <= w_s:
                nv[: w_s + 1 - up_s] += v[up_s:]
            if dn_s <= w_s:
                nv[dn_s:] += v[: w_s + 1 - dn_s]
            return nv

        def step_s(v: np.ndarray, _: int) -> np.ndarray:
            nv = v + mv_s(v)
            mx = float(np.max(nv))
            return nv / mx if mx > 0.0 else nv

        vf = functools.reduce(step_s, range(2000), v0_s)
        rho_s = float(np.sum(mv_s(vf)) / np.sum(vf))
        return math.log2(rho_s) if rho_s > 0.0 else 0.0

    h_530 = shortcut_htop(5.30)
    h_hover = shortcut_htop(35.0 / 5.30)
    assert h_530 < 0.461 < 0.50
    assert h_hover > 0.56 > 0.50
    assert math.ceil(math.log2(5.30) / math.log2(8.0 / 3.0)) == 2

    return {
        "a2_f2_1393": {"u_mod8": 7, "mod16_c1_res": 12},
        "a2_uniqueness_locks": 150,
        "a2_mersenne_lte": mersenne_lte,
        "a4_f2_1087_1231_diff": {"dx": dx, "mod_hd": mod_hd, "dx_next": dx_next},
        "de0125_cycle_abc_qs": de0125_qs,
        "a3_shortcut_htop_530": round(h_530, 6),
        "de0126_hover_htop": round(h_hover, 6),
    }


def forward_reach_cop3(w: int, x_lim: int, steps: int = 240) -> np.ndarray:
    """Return sorted numpy array of integers 1 <= n <= x_lim coprime to 3 reaching w."""
    arr0 = np.arange(1, x_lim + 1, dtype=np.int64)
    hit0 = np.zeros(x_lim, dtype=bool)

    def step_collatz(state: tuple, _: int) -> tuple:
        cur, hit = state
        hit_new = hit | (cur == w)
        cur_new = np.where((cur & 1) == 0, cur >> 1, (3 * cur + 1) >> 1)
        return (cur_new, hit_new)

    cur_end, hit_end = functools.reduce(step_collatz, range(steps), (arr0, hit0))
    assert bool(np.all((cur_end <= 2) | hit_end)), f"Incomplete Collatz horizon for w={w}, X={x_lim}"
    return arr0[hit_end & ((arr0 % 3) != 0)]


def verify_track_53b_transform_c1_and_de0124() -> dict:
    """Verify Track 53B: column-stochastic M_{s=1}, mod-9 eigenvector, zero-drift Kirchhoff, DE-0124."""
    v_star = {1: 8.0, 2: 16.0, 4: 11.0, 5: 4.0, 7: 2.0, 8: 22.0}
    v_bar = {1: 7.0, 2: 14.0}
    cop9 = (1, 2, 4, 5, 7, 8)

    def check_k(k: int) -> dict:
        pow_k = 3 ** k
        pow_p = 3 ** (k - 1)
        cop_k = tuple(filter(lambda r: r % 3 != 0, range(pow_k)))
        idx_k = dict(map(lambda pair: (pair[1], pair[0]), enumerate(cop_k)))
        n = len(cop_k)
        m1 = np.zeros((n, n), dtype=np.float64)

        def fill_row(pair: tuple) -> None:
            row_i, r = pair
            m1[row_i, idx_k[(2 * r) % pow_k]] += 0.5
            if (r % 3 == 2) and (((2 * r - 1) // 3) % 3 != 0):
                ch0 = ((2 * r - 1) // 3) % pow_p
                list(
                    map(
                        lambda j: m1.__setitem__(
                            (row_i, idx_k[ch0 + j * pow_p]),
                            m1[row_i, idx_k[ch0 + j * pow_p]] + 0.5,
                        ),
                        (0, 1, 2),
                    )
                )

        list(map(fill_row, enumerate(cop_k)))
        col_err = float(np.max(np.abs(np.sum(m1, axis=0) - 1.0)))
        assert col_err < 1e-14

        r2_idx = np.array(list(map(lambda r: idx_k[(2 * r) % pow_k], cop_k)), dtype=np.int64)
        odd_pairs = tuple(
            filter(lambda pair: (pair[1] % 3 == 2) and (((2 * pair[1] - 1) // 3) % 3 != 0), enumerate(cop_k))
        )
        odd_rows = np.array(list(map(lambda pair: pair[0], odd_pairs)), dtype=np.int64)
        odd_lifts = np.array(
            list(
                map(
                    lambda pair: tuple(
                        map(lambda j: idx_k[(((2 * pair[1] - 1) // 3) % pow_p) + j * pow_p], (0, 1, 2))
                    ),
                    odd_pairs,
                )
            ),
            dtype=np.int64,
        )

        def eig_step(v: np.ndarray, _: int) -> np.ndarray:
            nv = 0.5 * v[r2_idx]
            nv[odd_rows] += 0.5 * np.sum(v[odd_lifts], axis=1)
            vn = 0.5 * v + 0.5 * nv
            return vn / np.mean(vn)

        v_eig = functools.reduce(eig_step, range(1400), np.ones(n, dtype=np.float64))
        nv_eig = 0.5 * v_eig[r2_idx]
        nv_eig[odd_rows] += 0.5 * np.sum(v_eig[odd_lifts], axis=1)
        eig_res = float(np.max(np.abs(nv_eig - v_eig)))
        assert eig_res < 1e-10

        if k == 2:
            v_int = np.array(list(map(lambda r: v_star[r], cop9)), dtype=np.float64)
            assert float(np.max(np.abs((m1 @ v_int) - v_int))) < 1e-14

        cop_p = tuple(filter(lambda r0: r0 % 3 != 0, range(pow_p)))
        lifts_mat = np.array(
            list(map(lambda r0: (idx_k[r0], idx_k[r0 + pow_p], idx_k[r0 + 2 * pow_p]), cop_p)),
            dtype=np.int64,
        )
        vals_mat = v_eig[lifts_mat]
        bars = np.mean(vals_mat, axis=1, keepdims=True)
        rel_fluc = np.abs(vals_mat - bars) / vals_mat
        return {
            "k": k,
            "size": n,
            "col_err": col_err,
            "eig_res": eig_res,
            "l1_mean_fluc": round(float(np.mean(rel_fluc)), 5),
            "linf_max_fluc": round(float(np.max(rel_fluc)), 5),
        }

    eig_tower = list(map(check_k, (2, 3, 4, 5, 6, 7)))
    assert eig_tower[-1]["linf_max_fluc"] > 1.60 and eig_tower[-1]["l1_mean_fluc"] < 0.21

    x_cut = 1200
    v_star_arr = np.zeros(9, dtype=np.float64)
    list(map(lambda kv: v_star_arr.__setitem__(kv[0], kv[1]), v_star.items()))
    v_bar_arr = np.array([0.0, 7.0, 14.0], dtype=np.float64)

    def check_kirchhoff(w: int) -> dict:
        s_x = forward_reach_cop3(w, x_cut, steps=180)
        m_even = s_x[(2 * s_x) > x_cut]
        m_exit = s_x[((s_x & 1) == 1) & (s_x != w) & (((3 * s_x + 1) // 2) > x_cut)]
        m_in = s_x[((s_x & 1) == 1) & (s_x != w) & (((3 * s_x + 1) // 2) <= x_cut)]
        m_28 = s_x[((s_x % 9) == 2) | ((s_x % 9) == 8)]

        # Uniform Kirchhoff identity check
        lhs_u = 0.5 * float(np.sum(1.0 / m_even)) - float(np.sum(1.0 / m_exit))
        rhs_u = (
            1.0 / float(w)
            + float(np.sum(3.0 / (2.0 * m_28 * (2.0 * m_28 - 1.0))))
            + 0.5 * (3.0 * float(np.sum(1.0 / m_28)) - float(np.sum(1.0 / s_x)))
        )
        err_u = abs(lhs_u - rhs_u)
        assert err_u < 1e-13

        # Eigenvector-weighted zero-drift Kirchhoff identity check
        lhs_eig = 0.5 * float(np.sum(v_star_arr[(2 * m_even) % 9] / m_even))
        rhs_eig = (
            v_star[w % 9] / float(w)
            + float(np.sum(v_star_arr[m_exit % 9] / m_exit))
            + float(np.sum(v_bar_arr[m_in % 3] / (m_in * (3.0 * m_in + 1.0))))
            + float(np.sum((v_star_arr[m_in % 9] - v_bar_arr[m_in % 3]) / m_in))
        )
        err_eig = abs(lhs_eig - rhs_eig)
        assert err_eig < 1e-13
        return {"w": w, "err_uniform": err_u, "err_eigvec": err_eig}

    return {
        "eig_tower_de0124": eig_tower,
        "kirchhoff_checks": list(map(check_kirchhoff, (5, 7, 11, 13, 23, 35, 103))),
    }


def verify_track_53c_dyadic_telescoping() -> dict:
    """Verify Track 53C: dyadic shell telescoping across all 39 odd coprime-to-3 seeds [5..119]."""
    v_star = {1: 8.0, 2: 16.0, 4: 11.0, 5: 4.0, 7: 2.0, 8: 22.0}
    v_star_arr = np.zeros(9, dtype=np.float64)
    list(map(lambda kv: v_star_arr.__setitem__(kv[0], kv[1]), v_star.items()))
    v_bar_arr = np.array([0.0, 7.0, 14.0], dtype=np.float64)

    ws = tuple(filter(lambda w: w % 3 != 0, range(5, 120, 2)))
    assert len(ws) == 39

    def eval_seed(w: int) -> dict:
        x_hi = 32 * w
        s_x = forward_reach_cop3(w, x_hi, steps=260)
        m_in = s_x[((s_x & 1) == 1) & (s_x != w) & (((3 * s_x + 1) // 2) <= x_hi)]
        seed_term = v_star[w % 9] / float(w)
        jac_term = float(np.sum(v_bar_arr[m_in % 3] / (m_in * (3.0 * m_in + 1.0))))
        fluc_term = float(np.sum((v_star_arr[m_in % 9] - v_bar_arr[m_in % 3]) / m_in))
        scaled_net = (seed_term + jac_term + fluc_term) * float(w)
        assert scaled_net >= 0.80
        return {"w": w, "scaled_net": round(scaled_net, 4), "fluc_pos": fluc_term >= 0.0}

    seed_results = list(map(eval_seed, ws))

    w_tel = 23
    s_full = forward_reach_cop3(w_tel, 32 * w_tel, steps=260)
    lh_full = float(np.sum(1.0 / s_full))

    def shell_flux(j: int) -> float:
        x_hi = (1 << j) * w_tel
        x_lo = (1 << (j - 1)) * w_tel
        s_j = forward_reach_cop3(w_tel, x_hi, steps=260)
        m_shell = s_j[(2 * s_j) > x_hi]
        assert bool(np.all(m_shell > x_lo))
        return 0.5 * float(np.sum(v_star_arr[(2 * m_shell) % 9] / m_shell))

    shells = list(map(shell_flux, range(1, 6)))
    total_shell_flux = float(sum(shells))
    assert lh_full >= total_shell_flux / 22.0 - 1e-12
    return {
        "num_seeds_verified": len(seed_results),
        "min_scaled_net": min(seed_results, key=lambda d: d["scaled_net"]),
        "w23_telescoping": {
            "logHarmonicSum_32w": round(lh_full, 6),
            "sum_5_shells_div_22": round(total_shell_flux / 22.0, 6),
        },
    }


def main() -> None:
    t0 = time.perf_counter()
    ast_info = check_ast_loop_free(Path(__file__))
    assert ast_info["ast_loop_free"], f"Banned AST nodes detected: {ast_info}"
    res = {
        "status": "PASS",
        "elapsed_s": 0.0,
        **ast_info,
        "track_53a_i": verify_track_53a_i_rising_run_and_growing_spread(),
        "track_53a_ii": verify_track_53a_ii_transforms_a2_a3_a4(),
        "track_53b": verify_track_53b_transform_c1_and_de0124(),
        "track_53c": verify_track_53c_dyadic_telescoping(),
    }
    res["elapsed_s"] = round(time.perf_counter() - t0, 4)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign53_transform_c1_zero_drift_and_growing_spread.py | Approved | 2026-12-14
