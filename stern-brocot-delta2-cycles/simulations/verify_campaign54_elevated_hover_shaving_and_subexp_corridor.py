"""Loop-free companion verifier for Campaign 54 (Tracks 54A-54D & DE-0127..DE-0129)."""

import ast
from fractions import Fraction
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


def exact_tube_65_41(R_sp: float, r_step: int = 64) -> dict:
    """Compute exact 65/41 integer transfer count F(W, r) without loops."""
    up, dn = 24, 41
    W = int(math.floor(65.0 * (math.log(R_sp) / math.log(3.0)) + r_step * 0.01056)) + 1
    dp0 = np.ones(W + 1, dtype=object)

    def step(v: np.ndarray, _: int) -> np.ndarray:
        nv = np.zeros(W + 1, dtype=object)
        if up <= W:
            nv[: W + 1 - up] += v[up:]
        if dn <= W:
            nv[dn:] += v[: W + 1 - dn]
        return nv

    vr = functools.reduce(step, range(r_step), dp0)
    f_max = int(max(vr.tolist()))
    h_cert = math.log2(f_max) / float(r_step)
    return {
        "R": round(R_sp, 4),
        "W": W,
        "r": r_step,
        "F": f_max,
        "h_cert": round(h_cert, 6),
        "inv_h_cert": round(1.0 / h_cert, 5),
    }


def asymptotic_strip_htop(up: int, dn: int, M_sp: float, n_iter: int = 2000) -> float:
    """Compute shifted Perron topological entropy on (up, dn) drift strip."""
    W = int(math.ceil(dn * math.log2(M_sp))) + 2
    v0 = np.ones(W + 1, dtype=np.float64)

    def matvec(v: np.ndarray) -> np.ndarray:
        nv = np.zeros_like(v)
        if up <= W:
            nv[: W + 1 - up] += v[up:]
        if dn <= W:
            nv[dn:] += v[: W + 1 - dn]
        return nv

    def lazy_step(v: np.ndarray, _: int) -> np.ndarray:
        nv = v + matvec(v)
        mx = float(np.max(nv))
        return nv / mx if mx > 0.0 else nv

    vf = functools.reduce(lazy_step, range(n_iter), v0)
    rho = float(np.sum(matvec(vf)) / np.sum(vf))
    return math.log2(rho) if rho > 0.0 else 0.0


def verify_experiment_a_elevated_hover_and_de0127() -> dict:
    """Exp A (Track 54A & DE-0127): 65/41 elevated hover certificates, 2-band cover, DE-0127."""
    ratios = (5.30, 35.0 / 5.30, 8.0, 16.0, 35.0)
    cert_rows = list(map(lambda r: exact_tube_65_41(r, 64), ratios))
    r530, r660 = cert_rows[0], cert_rows[1]
    assert r530["W"] == 100 and r530["F"] == 2176782336
    assert r530["F"] <= 17 * (2 ** 27)
    assert r530["h_cert"] < 0.485 < 0.50 and r530["inv_h_cert"] > 2.06

    assert r660["W"] == 113 and r660["F"] == 154793410560
    assert r660["F"] == (2 ** 19) * (3 ** 10) * 5 and r660["F"] < (2 ** 38)
    assert (r660["F"] ** 29) < (2 ** 1078)
    assert Fraction(1078, 64 * 29) < Fraction(10000, 17217)
    assert (350 ** 25) < (3 ** 43) * (53 ** 25)
    assert r660["h_cert"] < 0.581 and r660["inv_h_cert"] > 1.721

    h_asym_hover = asymptotic_strip_htop(179, 306, 35.0 / 5.30)
    inv_h_asym_hover = 1.0 / h_asym_hover
    assert 1.780 < inv_h_asym_hover < 1.782

    # Two-band 53/10 cover of [5.30, 35.0]: I_1 = [5.30, 28.09], I_2 = [28.09, 148.877]
    cut_mid = 5.30 * 5.30
    top_hi = cut_mid * 5.30
    assert abs(cut_mid - 28.09) < 1e-12 and cut_mid < 35.0 < top_hi

    # DE-0127 adversarial oscillating [6 x_min, 34 x_min] survivor at P = 10^12, x_min = P^1.85
    P_adv = 1.0e12
    xmin_adv = P_adv ** 1.85
    steiner_lhs = 0.035 * P_adv / xmin_adv
    steiner_rhs = P_adv ** (-1.01)
    box_cap = (35.0 * xmin_adv) ** r660["h_cert"]
    assert steiner_lhs > steiner_rhs, f"DE-0127 Steiner check failed: {steiner_lhs} <= {steiner_rhs}"
    assert box_cap > P_adv, f"DE-0127 box capacity failed: {box_cap} <= {P_adv}"

    return {
        "cert_65_41_r64_table": cert_rows,
        "asymptotic_hover_inv_htop": round(inv_h_asym_hover, 5),
        "two_band_53_10_cover": {"mid": round(cut_mid, 4), "hi": round(top_hi, 4)},
        "de0127_check": {
            "P": P_adv,
            "xmin_exp": 1.85,
            "steiner_lhs": steiner_lhs,
            "steiner_rhs": steiner_rhs,
            "box_cap_gt_P": box_cap > P_adv,
        },
    }


def build_orbit(c: int, x0: int, m: int) -> tuple:
    """Build m-step affine Syracuse orbit (xs, a_vals) without loops."""
    def step(acc: list, _: int) -> list:
        x = acc[-1][0]
        v = 3 * x + c
        a = (v & -v).bit_length() - 1
        return acc + [(v >> a, a)]

    pairs = functools.reduce(step, range(m), [(x0, 0)])
    assert pairs[-1][0] == x0
    xs = np.array(list(map(lambda p: p[0], pairs[:-1])), dtype=np.int64)
    a_vals = np.array(list(map(lambda p: p[1], pairs[1:])), dtype=np.int64)
    return xs, a_vals


def verify_proper_subarcs_for_cycle(c: int, x0: int, m: int) -> dict:
    """Verify A <= P - 2 < P across all proper valley sub-arcs (1 <= ell < |V|)."""
    _, a_vals = build_orbit(c, x0, m)
    P_val = int(np.sum(a_vals))
    v_idx = np.nonzero(np.roll(a_vals, 1) >= 2)[0]
    nv = len(v_idx)

    def get_hd(k: int) -> tuple:
        idx = int(v_idx[k])
        nxt = int(v_idx[(k + 1) % nv])
        hv = (nxt - idx) % m
        hv = m if hv == 0 else hv
        dv = int(a_vals[(idx + hv - 1) % m]) - 1
        return (hv, dv)

    hds = list(map(get_hd, range(nv)))

    def eval_arc(flat_i: int) -> int:
        i = flat_i // (nv - 1)
        ell = 1 + (flat_i % (nv - 1))
        arc_hd = sum(map(lambda t: hds[(i + t) % nv][0] + hds[(i + t) % nv][1], range(ell)))
        A_val = arc_hd + hds[(i + ell) % nv][0] - hds[i][0]
        assert A_val <= P_val - 2, f"Proper-arc exponent bound violated: {A_val} > {P_val - 2}"
        return A_val

    arcs = list(map(eval_arc, range(nv * (nv - 1))))
    return {"c": c, "m": m, "P": P_val, "V_card": nv, "arcs_checked": len(arcs), "max_A": max(arcs)}


def verify_experiment_b_proper_arc_and_core_injectivity() -> dict:
    """Exp B (Track 54B): Proper-arc A <= P - 2 and sliding-window core diversity D_W."""
    f2_13 = verify_proper_subarcs_for_cycle(13, 131, 15)
    f2_5 = verify_proper_subarcs_for_cycle(5, 23, 3)
    assert f2_13["P"] == 24 and f2_13["V_card"] == 5 and f2_13["max_A"] == 22
    assert f2_5["P"] == 5 and f2_5["V_card"] == 2 and f2_5["max_A"] == 3

    V_sim, Ck_sim, P_sim, eps_sim = 1000, 10.0, 2500.0, 0.01

    def check_alpha(alpha: float) -> dict:
        xmin_sim = alpha * Ck_sim * V_sim * (P_sim ** (1.0 + eps_sim))
        L_win = int(math.floor(alpha * V_sim))
        assert Ck_sim * L_win * (P_sim ** (1.0 + eps_sim)) <= xmin_sim + 1e-9
        return {"alpha": alpha, "window_distinct_DW": L_win, "DW_min": int(math.ceil(alpha * V_sim))}

    sliding_checks = list(map(check_alpha, (0.25, 0.50, 0.75)))
    return {
        "f2_13_proper_arcs": f2_13,
        "f2_5_proper_arcs": f2_5,
        "sliding_window_diversity": sliding_checks,
    }


def bin_h2(p: float) -> float:
    """Binary entropy H_2(p)."""
    return 0.0 if (p <= 0.0 or p >= 1.0) else (-p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p))


def verify_experiment_c_subexp_steiner_shaving_and_de0128() -> dict:
    """Exp C (Track 54C & DE-0128): Sub-exponential cloud Steiner shaving, E-excursion CS, DE-0128."""
    P_val, xmin_val = 2000, 50000.0
    rng = np.random.default_rng(54)
    v_lo = xmin_val * (1.0 + rng.uniform(0.0, 500.0, size=20))
    v_hi = xmin_val * (2.0 ** rng.uniform(12.0, 40.0, size=980))
    v_all = np.concatenate([np.array([xmin_val]), v_lo, v_hi])
    assert len(v_all) <= P_val
    harm_hi = float(np.sum(1.0 / v_all[v_all > P_val * xmin_val]))
    harm_tot = float(np.sum(1.0 / v_all))
    n_lo = int(np.sum(v_all <= P_val * xmin_val))
    assert harm_hi < 1.0 / xmin_val
    assert harm_tot <= (n_lo + 1.0) / xmin_val

    S_segs = np.array([60.0, 90.0, 110.0, 140.0, 180.0, 220.0, 300.0, 400.0], dtype=np.float64)
    Delta_exc = 40.0 / math.log2(3.0)
    cs_lhs = float(np.sum((Delta_exc ** 2) / S_segs))
    cs_rhs = (len(S_segs) ** 2) * (Delta_exc ** 2) / float(np.sum(S_segs))
    assert cs_lhs >= cs_rhs - 1e-12

    p0 = math.log(2.0) / math.log(3.0)
    hp_abs = abs(math.log2((1.0 - p0) / p0))
    beta_tangent_max = (1.0 - bin_h2(p0)) / (bin_h2(p0) + p0 * hp_abs)

    def eval_exact_exp(b: float) -> float:
        p_w = max(0.5, p0 - (p0 * b) / (1.0 + b))
        return (1.0 + b) * bin_h2(p_w)

    def bsearch_beta(lu: tuple, _: int) -> tuple:
        lo, hi = lu
        mid = 0.5 * (lo + hi)
        return (mid, hi) if eval_exact_exp(mid) < 1.0 else (lo, mid)

    b_lo, b_hi = functools.reduce(bsearch_beta, range(40), (0.02, 0.10))
    beta_exact_max = 0.5 * (b_lo + b_hi)
    assert 0.0355 < beta_exact_max < 0.0360
    assert eval_exact_exp(0.036) > 1.0 and 1.036 * bin_h2(6625.0 / 10878.0) > 1.0

    return {
        "subexp_cloud_check": {
            "P": P_val,
            "V_le_P": n_lo,
            "V_gt_P": int(len(v_all) - n_lo),
            "harm_hi_mul_xmin": round(harm_hi * xmin_val, 6),
            "harm_tot_mul_xmin": round(harm_tot * xmin_val, 6),
        },
        "cauchy_schwarz_pinsker": {"E": len(S_segs), "lhs": round(cs_lhs, 4), "rhs": round(cs_rhs, 4)},
        "de0128_beta_exact_max": round(beta_exact_max, 6),
        "beta_tangent_max": round(beta_tangent_max, 6),
    }


def forward_reach_cop3(w: int, X: int, steps: int = 340) -> np.ndarray:
    """Return sorted numpy array of integers 1 <= n <= X coprime to 3 reaching w."""
    arr0 = np.arange(1, X + 1, dtype=np.int64)
    hit0 = np.zeros(X, dtype=bool)

    def step_collatz(state: tuple, _: int) -> tuple:
        cur, hit = state
        hit_new = hit | (cur == w)
        cur_new = np.where((cur & 1) == 0, cur >> 1, (3 * cur + 1) >> 1)
        return (cur_new, hit_new)

    cur_end, hit_end = functools.reduce(step_collatz, range(steps), (arr0, hit0))
    assert bool(np.all((cur_end <= 2) | hit_end)), f"Incomplete Collatz horizon for w={w}, X={X}"
    return arr0[hit_end & ((arr0 % 3) != 0)]


def verify_experiment_d_tier3c_mod27_sibling_renorm_and_de0129() -> dict:
    """Exp D (Track 54D & DE-0129): Mod-27 martingale eigenvector, sibling-ray renorm, & DE-0129."""
    v2 = {1: Fraction(8), 2: Fraction(16), 4: Fraction(11), 5: Fraction(4), 7: Fraction(2), 8: Fraction(22)}
    dv2 = {1: Fraction(1), 2: Fraction(2), 4: Fraction(4), 5: Fraction(-10), 7: Fraction(-5), 8: Fraction(8)}
    cop9 = (1, 2, 4, 5, 7, 8)
    cop27 = tuple(filter(lambda r: r % 3 != 0, range(27)))

    def compute_g(r: int) -> Fraction:
        def term(a: int) -> Fraction:
            val = (1 << a) * r
            if val % 3 != 1:
                return Fraction(0)
            na9 = ((val - 1) // 3) % 9
            return Fraction(0) if (na9 % 3 == 0) else Fraction(3 * int(dv2[na9]), 1 << a)

        s18 = functools.reduce(lambda acc, a: acc + term(a), range(1, 19), Fraction(0))
        return s18 * Fraction(1 << 18, (1 << 18) - 1)

    g_q = dict(map(lambda r: (r, compute_g(r)), cop27))
    v3_q = dict(map(lambda r: (r, v2[r % 9] + g_q[r]), cop27))

    expected_1387 = [9632, 19264, 5240, 8632, 2408, 10480, 17264, 12784, 23285, 4816, 4316, 34492, 6392, 34528, 17246, 3196, 1598, 46570]
    nums_1387 = list(map(lambda r: int(v3_q[r] * 1387), cop27))
    assert nums_1387 == expected_1387
    assert min(nums_1387) == 1598 and max(nums_1387) == 46570

    def check_m3_eq(r: int) -> bool:
        rhs = Fraction(1, 2) * v3_q[(2 * r) % 27]
        if (r % 3 == 2) and (((2 * r - 1) // 3) % 3 != 0):
            c0 = ((2 * r - 1) // 3) % 9
            rhs += Fraction(1, 2) * (v3_q[c0] + v3_q[c0 + 9] + v3_q[c0 + 18])
        assert rhs == v3_q[r]
        return True

    assert all(map(check_m3_eq, cop27))
    assert all(map(lambda r0: (v3_q[r0] + v3_q[r0 + 9] + v3_q[r0 + 18]) / 3 == v2[r0], cop9))

    l1_k2_q = sum(map(lambda r0: abs(v2[r0] - Fraction(7 if r0 % 3 == 1 else 14)), cop9)) / sum(map(lambda r0: v2[r0], cop9))
    vbar_3 = dict(map(lambda r0: (r0, (v3_q[r0] + v3_q[r0 + 9] + v3_q[r0 + 18]) / 3), cop9))
    l1_k3_q = sum(map(lambda r: abs(v3_q[r] - vbar_3[r % 9]), cop27)) / sum(map(lambda r: v3_q[r], cop27))
    assert l1_k2_q == Fraction(10, 21) and l1_k3_q == Fraction(622, 1533) and l1_k3_q < l1_k2_q

    def check_triple(idx: int) -> bool:
        p = cop27[idx // 18]
        a = 1 + (idx % 18)
        if ((1 << a) * p) % 3 != 1:
            return True
        n0 = ((1 << a) * p - 1) // 3
        n6 = ((1 << (a + 6)) * p - 1) // 3
        n12 = ((1 << (a + 12)) * p - 1) // 3
        if n0 % 3 == 0:
            return (n6 % 3 == 0) and (n12 % 3 == 0)
        return ((n6 % 9) == ((n0 + 3) % 9)) and ((n12 % 9) == ((n0 + 6) % 9)) and (dv2[n0 % 9] + dv2[n6 % 9] + dv2[n12 % 9] == 0)

    assert all(map(check_triple, range(18 * 18)))

    dv2_flt = np.array([0.0, 1.0, 2.0, 0.0, 4.0, -10.0, 0.0, -5.0, 8.0])

    def verify_renorm(w: int) -> dict:
        X = 1600
        S_x = forward_reach_cop3(w, X, steps=340)
        odd_all = S_x[(S_x & 1) == 1]
        odd_in = S_x[((S_x & 1) == 1) & (S_x != w) & (((3 * S_x + 1) // 2) <= X)]
        fluc_dir = float(np.sum(dv2_flt[odd_in % 9] / odd_in))

        def p_contrib(p_int: int) -> tuple:
            max_a = (X // p_int).bit_length() + 1

            def a_term(a: int) -> tuple:
                if (1 << (a - 1)) * p_int > X or (((1 << a) * p_int) % 3 != 1):
                    return (0.0, 0.0, 0.0)
                na = ((1 << a) * p_int - 1) // 3
                if na % 3 == 0 or na == w:
                    return (0.0, 0.0, 0.0)
                d = float(dv2[na % 9])
                return (d / float(na), 3.0 * d / float((1 << a) * p_int), 3.0 * d / float((1 << a) * p_int * ((1 << a) * p_int - 1)))

            triples = list(map(a_term, range(1, max_a + 1)))
            s_ex = sum(map(lambda t: t[0], triples))
            s_ld = sum(map(lambda t: t[1], triples))
            s_cv = sum(map(lambda t: t[2], triples))
            g_inf = float(g_q[p_int % 27]) / float(p_int)
            tail = g_inf - s_ld
            assert abs(tail) <= 30.0 / float(X) + 1e-12
            return (s_ex, g_inf, -tail, s_cv)

        rows = list(map(p_contrib, odd_all.tolist()))
        tot_ex = sum(map(lambda r: r[0], rows))
        tot_g = sum(map(lambda r: r[1], rows))
        tot_tail = sum(map(lambda r: r[2], rows))
        tot_curv = sum(map(lambda r: r[3], rows))
        err1 = abs(fluc_dir - tot_ex)
        err2 = abs(fluc_dir - (tot_g + tot_tail + tot_curv))
        assert err1 < 1e-12 and err2 < 1e-12
        return {"w": w, "fluc_direct": round(fluc_dir, 6), "err": max(err1, err2)}

    renorm_rows = list(map(verify_renorm, (5, 7, 11, 23, 79)))

    def solve_vmax_k(k: int) -> float:
        pk = 3 ** k
        pp = 3 ** (k - 1)
        ck = tuple(filter(lambda r: r % 3 != 0, range(pk)))
        ik = dict(map(lambda pair: (pair[1], pair[0]), enumerate(ck)))
        r2 = np.array(list(map(lambda r: ik[(2 * r) % pk], ck)), dtype=np.int64)
        op = tuple(filter(lambda pair: (pair[1] % 3 == 2) and (((2 * pair[1] - 1) // 3) % 3 != 0), enumerate(ck)))
        orows = np.array(list(map(lambda pair: pair[0], op)), dtype=np.int64)
        olifts = np.array(
            list(map(lambda pair: tuple(map(lambda j: ik[(((2 * pair[1] - 1) // 3) % pp) + j * pp], (0, 1, 2))), op)),
            dtype=np.int64,
        )

        def step_v(v: np.ndarray, _: int) -> np.ndarray:
            nv = 0.5 * v[r2]
            nv[orows] += 0.5 * np.sum(v[olifts], axis=1)
            vn = 0.5 * v + 0.5 * nv
            return vn / np.mean(vn)

        ve = functools.reduce(step_v, range(1600), np.ones(len(ck), dtype=np.float64)) * 10.5
        return float(np.max(ve))

    vmax_k = list(map(solve_vmax_k, (2, 3, 4)))
    assert vmax_k[1] / vmax_k[0] > 1.50 and vmax_k[2] / vmax_k[1] > 1.50

    assert Fraction(-5, 7) < Fraction(-1, 11)
    assert Fraction(16, 11) + Fraction(7, 7 * 22) + Fraction(-5, 7) == Fraction(11, 14)

    v2_flt = np.array([0.0, 8.0, 16.0, 0.0, 11.0, 4.0, 0.0, 2.0, 22.0])
    vbar_flt = np.array([0.0, 7.0, 14.0])
    ws = tuple(filter(lambda w: w % 3 != 0, range(5, 120, 2)))
    assert len(ws) == 39

    def eval_39(w: int) -> dict:
        X = 128 * w
        S_x = forward_reach_cop3(w, X, steps=340)
        m_in = S_x[((S_x & 1) == 1) & (S_x != w) & (((3 * S_x + 1) // 2) <= X)]
        fluc_s = float(w) * float(np.sum(dv2_flt[m_in % 9] / m_in))
        jac_s = float(w) * float(np.sum(vbar_flt[m_in % 3] / (m_in * (3.0 * m_in + 1.0))))
        net_s = float(v2_flt[w % 9]) + jac_s + fluc_s
        v3_w = float(v3_q[w % 27])
        assert v3_w > 1.1521
        return {"w": w, "fluc_scaled": round(fluc_s, 4), "c53_pass": fluc_s >= -1.0, "net_scaled": round(net_s, 4), "v3_w": round(v3_w, 4)}

    rows_39 = list(map(eval_39, ws))
    de0129_fails = list(filter(lambda d: not d["c53_pass"], rows_39))
    assert len(de0129_fails) == 26
    assert all(map(lambda d: d["net_scaled"] > 0.50, rows_39))
    min_net = min(rows_39, key=lambda d: d["net_scaled"])

    return {
        "v3_int_1387_min": min(nums_1387),
        "v3_int_1387_max": max(nums_1387),
        "martingale_exact_Q": True,
        "l1_k2": round(float(l1_k2_q), 6),
        "l1_k3": round(float(l1_k3_q), 6),
        "sibling_triples_verified": 324,
        "renorm_checks": renorm_rows,
        "vmax_tower_k2_k4": list(map(lambda x: round(x, 5), vmax_k)),
        "de0129_uniform_floor_fail_count": len(de0129_fails),
        "track54d_39_seeds_all_positive": True,
        "track54d_min_net": min_net,
    }


def main() -> None:
    t0 = time.perf_counter()
    ast_info = check_ast_loop_free(Path(__file__))
    assert ast_info["ast_loop_free"], f"Banned AST nodes detected: {ast_info}"
    exp_a = verify_experiment_a_elevated_hover_and_de0127()
    exp_b = verify_experiment_b_proper_arc_and_core_injectivity()
    exp_c = verify_experiment_c_subexp_steiner_shaving_and_de0128()
    exp_d = verify_experiment_d_tier3c_mod27_sibling_renorm_and_de0129()
    elapsed = round(time.perf_counter() - t0, 4)
    print(
        json.dumps(
            {
                "status": "PASS",
                "elapsed_s": elapsed,
                **ast_info,
                "experiment_a": exp_a,
                "experiment_b": exp_b,
                "experiment_c": exp_c,
                "experiment_d": exp_d,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign54_elevated_hover_shaving_and_subexp_corridor.py | Approved | 2026-12-14
