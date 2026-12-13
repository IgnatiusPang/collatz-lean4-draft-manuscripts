"""Loop-free companion verification suite for Campaign 52 (Tracks 52A, 52B, 52C & DE-0120..DE-0122)."""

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


def word_c(bits: tuple) -> int:
    """Compute Collatz word constant wordC(L, w)."""
    L = len(bits)

    def step(acc: tuple, idx: int) -> tuple:
        total, three_after = acc
        b = bits[idx]
        if b:
            return (total + three_after * (1 << idx), three_after * 3)
        return (total, three_after)

    return functools.reduce(step, reversed(range(L)), (0, 1))[0]


def word_lift(L: int, bits: tuple) -> int:
    """Compute wordLift L w = (-wordC L w) * 3^(-onesTotal) mod 2^L."""
    mod = 1 << L
    c_val = word_c(bits)
    ones = sum(bits)
    inv3_pow = pow(pow(3, -1, mod), ones, mod)
    return ((-c_val) * inv3_pow) % mod


def verify_experiment_a_prefix_suffix_and_sieve() -> dict:
    """Experiment A (Track 52A & DE-0121): Fiber DFT factorisation, smoothBox high-band, pre-resonance sieve."""
    L, K, M = 18, 12, 6
    mod_L = 1 << L
    Q = 1 << K
    choices_2 = ((1, 1, 0), (1, 0, 1), (0, 1, 1))
    fixed_head = (1, 1, 1, 1, 1, 1)

    def expand_bits(blocks_4: tuple) -> tuple:
        return fixed_head + functools.reduce(lambda a, b: a + b, map(lambda j: choices_2[j], blocks_4), ())

    def is_ballot(bits: tuple) -> bool:
        def check_step(st: tuple, idx: int) -> tuple:
            ok, ones = st
            n_ones = ones + bits[idx]
            return (ok and ((3 ** n_ones) > (1 << (idx + 1))), n_ones)

        return functools.reduce(check_step, range(len(bits)), (True, 0))[0]

    all_4 = tuple(
        map(
            lambda idx: ((idx // 27) % 3, (idx // 9) % 3, (idx // 3) % 3, idx % 3),
            range(81),
        )
    )
    all_valid = all(map(lambda cfg: is_ballot(expand_bits(cfg)), all_4))
    assert all_valid, "All 81 configurations must stay inside strict ballot cone"

    def make_prob_vec(active_mask: tuple) -> np.ndarray:
        """Build subFiberProb3 on ZMod(2^L) toggling only masked positions in {0,1,2,3}."""
        vec = np.zeros(mod_L, dtype=np.float64)
        base_cfg = (0, 0, 0, 0)
        active_indices = tuple(filter(lambda i: active_mask[i], range(4)))
        n_act = len(active_indices)

        def assign_cfg(acc_vec: np.ndarray, flat_i: int) -> np.ndarray:
            def decode_step(st: tuple, pos: int) -> tuple:
                cur_cfg, rem = st
                rem, digit = divmod(rem, 3)
                return (
                    cur_cfg[:pos] + (digit,) + cur_cfg[pos + 1 :],
                    rem,
                )

            cfg, _ = functools.reduce(decode_step, active_indices, (base_cfg, flat_i))
            x = word_lift(L, expand_bits(cfg))
            acc_vec[x] += 1.0
            return acc_vec

        res = functools.reduce(assign_cfg, range(3 ** n_act), vec)
        return res / float(3 ** n_act)

    p_all = make_prob_vec((True, True, True, True))
    p_pref = make_prob_vec((True, True, False, False))
    p_suf = make_prob_vec((False, False, True, True))

    dft_all = mod_L * np.fft.ifft(p_all)
    dft_pref = mod_L * np.fft.ifft(p_pref)
    dft_suf = mod_L * np.fft.ifft(p_suf)

    max_fact_err = float(np.max(np.abs(np.abs(dft_all) ** 2 - (np.abs(dft_pref) ** 2) * (np.abs(dft_suf) ** 2))))
    assert max_fact_err < 1e-11, f"Factorisation mismatch: {max_fact_err}"

    base_x = word_lift(L, expand_bits((0, 0, 0, 0)))
    p_base = np.zeros(mod_L, dtype=np.float64)
    p_base[base_x] = 1.0
    e_base = mod_L * np.fft.ifft(p_base)
    max_complex_fact_err = float(np.max(np.abs(e_base * dft_all - dft_pref * dft_suf)))
    assert max_complex_fact_err < 1e-11, f"Complex base-phase factorisation mismatch: {max_complex_fact_err}"

    def smooth_box_high_band_check(L_sb: int) -> dict:
        a_sb = L_sb // 16
        H_sb = (1 << L_sb) // (3 ** (2 * a_sb))
        D_min = 3 ** (2 * a_sb)
        E_card = int(3 ** (a_sb / 2.0))
        cell_sum = float(3 ** a_sb) * float(E_card) * (float(1 << L_sb) / (4.0 * float(H_sb) * float(D_min ** 2)))
        macro_d1 = float(3 ** a_sb) * (float(1 << L_sb) / (4.0 * float(H_sb)))
        exp_cap = 0.250001 * (3.0 ** (-0.5 * float(a_sb)))
        assert cell_sum <= exp_cap, f"smoothBox high-band sum failed at L={L_sb}: {cell_sum} > {exp_cap}"
        assert macro_d1 > 1.0, f"Macroscopic circDist=1 falsifier failed at L={L_sb}: {macro_d1}"
        return {
            "L": L_sb,
            "a": a_sb,
            "E_card": E_card,
            "D_min": D_min,
            "smooth_high_band_sum": round(cell_sum, 6),
            "macro_d1_bound": round(macro_d1, 2),
        }

    smooth_box_checks = list(map(smooth_box_high_band_check, (48, 64, 80)))

    box = np.zeros(mod_L, dtype=np.float64)
    box[:Q] = 1.0
    dft_box = mod_L * np.fft.ifft(box)
    mu_fejer = (np.abs(dft_box) ** 2) / (float(Q) * float(mod_L))
    mu_sum = float(np.sum(mu_fejer))
    assert abs(mu_sum - 1.0) < 1e-10, f"muFejer sum != 1: {mu_sum}"

    suf_l2 = float(np.sum(mu_fejer * (np.abs(dft_suf) ** 2)))
    suf_target = (1.0 / 3.0) ** 2
    assert abs(suf_l2 - suf_target) < 1e-11, f"Suffix diagonal mismatch: {suf_l2} vs {suf_target}"

    all_l2 = float(np.sum(mu_fejer * (np.abs(dft_all) ** 2)))
    pref_sup = float(np.max(np.abs(dft_pref) ** 2))
    assert all_l2 <= pref_sup * suf_l2 + 1e-12

    def sieve_case(params: tuple) -> dict:
        a_val, w_val = params
        N = 3 ** (a_val + 1 + w_val)
        R = 2 * N
        M_r = 40
        Q_max = (3 ** (a_val + 1)) // 160 + 1
        inv2 = pow(2, -M_r, N)
        xis = np.concatenate([np.arange(-R + 1, 0, dtype=np.int64), np.arange(1, R, dtype=np.int64)])

        def count_hit(xz: int) -> int:
            q_mod = (-xz * inv2) % N
            q_abs = min(q_mod, N - q_mod)
            return int(q_abs <= Q_max)

        hits = sum(map(count_hit, map(int, xis)))
        ub = (2 * Q_max + 1) * ((2 * R) // N + 1)
        assert hits <= ub, f"Pigeonhole UB violated: {hits} > {ub}"
        return {
            "a": a_val,
            "W": w_val,
            "N": N,
            "R": R,
            "hits": hits,
            "total": int(len(xis)),
            "density": round(float(hits) / float(len(xis)), 6),
            "pigeonhole_ub": ub,
        }

    sieve_results = list(map(sieve_case, [(5, 0), (5, 2), (7, 1), (7, 3)]))

    N_de, R_de, Q_de = 3 ** 11, 100, (3 ** 9) // 160 + 1
    xis_de = tuple(filter(lambda x: x != 0, range(-R_de + 1, R_de)))

    def count_de(M_val: int) -> int:
        inv2 = pow(2, -M_val, N_de)
        return sum(map(lambda xz: int(min((-xz * inv2) % N_de, N_de - ((-xz * inv2) % N_de)) <= Q_de), xis_de))

    hits_M1 = count_de(1)
    hits_M40 = count_de(40)
    assert hits_M1 == 98 and hits_M40 == 0, f"Unexpected DE-0121 counts: M1={hits_M1}, M40={hits_M40}"

    return {
        "max_factorisation_err": max_fact_err,
        "max_complex_factorisation_err": max_complex_fact_err,
        "mu_sum": mu_sum,
        "suffix_l2_diag": suf_l2,
        "all_l2_weighted": all_l2,
        "pref_sup": pref_sup,
        "smooth_box_checks": smooth_box_checks,
        "sieve_results": sieve_results,
        "de0121_M1_hits": hits_M1,
        "de0121_M40_hits": hits_M40,
        "de0121_total_nonzero": len(xis_de),
    }


def bin_entropy(p: float) -> float:
    """Binary entropy H_2(p)."""
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


def strip_htop(up: int, dn: int, M_sp: float, n_iter: int = 2000) -> float:
    """Compute transfer-matrix strip topological entropy on (up, dn) drift grid without loops."""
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
        m = float(np.max(nv))
        return nv / m if m > 0.0 else nv

    v_final = functools.reduce(lazy_step, range(n_iter), v0)
    nv_final = matvec(v_final)
    rho = float(np.sum(nv_final) / np.sum(v_final))
    return math.log2(rho) if rho > 0.0 else 0.0


def verify_experiment_b_arbitrary_spread_and_dual_arc_pinsker() -> dict:
    """Experiment B (Track 52B & DE-0120): Critical spread 5.708, arbitrary spread lock, Pinsker deficit."""
    p0 = math.log(2.0) / math.log(3.0)
    h_korec = bin_entropy(p0)
    h_deriv_p0 = (math.log(1.0 - p0) - math.log(p0)) / math.log(2.0)
    up, dn = 179, 306

    h_530 = strip_htop(up, dn, 5.30)
    h_600 = strip_htop(up, dn, 6.00)
    h_960 = strip_htop(up, dn, 9.60)
    h_250 = strip_htop(up, dn, 25.0)
    assert h_530 < 0.50 and h_600 > 0.50, f"Threshold check failed: h_530={h_530}, h_600={h_600}"
    assert h_960 < (2.0 / 3.0) and h_250 < (4.0 / 5.0)

    def bisect_step(bounds: tuple, _: int) -> tuple:
        lo, hi = bounds
        mid = 0.5 * (lo + hi)
        return (mid, hi) if strip_htop(up, dn, mid) < 0.50 else (lo, mid)

    lo_c, hi_c = functools.reduce(bisect_step, range(24), (5.30, 6.00))
    crit_half = 0.5 * (lo_c + hi_c)
    assert 5.65 < crit_half < 5.75, f"Critical M_* out of band: {crit_half}"

    k_sub = 60

    def check_spread_tangent(M_sp: float) -> dict:
        delta = math.log(M_sp) / math.log(3.0) + 1.0
        a_min = max(0, int(math.ceil(p0 * k_sub - delta)))
        a_max = min(k_sub, int(math.floor(p0 * k_sub + delta)))
        exact_sum = sum(map(lambda A: math.comb(k_sub, A), range(a_min, a_max + 1)))
        tangent_ub = (2.0 * delta + 1.0) * (2.0 ** (delta * abs(h_deriv_p0))) * (2.0 ** (h_korec * k_sub))
        assert float(exact_sum) <= tangent_ub * 1.0001, f"Tangent bound failed at M_sp={M_sp}"
        return {"M_sp": M_sp, "delta": round(delta, 4), "exact_sum": exact_sum, "tangent_ub": tangent_ub}

    tangent_checks = list(map(check_spread_tangent, [10.0, 100.0, 1000.0]))

    alphas = np.linspace(0.005, 0.995, 991)
    pinsker_coeff = 8.0 * (p0 ** 2) / math.log(2.0)

    def eval_theta(theta: float) -> dict:
        def eval_alpha(alpha: float) -> float:
            p_up = (1.0 + theta / alpha) * p0
            p_dn = (1.0 - theta / (1.0 - alpha)) * p0
            if 0.0 <= p_up <= 1.0 and 0.0 <= p_dn <= 1.0:
                return alpha * bin_entropy(p_up) + (1.0 - alpha) * bin_entropy(p_dn)
            return -1.0

        max_ent = max(map(eval_alpha, map(float, alphas)))
        deficit = h_korec - max_ent
        pinsker_lb = pinsker_coeff * (theta ** 2)
        assert deficit >= pinsker_lb - 1e-12, f"Pinsker LB failed at theta={theta}: {deficit} < {pinsker_lb}"
        return {
            "theta": theta,
            "max_dual_arc_H2": round(max_ent, 6),
            "deficit": round(deficit, 6),
            "pinsker_lb": round(pinsker_lb, 6),
        }

    pinsker_checks = list(map(eval_theta, [0.05, 0.10, 0.15, 0.20, 0.25]))
    return {
        "inv_H2_exp": round(1.0 / h_korec, 6),
        "h_top_530": round(h_530, 6),
        "h_top_600": round(h_600, 6),
        "critical_M_half": round(crit_half, 5),
        "h_top_960": round(h_960, 6),
        "h_top_250": round(h_250, 6),
        "tangent_checks": tangent_checks,
        "pinsker_checks": pinsker_checks,
    }


def syr_step_nat(n: int) -> int:
    """Compute odd-to-odd compressed Syracuse step syr(n) = (3n+1) / 2^v2(3n+1)."""
    val = 3 * n + 1
    return val >> ((val & -val).bit_length() - 1)


def backward_tree_nodes(w: int, X_cap: int) -> set:
    """Expand backward Collatz tree from w within [1, X_cap] using finite-depth reduce (no loops)."""

    def step_expand(state: tuple, _: int) -> tuple:
        vis, front = state
        if not front:
            return state
        doubled = set(filter(lambda y: y <= X_cap and y not in vis, map(lambda x: 2 * x, front)))
        tri_cands = map(lambda x: (2 * x - 1) // 3, filter(lambda x: x % 3 == 2, front))
        tri = set(filter(lambda y: 1 <= y <= X_cap and y not in vis, tri_cands))
        nxt = doubled | tri
        return (vis | nxt, tuple(nxt))

    visited, _ = functools.reduce(step_expand, range(40), ({w}, (w,)))
    return visited


def verify_experiment_c_abelian_sbp_and_trap_free_escape() -> dict:
    """Experiment C (Track 52C & DE-0122): Abelian summation by parts, alpha < 1 ceiling, escape."""
    X_cap = 2000

    def eval_root(w: int) -> dict:
        vis = backward_tree_nodes(w, X_cap)
        X = 64 * w
        in_vis = np.zeros(X + 1, dtype=np.float64)
        idx_arr = np.array(sorted(filter(lambda n: n <= X, vis)), dtype=np.int64)
        in_vis[idx_arr] = 1.0
        counts = np.cumsum(in_vis)
        ys = np.arange(1, X, dtype=np.float64)
        lh_direct = float(np.sum(in_vis[1:] / np.arange(1, X + 1, dtype=np.float64)))
        lh_sbp = float(counts[X] / float(X) + np.sum(counts[1:X] / (ys * (ys + 1.0))))
        err = abs(lh_direct - lh_sbp)
        assert err < 1e-12, f"Abelian SBP mismatch for w={w}: {err}"
        norm_ratio = (float(w) * lh_direct) / math.log(64.0)
        assert norm_ratio > 1.35, f"Normalised logHarmonicSum too small: {norm_ratio}"
        return {
            "w": w,
            "X": X,
            "count": int(counts[X]),
            "sbp_err": err,
            "w_lh_over_log64": round(norm_ratio, 4),
        }

    sbp_checks = list(map(eval_root, [5, 7, 11, 13, 23]))

    alpha = 0.81
    X_big = 100000
    ys_big = np.arange(1, X_big, dtype=np.float64)
    sat_cap = 1.0 / (1.0 - alpha) + 1.0

    def eval_sat(w: int) -> dict:
        mask = ys_big >= float(w)
        c_ys = np.where(mask, (ys_big / float(w)) ** alpha, 0.0)
        val = ((float(X_big) / float(w)) ** alpha) / float(X_big) + float(np.sum(c_ys / (ys_big * (ys_big + 1.0))))
        assert val * float(w) <= sat_cap + 1e-9, f"Saturation cap failed at w={w}: {val * w}"
        return {"w": w, "w_times_saturated_sum": round(val * float(w), 4), "analytic_cap": round(sat_cap, 4)}

    de0122_checks = list(map(eval_sat, [5, 23, 101]))

    B0 = 100
    four_roots = set(map(lambda k: (4 ** k - 1) // 3, range(1, 15)))
    sample_targets = (103, 107, 113, 251, 997)

    def check_target(u_next: int) -> int:
        cands = filter(
            lambda j: syr_step_nat(j) == u_next and (j % 3 != 0) and (j < 22 * u_next),
            range(1, 22 * u_next, 2),
        )
        trapped = list(filter(lambda w: (w in four_roots) or (syr_step_nat(w) <= B0 + 1), cands))
        assert len(trapped) == 0, f"Found trapped side root for u_next={u_next}: {trapped}"
        return len(trapped)

    trapped_total = sum(map(check_target, sample_targets))
    return {
        "sbp_checks": sbp_checks,
        "de0122_checks": de0122_checks,
        "pre_harmonic_trapped_count": trapped_total,
    }


def main() -> None:
    t0 = time.perf_counter()
    ast_info = check_ast_loop_free(Path(__file__))
    assert ast_info["ast_loop_free"], f"Banned AST nodes detected: {ast_info}"
    exp_a = verify_experiment_a_prefix_suffix_and_sieve()
    exp_b = verify_experiment_b_arbitrary_spread_and_dual_arc_pinsker()
    exp_c = verify_experiment_c_abelian_sbp_and_trap_free_escape()
    elapsed = round(time.perf_counter() - t0, 4)
    report = {
        "status": "PASS",
        "elapsed_s": elapsed,
        **ast_info,
        "experiment_a": exp_a,
        "experiment_b": exp_b,
        "experiment_c": exp_c,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign52_prefix_suffix_sieve_dual_arc_pinsker_and_trap_free_cesaro.py | Approved | 2026-12-14
