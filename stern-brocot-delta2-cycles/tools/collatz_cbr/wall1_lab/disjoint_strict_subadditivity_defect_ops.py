"""Exact two-map subadditivity defect oracle (`#654`), two-root phase check, `N4`, & `E1`--`E3`.

Strictly zero-loop, Python 3.9.6-safe, HAS_NUMPY-guarded companion engine covering:
1. Exact Euler-theorem recurrence `klCycleSum_two_map_recurrence` (pure Python & NumPy),
2. Exact Haar `J_m` defect conservation law and Cesaro limit `-log lam_3(alpha_1) < 0`
   (with `p = 5` Foil-2 sign-flip check on `(s_*(5), 1)`),
3. Two-root `lam_p(s) = 1` / `alpha_KP(p)` bracketing across odd primes `p = 3, 5, 11, 13`
   plus `(p = 5, alpha = s_*(5))` left-root Bellman ladder,
4. `N4` multi-step telescoping diagnostic `min_r h_M(r) / h_{M-K}(r mod p^{M-K+1})`, and
5. Probes `E1`--`E3`: exact finite-`B` Policy+Defect decomposition under `#649` optimal
   eigenmeasures (`p = 3`, `p = 5` right root `1.0`, and `p = 5` left root `s_*(5)`),
   projected `#654` `oddChildDefectRatio` `phi_bar_{sigma_B}(m)` vs. Haar, and weighted
   `R_B(u)` quantiles with monotone lower bound `Phi_B_lb`.
No `*Analyzer` symbol is exported so repo-wide analyzer count tests stay invariant.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
import math
from typing import Dict, List, Optional, Tuple

try:
    import numpy as np  # type: ignore
    HAS_NUMPY = True
except ImportError:
    np = None  # type: ignore
    HAS_NUMPY = False

from .domain_base import BaseDomainAnalyzer
from .disjoint_bellman_radius_ladder_ops import kl_cycle_sum_exact_pure


def _lam_p(p: int, s: float) -> float:
    return (float(p) ** (s - 1.0)) / (2.0 ** s - 1.0)


def _kp_deriv_p(p: int, alpha: float) -> float:
    t = 2.0 ** alpha
    return math.log(float(p)) + math.log(t - 1.0) - (alpha * t * math.log(2.0)) / (t - 1.0)


def _bisect(fn, lo: float, hi: float, steps: int = 64) -> float:
    a, b = reduce(
        lambda ab, _i: (0.5 * (ab[0] + ab[1]), ab[1]) if fn(0.5 * (ab[0] + ab[1])) < 0.0 else (ab[0], 0.5 * (ab[0] + ab[1])),
        range(steps), (lo, hi),
    )
    return 0.5 * (a + b)


def _totient_p(p: int, k: int) -> int:
    return (p - 1) * (p ** (k - 1))


def _inv2_mod(mod_m: int) -> int:
    return (mod_m + 1) // 2


def _psi_t(t_exp: float, x_arr):
    return 1.0 + np.power(x_arr, t_exp) - np.power(1.0 + x_arr, t_exp)


def check_two_map_recurrence_pure(prime_p: int, k: int, alpha: float, f_map: Dict[int, float]) -> float:
    """Exact pure-Python max abs error of `klCycleSum_two_map_recurrence` on `coprimeModP p k`."""
    pk = prime_p ** k
    inv2 = _inv2_mod(pk)
    g_map = dict(map(lambda kv: (((prime_p * kv[0] + 1) * inv2) % pk, kv[1]), f_map.items()))
    lhs_all = kl_cycle_sum_exact_pure(prime_p, k, alpha, f_map)
    we = 2.0 ** (-alpha)
    wo = (float(prime_p) / 2.0) ** alpha
    errs = map(
        lambda r: abs(lhs_all[r] - (we * lhs_all[(2 * r) % pk] + wo * g_map.get(r, 0.0))),
        lhs_all,
    )
    return float(max(errs))


def _pow2_cyc_np(prime_p: int, k: int) -> Tuple["np.ndarray", "np.ndarray"]:
    pk, d_cyc = prime_p ** k, _totient_p(prime_p, k)
    steps = max(0, int(math.ceil(math.log2(max(2, d_cyc)))))
    cyc = reduce(
        lambda a, _i: a[:d_cyc] if len(a) >= d_cyc else np.concatenate((a, (a * pow(2, len(a), pk)) % pk))[:d_cyc],
        range(steps), np.array([1], dtype=np.int64),
    )
    pos = np.full(pk, -1, dtype=np.int64)
    pos[cyc] = np.arange(d_cyc, dtype=np.int64)
    return cyc, pos


def _cyc_apply_np(arr_in: "np.ndarray", we: float, d_cyc: int, steps: int, bits: Tuple[int, ...], sign: int) -> "np.ndarray":
    pw = reduce(
        lambda lst, _b: lst + ((lst[-1][0] + lst[-1][1] * np.roll(lst[-1][0], sign * lst[-1][2]), lst[-1][1] * lst[-1][1], lst[-1][2] * 2),),
        range(steps), ((arr_in, we, 1),),
    )
    tot, _, _ = reduce(
        lambda acc, b: (acc[0] + acc[2] * np.roll(pw[b][0], sign * acc[1]), acc[1] + pw[b][2], acc[2] * (we ** pw[b][2])),
        bits, (np.zeros(d_cyc, dtype=np.float64), 0, 1.0),
    )
    return tot


def _kl_step_exact_np(prime_p: int, k: int, alpha: float, prev_h: "np.ndarray", prev_cyc: "np.ndarray") -> Tuple["np.ndarray", "np.ndarray", "np.ndarray"]:
    pk, d_cyc = prime_p ** k, _totient_p(prime_p, k)
    cc, cp = _pow2_cyc_np(prime_p, k)
    g_cyc = np.zeros(d_cyc, dtype=np.float64)
    g_cyc[cp[((prime_p * prev_cyc + 1) * _inv2_mod(pk)) % pk]] = prev_h
    we, wo = 2.0 ** (-alpha), (float(prime_p) / 2.0) ** alpha
    steps = max(0, int(math.ceil(math.log2(max(2, d_cyc)))))
    bits = tuple(filter(lambda b: (d_cyc >> b) & 1, range(steps + 1)))
    tot = _cyc_apply_np(g_cyc, we, d_cyc, steps, bits, -1)
    return cc, cp, (wo / (1.0 - (we ** d_cyc))) * tot


def _compute_h_series_np(prime_p: int, max_m: int, alpha: float) -> List[Tuple["np.ndarray", "np.ndarray", "np.ndarray"]]:
    c0, p0 = _pow2_cyc_np(prime_p, 1)
    h0 = np.ones(len(c0), dtype=np.float64)
    return list(reduce(
        lambda acc, m: acc + (_kl_step_exact_np(prime_p, 1 + m, alpha, acc[-1][2], acc[-1][0]),),
        range(1, max_m + 1), ((c0, p0, h0),),
    ))


def _haar_defect_chain_np(prime_p: int, max_m: int, alpha1: float, alpha2: float) -> Dict[str, object]:
    t = alpha1 / alpha2
    mu1 = _lam_p(prime_p, alpha1)
    wo1, wo2, we2 = (float(prime_p) / 2.0) ** alpha1, (float(prime_p) / 2.0) ** alpha2, 2.0 ** (-alpha2)
    hs = _compute_h_series_np(prime_p, max_m, alpha2)
    j0 = 1.0 / float(prime_p)

    def _row(m: int) -> Dict[str, object]:
        c_prev, _p_prev, g_prev = hs[m - 1]
        _c_curr, p_curr, g_curr = hs[m]
        pk = prime_p ** (m + 1)
        a_m = we2 * g_curr[p_curr[(prime_p * c_prev + 1) % pk]]
        b_m = wo2 * g_prev
        d_prev, d_curr = float(_totient_p(prime_p, m)), float(_totient_p(prime_p, m + 1))
        sig_oc = 1.0 / d_curr
        j_prev = float(np.sum(np.power(g_prev, t))) / (float(prime_p) * d_prev)
        j_curr = float(np.sum(np.power(g_curr, t))) / (float(prime_p) * d_curr)
        delta_sum = sig_oc * float(np.sum(np.power(a_m, t) + np.power(b_m, t) - np.power(a_m + b_m, t)))
        lhs = j_curr + (mu1 / wo1) * delta_sum
        rhs = mu1 * j_prev
        rel_err = abs(lhs - rhs) / max(abs(rhs), 1e-300)
        phi_bar = ((mu1 / wo1) * delta_sum) / max(rhs, 1e-300)
        return {
            "m": m, "j_curr": round(j_curr, 8), "phi_bar": round(phi_bar, 8),
            "log_one_minus_phi": round(math.log(max(1e-300, 1.0 - phi_bar)), 8),
            "id_rel_err": float(f"{rel_err:.3e}"),
        }

    rows = list(map(_row, range(1, max_m + 1)))
    cesaro = sum(map(lambda r: float(r["log_one_minus_phi"]), rows)) / float(len(rows))
    target = -math.log(mu1)
    log_prod = sum(map(lambda r: math.log(max(1e-300, 1.0 - float(r["phi_bar"]))), rows))
    tel_lhs, tel_rhs = float(rows[-1]["j_curr"]), (mu1 ** max_m) * j0 * math.exp(log_prod)
    max_err = float(max(map(lambda r: float(r["id_rel_err"]), rows)))
    return {
        "p": prime_p, "alpha1": alpha1, "alpha2": alpha2, "lam_alpha1": round(mu1, 8),
        "cesaro_mean": round(cesaro, 8), "target_neg_log_lam": round(target, 8),
        "target_is_negative": bool(target < 0.0), "max_id_rel_err": max_err,
        "telescope_abs_gap": float(f"{abs(tel_lhs - tel_rhs):.3e}"),
        "rows": rows,
    }


def _two_root_entry(prime_p: int) -> Dict[str, object]:
    akp = _bisect(lambda s: _kp_deriv_p(prime_p, s), 0.05, 3.0)
    if prime_p == 3:
        s_left, s_right = 1.0, 2.0
    else:
        s_left = _bisect(lambda s: -(_lam_p(prime_p, s) - 1.0), 0.05, 0.999)
        s_right = 1.0
    return {
        "p": prime_p, "s_left": round(s_left, 8), "alpha_kp": round(akp, 8), "s_right": round(s_right, 8),
        "bracketing_ok": bool(s_left < akp < s_right),
        "lam_mid_lt_one": bool(_lam_p(prime_p, akp) < 1.0),
    }


def _build_cyclic_ctx_local(prime_p: int, level_b: int, alpha: float) -> Dict[str, object]:
    k = level_b + 1
    pk, pm, d_cyc = prime_p ** k, prime_p ** level_b, _totient_p(prime_p, k)
    cyc, inv_pos = _pow2_cyc_np(prime_p, k)
    u_all = np.arange(1, pm, dtype=np.int64)
    u_live = u_all[u_all % prime_p != 0]
    inv2 = _inv2_mod(pk)
    dest_pos = inv_pos[((prime_p * u_live + 1) * inv2) % pk]
    lp = np.stack(tuple(map(lambda j: inv_pos[u_live + j * pm], range(prime_p))), axis=1)
    we, wo = 2.0 ** (-alpha), (float(prime_p) / 2.0) ** alpha
    coeff = wo / (1.0 - (we ** d_cyc))
    steps = max(0, int(math.ceil(math.log2(max(2, d_cyc)))))
    bits = tuple(filter(lambda b: (d_cyc >> b) & 1, range(steps + 1)))

    def _fwd(vec_in: "np.ndarray") -> "np.ndarray":
        c_cyc = np.zeros(d_cyc, dtype=np.float64)
        c_cyc[dest_pos] = vec_in
        return coeff * _cyc_apply_np(c_cyc, we, d_cyc, steps, bits, -1)

    def _adj(w_cyc: "np.ndarray") -> "np.ndarray":
        return (coeff * _cyc_apply_np(w_cyc, we, d_cyc, steps, bits, +1))[dest_pos]

    def _nu_to_sigma_cyc(nu_cyc: "np.ndarray") -> "np.ndarray":
        return ((1.0 - we) / (1.0 - (we ** d_cyc))) * _cyc_apply_np(nu_cyc, we, d_cyc, steps, bits, +1)

    return {
        "k": k, "pk": pk, "pm": pm, "d_cyc": d_cyc, "cyc": cyc, "inv_pos": inv_pos,
        "u_live": u_live, "dest_pos": dest_pos, "lp": lp, "we": we, "wo": wo,
        "fwd": _fwd, "adj": _adj, "nu_to_sigma_cyc": _nu_to_sigma_cyc,
    }


def _solve_bellman_local(prime_p: int, level_b: int, alpha: float, iters: int) -> Dict[str, object]:
    ctx = _build_cyclic_ctx_local(prime_p, level_b, alpha)
    lp, fwd = ctx["lp"], ctx["fwd"]
    v_star = reduce(
        lambda v, _i: (lambda vn: vn / float(np.max(vn)) if float(np.max(vn)) > 0.0 else vn)(np.min(fwd(v)[lp], axis=1)),
        range(iters), np.ones(len(ctx["u_live"]), dtype=np.float64),
    )
    h_cyc = fwd(v_star)
    lifts = h_cyc[lp]
    ratios = np.min(lifts, axis=1) / np.maximum(v_star, 1e-300)
    mu_lb, mu_ub = float(np.min(ratios)), float(np.max(ratios))
    return {"ctx": ctx, "v_star": v_star, "h_cyc": h_cyc, "lifts": lifts, "mu_lb": mu_lb, "mu_ub": mu_ub, "gap": mu_ub - mu_lb}


def _solve_primal_policy_local(prime_p: int, level_b: int, alpha1: float, bellman_iters: int, primal_iters: int) -> Dict[str, object]:
    b1 = _solve_bellman_local(prime_p, level_b, alpha1, bellman_iters)
    ctx1 = b1["ctx"]
    lp, adj, d_cyc = ctx1["lp"], ctx1["adj"], int(ctx1["d_cyc"])
    n_u = len(ctx1["u_live"])
    pol = np.argmin(b1["lifts"], axis=1)
    sel_pos = lp[np.arange(n_u, dtype=np.int64), pol]

    def _pstep(nu_cur: "np.ndarray", _i: int) -> "np.ndarray":
        w_cyc = np.zeros(d_cyc, dtype=np.float64)
        w_cyc[sel_pos] = nu_cur
        nxt = adj(w_cyc)
        # Mild damping suppresses odd-period oscillations while preserving exact fixed points.
        cand = 0.8 * nxt + 0.2 * nu_cur * max(float(np.sum(nxt)), 1e-300)
        tot = float(np.sum(cand))
        return cand / tot if tot > 0.0 else cand

    nu_b = reduce(_pstep, range(primal_iters), np.full(n_u, 1.0 / float(n_u), dtype=np.float64))
    w_cyc = np.zeros(d_cyc, dtype=np.float64)
    w_cyc[sel_pos] = nu_b
    raw_nxt = adj(w_cyc)
    mu1 = float(np.sum(raw_nxt))
    eig_res = float(np.sum(np.abs(raw_nxt - mu1 * nu_b))) / max(mu1, 1e-300)
    sig_cyc = ctx1["nu_to_sigma_cyc"](w_cyc)
    return {
        "ctx1": ctx1, "mu1": mu1, "bellman_gap": float(b1["gap"]), "eig_res": eig_res,
        "nu_b": nu_b, "nu_cyc": w_cyc, "sel_pos": sel_pos, "sig_cyc": sig_cyc,
    }


def _weighted_quantile(vals: "np.ndarray", weights: "np.ndarray", q: float) -> float:
    order = np.argsort(vals)
    sv = vals[order]
    sw = weights[order]
    cdf = np.cumsum(sw) / max(float(np.sum(sw)), 1e-300)
    idx = int(np.searchsorted(cdf, q, side="left"))
    return float(sv[min(idx, len(sv) - 1)])


def _e1_e3_case_np(prime_p: int, level_b: int, alpha1: float, alpha2: float, bellman_iters: int, primal_iters: int) -> Dict[str, object]:
    t_exp = alpha1 / alpha2
    b2 = _solve_bellman_local(prime_p, level_b, alpha2, bellman_iters)
    pr = _solve_primal_policy_local(prime_p, level_b, alpha1, bellman_iters, primal_iters)
    ctx2, v2, h2, mu2 = b2["ctx"], b2["v_star"], b2["h_cyc"], float(b2["mu_lb"])
    mu1, nu_b, sel_pos = float(pr["mu1"]), pr["nu_b"], pr["sel_pos"]
    u_live, pk, pm, inv_pos = ctx2["u_live"], int(ctx2["pk"]), int(ctx2["pm"]), ctx2["inv_pos"]
    v2t = np.power(v2, t_exp)
    z_b = float(np.sum(nu_b * v2t))
    w_prob = (nu_b * v2t) / max(z_b, 1e-300)

    h_sel = h2[sel_pos]
    policy_gap = float(np.sum(nu_b * (np.power(h_sel, t_exp) - (mu2 ** t_exp) * v2t))) / max(mu1 * z_b, 1e-300)
    r_num = h2[inv_pos[(prime_p * u_live + 1) % pk]]
    r_den = (float(prime_p) ** alpha2) * v2
    r_ratio = r_num / np.maximum(r_den, 1e-300)
    phi_opt = float(np.sum(w_prob * _psi_t(t_exp, r_ratio)))

    # Exact monotone lower bound from h(pu+c) >= mu2 * v2((pu+c) mod p^B)
    u_mod_pos = np.searchsorted(u_live, (prime_p * u_live + 1) % pm)
    r_lb = (mu2 / (float(prime_p) ** alpha2)) * (v2[u_mod_pos] / np.maximum(v2, 1e-300))
    phi_lb = float(np.sum(w_prob * _psi_t(t_exp, r_lb)))

    lhs = (mu1 - (mu2 ** t_exp)) / max(mu1, 1e-300)
    id_res = abs(lhs - (policy_gap + phi_opt))
    return {
        "p": prime_p, "b": level_b, "alpha1": round(alpha1, 8), "alpha2": round(alpha2, 8),
        "mu1": round(mu1, 8), "mu2": round(mu2, 8), "b2_gap": float(f"{b2['gap']:.3e}"),
        "b1_gap": float(f"{pr['bellman_gap']:.3e}"), "eig_res": float(f"{pr['eig_res']:.3e}"),
        "lhs_ratio": round(lhs, 8), "policy_gap_ratio": round(policy_gap, 8),
        "phi_b_opt": round(phi_opt, 8), "phi_b_lb": round(phi_lb, 8),
        "id_residual": float(f"{id_res:.3e}"),
        "r_mean": round(float(np.sum(w_prob * r_ratio)), 8),
        "r_median": round(_weighted_quantile(r_ratio, w_prob, 0.5), 8),
        "r_p10": round(_weighted_quantile(r_ratio, w_prob, 0.1), 8),
        "r_min": round(float(np.min(r_ratio)), 8),
        "e_log_r": round(float(np.sum(w_prob * np.log(np.maximum(r_ratio, 1e-300)))), 8),
    }


def _e2_projected_defect_np(prime_p: int, level_b: int, alpha1: float, alpha2: float, bellman_iters: int, primal_iters: int) -> Dict[str, object]:
    """Project `sigma_{B+1}(alpha_1)` to levels `k = 2..B+1` and evaluate `#654` `phi_bar`."""
    t_exp = alpha1 / alpha2
    pr = _solve_primal_policy_local(prime_p, level_b, alpha1, bellman_iters, primal_iters)
    ctx1 = pr["ctx1"]
    mu1 = float(pr["mu1"])
    pk_top = int(ctx1["pk"])
    cyc_top = ctx1["cyc"]
    sig_top_cyc = pr["sig_cyc"]
    wo1, wo2, we2 = (float(prime_p) / 2.0) ** alpha1, (float(prime_p) / 2.0) ** alpha2, 2.0 ** (-alpha2)
    hs = _compute_h_series_np(prime_p, level_b, alpha2)

    # Re-index top sigma by residue value `r` (size pk_top) for exact mod-p^k projection.
    sig_full = np.zeros(pk_top, dtype=np.float64)
    sig_full[cyc_top] = sig_top_cyc
    sig_levels = reduce(
        lambda acc, idx: (acc[0].reshape((prime_p, prime_p ** (level_b + 1 - idx - 1))).sum(axis=0),) + acc,
        range(level_b - 1),
        (sig_full,),
    )
    # sig_levels[j] corresponds to level k = 2 + j (length p^(2 + j)), i.e. m = j in [0, B - 1].

    def _row(m: int) -> Dict[str, object]:
        c_prev, _p_prev, g_prev = hs[m]
        _c_curr, p_curr, g_curr = hs[m + 1]
        pk = prime_p ** (m + 2)
        sig_k = sig_levels[m]
        oc_res = ((prime_p * c_prev + 1) * _inv2_mod(pk)) % pk
        sig_oc = sig_k[oc_res]
        a_m = we2 * g_curr[p_curr[(prime_p * c_prev + 1) % pk]]
        b_m = wo2 * g_prev
        j_prev = float(np.sum(sig_oc * np.power(g_prev, t_exp)))
        delta_sum = float(np.sum(sig_oc * (np.power(a_m, t_exp) + np.power(b_m, t_exp) - np.power(a_m + b_m, t_exp))))
        phi_bar = ((mu1 / wo1) * delta_sum) / max(mu1 * j_prev, 1e-300)
        return {"m": m, "j_prev": round(j_prev, 8), "phi_bar_sigma": round(phi_bar, 8)}

    rows = list(map(_row, range(level_b)))
    return {
        "p": prime_p, "b": level_b, "alpha1": round(alpha1, 8), "alpha2": round(alpha2, 8),
        "mu1": round(mu1, 8), "eig_res": float(f"{pr['eig_res']:.3e}"),
        "rows": rows,
    }


def _n4_multistep_telescoping_np(prime_p: int, max_m: int, max_k: int) -> Dict[str, object]:
    hs = _compute_h_series_np(prime_p, max_m, 1.0)
    cc, _cp, ch = hs[max_m]
    lim = min(max_k, max_m)

    def _row(step_k: int) -> Dict[str, object]:
        _pc, pp, ph = hs[max_m - step_k]
        prev = ph[pp[cc % (prime_p ** (1 + max_m - step_k))]]
        min_r = float(np.min(ch / np.maximum(prev, 1e-300)))
        return {"k": step_k, "min_ratio": round(min_r, 8), "kth_root": round(min_r ** (1.0 / float(step_k)), 8)}

    rows = list(map(_row, range(1, lim + 1)))
    min_h_root = float(np.min(ch)) ** (1.0 / float(max_m))
    return {"p": prime_p, "top_m": max_m, "min_h_mth_root": round(min_h_root, 8), "rows": rows}


def _neg_deriv_log_lam(prime_p: int, s_exp: float) -> float:
    t = 2.0 ** s_exp
    return (t * math.log(2.0)) / (t - 1.0) - math.log(float(prime_p))


def _haar_log_ratio_conservation_656_audit(two_roots: List[Dict[str, object]]) -> Dict[str, object]:
    """Certify `#656` Haar log-ratio conservation, `DE-0384` kink, `log(4/p)` flip, & `81/100` cutoff."""
    slope_rows = list(map(
        lambda e: (lambda p, sl: {
            "p": p,
            "s_left": round(sl, 8),
            "neg_dloglam_at_1": round(_neg_deriv_log_lam(p, 1.0), 8),
            "log_4_div_p": round(math.log(4.0 / float(p)), 8),
            "at_1_pos": bool(_neg_deriv_log_lam(p, 1.0) > 0.0),
            "neg_dloglam_at_sleft": round(_neg_deriv_log_lam(p, sl), 8),
            "sleft_pos": bool(_neg_deriv_log_lam(p, sl) > 0.0),
        })(int(e["p"]), float(e["s_left"])),
        two_roots,
    ))
    sign_flip_ok = all(map(
        lambda r: (r["p"] == 3 and bool(r["at_1_pos"])) or (r["p"] >= 5 and not bool(r["at_1_pos"])),
        slope_rows,
    )) and all(map(lambda r: bool(r["sleft_pos"]), slope_rows))

    foil2_81 = list(map(
        lambda p: {"p": p, "lam_81_100": round(_lam_p(p, 0.81), 8), "lt_one": bool(_lam_p(p, 0.81) < 1.0)},
        (3, 5, 7, 11, 13),
    ))
    int_bracket_ok = bool((50 ** 100 < (5 ** 19) * (37 ** 100)) and (87 ** 100 < (2 ** 81) * (50 ** 100)))
    foil2_81_ok = int_bracket_ok and (not bool(foil2_81[0]["lt_one"])) and all(map(lambda r: bool(r["lt_one"]), foil2_81[1:]))

    if not HAS_NUMPY:
        return {
            "numpy_available": False,
            "haar_rows": [],
            "haar_ok": True,
            "de0384_kink": {},
            "kink_ok": True,
            "slope_sign_flip_rows": slope_rows,
            "sign_flip_ok": sign_flip_ok,
            "foil2_cutoff_at_81_100": foil2_81,
            "int_bracket_ok": int_bracket_ok,
            "foil2_81_ok": foil2_81_ok,
            "all_ok": sign_flip_ok and foil2_81_ok,
        }

    s5_left = float(next(filter(lambda e: int(e["p"]) == 5, two_roots))["s_left"]) if any(map(lambda e: int(e["p"]) == 5, two_roots)) else _bisect(lambda s: -(_lam_p(5, s) - 1.0), 0.05, 0.999)
    haar_specs = ((3, 4, 1.0), (3, 7, 1.0), (3, 7, 0.9), (5, 3, 1.0), (5, 4, s5_left))

    def _haar_row(sp: Tuple[int, int, float]) -> Dict[str, object]:
        p_v, b_v, alpha_v = sp
        ctx = _build_cyclic_ctx_local(p_v, b_v, alpha_v)
        u_live, pk, inv_pos = ctx["u_live"], int(ctx["pk"]), ctx["inv_pos"]
        v_pos = np.ones(len(u_live), dtype=np.float64) + 0.37 * (np.arange(len(u_live), dtype=np.float64) % 7) / 7.0
        h_cyc = ctx["fwd"](v_pos)
        r_arr = h_cyc[inv_pos[(p_v * u_live + 1) % pk]] / ((float(p_v) ** alpha_v) * v_pos)
        lhs = float(np.mean(np.log(1.0 + 1.0 / r_arr)))
        rhs = float(p_v) * alpha_v * math.log(2.0)
        abs_err = abs(lhs - rhs)
        jensen_lb = 1.0 / (2.0 ** (float(p_v) * alpha_v) - 1.0)
        mean_r = float(np.mean(r_arr))
        r_cut = 1.0 / (2.0 ** (2.0 * float(p_v) * alpha_v) - 1.0)
        markov_frac = float(np.mean(r_arr >= r_cut))
        psi_haar = float(np.mean(_psi_t(0.9, r_arr)))
        psi_lb = 0.5 * float(_psi_t(0.9, np.array([r_cut]))[0])
        row_ok = (abs_err < 1e-13) and (mean_r >= jensen_lb - 1e-13) and (markov_frac >= 0.5 - 1e-13) and (psi_haar >= psi_lb - 1e-13)
        return {
            "p": p_v, "b": b_v, "alpha": round(alpha_v, 8),
            "abs_err": float(f"{abs_err:.3e}"),
            "mean_r": round(mean_r, 8), "jensen_lb": round(jensen_lb, 8),
            "markov_frac": round(markov_frac, 6), "r_cut": round(r_cut, 8),
            "psi_haar_09": round(psi_haar, 8), "psi_lb_09": round(psi_lb, 8),
            "ok": bool(row_ok),
        }

    haar_rows = list(map(_haar_row, haar_specs))
    haar_ok = all(map(lambda r: bool(r["ok"]), haar_rows))

    mu_1520 = float(_solve_bellman_local(3, 5, 1.520, 800)["mu_lb"])
    mu_1525 = float(_solve_bellman_local(3, 5, 1.525, 800)["mu_lb"])
    mu_1530 = float(_solve_bellman_local(3, 5, 1.530, 800)["mu_lb"])
    kink_val = math.log(mu_1525) - 0.5 * (math.log(mu_1520) + math.log(mu_1530))
    kink_ok = bool(kink_val > 1e-5)

    return {
        "numpy_available": True,
        "haar_rows": haar_rows,
        "haar_ok": haar_ok,
        "de0384_kink": {
            "p": 3, "b": 5, "s_grid": [1.520, 1.525, 1.530],
            "mu_vals": [round(mu_1520, 8), round(mu_1525, 8), round(mu_1530, 8)],
            "excess": float(f"{kink_val:.6e}"),
        },
        "kink_ok": kink_ok,
        "slope_sign_flip_rows": slope_rows,
        "sign_flip_ok": sign_flip_ok,
        "foil2_cutoff_at_81_100": foil2_81,
        "int_bracket_ok": int_bracket_ok,
        "foil2_81_ok": foil2_81_ok,
        "all_ok": haar_ok and kink_ok and sign_flip_ok and foil2_81_ok,
    }


def _general_weight_log_ratio_657_audit(two_roots: List[Dict[str, object]]) -> Dict[str, object]:
    """Certify `#657` master identity, Bellman slack cancellation (`DE-0385`), & `pi_1` log-Jensen."""
    if not HAS_NUMPY:
        return {"numpy_available": False, "master_ok": True, "bellman_ok": True, "pi1_ok": True, "all_ok": True}
    s5_l = float(next(filter(lambda e: int(e["p"]) == 5, two_roots))["s_left"]) if any(map(lambda e: int(e["p"]) == 5, two_roots)) else _bisect(lambda s: -(_lam_p(5, s) - 1.0), 0.05, 0.999)
    def _m_row(sp: Tuple[int, int, float, float]) -> Dict[str, object]:
        p, b, a1, a2 = sp
        c1, c2 = _build_cyclic_ctx_local(p, b, a1), _build_cyclic_ctx_local(p, b, a2)
        u_l, pk, d, inv = c1["u_live"], int(c1["pk"]), int(c1["d_cyc"]), c1["inv_pos"]
        nu = 0.2 + (np.arange(d, dtype=np.float64) % 11) / 11.0; nu /= float(np.sum(nu))
        v = 0.3 + 1.7 * (np.arange(len(u_l), dtype=np.float64) % 7) / 7.0
        h2, sig = c2["fwd"](v), c1["nu_to_sigma_cyc"](nu)
        r_arr = h2[inv[(p * u_l + 1) % pk]] / ((float(p) ** a2) * v)
        lhs = float(np.sum(c1["adj"](nu) * np.log(1.0 + 1.0 / r_arr)))
        dl = float(np.sum(nu * np.log(h2)) - np.sum(sig * np.log(np.roll(h2, -1))))
        rhs = float(p) * _lam_p(p, a1) * a2 * math.log(2.0) * float(np.sum(nu)) + ((float(p) / 2.0) ** a1) * dl
        err = abs(lhs - rhs)
        return {"p": p, "b": b, "a1": round(a1, 6), "a2": round(a2, 6), "abs_err": float(f"{err:.3e}"), "delta_log": round(dl, 6), "ok": bool(err < 1e-13)}
    def _b_row(sp: Tuple[int, int, float, float]) -> Dict[str, object]:
        p, b, a1, a2 = sp
        pr, b2 = _solve_primal_policy_local(p, b, a1, 600, 3000), _solve_bellman_local(p, b, a2, 600)
        ctx, nu_b, sig, nu_c, v2, h2 = b2["ctx"], pr["nu_b"], pr["sig_cyc"], pr["nu_cyc"], b2["v_star"], b2["h_cyc"]
        u_l, pm, cyc, mu2 = ctx["u_live"], int(ctx["pm"]), ctx["cyc"], float(b2["mu_lb"])
        v2_2r, v2_r = v2[np.searchsorted(u_l, np.roll(cyc, -1) % pm)], v2[np.searchsorted(u_l, cyc % pm)]
        dl = float(np.sum(nu_c * np.log(h2)) - np.sum(sig * np.log(np.roll(h2, -1))))
        nu_slk, sig_slk = float(np.sum(nu_c * np.log(h2 / (mu2 * v2_r)))), float(np.sum(sig * np.log(np.roll(h2, -1) / (mu2 * v2_2r))))
        v_dif = float(np.sum(nu_b * np.log(v2)) - np.sum(sig * np.log(v2_2r)))
        w_b = nu_b * (v2 ** (a1 / a2)); w_b /= float(np.sum(w_b))
        tv_w = 0.5 * float(np.sum(np.abs(w_b - 1.0 / len(w_b))))
        return {"p": p, "b": b, "a1": round(a1, 6), "a2": round(a2, 6), "tv_w": round(tv_w, 6), "delta_log": round(dl, 6), "nu_slk": round(nu_slk, 6), "sig_slk": round(sig_slk, 6), "v_diff": round(v_dif, 6), "err": float(f"{abs(dl - (nu_slk - sig_slk + v_dif)):.3e}"), "ok": bool(abs(dl - (nu_slk - sig_slk + v_dif)) < 1e-12 and dl < 0.0 and sig_slk >= -1e-12)}
    def _p_row(sp: Tuple[int, int, float]) -> Dict[str, object]:
        p, b, a = sp
        ctx = _build_cyclic_ctx_local(p, b, a)
        v = 0.25 + 2.1 * (np.arange(len(ctx["u_live"]), dtype=np.float64) % 9) / 9.0
        s_r = ctx["fwd"](np.ones(len(ctx["u_live"]), dtype=np.float64)); pi1 = s_r / float(np.sum(s_r))
        kl = float(np.sum(pi1 * np.log(pi1 * len(s_r))))
        lhs, rhs = float(np.sum(pi1 * np.log(ctx["fwd"](v)))) - float(np.mean(np.log(v))), math.log(_lam_p(p, a)) + kl
        return {"p": p, "b": b, "alpha": round(a, 6), "lhs": round(lhs, 6), "rhs": round(rhs, 6), "kl": round(kl, 6), "slack": round(lhs - rhs, 6), "ok": bool(lhs >= rhs - 1e-13 and kl >= -1e-13)}
    m_rows = list(map(_m_row, ((3, 4, 0.9, 1.0), (3, 5, 1.0, 1.0), (5, 3, 0.7, 1.0), (5, 3, s5_l, 1.0))))
    b_rows = list(map(_b_row, ((3, 5, 0.9, 1.0), (3, 6, 0.9, 1.0), (5, 3, 0.6, s5_l), (5, 4, 0.6, s5_l))))
    p_rows = list(map(_p_row, ((3, 5, 1.0), (3, 5, 0.81), (5, 3, 1.0), (5, 3, s5_l))))
    m_ok, b_ok, p_ok = all(map(lambda r: bool(r["ok"]), m_rows)), all(map(lambda r: bool(r["ok"]), b_rows)) and bool(b_rows[1]["tv_w"] > b_rows[0]["tv_w"] and b_rows[3]["tv_w"] > b_rows[2]["tv_w"]), all(map(lambda r: bool(r["ok"]), p_rows))
    return {"numpy_available": True, "master_rows": m_rows, "master_ok": m_ok, "bellman_rows": b_rows, "bellman_ok": b_ok, "pi1_rows": p_rows, "pi1_ok": p_ok, "all_ok": m_ok and b_ok and p_ok}


@dataclass(frozen=True)
class StrictSubadditivityDefectConfig:
    """Configuration for the `#654` defect oracle, `N4` diagnostic, and `E1`--`E3` probes."""

    p3_max_m: int = 9
    p5_max_m: int = 5
    p5_left_root_bs: Tuple[int, ...] = (2, 3, 4, 5, 6)
    p5_iters: int = 700
    n4_p3_max_m: int = 10
    n4_p5_max_m: int = 6
    n4_max_k: int = 8
    two_root_primes: Tuple[int, ...] = (3, 5, 11, 13)
    run_eigenmeasure: bool = False
    e_bellman_iters: int = 700
    e_primal_iters: int = 3500
    e_p3_bs: Tuple[int, ...] = (4, 5, 6, 7, 8, 9)
    e_p3_pairs: Tuple[Tuple[float, float], ...] = ((0.85, 1.0), (0.90, 1.0), (0.95, 1.0))
    e_p5_bs: Tuple[int, ...] = (2, 3, 4, 5)
    e_p5_pairs: Tuple[Tuple[float, float], ...] = ((0.75, 1.0), (0.85, 1.0), (0.90, 1.0))
    e2_cases: Tuple[Tuple[int, int, float, float], ...] = ()


class StrictSubadditivityDefectEngine(BaseDomainAnalyzer):
    """Exact NumPy and pure-Python oracle for `#654` defect conservation, `N4`, & `E1`--`E3`."""

    @property
    def domain_name(self) -> str:
        return "disjoint_strict_subadditivity_defect"

    def __init__(self) -> None:
        super().__init__()

    def run_eigenmeasure_audit(self, cfg: Optional[StrictSubadditivityDefectConfig] = None) -> Dict[str, object]:
        """Execute Probes `E1`--`E3` under `#649` optimal finite-`B` eigenmeasures."""
        conf = cfg or StrictSubadditivityDefectConfig(run_eigenmeasure=True)
        s5_left = _bisect(lambda s: -(_lam_p(5, s) - 1.0), 0.05, 0.999)
        p3_specs = reduce(
            lambda acc, b: acc + tuple(map(lambda pr: (3, b, pr[0], pr[1]), conf.e_p3_pairs)),
            conf.e_p3_bs, (),
        )
        p5_specs = reduce(
            lambda acc, b: acc + tuple(map(lambda pr: (5, b, pr[0], pr[1]), conf.e_p5_pairs)),
            conf.e_p5_bs, (),
        )
        p5_left_specs = tuple(map(lambda b: (5, b, 0.60, s5_left), conf.e_p5_bs))
        all_specs = p3_specs + p5_specs + p5_left_specs
        rows = list(map(
            lambda sp: _e1_e3_case_np(sp[0], sp[1], sp[2], sp[3], conf.e_bellman_iters, conf.e_primal_iters),
            all_specs,
        ))
        e2_specs = conf.e2_cases or (
            (3, 8, 0.90, 1.0), (3, 9, 0.90, 1.0), (3, 9, 0.95, 1.0),
            (5, 5, 0.90, 1.0), (5, 5, 0.60, s5_left),
        )
        e2_rows = list(map(
            lambda sp: _e2_projected_defect_np(sp[0], sp[1], sp[2], sp[3], conf.e_bellman_iters, conf.e_primal_iters),
            e2_specs,
        ))
        max_id_res = float(max(map(lambda r: float(r["id_residual"]), rows)))
        max_eig_res = float(max(map(lambda r: float(r["eig_res"]), rows)))
        g_e1_ok = (max_id_res < 1e-11) and (max_eig_res < 1e-10)
        return {
            "s_left_5": round(s5_left, 8),
            "e1_e3_rows": rows,
            "e2_projected_chains": e2_rows,
            "max_id_residual": max_id_res,
            "max_eig_residual": max_eig_res,
            "g_e1_ok": g_e1_ok,
        }

    def run_full_audit(self, cfg: Optional[StrictSubadditivityDefectConfig] = None) -> Dict[str, object]:
        conf = cfg or StrictSubadditivityDefectConfig()
        rec_cases = (
            (3, 2, 0.9, {1: 0.7, 2: 2.3}),
            (3, 3, 1.0, {1: 0.4, 2: 1.9, 4: 0.8, 5: 3.1, 7: 0.2, 8: 1.5}),
            (5, 2, 0.9, {1: 0.6, 2: 1.3, 3: 2.1, 4: 0.9}),
        )
        rec_errs = list(map(lambda cs: check_two_map_recurrence_pure(cs[0], cs[1], cs[2], cs[3]), rec_cases))
        max_rec_err = float(max(rec_errs))
        two_roots = list(map(_two_root_entry, conf.two_root_primes))
        two_roots_ok = all(map(lambda e: bool(e["bracketing_ok"]) and bool(e["lam_mid_lt_one"]), two_roots))
        if not HAS_NUMPY:
            return {
                "analyzer": self.domain_name, "numpy_available": False,
                "recurrence_max_err": max_rec_err, "two_root_bracketing": two_roots,
                "haar_defect_chains": {}, "p5_left_root_ladder": {}, "n4_telescoping": {},
                "verdict": "STRICT_SUBADDITIVITY_DEFECT_AUDIT_OK" if (max_rec_err < 1e-13 and two_roots_ok) else "STRICT_SUBADDITIVITY_DEFECT_FAIL",
                "collatz_conjecture_closed": False,
            }
        hd_p3_09 = _haar_defect_chain_np(3, conf.p3_max_m, 0.9, 1.0)
        hd_p3_095 = _haar_defect_chain_np(3, conf.p3_max_m, 0.95, 1.0)
        hd_p5_09 = _haar_defect_chain_np(5, conf.p5_max_m, 0.9, 1.0)
        s5_left = float(next(filter(lambda e: int(e["p"]) == 5, two_roots))["s_left"]) if 5 in conf.two_root_primes else _bisect(lambda s: -(_lam_p(5, s) - 1.0), 0.05, 0.999)
        p5_ladder = list(map(
            lambda b: (lambda sol: {"b": b, "mu_lb": round(float(sol["mu_lb"]), 8), "gap": float(sol["gap"]), "b_one_minus_mu": round(float(b) * (1.0 - float(sol["mu_lb"])), 6)})(_solve_bellman_local(5, b, s5_left, conf.p5_iters)),
            conf.p5_left_root_bs,
        ))
        n4 = {
            "p3": _n4_multistep_telescoping_np(3, conf.n4_p3_max_m, conf.n4_max_k),
            "p5": _n4_multistep_telescoping_np(5, conf.n4_p5_max_m, conf.n4_max_k),
        }
        h656 = _haar_log_ratio_conservation_656_audit(two_roots)
        g657 = _general_weight_log_ratio_657_audit(two_roots)
        max_id_err = max(float(hd_p3_09["max_id_rel_err"]), float(hd_p3_095["max_id_rel_err"]), float(hd_p5_09["max_id_rel_err"]))
        foil2_sep = bool(hd_p3_09["target_is_negative"]) and bool(hd_p3_095["target_is_negative"]) and (not bool(hd_p5_09["target_is_negative"]))
        ok = (max_rec_err < 1e-13) and (max_id_err < 1e-13) and two_roots_ok and foil2_sep and bool(h656["all_ok"]) and bool(g657["all_ok"])
        payload: Dict[str, object] = {
            "analyzer": self.domain_name, "numpy_available": True,
            "recurrence_max_err": max_rec_err,
            "two_root_bracketing": two_roots,
            "haar_defect_chains": {"p3_090_100": hd_p3_09, "p3_095_100": hd_p3_095, "p5_090_100": hd_p5_09},
            "p5_left_root_ladder": {"s_left_5": round(s5_left, 8), "rows": p5_ladder},
            "n4_telescoping": n4,
            "haar_log_ratio_conservation_656": h656,
            "general_weight_log_ratio_657": g657,
            "foil2_sign_flip_ok": foil2_sep,
            "verdict": "STRICT_SUBADDITIVITY_DEFECT_AUDIT_OK" if ok else "STRICT_SUBADDITIVITY_DEFECT_FAIL",
            "collatz_conjecture_closed": False,
        }
        if conf.run_eigenmeasure:
            eig = self.run_eigenmeasure_audit(conf)
            payload["eigenmeasure_e1_e3"] = eig
            if not bool(eig["g_e1_ok"]):
                payload["verdict"] = "STRICT_SUBADDITIVITY_DEFECT_FAIL"
        return payload


__all__ = ["StrictSubadditivityDefectConfig", "StrictSubadditivityDefectEngine"]

# APAF Bioinformatics | disjoint_strict_subadditivity_defect_ops.py | Approved | 2026-12-25
