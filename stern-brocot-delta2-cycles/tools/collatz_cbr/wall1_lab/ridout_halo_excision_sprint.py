"""Wall 1 Core: Ridout-avoided rational unwrapping halo excision & off-halo L4/L2q contraction sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import product
import math
from typing import Dict, Optional, Sequence, Tuple

from .fourier_2adic import (
    dlog_shell_reps,
    exact_mu_single_r,
    exact_mu_table,
    hamming_slice_table,
)
from .grid2d import (
    CRAMER_TILT,
    LOG2_DIV_LOG3,
    LOG2_DIV_LOG5,
    foil2_continuation_separation,
    signed_mod,
)
from .harmonic_barriers import (
    build_rational_unwrapping_halo,
    is_exact_cramer_hit,
    off_halo_moment_profile,
    signed_mellin_halo_bulk_split,
)
from .models import Verdict
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe

_P_TILT = CRAMER_TILT.p
_Q0_PROB = 1.0 - _P_TILT
_RHO_ALL = (_P_TILT * _P_TILT) + (_Q0_PROB * _Q0_PROB)
_FLAT_S4_SLOPE = math.log2(2.0 * _RHO_ALL * _RHO_ALL)
_LINF_CRIT_SLOPE = -0.5 * math.log2(2.0 * _RHO_ALL)


def _classify_bulk_spike(r_val: int, b_len: int) -> Dict[str, object]:
    """Classify an off-halo spike `r_val` by smallest `(a, b, m, clone_depth)` match."""
    mod_b = 1 << b_len
    m_hi_raw = int(math.floor(float(b_len) * LOG2_DIV_LOG3))
    m_cap = min(b_len + 2, 20)
    odd_b = (1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31)

    def _eval_pair(pair: Tuple[int, int, int]) -> Tuple[int, int, int, int, int, int]:
        m_exp, b_val, depth = pair
        n_bits = max(2, b_len - depth)
        mod_n = 1 << n_bits
        inv3m = pow(pow(3, m_exp, mod_n), -1, mod_n)
        a_cand = signed_mod((b_val * r_val * inv3m) % mod_n, mod_n)
        if a_cand == 0 or ((a_cand & 1) == 0):
            return (1 << 30, 1 << 30, 0, b_val, m_exp, depth)
        out_m = 1 if m_exp > m_hi_raw else 0
        cost = (abs(a_cand) * b_val) << depth
        return (cost, out_m, a_cand, b_val, m_exp, depth)

    best = min(map(_eval_pair, product(range(0, m_cap + 1), odd_b, range(0, min(b_len - 1, 8)))))
    _, out_m, a_best, b_best, m_best, depth_best = best
    return {
        "r": r_val,
        "r_signed": signed_mod(r_val, mod_b),
        "a": a_best,
        "b": b_best,
        "m": m_best,
        "beyond_m_hi": bool(out_m),
        "clone_depth": depth_best,
    }


def ridout_halo_disjointness_and_near_miss_audit(
    max_bits: int = 16,
    alpha: float = 0.20,
    beta: float = 0.10,
    gamma: float = 0.15,
    delta: float = 0.10,
) -> Dict[str, object]:
    """Audit 1: Exact twin invariance and n=2 Ridout disjointness of `[1, 2^k)_odd` from `H_B^{rat}`."""
    top_b = max(12, min(18, max_bits))
    b_list = tuple(range(8, max(18, top_b) + 1, 2))
    sum_exp_delta = alpha + beta + gamma + delta
    sum_exp_quart = alpha + beta + gamma + 0.25

    def _eval_b(b_len: int) -> Dict[str, object]:
        halo = build_rational_unwrapping_halo(b_len, alpha, beta, gamma)
        mask_n = int(halo["mask_n"])
        base_res = halo["base_residues_mod_n"]
        a_max = int(halo["a_max"])
        b_max = int(halo["b_max"])
        m_hi = int(halo["m_hi"])
        mod_b = 1 << b_len
        pow3_full = tuple(3 ** m for m in range(0, m_hi + 1))

        # Check exact twin-pair invariance: in_halo(r) == in_halo(r + 2^B).
        samp_lim = min(mod_b, 4096)
        twin_viols = sum(
            0 if (((r & mask_n) in base_res) == (((r + mod_b) & mask_n) in base_res)) else 1
            for r in range(1, samp_lim, 2)
        )

        def _scan_window(k_win: int) -> Tuple[int, int, int]:
            def _acc_hit(acc: Tuple[int, int, int], r_val: int) -> Tuple[int, int, int]:
                c_cnt, w_cnt, w_min = acc
                if (r_val & mask_n) not in base_res:
                    return acc
                if is_exact_cramer_hit(r_val, a_max, b_max, pow3_full):
                    return (c_cnt + 1, w_cnt, w_min)
                nxt_min = r_val if (w_min == 0 or r_val < w_min) else w_min
                return (c_cnt, w_cnt + 1, nxt_min)

            return reduce(_acc_hit, range(1, 1 << k_win, 2), (0, 0, 0))

        k_del = max(2, int(round(delta * float(b_len))))
        k_qrt = max(2, b_len // 4)
        c_del, w_del, wmin_del = _scan_window(k_del)
        c_qrt, w_qrt, wmin_qrt = _scan_window(k_qrt)
        return {
            "B": b_len,
            "n_bits": int(halo["n_bits"]),
            "a_max": a_max,
            "b_max": b_max,
            "m_hi": m_hi,
            "halo_density": round(float(halo["halo_density"]), 5),
            "twin_viols": twin_viols,
            "k_delta": k_del,
            "cramer_delta": c_del,
            "wrap_delta": w_del,
            "wrap_min_delta": wmin_del,
            "k_quart": k_qrt,
            "cramer_quart": c_qrt,
            "wrap_quart": w_qrt,
            "wrap_min_quart": wmin_qrt,
        }

    rows = tuple(map(_eval_b, b_list))
    twin_inv_viols = sum(int(r["twin_viols"]) for r in rows)
    large_b_wrap_delta = sum(int(r["wrap_delta"]) for r in rows if int(r["B"]) >= 12)
    return {
        "alpha": alpha,
        "beta": beta,
        "gamma": gamma,
        "delta": delta,
        "sum_exp_delta": round(sum_exp_delta, 4),
        "sum_exp_quart": round(sum_exp_quart, 4),
        "ridout_cond_delta_ok": sum_exp_delta < 1.0,
        "ridout_cond_quart_ok": sum_exp_quart < 1.0,
        "twin_inv_viols": twin_inv_viols,
        "large_b_wrap_delta": large_b_wrap_delta,
        "last_halo_density": float(rows[-1]["halo_density"]),
        "last_wrap_quart": int(rows[-1]["wrap_quart"]),
        "rows": list(rows),
    }


def _consecutive_slopes(b_vals: Sequence[int], metrics: Sequence[float]) -> Tuple[float, ...]:
    """Return pairwise log2 slopes `log2(m[i]/m[i-1]) / (B[i]-B[i-1])` loop-free."""
    def _slope(idx: int) -> float:
        cur = metrics[idx]
        prv = metrics[idx - 1]
        db = float(b_vals[idx] - b_vals[idx - 1])
        if cur <= 0.0 or prv <= 0.0 or db <= 0.0:
            return 0.0
        return math.log2(cur / prv) / db

    return tuple(map(_slope, range(1, len(b_vals))))


def off_halo_l4_l2q_and_linf_decay_audit(
    max_bits: int = 16,
    regimes: Sequence[Tuple[str, float, float, float]] = (
        ("tight", 0.20, 0.10, 0.15),
        ("wide", 0.30, 0.15, 0.20),
    ),
) -> Dict[str, object]:
    """Audit 2: Scaling of off-halo `S4_bulk`, `S8_bulk`, `L_inf_bulk`, `S4_diff_bulk`, & Hamming slices."""
    top_b = max(12, min(18, max_bits))
    top_hb = min(top_b, 14)
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)
    htbl = hamming_slice_table(top_hb)
    b_list = tuple(range(8, top_b + 1, 2))

    def _eval_regime(reg: Tuple[str, float, float, float]) -> Dict[str, object]:
        reg_name, alpha, beta, gamma = reg

        def _eval_b(b_len: int) -> Dict[str, object]:
            halo = build_rational_unwrapping_halo(b_len, alpha, beta, gamma)
            prof = off_halo_moment_profile(mu_tbl[b_len], b_len, halo, top_k=3)
            ham_s4_bulk = 0.0
            ham_s4_share = 0.0
            if b_len <= top_hb:
                m_crit = int(round(_P_TILT * float(b_len)))
                comb_bm = float(math.comb(b_len, m_crit))
                norm_arr = tuple(v / comb_bm for v in htbl[b_len][m_crit])
                hprof = off_halo_moment_profile(norm_arr, b_len, halo, top_k=1)
                ham_s4_bulk = float(hprof["s4_bulk"])
                ham_s4_share = float(hprof["s4_bulk_share"])
            return {
                "B": b_len,
                "halo_density": round(float(halo["halo_density"]), 5),
                "s4_all": float(prof["s4_all"]),
                "s4_bulk": float(prof["s4_bulk"]),
                "s4_bulk_share": round(float(prof["s4_bulk_share"]), 5),
                "s8_bulk": float(prof["s8_bulk"]),
                "linf_all": float(prof["linf_all"]),
                "linf_bulk": float(prof["linf_bulk"]),
                "s4_diff_bulk": float(prof["s4_diff_bulk"]),
                "s4_diff_bulk_share": round(float(prof["s4_diff_bulk_share"]), 5),
                "s4_diff_fft_err": float(prof["s4_diff_bulk_fft_err"]),
                "ham_s4_bulk": ham_s4_bulk,
                "ham_s4_share": round(ham_s4_share, 5),
                "top_bulk_spike": prof["top_bulk_spikes"][0] if prof["top_bulk_spikes"] else {},
            }

        rows = tuple(map(_eval_b, b_list))
        s4_slopes = _consecutive_slopes(b_list, tuple(float(r["s4_bulk"]) for r in rows))
        s8_slopes = _consecutive_slopes(b_list, tuple(float(r["s8_bulk"]) for r in rows))
        linf_slopes = _consecutive_slopes(b_list, tuple(float(r["linf_bulk"]) for r in rows))
        top_sp = rows[-1]["top_bulk_spike"]
        spike_class = _classify_bulk_spike(int(top_sp["r"]), top_b) if top_sp else {}
        return {
            "name": reg_name,
            "alpha": alpha,
            "beta": beta,
            "gamma": gamma,
            "s4_slopes": [round(s, 5) for s in s4_slopes],
            "s8_slopes": [round(s, 5) for s in s8_slopes],
            "linf_slopes": [round(s, 5) for s in linf_slopes],
            "last_s4_slope": round(s4_slopes[-1], 5) if s4_slopes else 0.0,
            "last_linf_slope": round(linf_slopes[-1], 5) if linf_slopes else 0.0,
            "last_s4_bulk": float(rows[-1]["s4_bulk"]),
            "last_s4_bulk_share": float(rows[-1]["s4_bulk_share"]),
            "last_linf_bulk": float(rows[-1]["linf_bulk"]),
            "max_fft_err": max(float(r["s4_diff_fft_err"]) for r in rows),
            "top_spike_class": spike_class,
            "rows": list(rows),
        }

    reg_rows = tuple(map(_eval_regime, regimes))
    last_reg_cfg = regimes[-1]
    _, l_alpha, l_beta, l_gamma = last_reg_cfg

    def _eval_full_m_b(b_len: int) -> Dict[str, object]:
        halo_fm = build_rational_unwrapping_halo(b_len, l_alpha, l_beta, l_gamma, max_m=b_len)
        prof_fm = off_halo_moment_profile(mu_tbl[b_len], b_len, halo_fm, top_k=1)
        return {
            "B": b_len,
            "halo_density": round(float(halo_fm["halo_density"]), 5),
            "s4_bulk": float(prof_fm["s4_bulk"]),
            "linf_bulk": float(prof_fm["linf_bulk"]),
        }

    full_m_rows = tuple(map(_eval_full_m_b, b_list))
    full_m_s4_slopes = _consecutive_slopes(b_list, tuple(float(r["s4_bulk"]) for r in full_m_rows))

    spot_bs = (16, 32, 64, 128) if max_bits >= 14 else (16, 32, 64)

    def _eval_spot_b(b_len: int) -> Dict[str, object]:
        mod_b = 1 << b_len
        mh = int(math.floor(float(b_len) * LOG2_DIV_LOG3))
        nb = max(2, int(math.floor(0.70 * float(b_len))))
        m_pk = max(1, int(math.floor((float(b_len) - math.log2(float(b_len))) * LOG2_DIV_LOG3)))
        a_out = max(1, int(math.floor(2.0 ** (0.20 * float(b_len))))) | 1
        m_a = max(1, int(math.floor((float(b_len) - math.log2(float(b_len)) - math.log2(float(a_out))) * LOG2_DIV_LOG3)))
        v_m_plus1 = abs(exact_mu_single_r(b_len, pow(3, mh + 1, mod_b), p_val=_P_TILT))
        v_a_now = abs(exact_mu_single_r(b_len, (a_out * pow(3, m_a, mod_b)) % mod_b, p_val=_P_TILT))
        v_clone_nb = abs(exact_mu_single_r(b_len, (pow(3, m_pk, mod_b) + (1 << (nb - 1))) % mod_b, p_val=_P_TILT))
        v_3pow_b = abs(exact_mu_single_r(b_len, pow(3, b_len, mod_b), p_val=_P_TILT))
        return {
            "B": b_len,
            "m_hi_plus1": mh + 1,
            "v_m_plus1": float(f"{v_m_plus1:.3e}"),
            "poly_scaled": round((float(b_len) ** 1.64) * v_m_plus1, 5),
            "v_a_now": float(f"{v_a_now:.3e}"),
            "v_clone_nb": float(f"{v_clone_nb:.3e}"),
            "v_3powB": float(f"{v_3pow_b:.3e}"),
        }

    spot_rows = tuple(map(_eval_spot_b, spot_bs))
    top_spot = spot_rows[-1]
    poly_m1_barrier_hit = float(top_spot["v_m_plus1"]) > (2.0 ** (-0.25 * float(top_spot["B"])))
    return {
        "top_bits": top_b,
        "flat_s4_slope": round(_FLAT_S4_SLOPE, 5),
        "linf_crit_slope": round(_LINF_CRIT_SLOPE, 5),
        "max_fft_err": max(float(rr["max_fft_err"]) for rr in reg_rows),
        "poly_m1_barrier_hit": poly_m1_barrier_hit,
        "spot_last_m_plus1": float(top_spot["v_m_plus1"]),
        "spot_last_poly_scaled": float(top_spot["poly_scaled"]),
        "full_m_s4_slopes": [round(s, 5) for s in full_m_s4_slopes],
        "full_m_last_s4_bulk": float(full_m_rows[-1]["s4_bulk"]),
        "full_m_last_halo_density": float(full_m_rows[-1]["halo_density"]),
        "high_b_spot_rows": list(spot_rows),
        "regimes": list(reg_rows),
    }


def off_halo_twin_l4_contraction_and_leakage_audit(
    max_bits: int = 16,
    alpha: float = 0.25,
    beta: float = 0.12,
    gamma: float = 0.18,
) -> Dict[str, object]:
    """Audit 3: Off-halo twin-parallelogram L4 ratio, halo-edge boundary leakage, & Foil 2."""
    top_b = max(12, min(18, max_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)

    def _eval_step(b_len: int) -> Dict[str, object]:
        mod_b = 1 << b_len
        mask_b = mod_b - 1
        inv3_b = pow(3, -1, mod_b)
        two_pi_nxt = -2.0 * math.pi / float(1 << (b_len + 1))

        h_cur = build_rational_unwrapping_halo(b_len, alpha, beta, gamma)
        h_nxt = build_rational_unwrapping_halo(b_len + 1, alpha, beta, gamma)
        mask_nc = int(h_cur["mask_n"])
        res_nc = h_cur["base_residues_mod_n"]
        mask_nn = int(h_nxt["mask_n"])
        res_nn = h_nxt["base_residues_mod_n"]

        mu_cur = mu_tbl[b_len]
        mu_nxt = mu_tbl[b_len + 1]
        reps_cur = dlog_shell_reps(b_len)[0]
        reps_nxt = dlog_shell_reps(b_len + 1)[0]

        def _cur_accum(acc: Tuple[float, float, float, float, float], r_val: int) -> Tuple[float, float, float, float, float]:
            s4_a, s4_b_cur, s4_same, err_max, s4_h_cur = acc
            a_cur_sq = abs(mu_cur[r_val]) ** 2
            a_cur_4 = a_cur_sq * a_cur_sq
            a_twin_4 = (abs(mu_nxt[r_val]) ** 4) + (abs(mu_nxt[r_val + mod_b]) ** 4)

            r_shift = (inv3_b * r_val) & mask_b
            u_val = _Q0_PROB * mu_cur[r_val]
            ang = two_pi_nxt * float(r_shift)
            phase = complex(math.cos(ang), math.sin(ang))
            v_val = _P_TILT * phase * mu_cur[r_shift]
            uv_abs2 = (abs(u_val) ** 2) + (abs(v_val) ** 2)
            re_uv = (u_val * v_val.conjugate()).real
            pred_twin_4 = 2.0 * (uv_abs2 * uv_abs2) + 8.0 * (re_uv * re_uv)
            err = abs(a_twin_4 - pred_twin_4)

            in_h = (r_val & mask_nc) in res_nc
            return (
                s4_a + a_cur_4,
                s4_b_cur + (0.0 if in_h else a_cur_4),
                s4_same + (0.0 if in_h else a_twin_4),
                max(err_max, err),
                s4_h_cur + (a_cur_4 if in_h else 0.0),
            )

        s4_all_cur, s4_bulk_cur, s4_same_bulk_nxt, id_err, _ = reduce(
            _cur_accum,
            reps_cur,
            (0.0, 0.0, 0.0, 0.0, 0.0),
        )

        mod_nxt = 1 << (b_len + 1)
        inv3_nxt = pow(3, -1, mod_nxt)
        mask_nxt = mod_nxt - 1

        def _nxt_accum(acc: Tuple[float, float, float, float], r_val: int) -> Tuple[float, float, float, float]:
            s4_a_n, s4_b_n, leak_par, leak_sh = acc
            a4 = abs(mu_nxt[r_val]) ** 4
            in_hn = (r_val & mask_nn) in res_nn
            if in_hn:
                return (s4_a_n + a4, s4_b_n, leak_par, leak_sh)
            par_in = (r_val & mask_nc) in res_nc
            sh_in = (((inv3_nxt * r_val) & mask_nxt) & mask_nc) in res_nc
            return (
                s4_a_n + a4,
                s4_b_n + a4,
                leak_par + (a4 if par_in else 0.0),
                leak_sh + (a4 if sh_in else 0.0),
            )

        s4_all_nxt, s4_bulk_nxt, leak_par_4, leak_sh_4 = reduce(
            _nxt_accum,
            reps_nxt,
            (0.0, 0.0, 0.0, 0.0),
        )

        return {
            "B": b_len,
            "twin_l4_id_err": float(f"{id_err:.2e}"),
            "global_l4_ratio": round(s4_all_nxt / s4_all_cur, 5) if s4_all_cur > 0 else 0.0,
            "same_mask_bulk_l4_ratio": round(s4_same_bulk_nxt / s4_bulk_cur, 5) if s4_bulk_cur > 0 else 0.0,
            "evolved_bulk_l4_ratio": round(s4_bulk_nxt / s4_bulk_cur, 5) if s4_bulk_cur > 0 else 0.0,
            "parent_in_halo_leak_share": round(leak_par_4 / s4_bulk_nxt, 5) if s4_bulk_nxt > 0 else 0.0,
            "shift_in_halo_leak_share": round(leak_sh_4 / s4_bulk_nxt, 5) if s4_bulk_nxt > 0 else 0.0,
        }

    step_rows = tuple(map(_eval_step, range(8, top_b)))
    id_viols = sum(0 if float(r["twin_l4_id_err"]) <= 1e-11 else 1 for r in step_rows)
    b_ge_12_ratios = tuple(float(r["same_mask_bulk_l4_ratio"]) for r in step_rows if int(r["B"]) >= 12)
    same_mask_max_ge12 = max(b_ge_12_ratios, default=1.0)
    same_mask_l4_rising = bool(step_rows) and (
        float(step_rows[-1]["same_mask_bulk_l4_ratio"]) > float(step_rows[0]["same_mask_bulk_l4_ratio"])
    )
    max_shift_leak = round(max(float(r["shift_in_halo_leak_share"]) for r in step_rows), 5)
    sep_rows, foil2_sep = foil2_continuation_separation((6, 8, 10))
    rho5 = (LOG2_DIV_LOG5 ** 2) + ((1.0 - LOG2_DIV_LOG5) ** 2)
    return {
        "id_viols": id_viols,
        "same_mask_max_ge12": round(same_mask_max_ge12, 5),
        "same_mask_l4_rising": same_mask_l4_rising,
        "max_shift_leak": max_shift_leak,
        "last_same_mask_ratio": float(step_rows[-1]["same_mask_bulk_l4_ratio"]),
        "last_evolved_ratio": float(step_rows[-1]["evolved_bulk_l4_ratio"]),
        "last_shift_leak_share": float(step_rows[-1]["shift_in_halo_leak_share"]),
        "foil2_separated": foil2_sep,
        "two_rho3_sq": round(2.0 * _RHO_ALL * _RHO_ALL, 5),
        "two_rho5_sq": round(2.0 * rho5 * rho5, 5),
        "sep_rows": list(sep_rows),
        "rows": list(step_rows),
    }


def signed_mellin_cancellation_and_foil_gate_audit(
    max_bits: int = 16,
    alpha: float = 0.25,
    beta: float = 0.12,
    gamma: float = 0.18,
    delta: float = 0.10,
) -> Dict[str, object]:
    """Audit 4: Signed Mellin halo/bulk split & physical-space `CS_bulk` / `L8_bulk` progression."""
    top_b = max(12, min(18, max_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)
    b_list = tuple(range(8, top_b + 1, 2))

    def _eval_mode(k_mode: str) -> Dict[str, object]:
        def _eval_b(b_len: int) -> Dict[str, object]:
            k_win = max(2, int(round(delta * float(b_len)))) if k_mode == "delta" else max(2, b_len // 4)
            halo = build_rational_unwrapping_halo(b_len, alpha, beta, gamma)
            sp = signed_mellin_halo_bulk_split(mu_tbl[b_len], b_len, k_win, halo)
            top_sh = sp["shells"][-1]
            cs_h = float(top_sh["cs_halo"])
            halo_cancel_ratio = (abs(float(top_sh["delta_halo"])) / cs_h) if cs_h > 1e-18 else 0.0
            main_a = float(sp["main_all"])
            phys_cs = float(sp["phys_cs_bulk"])
            return {
                "B": b_len,
                "k": k_win,
                "recon_err": float(f"{float(sp['recon_err']):.2e}"),
                "true_win_all": float(sp["true_win_all"]),
                "true_win_bulk": float(sp["true_win_bulk"]),
                "main_all": main_a,
                "phys_cs_bulk": phys_cs,
                "phys_l8_bulk": float(sp["phys_l8_bulk"]),
                "phys_cs_over_main": round(phys_cs / main_a, 3) if main_a > 0.0 else 0.0,
                "phys_cs_over_2negk": round(phys_cs * float(1 << k_win), 5),
                "top_halo_cancel_ratio": round(halo_cancel_ratio, 5),
                "top_cs_bulk": float(top_sh["cs_bulk"]),
            }

        rows = tuple(map(_eval_b, b_list))
        cs_vals = tuple(float(r["phys_cs_bulk"]) for r in rows)
        l8_vals = tuple(float(r["phys_l8_bulk"]) for r in rows)
        recon_viols = sum(0 if float(r["recon_err"]) <= 1e-10 else 1 for r in rows)
        cs_decreasing = all(cs_vals[idx] < cs_vals[idx - 1] for idx in range(1, len(cs_vals)))
        cs_over_main_growing = float(rows[-1]["phys_cs_over_main"]) > float(rows[0]["phys_cs_over_main"])
        return {
            "mode": k_mode,
            "recon_viols": recon_viols,
            "last_phys_cs_bulk": round(cs_vals[-1], 6),
            "last_phys_l8_bulk": round(l8_vals[-1], 6),
            "last_phys_cs_over_main": float(rows[-1]["phys_cs_over_main"]),
            "last_true_win_all": round(float(rows[-1]["true_win_all"]), 6),
            "last_true_win_bulk": round(float(rows[-1]["true_win_bulk"]), 6),
            "phys_cs_decreasing": cs_decreasing,
            "cs_over_main_growing": cs_over_main_growing,
            "phys_cs_below_one": cs_vals[-1] < 1.0,
            "rows": list(rows),
        }

    m_delta = _eval_mode("delta")
    m_quart = _eval_mode("quarter")
    return {
        "recon_viols": int(m_delta["recon_viols"]) + int(m_quart["recon_viols"]),
        "delta_mode": m_delta,
        "quarter_mode": m_quart,
    }


@dataclass(frozen=True)
class RidoutHaloExcisionConfig:
    """Configuration for Wall 1 Ridout-avoided rational unwrapping halo excision sprint."""

    max_bits: int = 16
    alpha: float = 0.25
    beta: float = 0.12
    gamma: float = 0.18
    delta: float = 0.10
    seed: int = 42


class RidoutHaloExcisionProbe(BarrierSprintProbe):
    """Wall 1 sprint probe testing rational unwrapping halo excision & off-halo L4/L2q contraction."""

    name = "ridout_halo_excision_and_off_halo_l4"

    def run(self, config: Optional[object] = None) -> ProbeResult:
        cfg = config if isinstance(config, RidoutHaloExcisionConfig) else RidoutHaloExcisionConfig()
        a1 = ridout_halo_disjointness_and_near_miss_audit(
            max_bits=cfg.max_bits,
            alpha=0.20,
            beta=0.10,
            gamma=0.15,
            delta=cfg.delta,
        )
        a2 = off_halo_l4_l2q_and_linf_decay_audit(
            max_bits=cfg.max_bits,
            regimes=(
                ("tight", 0.20, 0.10, 0.15),
                ("wide", cfg.alpha, cfg.beta, cfg.gamma),
            ),
        )
        a3 = off_halo_twin_l4_contraction_and_leakage_audit(
            max_bits=cfg.max_bits,
            alpha=cfg.alpha,
            beta=cfg.beta,
            gamma=cfg.gamma,
        )
        a4 = signed_mellin_cancellation_and_foil_gate_audit(
            max_bits=cfg.max_bits,
            alpha=cfg.alpha,
            beta=cfg.beta,
            gamma=cfg.gamma,
            delta=cfg.delta,
        )

        exact_viols = (
            int(a1["twin_inv_viols"])
            + (0 if float(a2["max_fft_err"]) <= 1e-10 else 1)
            + int(a3["id_viols"])
            + int(a4["recon_viols"])
        )
        wide_reg = a2["regimes"][1]
        tight_reg = a2["regimes"][0]
        delta_m = a4["delta_mode"]
        quart_m = a4["quarter_mode"]

        l4_proof_barrier_hit = (
            bool(a2["poly_m1_barrier_hit"])
            or (bool(a3["same_mask_l4_rising"]) and float(a3["max_shift_leak"]) > 0.05)
            or bool(delta_m["cs_over_main_growing"])
        )
        passes_wall1a_gate = (
            exact_viols == 0
            and bool(a3["foil2_separated"])
            and int(a1["large_b_wrap_delta"]) == 0
            and (not l4_proof_barrier_hit)
        )

        verdict = Verdict.PASSED if passes_wall1a_gate else Verdict.KILLED
        evidence_mode = (
            "ridout_halo_excision_off_halo_l4_contraction_cleared"
            if passes_wall1a_gate
            else "de0224_off_halo_m1_poly_and_l4_boundary_leakage_barrier"
        )
        metrics = {
            "exact_viols": exact_viols,
            "twin_inv_viols": int(a1["twin_inv_viols"]),
            "recon_viols": int(a4["recon_viols"]),
            "large_b_wrap_delta": int(a1["large_b_wrap_delta"]),
            "poly_m1_barrier_hit": bool(a2["poly_m1_barrier_hit"]),
            "spot_last_m_plus1": float(a2["spot_last_m_plus1"]),
            "spot_last_poly_scaled": float(a2["spot_last_poly_scaled"]),
            "tight_last_s4_slope": float(tight_reg["last_s4_slope"]),
            "wide_last_s4_slope": float(wide_reg["last_s4_slope"]),
            "wide_last_linf_slope": float(wide_reg["last_linf_slope"]),
            "wide_last_s4_bulk": float(wide_reg["last_s4_bulk"]),
            "wide_last_s4_bulk_share": float(wide_reg["last_s4_bulk_share"]),
            "wide_top_spike": wide_reg["top_spike_class"],
            "same_mask_max_ge12": float(a3["same_mask_max_ge12"]),
            "same_mask_l4_rising": bool(a3["same_mask_l4_rising"]),
            "max_shift_leak": float(a3["max_shift_leak"]),
            "last_same_mask_ratio": float(a3["last_same_mask_ratio"]),
            "last_evolved_ratio": float(a3["last_evolved_ratio"]),
            "last_shift_leak_share": float(a3["last_shift_leak_share"]),
            "foil2_separated": bool(a3["foil2_separated"]),
            "delta_last_phys_cs_bulk": float(delta_m["last_phys_cs_bulk"]),
            "delta_cs_over_main": float(delta_m["last_phys_cs_over_main"]),
            "delta_cs_over_main_growing": bool(delta_m["cs_over_main_growing"]),
            "quart_last_phys_cs_bulk": float(quart_m["last_phys_cs_bulk"]),
            "audit1": a1,
            "audit2": a2,
            "audit3": a3,
            "audit4": a4,
        }
        summary = (
            f"exact_viols={exact_viols}, wrap_delta(B>=12)={a1['large_b_wrap_delta']}, "
            f"wide_S4_slope={wide_reg['last_s4_slope']}, same_mask_L4_max(B>=12)={a3['same_mask_max_ge12']}, "
            f"phys_CS_bulk(delta/qtr)={delta_m['last_phys_cs_bulk']}/{quart_m['last_phys_cs_bulk']}"
        )
        witnesses = ({"summary": summary},) if passes_wall1a_gate else (
            {"summary": summary, "top_spike": wide_reg["top_spike_class"]},
        )
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=evidence_mode,
            seed=cfg.seed,
            metrics=metrics,
            witnesses=witnesses,
        )


__all__ = [
    "RidoutHaloExcisionConfig",
    "RidoutHaloExcisionProbe",
    "off_halo_l4_l2q_and_linf_decay_audit",
    "off_halo_twin_l4_contraction_and_leakage_audit",
    "ridout_halo_disjointness_and_near_miss_audit",
    "signed_mellin_cancellation_and_foil_gate_audit",
]

# APAF Bioinformatics | ridout_halo_excision_sprint.py | Approved | 2026-12-19
