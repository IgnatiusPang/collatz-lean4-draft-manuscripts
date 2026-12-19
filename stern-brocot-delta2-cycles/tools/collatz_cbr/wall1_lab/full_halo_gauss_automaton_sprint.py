"""Wall 1 Full-Halo m_hi=B Deflation, #593 Off-Diagonal Gauss-Sum / D-Step Window, & Dual 3-Adic Automaton Sprint."""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
from itertools import product, takewhile
import math
from typing import Dict, Optional, Sequence, Tuple

from .foil_gate import FoilGate, FoilReport, Hypothesis, build_extended_24_foil_gate
from .fourier_2adic import (
    d_step_window_transfer_split,
    dlog_shell_reps,
    exact_mu_single_r,
    exact_mu_table,
    radix2_fft,
    shifted_cross_spectrum_table,
    two_adic_gauss_sum_table,
)
from .grid2d import (
    CRAMER_TILT,
    LOG2_DIV_LOG3,
    base3_digits,
    foil2_continuation_separation,
    v3,
    word_c_from_mask,
)
from .harmonic_barriers import (
    build_rational_unwrapping_halo,
    is_exact_cramer_hit,
    off_halo_moment_profile,
    signed_mellin_halo_bulk_split,
)
from .models import Orbit, ShortcutMap, Verdict
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe
from .three_adic_ops import dual_three_adic_carry_automaton_bits

_P_TILT = CRAMER_TILT.p
_Q0_PROB = 1.0 - _P_TILT


def _word_bits_to_mask(bits: Sequence[int]) -> int:
    """Convert binary sequence `bits` (LSB at index 0) to integer mask loop-free."""
    return reduce(lambda acc, pair: acc | ((int(pair[1]) & 1) << pair[0]), enumerate(bits), 0)


def _shortcut_step_mask_and_cone(
    x0: int,
    l_steps: int,
    map_a: int,
    map_c: int,
) -> Tuple[int, int, int]:
    """Simulate `T_{a,c}^t(x0)` up to `l_steps`, returning `(mask, ballot_depth, y_final)`."""
    def _step(acc: Tuple[int, int, int, int, bool], t_idx: int) -> Tuple[int, int, int, int, bool]:
        y_cur, m_cur, mask_cur, cone_d, in_cone = acc
        if y_cur & 1:
            y_nxt = (map_a * y_cur + map_c) >> 1
            m_nxt = m_cur + 1
            mask_nxt = mask_cur | (1 << t_idx)
        else:
            y_nxt = y_cur >> 1
            m_nxt = m_cur
            mask_nxt = mask_cur
        still_cone = in_cone and ((3 ** m_nxt) > (1 << (t_idx + 1)))
        cone_nxt = (t_idx + 1) if still_cone else cone_d
        return (y_nxt, m_nxt, mask_nxt, cone_nxt, still_cone)

    y_fin, _, mask_fin, cone_d, _ = reduce(_step, range(l_steps), (x0, 0, 0, 0, True))
    return (mask_fin, cone_d, y_fin)


class DualCarryZeroRunHazardHypothesis(Hypothesis):
    """Falsified dual-automaton ansatz: claims `a=3, c>0` strict-ballot orbits forbid top zero-trit runs >= L//4."""

    @property
    def name(self) -> str:
        return "DualCarryZeroRunHazardHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        if orbit.map.a != 3 or orbit.map.c <= 0 or orbit.horizon < 63 or not orbit.in_strict_ballot:
            return False
        mask_w = _word_bits_to_mask(orbit.word.as_tuple[: orbit.horizon])
        auto = dual_three_adic_carry_automaton_bits(mask_w, orbit.horizon, c_val=orbit.map.c)
        return int(auto["top_zero_trits"]) >= max(2, orbit.horizon // 4)


def full_mhi_b_rational_halo_deflation_audit(
    max_bits: int = 16,
    alpha: float = 0.25,
    beta: float = 0.12,
    gamma: float = 0.18,
    delta: float = 0.10,
) -> Dict[str, object]:
    """Audit 1: Full `m_hi = B` halo deflation, high-B 2/3-term spikes, & D-step global L4 barrier."""
    top_b = max(12, min(16, max_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)
    b_list = tuple(range(8, top_b + 1, 2))

    def _eval_b(b_len: int) -> Dict[str, object]:
        halo_trunc = build_rational_unwrapping_halo(b_len, alpha, beta, gamma)
        halo_full = build_rational_unwrapping_halo(b_len, alpha, beta, gamma, max_m=b_len)
        n_bits = int(halo_full["n_bits"])
        mask_n = int(halo_full["mask_n"])
        base_res = halo_full["base_residues_mod_n"]

        # Verify exact twin invariance when n_bits < b_len.
        if n_bits < b_len:
            shift_n = 1 << (b_len - 1)
            twin_viols = sum(
                1
                for r_val in range(1, 1 << b_len, 2)
                if (((r_val & mask_n) in base_res) != (((r_val + shift_n) & mask_n) in base_res))
            )
        else:
            twin_viols = 0

        # Verify n = 2 Ridout disjointness (`wrap_delta == 0` for B >= 12) for m_hi = B.
        k_win_d = max(2, int(math.floor(delta * float(b_len))) + 1)
        pow3_full = tuple(3 ** m for m in range(0, b_len + 1))
        a_max = int(halo_full["a_max"])
        b_max = int(halo_full["b_max"])
        wrap_delta = sum(
            1
            for r_val in range(1, 1 << k_win_d, 2)
            if ((r_val & mask_n) in base_res) and not is_exact_cramer_hit(r_val, a_max, b_max, pow3_full)
        )

        prof_trunc = off_halo_moment_profile(mu_tbl[b_len], b_len, halo_trunc, top_k=3)
        prof_full = off_halo_moment_profile(mu_tbl[b_len], b_len, halo_full, top_k=3)
        k_win_q = max(2, b_len // 4)
        split_full = signed_mellin_halo_bulk_split(mu_tbl[b_len], b_len, k_win_q, halo_full)

        top_spikes = prof_full["top_bulk_spikes"]
        top_r = int(top_spikes[0]["r"]) if top_spikes else 1
        top_amp = float(top_spikes[0]["amp"]) if top_spikes else 0.0
        s4_diff_trunc = float(prof_trunc["s4_diff_bulk"])
        s4_diff_full = float(prof_full["s4_diff_bulk"])
        return {
            "B": b_len,
            "k_d": k_win_d,
            "k_q": k_win_q,
            "twin_viols": twin_viols,
            "wrap_delta": wrap_delta,
            "wrap_delta_viol": 1 if (b_len >= 12 and wrap_delta > 0) else 0,
            "fft_err": float(prof_full["s4_diff_bulk_fft_err"]),
            "recon_err": float(split_full["recon_err"]),
            "halo_dens_full": round(float(halo_full["halo_density"]), 5),
            "s4_diff_trunc": float(f"{s4_diff_trunc:.5e}"),
            "s4_diff_full": float(f"{s4_diff_full:.5e}"),
            "deflation_ratio": round((s4_diff_full / s4_diff_trunc) if s4_diff_trunc > 0.0 else 0.0, 5),
            "linf_bulk_full": float(f"{float(prof_full['linf_bulk']):.5e}"),
            "top_bulk_r": top_r,
            "top_bulk_amp": float(f"{top_amp:.5e}"),
            "phys_cs_bulk": float(f"{float(split_full['phys_cs_bulk']):.5e}"),
            "main_all": float(f"{float(split_full['main_all']):.5e}"),
            "phys_cs_over_main": round(
                float(split_full["phys_cs_bulk"]) / max(1e-300, float(split_full["main_all"])),
                3,
            ),
        }

    b_rows = tuple(map(_eval_b, b_list))
    twin_viols = sum(int(r["twin_viols"]) for r in b_rows)
    wrap_delta_viols = sum(int(r["wrap_delta_viol"]) for r in b_rows)
    fft_viols = sum(1 for r in b_rows if float(r["fft_err"]) > 1e-9 or float(r["recon_err"]) > 1e-9)

    # High-B spot probe (B = 24, 32, 48, 64, 96, 128) comparing m_hi+1, 3^(B+1), big a*3^m, & 3-term 3-power sum.
    def _spot_b(b_len: int) -> Dict[str, object]:
        mod_b = 1 << b_len
        mh = int(math.floor(float(b_len) * LOG2_DIV_LOG3))
        r_mhp1 = pow(3, mh + 1, mod_b)
        r_3bp1 = pow(3, b_len + 1, mod_b)
        a_big = (int(math.floor(2.0 ** (0.30 * float(b_len)))) | 1)
        m_a = int(round(0.35 * float(b_len)))
        r_big_a = (a_big * pow(3, m_a, mod_b)) % mod_b
        r_3term = (
            pow(3, mh, mod_b)
            + pow(3, max(0, mh - 2), mod_b)
            + pow(3, max(0, mh - 4), mod_b)
        ) % mod_b
        return {
            "B": b_len,
            "v_mhp1": float(f"{abs(exact_mu_single_r(b_len, r_mhp1, p_val=_P_TILT)):.3e}"),
            "v_3bp1": float(f"{abs(exact_mu_single_r(b_len, r_3bp1, p_val=_P_TILT)):.3e}"),
            "v_big_a": float(f"{abs(exact_mu_single_r(b_len, r_big_a, p_val=_P_TILT)):.3e}"),
            "v_3term": float(f"{abs(exact_mu_single_r(b_len, r_3term, p_val=_P_TILT)):.3e}"),
        }

    spot_rows = tuple(map(_spot_b, (24, 32, 48, 64, 96, 128)))

    # Universal D-step global L4 twin-parallelogram barrier: Mult_{L4}(D) = sum_s |mu_D(s)|^4 > 1.
    mu_d_tbl = exact_mu_table(8, p_val=_P_TILT)

    def _d_l4_row(d_val: int) -> Dict[str, object]:
        mult_l4 = sum(abs(v) ** 4 for v in mu_d_tbl[d_val])
        s4_b8 = sum(abs(mu_tbl[8][r]) ** 4 for r in range(1, 256, 2))
        s4_bd = sum(abs(mu_tbl[8 + d_val][r]) ** 4 for r in range(1, 1 << (8 + d_val), 2)) if (8 + d_val) <= top_b else 0.0
        obs_ratio = (s4_bd / s4_b8) if s4_bd > 0.0 and s4_b8 > 0.0 else 0.0
        return {
            "D": d_val,
            "mult_l4": round(mult_l4, 6),
            "excess": float(f"{(mult_l4 - 1.0):.4e}"),
            "obs_b8_ratio": round(obs_ratio, 6),
            "viol": 1 if (mult_l4 <= 1.0 or (obs_ratio > mult_l4 + 1e-9)) else 0,
        }

    d_l4_rows = tuple(map(_d_l4_row, (1, 2, 3, 4, 6, 8)))
    d_step_l4_barrier_viols = sum(int(r["viol"]) for r in d_l4_rows)

    last_row = b_rows[-1]
    prev_row = b_rows[-2] if len(b_rows) >= 2 else last_row
    s4_diff_full_monotone_decay = float(last_row["s4_diff_full"]) < 0.25 * float(prev_row["s4_diff_full"])
    phys_cs_diverges = float(last_row["phys_cs_over_main"]) > 1.0
    exact_viols = twin_viols + wrap_delta_viols + fft_viols + d_step_l4_barrier_viols

    return {
        "b_rows": b_rows,
        "spot_rows": spot_rows,
        "d_l4_rows": d_l4_rows,
        "twin_viols": twin_viols,
        "wrap_delta_viols": wrap_delta_viols,
        "fft_viols": fft_viols,
        "d_step_l4_barrier_viols": d_step_l4_barrier_viols,
        "exact_viols": exact_viols,
        "last_s4_diff_full": float(last_row["s4_diff_full"]),
        "last_deflation_ratio": float(last_row["deflation_ratio"]),
        "last_phys_cs_over_main": float(last_row["phys_cs_over_main"]),
        "last_v_3bp1_128": float(spot_rows[-1]["v_3bp1"]),
        "last_v_big_a_128": float(spot_rows[-1]["v_big_a"]),
        "s4_diff_full_monotone_decay": s4_diff_full_monotone_decay,
        "phys_cs_diverges": phys_cs_diverges,
    }


def off_diagonal_gap_and_gauss_sum_cross_spectrum_audit(
    max_bits: int = 16,
    max_delta: int = 4,
) -> Dict[str, object]:
    """Audit 2: `#593` off-diagonal gap split, `X_{M,delta}` twin recurrence, & Gauss-sum top-shell reconstruction."""
    top_b = max(10, min(16, max_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)
    cross_tbl = shifted_cross_spectrum_table(mu_tbl, max_delta=max_delta, p_val=_P_TILT)
    cross_twin_viols = sum(int(row["twin_viols"]) for row in cross_tbl.values())

    def _cross_b_row(b_len: int) -> Dict[str, object]:
        r0 = cross_tbl[(b_len, 0)]
        r1 = cross_tbl[(b_len, 1)]
        r2 = cross_tbl[(b_len, 2)]
        r_last = cross_tbl[(b_len, max_delta)]
        return {
            "B": b_len,
            "l2_d0": float(f"{r0['l2_sq_mean']:.4e}"),
            "l2_d1": float(f"{r1['l2_sq_mean']:.4e}"),
            "l2_d2": float(f"{r2['l2_sq_mean']:.4e}"),
            "l2_d_last": float(f"{r_last['l2_sq_mean']:.4e}"),
            "d1_over_d0": round(r1["l2_sq_mean"] / max(1e-300, r0["l2_sq_mean"]), 5),
            "linf_d0": round(r0["linf"], 5),
            "linf_d1": round(r1["linf"], 5),
        }

    cross_b_list = tuple(b for b in (8, 10, 12, 14, 16) if b <= top_b)
    cross_rows = tuple(map(_cross_b_row, cross_b_list))

    # Gauss-sum modulus theorem |tau(conj(chi_a), +-1, 2^B)| == 2^(B/2) for odd a and 0 for even a.
    def _chk_gauss_mod(b_len: int) -> Tuple[int, float]:
        target_amp = math.sqrt(float(1 << b_len))
        t_ep = two_adic_gauss_sum_table(b_len, sign=1, even_char=True)
        t_op = two_adic_gauss_sum_table(b_len, sign=1, even_char=False)
        t_om = two_adic_gauss_sum_table(b_len, sign=-1, even_char=False)
        n_ord = len(t_ep)

        def _err_a(a_idx: int) -> float:
            exp_val = target_amp if (a_idx & 1) == 1 else 0.0
            return max(
                abs(abs(t_ep[a_idx]) - exp_val),
                abs(abs(t_op[a_idx]) - exp_val),
                abs(abs(t_om[a_idx]) - exp_val),
            )

        errs = tuple(map(_err_a, range(n_ord)))
        m_err = max(errs)
        viols = sum(1 for e in errs if e > 1e-8)
        return (viols, m_err)

    gmod_res = tuple(map(_chk_gauss_mod, tuple(b for b in (6, 8, 10, 12, 14, 16) if b <= top_b)))
    gauss_mod_viols = sum(r[0] for r in gmod_res)
    gauss_mod_max_err = max((r[1] for r in gmod_res), default=0.0)

    # Exact Gauss-sum top-shell reconstruction for B in (6, 8, 10) from X_{B-1, 1}.
    def _chk_gauss_recon(b_len: int) -> Dict[str, object]:
        mod_b = 1 << b_len
        n_ord = 1 << (b_len - 2)
        n_prev = 1 << (b_len - 3)
        mask_prev = (1 << (b_len - 1)) - 1
        inv3_b = pow(3, -1, mod_b)
        inv3_p = pow(3, -1, 1 << (b_len - 1))
        reps_b, _ = dlog_shell_reps(b_len)
        reps_p, _ = dlog_shell_reps(b_len - 1)
        mu_b = mu_tbl[b_len]
        mu_prev = mu_tbl[b_len - 1]
        q0_val = _Q0_PROB

        f_sq = tuple(complex(abs(mu_b[r]) ** 2, 0.0) for r in reps_b)
        e_hat_b = radix2_fft(f_sq)

        # g(3^k) = conj(X_{B-1, 1}(3 * 3^k mod 2^{B-1})) = conj(mu_{B-1}(3^{k+1})) * mu_{B-1}(3^k).
        def _g_at_k(k_idx: int) -> complex:
            r_k = reps_p[k_idx]
            r_k1 = (3 * r_k) & mask_prev
            return complex(mu_prev[r_k1]).conjugate() * complex(mu_prev[r_k])

        g_vals = tuple(map(_g_at_k, range(n_prev)))
        g_even = tuple(complex(v.real, 0.0) for v in g_vals)
        g_odd = tuple(complex(0.0, v.imag) for v in g_vals)
        inv_np = 1.0 / float(n_prev)
        g_even_c = tuple(x.conjugate() for x in g_even)
        g_odd_c = tuple(x.conjugate() for x in g_odd)
        c_even = tuple(v.conjugate() * inv_np for v in radix2_fft(g_even_c))
        c_odd = tuple(v.conjugate() * inv_np for v in radix2_fft(g_odd_c))

        tau_e_neg = two_adic_gauss_sum_table(b_len, sign=-1, even_char=True)
        tau_o_neg = two_adic_gauss_sum_table(b_len, sign=-1, even_char=False)
        ang_step = -2j * math.pi / float(n_ord)
        scale_pq = _P_TILT * q0_val

        def _calc_i(a_idx: int) -> complex:
            conv_sum = sum(
                c_even[b_idx] * tau_e_neg[(a_idx - 2 * b_idx) % n_ord]
                + c_odd[b_idx] * tau_o_neg[(a_idx - 2 * b_idx) % n_ord]
                for b_idx in range(n_prev)
            )
            return scale_pq * cmath.exp(ang_step * float(a_idx)) * conv_sum

        odd_as = tuple(range(1, n_ord, 2))
        i_vals = {a_idx: _calc_i(a_idx) for a_idx in odd_as}

        def _err_rec(a_idx: int) -> float:
            rec = 0.5 * (i_vals[a_idx].conjugate() + i_vals[(n_ord - a_idx) % n_ord])
            return abs(e_hat_b[a_idx] - rec)

        errs = tuple(map(_err_rec, odd_as))
        return {
            "B": b_len,
            "max_err": float(f"{max(errs):.3e}"),
            "viols": sum(1 for e in errs if e > 1e-8),
        }

    grecon_rows = tuple(map(_chk_gauss_recon, tuple(b for b in (6, 8, 10) if b <= top_b)))
    gauss_recon_viols = sum(int(r["viols"]) for r in grecon_rows)

    # Gap(B, k, d) decomposition + top-shell signed cancellation |delta_top| / CS_top.
    def _gap_row(b_len: int) -> Dict[str, object]:
        k_win = max(2, b_len // 4)
        d_steps = max(2, min(4, b_len // 4))
        sp = d_step_window_transfer_split(mu_tbl, b_len, d_steps, k_win, p_val=_P_TILT)
        # Compute exact top-shell signed ratio via empty-halo mask at B.
        reps_b, dlog_b = dlog_shell_reps(b_len)
        n_ord = 1 << (b_len - 2)
        f_sq = tuple(complex(abs(mu_tbl[b_len][r]) ** 2, 0.0) for r in reps_b)
        e_hat = radix2_fft(f_sq)

        def _mark(buf: list, r_val: int) -> list:
            buf[dlog_b[r_val]] += 1.0 + 0.0j
            return buf

        c_hat = radix2_fft(reduce(_mark, range(1, 1 << k_win, 2), [0.0j] * n_ord))
        odd_u = range(1, n_ord, 2)
        inv_n = 1.0 / float(n_ord)
        delta_top = sum((e_hat[u] * c_hat[u].conjugate()).real for u in odd_u) * inv_n
        cs_top = math.sqrt(
            sum(abs(e_hat[u]) ** 2 for u in odd_u) * sum(abs(c_hat[u]) ** 2 for u in odd_u)
        ) * inv_n
        gap_tot = float(sp["gap_total"])
        gap_eq = float(sp["gap_eq_weight"])
        return {
            "B": b_len,
            "k": k_win,
            "d": d_steps,
            "coset_id_err": float(sp["coset_id_err"]),
            "true_win": float(f"{float(sp['true_win_l2']):.5e}"),
            "coset_diag": float(f"{float(sp['coset_diag_l2']):.5e}"),
            "gap_total": float(f"{gap_tot:.4e}"),
            "gap_eq": float(f"{gap_eq:.4e}"),
            "gap_diff": float(f"{float(sp['gap_diff_weight']):.4e}"),
            "eq_share": round(gap_eq / gap_tot, 4) if abs(gap_tot) > 1e-18 else 0.0,
            "top_cxl_ratio": round(abs(delta_top) / max(1e-300, cs_top), 5),
        }

    gap_rows = tuple(map(_gap_row, cross_b_list))
    coset_id_viols = sum(1 for r in gap_rows if float(r["coset_id_err"]) > 1e-10)
    exact_viols = cross_twin_viols + gauss_mod_viols + gauss_recon_viols + coset_id_viols

    return {
        "cross_rows": cross_rows,
        "grecon_rows": grecon_rows,
        "gap_rows": gap_rows,
        "cross_twin_viols": cross_twin_viols,
        "gauss_mod_viols": gauss_mod_viols,
        "gauss_mod_max_err": float(f"{gauss_mod_max_err:.3e}"),
        "gauss_recon_viols": gauss_recon_viols,
        "coset_id_viols": coset_id_viols,
        "exact_viols": exact_viols,
        "last_d1_over_d0": float(cross_rows[-1]["d1_over_d0"]),
        "last_top_cxl_ratio": float(gap_rows[-1]["top_cxl_ratio"]),
        "last_gap_total": float(gap_rows[-1]["gap_total"]),
    }


def multi_step_d_block_complex_window_contraction_audit(
    max_bits: int = 16,
) -> Dict[str, object]:
    """Audit 3: Multi-step D-block complex transfer on `I_k`, cancellation ratio, & teleported intervals."""
    top_b = max(10, min(16, max_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)
    b_list = tuple(b for b in (10, 12, 14, 16) if b <= top_b)

    def _eval_bd(pair: Tuple[int, int]) -> Dict[str, object]:
        b_len, d_steps = pair
        k_quart = max(4, b_len // 4)
        k_half = b_len // 2
        sp_q = d_step_window_transfer_split(mu_tbl, b_len, d_steps, k_quart, p_val=_P_TILT)
        sp_h = d_step_window_transfer_split(mu_tbl, b_len, d_steps, k_half, p_val=_P_TILT)

        # v_3(r) partition on `I_{k_half}` comparing W_B vs W_{B-D}.
        mod_b = 1 << b_len
        mask_rem = (1 << (b_len - d_steps)) - 1
        mu_b = mu_tbl[b_len]
        mu_rem = mu_tbl[b_len - d_steps]
        odd_h = tuple(range(1, 1 << k_half, 2))
        w_v0_b = sum(abs(mu_b[r]) ** 2 for r in odd_h if v3(r) == 0)
        w_v1_b = sum(abs(mu_b[r]) ** 2 for r in odd_h if v3(r) == 1)
        w_v2_b = sum(abs(mu_b[r]) ** 2 for r in odd_h if v3(r) >= 2)
        w_v2_rem = sum(abs(mu_rem[r & mask_rem]) ** 2 for r in odd_h if v3(r) >= 2)
        v2_step_ratio = (w_v2_b / w_v2_rem) if w_v2_rem > 0.0 else 0.0

        tele_q = tuple(round(float(x), 4) for x in sp_q["teleported_ratios"])
        tele_h = tuple(round(float(x), 4) for x in sp_h["teleported_ratios"])
        return {
            "B": b_len,
            "D": d_steps,
            "k_q": k_quart,
            "k_h": k_half,
            "recon_err": max(float(sp_q["recon_err"]), float(sp_h["recon_err"])),
            "true_q": float(f"{float(sp_q['true_win_l2']):.4e}"),
            "cxl_q": round(float(sp_q["cancel_ratio"]), 5),
            "max_tele_q": max(tele_q[1:]) if len(tele_q) > 1 else 1.0,
            "true_h": float(f"{float(sp_h['true_win_l2']):.4e}"),
            "cxl_h": round(float(sp_h["cancel_ratio"]), 5),
            "max_tele_h": max(tele_h[1:]) if len(tele_h) > 1 else 1.0,
            "v2_step_ratio": round(v2_step_ratio, 5),
            "v2_share_h": round((w_v2_b / max(1e-300, w_v0_b + w_v1_b + w_v2_b)), 5),
            "tele_q_tuple": tele_q,
        }

    pairs = tuple(
        pair
        for pair in product(b_list, (1, 2, 3, 4, 6))
        if (pair[0] - pair[1]) >= 4 and (pair[0] == b_list[-1] or pair[1] in (2, 4))
    )
    rows = tuple(map(_eval_bd, pairs))
    recon_viols = sum(1 for r in rows if float(r["recon_err"]) > 1e-10)
    last_d4 = next((r for r in rows if r["B"] == top_b and r["D"] == 4), rows[-1])
    min_cxl_h = min(float(r["cxl_h"]) for r in rows)
    max_tele_q_all = max(float(r["max_tele_q"]) for r in rows)

    return {
        "rows": rows,
        "recon_viols": recon_viols,
        "min_cxl_h": min_cxl_h,
        "max_tele_q_all": max_tele_q_all,
        "last_d4_cxl_q": float(last_d4["cxl_q"]),
        "last_d4_cxl_h": float(last_d4["cxl_h"]),
        "last_d4_max_tele_q": float(last_d4["max_tele_q"]),
        "last_d4_v2_ratio": float(last_d4["v2_step_ratio"]),
    }


def dual_three_adic_parity_carry_automaton_and_foil_gate_audit(
    max_auto_bits: int = 14,
) -> Dict[str, object]:
    """Audit 4: `#564` dual carry automaton reconstruction, `3x-1` complement law, hazard scaling, & 24-FoilGate."""
    # 1. Exhaustive algebraic reconstruction & 3x-1 complement checks for L = 6, 8.
    def _chk_exhaustive(l_val: int) -> Tuple[int, int]:
        mod_2l = 1 << l_val

        def _chk_w(w_mask: int) -> Tuple[int, int]:
            m_ones, wc = word_c_from_mask(l_val, w_mask)
            inv3m = pow(3, -m_ones, mod_2l)
            z_p = (-wc * inv3m) % mod_2l
            a_p = dual_three_adic_carry_automaton_bits(w_mask, l_val, c_val=1)
            r_viol = 0 if int(a_p["x0_recon"]) == z_p else 1
            if (w_mask & 1) == 1:
                a_m = dual_three_adic_carry_automaton_bits(w_mask, l_val, c_val=-1)
                ep = a_p["eps_bits"]
                em = a_m["eps_bits"]
                yp_m1_digs = base3_digits((int(a_p["y_final"]) - 1) % int(a_p["p3_m"]), int(a_p["m_ones"]))[::-1]
                zt_yp_m1 = sum(1 for _ in takewhile(lambda d: d == 0, yp_m1_digs))
                comp_ok = (
                    (ep[0] == 1 and em[0] == 1)
                    and all(em[idx] == 1 - ep[idx] for idx in range(1, l_val))
                    and (int(a_p["x0_recon"]) + int(a_m["x0_recon"]) == mod_2l)
                    and (int(a_p["y_final"]) + int(a_m["y_final"]) == int(a_p["p3_m"]))
                    and (zt_yp_m1 == int(a_m["top_two_trits"]))
                )
                c_viol = 0 if comp_ok else 1
            else:
                c_viol = 0
            return (r_viol, c_viol)

        res = tuple(map(_chk_w, range(mod_2l)))
        return (sum(r[0] for r in res), sum(r[1] for r in res))

    ex6, ex8 = _chk_exhaustive(6), _chk_exhaustive(8)
    auto_recon_viols = ex6[0] + ex8[0]
    complement_viols = ex6[1] + ex8[1]

    # 2. Post-horizon-B hazard & top-zero-trit scaling across B = 6..max_auto_bits at L = 2*B.
    top_ab = max(8, min(14, max_auto_bits))
    b_scan = tuple(range(6, top_ab + 1, 2))

    def _scan_map_shell(b_len: int, map_a: int, map_c: int, k_shell: int = 1) -> Dict[str, object]:
        l_full = 2 * b_len
        lo = k_shell * (1 << b_len)
        hi = (k_shell + 1) * (1 << b_len)
        seeds = tuple(range(lo + 1, hi, 2))

        def _eval_seed(acc: Tuple[list, int, int, int], x0: int) -> Tuple[list, int, int, int]:
            t_cnts, surv_2b, zt_sum, m_sum = acc
            mask_w, cone_d, y_fin = _shortcut_step_mask_and_cone(x0, l_full, map_a, map_c)
            if cone_d >= b_len:
                t_max = min(cone_d, l_full)
                # Track cumulative survivor counts at horizons t = B..2B.
                def _bump(t_idx: int) -> int:
                    t_cnts[t_idx - b_len] += 1
                    return 0

                sum(map(_bump, range(b_len, t_max + 1)))
                if cone_d >= l_full:
                    auto = dual_three_adic_carry_automaton_bits(mask_w, l_full, c_val=map_c)
                    recon_bad = 1 if (int(auto["x0_recon"]) != x0 or int(auto["y_final"]) != y_fin) else 0
                    surv_2b_nxt = surv_2b + 1 + (0 if recon_bad == 0 else (1 << 20))
                    zt_sum_nxt = zt_sum + int(auto["top_zero_trits"])
                    m_sum_nxt = m_sum + int(auto["m_ones"])
                    return (t_cnts, surv_2b_nxt, zt_sum_nxt, m_sum_nxt)
            return (t_cnts, surv_2b, zt_sum, m_sum)

        init_cnts = [0] * (b_len + 1)
        t_cnts, surv_raw, zt_sum, m_sum = reduce(_eval_seed, seeds, (init_cnts, 0, 0, 0))
        shell_viols = surv_raw >> 20
        surv_2b = surv_raw & ((1 << 20) - 1)
        hazards = tuple(
            float(t_cnts[idx + 1]) / float(t_cnts[idx]) if t_cnts[idx] > 0 else 0.0
            for idx in range(b_len)
        )
        mean_haz = sum(hazards) / float(len(hazards)) if hazards else 0.0
        mean_zt_frac = (float(zt_sum) / float(m_sum)) if m_sum > 0 else 0.0
        return {
            "surv_b": t_cnts[0],
            "surv_2b": surv_2b,
            "mean_haz": mean_haz,
            "mean_zt_frac": mean_zt_frac,
            "shell_viols": shell_viols,
        }

    def _b_haz_row(b_len: int) -> Dict[str, object]:
        r_p = _scan_map_shell(b_len, 3, 1, k_shell=1)
        r_m = _scan_map_shell(b_len, 3, -1, k_shell=1)
        r_5 = _scan_map_shell(b_len, 3, 5, k_shell=1)
        r_f3 = _scan_map_shell(b_len, 3, 1, k_shell=3)
        haz_gap = abs(float(r_p["mean_haz"]) - float(r_m["mean_haz"]))
        return {
            "B": b_len,
            "s2b_plus": r_p["surv_2b"],
            "s2b_minus": r_m["surv_2b"],
            "s2b_3x5": r_5["surv_2b"],
            "s2b_f3": r_f3["surv_2b"],
            "haz_plus": round(float(r_p["mean_haz"]), 5),
            "haz_minus": round(float(r_m["mean_haz"]), 5),
            "haz_3x5": round(float(r_5["mean_haz"]), 5),
            "haz_f3": round(float(r_f3["mean_haz"]), 5),
            "haz_gap": float(f"{haz_gap:.4e}"),
            "zt_frac_plus": round(float(r_p["mean_zt_frac"]), 4),
            "zt_frac_3x5": round(float(r_5["mean_zt_frac"]), 4),
            "viols": int(r_p["shell_viols"]) + int(r_m["shell_viols"]) + int(r_5["shell_viols"]) + int(r_f3["shell_viols"]),
        }

    haz_rows = tuple(map(_b_haz_row, b_scan))
    shell_auto_viols = sum(int(r["viols"]) for r in haz_rows)

    # 3. Screen DualCarryZeroRunHazardHypothesis on 24-case extended FoilGate.
    gate24 = build_extended_24_foil_gate()
    hyp = DualCarryZeroRunHazardHypothesis()
    rep_haz: FoilReport = gate24.screen(hyp)
    foil2_ok, _ = foil2_continuation_separation()

    exact_viols = auto_recon_viols + complement_viols + shell_auto_viols
    haz_collapsed_o_2b = (len(haz_rows) >= 2) and (float(haz_rows[-1]["haz_gap"]) < float(haz_rows[0]["haz_gap"]))

    return {
        "auto_recon_viols": auto_recon_viols,
        "complement_viols": complement_viols,
        "shell_auto_viols": shell_auto_viols,
        "exact_viols": exact_viols,
        "haz_rows": haz_rows,
        "foil_gate_24_verdict": rep_haz.verdict.value,
        "foil_gate_24_killed_by": rep_haz.killed_by,
        "foil_gate_24_killed_count": len(rep_haz.killed_by),
        "last_haz_gap": float(haz_rows[-1]["haz_gap"]),
        "haz_collapsed_o_2b": haz_collapsed_o_2b,
        "foil2_separated": foil2_ok,
    }


@dataclass(frozen=True)
class FullHaloGaussAutomatonConfig:
    """Configuration for FullHaloGaussAutomatonProbe."""

    max_bits: int = 16
    max_auto_bits: int = 14
    max_delta: int = 4
    seed: int = 42


class FullHaloGaussAutomatonProbe(BarrierSprintProbe):
    """Zero-Lean falsification sprint for full m_hi=B halo, Gauss-sum cross-spectrum, D-step window, & 3-adic automaton."""

    @property
    def name(self) -> str:
        return "FullHaloGaussAutomatonProbe"

    def run(self, config: Optional[FullHaloGaussAutomatonConfig] = None) -> ProbeResult:
        cfg = config if config is not None else FullHaloGaussAutomatonConfig()
        a1 = full_mhi_b_rational_halo_deflation_audit(max_bits=cfg.max_bits)
        a2 = off_diagonal_gap_and_gauss_sum_cross_spectrum_audit(max_bits=cfg.max_bits, max_delta=cfg.max_delta)
        a3 = multi_step_d_block_complex_window_contraction_audit(max_bits=cfg.max_bits)
        a4 = dual_three_adic_parity_carry_automaton_and_foil_gate_audit(max_auto_bits=cfg.max_auto_bits)

        exact_viols = (
            int(a1["exact_viols"])
            + int(a2["exact_viols"])
            + int(a3["recon_viols"])
            + int(a4["exact_viols"])
        )
        foil2_sep = bool(a4["foil2_separated"])

        # Promotion Gate: require exact_viols == 0 and a non-collapsed closure without DE-0217..DE-0225 barriers.
        full_halo_closed = bool(a1["s4_diff_full_monotone_decay"]) and not bool(a1["phys_cs_diverges"])
        off_diag_or_dstep_closed = (float(a3["last_d4_cxl_h"]) < 0.05) and (float(a2["last_top_cxl_ratio"]) < 0.01)
        automaton_closed = (str(a4["foil_gate_24_verdict"]) == "PASSED") and not bool(a4["haz_collapsed_o_2b"])

        passed_gate = (exact_viols == 0) and foil2_sep and (full_halo_closed or off_diag_or_dstep_closed or automaton_closed)
        verdict = Verdict.PASSED if passed_gate else Verdict.KILLED
        mode = (
            "full_halo_gauss_window_or_automaton_cleared_front_i_ii"
            if passed_gate
            else "de0226_dstep_l4_off_diag_gauss_and_automaton_o2b_barrier"
        )
        last_haz = a4["haz_rows"][-1]
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=mode,
            seed=cfg.seed,
            metrics={
                "exact_viols": exact_viols,
                "a1_twin_viols": a1["twin_viols"],
                "a1_wrap_viols": a1["wrap_delta_viols"],
                "a1_dl4_viols": a1["d_step_l4_barrier_viols"],
                "a2_cross_twin_viols": a2["cross_twin_viols"],
                "a2_gauss_mod_viols": a2["gauss_mod_viols"],
                "a2_gauss_recon_viols": a2["gauss_recon_viols"],
                "a2_coset_id_viols": a2["coset_id_viols"],
                "a3_recon_viols": a3["recon_viols"],
                "a4_auto_recon_viols": a4["auto_recon_viols"],
                "a4_comp_viols": a4["complement_viols"],
                "a4_shell_viols": a4["shell_auto_viols"],
                "last_s4_diff_full": a1["last_s4_diff_full"],
                "last_deflation_ratio": a1["last_deflation_ratio"],
                "last_phys_cs_over_main": a1["last_phys_cs_over_main"],
                "last_v_3bp1_128": a1["last_v_3bp1_128"],
                "last_v_big_a_128": a1["last_v_big_a_128"],
                "last_d1_over_d0": a2["last_d1_over_d0"],
                "last_top_cxl_ratio": a2["last_top_cxl_ratio"],
                "last_gap_total": a2["last_gap_total"],
                "last_d4_cxl_q": a3["last_d4_cxl_q"],
                "last_d4_cxl_h": a3["last_d4_cxl_h"],
                "last_d4_max_tele_q": a3["last_d4_max_tele_q"],
                "last_d4_v2_ratio": a3["last_d4_v2_ratio"],
                "last_haz_gap": a4["last_haz_gap"],
                "last_s2b_plus": last_haz["s2b_plus"],
                "last_s2b_minus": last_haz["s2b_minus"],
                "foil_gate_24_verdict": a4["foil_gate_24_verdict"],
                "foil_gate_24_killed_count": a4["foil_gate_24_killed_count"],
                "foil2_separated": foil2_sep,
                "audit1": a1,
                "audit2": a2,
                "audit3": a3,
                "audit4": a4,
            },
            witnesses=(
                {
                    "summary": (
                        f"{mode} (exact_viols={exact_viols}, s4_full={a1['last_s4_diff_full']}, "
                        f"phys_cs/main={a1['last_phys_cs_over_main']}x, d1/d0={a2['last_d1_over_d0']}, "
                        f"d4_cxl_h={a3['last_d4_cxl_h']}, tele_q={a3['last_d4_max_tele_q']}, "
                        f"haz_gap={a4['last_haz_gap']}, foil24={a4['foil_gate_24_verdict']})"
                    )
                },
            ),
        )


__all__ = [
    "DualCarryZeroRunHazardHypothesis",
    "FullHaloGaussAutomatonConfig",
    "FullHaloGaussAutomatonProbe",
    "dual_three_adic_parity_carry_automaton_and_foil_gate_audit",
    "full_mhi_b_rational_halo_deflation_audit",
    "multi_step_d_block_complex_window_contraction_audit",
    "off_diagonal_gap_and_gauss_sum_cross_spectrum_audit",
]

# APAF Bioinformatics | full_halo_gauss_automaton_sprint.py | Approved | 2026-12-19
