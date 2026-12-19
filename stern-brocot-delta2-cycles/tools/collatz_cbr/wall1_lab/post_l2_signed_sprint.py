"""Wall 1 Post-L2 Sign-Asymmetric & (x0, +1)-Coupled Falsification Sprint (DE-0219+)."""

from __future__ import annotations

import cmath
from collections import deque
from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, repeat, takewhile
import math
from typing import Dict, Sequence, Tuple

from .foil_gate import FoilGate, FoilReport, Hypothesis
from .fourier_2adic import (
    exact_mu_table,
    interval_fourier_coeff,
    linear_mellin_even_odd,
    match_odd_multiple_spike,
    radix2_fft,
)
from .grid2d import (
    CRAMER_TILT,
    LOG2_3,
    signed_mod,
    strict_ballot_words_exact,
)
from .models import Orbit, ShortcutMap, Verdict
from .orbit_census import horizon_b_state_pair
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe

_P_TILT = CRAMER_TILT.p
_Q0_PROB = 1.0 - _P_TILT
_RHO_ALL = (_P_TILT * _P_TILT) + (_Q0_PROB * _Q0_PROB)
_H2_INV_LOG2_3 = -_P_TILT * math.log2(_P_TILT) - _Q0_PROB * math.log2(_Q0_PROB)
_SQRT_CEILING_EXP = 0.5 * _H2_INV_LOG2_3


def _f_sq_and_dlog(mu_b: Sequence[complex], b_len: int) -> Tuple[Tuple[float, ...], Dict[int, int]]:
    """Return `(|mu_B(3^m mod 2^B)|^2, dlog_pm)` loop-free."""
    mod_b = 1 << b_len
    n_ord = 1 << (b_len - 2)
    mask_b = mod_b - 1

    def _step(acc: Tuple[list, Dict[int, int], int], m_idx: int) -> Tuple[list, Dict[int, int], int]:
        vals, dlog, r_cur = acc
        vals.append(abs(mu_b[r_cur]) ** 2)
        dlog[r_cur] = m_idx
        dlog[(mod_b - r_cur) & mask_b] = m_idx
        return (vals, dlog, (r_cur * 3) & mask_b)

    f_vals, dlog_pm, _ = reduce(_step, range(n_ord), ([], {}, 1))
    return (tuple(f_vals), dlog_pm)


def unsigned_l2_ceiling_and_halo_audit(
    max_bits: int = 16,
    max_ballot_bits: int = 14,
) -> Dict[str, object]:
    """Audit 1: DE-0219 unsigned sqrt ceiling, odd-multiple halo, Linear-Mellin contraction, & free-step zeros."""
    top_b = max(12, min(16, max_bits))
    top_ballot = max(8, min(14, max_ballot_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)

    # 1. Universal Unsigned-Fourier square-root ceiling & unsigned L1/main explosion at k/N = 0.50, 0.75.
    n_check_list = tuple(n_val for n_val in (12, 14, 16) if n_val <= top_b)

    def _eval_l1_case(n_len: int, k_bits: int) -> Dict[str, object]:
        mod_n = 1 << n_len
        b_shell = n_len - k_bits
        w_len = 1 << b_shell
        mu_n = mu_tbl[n_len]
        main_mass = float(w_len) / float(mod_n)

        def _acc_r(acc: Tuple[float, float, float], r_val: int) -> Tuple[float, float, float]:
            u_sum, p_err, n_err = acc
            hat_p = interval_fourier_coeff(mod_n, w_len, w_len, r_val)
            mu_r = mu_n[r_val]
            return (
                u_sum + abs(hat_p) * abs(mu_r),
                p_err + (hat_p * mu_r).real,
                n_err + (hat_p.conjugate() * mu_r).real,
            )

        u_l1, err_p, err_n = reduce(_acc_r, range(1, mod_n), (0.0, 0.0, 0.0))
        return {
            "N": n_len,
            "k": k_bits,
            "B": b_shell,
            "k_over_N": round(float(k_bits) / float(n_len), 4),
            "main": main_mass,
            "p_pos": main_mass + err_p,
            "p_neg": main_mass + err_n,
            "abs_err_pos": abs(err_p),
            "abs_err_neg": abs(err_n),
            "unsigned_l1": u_l1,
            "unsigned_l1_over_main": u_l1 / main_mass if main_mass > 0.0 else 0.0,
        }

    sqrt_rows_50 = tuple(_eval_l1_case(n_val, n_val // 2) for n_val in n_check_list)
    sqrt_rows_75 = tuple(_eval_l1_case(n_val, (3 * n_val) // 4) for n_val in n_check_list)
    max_blowup_75 = max(float(r["unsigned_l1_over_main"]) for r in sqrt_rows_75) if sqrt_rows_75 else 0.0

    # 2. DE-0219 Odd-multiple multiplicative halo & L1-Linf Holder failure on top shell (L = B - 2).
    def _eval_halo_b(b_len: int) -> Dict[str, object]:
        k_bits = b_len // 2
        mod_b = 1 << b_len
        n_ord = 1 << (b_len - 2)
        half = n_ord >> 1
        f_sq, dlog_pm = _f_sq_and_dlog(mu_tbl[b_len], b_len)
        e_hat = radix2_fft(tuple(complex(v, 0.0) for v in f_sq))
        ind_buf = [0.0] * n_ord

        def _fill_ind(buf: list, r_val: int) -> list:
            buf[dlog_pm[r_val]] += 1.0
            return buf

        ind_vec = reduce(_fill_ind, range(1, 1 << k_bits, 2), ind_buf)
        c_hat = radix2_fft(tuple(complex(v, 0.0) for v in ind_vec))
        odd_u = range(1, n_ord, 2)
        e_l1 = sum(abs(e_hat[u]) for u in odd_u) / float(n_ord)
        c_linf = max(abs(c_hat[u]) for u in odd_u)
        l1_linf = e_l1 * c_linf
        e2_odd = sum(abs(e_hat[u]) ** 2 for u in odd_u)
        c2_odd = sum(abs(c_hat[u]) ** 2 for u in odd_u)
        cs_val = math.sqrt(e2_odd * c2_odd) / float(n_ord)
        step = 1 << max(1, b_len - 2 - 4)
        exc = set(filter(lambda m_idx: (m_idx % step) <= b_len, range(n_ord)))
        s4_all = sum((f_sq[m] - f_sq[m + half]) ** 2 for m in range(half))
        rem_diffs = tuple(
            (abs(f_sq[m] - f_sq[m + half]), m, pow(3, m, mod_b), pow(3, m + half, mod_b))
            for m in filter(lambda m_i: m_i not in exc and (m_i + half) not in exc, range(half))
        )
        s4_rem = sum(item[0] * item[0] for item in rem_diffs)
        top_rem = max(rem_diffs, key=lambda item: item[0])
        spike_tag = match_odd_multiple_spike(top_rem[2], b_len) or match_odd_multiple_spike(top_rem[3], b_len)
        return {
            "B": b_len,
            "k": k_bits,
            "cs_val": cs_val,
            "l1_linf_val": l1_linf,
            "l1_linf_over_cs": l1_linf / cs_val if cs_val > 0.0 else 0.0,
            "excised_frac": float(len(exc)) / float(n_ord),
            "s4_all": s4_all,
            "s4_rem": s4_rem,
            "s4_rem_ratio": s4_rem / s4_all if s4_all > 0.0 else 0.0,
            "top_rem_diff": top_rem[0],
            "top_rem_m": top_rem[1],
            "top_rem_r": top_rem[2],
            "odd_mult_match": spike_tag,
        }

    halo_rows = tuple(_eval_halo_b(b_val) for b_val in n_check_list)
    min_l1_cs_ratio = min(float(r["l1_linf_over_cs"]) for r in halo_rows) if halo_rows else 0.0
    min_s4_rem_ratio = min(float(r["s4_rem_ratio"]) for r in halo_rows) if halo_rows else 0.0
    odd_halo_hits = sum(1 for r in halo_rows if r["odd_mult_match"] is not None)

    # 3. Linear-Mellin (1 - p) contraction & exact top-shell source energy (2p - 1)^2 p^2 rho^(B - 2).
    lin_mellin = tuple(linear_mellin_even_odd(mu_tbl[b_val], b_val) for b_val in range(top_b + 1))

    def _chk_contract(b_len: int) -> Tuple[float, float]:
        n_ord = 1 << (b_len - 2)
        ev_c, od_c = lin_mellin[b_len]
        ev_n, od_n = lin_mellin[b_len + 1]
        err_e = max(abs(ev_n[2 * u] - _Q0_PROB * ev_c[u]) for u in range(n_ord))
        err_o = max(abs(od_n[2 * u] - _Q0_PROB * od_c[u]) for u in range(n_ord))
        return (err_e, err_o)

    contract_errs = tuple(_chk_contract(b_val) for b_val in range(4, top_b))
    max_contract_err_even = max(x[0] for x in contract_errs) if contract_errs else 0.0
    max_contract_err_odd = max(x[1] for x in contract_errs) if contract_errs else 0.0

    def _chk_top_energy(b_len: int) -> float:
        n_ord = 1 << (b_len - 2)
        ev_c, od_c = lin_mellin[b_len]
        top_tot = sum((abs(ev_c[u]) ** 2) + (abs(od_c[u]) ** 2) for u in range(1, n_ord, 2))
        exact_top = ((2.0 * _P_TILT - 1.0) ** 2) * (_P_TILT ** 2) * (_RHO_ALL ** (b_len - 2))
        return abs(top_tot - exact_top)

    max_top_energy_err = max(_chk_top_energy(b_val) for b_val in range(6, top_b + 1, 2))

    # 4. Strict-ballot odd-support S4_diff == 0 & free-step odd-shell annihilation (B = 14, ...).
    ballot_bits = tuple(b_val for b_val in (8, 10, 12, 14) if b_val <= top_ballot)

    def _eval_ballot_spec(b_len: int) -> Dict[str, object]:
        words = strict_ballot_words_exact(b_len)
        mod_b = 1 << b_len
        n_ord = 1 << (b_len - 2)
        half = n_ord >> 1
        cnt_buf = [0.0] * mod_b
        inv_n = 1.0 / float(len(words))

        def _add_z(buf: list, item: Tuple[int, int, int]) -> list:
            buf[item[2]] += inv_n
            return buf

        prob_vec = reduce(_add_z, words, cnt_buf)
        fft_c = radix2_fft(tuple(complex(v, 0.0) for v in prob_vec))
        f_sq, _ = _f_sq_and_dlog(fft_c, b_len)
        s2_odd = sum(f_sq) / float(n_ord)
        s4_diff = sum((f_sq[m] - f_sq[m + half]) ** 2 for m in range(half))
        is_free_step = int(math.floor(float(b_len) / LOG2_3)) == int(math.floor(float(b_len - 1) / LOG2_3))
        odd_z_only = sum(1 for item in words if (item[2] & 1) == 0) == 0
        return {
            "B": b_len,
            "ballot_count": len(words),
            "odd_z_only": odd_z_only,
            "is_free_step": is_free_step,
            "s2_odd": s2_odd,
            "s4_diff": s4_diff,
        }

    ballot_spec_rows = tuple(_eval_ballot_spec(b_val) for b_val in ballot_bits)
    max_ballot_s4_diff = max(float(r["s4_diff"]) for r in ballot_spec_rows) if ballot_spec_rows else 0.0
    free_step_rows = tuple(filter(lambda r: bool(r["is_free_step"]), ballot_spec_rows))
    max_free_step_s2_odd = max(float(r["s2_odd"]) for r in free_step_rows) if free_step_rows else 0.0
    all_odd_z_viols = sum(0 if r["odd_z_only"] else 1 for r in ballot_spec_rows)

    return {
        "sqrt_ceiling_exp": _SQRT_CEILING_EXP,
        "l_crit_over_b": 1.0 / (1.0 - _SQRT_CEILING_EXP),
        "sqrt_rows_50": sqrt_rows_50,
        "sqrt_rows_75": sqrt_rows_75,
        "max_blowup_75": max_blowup_75,
        "halo_rows": halo_rows,
        "min_l1_cs_ratio": min_l1_cs_ratio,
        "min_s4_rem_ratio": min_s4_rem_ratio,
        "odd_halo_hits": odd_halo_hits,
        "max_contract_err_even": max_contract_err_even,
        "max_contract_err_odd": max_contract_err_odd,
        "max_top_energy_err": max_top_energy_err,
        "ballot_spec_rows": ballot_spec_rows,
        "max_ballot_s4_diff": max_ballot_s4_diff,
        "max_free_step_s2_odd": max_free_step_s2_odd,
        "all_odd_z_viols": all_odd_z_viols,
    }


def _adjoint_step_phi(phi_cur: Tuple[complex, ...]) -> Tuple[complex, ...]:
    """Exact 1-step frequency-space adjoint T^* from `Z/2^N Z` to `Z/2^(N-1) Z` loop-free."""
    n_len = len(phi_cur)
    half = n_len >> 1
    mask_n = n_len - 1
    two_pi_over = -2j * math.pi / float(n_len)

    def _eval_s(s_val: int) -> complex:
        r3 = (3 * s_val) & mask_n
        r3_tw = (r3 + half) & mask_n
        ev_part = _Q0_PROB * (phi_cur[s_val] + phi_cur[s_val + half])
        od_part = _P_TILT * cmath.exp(two_pi_over * float(s_val)) * (phi_cur[r3] - phi_cur[r3_tw])
        return ev_part + od_part

    return tuple(map(_eval_s, range(half)))


def signed_linear_window_and_twin_reflection_audit(
    max_bits: int = 16,
    max_ballot_bits: int = 14,
) -> Dict[str, object]:
    """Audit 2: Signed even/odd Mellin window split, twin reflection identity, & T^* adjoint L1 growth."""
    top_b = max(12, min(16, max_bits))
    top_ballot = max(8, min(14, max_ballot_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)

    # 1. Signed linear window split into even (sign-blind) vs odd (sign-asymmetric) components.
    n_k_pairs = tuple(
        item
        for item in ((12, 6), (12, 9), (14, 7), (14, 10), (16, 8), (16, 12))
        if item[0] <= top_b
    )

    def _eval_signed_pair(pair: Tuple[int, int]) -> Dict[str, object]:
        n_len, k_bits = pair
        mod_n = 1 << n_len
        b_shell = n_len - k_bits
        w_len = 1 << b_shell
        mu_n = mu_tbl[n_len]
        main_mass = float(w_len) / float(mod_n)

        def _acc_comp(acc: Tuple[float, float, float, float], r_val: int) -> Tuple[float, float, float, float]:
            sym_sum, asym_sum, odd_r_asym, u_l1 = acc
            hat_p = interval_fourier_coeff(mod_n, w_len, w_len, r_val)
            mu_r = mu_n[r_val]
            re_term = hat_p.real * mu_r.real
            im_term = -hat_p.imag * mu_r.imag
            return (
                sym_sum + re_term,
                asym_sum + im_term,
                odd_r_asym + (im_term if (r_val & 1) else 0.0),
                u_l1 + abs(hat_p) * abs(mu_r),
            )

        sym_sum, asym_sum, odd_r_asym, u_l1 = reduce(_acc_comp, range(1, mod_n), (0.0, 0.0, 0.0, 0.0))
        p_pos = main_mass + sym_sum + asym_sum
        p_neg = main_mass + sym_sum - asym_sum
        return {
            "N": n_len,
            "k": k_bits,
            "B": b_shell,
            "main": main_mass,
            "sym_err": sym_sum,
            "asym_err": asym_sum,
            "odd_r_asym_err": odd_r_asym,
            "p_pos": p_pos,
            "p_neg": p_neg,
            "asym_gap": p_pos - p_neg,
            "neg_over_pos": p_neg / p_pos if p_pos > 0.0 else 0.0,
            "unsigned_l1": u_l1,
        }

    signed_rows = tuple(map(_eval_signed_pair, n_k_pairs))
    row_16_12 = next(filter(lambda r: r["N"] == 16 and r["k"] == 12, signed_rows), signed_rows[-1])
    sign_sep_3x1_vs_3xm1 = float(row_16_12["neg_over_pos"]) > 2.0

    # 2. Exhaustive Horizon-B Twin Reflection y_pos + y_neg == 3^(m_B + 1).
    ballot_bits = tuple(b_val for b_val in (6, 8, 10, 12, 14) if b_val <= top_ballot)

    def _chk_twin_b(b_len: int) -> Dict[str, object]:
        words = strict_ballot_words_exact(b_len)

        def _chk_w(v_cnt: int, item: Tuple[int, int, int]) -> int:
            ones, c_val, z_val = item
            if z_val == 0:
                return v_cnt
            _, y_pos, _, y_neg, _ = horizon_b_state_pair(b_len, ones, c_val)
            return v_cnt if (y_pos + y_neg) == (3 ** (ones + 1)) else v_cnt + 1

        viols = reduce(_chk_w, words, 0)
        return {"B": b_len, "words_checked": len(words), "twin_reflection_viols": viols}

    twin_rows = tuple(map(_chk_twin_b, ballot_bits))
    twin_reflection_viols = sum(int(r["twin_reflection_viols"]) for r in twin_rows)

    # 3. 1-step frequency-space adjoint T^* L^1 evolution audit at N = 12, 16 (B = 6, 4).
    def _eval_adjoint(n_len: int, b_shell: int) -> Dict[str, object]:
        mod_n = 1 << n_len
        k_bits = n_len - b_shell
        w_len = 1 << b_shell
        main_mass = float(w_len) / float(mod_n)
        phi0 = tuple(interval_fourier_coeff(mod_n, w_len, w_len, r_val) for r_val in range(mod_n))
        mu_n = mu_tbl[n_len]
        exact_p = sum((phi0[r] * mu_n[r]).real for r in range(mod_n))
        l1_0 = sum(abs(phi0[r]) for r in range(1, mod_n))

        def _step_adj(acc: Tuple[Tuple[complex, ...], list], _t: int) -> Tuple[Tuple[complex, ...], list]:
            cur, l1_hist = acc
            nxt = _adjoint_step_phi(cur)
            l1_hist.append(sum(abs(nxt[s]) for s in range(1, len(nxt))))
            return (nxt, l1_hist)

        phi_end, l1_traj = reduce(_step_adj, range(n_len), (phi0, [l1_0]))
        adjoint_pairing_err = abs(phi_end[0].real - exact_p)
        peak_l1 = max(l1_traj)
        l1_at_k = l1_traj[k_bits]
        sub1x_steps = tuple(idx for idx in range(len(l1_traj)) if l1_traj[idx] < main_mass)
        first_sub1x_step = sub1x_steps[0] if sub1x_steps else n_len
        return {
            "N": n_len,
            "B": b_shell,
            "k": k_bits,
            "main": main_mass,
            "l1_init": l1_0,
            "l1_peak": peak_l1,
            "peak_over_init": peak_l1 / l1_0 if l1_0 > 0.0 else 0.0,
            "l1_at_k": l1_at_k,
            "l1_at_k_over_main": l1_at_k / main_mass if main_mass > 0.0 else 0.0,
            "first_sub1x_step": first_sub1x_step,
            "residual_bits_for_1x": n_len - first_sub1x_step,
            "l1_end": l1_traj[-1],
            "adjoint_pairing_err": adjoint_pairing_err,
        }

    adjoint_rows = (_eval_adjoint(12, 6), _eval_adjoint(top_b, 4))
    max_adjoint_pairing_err = max(float(r["adjoint_pairing_err"]) for r in adjoint_rows)
    adjoint_subthreshold_insufficient = all(
        float(r["l1_at_k_over_main"]) > 2.0 and int(r["residual_bits_for_1x"]) <= 2
        for r in adjoint_rows
    )

    return {
        "signed_rows": signed_rows,
        "sign_sep_3x1_vs_3xm1": sign_sep_3x1_vs_3xm1,
        "twin_rows": twin_rows,
        "twin_reflection_viols": twin_reflection_viols,
        "adjoint_rows": adjoint_rows,
        "max_adjoint_pairing_err": max_adjoint_pairing_err,
        "adjoint_subthreshold_insufficient": adjoint_subthreshold_insufficient,
    }


class CarryOverflowHorizonHypothesis(Hypothesis):
    """FoilGate test: horizon-B carry overflow eps_w <= 1 on a=3, c>=1 strict-ballot orbits."""

    @property
    def name(self) -> str:
        return "CarryOverflowHorizonHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        if orbit.map.a != 3 or orbit.map.c <= 0 or orbit.x0 < 4 or orbit.horizon < 63:
            return False
        if not (orbit.in_strict_ballot or orbit.is_forward_minimum):
            return False
        b_len = orbit.x0.bit_length() - 1
        t_step = min(b_len, orbit.horizon)
        w_t = orbit.word.prefix(t_step)
        p3 = 3 ** w_t.ones
        y_t = orbit.states[t_step]
        return y_t >= p3 and (y_t - p3) < 2 * p3


class SignedMinimalDipDefectHypothesis(Hypothesis):
    """FoilGate test: small relative defect |c|*C_t / (3^m_t * x0) < 0.5 on strict-ballot a=3 orbits."""

    @property
    def name(self) -> str:
        return "SignedMinimalDipDefectHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        if orbit.map.a != 3 or orbit.map.c == 0 or orbit.x0 < 4 or orbit.horizon < 63:
            return False
        if not (orbit.in_strict_ballot or orbit.is_forward_minimum):
            return False
        b_len = orbit.x0.bit_length() - 1
        t_step = min(b_len, orbit.horizon)
        w_t = orbit.word.prefix(t_step)
        p3 = 3 ** w_t.ones
        return (abs(orbit.map.c) * w_t.word_c * 2) < (p3 * orbit.x0)


def _eval_foil_report_row(gate: FoilGate, hyp: Hypothesis) -> Dict[str, object]:
    return gate.screen(hyp).to_summary_dict()


def bilinear_2adic_3adic_horizon_equality_audit(
    max_ballot_bits: int = 14,
) -> Dict[str, object]:
    """Audit 3: Exhaustive bilinear cross-modulus horizon equation & 23-case FoilGate screening."""
    top_ballot = max(8, min(14, max_ballot_bits))
    ballot_bits = tuple(b_val for b_val in (6, 8, 10, 12, 14) if b_val <= top_ballot)

    def _chk_bilin_b(b_len: int) -> Dict[str, object]:
        words = strict_ballot_words_exact(b_len)

        def _step_w(acc: Tuple[int, int, int], item: Tuple[int, int, int]) -> Tuple[int, int, int]:
            viols, e0, e1 = acc
            ones, c_val, _ = item
            p3 = 3 ** ones
            _, y_pos, _, _, eps_c = horizon_b_state_pair(b_len, ones, c_val)
            inv2b = pow(1 << b_len, -1, p3) if ones >= 1 else 0
            mod3_rem = (inv2b * c_val) % p3 if ones >= 1 else 0
            rhs = p3 + mod3_rem + eps_c * p3
            v_nxt = viols if (y_pos == rhs and eps_c in (0, 1)) else viols + 1
            return (v_nxt, e0 + (1 if eps_c == 0 else 0), e1 + (1 if eps_c == 1 else 0))

        viols, eps0_cnt, eps1_cnt = reduce(_step_w, words, (0, 0, 0))
        return {
            "B": b_len,
            "words_checked": len(words),
            "bilinear_viols": viols,
            "eps0_cnt": eps0_cnt,
            "eps1_cnt": eps1_cnt,
            "eps0_frac": float(eps0_cnt) / float(len(words)),
        }

    bilinear_rows = tuple(map(_chk_bilin_b, ballot_bits))
    bilinear_eq_viols = sum(int(r["bilinear_viols"]) for r in bilinear_rows)

    gate = FoilGate.default(bits_list=(6, 8, 10))
    carry_report = _eval_foil_report_row(gate, CarryOverflowHorizonHypothesis())
    dip_report = _eval_foil_report_row(gate, SignedMinimalDipDefectHypothesis())
    both_killed_by_foils = (
        carry_report["verdict"] == "KILLED" and dip_report["verdict"] == "KILLED"
    )
    return {
        "bilinear_rows": bilinear_rows,
        "bilinear_eq_viols": bilinear_eq_viols,
        "foil_count": len(gate.cases),
        "carry_overflow_foil_report": carry_report,
        "signed_dip_foil_report": dip_report,
        "both_killed_by_foils": both_killed_by_foils,
    }


def _track_strict_extinction(
    seeds: Tuple[int, ...],
    a_mul: int,
    c_off: int,
    max_steps: int,
) -> Dict[str, object]:
    """Track strict-ballot extinction time & last surviving seed(s) loop-free via takewhile/accumulate."""
    init_pairs = tuple((x_val, x_val) for x_val in seeds)
    init_state = (0, init_pairs, init_pairs, True)

    def _step(
        state: Tuple[int, Tuple[Tuple[int, int], ...], Tuple[Tuple[int, int], ...], bool],
        _dummy: None,
    ) -> Tuple[int, Tuple[Tuple[int, int], ...], Tuple[Tuple[int, int], ...], bool]:
        step_idx, cur_pairs, _prev_pairs, _alive = state
        nxt = tuple(
            filter(
                lambda pair: pair[1] > pair[0],
                map(
                    lambda pair: (
                        pair[0],
                        ((a_mul * pair[1] + c_off) >> 1) if (pair[1] & 1) else (pair[1] >> 1),
                    ),
                    cur_pairs,
                ),
            )
        )
        return (step_idx + 1, nxt, cur_pairs, len(cur_pairs) > 0)

    stream = takewhile(
        lambda st: st[3],
        accumulate(repeat(None, max_steps), _step, initial=init_state),
    )
    final_st = deque(stream, maxlen=1)[0]
    t_end, cur_alive, last_ne, _ = final_st
    extinct_reached = len(cur_alive) == 0
    return {
        "extinct_L": t_end if extinct_reached else None,
        "extinct_reached": extinct_reached,
        "last_seeds": tuple(pair[0] for pair in (last_ne if extinct_reached else cur_alive)),
        "alive_at_end": len(cur_alive),
    }


def strict_ballot_extinction_and_ghost_proximity_audit(
    max_extinct_bits: int = 14,
) -> Dict[str, object]:
    """Audit 4: Exhaustive strict-ballot extinction horizons L*(B) vs Cramer & Foil controls."""
    top_e = max(6, min(14, max_extinct_bits))
    b_vals = tuple(b_val for b_val in (6, 8, 10, 12, 14) if b_val <= top_e)

    def _eval_shell(b_len: int) -> Dict[str, object]:
        lo = 1 << b_len
        hi = 1 << (b_len + 1)
        odd_seeds = tuple(range(lo + 1, hi, 2))
        max_steps = 16 * b_len + 32

        res_p1 = _track_strict_extinction(odd_seeds, 3, 1, max_steps)
        res_m1 = _track_strict_extinction(odd_seeds, 3, -1, max_steps)
        k_scaled = next(filter(lambda k_v: (k_v & 1) == 1 and (k_v % 3) != 0, range(lo // 5 + 1, lo // 5 + 24)))
        res_f1b = _track_strict_extinction(odd_seeds, 3, -k_scaled, 6 * b_len)
        res_5p1 = _track_strict_extinction(odd_seeds, 5, 1, 4 * b_len)

        ext_l = int(res_p1["extinct_L"]) if res_p1["extinct_L"] is not None else max_steps
        champ_x0 = int(res_p1["last_seeds"][0])
        orb = ShortcutMap(3, 1).orbit(champ_x0, max(1, ext_l - 1))
        states = orb.states
        peak_ratio = max(float(y_v) / float(champ_x0) for y_v in states)
        peak_log2 = math.log2(peak_ratio) if peak_ratio > 0.0 else 0.0
        min_pos_gap = min(
            abs(float(states[t_i] - champ_x0)) / float(champ_x0)
            for t_i in range(1, len(states))
        )
        cramer_pred = float(len(odd_seeds)) * (float(ext_l) ** (-1.5)) * (2.0 ** (-0.050044 * float(ext_l)))

        return {
            "B": b_len,
            "odd_count": len(odd_seeds),
            "extinct_L_3x_p1": res_p1["extinct_L"],
            "extinct_L_over_B": float(ext_l) / float(b_len),
            "extinct_L_3x_m1": res_m1["extinct_L"],
            "scaled_k": k_scaled,
            "alive_3x_mk_6B": res_f1b["alive_at_end"],
            "alive_5x_p1_4B": res_5p1["alive_at_end"],
            "champ_x0": champ_x0,
            "peak_log2_excursion": peak_log2,
            "min_rel_return_gap": min_pos_gap,
            "cramer_ballot_pred_at_L": cramer_pred,
        }

    shell_rows = tuple(map(_eval_shell, b_vals))
    all_5p1_survive = all(int(r["alive_5x_p1_4B"]) > 0 for r in shell_rows)
    all_f1b_survive = all(int(r["alive_3x_mk_6B"]) > 0 for r in shell_rows)
    return {
        "shell_rows": shell_rows,
        "all_5p1_survive": all_5p1_survive,
        "all_f1b_survive": all_f1b_survive,
    }


@dataclass(frozen=True)
class PostL2SignedSprintConfig:
    """Configuration for the zero-Lean post-L2 signed & bilinear falsification sprint."""

    max_bits: int = 16
    max_ballot_bits: int = 14
    max_extinct_bits: int = 14
    seed: int = 42


class PostL2SignedSprintProbe(BarrierSprintProbe):
    """Wall 1 Post-L2 Signed-Mellin, Adjoint, Bilinear Horizon, & Extinction Falsification Probe."""

    name = "post_l2_signed_and_bilinear_sprint"

    def run(self, config: object = None) -> ProbeResult:
        cfg = config if isinstance(config, PostL2SignedSprintConfig) else PostL2SignedSprintConfig()
        a1 = unsigned_l2_ceiling_and_halo_audit(
            max_bits=cfg.max_bits,
            max_ballot_bits=cfg.max_ballot_bits,
        )
        a2 = signed_linear_window_and_twin_reflection_audit(
            max_bits=cfg.max_bits,
            max_ballot_bits=cfg.max_ballot_bits,
        )
        a3 = bilinear_2adic_3adic_horizon_equality_audit(
            max_ballot_bits=cfg.max_ballot_bits,
        )
        a4 = strict_ballot_extinction_and_ghost_proximity_audit(
            max_extinct_bits=cfg.max_extinct_bits,
        )

        exact_viols = (
            a1["max_contract_err_even"] >= 1e-14
            or a1["max_contract_err_odd"] >= 1e-14
            or a1["max_top_energy_err"] >= 1e-14
            or a1["max_ballot_s4_diff"] >= 1e-14
            or a1["max_free_step_s2_odd"] >= 1e-14
            or int(a1["all_odd_z_viols"]) != 0
            or int(a2["twin_reflection_viols"]) != 0
            or float(a2["max_adjoint_pairing_err"]) >= 1e-12
            or int(a3["bilinear_eq_viols"]) != 0
        )
        de0219_confirmed = (
            float(a1["max_blowup_75"]) > 10.0
            and float(a1["min_l1_cs_ratio"]) > 1.8
            and float(a1["min_s4_rem_ratio"]) > 0.10
            and int(a1["odd_halo_hits"]) >= 2
        )
        hypotheses_killed = bool(a3["both_killed_by_foils"]) and bool(a2["adjoint_subthreshold_insufficient"])

        if exact_viols:
            verdict = Verdict.KILLED
            mode = "post_l2_sprint_algebraic_violation"
        elif hypotheses_killed and de0219_confirmed:
            verdict = Verdict.KILLED
            mode = "de0219_and_de0220_killed_adjoint_overflow_sprint"
        elif de0219_confirmed:
            verdict = Verdict.PASSED
            mode = "de0219_confirmed_candidate_survived"
        else:
            verdict = Verdict.INCONCLUSIVE
            mode = "post_l2_sprint_inconclusive"

        witnesses = tuple(
            [
                {
                    "audit": "DE-0219_halo",
                    "max_blowup_75": a1["max_blowup_75"],
                    "min_l1_cs_ratio": a1["min_l1_cs_ratio"],
                    "min_s4_rem_ratio": a1["min_s4_rem_ratio"],
                },
                {
                    "audit": "DE-0220_foils_adjoint",
                    "adjoint_rows": a2["adjoint_rows"],
                    "carry_killed_by": a3["carry_overflow_foil_report"]["killed_by"][:3],
                    "dip_killed_by": a3["signed_dip_foil_report"]["killed_by"][:3],
                },
            ]
        )
        metrics: Dict[str, object] = {
            "exact_viols": int(exact_viols),
            "all_odd_z_viols": a1["all_odd_z_viols"],
            "twin_reflection_viols": a2["twin_reflection_viols"],
            "bilinear_eq_viols": a3["bilinear_eq_viols"],
            "max_contract_err_even": a1["max_contract_err_even"],
            "max_contract_err_odd": a1["max_contract_err_odd"],
            "max_top_energy_err": a1["max_top_energy_err"],
            "max_ballot_s4_diff": a1["max_ballot_s4_diff"],
            "max_free_step_s2_odd": a1["max_free_step_s2_odd"],
            "sqrt_ceiling_exp": a1["sqrt_ceiling_exp"],
            "l_crit_over_b": a1["l_crit_over_b"],
            "max_blowup_75": a1["max_blowup_75"],
            "min_l1_cs_ratio": a1["min_l1_cs_ratio"],
            "min_s4_rem_ratio": a1["min_s4_rem_ratio"],
            "odd_halo_hits": a1["odd_halo_hits"],
            "sign_sep_3x1_vs_3xm1": a2["sign_sep_3x1_vs_3xm1"],
            "adjoint_subthreshold_insufficient": a2["adjoint_subthreshold_insufficient"],
            "max_adjoint_pairing_err": a2["max_adjoint_pairing_err"],
            "both_killed_by_foils": a3["both_killed_by_foils"],
            "all_5p1_survive": a4["all_5p1_survive"],
            "all_f1b_survive": a4["all_f1b_survive"],
            "unsigned_halo": a1,
            "signed_adjoint": a2,
            "bilinear_foils": a3,
            "extinction": a4,
        }
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=mode,
            seed=cfg.seed,
            metrics=metrics,
            witnesses=witnesses,
        )


# APAF Bioinformatics | post_l2_signed_sprint.py | Approved | 2026-12-19
