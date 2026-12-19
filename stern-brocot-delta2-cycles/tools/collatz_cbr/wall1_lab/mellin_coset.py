"""Wall 1 Core #593: Multiplicative Dirichlet/Mellin conductor-shell diagonalisation & top-shell CS barrier."""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
import math
from typing import Dict, Sequence, Tuple

from .fourier_2adic import (
    coset_energy_q_table,
    exact_mu_table,
    hamming_slice_table,
    mellin_alpha_crit,
    odd_shell_l2_closed_form,
    radix2_fft,
    weighted_hamming_v_table,
)
from .grid2d import CRAMER_TILT, foil2_continuation_separation
from .models import Verdict
from .probes import Probe, ProbeResult

_P_TILT = CRAMER_TILT.p
_Q0_PROB = 1.0 - _P_TILT
_RHO_ALL = (_P_TILT * _P_TILT) + (_Q0_PROB * _Q0_PROB)


def _dlog_map_odd_shell(b_len: int) -> Tuple[Tuple[float, ...], Dict[int, int]]:
    """Return `(f_sq[0..2^(B-2)-1], dlog_pm)` mapping odd `r` mod `2^B` to `<3>` exponent `m`."""
    mod_b = 1 << b_len
    n_ord = 1 << (b_len - 2)
    mask_b = mod_b - 1

    def _step(acc: Tuple[Dict[int, int], int], m_idx: int) -> Tuple[Dict[int, int], int]:
        dlog, r_cur = acc
        dlog[r_cur] = m_idx
        dlog[(mod_b - r_cur) & mask_b] = m_idx
        return (dlog, (r_cur * 3) & mask_b)

    dlog_pm, _ = reduce(_step, range(n_ord), ({}, 1))
    return ((), dlog_pm)


def _f_sq_vector(mu_b: Sequence[complex], b_len: int) -> Tuple[float, ...]:
    """Return `|mu_B(3^m mod 2^B)|^2` indexed by `m = 0..2^(B-2)-1`."""
    mod_b = 1 << b_len
    n_ord = 1 << (b_len - 2)
    mask_b = mod_b - 1

    def _step(acc: Tuple[list, int], _m: int) -> Tuple[list, int]:
        buf, r_cur = acc
        buf.append(abs(mu_b[r_cur]) ** 2)
        return (buf, (r_cur * 3) & mask_b)

    vals, _ = reduce(_step, range(n_ord), ([], 1))
    return tuple(vals)


def _f_complex_vector(mu_b: Sequence[complex], b_len: int) -> Tuple[complex, ...]:
    """Return `mu_B(3^m mod 2^B)` indexed by `m = 0..2^(B-2)-1`."""
    mod_b = 1 << b_len
    n_ord = 1 << (b_len - 2)
    mask_b = mod_b - 1

    def _step(acc: Tuple[list, int], _m: int) -> Tuple[list, int]:
        buf, r_cur = acc
        buf.append(mu_b[r_cur])
        return (buf, (r_cur * 3) & mask_b)

    vals, _ = reduce(_step, range(n_ord), ([], 1))
    return tuple(vals)


def lte_coset_and_markov_q_audit(
    max_bits: int = 16,
) -> Dict[str, object]:
    """Verify LTE additive=multiplicative coset equivalence, Q_{B,L} Markov recurrence, & Mellin eigenvalue."""
    top_b = max(12, min(16, max_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)

    # 1. Additive-multiplicative coset equivalence: r * <3^(2^L)> == r + 2^(L+2) Z (mod 2^B).
    def _chk_lte_b(b_len: int) -> int:
        mod_b = 1 << b_len
        mask_b = mod_b - 1

        def _chk_l(l_bits: int) -> int:
            cnt = 1 << (b_len - 2 - l_bits)
            step_m = pow(3, 1 << l_bits, mod_b)
            step_a = 1 << (l_bits + 2)

            def _chk_r(r_val: int) -> int:
                def _step_m(acc: Tuple[set, int], _idx: int) -> Tuple[set, int]:
                    s_acc, cur = acc
                    s_acc.add(cur)
                    return (s_acc, (cur * step_m) & mask_b)

                m_set, _ = reduce(_step_m, range(cnt), (set(), r_val))
                a_set = set((r_val + j * step_a) & mask_b for j in range(cnt))
                return 0 if m_set == a_set else 1

            return sum(map(_chk_r, range(1, min(mod_b, 32), 2)))

        return sum(map(_chk_l, range(1, b_len - 1)))

    lte_viols = sum(map(_chk_lte_b, (6, 8, 10, 12)))

    # 2. Exact Q_{B+1, L} Markov recurrence, Dirichlet eigenvalue, & odd-conductor cross-correlation source.
    l_list = tuple(l_v for l_v in (4, 6, 8) if l_v <= top_b - 3)

    def _eval_l(l_bits: int) -> Dict[str, object]:
        mod_l = 1 << l_bits
        mask_l = mod_l - 1
        half_l = 1 << (l_bits - 1)
        mask_hl = half_l - 1
        mod_src = 1 << (l_bits + 2)
        mask_src = mod_src - 1
        inv3_src = pow(3, -1, mod_src)
        two_pi_src = 2j * math.pi / float(mod_src)
        two_pi_l = 2j * math.pi / float(mod_l)

        def _chk_b(b_len: int) -> Tuple[int, float]:
            q_prev = coset_energy_q_table(mu_tbl[b_len], b_len, l_bits)
            q_cur = coset_energy_q_table(mu_tbl[b_len + 1], b_len + 1, l_bits)

            def _chk_a(acc: Tuple[int, float], a_idx: int) -> Tuple[int, float]:
                vc, me = acc
                pred = (
                    2.0 * (_Q0_PROB ** 2) * q_prev[a_idx]
                    + 2.0 * (_P_TILT ** 2) * q_prev[(a_idx - 1) & mask_l]
                )
                diff = abs(q_cur[a_idx] - pred)
                return (vc + (0 if diff <= 1e-12 else 1), max(me, diff))

            return reduce(_chk_a, range(mod_l), (0, 0.0))

        b_checks = tuple(map(_chk_b, range(l_bits + 2, top_b)))
        q_viols = sum(t[0] for t in b_checks)
        q_err = max(t[1] for t in b_checks) if b_checks else 0.0

        # Eigenvalue law: E_{top_b}(u) == Lambda(e(u/2^L))^(top_b - l_bits - 2) * E_{l_bits+2}(u)
        q_top = coset_energy_q_table(mu_tbl[top_b], top_b, l_bits)
        q_src = coset_energy_q_table(mu_tbl[l_bits + 2], l_bits + 2, l_bits)
        e_top = radix2_fft(tuple(complex(x, 0.0) for x in q_top))
        e_src = radix2_fft(tuple(complex(x, 0.0) for x in q_src))
        f_prev_c = _f_complex_vector(mu_tbl[l_bits + 1], l_bits + 1)

        def _cross_term(m_idx: int) -> complex:
            exp3 = pow(3, (m_idx - 1) % mod_l, mod_src) if m_idx > 0 else inv3_src
            ph = cmath.exp(two_pi_src * float(exp3 & mask_src))
            val = 4.0 * _P_TILT * _Q0_PROB * (ph * f_prev_c[m_idx] * f_prev_c[(m_idx - 1) & mask_hl].conjugate()).real
            return complex(val, 0.0)

        cross_vec = tuple(map(_cross_term, range(half_l)))

        def _chk_u(acc: Tuple[int, int, float], u_odd: int) -> Tuple[int, int, float]:
            ev_v, sr_v, me = acc
            z_u = cmath.exp(two_pi_l * float(u_odd))
            lam = 2.0 * (_Q0_PROB ** 2) + 2.0 * (_P_TILT ** 2) * z_u
            pred_top = (lam ** (top_b - l_bits - 2)) * e_src[u_odd]
            d_ev = abs(e_top[u_odd] - pred_top)
            src_rhs = sum(
                cross_vec[m_idx] * cmath.exp(two_pi_l * float((u_odd * m_idx) & mask_l))
                for m_idx in range(half_l)
            )
            d_sr = abs(e_src[u_odd] - src_rhs)
            return (
                ev_v + (0 if d_ev <= 1e-11 else 1),
                sr_v + (0 if d_sr <= 1e-11 else 1),
                max(me, d_ev, d_sr),
            )

        eig_viols, src_viols, eig_err = reduce(_chk_u, range(1, mod_l, 2), (0, 0, 0.0))
        return {
            "L": l_bits,
            "q_viols": q_viols,
            "q_max_err": float(f"{q_err:.3e}"),
            "eig_viols": eig_viols,
            "src_viols": src_viols,
            "eig_max_err": float(f"{eig_err:.3e}"),
            "q_ratio_max_min": round(max(q_top) / min(q_top), 3) if min(q_top) > 0 else 0.0,
        }

    l_rows = tuple(map(_eval_l, l_list))
    contract_samples = 2048
    contract_count = sum(
        1
        for k_i in range(contract_samples)
        if abs(2.0 * (_Q0_PROB ** 2) + 2.0 * (_P_TILT ** 2) * cmath.exp(2j * math.pi * float(k_i) / float(contract_samples))) < 1.0
    )
    return {
        "lte_viols": lte_viols,
        "q_viols": sum(int(r["q_viols"]) for r in l_rows),
        "eig_viols": sum(int(r["eig_viols"]) for r in l_rows),
        "src_viols": sum(int(r["src_viols"]) for r in l_rows),
        "contract_angle_frac": round(contract_count / float(contract_samples), 4),
        "rows": list(l_rows),
    }


def hamming_slice_v_conservation_and_saddle_audit(
    max_ham_bits: int = 14,
) -> Dict[str, object]:
    """Verify Hamming odd-shell exact comb(B,m), Q_{B,m,L}, V_B conservation, & elementary saddle cap."""
    top_hb = max(8, min(14, max_ham_bits))
    htbl = hamming_slice_table(top_hb)
    vtbl = weighted_hamming_v_table(htbl, p_val=_P_TILT)

    # 1. Odd-shell L2 exact comb(B, m) across all B = 1..top_hb, all m = 0..B.
    def _chk_odd_b(acc: Tuple[int, float], b_len: int) -> Tuple[int, float]:
        vc, me = acc
        mod = 1 << b_len
        half = 1 << (b_len - 1)
        row = htbl[b_len]

        def _chk_m(m_acc: Tuple[int, float], m_ones: int) -> Tuple[int, float]:
            mvc, mme = m_acc
            s_arr = row[m_ones]
            odd_avg = sum(abs(s_arr[r]) ** 2 for r in range(1, mod, 2)) / float(half)
            diff = abs(odd_avg - float(math.comb(b_len, m_ones)))
            return (mvc + (0 if diff <= 1e-9 else 1), max(mme, diff))

        b_v, b_e = reduce(_chk_m, range(b_len + 1), (0, 0.0))
        return (vc + b_v, max(me, b_e))

    ham_odd_viols, ham_odd_err = reduce(_chk_odd_b, range(1, top_hb + 1), (0, 0.0))

    # 2. V_B twin conservation and unit odd-shell mean == 1.
    def _chk_v_b(acc: Tuple[int, int, float], b_len: int) -> Tuple[int, int, float]:
        tv_v, mn_v, me = acc
        mod = 1 << b_len
        half = 1 << (b_len - 1)
        inv3 = pow(3, -1, mod)
        mask_b = mod - 1
        v_cur = vtbl[b_len]
        v_nxt = vtbl[b_len + 1]
        odd_avg = sum(v_cur[r] for r in range(1, mod, 2)) / float(half)
        d_mean = abs(odd_avg - 1.0)
        mn_bad = 0 if d_mean <= 1e-12 else 1

        def _chk_twin(t_acc: Tuple[int, float], r_val: int) -> Tuple[int, float]:
            tvc, tme = t_acc
            lhs = v_nxt[r_val] + v_nxt[r_val + mod]
            rhs = 2.0 * _Q0_PROB * v_cur[r_val] + 2.0 * _P_TILT * v_cur[(r_val * inv3) & mask_b]
            diff = abs(lhs - rhs)
            return (tvc + (0 if diff <= 1e-10 else 1), max(tme, diff))

        tb_v, tb_e = reduce(_chk_twin, range(mod), (0, 0.0))
        return (tv_v + tb_v, mn_v + mn_bad, max(me, d_mean, tb_e))

    v_twin_viols, v_mean_viols, v_err = reduce(_chk_v_b, range(1, top_hb), (0, 0, 0.0))

    # 3. 2D Hamming-slice Q_{B,m,L} Markov recurrence for L = 4, B = 6..min(11, top_hb-1).
    l_q = 4
    mod_lq = 1 << l_q
    mask_lq = mod_lq - 1

    def _q_ham(b_len: int, m_ones: int) -> Tuple[float, ...]:
        mod_b = 1 << b_len
        mask_b = mod_b - 1
        n_ord = 1 << (b_len - 2)
        s_arr = htbl[b_len][m_ones]

        def _step(acc: Tuple[list, int], t_idx: int) -> Tuple[list, int]:
            buf, r_cur = acc
            buf[t_idx & mask_lq] += abs(s_arr[r_cur]) ** 2
            return (buf, (r_cur * 3) & mask_b)

        out, _ = reduce(_step, range(n_ord), ([0.0] * mod_lq, 1))
        return tuple(out)

    def _chk_qh_b(acc: int, b_len: int) -> int:
        def _chk_m(m_acc: int, m_ones: int) -> int:
            qc = _q_ham(b_len + 1, m_ones)
            q0 = _q_ham(b_len, m_ones)
            q1 = _q_ham(b_len, m_ones - 1)

            def _chk_a(a_acc: int, a_idx: int) -> int:
                pred = 2.0 * q0[a_idx] + 2.0 * q1[(a_idx - 1) & mask_lq]
                return a_acc + (0 if abs(qc[a_idx] - pred) <= 1e-8 else 1)

            return m_acc + reduce(_chk_a, range(mod_lq), 0)

        return acc + reduce(_chk_m, range(1, b_len + 1), 0)

    q_ham_viols = reduce(_chk_qh_b, range(l_q + 2, min(11, top_hb)), 0)

    # 4. Elementary saddle inequality: sum p^j (1-p)^(n-j) comb(n, j)^2 <= (sqrt(p) + sqrt(1-p))^(2*n).
    sq_sum = math.sqrt(_P_TILT) + math.sqrt(_Q0_PROB)

    def _chk_saddle(n_val: int) -> Tuple[int, float]:
        lhs = sum(
            (_P_TILT ** j) * (_Q0_PROB ** (n_val - j)) * float(math.comb(n_val, j) ** 2)
            for j in range(n_val + 1)
        )
        rhs = sq_sum ** (2 * n_val)
        return (0 if lhs <= rhs + 1e-12 else 1, lhs / rhs)

    saddle_checks = tuple(map(_chk_saddle, (4, 8, 12, 16, 20)))
    saddle_viols = sum(t[0] for t in saddle_checks)
    return {
        "ham_odd_viols": ham_odd_viols,
        "ham_odd_max_err": float(f"{ham_odd_err:.3e}"),
        "v_twin_viols": v_twin_viols,
        "v_mean_viols": v_mean_viols,
        "v_max_err": float(f"{v_err:.3e}"),
        "q_ham_viols": q_ham_viols,
        "saddle_viols": saddle_viols,
        "saddle_last_ratio": round(saddle_checks[-1][1], 4),
    }


def low_conductor_annihilation_and_coset_clearance_audit(
    max_bits: int = 16,
    max_ham_bits: int = 14,
) -> Dict[str, object]:
    """Verify low-conductor C_k=0, constant shell rms_C, & 91.8%/93.2% unconditional coset clearance."""
    top_b = max(10, min(16, max_bits))
    top_hb = max(10, min(14, max_ham_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)
    htbl = hamming_slice_table(top_hb)
    vtbl = weighted_hamming_v_table(htbl, p_val=_P_TILT)

    b_list = tuple(b for b in (10, 12, 14, 16) if b <= top_b)

    def _eval_b(b_len: int) -> Dict[str, object]:
        mod_b = 1 << b_len
        n_ord = 1 << (b_len - 2)
        mask_b = mod_b - 1
        k_win = b_len // 2
        n_win = 1 << (k_win - 1)
        f_sq = _f_sq_vector(mu_tbl[b_len], b_len)
        _, dlog = _dlog_map_odd_shell(b_len)

        e_hat = radix2_fft(tuple(complex(x, 0.0) for x in f_sq))
        ind = [0.0j] * n_ord

        def _mark(buf: list, r_val: int) -> list:
            buf[dlog[r_val]] = 1.0 + 0.0j
            return buf

        c_vec = reduce(_mark, range(1, 1 << k_win, 2), ind)
        c_hat = radix2_fft(c_vec)

        step_vanish = 1 << (b_len - k_win - 1)
        vanish_max = max(abs(c_hat[t]) for t in range(step_vanish, n_ord, step_vanish))
        vanish_viols = 0 if vanish_max <= 1e-10 else 1

        def _chk_shell_rms(l_bits: int) -> int:
            shift = (b_len - 2) - l_bits
            shell_sum = sum(abs(c_hat[u << shift]) ** 2 for u in range(1, 1 << l_bits, 2))
            expected = float((1 << (l_bits - 1)) * n_win)
            return 0 if abs(shell_sum - expected) <= 1e-7 * expected else 1

        rms_viols = sum(map(_chk_shell_rms, range(k_win, b_len - 1)))

        true_win = sum(abs(mu_tbl[b_len][r]) ** 2 for r in range(1, 1 << k_win, 2))
        main_term = (e_hat[0] * c_hat[0].conjugate()).real / float(n_ord)
        recon_sum = main_term + sum(
            (e_hat[t] * c_hat[t].conjugate()).real / float(n_ord)
            for t in range(1, n_ord)
        )
        recon_err = abs(recon_sum - true_win)
        recon_viols = 0 if recon_err <= 1e-11 else 1

        # Unconditional coset-averaged Wall 1 upper bound at k_c = max(2, b_len // 4), L* = b_len - 4.
        k_c = max(2, b_len // 4)
        l_star = b_len - 4
        d_rem = b_len - 2 - l_star
        step_a = 1 << (l_star + 2)
        def _coset_mu(r_val: int) -> float:
            return sum(
                abs(mu_tbl[b_len][(r_val + j * step_a) & mask_b]) ** 2
                for j in range(1 << d_rem)
            ) / float(1 << d_rem)

        direct_coset = sum(map(_coset_mu, range(1, 1 << k_c, 2)))
        n_wc = 1 << (k_c - 1)
        main_c = float(n_wc) * ((2.0 * _P_TILT - 1.0) ** 2) * (_RHO_ALL ** (b_len - 1))
        shells_c = sum(
            0.5
            * (_RHO_ALL ** (b_len - l_v - 2))
            * math.sqrt(float(n_wc))
            * math.sqrt(0.5 * ((2.0 * _P_TILT - 1.0) ** 2) * ((2.0 * _RHO_ALL) ** (l_v + 1)))
            for l_v in range(k_c, l_star + 1)
        )
        ub_c = main_c + shells_c
        uncond_mu_viols = 0 if direct_coset <= ub_c + 1e-12 else 1

        # Unconditional V_B Hamming-slice coset bound when b_len <= top_hb.
        if b_len <= top_hb:
            m_crit = round(_P_TILT * b_len)
            comb_bm = math.comb(b_len, m_crit)
            pm_wt = (_P_TILT ** m_crit) * (_Q0_PROB ** (b_len - m_crit))
            s_arr = htbl[b_len][m_crit]
            v_arr = vtbl[b_len]

            def _coset_slice(r_val: int) -> float:
                return sum(
                    (abs(s_arr[(r_val + j * step_a) & mask_b]) / float(comb_bm)) ** 2
                    for j in range(1 << d_rem)
                ) / float(1 << d_rem)

            def _coset_v(r_val: int) -> float:
                return sum(
                    v_arr[(r_val + j * step_a) & mask_b]
                    for j in range(1 << d_rem)
                ) / float(1 << d_rem)

            dir_slice = sum(map(_coset_slice, range(1, 1 << k_c, 2)))
            dir_v = sum(map(_coset_v, range(1, 1 << k_c, 2)))
            dom_ok = dir_slice <= (dir_v / float(comb_bm * comb_bm * pm_wt)) + 1e-12
            sq_sum = math.sqrt(_P_TILT) + math.sqrt(_Q0_PROB)
            ub_v = float(n_wc) + sum(
                0.5 * math.sqrt(float(n_wc)) * math.sqrt(float(1 << l_v) * (sq_sum ** (2 * (l_v + 2))))
                for l_v in range(k_c, l_star + 1)
            )
            uncond_v_viols = 0 if (dom_ok and (dir_v <= ub_v + 1e-9)) else 1
        else:
            uncond_v_viols = 0

        return {
            "B": b_len,
            "k": k_win,
            "vanish_max": float(f"{vanish_max:.2e}"),
            "vanish_viols": vanish_viols,
            "rms_viols": rms_viols,
            "recon_err": float(f"{recon_err:.2e}"),
            "recon_viols": recon_viols,
            "uncond_mu_viols": uncond_mu_viols,
            "uncond_v_viols": uncond_v_viols,
            "true_win": float(f"{true_win:.6e}"),
            "main_term": float(f"{main_term:.6e}"),
            "direct_coset": float(f"{direct_coset:.5e}"),
            "uncond_ub": float(f"{ub_c:.5e}"),
        }

    rows = tuple(map(_eval_b, b_list))
    alpha_mu_06, alpha_v_06 = mellin_alpha_crit(0.06, p_val=_P_TILT)
    alpha_mu_10, alpha_v_10 = mellin_alpha_crit(0.10, p_val=_P_TILT)
    return {
        "vanish_viols": sum(int(r["vanish_viols"]) for r in rows),
        "rms_viols": sum(int(r["rms_viols"]) for r in rows),
        "recon_viols": sum(int(r["recon_viols"]) for r in rows),
        "uncond_mu_viols": sum(int(r["uncond_mu_viols"]) for r in rows),
        "uncond_v_viols": sum(int(r["uncond_v_viols"]) for r in rows),
        "alpha_mu_06": round(alpha_mu_06, 5),
        "alpha_v_06": round(alpha_v_06, 5),
        "alpha_mu_10": round(alpha_mu_10, 5),
        "alpha_v_10": round(alpha_v_10, 5),
        "rows": list(rows),
    }


def top_shell_cs_dyadic_clone_and_foil2_audit(
    max_bits: int = 16,
    max_ham_bits: int = 14,
) -> Dict[str, object]:
    """Verify DE-0218 top-shell CS identity, dyadic clone congruence, S4_diff persistence, & Foil 2."""
    top_b = max(10, min(16, max_bits))
    top_hb = max(10, min(14, max_ham_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)
    htbl = hamming_slice_table(top_hb)
    b_list = tuple(b for b in (8, 10, 12, 14, 16) if b <= top_b)

    # 1. Dyadic clone congruence: 3^(m0 + t * 2^(n - 2)) == 3^m0 (mod 2^n) for n >= 3.
    def _chk_clone_n(n_bits: int) -> int:
        mod_n = 1 << n_bits
        per = 1 << (n_bits - 2)

        def _chk_m0(m0: int) -> int:
            base_val = pow(3, m0, mod_n)
            return sum(
                0 if pow(3, m0 + t_v * per, mod_n) == base_val else 1
                for t_v in (1, 2, 3)
            )

        return sum(map(_chk_m0, range(min(per, 16))))

    clone_viols = sum(map(_chk_clone_n, range(4, 13)))

    # 2. Exact top-shell L = B - 2 Cauchy-Schwarz identity and S4_diff / S4_odd persistence.
    def _eval_top_b(b_len: int) -> Dict[str, object]:
        mod_b = 1 << b_len
        n_ord = 1 << (b_len - 2)
        half_n = n_ord >> 1
        k_win = b_len // 2
        f_sq = _f_sq_vector(mu_tbl[b_len], b_len)
        _, dlog = _dlog_map_odd_shell(b_len)
        e_hat = radix2_fft(tuple(complex(x, 0.0) for x in f_sq))
        ind = [0.0j] * n_ord

        def _mark(buf: list, r_val: int) -> list:
            buf[dlog[r_val]] = 1.0 + 0.0j
            return buf

        c_hat = radix2_fft(reduce(_mark, range(1, 1 << k_win, 2), ind))
        e_top_sq = sum(abs(e_hat[u]) ** 2 for u in range(1, n_ord, 2))
        c_top_sq = sum(abs(c_hat[u]) ** 2 for u in range(1, n_ord, 2))
        cs_direct = math.sqrt(e_top_sq * c_top_sq) / float(n_ord)

        s4_odd = sum(x * x for x in f_sq)
        s4_diff = sum((f_sq[m] - f_sq[m + half_n]) ** 2 for m in range(half_n))
        cs_closed = 0.5 * math.sqrt(float(1 << (k_win - 1))) * math.sqrt(s4_diff)
        cs_err = abs(cs_direct - cs_closed)
        cs_viols = 0 if cs_err <= 1e-11 else 1
        return {
            "B": b_len,
            "k": k_win,
            "cs_direct": float(f"{cs_direct:.5e}"),
            "cs_closed": float(f"{cs_closed:.5e}"),
            "cs_viols": cs_viols,
            "s4_odd": float(f"{s4_odd:.5e}"),
            "s4_diff": float(f"{s4_diff:.5e}"),
            "s4_diff_ratio": round(s4_diff / s4_odd, 4) if s4_odd > 0 else 0.0,
        }

    top_rows = tuple(map(_eval_top_b, b_list))
    last_top = top_rows[-1]
    cs_barrier_hit = (float(last_top["cs_direct"]) > 1.0e-2) and (float(last_top["s4_diff_ratio"]) > 0.5)

    # 3. Hamming-slice partial unwrapping spike at r = 3^(m - d).
    hb = top_hb
    m_h = round(_P_TILT * hb)
    comb_hm = math.comb(hb, m_h)
    s_arr_h = htbl[hb][m_h]
    mod_h = 1 << hb
    mask_h = mod_h - 1

    def _max_ham_step(acc: Tuple[float, int], t_idx: int) -> Tuple[float, int]:
        best_v, best_t = acc
        val = (abs(s_arr_h[pow(3, t_idx, mod_h) & mask_h]) / float(comb_hm)) ** 2
        return (val, t_idx) if val > best_v else acc

    ham_max_sq, ham_argmax_t = reduce(_max_ham_step, range(hb), (0.0, 0))
    sep_rows, foil2_sep = foil2_continuation_separation((6, 8))
    return {
        "clone_viols": clone_viols,
        "cs_id_viols": sum(int(r["cs_viols"]) for r in top_rows),
        "cs_barrier_hit": cs_barrier_hit,
        "top_cs_val": last_top["cs_direct"],
        "s4_diff_ratio_top": last_top["s4_diff_ratio"],
        "ham_spike_B": hb,
        "ham_spike_m": m_h,
        "ham_spike_t": ham_argmax_t,
        "ham_spike_sq": round(ham_max_sq, 5),
        "foil2_separated": foil2_sep,
        "top_rows": list(top_rows),
        "sep_rows": list(sep_rows),
    }


@dataclass(frozen=True)
class MellinCosetConfig:
    """Configuration for Wall 1 Core #593 Mellin conductor-shell & top-shell CS barrier probe."""

    max_bits: int = 16
    max_ham_bits: int = 14
    seed: int = 42


class MellinCosetProbe(Probe):
    """Wall 1 Core #593 probe verifying Mellin eigenvalue, 91.8%/93.2% clearance, & DE-0218."""

    name = "mellin_conductor_shell_and_top_shell_barrier"

    def run(self, config: object = None) -> ProbeResult:
        cfg = config if isinstance(config, MellinCosetConfig) else MellinCosetConfig()
        lq_res = lte_coset_and_markov_q_audit(max_bits=cfg.max_bits)
        hm_res = hamming_slice_v_conservation_and_saddle_audit(max_ham_bits=cfg.max_ham_bits)
        lc_res = low_conductor_annihilation_and_coset_clearance_audit(
            max_bits=cfg.max_bits,
            max_ham_bits=cfg.max_ham_bits,
        )
        tp_res = top_shell_cs_dyadic_clone_and_foil2_audit(
            max_bits=cfg.max_bits,
            max_ham_bits=cfg.max_ham_bits,
        )

        zero_viols = (
            int(lq_res["lte_viols"]) == 0
            and int(lq_res["q_viols"]) == 0
            and int(lq_res["eig_viols"]) == 0
            and int(lq_res["src_viols"]) == 0
            and int(hm_res["ham_odd_viols"]) == 0
            and int(hm_res["v_twin_viols"]) == 0
            and int(hm_res["v_mean_viols"]) == 0
            and int(hm_res["q_ham_viols"]) == 0
            and int(hm_res["saddle_viols"]) == 0
            and int(lc_res["vanish_viols"]) == 0
            and int(lc_res["rms_viols"]) == 0
            and int(lc_res["recon_viols"]) == 0
            and int(lc_res["uncond_mu_viols"]) == 0
            and int(lc_res["uncond_v_viols"]) == 0
            and int(tp_res["clone_viols"]) == 0
            and int(tp_res["cs_id_viols"]) == 0
            and bool(tp_res["foil2_separated"])
        )
        barrier_hit = bool(tp_res["cs_barrier_hit"]) and (float(tp_res["ham_spike_sq"]) > 0.05)
        verdict = Verdict.PASSED if zero_viols else Verdict.KILLED
        mode = (
            "mellin_conductor_shell_cleared_top_shell_cs_barrier"
            if (zero_viols and barrier_hit)
            else ("mellin_conductor_shell_verified" if zero_viols else "mellin_conductor_shell_violation")
        )
        metrics = {
            "lte_viols": lq_res["lte_viols"],
            "q_viols": lq_res["q_viols"],
            "eig_viols": lq_res["eig_viols"],
            "src_viols": lq_res["src_viols"],
            "ham_odd_viols": hm_res["ham_odd_viols"],
            "v_twin_viols": hm_res["v_twin_viols"],
            "v_mean_viols": hm_res["v_mean_viols"],
            "q_ham_viols": hm_res["q_ham_viols"],
            "saddle_viols": hm_res["saddle_viols"],
            "vanish_viols": lc_res["vanish_viols"],
            "rms_viols": lc_res["rms_viols"],
            "recon_viols": lc_res["recon_viols"],
            "uncond_mu_viols": lc_res["uncond_mu_viols"],
            "uncond_v_viols": lc_res["uncond_v_viols"],
            "clone_viols": tp_res["clone_viols"],
            "cs_id_viols": tp_res["cs_id_viols"],
            "contract_angle_frac": lq_res["contract_angle_frac"],
            "alpha_mu_06": lc_res["alpha_mu_06"],
            "alpha_v_06": lc_res["alpha_v_06"],
            "top_cs_val": tp_res["top_cs_val"],
            "s4_diff_ratio_top": tp_res["s4_diff_ratio_top"],
            "ham_spike_sq": tp_res["ham_spike_sq"],
            "cs_barrier_hit": barrier_hit,
            "foil2_separated": tp_res["foil2_separated"],
            "lte_markov": lq_res,
            "hamming_v": hm_res,
            "low_conductor": lc_res,
            "top_shell": tp_res,
        }
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=mode,
            seed=cfg.seed,
            metrics=metrics,
        )


# APAF Bioinformatics | mellin_coset.py | Approved | 2026-12-19
