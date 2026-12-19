"""Wall 1 Core (#592): Exact 2-adic Fourier transfer operator, prefix-rigid coset AM-GM, & r=3^m/L^4 spike barrier."""

from __future__ import annotations

import cmath
from collections import Counter
from dataclasses import dataclass
from functools import reduce
from itertools import chain
import math
from typing import Dict, Sequence, Tuple

from .fourier_2adic import (
    block_coset_collision_msq,
    exact_mu_single_r,
    exact_mu_table,
    odd_shell_l2_closed_form,
)
from .grid2d import (
    CRAMER_TILT,
    foil2_continuation_separation,
    word_c_from_mask,
)
from .models import Verdict
from .probes import Probe, ProbeResult

_P_TILT = CRAMER_TILT.p
_Q0_PROB = 1.0 - _P_TILT
_Q1_PROB = _P_TILT
_RHO_ALL = (_P_TILT * _P_TILT) + (_Q0_PROB * _Q0_PROB)


def _v3_split(n_val: int) -> Tuple[int, int]:
    """Return `(v_3(n), odd_three_cofactor)` loop-free via bounded step reduction."""
    max_steps = n_val.bit_length() + 1

    def _step(acc: Tuple[int, int], _i: int) -> Tuple[int, int]:
        v_cnt, rem = acc
        if rem > 0 and (rem % 3 == 0):
            return (v_cnt + 1, rem // 3)
        return acc

    return reduce(_step, range(max_steps), (0, n_val))


def _hamming_spectrum(b_len: int, m_ones: int) -> Tuple[complex, ...]:
    """Compute unnormalised Hamming-slice sum `S_{B,m}(r)` for all `r mod 2^B`."""
    mod = 1 << b_len
    inv3 = pow(3, -1, mod)
    two_pi_over = 2j * math.pi / float(mod)
    accum = [0.0j] * mod

    def _add_mask(buf: list, mask: int) -> list:
        ones, wc = word_c_from_mask(b_len, mask)
        if ones != m_ones:
            return buf
        z_val = (-wc * pow(inv3, ones, mod)) % mod
        buf[z_val] += 1.0 + 0.0j
        return buf

    weights = reduce(_add_mask, range(mod), accum)

    def _eval_r(r_val: int) -> complex:
        def _acc_z(tot: complex, z_val: int) -> complex:
            w_z = weights[z_val]
            if w_z == 0.0j:
                return tot
            return tot + w_z * cmath.exp(two_pi_over * float((r_val * z_val) % mod))

        return reduce(_acc_z, range(mod), 0.0j)

    return tuple(map(_eval_r, range(mod)))


def fourier_transfer_odd_shell_and_hamming_audit(
    max_fft_bits: int = 12,
) -> Dict[str, object]:
    """Verify 1-step transfer recurrence, scale collapse, twin parallelogram, odd-shell L2, & Hamming slice."""
    top_b = max(10, min(14, max_fft_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)
    b_check = tuple(b for b in (4, 6, 8, 10, 12) if b <= top_b)

    def _eval_b(b_len: int) -> Dict[str, object]:
        mod = 1 << b_len
        half = 1 << (b_len - 1)
        inv3 = pow(3, -1, mod)
        mu_cur = mu_tbl[b_len]
        mu_prv = mu_tbl[b_len - 1]
        two_pi_over = 2j * math.pi / float(mod)

        # 1. Compare transfer table with direct 2^B word enumeration for B <= 10.
        if b_len <= 10:
            def _accum_word(acc: list, mask: int) -> list:
                ones, wc = word_c_from_mask(b_len, mask)
                wp = (_P_TILT ** ones) * (_Q0_PROB ** (b_len - ones))
                z_val = (-wc * pow(inv3, ones, mod)) % mod
                acc[z_val] += wp
                return acc

            dist = reduce(_accum_word, range(mod), [0.0] * mod)
            nonzero_z = tuple(z for z in range(mod) if dist[z] != 0.0)

            def _direct_err(err_acc: Tuple[float, int], r_val: int) -> Tuple[float, int]:
                me, vc = err_acc
                val = sum(
                    dist[z_val] * cmath.exp(two_pi_over * float((r_val * z_val) % mod))
                    for z_val in nonzero_z
                )
                diff = abs(val - mu_cur[r_val])
                return (max(me, diff), vc + (0 if diff <= 1e-11 else 1))

            r_sample = range(0, mod, max(1, mod // 64))
            rec_err, rec_viols = reduce(_direct_err, r_sample, (0.0, 0))
        else:
            rec_err, rec_viols = (0.0, 0)

        # 2. Scale collapse: mu_B(2 * u) == mu_{B-1}(u) and twin parallelogram law.
        def _chk_half(acc: Tuple[int, int, int], r_val: int) -> Tuple[int, int, int]:
            sc_v, par_v, def_v = acc
            sc_ok = abs(mu_cur[(2 * r_val) % mod] - mu_prv[r_val]) <= 1e-12
            r_tel = (r_val * pow(3, -1, half)) % half
            lhs_p = (abs(mu_cur[r_val]) ** 2) + (abs(mu_cur[r_val + half]) ** 2)
            rhs_p = 2.0 * (_Q0_PROB ** 2) * (abs(mu_prv[r_val]) ** 2) + 2.0 * (_Q1_PROB ** 2) * (abs(mu_prv[r_tel]) ** 2)
            par_ok = abs(lhs_p - rhs_p) <= 1e-12
            z0 = mu_prv[r_val]
            z1 = cmath.exp(-two_pi_over * float((r_val * inv3) % mod)) * mu_prv[r_tel]
            lhs_d = abs(_Q0_PROB * z0 + _Q1_PROB * z1) ** 2
            rhs_d = _Q0_PROB * (abs(z0) ** 2) + _Q1_PROB * (abs(z1) ** 2) - _Q0_PROB * _Q1_PROB * (abs(z0 - z1) ** 2)
            def_ok = abs(lhs_d - rhs_d) <= 1e-12
            return (sc_v + (0 if sc_ok else 1), par_v + (0 if par_ok else 1), def_v + (0 if def_ok else 1))

        scale_viols, par_viols, deficit_viols = reduce(_chk_half, range(half), (0, 0, 0))

        # 3. Closed-form E_B^{all} and E_B^{odd}.
        all_l2 = sum(abs(v) ** 2 for v in mu_cur) / float(mod)
        odd_l2 = sum(abs(mu_cur[r]) ** 2 for r in range(1, mod, 2)) / float(half)
        pred_all = _RHO_ALL ** b_len
        pred_odd = odd_shell_l2_closed_form(b_len, p_val=_P_TILT)
        all_viols = 0 if abs(all_l2 - pred_all) <= 1e-12 else 1
        odd_viols = 0 if abs(odd_l2 - pred_odd) <= 1e-12 else 1
        return {
            "B": b_len,
            "rec_err": float(f"{rec_err:.3e}"),
            "rec_viols": rec_viols,
            "scale_viols": scale_viols,
            "par_viols": par_viols,
            "deficit_viols": deficit_viols,
            "all_l2_viols": all_viols,
            "odd_l2_viols": odd_viols,
            "odd_l2": float(f"{odd_l2:.6e}"),
        }

    rows = tuple(map(_eval_b, b_check))

    # 4. Exact Hamming-slice 1-step transfer and twin parallelogram conservation at B = 6, m = 4.
    b_ham, m_ham = 6, 4
    mod_h = 1 << b_ham
    half_h = 1 << (b_ham - 1)
    inv3_h = pow(3, -1, mod_h)
    two_pi_h = -2j * math.pi / float(mod_h)
    s_cur = _hamming_spectrum(b_ham, m_ham)
    s_p0 = _hamming_spectrum(b_ham - 1, m_ham)
    s_p1 = _hamming_spectrum(b_ham - 1, m_ham - 1)

    def _chk_ham(acc: Tuple[int, int], r_val: int) -> Tuple[int, int]:
        hv, pv = acc
        r0 = r_val % half_h
        ri = (r_val * inv3_h) % mod_h
        rhs = s_p0[r0] + cmath.exp(two_pi_h * float(ri)) * s_p1[ri % half_h]
        h_ok = abs(s_cur[r_val] - rhs) <= 1e-11
        if r_val < half_h:
            p_lhs = (abs(s_cur[r_val]) ** 2) + (abs(s_cur[r_val + half_h]) ** 2)
            p_rhs = 2.0 * (abs(s_p0[r_val]) ** 2) + 2.0 * (abs(s_p1[(r_val * pow(3, -1, half_h)) % half_h]) ** 2)
            p_ok = abs(p_lhs - p_rhs) <= 1e-10
        else:
            p_ok = True
        return (hv + (0 if h_ok else 1), pv + (0 if p_ok else 1))

    ham_rec_viols, ham_par_viols = reduce(_chk_ham, range(mod_h), (0, 0))
    return {
        "rec_viols": sum(int(r["rec_viols"]) for r in rows),
        "scale_viols": sum(int(r["scale_viols"]) for r in rows),
        "par_viols": sum(int(r["par_viols"]) for r in rows),
        "deficit_viols": sum(int(r["deficit_viols"]) for r in rows),
        "all_l2_viols": sum(int(r["all_l2_viols"]) for r in rows),
        "odd_l2_viols": sum(int(r["odd_l2_viols"]) for r in rows),
        "ham_rec_viols": ham_rec_viols,
        "ham_par_viols": ham_par_viols,
        "rows": list(rows),
    }


def stopping_time_minkowski_and_bulk_ratio_audit(
    max_fft_bits: int = 16,
) -> Dict[str, object]:
    """Verify exact stopping-time decomposition, Minkowski l2 bound, & teleported bulk ratio on [1, 2^k)."""
    top_b = max(12, min(16, max_fft_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)
    b_list = tuple(b for b in (10, 12, 14, 16) if b <= top_b)

    def _eval_b(b_len: int) -> Dict[str, object]:
        k_win = b_len // 2
        k_cap = 1 << k_win
        mod = 1 << b_len
        half = 1 << (b_len - 1)
        inv3 = pow(3, -1, mod)
        two_pi_over = -2j * math.pi / float(mod)
        mu_cur = mu_tbl[b_len]
        mu_prv = mu_tbl[b_len - 1]

        # Stopping-time verification across odd r in [1, 2^k) when b_len <= 14.
        if b_len <= 14:
            def _chk_st(acc: Tuple[int, float], r_val: int) -> Tuple[int, float]:
                v_cnt, max_e = acc
                v3_r, u_odd = _v3_split(r_val)
                init_dp = tuple(1.0 + 0.0j if j == 0 else 0.0j for j in range(v3_r + 1))

                def _step_st(state: Tuple[Tuple[complex, ...], complex], t_idx: int) -> Tuple[Tuple[complex, ...], complex]:
                    dp_vec, esc_acc = state
                    lvl = b_len - t_idx
                    mod_l = 1 << lvl
                    half_l = 1 << (lvl - 1)
                    inv3_l = pow(3, -1, mod_l)

                    def _next_j(j_idx: int) -> complex:
                        stay = _Q0_PROB * dp_vec[j_idx]
                        if j_idx == 0:
                            return stay
                        cur_prev = r_val // (3 ** (j_idx - 1))
                        ph_prev = cmath.exp(-2j * math.pi * float((cur_prev * inv3_l) % mod_l) / float(mod_l))
                        return stay + _Q1_PROB * ph_prev * dp_vec[j_idx - 1]

                    ndp = tuple(map(_next_j, range(v3_r + 1)))
                    ph_u = cmath.exp(-2j * math.pi * float((u_odd * inv3_l) % mod_l) / float(mod_l))
                    tgt_r = (u_odd * inv3_l) % half_l
                    nesc = esc_acc + _Q1_PROB * ph_u * dp_vec[v3_r] * mu_tbl[lvl - 1][tgt_r]
                    return (ndp, nesc)

                dp_fin, esc_fin = reduce(_step_st, range(b_len), (init_dp, 0.0j))
                total = sum(dp_fin) + esc_fin
                err = abs(total - mu_cur[r_val])
                return (v_cnt + (0 if err <= 1e-11 else 1), max(max_e, err))

            st_viols, st_err = reduce(_chk_st, range(1, k_cap, 2), (0, 0.0))
        else:
            st_viols, st_err = (0, 0.0)

        # Minkowski l2 decomposition on [1, 2^k).
        def _acc_e(acc: Tuple[float, float, float, float], r_val: int) -> Tuple[float, float, float, float]:
            e_now, e_st, e_tl, cr = acc
            z_now = mu_cur[r_val]
            z_st = mu_prv[r_val & (half - 1)]
            ri = (r_val * inv3) & (mod - 1)
            z_tl = cmath.exp(two_pi_over * float(ri)) * mu_prv[ri & (half - 1)]
            return (
                e_now + (abs(z_now) ** 2),
                e_st + (abs(z_st) ** 2),
                e_tl + (abs(z_tl) ** 2),
                cr + 2.0 * _Q0_PROB * _Q1_PROB * (z_st * z_tl.conjugate()).real,
            )

        e_now, e_stay, e_tel, cross = reduce(_acc_e, range(1, k_cap), (0.0, 0.0, 0.0, 0.0))
        mink_gap = _Q0_PROB * math.sqrt(e_stay) + _Q1_PROB * math.sqrt(e_tel) - math.sqrt(e_now)
        mink_viols = 0 if mink_gap >= -1e-12 else 1
        avg_odd = odd_shell_l2_closed_form(b_len - 2, p_val=_P_TILT)
        bulk_ratio = e_tel / (float(k_cap) * avg_odd)
        return {
            "B": b_len,
            "k": k_win,
            "st_viols": st_viols,
            "st_max_err": float(f"{st_err:.3e}"),
            "mink_viols": mink_viols,
            "E_now": float(f"{e_now:.6e}"),
            "E_stay": float(f"{e_stay:.6e}"),
            "E_tel": float(f"{e_tel:.6e}"),
            "cross": float(f"{cross:.6e}"),
            "mink_gap": float(f"{mink_gap:.6e}"),
            "bulk_ratio": round(bulk_ratio, 4),
        }

    rows = tuple(map(_eval_b, b_list))
    e_vals = tuple(float(r["E_now"]) for r in rows)
    monotone_e = all(e_vals[idx + 1] < e_vals[idx] for idx in range(len(e_vals) - 1))
    return {
        "st_viols": sum(int(r["st_viols"]) for r in rows),
        "mink_viols": sum(int(r["mink_viols"]) for r in rows),
        "e_now_monotone_decay": monotone_e,
        "last_bulk_ratio": rows[-1]["bulk_ratio"],
        "rows": list(rows),
    }


def block_prefix_rigidity_and_coset_amgm_audit(
    l_max: int = 6,
) -> Dict[str, object]:
    """Verify wordC mod 2^(L-v) prefix rigidity, zero-loss v=1 injectivity, & coset AM-GM hierarchy."""
    top_l = max(6, min(8, l_max))

    def _eval_l(length: int) -> Dict[str, object]:
        def _build_slices(acc: Dict[int, list], mask: int) -> Dict[int, list]:
            ones, wc = word_c_from_mask(length, mask)
            acc.setdefault(ones, []).append((mask, wc))
            return acc

        slices = reduce(_build_slices, range(1 << length), {})

        def _eval_v(v_val: int) -> Dict[str, object]:
            pref_len = length - v_val
            mod_pref = 1 << pref_len
            mask_pref = mod_pref - 1

            def _eval_d(d_val: int) -> Tuple[int, int, int, int, float, int]:
                items = slices[d_val]
                card = len(items)

                def _group_res(acc: Tuple[Dict[int, set], Dict[int, set], Counter], item: Tuple[int, int]) -> Tuple[Dict[int, set], Dict[int, set], Counter]:
                    by_pref, by_d1, cnts = acc
                    msk, wc = item
                    res = wc % mod_pref
                    pref_msk = msk & mask_pref
                    d1 = bin(pref_msk).count("1")
                    by_pref.setdefault(res, set()).add(pref_msk)
                    by_d1.setdefault(res, set()).add(d1)
                    cnts[res] += 1
                    return acc

                by_pref, by_d1, cnts = reduce(_group_res, items, ({}, {}, Counter()))
                rig_bad = sum(0 if len(s) == 1 else 1 for s in by_pref.values())
                d1_bad = sum(0 if len(s) == 1 else 1 for s in by_d1.values())
                inj_bad = (0 if len(cnts) == card else 1) if v_val <= 1 else 0
                emp_msq = sum(c * c for c in cnts.values()) / float(card * card)
                exact_msq = block_coset_collision_msq(length, d_val, v_val)
                msq_bad = 0 if abs(emp_msq - exact_msq) <= 1e-12 else 1
                comb_ub = float(math.comb(v_val, v_val // 2)) / float(card)
                ub_bad = 0 if emp_msq <= comb_ub + 1e-12 else 1
                w_d = float(card) * (_P_TILT ** d_val) * (_Q0_PROB ** (length - d_val))
                return (rig_bad, d1_bad, inj_bad, msq_bad, w_d * math.sqrt(emp_msq), ub_bad)

            d_outs = tuple(map(_eval_d, range(length + 1)))
            weighted_gm = sum(t[4] for t in d_outs)
            rate = -math.log2(weighted_gm) / float(length)
            return {
                "v": v_val,
                "rig_viols": sum(t[0] for t in d_outs),
                "d1_viols": sum(t[1] for t in d_outs),
                "inj_viols": sum(t[2] for t in d_outs),
                "msq_viols": sum(t[3] for t in d_outs),
                "ub_viols": sum(t[5] for t in d_outs),
                "weighted_gm": round(weighted_gm, 6),
                "rate": round(rate, 6),
            }

        v_rows = tuple(map(_eval_v, range(length + 1)))
        v0_rate = float(v_rows[0]["rate"])
        v1_rate = float(v_rows[1]["rate"])
        return {
            "L": length,
            "rig_viols": sum(int(r["rig_viols"]) for r in v_rows),
            "d1_viols": sum(int(r["d1_viols"]) for r in v_rows),
            "v1_inj_viols": int(v_rows[1]["inj_viols"]),
            "msq_viols": sum(int(r["msq_viols"]) for r in v_rows),
            "ub_viols": sum(int(r["ub_viols"]) for r in v_rows),
            "v0_v1_match": abs(v0_rate - v1_rate) <= 1e-12,
            "rate_v0": v0_rate,
            "rate_v1": v1_rate,
            "v_rows": list(v_rows),
        }

    l_rows = tuple(map(_eval_l, range(2, top_l + 1, 2)))
    rates = tuple(float(r["rate_v0"]) for r in l_rows)
    renyi_limit = -0.5 * math.log2(_RHO_ALL)
    rates_climb = all(rates[idx + 1] > rates[idx] for idx in range(len(rates) - 1)) and (rates[-1] < renyi_limit)
    rate_l4 = float(next(r["rate_v0"] for r in l_rows if int(r["L"]) == 4))
    return {
        "prefix_rigidity_viols": sum(int(r["rig_viols"]) for r in l_rows),
        "diff_d1_viols": sum(int(r["d1_viols"]) for r in l_rows),
        "v1_inj_viols": sum(int(r["v1_inj_viols"]) for r in l_rows),
        "msq_viols": sum(int(r["msq_viols"]) for r in l_rows),
        "ub_viols": sum(int(r["ub_viols"]) for r in l_rows),
        "v0_v1_all_match": all(bool(r["v0_v1_match"]) for r in l_rows),
        "rates_monotone_to_renyi": rates_climb,
        "l4_beats_jensen_1912": rate_l4 > 0.191217,
        "rate_l2": rates[0],
        "rate_l4": rate_l4,
        "rate_l6": rates[2] if len(rates) >= 3 else rates[-1],
        "renyi2_limit": round(renyi_limit, 6),
        "rows": list(l_rows),
    }


def spike_l4_barrier_and_foil2_audit(
    max_spike_bits: int = 64,
) -> Dict[str, object]:
    """Verify odd-shell L4 parallelogram 1+(2p-1)^4 > 1, r=3^m unwrapping spike, & Foil 2 separation."""
    # 1. Odd-shell L4 twin parallelogram decomposition.
    mu_tbl = exact_mu_table(12, p_val=_P_TILT)

    def _eval_l4(b_len: int) -> Dict[str, object]:
        mod = 1 << b_len
        half = 1 << (b_len - 1)
        inv3_b = pow(3, -1, mod)
        inv3_p = pow(3, -1, half)
        mu_cur = mu_tbl[b_len]
        mu_prv = mu_tbl[b_len - 1]
        odd_s4 = sum(abs(mu_cur[r]) ** 4 for r in range(1, mod, 2))
        prev_s4 = sum(abs(mu_prv[r]) ** 4 for r in range(1, half, 2))

        def _sum_terms(acc: Tuple[float, float, float], r_val: int) -> Tuple[float, float, float]:
            tp, tc, to = acc
            r_tel = (r_val * inv3_p) % half
            a2 = abs(mu_prv[r_val]) ** 2
            b2 = abs(mu_prv[r_tel]) ** 2
            ph = cmath.exp(2j * math.pi * float((r_val * inv3_b) % mod) / float(half))
            osc = 4.0 * (_Q0_PROB ** 2) * (_Q1_PROB ** 2) * (ph * (mu_prv[r_val] ** 2) * (mu_prv[r_tel].conjugate() ** 2)).real
            return (
                tp + 2.0 * ((_Q0_PROB ** 4) + (_Q1_PROB ** 4)) * (a2 ** 2),
                tc + 8.0 * (_Q0_PROB ** 2) * (_Q1_PROB ** 2) * a2 * b2,
                to + osc,
            )

        t_pure, t_cross, t_osc = reduce(_sum_terms, range(1, half, 2), (0.0, 0.0, 0.0))
        l4_err = abs(odd_s4 - (t_pure + t_cross + t_osc))
        c_max_lhs = 2.0 * (_Q0_PROB ** 4) + 2.0 * (_Q1_PROB ** 4) + 12.0 * (_Q0_PROB ** 2) * (_Q1_PROB ** 2)
        c_max_rhs = 1.0 + ((2.0 * _P_TILT - 1.0) ** 4)
        l4_ub_ok = odd_s4 <= c_max_rhs * prev_s4 + 1e-12
        return {
            "B": b_len,
            "l4_err": float(f"{l4_err:.3e}"),
            "l4_id_viols": 0 if (l4_err <= 1e-12 and abs(c_max_lhs - c_max_rhs) <= 1e-14 and l4_ub_ok) else 1,
            "odd_s4": float(f"{odd_s4:.6e}"),
            "ratio_s4": round(odd_s4 / prev_s4, 4) if prev_s4 > 0 else 0.0,
        }

    l4_rows = tuple(map(_eval_l4, (6, 8, 10, 12)))
    c_l4_max = 1.0 + ((2.0 * _P_TILT - 1.0) ** 4)

    # 2. Archimedean unwrapping congruence check at B = 10, m = 4.
    b_unw, m_unw = 10, 4
    mod_u = 1 << b_unw
    inv3_u = pow(3, -1, mod_u)
    p3m_u = 3 ** m_unw

    def _chk_unw(v_acc: int, mask: int) -> int:
        ones, wc = word_c_from_mask(b_unw, mask)
        if ones > m_unw:
            return v_acc
        z_b = (-wc * pow(inv3_u, ones, mod_u)) % mod_u
        lhs = (p3m_u * z_b) % mod_u
        rhs = (-(3 ** (m_unw - ones)) * wc) % mod_u
        return v_acc + (0 if lhs == rhs else 1)

    unwrap_viols = reduce(_chk_unw, range(mod_u), 0)

    # 3. Measure r = 3^m polynomial spike vs |mu_B(1)| up to B = 64.
    b_sp_list = tuple(b for b in (16, 32, 64, 128) if b <= max(32, max_spike_bits))

    def _eval_sp(b_len: int) -> Dict[str, object]:
        m_star = int(b_len * _P_TILT)
        m_cands = tuple(m for m in range(max(0, m_star - 10), m_star + 1) if (3 ** m) < (1 << b_len))

        def _pick(best: Tuple[float, int], m_val: int) -> Tuple[float, int]:
            val = abs(exact_mu_single_r(b_len, 3 ** m_val, p_val=_P_TILT))
            return (val, m_val) if val > best[0] else best

        best_val, best_m = reduce(_pick, m_cands, (0.0, 0))
        mu1 = abs(exact_mu_single_r(b_len, 1, p_val=_P_TILT))
        return {
            "B": b_len,
            "best_m": best_m,
            "max_mu_3m": float(f"{best_val:.6e}"),
            "mu_1": float(f"{mu1:.6e}"),
            "ratio_3m_over_1": float(f"{(best_val / mu1) if mu1 > 0 else 0.0:.3e}"),
        }

    sp_rows = tuple(map(_eval_sp, b_sp_list))
    last_sp = sp_rows[-1]
    spike_hit = (float(last_sp["max_mu_3m"]) > 5.0e-3) and (float(last_sp["ratio_3m_over_1"]) > 1.0e5)
    sep_rows, foil2_sep = foil2_continuation_separation((6, 8))
    return {
        "l4_id_viols": sum(int(r["l4_id_viols"]) for r in l4_rows),
        "unwrap_viols": unwrap_viols,
        "l4_max_coeff": round(c_l4_max, 6),
        "spike_barrier_hit": spike_hit,
        "max_mu_3m_topB": last_sp["max_mu_3m"],
        "mu_1_topB": last_sp["mu_1"],
        "foil2_separated": foil2_sep,
        "l4_rows": list(l4_rows),
        "spike_rows": list(sp_rows),
        "sep_rows": list(sep_rows),
    }


@dataclass(frozen=True)
class TransferCosetConfig:
    """Configuration for Wall 1 Core #592 transfer operator, coset AM-GM, & r=3^m/L^4 spike probe."""

    max_fft_bits: int = 16
    max_spike_bits: int = 64
    l_max: int = 6
    seed: int = 42


class TransferCosetProbe(Probe):
    """Wall 1 Core #592 probe verifying transfer operator, prefix rigidity, coset AM-GM, & spike/L4 barriers."""

    name = "transfer_operator_coset_amgm_and_spike_barrier"

    def run(self, config: object = None) -> ProbeResult:
        cfg = config if isinstance(config, TransferCosetConfig) else TransferCosetConfig()
        tr_res = fourier_transfer_odd_shell_and_hamming_audit(max_fft_bits=min(12, cfg.max_fft_bits))
        st_res = stopping_time_minkowski_and_bulk_ratio_audit(max_fft_bits=cfg.max_fft_bits)
        co_res = block_prefix_rigidity_and_coset_amgm_audit(l_max=cfg.l_max)
        sp_res = spike_l4_barrier_and_foil2_audit(max_spike_bits=cfg.max_spike_bits)

        zero_viols = (
            int(tr_res["rec_viols"]) == 0
            and int(tr_res["scale_viols"]) == 0
            and int(tr_res["par_viols"]) == 0
            and int(tr_res["deficit_viols"]) == 0
            and int(tr_res["all_l2_viols"]) == 0
            and int(tr_res["odd_l2_viols"]) == 0
            and int(tr_res["ham_rec_viols"]) == 0
            and int(tr_res["ham_par_viols"]) == 0
            and int(st_res["st_viols"]) == 0
            and int(st_res["mink_viols"]) == 0
            and bool(st_res["e_now_monotone_decay"])
            and int(co_res["prefix_rigidity_viols"]) == 0
            and int(co_res["diff_d1_viols"]) == 0
            and int(co_res["v1_inj_viols"]) == 0
            and int(co_res["msq_viols"]) == 0
            and int(co_res["ub_viols"]) == 0
            and bool(co_res["v0_v1_all_match"])
            and bool(co_res["rates_monotone_to_renyi"])
            and bool(co_res["l4_beats_jensen_1912"])
            and int(sp_res["l4_id_viols"]) == 0
            and int(sp_res["unwrap_viols"]) == 0
            and bool(sp_res["foil2_separated"])
        )
        barrier_hit = bool(sp_res["spike_barrier_hit"]) and (float(sp_res["l4_max_coeff"]) > 1.0)
        verdict = Verdict.PASSED if zero_viols else Verdict.KILLED
        mode = (
            "transfer_coset_amgm_cleared_spike_l4_barrier"
            if (zero_viols and barrier_hit)
            else ("transfer_coset_amgm_verified" if zero_viols else "transfer_coset_amgm_violation")
        )
        metrics = {
            "rec_viols": tr_res["rec_viols"],
            "scale_viols": tr_res["scale_viols"],
            "par_viols": tr_res["par_viols"],
            "deficit_viols": tr_res["deficit_viols"],
            "all_l2_viols": tr_res["all_l2_viols"],
            "odd_l2_viols": tr_res["odd_l2_viols"],
            "ham_rec_viols": tr_res["ham_rec_viols"],
            "ham_par_viols": tr_res["ham_par_viols"],
            "st_viols": st_res["st_viols"],
            "mink_viols": st_res["mink_viols"],
            "prefix_rigidity_viols": co_res["prefix_rigidity_viols"],
            "diff_d1_viols": co_res["diff_d1_viols"],
            "v1_inj_viols": co_res["v1_inj_viols"],
            "msq_viols": co_res["msq_viols"],
            "ub_viols": co_res["ub_viols"],
            "l4_id_viols": sp_res["l4_id_viols"],
            "unwrap_viols": sp_res["unwrap_viols"],
            "rate_l2": co_res["rate_l2"],
            "rate_l4": co_res["rate_l4"],
            "rate_l6": co_res["rate_l6"],
            "renyi2_limit": co_res["renyi2_limit"],
            "l4_max_coeff": sp_res["l4_max_coeff"],
            "max_mu_3m_topB": sp_res["max_mu_3m_topB"],
            "mu_1_topB": sp_res["mu_1_topB"],
            "last_bulk_ratio": st_res["last_bulk_ratio"],
            "spike_barrier_hit": barrier_hit,
            "foil2_separated": sp_res["foil2_separated"],
            "transfer": tr_res,
            "stopping_minkowski": st_res,
            "coset_amgm": co_res,
            "spike_l4": sp_res,
        }
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=mode,
            seed=cfg.seed,
            metrics=metrics,
        )


# APAF Bioinformatics | transfer_coset.py | Approved | 2026-12-19