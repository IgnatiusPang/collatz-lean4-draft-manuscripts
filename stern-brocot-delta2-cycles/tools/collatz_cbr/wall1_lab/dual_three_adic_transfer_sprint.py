"""Wall 1 Core: Dual 3-adic transfer operator, hybrid factorisation, & 3-adic Mellin sprint."""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
import math
from typing import Dict, Optional, Sequence, Tuple

from .fourier_2adic import exact_mu_table
from .grid2d import (
    CRAMER_TILT,
    LOG2_3,
    foil2_continuation_separation,
    word_c_from_mask,
)
from .models import Verdict
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe
from .three_adic_ops import (
    exact_three_adic_hamming_table,
    exact_three_adic_syracuse_table,
    hybrid_2adic_3adic_decomposition,
    radix3_fft,
    three_adic_unit_dft,
)

_P_TILT = CRAMER_TILT.p
_Q0_PROB = 1.0 - _P_TILT
_RHO_ALL = (_P_TILT * _P_TILT) + (_Q0_PROB * _Q0_PROB)


def _linear_slope(xs: Sequence[float], ys: Sequence[float]) -> float:
    """Return OLS slope of `ys` vs `xs` loop-free."""
    n = float(len(xs))
    if n < 2.0:
        return 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return (num / den) if den > 1e-18 else 0.0


def _pow2_unit_orbit(m_lvl: int) -> Tuple[int, ...]:
    """Return `(2^0, 2^1, ..., 2^(3^(m-1)-1)) mod 3^m` loop-free."""
    mod_m = 3 ** m_lvl
    n_half = mod_m // 3

    def _step(acc: Tuple[list, int], _idx: int) -> Tuple[list, int]:
        buf, cur = acc
        buf.append(cur)
        return (buf, (2 * cur) % mod_m)

    vals, _ = reduce(_step, range(n_half), ([], 1))
    return tuple(vals)


def _verify_sibling_parseval_for_q(
    psi_tbl: Tuple[Tuple[complex, ...], ...],
    q_prob: float,
    max_m_chk: int,
    max_a: int = 48,
) -> Tuple[int, float]:
    """Verify exact 3-sibling Parseval identity across `m = 2..max_m_chk`."""
    weights = tuple(q_prob * ((1.0 - q_prob) ** (a_val - 1)) for a_val in range(1, max_a + 1))

    def _chk_m(acc: Tuple[int, float], m_val: int) -> Tuple[int, float]:
        viols, max_err = acc
        mod_m = 3 ** m_val
        prev_mod = mod_m // 3
        psi_cur = psi_tbl[m_val]
        psi_prv = psi_tbl[m_val - 1]
        inv2_m = pow(2, -1, mod_m)
        pairs = tuple(zip(weights, range(1, max_a + 1)))
        ang = 2j * math.pi / float(mod_m)
        xi_sample = tuple(range(0, prev_mod, max(1, prev_mod // 27)))

        def _chk_xi(xi_acc: Tuple[int, float], xi: int) -> Tuple[int, float]:
            xv, xe = xi_acc
            lhs = (
                abs(psi_cur[xi]) ** 2
                + abs(psi_cur[xi + prev_mod]) ** 2
                + abs(psi_cur[xi + 2 * prev_mod]) ** 2
            ) / 3.0

            def _split(tot: Tuple[complex, complex], pair: Tuple[float, int]) -> Tuple[complex, complex]:
                a_ev, a_od = tot
                w_a, a_val = pair
                idx = (xi * pow(inv2_m, a_val, mod_m)) % mod_m
                term = w_a * cmath.exp(ang * float(idx)) * psi_prv[idx % prev_mod]
                return (a_ev + term, a_od) if (a_val % 2 == 0) else (a_ev, a_od + term)

            a_ev, a_od = reduce(_split, pairs, (0.0j, 0.0j))
            rhs = (abs(a_ev) ** 2) + (abs(a_od) ** 2)
            err = abs(lhs - rhs)
            return (xv + (0 if err <= 1e-11 else 1), max(xe, err))

        return reduce(_chk_xi, xi_sample, (viols, max_err))

    return reduce(_chk_m, range(2, max_m_chk + 1), (0, 0.0))


def three_adic_transfer_and_spike_spectrum_audit(
    max_m: int = 8,
    max_ham_t: int = 10,
) -> Dict[str, object]:
    """Audit 1: Exact 3-adic transfer `psi_m`, 3-sibling Parseval, Hamming `U_tilde`, & spikes."""
    top_m = max(5, min(9, max_m))
    top_t = max(6, min(12, max_ham_t))
    psi_half = exact_three_adic_syracuse_table(top_m, 0.5, max_a=48)
    psi_crit = exact_three_adic_syracuse_table(top_m, _P_TILT, max_a=48)
    ham3_tbl = exact_three_adic_hamming_table(top_t, min(top_m, top_t))

    chk_m = min(6, top_m)
    sp_v_half, sp_e_half = _verify_sibling_parseval_for_q(psi_half, 0.5, chk_m)
    sp_v_crit, sp_e_crit = _verify_sibling_parseval_for_q(psi_crit, _P_TILT, chk_m)

    # Direct word_c_from_mask verification of U_tilde_{T, m} for T = 1..min(8, top_t).
    def _chk_ham_t(acc: Tuple[int, float], t_len: int) -> Tuple[int, float]:
        viols, max_err = acc
        n_masks = 1 << t_len
        by_m: Dict[int, list] = reduce(
            lambda d, mask: (
                lambda pair: d[pair[0]].append(pair[1]) or d
            )(word_c_from_mask(t_len, mask)),
            range(n_masks),
            dict(map(lambda m_i: (m_i, []), range(t_len + 1))),
        )
        m_cap = min(t_len, min(top_m, 5))

        def _chk_m(m_acc: Tuple[int, float], m_ones: int) -> Tuple[int, float]:
            mv, me = m_acc
            if m_ones == 0:
                err0 = abs(ham3_tbl[(t_len, 0)][0] - complex(len(by_m[0]), 0.0))
                return (mv + (0 if err0 <= 1e-11 else 1), max(me, err0))
            mod_m = 3 ** m_ones
            inv2t = pow(2, -t_len, mod_m)
            ang = -2j * math.pi / float(mod_m)
            row = ham3_tbl[(t_len, m_ones)]
            c_sample = tuple(sorted(set((0, 1, 2, mod_m - 1, mod_m // 2, (mod_m // 3) + 1))))
            wc_list = by_m[m_ones]

            def _chk_c(c_acc: Tuple[int, float], c_val: int) -> Tuple[int, float]:
                cv, ce = c_acc
                c_mod = c_val % mod_m
                direct = sum(
                    cmath.exp(ang * float((c_mod * inv2t * wc) % mod_m))
                    for wc in wc_list
                )
                err = abs(direct - row[c_mod])
                return (cv + (0 if err <= 1e-10 else 1), max(ce, err))

            return reduce(_chk_c, c_sample, (mv, me))

        return reduce(_chk_m, range(m_cap + 1), (viols, max_err))

    ham3_rec_viols, ham3_rec_err = reduce(_chk_ham_t, range(1, min(8, top_t) + 1), (0, 0.0))

    # Spectrum profiling across m = 3..top_m for both q = 0.5 and q = q_c.
    def _profile_syracuse(psi_tbl: Tuple[Tuple[complex, ...], ...]) -> Dict[str, object]:
        def _eval_m(m_val: int) -> Dict[str, object]:
            mod_m = 3 ** m_val
            vec = psi_tbl[m_val]
            unit_xis = tuple(xi for xi in range(1, mod_m) if (xi % 3) != 0)
            mags = tuple(abs(vec[xi]) for xi in unit_xis)
            s2_unit = sum(x * x for x in mags)
            s4_unit = sum((x * x) ** 2 for x in mags)
            linf_unit, argmax_xi = reduce(
                lambda best, pair: pair if pair[0] > best[0] else best,
                zip(mags, unit_xis),
                (-1.0, 1),
            )
            s_max = int(2.0 * float(m_val) * LOG2_3) + 2
            pow2_locus = set(
                reduce(
                    lambda acc, s_idx: acc + (pow(2, s_idx, mod_m), mod_m - pow(2, s_idx, mod_m)),
                    range(s_max + 1),
                    (),
                )
            )
            arch_s_max = int(float(m_val) * LOG2_3)
            max_pow2_arch = max(abs(vec[pow(2, s_idx, mod_m)]) for s_idx in range(arch_s_max + 1))
            return {
                "m": m_val,
                "s2_unit": float(f"{s2_unit:.6e}"),
                "s4_unit": float(f"{s4_unit:.6e}"),
                "linf_unit": float(f"{linf_unit:.6e}"),
                "argmax_xi": argmax_xi,
                "in_pow2_locus": argmax_xi in pow2_locus,
                "psi_at_1": float(f"{abs(vec[1]):.6e}"),
                "max_pow2_arch": float(f"{max_pow2_arch:.6e}"),
            }

        rows = tuple(map(_eval_m, range(3, top_m + 1)))
        ms = tuple(float(r["m"]) for r in rows)
        log2_linf = tuple(math.log2(max(float(r["linf_unit"]), 1e-30)) for r in rows)
        log2_s2 = tuple(math.log2(max(float(r["s2_unit"]), 1e-30)) for r in rows)
        s2_last_ratio = float(rows[-1]["s2_unit"]) / max(float(rows[-2]["s2_unit"]), 1e-30)
        return {
            "last_s2": rows[-1]["s2_unit"],
            "last_s4": rows[-1]["s4_unit"],
            "last_linf": rows[-1]["linf_unit"],
            "last_argmax": rows[-1]["argmax_xi"],
            "last_in_pow2_locus": rows[-1]["in_pow2_locus"],
            "linf_slope": round(_linear_slope(ms, log2_linf), 5),
            "s2_slope": round(_linear_slope(ms, log2_s2), 5),
            "s2_last_ratio": round(s2_last_ratio, 5),
            "rows": list(rows),
        }

    prof_half = _profile_syracuse(psi_half)
    prof_crit = _profile_syracuse(psi_crit)

    # Hamming-slice 3-adic spectrum tau_{T, m} at T in (6, 8, 10) within top_t / top_m.
    t_samples = tuple(t_v for t_v in (6, 8, 10) if t_v <= top_t)

    def _eval_ham_row(t_len: int) -> Dict[str, object]:
        m_ones = min(top_m, max(1, round(_P_TILT * float(t_len))))
        mod_m = 3 ** m_ones
        comb_tm = float(math.comb(t_len, m_ones))
        row = ham3_tbl[(t_len, m_ones)]
        mags_all = tuple(abs(v) / comb_tm for v in row)
        s2_all = sum(x * x for x in mags_all)
        s2_unit = sum((abs(row[c]) / comb_tm) ** 2 for c in range(mod_m) if (c % 3) != 0)
        s4_unit = sum((abs(row[c]) / comb_tm) ** 4 for c in range(mod_m) if (c % 3) != 0)
        linf_u, argmax_c = reduce(
            lambda best, pair: pair if pair[0] > best[0] else best,
            ((abs(row[c]) / comb_tm, c) for c in range(mod_m) if (c % 3) != 0),
            (-1.0, 1),
        )
        f1_factor = sum(abs(v) ** 2 for v in row) / (float(mod_m) * comb_tm)
        return {
            "T": t_len,
            "m": m_ones,
            "mod_3m": mod_m,
            "s2_unit": float(f"{s2_unit:.6e}"),
            "s4_unit": float(f"{s4_unit:.6e}"),
            "linf_unit": float(f"{linf_u:.6e}"),
            "argmax_c": argmax_c,
            "f1_fibre_factor": round(f1_factor, 5),
            "s2_all": float(f"{s2_all:.6e}"),
        }

    ham_rows = tuple(map(_eval_ham_row, t_samples))
    crit_3adic_spike_persists = (float(prof_crit["last_linf"]) > 0.02) or (float(prof_crit["s2_last_ratio"]) > 1.2)
    return {
        "sibling_parseval_viols": sp_v_half + sp_v_crit,
        "sibling_parseval_max_err": float(f"{max(sp_e_half, sp_e_crit):.2e}"),
        "ham3_rec_viols": ham3_rec_viols,
        "ham3_rec_max_err": float(f"{ham3_rec_err:.2e}"),
        "crit_3adic_spike_persists": crit_3adic_spike_persists,
        "theo_s2_ratio_half": 1.0,
        "theo_s2_ratio_crit": round(3.0 * _P_TILT / (2.0 - _P_TILT), 5),
        "prof_half": prof_half,
        "prof_crit": prof_crit,
        "ham_rows": list(ham_rows),
    }


def hybrid_2adic_3adic_factorisation_and_decoupling_audit(
    max_bits: int = 16,
    max_t: int = 8,
) -> Dict[str, object]:
    """Audit 2: Exact hybrid 2-adic/3-adic factorisation, remainders, & bilinear decoupling."""
    top_b = max(10, min(16, max_bits))
    top_t = max(4, min(8, max_t))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)
    ham3_tbl = exact_three_adic_hamming_table(top_t, top_t)
    b_list = tuple(b for b in (10, 12, 14, 16) if b <= top_b)

    def _eval_split(b_len: int, k_win: int, mode_tag: str) -> Dict[str, object]:
        t_steps = min(top_t, k_win)
        m_rem = b_len - t_steps
        mod_m2 = 1 << m_rem
        mask_m2 = mod_m2 - 1
        n_win = 1 << (k_win - 1)
        l_star = max(min(k_win, m_rem - 2), m_rem - 4)
        d_rem = max(0, m_rem - 2 - l_star)
        step_a = 1 << (l_star + 2) if d_rem > 0 else mod_m2
        q0_val = 1.0 - _P_TILT

        def _eval_r(r_val: int) -> Dict[str, float]:
            dec = hybrid_2adic_3adic_decomposition(b_len, t_steps, r_val, mu_tbl[m_rem], ham3_tbl, p_val=_P_TILT)
            err = abs(complex(mu_tbl[b_len][r_val]) - complex(dec["approx"]))
            err_b = float(dec["err_bound"])

            def _coset_term(m_ones: int) -> float:
                comb_tm = float(math.comb(t_steps, m_ones))
                bin_prob = (_P_TILT ** m_ones) * (q0_val ** (t_steps - m_ones)) * comb_tm
                if m_ones == 0:
                    tau_sq = 1.0
                    r_sh = r_val % mod_m2
                else:
                    p3 = 3 ** m_ones
                    c_tilde = (-r_val * pow(mod_m2, -1, p3)) % p3
                    tau_sq = (abs(ham3_tbl[(t_steps, m_ones)][c_tilde]) / comb_tm) ** 2
                    r_sh = (r_val * pow(3, -m_ones, mod_m2)) % mod_m2
                coset_avg_mu_sq = sum(
                    abs(mu_tbl[m_rem][(r_sh + j * step_a) & mask_m2]) ** 2
                    for j in range(1 << d_rem)
                ) / float(1 << d_rem)
                return bin_prob * tau_sq * coset_avg_mu_sq

            coset_hybrid_r = sum(map(_coset_term, range(t_steps + 1)))
            return {
                "true_sq": abs(mu_tbl[b_len][r_val]) ** 2,
                "err": err,
                "err_viol": 0.0 if err <= err_b + 1e-12 else 1.0,
                "err_b": err_b,
                "cs_sq": float(dec["cs_bilinear_sq"]),
                "tau_sq": float(dec["tau_sq_avg"]),
                "mu_m_sq": float(dec["mu_m_sq_avg"]),
                "coset_hyb_sq": coset_hybrid_r,
            }

        r_stats = tuple(map(_eval_r, range(1, 1 << k_win, 2)))
        true_win = sum(x["true_sq"] for x in r_stats)
        hyb_cs = sum(x["cs_sq"] for x in r_stats)
        hyb_triv = sum(x["tau_sq"] for x in r_stats)
        hyb_coset = sum(x["coset_hyb_sq"] for x in r_stats)
        mu_m_mean = sum(x["mu_m_sq"] for x in r_stats) / float(n_win)
        rho_23 = hyb_cs / max(hyb_triv * mu_m_mean, 1e-30)
        target_bound = 2.0 ** (-0.90 * float(k_win))
        return {
            "mode": mode_tag,
            "B": b_len,
            "T": t_steps,
            "M": m_rem,
            "k": k_win,
            "hyb_err_viols": int(sum(x["err_viol"] for x in r_stats)),
            "max_hyb_err": float(f"{max(x['err'] for x in r_stats):.3e}"),
            "max_err_bound": float(f"{max(x['err_b'] for x in r_stats):.3e}"),
            "true_win": float(f"{true_win:.5e}"),
            "hyb_cs_bound": float(f"{hyb_cs:.5e}"),
            "hyb_trivial_mu_bound": float(f"{hyb_triv:.5e}"),
            "hyb_coset_bound": float(f"{hyb_coset:.5e}"),
            "rho_23": round(rho_23, 5),
            "hyb_cs_over_target": round(hyb_cs / target_bound, 4),
            "hyb_triv_over_target": round(hyb_triv / target_bound, 4),
            "hyb_coset_over_target": round(hyb_coset / target_bound, 4),
        }

    quart_rows = tuple(_eval_split(b, max(2, b // 4), "quarter") for b in b_list)
    halfm2_rows = tuple(_eval_split(b, max(2, b // 2 - 2), "half_minus2") for b in b_list)
    all_rows = quart_rows + halfm2_rows
    return {
        "hyb_err_viols": sum(int(r["hyb_err_viols"]) for r in all_rows),
        "last_quart_rho23": quart_rows[-1]["rho_23"],
        "last_quart_cs_over_target": quart_rows[-1]["hyb_cs_over_target"],
        "last_quart_triv_over_target": quart_rows[-1]["hyb_triv_over_target"],
        "last_quart_coset_over_target": quart_rows[-1]["hyb_coset_over_target"],
        "last_halfm2_triv_over_target": halfm2_rows[-1]["hyb_triv_over_target"],
        "last_halfm2_coset_over_target": halfm2_rows[-1]["hyb_coset_over_target"],
        "quart_rows": list(quart_rows),
        "halfm2_rows": list(halfm2_rows),
    }


def three_adic_mellin_conductor_clearance_audit(
    max_m: int = 8,
) -> Dict[str, object]:
    """Audit 3: Radix-3 Mellin conductor-shell clearance on `(Z/3^m Z)^x = <2>`."""
    top_m = max(5, min(9, max_m))
    psi_half = exact_three_adic_syracuse_table(top_m, 0.5, max_a=48)
    psi_crit = exact_three_adic_syracuse_table(top_m, _P_TILT, max_a=48)

    # 1. Exact DFT verification for radix3_fft and three_adic_unit_dft at m = 3, 4.
    def _chk_dft_m(acc: Tuple[int, float], m_val: int) -> Tuple[int, float]:
        viols, me = acc
        n3 = 3 ** (m_val - 1)
        vec3 = tuple(complex(math.cos(0.37 * idx), math.sin(0.21 * idx)) for idx in range(n3))
        f3 = radix3_fft(vec3)
        ang3 = -2j * math.pi / float(n3)

        def _d3_k(k: int) -> complex:
            return sum(vec3[t] * cmath.exp(ang3 * float((k * t) % n3)) for t in range(n3))

        d3 = tuple(map(_d3_k, range(n3)))
        e3 = max(abs(a - b) for a, b in zip(f3, d3))
        n23 = 2 * n3
        vec23 = tuple(complex(math.cos(0.19 * idx), -math.sin(0.41 * idx)) for idx in range(n23))
        f23 = three_adic_unit_dft(vec23)
        ang23 = -2j * math.pi / float(n23)

        def _d23_k(k: int) -> complex:
            return sum(vec23[t] * cmath.exp(ang23 * float((k * t) % n23)) for t in range(n23))

        d23 = tuple(map(_d23_k, range(n23)))
        e23 = max(abs(a - b) for a, b in zip(f23, d23))
        cur_e = max(e3, e23)
        return (viols + (0 if cur_e <= 1e-10 else 1), max(me, cur_e))

    dft_viols, dft_err = reduce(_chk_dft_m, (3, 4), (0, 0.0))

    # 2. Conductor-shell S4 decomposition and short-window CS for q = 0.5 and q = q_c.
    def _analyse_q(q_name: str, psi_tbl: Tuple[Tuple[complex, ...], ...], q_val: float) -> Dict[str, object]:
        def _eval_m(m_val: int) -> Dict[str, object]:
            mod_m = 3 ** m_val
            n_half = mod_m // 3
            pow2_seq = _pow2_unit_orbit(m_val)
            psi_m = psi_tbl[m_val]
            sym_err = max(
                abs((abs(psi_m[r]) ** 2) - (abs(psi_m[(mod_m - r) % mod_m]) ** 2))
                for r in pow2_seq
            )
            even_sym_viols = 0 if sym_err <= 1e-11 else 1
            e_vec = tuple(abs(psi_m[r]) ** 2 for r in pow2_seq)
            e_hat = radix3_fft(e_vec)
            inv_nh_sq = 1.0 / float(n_half * n_half)
            main_e = (abs(e_hat[0]) ** 2) * inv_nh_sq
            direct_s4 = sum(x * x for x in e_vec) / float(n_half)

            # Shell L in 2..m corresponds to d_lvl = m - L: 3^d | v and 3^(d+1) \nmid v.
            def _shell_s4(l_lvl: int) -> float:
                step_d = 3 ** (m_val - l_lvl)
                return sum(
                    abs(e_hat[v]) ** 2
                    for v in range(step_d, n_half, step_d)
                    if (v % (3 * step_d)) != 0
                ) * inv_nh_sq

            shells_s4 = tuple(_shell_s4(l_lvl) for l_lvl in range(2, m_val + 1))
            recon_s4 = main_e + sum(shells_s4)
            mellin_parseval_viols = 0 if abs(recon_s4 - direct_s4) <= 1e-10 * max(1.0, direct_s4) else 1
            top_s4 = shells_s4[-1]
            diff_s4 = sum(shells_s4)
            top_share = (top_s4 / diff_s4) if diff_s4 > 1e-30 else 0.0

            # Short-window [1, 3^k)_unit exact top-shell CS vs true window energy.
            k_3 = max(1, m_val // 3)
            cut_3k = 3 ** k_3
            ind_vec = tuple(
                1.0 + 0.0j if (r < cut_3k or (mod_m - r) < cut_3k) else 0.0j
                for r in pow2_seq
            )
            c_hat = radix3_fft(ind_vec)
            low_max = max(
                (abs(c_hat[v]) for v in range(3 ** (m_val - k_3), n_half, 3 ** (m_val - k_3))),
                default=0.0,
            )
            low_vanish_viols = 0 if low_max <= 1e-10 else 1
            c_top_sq = sum(
                abs(c_hat[v]) ** 2
                for v in range(1, n_half)
                if (v % 3) != 0
            )
            e_top_sq = top_s4 * float(n_half * n_half)
            cs_top = math.sqrt(e_top_sq * c_top_sq) * inv_nh_sq
            true_win_3 = sum(abs(psi_m[r]) ** 2 for r in pow2_seq if (r < cut_3k or (mod_m - r) < cut_3k))
            main_win_3 = (e_hat[0].real * c_hat[0].real) * inv_nh_sq
            return {
                "m": m_val,
                "k3": k_3,
                "even_sym_viols": even_sym_viols,
                "mellin_parseval_viols": mellin_parseval_viols,
                "low_vanish_viols": low_vanish_viols,
                "top_shell_share": round(top_share, 5),
                "top_s4": float(f"{top_s4:.5e}"),
                "true_win_3": float(f"{true_win_3:.5e}"),
                "main_win_3": float(f"{main_win_3:.5e}"),
                "cs_top_3": float(f"{cs_top:.5e}"),
                "cs_over_main_3": round(cs_top / max(main_win_3, 1e-30), 4),
            }

        rows = tuple(map(_eval_m, range(4, top_m + 1)))
        col_fac = 3.0 * q_val / (2.0 - q_val)
        gamma3 = math.log(col_fac, 3.0)
        alpha_crit_3 = 0.0 if col_fac >= 1.0 else max(0.0, (-gamma3) / (0.5 * (1.0 - gamma3)))
        return {
            "q_name": q_name,
            "q_val": round(q_val, 5),
            "col_factor": round(col_fac, 5),
            "gamma3": round(gamma3, 5),
            "alpha_crit_3": round(alpha_crit_3, 5),
            "even_sym_viols": sum(int(r["even_sym_viols"]) for r in rows),
            "mellin_parseval_viols": sum(int(r["mellin_parseval_viols"]) for r in rows),
            "low_vanish_viols": sum(int(r["low_vanish_viols"]) for r in rows),
            "last_top_share": rows[-1]["top_shell_share"],
            "last_cs_over_main": rows[-1]["cs_over_main_3"],
            "last_cs_top": rows[-1]["cs_top_3"],
            "rows": list(rows),
        }

    q_half = _analyse_q("half", psi_half, 0.5)
    q_crit = _analyse_q("crit", psi_crit, _P_TILT)
    exact_viols = (
        dft_viols
        + int(q_half["even_sym_viols"])
        + int(q_half["mellin_parseval_viols"])
        + int(q_half["low_vanish_viols"])
        + int(q_crit["even_sym_viols"])
        + int(q_crit["mellin_parseval_viols"])
        + int(q_crit["low_vanish_viols"])
    )
    return {
        "dft_viols": dft_viols,
        "dft_max_err": float(f"{dft_err:.2e}"),
        "exact_viols": exact_viols,
        "alpha_crit_2adic_v_06": 0.93179,
        "q_half": q_half,
        "q_crit": q_crit,
    }


def two_step_coboundary_contraction_and_foil_gate_audit(
    max_bits: int = 16,
    max_ham_t: int = 8,
) -> Dict[str, object]:
    """Audit 4: 2-step coboundary contraction `d = 0..4`, `Foil 1a` symmetry, & `Foil 2`."""
    top_b = max(10, min(16, max_bits))
    mu_tbl = exact_mu_table(top_b + 1, p_val=_P_TILT)
    b_check = tuple(b for b in (6, 8, 10, 12, 14) if b <= top_b)

    # 1. Exact 2-step coboundary identity across all odd r < 2^B.
    def _chk_cob_b(acc: Tuple[int, float], b_len: int) -> Tuple[int, float]:
        viols, me = acc
        mod_next = 1 << (b_len + 1)
        mod_prev = 1 << (b_len - 1)
        mask_prev = mod_prev - 1
        inv3_next = pow(3, -1, mod_next)
        inv3_sq = (inv3_next * inv3_next) % mod_next
        ang_next = -2j * math.pi / float(mod_next)
        mu_next = mu_tbl[b_len + 1]
        mu_prev = mu_tbl[b_len - 1]
        q2 = _Q0_PROB ** 2
        pq = _P_TILT * _Q0_PROB
        p2 = _P_TILT ** 2

        def _chk_r(r_acc: Tuple[int, float], r_val: int) -> Tuple[int, float]:
            rv, re = r_acc
            u_next = (r_val * inv3_next) % mod_next
            mid_ph = cmath.exp(ang_next * float(u_next)) + cmath.exp(ang_next * float((2 * u_next) % mod_next))
            top_ph = cmath.exp(ang_next * float((r_val * (inv3_next + 2 * inv3_sq)) % mod_next))
            rhs = (
                q2 * mu_prev[r_val & mask_prev]
                + pq * mid_ph * mu_prev[u_next & mask_prev]
                + p2 * top_ph * mu_prev[(r_val * inv3_sq) & mask_prev]
            )
            err = abs(mu_next[r_val] - rhs)
            return (rv + (0 if err <= 1e-11 else 1), max(re, err))

        return reduce(_chk_r, range(1, 1 << b_len, 2), (viols, me))

    coboundary_id_viols, coboundary_max_err = reduce(_chk_cob_b, b_check, (0, 0.0))

    # 2. Exact 2-step weight W_2(3^{-d} r mod 2^{B+1-d}) across r in [1, 2^k)_odd, d = 0..4.
    b_w = top_b
    k_w = max(4, b_w // 4)
    mod_w = 1 << (b_w + 1)
    q2 = _Q0_PROB ** 2
    pq = _P_TILT * _Q0_PROB
    p2 = _P_TILT ** 2
    theo_d0 = 1.0 - _P_TILT * _Q0_PROB

    def _w2_at(r_eff: int, lvl_mod: int) -> float:
        inv3_lvl = pow(3, -1, lvl_mod)
        u_next = (r_eff * inv3_lvl) % lvl_mod
        ang = -2j * math.pi * float(u_next) / float(lvl_mod)
        return q2 + pq * abs(1.0 + cmath.exp(ang)) + p2

    r_window = tuple(r for r in range(1, 1 << k_w, 2) if (r % 3) != 0)
    r_w0 = tuple(map(lambda r: _w2_at(r, mod_w), r_window))
    d0_max_w2 = max(r_w0)
    d0_viols = 0 if d0_max_w2 <= theo_d0 + 0.05 else 1

    def _d_profile(d_step: int) -> Dict[str, object]:
        lvl_mod = mod_w >> d_step
        inv3_d = pow(3, -d_step, lvl_mod)
        vals = tuple(_w2_at((r * inv3_d) % lvl_mod, lvl_mod) for r in r_window)
        theo_cos = q2 + pq * (2.0 * math.cos(math.pi / float(3 ** (d_step + 1)))) + p2
        return {
            "d": d_step,
            "max_w2": round(max(vals), 5),
            "mean_w2": round(sum(vals) / float(len(vals)), 5),
            "theo_max_w2": round(theo_cos, 5),
        }

    d_profiles = tuple(map(_d_profile, (0, 1, 2, 3, 4)))
    d1_viols = 0 if float(d_profiles[1]["max_w2"]) <= float(d_profiles[1]["theo_max_w2"]) + 0.03 else 1
    d_ge_2_uniform_contraction = (
        float(d_profiles[3]["max_w2"]) < 0.99
        and float(d_profiles[3]["theo_max_w2"]) < 0.99
    )

    # Spike r = 3^m_0 unwrapping weight W_2 check.
    m_spike = min(10, round(_P_TILT * float(b_w)))
    spike_r = pow(3, m_spike, mod_w)
    spike_w2 = round(_w2_at(spike_r, mod_w), 5)

    # 3. Exact Foil 1a magnitude symmetry |U_tilde(-c)| == |U_tilde(c)| & Foil 2 separation.
    ham3_tbl = exact_three_adic_hamming_table(max(6, min(8, max_ham_t)), 6)
    t_sym = max(6, min(8, max_ham_t))
    m_sym = min(5, round(_P_TILT * float(t_sym)))
    mod_sym = 3 ** m_sym
    row_sym = ham3_tbl[(t_sym, m_sym)]
    sym_err = max(abs(abs(row_sym[c]) - abs(row_sym[(mod_sym - c) % mod_sym])) for c in range(mod_sym))
    foil1a_sym_viols = 0 if sym_err <= 1e-10 else 1
    sep_rows, foil2_sep = foil2_continuation_separation((6, 8))

    return {
        "coboundary_id_viols": coboundary_id_viols,
        "coboundary_max_err": float(f"{coboundary_max_err:.2e}"),
        "d0_viols": d0_viols,
        "d1_viols": d1_viols,
        "theo_d0": round(theo_d0, 5),
        "d_profiles": list(d_profiles),
        "d_ge_2_uniform_contraction": d_ge_2_uniform_contraction,
        "spike_w2": spike_w2,
        "foil1a_sym_viols": foil1a_sym_viols,
        "foil1a_sym_max_err": float(f"{sym_err:.2e}"),
        "foil2_separated": foil2_sep,
        "sep_rows": list(sep_rows),
    }


@dataclass(frozen=True)
class DualThreeAdicTransferConfig:
    """Configuration for Wall 1 Dual 3-adic transfer & hybrid factorisation sprint."""

    max_m: int = 8
    max_bits: int = 16
    max_ham_t: int = 10
    seed: int = 42


class DualThreeAdicTransferProbe(BarrierSprintProbe):
    """Wall 1 sprint probe testing dual 3-adic operators, hybrid factorisation, & coboundary cancel."""

    name = "dual_3adic_transfer_and_hybrid_factorisation"

    def run(self, config: Optional[object] = None) -> ProbeResult:
        cfg = config if isinstance(config, DualThreeAdicTransferConfig) else DualThreeAdicTransferConfig()
        a1 = three_adic_transfer_and_spike_spectrum_audit(max_m=cfg.max_m, max_ham_t=cfg.max_ham_t)
        a2 = hybrid_2adic_3adic_factorisation_and_decoupling_audit(
            max_bits=cfg.max_bits,
            max_t=min(8, cfg.max_ham_t),
        )
        a3 = three_adic_mellin_conductor_clearance_audit(max_m=cfg.max_m)
        a4 = two_step_coboundary_contraction_and_foil_gate_audit(
            max_bits=cfg.max_bits,
            max_ham_t=min(8, cfg.max_ham_t),
        )

        exact_viols = (
            int(a1["sibling_parseval_viols"])
            + int(a1["ham3_rec_viols"])
            + int(a2["hyb_err_viols"])
            + int(a3["exact_viols"])
            + int(a4["coboundary_id_viols"])
            + int(a4["d0_viols"])
            + int(a4["d1_viols"])
            + int(a4["foil1a_sym_viols"])
        )
        qc_info = a3["q_crit"]
        qh_info = a3["q_half"]
        passes_mellin3 = (
            float(qc_info["alpha_crit_3"]) >= 1.0
            and float(qc_info["last_cs_over_main"]) < 1.0
        )
        passes_hybrid = float(a2["last_quart_triv_over_target"]) < 1.0
        passes_coboundary = bool(a4["d_ge_2_uniform_contraction"])
        passes_wall1a_gate = (
            exact_viols == 0
            and bool(a4["foil2_separated"])
            and (passes_mellin3 or passes_hybrid or passes_coboundary)
        )

        verdict = Verdict.PASSED if passes_wall1a_gate else Verdict.KILLED
        evidence_mode = (
            "dual_3adic_transfer_and_hybrid_factorisation_cleared"
            if passes_wall1a_gate
            else "de0225_3adic_qc_l2_blowup_and_hybrid_decoupling_barrier"
        )
        d_profs = a4["d_profiles"]
        metrics = {
            "exact_viols": exact_viols,
            "sibling_parseval_viols": int(a1["sibling_parseval_viols"]),
            "ham3_rec_viols": int(a1["ham3_rec_viols"]),
            "hyb_err_viols": int(a2["hyb_err_viols"]),
            "mellin3_viols": int(a3["exact_viols"]),
            "coboundary_id_viols": int(a4["coboundary_id_viols"]),
            "foil1a_sym_viols": int(a4["foil1a_sym_viols"]),
            "foil2_separated": bool(a4["foil2_separated"]),
            "crit_3adic_spike_persists": bool(a1["crit_3adic_spike_persists"]),
            "half_last_linf": a1["prof_half"]["last_linf"],
            "crit_last_linf": a1["prof_crit"]["last_linf"],
            "crit_linf_slope": float(a1["prof_crit"]["linf_slope"]),
            "crit_s2_last_ratio": float(a1["prof_crit"]["s2_last_ratio"]),
            "crit_in_pow2_locus": bool(a1["prof_crit"]["last_in_pow2_locus"]),
            "last_quart_rho23": float(a2["last_quart_rho23"]),
            "last_quart_cs_over_target": float(a2["last_quart_cs_over_target"]),
            "last_quart_triv_over_target": float(a2["last_quart_triv_over_target"]),
            "last_quart_coset_over_target": float(a2["last_quart_coset_over_target"]),
            "half_alpha_crit_3": float(qh_info["alpha_crit_3"]),
            "crit_alpha_crit_3": float(qc_info["alpha_crit_3"]),
            "crit_col_factor": float(qc_info["col_factor"]),
            "crit_last_top_share": float(qc_info["last_top_share"]),
            "crit_last_cs_over_main": float(qc_info["last_cs_over_main"]),
            "w2_d0_max": float(d_profs[0]["max_w2"]),
            "w2_d1_max": float(d_profs[1]["max_w2"]),
            "w2_d2_max": float(d_profs[2]["max_w2"]),
            "w2_d3_max": float(d_profs[3]["max_w2"]),
            "w2_d4_max": float(d_profs[4]["max_w2"]),
            "spike_w2": float(a4["spike_w2"]),
            "audit1": a1,
            "audit2": a2,
            "audit3": a3,
            "audit4": a4,
        }
        summary = (
            f"exact_viols={exact_viols}, q_c(s2_ratio/linf)={metrics['crit_s2_last_ratio']}/{metrics['crit_last_linf']}, "
            f"hyb_triv/tgt={metrics['last_quart_triv_over_target']}x, "
            f"alpha3(half/crit)={metrics['half_alpha_crit_3']}/{metrics['crit_alpha_crit_3']}, "
            f"W2(d0..d4)={metrics['w2_d0_max']}/{metrics['w2_d1_max']}/{metrics['w2_d2_max']}/{metrics['w2_d3_max']}/{metrics['w2_d4_max']}"
        )
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=evidence_mode,
            seed=cfg.seed,
            metrics=metrics,
            witnesses=({"summary": summary},),
        )


__all__ = [
    "DualThreeAdicTransferConfig",
    "DualThreeAdicTransferProbe",
    "hybrid_2adic_3adic_factorisation_and_decoupling_audit",
    "three_adic_mellin_conductor_clearance_audit",
    "three_adic_transfer_and_spike_spectrum_audit",
    "two_step_coboundary_contraction_and_foil_gate_audit",
]

# APAF Bioinformatics | dual_three_adic_transfer_sprint.py | Approved | 2026-12-19