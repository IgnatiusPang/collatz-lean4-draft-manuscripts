"""Reusable multi-horizon target-shell, Benford-Furstenberg, & kappa-circuit LTE ops."""

from __future__ import annotations

from dataclasses import dataclass

import cmath
from functools import reduce
from itertools import chain
import math
from typing import Dict, Sequence, Tuple

from .fourier_2adic import exact_mu_table_ac, interval_fourier_coeff, radix2_fft
from .grid2d import (
    LOG2_DIV_LOG3,
    LOG2_DIV_LOG5,
    foil2_continuation_separation,
    strict_ballot_words_exact,
    v2,
    v3,
)

_CF_CONVERGENT_M = (1, 2, 5, 12, 41)


def _strict_ballot_words_ac(b_len: int, a_mult: int, c_shift: int) -> Tuple[Tuple[int, int, int], ...]:
    """Enumerate strict-ballot words for `(a_mult, c_shift)` at length `b_len` loop-free."""
    if b_len <= 0:
        return ((0, 0, 0),)
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    if a_mult == 3:
        base_words = strict_ballot_words_exact(b_len)
        return tuple(map(lambda it: (it[0], it[1], (c_shift * it[2]) & mask_b), base_words))

    pow_a_tbl = tuple(pow(a_mult, j) for j in range(b_len + 2))
    inv_a_tbl = tuple(pow(pow_a_tbl[j] % mod_b, -1, mod_b) for j in range(b_len + 1))

    def _expand(state: Tuple[int, int], pow2_t: int, pow2_next: int) -> Tuple[Tuple[int, int], ...]:
        ones, c_val = state
        b0 = ((ones, c_val),) if pow_a_tbl[ones] > pow2_next else ()
        b1 = ((ones + 1, a_mult * c_val + pow2_t),) if pow_a_tbl[ones + 1] > pow2_next else ()
        return b0 + b1

    def _step(cur: Tuple[Tuple[int, int], ...], t_idx: int) -> Tuple[Tuple[int, int], ...]:
        pow2_t = 1 << t_idx
        pow2_next = pow2_t << 1
        return tuple(chain.from_iterable(map(lambda st: _expand(st, pow2_t, pow2_next), cur)))

    end_states = reduce(_step, range(b_len), ((0, 0),))
    return tuple(
        map(
            lambda st: (st[0], st[1], (-c_shift * inv_a_tbl[st[0]] * st[1]) & mask_b),
            end_states,
        )
    )


def _mark_prob_slot(buf: list, slot: int, wt: float) -> list:
    buf[slot] += wt
    return buf


def _ballot_spectrum_from_words(
    words: Tuple[Tuple[int, int, int], ...],
    l_len: int,
) -> Tuple[Tuple[complex, ...], Tuple[float, ...], int]:
    """Build exact normalised strict-ballot spectrum `mu_L^{bal}` and physical weights."""
    mod_l = 1 << l_len
    mask_l = mod_l - 1
    n_bal = len(words)
    wt = 1.0 / float(n_bal) if n_bal > 0 else 0.0
    prob_vec = reduce(
        lambda buf, it: _mark_prob_slot(buf, it[2] & mask_l, wt),
        words,
        [0.0] * mod_l,
    )
    fft_pos = radix2_fft(tuple(complex(v, 0.0) for v in prob_vec))
    mu_bal = tuple(v.conjugate() for v in fft_pos)
    return mu_bal, tuple(prob_vec), n_bal


def _eval_target_shell_pair(
    b_len: int,
    l_len: int,
    base_words: Tuple[Tuple[int, int, int], ...],
) -> Dict[str, object]:
    """Compute exact multi-horizon shifted target-shell `[2^B, 2^(B+1))` spectrum inside `Z/2^L Z`."""
    mod_l = 1 << l_len
    mask_l = mod_l - 1
    lo = 1 << b_len
    width = lo
    hi = lo << 1
    gap = l_len - b_len
    main_term = float(width) / float(mod_l)
    inv_mod = 1.0 / float(mod_l)

    words_pos = base_words
    words_neg = tuple(map(lambda it: (it[0], it[1], (-it[2]) & mask_l), base_words))
    mu_pos, prob_pos, n_bal = _ballot_spectrum_from_words(words_pos, l_len)
    mu_neg, prob_neg, _ = _ballot_spectrum_from_words(words_neg, l_len)
    mu_cram = exact_mu_table_ac(l_len, LOG2_DIV_LOG3, 3, 1)

    t_ind = ((0.0 + 0.0j,) * lo) + ((1.0 + 0.0j,) * width) + ((0.0 + 0.0j,) * (mod_l - hi))
    ib_ind = ((1.0 + 0.0j,) * width) + ((0.0 + 0.0j,) * (mod_l - width))
    t_minus = tuple(v.conjugate() for v in radix2_fft(t_ind))
    ib_minus = tuple(v.conjugate() for v in radix2_fft(ib_ind))

    two_pi_lo = -2.0j * math.pi * float(lo) / float(mod_l)
    active_r = tuple(r for r in range(1, mod_l) if v2(r) < gap)
    dead_r = tuple(r for r in range(1, mod_l) if v2(r) >= gap)

    low_cond_err = max((abs(t_minus[r]) for r in dead_r), default=0.0)
    iv_err = max(
        abs((t_minus[r] * inv_mod) - interval_fourier_coeff(mod_l, lo, width, r))
        for r in range(mod_l)
    )
    shift_err = max(
        abs(t_minus[r] - (cmath.exp(two_pi_lo * float(r)) * ib_minus[r]))
        for r in range(mod_l)
    )
    conj_err = max(abs(mu_neg[r] - mu_pos[r].conjugate()) for r in range(mod_l))

    p_pos_phys = sum(prob_pos[lo:hi])
    p_neg_phys = sum(prob_neg[lo:hi])
    surv_pos = round(p_pos_phys * float(n_bal))
    surv_neg = round(p_neg_phys * float(n_bal))

    def _level_stats(j_lev: int) -> Tuple[float, float, float]:
        r_lev = tuple(r for r in active_r if v2(r) == j_lev)
        cs_j = inv_mod * math.sqrt(
            sum(abs(mu_pos[r]) ** 2 for r in r_lev) * sum(abs(t_minus[r]) ** 2 for r in r_lev)
        )
        cram_j = inv_mod * math.sqrt(
            sum(abs(mu_cram[r]) ** 2 for r in r_lev) * sum(abs(t_minus[r]) ** 2 for r in r_lev)
        )
        signed_j = inv_mod * sum((mu_pos[r] * t_minus[r].conjugate()).real for r in r_lev)
        return cs_j, cram_j, signed_j

    level_rows = tuple(map(_level_stats, range(gap)))
    tgt_cs = sum(row[0] for row in level_rows)
    cram_tgt_cs = sum(row[1] for row in level_rows)
    max_level_cs = max((row[0] for row in level_rows), default=0.0)
    signed_delta = sum(row[2] for row in level_rows)
    tgt_l1 = inv_mod * sum(abs(mu_pos[r]) * abs(t_minus[r]) for r in active_r)
    cram_tgt_l1 = inv_mod * sum(abs(mu_cram[r]) * abs(t_minus[r]) for r in active_r)

    parseval_pos_err = abs(p_pos_phys - (main_term + signed_delta))
    im_pair = inv_mod * sum(mu_pos[r].imag * t_minus[r].imag for r in active_r)
    re_pair = main_term + inv_mod * sum(mu_pos[r].real * t_minus[r].real for r in active_r)
    f1a_im_err = abs(0.5 * (p_pos_phys - p_neg_phys) - im_pair)
    f1a_re_err = abs(0.5 * (p_pos_phys + p_neg_phys) - re_pair)

    t_sq_tot = sum(abs(t_minus[r]) ** 2 for r in active_r)
    t_im_sq = sum(t_minus[r].imag ** 2 for r in active_r)
    im_energy_share = (t_im_sq / t_sq_tot) if t_sq_tot > 0.0 else 0.0
    f1a_gap = abs(p_pos_phys - p_neg_phys)

    return {
        "b_len": b_len,
        "l_len": l_len,
        "gap": gap,
        "n_bal": n_bal,
        "surv_pos": surv_pos,
        "surv_neg": surv_neg,
        "main_term": main_term,
        "p_pos_phys": p_pos_phys,
        "p_neg_phys": p_neg_phys,
        "tgt_cs_over_main": tgt_cs / main_term,
        "tgt_l1_over_main": tgt_l1 / main_term,
        "max_level_cs_over_main": max_level_cs / main_term,
        "signed_delta_over_main": signed_delta / main_term,
        "cram_tgt_cs_over_main": cram_tgt_cs / main_term,
        "cram_tgt_l1_over_main": cram_tgt_l1 / main_term,
        "im_energy_share": im_energy_share,
        "f1a_gap_over_main": f1a_gap / main_term,
        "low_cond_err": low_cond_err,
        "iv_err": iv_err,
        "shift_err": shift_err,
        "conj_err": conj_err,
        "parseval_pos_err": parseval_pos_err,
        "f1a_im_err": f1a_im_err,
        "f1a_re_err": f1a_re_err,
    }


def target_shell_conductor_spectrum_profile(max_horizon_l: int = 14) -> Dict[str, object]:
    """Audit 1 profile: shifted `[2^B, 2^(B+1))` inside `Z/2^L Z` conductor spectrum & Foil 1a Im-pairing."""
    cap_l = max(8, min(14, max_horizon_l))
    cand_pairs = (
        (4, 8),
        (4, 12),
        (5, 10),
        (5, 14),
        (6, 12),
        (6, 14),
        (7, 14),
        (8, 12),
        (8, 14),
    )
    pairs = tuple(p for p in cand_pairs if p[1] <= cap_l) or ((4, 8),)
    distinct_ls = sorted(set(p[1] for p in pairs))
    words_cache: Dict[int, Tuple[Tuple[int, int, int], ...]] = dict(
        map(lambda l_val: (l_val, strict_ballot_words_exact(l_val)), distinct_ls)
    )
    rows = tuple(map(lambda pr: _eval_target_shell_pair(pr[0], pr[1], words_cache[pr[1]]), pairs))

    f5_b = 5 if cap_l >= 10 else 4
    f5_l = 2 * f5_b
    words_f5 = _strict_ballot_words_ac(f5_l, 5, 1)
    f5_row = _eval_target_shell_pair(f5_b, f5_l, words_f5)
    match_3p1 = next(r for r in rows if int(r["b_len"]) == f5_b and int(r["l_len"]) == f5_l)
    _, seq_sep = foil2_continuation_separation((6, 8))
    foil2_sep = seq_sep and (int(f5_row["surv_pos"]) > int(match_3p1["surv_pos"]))

    low_cond_viols = sum(1 for r in rows if float(r["low_cond_err"]) > 1e-10)
    iv_viols = sum(1 for r in rows if float(r["iv_err"]) > 1e-10)
    shift_viols = sum(1 for r in rows if float(r["shift_err"]) > 1e-10)
    conj_viols = sum(1 for r in rows if float(r["conj_err"]) > 1e-10)
    parseval_viols = sum(1 for r in rows if float(r["parseval_pos_err"]) > 1e-10)
    f1a_im_viols = sum(1 for r in rows if float(r["f1a_im_err"]) > 1e-10)
    f1a_re_viols = sum(1 for r in rows if float(r["f1a_re_err"]) > 1e-10)
    f5_viols = 1 if (float(f5_row["parseval_pos_err"]) > 1e-10 or float(f5_row["low_cond_err"]) > 1e-10) else 0

    row_l2b = tuple(r for r in rows if int(r["l_len"]) == 2 * int(r["b_len"]))
    row_b5_seq = tuple(r for r in rows if int(r["b_len"]) == 5) or (rows[0],)
    last_row = rows[-1]

    return {
        "rows": list(rows),
        "f5_row": f5_row,
        "foil2_separated": foil2_sep,
        "low_cond_viols": low_cond_viols,
        "iv_viols": iv_viols,
        "shift_viols": shift_viols,
        "conj_viols": conj_viols,
        "parseval_viols": parseval_viols,
        "f1a_im_viols": f1a_im_viols,
        "f1a_re_viols": f1a_re_viols,
        "f5_viols": f5_viols,
        "l2b_first_tgt_cs_ratio": float(row_l2b[0]["tgt_cs_over_main"]),
        "l2b_last_tgt_cs_ratio": float(row_l2b[-1]["tgt_cs_over_main"]),
        "l2b_last_cram_cs_ratio": float(row_l2b[-1]["cram_tgt_cs_over_main"]),
        "b5_growth_ratios": [float(r["tgt_cs_over_main"]) for r in row_b5_seq],
        "last_b": int(last_row["b_len"]),
        "last_l": int(last_row["l_len"]),
        "last_tgt_cs_ratio": float(last_row["tgt_cs_over_main"]),
        "last_tgt_l1_ratio": float(last_row["tgt_l1_over_main"]),
        "last_f1a_gap_ratio": float(last_row["f1a_gap_over_main"]),
        "last_im_share": float(last_row["im_energy_share"]),
        "cs_sub_unit": all(float(r["tgt_cs_over_main"]) < 1.0 for r in row_b5_seq) and len(row_b5_seq) >= 2,
    }


def _safe_int_log2(val: int) -> float:
    """Return accurate `log2(val)` for arbitrary-size positive Python int."""
    e = val.bit_length() - 1
    top = max(0, e - 53)
    scaled = math.ldexp(float(val >> top), -(e - top))
    return float(e) + math.log2(scaled)


def _safe_log2_one_plus_ratio(num: int, den: int) -> float:
    """Return accurate `log2(1 + num / den)` for arbitrary-size ints without OverflowError."""
    hi = max(abs(num), abs(den), 1).bit_length()
    shift = max(0, hi - 900)
    r_val = float(num >> shift) / float(den >> shift)
    return math.log1p(r_val) / math.log(2.0)


def _exact_floor_log_base(val: int, base: int) -> int:
    """Return exact integer `floor(log_{base}(val))` loop-free."""
    if base == 2:
        return val.bit_length() - 1
    est = int(math.log(float(val), float(base))) if val.bit_length() <= 900 else int(
        _safe_int_log2(val) / math.log2(float(base))
    )
    cands = tuple(max(0, est + d) for d in (-2, -1, 0, 1, 2))
    return next(k for k in cands if (base ** k) <= val < (base ** (k + 1)))


def _frac_log_base(val: int, base: int) -> float:
    """Return exact fractional part `{log_{base}(val)} in [0, 1)`."""
    if base == 2:
        e = val.bit_length() - 1
        top = max(0, e - 53)
        frac = math.log2(math.ldexp(float(val >> top), -(e - top)))
        return frac if frac < 1.0 else 0.0
    k = _exact_floor_log_base(val, base)
    val_f = _safe_int_log2(val) / math.log2(float(base))
    diff = val_f - float(k)
    return min(max(diff, 0.0), 1.0 - 1e-15)


def _benford_harmonic(h: int) -> complex:
    """Return exact Benford Fourier coefficient `ln(2) / (ln(2) + 2*pi*i*h)` on `[0, 1)`."""
    ln2 = math.log(2.0)
    return complex(ln2, 0.0) / complex(ln2, 2.0 * math.pi * float(h))


def _trace_strict_ballot_seed(
    x0: int,
    horizon_l: int,
    a_mult: int,
    c_shift: int,
    pow_a_tbl: Sequence[int],
    pow2_tbl: Sequence[int],
) -> Tuple[bool, Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]:
    """Trace `x0` over `L` steps; return `(ok, xs, ms, wcs)` loop-free."""
    def _step(
        acc: Tuple[bool, int, int, int, Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]],
        t_idx: int,
    ) -> Tuple[bool, int, int, int, Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]:
        ok, x_cur, m_cur, wc_cur, xs, ms, wcs = acc
        if not ok:
            return acc
        bit = x_cur & 1
        nxt_x = (a_mult * x_cur + c_shift) >> 1 if bit == 1 else (x_cur >> 1)
        nxt_m = m_cur + bit
        if pow_a_tbl[nxt_m] <= pow2_tbl[t_idx + 1]:
            return (False, nxt_x, nxt_m, wc_cur, xs, ms, wcs)
        nxt_wc = (a_mult * wc_cur + pow2_tbl[t_idx]) if bit == 1 else wc_cur
        return (True, nxt_x, nxt_m, nxt_wc, xs + (nxt_x,), ms + (nxt_m,), wcs + (nxt_wc,))

    init = (True, x0, 0, 0, (x0,), (0,), (0,))
    ok, _x_end, _m_end, _wc_end, xs, ms, wcs = reduce(_step, range(horizon_l), init)
    return ok, xs, ms, wcs


def _benford_stats_for_shell(
    b_len: int,
    horizon_l: int,
    a_mult: int,
    c_shift: int,
) -> Dict[str, object]:
    """Compute Benford discrepancy, Furstenberg foliation, & convergent valleys for `W_B(L)`."""
    lo = (1 << b_len) + 1
    hi = 1 << (b_len + 1)
    odd_seeds = range(lo, hi, 2)
    pow_a_tbl = tuple(pow(a_mult, j) for j in range(horizon_l + 2))
    pow2_tbl = tuple(1 << t for t in range(horizon_l + 2))
    log2_a = math.log2(float(a_mult))
    h_vals = tuple(range(1, 9))
    benf_targets = tuple(_benford_harmonic(h) for h in h_vals)

    # Whole-shell Benford check at t = 0 across all 2^(B-1) odd seeds.
    theta0_all = tuple(_frac_log_base(x0, 2) for x0 in odd_seeds)
    n_shell = float(len(theta0_all))

    def _mean_exp(thetas: Sequence[float], h_val: int) -> complex:
        ang = 2.0j * math.pi * float(h_val)
        return sum(cmath.exp(ang * th) for th in thetas) / float(len(thetas))

    shell_harm_all = tuple(_mean_exp(theta0_all, h) for h in h_vals)
    benf_shell_err = max(abs(shell_harm_all[idx] - benf_targets[idx]) for idx in range(len(h_vals)))
    benf_base_tol = 16.0 / float(1 << b_len)

    def _eval_seed(x0: int) -> Dict[str, object]:
        ok, xs, ms, wcs = _trace_strict_ballot_seed(x0, horizon_l, a_mult, c_shift, pow_a_tbl, pow2_tbl)
        if not ok:
            return {"ok": False}

        log2_x0 = _safe_int_log2(x0)

        def _check_t(t_idx: int) -> Tuple[float, int, float, float, int]:
            xt = xs[t_idx]
            mt = ms[t_idx]
            wct = wcs[t_idx]
            lhs_d = _safe_int_log2(xt) - (log2_x0 + float(mt) * log2_a - float(t_idx))
            rhs_d = _safe_log2_one_plus_ratio(c_shift * wct, pow_a_tbl[mt] * x0)
            fol_lhs = _frac_log_base(xt, 2) - log2_a * _frac_log_base(xt, a_mult)
            fol_rhs = log2_a * float(_exact_floor_log_base(xt, a_mult)) - float(xt.bit_length() - 1)
            sign_bad = 0
            if t_idx > 0 and (xs[t_idx - 1] & 1) == 1:
                prev_d = _safe_log2_one_plus_ratio(c_shift * wcs[t_idx - 1], pow_a_tbl[ms[t_idx - 1]] * x0)
                if c_shift > 0 and not (rhs_d > 0.0 and rhs_d > prev_d):
                    sign_bad = 1
                if c_shift < 0 and not (rhs_d < 0.0 and rhs_d < prev_d):
                    sign_bad = 1
            return abs(lhs_d - rhs_d), sign_bad, abs(fol_lhs - fol_rhs), _frac_log_base(xt, 2), rhs_d

        t_checks = tuple(map(_check_t, range(horizon_l + 1)))
        max_d_err = max(c[0] for c in t_checks)
        sign_viols = sum(c[1] for c in t_checks)
        max_fol_err = max(c[2] for c in t_checks)
        thetas_orb = tuple(c[3] for c in t_checks)
        birkhoff_d1 = abs((sum(cmath.exp(2.0j * math.pi * th) for th in thetas_orb) / float(len(thetas_orb))) - benf_targets[0])

        def _conv_margin(m_target: int) -> Tuple[int, float]:
            hit_t = next((t for t in range(horizon_l + 1) if ms[t] == m_target), -1)
            if hit_t < 0:
                return (0, 0.0)
            return (1, float(xs[hit_t] - x0) / float(x0))

        conv_stats = tuple(map(_conv_margin, _CF_CONVERGENT_M))
        return {
            "ok": True,
            "theta0": thetas_orb[0],
            "thetaL": thetas_orb[-1],
            "driftL": t_checks[-1][4],
            "max_d_err": max_d_err,
            "sign_viols": sign_viols,
            "max_fol_err": max_fol_err,
            "birkhoff_d1": birkhoff_d1,
            "conv_stats": conv_stats,
        }

    survivors = tuple(r for r in map(_eval_seed, odd_seeds) if bool(r["ok"]))
    n_surv = len(survivors)
    drift_id_viols = sum(1 for r in survivors if float(r["max_d_err"]) > 1e-10)
    drift_sign_viols = sum(int(r["sign_viols"]) for r in survivors)
    foliation_viols = sum(1 for r in survivors if float(r["max_fol_err"]) > 1e-10)
    benford_base_viols = 1 if benf_shell_err > benf_base_tol else 0

    th0 = tuple(float(r["theta0"]) for r in survivors)
    thl = tuple(float(r["thetaL"]) for r in survivors)
    harm0 = tuple(_mean_exp(th0, h) for h in h_vals) if n_surv > 0 else ((0.0 + 0.0j,) * 8)
    harm_l = tuple(_mean_exp(thl, h) for h in h_vals) if n_surv > 0 else ((0.0 + 0.0j,) * 8)
    d_unif_0 = max(abs(harm0[idx]) for idx in range(len(h_vals)))
    d_benf_0 = max(abs(harm0[idx] - benf_targets[idx]) for idx in range(len(h_vals)))
    d_unif_l = max(abs(harm_l[idx]) for idx in range(len(h_vals)))
    d_benf_l = max(abs(harm_l[idx] - benf_targets[idx]) for idx in range(len(h_vals)))

    birk_list = tuple(float(r["birkhoff_d1"]) for r in survivors)
    drifts_l = tuple(float(r["driftL"]) for r in survivors)

    def _conv_summary(idx: int) -> Dict[str, object]:
        m_val = _CF_CONVERGENT_M[idx]
        hits = tuple(float(r["conv_stats"][idx][1]) for r in survivors if int(r["conv_stats"][idx][0]) == 1)
        return {
            "m": m_val,
            "hits": len(hits),
            "hit_frac": float(len(hits)) / float(n_surv) if n_surv > 0 else 0.0,
            "min_margin": min(hits) if hits else None,
        }

    return {
        "system": f"{a_mult}x{c_shift:+d}",
        "b_len": b_len,
        "horizon_l": horizon_l,
        "n_shell": round(n_shell),
        "surv_cnt": n_surv,
        "drift_id_viols": drift_id_viols,
        "drift_sign_viols": drift_sign_viols,
        "foliation_viols": foliation_viols,
        "benford_base_viols": benford_base_viols,
        "benf_shell_err": benf_shell_err,
        "d_unif_0": d_unif_0,
        "d_benf_0": d_benf_0,
        "d_unif_l": d_unif_l,
        "d_benf_l": d_benf_l,
        "mean_birkhoff_d1": (sum(birk_list) / float(n_surv)) if n_surv > 0 else 0.0,
        "max_birkhoff_d1": max(birk_list, default=0.0),
        "mean_drift_l": (sum(drifts_l) / float(n_surv)) if n_surv > 0 else 0.0,
        "max_drift_l": max(drifts_l, default=0.0),
        "convergent_valleys": list(map(_conv_summary, range(len(_CF_CONVERGENT_M)))),
    }


def benford_furstenberg_convergent_profile(max_bits: int = 14) -> Dict[str, object]:
    """Audit 2 profile: Benford log-space discrepancy, Furstenberg foliation, & CF convergent valleys."""
    cap_b = max(6, min(14, max_bits))
    bits_list = tuple(b for b in (6, 8, 10, 12, 14) if b <= cap_b) or (cap_b,)
    rows = tuple(map(lambda b: _benford_stats_for_shell(b, 2 * b, 3, 1), bits_list))
    cmp_b = min(10, cap_b)
    sys_specs = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    sys_rows = dict(
        map(lambda sp: (sp[2], _benford_stats_for_shell(cmp_b, 2 * cmp_b, sp[0], sp[1])), sys_specs)
    )
    all_rows = rows + tuple(sys_rows.values())
    last = rows[-1]
    _, seq_sep = foil2_continuation_separation((6, 8))
    foil2_sep = seq_sep and (int(sys_rows["5x+1"]["surv_cnt"]) > int(sys_rows["3x+1"]["surv_cnt"]))

    return {
        "rows": list(rows),
        "cmp_b": cmp_b,
        "sys_rows": sys_rows,
        "foil2_separated": foil2_sep,
        "drift_id_viols": sum(int(r["drift_id_viols"]) for r in all_rows),
        "drift_sign_viols": sum(int(r["drift_sign_viols"]) for r in all_rows),
        "foliation_viols": sum(int(r["foliation_viols"]) for r in all_rows),
        "benford_base_viols": sum(int(r["benford_base_viols"]) for r in all_rows),
        "last_b": int(last["b_len"]),
        "last_surv": int(last["surv_cnt"]),
        "last_d_benf_0": float(last["d_benf_0"]),
        "last_d_benf_l": float(last["d_benf_l"]),
        "last_d_unif_l": float(last["d_unif_l"]),
        "last_mean_birkhoff_d1": float(last["mean_birkhoff_d1"]),
        "last_max_drift_l": float(last["max_drift_l"]),
    }


def _extract_kappa_circuits(
    x0: int,
    horizon_l: int,
    a_mult: int,
    c_shift: int,
) -> Dict[str, object]:
    """Decompose `x0` into maximal `(r_j, s_j, q_j, u_{j+1})` circuits inside `[0, L]` loop-free."""
    alpha = a_mult - 2

    def _step_circuit(
        acc: Tuple[bool, int, int, int, int, Tuple[Tuple[int, int, int, int, int], ...]],
        _idx: int,
    ) -> Tuple[bool, int, int, int, int, Tuple[Tuple[int, int, int, int, int], ...]]:
        active, steps_used, u_cur, num_p, den_p, circs = acc
        if (not active) or steps_used >= horizon_l:
            return (False, steps_used, u_cur, num_p, den_p, circs)
        lin_val = alpha * u_cur + c_shift
        if lin_val == 0:
            return (False, steps_used, u_cur, num_p, den_p, circs)
        r_j = v2(lin_val)
        if r_j <= 0 or (steps_used + r_j) >= horizon_l:
            return (False, steps_used, u_cur, num_p, den_p, circs)
        q_j = lin_val >> r_j
        a_rj = a_mult ** r_j
        p_num = a_rj * q_j - c_shift
        if p_num % alpha != 0:
            return (False, steps_used, u_cur, num_p, den_p, circs)
        p_j = p_num // alpha
        if p_j == 0:
            return (False, steps_used, u_cur, num_p, den_p, circs)
        s_j = v2(p_j)
        if s_j <= 0 or (steps_used + r_j + s_j) > horizon_l:
            return (False, steps_used, u_cur, num_p, den_p, circs)
        u_nxt = p_j >> s_j
        nxt_lin = alpha * u_nxt + c_shift
        if nxt_lin == 0:
            return (False, steps_used, u_cur, num_p, den_p, circs)
        r_nxt = v2(nxt_lin)
        q_nxt = nxt_lin >> r_nxt
        term_num = a_rj * q_j + c_shift * ((1 << s_j) - 1)
        term_den = a_rj * q_j
        return (
            True,
            steps_used + r_j + s_j,
            u_nxt,
            num_p * term_num,
            den_p * term_den,
            circs + ((r_j, s_j, q_j, r_nxt, q_nxt),),
        )

    _act, steps_tot, u_end, num_prod, den_prod, circs = reduce(
        _step_circuit,
        range(horizon_l),
        (True, 0, x0, 1, 1, ()),
    )
    kappa = len(circs)
    m_tot = sum(c[0] for c in circs)
    lin_u1 = alpha * x0 + c_shift
    lin_uend = alpha * u_end + c_shift
    tel_lhs = num_prod * (a_mult ** m_tot) * lin_u1
    tel_rhs = den_prod * (1 << steps_tot) * lin_uend
    tel_ok = (tel_lhs == tel_rhs)

    def _check_circ(idx: int) -> Tuple[int, int, int, int, int, int, int]:
        r_j, s_j, q_j, r_nxt, q_nxt = circs[idx]
        a_rj = a_mult ** r_j
        odd_bad = 0 if ((q_j & 1) == 1 and (q_nxt & 1) == 1 and ((a_rj * q_j - c_shift) % alpha == 0)) else 1
        coup_lhs = ((1 << (s_j + r_nxt)) * q_nxt) - (a_rj * q_j)
        coup_rhs = c_shift * ((1 << s_j) - 1)
        coup_bad = 0 if coup_lhs == coup_rhs else 1
        sign_bad = 0
        if c_shift > 0 and coup_lhs <= 0:
            sign_bad = 1
        if c_shift < 0 and coup_lhs >= 0:
            sign_bad = 1
        odd_s_bad = 0
        even_s_bad = 0
        if a_mult == 3 and (c_shift % 3) != 0 and idx >= 1:
            pr_r, pr_s, pr_q, _nr, _nq = circs[idx - 1]
            if (pr_s & 1) == 1:
                if v3(q_j) != 0:
                    odd_s_bad = 1
            else:
                lhs_v = pr_r + v3(pr_q)
                rhs_v = 1 + v3(pr_s)
                min_v = min(lhs_v, rhs_v)
                vq = v3(q_j)
                if vq < min_v or min_v < 1 or (lhs_v != rhs_v and vq != min_v):
                    even_s_bad = 1
        f2_v3_bad = 1 if (a_mult == 5 and c_shift == 1 and v3(q_j) != 0) else 0
        return odd_bad, coup_bad, sign_bad, odd_s_bad, even_s_bad, f2_v3_bad, (v3(q_j) if idx >= 1 else 0)

    checks = tuple(map(_check_circ, range(kappa)))
    diff_nd = num_prod - den_prod
    hi_nd = max(abs(diff_nd), abs(den_prod), 1).bit_length()
    sh_nd = max(0, hi_nd - 900)
    exc_lambda = (float(diff_nd >> sh_nd) / float(den_prod >> sh_nd)) if den_prod > 0 else 0.0
    return {
        "kappa": kappa,
        "tel_ok": tel_ok,
        "cofactor_odd_viols": sum(c[0] for c in checks),
        "coupling_viols": sum(c[1] for c in checks),
        "sign_viols": sum(c[2] for c in checks),
        "lte_odd_s_viols": sum(c[3] for c in checks),
        "lte_even_s_viols": sum(c[4] for c in checks),
        "foil2_v3_zero_viols": sum(c[5] for c in checks),
        "internal_valleys": max(0, kappa - 1),
        "even_s_cnt": sum(1 for c in circs[:-1] if (c[1] & 1) == 0) if kappa > 1 else 0,
        "v3_pos_cnt": sum(1 for c in checks[1:] if c[6] > 0) if kappa > 1 else 0,
        "v3_sum": sum(c[6] for c in checks[1:]) if kappa > 1 else 0,
        "max_v3_q": max((c[6] for c in checks[1:]), default=0),
        "min_log2_q": min((_safe_int_log2(c[2]) for c in circs), default=0.0),
        "exc_lambda": exc_lambda,
    }


def _kappa_circuit_stats_for_shell(
    b_len: int,
    horizon_l: int,
    a_mult: int,
    c_shift: int,
) -> Dict[str, object]:
    """Audit universal kappa-circuit coupling & valley LTE laws on strict-ballot survivors `W_B(L)`."""
    lo = (1 << b_len) + 1
    hi = 1 << (b_len + 1)
    pow_a_tbl = tuple(pow(a_mult, j) for j in range(horizon_l + 2))
    pow2_tbl = tuple(1 << t for t in range(horizon_l + 2))

    def _eval_seed(x0: int) -> Dict[str, object]:
        ok, _xs, _ms, _wcs = _trace_strict_ballot_seed(x0, horizon_l, a_mult, c_shift, pow_a_tbl, pow2_tbl)
        if not ok:
            return {"ok": False}
        res = _extract_kappa_circuits(x0, horizon_l, a_mult, c_shift)
        res["ok"] = True
        return res

    rows = tuple(r for r in map(_eval_seed, range(lo, hi, 2)) if bool(r["ok"]))
    n_surv = len(rows)
    int_valleys = sum(int(r["internal_valleys"]) for r in rows)
    even_s_tot = sum(int(r["even_s_cnt"]) for r in rows)
    v3_pos_tot = sum(int(r["v3_pos_cnt"]) for r in rows)
    v3_sum_tot = sum(int(r["v3_sum"]) for r in rows)
    kappas = tuple(int(r["kappa"]) for r in rows)
    lambdas = tuple(float(r["exc_lambda"]) for r in rows)

    return {
        "system": f"{a_mult}x{c_shift:+d}",
        "b_len": b_len,
        "horizon_l": horizon_l,
        "surv_cnt": n_surv,
        "cofactor_odd_viols": sum(int(r["cofactor_odd_viols"]) for r in rows),
        "coupling_viols": sum(int(r["coupling_viols"]) for r in rows),
        "sign_viols": sum(int(r["sign_viols"]) for r in rows),
        "telescope_viols": sum(1 for r in rows if not bool(r["tel_ok"])),
        "lte_odd_s_viols": sum(int(r["lte_odd_s_viols"]) for r in rows),
        "lte_even_s_viols": sum(int(r["lte_even_s_viols"]) for r in rows),
        "foil2_v3_zero_viols": sum(int(r["foil2_v3_zero_viols"]) for r in rows),
        "min_kappa": min(kappas, default=0),
        "mean_kappa": (float(sum(kappas)) / float(n_surv)) if n_surv > 0 else 0.0,
        "max_kappa": max(kappas, default=0),
        "even_s_frac": (float(even_s_tot) / float(int_valleys)) if int_valleys > 0 else 0.0,
        "v3_pos_frac": (float(v3_pos_tot) / float(int_valleys)) if int_valleys > 0 else 0.0,
        "mean_v3_q": (float(v3_sum_tot) / float(int_valleys)) if int_valleys > 0 else 0.0,
        "max_v3_q": max((int(r["max_v3_q"]) for r in rows), default=0),
        "min_log2_q": min((float(r["min_log2_q"]) for r in rows), default=0.0),
        "mean_excess_lambda": (sum(lambdas) / float(n_surv)) if n_surv > 0 else 0.0,
        "max_excess_lambda": max(lambdas, default=0.0),
    }


def kappa_circuit_cofactor_lte_profile(max_bits: int = 14) -> Dict[str, object]:
    """Audit 3 profile: universal kappa-circuit cofactor coupling & valley 3-adic LTE law."""
    cap_b = max(6, min(14, max_bits))
    bits_list = tuple(b for b in (6, 8, 10, 12, 14) if b <= cap_b) or (cap_b,)
    rows = tuple(map(lambda b: _kappa_circuit_stats_for_shell(b, 2 * b, 3, 1), bits_list))
    cmp_b = min(10, cap_b)
    sys_specs = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    sys_rows = dict(
        map(lambda sp: (sp[2], _kappa_circuit_stats_for_shell(cmp_b, 2 * cmp_b, sp[0], sp[1])), sys_specs)
    )
    all_rows = rows + tuple(sys_rows.values())
    last = rows[-1]
    _, seq_sep = foil2_continuation_separation((6, 8))
    foil2_sep = (
        seq_sep
        and int(sys_rows["5x+1"]["foil2_v3_zero_viols"]) == 0
        and float(sys_rows["3x+1"]["v3_pos_frac"]) > 0.0
    )

    return {
        "rows": list(rows),
        "cmp_b": cmp_b,
        "sys_rows": sys_rows,
        "foil2_separated": foil2_sep,
        "cofactor_odd_viols": sum(int(r["cofactor_odd_viols"]) for r in all_rows),
        "coupling_viols": sum(int(r["coupling_viols"]) for r in all_rows),
        "sign_viols": sum(int(r["sign_viols"]) for r in all_rows),
        "telescope_viols": sum(int(r["telescope_viols"]) for r in all_rows),
        "lte_odd_s_viols": sum(int(r["lte_odd_s_viols"]) for r in all_rows),
        "lte_even_s_viols": sum(int(r["lte_even_s_viols"]) for r in all_rows),
        "foil2_v3_zero_viols": int(sys_rows["5x+1"]["foil2_v3_zero_viols"]),
        "last_b": int(last["b_len"]),
        "last_surv": int(last["surv_cnt"]),
        "last_mean_kappa": float(last["mean_kappa"]),
        "last_max_kappa": int(last["max_kappa"]),
        "last_even_s_frac": float(last["even_s_frac"]),
        "last_v3_pos_frac": float(last["v3_pos_frac"]),
        "last_max_v3_q": int(last["max_v3_q"]),
        "last_min_log2_q": float(last["min_log2_q"]),
        "last_mean_excess_lambda": float(last["mean_excess_lambda"]),
        "last_max_excess_lambda": float(last["max_excess_lambda"]),
    }


@dataclass(frozen=True)
class TargetBenfordCircuitAnalyzer:
    """Immutable OOP facade over target-shell conductor, Benford-Furstenberg, & kappa-circuit profiles."""

    target_shell_conductor_spectrum_profile = staticmethod(target_shell_conductor_spectrum_profile)
    benford_furstenberg_convergent_profile = staticmethod(benford_furstenberg_convergent_profile)
    kappa_circuit_cofactor_lte_profile = staticmethod(kappa_circuit_cofactor_lte_profile)

__all__ = [
    "TargetBenfordCircuitAnalyzer",
    "benford_furstenberg_convergent_profile",
    "kappa_circuit_cofactor_lte_profile",
    "target_shell_conductor_spectrum_profile",
]

# APAF Bioinformatics | target_benford_circuit_ops.py | Approved | 2026-12-19
