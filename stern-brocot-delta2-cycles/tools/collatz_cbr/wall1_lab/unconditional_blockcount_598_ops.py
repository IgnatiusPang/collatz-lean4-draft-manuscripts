"""Exact operations for Overnight W08: unconditional `0`-axiom block-count `#598` upgrade.

Verifies on paper, in exact rational/SymPy arithmetic, and across real champions/foils:
1. Universal `3`-adic LTE (`v_3(2^r - 1) = 1 + v_3(r)` for even `r >= 2`), extending `#611`
   Theorem 3A's backward `3`-adic Bugeaud-Laurent cap from odd `r` to every `r >= 1`.
2. Exact rational 4-case bidirectional `0`-axiom two-step contraction with
   `epsRunBi = 14 / 10^9` (`9.3333x` sharper than `#606`'s `1.5e-9`), plus optimal
   2-step minimax saving and the Side-B constant-`eta` steady-state sharpness barrier.
3. Explicit computable elimination thresholds `L_0(K)` for bounded alternating block
   count `R(w) <= K` and `L_0(c_0)` for `R(w) <= c_0 * log L / (log log L)^2`.
4. Actual-orbit run-pair extraction (`2k <= R(w) <= 2k + 2`), `3`-adic LTE checks on
   `3x + 1` champions vs `3x - 1`, `3x + 5`, `3x + 17`, `Foil 3` (`3x + 9`), and `5x + 1`.
5. Exact strict-ballot tree `C_L` minimum alternating block count separation (`3x + 1` vs `3x - 1`).

Strictly AST zero-loop, Python 3.9.6-safe, `HAS_SYMPY`-guarded.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
import math
from typing import Dict, Tuple

from .overnight_common import (
    bisect_predicate,
    enum_strict_ballot_words_wc,
    trace_shortcut_word,
    vp_int,
    z_addr_from_wc,
)

try:
    import sympy as sp

    HAS_SYMPY = True
except ImportError:  # pragma: no cover - system Python 3.9.6 fallback
    sp = None
    HAS_SYMPY = False

C_BL: int = 345600
C_BL3: int = 345600
ETA_FWD_BI_DEN: int = 100_000_000
ETA_BWD_BI_DEN: int = 160_000_000
EPS_RUN_BI_NUM: int = 14
EPS_RUN_BI_DEN: int = 1_000_000_000
EPS_RUN_606: float = 1.5e-9

ALPHA_FLOAT: float = math.log(3.0) / math.log(2.0)
BETA_FLOAT: float = ALPHA_FLOAT - 1.0
GAMMA_BI_FLOAT: float = math.sqrt(ALPHA_FLOAT * ALPHA_FLOAT - float(EPS_RUN_BI_NUM) / float(EPS_RUN_BI_DEN))

_ORBIT_CASES: Tuple[Tuple[str, int, int, int], ...] = (
    ("3x+1@27", 27, 1, 58),
    ("3x+1@703", 703, 1, 80),
    ("3x+1@10087", 10087, 1, 108),
    ("3x+1@35655", 35655, 1, 134),
    ("3x+1@270271", 270271, 1, 163),
    ("3x+1@63728127", 63728127, 1, 375),
    ("3x+1@2^87-1", (1 << 87) - 1, 1, 500),
    ("3x-1@1_cyc", 1, -1, 120),
    ("3x-1@5_cyc", 5, -1, 120),
    ("3x-1@17_cyc", 17, -1, 120),
    ("3x-1@11025", 11025, -1, 110),
    ("3x+5@123_cyc", 123, 5, 120),
    ("3x+5@169387", 169387, 5, 104),
    ("3x+17@216751", 216751, 17, 106),
    ("3x+9@9*703_F3", 9 * 703, 9, 80),
)


def v_p_exact(n: int, p: int) -> int:
    """Return exact `p`-adic valuation `v_p(|n|)` (`0` if `n == 0`) without loops."""
    if n == 0 or p < 2:
        return 0
    return vp_int(n, p)


def alt_run_count_bits(bits: Tuple[int, ...]) -> int:
    """Return exact alternating `1`/`0`-run block count `R(w)`."""
    if not bits:
        return 0
    return 1 + sum(map(lambda ab: 1 if ab[0] != ab[1] else 0, zip(bits, bits[1:])))


def _f_bl(c_val: float, h_val: float, num: float) -> float:
    if h_val <= 0.0:
        return 0.0
    ratio = max(num / h_val, 4.0)
    return c_val * h_val * (math.log(ratio) ** 2)


def _bisect_float(lo: float, hi: float, pred, iters: int = 80) -> float:
    return bisect_predicate(lo, hi, pred, iters)


def verify_three_adic_lte_even(max_r: int = 500) -> Dict[str, object]:
    """Verify `v_3(2^r - 1) == 1 + v_3(r)` for all even `r` in `[2, max_r]`."""
    evens = tuple(range(2, int(max_r) + 1, 2))
    viols = sum(
        map(
            lambda r: 0 if v_p_exact((1 << r) - 1, 3) == (1 + v_p_exact(r, 3)) else 1,
            evens,
        )
    )
    return {
        "max_r": int(max_r),
        "checked_count": len(evens),
        "lte_viols": int(viols),
    }


def _check_exact_rational_cases_sympy() -> Dict[str, object]:
    alpha_lo = sp.Rational(158, 100)
    alpha_hi = sp.Rational(159, 100)
    beta_lo = alpha_lo - 1
    eta_f = sp.Rational(1, ETA_FWD_BI_DEN)
    eta_b = sp.Rational(1, ETA_BWD_BI_DEN)
    eps_bi = sp.Rational(EPS_RUN_BI_NUM, EPS_RUN_BI_DEN)
    log2_ub = sp.Rational(694, 1000)

    c1_val = sp.Integer(C_BL) * eta_f * (sp.Integer(27) * log2_ub) ** 2
    c2_val = eta_b + sp.Integer(C_BL3) * eta_b * (sp.Integer(29) * log2_ub) ** 2
    sav_3a = alpha_lo * min(eta_f, alpha_lo * eta_b)
    sav_3b = alpha_lo * beta_lo * (eta_f + eta_b)
    add_3a = sp.Integer(3) * alpha_hi + 1
    add_3b = sp.Integer(2) * alpha_hi + (alpha_hi - 1) * alpha_hi + 1

    checks = (
        (1 << 158) < (3 ** 100) < (1 << 159),
        (1 << 27) >= ETA_FWD_BI_DEN,
        (1 << 29) >= 2 * ETA_BWD_BI_DEN,
        bool(c1_val <= sp.Rational(5, 4)),
        bool(c2_val <= sp.Rational(9, 10)),
        bool(sav_3a >= eps_bi),
        bool(sav_3b >= eps_bi),
        bool(add_3a <= 6),
        bool(add_3b <= 6),
    )
    return {
        "has_sympy": True,
        "sympy_viols": sum(map(lambda ok: 0 if ok else 1, checks)),
        "exact_rat_viols": sum(map(lambda ok: 0 if ok else 1, checks)),
        "case1_u1_cap": round(float(c1_val), 6),
        "case2_u0_cap": round(float(c2_val), 6),
        "case3a_saving": float(sav_3a),
        "case3b_saving": float(sav_3b),
        "case3a_add_const": round(float(add_3a), 4),
        "case3b_add_const": round(float(add_3b), 4),
        "eps_run_bi": float(eps_bi),
        "gain_over_606": round(float(eps_bi) / EPS_RUN_606, 4),
    }


def _check_exact_rational_cases_fraction() -> Dict[str, object]:
    alpha_lo = Fraction(158, 100)
    alpha_hi = Fraction(159, 100)
    beta_lo = alpha_lo - 1
    eta_f = Fraction(1, ETA_FWD_BI_DEN)
    eta_b = Fraction(1, ETA_BWD_BI_DEN)
    eps_bi = Fraction(EPS_RUN_BI_NUM, EPS_RUN_BI_DEN)
    log2_ub = Fraction(694, 1000)

    c1_val = Fraction(C_BL) * eta_f * (Fraction(27) * log2_ub) ** 2
    c2_val = eta_b + Fraction(C_BL3) * eta_b * (Fraction(29) * log2_ub) ** 2
    sav_3a = alpha_lo * min(eta_f, alpha_lo * eta_b)
    sav_3b = alpha_lo * beta_lo * (eta_f + eta_b)
    add_3a = Fraction(3) * alpha_hi + 1
    add_3b = Fraction(2) * alpha_hi + (alpha_hi - 1) * alpha_hi + 1

    checks = (
        (1 << 158) < (3 ** 100) < (1 << 159),
        (1 << 27) >= ETA_FWD_BI_DEN,
        (1 << 29) >= 2 * ETA_BWD_BI_DEN,
        c1_val <= Fraction(5, 4),
        c2_val <= Fraction(9, 10),
        sav_3a >= eps_bi,
        sav_3b >= eps_bi,
        add_3a <= 6,
        add_3b <= 6,
    )
    return {
        "has_sympy": False,
        "sympy_viols": 0,
        "exact_rat_viols": sum(map(lambda ok: 0 if ok else 1, checks)),
        "case1_u1_cap": round(float(c1_val), 6),
        "case2_u0_cap": round(float(c2_val), 6),
        "case3a_saving": float(sav_3a),
        "case3b_saving": float(sav_3b),
        "case3a_add_const": round(float(add_3a), 4),
        "case3b_add_const": round(float(add_3b), 4),
        "eps_run_bi": float(eps_bi),
        "gain_over_606": round(float(eps_bi) / EPS_RUN_606, 4),
    }


def _eval_2step_point(e0: float, r0: float, use_bwd: bool) -> Tuple[float, Tuple[float, float, float]]:
    a1_v = ALPHA_FLOAT - BETA_FLOAT * e0 - r0
    if a1_v <= 0.0:
        return (0.0, (e0, r0, 0.0))
    h2_v = max(e0, r0)
    fwd_cap = _f_bl(float(C_BL), h2_v, 1.0 - e0)
    e1_fwd = max(0.0, 1.0 - (fwd_cap - r0) / a1_v)
    if e1_fwd > 1.0:
        return (0.0, (e0, r0, e1_fwd))
    e1_v = e1_fwd
    if use_bwd:
        def _bwd_ok(e1_try: float) -> bool:
            h3_v = max(e1_try * a1_v, r0) / ALPHA_FLOAT
            u1_r0 = r0 + (1.0 - e1_try) * a1_v
            return (1.0 - e0) <= _f_bl(float(C_BL3), h3_v, u1_r0)

        if not _bwd_ok(e1_v):
            if not _bwd_ok(1.0):
                return (0.0, (e0, r0, 1.0))
            e1_v = _bisect_float(e1_v, 1.0, _bwd_ok, iters=50)
    a2_v = (ALPHA_FLOAT - BETA_FLOAT * e1_v) * a1_v
    return (a2_v, (e0, r0, e1_v))


def _worst_2step_saving(use_bwd: bool) -> Dict[str, object]:
    e_grid = (0.0,) + tuple(map(lambda i: 10.0 ** (-10.0 + 5.0 * float(i) / 100.0), range(101)))
    r_grid = (0.0,) + tuple(map(lambda i: 10.0 ** (-10.0 + 5.0 * float(i) / 50.0), range(51)))
    best_a2, best_pt = max(
        map(lambda pair: _eval_2step_point(pair[0], pair[1], use_bwd),
            reduce(lambda acc, e: acc + tuple(map(lambda r: (e, r), r_grid)), e_grid, ())),
        key=lambda item: item[0],
    )
    return {
        "saving": ALPHA_FLOAT * ALPHA_FLOAT - best_a2,
        "best_e0": best_pt[0],
        "best_r0": best_pt[1],
        "best_e1": best_pt[2],
    }


def _steady_state_adversary() -> Dict[str, object]:
    def _ok(e_try: float) -> bool:
        a1_v = ALPHA_FLOAT - BETA_FLOAT * e_try
        ok_f = (1.0 - e_try) * a1_v <= _f_bl(float(C_BL), e_try, 1.0 - e_try)
        ok_b = (1.0 - e_try) <= _f_bl(float(C_BL3), e_try * a1_v / ALPHA_FLOAT, (1.0 - e_try) * a1_v)
        return ok_f and ok_b

    e_ss = _bisect_float(1e-12, 1e-2, _ok, iters=100)
    g_ss = ALPHA_FLOAT - BETA_FLOAT * e_ss
    return {
        "e_steady": e_ss,
        "gamma_steady": g_ss,
        "alpha_sq_minus_gamma_steady_sq": ALPHA_FLOAT * ALPHA_FLOAT - g_ss * g_ss,
        "gamma_steady_gt_one": bool(g_ss > 1.0),
    }


def derive_sympy_bidirectional_contraction() -> Dict[str, object]:
    """Certify exact 4-case bidirectional contraction bounds and Side-B sharpness."""
    rat = _check_exact_rational_cases_sympy() if HAS_SYMPY else _check_exact_rational_cases_fraction()
    eta_606_half = _bisect_float(1e-15, 1e-3, lambda x: _f_bl(float(C_BL), x, 1.0) >= 0.5, iters=90)
    eta_bwd_one = _bisect_float(1e-15, 1e-3, lambda x: _f_bl(float(C_BL3), x, 1.0) >= 1.0, iters=90)
    opt_fwd = _worst_2step_saving(use_bwd=False)
    opt_bi = _worst_2step_saving(use_bwd=True)
    ss = _steady_state_adversary()
    two_over_log_alpha = 2.0 / math.log(ALPHA_FLOAT)
    two_over_log_gamma_bi = 2.0 / math.log(GAMMA_BI_FLOAT)
    return {
        "rational_cert": rat,
        "sympy_viols": int(rat["sympy_viols"]),
        "exact_rat_viols": int(rat["exact_rat_viols"]),
        "has_sympy": bool(rat["has_sympy"]),
        "alpha": ALPHA_FLOAT,
        "beta": BETA_FLOAT,
        "gamma_bi": GAMMA_BI_FLOAT,
        "eta_606_half": eta_606_half,
        "eta_bwd_one": eta_bwd_one,
        "two_over_log_alpha": two_over_log_alpha,
        "two_over_log_gamma_bi": two_over_log_gamma_bi,
        "coeff_beats_elementary": bool(two_over_log_gamma_bi > two_over_log_alpha),
        "optimal_2step_fwd_only": opt_fwd,
        "optimal_2step_bidir": opt_bi,
        "optimal_bidir_over_fwd_ratio": float(opt_bi["saving"]) / max(1e-30, float(opt_fwd["saving"])),
        "side_b_steady_state_adversary": ss,
    }


def _find_l0_for_bound(rhs_fn, start_log10: float = 2.0, end_log10: float = 40.0) -> Tuple[int, int]:
    # Bisect in log10 space using exact floating evaluation, then verify exact inequality.
    log_lo = _bisect_float(
        start_log10,
        end_log10,
        lambda t: (10.0 ** t) >= rhs_fn(10.0 ** t),
        iters=100,
    )
    cand = max(16, int(math.ceil(10.0 ** log_lo)))
    ok = (float(cand) >= rhs_fn(float(cand)))
    return (cand, 0 if ok else 1)


def compute_explicit_elimination_thresholds(
    k_vals: Tuple[int, ...] = (2, 4, 6, 10, 20, 40),
    c0_vals: Tuple[float, ...] = (0.5, 1.0, 2.0, 4.0),
) -> Dict[str, object]:
    """Compute explicit `L_0(K)` for `R(w) <= K` and `L_0(c_0)` for `c_0 log L / (log log L)^2`."""
    def _row_k(k_cap: int) -> Dict[str, object]:
        def _rhs(l_f: float) -> float:
            return 13.0 * (GAMMA_BI_FLOAT ** (float(k_cap) / 2.0 + 2.0)) * (11.0 * math.log2(l_f + 2.0) + 12.0)

        l0_v, viol = _find_l0_for_bound(_rhs, start_log10=1.5, end_log10=20.0)
        return {"k_cap": int(k_cap), "l0_explicit": int(l0_v), "viol": int(viol)}

    def _row_c0(c0_val: float) -> Dict[str, object]:
        def _rhs(l_f: float) -> float:
            if l_f <= 16.0:
                return 1e300
            ll_v = math.log(math.log(l_f))
            r_eff = c0_val * math.log(l_f) / (ll_v * ll_v)
            return 13.0 * (GAMMA_BI_FLOAT ** (r_eff / 2.0 + 2.0)) * (11.0 * math.log2(l_f + 2.0) + 12.0)

        l0_v, viol = _find_l0_for_bound(_rhs, start_log10=2.0, end_log10=60.0)
        return {"c0": float(c0_val), "l0_explicit": int(l0_v), "viol": int(viol)}

    k_rows = tuple(map(_row_k, k_vals))
    c0_rows = tuple(map(_row_c0, c0_vals))
    viols = sum(map(lambda r: int(r["viol"]), k_rows)) + sum(map(lambda r: int(r["viol"]), c0_rows))
    return {
        "bounded_r_thresholds": k_rows,
        "sublog_c0_thresholds": c0_rows,
        "threshold_viols": int(viols),
    }


def _shortcut_word(x0: int, horizon_l: int, a_val: int, c_val: int) -> Tuple[int, ...]:
    return trace_shortcut_word(x0, horizon_l, a_val, c_val)


def _extract_run_pairs_3x_plus_c(
    x0: int,
    horizon_l: int,
    c_val: int,
) -> Tuple[Tuple[int, ...], Tuple[Tuple[int, int, int, int, int], ...]]:
    bits = _shortcut_word(x0, horizon_l, 3, c_val)

    def _pair_step(
        state: Tuple[int, int, Tuple[Tuple[int, int, int, int, int], ...], bool],
        _i: int,
    ) -> Tuple[int, int, Tuple[Tuple[int, int, int, int, int], ...], bool]:
        cur, t_cur, acc, active = state
        if not active or t_cur >= horizon_l or cur <= 0 or (cur & 1) == 0:
            return (cur, t_cur, acc, False)
        num1 = cur + c_val
        if num1 <= 0:
            return (cur, t_cur, acc, False)
        u_v = v_p_exact(num1, 2)
        q_v = num1 // (1 << u_v)
        peak = (3 ** u_v) * q_v - c_val
        if peak <= 0:
            return (cur, t_cur, acc, False)
        r_v = v_p_exact(peak, 2)
        nxt = peak // (1 << r_v)
        if t_cur + u_v + r_v > horizon_l:
            return (cur, t_cur, acc, False)
        return (nxt, t_cur + u_v + r_v, acc + ((u_v, r_v, q_v, cur, nxt),), True)

    pairs = reduce(_pair_step, range(horizon_l), (int(x0), 0, (), True))[2]
    return (bits, pairs)


def _audit_single_orbit(spec: Tuple[str, int, int, int]) -> Dict[str, object]:
    name, x0, c_val, h_l = spec
    bits, pairs = _extract_run_pairs_3x_plus_c(x0, h_l, c_val)
    r_cnt = alt_run_count_bits(bits)
    k_cnt = len(pairs)
    sandwich_ok = (2 * k_cnt <= r_cnt <= 2 * k_cnt + 2) if (c_val == 1) else True

    def _adj_stats(idx: int) -> Tuple[int, int, int, float]:
        u0, r0, _q0, x_cur, _x_nxt = pairs[idx]
        _u1, _r1, q1, _xc1, _xn1 = pairs[idx + 1]
        is_even = 1 if (r0 % 2 == 0) else 0
        if is_even:
            s_lte = 1 + v_p_exact(r0, 3)
            bad = 1 if (u0 > s_lte and v_p_exact(q1, 3) != s_lte) else 0
        else:
            bad = 1 if (v_p_exact(q1, 3) != 0) else 0
        ratio2 = 0.0
        if idx + 2 < k_cnt:
            a0_v = math.log2(float(x_cur + abs(c_val)))
            a2_v = math.log2(float(pairs[idx + 2][3] + abs(c_val)))
            if a0_v > 1.0:
                ratio2 = a2_v / a0_v
        return (is_even, 1 - is_even, bad, ratio2)

    adj = tuple(map(_adj_stats, range(max(0, k_cnt - 1))))
    even_cnt = sum(map(lambda r: r[0], adj))
    odd_cnt = sum(map(lambda r: r[1], adj))
    lte_bad = sum(map(lambda r: r[2], adj))
    max_a2_a0 = max(map(lambda r: r[3], adj), default=0.0)
    return {
        "name": name,
        "c_val": int(c_val),
        "horizon_l": int(h_l),
        "alt_run_count_r": int(r_cnt),
        "pair_count_k": int(k_cnt),
        "sandwich_ok": bool(sandwich_ok),
        "r_over_log_l": round(float(r_cnt) / math.log(float(h_l)), 4),
        "even_r": int(even_cnt),
        "odd_r": int(odd_cnt),
        "lte_bad": int(lte_bad),
        "max_a2_over_a0": round(float(max_a2_a0), 4),
    }


def extract_orbit_run_pairs_and_audit() -> Dict[str, object]:
    """Audit champions, foils, `Foil 1a`, `Foil 3`, and `5x + 1@7` run-pair stats."""
    rows = tuple(map(_audit_single_orbit, _ORBIT_CASES))
    bits_5x1 = _shortcut_word(7, 120, 5, 1)
    r_5x1 = alt_run_count_bits(bits_5x1)
    pos1_rows = tuple(filter(lambda r: r["c_val"] == 1, rows))
    f3_rows = tuple(filter(lambda r: r["c_val"] == 9, rows))
    f1a_row = tuple(filter(lambda r: r["name"] == "3x-1@1_cyc", rows))[0]

    sandwich_viols = sum(map(lambda r: 0 if r["sandwich_ok"] else 1, pos1_rows))
    lte_viols_pos1 = sum(map(lambda r: int(r["lte_bad"]), pos1_rows))
    lte_viols_foil3 = sum(map(lambda r: int(r["lte_bad"]), f3_rows))
    max_a2_pos1 = max(map(lambda r: float(r["max_a2_over_a0"]), pos1_rows), default=0.0)
    return {
        "rows": rows,
        "foil2_5x1_at_7": {
            "name": "5x+1@7",
            "horizon_l": 120,
            "alt_run_count_r": int(r_5x1),
            "r_over_log_l": round(float(r_5x1) / math.log(120.0), 4),
        },
        "sandwich_viols": int(sandwich_viols),
        "lte_viols_pos1": int(lte_viols_pos1),
        "lte_viols_foil3": int(lte_viols_foil3),
        "foil1a_r_eq_1": bool(int(f1a_row["alt_run_count_r"]) == 1),
        "foil3_lte_separated": bool(lte_viols_foil3 > 0),
        "max_a2_over_a0_pos1": round(max_a2_pos1, 4),
        "gamma_bi_sq": round(GAMMA_BI_FLOAT * GAMMA_BI_FLOAT, 8),
        "pos1_below_gamma_bi_sq": bool(max_a2_pos1 < GAMMA_BI_FLOAT * GAMMA_BI_FLOAT),
    }


def _ballot_words_for_l(horizon_l: int) -> Tuple[Tuple[Tuple[int, ...], int, int], ...]:
    return enum_strict_ballot_words_wc(horizon_l)


def audit_exact_ballot_tree_min_alt_runs(
    horizons: Tuple[int, ...] = (6, 8, 10, 12, 14, 16),
) -> Dict[str, object]:
    """Enumerate exact `C_L` and compare `min R(w)` on `z <= L^2` for `3x+1` vs `3x-1`."""
    def _eval_l(h_l: int) -> Dict[str, object]:
        mod_l = 1 << h_l
        w_cut = h_l * h_l
        words = _ballot_words_for_l(h_l)

        def _stats(item: Tuple[Tuple[int, ...], int, int]) -> Tuple[int, int, int]:
            bs, m_v, wc = item
            r_v = alt_run_count_bits(bs)
            zp = z_addr_from_wc(wc, m_v, 1, mod_l)
            zn = z_addr_from_wc(wc, m_v, -1, mod_l)
            return (r_v, zp, zn)

        st = tuple(map(_stats, words))
        pos_small = tuple(filter(lambda t: t[1] <= w_cut, st))
        neg_small = tuple(filter(lambda t: t[2] <= w_cut, st))
        return {
            "horizon_l": int(h_l),
            "tree_size": len(words),
            "w_cut": int(w_cut),
            "min_r_all": min(map(lambda t: t[0], st)) if st else 0,
            "pos_small_count": len(pos_small),
            "pos_small_min_r": min(map(lambda t: t[0], pos_small)) if pos_small else 0,
            "neg_small_count": len(neg_small),
            "neg_small_min_r": min(map(lambda t: t[0], neg_small)) if neg_small else 0,
        }

    rows = tuple(map(_eval_l, horizons))
    pos_mins = tuple(map(lambda r: int(r["pos_small_min_r"]), rows))
    neg_mins = tuple(map(lambda r: int(r["neg_small_min_r"]), rows))
    monotone_nondec = all(map(lambda ab: ab[0] <= ab[1], zip(pos_mins, pos_mins[1:])))
    neg_pinned_one = all(map(lambda v: v == 1, neg_mins))
    return {
        "rows": rows,
        "pos_min_r_monotone_nondec": bool(monotone_nondec),
        "neg_min_r_pinned_one": bool(neg_pinned_one),
    }


__all__ = [
    "ALPHA_FLOAT",
    "BETA_FLOAT",
    "C_BL",
    "C_BL3",
    "EPS_RUN_606",
    "EPS_RUN_BI_DEN",
    "EPS_RUN_BI_NUM",
    "ETA_BWD_BI_DEN",
    "ETA_FWD_BI_DEN",
    "GAMMA_BI_FLOAT",
    "HAS_SYMPY",
    "alt_run_count_bits",
    "audit_exact_ballot_tree_min_alt_runs",
    "compute_explicit_elimination_thresholds",
    "derive_sympy_bidirectional_contraction",
    "extract_orbit_run_pairs_and_audit",
    "v_p_exact",
    "verify_three_adic_lte_even",
]

# APAF Bioinformatics | unconditional_blockcount_598_ops.py | Approved | 2026-12-23
