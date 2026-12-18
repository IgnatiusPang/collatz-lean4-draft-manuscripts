"""Wall 1 Core (#585): Even-step ballot swap-hypercube, discrete trapezoid transfer, & conditioned bridge."""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
from itertools import chain, combinations, product
import math
from typing import Dict, Sequence, Tuple

from .grid2d import (
    BallotSkeleton,
    BohrSlabAnalyzer,
    LOG2_DIV_LOG3,
    LOG2_DIV_LOG5,
    signed_mod,
    slice_words,
    strict_continuation_density,
)
from .models import ParityWord, Verdict
from .probes import Probe, ProbeResult


def _is_even_step_ballot(word: ParityWord, a_mult: int = 3) -> bool:
    """Return True iff every 2-step prefix 2*(s+1) satisfies a_mult^(ones(2s+2)) > 4^(s+1)."""
    if word.length % 2 != 0:
        return False
    p_pairs = word.length // 2

    def _step(state: Tuple[int, bool], s_idx: int) -> Tuple[int, bool]:
        ones_so_far, ok_so_far = state
        b0 = (word.bits >> (2 * s_idx)) & 1
        b1 = (word.bits >> (2 * s_idx + 1)) & 1
        nxt_ones = ones_so_far + b0 + b1
        nxt_ok = ok_so_far and ((a_mult ** nxt_ones) > (1 << (2 * s_idx + 2)))
        return (nxt_ones, nxt_ok)

    _, final_ok = reduce(_step, range(p_pairs), (0, True))
    return final_ok


def _word_skeleton(word: ParityWord) -> Tuple[int, ...]:
    p_pairs = word.length // 2
    return tuple(
        ((word.bits >> (2 * s)) & 1) + ((word.bits >> (2 * s + 1)) & 1)
        for s in range(p_pairs)
    )


def even_step_ballot_swap_audit(
    p_list: Sequence[int] = (3, 4, 5, 6, 7, 8),
    k_sep: Sequence[int] = (4, 6, 8, 10),
) -> Dict[str, object]:
    """Audit C_{2P,M} inclusion in Fib(B_{P,M}), zero boundary pinning, exact swap cosine UB, and 5x+1 foil separation."""

    def _eval_p(p_pairs: int) -> Dict[str, object]:
        b_len = 2 * p_pairs
        m_ones = int(b_len * LOG2_DIV_LOG3) + 1
        p3 = 3 ** m_ones
        inv2_b = pow(1 << b_len, -1, p3)
        eta = round(p3 / 8)
        w_all = slice_words(b_len, m_ones)
        c_strict = tuple(filter(lambda w: w.is_strict_ballot(3), w_all))
        b_even = tuple(filter(lambda w: _is_even_step_ballot(w, 3), w_all))
        b_bits_set = set(w.bits for w in b_even)
        incl_viols = sum(1 for w in c_strict if w.bits not in b_bits_set)

        def _group_add(groups: Dict[Tuple[int, ...], Tuple[ParityWord, ...]], w: ParityWord) -> Dict[Tuple[int, ...], Tuple[ParityWord, ...]]:
            sig = _word_skeleton(w)
            groups[sig] = groups.get(sig, ()) + (w,)
            return groups

        skels = reduce(_group_add, b_even, {})

        def _check_sig(item: Tuple[Tuple[int, ...], Tuple[ParityWord, ...]]) -> Tuple[int, float]:
            sig, grp = item
            n1 = sum(1 for x in sig if x == 1)
            pin_bad = 0 if len(grp) == (1 << n1) else 1

            def _prod_step(state: Tuple[float, int], idx_x: Tuple[int, int]) -> Tuple[float, int]:
                prod, j_val = state
                s_idx, x_val = idx_x
                if x_val == 1:
                    rem = abs(signed_mod(eta * pow(1 << (b_len - 2 * s_idx), -1, 3 ** (j_val + 1)), 3 ** (j_val + 1)))
                    c_val = abs(math.cos(math.pi * rem / float(3 ** (j_val + 1))))
                    return (prod * c_val, j_val + 1)
                return (prod, j_val + x_val)

            prod_val, _ = reduce(_prod_step, enumerate(sig), (1.0, 0))
            return (pin_bad, float(1 << n1) * prod_val)

        sig_stats = tuple(map(_check_sig, skels.items()))
        pin_viols = sum(st[0] for st in sig_stats)
        ub_sum = sum(st[1] for st in sig_stats)

        exact_sum = reduce(
            lambda acc, w: acc + cmath.exp(2j * math.pi * ((eta * ((w.word_c * inv2_b) % p3)) % p3) / float(p3)),
            b_even,
            0.0j,
        )
        fac_ok = abs(exact_sum) <= ub_sum + 1e-9
        return {
            "P": p_pairs,
            "B": b_len,
            "M": m_ones,
            "W_card": len(w_all),
            "C_strict_card": len(c_strict),
            "B_even_card": len(b_even),
            "ratio_B_over_C": round(len(b_even) / float(max(1, len(c_strict))), 4),
            "incl_viols": incl_viols,
            "pin_viols": pin_viols,
            "fac_ok": fac_ok,
            "abs_S_norm": round(abs(exact_sum) / float(max(1, len(b_even))), 6),
            "swap_ub_norm": round(ub_sum / float(max(1, len(b_even))), 6),
        }

    p_rows = tuple(map(_eval_p, p_list))

    def _eval_sep(k_val: int) -> Dict[str, object]:
        d3 = strict_continuation_density(k_val, 3)
        d5 = strict_continuation_density(k_val, 5)
        return {
            "k": k_val,
            "dens_3x_plus_1": round(d3, 6),
            "dens_5x_plus_1": round(d5, 6),
            "foil2_above_quarter": d5 >= 0.25,
        }

    sep_rows = tuple(map(_eval_sep, k_sep))
    return {
        "incl_viols": sum(int(r["incl_viols"]) for r in p_rows),
        "pin_viols": sum(int(r["pin_viols"]) for r in p_rows),
        "fac_viols": sum(0 if r["fac_ok"] else 1 for r in p_rows),
        "foil2_separated": all(bool(r["foil2_above_quarter"]) for r in sep_rows)
        and (float(sep_rows[-1]["dens_3x_plus_1"]) < float(sep_rows[-1]["dens_5x_plus_1"])),
        "p_rows": list(p_rows),
        "sep_rows": list(sep_rows),
    }


def _dirichlet_abs(n_len: int, theta: float) -> float:
    s_val = math.sin(math.pi * theta)
    if abs(s_val) < 1e-14:
        return float(n_len)
    return abs(math.sin(math.pi * n_len * theta) / s_val)


def discrete_trapezoid_transfer_audit(
    m_list: Sequence[int] = (5, 6, 7),
    k_ext: int = 4,
    h_max: int = 60,
) -> Dict[str, object]:
    """Audit two-window p=2 discrete trapezoid covering on Z/M Z, exact DFT formula, and O(|h|^-2) tail."""
    mod_2k = 1 << k_ext

    def _eval_m(m_exp: int) -> Dict[str, object]:
        m_mod = 3 ** m_exp
        w_width = m_mod // 8
        l_a = m_mod // 2 + w_width
        shift2 = m_mod // 2 + 1

        def _phi1(z_val: int) -> float:
            lo = max(-w_width + 1, z_val - (l_a - 1))
            hi = min(0, z_val)
            return max(0, hi - lo + 1) / float(w_width)

        def _phi2(z_val: int) -> float:
            return _phi1(z_val - shift2)

        def _cov_at(y_val: int) -> float:
            return sum(_phi1(y_val + n_val * m_mod) + _phi2(y_val + n_val * m_mod) for n_val in (-1, 0, 1))

        min_cov = min(_phi1(y_val) + _phi2(y_val) for y_val in range(m_mod))
        max_per_cov = max(map(_cov_at, range(m_mod)))
        r_test = 3
        eta_r = round(r_test * m_mod / float(mod_2k))
        h_nonzero = tuple(filter(lambda h: h != 0, range(-h_max, h_max + 1)))

        def _eval_h(h_val: int) -> Tuple[float, float]:
            eta_h = (eta_r + h_val) % m_mod
            theta = r_test / float(mod_2k) - eta_h / float(m_mod)
            g_hat = _dirichlet_abs(l_a, theta) * _dirichlet_abs(w_width, theta) / float(m_mod * w_width)
            return (g_hat, g_hat * (h_val * h_val))

        h_vals = tuple(map(_eval_h, h_nonzero))
        max_h2_const = max(v[1] for v in h_vals)

        dft_max_err = 0.0
        if m_mod <= 300:
            y_rng = tuple(range(m_mod))

            def _g1_val(y_val: int) -> complex:
                return sum(
                    _phi1(y_val + n_val * m_mod)
                    * cmath.exp(2j * math.pi * ((r_test * (y_val + n_val * m_mod)) % mod_2k) / float(mod_2k))
                    for n_val in (-1, 0, 1)
                )

            g1_vals = tuple(map(_g1_val, y_rng))

            def _dft_err(h_val: int) -> float:
                eta_h = (eta_r + h_val) % m_mod
                dft_coeff = reduce(
                    lambda acc, y_v: acc + g1_vals[y_v] * cmath.exp(-2j * math.pi * ((eta_h * y_v) % m_mod) / float(m_mod)),
                    y_rng,
                    0.0j,
                ) / float(m_mod)
                theta = r_test / float(mod_2k) - eta_h / float(m_mod)
                exact_form = _dirichlet_abs(l_a, theta) * _dirichlet_abs(w_width, theta) / float(m_mod * w_width)
                return abs(abs(dft_coeff) - exact_form)

            dft_max_err = max(map(_dft_err, range(-10, 11)))

        h0_cut = 16
        tail_sum_h0 = sum(
            _eval_h(h_v)[0]
            for h_v in tuple(filter(lambda h: abs(h) >= h0_cut, range(-h_max, h_max + 1)))
        )
        return {
            "m_exp": m_exp,
            "M": m_mod,
            "W": w_width,
            "min_cov": round(min_cov, 6),
            "max_per_cov": round(max_per_cov, 6),
            "max_h2_const": round(max_h2_const, 5),
            "dft_max_err": dft_max_err,
            "tail_sum_H16": round(tail_sum_h0, 5),
            "tail_bound_2_div_H16": round(2.0 / float(h0_cut), 5),
        }

    rows = tuple(map(_eval_m, m_list))
    cov_ok = all(float(r["min_cov"]) >= 1.0 - 1e-12 and float(r["max_per_cov"]) <= 2.0 + 1e-12 for r in rows)
    dft_ok = all(float(r["dft_max_err"]) < 1e-10 for r in rows)
    decay_ok = all(float(r["max_h2_const"]) < 1.5 for r in rows)
    return {
        "cov_ok": cov_ok,
        "dft_ok": dft_ok,
        "decay_ok": decay_ok,
        "rows": list(rows),
    }


def _ballot_backward_counts(p_pairs: int, m_ones: int) -> Tuple[Tuple[int, ...], ...]:
    """Compute exact backward completion table N[s][j] over B_{P,M} loop-free."""
    skel = BallotSkeleton.build(p_pairs, m_ones, ballot_constrained=True)
    return tuple(map(lambda row: tuple(row.get(j, 0) for j in range(m_ones + 1)), skel.counts))


def _ballot_forward_corridor(
    p_pairs: int,
    m_ones: int,
    n_tbl: Tuple[Tuple[int, ...], ...],
) -> Tuple[float, float]:
    """Compute P(H >= 2 on [P/4, P/2]) and min P(sigma_s=1 | s,j) across (H>=2, slack>=4)."""
    s_lo = p_pairs // 4
    s_hi = p_pairs // 2
    init_row = tuple((1 if j == 0 else 0, 1 if j == 0 else 0) for j in range(m_ones + 1))

    def _fwd_step(
        state: Tuple[Tuple[Tuple[int, int], ...], float],
        s_idx: int,
    ) -> Tuple[Tuple[Tuple[int, int], ...], float]:
        cur_row, min_p1 = state
        ns = s_idx + 1
        pow4_ns = 1 << (2 * ns)

        def _contrib(j_val: int) -> Tuple[int, int, float]:
            fa, fg = cur_row[j_val]
            if fa == 0:
                return (0, 0, min_p1)
            local_min = min_p1
            if s_lo <= s_idx <= s_hi and n_tbl[s_idx][j_val] > 0:
                h_val = j_val - 2.0 * s_idx * LOG2_DIV_LOG3
                rem_slack = min(m_ones - j_val, 2 * (p_pairs - s_idx) - (m_ones - j_val))
                if h_val >= 2.0 and rem_slack >= 4:
                    p1 = (2.0 * n_tbl[s_idx + 1][j_val + 1] if j_val + 1 <= m_ones else 0.0) / float(n_tbl[s_idx][j_val])
                    local_min = min(local_min, p1)
            return (fa, fg, local_min)

        contribs = tuple(map(_contrib, range(m_ones + 1)))
        nxt_min_p1 = min(c[2] for c in contribs)

        def _next_cell(nj: int) -> Tuple[int, int]:
            if (3 ** nj) <= pow4_ns:
                return (0, 0)
            in_mid = s_lo <= ns <= s_hi
            h_ok = (not in_mid) or ((nj - 2.0 * ns * LOG2_DIV_LOG3) >= 2.0)

            def _add_sig(acc: Tuple[int, int], sig_wt: Tuple[int, int]) -> Tuple[int, int]:
                sig, wt = sig_wt
                oj = nj - sig
                if oj < 0:
                    return acc
                fa, fg, _ = contribs[oj]
                return (acc[0] + wt * fa, acc[1] + (wt * fg if h_ok else 0))

            return reduce(_add_sig, ((0, 1), (1, 2), (2, 1)), (0, 0))

        return (tuple(map(_next_cell, range(m_ones + 1))), nxt_min_p1)

    final_row, final_min_p1 = reduce(_fwd_step, range(p_pairs), (init_row, 1.0))
    tot_paths = max(1, n_tbl[0][0])
    good_paths = final_row[m_ones][1]
    return (good_paths / float(tot_paths), final_min_p1)


def _ballot_swap_dp_one_xi(
    p_pairs: int,
    m_ones: int,
    k_ext: int,
    xi_val: int,
    tot_b_even: int,
) -> Tuple[float, int]:
    """Run exact ballot-constrained swap-cosine & loud-step DP for one xi loop-free."""
    b_len = 2 * p_pairs
    p3 = 3 ** m_ones
    pow3_tbl = tuple(3 ** j for j in range(m_ones + 1))
    eta = (xi_val * pow(1 << (b_len + k_ext), -1, p3)) % p3
    inf_i = 10 ** 9
    init_row = tuple((1.0 if j == 0 else 0.0, 0 if j == 0 else inf_i) for j in range(m_ones + 1))

    def _dp_step(
        state: Tuple[Tuple[Tuple[float, int], ...], int],
        s_idx: int,
    ) -> Tuple[Tuple[Tuple[float, int], ...], int]:
        cur_row, p2 = state
        base = (eta * p2) % p3
        ns = s_idx + 1
        pow4_ns = 1 << (2 * ns)

        def _row_info(j_val: int) -> Tuple[float, int]:
            if j_val < m_ones:
                p3j = pow3_tbl[j_val + 1]
                th = abs(signed_mod(base, p3j)) / float(p3j)
                return (abs(math.cos(math.pi * th)), 1 if th >= (1.0 / 26.0) else 0)
            return (1.0, 0)

        s_info = tuple(map(_row_info, range(m_ones + 1)))

        def _next_cell(nj: int) -> Tuple[float, int]:
            if (3 ** nj) <= pow4_ns:
                return (0.0, inf_i)

            def _add_sig(acc: Tuple[float, int], sig_wt: Tuple[int, float]) -> Tuple[float, int]:
                sig, wt = sig_wt
                oj = nj - sig
                if oj < 0:
                    return acc
                dp_v, ld_v = cur_row[oj]
                if dp_v == 0.0:
                    return acc
                cv, lv = s_info[oj]
                mult = (wt * cv) if sig == 1 else wt
                nxt_ld = ld_v + lv
                return (acc[0] + mult * dp_v, min(acc[1], nxt_ld))

            return reduce(_add_sig, ((0, 1.0), (1, 2.0), (2, 1.0)), (0.0, inf_i))

        return (tuple(map(_next_cell, range(m_ones + 1))), (p2 * 4) % p3)

    final_row, _ = reduce(_dp_step, range(p_pairs), (init_row, 1))
    return (final_row[m_ones][0] / float(max(1, tot_b_even)), final_row[m_ones][1])


def conditioned_ballot_bridge_audit(
    p_list: Sequence[int] = (10, 20, 30, 40, 50),
    k_ext: int = 4,
    xi_cap: int = 31,
) -> Dict[str, object]:
    """Audit interior corridor swap probability >= 0.35 and ballot swap-cosine DP decay across B = 20..100."""
    xi_cands = tuple(filter(lambda x: x % 3 != 0, range(1, xi_cap + 1)))

    def _eval_p(p_pairs: int) -> Dict[str, object]:
        b_len = 2 * p_pairs
        m_ones = int(b_len * LOG2_DIV_LOG3) + 1
        n_tbl = _ballot_backward_counts(p_pairs, m_ones)
        prob_good, min_p1 = _ballot_forward_corridor(p_pairs, m_ones, n_tbl)
        tot_b = n_tbl[0][0]
        dp_res = tuple(map(lambda xi: _ballot_swap_dp_one_xi(p_pairs, m_ones, k_ext, xi, tot_b), xi_cands))
        max_ub = max(r[0] for r in dp_res)
        min_loud = min(r[1] for r in dp_res)
        return {
            "P": p_pairs,
            "B": b_len,
            "M": m_ones,
            "prob_H_ge_2": round(prob_good, 4),
            "min_p1_interior": round(min_p1, 4),
            "max_ub_ballot": round(max_ub, 6),
            "min_loud_ballot": min_loud,
        }

    rows = tuple(map(_eval_p, p_list))
    ubs = tuple(float(r["max_ub_ballot"]) for r in rows)
    louds = tuple(int(r["min_loud_ballot"]) for r in rows)
    p1_ok = all(float(r["min_p1_interior"]) >= 0.35 for r in rows)
    decay_ok = all(ubs[i] > ubs[i + 1] for i in range(len(ubs) - 1)) and louds[-1] > louds[0]
    return {
        "p1_floor_ok": p1_ok,
        "monotone_decay_ok": decay_ok,
        "rows": list(rows),
    }


def collinearity_bad_freq_multiplicity_probe(
    bits_list: Sequence[int] = (20, 24, 30, 36),
    h0_max: int = 2,
) -> Dict[str, object]:
    """Audit #584-upgraded 2D collinearity multiplicity bounds at linear k = floor(B/6) and check barrier."""

    def _eval_b(bits: int) -> Dict[str, object]:
        m1 = int(bits * LOG2_DIV_LOG3) + 1
        k_ext = max(3, bits // 6)
        mod_2k = 1 << k_ext
        p3 = 3 ** m1
        r_vals = tuple(range(1, min(mod_2k, 32)))
        analyzer = BohrSlabAnalyzer(bits=bits, m1=m1, k_ext=k_ext)

        def _eval_r(r_val: int) -> Dict[str, int]:
            eta_r = round(r_val * p3 / float(mod_2k))
            xi_r = mod_2k * eta_r - r_val * p3
            dj, a_s, b_s, j_a, u_a = analyzer.largest_quiet_slab(xi_r)
            j_b = j_a + dj
            rhs_gap = 13 * (3 ** max(0, j_b - j_a))
            lhs_xi = mod_2k * (h0_max + 1)
            gap_holds = 1 if (rhs_gap > lhs_xi and dj >= 1) else 0
            return {
                "r": r_val,
                "xi_r": xi_r,
                "dj": dj,
                "a": a_s,
                "b": b_s,
                "j_a": j_a,
                "j_b": j_b,
                "u_a": u_a,
                "gap_holds": gap_holds,
            }

        r_rows = tuple(map(_eval_r, r_vals))
        max_dj = max(int(row["dj"]) for row in r_rows)
        n_gap_slabs = sum(int(row["gap_holds"]) for row in r_rows)

        # Group by (a, j_a, j_b) windows where gap_holds == 1 and check primitive-ray collinearity bounds
        gap_rows = tuple(filter(lambda row: int(row["gap_holds"]) == 1 and int(row["u_a"]) != 0, r_rows))

        def _win_add(
            acc: Dict[Tuple[int, int, int], Tuple[Dict[str, int], ...]],
            row: Dict[str, int],
        ) -> Dict[Tuple[int, int, int], Tuple[Dict[str, int], ...]]:
            key = (int(row["a"]), int(row["j_a"]), int(row["j_b"]))
            acc[key] = acc.get(key, ()) + (row,)
            return acc

        win_map = reduce(_win_add, gap_rows, {})

        def _check_win(item: Tuple[Tuple[int, int, int], Tuple[Dict[str, int], ...]]) -> Tuple[int, int]:
            (_a_s, j_a, _j_b), grp = item
            u_base = int(grp[0]["u_a"])
            xi_base = int(grp[0]["xi_r"])
            collinear_bad = sum(
                1
                for row in grp
                if (u_base * int(row["xi_r"])) != (int(row["u_a"]) * xi_base)
            )
            g_val = math.gcd(abs(u_base), abs(xi_base))
            u0 = abs(u_base) // g_val
            xi0 = abs(xi_base) // g_val
            n_bad = len(grp)
            u_cap_bad = 0 if (13 * n_bad * u0 < (3 ** (j_a + 1))) else 1
            xi_cap_bad = 0 if ((n_bad - 1) * xi0 <= mod_2k) else 1
            return (collinear_bad + u_cap_bad + xi_cap_bad, n_bad)

        win_stats = tuple(map(_check_win, win_map.items()))
        mult_viols = sum(st[0] for st in win_stats)
        max_n_bad = max((st[1] for st in win_stats), default=0)
        return {
            "B": bits,
            "m1": m1,
            "k": k_ext,
            "r_checked": len(r_vals),
            "max_dj": max_dj,
            "n_gap_slabs": n_gap_slabs,
            "n_distinct_windows": len(win_map),
            "max_ray_multiplicity": max_n_bad,
            "collinearity_mult_violations": mult_viols,
            "ratio_max_dj_over_k": round(max_dj / float(k_ext), 3),
        }

    rows = tuple(map(_eval_b, bits_list))
    mult_viols_tot = sum(int(r["collinearity_mult_violations"]) for r in rows)
    # Union-over-windows counting O(B^2 * k) vs. worst-case dj ~ O(k): check whether linear-k Ridout-free barrier hits
    linear_k_barrier_hit = any(float(r["ratio_max_dj_over_k"]) >= 1.0 for r in rows)
    return {
        "collinearity_mult_violations": mult_viols_tot,
        "linear_k_non_ridout_barrier_hit": linear_k_barrier_hit,
        "rows": list(rows),
    }


@dataclass(frozen=True)
class BallotSwapTrapezoidConfig:
    """Configuration for BallotSwapTrapezoidProbe (#585)."""

    p_swap_list: Tuple[int, ...] = (3, 4, 5, 6, 7, 8)
    k_sep_list: Tuple[int, ...] = (4, 6, 8, 10)
    m_trap_list: Tuple[int, ...] = (5, 6, 7)
    p_bridge_list: Tuple[int, ...] = (10, 20, 30, 40, 50)
    collinearity_bits: Tuple[int, ...] = (20, 24, 30, 36)
    seed: int = 42


class BallotSwapTrapezoidProbe(Probe):
    """Run #585 audits: even-step ballot hypercube, discrete trapezoid transfer, zero-sqrt(B) bridge, & collinearity."""

    name = "ballot_swap_trapezoid_probe"

    def run(self, config: BallotSwapTrapezoidConfig) -> ProbeResult:
        swap_res = even_step_ballot_swap_audit(config.p_swap_list, config.k_sep_list)
        trap_res = discrete_trapezoid_transfer_audit(config.m_trap_list)
        bridge_res = conditioned_ballot_bridge_audit(config.p_bridge_list)
        col_res = collinearity_bad_freq_multiplicity_probe(config.collinearity_bits)

        pillars_clean = (
            int(swap_res["incl_viols"]) == 0
            and int(swap_res["pin_viols"]) == 0
            and int(swap_res["fac_viols"]) == 0
            and bool(swap_res["foil2_separated"])
            and bool(trap_res["cov_ok"])
            and bool(trap_res["dft_ok"])
            and bool(trap_res["decay_ok"])
            and bool(bridge_res["p1_floor_ok"])
            and bool(bridge_res["monotone_decay_ok"])
            and int(col_res["collinearity_mult_violations"]) == 0
        )
        verdict = Verdict.PASSED if pillars_clean else Verdict.KILLED
        if not pillars_clean:
            ev_mode = "pillar_invariant_failed"
        elif bool(col_res["linear_k_non_ridout_barrier_hit"]):
            ev_mode = "fixed_k_cleared_linear_k_collinearity_barrier"
        else:
            ev_mode = "all_pillars_and_linear_k_cleared"

        metrics: Dict[str, object] = {
            "incl_viols": swap_res["incl_viols"],
            "pin_viols": swap_res["pin_viols"],
            "fac_viols": swap_res["fac_viols"],
            "foil2_separated": swap_res["foil2_separated"],
            "trapezoid_cov_ok": trap_res["cov_ok"],
            "trapezoid_dft_ok": trap_res["dft_ok"],
            "trapezoid_decay_ok": trap_res["decay_ok"],
            "p1_floor_ok": bridge_res["p1_floor_ok"],
            "bridge_decay_ok": bridge_res["monotone_decay_ok"],
            "collinearity_mult_violations": col_res["collinearity_mult_violations"],
            "linear_k_non_ridout_barrier_hit": col_res["linear_k_non_ridout_barrier_hit"],
            "even_ballot_swap": swap_res,
            "discrete_trapezoid": trap_res,
            "conditioned_bridge": bridge_res,
            "collinearity_multiplicity": col_res,
        }
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=ev_mode,
            seed=config.seed,
            metrics=metrics,
            witnesses=tuple(bridge_res["rows"][-1:]),
        )


# APAF Bioinformatics | ballot_swap_trapezoid.py | Approved | 2026-12-18
