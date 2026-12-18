"""Wall 1 Core (#587): Universal Farey-lifting quiet-slab lock, ballot log-concavity, & vertex-loud supermartingale."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import product
import math
from typing import Dict, Sequence, Tuple

from .grid2d import (
    BallotSkeleton,
    LOG2_DIV_LOG3,
    foil2_continuation_separation,
    signed_mod,
    v2,
)
from .models import Verdict
from .probes import Probe, ProbeResult


def bezout_farey_subset_audit() -> Dict[str, object]:
    """Exhaustively verify Bezout L1 norm * (max(S)/gcd(S)) <= 40 over all 255 subsets of {1..8}."""
    def _eval_mask(acc: Tuple[int, int, int, Tuple[int, ...]], mask: int) -> Tuple[int, int, int, Tuple[int, ...]]:
        checked, max_norm, worst_prod, worst_sub = acc
        sub = tuple(i + 1 for i in range(8) if (mask >> i) & 1)
        g_val = reduce(math.gcd, sub)

        def _bfs_layer(state: Tuple[Dict[int, int], Tuple[int, ...]], _step: int) -> Tuple[Dict[int, int], Tuple[int, ...]]:
            dist, frontier = state
            if g_val in dist or not frontier:
                return state

            def _expand_node(nxt_acc: Tuple[Dict[int, int], list], x_val: int) -> Tuple[Dict[int, int], list]:
                d_cur = nxt_acc[0][x_val]

                def _try_a(cur_acc: Tuple[Dict[int, int], list], a_val: int) -> Tuple[Dict[int, int], list]:
                    d_map, fr_list = cur_acc

                    def _try_sign(s_acc: Tuple[Dict[int, int], list], y_val: int) -> Tuple[Dict[int, int], list]:
                        dm, fl = s_acc
                        if -64 <= y_val <= 64 and y_val not in dm:
                            dm[y_val] = d_cur + 1
                            fl.append(y_val)
                        return (dm, fl)

                    return reduce(_try_sign, (x_val + a_val, x_val - a_val), (d_map, fr_list))

                return reduce(_try_a, sub, nxt_acc)

            new_dist, new_frontier = reduce(_expand_node, frontier, (dist, []))
            return (new_dist, tuple(new_frontier))

        final_dist, _ = reduce(_bfs_layer, range(1, 10), ({0: 0}, (0,)))
        l1_norm = int(final_dist.get(g_val, 999))
        max_m = max(sub) // g_val
        prod = l1_norm * max_m
        next_norm = max(max_norm, l1_norm)
        if prod > worst_prod:
            return (checked + 1, next_norm, prod, sub)
        return (checked + 1, next_norm, worst_prod, worst_sub)

    checked, max_norm, worst_prod, worst_sub = reduce(_eval_mask, range(1, 1 << 8), (0, 0, 0, ()))
    c_universal = 2 * 13 * (worst_prod + 1) + 1
    return {
        "subsets_checked": checked,
        "max_l1_bezout_norm": max_norm,
        "worst_prod": worst_prod,
        "worst_subset": list(worst_sub),
        "c_universal": c_universal,
    }


def _build_exact_alpha_and_a(
    p_pairs: int,
    m_ones: int,
    dp_cnt: Sequence[Dict[int, int]],
) -> Tuple[int, Tuple[Dict[int, int], ...], Tuple[Dict[int, int], ...]]:
    """Build exact natural-number alpha(s, j) = 3^(M-1-j) * a(2*(P-s), j+1) and verify factorisation."""
    p3 = 3 ** m_ones
    inv_2b = pow(1 << (2 * p_pairs), -1, p3)

    def _build_step(s_idx: int) -> Tuple[int, Dict[int, int], Dict[int, int]]:
        p2 = 1 << (2 * s_idx)
        u_exp = 2 * (p_pairs - s_idx)
        p2_u = 1 << u_exp

        def _put_j(acc: Tuple[int, Dict[int, int], Dict[int, int]], j_val: int) -> Tuple[int, Dict[int, int], Dict[int, int]]:
            viols, a_map, al_map = acc
            if (j_val + 1) not in dp_cnt[s_idx + 1]:
                return acc
            mod3 = 3 ** (j_val + 1)
            a_val = pow(p2_u, -1, mod3)
            al_exact = (3 ** (m_ones - 1 - j_val)) * a_val
            al_mod = (pow(3, m_ones - 1 - j_val) * p2 * inv_2b) % p3
            bad = 1 if al_exact != al_mod else 0
            a_map[j_val] = a_val
            al_map[j_val] = al_exact
            return (viols + bad, a_map, al_map)

        return reduce(_put_j, dp_cnt[s_idx].keys(), (0, {}, {}))

    per_s = tuple(map(_build_step, range(p_pairs)))
    fact_viols = sum(int(x[0]) for x in per_s)
    a_vals = tuple(x[1] for x in per_s)
    alphas = tuple(x[2] for x in per_s)
    return fact_viols, a_vals, alphas


def universal_farey_quiet_slab_audit(
    bk_h_list: Sequence[Tuple[int, int, int]] = ((36, 6, 4), (48, 7, 4)),
    c_thresh: int = 1067,
) -> Dict[str, object]:
    """Verify exact N-factorisation and Universal Farey-Lifting 3-adic lock on 100% of non-mod-8 (r, h)."""
    def _eval_case(triple: Tuple[int, int, int]) -> Dict[str, object]:
        b_len, k_ext, h0 = triple
        p_pairs = b_len // 2
        m_ones = int(b_len * LOG2_DIV_LOG3) + 1
        p3 = 3 ** m_ones
        dp_cnt = BallotSkeleton.build(p_pairs, m_ones).counts
        fact_viols, a_vals, alphas = _build_exact_alpha_and_a(p_pairs, m_ones, dp_cnt)

        mod_2k = 1 << k_ext
        rh_pairs = tuple(product(range(mod_2k), range(-h0, h0 + 1)))

        def _check_rh(acc: Dict[str, int], pair: Tuple[int, int]) -> Dict[str, int]:
            r_val, h_val = pair
            v2_r = k_ext if r_val == 0 else v2(r_val)
            ell = k_ext - v2_r
            if ell <= 3 and h_val == 0:
                return acc
            r_odd = 0 if r_val == 0 else (r_val >> v2_r)
            mod_l = 1 << ell
            xi = signed_mod(-r_odd * p3, mod_l) if ell > 0 else 0
            if ell == 0:
                q_set = ()
                q0 = 1
                xi_tilde = 0
                k0 = 0
            else:
                q_set = tuple(
                    abs(q)
                    for q in range(-8, 4)
                    if q != 0 and c_thresh * abs(signed_mod(q * xi, mod_l)) < 13 * mod_l
                )
                if not q_set:
                    q0 = 1
                    xi_tilde = xi
                    k0 = (r_odd * p3 + xi) // mod_l
                else:
                    q0 = reduce(math.gcd, q_set)
                    xi_tilde = signed_mod(q0 * xi, mod_l)
                    k0 = (q0 * r_odd * p3 + xi_tilde) // mod_l

            target = xi_tilde + mod_l * q0 * h_val
            if target == 0 or abs(target) > mod_l * (8 * abs(h_val) + 1):
                acc["nonzero_viols"] += 1

            denom = mod_l * p3

            def _quiet_s(s_idx: int) -> Dict[int, int]:
                def _put_j(qmap: Dict[int, int], item: Tuple[int, int]) -> Dict[int, int]:
                    j_val, al = item
                    num = r_odd * al * p3 + h_val * al * mod_l
                    n_int = (2 * num + denom) // (2 * denom)
                    if c_thresh * abs(num - n_int * denom) < denom:
                        qmap[j_val] = n_int
                    return qmap

                return reduce(_put_j, alphas[s_idx].items(), {})

            quiet_n = tuple(map(_quiet_s, range(p_pairs)))
            is_branch1 = (ell >= 4) and (not q_set) and (h_val == 0)

            def _check_s(s_acc: Dict[str, int], s_idx: int) -> Dict[str, int]:
                def _check_j(j_acc: Dict[str, int], item: Tuple[int, int]) -> Dict[str, int]:
                    j_val, n_s = item
                    p3_j1 = 3 ** (j_val + 1)
                    u_s = q0 * n_s * p3_j1 - (k0 + q0 * h_val) * a_vals[s_idx][j_val]
                    if 2 * c_thresh * abs(u_s) >= (c_thresh + 2) * p3_j1:
                        j_acc["u_bound_viols"] += 1
                    if (ell == 0 or q_set) and c_thresh * abs(u_s) >= 73 * p3_j1:
                        j_acc["u_bound_tight_viols"] += 1

                    def _check_d(d_acc: Dict[str, int], d_val: int) -> Dict[str, int]:
                        j_next = j_val + d_val
                        if j_next not in quiet_n[s_idx + 1]:
                            return d_acc
                        d_acc["edges_checked"] += 1
                        n_next = quiet_n[s_idx + 1][j_next]
                        u_next = q0 * n_next * (3 ** (j_next + 1)) - (k0 + q0 * h_val) * a_vals[s_idx + 1][j_next]
                        if u_next != 4 * u_s:
                            d_acc["step_viols"] += 1
                        lhs = ((1 << (2 * (p_pairs - s_idx) + ell)) * u_s + target) % (3 ** (j_next + 1))
                        if lhs != 0:
                            d_acc["div_viols"] += 1
                        if is_branch1:
                            rem_s = signed_mod(r_odd * alphas[s_idx][j_val], mod_l)
                            rem_next = signed_mod(r_odd * alphas[s_idx + 1][j_next], mod_l)
                            if rem_s != 0 and (3 ** d_val) * rem_next != 4 * rem_s:
                                d_acc["uf_viols"] += 1
                        return d_acc

                    return reduce(_check_d, (0, 1, 2), j_acc)

                return reduce(_check_j, quiet_n[s_idx].items(), s_acc)

            acc["freqs_checked"] += 1
            return reduce(_check_s, range(p_pairs - 1), acc)

        init_acc = {
            "freqs_checked": 0,
            "edges_checked": 0,
            "step_viols": 0,
            "u_bound_viols": 0,
            "u_bound_tight_viols": 0,
            "div_viols": 0,
            "nonzero_viols": 0,
            "uf_viols": 0,
        }
        st = reduce(_check_rh, rh_pairs, init_acc)
        return {
            "B": b_len,
            "k": k_ext,
            "H0": h0,
            "C": c_thresh,
            "fact_viols": fact_viols,
            "freqs_checked": st["freqs_checked"],
            "edges_checked": st["edges_checked"],
            "step_viols": st["step_viols"],
            "u_bound_viols": st["u_bound_viols"],
            "u_bound_tight_viols": st["u_bound_tight_viols"],
            "div_viols": st["div_viols"],
            "nonzero_viols": st["nonzero_viols"],
            "uf_viols": st["uf_viols"],
        }

    rows = tuple(map(_eval_case, bk_h_list))
    return {
        "fact_viols": sum(int(r["fact_viols"]) for r in rows),
        "step_viols": sum(int(r["step_viols"]) for r in rows),
        "u_bound_viols": sum(int(r["u_bound_viols"]) for r in rows),
        "u_bound_tight_viols": sum(int(r["u_bound_tight_viols"]) for r in rows),
        "div_viols": sum(int(r["div_viols"]) for r in rows),
        "nonzero_viols": sum(int(r["nonzero_viols"]) for r in rows),
        "uf_viols": sum(int(r["uf_viols"]) for r in rows),
        "total_edges_checked": sum(int(r["edges_checked"]) for r in rows),
        "rows": list(rows),
    }


def ballot_log_concavity_and_corridor_audit(
    b_list: Sequence[int] = (40, 80, 120, 200),
) -> Dict[str, object]:
    """Verify exact ballot DP log-concavity, right-of-mode p1 floor, and corridor escape scaling."""
    def _eval_b(b_len: int) -> Dict[str, object]:
        p_pairs = b_len // 2
        m_ones = int(b_len * LOG2_DIV_LOG3) + 1
        dp_cnt = BallotSkeleton.build(p_pairs, m_ones).counts
        z0 = dp_cnt[0][0]
        s_lo = max(2, p_pairs // 6)
        s_hi = min(p_pairs - 3, (5 * p_pairs) // 6)

        def _check_lc_s(acc: Tuple[int, int, int], s_idx: int) -> Tuple[int, int, int]:
            lc_v, sup_v, mp1_v = acc
            row = dp_cnt[s_idx]
            js = sorted(row.keys())
            if not js or len(js) != (js[-1] - js[0] + 1):
                sup_v += 1

            def _check_j(sub_v: Tuple[int, int], j_val: int) -> Tuple[int, int]:
                lcv, mv = sub_v
                v = row[j_val]
                if v * v < row.get(j_val - 1, 0) * row.get(j_val + 1, 0):
                    lcv += 1
                nxt = dp_cnt[s_idx + 1]
                d0 = nxt.get(j_val, 0)
                d1 = nxt.get(j_val + 1, 0)
                d2 = nxt.get(j_val + 2, 0)
                r_rem = p_pairs - s_idx - 1
                m_rem = m_ones - (j_val + 1)
                if d1 > 0 and d2 <= d1 and 0 <= m_rem <= 2 * r_rem:
                    # p_1 = 2*d1 / (d0 + 2*d1 + d2) >= 2 / (3 + (2r - m)/(m + 1))
                    rhs_den = 3.0 + float(2 * r_rem - m_rem) / float(m_rem + 1)
                    if float(2 * d1) / float(d0 + 2 * d1 + d2) + 1e-12 < 2.0 / rhs_den:
                        mv += 1
                return (lcv, mv)

            lc_v2, mp1_v2 = reduce(_check_j, js, (lc_v, mp1_v))
            return (lc_v2, sup_v, mp1_v2)

        lc_viols, support_viols, mode_p1_viols = reduce(_check_lc_s, range(1, p_pairs), (0, 0, 0))

        # Build good corridor G & min_p1_G
        def _corridor_s(acc: Tuple[list, float], s_idx: int) -> Tuple[list, float]:
            g_sets, min_p1 = acc
            j_min = int((2 * s_idx) * LOG2_DIV_LOG3) + 1
            r_next = p_pairs - s_idx - 1

            def _scan_j(sub: Tuple[set, float], j_val: int) -> Tuple[set, float]:
                s_set, mp = sub
                m_rem = m_ones - (j_val + 1)
                if j_val >= j_min + 1 and (0.25 * (2 * r_next) <= m_rem <= 0.85 * (2 * r_next)):
                    s_set.add(j_val)
                    p1 = (2.0 * dp_cnt[s_idx + 1].get(j_val + 1, 0)) / float(dp_cnt[s_idx][j_val])
                    mp = min(mp, p1)
                return (s_set, mp)

            g_set, new_mp = reduce(_scan_j, dp_cnt[s_idx].keys(), (set(), min_p1))
            g_sets[s_idx] = g_set
            return (g_sets, new_mp)

        init_g = [set() for _ in range(p_pairs)]
        g_maps, min_p1_g = reduce(_corridor_s, range(s_lo, s_hi + 1), (init_g, 1.0))

        # Exact escape probability via restricted DP
        dp_good_init = [dict() for _ in range(p_pairs + 1)]
        dp_good_init[p_pairs][m_ones] = 1

        def _fill_good(dp_g: list, s_idx: int) -> list:
            nxt = dp_g[s_idx + 1]

            def _fill_j(acc: Dict[int, int], j_val: int) -> Dict[int, int]:
                if s_lo <= s_idx <= s_hi and j_val not in g_maps[s_idx]:
                    return acc
                tot = nxt.get(j_val, 0) + 2 * nxt.get(j_val + 1, 0) + nxt.get(j_val + 2, 0)
                if tot > 0:
                    acc[j_val] = tot
                return acc

            dp_g[s_idx] = reduce(_fill_j, dp_cnt[s_idx].keys(), {})
            return dp_g

        dp_good = reduce(_fill_good, range(p_pairs - 1, -1, -1), dp_good_init)
        p_esc = 1.0 - float(dp_good[0].get(0, 0)) / float(z0)
        return {
            "B": b_len,
            "P": p_pairs,
            "M": m_ones,
            "lc_viols": lc_viols,
            "support_viols": support_viols,
            "mode_p1_viols": mode_p1_viols,
            "min_p1_G": round(min_p1_g, 6),
            "p_escape_G": round(p_esc, 6),
            "p_escape_times_sqrtB": round(p_esc * math.sqrt(float(b_len)), 4),
        }

    rows = tuple(map(_eval_b, b_list))
    return {
        "lc_viols": sum(int(r["lc_viols"]) for r in rows),
        "support_viols": sum(int(r["support_viols"]) for r in rows),
        "mode_p1_viols": sum(int(r["mode_p1_viols"]) for r in rows),
        "min_p1_G_global": min(float(r["min_p1_G"]) for r in rows),
        "rows": list(rows),
    }


def vertex_loud_supermartingale_and_linear_k_probe(
    bk_wrap: Sequence[Tuple[int, int, int]] = ((48, 6, 2), (60, 6, 2)),
    bk_lin: Sequence[Tuple[int, int]] = ((36, 6), (48, 8), (60, 10), (72, 12)),
    c_wrap: int = 26,
    k_sep: Sequence[int] = (6, 8, 10, 12),
) -> Dict[str, object]:
    """Verify concrete vertex-loud backward-induction bounds, Foil 2 separation, and linear-k DE-0212."""
    eta = math.sin(math.pi / float(c_wrap)) ** 2

    def _eval_wrap(triple: Tuple[int, int, int]) -> Dict[str, object]:
        b_len, k_ext, h0 = triple
        p_pairs = b_len // 2
        m_ones = int(b_len * LOG2_DIV_LOG3) + 1
        p3 = 3 ** m_ones
        dp_cnt = BallotSkeleton.build(p_pairs, m_ones).counts
        z0 = float(dp_cnt[0][0])
        _, _, alphas = _build_exact_alpha_and_a(p_pairs, m_ones, dp_cnt)

        s_lo = max(2, p_pairs // 6)
        s_hi = min(p_pairs - 3, (5 * p_pairs) // 6)

        def _build_g(acc: Tuple[list, float], s_idx: int) -> Tuple[list, float]:
            g_sets, min_p1 = acc
            j_min = int((2 * s_idx) * LOG2_DIV_LOG3) + 1
            r_next = p_pairs - s_idx - 1

            def _put(sub: Tuple[set, float], j_val: int) -> Tuple[set, float]:
                s_set, mp = sub
                m_rem = m_ones - (j_val + 1)
                if j_val >= j_min + 1 and (0.25 * (2 * r_next) <= m_rem <= 0.85 * (2 * r_next)):
                    s_set.add(j_val)
                    mp = min(mp, (2.0 * dp_cnt[s_idx + 1].get(j_val + 1, 0)) / float(dp_cnt[s_idx][j_val]))
                return (s_set, mp)

            gs, new_mp = reduce(_put, dp_cnt[s_idx].keys(), (set(), min_p1))
            g_sets[s_idx] = gs
            return (g_sets, new_mp)

        g_maps, min_p1_g = reduce(_build_g, range(s_lo, s_hi + 1), ([set() for _ in range(p_pairs)], 1.0))

        dp_g_init = [dict() for _ in range(p_pairs + 1)]
        dp_g_init[p_pairs][m_ones] = 1

        def _fill_g(dp_g: list, s_idx: int) -> list:
            nxt = dp_g[s_idx + 1]

            def _put_j(acc: Dict[int, int], j_val: int) -> Dict[int, int]:
                if s_lo <= s_idx <= s_hi and j_val not in g_maps[s_idx]:
                    return acc
                tot = nxt.get(j_val, 0) + 2 * nxt.get(j_val + 1, 0) + nxt.get(j_val + 2, 0)
                if tot > 0:
                    acc[j_val] = tot
                return acc

            dp_g[s_idx] = reduce(_put_j, dp_cnt[s_idx].keys(), {})
            return dp_g

        dp_good = reduce(_fill_g, range(p_pairs - 1, -1, -1), dp_g_init)
        p_esc = 1.0 - float(dp_good[0].get(0, 0)) / z0
        gamma = 1.0 - min_p1_g * eta

        # Also check unconditioned Cramer-tilted walk q_1 = 2 * p * (1 - p)
        p_tilt = math.log(2.0) / math.log(3.0)
        q0_t = (1.0 - p_tilt) ** 2
        q1_t = 2.0 * p_tilt * (1.0 - p_tilt)
        q2_t = p_tilt ** 2
        gamma_u = 1.0 - q1_t * eta

        mod_2k = 1 << k_ext
        rh_pairs = tuple(product(range(mod_2k), range(-h0, h0 + 1)))

        def _check_one(acc: Tuple[int, int, int, int, float], pair: Tuple[int, int]) -> Tuple[int, int, int, int, float]:
            tested, sup_v, unc_v, min_rg, max_phi = acc
            r_val, h_val = pair
            v2_r = k_ext if r_val == 0 else v2(r_val)
            ell = k_ext - v2_r
            if ell <= 3 and h_val == 0:
                return acc

            init_e = [dict() for _ in range(p_pairs + 1)]
            init_e[p_pairs][m_ones] = 1.0
            init_r = [dict() for _ in range(p_pairs + 1)]
            init_r[p_pairs][m_ones] = 0
            init_u = [dict() for _ in range(p_pairs + 1)]
            init_u[p_pairs][m_ones] = (1.0, 0)

            def _step_dp(
                state: Tuple[list, list, list],
                s_idx: int,
            ) -> Tuple[list, list, list]:
                dp_e, dp_r, dp_u = state

                def _eval_j(
                    maps: Tuple[Dict[int, float], Dict[int, int], Dict[int, Tuple[float, int]]],
                    j_val: int,
                ) -> Tuple[Dict[int, float], Dict[int, int], Dict[int, Tuple[float, int]]]:
                    e_row, r_row, u_row = maps
                    val = dp_e[s_idx + 1].get(j_val, 0.0) + dp_e[s_idx + 1].get(j_val + 2, 0.0)
                    is_loud_all = False
                    is_loud_g = False
                    c_sq = 1.0
                    if (j_val + 1) in dp_e[s_idx + 1]:
                        al = alphas[s_idx][j_val]
                        th = float((r_val * al) % mod_2k) / float(mod_2k) + float((h_val * al) % p3) / float(p3)
                        th = th - round(th)
                        c_sq = math.cos(math.pi * th) ** 2
                        val += 2.0 * c_sq * dp_e[s_idx + 1][j_val + 1]
                        if c_wrap * abs(th) >= 1.0:
                            is_loud_all = True
                            if s_lo <= s_idx <= s_hi and j_val in g_maps[s_idx]:
                                is_loud_g = True
                    e_row[j_val] = val
                    if not (s_lo <= s_idx <= s_hi and j_val not in g_maps[s_idx]):
                        child_r = tuple(dp_r[s_idx + 1][j_val + d] for d in (0, 1, 2) if (j_val + d) in dp_r[s_idx + 1])
                        if child_r:
                            r_row[j_val] = min(child_r) + (1 if is_loud_g else 0)
                    # Unconditioned tilted DP
                    u0, r0 = dp_u[s_idx + 1].get(j_val, (1.0, 0))
                    u1, r1 = dp_u[s_idx + 1].get(j_val + 1, (1.0, 0))
                    u2, r2 = dp_u[s_idx + 1].get(j_val + 2, (1.0, 0))
                    g_val = q0_t * u0 + q1_t * c_sq * u1 + q2_t * u2
                    r_all = min(r0, r1, r2) + (1 if is_loud_all and (j_val + 1) in dp_e[s_idx + 1] else 0)
                    u_row[j_val] = (g_val, r_all)
                    return (e_row, r_row, u_row)

                er, rr, ur = reduce(_eval_j, dp_cnt[s_idx].keys(), ({}, {}, {}))
                dp_e[s_idx] = er
                dp_r[s_idx] = rr
                dp_u[s_idx] = ur
                return (dp_e, dp_r, dp_u)

            dp_e, dp_r, dp_u = reduce(_step_dp, range(p_pairs - 1, -1, -1), (init_e, init_r, init_u))
            phi = dp_e[0][0] / z0
            r_g = dp_r[0].get(0, 0)
            if phi > p_esc + (gamma ** r_g) + 1e-12:
                sup_v += 1
            g0, r0_all = dp_u[0][0]
            if g0 > (gamma_u ** r0_all) + 1e-12:
                unc_v += 1
            return (tested + 1, sup_v, unc_v, min(min_rg, r_g), max(max_phi, phi))

        tested, sup_v, unc_v, min_rg, max_phi = reduce(_check_one, rh_pairs, (0, 0, 0, 10 ** 9, 0.0))
        return {
            "B": b_len,
            "k": k_ext,
            "H0": h0,
            "tested": tested,
            "supermart_viols": sup_v,
            "uncond_viols": unc_v,
            "min_p1_G": round(min_p1_g, 4),
            "p_escape_G": round(p_esc, 4),
            "min_R_G": min_rg,
            "max_Phi_wrap": float(f"{max_phi:.6e}"),
        }

    wrap_rows = tuple(map(_eval_wrap, bk_wrap))

    # Linear-k UF single-slab ceiling diagnostic (DE-0212)
    def _eval_lin(pair: Tuple[int, int]) -> Dict[str, object]:
        b_len, k_ext = pair
        p_pairs = b_len // 2
        s_lo = max(2, p_pairs // 6)
        s_hi = min(p_pairs - 3, (5 * p_pairs) // 6)
        uf_lower = float(s_hi - s_lo + 1) / (float(k_ext) / 2.0 + 1.0)
        return {
            "B": b_len,
            "k": k_ext,
            "corridor_len": s_hi - s_lo + 1,
            "uf_single_slab_lower": round(uf_lower, 3),
        }

    lin_rows = tuple(map(_eval_lin, bk_lin))
    sep_rows, foil2_ok = foil2_continuation_separation(k_sep)
    barrier_hit = all(float(r["uf_single_slab_lower"]) < 4.5 for r in lin_rows)
    return {
        "supermart_viols": sum(int(r["supermart_viols"]) for r in wrap_rows),
        "uncond_viols": sum(int(r["uncond_viols"]) for r in wrap_rows),
        "foil2_separated": foil2_ok,
        "linear_k_single_slab_barrier_hit": barrier_hit,
        "wrap_rows": list(wrap_rows),
        "linear_k_rows": list(lin_rows),
        "sep_rows": list(sep_rows),
    }


@dataclass(frozen=True)
class FareyVertexLoudConfig:
    """Configuration for Wall 1 Core #587 Farey-lifting & vertex-loud supermartingale probe."""

    max_bits: int = 60
    c_thresh: int = 1067
    seed: int = 42


class FareyVertexLoudProbe(Probe):
    """Wall 1 Core #587 probe verifying Bezout Farey lock, ballot log-concavity, and vertex-loud supermartingale."""

    name = "farey_lifting_log_concavity_and_vertex_loud"

    def run(self, config: object = None) -> ProbeResult:
        cfg = config if isinstance(config, FareyVertexLoudConfig) else FareyVertexLoudConfig()
        bk_h_list = tuple(item for item in ((36, 6, 4), (48, 7, 4)) if item[0] <= cfg.max_bits)
        if not bk_h_list:
            bk_h_list = ((36, 6, 4),)
        b_list = tuple(b for b in (40, 80, 120, 200) if b <= max(80, 2 * cfg.max_bits))
        bk_wrap = tuple(item for item in ((48, 6, 2), (60, 6, 2)) if item[0] <= cfg.max_bits)
        if not bk_wrap:
            bk_wrap = ((48, 6, 2),)
        bk_lin = tuple(item for item in ((36, 6), (48, 8), (60, 10), (72, 12)) if item[0] <= max(60, cfg.max_bits))

        bez_res = bezout_farey_subset_audit()
        lock_res = universal_farey_quiet_slab_audit(bk_h_list=bk_h_list, c_thresh=cfg.c_thresh)
        lc_res = ballot_log_concavity_and_corridor_audit(b_list=b_list)
        vl_res = vertex_loud_supermartingale_and_linear_k_probe(bk_wrap=bk_wrap, bk_lin=bk_lin)

        zero_viols = (
            int(bez_res["subsets_checked"]) == 255
            and int(bez_res["worst_prod"]) == 40
            and int(bez_res["c_universal"]) == 1067
            and int(lock_res["fact_viols"]) == 0
            and int(lock_res["step_viols"]) == 0
            and int(lock_res["u_bound_viols"]) == 0
            and int(lock_res["u_bound_tight_viols"]) == 0
            and int(lock_res["div_viols"]) == 0
            and int(lock_res["nonzero_viols"]) == 0
            and int(lock_res["uf_viols"]) == 0
            and int(lc_res["lc_viols"]) == 0
            and int(lc_res["support_viols"]) == 0
            and int(lc_res["mode_p1_viols"]) == 0
            and float(lc_res["min_p1_G_global"]) >= 0.35
            and int(vl_res["supermart_viols"]) == 0
            and int(vl_res["uncond_viols"]) == 0
            and bool(vl_res["foil2_separated"])
        )
        barrier_hit = bool(vl_res["linear_k_single_slab_barrier_hit"])
        verdict = Verdict.PASSED if zero_viols else Verdict.KILLED
        mode = (
            "farey_vertex_loud_cleared_linear_k_single_slab_barrier"
            if (zero_viols and barrier_hit)
            else ("farey_vertex_loud_verified" if zero_viols else "farey_vertex_loud_violation")
        )
        metrics = {
            "worst_prod": bez_res["worst_prod"],
            "c_universal": bez_res["c_universal"],
            "fact_viols": lock_res["fact_viols"],
            "step_viols": lock_res["step_viols"],
            "u_bound_viols": lock_res["u_bound_viols"],
            "u_bound_tight_viols": lock_res["u_bound_tight_viols"],
            "div_viols": lock_res["div_viols"],
            "nonzero_viols": lock_res["nonzero_viols"],
            "uf_viols": lock_res["uf_viols"],
            "lc_viols": lc_res["lc_viols"],
            "support_viols": lc_res["support_viols"],
            "mode_p1_viols": lc_res["mode_p1_viols"],
            "min_p1_G_global": lc_res["min_p1_G_global"],
            "supermart_viols": vl_res["supermart_viols"],
            "uncond_viols": vl_res["uncond_viols"],
            "foil2_separated": vl_res["foil2_separated"],
            "linear_k_single_slab_barrier_hit": barrier_hit,
            "bezout": bez_res,
            "farey_lock": lock_res,
            "log_concavity": lc_res,
            "vertex_loud": vl_res,
        }
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=mode,
            seed=cfg.seed,
            metrics=metrics,
        )


# APAF Bioinformatics | farey_vertex_loud.py | Approved | 2026-12-18
