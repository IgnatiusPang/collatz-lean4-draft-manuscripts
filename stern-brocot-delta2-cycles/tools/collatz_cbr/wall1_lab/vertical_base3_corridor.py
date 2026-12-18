"""Wall 1 Core (#588): 2D vertical recurrence, base-3 zero-block expansion, & log-concave corridor closure."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
import math
from typing import Dict, Sequence, Tuple

from .grid2d import (
    BallotSkeleton,
    CRAMER_TILT,
    LOG2_DIV_LOG3,
    base3_digits,
    foil2_continuation_separation,
)
from .models import Verdict
from .probes import Probe, ProbeResult


def vertical_recurrence_and_two_adic_window_audit(
    b_list: Sequence[int] = (24, 36, 48, 60),
) -> Dict[str, object]:
    """Verify 3*alpha(s, j+1) - alpha(s, j) = t_V * 3^M and exact 2-adic window identity mod 2^k."""
    def _eval_b(b_len: int) -> Dict[str, object]:
        p_pairs = b_len // 2
        m_ones = int(b_len * LOG2_DIV_LOG3) + 1
        p3_m = 3 ** m_ones
        k_win = max(4, b_len // 4)
        mod_2k = 1 << k_win

        def _eval_s(acc: Tuple[int, int, int, int, int], s_idx: int) -> Tuple[int, int, int, int, int]:
            v_viols, win_viols, zv_cnt, tot_v, checked = acc
            u_exp = 2 * (p_pairs - s_idx)
            mod_uk = 1 << (u_exp + k_win)
            inv_2u = pow(1 << u_exp, -1, p3_m)
            digs = base3_digits(inv_2u, m_ones + 1)

            def _eval_j(
                j_acc: Tuple[int, int, int, int, int, Tuple[int, ...]],
                j_val: int,
            ) -> Tuple[int, int, int, int, int, Tuple[int, ...]]:
                vv, wv, zc, tv, chk, row = j_acc
                p3_j1 = 3 ** (j_val + 1)
                a0 = inv_2u % p3_j1
                al0 = (3 ** (m_ones - 1 - j_val)) * a0
                neg_inv3m = (-pow(p3_j1, -1, mod_uk)) % mod_uk
                win = neg_inv3m >> u_exp
                rhs_win = (-p3_m * win) % mod_2k
                if (al0 % mod_2k) != rhs_win:
                    wv += 1
                chk += 1
                if j_val + 1 < m_ones:
                    a1 = inv_2u % (3 * p3_j1)
                    al1 = (3 ** (m_ones - 2 - j_val)) * a1
                    diff = 3 * al1 - al0
                    if diff % p3_m != 0:
                        vv += 1
                        tv_digit = -1
                    else:
                        tv_digit = diff // p3_m
                        if tv_digit != digs[j_val + 1] or not (0 <= tv_digit <= 2):
                            vv += 1
                    next_row = row + (tv_digit,)
                    return (vv, wv, zc, tv, chk, next_row)
                return (vv, wv, zc, tv, chk, row)

            vv2, wv2, zc2, tv2, chk2, t_row = reduce(
                _eval_j,
                range(min(m_ones, 2 * s_idx + 1)),
                (v_viols, win_viols, zv_cnt, tot_v, checked, ()),
            )

            def _count_zv(pair_acc: Tuple[int, int], idx: int) -> Tuple[int, int]:
                z_acc, t_acc = pair_acc
                is_zero2 = 1 if (t_row[idx] == 0 and t_row[idx + 1] == 0) else 0
                return (z_acc + is_zero2, t_acc + 1)

            zc3, tv3 = reduce(_count_zv, range(max(0, len(t_row) - 1)), (zc2, tv2))
            return (vv2, wv2, zc3, tv3, chk2)

        v_viols, win_viols, zv_cnt, tot_v, checked = reduce(_eval_s, range(p_pairs), (0, 0, 0, 0, 0))
        zv_frac = float(zv_cnt) / float(tot_v) if tot_v > 0 else 0.0
        return {
            "B": b_len,
            "k_win": k_win,
            "checked": checked,
            "v_viols": v_viols,
            "win_viols": win_viols,
            "zv_frac": round(zv_frac, 4),
        }

    rows = tuple(map(_eval_b, b_list))
    return {
        "v_viols": sum(int(r["v_viols"]) for r in rows),
        "win_viols": sum(int(r["win_viols"]) for r in rows),
        "total_checked": sum(int(r["checked"]) for r in rows),
        "rows": list(rows),
    }


def base3_zero_block_expansion_audit(
    b_list: Sequence[int] = (40, 80, 120, 200),
    w_max: int = 12,
) -> Dict[str, object]:
    """Verify modular base-3 no-00 exclusion, Z_V zero-block steps, and k-independent congruence."""
    def _eval_w(w_val: int) -> int:
        mod3 = 3 ** w_val
        inv4 = pow(4, -1, mod3)

        def _check_c(bad: int, c_val: int) -> int:
            x_hi = (-c_val * inv4) % mod3
            digs = base3_digits(x_hi, w_val)
            has_00 = any(digs[i] == 0 and digs[i + 1] == 0 for i in range(w_val - 1))
            bad_c1 = (c_val == 1) and (digs[0] == 0)
            return bad + (1 if (has_00 or bad_c1) else 0)

        return reduce(_check_c, (1, 2, 3), 0)

    mod_viols = sum(int(_eval_w(w_val)) for w_val in range(2, w_max + 1))

    def _eval_b(b_len: int) -> Dict[str, object]:
        p_pairs = b_len // 2
        m_ones = int(b_len * LOG2_DIV_LOG3) + 1
        p3_m = 3 ** m_ones
        # digs_next[s] = base-3 digits of y_s = 2^{-2(P - s - 1)} mod 3^M for s = 0..P-2
        y_vals = tuple(pow(1 << (2 * (p_pairs - s - 1)), -1, p3_m) for s in range(p_pairs - 1))
        digs_next = tuple(base3_digits(y_val, m_ones + 2) for y_val in y_vals)

        def _step_dp(
            acc: Tuple[int, int, int, int, Dict[int, Tuple[int, Tuple[Tuple[int, int], ...]]], list],
            s_idx: int,
        ) -> Tuple[int, int, int, int, Dict[int, Tuple[int, Tuple[Tuple[int, int], ...]]], list]:
            sv, cv, max_l, max_zr, nxt_map, dp_list = acc
            cur_zr = 0

            def _scan_zr(zr_acc: Tuple[int, int], d_idx: int) -> Tuple[int, int]:
                cur_run, best_run = zr_acc
                if digs_next[s_idx][d_idx] == 0:
                    nr = cur_run + 1
                    return (nr, max(best_run, nr))
                return (0, best_run)

            _, row_zr = reduce(_scan_zr, range(m_ones), (0, cur_zr))
            best_zr = max(max_zr, row_zr)

            def _eval_j(
                j_acc: Tuple[int, Dict[int, Tuple[int, Tuple[Tuple[int, int], ...]]], int],
                j_val: int,
            ) -> Tuple[int, Dict[int, Tuple[int, Tuple[Tuple[int, int], ...]]], int]:
                s_viols, cur_map, loc_max = j_acc
                if s_idx > 0 and not ((3 ** j_val) > (4 ** s_idx)):
                    return j_acc
                if not (digs_next[s_idx][j_val + 1] == 0 and digs_next[s_idx][j_val + 2] == 0):
                    return j_acc

                def _check_d(
                    d_acc: Tuple[int, int, Tuple[Tuple[int, int], ...]],
                    d_val: int,
                ) -> Tuple[int, int, Tuple[Tuple[int, int], ...]]:
                    dv, blen, bpath = d_acc
                    j_n = j_val + d_val
                    if j_n not in nxt_map:
                        return d_acc
                    # Zero-block transition assertion in digs_next[s_idx]
                    d_s = digs_next[s_idx]
                    ok_z = (
                        (d_s[j_val] == 0)
                        if d_val == 0
                        else ((d_s[j_val + 3] == 0) if d_val == 1 else (d_s[j_val + 3] == 0 and d_s[j_val + 4] == 0))
                    )
                    if not ok_z:
                        dv += 1
                    cand_len, cand_path = nxt_map[j_n]
                    if 1 + cand_len > blen:
                        return (dv, 1 + cand_len, ((s_idx, j_val),) + cand_path)
                    return (dv, blen, bpath)

                s_viols2, best_l, best_path = reduce(_check_d, (0, 1, 2), (s_viols, 1, ((s_idx, j_val),)))
                cur_map[j_val] = (best_l, best_path)
                return (s_viols2, cur_map, max(loc_max, best_l))

            sv2, cur_map, max_l2 = reduce(_eval_j, range(max(0, m_ones - 4)), (sv, {}, max_l))
            dp_list[s_idx] = cur_map
            return (sv2, cv, max_l2, best_zr, cur_map, dp_list)

        init_dp = [dict() for _ in range(p_pairs)]
        step_viols, _, max_zv_path_len, max_base3_zrun, _, dp_list = reduce(
            _step_dp,
            range(p_pairs - 2, -1, -1),
            (0, 0, 0, 0, {}, init_dp),
        )

        # Verify the k-independent 3-adic congruence along EVERY Z_V path of length >= 2 (and the longest path)
        def _collect_paths(acc: list, s_idx: int) -> list:
            def _push_j(lst: list, item: Tuple[int, Tuple[int, Tuple[Tuple[int, int], ...]]]) -> list:
                _, val = item
                if val[0] >= 2:
                    lst.append(val[1])
                return lst

            return reduce(_push_j, dp_list[s_idx].items(), acc)

        paths = reduce(_collect_paths, range(p_pairs - 1), [])

        def _verify_path(bad_c: int, path: Tuple[Tuple[int, int], ...]) -> int:
            a_idx, j_a = path[0]
            b_idx, j_b = path[-1]
            mod_target = 3 ** (j_b + 3)

            def _back_step(l_cur: int, idx: int) -> int:
                s_c, j_c = path[idx]
                _, j_n = path[idx + 1]
                d_step = j_n - j_c
                y_c = y_vals[s_c] % mod_target
                if y_c >= (3 ** (j_c + 1)):
                    return -1
                if d_step == 0:
                    return l_cur - 1
                if d_step == 1:
                    return min(l_cur - 1, j_c + 1)
                return min(l_cur - 1, j_c + 1)

            # Exact backward bound starting from L_b = j_b + 1
            l_a = min(j_a + 1, j_b + 1 - (b_idx - a_idx))
            l_a = max(1, l_a)
            y_a = y_vals[a_idx] % mod_target
            if y_a >= (3 ** l_a):
                return bad_c + 1
            u_a = 2 * (p_pairs - a_idx - 1)
            a_inv = pow(1 << u_a, -1, 3 ** l_a)
            if ((1 << u_a) * a_inv) % mod_target != 1:
                return bad_c + 1
            return bad_c

        cong_viols = reduce(_verify_path, paths, 0)
        return {
            "B": b_len,
            "P": p_pairs,
            "M": m_ones,
            "max_zv_path_len": max_zv_path_len,
            "max_base3_zrun": max_base3_zrun,
            "paths_checked": len(paths),
            "step_viols": step_viols,
            "cong_viols": cong_viols,
        }

    rows = tuple(map(_eval_b, b_list))
    return {
        "mod_viols": mod_viols,
        "step_viols": sum(int(r["step_viols"]) for r in rows),
        "cong_viols": sum(int(r["cong_viols"]) for r in rows),
        "stewart_linear_zv_barrier_hit": all(int(r["max_zv_path_len"]) <= 6 for r in rows),
        "rows": list(rows),
    }


def two_step_vertical_supermartingale_audit(
    bk_list: Sequence[Tuple[int, int]] = ((36, 6), (48, 8), (60, 10)),
    c_thresh: int = 16,
    xi_small: Sequence[int] = (1, 3, 5, 9),
    k_sep: Sequence[int] = (6, 8),
) -> Dict[str, object]:
    """Verify 2-step vertical loud-child dichotomy, 2-step supermartingale, and small-gamma shell."""
    eta_c = math.sin(math.pi / float(c_thresh)) ** 2
    gamma2 = 1.0 - CRAMER_TILT.q_min * CRAMER_TILT.q1 * eta_c

    def _eval_bk(pair: Tuple[int, int]) -> Dict[str, object]:
        b_len, k_ext = pair
        p_pairs = b_len // 2
        m_ones = int(b_len * LOG2_DIV_LOG3) + 1
        p3_m = 3 ** m_ones
        mod_2k = 1 << k_ext

        # Build alpha_mod[(s, j)] and t_v[(s, j)]
        def _build_s(acc: Tuple[Dict[Tuple[int, int], int], Dict[Tuple[int, int], int]], s_idx: int) -> Tuple[Dict[Tuple[int, int], int], Dict[Tuple[int, int], int]]:
            al_map, tv_map = acc
            u_exp = 2 * (p_pairs - s_idx)
            inv_u = pow(1 << u_exp, -1, p3_m)
            digs = base3_digits(inv_u, m_ones + 1)

            def _put_j(j_acc: Tuple[int, int], j_val: int) -> Tuple[int, int]:
                cur_a, pow3 = j_acc
                cur_a = cur_a + digs[j_val] * pow3
                al_map[(s_idx, j_val)] = ((3 ** (m_ones - 1 - j_val)) * cur_a) % mod_2k
                tv_map[(s_idx, j_val)] = digs[j_val + 1] if (j_val + 1) < m_ones else 0
                return (cur_a, pow3 * 3)

            reduce(_put_j, range(m_ones), (0, 1))
            return (al_map, tv_map)

        alpha_mod, t_v = reduce(_build_s, range(p_pairs), ({}, {}))

        # Generic frequency test across r in [1, 2^k)
        def _eval_r(acc: Tuple[int, int, int, int], r_val: int) -> Tuple[int, int, int, int]:
            g_cnt, d_viols, s_viols, min_r2 = acc
            g_r = float((-r_val * p3_m) % mod_2k) / float(mod_2k)
            g_r = g_r - round(g_r)
            g2_r = float((2 * ((-r_val * p3_m) % mod_2k)) % mod_2k) / float(mod_2k)
            g2_r = g2_r - round(g2_r)
            if abs(g_r) * float(c_thresh) < 4.0 or abs(g2_r) * float(c_thresh) < 4.0:
                return acc

            # Check dichotomy on every non-Z_V (s, j) with s <= P - 2, j <= M - 3
            def _check_dich_s(dv: int, s_idx: int) -> int:
                def _check_dich_j(djv: int, j_val: int) -> int:
                    if t_v[(s_idx + 1, j_val)] == 0 and t_v[(s_idx + 1, j_val + 1)] == 0:
                        return djv
                    max_th = max(
                        abs(
                            (float((r_val * alpha_mod[(s_idx + 1, j_val + d_val)]) % mod_2k) / float(mod_2k))
                            - round(float((r_val * alpha_mod[(s_idx + 1, j_val + d_val)]) % mod_2k) / float(mod_2k))
                        )
                        for d_val in (0, 1, 2)
                    )
                    return djv + (1 if (max_th + 1e-12) * float(c_thresh) < 1.0 else 0)

                return reduce(_check_dich_j, range(max(0, m_ones - 2)), dv)

            dv_r = reduce(_check_dich_s, range(max(0, p_pairs - 1)), 0)

            # 2-step unconditioned tilted DP
            init_g = [dict() for _ in range(p_pairs + 1)]
            init_r2 = [dict() for _ in range(p_pairs + 1)]

            def _init_p(st: Tuple[list, list], j_val: int) -> Tuple[list, list]:
                st[0][p_pairs][j_val] = 1.0
                st[1][p_pairs][j_val] = 0
                return st

            init_g, init_r2 = reduce(_init_p, range(2 * p_pairs + 1), (init_g, init_r2))

            def _dp_s(st: Tuple[list, list], s_idx: int) -> Tuple[list, list]:
                dp_g, dp_r2 = st

                def _dp_j(maps: Tuple[Dict[int, float], Dict[int, int]], j_val: int) -> Tuple[Dict[int, float], Dict[int, int]]:
                    g_row, r2_row = maps
                    c_sj = 1.0
                    if j_val < m_ones:
                        th = float((r_val * alpha_mod[(s_idx, j_val)]) % mod_2k) / float(mod_2k)
                        th = th - round(th)
                        c_sj = math.cos(math.pi * th) ** 2
                    g_row[j_val] = (
                        CRAMER_TILT.q0 * dp_g[s_idx + 1][j_val]
                        + CRAMER_TILT.q1 * c_sj * dp_g[s_idx + 1][j_val + 1]
                        + CRAMER_TILT.q2 * dp_g[s_idx + 1][j_val + 2]
                    )
                    if s_idx % 2 == 0 and s_idx + 2 <= p_pairs:
                        good2 = (j_val + 2 < m_ones) and (
                            t_v[(s_idx + 1, j_val)] != 0 or t_v[(s_idx + 1, j_val + 1)] != 0
                        )
                        r2_row[j_val] = min(dp_r2[s_idx + 2][j_val + d2] for d2 in range(5)) + (1 if good2 else 0)
                    else:
                        r2_row[j_val] = 0
                    return (g_row, r2_row)

                gr, rr = reduce(_dp_j, range(2 * s_idx + 1), ({}, {}))
                dp_g[s_idx] = gr
                dp_r2[s_idx] = rr
                return (dp_g, dp_r2)

            dp_g, dp_r2 = reduce(_dp_s, range(p_pairs - 1, -1, -1), (init_g, init_r2))
            r2_0 = dp_r2[0][0]
            sup_bad = 1 if dp_g[0][0] > (gamma2 ** r2_0) + 1e-12 else 0
            return (g_cnt + 1, d_viols + dv_r, s_viols + sup_bad, min(min_r2, r2_0))

        generic_cnt, dich_viols, sup2_viols, min_r2 = reduce(_eval_r, range(1, mod_2k), (0, 0, 0, 10 ** 9))
        generic_frac = float(generic_cnt) / float(max(1, mod_2k - 1))

        # Small-xi_r weight-M tilted diagnostic (DE-0213)
        inv3m = pow(p3_m, -1, mod_2k)
        dp_m = BallotSkeleton.build(p_pairs, m_ones, ballot_constrained=False).counts
        z_m = dp_m[0][0]

        def _eval_xi(out: list, xi_val: int) -> list:
            if xi_val >= mod_2k // 2:
                return out
            r_val = (-xi_val * inv3m) % mod_2k
            init_em = [dict() for _ in range(p_pairs + 1)]
            init_em[p_pairs][m_ones] = 1.0

            def _step_em(dp_em: list, s_idx: int) -> list:
                def _cell(row: Dict[int, float], j_val: int) -> Dict[int, float]:
                    val = dp_em[s_idx + 1].get(j_val, 0.0) + dp_em[s_idx + 1].get(j_val + 2, 0.0)
                    if (j_val + 1) in dp_em[s_idx + 1]:
                        th = float((r_val * alpha_mod[(s_idx, j_val)]) % mod_2k) / float(mod_2k)
                        th = th - round(th)
                        val += 2.0 * (math.cos(math.pi * th) ** 2) * dp_em[s_idx + 1][j_val + 1]
                    row[j_val] = val
                    return row

                dp_em[s_idx] = reduce(_cell, dp_m[s_idx].keys(), {})
                return dp_em

            dp_em = reduce(_step_em, range(p_pairs - 1, -1, -1), init_em)
            gm = dp_em[0][0] / float(z_m)
            eff_exp = -math.log2(gm) / float(b_len) if gm > 0.0 else 99.0
            out.append({"xi": xi_val, "g_M": float(f"{gm:.4e}"), "eff_exp": round(eff_exp, 4)})
            return out

        small_xi_rows = reduce(_eval_xi, xi_small, [])
        return {
            "B": b_len,
            "k": k_ext,
            "generic_r": generic_cnt,
            "total_nonzero_r": mod_2k - 1,
            "generic_frac": round(generic_frac, 4),
            "dich_viols": dich_viols,
            "sup2_viols": sup2_viols,
            "min_R2_uncond": min_r2,
            "small_xi_rows": small_xi_rows,
        }

    rows = tuple(map(_eval_bk, bk_list))
    sep_rows, foil2_ok = foil2_continuation_separation(k_sep)
    return {
        "c_thresh": c_thresh,
        "gamma2": round(gamma2, 6),
        "dich_viols": sum(int(r["dich_viols"]) for r in rows),
        "sup2_viols": sum(int(r["sup2_viols"]) for r in rows),
        "min_R2_global": min(int(r["min_R2_uncond"]) for r in rows),
        "small_gamma_shell_barrier_hit": all(float(r["generic_frac"]) < 0.8 for r in rows),
        "foil2_separated": foil2_ok,
        "rows": list(rows),
        "sep_rows": list(sep_rows),
    }


def log_concave_left_mode_and_corridor_escape_audit(
    b_list: Sequence[int] = (40, 80, 120, 200),
) -> Dict[str, object]:
    """Verify log-concavity k-th root left-of-mode p1 floor, Cycle Lemma Z_m/Z_b < P, and pEsc scaling."""
    def _eval_b(b_len: int) -> Dict[str, object]:
        p_pairs = b_len // 2
        m_ones = int(b_len * LOG2_DIV_LOG3) + 1
        dp_cnt = BallotSkeleton.build(p_pairs, m_ones).counts
        z_b = dp_cnt[0][0]
        z_m = math.comb(b_len, m_ones)
        cycle_bad = 0 if (z_m < p_pairs * z_b) else 1

        # Verify (a_{k+1} / a_k)^k <= a_k / a_0 i.e. a_{k+1}^k * a_0 <= a_k^(k+1) on every row
        def _check_kroot_s(kv: int, s_idx: int) -> int:
            row = dp_cnt[s_idx]
            js = sorted(row.keys())
            if len(js) < 3:
                return kv
            j0 = js[0]

            def _check_k(acc_k: int, idx: int) -> int:
                k_step = js[idx] - j0
                if k_step < 1 or (js[idx] + 1) not in row:
                    return acc_k
                a0 = row[j0]
                ak = row[js[idx]]
                ak1 = row[js[idx] + 1]
                if (ak1 ** k_step) * a0 > (ak ** (k_step + 1)):
                    return acc_k + 1
                return acc_k

            return reduce(_check_k, range(1, len(js) - 1), kv)

        kroot_viols = reduce(_check_kroot_s, range(1, p_pairs), 0)

        s_lo = max(2, p_pairs // 6)
        s_hi = min(p_pairs - 3, (5 * p_pairs) // 6)
        k_buf = math.ceil(math.log2(b_len))

        # Verify G_log left-of-mode bounds and concrete pEsc (h_buf = 1) superharmonic DP
        def _scan_glog(acc: Tuple[float, float], s_idx: int) -> Tuple[float, float]:
            min_p1, max_d2_d1 = acc
            j_min = int((2 * s_idx) * LOG2_DIV_LOG3) + 1
            nxt = dp_cnt[s_idx + 1]

            def _scan_j(sub: Tuple[float, float], j_val: int) -> Tuple[float, float]:
                mp1, mrat = sub
                if j_val < j_min + k_buf:
                    return sub
                slope = float(m_ones - j_val) / float(2 * (p_pairs - s_idx))
                if not (0.25 <= slope <= 0.85):
                    return sub
                d0 = nxt.get(j_val, 0)
                d1 = nxt.get(j_val + 1, 0)
                d2 = nxt.get(j_val + 2, 0)
                if d1 == 0:
                    return sub
                p1 = float(2 * d1) / float(d0 + 2 * d1 + d2)
                rat = float(d2) / float(d1)
                return (min(mp1, p1), max(mrat, rat))

            return reduce(_scan_j, dp_cnt[s_idx].keys(), (min_p1, max_d2_d1))

        min_p1_glog, max_d2_d1 = reduce(_scan_glog, range(s_lo, s_hi + 1), (1.0, 0.0))

        # Exact concrete pEsc DP (h_buf = 1, slope in [0.25, 0.85])
        init_esc = [dict() for _ in range(p_pairs + 1)]
        init_esc[p_pairs][m_ones] = 0.0

        def _fill_esc(esc_dp: list, s_idx: int) -> list:
            j_min = int((2 * s_idx) * LOG2_DIV_LOG3) + 1
            nxt_e = esc_dp[s_idx + 1]
            nxt_c = dp_cnt[s_idx + 1]

            def _eval_j_esc(row: Dict[int, float], j_val: int) -> Dict[int, float]:
                in_g = True
                if s_lo <= s_idx <= s_hi:
                    slope = float(m_ones - j_val) / float(2 * (p_pairs - s_idx))
                    if j_val < j_min + 1 or not (0.25 <= slope <= 0.85):
                        in_g = False
                if not in_g:
                    row[j_val] = 1.0
                    return row
                d0 = nxt_c.get(j_val, 0)
                d1 = nxt_c.get(j_val + 1, 0)
                d2 = nxt_c.get(j_val + 2, 0)
                den = float(d0 + 2 * d1 + d2)
                num = (
                    float(d0) * nxt_e.get(j_val, 0.0)
                    + float(2 * d1) * nxt_e.get(j_val + 1, 0.0)
                    + float(d2) * nxt_e.get(j_val + 2, 0.0)
                )
                row[j_val] = num / den
                return row

            esc_dp[s_idx] = reduce(_eval_j_esc, dp_cnt[s_idx].keys(), {})
            return esc_dp

        esc_dp = reduce(_fill_esc, range(p_pairs - 1, -1, -1), init_esc)
        p_esc_h1 = float(esc_dp[0][0])
        return {
            "B": b_len,
            "P": p_pairs,
            "k_buf": k_buf,
            "Zm_div_Zb": round(float(z_m) / float(z_b), 2),
            "cycle_bad": cycle_bad,
            "kroot_viols": kroot_viols,
            "min_p1_G_log": round(min_p1_glog, 4),
            "max_d2_d1_G_log": round(max_d2_d1, 4),
            "pEsc_h1": round(p_esc_h1, 4),
            "pEsc_h1_sqrtP": round(p_esc_h1 * math.sqrt(float(p_pairs)), 3),
        }

    rows = tuple(map(_eval_b, b_list))
    return {
        "kroot_viols": sum(int(r["kroot_viols"]) for r in rows),
        "cycle_viols": sum(int(r["cycle_bad"]) for r in rows),
        "min_p1_G_log_global": min(float(r["min_p1_G_log"]) for r in rows),
        "max_d2_d1_G_log_global": max(float(r["max_d2_d1_G_log"]) for r in rows),
        "max_pEsc_h1_sqrtP": max(float(r["pEsc_h1_sqrtP"]) for r in rows),
        "rows": list(rows),
    }


@dataclass(frozen=True)
class VerticalBase3CorridorConfig:
    """Configuration for Wall 1 Core #588 2D vertical, base-3 zero-block, & corridor probe."""

    max_bits: int = 60
    c_thresh: int = 16
    seed: int = 42


class VerticalBase3CorridorProbe(Probe):
    """Wall 1 Core #588 probe verifying 2D vertical recurrence, base-3 zero-block lock, & corridor closure."""

    name = "vertical_recurrence_base3_and_corridor_closure"

    def run(self, config: object = None) -> ProbeResult:
        cfg = config if isinstance(config, VerticalBase3CorridorConfig) else VerticalBase3CorridorConfig()
        b_vert = tuple(b for b in (24, 36, 48, 60) if b <= max(36, cfg.max_bits))
        b_zblk = tuple(b for b in (40, 80, 120, 200) if b <= max(80, 3 * cfg.max_bits))
        bk_2step = tuple(item for item in ((36, 6), (48, 8), (60, 10)) if item[0] <= max(36, cfg.max_bits))
        b_lc = tuple(b for b in (40, 80, 120, 200) if b <= max(80, 3 * cfg.max_bits))

        v_res = vertical_recurrence_and_two_adic_window_audit(b_list=b_vert)
        z_res = base3_zero_block_expansion_audit(b_list=b_zblk)
        t_res = two_step_vertical_supermartingale_audit(bk_list=bk_2step, c_thresh=cfg.c_thresh)
        c_res = log_concave_left_mode_and_corridor_escape_audit(b_list=b_lc)

        zero_viols = (
            int(v_res["v_viols"]) == 0
            and int(v_res["win_viols"]) == 0
            and int(z_res["mod_viols"]) == 0
            and int(z_res["step_viols"]) == 0
            and int(z_res["cong_viols"]) == 0
            and int(t_res["dich_viols"]) == 0
            and int(t_res["sup2_viols"]) == 0
            and int(t_res["min_R2_global"]) >= 5
            and bool(t_res["foil2_separated"])
            and int(c_res["kroot_viols"]) == 0
            and int(c_res["cycle_viols"]) == 0
            and float(c_res["min_p1_G_log_global"]) >= 0.35
            and float(c_res["max_d2_d1_G_log_global"]) <= 2.0
            and float(c_res["max_pEsc_h1_sqrtP"]) <= 5.0
        )
        barriers = bool(z_res["stewart_linear_zv_barrier_hit"]) and bool(t_res["small_gamma_shell_barrier_hit"])
        verdict = Verdict.PASSED if zero_viols else Verdict.KILLED
        mode = (
            "vertical_base3_cleared_stewart_and_small_gamma_barrier"
            if (zero_viols and barriers)
            else ("vertical_base3_verified" if zero_viols else "vertical_base3_violation")
        )
        metrics = {
            "v_viols": v_res["v_viols"],
            "win_viols": v_res["win_viols"],
            "mod_viols": z_res["mod_viols"],
            "step_viols": z_res["step_viols"],
            "cong_viols": z_res["cong_viols"],
            "dich_viols": t_res["dich_viols"],
            "sup2_viols": t_res["sup2_viols"],
            "min_R2_global": t_res["min_R2_global"],
            "kroot_viols": c_res["kroot_viols"],
            "cycle_viols": c_res["cycle_viols"],
            "min_p1_G_log_global": c_res["min_p1_G_log_global"],
            "max_d2_d1_G_log_global": c_res["max_d2_d1_G_log_global"],
            "max_pEsc_h1_sqrtP": c_res["max_pEsc_h1_sqrtP"],
            "foil2_separated": t_res["foil2_separated"],
            "stewart_linear_zv_barrier_hit": z_res["stewart_linear_zv_barrier_hit"],
            "small_gamma_shell_barrier_hit": t_res["small_gamma_shell_barrier_hit"],
            "vertical": v_res,
            "zero_block": z_res,
            "two_step": t_res,
            "corridor": c_res,
        }
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=mode,
            seed=cfg.seed,
            metrics=metrics,
        )


# APAF Bioinformatics | vertical_base3_corridor.py | Approved | 2026-12-18
