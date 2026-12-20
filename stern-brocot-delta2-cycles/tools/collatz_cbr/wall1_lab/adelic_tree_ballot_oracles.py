"""Pure functional ballot-tree oracle helpers for Lean `#603` and `#604`.

Extracted from `adelic_tree_cross_projections.py` to keep every `wall1_lab/` module well
below the 1,000-line ceiling while preserving strict AST zero-loop, Python `3.9.6` compliance.
"""

from __future__ import annotations

from functools import reduce
from itertools import product
import math
import random
from typing import Callable, Dict, List, Tuple

from .adelic_tree_oracle_base import AdelicTreeOracle, OracleVerificationReport
from .adelic_tree_representations import (
    SymbolicBallotCompletionDAG,
    forced_ones_step,
    inv_a_pows,
)
from .grid2d import signed_mod
from .models import ShortcutMap
from .post598_algebra_primitives import RunPairChainExtractor


def ballot_completion_table(horizon_l: int) -> Tuple[Dict[int, int], ...]:
    """Compute exact strict-ballot completion counts `D_L(t, m)` via `SymbolicBallotCompletionDAG`."""
    return SymbolicBallotCompletionDAG.build(horizon_l).completion_table()


def eval_u2_stop(h_len: int, l_eff: int, t_stop: int, r_odd: int) -> float:
    """Evaluate `#603`/`#604` truncated adaptive supermartingale via `SymbolicBallotCompletionDAG`."""
    return SymbolicBallotCompletionDAG.build(h_len).eval_adaptive_u2(r_odd, l_eff=l_eff, t_stop=t_stop)


def run_truncated_adapt_u2_stop_and_variable_r_oracle(
    nu_abs_fn: Callable[[int, int], float],
    u2_horizons: Tuple[int, ...] = (40, 60, 80, 100),
    band_horizons: Tuple[int, ...] = (60, 100, 140),
    delta: float = 0.06,
) -> Dict[str, object]:
    """Verify `#603` truncated `ballotAdaptU2Stop` & `N = 2` variable-`r` band exclusions."""
    log2_3 = math.log2(3.0)

    def _v2_odd(n_val: int) -> Tuple[int, int]:
        def _step(st: Tuple[int, int], _i: int) -> Tuple[int, int]:
            v_c, x_c = st
            return (v_c + 1, x_c >> 1) if (x_c & 1) == 0 else st

        return reduce(_step, range(n_val.bit_length()), (0, n_val))

    def _audit_u2_l(h_len: int) -> Dict[str, object]:
        k_sqrt = int(math.floor(math.sqrt(float(h_len))))
        r_hi = min(1 << k_sqrt, 64)

        def _one_r(r_v: int) -> Tuple[float, float, int]:
            v_exp, r_odd = _v2_odd(r_v)
            l_eff = h_len - v_exp
            t_stop = l_eff - k_sqrt
            nu_abs = float(nu_abs_fn(h_len, r_v))
            u_stop = eval_u2_stop(h_len, l_eff, t_stop, r_odd)
            return (nu_abs, u_stop, 0 if (nu_abs <= u_stop + 1e-12) else 1)

        rows = tuple(map(_one_r, range(1, r_hi)))
        return {
            "L": int(h_len),
            "k_sqrt": int(k_sqrt),
            "n_r": len(rows),
            "max_nu": max(map(lambda x: x[0], rows)) if rows else 0.0,
            "max_u2_stop": max(map(lambda x: x[1], rows)) if rows else 0.0,
            "viols": sum(map(lambda x: x[2], rows)),
        }

    def _audit_band_l(h_len: int) -> Dict[str, object]:
        k_lin = max(2, int(math.floor(float(delta) * float(h_len))))
        t_lo = 2 * k_lin + 2
        t_hi = h_len - k_lin - 18
        pow3 = tuple(map(lambda k_v: 3 ** k_v, range(h_len + 5)))
        m_min = (0,) + tuple(
            map(lambda t_v: int(math.floor(float(t_v) / log2_3)) + 1, range(1, h_len + 5))
        )
        odd_rs = tuple(range(1, min(1 << k_lin, 128), 2))

        def _one_r(r_v: int) -> Tuple[float, int, int]:
            def _step_dp(
                acc: Tuple[Dict[Tuple[int, int], Tuple[int, int, int, int]], float, int, int],
                t_v: int,
            ) -> Tuple[Dict[Tuple[int, int], Tuple[int, int, int, int]], float, int, int]:
                dp_map, min_pi, checked, viols = acc

                def _node(
                    st: Tuple[Dict[Tuple[int, int], Tuple[int, int, int, int]], float, int, int],
                    m_v: int,
                ) -> Tuple[Dict[Tuple[int, int], Tuple[int, int, int, int]], float, int, int]:
                    d_cur, mpi, chk, v_cnt = st
                    b_val = forced_ones_step(t_v, m_v, pow3)
                    t1, m1 = t_v + b_val, m_v + b_val
                    t2 = t1 + 2
                    n_eff = h_len - t1
                    mod_eff = 1 << n_eff
                    u_v = (r_v * pow(3, -(m1 + 1), mod_eff)) % mod_eff
                    s_v = signed_mod(u_v, mod_eff)
                    nxt_d = dict(d_cur)
                    if abs(s_v) < (1 << max(0, n_eff - 7)):
                        c0 = (
                            d_cur.get((t2, m1), (0, n_eff, m1, s_v))
                            if pow3[m1] > (1 << t2)
                            else (0, n_eff, m1, s_v)
                        )
                        c1 = d_cur.get((t2, m1 + 1), (0, n_eff, m1, s_v))
                        c2 = d_cur.get((t2, m1 + 2), (0, n_eff, m1, s_v))
                        best = max((c0, c1, c2), key=lambda x: x[0])
                        entry = (1, n_eff, m1, s_v) if best[0] == 0 else (1 + best[0], best[1], best[2], best[3])
                        nxt_d[(t_v, m_v)] = entry
                        d_len, _nb, jb, sb = entry
                        if d_len >= 2:
                            x0 = (pow3[1 + jb]) * sb
                            div_ok = ((x0 - r_v) % mod_eff) == 0
                            ne_ok = x0 != r_v
                            ratio = (
                                math.log2(float(max(1, abs(sb))))
                                + math.log2(float(r_v))
                                - float(n_eff)
                            ) / float(h_len)
                            return (
                                nxt_d,
                                min(mpi, ratio),
                                chk + 1,
                                v_cnt + (0 if (div_ok and ne_ok) else 1),
                            )
                        return (nxt_d, mpi, chk, v_cnt)
                    nxt_d[(t_v, m_v)] = (0, n_eff, m1, s_v)
                    return (nxt_d, mpi, chk, v_cnt)

                return reduce(_node, range(m_min[t_v], t_v + 1), (dp_map, min_pi, checked, viols))

            _final_dp, min_pi, chk, v_cnt = reduce(
                _step_dp,
                range(t_hi, t_lo - 1, -1),
                ({}, 999.0, 0, 0),
            )
            return (min_pi, chk, v_cnt)

        rows = tuple(map(_one_r, odd_rs))
        return {
            "L": int(h_len),
            "k_lin": int(k_lin),
            "checked_chains": sum(map(lambda x: x[1], rows)),
            "min_log2_pi_over_L": min(map(lambda x: x[0], rows)) if rows else 999.0,
            "viols": sum(map(lambda x: x[2], rows)),
        }

    u2_rows = tuple(map(_audit_u2_l, u2_horizons))
    band_rows = tuple(map(_audit_band_l, band_horizons))
    tot_viols = sum(map(lambda r: int(r["viols"]), u2_rows)) + sum(map(lambda r: int(r["viols"]), band_rows))
    return {
        "u2_rows": u2_rows,
        "band_rows": band_rows,
        "u2_viols": sum(map(lambda r: int(r["viols"]), u2_rows)),
        "band_viols": sum(map(lambda r: int(r["viols"]), band_rows)),
        "exact_viols": int(tot_viols),
    }


def run_min_loud_path_decomp_and_interval_peeling_oracle(
    horizons: Tuple[int, ...] = (60, 100, 140),
    deltas: Tuple[float, ...] = (0.06, 0.25, 0.45),
    peel_trials: int = 200,
    seed: int = 42,
) -> Dict[str, object]:
    """Verify `#604` `minLoud` supermartingale, quiet-streak decomp, & interval peeling."""
    log2_3 = math.log2(3.0)
    lam_bal = 1.0 - (2.0 / 11.0) * (1.0 - math.cos(math.pi / 128.0))

    def _min_loud_root(h_len: int, l_eff: int, t_lo: int, t_stop: int, r_odd: int) -> Tuple[int, int, int, int]:
        pow3 = tuple(map(lambda k_v: 3 ** k_v, range(h_len + 5)))
        m_min = (0,) + tuple(
            map(lambda t_v: int(math.floor(float(t_v) / log2_3)) + 1, range(1, h_len + 5))
        )

        def _dp_step(
            acc: Tuple[
                Dict[Tuple[int, int], int],
                Dict[Tuple[int, int], Tuple[bool, Tuple[int, int], int, int, int]],
            ],
            t_v: int,
        ) -> Tuple[
            Dict[Tuple[int, int], int],
            Dict[Tuple[int, int], Tuple[bool, Tuple[int, int], int, int, int]],
        ]:
            dp_cur, ch_cur = acc

            def _node(
                st: Tuple[
                    Dict[Tuple[int, int], int],
                    Dict[Tuple[int, int], Tuple[bool, Tuple[int, int], int, int, int]],
                ],
                m_v: int,
            ) -> Tuple[
                Dict[Tuple[int, int], int],
                Dict[Tuple[int, int], Tuple[bool, Tuple[int, int], int, int, int]],
            ]:
                d_m, c_m = st
                nxt_d = dict(d_m)
                nxt_c = dict(c_m)
                if (t_v + 16 > t_stop) or (t_stop > l_eff) or (l_eff > h_len):
                    nxt_d[(t_v, m_v)] = 0
                    return (nxt_d, nxt_c)
                b_val = forced_ones_step(t_v, m_v, pow3)
                t1, m1 = t_v + b_val, m_v + b_val
                t2 = t1 + 2
                n_eff = l_eff - t1
                mod_eff = 1 << n_eff
                u_v = (r_odd * pow(3, -(m1 + 1), mod_eff)) % mod_eff
                s_v = signed_mod(u_v, mod_eff)
                is_q = abs(s_v) < (1 << max(0, n_eff - 7))
                c0 = ((d_m[(t2, m1)], (t2, m1)),) if pow3[m1] > (1 << t2) else ()
                cands = c0 + ((d_m[(t2, m1 + 1)], (t2, m1 + 1)), (d_m[(t2, m1 + 2)], (t2, m1 + 2)))
                best_v, best_ch = min(cands, key=lambda x: x[0])
                nxt_d[(t_v, m_v)] = (0 if is_q else 1) + best_v
                nxt_c[(t_v, m_v)] = (is_q, best_ch, n_eff, m1, s_v)
                return (nxt_d, nxt_c)

            return reduce(_node, range(m_min[t_v], t_v + 1), (dp_cur, ch_cur))

        dp_all, ch_all = reduce(_dp_step, range(h_len, -1, -1), ({}, {}))
        roots = tuple(
            map(
                lambda t_v: tuple(map(lambda m_v: (dp_all[(t_v, m_v)], (t_v, m_v)), range(m_min[t_v], t_v + 1))),
                range(t_lo, min(t_lo + 5, h_len + 1)),
            )
        )
        flat_roots = reduce(lambda a, b: a + b, roots, ())
        best_ml, best_node = min(flat_roots, key=lambda x: x[0])

        def _trace(
            st: Tuple[
                Tuple[int, int],
                Tuple[Tuple[Tuple[int, int, int], ...], ...],
                Tuple[Tuple[int, int, int], ...],
                int,
            ],
            _step_idx: int,
        ) -> Tuple[
            Tuple[int, int],
            Tuple[Tuple[Tuple[int, int, int], ...], ...],
            Tuple[Tuple[int, int, int], ...],
            int,
        ]:
            cur, done_runs, active_run, n_loud = st
            if cur not in ch_all:
                return st
            is_q, nxt_cur, n_eff, m1, s_v = ch_all[cur]
            if is_q:
                return (nxt_cur, done_runs, active_run + ((n_eff, m1, s_v),), n_loud)
            new_done = (done_runs + (active_run,)) if active_run else done_runs
            return (nxt_cur, new_done, (), n_loud + 1)

        _end, done_r, last_r, n_loud = reduce(_trace, range(h_len + 2), (best_node, (), (), 0))
        streaks = (done_r + (last_r,)) if last_r else done_r
        span_sum = sum(map(lambda st: st[0][0] - st[-1][0], streaks))
        cov_ok = (t_stop - best_node[0]) <= (8 * n_loud + 23 + span_sum)
        len_ok = len(streaks) <= (n_loud + 1)
        disj_ok = all(
            map(lambda idx: streaks[idx][-1][0] >= streaks[idx + 1][0][0], range(max(0, len(streaks) - 1)))
        )
        tele_ok = all(
            map(
                lambda st: (st[0][2] == (3 ** (st[-1][1] - st[0][1])) * st[-1][2])
                and (((3 ** (1 + st[-1][1])) * st[-1][2] - r_odd) % (1 << st[0][0]) == 0)
                and ((1 << t_lo) < (3 ** (1 + st[-1][1]))),
                streaks,
            )
        )
        viol = 0 if (cov_ok and len_ok and disj_ok and tele_ok) else 1
        return (int(best_ml), len(streaks), int(span_sum), viol)

    def _check_u2_pair(lr: Tuple[int, int]) -> int:
        h_len, r_v = lr
        u_val = eval_u2_stop(h_len, h_len, h_len - 16, r_v)
        ml_val, _ns, _sp, v_path = _min_loud_root(h_len, h_len, 0, h_len - 16, r_v)
        return v_path + (0 if (u_val <= (lam_bal ** ml_val) + 1e-12) else 1)

    u2_ml_viols = sum(map(_check_u2_pair, ((40, 1), (40, 3), (40, 5), (60, 1), (60, 3))))

    def _check_band_case(dh: Tuple[float, int]) -> Dict[str, object]:
        d_val, h_len = dh
        k_lin = max(2, int(math.floor(float(d_val) * float(h_len))))
        t_stop = h_len - 16
        base_rs = tuple(range(1, min(1 << k_lin, 16), 2))
        adv_rs = tuple(
            filter(
                lambda rv: (1 <= rv < (1 << k_lin)) and ((rv & 1) == 1),
                (((1 << k_lin) - 1, (1 << k_lin) - 3) if (1 << k_lin) > 16 else ()),
            )
        )
        rs = tuple(sorted(set(base_rs + adv_rs)))
        res = tuple(map(lambda rv: _min_loud_root(h_len, h_len, k_lin, t_stop, rv), rs))
        return {
            "delta": float(d_val),
            "L": int(h_len),
            "k_lin": int(k_lin),
            "min_loud": min(map(lambda x: x[0], res)) if res else 0,
            "max_span": max(map(lambda x: x[2], res)) if res else 0,
            "viols": sum(map(lambda x: x[3], res)),
        }

    band_rows = tuple(map(_check_band_case, tuple(product(deltas, horizons))))
    rng = random.Random(seed)

    def _one_peel(_idx: int) -> int:
        m_len = rng.randint(2, 8)
        pts = sorted(rng.sample(range(50, 500), 2 * m_len), reverse=True)
        ivals = tuple(map(lambda i: (pts[2 * i + 1], pts[2 * i]), range(m_len)))
        old_tot = sum(map(lambda ab: ab[1] - ab[0], ivals))
        s_act = sorted(rng.sample(range(m_len), rng.randint(2, m_len)))
        k_i, i0 = s_act[-1], s_act[-2]
        c_line = rng.randint(0, 20)
        new_b = max(ivals[k_i][1], ivals[i0][1] - c_line)
        new_ivals = ivals[:i0] + ((ivals[k_i][0], new_b),) + ivals[k_i + 1 :]
        new_tot = sum(map(lambda ab: ab[1] - ab[0], new_ivals))
        ok = (
            (len(new_ivals) < len(ivals))
            and (ivals[k_i][0] <= new_b)
            and (new_b >= ivals[k_i][1])
            and all(
                map(
                    lambda j: new_ivals[j][0] >= new_ivals[j + 1][1],
                    range(max(0, len(new_ivals) - 1)),
                )
            )
            and (old_tot <= new_tot + c_line)
        )
        return 0 if ok else 1

    peel_viols = sum(map(_one_peel, range(int(peel_trials))))
    band_viols = sum(map(lambda r: int(r["viols"]), band_rows))
    return {
        "u2_ml_viols": int(u2_ml_viols),
        "band_viols": int(band_viols),
        "peel_trials": int(peel_trials),
        "peel_viols": int(peel_viols),
        "band_rows": band_rows,
        "exact_viols": int(u2_ml_viols + band_viols + peel_viols),
    }


def _v2_nat(n_val: int) -> int:
    """Return `v_2(|n_val|)` (`0` for `n_val == 0`) without imperative loops."""
    av = abs(int(n_val))
    return 0 if av == 0 else (av & -av).bit_length() - 1


def _bareiss_det_int(mat: Tuple[Tuple[int, ...], ...]) -> int:
    """Exact fraction-free integer determinant via loop-free Bareiss elimination."""
    n = len(mat)
    if n == 0:
        return 1
    if n == 1:
        return int(mat[0][0])

    def _elim(
        state: Tuple[Tuple[Tuple[int, ...], ...], int, int],
        k: int,
    ) -> Tuple[Tuple[Tuple[int, ...], ...], int, int]:
        cur, prev_piv, sign = state
        if prev_piv == 0:
            return state
        piv_candidates = tuple(filter(lambda r: cur[r][k] != 0, range(k, n)))
        if not piv_candidates:
            return (cur, 0, sign)
        p_idx = piv_candidates[0]
        swapped = cur if p_idx == k else (cur[:k] + (cur[p_idx],) + cur[k + 1 : p_idx] + (cur[k],) + cur[p_idx + 1 :])
        new_sign = sign if p_idx == k else -sign
        piv = swapped[k][k]
        nxt_rows = swapped[: k + 1] + tuple(
            map(
                lambda r: tuple(
                    map(
                        lambda c: 0 if c <= k else (piv * swapped[r][c] - swapped[r][k] * swapped[k][c]) // prev_piv,
                        range(n),
                    )
                ),
                range(k + 1, n),
            )
        )
        return (nxt_rows, piv, new_sign)

    final_mat, _piv, sign = reduce(_elim, range(n - 1), (mat, 1, 1))
    return 0 if _piv == 0 else sign * final_mat[n - 1][n - 1]


def _two_adic_laurent_matrix(
    e_val: int,
    b_val: int,
    r_val: int,
    k_dim: int,
    r_dim: int,
    rows: Tuple[Tuple[int, int], ...],
) -> Tuple[Tuple[int, ...], ...]:
    """Build exact integer `twoAdicLaurentMatrix e b r K R rows` matching Lean `#605`."""
    cols = k_dim * r_dim
    return tuple(
        map(
            lambda ij: tuple(
                map(
                    lambda col: math.comb(ij[0] + ij[1] * e_val, col // r_dim)
                    * (9 ** (ij[0] * (col % r_dim)))
                    * ((r_val * r_val) ** (ij[1] * (col % r_dim)))
                    * ((b_val * b_val) ** (ij[1] * (r_dim - 1 - (col % r_dim)))),
                    range(cols),
                )
            ),
            rows,
        )
    )


def _strict_ballot_z_preimages(horizon_l: int) -> Tuple[int, ...]:
    """Enumerate `zPreimage L w mod 2^L` for all `w in C_L` loop-free via `reduce`."""
    mod2 = 1 << horizon_l
    inv3 = pow(3, -1, mod2)

    def _step(
        states: Tuple[Tuple[int, int, int, int], ...],
        step_idx: int,
    ) -> Tuple[Tuple[int, int, int, int], ...]:
        t_next = step_idx + 1

        def _expand(st: Tuple[int, int, int, int]) -> Tuple[Tuple[int, int, int, int], ...]:
            m_cur, c_cur, p2, p3 = st
            nxt_p2 = p2 << 1
            b0 = ((m_cur, c_cur, nxt_p2, p3),) if nxt_p2 < p3 else ()
            b1 = ((m_cur + 1, 3 * c_cur + p2, nxt_p2, p3 * 3),)
            return b0 + b1

        return reduce(lambda a, b: a + b, map(_expand, states), ())

    leaves = reduce(_step, range(horizon_l), ((0, 0, 1, 1),))
    return tuple(map(lambda st: (-st[1] * pow(inv3, st[0], mod2)) % mod2, leaves))


def run_two_adic_laurent_and_unconditional_min_loud_oracle(
    horizons_min_loud: Tuple[int, ...] = (60, 100, 140),
    param_hs: Tuple[int, ...] = (1, 10, 100),
    param_es: Tuple[int, ...] = (10**8, 10**15),
    disc_horizons: Tuple[int, ...] = (8, 10, 12),
) -> Dict[str, object]:
    """Verify Lean `#605` unconditional `2`-adic two-log, `minLoud`, & trapezoid discrepancy oracles."""
    c_2log = 94080000
    lam_bal = 1.0 - (2.0 / 11.0) * (1.0 - math.cos(math.pi / 128.0))

    # (a) Chu-Vandermonde integer identity
    cv_triples = tuple(product(range(8), range(5), range(5)))
    cv_viols = sum(
        map(
            lambda xkm: 0
            if math.comb(xkm[0] + xkm[2], xkm[1])
            == sum(map(lambda j: math.comb(xkm[2], j) * math.comb(xkm[0], xkm[1] - j), range(min(xkm[1], xkm[2]) + 1)))
            else 1,
            cv_triples,
        )
    )

    # (b) Pure-integer Bareiss v_2(det M) >= 3 * M * (M + 1) // 2
    rows_2x3 = ((0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (2, 1))
    det_specs = (
        (10, 1, (3**10) % (1 << 12), 2, 3, rows_2x3),
        (11, 1, (3**11) % (1 << 12), 2, 3, rows_2x3),
        (12, 3, (3**12 * 3) % (1 << 12), 2, 3, rows_2x3),
    )

    def _check_det(spec: Tuple[int, int, int, int, int, Tuple[Tuple[int, int], ...]]) -> Tuple[int, int, int]:
        e_v, b_v, r_v, k_d, r_d, rw = spec
        m_cnt = k_d * (r_d - 1)
        req_v2 = (3 * m_cnt * (m_cnt + 1)) // 2
        det_v = _bareiss_det_int(_two_adic_laurent_matrix(e_v, b_v, r_v, k_d, r_d, rw))
        v2_d = _v2_nat(det_v)
        cong_ok = ((3**e_v) * b_v - r_v) % (1 << (3 * m_cnt)) == 0
        ok = cong_ok and (det_v != 0) and (v2_d >= req_v2)
        return (v2_d, req_v2, 0 if ok else 1)

    det_rows = tuple(map(_check_det, det_specs))
    det_viols = sum(map(lambda r: r[2], det_rows))

    # (c) Rectangular parameter closure for H in (1, 10, 100), e in (10^8, 10^15)
    def _check_param(he: Tuple[int, int]) -> int:
        h_v, e_v = he
        log_e = math.log(float(max(e_v, 4)))
        r_p = max(64, int(math.ceil(16.0 * log_e / math.log(2.0))))
        l2 = 320 * r_p
        l1 = h_v * l2
        k_p = 20 * h_v * l2
        mg = (l1 + 1) * (l2 + 1)
        rzb = (k_p - 1) + 2 * (r_p - 1) + math.isqrt(8 * mg * (k_p - 1) * (r_p - 1))
        s_scale = float(h_v * l2 * (r_p - 1)) * math.log(2.0)
        kr = float(k_p * r_p)
        rhs_norm = (
            math.log(kr)
            + float(k_p) * math.log(float(l1 + l2 * e_v))
            + float(l1 * (r_p - 1)) * math.log(9.0)
            + 2.0 * s_scale
        )
        ok = (
            (rzb < mg)
            and (float(r_p) <= 70.0 * log_e)
            and (float(3 * k_p * r_p) <= float(c_2log * h_v) * (log_e**2))
            and (rhs_norm < 29.0 * s_scale)
        )
        return 0 if ok else 1

    param_viols = sum(map(_check_param, tuple(product(param_hs, param_es))))

    # (d) Bottom-to-top streak telescoping bound on actual C_L
    def _check_ml_log(lr: Tuple[int, int]) -> int:
        h_len, r_odd = lr
        k_eff = max(1, int(math.floor(math.sqrt(float(h_len)))))
        t_stop = h_len - 14
        ml_res = run_min_loud_path_decomp_and_interval_peeling_oracle(
            horizons=(h_len,), deltas=(float(k_eff) / float(h_len),), peel_trials=1
        )
        log2_3 = math.log2(3.0)
        pow3 = tuple(map(lambda k: 3**k, range(h_len + 5)))
        m_min = (0,) + tuple(map(lambda t_v: int(math.floor(float(t_v) / log2_3)) + 1, range(1, h_len + 1)))

        def _dp_step(dp_cur: Dict[Tuple[int, int], int], t_v: int) -> Dict[Tuple[int, int], int]:
            def _node(nxt_d: Dict[Tuple[int, int], int], m_v: int) -> Dict[Tuple[int, int], int]:
                if t_v + 16 > t_stop:
                    nxt_d[(t_v, m_v)] = 0
                    return nxt_d
                b_v = forced_ones_step(t_v, m_v, pow3)
                t1, m1, t2 = t_v + b_v, m_v + b_v, t_v + b_v + 2
                n_eff = h_len - t1
                s_v = signed_mod(r_odd * pow(3, -m1, 1 << n_eff), 1 << n_eff) if n_eff > 0 else 0
                is_q = (n_eff >= 10) and (abs(s_v) < (1 << (n_eff - 7)))
                m_cands = ((m1,) if (1 << t2) < (3**m1) else ()) + (m1 + 1, m1 + 2)
                nxt_d[(t_v, m_v)] = (0 if is_q else 1) + min(map(lambda mc: nxt_d[(t2, mc)], m_cands))
                return nxt_d

            return reduce(_node, range(m_min[t_v], t_v + 1), dp_cur)

        dp_all = reduce(_dp_step, range(h_len, -1, -1), {})
        rhs_factor = math.log(6.0 * float(c_2log)) + 2.0 * math.log(math.log(float(h_len)))
        ok_all = all(
            map(
                lambda m_v: math.log(float(h_len - k_eff) / float(k_eff + 37))
                <= float(dp_all[(k_eff, m_v)] + 2) * rhs_factor,
                range(m_min[k_eff], k_eff + 1),
            )
        )
        return (0 if ok_all else 1) + (0 if int(ml_res["exact_viols"]) == 0 else 1)

    ml_log_viols = sum(map(_check_ml_log, tuple(product(horizons_min_loud, (1, 3, 5)))))

    # (e) Two-window trapezoid discrepancy sandwich on actual C_L
    def _trap_val(l_len: int, delta: int, m_win: int, a_off: int, x_v: int) -> float:
        mod2 = 1 << l_len
        return sum(map(lambda y: 1.0 if ((x_v + y - a_off) % mod2) < m_win else 0.0, range(delta))) / float(delta)

    def _check_disc(l_len: int) -> int:
        mod2 = 1 << l_len
        zs = _strict_ballot_z_preimages(l_len)
        cnt = float(len(zs))
        delta = max(1, 1 << (l_len - 4))
        r_cut = max(2, 1 << (l_len - 3))
        specs = ((1, 0, 1 << (l_len - 2)), (3, 5 % mod2, 1 << (l_len - 1)))

        def _one_spec(sp: Tuple[int, int, int]) -> int:
            c_v, a_v, w_v = sp
            xs = tuple(map(lambda z: (c_v * z) % mod2, zs))
            sw_ok = all(
                map(
                    lambda x: _trap_val(l_len, delta, w_v - delta, (a_v + delta) % mod2, x) - 1e-12
                    <= (1.0 if ((x - a_v) % mod2) < w_v else 0.0)
                    <= _trap_val(l_len, delta, w_v + delta, a_v, x) + 1e-12,
                    xs,
                )
            )
            freq = sum(map(lambda x: 1.0 if ((x - a_v) % mod2) < w_v else 0.0, xs)) / cnt
            sup_nu = max(
                map(
                    lambda rv: abs(
                        sum(
                            map(
                                lambda x: complex(
                                    math.cos(2.0 * math.pi * ((rv * x) % mod2) / float(mod2)),
                                    math.sin(2.0 * math.pi * ((rv * x) % mod2) / float(mod2)),
                                ),
                                xs,
                            )
                        )
                    )
                    / cnt,
                    range(1, r_cut + 1),
                )
            )
            bd = 2.0 * float(delta) / float(mod2) + float(mod2) / float(delta * r_cut) + 2.0 * (1.0 + math.log(float(r_cut))) * sup_nu
            return 0 if (sw_ok and abs(freq - float(w_v) / float(mod2)) <= bd + 1e-12) else 1

        return sum(map(_one_spec, specs))

    disc_viols = sum(map(_check_disc, disc_horizons))
    return {
        "c_2log": c_2log,
        "lam_bal": lam_bal,
        "cv_checks": len(cv_triples),
        "cv_viols": int(cv_viols),
        "det_rows": det_rows,
        "det_viols": int(det_viols),
        "param_viols": int(param_viols),
        "ml_log_viols": int(ml_log_viols),
        "disc_viols": int(disc_viols),
        "exact_viols": int(cv_viols + det_viols + param_viols + ml_log_viols + disc_viols),
    }


def run_bugeaud_laurent_ratio_and_run_pair_oracle(
    horizons_min_loud: Tuple[int, ...] = (60, 100, 140),
    param_hs: Tuple[int, ...] = (1, 10, 100),
    param_es: Tuple[int, ...] = (10**4, 10**8, 10**15),
    champions: Tuple[int, ...] = (27, 703, 10087, 35655, 270271),
    orbit_horizon: int = 80,
) -> Dict[str, object]:
    """Verify Lean `#606` Bugeaud-Laurent `C_BL = 345,600`, `minLoud` ratio, & run-pair contraction."""
    c_bl = 345600
    alpha_bl = 100
    gamma_bl = 8
    r_min_bl = 16
    eps_run_bl = 3.0 / 2_000_000_000.0
    log2_3 = math.log2(3.0)
    gamma_run_bl = log2_3 - eps_run_bl

    # (a) Exact integer binomial ceiling comb(N, K) <= (3 * max(N / K, 1)) ^ K and constant check
    nk_pairs = tuple(
        filter(
            lambda nk: 1 <= nk[1] <= nk[0],
            product(range(1, 29), range(1, 29)),
        )
    )
    binom_viols = sum(
        map(
            lambda nk: 0
            if float(math.comb(nk[0], nk[1])) <= (3.0 * max(float(nk[0]) / float(nk[1]), 1.0)) ** nk[1] + 1e-9
            else 1,
            nk_pairs,
        )
    )
    const_ok = (c_bl == 3 * alpha_bl * gamma_bl * 144) and (9**5 <= 2**r_min_bl)
    const_viols = 0 if const_ok else 1

    # (b) Theorem 1 height-ratio bound v_2(|3^e * b - r|) <= C_BL * H * (log max(e/H, 4))^2
    def _check_t1_param(he: Tuple[int, int]) -> int:
        h_v, e_v = he
        ratio = max(float(e_v) / float(h_v), 4.0)
        log_r = math.log(ratio)
        r_p = max(r_min_bl, int(math.ceil(float(gamma_bl) * log_r)))
        l2 = alpha_bl * r_p
        k_p = gamma_bl * h_v * l2
        lhs = float(3 * k_p * r_p)
        rhs = float(c_bl * h_v) * (log_r**2)
        return 0 if (float(r_p) <= 12.0 * log_r) and (lhs <= rhs) else 1

    param_viols = sum(map(_check_t1_param, tuple(product(param_hs, param_es))))

    th1_samples = (
        (1, 1, 1, 1),
        (4, 3, 1, 1),
        (10, 4, 3, (3**10 * 3) % 16),
        (16, 6, 5, (3**16 * 5) % 64),
        (20, 8, 7, (3**20 * 7) % 256),
    )

    def _check_th1(ebr: Tuple[int, int, int, int]) -> int:
        e_v, h_v, b_v, r_v = ebr
        diff = abs((3**e_v) * b_v - r_v)
        if diff == 0 or (b_v & 1) == 0 or (r_v & 1) == 0:
            return 0
        bd = float(c_bl * h_v) * (math.log(max(float(e_v) / float(h_v), 4.0)) ** 2)
        return 0 if float(_v2_nat(diff)) <= bd else 1

    th1_viols = sum(map(_check_th1, th1_samples))

    # (c) Theorem 2 ratio-dependent minLoud monotonicity & bound on actual C_L
    def _ratio_fn(x_val: float) -> float:
        return math.log(x_val) / (math.log(6.0 * float(c_bl)) + 2.0 * math.log(math.log(max(16.0 * x_val, 4.0))))

    mono_pts = (4.0, 8.0, 16.0, 64.0, 1024.0, 1e8)
    mono_viols = sum(
        map(
            lambda idx: 0 if _ratio_fn(mono_pts[idx]) <= _ratio_fn(mono_pts[idx + 1]) + 1e-12 else 1,
            range(len(mono_pts) - 1),
        )
    )

    def _check_ml_ratio(lr: Tuple[int, int]) -> int:
        h_len, r_odd = lr
        k_eff = max(1, int(math.floor(math.sqrt(float(h_len)))))
        t_stop = h_len - 14
        pow3 = tuple(map(lambda k: 3**k, range(h_len + 5)))
        m_min = (0,) + tuple(map(lambda t_v: int(math.floor(float(t_v) / log2_3)) + 1, range(1, h_len + 1)))

        def _dp_step(dp_cur: Dict[Tuple[int, int], int], t_v: int) -> Dict[Tuple[int, int], int]:
            def _node(nxt_d: Dict[Tuple[int, int], int], m_v: int) -> Dict[Tuple[int, int], int]:
                if t_v + 16 > t_stop:
                    nxt_d[(t_v, m_v)] = 0
                    return nxt_d
                b_v = forced_ones_step(t_v, m_v, pow3)
                t1, m1, t2 = t_v + b_v, m_v + b_v, t_v + b_v + 2
                n_eff = h_len - t1
                s_v = signed_mod(r_odd * pow(3, -m1, 1 << n_eff), 1 << n_eff) if n_eff > 0 else 0
                is_q = (n_eff >= 10) and (abs(s_v) < (1 << (n_eff - 7)))
                m_cands = ((m1,) if (1 << t2) < (3**m1) else ()) + (m1 + 1, m1 + 2)
                nxt_d[(t_v, m_v)] = (0 if is_q else 1) + min(map(lambda mc: nxt_d[(t2, mc)], m_cands))
                return nxt_d

            return reduce(_node, range(m_min[t_v], t_v + 1), dp_cur)

        dp_all = reduce(_dp_step, range(h_len, -1, -1), {})
        q_val = float(h_len - k_eff) / float(k_eff + 37)
        rhs_factor = math.log(6.0 * float(c_bl)) + 2.0 * math.log(math.log(max(16.0 * q_val, 4.0)))
        ok_all = all(
            map(
                lambda m_v: math.log(q_val) <= float(dp_all[(k_eff, m_v)] + 2) * rhs_factor + 1e-12,
                range(m_min[k_eff], k_eff + 1),
            )
        )
        return 0 if ok_all else 1

    ml_ratio_viols = sum(map(_check_ml_ratio, tuple(product(horizons_min_loud, (1, 3, 5)))))

    # (d) Corollary 1B & Theorem 4A on actual 3x + 1 champions via RunPairChainExtractor
    sm = ShortcutMap(3, 1)

    def _audit_champion(x0: int) -> Tuple[int, int, int]:
        chain = RunPairChainExtractor.extract(sm.orbit(x0, orbit_horizon))
        if chain.num_pairs < 2:
            return (0, 0, 0)

        def _check_cor1b(j_idx: int) -> int:
            u_j = chain.u_vals[j_idx]
            r_j = chain.r_vals[j_idx]
            q_j = chain.q_vals[j_idx]
            h_j = max(1, r_j, q_j.bit_length())
            lhs = _v2_nat((3**u_j) * q_j + ((1 << r_j) - 1))
            rhs = float(c_bl * h_j) * (math.log(max(float(u_j) / float(h_j), 4.0)) ** 2)
            return 0 if float(lhs) <= rhs else 1

        def _check_t4a(j_idx: int) -> int:
            a0 = math.log2(float((1 << chain.u_vals[j_idx]) * chain.q_vals[j_idx]))
            a2 = math.log2(float((1 << chain.u_vals[j_idx + 2]) * chain.q_vals[j_idx + 2]))
            return 0 if a2 <= (gamma_run_bl**2) * a0 + 6.0 + 1e-12 else 1

        c1b_v = sum(map(_check_cor1b, range(chain.num_pairs)))
        t4a_v = sum(map(_check_t4a, range(chain.num_pairs - 1)))
        return (chain.num_pairs, c1b_v, t4a_v)

    champ_rows = tuple(map(_audit_champion, champions))
    run_pairs_checked = sum(map(lambda r: r[0], champ_rows))
    cor1b_viols = sum(map(lambda r: r[1], champ_rows))
    t4a_viols = sum(map(lambda r: r[2], champ_rows))

    return {
        "c_bl": c_bl,
        "alpha_bl": alpha_bl,
        "gamma_bl": gamma_bl,
        "r_min_bl": r_min_bl,
        "gamma_run_bl": gamma_run_bl,
        "binom_checks": len(nk_pairs),
        "binom_viols": int(binom_viols),
        "const_viols": int(const_viols),
        "param_viols": int(param_viols),
        "th1_viols": int(th1_viols),
        "mono_viols": int(mono_viols),
        "ml_ratio_viols": int(ml_ratio_viols),
        "run_pairs_checked": int(run_pairs_checked),
        "cor1b_viols": int(cor1b_viols),
        "t4a_viols": int(t4a_viols),
        "exact_viols": int(
            binom_viols
            + const_viols
            + param_viols
            + th1_viols
            + mono_viols
            + ml_ratio_viols
            + cor1b_viols
            + t4a_viols
        ),
    }


class TruncatedAdaptU2Oracle(AdelicTreeOracle):
    """OOP oracle wrapper for Lean `#603` truncated `ballotAdaptU2Stop` & variable-`r` bands."""

    @property
    def declaration_id(self) -> str:
        return "#603"

    @property
    def oracle_name(self) -> str:
        return "truncated_adapt_u2_stop_and_variable_r"

    def verify(self) -> OracleVerificationReport:
        def _nu_abs(h_len: int, r_v: int) -> float:
            return abs(SymbolicBallotCompletionDAG.build(h_len).exact_ballot_fourier(r_v))

        payload = run_truncated_adapt_u2_stop_and_variable_r_oracle(nu_abs_fn=_nu_abs)
        return OracleVerificationReport(
            declaration_id=self.declaration_id,
            oracle_name=self.oracle_name,
            exact_viols=int(payload["exact_viols"]),
            payload=payload,
        )


class HalfBandwidthMinLoudOracle(AdelicTreeOracle):
    """OOP oracle wrapper for Lean `#604` `minLoud` path decomposition & interval peeling."""

    @property
    def declaration_id(self) -> str:
        return "#604"

    @property
    def oracle_name(self) -> str:
        return "half_bandwidth_min_loud_and_interval_peeling"

    def verify(self) -> OracleVerificationReport:
        payload = run_min_loud_path_decomp_and_interval_peeling_oracle()
        return OracleVerificationReport(
            declaration_id=self.declaration_id,
            oracle_name=self.oracle_name,
            exact_viols=int(payload["exact_viols"]),
            payload=payload,
        )


class TwoAdicLaurentEquidistOracle(AdelicTreeOracle):
    """OOP oracle wrapper for Lean `#605` unconditional `2`-adic two-log & trapezoid discrepancy."""

    @property
    def declaration_id(self) -> str:
        return "#605"

    @property
    def oracle_name(self) -> str:
        return "two_adic_laurent_and_unconditional_min_loud"

    def verify(self) -> OracleVerificationReport:
        payload = run_two_adic_laurent_and_unconditional_min_loud_oracle()
        return OracleVerificationReport(
            declaration_id=self.declaration_id,
            oracle_name=self.oracle_name,
            exact_viols=int(payload["exact_viols"]),
            payload=payload,
        )


class BugeaudLaurentRunPairOracle(AdelicTreeOracle):
    """OOP oracle wrapper for Lean `#606` Bugeaud-Laurent height-ratio & run-pair contraction."""

    @property
    def declaration_id(self) -> str:
        return "#606"

    @property
    def oracle_name(self) -> str:
        return "bugeaud_laurent_ratio_and_run_pair"

    def verify(self) -> OracleVerificationReport:
        payload = run_bugeaud_laurent_ratio_and_run_pair_oracle()
        return OracleVerificationReport(
            declaration_id=self.declaration_id,
            oracle_name=self.oracle_name,
            exact_viols=int(payload["exact_viols"]),
            payload=payload,
        )


__all__ = [
    "BugeaudLaurentRunPairOracle",
    "HalfBandwidthMinLoudOracle",
    "TruncatedAdaptU2Oracle",
    "TwoAdicLaurentEquidistOracle",
    "ballot_completion_table",
    "eval_u2_stop",
    "forced_ones_step",
    "inv_a_pows",
    "run_bugeaud_laurent_ratio_and_run_pair_oracle",
    "run_min_loud_path_decomp_and_interval_peeling_oracle",
    "run_truncated_adapt_u2_stop_and_variable_r_oracle",
    "run_two_adic_laurent_and_unconditional_min_loud_oracle",
]

# APAF Bioinformatics | adelic_tree_ballot_oracles.py | Approved | 2026-12-20
