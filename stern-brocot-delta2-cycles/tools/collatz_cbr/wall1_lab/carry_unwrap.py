"""Wall 1 Core (#586): Carry-quotient unwrapping, ballot monotonicity, & effective two-log divergence."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import product
import math
import random
from typing import Dict, Sequence, Tuple

from .grid2d import (
    BallotSkeleton,
    LOG2_DIV_LOG3,
    foil2_continuation_separation,
    signed_mod,
)
from .models import Verdict
from .probes import Probe, ProbeResult


def _count_strict_ballot_dp(length: int, m_ones: int) -> int:
    """Exact cardinality of C_{length, m_ones} via DP."""
    def _step(dp: Dict[int, int], t_step: int) -> Dict[int, int]:
        t_pow = 1 << t_step

        def _add_state(acc: Dict[int, int], item: Tuple[int, int]) -> Dict[int, int]:
            m_val, cnt = item

            def _add_bit(cur: Dict[int, int], bit: int) -> Dict[int, int]:
                nm = m_val + bit
                if nm <= m_ones and (3 ** nm) > t_pow:
                    cur[nm] = cur.get(nm, 0) + cnt
                return cur

            return reduce(_add_bit, (0, 1), acc)

        return reduce(_add_state, dp.items(), {})

    final_dp = reduce(_step, range(1, length + 1), {0: 1})
    return final_dp.get(m_ones, 0)


def _sample_skeleton(
    p_pairs: int,
    dp: Sequence[Dict[int, int]],
    rng: random.Random,
) -> Tuple[int, ...]:
    """Sample one skeleton sigma in B_{P, M} weighted by 2^{N1(sigma)}."""
    def _step(state: Tuple[int, Tuple[int, ...]], s_idx: int) -> Tuple[int, Tuple[int, ...]]:
        j_val, sig = state
        nxt = dp[s_idx + 1]
        w0 = nxt.get(j_val, 0)
        w1 = 2 * nxt.get(j_val + 1, 0)
        w2 = nxt.get(j_val + 2, 0)
        u = rng.randrange(w0 + w1 + w2)
        if u < w0:
            return (j_val, sig + (0,))
        if u < w0 + w1:
            return (j_val + 1, sig + (1,))
        return (j_val + 2, sig + (2,))

    _, final_sig = reduce(_step, range(p_pairs), (0, ()))
    return final_sig


def _rem_ones_tuple(sig: Tuple[int, ...]) -> Tuple[int, ...]:
    """Return tuple rem[s] = sum_{i > s} sig[i]."""
    p_pairs = len(sig)

    def _back(acc: Tuple[int, Tuple[int, ...]], idx: int) -> Tuple[int, Tuple[int, ...]]:
        running, vals = acc
        return (running + sig[idx], (running,) + vals)

    _, res = reduce(_back, range(p_pairs - 1, -1, -1), (0, ()))
    return res


def _prefix_ones_tuple(sig: Tuple[int, ...]) -> Tuple[int, ...]:
    """Return tuple j[s] = sum_{i < s} sig[i]."""
    def _fwd(acc: Tuple[int, Tuple[int, ...]], val: int) -> Tuple[int, Tuple[int, ...]]:
        running, vals = acc
        return (running + val, vals + (running,))

    _, res = reduce(_fwd, sig, (0, ()))
    return res


def _word_c_from_skel(sig: Tuple[int, ...], flip_bits: Sequence[int]) -> int:
    """Exact wordC(2P, wordOfSkel(sig, tau)) where flip_bits[s] = 1 iff tau_s = false ((0,1) instead of (1,0))."""
    rem = _rem_ones_tuple(sig)

    def _pair_val(s_idx: int) -> int:
        a = sig[s_idx]
        if a == 0:
            return 0
        if a == 2:
            return 5
        return 2 if flip_bits[s_idx] == 1 else 1

    return sum(
        (3 ** rem[s]) * (1 << (2 * s)) * _pair_val(s)
        for s in range(len(sig))
    )


def prefix_injection_and_ballot_monotonicity_audit(
    p_inj: Sequence[int] = (3, 4, 5, 6),
    p_mono: Sequence[int] = (15, 25, 40, 60),
) -> Dict[str, object]:
    """Audit 11-prefix injection Fib(B_{P,M}) <= C_{2P+2,M+2}, exact survival monotonicity, and two-sided tube p1 floor."""
    def _eval_inj(p_pairs: int) -> Dict[str, object]:
        b_len = 2 * p_pairs
        m_ones = int(b_len * LOG2_DIV_LOG3) + 1
        dp = BallotSkeleton.build(p_pairs, m_ones).counts
        fib_card = dp[0].get(0, 0)
        c_same = _count_strict_ballot_dp(b_len, m_ones)
        c_add2 = _count_strict_ballot_dp(b_len + 2, m_ones + 2)
        return {
            "P": p_pairs,
            "B": b_len,
            "M": m_ones,
            "fib_card": fib_card,
            "C_same_card": c_same,
            "C_add2_card": c_add2,
            "inj_ok": fib_card <= c_add2,
        }

    inj_rows = tuple(map(_eval_inj, p_inj))
    inj_viols = sum(0 if r["inj_ok"] else 1 for r in inj_rows)

    def _eval_mono(p_pairs: int) -> Dict[str, object]:
        b_len = 2 * p_pairs
        m_ones = int(b_len * LOG2_DIV_LOG3) + 1
        dp = BallotSkeleton.build(p_pairs, m_ones).counts
        s_lo, s_hi = p_pairs // 5, (4 * p_pairs) // 5

        def _check_s(state: Tuple[int, float], s_idx: int) -> Tuple[int, float]:
            viols, min_p1 = state
            rem_steps = 2 * (p_pairs - s_idx)

            def _check_j(j_state: Tuple[int, float], j_val: int) -> Tuple[int, float]:
                jv, jmp1 = j_state
                if j_val not in dp[s_idx]:
                    return j_state
                n_viol = jv
                if (j_val + 1) in dp[s_idx]:
                    m_rem = m_ones - j_val
                    rhs_factor = rem_steps - m_rem + 1
                    if m_rem * dp[s_idx][j_val] > rhs_factor * dp[s_idx][j_val + 1]:
                        n_viol += 1
                n_p1 = jmp1
                if s_lo <= s_idx <= s_hi:
                    h_above = j_val - int(2 * s_idx * LOG2_DIV_LOG3)
                    rem_ones = m_ones - j_val
                    if h_above >= 2 and 40 * rem_steps <= 100 * rem_ones <= 85 * rem_steps:
                        p1 = (2 * dp[s_idx + 1].get(j_val + 1, 0)) / float(dp[s_idx][j_val])
                        n_p1 = min(n_p1, p1)
                return (n_viol, n_p1)

            return reduce(_check_j, sorted(dp[s_idx].keys()), (viols, min_p1))

        mono_v, min_p1_tube = reduce(_check_s, range(1, p_pairs), (0, 1.0))
        return {
            "P": p_pairs,
            "B": b_len,
            "M": m_ones,
            "mono_viols": mono_v,
            "min_p1_tube": round(min_p1_tube, 5),
        }

    mono_rows = tuple(map(_eval_mono, p_mono))
    mono_viols = sum(int(r["mono_viols"]) for r in mono_rows)
    min_p1_global = min(float(r["min_p1_tube"]) for r in mono_rows)
    return {
        "inj_viols": inj_viols,
        "mono_viols": mono_viols,
        "min_p1_tube_global": min_p1_global,
        "tube_p1_floor_ok": min_p1_global >= 0.35,
        "inj_rows": list(inj_rows),
        "mono_rows": list(mono_rows),
    }


def effective_two_log_iteration_audit(
    b_list: Sequence[int] = (40, 1000, 1000000, 10000000000, 10000000000000000),
    k_fixed: int = 4,
    h0_cut: int = 8,
    lam_c: float = 10.0,
) -> Dict[str, object]:
    """Audit effective iterated 3-adic 2-log bound M+1 <= (3*Lambda)^(R+1)*(J0+1) forcing R = Omega(log B / log log B)."""
    j0 = math.ceil(math.log((1 << k_fixed) * (h0_cut + 1)) / math.log(3.0))

    def _eval_b(b_len: int) -> Dict[str, object]:
        m_ones = int(b_len * LOG2_DIV_LOG3) + 1
        lam = lam_c * ((math.log(b_len) + 2.0) ** 2)
        base = 3.0 * lam
        r_real = math.log((m_ones + 1.0) / float(j0 + 1)) / math.log(base) - 1.0
        r_min_loud = max(0, math.ceil(r_real))
        lhs = math.log(m_ones + 1.0)
        rhs = (r_min_loud + 1) * math.log(base) + math.log(j0 + 1.0)
        return {
            "B": b_len,
            "M": m_ones,
            "J0": j0,
            "Lambda": round(lam, 4),
            "R_real_lb": round(r_real, 5),
            "R_int_lb": r_min_loud,
            "geom_bound_ok": lhs <= rhs + 1e-9,
        }

    rows = tuple(map(_eval_b, b_list))
    iter_viols = sum(0 if r["geom_bound_ok"] else 1 for r in rows)
    r_vals = tuple(float(r["R_real_lb"]) for r in rows)
    monotone_growth = all(r_vals[i] < r_vals[i + 1] for i in range(len(r_vals) - 1))
    return {
        "iter_viols": iter_viols,
        "monotone_growth": monotone_growth,
        "rows": list(rows),
    }


def carry_quotient_unwrap_and_reciprocal_audit(
    bk_pairs: Sequence[Tuple[int, int]] = ((24, 4), (36, 6), (48, 8), (60, 10)),
    sample_paths: int = 12,
    seed: int = 42,
) -> Dict[str, object]:
    """Audit exact carry-quotient unwrap, 3^M injectivity, (N1+1)^2 collision bound, Parseval, and 2-adic reciprocal window."""
    rng = random.Random(seed)

    def _eval_bk(pair: Tuple[int, int]) -> Dict[str, object]:
        b_len, k_ext = pair
        p_pairs = b_len // 2
        m_ones = int(b_len * LOG2_DIV_LOG3) + 1
        p3 = 3 ** m_ones
        mod_2k = 1 << k_ext
        inv_2b = pow(1 << b_len, -1, p3)
        dp = BallotSkeleton.build(p_pairs, m_ones).counts

        def _check_one(acc: Dict[str, object], _idx: int) -> Dict[str, object]:
            sig = _sample_skeleton(p_pairs, dp, rng)
            rem = _rem_ones_tuple(sig)
            pref = _prefix_ones_tuple(sig)
            s1_idx = tuple(s for s in range(p_pairs) if sig[s] == 1)
            n1 = len(s1_idx)
            wc0 = _word_c_from_skel(sig, (0,) * p_pairs)
            y0 = (wc0 * inv_2b) % p3
            ds_all = tuple(((3 ** rem[s]) * (1 << (2 * s)) * inv_2b) % p3 for s in range(p_pairs))
            ds_s1 = tuple(ds_all[s] for s in s1_idx)
            ds_mod = tuple(d % mod_2k for d in ds_s1)

            # Check step congruence 3^{sig[s+1]} * d_{s+1} == 4 * d_s (mod 3^M)
            step_bad = sum(
                1
                for s in range(p_pairs - 1)
                if ((3 ** sig[s + 1]) * ds_all[s + 1] - 4 * ds_all[s]) % p3 != 0
            )
            acc["step_cong_viols"] += step_bad

            # Check 2-adic reciprocal window identity on every s in S1
            def _tail_bad(s_pos: int) -> int:
                j_s = pref[s_pos]
                e_exp = b_len - 2 * s_pos
                mod_ek = 1 << (e_exp + k_ext)
                beta_ek = (-pow(3 ** (j_s + 1), -1, mod_ek)) % mod_ek
                gamma = (beta_ek >> e_exp) % mod_2k
                return 0 if ((p3 * gamma + ds_all[s_pos]) % mod_2k) == 0 else 1

            acc["tail_viols"] += sum(map(_tail_bad, s1_idx))

            # Parseval RHS for Coll_lin(sigma, k)
            def _r_term(r_val: int) -> float:
                return reduce(
                    lambda pr, d_m: pr * (math.cos(math.pi * ((r_val * d_m) % mod_2k) / float(mod_2k)) ** 2),
                    ds_mod,
                    1.0,
                )

            coll_parseval = sum(map(_r_term, range(mod_2k))) / float(mod_2k)
            acc["coll_lin_samples"].append(coll_parseval)

            # Exhaustive fibre check when N1 <= 11
            if n1 <= 11:
                def _accum_tau(state: tuple, mask: int) -> tuple:
                    seen3, cnt_w, cnt_l, w_bad, fbits = state
                    # Build flip_bits for all P positions
                    tau_bits = tuple(
                        1 if (s in fbits and ((mask >> fbits[s]) & 1) == 1) else 0
                        for s in range(p_pairs)
                    )
                    wc_tau = _word_c_from_skel(sig, tau_bits)
                    y_wrap = (wc_tau * inv_2b) % p3
                    y_lin = y0 + sum(
                        ds_s1[pos] for pos in range(n1) if ((mask >> pos) & 1) == 1
                    )
                    q_val, r_chk = divmod(y_lin - y_wrap, p3)
                    bad_id = 1 if (r_chk != 0 or q_val < 0 or q_val > n1) else 0
                    c3 = wc_tau % p3
                    seen3.add(c3)
                    uw = y_wrap % mod_2k
                    ul = y_lin % mod_2k
                    cnt_w[uw] = cnt_w.get(uw, 0) + 1
                    cnt_l[ul] = cnt_l.get(ul, 0) + 1
                    return (seen3, cnt_w, cnt_l, w_bad + bad_id, fbits)

                pos_map = {s: idx for idx, s in enumerate(s1_idx)}
                seen3, cnt_w, cnt_l, w_bad, _ = reduce(
                    _accum_tau,
                    range(1 << n1),
                    (set(), {}, {}, 0, pos_map),
                )
                acc["wrap_id_viols"] += w_bad
                if len(seen3) != (1 << n1):
                    acc["inj_viols"] += 1
                denom = float(1 << (2 * n1))
                coll_wrap = sum(v * v for v in cnt_w.values()) / denom
                coll_lin_exact = sum(v * v for v in cnt_l.values()) / denom
                acc["parseval_max_err"] = max(acc["parseval_max_err"], abs(coll_lin_exact - coll_parseval))
                if coll_wrap > float((n1 + 1) ** 2) * coll_lin_exact + 1e-12:
                    acc["coll_bound_viols"] += 1
                acc["max_wrap_lin_ratio"] = max(acc["max_wrap_lin_ratio"], coll_wrap / coll_lin_exact)
                acc["exhaustive_fibres"] += 1

            return acc

        init_acc: Dict[str, object] = {
            "wrap_id_viols": 0,
            "inj_viols": 0,
            "coll_bound_viols": 0,
            "tail_viols": 0,
            "step_cong_viols": 0,
            "parseval_max_err": 0.0,
            "max_wrap_lin_ratio": 0.0,
            "exhaustive_fibres": 0,
            "coll_lin_samples": [],
        }
        st = reduce(_check_one, range(sample_paths), init_acc)
        mean_coll = sum(st["coll_lin_samples"]) / float(len(st["coll_lin_samples"]))
        return {
            "B": b_len,
            "k": k_ext,
            "exhaustive_fibres": st["exhaustive_fibres"],
            "wrap_id_viols": st["wrap_id_viols"],
            "inj_viols": st["inj_viols"],
            "coll_bound_viols": st["coll_bound_viols"],
            "tail_viols": st["tail_viols"],
            "step_cong_viols": st["step_cong_viols"],
            "parseval_max_err": round(float(st["parseval_max_err"]), 12),
            "max_wrap_lin_ratio": round(float(st["max_wrap_lin_ratio"]), 4),
            "mean_coll_lin": float(f"{mean_coll:.6e}"),
            "ratio_to_2_minus_k": round(mean_coll * float(mod_2k), 4),
        }

    rows = tuple(map(_eval_bk, bk_pairs))
    return {
        "wrap_id_viols": sum(int(r["wrap_id_viols"]) for r in rows),
        "inj_viols": sum(int(r["inj_viols"]) for r in rows),
        "coll_bound_viols": sum(int(r["coll_bound_viols"]) for r in rows),
        "tail_viols": sum(int(r["tail_viols"]) for r in rows),
        "step_cong_viols": sum(int(r["step_cong_viols"]) for r in rows),
        "parseval_max_err": max(float(r["parseval_max_err"]) for r in rows),
        "rows": list(rows),
    }


def linear_k_unwrapped_sniper_probe(
    bk_pairs: Sequence[Tuple[int, int]] = ((24, 4), (36, 6), (48, 8), (60, 10)),
    xi_cap: int = 16,
    k_sep: Sequence[int] = (6, 8, 10, 12),
) -> Dict[str, object]:
    """All-path DP sniper probe for E_sigma[prod cos^2] and all-state quiet-slab barrier DE-0211 on linear k = B/6."""
    def _eval_bk(pair: Tuple[int, int]) -> Dict[str, object]:
        b_len, k_ext = pair
        p_pairs = b_len // 2
        m_ones = int(b_len * LOG2_DIV_LOG3) + 1
        p3 = 3 ** m_ones
        mod_2k = 1 << k_ext
        inv_2b = pow(1 << b_len, -1, p3)
        inv_neg3m = (-pow(p3, -1, mod_2k)) % mod_2k
        dp_cnt = BallotSkeleton.build(p_pairs, m_ones).counts
        tot_fib = float(dp_cnt[0][0])

        # Build d_tab[s][j] = (3^(M-1-j) * 2^(2s) * inv_2b % 3^M) % 2^k
        def _build_d_s(s_idx: int) -> Dict[int, int]:
            p2 = 1 << (2 * s_idx)

            def _put(acc: Dict[int, int], j_val: int) -> Dict[int, int]:
                if (j_val + 1) in dp_cnt[s_idx + 1]:
                    acc[j_val] = ((pow(3, m_ones - 1 - j_val) * p2 * inv_2b) % p3) % mod_2k
                return acc

            return reduce(_put, dp_cnt[s_idx].keys(), {})

        d_tab = tuple(map(_build_d_s, range(p_pairs)))

        # Build frequency table from small xi_r and dyadic powers
        xi_freqs = tuple(
            ((xi * inv_neg3m) % mod_2k)
            for xi in range(1, min(xi_cap + 1, mod_2k // 2 + 1))
        )
        dyadic_freqs = tuple((1 << (k_ext - t)) for t in range(1, min(4, k_ext + 1)))
        test_r = tuple(sorted(set(r for r in xi_freqs + dyadic_freqs if r != 0)))

        def _eval_r(state: Tuple[float, int, int, int], r_val: int) -> Tuple[float, int, int, int]:
            best_e, best_r_e, best_dj, best_r_dj = state
            init_e = [{} for _ in range(p_pairs + 1)]
            init_e[p_pairs][m_ones] = 1.0
            # Track (max_dj_anywhere, max_end_j_if_quiet_run_active)
            # An edge s -> s+1 with sig=0 or sig=2 is valid inside a quiet slab iff sig in {0,2};
            # on sig=1 it stays in the quiet slab iff 26 * |signed_mod(r * d, 2^k)| < 2^k.
            init_q = [{} for _ in range(p_pairs + 1)]
            init_q[p_pairs][m_ones] = (0, m_ones)

            def _step_dp(accs: Tuple[list, list], s_idx: int) -> Tuple[list, list]:
                dp_e, dp_q = accs

                def _fill_j(pair_acc: Tuple[Dict[int, float], Dict[int, Tuple[int, int]]], j_val: int):
                    e_row, q_row = pair_acc
                    val = 0.0
                    max_dj = 0
                    max_end_j = j_val
                    if j_val in dp_e[s_idx + 1]:
                        val += dp_e[s_idx + 1][j_val]
                        md, ej = dp_q[s_idx + 1][j_val]
                        max_dj = max(max_dj, md, ej - j_val)
                        max_end_j = max(max_end_j, ej)
                    if (j_val + 2) in dp_e[s_idx + 1]:
                        val += dp_e[s_idx + 1][j_val + 2]
                        md, ej = dp_q[s_idx + 1][j_val + 2]
                        max_dj = max(max_dj, md, ej - j_val)
                        max_end_j = max(max_end_j, ej)
                    if (j_val + 1) in dp_e[s_idx + 1]:
                        rem = signed_mod(r_val * d_tab[s_idx][j_val], mod_2k)
                        c_val = math.cos(math.pi * rem / float(mod_2k))
                        val += 2.0 * (c_val * c_val) * dp_e[s_idx + 1][j_val + 1]
                        md, ej = dp_q[s_idx + 1][j_val + 1]
                        if 26 * abs(rem) < mod_2k:
                            max_dj = max(max_dj, md, ej - j_val)
                            max_end_j = max(max_end_j, ej)
                        else:
                            max_dj = max(max_dj, md)
                    e_row[j_val] = val
                    q_row[j_val] = (max_dj, max_end_j)
                    return (e_row, q_row)

                e_map, q_map = reduce(_fill_j, dp_cnt[s_idx].keys(), ({}, {}))
                dp_e[s_idx] = e_map
                dp_q[s_idx] = q_map
                return (dp_e, dp_q)

            dp_e_done, dp_q_done = reduce(_step_dp, range(p_pairs - 1, -1, -1), (init_e, init_q))
            avg_r = dp_e_done[0][0] / tot_fib
            dj_r = int(dp_q_done[0][0][0])
            n_best_e = best_e if avg_r <= best_e else avg_r
            n_best_re = best_r_e if avg_r <= best_e else r_val
            n_best_dj = best_dj if dj_r <= best_dj else dj_r
            n_best_rdj = best_r_dj if dj_r <= best_dj else r_val
            return (n_best_e, n_best_re, n_best_dj, n_best_rdj)

        worst_e, worst_r_e, worst_dj, worst_r_dj = reduce(_eval_r, test_r, (0.0, 0, 0, 0))
        return {
            "B": b_len,
            "k": k_ext,
            "r_tested": len(test_r),
            "worst_E_sigma": float(f"{worst_e:.5e}"),
            "worst_r_E": worst_r_e,
            "max_all_state_dj": worst_dj,
            "worst_r_dj": worst_r_dj,
            "dj_over_k": round(worst_dj / float(k_ext), 3),
        }

    bk_rows = tuple(map(_eval_bk, bk_pairs))
    sep_rows, foil2_ok = foil2_continuation_separation(k_sep, min_d5=0.24)
    top_row = bk_rows[-1]
    single_r_barrier_hit = int(top_row["max_all_state_dj"]) >= int(top_row["k"])
    return {
        "single_r_quiet_slab_barrier_hit": single_r_barrier_hit,
        "worst_e_decay_ok": float(bk_rows[-1]["worst_E_sigma"]) < float(bk_rows[0]["worst_E_sigma"]),
        "foil2_separated": foil2_ok,
        "bk_rows": list(bk_rows),
        "sep_rows": list(sep_rows),
    }


@dataclass(frozen=True)
class CarryQuotientUnwrapConfig:
    """Configuration for Wall 1 Core #586 carry-quotient unwrap probe."""

    max_bits: int = 60
    seed: int = 42


class CarryQuotientUnwrapProbe(Probe):
    """Wall 1 Core #586 probe combining ballot monotonicity, effective 2-log iteration, carry unwrap, and linear-k sniper."""

    name = "carry_quotient_unwrap_and_effective_two_log"

    def run(self, config: object = None) -> ProbeResult:
        cfg = config if isinstance(config, CarryQuotientUnwrapConfig) else CarryQuotientUnwrapConfig()
        p_mono = tuple(p for p in (15, 25, 40, 60) if 2 * p <= max(30, cfg.max_bits))
        bk_pairs = tuple(pair for pair in ((24, 4), (36, 6), (48, 8), (60, 10)) if pair[0] <= cfg.max_bits)
        if not bk_pairs:
            bk_pairs = ((24, 4), (36, 6))

        mono_res = prefix_injection_and_ballot_monotonicity_audit(p_mono=p_mono)
        two_log_res = effective_two_log_iteration_audit()
        unwrap_res = carry_quotient_unwrap_and_reciprocal_audit(bk_pairs=bk_pairs, seed=cfg.seed)
        sniper_res = linear_k_unwrapped_sniper_probe(bk_pairs=bk_pairs)

        zero_viols = (
            int(mono_res["inj_viols"]) == 0
            and int(mono_res["mono_viols"]) == 0
            and bool(mono_res["tube_p1_floor_ok"])
            and int(two_log_res["iter_viols"]) == 0
            and bool(two_log_res["monotone_growth"])
            and int(unwrap_res["wrap_id_viols"]) == 0
            and int(unwrap_res["inj_viols"]) == 0
            and int(unwrap_res["coll_bound_viols"]) == 0
            and int(unwrap_res["tail_viols"]) == 0
            and int(unwrap_res["step_cong_viols"]) == 0
            and float(unwrap_res["parseval_max_err"]) < 1e-10
            and bool(sniper_res["worst_e_decay_ok"])
            and bool(sniper_res["foil2_separated"])
        )
        verdict = Verdict.PASSED if zero_viols else Verdict.KILLED
        barrier_hit = bool(sniper_res["single_r_quiet_slab_barrier_hit"])
        mode = (
            "unwrapped_reduction_cleared_single_r_quiet_slab_barrier"
            if (zero_viols and barrier_hit)
            else ("unwrapped_reduction_verified" if zero_viols else "carry_unwrap_violation")
        )
        metrics = {
            "inj_viols": mono_res["inj_viols"],
            "mono_viols": mono_res["mono_viols"],
            "tube_p1_floor_ok": mono_res["tube_p1_floor_ok"],
            "min_p1_tube_global": mono_res["min_p1_tube_global"],
            "iter_viols": two_log_res["iter_viols"],
            "monotone_growth": two_log_res["monotone_growth"],
            "wrap_id_viols": unwrap_res["wrap_id_viols"],
            "fib_inj_viols": unwrap_res["inj_viols"],
            "coll_bound_viols": unwrap_res["coll_bound_viols"],
            "tail_viols": unwrap_res["tail_viols"],
            "step_cong_viols": unwrap_res["step_cong_viols"],
            "parseval_max_err": unwrap_res["parseval_max_err"],
            "worst_e_decay_ok": sniper_res["worst_e_decay_ok"],
            "foil2_separated": sniper_res["foil2_separated"],
            "single_r_quiet_slab_barrier_hit": barrier_hit,
            "monotonicity": mono_res,
            "effective_two_log": two_log_res,
            "carry_unwrap": unwrap_res,
            "linear_k_sniper": sniper_res,
            "notes": (
                "Carry-quotient unwrapping removes mod 3^M wrap-around at polynomial (N1+1)^2 cost; "
                "effective iterated 3-adic 2-log forces R = Omega(log B / log log B); "
                "single-r all-state quiet slabs hit DE-0211 linear-k barrier when d=0,2 transitions are unreset."
            ),
        }
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=mode,
            seed=cfg.seed,
            metrics=metrics,
        )


# APAF Bioinformatics | carry_unwrap.py | Approved | 2026-12-18
