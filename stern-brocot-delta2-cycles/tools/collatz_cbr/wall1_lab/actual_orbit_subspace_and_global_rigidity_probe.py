"""Reusable Round-5 probe: actual `iterShortcut` run-pair extraction, atomic `r_i in {1, 2}`
unit compression (`K = 0`), universal bi-radix Krasikov-Lagarias supercritical-word barrier,
orbit-partition cohomology, and multi-valley checkpoint bi-radix determinants."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .domain_base import OrderedUnitTerm, word_c_from_bits as _word_c_from_bits
from .grid2d import v2, v3
from .models import Orbit, ShortcutMap
from .post598_algebra_primitives import (
    default_champion_foil_specs as _benchmark_specs,
    extract_general_run_pairs as _extract_general_run_pairs,
)
from .wu_hypothesis_harness import FunctionalHypothesis, WuScreeningHarness

ALPHA_STAR_CRAMER: float = 1.48807713


def _unit_sum_int(terms: Sequence[OrderedUnitTerm]) -> int:
    return sum(map(lambda t: t.eval_int(), terms))


def _is_ordered_slack_zero(terms: Sequence[OrderedUnitTerm], t_top: int) -> bool:
    if not terms:
        return False
    if any(map(lambda t: t.coeff == 0 or t.E >= t_top, terms)):
        return False
    last_ok = terms[-1].e <= (t_top - terms[-1].E)

    def _pair_ok(pair: Tuple[OrderedUnitTerm, OrderedUnitTerm]) -> bool:
        a_t, b_t = pair
        return (a_t.E < b_t.E) and (b_t.e <= a_t.e) and ((a_t.e - b_t.e) <= (b_t.E - a_t.E))

    return last_ok and all(map(_pair_ok, zip(terms[:-1], terms[1:])))


def _run_pair_step_nat(x_val: int) -> Tuple[int, int, int, int, int]:
    """Constructive `iterShortcut` run-pair step for odd `x >= 1`: `(u, q, r, x_next, u_next)`."""
    u_val = v2(x_val + 1)
    q_val = (x_val + 1) >> u_val
    num_val = (3 ** u_val) * q_val - 1
    r_val = v2(num_val)
    x_next = num_val >> r_val
    u_next = v2(x_next + 1)
    return (u_val, q_val, r_val, x_next, u_next)


def extract_iter_shortcut_run_pairs(
    x0: int,
    n_pairs: int,
) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]:
    """Return `(states, times, u_vals, r_vals, q_vals)` for `n_pairs` exact `3x + 1` run-pairs."""
    def _advance(
        acc: Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]],
        _i: int,
    ) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]:
        states, times, u_vals, r_vals, q_vals = acc
        cur_x = states[-1]
        cur_t = times[-1]
        u_v, q_v, r_v, x_n, _u_n = _run_pair_step_nat(cur_x)
        u_n = v2(x_n + 1)
        q_n = (x_n + 1) >> u_n
        return (
            states + (x_n,),
            times + (cur_t + u_v + r_v,),
            u_vals + (u_n,),
            r_vals + (r_v,),
            q_vals + (q_n,),
        )

    u0 = v2(x0 + 1)
    q0 = (x0 + 1) >> u0
    return reduce(
        _advance,
        range(max(0, n_pairs)),
        ((x0,), (0,), (u0,), (), (q0,)),
    )


def compress_run_pair_terms(
    c_val: int,
    u_vals: Sequence[int],
    r_vals: Sequence[int],
    d_steps: int,
) -> Tuple[int, int, Tuple[OrderedUnitTerm, ...]]:
    """Atomic `r_i in {1, 2}` `{2, 3}`-unit compression preserving `IsOrderedSlack 0 T_d`."""
    u_pref = tuple(accumulate(u_vals[:d_steps], initial=0))
    t_steps = tuple(map(lambda i: r_vals[i] + u_vals[i + 1], range(d_steps)))
    t_pref = tuple(accumulate(t_steps, initial=0))
    u_d = u_pref[d_steps]
    t_d = t_pref[d_steps]

    def _emit(i_idx: int) -> Tuple[OrderedUnitTerm, ...]:
        e_exp = u_d - u_pref[i_idx + 1]
        r_i = r_vals[i_idx]
        t_i = t_pref[i_idx]
        if r_i == 1:
            return (OrderedUnitTerm(c_val, e_exp, t_i),)
        if r_i == 2:
            return (OrderedUnitTerm(c_val, e_exp + 1, t_i),)
        return (
            OrderedUnitTerm(-c_val, e_exp, t_i),
            OrderedUnitTerm(c_val, e_exp, t_i + r_i),
        )

    terms = tuple(chain.from_iterable(map(_emit, range(d_steps))))
    return (u_d, t_d, terms)


def _qq_rank_exact(rows: Sequence[Sequence[Fraction]]) -> int:
    """Exact loop-free Gaussian elimination rank over `QQ`."""
    n_rows = len(rows)
    if n_rows == 0:
        return 0
    n_cols = len(rows[0])

    def _elim(state: Tuple[Tuple[Tuple[Fraction, ...], ...], int], col: int) -> Tuple[Tuple[Tuple[Fraction, ...], ...], int]:
        mat, piv_row = state
        cand = next(
            filter(lambda r_i: r_i >= piv_row and mat[r_i][col] != 0, range(piv_row, n_rows)),
            None,
        )
        if cand is None:
            return state
        rows_l = list(mat)
        if cand != piv_row:
            rows_l[piv_row], rows_l[cand] = rows_l[cand], rows_l[piv_row]
        piv = rows_l[piv_row]
        pv = piv[col]

        def _reduce_row(r_i: int) -> Tuple[Fraction, ...]:
            cur = rows_l[r_i]
            if r_i <= piv_row or cur[col] == 0:
                return cur
            fac = cur[col] / pv
            return tuple(map(lambda j: cur[j] - fac * piv[j], range(n_cols)))

        new_mat = tuple(map(_reduce_row, range(n_rows)))
        return (new_mat, piv_row + 1)

    _fin, rk = reduce(_elim, range(n_cols), (tuple(map(tuple, rows)), 0))
    return rk


def _det_int_exact(mat: Sequence[Sequence[int]]) -> int:
    """Exact loop-free integer determinant via Fraction Gaussian elimination."""
    n = len(mat)
    if n == 0:
        return 1

    def _elim(
        state: Tuple[Tuple[Tuple[Fraction, ...], ...], Fraction],
        col: int,
    ) -> Tuple[Tuple[Tuple[Fraction, ...], ...], Fraction]:
        cur_m, det_acc = state
        if det_acc == 0:
            return state
        cand = next(
            filter(lambda r_i: r_i >= col and cur_m[r_i][col] != 0, range(col, n)),
            None,
        )
        if cand is None:
            return (cur_m, Fraction(0))
        rows_l = list(cur_m)
        sgn = Fraction(1)
        if cand != col:
            rows_l[col], rows_l[cand] = rows_l[cand], rows_l[col]
            sgn = Fraction(-1)
        piv = rows_l[col]
        pv = piv[col]

        def _reduce_row(r_i: int) -> Tuple[Fraction, ...]:
            row = rows_l[r_i]
            if r_i <= col or row[col] == 0:
                return row
            fac = row[col] / pv
            return tuple(map(lambda j: row[j] - fac * piv[j], range(n)))

        return (tuple(map(_reduce_row, range(n))), det_acc * sgn * pv)

    init_m = tuple(map(lambda r: tuple(map(Fraction, r)), mat))
    _fin, det_f = reduce(_elim, range(n), (init_m, Fraction(1)))
    return int(det_f.numerator // det_f.denominator)


def _shannon_entropy(counts: Sequence[int]) -> float:
    tot = float(sum(counts))
    if tot <= 0.0:
        return 0.0
    pos = tuple(filter(lambda c: c > 0, counts))
    return -sum(map(lambda c: (float(c) / tot) * math.log2(float(c) / tot), pos))


@dataclass(frozen=True)
class ActualOrbitUnitCompressionReport:
    """Audit 1 report: exact `iterShortcut` run-pair extraction & atomic `r_i in {1, 2}` compression."""

    exact_viols: int
    extract_viols: int
    drift_viols: int
    ballot_floor_viols: int
    compress_sum_viols: int
    compress_slack_viols: int
    rows: Tuple[Dict[str, object], ...]
    screening: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self.exact_viols,
            "extract_viols": self.extract_viols,
            "drift_viols": self.drift_viols,
            "ballot_floor_viols": self.ballot_floor_viols,
            "compress_sum_viols": self.compress_sum_viols,
            "compress_slack_viols": self.compress_slack_viols,
            "rows": self.rows,
            "screening": self.screening,
        }


@dataclass(frozen=True)
class KrasikovBiRadixBarrierReport:
    """Audit 2 report: universal `Side B` bi-radix Krasikov-Lagarias supercritical-word barrier."""

    exact_viols: int
    alpha_star: float
    word_rows: Tuple[Dict[str, object], ...]
    fugacity_rows: Tuple[Dict[str, object], ...]
    pos_trunc_rows: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self.exact_viols,
            "alpha_star": self.alpha_star,
            "word_rows": self.word_rows,
            "fugacity_rows": self.fugacity_rows,
            "pos_trunc_rows": self.pos_trunc_rows,
        }


@dataclass(frozen=True)
class OrbitPartitionCohomologyReport:
    """Audit 3 report: exact orbit-partition real-Mellin, Laplace, power-sum, & joint mod-(4,9) entropy."""

    exact_viols: int
    mellin_viols: int
    laplace_viols: int
    powsum_viols: int
    rows: Tuple[Dict[str, object], ...]
    screening: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self.exact_viols,
            "mellin_viols": self.mellin_viols,
            "laplace_viols": self.laplace_viols,
            "powsum_viols": self.powsum_viols,
            "rows": self.rows,
            "screening": self.screening,
        }


@dataclass(frozen=True)
class MultiValleyCheckpointDetReport:
    """Audit 4 report: Baby Problem C non-local multi-valley checkpoint `(QQ rank, v_2, v_3)` determinants."""

    exact_viols: int
    rows: Tuple[Dict[str, object], ...]
    screening: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self.exact_viols,
            "rows": self.rows,
            "screening": self.screening,
        }


def audit_actual_orbit_run_pair_extraction_and_unit_compression(
    max_horizon: int = 290,
) -> ActualOrbitUnitCompressionReport:
    """Audit constructive `iterShortcut` run-pair extraction, `0 < delta < 1`, & `r_i in {1,2}` compression."""
    specs = _benchmark_specs()

    def _audit_one(spec: Tuple[str, int, int, int, int]) -> Dict[str, object]:
        label, a_val, c_val, x0, h_len = spec
        use_l = min(h_len, max_horizon) if h_len > 163 else h_len
        orb = ShortcutMap(a_val, c_val).orbit(x0, use_l)
        if a_val != 3:
            return {
                "label": label,
                "L": use_l,
                "k": 0,
                "r_le2_frac": 0.0,
                "n_comp": 0,
                "n_uncomp": 0,
                "h_min_comp": 0,
                "q_glob": 0.0,
                "extract_viols": 0,
                "drift_viols": 0,
                "ballot_floor_viols": 0,
                "compress_sum_viols": 0,
                "compress_slack_viols": 0,
            }
        if c_val == 1:
            # Verify exact constructive extractor agrees identically with ShortcutMap(3, 1).
            g_st, g_tm, g_u, g_r, g_q = _extract_general_run_pairs(orb)
            k_pairs = len(g_r)
            c_st, c_tm, c_u, c_r, c_q = extract_iter_shortcut_run_pairs(x0, k_pairs)
            ext_v = 0 if (c_st == g_st and c_tm == g_tm and c_u == g_u and c_r == g_r and c_q == g_q) else 1
            # Check exact #583 recurrence & 0 < delta_j < 1 drift.
            def _drift_bad(i_idx: int) -> int:
                lhs = (1 << (c_r[i_idx] + c_u[i_idx + 1])) * c_q[i_idx + 1]
                rhs = (3 ** c_u[i_idx]) * c_q[i_idx] + ((1 << c_r[i_idx]) - 1)
                if lhs != rhs:
                    return 1
                a_cur = math.log2(float(c_st[i_idx] + 1))
                a_nxt = math.log2(float(c_st[i_idx + 1] + 1))
                delta = a_nxt - a_cur - (math.log2(3.0) - 1.0) * float(c_u[i_idx]) + float(c_r[i_idx])
                return 0 if (0.0 < delta < 1.0) else 1

            dr_v = sum(map(_drift_bad, range(k_pairs)))
            is_sb = orb.in_strict_ballot
            bf_v = 0
            if is_sb:
                bf_v = sum(map(lambda j: 0 if c_st[j] >= x0 else 1, range(k_pairs + 1)))
            u_vals, r_vals, q_vals, tm_vals = c_u, c_r, c_q, c_tm
        else:
            g_st, g_tm, g_u, g_r, g_q = _extract_general_run_pairs(orb)
            ext_v, dr_v, bf_v = 0, 0, 0
            u_vals, r_vals, q_vals, tm_vals = g_u, g_r, g_q, g_tm
            k_pairs = len(r_vals)
            if k_pairs > 0:
                def _gen_rec_bad(i_idx: int) -> int:
                    lhs = (1 << (r_vals[i_idx] + u_vals[i_idx + 1])) * q_vals[i_idx + 1]
                    rhs = (3 ** u_vals[i_idx]) * q_vals[i_idx] + c_val * ((1 << r_vals[i_idx]) - 1)
                    return 0 if lhs == rhs else 1

                ext_v = sum(map(_gen_rec_bad, range(k_pairs)))

        if k_pairs < 1:
            return {
                "label": label,
                "L": use_l,
                "k": 0,
                "r_le2_frac": 0.0,
                "n_comp": 0,
                "n_uncomp": 0,
                "h_min_comp": 0,
                "q_glob": 0.0,
                "extract_viols": ext_v,
                "drift_viols": dr_v,
                "ballot_floor_viols": bf_v,
                "compress_sum_viols": 0,
                "compress_slack_viols": 0,
            }

        u_d, t_d, comp_terms = compress_run_pair_terms(c_val, u_vals, r_vals, k_pairs)
        lhs_tot = (1 << t_d) * q_vals[k_pairs] - (3 ** u_d) * q_vals[0]
        comp_sum_v = 0 if _unit_sum_int(comp_terms) == lhs_tot else 1
        comp_sl_v = 0 if _is_ordered_slack_zero(comp_terms, t_d) else 1
        r_le2_cnt = len(tuple(filter(lambda rv: rv <= 2, r_vals)))
        n_comp = 2 + len(comp_terms)
        n_uncomp = 2 * k_pairs + 2

        def _cross_h(i_idx: int) -> int:
            d_big = (r_vals[i_idx] + u_vals[i_idx + 1]) if r_vals[i_idx] <= 2 else u_vals[i_idx + 1]
            d_small = u_vals[i_idx + 1] + (1 if r_vals[i_idx] == 2 else 0) - (1 if r_vals[i_idx + 1] == 2 else 0)
            return max(1 << d_big, 3 ** abs(d_small))

        h_cross = min(map(_cross_h, range(k_pairs - 1))) if k_pairs >= 2 else 999999
        h_within = min(map(lambda rv: 1 << rv, filter(lambda rv: rv >= 3, r_vals)), default=999999)
        h_min_comp = min(h_cross, h_within)
        y_end = orb.states[use_l]
        log2_max = float(use_l) + math.log2(float(abs(y_end) + abs(c_val)))
        log2_rad = math.log2(float(6 * (x0 + abs(c_val)) * (abs(y_end) + abs(c_val))))
        q_glob = log2_max / log2_rad if log2_rad > 0.0 else 0.0
        return {
            "label": label,
            "L": use_l,
            "k": k_pairs,
            "r_le2_frac": round(float(r_le2_cnt) / float(k_pairs), 3),
            "n_comp": n_comp,
            "n_uncomp": n_uncomp,
            "h_min_comp": h_min_comp,
            "q_glob": round(q_glob, 3),
            "extract_viols": ext_v,
            "drift_viols": dr_v,
            "ballot_floor_viols": bf_v,
            "compress_sum_viols": comp_sum_v,
            "compress_slack_viols": comp_sl_v,
        }

    rows = tuple(map(_audit_one, specs))
    ev = sum(map(lambda r: int(r["extract_viols"]), rows))
    dv = sum(map(lambda r: int(r["drift_viols"]), rows))
    bv = sum(map(lambda r: int(r["ballot_floor_viols"]), rows))
    csv = sum(map(lambda r: int(r["compress_sum_viols"]), rows))
    cslv = sum(map(lambda r: int(r["compress_slack_viols"]), rows))

    def _comp_h_gt_4_coupled(orb: Orbit) -> bool:
        if orb.map.a != 3 or orb.map.c <= 0:
            return False
        if (orb.x0 + orb.map.c) > ((orb.horizon + 3) ** 10):
            return False
        _st, _tm, u_v, r_v, _q_v = _extract_general_run_pairs(orb)
        if len(r_v) < 2:
            return False
        h_cross = min(
            map(
                lambda i: max(
                    1 << ((r_v[i] + u_v[i + 1]) if r_v[i] <= 2 else u_v[i + 1]),
                    3 ** abs(u_v[i + 1] + (1 if r_v[i] == 2 else 0) - (1 if r_v[i + 1] == 2 else 0)),
                ),
                range(len(r_v) - 1),
            )
        )
        h_within = min(map(lambda rv: 1 << rv, filter(lambda rv: rv >= 3, r_v)), default=999999)
        return min(h_cross, h_within) <= 4

    scr = WuScreeningHarness(horizon=600, max_record_bits=14).screen(
        FunctionalHypothesis("round5_compressed_hmin_gt_4_coupled", _comp_h_gt_4_coupled)
    )
    return ActualOrbitUnitCompressionReport(
        exact_viols=ev + dv + bv + csv + cslv,
        extract_viols=ev,
        drift_viols=dv,
        ballot_floor_viols=bv,
        compress_sum_viols=csv,
        compress_slack_viols=cslv,
        rows=rows,
        screening=(scr.to_summary_dict(),),
    )


def audit_krasikov_supercritical_bi_radix_barrier(
    max_j2: int = 8,
    max_k3: int = 6,
    alpha_star: float = ALPHA_STAR_CRAMER,
) -> KrasikovBiRadixBarrierReport:
    """Verify universal bi-radix closure & `rho > 1` for supercritical words & `1^{S-1} 0` fugacity."""
    words = ("110", "11011011010", "1110", "11110")

    def _check_word(w_str: str) -> Dict[str, object]:
        bits = tuple(map(int, w_str))
        s_len = len(bits)
        m_ones = sum(bits)
        den = (3 ** m_ones) - (1 << s_len)
        c_word = _word_c_from_bits(bits)
        coprime_ok = (den > 0) and (math.gcd(den, 6) == 1)
        mod2 = 1 << max_j2
        mod3 = 3 ** max_k3
        x2 = (-c_word * pow(den, -1, mod2)) % mod2 if coprime_ok else -1
        x3 = (-c_word * pow(den, -1, mod3)) % mod3 if coprime_ok else -1
        cyc2_ok = coprime_ok and ((den * x2 + c_word) % mod2 == 0)
        cyc3_ok = coprime_ok and ((den * x3 + c_word) % mod3 == 0)
        geo_mean = ((3.0 ** m_ones) / float(1 << s_len)) ** (alpha_star / float(s_len))
        return {
            "word": w_str,
            "S": s_len,
            "m": m_ones,
            "u_max": max(map(len, w_str.split("0"))),
            "denom": den,
            "coprime6": coprime_ok,
            "x2_mod2J": x2,
            "x3_mod3K": x3,
            "cyc2_ok": cyc2_ok,
            "cyc3_ok": cyc3_ok,
            "geo_mean": round(geo_mean, 6),
            "ok": bool(cyc2_ok and cyc3_ok and geo_mean > 1.0),
        }

    word_rows = tuple(map(_check_word, words))
    w0 = 2.0 ** (-alpha_star)
    w1 = 1.5 ** alpha_star
    lambdas = (1.0, 0.5, 0.2, 0.1, 0.01)

    def _check_lam(lam: float) -> Dict[str, object]:
        first_s = next(
            filter(lambda s_v: (w0 * (w1 ** (s_v - 1)) * lam) > 1.0, range(2, 60)),
            -1,
        )
        ok = (first_s >= 2) and (w0 * (w1 ** (first_s - 1)) * lam > 1.0)
        return {
            "lambda": lam,
            "first_S_gt_1": first_s,
            "cycle_wt_at_S": round(w0 * (w1 ** (first_s - 1)) * lam, 6) if first_s >= 2 else 0.0,
            "ok": ok,
        }

    fugacity_rows = tuple(map(_check_lam, lambdas))

    # Archimedean-positive-truncated contrast along 1^{d-1} 0: y_peak = 3^{d-1}-1, x_0 = 2^{d-1}-1.
    def _pos_trunc(d_len: int) -> Dict[str, object]:
        x_min = (1 << (d_len - 1)) - 1
        y_min = (3 ** (d_len - 1)) - 1
        orb = ShortcutMap(3, 1).iterate(x_min, d_len)
        ok = (orb[d_len - 1] == y_min) and (orb[d_len] == y_min // 2)
        return {"d": d_len, "x_min_pos": x_min, "y_peak": y_min, "ok": ok}

    pos_trunc_rows = tuple(map(_pos_trunc, (3, 5, 7, 9, 11)))
    viols = (
        sum(map(lambda r: 0 if r["ok"] else 1, word_rows))
        + sum(map(lambda r: 0 if r["ok"] else 1, fugacity_rows))
        + sum(map(lambda r: 0 if r["ok"] else 1, pos_trunc_rows))
    )
    return KrasikovBiRadixBarrierReport(
        exact_viols=viols,
        alpha_star=alpha_star,
        word_rows=word_rows,
        fugacity_rows=fugacity_rows,
        pos_trunc_rows=pos_trunc_rows,
    )


def audit_orbit_partition_cohomology_and_multiscale_biradix_rigidity() -> OrbitPartitionCohomologyReport:
    """Audit exact orbit-partition real-Mellin, Laplace, integer power-sums, & mod-(4,9) transition entropy."""
    specs = _benchmark_specs()

    def _audit_one(spec: Tuple[str, int, int, int, int]) -> Dict[str, object]:
        label, a_val, c_val, x0, h_len = spec
        orb = ShortcutMap(a_val, c_val).orbit(x0, h_len)
        st = orb.states[:h_len]
        y_end = orb.states[h_len]
        a0 = tuple(filter(lambda x: x % 2 == 0, st))
        a1 = tuple(filter(lambda x: x % 2 == 1, st))

        # 1. Real-Mellin cohomology at s = 1.0:
        m0_1 = sum(map(lambda x: 1.0 / float(x), a0))
        m1_1 = sum(map(lambda x: 1.0 / float(x), a1))
        lhs_m1 = (
            (-0.5) * m0_1
            + (0.5 - 1.0 / float(a_val)) * m1_1
            - (1.0 / float(a_val)) * sum(map(lambda x: 1.0 / (float(x) + float(c_val) / float(a_val)) - 1.0 / float(x), a1))
        )
        rhs_m1 = 0.5 / float(x0) - 0.5 / float(y_end)
        mel_err = abs(lhs_m1 - rhs_m1)
        mel_v = 0 if mel_err < 1e-12 else 1

        # 2. One-sided Laplace cohomology at lam = 1 / (x0 + |c|):
        lam = 1.0 / float(x0 + abs(c_val))
        lhs_lap = (
            sum(map(lambda x: math.exp(-lam * float(x) / 2.0) - math.exp(-lam * float(x)), a0))
            + sum(map(lambda x: math.exp(-lam * float(a_val * x + c_val) / 2.0) - math.exp(-lam * float(x)), a1))
        )
        rhs_lap = math.exp(-lam * float(y_end)) - math.exp(-lam * float(x0))
        lap_err = abs(lhs_lap - rhs_lap)
        lap_v = 0 if lap_err < 1e-12 else 1

        # 3. Exact integer degree-d power-sum identities (d = 1, 2, 3):
        def _ps_err(deg: int) -> int:
            lhs = (
                sum(map(lambda x: ((1 << deg) - 1) * (x ** deg), a0))
                + sum(map(lambda x: ((1 << deg) * (x ** deg)) - ((a_val * x + c_val) ** deg), a1))
            )
            rhs = (1 << deg) * ((x0 ** deg) - (y_end ** deg))
            return 0 if lhs == rhs else 1

        ps_v = sum(map(_ps_err, (1, 2, 3)))

        # 4. Joint mod-(4, 9) next-step parity entropy H(w_{t+1} | x_t mod 4, x_t mod 9):
        def _pair_cnt(acc: Dict[Tuple[int, int], List[int]], item: Tuple[int, int]) -> Dict[Tuple[int, int], List[int]]:
            xv, bv = item
            key = (xv % 4, xv % 9)
            cur = acc.get(key)
            if cur is None:
                acc[key] = [1, 0] if bv == 0 else [0, 1]
            else:
                cur[bv] += 1
            return acc

        bits_all = tuple(map(orb.word.bit, range(orb.word.length)))
        tbl = reduce(_pair_cnt, zip(st[:-1], bits_all[1:]), {})
        tot_n = float(max(1, len(st) - 1))
        cond_h = sum(
            map(lambda c2: (float(c2[0] + c2[1]) / tot_n) * _shannon_entropy(c2), tbl.values())
        )
        return {
            "label": label,
            "L": h_len,
            "distinct": len(set(st)) == h_len,
            "m1_over_m0": round(m1_1 / m0_1, 4) if m0_1 > 0.0 else 0.0,
            "lap_rhs": round(rhs_lap, 4),
            "cond_H_4_9": round(cond_h, 4),
            "mel_v": mel_v,
            "lap_v": lap_v,
            "ps_v": ps_v,
        }

    rows = tuple(map(_audit_one, specs))
    mv = sum(map(lambda r: int(r["mel_v"]), rows))
    lv = sum(map(lambda r: int(r["lap_v"]), rows))
    pv = sum(map(lambda r: int(r["ps_v"]), rows))

    def _m1m0_gt_39_coupled(orb: Orbit) -> bool:
        if orb.map.a != 3 or orb.map.c <= 0:
            return False
        if (orb.x0 + orb.map.c) > ((orb.horizon + 3) ** 10):
            return False
        st = orb.states[:-1]
        m0 = sum(map(lambda x: 1.0 / float(x), filter(lambda x: x % 2 == 0, st)))
        m1 = sum(map(lambda x: 1.0 / float(x), filter(lambda x: x % 2 == 1, st)))
        if m0 <= 0.0:
            return False
        return (m1 / m0) > 3.9

    scr = WuScreeningHarness(horizon=600, max_record_bits=14).screen(
        FunctionalHypothesis("round5_mellin_m1_over_m0_le_39_coupled", _m1m0_gt_39_coupled)
    )
    return OrbitPartitionCohomologyReport(
        exact_viols=mv + lv + pv,
        mellin_viols=mv,
        laplace_viols=lv,
        powsum_viols=pv,
        rows=rows,
        screening=(scr.to_summary_dict(),),
    )


def audit_multi_valley_checkpoint_biradix_determinants() -> MultiValleyCheckpointDetReport:
    """Baby Problem C: exact `QQ` rank and `(v_2, v_3)` valuation of multi-valley checkpoint matrices."""
    specs = _benchmark_specs()

    def _mat_metrics(rows_int: Sequence[Sequence[int]]) -> Tuple[int, int, int, int]:
        n = len(rows_int)
        rk = _qq_rank_exact(tuple(map(lambda r: tuple(map(Fraction, r)), rows_int)))
        det_v = _det_int_exact(rows_int)
        if det_v == 0:
            return (n, rk, -1, -1)
        return (n, rk, v2(abs(det_v)), v3(abs(det_v)))

    def _audit_one(spec: Tuple[str, int, int, int, int]) -> Dict[str, object]:
        label, a_val, c_val, x0, h_len = spec
        orb = ShortcutMap(a_val, c_val).orbit(x0, h_len)
        st, _tm, u_v, _r_v, q_v = _extract_general_run_pairs(orb)
        if a_val != 3 or len(q_v) < 5:
            return {
                "label": label,
                "n": 0,
                "rk_qq": 0,
                "det_v2": 0,
                "det_v3": 0,
                "rnd_v2": 0,
                "rnd_v3": 0,
                "exact_ok": True,
            }
        # Select 5 evenly spaced valley checkpoints inside #594's polynomial tube.
        idxs = tuple(map(lambda j: (j * (len(q_v) - 1)) // 4, range(5)))

        def _row(j_idx: int) -> Tuple[int, int, int, int, int]:
            return (1, st[j_idx] + c_val, q_v[j_idx], 1 << min(u_v[j_idx], 20), 3 ** min(u_v[j_idx], 12))

        mat_real = tuple(map(_row, idxs))
        n_sz, rk, dv2, dv3 = _mat_metrics(mat_real)
        # Matched deterministic pseudo-random odd valley control of same bit-lengths.
        mat_rnd = tuple(
            map(
                lambda k_i: (
                    1,
                    ((st[idxs[k_i]] + c_val) | 1) + 2 * (k_i + 1) * 3,
                    (q_v[idxs[k_i]] | 1) + 2 * (k_i + 2),
                    1 << min(u_v[idxs[k_i]] + (k_i % 2), 20),
                    3 ** min(u_v[idxs[k_i]] + ((k_i + 1) % 2), 12),
                ),
                range(5),
            )
        )
        _nr, _rkr, rv2, rv3 = _mat_metrics(mat_rnd)
        return {
            "label": label,
            "n": n_sz,
            "rk_qq": rk,
            "det_v2": dv2,
            "det_v3": dv3,
            "rnd_v2": rv2,
            "rnd_v3": rv3,
            "exact_ok": (0 <= rk <= n_sz),
        }

    rows = tuple(map(_audit_one, specs))
    ex_v = sum(map(lambda r: 0 if r["exact_ok"] else 1, rows))

    def _valley_det_rank_full_coupled(orb: Orbit) -> bool:
        if orb.map.a != 3 or orb.map.c <= 0:
            return False
        if (orb.x0 + orb.map.c) > ((orb.horizon + 3) ** 10):
            return False
        st, _tm, u_v, _r_v, q_v = _extract_general_run_pairs(orb)
        if len(q_v) < 5:
            return False
        idxs = tuple(map(lambda j: (j * (len(q_v) - 1)) // 4, range(5)))
        mat = tuple(
            map(
                lambda j_i: (
                    Fraction(1),
                    Fraction(st[j_i] + orb.map.c),
                    Fraction(q_v[j_i]),
                    Fraction(1 << min(u_v[j_i], 20)),
                    Fraction(3 ** min(u_v[j_i], 12)),
                ),
                idxs,
            )
        )
        return _qq_rank_exact(mat) < 5

    scr = WuScreeningHarness(horizon=600, max_record_bits=14).screen(
        FunctionalHypothesis("round5_multi_valley_rk5_full_coupled", _valley_det_rank_full_coupled)
    )
    return MultiValleyCheckpointDetReport(
        exact_viols=ex_v,
        rows=rows,
        screening=(scr.to_summary_dict(),),
    )


class ActualOrbitSubspaceRigidityAnalyzer:
    """OOP facade running all four Round-5 actual-orbit, Krasikov, cohomology, & checkpoint audits."""

    def run_all(self, max_j2: int = 8, max_k3: int = 6) -> Dict[str, object]:
        a1 = audit_actual_orbit_run_pair_extraction_and_unit_compression()
        a2 = audit_krasikov_supercritical_bi_radix_barrier(max_j2=max_j2, max_k3=max_k3)
        a3 = audit_orbit_partition_cohomology_and_multiscale_biradix_rigidity()
        a4 = audit_multi_valley_checkpoint_biradix_determinants()
        tot_viols = a1.exact_viols + a2.exact_viols + a3.exact_viols + a4.exact_viols
        any_regime_b_pass = any(
            map(
                lambda rep: bool(rep["overall_passed"]) and int(rep["champion_fp_count"]) == 0,
                chain(a1.screening, a3.screening, a4.screening),
            )
        )
        return {
            "exact_viols": tot_viols,
            "any_regime_b_pass": any_regime_b_pass,
            "audit1_orbit_unit_compression": a1.to_dict(),
            "audit2_krasikov_biradix_barrier": a2.to_dict(),
            "audit3_orbit_partition_cohomology": a3.to_dict(),
            "audit4_multi_valley_checkpoint_det": a4.to_dict(),
        }


__all__ = (
    "ALPHA_STAR_CRAMER",
    "ActualOrbitSubspaceRigidityAnalyzer",
    "ActualOrbitUnitCompressionReport",
    "KrasikovBiRadixBarrierReport",
    "MultiValleyCheckpointDetReport",
    "OrbitPartitionCohomologyReport",
    "audit_actual_orbit_run_pair_extraction_and_unit_compression",
    "audit_krasikov_supercritical_bi_radix_barrier",
    "audit_multi_valley_checkpoint_biradix_determinants",
    "audit_orbit_partition_cohomology_and_multiscale_biradix_rigidity",
    "compress_run_pair_terms",
    "extract_iter_shortcut_run_pairs",
)

# APAF Bioinformatics | actual_orbit_subspace_and_global_rigidity_probe.py | Approved | 2026-12-19
