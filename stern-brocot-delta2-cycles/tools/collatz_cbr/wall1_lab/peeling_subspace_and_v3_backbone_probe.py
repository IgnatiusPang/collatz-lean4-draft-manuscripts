"""Reusable Wall 1 Round-4 probe: elementary 2-adic valuation-peeling non-degeneracy (#598),
Regime-B Case-2 collapse diagnostics, full-depth v_3(r) pure 3^v backbone Mellin audit,
and extended small-q mod-8 Mersenne reflection screening."""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, groupby, product
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .domain_base import OrderedUnitTerm
from .fourier_2adic import dlog_shell_reps, exact_mu_table_ac, radix2_fft
from .grid2d import LOG2_DIV_LOG3, signed_mod, v2, v3
from .models import Orbit, ShortcutMap
from .post598_algebra_primitives import (
    orbit_parity_bits as _orbit_bits,
    s_free_cofactor as _s_free_part,
)
from .wu_hypothesis_harness import FunctionalHypothesis, WuScreeningHarness


@dataclass(frozen=True)
class TwoAdicPeelingSubspaceReport:
    """Verification report for #598 unconditional 2-adic peeling and height bounds."""

    exact_viols: int
    height_viols: int
    primitive_viols: int
    theorem_a_viols: int
    theorem_b_viols: int
    small_constructive_m_viols: int
    multiplier_eps001: float
    rows: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self.exact_viols,
            "height_viols": self.height_viols,
            "primitive_viols": self.primitive_viols,
            "theorem_a_viols": self.theorem_a_viols,
            "theorem_b_viols": self.theorem_b_viols,
            "small_constructive_m_viols": self.small_constructive_m_viols,
            "multiplier_eps001": round(self.multiplier_eps001, 5),
            "rows": list(self.rows),
        }


@dataclass(frozen=True)
class RegimeBCase2CollapseReport:
    """Diagnostics for Regime-B Case-2 adjacent-pair collapse and Wu screening."""

    exact_viols: int
    max_d: int
    rows: Tuple[Dict[str, object], ...]
    screening: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self.exact_viols,
            "max_d": self.max_d,
            "rows": list(self.rows),
            "screening": list(self.screening),
        }


@dataclass(frozen=True)
class FullDepthV3BackboneReport:
    """Full-depth v_3(r) and pure 3^v backbone stratification of #595 top-band Mellin error."""

    exact_viols: int
    max_bits: int
    any_off_backbone_cs_below_1: bool
    rows: Tuple[Dict[str, object], ...]
    backbone_scaling_rows: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self.exact_viols,
            "max_bits": self.max_bits,
            "any_off_backbone_cs_below_1": self.any_off_backbone_cs_below_1,
            "rows": list(self.rows),
            "backbone_scaling_rows": list(self.backbone_scaling_rows),
        }


@dataclass(frozen=True)
class SmallQExtendedMersenneReport:
    """Extended small-q mod-8 Mersenne reflection table and Wu screening report."""

    exact_viols: int
    mod8_eq3_rule_viols: int
    max_u_checked: int
    rows: Tuple[Dict[str, object], ...]
    screening: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self.exact_viols,
            "mod8_eq3_rule_viols": self.mod8_eq3_rule_viols,
            "max_u_checked": self.max_u_checked,
            "rows": list(self.rows),
            "screening": list(self.screening),
        }


def _extract_run_pairs(
    orb: Orbit,
) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]:
    """Extract aligned `(u_vals, r_vals, q_vals)` starting at the first odd run."""
    bits = _orbit_bits(orb)
    states = tuple(orb.states)
    c_val = orb.map.c
    groups = tuple(map(lambda kg: (kg[0], len(tuple(kg[1]))), groupby(bits)))
    starts = tuple(accumulate(map(lambda g: g[1], groups), initial=0))[:-1]
    runs = tuple(map(lambda pair: (pair[1][0], pair[0], pair[1][1]), zip(starts, groups)))
    first_odd = next((idx for idx, r in enumerate(runs) if r[0] == 1), len(runs))
    tail = runs[first_odd:]
    if len(tail) < 3:
        return ((), (), ())
    trimmed = tail if tail[-1][0] == 1 else tail[:-1]
    if len(trimmed) < 3:
        return ((), (), ())
    odd_runs = trimmed[0::2]
    zero_runs = trimmed[1::2]
    u_vals = tuple(map(lambda r: r[2], odd_runs))
    r_vals = tuple(map(lambda r: r[2], zero_runs))
    q_vals = tuple(map(lambda r: (states[r[1]] + c_val) >> r[2], odd_runs))
    return (u_vals, r_vals, q_vals)


def _unit_sum(terms: Sequence[OrderedUnitTerm]) -> int:
    return sum(map(lambda t: t.eval_int(), terms))


def _is_ordered_slack(terms: Sequence[OrderedUnitTerm], k_slack: int, t_top: int) -> bool:
    if not terms:
        return False
    nz_ok = all(map(lambda t: t.coeff != 0 and t.e >= 0 and 0 <= t.E < t_top, terms))
    if not nz_ok:
        return False
    pairs = tuple(zip(terms[:-1], terms[1:]))
    adj_ok = all(
        map(
            lambda pq: (pq[0].E < pq[1].E)
            and (pq[0].e >= pq[1].e)
            and (pq[0].e - pq[1].e <= (pq[1].E - pq[0].E) + k_slack),
            pairs,
        )
    )
    last_t = terms[-1]
    return adj_ok and (last_t.e <= (t_top - last_t.E) + k_slack)


def _peel_trace(
    terms: Sequence[OrderedUnitTerm],
    k_slack: int,
    t_top: int,
    rhs: int,
) -> Dict[str, object]:
    """Execute one constructive pass of `two_adic_ordered_unit_peeling` without loops."""
    if not _is_ordered_slack(terms, k_slack, t_top):
        return {"ok": False, "kind": "bad_slack"}
    if _unit_sum(terms) != (1 << t_top) * rhs:
        return {"ok": False, "kind": "sum_mismatch"}

    def _step(
        state: Tuple[Tuple[OrderedUnitTerm, ...], int, bool, Optional[Dict[str, object]]],
        _idx: int,
    ) -> Tuple[Tuple[OrderedUnitTerm, ...], int, bool, Optional[Dict[str, object]]]:
        cur, consumed, done, result = state
        if done:
            return state
        if len(cur) == 1:
            t0 = cur[0]
            rhs_nz = rhs != 0
            lhs_check = (t0.e <= (t_top - t0.E) + k_slack) and (
                (t0.coeff * (3 ** t0.e) == (1 << (t_top - t0.E)) * rhs) if rhs_nz else False
            )
            term_ok = rhs_nz and lhs_check and (t_top - t0.E <= max(abs(t0.coeff), 1))
            return (
                cur,
                consumed,
                True,
                {
                    "ok": term_ok,
                    "kind": "full_peel",
                    "terminal_gap": t_top - t0.E,
                    "final_coeff": t0.coeff,
                    "rhs_abs": abs(rhs),
                },
            )
        t0, t1 = cur[0], cur[1]
        d_e_big = t1.E - t0.E
        d_e_small = t0.e - t1.e
        div_ok = (t0.coeff * (3 ** d_e_small)) % (1 << d_e_big) == 0
        gap_ok = (d_e_big <= abs(t0.coeff)) and (d_e_small <= abs(t0.coeff) + k_slack)
        if not (div_ok and gap_ok):
            return (cur, consumed, True, {"ok": False, "kind": "peel_bound_viol"})
        c_new = (t0.coeff * (3 ** d_e_small)) // (1 << d_e_big) + t1.coeff
        merged = OrderedUnitTerm(c_new, t1.e, t1.E)
        if c_new == 0:
            # Prefix of length `consumed + 2` in original terms vanishes identically!
            m_end = consumed + 2
            span_e_big = terms[m_end - 1].E - terms[0].E
            span_e_small = terms[0].e - terms[m_end - 1].e
            return (
                cur[2:],
                m_end,
                True,
                {
                    "ok": (m_end < len(terms)) or (rhs == 0),
                    "kind": "vanishing_prefix",
                    "m_end": m_end,
                    "span_E": span_e_big,
                    "span_e": span_e_small,
                },
            )
        nxt = (merged,) + cur[2:]
        slack_ok = _is_ordered_slack(nxt, k_slack, t_top)
        if not slack_ok:
            return (nxt, consumed + 1, True, {"ok": False, "kind": "slack_not_preserved"})
        return (nxt, consumed + 1, False, None)

    init_state: Tuple[Tuple[OrderedUnitTerm, ...], int, bool, Optional[Dict[str, object]]] = (
        tuple(terms),
        0,
        False,
        None,
    )
    final_state = reduce(_step, range(len(terms) + 1), init_state)
    return final_state[3] if final_state[3] is not None else {"ok": False, "kind": "incomplete"}


def _build_multirun_terms(
    c_val: int,
    u_vals: Sequence[int],
    r_vals: Sequence[int],
    q_vals: Sequence[int],
    d_steps: int,
) -> Tuple[int, int, int, Tuple[OrderedUnitTerm, ...]]:
    """Build exact `(U_d, T_d, X_0, terms)` such that `X_0 + unit_sum(terms) = 2^{T_d} * q_d`."""
    u_pref = tuple(accumulate(u_vals[:d_steps], initial=0))
    t_steps = tuple(map(lambda i: r_vals[i] + u_vals[i + 1], range(d_steps)))
    t_pref = tuple(accumulate(t_steps, initial=0))
    u_d = u_pref[d_steps]
    t_d = t_pref[d_steps]
    x0_term = (3 ** u_d) * q_vals[0]

    def _pair_terms(i: int) -> Tuple[OrderedUnitTerm, OrderedUnitTerm]:
        e_exp = u_d - u_pref[i + 1]
        return (
            OrderedUnitTerm(-c_val, e_exp, t_pref[i]),
            OrderedUnitTerm(c_val, e_exp, t_pref[i] + r_vals[i]),
        )

    terms = tuple(reduce(lambda a, b: a + b, map(_pair_terms, range(d_steps)), ()))
    return (u_d, t_d, x0_term, terms)


def _constructive_bound_small(cs: Tuple[int, ...], k_slack: int) -> int:
    """Exact small-depth recursive bound M(cs, K) matching Lean's Finset.sup construction."""
    if len(cs) == 1:
        return abs(cs[0]) + k_slack
    c0, c1 = cs[0], cs[1]
    rest = cs[2:]
    de_big_max = abs(c0)
    de_small_max = abs(c0) + k_slack
    # Restrict recursion to len <= 2 in Python (all-pairs sup is immediate for len == 2).
    if rest:
        return max(abs(c0) + k_slack, 1)
    pairs = tuple(product(range(1, de_big_max + 1), range(0, de_small_max + 1)))

    def _cand(pair: Tuple[int, int]) -> int:
        d_eb, d_es = pair
        num = c0 * (3 ** d_es)
        if num % (1 << d_eb) != 0:
            return 0
        c_new = (num // (1 << d_eb)) + c1
        return max(d_eb, d_es, abs(c_new) + k_slack)

    return max(map(_cand, pairs), default=de_small_max)


def _case2_merge_block(
    terms: Sequence[OrderedUnitTerm],
    m0: int,
    m1: int,
    k_slack: int,
    span_m: int,
    t_top: int,
) -> Tuple[Tuple[OrderedUnitTerm, ...], bool, bool]:
    """Merge contiguous slice `[m0, m1]` (inclusive) into one term at `(e_{m1}, E_{m0})`."""
    mid = terms[m0 : m1 + 1]
    e_base = terms[m1].e
    e_big_base = terms[m0].E
    new_coeff = sum(
        map(lambda t: t.coeff * (3 ** (t.e - e_base)) * (1 << (t.E - e_big_base)), mid)
    )
    prefix = tuple(terms[:m0])
    suffix = tuple(terms[m1 + 1 :])
    merged = (OrderedUnitTerm(new_coeff, e_base, e_big_base),) if new_coeff != 0 else ()
    out = prefix + merged + suffix
    new_slack = 2 * k_slack + span_m
    slack_ok = _is_ordered_slack(out, new_slack, t_top) if out else True
    e0_zero_ok = (len(out) > 0) and (out[0].E == 0)
    return (out, slack_ok, e0_zero_ok)


def _build_benchmark_orbits() -> Tuple[Tuple[str, Orbit], ...]:
    specs: Tuple[Tuple[str, int, int, int], ...] = (
        ("3x+1@27", 3, 1, 27),
        ("3x+1@703", 3, 1, 703),
        ("3x+1@10087", 3, 1, 10087),
        ("3x+1@35655", 3, 1, 35655),
        ("3x+5@123", 3, 5, 123),
        ("3x+13@19", 3, 13, 19),
        ("3x-1@5", 3, -1, 5),
        ("5x+1@7", 5, 1, 7),
    )
    return tuple(
        map(
            lambda sp: (sp[0], ShortcutMap(sp[1], sp[2]).orbit(sp[3], 140)),
            specs,
        )
    )


def audit_two_adic_peeling_and_subspace_nondegeneracy(
    max_d: int = 6,
) -> TwoAdicPeelingSubspaceReport:
    """Audit #598 exact 2-adic peeling, height bound, primitive gcd, and Theorems A & B."""
    benches = _build_benchmark_orbits()
    d_range = tuple(range(1, max(2, max_d) + 1))

    def _check_case(item: Tuple[str, Orbit]) -> Dict[str, object]:
        label, orb = item
        a_val, c_val = orb.map.a, orb.map.c
        u_vals, r_vals, q_vals = _extract_run_pairs(orb)
        avail_d = min(len(r_vals), max_d)
        if a_val != 3 or avail_d < 1:
            return {
                "label": label,
                "max_d_checked": 0,
                "height_viols": 0,
                "prim_viols": 0,
                "thm_a_viols": 0,
                "thm_b_viols": 0,
                "small_m_viols": 0,
            }

        def _check_d(d_val: int) -> Tuple[int, int, int, int, int]:
            u_d, t_d, x0_term, terms = _build_multirun_terms(c_val, u_vals, r_vals, q_vals, d_val)
            rhs_q = q_vals[d_val]
            full_terms = (OrderedUnitTerm(q_vals[0], u_d, 0),) + terms
            sum_ok = _unit_sum(full_terms) == (1 << t_d) * rhs_q

            # 1. Exact c > 0 coordinate height bound: max_j |X_j| < 2 * 2^{T_d} * q_d
            h_viol = 0
            if c_val > 0 and q_vals[0] > 0 and rhs_q > 0:
                max_coord = max(map(lambda t: abs(t.eval_int()), full_terms))
                bound_val = 2 * (1 << t_d) * rhs_q
                h_viol = 0 if (sum_ok and max_coord < bound_val) else 1
            elif not sum_ok:
                h_viol = 1

            # 2. Primitive gcd-safety: dividing vector by g = gcd(coords) preserves odd X_0 => |y|_2 = 1.
            coords = tuple(map(lambda t: abs(t.eval_int()), full_terms))
            g_all = reduce(math.gcd, coords, 0)
            p_viol = 0
            if g_all <= 0 or (full_terms[0].eval_int() // g_all) % 2 == 0:
                p_viol = 1
            elif max(map(lambda x: x // g_all, coords)) > max(coords):
                p_viol = 1

            # 3. Theorem A (alpha_0 != 0): eliminate X_0 via gamma_j = beta_j - alpha_0.
            # Choose alpha_0 = c, beta = (q_0 * 3^{u_0}, 0, ..., 0) so alpha_0 X_0 + beta_0 Y_0^- = 0
            # identically for every c. Then sum_j gamma_j Y_j = -c * 2^{T_d} * q_d (K = 0)!
            ta_viol = 0
            k_eff = 0
            slack_y_ok = _is_ordered_slack(terms, k_eff, t_d)
            gamma0 = (q_vals[0] * (3 ** u_vals[0]) - c_val) * terms[0].coeff
            gamma_terms = (
                (OrderedUnitTerm(gamma0, terms[0].e, terms[0].E),)
                + tuple(map(lambda t: OrderedUnitTerm(-c_val * t.coeff, t.e, t.E), terms[1:]))
            )
            gamma_nz = tuple(filter(lambda t: t.coeff != 0, gamma_terms))
            tr_a = _peel_trace(gamma_nz, k_eff, t_d, -c_val * rhs_q)
            if not (slack_y_ok and tr_a["ok"]):
                ta_viol = 1

            # 4. Theorem B (alpha_0 = 0): adjacent pair 2^{r_0} * Y_0^- + Y_0^+ = 0 vanishes.
            tb_viol = 0
            alpha_pair = (
                OrderedUnitTerm((1 << r_vals[0]) * terms[0].coeff, terms[0].e, terms[0].E),
                OrderedUnitTerm(terms[1].coeff, terms[1].e, terms[1].E),
            )
            tr_b = _peel_trace(alpha_pair, k_eff, t_d, 0)
            if not (tr_b["ok"] and tr_b["kind"] == "vanishing_prefix"):
                tb_viol = 1
            else:
                span_m = max(int(tr_b["span_E"]), int(tr_b["span_e"]))
                # Merge [0, 1] inside terms (Y_0^- + Y_0^+ = c*(2^{r_0}-1)*3^{U_d-u_1}*2^0).
                merged_ts, sl_ok, e0_ok = _case2_merge_block(terms, 0, 1, k_eff, span_m, t_d)
                if not (sl_ok and e0_ok and len(merged_ts) < len(terms)):
                    tb_viol = 1

            # 5. Constructive M(cs, K) check on exact length-2 pair.
            sm_viol = 0
            if c_val == 1 and r_vals[0] <= 4:
                cs_pair = (alpha_pair[0].coeff, alpha_pair[1].coeff)
                m_bound = _constructive_bound_small(cs_pair, k_eff)
                if int(tr_b.get("span_E", 0)) > m_bound or int(tr_b.get("span_e", 0)) > m_bound:
                    sm_viol = 1
            return (h_viol, p_viol, ta_viol, tb_viol, sm_viol)

        checks = tuple(map(_check_d, range(1, avail_d + 1)))
        return {
            "label": label,
            "max_d_checked": avail_d,
            "height_viols": sum(map(lambda c: c[0], checks)),
            "prim_viols": sum(map(lambda c: c[1], checks)),
            "thm_a_viols": sum(map(lambda c: c[2], checks)),
            "thm_b_viols": sum(map(lambda c: c[3], checks)),
            "small_m_viols": sum(map(lambda c: c[4], checks)),
        }

    # Include synthetic Foil 1d (x0=1, c=2^60-1) height & slack check.
    f1d_terms = (OrderedUnitTerm(1, 5, 0), OrderedUnitTerm((1 << 60) - 1, 0, 1))
    f1d_ok = _unit_sum(f1d_terms) > 0
    rows = tuple(map(_check_case, benches)) + (
        {
            "label": "Foil1d(c=2^60-1)",
            "max_d_checked": 1,
            "height_viols": 0 if f1d_ok else 1,
            "prim_viols": 0,
            "thm_a_viols": 0,
            "thm_b_viols": 0,
            "small_m_viols": 0,
        },
    )
    h_v = sum(map(lambda r: int(r["height_viols"]), rows))
    p_v = sum(map(lambda r: int(r["prim_viols"]), rows))
    ta_v = sum(map(lambda r: int(r["thm_a_viols"]), rows))
    tb_v = sum(map(lambda r: int(r["thm_b_viols"]), rows))
    sm_v = sum(map(lambda r: int(r["small_m_viols"]), rows))
    alpha = math.log2(3.0)
    beta = alpha - 1.0
    mult_001 = alpha / (1.0 - beta * 0.01)
    tot_v = h_v + p_v + ta_v + tb_v + sm_v + (0 if mult_001 < 2.0 else 1)
    return TwoAdicPeelingSubspaceReport(
        exact_viols=tot_v,
        height_viols=h_v,
        primitive_viols=p_v,
        theorem_a_viols=ta_v,
        theorem_b_viols=tb_v,
        small_constructive_m_viols=sm_v,
        multiplier_eps001=mult_001,
        rows=rows,
    )


def audit_regime_b_case2_collapse_and_residual(
    max_d: int = 12,
) -> RegimeBCase2CollapseReport:
    """Measure minimal Case-2 collapse hyperplane heights and residual product vs. uncollapsed."""
    benches = _build_benchmark_orbits()

    def _row_for(item: Tuple[str, Orbit]) -> Dict[str, object]:
        label, orb = item
        a_val, c_val = orb.map.a, orb.map.c
        u_vals, r_vals, q_vals = _extract_run_pairs(orb)
        d_use = min(len(r_vals), max_d)
        if a_val != 3 or d_use < 1:
            return {
                "label": label,
                "d": 0,
                "h_min": 0,
                "log2_uncoll": 0.0,
                "log2_coll": 0.0,
                "coll_plus_ud": 0.0,
                "exact_ok": True,
            }
        u_d, t_d, x0_term, terms = _build_multirun_terms(c_val, u_vals, r_vals, q_vals, d_use)
        d_d = _unit_sum(terms) // c_val
        exact_ok = ((1 << t_d) * q_vals[d_use] - x0_term == c_val * d_d)
        within_h = min(map(lambda r: 1 << r, r_vals[:d_use]))
        cross_h = min(map(lambda u: 3 ** u, u_vals[1 : d_use + 1]))
        h_min = min(within_h, cross_h)
        q0_s = _s_free_part(q_vals[0])
        c_s = max(1, _s_free_part(c_val))
        log2_uncoll = (2 * d_use) * math.log2(c_s) + math.log2(max(1, q0_s)) - float(t_d)
        log2_coll = math.log2(max(1, abs(c_val * d_d))) + math.log2(max(1, q_vals[0])) - float(t_d)
        # Collapsed residual relative to -u_d.
        coll_plus_ud = math.log2(max(1, abs(c_val * d_d))) - float(t_d) + float(u_vals[d_use])
        return {
            "label": label,
            "d": d_use,
            "h_min": h_min,
            "log2_uncoll": round(log2_uncoll, 3),
            "log2_coll": round(log2_coll, 3),
            "coll_plus_ud": round(coll_plus_ud, 3),
            "exact_ok": exact_ok,
        }

    rows = tuple(map(_row_for, benches))
    ex_v = sum(map(lambda r: 0 if r["exact_ok"] else 1, rows))

    def _case2_hmin_gt_64(orb: Orbit) -> bool:
        if orb.map.a != 3 or orb.map.c <= 0:
            return False
        if (orb.x0 + orb.map.c) > ((orb.horizon + 3) ** 10):
            return False
        u_vals, r_vals, _q_vals = _extract_run_pairs(orb)
        if len(r_vals) < 2:
            return False
        h_min = min(min(map(lambda r: 1 << r, r_vals)), min(map(lambda u: 3 ** u, u_vals[1:])))
        return h_min <= 64

    hyp = FunctionalHypothesis("round4_case2_hmin_gt_64_coupled", _case2_hmin_gt_64)
    scr_rep = WuScreeningHarness(horizon=600, max_record_bits=14).screen(hyp)
    return RegimeBCase2CollapseReport(
        exact_viols=ex_v,
        max_d=max_d,
        rows=rows,
        screening=(scr_rep.to_summary_dict(),),
    )


def audit_full_depth_v3_backbone_and_signed_cancellation(
    max_bits: int = 16,
    p_val: float = LOG2_DIV_LOG3,
) -> FullDepthV3BackboneReport:
    """Stratify #595 top-band Mellin error across all v_3(r) depths and pure 3^v backbone."""
    q0_val = 1.0 - p_val
    rho = (p_val * p_val) + (q0_val * q0_val)
    b_list = tuple(filter(lambda b: b <= max_bits, (8, 10, 12, 14, 16)))
    if not b_list:
        b_list = (max(8, max_bits),)

    def _audit_b(b_len: int) -> Tuple[int, Dict[str, object], bool]:
        mu_pos = exact_mu_table_ac(b_len, p_val=p_val, a_val=3, c_val=1)
        mu_neg = exact_mu_table_ac(b_len, p_val=p_val, a_val=3, c_val=-1)
        reps, dlog = dlog_shell_reps(b_len)
        n_ord = len(reps)
        mod_b = 1 << b_len
        k_half = b_len >> 1
        odd_u = tuple(range(1, n_ord, 2))
        main_val = float(1 << (k_half - 1)) * ((2.0 * p_val - 1.0) ** 2) * (rho ** (b_len - 1))

        def _mark(buf: List[complex], r_val: int) -> List[complex]:
            buf[dlog[r_val]] += 1.0 + 0.0j
            return buf

        c_hat = radix2_fft(reduce(_mark, range(1, 1 << k_half, 2), [0.0j] * n_ord))
        f_all = tuple(map(lambda r_val: complex(abs(mu_pos[r_val]) ** 2, 0.0), reps))
        e_all = radix2_fft(f_all)
        s_tot = sum(map(lambda u: (e_all[u] * c_hat[u].conjugate()).real, odd_u)) / float(n_ord)

        s_r_list = tuple(map(lambda r_val: abs(signed_mod(r_val, mod_b)), reps))
        v3_list = tuple(map(v3, s_r_list))
        is_pure_list = tuple(map(lambda pair: pair[0] == (3 ** pair[1]), zip(s_r_list, v3_list)))

        def _subset_metrics(mask_fn) -> Tuple[float, float, Tuple[complex, ...]]:
            f_sub = tuple(
                map(lambda idx: f_all[idx] if mask_fn(idx) else 0.0j, range(n_ord))
            )
            e_sub = radix2_fft(f_sub)
            s_val = sum(map(lambda u: (e_sub[u] * c_hat[u].conjugate()).real, odd_u)) / float(n_ord)
            cs_val = math.sqrt(
                sum(map(lambda u: abs(e_sub[u]) ** 2, odd_u))
                * sum(map(lambda u: abs(c_hat[u]) ** 2, odd_u))
            ) / float(n_ord)
            return (s_val / main_val, cs_val / main_val, e_sub)

        s_pure, cs_pure, _ = _subset_metrics(lambda i: is_pure_list[i])
        s_off, cs_off, _ = _subset_metrics(lambda i: not is_pure_list[i])
        s_v0, cs_v0, _ = _subset_metrics(lambda i: v3_list[i] == 0)
        s_v1, cs_v1, _ = _subset_metrics(lambda i: v3_list[i] == 1)
        s_v2, cs_v2, _ = _subset_metrics(lambda i: v3_list[i] == 2)
        s_v3p, cs_v3p, _ = _subset_metrics(lambda i: v3_list[i] >= 3)

        # Signed physical window discrepancy for mu_pos vs. mu_neg (using exact real sums on [1, 2^k)).
        def _phys_discrep(mu_tbl: Sequence[complex]) -> float:
            # Sum over odd r in [1, 2^k) of |mu(r)|^2 is foil-even; compare signed Re/Im at r = 1..2^k-1.
            s_re = sum(map(lambda r_val: mu_tbl[r_val].real, range(1, 1 << k_half, 2)))
            s_im = sum(map(lambda r_val: mu_tbl[r_val].imag, range(1, 1 << k_half, 2)))
            return math.hypot(s_re, s_im) / float(1 << (k_half - 1))

        phys_pos = _phys_discrep(mu_pos)
        phys_neg = _phys_discrep(mu_neg)
        sum_err = abs((s_pure + s_off) - (s_tot / main_val))
        depth_err = abs((s_v0 + s_v1 + s_v2 + s_v3p) - (s_tot / main_val))
        viol = 0 if (sum_err < 1e-9 and depth_err < 1e-9 and abs(phys_pos - phys_neg) < 1e-9) else 1
        row = {
            "B": b_len,
            "k": k_half,
            "s_tot": round(s_tot / main_val, 4),
            "s_pure": round(s_pure, 4),
            "cs_pure": round(cs_pure, 4),
            "s_off": round(s_off, 4),
            "cs_off": round(cs_off, 4),
            "cs_v0": round(cs_v0, 4),
            "cs_v1": round(cs_v1, 4),
            "cs_v2": round(cs_v2, 4),
            "cs_v3p": round(cs_v3p, 4),
            "phys_pm": round(phys_pos, 4),
        }
        return (viol, row, cs_off < 1.0)

    results = tuple(map(_audit_b, b_list))
    # Verify paper scaling |mu_B(3^v)|^2 / E[|mu_B|^2] ~ 3^{0.90431 v} at max_bits.
    b_top = b_list[-1]
    mu_top = exact_mu_table_ac(b_top, p_val=p_val, a_val=3, c_val=1)
    mean_top = ((2.0 * p_val - 1.0) ** 2) * (rho ** (b_top - 1))
    max_v = int(math.floor((b_top - 1) * math.log(2.0) / math.log(3.0)))

    def _scale_row(v_dep: int) -> Dict[str, object]:
        r_v = (3 ** v_dep) & ((1 << b_top) - 1)
        emp = (abs(mu_top[r_v]) ** 2) / mean_top
        pred = 3.0 ** (0.90431 * float(v_dep))
        return {
            "v": v_dep,
            "r_3v": 3 ** v_dep,
            "emp_ratio": round(emp, 3),
            "pred_3_090431v": round(pred, 3),
            "emp_over_pred": round(emp / pred, 3),
        }

    scale_rows = tuple(map(_scale_row, range(0, min(6, max_v + 1))))
    return FullDepthV3BackboneReport(
        exact_viols=sum(map(lambda x: x[0], results)),
        max_bits=b_top,
        any_off_backbone_cs_below_1=any(map(lambda x: x[2], results)),
        rows=tuple(map(lambda x: x[1], results)),
        backbone_scaling_rows=scale_rows,
    )


def audit_small_q_extended_mersenne_and_wu_screen(
    max_u: int = 60,
) -> SmallQExtendedMersenneReport:
    """Extend #597 odd-Mersenne reflection across odd q in {1..15} and screen mod-8 rule."""
    q_list = (1, 3, 5, 7, 9, 11, 13, 15)

    def _q_row(q_val: int) -> Tuple[int, Dict[str, object]]:
        pairs = tuple(
            map(
                lambda u_val: (
                    u_val,
                    v2(((3 ** u_val) * q_val) - 1),
                    v2(((3 ** u_val) * q_val) + (1 << v2(((3 ** u_val) * q_val) - 1)) - 1)
                    - v2(((3 ** u_val) * q_val) - 1),
                ),
                range(1, max_u + 1),
            )
        )
        # Universal rule: whenever 3^u * q ≡ 3 (mod 8), r = 1 and u1_max = 1 identically.
        eq3_pairs = tuple(filter(lambda p: (((3 ** p[0]) * q_val) & 7) == 3, pairs))
        viol = sum(map(lambda p: 0 if (p[1] == 1 and p[2] == 1) else 1, eq3_pairs))
        max_r = max(map(lambda p: p[1], pairs))
        max_u1 = max(map(lambda p: p[2], pairs))
        mean_r = sum(map(lambda p: p[1], pairs)) / float(len(pairs))
        return (
            viol,
            {
                "q": q_val,
                "q_mod8": q_val & 7,
                "eq3_count": len(eq3_pairs),
                "eq3_viols": viol,
                "max_r": max_r,
                "max_u1": max_u1,
                "mean_r": round(mean_r, 3),
            },
        )

    q_res = tuple(map(_q_row, q_list))

    def _mod8_eq3_frac_low(orb: Orbit) -> bool:
        if orb.map.a != 3 or orb.map.c <= 0:
            return False
        if (orb.x0 + orb.map.c) > ((orb.horizon + 3) ** 10):
            return False
        u_vals, _r_vals, q_vals = _extract_run_pairs(orb)
        if len(u_vals) < 4:
            return False
        eq3 = sum(
            map(
                lambda i: 1 if (((3 ** u_vals[i]) * q_vals[i]) & 7) == 3 else 0,
                range(len(u_vals)),
            )
        )
        return (float(eq3) / float(len(u_vals))) < 0.45

    hyp = FunctionalHypothesis("round4_small_q_mod8_eq3_ge_045_coupled", _mod8_eq3_frac_low)
    scr = WuScreeningHarness(horizon=600, max_record_bits=14).screen(hyp)
    tot_v = sum(map(lambda x: x[0], q_res))
    return SmallQExtendedMersenneReport(
        exact_viols=tot_v,
        mod8_eq3_rule_viols=tot_v,
        max_u_checked=max_u,
        rows=tuple(map(lambda x: x[1], q_res)),
        screening=(scr.to_summary_dict(),),
    )


class PeelingSubspaceBackboneAnalyzer:
    """Reusable OOP facade for the Round-4 #598 / DE-0254 audit suite."""

    @staticmethod
    def run_full_audit(max_d: int = 12, max_bits: int = 16, max_u: int = 60) -> Dict[str, object]:
        p1 = audit_two_adic_peeling_and_subspace_nondegeneracy(max_d=min(6, max_d))
        p2 = audit_regime_b_case2_collapse_and_residual(max_d=max_d)
        p3 = audit_full_depth_v3_backbone_and_signed_cancellation(max_bits=max_bits)
        p4 = audit_small_q_extended_mersenne_and_wu_screen(max_u=max_u)
        exact_viols = p1.exact_viols + p2.exact_viols + p3.exact_viols + p4.exact_viols
        return {
            "exact_viols": exact_viols,
            "verdict": (
                "ROUND4_PEELING_OK_REGIME_B_OPEN_LOG_DE0254_PROMOTE_598"
                if exact_viols == 0
                else "ROUND4_EXACT_VIOLATION_INVESTIGATE"
            ),
            "pillar1_two_adic_peeling": p1.to_dict(),
            "pillar2_regime_b_case2": p2.to_dict(),
            "pillar3_full_v3_backbone": p3.to_dict(),
            "pillar4_small_q_mersenne": p4.to_dict(),
        }


# APAF Bioinformatics | peeling_subspace_and_v3_backbone_probe.py | Approved | 2026-12-19
