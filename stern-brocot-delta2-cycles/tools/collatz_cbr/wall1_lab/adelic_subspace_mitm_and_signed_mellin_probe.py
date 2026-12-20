"""Reusable Wall 1 Round-3 probe: multi-run (2d+1) S-adic product & Mersenne reflection,
#596 aperiodic disjoint partition & local-time conservation, exact past-future MITM lock,
and multi-depth v_3(r) signed peeling on #595's top Mellin conductor band."""

from __future__ import annotations

import cmath
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain, groupby, product, starmap
import math
import operator
import random
from typing import Dict, Sequence, Tuple

from .baby_a_ordered_sunit_probe import exact_det_int_fallback
from .fourier_2adic import exact_mu_table_ac
from .domain_base import word_c_from_bits as _word_c_from_bits
from .post598_algebra_primitives import (
    orbit_parity_bits as _orbit_bits,
    s_free_cofactor as _s_free_part,
)
from .grid2d import LOG2_DIV_LOG3, v2, v3, word_c_from_mask
from .models import Orbit, ShortcutMap
from .wu_hypothesis_harness import FunctionalHypothesis, WuScreeningHarness


def _extract_run_pairs_from_orbit(
    orb: Orbit,
) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]:
    """Extract aligned `(u_vals, r_vals, q_vals)` starting at the first odd run `[H_0, S_0)`.

    Returns `len(q_vals) = d + 1`, `len(u_vals) = d + 1`, `len(r_vals) = d` such that
    `2^{r_i + u_{i+1}} * q_{i+1} - 3^{u_i} * q_i = c * (2^{r_i} - 1)` for every `0 <= i < d`.
    """
    bits = _orbit_bits(orb)
    states = tuple(orb.states)
    c_val = orb.map.c
    groups = tuple(map(lambda kg: (kg[0], len(tuple(kg[1]))), groupby(bits)))
    starts = tuple(accumulate(map(lambda g: g[1], groups), initial=0))[:-1]
    runs = tuple(map(lambda pair: (pair[1][0], pair[0], pair[1][1]), zip(starts, groups)))
    first_odd_idx = next((idx for idx, r in enumerate(runs) if r[0] == 1), len(runs))
    tail_runs = runs[first_odd_idx:]
    if len(tail_runs) < 3:
        return ((), (), ())
    # Trim trailing zero-run so we end on an odd run.
    trimmed = tail_runs if tail_runs[-1][0] == 1 else tail_runs[:-1]
    if len(trimmed) < 3:
        return ((), (), ())
    odd_runs = trimmed[0::2]
    zero_runs = trimmed[1::2]
    u_vals = tuple(map(lambda r: r[2], odd_runs))
    r_vals = tuple(map(lambda r: r[2], zero_runs))

    def _q_at(run: Tuple[int, int, int]) -> int:
        _bv, h_start, u_len = run
        val = states[h_start] + c_val
        return val >> u_len

    q_vals = tuple(map(_q_at, odd_runs))
    return (u_vals, r_vals, q_vals)


def _sparse_top_sv_ratio(
    edges: Tuple[Tuple[int, int], ...],
    n_left: int,
    n_right: int,
    iters: int = 18,
) -> float:
    """Estimate `sigma_1 / sqrt(nnz)` of binary bipartite matrix `M` via loop-free power iteration."""
    if not edges or n_left == 0 or n_right == 0:
        return 0.0
    v_init = tuple(map(lambda j: 1.0 / math.sqrt(float(n_right)), range(n_right)))

    def _step(v_vec: Tuple[float, ...], _k: int) -> Tuple[float, ...]:
        u_acc = Counter()
        _ = tuple(map(lambda e: u_acc.__setitem__(e[0], u_acc[e[0]] + v_vec[e[1]]), edges))
        u_norm = math.sqrt(sum(map(lambda x: x * x, u_acc.values())))
        if u_norm < 1e-15:
            return v_vec
        u_unit = dict(map(lambda kv: (kv[0], kv[1] / u_norm), u_acc.items()))
        w_acc = Counter()
        _ = tuple(map(lambda e: w_acc.__setitem__(e[1], w_acc[e[1]] + u_unit.get(e[0], 0.0)), edges))
        w_norm = math.sqrt(sum(map(lambda x: x * x, w_acc.values())))
        if w_norm < 1e-15:
            return v_vec
        return tuple(map(lambda j: w_acc.get(j, 0.0) / w_norm, range(n_right)))

    v_fin = reduce(_step, range(iters), v_init)
    u_fin = Counter()
    _ = tuple(map(lambda e: u_fin.__setitem__(e[0], u_fin[e[0]] + v_fin[e[1]]), edges))
    sigma1 = math.sqrt(sum(map(lambda x: x * x, u_fin.values())))
    return sigma1 / math.sqrt(float(len(edges)))


@dataclass(frozen=True)
class MultiRunAdelicSubspaceReport:
    """Report for Pillar 1: exact (2d+1) S-adic product, odd-Mersenne reflection, & Subspace crossing."""

    exact_viols: int
    mersenne_viols: int
    even_u_max_ratio: float
    growth_base_584: float
    growth_base_n3_eps0: float
    growth_base_n3_eps01: float
    rows: Tuple[Dict[str, object], ...]
    wu_screen_summary: Dict[str, object]

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self.exact_viols,
            "mersenne_viols": self.mersenne_viols,
            "even_u_max_ratio": self.even_u_max_ratio,
            "growth_base_584": self.growth_base_584,
            "growth_base_n3_eps0": self.growth_base_n3_eps0,
            "growth_base_n3_eps01": self.growth_base_n3_eps01,
            "rows": self.rows,
            "wu_screen_summary": self.wu_screen_summary,
        }


@dataclass(frozen=True)
class AperiodicPartitionSumProductReport:
    """Report for Pillar 2: disjoint orbit partition, local-time law, sum-product, & Hankel det."""

    exact_viols: int
    rows: Tuple[Dict[str, object], ...]
    hankel_rows: Tuple[Dict[str, object], ...]
    wu_screen_summary: Dict[str, object]

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self.exact_viols,
            "rows": self.rows,
            "hankel_rows": self.hankel_rows,
            "wu_screen_summary": self.wu_screen_summary,
        }


@dataclass(frozen=True)
class PastFutureMitmCollisionReport:
    """Report for Pillar 3: exact past-future MITM integer lock & midpoint collision spectrum."""

    exact_viols: int
    lock_rows: Tuple[Dict[str, object], ...]
    collision_rows: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self.exact_viols,
            "lock_rows": self.lock_rows,
            "collision_rows": self.collision_rows,
        }


@dataclass(frozen=True)
class SignedV3PeelingTopMellinReport:
    """Report for Pillar 4: multi-depth v_3(r) signed peeling on #595's top Mellin conductor band."""

    max_bits: int
    exact_viols: int
    best_cs_total_over_main: float
    any_peeled_cs_below_1: bool
    rows: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "max_bits": self.max_bits,
            "exact_viols": self.exact_viols,
            "best_cs_total_over_main": self.best_cs_total_over_main,
            "any_peeled_cs_below_1": self.any_peeled_cs_below_1,
            "rows": self.rows,
        }


def audit_multirun_adelic_product_and_mersenne_reflection(
    max_d: int = 10,
) -> MultiRunAdelicSubspaceReport:
    """Verify exact (2d+1) S-adic product, odd-Mersenne reflection, & d=1..10 crossing depths."""
    # 1. Odd-Mersenne reflection for u_0 in (1, 3, ..., 199).
    def _check_odd_m(u_val: int) -> int:
        r_val = v2((3 ** u_val) - 1)
        u_next = v2((3 ** u_val) + 1) - 1
        return 0 if (r_val == 1 and u_next == 1) else 1

    mersenne_viols = sum(map(_check_odd_m, range(1, 200, 2)))

    # 2. Even-u_0 Yu-regime growth u_1 / u_0 for u_0 in (2, 4, ..., 200).
    def _even_ratio(u_val: int) -> float:
        r_val = v2((3 ** u_val) - 1)
        # Note: for even u_0, 2^{r_0} | (3^{u_0} - 1) => 3^{u_0} + 1 = 2 (mod 4) => u_next = 0?
        # Here track v_2(3^{u_0} - 1) / u_0 (the zero-run drop ratio).
        return float(r_val) / float(u_val)

    even_u_max_ratio = round(max(map(_even_ratio, range(2, 202, 2))), 5)

    alpha = math.log(3.0) / math.log(2.0)
    beta = alpha - 1.0
    g_eps0 = math.sqrt(alpha)
    be = beta * 0.01
    g_eps01 = 0.5 * (be + math.sqrt(be * be + 4.0 * alpha))

    cases: Tuple[Tuple[str, int, int, int, int], ...] = (
        ("3x+1@27", 3, 1, 27, 58),
        ("3x+1@703", 3, 1, 703, 80),
        ("3x+1@10087", 3, 1, 10087, 104),
        ("3x+1@35655", 3, 1, 35655, 134),
        ("3x+5@123", 3, 5, 123, 120),
        ("3x+13@19", 3, 13, 19, 120),
        ("3x-1@5", 3, -1, 5, 60),
        ("Foil1d@L60", 3, (1 << 60) - 1, 1, 60),
    )

    def _audit_case(spec: Tuple[str, int, int, int, int]) -> Tuple[int, Dict[str, object]]:
        label, a_v, c_v, x0, l_val = spec
        orb = ShortcutMap(a_v, c_v).orbit(x0, l_val)
        u_vals, r_vals, q_vals = _extract_run_pairs_from_orbit(orb)
        d_avail = min(max_d, len(r_vals))
        if d_avail < 1:
            return (0, {"label": label, "d_avail": 0, "exact_viols": 0})

        u_pref = tuple(accumulate(u_vals[:d_avail], initial=0))
        t_pref = tuple(accumulate(map(lambda i: r_vals[i] + u_vals[i + 1], range(d_avail)), initial=0))

        def _check_d(d_val: int) -> Tuple[int, float, float, float]:
            u_d = u_pref[d_val]
            t_d = t_pref[d_val]
            lhs = (1 << t_d) * q_vals[d_val] - (3 ** u_d) * q_vals[0]
            rhs_terms = tuple(
                map(
                    lambda i: c_v * (3 ** (u_d - u_pref[i + 1])) * (1 << t_pref[i]) * ((1 << r_vals[i]) - 1),
                    range(d_val),
                )
            )
            id_ok = (lhs == sum(rhs_terms))
            # Exact S-adic product over {inf, 2, 3} for the (2d+1) coordinates:
            pi_exact_log2 = (
                2.0 * float(d_val) * math.log2(float(max(1, _s_free_part(c_v))))
                + math.log2(float(max(1, _s_free_part(q_vals[0]))))
                - float(t_d)
            )
            pi_bound_log2 = (
                2.0 * float(d_val) * math.log2(float(max(1, abs(c_v))))
                + math.log2(float(max(1, abs(q_vals[0]))))
                - float(t_d)
            )
            h_val = max(abs((1 << t_d) * q_vals[d_val]), abs((3 ** u_d) * q_vals[0]))
            log_h = math.log2(float(max(2, h_val)))
            # Compare against exact S-adic product identity directly on coordinates:
            c_sf = _s_free_part(c_v)
            q0_sf = _s_free_part(q_vals[0])
            prod_sf = (
                _s_free_part((3 ** u_d) * q_vals[0])
                * ((_s_free_part(c_v) * _s_free_part(c_v)) ** d_val)
                == (q0_sf * (c_sf ** (2 * d_val)))
            )
            viol = 0 if (id_ok and prod_sf and pi_exact_log2 <= pi_bound_log2 + 1e-12) else 1
            return (viol, pi_exact_log2, pi_bound_log2, pi_exact_log2 / log_h)

        d_res = tuple(map(_check_d, range(1, d_avail + 1)))
        viols = sum(map(lambda t: t[0], d_res))
        d_cross = next((i + 1 for i, t in enumerate(d_res) if t[3] < -0.05), -1)
        last = d_res[-1]
        # Bounded-run word count proxy 2^{0.95 * 4.15 * d} vs Evertse-Schlickewei 2^{d^2}.
        es_log2_ratio = (0.95 * 4.15 * float(d_avail)) / float(max(1, d_avail * d_avail))
        return (
            viols,
            {
                "label": label,
                "d_avail": d_avail,
                "d_cross_005": d_cross,
                "log2_pi_exact_d": round(last[1], 3),
                "log2_pi_bound_d": round(last[2], 3),
                "log2_pi_over_logH": round(last[3], 4),
                "word_vs_es_log2": round(es_log2_ratio, 3),
                "exact_viols": viols,
            },
        )

    out = tuple(map(_audit_case, cases))
    exact_viols = sum(map(lambda x: x[0], out))
    rows = tuple(map(lambda x: x[1], out))

    # Screen coupled d=1 Subspace deficit hypothesis against WuScreeningHarness.
    def _d1_deficit_pred(orb: Orbit) -> bool:
        if orb.map.a != 3 or orb.map.c <= 0 or (orb.x0 + orb.map.c) > (orb.horizon ** 10):
            return False
        u_vals, r_vals, q_vals = _extract_run_pairs_from_orbit(orb)
        if not r_vals:
            return False

        def _viol(i: int) -> bool:
            q_i = max(1, abs(q_vals[i]))
            q_next = max(1, abs(q_vals[i + 1]))
            a_next = float(r_vals[i] + u_vals[i + 1]) + math.log2(float(q_next))
            return float(r_vals[i] + u_vals[i + 1]) > math.log2(float(q_i)) + 0.05 * a_next

        return all(map(lambda i: not _viol(i), range(len(r_vals))))

    hyp = FunctionalHypothesis("round3_adelic_d1_subspace_deficit_coupled", _d1_deficit_pred)
    scr = WuScreeningHarness(horizon=600, max_record_bits=14).screen(hyp)

    return MultiRunAdelicSubspaceReport(
        exact_viols=exact_viols,
        mersenne_viols=mersenne_viols,
        even_u_max_ratio=even_u_max_ratio,
        growth_base_584=round(alpha, 5),
        growth_base_n3_eps0=round(g_eps0, 5),
        growth_base_n3_eps01=round(g_eps01, 5),
        rows=rows,
        wu_screen_summary=scr.to_summary_dict(),
    )


def audit_aperiodic_partition_local_time_and_sum_product() -> AperiodicPartitionSumProductReport:
    """Verify exact #596 disjoint orbit partition, linear balance, local-time, z=2/3 & z=2 laws,
    plus single-orbit sum-product energies and exact integer Kronecker-Hankel determinants."""
    cases: Tuple[Tuple[str, int, int, int, int], ...] = (
        ("3x+1@27", 3, 1, 27, 58),
        ("3x+1@703", 3, 1, 703, 60),
        ("3x+1@10087", 3, 1, 10087, 60),
        ("3x+1@35655", 3, 1, 35655, 60),
        ("3x+5@123", 3, 5, 123, 60),
        ("5x+1@7", 5, 1, 7, 60),
    )

    def _audit_one(spec: Tuple[str, int, int, int, int]) -> Tuple[int, Dict[str, object]]:
        label, a_v, c_v, x0, l_val = spec
        orb = ShortcutMap(a_v, c_v).orbit(x0, l_val)
        states = tuple(orb.states)
        bits = _orbit_bits(orb)
        is_aper = len(set(states)) == len(states)
        viols = 0
        if a_v == 3 and c_v == 1:
            odd_ts = tuple(filter(lambda t: bits[t] == 1, range(l_val)))
            even_ts = tuple(filter(lambda t: bits[t] == 0, range(l_val)))
            img_odd = frozenset(map(lambda t: 3 * states[t] + 1, odd_ts))
            img_even = frozenset(map(lambda t: states[t], even_ts))
            img_next = frozenset(map(lambda t: 2 * states[t], range(1, l_val + 1)))
            if is_aper and not (img_odd.isdisjoint(img_even) and (img_odd | img_even) == img_next):
                viols += 1
            # Exact linear balance: sum_{odd} x_t - sum_{even} x_t = 2 x_L - 2 x_0 - m_L.
            m_l = sum(bits)
            bal_lhs = sum(map(lambda t: states[t], odd_ts)) - sum(map(lambda t: states[t], even_ts))
            bal_rhs = 2 * states[l_val] - 2 * states[0] - m_l
            if bal_lhs != bal_rhs:
                viols += 1
            # Exact level-crossing local-time law across 5 quantile thresholds.
            ms = (x0, x0 * 2, states[l_val // 2], max(states) // 2, states[l_val])

            def _lt_viol(m_thr: int) -> int:
                n_odd = sum(map(lambda t: 1 if (states[t] <= m_thr < (3 * states[t] + 1) // 2) else 0, odd_ts))
                n_even = sum(map(lambda t: 1 if ((states[t] // 2) <= m_thr < states[t]) else 0, even_ts))
                rhs = (1 if m_thr < states[l_val] else 0) - (1 if m_thr < states[0] else 0)
                return 0 if (n_odd - n_even == rhs) else 1

            viols += sum(map(_lt_viol, ms))
            # Exact z = 2/3 identity: 2 X_0(2/3) - W(2/3) = 3 x_0 - 3 (2/3)^L x_L.
            f23 = Fraction(2, 3)
            p23 = tuple(accumulate((f23,) * l_val, operator.mul, initial=Fraction(1)))
            x0_23 = sum(map(lambda t: Fraction(states[t]) * p23[t], even_ts))
            w_23 = sum(map(lambda t: Fraction(bits[t]) * p23[t], range(l_val)))
            if (2 * x0_23 - w_23) != (Fraction(3 * states[0]) - Fraction(3 * states[l_val]) * p23[l_val]):
                viols += 1
            # Exact z = 2 identity: 2^L x_L - x_0 = sum_{w_t=1} (2 x_t + 1) 2^t.
            rhs2 = sum(map(lambda t: (2 * states[t] + 1) << t, odd_ts))
            if ((states[l_val] << l_val) - states[0]) != rhs2:
                viols += 1

        # Sum-product doubling and additive/multiplicative energies on prefix A = states[:48].
        pref = tuple(set(states[: min(48, len(states))]))
        n_a = len(pref)
        sum_counts = Counter(starmap(operator.add, product(pref, pref)))
        prod_counts = Counter(starmap(operator.mul, product(pref, pref)))
        e_plus = sum(map(lambda v: v * v, sum_counts.values()))
        e_mul = sum(map(lambda v: v * v, prod_counts.values()))
        n3 = float(max(1, n_a ** 3))
        return (
            viols,
            {
                "label": label,
                "n_A": n_a,
                "aperiodic": is_aper,
                "add_dbl": round(float(len(sum_counts)) / float(max(1, n_a)), 2),
                "mul_dbl": round(float(len(prod_counts)) / float(max(1, n_a)), 2),
                "E_plus_n3": round(float(e_plus) / n3, 4),
                "E_mul_n3": round(float(e_mul) / n3, 4),
                "exact_viols": viols,
            },
        )

    out = tuple(map(_audit_one, cases))
    exact_viols = sum(map(lambda x: x[0], out))
    rows = tuple(map(lambda x: x[1], out))

    # Exact integer Kronecker-Hankel determinants det(w_{i+j}) for N in (4, 6, 8).
    rng = random.Random(20261219)
    rnd_bits = tuple(map(lambda _i: 1 if rng.random() < LOG2_DIV_LOG3 else 0, range(30)))
    h_cases: Tuple[Tuple[str, Tuple[int, ...]], ...] = (
        ("3x+1@27", _orbit_bits(ShortcutMap(3, 1).orbit(27, 20))),
        ("3x+1@35655", _orbit_bits(ShortcutMap(3, 1).orbit(35655, 20))),
        ("3x+5@123", _orbit_bits(ShortcutMap(3, 5).orbit(123, 20))),
        ("3x-1@5", _orbit_bits(ShortcutMap(3, -1).orbit(5, 20))),
        ("5x+1@7", _orbit_bits(ShortcutMap(5, 1).orbit(7, 20))),
        ("Foil1d", (1,) * 20),
        ("RandCramer", rnd_bits),
    )

    def _hankel_row(spec: Tuple[str, Tuple[int, ...]]) -> Dict[str, object]:
        lbl, bts = spec

        def _det_n(n_val: int) -> int:
            mat = tuple(map(lambda i: tuple(bts[i : i + n_val]), range(n_val)))
            return exact_det_int_fallback(mat)

        return {
            "label": lbl,
            "det4": _det_n(4),
            "det6": _det_n(6),
            "det8": _det_n(8),
            "det10": _det_n(10),
        }

    hankel_rows = tuple(map(_hankel_row, h_cases))

    # Screen coupled multiplicative-energy deficit predicate via WuScreeningHarness.
    def _e_mul_pred(orb: Orbit) -> bool:
        if orb.map.a != 3 or orb.map.c <= 0 or (orb.x0 + orb.map.c) > (orb.horizon ** 10):
            return False
        pref = tuple(set(orb.states[: min(24, len(orb.states))]))
        if len(pref) < 6:
            return False
        pc = Counter(starmap(operator.mul, product(pref, pref)))
        e_mul_norm = float(sum(map(lambda v: v * v, pc.values()))) / float(len(pref) ** 3)
        return e_mul_norm > 0.25

    hyp = FunctionalHypothesis("round3_sum_product_emul_gt_025_coupled", _e_mul_pred)
    scr = WuScreeningHarness(horizon=600, max_record_bits=14).screen(hyp)

    return AperiodicPartitionSumProductReport(
        exact_viols=exact_viols,
        rows=rows,
        hankel_rows=hankel_rows,
        wu_screen_summary=scr.to_summary_dict(),
    )


def audit_past_future_mitm_lock_and_collision_spectrum(
    mid_ls: Tuple[int, ...] = (10, 12, 14),
) -> PastFutureMitmCollisionReport:
    """Verify exact interior past-3-adic == future-2-adic MITM integer lock & collision spectrum."""
    lock_specs: Tuple[Tuple[str, int, int, int, int], ...] = (
        ("3x+1@27", 3, 1, 27, 58),
        ("3x+1@703", 3, 1, 703, 80),
        ("3x+1@10087", 3, 1, 10087, 104),
        ("3x+1@35655", 3, 1, 35655, 134),
        ("3x+5@123", 3, 5, 123, 120),
        ("3x+13@19", 3, 13, 19, 120),
        ("3x-1@5", 3, -1, 5, 60),
        ("5x+1@7", 5, 1, 7, 60),
        ("Foil1d@L60", 3, (1 << 60) - 1, 1, 60),
        ("Foil3@L60", 3, 1, (1 << 60) - 1, 60),
    )

    def _check_lock(spec: Tuple[str, int, int, int, int]) -> Tuple[int, Dict[str, object]]:
        label, a_v, c_v, x0, l_val = spec
        orb = ShortcutMap(a_v, c_v).orbit(x0, l_val)
        bits = _orbit_bits(orb)
        states = tuple(orb.states)
        m_pref = tuple(accumulate(bits, initial=0))
        m_tot = m_pref[l_val]

        def _one_t(t_val: int) -> Tuple[int, int]:
            x_t = states[t_val]
            m1 = m_pref[t_val]
            m2 = m_tot - m1
            mod3 = a_v ** m1
            mod2 = 1 << (l_val - t_val)
            locked = (0 <= x_t < mod3) and (0 <= x_t < mod2)
            if not locked:
                return (0, 0)
            c_past = _word_c_from_bits(bits[:t_val], a_val=a_v)
            c_fut = _word_c_from_bits(bits[t_val:], a_val=a_v)
            a3 = (pow(1 << t_val, -1, mod3) * (c_v * c_past)) % mod3
            b2 = (-pow(a_v ** m2, -1, mod2) * (c_v * c_fut)) % mod2
            ok = (a3 == x_t) and (b2 == x_t)
            return (1, 0 if ok else 1)

        res = tuple(map(_one_t, range(1, l_val)))
        n_locked = sum(map(lambda r: r[0], res))
        viols = sum(map(lambda r: r[1], res))
        return (
            viols,
            {
                "label": label,
                "L": l_val,
                "locked_splits": n_locked,
                "phi_mitm": round(float(n_locked) / float(max(1, l_val - 1)), 4),
                "exact_viols": viols,
            },
        )

    lock_out = tuple(map(_check_lock, lock_specs))
    exact_viols = sum(map(lambda x: x[0], lock_out))
    lock_rows = tuple(map(lambda x: x[1], lock_out))

    # Midpoint bipartite collision spectrum A_3(u) == B_2(v) on L in (10, 12, 14).
    rng = random.Random(991)

    def _collision_l(l_val: int) -> Dict[str, object]:
        t_mid = l_val // 2
        rem = l_val - t_mid
        mod2_rem = 1 << rem

        # Valid prefixes of length t_mid: (m1, c_past) with 2^s < 3^{m_s} for all 1 <= s <= t_mid.
        def _expand(nodes: Tuple[Tuple[int, int], ...], s_idx: int) -> Tuple[Tuple[int, int], ...]:
            p2 = 1 << (s_idx + 1)
            p2_cur = 1 << s_idx

            def _br(mc: Tuple[int, int]) -> Tuple[Tuple[int, int], ...]:
                m_c, c_c = mc
                z_ok = ((m_c, c_c),) if (3 ** m_c) > p2 else ()
                o_ok = ((m_c + 1, 3 * c_c + p2_cur),) if (3 ** (m_c + 1)) > p2 else ()
                return z_ok + o_ok

            return tuple(chain.from_iterable(map(_br, nodes)))

        pref_nodes = reduce(_expand, range(t_mid), ((0, 0),))
        suff_nodes = tuple(
            map(
                lambda mask: word_c_from_mask(rem, mask),
                range(1 << rem),
            )
        )
        # Filter suffixes to strict-ballot from t_mid? Keep full unconstrained suffixes for B_2.
        a3_vals = tuple(
            map(
                lambda mc: (pow(1 << t_mid, -1, 3 ** mc[0]) * mc[1]) % (3 ** mc[0]),
                pref_nodes,
            )
        )
        b2_vals = tuple(
            map(
                lambda mc: (-pow(3 ** mc[0], -1, mod2_rem) * mc[1]) % mod2_rem,
                suff_nodes,
            )
        )
        low_cap = 1 << (l_val // 3)
        b2_idx = Counter()
        b2_map: Dict[int, Tuple[int, ...]] = {}
        _ = tuple(
            map(
                lambda jv: b2_map.__setitem__(jv[1], b2_map.get(jv[1], ()) + (jv[0],)),
                enumerate(b2_vals),
            )
        )
        _ = tuple(map(lambda v: b2_idx.__setitem__(v, b2_idx[v] + 1), b2_vals))
        edges_all = tuple(
            chain.from_iterable(
                map(
                    lambda iv: tuple(map(lambda j: (iv[0], j), b2_map.get(iv[1], ()))),
                    filter(lambda iv: iv[1] in b2_map, enumerate(a3_vals)),
                )
            )
        )
        edges_low = tuple(filter(lambda e: a3_vals[e[0]] < low_cap, edges_all))
        sv_all = _sparse_top_sv_ratio(edges_all, len(a3_vals), len(b2_vals))
        sv_low = _sparse_top_sv_ratio(edges_low, len(a3_vals), len(b2_vals))

        # Matched random control over same support range.
        rnd_a = tuple(map(lambda mc: rng.randrange(0, 3 ** mc[0]), pref_nodes))
        rnd_b = tuple(map(lambda _i: rng.randrange(0, mod2_rem), suff_nodes))
        rb_map: Dict[int, Tuple[int, ...]] = {}
        _ = tuple(
            map(
                lambda jv: rb_map.__setitem__(jv[1], rb_map.get(jv[1], ()) + (jv[0],)),
                enumerate(rnd_b),
            )
        )
        r_edges = tuple(
            chain.from_iterable(
                map(
                    lambda iv: tuple(map(lambda j: (iv[0], j), rb_map.get(iv[1], ()))),
                    filter(lambda iv: iv[1] in rb_map, enumerate(rnd_a)),
                )
            )
        )
        r_low = tuple(filter(lambda e: rnd_a[e[0]] < low_cap, r_edges))
        sv_r_all = _sparse_top_sv_ratio(r_edges, len(rnd_a), len(rnd_b))
        return {
            "L": l_val,
            "n_pref": len(a3_vals),
            "n_suff": len(b2_vals),
            "coll_all": len(edges_all),
            "coll_rnd": len(r_edges),
            "coll_low": len(edges_low),
            "coll_rnd_low": len(r_low),
            "sv1_ratio_all": round(sv_all, 4),
            "sv1_ratio_rnd": round(sv_r_all, 4),
            "sv1_ratio_low": round(sv_low, 4),
        }

    collision_rows = tuple(map(_collision_l, mid_ls))
    return PastFutureMitmCollisionReport(
        exact_viols=exact_viols,
        lock_rows=lock_rows,
        collision_rows=collision_rows,
    )


def audit_signed_v3_peeling_top_mellin_band(
    max_bits: int = 16,
    p_val: float = LOG2_DIV_LOG3,
) -> SignedV3PeelingTopMellinReport:
    """Apply exact v_3(r)-stratified signed peeling to #595's top Mellin conductor difference."""
    q0_val = 1.0 - p_val
    rho = (p_val * p_val) + (q0_val * q0_val)
    b_list = tuple(filter(lambda b: b <= max_bits, (10, 12, 14, 16)))
    if not b_list:
        b_list = (max(10, max_bits),)

    def _run_b(b_len: int) -> Tuple[int, Tuple[Dict[str, object], ...]]:
        mu_b = exact_mu_table_ac(b_len, p_val=p_val, a_val=3, c_val=1)
        mu_p = exact_mu_table_ac(b_len - 1, p_val=p_val, a_val=3, c_val=1)
        mod_b = 1 << b_len
        mod_p = 1 << (b_len - 1)
        inv3 = pow(3, -1, mod_b)
        ks = (max(3, int(0.06 * float(b_len)) + 2), b_len // 4, b_len // 2)

        def _one_k(k_val: int) -> Tuple[int, Dict[str, object]]:
            odd_i = tuple(range(1, 1 << k_val, 2))
            main_v = float(len(odd_i)) * ((2.0 * p_val - 1.0) ** 2) * (rho ** (b_len - 1))

            def _term(r_val: int) -> Tuple[int, float, float, float]:
                diff = (abs(mu_b[r_val]) ** 2) - (abs(mu_b[(r_val + mod_p) % mod_b]) ** 2)
                ri = (inv3 * r_val) % mod_b
                expr = (
                    4.0
                    * p_val
                    * q0_val
                    * (
                        cmath.exp(2j * math.pi * float(ri) / float(mod_b))
                        * mu_p[r_val % mod_p]
                        * mu_p[ri % mod_p].conjugate()
                    ).real
                )
                id_err = abs(diff - expr)
                cs_t = 2.0 * p_val * q0_val * abs(mu_p[r_val % mod_p]) * abs(mu_p[ri % mod_p])
                vv = min(3, v3(r_val))
                return (vv, id_err, 0.5 * expr, cs_t)

            terms = tuple(map(_term, odd_i))
            max_err = max(map(lambda t: t[1], terms))

            def _bucket(vb: int) -> Tuple[float, float]:
                sub = tuple(filter(lambda t: t[0] == vb, terms))
                return (sum(map(lambda t: t[2], sub)), sum(map(lambda t: t[3], sub)))

            b0, b1, b2, b3 = map(_bucket, (0, 1, 2, 3))
            s_tot = b0[0] + b1[0] + b2[0] + b3[0]
            cs_tot = b0[1] + b1[1] + b2[1] + b3[1]
            return (
                0 if max_err < 1e-12 else 1,
                {
                    "B": b_len,
                    "k": k_val,
                    "abs_s_tot": round(abs(s_tot) / main_v, 4),
                    "cs_tot": round(cs_tot / main_v, 3),
                    "s_v0": round(abs(b0[0]) / main_v, 4),
                    "cs_v0": round(b0[1] / main_v, 3),
                    "s_v1": round(abs(b1[0]) / main_v, 4),
                    "cs_v1": round(b1[1] / main_v, 3),
                    "s_v2p": round(abs(b2[0] + b3[0]) / main_v, 4),
                    "cs_v2p": round((b2[1] + b3[1]) / main_v, 3),
                },
            )

        res = tuple(map(_one_k, ks))
        return (sum(map(lambda x: x[0], res)), tuple(map(lambda x: x[1], res)))

    out = tuple(map(_run_b, b_list))
    exact_viols = sum(map(lambda x: x[0], out))
    rows = tuple(chain.from_iterable(map(lambda x: x[1], out)))
    top_b_rows = tuple(filter(lambda r: r["B"] == b_list[-1], rows))
    best_cs = min(map(lambda r: float(r["cs_tot"]), top_b_rows))
    return SignedV3PeelingTopMellinReport(
        max_bits=b_list[-1],
        exact_viols=exact_viols,
        best_cs_total_over_main=round(best_cs, 3),
        any_peeled_cs_below_1=bool(best_cs < 1.0),
        rows=rows,
    )


@dataclass(frozen=True)
class AdelicSubspaceMitmAnalyzer:
    """Immutable OOP facade for Round-3 multi-run S-adic, aperiodic partition, MITM, & v_3 peeling."""

    audit_multirun_adelic_product_and_mersenne_reflection = staticmethod(
        audit_multirun_adelic_product_and_mersenne_reflection
    )
    audit_aperiodic_partition_local_time_and_sum_product = staticmethod(
        audit_aperiodic_partition_local_time_and_sum_product
    )
    audit_past_future_mitm_lock_and_collision_spectrum = staticmethod(
        audit_past_future_mitm_lock_and_collision_spectrum
    )
    audit_signed_v3_peeling_top_mellin_band = staticmethod(
        audit_signed_v3_peeling_top_mellin_band
    )

    @staticmethod
    def run_full_audit(
        max_d: int = 10,
        max_bits: int = 16,
    ) -> Dict[str, object]:
        """Run all four Round-3 discovery pillars and return a structured JSON-serialisable dict."""
        p1 = audit_multirun_adelic_product_and_mersenne_reflection(max_d=max_d)
        p2 = audit_aperiodic_partition_local_time_and_sum_product()
        p3 = audit_past_future_mitm_lock_and_collision_spectrum()
        p4 = audit_signed_v3_peeling_top_mellin_band(max_bits=max_bits)
        exact_viols = p1.exact_viols + p1.mersenne_viols + p2.exact_viols + p3.exact_viols + p4.exact_viols
        any_wu_pass = bool(p1.wu_screen_summary["overall_passed"] or p2.wu_screen_summary["overall_passed"])
        verdict = (
            "ROUND3_REGIME_B_OPEN_LOG_DE0253_PROMOTE_597"
            if (exact_viols == 0 and not any_wu_pass)
            else "ROUND3_AUDIT_COMPLETE_REVIEW_SIGNAL"
        )
        return {
            "exact_viols": exact_viols,
            "verdict": verdict,
            "pillar1_adelic_subspace": p1.to_dict(),
            "pillar2_aperiodic_sumprod": p2.to_dict(),
            "pillar3_mitm_collision": p3.to_dict(),
            "pillar4_signed_v3_peeling": p4.to_dict(),
        }


__all__ = [
    "AdelicSubspaceMitmAnalyzer",
    "AperiodicPartitionSumProductReport",
    "MultiRunAdelicSubspaceReport",
    "PastFutureMitmCollisionReport",
    "SignedV3PeelingTopMellinReport",
    "audit_aperiodic_partition_local_time_and_sum_product",
    "audit_multirun_adelic_product_and_mersenne_reflection",
    "audit_past_future_mitm_lock_and_collision_spectrum",
    "audit_signed_v3_peeling_top_mellin_band",
]

# APAF Bioinformatics | adelic_subspace_mitm_and_signed_mellin_probe.py | Approved | 2026-12-19
