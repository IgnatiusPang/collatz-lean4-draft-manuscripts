"""Reusable Wall 1 Baby Problem A probe: d-step elimination, k-stratified null, fugacity dual, & fixed-slice SNF."""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import chain, product, starmap
import math
import operator
import random
from typing import Dict, Optional, Sequence, Tuple

from .domain_base import (
    eval_monomial as _eval_mono,
    exact_det_int_fallback,
    monomial_exponents as _monomial_exps,
    rref_rank_mod_or_frac,
)
from .grid2d import v2, v3
from .krasikov_dual_workbench import (
    KrasikovDualWorkbenchAnalyzer,
    certified_rational_mellin_weights,
)
from .models import Orbit, ShortcutMap
from .ordered_sunit_carry import (
    OrderedSUnitCarryAnalyzer,
    audit_multistep_two_log_shift,
    decompose_ordered_sunit,
    eliminate_d_step_run_pairs,
)
from .symbolic import HAS_SYMPY
from .wu_hypothesis_harness import (
    FunctionalHypothesis,
    MultiScaleSlopeAuditor,
    WuScreeningHarness,
)
from .wu_target_sieve import (
    ResidueClassSieve,
    WuRecordScanner,
    exact_ballot_tree_by_zero_runs,
    k_stratified_null_comparison,
    strict_ballot_depth,
)

if HAS_SYMPY:
    from sympy.polys.domains import GF, QQ, ZZ
    from sympy.polys.matrices import DomainMatrix
else:  # pragma: no cover - verified via dual-interpreter runs
    GF = QQ = ZZ = DomainMatrix = None


def _matrix_from_points(
    points: Sequence[Tuple[int, ...]],
    monos: Tuple[Tuple[int, ...], ...],
) -> Tuple[Tuple[int, ...], ...]:
    return tuple(map(lambda pt: tuple(map(lambda ex: _eval_mono(pt, ex), monos)), points))


def _rank_and_minor_valuations(rows: Tuple[Tuple[int, ...], ...], n_cols: int) -> Tuple[int, int, int, int, int]:
    """Return `(rank_qq, rank_f2, rank_f3, v2_minor, v3_minor)` for integer matrix `rows`."""
    n_rows = len(rows)
    if n_rows == 0 or n_cols == 0:
        return (0, 0, 0, 0, 0)
    if HAS_SYMPY and DomainMatrix is not None:
        dm_q = DomainMatrix(
            dict(enumerate(map(lambda r: dict(filter(lambda kv: kv[1] != 0, enumerate(map(lambda x: QQ(x), r)))), rows))),
            (n_rows, n_cols),
            QQ,
        )
        dm_2 = DomainMatrix(
            dict(enumerate(map(lambda r: dict(filter(lambda kv: kv[1] != 0, enumerate(map(lambda x: GF(2)(x % 2), r)))), rows))),
            (n_rows, n_cols),
            GF(2),
        )
        dm_3 = DomainMatrix(
            dict(enumerate(map(lambda r: dict(filter(lambda kv: kv[1] != 0, enumerate(map(lambda x: GF(3)(x % 3), r)))), rows))),
            (n_rows, n_cols),
            GF(3),
        )
        rk_q = int(dm_q.rank())
        rk_2 = int(dm_2.rank())
        rk_3 = int(dm_3.rank())
    else:
        rk_q, _, _ = rref_rank_mod_or_frac(rows, n_cols, None)
        rk_2, _, _ = rref_rank_mod_or_frac(rows, n_cols, 2)
        rk_3, _, _ = rref_rank_mod_or_frac(rows, n_cols, 3)

    # Compute exact v_2 / v_3 of the leading full-rank square minor (capped at 10x10).
    sq_dim = min(n_rows, n_cols, rk_q, 10)
    if sq_dim <= 0:
        return (rk_q, rk_2, rk_3, 0, 0)
    sq_rows = tuple(map(lambda r: r[:sq_dim], rows[:sq_dim]))
    if HAS_SYMPY and DomainMatrix is not None:
        dm_z = DomainMatrix(
            dict(enumerate(map(lambda r: dict(filter(lambda kv: kv[1] != 0, enumerate(map(lambda x: ZZ(x), r)))), sq_rows))),
            (sq_dim, sq_dim),
            ZZ,
        )
        det_val = abs(int(dm_z.det()))
    else:
        det_val = abs(exact_det_int_fallback(sq_rows))
    if det_val == 0:
        # Pick first independent `sq_dim` rows via row-wise greedy pivot scan.
        _, piv_cols, _ = rref_rank_mod_or_frac(rows[:min(n_rows, 20)], n_cols, None)
        use_cols = piv_cols[:sq_dim]
        sub_sq = tuple(map(lambda r: tuple(map(lambda c_i: r[c_i], use_cols)), rows[:len(use_cols)]))
        det_val = abs(exact_det_int_fallback(sub_sq)) if len(sub_sq) == len(use_cols) and sub_sq else 0
    return (rk_q, rk_2, rk_3, v2(det_val) if det_val > 0 else -1, v3(det_val) if det_val > 0 else -1)


@dataclass(frozen=True)
class FixedSliceSNFReport:
    """Exact rank and `2`/`3`-adic leading-minor valuation comparison for a single slice."""

    horizon: int
    slice_kind: str
    slice_label: str
    n_points: int
    n_cols: int
    rank_qq_pos: int
    rank_f2_pos: int
    rank_f3_pos: int
    v2_pos: int
    v3_pos: int
    rank_qq_neg: int
    v2_neg: int
    v3_neg: int
    rank_qq_f5: int
    v2_f5: int
    v3_f5: int
    rank_qq_rand: int
    v2_rand: int
    v3_rand: int
    delta_v2_vs_rand: int
    delta_v3_vs_rand: int

    def to_summary_dict(self) -> Dict[str, object]:
        return {
            "horizon": self.horizon,
            "slice_kind": self.slice_kind,
            "slice_label": self.slice_label,
            "n_points": self.n_points,
            "n_cols": self.n_cols,
            "pos_ranks": (self.rank_qq_pos, self.rank_f2_pos, self.rank_f3_pos),
            "pos_v2_v3": (self.v2_pos, self.v3_pos),
            "neg_v2_v3": (self.v2_neg, self.v3_neg),
            "f5_v2_v3": (self.v2_f5, self.v3_f5),
            "rand_v2_v3": (self.v2_rand, self.v3_rand),
            "delta_v2_vs_rand": self.delta_v2_vs_rand,
            "delta_v3_vs_rand": self.delta_v3_vs_rand,
        }


def fixed_slice_biradix_snf_audit(
    horizons: Sequence[int] = (10, 12, 14),
    max_deg: int = 2,
    seed: int = 42,
) -> Dict[str, object]:
    """Compare fixed-`(L, k, m)` and small-`z` tube multi-checkpoint polynomial ranks and `(v_2, v_3)` minors."""
    monos_2 = _monomial_exps(2, max_deg)
    monos_3 = _monomial_exps(3, max_deg)

    def _pts_for(zs: Tuple[int, ...], a_val: int, c_val: int, l_val: int, tri: bool) -> Tuple[Tuple[int, ...], ...]:
        smap = ShortcutMap(a_val, c_val)
        t_mid = l_val // 2

        def _one(z_val: int) -> Tuple[int, ...]:
            orb = smap.iterate(z_val, l_val)
            if tri:
                return (z_val + abs(c_val), orb[t_mid] + abs(c_val), orb[l_val] + abs(c_val))
            return (z_val + abs(c_val), orb[l_val] + abs(c_val))

        return tuple(map(_one, zs))

    def _eval_slice(
        l_val: int,
        kind: str,
        label: str,
        z_pos: Tuple[int, ...],
        tri: bool,
    ) -> FixedSliceSNFReport:
        mod_l = 1 << l_val
        rng = random.Random(seed + l_val * 13 + len(label))
        pick = tuple(sorted(z_pos))[:16]
        n_pts = len(pick)
        z_neg = tuple(sorted(map(lambda z: mod_l - z, pick)))
        mod4_3 = tuple(range(3, mod_l, 4))
        z_rnd = tuple(sorted(rng.sample(mod4_3, min(n_pts, len(mod4_3)))))
        # Foil 2 (5x + 1) matched-cardinality control from strict-ballot 5x + 1 seeds.
        f5_all = tuple(filter(lambda z: strict_ballot_depth(z, 5, 1, l_val) >= l_val, range(1, mod_l, 2)))
        z_f5 = f5_all[:n_pts] if len(f5_all) >= n_pts else z_rnd
        monos = monos_3 if tri else monos_2

        rq_p, r2_p, r3_p, v2_p, v3_p = _rank_and_minor_valuations(
            _matrix_from_points(_pts_for(pick, 3, 1, l_val, tri), monos),
            len(monos),
        )
        rq_n, _r2_n, _r3_n, v2_n, v3_n = _rank_and_minor_valuations(
            _matrix_from_points(_pts_for(z_neg, 3, -1, l_val, tri), monos),
            len(monos),
        )
        rq_f, _r2_f, _r3_f, v2_f, v3_f = _rank_and_minor_valuations(
            _matrix_from_points(_pts_for(z_f5, 5, 1, l_val, tri), monos),
            len(monos),
        )
        rq_r, _r2_r, _r3_r, v2_r, v3_r = _rank_and_minor_valuations(
            _matrix_from_points(_pts_for(z_rnd, 3, 1, l_val, tri), monos),
            len(monos),
        )
        return FixedSliceSNFReport(
            horizon=l_val,
            slice_kind=kind,
            slice_label=label,
            n_points=n_pts,
            n_cols=len(monos),
            rank_qq_pos=rq_p,
            rank_f2_pos=r2_p,
            rank_f3_pos=r3_p,
            v2_pos=v2_p,
            v3_pos=v3_p,
            rank_qq_neg=rq_n,
            v2_neg=v2_n,
            v3_neg=v3_n,
            rank_qq_f5=rq_f,
            v2_f5=v2_f,
            v3_f5=v3_f,
            rank_qq_rand=rq_r,
            v2_rand=v2_r,
            v3_rand=v3_r,
            delta_v2_vs_rand=v2_p - v2_r,
            delta_v3_vs_rand=v3_p - v3_r,
        )

    def _for_l(l_val: int) -> Tuple[FixedSliceSNFReport, ...]:
        by_k = exact_ballot_tree_by_zero_runs(l_val, 3, 1)
        k_cap = max(2, l_val // 5)
        low_ks = tuple(filter(lambda kv: kv >= 1 and kv <= k_cap, sorted(by_k.keys())))
        pick_k = max(low_ks, key=lambda kv: len(by_k[kv])) if low_ks else 1
        m_counts = Counter(map(lambda e: e[1], by_k.get(pick_k, ())))
        pick_m = m_counts.most_common(1)[0][0] if m_counts else 0
        slice_km = tuple(map(lambda e: e[0], filter(lambda e: e[1] == pick_m, by_k.get(pick_k, ()))))
        all_z = tuple(sorted(chain.from_iterable(map(lambda entries: map(lambda e: e[0], entries), by_k.values()))))
        z_tube = tuple(filter(lambda z: z <= max(128, 1 << (l_val // 2 + 2)), all_z))
        r_km = _eval_slice(l_val, "fixed_Lkm", f"L{l_val}_k{pick_k}_m{pick_m}", slice_km, tri=True)
        r_tb = _eval_slice(l_val, "small_z_tube", f"L{l_val}_tube", z_tube if z_tube else all_z, tri=False)
        return (r_km, r_tb)

    reports = tuple(chain.from_iterable(map(_for_l, horizons)))
    tube_dv2 = tuple(map(lambda r: (float(r.horizon), float(r.delta_v2_vs_rand)), filter(lambda r: r.slice_kind == "small_z_tube", reports)))
    tube_dv3 = tuple(map(lambda r: (float(r.horizon), float(r.delta_v3_vs_rand)), filter(lambda r: r.slice_kind == "small_z_tube", reports)))
    return {
        "rows": tuple(map(lambda r: r.to_summary_dict(), reports)),
        "has_sympy": HAS_SYMPY,
        "tube_delta_v2_mean": round(sum(map(lambda p: p[1], tube_dv2)) / float(max(1, len(tube_dv2))), 3),
        "tube_delta_v3_mean": round(sum(map(lambda p: p[1], tube_dv3)) / float(max(1, len(tube_dv3))), 3),
    }


def _analytic_one_run_family(lambdas: Sequence[Fraction], s_values: Sequence[int] = (3, 5, 8, 13, 21, 55, 144)) -> Tuple[Dict[str, object], ...]:
    """Evaluate exact per-step real-Mellin mean weight of the `1^{S-1} 0` word under zero-run fugacity `lambda`."""
    w0_hi, w1_hi, _ = certified_rational_mellin_weights(1488, 1000)
    w0_f = float(w0_hi)
    w1_f = float(w1_hi)

    def _one_lam(lam: Fraction) -> Dict[str, object]:
        lam_f = float(lam)

        def _val_s(s_len: int) -> float:
            return (w0_f * (w1_f ** (s_len - 1)) * lam_f) ** (1.0 / float(s_len))

        vals = tuple(map(lambda s_len: (s_len, round(_val_s(s_len), 6)), s_values))
        min_s_ge1 = next(filter(lambda p: p[1] >= 1.0, vals), None)
        return {
            "lambda": str(lam),
            "limit_w1": round(w1_f, 6),
            "weights_by_S": dict(map(lambda p: (str(p[0]), p[1]), vals)),
            "first_S_ge_1": min_s_ge1[0] if min_s_ge1 is not None else None,
        }

    return tuple(map(_one_lam, lambdas))


@dataclass(frozen=True)
class BabyAOrderedSUnitAnalyzer:
    """Frozen OOP orchestrator for the 4-pillar Baby Problem A ordered `{2, 3}`-unit probe."""

    max_record_bits: int = 16
    l_cap: int = 600
    seed: int = 42

    def run_all(
        self,
        max_horizon_l: int = 20,
        max_k_mod3: int = 5,
    ) -> Dict[str, object]:
        # Pillar 1: k-stratified exact Z_L^(+1, <= k) vs reflected 3x-1 and matched 3 mod 4 null.
        l_scales = tuple(filter(lambda lv: lv <= max_horizon_l, (12, 16, 20)))
        if not l_scales:
            l_scales = (max(8, max_horizon_l),)
        k_null_rows = tuple(
            map(lambda lv: k_stratified_null_comparison(horizon=lv, k_max=6, seed=self.seed), l_scales)
        )
        m_ratio_pts_k2 = tuple(
            map(
                lambda tbl: (
                    float(tbl["horizon"]),
                    float(
                        next(
                            map(lambda r: r["mellin_pos_over_rand"], filter(lambda r: r["k_runs"] == 2, tbl["rows"])),
                            1.0,
                        )
                    ),
                ),
                k_null_rows,
            )
        )
        mu_k2_pts = tuple(
            map(
                lambda tbl: (
                    float(tbl["horizon"]),
                    float(
                        next(
                            map(lambda r: r["mu_pos"], filter(lambda r: r["k_runs"] == 2, tbl["rows"])),
                            1.0,
                        )
                    ),
                ),
                k_null_rows,
            )
        )

        # Pillar 2: Exact d-step run-pair elimination (d = 1, 2, 3) & multi-step 2-adic shift lock.
        sieve = ResidueClassSieve.build(window_bits=min(12, self.max_record_bits), a_val=3, c_val=1)
        scan = WuRecordScanner(sieve=sieve, l_cap=self.l_cap).scan_champions_sieved(max_x=1 << self.max_record_bits)
        champs = tuple(scan["champions"])  # type: ignore[arg-type]
        top_champ = champs[-1] if champs else (27, 58)
        orbit_specs = (
            (f"3x+1@{top_champ[0]}", 3, 1, top_champ[0], min(top_champ[1], 160)),
            ("3x+1@27", 3, 1, 27, 58),
            ("3x-1@5", 3, -1, 5, 100),
            ("3x+5@123", 3, 5, 123, 160),
            ("3x+13@19", 3, 13, 19, 160),
            ("5x+1@7", 5, 1, 7, 100),
            ("Foil1d@40", 3, (1 << 40) - 1, 1, 40),
        )

        def _audit_orbit(spec: Tuple[str, int, int, int, int]) -> Dict[str, object]:
            lbl, av, cv, x0, h_lim = spec
            depth = strict_ballot_depth(x0, av, cv, max(h_lim, 4))
            eff_h = max(1, min(h_lim, depth if depth > 0 else h_lim))
            az = OrderedSUnitCarryAnalyzer(a_val=av, c_val=cv)
            d1 = az.d_step_elimination_profile(x0, eff_h, d_steps=1)
            d2 = az.d_step_elimination_profile(x0, eff_h, d_steps=2)
            d3 = az.d_step_elimination_profile(x0, eff_h, d_steps=3)
            sh = audit_multistep_two_log_shift(x0, a_val=av, c_val=cv, horizon=eff_h, max_post_runs=3)
            return {
                "label": lbl,
                "horizon": eff_h,
                "exact_viols": int(d1["exact_viols"]) + int(d2["exact_viols"]) + int(d3["exact_viols"]) + int(sh["exact_viols"]),
                "d_odd_viols": int(sh["d_odd_nonzero_viols"]),
                "d1_eff_mult": d1["mean_eff_per_step_mult"],
                "d2_eff_mult": d2["mean_eff_per_step_mult"],
                "d3_eff_mult": d3["mean_eff_per_step_mult"],
                "min_theta_s": d2["min_theta_s"],
                "mean_theta_s": d2["mean_theta_s"],
                "mean_overdet_d2": d2["mean_overdet_margin"],
                "shift_max_proxy": sh["max_baker_proxy"],
                "shift_theta_le_04": sh["regime_b_theta_le_04_frac"],
                "shift_logq_share": sh["mean_logq_share"],
            }

        elim_rows = tuple(map(_audit_orbit, orbit_specs))
        elim_viols = sum(map(lambda r: int(r["exact_viols"]) + int(r["d_odd_viols"]), elim_rows))

        # Pillar 3: Zero-run fugacity Krasikov-Lagarias dual sweep + exact 1^{S-1} 0 asymptotics.
        k_fug = tuple(filter(lambda kv: kv <= max_k_mod3, (3, 4, 5)))
        if not k_fug:
            k_fug = (3,)
        lam_grid = (Fraction(1, 1), Fraction(1, 5), Fraction(1, 100))
        kd = KrasikovDualWorkbenchAnalyzer(alpha_num=1488, alpha_den=1000)
        fug_mod3 = kd.fugacity_sweep(
            k_values=k_fug,
            lambdas=lam_grid,
            state_modes=("mod3_fugacity",),
            excise_modes=("neg1", "int_cycles"),
        )
        fug_surp = kd.fugacity_sweep(
            k_values=tuple(filter(lambda kv: kv <= 4, k_fug)),
            lambdas=lam_grid,
            state_modes=("mod3_surplus_fugacity",),
            excise_modes=("int_cycles",),
            surplus_bins=8,
        )
        one_run_asym = _analytic_one_run_family((Fraction(1, 1), Fraction(1, 2), Fraction(1, 5), Fraction(1, 10), Fraction(1, 100)))

        # Pillar 4: Fixed-(L, k, m) & small-z tube bi-radix rank/minor valuation audit.
        snf_res = fixed_slice_biradix_snf_audit(
            horizons=tuple(filter(lambda lv: lv <= max_horizon_l, (10, 12, 14))),
            max_deg=2,
            seed=self.seed,
        )

        # Screening through WuScreeningHarness (FoilGate.wu_horizon(600) + mod3_26 + champions).
        def _pred_dstep_regime_a(orb: Orbit) -> bool:
            if orb.map.c <= 0 or (orb.x0 + orb.map.c) > 500000:
                return False
            eq = decompose_ordered_sunit(orb.x0, min(orb.horizon, 120), a_val=orb.map.a, c_val=orb.map.c)
            recs = eliminate_d_step_run_pairs(eq, d_steps=2)
            return bool(recs and all(map(lambda r: r.theta_s >= 0.45, recs)))

        def _pred_multistep_baker_small_q(orb: Orbit) -> bool:
            if orb.map.c <= 0 or (orb.x0 + orb.map.c) > 500000:
                return False
            sh = audit_multistep_two_log_shift(orb.x0, a_val=orb.map.a, c_val=orb.map.c, horizon=min(orb.horizon, 120), max_post_runs=3)
            return float(sh["mean_logq_share"]) <= 0.35

        harness = WuScreeningHarness(horizon=self.l_cap, max_record_bits=min(14, self.max_record_bits))
        scr_reports = (
            harness.screen(FunctionalHypothesis("dstep_theta_ge_045_coupled", _pred_dstep_regime_a)).to_summary_dict(),
            harness.screen(FunctionalHypothesis("multistep_baker_logq_le_035", _pred_multistep_baker_small_q)).to_summary_dict(),
        )

        any_scr_pass = any(map(lambda s: bool(s["overall_passed"]), scr_reports))
        fug_all_lt1_top = all(
            map(
                lambda r: bool(r["lt_1"]),
                filter(lambda r: r["k_mod3"] == max(k_fug) and r["excise_mode"] == "neg1", fug_mod3["rows"]),
            )
        )
        verdict = (
            "BREAKTHROUGH_CANDIDATE"
            if (any_scr_pass or fug_all_lt1_top)
            else "BARRIER_CERTIFIED_LOG_DE0249"
        )
        return {
            "verdict": verdict,
            "exact_viols": elim_viols,
            "top_champion": top_champ,
            "k_stratified_null": k_null_rows,
            "k2_mellin_ratio_slope": MultiScaleSlopeAuditor.audit(m_ratio_pts_k2, target_threshold=1.0).to_summary_dict(),
            "k2_mu_pos_slope": MultiScaleSlopeAuditor.audit(mu_k2_pts, target_threshold=1.0).to_summary_dict(),
            "d_step_elimination": elim_rows,
            "fugacity_mod3": fug_mod3,
            "fugacity_surplus": fug_surp,
            "one_run_asymptotics": one_run_asym,
            "fixed_slice_snf": snf_res,
            "screening": scr_reports,
        }


__all__ = [
    "BabyAOrderedSUnitAnalyzer",
    "FixedSliceSNFReport",
    "exact_det_int_fallback",
    "fixed_slice_biradix_snf_audit",
    "rref_rank_mod_or_frac",
]

# APAF Bioinformatics | baby_a_ordered_sunit_probe.py | Approved | 2026-12-19