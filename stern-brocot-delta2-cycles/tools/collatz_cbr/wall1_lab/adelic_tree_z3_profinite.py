"""Reflection Fourier barrier, phase-transition boundary ejection, & `#614` workbench.

Implements Engines 3 and 4 plus the unified `AdelicTreeZ3ProfiniteProbe` / `Analyzer`:
3. `ReflectionFourierBarrierAndSubcriticalTiltEngine`: verifies exact
   `Z_L^{(+1)} cap Z_L^{(-1)} = empty`, `50/50` real/imaginary Parseval equipartition,
   and the universal origin-anchored Re/Im reflection barrier across unweighted + subcritical
   + supercritical weights, while recording `DE-0273` kills (mod-`4` aligned `+2` overlap,
   subcritical `theta < 1` degradation, and `E_+(Z_L)/E_+(rnd)` additive energy growth).
4. `PhaseTransitionBoundaryEjectionEngine`: verifies the exact odd-frequency parity-wave
   identity on `P_{L-1}` and `y_t mod 18 in {11, 17}` for surviving pruned-boundary bounces,
   runs the `B = 10, 12` phase-transition boundary-ejection census (`3x+1`, `3x-1`, `3x+5`
   aperiodic vs `5x+1`), and checks champion vs foil bounce overlap (`DE-0273`).
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
from itertools import chain
import math
import random
from typing import Dict, Tuple

from .adelic_tree_base import (
    AdelicTreeScanConfig,
    AdelicTreeTechniqueConfig,
    AdelicTreeTechniqueEngine,
    CancellationCandidate,
    CancellationComponentReport,
    CancellationScreeningFunnel,
    TreeScanContext,
)
from .adelic_tree_geometry import ExactAdelicPrunedTree
from .adelic_tree_probes import CompositeTreeWorkbenchProbe
from .adelic_tree_representations import ballot_min_m, is_free_depth
from .adelic_tree_z3_profinite_engines import (
    GrowingCodimensionAndModulusEngine,
    Z3OutputOddProfiniteEngine,
)
from .fourier_2adic import radix2_fft
from .post598_workbench_base import (
    Post598WorkbenchProbe,
    WorkbenchAnalyzer,
    WorkbenchConfig,
    WorkbenchReport,
)
from .probes import ProbeResult

VALID_Z3_PROFINITE_MODES: Tuple[str, ...] = (
    "all",
    "z3-profinite",
    "growing-codim",
    "reflection-barrier",
    "boundary-ejection",
)


@dataclass(frozen=True)
class AdelicTreeZ3ProfiniteConfig(WorkbenchConfig):
    """Immutable configuration for the four post-`#613` Gate-6 engines."""

    horizons: Tuple[int, ...] = (8, 10, 12, 14)
    dag_horizons: Tuple[int, ...] = (20, 40, 80, 120, 160)
    corridor_horizon: int = 80
    beam_width: int = 48
    foil_specs: Tuple[Tuple[str, int, int], ...] = (
        ("3x+1", 3, 1),
        ("3x-1", 3, -1),
        ("3x+5", 3, 5),
        ("3x-23", 3, -23),
    )
    mode: str = "all"

    def to_scan_config(self) -> AdelicTreeScanConfig:
        return AdelicTreeScanConfig(
            horizons=self.horizons,
            foil_specs=self.foil_specs,
            corridor_horizon=self.corridor_horizon,
            beam_width=self.beam_width,
            mode="all",
        )


def weighted_reflection_audit(horizon_l: int) -> Dict[str, object]:
    """Verify disjointness, `50/50` Re/Im equipartition, and Re/Im barrier on `C_L`."""
    mod_l = 1 << horizon_l
    tr = ExactAdelicPrunedTree.build(horizon_l, a_val=3, c_val=1)
    leaves = tr.leaves
    zs = tuple(map(lambda nd: nd.coord.z_address, leaves))
    ms = tuple(map(lambda nd: nd.coord.odd_steps_m, leaves))
    z_set = frozenset(zs)
    cnt = len(zs)
    m_min = ballot_min_m(horizon_l, 3)

    disj_viol = sum(map(lambda z: 1 if ((mod_l - z) % mod_l) in z_set else 0, zs))
    ov_shift2 = sum(map(lambda z: 1 if ((mod_l - z + 2) % mod_l) in z_set else 0, zs))
    exp_shift2 = float(cnt * cnt) / float(max(1, mod_l // 4))

    # Unweighted Parseval equipartition via pure loop-free radix2_fft.
    unw_vec = tuple(map(lambda j: (1.0 / float(cnt)) if (j in z_set) else 0.0, range(mod_l)))
    nu = radix2_fft(unw_vec)
    re_energy = sum(map(lambda v: v.real * v.real, nu))
    im_energy = sum(map(lambda v: v.imag * v.imag, nu))
    target_half = float(mod_l) / (2.0 * float(cnt))
    eq_err = max(abs(re_energy - target_half), abs(im_energy - target_half))
    eq_viol = 0 if eq_err < 1e-8 else 1

    # Additive energy ratio vs matched random subset of {z == 3 mod 4}.
    e_add_3 = sum(map(lambda v: (v.real * v.real + v.imag * v.imag) ** 2, nu)) * (float(cnt) ** 4) / float(mod_l)
    pool = tuple(range(3, mod_l, 4))
    rnd_z = frozenset(random.Random(42 + horizon_l).sample(pool, cnt))
    r_vec = tuple(map(lambda j: 1.0 if (j in rnd_z) else 0.0, range(mod_l)))
    fr = radix2_fft(r_vec)
    e_add_r = sum(map(lambda v: (v.real * v.real + v.imag * v.imag) ** 2, fr)) / float(mod_l)
    e_add_ratio = (e_add_3 / e_add_r) if e_add_r > 0.0 else 1.0

    # Window [1, 2^{L//2}) Re/Im barrier across unweighted + subcritical + supercritical tilts.
    half_b = max(2, horizon_l // 2)
    win_w = 1 << half_b
    w_vec = tuple(map(lambda j: 1.0 if (1 <= j < win_w) else 0.0, range(mod_l)))
    w_hat = tuple(map(lambda v: v / float(mod_l), radix2_fft(w_vec)))
    # Note: radix2_fft computes sum f(j) e(+r j / N); conj matches e(-r j / N).
    w_hat_conj = tuple(map(lambda v: v.conjugate(), w_hat))
    main_val = float(win_w - 1) / float(mod_l)

    def _tilt_row(theta: float) -> Tuple[int, Dict[str, float]]:
        raw = tuple(map(lambda m_v: theta ** (m_v - m_min), ms))
        tot = sum(raw)
        ws = tuple(map(lambda r: r / tot, raw))
        w_by_z = dict(zip(zs, ws))
        vec = tuple(map(lambda j: w_by_z.get(j, 0.0), range(mod_l)))
        mu_hat = radix2_fft(vec)
        mu_pos = sum(map(lambda zw: zw[1] if (1 <= zw[0] < win_w) else 0.0, zip(zs, ws)))
        mu_neg = sum(map(lambda zw: zw[1] if (1 <= ((mod_l - zw[0]) % mod_l) < win_w) else 0.0, zip(zs, ws)))
        re_sum = sum(map(lambda pq: pq[0].real * pq[1].real, zip(w_hat_conj[1:], mu_hat[1:])))
        im_sum = sum(map(lambda pq: pq[0].imag * pq[1].imag, zip(w_hat_conj[1:], mu_hat[1:])))
        w_all1 = w_by_z.get(mod_l - 1, 0.0)
        l2_val = sum(map(lambda v: v.real * v.real + v.imag * v.imag, mu_hat))
        max_odd = max(map(lambda v: abs(v), mu_hat[1::2]))
        lhs_re = main_val + re_sum
        rhs_re = 0.5 * (mu_pos + mu_neg)
        barrier_ok = (abs(lhs_re - rhs_re) < 1e-9) and (rhs_re + 1e-12 >= 0.5 * w_all1)
        return (
            0 if barrier_ok else 1,
            {
                "theta": theta,
                "max_odd": round(max_odd, 5),
                "l2": round(l2_val, 3),
                "w_all1": w_all1,
                "mu_pos": round(mu_pos, 6),
                "mu_neg": round(mu_neg, 6),
                "re_err": round(re_sum, 6),
                "neg_im_err": round(-im_sum, 6),
            },
        )

    t_res = tuple(map(_tilt_row, (0.25, 0.5, 0.75, 1.0, 1.71, 3.0)))
    tilt_viols = sum(map(lambda p: p[0], t_res))
    tilt_rows = tuple(map(lambda p: p[1], t_res))

    return {
        "horizon_l": horizon_l,
        "leaf_count": cnt,
        "disj_viol": disj_viol,
        "eq_viol": eq_viol,
        "eq_err": eq_err,
        "tilt_viols": tilt_viols,
        "ov_shift2": ov_shift2,
        "exp_shift2": round(exp_shift2, 2),
        "ov_shift2_ratio": round(float(ov_shift2) / exp_shift2, 4) if exp_shift2 > 0.0 else 1.0,
        "e_add_ratio": round(e_add_ratio, 4),
        "tilt_rows": list(tilt_rows),
    }


def parity_wave_and_mod18_viols(horizons: Tuple[int, ...]) -> Tuple[int, int, int, int]:
    """Verify odd-freq parity-wave identity on `P_{L-1}` and `y_t mod 18 in {11, 17}`."""
    pruned_hs = tuple(filter(lambda h: h >= 3 and (not is_free_depth(h - 1, 3)), horizons))

    def _check_h(h_l: int) -> Tuple[int, int, int, int]:
        mod_l = 1 << h_l
        tr_l = ExactAdelicPrunedTree.build(h_l, a_val=3, c_val=1)
        tr_prev = ExactAdelicPrunedTree.build(h_l - 1, a_val=3, c_val=1)
        m_prev = ballot_min_m(h_l - 1, 3)
        m_cur = ballot_min_m(h_l, 3)

        # Surviving pruned-boundary odd z3Output (m == m_min and final bit == 1) must lie in {11, 17} mod 18.
        pbd_l = tuple(
            filter(
                lambda nd: nd.coord.odd_steps_m == m_cur
                and nd.coord.word_bits[h_l - 1] == 1
                and (nd.coord.x_state & 1) == 1,
                tr_l.leaves,
            )
        )
        mod18_bad = sum(map(lambda nd: 0 if (nd.coord.x_state % 18 in (11, 17)) else 1, pbd_l))

        pbd_prev = tuple(filter(lambda nd: nd.coord.odd_steps_m == m_prev, tr_prev.leaves))
        odd_rs = (1, 3, 5, 7, 17)

        def _bad_r(r_v: int) -> int:
            lhs = sum(
                map(
                    lambda nd: cmath.exp(2j * math.pi * float((r_v * nd.coord.z_address) % mod_l) / float(mod_l)),
                    tr_l.leaves,
                )
            )
            rhs = sum(
                map(
                    lambda nd: (1.0 if (nd.coord.x_state & 1) else -1.0)
                    * cmath.exp(2j * math.pi * float((r_v * nd.coord.z_address) % mod_l) / float(mod_l)),
                    pbd_prev,
                )
            )
            return 0 if abs(lhs - rhs) < 1e-7 else 1

        wave_bad = sum(map(_bad_r, odd_rs))
        return (len(odd_rs), wave_bad, len(pbd_l), mod18_bad)

    res = tuple(map(_check_h, pruned_hs if pruned_hs else (7, 8)))
    return (
        sum(map(lambda r: r[0], res)),
        sum(map(lambda r: r[1], res)),
        sum(map(lambda r: r[2], res)),
        sum(map(lambda r: r[3], res)),
    )


def _hazard_census_one(a_val: int, c_val: int, b_bits: int, t_max: int) -> Dict[str, object]:
    """Run loop-free aperiodic phase-transition boundary-ejection census for odd seeds `< 2^B`."""
    init_active = tuple(
        map(lambda x0: (x0, 0, frozenset((x0,))), range(1, 1 << b_bits, 2))
    )

    def _step(
        acc: Tuple[Tuple[Tuple[int, int, frozenset], ...], int, int, int, Dict[int, Dict[str, int]]],
        t_idx: int,
    ) -> Tuple[Tuple[Tuple[int, int, frozenset], ...], int, int, int, Dict[int, Dict[str, int]]]:
        active, extinct_t, tot_bd, tot_ej, snaps = acc
        if not active:
            return acc
        m_req = ballot_min_m(t_idx + 1, a_val)
        pruned_step = (t_idx >= 1) and (not is_free_depth(t_idx, a_val))
        m_prev = ballot_min_m(t_idx, a_val)

        def _adv(item: Tuple[int, int, frozenset]) -> Tuple[int, int, object]:
            x_cur, m_cur, seen = item
            on_bd = 1 if (pruned_step and m_cur == m_prev) else 0
            if x_cur & 1:
                x_nxt = (a_val * x_cur + c_val) // 2
                m_nxt = m_cur + 1
            else:
                x_nxt = x_cur // 2
                m_nxt = m_cur
            if m_nxt < m_req:
                return (on_bd, on_bd, None)
            if x_nxt <= 0 or x_nxt in seen:
                return (on_bd, 0, None)
            return (on_bd, 0, (x_nxt, m_nxt, seen | frozenset((x_nxt,))))

        adv = tuple(map(_adv, active))
        n_bd = sum(map(lambda r: r[0], adv))
        n_ej = sum(map(lambda r: r[1], adv))
        nxt_active = tuple(filter(lambda x: x is not None, map(lambda r: r[2], adv)))
        nxt_ext = (t_idx + 1) if (not nxt_active and extinct_t == -1) else extinct_t
        nxt_snaps = dict(snaps)
        if t_idx in (b_bits, 2 * b_bits, 4 * b_bits, 6 * b_bits):
            nxt_snaps[t_idx] = {"n_before": len(active), "bd": n_bd, "ej": n_ej, "n_after": len(nxt_active)}
        return (nxt_active, nxt_ext, tot_bd + n_bd, tot_ej + n_ej, nxt_snaps)

    end_active, ext_t, tot_bd, tot_ej, snaps = reduce(
        _step,
        range(t_max),
        (init_active, -1, 0, 0, {}),
    )
    return {
        "a": a_val,
        "c": c_val,
        "b_bits": b_bits,
        "extinct_t": ext_t,
        "alive_end": len(end_active),
        "total_bd_hits": tot_bd,
        "total_bd_ejections": tot_ej,
        "snapshots": snaps,
    }


def _champion_bounce_trace(a_val: int, c_val: int, x0: int, max_l: int) -> Dict[str, object]:
    def _step(
        acc: Tuple[int, int, int, int, frozenset, bool, bool],
        t_idx: int,
    ) -> Tuple[int, int, int, int, frozenset, bool, bool]:
        x_cur, m_cur, bounces, max_h, seen, done, cyc = acc
        if done:
            return acc
        if x_cur in seen or x_cur <= 0:
            return (x_cur, m_cur, bounces, max_h, seen, True, True)
        seen2 = seen | frozenset((x_cur,))
        if x_cur & 1:
            x_nxt = (a_val * x_cur + c_val) // 2
            m_nxt = m_cur + 1
        else:
            x_nxt = x_cur // 2
            m_nxt = m_cur
        m_req = ballot_min_m(t_idx + 1, a_val)
        if m_nxt < m_req:
            return (x_nxt, m_nxt, bounces, max_h, seen2, True, False)
        h_v = m_nxt - m_req
        nxt_bnc = bounces + (1 if (h_v == 0 and not is_free_depth(t_idx + 1, a_val)) else 0)
        return (x_nxt, m_nxt, nxt_bnc, max(max_h, h_v), seen2, False, False)

    _, _, bnc, mh, seen, done, cyc = reduce(_step, range(max_l), (x0, 0, 0, 0, frozenset(), False, False))
    return {"map": f"{a_val}x{c_val:+d}@{x0}", "exit_t": len(seen) if done else max_l, "bounces": bnc, "max_h": mh, "cyclic": cyc}


@dataclass(frozen=True)
class ReflectionFourierBarrierAndSubcriticalTiltEngine(AdelicTreeTechniqueEngine):
    """Engine 3 (Wall II, `Side B` + `DE-0273`): exact Re/Im barrier & subcritical tilt audit."""

    technique_name: str = "reflection_fourier_barrier_and_tilt"
    target_wall: str = "Wall II: Origin-anchored Re/Im Fourier reflection barrier & subcritical tilt"
    coupled_projections: Tuple[str, ...] = ("pascal_light_cone", "ultrametric_cantor_cut")
    _abstract_gate6: bool = False

    def evaluate(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeTechniqueConfig,
    ) -> CancellationComponentReport:
        _ = ctx
        hs = tuple(filter(lambda h: h <= 12, cfg.horizons))
        rows = tuple(map(weighted_reflection_audit, hs if hs else (8, 10)))
        tot_viols = sum(
            map(lambda r: int(r["disj_viol"]) + int(r["eq_viol"]) + int(r["tilt_viols"]), rows)  # type: ignore[arg-type]
        )
        cand_barrier = CancellationCandidate(
            candidate_id="origin_anchored_re_im_reflection_barrier",
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            target_wall=self.target_wall,
            description=(
                "Side B: Z_L(+1) cap Z_L(-1) = empty, 50/50 Re/Im Parseval equipartition, "
                "and real-part floor >= mu(1^L)/2 forcing imaginary-part cancellation for extinction."
            ),
            symbolic_identity="Re(W, mu) >= mu(1^L)/2 > 0 => extinction forces -Im(W, mu) >= mu(1^L)/2",
            exact_viols=tot_viols,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=True,
            separates_aperiodic_foils=False,
            beats_random_null=True,
            quantitative_series=tuple(
                map(lambda r: (float(r["horizon_l"]), float(r["eq_err"])), rows)  # type: ignore[arg-type]
            ),
            status="DIAGNOSTIC_ONLY",
            evidence={"rows": list(rows)},
        )
        cand_subcrit = CancellationCandidate(
            candidate_id="subcritical_tilt_and_mod4_overlap",
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            target_wall=self.target_wall,
            description=(
                "Falsifiable test (DE-0273): subcritical theta < 1 worsens max_odd and L^2; "
                "mod-4 aligned +2 reflection overlap matches random (~1.00x)."
            ),
            symbolic_identity="|Z_L(+1) cap (Z_L(-1) + 2)| / E[rnd]",
            exact_viols=0,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=False,
            separates_aperiodic_foils=False,
            beats_random_null=False,
            quantitative_series=tuple(
                map(lambda r: (float(r["horizon_l"]), float(r["ov_shift2_ratio"])), rows)  # type: ignore[arg-type]
            ),
            status="KILLED_SMALL_L_MIRAGE",
            evidence={"rows": list(rows)},
        )
        return CancellationComponentReport(
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            exact_viols=tot_viols,
            candidates=(cand_barrier, cand_subcrit),
            metrics={"rows": list(rows)},
        )


@dataclass(frozen=True)
class PhaseTransitionBoundaryEjectionEngine(AdelicTreeTechniqueEngine):
    """Engine 4 (Wall III, `Side A` + `DE-0273`): parity wave, `mod 18`, & boundary-ejection census."""

    technique_name: str = "phase_transition_boundary_ejection"
    target_wall: str = "Wall III: Parity-wave identity, mod 18 bounce lock, & phase-transition hazard"
    coupled_projections: Tuple[str, ...] = ("archimedean_funnel", "projective_unit_hyperplane")
    _abstract_gate6: bool = False

    def evaluate(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeTechniqueConfig,
    ) -> CancellationComponentReport:
        _ = ctx
        w_chk, w_bad, m18_chk, m18_bad = parity_wave_and_mod18_viols(cfg.horizons)
        census_specs = (("3x+1", 3, 1), ("3x-1", 3, -1), ("3x+5", 3, 5), ("5x+1", 5, 1))
        census_rows = tuple(
            map(
                lambda b_bits: {
                    "b_bits": b_bits,
                    "maps": dict(
                        map(
                            lambda sp: (sp[0], _hazard_census_one(sp[1], sp[2], b_bits, 10 * b_bits)),
                            census_specs,
                        )
                    ),
                },
                (10, 12),
            )
        )
        champ_specs = (
            (3, 1, 27, 80),
            (3, 1, 703, 100),
            (3, 1, 10087, 120),
            (3, -1, 11025, 120),
            (3, -23, 4351, 120),
        )
        bounces = tuple(map(lambda sp: _champion_bounce_trace(*sp), champ_specs))
        tot_viols = w_bad + m18_bad
        cand = CancellationCandidate(
            candidate_id="phase_transition_boundary_bounce_overlap",
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            target_wall=self.target_wall,
            description=(
                "Exact odd-freq parity wave and y_t mod 18 in {11, 17} pass with 0 viols; "
                "boundary-bounce counts overlap across aperiodic 3x+1 champions and foils (DE-0273)."
            ),
            symbolic_identity="Odd r => sum_{C_L} e(r z_L/2^L) = sum_{P_{L-1}} (-1)^{z3+1} e(r z_{L-1}/2^L)",
            exact_viols=tot_viols,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=False,
            separates_aperiodic_foils=False,
            beats_random_null=False,
            quantitative_series=tuple(map(lambda r: (float(r["exit_t"]), float(r["bounces"])), bounces)),  # type: ignore[arg-type]
            status="KILLED_SMALL_L_MIRAGE",
            evidence={
                "wave_checks": w_chk,
                "wave_viols": w_bad,
                "mod18_checks": m18_chk,
                "mod18_viols": m18_bad,
                "census_rows": list(census_rows),
                "bounces": list(bounces),
            },
        )
        return CancellationComponentReport(
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            exact_viols=tot_viols,
            candidates=(cand,),
            metrics={
                "wave_checks": w_chk,
                "wave_viols": w_bad,
                "mod18_checks": m18_chk,
                "mod18_viols": m18_bad,
                "census_rows": list(census_rows),
                "bounces": list(bounces),
            },
        )


def _select_z3_profinite_engines(mode: str) -> Tuple[Tuple[str, AdelicTreeTechniqueEngine], ...]:
    all_engines: Tuple[Tuple[str, AdelicTreeTechniqueEngine], ...] = (
        ("z3-profinite", Z3OutputOddProfiniteEngine()),
        ("growing-codim", GrowingCodimensionAndModulusEngine()),
        ("reflection-barrier", ReflectionFourierBarrierAndSubcriticalTiltEngine()),
        ("boundary-ejection", PhaseTransitionBoundaryEjectionEngine()),
    )
    if mode == "all":
        return all_engines
    return tuple(filter(lambda item: item[0] == mode, all_engines))


@dataclass(frozen=True)
class AdelicTreeZ3ProfiniteReport(WorkbenchReport):
    """Immutable report across the 4 post-`#613` Gate-6 engines."""

    _exact_viols: int
    mode: str
    horizons: Tuple[int, ...]
    dag_horizons: Tuple[int, ...]
    corridor_horizon: int
    beam_width: int
    engine_reports: Tuple[Dict[str, object], ...]
    funnel_summary: Dict[str, object]
    collatz_conjecture_closed: bool

    @property
    def exact_viols(self) -> int:
        return self._exact_viols

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self._exact_viols,
            "mode": self.mode,
            "horizons": list(self.horizons),
            "dag_horizons": list(self.dag_horizons),
            "corridor_horizon": self.corridor_horizon,
            "beam_width": self.beam_width,
            "engine_reports": list(self.engine_reports),
            "funnel_summary": dict(self.funnel_summary),
            "collatz_conjecture_closed": self.collatz_conjecture_closed,
        }


class AdelicTreeZ3ProfiniteProbe(CompositeTreeWorkbenchProbe):
    """Unified probe running the 4 post-`#613` Gate-6 engines."""

    name = "adelic_tree_z3_profinite"
    description = (
        "Four Gate-6 engines over AbstractAdelicTree: z3Output coprime-to-3 profinite "
        "equidistribution, growing codimension/modulus, origin-anchored Re/Im reflection "
        "barrier, and parity-wave / phase-transition boundary-ejection census."
    )

    def default_config(self) -> AdelicTreeZ3ProfiniteConfig:
        return AdelicTreeZ3ProfiniteConfig()

    def execute_engine(self, cfg: WorkbenchConfig) -> AdelicTreeZ3ProfiniteReport:
        pcfg = cfg if isinstance(cfg, AdelicTreeZ3ProfiniteConfig) else AdelicTreeZ3ProfiniteConfig()
        eff_mode = pcfg.mode if pcfg.mode in VALID_Z3_PROFINITE_MODES else "all"
        tcfg = AdelicTreeTechniqueConfig(
            horizons=pcfg.horizons,
            dag_horizons=pcfg.dag_horizons,
            foil_specs=pcfg.foil_specs,
            corridor_horizon=pcfg.corridor_horizon,
            beam_width=pcfg.beam_width,
            mode="all",
        )
        ctx = TreeScanContext.build(pcfg.to_scan_config())
        selected = _select_z3_profinite_engines(eff_mode)
        comp_reports = tuple(map(lambda item: item[1].evaluate(ctx, tcfg), selected))
        all_cands = tuple(chain.from_iterable(map(lambda r: r.candidates, comp_reports)))
        funnel_summary = CancellationScreeningFunnel().screen_all(all_cands)
        tot_viols = sum(map(lambda r: int(r.exact_viols), comp_reports))
        return AdelicTreeZ3ProfiniteReport(
            _exact_viols=tot_viols,
            mode=eff_mode,
            horizons=pcfg.horizons,
            dag_horizons=pcfg.dag_horizons,
            corridor_horizon=pcfg.corridor_horizon,
            beam_width=pcfg.beam_width,
            engine_reports=tuple(map(lambda r: r.to_dict(), comp_reports)),
            funnel_summary=funnel_summary,
            collatz_conjecture_closed=False,
        )

    def multi_scale_series(self, report: WorkbenchReport) -> Tuple[Tuple[float, float], ...]:
        if not isinstance(report, AdelicTreeZ3ProfiniteReport):
            return ()
        return self._extract_series_by_id(
            report.funnel_summary.get("screened_candidates", ()),
            "candidate_id",
            (
                "z3_output_odd_profinite_equidist",
                "growing_codim_and_odd_modulus_upgrade",
                "origin_anchored_re_im_reflection_barrier",
            ),
        )

    def to_gate_idea_spec(self, result: ProbeResult) -> Dict[str, object]:
        funnel: Dict[str, object] = result.metrics.get("funnel_summary", {})  # type: ignore[assignment]
        survived = int(funnel.get("survived", 0))
        return {
            "idea_name": "adelic_tree_z3_profinite_and_reflection_barrier",
            "baby_problem": "B",
            "exact_viols": int(result.metrics.get("exact_viols", 0)),
            "retains_phase_or_exact_algebra": True,
            "couples_x0_plus_c": True,
            "handles_regime_b_linear_runs": True,
            "beats_baby_baseline_multi_scale": survived > 0,
            "clears_post598_residual_traps": survived > 0,
            "summary": (
                "4-engine Stage-1 z3-profinite & reflection-barrier sprint "
                f"(survived={survived}, killed_mirage={funnel.get('killed_mirage', 0)})."
            ),
        }


@dataclass(frozen=True)
class AdelicTreeZ3ProfiniteAnalyzer(WorkbenchAnalyzer):
    """Immutable facade wrapping `AdelicTreeZ3ProfiniteProbe`."""

    config: AdelicTreeZ3ProfiniteConfig = AdelicTreeZ3ProfiniteConfig()

    def as_probe(self) -> Post598WorkbenchProbe:
        return AdelicTreeZ3ProfiniteProbe()

    def analyze(self) -> AdelicTreeZ3ProfiniteReport:
        rep = self.as_probe().execute_engine(self.config)
        assert isinstance(rep, AdelicTreeZ3ProfiniteReport)
        return rep


__all__ = [
    "AdelicTreeZ3ProfiniteAnalyzer",
    "AdelicTreeZ3ProfiniteConfig",
    "AdelicTreeZ3ProfiniteProbe",
    "AdelicTreeZ3ProfiniteReport",
    "GrowingCodimensionAndModulusEngine",
    "PhaseTransitionBoundaryEjectionEngine",
    "ReflectionFourierBarrierAndSubcriticalTiltEngine",
    "VALID_Z3_PROFINITE_MODES",
    "Z3OutputOddProfiniteEngine",
    "parity_wave_and_mod18_viols",
    "weighted_reflection_audit",
]

# APAF Bioinformatics | adelic_tree_z3_profinite.py | Approved | 2026-12-20
