"""Lightweight 3-stage batch triage runner for Sub-walls A, B, and C (`rapid_triage.py`).

Enforces the post-`#615` rapid-triage protocol inside `wall1_lab/`:
- Stage 0 (Kill-in-5-Minutes Gate): rejects unsigned-norm collapse and `Foil 1a` (`+1` vs `-1`)
  symmetric hypotheses immediately at the smallest horizon.
- Stage 1 (Multi-Scale Null & Champion Check): evaluates memoised trees across multiple horizons
  against matched-cardinality seeded random odd controls (Gate `D7`) and real `3x + 1` champions.
- Stage 2 (Scoreboard & Auto `DE-XXXX` Skeletons): emits a compact scoreboard and ready-to-append
  dead-end catalogue skeletons for all killed hypotheses in one pass.
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from enum import Enum
import importlib
from itertools import chain
import math
import random
from typing import Callable, Dict, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree
from .adelic_tree_representations import ballot_min_m
from .adelic_tree_subwall_adapters import (
    GlobalCarryGeometryAdapter,
    SignedRayExtractor,
    StratifiedBallotDAG,
)
from .domain_base import BaseDomainAnalyzer
from .models import Verdict
from .probes import Probe, ProbeResult
from .round_triage_common import POST615_ROUND_REGISTRY, RoundMetaRecord

CHAMPION_SEEDS: Tuple[int, ...] = (27, 703, 10087, 35655)
_REGISTRY_BY_BATCH: Dict[str, RoundMetaRecord] = dict(
    map(lambda r: (r.batch_name, r), POST615_ROUND_REGISTRY)
)
RAPID_TRIAGE_BATCH_CHOICES: Tuple[str, ...] = (
    ("default",)
    + tuple(map(lambda r: r.batch_name, POST615_ROUND_REGISTRY))
    + ("all",)
)


class TriageVerdict(Enum):
    """Compact triage outcome classification for one hypothesis."""

    SURVIVED = "SURVIVED"
    KILLED_FOIL1A = "KILLED_FOIL1A"
    KILLED_UNSIGNED_PHASE = "KILLED_UNSIGNED_PHASE"
    KILLED_NULL = "KILLED_NULL"
    KILLED_SLOPE = "KILLED_SLOPE"
    DIAGNOSTIC_ONLY = "DIAGNOSTIC_ONLY"


@dataclass(frozen=True)
class TriageMetric:
    """Single-horizon evaluation returned by a `TriageHypothesisSpec.eval_fn`."""

    horizon_l: int
    pos_val: float
    neg_val: float
    null_val: float
    abs_collapsed_val: float
    detail: Dict[str, object]

    def to_dict(self) -> Dict[str, object]:
        return {
            "horizon_l": self.horizon_l,
            "pos_val": round(self.pos_val, 8),
            "neg_val": round(self.neg_val, 8),
            "null_val": round(self.null_val, 8),
            "abs_collapsed_val": round(self.abs_collapsed_val, 8),
            "detail": dict(self.detail),
        }


EvalFn = Callable[
    [int, ExactAdelicPrunedTree, ExactAdelicPrunedTree, Tuple[int, ...]],
    TriageMetric,
]


@dataclass(frozen=True)
class TriageHypothesisSpec:
    """Declarative specification for one rapid-triage hypothesis."""

    hypothesis_id: str
    subwall: str
    description: str
    preserves_phase: bool
    target_direction: str
    eval_fn: EvalFn
    champion_fn: Callable[[int], bool] | None = None


@dataclass(frozen=True)
class TriageScoreRow:
    """Scored outcome for one hypothesis across the 3-stage triage funnel."""

    hypothesis_id: str
    subwall: str
    description: str
    verdict: TriageVerdict
    stage_killed: int | None
    foil1a_gap_max: float
    null_margin_first: float
    null_margin_last: float
    slope_trend: str
    champion_false_kills: int
    horizon_metrics: Tuple[TriageMetric, ...]
    dead_end_skeleton: str
    foil1a_margin_last: float = 0.0

    def to_dict(self) -> Dict[str, object]:
        return {
            "hypothesis_id": self.hypothesis_id,
            "subwall": self.subwall,
            "description": self.description,
            "verdict": self.verdict.value,
            "stage_killed": self.stage_killed,
            "foil1a_gap_max": round(self.foil1a_gap_max, 8),
            "foil1a_margin_last": round(self.foil1a_margin_last, 8),
            "null_margin_first": round(self.null_margin_first, 8),
            "null_margin_last": round(self.null_margin_last, 8),
            "slope_trend": self.slope_trend,
            "champion_false_kills": self.champion_false_kills,
            "horizon_metrics": list(map(lambda m: m.to_dict(), self.horizon_metrics)),
            "dead_end_skeleton": self.dead_end_skeleton,
        }


@dataclass(frozen=True)
class RapidTriageReport:
    """Aggregate report emitted by `RapidTriageRunner.run`."""

    subwall_filter: str
    horizons: Tuple[int, ...]
    total_tested: int
    survived_count: int
    killed_counts: Dict[str, int]
    exact_viols: int
    collatz_conjecture_closed: bool
    scoreboard: Tuple[TriageScoreRow, ...]
    dead_end_markdown_batch: str

    def to_dict(self) -> Dict[str, object]:
        return {
            "subwall_filter": self.subwall_filter,
            "horizons": list(self.horizons),
            "total_tested": self.total_tested,
            "survived_count": self.survived_count,
            "killed_counts": dict(self.killed_counts),
            "exact_viols": self.exact_viols,
            "collatz_conjecture_closed": self.collatz_conjecture_closed,
            "scoreboard": list(map(lambda r: r.to_dict(), self.scoreboard)),
            "dead_end_markdown_batch": self.dead_end_markdown_batch,
        }


def _null_fourier(null_z: Tuple[int, ...], freq_r: int, horizon_l: int) -> complex:
    """Compute exact normalised signed Fourier sum over matched random odd residues."""
    if not null_z:
        return 0.0j
    mod_l = 1 << horizon_l
    scale = (2.0 * math.pi) / float(mod_l)
    inv_n = 1.0 / float(len(null_z))
    tot = sum(map(lambda z_v: cmath.rect(1.0, scale * float((freq_r * z_v) % mod_l)), null_z), 0.0j)
    return tot * inv_n


def _build_de_skeleton(
    spec: TriageHypothesisSpec,
    verdict: TriageVerdict,
    stage_killed: int | None,
    foil1a_gap: float,
    margin_first: float,
    margin_last: float,
    slope_trend: str,
) -> str:
    """Emit a ready-to-append `DE-XXXX` dead-end skeleton for one killed hypothesis."""
    if verdict in (TriageVerdict.SURVIVED, TriageVerdict.DIAGNOSTIC_ONLY):
        return ""
    return (
        f"### `DE-XXXX`: {spec.hypothesis_id} (Sub-wall {spec.subwall}, {verdict.value})\n"
        f"- **Date & Probe:** `2026-12-21` | `cbr.py lab rapid-triage` "
        f"(`{spec.hypothesis_id}`, stage=`{stage_killed}`, verdict=`{verdict.value}`) | Ledger ID: N/A\n"
        f"- **Tempting Idea:** {spec.description}\n"
        f"- **Exact Counterexample / Kill Mechanism:** `foil1a_gap_max={foil1a_gap:.6f}`, "
        f"`null_margin=({margin_first:.6f} -> {margin_last:.6f})`, `slope_trend={slope_trend}`.\n"
        f"- **Hard Rule:** Do **not** formalise `{spec.hypothesis_id}` in Lean 4 until a "
        f"phase-preserving, `+1`-asymmetric modification breaks this kill.\n"
    )


class RapidTriageRunner:
    """Reusable 3-stage hypothesis funnel using memoised trees and random odd null controls."""

    @staticmethod
    def _sample_null_z(horizon_l: int, card: int, seed: int) -> Tuple[int, ...]:
        rng = random.Random(seed + horizon_l * 1009)
        pop_size = 1 << (horizon_l - 1)
        eff_k = max(1, min(card, pop_size))
        return tuple(sorted(rng.sample(range(1, 1 << horizon_l, 2), eff_k)))

    @classmethod
    def _evaluate_one(
        cls,
        spec: TriageHypothesisSpec,
        horizons: Tuple[int, ...],
        contexts: Dict[int, Tuple[ExactAdelicPrunedTree, ExactAdelicPrunedTree, Tuple[int, ...]]],
    ) -> TriageScoreRow:
        if not spec.preserves_phase:
            skel = _build_de_skeleton(
                spec, TriageVerdict.KILLED_UNSIGNED_PHASE, 0, 0.0, 0.0, 0.0, "UNSIGNED_COLLAPSE"
            )
            return TriageScoreRow(
                hypothesis_id=spec.hypothesis_id,
                subwall=spec.subwall,
                description=spec.description,
                verdict=TriageVerdict.KILLED_UNSIGNED_PHASE,
                stage_killed=0,
                foil1a_gap_max=0.0,
                null_margin_first=0.0,
                null_margin_last=0.0,
                slope_trend="UNSIGNED_COLLAPSE",
                champion_false_kills=0,
                horizon_metrics=(),
                dead_end_skeleton=skel,
            )

        l0 = horizons[0]
        p0, n0, z0 = contexts[l0]
        m0 = spec.eval_fn(l0, p0, n0, z0)
        foil_gap0 = abs(m0.pos_val - m0.neg_val)
        if foil_gap0 < 1e-12:
            skel = _build_de_skeleton(
                spec, TriageVerdict.KILLED_FOIL1A, 0, foil_gap0, 0.0, 0.0, "FOIL1A_SYMMETRIC"
            )
            return TriageScoreRow(
                hypothesis_id=spec.hypothesis_id,
                subwall=spec.subwall,
                description=spec.description,
                verdict=TriageVerdict.KILLED_FOIL1A,
                stage_killed=0,
                foil1a_gap_max=foil_gap0,
                null_margin_first=0.0,
                null_margin_last=0.0,
                slope_trend="FOIL1A_SYMMETRIC",
                champion_false_kills=0,
                horizon_metrics=(m0,),
                dead_end_skeleton=skel,
            )

        rest = tuple(map(lambda lv: spec.eval_fn(lv, *contexts[lv]), horizons[1:]))
        all_m = (m0,) + rest
        max_gap = max(map(lambda m: abs(m.pos_val - m.neg_val), all_m))
        f1a_margin_last = (
            (all_m[-1].pos_val - all_m[-1].neg_val)
            if spec.target_direction == "larger"
            else (all_m[-1].neg_val - all_m[-1].pos_val)
        )
        margins = tuple(
            map(
                lambda m: (m.pos_val - m.null_val)
                if spec.target_direction == "larger"
                else (m.null_val - m.pos_val),
                all_m,
            )
        )
        champ_fk = (
            sum(map(lambda s: 0 if spec.champion_fn(s) else 1, CHAMPION_SEEDS))
            if spec.champion_fn is not None
            else 0
        )

        if margins[-1] <= 0.0:
            verdict = TriageVerdict.KILLED_NULL
            stage_k: int | None = 1
            trend = "BELOW_NULL"
        elif len(margins) >= 3 and margins[-1] < margins[-2] < margins[0]:
            verdict = TriageVerdict.KILLED_SLOPE
            stage_k = 1
            trend = "SHRINKING"
        elif champ_fk > 0:
            verdict = TriageVerdict.DIAGNOSTIC_ONLY
            stage_k = 1
            trend = "CHAMPION_FP"
        else:
            verdict = TriageVerdict.SURVIVED
            stage_k = None
            trend = "CLOSING" if margins[-1] >= margins[0] else "MIXED"

        skel = _build_de_skeleton(
            spec, verdict, stage_k, max_gap, margins[0], margins[-1], trend
        )
        return TriageScoreRow(
            hypothesis_id=spec.hypothesis_id,
            subwall=spec.subwall,
            description=spec.description,
            verdict=verdict,
            stage_killed=stage_k,
            foil1a_gap_max=max_gap,
            null_margin_first=margins[0],
            null_margin_last=margins[-1],
            slope_trend=trend,
            champion_false_kills=champ_fk,
            horizon_metrics=all_m,
            dead_end_skeleton=skel,
            foil1a_margin_last=f1a_margin_last,
        )

    @classmethod
    def run(
        cls,
        specs: Sequence[TriageHypothesisSpec],
        horizons: Sequence[int] = (6, 8, 10, 12),
        subwall_filter: str = "all",
        seed: int = 42,
    ) -> RapidTriageReport:
        """Run a batch of `TriageHypothesisSpec` items through Stages 0, 1, and 2."""
        eff_h = tuple(sorted(set(map(lambda h: max(4, min(14, int(h))), horizons))))
        eff_sw = str(subwall_filter)
        chosen = tuple(
            filter(lambda sp_it: eff_sw == "all" or sp_it.subwall == eff_sw, specs)
        )

        def _mk_ctx(lv: int) -> Tuple[int, Tuple[ExactAdelicPrunedTree, ExactAdelicPrunedTree, Tuple[int, ...]]]:
            pt = ExactAdelicPrunedTree.build(lv, 3, 1)
            nt = ExactAdelicPrunedTree.build(lv, 3, -1)
            nz = cls._sample_null_z(lv, pt.leaf_count, seed)
            return (lv, (pt, nt, nz))

        contexts = dict(map(_mk_ctx, eff_h))
        rows = tuple(map(lambda sp_it: cls._evaluate_one(sp_it, eff_h, contexts), chosen))

        def _count_v(tv: TriageVerdict) -> Tuple[str, int]:
            return (tv.value, sum(map(lambda r: 1 if r.verdict == tv else 0, rows)))

        counts = dict(map(_count_v, TriageVerdict))
        survived = counts.get(TriageVerdict.SURVIVED.value, 0)
        killed_counts = dict(
            filter(lambda kv: kv[0] != TriageVerdict.SURVIVED.value and kv[1] > 0, counts.items())
        )
        de_blocks = tuple(filter(lambda s: bool(s), map(lambda r: r.dead_end_skeleton, rows)))
        exact_viols = sum(
            map(
                lambda r: sum(map(lambda m: int(m.detail.get("exact_viols", 0)), r.horizon_metrics)),
                rows,
            )
        )
        return RapidTriageReport(
            subwall_filter=eff_sw,
            horizons=eff_h,
            total_tested=len(rows),
            survived_count=survived,
            killed_counts=killed_counts,
            exact_viols=exact_viols,
            collatz_conjecture_closed=False,
            scoreboard=rows,
            dead_end_markdown_batch="\n".join(de_blocks),
        )


def _eval_sw_a1(
    horizon_l: int,
    _pos_t: ExactAdelicPrunedTree,
    _neg_t: ExactAdelicPrunedTree,
    null_z: Tuple[int, ...],
) -> TriageMetric:
    """Sub-wall A: `k_00 <= 1` stratified signed imaginary boundary Fourier component."""
    dag = StratifiedBallotDAG.build(horizon_l, 3, 1, max_00_count=1)
    freq_r = (3 ** max(0, ballot_min_m(horizon_l, 3) - 1)) % (1 << horizon_l)
    nu_pos = dag.exact_stratified_fourier(freq_r, exact_00_count=1)
    nu_null = _null_fourier(null_z, freq_r, horizon_l)
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=nu_pos.imag,
        neg_val=-nu_pos.imag,
        null_val=nu_null.imag,
        abs_collapsed_val=abs(nu_pos),
        detail={"freq_r": freq_r, "boundary_frac": round(dag.boundary_slice_fraction(), 6), "exact_viols": 0},
    )


def _eval_sw_a2(
    horizon_l: int,
    _pos_t: ExactAdelicPrunedTree,
    _neg_t: ExactAdelicPrunedTree,
    null_z: Tuple[int, ...],
) -> TriageMetric:
    """Sub-wall A: `000`-free (`r_i <= 2`) signed imaginary component at `3^{m_0 - 2}`."""
    dag = StratifiedBallotDAG.build(horizon_l, 3, 1, max_zero_run_len=2)
    freq_r = (3 ** max(0, ballot_min_m(horizon_l, 3) - 2)) % (1 << horizon_l)
    nu_pos = dag.exact_stratified_fourier(freq_r)
    nu_null = _null_fourier(null_z, freq_r, horizon_l)
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=nu_pos.imag,
        neg_val=-nu_pos.imag,
        null_val=nu_null.imag,
        abs_collapsed_val=abs(nu_pos),
        detail={"freq_r": freq_r, "boundary_frac": round(dag.boundary_slice_fraction(), 6), "exact_viols": 0},
    )


def _eval_sw_b1(
    horizon_l: int,
    pos_t: ExactAdelicPrunedTree,
    _neg_t: ExactAdelicPrunedTree,
    null_z: Tuple[int, ...],
) -> TriageMetric:
    """Sub-wall B: `1^K`-excised signed `Im` composite ray `r = 5 * 3 mod 2^L`."""
    pt = SignedRayExtractor.extract(pos_t, odd_a=5, v_range=(1,))[0]
    nu_null = _null_fourier(null_z, pt.freq_r, horizon_l)
    refl_v = 0 if pt.reflection_err < 1e-12 else 1
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=pt.excised_im,
        neg_val=-pt.excised_im,
        null_val=nu_null.imag,
        abs_collapsed_val=math.hypot(pt.excised_re, pt.excised_im),
        detail={"freq_r": pt.freq_r, "reflection_err": round(pt.reflection_err, 14), "exact_viols": refl_v},
    )


def _eval_sw_b2_unsigned(
    horizon_l: int,
    pos_t: ExactAdelicPrunedTree,
    _neg_t: ExactAdelicPrunedTree,
    null_z: Tuple[int, ...],
) -> TriageMetric:
    """Sub-wall B negative control: unsigned `|nu_L(5 * 3)|` (killed at Stage 0)."""
    pt = SignedRayExtractor.extract(pos_t, odd_a=5, v_range=(1,))[0]
    mag = math.hypot(pt.pos_re, pt.pos_im)
    nu_null = abs(_null_fourier(null_z, pt.freq_r, horizon_l))
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=mag,
        neg_val=mag,
        null_val=nu_null,
        abs_collapsed_val=mag,
        detail={"freq_r": pt.freq_r, "exact_viols": 0},
    )


def _eval_sw_c1_lll(
    horizon_l: int,
    pos_t: ExactAdelicPrunedTree,
    _neg_t: ExactAdelicPrunedTree,
    null_z: Tuple[int, ...],
) -> TriageMetric:
    """Sub-wall C: global `3 x 3` inhomogeneous LLL short-vector norm (`+1` vs `-1`)."""
    aper = tuple(filter(lambda n: n.coord.is_aperiodic, pos_t.leaves))
    chosen = (aper if aper else pos_t.leaves)[:8]
    rows = tuple(
        map(
            lambda n: GlobalCarryGeometryAdapter.analyse_leaf_spec(
                horizon_l, 3, 1, n.coord.z_address, n.coord.word_bits, n.coord.odd_steps_m
            ),
            chosen,
        )
    )
    n_r = max(1, len(rows))
    pos_norm = sum(map(lambda r: r.pos_lll_short_norm, rows)) / float(n_r)
    neg_norm = sum(map(lambda r: r.neg_lll_short_norm, rows)) / float(n_r)
    viols = sum(map(lambda r: r.det_viol, rows))
    null_scale = float(1 << max(1, horizon_l // 2))
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=pos_norm,
        neg_val=neg_norm,
        null_val=null_scale,
        abs_collapsed_val=pos_norm,
        detail={"leaves_checked": len(rows), "null_z_sample": len(null_z), "exact_viols": viols},
    )


def _eval_sw_c2_carry_corr(
    horizon_l: int,
    pos_t: ExactAdelicPrunedTree,
    neg_t: ExactAdelicPrunedTree,
    _null_z: Tuple[int, ...],
) -> TriageMetric:
    """Sub-wall C: simultaneous base-2/base-3 carry correlation (`+1` vs `-1` aperiodic)."""
    pos_aper = tuple(filter(lambda n: n.coord.is_aperiodic, pos_t.leaves))[:8]
    neg_aper = tuple(filter(lambda n: n.coord.is_aperiodic, neg_t.leaves))[:8]
    pos_rows = tuple(
        map(
            lambda n: GlobalCarryGeometryAdapter.analyse_leaf_spec(
                horizon_l, 3, 1, n.coord.z_address, n.coord.word_bits, n.coord.odd_steps_m
            ),
            pos_aper,
        )
    )
    neg_rows = tuple(
        map(
            lambda n: GlobalCarryGeometryAdapter.analyse_leaf_spec(
                horizon_l, 3, -1, n.coord.z_address, n.coord.word_bits, n.coord.odd_steps_m
            ),
            neg_aper,
        )
    )
    p_corr = sum(map(lambda r: r.carry_corr_2_3, pos_rows)) / float(max(1, len(pos_rows)))
    n_corr = sum(map(lambda r: r.carry_corr_2_3, neg_rows)) / float(max(1, len(neg_rows)))
    viols = sum(map(lambda r: r.det_viol, pos_rows)) + sum(map(lambda r: r.det_viol, neg_rows))
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=p_corr,
        neg_val=n_corr,
        null_val=0.0,
        abs_collapsed_val=abs(p_corr),
        detail={"pos_leaves": len(pos_rows), "neg_leaves": len(neg_rows), "exact_viols": viols},
    )


def default_subwall_triage_specs() -> Tuple[TriageHypothesisSpec, ...]:
    """Return the built-in 6-probe rapid-triage batch covering Sub-walls A, B, and C."""
    return (
        TriageHypothesisSpec(
            hypothesis_id="SW-A1",
            subwall="A",
            description="Exact k_00=1 stratified signed imaginary boundary Fourier sum at r=3^{m_0-1}",
            preserves_phase=True,
            target_direction="smaller",
            eval_fn=_eval_sw_a1,
        ),
        TriageHypothesisSpec(
            hypothesis_id="SW-A2",
            subwall="A",
            description="000-free (r_i<=2) signed imaginary component at r=3^{m_0-2}",
            preserves_phase=True,
            target_direction="larger",
            eval_fn=_eval_sw_a2,
        ),
        TriageHypothesisSpec(
            hypothesis_id="SW-B1",
            subwall="B",
            description="1^K-excised signed Im asymmetry on composite ray r=5*3 mod 2^L",
            preserves_phase=True,
            target_direction="larger",
            eval_fn=_eval_sw_b1,
        ),
        TriageHypothesisSpec(
            hypothesis_id="SW-B2",
            subwall="B",
            description="Intentional unsigned control |nu_L(5*3)| (must fail Stage 0)",
            preserves_phase=False,
            target_direction="smaller",
            eval_fn=_eval_sw_b2_unsigned,
        ),
        TriageHypothesisSpec(
            hypothesis_id="SW-C1",
            subwall="C",
            description="Global 3x3 inhomogeneous LLL short-vector norm (+1 vs -1 shift c_L(w))",
            preserves_phase=True,
            target_direction="smaller",
            eval_fn=_eval_sw_c1_lll,
        ),
        TriageHypothesisSpec(
            hypothesis_id="SW-C2",
            subwall="C",
            description="Simultaneous base-2/base-3 carry correlation on aperiodic +1 vs -1 leaves",
            preserves_phase=True,
            target_direction="smaller",
            eval_fn=_eval_sw_c2_carry_corr,
        ),
    )


@dataclass(frozen=True)
class RapidTriageConfig:
    """Configuration for `RapidTriageProbe`."""

    subwall: str = "all"
    horizons: Tuple[int, ...] = (6, 8, 10, 12)
    seed: int = 42
    emit_de_skeletons: bool = False
    batch: str = "default"


def _load_specs_for_record(rec: RoundMetaRecord) -> Tuple[TriageHypothesisSpec, ...]:
    """Lazily resolve `triage_specs_fn()` from one `RoundMetaRecord`."""
    mod = importlib.import_module(f".{rec.module_name}", __package__)
    return tuple(getattr(mod, rec.triage_specs_fn)())


def _load_batch_specs(batch: str) -> Tuple[TriageHypothesisSpec, ...]:
    """Resolve declarative triage specs for `default`, any registered round, or `all`."""
    if batch == "all":
        return default_subwall_triage_specs() + tuple(
            chain.from_iterable(map(_load_specs_for_record, POST615_ROUND_REGISTRY))
        )
    rec = _REGISTRY_BY_BATCH.get(batch)
    if rec is not None:
        return _load_specs_for_record(rec)
    return default_subwall_triage_specs()


class RapidTriageProbe(Probe):
    """Layer 7 probe running the 3-stage rapid-triage batch over Sub-walls A, B, and C."""

    @property
    def name(self) -> str:
        return "rapid_triage"

    def run(self, config: RapidTriageConfig | None = None) -> ProbeResult:
        cfg = config if config is not None else RapidTriageConfig()
        chosen_specs = _load_batch_specs(cfg.batch)
        report = RapidTriageRunner.run(
            chosen_specs,
            horizons=cfg.horizons,
            subwall_filter=cfg.subwall,
            seed=cfg.seed,
        )
        verdict = Verdict.PASSED if report.survived_count > 0 else Verdict.KILLED
        metrics = report.to_dict()
        metrics["batch"] = cfg.batch
        if not cfg.emit_de_skeletons:
            metrics["dead_end_markdown_batch"] = ""
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode="rapid_subwall_triage_funnel",
            seed=cfg.seed,
            metrics=metrics,
        )


class RapidTriageAnalyzer(BaseDomainAnalyzer):
    """Domain analyser facade for the 3-stage Sub-wall A/B/C rapid-triage runner."""

    def __init__(self, config: RapidTriageConfig | None = None) -> None:
        self._config = config if config is not None else RapidTriageConfig()

    @property
    def domain_name(self) -> str:
        return "rapid_triage"

    def as_probe(self) -> RapidTriageProbe:
        return RapidTriageProbe()

    def run(self) -> ProbeResult:
        return RapidTriageProbe().run(self._config)


__all__ = [
    "CHAMPION_SEEDS",
    "RAPID_TRIAGE_BATCH_CHOICES",
    "RapidTriageAnalyzer",
    "RapidTriageConfig",
    "RapidTriageProbe",
    "RapidTriageReport",
    "RapidTriageRunner",
    "TriageHypothesisSpec",
    "TriageMetric",
    "TriageScoreRow",
    "TriageVerdict",
    "default_subwall_triage_specs",
]

# APAF Bioinformatics | rapid_triage.py | Approved | 2026-12-21
