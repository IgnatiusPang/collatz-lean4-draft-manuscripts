"""Reusable Wall 1 #594 functional hypothesis combinators, slope auditor, and screening harness."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
import math
from typing import Callable, Dict, Optional, Sequence, Tuple

from .foil_gate import (
    FoilGate,
    FoilReport,
    Hypothesis,
    build_mod3_augmented_26_foil_gate,
    build_wu_horizon_foil_gate,
)
from .models import Orbit, ShortcutMap, Verdict
from .sprint_framework import Foil26BenchmarkRunner
from .wu_target_sieve import WuRecordScanner, ResidueClassSieve


class FunctionalHypothesis(Hypothesis):
    """Wrap any pure predicate `Orbit -> bool` as a reusable `FoilGate` `Hypothesis`."""

    def __init__(self, label: str, predicate: Callable[[Orbit], bool]) -> None:
        self._label = label
        self._predicate = predicate

    @property
    def name(self) -> str:
        return self._label

    def applies(self, orbit: Orbit) -> bool:
        return bool(self._predicate(orbit))


class AllOfHypothesis(Hypothesis):
    """Conjunction combinator: forbids an orbit iff every child hypothesis forbids it."""

    def __init__(self, label: str, children: Tuple[Hypothesis, ...]) -> None:
        self._label = label
        self._children = children

    @property
    def name(self) -> str:
        return self._label

    def applies(self, orbit: Orbit) -> bool:
        return all(map(lambda child: child.applies(orbit), self._children))


class AnyOfHypothesis(Hypothesis):
    """Disjunction combinator: forbids an orbit iff any child hypothesis forbids it."""

    def __init__(self, label: str, children: Tuple[Hypothesis, ...]) -> None:
        self._label = label
        self._children = children

    @property
    def name(self) -> str:
        return self._label

    def applies(self, orbit: Orbit) -> bool:
        return any(map(lambda child: child.applies(orbit), self._children))


class NegatedHypothesis(Hypothesis):
    """Negation combinator: forbids an orbit iff `child` does not forbid it."""

    def __init__(self, label: str, child: Hypothesis) -> None:
        self._label = label
        self._child = child

    @property
    def name(self) -> str:
        return self._label

    def applies(self, orbit: Orbit) -> bool:
        return not self._child.applies(orbit)


@dataclass(frozen=True)
class MultiScaleSlopeReport:
    """Asymptotic multi-scale trend audit detecting `Law of Small Numbers` false positives."""

    n_points: int
    target_threshold: float
    linear_slope: float
    log_slope: float
    first_val: float
    last_val: float
    monotone_decreasing: bool
    below_threshold_at_end: bool
    law_of_small_numbers_risk: bool
    extrapolated_crossing_scale: Optional[float]

    def to_summary_dict(self) -> Dict[str, object]:
        return {
            "n_points": self.n_points,
            "target_threshold": self.target_threshold,
            "linear_slope": round(self.linear_slope, 6),
            "log_slope": round(self.log_slope, 6),
            "first_val": round(self.first_val, 6),
            "last_val": round(self.last_val, 6),
            "monotone_decreasing": self.monotone_decreasing,
            "below_threshold_at_end": self.below_threshold_at_end,
            "law_of_small_numbers_risk": self.law_of_small_numbers_risk,
            "extrapolated_crossing_scale": (
                round(self.extrapolated_crossing_scale, 3)
                if self.extrapolated_crossing_scale is not None
                else None
            ),
        }


class MultiScaleSlopeAuditor:
    """Compute OLS linear and log-linear slopes across `(scale, value)` diagnostics."""

    @staticmethod
    def _ols_slope_intercept(pairs: Tuple[Tuple[float, float], ...]) -> Tuple[float, float]:
        n_pts = len(pairs)
        if n_pts < 2:
            return (0.0, pairs[0][1] if pairs else 0.0)
        mx = sum(map(lambda p: p[0], pairs)) / float(n_pts)
        my = sum(map(lambda p: p[1], pairs)) / float(n_pts)
        sxx = sum(map(lambda p: (p[0] - mx) ** 2, pairs))
        if sxx <= 1e-18:
            return (0.0, my)
        sxy = sum(map(lambda p: (p[0] - mx) * (p[1] - my), pairs))
        slope = sxy / sxx
        return (slope, my - slope * mx)

    @classmethod
    def audit(
        cls,
        points: Sequence[Tuple[float, float]],
        target_threshold: float = 1.0,
    ) -> MultiScaleSlopeReport:
        """Audit whether a quantitative ratio trends reliably below `target_threshold` as scale grows."""
        pts = tuple(sorted(points, key=lambda p: p[0]))
        if not pts:
            return MultiScaleSlopeReport(0, target_threshold, 0.0, 0.0, 0.0, 0.0, True, False, False, None)
        lin_slope, lin_int = cls._ols_slope_intercept(pts)
        log_pts = tuple(map(lambda p: (p[0], math.log(max(p[1], 1e-30))), pts))
        log_slope, _ = cls._ols_slope_intercept(log_pts)
        mono_dec = all(map(lambda i: pts[i + 1][1] <= pts[i][1] + 1e-12, range(max(0, len(pts) - 1))))
        first_v = pts[0][1]
        last_v = pts[-1][1]
        below_end = last_v < target_threshold
        any_below = any(map(lambda p: p[1] < target_threshold, pts))
        lsn_risk = bool(any_below and lin_slope >= 0.0)
        crossing: Optional[float] = None
        if abs(lin_slope) > 1e-12:
            c_x = (target_threshold - lin_int) / lin_slope
            if c_x > pts[-1][0]:
                crossing = c_x
        return MultiScaleSlopeReport(
            n_points=len(pts),
            target_threshold=target_threshold,
            linear_slope=lin_slope,
            log_slope=log_slope,
            first_val=first_v,
            last_val=last_v,
            monotone_decreasing=mono_dec,
            below_threshold_at_end=below_end,
            law_of_small_numbers_risk=lsn_risk,
            extrapolated_crossing_scale=crossing,
        )


@dataclass(frozen=True)
class WuScreeningReport:
    """Comprehensive `#594` screening verdict across dual FoilGates, champions, and sub-critical shells."""

    hypothesis_name: str
    horizon: int
    wu_report: FoilReport
    mod3_report: FoilReport
    champion_fp_count: int
    champion_fp_seeds: Tuple[int, ...]
    nonperiodic_3x1_counts: Tuple[int, ...]
    nonperiodic_3x1_fps: int
    foil1a_symmetric: bool
    foil1d_coupled: bool
    slope_report: Optional[MultiScaleSlopeReport]

    @property
    def overall_passed(self) -> bool:
        return (
            self.wu_report.verdict == Verdict.PASSED
            and self.mod3_report.verdict == Verdict.PASSED
            and self.champion_fp_count == 0
            and self.foil1d_coupled
            and (self.slope_report is None or not self.slope_report.law_of_small_numbers_risk)
        )

    def to_summary_dict(self) -> Dict[str, object]:
        return {
            "hypothesis_name": self.hypothesis_name,
            "horizon": self.horizon,
            "overall_passed": self.overall_passed,
            "wu_verdict": self.wu_report.verdict.value,
            "wu_killed_count": len(self.wu_report.killed_by),
            "wu_killed_by": self.wu_report.killed_by,
            "mod3_verdict": self.mod3_report.verdict.value,
            "mod3_killed_count": len(self.mod3_report.killed_by),
            "mod3_killed_by": self.mod3_report.killed_by,
            "champion_fp_count": self.champion_fp_count,
            "champion_fp_seeds": self.champion_fp_seeds,
            "nonperiodic_3x1_counts": self.nonperiodic_3x1_counts,
            "nonperiodic_3x1_fps": self.nonperiodic_3x1_fps,
            "foil1a_symmetric": self.foil1a_symmetric,
            "foil1d_coupled": self.foil1d_coupled,
            "slope": self.slope_report.to_summary_dict() if self.slope_report is not None else None,
        }

    def to_dead_end_skeleton(self, de_id: str, tempting_idea: str) -> str:
        """Format a sober, em-dash-free British-spelling `DE-XXXX` catalogue entry skeleton."""
        wu_k = ", ".join(self.wu_report.killed_by) if self.wu_report.killed_by else "none"
        m3_k = ", ".join(self.mod3_report.killed_by) if self.mod3_report.killed_by else "none"
        return (
            f"### `{de_id}`: {self.hypothesis_name} (Wu-Horizon Screening Refutation)\n"
            f"- **Date & Probe:** `2026-12-19` | `wall1_lab wu-screen` (`{self.hypothesis_name}`) | "
            f"`wu_killed = {len(self.wu_report.killed_by)}/16 ({wu_k})`, "
            f"`mod3_killed = {len(self.mod3_report.killed_by)}/26 ({m3_k})`, "
            f"`champ_fp = {self.champion_fp_count}`, `foil1a_sym = {self.foil1a_symmetric}`, "
            f"`foil1d_coupled = {self.foil1d_coupled}`\n"
            f"- **Tempting Idea:** {tempting_idea}\n"
            f"- **Exact Counterexample / Kill Mechanism:** Automated `#594` dual-gate screening flagged "
            f"`wu_verdict={self.wu_report.verdict.value}`, `mod3_verdict={self.mod3_report.verdict.value}`, "
            f"`champ_fp={self.champion_fp_count}`, and `nonperiodic_3x1_fps={self.nonperiodic_3x1_fps}`.\n"
            f"- **Hard Rule:** Do not promote `{self.hypothesis_name}` to Lean 4 without resolving every "
            f"listed witness and verifying non-tautological behaviour across `L >= 6B`."
        )

    def to_rust_sieve_treadmill_json(
        self,
        proposal_name: str,
        summary: str,
        lean_module: str,
    ) -> Dict[str, object]:
        """Export a JSON payload compatible with `rust_sieve treadmill-audit`."""
        return {
            "proposal_name": proposal_name,
            "summary": summary,
            "target_lean_module": lean_module,
            "is_universal_for_all": True,
            "uses_finite_horizon_bump": False,
            "assumes_unproven_equivalence": not self.overall_passed,
            "passes_foil_gate_wu16": self.wu_report.verdict == Verdict.PASSED,
            "passes_foil_gate_mod3_26": self.mod3_report.verdict == Verdict.PASSED,
            "champion_false_positives": self.champion_fp_count,
            "foil1d_coupled": self.foil1d_coupled,
        }

    @staticmethod
    def to_candidate_spec_json(
        family: str,
        ansatz_class: str,
        ansatz_claim: str,
        kind: Dict[str, object],
        ansatz_structure: Optional[Dict[str, object]] = None,
    ) -> Dict[str, object]:
        """Export a `CandidateSpec` JSON object matching `collatz_invariant_sieve` schema."""
        return {
            "family": family,
            "ansatz_class": ansatz_class,
            "ansatz_structure": ansatz_structure if ansatz_structure is not None else {"operator": "wu_594", "threshold": 1},
            "ansatz_claim": ansatz_claim,
            "kind": kind,
        }


@dataclass(frozen=True)
class WuScreeningHarness:
    """Unified `#594` screening harness executing dual FoilGates, champion checks, and slope audits."""

    horizon: int = 600
    max_record_bits: int = 14
    shell_bits: int = 8
    mults: Tuple[int, ...] = (2, 4, 6)

    def screen(
        self,
        hypothesis: Hypothesis,
        slope_points: Optional[Sequence[Tuple[float, float]]] = None,
        target_threshold: float = 1.0,
    ) -> WuScreeningReport:
        """Screen `hypothesis` across `wu_horizon`, `mod3_26`, real `3x+1` champions, and sub-critical shells."""
        wu_gate = build_wu_horizon_foil_gate(horizon=self.horizon)
        mod3_gate = build_mod3_augmented_26_foil_gate()
        wu_rep = wu_gate.screen(hypothesis)
        mod3_rep = mod3_gate.screen(hypothesis)

        sieve = ResidueClassSieve.build(window_bits=min(10, self.max_record_bits), a_val=3, c_val=1)
        scan = WuRecordScanner(sieve=sieve, l_cap=self.horizon).scan_champions_sieved(max_x=1 << self.max_record_bits)
        champs: Tuple[Tuple[int, int], ...] = scan["champions"]  # type: ignore[assignment]
        fp_seeds = tuple(
            map(
                lambda xd: xd[0],
                filter(
                    lambda xd: xd[1] >= 6 and hypothesis.applies(ShortcutMap(3, 1).orbit(xd[0], xd[1])),
                    champs,
                ),
            )
        )

        np_map = Foil26BenchmarkRunner.scan_nonperiodic_survivors(
            hyp=hypothesis,
            shell_bits=self.shell_bits,
            mults=self.mults,
            maps=((3, 1),),
            use_explicit_shell=False,
        )
        np_counts, np_fps = np_map[(3, 1)]

        # Foil 1a sign-symmetry check: compare action on genuine 3x+1 champion 27 vs. 3x-1 orbit at 5.
        sym_pos = hypothesis.applies(ShortcutMap(3, 1).orbit(27, 58))
        sym_neg = hypothesis.applies(ShortcutMap(3, -1).orbit(5, self.horizon))
        foil1a_sym = bool(sym_pos == sym_neg)

        # Foil 1d coupling check: must not forbid (x0=1, c=2^L - 1) if expected to survive Wu gate.
        f1d_cases = tuple(filter(lambda r: r.foil_family == "Foil1d_LargePosC", wu_rep.case_results))
        foil1d_coupled = all(map(lambda r: r.passed, f1d_cases))

        slope_rep = (
            MultiScaleSlopeAuditor.audit(slope_points, target_threshold=target_threshold)
            if slope_points is not None
            else None
        )
        return WuScreeningReport(
            hypothesis_name=hypothesis.name,
            horizon=self.horizon,
            wu_report=wu_rep,
            mod3_report=mod3_rep,
            champion_fp_count=len(fp_seeds),
            champion_fp_seeds=fp_seeds,
            nonperiodic_3x1_counts=np_counts,
            nonperiodic_3x1_fps=np_fps,
            foil1a_symmetric=foil1a_sym,
            foil1d_coupled=foil1d_coupled,
            slope_report=slope_rep,
        )


def _reference_wu_hypotheses() -> Tuple[Hypothesis, ...]:
    """Return compact reference hypotheses illustrating `#594` gate behaviour."""
    h_x0_only = FunctionalHypothesis(
        "WuX0OnlyFloor",
        lambda orb: orb.map.a == 3 and orb.map.c > 0 and orb.in_strict_ballot and orb.horizon >= 60 and orb.x0 < 20,
    )
    h_coupled_pos = AllOfHypothesis(
        "WuCoupledPosFloor",
        (
            FunctionalHypothesis("PosOddA3", lambda orb: orb.map.a == 3 and orb.map.c > 0),
            FunctionalHypothesis("WuHorizon", lambda orb: orb.horizon >= 600 and orb.in_strict_ballot),
            FunctionalHypothesis("CoupledXc", lambda orb: orb.x0 + orb.map.c < 200),
        ),
    )
    h_neg_blind = AnyOfHypothesis(
        "SignBlindBallot",
        (
            FunctionalHypothesis("A3Strict", lambda orb: orb.map.a == 3 and orb.in_strict_ballot and orb.horizon >= 50),
        ),
    )
    return (h_x0_only, h_coupled_pos, h_neg_blind)


@dataclass(frozen=True)
class WuHypothesisHarnessAnalyzer:
    """Frozen OOP facade for `#594` hypothesis combinators, slope auditing, and screening."""

    horizon: int = 600
    max_record_bits: int = 14

    def screen(
        self,
        hypothesis: Hypothesis,
        slope_points: Optional[Sequence[Tuple[float, float]]] = None,
        target_threshold: float = 1.0,
    ) -> WuScreeningReport:
        return WuScreeningHarness(
            horizon=self.horizon,
            max_record_bits=self.max_record_bits,
        ).screen(hypothesis, slope_points=slope_points, target_threshold=target_threshold)

    def benchmark_reference_suite(self, export_rust_json: bool = False) -> Dict[str, object]:
        harness = WuScreeningHarness(horizon=self.horizon, max_record_bits=self.max_record_bits)
        hyps = _reference_wu_hypotheses()
        reports = tuple(map(lambda h: harness.screen(h), hyps))
        rows = tuple(map(lambda r: r.to_summary_dict(), reports))
        out: Dict[str, object] = {
            "horizon": self.horizon,
            "max_record_bits": self.max_record_bits,
            "n_hypotheses": len(rows),
            "rows": rows,
        }
        if export_rust_json:
            out["rust_treadmill_exports"] = tuple(
                map(
                    lambda r: r.to_rust_sieve_treadmill_json(
                        proposal_name=r.hypothesis_name,
                        summary=f"Automated #594 screen for {r.hypothesis_name}",
                        lean_module="CollatzAnalytic.PositiveOffsetCycleExitAndResidueDictionaryCore",
                    ),
                    reports,
                )
            )
        return out


__all__ = [
    "AllOfHypothesis",
    "AnyOfHypothesis",
    "FunctionalHypothesis",
    "MultiScaleSlopeAuditor",
    "MultiScaleSlopeReport",
    "NegatedHypothesis",
    "WuHypothesisHarnessAnalyzer",
    "WuScreeningHarness",
    "WuScreeningReport",
]

# APAF Bioinformatics | wu_hypothesis_harness.py | Approved | 2026-12-19
