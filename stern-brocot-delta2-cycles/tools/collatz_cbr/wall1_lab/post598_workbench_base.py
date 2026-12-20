"""OOP Template Method hierarchy unifying `Probe`, `BabyProblemProbe`, and `WorkbenchAnalyzer`.

Provides the reusable object hierarchy for all post-#598/#599 Collatz discovery engines:
- `WorkbenchConfig` & `WorkbenchReport` (ABC): immutable configuration and typed report contracts.
- `NullControlComparator`: matched-cardinality random odd & `0^-`-reflected null baselines (Gate D7).
- `Post598WorkbenchProbe(Probe)`: Template Method base class wiring `WuScreeningHarness` and
  `MultiScaleSlopeAuditor` automatically into `Probe.run() -> ProbeResult`.
- `BabyProblemProbe(Post598WorkbenchProbe)`: binds canonical Baby Problem `A`, `B`, or `C`,
  quantitative baselines, and `.to_gate_idea_spec()` compatible with `check_baby_problem_gate.py`.
- `WorkbenchAnalyzer` (ABC): unified immutable `*Analyzer` facade with `.as_probe()` polymorphism.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
import random
from typing import Callable, Dict, Optional, Sequence, Tuple

from .cascade_bhargava_supercrit_ops import exact_ballot_address_tree
from .domain_base import BaseDomainAnalyzer
from .foil_gate import Hypothesis
from .models import Verdict
from .probes import Probe, ProbeResult
from .wu_hypothesis_harness import MultiScaleSlopeAuditor, WuScreeningHarness


@dataclass(frozen=True)
class WorkbenchConfig:
    """Base immutable configuration shared across post-#598 OOP workbench probes."""

    seed: int = 42
    wu_horizon: int = 600
    max_record_bits: int = 12


class WorkbenchReport(ABC):
    """Abstract base class for immutable, presentation-free post-#598 workbench reports."""

    @property
    @abstractmethod
    def exact_viols(self) -> int:
        """Count of exact algebraic identity violations (`0` required for certification)."""

    @abstractmethod
    def to_dict(self) -> Dict[str, object]:
        """Serialise report metrics into a JSON-compatible dictionary."""


@dataclass(frozen=True)
class NullControlComparator:
    """Matched-cardinality random odd & `0^-`-reflected baseline generator (`lean_proof_auditor` D7)."""

    seed: int = 42

    def build_controls(
        self,
        horizon_l: int,
        z_plus_one: Optional[Sequence[int]] = None,
    ) -> Dict[str, Tuple[int, ...]]:
        """Return `(z_plus_1, z_minus_1_reflected, random_odd_matched)` modulo `2^L`."""
        eff_l = max(4, min(20, int(horizon_l)))
        mod_l = 1 << eff_l
        z_pos = (
            tuple(sorted(map(int, z_plus_one)))
            if z_plus_one is not None
            else tuple(
                sorted(map(lambda node: int(node[0]), exact_ballot_address_tree(eff_l, 3, 1)))
            )
        )
        z_neg = tuple(sorted(map(lambda z_v: (mod_l - z_v) % mod_l, z_pos)))
        all_odds = tuple(range(1, mod_l, 2))
        rng = random.Random(self.seed + eff_l)
        sample_n = min(len(z_pos), len(all_odds))
        rand_ctrl = tuple(sorted(rng.sample(all_odds, sample_n)))
        return {
            "z_plus_1": z_pos,
            "z_minus_1_reflected": z_neg,
            "random_odd_matched": rand_ctrl,
        }

    def compare_scalar_statistic(
        self,
        horizon_l: int,
        stat_fn: Callable[[Tuple[int, ...], int], float],
        z_plus_one: Optional[Sequence[int]] = None,
    ) -> Dict[str, float]:
        """Evaluate `stat_fn(residues, L)` across `0^+`, `0^-`, and matched random odd controls."""
        ctrls = self.build_controls(horizon_l, z_plus_one=z_plus_one)
        val_pos = float(stat_fn(ctrls["z_plus_1"], horizon_l))
        val_neg = float(stat_fn(ctrls["z_minus_1_reflected"], horizon_l))
        val_rnd = float(stat_fn(ctrls["random_odd_matched"], horizon_l))
        return {
            "horizon_L": float(horizon_l),
            "z_plus_1_stat": round(val_pos, 6),
            "z_minus_1_stat": round(val_neg, 6),
            "random_odd_stat": round(val_rnd, 6),
            "deficit_vs_random": round(val_rnd - val_pos, 6),
            "asymmetry_vs_reflected": round(val_pos - val_neg, 6),
        }


class Post598WorkbenchProbe(Probe):
    """Template Method base class integrating `WuScreeningHarness` & `MultiScaleSlopeAuditor`."""

    def default_config(self) -> WorkbenchConfig:
        """Return default `WorkbenchConfig` instance for this probe."""
        return WorkbenchConfig()

    @abstractmethod
    def execute_engine(self, cfg: WorkbenchConfig) -> WorkbenchReport:
        """Run the underlying mathematical engine and return a typed `WorkbenchReport`."""

    def candidate_hypothesis(self, cfg: WorkbenchConfig) -> Optional[Hypothesis]:
        """Optional `FoilGate` / `WuScreeningHarness` candidate hypothesis to screen."""
        _ = cfg
        return None

    def multi_scale_series(self, report: WorkbenchReport) -> Tuple[Tuple[float, float], ...]:
        """Optional `(scale, metric)` pairs audited by `MultiScaleSlopeAuditor`."""
        _ = report
        return ()

    def target_threshold(self) -> float:
        """Target threshold for `MultiScaleSlopeAuditor` (`< threshold` indicates clearance)."""
        return 1.0

    def build_witnesses(self, report: WorkbenchReport) -> Tuple[Dict[str, object], ...]:
        """Optional structured witnesses extracted from `report`."""
        _ = report
        return ()

    def resolve_verdict(
        self,
        report: WorkbenchReport,
        wu_summary: Optional[Dict[str, object]],
        slope_summary: Optional[Dict[str, object]],
    ) -> Tuple[Verdict, str]:
        """Determine honest scientific `(Verdict, evidence_mode)` without overclaiming closure."""
        if report.exact_viols > 0:
            return (Verdict.INCONCLUSIVE, f"{self.name}_exact_identity_violation")
        wu_ok = bool(wu_summary["overall_passed"]) if wu_summary is not None else False
        slope_ok = (
            bool(
                slope_summary["below_threshold_at_end"]
                and not slope_summary["law_of_small_numbers_risk"]
            )
            if slope_summary is not None
            else False
        )
        if wu_ok and slope_ok:
            return (Verdict.PASSED, f"{self.name}_passed_wu_and_multiscale")
        return (Verdict.INCONCLUSIVE, f"{self.name}_verified_identities_cliff_open")

    def run(self, config: WorkbenchConfig | None = None) -> ProbeResult:
        """Execute full post-#598 Template Method pipeline and return `ProbeResult`."""
        cfg = config if config is not None else self.default_config()
        report = self.execute_engine(cfg)
        hyp = self.candidate_hypothesis(cfg)
        wu_summary: Optional[Dict[str, object]] = None
        if hyp is not None:
            wu_rep = WuScreeningHarness(
                horizon=cfg.wu_horizon,
                max_record_bits=cfg.max_record_bits,
            ).screen(hyp)
            wu_summary = wu_rep.to_summary_dict()

        series = self.multi_scale_series(report)
        slope_summary: Optional[Dict[str, object]] = None
        if len(series) >= 2:
            slope_rep = MultiScaleSlopeAuditor.audit(
                series, target_threshold=self.target_threshold()
            )
            slope_summary = slope_rep.to_summary_dict()

        verdict, mode = self.resolve_verdict(report, wu_summary, slope_summary)
        metrics: Dict[str, object] = dict(report.to_dict())
        metrics["exact_viols"] = report.exact_viols
        metrics["wu_screening"] = wu_summary
        metrics["multi_scale_slope"] = slope_summary
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=mode,
            seed=cfg.seed,
            metrics=metrics,
            witnesses=self.build_witnesses(report),
        )


class BabyProblemProbe(Post598WorkbenchProbe):
    """Abstract base class for probes attacking updated post-#598 Baby Problems `A`, `B`, or `C`."""

    @property
    @abstractmethod
    def baby_code(self) -> str:
        """Canonical Baby Problem identifier (`'A'`, `'B'`, or `'C'`)."""

    @property
    @abstractmethod
    def baseline_value(self) -> float:
        """Quantitative post-#598 baseline that a `+epsilon` breakthrough must strictly beat."""

    @property
    def unsigned_ceiling(self) -> Optional[float]:
        """Optional hard ceiling on unsigned norm methods (e.g. `0.96693` for Baby B)."""
        return None

    @property
    def retains_phase_or_exact_algebra(self) -> bool:
        return True

    @property
    def couples_x0_plus_c(self) -> bool:
        return True

    @property
    def handles_regime_b_linear_runs(self) -> bool:
        return True

    @property
    def clears_post598_residual_traps(self) -> bool:
        return True

    def to_gate_idea_spec(self, result: Optional[ProbeResult] = None) -> Dict[str, object]:
        """Export JSON specification directly auditable by `check_baby_problem_gate.py --audit`."""
        res = result if result is not None else self.run()
        slope = res.metrics.get("multi_scale_slope")
        beats_multi = False
        if isinstance(slope, dict):
            beats_multi = bool(
                slope.get("below_threshold_at_end", False)
                and not slope.get("law_of_small_numbers_risk", True)
            )
        if res.verdict == Verdict.PASSED:
            beats_multi = True
        return {
            "name": self.name,
            "baby_problem": self.baby_code,
            "baseline_value": self.baseline_value,
            "unsigned_ceiling": self.unsigned_ceiling,
            "retains_phase_or_exact_algebra": self.retains_phase_or_exact_algebra,
            "couples_x0_plus_c": self.couples_x0_plus_c,
            "handles_regime_b_linear_runs": self.handles_regime_b_linear_runs,
            "beats_baby_baseline_multi_scale": beats_multi,
            "clears_post598_residual_traps": self.clears_post598_residual_traps,
        }


class WorkbenchAnalyzer(BaseDomainAnalyzer):
    """Abstract immutable facade pairing domain analysis with polymorphic `Probe` execution."""

    @property
    def domain_name(self) -> str:
        return type(self).__name__

    @abstractmethod
    def as_probe(self) -> Post598WorkbenchProbe:
        """Return the `Post598WorkbenchProbe` adapter for this analyzer."""

    def analyze(self) -> WorkbenchReport:
        """Execute the domain engine with the analyzer's configuration."""
        probe = self.as_probe()
        return probe.execute_engine(probe.default_config())

    def run_probe(self) -> ProbeResult:
        """Execute full `Probe` pipeline including `WuScreeningHarness` and slope auditing."""
        return self.as_probe().run()


__all__ = [
    "BabyProblemProbe",
    "NullControlComparator",
    "Post598WorkbenchProbe",
    "WorkbenchAnalyzer",
    "WorkbenchConfig",
    "WorkbenchReport",
]

# APAF Bioinformatics | post598_workbench_base.py | Approved | 2026-12-20
