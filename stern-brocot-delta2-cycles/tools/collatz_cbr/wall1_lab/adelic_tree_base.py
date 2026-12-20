"""Unified Gate-6 OOP base hierarchy, screening funnels, & configs for Adelic Pruned-Tree tools.

Merges `adelic_tree_scanner_base.py` and `adelic_tree_cancellation_base.py` into a single
modular foundation:
- `Gate6MultiProjectionOperator(ABC)`: single `__init_subclass__` guard requiring `>= 2`
  distinct coupled projections on every concrete subclass.
- `AbstractScreeningFunnel(ABC)`: shared Stages 1-2, `MultiScaleSlopeAuditor` Law-of-Small-Numbers
  audit, and disposition counting.
- `CandidateScreeningFunnel` (5-stage) & `CancellationScreeningFunnel` (6-stage + `NonTautologyGuard`
  + Gate `D7` random null check).
- `AdelicTreeScanner`, `TreeCancellationFinder`, & `AdelicTreeTechniqueEngine`.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from functools import reduce
from itertools import chain
from typing import Dict, Tuple

from .adelic_tree_geometry import AdelicPrunedTree
from .post598_workbench_base import WorkbenchConfig
from .wu_hypothesis_harness import MultiScaleSlopeAuditor

VALID_SCAN_MODES: Tuple[str, ...] = ("all", "fork-phase", "diff", "syzygy", "corridor")
VALID_FINDING_STATUSES: Tuple[str, ...] = (
    "SURVIVED_FUNNEL",
    "KILLED_SMALL_L_MIRAGE",
    "KILLED_FOIL_SYMMETRIC",
    "DIAGNOSTIC_ONLY",
)
VALID_CANCELLATION_MODES: Tuple[str, ...] = (
    "all",
    "fork-comm",
    "cyclotomic",
    "inter-motif",
    "sibling-elim",
)
VALID_TECHNIQUE_MODES: Tuple[str, ...] = (
    "all",
    "boundary-neut",
    "signed-kernel",
    "carry-monoid",
    "bidir-mitm",
)
VALID_CANCELLATION_DISPOSITIONS: Tuple[str, ...] = (
    "SURVIVED_FUNNEL",
    "KILLED_TAUTOLOGY",
    "KILLED_SMALL_L_MIRAGE",
    "KILLED_FOIL_SYMMETRIC",
    "DIAGNOSTIC_ONLY",
)
KNOWN_TAUTOLOGY_TAGS: Tuple[str, ...] = (
    "conservation_2tx_eq_3mz_cC",
    "re_im_reflection_split_de0263",
    "v2_dyadic_haar_shell_de0263",
    "ray_grouped_a3v_de0264",
    "modulus_reflection_symmetry",
)


class Gate6MultiProjectionOperator(ABC):
    """Single root ABC enforcing Gate 6 (`>= 2` distinct coupled projections)."""

    coupled_projections: Tuple[str, ...] = ()
    _abstract_gate6: bool = True

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        is_abs = (
            cls.__dict__.get("_abstract_gate6", False)
            or cls.__dict__.get("_abstract_scanner", False)
            or cls.__dict__.get("_abstract_coupler", False)
        )
        if is_abs:
            return
        all_abs_names = set(
            chain.from_iterable(
                map(lambda b: getattr(b, "__abstractmethods__", ()), cls.__mro__[1:])
            )
        )
        own_abs = any(map(lambda v: bool(getattr(v, "__isabstractmethod__", False)), cls.__dict__.values()))
        still_abs = any(
            map(lambda name: bool(getattr(getattr(cls, name, None), "__isabstractmethod__", False)), all_abs_names)
        )
        if own_abs or still_abs:
            return
        distinct = set(cls.coupled_projections)
        if len(distinct) < 2:
            raise TypeError(
                f"{cls.__name__} violates Gate 6: {cls.__mro__[1].__name__} requires "
                f">= 2 distinct projections, got {sorted(distinct)}"
            )


@dataclass(frozen=True)
class AdelicTreeScanConfig(WorkbenchConfig):
    """Immutable configuration shared across all Adelic Pruned-Tree scanners."""

    horizons: Tuple[int, ...] = (8, 10, 12)
    foil_specs: Tuple[Tuple[str, int, int], ...] = (
        ("3x+1", 3, 1),
        ("3x-1", 3, -1),
        ("3x+5", 3, 5),
        ("5x+1", 5, 1),
    )
    motif_depth: int = 2
    corridor_horizon: int = 40
    beam_width: int = 48
    max_syzygy_rows: int = 24
    target_rs: Tuple[int, ...] = (1, 3, 5, 7, 15)
    mode: str = "all"


@dataclass(frozen=True)
class AdelicTreeCancellationConfig(WorkbenchConfig):
    """Immutable configuration shared across all 4 tree algebraic cancellation finders."""

    horizons: Tuple[int, ...] = (8, 10, 12, 14)
    foil_specs: Tuple[Tuple[str, int, int], ...] = (
        ("3x+1", 3, 1),
        ("3x-1", 3, -1),
        ("3x+5", 3, 5),
        ("3x-23", 3, -23),
        ("5x+1", 5, 1),
    )
    corridor_horizon: int = 60
    beam_width: int = 64
    target_rs: Tuple[int, ...] = (1, 3, 5, 7, 15)
    max_sibling_rows: int = 24
    mode: str = "all"

    def to_scan_config(self) -> AdelicTreeScanConfig:
        return AdelicTreeScanConfig(
            horizons=self.horizons,
            foil_specs=self.foil_specs,
            corridor_horizon=self.corridor_horizon,
            beam_width=self.beam_width,
            target_rs=self.target_rs,
            mode="all",
        )


@dataclass(frozen=True)
class AdelicTreeTechniqueConfig(WorkbenchConfig):
    """Immutable configuration shared across all 4 post-`#610`/`DE-0268` technique engines."""

    horizons: Tuple[int, ...] = (8, 10, 12, 14)
    dag_horizons: Tuple[int, ...] = (12, 24, 40, 80, 120)
    foil_specs: Tuple[Tuple[str, int, int], ...] = (
        ("3x+1", 3, 1),
        ("3x-1", 3, -1),
        ("3x+5", 3, 5),
        ("3x-23", 3, -23),
        ("5x+1", 5, 1),
    )
    corridor_horizon: int = 60
    beam_width: int = 48
    target_y_max: int = 64
    mode: str = "all"

    def to_scan_config(self) -> AdelicTreeScanConfig:
        return AdelicTreeScanConfig(
            horizons=self.horizons,
            foil_specs=self.foil_specs,
            corridor_horizon=self.corridor_horizon,
            beam_width=self.beam_width,
            mode="all",
        )


@dataclass(frozen=True)
class TreeScanContext:
    """Immutable cache sharing pre-built `AdelicPrunedTree` objects across scanners & engines."""

    config: AdelicTreeScanConfig
    trees: Tuple[Tuple[Tuple[int, int, int], AdelicPrunedTree], ...]

    @classmethod
    def build(cls, config: AdelicTreeScanConfig) -> TreeScanContext:
        keys = tuple(
            chain.from_iterable(
                map(
                    lambda h_len: tuple(
                        map(lambda spec: (int(h_len), int(spec[1]), int(spec[2])), config.foil_specs)
                    ),
                    config.horizons,
                )
            )
        )
        uniq_keys = tuple(sorted(set(keys)))

        def _acc(
            acc_pairs: Tuple[Tuple[Tuple[int, int, int], AdelicPrunedTree], ...],
            key: Tuple[int, int, int],
        ) -> Tuple[Tuple[Tuple[int, int, int], AdelicPrunedTree], ...]:
            h_len, a_v, c_v = key
            return acc_pairs + ((key, AdelicPrunedTree.build(h_len, a_v, c_v)),)

        return cls(config=config, trees=reduce(_acc, uniq_keys, ()))

    def get_tree(self, horizon_l: int, a_val: int = 3, c_val: int = 1) -> AdelicPrunedTree:
        target = (int(horizon_l), int(a_val), int(c_val))
        match = next(filter(lambda kv: kv[0] == target, self.trees), None)
        if match is not None:
            return match[1]
        return AdelicPrunedTree.build(target[0], target[1], target[2])


@dataclass(frozen=True)
class ScannerFinding:
    """Immutable candidate finding emitted by any `AdelicTreeScanner`."""

    finding_id: str
    scanner_name: str
    coupled_projections: Tuple[str, ...]
    description: str
    persists_across_horizons: bool
    separates_3x_plus_1_from_foils: bool
    quantitative_series: Tuple[Tuple[float, float], ...]
    exact_viols: int
    status: str
    evidence: Dict[str, object]

    def to_dict(self) -> Dict[str, object]:
        return {
            "finding_id": self.finding_id,
            "scanner_name": self.scanner_name,
            "coupled_projections": list(self.coupled_projections),
            "description": self.description,
            "persists_across_horizons": self.persists_across_horizons,
            "separates_3x_plus_1_from_foils": self.separates_3x_plus_1_from_foils,
            "quantitative_series": list(map(lambda xy: [xy[0], xy[1]], self.quantitative_series)),
            "exact_viols": self.exact_viols,
            "status": self.status,
            "evidence": dict(self.evidence),
        }


@dataclass(frozen=True)
class ScanComponentReport:
    """Immutable typed report returned by a single concrete `AdelicTreeScanner`."""

    scanner_name: str
    coupled_projections: Tuple[str, ...]
    exact_viols: int
    findings: Tuple[ScannerFinding, ...]
    metrics: Dict[str, object]

    def to_dict(self) -> Dict[str, object]:
        return {
            "scanner_name": self.scanner_name,
            "coupled_projections": list(self.coupled_projections),
            "exact_viols": self.exact_viols,
            "findings": list(map(lambda f: f.to_dict(), self.findings)),
            "metrics": dict(self.metrics),
        }


@dataclass(frozen=True)
class CancellationCandidate:
    """Immutable candidate emitted by any `TreeCancellationFinder` or `AdelicTreeTechniqueEngine`."""

    candidate_id: str
    finder_name: str
    coupled_projections: Tuple[str, ...]
    target_wall: str
    description: str
    symbolic_identity: str
    exact_viols: int
    is_tautological: bool
    tautology_reason: str
    persists_across_horizons: bool
    separates_aperiodic_foils: bool
    beats_random_null: bool
    quantitative_series: Tuple[Tuple[float, float], ...]
    status: str
    evidence: Dict[str, object]

    def to_dict(self) -> Dict[str, object]:
        return {
            "candidate_id": self.candidate_id,
            "finder_name": self.finder_name,
            "coupled_projections": list(self.coupled_projections),
            "target_wall": self.target_wall,
            "description": self.description,
            "symbolic_identity": self.symbolic_identity,
            "exact_viols": self.exact_viols,
            "is_tautological": self.is_tautological,
            "tautology_reason": self.tautology_reason,
            "persists_across_horizons": self.persists_across_horizons,
            "separates_aperiodic_foils": self.separates_aperiodic_foils,
            "beats_random_null": self.beats_random_null,
            "quantitative_series": list(map(lambda xy: [xy[0], xy[1]], self.quantitative_series)),
            "status": self.status,
            "evidence": dict(self.evidence),
        }

    def to_scanner_finding(self) -> ScannerFinding:
        mapped_status = (
            "SURVIVED_FUNNEL"
            if self.status == "SURVIVED_FUNNEL"
            else (
                "DIAGNOSTIC_ONLY"
                if self.status == "DIAGNOSTIC_ONLY"
                else (
                    "KILLED_FOIL_SYMMETRIC"
                    if self.status in ("KILLED_FOIL_SYMMETRIC", "KILLED_TAUTOLOGY")
                    else "KILLED_SMALL_L_MIRAGE"
                )
            )
        )
        return ScannerFinding(
            finding_id=self.candidate_id,
            scanner_name=self.finder_name,
            coupled_projections=self.coupled_projections,
            description=self.description,
            persists_across_horizons=self.persists_across_horizons,
            separates_3x_plus_1_from_foils=self.separates_aperiodic_foils,
            quantitative_series=self.quantitative_series,
            exact_viols=self.exact_viols,
            status=mapped_status,
            evidence=dict(self.evidence),
        )


@dataclass(frozen=True)
class CancellationComponentReport:
    """Immutable typed report returned by a single finder or technique engine."""

    finder_name: str
    coupled_projections: Tuple[str, ...]
    exact_viols: int
    candidates: Tuple[CancellationCandidate, ...]
    metrics: Dict[str, object]

    def to_dict(self) -> Dict[str, object]:
        return {
            "finder_name": self.finder_name,
            "coupled_projections": list(self.coupled_projections),
            "exact_viols": self.exact_viols,
            "candidates": list(map(lambda c: c.to_dict(), self.candidates)),
            "metrics": dict(self.metrics),
        }


class AdelicTreeScanner(Gate6MultiProjectionOperator):
    """Gate-6 enforcing ABC for automated Adelic Pruned-Tree scanners."""

    scanner_name: str = ""
    _abstract_scanner: bool = True

    @abstractmethod
    def scan(self, ctx: TreeScanContext) -> ScanComponentReport:
        """Execute automated tree scanning on `ctx` and return a typed report."""


class TreeCancellationFinder(AdelicTreeScanner):
    """Gate-6 enforcing ABC for tree-inspired algebraic cancellation finders."""

    _abstract_scanner: bool = True

    @abstractmethod
    def find_cancellations(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeCancellationConfig,
    ) -> CancellationComponentReport:
        """Execute algebraic cancellation search on `ctx` under `cfg`."""

    def scan(self, ctx: TreeScanContext) -> ScanComponentReport:
        cfg = AdelicTreeCancellationConfig(
            horizons=ctx.config.horizons,
            foil_specs=ctx.config.foil_specs,
            corridor_horizon=ctx.config.corridor_horizon,
            beam_width=ctx.config.beam_width,
            target_rs=ctx.config.target_rs,
        )
        rep = self.find_cancellations(ctx, cfg)
        return ScanComponentReport(
            scanner_name=rep.finder_name,
            coupled_projections=rep.coupled_projections,
            exact_viols=rep.exact_viols,
            findings=tuple(map(lambda c: c.to_scanner_finding(), rep.candidates)),
            metrics=rep.metrics,
        )


class AdelicTreeTechniqueEngine(Gate6MultiProjectionOperator):
    """Gate-6 enforcing ABC for post-`#610`/`DE-0268` Collatz technique engines."""

    technique_name: str = ""
    target_wall: str = ""
    _abstract_gate6: bool = True

    @abstractmethod
    def evaluate(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeTechniqueConfig,
    ) -> CancellationComponentReport:
        """Run this technique on `ctx` under `cfg` and return screened candidates."""


@dataclass(frozen=True)
class NonTautologyGuard:
    """Rejects known trivial restatements and closed Haar/ray tautology signatures."""

    blocked_tags: Tuple[str, ...] = KNOWN_TAUTOLOGY_TAGS

    def inspect(self, candidate: CancellationCandidate) -> Tuple[bool, str]:
        if candidate.is_tautological:
            return (True, candidate.tautology_reason or "flagged_by_finder")
        raw_tags = candidate.evidence.get("tautology_tags", ())
        tags = tuple(map(str, raw_tags)) if isinstance(raw_tags, (tuple, list)) else ()
        hit_tag = next(filter(lambda t: t in self.blocked_tags, tags), None)
        if hit_tag is not None:
            return (True, f"blocked_tautology_tag:{hit_tag}")
        cid_low = candidate.candidate_id.lower()
        ident_low = candidate.symbolic_identity.lower()
        if "re_im_reflection" in cid_low or "v2_haar_shell" in cid_low:
            return (True, "blocked_de0263_haar_reflection_split")
        if "ray_grouped_a3v" in cid_low:
            return (True, "blocked_de0264_ray_grouping")
        if "2^t * x = 3^m * z + c * c_t" in ident_low and "elim" not in cid_low:
            return (True, "blocked_defining_conservation_identity")
        return (False, "")


class AbstractScreeningFunnel(ABC):
    """Shared Template Method base auditing Gate 6, exact violations, and multi-scale slopes."""

    target_threshold: float = 1.0

    def _audit_slope(
        self,
        series: Tuple[Tuple[float, float], ...],
    ) -> Tuple[Dict[str, object] | None, bool]:
        if len(series) < 2:
            return (None, False)
        slope_rep = MultiScaleSlopeAuditor.audit(series, target_threshold=self.target_threshold)
        return (slope_rep.to_summary_dict(), bool(slope_rep.law_of_small_numbers_risk))

    @staticmethod
    def _base_gates(
        coupled_projections: Tuple[str, ...],
        exact_viols: int,
    ) -> Tuple[bool, bool]:
        return (len(set(coupled_projections)) >= 2, exact_viols == 0)


@dataclass(frozen=True)
class CandidateScreeningFunnel(AbstractScreeningFunnel):
    """Pure-functional 5-stage sieve rejecting single-shadow, small-L, and foil-blind hits."""

    target_threshold: float = 1.0

    def screen_finding(self, finding: ScannerFinding) -> ScannerFinding:
        gate6_ok, exact_ok = self._base_gates(finding.coupled_projections, finding.exact_viols)
        persists_ok = bool(finding.persists_across_horizons)
        foil_ok = bool(finding.separates_3x_plus_1_from_foils)
        slope_dict, lsn_risk = self._audit_slope(finding.quantitative_series)
        ev = dict(finding.evidence)
        ev["funnel_stages"] = {
            "stage1_gate6_ok": gate6_ok,
            "stage2_exact_ok": exact_ok,
            "stage3_persists_ok": persists_ok,
            "stage4_foil_sep_ok": foil_ok,
            "stage5_lsn_risk": lsn_risk,
            "stage5_slope": slope_dict,
        }
        if finding.status == "DIAGNOSTIC_ONLY":
            new_status = "DIAGNOSTIC_ONLY"
        elif not gate6_ok or not exact_ok or not persists_ok or lsn_risk:
            new_status = "KILLED_SMALL_L_MIRAGE" if (gate6_ok and exact_ok) else "KILLED_FOIL_SYMMETRIC"
        elif not foil_ok:
            new_status = "KILLED_FOIL_SYMMETRIC"
        else:
            new_status = "SURVIVED_FUNNEL"
        return ScannerFinding(
            finding_id=finding.finding_id,
            scanner_name=finding.scanner_name,
            coupled_projections=finding.coupled_projections,
            description=finding.description,
            persists_across_horizons=finding.persists_across_horizons,
            separates_3x_plus_1_from_foils=finding.separates_3x_plus_1_from_foils,
            quantitative_series=finding.quantitative_series,
            exact_viols=finding.exact_viols,
            status=new_status,
            evidence=ev,
        )

    def screen_all(self, findings: Tuple[ScannerFinding, ...]) -> Dict[str, object]:
        screened = tuple(map(self.screen_finding, findings))
        count_of = lambda st: sum(map(lambda f: 1 if f.status == st else 0, screened))
        return {
            "total": len(screened),
            "survived": count_of("SURVIVED_FUNNEL"),
            "killed_mirage": count_of("KILLED_SMALL_L_MIRAGE"),
            "killed_foil_symmetric": count_of("KILLED_FOIL_SYMMETRIC"),
            "diagnostic_only": count_of("DIAGNOSTIC_ONLY"),
            "screened_findings": tuple(map(lambda f: f.to_dict(), screened)),
        }


@dataclass(frozen=True)
class CancellationScreeningFunnel(AbstractScreeningFunnel):
    """Pure-functional 6-stage sieve adding `NonTautologyGuard` and Gate `D7` random null check."""

    target_threshold: float = 1.0
    guard: NonTautologyGuard = NonTautologyGuard()

    def screen_candidate(self, candidate: CancellationCandidate) -> CancellationCandidate:
        gate6_ok, exact_ok = self._base_gates(candidate.coupled_projections, candidate.exact_viols)
        is_taut, taut_reason = self.guard.inspect(candidate)
        taut_ok = not is_taut
        persists_ok = bool(candidate.persists_across_horizons)
        foil_ok = bool(candidate.separates_aperiodic_foils)
        null_ok = bool(candidate.beats_random_null)
        slope_dict, lsn_risk = self._audit_slope(candidate.quantitative_series)
        ev = dict(candidate.evidence)
        ev["funnel_stages"] = {
            "stage1_gate6_ok": gate6_ok,
            "stage2_exact_ok": exact_ok,
            "stage3_non_tautology_ok": taut_ok,
            "stage3_tautology_reason": taut_reason,
            "stage4_persists_ok": persists_ok,
            "stage4_lsn_risk": lsn_risk,
            "stage4_slope": slope_dict,
            "stage5_aperiodic_foil_sep_ok": foil_ok,
            "stage6_beats_random_null_ok": null_ok,
        }
        if candidate.status == "DIAGNOSTIC_ONLY" and taut_ok:
            new_status = "DIAGNOSTIC_ONLY"
        elif not taut_ok:
            new_status = "KILLED_TAUTOLOGY"
        elif not gate6_ok or not exact_ok or not persists_ok or lsn_risk:
            new_status = "KILLED_SMALL_L_MIRAGE" if (gate6_ok and exact_ok) else "KILLED_FOIL_SYMMETRIC"
        elif not foil_ok or not null_ok:
            new_status = "KILLED_FOIL_SYMMETRIC"
        else:
            new_status = "SURVIVED_FUNNEL"
        return CancellationCandidate(
            candidate_id=candidate.candidate_id,
            finder_name=candidate.finder_name,
            coupled_projections=candidate.coupled_projections,
            target_wall=candidate.target_wall,
            description=candidate.description,
            symbolic_identity=candidate.symbolic_identity,
            exact_viols=candidate.exact_viols,
            is_tautological=is_taut,
            tautology_reason=taut_reason,
            persists_across_horizons=candidate.persists_across_horizons,
            separates_aperiodic_foils=candidate.separates_aperiodic_foils,
            beats_random_null=candidate.beats_random_null,
            quantitative_series=candidate.quantitative_series,
            status=new_status,
            evidence=ev,
        )

    def screen_all(self, candidates: Tuple[CancellationCandidate, ...]) -> Dict[str, object]:
        screened = tuple(map(self.screen_candidate, candidates))
        count_of = lambda st: sum(map(lambda c: 1 if c.status == st else 0, screened))
        return {
            "total": len(screened),
            "survived": count_of("SURVIVED_FUNNEL"),
            "killed_tautology": count_of("KILLED_TAUTOLOGY"),
            "killed_mirage": count_of("KILLED_SMALL_L_MIRAGE"),
            "killed_foil_symmetric": count_of("KILLED_FOIL_SYMMETRIC"),
            "diagnostic_only": count_of("DIAGNOSTIC_ONLY"),
            "screened_candidates": tuple(map(lambda c: c.to_dict(), screened)),
        }


__all__ = [
    "AbstractScreeningFunnel",
    "AdelicTreeCancellationConfig",
    "AdelicTreeScanConfig",
    "AdelicTreeScanner",
    "AdelicTreeTechniqueConfig",
    "AdelicTreeTechniqueEngine",
    "CancellationCandidate",
    "CancellationComponentReport",
    "CancellationScreeningFunnel",
    "CandidateScreeningFunnel",
    "Gate6MultiProjectionOperator",
    "KNOWN_TAUTOLOGY_TAGS",
    "NonTautologyGuard",
    "ScanComponentReport",
    "ScannerFinding",
    "TreeCancellationFinder",
    "TreeScanContext",
    "VALID_CANCELLATION_DISPOSITIONS",
    "VALID_CANCELLATION_MODES",
    "VALID_FINDING_STATUSES",
    "VALID_SCAN_MODES",
    "VALID_TECHNIQUE_MODES",
]

# APAF Bioinformatics | adelic_tree_base.py | Approved | 2026-12-20
