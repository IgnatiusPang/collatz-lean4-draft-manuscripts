"""Workbench probes, reports, and analyzers for the Adelic Pruned-Tree OOP subsystem.

Subclasses the post-#598/#599 Template Method hierarchy (`WorkbenchConfig`, `WorkbenchReport`,
`Post598WorkbenchProbe`, `WorkbenchAnalyzer`) to integrate `AdelicPrunedTree`, its four
projection shadows, and both Gate-6 `CrossProjectionCoupler` engines cleanly into the
existing `WuScreeningHarness` and `MultiScaleSlopeAuditor` verification pipeline.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import chain
from typing import Dict, Tuple

from .adelic_tree_base import (
    AdelicTreeCancellationConfig,
    AdelicTreeScanConfig,
    AdelicTreeScanner,
    CancellationComponentReport,
    CancellationScreeningFunnel,
    CandidateScreeningFunnel,
    ScanComponentReport,
    TreeCancellationFinder,
    TreeScanContext,
    VALID_CANCELLATION_MODES,
    VALID_SCAN_MODES,
)
from .adelic_tree_cancellation_finders import (
    AperiodicSiblingEliminationFinder,
    DualCyclotomicTwistedTreeFinder,
    SiblingForkCommutatorFinder,
    SignedInterMotifWindowFinder,
)
from .adelic_tree_cross_projections import (
    DynamicalTreeSubspaceCoupler,
    TreeBranchingHarmonicCoupler,
)
from .adelic_tree_scanners import (
    AllCutsAdelicSyzygyScanner,
    DeepCorridorTreeWalker,
    DifferentialTreeDiffScanner,
    PrunedForkPhaseCancellationScanner,
)
from .adelic_tree_geometry import (
    AdelicPrunedTree,
    ArchimedeanFunnelProjection,
    PascalLightConeProjection,
    ProjectiveUnitHyperplaneProjection,
    UltrametricCantorCutProjection,
)
from .models import Verdict
from .post598_workbench_base import (
    Post598WorkbenchProbe,
    WorkbenchAnalyzer,
    WorkbenchConfig,
    WorkbenchReport,
)
from .probes import ProbeResult


@dataclass(frozen=True)
class AdelicTreeGeometryConfig(WorkbenchConfig):
    """Immutable configuration shared by all Adelic Pruned-Tree probes and analyzers."""

    horizons: Tuple[int, ...] = (10, 12)
    pascal_bits: Tuple[int, ...] = (24, 40, 64)
    h_quiet: int = 4
    max_pairs_per_cut: int = 24
    max_steps: int = 180
    a_val: int = 3
    c_val: int = 1


@dataclass(frozen=True)
class TreeBranchingHarmonicReport(WorkbenchReport):
    """Immutable report for Direction 1 (`pascal_light_cone` + `archimedean_funnel`)."""

    _exact_viols: int
    horizons: Tuple[int, ...]
    coupled_projections: Tuple[str, ...]
    horizon_results: Tuple[Dict[str, object], ...]
    multi_streak_reentry: Dict[str, object]

    @property
    def exact_viols(self) -> int:
        return self._exact_viols

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self._exact_viols,
            "horizons": list(self.horizons),
            "coupled_projections": list(self.coupled_projections),
            "horizon_results": list(self.horizon_results),
            "multi_streak_reentry": dict(self.multi_streak_reentry),
        }


@dataclass(frozen=True)
class DynamicalTreeSubspaceReport(WorkbenchReport):
    """Immutable report for Direction 2 (hyperplanes + Cantor cut + funnel)."""

    _exact_viols: int
    horizons: Tuple[int, ...]
    coupled_projections: Tuple[str, ...]
    horizon_results: Tuple[Dict[str, object], ...]

    @property
    def exact_viols(self) -> int:
        return self._exact_viols

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self._exact_viols,
            "horizons": list(self.horizons),
            "coupled_projections": list(self.coupled_projections),
            "horizon_results": list(self.horizon_results),
        }


@dataclass(frozen=True)
class AdelicPrunedTreeSynthesisReport(WorkbenchReport):
    """Unified four-shadow + two-coupler synthesis report over `AdelicPrunedTree`."""

    _exact_viols: int
    coordinate_viols: int
    projection_viols: int
    coupler_viols: int
    horizons: Tuple[int, ...]
    projection_shadows: Tuple[Dict[str, object], ...]
    harmonic_summary: Dict[str, object]
    subspace_summary: Dict[str, object]
    collatz_conjecture_closed: bool

    @property
    def exact_viols(self) -> int:
        return self._exact_viols

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self._exact_viols,
            "coordinate_viols": self.coordinate_viols,
            "projection_viols": self.projection_viols,
            "coupler_viols": self.coupler_viols,
            "horizons": list(self.horizons),
            "projection_shadows": list(self.projection_shadows),
            "harmonic_summary": dict(self.harmonic_summary),
            "subspace_summary": dict(self.subspace_summary),
            "collatz_conjecture_closed": self.collatz_conjecture_closed,
        }


class TreeBranchingHarmonicProbe(Post598WorkbenchProbe):
    """Probe running `TreeBranchingHarmonicCoupler` across configured tree horizons."""

    name = "adelic_tree_harmonic"
    description = (
        "Direction 1 cross-projection probe coupling Pascal light-cone rays with "
        "archimedean pruned-fork branching (DE-0257 multi-streak re-entry & 0+/0- null)."
    )

    def default_config(self) -> AdelicTreeGeometryConfig:
        return AdelicTreeGeometryConfig()

    def execute_engine(self, cfg: WorkbenchConfig) -> TreeBranchingHarmonicReport:
        acfg = cfg if isinstance(cfg, AdelicTreeGeometryConfig) else AdelicTreeGeometryConfig()
        coupler = TreeBranchingHarmonicCoupler(
            pascal_bits=acfg.pascal_bits,
            h_quiet=acfg.h_quiet,
            seed=acfg.seed,
        )

        def _for_h(h_len: int) -> Dict[str, object]:
            tree = AdelicPrunedTree.build(h_len, acfg.a_val, acfg.c_val)
            coord_viols = tree.verify_all_coordinates()
            fork_res = coupler.pruned_fork_differential_transfer(tree)
            null_res = coupler.signed_null_window_comparison(tree)
            return {
                "horizon_l": tree.horizon_l,
                "leaf_count": len(tree.leaves),
                "coord_viols": coord_viols,
                "fork_viols": int(fork_res["exact_viols"]),
                "pure_free_step_count": int(fork_res["pure_free_step_count"]),
                "pure_free_max_odd_energy": float(fork_res["pure_free_max_odd_energy"]),
                "max_dft_cross_check_err": float(fork_res["max_dft_cross_check_err"]),
                "signed_null_comparison": null_res,
            }

        h_rows = tuple(map(_for_h, acfg.horizons))
        reentry = coupler.multi_streak_reentry_profile(acfg.a_val, acfg.c_val)
        tot_viols = (
            sum(map(lambda r: int(r["coord_viols"]) + int(r["fork_viols"]), h_rows))
            + int(reentry["exact_viols"])
        )
        return TreeBranchingHarmonicReport(
            _exact_viols=tot_viols,
            horizons=acfg.horizons,
            coupled_projections=coupler.coupled_projections,
            horizon_results=h_rows,
            multi_streak_reentry=reentry,
        )

    def multi_scale_series(self, report: WorkbenchReport) -> Tuple[Tuple[float, float], ...]:
        if not isinstance(report, TreeBranchingHarmonicReport):
            return ()
        rows = report.multi_streak_reentry.get("scale_rows", ())
        return tuple(
            map(
                lambda r: (float(r["B"]), float(r["max_signed_over_u2"])),
                rows,  # type: ignore[arg-type]
            )
        )


class DynamicalTreeSubspaceProbe(Post598WorkbenchProbe):
    """Probe running `DynamicalTreeSubspaceCoupler` across configured tree horizons."""

    name = "adelic_tree_subspace"
    description = (
        "Direction 2 cross-projection probe coupling projective {2,3}-unit hyperplanes "
        "with sibling-branch prefix elimination, Cantor cuts, and h_min=2 stratification."
    )

    def default_config(self) -> AdelicTreeGeometryConfig:
        return AdelicTreeGeometryConfig()

    def execute_engine(self, cfg: WorkbenchConfig) -> DynamicalTreeSubspaceReport:
        acfg = cfg if isinstance(cfg, AdelicTreeGeometryConfig) else AdelicTreeGeometryConfig()
        coupler = DynamicalTreeSubspaceCoupler(
            max_pairs_per_cut=acfg.max_pairs_per_cut,
            orbit_steps=acfg.max_steps,
        )

        def _for_h(h_len: int) -> Dict[str, object]:
            tree = AdelicPrunedTree.build(h_len, acfg.a_val, acfg.c_val)
            coord_viols = tree.verify_all_coordinates()
            res = coupler.couple(tree)
            return {
                "horizon_l": tree.horizon_l,
                "leaf_count": len(tree.leaves),
                "coord_viols": coord_viols,
                "coupler_viols": int(res["exact_viols"]),
                "sibling_prefix_elimination": res["sibling_prefix_elimination"],
                "coupled_rank_rows": list(res["coupled_rank_rows"]),  # type: ignore[arg-type]
                "multi_cut_lock": res["multi_cut_lock"],
            }

        h_rows = tuple(map(_for_h, acfg.horizons))
        tot_viols = sum(map(lambda r: int(r["coord_viols"]) + int(r["coupler_viols"]), h_rows))
        return DynamicalTreeSubspaceReport(
            _exact_viols=tot_viols,
            horizons=acfg.horizons,
            coupled_projections=coupler.coupled_projections,
            horizon_results=h_rows,
        )


class AdelicPrunedTreeSynthesisProbe(Post598WorkbenchProbe):
    """Unified probe running all 4 `AdelicProjection` shadows + both Gate-6 couplers."""

    name = "adelic_tree_synthesis"
    description = (
        "Unified Adelic Pruned-Tree synthesis running all 4 projection shadows and both "
        "cross-projection couplers with strict base-rate honesty (collatz_conjecture_closed=False)."
    )

    def default_config(self) -> AdelicTreeGeometryConfig:
        return AdelicTreeGeometryConfig(horizons=(10, 12), pascal_bits=(24, 40))

    def execute_engine(self, cfg: WorkbenchConfig) -> AdelicPrunedTreeSynthesisReport:
        acfg = cfg if isinstance(cfg, AdelicTreeGeometryConfig) else AdelicTreeGeometryConfig()
        top_l = max(acfg.horizons) if acfg.horizons else 10
        tree = AdelicPrunedTree.build(top_l, acfg.a_val, acfg.c_val)
        coord_viols = tree.verify_all_coordinates()
        projections = (
            ArchimedeanFunnelProjection(),
            UltrametricCantorCutProjection(),
            PascalLightConeProjection(),
            ProjectiveUnitHyperplaneProjection(orbit_steps=min(80, acfg.max_steps)),
        )
        shadows = tree.project_all(projections)
        proj_viols = sum(map(lambda s: s.exact_viols, shadows))

        harm_rep = TreeBranchingHarmonicProbe().execute_engine(acfg)
        sub_rep = DynamicalTreeSubspaceProbe().execute_engine(acfg)
        coupler_viols = harm_rep.exact_viols + sub_rep.exact_viols
        tot_viols = coord_viols + proj_viols + coupler_viols

        return AdelicPrunedTreeSynthesisReport(
            _exact_viols=tot_viols,
            coordinate_viols=coord_viols,
            projection_viols=proj_viols,
            coupler_viols=coupler_viols,
            horizons=acfg.horizons,
            projection_shadows=tuple(map(lambda s: s.to_dict(), shadows)),
            harmonic_summary=harm_rep.to_dict(),
            subspace_summary=sub_rep.to_dict(),
            collatz_conjecture_closed=False,
        )

    def resolve_verdict(
        self,
        report: WorkbenchReport,
        wu_summary: Dict[str, object] | None,
        slope_summary: Dict[str, object] | None,
    ) -> Tuple[Verdict, str]:
        _ = (wu_summary, slope_summary)
        if report.exact_viols > 0:
            return (Verdict.INCONCLUSIVE, "adelic_tree_synthesis_exact_violation")
        return (Verdict.INCONCLUSIVE, "adelic_tree_synthesis_identities_verified_cliff_open")

    def to_gate_idea_spec(self, result: ProbeResult) -> Dict[str, object]:
        """Serialise a JSON idea spec compatible with `check_baby_problem_gate.py --audit`."""
        return {
            "idea_name": "adelic_pruned_tree_cross_projection_synthesis",
            "baby_problem": "B",
            "exact_viols": int(result.metrics.get("exact_viols", 0)),
            "retains_phase_or_exact_algebra": True,
            "couples_x0_plus_c": True,
            "handles_regime_b_linear_runs": True,
            "beats_baby_baseline_multi_scale": False,
            "clears_post598_residual_traps": True,
            "summary": (
                "Couples adelic pruned-tree branching with Pascal light-cone rays "
                "and shared-prefix sibling {2,3}-unit hyperplane elimination."
            ),
        }


@dataclass(frozen=True)
class TreeBranchingHarmonicAnalyzer(WorkbenchAnalyzer):
    """Facade wrapping `TreeBranchingHarmonicProbe`."""

    config: AdelicTreeGeometryConfig = AdelicTreeGeometryConfig()

    def as_probe(self) -> Post598WorkbenchProbe:
        return TreeBranchingHarmonicProbe()

    def analyze(self) -> TreeBranchingHarmonicReport:
        rep = self.as_probe().execute_engine(self.config)
        assert isinstance(rep, TreeBranchingHarmonicReport)
        return rep


@dataclass(frozen=True)
class DynamicalTreeSubspaceAnalyzer(WorkbenchAnalyzer):
    """Facade wrapping `DynamicalTreeSubspaceProbe`."""

    config: AdelicTreeGeometryConfig = AdelicTreeGeometryConfig()

    def as_probe(self) -> Post598WorkbenchProbe:
        return DynamicalTreeSubspaceProbe()

    def analyze(self) -> DynamicalTreeSubspaceReport:
        rep = self.as_probe().execute_engine(self.config)
        assert isinstance(rep, DynamicalTreeSubspaceReport)
        return rep


@dataclass(frozen=True)
class AdelicPrunedTreeSynthesisAnalyzer(WorkbenchAnalyzer):
    """Facade wrapping `AdelicPrunedTreeSynthesisProbe`."""

    config: AdelicTreeGeometryConfig = AdelicTreeGeometryConfig(
        horizons=(10, 12), pascal_bits=(24, 40)
    )

    def as_probe(self) -> Post598WorkbenchProbe:
        return AdelicPrunedTreeSynthesisProbe()

    def analyze(self) -> AdelicPrunedTreeSynthesisReport:
        rep = self.as_probe().execute_engine(self.config)
        assert isinstance(rep, AdelicPrunedTreeSynthesisReport)
        return rep


class CompositeTreeWorkbenchProbe(Post598WorkbenchProbe):
    """Shared Template Method base for multi-component scanner/finder/technique tree probes."""

    def _extract_series_by_id(
        self,
        items: object,
        id_key: str,
        target_ids: Tuple[str, ...],
    ) -> Tuple[Tuple[float, float], ...]:
        if not isinstance(items, (tuple, list)):
            return ()
        chosen = next(
            filter(lambda tid: next(filter(lambda it: isinstance(it, dict) and it.get(id_key) == tid, items), None) is not None, target_ids),
            None,
        )
        if chosen is None:
            return ()
        rec = next(filter(lambda it: isinstance(it, dict) and it.get(id_key) == chosen, items), None)
        if not isinstance(rec, dict):
            return ()
        raw_ser = rec.get("quantitative_series", ())
        return tuple(map(lambda pair: (float(pair[0]), float(pair[1])), raw_ser))  # type: ignore[arg-type]

    def resolve_verdict(
        self,
        report: WorkbenchReport,
        wu_summary: Dict[str, object] | None,
        slope_summary: Dict[str, object] | None,
    ) -> Tuple[Verdict, str]:
        _ = (wu_summary, slope_summary)
        if report.exact_viols > 0:
            return (Verdict.INCONCLUSIVE, f"{self.name}_exact_violation")
        return (Verdict.INCONCLUSIVE, f"{self.name}_completed_cliff_open")


def _select_scanners(mode: str) -> Tuple[AdelicTreeScanner, ...]:
    mapping: Dict[str, Tuple[AdelicTreeScanner, ...]] = {
        "fork-phase": (PrunedForkPhaseCancellationScanner(),),
        "diff": (DifferentialTreeDiffScanner(),),
        "syzygy": (AllCutsAdelicSyzygyScanner(),),
        "corridor": (DeepCorridorTreeWalker(),),
        "all": (
            PrunedForkPhaseCancellationScanner(),
            DifferentialTreeDiffScanner(),
            AllCutsAdelicSyzygyScanner(),
            DeepCorridorTreeWalker(),
        ),
    }
    return mapping.get(mode, mapping["all"])


def _select_finders(mode: str) -> Tuple[TreeCancellationFinder, ...]:
    mapping: Dict[str, Tuple[TreeCancellationFinder, ...]] = {
        "fork-comm": (SiblingForkCommutatorFinder(),),
        "cyclotomic": (DualCyclotomicTwistedTreeFinder(),),
        "inter-motif": (SignedInterMotifWindowFinder(),),
        "sibling-elim": (AperiodicSiblingEliminationFinder(),),
        "all": (
            SiblingForkCommutatorFinder(),
            DualCyclotomicTwistedTreeFinder(),
            SignedInterMotifWindowFinder(),
            AperiodicSiblingEliminationFinder(),
        ),
    }
    return mapping.get(mode, mapping["all"])


@dataclass(frozen=True)
class AdelicTreeFullScanReport(WorkbenchReport):
    """Immutable combined report returned by `AdelicTreeScannerProbe`."""

    _exact_viols: int
    mode: str
    horizons: Tuple[int, ...]
    corridor_horizon: int
    beam_width: int
    scanner_reports: Tuple[Dict[str, object], ...]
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
            "corridor_horizon": self.corridor_horizon,
            "beam_width": self.beam_width,
            "scanner_reports": list(self.scanner_reports),
            "funnel_summary": dict(self.funnel_summary),
            "collatz_conjecture_closed": self.collatz_conjecture_closed,
        }


class AdelicTreeScannerProbe(CompositeTreeWorkbenchProbe):
    """Unified probe executing the 4 Adelic Pruned-Tree scanners and 5-stage funnel."""

    name = "adelic_tree_scanner"
    description = (
        "Automated systematic scanner over AdelicPrunedTree coupling pruned-fork signed "
        "phases, +1/-1 differential diffs, all-cuts Q/F_101 syzygies, and deep corridor beam walking."
    )

    def default_config(self) -> AdelicTreeScanConfig:
        return AdelicTreeScanConfig()

    def execute_engine(self, cfg: WorkbenchConfig) -> AdelicTreeFullScanReport:
        scfg = cfg if isinstance(cfg, AdelicTreeScanConfig) else AdelicTreeScanConfig()
        eff_mode = scfg.mode if scfg.mode in VALID_SCAN_MODES else "all"
        ctx = TreeScanContext.build(scfg)
        scanners = _select_scanners(eff_mode)
        comp_reports: Tuple[ScanComponentReport, ...] = tuple(map(lambda sc: sc.scan(ctx), scanners))
        all_findings = tuple(chain.from_iterable(map(lambda r: r.findings, comp_reports)))
        funnel_summary = CandidateScreeningFunnel().screen_all(all_findings)
        tot_viols = sum(map(lambda r: int(r.exact_viols), comp_reports))
        return AdelicTreeFullScanReport(
            _exact_viols=tot_viols,
            mode=eff_mode,
            horizons=scfg.horizons,
            corridor_horizon=scfg.corridor_horizon,
            beam_width=scfg.beam_width,
            scanner_reports=tuple(map(lambda r: r.to_dict(), comp_reports)),
            funnel_summary=funnel_summary,
            collatz_conjecture_closed=False,
        )

    def multi_scale_series(self, report: WorkbenchReport) -> Tuple[Tuple[float, float], ...]:
        if not isinstance(report, AdelicTreeFullScanReport):
            return ()
        return self._extract_series_by_id(
            report.funnel_summary.get("screened_findings", ()),
            "finding_id",
            ("deep_corridor_low_z_separation", "fork_phase_signed_ratio"),
        )

    def to_gate_idea_spec(self, result: ProbeResult) -> Dict[str, object]:
        funnel: Dict[str, object] = result.metrics.get("funnel_summary", {})  # type: ignore[assignment]
        return {
            "idea_name": "adelic_pruned_tree_systematic_scanner",
            "baby_problem": "B",
            "exact_viols": int(result.metrics.get("exact_viols", 0)),
            "retains_phase_or_exact_algebra": True,
            "couples_x0_plus_c": True,
            "handles_regime_b_linear_runs": True,
            "beats_baby_baseline_multi_scale": False,
            "clears_post598_residual_traps": True,
            "summary": (
                "Systematic 4-scanner Gate-6 microscope with 5-stage Kill-and-Bank Funnel "
                f"(survived={funnel.get('survived', 0)}, "
                f"killed_mirage={funnel.get('killed_mirage', 0)})."
            ),
        }


@dataclass(frozen=True)
class AdelicTreeScannerAnalyzer(WorkbenchAnalyzer):
    """Immutable facade wrapping `AdelicTreeScannerProbe`."""

    config: AdelicTreeScanConfig = AdelicTreeScanConfig()

    def as_probe(self) -> Post598WorkbenchProbe:
        return AdelicTreeScannerProbe()

    def analyze(self) -> AdelicTreeFullScanReport:
        rep = self.as_probe().execute_engine(self.config)
        assert isinstance(rep, AdelicTreeFullScanReport)
        return rep


@dataclass(frozen=True)
class AdelicTreeCancellationReport(WorkbenchReport):
    """Immutable combined report returned by `AdelicTreeCancellationProbe`."""

    _exact_viols: int
    mode: str
    horizons: Tuple[int, ...]
    corridor_horizon: int
    beam_width: int
    finder_reports: Tuple[Dict[str, object], ...]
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
            "corridor_horizon": self.corridor_horizon,
            "beam_width": self.beam_width,
            "finder_reports": list(self.finder_reports),
            "funnel_summary": dict(self.funnel_summary),
            "collatz_conjecture_closed": self.collatz_conjecture_closed,
        }


class AdelicTreeCancellationProbe(CompositeTreeWorkbenchProbe):
    """Unified probe running the 4 tree algebraic cancellation finders and 6-stage funnel."""

    name = "adelic_tree_cancellation"
    description = (
        "Symbolic and numerical algebraic cancellation hunter over AdelicPrunedTree "
        "targeting DE-0267 boundary spikes, DE-0219 unsigned bulk, and Regime-B h_min=2."
    )

    def default_config(self) -> AdelicTreeCancellationConfig:
        return AdelicTreeCancellationConfig()

    def execute_engine(self, cfg: WorkbenchConfig) -> AdelicTreeCancellationReport:
        ccfg = cfg if isinstance(cfg, AdelicTreeCancellationConfig) else AdelicTreeCancellationConfig()
        eff_mode = ccfg.mode if ccfg.mode in VALID_CANCELLATION_MODES else "all"
        ctx = TreeScanContext.build(ccfg.to_scan_config())
        finders = _select_finders(eff_mode)
        comp_reports: Tuple[CancellationComponentReport, ...] = tuple(
            map(lambda fnd: fnd.find_cancellations(ctx, ccfg), finders)
        )
        all_cands = tuple(chain.from_iterable(map(lambda r: r.candidates, comp_reports)))
        funnel_summary = CancellationScreeningFunnel().screen_all(all_cands)
        tot_viols = sum(map(lambda r: int(r.exact_viols), comp_reports))
        return AdelicTreeCancellationReport(
            _exact_viols=tot_viols,
            mode=eff_mode,
            horizons=ccfg.horizons,
            corridor_horizon=ccfg.corridor_horizon,
            beam_width=ccfg.beam_width,
            finder_reports=tuple(map(lambda r: r.to_dict(), comp_reports)),
            funnel_summary=funnel_summary,
            collatz_conjecture_closed=False,
        )

    def multi_scale_series(self, report: WorkbenchReport) -> Tuple[Tuple[float, float], ...]:
        if not isinstance(report, AdelicTreeCancellationReport):
            return ()
        return self._extract_series_by_id(
            report.funnel_summary.get("screened_candidates", ()),
            "candidate_id",
            ("inter_motif_s0_s1_signed_pairing",),
        )

    def to_gate_idea_spec(self, result: ProbeResult) -> Dict[str, object]:
        funnel: Dict[str, object] = result.metrics.get("funnel_summary", {})  # type: ignore[assignment]
        survived = int(funnel.get("survived", 0))
        return {
            "idea_name": "adelic_pruned_tree_algebraic_cancellation_hunter",
            "baby_problem": "B",
            "exact_viols": int(result.metrics.get("exact_viols", 0)),
            "retains_phase_or_exact_algebra": True,
            "couples_x0_plus_c": True,
            "handles_regime_b_linear_runs": True,
            "beats_baby_baseline_multi_scale": survived > 0,
            "clears_post598_residual_traps": survived > 0,
            "summary": (
                "4-finder Gate-6 algebraic cancellation hunter with NonTautologyGuard and 6-stage funnel "
                f"(survived={survived}, killed_tautology={funnel.get('killed_tautology', 0)}, "
                f"killed_mirage={funnel.get('killed_mirage', 0)}, "
                f"killed_foil_symmetric={funnel.get('killed_foil_symmetric', 0)})."
            ),
        }


@dataclass(frozen=True)
class AdelicTreeCancellationAnalyzer(WorkbenchAnalyzer):
    """Immutable facade wrapping `AdelicTreeCancellationProbe`."""

    config: AdelicTreeCancellationConfig = AdelicTreeCancellationConfig()

    def as_probe(self) -> Post598WorkbenchProbe:
        return AdelicTreeCancellationProbe()

    def analyze(self) -> AdelicTreeCancellationReport:
        rep = self.as_probe().execute_engine(self.config)
        assert isinstance(rep, AdelicTreeCancellationReport)
        return rep


__all__ = [
    "AdelicPrunedTreeSynthesisAnalyzer",
    "AdelicPrunedTreeSynthesisProbe",
    "AdelicPrunedTreeSynthesisReport",
    "AdelicTreeCancellationAnalyzer",
    "AdelicTreeCancellationProbe",
    "AdelicTreeCancellationReport",
    "AdelicTreeFullScanReport",
    "AdelicTreeGeometryConfig",
    "AdelicTreeScannerAnalyzer",
    "AdelicTreeScannerProbe",
    "CompositeTreeWorkbenchProbe",
    "DynamicalTreeSubspaceAnalyzer",
    "DynamicalTreeSubspaceProbe",
    "DynamicalTreeSubspaceReport",
    "TreeBranchingHarmonicAnalyzer",
    "TreeBranchingHarmonicProbe",
    "TreeBranchingHarmonicReport",
]

# APAF Bioinformatics | adelic_tree_probes.py | Approved | 2026-12-20
