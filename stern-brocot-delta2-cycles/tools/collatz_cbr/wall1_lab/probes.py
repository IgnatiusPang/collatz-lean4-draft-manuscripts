"""Layer 7 Probe ABC, ProbeResult, HomogeneityProbe, and thin Layer 1-4 adapters."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
import json
import math
from typing import Dict, Tuple

from ..literature_probes import fast_prime_factors
from ..superlog_and_lattice_probes import lll_reduce
from .models import Orbit, ParityWord, Verdict
from .symbolic import HAS_SYMPY, analyze_homogeneity, shifted_defect_symbolic

if HAS_SYMPY:
    import sympy as sp
else:  # pragma: no cover - verified via dual-interpreter runs
    sp = None


@dataclass(frozen=True)
class ProbeResult:
    """Typed, presentation-free output returned by every Layer 7 Probe."""

    probe_name: str
    verdict: Verdict
    evidence_mode: str
    seed: int | None
    metrics: Dict[str, object]
    witnesses: Tuple[Dict[str, object], ...] = ()

    def to_dict(self) -> Dict[str, object]:
        return {
            "probe_name": self.probe_name,
            "verdict": self.verdict.value,
            "evidence_mode": self.evidence_mode,
            "seed": self.seed,
            "metrics": self.metrics,
            "witnesses": list(self.witnesses),
        }

    def to_json(self, indent: int = 2) -> str:
        return json.dumps(self.to_dict(), indent=indent)

    def to_dead_end_skeleton(self, de_id: str = "DE-XXXX", date_str: str = "2026-12-18") -> str:
        """Format a structured markdown skeleton ready for DEAD_ENDS_AND_TREADMILL_CATALOGUE.md."""
        witness_preview = json.dumps(self.witnesses[:2]) if self.witnesses else "{}"
        metrics_preview = json.dumps(self.metrics)
        return (
            f"### `{de_id}`: <Concise Title for {self.probe_name}>\n"
            f"- **Date & Probe:** `{date_str}` | `cbr.py lab` (`{self.probe_name}`, mode=`{self.evidence_mode}`, "
            f"verdict=`{self.verdict.value}`, seed=`{self.seed}`) | Ledger ID: N/A\n"
            f"- **Tempting Idea:** <State the falsified universal Wall 1 hypothesis>\n"
            f"- **Exact Counterexample / Kill Mechanism:** Metrics `{metrics_preview}`; "
            f"witnesses `{witness_preview}`.\n"
            f"- **Hard Rule:** Do **not** formalise or re-probe this obstruction class in Lean 4 "
            f"until a mechanism breaks the recorded counterexample.\n"
        )


class Probe(ABC):
    """Abstract base class for modular Wall 1 computational/symbolic probes."""

    @property
    @abstractmethod
    def name(self) -> str:
        """Unique probe identifier."""

    @abstractmethod
    def run(self, config: object | None = None) -> ProbeResult:
        """Execute the probe and return a structured ProbeResult."""


@dataclass(frozen=True)
class HomogeneityProbeConfig:
    """Configuration for Direction 1 dual-mode (x0, c) homogeneity screening."""

    seed: int = 42
    sample_count: int = 24
    symbolic_runs: Tuple[int, ...] = (2, 2, 3)


class HomogeneityProbe(Probe):
    """Direction 1 probe checking symbolic + numeric (x0, c) scaling homogeneity."""

    @property
    def name(self) -> str:
        return "homogeneity_probe"

    def run(self, config: HomogeneityProbeConfig | None = None) -> ProbeResult:
        cfg = config if config is not None else HomogeneityProbeConfig()

        if HAS_SYMPY:
            x0, c, yL = sp.symbols("x0 c yL")
            linear_defect_expr = (1 << 5) * (yL + c) - (3 ** 3) * (x0 + c) - c * 10
            archimedean_expr = (x0 + c) - (1 << 8)
        else:
            linear_defect_expr = None
            archimedean_expr = None

        rep_homogeneous = analyze_homogeneity(
            name="shifted_linear_defect_identity",
            sympy_expr=linear_defect_expr,
            numeric_fn=lambda x, c_v: 32 * ((3 * x + c_v) // 2 + c_v) - 3 * (x + c_v) - 16 * c_v,
            seed=cfg.seed,
            sample_count=cfg.sample_count,
        )
        rep_arch = analyze_homogeneity(
            name="offset_dominance_box_bound",
            sympy_expr=archimedean_expr,
            numeric_fn=lambda x, c_v: (x + abs(c_v)) < (1 << 10),
            seed=cfg.seed,
            sample_count=cfg.sample_count,
        )
        rep_mult = analyze_homogeneity(
            name="primitive_coprime_filter",
            sympy_expr=None,
            numeric_fn=lambda x, c_v: math.gcd(abs(x), abs(c_v)) == 1,
            seed=cfg.seed,
            sample_count=cfg.sample_count,
        )
        rep_both = analyze_homogeneity(
            name="archimedean_plus_primitive_guard",
            sympy_expr=None,
            numeric_fn=lambda x, c_v: (x > 100 * abs(c_v)) and (math.gcd(abs(x), abs(c_v)) == 1),
            seed=cfg.seed,
            sample_count=cfg.sample_count,
        )

        reports = (rep_homogeneous, rep_arch, rep_mult, rep_both)
        all_separated = (
            rep_homogeneous.is_homogeneous
            and (not rep_arch.is_homogeneous)
            and (not rep_mult.is_homogeneous)
            and (not rep_both.is_homogeneous)
        )
        verdict = Verdict.PASSED if all_separated else Verdict.KILLED
        symbolic_demo = shifted_defect_symbolic(cfg.symbolic_runs)
        param_demo = shifted_defect_symbolic(None)
        evidence_mode = "dual_sympy_and_numeric" if HAS_SYMPY else "numeric_only_no_sympy"

        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=evidence_mode,
            seed=cfg.seed,
            metrics={
                "has_sympy": HAS_SYMPY,
                "reports": [r.to_dict() for r in reports],
                "shifted_defect_parametric": param_demo,
                "shifted_defect_concrete": symbolic_demo,
            },
            witnesses=(),
        )


def legacy_carry_snapshot(orbit: Orbit) -> Dict[str, object]:
    """Thin adapter exposing Layer 1 carry metrics for an Orbit."""
    return orbit.carry_profile


def legacy_cycle_sum(word: ParityWord) -> int:
    """Thin adapter exposing Layer 4 `reciprocity.cycle_sum_C`."""
    return word.legacy_cycle_sum()


__all__ = [
    "HomogeneityProbe",
    "HomogeneityProbeConfig",
    "Probe",
    "ProbeResult",
    "fast_prime_factors",
    "legacy_carry_snapshot",
    "legacy_cycle_sum",
    "lll_reduce",
]

# APAF Bioinformatics | probes.py | Approved | 2026-12-18
