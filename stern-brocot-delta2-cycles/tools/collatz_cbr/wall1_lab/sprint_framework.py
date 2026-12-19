"""Layer 7 OOP Template Method base class and reusable Foil26 benchmark runner for Wall 1 sprints."""

from __future__ import annotations

from abc import abstractmethod
from dataclasses import dataclass
from typing import Callable, Dict, Optional, Sequence, Tuple

from .foil_gate import (
    FoilCase,
    FoilGate,
    Hypothesis,
    build_extended_24_foil_gate,
    build_mod3_augmented_26_foil_gate,
)
from .grid2d import foil2_continuation_separation
from .models import Orbit, Shell, ShortcutMap, Verdict
from .probes import Probe, ProbeResult


def mode_k_selector(b_len: int, mode_k: str, clamp: bool = True) -> int:
    """Map target-window mode (`half`, `q3`, `bsub2`) to window bit-width `k < b_len`."""
    if mode_k == "half":
        return max(2, b_len // 2) if clamp else (b_len // 2)
    if mode_k == "q3":
        return max(2, min(b_len - 2, (3 * b_len) // 4)) if clamp else ((3 * b_len) // 4)
    return max(2, b_len - 2) if clamp else (b_len - 2)


@dataclass(frozen=True)
class Foil26BenchmarkRunner:
    """Immutable OOP runner for 24/26-case FoilGate screening and non-periodic shell scans."""

    gate_mode: str = "mod3_26"

    def build_gate(self) -> FoilGate:
        """Instantiate the configured FoilGate (`mod3_26`, `extended_24`, or `default`)."""
        if self.gate_mode == "mod3_26":
            return build_mod3_augmented_26_foil_gate()
        if self.gate_mode == "extended_24":
            return build_extended_24_foil_gate()
        return FoilGate.default()

    def screen_hypothesis(
        self,
        hyp: Hypothesis,
        explicit_shell: bool = False,
    ) -> Dict[str, object]:
        """Screen `hyp` against the configured FoilGate, optionally using explicit `case.shell_B`."""
        gate = self.build_gate()
        rep = gate.screen(hyp)
        out: Dict[str, object] = {
            "gate_size": len(gate.cases),
            "verdict": rep.verdict.value,
            "killed_count": len(rep.killed_by),
            "killed_by": rep.killed_by,
            "summary": rep.to_summary_dict(),
        }
        if explicit_shell and hasattr(hyp, "applies_at_shell"):
            def _check_case(case: FoilCase) -> Tuple[bool, str]:
                orb = case.build_orbit()
                shell_b = case.shell_B if case.shell_B is not None else max(1, case.x0.bit_length() - 1)
                forbids = bool(hyp.applies_at_shell(orb, shell_b))
                ok = (not forbids) if case.expected_survival else forbids
                return (ok, case.name)

            checks = tuple(map(_check_case, gate.cases))
            sh_killed = tuple(map(lambda r: r[1], filter(lambda r: not r[0], checks)))
            out["shell_killed_count"] = len(sh_killed)
            out["shell_killed_by"] = sh_killed
        return out

    @staticmethod
    def scan_nonperiodic_survivors(
        hyp: Hypothesis,
        shell_bits: int,
        mults: Sequence[int],
        maps: Sequence[Tuple[int, int]] = ((3, 1), (3, 5), (3, 13)),
        use_explicit_shell: bool = False,
    ) -> Dict[Tuple[int, int], Tuple[Tuple[int, ...], int]]:
        """Scan `[2^B, 2^(B+1))` strict-ballot survivors across horizons `m * B` for each `(a, c)` map."""
        shell = Shell(B=shell_bits)

        def _for_map(ac: Tuple[int, int]) -> Tuple[Tuple[int, int], Tuple[Tuple[int, ...], int]]:
            sm = ShortcutMap(ac[0], ac[1])

            def _per_mult(mult: int) -> Tuple[int, int]:
                horizon = mult * shell_bits
                surv_orbs = shell.strict_ballot_survivors(sm, horizon=horizon)

                def _forbids(orb: Orbit) -> int:
                    if use_explicit_shell and hasattr(hyp, "applies_at_shell"):
                        return 1 if hyp.applies_at_shell(orb, shell_bits) else 0
                    return 1 if hyp.applies(orb) else 0

                fp_cnt = sum(map(_forbids, surv_orbs))
                return (len(surv_orbs), fp_cnt)

            pairs = tuple(map(_per_mult, mults))
            counts = tuple(map(lambda p: p[0], pairs))
            fps = sum(map(lambda p: p[1], pairs))
            return (ac, (counts, fps))

        return dict(map(_for_map, maps))


class BarrierSprintProbe(Probe):
    """Template Method base class standardising Wall 1 barrier-sprint `Probe.run()` wiring."""

    def default_config(self) -> object:
        """Return default immutable config instance for this sprint."""
        return None

    def run_audits(self, cfg: object) -> Dict[str, object]:
        """Run sprint audits and return keyed audit dictionary."""
        return {}

    def compute_exact_viols(self, audits: Dict[str, object]) -> int:
        """Return aggregated exact-identity violation count across `audits`."""
        return int(audits.get("exact_viols", 0))

    def compute_foil2_separated(self, audits: Dict[str, object]) -> bool:
        """Return whether `5x+1` Foil 2 is cleanly separated."""
        if "foil2_separated" in audits:
            return bool(audits["foil2_separated"])
        _, sep_ok = foil2_continuation_separation()
        return bool(sep_ok)

    def resolve_verdict_and_mode(
        self,
        audits: Dict[str, object],
        exact_viols: int,
        foil2_separated: bool,
    ) -> Tuple[Verdict, str]:
        """Resolve `(Verdict, evidence_mode)` from sprint audit outputs."""
        return (Verdict.KILLED if (exact_viols == 0 and foil2_separated) else Verdict.INCONCLUSIVE), self.name

    def build_witnesses(self, audits: Dict[str, object]) -> Tuple[Dict[str, object], ...]:
        """Return optional structured counterexample witnesses."""
        return ()

    def build_metrics(
        self,
        cfg: object,
        audits: Dict[str, object],
        exact_viols: int,
        foil2_separated: bool,
    ) -> Dict[str, object]:
        """Build final `ProbeResult.metrics` dict (override when custom top-level keys are needed)."""
        out: Dict[str, object] = dict(audits)
        out["exact_viols"] = exact_viols
        out["foil2_separated"] = foil2_separated
        return out

    def run(self, config: object | None = None) -> ProbeResult:
        """Execute Template Method sprint pipeline returning typed `ProbeResult`."""
        cfg = config if config is not None else self.default_config()
        audits = self.run_audits(cfg)
        exact_viols = self.compute_exact_viols(audits)
        foil2_sep = self.compute_foil2_separated(audits)
        verdict, evidence_mode = self.resolve_verdict_and_mode(audits, exact_viols, foil2_sep)
        seed_val: Optional[int] = getattr(cfg, "seed", None)
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=evidence_mode,
            seed=seed_val,
            metrics=self.build_metrics(cfg, audits, exact_viols, foil2_sep),
            witnesses=self.build_witnesses(audits),
        )


def check_subcrit_survivors_with_runner(
    hyp: Hypothesis,
    b_len: int,
    a_val: int,
    c_val: int,
    mults: Tuple[int, ...],
) -> Tuple[Tuple[int, ...], int]:
    """Convenience functional wrapper preserving `(counts_tuple, fp_total)` return shape."""
    res = Foil26BenchmarkRunner.scan_nonperiodic_survivors(
        hyp=hyp,
        shell_bits=b_len,
        mults=mults,
        maps=((a_val, c_val),),
        use_explicit_shell=True,
    )
    return res[(a_val, c_val)]


def build_standard_sprint_probe_cls(
    probe_name: str,
    config_cls: type,
    run_audits_fn: Callable[[object], Dict[str, object]],
    exact_viols_fn: Callable[[Dict[str, object]], int],
    mode_str: str,
) -> type:
    """Factory helper constructing concise `BarrierSprintProbe` subclasses."""

    class _ConfiguredSprintProbe(BarrierSprintProbe):
        @property
        def name(self) -> str:
            return probe_name

        def default_config(self) -> object:
            return config_cls()

        def run_audits(self, cfg: object) -> Dict[str, object]:
            return run_audits_fn(cfg)

        def compute_exact_viols(self, audits: Dict[str, object]) -> int:
            return exact_viols_fn(audits)

        def resolve_verdict_and_mode(
            self,
            audits: Dict[str, object],
            exact_viols: int,
            foil2_separated: bool,
        ) -> Tuple[Verdict, str]:
            return (Verdict.KILLED if (exact_viols == 0 and foil2_separated) else Verdict.INCONCLUSIVE), mode_str

    return _ConfiguredSprintProbe


__all__ = [
    "BarrierSprintProbe",
    "Foil26BenchmarkRunner",
    "build_standard_sprint_probe_cls",
    "check_subcrit_survivors_with_runner",
    "mode_k_selector",
]

# APAF Bioinformatics | sprint_framework.py | Approved | 2026-12-19
