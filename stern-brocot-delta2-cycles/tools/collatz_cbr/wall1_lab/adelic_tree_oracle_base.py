"""Unified OOP hierarchy and registry for Lean `#603`--`#610` Adelic Pruned-Tree oracles."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from typing import Dict, Tuple


@dataclass(frozen=True)
class OracleVerificationReport:
    """Immutable typed verification summary returned by any `AdelicTreeOracle`."""

    declaration_id: str
    oracle_name: str
    exact_viols: int
    payload: Dict[str, object]

    def to_dict(self) -> Dict[str, object]:
        return {
            "declaration_id": self.declaration_id,
            "oracle_name": self.oracle_name,
            "exact_viols": self.exact_viols,
            "payload": dict(self.payload),
        }


class AdelicTreeOracle(ABC):
    """Abstract base class unifying all Lean `#603`--`#610` Python oracle verifiers."""

    @property
    @abstractmethod
    def declaration_id(self) -> str:
        """Principal Lean 4 declaration ID (for example `'#610'`)."""

    @property
    @abstractmethod
    def oracle_name(self) -> str:
        """Canonical short identifier for this oracle verifier."""

    @abstractmethod
    def verify(self) -> OracleVerificationReport:
        """Run exact verification checks and return an immutable `OracleVerificationReport`."""


@dataclass(frozen=True)
class AdelicTreeOracleSuite:
    """Immutable polymorphic registry executing any or all registered Lean tree oracles."""

    oracles: Tuple[AdelicTreeOracle, ...]

    @property
    def declaration_ids(self) -> Tuple[str, ...]:
        return tuple(map(lambda o: o.declaration_id, self.oracles))

    def get(self, decl_id: str) -> AdelicTreeOracle:
        match = next(filter(lambda o: o.declaration_id == decl_id, self.oracles), None)
        if match is None:
            raise KeyError(f"Unknown oracle declaration_id: {decl_id!r}")
        return match

    def run(self, decl_id: str) -> OracleVerificationReport:
        return self.get(decl_id).verify()

    def run_all(self) -> Tuple[OracleVerificationReport, ...]:
        return tuple(map(lambda o: o.verify(), self.oracles))


def default_adelic_tree_oracle_suite() -> AdelicTreeOracleSuite:
    """Construct the canonical `#603`--`#610` `AdelicTreeOracleSuite` lazily (zero cycles)."""
    from .adelic_tree_ballot_oracles import (
        BugeaudLaurentRunPairOracle,
        HalfBandwidthMinLoudOracle,
        TruncatedAdaptU2Oracle,
        TwoAdicLaurentEquidistOracle,
    )
    from .adelic_tree_excision_laplace_oracles import (
        TreeExcisionLaplaceMalliavinAndSubshiftOracle,
    )
    from .adelic_tree_excursion_oracles import (
        TiltedBallotAndBiDirBLOracle,
        ZeroDimSpectrumExcursionOracle,
    )
    from .adelic_tree_profinite_oracles import OddProfiniteAndFutureParityOracle
    from .adelic_tree_real_mellin_oracles import RealMellinWrapAndCrossAdelicOracle
    from .adelic_tree_three_adic_oracles import (
        AdelicDualityHighRayOracle,
        FullDimPerturbedRayOracle,
    )
    from .adelic_tree_universal_gap_oracles import UniversalGapDensityOneOracle
    from .adelic_tree_z3_profinite_oracles import Z3ProfiniteOutputAndReflectionBarrierOracle

    return AdelicTreeOracleSuite(
        oracles=(
            TruncatedAdaptU2Oracle(),
            HalfBandwidthMinLoudOracle(),
            TwoAdicLaurentEquidistOracle(),
            BugeaudLaurentRunPairOracle(),
            AdelicDualityHighRayOracle(),
            FullDimPerturbedRayOracle(),
            UniversalGapDensityOneOracle(),
            ZeroDimSpectrumExcursionOracle(),
            TiltedBallotAndBiDirBLOracle(),
            RealMellinWrapAndCrossAdelicOracle(),
            OddProfiniteAndFutureParityOracle(),
            Z3ProfiniteOutputAndReflectionBarrierOracle(),
            TreeExcisionLaplaceMalliavinAndSubshiftOracle(),
        )
    )


__all__ = [
    "AdelicTreeOracle",
    "AdelicTreeOracleSuite",
    "OracleVerificationReport",
    "default_adelic_tree_oracle_suite",
]

# APAF Bioinformatics | adelic_tree_oracle_base.py | Approved | 2026-12-20
