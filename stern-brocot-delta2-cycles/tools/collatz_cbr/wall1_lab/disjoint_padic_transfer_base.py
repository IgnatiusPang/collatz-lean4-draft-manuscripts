"""Symbolic-first OOP base layer and four-regime verifier for Wall 3 p-adic transfer models.

Provides frozen dataclass specifications (`PadicRegimeSpec`, `RamBudgetSpec`,
`SymbolicProbeResult`, `FourRegimeVerdict`), the canonical four-regime tuple
(`p3_a1`, `p5_twin`, `p3_a2`, `p5_a1`), the abstract template base class
`PadicTransferModel`, and the `FourRegimeVerifier` strategy runner.

Strictly zero imperative loops (`for`/`while`), zero comprehensions, zero private
cross-module imports, zero `*Analyzer` classes, and Python `3.9.6`-safe.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
import math
import time
from typing import Dict, Optional, Sequence, Tuple

from .disjoint_q1_primitives import (
    HAS_NUMPY,
    WALL3_Q1_FOUR_REGIMES,
    coprime_mod_p,
    estimate_q1_array_ram_mb,
    kirchhoff_lam,
)
from .symbolic import HAS_SYMPY


def _is_odd_prime(n: int) -> bool:
    """Return True if `n` is an odd prime (`n >= 3`) without imperative loops."""
    if n < 3 or (n % 2) == 0:
        return False
    limit = math.isqrt(n)
    return all(map(lambda d: (n % d) != 0, range(3, limit + 1, 2)))


def ord_p_2(prime_p: int) -> int:
    """Return multiplicative order `d_0 = ord_p(2)` in `(Z / pZ)^*`."""
    if not _is_odd_prime(prime_p):
        raise ValueError(f"prime_p must be an odd prime >= 3, got {prime_p}.")
    return next(filter(lambda k: pow(2, k, prime_p) == 1, range(1, prime_p)))


def exact_h0_seed_frac(
    prime_p: int,
    c_offset: int,
    w_ev: Fraction,
    w_od: Fraction,
) -> Dict[int, Fraction]:
    """Compute exact `Fraction` level-`0` cycle seed `h_0` on `(Z / pZ)^*`."""
    if not _is_odd_prime(prime_p):
        raise ValueError(f"prime_p must be an odd prime >= 3, got {prime_p}.")
    if (c_offset % prime_p) == 0:
        raise ValueError(f"c_offset ({c_offset}) must be coprime to prime_p ({prime_p}).")
    d_cyc = prime_p - 1
    denom = Fraction(1) - (w_ev ** d_cyc)
    if denom == 0:
        raise ValueError("Degenerate seed resolvent denominator 1 - w_ev^(p-1) == 0.")
    w_pows = reduce(lambda acc, _j: acc + (acc[-1] * w_ev,), range(d_cyc - 1), (Fraction(1),))

    def _eval_r(r_start: int) -> Tuple[int, Fraction]:
        def _step(acc: Tuple[int, Fraction], j: int) -> Tuple[int, Fraction]:
            cur, tot = acc
            imm = w_od if (((2 * cur - c_offset) % prime_p) == 0) else Fraction(0)
            return ((2 * cur) % prime_p, tot + w_pows[j] * imm)

        _, total = reduce(_step, range(d_cyc), (r_start, Fraction(0)))
        return (r_start, total / denom)

    return dict(map(_eval_r, coprime_mod_p(prime_p, 1)))


@dataclass(frozen=True)
class PadicRegimeSpec:
    """Immutable specification for one `(p, alpha, phase)` Wall 3 p-adic transfer regime."""

    name: str
    prime_p: int
    alpha: float
    phase: str
    c_offset: int = 1
    alpha_exact: Optional[Fraction] = None

    def __post_init__(self) -> None:
        if not self.name or not self.name.strip():
            raise ValueError("PadicRegimeSpec.name must be non-empty.")
        if not _is_odd_prime(self.prime_p):
            raise ValueError(f"prime_p must be an odd prime >= 3, got {self.prime_p}.")
        if not (math.isfinite(self.alpha) and self.alpha > 0.0):
            raise ValueError(f"alpha must be finite and > 0, got {self.alpha}.")
        if self.phase not in ("unfrozen", "frozen"):
            raise ValueError(f"phase must be 'unfrozen' or 'frozen', got {self.phase!r}.")
        if (self.c_offset % self.prime_p) == 0:
            raise ValueError(
                f"c_offset ({self.c_offset}) must be coprime to prime_p ({self.prime_p})."
            )
        if self.alpha_exact is not None:
            if not isinstance(self.alpha_exact, Fraction) or self.alpha_exact <= 0:
                raise ValueError(
                    f"alpha_exact must be a positive Fraction, got {self.alpha_exact!r}."
                )

    def ord_p_2(self) -> int:
        """Return multiplicative order `d_0 = ord_p(2)` in `(Z / pZ)^*`."""
        return ord_p_2(self.prime_p)

    def is_non_wieferich(self) -> bool:
        """Return True iff `2^{ord_p(2)} != 1 (mod p^2)`."""
        d0 = self.ord_p_2()
        return pow(2, d0, self.prime_p * self.prime_p) != 1

    def kappa_p(self) -> int:
        """Return Wieferich quotient `((2^{ord_p(2)} - 1) / p) mod p`."""
        d0 = self.ord_p_2()
        p_sq = self.prime_p * self.prime_p
        return ((pow(2, d0, p_sq) - 1) // self.prime_p) % self.prime_p

    def lam_float(self) -> float:
        """Return `kirchhoffLamP(p, alpha) = p^(alpha - 1) / (2^alpha - 1)`."""
        return kirchhoff_lam(self.prime_p, self.alpha)

    def lam_exact(self) -> Optional[Fraction]:
        """Return exact `Fraction` value of `lambda_p(alpha)` when `alpha_exact` is an integer."""
        if self.alpha_exact is None or self.alpha_exact.denominator != 1:
            return None
        n_int = self.alpha_exact.numerator
        return Fraction(self.prime_p ** (n_int - 1), (1 << n_int) - 1)

    def q_step_float(self) -> float:
        """Return single even-step factor `2^(-alpha)`."""
        return 2.0 ** (-self.alpha)

    def q_odometer_float(self) -> float:
        """Return odometer resolvent contraction `q = 2^(-alpha * ord_p(2))`."""
        return 2.0 ** (-self.alpha * float(self.ord_p_2()))

    def to_dict(self) -> Dict[str, object]:
        lam_ex = self.lam_exact()
        return {
            "name": self.name,
            "prime_p": self.prime_p,
            "alpha": self.alpha,
            "alpha_exact": str(self.alpha_exact) if self.alpha_exact is not None else None,
            "phase": self.phase,
            "c_offset": self.c_offset,
            "ord_p_2": self.ord_p_2(),
            "is_non_wieferich": self.is_non_wieferich(),
            "kappa_p": self.kappa_p(),
            "lam_float": round(self.lam_float(), 12),
            "lam_exact": str(lam_ex) if lam_ex is not None else None,
        }


@dataclass(frozen=True)
class RamBudgetSpec:
    """Memory guard preventing accidental dense allocations before symbolic clearance."""

    max_ram_mb: float = 1024.0
    n_arrays: int = 4
    bytes_per_elem: int = 8

    def __post_init__(self) -> None:
        if self.max_ram_mb <= 0.0:
            raise ValueError(f"max_ram_mb must be > 0, got {self.max_ram_mb}.")
        if self.n_arrays <= 0 or self.bytes_per_elem <= 0:
            raise ValueError("n_arrays and bytes_per_elem must be positive integers.")

    def check(self, prime_p: int, power_k: int) -> Dict[str, object]:
        """Estimate dense array footprint (MiB) against `max_ram_mb`."""
        if prime_p < 2 or power_k < 0:
            raise ValueError(f"Invalid dimensions prime_p={prime_p}, power_k={power_k}.")
        est_mb = estimate_q1_array_ram_mb(
            prime_p,
            power_k,
            n_arrays=self.n_arrays,
            bytes_per_elem=self.bytes_per_elem,
        )
        return {
            "prime_p": prime_p,
            "power_k": power_k,
            "estimated_mb": est_mb,
            "max_ram_mb": self.max_ram_mb,
            "within_limit": est_mb <= self.max_ram_mb,
        }

    def require_within_limit(self, prime_p: int, power_k: int) -> Dict[str, object]:
        """Raise `MemoryError` if `prime_p ** power_k` exceeds `max_ram_mb`."""
        report = self.check(prime_p, power_k)
        if not bool(report["within_limit"]):
            raise MemoryError(
                f"RAM guard blocked allocation for {prime_p}^{power_k}: "
                f"{report['estimated_mb']} MiB > {report['max_ram_mb']} MiB."
            )
        return report


@dataclass(frozen=True)
class SymbolicProbeResult:
    """Structured result from evaluating one `PadicTransferModel` on one `PadicRegimeSpec`."""

    model_name: str
    regime_name: str
    prime_p: int
    alpha: float
    phase: str
    level_m: int
    has_sympy: bool
    has_numpy: bool
    symbolic: Dict[str, object]
    exact_oracle: Dict[str, object]
    vectorised: Dict[str, object]
    discriminator_name: str
    discriminator_score: float
    passed_oracle: bool
    elapsed_s: float
    collatz_conjecture_closed: bool = False

    def to_dict(self) -> Dict[str, object]:
        return {
            "model_name": self.model_name,
            "regime_name": self.regime_name,
            "prime_p": self.prime_p,
            "alpha": self.alpha,
            "phase": self.phase,
            "level_m": self.level_m,
            "has_sympy": self.has_sympy,
            "has_numpy": self.has_numpy,
            "symbolic": self.symbolic,
            "exact_oracle": self.exact_oracle,
            "vectorised": self.vectorised,
            "discriminator_name": self.discriminator_name,
            "discriminator_score": round(self.discriminator_score, 10),
            "passed_oracle": self.passed_oracle,
            "elapsed_s": round(self.elapsed_s, 6),
            "collatz_conjecture_closed": False,
        }


@dataclass(frozen=True)
class FourRegimeVerdict:
    """Four-regime phase-discrimination verdict produced by `FourRegimeVerifier`."""

    model_name: str
    direction: str
    min_margin: float
    results: Tuple[SymbolicProbeResult, ...]
    unfrozen_min: float
    unfrozen_max: float
    frozen_min: float
    frozen_max: float
    separated: bool
    all_oracles_passed: bool
    passed: bool
    elapsed_s: float
    collatz_conjecture_closed: bool = False

    def to_dict(self) -> Dict[str, object]:
        return {
            "model_name": self.model_name,
            "direction": self.direction,
            "min_margin": self.min_margin,
            "unfrozen_min": round(self.unfrozen_min, 10),
            "unfrozen_max": round(self.unfrozen_max, 10),
            "frozen_min": round(self.frozen_min, 10),
            "frozen_max": round(self.frozen_max, 10),
            "separated": self.separated,
            "all_oracles_passed": self.all_oracles_passed,
            "passed": self.passed,
            "elapsed_s": round(self.elapsed_s, 6),
            "regimes": dict(map(lambda r: (r.regime_name, r.to_dict()), self.results)),
            "collatz_conjecture_closed": False,
        }


def _build_canonical_four_regimes() -> Tuple[PadicRegimeSpec, ...]:
    exact_map: Dict[str, Optional[Fraction]] = {
        "p3_a1": Fraction(1, 1),
        "p5_twin": None,
        "p3_a2": Fraction(2, 1),
        "p5_a1": Fraction(1, 1),
    }
    return tuple(
        map(
            lambda tup: PadicRegimeSpec(
                name=tup[0],
                prime_p=tup[1],
                alpha=tup[2],
                phase=tup[3],
                c_offset=1,
                alpha_exact=exact_map.get(tup[0]),
            ),
            WALL3_Q1_FOUR_REGIMES,
        )
    )


CANONICAL_FOUR_REGIME_SPECS: Tuple[PadicRegimeSpec, ...] = _build_canonical_four_regimes()


class PadicTransferModel(ABC):
    """Abstract base class enforcing the symbolic-first Wall 3 evaluation pipeline."""

    @property
    @abstractmethod
    def model_name(self) -> str:
        """Return canonical model identifier."""

    @abstractmethod
    def symbolic_identities(self, spec: PadicRegimeSpec) -> Dict[str, object]:
        """Compute SymPy closed-form identities (with stdlib fallback when SymPy is absent)."""

    @abstractmethod
    def exact_fraction_oracle(
        self,
        spec: PadicRegimeSpec,
        level_m: int = 2,
    ) -> Dict[str, object]:
        """Certify exact `Fraction` invariants at small horizon `level_m`."""

    @abstractmethod
    def vectorised_diagnostics(
        self,
        spec: PadicRegimeSpec,
        level_m: int,
        ram_budget: Optional[RamBudgetSpec] = None,
    ) -> Dict[str, object]:
        """Run RAM-guarded NumPy diagnostics (with small-horizon stdlib fallback)."""

    @abstractmethod
    def phase_discriminator_score(
        self,
        spec: PadicRegimeSpec,
        level_m: int = 3,
    ) -> Tuple[str, float]:
        """Return `(discriminator_name, scalar_score)` separating unfrozen vs. frozen phases."""

    def evaluate_regime(
        self,
        spec: PadicRegimeSpec,
        level_m: int = 3,
        ram_budget: Optional[RamBudgetSpec] = None,
    ) -> SymbolicProbeResult:
        """Template method: (1) symbolic, (2) exact `Fraction`, (3) RAM-guarded vectorised."""
        t0 = time.perf_counter()
        budget = ram_budget if ram_budget is not None else RamBudgetSpec()
        sym_payload = self.symbolic_identities(spec)
        oracle_level = min(level_m, 2)
        oracle_payload = self.exact_fraction_oracle(spec, level_m=oracle_level)
        vec_payload = self.vectorised_diagnostics(spec, level_m=level_m, ram_budget=budget)
        disc_name, disc_score = self.phase_discriminator_score(spec, level_m=level_m)
        sym_ok = bool(sym_payload.get("passed", True))
        ora_ok = bool(oracle_payload.get("passed", False))
        vec_ok = bool(vec_payload.get("passed", True))
        elapsed = time.perf_counter() - t0
        return SymbolicProbeResult(
            model_name=self.model_name,
            regime_name=spec.name,
            prime_p=spec.prime_p,
            alpha=spec.alpha,
            phase=spec.phase,
            level_m=level_m,
            has_sympy=HAS_SYMPY,
            has_numpy=HAS_NUMPY,
            symbolic=sym_payload,
            exact_oracle=oracle_payload,
            vectorised=vec_payload,
            discriminator_name=disc_name,
            discriminator_score=float(disc_score),
            passed_oracle=(sym_ok and ora_ok and vec_ok),
            elapsed_s=elapsed,
            collatz_conjecture_closed=False,
        )


class FourRegimeVerifier:
    """Strategy runner verifying `PadicTransferModel` instances across all four canonical regimes."""

    def __init__(
        self,
        regimes: Tuple[PadicRegimeSpec, ...] = CANONICAL_FOUR_REGIME_SPECS,
        default_ram_budget: Optional[RamBudgetSpec] = None,
    ) -> None:
        self.regimes = regimes
        self.default_ram_budget = (
            default_ram_budget if default_ram_budget is not None else RamBudgetSpec()
        )

    def assert_ram_safe(
        self,
        p3_level: int = 4,
        p5_level: int = 3,
        ram_budget: Optional[RamBudgetSpec] = None,
    ) -> Dict[str, Dict[str, object]]:
        """Validate both `3 ** (p3_level + 1)` and `5 ** (p5_level + 1)` before allocating."""
        budget = ram_budget if ram_budget is not None else self.default_ram_budget
        return {
            "p3": budget.require_within_limit(3, p3_level + 1),
            "p5": budget.require_within_limit(5, p5_level + 1),
        }

    def verify_model(
        self,
        model: PadicTransferModel,
        p3_level: int = 4,
        p5_level: int = 3,
        ram_budget: Optional[RamBudgetSpec] = None,
        direction: str = "unfrozen_gt_frozen",
        min_margin: float = 1e-6,
    ) -> FourRegimeVerdict:
        """Evaluate `model` across `self.regimes` and assert strict phase separation."""
        if direction not in ("unfrozen_gt_frozen", "frozen_gt_unfrozen"):
            raise ValueError(f"Unsupported direction: {direction!r}.")
        t0 = time.perf_counter()
        budget = ram_budget if ram_budget is not None else self.default_ram_budget
        self.assert_ram_safe(p3_level=p3_level, p5_level=p5_level, ram_budget=budget)

        def _run_one(spec: PadicRegimeSpec) -> SymbolicProbeResult:
            lvl = p3_level if spec.prime_p == 3 else p5_level
            return model.evaluate_regime(spec, level_m=lvl, ram_budget=budget)

        results = tuple(map(_run_one, self.regimes))
        unfrozen = tuple(
            map(lambda r: r.discriminator_score, filter(lambda r: r.phase == "unfrozen", results))
        )
        frozen = tuple(
            map(lambda r: r.discriminator_score, filter(lambda r: r.phase == "frozen", results))
        )
        unf_min, unf_max = min(unfrozen), max(unfrozen)
        frz_min, frz_max = min(frozen), max(frozen)
        separated = (
            (unf_min > frz_max + min_margin)
            if direction == "unfrozen_gt_frozen"
            else (frz_min > unf_max + min_margin)
        )
        all_ok = all(map(lambda r: r.passed_oracle, results))
        return FourRegimeVerdict(
            model_name=model.model_name,
            direction=direction,
            min_margin=min_margin,
            results=results,
            unfrozen_min=unf_min,
            unfrozen_max=unf_max,
            frozen_min=frz_min,
            frozen_max=frz_max,
            separated=separated,
            all_oracles_passed=all_ok,
            passed=(separated and all_ok),
            elapsed_s=(time.perf_counter() - t0),
            collatz_conjecture_closed=False,
        )

    def to_q1_audit_payload(
        self,
        verdict: FourRegimeVerdict,
        max_mass_err: float = 0.0,
        max_dot_err: float = 0.0,
    ) -> Dict[str, object]:
        """Emit JSON accepted directly by `audit_disjoint_set_gate.py --mode q1-audit`."""
        regimes_map = dict(
            map(
                lambda r: (
                    r.regime_name,
                    {
                        "prime_p": r.prime_p,
                        "alpha": r.alpha,
                        "phase": r.phase,
                        "discriminator_name": r.discriminator_name,
                        "discriminator_score": round(r.discriminator_score, 10),
                        "passed_oracle": r.passed_oracle,
                    },
                ),
                verdict.results,
            )
        )
        return {
            "model_name": verdict.model_name,
            "regimes": regimes_map,
            "max_mass_err": float(max_mass_err),
            "max_dot_err": float(max_dot_err),
            "unfrozen_vs_frozen_separated": verdict.separated,
            "all_oracles_passed": verdict.all_oracles_passed,
            "collatz_conjecture_closed": False,
        }

    def verify_symbolic_preflight_suite(
        self,
        models: Sequence[PadicTransferModel],
        p3_level: int = 4,
        p5_level: int = 3,
        ram_budget: Optional[RamBudgetSpec] = None,
    ) -> Dict[str, object]:
        """Run the full symbolic-first preflight suite across `models` in `< 2 s`."""
        t0 = time.perf_counter()
        budget = ram_budget if ram_budget is not None else self.default_ram_budget
        ram_checks = self.assert_ram_safe(p3_level=p3_level, p5_level=p5_level, ram_budget=budget)
        verdicts = tuple(
            map(
                lambda m: self.verify_model(
                    m,
                    p3_level=p3_level,
                    p5_level=p5_level,
                    ram_budget=budget,
                ),
                models,
            )
        )
        all_passed = all(map(lambda v: v.passed, verdicts))
        return {
            "suite_passed": all_passed,
            "has_sympy": HAS_SYMPY,
            "has_numpy": HAS_NUMPY,
            "ram_checks": ram_checks,
            "model_count": len(verdicts),
            "models": dict(map(lambda v: (v.model_name, v.to_dict()), verdicts)),
            "elapsed_s": round(time.perf_counter() - t0, 6),
            "collatz_conjecture_closed": False,
        }


__all__ = [
    "CANONICAL_FOUR_REGIME_SPECS",
    "FourRegimeVerdict",
    "FourRegimeVerifier",
    "PadicRegimeSpec",
    "PadicTransferModel",
    "RamBudgetSpec",
    "SymbolicProbeResult",
    "exact_h0_seed_frac",
    "ord_p_2",
]

# APAF Bioinformatics | disjoint_padic_transfer_base.py | Approved | 2026-12-26
