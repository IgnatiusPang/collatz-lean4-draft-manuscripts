"""Layer 6 unified 5-Foil adversarial screening gate for Wall 1 hypotheses."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from functools import reduce
import json
import math
from typing import Dict, Tuple

from .models import Orbit, ParityWord, ShortcutMap, Verdict


class Hypothesis(ABC):
    """Abstract candidate Wall 1 obstruction screened by FoilGate."""

    @property
    @abstractmethod
    def name(self) -> str:
        """Identifier of this candidate Wall 1 hypothesis."""

    @abstractmethod
    def applies(self, orbit: Orbit) -> bool:
        """Return True iff the hypothesis claims `orbit` is forbidden / impossible."""

    def sympy_form(self) -> object | None:
        """Optional symbolic expression in (x0, c, yL) for HomogeneityProbe."""
        return None


@dataclass(frozen=True)
class FoilCase:
    """A concrete adversarial foil orbit (expected to survive or test shell separation)."""

    name: str
    foil_family: str
    map: ShortcutMap
    x0: int
    horizon: int
    expected_survival: bool
    is_primitive: bool
    description: str
    shell_B: int | None = None

    def build_orbit(self) -> Orbit:
        return self.map.orbit(self.x0, self.horizon)


@dataclass(frozen=True)
class FoilCaseResult:
    """Evaluation outcome of a Hypothesis on a single FoilCase."""

    case_name: str
    foil_family: str
    map_label: str
    x0: int
    c: int
    is_primitive: bool
    gcd_x0_c: int
    expected_survival: bool
    forbids: bool
    passed: bool
    actual_ballot_depth: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "case_name": self.case_name,
            "foil_family": self.foil_family,
            "map_label": self.map_label,
            "x0": self.x0,
            "c": self.c,
            "is_primitive": self.is_primitive,
            "gcd_x0_c": self.gcd_x0_c,
            "expected_survival": self.expected_survival,
            "forbids": self.forbids,
            "passed": self.passed,
            "actual_ballot_depth": self.actual_ballot_depth,
        }


@dataclass(frozen=True)
class FoilReport:
    """Structured FoilGate report separating primitive vs. scaled Foil 1b outcomes."""

    hypothesis_name: str
    verdict: Verdict
    case_results: Tuple[FoilCaseResult, ...]
    primitive_summary: Dict[str, int]
    scaled_summary: Dict[str, int]
    killed_by: Tuple[str, ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "hypothesis_name": self.hypothesis_name,
            "verdict": self.verdict.value,
            "primitive_summary": self.primitive_summary,
            "scaled_summary": self.scaled_summary,
            "killed_by": list(self.killed_by),
            "case_results": [r.to_dict() for r in self.case_results],
        }

    def to_summary_dict(self) -> Dict[str, object]:
        """Return compact FoilGate screening summary matching sprint report tables."""
        return {
            "name": self.hypothesis_name,
            "verdict": self.verdict.value,
            "primitive_summary": self.primitive_summary,
            "scaled_summary": self.scaled_summary,
            "killed_by": list(self.killed_by),
        }

    def to_json(self, indent: int = 2) -> str:
        return json.dumps(self.to_dict(), indent=indent)


def _find_scaled_k5(bits: int) -> int:
    lo = (1 << bits) // 5 + 1
    return next(filter(lambda k: k % 2 == 1 and k % 3 != 0, range(lo, lo + 24)))


def _find_scaled_k19(bits: int) -> int:
    lo = (1 << bits) // 19 + 1
    return next(filter(lambda k: k % 2 == 1 and (bits < 6 or k % 3 != 0), range(lo, lo + 48)))


def _build_scaled_foil1b_cases(bits: int) -> Tuple[FoilCase, FoilCase]:
    k_5 = _find_scaled_k5(bits)
    k_19 = _find_scaled_k19(bits)
    case_minus = FoilCase(
        name=f"foil1b_scaled_3x_minus_k_B{bits}",
        foil_family="Foil1b_Scaled",
        map=ShortcutMap(3, -k_5),
        x0=5 * k_5,
        horizon=21 * bits,
        expected_survival=True,
        is_primitive=False,
        description=f"3x - {k_5} strict-ballot cycle at 5*{k_5} in [2^{bits}, 2^{bits+1})",
        shell_B=bits,
    )
    case_plus5k = FoilCase(
        name=f"foil1b_scaled_3x_plus_5k_B{bits}",
        foil_family="Foil1b_Scaled",
        map=ShortcutMap(3, 5 * k_19),
        x0=19 * k_19,
        horizon=21 * bits,
        expected_survival=True,
        is_primitive=False,
        description=f"3x + 5*{k_19} forward-min period-5 cycle at 19*{k_19}",
        shell_B=bits,
    )
    return (case_minus, case_plus5k)


def _build_primitive_foil1b_case(u_val: int) -> FoilCase:
    x0 = (3 ** u_val) - (1 << u_val)
    c_val = -((3 ** u_val) - (1 << (u_val + 1)))
    return FoilCase(
        name=f"foil1b_primitive_3x_c_u{u_val}",
        foil_family="Foil1b_Primitive",
        map=ShortcutMap(3, c_val),
        x0=x0,
        horizon=126,
        expected_survival=True,
        is_primitive=True,
        description=f"Primitive gcd(x0, c)=1 cycle x0={x0}, c={c_val} in strict ballot forever",
    )


def _build_foil3_cases(bits: int) -> Tuple[FoilCase, FoilCase, FoilCase]:
    horizon = 21 * bits
    mod_2l = 1 << horizon
    sm = ShortcutMap(3, 1)
    z_ktop = mod_2l - 5
    z_p49 = (-65 * pow(49, -1, mod_2l)) % mod_2l
    w_super = ParityWord.single_zero_run(2, 1, 20 * bits - 3)
    d_super = (3 ** w_super.ones) - (1 << w_super.length)
    z_super = (-w_super.word_c * pow(d_super, -1, mod_2l)) % mod_2l
    return (
        FoilCase(
            name=f"foil3_ktop_shell_B{bits}",
            foil_family="Foil3_TranslatedShell",
            map=sm,
            x0=z_ktop,
            horizon=horizon,
            expected_survival=True,
            is_primitive=True,
            description=f"Top translated shell witness z=2^{horizon}-5 (k={z_ktop >> bits})",
            shell_B=bits,
        ),
        FoilCase(
            name=f"foil3_period5_49_shell_B{bits}",
            foil_family="Foil3_TranslatedShell",
            map=sm,
            x0=z_p49,
            horizon=horizon,
            expected_survival=True,
            is_primitive=True,
            description=f"Period-5 (16/49) translated shell witness at B={bits}",
            shell_B=bits,
        ),
        FoilCase(
            name=f"foil3_supercrit_shell_B{bits}",
            foil_family="Foil3_TranslatedShell",
            map=sm,
            x0=z_super,
            horizon=horizon,
            expected_survival=True,
            is_primitive=True,
            description=f"Supercritical 1^2 0 1^({20*bits-3}) translated shell witness at B={bits}",
            shell_B=bits,
        ),
    )


def _build_foil1d_cases(horizon: int) -> Tuple[FoilCase, FoilCase]:
    """Construct positive primitive large-c strict-ballot survivors at x0=1 over `horizon` steps."""
    mod_2l = 1 << horizon
    c_all_ones = mod_2l - 1
    bits_bal = tuple(1 if (t % 3) != 2 else 0 for t in range(horizon))
    w_bal = ParityWord.from_bits(bits_bal)
    z_bal = (-w_bal.word_c * pow(3, -w_bal.ones, mod_2l)) % mod_2l
    c_bal = pow(z_bal, -1, mod_2l)
    return (
        FoilCase(
            name=f"foil1d_large_pos_c_all_ones_L{horizon}",
            foil_family="Foil1d_LargePosC",
            map=ShortcutMap(3, c_all_ones),
            x0=1,
            horizon=horizon,
            expected_survival=True,
            is_primitive=True,
            description=f"Positive primitive 3x+(2^{horizon}-1) pure 1^{horizon} survivor at x0=1",
            shell_B=1,
        ),
        FoilCase(
            name=f"foil1d_large_pos_c_balanced_L{horizon}",
            foil_family="Foil1d_LargePosC",
            map=ShortcutMap(3, c_bal),
            x0=1,
            horizon=horizon,
            expected_survival=True,
            is_primitive=True,
            description=f"Positive primitive large-c balanced (110)* survivor at x0=1, L={horizon}",
            shell_B=1,
        ),
    )


def _build_wu_foil3_cases(horizon: int) -> Tuple[FoilCase, FoilCase, FoilCase]:
    """Construct 3x+1 translated-shell Foil 3 witnesses at arbitrary Wu horizon `L`."""
    mod_2l = 1 << horizon
    sm = ShortcutMap(3, 1)
    shell_b = max(3, horizon // 21)
    z_ktop = mod_2l - 5
    z_p49 = (-65 * pow(49, -1, mod_2l)) % mod_2l
    w_super = ParityWord.single_zero_run(2, 1, max(1, horizon - 3))
    d_super = (3 ** w_super.ones) - (1 << w_super.length)
    z_super = (-w_super.word_c * pow(d_super, -1, mod_2l)) % mod_2l
    return (
        FoilCase(
            name=f"foil3_ktop_shell_L{horizon}",
            foil_family="Foil3_TranslatedShell",
            map=sm,
            x0=z_ktop,
            horizon=horizon,
            expected_survival=True,
            is_primitive=True,
            description=f"Top translated shell witness z=2^{horizon}-5",
            shell_B=shell_b,
        ),
        FoilCase(
            name=f"foil3_period5_49_shell_L{horizon}",
            foil_family="Foil3_TranslatedShell",
            map=sm,
            x0=z_p49,
            horizon=horizon,
            expected_survival=True,
            is_primitive=True,
            description=f"Period-5 (16/49) translated shell witness at L={horizon}",
            shell_B=shell_b,
        ),
        FoilCase(
            name=f"foil3_supercrit_shell_L{horizon}",
            foil_family="Foil3_TranslatedShell",
            map=sm,
            x0=z_super,
            horizon=horizon,
            expected_survival=True,
            is_primitive=True,
            description=f"Supercritical 1^2 0 1^({max(1, horizon - 3)}) translated shell witness at L={horizon}",
            shell_B=shell_b,
        ),
    )


def _flatten_pairs(acc: Tuple[FoilCase, ...], item: Tuple[FoilCase, ...]) -> Tuple[FoilCase, ...]:
    return acc + item


@dataclass(frozen=True)
class FoilGate:
    """Reusable 5-Foil adversarial screening harness."""

    cases: Tuple[FoilCase, ...]

    @classmethod
    def default(cls, bits_list: Tuple[int, ...] = (6, 8, 10)) -> "FoilGate":
        """Build standard Foils 1a, 1b (scaled & primitive), 1c, 2, and 3."""
        foil1a = (
            FoilCase(
                name="foil1a_3x_minus_1_x5",
                foil_family="Foil1a",
                map=ShortcutMap(3, -1),
                x0=5,
                horizon=126,
                expected_survival=True,
                is_primitive=True,
                description="Low-height 3x-1 strict-ballot cycle at x0=5",
            ),
            FoilCase(
                name="foil1a_3x_minus_1_x17",
                foil_family="Foil1a",
                map=ShortcutMap(3, -1),
                x0=17,
                horizon=126,
                expected_survival=True,
                is_primitive=True,
                description="Low-height 3x-1 strict-ballot cycle at x0=17",
            ),
        )
        foil1b_scaled = reduce(_flatten_pairs, map(_build_scaled_foil1b_cases, bits_list), ())
        foil1b_prim = tuple(map(_build_primitive_foil1b_case, (3, 4, 5, 6))) + (
            FoilCase(
                name="foil1b_primitive_3x_plus_5_x19",
                foil_family="Foil1b_Primitive",
                map=ShortcutMap(3, 5),
                x0=19,
                horizon=126,
                expected_survival=True,
                is_primitive=True,
                description="Primitive gcd(19, 5)=1 forward-min period-5 cycle under 3x+5",
            ),
        )
        foil1c = (
            FoilCase(
                name="foil1c_fixed_3x_plus_5_B6_x123",
                foil_family="Foil1c",
                map=ShortcutMap(3, 5),
                x0=123,
                horizon=126,
                expected_survival=True,
                is_primitive=True,
                description="Fixed 3x+5 strict-ballot survivor at B=6, L=126",
                shell_B=6,
            ),
            FoilCase(
                name="foil1c_fixed_3x_plus_5_B7_x171",
                foil_family="Foil1c",
                map=ShortcutMap(3, 5),
                x0=171,
                horizon=147,
                expected_survival=True,
                is_primitive=True,
                description="Fixed 3x+5 strict-ballot survivor at B=7, L=147",
                shell_B=7,
            ),
            FoilCase(
                name="foil1c_fixed_3x_plus_5_B8_x259",
                foil_family="Foil1c",
                map=ShortcutMap(3, 5),
                x0=259,
                horizon=168,
                expected_survival=True,
                is_primitive=True,
                description="Fixed 3x+5 strict-ballot survivor at B=8, L=168",
                shell_B=8,
            ),
        )
        foil2 = (
            FoilCase(
                name="foil2_5x_plus_1_x7",
                foil_family="Foil2",
                map=ShortcutMap(5, 1),
                x0=7,
                horizon=126,
                expected_survival=True,
                is_primitive=True,
                description="Divergent 5x+1 orbit from x0=7 staying in 5-ballot cone",
            ),
        )
        foil3 = reduce(_flatten_pairs, map(_build_foil3_cases, (3, 4)), ())
        return cls(cases=foil1a + foil1b_scaled + foil1b_prim + foil1c + foil2 + foil3)

    @classmethod
    def extended_24(cls, bits_list: Tuple[int, ...] = (6, 8, 10)) -> "FoilGate":
        """Return the 24-case FoilGate: 23 default cases plus primitive `3x - 23` at `x0 = 1671, B = 10`."""
        extra_case = FoilCase(
            name="foil1b_primitive_3x_minus_23_B10_x1671",
            foil_family="Foil1b_Primitive",
            map=ShortcutMap(3, -23),
            x0=1671,
            horizon=210,
            expected_survival=True,
            is_primitive=True,
            description="Primitive gcd(1671, 23)=1 supercritical (19, 12) cycle capture at B=10",
            shell_B=10,
        )
        return cls(cases=cls.default(bits_list=bits_list).cases + (extra_case,))

    @classmethod
    def mod3_26(cls, bits_list: Tuple[int, ...] = (6, 8, 10)) -> "FoilGate":
        """Extend the 24-case FoilGate with two verified primitive `c == 1 (mod 3)` (`3x + 13`) survivors."""
        extra = (
            FoilCase(
                name="foil1c_primitive_3x_plus_13_B5_x35",
                foil_family="Foil1c",
                map=ShortcutMap(3, 13),
                x0=35,
                horizon=105,
                expected_survival=True,
                is_primitive=True,
                description="Primitive c=13==1(mod 3) strict-ballot & dual-compressed survivor at B=5, L=105",
                shell_B=5,
            ),
            FoilCase(
                name="foil1c_primitive_3x_plus_13_B6_x19",
                foil_family="Foil1c",
                map=ShortcutMap(3, 13),
                x0=19,
                horizon=126,
                expected_survival=True,
                is_primitive=True,
                description="Primitive c=13==1(mod 3) strict-ballot & dual-compressed orbit entering 24-cycle at L=126",
                shell_B=6,
            ),
        )
        return cls(cases=cls.extended_24(bits_list=bits_list).cases + extra)

    @classmethod
    def wu_horizon(cls, horizon: int = 600) -> "FoilGate":
        """Build the 16-case Wu-horizon surviving adversarial gate (Foil 1a/1b-/1d/2/3)."""
        eff_l = max(60, horizon)
        foil1a = (
            FoilCase(
                name="foil1a_3x_minus_1_x5",
                foil_family="Foil1a",
                map=ShortcutMap(3, -1),
                x0=5,
                horizon=eff_l,
                expected_survival=True,
                is_primitive=True,
                description="Low-height 3x-1 strict-ballot cycle at x0=5",
            ),
            FoilCase(
                name="foil1a_3x_minus_1_x17",
                foil_family="Foil1a",
                map=ShortcutMap(3, -1),
                x0=17,
                horizon=eff_l,
                expected_survival=True,
                is_primitive=True,
                description="Low-height 3x-1 strict-ballot cycle at x0=17",
            ),
        )

        def _scaled_neg(bits: int) -> FoilCase:
            k_5 = _find_scaled_k5(bits)
            return FoilCase(
                name=f"foil1b_scaled_3x_minus_k_B{bits}",
                foil_family="Foil1b_Scaled",
                map=ShortcutMap(3, -k_5),
                x0=5 * k_5,
                horizon=eff_l,
                expected_survival=True,
                is_primitive=False,
                description=f"3x - {k_5} strict-ballot cycle at 5*{k_5} in [2^{bits}, 2^{bits+1})",
                shell_B=bits,
            )

        def _prim_neg(u_val: int) -> FoilCase:
            x0 = (3 ** u_val) - (1 << u_val)
            c_val = -((3 ** u_val) - (1 << (u_val + 1)))
            return FoilCase(
                name=f"foil1b_primitive_3x_c_u{u_val}",
                foil_family="Foil1b_Primitive",
                map=ShortcutMap(3, c_val),
                x0=x0,
                horizon=eff_l,
                expected_survival=True,
                is_primitive=True,
                description=f"Primitive negative-c cycle x0={x0}, c={c_val} in strict ballot forever",
            )

        foil1b_scaled_neg = tuple(map(_scaled_neg, (6, 8, 10)))
        foil1b_prim_neg = tuple(map(_prim_neg, (3, 4, 5, 6))) + (
            FoilCase(
                name="foil1b_primitive_3x_minus_23_B10_x1671",
                foil_family="Foil1b_Primitive",
                map=ShortcutMap(3, -23),
                x0=1671,
                horizon=eff_l,
                expected_survival=True,
                is_primitive=True,
                description="Primitive gcd(1671, 23)=1 supercritical (19, 12) cycle capture at B=10",
                shell_B=10,
            ),
        )
        foil1d = _build_foil1d_cases(eff_l)
        foil2 = (
            FoilCase(
                name="foil2_5x_plus_1_x7",
                foil_family="Foil2",
                map=ShortcutMap(5, 1),
                x0=7,
                horizon=eff_l,
                expected_survival=True,
                is_primitive=True,
                description="Divergent 5x+1 orbit from x0=7 staying in 5-ballot cone",
            ),
        )
        foil3 = _build_wu_foil3_cases(eff_l)
        return cls(cases=foil1a + foil1b_scaled_neg + foil1b_prim_neg + foil1d + foil2 + foil3)

    def screen(self, hypothesis: Hypothesis) -> FoilReport:
        """Evaluate `hypothesis` across all registered FoilCase instances."""

        def _eval_case(case: FoilCase) -> FoilCaseResult:
            orb = case.build_orbit()
            forbids = bool(hypothesis.applies(orb))
            passed = (not forbids) if case.expected_survival else forbids
            gcd_val = math.gcd(abs(case.x0), abs(case.map.c))
            return FoilCaseResult(
                case_name=case.name,
                foil_family=case.foil_family,
                map_label=case.map.label,
                x0=case.x0,
                c=case.map.c,
                is_primitive=case.is_primitive,
                gcd_x0_c=gcd_val,
                expected_survival=case.expected_survival,
                forbids=forbids,
                passed=passed,
                actual_ballot_depth=orb.ballot_depth,
            )

        results = tuple(map(_eval_case, self.cases))
        prim_cases = tuple(filter(lambda r: r.is_primitive, results))
        scaled_cases = tuple(filter(lambda r: not r.is_primitive, results))
        killed_by = tuple(map(lambda r: r.case_name, filter(lambda r: not r.passed, results)))

        prim_summary = {
            "total": len(prim_cases),
            "passed": sum(1 for r in prim_cases if r.passed),
            "killed": sum(1 for r in prim_cases if not r.passed),
        }
        scaled_summary = {
            "total": len(scaled_cases),
            "passed": sum(1 for r in scaled_cases if r.passed),
            "killed": sum(1 for r in scaled_cases if not r.passed),
        }
        verdict = Verdict.KILLED if killed_by else Verdict.PASSED
        return FoilReport(
            hypothesis_name=hypothesis.name,
            verdict=verdict,
            case_results=results,
            primitive_summary=prim_summary,
            scaled_summary=scaled_summary,
            killed_by=killed_by,
        )


# ---------------------------------------------------------------------------
# Reference Hypotheses Illustrating Precise Foil-Gate Separation
# ---------------------------------------------------------------------------


class ScaleInvariantBallotHypothesis(Hypothesis):
    """Falsified claim: no positive 3x+c orbit can stay ballot-positive or forward-minimum."""

    @property
    def name(self) -> str:
        return "ScaleInvariantBallotHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        return (
            orbit.map.a == 3
            and orbit.x0 > 0
            and (orbit.in_strict_ballot or orbit.is_forward_minimum)
        )


class PrimitiveOnlyHypothesis(Hypothesis):
    """Falsified claim: gcd(x0, c) == 1 alone rules out 3x+c survivors for x0 >= 18."""

    @property
    def name(self) -> str:
        return "PrimitiveOnlyHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        return (
            orbit.map.a == 3
            and orbit.x0 >= 18
            and math.gcd(abs(orbit.x0), abs(orbit.map.c)) == 1
            and (orbit.in_strict_ballot or orbit.is_forward_minimum)
        )


class TranslatedShellBlindHypothesis(Hypothesis):
    """Falsified claim: 3x+1 has no strict-ballot survivors at horizon >= 63 anywhere in [0, 2^L)."""

    @property
    def name(self) -> str:
        return "TranslatedShellBlindHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        return (
            orbit.map.a == 3
            and orbit.map.c == 1
            and orbit.horizon >= 63
            and orbit.in_strict_ballot
        )


class TargetShellFixedOffsetHypothesis(Hypothesis):
    """Lean #580 sharp target-shell single-zero-run supercritical evacuation obstruction."""

    @property
    def name(self) -> str:
        return "TargetShellFixedOffsetHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        if orbit.map.a != 3 or orbit.map.c != 1 or orbit.horizon < 42:
            return False
        bits = orbit.horizon // 21
        if orbit.horizon != 21 * bits or bits < 2:
            return False
        if orbit.x0 >= (1 << (bits + 1)):
            return False
        word = orbit.word
        is_supercritical = (3 ** word.ones) > (1 << word.length)
        return is_supercritical and word.zero_run_count == 1 and orbit.in_strict_ballot


def run_default_foil_suite(bits_list: Tuple[int, ...] = (6, 8, 10)) -> Dict[str, object]:
    """Screen the four reference hypotheses through FoilGate and return serialisable summaries."""
    gate = FoilGate.default(bits_list=bits_list)
    hypotheses: Tuple[Hypothesis, ...] = (
        ScaleInvariantBallotHypothesis(),
        PrimitiveOnlyHypothesis(),
        TranslatedShellBlindHypothesis(),
        TargetShellFixedOffsetHypothesis(),
    )
    reports = tuple(map(lambda h: gate.screen(h).to_dict(), hypotheses))
    return {
        "foil_count": len(gate.cases),
        "bits_list": list(bits_list),
        "reports": list(reports),
    }


def build_extended_24_foil_gate() -> FoilGate:
    """Return the 24-case FoilGate: 23 default cases plus primitive `3x - 23` at `x0 = 1671, B = 10`."""
    return FoilGate.extended_24()


def build_mod3_augmented_26_foil_gate() -> FoilGate:
    """Extend the 24-case FoilGate with two verified primitive `c == 1 (mod 3)` (`3x + 13`) survivors."""
    return FoilGate.mod3_26()


def build_wu_horizon_foil_gate(horizon: int = 600) -> FoilGate:
    """Build the 16-case Wu-horizon surviving adversarial gate (Foil 1a/1b-/1d/2/3)."""
    return FoilGate.wu_horizon(horizon=horizon)


# APAF Bioinformatics | foil_gate.py | Approved | 2026-12-19
