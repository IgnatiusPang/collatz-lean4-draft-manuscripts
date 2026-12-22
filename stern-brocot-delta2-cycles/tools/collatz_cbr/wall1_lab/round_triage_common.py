"""Shared canonical corpus constants, loop-free helpers, OOP bases, and round registry.

Consolidates duplicated fixtures, excision/sampling helpers, analyser/symbolic ABCs, and
declarative metadata across `post615_rapid_triage_tracks`, `external_mines_triage`, and
`round01` through `round11` inside `wall1_lab/` with zero imperative loops and zero circular
imports (`rapid_triage` and `symbolic_triage` are imported lazily where needed).
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from functools import reduce
import random
from typing import Dict, Optional, Sequence, Tuple, TypeVar

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .domain_base import BaseDomainAnalyzer, word_c_from_bits

T = TypeVar("T")

NEG1_CYCLE_POLES: frozenset = frozenset((1, 5, 17))
CANONICAL_CHAMPIONS_5: Tuple[int, ...] = (27, 703, 10087, 35655, 270271)
CANONICAL_CHAMPIONS_9: Tuple[Tuple[int, str], ...] = (
    (27, "3x+1@27"),
    (703, "3x+1@703"),
    (10087, "3x+1@10087"),
    (35655, "3x+1@35655"),
    (270271, "3x+1@270271"),
    (63728127, "3x+1@63728127"),
    (12235060455, "3x+1@12235060455"),
    (2081751768559, "3x+1@2081751768559"),
    (234035706465282524027709439, "3x+1@deep_B87"),
)
CANONICAL_CHAMPIONS_8: Tuple[Tuple[int, str], ...] = CANONICAL_CHAMPIONS_9[:8]
CANONICAL_APER_FOILS_4: Tuple[Tuple[int, int, int, str], ...] = (
    (3, -1, 11025, "3x-1@11025"),
    (3, -23, 4351, "3x-23@4351"),
    (3, 5, 123, "3x+5@123"),
    (3, 13, 19, "3x+13@19"),
)
CANONICAL_APER_FOILS_3: Tuple[Tuple[int, int, int, str], ...] = CANONICAL_APER_FOILS_4[:3]
DEEP_PRIMITIVE_FOILS_4: Tuple[Tuple[int, int, int, str], ...] = (
    (3, -1, 13803531288682196077484033, "3x-1@deep_B83"),
    (3, -23, 144387598576586534119319575, "3x-23@deep_B86"),
    (3, 5, 13869320063917032403372027, "3x+5@deep_B83"),
    (3, 13, 2875218417762713403082739, "3x+13@deep_B81"),
)
FOIL3_SCALED_CONTROLS: Tuple[Tuple[int, int, int, str], ...] = (
    (3, 9, 9 * 703, "Foil3_9*(3x+1@703)"),
    (3, 27, 27 * 703, "Foil3_27*(3x+1@703)"),
)
FOIL3_SCALED_27: Tuple[int, int, int, str] = FOIL3_SCALED_CONTROLS[1]
FOIL2_CONTROL: Tuple[int, int, int, str] = (5, 1, 7, "5x+1@7")
FREE_BALLOT_DEPTHS: frozenset = frozenset((6, 9, 11, 14))
DEFAULT_RAY_ODD_A: Tuple[int, ...] = (1, 5, 7)


def mean_float(vals: Sequence[float]) -> float:
    """Return arithmetic mean of `vals`, or `0.0` when empty."""
    return (sum(vals) / float(len(vals))) if vals else 0.0


def excised_aperiodic_leaves(
    horizon_l: int,
    c_val: int,
    a_val: int = 3,
    excise_neg1: bool = True,
    k_prefix: Optional[int] = None,
) -> Tuple[PrunedTreeNode, ...]:
    """Return `C_L^{aper}` leaves with `1^L` (`c=+1`), `{1,5,17}` (`c=-1`), and optional `1^K` excised."""
    all_ones = (1,) * horizon_l
    leaves = ExactAdelicPrunedTree.build(horizon_l, a_val, c_val).aperiodic_leaves
    base = tuple(
        filter(
            lambda nd: not (
                (c_val == 1 and nd.coord.word_bits == all_ones)
                or (c_val == -1 and excise_neg1 and nd.coord.z_address in NEG1_CYCLE_POLES)
            ),
            leaves,
        )
    )
    if k_prefix is not None and k_prefix >= 1:
        return tuple(filter(lambda nd: not all(map(lambda b: b == 1, nd.coord.word_bits[:k_prefix])), base))
    return base


def sample_sequence_seeded(
    items: Sequence[T],
    max_sample: int,
    rng: Optional[random.Random] = None,
    seed: int = 42,
    preserve_order: bool = False,
) -> Tuple[T, ...]:
    """Deterministically subsample up to `max_sample` items without imperative loops."""
    if len(items) <= max_sample:
        return tuple(items)
    eff_rng = rng if rng is not None else random.Random(seed)
    if preserve_order:
        idxs = sorted(eff_rng.sample(range(len(items)), max_sample))
        return tuple(map(lambda i: items[i], idxs))
    return tuple(eff_rng.sample(list(items), max_sample))


def sample_c_map_word_z_pairs(
    c_val: int,
    horizon_l: int,
    max_sample: int,
    rng: random.Random,
    excise_neg1: bool = False,
) -> Tuple[Tuple[Tuple[int, ...], int], ...]:
    """Sample `(word_bits, z_address)` pairs from `C_L^{aper}` (extending depth-14 roots for `L > 14`)."""
    all_ones = (1,) * horizon_l
    if horizon_l <= 14:
        raw = ExactAdelicPrunedTree.build(horizon_l, 3, c_val).aperiodic_leaves
        filt = tuple(
            filter(
                lambda p: not (c_val == 1 and p[0] == all_ones)
                and not (excise_neg1 and p[1] in NEG1_CYCLE_POLES),
                map(lambda nd: (nd.coord.word_bits, nd.coord.z_address), raw),
            )
        )
        return tuple(rng.sample(list(filt), max_sample)) if len(filt) > max_sample else filt
    raw_pool = ExactAdelicPrunedTree.build(14, 3, c_val).aperiodic_leaves

    def _ext(nd: PrunedTreeNode) -> Optional[Tuple[Tuple[int, ...], int]]:
        def _bstep(
            acc: Tuple[Tuple[int, ...], int, bool],
            t_idx: int,
        ) -> Tuple[Tuple[int, ...], int, bool]:
            if not acc[2]:
                return acc
            b_try = rng.randint(0, 1)
            if (3 ** (acc[1] + b_try)) <= (1 << (t_idx + 1)):
                b_try = 1
            return (
                (acc[0] + (b_try,), acc[1] + b_try, True)
                if (3 ** (acc[1] + b_try)) > (1 << (t_idx + 1))
                else (acc[0], acc[1], False)
            )

        bits, mc, ok = reduce(_bstep, range(14, horizon_l), (nd.coord.word_bits, nd.coord.odd_steps_m, True))
        if not ok:
            return None
        mod2 = 1 << horizon_l
        z_v = ((-c_val * word_c_from_bits(bits, 3)) * pow(3 ** mc, -1, mod2)) % mod2
        return (bits, z_v) if (z_v & 1) == 1 else None

    ext_pairs = tuple(
        filter(
            lambda p: p is not None,
            map(_ext, rng.sample(list(raw_pool), min(len(raw_pool), max_sample * 2))),
        )
    )
    return tuple(
        filter(
            lambda p: not (c_val == 1 and p[0] == all_ones)
            and not (excise_neg1 and p[1] in NEG1_CYCLE_POLES),
            ext_pairs,
        )
    )[:max_sample]  # type: ignore[arg-type,return-value]


def trace_aperiodic_prefix_states(a_val: int, c_val: int, x0: int, max_steps: int) -> Tuple[int, ...]:
    """Trace strictly positive, pairwise-distinct, strict-ballot shortcut orbit prefix states."""

    def _step(
        acc: Tuple[Tuple[int, ...], frozenset, int, bool],
        t_idx: int,
    ) -> Tuple[Tuple[int, ...], frozenset, int, bool]:
        if not acc[3]:
            return acc
        odd = acc[0][-1] & 1
        nxt = ((a_val * acc[0][-1] + c_val) // 2) if odd == 1 else (acc[0][-1] // 2)
        n_ones = acc[2] + odd
        if nxt <= 0 or nxt in acc[1] or (3 ** n_ones) <= (1 << (t_idx + 1)):
            return (acc[0], acc[1], acc[2], False)
        return (acc[0] + (nxt,), acc[1] | frozenset((nxt,)), n_ones, True)

    return reduce(_step, range(max_steps), ((int(x0),), frozenset((int(x0),)), 0, True))[0]


class BaseSymbolicTriageEngine(ABC):
    """Abstract base class for surgical `HAS_SYMPY`-guarded round symbolic verification engines."""

    @staticmethod
    @abstractmethod
    def analyse(horizon_l: int = 8) -> object:
        """Run exact symbolic and dual-interpreter verification at horizon `horizon_l`."""


@dataclass(frozen=True)
class RoundMetaRecord:
    """Declarative metadata record registering one post-`#615` rapid-triage batch or round."""

    batch_name: str
    module_name: str
    triage_specs_fn: str
    symbolic_mode: Optional[str]
    symbolic_result_key: Optional[str]
    symbolic_engine_cls: Optional[str]
    analyzer_cls_name: str
    subwall: str
    baby_problem: str
    de_ids: Tuple[str, ...]
    survived_full_scale: bool = False


POST615_ROUND_REGISTRY: Tuple[RoundMetaRecord, ...] = (
    RoundMetaRecord("post615", "post615_rapid_triage_tracks", "post615_triage_specs", None, None, None, "Post615TracksAnalyzer", "A/B/C", "A/B/C", ("DE-0275",), False),
    RoundMetaRecord("external-mines", "external_mines_triage", "external_mines_triage_specs", None, None, None, "ExternalMinesAnalyzer", "A/B/C", "A/B/C", ("DE-0276", "DE-0277", "DE-0278"), False),
    RoundMetaRecord("round01", "round01_inhomog_cvp_cone", "round01_triage_specs", None, None, None, "InhomogCvpConeAnalyzer", "C", "C", ("DE-0279",), False),
    RoundMetaRecord("round02", "round02_carry_automaton_hmin2", "round02_triage_specs", None, None, None, "CarryAutomatonHMin2Analyzer", "C", "A", ("DE-0280",), False),
    RoundMetaRecord("round03", "round03_mahler_vanderput_2adic", "round03_triage_specs", "mahler-vdp", "two_adic_result", "TwoAdicBasisSymbolicEngine", "MahlerVanDerPut2AdicAnalyzer", "B", "B", ("DE-0281",), False),
    RoundMetaRecord("round04", "round04_nonlinear_gauss_bilinear", "round04_triage_specs", "nonlinear-gauss", "nonlinear_gauss_result", "NonlinearCyclotomicEngine", "NonlinearGaussBilinearAnalyzer", "B", "B", ("DE-0282",), False),
    RoundMetaRecord("round05", "round05_ostrowski_carry_lock", "round05_triage_specs", "ostrowski", "ostrowski_result", "OstrowskiSymbolicEngine", "OstrowskiCarryLockAnalyzer", "C", "A", ("DE-0283",), False),
    RoundMetaRecord("round06", "round06_mitm_groebner_snf", "round06_triage_specs", "mitm-groebner", "mitm_groebner_result", "MitmGroebnerSymbolicEngine", "MitmGroebnerSnfAnalyzer", "C", "C", ("DE-0284",), False),
    RoundMetaRecord("round07", "round07_runlength_transfer_supermartingale", "round07_triage_specs", None, None, None, "RunLengthTransferSupermartingaleAnalyzer", "A", "A", ("DE-0285",), False),
    RoundMetaRecord("round08", "round08_padic_lte_runpairs", "round08_triage_specs", "padic-lte", "padic_lte_result", "PadicLteSymbolicEngine", "PadicLteRunPairAnalyzer", "C", "A", ("DE-0286",), False),
    RoundMetaRecord("round09", "round09_localtime_signed_flow_lp", "round09_triage_specs", "local-time-flow", "local_time_flow_result", "LocalTimeFlowSymbolicEngine", "LocalTimeFlowAnalyzer", "C", "A", ("DE-0287",), False),
    RoundMetaRecord("round10", "round10_biradix_cobham_hankel", "round10_triage_specs", "cobham-2d", "cobham_2d_result", "CobhamBiRadixSymbolicEngine", "CobhamBiRadixAnalyzer", "C", "C", ("DE-0288",), False),
    RoundMetaRecord("round11", "round11_complex_laplace_saddle", "round11_triage_specs", "complex-laplace", "complex_laplace_result", "ComplexLaplaceSymbolicEngine", "ComplexLaplaceSaddleAnalyzer", "B", "B", ("DE-0289",), False),
)

OVERNIGHT_ROUND_REGISTRY: Tuple[RoundMetaRecord, ...] = (
    RoundMetaRecord("evolve-tree-codes", "tree_code_evolution_engines", "", None, None, None, "TreeCodeEvolutionAnalyzer", "A/B/C", "A/B/C", ("DE-0298",), False),
    RoundMetaRecord("unwrapped-poly-intgap", "unwrapped_poly_and_intgap", "", None, None, None, "UnwrappedPolyAndIntGapAnalyzer", "A/C", "A/C", ("DE-0299",), False),
    RoundMetaRecord("base6-ca-srs", "base6_ca_srs", "", None, None, None, "Base6CaSrsAnalyzer", "A/C", "A", ("DE-0300",), False),
    RoundMetaRecord("bit-circuit-proof", "bit_circuit_proof", "", None, None, None, "BitCircuitProofAnalyzer", "C", "A", ("DE-0301",), False),
    RoundMetaRecord("proof-complexity-cuts", "proof_complexity_cuts", "", None, None, None, "ProofComplexityCutsAnalyzer", "C", "A", ("DE-0302",), False),
    RoundMetaRecord("algebraic-sos-pb-proof", "algebraic_sos_pb_proof", "", None, None, None, "AlgebraicSosPbProofAnalyzer", "C", "A", ("DE-0303",), False),
    RoundMetaRecord("bit-polytope-cuts", "bit_polytope_cutting_planes", "", None, None, None, "BitPolytopeCuttingPlanesAnalyzer", "C", "A", ("DE-0304",), False),
    RoundMetaRecord("sat-proof-anatomy", "sat_proof_anatomy", "", None, None, None, "SatProofAnatomyAnalyzer", "C", "A", ("DE-0305",), False),
    RoundMetaRecord("signed-digit-bt", "signed_digit_bt_numeration", "", "signed-digit-bt", None, "SignedDigitSymbolicEngine", "SignedDigitBtAnalyzer", "C", "A", ("DE-0307",), False),
    RoundMetaRecord("padic-cf", "padic_cf_analysis", "", "padic-cf", None, "PadicCFSymbolicEngine", "PadicCFAnalyzer", "B/C", "A/B", ("DE-0308",), False),
    RoundMetaRecord("coding-delsarte", "coding_delsarte_analysis", "", "coding-delsarte", None, "CodingDelsarteSymbolicEngine", "CodingDelsarteAnalyzer", "B/C", "B", ("DE-0309",), False),
    RoundMetaRecord("termination-theory", "termination_theory_analysis", "", "termination-theory", None, "TerminationTheorySymbolicEngine", "TerminationTheoryAnalyzer", "A/C", "A", ("DE-0310",), False),
    RoundMetaRecord("tensor-bp", "tensor_bp_analysis", "", "tensor-bp", None, "TensorNetworkBPSymbolicEngine", "TensorNetworkBPAnalyzer", "C", "A/B", ("DE-0311",), False),
    RoundMetaRecord("oriented-matroid", "oriented_matroid_analysis", "", "oriented-matroid", None, "OrientedMatroidSymbolicEngine", "OrientedMatroidAnalyzer", "C", "A", ("DE-0312",), False),
    RoundMetaRecord("covering-system", "covering_system_analysis", "", "covering-system", None, "CoveringSystemSymbolicEngine", "CoveringSystemAnalyzer", "A/C", "A", ("DE-0313",), False),
    RoundMetaRecord("kloosterman-hyperbolic", "kloosterman_hyperbolic_analysis", "", "kloosterman-hyperbolic", None, "KloostermanSymbolicEngine", "KloostermanHyperbolicAnalyzer", "B", "B", ("DE-0314",), False),
    RoundMetaRecord("chevalley-stickelberger", "chevalley_stickelberger_analysis", "", "chevalley-stickelberger", None, "ChevalleyStickelbergerSymbolicEngine", "ChevalleyStickelbergerAnalyzer", "B/C", "B/C", ("DE-0315",), False),
    RoundMetaRecord("bruhat-tits-ihara", "bruhat_tits_ihara_analysis", "", "bruhat-tits-ihara", None, "BruhatTitsIharaSymbolicEngine", "BruhatTitsIharaAnalyzer", "A/C", "A/C", ("DE-0316",), False),
    RoundMetaRecord("witt-dwork-formal-group", "witt_dwork_formal_group_analysis", "", "witt-dwork-formal-group", None, "WittDworkFormalGroupSymbolicEngine", "WittDworkFormalGroupAnalyzer", "B/C", "B/C", ("DE-0317",), False),
    RoundMetaRecord("abstract-interp-hybrid", "abstract_interp_hybrid_analysis", "", "abstract-interp-hybrid", None, "AbstractInterpSymbolicEngine", "AbstractInterpHybridAnalyzer", "C", "A", ("DE-0318",), False),
)

_META_BY_ANALYZER: Dict[str, RoundMetaRecord] = dict(
    map(lambda r: (r.analyzer_cls_name, r), POST615_ROUND_REGISTRY + OVERNIGHT_ROUND_REGISTRY)
)


class BaseRoundTriageAnalyzer(BaseDomainAnalyzer):
    """Template Method base class shared by all Round 1--11 and overnight domain analyser facades."""

    def __init__(self, config: Optional[object] = None) -> None:
        self._config = config if config is not None else self._default_config()

    @property
    def domain_name(self) -> str:
        """Return canonical domain identifier (overridable by subclasses)."""
        return type(self).__name__

    @property
    def config(self) -> object:
        """Return the immutable configuration instance for this analyser."""
        return self._config

    @property
    def round_meta(self) -> Optional[RoundMetaRecord]:
        """Return the declarative `RoundMetaRecord` registered for this analyser, if any."""
        return _META_BY_ANALYZER.get(type(self).__name__)

    @abstractmethod
    def _default_config(self) -> object:
        """Construct the default frozen configuration for this round analyser."""

    @abstractmethod
    def _run_engine(self, config: object) -> object:
        """Execute the round engine and return a report dataclass or dict."""

    def run(self, config: Optional[object] = None) -> Dict[str, object]:
        """Execute the round engine for `config` (or default) and return a JSON-serialisable dict."""
        eff_cfg = config if config is not None else self._config
        res = self._run_engine(eff_cfg)
        to_dict = getattr(res, "to_dict", None)
        if callable(to_dict):
            return dict(to_dict())
        return dict(res)  # type: ignore[arg-type]

    def run_all(self) -> Dict[str, object]:
        """Run the underlying round engine and return a JSON-serialisable dictionary."""
        return self.run(self._config)

    def as_probe(self) -> object:
        """Return a minimal `Probe`-compatible adapter for facade uniformity."""
        from .rapid_triage import RapidTriageProbe

        return RapidTriageProbe()

    def summarize(self) -> Dict[str, object]:
        """Return identity and registry metadata summary for this round analyser."""
        base = super().summarize()
        meta = self.round_meta
        if meta is not None:
            base["batch_name"] = meta.batch_name
            base["subwall"] = meta.subwall
            base["baby_problem"] = meta.baby_problem
            base["de_ids"] = list(meta.de_ids)
            base["survived_full_scale"] = meta.survived_full_scale
        return base


__all__ = [
    "BaseRoundTriageAnalyzer",
    "BaseSymbolicTriageEngine",
    "CANONICAL_APER_FOILS_3",
    "CANONICAL_APER_FOILS_4",
    "CANONICAL_CHAMPIONS_5",
    "CANONICAL_CHAMPIONS_8",
    "CANONICAL_CHAMPIONS_9",
    "DEEP_PRIMITIVE_FOILS_4",
    "DEFAULT_RAY_ODD_A",
    "FOIL2_CONTROL",
    "FOIL3_SCALED_27",
    "FOIL3_SCALED_CONTROLS",
    "FREE_BALLOT_DEPTHS",
    "NEG1_CYCLE_POLES",
    "OVERNIGHT_ROUND_REGISTRY",
    "POST615_ROUND_REGISTRY",
    "RoundMetaRecord",
    "excised_aperiodic_leaves",
    "mean_float",
    "sample_c_map_word_z_pairs",
    "sample_sequence_seeded",
    "trace_aperiodic_prefix_states",
]

# APAF Bioinformatics | round_triage_common.py | Approved | 2026-12-21
