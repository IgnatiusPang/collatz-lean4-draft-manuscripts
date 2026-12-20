"""Big-Picture post-#598/#599 Aperiodic Collatz Core Synthesiser (`C_L^{aper}`).

Composes `AperiodicBallotCorpus`, `RegimeStratifier`, and the three updated Baby Problem engines
(`BabyAShortRunAnalyzer`, `BabyBOffBackboneAnalyzer`, `BabyCMultiSplitAnalyzer`) to track global
progress on the exact `#596` open target:
    `exists L_0, forall L >= L_0, forall w in C_L^{aper}, 3 * z_L^{+1}(w) > C_9 * (L + 1)^10`
with honest base-rate calibration (`collatz_conjecture_closed = False` until Regime B `h_min = 2`
linear runs or composite `a * 3^v` rays are closed unconditionally).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, Sequence, Tuple

from .cascade_bhargava_supercrit_ops import exact_ballot_address_tree
from .models import Shell, ShortcutMap
from .post598_algebra_primitives import RunPairChainExtractor
from .post598_baby_frontier import (
    BabyAShortRunAnalyzer,
    BabyAShortRunConfig,
    BabyBOffBackboneAnalyzer,
    BabyBOffBackboneConfig,
    BabyCMultiSplitAnalyzer,
    BabyCMultiSplitConfig,
)
from .post598_workbench_base import (
    Post598WorkbenchProbe,
    WorkbenchAnalyzer,
    WorkbenchConfig,
    WorkbenchReport,
)


@dataclass(frozen=True)
class AperiodicBallotCorpus:
    """Exact `#596` filter separating aperiodic strict-ballot trajectories `C_L^{aper}` from cycles."""

    a_val: int = 3
    c_val: int = 1

    def build_corpus(self, horizon_l: int) -> Dict[str, object]:
        """Partition `Z_L^{(c)}` at `horizon_l` into aperiodic seeds vs periodic-cycle seeds."""
        eff_l = max(4, min(18, int(horizon_l)))
        tree = exact_ballot_address_tree(eff_l, self.a_val, abs(self.c_val))
        mod_l = 1 << eff_l
        raw_zs = tuple(
            sorted(
                map(
                    lambda node: int(node[0])
                    if self.c_val > 0
                    else ((mod_l - int(node[0])) % mod_l),
                    tree,
                )
            )
        )
        sm = ShortcutMap(self.a_val, self.c_val)

        def _classify(z0: int) -> Tuple[int, bool, int, float]:
            orb = sm.orbit(z0, eff_l)
            is_aper = len(set(orb.states)) == len(orb.states)
            chain = RunPairChainExtractor.extract(orb)
            return (z0, is_aper, chain.h_min, chain.atomic_r_le2_fraction)

        classified = tuple(map(_classify, raw_zs))
        aper_items = tuple(filter(lambda item: item[1], classified))
        periodic_items = tuple(filter(lambda item: not item[1], classified))
        min_aper = aper_items[0][0] if aper_items else None
        hmin2_items = tuple(filter(lambda item: item[2] == 2, aper_items))
        hmin2_share = (
            float(len(hmin2_items)) / float(len(aper_items)) if aper_items else 0.0
        )
        return {
            "horizon_L": eff_l,
            "total_strict_ballot": len(classified),
            "aperiodic_count": len(aper_items),
            "periodic_count": len(periodic_items),
            "periodic_seeds": tuple(map(lambda item: item[0], periodic_items[:8])),
            "min_aperiodic_z": min_aper,
            "aperiodic_hmin2_fraction": round(hmin2_share, 4),
        }


@dataclass(frozen=True)
class RegimeStratifier:
    """Stratify shell `[2^B, 2^{B+1})` strict-ballot survivors across the `[2B, 21B]` transition."""

    shell_bits: Tuple[int, ...] = (8, 10)
    horizon_multipliers: Tuple[int, ...] = (2, 4, 6, 8)

    def profile_phase_transition(self) -> Tuple[Dict[str, object], ...]:
        """Track survivor decay & Regime-B `h_min = 2` dominance across `L = m * B`."""
        sm_pos = ShortcutMap(3, 1)

        def _for_b(b_len: int) -> Dict[str, object]:
            shell = Shell(B=b_len)

            def _at_mult(mult: int) -> Tuple[int, int, int]:
                h_len = mult * b_len
                survs = shell.strict_ballot_survivors(sm_pos, horizon=h_len)
                aper_survs = tuple(
                    filter(lambda orb: len(set(orb.states)) == len(orb.states), survs)
                )
                hmin2_cnt = len(
                    tuple(
                        filter(
                            lambda orb: RunPairChainExtractor.extract(orb).h_min == 2,
                            aper_survs,
                        )
                    )
                )
                return (len(survs), len(aper_survs), hmin2_cnt)

            stats = tuple(map(_at_mult, self.horizon_multipliers))
            return {
                "B": b_len,
                "multipliers": self.horizon_multipliers,
                "survivor_counts": tuple(map(lambda s: s[0], stats)),
                "aperiodic_counts": tuple(map(lambda s: s[1], stats)),
                "regime_b_hmin2_counts": tuple(map(lambda s: s[2], stats)),
            }

        return tuple(map(_for_b, self.shell_bits))


@dataclass(frozen=True)
class BigPictureConfig(WorkbenchConfig):
    """Configuration for the unified post-#598/#599 Big-Picture Aperiodic Core Synthesiser."""

    corpus_horizons: Tuple[int, ...] = (12, 15)
    shell_bits: Tuple[int, ...] = (8, 10)
    horizon_multipliers: Tuple[int, ...] = (2, 4, 6, 8)
    delta: float = 0.06


@dataclass(frozen=True)
class AperiodicClosureLedger(WorkbenchReport):
    """Unified, base-rate-calibrated closure ledger connecting Baby Problems A, B, C to Collatz."""

    _exact_viols: int
    open_target_formula: str
    collatz_conjecture_closed: bool
    mellin_595_cleared_fraction: float
    mellin_unsigned_cs_ceiling: float
    b128_100pct_conductor_win_over_main: float
    b128_phys_offbackbone_l1_over_main: float
    aperiodic_corpus_rows: Tuple[Dict[str, object], ...]
    foil1a_negative_corpus_row: Dict[str, object]
    phase_transition_rows: Tuple[Dict[str, object], ...]
    baby_a_summary: Dict[str, object]
    baby_b_summary: Dict[str, object]
    baby_c_summary: Dict[str, object]
    remaining_cliff_face_bottlenecks: Tuple[str, ...]

    @property
    def exact_viols(self) -> int:
        return self._exact_viols

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self._exact_viols,
            "open_target_formula": self.open_target_formula,
            "collatz_conjecture_closed": self.collatz_conjecture_closed,
            "mellin_595_cleared_fraction": self.mellin_595_cleared_fraction,
            "mellin_unsigned_cs_ceiling": self.mellin_unsigned_cs_ceiling,
            "b128_100pct_conductor_win_over_main": self.b128_100pct_conductor_win_over_main,
            "b128_phys_offbackbone_l1_over_main": self.b128_phys_offbackbone_l1_over_main,
            "aperiodic_corpus_rows": list(self.aperiodic_corpus_rows),
            "foil1a_negative_corpus_row": self.foil1a_negative_corpus_row,
            "phase_transition_rows": list(self.phase_transition_rows),
            "baby_a_summary": self.baby_a_summary,
            "baby_b_summary": self.baby_b_summary,
            "baby_c_summary": self.baby_c_summary,
            "remaining_cliff_face_bottlenecks": list(self.remaining_cliff_face_bottlenecks),
        }


class AperiodicCoreSynthesizer:
    """Compose Baby A, B, and C engines with `#596` aperiodic corpus & `[2B, 8B]` transition scans."""

    @staticmethod
    def synthesize(cfg: BigPictureConfig) -> AperiodicClosureLedger:
        pos_corpus = AperiodicBallotCorpus(a_val=3, c_val=1)
        neg_corpus = AperiodicBallotCorpus(a_val=3, c_val=-1)
        corpus_rows = tuple(map(pos_corpus.build_corpus, cfg.corpus_horizons))
        neg_row = neg_corpus.build_corpus(cfg.corpus_horizons[-1])

        # Verify #596 aperiodic separation: 3x+1 has 0 periodic seeds in Z_L^(+1), while 3x-1 captures {1, 5, 17}!
        pos_cyc_viols = sum(map(lambda r: int(r["periodic_count"]), corpus_rows))
        neg_cyc_ok = 0 if int(neg_row["periodic_count"]) >= 2 else 1

        transition_rows = RegimeStratifier(
            shell_bits=cfg.shell_bits,
            horizon_multipliers=cfg.horizon_multipliers,
        ).profile_phase_transition()

        rep_a = BabyAShortRunAnalyzer(
            BabyAShortRunConfig(seed=cfg.seed, max_orbit_steps=200)
        ).analyze()
        rep_b = BabyBOffBackboneAnalyzer(
            BabyBOffBackboneConfig(
                seed=cfg.seed,
                delta=cfg.delta,
                fft_check_bits=(10, 12),
                large_b_scales=(32, 64, 96, 128),
                slice_dp_bits=(16, 32),
            )
        ).analyze()
        rep_c = BabyCMultiSplitAnalyzer(
            BabyCMultiSplitConfig(seed=cfg.seed, jet_horizons=(10, 12))
        ).analyze()

        total_viols = (
            pos_cyc_viols
            + neg_cyc_ok
            + rep_a.exact_viols
            + rep_b.exact_viols
            + rep_c.exact_viols
        )
        last_large_b = rep_b.large_b_100pct_rows[-1]
        return AperiodicClosureLedger(
            _exact_viols=total_viols,
            open_target_formula="forall L >= L_0, forall w in C_L^{aper}, 3 * z_L^{+1}(w) > C_9 * (L + 1)^10",
            collatz_conjecture_closed=False,
            mellin_595_cleared_fraction=float(rep_b.clearance_benchmarks["alpha_595_slice_l4"]),
            mellin_unsigned_cs_ceiling=float(
                rep_b.clearance_benchmarks["unsigned_cs_ceiling_slice_g4_0"]
            ),
            b128_100pct_conductor_win_over_main=float(last_large_b["win_over_main"]),
            b128_phys_offbackbone_l1_over_main=float(last_large_b["l1_phys_off_over_main"]),
            aperiodic_corpus_rows=corpus_rows,
            foil1a_negative_corpus_row=neg_row,
            phase_transition_rows=transition_rows,
            baby_a_summary={
                "exact_viols": rep_a.exact_viols,
                "champions_audited": len(rep_a.rows),
            },
            baby_b_summary={
                "exact_viols": rep_b.exact_viols,
                "dp_recon_max_err": rep_b.dp_recon_max_err,
                "mellin_phys_twin_max_err": rep_b.mellin_phys_twin_max_err,
                "rho_third_resonance": round(rep_b.rho_third_resonance, 6),
            },
            baby_c_summary={
                "exact_viols": rep_c.exact_viols,
                "num_interior_cuts": rep_c.num_interior_cuts,
                "jet_multiplicity": rep_c.jet_multiplicity,
            },
            remaining_cliff_face_bottlenecks=(
                "Front A (Regime B): cancellation across ~0.24 L short carry-coupled steps (h_min = 2, r_i in {1, 2}).",
                "Front B (Top 3.63% Mellin / L^1 ceiling): rigorous physical-space contraction across composite a * 3^v rays & delta -> 1.",
                "Front C (Multi-Split MITM): algebraic bi-radix incompatibility between r_3(w_{<=t_j}) and r_2(w_{>t_j}) beyond cardinality.",
            ),
        )


class BigPictureAperiodicCoreProbe(Post598WorkbenchProbe):
    """Unified OOP probe synthesising post-#598/#599 progress on `#596`'s aperiodic Collatz core."""

    @property
    def name(self) -> str:
        return "big_picture_aperiodic_core_probe"

    def default_config(self) -> BigPictureConfig:
        return BigPictureConfig()

    def execute_engine(self, cfg: WorkbenchConfig) -> AperiodicClosureLedger:
        eff_cfg = cfg if isinstance(cfg, BigPictureConfig) else BigPictureConfig(seed=cfg.seed)
        return AperiodicCoreSynthesizer.synthesize(eff_cfg)


@dataclass(frozen=True)
class BigPictureAperiodicCoreAnalyzer(WorkbenchAnalyzer):
    """Immutable `*Analyzer` facade for the Big-Picture Aperiodic Collatz Core Synthesiser."""

    config: BigPictureConfig = BigPictureConfig()

    def as_probe(self) -> BigPictureAperiodicCoreProbe:
        return BigPictureAperiodicCoreProbe()

    def analyze(self) -> AperiodicClosureLedger:
        return AperiodicCoreSynthesizer.synthesize(self.config)


__all__ = [
    "AperiodicBallotCorpus",
    "AperiodicClosureLedger",
    "AperiodicCoreSynthesizer",
    "BigPictureAperiodicCoreAnalyzer",
    "BigPictureAperiodicCoreProbe",
    "BigPictureConfig",
    "RegimeStratifier",
]

# APAF Bioinformatics | post598_big_picture_synthesizer.py | Approved | 2026-12-20
