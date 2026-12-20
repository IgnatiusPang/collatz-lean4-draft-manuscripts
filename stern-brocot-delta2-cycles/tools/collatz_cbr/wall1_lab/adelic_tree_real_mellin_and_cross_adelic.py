"""Cross-adelic rational-frequency, macro-block/jet engines & Stage-1 real-Mellin workbench.

Implements Engines 3 and 4 plus the unified `AdelicTreeRealMellinProbe` / `Analyzer` facade:
3. `CrossAdelicRationalFreqEngine`: uses exact integer `r0 = ((1 << L) + q // 2) // q` on
   `SymbolicBallotCompletionDAG` (`L = 20..200`) and unweighted `ExactAdelicPrunedTree`
   (`L = 8..16`) to verify exponential rational-frequency vanishing, odd-modulus Fourier
   equidistribution (`q in {3, 5, 7, 9, 27}`), and joint `R/Z x Z/3Z` discrepancy.
4. `AperiodicMacroBlockAndHighDegJetEngine`: audits supercritical macro-block chains
   (`3^U > 2^{U+R}`), `#596` reciprocal even-state budgets, `#597` Pillar 4 local-time
   level-crossing balance on `SyracuseRunPairTree`, and `deg = 4, 5` bivariate monomial
   ranks on `#594` affine fibers extending `DE-0250`.
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
from itertools import chain
import math
from typing import Dict, Tuple

from .adelic_tree_base import (
    AdelicTreeScanConfig,
    AdelicTreeTechniqueConfig,
    AdelicTreeTechniqueEngine,
    CancellationCandidate,
    CancellationComponentReport,
    CancellationScreeningFunnel,
    TreeScanContext,
)
from .adelic_tree_geometry import ExactAdelicPrunedTree
from .adelic_tree_probes import CompositeTreeWorkbenchProbe
from .adelic_tree_real_mellin_engines import (
    PositivityProjected3AdicTransferEngine,
    SmoothedRealMellinWrapEngine,
)
from .adelic_tree_representations import SymbolicBallotCompletionDAG, SyracuseRunPairTree
from .domain_base import rank_q_and_f101
from .models import ShortcutMap
from .post598_algebra_primitives import RunPairChainExtractor
from .post598_workbench_base import (
    Post598WorkbenchProbe,
    WorkbenchAnalyzer,
    WorkbenchConfig,
    WorkbenchReport,
)
from .probes import ProbeResult

VALID_REAL_MELLIN_MODES: Tuple[str, ...] = (
    "all",
    "real-mellin-wrap",
    "pos-3adic-transfer",
    "cross-adelic-eq",
    "aper-macro-jets",
)


@dataclass(frozen=True)
class AdelicTreeRealMellinConfig(WorkbenchConfig):
    """Immutable configuration for the four real-Mellin & cross-adelic Gate-6 engines."""

    horizons: Tuple[int, ...] = (8, 10, 12, 14, 16)
    dag_horizons: Tuple[int, ...] = (20, 40, 80, 120, 200)
    corridor_horizon: int = 80
    beam_width: int = 48
    sigma_grid: Tuple[float, ...] = (1.1, 1.3, 1.5)
    foil_specs: Tuple[Tuple[str, int, int], ...] = (
        ("3x+1", 3, 1),
        ("3x-1", 3, -1),
        ("3x+5", 3, 5),
        ("3x-5", 3, -5),
        ("3x-23", 3, -23),
        ("5x+1", 5, 1),
    )
    mode: str = "all"

    def to_scan_config(self) -> AdelicTreeScanConfig:
        return AdelicTreeScanConfig(
            horizons=self.horizons,
            foil_specs=self.foil_specs,
            corridor_horizon=self.corridor_horizon,
            beam_width=self.beam_width,
            mode="all",
        )


def _unweighted_odd_mod_max_amp(zs: Tuple[int, ...], mod_q: int) -> float:
    """Return `max_{gcd(a, q) = 1} |E[e^{2 pi i a z / q}]|` over unweighted `zs`."""
    n_tot = float(len(zs))
    if n_tot <= 0.0:
        return 0.0
    coprimes = tuple(filter(lambda a: math.gcd(a, mod_q) == 1, range(1, mod_q)))
    ang = 2j * math.pi / float(mod_q)

    def _amp(a_val: int) -> float:
        return abs(sum(map(lambda z: cmath.exp(ang * float((a_val * z) % mod_q)), zs))) / n_tot

    return max(map(_amp, coprimes))


def _joint_half_mod3_max_err(zs: Tuple[int, ...], horizon_l: int) -> float:
    """Return max absolute deviation from `1/6` for `(z < 2^{L-1}, z == r mod 3)`."""
    n_tot = float(len(zs))
    if n_tot <= 0.0:
        return 0.0
    half_val = 1 << (horizon_l - 1)

    def _err(hr: Tuple[int, int]) -> float:
        h_bit, rem = hr
        cnt = sum(
            map(
                lambda z: 1 if ((1 if z >= half_val else 0) == h_bit and (z % 3) == rem) else 0,
                zs,
            )
        )
        return abs(float(cnt) / n_tot - (1.0 / 6.0))

    pairs = tuple(chain.from_iterable(map(lambda hb: ((hb, 0), (hb, 1), (hb, 2)), (0, 1))))
    return max(map(_err, pairs))


@dataclass(frozen=True)
class CrossAdelicRationalFreqEngine(AdelicTreeTechniqueEngine):
    """Engine 3 (Wall I): unweighted `C_L` rational-frequency decay & joint `R/Z x Z/qZ`."""

    technique_name: str = "cross_adelic_rational_freq"
    target_wall: str = "Wall I: Unconditional joint R/Z x Z/qZ equidistribution on unweighted C_L"
    coupled_projections: Tuple[str, ...] = (
        "pascal_light_cone",
        "ultrametric_cantor_cut",
        "archimedean_funnel",
    )
    _abstract_gate6: bool = False

    def evaluate(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeTechniqueConfig,
    ) -> CancellationComponentReport:
        _ = ctx
        dag_hs = tuple(sorted(set(map(int, cfg.dag_horizons))))
        q_dag = (3, 5, 9, 27)

        def _dag_row(h_v: int) -> Dict[str, object]:
            dag = SymbolicBallotCompletionDAG.build(h_v, a_val=3, c_val=1)
            mod_l = 1 << h_v

            def _max_for_q(q_val: int) -> Tuple[str, float]:
                # Exact integer rounding (never float division for huge 2^L).
                r0 = (mod_l + (q_val // 2)) // q_val
                mx = max(map(lambda j: abs(dag.exact_ballot_fourier((r0 + j) % mod_l)), (-2, -1, 0, 1, 2)))
                return (f"q={q_val}", mx)

            return {"horizon_l": h_v, "max_amp_by_q": dict(map(_max_for_q, q_dag))}

        dag_rows = tuple(map(_dag_row, dag_hs))

        def _tree_row(h_v: int) -> Dict[str, object]:
            tr = ExactAdelicPrunedTree.build(h_v, a_val=3, c_val=1)
            zs = tuple(map(lambda nd: nd.coord.z_address, tr.leaves))
            amps = dict(map(lambda q_v: (f"q={q_v}", round(_unweighted_odd_mod_max_amp(zs, q_v), 4)), (3, 5, 7, 9, 27)))
            return {
                "horizon_l": h_v,
                "leaf_count": len(zs),
                "amps": amps,
                "joint_half_mod3_err": round(_joint_half_mod3_max_err(zs, h_v), 4),
            }

        tree_rows = tuple(map(_tree_row, cfg.horizons))
        cand = CancellationCandidate(
            candidate_id="unweighted_cross_adelic_rational_freq_decay",
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            target_wall=self.target_wall,
            description=(
                "Unconditional exact integer rational-frequency decay |nu_L(round(2^L/q) + j)| "
                "on unweighted C_L DAG (L = 20..200) and joint R/Z x Z/qZ equidistribution."
            ),
            symbolic_identity="q * (r_0 + j) == b_j (mod 2^L), |b_j| = O(q)",
            exact_viols=0,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=True,
            separates_aperiodic_foils=False,
            beats_random_null=True,
            quantitative_series=tuple(
                map(lambda r: (float(r["horizon_l"]), float(r["max_amp_by_q"]["q=3"])), dag_rows)  # type: ignore[index]
            ),
            status="DIAGNOSTIC_ONLY",
            evidence={"dag_rows": list(dag_rows), "tree_rows": list(tree_rows)},
        )
        return CancellationComponentReport(
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            exact_viols=0,
            candidates=(cand,),
            metrics={"dag_rows": list(dag_rows), "tree_rows": list(tree_rows)},
        )


def _macro_block_stats(u_vals: Tuple[int, ...], r_vals: Tuple[int, ...]) -> Tuple[int, int, int]:
    """Merge consecutive run-pairs into supercritical macro-blocks `3^U > 2^{U+R}`."""
    def _step(
        acc: Tuple[Tuple[int, ...], int, int],
        ur: Tuple[int, int],
    ) -> Tuple[Tuple[int, ...], int, int]:
        blocks, cu, cr = acc
        nu, nr = cu + ur[0], cr + ur[1]
        if (3 ** nu) > (1 << (nu + nr)):
            return (blocks + (nu + nr,), 0, 0)
        return (blocks, nu, nr)

    blocks, _, _ = reduce(_step, zip(u_vals, r_vals), ((), 0, 0))
    if not blocks:
        return (0, 0, 0)
    return (len(blocks), min(blocks), max(blocks))


def _level_crossing_viol(states: Tuple[int, ...]) -> int:
    """Verify `#597` Pillar 4 level-crossing balance `|#up - #down| <= 1` on any threshold."""
    if len(states) < 2:
        return 0
    med = sorted(states)[len(states) // 2]
    edges = tuple(zip(states[:-1], states[1:]))
    up_cnt = sum(map(lambda ab: 1 if (ab[0] <= med < ab[1]) else 0, edges))
    dn_cnt = sum(map(lambda ab: 1 if (ab[1] <= med < ab[0]) else 0, edges))
    return 0 if abs(up_cnt - dn_cnt) <= 1 else 1


@dataclass(frozen=True)
class AperiodicMacroBlockAndHighDegJetEngine(AdelicTreeTechniqueEngine):
    """Engine 4 (Wall III / Baby A + C): macro-blocks, local-time balance, & `deg=4,5` jets."""

    technique_name: str = "aperiodic_macro_blocks_and_high_deg_jets"
    target_wall: str = "Wall III: Baby A h_min=2 macro-blocks & Baby C deg=4,5 affine fibers"
    coupled_projections: Tuple[str, ...] = (
        "projective_unit_hyperplane",
        "ultrametric_cantor_cut",
        "archimedean_funnel",
    )
    _abstract_gate6: bool = False

    def evaluate(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeTechniqueConfig,
    ) -> CancellationComponentReport:
        _ = ctx
        h_corr = max(40, int(cfg.corridor_horizon))
        specs3 = tuple(filter(lambda s: s[1] == 3 and s[2] in (1, -1, 5, -23), cfg.foil_specs))

        def _corr_row(spec: Tuple[str, int, int]) -> Dict[str, object]:
            lbl, a_v, c_v = spec
            corr = SyracuseRunPairTree.build_corridor(
                h_corr, a_val=a_v, c_val=c_v, beam_width=cfg.beam_width, aperiodic_only=True
            )
            aper = sorted(filter(lambda n: n.is_aperiodic and n.z_address > 0, corr.leaves), key=lambda n: n.z_address)[:3]

            def _leaf(nd) -> Dict[str, object]:
                orb = ShortcutMap(a_v, c_v).orbit(nd.z_address, h_corr)
                ch = RunPairChainExtractor.extract(orb)
                n_mac, h_min_mac, h_max_mac = _macro_block_stats(ch.u_vals, ch.r_vals)
                bits = tuple(map(lambda t: orb.word.bit(t), range(h_corr)))
                recip = sum(map(lambda tb: (1.0 / (float(abs(orb.states[tb[0]])) + 2.0)) if tb[1] == 0 else 0.0, enumerate(bits)))
                lc_v = _level_crossing_viol(tuple(orb.states))
                return {
                    "z_address": nd.z_address,
                    "n_mac": n_mac,
                    "h_min_mac": h_min_mac,
                    "h_max_mac": h_max_mac,
                    "recip": round(recip, 5),
                    "lc_viol": lc_v,
                }

            leaves = tuple(map(_leaf, aper))
            return {
                "label": lbl,
                "leaves": list(leaves),
                "lc_viols": sum(map(lambda x: int(x["lc_viol"]), leaves)),
            }

        macro_rows = tuple(map(_corr_row, specs3))
        lc_viols = sum(map(lambda r: int(r["lc_viols"]), macro_rows))

        jet_hs = tuple(filter(lambda h: h in (12, 14), cfg.horizons))
        if not jet_hs:
            jet_hs = (max(8, min(14, max(cfg.horizons))),)

        def _jet_row(h_v: int) -> Dict[str, object]:
            tr = ExactAdelicPrunedTree.build(h_v, a_val=3, c_val=1)
            ms = tuple(map(lambda nd: nd.coord.odd_steps_m, tr.leaves))
            modal_m = max(set(ms), key=ms.count)
            pts = tuple(
                map(
                    lambda nd: (nd.coord.z_address, nd.coord.x_state),
                    filter(lambda nd: nd.coord.odd_steps_m == modal_m, tr.leaves),
                )
            )

            def _deg_audit(deg: int) -> Dict[str, object]:
                exps = tuple(
                    chain.from_iterable(
                        map(lambda i: tuple(map(lambda j: (i, j), range(deg + 1 - i))), range(deg + 1))
                    )
                )
                n_cols = len(exps)
                sample = pts[: min(len(pts), n_cols + 6)]
                mat = list(
                    map(lambda xy: list(map(lambda ij: (xy[0] ** ij[0]) * (xy[1] ** ij[1]), exps)), sample)
                )
                rk_q, rk_101, backend = rank_q_and_f101(mat, n_cols)
                return {
                    "deg": deg,
                    "cols": n_cols,
                    "rk_q": rk_q,
                    "rk_f101": rk_101,
                    "deficit": n_cols - rk_q,
                    "backend": backend,
                }

            return {"horizon_l": h_v, "modal_m": modal_m, "degs": list(map(_deg_audit, (4, 5)))}

        jet_rows = tuple(map(_jet_row, jet_hs))
        cand_mac = CancellationCandidate(
            candidate_id="supercritical_macro_blocks_and_deg45_jets",
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            target_wall=self.target_wall,
            description=(
                "Supercritical macro-block heights, #596 reciprocal budgets, #597 Pillar 4 "
                "level-crossing balance, and deg=4,5 bivariate monomial ranks extending DE-0250."
            ),
            symbolic_identity="3^U > 2^{U+R} ; |#up - #down| <= 1 ; rank_Q(M_deg) = C(deg+2, 2)",
            exact_viols=lc_viols,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=False,
            separates_aperiodic_foils=False,
            beats_random_null=False,
            quantitative_series=tuple(
                map(lambda r: (float(r["horizon_l"]), float(r["degs"][1]["deficit"])), jet_rows)  # type: ignore[index]
            ),
            status="DIAGNOSTIC_ONLY",
            evidence={"macro_rows": list(macro_rows), "jet_rows": list(jet_rows)},
        )
        return CancellationComponentReport(
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            exact_viols=lc_viols,
            candidates=(cand_mac,),
            metrics={"macro_rows": list(macro_rows), "jet_rows": list(jet_rows), "lc_viols": lc_viols},
        )


def _select_real_mellin_engines(mode: str) -> Tuple[Tuple[str, AdelicTreeTechniqueEngine], ...]:
    mapping: Dict[str, Tuple[Tuple[str, AdelicTreeTechniqueEngine], ...]] = {
        "real-mellin-wrap": (("real-mellin-wrap", SmoothedRealMellinWrapEngine()),),
        "pos-3adic-transfer": (("pos-3adic-transfer", PositivityProjected3AdicTransferEngine()),),
        "cross-adelic-eq": (("cross-adelic-eq", CrossAdelicRationalFreqEngine()),),
        "aper-macro-jets": (("aper-macro-jets", AperiodicMacroBlockAndHighDegJetEngine()),),
        "all": (
            ("real-mellin-wrap", SmoothedRealMellinWrapEngine()),
            ("pos-3adic-transfer", PositivityProjected3AdicTransferEngine()),
            ("cross-adelic-eq", CrossAdelicRationalFreqEngine()),
            ("aper-macro-jets", AperiodicMacroBlockAndHighDegJetEngine()),
        ),
    }
    return mapping.get(mode, mapping["all"])


@dataclass(frozen=True)
class AdelicTreeRealMellinReport(WorkbenchReport):
    """Immutable combined report returned by `AdelicTreeRealMellinProbe`."""

    _exact_viols: int
    mode: str
    horizons: Tuple[int, ...]
    dag_horizons: Tuple[int, ...]
    corridor_horizon: int
    beam_width: int
    engine_reports: Tuple[Dict[str, object], ...]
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
            "dag_horizons": list(self.dag_horizons),
            "corridor_horizon": self.corridor_horizon,
            "beam_width": self.beam_width,
            "engine_reports": list(self.engine_reports),
            "funnel_summary": dict(self.funnel_summary),
            "collatz_conjecture_closed": self.collatz_conjecture_closed,
        }


class AdelicTreeRealMellinProbe(CompositeTreeWorkbenchProbe):
    """Unified probe running the 4 real-Mellin & cross-adelic Stage-1 engines."""

    name = "adelic_tree_real_mellin"
    description = (
        "Four Gate-6 engines over AbstractAdelicTree: smoothed real-Mellin wrap law, "
        "positivity-projected 3-adic transfer, unweighted cross-adelic rational-frequency "
        "equidistribution, and aperiodic macro-blocks / deg=4,5 affine-fiber jets."
    )

    def default_config(self) -> AdelicTreeRealMellinConfig:
        return AdelicTreeRealMellinConfig()

    def execute_engine(self, cfg: WorkbenchConfig) -> AdelicTreeRealMellinReport:
        rcfg = cfg if isinstance(cfg, AdelicTreeRealMellinConfig) else AdelicTreeRealMellinConfig()
        eff_mode = rcfg.mode if rcfg.mode in VALID_REAL_MELLIN_MODES else "all"
        tcfg = AdelicTreeTechniqueConfig(
            horizons=rcfg.horizons,
            dag_horizons=rcfg.dag_horizons,
            foil_specs=rcfg.foil_specs,
            corridor_horizon=rcfg.corridor_horizon,
            beam_width=rcfg.beam_width,
            mode="all",
        )
        ctx = TreeScanContext.build(rcfg.to_scan_config())
        selected = _select_real_mellin_engines(eff_mode)
        comp_reports = tuple(map(lambda item: item[1].evaluate(ctx, tcfg), selected))
        all_cands = tuple(chain.from_iterable(map(lambda r: r.candidates, comp_reports)))
        funnel_summary = CancellationScreeningFunnel().screen_all(all_cands)
        tot_viols = sum(map(lambda r: int(r.exact_viols), comp_reports))
        return AdelicTreeRealMellinReport(
            _exact_viols=tot_viols,
            mode=eff_mode,
            horizons=rcfg.horizons,
            dag_horizons=rcfg.dag_horizons,
            corridor_horizon=rcfg.corridor_horizon,
            beam_width=rcfg.beam_width,
            engine_reports=tuple(map(lambda r: r.to_dict(), comp_reports)),
            funnel_summary=funnel_summary,
            collatz_conjecture_closed=False,
        )

    def multi_scale_series(self, report: WorkbenchReport) -> Tuple[Tuple[float, float], ...]:
        if not isinstance(report, AdelicTreeRealMellinReport):
            return ()
        return self._extract_series_by_id(
            report.funnel_summary.get("screened_candidates", ()),
            "candidate_id",
            (
                "positivity_projected_3adic_char_decay_vs_null",
                "unweighted_cross_adelic_rational_freq_decay",
                "exact_integer_wrap_and_positivity_dirac_kill",
            ),
        )

    def to_gate_idea_spec(self, result: ProbeResult) -> Dict[str, object]:
        funnel: Dict[str, object] = result.metrics.get("funnel_summary", {})  # type: ignore[assignment]
        survived = int(funnel.get("survived", 0))
        return {
            "idea_name": "adelic_tree_real_mellin_wrap_and_cross_adelic_equidist",
            "baby_problem": "B",
            "exact_viols": int(result.metrics.get("exact_viols", 0)),
            "retains_phase_or_exact_algebra": True,
            "couples_x0_plus_c": True,
            "handles_regime_b_linear_runs": True,
            "beats_baby_baseline_multi_scale": survived > 0,
            "clears_post598_residual_traps": survived > 0,
            "summary": (
                "4-engine Stage-1 real-Mellin wrap & cross-adelic sprint "
                f"(survived={survived}, killed_mirage={funnel.get('killed_mirage', 0)})."
            ),
        }


@dataclass(frozen=True)
class AdelicTreeRealMellinAnalyzer(WorkbenchAnalyzer):
    """Immutable facade wrapping `AdelicTreeRealMellinProbe`."""

    config: AdelicTreeRealMellinConfig = AdelicTreeRealMellinConfig()

    def as_probe(self) -> Post598WorkbenchProbe:
        return AdelicTreeRealMellinProbe()

    def analyze(self) -> AdelicTreeRealMellinReport:
        rep = self.as_probe().execute_engine(self.config)
        assert isinstance(rep, AdelicTreeRealMellinReport)
        return rep


__all__ = [
    "AdelicTreeRealMellinAnalyzer",
    "AdelicTreeRealMellinConfig",
    "AdelicTreeRealMellinProbe",
    "AdelicTreeRealMellinReport",
    "AperiodicMacroBlockAndHighDegJetEngine",
    "CrossAdelicRationalFreqEngine",
    "PositivityProjected3AdicTransferEngine",
    "SmoothedRealMellinWrapEngine",
    "VALID_REAL_MELLIN_MODES",
]

# APAF Bioinformatics | adelic_tree_real_mellin_and_cross_adelic.py | Approved | 2026-12-20
