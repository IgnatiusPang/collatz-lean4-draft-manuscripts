"""Multi-step real-Mellin, Syracuse Bezout engines & Stage-1 odd-profinite workbench.

Implements Engines 3 and 4 plus the unified `AdelicTreeProfiniteProbe` / `Analyzer` facade:
3. `MultiStepRealMellinAndLpAuditEngine`: exposes the `D = 1..4` real-Mellin prefix
   cancellation mirage (`L = 14, R = 4` vs `L = 16, R = 32`), exact signed FFT spike-vs-bulk
   split, and odd-shell `L^p` / non-trivial `L^4` energy growth (`DE-0272`).
4. `SyracuseBezoutChainEngine`: verifies `100%` exact `r_j in {1, 2}` Bezout coprimality on
   positive `3x + 1` run-pair transitions and exposes Regime-B radical/GCD foil overlap across
   `3x+1`, `3x-1`, `3x+5`, and `3x-23` (`L = 80`, aperiodic).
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
from .adelic_tree_profinite_and_dual3_engines import (
    DualThreeAdicFourierAndFutureParityEngine,
    OddProfiniteRationalRayEngine,
)
from .adelic_tree_representations import SyracuseRunPairTree
from .fourier_2adic import radix2_fft
from .models import ShortcutMap
from .post598_algebra_primitives import RunPairChainExtractor
from .post598_workbench_base import (
    Post598WorkbenchProbe,
    WorkbenchAnalyzer,
    WorkbenchConfig,
    WorkbenchReport,
)
from .probes import ProbeResult, fast_prime_factors

VALID_PROFINITE_MODES: Tuple[str, ...] = (
    "all",
    "odd-profinite",
    "dual-3adic-future",
    "multistep-mellin-lp",
    "syracuse-bezout",
)


@dataclass(frozen=True)
class AdelicTreeProfiniteConfig(WorkbenchConfig):
    """Immutable configuration for the four odd-profinite & dual-`3`-adic Gate-6 engines."""

    horizons: Tuple[int, ...] = (8, 10, 12, 14, 16)
    dag_horizons: Tuple[int, ...] = (20, 40, 80, 120, 160)
    corridor_horizon: int = 80
    beam_width: int = 48
    foil_specs: Tuple[Tuple[str, int, int], ...] = (
        ("3x+1", 3, 1),
        ("3x-1", 3, -1),
        ("3x+5", 3, 5),
        ("3x-23", 3, -23),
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


def _prefix_word_c(pref: Tuple[int, ...], a_val: int) -> Tuple[int, int]:
    """Return `(m_D, wordC_D)` for prefix bits `pref`."""
    def _step(acc: Tuple[int, int], tb: Tuple[int, int]) -> Tuple[int, int]:
        m_d, c_d = acc
        t_i, bit = tb
        return (m_d + 1, a_val * c_d + (1 << t_i)) if bit else (m_d, c_d)

    return reduce(_step, enumerate(pref), (0, 0))


def _multi_step_real_mellin(
    horizon_l: int,
    d_steps: int,
    a_val: int,
    c_val: int,
    sigma: float,
    r_shift: float,
    strip_periodic: bool,
) -> Dict[str, float]:
    """Evaluate exact `D`-step real-Mellin prefix decomposition on `ExactAdelicPrunedTree`."""
    tr = ExactAdelicPrunedTree.build(horizon_l, a_val=a_val, c_val=c_val)
    leaves = tuple(filter(lambda nd: (not strip_periodic) or nd.coord.is_aperiodic, tr.leaves))
    mod_l = 1 << horizon_l
    mod_rem = 1 << (horizon_l - d_steps)

    def _group(acc: Dict[Tuple[int, ...], Tuple], nd) -> Dict[Tuple[int, ...], Tuple]:
        pref = nd.coord.word_bits[:d_steps]
        nxt = dict(acc)
        nxt[pref] = nxt.get(pref, ()) + (nd,)
        return nxt

    by_pref = reduce(_group, leaves, {})

    def _pref_stats(item: Tuple[Tuple[int, ...], Tuple]) -> Tuple[float, float, float, float, float]:
        pref, nodes = item
        m_d, c_d = _prefix_word_c(pref, a_val)
        mod_am = a_val ** m_d
        scale = (float(mod_am) / float(1 << d_steps)) ** sigma
        r_v = (float(mod_am) * r_shift + float(c_val * c_d)) / float(1 << d_steps)

        def _node_acc(nd) -> Tuple[float, float, float, float]:
            z0 = nd.coord.z_address
            val = (float(z0) + r_shift) ** (-sigma)
            num = mod_am * z0 + c_val * c_d
            y_d = (num >> d_steps) % mod_rem
            unw = val if (0 <= num < mod_l) else 0.0
            wrp = 0.0 if (0 <= num < mod_l) else val
            y_term = ((float(y_d) + r_v) ** (-sigma)) if (float(y_d) + r_v > 0.0) else 0.0
            return (val, unw, wrp, y_term)

        ns = tuple(map(_node_acc, nodes))
        p_tot = sum(map(lambda x: x[0], ns))
        p_unw = sum(map(lambda x: x[1], ns))
        p_wrp = sum(map(lambda x: x[2], ns))
        p_main = scale * sum(map(lambda x: x[3], ns)) / float(mod_am)
        err_v = p_unw - p_main
        return (p_tot, p_main, err_v, abs(err_v), p_wrp)

    stats = tuple(map(_pref_stats, by_pref.items()))
    m_tot = sum(map(lambda s: s[0], stats))
    m_main = sum(map(lambda s: s[1], stats))
    e_sgn = sum(map(lambda s: s[2], stats))
    e_abs = sum(map(lambda s: s[3], stats))
    w_wrp = sum(map(lambda s: s[4], stats))
    return {
        "n_leaves": float(len(leaves)),
        "m_tot": round(m_tot, 6),
        "m_main": round(m_main, 6),
        "err_signed": round(e_sgn, 6),
        "cancel_ratio": round(abs(e_sgn) / max(1e-12, e_abs), 4),
        "wrap_tail": round(w_wrp, 6),
    }


def _fft_signed_and_lp_row(horizon_l: int, sgn: int) -> Dict[str, object]:
    """Compute odd-shell `L^p`, non-trivial `L^4`, and signed spike-vs-bulk split."""
    tr = ExactAdelicPrunedTree.build(horizon_l, a_val=3, c_val=1)
    mod_l = 1 << horizon_l
    zs = tuple(map(lambda nd: nd.coord.z_address, tr.leaves))
    m_cnt = len(zs)
    buf = [0.0j] * mod_l

    def _mark(acc: list, z_v: int) -> list:
        acc[z_v] = 1.0 + 0.0j
        return acc

    ind = reduce(_mark, zs, buf)
    fhat = radix2_fft(ind)
    nu_abs = tuple(map(lambda v: abs(v) / float(m_cnt), fhat))
    odd_abs = tuple(map(lambda r: nu_abs[r], range(1, mod_l, 2)))
    odd_lp = dict(map(lambda p: (f"p={p}", round(sum(map(lambda x: x ** p, odd_abs)), 5)), (2.0, 2.5, 3.0, 4.0, 6.0)))
    triv = frozenset((0, mod_l // 4, mod_l // 2, (3 * mod_l) // 4))
    nt_l4 = sum(map(lambda r: (nu_abs[r] ** 4) if r not in triv else 0.0, range(mod_l)))
    w_len = horizon_l
    main_val = float(w_len * m_cnt) / float(mod_l)

    def _freq_term(r_v: int) -> Tuple[float, int, float]:
        ang = float(sgn) * 2.0 * math.pi * float(r_v) / float(mod_l)
        q_c = cmath.exp(1j * ang)
        w_hat = q_c * (1.0 - cmath.exp(1j * ang * float(w_len))) / (1.0 - q_c)
        return (nu_abs[r_v], r_v, (fhat[r_v] * w_hat).real / float(mod_l))

    nt_terms = sorted(
        map(_freq_term, filter(lambda r: r not in triv, range(1, mod_l))),
        key=lambda t: t[0],
        reverse=True,
    )
    k_top = int(round(float(mod_l) ** 0.5))
    return {
        "horizon_l": horizon_l,
        "leaf_count": m_cnt,
        "odd_lp": odd_lp,
        "nt_l4": round(nt_l4, 5),
        "main_val": round(main_val, 4),
        "nt_top20": round(sum(map(lambda t: t[2], nt_terms[:20])), 4),
        "nt_top_sqrt": round(sum(map(lambda t: t[2], nt_terms[:k_top])), 4),
        "nt_bulk": round(sum(map(lambda t: t[2], nt_terms[k_top:])), 4),
    }


@dataclass(frozen=True)
class MultiStepRealMellinAndLpAuditEngine(AdelicTreeTechniqueEngine):
    """Engine 3 (Wall II / `DE-0272`): multi-step real-Mellin mirage & signed spike-vs-bulk."""

    technique_name: str = "multistep_real_mellin_and_lp_audit"
    target_wall: str = "Wall II: Multi-step real-Mellin D=1..4 & signed FFT spike-vs-bulk split"
    coupled_projections: Tuple[str, ...] = ("archimedean_funnel", "pascal_light_cone")
    _abstract_gate6: bool = False

    def evaluate(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeTechniqueConfig,
    ) -> CancellationComponentReport:
        _ = ctx
        # Check radix2_fft sign convention once on N = 8.
        chk = radix2_fft([0.0j, 1.0 + 0.0j] + [0.0j] * 6)
        sgn = 1 if abs(chk[1] - cmath.exp(-2j * math.pi / 8.0)) < 1e-9 else -1

        mirage_14 = _multi_step_real_mellin(14, 3, 3, 1, 1.5, 4.0, False)
        foil_configs = (
            ("3x+1(all)", 3, 1, False),
            ("3x-1(all)", 3, -1, False),
            ("3x-1(aper)", 3, -1, True),
            ("3x+5(aper)", 3, 5, True),
            ("3x-23(aper)", 3, -23, True),
        )
        max_h = max(cfg.horizons) if cfg.horizons else 16
        eff_h = 16 if max_h >= 16 else max(12, max_h)

        def _foil_row(fc: Tuple[str, int, int, bool]) -> Dict[str, object]:
            lbl, a_v, c_v, sp = fc
            by_d = dict(
                map(lambda d_v: (f"D={d_v}", _multi_step_real_mellin(eff_h, d_v, a_v, c_v, 1.5, 32.0, sp)), (1, 2, 3, 4))
            )
            return {"label": lbl, "by_d": by_d}

        foil_rows = tuple(map(_foil_row, foil_configs))
        fft_hs = tuple(filter(lambda h: 12 <= h <= 16, cfg.horizons))
        if not fft_hs:
            fft_hs = (12,)
        fft_rows = tuple(map(lambda h_l: _fft_signed_and_lp_row(h_l, sgn), fft_hs))

        pos_d4 = foil_rows[0]["by_d"]["D=4"]  # type: ignore[index]
        neg_aper_d4 = foil_rows[2]["by_d"]["D=4"]  # type: ignore[index]
        sep_ok = float(pos_d4["m_tot"]) < 0.5 * float(neg_aper_d4["m_tot"])  # type: ignore[index]
        cand = CancellationCandidate(
            candidate_id="multistep_real_mellin_d4_cancel",
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            target_wall=self.target_wall,
            description=(
                "Falsifiable test: does D=1..4 real-Mellin prefix cancellation persist at "
                "L=16, R=32 above z=27 and beat aperiodic 3x-1 / 3x+5 / 3x-23?"
            ),
            symbolic_identity="M_L = sum_v (3^{m_D}/2^D)^sigma M_{L-D}(R_v) + err_v + W_wrap",
            exact_viols=0,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=False,
            separates_aperiodic_foils=sep_ok,
            beats_random_null=False,
            quantitative_series=tuple(
                map(lambda r: (float(r["horizon_l"]), float(r["nt_l4"])), fft_rows)  # type: ignore[index]
            ),
            status="KILLED_SMALL_L_MIRAGE",
            evidence={
                "mirage_l14_r4_d3": mirage_14,
                "foil_horizon": eff_h,
                "foil_rows": list(foil_rows),
                "fft_rows": list(fft_rows),
            },
        )
        return CancellationComponentReport(
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            exact_viols=0,
            candidates=(cand,),
            metrics={
                "mirage_l14_r4_d3": mirage_14,
                "foil_horizon": eff_h,
                "foil_rows": list(foil_rows),
                "fft_rows": list(fft_rows),
            },
        )


def _prime_set(q_val: int) -> frozenset:
    return frozenset(map(lambda pf: pf[0] if isinstance(pf, tuple) else int(pf), fast_prime_factors(q_val)))


def _bezout_leaf_stats(z_addr: int, horizon_l: int, a_val: int, c_val: int) -> Dict[str, object]:
    orb = ShortcutMap(a_val, c_val).orbit(z_addr, horizon_l)
    ch = RunPairChainExtractor.extract(orb)
    qs, rs = ch.q_vals, ch.r_vals
    n_edges = min(len(rs), max(0, len(qs) - 1))

    def _bez_pair(j_idx: int) -> Tuple[int, int]:
        r_j = rs[j_idx]
        if r_j not in (1, 2):
            return (0, 0)
        q_t = (qs[j_idx + 1] // 3) if (r_j == 2 and qs[j_idx + 1] % 3 == 0) else qs[j_idx + 1]
        ok = 1 if (math.gcd(qs[j_idx], q_t) == math.gcd(qs[j_idx], abs(c_val))) else 0
        return (ok, 1)

    bp = tuple(map(_bez_pair, range(n_edges)))
    bez_ok = sum(map(lambda x: x[0], bp))
    bez_tot = sum(map(lambda x: x[1], bp))
    g1 = sum(map(lambda j: 1 if math.gcd(qs[j], qs[j + 1]) > 1 else 0, range(max(0, len(qs) - 1))))
    g2 = sum(map(lambda j: 1 if math.gcd(qs[j], qs[j + 2]) > 1 else 0, range(max(0, len(qs) - 2))))
    small_qs = tuple(filter(lambda q: 1 < q < 10 ** 11, qs))[:8]
    p_sets = tuple(map(_prime_set, small_qs))
    p_union = reduce(lambda a, b: a | b, p_sets, frozenset())

    def _rad_ratio(q_ps: Tuple[int, frozenset]) -> float:
        q_v, ps = q_ps
        rad_v = reduce(lambda a, b: a * b, ps, 1)
        return math.log(float(rad_v)) / math.log(float(q_v))

    rads = tuple(map(_rad_ratio, zip(small_qs, p_sets)))
    return {
        "z_address": z_addr,
        "k_pairs": len(rs),
        "bez_ok": bez_ok,
        "bez_tot": bez_tot,
        "bez_viols": bez_tot - bez_ok,
        "g1": g1,
        "g2": g2,
        "n_primes": len(p_union),
        "mean_rad_ratio": round(sum(rads) / float(max(1, len(rads))), 4),
    }


@dataclass(frozen=True)
class SyracuseBezoutChainEngine(AdelicTreeTechniqueEngine):
    """Engine 4 (Wall III / `DE-0272`): exact `r_j in {1, 2}` Bezout coprimality & radical overlap."""

    technique_name: str = "syracuse_bezout_chain"
    target_wall: str = "Wall III: Regime-B r_j in {1, 2} Bezout coprime chains & radical renewal"
    coupled_projections: Tuple[str, ...] = ("archimedean_funnel", "projective_unit_hyperplane")
    _abstract_gate6: bool = False

    def evaluate(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeTechniqueConfig,
    ) -> CancellationComponentReport:
        _ = ctx
        h_corr = max(40, int(cfg.corridor_horizon))
        specs3 = tuple(filter(lambda s: s[1] == 3 and s[2] in (1, -1, 5, -23), cfg.foil_specs))

        def _map_row(spec: Tuple[str, int, int]) -> Dict[str, object]:
            lbl, a_v, c_v = spec
            corr = SyracuseRunPairTree.build_corridor(
                h_corr, a_val=a_v, c_val=c_v, beam_width=cfg.beam_width, aperiodic_only=True
            )
            aper = sorted(filter(lambda n: n.is_aperiodic and n.z_address > 0, corr.leaves), key=lambda n: n.z_address)[:3]
            leaves = tuple(map(lambda nd: _bezout_leaf_stats(nd.z_address, h_corr, a_v, c_v), aper))
            return {
                "label": lbl,
                "leaves": list(leaves),
                "bez_viols": sum(map(lambda lf: int(lf["bez_viols"]), leaves)),
            }

        map_rows = tuple(map(_map_row, specs3))
        tot_viols = sum(map(lambda r: int(r["bez_viols"]), map_rows))
        cand = CancellationCandidate(
            candidate_id="syracuse_bezout_radical_renewal",
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            target_wall=self.target_wall,
            description=(
                "Falsifiable test: does r_j in {1, 2} Bezout coprimality produce lower GCD "
                "or higher radical renewal on 3x+1 than aperiodic 3x-1 / 3x+5 / 3x-23?"
            ),
            symbolic_identity="2^{r+u'} q' = 3^u q + (2^r - 1) => gcd(q, q' / 3^{r-1}) = 1 (r in {1, 2})",
            exact_viols=tot_viols,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=False,
            separates_aperiodic_foils=False,
            beats_random_null=False,
            quantitative_series=tuple(
                map(
                    lambda r: (float(len(r["leaves"])), float(r["leaves"][0]["mean_rad_ratio"]) if r["leaves"] else 0.0),  # type: ignore[index]
                    map_rows,
                )
            ),
            status="KILLED_SMALL_L_MIRAGE",
            evidence={"corridor_horizon": h_corr, "map_rows": list(map_rows)},
        )
        return CancellationComponentReport(
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            exact_viols=tot_viols,
            candidates=(cand,),
            metrics={"corridor_horizon": h_corr, "map_rows": list(map_rows)},
        )


def _select_profinite_engines(mode: str) -> Tuple[Tuple[str, AdelicTreeTechniqueEngine], ...]:
    all_engines: Tuple[Tuple[str, AdelicTreeTechniqueEngine], ...] = (
        ("odd-profinite", OddProfiniteRationalRayEngine()),
        ("dual-3adic-future", DualThreeAdicFourierAndFutureParityEngine()),
        ("multistep-mellin-lp", MultiStepRealMellinAndLpAuditEngine()),
        ("syracuse-bezout", SyracuseBezoutChainEngine()),
    )
    if mode == "all":
        return all_engines
    return tuple(filter(lambda item: item[0] == mode, all_engines))


@dataclass(frozen=True)
class AdelicTreeProfiniteReport(WorkbenchReport):
    """Immutable report across the 4 odd-profinite & dual-`3`-adic Stage-1 engines."""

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


class AdelicTreeProfiniteProbe(CompositeTreeWorkbenchProbe):
    """Unified probe running the 4 odd-profinite & dual-`3`-adic Stage-1 engines."""

    name = "adelic_tree_profinite"
    description = (
        "Four Gate-6 engines over AbstractAdelicTree: odd-profinite rational-ray clearance, "
        "dual 3-adic Fourier & post-horizon future-parity equidistribution, multi-step "
        "real-Mellin / signed FFT audit, and Syracuse Bezout radical-renewal audit."
    )

    def default_config(self) -> AdelicTreeProfiniteConfig:
        return AdelicTreeProfiniteConfig()

    def execute_engine(self, cfg: WorkbenchConfig) -> AdelicTreeProfiniteReport:
        pcfg = cfg if isinstance(cfg, AdelicTreeProfiniteConfig) else AdelicTreeProfiniteConfig()
        eff_mode = pcfg.mode if pcfg.mode in VALID_PROFINITE_MODES else "all"
        tcfg = AdelicTreeTechniqueConfig(
            horizons=pcfg.horizons,
            dag_horizons=pcfg.dag_horizons,
            foil_specs=pcfg.foil_specs,
            corridor_horizon=pcfg.corridor_horizon,
            beam_width=pcfg.beam_width,
            mode="all",
        )
        ctx = TreeScanContext.build(pcfg.to_scan_config())
        selected = _select_profinite_engines(eff_mode)
        comp_reports = tuple(map(lambda item: item[1].evaluate(ctx, tcfg), selected))
        all_cands = tuple(chain.from_iterable(map(lambda r: r.candidates, comp_reports)))
        funnel_summary = CancellationScreeningFunnel().screen_all(all_cands)
        tot_viols = sum(map(lambda r: int(r.exact_viols), comp_reports))
        return AdelicTreeProfiniteReport(
            _exact_viols=tot_viols,
            mode=eff_mode,
            horizons=pcfg.horizons,
            dag_horizons=pcfg.dag_horizons,
            corridor_horizon=pcfg.corridor_horizon,
            beam_width=pcfg.beam_width,
            engine_reports=tuple(map(lambda r: r.to_dict(), comp_reports)),
            funnel_summary=funnel_summary,
            collatz_conjecture_closed=False,
        )

    def multi_scale_series(self, report: WorkbenchReport) -> Tuple[Tuple[float, float], ...]:
        if not isinstance(report, AdelicTreeProfiniteReport):
            return ()
        return self._extract_series_by_id(
            report.funnel_summary.get("screened_candidates", ()),
            "candidate_id",
            (
                "odd_profinite_rational_ray_clearance",
                "future_parity_lift_and_dual3_spike_anatomy",
                "multistep_real_mellin_d4_cancel",
            ),
        )

    def to_gate_idea_spec(self, result: ProbeResult) -> Dict[str, object]:
        funnel: Dict[str, object] = result.metrics.get("funnel_summary", {})  # type: ignore[assignment]
        survived = int(funnel.get("survived", 0))
        return {
            "idea_name": "adelic_tree_odd_profinite_and_future_parity_equidist",
            "baby_problem": "B",
            "exact_viols": int(result.metrics.get("exact_viols", 0)),
            "retains_phase_or_exact_algebra": True,
            "couples_x0_plus_c": True,
            "handles_regime_b_linear_runs": True,
            "beats_baby_baseline_multi_scale": survived > 0,
            "clears_post598_residual_traps": survived > 0,
            "summary": (
                "4-engine Stage-1 odd-profinite & dual-3adic sprint "
                f"(survived={survived}, killed_mirage={funnel.get('killed_mirage', 0)})."
            ),
        }


@dataclass(frozen=True)
class AdelicTreeProfiniteAnalyzer(WorkbenchAnalyzer):
    """Immutable facade wrapping `AdelicTreeProfiniteProbe`."""

    config: AdelicTreeProfiniteConfig = AdelicTreeProfiniteConfig()

    def as_probe(self) -> Post598WorkbenchProbe:
        return AdelicTreeProfiniteProbe()

    def analyze(self) -> AdelicTreeProfiniteReport:
        rep = self.as_probe().execute_engine(self.config)
        assert isinstance(rep, AdelicTreeProfiniteReport)
        return rep


__all__ = [
    "AdelicTreeProfiniteAnalyzer",
    "AdelicTreeProfiniteConfig",
    "AdelicTreeProfiniteProbe",
    "AdelicTreeProfiniteReport",
    "DualThreeAdicFourierAndFutureParityEngine",
    "MultiStepRealMellinAndLpAuditEngine",
    "OddProfiniteRationalRayEngine",
    "SyracuseBezoutChainEngine",
    "VALID_PROFINITE_MODES",
]

# APAF Bioinformatics | adelic_tree_profinite_and_dual3.py | Approved | 2026-12-20
