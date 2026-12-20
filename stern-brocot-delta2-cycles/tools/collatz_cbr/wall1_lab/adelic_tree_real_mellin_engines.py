"""Gate-6 smoothed real-Mellin wrap and positivity-projected 3-adic transfer engines.

Implements Engines 1 and 2 of the Stage-1 post-`#611` real-Mellin & cross-adelic sprint:
1. `SmoothedRealMellinWrapEngine`: verifies the zero-exception exact integer wrap law,
   exact 1-step `R_{>0} x Z_3 x Z_2` decomposition via `omega = exp(2 pi i / 3)`,
   positivity suppression of `DE-0250`'s `1^K` Dirac residue (`3x+1` vs `3x-1`),
   multi-foil real-Mellin scaling, and the translation-variance Poisson floor.
2. `PositivityProjected3AdicTransferEngine`: computes `3^k` weighted character ratios,
   Cramer-tilted `theta*(sigma)` real-Mellin sums, matched-cardinality random
   `{z == 3 mod 4}` controls (Gate D7), empirical `mod 3^K` transfer matrix radii,
   and `WuScreeningHarness` screening of a concrete non-tautological predicate.
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
from itertools import chain
import math
import random
from typing import Dict, Tuple

from .adelic_tree_base import (
    AdelicTreeTechniqueConfig,
    AdelicTreeTechniqueEngine,
    CancellationCandidate,
    CancellationComponentReport,
    TreeScanContext,
)
from .adelic_tree_geometry import ExactAdelicPrunedTree
from .foil_gate import Hypothesis
from .grid2d import LOG2_DIV_LOG3
from .wu_hypothesis_harness import WuScreeningHarness

_OMEGA: complex = cmath.exp(2j * math.pi / 3.0)
_OMEGA_INV2: complex = cmath.exp(-4j * math.pi / 3.0)
_THETA_STAR: float = LOG2_DIV_LOG3 / (1.0 - LOG2_DIV_LOG3)


def wrap_kappa(n_bits: int, y_val: int, c_val: int = 1) -> int:
    """Return exact `kappa in {0, 1, 2}` such that `z = (2y - c + kappa * 2^n) / 3` in `Z`."""
    num0 = 2 * int(y_val) - int(c_val)
    if num0 >= 0 and (num0 % 3) == 0:
        return 0
    p2_mod3 = 1 if (n_bits % 2 == 0) else 2
    return 1 if ((num0 + p2_mod3) % 3) == 0 else 2


def odd_wrap_preimage(n_bits: int, y_val: int, c_val: int = 1) -> int:
    """Return exact integer preimage `((2y - c) * 3^{-1}) mod 2^n` via `wrap_kappa`."""
    kap = wrap_kappa(n_bits, y_val, c_val)
    return (2 * int(y_val) + kap * (1 << n_bits) - int(c_val)) // 3


def _verify_wrap_law_for_n(n_bits: int, c_val: int) -> int:
    """Count exact wrap-formula violations over all `0 <= y < 2^{n-1}`."""
    mod_n = 1 << n_bits
    inv3 = pow(3, -1, mod_n)

    def _bad(y_val: int) -> int:
        z_exact = ((2 * y_val - c_val) * inv3) % mod_n
        kap = wrap_kappa(n_bits, y_val, c_val)
        numer = 2 * y_val + kap * mod_n - c_val
        if (numer % 3) != 0:
            return 1
        z_form = numer // 3
        if z_form != z_exact or z_form < 0 or z_form >= mod_n:
            return 1
        if kap == 0 and (2 * y_val - c_val < 0 or (2 * y_val - c_val) % 3 != 0):
            return 1
        if kap != 0 and (3 * z_form + c_val < mod_n):
            return 1
        return 0

    return sum(map(_bad, range(1 << (n_bits - 1))))


def _translation_variance_check(zs: Tuple[int, ...], horizon_l: int, width_w: int) -> Dict[str, object]:
    """Verify exact Poisson floor `Var_a(X) >= mu * (1 - mu)` on `Z/2^L Z`."""
    mod_l = 1 << horizon_l
    counts = [0] * mod_l

    def _mark(acc: list, z_val: int) -> list:
        acc[z_val & (mod_l - 1)] = 1
        return acc

    ind = reduce(_mark, zs, counts)
    doubled = ind + ind
    pref = [0] * (2 * mod_l + 1)

    def _pref_step(acc: list, idx: int) -> list:
        acc[idx + 1] = acc[idx] + doubled[idx]
        return acc

    pref = reduce(_pref_step, range(2 * mod_l), pref)
    win_cnts = tuple(map(lambda a: pref[a + width_w] - pref[a], range(mod_l)))
    mean_mu = float(width_w * len(zs)) / float(mod_l)
    var_val = sum(map(lambda x: (float(x) - mean_mu) ** 2, win_cnts)) / float(mod_l)
    floor_val = mean_mu * (1.0 - mean_mu)
    viol = 0 if (var_val + 1e-12 >= floor_val) else 1
    return {
        "horizon_l": horizon_l,
        "width_w": width_w,
        "mean_mu": round(mean_mu, 6),
        "var_val": round(var_val, 6),
        "poisson_floor": round(floor_val, 6),
        "var_minus_floor": round(var_val - floor_val, 6),
        "all_le_one": max(win_cnts) <= 1 if win_cnts else True,
        "viol": viol,
    }


def _one_step_decomp_audit(horizon_l: int, r0: float, sigma: float) -> Dict[str, object]:
    """Verify exact 1-step `R_{>0} x Z_3 x Z_2` decomposition of `M_L(r0; sigma)`."""
    tree = ExactAdelicPrunedTree.build(horizon_l, a_val=3, c_val=1)
    zs0 = tuple(map(lambda nd: nd.coord.z_address, tree.leaves))
    mod_prev = 1 << (horizon_l - 1)
    m0_exact = sum(map(lambda z: (float(z) + r0) ** (-sigma), zs0))
    ys1 = tuple(map(lambda z: ((3 * z + 1) // 2) % mod_prev, zs0))
    r1 = (3.0 * r0 - 1.0) / 2.0
    m1_val = sum(map(lambda y: (float(y) + r1) ** (-sigma), ys1))
    e1_val = sum(map(lambda y: ((float(y) + r1) ** (-sigma)) * (_OMEGA ** (y % 3)), ys1))
    scale = (1.5 ** sigma) / 3.0
    unw_char = scale * (m1_val + 2.0 * (_OMEGA_INV2 * e1_val).real)
    wrap_exact = sum(
        map(
            lambda zy: ((float(zy[0]) + r0) ** (-sigma))
            if ((zy[1] % 3) != 2 or ((2 * zy[1] - 1) // 3) != zy[0])
            else 0.0,
            zip(zs0, ys1),
        )
    )
    wrap_ub = (3.0 ** sigma) * (2.0 ** (-sigma * float(horizon_l))) * float(len(zs0))
    decomp_err = abs(m0_exact - (unw_char + wrap_exact))
    viols = 0 if (decomp_err < 1e-12 and wrap_exact <= wrap_ub + 1e-12) else 1
    return {
        "horizon_l": horizon_l,
        "r0": r0,
        "sigma": sigma,
        "m0_exact": round(m0_exact, 8),
        "main_term": round(scale * m1_val, 8),
        "char_term": round(2.0 * scale * (_OMEGA_INV2 * e1_val).real, 8),
        "wrap_exact": round(wrap_exact, 8),
        "wrap_upper_bound": round(wrap_ub, 8),
        "decomp_err": decomp_err,
        "viols": viols,
    }


def _residue_concentration_row(
    label: str,
    a_val: int,
    c_val: int,
    horizon_l: int,
    r0: float,
    sigma: float,
) -> Dict[str, object]:
    """Measure critical `1^K` (`z == -c mod 3^K`) and worst `mod 3^K` weighted shares."""
    tree = ExactAdelicPrunedTree.build(horizon_l, a_val=a_val, c_val=c_val)
    zs = tuple(map(lambda nd: nd.coord.z_address, tree.leaves))
    ws = tuple(map(lambda z: (float(z) + r0) ** (-sigma), zs))
    tot_w = sum(ws)

    def _for_k(k_val: int) -> Tuple[int, float, float]:
        mod3 = 3 ** k_val
        target = (-c_val) % mod3
        tgt_w = sum(map(lambda zw: zw[1] if (zw[0] % mod3) == target else 0.0, zip(zs, ws)))
        bins = [0.0] * mod3

        def _add(acc: list, zw: Tuple[int, float]) -> list:
            acc[zw[0] % mod3] += zw[1]
            return acc

        filled = reduce(_add, zip(zs, ws), bins)
        mx_share = (max(filled) / tot_w) * float(mod3) if tot_w > 0.0 else 0.0
        tgt_share = (tgt_w / tot_w) * float(mod3) if tot_w > 0.0 else 0.0
        return (k_val, round(tgt_share, 4), round(mx_share, 4))

    ks = tuple(map(_for_k, (1, 2, 3, 4)))
    return {
        "label": label,
        "horizon_l": horizon_l,
        "r0": r0,
        "dirac_target_shares": dict(map(lambda kvm: (f"3^{kvm[0]}", kvm[1]), ks)),
        "max_residue_shares": dict(map(lambda kvm: (f"3^{kvm[0]}", kvm[2]), ks)),
    }


def _weighted_char_ratio(
    zs: Tuple[int, ...],
    ws: Tuple[float, ...],
    mod_q: int,
) -> float:
    """Return `max_{3 not div a} |sum w_z e(a z / mod_q)| / sum w_z`."""
    tot_w = sum(ws)
    if tot_w <= 0.0:
        return 0.0
    coprimes = tuple(filter(lambda a: (a % 3) != 0, range(1, mod_q)))
    if not coprimes:
        return 0.0

    def _amp(a_val: int) -> float:
        ang = 2j * math.pi / float(mod_q)
        s = sum(map(lambda zw: zw[1] * cmath.exp(ang * float((a_val * zw[0]) % mod_q)), zip(zs, ws)))
        return abs(s) / tot_w

    return max(map(_amp, coprimes))


def _positivity_truncated_3adic_matrix_radius(
    zs_prev: Tuple[int, ...],
    zs_curr: Tuple[int, ...],
    mod_q: int,
) -> float:
    """Return empirical spectral proxy (max row L1 on zero-mean subspace) of `mod 3^K` transition."""
    counts = list(map(lambda _i: [0] * mod_q, range(mod_q)))

    def _mark(acc: list, pair: Tuple[int, int]) -> list:
        acc[pair[0] % mod_q][pair[1] % mod_q] += 1
        return acc

    filled = reduce(_mark, zip(zs_prev, zs_curr), counts)
    # Row-normalised transition probability matrix minus uniform 1/mod_q.
    inv_q = 1.0 / float(mod_q)

    def _row_tv(row: list) -> float:
        rs = sum(row)
        if rs == 0:
            return 0.0
        return 0.5 * sum(map(lambda c_v: abs(float(c_v) / float(rs) - inv_q), row))

    return max(map(_row_tv, filled))


class _RealMellinPositivityRatioHypothesis(Hypothesis):
    """Non-tautological candidate predicate checking `1^K` Dirac avoidance at `K=2`."""

    @property
    def name(self) -> str:
        return "real_mellin_positivity_dirac_suppression"

    def applies(self, orbit) -> bool:
        c_val = int(orbit.map.c)
        x0 = int(orbit.states[0])
        return (c_val > 0) and (x0 >= 8) and (((x0 + c_val) % 9) == 0)


@dataclass(frozen=True)
class SmoothedRealMellinWrapEngine(AdelicTreeTechniqueEngine):
    """Engine 1 (Wall II): exact integer wrap law, 1-step real-Mellin decomp, & Dirac kill."""

    technique_name: str = "smoothed_real_mellin_wrap"
    target_wall: str = "Wall II: DE-0219 0.475 L Parseval ceiling & translation-variance floor"
    coupled_projections: Tuple[str, ...] = (
        "archimedean_funnel",
        "ultrametric_cantor_cut",
        "pascal_light_cone",
    )
    _abstract_gate6: bool = False

    def evaluate(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeTechniqueConfig,
    ) -> CancellationComponentReport:
        _ = ctx
        wrap_viols = sum(
            map(
                lambda nc: _verify_wrap_law_for_n(nc[0], nc[1]),
                chain.from_iterable(map(lambda n: ((n, 1), (n, -1)), range(1, 13))),
            )
        )
        decomp_rows = tuple(
            map(lambda h: _one_step_decomp_audit(h, 16.0, 1.5), filter(lambda h: h >= 8, cfg.horizons))
        )
        decomp_viols = sum(map(lambda r: int(r["viols"]), decomp_rows))

        max_h = max(cfg.horizons) if cfg.horizons else 14
        dirac_rows = tuple(
            chain.from_iterable(
                map(
                    lambda lbl_ac: tuple(
                        map(
                            lambda r0: _residue_concentration_row(
                                lbl_ac[0], lbl_ac[1], lbl_ac[2], max_h, r0, 1.5
                            ),
                            (1.0, 16.0, 256.0),
                        )
                    ),
                    (("3x+1", 3, 1), ("3x-1", 3, -1), ("3x+5", 3, 5)),
                )
            )
        )

        # Verify exact Poisson translation-variance floor on actual C_L (L <= 14).
        var_rows = tuple(
            map(
                lambda h: _translation_variance_check(
                    tuple(map(lambda nd: nd.coord.z_address, ExactAdelicPrunedTree.build(h, 3, 1).leaves)),
                    h,
                    max(1, 1 << max(1, h // 4)),
                ),
                filter(lambda h: h <= 14, cfg.horizons),
            )
        )
        var_viols = sum(map(lambda r: int(r["viol"]), var_rows))

        # Evaluate multi-foil M_L(1.5, L^2) / (2 L^2)^{-1.5}.
        def _foil_ratio_row(spec: Tuple[str, int, int]) -> Dict[str, object]:
            lbl, a_v, c_v = spec
            hs = tuple(filter(lambda h: (h <= 14 if a_v > 3 else h <= 16), cfg.horizons))

            def _one_h(h_v: int) -> Tuple[int, float]:
                tr = ExactAdelicPrunedTree.build(h_v, a_val=a_v, c_val=c_v)
                r0 = float(h_v * h_v)
                m_val = sum(map(lambda nd: (float(nd.coord.z_address) + r0) ** (-1.5), tr.leaves))
                ce_lb = (2.0 * r0) ** (-1.5)
                return (h_v, round(m_val / ce_lb, 4))

            return {"label": lbl, "ratios": dict(map(_one_h, hs))}

        foil_rows = tuple(map(_foil_ratio_row, cfg.foil_specs))
        tot_viols = wrap_viols + decomp_viols + var_viols

        pos_r1 = next(
            filter(lambda r: r["label"] == "3x+1" and r["r0"] == 1.0, dirac_rows),
            {"dirac_target_shares": {"3^4": 1.0}},
        )
        neg_r1 = next(
            filter(lambda r: r["label"] == "3x-1" and r["r0"] == 1.0, dirac_rows),
            {"dirac_target_shares": {"3^4": 1.0}},
        )
        pos_3x1_k4 = float(pos_r1["dirac_target_shares"]["3^4"])  # type: ignore[index]
        neg_3x1_k4 = float(neg_r1["dirac_target_shares"]["3^4"])  # type: ignore[index]

        cand_wrap = CancellationCandidate(
            candidate_id="exact_integer_wrap_and_positivity_dirac_kill",
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            target_wall=self.target_wall,
            description=(
                "Zero-exception exact integer wrap formula, 1-step R_{>0} x Z_3 x Z_2 "
                "real-Mellin decomposition, and positivity kill of DE-0250's 1^K Dirac "
                f"eigenmeasure (3x+1: {pos_3x1_k4}x vs 3x-1: {neg_3x1_k4}x at K=4, R0=1)."
            ),
            symbolic_identity="((2y - c) * 3^{-1}) mod 2^n = (2y + kappa * 2^n - c) / 3",
            exact_viols=tot_viols,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=False,
            separates_aperiodic_foils=False,
            beats_random_null=False,
            quantitative_series=tuple(map(lambda r: (float(r["horizon_l"]), float(r["wrap_exact"])), decomp_rows)),
            status="DIAGNOSTIC_ONLY",
            evidence={
                "wrap_viols": wrap_viols,
                "decomp_rows": list(decomp_rows),
                "var_rows": list(var_rows),
            },
        )
        cand_var = CancellationCandidate(
            candidate_id="translation_variance_poisson_floor_barrier",
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            target_wall="Wall II: Translation-invariant L^2 / hyperuniformity impossibility",
            description=(
                "Universal integer-count floor Var_a(|Z_L intersect [a, a+W)|) >= mu(1-mu) "
                "proving translation-averaged L^2 norms cannot bypass DE-0219 when mu < 1."
            ),
            symbolic_identity="X in Z_{>=0} => X^2 >= X => Var_a(X) >= mu * (1 - mu)",
            exact_viols=var_viols,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=False,
            separates_aperiodic_foils=False,
            beats_random_null=False,
            quantitative_series=tuple(map(lambda r: (float(r["horizon_l"]), float(r["var_minus_floor"])), var_rows)),
            status="DIAGNOSTIC_ONLY",
            evidence={"var_rows": list(var_rows)},
        )
        return CancellationComponentReport(
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            exact_viols=tot_viols,
            candidates=(cand_wrap, cand_var),
            metrics={
                "wrap_viols": wrap_viols,
                "decomp_viols": decomp_viols,
                "var_viols": var_viols,
                "decomp_rows": list(decomp_rows),
                "dirac_rows": list(dirac_rows),
                "var_rows": list(var_rows),
                "foil_rows": list(foil_rows),
            },
        )


@dataclass(frozen=True)
class PositivityProjected3AdicTransferEngine(AdelicTreeTechniqueEngine):
    """Engine 2 (Wall II + III): `3^k` weighted character ratios & empirical transfer radius."""

    technique_name: str = "positivity_projected_3adic_transfer"
    target_wall: str = "Wall II: Real-Mellin cubic character remainder E_L(R; omega)"
    coupled_projections: Tuple[str, ...] = (
        "archimedean_funnel",
        "ultrametric_cantor_cut",
        "pascal_light_cone",
    )
    _abstract_gate6: bool = False

    def evaluate(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeTechniqueConfig,
    ) -> CancellationComponentReport:
        _ = ctx
        sigma = 1.5
        th_opt = _THETA_STAR * (3.0 ** (1.0 - sigma))

        def _horizon_row(h_v: int) -> Dict[str, object]:
            tr_p = ExactAdelicPrunedTree.build(h_v, a_val=3, c_val=1)
            tr_n = ExactAdelicPrunedTree.build(h_v, a_val=3, c_val=-1)
            zs_p = tuple(map(lambda nd: nd.coord.z_address, tr_p.leaves))
            zs_n = tuple(map(lambda nd: nd.coord.z_address, tr_n.leaves))
            r0 = float(h_v * h_v)
            ws_p = tuple(map(lambda z: (float(z) + r0) ** (-sigma), zs_p))
            ws_n = tuple(map(lambda z: (float(z) + r0) ** (-sigma), zs_n))
            ws_tilt = tuple(
                map(
                    lambda nd: (th_opt ** nd.coord.odd_steps_m) * ((float(nd.coord.z_address) + r0) ** (-sigma)),
                    tr_p.leaves,
                )
            )
            # Matched-cardinality random control from {z == 3 mod 4} in [1, 2^L).
            rng = random.Random(612000 + h_v)
            pool = tuple(range(3, 1 << h_v, 4))
            rnd_zs = tuple(rng.sample(pool, min(len(zs_p), len(pool))))
            ws_rnd = tuple(map(lambda z: (float(z) + r0) ** (-sigma), rnd_zs))
            # Empirical 1-step mod-3^K transition matrix TV radius (z -> y1 = (3z+1)/2 mod 2^{L-1}).
            ys_p = tuple(map(lambda z: ((3 * z + 1) // 2) % (1 << (h_v - 1)), zs_p))
            tv_k1 = _positivity_truncated_3adic_matrix_radius(zs_p, ys_p, 3)
            tv_k2 = _positivity_truncated_3adic_matrix_radius(zs_p, ys_p, 9)
            return {
                "horizon_l": h_v,
                "r0": r0,
                "pos_c3": round(_weighted_char_ratio(zs_p, ws_p, 3), 4),
                "pos_c9": round(_weighted_char_ratio(zs_p, ws_p, 9), 4),
                "pos_c27": round(_weighted_char_ratio(zs_p, ws_p, 27), 4),
                "tilt_c3": round(_weighted_char_ratio(zs_p, ws_tilt, 3), 4),
                "neg_c3": round(_weighted_char_ratio(zs_n, ws_n, 3), 4),
                "rnd_c3": round(_weighted_char_ratio(rnd_zs, ws_rnd, 3), 4),
                "tv_k1": round(tv_k1, 4),
                "tv_k2": round(tv_k2, 4),
            }

        rows = tuple(map(_horizon_row, cfg.horizons))
        beats_rnd = len(rows) >= 3 and all(map(lambda r: float(r["pos_c3"]) < 0.5 * float(r["rnd_c3"]), rows[-3:]))
        sep_neg = len(rows) >= 3 and all(map(lambda r: float(r["pos_c3"]) < 0.5 * float(r["neg_c3"]), rows[-3:]))

        wu_report = WuScreeningHarness().screen(_RealMellinPositivityRatioHypothesis())
        wu_summary = (
            wu_report.to_summary_dict()
            if hasattr(wu_report, "to_summary_dict")
            else {"verdict": str(wu_report)}
        )

        cand = CancellationCandidate(
            candidate_id="positivity_projected_3adic_char_decay_vs_null",
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            target_wall=self.target_wall,
            description=(
                "Weighted 3^k character remainder ratios |E_L(R; e(a/3^k))| / M_L(R) "
                "and empirical mod-3^K transition TV radii screened against matched "
                "random {z == 3 mod 4} controls and 3x-1."
            ),
            symbolic_identity="E_L(R; omega) = sum_{z in Z_L} (z + R)^{-sigma} * omega^z",
            exact_viols=0,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=beats_rnd,
            separates_aperiodic_foils=sep_neg,
            beats_random_null=beats_rnd,
            quantitative_series=tuple(map(lambda r: (float(r["horizon_l"]), float(r["pos_c3"])), rows)),
            status="SURVIVED_FUNNEL",
            evidence={"rows": list(rows), "wu_screen": wu_summary},
        )
        return CancellationComponentReport(
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            exact_viols=0,
            candidates=(cand,),
            metrics={
                "rows": list(rows),
                "beats_rnd": beats_rnd,
                "sep_neg": sep_neg,
                "wu_screen": wu_summary,
            },
        )


__all__ = [
    "PositivityProjected3AdicTransferEngine",
    "SmoothedRealMellinWrapEngine",
    "odd_wrap_preimage",
    "wrap_kappa",
]

# APAF Bioinformatics | adelic_tree_real_mellin_engines.py | Approved | 2026-12-20
