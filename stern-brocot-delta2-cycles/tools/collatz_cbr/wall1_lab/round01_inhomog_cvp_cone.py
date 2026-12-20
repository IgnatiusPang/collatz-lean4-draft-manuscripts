"""Round 1 (Sub-wall C): Positive-cone inhomogeneous Babai CVP rapid-triage probe.

Replaces `SW-C1`'s reflection-symmetric `3 x 3` homogeneous LLL norm with:
1. Multi-checkpoint (`d = 3`) `4 x 4` positive-cone Babai nearest-plane CVP with an asymmetric
   `+W/2` cone-centre offset breaking `(C, x_0) -> (-C, -x_0)` reflection symmetry.
2. Tree-wide `1^K`-excised `3x + 1` vs `{1, 5, 17}`-excised `3x - 1` Babai distribution checks.
3. Collective `3 x 3` sibling-prefix inhomogeneous CVP across `t = B` splits (`DE-0198` escape test).
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import chain
import math
import random
from typing import Dict, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .domain_base import babai_nearest_plane_exact, word_c_from_bits
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    CANONICAL_APER_FOILS_3,
    CANONICAL_CHAMPIONS_5,
)
from .models import ShortcutMap
from .probes import lll_reduce
from .rapid_triage import TriageHypothesisSpec, TriageMetric

ROUND01_CHAMPIONS: Tuple[int, ...] = CANONICAL_CHAMPIONS_5
ROUND01_APER_FOILS: Tuple[Tuple[int, int, int, str], ...] = CANONICAL_APER_FOILS_3


def _verify_babai(
    basis_red: Sequence[Sequence[int]],
    target: Tuple[int, ...],
) -> Tuple[int, int]:
    """Run `babai_nearest_plane_exact` and return `(res_norm_sq, exact_viol)`."""
    nearest, residual, res_sq, _coeffs = babai_nearest_plane_exact(basis_red, target)
    rec_ok = all(map(lambda k: nearest[k] + residual[k] == target[k], range(len(target))))
    return (res_sq, 0 if rec_ok else 1)


def eval_checkpoint_cone_cvp(
    bits: Tuple[int, ...],
    a_val: int,
    c_val: int,
    b_box: int,
    seed: int = 42,
) -> Dict[str, object]:
    """Evaluate `4 x 4` multi-checkpoint positive-cone Babai CVP on one parity word."""
    l_val = len(bits)
    t1 = max(2, l_val // 3)
    t2 = max(t1 + 1, (2 * l_val) // 3)
    t3 = l_val
    m1 = sum(bits[:t1])
    m2 = sum(bits[:t2])
    m3 = sum(bits)
    c1 = word_c_from_bits(bits[:t1], a_val=a_val)
    c2 = word_c_from_bits(bits[:t2], a_val=a_val)
    c3 = word_c_from_bits(bits, a_val=a_val)

    s1 = 1 << (t3 - t1)
    s2 = 1 << (t3 - t2)
    sx = 1 << max(0, t3 - max(2, b_box))
    mod_s = 1 << t3
    basis = (
        (mod_s, 0, 0, 0),
        (0, mod_s, 0, 0),
        (0, 0, mod_s, 0),
        (s1 * pow(a_val, m1, 1 << t1), s2 * pow(a_val, m2, 1 << t2), pow(a_val, m3, 1 << t3), sx),
    )
    red = lll_reduce(basis)
    cone_centre = (1 << max(1, max(2, b_box) - 1)) * sx
    t_pos = (
        s1 * ((-c_val * c1) % (1 << t1)),
        s2 * ((-c_val * c2) % (1 << t2)),
        (-c_val * c3) % (1 << t3),
        cone_centre,
    )
    t_neg = (
        s1 * ((c_val * c1) % (1 << t1)),
        s2 * ((c_val * c2) % (1 << t2)),
        (c_val * c3) % (1 << t3),
        cone_centre,
    )
    rng = random.Random(seed + l_val * 97 + m3 * 13 + sum(bits[: min(6, l_val)]))
    t_rnd = (
        s1 * rng.randrange(0, 1 << t1),
        s2 * rng.randrange(0, 1 << t2),
        rng.randrange(0, 1 << t3),
        cone_centre,
    )

    rsq_p, vp = _verify_babai(red, t_pos)
    rsq_n, vn = _verify_babai(red, t_neg)
    rsq_r, vr = _verify_babai(red, t_rnd)
    inv_m = 1.0 / float(mod_s)
    d_pos = math.sqrt(float(rsq_p)) * inv_m
    d_neg = math.sqrt(float(rsq_n)) * inv_m
    d_rnd = math.sqrt(float(rsq_r)) * inv_m
    return {
        "L": l_val,
        "m": m3,
        "d_pos": d_pos,
        "d_neg": d_neg,
        "d_rnd": d_rnd,
        "foil1a_gap": abs(d_pos - d_neg),
        "pos_over_rnd": d_pos / max(1e-15, d_rnd),
        "exact_viols": vp + vn + vr,
    }


def eval_sibling_prefix_cvp(
    n0: PrunedTreeNode,
    n1: PrunedTreeNode,
    a_val: int,
    c_val: int,
    b_box: int,
    seed: int = 42,
) -> Dict[str, object]:
    """Evaluate collective `3 x 3` sibling-prefix inhomogeneous Babai CVP across a `t = B` split."""
    l_val = len(n0.coord.word_bits)
    mod_l = 1 << l_val
    sx = 1 << max(0, l_val - max(2, b_box))
    m0 = n0.coord.odd_steps_m
    m1 = n1.coord.odd_steps_m
    c0 = n0.coord.word_c
    c1 = n1.coord.word_c
    basis = (
        (mod_l, 0, 0),
        (0, mod_l, 0),
        (pow(a_val, m0, mod_l), pow(a_val, m1, mod_l), sx),
    )
    red = lll_reduce(basis)
    cone_centre = (1 << max(1, max(2, b_box) - 1)) * sx
    t_pos = ((-c_val * c0) % mod_l, (-c_val * c1) % mod_l, cone_centre)
    t_neg = ((c_val * c0) % mod_l, (c_val * c1) % mod_l, cone_centre)
    rng = random.Random(seed + l_val * 53 + n0.coord.z_address * 7)
    t_rnd = (rng.randrange(0, mod_l), rng.randrange(0, mod_l), cone_centre)

    rsq_p, vp = _verify_babai(red, t_pos)
    rsq_n, vn = _verify_babai(red, t_neg)
    rsq_r, vr = _verify_babai(red, t_rnd)
    inv_m = 1.0 / float(mod_l)
    d_pos = math.sqrt(float(rsq_p)) * inv_m
    d_neg = math.sqrt(float(rsq_n)) * inv_m
    d_rnd = math.sqrt(float(rsq_r)) * inv_m
    return {
        "d_pos": d_pos,
        "d_neg": d_neg,
        "d_rnd": d_rnd,
        "foil1a_gap": abs(d_pos - d_neg),
        "pos_over_rnd": d_pos / max(1e-15, d_rnd),
        "exact_viols": vp + vn + vr,
    }


def _summarise_cvp_rows(rows: Tuple[Dict[str, object], ...], label: str) -> Dict[str, object]:
    n_r = max(1, len(rows))
    return {
        "label": label,
        "count": len(rows),
        "mean_d_pos": round(sum(map(lambda r: float(r["d_pos"]), rows)) / float(n_r), 6),
        "mean_d_neg": round(sum(map(lambda r: float(r["d_neg"]), rows)) / float(n_r), 6),
        "mean_d_rnd": round(sum(map(lambda r: float(r["d_rnd"]), rows)) / float(n_r), 6),
        "mean_foil1a_gap": round(sum(map(lambda r: float(r["foil1a_gap"]), rows)) / float(n_r), 6),
        "mean_pos_over_rnd": round(sum(map(lambda r: float(r["pos_over_rnd"]), rows)) / float(n_r), 6),
        "exact_viols": sum(map(lambda r: int(r["exact_viols"]), rows)),
    }


@dataclass(frozen=True)
class PositiveConeCVPConfig:
    """Configuration for Round 1 positive-cone inhomogeneous Babai CVP audits."""

    b_horizons: Tuple[int, ...] = (4, 6, 8)
    tree_horizons: Tuple[int, ...] = (8, 10, 12)
    max_prefix_l: int = 72
    max_tree_samples: int = 24
    max_sib_pairs: int = 20
    seed: int = 42


@dataclass(frozen=True)
class PositiveConeCVPReport:
    """Structured report covering Round 1 Audits A, B, and C."""

    audit_a_champions: Tuple[Dict[str, object], ...]
    audit_a_foils: Tuple[Dict[str, object], ...]
    audit_a_survivors: Tuple[Dict[str, object], ...]
    audit_b_tree: Tuple[Dict[str, object], ...]
    audit_c_siblings: Tuple[Dict[str, object], ...]
    reflection_symmetry_broken: bool
    separates_champions_from_foils: bool
    exact_viols: int
    collatz_conjecture_closed: bool

    def to_dict(self) -> Dict[str, object]:
        return {
            "audit_a_champions": list(self.audit_a_champions),
            "audit_a_foils": list(self.audit_a_foils),
            "audit_a_survivors": list(self.audit_a_survivors),
            "audit_b_tree": list(self.audit_b_tree),
            "audit_c_siblings": list(self.audit_c_siblings),
            "reflection_symmetry_broken": self.reflection_symmetry_broken,
            "separates_champions_from_foils": self.separates_champions_from_foils,
            "exact_viols": self.exact_viols,
            "collatz_conjecture_closed": self.collatz_conjecture_closed,
        }


class PositiveConeCVPEngine:
    """Executes Round 1 Audits A (multi-checkpoint), B (tree-wide), and C (sibling-prefix)."""

    @staticmethod
    def _eval_orbit_prefix(
        a_val: int,
        c_val: int,
        x0: int,
        cap_l: int,
        seed: int,
    ) -> Dict[str, object]:
        orb = ShortcutMap(a_val, c_val).orbit(x0, cap_l)
        eff_l = max(6, min(cap_l, orb.ballot_depth))
        bits = tuple(map(orb.word.bit, range(eff_l)))
        b_box = max(4, x0.bit_length())
        rec = eval_checkpoint_cone_cvp(bits, a_val, c_val, b_box, seed=seed + x0)
        rec["map"] = f"{a_val}x{c_val:+d}@{x0}"
        rec["d_pos"] = round(float(rec["d_pos"]), 6)
        rec["d_neg"] = round(float(rec["d_neg"]), 6)
        rec["d_rnd"] = round(float(rec["d_rnd"]), 6)
        rec["foil1a_gap"] = round(float(rec["foil1a_gap"]), 6)
        rec["pos_over_rnd"] = round(float(rec["pos_over_rnd"]), 6)
        return rec

    @classmethod
    def run(cls, config: PositiveConeCVPConfig | None = None) -> PositiveConeCVPReport:
        cfg = config if config is not None else PositiveConeCVPConfig()

        # Audit A1: Champions vs aperiodic foils across strict-ballot prefixes.
        champ_rows = tuple(
            map(lambda x0: cls._eval_orbit_prefix(3, 1, x0, cfg.max_prefix_l, cfg.seed), ROUND01_CHAMPIONS)
        )
        foil_rows = tuple(
            map(
                lambda sp: cls._eval_orbit_prefix(sp[0], sp[1], sp[2], cfg.max_prefix_l, cfg.seed),
                ROUND01_APER_FOILS,
            )
        )

        # Audit A2: Odd survivors across (B, L = 6B).
        map_specs = (
            (3, 1, "3x+1"),
            (3, -1, "3x-1_aper"),
            (3, -23, "3x-23_aper"),
            (3, 5, "3x+5_aper"),
            (5, 1, "5x+1_aper"),
        )

        def _audit_bl_map(bm: Tuple[int, Tuple[int, int, str]]) -> Dict[str, object]:
            b_val, (a_i, c_i, label) = bm
            l_val = 6 * b_val
            sm = ShortcutMap(a_i, c_i)

            def _is_surv(x0: int) -> bool:
                orb = sm.orbit(x0, l_val)
                if orb.ballot_depth < l_val:
                    return False
                if a_i == 3 and c_i == 1:
                    return True
                if len(set(orb.states)) != len(orb.states):
                    return False
                if a_i == 3 and c_i == -1 and any(map(lambda s: s in (1, 5, 17), orb.states)):
                    return False
                return True

            survs = tuple(filter(_is_surv, range(1, 1 << (b_val + 2), 2)))[:12]
            if not survs:
                return {
                    "B": int(b_val),
                    "L": l_val,
                    "label": label,
                    "count": 0,
                    "mean_d_pos": 0.0,
                    "mean_d_neg": 0.0,
                    "mean_d_rnd": 0.0,
                    "mean_foil1a_gap": 0.0,
                    "mean_pos_over_rnd": 0.0,
                    "exact_viols": 0,
                }
            rows = tuple(
                map(
                    lambda x0: eval_checkpoint_cone_cvp(
                        tuple(map(sm.orbit(x0, l_val).word.bit, range(l_val))),
                        a_i,
                        c_i,
                        b_val + 2,
                        seed=cfg.seed + x0,
                    ),
                    survs,
                )
            )
            summ = _summarise_cvp_rows(rows, label)
            summ["B"] = int(b_val)
            summ["L"] = l_val
            return summ

        a2_grid = tuple(
            chain.from_iterable(map(lambda bv: tuple(map(lambda ms: (bv, ms), map_specs)), cfg.b_horizons))
        )
        surv_rows = tuple(map(_audit_bl_map, a2_grid))

        # Audit B: Tree-wide 1^K-excised 3x+1 vs {1,5,17}-excised 3x-1.
        def _audit_tree_l(lv: int) -> Dict[str, object]:
            k_exc = max(2, lv // 2)
            pos_t = ExactAdelicPrunedTree.build(lv, 3, 1)
            neg_t = ExactAdelicPrunedTree.build(lv, 3, -1)
            pos_nodes = tuple(
                filter(
                    lambda n: n.coord.is_aperiodic and not all(map(lambda b: b == 1, n.coord.word_bits[:k_exc])),
                    pos_t.leaves,
                )
            )[: cfg.max_tree_samples]
            neg_nodes = neg_t.aperiodic_leaves[: cfg.max_tree_samples]
            pos_r = tuple(
                map(
                    lambda n: eval_checkpoint_cone_cvp(n.coord.word_bits, 3, 1, k_exc, seed=cfg.seed + n.coord.z_address),
                    pos_nodes,
                )
            )
            neg_r = tuple(
                map(
                    lambda n: eval_checkpoint_cone_cvp(n.coord.word_bits, 3, -1, k_exc, seed=cfg.seed + n.coord.z_address),
                    neg_nodes,
                )
            )
            ps = _summarise_cvp_rows(pos_r, "pos_exc")
            ns = _summarise_cvp_rows(neg_r, "neg_aper")
            return {
                "L": int(lv),
                "pos_count": ps["count"],
                "neg_count": ns["count"],
                "pos_mean_d_pos": ps["mean_d_pos"],
                "pos_mean_d_rnd": ps["mean_d_rnd"],
                "pos_mean_foil1a_gap": ps["mean_foil1a_gap"],
                "neg_mean_d_pos": ns["mean_d_pos"],
                "pos_minus_neg_gap": round(float(ps["mean_d_pos"]) - float(ns["mean_d_pos"]), 6),
                "pos_over_rnd": ps["mean_pos_over_rnd"],
                "exact_viols": int(ps["exact_viols"]) + int(ns["exact_viols"]),
            }

        tree_rows = tuple(map(_audit_tree_l, cfg.tree_horizons))

        # Audit C: Collective sibling-prefix inhomogeneous CVP across t = L // 2 splits.
        def _audit_sib_l(lv: int) -> Dict[str, object]:
            b_cut = max(2, lv // 2)
            pos_t = ExactAdelicPrunedTree.build(lv, 3, 1)
            neg_t = ExactAdelicPrunedTree.build(lv, 3, -1)
            pos_pairs = pos_t.sibling_pairs_at_depth(b_cut, max_pairs=cfg.max_sib_pairs)
            neg_pairs = neg_t.sibling_pairs_at_depth(b_cut, max_pairs=cfg.max_sib_pairs)
            pos_r = tuple(
                map(lambda pair: eval_sibling_prefix_cvp(pair[0], pair[1], 3, 1, b_cut, seed=cfg.seed), pos_pairs)
            )
            neg_r = tuple(
                map(lambda pair: eval_sibling_prefix_cvp(pair[0], pair[1], 3, -1, b_cut, seed=cfg.seed), neg_pairs)
            )
            ps = _summarise_cvp_rows(pos_r, "pos_sib")
            ns = _summarise_cvp_rows(neg_r, "neg_sib")
            return {
                "L": int(lv),
                "cut_B": b_cut,
                "pos_pairs": ps["count"],
                "neg_pairs": ns["count"],
                "pos_mean_d": ps["mean_d_pos"],
                "pos_mean_rnd": ps["mean_d_rnd"],
                "pos_foil1a_gap": ps["mean_foil1a_gap"],
                "neg_mean_d": ns["mean_d_pos"],
                "pos_minus_neg_gap": round(float(ps["mean_d_pos"]) - float(ns["mean_d_pos"]), 6),
                "pos_over_rnd": ps["mean_pos_over_rnd"],
                "exact_viols": int(ps["exact_viols"]) + int(ns["exact_viols"]),
            }

        sib_rows = tuple(map(_audit_sib_l, cfg.tree_horizons))

        all_viols = (
            sum(map(lambda r: int(r["exact_viols"]), champ_rows))
            + sum(map(lambda r: int(r["exact_viols"]), foil_rows))
            + sum(map(lambda r: int(r["exact_viols"]), surv_rows))
            + sum(map(lambda r: int(r["exact_viols"]), tree_rows))
            + sum(map(lambda r: int(r["exact_viols"]), sib_rows))
        )
        max_f1a_gap = max(map(lambda r: float(r["foil1a_gap"]), champ_rows), default=0.0)
        c_ratios = tuple(map(lambda r: float(r["pos_over_rnd"]), champ_rows))
        f_ratios = tuple(map(lambda r: float(r["pos_over_rnd"]), foil_rows))
        sep_cf = (max(c_ratios) < min(f_ratios)) or (min(c_ratios) > max(f_ratios))

        return PositiveConeCVPReport(
            audit_a_champions=champ_rows,
            audit_a_foils=foil_rows,
            audit_a_survivors=surv_rows,
            audit_b_tree=tree_rows,
            audit_c_siblings=sib_rows,
            reflection_symmetry_broken=max_f1a_gap > 1e-9,
            separates_champions_from_foils=sep_cf,
            exact_viols=all_viols,
            collatz_conjecture_closed=False,
        )


def _eval_r01_multi(
    horizon_l: int,
    pos_t: ExactAdelicPrunedTree,
    neg_t: ExactAdelicPrunedTree,
    _null_z: Tuple[int, ...],
) -> TriageMetric:
    k_exc = max(2, horizon_l // 2)
    pos_nodes = tuple(
        filter(
            lambda n: n.coord.is_aperiodic and not all(map(lambda b: b == 1, n.coord.word_bits[:k_exc])),
            pos_t.leaves,
        )
    )[:16]
    neg_nodes = neg_t.aperiodic_leaves[:16]
    pr = tuple(map(lambda n: eval_checkpoint_cone_cvp(n.coord.word_bits, 3, 1, k_exc, seed=42 + n.coord.z_address), pos_nodes))
    nr = tuple(map(lambda n: eval_checkpoint_cone_cvp(n.coord.word_bits, 3, -1, k_exc, seed=42 + n.coord.z_address), neg_nodes))
    p_d = sum(map(lambda r: float(r["d_pos"]), pr)) / float(max(1, len(pr)))
    n_d = sum(map(lambda r: float(r["d_pos"]), nr)) / float(max(1, len(nr)))
    r_d = sum(map(lambda r: float(r["d_rnd"]), pr)) / float(max(1, len(pr)))
    viols = sum(map(lambda r: int(r["exact_viols"]), pr)) + sum(map(lambda r: int(r["exact_viols"]), nr))
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=p_d,
        neg_val=n_d,
        null_val=r_d,
        abs_collapsed_val=p_d,
        detail={"exact_viols": viols, "pos_count": len(pr), "neg_count": len(nr)},
    )


def _eval_r01_sib(
    horizon_l: int,
    pos_t: ExactAdelicPrunedTree,
    neg_t: ExactAdelicPrunedTree,
    _null_z: Tuple[int, ...],
) -> TriageMetric:
    b_cut = max(2, horizon_l // 2)
    pp = pos_t.sibling_pairs_at_depth(b_cut, max_pairs=16)
    np = neg_t.sibling_pairs_at_depth(b_cut, max_pairs=16)
    pr = tuple(map(lambda pair: eval_sibling_prefix_cvp(pair[0], pair[1], 3, 1, b_cut, seed=42), pp))
    nr = tuple(map(lambda pair: eval_sibling_prefix_cvp(pair[0], pair[1], 3, -1, b_cut, seed=42), np))
    p_d = sum(map(lambda r: float(r["d_pos"]), pr)) / float(max(1, len(pr)))
    n_d = sum(map(lambda r: float(r["d_pos"]), nr)) / float(max(1, len(nr)))
    r_d = sum(map(lambda r: float(r["d_rnd"]), pr)) / float(max(1, len(pr)))
    viols = sum(map(lambda r: int(r["exact_viols"]), pr)) + sum(map(lambda r: int(r["exact_viols"]), nr))
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=p_d,
        neg_val=n_d,
        null_val=r_d,
        abs_collapsed_val=p_d,
        detail={"exact_viols": viols, "pos_pairs": len(pr), "neg_pairs": len(nr)},
    )


def round01_triage_specs() -> Tuple[TriageHypothesisSpec, ...]:
    """Return Round 1 declarative rapid-triage specs for `RapidTriageRunner`."""
    return (
        TriageHypothesisSpec(
            hypothesis_id="R01-CONE-MULTI",
            subwall="C",
            description="4x4 multi-checkpoint positive-cone Babai CVP (+W/2 offset breaking SW-C1 reflection)",
            preserves_phase=True,
            target_direction="larger",
            eval_fn=_eval_r01_multi,
        ),
        TriageHypothesisSpec(
            hypothesis_id="R01-CONE-SIB",
            subwall="C",
            description="3x3 collective sibling-prefix inhomogeneous Babai CVP across t=L//2 split",
            preserves_phase=True,
            target_direction="larger",
            eval_fn=_eval_r01_sib,
        ),
    )


class InhomogCvpConeAnalyzer(BaseRoundTriageAnalyzer):
    """Domain analyser facade for Round 1 positive-cone inhomogeneous Babai CVP audits."""

    def _default_config(self) -> PositiveConeCVPConfig:
        return PositiveConeCVPConfig()

    def _run_engine(self, config: object) -> object:
        return PositiveConeCVPEngine.run(config)  # type: ignore[arg-type]

    @property
    def domain_name(self) -> str:
        return "round01_inhomog_cvp_cone"


__all__ = [
    "InhomogCvpConeAnalyzer",
    "PositiveConeCVPConfig",
    "PositiveConeCVPEngine",
    "PositiveConeCVPReport",
    "eval_checkpoint_cone_cvp",
    "eval_sibling_prefix_cvp",
    "round01_triage_specs",
]

# APAF Bioinformatics | round01_inhomog_cvp_cone.py | Approved | 2026-12-21
