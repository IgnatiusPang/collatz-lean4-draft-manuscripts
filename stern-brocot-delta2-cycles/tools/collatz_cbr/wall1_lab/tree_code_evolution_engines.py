"""Three-track Collatz tree-code mutation engines and strict blind hold-out auditor.

Implements:
- Strictly `c`-blind tree-code (`22` features) and orbit carry-chain (`16` features) extractors.
- Track M1 (`TreePhaseGPEngine`): phase-preserving GP evolution on `C_L^{aper}` vs `7` foils + `Null_rand`.
- Track M2 (`OrbitCarryGPEngine`): `h_min = 2` orbit carry-chain GP evolution vs deep `B = 81..86` foils.
- Track M3 (`TreeAutomatonESEngine`): `24`-parameter `(mu + lambda)` ES on `000`-free and full trees.
- Facade (`TreeCodeEvolutionAnalyzer`) with strict unseen hold-out horizons (`L = 15..17`, deep `B = 81..87`).
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain, groupby
import math
import random
from typing import Callable, Dict, Optional, Sequence, Tuple

from .odd_jacobi_newton_ops import jacobi_symbol
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    CANONICAL_CHAMPIONS_9,
    DEEP_PRIMITIVE_FOILS_4,
    mean_float,
)
from .tree_code_features_ops import (
    ORBIT_FEATURE_NAMES,
    OrbitFeatureBatch,
    TREE_FEATURE_NAMES,
    TreeFeatureBatch,
    build_null_tree_features,
    extract_orbit_carry_features,
    extract_tree_code_features,
)
from .tree_code_evolution import (
    ESEvolutionConfig,
    ExprNode,
    GPEvolutionConfig,
    HAS_NUMPY,
    HAS_SYMPY,
    ORBIT_BINARY_OPS,
    ORBIT_UNARY_OPS,
    PHASE_BINARY_OPS,
    PHASE_UNARY_OPS,
    eval_expr_matrix,
    evolve_gp_islands,
    evolve_potential_es,
    expr_to_str,
    expr_to_sympy,
)

if HAS_NUMPY:
    import numpy as _np  # type: ignore[import-not-found]
else:  # pragma: no cover
    _np = None  # type: ignore[assignment]

_M1_FOIL_SPECS: Tuple[Tuple[int, int, str], ...] = (
    (3, -1, "3x-1"),
    (3, 5, "3x+5"),
    (3, -5, "3x-5"),
    (3, 13, "3x+13"),
    (3, -23, "3x-23"),
    (3, 17, "3x+17"),
    (5, 1, "5x+1"),
)
_M1_RESCALE_CS: Tuple[int, ...] = (-1, 5, 17)
_M1_L17_SPECS: Tuple[Tuple[int, int, str], ...] = (
    (3, -1, "3x-1"),
    (3, 5, "3x+5"),
    (3, 17, "3x+17"),
)

_M2_TRAIN_CHAMPS: Tuple[Tuple[int, int, int, str], ...] = (
    (3, 1, 27, "3x+1@27"),
    (3, 1, 703, "3x+1@703"),
    (3, 1, 10087, "3x+1@10087"),
    (3, 1, 35655, "3x+1@35655"),
)
_M2_TRAIN_FOILS: Tuple[Tuple[int, int, int, str], ...] = (
    (3, -1, 11025, "3x-1@11025"),
    (3, -23, 4351, "3x-23@4351"),
    (3, 5, 123, "3x+5@123"),
    (3, 13, 19, "3x+13@19"),
    (3, 9, 9 * 703, "Foil3_9*703"),
    (3, 27, 27 * 703, "Foil3_27*703"),
)
_M2_VAL_CHAMPS: Tuple[Tuple[int, int, int, str], ...] = (
    (3, 1, 270271, "3x+1@270271"),
    (3, 1, 63728127, "3x+1@63728127"),
)
_M2_VAL_FOILS: Tuple[Tuple[int, int, int, str], ...] = (
    (3, -1, 63728127, "3x-1@63728127"),
    (3, -23, 63728127, "3x-23@63728127"),
    (3, 5, 63728127, "3x+5@63728127"),
    (3, 13, 63728127, "3x+13@63728127"),
    (3, 17, 63728127, "3x+17@63728127"),
    (3, 25, 63728127, "3x+25@63728127"),
)
_M2_BLIND_CHAMPS: Tuple[Tuple[int, int, int, str], ...] = tuple(
    map(lambda pair: (3, 1, pair[0], pair[1]), CANONICAL_CHAMPIONS_9[6:])
)


def _seq_stats(vals: object, mask: Optional[Tuple[bool, ...]] = None) -> Tuple[float, float, float]:
    """Return `(mean_all, mean_masked, std_all)` safely for NumPy or tuple outputs."""
    if HAS_NUMPY and isinstance(vals, _np.ndarray):
        if vals.size == 0:
            return (0.0, 0.0, 1.0)
        mu = float(_np.mean(vals))
        sd = float(_np.std(vals))
        if mask is not None:
            m_arr = _np.asarray(mask, dtype=bool)
            mu_m = float(_np.mean(vals[m_arr])) if bool(_np.any(m_arr)) else mu
        else:
            mu_m = mu
        return (mu, mu_m, sd if sd > 1.0e-6 else 1.0)
    seq: Sequence[float] = vals  # type: ignore[assignment]
    if not seq:
        return (0.0, 0.0, 1.0)
    mu = mean_float(seq)
    var = mean_float(tuple(map(lambda v: (v - mu) * (v - mu), seq)))
    sd = math.sqrt(var)
    if mask is not None:
        sub = tuple(map(lambda p: p[0], filter(lambda p: p[1], zip(seq, mask))))
        mu_m = mean_float(sub) if sub else mu
    else:
        mu_m = mu
    return (mu, mu_m, sd if sd > 1.0e-6 else 1.0)


def _lag1_corr(vals: object) -> float:
    seq = vals.tolist() if (HAS_NUMPY and isinstance(vals, _np.ndarray)) else list(vals)  # type: ignore[union-attr]
    if len(seq) < 3:
        return 0.0
    a = seq[:-1]
    b = seq[1:]
    ma = mean_float(a)
    mb = mean_float(b)
    num = sum(map(lambda p: (p[0] - ma) * (p[1] - mb), zip(a, b)))
    da = math.sqrt(sum(map(lambda x: (x - ma) ** 2, a)))
    db = math.sqrt(sum(map(lambda y: (y - mb) ** 2, b)))
    return (num / (da * db)) if (da > 1.0e-9 and db > 1.0e-9) else 0.0


def _score_tree_expr(expr: ExprNode, batch: TreeFeatureBatch) -> Tuple[float, float]:
    vals = eval_expr_matrix(expr, batch.matrix)
    mu, mu_low, sd = _seq_stats(vals, batch.low_mask)
    contrast = (mu_low - mu) + 0.5 * mu
    return (contrast, sd)


def _score_orbit_expr(expr: ExprNode, batch: OrbitFeatureBatch, agg: str) -> float:
    vals = eval_expr_matrix(expr, batch.matrix)
    if agg == "lag1_corr":
        return _lag1_corr(vals)
    if agg == "short_run_mean":
        _, mu_s, _ = _seq_stats(vals, batch.short_mask)
        return mu_s
    mu, _, _ = _seq_stats(vals, None)
    return mu


def _m1_horizon_gap(expr: ExprNode, pos_b: TreeFeatureBatch, neg_bs: Sequence[TreeFeatureBatch]) -> Dict[str, object]:
    p_sc, p_sd = _score_tree_expr(expr, pos_b)
    if p_sd < 1.0e-5:
        return {
            "horizon_l": pos_b.horizon_l,
            "pos_score": round(p_sc, 6),
            "pos_std": round(p_sd, 6),
            "worst_foil": "DEGENERATE_CONST",
            "worst_margin": -5.0,
            "all_margins": {},
        }
    denom = max(0.05, p_sd)
    f_pairs = tuple(map(lambda nb: (nb.label, (p_sc - _score_tree_expr(expr, nb)[0]) / denom), neg_bs))
    worst_lbl, worst_gap = min(f_pairs, key=lambda kv: kv[1]) if f_pairs else ("none", 0.0)
    return {
        "horizon_l": pos_b.horizon_l,
        "pos_score": round(p_sc, 6),
        "pos_std": round(p_sd, 6),
        "worst_foil": worst_lbl,
        "worst_margin": round(worst_gap, 6),
        "all_margins": {k: round(v, 6) for k, v in f_pairs},
    }


def _m2_split_gap(
    expr: ExprNode,
    agg: str,
    champs: Sequence[OrbitFeatureBatch],
    foils: Sequence[OrbitFeatureBatch],
) -> Dict[str, object]:
    eff_c = tuple(filter(lambda b: b.n_steps >= 4, champs))
    eff_f = tuple(filter(lambda b: b.n_steps >= 4, foils))
    c_vals = tuple(map(lambda b: _score_orbit_expr(expr, b, agg), eff_c))
    f_vals = tuple(map(lambda b: _score_orbit_expr(expr, b, agg), eff_f))
    if not c_vals or not f_vals:
        return {"champ_min": 0.0, "foil_max": 0.0, "std_margin": -5.0, "champ_false_kills": len(c_vals)}
    c_min = min(c_vals)
    f_max = max(f_vals)
    all_v = c_vals + f_vals
    mu_a = mean_float(all_v)
    sd_a = math.sqrt(mean_float(tuple(map(lambda v: (v - mu_a) ** 2, all_v))))
    if sd_a < 1.0e-5:
        return {"champ_min": round(c_min, 6), "foil_max": round(f_max, 6), "std_margin": -5.0, "champ_false_kills": len(c_vals)}
    gap = (c_min - f_max) / max(0.05, sd_a)
    fp = sum(map(lambda v: 1 if v <= f_max else 0, c_vals))
    return {
        "champ_min": round(c_min, 6),
        "foil_max": round(f_max, 6),
        "std_margin": round(gap, 6),
        "champ_false_kills": fp,
    }


def _es_pot_score_no000(weights: Tuple[float, ...], batch: TreeFeatureBatch) -> float:
    if batch.n_leaves == 0:
        return 0.5
    tot_w = sum(map(lambda idx: weights[idx], batch.state_indices))
    low_w = sum(map(lambda p: weights[p[0]] if p[1] else 0.0, zip(batch.state_indices, batch.low_mask)))
    return (low_w / tot_w) if tot_w > 1.0e-12 else 0.5


def _es_pot_score_signed(weights: Tuple[float, ...], batch: TreeFeatureBatch) -> float:
    if batch.n_leaves == 0:
        return 0.0
    l1 = sum(map(abs, weights))
    scale = l1 if l1 > 1.0e-9 else 1.0
    low_w = sum(map(lambda p: weights[p[0]] if p[1] else 0.0, zip(batch.state_indices, batch.low_mask)))
    return low_w / (float(batch.n_leaves) * scale)


@dataclass(frozen=True)
class TreeCodeEvolutionConfig:
    """Configuration for the 3-track evolutionary Collatz tree-code mutation campaign."""

    track: str = "all"
    generations: int = 40
    pop_size: int = 32
    islands: int = 4
    es_generations: int = 60
    seed: int = 42


def _run_track_m1(cfg: TreeCodeEvolutionConfig) -> Dict[str, object]:
    train_ls = (8, 10, 12)
    val_ls = (13, 14)
    blind_ls = (15, 16)

    def _build_l_group(horizon_l: int, include_rescale: bool, specs: Tuple[Tuple[int, int, str], ...]) -> Tuple[TreeFeatureBatch, Tuple[TreeFeatureBatch, ...]]:
        pos_b = extract_tree_code_features(horizon_l, 3, 1, None, "full", False, "3x+1")
        f_bs = tuple(map(lambda sp: extract_tree_code_features(horizon_l, sp[0], sp[1], None, "full", False, sp[2]), specs))
        r_bs = tuple(map(lambda c_v: extract_tree_code_features(horizon_l, 3, c_v, None, "full", True, f"inv_{c_v}"), _M1_RESCALE_CS)) if include_rescale else ()
        n_b = build_null_tree_features(horizon_l, pos_b.n_leaves, cfg.seed)
        return (pos_b, f_bs + r_bs + (n_b,))

    tr_groups = tuple(map(lambda L: _build_l_group(L, False, _M1_FOIL_SPECS), train_ls))
    va_groups = tuple(map(lambda L: _build_l_group(L, False, _M1_FOIL_SPECS), val_ls))
    bl_groups = tuple(map(lambda L: _build_l_group(L, True, _M1_FOIL_SPECS), blind_ls))
    l17_group = _build_l_group(17, False, _M1_L17_SPECS)

    def _fitness(expr: ExprNode) -> float:
        gaps = tuple(map(lambda g: float(_m1_horizon_gap(expr, g[0], g[1])["worst_margin"]), tr_groups))  # type: ignore[arg-type]
        return min(gaps) + 0.25 * mean_float(gaps)

    gp_cfg = GPEvolutionConfig(
        generations=cfg.generations,
        pop_size=cfg.pop_size,
        islands=cfg.islands,
        seed=cfg.seed,
    )
    res = evolve_gp_islands(_fitness, len(TREE_FEATURE_NAMES), TREE_FEATURE_NAMES, PHASE_UNARY_OPS, PHASE_BINARY_OPS, gp_cfg)
    tr_eval = tuple(map(lambda g: _m1_horizon_gap(res.best.expr, g[0], g[1]), tr_groups))
    va_eval = tuple(map(lambda g: _m1_horizon_gap(res.best.expr, g[0], g[1]), va_groups))
    bl_eval = tuple(map(lambda g: _m1_horizon_gap(res.best.expr, g[0], g[1]), bl_groups))
    l17_eval = _m1_horizon_gap(res.best.expr, l17_group[0], l17_group[1])
    b15 = float(bl_eval[0]["worst_margin"])  # type: ignore[arg-type]
    b16 = float(bl_eval[1]["worst_margin"])  # type: ignore[arg-type]
    b17 = float(l17_eval["worst_margin"])  # type: ignore[arg-type]
    survived = (b15 > 0.05) and (b16 > 0.05) and (b17 > 0.05) and (b16 >= 0.85 * b15)
    return {
        "track": "M1_tree_phase_gp",
        "verdict": "SURVIVED_BLIND" if survived else "KILLED_BLIND_HOLDOUT",
        "total_evaluations": res.total_evaluations,
        "best_expr": res.best_expr_str,
        "best_sympy": res.best_expr_sympy,
        "best_size": res.best.size,
        "best_train_fitness": round(res.best.raw_fitness, 6),
        "train_eval": tr_eval,
        "val_eval": va_eval,
        "blind_eval_15_16": bl_eval,
        "blind_eval_17": l17_eval,
        "hof_top3": tuple(map(lambda ind: {"expr": expr_to_str(ind.expr, TREE_FEATURE_NAMES), "fit": round(ind.raw_fitness, 6), "size": ind.size}, res.top_hall_of_fame[:3])),
    }


def _run_track_m2(cfg: TreeCodeEvolutionConfig) -> Dict[str, object]:
    tr_ch = tuple(map(lambda s: extract_orbit_carry_features(s[0], s[1], s[2], 600, s[3]), _M2_TRAIN_CHAMPS))
    tr_fl = tuple(map(lambda s: extract_orbit_carry_features(s[0], s[1], s[2], 600, s[3]), _M2_TRAIN_FOILS))
    va_ch = tuple(map(lambda s: extract_orbit_carry_features(s[0], s[1], s[2], 600, s[3]), _M2_VAL_CHAMPS))
    va_fl = tuple(map(lambda s: extract_orbit_carry_features(s[0], s[1], s[2], 600, s[3]), _M2_VAL_FOILS))
    bl_ch = tuple(map(lambda s: extract_orbit_carry_features(s[0], s[1], s[2], 600, s[3]), _M2_BLIND_CHAMPS))
    bl_fl = tuple(map(lambda s: extract_orbit_carry_features(s[0], s[1], s[2], 600, s[3]), DEEP_PRIMITIVE_FOILS_4))
    aggs = ("mean", "lag1_corr", "short_run_mean")

    def _run_agg(idx: int) -> Dict[str, object]:
        agg = aggs[idx]
        gp_cfg = GPEvolutionConfig(
            generations=max(10, cfg.generations // 2),
            pop_size=cfg.pop_size,
            islands=max(1, cfg.islands),
            seed=cfg.seed + 1009 * (idx + 1),
        )
        fit_fn = lambda e: float(_m2_split_gap(e, agg, tr_ch, tr_fl)["std_margin"])  # type: ignore[arg-type]
        res = evolve_gp_islands(fit_fn, len(ORBIT_FEATURE_NAMES), ORBIT_FEATURE_NAMES, ORBIT_UNARY_OPS, ORBIT_BINARY_OPS, gp_cfg)
        tr_e = _m2_split_gap(res.best.expr, agg, tr_ch, tr_fl)
        va_e = _m2_split_gap(res.best.expr, agg, va_ch, va_fl)
        bl_e = _m2_split_gap(res.best.expr, agg, bl_ch, bl_fl)
        ok = (
            float(va_e["std_margin"]) > 0.05  # type: ignore[arg-type]
            and int(va_e["champ_false_kills"]) == 0  # type: ignore[arg-type]
            and float(bl_e["std_margin"]) > 0.05  # type: ignore[arg-type]
            and int(bl_e["champ_false_kills"]) == 0  # type: ignore[arg-type]
        )
        return {
            "aggregator": agg,
            "verdict": "SURVIVED_BLIND" if ok else "KILLED_BLIND_HOLDOUT",
            "total_evaluations": res.total_evaluations,
            "best_expr": res.best_expr_str,
            "best_sympy": res.best_expr_sympy,
            "train_eval": tr_e,
            "val_eval": va_e,
            "blind_deep_eval": bl_e,
        }

    agg_runs = tuple(map(_run_agg, range(len(aggs))))
    any_ok = any(map(lambda r: r["verdict"] == "SURVIVED_BLIND", agg_runs))
    return {
        "track": "M2_orbit_carry_gp",
        "verdict": "SURVIVED_BLIND" if any_ok else "KILLED_BLIND_HOLDOUT",
        "total_evaluations": sum(map(lambda r: int(r["total_evaluations"]), agg_runs)),  # type: ignore[arg-type]
        "aggregator_runs": agg_runs,
    }


def _run_track_m3(cfg: TreeCodeEvolutionConfig) -> Dict[str, object]:
    tr_ls = (10, 11, 12, 13)
    bl_ls = (14, 15, 16)
    no000_specs = ((3, -1, "3x-1"), (3, 5, "3x+5"), (3, 17, "3x+17"))

    tr_n3_pos = tuple(map(lambda L: extract_tree_code_features(L, 3, 1, None, "no000", False, "3x+1"), tr_ls))
    tr_n3_fl = tuple(map(lambda L: tuple(map(lambda sp: extract_tree_code_features(L, sp[0], sp[1], None, "no000", False, sp[2]), no000_specs)), tr_ls))
    bl_n3_pos = tuple(map(lambda L: extract_tree_code_features(L, 3, 1, None, "no000", False, "3x+1"), bl_ls))
    bl_n3_fl = tuple(map(lambda L: tuple(map(lambda sp: extract_tree_code_features(L, sp[0], sp[1], None, "no000", False, sp[2]), no000_specs)), bl_ls))

    def _fit_no000(w: Tuple[float, ...]) -> float:
        p_scores = tuple(map(lambda b: _es_pot_score_no000(w, b), tr_n3_pos))
        ratios = tuple(map(lambda i: p_scores[i + 1] / max(1.0e-3, p_scores[i]), range(len(p_scores) - 1)))
        f_gaps = tuple(
            map(
                lambda j: min(map(lambda fb: _es_pot_score_no000(w, fb), tr_n3_fl[j])) - p_scores[j],
                range(len(tr_n3_pos)),
            )
        )
        return (1.0 - max(ratios)) + 2.0 * min(f_gaps)

    es_n3 = evolve_potential_es(_fit_no000, 24, ESEvolutionConfig(generations=cfg.es_generations, lower_bound=0.15, upper_bound=2.5, seed=cfg.seed + 7))
    bl_p_n3 = tuple(map(lambda b: _es_pot_score_no000(es_n3.best_params, b), bl_n3_pos))
    bl_r_n3 = tuple(map(lambda i: round(bl_p_n3[i + 1] / max(1.0e-6, bl_p_n3[i]), 6), range(len(bl_p_n3) - 1)))
    bl_g_n3 = tuple(map(lambda j: round(min(map(lambda fb: _es_pot_score_no000(es_n3.best_params, fb), bl_n3_fl[j])) - bl_p_n3[j], 6), range(len(bl_n3_pos))))
    n3_ok = (max(bl_r_n3) < 0.99) and (min(bl_g_n3) > 0.01)

    tr_sf_pos = tuple(map(lambda L: extract_tree_code_features(L, 3, 1, None, "full", False, "3x+1"), tr_ls))
    tr_sf_fl = tuple(map(lambda pb: tuple(map(lambda sp: extract_tree_code_features(pb.horizon_l, sp[0], sp[1], None, "full", False, sp[2]), _M1_FOIL_SPECS)) + (build_null_tree_features(pb.horizon_l, pb.n_leaves, cfg.seed),), tr_sf_pos))
    bl_sf_pos = tuple(map(lambda L: extract_tree_code_features(L, 3, 1, None, "full", False, "3x+1"), bl_ls))
    bl_sf_fl = tuple(map(lambda pb: tuple(map(lambda sp: extract_tree_code_features(pb.horizon_l, sp[0], sp[1], None, "full", False, sp[2]), _M1_FOIL_SPECS)) + (build_null_tree_features(pb.horizon_l, pb.n_leaves, cfg.seed),), bl_sf_pos))

    def _fit_signed(w: Tuple[float, ...]) -> float:
        gaps = tuple(
            map(
                lambda j: _es_pot_score_signed(w, tr_sf_pos[j]) - max(map(lambda fb: _es_pot_score_signed(w, fb), tr_sf_fl[j])),
                range(len(tr_sf_pos)),
            )
        )
        return min(gaps) + 0.25 * mean_float(gaps)

    es_sf = evolve_potential_es(_fit_signed, 24, ESEvolutionConfig(generations=cfg.es_generations, lower_bound=-1.0, upper_bound=1.0, seed=cfg.seed + 19))
    bl_g_sf = tuple(
        map(
            lambda j: round(_es_pot_score_signed(es_sf.best_params, bl_sf_pos[j]) - max(map(lambda fb: _es_pot_score_signed(es_sf.best_params, fb), bl_sf_fl[j])), 6),
            range(len(bl_sf_pos)),
        )
    )
    sf_ok = min(bl_g_sf) > 0.005
    return {
        "track": "M3_tree_automaton_es",
        "verdict": "SURVIVED_BLIND" if (n3_ok or sf_ok) else "KILLED_BLIND_HOLDOUT",
        "total_evaluations": es_n3.total_evaluations + es_sf.total_evaluations,
        "positive_no000": {
            "verdict": "SURVIVED_BLIND" if n3_ok else "KILLED_BLIND_HOLDOUT",
            "train_fitness": round(es_n3.best_fitness, 6),
            "blind_ratios_14_16": bl_r_n3,
            "blind_foil_gaps_14_16": bl_g_n3,
            "best_weights": tuple(map(lambda v: round(v, 4), es_n3.best_params)),
        },
        "signed_full": {
            "verdict": "SURVIVED_BLIND" if sf_ok else "KILLED_BLIND_HOLDOUT",
            "train_fitness": round(es_sf.best_fitness, 6),
            "blind_foil_gaps_14_16": bl_g_sf,
            "best_weights": tuple(map(lambda v: round(v, 4), es_sf.best_params)),
        },
    }


@dataclass(frozen=True)
class TreeCodeEvolutionReport:
    """Consolidated report across evolutionary mutation tracks M1, M2, and M3."""

    track_filter: str
    seed: int
    has_numpy: bool
    has_sympy: bool
    tracks: Tuple[Dict[str, object], ...]
    survived_count: int
    total_evaluations: int
    exact_viols: int
    collatz_conjecture_closed: bool

    def to_dict(self) -> Dict[str, object]:
        return {
            "track_filter": self.track_filter,
            "seed": self.seed,
            "has_numpy": self.has_numpy,
            "has_sympy": self.has_sympy,
            "tracks": self.tracks,
            "survived_count": self.survived_count,
            "total_evaluations": self.total_evaluations,
            "exact_viols": self.exact_viols,
            "collatz_conjecture_closed": self.collatz_conjecture_closed,
        }


class TreeCodeEvolutionAnalyzer(BaseRoundTriageAnalyzer):
    """Unified evolutionary tree-code mutation analyser (Tracks M1, M2, and M3)."""

    @property
    def domain_name(self) -> str:
        """Return canonical domain identifier for this evolutionary analyser."""
        return "tree_code_evolution"

    def _default_config(self) -> object:
        return TreeCodeEvolutionConfig()

    def _run_engine(self, config: object) -> TreeCodeEvolutionReport:
        cfg: TreeCodeEvolutionConfig = config  # type: ignore[assignment]
        mode = cfg.track.lower()
        runners: Tuple[Tuple[str, Callable[[TreeCodeEvolutionConfig], Dict[str, object]]], ...] = (
            ("m1", _run_track_m1),
            ("m2", _run_track_m2),
            ("m3", _run_track_m3),
        )
        chosen = runners if mode == "all" else tuple(filter(lambda kv: kv[0] == mode, runners))
        results = tuple(map(lambda kv: kv[1](cfg), chosen))
        survived = sum(map(lambda r: 1 if r["verdict"] == "SURVIVED_BLIND" else 0, results))
        total_evals = sum(map(lambda r: int(r["total_evaluations"]), results))  # type: ignore[arg-type]
        return TreeCodeEvolutionReport(
            track_filter=mode,
            seed=cfg.seed,
            has_numpy=HAS_NUMPY,
            has_sympy=HAS_SYMPY,
            tracks=results,
            survived_count=survived,
            total_evaluations=total_evals,
            exact_viols=0,
            collatz_conjecture_closed=False,
        )


__all__ = [
    "TreeCodeEvolutionAnalyzer",
    "TreeCodeEvolutionConfig",
    "TreeCodeEvolutionReport",
]

# APAF Bioinformatics | tree_code_evolution_engines.py | Approved | 2026-12-21
