"""Three-pillar Wall 1 Round 4 campaign: Schneider 2-adic and Ruban/Browkin 3-adic continued fractions.

Pillar 1 (`PadicCFLeafEngine`):
  Audits `C_L^{aper}` (`L in {8, 10, 12, 14, 16}`, exhaustive up to `max_sample = 2500`) across
  `10` map families (`3x+1`, `3x-1`, `3x+5`, `3x+13`, `3x+17`, `3x-23`, `3x+25`, `3x+73`, `Foil 3`
  `c = 9, 27`) plus `rnd_odd` and `mod4_rnd_odd` (`x == 3 mod 4`) on integer leaves `z_L^{(c)}(w)`,
  exact rational roots `alpha_L^{(c)}(w) = -c C_L(w) / 3^{m_L}`, and `3`-adic output leaves `y_L^{(c)}(w)`.

Pillar 2 (`PadicCFOrbitEngine`):
  Evaluates all `9` `3x+1` champions (`27..deep_B87`, `L in [6B, 21B]`) and `17` foil orbits spanning
  `10` foil families (including `3x+19`, `3x+25`, `3x+73`, `Foil 3` raw and `k_0`-stripped, `5x+1`),
  plus height-and-parity-matched `Null R1` and height-and-`mod 12`-matched `Null R2`.

Pillar 3 (`PadicCFCrossTransferEngine`):
  Solves exact `Fraction`-certified hyperplane-separation LPs (orbit means, deep-orbit hold-out,
  `C_L^{aper}` leaves at `L = 12, 14, 16`) and `k`-step (`k in {1, 4, 8}`) universal descent LPs
  over the `12` core `K1`--`K4`-stripped joint 2-adic/3-adic CF features.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain
import random
from typing import Dict, List, Sequence, Tuple

from .domain_base import word_c_from_bits
from .padic_cf_ops import (
    CORE_PADIC_CF_FEATURES,
    PADIC_CF_STRIPPED_ORBIT_METRICS,
    VALUE_FEATURE_KEYS,
    PadicCFSymbolicEngine,
    analyse_padic_cf_orbit,
    browkin_3adic_cf,
    build_matched_padic_null_states,
    extract_value_padic_cf_features,
    schneider_2adic_cf,
)
from .overnight_common import interval_separated as _oc_interval_separated
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    CANONICAL_CHAMPIONS_9,
    excised_aperiodic_leaves,
    mean_float,
    sample_sequence_seeded,
    trace_aperiodic_prefix_states,
)
from .signed_digit_bt_ops import (
    solve_signed_digit_descent_lp,
    solve_signed_digit_transfer_lp,
)

PADIC_CF_MODE_CHOICES: Tuple[str, ...] = ("symbolic", "leaves", "orbits", "cross", "all")

ROUND4_CHAMPIONS: Tuple[Tuple[int, str], ...] = CANONICAL_CHAMPIONS_9

ROUND4_FOILS: Tuple[Tuple[int, int, int, str, str], ...] = (
    (3, -1, 11025, "3x-1@11025", "3x-1"),
    (3, -1, 13803531288682196077484033, "3x-1@deep_B83", "3x-1"),
    (3, 5, 123, "3x+5@123", "3x+5"),
    (3, 5, 32711, "3x+5@32711", "3x+5"),
    (3, 5, 13869320063917032403372027, "3x+5@deep_B83", "3x+5"),
    (3, 13, 19, "3x+13@19", "3x+13"),
    (3, 13, 2875218417762713403082739, "3x+13@deep_B81", "3x+13"),
    (3, 17, 30795, "3x+17@30795", "3x+17"),
    (3, 19, 24045, "3x+19@24045", "3x+19"),
    (3, -23, 4351, "3x-23@4351", "3x-23"),
    (3, -23, 144387598576586534119319575, "3x-23@deep_B86", "3x-23"),
    (3, 25, 5539, "3x+25@5539", "3x+25"),
    (3, 73, 32695, "3x+73@32695", "3x+73"),
    (3, 9, 9 * 703, "Foil3_9*(3x+1@703)", "foil3"),
    (3, 27, 27 * 703, "Foil3_27*(3x+1@703)", "foil3"),
    (3, 27, 27 * 270271, "Foil3_27*(3x+1@270271)", "foil3"),
    (5, 1, 39381, "5x+1@39381", "5x+1"),
)

_LEAF_MAP_SPECS: Tuple[Tuple[str, int, bool], ...] = (
    ("pos_ap", 1, False),
    ("neg_ap", -1, True),
    ("f5_ap", 5, False),
    ("f13_ap", 13, False),
    ("f17_ap", 17, False),
    ("f23_ap", -23, False),
    ("f25_ap", 25, False),
    ("f73_ap", 73, False),
    ("f9_ap", 9, False),
    ("f27_ap", 27, False),
)

_ROOT_OUT_GROUPS: Tuple[str, ...] = ("pos_ap", "neg_ap", "f5_ap", "f17_ap", "f73_ap", "f9_ap")
_LEAF_REPORT_KEYS: Tuple[str, ...] = (
    "sch2_a_mean_tail2", "sch2_a_entropy", "sch2_pre_norm", "sch2_jump_mean",
    "sch2_jump_max_norm", "sch2_mu_mean", "rub3_e_tail2", "rub3_pre_norm",
    "rub3_jump_mean", "rub3_mu_mean", "br3_e_tail2", "br3_sig_bal",
    "br3_len_norm", "br3_jump_mean", "br3_mu_mean", "raw_sch2_a1",
)

__all__ = (
    "PADIC_CF_MODE_CHOICES",
    "PadicCFAnalyzer",
    "PadicCFConfig",
    "PadicCFCrossTransferEngine",
    "PadicCFLeafEngine",
    "PadicCFOrbitEngine",
    "ROUND4_CHAMPIONS",
    "ROUND4_FOILS",
)


@dataclass(frozen=True)
class PadicCFConfig:
    """Configuration for the 3-pillar Round 4 `p`-adic continued-fraction campaign."""

    mode: str = "all"
    tree_horizons: Tuple[int, ...] = (8, 10, 12, 14, 16)
    max_sample: int = 2500
    max_orbit_steps: int = 650
    max_cf_steps: int = 512
    max_conv: int = 96
    include_deep_foils: bool = True
    seed: int = 42


def _mean_dict(feats: Sequence[Dict[str, object]], keys: Sequence[str]) -> Dict[str, float]:
    if not feats:
        return dict(map(lambda k: (k, 0.0), keys))
    return dict(
        map(lambda k: (k, round(mean_float(tuple(map(lambda f: float(f[k]), feats))), 6)), keys)
    )


def _core_vec(feat: Dict[str, object]) -> Tuple[float, ...]:
    return tuple(map(lambda k: float(feat[k]), CORE_PADIC_CF_FEATURES))


def _mean_core_vec(mat: Sequence[Tuple[float, ...]]) -> Tuple[float, ...]:
    if not mat:
        return (0.0,) * len(CORE_PADIC_CF_FEATURES)
    inv_n = 1.0 / float(len(mat))
    return tuple(map(lambda j: sum(map(lambda row: row[j], mat)) * inv_n, range(len(CORE_PADIC_CF_FEATURES))))


def _eval_root_and_output(
    leaves: Sequence[object],
    c_val: int,
    horizon_l: int,
    max_steps: int,
    max_conv: int,
) -> Dict[str, object]:
    sub = leaves[: min(128, len(leaves))]
    if not sub:
        return {"n": 0, "alpha_viols": 0, "y_viols": 0, "alpha_means": {}, "y_means": {}}

    def _one(nd: object) -> Tuple[Dict[str, object], Dict[str, object], int, int]:
        wb: Tuple[int, ...] = nd.coord.word_bits  # type: ignore[attr-defined]
        zv: int = int(nd.coord.z_address)  # type: ignore[attr-defined]
        mv: int = int(nd.coord.odd_steps_m)  # type: ignore[attr-defined]
        cw = word_c_from_bits(wb, 3)
        alpha = Fraction(-c_val * cw, 3 ** mv)
        num_y = (3 ** mv) * zv + c_val * cw
        yv_int_err = int((num_y & ((1 << horizon_l) - 1)) != 0 or num_y <= 0)
        yv = num_y >> horizon_l if num_y > 0 else 1
        sz = schneider_2adic_cf(Fraction(zv, 1), max_steps)
        sa = schneider_2adic_cf(alpha, max_steps)
        cums = tuple(accumulate(sz.valuations))
        n_pref = len(tuple(filter(lambda s: s < horizon_l, cums)))
        pref_err = int(sz.valuations[:n_pref] != sa.valuations[:n_pref])
        fa = extract_value_padic_cf_features(alpha, max_steps, max_conv)
        fy = extract_value_padic_cf_features(Fraction(yv, 1), max_steps, max_conv)
        return (fa, fy, int(fa["ultrametric_viols"]) + pref_err, int(fy["ultrametric_viols"]) + yv_int_err)

    rows = tuple(map(_one, sub))
    return {
        "n": len(rows),
        "alpha_means": _mean_dict(tuple(map(lambda r: r[0], rows)), _LEAF_REPORT_KEYS),
        "y_means": _mean_dict(tuple(map(lambda r: r[1], rows)), _LEAF_REPORT_KEYS),
        "alpha_viols": sum(map(lambda r: r[2], rows)),
        "y_viols": sum(map(lambda r: r[3], rows)),
    }


def _agg_leaf_group(
    z_vals: Sequence[int],
    max_steps: int,
    max_conv: int,
) -> Dict[str, object]:
    feats = tuple(map(lambda z: extract_value_padic_cf_features(Fraction(z, 1), max_steps, max_conv), z_vals))
    res: Dict[str, object] = dict(_mean_dict(feats, VALUE_FEATURE_KEYS))
    res["raw_sch2_a1"] = round(mean_float(tuple(map(lambda f: float(f["raw_sch2_a1"]), feats))), 6)
    res["raw_rub3_e1"] = round(mean_float(tuple(map(lambda f: float(f["raw_rub3_e1"]), feats))), 6)
    res["raw_br3_e1"] = round(mean_float(tuple(map(lambda f: float(f["raw_br3_e1"]), feats))), 6)
    res["n"] = len(feats)
    res["ultrametric_viols"] = sum(map(lambda f: int(f["ultrametric_viols"]), feats))
    res["period_gt1_count"] = sum(map(lambda f: int(f["period_gt1_count"]), feats))
    return res


def _check_leaf_horizon_sep(h_entry: Dict[str, object], metric: str, eps: float = 0.015) -> Tuple[bool, int, float]:
    groups: Dict[str, Dict[str, object]] = h_entry["groups"]  # type: ignore[assignment]
    pv = float(groups["pos_ap"][metric])
    ctrl_names = tuple(filter(lambda nm: nm not in ("pos_ap", "rnd_odd"), groups.keys()))
    cvals = tuple(map(lambda nm: float(groups[nm][metric]), ctrl_names))
    if not cvals:
        return (False, 0, 0.0)
    if pv > max(cvals) + eps:
        return (True, 1, round(pv - max(cvals), 6))
    if pv < min(cvals) - eps:
        return (True, -1, round(min(cvals) - pv, 6))
    return (False, 0, 0.0)


class PadicCFLeafEngine:
    """Pillar 1: Exhaustive `C_L^{aper}` leaf, rational-root, and `y_L` audit across `L = 8..16`."""

    @staticmethod
    def run(cfg: PadicCFConfig) -> Dict[str, object]:
        rng = random.Random(cfg.seed)

        def _one_h(h_l: int) -> Dict[str, object]:
            mod2 = 1 << h_l

            def _one_map(spec: Tuple[str, int, bool]) -> Tuple[str, Dict[str, object], Sequence[object]]:
                nm, cv, ex_n1 = spec
                leaves = sample_sequence_seeded(
                    excised_aperiodic_leaves(h_l, cv, 3, excise_neg1=ex_n1),
                    cfg.max_sample, rng=rng,
                )
                z_vals = tuple(map(lambda nd: int(nd.coord.z_address), leaves))
                return (nm, _agg_leaf_group(z_vals, cfg.max_cf_steps, cfg.max_conv), leaves)

            map_rows = tuple(map(_one_map, _LEAF_MAP_SPECS))
            groups: Dict[str, Dict[str, object]] = dict(map(lambda r: (r[0], r[1]), map_rows))
            leaves_by_nm = dict(map(lambda r: (r[0], r[2]), map_rows))
            n_ref = max(1, int(groups["pos_ap"]["n"]))
            rnd_odd = tuple(map(lambda _i: 2 * rng.randrange(mod2 // 2) + 1, range(n_ref)))
            mod4_rnd = tuple(map(lambda _i: 4 * rng.randrange(mod2 // 4) + 3, range(n_ref)))
            groups["rnd_odd"] = _agg_leaf_group(rnd_odd, cfg.max_cf_steps, cfg.max_conv)
            groups["mod4_rnd_odd"] = _agg_leaf_group(mod4_rnd, cfg.max_cf_steps, cfg.max_conv)

            spec_c = dict(map(lambda s: (s[0], s[1]), _LEAF_MAP_SPECS))
            root_out = dict(
                map(
                    lambda nm: (nm, _eval_root_and_output(leaves_by_nm[nm], spec_c[nm], h_l, cfg.max_cf_steps, cfg.max_conv)),
                    _ROOT_OUT_GROUPS,
                )
            )
            # Verify K1 Browkin odd symmetry on common alpha_L^{(+1)} vs alpha_L^{(-1)}.
            pos_by_w = dict(map(lambda nd: (nd.coord.word_bits, int(nd.coord.odd_steps_m)), leaves_by_nm["pos_ap"]))
            neg_by_w = dict(map(lambda nd: (nd.coord.word_bits, int(nd.coord.odd_steps_m)), leaves_by_nm["neg_ap"]))
            com_w = tuple(sorted(set(pos_by_w.keys()) & set(neg_by_w.keys())))[:64]

            def _k1_chk(wb: Tuple[int, ...]) -> int:
                cw = word_c_from_bits(wb, 3)
                bp = browkin_3adic_cf(Fraction(-cw, 3 ** pos_by_w[wb]), cfg.max_cf_steps)
                bn = browkin_3adic_cf(Fraction(cw, 3 ** neg_by_w[wb]), cfg.max_cf_steps)
                return int(bn.partial_quotients != tuple(map(lambda q: -q, bp.partial_quotients)))  # type: ignore[operator]

            k1_v = sum(map(_k1_chk, com_w))
            g_viols = sum(map(lambda g: int(g["ultrametric_viols"]), groups.values()))
            ro_viols = sum(map(lambda d: int(d["alpha_viols"]) + int(d["y_viols"]), root_out.values()))
            p_gt1 = sum(map(lambda g: int(g["period_gt1_count"]), groups.values()))
            return {
                "horizon_l": h_l,
                "groups": groups,
                "root_and_output": root_out,
                "k1_common_alpha_viols": k1_v,
                "exact_viols": g_viols + ro_viols + k1_v,
                "period_gt1_count": p_gt1,
            }

        per_h = tuple(map(_one_h, cfg.tree_horizons))
        top_pair = per_h[-2:] if len(per_h) >= 2 else per_h

        def _persists(metric: str) -> bool:
            res = tuple(map(lambda h: _check_leaf_horizon_sep(h, metric, 0.015), top_pair))
            return all(map(lambda r: r[0], res)) and len(set(map(lambda r: r[1], res))) == 1

        sep_metrics = tuple(filter(_persists, VALUE_FEATURE_KEYS))
        return {
            "horizons": list(per_h),
            "tree_separated_metrics": list(sep_metrics),
            "exact_viols": sum(map(lambda h: int(h["exact_viols"]), per_h)),
            "period_gt1_count": sum(map(lambda h: int(h["period_gt1_count"]), per_h)),
        }


class PadicCFOrbitEngine:
    """Pillar 2: 26-orbit `[6B, 21B]` `p`-adic CF audit with `Null R1`/`R2` (`mod 12`) controls."""

    @staticmethod
    def run(cfg: PadicCFConfig) -> Dict[str, object]:
        foils_use = ROUND4_FOILS if cfg.include_deep_foils else tuple(filter(lambda f: "deep_" not in f[3], ROUND4_FOILS))

        def _run_champ(item: Tuple[int, str]) -> Tuple[Dict[str, object], Dict[str, object], Dict[str, object]]:
            x0, lbl = item
            st = trace_aperiodic_prefix_states(3, 1, x0, cfg.max_orbit_steps)
            r1_st, r2_st = build_matched_padic_null_states(st, seed=cfg.seed + x0 % 997)
            rec = analyse_padic_cf_orbit(3, 1, st, False, cfg.max_cf_steps, cfg.max_conv)
            rec_r1 = analyse_padic_cf_orbit(3, 1, r1_st, False, cfg.max_cf_steps, cfg.max_conv)
            rec_r2 = analyse_padic_cf_orbit(3, 1, r2_st, False, cfg.max_cf_steps, cfg.max_conv)
            rec.pop("feature_matrix", None)
            rec_r1.pop("feature_matrix", None)
            rec_r2.pop("feature_matrix", None)
            rec.update({"label": lbl, "family": "3x+1", "x0": x0, "bit_length_x0": x0.bit_length(), "horizon_l": max(0, len(st) - 1)})
            return (rec, rec_r1, rec_r2)

        def _run_foil(item: Tuple[int, int, int, str, str]) -> Tuple[Dict[str, object], Optional[Dict[str, object]]]:
            av, cv, x0, lbl, fam = item
            st = trace_aperiodic_prefix_states(av, cv, x0, cfg.max_orbit_steps)
            rec_raw = analyse_padic_cf_orbit(av, cv, st, False, cfg.max_cf_steps, cfg.max_conv)
            rec_raw.pop("feature_matrix", None)
            rec_raw.update({"label": lbl, "family": fam, "x0": x0, "bit_length_x0": x0.bit_length(), "horizon_l": max(0, len(st) - 1)})
            rec_str: Optional[Dict[str, object]] = None
            if fam == "foil3":
                rec_str = analyse_padic_cf_orbit(av, cv, st, True, cfg.max_cf_steps, cfg.max_conv)
                rec_str.pop("feature_matrix", None)
                rec_str.update({"label": lbl + "_k0strip", "family": "foil3_k0strip", "x0": x0, "horizon_l": max(0, len(st) - 1)})
            return (rec_raw, rec_str)

        ch_rows = tuple(map(_run_champ, ROUND4_CHAMPIONS))
        fl_rows = tuple(map(_run_foil, foils_use))
        champs = tuple(map(lambda r: r[0], ch_rows))
        null_r1 = tuple(map(lambda r: r[1], ch_rows))
        null_r2 = tuple(map(lambda r: r[2], ch_rows))
        foils_raw = tuple(map(lambda r: r[0], fl_rows))
        foils_k0 = tuple(filter(lambda r: r is not None, map(lambda r: r[1], fl_rows)))
        all_foils_eval = tuple(map(lambda r: r[1] if r[1] is not None else r[0], fl_rows))
        prim_foils = tuple(filter(lambda r: r["family"] != "foil3", foils_raw))

        def _sep_check(metric: str) -> Dict[str, object]:
            pv = tuple(map(lambda r: float(r[metric]), champs))
            fv = tuple(map(lambda r: float(r[metric]), all_foils_eval))
            fp = tuple(map(lambda r: float(r[metric]), prim_foils))
            nr2 = tuple(map(lambda r: float(r[metric]), null_r2))
            s_all = _oc_interval_separated(pv, fv, eps=1e-4)
            s_prim = _oc_interval_separated(pv, fp, eps=1e-4)
            s_r2 = _oc_interval_separated(pv, nr2, eps=1e-4)
            return {
                "metric": metric, "sep_all": s_all, "sep_prim": s_prim, "sep_null_r2": s_r2,
                "pos": [round(min(pv), 5), round(max(pv), 5)],
                "foil": [round(min(fv), 5), round(max(fv), 5)],
                "null_r2": [round(min(nr2), 5), round(max(nr2), 5)],
            }

        audit = tuple(map(_sep_check, PADIC_CF_STRIPPED_ORBIT_METRICS))
        sep_all = tuple(map(lambda d: str(d["metric"]), filter(lambda d: bool(d["sep_all"]) and bool(d["sep_null_r2"]), audit)))
        sep_prim = tuple(map(lambda d: str(d["metric"]), filter(lambda d: bool(d["sep_prim"]), audit)))
        viols = sum(map(lambda r: int(r["ultrametric_viols"]), champs + null_r1 + null_r2 + foils_raw + tuple(foils_k0)))  # type: ignore[arg-type]
        p_gt1 = sum(map(lambda r: int(r["period_gt1_count"]), champs + foils_raw + tuple(foils_k0)))  # type: ignore[arg-type]
        return {
            "n_champions": len(champs),
            "n_foils": len(foils_raw),
            "champions": list(champs),
            "foils": list(foils_raw),
            "foils_k0_stripped": list(foils_k0),
            "null_r1_means": _mean_dict(null_r1, VALUE_FEATURE_KEYS),
            "null_r2_means": _mean_dict(null_r2, VALUE_FEATURE_KEYS),
            "orbit_separated_metrics": list(sep_all),
            "orbit_prim_separated_metrics": list(sep_prim),
            "interval_audit": list(audit),
            "exact_viols": viols,
            "period_gt1_count": p_gt1,
        }


class PadicCFCrossTransferEngine:
    """Pillar 3: Exact `Fraction`-certified hyperplane-separation and `k`-step descent LPs."""

    @staticmethod
    def run(cfg: PadicCFConfig) -> Dict[str, object]:
        def _champ_mat(item: Tuple[int, str]) -> Tuple[str, Tuple[Tuple[float, ...], ...], Tuple[Tuple[float, ...], ...]]:
            x0, lbl = item
            st = trace_aperiodic_prefix_states(3, 1, x0, cfg.max_orbit_steps)
            _, r2_st = build_matched_padic_null_states(st, seed=cfg.seed + x0 % 997)
            mp: Tuple[Tuple[float, ...], ...] = analyse_padic_cf_orbit(3, 1, st, False, cfg.max_cf_steps, cfg.max_conv)["feature_matrix"]  # type: ignore[assignment]
            mr2: Tuple[Tuple[float, ...], ...] = analyse_padic_cf_orbit(3, 1, r2_st, False, cfg.max_cf_steps, cfg.max_conv)["feature_matrix"]  # type: ignore[assignment]
            return (lbl, mp, mr2)

        foils_use = ROUND4_FOILS if cfg.include_deep_foils else tuple(filter(lambda f: "deep_" not in f[3], ROUND4_FOILS))

        def _foil_mat(item: Tuple[int, int, int, str, str]) -> Tuple[str, str, Tuple[float, ...]]:
            av, cv, x0, lbl, fam = item
            st = trace_aperiodic_prefix_states(av, cv, x0, cfg.max_orbit_steps)
            mf: Tuple[Tuple[float, ...], ...] = analyse_padic_cf_orbit(av, cv, st, fam == "foil3", cfg.max_cf_steps, cfg.max_conv)["feature_matrix"]  # type: ignore[assignment]
            return (lbl, fam, _mean_core_vec(mf))

        ch_mats = tuple(map(_champ_mat, ROUND4_CHAMPIONS))
        fl_rows = tuple(map(_foil_mat, foils_use))
        pos_means = tuple(map(lambda r: _mean_core_vec(r[1]), ch_mats))
        r2_means = tuple(map(lambda r: _mean_core_vec(r[2]), ch_mats))
        fl_means = tuple(map(lambda r: r[2], fl_rows))
        hard_fams = frozenset(("3x+17", "3x+25", "3x+73", "foil3"))
        hard_means = tuple(map(lambda r: r[2], filter(lambda r: r[1] in hard_fams, fl_rows)))

        lp_all = solve_signed_digit_transfer_lp(pos_means, fl_means)
        lp_hard = solve_signed_digit_transfer_lp(pos_means, hard_means)
        lp_r2 = solve_signed_digit_transfer_lp(pos_means, r2_means)

        tr_pos = tuple(map(lambda z: _mean_core_vec(z[1]), filter(lambda z: "deep_" not in z[0], ch_mats)))
        tr_fl = tuple(map(lambda r: r[2], filter(lambda r: "deep_" not in r[0], fl_rows)))
        te_pos = tuple(map(lambda z: _mean_core_vec(z[1]), filter(lambda z: "deep_" in z[0], ch_mats)))
        te_fl = tuple(map(lambda r: r[2], filter(lambda r: "deep_" in r[0], fl_rows)))
        lp_train = solve_signed_digit_transfer_lp(tr_pos, tr_fl)
        hold_ok = False
        hold_margin = 0.0
        if bool(lp_train.get("separable")) and te_pos and te_fl:
            th: Sequence[float] = lp_train["theta"]  # type: ignore[assignment]
            bi = float(lp_train["bias"])
            ps = tuple(map(lambda v: sum(map(lambda tv: tv[0] * tv[1], zip(th, v))) + bi, te_pos))
            fs = tuple(map(lambda v: sum(map(lambda tv: tv[0] * tv[1], zip(th, v))) + bi, te_fl))
            hold_margin = round(min(ps) - max(fs), 6)
            hold_ok = hold_margin > 0.0

        def _deltas_k(k_step: int) -> Tuple[Tuple[float, ...], ...]:
            def _one_m(mat: Tuple[Tuple[float, ...], ...]) -> Tuple[Tuple[float, ...], ...]:
                if len(mat) <= k_step:
                    return ()
                return tuple(
                    map(
                        lambda i: tuple(map(lambda j: mat[i + k_step][j] - mat[i][j], range(len(CORE_PADIC_CF_FEATURES)))),
                        range(len(mat) - k_step),
                    )
                )

            return tuple(chain.from_iterable(map(lambda r: _one_m(r[1]), ch_mats)))

        desc_res = dict(map(lambda k: (f"k{k}", solve_signed_digit_descent_lp(_deltas_k(k)[:240])), (1, 4, 8)))

        rng = random.Random(cfg.seed + 777)
        tree_ls = tuple(filter(lambda h: h >= 12, cfg.tree_horizons)) or (cfg.tree_horizons[-1],)

        def _tree_lp(h_l: int) -> Tuple[str, Dict[str, object]]:
            cap = min(64, cfg.max_sample)
            p_l = sample_sequence_seeded(excised_aperiodic_leaves(h_l, 1, 3, False), cap, rng=rng)
            p_v = tuple(map(lambda nd: _core_vec(extract_value_padic_cf_features(Fraction(int(nd.coord.z_address), 1), cfg.max_cf_steps, cfg.max_conv)), p_l))
            f_cap = max(6, cap // 5)
            f_v = tuple(
                chain.from_iterable(
                    map(
                        lambda sp: tuple(
                            map(
                                lambda nd: _core_vec(extract_value_padic_cf_features(Fraction(int(nd.coord.z_address), 1), cfg.max_cf_steps, cfg.max_conv)),
                                sample_sequence_seeded(excised_aperiodic_leaves(h_l, sp[1], 3, sp[2]), f_cap, rng=rng),
                            )
                        ),
                        _LEAF_MAP_SPECS[1:],
                    )
                )
            )
            return (f"L{h_l}", solve_signed_digit_transfer_lp(p_v, f_v))

        tree_lps = dict(map(_tree_lp, tree_ls))
        all_lps = (lp_all, lp_hard, lp_r2, lp_train) + tuple(desc_res.values()) + tuple(tree_lps.values())
        v_errs = sum(map(lambda r: int(bool(r.get("verify_error"))), all_lps))
        tree_all_sep = bool(tree_lps) and all(map(lambda r: bool(r.get("separable")), tree_lps.values()))
        any_desc = any(map(lambda r: bool(r.get("strict_descent")), desc_res.values()))
        survived = bool((hold_ok and tree_all_sep) or any_desc)
        return {
            "lp_orbit_all": lp_all,
            "lp_orbit_hard": lp_hard,
            "lp_orbit_vs_null_r2": lp_r2,
            "lp_orbit_train_non_deep": lp_train,
            "deep_holdout_separated": hold_ok,
            "deep_holdout_margin": hold_margin,
            "descent_lps": desc_res,
            "tree_leaf_lps": tree_lps,
            "cross_survived": survived,
            "farkas_verify_errors": v_errs,
        }


class PadicCFAnalyzer(BaseRoundTriageAnalyzer):
    """Domain analyser facade for the 3-pillar Round 4 `p`-adic continued-fraction campaign."""

    def _default_config(self) -> PadicCFConfig:
        return PadicCFConfig()

    def _run_engine(self, config: object) -> object:
        cfg: PadicCFConfig = config  # type: ignore[assignment]
        run_all = cfg.mode == "all"
        sym = PadicCFSymbolicEngine.analyse(8).to_dict() if (run_all or cfg.mode == "symbolic") else None
        p1 = PadicCFLeafEngine.run(cfg) if (run_all or cfg.mode == "leaves") else None
        p2 = PadicCFOrbitEngine.run(cfg) if (run_all or cfg.mode == "orbits") else None
        p3 = PadicCFCrossTransferEngine.run(cfg) if (run_all or cfg.mode == "cross") else None
        viols = (
            (int(sym["exact_viols"]) if isinstance(sym, dict) else 0)
            + (int(p1["exact_viols"]) if isinstance(p1, dict) else 0)
            + (int(p2["exact_viols"]) if isinstance(p2, dict) else 0)
        )
        p_gt1 = (
            (int(p1["period_gt1_count"]) if isinstance(p1, dict) else 0)
            + (int(p2["period_gt1_count"]) if isinstance(p2, dict) else 0)
        )
        fk_errs = int(p3["farkas_verify_errors"]) if isinstance(p3, dict) else 0
        f2_sep = bool(sym["foil2_broken"]) if isinstance(sym, dict) else True
        n_surv = (
            int(isinstance(p1, dict) and bool(p1["tree_separated_metrics"]))
            + int(isinstance(p2, dict) and bool(p2["orbit_separated_metrics"]))
            + int(isinstance(p3, dict) and bool(p3["cross_survived"]))
        )
        return {
            "mode": cfg.mode,
            "symbolic": sym,
            "leaves_pillar": p1,
            "orbits_pillar": p2,
            "cross_transfer_pillar": p3,
            "n_pillars_survived": n_surv,
            "verdict": "SURVIVED_CANDIDATE" if n_surv > 0 else "KILLED_FULL_FOIL_MATRIX",
            "exact_viols": viols,
            "period_gt1_count": p_gt1,
            "farkas_verify_errors": fk_errs,
            "foil2_separated": f2_sep,
            "collatz_conjecture_closed": False,
        }

    @property
    def domain_name(self) -> str:
        return "padic_cf_analysis"

# APAF Bioinformatics | padic_cf_analysis.py | Approved | 2026-12-22