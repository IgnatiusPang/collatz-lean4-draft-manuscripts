"""Three-pillar Wall 1 Round 3 campaign: signed-digit NAF_2 and balanced-ternary (BT_3) numeration.

Pillar 1 (`SignedDigitOrbitDriftEngine`):
  Evaluates joint `(NAF_2, BT_3)` excess weight drift, `K1`--`K4`-stripped interior sign-polarity
  balance, carry-wave flux, and zero-gap spectra across all 9 `3x+1` champions (`L in [6B, 21B]`),
  15 foil orbits spanning 8 foil families (`3x-1`, `3x+5`, `3x+13`, `3x+17`, `3x-23`, `3x+25`,
  `Foil 3 c=9,27`, `5x+1`), plus height- and parity-matched `Null R1`/`Null R2`.

Pillar 2 (`SignedDigitTreeSurvivorEngine`):
  Audits `C_L^{aper}` and low-`z_L` tubes across `L = 8..18` for `3x+1` (`1^L`-excised),
  `{1,5,17}`-excised `3x-1`, `3x+5`, `3x+13`, `3x+17`, `3x-23`, `3x+25`, `Foil 3 c=9`, and
  matched `rnd_odd`, enforcing `Pattern #16` persistence and `mod 24` clone checks.

Pillar 3 (`SignedDigitTransferPotentialEngine`):
  Solves exact `Fraction`-certified hyperplane-separation LPs (orbit means, deep-foil hold-out,
  tree leaves), `k`-step (`k in {1, 4, 8}`) universal strict-descent LPs with exact Farkas
  refutation certificates, and 24-state finite signed-digit Karp mean-cycle audits.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import chain
import random
from typing import Dict, List, Sequence, Tuple

from .overnight_common import interval_separated as _oc_interval_separated
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    CANONICAL_CHAMPIONS_9,
    mean_float,
    sample_c_map_word_z_pairs,
    trace_aperiodic_prefix_states,
)
from .signed_digit_bt_ops import (
    CORE_FEATURE_NAMES,
    SIGNED_DIGIT_STRIPPED_ORBIT_METRICS,
    SignedDigitSymbolicEngine,
    analyse_signed_digit_orbit,
    build_matched_null_states,
    extract_state_signed_features,
    orbit_feature_matrix,
    signed_digit_karp_mean_cycle,
    signed_digit_state_id,
    solve_signed_digit_descent_lp,
    solve_signed_digit_transfer_lp,
)

SIGNED_DIGIT_MODE_CHOICES: Tuple[str, ...] = ("symbolic", "orbits", "tree", "potentials", "all")

ROUND3_CHAMPIONS: Tuple[Tuple[int, str], ...] = CANONICAL_CHAMPIONS_9

ROUND3_FOILS: Tuple[Tuple[int, int, int, str, str], ...] = (
    (3, -1, 11025, "3x-1@11025", "3x-1"),
    (3, -1, 13803531288682196077484033, "3x-1@deep_B83", "3x-1"),
    (3, 5, 123, "3x+5@123", "3x+5"),
    (3, 5, 32711, "3x+5@32711", "3x+5"),
    (3, 5, 13869320063917032403372027, "3x+5@deep_B83", "3x+5"),
    (3, 13, 19, "3x+13@19", "3x+13"),
    (3, 13, 2875218417762713403082739, "3x+13@deep_B81", "3x+13"),
    (3, 17, 30795, "3x+17@30795", "3x+17"),
    (3, -23, 4351, "3x-23@4351", "3x-23"),
    (3, -23, 144387598576586534119319575, "3x-23@deep_B86", "3x-23"),
    (3, 25, 5539, "3x+25@5539", "3x+25"),
    (3, 9, 9 * 703, "Foil3_9*(3x+1@703)", "foil3"),
    (3, 27, 27 * 703, "Foil3_27*(3x+1@703)", "foil3"),
    (3, 27, 27 * 270271, "Foil3_27*(3x+1@270271)", "foil3"),
    (5, 1, 39381, "5x+1@39381", "5x+1"),
)

_TREE_TRACK_KEYS: Tuple[str, ...] = (
    "dw_naf_mean",
    "dw_bt_mean",
    "corr_dw_naf_bt",
    "sig_naf_int_mean",
    "sig_bt_int_mean",
    "corr_sig_int_naf_bt",
    "odd_wave_flux_mean",
    "naf_gap_mean",
    "bt_odd_even_gap_diff",
    "bt_ann_frac",
)

_TREE_MAP_SPECS: Tuple[Tuple[str, int, bool], ...] = (
    ("pos_ap", 1, False),
    ("neg_ap", -1, True),
    ("f5_ap", 5, False),
    ("f13_ap", 13, False),
    ("f17_ap", 17, False),
    ("f23_ap", -23, False),
    ("f25_ap", 25, False),
)

__all__ = (
    "ROUND3_CHAMPIONS",
    "ROUND3_FOILS",
    "SIGNED_DIGIT_MODE_CHOICES",
    "SignedDigitBtAnalyzer",
    "SignedDigitBtConfig",
    "SignedDigitOrbitDriftEngine",
    "SignedDigitTransferPotentialEngine",
    "SignedDigitTreeSurvivorEngine",
)


@dataclass(frozen=True)
class SignedDigitBtConfig:
    """Configuration for the 3-pillar Round 3 `NAF_2`/`BT_3` campaign."""

    mode: str = "all"
    tree_horizons: Tuple[int, ...] = (8, 10, 12, 14, 16, 18)
    max_sample: int = 128
    max_orbit_steps: int = 650
    include_deep_foils: bool = True
    seed: int = 42


def _trace_aper_no_ballot(a_val: int, c_val: int, x0: int, max_steps: int) -> Tuple[int, ...]:
    """Trace positive pairwise-distinct shortcut states (used only for `5x+1@7` `a != 3` witness)."""
    def _step(acc: Tuple[int, List[int], set, bool], _t: int) -> Tuple[int, List[int], set, bool]:
        x_cur, out, seen, alive = acc
        if not alive:
            return acc
        xn = ((a_val * x_cur + c_val) >> 1) if (x_cur & 1) else (x_cur >> 1)
        if xn <= 0 or xn in seen:
            return (xn, out, seen, False)
        out.append(xn)
        seen.add(xn)
        return (xn, out, seen, True)

    return tuple(reduce(_step, range(max_steps), (int(x0), [int(x0)], {int(x0)}, True))[1])


def _states_from_word_z(bits: Tuple[int, ...], z_val: int, c_val: int) -> Tuple[int, ...]:
    def _step(acc: Tuple[int, List[int]], b_t: int) -> Tuple[int, List[int]]:
        xn = ((3 * acc[0] + c_val) >> 1) if b_t == 1 else (acc[0] >> 1)
        acc[1].append(xn)
        return (xn, acc[1])

    return tuple(reduce(_step, bits, (int(z_val), [int(z_val)]))[1])


def _mean_feature_vec(states: Sequence[int], k0_v3c: int = 0) -> Tuple[float, ...]:
    mat = orbit_feature_matrix(states, k0_v3c)
    if not mat:
        return (0.0,) * len(CORE_FEATURE_NAMES)
    inv_n = 1.0 / float(len(mat))
    return tuple(map(lambda j: sum(map(lambda row: row[j], mat)) * inv_n, range(len(CORE_FEATURE_NAMES))))


class SignedDigitOrbitDriftEngine:
    """Pillar 1: 24-orbit `[6B, 21B]` joint `(NAF_2, BT_3)` drift, polarity, and gap audit."""

    @staticmethod
    def run(cfg: SignedDigitBtConfig) -> Dict[str, object]:
        def _run_champ(item: Tuple[int, str]) -> Tuple[Dict[str, object], Tuple[int, ...]]:
            x0, lbl = item
            st = trace_aperiodic_prefix_states(3, 1, x0, cfg.max_orbit_steps)
            rec = analyse_signed_digit_orbit(3, 1, x0, st, seed=cfg.seed)
            rec["label"] = lbl
            rec["family"] = "3x+1"
            return (rec, st)

        foils_use = ROUND3_FOILS if cfg.include_deep_foils else tuple(filter(lambda f: "deep_" not in f[3], ROUND3_FOILS))

        def _run_foil(item: Tuple[int, int, int, str, str]) -> Tuple[Dict[str, object], Tuple[int, ...]]:
            av, cv, x0, lbl, fam = item
            st = trace_aperiodic_prefix_states(av, cv, x0, cfg.max_orbit_steps)
            rec = analyse_signed_digit_orbit(av, cv, x0, st, seed=cfg.seed)
            rec["label"] = lbl
            rec["family"] = fam
            return (rec, st)

        ch_pairs = tuple(map(_run_champ, ROUND3_CHAMPIONS))
        fl_pairs = tuple(map(_run_foil, foils_use))
        champs = tuple(map(lambda p: p[0], ch_pairs))
        foils = tuple(map(lambda p: p[0], fl_pairs))
        f2_st = _trace_aper_no_ballot(5, 1, 7, min(120, cfg.max_orbit_steps))
        f2_rec = analyse_signed_digit_orbit(5, 1, 7, f2_st, seed=cfg.seed)
        f2_rec["label"] = "5x+1@7_witness"
        f2_rec["family"] = "5x+1_witness"

        def _sep_check(metric: str) -> Tuple[str, bool, bool, float, float, float, float]:
            cv = tuple(map(lambda r: float(r[metric]), champs))
            fv = tuple(map(lambda r: float(r[metric]), foils))
            sep_all = _oc_interval_separated(cv, fv, eps=1e-4)
            prim_foils = tuple(filter(lambda r: r["family"] != "foil3", foils))
            sep_prim = _oc_interval_separated(cv, tuple(map(lambda r: float(r[metric]), prim_foils)))
            return (metric, sep_all, sep_prim, round(min(cv), 5), round(max(cv), 5), round(min(fv), 5), round(max(fv), 5))

        checks = tuple(map(_sep_check, SIGNED_DIGIT_STRIPPED_ORBIT_METRICS))
        sep_all_names = tuple(map(lambda c: c[0], filter(lambda c: c[1], checks)))
        sep_prim_names = tuple(map(lambda c: c[0], filter(lambda c: c[2], checks)))
        viols = sum(map(lambda r: int(r["exact_viols"]), champs + foils + (f2_rec,)))
        raw_sn_pos = tuple(map(lambda r: float(r["raw_odd_sig_naf"]), champs))
        raw_sn_neg = tuple(map(lambda r: float(r["raw_odd_sig_naf"]), filter(lambda r: r["family"] == "3x-1", foils)))
        return {
            "n_champions": len(champs),
            "n_foils": len(foils),
            "champions": list(champs),
            "foils": list(foils),
            "foil2_witness": f2_rec,
            "foil2_separated": bool(f2_rec["foil2_broken"]),
            "raw_odd_sig_naf_pos_range": [round(min(raw_sn_pos), 4), round(max(raw_sn_pos), 4)],
            "raw_odd_sig_naf_neg_range": [round(min(raw_sn_neg), 4), round(max(raw_sn_neg), 4)] if raw_sn_neg else [],
            "orbit_separated_metrics": list(sep_all_names),
            "orbit_prim_separated_metrics": list(sep_prim_names),
            "interval_audit": list(
                map(
                    lambda c: {"metric": c[0], "sep_all": c[1], "sep_prim": c[2], "pos": [c[3], c[4]], "foil": [c[5], c[6]]},
                    checks,
                )
            ),
            "exact_viols": viols,
        }


def _agg_tree_states(
    pairs: Sequence[Tuple[Tuple[int, ...], int]],
    c_val: int,
    seed: int,
    scale_mult: int = 1,
    check_laws: bool = True,
) -> Dict[str, object]:
    if not pairs:
        out: Dict[str, object] = dict(map(lambda k: (k, 0.0), _TREE_TRACK_KEYS))
        out.update({"n": 0, "exact_viols": 0})
        return out
    eff_c = c_val * scale_mult
    k0 = 2 if scale_mult == 9 else (3 if scale_mult == 27 else 0)

    def _one(ip: Tuple[int, Tuple[Tuple[int, ...], int]]) -> Dict[str, object]:
        st = tuple(map(lambda x: x * scale_mult, _states_from_word_z(ip[1][0], ip[1][1], c_val)))
        return analyse_signed_digit_orbit(3, eff_c, st[0], st, seed=seed + ip[0] * 13, include_nulls=False, check_laws=check_laws)

    recs = tuple(map(_one, enumerate(pairs)))
    res: Dict[str, object] = dict(
        map(lambda k: (k, round(mean_float(tuple(map(lambda r: float(r[k]), recs))), 6)), _TREE_TRACK_KEYS)
    )
    res["n"] = len(recs)
    res["k0_v3c"] = k0
    res["exact_viols"] = sum(map(lambda r: int(r["exact_viols"]), recs))
    return res


class SignedDigitTreeSurvivorEngine:
    """Pillar 2: `C_L^{aper}` and low-`z_L` tube sweep across `L = 8..18` against 8 control groups."""

    @staticmethod
    def run(cfg: SignedDigitBtConfig) -> Dict[str, object]:
        rng = random.Random(cfg.seed)

        def _one_h(h_l: int) -> Dict[str, object]:
            sampled = dict(
                map(
                    lambda sp: (sp[0], sample_c_map_word_z_pairs(sp[1], h_l, cfg.max_sample, rng, sp[2])),
                    _TREE_MAP_SPECS,
                )
            )
            pos = sampled["pos_ap"]
            neg = sampled["neg_ap"]
            rnd = tuple(map(lambda p: (p[0], (rng.randrange(1 << (h_l - 1)) << 1) | 1), pos))
            cut = 1 << (h_l // 2)
            base_s = cfg.seed + h_l * 100
            row: Dict[str, object] = {"L": h_l}
            _ = tuple(
                map(
                    lambda sp_i: row.__setitem__(sp_i[1][0], _agg_tree_states(sampled[sp_i[1][0]], sp_i[1][1], base_s + sp_i[0], 1)),
                    enumerate(_TREE_MAP_SPECS),
                )
            )
            row["f9_ap"] = _agg_tree_states(pos, 1, base_s + 19, scale_mult=9)
            row["rnd_odd"] = _agg_tree_states(rnd, 1, base_s + 23, scale_mult=1, check_laws=False)
            row["pos_lowz"] = _agg_tree_states(tuple(filter(lambda p: p[1] < cut, pos)), 1, base_s + 29, 1)
            row["neg_lowz"] = _agg_tree_states(tuple(filter(lambda p: p[1] < cut, neg)), -1, base_s + 31, 1)
            return row

        rows = tuple(map(_one_h, cfg.tree_horizons))
        ctrl_keys = ("neg_ap", "f5_ap", "f13_ap", "f17_ap", "f23_ap", "f25_ap", "f9_ap", "rnd_odd")
        last_rows = rows[-2:] if len(rows) >= 2 else rows

        def _check_metric(metric: str) -> Dict[str, object]:
            def _dir_at(r: Dict[str, object]) -> int:
                pv = float(r["pos_ap"][metric])  # type: ignore[index]
                cvs = tuple(map(lambda ck: float(r[ck][metric]), ctrl_keys))  # type: ignore[index]
                if pv > max(cvs) + 0.02:
                    return 1
                if pv + 0.02 < min(cvs):
                    return -1
                return 0

            dirs = tuple(map(_dir_at, last_rows))
            survived = bool(dirs) and dirs[0] != 0 and all(map(lambda d: d == dirs[0], dirs))
            lr = rows[-1]
            p_last = float(lr["pos_ap"][metric])  # type: ignore[index]
            n_last = float(lr["neg_ap"][metric])  # type: ignore[index]
            f25_last = float(lr["f25_ap"][metric])  # type: ignore[index]
            return {
                "metric": metric,
                "survived_persistent": survived,
                "pos_minus_neg_last": round(p_last - n_last, 6),
                "foil1a_margin_last": round(abs(p_last - n_last), 6),
                "mod24_margin_last": round(p_last - f25_last, 6),
            }

        checks = tuple(map(_check_metric, _TREE_TRACK_KEYS))
        sep_names = tuple(map(lambda c: str(c["metric"]), filter(lambda c: bool(c["survived_persistent"]), checks)))
        all_groups = tuple(map(lambda sp: sp[0], _TREE_MAP_SPECS)) + ("f9_ap", "rnd_odd", "pos_lowz", "neg_lowz")
        viols = sum(
            map(
                lambda r: sum(map(lambda gk: int(r[gk]["exact_viols"]), all_groups)),  # type: ignore[index]
                rows,
            )
        )
        return {
            "horizons": list(cfg.tree_horizons),
            "rows": list(rows),
            "tree_separated_metrics": list(sep_names),
            "persistence_checks": list(checks),
            "exact_viols": viols,
        }


def _collect_kstep_deltas(
    st_list: Sequence[Tuple[int, ...]],
    step_k: int,
    max_deltas: int,
    seed: int,
) -> Tuple[Tuple[float, ...], ...]:
    def _one_orbit(states: Tuple[int, ...]) -> Tuple[Tuple[float, ...], ...]:
        if len(states) <= step_k:
            return ()
        mat = orbit_feature_matrix(states, 0)
        dim = len(CORE_FEATURE_NAMES)
        return tuple(
            map(
                lambda t: tuple(map(lambda j: mat[t + step_k][j] - mat[t][j], range(dim))),
                range(len(mat) - step_k),
            )
        )

    all_d = tuple(chain.from_iterable(map(_one_orbit, st_list)))
    if len(all_d) <= max_deltas:
        return all_d
    return tuple(random.Random(seed + step_k * 97).sample(list(all_d), max_deltas))


def _karp_summary(st_list: Sequence[Tuple[int, ...]], k0_v3c: int = 0) -> Dict[str, float]:
    def _edges_for(states: Tuple[int, ...]) -> Tuple[Tuple[int, int, float, float], ...]:
        if len(states) < 2:
            return ()
        ids = tuple(map(lambda x: signed_digit_state_id(x, k0_v3c), states))
        feats = tuple(map(lambda x: extract_state_signed_features(x, k0_v3c), states))
        return tuple(
            map(
                lambda t: (ids[t], ids[t + 1], feats[t + 1]["dw_bt"] - feats[t]["dw_bt"], feats[t + 1]["dw_naf"] - feats[t]["dw_naf"]),
                range(len(states) - 1),
            )
        )

    raw_e = tuple(chain.from_iterable(map(_edges_for, st_list)))
    edges_bt = tuple(map(lambda e: (e[0], e[1], e[2]), raw_e))
    edges_naf = tuple(map(lambda e: (e[0], e[1], e[3]), raw_e))
    edges_neg_bt = tuple(map(lambda e: (e[0], e[1], -e[2]), raw_e))
    return {
        "n_edges": float(len(raw_e)),
        "max_mean_dw_bt": round(signed_digit_karp_mean_cycle(edges_bt, 24), 5),
        "min_mean_dw_bt": round(-signed_digit_karp_mean_cycle(edges_neg_bt, 24), 5),
        "max_mean_dw_naf": round(signed_digit_karp_mean_cycle(edges_naf, 24), 5),
    }


class SignedDigitTransferPotentialEngine:
    """Pillar 3: Exact `Fraction`-certified separation/descent LPs and 24-state Karp cycles."""

    @staticmethod
    def run(cfg: SignedDigitBtConfig) -> Dict[str, object]:
        foils_use = ROUND3_FOILS if cfg.include_deep_foils else tuple(filter(lambda f: "deep_" not in f[3], ROUND3_FOILS))
        ch_states = tuple(map(lambda it: (it[1], trace_aperiodic_prefix_states(3, 1, it[0], cfg.max_orbit_steps)), ROUND3_CHAMPIONS))
        fl_states = tuple(map(lambda f: (f[3], f[4], 2 if f[1] == 9 else (3 if f[1] == 27 else 0), trace_aperiodic_prefix_states(f[0], f[1], f[2], cfg.max_orbit_steps)), foils_use))

        pos_vecs = tuple(map(lambda cs: _mean_feature_vec(cs[1], 0), ch_states))
        foil_vecs = tuple(map(lambda fs: _mean_feature_vec(fs[3], fs[2]), fl_states))
        hard_vecs = tuple(
            map(lambda fs: _mean_feature_vec(fs[3], fs[2]), filter(lambda fs: fs[1] in ("3x+25", "3x+17", "foil3"), fl_states))
        )
        null_vecs = tuple(
            chain.from_iterable(
                map(
                    lambda cs: tuple(map(lambda ns: _mean_feature_vec(ns, 0), build_matched_null_states(cs[1], 1, cfg.seed))),
                    ch_states,
                )
            )
        )

        lp_all = solve_signed_digit_transfer_lp(pos_vecs, foil_vecs)
        lp_hard = solve_signed_digit_transfer_lp(pos_vecs, hard_vecs)
        lp_null = solve_signed_digit_transfer_lp(pos_vecs, null_vecs)

        # Hold-out validation: train on non-deep orbits, evaluate margin on deep orbits.
        tr_pos = tuple(map(lambda p: p[1], filter(lambda p: "deep_" not in p[0][0], zip(ch_states, pos_vecs))))
        tr_foil = tuple(map(lambda p: p[1], filter(lambda p: "deep_" not in p[0][0], zip(fl_states, foil_vecs))))
        te_pos = tuple(map(lambda p: p[1], filter(lambda p: "deep_" in p[0][0], zip(ch_states, pos_vecs))))
        te_foil = tuple(map(lambda p: p[1], filter(lambda p: "deep_" in p[0][0], zip(fl_states, foil_vecs))))
        lp_train = solve_signed_digit_transfer_lp(tr_pos, tr_foil)
        holdout_ok = False
        holdout_margin = 0.0
        if lp_train.get("separable") and te_pos and te_foil and "theta" in lp_train:
            th = tuple(map(float, lp_train["theta"]))  # type: ignore[arg-type]
            bs = float(lp_train["bias"])  # type: ignore[arg-type]
            p_sc = tuple(map(lambda u: sum(map(lambda tv: tv[0] * tv[1], zip(th, u))) + bs, te_pos))
            f_sc = tuple(map(lambda v: sum(map(lambda tv: tv[0] * tv[1], zip(th, v))) + bs, te_foil))
            holdout_margin = round(min(p_sc) - max(f_sc), 6)
            holdout_ok = holdout_margin > 0.0

        # Universal k-step strict-descent LP on 3x+1 champions.
        pos_st_only = tuple(map(lambda cs: cs[1], ch_states))
        desc_res = dict(
            map(
                lambda k: (f"k{k}", solve_signed_digit_descent_lp(_collect_kstep_deltas(pos_st_only, k, 400, cfg.seed))),
                (1, 4, 8),
            )
        )

        # Tree-leaf separation LP across L = 14, 16, 18 (within cfg.tree_horizons).
        rng = random.Random(cfg.seed + 777)
        tree_l_targets = tuple(filter(lambda h: h >= 14, cfg.tree_horizons)) or (cfg.tree_horizons[-1],)

        def _tree_lp(h_l: int) -> Tuple[str, Dict[str, object]]:
            cap = min(64, cfg.max_sample)
            p_pairs = sample_c_map_word_z_pairs(1, h_l, cap, rng, False)
            p_vecs = tuple(map(lambda pw: _mean_feature_vec(_states_from_word_z(pw[0], pw[1], 1), 0), p_pairs))
            f_cap = max(8, cap // 3)
            f_list = tuple(
                chain.from_iterable(
                    map(
                        lambda spec: tuple(
                            map(
                                lambda pw: _mean_feature_vec(_states_from_word_z(pw[0], pw[1], spec[1]), 0),
                                sample_c_map_word_z_pairs(spec[1], h_l, f_cap, rng, spec[2]),
                            )
                        ),
                        _TREE_MAP_SPECS[1:],
                    )
                )
            )
            return (f"L{h_l}", solve_signed_digit_transfer_lp(p_vecs, f_list))

        tree_lps = dict(map(_tree_lp, tree_l_targets))

        # 24-state Karp mean-cycle check.
        neg_st = tuple(map(lambda fs: fs[3], filter(lambda fs: fs[1] == "3x-1", fl_states)))
        m24_st = tuple(map(lambda fs: fs[3], filter(lambda fs: fs[1] == "3x+25", fl_states)))
        f3_st = tuple(map(lambda fs: fs[3], filter(lambda fs: fs[1] == "foil3", fl_states)))
        karp = {
            "3x+1": _karp_summary(pos_st_only, 0),
            "3x-1": _karp_summary(neg_st, 0),
            "3x+25": _karp_summary(m24_st, 0),
            "foil3_c9_27": _karp_summary(f3_st, 2),
        }

        all_lps = (lp_all, lp_hard, lp_null, lp_train) + tuple(desc_res.values()) + tuple(tree_lps.values())
        v_errs = sum(map(lambda r: int(bool(r.get("verify_error"))), all_lps))
        tree_all_sep = bool(tree_lps) and all(map(lambda r: bool(r.get("separable")), tree_lps.values()))
        any_desc = any(map(lambda r: bool(r.get("strict_descent")), desc_res.values()))
        survived = bool((holdout_ok and tree_all_sep) or any_desc)
        return {
            "lp_orbit_all": lp_all,
            "lp_orbit_hard_mod24_f3": lp_hard,
            "lp_orbit_vs_null": lp_null,
            "lp_orbit_train_non_deep": lp_train,
            "deep_holdout_separated": holdout_ok,
            "deep_holdout_margin": holdout_margin,
            "descent_lps": desc_res,
            "tree_leaf_lps": tree_lps,
            "karp_24state": karp,
            "potential_survived": survived,
            "farkas_verify_errors": v_errs,
        }


class SignedDigitBtAnalyzer(BaseRoundTriageAnalyzer):
    """Domain analyser facade for the 3-pillar Round 3 `NAF_2`/`BT_3` campaign."""

    def _default_config(self) -> SignedDigitBtConfig:
        return SignedDigitBtConfig()

    def _run_engine(self, config: object) -> object:
        cfg: SignedDigitBtConfig = config  # type: ignore[assignment]
        run_all = cfg.mode == "all"
        sym = SignedDigitSymbolicEngine.analyse(8).to_dict() if (run_all or cfg.mode == "symbolic") else None
        p1 = SignedDigitOrbitDriftEngine.run(cfg) if (run_all or cfg.mode == "orbits") else None
        p2 = SignedDigitTreeSurvivorEngine.run(cfg) if (run_all or cfg.mode == "tree") else None
        p3 = SignedDigitTransferPotentialEngine.run(cfg) if (run_all or cfg.mode == "potentials") else None
        viols = (
            (int(sym["exact_viols"]) if isinstance(sym, dict) else 0)
            + (int(p1["exact_viols"]) if isinstance(p1, dict) else 0)
            + (int(p2["exact_viols"]) if isinstance(p2, dict) else 0)
        )
        fk_errs = int(p3["farkas_verify_errors"]) if isinstance(p3, dict) else 0
        f2_sep = bool(sym["foil2_broken"]) if isinstance(sym, dict) else (bool(p1["foil2_separated"]) if isinstance(p1, dict) else True)
        n_surv = (
            int(isinstance(p1, dict) and bool(p1["orbit_separated_metrics"]))
            + int(isinstance(p2, dict) and bool(p2["tree_separated_metrics"]))
            + int(isinstance(p3, dict) and bool(p3["potential_survived"]))
        )
        return {
            "mode": cfg.mode,
            "symbolic": sym,
            "orbits_pillar": p1,
            "tree_pillar": p2,
            "potentials_pillar": p3,
            "n_pillars_survived": n_surv,
            "verdict": "SURVIVED_CANDIDATE" if n_surv > 0 else "KILLED_FULL_FOIL_MATRIX",
            "exact_viols": viols,
            "farkas_verify_errors": fk_errs,
            "foil2_separated": f2_sep,
            "collatz_conjecture_closed": False,
        }

    @property
    def domain_name(self) -> str:
        return "signed_digit_bt_numeration"

# APAF Bioinformatics | signed_digit_bt_numeration.py | Approved | 2026-12-22
