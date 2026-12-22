"""Three-pillar Round 9 campaign: Covering Systems, Korec-Znam Packing, & LLL/Shearer Slack.

Symbolic verification (`CoveringSystemSymbolicEngine`):
  Certifies `K1`--`K6` exact identities: dyadic stopping partition, odd-`c` bijection, `K2`
  `2^L`-reflection (`z_+ + z_- = 2^L`, `x_+ + x_- = 3^{m_L}`), `0 mod 3` pure-coalescence
  avoidance + mixed witness `x = 15 -> y = 13`, Erdos 5-class positive covering control,
  exact `Fraction` LLL witnesses, exact `Fraction` / SymPy Shearer checks, and `Foil 2`.

Pillar 1 (`HoughDistortionEngine`):
  Exact `Fraction` 3-stage BBMST distortion (`("2", "3", "p")` and `("p", "3", "2")`),
  Erdos-Hough `D_EH`, fiber wipe-out rate, conditioned odd-factor TV, and finite-height
  `sigma <= L` vs. `tau <= L` discrepancy across `L = 6..18`, `p in {5, 7, 11, 13}`.

Pillar 2 (`KorecZnamPackingEngine`):
  Canonical divisor-lattice prime-implicant irredundant covers, Korec-Znam `f_KZ` ratios,
  prime-power multiplicities, reciprocal excess, and distinct-modulus packing `rho_dist_res`.

Pillar 3 (`LovaszLocalLemmaSlackEngine`):
  Family 3A (conditioned dynamical mixed events) and Family 3B (prime-support-aggregated
  irredundant covering blocks): exact CRT dependency graphs, asymmetric LLL `lambda_lll`
  with exact `Fraction` witnesses, exact `Fraction` Shearer `I(G; -p)`, and `gamma_surv`.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from functools import reduce
from itertools import product
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .covering_system_ops import (
    audit_korec_znam_constraints,
    build_backward_coalescence_classes,
    build_strict_ballot_and_stopping_system,
    choose_critical_mixed_modulus,
    compute_bbmst_stage_distortion,
    compute_distinct_modulus_packing,
    exact_stopping_vs_coeff_stopping,
    extract_prime_implicant_cover,
    sample_ballot2_random_survivors,
    sample_matched_modulus_random_cover,
    verify_first_mixed_zero_mod3_coalescence,
)
from .lll_shearer_ops import (
    HAS_SYMPY,
    aggregate_cover_to_prime_support_blocks,
    audit_empirical_event_correlations,
    build_conditioned_mixed_events,
    build_crt_dependency_graph,
    compute_asymmetric_lll_slack,
    compute_shearer_poly_fraction,
    sympy_verify_shearer_identities,
)
from .round_triage_common import BaseRoundTriageAnalyzer, BaseSymbolicTriageEngine

COVERING_SYSTEM_MODE_CHOICES: Tuple[str, ...] = ("symbolic", "hough", "korec-znam", "lll", "all")
_DYN_MAPS: Tuple[Tuple[str, int, int], ...] = (
    ("3x+1", 3, 1), ("3x-1_exc", 3, -1), ("3x+5", 3, 5), ("3x+13", 3, 13),
    ("3x+17", 3, 17), ("3x-23", 3, -23), ("5x+1", 5, 1),
)
_DYN_BY_LABEL: Dict[str, Tuple[int, int]] = dict(map(lambda t: (t[0], (t[1], t[2])), _DYN_MAPS))
_A3_FOIL_LABELS: Tuple[str, ...] = ("3x-1_exc", "3x+5", "3x+13", "3x+17", "3x-23")
_ALL_SYSTEM_LABELS: Tuple[str, ...] = (
    "3x+1", "3x-1_exc", "3x+5", "3x+13", "3x+17", "3x-23", "5x+1", "ballot2_rand", "matched_cov_rand",
)
_FIXED_MODULI: Tuple[Tuple[int, int], ...] = ((2, 1), (4, 1))
_SAMPLE_SYS: frozenset = frozenset(("3x+1", "3x-1_exc", "3x+5", "3x+17", "5x+1", "ballot2_rand"))

__all__ = (
    "COVERING_SYSTEM_MODE_CHOICES", "CoveringSystemAnalyzer", "CoveringSystemConfig",
    "CoveringSystemSymbolicEngine", "HoughDistortionEngine", "KorecZnamPackingEngine",
    "LovaszLocalLemmaSlackEngine",
)


@dataclass(frozen=True)
class CoveringSystemConfig:
    """Configuration for Round 9 covering-system, Korec-Znam, and LLL/Shearer triage."""

    mode: str = "all"
    min_l: int = 6
    max_l: int = 18
    primes: Tuple[int, ...] = (5, 7, 11, 13)
    seed: int = 42


def _empty_mask_from_residues(residues: Sequence[int], mod_m: int) -> Tuple[bool, ...]:
    occ = set(map(lambda r: r % mod_m, residues))
    return tuple(map(lambda r: r not in occ, range(mod_m)))


def _occupied_from_cover(cover_classes: Sequence[Tuple[int, int]], mod_m: int) -> Tuple[int, ...]:
    cov_bits = reduce(
        lambda acc, rm: acc | ((((1 << (rm[1] * (mod_m // rm[1]))) - 1) // ((1 << rm[1]) - 1)) << rm[0]),
        cover_classes, 0,
    )
    return tuple(filter(lambda r: ((cov_bits >> r) & 1) == 0, range(mod_m)))


def _non_dividing_foils(p_val: int) -> Tuple[str, ...]:
    return tuple(filter(lambda lbl: not ((lbl == "3x+5" and p_val == 5) or (lbl == "3x+13" and p_val == 13)), _A3_FOIL_LABELS))


def _rec_series(
    series_map: Dict[Tuple[int, str, str], Dict[str, List[Tuple[int, float]]]],
    p_val: int, proj: str, metric: str, lbl: str, lh: int, val: float,
) -> None:
    series_map.setdefault((p_val, proj, metric), {}).setdefault(lbl, []).append((lh, val))


def _check_monotone_separation(
    series_by_sys: Dict[str, Sequence[Tuple[int, float]]],
    comp_labels: Sequence[str], late_min_l: int,
) -> Dict[str, object]:
    pos_map = dict(series_by_sys.get("3x+1", ()))
    late_ls = tuple(sorted(filter(lambda lh: lh >= late_min_l, pos_map.keys())))
    if len(late_ls) < 3 or not comp_labels:
        return {"separated": False, "direction": "none", "min_last_gap": 0.0, "late_ls": late_ls}

    def _dir_ok(sign: float) -> Tuple[bool, float]:
        def _cmp_lbl(lbl: str) -> Tuple[bool, float]:
            other_map = dict(series_by_sys.get(lbl, ()))
            gaps = tuple(map(lambda lh: sign * (pos_map[lh] - other_map[lh]), filter(lambda lh: lh in other_map, late_ls)))
            if len(gaps) < 3:
                return (False, 0.0)
            return (all(map(lambda g: g > 1e-4, gaps)) and gaps[-1] >= gaps[0] - 1e-9 and gaps[-1] >= 1e-3, gaps[-1])

        res = tuple(map(_cmp_lbl, comp_labels))
        return (all(map(lambda r: r[0], res)), min(map(lambda r: r[1], res)))

    hi_ok, hi_gap = _dir_ok(1.0)
    lo_ok, lo_gap = _dir_ok(-1.0)
    if hi_ok:
        return {"separated": True, "direction": "higher", "min_last_gap": hi_gap, "late_ls": late_ls}
    if lo_ok:
        return {"separated": True, "direction": "lower", "min_last_gap": lo_gap, "late_ls": late_ls}
    return {"separated": False, "direction": "none", "min_last_gap": max(hi_gap, lo_gap), "late_ls": late_ls}


def _collect_separations(
    series_map: Dict[Tuple[int, str, str], Dict[str, List[Tuple[int, float]]]],
    late_min_l: int, skip_full_z: bool = True,
) -> Tuple[Dict[str, object], ...]:
    seps: List[Dict[str, object]] = []

    def _chk(_u: None, kv: Tuple[Tuple[int, str, str], Dict[str, List[Tuple[int, float]]]]) -> None:
        (p_val, proj, metric), by_s = kv
        if skip_full_z and proj == "full_z":
            return None
        res = _check_monotone_separation(by_s, _non_dividing_foils(p_val) + ("ballot2_rand", "matched_cov_rand"), late_min_l)
        if bool(res["separated"]):
            seps.append({"p": p_val, "proj": proj, "metric": metric, **res})
        return None

    reduce(_chk, series_map.items(), None)
    return tuple(seps)


def _build_horizon_bundle(cfg: CoveringSystemConfig, horizon_l: int) -> Dict[str, object]:
    dyn_data = dict(map(lambda mac: (mac[0], build_strict_ballot_and_stopping_system(mac[1], mac[2], horizon_l, excise_poles=True)), _DYN_MAPS))
    pos_z: Tuple[int, ...] = dyn_data["3x+1"]["aper_z"]  # type: ignore[assignment]
    a_ctrl = min(horizon_l, 4)
    sup_2a = tuple(sorted(set(build_strict_ballot_and_stopping_system(3, 1, a_ctrl, excise_poles=False)["raw_z"])))  # type: ignore[arg-type]
    rnd_z = sample_ballot2_random_survivors(a_ctrl, sup_2a, horizon_l, len(pos_z), cfg.seed + 97 * horizon_l)
    low_cut = 1 << max(0, horizon_l - 2)
    return {
        "dyn": dyn_data, "rnd_z": rnd_z, "rnd_low": tuple(filter(lambda z: z < low_cut, rnd_z)),
        "rnd_x": sample_ballot2_random_survivors(a_ctrl, sup_2a, horizon_l, len(pos_z), cfg.seed + 193 * horizon_l),
        "sup_2a": sup_2a, "a_ctrl": a_ctrl,
    }


def _get_proj_residues(
    bundle: Dict[str, object], label: str, proj: str, a_exp: int, b_exp: int, p_val: int,
    seed: int, ref_mod_multiset: Optional[Tuple[int, ...]] = None,
) -> Tuple[int, ...]:
    if label == "ballot2_rand":
        return bundle["rnd_z" if proj == "full_z" else ("rnd_low" if proj == "low_z" else "rnd_x")]  # type: ignore[return-value]
    if label == "matched_cov_rand":
        mod_m = (1 << a_exp) * (3 ** b_exp) * p_val
        mods = ref_mod_multiset if ref_mod_multiset is not None else (2, 4, 3, p_val)
        return _occupied_from_cover(sample_matched_modulus_random_cover(mods, mod_m, seed), mod_m)
    sys_d: Dict[str, object] = bundle["dyn"][label]  # type: ignore[index]
    return sys_d["aper_z" if proj == "full_z" else ("low_aper_z" if proj == "low_z" else "aper_x")]  # type: ignore[return-value]


class CoveringSystemSymbolicEngine(BaseSymbolicTriageEngine):
    """Verify `K1`--`K6` exact identities, Erdos positive cover control, and `Foil 2` separation."""

    @staticmethod
    def analyse(max_l: int = 12) -> Dict[str, object]:
        return CoveringSystemSymbolicEngine.run(max_l=max_l)

    @staticmethod
    def run(max_l: int = 12) -> Dict[str, object]:
        eff_max_l = min(14, max(8, int(max_l)))

        def _audit_l(lh: int) -> Tuple[int, int, int, int, bool]:
            p_sys = build_strict_ballot_and_stopping_system(3, 1, lh, excise_poles=False)
            n_sys = build_strict_ballot_and_stopping_system(3, -1, lh, excise_poles=False)
            mod_2l = 1 << lh
            pv = int(not bool(p_sys["partition_ok"])) + int(not bool(n_sys["partition_ok"]))
            pz_set = set(p_sys["raw_z"])  # type: ignore[arg-type]

            def _bij_bad(cv: int) -> int:
                cs = build_strict_ballot_and_stopping_system(3, cv, lh, excise_poles=False)
                return 0 if (set(map(lambda r: (cv * r) % mod_2l, pz_set)) == set(cs["raw_z"]) and bool(cs["partition_ok"])) else 1  # type: ignore[arg-type]

            bv = sum(map(_bij_bad, (-1, 5, 13, 17, -23)))
            n_by_z = dict(map(lambda zxm: (zxm[0], (zxm[1], zxm[2])), zip(n_sys["raw_z"], n_sys["raw_x"], n_sys["raw_m"])))  # type: ignore[arg-type]
            rv = sum(map(
                lambda zxm: 0 if (((mod_2l - zxm[0]) in n_by_z) and (zxm[1] + n_by_z[mod_2l - zxm[0]][0] == (3 ** zxm[2]))) else 1,
                zip(p_sys["raw_z"], p_sys["raw_x"], p_sys["raw_m"]),  # type: ignore[arg-type]
            ))
            if lh >= 6:
                c_n = Counter(map(lambda r: r % 240, n_sys["raw_z"]))  # type: ignore[arg-type]
                if Counter(map(lambda r: (mod_2l - r) % 240, p_sys["raw_z"])) != c_n:  # type: ignore[arg-type]
                    rv += 1
            p_low = set(filter(lambda z: z < (1 << (lh - 2)), p_sys["raw_z"]))  # type: ignore[arg-type]
            n_low = set(filter(lambda z: z < (1 << (lh - 2)), n_sys["raw_z"]))  # type: ignore[arg-type]
            a_sup = set(build_strict_ballot_and_stopping_system(3, 1, 4, excise_poles=False)["raw_z"])  # type: ignore[arg-type]
            sv = 0 if (set(map(lambda r: r % 16, p_sys["raw_z"])) == a_sup) else 1  # type: ignore[arg-type]
            return (pv, bv, rv, sv, p_low != n_low)

        l_res = tuple(map(_audit_l, range(6, eff_max_l + 1)))
        k1_pv, k1_bv = sum(map(lambda t: t[0], l_res)), sum(map(lambda t: t[1], l_res))
        k2_rv, k3_sv = sum(map(lambda t: t[2], l_res)), sum(map(lambda t: t[3], l_res))
        k2_low_breaks = any(map(lambda t: t[4], l_res))
        bc_pos, bc_neg = build_backward_coalescence_classes(3, 1, 3), build_backward_coalescence_classes(3, -1, 3)
        k4_zero_hits = sum(map(lambda rm: 1 if (rm[0] % 3) == 0 else 0, bc_pos + bc_neg))
        mix_pos, mix_neg = verify_first_mixed_zero_mod3_coalescence(1), verify_first_mixed_zero_mod3_coalescence(-1)
        k4_mixed_ok = bool(mix_pos["eq_ok"] and mix_pos["scale_ok"] and mix_pos["dyn_match_ok"] and mix_pos["x_mod3"] == 0)
        erdos_cover = ((0, 2), (0, 3), (1, 4), (5, 6), (7, 12))
        erdos_occ = _occupied_from_cover(erdos_cover, 12)
        erdos_kz = audit_korec_znam_constraints(erdos_cover, 2, 1, 1, 12)
        erdos_bbmst = compute_bbmst_stage_distortion(erdos_occ, 2, 1, 1)
        noncov_occ = _occupied_from_cover(((0, 2), (0, 3)), 12)
        noncov_bbmst = compute_bbmst_stage_distortion(noncov_occ, 2, 1, 1)
        erdos_ok = (len(erdos_occ) == 0) and bool(erdos_kz["kz_full_cover_ok"]) and (erdos_bbmst["covered_frac"] == 1.0)
        noncov_ok = (len(noncov_occ) == 4) and (float(noncov_bbmst["cum_bbmst_factor"]) < 10.0)  # type: ignore[arg-type]
        sh_ver = sympy_verify_shearer_identities()
        s31 = build_strict_ballot_and_stopping_system(3, 1, 10, excise_poles=False)
        s51 = build_strict_ballot_and_stopping_system(5, 1, 10, excise_poles=False)
        foil2_sep = (len(s31["raw_z"]) != len(s51["raw_z"])) and (s31["covered_density_exact"] != s51["covered_density_exact"])  # type: ignore[arg-type]
        sh_viols = int(sh_ver["shearer_sound_viols"])  # type: ignore[arg-type]
        exact_v = k1_pv + k1_bv + k2_rv + k3_sv + k4_zero_hits + int(not k4_mixed_ok) + int(not erdos_ok) + int(not noncov_ok) + sh_viols
        pos_ok = erdos_ok and noncov_ok and k4_mixed_ok and k2_low_breaks and (sh_viols == 0)
        return {
            "has_sympy": HAS_SYMPY, "k1_partition_viols": k1_pv, "k1_odd_c_bijection_viols": k1_bv,
            "k2_refl_viols": k2_rv, "k2_low_window_breaks_sym": k2_low_breaks, "k3_support_viols": k3_sv,
            "k4_zero_mod3_hits": k4_zero_hits, "k4_mixed_witness_ok": k4_mixed_ok,
            "k4_mixed_pos_witness": mix_pos, "k4_mixed_neg_ok": bool(mix_neg["eq_ok"] and mix_neg["dyn_match_ok"]),
            "k4_back_coal_pos": bc_pos, "k4_back_coal_neg": bc_neg,
            "erdos_ctrl_ok": erdos_ok, "noncov_ctrl_ok": noncov_ok,
            "noncov_cum_bbmst": noncov_bbmst["cum_bbmst_factor"], "shearer_verify": sh_ver,
            "lll_cert_viols": int(sh_ver["lll_cert_viols"]), "shearer_sound_viols": sh_viols,  # type: ignore[arg-type]
            "foil2_separated": foil2_sep, "positive_controls_ok": pos_ok, "exact_viols": exact_v,
        }


class HoughDistortionEngine:
    """Pillar 1: Exact `Fraction` BBMST distortion, Erdos-Hough `D_EH`, odd-factor TV, & `sigma` vs `tau`."""

    def run(self, cfg: CoveringSystemConfig, bundles: Dict[int, Dict[str, object]]) -> Dict[str, object]:
        horizons = tuple(range(cfg.min_l, cfg.max_l + 1))
        late_min_l = max(cfg.min_l + 2, cfg.max_l - 4)
        fixed_tv_rows: List[Dict[str, object]] = []
        crit_rows: List[Dict[str, object]] = []
        series_map: Dict[Tuple[int, str, str], Dict[str, List[Tuple[int, float]]]] = {}
        snap_ls = (cfg.min_l, 12, 16, cfg.max_l)

        def _run_l_p(_u: None, lp: Tuple[int, int]) -> None:
            lh, p_val = lp
            bnd = bundles[lh]
            pos_z: Tuple[int, ...] = bnd["dyn"]["3x+1"]["aper_z"]  # type: ignore[index]
            if lh in (cfg.min_l, 10, 14, cfg.max_l):
                def _eval_fix(_u2: None, ab: Tuple[int, int]) -> None:
                    ae, be = ab
                    sup_a = tuple(sorted(set(build_strict_ballot_and_stopping_system(3, 1, ae, excise_poles=False)["raw_z"])))  # type: ignore[arg-type]
                    dp = compute_bbmst_stage_distortion(_get_proj_residues(bnd, "3x+1", "full_z", ae, be, p_val, cfg.seed), ae, be, p_val, valid_2a_support=sup_a)
                    dn = compute_bbmst_stage_distortion(_get_proj_residues(bnd, "3x-1_exc", "full_z", ae, be, p_val, cfg.seed), ae, be, p_val, valid_2a_support=sup_a)
                    dr = compute_bbmst_stage_distortion(_get_proj_residues(bnd, "ballot2_rand", "full_z", ae, be, p_val, cfg.seed), ae, be, p_val, valid_2a_support=sup_a)
                    fixed_tv_rows.append({
                        "L": lh, "p": p_val, "a": ae, "b": be, "M": dp["modulus_m"],
                        "pos_tv_cond": round(float(dp["tv_odd_cond_2a"]), 5), "neg_tv_cond": round(float(dn["tv_odd_cond_2a"]), 5),  # type: ignore[arg-type]
                        "rnd_tv_cond": round(float(dr["tv_odd_cond_2a"]), 5), "pos_cum_bbmst": round(float(dp["cum_bbmst_factor"]), 5),  # type: ignore[arg-type]
                        "neg_cum_bbmst": round(float(dn["cum_bbmst_factor"]), 5),  # type: ignore[arg-type]
                    })
                    return None

                reduce(_eval_fix, _FIXED_MODULI, None)
            ae_c, be_c, mod_c = choose_critical_mixed_modulus(len(pos_z), 3, p_val, lh)
            sup_c = tuple(sorted(set(build_strict_ballot_and_stopping_system(3, 1, ae_c, excise_poles=False)["raw_z"])))  # type: ignore[arg-type]
            ref_pi = extract_prime_implicant_cover(_empty_mask_from_residues(pos_z, mod_c), ae_c, be_c, p_val)
            ref_mods = tuple(map(lambda rm: rm[1], ref_pi["irredundant_cover"]))  # type: ignore[arg-type]

            def _eval_ps(_u2: None, pl: Tuple[str, str]) -> None:
                proj, lbl = pl
                res_s = _get_proj_residues(bnd, lbl, proj, ae_c, be_c, p_val, cfg.seed + 31 * lh + p_val, ref_mods)
                sup_use = sup_c if lbl != "5x+1" else None
                d_fwd = compute_bbmst_stage_distortion(res_s, ae_c, be_c, p_val, ("2", "3", "p"), valid_2a_support=sup_use)
                d_rev = compute_bbmst_stage_distortion(res_s, ae_c, be_c, p_val, ("p", "3", "2"), valid_2a_support=sup_use)
                cb, cb_r = float(d_fwd["cum_bbmst_factor"]), float(d_rev["cum_bbmst_factor"])  # type: ignore[arg-type]
                tv_c = float(d_fwd["tv_odd_cond_2a"])  # type: ignore[arg-type]
                _rec_series(series_map, p_val, proj, "cum_bbmst", lbl, lh, cb if math.isfinite(cb) else 1e6)
                _rec_series(series_map, p_val, proj, "cum_bbmst_rev", lbl, lh, cb_r if math.isfinite(cb_r) else 1e6)
                _rec_series(series_map, p_val, proj, "tv_odd_cond", lbl, lh, tv_c)
                _rec_series(series_map, p_val, proj, "wipeout_max", lbl, lh, float(max(d_fwd["stage_wipeout_fracs"])))  # type: ignore[arg-type]
                if lh in snap_ls and proj in ("low_z", "out_x") and lbl in _SAMPLE_SYS:
                    crit_rows.append({
                        "L": lh, "p": p_val, "M": mod_c, "proj": proj, "sys": lbl,
                        "cov": round(float(d_fwd["covered_frac"]), 4), "d_eh": round(float(d_fwd["d_eh"]), 4),  # type: ignore[arg-type]
                        "bbmst": round(cb, 4) if math.isfinite(cb) else "INF",
                        "bbmst_rev": round(cb_r, 4) if math.isfinite(cb_r) else "INF",
                        "tv_cond": round(tv_c, 4), "max_a": round(float(d_fwd["max_alpha_overall"]), 4),  # type: ignore[arg-type]
                    })
                return None

            reduce(_eval_ps, product(("full_z", "low_z", "out_x"), _ALL_SYSTEM_LABELS), None)
            return None

        reduce(_run_l_p, product(horizons, cfg.primes), None)
        sig_rows = tuple(map(
            lambda lm: (lambda st: {
                "L": lm[0], "sys": lm[1][0], "sigma_frac": round(float(st["sigma_stop_frac"]), 5),  # type: ignore[arg-type]
                "tau_frac": round(float(st["tau_stop_frac"]), 5), "discord": round(float(st["discord_frac"]), 5),  # type: ignore[arg-type]
            })(exact_stopping_vs_coeff_stopping(lm[1][1], lm[1][2], lm[0])),
            product((cfg.min_l, 10, min(14, cfg.max_l)), _DYN_MAPS),
        ))
        seps = _collect_separations(series_map, late_min_l, skip_full_z=True)
        return {
            "survived": len(seps) > 0, "n_separations": len(seps), "separations": seps,
            "fixed_tv_summary": tuple(fixed_tv_rows), "critical_sample": tuple(crit_rows), "sigma_vs_tau": sig_rows,
        }


class KorecZnamPackingEngine:
    """Pillar 2: Prime-implicant covers, Korec-Znam multiplicities, & distinct-modulus packing."""

    def run(self, cfg: CoveringSystemConfig, bundles: Dict[int, Dict[str, object]]) -> Dict[str, object]:
        horizons = tuple(range(cfg.min_l, cfg.max_l + 1))
        late_min_l = max(cfg.min_l + 2, cfg.max_l - 4)
        counts = {"cover_exact": 0}
        sample_rows: List[Dict[str, object]] = []
        series_map: Dict[Tuple[int, str, str], Dict[str, List[Tuple[int, float]]]] = {}
        snap_ls = (cfg.min_l, 12, 16, cfg.max_l)

        def _run_l_p(_u: None, lp: Tuple[int, int]) -> None:
            lh, p_val = lp
            bnd = bundles[lh]
            pos_z: Tuple[int, ...] = bnd["dyn"]["3x+1"]["aper_z"]  # type: ignore[index]
            ae_c, be_c, mod_c = choose_critical_mixed_modulus(len(pos_z), 3, p_val, lh)
            ref_mask = _empty_mask_from_residues(pos_z, mod_c)
            ref_pi = extract_prime_implicant_cover(ref_mask, ae_c, be_c, p_val)
            ref_mods = tuple(map(lambda rm: rm[1], ref_pi["irredundant_cover"]))  # type: ignore[arg-type]

            def _eval_ps(_u2: None, pl: Tuple[str, str]) -> None:
                proj, lbl = pl
                if lbl == "3x+1" and proj == "full_z":
                    empty_mask, pi_res = ref_mask, ref_pi
                else:
                    res_s = _get_proj_residues(bnd, lbl, proj, ae_c, be_c, p_val, cfg.seed + 53 * lh + p_val, ref_mods)
                    empty_mask = _empty_mask_from_residues(res_s, mod_c)
                    pi_res = extract_prime_implicant_cover(empty_mask, ae_c, be_c, p_val)
                counts["cover_exact"] += int(pi_res["cover_exact_viols"])  # type: ignore[arg-type]
                kz = audit_korec_znam_constraints(pi_res["irredundant_cover"], ae_c, be_c, p_val, int(pi_res["empty_count"]))  # type: ignore[arg-type]
                pk = compute_distinct_modulus_packing(empty_mask, pi_res["pi_by_d"], ae_c, be_c, p_val)  # type: ignore[arg-type]
                _rec_series(series_map, p_val, proj, "kz_ratio", lbl, lh, float(kz["kz_ratio"]))  # type: ignore[arg-type]
                _rec_series(series_map, p_val, proj, "sigma_excess", lbl, lh, float(kz["sigma_excess_float"]))  # type: ignore[arg-type]
                _rec_series(series_map, p_val, proj, "rho_dist_res", lbl, lh, float(pk["rho_dist_res"]))  # type: ignore[arg-type]
                _rec_series(series_map, p_val, proj, "mult_p_ratio", lbl, lh, float(kz["mult_p_ratio"]))  # type: ignore[arg-type]
                if lh in snap_ls and proj in ("low_z", "out_x") and lbl in _SAMPLE_SYS:
                    sample_rows.append({
                        "L": lh, "p": p_val, "M": mod_c, "proj": proj, "sys": lbl,
                        "k_irr": kz["k_irred"], "f_kz": kz["f_kz"], "kz_ratio": round(float(kz["kz_ratio"]), 4),  # type: ignore[arg-type]
                        "sig_exc": round(float(kz["sigma_excess_float"]), 4), "min_nd": kz["min_non_dyadic_mod"],  # type: ignore[arg-type]
                        "rho_res": round(float(pk["rho_dist_res"]), 4), "n_dist": pk["n_distinct_mods_used"],  # type: ignore[arg-type]
                    })
                return None

            reduce(_eval_ps, product(("full_z", "low_z", "out_x"), _ALL_SYSTEM_LABELS), None)
            return None

        reduce(_run_l_p, product(horizons, cfg.primes), None)
        seps = _collect_separations(series_map, late_min_l, skip_full_z=True)
        return {
            "survived": len(seps) > 0, "n_separations": len(seps), "separations": seps,
            "cover_exact_viols": counts["cover_exact"], "sample_rows": tuple(sample_rows),
        }


class LovaszLocalLemmaSlackEngine:
    """Pillar 3: Conditioned asymmetric LLL slack, exact Shearer `I(G; -p)`, & coprime CRT corr."""

    def run(self, cfg: CoveringSystemConfig, bundles: Dict[int, Dict[str, object]]) -> Dict[str, object]:
        horizons = tuple(range(cfg.min_l, cfg.max_l + 1))
        late_min_l = max(cfg.min_l + 2, cfg.max_l - 4)
        counts = {"lll_cert": 0, "shearer_sound": 0}
        sample_3a: List[Dict[str, object]] = []
        sample_3b: List[Dict[str, object]] = []
        series_map: Dict[Tuple[int, str, str], Dict[str, List[Tuple[int, float]]]] = {}
        snap_ls = (cfg.min_l, 12, 16, cfg.max_l)
        bc_by_map = dict(map(lambda mac: (mac[0], build_backward_coalescence_classes(mac[1], mac[2], 2)), _DYN_MAPS))

        def _run_l_p(_u: None, lp: Tuple[int, int]) -> None:
            lh, p_val = lp
            bnd = bundles[lh]
            pos_z: Tuple[int, ...] = bnd["dyn"]["3x+1"]["aper_z"]  # type: ignore[index]
            ae_c, be_c, mod_c = choose_critical_mixed_modulus(len(pos_z), 3, p_val, lh)
            ref_pi = extract_prime_implicant_cover(_empty_mask_from_residues(pos_z, mod_c), ae_c, be_c, p_val)
            ref_mods = tuple(map(lambda rm: rm[1], ref_pi["irredundant_cover"]))  # type: ignore[arg-type]

            def _eval_3b(_u2: None, lbl: str) -> None:
                res_s = _get_proj_residues(bnd, lbl, "low_z", ae_c, be_c, p_val, cfg.seed + 71 * lh + p_val, ref_mods)
                pi_r = extract_prime_implicant_cover(_empty_mask_from_residues(res_s, mod_c), ae_c, be_c, p_val)
                probs_b, adj_b, n_b = aggregate_cover_to_prime_support_blocks(pi_r["irredundant_cover"], ae_c, be_c, p_val)  # type: ignore[arg-type]
                lll_b = compute_asymmetric_lll_slack(probs_b, adj_b)
                sh_b = compute_shearer_poly_fraction(probs_b, adj_b, max_exact_n=8)
                counts["lll_cert"] += int(lll_b["lll_cert_viols"])  # type: ignore[arg-type]
                _rec_series(series_map, p_val, "3b_low_z", "lambda_lll", lbl, lh, float(lll_b["lambda_lll"]))  # type: ignore[arg-type]
                if bool(sh_b["exact_computed"]):
                    _rec_series(series_map, p_val, "3b_low_z", "lambda_shearer", lbl, lh, float(sh_b["lambda_shearer"]))  # type: ignore[arg-type]
                if lh in snap_ls and lbl in _SAMPLE_SYS:
                    sample_3b.append({
                        "L": lh, "p": p_val, "M": mod_c, "sys": lbl, "n_blk": n_b,
                        "lam_lll": round(float(lll_b["lambda_lll"]), 4),  # type: ignore[arg-type]
                        "lam_sh": round(float(sh_b["lambda_shearer"]), 4) if bool(sh_b["exact_computed"]) else "SKIP",  # type: ignore[arg-type]
                        "sh_at1": round(float(sh_b["shearer_val_at_1"]), 4) if bool(sh_b["exact_computed"]) else "SKIP",  # type: ignore[arg-type]
                    })
                return None

            reduce(_eval_3b, _ALL_SYSTEM_LABELS, None)

            def _eval_3a(_u2: None, pl: Tuple[str, str]) -> None:
                proj, lbl = pl
                res_s = _get_proj_residues(bnd, lbl, proj, ae_c, be_c, p_val, cfg.seed + 89 * lh + p_val, ref_mods)
                if not res_s:
                    return None
                av, cv = _DYN_BY_LABEL.get(lbl, (3, 1))
                b_cls = bc_by_map.get(lbl, bc_by_map["3x+1"])
                ex_cls = bnd["dyn"][lbl if lbl in bc_by_map else "3x+1"]["exit_classes_compact"]  # type: ignore[index]
                ev_list = build_conditioned_mixed_events(av, cv, p_val, res_s, b_cls, ex_cls)  # type: ignore[arg-type]
                corr = audit_empirical_event_correlations(res_s, ev_list)
                g_a = build_crt_dependency_graph(tuple(map(lambda rm: rm[1], ev_list)))
                lll_a = compute_asymmetric_lll_slack(corr["probs"], g_a["adj_masks"])  # type: ignore[arg-type]
                sh_a = compute_shearer_poly_fraction(corr["probs"], g_a["adj_masks"], max_exact_n=12)  # type: ignore[arg-type]
                counts["lll_cert"] += int(lll_a["lll_cert_viols"])  # type: ignore[arg-type]
                _rec_series(series_map, p_val, f"3a_{proj}", "lambda_lll", lbl, lh, float(lll_a["lambda_lll"]))  # type: ignore[arg-type]
                _rec_series(series_map, p_val, f"3a_{proj}", "coprime_corr_max", lbl, lh, float(corr["coprime_corr_max"]))  # type: ignore[arg-type]
                _rec_series(series_map, p_val, f"3a_{proj}", "gamma_surv", lbl, lh, float(corr["gamma_surv"]))  # type: ignore[arg-type]
                if bool(sh_a["exact_computed"]):
                    _rec_series(series_map, p_val, f"3a_{proj}", "lambda_shearer", lbl, lh, float(sh_a["lambda_shearer"]))  # type: ignore[arg-type]
                if lh in snap_ls and proj == "low_z" and lbl in _SAMPLE_SYS:
                    sample_3a.append({
                        "L": lh, "p": p_val, "sys": lbl, "n_ev": len(ev_list),
                        "lam_lll": round(float(lll_a["lambda_lll"]), 4),  # type: ignore[arg-type]
                        "lam_sh": round(float(sh_a["lambda_shearer"]), 4) if bool(sh_a["exact_computed"]) else "SKIP",  # type: ignore[arg-type]
                        "cop_max": round(float(corr["coprime_corr_max"]), 4), "gamma": round(float(corr["gamma_surv"]), 4),  # type: ignore[arg-type]
                    })
                return None

            reduce(_eval_3a, product(("low_z", "out_x"), _ALL_SYSTEM_LABELS), None)
            return None

        reduce(_run_l_p, product(horizons, cfg.primes), None)
        seps = _collect_separations(series_map, late_min_l, skip_full_z=False)
        return {
            "survived": len(seps) > 0, "n_separations": len(seps), "separations": seps,
            "lll_cert_viols": counts["lll_cert"], "shearer_sound_viols": counts["shearer_sound"],
            "sample_3a": tuple(sample_3a), "sample_3b": tuple(sample_3b),
        }


class CoveringSystemAnalyzer(BaseRoundTriageAnalyzer):
    """Facade orchestrating Round 9 covering-system, Korec-Znam, and LLL/Shearer triage."""

    domain_name = "covering_system_analysis"

    def _default_config(self) -> CoveringSystemConfig:
        return CoveringSystemConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        return self.run(config if isinstance(config, CoveringSystemConfig) else CoveringSystemConfig())

    def run(self, cfg: Optional[CoveringSystemConfig] = None) -> Dict[str, object]:
        eff = cfg if cfg is not None else self._default_config()
        sym_res = CoveringSystemSymbolicEngine.run(max_l=min(14, eff.max_l))
        bundles: Dict[int, Dict[str, object]] = (
            dict(map(lambda lh: (lh, _build_horizon_bundle(eff, lh)), range(eff.min_l, eff.max_l + 1)))
            if eff.mode in ("hough", "korec-znam", "lll", "all") else {}
        )
        p1_res = HoughDistortionEngine().run(eff, bundles) if eff.mode in ("hough", "all") else {}
        p2_res = KorecZnamPackingEngine().run(eff, bundles) if eff.mode in ("korec-znam", "all") else {}
        p3_res = LovaszLocalLemmaSlackEngine().run(eff, bundles) if eff.mode in ("lll", "all") else {}
        survived = int(bool(p1_res.get("survived", False))) + int(bool(p2_res.get("survived", False))) + int(bool(p3_res.get("survived", False)))
        cov_v = int(p2_res.get("cover_exact_viols", 0))  # type: ignore[arg-type]
        lll_v = int(sym_res["lll_cert_viols"]) + int(p3_res.get("lll_cert_viols", 0))  # type: ignore[arg-type]
        sh_v = int(sym_res["shearer_sound_viols"]) + int(p3_res.get("shearer_sound_viols", 0))  # type: ignore[arg-type]
        return {
            "domain": self.domain_name, "mode": eff.mode, "min_l": eff.min_l, "max_l": eff.max_l,
            "primes": list(eff.primes),
            "verdict": "KILLED_FULL_FOIL_MATRIX" if survived == 0 else "CANDIDATE_SURVIVED_AUDIT_REQUIRED",
            "survived_pillars": survived,
            "exact_viols": int(sym_res["exact_viols"]) + cov_v + lll_v + sh_v,  # type: ignore[arg-type]
            "k2_refl_viols": int(sym_res["k2_refl_viols"]), "cover_exact_viols": cov_v,  # type: ignore[arg-type]
            "lll_cert_viols": lll_v, "shearer_sound_viols": sh_v,
            "positive_controls_ok": bool(sym_res["positive_controls_ok"]),
            "foil2_separated": bool(sym_res["foil2_separated"]),
            "collatz_conjecture_closed": False,
            "symbolic": sym_res, "pillar1_hough": p1_res, "pillar2_korec_znam": p2_res, "pillar3_lll": p3_res,
        }


# APAF Bioinformatics | covering_system_analysis.py | Approved | 2026-12-22
