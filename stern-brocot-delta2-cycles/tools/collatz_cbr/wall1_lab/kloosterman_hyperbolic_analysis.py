"""Three-pillar Round 10 campaign: Kloosterman, Salie, and Twisted Hyperbolic Sums.

Symbolic verification (`KloostermanSymbolicEngine`):
  Certifies `K1`--`K7`: odd-`c` hyperbolic rescaling mod `2^L`, `chi_{-4} = -1` and `50/50`
  Re/Im Parseval equipartition, top-bit involution and free-depth vanishing (`L = 9, 11, 14`),
  single-step mod-`p` `K4` collapse, `Foil 3` (`c = 9, 27`) covariance and rational-root vs.
  integer-leaf comparison, Weil/Salie closed-form + SymPy checks, and `Foil 2` separation.

Pillar 1 (`Mod2LKloostermanSalieEngine`):
  Mod-`2^L` Kloosterman and `chi_8` Salie sums across `L = 8..16` on `full_z`, `low_z`, and
  odd-part `out_x_odd`, comparing `3x+1` against unrescaled & rescaled `a = 3` foils (incl.
  `3x+17` and `Foil 3`), `5x+1`, `mod16_ballot_rand`, and `rand_odd`.

Pillar 2 (`TreeModPHyperbolicEngine`):
  Mod-`p` (`p in {5, 7, 11, 13, 17, 19, 29, 31}`) single-step `H_p`/`S_{p,H}` (`qr`/`nqr`) and
  cross-horizon leaf-to-output `(z_L, x_L^{-1})` sums across `L = 8..16`.

Pillar 3 (`DeepOrbitHyperbolicEngine`):
  Deep trajectories (`L in [6B, 21B]`) across `9` `3x+1` champions, `17` aperiodic foils across
  `10` families (incl. deep `B = 81..86` primitive foils and `Foil 3`), `Null R1`, and
  `Null_Haar_Syr` on single-step, Syracuse step-to-step, and lag-1 cross-step hyperbolic sums.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import product
import random
from typing import Dict, List, Optional, Sequence, Tuple

from .covering_system_ops import build_strict_ballot_and_stopping_system
from .grid2d import v2
from .hyperbolic_modp_ops import (
    HYPERBOLIC_PRIMES_R10,
    default_modp_freq_pairs,
    eval_cross_step_hyperbolic_modp,
    eval_pair_hyperbolic_modp,
    eval_syracuse_step_hyperbolic_modp,
    extract_deep_orbit_states,
    sample_matched_orbit_null_modp,
    sympy_verify_salie_identities,
)
from .kloosterman_2adic_ops import (
    kloosterman_a_spectrum_fft,
    kloosterman_eval_pair,
    kloosterman_spike_deflation_metrics,
    sample_mod16_ballot_random,
    verify_cyclotomic_kloosterman_exact,
    verify_kloosterman_5050_equipartition,
)
from .odd_jacobi_newton_ops import jacobi_symbol
from .round_triage_common import BaseRoundTriageAnalyzer, BaseSymbolicTriageEngine, CANONICAL_CHAMPIONS_9

KLOOSTERMAN_MODE_CHOICES: Tuple[str, ...] = ("symbolic", "kloosterman-2adic", "tree-modp", "orbit-modp", "all")

_TREE_MAPS: Tuple[Tuple[str, int, int, int], ...] = (
    ("3x+1", 3, 1, 1),
    ("3x-1_exc", 3, -1, 1),
    ("3x-1_resc", 3, -1, -1),
    ("3x+5_resc", 3, 5, 5),
    ("3x+13_resc", 3, 13, 13),
    ("3x+17_resc", 3, 17, 17),
    ("3x-23_resc", 3, -23, -23),
    ("Foil3_c9_resc", 3, 9, 9),
    ("Foil3_c27_resc", 3, 27, 27),
    ("5x+1", 5, 1, 1),
)
_P1_FOIL_LABELS: Tuple[str, ...] = (
    "3x-1_exc", "3x-1_resc", "3x+5_resc", "3x+13_resc", "3x+17_resc",
    "3x-23_resc", "Foil3_c9_resc", "Foil3_c27_resc", "mod16_ballot_rand",
)
_P2_MAPS: Tuple[Tuple[str, int, int], ...] = (
    ("3x+1", 3, 1), ("3x-1_exc", 3, -1), ("3x+5", 3, 5), ("3x+13", 3, 13),
    ("3x+17", 3, 17), ("3x-23", 3, -23), ("Foil3_c9", 3, 9), ("Foil3_c27", 3, 27), ("5x+1", 5, 1),
)
_P2_FOIL_BASE: Tuple[Tuple[str, int], ...] = (
    ("3x-1_exc", -1), ("3x+5", 5), ("3x+13", 13), ("3x+17", 17),
    ("3x-23", -23), ("Foil3_c9", 9), ("Foil3_c27", 27),
)
_P3_FOILS: Tuple[Tuple[int, int, int, str, str], ...] = (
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
_P1_METRICS: Tuple[str, ...] = (
    "odd_deflation_ratio", "odd_sum_peak", "even_sum_peak",
    "ray_abs_mean", "ray_re_mean", "ray_im_mean", "diag_abs_mean", "diag_im_mean", "plancherel_cxl",
)
_FREE_DEPTHS: frozenset = frozenset((6, 9, 11, 14, 17))

__all__ = (
    "DeepOrbitHyperbolicEngine",
    "KLOOSTERMAN_MODE_CHOICES",
    "KloostermanHyperbolicAnalyzer",
    "KloostermanHyperbolicConfig",
    "KloostermanSymbolicEngine",
    "Mod2LKloostermanSalieEngine",
    "TreeModPHyperbolicEngine",
)


@dataclass(frozen=True)
class KloostermanHyperbolicConfig:
    """Configuration for Round 10 Kloosterman, Salie, and twisted hyperbolic triage."""

    mode: str = "all"
    min_l: int = 8
    max_l: int = 16
    primes: Tuple[int, ...] = HYPERBOLIC_PRIMES_R10
    seed: int = 42


def _odd_part_states(xs: Sequence[int], horizon_l: int) -> Tuple[int, ...]:
    mod_l = 1 << horizon_l
    return tuple(map(lambda x: (x >> v2(x)) % mod_l, filter(lambda x: x > 0, xs)))


def _sample_plain_odd(horizon_l: int, count: int, seed: int) -> Tuple[int, ...]:
    if count <= 0:
        return ()
    rng = random.Random(seed)
    pool = range(1, 1 << horizon_l, 2)
    return tuple(sorted(rng.sample(pool, min(count, len(pool)))))


def _check_monotone_sep(
    by_sys: Dict[str, Dict[int, float]], comp_labels: Sequence[str], late_ls: Sequence[int], min_last: float = 1e-3,
) -> Dict[str, object]:
    pos_map = by_sys.get("3x+1", {})
    eff_ls = tuple(filter(lambda lh: lh in pos_map, late_ls))
    if len(eff_ls) < 3 or not comp_labels:
        return {"separated": False, "direction": "none", "min_last_gap": 0.0, "late_ls": list(eff_ls)}

    def _dir(sign: float) -> Tuple[bool, float]:
        def _one(lbl: str) -> Tuple[bool, float]:
            om = by_sys.get(lbl, {})
            gaps = tuple(map(lambda lh: sign * (pos_map[lh] - om[lh]), filter(lambda lh: lh in om, eff_ls)))
            if len(gaps) < 3:
                return (False, 0.0)
            return (all(map(lambda g: g > 1e-4, gaps)) and gaps[-1] >= gaps[0] - 1e-9 and gaps[-1] >= min_last, gaps[-1])

        res = tuple(map(_one, comp_labels))
        return (all(map(lambda r: r[0], res)), min(map(lambda r: r[1], res)))

    hi_ok, hi_g = _dir(1.0)
    lo_ok, lo_g = _dir(-1.0)
    if hi_ok:
        return {"separated": True, "direction": "higher", "min_last_gap": hi_g, "late_ls": list(eff_ls)}
    if lo_ok:
        return {"separated": True, "direction": "lower", "min_last_gap": lo_g, "late_ls": list(eff_ls)}
    return {"separated": False, "direction": "none", "min_last_gap": max(hi_g, lo_g), "late_ls": list(eff_ls)}


class KloostermanSymbolicEngine(BaseSymbolicTriageEngine):
    """Certify `K1`--`K7` exact algebraic obstructions, positive controls, and `Foil 2`."""

    @staticmethod
    def analyse(horizon_l: int = 7) -> Dict[str, object]:
        return KloostermanSymbolicEngine.run(horizon_l=horizon_l)

    @staticmethod
    def run(horizon_l: int = 7) -> Dict[str, object]:
        cyc = verify_cyclotomic_kloosterman_exact(horizon_l=horizon_l)
        z8_ap: Tuple[int, ...] = build_strict_ballot_and_stopping_system(3, 1, 8, excise_poles=True)["aper_z"]  # type: ignore[assignment]
        z10_ap: Tuple[int, ...] = build_strict_ballot_and_stopping_system(3, 1, 10, excise_poles=True)["aper_z"]  # type: ignore[assignment]
        p50_v = (
            int(verify_kloosterman_5050_equipartition(z8_ap, 2, 8, "trivial")["parseval_5050_viols"])
            + int(verify_kloosterman_5050_equipartition(z8_ap, 2, 8, "chi_8")["parseval_5050_viols"])
            + int(verify_kloosterman_5050_equipartition(z10_ap, 6, 10, "trivial")["parseval_5050_viols"])
            + int(verify_kloosterman_5050_equipartition(z10_ap, 6, 10, "chi_8")["parseval_5050_viols"])
        )
        k2_v = int(cyc["chi_m4_viols"]) + p50_v
        z11_raw: Tuple[int, ...] = build_strict_ballot_and_stopping_system(3, 1, 11, excise_poles=False)["raw_z"]  # type: ignore[assignment]
        k3_11 = 0 if abs(kloosterman_eval_pair(z11_raw, 3, 2, 11, "trivial")) < 1e-12 else 1
        k3_v = int(cyc["k3_inv_viols"]) + int(cyc["k3_free_viols"]) + k3_11
        sal = sympy_verify_salie_identities(HYPERBOLIC_PRIMES_R10)
        k6_v = int(sal["weil_viols"]) + int(sal["salie_closed_viols"]) + int(sal["sympy_salie_viols"])

        def _chk_k4(p_val: int) -> int:
            fp = default_modp_freq_pairs(p_val)["qr"]
            r0 = eval_cross_step_hyperbolic_modp(z10_ap, 3, 1, p_val, fp, salie_twist=False)
            r1 = eval_cross_step_hyperbolic_modp(z10_ap, 3, 1, p_val, fp, salie_twist=True)
            return int(r0["k4_collapse_viols"]) + int(r1["k4_collapse_viols"])

        k4_v = sum(map(_chk_k4, HYPERBOLIC_PRIMES_R10))
        o1 = extract_deep_orbit_states(3, 1, 703)
        o9 = extract_deep_orbit_states(3, 9, 9 * 703)
        o27 = extract_deep_orbit_states(3, 27, 27 * 703)

        def _chk_k5_p(p_val: int) -> int:
            fp = default_modp_freq_pairs(p_val)["qr"]
            def _gap(o_a: Dict[str, object], o_b: Dict[str, object], c_b: int, tw: bool) -> int:
                ra = eval_cross_step_hyperbolic_modp(o_a["odd_states"], 3, 1, p_val, fp, salie_twist=tw)  # type: ignore[arg-type]
                rb = eval_cross_step_hyperbolic_modp(o_b["odd_states"], 3, c_b, p_val, fp, salie_twist=tw, c_rescale=c_b)  # type: ignore[arg-type]
                sa = eval_syracuse_step_hyperbolic_modp(o_a["syr_pairs"], 3, 1, p_val, fp, salie_twist=tw)  # type: ignore[arg-type]
                sb = eval_syracuse_step_hyperbolic_modp(o_b["syr_pairs"], 3, c_b, p_val, fp, salie_twist=tw, c_rescale=c_b)  # type: ignore[arg-type]
                ok1 = abs(float(ra["mean_abs_excess"]) - float(rb["mean_abs_excess"])) < 1e-10
                ok2 = abs(float(sa["mean_abs_excess"]) - float(sb["mean_abs_excess"])) < 1e-10
                ok3 = (not tw) or abs(float(sa["mean_re_excess"]) - float(sb["mean_re_excess"])) < 1e-10
                return 0 if (ok1 and ok2 and ok3) else 1

            return _gap(o1, o9, 9, False) + _gap(o1, o9, 9, True) + _gap(o1, o27, 27, False) + _gap(o1, o27, 27, True)

        k5_syr_v = int(o1["syr_exact_viols"]) + int(o9["syr_exact_viols"]) + int(o27["syr_exact_viols"])
        k5_f3_v = sum(map(_chk_k5_p, HYPERBOLIC_PRIMES_R10))
        # Verify alpha_L^{(c)} mod p covariance vs z_L^{(c)} mod p non-covariance.
        s1_8 = build_strict_ballot_and_stopping_system(3, 1, 8, excise_poles=False)
        s9_8 = build_strict_ballot_and_stopping_system(3, 9, 8, excise_poles=False)
        p_t = 7
        a1 = tuple(map(lambda zm: (zm[0] * (1 << 8) * pow(3 ** zm[1], -1, p_t)) % p_t, zip(s1_8["raw_z"], s1_8["raw_m"])))  # type: ignore[arg-type]
        a9 = tuple(map(lambda zm: (zm[0] * (1 << 8) * pow(3 ** zm[1], -1, p_t)) % p_t, zip(s9_8["raw_z"], s9_8["raw_m"])))  # type: ignore[arg-type]
        k5_alpha_ok = set(map(lambda x: (9 * x) % p_t, a1)) == set(a9)
        k5_z_breaks = set(map(lambda x: (9 * x) % p_t, s1_8["raw_z"])) != set(s9_8["raw_z"])  # type: ignore[arg-type]
        k5_v = k5_syr_v + k5_f3_v + (0 if k5_alpha_ok else 1)

        f2_8 = build_strict_ballot_and_stopping_system(5, 1, 8, excise_poles=False)
        f2_p5 = eval_cross_step_hyperbolic_modp(f2_8["aper_z"], 5, 1, 5, default_modp_freq_pairs(5)["qr"])  # type: ignore[arg-type]
        f2_mod4_a3 = set(map(lambda z: z & 3, z8_ap))
        f2_mod4_a5 = set(map(lambda z: z & 3, f2_8["aper_z"]))  # type: ignore[arg-type]
        foil2_sep = bool(float(f2_p5["pole_frac"]) == 0.0 and f2_mod4_a3 != f2_mod4_a5)
        k1_v = int(cyc["k1_rescale_viols"])
        fft_v = int(cyc["fft_err_viols"])
        tot_v = k1_v + k2_v + k3_v + k4_v + k5_v + k6_v + fft_v
        return {
            "exact_viols": tot_v, "k1_rescale_viols": k1_v, "k2_parseval_viols": k2_v,
            "k3_free_depth_viols": k3_v, "k4_collapse_viols": k4_v, "k5_foil3_viols": k5_v,
            "k5_alpha_covariant": k5_alpha_ok, "k5_z_breaks_cov": k5_z_breaks,
            "k6_weil_salie_viols": k6_v, "fft_vs_direct_viols": fft_v,
            "max_cyclo_fft_err": float(cyc["max_cyclo_fft_err"]), "max_salie_err": float(sal["max_salie_err"]),
            "has_sympy": bool(cyc["has_sympy"]), "ranks_v4": cyc["ranks_v4"], "ranks_v6": cyc["ranks_v6"],
            "foil2_separated": foil2_sep, "positive_controls_ok": bool(tot_v == 0 and foil2_sep),
        }


class Mod2LKloostermanSalieEngine:
    """Pillar 1: Mod-`2^L` Kloosterman and `chi_8` Salie sums on `full_z`, `low_z`, `out_x_odd`."""

    @staticmethod
    def run(cfg: KloostermanHyperbolicConfig) -> Dict[str, object]:
        ls = tuple(range(cfg.min_l, cfg.max_l + 1))
        series: Dict[Tuple[str, str, str], Dict[str, Dict[int, float]]] = {}
        planch_viols = [0]
        snap_last: Dict[str, Dict[str, object]] = {}

        def _run_l(_u: None, lh: int) -> None:
            sys_cache: Dict[Tuple[int, int], Dict[str, object]] = {}
            def _get_s(a_v: int, c_v: int) -> Dict[str, object]:
                key = (a_v, c_v)
                if key not in sys_cache:
                    sys_cache[key] = build_strict_ballot_and_stopping_system(a_v, c_v, lh, excise_poles=True)
                return sys_cache[key]

            pos_d = _get_s(3, 1)
            pos_z: Tuple[int, ...] = pos_d["aper_z"]  # type: ignore[assignment]
            pos_low: Tuple[int, ...] = pos_d["low_aper_z"]  # type: ignore[assignment]
            pos_x: Tuple[int, ...] = _odd_part_states(pos_d["aper_x"], lh)  # type: ignore[arg-type]
            m16_z = sample_mod16_ballot_random(pos_z, lh, cfg.seed + 31 * lh)
            m16_low = sample_mod16_ballot_random(pos_low, lh, cfg.seed + 61 * lh)
            m16_x = sample_mod16_ballot_random(pos_x, lh, cfg.seed + 97 * lh)
            rnd_z = _sample_plain_odd(lh, len(pos_z), cfg.seed + 131 * lh)
            entries: List[Tuple[str, int, str, Tuple[int, ...]]] = []

            def _add_sys(_u2: None, spec: Tuple[str, int, int, int]) -> None:
                lbl, a_v, c_v, resc = spec
                sd = _get_s(a_v, c_v)
                entries.append((lbl, resc, "full_z", sd["aper_z"]))  # type: ignore[arg-type]
                entries.append((lbl, resc, "low_z", sd["low_aper_z"]))  # type: ignore[arg-type]
                entries.append((lbl, resc, "out_x_odd", _odd_part_states(sd["aper_x"], lh)))  # type: ignore[arg-type]
                return None

            reduce(_add_sys, _TREE_MAPS, None)
            entries.extend((
                ("mod16_ballot_rand", 1, "full_z", m16_z),
                ("mod16_ballot_rand", 1, "low_z", m16_low),
                ("mod16_ballot_rand", 1, "out_x_odd", m16_x),
                ("rand_odd", 1, "full_z", rnd_z),
            ))
            lin_cache: Dict[Tuple[int, int, str, str], float] = {}

            def _eval_ent(_u3: None, ent: Tuple[str, int, str, Tuple[int, ...]]) -> None:
                lbl, resc, proj, zs = ent
                src_key = (lbl.replace("_resc", ""), proj)
                def _eval_cm(_u4: None, cm: str) -> None:
                    ckey = (lh, len(zs), proj, cm)
                    lin_ov: Optional[float] = None
                    if lbl.endswith("_resc") and (lbl.replace("_resc", ""), cm) in lin_cache:  # type: ignore[operator]
                        pass
                    if not zs:
                        return None
                    res = kloosterman_spike_deflation_metrics(zs, lh, c_rescale=resc, char_mode=cm, lin_odd_peak_override=lin_ov)
                    planch_viols[0] += int(round(res["plancherel_viols"]))
                    _ = (ckey, src_key)
                    def _rec_m(_u5: None, mname: str) -> None:
                        series.setdefault((proj, cm, mname), {}).setdefault(lbl, {})[lh] = float(res[mname])
                        return None

                    reduce(_rec_m, _P1_METRICS, None)
                    if lh == cfg.max_l and lbl in ("3x+1", "3x-1_exc", "3x-1_resc", "3x+5_resc", "3x+17_resc", "Foil3_c9_resc", "mod16_ballot_rand"):
                        snap_last.setdefault(f"{proj}:{cm}", {})[lbl] = {
                            "defl": round(res["odd_deflation_ratio"], 5),
                            "odd_pk": round(res["odd_sum_peak"], 5),
                            "ray_abs": round(res["ray_abs_mean"], 5),
                            "ray_im": round(res["ray_im_mean"], 5),
                            "diag_abs": round(res["diag_abs_mean"], 5),
                            "planch": round(res["plancherel_cxl"], 5),
                        }
                    return None

                reduce(_eval_cm, ("trivial", "chi_8"), None)
                return None

            reduce(_eval_ent, entries, None)
            return None

        reduce(_run_l, ls, None)
        late_nonfree = tuple(filter(lambda lh: lh >= max(10, cfg.max_l - 6) and lh not in _FREE_DEPTHS, ls))
        late_all = tuple(filter(lambda lh: lh >= max(10, cfg.max_l - 4), ls))
        seps: List[Dict[str, object]] = []

        def _chk_sep(_u: None, kv: Tuple[Tuple[str, str, str], Dict[str, Dict[int, float]]]) -> None:
            (proj, cm, mname), by_s = kv
            eff_ls = late_nonfree if proj == "full_z" else late_all
            out = _check_monotone_sep(by_s, _P1_FOIL_LABELS, eff_ls)
            if bool(out["separated"]):
                seps.append({"proj": proj, "char_mode": cm, "metric": mname, **out})
            return None

        reduce(_chk_sep, series.items(), None)
        return {
            "survived": len(seps) > 0, "separation_count": len(seps),
            "separations": seps, "plancherel_viols": planch_viols[0],
            "snapshot_max_l": snap_last,
        }


class TreeModPHyperbolicEngine:
    """Pillar 2: Mod-`p` single-step and leaf-to-output hyperbolic sums on `C_L^{aper}`."""

    @staticmethod
    def run(cfg: KloostermanHyperbolicConfig) -> Dict[str, object]:
        ls = tuple(range(cfg.min_l, cfg.max_l + 1))
        series: Dict[Tuple[int, str, str], Dict[str, Dict[int, float]]] = {}
        k4_viols = [0]
        snap_last: Dict[str, Dict[str, object]] = {}

        def _run_l(_u: None, lh: int) -> None:
            maps_d = dict(map(lambda mac: (mac[0], build_strict_ballot_and_stopping_system(mac[1], mac[2], lh, excise_poles=True)), _P2_MAPS))
            pos_z: Tuple[int, ...] = maps_d["3x+1"]["aper_z"]  # type: ignore[assignment]
            m16_z = sample_mod16_ballot_random(pos_z, lh, cfg.seed + 173 * lh)

            def _run_p(_u2: None, p_val: int) -> None:
                fmap = default_modp_freq_pairs(p_val)
                def _rec(chan: str, lbl: str, val: float) -> None:
                    series.setdefault((p_val, chan, "val"), {}).setdefault(lbl, {})[lh] = val

                def _eval_map(lbl: str, a_v: int, c_v: int, zs: Sequence[int], xs: Sequence[int], low_z: Sequence[int], resc: int, tag: str) -> None:
                    def _do_fq(_u3: None, fq_tw: Tuple[str, bool]) -> None:
                        fq_k, tw = fq_tw
                        fps = fmap[fq_k]
                        r_f = eval_cross_step_hyperbolic_modp(zs, a_v, c_v, p_val, fps, salie_twist=tw, c_rescale=resc)
                        k4_viols[0] += int(r_f["k4_collapse_viols"])
                        s_pfx = f"{fq_k}_{'sal' if tw else 'klo'}"
                        _rec(f"2A_full_z:{s_pfx}:abs", tag, float(r_f["mean_abs_excess"]))
                        _rec(f"2A_full_z:{s_pfx}:im", tag, float(r_f["mean_im_excess"]))
                        if low_z:
                            r_lo = eval_cross_step_hyperbolic_modp(low_z, a_v, c_v, p_val, fps, salie_twist=tw, c_rescale=resc)
                            k4_viols[0] += int(r_lo["k4_collapse_viols"])
                            _rec(f"2A_low_z:{s_pfx}:abs", tag, float(r_lo["mean_abs_excess"]))
                        if xs:
                            r_zx = eval_pair_hyperbolic_modp(zs, xs, p_val, fps, salie_twist=tw, c_rescale=resc)
                            _rec(f"2B_z_to_x:{s_pfx}:abs", tag, float(r_zx["mean_abs_excess"]))
                        if lh == cfg.max_l and p_val in (7, 11, 29) and fq_k == "qr" and not tw and tag in ("3x+1", "3x-1_exc", "3x-1_exc_resc", "3x+17", "Foil3_c9_resc", "mod16_ballot_rand"):
                            snap_last.setdefault(f"p={p_val}", {})[tag] = {
                                "full_abs": round(float(r_f["mean_abs_excess"]), 5),
                                "low_abs": round(float(r_lo["mean_abs_excess"]), 5) if low_z else 0.0,
                                "zx_abs": round(float(r_zx["mean_abs_excess"]), 5) if xs else 0.0,
                            }
                        return None

                    reduce(_do_fq, product(("qr", "nqr"), (False, True)), None)

                def _one_m(_u4: None, mac: Tuple[str, int, int]) -> None:
                    lbl, a_v, c_v = mac
                    sd = maps_d[lbl]
                    _eval_map(lbl, a_v, c_v, sd["aper_z"], sd["aper_x"], sd["low_aper_z"], 1, lbl)  # type: ignore[arg-type]
                    if a_v == 3 and c_v != 1 and (c_v % p_val) != 0:
                        _eval_map(lbl, a_v, c_v, sd["aper_z"], sd["aper_x"], sd["low_aper_z"], c_v, f"{lbl}_resc")  # type: ignore[arg-type]
                    return None

                reduce(_one_m, _P2_MAPS, None)
                _eval_map("mod16_ballot_rand", 3, 1, m16_z, (), (), 1, "mod16_ballot_rand")
                return None

            reduce(_run_p, cfg.primes, None)
            return None

        reduce(_run_l, ls, None)
        late_ls = tuple(filter(lambda lh: lh >= max(10, cfg.max_l - 4), ls))
        seps: List[Dict[str, object]] = []

        def _chk(_u: None, kv: Tuple[Tuple[int, str, str], Dict[str, Dict[int, float]]]) -> None:
            (p_val, chan, _m), by_s = kv
            if chan.startswith("2B_z_to_x"):
                comps: List[str] = []
            else:
                comps = ["mod16_ballot_rand"]

            def _add_comp(_u2: None, lc: Tuple[str, int]) -> None:
                lbl, c_v = lc
                if (c_v % p_val) != 0:
                    comps.append(lbl)
                    if f"{lbl}_resc" in by_s:
                        comps.append(f"{lbl}_resc")
                return None

            reduce(_add_comp, _P2_FOIL_BASE, None)
            out = _check_monotone_sep(by_s, comps, late_ls)
            if bool(out["separated"]):
                seps.append({"p": p_val, "channel": chan, **out})
            return None

        reduce(_chk, series.items(), None)
        return {"survived": len(seps) > 0, "separation_count": len(seps), "separations": seps, "k4_collapse_viols": k4_viols[0], "snapshot_max_l": snap_last}


class DeepOrbitHyperbolicEngine:
    """Pillar 3: Deep trajectories (`L in [6B, 21B]`) across 9 champions, 17 foils, and nulls."""

    @staticmethod
    def run(cfg: KloostermanHyperbolicConfig) -> Dict[str, object]:
        champs = tuple(map(lambda xs: (xs[1], extract_deep_orbit_states(3, 1, xs[0])), CANONICAL_CHAMPIONS_9))
        foils = tuple(map(lambda acxg: (acxg[3], acxg[4], extract_deep_orbit_states(acxg[0], acxg[1], acxg[2])), _P3_FOILS))
        syr_viols = sum(map(lambda t: int(t[1]["syr_exact_viols"]), champs)) + sum(map(lambda t: int(t[2]["syr_exact_viols"]), foils))
        seps: List[Dict[str, object]] = []
        snap_p: Dict[str, Dict[str, float]] = {}

        def _run_p(_u: None, p_val: int) -> None:
            fmap = default_modp_freq_pairs(p_val)
            null_r1 = tuple(map(lambda nm_o: sample_matched_orbit_null_modp(nm_o[1]["odd_states"], 1, p_val, cfg.seed + 1009 * p_val + len(nm_o[0])), champs))  # type: ignore[arg-type]

            def _eval_chan(_u2: None, cfg_c: Tuple[str, str, bool]) -> None:
                chan_k, fq_k, tw = cfg_c
                fps = fmap[fq_k]
                def _score_o(o_d: Dict[str, object], resc: int = 1) -> Tuple[float, float]:
                    a_v, c_v = int(o_d["a_val"]), int(o_d["c_val"])
                    if chan_k == "3A_single":
                        r = eval_cross_step_hyperbolic_modp(o_d["odd_states"], a_v, c_v, p_val, fps, salie_twist=tw, c_rescale=resc)  # type: ignore[arg-type]
                    elif chan_k == "3B_syr_step":
                        r = eval_syracuse_step_hyperbolic_modp(o_d["syr_pairs"], a_v, c_v, p_val, fps, salie_twist=tw, c_rescale=resc)  # type: ignore[arg-type]
                    else:
                        xy = o_d["lag1_y_pairs"]  # type: ignore[assignment]
                        r = eval_pair_hyperbolic_modp(tuple(map(lambda t: t[0], xy)), tuple(map(lambda t: t[1], xy)), p_val, fps, salie_twist=tw, c_rescale=resc)  # type: ignore[arg-type]
                    return (float(r["mean_abs_excess"]), float(r["mean_weil_z"]))

                ch_vals = tuple(map(lambda t: _score_o(t[1], 1), champs))
                ch_deep = tuple(map(lambda t: _score_o(t[1], 1), filter(lambda t: int(t[1]["b_bits"]) >= 26, champs)))
                fl_vals: List[float] = []
                def _add_f(_u3: None, ft: Tuple[str, str, Dict[str, object]]) -> None:
                    _lbl, fam, od = ft
                    c_v = int(od["c_val"])
                    if fam == "5x+1" or (c_v % p_val) == 0:
                        return None
                    fl_vals.append(_score_o(od, 1)[0])
                    if c_v != 1:
                        fl_vals.append(_score_o(od, c_v)[0])
                    return None

                reduce(_add_f, foils, None)
                if chan_k == "3A_single":
                    nl_vals = tuple(map(lambda nd: float(eval_cross_step_hyperbolic_modp(nd["null_r1_states"], 3, 1, p_val, fps, salie_twist=tw)["mean_abs_excess"]), null_r1))  # type: ignore[arg-type]
                elif chan_k == "3B_syr_step":
                    nl_vals = tuple(map(lambda nd: float(eval_syracuse_step_hyperbolic_modp(nd["null_haar_syr_pairs"], 3, 1, p_val, fps, salie_twist=tw)["mean_abs_excess"]), null_r1))  # type: ignore[arg-type]
                else:
                    nl_vals = ()
                all_other = tuple(fl_vals) + nl_vals
                ch_abs = tuple(map(lambda t: t[0], ch_vals))
                ch_z = tuple(map(lambda t: t[1], ch_deep))
                d_abs = tuple(map(lambda t: t[0], ch_deep))
                if all_other and d_abs:
                    hi_gap = min(d_abs) - max(all_other)
                    lo_gap = min(all_other) - max(d_abs)
                    best_gap = max(hi_gap, lo_gap)
                    if best_gap >= 1e-3 and (sum(ch_z) / float(len(ch_z))) >= 2.5:
                        seps.append({"p": p_val, "channel": chan_k, "freq": fq_k, "salie": tw, "gap": best_gap, "deep_mean_z": sum(ch_z) / float(len(ch_z))})
                if p_val in (7, 11, 29) and fq_k == "qr" and not tw and chan_k == "3B_syr_step":
                    snap_p[f"p={p_val}"] = {
                        "champ_min": round(min(ch_abs), 5), "champ_max": round(max(ch_abs), 5),
                        "foil_min": round(min(fl_vals), 5) if fl_vals else 0.0,
                        "foil_max": round(max(fl_vals), 5) if fl_vals else 0.0,
                        "null_haar_max": round(max(nl_vals), 5) if nl_vals else 0.0,
                    }
                return None

            reduce(_eval_chan, product(("3A_single", "3B_syr_step", "3C_lag1"), ("qr", "nqr"), (False, True)), None)
            return None

        reduce(_run_p, cfg.primes, None)
        return {"survived": len(seps) > 0, "separation_count": len(seps), "separations": seps, "syr_exact_viols": syr_viols, "snapshot_3B_qr_klo": snap_p}


class KloostermanHyperbolicAnalyzer(BaseRoundTriageAnalyzer):
    """Unified Round 10 facade covering `K1`--`K7` and all three Kloosterman/hyperbolic pillars."""

    domain_name: str = "kloosterman_hyperbolic_analysis"

    def _default_config(self) -> KloostermanHyperbolicConfig:
        return KloostermanHyperbolicConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        return self.run(config)  # type: ignore[arg-type]

    def run(self, config: Optional[KloostermanHyperbolicConfig] = None) -> Dict[str, object]:
        cfg = config if config is not None else self._config
        sym = KloostermanSymbolicEngine.run(horizon_l=7)
        p1 = Mod2LKloostermanSalieEngine.run(cfg) if cfg.mode in ("kloosterman-2adic", "all") else None
        p2 = TreeModPHyperbolicEngine.run(cfg) if cfg.mode in ("tree-modp", "all") else None
        p3 = DeepOrbitHyperbolicEngine.run(cfg) if cfg.mode in ("orbit-modp", "all") else None
        survived = int(bool(p1 and p1["survived"])) + int(bool(p2 and p2["survived"])) + int(bool(p3 and p3["survived"]))
        tot_v = (
            int(sym["exact_viols"])
            + (int(p1["plancherel_viols"]) if p1 else 0)
            + (int(p2["k4_collapse_viols"]) if p2 else 0)
            + (int(p3["syr_exact_viols"]) if p3 else 0)
        )
        return {
            "domain": self.domain_name,
            "mode": cfg.mode,
            "min_l": cfg.min_l,
            "max_l": cfg.max_l,
            "verdict": "CANDIDATE_SURVIVED_AUDIT_REQUIRED" if survived > 0 else "KILLED_FULL_FOIL_MATRIX",
            "survived_pillars": survived,
            "exact_viols": tot_v,
            "k1_rescale_viols": int(sym["k1_rescale_viols"]),
            "k2_parseval_viols": int(sym["k2_parseval_viols"]),
            "k3_free_depth_viols": int(sym["k3_free_depth_viols"]),
            "k4_collapse_viols": int(sym["k4_collapse_viols"]) + (int(p2["k4_collapse_viols"]) if p2 else 0),
            "k5_foil3_viols": int(sym["k5_foil3_viols"]),
            "k6_weil_salie_viols": int(sym["k6_weil_salie_viols"]),
            "positive_controls_ok": bool(sym["positive_controls_ok"]),
            "foil2_separated": bool(sym["foil2_separated"]),
            "collatz_conjecture_closed": False,
            "symbolic": sym,
            "pillar1_mod2l": p1,
            "pillar2_tree_modp": p2,
            "pillar3_orbit_modp": p3,
        }

# APAF Bioinformatics | kloosterman_hyperbolic_analysis.py | Approved | 2026-12-22
