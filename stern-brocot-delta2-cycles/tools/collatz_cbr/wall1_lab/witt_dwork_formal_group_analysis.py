"""Three-pillar Round 13 campaign: Witt vectors, Dwork exponentials, & formal-group logs.

Certifies `K1`--`K7` (`WittDworkFormalGroupSymbolicEngine`), truncated `W_k(F_2)` (`k <= 14`)
and `W_k(F_5)` (`k = 4`) ghost/carry-defect profiles on unwrapped cones (`L > B`) and deep
trajectories (`WittGhostConeOrbitEngine`), overconvergent Dwork exponential sums and orbit
products for `p in {2, 3, 5}` (`DworkExponentialEngine`), and non-tautological formal-group
curvature discrepancies (`Gm`, Honda height-2 `F_{h=2}^{(p)}`, minimal elliptic `E_{17a1}`)
plus global `2^L`-wrap Iwasawa horizon discrepancies (`FormalGroupDiscrepancyEngine`).
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain, product
import random
from typing import Dict, Optional, Sequence, Tuple

from .ax_katz_poly_ops import sample_mod16_binom_random_cone, vp_int
from .bit_circuit_proof_ops import sample_mod16_matched_random_cone, strict_ballot_survivor_cone
from .coding_delsarte_ops import complement_code, zs_to_codewords
from .covering_system_ops import build_strict_ballot_and_stopping_system, sample_ballot2_random_survivors
from .dwork_formal_group_ops import (
    DWORK_PREC_BY_P,
    DWORK_PRIMES,
    FORMAL_GROUP_NAMES,
    build_planted_dwork_fg_controls,
    dwork_cross_sum_stats,
    dwork_exp_sum_stats,
    dwork_theta_eval,
    dwork_zeta_p,
    formal_group_log_eval,
    formal_group_step_discrepancies,
    iwasawa_log_p,
    verify_dwork_k2_identities,
    verify_formal_group_k3_identities,
    zpi_mul,
    zpi_pow,
    zpi_sub,
    zpi_val_pi,
)
from .kloosterman_2adic_ops import sample_mod16_ballot_random
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    BaseSymbolicTriageEngine,
    CANONICAL_APER_FOILS_4,
    CANONICAL_CHAMPIONS_9,
    DEEP_PRIMITIVE_FOILS_4,
    FOIL2_CONTROL,
    FOIL3_SCALED_CONTROLS,
    mean_float,
    sample_sequence_seeded,
)
from .witt_vector_ops import (
    HAS_SYMPY,
    build_planted_witt_control,
    sympy_verify_witt2_polynomials,
    verify_witt_k1_identities,
    witt2_carry_defect_profile,
    witt2_collatz_multilinear_coeffs,
    witt5_coords_and_ghost,
)

WITT_DWORK_FG_MODE_CHOICES: Tuple[str, ...] = (
    "symbolic", "witt-ghost", "dwork-exp", "formal-group", "all",
)
_CONE_MAPS: Tuple[Tuple[str, int, int, bool], ...] = (
    ("3x+1", 3, 1, False),
    ("3x-1_exc", 3, -1, True),
    ("3x+5", 3, 5, True),
    ("3x+13", 3, 13, True),
    ("3x+17", 3, 17, True),
    ("3x-23", 3, -23, True),
    ("3x+25", 3, 25, True),
    ("3x+211", 3, 211, True),
    ("3x+257", 3, 257, True),
    ("Foil3_c9", 3, 9, True),
    ("5x+1", 5, 1, True),
)
_A3_FOIL_LABELS: Tuple[str, ...] = (
    "3x-1_exc", "3x+5", "3x+13", "3x+17", "3x-23", "3x+25", "3x+211", "3x+257", "Foil3_c9",
)
_TREE_A3_FOIL_LABELS: Tuple[str, ...] = _A3_FOIL_LABELS
_NULL_LABELS_CONE: Tuple[str, ...] = ("mod16_rand", "mod16_binom_rand")
_NULL_LABELS_TREE: Tuple[str, ...] = ("mod16_ballot_rand", "ballot2_rand")


def _exclude_p_div_c(label: str, c_val: int, p: int) -> bool:
    return p > 2 and (c_val % p) == 0 and label != "5x+1"


def _label_c_map() -> Dict[str, int]:
    return dict(map(lambda m: (m[0], m[2]), _CONE_MAPS))


def _syracuse_odd_states(a_val: int, c_val: int, x0: int, max_steps: int) -> Tuple[int, ...]:
    """Trace up to `max_steps` distinct positive odd Syracuse states."""
    def _step(acc: Tuple[Tuple[int, ...], frozenset, bool], _i: int) -> Tuple[Tuple[int, ...], frozenset, bool]:
        states, seen, ok = acc
        if not ok:
            return acc
        y = a_val * states[-1] + c_val
        if y <= 0:
            return (states, seen, False)
        nxt = y >> vp_int(y, 2)
        if nxt <= 0 or nxt in seen:
            return (states, seen, False)
        return (states + (nxt,), seen | frozenset((nxt,)), True)

    return reduce(_step, range(max_steps), ((int(x0),), frozenset((int(x0),)), True))[0]


def _matched_random_odd_states(ref_states: Sequence[int], seed: int) -> Tuple[int, ...]:
    rng = random.Random(seed)
    return tuple(map(lambda x: (1 << max(2, x.bit_length() - 1)) | (rng.getrandbits(max(1, x.bit_length() - 2)) << 1) | 1, ref_states))


def _strictly_separated_from_band(pos_v: float, band: Sequence[float], tol: float = 1e-6) -> bool:
    if not band:
        return False
    return (pos_v > max(band) + tol) or (pos_v < min(band) - tol)


def _orbit_corpus(seed: int, max_steps: int = 48) -> Tuple[Tuple[Tuple[str, int, int, Tuple[int, ...]], ...], Tuple[Tuple[str, int, int, Tuple[int, ...]], ...], Tuple[Tuple[str, int, int, Tuple[int, ...]], ...]]:
    champs = tuple(
        map(lambda p: (p[1], 3, 1, _syracuse_odd_states(3, 1, p[0], max_steps)), CANONICAL_CHAMPIONS_9)
    )
    f_raw = tuple(
        map(lambda f: (f[3], f[0], f[1], _syracuse_odd_states(f[0], f[1], f[2], max_steps)),
            CANONICAL_APER_FOILS_4 + DEEP_PRIMITIVE_FOILS_4 + FOIL3_SCALED_CONTROLS)
    )
    f_strip = tuple(
        map(lambda f: (f[3] + "_strip", 3, 1, tuple(map(lambda x: x // f[1], _syracuse_odd_states(f[0], f[1], f[2], max_steps)))),
            FOIL3_SCALED_CONTROLS)
    )
    f_f2 = ((FOIL2_CONTROL[3], FOIL2_CONTROL[0], FOIL2_CONTROL[1], _syracuse_odd_states(FOIL2_CONTROL[0], FOIL2_CONTROL[1], FOIL2_CONTROL[2], max_steps)),)
    foils = f_raw + f_strip + f_f2
    nulls = tuple(
        map(lambda idx: (f"rnd_{idx}", 3, 1, _matched_random_odd_states(champs[min(idx, len(champs) - 1)][3], seed + 97 * idx)), range(5))
    )
    return (champs, foils, nulls)


@dataclass(frozen=True)
class WittDworkFormalGroupConfig:
    """Immutable configuration for Round 13 Witt/Dwork/formal-group triage."""

    mode: str = "all"
    max_k: int = 14
    min_l: int = 6
    max_l: int = 16
    max_b: int = 14
    seed: int = 42


class WittDworkFormalGroupSymbolicEngine(BaseSymbolicTriageEngine):
    """Certify `K1`--`K7` exact algebraic obstructions and planted positive controls."""

    @staticmethod
    def analyse(horizon_l: int = 10) -> Dict[str, object]:
        k1 = verify_witt_k1_identities(k=6)
        k1_sym = sympy_verify_witt2_polynomials(max_k_general=4, max_k_collatz=6)
        k2 = verify_dwork_k2_identities()
        k3 = verify_formal_group_k3_identities()
        p_witt = build_planted_witt_control(k=8)
        p_dwork = build_planted_dwork_fg_controls()

        # K4: wrapped L <= B complement equality S_{B, L}^{(-1)} == ~S_{B, L}^{(+1)}.
        z_p_wrap = strict_ballot_survivor_cone(3, 1, 6, 6, excise_cycles=False)
        z_n_wrap = strict_ballot_survivor_cone(3, -1, 6, 6, excise_cycles=False)
        k4_compl_viols = int(set(zs_to_codewords(z_n_wrap)) != set(complement_code(zs_to_codewords(z_p_wrap), 5)))

        # K5: Foil 3 raw (c = 9) shifts v_3 by k_0 = 2 and Foil 2 (5x+1) separates on p=5 / Witt.
        s_pos = build_strict_ballot_and_stopping_system(3, 1, horizon_l, excise_poles=True)
        s_neg = build_strict_ballot_and_stopping_system(3, -1, horizon_l, excise_poles=True)
        s_f3 = build_strict_ballot_and_stopping_system(3, 9, horizon_l, excise_poles=True)
        s_f2 = build_strict_ballot_and_stopping_system(5, 1, horizon_l, excise_poles=True)
        k5_pdiv_viols = int(not bool(s_f3["partition_ok"]) or not bool(s_pos["partition_ok"]) or not bool(s_neg["partition_ok"]))
        f3_mod3_sep = any(map(lambda z: (z % 9) == 0, s_f3["aper_z"])) or (
            mean_float(tuple(map(lambda z: float(vp_int(z, 3)), s_f3["aper_z"])))
            != mean_float(tuple(map(lambda z: float(vp_int(z, 3)), s_pos["aper_z"])))
        )

        # K6: confirm 2^L-wrap breaks odd-c invariance on cross-sum and Iwasawa L_p.
        cs_pos = dwork_cross_sum_stats(s_pos["aper_z"][:32], s_pos["aper_x"][:32], 1, 1, 3, 8)["sum_elem"]
        cs_neg = dwork_cross_sum_stats(s_neg["aper_z"][:32], s_neg["aper_x"][:32], 1, 1, 3, 8)["sum_elem"]
        iw_pos = tuple(map(lambda i: (iwasawa_log_p(s_pos["aper_x"][i], 2, 10) - iwasawa_log_p(s_pos["aper_z"][i], 2, 10)) % 1024, range(min(16, len(s_pos["aper_z"])))))
        iw_neg = tuple(map(lambda i: (iwasawa_log_p(s_neg["aper_x"][i], 2, 10) - iwasawa_log_p(s_neg["aper_z"][i], 2, 10)) % 1024, range(min(16, len(s_neg["aper_z"])))))
        k6_breaks = (cs_pos != cs_neg) or (iw_pos != iw_neg)

        # Foil 2 (5x+1) separation on Witt multilinear and p=5 Dwork sums.
        d5_pos = dwork_exp_sum_stats(s_pos["aper_z"][:32], 1, 5, 6)["sum_elem"]
        d5_f2 = dwork_exp_sum_stats(s_f2["aper_z"][:32], 1, 5, 6)["sum_elem"]
        foil2_sep = bool(k1["foil2_witt_separated"]) and (d5_pos != d5_f2)

        k1_viols = int(k1["k1_witt_viols"]) + int(k1_sym["viols"])
        k2_viols = int(k2["k2_dwork_viols"])
        k3_viols = int(k3["k3_fg_viols"])
        exact_viols = k1_viols + k2_viols + k3_viols + k4_compl_viols + k5_pdiv_viols
        return {
            "has_sympy": bool(HAS_SYMPY),
            "exact_viols": exact_viols,
            "k1_witt_viols": k1_viols,
            "k1_sympy_term_counts": k1_sym.get("general_term_counts", ()),
            "k2_dwork_viols": k2_viols,
            "k2d_mod4_mirage_verified": bool(k2["k2d_mod4_mirage_verified"]),
            "k3_fg_viols": k3_viols,
            "k4_compl_viols": k4_compl_viols,
            "k5_pdiv_viols": k5_pdiv_viols,
            "k6_wrap_breaks_cov": bool(k6_breaks),
            "positive_controls_ok": bool(p_witt["positive_control_ok"]) and bool(p_dwork["dwork_planted_ok"]),
            "foil2_separated": bool(foil2_sep),
            "foil3_mod3_separated": bool(f3_mod3_sep),
            "planted_witt": p_witt,
            "planted_dwork": p_dwork,
        }

    @classmethod
    def run(cls, horizon_l: int = 10) -> Dict[str, object]:
        return cls.analyse(horizon_l=horizon_l)


class WittGhostConeOrbitEngine:
    """Pillar 1: Unreduced `W_k(F_2)` (`k <= 14`) & `W_4(F_5)` cone and orbit triage."""

    @staticmethod
    def _cone_stats(zs: Sequence[int], a_val: int, c_val: int, k_hi: int, seed: int) -> Dict[str, float]:
        if not zs:
            return {"n": 0.0, "v2_sn_k8": 0.0, "v2_def_k8": 0.0, "gamma_k8": 0.0, "v2_sn_khi": 0.0, "w5_nz": 0.0}
        sample_8 = sample_sequence_seeded(zs, 96, seed=seed)
        sample_hi = sample_sequence_seeded(zs, 48, seed=seed + 17)
        p8 = tuple(map(lambda z: witt2_carry_defect_profile(z, a_val, c_val, 8), sample_8))
        phi = tuple(map(lambda z: witt2_carry_defect_profile(z, a_val, c_val, k_hi), sample_hi))
        w5 = tuple(map(lambda z: float(witt5_coords_and_ghost(z, 4)["nz_frac"]), sample_hi))
        return {
            "n": float(len(zs)),
            "v2_sn_k8": round(mean_float(tuple(map(lambda d: float(d["mean_v2_sn"]), p8))), 5),
            "v2_def_k8": round(mean_float(tuple(map(lambda d: float(d["mean_v2_defect"]), p8))), 5),
            "gamma_k8": round(mean_float(tuple(map(lambda d: float(d["mean_gamma"]), p8))), 5),
            "v2_sn_khi": round(mean_float(tuple(map(lambda d: float(d["mean_v2_sn"]), phi))), 5),
            "w5_nz": round(mean_float(w5), 5),
        }

    @staticmethod
    def _slices(max_b: int) -> Tuple[Tuple[int, int], ...]:
        bs = tuple(filter(lambda b: b <= max_b, (6, 8, 10, 12, 14)))
        cands = tuple(chain.from_iterable(map(lambda b: map(lambda l: (b, l), (b + 4, 2 * b, 3 * b, 4 * b, 5 * b)), bs)))
        return tuple(filter(lambda bl: bl[1] > bl[0] and bl[1] <= 72 and len(strict_ballot_survivor_cone(3, 1, bl[0], bl[1], excise_cycles=False)) >= 5, cands))

    @classmethod
    def run(cls, cfg: WittDworkFormalGroupConfig) -> Dict[str, object]:
        # 1A: unwrapped cones L > B
        k_hi = min(14, max(8, int(cfg.max_k)))
        slices = cls._slices(cfg.max_b)
        ml_k6 = dict(map(lambda m: (m[0], int(witt2_collatz_multilinear_coeffs(m[1], m[2], 6)["total_monomials"])), _CONE_MAPS))

        def _eval_slice(bl: Tuple[int, int]) -> Dict[str, object]:
            b_v, l_v = bl
            pos_z = strict_ballot_survivor_cone(3, 1, b_v, l_v, excise_cycles=False)
            rows: Dict[str, Dict[str, float]] = {}
            reduce(
                lambda _u, m: rows.__setitem__(
                    m[0],
                    cls._cone_stats(strict_ballot_survivor_cone(m[1], m[2], b_v, l_v, excise_cycles=m[3]), m[1], m[2], k_hi, cfg.seed + b_v * 31 + l_v),
                ),
                _CONE_MAPS,
                None,
            )
            q_comp = complement_code(zs_to_codewords(pos_z), max(1, b_v - 1))
            z_comp = tuple(map(lambda q: (1 << b_v) + 2 * q + 1, q_comp))
            rows["comp_q"] = cls._cone_stats(z_comp, 3, 1, k_hi, cfg.seed + 3)
            rows["mod16_rand"] = cls._cone_stats(sample_mod16_matched_random_cone(pos_z, b_v, cfg.seed + b_v + l_v), 3, 1, k_hi, cfg.seed + 5)
            rows["mod16_binom_rand"] = cls._cone_stats(sample_mod16_binom_random_cone(pos_z, b_v, cfg.seed + b_v * 7 + l_v), 3, 1, k_hi, cfg.seed + 7)
            return {"b": b_v, "l": l_v, "rows": rows}

        slice_recs = tuple(map(_eval_slice, slices))
        metrics = ("v2_sn_k8", "v2_def_k8", "gamma_k8", "v2_sn_khi", "w5_nz")
        late_slices = tuple(filter(lambda r: int(r["b"]) >= min(10, cfg.max_b), slice_recs))

        def _count_sep_cone(metric: str) -> Tuple[str, int, int]:
            def _is_sep(rec: Dict[str, object]) -> int:
                rows = rec["rows"]  # type: ignore[assignment]
                pv = float(rows["3x+1"][metric])  # type: ignore[index]
                band = tuple(
                    map(
                        lambda lbl: float(rows[lbl][metric]),  # type: ignore[index]
                        filter(lambda lbl: float(rows[lbl]["n"]) > 0, _A3_FOIL_LABELS + _NULL_LABELS_CONE + ("comp_q",)),  # type: ignore[index]
                    )
                )
                return int(_strictly_separated_from_band(pv, band))

            n_sep = sum(map(_is_sep, late_slices))
            return (metric, n_sep, len(late_slices))

        cone_sep = tuple(map(_count_sep_cone, metrics))
        p1a_survived = any(map(lambda t: t[2] >= 2 and t[1] == t[2], cone_sep))

        # 1B: deep trajectories
        champs, foils, nulls = _orbit_corpus(cfg.seed, max_steps=44)

        def _orb_stats(rec: Tuple[str, int, int, Tuple[int, ...]]) -> Dict[str, object]:
            lbl, av, cv, states = rec
            s8 = sample_sequence_seeded(states, 32, seed=cfg.seed)
            shi = sample_sequence_seeded(states, 16, seed=cfg.seed + 19)
            p8 = tuple(map(lambda x: witt2_carry_defect_profile(x, av, cv, 8), s8))
            phi = tuple(map(lambda x: witt2_carry_defect_profile(x, av, cv, k_hi), shi))
            w5 = tuple(map(lambda x: float(witt5_coords_and_ghost(x, 4)["nz_frac"]), shi))
            return {
                "label": lbl,
                "a_val": av,
                "c_val": cv,
                "n_states": len(states),
                "v2_sn_k8": round(mean_float(tuple(map(lambda d: float(d["mean_v2_sn"]), p8))), 5),
                "v2_def_k8": round(mean_float(tuple(map(lambda d: float(d["mean_v2_defect"]), p8))), 5),
                "gamma_k8": round(mean_float(tuple(map(lambda d: float(d["mean_gamma"]), p8))), 5),
                "v2_sn_khi": round(mean_float(tuple(map(lambda d: float(d["mean_v2_sn"]), phi))), 5),
                "w5_nz": round(mean_float(w5), 5),
            }

        c_rows = tuple(map(_orb_stats, champs))
        f_rows = tuple(map(_orb_stats, foils))
        n_rows = tuple(map(_orb_stats, nulls))
        a3_f_rows = tuple(filter(lambda r: int(r["a_val"]) == 3, f_rows))

        def _orb_sep(metric: str) -> Tuple[str, bool, Tuple[float, float], Tuple[float, float]]:
            cv = tuple(map(lambda r: float(r[metric]), c_rows))
            fv = tuple(map(lambda r: float(r[metric]), a3_f_rows))
            sep = (max(cv) < min(fv) - 1e-6) or (min(cv) > max(fv) + 1e-6)
            return (metric, sep, (min(cv), max(cv)), (min(fv), max(fv)))

        orb_sep = tuple(map(_orb_sep, metrics))
        p1b_survived = any(map(lambda t: t[1], orb_sep))
        return {
            "pillar_survived": bool(p1a_survived or p1b_survived),
            "p1a_survived": bool(p1a_survived),
            "p1b_survived": bool(p1b_survived),
            "k_hi": k_hi,
            "n_slices": len(slice_recs),
            "ml_k6_total_monomials": ml_k6,
            "cone_sep": cone_sep,
            "sample_cone_last": slice_recs[-1] if slice_recs else None,
            "orb_sep": orb_sep,
            "champ_orbits": c_rows,
            "foil_orbits": f_rows,
            "null_orbits": n_rows,
        }


class DworkExponentialEngine:
    """Pillar 2: Overconvergent Dwork sums, `2^L`-wrap cross-sums, and orbit products."""

    @classmethod
    def run(cls, cfg: WittDworkFormalGroupConfig) -> Dict[str, object]:
        c_map = _label_c_map()
        horizons = tuple(range(cfg.min_l, cfg.max_l + 1))
        late_ls = set(horizons[-min(4, len(horizons)):])

        def _eval_horizon(l_val: int) -> Dict[str, object]:
            rows: Dict[str, Dict[str, object]] = {}

            def _map_metrics(lbl: str, zs: Sequence[int], xs: Sequence[int]) -> Dict[str, object]:
                z_s = sample_sequence_seeded(zs, 128, seed=cfg.seed + l_val, preserve_order=True)
                x_s = sample_sequence_seeded(xs, 128, seed=cfg.seed + l_val, preserve_order=True)
                out: Dict[str, object] = {}
                reduce(
                    lambda _u, p: out.__setitem__(
                        f"p{p}",
                        {
                            "sum_vp": float(dwork_exp_sum_stats(z_s, 1, p, DWORK_PREC_BY_P[p])["v_p"]),
                            "pert_vp": float(dwork_exp_sum_stats(z_s, 1, p, DWORK_PREC_BY_P[p])["pert_v_p"]),
                            "cross_vp": float(dwork_cross_sum_stats(z_s, x_s, 1, 1, p, DWORK_PREC_BY_P[p])["v_p"]),
                        },
                    ),
                    DWORK_PRIMES,
                    None,
                )
                return out

            def _do_map(m: Tuple[str, int, int, bool]) -> None:
                lbl, av, cv, exc = m
                sys_m = build_strict_ballot_and_stopping_system(av, cv, l_val, excise_poles=exc)
                rows[lbl] = _map_metrics(lbl, sys_m["aper_z"], sys_m["aper_x"])  # type: ignore[arg-type]
                if lbl == "3x+1":
                    z_ref = sys_m["aper_z"]
                    r1 = sample_mod16_ballot_random(z_ref, l_val, cfg.seed + 13 * l_val)  # type: ignore[arg-type]
                    rows["mod16_ballot_rand"] = _map_metrics("mod16_ballot_rand", r1, sys_m["aper_x"])  # type: ignore[arg-type]
                    valid_m4 = tuple(sorted(set(map(lambda z: z & 15, z_ref))))  # type: ignore[arg-type]
                    r2 = sample_ballot2_random_survivors(4, valid_m4, l_val, len(z_ref), cfg.seed + 29 * l_val)  # type: ignore[arg-type]
                    rows["ballot2_rand"] = _map_metrics("ballot2_rand", r2, sys_m["aper_x"])  # type: ignore[arg-type]
                return None

            reduce(lambda _u, m: _do_map(m), _CONE_MAPS, None)
            return {"l": l_val, "rows": rows}

        h_recs = tuple(map(_eval_horizon, horizons))
        late_recs = tuple(filter(lambda r: int(r["l"]) in late_ls, h_recs))

        def _tree_sep_spec(spec: Tuple[int, str]) -> Tuple[str, int, int]:
            p, key = spec
            pk_key = f"p{p}"
            f_labels = tuple(
                filter(
                    lambda lbl: not _exclude_p_div_c(lbl, c_map.get(lbl, 1), p),
                    _TREE_A3_FOIL_LABELS,
                )
            ) + _NULL_LABELS_TREE

            def _is_sep(rec: Dict[str, object]) -> int:
                rows = rec["rows"]  # type: ignore[assignment]
                pv = float(rows["3x+1"][pk_key][key])  # type: ignore[index]
                band = tuple(map(lambda lbl: float(rows[lbl][pk_key][key]), f_labels))  # type: ignore[index]
                return int(_strictly_separated_from_band(pv, band))

            return (f"{pk_key}_{key}", sum(map(_is_sep, late_recs)), len(late_recs))

        tree_sep = tuple(map(_tree_sep_spec, product(DWORK_PRIMES, ("sum_vp", "pert_vp", "cross_vp"))))
        p2a_survived = any(map(lambda t: t[2] >= 2 and t[1] == t[2], tree_sep))

        # 2B: deep trajectory Dwork orbit products
        champs, foils, nulls = _orbit_corpus(cfg.seed, max_steps=44)

        def _orb_dwork(rec: Tuple[str, int, int, Tuple[int, ...]]) -> Dict[str, object]:
            lbl, av, cv, states = rec
            st = states[:32]
            out: Dict[str, object] = {"label": lbl, "a_val": av, "c_val": cv, "n_states": len(st)}

            def _one_p(_u: None, p: int) -> None:
                pk = DWORK_PREC_BY_P[p]
                mod_p = p ** pk
                zeta = dwork_zeta_p(p, pk)
                one = (1,) + (0,) * (len(zeta) - 1)
                prod_v = reduce(lambda acc, x: zpi_mul(acc, dwork_theta_eval(x, p, pk), p, mod_p), st, one)
                z_sum = zpi_pow(zeta, sum(st) % p, p, mod_p)
                diff_v = zpi_val_pi(zpi_sub(prod_v, z_sum, mod_p), p, pk)["v_p"]
                fq_mean = mean_float(tuple(map(lambda x: float(min(pk, vp_int(x - (x ** p), p))) if (x - (x ** p)) != 0 else float(pk), st)))
                out[f"p{p}_prod_vp"] = float(diff_v)
                out[f"p{p}_fq_mean"] = round(fq_mean, 5)
                return None

            reduce(_one_p, DWORK_PRIMES, None)
            return out

        c_rows = tuple(map(_orb_dwork, champs))
        f_rows = tuple(map(_orb_dwork, foils))
        n_rows = tuple(map(_orb_dwork, nulls))

        def _orb_sep(spec: Tuple[int, str]) -> Tuple[str, bool]:
            p, k_suf = spec
            key = f"p{p}_{k_suf}"
            f_sub = tuple(filter(lambda r: int(r["a_val"]) == 3 and not _exclude_p_div_c(str(r["label"]), int(r["c_val"]), p), f_rows))
            cv = tuple(map(lambda r: float(r[key]), c_rows))
            fv = tuple(map(lambda r: float(r[key]), f_sub))
            return (key, (max(cv) < min(fv) - 1e-6) or (min(cv) > max(fv) + 1e-6))

        orb_sep = tuple(map(_orb_sep, product(DWORK_PRIMES, ("prod_vp", "fq_mean"))))
        p2b_survived = any(map(lambda t: t[1], orb_sep))
        return {
            "pillar_survived": bool(p2a_survived or p2b_survived),
            "p2a_survived": bool(p2a_survived),
            "p2b_survived": bool(p2b_survived),
            "n_horizons": len(h_recs),
            "tree_sep": tree_sep,
            "sample_tree_last": h_recs[-1] if h_recs else None,
            "orb_sep": orb_sep,
            "champ_orbits": c_rows,
            "foil_orbits": f_rows,
            "null_orbits": n_rows,
        }


class FormalGroupDiscrepancyEngine:
    """Pillar 3: Non-tautological formal-group step discrepancies and `2^L`-wrap Iwasawa logs."""

    @classmethod
    def run(cls, cfg: WittDworkFormalGroupConfig) -> Dict[str, object]:
        # 3A: deep trajectories across Gm, Honda_h2, Elliptic_17a1 and p in {2, 3, 5}.
        champs, foils, nulls = _orbit_corpus(cfg.seed, max_steps=36)

        def _orb_fg(rec: Tuple[str, int, int, Tuple[int, ...]]) -> Dict[str, object]:
            lbl, av, cv, states = rec
            st = states[:-1][:24] if len(states) > 1 else states[:1]
            out: Dict[str, object] = {"label": lbl, "a_val": av, "c_val": cv, "n_steps": len(st)}

            def _do_fg_p(_u: None, pair: Tuple[str, int]) -> None:
                fg, p = pair
                pk = DWORK_PREC_BY_P[p]
                mod_p = p ** pk
                ds = tuple(map(lambda x: formal_group_step_discrepancies(x, av, cv, fg, p, pk), st))
                sum_step = sum(map(lambda d: int(d["d_step"]), ds)) % mod_p
                vp_sum = float(pk if sum_step == 0 else min(pk, vp_int(sum_step, p)))
                mean_vp = mean_float(tuple(map(lambda d: float(d["vp_step"]), ds)))
                tag = f"{fg}_p{p}"
                out[f"{tag}_mean_vp"] = round(mean_vp, 5)
                out[f"{tag}_sum_vp"] = vp_sum
                return None

            reduce(_do_fg_p, product(FORMAL_GROUP_NAMES, DWORK_PRIMES), None)
            return out

        c_rows = tuple(map(_orb_fg, champs))
        f_rows = tuple(map(_orb_fg, foils))
        n_rows = tuple(map(_orb_fg, nulls))

        def _orb_sep(spec: Tuple[str, int, str]) -> Tuple[str, bool]:
            fg, p, suf = spec
            key = f"{fg}_p{p}_{suf}"
            f_sub = tuple(filter(lambda r: int(r["a_val"]) == 3 and not _exclude_p_div_c(str(r["label"]), int(r["c_val"]), p), f_rows))
            cv = tuple(map(lambda r: float(r[key]), c_rows))
            fv = tuple(map(lambda r: float(r[key]), f_sub))
            return (key, (max(cv) < min(fv) - 1e-6) or (min(cv) > max(fv) + 1e-6))

        orb_sep = tuple(map(_orb_sep, product(FORMAL_GROUP_NAMES, DWORK_PRIMES, ("mean_vp", "sum_vp"))))
        p3a_survived = any(map(lambda t: t[1], orb_sep))

        # 3B: unclamped C_L^{aper} global 2^L-wrap Iwasawa horizon discrepancies and log_F sums.
        c_map = _label_c_map()
        horizons = tuple(range(cfg.min_l, cfg.max_l + 1))
        late_ls = set(horizons[-min(4, len(horizons)):])

        def _eval_h(l_val: int) -> Dict[str, object]:
            rows: Dict[str, Dict[str, float]] = {}

            def _leaf_fg(zs: Sequence[int], xs: Sequence[int], ms: Sequence[int]) -> Dict[str, float]:
                idx = sample_sequence_seeded(tuple(range(len(zs))), 128, seed=cfg.seed + l_val, preserve_order=True)
                out: Dict[str, float] = {}

                def _one_p(_u: None, p: int) -> None:
                    pk = DWORK_PREC_BY_P[p]
                    mod_p = p ** pk
                    l2 = iwasawa_log_p(2, p, pk)
                    l3 = iwasawa_log_p(3, p, pk)
                    iw_vals = tuple(
                        map(
                            lambda i: (iwasawa_log_p(xs[i], p, pk) - iwasawa_log_p(zs[i], p, pk) + l_val * l2 - ms[i] * l3) % mod_p,
                            idx,
                        )
                    )
                    iw_vps = tuple(map(lambda v: float(pk if v == 0 else min(pk, vp_int(v, p))), iw_vals))
                    iw_sum = sum(iw_vals) % mod_p
                    scale = 4 if p == 2 else p
                    fg_sum = sum(map(lambda i: formal_group_log_eval(scale * xs[i], "Elliptic_17a1", p, pk), idx)) % mod_p
                    out[f"p{p}_iw_mean_vp"] = round(mean_float(iw_vps), 5)
                    out[f"p{p}_iw_sum_vp"] = float(pk if iw_sum == 0 else min(pk, vp_int(iw_sum, p)))
                    out[f"p{p}_e17_sum_vp"] = float(pk if fg_sum == 0 else min(pk, vp_int(fg_sum, p)))
                    return None

                reduce(_one_p, DWORK_PRIMES, None)
                return out

            def _do_map(m: Tuple[str, int, int, bool]) -> None:
                lbl, av, cv, exc = m
                sm = build_strict_ballot_and_stopping_system(av, cv, l_val, excise_poles=exc)
                rows[lbl] = _leaf_fg(sm["aper_z"], sm["aper_x"], sm["aper_m"])  # type: ignore[arg-type]
                if lbl == "3x+1":
                    z_ref = sm["aper_z"]
                    r1 = sample_mod16_ballot_random(z_ref, l_val, cfg.seed + 13 * l_val)  # type: ignore[arg-type]
                    rows["mod16_ballot_rand"] = _leaf_fg(r1, sm["aper_x"], sm["aper_m"])  # type: ignore[arg-type]
                    valid_m4 = tuple(sorted(set(map(lambda z: z & 15, z_ref))))  # type: ignore[arg-type]
                    r2 = sample_ballot2_random_survivors(4, valid_m4, l_val, len(z_ref), cfg.seed + 29 * l_val)  # type: ignore[arg-type]
                    rows["ballot2_rand"] = _leaf_fg(r2, sm["aper_x"], sm["aper_m"])  # type: ignore[arg-type]
                return None

            reduce(lambda _u, m: _do_map(m), _CONE_MAPS, None)
            return {"l": l_val, "rows": rows}

        h_recs = tuple(map(_eval_h, horizons))
        late_recs = tuple(filter(lambda r: int(r["l"]) in late_ls, h_recs))

        def _tree_sep(spec: Tuple[int, str]) -> Tuple[str, int, int]:
            p, suf = spec
            key = f"p{p}_{suf}"
            f_labels = tuple(filter(lambda lbl: not _exclude_p_div_c(lbl, c_map.get(lbl, 1), p), _TREE_A3_FOIL_LABELS)) + _NULL_LABELS_TREE

            def _is_sep(rec: Dict[str, object]) -> int:
                rows = rec["rows"]  # type: ignore[assignment]
                pv = float(rows["3x+1"][key])  # type: ignore[index]
                band = tuple(map(lambda lbl: float(rows[lbl][key]), f_labels))  # type: ignore[index]
                return int(_strictly_separated_from_band(pv, band))

            return (key, sum(map(_is_sep, late_recs)), len(late_recs))

        tree_sep = tuple(map(_tree_sep, product(DWORK_PRIMES, ("iw_mean_vp", "iw_sum_vp", "e17_sum_vp"))))
        p3b_survived = any(map(lambda t: t[2] >= 2 and t[1] == t[2], tree_sep))
        return {
            "pillar_survived": bool(p3a_survived or p3b_survived),
            "p3a_survived": bool(p3a_survived),
            "p3b_survived": bool(p3b_survived),
            "orb_sep": orb_sep,
            "tree_sep": tree_sep,
            "sample_tree_last": h_recs[-1] if h_recs else None,
            "champ_orbits": c_rows,
            "foil_orbits": f_rows,
            "null_orbits": n_rows,
        }


class WittDworkFormalGroupAnalyzer(BaseRoundTriageAnalyzer):
    """Unified Round 13 analyser for Witt vectors, Dwork exponentials, & formal-group logs."""

    domain_name = "witt_dwork_formal_group_analysis"

    def _default_config(self) -> WittDworkFormalGroupConfig:
        return WittDworkFormalGroupConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        cfg = config if isinstance(config, WittDworkFormalGroupConfig) else WittDworkFormalGroupConfig()
        sym = WittDworkFormalGroupSymbolicEngine.run(horizon_l=min(10, cfg.max_l))
        run_all = cfg.mode == "all"
        p1 = WittGhostConeOrbitEngine.run(cfg) if (run_all or cfg.mode == "witt-ghost") else None
        p2 = DworkExponentialEngine.run(cfg) if (run_all or cfg.mode == "dwork-exp") else None
        p3 = FormalGroupDiscrepancyEngine.run(cfg) if (run_all or cfg.mode == "formal-group") else None
        survived = sum(map(lambda p: int(p is not None and bool(p["pillar_survived"])), (p1, p2, p3)))
        verdict = "CANDIDATE_SURVIVED_AUDIT_REQUIRED" if survived > 0 else "KILLED_FULL_FOIL_MATRIX"
        return {
            "domain": self.domain_name,
            "mode": cfg.mode,
            "verdict": verdict,
            "survived_pillars": survived,
            "exact_viols": int(sym["exact_viols"]),
            "k1_witt_viols": int(sym["k1_witt_viols"]),
            "k2_dwork_viols": int(sym["k2_dwork_viols"]),
            "k3_fg_viols": int(sym["k3_fg_viols"]),
            "k4_compl_viols": int(sym["k4_compl_viols"]),
            "k5_pdiv_viols": int(sym["k5_pdiv_viols"]),
            "k6_wrap_breaks_cov": bool(sym["k6_wrap_breaks_cov"]),
            "positive_controls_ok": bool(sym["positive_controls_ok"]),
            "foil2_separated": bool(sym["foil2_separated"]),
            "foil3_mod3_separated": bool(sym["foil3_mod3_separated"]),
            "has_sympy": bool(sym["has_sympy"]),
            "collatz_conjecture_closed": False,
            "symbolic": sym,
            "pillar1_witt_ghost": p1,
            "pillar2_dwork_exp": p2,
            "pillar3_formal_group": p3,
        }

    def run(self, config: Optional[WittDworkFormalGroupConfig] = None) -> Dict[str, object]:
        return self._run_engine(config if config is not None else self._config)


__all__ = (
    "DworkExponentialEngine",
    "FormalGroupDiscrepancyEngine",
    "WITT_DWORK_FG_MODE_CHOICES",
    "WittDworkFormalGroupAnalyzer",
    "WittDworkFormalGroupConfig",
    "WittDworkFormalGroupSymbolicEngine",
    "WittGhostConeOrbitEngine",
)

# APAF Bioinformatics | witt_dwork_formal_group_analysis.py | Approved | 2026-12-22
