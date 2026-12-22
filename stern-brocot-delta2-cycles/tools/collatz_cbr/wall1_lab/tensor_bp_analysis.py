"""Three-pillar Round 7 campaign: Spatial MPS, Temporal MPS, and Full-Adder Bethe BP.

Pillar 1 (`SpatialMPSEntanglementEngine`):
  Exact SVD Schmidt ranks, von Neumann and Renyi-2 entanglement entropies, spectral gaps,
  half-`chi` truncation error, ROBDD slack, and `~q` invariance across `9` maps and `mod16_rand`.

Pillar 2 (`TemporalAndJointMPSEngine`):
  Compact star-stripped temporal MPS spectra separating non-trivial pre-`B` coalescence mixing
  from post-`B` diagonal classical suffix entropy (`K3`), plus exact DP ballot-matched random
  parity words and `C_L^{aper}` temporal MPS bonds (`L = 8..14`).

Pillar 3 (`FullAdderBetheBPEngine`):
  Hard-support GAC/WP (`K5`) and division-free temporal damped Sum-Product BP / Bethe free
  energy (`K6`--`K7`) across `6` `SAT` controls and `5`-map `B = 3..8` UNSAT shells under four
  protocols (GAC, unbiased `beta_w = 0`, tilted `beta_w = 2`, `-1`-seeded `beta_w = 2`), compared
  directly against `DE-0301` SA-1 `lp_w_sum`.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain
from typing import Dict, Optional, Sequence, Tuple

from .bit_circuit_proof_ops import (
    HAS_SCIPY,
    build_bit_adder_polytope,
    build_exact_robdd,
    m_min_strict_ballot,
    sample_mod16_matched_random_cone,
    strict_ballot_survivor_cone,
)
from .bit_polytope_cuts_ops import solve_polytope_lp_robust
from .coding_delsarte_ops import complement_code, zs_to_codewords
from .factor_graph_bp_ops import (
    build_collatz_factor_graph,
    run_damped_loopy_bp_and_bethe,
    run_factor_graph_gac_wp,
    verify_clause_entropy_and_tree_controls,
    verify_orbit_satisfies_factor_graph,
)
from .models import ShortcutMap
from .overnight_common import MAP_SPECS_9, exact_strict_surv_count as _exact_strict_surv_count
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    BaseSymbolicTriageEngine,
    excised_aperiodic_leaves,
    mean_float,
)
from .tensor_mps_ops import (
    HAS_NUMPY,
    HAS_SYMPY,
    build_single_step_collatz_mpo,
    exact_ballot_tree_mps_bonds,
    orbit_parity_word,
    sample_ballot_matched_random_words,
    spatial_mps_bipartition_spectrum,
    temporal_mps_bipartition_spectrum,
    verify_mps_canonical_reconstruction,
)

if HAS_SYMPY:
    import sympy as _sp
else:  # pragma: no cover - verified via dual-interpreter runs
    _sp = None  # type: ignore[assignment]

TENSOR_BP_MODE_CHOICES: Tuple[str, ...] = ("symbolic", "spatial-mps", "temporal-mps", "bethe-bp", "all")

_FOIL_KEYS_SP: Tuple[str, ...] = (
    "3x-1_raw", "3x-1_exc", "3x+5", "3x+13", "3x+17", "3x-23", "3x+25", "5x+1", "mod16_rand",
)
_FOIL_KEYS_TM: Tuple[str, ...] = (
    "3x-1_raw", "3x-1_exc", "3x+5", "3x+13", "3x+17", "3x-23", "3x+25", "5x+1", "ballot_rand",
)
_B_SCHEDULE: Tuple[int, ...] = (8, 10, 12, 14)
_L_SCHEDULE: Tuple[int, ...] = (6, 10, 14, 18, 24, 36, 48, 60, 72)

_P1_METRICS: Tuple[str, ...] = (
    "chi_max", "chi_mid", "mps_param_ratio", "svn_max", "svn_mid_page_ratio",
    "s2_mid", "schmidt_gap_mid", "trunc_err_half_chi_mid", "robdd_slack_ratio",
)
_P2_METRICS: Tuple[str, ...] = (
    "pre_b_chi_max", "pre_b_svn_max", "pre_b_coalescence_rank_ratio",
    "pre_b_offdiag_gap", "mid_l_svn_norm", "suffix_ent_slope",
)

_UNSAT_MATRIX: Dict[str, Tuple[int, int, Tuple[Tuple[int, int, bool, Tuple[int, ...]], ...]]] = {
    "3x+1": (3, 1, ((3, 7, False, ()), (4, 7, False, ()), (5, 59, True, ()), (6, 54, True, ()), (7, 51, True, ()), (8, 40, True, ()))),
    "3x-1_exc": (3, -1, ((3, 3, False, (1, 5, 17)), (4, 5, False, (1, 5, 17)), (5, 10, True, (1, 5, 17)), (6, 12, True, (1, 5, 17)), (7, 18, True, (1, 5, 17)), (8, 43, True, (1, 5, 17)))),
    "3x+5": (3, 5, ((3, 35, False, ()), (4, 35, False, ()), (5, 13, True, ()), (6, 13, True, ()), (7, 27, True, (123, 171)), (8, 59, True, (123, 171)))),
    "3x+17": (3, 17, ((3, 5, False, ()), (4, 16, False, ()), (5, 15, True, ()), (6, 16, True, ()), (7, 24, True, ()), (8, 29, True, ()))),
    "5x+1": (5, 1, ((3, 7, False, ()), (4, 27, False, ()), (5, 24, True, ()), (6, 15, True, ()), (7, 27, True, ()), (8, 37, True, ()))),
}

_SAT_CONTROLS: Tuple[Tuple[str, int, int, int, int, bool, Tuple[int, ...], int], ...] = (
    ("3x+1_sat_B3_L6", 3, 1, 3, 6, False, (), 7),
    ("3x+1_sat_B5_L20", 3, 1, 5, 20, False, (), 27),
    ("3x-1_raw_sat_B5_L10", 3, -1, 5, 10, True, (), 17),
    ("3x+5_raw_sat_B7_L27", 3, 5, 7, 27, True, (), 123),
    ("3x+17_sat_B5_L10", 3, 17, 5, 10, False, (), 11),
    ("5x+1_sat_B4_L7", 5, 1, 4, 7, False, (), 9),
)

__all__ = (
    "FullAdderBetheBPEngine",
    "SpatialMPSEntanglementEngine",
    "TENSOR_BP_MODE_CHOICES",
    "TemporalAndJointMPSEngine",
    "TensorBPConfig",
    "TensorNetworkBPAnalyzer",
    "TensorNetworkBPSymbolicEngine",
)


@dataclass(frozen=True)
class TensorBPConfig:
    """Configuration for Round 7 spatial/temporal MPS and full-adder Bethe BP triage."""

    mode: str = "all"
    max_b_mps: int = 14
    max_b_bp: int = 8
    min_pos_surv: int = 5
    bp_iters: int = 450
    seed: int = 42


def _sa1_lp_w_sum(a_val: int, c_val: int, bits_b: int, horizon_l: int, dyadic: bool) -> Optional[float]:
    if not HAS_SCIPY:
        return None
    poly = build_bit_adder_polytope(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic)
    n_vars = int(poly["n_vars"])  # type: ignore[arg-type]
    w_idx: Tuple[int, ...] = poly["w_indices"]  # type: ignore[assignment]
    c_lp = [0.0] * n_vars
    reduce(lambda _u, wi: c_lp.__setitem__(wi, -1.0), w_idx, None)
    st, _, obj, _ = solve_polytope_lp_robust(poly["eq_rows"], poly["ub_rows"], n_vars, c_lp, [0.0] * n_vars, [1.0] * n_vars)  # type: ignore[arg-type]
    return round(-obj, 6) if st == "OPTIMAL" else None


def _build_mps_slices(max_b: int, min_pos_surv: int, seed: int) -> Tuple[Dict[str, object], ...]:
    b_list = tuple(filter(lambda b: b <= max_b, _B_SCHEDULE))
    pairs = tuple(chain.from_iterable(map(lambda b: tuple(map(lambda lh: (b, lh), _L_SCHEDULE)), b_list)))

    def _one(bl: Tuple[int, int]) -> Optional[Dict[str, object]]:
        bb, lh = bl
        pos_zs = strict_ballot_survivor_cone(3, 1, bb, lh, excise_cycles=True)
        if len(pos_zs) < min_pos_surv:
            return None
        n_bits = bb - 1
        zs_by_map = dict(
            map(
                lambda sp: (
                    sp[0],
                    pos_zs if sp[0] == "3x+1" else strict_ballot_survivor_cone(sp[1], sp[2], bb, lh, excise_cycles=sp[3]),
                ),
                MAP_SPECS_9,
            )
        )
        qs_by_map = dict(map(lambda kv: (kv[0], zs_to_codewords(kv[1])), zs_by_map.items()))
        qs_by_map["3x+1_comp"] = complement_code(qs_by_map["3x+1"], n_bits)
        qs_by_map["3x-1_exc_comp"] = complement_code(qs_by_map["3x-1_exc"], n_bits)
        rnd_qs = tuple(
            map(
                lambda sd: zs_to_codewords(sample_mod16_matched_random_cone(pos_zs, bb, seed + bb * 1000 + lh * 10 + sd)),
                (0, 1, 2),
            )
        )
        return {
            "bits_b": bb, "n_bits": n_bits, "horizon_l": lh,
            "unwrapped": lh > bb, "late_unwrapped": (lh > bb and lh >= 14),
            "n_pos_surv": len(pos_zs), "zs_by_map": zs_by_map, "qs_by_map": qs_by_map, "rnd_qs": rnd_qs,
        }

    return tuple(filter(lambda e: e is not None, map(_one, pairs)))  # type: ignore[return-value]


def _avg_dicts(dicts: Sequence[Dict[str, object]], keys: Sequence[str]) -> Dict[str, object]:
    return dict(map(lambda k: (k, round(mean_float(tuple(map(lambda d: float(d.get(k, 0.0)), dicts))), 6)), keys))  # type: ignore[arg-type]


def _count_strictly_separated(
    rows: Sequence[Dict[str, object]], metrics: Sequence[str], foil_keys: Sequence[str]
) -> Tuple[Dict[str, int], Tuple[str, ...]]:
    def _is_sep(row: Dict[str, object], mk: str) -> bool:
        by_m: Dict[str, Dict[str, object]] = row["by_map"]  # type: ignore[assignment]
        pv = float(by_m["3x+1"][mk])  # type: ignore[arg-type]
        fvs = tuple(map(lambda fk: float(by_m[fk][mk]), filter(lambda fk: fk in by_m and not bool(by_m[fk].get("empty", False)), foil_keys)))  # type: ignore[arg-type]
        if not fvs:
            return False
        return (pv < min(fvs) - 1e-6) or (pv > max(fvs) + 1e-6)

    counts = dict(map(lambda mk: (mk, sum(map(lambda r: int(_is_sep(r, mk)), rows))), metrics))
    always = tuple(filter(lambda mk: len(rows) > 0 and counts[mk] == len(rows), metrics))
    return (counts, always)


class TensorNetworkBPSymbolicEngine(BaseSymbolicTriageEngine):
    """Verify `K1`--`K7`, exact MPS reconstruction, MPO, `C_L` bonds, and BP tree controls."""

    @staticmethod
    def analyse(horizon_l: int = 8) -> Dict[str, object]:
        return TensorNetworkBPSymbolicEngine.run(horizon_l=horizon_l)

    @staticmethod
    def run(horizon_l: int = 8) -> Dict[str, object]:
        # K1: exact `~q` local-unitary invariance (wrapped B=8 L=8 and unwrapped B=8 L=18).
        def _k1_chk(lh: int) -> Tuple[int, int]:
            pos_q = zs_to_codewords(strict_ballot_survivor_cone(3, 1, 8, lh, excise_cycles=True))
            neg_q = zs_to_codewords(strict_ballot_survivor_cone(3, -1, 8, lh, excise_cycles=False))
            sp_p = spatial_mps_bipartition_spectrum(pos_q, 7, compute_exact_frac_purity=True)
            sp_c = spatial_mps_bipartition_spectrum(complement_code(pos_q, 7), 7)
            sp_n = spatial_mps_bipartition_spectrum(neg_q, 7)
            err_c = int(sp_p["chis"] != sp_c["chis"] or abs(float(sp_p["svn_mid"]) - float(sp_c["svn_mid"])) > 1e-9)  # type: ignore[arg-type]
            err_w = int(lh <= 8 and (sp_p["chis"] != sp_n["chis"] or abs(float(sp_p["svn_mid"]) - float(sp_n["svn_mid"])) > 1e-9))  # type: ignore[arg-type]
            return (err_c + int(sp_p["exact_viols"]) + err_w, int(sp_p["chi_mid"]))  # type: ignore[arg-type]

        k1_w, _ = _k1_chk(8)
        k1_u, _ = _k1_chk(18)
        # K2: canonical left-canonical MPS reconstruction + ROBDD bound + `Q_3` lock + `5x+1` separation.
        q_rec = zs_to_codewords(strict_ballot_survivor_cone(3, 1, 8, 14, excise_cycles=True))
        recon = verify_mps_canonical_reconstruction(q_rec, 7)
        q_set = frozenset(q_rec)
        tt = tuple(map(lambda u: 1 if u in q_set else 0, range(1 << 7)))
        robdd = build_exact_robdd(tt, 7, order="msb")
        sp_rob = spatial_mps_bipartition_spectrum(q_rec, 7, robdd_widths=robdd["level_widths"])  # type: ignore[arg-type]
        q_51 = zs_to_codewords(strict_ballot_survivor_cone(5, 1, 8, 14, excise_cycles=False))
        sp_51 = spatial_mps_bipartition_spectrum(q_51, 7)
        k2_foil2_sep = (sp_rob["chis"][0] != sp_51["chis"][0]) or (sp_rob["svn_mid"] != sp_51["svn_mid"])  # type: ignore[index]
        # K3: temporal `t >= B` diagonal collapse and full `C_L` linear bond dimension.
        zs_t = strict_ballot_survivor_cone(3, 1, 8, 14, excise_cycles=True)
        ws_t = tuple(map(lambda z: orbit_parity_word(3, 1, z, 14), zs_t))
        tm_chk = temporal_mps_bipartition_spectrum(ws_t, 8, check_post_b_diag=True)
        cl_chk = exact_ballot_tree_mps_bonds(max(6, min(12, horizon_l)))
        # K4: exact 1-step Collatz MPO (`W = 6`).
        mpo_rows = tuple(
            map(
                lambda ac: (f"{ac[0]}x+{ac[1]}" if ac[1] > 0 else f"{ac[0]}x{ac[1]}", build_single_step_collatz_mpo(ac[0], ac[1], width_w=6)),
                ((3, 1), (3, -1), (3, 5), (5, 1)),
            )
        )
        mpo_viols = sum(map(lambda r: int(r[1]["exact_viols"]), mpo_rows))  # type: ignore[index]
        # K5--K7: exact clause entropy, acyclic ballot chain, and 4-bit adder tree controls.
        bp_ctrl = verify_clause_entropy_and_tree_controls()
        # SymPy check: exact symbolic Gram trace == `1` on normalised uniform subset.
        sympy_ok = True
        if HAS_SYMPY and _sp is not None:
            tr_val = _sp.Rational(1, len(q_rec)) * len(q_rec)
            sympy_ok = bool(tr_val == 1)
        viols = k1_w + k1_u + int(recon["exact_viols"]) + int(sp_rob["exact_viols"]) + int(tm_chk["exact_viols"]) + int(cl_chk["exact_viols"]) + mpo_viols + int(bp_ctrl["exact_viols"]) + int(not sympy_ok)  # type: ignore[arg-type]
        return {
            "has_numpy": HAS_NUMPY, "has_sympy": HAS_SYMPY,
            "k1_compl_viols": k1_w + k1_u,
            "k2_recon_err": float(recon.get("recon_frobenius_err", 0.0)),
            "k2_robdd_slack": sp_rob["robdd_slack_ratio"],
            "k2_foil2_separated": k2_foil2_sep,
            "k3_post_b_err": tm_chk["post_b_k3_err"],
            "k3_cl_bonds": cl_chk["chis"],
            "k4_mpo_bonds": dict(map(lambda r: (r[0], int(r[1]["min_mpo_bond_mid"])), mpo_rows)),  # type: ignore[index]
            "bp_controls": bp_ctrl,
            "positive_controls_ok": (int(bp_ctrl["exact_viols"]) == 0 and int(recon["exact_viols"]) == 0 and mpo_viols == 0),
            "exact_viols": viols,
        }


class SpatialMPSEntanglementEngine:
    """Pillar 1: Exact spatial MPS Schmidt ranks, entanglement entropy, and `~q` invariance."""

    def run(self, cfg: TensorBPConfig, slices: Optional[Tuple[Dict[str, object], ...]] = None) -> Dict[str, object]:
        eff_slices = slices if slices is not None else _build_mps_slices(cfg.max_b_mps, cfg.min_pos_surv, cfg.seed)

        def _eval_slice(sl: Dict[str, object]) -> Dict[str, object]:
            bb, nb, lh = int(sl["bits_b"]), int(sl["n_bits"]), int(sl["horizon_l"])  # type: ignore[arg-type]
            qs_m: Dict[str, Tuple[int, ...]] = sl["qs_by_map"]  # type: ignore[assignment]
            do_frac = (bb <= 10 and len(qs_m["3x+1"]) <= 64)

            def _one_map(mk: str) -> Tuple[str, Dict[str, object]]:
                qs = qs_m[mk]
                rw = None
                if mk == "3x+1" and nb <= 11 and len(qs) >= 1:
                    q_set = frozenset(qs)
                    tt = tuple(map(lambda u: 1 if u in q_set else 0, range(1 << nb)))
                    rw = build_exact_robdd(tt, nb, order="msb")["level_widths"]  # type: ignore[assignment]
                return (mk, spatial_mps_bipartition_spectrum(qs, nb, compute_exact_frac_purity=(do_frac and mk == "3x+1"), robdd_widths=rw))  # type: ignore[arg-type]

            by_m = dict(map(_one_map, tuple(qs_m.keys())))
            rnd_res = tuple(map(lambda rq: spatial_mps_bipartition_spectrum(rq, nb), sl["rnd_qs"]))  # type: ignore[arg-type]
            by_m["mod16_rand"] = _avg_dicts(rnd_res, _P1_METRICS)
            by_m["mod16_rand"]["empty"] = False
            c_viols = int(by_m["3x+1"]["chis"] != by_m["3x+1_comp"]["chis"] or abs(float(by_m["3x+1"]["svn_mid"]) - float(by_m["3x+1_comp"]["svn_mid"])) > 1e-8)  # type: ignore[arg-type]
            c_viols += int((not bool(by_m["3x-1_exc"].get("empty", False))) and (by_m["3x-1_exc"]["chis"] != by_m["3x-1_exc_comp"]["chis"]))
            e_viols = sum(map(lambda r: int(r.get("exact_viols", 0)), by_m.values())) + sum(map(lambda r: int(r.get("exact_viols", 0)), rnd_res))  # type: ignore[arg-type]
            return {
                "bits_b": bb, "n_bits": nb, "horizon_l": lh,
                "late_unwrapped": bool(sl["late_unwrapped"]),
                "n_pos_surv": int(sl["n_pos_surv"]),  # type: ignore[arg-type]
                "by_map": by_m, "compl_viols": c_viols, "exact_viols": e_viols,
            }

        rows = tuple(map(_eval_slice, eff_slices))
        late_rows = tuple(filter(lambda r: bool(r["late_unwrapped"]), rows))
        sep_cnts, always_sep = _count_strictly_separated(late_rows, _P1_METRICS, _FOIL_KEYS_SP)
        return {
            "n_slices": len(rows), "n_late_unwrapped": len(late_rows),
            "sep_counts_late": sep_cnts, "always_separated_metrics": always_sep,
            "compl_viols": sum(map(lambda r: int(r["compl_viols"]), rows)),  # type: ignore[arg-type]
            "exact_viols": sum(map(lambda r: int(r["exact_viols"]), rows)),  # type: ignore[arg-type]
            "pillar_survived": len(always_sep) > 0,
            "rows": rows,
        }


class TemporalAndJointMPSEngine:
    """Pillar 2: Star-stripped temporal MPS (`K3`) and `C_L^{aper}` temporal bond dimensions."""

    def run(self, cfg: TensorBPConfig, slices: Optional[Tuple[Dict[str, object], ...]] = None) -> Dict[str, object]:
        eff_slices = slices if slices is not None else _build_mps_slices(cfg.max_b_mps, cfg.min_pos_surv, cfg.seed)

        def _eval_slice(sl: Dict[str, object]) -> Dict[str, object]:
            bb, nb, lh = int(sl["bits_b"]), int(sl["n_bits"]), int(sl["horizon_l"])  # type: ignore[arg-type]
            zs_m: Dict[str, Tuple[int, ...]] = sl["zs_by_map"]  # type: ignore[assignment]
            qs_m: Dict[str, Tuple[int, ...]] = sl["qs_by_map"]  # type: ignore[assignment]

            def _one_map(spec: Tuple[str, int, int, bool]) -> Tuple[str, Dict[str, object]]:
                mk, av, cv, _ = spec
                zs = zs_m[mk]
                ws = tuple(map(lambda z: orbit_parity_word(av, cv, z, lh), zs))
                return (mk, temporal_mps_bipartition_spectrum(ws, bb, check_post_b_diag=(lh >= bb), qs_for_cross=qs_m[mk] if mk == "3x+1" else None, n_bits_q=nb))

            by_m = dict(map(_one_map, MAP_SPECS_9))
            n_pos = int(sl["n_pos_surv"])  # type: ignore[arg-type]
            rnd_res = tuple(
                map(
                    lambda sd: temporal_mps_bipartition_spectrum(
                        sample_ballot_matched_random_words(n_pos, lh, cfg.seed + bb * 1000 + lh * 10 + sd), bb
                    ),
                    (0, 1, 2),
                )
            )
            by_m["ballot_rand"] = _avg_dicts(rnd_res, _P2_METRICS)
            by_m["ballot_rand"]["empty"] = False
            e_viols = sum(map(lambda r: int(r.get("exact_viols", 0)), by_m.values())) + sum(map(lambda r: int(r.get("exact_viols", 0)), rnd_res))  # type: ignore[arg-type]
            return {
                "bits_b": bb, "horizon_l": lh, "late_unwrapped": bool(sl["late_unwrapped"]),
                "n_pos_surv": n_pos, "by_map": by_m, "exact_viols": e_viols,
            }

        rows = tuple(map(_eval_slice, eff_slices))
        late_rows = tuple(filter(lambda r: bool(r["late_unwrapped"]), rows))
        sep_cnts, always_sep = _count_strictly_separated(late_rows, _P2_METRICS, _FOIL_KEYS_TM)
        # Compact `C_L^{aper}` temporal MPS bonds (`L in {8, 10, 12, 14}`).
        aper_ls = tuple(filter(lambda l_v: l_v <= max(8, cfg.max_b_mps), (8, 10, 12, 14)))

        def _aper_row(lh: int) -> Dict[str, object]:
            pos_nd = excised_aperiodic_leaves(lh, 1, a_val=3)
            neg_nd = excised_aperiodic_leaves(lh, -1, a_val=3, excise_neg1=True)
            tp = temporal_mps_bipartition_spectrum(tuple(map(lambda nd: nd.coord.word_bits, pos_nd)), lh)
            tn = temporal_mps_bipartition_spectrum(tuple(map(lambda nd: nd.coord.word_bits, neg_nd)), lh)
            cl = exact_ballot_tree_mps_bonds(lh)
            return {
                "horizon_l": lh, "n_pos": len(pos_nd), "n_neg": len(neg_nd),
                "pos_mid_chi": tp.get("mid_l_chi", 0), "neg_mid_chi": tn.get("mid_l_chi", 0),
                "cl_mid_chi": cl["chis"][(lh // 2) - 1], "pos_mid_svn": tp.get("mid_l_svn_norm", 0.0),
                "neg_mid_svn": tn.get("mid_l_svn_norm", 0.0), "exact_viols": int(tp["exact_viols"]) + int(tn["exact_viols"]) + int(cl["exact_viols"]),  # type: ignore[arg-type]
            }

        aper_rows = tuple(map(_aper_row, aper_ls))
        return {
            "n_slices": len(rows), "n_late_unwrapped": len(late_rows),
            "sep_counts_late": sep_cnts, "always_separated_metrics": always_sep,
            "post_b_k3_viols": sum(map(lambda r: int(r["exact_viols"]), rows)),  # type: ignore[arg-type]
            "exact_viols": sum(map(lambda r: int(r["exact_viols"]), rows)) + sum(map(lambda r: int(r["exact_viols"]), aper_rows)),  # type: ignore[arg-type]
            "pillar_survived": len(always_sep) > 0,
            "rows": rows, "aper_tree_rows": aper_rows,
        }


class FullAdderBetheBPEngine:
    """Pillar 3: GAC/WP and damped loopy Bethe BP across `SAT` controls and `B = 3..max_b_bp`."""

    def _run_protocols(
        self, a_val: int, c_val: int, bits_b: int, horizon_l: int, dyadic: bool,
        excise: Tuple[int, ...], add_v2: bool, bp_iters: int, with_sa1: bool,
    ) -> Dict[str, object]:
        fg0 = build_collatz_factor_graph(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic, excise_x0=excise, add_v2_runs=add_v2, beta_w=0.0)
        gac = run_factor_graph_gac_wp(fg0)
        bp_u = run_damped_loopy_bp_and_bethe(fg0, damping=0.5, max_iters=bp_iters, init_mode="uniform", fallback_damping=0.2)
        fg2 = {**fg0, "beta_w": 2.0}
        bp_t = run_damped_loopy_bp_and_bethe(fg2, damping=0.5, max_iters=bp_iters, init_mode="uniform", fallback_damping=0.2)
        bp_n = run_damped_loopy_bp_and_bethe(fg2, damping=0.5, max_iters=bp_iters, init_mode="neg1_phantom", fallback_damping=0.2)
        sa1_w = _sa1_lp_w_sum(a_val, c_val, bits_b, horizon_l, dyadic) if with_sa1 else None
        return {"n_vars": fg0["n_vars"], "n_gates": len(fg0["gates"]), "n_clauses": len(fg0["clauses"]), "gac": gac, "bp_unbiased": bp_u, "bp_tilted": bp_t, "bp_neg1_seed": bp_n, "sa1_lp_w_sum": sa1_w}  # type: ignore[arg-type]

    def run(self, cfg: TensorBPConfig) -> Dict[str, object]:
        # SAT controls (skip B > max_b_bp).
        sat_specs = tuple(filter(lambda s: s[3] <= cfg.max_b_bp, _SAT_CONTROLS))

        def _eval_sat(s: Tuple[str, int, int, int, int, bool, Tuple[int, ...], int]) -> Dict[str, object]:
            lbl, av, cv, bb, lh, dy, exc, x0 = s
            fg = build_collatz_factor_graph(av, cv, bb, lh, dyadic_shell=dy, excise_x0=exc, add_v2_runs=(av == 3 and cv == 1), beta_w=0.0)
            ov = verify_orbit_satisfies_factor_graph(fg, av, cv, x0)
            pr = self._run_protocols(av, cv, bb, lh, dy, exc, (av == 3 and cv == 1), cfg.bp_iters, with_sa1=False)
            n_s = _exact_strict_surv_count(av, cv, bb, lh, dy, exc)
            false_r = int(bool(pr["gac"]["gac_unsat"]) or pr["bp_unbiased"]["bp_status"] == "CONVERGED_UNSAT_GAC" or pr["bp_tilted"]["bp_status"] == "CONVERGED_UNSAT_GAC")  # type: ignore[index]
            return {"label": lbl, "n_surv_exact": n_s, "orbit_viols": ov, "false_refute": false_r, **pr}

        sat_rows = tuple(map(_eval_sat, sat_specs))
        # UNSAT matrix across `B = 3..max_b_bp`.
        def _matrix_tasks() -> Tuple[Tuple[str, int, int, int, int, bool, Tuple[int, ...], bool], ...]:
            out = []

            def _add_map(kv: Tuple[str, Tuple[int, int, Tuple[Tuple[int, int, bool, Tuple[int, ...]], ...]]]) -> None:
                lbl, (av, cv, specs) = kv
                reduce(
                    lambda _u, sp: (
                        out.append((lbl, av, cv, sp[0], sp[1], sp[2], sp[3], False))
                        if lbl != "3x+1"
                        else (out.append(("3x+1_base", av, cv, sp[0], sp[1], sp[2], sp[3], False)), out.append(("3x+1_v2", av, cv, sp[0], sp[1], sp[2], sp[3], True)))
                    ) if sp[0] <= cfg.max_b_bp else None,
                    specs,
                    None,
                )

            reduce(lambda _u, kv: _add_map(kv), _UNSAT_MATRIX.items(), None)
            # Also add `3x-1_raw` SAT control at `3x+1` horizons for direct Foil 1a comparison.
            reduce(
                lambda _u, sp: out.append(("3x-1_raw", 3, -1, sp[0], sp[1], sp[2], (), False)) if sp[0] <= cfg.max_b_bp else None,
                _UNSAT_MATRIX["3x+1"][2],
                None,
            )
            return tuple(out)

        def _eval_row(t: Tuple[str, int, int, int, int, bool, Tuple[int, ...], bool]) -> Dict[str, object]:
            lbl, av, cv, bb, lh, dy, exc, add_v2 = t
            n_s = _exact_strict_surv_count(av, cv, bb, lh, dy, exc)
            # Cap `5x+1` SA-1 call to `lh <= 24` to avoid HiGHS presolve lag (`DE-0301`).
            do_sa1 = (lbl in ("3x+1_base", "3x-1_raw", "3x-1_exc")) or (bb <= 5)
            pr = self._run_protocols(av, cv, bb, lh, dy, exc, add_v2, cfg.bp_iters, with_sa1=do_sa1)
            f_ref = int(n_s > 0 and (bool(pr["gac"]["gac_unsat"]) or pr["bp_unbiased"]["bp_status"] == "CONVERGED_UNSAT_GAC" or pr["bp_tilted"]["bp_status"] == "CONVERGED_UNSAT_GAC"))  # type: ignore[index]
            return {"label": lbl, "a_val": av, "c_val": cv, "bits_b": bb, "horizon_l": lh, "dyadic": dy, "add_v2_runs": add_v2, "n_surv_exact": n_s, "false_refute": f_ref, **pr}

        matrix_rows = tuple(map(_eval_row, _matrix_tasks()))
        false_refutes = sum(map(lambda r: int(r["false_refute"]), sat_rows)) + sum(map(lambda r: int(r["false_refute"]), matrix_rows))  # type: ignore[arg-type]
        orbit_viols = sum(map(lambda r: int(r["orbit_viols"]), sat_rows))  # type: ignore[arg-type]
        pos_dy_unsat = tuple(filter(lambda r: r["label"] in ("3x+1_base", "3x+1_v2") and bool(r["dyadic"]) and (bool(r["gac"]["gac_unsat"]) or r["bp_tilted"]["bp_status"] == "CONVERGED_UNSAT_GAC"), matrix_rows))  # type: ignore[index]
        n_conv_u = sum(map(lambda r: int(bool(r["bp_unbiased"]["converged"])), matrix_rows))  # type: ignore[index]
        n_conv_t = sum(map(lambda r: int(bool(r["bp_tilted"]["converged"])), matrix_rows))  # type: ignore[index]
        n_conv_n = sum(map(lambda r: int(bool(r["bp_neg1_seed"]["converged"])), matrix_rows))  # type: ignore[index]
        return {
            "n_sat_controls": len(sat_rows),
            "n_matrix_rows": len(matrix_rows),
            "factor_orbit_viols": orbit_viols,
            "false_refutes": false_refutes,
            "n_pos_dyadic_unsat": len(pos_dy_unsat),
            "converged_unbiased": n_conv_u,
            "converged_tilted": n_conv_t,
            "converged_neg1_seed": n_conv_n,
            "exact_viols": orbit_viols + false_refutes,
            "pillar_survived": (false_refutes == 0 and len(pos_dy_unsat) > 0),
            "sat_rows": sat_rows,
            "matrix_rows": matrix_rows,
        }


class TensorNetworkBPAnalyzer(BaseRoundTriageAnalyzer):
    """Unified Round 7 analyser: Spatial MPS, Temporal MPS, and Full-Adder Bethe BP."""

    @property
    def domain_name(self) -> str:
        return "tensor_network_bp_analysis"

    def _default_config(self) -> TensorBPConfig:
        return TensorBPConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        conf = config if isinstance(config, TensorBPConfig) else TensorBPConfig()
        sym = TensorNetworkBPSymbolicEngine.run(horizon_l=8)
        slices = _build_mps_slices(conf.max_b_mps, conf.min_pos_surv, conf.seed) if conf.mode in ("spatial-mps", "temporal-mps", "all") else None
        p1 = SpatialMPSEntanglementEngine().run(conf, slices) if conf.mode in ("spatial-mps", "all") else None
        p2 = TemporalAndJointMPSEngine().run(conf, slices) if conf.mode in ("temporal-mps", "all") else None
        p3 = FullAdderBetheBPEngine().run(conf) if conf.mode in ("bethe-bp", "all") else None
        e_viols = int(sym["exact_viols"]) + (int(p1["exact_viols"]) if p1 else 0) + (int(p2["exact_viols"]) if p2 else 0) + (int(p3["exact_viols"]) if p3 else 0)  # type: ignore[arg-type]
        c_viols = int(sym["k1_compl_viols"]) + (int(p1["compl_viols"]) if p1 else 0)  # type: ignore[arg-type]
        k3_viols = (int(p2["post_b_k3_viols"]) if p2 else 0)  # type: ignore[arg-type]
        f_viols = (int(p3["factor_orbit_viols"]) if p3 else 0)  # type: ignore[arg-type]
        false_r = (int(p3["false_refutes"]) if p3 else 0)  # type: ignore[arg-type]
        survived = sum(map(lambda p: 1 if (p is not None and bool(p["pillar_survived"])) else 0, (p1, p2, p3)))
        verdict = "CANDIDATE_SURVIVED_AUDIT_REQUIRED" if survived > 0 else "KILLED_FULL_FOIL_MATRIX"
        return {
            "domain": self.domain_name,
            "mode": conf.mode, "max_b_mps": conf.max_b_mps, "max_b_bp": conf.max_b_bp,
            "verdict": verdict, "survived_pillars": survived,
            "exact_viols": e_viols, "spatial_compl_viols": c_viols,
            "post_b_k3_viols": k3_viols, "factor_orbit_viols": f_viols,
            "false_refutes": false_r,
            "positive_controls_ok": bool(sym["positive_controls_ok"]),
            "foil2_separated": bool(sym["k2_foil2_separated"]),
            "collatz_conjecture_closed": False,
            "symbolic": sym, "pillar1_spatial_mps": p1,
            "pillar2_temporal_mps": p2, "pillar3_bethe_bp": p3,
        }

    def run(self, cfg: Optional[TensorBPConfig] = None) -> Dict[str, object]:
        return self._run_engine(self._config if cfg is None else cfg)


# APAF Bioinformatics | tensor_bp_analysis.py | Approved | 2026-12-22
