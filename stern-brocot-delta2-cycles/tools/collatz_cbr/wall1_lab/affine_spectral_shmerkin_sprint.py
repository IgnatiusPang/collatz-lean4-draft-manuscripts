"""Wall 1 Affine-Group Spectral Gap, Postnikov Block-Cancellation Ladder, Shmerkin L^q, & #564 Dual Compression Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from itertools import chain, product
import math
from typing import Dict, Optional, Tuple

from .foil_gate import (
    FoilCase,
    FoilGate,
    FoilReport,
    Hypothesis,
    build_extended_24_foil_gate,
    build_mod3_augmented_26_foil_gate,
)
from .fourier_2adic import exact_mu_table
from .grid2d import CRAMER_TILT, foil2_continuation_separation
from .harmonic_barriers import postnikov_block_cancellation_ladder
from .models import Orbit, ShortcutMap, Verdict
from .orbit_census import (
    dual_compression_and_v3_shift_profile,
    shell_ballot_and_upward_exit_census,
)
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe
from .spectral_operators import (
    affine_block_operator_spectrum,
    multiscale_lq_flattening_spectrum,
)

_P_TILT = CRAMER_TILT.p


@dataclass(frozen=True)
class DualCompressionMod3RunHypothesis(Hypothesis):
    """Falsifiable Front II ansatz claiming strict-ballot `a=3, c>0, c=1(mod 3)` dual-compressed orbits cannot survive >= 63."""

    @property
    def name(self) -> str:
        return "DualCompressionMod3RunHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        if (
            orbit.map.a != 3
            or orbit.map.c <= 0
            or (orbit.map.c % 3) != 1
            or orbit.horizon < 63
            or not orbit.in_strict_ballot
        ):
            return False
        b_target = max(1, orbit.horizon // 21)
        prof = dual_compression_and_v3_shift_profile(
            orbit.x0,
            orbit.horizon,
            a_val=orbit.map.a,
            c_val=orbit.map.c,
            shell_b=b_target,
        )
        return (int(prof["exact_eq_viol"]) == 0) and bool(prof["dual_compressed"])


def affine_group_spectral_gap_audit(
    max_bits: int = 14,
    max_k: int = 9,
) -> Dict[str, object]:
    """Audit 1: Affine-group Markov operator `A_{S,k}`, 2-adic shell blocks `F_t`, Schur bound, & kernel `K_k`."""
    top_b = max(8, min(16, max_bits))
    top_k = max(3, min(9, max_k))
    cand_pairs = (
        (4, 2),
        (4, 7),
        (4, 8),
        (4, 9),
        (6, 2),
        (6, 3),
        (8, 3),
        (8, 4),
        (10, 4),
        (8, 5),
        (10, 5),
        (8, 6),
    )
    pairs = tuple(
        (s_l, k_l)
        for s_l, k_l in cand_pairs
        if (k_l <= top_k) and (((s_l == 4) and ((s_l + k_l) <= max(top_b, 13))) or ((s_l + k_l) <= top_b))
    )

    def _eval_pair(sk: Tuple[int, int]) -> Dict[str, object]:
        s_len, k_len = sk
        sp = affine_block_operator_spectrum(s_len, k_len, p_val=_P_TILT, a_val=3, c_val=1)
        sp_minus = affine_block_operator_spectrum(s_len, k_len, p_val=_P_TILT, a_val=3, c_val=-1)
        return {
            "S": s_len,
            "k": k_len,
            "B": s_len + k_len,
            "block_id_err": float(sp["block_id_err"]),
            "fourier_block_err": float(sp["fourier_block_err"]),
            "kernel_id_err": float(sp["kernel_id_err"]),
            "rayleigh_viol": int(sp["rayleigh_viol"]),
            "sigma_2": round(float(sp["sigma_2"]), 5),
            "sigma_2_minus": round(float(sp_minus["sigma_2"]), 5),
            "argmax_t": int(sp["argmax_shell_t"]),
            "schur_ub": round(float(sp["schur_ub"]), 5),
            "actual_ratio": round(float(sp["actual_ratio"]), 5),
            "thresh_1a": round(float(sp["thresh_1a"]), 5),
            "beats_1a": bool(sp["beats_1a_thresh"]),
            "off_diag_k": round(float(sp["max_off_diag_kernel_ratio"]), 5),
            "semigroup_gap": (
                round(float(sp["semigroup_gap"]), 5) if float(sp["semigroup_gap"]) >= 0.0 else -1.0
            ),
        }

    rows = tuple(map(_eval_pair, pairs))
    block_id_viols = sum(1 for r in rows if float(r["block_id_err"]) > 1e-11)
    fourier_block_viols = sum(1 for r in rows if float(r["fourier_block_err"]) > 1e-11)
    kernel_id_viols = sum(1 for r in rows if float(r["kernel_id_err"]) > 1e-11)
    rayleigh_viols = sum(int(r["rayleigh_viol"]) for r in rows)
    ge_s_rows = tuple(r for r in rows if int(r["S"]) >= int(r["k"]))
    all_ge_s_beat_1a = all(bool(r["beats_1a"]) for r in ge_s_rows)
    all_pairs_beat_1a = all(bool(r["beats_1a"]) for r in rows)
    unwrap_rows = tuple(r for r in rows if int(r["k"]) > int(r["S"]))
    unwrap_exceeds_thresh = any(not bool(r["beats_1a"]) for r in unwrap_rows)
    max_unwrap_sig2 = max((float(r["sigma_2"]) for r in unwrap_rows), default=0.0)
    max_unwrap_schur = max((float(r["schur_ub"]) for r in unwrap_rows), default=0.0)
    max_semigroup_gap = max(
        (float(r["semigroup_gap"]) for r in rows if float(r["semigroup_gap"]) >= 0.0),
        default=0.0,
    )
    any_schur_gt_one = any(float(r["schur_ub"]) >= 1.0 for r in rows)
    _, foil2_ok = foil2_continuation_separation((6, 8, 10))
    last = rows[-1]
    foil1a_sig_gap = abs(float(last["sigma_2"]) - float(last["sigma_2_minus"]))
    return {
        "exact_viols": block_id_viols + fourier_block_viols + kernel_id_viols + rayleigh_viols,
        "block_id_viols": block_id_viols,
        "fourier_block_viols": fourier_block_viols,
        "kernel_id_viols": kernel_id_viols,
        "rayleigh_viols": rayleigh_viols,
        "all_ge_s_beat_1a": all_ge_s_beat_1a,
        "all_pairs_beat_1a": all_pairs_beat_1a,
        "unwrap_exceeds_thresh": unwrap_exceeds_thresh,
        "max_unwrap_sig2": max_unwrap_sig2,
        "max_unwrap_schur": max_unwrap_schur,
        "max_semigroup_gap": max_semigroup_gap,
        "foil1a_sig_gap": foil1a_sig_gap,
        "any_schur_gt_one": any_schur_gt_one,
        "min_sigma_2": min(float(r["sigma_2"]) for r in rows),
        "max_sigma_2": max(float(r["sigma_2"]) for r in rows),
        "last_s": int(last["S"]),
        "last_k": int(last["k"]),
        "last_sigma_2": float(last["sigma_2"]),
        "last_sigma_2_minus": float(last["sigma_2_minus"]),
        "last_schur_ub": float(last["schur_ub"]),
        "last_actual_ratio": float(last["actual_ratio"]),
        "last_thresh_1a": float(last["thresh_1a"]),
        "last_off_diag_k": float(last["off_diag_k"]),
        "semigroup_gap_s8_k3": next(
            (float(r["semigroup_gap"]) for r in rows if int(r["S"]) == 8 and int(r["k"]) == 3),
            float(rows[0]["semigroup_gap"]),
        ),
        "foil2_separated": foil2_ok,
        "rows": rows,
    }


def postnikov_block_cancellation_ladder_audit(
    max_bits: int = 16,
) -> Dict[str, object]:
    """Audit 2: Signed top-6.82% Postnikov 2-adic block-cancellation ladder across `j = 1..B-3`."""
    top_b = max(10, min(16, max_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)
    b_list = tuple(range(8, top_b + 1, 2))
    pairs = tuple(
        chain.from_iterable(
            map(lambda b_l: ((b_l, max(2, b_l // 4)), (b_l, b_l // 2)), b_list)
        )
    )

    def _eval_bk(pair: Tuple[int, int]) -> Dict[str, object]:
        b_len, k_win = pair
        lad = postnikov_block_cancellation_ladder(mu_tbl[b_len], b_len, k_win)
        return {
            "B": b_len,
            "k": k_win,
            "j_quad": int(lad["j_quad"]),
            "j_lin": int(lad["j_lin"]),
            "j_star": int(lad["j_star_below_main"]),
            "main_term": float(lad["main_term"]),
            "abs_delta_top": float(lad["abs_delta_top"]),
            "top_cs": float(lad["top_cs"]),
            "delta_over_main": round(float(lad["abs_delta_top"]) / float(lad["main_term"]), 5),
            "l1_main_quad": round(float(lad["l1_over_main_quad"]), 5),
            "l1_main_lin": round(float(lad["l1_over_main_lin"]), 5),
            "l1_main_top": round(float(lad["l1_over_main_top"]), 5),
            "max_signed_err": float(lad["max_signed_err"]),
            "max_coset_ortho_err": float(lad["max_coset_ortho_err"]),
        }

    rows = tuple(map(_eval_bk, pairs))
    signed_viols = sum(1 for r in rows if float(r["max_signed_err"]) > 1e-11)
    coset_ortho_viols = sum(1 for r in rows if float(r["max_coset_ortho_err"]) > 1e-11)
    half_rows = tuple(r for r in rows if int(r["k"]) == int(r["B"]) // 2)
    quarter_rows = tuple(r for r in rows if int(r["k"]) != int(r["B"]) // 2)
    last_half = half_rows[-1]
    last_quarter = quarter_rows[-1]
    lin_clears_half_b12_plus = all(
        float(r["l1_main_lin"]) < 1.0 for r in half_rows if int(r["B"]) >= 12
    )
    return {
        "exact_viols": signed_viols + coset_ortho_viols,
        "signed_viols": signed_viols,
        "coset_ortho_viols": coset_ortho_viols,
        "lin_clears_half_b12_plus": lin_clears_half_b12_plus,
        "last_half_b": int(last_half["B"]),
        "last_half_j_lin": int(last_half["j_lin"]),
        "last_half_j_star": int(last_half["j_star"]),
        "last_half_l1_lin": float(last_half["l1_main_lin"]),
        "last_half_l1_quad": float(last_half["l1_main_quad"]),
        "last_half_l1_top": float(last_half["l1_main_top"]),
        "last_half_delta_main": float(last_half["delta_over_main"]),
        "last_quarter_l1_lin": float(last_quarter["l1_main_lin"]),
        "last_quarter_l1_top": float(last_quarter["l1_main_top"]),
        "rows": rows,
    }


def shmerkin_multiscale_lq_flattening_audit(
    max_bits: int = 14,
) -> Dict[str, object]:
    """Audit 3: Shmerkin/Hochman multiscale `L^q` flattening spectrum on Cramer & strict-ballot shells."""
    top_b = max(10, min(14, max_bits))
    l_list = tuple(range(8, top_b + 1, 2))

    def _eval_l(l_len: int) -> Dict[str, object]:
        k_win = l_len // 2
        cr = multiscale_lq_flattening_spectrum(l_len, k_win, mode="cramer", a_val=3, c_val=1, p_val=_P_TILT)
        bp = multiscale_lq_flattening_spectrum(l_len, k_win, mode="strict_ballot", a_val=3, c_val=1)
        bm = multiscale_lq_flattening_spectrum(l_len, k_win, mode="strict_ballot", a_val=3, c_val=-1)
        b5 = multiscale_lq_flattening_spectrum(l_len, k_win, mode="strict_ballot", a_val=5, c_val=1)
        cnt_p = tuple(int(v) for v in bp["counts_tuple"])
        cnt_m = tuple(int(v) for v in bm["counts_tuple"])
        mirror_viol = 0 if cnt_p == tuple(reversed(cnt_m)) else 1
        parseval_viol = 0 if float(cr["parseval_err"]) <= 1e-11 else 1
        mono_viol = (
            int(cr["mono_viol"])
            + int(bp["mono_viol"])
            + int(bm["mono_viol"])
            + int(b5["mono_viol"])
        )
        return {
            "L": l_len,
            "k": k_win,
            "card_ballot": int(bp["total_cnt"]),
            "card_5x1": int(b5["total_cnt"]),
            "cramer_tau_2": round(float(cr["tau_2"]), 5),
            "cramer_tau_inf": round(float(cr["tau_inf"]), 5),
            "cramer_peak": round(float(cr["peak_over_mean"]), 4),
            "cramer_int_peak": round(float(cr["interior_peak_over_mean"]), 4),
            "ballot_tau_2": round(float(bp["tau_2"]), 5),
            "ballot_tau_inf": round(float(bp["tau_inf"]), 5),
            "ballot_peak": round(float(bp["peak_over_mean"]), 4),
            "ballot_int_peak": round(float(bp["interior_peak_over_mean"]), 4),
            "ballot_bdy_mass": round(float(bp["boundary_mass"]), 5),
            "ballot_argmax_j": int(bp["argmax_j"]),
            "ballot_int_argmax_j": int(bp["interior_argmax_j"]),
            "foil2_peak": round(float(b5["peak_over_mean"]), 4),
            "mirror_viol": mirror_viol,
            "parseval_viol": parseval_viol,
            "mono_viol": mono_viol,
        }

    rows = tuple(map(_eval_l, l_list))
    mirror_viols = sum(int(r["mirror_viol"]) for r in rows)
    parseval_viols = sum(int(r["parseval_viol"]) for r in rows)
    mono_viols = sum(int(r["mono_viol"]) for r in rows)
    last = rows[-1]
    interior_flat_b14 = (
        float(last["cramer_int_peak"]) < 1.15 and float(last["ballot_int_peak"]) < 1.25
    )
    return {
        "exact_viols": mirror_viols + parseval_viols + mono_viols,
        "mirror_viols": mirror_viols,
        "parseval_viols": parseval_viols,
        "mono_viols": mono_viols,
        "interior_flat_b14": interior_flat_b14,
        "last_l": int(last["L"]),
        "last_k": int(last["k"]),
        "last_cramer_tau_inf": float(last["cramer_tau_inf"]),
        "last_cramer_peak": float(last["cramer_peak"]),
        "last_cramer_int_peak": float(last["cramer_int_peak"]),
        "last_ballot_tau_2": float(last["ballot_tau_2"]),
        "last_ballot_tau_inf": float(last["ballot_tau_inf"]),
        "last_ballot_peak": float(last["ballot_peak"]),
        "last_ballot_int_peak": float(last["ballot_int_peak"]),
        "last_ballot_bdy_mass": float(last["ballot_bdy_mass"]),
        "rows": rows,
    }


def dual_compression_and_mod3_foil_gate_audit(
    max_bits: int = 12,
) -> Dict[str, object]:
    """Audit 4: `#564` dual compression, exact `v_3(y_t + c)` run-reset law, & 24/26-case `FoilGate` checks."""
    top_b = max(8, min(12, max_bits))
    b_list = tuple(range(6, top_b + 1, 2))
    map_specs = (
        ("3x+1", 3, 1, 1),
        ("3x-1", 3, -1, 1),
        ("3x+5", 3, 5, 1),
        ("3x+7", 3, 7, 1),
        ("3x+13", 3, 13, 1),
        ("F3_top", 3, 1, 2),
    )

    def _eval_map_b(item: Tuple[int, Tuple[str, int, int, int]]) -> Dict[str, object]:
        b_len, (label, a_val, c_val, shell_mult) = item
        l_steps = 2 * b_len
        cen = shell_ballot_and_upward_exit_census(
            b_len,
            map_a=a_val,
            map_c=c_val,
            shell_mult=shell_mult,
        )
        sm = ShortcutMap(a_val, c_val)
        if shell_mult == 1:
            lo = 1 << b_len
            hi = 1 << (b_len + 1)
            seeds = tuple(x0 for x0 in range(lo + 1, hi, 2) if sm.orbit(x0, l_steps).in_strict_ballot)
        else:
            top_lo = ((1 << b_len) - 1) * (1 << b_len)
            seeds = tuple(
                x0
                for x0 in range(top_lo + 1, top_lo + (1 << b_len), 2)
                if sm.orbit(x0, l_steps).in_strict_ballot
            )

        profs = tuple(
            dual_compression_and_v3_shift_profile(x0, l_steps, a_val=a_val, c_val=c_val, shell_b=b_len)
            for x0 in seeds
        )
        n_surv = len(profs)
        v3_inc_viols = sum(int(p["v3_inc_viol"]) for p in profs)
        v3_reset_viols = sum(int(p["v3_reset_viol"]) for p in profs)
        mod3_odd_viols = sum(int(p["mod3_odd_viol"]) for p in profs)
        exact_eq_viols = sum(int(p["exact_eq_viol"]) for p in profs)
        comp_cnt = sum(1 for p in profs if bool(p["dual_compressed"]))
        max_v3 = max((int(p["max_v3_run"]) for p in profs), default=0)
        mean_v3 = (sum(float(p["mean_v3_run"]) for p in profs) / float(n_surv)) if n_surv > 0 else 0.0
        mean_gamma = (sum(float(p["gamma_dual"]) for p in profs) / float(n_surv)) if n_surv > 0 else 0.0
        return {
            "B": b_len,
            "L": l_steps,
            "map": label,
            "surv": n_surv,
            "comp_cnt": comp_cnt,
            "comp_frac": round(float(comp_cnt) / float(n_surv), 4) if n_surv > 0 else 0.0,
            "mean_gamma_dual": round(mean_gamma, 4),
            "max_v3_run": max_v3,
            "mean_v3_run": round(mean_v3, 4),
            "odd_mod3": int(profs[0]["odd_mod3_class"]) if profs else -1,
            "v3_inc_viols": v3_inc_viols,
            "v3_reset_viols": v3_reset_viols,
            "mod3_odd_viols": mod3_odd_viols,
            "exact_eq_viols": exact_eq_viols,
            "cen_viol": int(cen["ghost_sign_viol"]),
        }

    rows = tuple(map(_eval_map_b, product(b_list, map_specs)))
    v3_inc_viols = sum(int(r["v3_inc_viols"]) for r in rows)
    v3_reset_viols = sum(int(r["v3_reset_viols"]) for r in rows)
    mod3_odd_viols = sum(int(r["mod3_odd_viols"]) for r in rows)
    exact_eq_viols = sum(int(r["exact_eq_viols"]) for r in rows)

    f3_rows = tuple(r for r in rows if r["map"] == "F3_top")
    p1_rows = tuple(r for r in rows if r["map"] == "3x+1")
    foil3_all_uncompressed = all(int(r["comp_cnt"]) == 0 for r in f3_rows)
    target_all_compressed = all(int(r["comp_cnt"]) == int(r["surv"]) for r in p1_rows)

    hyp = DualCompressionMod3RunHypothesis()
    gate24 = build_extended_24_foil_gate()
    rep24: FoilReport = gate24.screen(hyp)
    gate26 = build_mod3_augmented_26_foil_gate()
    rep26: FoilReport = gate26.screen(hyp)

    last_by_map = {r["map"]: r for r in rows if int(r["B"]) == top_b}
    return {
        "exact_viols": v3_inc_viols + v3_reset_viols + mod3_odd_viols + exact_eq_viols,
        "v3_inc_viols": v3_inc_viols,
        "v3_reset_viols": v3_reset_viols,
        "mod3_odd_viols": mod3_odd_viols,
        "exact_eq_viols": exact_eq_viols,
        "foil3_all_uncompressed": foil3_all_uncompressed,
        "target_all_compressed": target_all_compressed,
        "foil_gate_24_verdict": rep24.verdict.value,
        "foil_gate_24_killed_by": rep24.killed_by,
        "foil_gate_24_killed_count": len(rep24.killed_by),
        "foil_gate_26_verdict": rep26.verdict.value,
        "foil_gate_26_killed_by": rep26.killed_by,
        "foil_gate_26_killed_count": len(rep26.killed_by),
        "last_gamma_3p1": float(last_by_map["3x+1"]["mean_gamma_dual"]),
        "last_gamma_f3": float(last_by_map["F3_top"]["mean_gamma_dual"]),
        "last_mean_v3_3p1": float(last_by_map["3x+1"]["mean_v3_run"]),
        "last_mean_v3_3p13": float(last_by_map["3x+13"]["mean_v3_run"]),
        "last_max_v3_3p1": int(last_by_map["3x+1"]["max_v3_run"]),
        "rows": rows,
    }


@dataclass(frozen=True)
class AffineSpectralShmerkinConfig:
    """Configuration for the affine-group spectral gap, Postnikov ladder, Shmerkin L^q, & mod-3 dual sprint."""

    max_bits: int = 14
    max_k: int = 9
    max_post_bits: int = 16
    max_lq_bits: int = 14
    max_foil_bits: int = 12
    seed: int = 42


class AffineSpectralShmerkinProbe(BarrierSprintProbe):
    """Reusable probe testing affine-group spectral gap, Postnikov signed ladder, Shmerkin L^q, & #564 mod-3."""

    @property
    def name(self) -> str:
        return "affine_spectral_postnikov_shmerkin_sprint"

    def run(self, config: Optional[AffineSpectralShmerkinConfig] = None) -> ProbeResult:
        cfg = config if config is not None else AffineSpectralShmerkinConfig()
        a1 = affine_group_spectral_gap_audit(max_bits=cfg.max_bits, max_k=cfg.max_k)
        a2 = postnikov_block_cancellation_ladder_audit(max_bits=cfg.max_post_bits)
        a3 = shmerkin_multiscale_lq_flattening_audit(max_bits=cfg.max_lq_bits)
        a4 = dual_compression_and_mod3_foil_gate_audit(max_bits=cfg.max_foil_bits)

        exact_viols = (
            int(a1["exact_viols"])
            + int(a2["exact_viols"])
            + int(a3["exact_viols"])
            + int(a4["exact_viols"])
        )

        # Evaluate genuine closure vs. structural barriers cleanly.
        a1_closed = (
            bool(a1["all_pairs_beat_1a"])
            and (float(a1["max_semigroup_gap"]) <= 1e-6)
            and (float(a1["foil1a_sig_gap"]) > 0.05)
        )
        a2_closed = bool(a2["lin_clears_half_b12_plus"])
        a3_closed = bool(a3["interior_flat_b14"])
        a4_closed = (a4["foil_gate_26_verdict"] == "PASSED") and bool(a4["foil3_all_uncompressed"])

        if exact_viols == 0 and (a1_closed or a2_closed or a3_closed or a4_closed):
            verdict = Verdict.PASSED
            evidence_mode = "cleared_unconditional_wall1_mechanism"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0229_affine_unwrap_postnikov_shmerkin_and_mod3_foil_barrier"

        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "a1_block_viols": a1["block_id_viols"],
            "a1_fourier_viols": a1["fourier_block_viols"],
            "a1_kernel_viols": a1["kernel_id_viols"],
            "a1_rayleigh_viols": a1["rayleigh_viols"],
            "a1_all_ge_s_beat_1a": a1["all_ge_s_beat_1a"],
            "a1_all_pairs_beat_1a": a1["all_pairs_beat_1a"],
            "a1_unwrap_exceeds_thresh": a1["unwrap_exceeds_thresh"],
            "a1_max_unwrap_sig2": a1["max_unwrap_sig2"],
            "a1_max_unwrap_schur": a1["max_unwrap_schur"],
            "a1_max_semigroup_gap": a1["max_semigroup_gap"],
            "a1_foil1a_sig_gap": a1["foil1a_sig_gap"],
            "a1_any_schur_gt_one": a1["any_schur_gt_one"],
            "a1_last_s": a1["last_s"],
            "a1_last_k": a1["last_k"],
            "a1_last_sigma_2": a1["last_sigma_2"],
            "a1_last_sigma_2_minus": a1["last_sigma_2_minus"],
            "a1_last_schur_ub": a1["last_schur_ub"],
            "a1_last_thresh_1a": a1["last_thresh_1a"],
            "a1_last_off_diag_k": a1["last_off_diag_k"],
            "a1_semigroup_gap_s8_k3": a1["semigroup_gap_s8_k3"],
            "foil2_separated": a1["foil2_separated"],
            "a2_signed_viols": a2["signed_viols"],
            "a2_coset_ortho_viols": a2["coset_ortho_viols"],
            "a2_lin_clears_half_b12_plus": a2["lin_clears_half_b12_plus"],
            "a2_last_half_j_lin": a2["last_half_j_lin"],
            "a2_last_half_j_star": a2["last_half_j_star"],
            "a2_last_half_l1_lin": a2["last_half_l1_lin"],
            "a2_last_half_l1_quad": a2["last_half_l1_quad"],
            "a2_last_half_l1_top": a2["last_half_l1_top"],
            "a2_last_half_delta_main": a2["last_half_delta_main"],
            "a2_last_quarter_l1_lin": a2["last_quarter_l1_lin"],
            "a3_mirror_viols": a3["mirror_viols"],
            "a3_parseval_viols": a3["parseval_viols"],
            "a3_mono_viols": a3["mono_viols"],
            "a3_interior_flat_b14": a3["interior_flat_b14"],
            "a3_last_cramer_tau_inf": a3["last_cramer_tau_inf"],
            "a3_last_cramer_peak": a3["last_cramer_peak"],
            "a3_last_cramer_int_peak": a3["last_cramer_int_peak"],
            "a3_last_ballot_tau_2": a3["last_ballot_tau_2"],
            "a3_last_ballot_tau_inf": a3["last_ballot_tau_inf"],
            "a3_last_ballot_peak": a3["last_ballot_peak"],
            "a3_last_ballot_int_peak": a3["last_ballot_int_peak"],
            "a3_last_ballot_bdy_mass": a3["last_ballot_bdy_mass"],
            "a4_v3_inc_viols": a4["v3_inc_viols"],
            "a4_v3_reset_viols": a4["v3_reset_viols"],
            "a4_mod3_odd_viols": a4["mod3_odd_viols"],
            "a4_exact_eq_viols": a4["exact_eq_viols"],
            "a4_foil3_all_uncompressed": a4["foil3_all_uncompressed"],
            "a4_target_all_compressed": a4["target_all_compressed"],
            "foil_gate_24_verdict": a4["foil_gate_24_verdict"],
            "foil_gate_24_killed_count": a4["foil_gate_24_killed_count"],
            "foil_gate_26_verdict": a4["foil_gate_26_verdict"],
            "foil_gate_26_killed_count": a4["foil_gate_26_killed_count"],
            "a4_last_gamma_3p1": a4["last_gamma_3p1"],
            "a4_last_gamma_f3": a4["last_gamma_f3"],
            "a4_last_mean_v3_3p1": a4["last_mean_v3_3p1"],
            "a4_last_mean_v3_3p13": a4["last_mean_v3_3p13"],
            "audit1": a1,
            "audit2": a2,
            "audit3": a3,
            "audit4": a4,
        }
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=evidence_mode,
            seed=cfg.seed,
            metrics=metrics,
            witnesses=(
                (
                    {
                        "id": "DE-0229",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "foil_24_killed_by": a4["foil_gate_24_killed_by"],
                        "foil_26_killed_by": a4["foil_gate_26_killed_by"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "AffineSpectralShmerkinConfig",
    "AffineSpectralShmerkinProbe",
    "DualCompressionMod3RunHypothesis",
    "affine_group_spectral_gap_audit",
    "build_mod3_augmented_26_foil_gate",
    "dual_compression_and_mod3_foil_gate_audit",
    "postnikov_block_cancellation_ladder_audit",
    "shmerkin_multiscale_lq_flattening_audit",
]


# APAF Bioinformatics | affine_spectral_shmerkin_sprint.py | Approved | 2026-12-19
