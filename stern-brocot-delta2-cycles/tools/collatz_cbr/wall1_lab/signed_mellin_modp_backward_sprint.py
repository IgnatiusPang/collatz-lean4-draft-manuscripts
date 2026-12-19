"""Wall 1 Signed Inter-Shell Mellin, Non-Abelian F_p x| <2,3> Walk, #579 Backward Tree, & Dual Compression Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import product
import math
from typing import Dict, Optional, Tuple

from .foil_gate import (
    FoilCase,
    FoilGate,
    FoilReport,
    Hypothesis,
    build_mod3_augmented_26_foil_gate,
)
from .grid2d import CRAMER_TILT
from .harmonic_barriers import inter_shell_signed_mellin_and_linear_arc
from .models import Orbit, ShortcutMap, Verdict
from .orbit_census import (
    dual_compression_and_v3_shift_profile,
    orbit_cycle_period_and_carry,
    upward_exit_backward_preimage_profile,
)
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe
from .spectral_operators import affine_mod_p_walk_and_divisor_profile

_P_TILT = CRAMER_TILT.p


@dataclass(frozen=True)
class NonAbelianDualCompressionCarryHypothesis(Hypothesis):
    """Falsifiable Front II hypothesis combining `#564` dual compression, `gcd(D, c) == 1`, and `#567` `> 4/11` carry."""

    @property
    def name(self) -> str:
        return "NonAbelianDualCompressionCarryHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        if orbit.map.a != 3 or orbit.horizon < 21 or not orbit.in_strict_ballot:
            return False
        b_target = max(1, orbit.horizon // 21)
        prof = dual_compression_and_v3_shift_profile(
            orbit.x0,
            orbit.horizon,
            a_val=orbit.map.a,
            c_val=orbit.map.c,
            shell_b=b_target,
        )
        if int(prof["exact_eq_viol"]) != 0 or not bool(prof["dual_compressed"]):
            return False
        cycle_info, ca_cnt, l_hor = orbit_cycle_period_and_carry(orbit)
        if cycle_info is not None:
            _l_per, _dm, d_val = cycle_info
            if math.gcd(abs(d_val), abs(orbit.map.c)) > 1:
                return False
        # Strict `#567` transcendental carry-active floor: `2^(L+1) * 3^ca > 3^L`.
        if ((1 << (l_hor + 1)) * (3 ** ca_cnt)) <= (3 ** l_hor):
            return False
        return True


def signed_inter_shell_and_linear_arc_audit(
    max_bits: int = 16,
) -> Dict[str, object]:
    """Audit 1: Signed inter-shell Mellin cancellation (flat & Fejér) and linear `3^m` major/minor arc split."""
    top_b = max(8, min(16, max_bits))
    b_list = tuple(range(8, top_b + 1, 2))

    def _eval_bk(item: Tuple[int, str]) -> Dict[str, object]:
        b_len, mode_k = item
        k_win = (b_len // 2) if mode_k == "half" else max(2, b_len // 4)
        res_p = inter_shell_signed_mellin_and_linear_arc(b_len, k_win, p_val=_P_TILT, a_val=3, c_val=1)
        res_m = inter_shell_signed_mellin_and_linear_arc(b_len, k_win, p_val=_P_TILT, a_val=3, c_val=-1)
        res_13 = inter_shell_signed_mellin_and_linear_arc(b_len, k_win, p_val=_P_TILT, a_val=3, c_val=13)
        res_5 = inter_shell_signed_mellin_and_linear_arc(b_len, k_win, p_val=_P_TILT, a_val=5, c_val=1)
        scale_2k = float(1 << k_win)
        f1a_lin_gap = abs(float(res_p["lin_disc"]) - float(res_m["lin_disc"])) * scale_2k
        f13_lin_gap = abs(float(res_p["lin_disc"]) - float(res_13["lin_disc"])) * scale_2k
        f2_lin_gap = abs(float(res_p["lin_disc"]) - float(res_5["lin_disc"])) * scale_2k
        return {
            "B": b_len,
            "k": k_win,
            "mode_k": mode_k,
            "l_cut": int(res_p["l_cut"]),
            "flat_recon_err": float(res_p["flat_recon_err"]),
            "fejer_recon_err": float(res_p["fejer_recon_err"]),
            "lin_recon_err": float(res_p["lin_recon_err"]),
            "conj_mirror_err": float(res_p["conj_mirror_err"]),
            "flat_top_signed_over_main": round(float(res_p["flat_top_signed_over_main"]), 5),
            "flat_top_abs_over_main": round(float(res_p["flat_top_abs_over_main"]), 5),
            "flat_cancel_ratio": round(float(res_p["flat_inter_shell_cancel_ratio"]), 5),
            "fejer_top_signed_over_main": round(float(res_p["fejer_top_signed_over_main"]), 5),
            "fejer_top_abs_over_main": round(float(res_p["fejer_top_abs_over_main"]), 5),
            "fejer_cancel_ratio": round(float(res_p["fejer_inter_shell_cancel_ratio"]), 5),
            "lin_disc_scaled": round(float(res_p["lin_disc"]) * scale_2k, 5),
            "lin_major_scaled": round(float(res_p["lin_major_arc"]) * scale_2k, 5),
            "lin_minor_scaled": round(float(res_p["lin_minor_arc"]) * scale_2k, 5),
            "lin_major_share": round(float(res_p["lin_major_share"]), 5),
            "f1a_lin_gap_scaled": round(f1a_lin_gap, 5),
            "f13_lin_gap_scaled": round(f13_lin_gap, 5),
            "f2_lin_gap_scaled": round(f2_lin_gap, 5),
        }

    rows = tuple(map(_eval_bk, product(b_list, ("half", "quarter"))))
    flat_recon_viols = sum(1 for r in rows if float(r["flat_recon_err"]) > 1e-11)
    fejer_recon_viols = sum(1 for r in rows if float(r["fejer_recon_err"]) > 1e-11)
    lin_recon_viols = sum(1 for r in rows if float(r["lin_recon_err"]) > 1e-11)
    conj_viols = sum(1 for r in rows if float(r["conj_mirror_err"]) > 1e-11)
    half_rows = tuple(r for r in rows if r["mode_k"] == "half")
    quarter_rows = tuple(r for r in rows if r["mode_k"] == "quarter")
    last_half = half_rows[-1]
    last_quarter = quarter_rows[-1]
    inter_shell_clears_main = all(
        float(r["flat_top_signed_over_main"]) < 0.5 and float(r["fejer_top_signed_over_main"]) < 0.5
        for r in half_rows
        if int(r["B"]) >= 12
    )
    lin_f1a_non_diluting = (
        float(last_half["f1a_lin_gap_scaled"]) > 0.05
        and float(last_half["f13_lin_gap_scaled"]) > 0.05
    )
    foil2_separated = any(float(r["f2_lin_gap_scaled"]) > 0.05 for r in half_rows)
    return {
        "exact_viols": flat_recon_viols + fejer_recon_viols + lin_recon_viols + conj_viols,
        "flat_recon_viols": flat_recon_viols,
        "fejer_recon_viols": fejer_recon_viols,
        "lin_recon_viols": lin_recon_viols,
        "conj_viols": conj_viols,
        "inter_shell_clears_main": inter_shell_clears_main,
        "lin_f1a_non_diluting": lin_f1a_non_diluting,
        "foil2_separated": foil2_separated,
        "last_b": int(last_half["B"]),
        "last_half_flat_signed": float(last_half["flat_top_signed_over_main"]),
        "last_half_flat_abs": float(last_half["flat_top_abs_over_main"]),
        "last_half_flat_cancel": float(last_half["flat_cancel_ratio"]),
        "last_half_fejer_signed": float(last_half["fejer_top_signed_over_main"]),
        "last_half_fejer_abs": float(last_half["fejer_top_abs_over_main"]),
        "last_half_lin_disc_scaled": float(last_half["lin_disc_scaled"]),
        "last_half_lin_major_share": float(last_half["lin_major_share"]),
        "last_half_f1a_lin_gap": float(last_half["f1a_lin_gap_scaled"]),
        "last_half_f13_lin_gap": float(last_half["f13_lin_gap_scaled"]),
        "last_quarter_flat_signed": float(last_quarter["flat_top_signed_over_main"]),
        "last_quarter_fejer_signed": float(last_quarter["fejer_top_signed_over_main"]),
        "rows": rows,
    }


def nonabelian_modp_walk_and_cycle_divisor_audit(
    max_ballot_l: int = 12,
) -> Dict[str, object]:
    """Audit 2: Non-abelian `F_p x| <2,3>` walk, `p | c` fixed-point trap, & universal `|c| | (2^L - 3^m)`."""
    l_ballot = max(8, min(12, max_ballot_l))
    walk_specs = (
        (5, 3, 1, "3x+1"),
        (5, 3, 5, "3x+5"),
        (7, 3, 1, "3x+1"),
        (7, 5, 1, "5x+1"),
        (11, 3, 1, "3x+1"),
        (13, 3, 1, "3x+1"),
        (13, 3, 13, "3x+13"),
        (17, 3, 1, "3x+1"),
        (19, 3, 1, "3x+1"),
        (23, 3, -23, "3x-23"),
        (31, 3, 1, "3x+1"),
        (47, 3, 1, "3x+1"),
        (139, 3, 1, "3x+1"),
        (139, 3, -1, "3x-1"),
    )

    def _eval_walk(spec: Tuple[int, int, int, str]) -> Dict[str, object]:
        p_mod, a_val, c_val, label = spec
        prof = affine_mod_p_walk_and_divisor_profile(
            p_mod,
            a_val=a_val,
            c_val=c_val,
            p_val=_P_TILT,
            ballot_l=l_ballot,
        )
        return {
            "p_mod": p_mod,
            "map": label,
            "a": a_val,
            "c": c_val,
            "p_div_c": bool(prof["p_divides_c"]),
            "comm_viols": int(prof["comm_viols"]),
            "trap_viol": int(prof["trap_viol"]),
            "sig2_1step_trap_viol": int(prof["sig2_1step_trap_viol"]),
            "stoch_err": float(prof["stoch_err"]),
            "f1a_sym_err": float(prof["f1a_sym_err"]),
            "sig2_1step": round(float(prof["sig2_1step"]), 6),
            "sig2_2step": round(float(prof["sig2"]), 6),
            "ballot_tv": round(float(prof["ballot_tv_mod_p"]), 5),
            "ballot_max_fourier": round(float(prof["ballot_max_fourier_mod_p"]), 5),
        }

    walk_rows = tuple(map(_eval_walk, walk_specs))
    comm_viols = sum(int(r["comm_viols"]) for r in walk_rows)
    trap_viols = sum(int(r["trap_viol"]) + int(r["sig2_1step_trap_viol"]) for r in walk_rows)
    stoch_viols = sum(1 for r in walk_rows if float(r["stoch_err"]) > 1e-12)
    f1a_sym_viols = sum(1 for r in walk_rows if float(r["f1a_sym_err"]) > 1e-10)

    # Universal primitive periodic divisor check on the 26-case FoilGate.
    gate26 = build_mod3_augmented_26_foil_gate()

    def _eval_case(case: FoilCase) -> Dict[str, object]:
        orb = case.build_orbit()
        cyc, ca_cnt, l_hor = orbit_cycle_period_and_carry(orb)
        if cyc is not None:
            l_per, dm, d_val = cyc
            gcd_dc = math.gcd(abs(d_val), abs(case.map.c))
            div_viol = 1 if (case.is_primitive and case.map.a == 3 and (abs(d_val) % abs(case.map.c)) != 0) else 0
        else:
            l_per, dm, d_val, gcd_dc, div_viol = (0, 0, 0, 0, 0)
        return {
            "name": case.name,
            "family": case.foil_family,
            "c": case.map.c,
            "is_primitive": case.is_primitive,
            "periodic": cyc is not None,
            "L_per": l_per,
            "m_per": dm,
            "gcd_dc": gcd_dc,
            "div_viol": div_viol,
            "ca_cnt": ca_cnt,
            "l_hor": l_hor,
            "ca_ratio": round(float(ca_cnt) / float(l_hor), 5),
        }

    case_rows = tuple(map(_eval_case, gate26.cases))
    div_viols = sum(int(r["div_viol"]) for r in case_rows)
    coprime_rows = tuple(r for r in walk_rows if (not bool(r["p_div_c"])) and int(r["a"]) == 3)
    pdiv_rows = tuple(r for r in walk_rows if bool(r["p_div_c"]))
    max_sig2_coprime = max(float(r["sig2_2step"]) for r in coprime_rows)
    min_sig2_p_div_c = min(float(r["sig2_2step"]) for r in pdiv_rows)
    max_tv_coprime_p139 = max(float(r["ballot_tv"]) for r in coprime_rows if int(r["p_mod"]) == 139)
    x17_row = next(r for r in case_rows if r["name"] == "foil1a_3x_minus_1_x17")
    return {
        "exact_viols": comm_viols + trap_viols + stoch_viols + f1a_sym_viols + div_viols,
        "comm_viols": comm_viols,
        "trap_viols": trap_viols,
        "stoch_viols": stoch_viols,
        "f1a_sym_viols": f1a_sym_viols,
        "div_viols": div_viols,
        "max_sig2_coprime": max_sig2_coprime,
        "min_sig2_p_div_c": min_sig2_p_div_c,
        "max_tv_coprime_p139": max_tv_coprime_p139,
        "x17_ca_ratio": float(x17_row["ca_ratio"]),
        "x17_gcd_dc": int(x17_row["gcd_dc"]),
        "x17_d139_coprime_f1a": (int(x17_row["gcd_dc"]) == 1),
        "walk_rows": walk_rows,
        "case_rows": case_rows,
    }


def upward_exit_backward_tree_and_multishell_audit(
    max_bits: int = 14,
) -> Dict[str, object]:
    """Audit 3: `#579` upward-exit backward preimages `T_{a,c}^{-1}`, `L_up*/B`, & `B -> B+1` ratio."""
    top_b = max(8, min(14, max_bits))
    b_even = tuple(range(6, top_b + 1, 2))
    map_specs = (
        ("3x+1", 3, 1, False),
        ("3x-1", 3, -1, False),
        ("3x+5", 3, 5, False),
        ("3x+13", 3, 13, False),
        ("5x+1", 5, 1, False),
        ("F3_top", 3, 1, True),
    )

    def _eval_even(item: Tuple[int, Tuple[str, int, int, bool]]) -> Dict[str, object]:
        b_len, (label, a_val, c_val, is_f3) = item
        s_mult = ((1 << b_len) - 1) if is_f3 else 1
        prof = upward_exit_backward_preimage_profile(
            b_len,
            2 * b_len,
            a_val=a_val,
            c_val=c_val,
            shell_mult=s_mult,
        )
        return {
            "B": b_len,
            "L": 2 * b_len,
            "map": label,
            "up_cnt": int(prof["up_cnt"]),
            "up_density": round(float(prof["up_density"]), 6),
            "top_sixth_viols": int(prof["top_sixth_viols"]),
            "mod4_lock_viols": int(prof["mod4_lock_viols"]),
            "inv_viols": int(prof["inv_viols"]),
            "odd_pre_frac": round(float(prof["odd_preimage_frac"]), 4),
            "entry_below_frac": round(float(prof["entry_below_frac_of_odd"]), 4),
            "internal_recirc_frac": round(float(prof["internal_recirc_frac_of_odd"]), 4),
            "branching_mean": round(float(prof["branching_mean"]), 4),
            "l_up_star": int(prof["l_up_star"]),
            "l_up_star_over_b": round(float(prof["l_up_star_over_b"]), 4),
        }

    rows = tuple(map(_eval_even, product(b_even, map_specs)))
    consec_b = tuple(range(6, min(13, top_b - 1) + 1))

    def _eval_consec(b_len: int) -> Dict[str, object]:
        p0 = upward_exit_backward_preimage_profile(b_len, 2 * b_len, 3, 1, 1)
        p1 = upward_exit_backward_preimage_profile(b_len + 1, 2 * (b_len + 1), 3, 1, 1)
        pm = upward_exit_backward_preimage_profile(b_len, 2 * b_len, 3, -1, 1)
        p13 = upward_exit_backward_preimage_profile(b_len, 2 * b_len, 3, 13, 1)
        d0 = float(p0["up_density"])
        d1 = float(p1["up_density"])
        return {
            "B": b_len,
            "dens_3p1": round(d0, 6),
            "dens_3p1_next": round(d1, 6),
            "ratio_next": round((d1 / d0) if d0 > 0.0 else 0.0, 4),
            "dens_3m1": round(float(pm["up_density"]), 6),
            "dens_3p13": round(float(p13["up_density"]), 6),
            "l_up_star_3p1": int(p0["l_up_star"]),
            "l_up_star_3m1": int(pm["l_up_star"]),
            "l_up_star_3p13": int(p13["l_up_star"]),
        }

    consec_rows = tuple(map(_eval_consec, consec_b))
    top_sixth_viols = sum(int(r["top_sixth_viols"]) for r in rows)
    mod4_lock_viols = sum(int(r["mod4_lock_viols"]) for r in rows)
    inv_viols = sum(int(r["inv_viols"]) for r in rows)
    last_by_map = {r["map"]: r for r in rows if int(r["B"]) == top_b}
    d_p1 = float(last_by_map["3x+1"]["up_density"])
    d_m1 = float(last_by_map["3x-1"]["up_density"])
    d_13 = float(last_by_map["3x+13"]["up_density"])
    upward_f1a_overlap_high_b = abs(d_p1 - d_m1) <= 0.01 and abs(d_p1 - d_13) <= 0.01
    return {
        "exact_viols": top_sixth_viols + mod4_lock_viols + inv_viols,
        "top_sixth_viols": top_sixth_viols,
        "mod4_lock_viols": mod4_lock_viols,
        "inv_viols": inv_viols,
        "last_b": top_b,
        "last_dens_3p1": d_p1,
        "last_dens_3m1": d_m1,
        "last_dens_3p13": d_13,
        "last_dens_5x1": float(last_by_map["5x+1"]["up_density"]),
        "last_entry_frac_3p1": float(last_by_map["3x+1"]["entry_below_frac"]),
        "last_recirc_frac_3p1": float(last_by_map["3x+1"]["internal_recirc_frac"]),
        "last_l_up_over_b_3p1": float(last_by_map["3x+1"]["l_up_star_over_b"]),
        "last_l_up_over_b_3m1": float(last_by_map["3x-1"]["l_up_star_over_b"]),
        "last_l_up_over_b_3p13": float(last_by_map["3x+13"]["l_up_star_over_b"]),
        "max_consec_ratio": max(float(r["ratio_next"]) for r in consec_rows),
        "upward_f1a_overlap_high_b": upward_f1a_overlap_high_b,
        "rows": rows,
        "consec_rows": consec_rows,
    }


def nonabelian_dual_carry_foil_gate_and_champion_audit(
    max_bits: int = 12,
) -> Dict[str, object]:
    """Audit 4: Screen `NonAbelianDualCompressionCarryHypothesis` vs 26-case gate & non-periodic champions."""
    top_b = max(8, min(12, max_bits))
    b_list = tuple(range(6, top_b + 1, 2))
    hyp = NonAbelianDualCompressionCarryHypothesis()
    gate26 = build_mod3_augmented_26_foil_gate()
    rep26: FoilReport = gate26.screen(hyp)

    map_specs = (
        ("3x+1", 3, 1),
        ("3x-1", 3, -1),
        ("3x+5", 3, 5),
        ("3x+13", 3, 13),
    )

    def _eval_nonper(item: Tuple[int, Tuple[str, int, int]]) -> Dict[str, object]:
        b_len, (label, a_val, c_val) = item
        l_steps = 2 * b_len
        sm = ShortcutMap(a_val, c_val)
        lo = 1 << b_len
        hi = 1 << (b_len + 1)

        def _nonper_info(x0: int) -> Optional[Tuple[int, float, int]]:
            orb = sm.orbit(x0, l_steps)
            if not orb.in_strict_ballot:
                return None
            cyc, ca_cnt, _l_h = orbit_cycle_period_and_carry(orb)
            if cyc is not None:
                return None
            prof = dual_compression_and_v3_shift_profile(x0, l_steps, a_val=a_val, c_val=c_val, shell_b=b_len)
            ca_gt = 1 if ((1 << (l_steps + 1)) * (3 ** ca_cnt)) > (3 ** l_steps) else 0
            comp = 1 if bool(prof["dual_compressed"]) else 0
            return (comp, float(ca_cnt) / float(l_steps), ca_gt)

        hits = tuple(
            info
            for info in map(_nonper_info, range(lo + 1, hi, 2))
            if info is not None
        )
        n_nonper = len(hits)
        both_cnt = sum(1 for h in hits if h[0] == 1 and h[2] == 1)
        mean_ca = (sum(h[1] for h in hits) / float(n_nonper)) if n_nonper > 0 else 0.0
        min_ca = min((h[1] for h in hits), default=0.0)
        return {
            "B": b_len,
            "L": l_steps,
            "map": label,
            "nonper_ballot_cnt": n_nonper,
            "nonper_pass_cnt": both_cnt,
            "nonper_pass_frac": round((float(both_cnt) / float(n_nonper)) if n_nonper > 0 else 0.0, 4),
            "mean_ca_rate": round(mean_ca, 5),
            "min_ca_rate": round(min_ca, 5),
        }

    nonper_rows = tuple(map(_eval_nonper, product(b_list, map_specs)))
    last_nonper = {r["map"]: r for r in nonper_rows if int(r["B"]) == top_b}
    nonperiodic_f1a_overlap = (
        int(last_nonper["3x-1"]["nonper_pass_cnt"]) > 0
        and int(last_nonper["3x+13"]["nonper_pass_cnt"]) > 0
        and abs(float(last_nonper["3x+1"]["mean_ca_rate"]) - float(last_nonper["3x-1"]["mean_ca_rate"])) < 0.02
    )
    return {
        "exact_viols": 0,
        "foil_gate_26_verdict": rep26.verdict.value,
        "foil_gate_26_killed_by": rep26.killed_by,
        "foil_gate_26_killed_count": len(rep26.killed_by),
        "foil_gate_26_prim": rep26.primitive_summary,
        "foil_gate_26_scaled": rep26.scaled_summary,
        "last_b": top_b,
        "nonper_3p1_cnt": int(last_nonper["3x+1"]["nonper_pass_cnt"]),
        "nonper_3m1_cnt": int(last_nonper["3x-1"]["nonper_pass_cnt"]),
        "nonper_3p13_cnt": int(last_nonper["3x+13"]["nonper_pass_cnt"]),
        "mean_ca_3p1": float(last_nonper["3x+1"]["mean_ca_rate"]),
        "mean_ca_3m1": float(last_nonper["3x-1"]["mean_ca_rate"]),
        "mean_ca_3p13": float(last_nonper["3x+13"]["mean_ca_rate"]),
        "nonperiodic_f1a_overlap": nonperiodic_f1a_overlap,
        "nonper_rows": nonper_rows,
    }


@dataclass(frozen=True)
class SignedMellinModPBackwardConfig:
    """Configuration for signed inter-shell Mellin, `F_p` walk, `#579` backward tree, & mod-p dual sprint."""

    max_bits: int = 16
    max_ballot_l: int = 12
    max_up_bits: int = 14
    max_foil_bits: int = 12
    seed: int = 42


class SignedMellinModPBackwardProbe(BarrierSprintProbe):
    """Reusable probe testing signed inter-shell Mellin, `F_p` affine walk, `#579` backward tree, & dual carry."""

    @property
    def name(self) -> str:
        return "signed_mellin_modp_backward_sprint"

    def run(self, config: Optional[SignedMellinModPBackwardConfig] = None) -> ProbeResult:
        cfg = config if config is not None else SignedMellinModPBackwardConfig()
        a1 = signed_inter_shell_and_linear_arc_audit(max_bits=cfg.max_bits)
        a2 = nonabelian_modp_walk_and_cycle_divisor_audit(max_ballot_l=cfg.max_ballot_l)
        a3 = upward_exit_backward_tree_and_multishell_audit(max_bits=cfg.max_up_bits)
        a4 = nonabelian_dual_carry_foil_gate_and_champion_audit(max_bits=cfg.max_foil_bits)

        exact_viols = (
            int(a1["exact_viols"])
            + int(a2["exact_viols"])
            + int(a3["exact_viols"])
            + int(a4["exact_viols"])
        )

        # Require zero exact viols plus either Front I unconditional clearance OR Front II 26-foil + non-periodic separation.
        front1_closed = bool(a1["inter_shell_clears_main"]) and bool(a1["lin_f1a_non_diluting"])
        front2_closed = (
            (a4["foil_gate_26_verdict"] == "PASSED")
            and (not bool(a4["nonperiodic_f1a_overlap"]))
            and (not bool(a3["upward_f1a_overlap_high_b"]))
        )
        if exact_viols == 0 and (front1_closed or front2_closed):
            verdict = Verdict.PASSED
            evidence_mode = "cleared_unconditional_wall1_mechanism"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0230_signed_mellin_1step_modp_x17_and_nonperiodic_overlap_barrier"

        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "a1_flat_recon_viols": a1["flat_recon_viols"],
            "a1_fejer_recon_viols": a1["fejer_recon_viols"],
            "a1_lin_recon_viols": a1["lin_recon_viols"],
            "a1_conj_viols": a1["conj_viols"],
            "a1_inter_shell_clears_main": a1["inter_shell_clears_main"],
            "a1_lin_f1a_non_diluting": a1["lin_f1a_non_diluting"],
            "a1_last_b": a1["last_b"],
            "a1_last_half_flat_signed": a1["last_half_flat_signed"],
            "a1_last_half_flat_abs": a1["last_half_flat_abs"],
            "a1_last_half_flat_cancel": a1["last_half_flat_cancel"],
            "a1_last_half_fejer_signed": a1["last_half_fejer_signed"],
            "a1_last_half_fejer_abs": a1["last_half_fejer_abs"],
            "a1_last_half_lin_disc_scaled": a1["last_half_lin_disc_scaled"],
            "a1_last_half_lin_major_share": a1["last_half_lin_major_share"],
            "a1_last_half_f1a_lin_gap": a1["last_half_f1a_lin_gap"],
            "a1_last_half_f13_lin_gap": a1["last_half_f13_lin_gap"],
            "a1_last_quarter_flat_signed": a1["last_quarter_flat_signed"],
            "a1_last_quarter_fejer_signed": a1["last_quarter_fejer_signed"],
            "foil2_separated": a1["foil2_separated"],
            "a2_comm_viols": a2["comm_viols"],
            "a2_trap_viols": a2["trap_viols"],
            "a2_stoch_viols": a2["stoch_viols"],
            "a2_f1a_sym_viols": a2["f1a_sym_viols"],
            "a2_div_viols": a2["div_viols"],
            "a2_max_sig2_coprime": a2["max_sig2_coprime"],
            "a2_min_sig2_p_div_c": a2["min_sig2_p_div_c"],
            "a2_max_tv_coprime_p139": a2["max_tv_coprime_p139"],
            "a2_x17_ca_ratio": a2["x17_ca_ratio"],
            "a2_x17_d139_coprime_f1a": a2["x17_d139_coprime_f1a"],
            "a3_top_sixth_viols": a3["top_sixth_viols"],
            "a3_mod4_lock_viols": a3["mod4_lock_viols"],
            "a3_inv_viols": a3["inv_viols"],
            "a3_last_dens_3p1": a3["last_dens_3p1"],
            "a3_last_dens_3m1": a3["last_dens_3m1"],
            "a3_last_dens_3p13": a3["last_dens_3p13"],
            "a3_last_dens_5x1": a3["last_dens_5x1"],
            "a3_last_entry_frac_3p1": a3["last_entry_frac_3p1"],
            "a3_last_recirc_frac_3p1": a3["last_recirc_frac_3p1"],
            "a3_last_l_up_over_b_3p1": a3["last_l_up_over_b_3p1"],
            "a3_last_l_up_over_b_3m1": a3["last_l_up_over_b_3m1"],
            "a3_last_l_up_over_b_3p13": a3["last_l_up_over_b_3p13"],
            "a3_max_consec_ratio": a3["max_consec_ratio"],
            "a3_upward_f1a_overlap_high_b": a3["upward_f1a_overlap_high_b"],
            "foil_gate_26_verdict": a4["foil_gate_26_verdict"],
            "foil_gate_26_killed_count": a4["foil_gate_26_killed_count"],
            "a4_nonper_3p1_cnt": a4["nonper_3p1_cnt"],
            "a4_nonper_3m1_cnt": a4["nonper_3m1_cnt"],
            "a4_nonper_3p13_cnt": a4["nonper_3p13_cnt"],
            "a4_mean_ca_3p1": a4["mean_ca_3p1"],
            "a4_mean_ca_3m1": a4["mean_ca_3m1"],
            "a4_mean_ca_3p13": a4["mean_ca_3p13"],
            "a4_nonperiodic_f1a_overlap": a4["nonperiodic_f1a_overlap"],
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
                        "id": "DE-0230",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "foil_26_killed_by": a4["foil_gate_26_killed_by"],
                        "x17_ca_ratio": a2["x17_ca_ratio"],
                        "nonperiodic_f1a_overlap": a4["nonperiodic_f1a_overlap"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "NonAbelianDualCompressionCarryHypothesis",
    "SignedMellinModPBackwardConfig",
    "SignedMellinModPBackwardProbe",
    "nonabelian_dual_carry_foil_gate_and_champion_audit",
    "nonabelian_modp_walk_and_cycle_divisor_audit",
    "signed_inter_shell_and_linear_arc_audit",
    "upward_exit_backward_tree_and_multishell_audit",
]


# APAF Bioinformatics | signed_mellin_modp_backward_sprint.py | Approved | 2026-12-19
