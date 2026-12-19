"""Wall 1 v3-Weighted Lyapunov, Top-6.82% Binomial-Markov Conductor Shell, Syracuse-Time Mellin, & Dual abc Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import product
import math
from typing import Dict, Optional, Tuple

from .foil_gate import FoilReport, Hypothesis, build_extended_24_foil_gate
from .fourier_2adic import binomial_markov_conductor_shell_decomp, exact_mu_table
from .grid2d import CRAMER_TILT, foil2_continuation_separation
from .models import Orbit, Verdict
from .orbit_census import (
    dual_quotient_abc_champion_profile,
    shell_ballot_and_upward_exit_census,
)
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe
from .three_adic_ops import (
    syracuse_ballot_three_adic_spectrum,
    v3_weighted_lyapunov_step,
)

_P_TILT = CRAMER_TILT.p


@dataclass(frozen=True)
class DualShortIntervalQuotientAnchorHypothesis(Hypothesis):
    """Falsifiable Front II ansatz claiming strict-ballot `a=3, c>0` trajectories cannot sustain `0 < q_L < x_0`."""

    @property
    def name(self) -> str:
        return "DualShortIntervalQuotientAnchorHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        if orbit.map.a != 3 or orbit.map.c <= 0 or orbit.horizon < 63 or not orbit.in_strict_ballot:
            return False
        prof = dual_quotient_abc_champion_profile(
            orbit.x0,
            orbit.horizon,
            a_val=orbit.map.a,
            c_val=orbit.map.c,
        )
        q_l = int(prof["q_l"])
        return (int(prof["quot_rem_viol"]) == 0) and (0 < q_l < orbit.x0)


def v3_weighted_lyapunov_contraction_audit(
    max_bits: int = 16,
) -> Dict[str, object]:
    """Audit 1: `v_3(r)`-weighted Lyapunov potential `V_n(lambda, k)` contraction & `j=0` teleportation flux."""
    top_b = max(10, min(16, max_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)
    b_list = tuple(range(8, top_b + 1, 2))
    lam_list = (1.0 / 3.0, 0.5, 2.0 / 3.0)

    def _eval_bl(pair: Tuple[int, float]) -> Dict[str, object]:
        b_len, lam = pair
        k_win = b_len // 2
        st = v3_weighted_lyapunov_step(
            mu_tbl[b_len - 1],
            mu_tbl[b_len],
            b_len,
            k_win,
            lam=lam,
            p_val=_P_TILT,
        )
        return {
            "B": b_len,
            "k": k_win,
            "lam": round(lam, 4),
            "c_rate": round(float(st["contraction_rate"]), 5),
            "step_ratio": round(float(st["step_ratio"]), 5),
            "v_prev": float(st["v_prev"]),
            "v_cur": float(st["v_cur"]),
            "w_tele_over_j0": round(float(st["w_tele_over_w_j0"]), 5),
            "delta_j0_cs": round(float(st["delta_j0_over_cs"]), 5),
            "net_flux_over_v": round(float(st["net_flux_over_vprev"]), 5),
            "k_ceil_over_b": round(float(st["effective_k_ceiling_over_b"]), 5),
            "ge1_bound_viol": int(st["ge1_bound_viol"]),
            "j0_id_err": float(st["j0_id_err"]),
            "total_bound_viol": int(st["total_bound_viol"]),
        }

    rows = tuple(map(_eval_bl, product(b_list, lam_list)))
    ge1_viols = sum(int(r["ge1_bound_viol"]) for r in rows)
    j0_id_viols = sum(1 for r in rows if float(r["j0_id_err"]) > 1e-12)
    total_viols = sum(int(r["total_bound_viol"]) for r in rows)

    half_rows = tuple(r for r in rows if abs(float(r["lam"]) - 0.5) < 1e-3)
    third_rows = tuple(r for r in rows if abs(float(r["lam"]) - (1.0 / 3.0)) < 1e-3)
    uniform_half_contraction_ok = all(
        (float(r["step_ratio"]) < float(r["c_rate"])) and (float(r["net_flux_over_v"]) <= 0.0)
        for r in half_rows
        if int(r["B"]) >= 10
    )
    _, foil2_ok = foil2_continuation_separation((6, 8, 10))
    last_half = half_rows[-1]
    last_third = third_rows[-1]
    return {
        "rows": rows,
        "half_rows": half_rows,
        "third_rows": third_rows,
        "ge1_viols": ge1_viols,
        "j0_id_viols": j0_id_viols,
        "total_viols": total_viols,
        "exact_viols": ge1_viols + j0_id_viols + total_viols,
        "uniform_half_contraction_ok": uniform_half_contraction_ok,
        "foil2_separated": foil2_ok,
        "last_half_step_ratio": float(last_half["step_ratio"]),
        "last_half_c_rate": float(last_half["c_rate"]),
        "last_half_w_tele_over_j0": float(last_half["w_tele_over_j0"]),
        "last_half_delta_j0_cs": float(last_half["delta_j0_cs"]),
        "last_half_net_flux_over_v": float(last_half["net_flux_over_v"]),
        "last_half_k_ceil_over_b": float(last_half["k_ceil_over_b"]),
        "last_third_step_ratio": float(last_third["step_ratio"]),
        "last_third_c_rate": float(last_third["c_rate"]),
        "last_third_net_flux_over_v": float(last_third["net_flux_over_v"]),
    }


def binomial_markov_top_shell_and_cube_root_phase_audit(
    max_bits: int = 16,
) -> Dict[str, object]:
    """Audit 2: Binomial-Markov conductor-shell reconstruction `Delta_{B-d}(B)` & mod-`3` phase sectors."""
    top_b = max(10, min(16, max_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)
    b_list = tuple(range(8, top_b + 1, 2))

    def _eval_bk(pair: Tuple[int, int]) -> Dict[str, object]:
        b_len, k_div = pair
        k_win = max(2, b_len // k_div)
        dec = binomial_markov_conductor_shell_decomp(mu_tbl, b_len, k_win, p_val=_P_TILT)
        d_rows = dec["depth_rows"]
        return {
            "B": b_len,
            "k": k_win,
            "d_max": int(dec["d_max"]),
            "m_crit": int(dec["m_crit"]),
            "w_b_ik": float(dec["w_b_ik"]),
            "coset_rem_w": float(dec["coset_rem_w"]),
            "sum_signed_top": float(dec["sum_signed_top"]),
            "sum_abs_top": float(dec["sum_abs_top"]),
            "sum_cs_binom_top": float(dec["sum_cs_binom_top"]),
            "abs_signed_over_cs": round(float(dec["abs_signed_over_cs_binom"]), 5),
            "cs_binom_over_w": round(
                float(dec["sum_cs_binom_top"]) / max(1e-300, float(dec["w_b_ik"])),
                5,
            ),
            "signed_top_over_w": round(
                float(dec["sum_signed_top"]) / max(1e-300, float(dec["w_b_ik"])),
                5,
            ),
            "m0_max_ratio": round(float(dec["m0_max_abs_ratio"]), 5),
            "pre_crit_max_ratio": round(float(dec["pre_crit_max_abs_ratio"]), 5),
            "post_crit_max_ratio": round(float(dec["post_crit_max_abs_ratio"]), 5),
            "pre_crit_sec_imb": round(float(dec["pre_crit_max_sec_imb"]), 5),
            "post_crit_sec_imb": round(float(dec["post_crit_max_sec_imb"]), 5),
            "total_recon_err": float(dec["total_recon_err"]),
            "max_shell_id_err": float(dec["max_shell_id_err"]),
            "max_sector_err": float(dec["max_sector_err"]),
            "last_d_ratio": round(float(d_rows[-1]["abs_delta_over_cs_binom"]), 5),
        }

    jobs = tuple(product(b_list, (2, 4)))
    rows = tuple(map(_eval_bk, jobs))
    half_rows = tuple(r for r in rows if int(r["k"]) == (int(r["B"]) // 2))
    shell_id_viols = sum(
        1
        for r in rows
        if (float(r["max_shell_id_err"]) > 1e-11) or (float(r["total_recon_err"]) > 1e-11)
    )
    sector_viols = sum(1 for r in rows if float(r["max_sector_err"]) > 1e-12)
    last_half = half_rows[-1]
    top_cs_exceeds_w = float(last_half["cs_binom_over_w"]) > 1.0
    return {
        "rows": rows,
        "half_rows": half_rows,
        "shell_id_viols": shell_id_viols,
        "sector_viols": sector_viols,
        "exact_viols": shell_id_viols + sector_viols,
        "top_cs_exceeds_w": top_cs_exceeds_w,
        "last_cs_binom_over_w": float(last_half["cs_binom_over_w"]),
        "last_abs_signed_over_cs": float(last_half["abs_signed_over_cs"]),
        "last_signed_top_over_w": float(last_half["signed_top_over_w"]),
        "last_m0_max_ratio": float(last_half["m0_max_ratio"]),
        "last_pre_crit_ratio": float(last_half["pre_crit_max_ratio"]),
        "last_post_crit_ratio": float(last_half["post_crit_max_ratio"]),
        "last_pre_crit_sec_imb": float(last_half["pre_crit_sec_imb"]),
        "last_post_crit_sec_imb": float(last_half["post_crit_sec_imb"]),
    }


def syracuse_time_ballot_three_adic_mellin_audit(
    max_m: int = 8,
) -> Dict[str, object]:
    """Audit 3: Tao geometric renewal `Syr_M` vs. strict Syracuse ballot `B_M^{syr}` 3-adic Mellin spectrum."""
    top_m = max(4, min(8, max_m))
    m_list = tuple(range(3, top_m + 1))

    def _eval_m(m_odd: int) -> Dict[str, object]:
        sp = syracuse_ballot_three_adic_spectrum(m_odd)
        return {
            "M": m_odd,
            "S_max": int(sp["s_max"]),
            "mod3": int(sp["mod3"]),
            "card_bal": int(sp["card_ballot"]),
            "s_mean_haar": round(float(sp["s_mean_haar"]), 4),
            "dp_word_viols": int(sp["dp_word_viols"]),
            "parseval_viols": int(sp["parseval_viols"]),
            "conj_viols": int(sp["conj_viols"]),
            "tao_linf": round(float(sp["tao_unit_linf"]), 5),
            "bal_unif_linf": round(float(sp["bal_unif_unit_linf"]), 5),
            "bal_haar_linf": round(float(sp["bal_haar_unit_linf"]), 5),
            "bal_haar_l2": float(sp["bal_haar_unit_l2_avg"]),
            "s4_top_tao": round(float(sp["s4_top_tao"]), 4),
            "s4_top_haar": round(float(sp["s4_top_haar"]), 4),
            "cs3_tao_main": round(float(sp["cs3_over_main_tao"]), 4),
            "cs3_unif_main": round(float(sp["cs3_over_main_unif"]), 4),
            "cs3_haar_main": round(float(sp["cs3_over_main_haar"]), 4),
        }

    rows = tuple(map(_eval_m, m_list))
    dp_viols = sum(int(r["dp_word_viols"]) for r in rows)
    parseval_viols = sum(int(r["parseval_viols"]) for r in rows)
    conj_viols = sum(int(r["conj_viols"]) for r in rows)
    last = rows[-1]
    return {
        "rows": rows,
        "dp_viols": dp_viols,
        "parseval_viols": parseval_viols,
        "conj_viols": conj_viols,
        "exact_viols": dp_viols + parseval_viols + conj_viols,
        "last_tao_linf": float(last["tao_linf"]),
        "last_bal_unif_linf": float(last["bal_unif_linf"]),
        "last_bal_haar_linf": float(last["bal_haar_linf"]),
        "last_s4_top_tao": float(last["s4_top_tao"]),
        "last_s4_top_haar": float(last["s4_top_haar"]),
        "last_cs3_tao_main": float(last["cs3_tao_main"]),
        "last_cs3_unif_main": float(last["cs3_unif_main"]),
        "last_cs3_haar_main": float(last["cs3_haar_main"]),
    }


def dual_quotient_abc_and_foil_gate_audit(
    max_bits: int = 14,
    max_champ_bits: int = 10,
) -> Dict[str, object]:
    """Audit 4: `#564` quotient-remainder `q_L, r_L`, coprime `abc` radical quality, & 24-case FoilGate."""
    top_b = max(8, min(14, max_bits))
    champ_top = max(6, min(10, max_champ_bits))
    b_list = tuple(range(6, top_b + 1, 2))
    map_specs = (
        ("3x+1", 3, 1, 1),
        ("3x-1", 3, -1, 1),
        ("3x+5", 3, 5, 1),
        ("F3_k5", 3, 1, 5),
    )

    def _scan_shell(job: Tuple[int, Tuple[str, int, int, int]]) -> Dict[str, object]:
        b_len, (label, a_val, c_val, k_shift) = job
        l_steps = 2 * b_len
        lo = k_shift * (1 << b_len) + 1
        hi = (k_shift + 1) * (1 << b_len)

        def _acc(
            state: Tuple[int, int, int, int, int, float, float, float, float],
            x0: int,
        ) -> Tuple[int, int, int, int, int, float, float, float, float]:
            surv, qv, cv, qpos, qneg, min_qx, max_qx, sum_abc, max_abc = state
            prof = dual_quotient_abc_champion_profile(x0, l_steps, a_val=a_val, c_val=c_val)
            qv_n = qv + int(prof["quot_rem_viol"])
            cv_n = cv + int(prof["coprime_eq_viol"])
            if not bool(prof["in_strict_ballot"]):
                return (surv, qv_n, cv_n, qpos, qneg, min_qx, max_qx, sum_abc, max_abc)
            qx = float(prof["q_over_x0"])
            abc_q = float(prof["abc_quality"])
            sgn = int(prof["signed_shift_sign"])
            qp_n = qpos + (1 if sgn > 0 else 0)
            qn_n = qneg + (1 if sgn < 0 else 0)
            min_n = qx if surv == 0 else min(min_qx, qx)
            max_n = qx if surv == 0 else max(max_qx, qx)
            return (surv + 1, qv_n, cv_n, qp_n, qn_n, min_n, max_n, sum_abc + abc_q, max(max_abc, abc_q))

        surv, qv, cv, qpos, qneg, min_qx, max_qx, sum_abc, max_abc = reduce(
            _acc,
            range(lo, hi, 2),
            (0, 0, 0, 0, 0, 0.0, 0.0, 0.0, 0.0),
        )
        mean_abc = (sum_abc / float(surv)) if surv > 0 else 0.0
        return {
            "B": b_len,
            "L": l_steps,
            "map": label,
            "surv": surv,
            "q_pos": qpos,
            "q_neg": qneg,
            "min_q_x0": round(min_qx, 4),
            "max_q_x0": round(max_qx, 4),
            "mean_abc": round(mean_abc, 4),
            "max_abc": round(max_abc, 4),
            "quot_viols": qv,
            "coprime_viols": cv,
        }

    shell_rows = tuple(map(_scan_shell, product(b_list, map_specs)))

    def _champ_row(pair: Tuple[int, Tuple[str, int, int]]) -> Dict[str, object]:
        b_len, (label, a_val, c_val) = pair
        cen = shell_ballot_and_upward_exit_census(
            b_len=b_len,
            map_a=a_val,
            map_c=c_val,
            max_steps=max(120, 21 * b_len),
        )
        seed = int(cen["max_seed"])
        l_star = max(1, int(cen["max_ballot_L"]))
        prof = dual_quotient_abc_champion_profile(seed, l_star, a_val=a_val, c_val=c_val)
        return {
            "B": b_len,
            "map": label,
            "seed": seed,
            "L_star": l_star,
            "m_ones": int(prof["m_ones"]),
            "q_over_x0": round(float(prof["q_over_x0"]), 5),
            "abc_quality": round(float(prof["abc_quality"]), 4),
            "abc_exact": bool(prof["abc_is_exact"]),
            "quot_viols": int(prof["quot_rem_viol"]),
            "coprime_viols": int(prof["coprime_eq_viol"]),
        }

    champ_jobs = tuple(product(range(6, champ_top + 1, 2), (("3x+1", 3, 1), ("3x-1", 3, -1))))
    champ_rows = tuple(map(_champ_row, champ_jobs))

    gate = build_extended_24_foil_gate()
    hyp = DualShortIntervalQuotientAnchorHypothesis()
    report: FoilReport = gate.screen(hyp)

    quot_viols = sum(int(r["quot_viols"]) for r in shell_rows) + sum(int(r["quot_viols"]) for r in champ_rows)
    coprime_viols = sum(int(r["coprime_viols"]) for r in shell_rows) + sum(int(r["coprime_viols"]) for r in champ_rows)
    p3_rows = tuple(r for r in shell_rows if r["map"] == "3x+1")
    m3_rows = tuple(r for r in shell_rows if r["map"] == "3x-1")
    p5_rows = tuple(r for r in shell_rows if r["map"] == "3x+5")
    f3_rows = tuple(r for r in shell_rows if r["map"] == "F3_k5")
    last_3p = p3_rows[-1]
    last_3m = m3_rows[-1]
    last_3p5 = p5_rows[-1]
    last_f3 = f3_rows[-1]
    last_champ_p = tuple(r for r in champ_rows if r["map"] == "3x+1")[-1]
    return {
        "shell_rows": shell_rows,
        "champ_rows": champ_rows,
        "quot_viols": quot_viols,
        "coprime_viols": coprime_viols,
        "exact_viols": quot_viols + coprime_viols,
        "last_max_abc_3p1": float(last_3p["max_abc"]),
        "last_max_abc_3m1": float(last_3m["max_abc"]),
        "last_max_abc_3p5": float(last_3p5["max_abc"]),
        "last_max_abc_f3": float(last_f3["max_abc"]),
        "last_mean_abc_3p1": float(last_3p["mean_abc"]),
        "last_max_qx_3p1": float(last_3p["max_q_x0"]),
        "last_max_qx_3p5": float(last_3p5["max_q_x0"]),
        "last_max_qx_f3": float(last_f3["max_q_x0"]),
        "last_champ_abc": float(last_champ_p["abc_quality"]),
        "last_champ_l": int(last_champ_p["L_star"]),
        "foil_gate_verdict": report.verdict.value,
        "foil_prim_summary": report.primitive_summary,
        "foil_scaled_summary": report.scaled_summary,
        "foil_killed_by": report.killed_by,
        "foil_killed_count": len(report.killed_by),
    }


@dataclass(frozen=True)
class V3LyapunovSyracuseConfig:
    """Configuration for `V3LyapunovSyracuseProbe`."""

    max_bits: int = 16
    max_m: int = 8
    max_abc_bits: int = 14
    seed: int = 42


class V3LyapunovSyracuseProbe(BarrierSprintProbe):
    """Zero-Lean Wall 1 v3-Lyapunov, Binomial-Markov shell, Syracuse Mellin, & dual abc sprint."""

    @property
    def name(self) -> str:
        return "v3_lyapunov_syracuse_sprint"

    def run(self, config: Optional[V3LyapunovSyracuseConfig] = None) -> ProbeResult:
        cfg = config or V3LyapunovSyracuseConfig()
        a1 = v3_weighted_lyapunov_contraction_audit(max_bits=cfg.max_bits)
        a2 = binomial_markov_top_shell_and_cube_root_phase_audit(max_bits=cfg.max_bits)
        a3 = syracuse_time_ballot_three_adic_mellin_audit(max_m=cfg.max_m)
        a4 = dual_quotient_abc_and_foil_gate_audit(max_bits=cfg.max_abc_bits)

        exact_viols = (
            int(a1["exact_viols"])
            + int(a2["exact_viols"])
            + int(a3["exact_viols"])
            + int(a4["exact_viols"])
        )
        front1_cleared = (
            bool(a1["uniform_half_contraction_ok"]) and (not bool(a2["top_cs_exceeds_w"]))
        ) or (float(a3["last_cs3_haar_main"]) < 1.0 and float(a3["last_bal_haar_linf"]) < 0.05)
        front2_cleared = (str(a4["foil_gate_verdict"]) == "PASSED") and (float(a4["last_champ_abc"]) > 1.2)

        passed_gate = (exact_viols == 0) and (front1_cleared or front2_cleared)
        verdict = Verdict.PASSED if passed_gate else Verdict.KILLED
        mode = (
            "v3_lyapunov_binomial_shell_syracuse_unconditional_closure"
            if passed_gate
            else "de0228_j0_tele_flux_binom_postcrit_syracuse_cs_and_dual_abc_barrier"
        )
        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "a1_ge1_viols": a1["ge1_viols"],
            "a1_j0_id_viols": a1["j0_id_viols"],
            "a1_total_viols": a1["total_viols"],
            "a2_shell_id_viols": a2["shell_id_viols"],
            "a2_sector_viols": a2["sector_viols"],
            "a3_dp_viols": a3["dp_viols"],
            "a3_parseval_viols": a3["parseval_viols"],
            "a3_conj_viols": a3["conj_viols"],
            "a4_quot_viols": a4["quot_viols"],
            "a4_coprime_viols": a4["coprime_viols"],
            "foil2_separated": a1["foil2_separated"],
            "uniform_half_contraction_ok": a1["uniform_half_contraction_ok"],
            "last_half_step_ratio": a1["last_half_step_ratio"],
            "last_half_c_rate": a1["last_half_c_rate"],
            "last_half_w_tele_over_j0": a1["last_half_w_tele_over_j0"],
            "last_half_delta_j0_cs": a1["last_half_delta_j0_cs"],
            "last_half_net_flux_over_v": a1["last_half_net_flux_over_v"],
            "last_half_k_ceil_over_b": a1["last_half_k_ceil_over_b"],
            "last_third_step_ratio": a1["last_third_step_ratio"],
            "last_third_c_rate": a1["last_third_c_rate"],
            "last_cs_binom_over_w": a2["last_cs_binom_over_w"],
            "last_abs_signed_over_cs": a2["last_abs_signed_over_cs"],
            "last_pre_crit_ratio": a2["last_pre_crit_ratio"],
            "last_post_crit_ratio": a2["last_post_crit_ratio"],
            "last_tao_linf": a3["last_tao_linf"],
            "last_bal_unif_linf": a3["last_bal_unif_linf"],
            "last_bal_haar_linf": a3["last_bal_haar_linf"],
            "last_cs3_tao_main": a3["last_cs3_tao_main"],
            "last_cs3_unif_main": a3["last_cs3_unif_main"],
            "last_cs3_haar_main": a3["last_cs3_haar_main"],
            "last_max_abc_3p1": a4["last_max_abc_3p1"],
            "last_max_abc_3m1": a4["last_max_abc_3m1"],
            "last_max_abc_3p5": a4["last_max_abc_3p5"],
            "last_max_abc_f3": a4["last_max_abc_f3"],
            "last_champ_abc": a4["last_champ_abc"],
            "last_champ_l": a4["last_champ_l"],
            "foil_gate_24_verdict": a4["foil_gate_verdict"],
            "foil_gate_24_killed_count": a4["foil_killed_count"],
            "audit1": a1,
            "audit2": a2,
            "audit3": a3,
            "audit4": a4,
        }
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=mode,
            seed=cfg.seed,
            metrics=metrics,
            witnesses=(
                (
                    {
                        "id": "DE-0228",
                        "probe": self.name,
                        "mode": mode,
                        "exact_viols": exact_viols,
                        "foil_killed_by": a4["foil_killed_by"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "DualShortIntervalQuotientAnchorHypothesis",
    "V3LyapunovSyracuseConfig",
    "V3LyapunovSyracuseProbe",
    "binomial_markov_top_shell_and_cube_root_phase_audit",
    "dual_quotient_abc_and_foil_gate_audit",
    "syracuse_time_ballot_three_adic_mellin_audit",
    "v3_weighted_lyapunov_contraction_audit",
]

# APAF Bioinformatics | v3_lyapunov_syracuse_sprint.py | Approved | 2026-12-19
