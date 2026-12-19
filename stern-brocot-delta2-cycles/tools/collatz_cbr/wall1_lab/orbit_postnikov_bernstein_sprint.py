"""Wall 1 Closed 3-Power Orbit Lyapunov, Postnikov Holder, Strict-Ballot 3-Adic Mellin, & Bernstein Conjugacy Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import product
import math
from typing import Dict, Optional, Tuple

from .foil_gate import FoilReport, Hypothesis, build_extended_24_foil_gate
from .fourier_2adic import exact_mu_table
from .grid2d import CRAMER_TILT, LOG2_DIV_LOG3, foil2_continuation_separation
from .harmonic_barriers import postnikov_two_adic_log_block
from .models import Orbit, Verdict
from .orbit_census import bernstein_two_adic_conjugacy_orbit
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe
from .three_adic_ops import (
    strict_ballot_three_adic_spectrum,
    three_power_orbit_energy_step,
)

_P_TILT = CRAMER_TILT.p
_Q0_PROB = 1.0 - _P_TILT


def _pair_max(a_val: Tuple[int, float], b_val: Tuple[int, float]) -> Tuple[int, float]:
    return a_val if a_val[0] >= b_val[0] else b_val


@dataclass(frozen=True)
class BernsteinTargetShellParityDensityHypothesis(Hypothesis):
    """Falsified Front II ansatz: claims `a=3, c>0` strict-ballot survivors evade supercritical Bernstein 2-adic parity."""

    @property
    def name(self) -> str:
        return "BernsteinTargetShellParityDensityHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        if orbit.map.a != 3 or orbit.map.c <= 0 or orbit.horizon < 63 or not orbit.in_strict_ballot:
            return False
        bern = bernstein_two_adic_conjugacy_orbit(
            orbit.x0,
            orbit.horizon,
            a_val=orbit.map.a,
            c_val=orbit.map.c,
        )
        parity_rate = float(bern["m_ones"]) / float(orbit.horizon)
        return (int(bern["bernstein_mod_viol"]) == 0) and (parity_rate > LOG2_DIV_LOG3)


def _coset_majorant_fejer_opt(delta: float, g4_val: float, rho_val: float, log2_rho: float) -> Tuple[float, float]:
    """Compute minimal nonnegative periodic coset-majorant Fejer exponent over alpha in (0, 1]."""
    def _eval_i(idx: int) -> Tuple[float, float]:
        alpha = float(idx) / 1000.0
        term1 = (1.0 - alpha) + delta + log2_rho
        term2 = (1.0 - alpha) * (1.0 + log2_rho) + 0.5 * delta + 0.5 * alpha * g4_val
        fejer_exp = 0.5 * delta + 0.5 * max(term1, term2)
        return (fejer_exp, alpha)

    return min(map(_eval_i, range(1, 1001)), key=lambda item: item[0])


def closed_three_power_orbit_lyapunov_audit(
    max_bits: int = 16,
) -> Dict[str, object]:
    """Audit 1: Closed 3-power orbit energy E_n(M,k), 3|r vs 3!|r cross-term, & coset-majorant barrier."""
    top_b = max(10, min(16, max_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)
    b_list = tuple(range(8, top_b + 1, 2))
    rho_val = (_P_TILT * _P_TILT) + (_Q0_PROB * _Q0_PROB)
    log2_rho = math.log2(rho_val)
    mu8 = mu_tbl[8]
    g4_d1 = math.log2(1.0 + ((2.0 * _P_TILT - 1.0) ** 4))
    g4_d8 = math.log2(sum(abs(v) ** 4 for v in mu8)) / 8.0

    def _eval_bm(pair: Tuple[int, int]) -> Dict[str, object]:
        b_len, m_mult = pair
        k_win = b_len // 2
        orbit_len = m_mult * b_len
        st = three_power_orbit_energy_step(
            mu_tbl[b_len - 1],
            mu_tbl[b_len],
            b_len,
            k_win,
            orbit_len,
            p_val=_P_TILT,
        )
        return {
            "B": b_len,
            "k": k_win,
            "M": orbit_len,
            "id_err": float(st["id_err"]),
            "tele_err": float(st["tele_err"]),
            "step_ratio": round(float(st["step_ratio"]), 5),
            "rho": round(float(st["rho"]), 5),
            "flux_over_eprev": round(float(st["flux_over_eprev"]), 5),
            "del_orb_over_eprev": round(float(st["del_orb_over_eprev"]), 5),
            "abs_orb_cxl": round(float(st["abs_del_orb_over_cs_orb"]), 5),
            "del0_ratio": round(float(st["del0_ratio"]), 5),
            "del0_div3": round(float(st["del0_div3_ratio"]), 5),
            "del0_cop3": round(float(st["del0_coprime3_ratio"]), 5),
            "del0_div3_w_sh": round(float(st["del0_div3_share_w"]), 5),
            "del_ge1_max_abs": round(float(st["del_ge1_max_abs"]), 5),
            "del_ge1_mean": round(float(st["del_ge1_mean"]), 5),
        }

    pairs = tuple(product(b_list, (1, 2)))
    rows = tuple(map(_eval_bm, pairs))
    id_viols = sum(1 for r in rows if float(r["id_err"]) > 1e-12)
    tele_viols = sum(1 for r in rows if float(r["tele_err"]) > 1e-12)

    def _majorant_row(delta: float) -> Dict[str, object]:
        e1, a1 = _coset_majorant_fejer_opt(delta, g4_d1, rho_val, log2_rho)
        e8, a8 = _coset_majorant_fejer_opt(delta, g4_d8, rho_val, log2_rho)
        e0, a0 = _coset_majorant_fejer_opt(delta, 0.0, rho_val, log2_rho)
        return {
            "delta": delta,
            "best_a1": round(a1, 3),
            "fejer_d1": round(e1, 5),
            "best_a8": round(a8, 3),
            "fejer_d8": round(e8, 5),
            "best_a0": round(a0, 3),
            "fejer_s4_const": round(e0, 5),
            "viol": 1 if min(e1, e8, e0) <= -delta else 0,
        }

    majorant_rows = tuple(map(_majorant_row, (0.01, 0.02, 0.05, 0.10, 0.20)))
    coset_majorant_viols = sum(int(r["viol"]) for r in majorant_rows)

    last_m1 = next((r for r in reversed(rows) if int(r["M"]) == int(r["B"])), rows[-1])
    last_m2 = next((r for r in reversed(rows) if int(r["M"]) == 2 * int(r["B"])), rows[-1])
    return {
        "rows": rows,
        "majorant_rows": majorant_rows,
        "id_viols": id_viols,
        "tele_viols": tele_viols,
        "coset_majorant_viols": coset_majorant_viols,
        "exact_viols": id_viols + tele_viols + coset_majorant_viols,
        "rho": round(rho_val, 5),
        "last_m1_step_ratio": float(last_m1["step_ratio"]),
        "last_m2_step_ratio": float(last_m2["step_ratio"]),
        "last_del0_ratio": float(last_m1["del0_ratio"]),
        "last_del0_div3": float(last_m1["del0_div3"]),
        "last_del0_cop3": float(last_m1["del0_cop3"]),
        "last_del_ge1_max": float(last_m1["del_ge1_max_abs"]),
        "last_m1_abs_cxl": float(last_m1["abs_orb_cxl"]),
        "last_m2_abs_cxl": float(last_m2["abs_orb_cxl"]),
        "last_fejer_d1_01": float(majorant_rows[0]["fejer_d1"]),
    }


def postnikov_log_and_top_shell_holder_audit(
    max_bits: int = 16,
) -> Dict[str, object]:
    """Audit 2: Postnikov 2-adic log linear/quadratic phase & top-shell L^p-L^{p'} Holder impossibility."""
    top_b = max(10, min(16, max_bits))
    mu_tbl = exact_mu_table(top_b, p_val=_P_TILT)
    b_list = tuple(range(8, top_b + 1, 2))

    def _eval_b(b_len: int) -> Dict[str, object]:
        k_half = b_len // 2
        res = postnikov_two_adic_log_block(b_len, mu_tbl[b_len], k_half)
        q2 = float(res["holder_q2_over_cs"])
        q4 = float(res["holder_q4_over_cs"])
        q8 = float(res["holder_q8_over_cs"])
        inf1 = float(res["linf_c_l1_e_over_cs"])
        oneinf = float(res["l1_c_linf_e_over_cs"])
        holder_worse = (q2 > 1.0) and (q4 > 1.0) and (q8 > 1.0) and (inf1 > 1.0) and (oneinf > 1.0)
        bands = tuple(round(float(x), 4) for x in res["band_abs_over_cs"])
        return {
            "B": b_len,
            "k": k_half,
            "j_lin": int(res["j_lin"]),
            "j_quad": int(res["j_quad"]),
            "linear_viols": int(res["linear_viols"]),
            "quad_viols": int(res["quad_viols"]),
            "max_ck_norm": round(float(res["max_ck_over_nwin"]), 4),
            "sqrt_inv": round(float(res["sqrt_nwin_inv"]), 4),
            "cs_q1": float(f"{float(res['cs_q1']):.4e}"),
            "abs_dtop_over_cs": round(float(res["abs_delta_top_over_cs"]), 5),
            "q2_over_cs": round(q2, 4),
            "q4_over_cs": round(q4, 4),
            "q8_over_cs": round(q8, 4),
            "linf_l1_over_cs": round(inf1, 4),
            "l1_linf_over_cs": round(oneinf, 4),
            "bands_over_cs": bands,
            "holder_worse_viol": 0 if holder_worse else 1,
        }

    rows = tuple(map(_eval_b, b_list))
    linear_viols = sum(int(r["linear_viols"]) for r in rows)
    quad_viols = sum(int(r["quad_viols"]) for r in rows)
    holder_worse_viols = sum(int(r["holder_worse_viol"]) for r in rows)
    last_row = rows[-1]
    return {
        "rows": rows,
        "linear_viols": linear_viols,
        "quad_viols": quad_viols,
        "holder_worse_viols": holder_worse_viols,
        "exact_viols": linear_viols + quad_viols,
        "last_max_ck_norm": float(last_row["max_ck_norm"]),
        "last_cs_q1": float(last_row["cs_q1"]),
        "last_abs_dtop_over_cs": float(last_row["abs_dtop_over_cs"]),
        "last_q2_over_cs": float(last_row["q2_over_cs"]),
        "last_linf_l1_over_cs": float(last_row["linf_l1_over_cs"]),
        "last_l1_linf_over_cs": float(last_row["l1_linf_over_cs"]),
    }


def strict_ballot_three_adic_mellin_audit(
    max_l: int = 14,
) -> Dict[str, object]:
    """Audit 3: #577 strict-ballot C_{L,m} 3-adic L2 collapse, 3x+1 vs 3x-1 phase flip, & Mellin-3 CS."""
    top_l = max(8, min(14, max_l))
    l_list = tuple(range(6, top_l + 1, 2))

    def _eval_l(l_steps: int) -> Dict[str, object]:
        sp = strict_ballot_three_adic_spectrum(l_steps)
        mult_viol = 0 if int(sp["max_mult"]) == 1 else 1
        l2_viol = 0 if float(sp["l2_collapse_err"]) <= 1e-10 else 1
        return {
            "L": l_steps,
            "m": int(sp["m_ones"]),
            "card_c": int(sp["card_c"]),
            "mod3": int(sp["mod3"]),
            "max_mult": int(sp["max_mult"]),
            "mult_viol": mult_viol,
            "l2_viol": l2_viol,
            "conj_viols": int(sp["conj_viols"]),
            "avg_unit_l2": float(f"{float(sp['avg_unit_l2']):.4e}"),
            "xi_spike": int(sp["xi_spike"]),
            "spike_amp": round(float(sp["spike_amp"]), 4),
            "fp_imag": round(float(sp["fp_spike_imag"]), 4),
            "fm_imag": round(float(sp["fm_spike_imag"]), 4),
            "s4_top_sh": round(float(sp["s4_top_share"]), 4),
            "k3": int(sp["k3"]),
            "box_hits": int(sp["box_hits"]),
            "cs3_over_main": round(float(sp["cs3_over_main"]), 4),
            "l1_short_win": round(float(sp["l1_short_win"]), 4),
        }

    rows = tuple(map(_eval_l, l_list))
    mult_viols = sum(int(r["mult_viol"]) for r in rows)
    l2_viols = sum(int(r["l2_viol"]) for r in rows)
    conj_viols = sum(int(r["conj_viols"]) for r in rows)
    _, foil2_ok = foil2_continuation_separation((6, 8, 10, 12))
    last_row = rows[-1]
    return {
        "rows": rows,
        "mult_viols": mult_viols,
        "l2_viols": l2_viols,
        "conj_viols": conj_viols,
        "exact_viols": mult_viols + l2_viols + conj_viols,
        "foil2_separated": foil2_ok,
        "last_spike_amp": float(last_row["spike_amp"]),
        "last_s4_top_sh": float(last_row["s4_top_sh"]),
        "last_cs3_over_main": float(last_row["cs3_over_main"]),
        "last_l1_short_win": float(last_row["l1_short_win"]),
    }


def bernstein_conjugacy_coalescence_and_foil_gate_audit(
    max_bits: int = 14,
) -> Dict[str, object]:
    """Audit 4: Bernstein 2-adic conjugacy, multi-horizon coalescence on [2^B, 2^{B+1}), & 24-case FoilGate."""
    top_b = max(8, min(14, max_bits))
    b_list = tuple(range(6, top_b + 1, 2))
    maps = (("3x+1", 3, 1), ("3x-1", 3, -1), ("3x+5", 3, 5))

    def _scan_shell(b_len: int, l_steps: int, a_val: int, c_val: int, label: str, k_shift: int = 1) -> Dict[str, object]:
        lo = k_shift * (1 << b_len)
        hi = lo + (1 << b_len)

        def _eval_x(x0: int) -> Tuple[int, int, int, int]:
            st = bernstein_two_adic_conjugacy_orbit(x0, l_steps, a_val=a_val, c_val=c_val)
            b_viol = int(st["bernstein_mod_viol"])
            e_viol = int(st["exact_eq_viol"])
            if bool(st["in_strict_ballot"]):
                return (1, b_viol, e_viol, int(st["y_l"]))
            return (0, b_viol, e_viol, -1)

        def _acc(
            state: Tuple[int, int, int, int, int, int, set],
            x0: int,
        ) -> Tuple[int, int, int, int, int, int, set]:
            surv, bv, ev, prev_x, min_gap, any_gap, ys = state
            is_s, b_v, e_v, y_l = _eval_x(x0)
            if is_s:
                ys.add(y_l)
                if prev_x >= 0:
                    gap = x0 - prev_x
                    ngap = gap if any_gap == 0 else min(min_gap, gap)
                    return (surv + 1, bv + b_v, ev + e_v, x0, ngap, 1, ys)
                return (surv + 1, bv + b_v, ev + e_v, x0, min_gap, 0, ys)
            return (surv, bv + b_v, ev + e_v, prev_x, min_gap, any_gap, ys)

        surv, b_viols, e_viols, _, min_gap, any_gap, y_set = reduce(
            _acc,
            range(lo, hi),
            (0, 0, 0, -1, 0, 0, set()),
        )
        distinct_y = len(y_set)
        return {
            "B": b_len,
            "L": l_steps,
            "map": label,
            "k_shift": k_shift,
            "surv": surv,
            "distinct_y": distinct_y,
            "merges": surv - distinct_y,
            "min_x_gap": min_gap if any_gap else 0,
            "bern_viols": b_viols,
            "eq_viols": e_viols,
        }

    shell_jobs = tuple(
        (pair[0], 2 * pair[0], pair[1][1], pair[1][2], pair[1][0], 1)
        for pair in product(b_list, maps)
    )
    shell_rows = tuple(map(lambda job: _scan_shell(*job), shell_jobs))

    # Multi-horizon depth check for B = 8..min(12, top_b), L in {2B, 3B, 4B, 5B} on 3x+1 & Foil 3 (k=5).
    mh_b = min(12, top_b)
    mh_jobs = tuple(
        (mh_b, pair[0] * mh_b, 3, 1, pair[1][0], pair[1][1])
        for pair in product((2, 3, 4, 5), (("3x+1_tgt", 1), ("3x+1_F3", 5)))
    )
    mh_rows = tuple(map(lambda job: _scan_shell(*job), mh_jobs))

    gate = build_extended_24_foil_gate()
    hyp = BernsteinTargetShellParityDensityHypothesis()
    report: FoilReport = gate.screen(hyp)

    bern_viols = sum(int(r["bern_viols"]) for r in shell_rows) + sum(int(r["bern_viols"]) for r in mh_rows)
    eq_viols = sum(int(r["eq_viols"]) for r in shell_rows) + sum(int(r["eq_viols"]) for r in mh_rows)
    total_merges = sum(int(r["merges"]) for r in shell_rows) + sum(int(r["merges"]) for r in mh_rows)
    last_3p = next((r for r in reversed(shell_rows) if r["map"] == "3x+1"), shell_rows[-1])
    last_3m = next((r for r in reversed(shell_rows) if r["map"] == "3x-1"), shell_rows[-1])
    last_3p5 = next((r for r in reversed(shell_rows) if r["map"] == "3x+5"), shell_rows[-1])
    last_mh = next((r for r in reversed(mh_rows) if r["map"] == "3x+1_tgt"), mh_rows[-1])

    return {
        "shell_rows": shell_rows,
        "mh_rows": mh_rows,
        "bern_viols": bern_viols,
        "eq_viols": eq_viols,
        "exact_viols": bern_viols + eq_viols,
        "total_merges": total_merges,
        "last_b": int(last_3p["B"]),
        "last_surv_3p1": int(last_3p["surv"]),
        "last_surv_3m1": int(last_3m["surv"]),
        "last_surv_3p5": int(last_3p5["surv"]),
        "last_min_gap_3p1": int(last_3p["min_x_gap"]),
        "last_mh_surv_3p1": int(last_mh["surv"]),
        "foil_gate_verdict": report.verdict.value,
        "foil_prim_summary": report.primitive_summary,
        "foil_scaled_summary": report.scaled_summary,
        "foil_killed_by": report.killed_by,
        "foil_killed_count": len(report.killed_by),
    }


@dataclass(frozen=True)
class OrbitPostnikovBernsteinConfig:
    """Configuration for `OrbitPostnikovBernsteinProbe` (`DE-0227`)."""

    max_bits: int = 16
    max_ballot_l: int = 14
    max_coal_bits: int = 14
    seed: int = 42


class OrbitPostnikovBernsteinProbe(BarrierSprintProbe):
    """Zero-Lean Wall 1 closed 3-power orbit, Postnikov Holder, ballot 3-adic Mellin, & Bernstein sprint."""

    @property
    def name(self) -> str:
        return "orbit_postnikov_bernstein_sprint"

    def run(self, config: Optional[OrbitPostnikovBernsteinConfig] = None) -> ProbeResult:
        cfg = config or OrbitPostnikovBernsteinConfig()
        a1 = closed_three_power_orbit_lyapunov_audit(max_bits=cfg.max_bits)
        a2 = postnikov_log_and_top_shell_holder_audit(max_bits=cfg.max_bits)
        a3 = strict_ballot_three_adic_mellin_audit(max_l=cfg.max_ballot_l)
        a4 = bernstein_conjugacy_coalescence_and_foil_gate_audit(max_bits=cfg.max_coal_bits)

        exact_viols = (
            int(a1["exact_viols"])
            + int(a2["exact_viols"])
            + int(a3["exact_viols"])
            + int(a4["exact_viols"])
        )
        # Strict Zero-Lean-First gate across Front I (orbit contraction / Holder / 3-adic Mellin) & Front II (FoilGate).
        front1_cleared = (
            (int(a1["coset_majorant_viols"]) > 0)
            or (float(a1["last_del_ge1_max"]) == 0.0 and float(a1["last_del0_ratio"]) <= 0.0)
        ) and (int(a2["holder_worse_viols"]) > 0) and (float(a3["last_cs3_over_main"]) < 1.0)
        front2_cleared = (str(a4["foil_gate_verdict"]) == "PASSED") and (int(a4["total_merges"]) > 0)

        passed_gate = (exact_viols == 0) and (front1_cleared or front2_cleared)
        verdict = Verdict.PASSED if passed_gate else Verdict.KILLED
        mode = (
            "orbit_postnikov_bernstein_unconditional_closure"
            if passed_gate
            else "de0227_orbit_lock_holder_ballot3_cs_and_zero_coalescence_barrier"
        )
        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "a1_id_viols": a1["id_viols"],
            "a1_tele_viols": a1["tele_viols"],
            "a1_majorant_viols": a1["coset_majorant_viols"],
            "a2_linear_viols": a2["linear_viols"],
            "a2_quad_viols": a2["quad_viols"],
            "a2_holder_worse_viols": a2["holder_worse_viols"],
            "a3_mult_viols": a3["mult_viols"],
            "a3_l2_viols": a3["l2_viols"],
            "a3_conj_viols": a3["conj_viols"],
            "a4_bern_viols": a4["bern_viols"],
            "a4_eq_viols": a4["eq_viols"],
            "last_m1_step_ratio": a1["last_m1_step_ratio"],
            "last_m2_step_ratio": a1["last_m2_step_ratio"],
            "rho": a1["rho"],
            "last_del0_ratio": a1["last_del0_ratio"],
            "last_del0_div3": a1["last_del0_div3"],
            "last_del0_cop3": a1["last_del0_cop3"],
            "last_del_ge1_max": a1["last_del_ge1_max"],
            "last_m2_abs_cxl": a1["last_m2_abs_cxl"],
            "last_fejer_d1_01": a1["last_fejer_d1_01"],
            "last_max_ck_norm": a2["last_max_ck_norm"],
            "last_abs_dtop_over_cs": a2["last_abs_dtop_over_cs"],
            "last_q2_over_cs": a2["last_q2_over_cs"],
            "last_linf_l1_over_cs": a2["last_linf_l1_over_cs"],
            "last_spike_amp": a3["last_spike_amp"],
            "last_s4_top_sh": a3["last_s4_top_sh"],
            "last_cs3_over_main": a3["last_cs3_over_main"],
            "foil2_separated": a3["foil2_separated"],
            "total_merges": a4["total_merges"],
            "last_surv_3p1": a4["last_surv_3p1"],
            "last_surv_3m1": a4["last_surv_3m1"],
            "last_surv_3p5": a4["last_surv_3p5"],
            "last_min_gap_3p1": a4["last_min_gap_3p1"],
            "last_mh_surv_3p1": a4["last_mh_surv_3p1"],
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
                        "id": "DE-0227",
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
    "BernsteinTargetShellParityDensityHypothesis",
    "OrbitPostnikovBernsteinConfig",
    "OrbitPostnikovBernsteinProbe",
    "bernstein_conjugacy_coalescence_and_foil_gate_audit",
    "closed_three_power_orbit_lyapunov_audit",
    "postnikov_log_and_top_shell_holder_audit",
    "strict_ballot_three_adic_mellin_audit",
]

# APAF Bioinformatics | orbit_postnikov_bernstein_sprint.py | Approved | 2026-12-19
