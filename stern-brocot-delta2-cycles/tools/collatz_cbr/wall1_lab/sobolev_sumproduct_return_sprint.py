"""Wall 1 Archimedean Ruelle-Sobolev, 2-Adic Sum-Product, Krasikov Mod-3^a, & Signed Non-Return Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain, product
import math
from typing import Dict, Optional, Tuple

from .foil_gate import (
    FoilCase,
    FoilGate,
    FoilReport,
    Hypothesis,
    build_mod3_augmented_26_foil_gate,
)
from .grid2d import CRAMER_TILT, foil2_continuation_separation
from .models import Orbit, ShortcutMap, Verdict
from .orbit_census import (
    dual_compression_and_v3_shift_profile,
    orbit_cycle_period_and_carry,
)
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe
from .spectral_operators import (
    ruelle_sobolev_transfer_profile,
    sum_product_energy_and_physical_lp_profile,
)
from .three_adic_ops import krasikov_mod3_backward_and_return_profile

_P_TILT = CRAMER_TILT.p


@dataclass(frozen=True)
class SignedReturnFreeDualCarryHypothesis(Hypothesis):
    """Falsifiable hypothesis adding unconditional `y_t > x_0` strict-ballot non-return to `#564 + gcd(D,c)==1 + #567`."""

    @property
    def name(self) -> str:
        return "SignedReturnFreeDualCarryHypothesis"

    def applies_at_shell(self, orbit: Orbit, shell_b: int) -> bool:
        if orbit.map.a != 3 or orbit.horizon < 21 or not orbit.in_strict_ballot:
            return False
        prof = dual_compression_and_v3_shift_profile(
            orbit.x0,
            orbit.horizon,
            a_val=orbit.map.a,
            c_val=orbit.map.c,
            shell_b=max(1, shell_b),
        )
        if int(prof["exact_eq_viol"]) != 0 or not bool(prof["dual_compressed"]):
            return False
        cycle_info, ca_cnt, l_hor = orbit_cycle_period_and_carry(orbit)
        if cycle_info is not None:
            _l_per, _dm, d_val = cycle_info
            if math.gcd(abs(d_val), abs(orbit.map.c)) > 1:
                return False
        if ((1 << (l_hor + 1)) * (3 ** ca_cnt)) <= (3 ** l_hor):
            return False
        # Unconditional signed non-return law for `c > 0` strict-ballot orbits (`DE-0231`).
        return all(y_val > orbit.x0 for y_val in orbit.states[1:])

    def applies(self, orbit: Orbit) -> bool:
        return self.applies_at_shell(orbit, max(1, orbit.horizon // 21))


def ruelle_sobolev_archimedean_transfer_audit(
    max_bits: int = 14,
) -> Dict[str, object]:
    """Audit 1: Smooth Archimedean Ruelle-Sobolev transfer and `{3^j}`-orbit potentials."""
    top_b = max(8, min(15, max_bits))
    b_list = tuple(range(8, top_b + 1, 2))

    def _eval_b(b_len: int) -> Dict[str, object]:
        rp = ruelle_sobolev_transfer_profile(b_len, p_val=_P_TILT, a_val=3, c_val=1)
        rm = ruelle_sobolev_transfer_profile(b_len, p_val=_P_TILT, a_val=3, c_val=-1)
        rows_p = rp["alpha_rows"]
        rows_m = rm["alpha_rows"]
        f1a_sym_viol = sum(
            1
            for idx in range(len(rows_p))
            if abs(float(rows_p[idx]["s_b1"]) - float(rows_m[idx]["s_b1"])) > 1e-11
        )
        row_half = rows_p[1]
        row_one = rows_p[3]
        twin_id_err = max(float(r["twin_id_err"]) for r in rows_p)
        win_ub_viols = sum(int(r["win_ub_viol"]) for r in rows_p)
        return {
            "B": b_len,
            "twin_id_err": twin_id_err,
            "win_ub_viols": win_ub_viols,
            "mono_viols": int(rp["mono_viols"]),
            "f1a_sym_viol": f1a_sym_viol,
            "step_ratio_05": round(float(row_half["step_ratio"]), 5),
            "diag_ub_05": round(float(row_half["diag_ub_ratio"]), 5),
            "worst_mult_05": round(float(row_half["worst_pointwise_mult"]), 3),
            "argmax_s_05": int(row_half["argmax_s"]),
            "mid_mult_05": round(float(row_half["mid_shell_mult"]), 5),
            "wrap_mult_05": round(float(row_half["wrap_mult"]), 3),
            "sob_half_over_main_05": round(float(row_half["sob_ub_half_over_main"]), 3),
            "sob_qtr_over_main_05": round(float(row_half["sob_ub_qtr_over_main"]), 3),
            "step_ratio_10": round(float(row_one["step_ratio"]), 5),
            "diag_ub_10": round(float(row_one["diag_ub_ratio"]), 5),
            "sob_half_over_main_10": round(float(row_one["sob_ub_half_over_main"]), 3),
            "orb_step_ratio": round(float(rp["orb_step_ratio"]), 5),
            "orb_diag_ub": round(float(rp["orb_diag_ub_ratio"]), 5),
            "orb_worst_mult": round(float(rp["orb_worst_mult"]), 3),
        }

    rows = tuple(map(_eval_b, b_list))
    r5 = ruelle_sobolev_transfer_profile(top_b, p_val=_P_TILT, a_val=5, c_val=1)
    twin_id_viols = sum(1 for r in rows if float(r["twin_id_err"]) > 1e-11)
    win_ub_viols = sum(int(r["win_ub_viols"]) for r in rows)
    mono_viols = sum(int(r["mono_viols"]) for r in rows)
    f1a_sym_viols = sum(int(r["f1a_sym_viol"]) for r in rows)
    last = rows[-1]
    closes_linear_k = (
        float(last["diag_ub_05"]) < 1.0
        and float(last["sob_half_over_main_05"]) <= 1.0
        and float(last["orb_diag_ub"]) < 1.0
    )
    return {
        "b_list": b_list,
        "last_b": top_b,
        "twin_id_viols": twin_id_viols,
        "win_ub_viols": win_ub_viols,
        "mono_viols": mono_viols,
        "f1a_sym_viols": f1a_sym_viols,
        "last_step_ratio_05": last["step_ratio_05"],
        "last_diag_ub_05": last["diag_ub_05"],
        "last_worst_mult_05": last["worst_mult_05"],
        "last_mid_mult_05": last["mid_mult_05"],
        "last_wrap_mult_05": last["wrap_mult_05"],
        "last_sob_half_over_main_05": last["sob_half_over_main_05"],
        "last_sob_half_over_main_10": last["sob_half_over_main_10"],
        "last_orb_step_ratio": last["orb_step_ratio"],
        "last_orb_diag_ub": last["orb_diag_ub"],
        "last_orb_worst_mult": last["orb_worst_mult"],
        "foil2_diag_ub_05": round(float(r5["alpha_rows"][1]["diag_ub_ratio"]), 5),
        "sobolev_closes_linear_k": closes_linear_k,
        "rows": rows,
    }


def sum_product_and_physical_lp_audit(
    max_sp_bits: int = 14,
) -> Dict[str, object]:
    """Audit 2: Additive-multiplicative sum-product energies, BSG bound, & physical-space `L^p` Hölder."""
    top_b = max(8, min(15, max_sp_bits))
    b_list = tuple(range(8, top_b + 1, 2))

    def _eval_bk(item: Tuple[int, str]) -> Dict[str, object]:
        b_len, mode_k = item
        k_win = (b_len // 2) if mode_k == "half" else max(2, b_len // 4)
        res = sum_product_energy_and_physical_lp_profile(b_len, k_win, p_val=_P_TILT, a_val=3, c_val=1)
        s50 = res["s50"]
        s90 = res["s90"]
        h_rows = res["holder_rows"]
        int_err = max(
            float(s50["add_int_err"]),
            float(s50["mult_int_err"]),
            float(s90["add_int_err"]),
            float(s90["mult_int_err"]),
        )
        return {
            "B": b_len,
            "k": k_win,
            "mode_k": mode_k,
            "int_err": int_err,
            "bsg_viol": int(s50["bsg_viol"]) + int(s90["bsg_viol"]),
            "imag_err": float(res["max_imag_err"]),
            "parseval_err": float(res["phys_parseval_err"]),
            "sz50": int(s50["size"]),
            "sz90": int(s90["size"]),
            "kplus_50": round(float(s50["kappa_plus"]), 5),
            "kmult_50": round(float(s50["kappa_mult"]), 5),
            "kplus_90": round(float(s90["kappa_plus"]), 5),
            "kmult_90": round(float(s90["kappa_mult"]), 5),
            "bsg_ik_90": round(float(s90["bsg_over_ik"]), 5),
            "clone_90": round(float(s90["clone_pair_frac"]), 5),
            "phys_125_main": round(float(h_rows[0]["over_main"]), 5),
            "phys_43_main": round(float(h_rows[1]["over_main"]), 5),
            "phys_15_main": round(float(h_rows[2]["over_main"]), 5),
            "phys_20_main": round(float(h_rows[3]["over_main"]), 5),
            "phys_l1inf_main": round(float(res["phys_l1_linf_over_main"]), 5),
            "min_holder_main": round(min(float(hr["over_main"]) for hr in h_rows), 5),
        }

    rows = tuple(map(_eval_bk, product(b_list, ("half", "qtr"))))
    half_rows = tuple(r for r in rows if r["mode_k"] == "half")
    qtr_rows = tuple(r for r in rows if r["mode_k"] == "qtr")
    r5 = sum_product_energy_and_physical_lp_profile(top_b, top_b // 2, p_val=_P_TILT, a_val=5, c_val=1)
    int_viols = sum(1 for r in rows if float(r["int_err"]) > 1e-4)
    bsg_viols = sum(int(r["bsg_viol"]) for r in rows)
    imag_viols = sum(1 for r in rows if float(r["imag_err"]) > 1e-11)
    parseval_viols = sum(1 for r in rows if float(r["parseval_err"]) > 1e-10)
    last_h = half_rows[-1]
    last_q = qtr_rows[-1]
    closes = (
        float(last_h["bsg_ik_90"]) < 1.0
        or float(last_h["min_holder_main"]) < 1.0
    )
    return {
        "last_b": top_b,
        "int_viols": int_viols,
        "bsg_viols": bsg_viols,
        "imag_viols": imag_viols,
        "parseval_viols": parseval_viols,
        "last_sz50": last_h["sz50"],
        "last_sz90": last_h["sz90"],
        "last_kplus_90": last_h["kplus_90"],
        "last_kmult_90": last_h["kmult_90"],
        "last_bsg_ik_90": last_h["bsg_ik_90"],
        "last_clone_90": last_h["clone_90"],
        "last_half_min_holder": last_h["min_holder_main"],
        "last_half_l1inf": last_h["phys_l1inf_main"],
        "last_qtr_min_holder": last_q["min_holder_main"],
        "foil2_bsg_ik_90": round(float(r5["s90"]["bsg_over_ik"]), 5),
        "sumprod_or_phys_lp_closes": closes,
        "rows": rows,
    }


def signed_return_and_krasikov_mod3_audit(
    max_kras_bits: int = 14,
) -> Dict[str, object]:
    """Audit 3: Signed strict-ballot non-return `y_t >= x_0 + 1` & Krasikov-Lagarias mod-`3^a` backward balance."""
    top_b = max(8, min(14, max_kras_bits))
    b_list = tuple(range(6, top_b + 1, 2))
    maps = (
        ("3x+1", 3, 1),
        ("3x-1", 3, -1),
        ("3x+5", 3, 5),
        ("3x+13", 3, 13),
        ("5x+1", 5, 1),
    )

    def _eval_bm(item: Tuple[int, Tuple[str, int, int]]) -> Dict[str, object]:
        b_len, (label, a_v, c_v) = item
        prof = krasikov_mod3_backward_and_return_profile(
            b_len,
            2 * b_len,
            a_val=a_v,
            c_val=c_v,
            mod3_pow=3,
        )
        return {
            "B": b_len,
            "L": 2 * b_len,
            "map": label,
            "return_id_viols": int(prof["return_id_viols"]),
            "pos_nonreturn_viols": int(prof["pos_nonreturn_viols"]),
            "f1a_mod3_iso_viols": int(prof["f1a_mod3_iso_viols"]),
            "surv_cnt": int(prof["surv_cnt"]),
            "nonper_cnt": int(prof["nonperiodic_cnt"]),
            "return_cnt": int(prof["return_cnt"]),
            "min_ret_def": round(float(prof["min_signed_return_deficit"]), 5),
            "perron_eig": round(float(prof["perron_eig"]), 5),
            "mod3_tv": round(float(prof["mod3_tv"]), 5),
        }

    rows = tuple(map(_eval_bm, product(b_list, maps)))
    return_id_viols = sum(int(r["return_id_viols"]) for r in rows)
    pos_nonreturn_viols = sum(int(r["pos_nonreturn_viols"]) for r in rows)
    f1a_mod3_iso_viols = sum(int(r["f1a_mod3_iso_viols"]) for r in rows)

    def _last_map(lbl: str) -> Dict[str, object]:
        return tuple(r for r in rows if int(r["B"]) == top_b and r["map"] == lbl)[0]

    r_3p1 = _last_map("3x+1")
    r_3m1 = _last_map("3x-1")
    r_3p5 = _last_map("3x+5")
    r_3p13 = _last_map("3x+13")
    r_5x1 = _last_map("5x+1")
    # Also verify exact `x0 = 17` (`3x-1`) returns to `17` within `L = 126`.
    x17_orb = Orbit(ShortcutMap(3, -1), 17, 126)
    x17_ret_step = next((idx for idx, y in enumerate(x17_orb.states[1:], start=1) if y <= 17), -1)

    return {
        "last_b": top_b,
        "return_id_viols": return_id_viols,
        "pos_nonreturn_viols": pos_nonreturn_viols,
        "f1a_mod3_iso_viols": f1a_mod3_iso_viols,
        "x17_return_step": x17_ret_step,
        "perron_3p1": r_3p1["perron_eig"],
        "perron_3m1": r_3m1["perron_eig"],
        "perron_5x1": r_5x1["perron_eig"],
        "last_mod3_tv_3p1": r_3p1["mod3_tv"],
        "last_mod3_tv_3m1": r_3m1["mod3_tv"],
        "last_mod3_tv_3p13": r_3p13["mod3_tv"],
        "last_min_def_3p1": r_3p1["min_ret_def"],
        "last_min_def_3m1": r_3m1["min_ret_def"],
        "last_min_def_3p5": r_3p5["min_ret_def"],
        "last_ret_cnt_3m1": r_3m1["return_cnt"],
        "rows": rows,
    }


def full26_foil_gate_and_horizon_extinction_audit(
    max_foil_bits: int = 12,
) -> Dict[str, object]:
    """Audit 4: `26`-case `FoilGate` screening plus multi-horizon non-periodic `Pattern #13` honesty audit."""
    gate26 = build_mod3_augmented_26_foil_gate()
    hyp = SignedReturnFreeDualCarryHypothesis()
    rep26 = gate26.screen(hyp)

    top_b = max(8, min(12, max_foil_bits))
    b_list = tuple(range(6, top_b + 1, 2))
    mults = (2, 4, 6, 8, 10, 21)
    maps = (
        ("3x+1", 3, 1),
        ("3x-1", 3, -1),
        ("3x+5", 3, 5),
        ("3x+13", 3, 13),
    )

    def _eval_bm_ladder(item: Tuple[int, Tuple[str, int, int]]) -> Tuple[Dict[str, object], ...]:
        b_len, (label, a_v, c_v) = item
        sm = ShortcutMap(a_v, c_v)
        lo_b = 1 << b_len
        hi_b = 1 << (b_len + 1)
        init_seeds = tuple(range(lo_b + 1, hi_b, 2))

        def _is_ballot_surv(x0: int, l_hor: int) -> bool:
            def _step(
                st: Tuple[int, int, int],
                t_idx: int,
            ) -> Tuple[int, int, int]:
                y_v, m_v, ok = st
                if ok == 0:
                    return st
                nxt_y = ((a_v * y_v + c_v) >> 1) if (y_v & 1) else (y_v >> 1)
                nxt_m = m_v + (1 if (y_v & 1) else 0)
                still_ok = 1 if (1 << (t_idx + 1)) < (a_v ** nxt_m) else 0
                return (nxt_y, nxt_m, still_ok)

            _, _, ok = reduce(_step, range(l_hor), (x0, 0, 1))
            return ok == 1

        def _advance_mult(
            acc: Tuple[Tuple[int, ...], Tuple[Dict[str, object], ...]],
            mult: int,
        ) -> Tuple[Tuple[int, ...], Tuple[Dict[str, object], ...]]:
            prev_surv, rows_acc = acc
            l_hor = mult * b_len
            surv = tuple(x0 for x0 in prev_surv if _is_ballot_surv(x0, l_hor))

            def _classify_seed(x0: int) -> Tuple[bool, bool, bool]:
                orb = Orbit(sm, x0, l_hor)
                cyc, _, _ = orbit_cycle_period_and_carry(orb)
                is_per = cyc is not None
                passes = hyp.applies_at_shell(orb, b_len)
                return (is_per, not is_per, passes)

            cls_rows = tuple(map(_classify_seed, surv))
            per_cnt = sum(1 for item_c in cls_rows if item_c[0])
            nonper_cnt = sum(1 for item_c in cls_rows if item_c[1])
            hyp_pass_cnt = sum(1 for item_c in cls_rows if item_c[2])
            nonper_pass_cnt = sum(1 for item_c in cls_rows if item_c[1] and item_c[2])
            row = {
                "B": b_len,
                "mult": mult,
                "L": l_hor,
                "map": label,
                "surv_cnt": len(surv),
                "per_cnt": per_cnt,
                "nonper_cnt": nonper_cnt,
                "hyp_pass_cnt": hyp_pass_cnt,
                "nonper_pass_cnt": nonper_pass_cnt,
                "nonper_pass_frac": (float(nonper_pass_cnt) / float(nonper_cnt)) if nonper_cnt > 0 else 1.0,
            }
            return (surv, rows_acc + (row,))

        _, ladder_rows = reduce(_advance_mult, mults, (init_seeds, ()))
        return ladder_rows

    nested = tuple(map(_eval_bm_ladder, product(b_list, maps)))
    rows = tuple(chain.from_iterable(nested))

    def _row_at(b_len: int, mult: int, lbl: str) -> Dict[str, object]:
        return tuple(
            r
            for r in rows
            if int(r["B"]) == b_len and int(r["mult"]) == mult and r["map"] == lbl
        )[0]

    r2_3p1 = _row_at(top_b, 2, "3x+1")
    r2_3m1 = _row_at(top_b, 2, "3x-1")
    r2_3p13 = _row_at(top_b, 2, "3x+13")
    r6_3p1 = _row_at(top_b, 6, "3x+1")
    r21_3p1 = _row_at(top_b, 21, "3x+1")
    r21_3m1 = _row_at(top_b, 21, "3x-1")
    r21_3p5 = _row_at(top_b, 21, "3x+5")
    r21_3p13 = _row_at(top_b, 21, "3x+13")

    periodic_filter_only = (
        rep26.verdict == Verdict.PASSED
        and int(r2_3p1["nonper_pass_cnt"]) == int(r2_3p1["nonper_cnt"])
        and int(r2_3m1["nonper_cnt"]) > 0
        and int(r2_3m1["nonper_pass_cnt"]) == int(r2_3m1["nonper_cnt"])
        and int(r2_3p13["nonper_pass_cnt"]) == int(r2_3p13["nonper_cnt"])
    )
    return {
        "last_b": top_b,
        "foil_gate_26_verdict": rep26.verdict.value,
        "foil_gate_26_killed_count": len(rep26.killed_by),
        "foil_gate_26_killed_by": rep26.killed_by,
        "foil_gate_26_primitive": rep26.primitive_summary,
        "foil_gate_26_scaled": rep26.scaled_summary,
        "l2b_nonper_3p1": r2_3p1["nonper_cnt"],
        "l2b_nonper_3m1": r2_3m1["nonper_cnt"],
        "l2b_nonper_3p13": r2_3p13["nonper_cnt"],
        "l2b_hyp_3p1": r2_3p1["nonper_pass_cnt"],
        "l2b_hyp_3m1": r2_3m1["nonper_pass_cnt"],
        "l2b_hyp_3p13": r2_3p13["nonper_pass_cnt"],
        "l6b_surv_3p1": r6_3p1["surv_cnt"],
        "l21b_surv_3p1": r21_3p1["surv_cnt"],
        "l21b_surv_3m1": r21_3m1["surv_cnt"],
        "l21b_surv_3p5": r21_3p5["surv_cnt"],
        "l21b_surv_3p13": r21_3p13["surv_cnt"],
        "periodic_filter_only": periodic_filter_only,
        "rows": rows,
    }


@dataclass(frozen=True)
class SobolevSumProductReturnConfig:
    """Configuration for `SobolevSumProductReturnProbe` (`DE-0231`)."""

    max_bits: int = 14
    max_sp_bits: int = 14
    max_kras_bits: int = 14
    max_foil_bits: int = 12
    seed: int = 20261219


class SobolevSumProductReturnProbe(BarrierSprintProbe):
    """Zero-Lean-first Archimedean Ruelle-Sobolev, 2-adic sum-product, Krasikov mod-3^a, & non-return sprint."""

    @property
    def name(self) -> str:
        return "sobolev_sumproduct_return_probe"

    def run(self, config: SobolevSumProductReturnConfig) -> ProbeResult:
        cfg = config if isinstance(config, SobolevSumProductReturnConfig) else SobolevSumProductReturnConfig()
        a1 = ruelle_sobolev_archimedean_transfer_audit(max_bits=cfg.max_bits)
        a2 = sum_product_and_physical_lp_audit(max_sp_bits=cfg.max_sp_bits)
        a3 = signed_return_and_krasikov_mod3_audit(max_kras_bits=cfg.max_kras_bits)
        a4 = full26_foil_gate_and_horizon_extinction_audit(max_foil_bits=cfg.max_foil_bits)
        _, foil2_sep = foil2_continuation_separation((6, 8, 10))

        exact_viols = (
            int(a1["twin_id_viols"])
            + int(a1["win_ub_viols"])
            + int(a1["mono_viols"])
            + int(a1["f1a_sym_viols"])
            + int(a2["int_viols"])
            + int(a2["bsg_viols"])
            + int(a2["imag_viols"])
            + int(a2["parseval_viols"])
            + int(a3["return_id_viols"])
            + int(a3["pos_nonreturn_viols"])
            + int(a3["f1a_mod3_iso_viols"])
        )
        closes_front_i = bool(a1["sobolev_closes_linear_k"]) or bool(a2["sumprod_or_phys_lp_closes"])
        closes_front_ii = (
            str(a4["foil_gate_26_verdict"]) == Verdict.PASSED.value
            and (not bool(a4["periodic_filter_only"]))
        )
        if exact_viols == 0 and closes_front_i and closes_front_ii and foil2_sep:
            verdict = Verdict.PASSED
            evidence_mode = "sobolev_sumprod_and_signed_return_cleared_wall1"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0231_sobolev_wrap_sumprod_mod3_iso_and_periodic_filter_barrier"

        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "foil2_separated": foil2_sep,
            "a1_twin_id_viols": a1["twin_id_viols"],
            "a1_win_ub_viols": a1["win_ub_viols"],
            "a1_mono_viols": a1["mono_viols"],
            "a1_f1a_sym_viols": a1["f1a_sym_viols"],
            "a1_last_b": a1["last_b"],
            "a1_last_step_ratio_05": a1["last_step_ratio_05"],
            "a1_last_diag_ub_05": a1["last_diag_ub_05"],
            "a1_last_worst_mult_05": a1["last_worst_mult_05"],
            "a1_last_mid_mult_05": a1["last_mid_mult_05"],
            "a1_last_wrap_mult_05": a1["last_wrap_mult_05"],
            "a1_last_sob_half_over_main_05": a1["last_sob_half_over_main_05"],
            "a1_last_orb_step_ratio": a1["last_orb_step_ratio"],
            "a1_last_orb_diag_ub": a1["last_orb_diag_ub"],
            "a1_last_orb_worst_mult": a1["last_orb_worst_mult"],
            "a2_int_viols": a2["int_viols"],
            "a2_bsg_viols": a2["bsg_viols"],
            "a2_imag_viols": a2["imag_viols"],
            "a2_parseval_viols": a2["parseval_viols"],
            "a2_last_b": a2["last_b"],
            "a2_last_sz50": a2["last_sz50"],
            "a2_last_sz90": a2["last_sz90"],
            "a2_last_kplus_90": a2["last_kplus_90"],
            "a2_last_kmult_90": a2["last_kmult_90"],
            "a2_last_bsg_ik_90": a2["last_bsg_ik_90"],
            "a2_last_clone_90": a2["last_clone_90"],
            "a2_last_half_min_holder": a2["last_half_min_holder"],
            "a2_last_half_l1inf": a2["last_half_l1inf"],
            "a2_last_qtr_min_holder": a2["last_qtr_min_holder"],
            "a3_return_id_viols": a3["return_id_viols"],
            "a3_pos_nonreturn_viols": a3["pos_nonreturn_viols"],
            "a3_f1a_mod3_iso_viols": a3["f1a_mod3_iso_viols"],
            "a3_last_b": a3["last_b"],
            "a3_x17_return_step": a3["x17_return_step"],
            "a3_perron_3p1": a3["perron_3p1"],
            "a3_perron_3m1": a3["perron_3m1"],
            "a3_perron_5x1": a3["perron_5x1"],
            "a3_last_mod3_tv_3p1": a3["last_mod3_tv_3p1"],
            "a3_last_mod3_tv_3m1": a3["last_mod3_tv_3m1"],
            "a3_last_min_def_3p1": a3["last_min_def_3p1"],
            "a3_last_min_def_3m1": a3["last_min_def_3m1"],
            "a3_last_ret_cnt_3m1": a3["last_ret_cnt_3m1"],
            "foil_gate_26_verdict": a4["foil_gate_26_verdict"],
            "foil_gate_26_killed_count": a4["foil_gate_26_killed_count"],
            "a4_last_b": a4["last_b"],
            "a4_l2b_nonper_3p1": a4["l2b_nonper_3p1"],
            "a4_l2b_nonper_3m1": a4["l2b_nonper_3m1"],
            "a4_l2b_nonper_3p13": a4["l2b_nonper_3p13"],
            "a4_l2b_hyp_3p1": a4["l2b_hyp_3p1"],
            "a4_l2b_hyp_3m1": a4["l2b_hyp_3m1"],
            "a4_l2b_hyp_3p13": a4["l2b_hyp_3p13"],
            "a4_l6b_surv_3p1": a4["l6b_surv_3p1"],
            "a4_l21b_surv_3p1": a4["l21b_surv_3p1"],
            "a4_l21b_surv_3m1": a4["l21b_surv_3m1"],
            "a4_l21b_surv_3p5": a4["l21b_surv_3p5"],
            "a4_l21b_surv_3p13": a4["l21b_surv_3p13"],
            "a4_periodic_filter_only": a4["periodic_filter_only"],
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
                        "id": "DE-0231",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "foil_gate_26_verdict": a4["foil_gate_26_verdict"],
                        "periodic_filter_only": a4["periodic_filter_only"],
                        "a1_last_sob_half_over_main_05": a1["last_sob_half_over_main_05"],
                        "a2_last_half_min_holder": a2["last_half_min_holder"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "SignedReturnFreeDualCarryHypothesis",
    "SobolevSumProductReturnConfig",
    "SobolevSumProductReturnProbe",
    "full26_foil_gate_and_horizon_extinction_audit",
    "ruelle_sobolev_archimedean_transfer_audit",
    "signed_return_and_krasikov_mod3_audit",
    "sum_product_and_physical_lp_audit",
]


# APAF Bioinformatics | sobolev_sumproduct_return_sprint.py | Approved | 2026-12-19
