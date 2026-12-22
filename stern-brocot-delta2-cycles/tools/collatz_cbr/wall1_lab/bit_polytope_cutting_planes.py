"""Three-pillar Round 1 campaign: CG rank-1/2, Balas disjunctive splits, and full-adder SA-2 / `N_+`.

Pillar 1 (`BitPolytopeCGRankEngine`):
  Multi-probe Chvatal-Gomory rank-1 and rank-2 cutting planes with optimal per-coordinate
  UP/DOWN `Fraction` box-bound rounding targeting fractional MSB, carry, and parity wires.

Pillar 2 (`BitPolytopeDisjunctiveSplitEngine`):
  True primal Balas Lift-and-Project (CGLP) disjunctive split cuts on MSB/carry variables
  and 2-variable elementary splits, certified on both full branches in exact `Fraction`.

Pillar 3 (`BitPolytopeSA2LSPlusEngine`):
  Exact full-adder SA-2 (`N_0`) pairwise lift (all-step quadratic mux identities + global
  MSB/early-carry multiplier lift + gate-local lift) plus sparse Lovasz-Schrijver `N_+`
  rationalised (`10^{-4}`) SOS PSD cuts and surgical SymPy mux sanity checks.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import chain
from typing import Dict, Sequence, Tuple

from .algebraic_sos_pb_proof_ops import excised_shell_horizon
from .bit_circuit_proof_ops import (
    HAS_SCIPY,
    HAS_SYMPY,
    build_bit_adder_polytope,
    m_min_strict_ballot,
    strict_ballot_survivor_cone,
)
from .bit_polytope_cuts_ops import (
    run_balas_disjunctive_split_closure,
    run_cg_rank12_closure,
    solve_polytope_lp_robust,
)
from .bit_polytope_lift_ops import (
    build_full_adder_sa2_lift,
    run_sa2_and_ls_nplus_cuts,
    run_sympy_small_b_exact_check,
)
from .overnight_common import cap_foil_horizon as _cap_foil_horizon
from .proof_complexity_cuts_ops import build_strengthened_bit_polytope
from .round_triage_common import BaseRoundTriageAnalyzer

BIT_POLYTOPE_CUTS_MODE_CHOICES: Tuple[str, ...] = ("cg", "split", "sa2-nplus", "all")

__all__ = (
    "BIT_POLYTOPE_CUTS_MODE_CHOICES",
    "BitPolytopeCGRankEngine",
    "BitPolytopeCuttingPlanesAnalyzer",
    "BitPolytopeCuttingPlanesConfig",
    "BitPolytopeDisjunctiveSplitEngine",
    "BitPolytopeSA2LSPlusEngine",
)

_DYADIC_TARGETS: Tuple[Tuple[int, int], ...] = (
    (5, 59),
    (6, 54),
    (7, 51),
    (8, 40),
)


@dataclass(frozen=True)
class BitPolytopeCuttingPlanesConfig:
    """Configuration for the 3-pillar bit-polytope cutting-planes campaign."""

    mode: str = "all"
    max_b: int = 8
    cg_rounds: int = 2
    split_rounds: int = 2
    psd_rounds: int = 10
    seed: int = 42


def _build_case_list(max_b: int) -> Tuple[Tuple[str, int, int, int, int, bool, bool, str], ...]:
    """Return `(label, a, c, B, L, dyadic, strengthened, kind)` cases covering foils & shells."""
    b_targets = ((3, 7, False), (4, 7, False)) + tuple(filter(lambda bt: bt[0] <= max_b, map(lambda bt: (bt[0], bt[1], True), _DYADIC_TARGETS)))

    def _for_bl(bt: Tuple[int, int, bool]) -> Tuple[Tuple[str, int, int, int, int, bool, bool, str], ...]:
        bits_b, lh_pos, dy = bt
        lh_neg_exc = excised_shell_horizon(3, -1, bits_b, max_l=70, dyadic=dy)
        lh_35 = _cap_foil_horizon(3, 5, lh_pos, dy)
        rows = (
            (f"3x+1_base_B{bits_b}_L{lh_pos}", 3, 1, bits_b, lh_pos, dy, False, "pos_unsat_base"),
            (f"3x+1_str_B{bits_b}_L{lh_pos}", 3, 1, bits_b, lh_pos, dy, True, "pos_unsat_str"),
            (f"3x-1_raw_B{bits_b}_L{lh_pos}", 3, -1, bits_b, lh_pos, dy, False, "raw_sat_foil"),
            (f"3x-1_exc_B{bits_b}_L{lh_neg_exc}", 3, -1, bits_b, lh_neg_exc, dy, False, "neg_exc_ctrl"),
            (f"3x+5_raw_B{bits_b}_L{lh_35}", 3, 5, bits_b, lh_35, dy, False, "raw_sat_foil"),
        )
        if bits_b <= 5:
            lh_51 = _cap_foil_horizon(5, 1, lh_pos, dy)
            return rows + ((f"5x+1_raw_B{bits_b}_L{lh_51}", 5, 1, bits_b, lh_51, dy, False, "raw_sat_foil"),)
        return rows

    sat_sanity = ((f"3x+1_sat_B3_L6", 3, 1, 3, 6, False, True, "pos_sat_sanity"),)
    return sat_sanity + tuple(chain.from_iterable(map(_for_bl, b_targets)))


def _build_poly(a_val: int, c_val: int, bits_b: int, horizon_l: int, dyadic: bool, strengthened: bool, excise_neg: bool = False) -> Dict[str, object]:
    if strengthened:
        return build_strengthened_bit_polytope(
            a_val, c_val, bits_b, horizon_l,
            dyadic_shell=dyadic, add_v2_runs=True, add_zero_runs=True, neg1_excised=excise_neg,
        )
    return build_bit_adder_polytope(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic)


def _sample_surviving_orbits(a_val: int, c_val: int, bits_b: int, horizon_l: int, dyadic: bool, kind: str) -> Tuple[int, ...]:
    if bits_b > 6 or kind in ("pos_unsat_base", "pos_unsat_str", "neg_exc_ctrl"):
        if kind == "pos_sat_sanity":
            return (7,)
        return ()
    return strict_ballot_survivor_cone(a_val, c_val, bits_b, horizon_l, excise_cycles=False, dyadic_shell=dyadic)[:4]


def _sa1_baseline_w_sum(poly: Dict[str, object]) -> float:
    n_vars = int(poly["n_vars"])  # type: ignore[arg-type]
    w_idx: Tuple[int, ...] = poly["w_indices"]  # type: ignore[assignment]
    c_main = [0.0] * n_vars
    tuple(map(lambda wi: c_main.__setitem__(wi, -1.0), w_idx))
    st, _, obj, _ = solve_polytope_lp_robust(poly["eq_rows"], poly["ub_rows"], n_vars, c_main, [0.0] * n_vars, [1.0] * n_vars)  # type: ignore[arg-type]
    return round(-obj, 6) if st == "OPTIMAL" else float("nan")


def _pillar_survived(rows: Sequence[Dict[str, object]], status_key: str, drop_key: str) -> Tuple[bool, int, int, int, int, float, int]:
    raw_false_refutes = sum(map(lambda r: int(int(r.get("n_surv_exact", 0)) > 0 and "UNSAT" in str(r[status_key])), rows))
    pos_dy = tuple(filter(lambda r: r["kind"] == "pos_unsat_str" and bool(r["dyadic"]), rows))
    neg_dy = tuple(filter(lambda r: r["kind"] == "neg_exc_ctrl" and bool(r["dyadic"]), rows))
    pos_dy_exact_unsat = sum(map(lambda r: int("UNSAT" in str(r[status_key]) and bool(r.get("exact_farkas_valid"))), pos_dy))
    pos_dy_float_unsat = sum(map(lambda r: int(("UNSAT" in str(r[status_key]) or "FARKAS_FAIL" in str(r[status_key]))), pos_dy))
    _feas_drop = lambda r: float(r.get(drop_key, 0.0) or 0.0) if (r.get("final_w_sum") is not None or r.get("ls_nplus_w_sum") is not None) else 0.0
    max_pos_drop = max(map(_feas_drop, pos_dy), default=0.0)
    max_neg_drop = max(map(_feas_drop, neg_dy), default=0.0)
    dual_unv = sum(map(lambda r: int(r.get("dual_unverified", 0)), rows))
    survived = (raw_false_refutes == 0) and (pos_dy_exact_unsat > 0 or (max_pos_drop >= 1.5 and max_pos_drop > max_neg_drop + 1.0))
    return (survived, raw_false_refutes, pos_dy_exact_unsat, pos_dy_float_unsat, len(pos_dy), round(max_pos_drop, 6), dual_unv)


class BitPolytopeCGRankEngine:
    """Pillar 1: Multi-probe optimal UP/DOWN exact Fraction CG rank-1/2 cutting planes."""

    def run(self, cfg: BitPolytopeCuttingPlanesConfig) -> Dict[str, object]:
        if not HAS_SCIPY:
            return {"has_scipy": False, "n_cases": 0, "rows": (), "survived": False, "sound_viols": 0, "exact_viols": 0, "dual_unverified_count": 0, "n_pos_dy_unsat": 0, "n_pos_dy_float_unsat": 0, "n_pos_dy": 0, "max_pos_dy_drop": 0.0, "raw_false_refutes": 0}
        cases = _build_case_list(cfg.max_b)

        def _eval_one(spec: Tuple[str, int, int, int, int, bool, bool, str]) -> Dict[str, object]:
            lbl, av, cv, bb, lh, dy, stn, kind = spec
            n_surv = len(strict_ballot_survivor_cone(av, cv, bb, lh, excise_cycles=(kind == "neg_exc_ctrl"), dyadic_shell=dy))
            poly = _build_poly(av, cv, bb, lh, dy, stn, excise_neg=(kind == "neg_exc_ctrl"))
            orbs = _sample_surviving_orbits(av, cv, bb, lh, dy, kind)
            res = run_cg_rank12_closure(poly, av, cv, bb, lh, max_rounds=cfg.cg_rounds, max_probes=10, verify_orbits=orbs)
            return {"label": lbl, "a_val": av, "c_val": cv, "bits_b": bb, "horizon_l": lh, "dyadic": dy, "strengthened": stn, "kind": kind, "n_surv_exact": n_surv, **res}

        rows = tuple(map(_eval_one, cases))
        surv, rf, pu, pfu, pd, md, du = _pillar_survived(rows, "lp_status", "w_sum_drop")
        sv = sum(map(lambda r: int(r["sound_viols"]), rows))
        ev = sum(map(lambda r: int(r["exact_viols"]), rows)) + rf
        return {"has_scipy": True, "n_cases": len(rows), "rows": rows, "survived": surv and sv == 0 and ev == 0, "raw_false_refutes": rf, "n_pos_dy_unsat": pu, "n_pos_dy_float_unsat": pfu, "n_pos_dy": pd, "max_pos_dy_drop": md, "dual_unverified_count": du, "sound_viols": sv, "exact_viols": ev}


class BitPolytopeDisjunctiveSplitEngine:
    """Pillar 2: Exact Fraction-certified Balas Lift-and-Project disjunctive split cuts."""

    def run(self, cfg: BitPolytopeCuttingPlanesConfig) -> Dict[str, object]:
        if not HAS_SCIPY:
            return {"has_scipy": False, "n_cases": 0, "rows": (), "survived": False, "sound_viols": 0, "exact_viols": 0, "dual_unverified_count": 0, "n_pos_dy_unsat": 0, "n_pos_dy_float_unsat": 0, "n_pos_dy": 0, "max_pos_dy_drop": 0.0, "raw_false_refutes": 0}
        cases = _build_case_list(cfg.max_b)

        def _eval_one(spec: Tuple[str, int, int, int, int, bool, bool, str]) -> Dict[str, object]:
            lbl, av, cv, bb, lh, dy, stn, kind = spec
            n_surv = len(strict_ballot_survivor_cone(av, cv, bb, lh, excise_cycles=(kind == "neg_exc_ctrl"), dyadic_shell=dy))
            poly = _build_poly(av, cv, bb, lh, dy, stn, excise_neg=(kind == "neg_exc_ctrl"))
            orbs = _sample_surviving_orbits(av, cv, bb, lh, dy, kind)
            res = run_balas_disjunctive_split_closure(poly, av, cv, bb, lh, max_rounds=cfg.split_rounds, max_splits_per_round=6, verify_orbits=orbs)
            return {"label": lbl, "a_val": av, "c_val": cv, "bits_b": bb, "horizon_l": lh, "dyadic": dy, "strengthened": stn, "kind": kind, "n_surv_exact": n_surv, **res}

        rows = tuple(map(_eval_one, cases))
        surv, rf, pu, pfu, pd, md, du = _pillar_survived(rows, "lp_status", "w_sum_drop")
        sv = sum(map(lambda r: int(r["sound_viols"]), rows))
        ev = sum(map(lambda r: int(r["exact_viols"]), rows)) + rf
        return {"has_scipy": True, "n_cases": len(rows), "rows": rows, "survived": surv and sv == 0 and ev == 0, "raw_false_refutes": rf, "n_pos_dy_unsat": pu, "n_pos_dy_float_unsat": pfu, "n_pos_dy": pd, "max_pos_dy_drop": md, "dual_unverified_count": du, "sound_viols": sv, "exact_viols": ev}


class BitPolytopeSA2LSPlusEngine:
    """Pillar 3: Full-adder SA-2 (`N_0`) pairwise lift and sparse Lovasz-Schrijver `N_+` PSD cuts."""

    def run(self, cfg: BitPolytopeCuttingPlanesConfig) -> Dict[str, object]:
        if not HAS_SCIPY:
            return {"has_scipy": False, "has_sympy": HAS_SYMPY, "n_cases": 0, "rows": (), "survived": False, "sound_viols": 0, "exact_viols": 0, "dual_unverified_count": 0, "n_pos_dy_unsat": 0, "n_pos_dy_float_unsat": 0, "n_pos_dy": 0, "max_pos_dy_drop": 0.0, "raw_false_refutes": 0}
        cases = _build_case_list(cfg.max_b)

        def _eval_one(spec: Tuple[str, int, int, int, int, bool, bool, str]) -> Dict[str, object]:
            lbl, av, cv, bb, lh, dy, stn, kind = spec
            n_surv = len(strict_ballot_survivor_cone(av, cv, bb, lh, excise_cycles=(kind == "neg_exc_ctrl"), dyadic_shell=dy))
            poly = _build_poly(av, cv, bb, lh, dy, stn, excise_neg=(kind == "neg_exc_ctrl"))
            sa1_w = _sa1_baseline_w_sum(poly)
            lift = build_full_adder_sa2_lift(
                poly, av, cv, bb, lh,
                max_msb_lift=5 if bb <= 4 else 3,
                lift_window_t=lh if bb <= 4 else 4,
                include_parity_clique=(bb <= 4),
            )
            orbs = _sample_surviving_orbits(av, cv, bb, lh, dy, kind)
            psd_r = cfg.psd_rounds if bb <= 4 else min(cfg.psd_rounds, 5)
            res = run_sa2_and_ls_nplus_cuts(lift, av, cv, max_psd_rounds=psd_r, verify_orbits=orbs)
            final_w = res.get("ls_nplus_w_sum")
            drop_vs_sa1 = round(sa1_w - float(final_w), 6) if (final_w is not None and sa1_w == sa1_w) else (round(sa1_w, 6) if sa1_w == sa1_w else 0.0)
            sym_chk = run_sympy_small_b_exact_check(lift) if (bb == 3 and lh == 7 and av == 3 and cv == 1 and stn) else None
            out: Dict[str, object] = {"label": lbl, "a_val": av, "c_val": cv, "bits_b": bb, "horizon_l": lh, "dyadic": dy, "strengthened": stn, "kind": kind, "n_surv_exact": n_surv, "sa1_w_sum": sa1_w, "w_sum_drop_vs_sa1": drop_vs_sa1, "m_min": m_min_strict_ballot(lh), **res}
            if sym_chk is not None:
                out["sympy_check"] = sym_chk
            return out

        rows = tuple(map(_eval_one, cases))
        surv, rf, pu, pfu, pd, md, du = _pillar_survived(rows, "status", "w_sum_drop_vs_sa1")
        sv = sum(map(lambda r: int(r["sound_viols"]), rows))
        ev = sum(map(lambda r: int(r["exact_viols"]), rows)) + rf
        return {"has_scipy": True, "has_sympy": HAS_SYMPY, "n_cases": len(rows), "rows": rows, "survived": surv and sv == 0 and ev == 0, "raw_false_refutes": rf, "n_pos_dy_unsat": pu, "n_pos_dy_float_unsat": pfu, "n_pos_dy": pd, "max_pos_dy_drop": md, "dual_unverified_count": du, "sound_viols": sv, "exact_viols": ev}


class BitPolytopeCuttingPlanesAnalyzer(BaseRoundTriageAnalyzer):
    """Unified Round 1 analyser for CG rank-1/2, Balas splits, and full-adder SA-2 / `N_+`."""

    @property
    def domain_name(self) -> str:
        return "bit_polytope_cutting_planes"

    def _default_config(self) -> BitPolytopeCuttingPlanesConfig:
        return BitPolytopeCuttingPlanesConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        cfg: BitPolytopeCuttingPlanesConfig = config  # type: ignore[assignment]
        mode = cfg.mode
        if mode not in BIT_POLYTOPE_CUTS_MODE_CHOICES:
            raise ValueError(f"Unsupported mode: {mode}")
        out: Dict[str, object] = {"mode": mode, "max_b": cfg.max_b, "has_scipy": HAS_SCIPY, "has_sympy": HAS_SYMPY}
        flags = []
        sound_tot = 0
        exact_tot = 0
        if mode in ("cg", "all"):
            p1 = self._cg.run(cfg)
            out["cg_pillar"] = p1
            flags.append(bool(p1["survived"]))
            sound_tot += int(p1["sound_viols"])  # type: ignore[arg-type]
            exact_tot += int(p1["exact_viols"])  # type: ignore[arg-type]
        if mode in ("split", "all"):
            p2 = self._split.run(cfg)
            out["split_pillar"] = p2
            flags.append(bool(p2["survived"]))
            sound_tot += int(p2["sound_viols"])  # type: ignore[arg-type]
            exact_tot += int(p2["exact_viols"])  # type: ignore[arg-type]
        if mode in ("sa2-nplus", "all"):
            p3 = self._sa2.run(cfg)
            out["sa2_nplus_pillar"] = p3
            flags.append(bool(p3["survived"]))
            sound_tot += int(p3["sound_viols"])  # type: ignore[arg-type]
            exact_tot += int(p3["exact_viols"])  # type: ignore[arg-type]
        n_surv = sum(map(int, flags))
        verdict = "SURVIVED_NEEDS_BABY_GATE_AUDIT" if n_surv > 0 else ("SKIPPED_NO_SCIPY" if not HAS_SCIPY else "KILLED_FULL_FOIL_MATRIX")
        out.update({
            "verdict": verdict,
            "survived_pillars": n_surv,
            "total_pillars": len(flags),
            "sound_viols": sound_tot,
            "exact_viols": exact_tot,
            "collatz_conjecture_closed": False,
        })
        return out

    def run_all(self) -> Dict[str, object]:
        return self._run_engine(self._default_config() if not hasattr(self, "_init_cfg") else self._init_cfg)

    def __init__(self, config: BitPolytopeCuttingPlanesConfig = BitPolytopeCuttingPlanesConfig()) -> None:
        self._init_cfg = config
        self._cg = BitPolytopeCGRankEngine()
        self._split = BitPolytopeDisjunctiveSplitEngine()
        self._sa2 = BitPolytopeSA2LSPlusEngine()
        super().__init__(config)


# APAF Bioinformatics | bit_polytope_cutting_planes.py | Approved | 2026-12-22
