"""Three-pillar Wall 1 campaign: carry-free `PC_Q`, chordal-sparse `CS-SOS-2`, and `CDCL`/`RoundingSat`.

Pillar 1 (`CarryFreeRationalPCEngine`):
  Eliminates all full-adder carry variables via the exact degree-2 Boolean equation over Q
  (separating `3x+1`, `3x-1`, and `3x+5` via linear coeff `-(a - 1 + c)`). Scans sparse
  Macaulay ideal membership `1 in I_{<= d}` across dual primes `(1000003, 1000033)` with
  exact `Fraction` Nullstellensatz reconstruction on any hit.

Pillar 2 (`CarryFreeSparseSOS2Engine`):
  Lifts the carry-free system to degree-2 moments `(y, Y)` over the global parity clique `C_w`
  and temporal step cliques `C_t` (plus dense `M_1 >= 0` check on `B = 3, 4`). Applies iterative
  `numpy.linalg.eigh` + HiGHS rationalised spectral SOS-2 cutting planes (`u^T M_C u >= 0`) to
  test whether `CS-SOS-2` kills or shrinks `DE-0302`'s soliton-notch `-1` phantom.

Pillar 3 (`CDCLAndRoundingSatPBEngine`):
  Runs exact-`int` `RoundingSat` (`CP+div`: slack UP, weakening, saturation, ceiling division)
  on native linear Pseudo-Boolean strict-ballot constraints (zero unary counter variables) and
  pure-functional `CDCL` (`1-UIP` + non-chronological backjumping + VSIDS/LSB/MSB) on Tseitin
  CNF across `B = 3..cdcl_max_b`, auditing DAG compression against `dpll_lsb` and learned widths.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import chain
from typing import Dict, Sequence, Tuple

from .algebraic_sos_pb_proof_ops import (
    HAS_NUMPY_SCIPY,
    build_carry_free_cs_sos2_relaxation,
    build_carry_free_q_system,
    excised_shell_horizon,
    known_cycle_poles,
    run_cs_sos2_spectral_cutting_planes,
    run_pc_q_macaulay_degree_scan,
    verify_orbit_satisfies_carry_free_q,
    verify_orbit_satisfies_cs_sos2,
)
from .algebraic_sos_pb_solver_ops import (
    audit_learned_clauses_and_scaling,
    build_native_pb_collatz_instance,
    run_cdcl_1uip_cnf,
    run_roundingsat_cp_div,
    verify_orbit_satisfies_pb,
)
from .bit_circuit_proof_ops import strict_ballot_survivor_cone
from .overnight_common import cap_foil_horizon as _cap_foil_horizon
from .proof_complexity_cuts_ops import (
    build_collatz_tseitin_cnf,
    measure_dpll_tree_and_strong_backdoor,
    verify_orbit_satisfies_cnf,
)
from .round_triage_common import BaseRoundTriageAnalyzer

ALGEBRAIC_SOS_PB_MODE_CHOICES: Tuple[str, ...] = ("pc-q", "sos2", "cdcl-pb", "all")

__all__ = (
    "ALGEBRAIC_SOS_PB_MODE_CHOICES",
    "AlgebraicSosPbProofAnalyzer",
    "AlgebraicSosPbProofConfig",
    "CDCLAndRoundingSatPBEngine",
    "CarryFreeRationalPCEngine",
    "CarryFreeSparseSOS2Engine",
)

_DYADIC_TARGETS: Tuple[Tuple[int, int], ...] = (
    (5, 59),
    (6, 54),
    (7, 51),
    (8, 40),
)

_MAPS: Tuple[Tuple[str, int, int, bool], ...] = (
    ("3x+1", 3, 1, False),
    ("3x-1_raw", 3, -1, False),
    ("3x-1_exc", 3, -1, True),
    ("3x+5", 3, 5, False),
    ("5x+1", 5, 1, False),
)

_SOUND_SEEDS: Tuple[Tuple[int, int, int, int, int, bool], ...] = (
    (3, 1, 5, 7, 27, False),
    (3, -1, 5, 7, 25, True),
    (3, -1, 6, 10, 33, True),
    (3, 5, 5, 8, 27, False),
)


@dataclass(frozen=True)
class AlgebraicSosPbProofConfig:
    """Configuration for the 3-pillar `PC_Q` / `CS-SOS-2` / `CDCL`+`RoundingSat` campaign."""

    mode: str = "all"
    pc_max_b: int = 5
    sos_max_b: int = 8
    cdcl_max_b: int = 8
    sos_rounds: int = 10
    max_conflicts: int = 2048
    seed: int = 42


def _shell_cases_for_p1(max_b: int) -> Tuple[Tuple[str, int, int, int, int, bool, Tuple[int, ...]], ...]:
    base_bl: Tuple[Tuple[int, int, bool], ...] = (
        (3, 7, False),
        (4, 7, False),
    )
    extra = tuple(
        map(
            lambda b: (b, excised_shell_horizon(3, 1, b, max_l=70, dyadic=True), True),
            range(5, max_b + 1),
        )
    )
    bl_all = base_bl + extra

    def _one(bl: Tuple[int, int, bool]) -> Tuple[Tuple[str, int, int, int, int, bool, Tuple[int, ...]], ...]:
        bb, hl, dy = bl
        return tuple(
            map(
                lambda mp: (
                    f"{mp[0]}_B{bb}_L{_cap_foil_horizon(mp[1], mp[2], hl, dy)}",
                    mp[1], mp[2], bb, _cap_foil_horizon(mp[1], mp[2], hl, dy), dy,
                    known_cycle_poles(mp[1], mp[2]) if mp[3] else (),
                ),
                _MAPS,
            )
        )

    return tuple(chain.from_iterable(map(_one, bl_all)))


class CarryFreeRationalPCEngine:
    """Pillar 1: carry-free degree-2 over-Q Polynomial Calculus (`PC_Q`) Macaulay scan."""

    def __init__(self, pc_max_b: int = 5, max_deg: int = 2) -> None:
        self.pc_max_b = max(3, min(6, int(pc_max_b)))
        self.max_deg = max(1, min(3, int(max_deg)))

    def run(self) -> Dict[str, object]:
        sound_viols = sum(
            map(
                lambda sc: verify_orbit_satisfies_carry_free_q(
                    build_carry_free_q_system(sc[0], sc[1], sc[2], sc[3], excise_x0=(known_cycle_poles(sc[0], sc[1]) if sc[5] else ())),
                    sc[0], sc[1], sc[4],
                ),
                _SOUND_SEEDS,
            )
        )
        cases = _shell_cases_for_p1(self.pc_max_b)

        def _eval(case: Tuple[str, int, int, int, int, bool, Tuple[int, ...]]) -> Dict[str, object]:
            lbl, av, cv, bb, hl, dy, exc = case
            sys_obj = build_carry_free_q_system(av, cv, bb, hl, dyadic_shell=dy, excise_x0=exc)
            # Only scan short horizons for PC_Q Macaulay matrix size hygiene.
            hl_eff = min(hl, 10) if dy else hl
            if hl_eff != hl:
                sys_obj = build_carry_free_q_system(av, cv, bb, hl_eff, dyadic_shell=dy, excise_x0=exc)
            scan = run_pc_q_macaulay_degree_scan(sys_obj, max_deg=self.max_deg)
            surv = strict_ballot_survivor_cone(av, cv, bb, hl_eff, excise_cycles=bool(exc), dyadic_shell=dy)
            exact_err = int(scan["status"] == "PCQ_EXACT_UNSAT" and bool(surv))
            return {
                "case": lbl, "bits_b": bb, "horizon_l": hl_eff, "dyadic": dy,
                "n_surv": len(surv), "unsat_deg": scan["unsat_deg"], "status": scan["status"],
                "exact_cert_ok": scan["exact_cert_ok"], "n_vars": scan["n_vars"],
                "n_polys": scan["n_polys"], "deg_rows": scan["deg_rows"], "exact_viols": exact_err,
            }

        rows = tuple(map(_eval, cases))
        pos_dy = tuple(filter(lambda r: str(r["case"]).startswith("3x+1_B") and bool(r["dyadic"]), rows))
        pos_unsat = sum(map(lambda r: int(r["status"] == "PCQ_EXACT_UNSAT"), pos_dy))
        exact_viols = sound_viols + sum(map(lambda r: int(r["exact_viols"]), rows))  # type: ignore[arg-type]
        return {
            "sound_viols": sound_viols, "n_cases": len(rows), "n_pos_dy": len(pos_dy),
            "n_pos_dy_exact_unsat": pos_unsat, "rows": rows, "exact_viols": exact_viols,
            "survived": bool(pos_dy) and pos_unsat == len(pos_dy),
        }


class CarryFreeSparseSOS2Engine:
    """Pillar 2: carry-free chordal-sparse `CS-SOS-2` spectral cutting planes vs soliton-notch `-1` phantom."""

    def __init__(self, sos_max_b: int = 8, sos_rounds: int = 10) -> None:
        self.sos_max_b = max(3, min(8, int(sos_max_b)))
        self.sos_rounds = max(1, min(20, int(sos_rounds)))

    def run(self) -> Dict[str, object]:
        sound_viols = sum(
            map(
                lambda sc: verify_orbit_satisfies_cs_sos2(
                    build_carry_free_cs_sos2_relaxation(sc[0], sc[1], sc[2], sc[3], excise_x0=(known_cycle_poles(sc[0], sc[1]) if sc[5] else ())),
                    sc[0], sc[1], sc[4],
                ),
                _SOUND_SEEDS,
            )
        )
        full_cases = (
            ("3x+1_B3_L6_dense", 3, 1, 3, 6, False, (), True),
            ("3x+1_B3_L6_sparse", 3, 1, 3, 6, False, (), False),
            ("3x+1_B4_L7_sparse", 3, 1, 4, 7, False, (), False),
            ("3x-1_exc_B4_L7_sparse", 3, -1, 4, 7, False, known_cycle_poles(3, -1), False),
        )
        dy_targets = tuple(filter(lambda p: p[0] <= self.sos_max_b, _DYADIC_TARGETS))

        def _mk_dy(bh: Tuple[int, int]) -> Tuple[Tuple[str, int, int, int, int, bool, Tuple[int, ...], bool], ...]:
            bb, hl = bh
            return tuple(
                map(
                    lambda mp: (
                        f"{mp[0]}_dy_B{bb}_L{_cap_foil_horizon(mp[1], mp[2], hl, True)}",
                        mp[1], mp[2], bb, _cap_foil_horizon(mp[1], mp[2], hl, True), True,
                        known_cycle_poles(mp[1], mp[2]) if mp[3] else (), False,
                    ),
                    _MAPS,
                )
            )

        dy_cases = tuple(chain.from_iterable(map(_mk_dy, dy_targets)))

        def _eval(case: Tuple[str, int, int, int, int, bool, Tuple[int, ...], bool]) -> Dict[str, object]:
            lbl, av, cv, bb, hl, dy, exc, dense = case
            rel = build_carry_free_cs_sos2_relaxation(av, cv, bb, hl, dyadic_shell=dy, excise_x0=exc, dense_full=dense)
            res = run_cs_sos2_spectral_cutting_planes(rel, max_rounds=self.sos_rounds)
            surv = strict_ballot_survivor_cone(av, cv, bb, hl, excise_cycles=bool(exc), dyadic_shell=dy)
            exact_err = int(res.get("status") in ("RLT2_UNSAT", "SOS2_UNSAT") and bool(surv))
            return {
                "case": lbl, "bits_b": bb, "horizon_l": hl, "dyadic": dy, "dense": dense,
                "n_surv": len(surv), "exact_viols": exact_err, **res,
            }

        rows = tuple(map(_eval, full_cases + dy_cases))
        pos_dy = tuple(filter(lambda r: str(r["case"]).startswith("3x+1_dy_"), rows))
        pos_unsat = sum(map(lambda r: int(r.get("status") in ("RLT2_UNSAT", "SOS2_UNSAT")), pos_dy))
        max_drop = max(map(lambda r: float(r.get("w_sum_drop", 0.0) or 0.0), pos_dy), default=0.0)
        exact_viols = sound_viols + sum(map(lambda r: int(r["exact_viols"]), rows))  # type: ignore[arg-type]
        return {
            "has_scipy": HAS_NUMPY_SCIPY, "sound_viols": sound_viols, "n_cases": len(rows),
            "n_pos_dy": len(pos_dy), "n_pos_dy_unsat": pos_unsat, "max_pos_dy_w_sum_drop": round(max_drop, 6),
            "rows": rows, "exact_viols": exact_viols,
            "survived": bool(pos_dy) and pos_unsat == len(pos_dy),
        }


class CDCLAndRoundingSatPBEngine:
    """Pillar 3: exact-`int` `RoundingSat` (`CP+div`) & `CDCL` (`1-UIP`) scaling audit."""

    def __init__(self, cdcl_max_b: int = 10, max_conflicts: int = 2048) -> None:
        self.cdcl_max_b = max(3, min(11, int(cdcl_max_b)))
        self.max_conflicts = max(128, int(max_conflicts))

    def run(self) -> Dict[str, object]:
        sound_viols = sum(
            map(
                lambda sc: verify_orbit_satisfies_pb(
                    build_native_pb_collatz_instance(sc[0], sc[1], sc[2], sc[3], excise_x0=(known_cycle_poles(sc[0], sc[1]) if sc[5] else ())),
                    sc[0], sc[1], sc[4],
                ) + verify_orbit_satisfies_cnf(
                    build_collatz_tseitin_cnf(sc[0], sc[1], sc[2], sc[3], excise_x0=(known_cycle_poles(sc[0], sc[1]) if sc[5] else ())),
                    sc[0], sc[1], sc[4],
                ),
                _SOUND_SEEDS,
            )
        )
        # Dyadic UNSAT shells for 3x+1 across B = 3..cdcl_max_b, plus matched foil shells at B = 5, 7, 9.
        b_list = tuple(range(3, self.cdcl_max_b + 1))

        def _eval_one(lbl: str, av: int, cv: int, bb: int, hl: int, dy: bool, exc: Tuple[int, ...]) -> Dict[str, object]:
            cnf = build_collatz_tseitin_cnf(av, cv, bb, hl, dyadic_shell=dy, excise_x0=exc, add_v2_runs=True)
            pb = build_native_pb_collatz_instance(av, cv, bb, hl, dyadic_shell=dy, excise_x0=exc, include_v2_runs=True)
            surv = strict_ballot_survivor_cone(av, cv, bb, hl, excise_cycles=bool(exc), dyadic_shell=dy)
            c_vsids = run_cdcl_1uip_cnf(cnf, "vsids", self.max_conflicts)
            c_lsb = run_cdcl_1uip_cnf(cnf, "lsb", self.max_conflicts)
            p_lsb = run_roundingsat_cp_div(pb, "lsb", self.max_conflicts)
            p_act = run_roundingsat_cp_div(pb, "activity", self.max_conflicts)
            d_ref = measure_dpll_tree_and_strong_backdoor(cnf, max_nodes=256, max_backdoor_b=0)["dpll_lsb"]["decisions"] if bb <= 8 else 0  # type: ignore[index]
            bad_unsat = int((c_vsids["status"] == "UNSAT" or p_lsb["status"] == "UNSAT") and bool(surv))
            bad_sat = int((c_vsids["status"] == "SAT" or p_lsb["status"] == "SAT") and not bool(surv))
            return {
                "case": lbl, "bits_b": bb, "horizon_l": hl, "dyadic": dy,
                "n_free": len(cnf["input_vars"]), "n_surv": len(surv),  # type: ignore[arg-type]
                "cnf_vars": cnf["n_vars"], "pb_vars": pb["n_vars"],
                "dpll_lsb_dec": d_ref, "cdcl_vsids": c_vsids, "cdcl_lsb": c_lsb,
                "pb_lsb": p_lsb, "pb_act": p_act, "exact_viols": bad_unsat + bad_sat,
            }

        pos_rows = tuple(
            map(
                lambda b: _eval_one(
                    f"3x+1_B{b}", 3, 1, b,
                    excised_shell_horizon(3, 1, b, max_l=90, dyadic=(b >= 5)),
                    (b >= 5), (),
                ),
                b_list,
            )
        )
        foil_bs = tuple(filter(lambda b: b <= self.cdcl_max_b, (5, 7, 9)))
        foil_rows = tuple(
            chain.from_iterable(
                map(
                    lambda b: (
                        _eval_one(f"3x-1_raw_B{b}", 3, -1, b, excised_shell_horizon(3, 1, b, max_l=90, dyadic=True), True, ()),
                        _eval_one(f"3x-1_exc_B{b}", 3, -1, b, excised_shell_horizon(3, -1, b, max_l=90, dyadic=True), True, known_cycle_poles(3, -1)),
                        _eval_one(f"3x+5_B{b}", 3, 5, b, excised_shell_horizon(3, 5, b, max_l=90, dyadic=True), True, known_cycle_poles(3, 5)),
                    ),
                    foil_bs,
                )
            )
        )
        all_rows = pos_rows + foil_rows
        scaling = audit_learned_clauses_and_scaling(pos_rows)
        exact_viols = sound_viols + sum(map(lambda r: int(r["exact_viols"]), all_rows))  # type: ignore[arg-type]
        return {
            "sound_viols": sound_viols, "n_cases": len(all_rows), "rows": all_rows,
            "scaling": scaling, "exact_viols": exact_viols, "survived": False,
        }


class AlgebraicSosPbProofAnalyzer(BaseRoundTriageAnalyzer):
    """Unified 3-pillar analyser (`pc-q`, `sos2`, `cdcl-pb`, `all`)."""

    @property
    def domain_name(self) -> str:
        return "algebraic_sos_pb_proof"

    def _default_config(self) -> AlgebraicSosPbProofConfig:
        return AlgebraicSosPbProofConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        cfg: AlgebraicSosPbProofConfig = config  # type: ignore[assignment]
        mode = str(cfg.mode)
        p1 = CarryFreeRationalPCEngine(cfg.pc_max_b).run() if mode in ("pc-q", "all") else None
        p2 = CarryFreeSparseSOS2Engine(cfg.sos_max_b, cfg.sos_rounds).run() if mode in ("sos2", "all") else None
        p3 = CDCLAndRoundingSatPBEngine(cfg.cdcl_max_b, cfg.max_conflicts).run() if mode in ("cdcl-pb", "all") else None
        active = tuple(filter(lambda p: p is not None, (p1, p2, p3)))
        exact_viols = sum(map(lambda p: int(p["exact_viols"]), active))  # type: ignore[index]
        survived = sum(map(lambda p: int(bool(p["survived"])), active))  # type: ignore[index]
        return {
            "mode": mode,
            "verdict": "SURVIVED_REQUIRES_AUDIT" if survived > 0 else "KILLED_FULL_FOIL_MATRIX",
            "survived_pillars": survived,
            "total_pillars": len(active),
            "exact_viols": exact_viols,
            "collatz_conjecture_closed": False,
            "pc_q_pillar": p1,
            "sos2_pillar": p2,
            "cdcl_pb_pillar": p3,
        }

    def run_all(self) -> Dict[str, object]:
        return self._run_engine(self._default_config() if not hasattr(self, "_init_cfg") else self._init_cfg)

    def __init__(self, config: AlgebraicSosPbProofConfig = AlgebraicSosPbProofConfig()) -> None:
        self._init_cfg = config
        super().__init__(config)


# APAF Bioinformatics | algebraic_sos_pb_proof.py | Approved | 2026-12-22
