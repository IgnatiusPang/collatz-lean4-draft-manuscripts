"""Three-pillar Wall 1 campaign: cutting planes, Tseitin CNF/DPLL/backdoors, and mod-3 extended lifting.

Pillar 1 (`BitPhantomExcisionAndCuttingPlanesEngine`):
  Augments `DE-0301`'s unwrapped `{0, 1}` full-adder polytope with exact `+1`-specific
  `v_2(x_t + 1) <= W_t` `1`-run caps & prefix-bit implication cuts, positivity `0`-run cuts,
  and local `mod 8` RLT-2 step facets. Runs exact `Fraction` Balas variable-fixing / Gomory-
  Chvatal rounded cut closure plus HiGHS MILP across full cones `B = 3, 4` (`L = 6, 7`) and
  dyadic shells `B = 5..max_b` (`(5, 59), (6, 54), (7, 51), (8, 40)`, with `5x+1` capped at `L <= 16`).

Pillar 2 (`TseitinResolutionBackdoorEngine`):
  Compiles the unwrapped strict-ballot circuit into exact 1-indexed Tseitin CNF, verifies `0`
  clause violations on genuine orbits, runs fixed-point `UP` / `FL` / `Res_2`, pure-functional
  stack-based DPLL (`lsb`, `msb`, `max_occ`), and exact minimum Strong UP-Backdoor scans over
  free input bits across `3x+1`, `{1, 5, 17}`-excised `3x-1`, excised `3x+5`, and `5x+1` UNSAT shells.

Pillar 3 (`Mod3ExtendedBitLiftingEngine`):
  Couples the `2`-adic bit-adder polytope and Tseitin CNF directly to the `3`-adic projection
  via binary-encoded exact ternary quotients `q3_t`, one-hot `r3_{t,0..2}` parity transitions,
  and optional `mod 9` lifting. Runs the `base -> +v2_runs -> +mod3_ext -> +mod3_mod9` ablation
  measuring LP phantom slack, CG/split cuts, MILP status/time, and DPLL/backdoor compression.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import chain
from typing import Dict, Sequence, Tuple

from .bit_circuit_proof_ops import (
    HAS_SCIPY,
    HAS_SYMPY,
    strict_ballot_survivor_cone,
)
from .proof_complexity_cuts_ops import (
    build_collatz_tseitin_cnf,
    build_mod3_extended_cnf,
    build_mod3_extended_polytope,
    build_strengthened_bit_polytope,
    compare_milp_and_dpll_ablation,
    measure_dpll_tree_and_strong_backdoor,
    run_cg_and_split_cut_closure,
    run_unit_prop_and_failed_literal,
    run_width2_resolution,
    verify_orbit_satisfies_cnf,
    verify_orbit_satisfies_mod3_polytope,
)
from .round_triage_common import BaseRoundTriageAnalyzer

PROOF_COMPLEXITY_MODE_CHOICES: Tuple[str, ...] = ("cuts", "sat-res", "mod3-ext", "all")

__all__ = (
    "BitPhantomExcisionAndCuttingPlanesEngine",
    "Mod3ExtendedBitLiftingEngine",
    "PROOF_COMPLEXITY_MODE_CHOICES",
    "ProofComplexityCutsAnalyzer",
    "ProofComplexityCutsConfig",
    "TseitinResolutionBackdoorEngine",
)

_DYADIC_TARGETS: Tuple[Tuple[int, int], ...] = (
    (5, 59),
    (6, 54),
    (7, 51),
    (8, 40),
)

_P1_MAPS: Tuple[Tuple[str, int, int, bool], ...] = (
    ("3x+1", 3, 1, False),
    ("3x-1_raw", 3, -1, False),
    ("3x-1_exc", 3, -1, True),
    ("3x+5", 3, 5, False),
    ("5x+1", 5, 1, False),
)

_P2_EXC_MAP: Dict[Tuple[int, int], Tuple[int, ...]] = {
    (3, 1): (1,),
    (3, -1): (1, 5, 17),
    (3, 5): (1, 5, 19, 23),
    (5, 1): (1, 7, 13, 17),
}


@dataclass(frozen=True)
class ProofComplexityCutsConfig:
    """Configuration for the 3-pillar proof-complexity cutting-planes/SAT/mod-3 campaign."""

    mode: str = "all"
    max_b: int = 8
    sat_max_b: int = 8
    cg_rounds: int = 6
    milp_time_limit: float = 3.0
    seed: int = 42


def _excised_shell_l_ext(a_val: int, c_val: int, bits_b: int, max_l: int = 90) -> int:
    """Find smallest horizon `L` in `[3, max_l]` with zero surviving non-cycle odd seeds in `[1, 2^B)`."""
    poles = frozenset(_P2_EXC_MAP.get((a_val, c_val), ()))
    seeds = tuple(filter(lambda x: x not in poles, range(1, 1 << bits_b, 2)))
    if not seeds:
        return 3
    hit = next(
        filter(
            lambda lh: not strict_ballot_survivor_cone(a_val, c_val, bits_b, lh, excise_cycles=True),
            range(3, max_l + 1),
        ),
        None,
    )
    return int(hit) if hit is not None else max_l


class BitPhantomExcisionAndCuttingPlanesEngine:
    """Pillar 1: post-`-1` `v_2(x_t+1)` cuts, `0`-run cuts, RLT-2, exact CG/Balas split cuts, & MILP."""

    def __init__(self, max_b: int = 8, cg_rounds: int = 6, milp_time_limit: float = 3.0) -> None:
        self.max_b = max(3, min(8, int(max_b)))
        self.cg_rounds = max(1, int(cg_rounds))
        self.milp_time_limit = float(milp_time_limit)

    def _run_case(self, lbl: str, a_val: int, c_val: int, neg_exc: bool, bits_b: int, horizon_l: int, dyadic: bool) -> Dict[str, object]:
        l_eff = min(horizon_l, 16) if (a_val == 5 and dyadic) else horizon_l
        survs = strict_ballot_survivor_cone(a_val, c_val, bits_b, l_eff, excise_cycles=neg_exc, dyadic_shell=dyadic)
        sample_orbits = survs[:3]
        poly = build_strengthened_bit_polytope(
            a_val, c_val, bits_b, l_eff, dyadic_shell=dyadic,
            add_v2_runs=True, add_zero_runs=True, add_2bit_rlt=(a_val == 3 and c_val == 1),
            neg1_excised=neg_exc,
        )
        res = run_cg_and_split_cut_closure(
            poly, a_val, c_val, bits_b, l_eff,
            max_rounds=self.cg_rounds, max_split_vars=6,
            milp_time_limit=self.milp_time_limit, verify_orbits=sample_orbits,
        )
        return {
            "map": lbl, "bits_b": bits_b, "horizon_l": l_eff, "dyadic": dyadic,
            "n_surv_true": len(survs),
            "n_v2_cuts": poly["n_v2_cuts"], "n_zero_cuts": poly["n_zero_cuts"], "n_rlt2_cuts": poly["n_rlt2_cuts"],
            **res,
        }

    def run(self) -> Dict[str, object]:
        full_cases = ((3, 6), (3, 7), (4, 6), (4, 7))
        dy_cases = tuple(filter(lambda bl: bl[0] <= self.max_b, _DYADIC_TARGETS))
        all_bl = tuple(map(lambda bl: (bl[0], bl[1], False), full_cases)) + tuple(map(lambda bl: (bl[0], bl[1], True), dy_cases))
        rows = tuple(
            chain.from_iterable(
                map(
                    lambda bld: tuple(map(lambda ms: self._run_case(ms[0], ms[1], ms[2], ms[3], bld[0], bld[1], bld[2]), _P1_MAPS)),
                    all_bl,
                )
            )
        )
        pos_unsat = tuple(filter(lambda r: r["map"] == "3x+1" and r["n_surv_true"] == 0, rows))
        pos_cg_unsat = tuple(filter(lambda r: r["lp_status"] == "CG_SPLIT_UNSAT" and bool(r["exact_farkas_valid"]), pos_unsat))
        exact_viols = sum(map(lambda r: int(r["exact_viols"]), rows))  # type: ignore[arg-type]
        return {
            "has_scipy": HAS_SCIPY,
            "n_cases": len(rows),
            "n_pos_unsat_cases": len(pos_unsat),
            "n_pos_cg_exact_farkas_unsat": len(pos_cg_unsat),
            "rows": rows,
            "exact_viols": exact_viols,
            "survived": bool(pos_unsat) and len(pos_cg_unsat) == len(pos_unsat),
        }


class TseitinResolutionBackdoorEngine:
    """Pillar 2: exact Tseitin CNF, `UP`/`FL`/`Res_2`, DPLL trees, and Strong UP-Backdoors."""

    def __init__(self, sat_max_b: int = 8) -> None:
        self.sat_max_b = max(3, min(8, int(sat_max_b)))

    def _audit_one(self, lbl: str, a_val: int, c_val: int, bits_b: int, horizon_l: int, dyadic: bool, use_excise: bool) -> Dict[str, object]:
        exc = _P2_EXC_MAP.get((a_val, c_val), ()) if use_excise else ()
        survs = strict_ballot_survivor_cone(a_val, c_val, bits_b, horizon_l, excise_cycles=use_excise, dyadic_shell=dyadic)
        cnf = build_collatz_tseitin_cnf(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic, add_v2_runs=True, excise_x0=exc)
        cnf_viols = sum(map(lambda x0: verify_orbit_satisfies_cnf(cnf, a_val, c_val, x0), survs[:4]))
        up_fl = run_unit_prop_and_failed_literal(cnf["clauses"], int(cnf["n_vars"]), max_fl_vars=24)  # type: ignore[arg-type]
        res2 = run_width2_resolution(cnf["clauses"])  # type: ignore[arg-type]
        dpll_bd = measure_dpll_tree_and_strong_backdoor(cnf, max_nodes=128, max_backdoor_b=min(self.sat_max_b, 8))
        return {
            "map": lbl, "bits_b": bits_b, "horizon_l": horizon_l, "dyadic": dyadic,
            "n_vars": cnf["n_vars"], "n_clauses": cnf["n_clauses"], "n_surv_true": len(survs),
            "up_fl": up_fl, "res2": res2, **dpll_bd, "exact_viols": cnf_viols,
        }

    def run(self) -> Dict[str, object]:
        # Full-cone B=3,4 exact UNSAT shells for 3x+1, excised 3x-1, excised 3x+5, 5x+1.
        full_b = tuple(filter(lambda b: b <= self.sat_max_b, (3, 4, 5)))
        specs: Tuple[Tuple[str, int, int, bool], ...] = (
            ("3x+1", 3, 1, False),
            ("3x-1_exc", 3, -1, True),
            ("3x+5_exc", 3, 5, True),
            ("5x+1_exc", 5, 1, True),
        )

        def _for_b(b: int) -> Tuple[Dict[str, object], ...]:
            l_pos = _excised_shell_l_ext(3, 1, b, max_l=85) if b <= 4 else 12
            l_neg = _excised_shell_l_ext(3, -1, b, max_l=85)
            l_p5 = _excised_shell_l_ext(3, 5, b, max_l=85)
            l_51 = _excised_shell_l_ext(5, 1, b, max_l=10) if b <= 4 else 10
            ls = {"3x+1": min(l_pos, 18), "3x-1_exc": min(l_neg, 18), "3x+5_exc": min(l_p5, 18), "5x+1_exc": min(l_51, 10)}
            return tuple(map(lambda sp: self._audit_one(sp[0], sp[1], sp[2], b, ls[sp[0]], False, sp[3]), specs))

        rows = tuple(chain.from_iterable(map(_for_b, full_b)))
        # Also test exact dyadic UNSAT shell for 3x+1 at B=5..sat_max_b where small enough (L=14..40).
        dy_rows = tuple(
            map(
                lambda bl: self._audit_one("3x+1_dy", 3, 1, bl[0], bl[1], True, False),
                tuple(filter(lambda bl: bl[0] <= self.sat_max_b, ((5, 14), (6, 14), (7, 14), (8, 14)))),
            )
        )
        all_rows = rows + dy_rows
        exact_viols = sum(map(lambda r: int(r["exact_viols"]), all_rows))  # type: ignore[arg-type]
        pos_bd = tuple(filter(lambda r: r["map"] == "3x+1" and r.get("backdoor_ratio") is not None, rows))
        neg_bd = tuple(filter(lambda r: r["map"] == "3x-1_exc" and r.get("backdoor_ratio") is not None, rows))
        sub_bd = bool(pos_bd) and bool(neg_bd) and max(map(lambda r: float(r["backdoor_ratio"]), pos_bd)) < min(map(lambda r: float(r["backdoor_ratio"]), neg_bd)) - 0.15  # type: ignore[arg-type]
        pos_up_fl = sum(map(lambda r: int(r["up_fl"]["fl_status"] == "CONFLICT"), tuple(filter(lambda r: r["map"] == "3x+1" and r["n_surv_true"] == 0, rows))))  # type: ignore[index]
        return {
            "n_cases": len(all_rows),
            "rows": all_rows,
            "pos_up_fl_unsat": pos_up_fl,
            "sublinear_backdoor_sep": sub_bd,
            "exact_viols": exact_viols,
            "survived": sub_bd,
        }


class Mod3ExtendedBitLiftingEngine:
    """Pillar 3: Gate-6 coupled `mod 3` (and `mod 9`) extended-variable ablation."""

    def __init__(self, max_b: int = 6, cg_rounds: int = 4, milp_time_limit: float = 3.0) -> None:
        self.max_b = max(3, min(6, int(max_b)))
        self.cg_rounds = max(1, int(cg_rounds))
        self.milp_time_limit = float(milp_time_limit)

    def run(self) -> Dict[str, object]:
        cases: Tuple[Tuple[str, int, int, int, int, bool, Tuple[int, ...]], ...] = (
            ("3x+1_B3_L7", 3, 1, 3, 7, False, ()),
            ("3x+1_B4_L7", 3, 1, 4, 7, False, ()),
            ("3x-1_exc_B3_L7", 3, -1, 3, 7, False, (1, 5, 17)),
            ("3x-1_raw_B3_L7", 3, -1, 3, 7, False, ()),
            ("3x+5_exc_B3_L7", 3, 5, 3, 7, False, (1, 5, 19, 23)),
            ("5x+1_B3_L7", 5, 1, 3, 7, False, (1, 7, 13, 17)),
            ("3x+1_dy_B5_L59", 3, 1, 5, 59, True, ()),
            ("3x+1_dy_B6_L54", 3, 1, 6, 54, True, ()),
        )
        sel = tuple(filter(lambda c: c[3] <= self.max_b, cases))
        # Verify mod-3 / mod-9 polytope & CNF soundness on genuine surviving orbits.
        sound_cases = ((3, 1, 4, 6, 7, False), (3, 1, 5, 10, 27, False), (3, -1, 5, 7, 25, True), (3, 5, 5, 8, 27, False), (5, 1, 4, 7, 9, False))

        def _check_sound(sc: Tuple[int, int, int, int, int, bool]) -> int:
            av, cv, bb, hl, x0, exc = sc
            p3 = build_mod3_extended_polytope(av, cv, bb, hl, add_v2_runs=True, add_zero_runs=True, add_mod9=True, neg1_excised=exc)
            c3 = build_mod3_extended_cnf(av, cv, bb, hl, add_v2_runs=True, excise_x0=((1, 5, 17) if exc else ()))
            return verify_orbit_satisfies_mod3_polytope(p3, av, cv, x0) + verify_orbit_satisfies_cnf(c3, av, cv, x0)

        sound_viols = sum(map(_check_sound, sound_cases))
        rows = tuple(
            map(
                lambda c: {
                    "case": c[0],
                    **compare_milp_and_dpll_ablation(
                        c[1], c[2], c[3], c[4], dyadic_shell=c[5],
                        excise_x0=c[6], cg_rounds=self.cg_rounds, milp_time_limit=self.milp_time_limit,
                    ),
                },
                sel,
            )
        )
        pos_dy = tuple(filter(lambda r: str(r["case"]).startswith("3x+1_dy_"), rows))
        pos_m3_unsat = sum(
            map(lambda r: int(r["lp_milp"]["mod3_ext"]["lp_status"] == "CG_SPLIT_UNSAT" or r["lp_milp"]["mod3_mod9"]["lp_status"] == "CG_SPLIT_UNSAT"), pos_dy)  # type: ignore[index]
        )
        exact_viols = sound_viols + sum(map(lambda r: int(r["exact_viols"]), rows))  # type: ignore[arg-type]
        return {
            "has_scipy": HAS_SCIPY,
            "has_sympy": HAS_SYMPY,
            "sound_viols": sound_viols,
            "n_cases": len(rows),
            "n_pos_dy_cases": len(pos_dy),
            "n_pos_m3_lp_unsat": pos_m3_unsat,
            "rows": rows,
            "exact_viols": exact_viols,
            "survived": bool(pos_dy) and pos_m3_unsat == len(pos_dy),
        }


class ProofComplexityCutsAnalyzer(BaseRoundTriageAnalyzer):
    """Unified 3-pillar proof-complexity analyser (`cuts`, `sat-res`, `mod3-ext`, `all`)."""

    @property
    def domain_name(self) -> str:
        return "proof_complexity_cuts"

    def _default_config(self) -> ProofComplexityCutsConfig:
        return ProofComplexityCutsConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        cfg: ProofComplexityCutsConfig = config  # type: ignore[assignment]
        mode = str(cfg.mode)
        p1 = BitPhantomExcisionAndCuttingPlanesEngine(cfg.max_b, cfg.cg_rounds, cfg.milp_time_limit).run() if mode in ("cuts", "all") else None
        p2 = TseitinResolutionBackdoorEngine(cfg.sat_max_b).run() if mode in ("sat-res", "all") else None
        p3 = Mod3ExtendedBitLiftingEngine(min(cfg.max_b, 6), max(2, cfg.cg_rounds - 2), cfg.milp_time_limit).run() if mode in ("mod3-ext", "all") else None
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
            "cuts_pillar": p1,
            "sat_res_pillar": p2,
            "mod3_ext_pillar": p3,
        }

    def run_all(self) -> Dict[str, object]:
        return self._run_engine(self._default_config() if not hasattr(self, "_init_cfg") else self._init_cfg)

    def __init__(self, config: ProofComplexityCutsConfig = ProofComplexityCutsConfig()) -> None:
        self._init_cfg = config
        super().__init__(config)


# APAF Bioinformatics | proof_complexity_cuts.py | Approved | 2026-12-22
