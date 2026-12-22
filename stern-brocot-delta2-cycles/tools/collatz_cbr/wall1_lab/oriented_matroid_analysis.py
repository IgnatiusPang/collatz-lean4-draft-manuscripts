"""Three-pillar Round 8 campaign: Oriented Matroids, Chirotopes, & Sign-Vector Elimination.

Pillar 1 (`CarryBallotChirotopeEngine`):
  Complete exact rank-5 chirotopes, 3-term Grassmann-Plucker rigidity & simplicial mutation
  spectra, signed circuits/cocircuits with orthogonality verification, `~q` reorientation
  invariance, and Las Vergnas single-element GP extension tests across `5` maps (`B = 3..7`).

Pillar 2 (`ActiveBasisCocircuitEngine`):
  Exact sparse SymPy `DomainMatrix(QQ)` equality rank & active-core nullspace cocircuits on
  full uncompressed `B = 3..7` polytopes (`n_vars <= 4,026`), phantom covector sign anatomy,
  coefficient bit-length blow-up (`K5`), and Bland-Minty nonnegative cocircuit scans (`K1`).

Pillar 3 (`SignVectorEliminationEngine`):
  Level 1 (`OM-FM`) raw vs exact integer carry elimination, Level 2 (`OM-Prop`/`OM-FL`)
  Boolean-complementary sign propagation augmented with SymPy active cocircuits, and Level 3
  (`OM-Branch`) elimination trees (`lsb`/`msb`/`phantom_core`) plus exact sign backdoors.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from typing import Dict, List, Optional, Sequence, Tuple

from .bit_circuit_proof_ops import (
    HAS_SCIPY,
    HAS_SYMPY,
    build_bit_adder_polytope,
    popcount_int,
)
from .models import ShortcutMap
from .overnight_common import exact_strict_surv_count as _exact_strict_surv_count
from .oriented_matroid_ops import (
    audit_three_term_gp_chirotope,
    build_compact_carry_ballot_arrangement,
    compute_complete_chirotope,
    extract_active_face_qq_cocircuits,
)
from .proof_complexity_cuts_ops import build_strengthened_bit_polytope
from .round_triage_common import BaseRoundTriageAnalyzer, BaseSymbolicTriageEngine
from .sign_elim_ops import (
    IntIneq,
    run_om_complementary_branch_search,
    run_row_sign_elimination_audit,
    verify_full_adder_k2_row_sign_collapse,
    verify_orbit_satisfies_cocircuits,
)

ORIENTED_MATROID_MODE_CHOICES: Tuple[str, ...] = (
    "symbolic",
    "chirotope",
    "active-basis",
    "sign-elim",
    "all",
)

_SAT_CONTROLS: Tuple[Tuple[str, int, int, int, int, bool, Tuple[int, ...], int], ...] = (
    ("3x+1_sat_B3_L6", 3, 1, 3, 6, False, (), 7),
    ("3x+1_sat_B5_L20", 3, 1, 5, 20, False, (), 27),
    ("3x-1_raw_sat_B5_L10", 3, -1, 5, 10, True, (), 17),
    ("3x+5_raw_sat_B7_L27", 3, 5, 7, 27, True, (), 123),
    ("3x+17_sat_B5_L10", 3, 17, 5, 10, False, (), 11),
    ("5x+1_sat_B4_L7", 5, 1, 4, 7, False, (), 9),
)

_UNSAT_MATRIX: Tuple[Tuple[str, int, int, Tuple[Tuple[int, int, bool, Tuple[int, ...]], ...]], ...] = (
    ("3x+1", 3, 1, ((3, 7, False, ()), (4, 7, False, ()), (5, 59, True, ()), (6, 54, True, ()), (7, 51, True, ()))),
    ("3x-1_exc", 3, -1, ((3, 3, False, (1, 5, 17)), (4, 5, False, (1, 5, 17)), (5, 10, True, (1, 5, 17)), (6, 12, True, (1, 5, 17)), (7, 18, True, (1, 5, 17)))),
    ("3x+5", 3, 5, ((3, 35, False, ()), (4, 35, False, ()), (5, 13, True, ()), (6, 13, True, ()), (7, 27, True, (123, 171)))),
    ("3x+17", 3, 17, ((3, 5, False, ()), (4, 16, False, ()), (5, 15, True, ()), (6, 16, True, ()), (7, 24, True, ()))),
    ("5x+1", 5, 1, ((3, 7, False, ()), (4, 27, False, ()), (5, 24, True, ()), (6, 15, True, ()), (7, 27, True, ()))),
)

__all__ = (
    "ActiveBasisCocircuitEngine",
    "CarryBallotChirotopeEngine",
    "ORIENTED_MATROID_MODE_CHOICES",
    "OrientedMatroidAnalyzer",
    "OrientedMatroidConfig",
    "OrientedMatroidSymbolicEngine",
    "SignVectorEliminationEngine",
)


@dataclass(frozen=True)
class OrientedMatroidConfig:
    """Configuration for Round 8 oriented-matroid, chirotope, and sign-elimination triage."""

    mode: str = "all"
    max_b: int = 7
    max_nodes: int = 2048
    seed: int = 42


def _build_poly_with_excise(
    a_val: int, c_val: int, bits_b: int, horizon_l: int,
    dyadic: bool, strengthened: bool, excise: Tuple[int, ...],
) -> Dict[str, object]:
    if strengthened:
        poly = build_strengthened_bit_polytope(
            a_val, c_val, bits_b, horizon_l,
            dyadic_shell=dyadic, add_v2_runs=True, add_zero_runs=True,
            neg1_excised=(a_val == 3 and c_val == -1 and 1 in excise),
        )
    else:
        poly = build_bit_adder_polytope(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic)
    if not excise:
        return poly
    x0_vars: Tuple[int, ...] = poly["x_vars"][0]  # type: ignore[index]
    extra_ub: List[Tuple[List[Tuple[int, float]], float]] = []

    def _add_ex(_u: None, ex: int) -> None:
        if ex <= 0 or ex >= (1 << bits_b):
            return None
        terms = list(map(lambda i: (x0_vars[i], 1.0 if ((ex >> i) & 1) else -1.0), range(bits_b)))
        extra_ub.append((terms, float(popcount_int(ex) - 1)))
        return None

    reduce(_add_ex, excise, None)
    return {**poly, "ub_rows": tuple(poly["ub_rows"]) + tuple(extra_ub)}  # type: ignore[arg-type]


def _matrix_tasks(max_b: int) -> Tuple[Tuple[str, int, int, int, int, bool, Tuple[int, ...], bool], ...]:
    out: List[Tuple[str, int, int, int, int, bool, Tuple[int, ...], bool]] = []

    def _add_entry(_u: None, entry: Tuple[str, int, int, Tuple[Tuple[int, int, bool, Tuple[int, ...]], ...]]) -> None:
        lbl, av, cv, specs = entry
        reduce(
            lambda _u2, sp: (
                (out.append(("3x+1_base", av, cv, sp[0], sp[1], sp[2], sp[3], False)), out.append(("3x+1_str", av, cv, sp[0], sp[1], sp[2], sp[3], True))) and None
                if lbl == "3x+1"
                else out.append((lbl, av, cv, sp[0], sp[1], sp[2], sp[3], False))
            ) if sp[0] <= max_b else None,
            specs,
            None,
        )
        return None

    reduce(_add_entry, _UNSAT_MATRIX, None)
    # Matching-horizon SAT Foil 1a control (`3x-1_raw` at `3x+1` horizons).
    reduce(
        lambda _u, sp: out.append(("3x-1_raw", 3, -1, sp[0], sp[1], sp[2], (), False)) if sp[0] <= max_b else None,
        _UNSAT_MATRIX[0][3],
        None,
    )
    return tuple(out)


class OrientedMatroidSymbolicEngine(BaseSymbolicTriageEngine):
    """Verify `K1`--`K5` exact oriented-matroid properties, synthetic GP catch, and `Foil 2` gap."""

    @staticmethod
    def analyse(max_b: int = 4) -> Dict[str, object]:
        return OrientedMatroidSymbolicEngine.run(max_b=max_b)

    @staticmethod
    def run(max_b: int = 4) -> Dict[str, object]:
        # K1: Bland-Minty Farkas check on SAT `3x+1 B=3 L=6` vs UNSAT fixed-x0 `3x+1 B=3 L=7` (`x0=3`).
        p_sat = _build_poly_with_excise(3, 1, 3, 6, False, False, ())
        af_sat = extract_active_face_qq_cocircuits(p_sat, 3, 1, 6, max_core_steps=4)
        k1_sat_ok = not bool(af_sat["has_pos_cocircuit"])
        p_fix = _build_poly_with_excise(3, 1, 3, 7, False, False, (1, 5, 7))
        af_fix = extract_active_face_qq_cocircuits(p_fix, 3, 1, 7, max_core_steps=4)
        k1_unsat_farkas_ok = bool(af_fix["has_pos_cocircuit"]) and bool(af_fix["exact_farkas_valid"])
        # K2: exact full-adder raw row-sign collapse proof.
        k2 = verify_full_adder_k2_row_sign_collapse()
        # K3: realisable 3-term GP exactness + synthetic 1-sign-flip negative control.
        arr_p = build_compact_carry_ballot_arrangement(3, 1, 4, 7, dyadic_shell=False)
        arr_n = build_compact_carry_ballot_arrangement(3, -1, 4, 7, dyadic_shell=False)
        arr_17 = build_compact_carry_ballot_arrangement(3, 17, 4, 16, dyadic_shell=False)
        arr_51 = build_compact_carry_ballot_arrangement(5, 1, 4, 27, dyadic_shell=False)
        bad_chiro = dict(arr_p["cfg1a_chiro"])  # type: ignore[arg-type]
        first_b = next(filter(lambda kv: kv[1] != 0, sorted(bad_chiro.items())), None)
        if first_b is not None:
            bad_chiro[first_b[0]] = -first_b[1]
        gp_syn = audit_three_term_gp_chirotope(bad_chiro, int(arr_p["cfg1a_n_elem"]), 5)  # type: ignore[arg-type]
        syn_caught = int(gp_syn["gp_axiom_viols"]) > 0  # type: ignore[arg-type]
        # K4: `c == 1 mod 4/16` carry-in identity & `~q` reorientation invariance & `Foil 2` separation.
        k4_cin_same = (arr_p["c_in"] == arr_17["c_in"]) and (arr_p["c_in"] != arr_n["c_in"])
        k4_reorient_viols = sum(map(lambda a: int(a["cfg1a_reorient_viols"]), (arr_p, arr_n, arr_17, arr_51)))  # type: ignore[arg-type]
        foil2_sep = (
            arr_p["cfg1a_n_circuits"] != arr_51["cfg1a_n_circuits"]
            or arr_p["cfg1a_n_bases"] != arr_51["cfg1a_n_bases"]
            or arr_p["cfg1b_gp"]["n_mutations"] != arr_51["cfg1b_gp"]["n_mutations"]  # type: ignore[index]
            or af_sat["eq_rank"] != extract_active_face_qq_cocircuits(_build_poly_with_excise(5, 1, 3, 6, False, False, ()), 5, 1, 6, max_core_steps=4)["eq_rank"]
        )
        # Positive orbit soundness on `3x+1 B=3 L=6 x0=7`.
        ov_sat = verify_orbit_satisfies_cocircuits(p_sat, af_sat["derived_ineqs"], 3, 1, 7)  # type: ignore[arg-type]
        gp_viols = sum(map(lambda a: int(a["gp_axiom_viols"]), (arr_p, arr_n, arr_17, arr_51)))  # type: ignore[arg-type]
        ortho_viols = sum(map(lambda a: int(a["ortho_viols"]), (arr_p, arr_n, arr_17, arr_51)))  # type: ignore[arg-type]
        # Small rank-3 sanity check verifying non-trivial realisable 3-term GP exactness.
        small_cols = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (1, 1, 1))
        sm_chi = compute_complete_chirotope(small_cols)
        sm_gp = audit_three_term_gp_chirotope(sm_chi["chiro"], 6, 3)  # type: ignore[arg-type]
        gp_viols += int(sm_gp["gp_axiom_viols"])  # type: ignore[arg-type]
        exact_v = int(not k1_sat_ok) + int(not k2["k2_confirmed"]) + int(not syn_caught) + k4_reorient_viols + ov_sat + gp_viols + ortho_viols
        pos_ok = k1_sat_ok and bool(k2["k2_confirmed"]) and syn_caught and (ov_sat == 0) and (gp_viols == 0) and (ortho_viols == 0)
        return {
            "has_sympy": HAS_SYMPY, "has_scipy": HAS_SCIPY,
            "k1_sat_no_pos_cocirc": k1_sat_ok,
            "k1_fixed_x0_unsat_farkas": k1_unsat_farkas_ok,
            "k1_fixed_x0_gap": af_fix.get("farkas_gap", ""),
            "k2_collapse": k2,
            "k3_synthetic_gp_viols": gp_syn["gp_axiom_viols"],
            "k3_synthetic_gp_caught": syn_caught,
            "k3_lv_1flip_caught": bool(arr_p["lv_1flip_caught"]),
            "k4_c_in_pos1_eq_17": k4_cin_same,
            "k4_reorient_viols": k4_reorient_viols,
            "foil2_separated": foil2_sep,
            "positive_controls_ok": pos_ok,
            "gp_axiom_viols": gp_viols,
            "ortho_viols": ortho_viols,
            "sound_viols": ov_sat,
            "exact_viols": exact_v,
            "backend": af_sat.get("backend", ""),
        }


class CarryBallotChirotopeEngine:
    """Pillar 1: Complete rank-5 chirotopes, GP rigidity, mutations, and Las Vergnas extensions."""

    def run(self, cfg: OrientedMatroidConfig) -> Dict[str, object]:
        tasks = _matrix_tasks(cfg.max_b)

        def _eval_one(t: Tuple[str, int, int, int, int, bool, Tuple[int, ...], bool]) -> Dict[str, object]:
            lbl, av, cv, bb, lh, dy, exc, stn = t
            if lbl == "3x+1_str":
                return {}
            arr = build_compact_carry_ballot_arrangement(av, cv, bb, lh, dyadic_shell=dy, excise_x0=exc)
            g1a: Dict[str, object] = arr["cfg1a_gp"]  # type: ignore[assignment]
            g1b: Dict[str, object] = arr["cfg1b_gp"]  # type: ignore[assignment]
            return {
                "label": lbl, "a_val": av, "c_val": cv, "bits_b": bb, "horizon_l": lh, "dyadic": dy,
                "c_in": arr["c_in"], "d_hi_bit": arr["d_hi_bit"],
                "cfg1a_n_bases": arr["cfg1a_n_bases"], "cfg1a_n_circuits": arr["cfg1a_n_circuits"],
                "cfg1a_n_cocircuits": arr["cfg1a_n_cocircuits"],
                "cfg1a_n_pos_cocircuits": arr["cfg1a_n_pos_cocircuits"],
                "cfg1a_2term_rigid": g1a["gp_2term_rigid_frac"],
                "cfg1a_mutations": g1a["n_mutations"],
                "cfg1a_reorient_viols": arr["cfg1a_reorient_viols"],
                "cfg1b_n_bases": arr["cfg1b_n_bases"], "cfg1b_n_circuits": arr["cfg1b_n_circuits"],
                "cfg1b_n_cocircuits": arr["cfg1b_n_cocircuits"],
                "cfg1b_2term_rigid": g1b["gp_2term_rigid_frac"],
                "cfg1b_mutations": g1b["n_mutations"],
                "lv_phantom_valid": arr["lv_phantom_valid"],
                "lv_1flip_caught": arr["lv_1flip_caught"],
                "gp_axiom_viols": arr["gp_axiom_viols"],
                "ortho_viols": arr["ortho_viols"],
            }

        rows = tuple(filter(bool, map(_eval_one, tasks)))
        b_vals = tuple(sorted(frozenset(map(lambda r: int(r["bits_b"]), rows))))  # type: ignore[arg-type]
        metrics = ("cfg1a_n_bases", "cfg1a_n_circuits", "cfg1a_2term_rigid", "cfg1a_mutations", "cfg1b_n_bases", "cfg1b_n_circuits", "cfg1b_2term_rigid", "cfg1b_mutations")

        def _is_sep_at_b(bb: int, mk: str) -> bool:
            br = tuple(filter(lambda r: int(r["bits_b"]) == bb, rows))  # type: ignore[arg-type]
            pos = next(filter(lambda r: r["label"] == "3x+1_base", br), None)
            if pos is None:
                return False
            pv = float(pos[mk])  # type: ignore[arg-type]
            foils = tuple(map(lambda r: float(r[mk]), filter(lambda r: r["label"] != "3x+1_base", br)))  # type: ignore[arg-type]
            return bool(foils) and ((pv < min(foils) - 1e-9) or (pv > max(foils) + 1e-9))

        always_sep = tuple(filter(lambda mk: bool(b_vals) and all(map(lambda bb: _is_sep_at_b(bb, mk), b_vals)), metrics))
        sep_cnts = dict(map(lambda mk: (mk, sum(map(lambda bb: int(_is_sep_at_b(bb, mk)), b_vals))), metrics))
        gp_v = sum(map(lambda r: int(r["gp_axiom_viols"]), rows))  # type: ignore[arg-type]
        or_v = sum(map(lambda r: int(r["ortho_viols"]), rows))  # type: ignore[arg-type]
        re_v = sum(map(lambda r: int(r["cfg1a_reorient_viols"]), rows))  # type: ignore[arg-type]
        n_lv_obs = sum(map(lambda r: int(r["label"] == "3x+1_base" and not bool(r["lv_phantom_valid"])), rows))
        return {
            "n_rows": len(rows), "sep_counts_by_b": sep_cnts, "always_separated_metrics": always_sep,
            "n_pos_lv_phantom_obstructed": n_lv_obs,
            "gp_axiom_viols": gp_v, "ortho_viols": or_v, "reorient_viols": re_v,
            "exact_viols": gp_v + or_v + re_v,
            "pillar_survived": (len(always_sep) > 0 or n_lv_obs > 0) and (gp_v + or_v + re_v == 0),
            "rows": rows,
        }


class ActiveBasisCocircuitEngine:
    """Pillar 2: Full-shell exact sparse `QQ` rank, phantom covector anatomy, & Bland-Minty scan."""

    def run(self, cfg: OrientedMatroidConfig) -> Tuple[Dict[str, object], Dict[str, Tuple[IntIneq, ...]], Dict[str, Tuple[int, ...]]]:
        sat_specs = tuple(filter(lambda s: s[3] <= cfg.max_b, _SAT_CONTROLS))
        derived_map: Dict[str, Tuple[IntIneq, ...]] = {}
        pcore_map: Dict[str, Tuple[int, ...]] = {}

        def _eval_sat(s: Tuple[str, int, int, int, int, bool, Tuple[int, ...], int]) -> Dict[str, object]:
            lbl, av, cv, bb, lh, dy, exc, x0 = s
            poly = _build_poly_with_excise(av, cv, bb, lh, dy, (av == 3 and cv == 1), exc)
            af = extract_active_face_qq_cocircuits(poly, av, cv, lh, max_core_steps=6)
            di: Tuple[IntIneq, ...] = af["derived_ineqs"]  # type: ignore[assignment]
            sv = verify_orbit_satisfies_cocircuits(poly, di, av, cv, x0)
            derived_map[lbl] = di
            pcore_map[lbl] = af.get("phantom_core_vars", ())  # type: ignore[assignment]
            false_r = int(bool(af["has_pos_cocircuit"]))
            return {
                "label": lbl, "bits_b": bb, "horizon_l": lh, "n_surv_exact": _exact_strict_surv_count(av, cv, bb, lh, dy, exc),
                "n_vars": af["n_vars"], "eq_rank": af["eq_rank"], "dof": af["dof"],
                "lp_status": af["lp_status"], "has_pos_cocircuit": af["has_pos_cocircuit"],
                "sound_viols": sv, "false_refute": false_r,
                "core_stats": af.get("core_stats", {}),
            }

        sat_rows = tuple(map(_eval_sat, sat_specs))
        tasks = _matrix_tasks(cfg.max_b)

        def _eval_mat(t: Tuple[str, int, int, int, int, bool, Tuple[int, ...], bool]) -> Dict[str, object]:
            lbl, av, cv, bb, lh, dy, exc, stn = t
            key = f"{lbl}_B{bb}_L{lh}"
            n_s = _exact_strict_surv_count(av, cv, bb, lh, dy, exc)
            poly = _build_poly_with_excise(av, cv, bb, lh, dy, stn, exc)
            af = extract_active_face_qq_cocircuits(poly, av, cv, lh, max_core_steps=6)
            derived_map[key] = af["derived_ineqs"]  # type: ignore[assignment]
            pcore_map[key] = af.get("phantom_core_vars", ())  # type: ignore[assignment]
            f_ref = int(n_s > 0 and bool(af["has_pos_cocircuit"]))
            return {
                "key": key, "label": lbl, "bits_b": bb, "horizon_l": lh, "dyadic": dy, "strengthened": stn,
                "n_surv_exact": n_s, "n_vars": af["n_vars"], "eq_rank": af["eq_rank"], "dof": af["dof"],
                "lp_status": af["lp_status"], "lp_w_sum": af.get("lp_w_sum"),
                "frac_wire_ratio": af.get("frac_wire_ratio"),
                "frac_x0_count": af.get("frac_x0_count"), "frac_w_count": af.get("frac_w_count"),
                "frac_carry_count": af.get("frac_carry_count"),
                "tight_ub_count": af.get("tight_ub_count"), "tight_ballot_count": af.get("tight_ballot_count"),
                "has_pos_cocircuit": af["has_pos_cocircuit"], "exact_farkas_valid": af.get("exact_farkas_valid", False),
                "core_stats": af.get("core_stats", {}), "false_refute": f_ref,
            }

        mat_rows = tuple(map(_eval_mat, tasks))
        pos_dy_cert = sum(map(lambda r: int(r["label"] in ("3x+1_base", "3x+1_str") and bool(r["dyadic"]) and bool(r["has_pos_cocircuit"]) and bool(r["exact_farkas_valid"])), mat_rows))
        sv_tot = sum(map(lambda r: int(r["sound_viols"]), sat_rows))  # type: ignore[arg-type]
        fr_tot = sum(map(lambda r: int(r["false_refute"]), sat_rows)) + sum(map(lambda r: int(r["false_refute"]), mat_rows))  # type: ignore[arg-type]
        summary: Dict[str, object] = {
            "n_sat_controls": len(sat_rows), "n_matrix_rows": len(mat_rows),
            "n_pos_dyadic_pos_cocircuit": pos_dy_cert,
            "sound_viols": sv_tot, "false_refutes": fr_tot,
            "exact_viols": sv_tot + fr_tot,
            "pillar_survived": (fr_tot == 0 and pos_dy_cert > 0),
            "sat_rows": sat_rows, "matrix_rows": mat_rows,
        }
        return (summary, derived_map, pcore_map)


class SignVectorEliminationEngine:
    """Pillar 3: `OM-FM`, `OM-Prop`/`OM-FL` with SymPy cocircuits, and `OM-Branch` backdoors."""

    def run(
        self,
        cfg: OrientedMatroidConfig,
        derived_map: Dict[str, Tuple[IntIneq, ...]],
        pcore_map: Dict[str, Tuple[int, ...]],
    ) -> Dict[str, object]:
        sat_specs = tuple(filter(lambda s: s[3] <= cfg.max_b, _SAT_CONTROLS))

        def _eval_sat(s: Tuple[str, int, int, int, int, bool, Tuple[int, ...], int]) -> Dict[str, object]:
            lbl, av, cv, bb, lh, dy, exc, x0 = s
            poly = _build_poly_with_excise(av, cv, bb, lh, dy, (av == 3 and cv == 1), exc)
            di = derived_map.get(lbl, ())
            pc = pcore_map.get(lbl, ())
            sv = verify_orbit_satisfies_cocircuits(poly, di, av, cv, x0)
            br = run_om_complementary_branch_search(poly, extra_ub_int=di, phantom_core_vars=pc, max_nodes=min(cfg.max_nodes, 512), max_backdoor_b=cfg.max_b)
            false_r = int(br["branch_lsb"]["status"] == "UNSAT" or br["branch_msb"]["status"] == "UNSAT" or br["branch_phantom_core"]["status"] == "UNSAT")  # type: ignore[index]
            return {"label": lbl, "sound_viols": sv, "false_refute": false_r, "om": br}

        sat_rows = tuple(map(_eval_sat, sat_specs))
        tasks = _matrix_tasks(cfg.max_b)

        def _eval_mat(t: Tuple[str, int, int, int, int, bool, Tuple[int, ...], bool]) -> Dict[str, object]:
            lbl, av, cv, bb, lh, dy, exc, stn = t
            key = f"{lbl}_B{bb}_L{lh}"
            n_s = _exact_strict_surv_count(av, cv, bb, lh, dy, exc)
            poly = _build_poly_with_excise(av, cv, bb, lh, dy, stn, exc)
            di = derived_map.get(key, ())
            pc = pcore_map.get(key, ())
            fm = run_row_sign_elimination_audit(poly, max_elim_wires=12)
            br = run_om_complementary_branch_search(poly, extra_ub_int=di, phantom_core_vars=pc, max_nodes=cfg.max_nodes, max_backdoor_b=cfg.max_b)
            any_unsat = br["branch_lsb"]["status"] == "UNSAT" or br["branch_msb"]["status"] == "UNSAT" or br["branch_phantom_core"]["status"] == "UNSAT"  # type: ignore[index]
            f_ref = int(n_s > 0 and any_unsat)
            return {
                "key": key, "label": lbl, "bits_b": bb, "horizon_l": lh, "dyadic": dy, "strengthened": stn,
                "n_surv_exact": n_s, "n_cocirc_added": len(di), "fm": fm, "om": br, "false_refute": f_ref,
            }

        mat_rows = tuple(map(_eval_mat, tasks))
        pos_dy = tuple(filter(lambda r: r["label"] in ("3x+1_base", "3x+1_str") and bool(r["dyadic"]), mat_rows))
        max_dy_b = max(map(lambda r: int(r["bits_b"]), pos_dy), default=0)  # type: ignore[arg-type]
        n_sub_bd = sum(
            map(
                lambda r: int(
                    r["om"]["min_sign_backdoor"] is not None  # type: ignore[index]
                    and int(r["om"]["min_sign_backdoor"]) < int(r["om"]["n_free_input_bits"]) - 1  # type: ignore[index,arg-type]
                    and float(r["om"]["backdoor_ratio"]) < 0.75  # type: ignore[index,arg-type]
                ),
                pos_dy,
            )
        )
        n_root_unsat = sum(
            map(
                lambda r: int(
                    int(r["bits_b"]) == max_dy_b  # type: ignore[arg-type]
                    and (r["om"]["om_prop_root_status"] == "CONFLICT" or r["om"]["om_fl_status"] == "CONFLICT")  # type: ignore[index]
                ),
                pos_dy,
            )
        )
        sv_tot = sum(map(lambda r: int(r["sound_viols"]), sat_rows))  # type: ignore[arg-type]
        fr_tot = sum(map(lambda r: int(r["false_refute"]), sat_rows)) + sum(map(lambda r: int(r["false_refute"]), mat_rows))  # type: ignore[arg-type]
        return {
            "n_sat_controls": len(sat_rows), "n_matrix_rows": len(mat_rows),
            "n_pos_dy_sub_exhaustive_bd": n_sub_bd,
            "n_pos_dy_root_or_fl_unsat": n_root_unsat,
            "sound_viols": sv_tot, "false_refutes": fr_tot,
            "exact_viols": sv_tot + fr_tot,
            "pillar_survived": (fr_tot == 0 and (n_sub_bd > 0 or n_root_unsat > 0)),
            "sat_rows": sat_rows, "matrix_rows": mat_rows,
        }


class OrientedMatroidAnalyzer(BaseRoundTriageAnalyzer):
    """Unified Round 8 analyser: Chirotopes, Active-Basis `QQ` Cocircuits, & Sign Elimination."""

    @property
    def domain_name(self) -> str:
        return "oriented_matroid_analysis"

    def _default_config(self) -> OrientedMatroidConfig:
        return OrientedMatroidConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        conf = config if isinstance(config, OrientedMatroidConfig) else OrientedMatroidConfig()
        sym = OrientedMatroidSymbolicEngine.run(max_b=min(conf.max_b, 4))
        p1 = CarryBallotChirotopeEngine().run(conf) if conf.mode in ("chirotope", "all") else None
        p2: Optional[Dict[str, object]] = None
        derived_map: Dict[str, Tuple[IntIneq, ...]] = {}
        pcore_map: Dict[str, Tuple[int, ...]] = {}
        if conf.mode in ("active-basis", "sign-elim", "all"):
            p2, derived_map, pcore_map = ActiveBasisCocircuitEngine().run(conf)
        p3 = SignVectorEliminationEngine().run(conf, derived_map, pcore_map) if conf.mode in ("sign-elim", "all") else None
        gp_v = int(sym["gp_axiom_viols"]) + (int(p1["gp_axiom_viols"]) if p1 else 0)  # type: ignore[arg-type]
        or_v = int(sym["ortho_viols"]) + (int(p1["ortho_viols"]) if p1 else 0)  # type: ignore[arg-type]
        sv_v = int(sym["sound_viols"]) + (int(p2["sound_viols"]) if p2 else 0) + (int(p3["sound_viols"]) if p3 else 0)  # type: ignore[arg-type]
        fr_v = (int(p2["false_refutes"]) if p2 else 0) + (int(p3["false_refutes"]) if p3 else 0)  # type: ignore[arg-type]
        ex_v = int(sym["exact_viols"]) + (int(p1["exact_viols"]) if p1 else 0) + (int(p2["exact_viols"]) if p2 else 0) + (int(p3["exact_viols"]) if p3 else 0)  # type: ignore[arg-type]
        survived = sum(
            map(
                lambda p: 1 if (p is not None and bool(p["pillar_survived"])) else 0,
                (p1, p2 if conf.mode in ("active-basis", "all") else None, p3),
            )
        )
        verdict = "CANDIDATE_SURVIVED_AUDIT_REQUIRED" if survived > 0 else "KILLED_FULL_FOIL_MATRIX"
        return {
            "domain": self.domain_name,
            "mode": conf.mode, "max_b": conf.max_b, "max_nodes": conf.max_nodes,
            "verdict": verdict, "survived_pillars": survived,
            "exact_viols": ex_v, "gp_axiom_viols": gp_v, "ortho_viols": or_v,
            "sound_viols": sv_v, "false_refutes": fr_v,
            "positive_controls_ok": bool(sym["positive_controls_ok"]),
            "foil2_separated": bool(sym["foil2_separated"]),
            "collatz_conjecture_closed": False,
            "symbolic": sym,
            "pillar1_chirotope": p1,
            "pillar2_active_basis": p2 if conf.mode in ("active-basis", "all") else None,
            "pillar3_sign_elim": p3,
        }

    def run(self, cfg: Optional[OrientedMatroidConfig] = None) -> Dict[str, object]:
        return self._run_engine(self._config if cfg is None else cfg)


# APAF Bioinformatics | oriented_matroid_analysis.py | Approved | 2026-12-22
