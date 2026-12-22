"""Three-pillar Wall 1 Round 2 campaign: proof-logging CDCL/width, treewidth/backdoors, & MUS anatomy.

Pillar 1 (`ProofLoggingCDCLAndWidthEngine`):
  Runs exact resolution-proof-logging `1-UIP` CDCL (`lsb`, `vsids`, `w_first`) across all 5 maps
  (`3x+1`, `3x-1_exc`, `3x+5`, `3x+17`, `5x+1`) for `B = 3..max_b` plus 6 `SAT` controls, verifying
  every reachable DAG resolution step (`proof_verify_errors == 0`), measuring true proof width,
  LBD (glue), DAG-vs-tree reuse, and bracketing minimum width via exact `Res_3`/`Res_4`.

Pillar 2 (`PrimalTreewidthAndInternalBackdoorEngine`):
  Computes certified primal-graph treewidth lower bounds (`degeneracy`, `MMD+`), upper bounds
  (`min-deg`, `min-fill`), and temporal pathwidth on both `F_UP` and `C_proof`, and scans 4
  variable pools (`input_vars`, `parity_w`, `mitm_mid`, `mus_hub`) for internal Strong UP-Backdoors.

Pillar 3 (`ExactAndGroupMUSAnatomyEngine`):
  Extracts exact clause-level MUS (`|C_proof| <= max_mus_core`) and semantic Group-MUS across all
  `B = 3..max_b` shells with verified `SAT` deletion witnesses (`mus_crit_verify_errors == 0`),
  dissecting temporal span, overflow carry height, `v2_run` / `input_msb_zero` criticality, and `tw(MUS)`.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain
from typing import Dict, Sequence, Tuple

from .bit_circuit_proof_ops import strict_ballot_survivor_cone
from .models import ShortcutMap
from .proof_complexity_cuts_ops import build_collatz_tseitin_cnf, verify_orbit_satisfies_cnf
from .round_triage_common import BaseRoundTriageAnalyzer
from .sat_proof_anatomy_ops import (
    run_bounded_width_resolution,
    run_proof_logging_cdcl,
    simplify_cnf_by_up,
    tag_tseitin_cnf_clauses,
    verify_resolution_proof_dag,
)
from .sat_treewidth_mus_ops import (
    compute_primal_treewidth_bounds,
    dissect_mus_anatomy,
    extract_exact_clause_mus,
    extract_semantic_group_mus,
    measure_expanded_strong_backdoors,
)

SAT_ANATOMY_MODE_CHOICES: Tuple[str, ...] = ("cdcl-width", "treewidth-bd", "mus", "all")

__all__ = (
    "ExactAndGroupMUSAnatomyEngine",
    "PrimalTreewidthAndInternalBackdoorEngine",
    "ProofLoggingCDCLAndWidthEngine",
    "SAT_ANATOMY_MODE_CHOICES",
    "SatProofAnatomyAnalyzer",
    "SatProofAnatomyConfig",
)

# Exact UNSAT horizons under shared strict-ballot 3^m > 2^t.
# Full cone [1, 2^B) for B = 3, 4; dyadic shell [2^{B-1}, 2^B) for B = 5..8.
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
    ("5x+1_sat_B4_L7", 5, 1, 4, 7, False, (), 9),
    ("3x+17_sat_B5_L10", 3, 17, 5, 10, False, (), 11),
)

_FOIL_LABELS: Tuple[str, ...] = ("3x-1_exc", "3x+5", "3x+17", "5x+1")


@dataclass(frozen=True)
class SatProofAnatomyConfig:
    """Configuration for the 3-pillar SAT proof-anatomy & MUS campaign."""

    mode: str = "all"
    max_b: int = 8
    max_conflicts: int = 1024
    max_mus_core: int = 400
    maps: Tuple[str, ...] = ()
    seed: int = 42


def _exact_strict_ballot_survivors(
    a_val: int, c_val: int, bits_b: int, horizon_l: int, dyadic: bool, excise: Tuple[int, ...],
) -> Tuple[int, ...]:
    """Pure-stdlib exact surviving odd seeds under shared strict-ballot `3^m > 2^t` respecting `excise`."""
    lo = (1 << (bits_b - 1)) + 1 if dyadic else 1
    poles = frozenset(excise)
    smap = ShortcutMap(a_val, c_val)

    def _survives(x0: int) -> bool:
        def _step(acc: Tuple[int, int, bool], t: int) -> Tuple[int, int, bool]:
            x_cur, m_cur, ok = acc
            if not ok or x_cur <= 0:
                return (x_cur, m_cur, False)
            m_nxt = m_cur + (x_cur & 1)
            x_nxt = smap.step(x_cur)
            return (x_nxt, m_nxt, (3 ** m_nxt) > (1 << t))

        return reduce(_step, range(1, horizon_l + 1), (x0, 0, True))[2]

    return tuple(filter(_survives, filter(lambda x: x not in poles, range(lo, 1 << bits_b, 2))))


def _build_unsat_cases(max_b: int, maps: Tuple[str, ...] = ()) -> Tuple[Tuple[str, int, int, int, int, bool, Tuple[int, ...]], ...]:
    allow = frozenset(maps)

    def _for_map(kv: Tuple[str, Tuple[int, int, Tuple[Tuple[int, int, bool, Tuple[int, ...]], ...]]]) -> Tuple[Tuple[str, int, int, int, int, bool, Tuple[int, ...]], ...]:
        lbl, (av, cv, specs) = kv
        if allow and lbl not in allow:
            return ()
        return tuple(map(lambda sp: (lbl, av, cv, sp[0], sp[1], sp[2], sp[3]), filter(lambda sp: sp[0] <= max_b, specs)))

    return tuple(chain.from_iterable(map(_for_map, _UNSAT_MATRIX.items())))


def _compile_case(av: int, cv: int, bb: int, hl: int, dy: bool, exc: Tuple[int, ...], add_v2: bool = True) -> Dict[str, object]:
    cnf = build_collatz_tseitin_cnf(av, cv, bb, hl, dyadic_shell=dy, add_v2_runs=(add_v2 and av == 3 and cv == 1), excise_x0=exc)
    w_vars = tuple(map(lambda i: i + 1, cnf["w_indices"]))  # type: ignore[arg-type]
    return {**cnf, "w_vars": w_vars}


def _check_monotone_sep(pos_vals: Sequence[Tuple[int, float]], foil_vals: Dict[str, Dict[int, float]], lower_is_better: bool) -> bool:
    if len(pos_vals) < 3:
        return False
    bs = tuple(map(lambda p: p[0], pos_vals))
    if not all(map(lambda b: all(map(lambda fl: b in foil_vals.get(fl, {}), _FOIL_LABELS)), bs)):
        return False
    if lower_is_better:
        return all(map(lambda pv: pv[1] < min(map(lambda fl: foil_vals[fl][pv[0]], _FOIL_LABELS)), pos_vals))
    return all(map(lambda pv: pv[1] > max(map(lambda fl: foil_vals[fl][pv[0]], _FOIL_LABELS)), pos_vals))


class ProofLoggingCDCLAndWidthEngine:
    """Pillar 1: proof-logging CDCL (`lsb`, `vsids`, `w_first`), DAG verifier, & `Res_3`/`Res_4`."""

    def __init__(self, max_b: int = 8, max_conflicts: int = 1024, maps: Tuple[str, ...] = ()) -> None:
        self.max_b = max(3, min(8, int(max_b)))
        self.max_conflicts = max(128, int(max_conflicts))
        self.maps = tuple(maps)

    def _run_unsat_one(self, spec: Tuple[str, int, int, int, int, bool, Tuple[int, ...]]) -> Dict[str, object]:
        lbl, av, cv, bb, hl, dy, exc = spec
        cnf = _compile_case(av, cv, bb, hl, dy, exc)
        orig = cnf["clauses"]  # type: ignore[assignment]
        n_vars = int(cnf["n_vars"])  # type: ignore[arg-type]
        in_vars = cnf["input_vars"]  # type: ignore[assignment]
        w_vars = cnf["w_vars"]  # type: ignore[assignment]
        run_lsb = run_proof_logging_cdcl(orig, n_vars, in_vars, w_vars, "lsb", self.max_conflicts)  # type: ignore[arg-type]
        run_vs = run_proof_logging_cdcl(orig, n_vars, in_vars, w_vars, "vsids", self.max_conflicts)  # type: ignore[arg-type]
        run_wf = run_proof_logging_cdcl(orig, n_vars, in_vars, w_vars, "w_first", self.max_conflicts)  # type: ignore[arg-type]

        def _chk(r: Dict[str, object]) -> Dict[str, object]:
            if r["status"] != "UNSAT":
                return {"proof_valid": False, "n_verify_errors": 0, "proof_core_indices": (), "dag_steps": 0, "active_leaves": 0, "tree_size_capped": 0, "dag_reuse_ratio": 0.0, "tree_overhead_ratio": 0.0, "proof_width": 0, "derived_max_width": 0}
            return verify_resolution_proof_dag(orig, r["proof_nodes"], r["empty_id"])  # type: ignore[arg-type]

        v_lsb, v_vs, v_wf = _chk(run_lsb), _chk(run_vs), _chk(run_wf)
        p_errs = int(v_lsb["n_verify_errors"]) + int(v_vs["n_verify_errors"]) + int(v_wf["n_verify_errors"])  # type: ignore[arg-type]
        core_ids: Tuple[int, ...] = v_lsb["proof_core_indices"]  # type: ignore[assignment]
        core_cls = tuple(map(lambda i: orig[i], core_ids)) if core_ids else orig  # type: ignore[index]
        r3 = run_bounded_width_resolution(core_cls, n_vars, max_width=3, max_clauses=1800, max_rounds=8)  # type: ignore[arg-type]
        r4 = run_bounded_width_resolution(core_cls, n_vars, max_width=4, max_clauses=1200, max_rounds=5) if bb <= 5 else {"status": "SKIPPED_BGT5", "rounds": 0, "n_init": 0, "n_final": 0, "max_width": 4}  # type: ignore[arg-type]
        surv_cnt = len(_exact_strict_ballot_survivors(av, cv, bb, hl, dy, exc))
        false_ref = int((run_lsb["status"] == "UNSAT" or run_vs["status"] == "UNSAT" or run_wf["status"] == "UNSAT") and surv_cnt > 0)
        return {
            "map": lbl, "bits_b": bb, "horizon_l": hl, "dyadic": dy,
            "n_vars": n_vars, "n_clauses": cnf["n_clauses"], "n_free": len(in_vars),  # type: ignore[arg-type]
            "lsb": {"status": run_lsb["status"], "conflicts": run_lsb["conflicts"], "decisions": run_lsb["decisions"], "learned": run_lsb["learned_count"], "learned_w": run_lsb["learned_width_stats"], "lbd": run_lsb["lbd_stats"], "dag_steps": v_lsb["dag_steps"], "active_leaves": v_lsb["active_leaves"], "tree_size_capped": v_lsb["tree_size_capped"], "dag_reuse_ratio": v_lsb["dag_reuse_ratio"], "tree_overhead_ratio": v_lsb["tree_overhead_ratio"], "proof_width": v_lsb["proof_width"], "derived_max_width": v_lsb["derived_max_width"], "proof_valid": v_lsb["proof_valid"]},
            "vsids": {"status": run_vs["status"], "conflicts": run_vs["conflicts"], "decisions": run_vs["decisions"], "learned": run_vs["learned_count"], "learned_w": run_vs["learned_width_stats"], "lbd": run_vs["lbd_stats"], "dag_steps": v_vs["dag_steps"], "proof_width": v_vs["proof_width"], "proof_valid": v_vs["proof_valid"]},
            "w_first": {"status": run_wf["status"], "conflicts": run_wf["conflicts"], "decisions": run_wf["decisions"], "learned": run_wf["learned_count"], "learned_w": run_wf["learned_width_stats"], "lbd": run_wf["lbd_stats"], "dag_steps": v_wf["dag_steps"], "proof_width": v_wf["proof_width"], "proof_valid": v_wf["proof_valid"]},
            "res3": r3, "res4": r4, "proof_verify_errors": p_errs, "false_refutes": false_ref,
        }

    def _run_sat_one(self, ctrl: Tuple[str, int, int, int, int, bool, Tuple[int, ...], int]) -> Dict[str, object]:
        lbl, av, cv, bb, hl, dy, exc, x0 = ctrl
        cnf = _compile_case(av, cv, bb, hl, dy, exc)
        orb_v = verify_orbit_satisfies_cnf(cnf, av, cv, x0)
        res = run_proof_logging_cdcl(cnf["clauses"], int(cnf["n_vars"]), cnf["input_vars"], cnf["w_vars"], "lsb", self.max_conflicts)  # type: ignore[arg-type]
        r3 = run_bounded_width_resolution(cnf["clauses"], int(cnf["n_vars"]), max_width=3, max_clauses=600, max_rounds=4) if hl <= 10 else {"status": "SKIPPED_HL"}  # type: ignore[arg-type]
        f_ref = int(res["status"] == "UNSAT" or r3["status"] == "UNSAT")
        return {"case": lbl, "orbit_viols": orb_v, "cdcl_status": res["status"], "model_viols": res["model_viols"], "res3_status": r3["status"], "false_refute": f_ref}

    def run(self) -> Dict[str, object]:
        rows = tuple(map(self._run_unsat_one, _build_unsat_cases(self.max_b, self.maps)))
        sat_sel = tuple(filter(lambda c: c[3] <= max(self.max_b, 4), _SAT_CONTROLS))
        sat_rows = tuple(map(self._run_sat_one, sat_sel))
        p_errs = sum(map(lambda r: int(r["proof_verify_errors"]), rows))  # type: ignore[arg-type]
        s_viols = sum(map(lambda r: int(r["orbit_viols"]) + int(r["model_viols"]), sat_rows))  # type: ignore[arg-type]
        f_refs = sum(map(lambda r: int(r["false_refutes"]), rows)) + sum(map(lambda r: int(r["false_refute"]), sat_rows))  # type: ignore[arg-type]
        pos_dy = tuple(filter(lambda r: r["map"] == "3x+1" and bool(r["dyadic"]) and r["lsb"]["status"] == "UNSAT", rows))  # type: ignore[index]
        pos_w = tuple(map(lambda r: (int(r["bits_b"]), float(r["lsb"]["proof_width"])), pos_dy))  # type: ignore[arg-type,index]
        foil_w: Dict[str, Dict[int, float]] = {}
        reduce(lambda _u, r: foil_w.setdefault(str(r["map"]), {}).__setitem__(int(r["bits_b"]), float(r["lsb"]["proof_width"])) if (r["map"] in _FOIL_LABELS and bool(r["dyadic"]) and r["lsb"]["status"] == "UNSAT") else None, rows, None)  # type: ignore[arg-type,index]
        sep_w = _check_monotone_sep(pos_w, foil_w, lower_is_better=True)
        res3_pos_unsat = sum(map(lambda r: int(r["res3"]["status"] == "UNSAT"), pos_dy))  # type: ignore[index]
        res3_foil_unsat = sum(map(lambda r: int(r["map"] in _FOIL_LABELS and bool(r["dyadic"]) and r["res3"]["status"] == "UNSAT"), rows))  # type: ignore[index]
        survived = (p_errs == 0 and s_viols == 0 and f_refs == 0 and (sep_w or (bool(pos_dy) and res3_pos_unsat == len(pos_dy) and res3_foil_unsat == 0)))
        return {
            "n_cases": len(rows), "n_sat_controls": len(sat_rows),
            "proof_verify_errors": p_errs, "sound_viols": s_viols, "false_refutes": f_refs,
            "monotone_width_sep": sep_w, "res3_pos_dy_unsat": res3_pos_unsat, "res3_foil_dy_unsat": res3_foil_unsat,
            "rows": rows, "sat_controls": sat_rows, "survived": survived,
        }


class PrimalTreewidthAndInternalBackdoorEngine:
    """Pillar 2: primal-graph treewidth (`F_UP`, `C_proof`) & 4-pool Strong UP-Backdoors."""

    def __init__(self, max_b: int = 8, max_conflicts: int = 1024, maps: Tuple[str, ...] = ()) -> None:
        self.max_b = max(3, min(8, int(max_b)))
        self.max_conflicts = max(128, int(max_conflicts))
        self.maps = tuple(maps)

    def _run_one(self, spec: Tuple[str, int, int, int, int, bool, Tuple[int, ...]]) -> Dict[str, object]:
        lbl, av, cv, bb, hl, dy, exc = spec
        cnf = _compile_case(av, cv, bb, hl, dy, exc)
        orig = cnf["clauses"]  # type: ignore[assignment]
        n_vars = int(cnf["n_vars"])  # type: ignore[arg-type]
        tags = tag_tseitin_cnf_clauses(cnf)
        up = simplify_cnf_by_up(orig, n_vars)  # type: ignore[arg-type]
        fup_cls = up["rem_clauses"] if up["status"] == "OPEN" else ()  # type: ignore[assignment]
        tw_fup = compute_primal_treewidth_bounds(fup_cls, clause_steps=None, max_minfill_vars=320, max_mmd_vars=1200)
        res = run_proof_logging_cdcl(orig, n_vars, cnf["input_vars"], cnf["w_vars"], "lsb", self.max_conflicts)  # type: ignore[arg-type]
        chk = verify_resolution_proof_dag(orig, res["proof_nodes"], res["empty_id"]) if res["status"] == "UNSAT" else {"proof_valid": False, "n_verify_errors": 0, "proof_core_indices": ()}  # type: ignore[arg-type]
        core_ids: Tuple[int, ...] = chk["proof_core_indices"]  # type: ignore[assignment]
        core_cls = tuple(map(lambda i: orig[i], core_ids)) if core_ids else orig  # type: ignore[index]
        core_steps = tuple(map(lambda i: int(tags[i]["step_t"]), core_ids)) if core_ids else tuple(map(lambda tg: int(tg["step_t"]), tags))  # type: ignore[arg-type]
        tw_core = compute_primal_treewidth_bounds(core_cls, clause_steps=core_steps, max_minfill_vars=350, max_mmd_vars=1200)
        bd = measure_expanded_strong_backdoors(cnf, core_cls, max_k=5, max_probes=512)
        return {
            "map": lbl, "bits_b": bb, "horizon_l": hl, "dyadic": dy,
            "n_vars": n_vars, "n_free": len(cnf["input_vars"]),  # type: ignore[arg-type]
            "fup_open_vars": up.get("n_open_vars", 0), "core_clauses": len(core_cls),
            "tw_fup": tw_fup, "tw_core": tw_core, "backdoors": bd,
            "proof_verify_errors": int(chk["n_verify_errors"]),  # type: ignore[arg-type]
        }

    def run(self) -> Dict[str, object]:
        rows = tuple(map(self._run_one, _build_unsat_cases(self.max_b, self.maps)))
        p_errs = sum(map(lambda r: int(r["proof_verify_errors"]), rows))  # type: ignore[arg-type]
        pos_dy = tuple(filter(lambda r: r["map"] == "3x+1" and bool(r["dyadic"]), rows))
        pos_tw = tuple(map(lambda r: (int(r["bits_b"]), float(r["tw_core"]["tw_ub"])), pos_dy))  # type: ignore[arg-type,index]
        foil_tw: Dict[str, Dict[int, float]] = {}
        reduce(lambda _u, r: foil_tw.setdefault(str(r["map"]), {}).__setitem__(int(r["bits_b"]), float(r["tw_core"]["tw_ub"])) if (r["map"] in _FOIL_LABELS and bool(r["dyadic"])) else None, rows, None)  # type: ignore[arg-type,index]
        sep_tw = _check_monotone_sep(pos_tw, foil_tw, lower_is_better=True)
        pos_sub_bd = all(
            map(
                lambda r: r["backdoors"]["best_internal_bd"] is not None and int(r["backdoors"]["best_internal_bd"]) < int(r["n_free"]),  # type: ignore[index,arg-type]
                pos_dy,
            )
        ) if pos_dy else False
        return {
            "n_cases": len(rows), "proof_verify_errors": p_errs,
            "monotone_tw_sep": sep_tw, "pos_sublinear_internal_bd": pos_sub_bd,
            "rows": rows, "survived": (p_errs == 0 and (sep_tw or pos_sub_bd)),
        }


class ExactAndGroupMUSAnatomyEngine:
    """Pillar 3: exact clause-level MUS & semantic Group-MUS anatomy across all 5 maps."""

    def __init__(self, max_b: int = 8, max_conflicts: int = 1024, max_mus_core: int = 400, maps: Tuple[str, ...] = ()) -> None:
        self.max_b = max(3, min(8, int(max_b)))
        self.max_conflicts = max(128, int(max_conflicts))
        self.max_mus_core = max(50, int(max_mus_core))
        self.maps = tuple(maps)

    def _run_one(self, spec: Tuple[str, int, int, int, int, bool, Tuple[int, ...]]) -> Dict[str, object]:
        lbl, av, cv, bb, hl, dy, exc = spec
        cnf = _compile_case(av, cv, bb, hl, dy, exc)
        orig = cnf["clauses"]  # type: ignore[assignment]
        n_vars = int(cnf["n_vars"])  # type: ignore[arg-type]
        in_vars, w_vars = cnf["input_vars"], cnf["w_vars"]  # type: ignore[assignment]
        tags = tag_tseitin_cnf_clauses(cnf)
        res = run_proof_logging_cdcl(orig, n_vars, in_vars, w_vars, "lsb", self.max_conflicts)  # type: ignore[arg-type]
        chk = verify_resolution_proof_dag(orig, res["proof_nodes"], res["empty_id"]) if res["status"] == "UNSAT" else {"proof_valid": False, "n_verify_errors": 0, "proof_core_indices": ()}  # type: ignore[arg-type]
        core_ids: Tuple[int, ...] = chk["proof_core_indices"]  # type: ignore[assignment]
        if not chk["proof_valid"]:
            return {"map": lbl, "bits_b": bb, "horizon_l": hl, "dyadic": dy, "status": "NO_PROOF_CORE", "core_size": len(core_ids), "proof_verify_errors": int(chk["n_verify_errors"]), "mus_crit_verify_errors": 0}  # type: ignore[arg-type]
        cl_mus = extract_exact_clause_mus(orig, core_ids, n_vars, in_vars, w_vars, max_core_size=self.max_mus_core, max_conflicts=min(512, self.max_conflicts))  # type: ignore[arg-type]
        grp_mus = extract_semantic_group_mus(cnf, tags, core_ids, max_conflicts=min(192, self.max_conflicts))
        ref_ids = cl_mus["mus_indices"] if cl_mus["status"] == "EXACT_MUS" else grp_mus["group_clause_ids"]
        anat = dissect_mus_anatomy(cnf, tags, ref_ids, grp_mus["group_mus_keys"])  # type: ignore[arg-type]
        crit_errs = int(cl_mus["crit_verify_errors"]) + int(grp_mus["group_crit_verify_errors"])  # type: ignore[arg-type]
        p_errs = int(chk["n_verify_errors"]) + int(cl_mus["mus_proof_errors"]) + int(grp_mus["group_proof_errors"])  # type: ignore[arg-type]
        return {
            "map": lbl, "bits_b": bb, "horizon_l": hl, "dyadic": dy,
            "core_size": len(core_ids), "n_clauses": cnf["n_clauses"],
            "clause_mus": {k: v for k, v in cl_mus.items() if k != "mus_indices"},
            "group_mus": {k: v for k, v in grp_mus.items() if k not in ("group_clause_ids", "group_mus_keys")},
            "group_mus_keys_head": tuple(map(lambda gk: f"{gk[0]}:{gk[1]}", grp_mus["group_mus_keys"][:12])),  # type: ignore[index]
            "anatomy": anat,
            "proof_verify_errors": p_errs,
            "mus_crit_verify_errors": crit_errs,
        }

    def run(self) -> Dict[str, object]:
        rows = tuple(map(self._run_one, _build_unsat_cases(self.max_b, self.maps)))
        p_errs = sum(map(lambda r: int(r["proof_verify_errors"]), rows))  # type: ignore[arg-type]
        c_errs = sum(map(lambda r: int(r["mus_crit_verify_errors"]), rows))  # type: ignore[arg-type]
        pos_dy = tuple(filter(lambda r: r["map"] == "3x+1" and bool(r["dyadic"]) and "anatomy" in r, rows))
        pos_g = tuple(map(lambda r: (int(r["bits_b"]), float(r["anatomy"]["n_mus_groups"])), pos_dy))  # type: ignore[arg-type,index]
        foil_g: Dict[str, Dict[int, float]] = {}
        reduce(lambda _u, r: foil_g.setdefault(str(r["map"]), {}).__setitem__(int(r["bits_b"]), float(r["anatomy"]["n_mus_groups"])) if (r["map"] in _FOIL_LABELS and bool(r["dyadic"]) and "anatomy" in r) else None, rows, None)  # type: ignore[arg-type,index]
        sep_g = _check_monotone_sep(pos_g, foil_g, lower_is_better=True)
        return {
            "n_cases": len(rows), "proof_verify_errors": p_errs, "mus_crit_verify_errors": c_errs,
            "monotone_group_mus_sep": sep_g, "rows": rows,
            "survived": (p_errs == 0 and c_errs == 0 and sep_g),
        }


class SatProofAnatomyAnalyzer(BaseRoundTriageAnalyzer):
    """Unified 3-pillar SAT proof-anatomy analyser (`cdcl-width`, `treewidth-bd`, `mus`, `all`)."""

    @property
    def domain_name(self) -> str:
        return "sat_proof_anatomy"

    def _default_config(self) -> SatProofAnatomyConfig:
        return SatProofAnatomyConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        cfg: SatProofAnatomyConfig = config  # type: ignore[assignment]
        mode = str(cfg.mode)
        p1 = ProofLoggingCDCLAndWidthEngine(cfg.max_b, cfg.max_conflicts, cfg.maps).run() if mode in ("cdcl-width", "all") else None
        p2 = PrimalTreewidthAndInternalBackdoorEngine(cfg.max_b, cfg.max_conflicts).run() if mode in ("treewidth-bd", "all") else None
        p3 = ExactAndGroupMUSAnatomyEngine(cfg.max_b, cfg.max_conflicts, cfg.max_mus_core, cfg.maps).run() if mode in ("mus", "all") else None
        active = tuple(filter(lambda p: p is not None, (p1, p2, p3)))
        p_errs = sum(map(lambda p: int(p.get("proof_verify_errors", 0)), active))  # type: ignore[arg-type]
        c_errs = sum(map(lambda p: int(p.get("mus_crit_verify_errors", 0)), active))  # type: ignore[arg-type]
        s_viols = sum(map(lambda p: int(p.get("sound_viols", 0)), active))  # type: ignore[arg-type]
        f_refs = sum(map(lambda p: int(p.get("false_refutes", 0)), active))  # type: ignore[arg-type]
        survived = sum(map(lambda p: int(bool(p["survived"])), active))  # type: ignore[index]
        return {
            "mode": mode,
            "verdict": "SURVIVED_REQUIRES_AUDIT" if survived > 0 else "KILLED_FULL_FOIL_MATRIX",
            "survived_pillars": survived,
            "total_pillars": len(active),
            "exact_viols": p_errs + c_errs + s_viols + f_refs,
            "proof_verify_errors": p_errs,
            "mus_crit_verify_errors": c_errs,
            "sound_viols": s_viols,
            "false_refutes": f_refs,
            "collatz_conjecture_closed": False,
            "cdcl_width_pillar": p1,
            "treewidth_bd_pillar": p2,
            "mus_pillar": p3,
        }

    def run_all(self) -> Dict[str, object]:
        return self._run_engine(self._default_config() if not hasattr(self, "_init_cfg") else self._init_cfg)

    def __init__(self, config: SatProofAnatomyConfig = SatProofAnatomyConfig()) -> None:
        self._init_cfg = config
        super().__init__(config)


# APAF Bioinformatics | sat_proof_anatomy.py | Approved | 2026-12-22
