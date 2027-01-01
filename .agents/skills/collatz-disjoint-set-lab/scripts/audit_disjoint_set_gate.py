"""Zero-loop gate checker for Wall 3 disjoint-set (Stage 3) and Q1 paper/empirical audits."""

from __future__ import annotations

import argparse
import json
import pathlib
import sys
from typing import Dict, List, Optional, Sequence, Tuple

_CANONICAL_Q1_REGIMES: Tuple[str, ...] = ("p3_a1", "p5_twin", "p3_a2", "p5_a1")
_DEFAULT_LEDGER_PATH = (
    pathlib.Path(__file__).resolve().parent.parent / "references" / "wall3_q1_family_ledger.json"
)
_DEFAULT_PROOFLAB_SRC = pathlib.Path("/Users/ignatiuspang/Workings/2026/proof-falsification-lab/src")


def _extract_existing_handles_from_ledger(ledger: Dict[str, object]) -> Tuple[str, ...]:
    """Hydrate active Wall 3 handle IDs from killed families inside `ledger`."""
    if _DEFAULT_PROOFLAB_SRC.exists() and str(_DEFAULT_PROOFLAB_SRC) not in sys.path:
        sys.path.insert(0, str(_DEFAULT_PROOFLAB_SRC))
    from proof_lab.handle_corpus import WALL3_HANDLE_RULES, match_handles

    families = ledger.get("families")
    if not isinstance(families, dict):
        return ()

    def _handles_for(item: Tuple[str, object]) -> Tuple[str, ...]:
        fname, info = item
        if not isinstance(info, dict):
            return ()
        de_ids = info.get("de_ids") or ()
        is_killed = (len(de_ids) > 0) or (str(info.get("status", "")).upper() == "RETIRED")
        if not is_killed:
            return ()
        summary = str(info.get("kill_summary", ""))
        _prim, matched = match_handles(f"{fname} {summary}", WALL3_HANDLE_RULES)
        return matched

    return tuple(sorted(frozenset(sum(map(_handles_for, families.items()), ()))))


def _evaluate_handle_redundancy(
    spec: Dict[str, object],
    ledger: Dict[str, object],
    require_check: bool = False,
) -> Tuple[bool, Dict[str, object]]:
    """Run `proof_lab handle-redundancy` when `candidate_handles` is present or required."""
    raw_cand = spec.get("candidate_handles")
    cand = tuple(filter(None, map(lambda x: str(x).strip(), raw_cand))) if isinstance(raw_cand, (list, tuple)) else ()
    if not cand:
        if require_check:
            return (False, {"status": "MISSING_CANDIDATE_HANDLES", "alarm_triggered": True, "marginal_bits": 0.0})
        return (True, {"status": "NOT_PROVIDED", "alarm_triggered": False, "marginal_bits": None})
    if _DEFAULT_PROOFLAB_SRC.exists() and str(_DEFAULT_PROOFLAB_SRC) not in sys.path:
        sys.path.insert(0, str(_DEFAULT_PROOFLAB_SRC))
    try:
        from proof_lab.domains.handle_benchmarks import get_benchmark_context
    except ImportError as exc:
        return (not require_check, {"status": f"PROOFLAB_UNAVAILABLE: {exc}", "alarm_triggered": False})
    regime_id = str(spec.get("redundancy_regime", "p5_twin")).strip() or "p5_twin"
    existing = _extract_existing_handles_from_ledger(ledger)
    eng, reg, handles = get_benchmark_context(regime_id)
    res = eng.check_redundancy_alarm(reg, candidate_handle_ids=cand, existing_handle_ids=existing, handles=handles)
    override = str(spec.get("override_counterexample", "")).strip()
    ok = (not bool(res["alarm_triggered"])) or bool(override)
    return (ok, dict(res, status="OVERRIDDEN" if (bool(res["alarm_triggered"]) and bool(override)) else res["verdict"]))


def load_q1_family_ledger(ledger_path: Optional[pathlib.Path] = None) -> Dict[str, object]:
    """Load the machine-readable Wall 3 Q1 ansatz-family sunset ledger."""
    target = ledger_path if ledger_path is not None else _DEFAULT_LEDGER_PATH
    return json.loads(target.read_text(encoding="utf-8"))


def evaluate_disjoint_set_gate(payload: Dict[str, object]) -> Dict[str, object]:
    """Evaluate Stage 1 soundness and Stage 3 5-Foil separation invariants on audit JSON."""
    errors: List[str] = []
    if not bool(payload.get("all_pairwise_disjoint", False)):
        errors.append("Disjointness check failed: branch sets overlap.")
    if float(payload.get("max_plancherel_defect", 1.0)) > 1e-10:
        errors.append(
            f"Plancherel orthogonality defect too large: {payload.get('max_plancherel_defect')}"
        )
    if not bool(payload.get("stage1_kirchhoff_ok", False)):
        errors.append("Stage 1 Kirchhoff nilpotency or Lean #389 parity failed.")
    if bool(payload.get("collatz_conjecture_closed", False)):
        errors.append("Overclaim blocked: collatz_conjecture_closed must remain false.")

    cut_map = payload.get("cut_over_random_by_map") or {}
    cb_map = payload.get("cordoba_over_random_by_map") or {}
    stage3_sep = bool(payload.get("stage3_separates_pos_from_foils", False))
    expected_foils: Tuple[str, ...] = ("3x-1", "3x+5", "3x+13", "Foil3_c9", "5x+1")
    missing_foils = tuple(filter(lambda k: k not in cut_map or k not in cb_map, expected_foils))
    if missing_foils:
        errors.append(f"Missing foil control keys: {list(missing_foils)}")

    cut_pass = False
    cb_pass = False
    if "3x+1" in cut_map and not missing_foils:
        pos_cut = float(cut_map["3x+1"])  # type: ignore[index]
        cut_pass = all(map(lambda k: abs(pos_cut - float(cut_map[k])) > 0.15, expected_foils))  # type: ignore[index]
    if "3x+1" in cb_map and not missing_foils:
        pos_cb = float(cb_map["3x+1"])  # type: ignore[index]
        cb_pass = all(map(lambda k: abs(pos_cb - float(cb_map[k])) > 0.15, expected_foils))  # type: ignore[index]

    computed_sep = cut_pass or cb_pass
    verdict = "STAGE3_CANDIDATE" if (not errors and computed_sep and stage3_sep) else (
        "STAGE1_ONLY_NO_STAGE3_SEP" if not errors else "GATE_FAILED"
    )
    return {
        "passed_soundness": (len(errors) == 0),
        "stage3_cut_separates_all": cut_pass,
        "stage3_cordoba_separates_all": cb_pass,
        "stage3_separates_all": computed_sep,
        "verdict": verdict,
        "errors": errors,
    }


def evaluate_q1_paper_gate(
    spec: Dict[str, object],
    ledger: Optional[Dict[str, object]] = None,
    require_handle_check: bool = False,
) -> Dict[str, object]:
    """Screen a Wall 3 Q1 candidate proposal against the 5-check gate and Pattern #18 sunset cap."""
    active_ledger = ledger if ledger is not None else load_q1_family_ledger()
    policy = active_ledger.get("sunset_policy") or {}
    families = active_ledger.get("families") or {}
    max_consec = int(policy.get("max_consecutive_kills_per_family", 2))  # type: ignore[union-attr]
    max_total = int(policy.get("max_total_kills_per_family", 3))  # type: ignore[union-attr]
    max_zero_lean = int(policy.get("max_consecutive_zero_lean_rounds", 3))  # type: ignore[union-attr]
    cur_zero_lean = int(policy.get("current_consecutive_zero_lean_rounds", 0))  # type: ignore[union-attr]

    errors: List[str] = []
    if bool(spec.get("collatz_conjecture_closed", False)):
        errors.append("Overclaim blocked: collatz_conjecture_closed must remain false.")

    fam_name = str(spec.get("ansatz_family", "")).strip()
    override = str(spec.get("override_counterexample", "")).strip()
    fam_info = families.get(fam_name, {}) if isinstance(families, dict) else {}
    fam_status = str(fam_info.get("status", "UNKNOWN")) if isinstance(fam_info, dict) else "UNKNOWN"
    fam_consec = int(fam_info.get("consecutive_kills", 0)) if isinstance(fam_info, dict) else 0
    fam_total = len(fam_info.get("de_ids", ())) if isinstance(fam_info, dict) else 0
    family_blocked = bool(fam_name) and (
        fam_status == "RETIRED" or fam_consec >= max_consec or fam_total >= max_total
    )
    family_sunset_ok = bool(fam_name) and ((not family_blocked) or bool(override))
    if not fam_name:
        errors.append("Missing required ansatz_family identifier (Pattern #18).")
    elif family_blocked and not override:
        errors.append(
            f"Family '{fam_name}' is retired or past sunset cap "
            f"(status={fam_status}, consecutive_kills={fam_consec}, total_kills={fam_total})."
        )

    rat = spec.get("four_regime_rationale")
    rat_ok = isinstance(rat, dict) and all(
        map(lambda k: isinstance(rat.get(k), str) and bool(str(rat.get(k)).strip()), _CANONICAL_Q1_REGIMES)
    )
    alpha_sep_ok = bool(spec.get("separates_alpha_at_fixed_prime", False))
    four_regime_ok = rat_ok and alpha_sep_ok
    if not rat_ok:
        errors.append("four_regime_rationale must provide non-empty notes for p3_a1, p5_twin, p3_a2, and p5_a1.")
    if not alpha_sep_ok:
        errors.append("Candidate is alpha-blind at fixed prime (separates_alpha_at_fixed_prime is false).")

    restricts = bool(spec.get("restricts_domain", False))
    transfer_proved = bool(spec.get("closed_operator_transfer_proved", False))
    transfer_rat = str(spec.get("transfer_rationale", "")).strip()
    operator_invariance_ok = (not restricts) or (transfer_proved and bool(transfer_rat))
    if not operator_invariance_ok:
        errors.append("Restricted-domain ansatz lacks a proved closed-operator transfer and rationale.")

    ck_ok = bool(spec.get("survives_cramer_kakutani_corner", False))
    n1_ok = bool(spec.get("survives_isolated_n1_scut_path", False))
    cramer_and_isolated_path_ok = ck_ok and n1_ok
    if not ck_ok:
        errors.append("Candidate fails or omits exact Cramer-Kakutani corner check (DE-0400).")
    if not n1_ok:
        errors.append("Candidate fails or omits isolated N = 1 boundary-s_cut path check (DE-0396/DE-0403).")

    not_taut = bool(spec.get("not_pattern8_tautology", False))
    claims_linf = bool(spec.get("claims_global_linf_decay", False))
    controls_rmax = bool(spec.get("explicitly_controls_rmax", False))
    non_tautology_and_linf_ok = not_taut and ((not claims_linf) or controls_rmax)
    if not not_taut:
        errors.append("Candidate fails non-tautology check (Pattern #8 / DE-0389 / DE-0392).")
    if claims_linf and not controls_rmax:
        errors.append("Global L^infty decay claim lacks explicit r_max corner control (DE-0394 / DE-0401).")

    fam_values = (
        tuple(filter(lambda v: isinstance(v, dict), families.values()))
        if isinstance(families, dict)
        else ()
    )
    active_families_count = len(
        tuple(filter(lambda info: str(info.get("status", "UNKNOWN")) != "RETIRED", fam_values))
    )
    all_registered_families_retired = bool(fam_values) and (active_families_count == 0)

    handle_redundancy_ok, handle_redundancy_info = _evaluate_handle_redundancy(
        spec, active_ledger, require_check=require_handle_check
    )
    if not handle_redundancy_ok:
        errors.append(
            f"Zero-bit handle redundancy alarm triggered ({handle_redundancy_info.get('status')}): "
            "candidate adds 0.000 bits beyond already-active handles."
        )

    checks = {
        "family_sunset_ok": family_sunset_ok,
        "four_regime_ok": four_regime_ok,
        "operator_invariance_ok": operator_invariance_ok,
        "cramer_and_isolated_path_ok": cramer_and_isolated_path_ok,
        "non_tautology_and_linf_ok": non_tautology_and_linf_ok,
        "handle_redundancy_ok": handle_redundancy_ok,
    }
    passed = all(checks.values()) and (len(errors) == 0)
    fork_req = cur_zero_lean >= max_zero_lean
    advisory = (
        f"Strategy fork required ({cur_zero_lean} consecutive zero-Lean rounds >= {max_zero_lean}): "
        "import an outside mathematical framework, pivot to Wall 1/2, or bank the latest verified Lean milestone."
        if fork_req
        else "Within consecutive zero-Lean round budget."
    )
    return {
        "verdict": "Q1_PAPER_GATE_PASSED" if passed else "Q1_PAPER_GATE_BLOCKED",
        "passed": passed,
        "ansatz_family": fam_name,
        "checks": checks,
        "handle_redundancy": handle_redundancy_info,
        "errors": errors,
        "active_families_count": active_families_count,
        "all_registered_families_retired": all_registered_families_retired,
        "strategy_fork_required": fork_req,
        "advisory": advisory,
        "collatz_conjecture_closed": False,
    }


def evaluate_q1_empirical_audit(payload: Dict[str, object]) -> Dict[str, object]:
    """Validate a 4-regime Wall 3 Q1 empirical audit JSON payload."""
    errors: List[str] = []
    if bool(payload.get("collatz_conjecture_closed", False)):
        errors.append("Overclaim blocked: collatz_conjecture_closed must remain false.")

    regimes = payload.get("regimes")
    if not isinstance(regimes, dict):
        errors.append("Missing regimes mapping in Q1 audit payload.")
        reg_keys: Tuple[str, ...] = ()
    else:
        reg_keys = tuple(regimes.keys())
    missing = tuple(filter(lambda k: k not in reg_keys, _CANONICAL_Q1_REGIMES))
    if missing:
        errors.append(f"Missing canonical Q1 regimes: {list(missing)}")

    mass_err = payload.get("max_mass_err")
    dot_err = payload.get("max_dot_err")
    if mass_err is not None and float(mass_err) > 1e-10:
        errors.append(f"Transpose max_mass_err too large: {mass_err}")
    if dot_err is not None and float(dot_err) > 1e-10:
        errors.append(f"Transpose max_dot_err too large: {dot_err}")

    sep = bool(payload.get("unfrozen_vs_frozen_separated", False))
    passed_soundness = len(errors) == 0
    verdict = (
        "Q1_AUDIT_CANDIDATE"
        if (passed_soundness and sep)
        else ("Q1_AUDIT_KILLED" if passed_soundness else "Q1_AUDIT_INVALID")
    )
    return {
        "verdict": verdict,
        "passed_soundness": passed_soundness,
        "unfrozen_vs_frozen_separated": sep,
        "errors": errors,
        "collatz_conjecture_closed": False,
    }


def _build_valid_q1_spec() -> Dict[str, object]:
    return {
        "ansatz_family": "W3-Q1-FreshOutside-Test",
        "four_regime_rationale": {
            "p3_a1": "Unfrozen left root satisfies entropy excess above log 3.",
            "p5_twin": "Unfrozen left root shares entropy excess above log 5.",
            "p3_a2": "Frozen right root fails entropy condition despite same prime p = 3.",
            "p5_a1": "Frozen right root fails entropy condition (< 39/40).",
        },
        "separates_alpha_at_fixed_prime": True,
        "restricts_domain": True,
        "closed_operator_transfer_proved": True,
        "transfer_rationale": "Explicit closed semigroup invariance verified analytically.",
        "survives_cramer_kakutani_corner": True,
        "survives_isolated_n1_scut_path": True,
        "not_pattern8_tautology": True,
        "claims_global_linf_decay": False,
        "explicitly_controls_rmax": False,
        "collatz_conjecture_closed": False,
    }


def _run_self_test() -> int:
    good_stage3 = {
        "all_pairwise_disjoint": True,
        "max_plancherel_defect": 1e-15,
        "stage1_kirchhoff_ok": True,
        "stage3_separates_pos_from_foils": True,
        "collatz_conjecture_closed": False,
        "cut_over_random_by_map": {
            "3x+1": 1.35, "3x-1": 1.00, "3x+5": 1.02, "3x+13": 0.99, "Foil3_c9": 0.95, "5x+1": 1.01,
        },
        "cordoba_over_random_by_map": {
            "3x+1": 1.00, "3x-1": 1.00, "3x+5": 1.00, "3x+13": 1.00, "Foil3_c9": 1.00, "5x+1": 1.00,
        },
    }
    killed_stage3 = dict(good_stage3)
    killed_stage3["stage3_separates_pos_from_foils"] = False
    killed_stage3["cut_over_random_by_map"] = {
        "3x+1": 1.02, "3x-1": 1.01, "3x+5": 1.03, "3x+13": 1.00, "Foil3_c9": 0.98, "5x+1": 1.02,
    }
    bad_defect = dict(good_stage3)
    bad_defect["max_plancherel_defect"] = 0.05

    ledger = load_q1_family_ledger()
    sp_ok = _build_valid_q1_spec()
    sp_ret = dict(sp_ok, ansatz_family="W3-Q1-TrackM2-TruncatedLinf")
    sp_alpha = dict(sp_ok, separates_alpha_at_fixed_prime=False)
    sp_ck = dict(sp_ok, survives_cramer_kakutani_corner=False)
    sp_dom = dict(sp_ok, closed_operator_transfer_proved=False)
    sp_red = dict(sp_ok, candidate_handles=["H1_ABSTRACT_MARTINGALE_L2_BMO"], redundancy_regime="p5_twin")
    empty_ledger = dict(ledger, families={})

    live_policy = ledger.get("sunset_policy") or {}
    expected_live_fork = int(live_policy.get("current_consecutive_zero_lean_rounds", 0)) >= int(  # type: ignore[union-attr]
        live_policy.get("max_consecutive_zero_lean_rounds", 3)  # type: ignore[union-attr]
    )
    live_families = ledger.get("families") or {}
    live_fam_vals = (
        tuple(filter(lambda v: isinstance(v, dict), live_families.values()))
        if isinstance(live_families, dict)
        else ()
    )
    expected_active = len(
        tuple(filter(lambda info: str(info.get("status", "UNKNOWN")) != "RETIRED", live_fam_vals))
    )
    expected_all_retired = bool(live_fam_vals) and (expected_active == 0)
    synth_ledger = dict(
        ledger,
        sunset_policy=dict(live_policy, current_consecutive_zero_lean_rounds=3),  # type: ignore[arg-type]
    )

    q_ok = evaluate_q1_paper_gate(sp_ok, ledger)
    q_synth_fork = evaluate_q1_paper_gate(sp_ok, synth_ledger)
    q_ret = evaluate_q1_paper_gate(sp_ret, ledger)
    q_alpha = evaluate_q1_paper_gate(sp_alpha, ledger)
    q_ck = evaluate_q1_paper_gate(sp_ck, ledger)
    q_dom = evaluate_q1_paper_gate(sp_dom, ledger)
    q_red = evaluate_q1_paper_gate(sp_red, ledger)
    q_novel = evaluate_q1_paper_gate(sp_red, empty_ledger)

    a_ok = evaluate_q1_empirical_audit({
        "regimes": {"p3_a1": {}, "p5_twin": {}, "p3_a2": {}, "p5_a1": {}},
        "max_mass_err": 1e-15, "max_dot_err": 1e-15,
        "unfrozen_vs_frozen_separated": True, "collatz_conjecture_closed": False,
    })
    a_miss = evaluate_q1_empirical_audit({
        "regimes": {"p3_a1": {}, "p3_a2": {}},
        "unfrozen_vs_frozen_separated": True, "collatz_conjecture_closed": False,
    })
    a_kill = evaluate_q1_empirical_audit({
        "regimes": {"p3_a1": {}, "p5_twin": {}, "p3_a2": {}, "p5_a1": {}},
        "unfrozen_vs_frozen_separated": False, "collatz_conjecture_closed": False,
    })

    ok = (
        evaluate_disjoint_set_gate(good_stage3)["verdict"] == "STAGE3_CANDIDATE"
        and evaluate_disjoint_set_gate(killed_stage3)["verdict"] == "STAGE1_ONLY_NO_STAGE3_SEP"
        and evaluate_disjoint_set_gate(bad_defect)["verdict"] == "GATE_FAILED"
        and q_ok["verdict"] == "Q1_PAPER_GATE_PASSED"
        and (bool(q_ok["strategy_fork_required"]) == expected_live_fork)
        and (q_synth_fork["strategy_fork_required"] is True)
        and (int(q_ok["active_families_count"]) == expected_active)  # type: ignore[arg-type]
        and (bool(q_ok["all_registered_families_retired"]) == expected_all_retired)
        and q_ret["verdict"] == "Q1_PAPER_GATE_BLOCKED"
        and q_alpha["verdict"] == "Q1_PAPER_GATE_BLOCKED"
        and q_ck["verdict"] == "Q1_PAPER_GATE_BLOCKED"
        and q_dom["verdict"] == "Q1_PAPER_GATE_BLOCKED"
        and q_red["verdict"] == "Q1_PAPER_GATE_BLOCKED"
        and q_novel["verdict"] == "Q1_PAPER_GATE_PASSED"
        and a_ok["verdict"] == "Q1_AUDIT_CANDIDATE"
        and a_miss["verdict"] == "Q1_AUDIT_INVALID"
        and a_kill["verdict"] == "Q1_AUDIT_KILLED"
    )
    print(json.dumps({
        "self_test_passed": ok,
        "q1_paper_gate_ok": q_ok["verdict"],
        "live_strategy_fork_required": bool(q_ok["strategy_fork_required"]),
        "synthetic_fork_triggered": bool(q_synth_fork["strategy_fork_required"]),
        "active_families_count": int(q_ok["active_families_count"]),  # type: ignore[arg-type]
        "all_registered_families_retired": bool(q_ok["all_registered_families_retired"]),
        "q1_retired_blocked": q_ret["verdict"],
        "q1_alpha_blocked": q_alpha["verdict"],
        "q1_ck_blocked": q_ck["verdict"],
        "q1_domain_blocked": q_dom["verdict"],
        "q1_zero_bit_redundant_blocked": q_red["verdict"],
        "q1_novel_handle_passed": q_novel["verdict"],
        "q1_audit_ok": a_ok["verdict"],
        "q1_audit_missing_regime": a_miss["verdict"],
        "q1_audit_killed": a_kill["verdict"],
    }, indent=2))
    return 0 if ok else 1


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Gate checker for Wall 3 disjoint-set and Q1 audits.")
    parser.add_argument("--mode", choices=("stage3", "q1-paper-gate", "q1-audit"), default="stage3")
    parser.add_argument("--self-test", action="store_true", help="Run built-in self-test cases.")
    parser.add_argument("--input", type=str, default="", help="Path to audit JSON payload.")
    parser.add_argument("--spec", type=str, default="", help="Path to Q1 paper-gate candidate JSON.")
    parser.add_argument("--ledger", type=str, default="", help="Optional path to Q1 family ledger JSON.")
    parser.add_argument(
        "--require-handle-check",
        action="store_true",
        help="Require candidate_handles in q1-paper-gate spec and enforce 0-bit redundancy alarm.",
    )
    args = parser.parse_args(argv)
    if args.self_test:
        return _run_self_test()
    if args.mode == "q1-paper-gate":
        if not args.spec:
            parser.error("--mode q1-paper-gate requires --spec <candidate.json>.")
        spec_obj = json.loads(pathlib.Path(args.spec).read_text(encoding="utf-8"))
        led_obj = load_q1_family_ledger(pathlib.Path(args.ledger) if args.ledger else None)
        result = evaluate_q1_paper_gate(spec_obj, led_obj, require_handle_check=args.require_handle_check)
        print(json.dumps(result, indent=2))
        return 0 if bool(result["passed"]) else 1
    if not args.input:
        parser.error("Specify either --self-test or --input <file.json>.")
    raw = json.loads(pathlib.Path(args.input).read_text(encoding="utf-8"))
    if args.mode == "q1-audit":
        result = evaluate_q1_empirical_audit(raw)
        print(json.dumps(result, indent=2))
        return 0 if bool(result["passed_soundness"]) else 1
    result = evaluate_disjoint_set_gate(raw)
    print(json.dumps(result, indent=2))
    return 0 if bool(result["passed_soundness"]) else 1


if __name__ == "__main__":
    sys.exit(main())

# APAF Bioinformatics | audit_disjoint_set_gate.py | Approved | 2026-12-26
