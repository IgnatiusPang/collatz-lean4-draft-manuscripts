"""Standalone zero-loop 5-Foil gate checker for Wall 3 disjoint-set audit JSON payloads."""

from __future__ import annotations

import argparse
import json
import pathlib
import sys
from typing import Dict, List, Optional, Sequence, Tuple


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


def _run_self_test() -> int:
    good_stage3 = {
        "all_pairwise_disjoint": True,
        "max_plancherel_defect": 1e-15,
        "stage1_kirchhoff_ok": True,
        "stage3_separates_pos_from_foils": True,
        "collatz_conjecture_closed": False,
        "cut_over_random_by_map": {
            "3x+1": 1.35,
            "3x-1": 1.00,
            "3x+5": 1.02,
            "3x+13": 0.99,
            "Foil3_c9": 0.95,
            "5x+1": 1.01,
        },
        "cordoba_over_random_by_map": {
            "3x+1": 1.00,
            "3x-1": 1.00,
            "3x+5": 1.00,
            "3x+13": 1.00,
            "Foil3_c9": 1.00,
            "5x+1": 1.00,
        },
    }
    killed_stage3 = dict(good_stage3)
    killed_stage3["stage3_separates_pos_from_foils"] = False
    killed_stage3["cut_over_random_by_map"] = {
        "3x+1": 1.02,
        "3x-1": 1.01,
        "3x+5": 1.03,
        "3x+13": 1.00,
        "Foil3_c9": 0.98,
        "5x+1": 1.02,
    }
    bad_defect = dict(good_stage3)
    bad_defect["max_plancherel_defect"] = 0.05

    r1 = evaluate_disjoint_set_gate(good_stage3)
    r2 = evaluate_disjoint_set_gate(killed_stage3)
    r3 = evaluate_disjoint_set_gate(bad_defect)
    ok = (
        r1["verdict"] == "STAGE3_CANDIDATE"
        and r2["verdict"] == "STAGE1_ONLY_NO_STAGE3_SEP"
        and r3["verdict"] == "GATE_FAILED"
    )
    print(json.dumps({"self_test_passed": ok, "good": r1, "killed": r2, "bad_defect": r3}, indent=2))
    return 0 if ok else 1


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="5-Foil gate checker for disjoint-set audit JSON.")
    parser.add_argument("--self-test", action="store_true", help="Run built-in self-test cases.")
    parser.add_argument("--input", type=str, default="", help="Path to disjoint-set-audit JSON output.")
    args = parser.parse_args(argv)
    if args.self_test:
        return _run_self_test()
    if not args.input:
        parser.error("Specify either --self-test or --input <file.json>.")
    raw = json.loads(pathlib.Path(args.input).read_text(encoding="utf-8"))
    result = evaluate_disjoint_set_gate(raw)
    print(json.dumps(result, indent=2))
    return 0 if bool(result["passed_soundness"]) else 1


if __name__ == "__main__":
    sys.exit(main())

# APAF Bioinformatics | audit_disjoint_set_gate.py | Approved | 2026-12-23
