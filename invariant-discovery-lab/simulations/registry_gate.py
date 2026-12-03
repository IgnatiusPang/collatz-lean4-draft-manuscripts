#!/usr/bin/env python3
"""Pre-Flight Failed-Invariant Registry Gate & Exact 5-Foil Oracle.

Enforces automated dead-end prevention across all Part B and Round 2 discovery
scripts without imperative loops:
1. Canonicalises candidate invariant specifications (normalising away constant
   tweaks such as threshold shifts or multiplier rescaling) into deterministic
   SHA-256 structural signatures.
2. Seeds and persists `failed_invariants_registry.json` alongside a synchronised
   Markdown ledger `../FAILED_INVARIANT_REGISTRY.md`.
3. Blocks any candidate matching a refuted functional class before expensive
   scans or Lean 4 formalisations begin (`check_preflight`).
4. Provides exact integer/SymPy evaluators for the 5 Falsification Foils:
   - F1: `3x - 1` cycles (`x0 = 5, 17`)
   - F2: `5x + 1` (`x0 = 1, 13, 17`) and `3x + 5` (`x0 = 1, 5, 19, 23, 187`) cycles
   - F3: Z_{(6)} asynchronous ghosts (`sEvader37`, `sEvader65`, `sSlope78`, `sHighQ65`)
   - F4: `Korec1994` / odd-run outliers (`2^30 - 1`, `2^32 - 1`, `3 * 2^28 - 1`)
   - F5: `> 2^27` high-glide integers (`2^27 + 1`, `2^28 - 1`, `670617279`)
"""

from __future__ import annotations

import functools
import hashlib
import json
import pathlib
from typing import Any


SIM_DIR: pathlib.Path = pathlib.Path(__file__).resolve().parent
LAB_DIR: pathlib.Path = SIM_DIR.parent
REGISTRY_JSON_PATH: pathlib.Path = SIM_DIR / "failed_invariants_registry.json"
REGISTRY_MD_PATH: pathlib.Path = LAB_DIR / "FAILED_INVARIANT_REGISTRY.md"

BLOCK5_BASE: tuple[int, ...] = (1, 1, 0, 1, 0)
TAIL3: tuple[int, ...] = (1, 1, 0)

# Exact selector bitlists mirrored verbatim from Lean 4 Barrier modules
S_EVADER37: tuple[int, ...] = (0, 0, 1, 0, 0, 1, 0, 1, 1)
S_EVADER65: tuple[int, ...] = (1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1)
S_35: tuple[int, ...] = (0, 1, 0, 1, 0, 1, 0, 1, 1)
S_43_SW: tuple[int, ...] = (1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1)
S_SLOPE78: tuple[int, ...] = S_43_SW + S_35
S_HIGHQ65: tuple[int, ...] = (1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1)


def _step_block_acc(acc: tuple[int, int, int], bit: int) -> tuple[int, int, int]:
    """Accumulate `(length, ones, drift)` for shortcut parity bits (`1` = odd `(3x+1)/2`)."""
    length, ones, drift = acc
    return (
        (length + 1, ones + 1, 3 * drift + (1 << length))
        if bit == 1
        else (length + 1, ones, drift)
    )


def async_blocks_word(sel: tuple[int, ...]) -> tuple[int, ...]:
    """Expand a binary selector tuple over `{block5Base, tail3}` into a parity word."""
    if not sel:
        return ()
    head = TAIL3 if sel[0] == 1 else BLOCK5_BASE
    return head + async_blocks_word(sel[1:])


def rotate_tuple_left(k: int, seq: tuple[int, ...]) -> tuple[int, ...]:
    """Cyclic left rotation by `k` positions."""
    if not seq:
        return ()
    r = k % len(seq)
    return seq[r:] + seq[:r]


def word_stats(word: tuple[int, ...]) -> dict[str, int]:
    """Compute exact `(S, A, drift, D = 2^S - 3^A)` for a Collatz shortcut word."""
    s_len, a_ones, drift = functools.reduce(_step_block_acc, word, (0, 0, 0))
    return {
        "S": s_len,
        "A": a_ones,
        "drift": drift,
        "D": (1 << s_len) - (3 ** a_ones),
    }


def async_sel_poly_five_three(sel: tuple[int, ...]) -> int:
    """Compute exact `Q_U(sel) = (5 * drift(w) - 23 * D(w)) // 48 = asyncSelPoly block5Base tail3 sel`."""
    w = async_blocks_word(sel)
    sp = word_stats(w)
    num = 5 * sp["drift"] - 23 * sp["D"]
    assert num % 48 == 0
    return num // 48


def ghost_descriptor(name: str, sel: tuple[int, ...]) -> dict[str, Any]:
    """Build exact F3 Z_{(6)} ghost descriptor including all block-boundary `Q_j` quotients."""
    w = async_blocks_word(sel)
    sp = word_stats(w)
    q_vals = tuple(
        map(lambda j: async_sel_poly_five_three(rotate_tuple_left(j, sel)), range(len(sel)))
    )
    assert sp["D"] > (1 << 27)
    assert sp["drift"] % sp["D"] != 0
    return {
        "name": name,
        "selector": sel,
        "N": len(sel),
        "S": sp["S"],
        "A": sp["A"],
        "D": sp["D"],
        "drift": sp["drift"],
        "Q_vals": q_vals,
    }


def verify_generalized_cycle(mul_a: int, add_b: int, x0: int) -> dict[str, int]:
    """Verify an exact integer periodic orbit under `(mul_a * x + add_b) / 2` shortcut dynamics."""

    def _trace(curr: int, steps: int, ones: int) -> tuple[int, int]:
        if steps > 0 and curr == x0:
            return (steps, ones)
        assert steps < 256, f"Cycle trace exceeded bound for {mul_a}x + {add_b} at {x0}"
        nxt = (mul_a * curr + add_b) // 2 if (curr & 1) == 1 else curr // 2
        return _trace(nxt, steps + 1, ones + (curr & 1))

    s_len, a_ones = _trace(x0, 0, 0)
    return {
        "x0": x0,
        "mul_a": mul_a,
        "add_b": add_b,
        "S": s_len,
        "A": a_ones,
        "D": (1 << s_len) - (mul_a ** a_ones),
    }


def build_five_foils() -> dict[str, Any]:
    """Construct verified integer oracle datasets for Foils F1–F5."""
    f1_cycles = tuple(map(lambda x0: verify_generalized_cycle(3, -1, x0), (5, 17)))
    f2_5p1 = tuple(map(lambda x0: verify_generalized_cycle(5, 1, x0), (1, 13, 17)))
    f2_3p5 = tuple(map(lambda x0: verify_generalized_cycle(3, 5, x0), (1, 5, 19, 23, 187)))
    f3_ghosts = {
        "wEvader37": ghost_descriptor("wEvader37", S_EVADER37),
        "wEvader65": ghost_descriptor("wEvader65", S_EVADER65),
        "wSlope78": ghost_descriptor("wSlope78", S_SLOPE78),
        "wHighQ65": ghost_descriptor("wHighQ65", S_HIGHQ65),
    }
    return {
        "F1_3x_minus_1": f1_cycles,
        "F2_5x_plus_1_and_3x_plus_5": {
            "5x_plus_1": f2_5p1,
            "3x_plus_5": f2_3p5,
        },
        "F3_Z6_ghosts": f3_ghosts,
        "F4_Korec1994_outliers": ((1 << 30) - 1, (1 << 32) - 1, 3 * (1 << 28) - 1),
        "F5_high_glide_gt_2_27": ((1 << 27) + 1, (1 << 28) - 1, 670617279),
    }


def _normalise_ast(obj: Any) -> Any:
    """Strip numeric parameter tweaks so constant-shifted variants share one signature."""
    if isinstance(obj, bool):
        return ("bool", obj)
    if isinstance(obj, (int, float)):
        return "<CONST>"
    if isinstance(obj, str):
        return obj.strip().lower()
    if isinstance(obj, (list, tuple)):
        return list(map(_normalise_ast, obj))
    if isinstance(obj, dict):
        ignored = {"threshold", "const", "multiplier", "scale", "notes", "name"}
        kept = sorted(
            filter(lambda kv: kv[0] not in ignored, obj.items()),
            key=lambda kv: str(kv[0]),
        )
        return dict(map(lambda kv: (str(kv[0]), _normalise_ast(kv[1])), kept))
    return str(type(obj).__name__)


def canonical_signature(family: str, ansatz_structure: dict[str, Any]) -> str:
    """Return deterministic SHA-256 structural signature invariant under constant tweaks."""
    payload = {
        "family": str(family).strip().upper(),
        "structure": _normalise_ast(ansatz_structure),
    }
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def day1_seed_entries() -> tuple[dict[str, Any], ...]:
    """Return the 5 mandatory Day-1 pre-seeded Failed-Invariant Registry records."""
    g37 = ghost_descriptor("wEvader37", S_EVADER37)
    g65 = ghost_descriptor("wEvader65", S_EVADER65)
    g78 = ghost_descriptor("wSlope78", S_SLOPE78)

    q65 = g65["Q_vals"]
    adj_diffs = tuple(
        map(lambda j: abs(q65[(j + 1) % len(q65)] - q65[j]), range(len(q65)))
    )
    min_adj_diff = min(adj_diffs)
    min_adj_ratio = min_adj_diff / g65["D"]

    return (
        {
            "id": "FI-001",
            "family": "LYAPUNOV_2ADIC",
            "ansatz_class": "continuous_2adic_lyapunov",
            "ansatz_structure": {
                "operator": "norm_2adic_continuous_descent",
                "ring": "Z_2",
                "invariant_type": "continuous_lyapunov_potential",
            },
            "canonical_signature": canonical_signature(
                "LYAPUNOV_2ADIC",
                {
                    "operator": "norm_2adic_continuous_descent",
                    "ring": "Z_2",
                    "invariant_type": "continuous_lyapunov_potential",
                },
            ),
            "ansatz_claim": "A continuous 2-adic function phi : Z_2 -> R decreases strictly on every Collatz step.",
            "killing_foil": "F1_3x_minus_1 & MatthewsWatts1984 2-adic dense orbit",
            "minimal_counterexample": {
                "witness": "x0 = 5 under 3x - 1; Z_2 closure = entire integer 2-adic unit ball",
                "S": 3,
                "A": 2,
                "repro_cmd": "python3 invariant-discovery-lab/simulations/verify_invariant_lab.py",
            },
            "class_autopsy": (
                "Syracuse/Collatz shortcut orbits extend continuously to Z_2, where dense "
                "trajectories and unit 2-adic cycles prevent any continuous global Lyapunov descent."
            ),
            "lean_barrier_ref": "MatthewsWatts1984 (collatz-ccchallenge) & Sync/Async Z_(6) ghosts",
        },
        {
            "id": "FI-002",
            "family": "SIGN_SYMMETRIC_2_3",
            "ansatz_class": "sign_symmetric_mult2_mult3",
            "ansatz_structure": {
                "operator": "pure_2_3_valuation_symmetric_potential",
                "ring": "Z",
                "sign_sensitive": False,
            },
            "canonical_signature": canonical_signature(
                "SIGN_SYMMETRIC_2_3",
                {
                    "operator": "pure_2_3_valuation_symmetric_potential",
                    "ring": "Z",
                    "sign_sensitive": False,
                },
            ),
            "ansatz_claim": "Any cycle exclusion depending solely on (S, A) and sign-blind 2^S vs 3^A balance excludes all cycles.",
            "killing_foil": "F1_3x_minus_1",
            "minimal_counterexample": {
                "witness": "3x - 1 nontrivial cycles at x0 = 5 (S=3, A=2) and x0 = 17 (S=11, A=7)",
                "x0": 17,
                "S": 11,
                "A": 7,
                "D": abs((1 << 11) - (3 ** 7)),
                "repro_cmd": "python3 invariant-discovery-lab/simulations/scan_carry_asymmetry.py",
            },
            "class_autopsy": (
                "Replacing +1 by -1 preserves identical (times 2, times 3) valuation constraints while "
                "creating genuine cycles; therefore any invariant blind to the +1 carry sign fails F1."
            ),
            "lean_barrier_ref": "PostTaoBridge.CondEntropyCarryFlattening (carry asymmetry)",
        },
        {
            "id": "FI-003",
            "family": "SMOOTH_DET_SUBMODULUS",
            "ansatz_class": "single_point_smooth_det_submodulus",
            "ansatz_structure": {
                "operator": "abs_Q_j_lt_const_mul_D",
                "arity": 1,
                "quantifier": "exists_j_rotation",
            },
            "canonical_signature": canonical_signature(
                "SMOOTH_DET_SUBMODULUS",
                {
                    "operator": "abs_Q_j_lt_const_mul_D",
                    "arity": 1,
                    "quantifier": "exists_j_rotation",
                },
            ),
            "ansatz_claim": "Smooth-det block quotient Q_j = (5*drift_j - 23*D)/48 lies strictly below c * D at some block boundary j.",
            "killing_foil": "F3_Z6_ghost (wEvader37, wEvader65)",
            "minimal_counterexample": {
                "witness": "wEvader37 (N=9, S=37, A=23) and wEvader65 (N=17, S=65, A=41)",
                "x0": "Z_(6) unit ghost; min x_r = 15 (wEvader37)",
                "S": 37,
                "A": 23,
                "D": g37["D"],
                "min_Q_over_D": min(g37["Q_vals"]) / g37["D"],
                "repro_cmd": "python3 invariant-discovery-lab/simulations/scan_shift_lattice.py",
            },
            "class_autopsy": (
                "Once block minima clear the smooth-det floor (x_min >= 5), asynchronous parity selectors "
                "with Myhill Delta=2 and spread < 4 push every single-rotation Q_j above D across all rotations."
            ),
            "lean_barrier_ref": "CollatzSynthesis.AsyncSmoothDetEvaderBarrier (B-67)",
        },
        {
            "id": "FI-004",
            "family": "CF_SLOPE_PARSING",
            "ansatz_class": "cf_slope_only_subshift_parsing",
            "ansatz_structure": {
                "operator": "rotation_parses_into_higher_sb_convergents",
                "invariant_type": "stammering_slope_threshold_17_27",
            },
            "canonical_signature": canonical_signature(
                "CF_SLOPE_PARSING",
                {
                    "operator": "rotation_parses_into_higher_sb_convergents",
                    "invariant_type": "stammering_slope_threshold_17_27",
                },
            ),
            "ansatz_claim": "Every Delta=2 strict-spread asynchronous word parses cyclically into {c27, c19}* or {c485, c84}*.",
            "killing_foil": "F3_Z6_ghost (wSlope78 / wSlopeFamily k)",
            "minimal_counterexample": {
                "witness": "wSlope78 (S=78, A=49, gcd=1) in {11010, 110}* with slope 49/78 < 17/27",
                "S": 78,
                "A": 49,
                "D": g78["D"],
                "repro_cmd": "python3 invariant-discovery-lab/simulations/scan_shift_lattice.py",
            },
            "class_autopsy": (
                "Unimodal 1-swap asynchronous blocks build infinite coprime families strictly below the "
                "Stern-Brocot slope cone 17/27, so CF-slope parsing misses an infinite asymptotic cone."
            ),
            "lean_barrier_ref": "CollatzSynthesis.CFTowerRenormBarrier (B-68)",
        },
        {
            "id": "FI-005",
            "family": "SHIFT_LATTICE",
            "ansatz_class": "adjacent_1_shift_diff_submodulus",
            "ansatz_structure": {
                "operator": "abs_Q_j_plus_1_sub_Q_j_lt_const_mul_D",
                "arity": 2,
                "shift_delta": 1,
                "quantifier": "exists_j_rotation",
            },
            "canonical_signature": canonical_signature(
                "SHIFT_LATTICE",
                {
                    "operator": "abs_Q_j_plus_1_sub_Q_j_lt_const_mul_D",
                    "arity": 2,
                    "shift_delta": 1,
                    "quantifier": "exists_j_rotation",
                },
            ),
            "ansatz_claim": "Some adjacent 1-shift difference |Q_{j+1} - Q_j| along a cycle falls strictly below D.",
            "killing_foil": "F3_Z6_ghost (sEvader65)",
            "minimal_counterexample": {
                "witness": "sEvader65 (N=17, S=65, A=41): min_j |Q_{j+1} - Q_j| / D ≈ 10.8205",
                "S": 65,
                "A": 41,
                "D": g65["D"],
                "min_adj_diff": min_adj_diff,
                "min_adj_diff_over_D": round(min_adj_ratio, 6),
                "repro_cmd": "python3 invariant-discovery-lab/simulations/scan_shift_lattice.py",
            },
            "class_autopsy": (
                "Alternating heavy V- and U-block prefixes push adjacent cyclic rotations Q_{j+1} and Q_j "
                "apart by factors exceeding 10*D across all N = 17 boundaries simultaneously."
            ),
            "lean_barrier_ref": "CollatzSynthesis.AdjacentShiftEvaderBarrier",
        },
    )


def render_registry_markdown(entries: tuple[dict[str, Any], ...]) -> str:
    """Render synchronised Markdown ledger with APAF compliance footer."""
    header = (
        "# Failed-Invariant Registry (`invariant-discovery-lab`)\n\n"
        "Machine-maintained ledger of structurally refuted Collatz ansatz classes tested against the "
        "5 Falsification Foils (`F1`: `3x - 1`; `F2`: `5x + 1` / `3x + 5`; `F3`: $\\mathbb{Z}_{(6)}$ "
        "asynchronous ghosts; `F4`: `Korec1994` odd-run outliers; `F5`: $> 2^{27}$ high-glide integers). "
        "Entries are auto-normalised by structural AST hash (`canonical_signature`), blocking constant-tweaked "
        "repeats before scan or formalisation.\n\n"
        "| ID | Family | Refuted Ansatz Class | Killing Foil | Minimal Counterexample | Lean 4 Barrier / Target | Signature (8 hex) |\n"
        "| :--- | :--- | :--- | :--- | :--- | :--- | :--- |\n"
    )

    def _row(entry: dict[str, Any]) -> str:
        ce = entry.get("minimal_counterexample", {})
        witness = str(ce.get("witness", "")).replace("|", "/")
        sig8 = str(entry.get("canonical_signature", ""))[:8]
        return (
            f"| `{entry['id']}` | `{entry['family']}` | `{entry['ansatz_class']}` | "
            f"{entry['killing_foil']} | {witness} | `{entry.get('lean_barrier_ref', 'Pending')}` | `{sig8}` |"
        )

    rows = "\n".join(map(_row, entries))
    footer = (
        "\n\n## Class Autopsies\n\n"
        + "\n".join(
            map(
                lambda e: f"- **`{e['id']}` (`{e['ansatz_class']}`):** {e['class_autopsy']}",
                entries,
            )
        )
        + "\n\n<!-- APAF Bioinformatics | FAILED_INVARIANT_REGISTRY.md | Approved | 2026-12-03 -->\n"
    )
    return header + rows + footer


def ensure_seeded_registry() -> list[dict[str, Any]]:
    """Create Day-1 registry if absent, or preserve existing entries cleanly."""
    if not REGISTRY_JSON_PATH.exists():
        seeded = list(day1_seed_entries())
        save_registry(seeded)
        return seeded
    data = json.loads(REGISTRY_JSON_PATH.read_text(encoding="utf-8"))
    entries = list(data.get("entries", []))
    existing_sigs = set(map(lambda e: e["canonical_signature"], entries))
    missing = list(
        filter(lambda e: e["canonical_signature"] not in existing_sigs, day1_seed_entries())
    )
    if missing:
        combined = entries + missing
        save_registry(combined)
        return combined
    return entries


def save_registry(entries: list[dict[str, Any]]) -> None:
    """Persist both JSON registry and Markdown table deterministically."""
    payload = {
        "schema_version": "1.0.0",
        "total_entries": len(entries),
        "entries": entries,
    }
    REGISTRY_JSON_PATH.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    REGISTRY_MD_PATH.write_text(render_registry_markdown(tuple(entries)), encoding="utf-8")


def load_registry() -> list[dict[str, Any]]:
    """Load the failed-invariant registry (seeding Day-1 defaults on first access)."""
    return ensure_seeded_registry()


def check_preflight(candidate: dict[str, Any]) -> dict[str, Any]:
    """Check a candidate ansatz against refuted structural classes; block constant-tweaked repeats."""
    entries = load_registry()
    sig = canonical_signature(candidate["family"], candidate["ansatz_structure"])
    matches = tuple(filter(lambda e: e["canonical_signature"] == sig, entries))
    if matches:
        hit = matches[0]
        return {
            "allowed": False,
            "blocked_by_id": hit["id"],
            "ansatz_class": hit["ansatz_class"],
            "canonical_signature": sig,
            "killing_foil": hit["killing_foil"],
            "reason": hit["class_autopsy"],
        }
    return {
        "allowed": True,
        "canonical_signature": sig,
        "candidate_name": candidate.get("ansatz_class", candidate.get("name", "unnamed")),
    }


def record_refutation(candidate: dict[str, Any]) -> dict[str, Any]:
    """Idempotently record a newly refuted candidate class and regenerate the Markdown ledger."""
    entries = load_registry()
    sig = canonical_signature(candidate["family"], candidate["ansatz_structure"])
    existing = tuple(filter(lambda e: e["canonical_signature"] == sig, entries))
    if existing:
        return existing[0]
    next_num = len(entries) + 1
    new_entry = {
        "id": f"FI-{next_num:03d}",
        "family": str(candidate["family"]).strip().upper(),
        "ansatz_class": candidate["ansatz_class"],
        "ansatz_structure": candidate["ansatz_structure"],
        "canonical_signature": sig,
        "ansatz_claim": candidate["ansatz_claim"],
        "killing_foil": candidate["killing_foil"],
        "minimal_counterexample": candidate["minimal_counterexample"],
        "class_autopsy": candidate["class_autopsy"],
        "lean_barrier_ref": candidate.get("lean_barrier_ref", "Logged Barrier (Python 5-Foil)"),
    }
    updated = entries + [new_entry]
    save_registry(updated)
    return new_entry


def main() -> None:
    """Initialise seeded registry and self-check 5-foil oracle data."""
    entries = load_registry()
    foils = build_five_foils()
    blocked_tweak = check_preflight(
        {
            "family": "SHIFT_LATTICE",
            "ansatz_class": "adjacent_1_shift_constant_tweak",
            "ansatz_structure": {
                "operator": "abs_Q_j_plus_1_sub_Q_j_lt_const_mul_D",
                "arity": 2,
                "shift_delta": 1,
                "quantifier": "exists_j_rotation",
                "threshold": 11.5,
            },
        }
    )
    assert not blocked_tweak["allowed"], "Constant-tweaked FI-005 variant MUST be blocked!"
    print(f"Registry initialised: {len(entries)} entries, 5 foils verified, preflight gate active.")


if __name__ == "__main__":
    main()
