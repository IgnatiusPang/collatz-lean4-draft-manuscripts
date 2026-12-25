---
name: collatz-plan-notes-routing
description: >-
  Mandatory project-specific routing rule for collatz-lean4-draft-manuscripts: always write
  research, formalisation, and implementation plan documents (and paired closing reports) to
  /Users/ignatiuspang/Workings/2026/collatz_lean/notes/ unless the user explicitly states
  another destination or requests inline-only output.
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-12-25 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "1.0.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Default Plan Destination (`collatz-plan-notes-routing`)

Always save Collatz research, discovery, refactoring, and Lean 4 formalisation plans inside `/Users/ignatiuspang/Workings/2026/collatz_lean/notes/` unless the user explicitly specifies otherwise.

## 1. Default Destination & Explicit Override

- **Canonical directory:** `/Users/ignatiuspang/Workings/2026/collatz_lean/notes/`
- **Applies to:** All plan documents (`*_PLAN_*.md`) and their paired closing reports (`*_REPORT_*.md`).
- **Explicit override:** If the user explicitly names another directory/file path or asks for an inline-only plan with no file output, follow the user's explicit instruction for that request only.

## 2. Plan-Mode vs. Execution Timing

- **When write tools are available:** Write the plan file directly to `/Users/ignatiuspang/Workings/2026/collatz_lean/notes/` before beginning implementation.
- **When read-only plan mode blocks file writes:** State the exact target path in `/Users/ignatiuspang/Workings/2026/collatz_lean/notes/` and place saving (and auditing) that plan file as Step 1 of the execution handoff so it is always written immediately once execution starts.

## 3. File Naming Conventions

- **Milestone plans:** `POST_<prev_id>_<WALL_OR_TRACK>_<SLUG>_<next_id>_PLAN_<YYYYMMDD>.md` (for example, `POST_666_WALL3_GEOMETRIC_KERNEL_AND_THERMODYNAMIC_FREE_ENERGY_667_PLAN_20261225.md`).
- **General topic plans:** `<TOPIC>_PLAN_<YYYYMMDD>.md`.
- **Paired closing reports:** Match the plan stem, replacing `_PLAN_` with `_REPORT_`, e.g. `POST_<prev_id>_<WALL_OR_TRACK>_<SLUG>_<next_id>_REPORT_<YYYYMMDD>.md`.

## 4. Formatting & Audit Gate

Every plan and report written to `/Users/ignatiuspang/Workings/2026/collatz_lean/notes/` must satisfy:

1. British spelling throughout prose, headings, and captions (preserving exact code and API identifiers).
2. Zero em dashes (`U+2014`) and zero prose `---`.
3. Standard KaTeX primitives only (no custom `\newcommand` macros).
4. Explicit honest closure status (`collatz_conjecture_closed = false`).
5. APAF watermark footer on the final line: `<!-- APAF Bioinformatics | <filename> | Approved | <YYYY-MM-DD> -->`.
6. Pass the manuscript audit before handoff or completion:
   ```bash
   PYTHONPATH=/Users/ignatiuspang/Workings/2026/proof-falsification-lab/src python3 -m proof_lab audit-manuscript --files <path>
   ```

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-12-25 -->
