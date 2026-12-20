# Workspace Rules (`collatz-lean4-draft-manuscripts`)

## 1. KaTeX & Markdown Math Hygiene
- **Never use custom LaTeX preamble `\newcommand` macros inside `$...$` or `$$...$$` math spans** in chat responses, Markdown files (`.md`), or artefacts. Always expand macros to standard KaTeX / LaTeX primitives:
  - Use `\mathcal{C}`, `\mathcal{D}`, `\det_{\mathrm{stam}}`, `\mathbb{N}`, `\mathbb{Z}`, `\mathbb{Q}`, and `\mathbb{R}` directly.

## 2. Lean 4 Build, Modularity (`< 1,000` Lines), & Verification Sync Discipline
- **Mandatory Lean 4 Skills:** Before writing, editing, or refactoring any `.lean` module, read and enforce global skills `lean4_formalization`, `lean4_refactoring`, `lean4_theorem_prover`, and `lean_proof_auditor`.
- **Modularity & File-Size Ceiling (`< 1,000` lines):** Target `250-750` lines per `.lean` file (`< 1,000`-line hard cap; split before adding to files `>= 800` lines). Never duplicate `private` helper lemmas across files; promote shared helpers cleanly into foundational modules, isolate `*Cert.lean` data from proof logic, and extract opaque-parameter sub-lemmas instead of raising `maxHeartbeats`. Run `~/.gemini/config/skills/lean4_refactoring/scripts/scan_lean4_refactor_needs.py` before and after major Lean 4 refactors.
- Run plain `lake build` inside `stern-brocot-delta2-cycles/lean4/` (builds `defaultTargets = ["KernelVerification"]`; do not pass library names such as `CollatzLean`).
- Keep zero `sorryAx` and zero `Lean.ofReduceBool` (`native_decide`) across all formalisations.
- Keep `lean4/KernelVerification.lean`, `simulations/verify_lean4_kernel.py`, and `lean4/MANIFEST.md` synchronised whenever theorem declarations change.

## 3. Anti-Treadmill Structural Gate (`collatz-anti-treadmill`)
- Before proposing, planning, or formalising any new Collatz theorem or discovery track, read and enforce [`.agents/skills/collatz-anti-treadmill/SKILL.md`](.agents/skills/collatz-anti-treadmill/SKILL.md): reject incremental finite-`m` Hercher bumps, `+k`-bit sieve extensions, and bounded-`S` `decide` tables in favour of universal (`m \to \infty`, `\forall S`, `\forall n`, `\forall p`) structural theorems and sharp barriers.
- Screen candidate invariants through `../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve` (`query-profile` and `check <batch.json> --record`) per `collatz-anti-treadmill` Section 4 so certified failures persist in [`AGENT_FAILED_INVARIANT_LEDGER.md`](../collatz-lean4-draft-hidden/invariant-discovery-lab/AGENT_FAILED_INVARIANT_LEDGER.md).
- Before any Wall 1 Python probe or Lean 4 exploration, read and enforce [`.agents/skills/collatz-wall1-lab/SKILL.md`](.agents/skills/collatz-wall1-lab/SKILL.md) (extending `wall1_lab/` rather than creating throwaway probe scripts, passing the 5-Foil Gate, and syncing the capability registry).
- When designing new post-`#598` mathematical attacks on the aperiodic core (`3 z_L^{+1}(w) > C_9 (L + 1)^{10}` on `C_L^{aper}`) to break the `0.475 L` Parseval ceiling, `#595`'s top-`3.63%` off-backbone Mellin halo wall (beyond the `96.69%` unsigned `g_4 = 0` CS ceiling), or `DE-0247`/`DE-0254`'s `h_min = 2` Regime-B linear-arity ordered `{2, 3}`-unit barrier, read and enforce [`.agents/skills/collatz-barrier-breaking-math/SKILL.md`](.agents/skills/collatz-barrier-breaking-math/SKILL.md) (updated `+epsilon` Baby Problems `A`--`C` and `scripts/check_baby_problem_gate.py`).
- **Last-Cliff-Face Strategic Direction & Base-Rate Calibration:** Closing the remaining post-`#598` cliff face still requires a major new mathematical idea: specifically, a mechanism that gets cancellation across linearly many (`~0.24 L`) short carry-coupled steps (`h_min = 2`) or signed phase cancellation across composite `a * 3^v` rays. Nobody in mathematics has found such a mechanism yet, so the prior probability of closing the entire Collatz conjecture remains low unless an unexpected exact algebraic cancellation is uncovered; focus experimental work on hunting for exact algebraic cancellations and never overclaim high percentage clearances (`96.37%`) as near-closure.

## 4. Mandatory Git Push & Zenodo Sync Gate (`zenodo-git-push-sync`)
- Every `git push` to `origin` MUST synchronise Zenodo under permanent Concept DOI `10.5281/zenodo.24750297` (Concept RecID `24750297`) by following [`.agents/skills/zenodo-git-push-sync/SKILL.md`](.agents/skills/zenodo-git-push-sync/SKILL.md):
  1. **Milestone cadence:** Cut Zenodo versions at meaningful, fully kernel-audited campaign milestones rather than tiny tweaks, keeping the permanent DOI version history clean and easy to follow.
  2. **Sober scientific titles:** Lead `.zenodo.json`, `CITATION.cff`, and release titles/notes with exact, sober unconditional theorem names (for example, closed-form Christoffel congruences and perturbed Sturmian `{2, 3}`-unit reductions, `$p$-adic` two-logarithm prime growth, or linear-stopping-time quasi-polylogarithmic natural density `1`), signalling rigour to number theorists and the Lean Zulip community.
  3. Bump `CITATION.cff` and `.zenodo.json` (`python3 scripts/zenodo_deposit.py --bump patch`, or `minor` for new modules/tracks) before committing, keeping `doi: "10.5281/zenodo.24750297"`.
  4. Stage explicit file paths (never `git add .` / `-A` over unrelated work) and commit cleanly.
  5. Run `python3 scripts/zenodo_deposit.py --sync-push` (tags `vX.Y.Z`, pushes `origin main vX.Y.Z`, archives strictly from committed Git history, and publishes a new Version DOI on Zenodo).

<!-- APAF Bioinformatics | GEMINI.md | Approved | 2026-12-18 -->
