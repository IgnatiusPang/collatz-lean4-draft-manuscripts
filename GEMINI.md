# Workspace Rules (`collatz-lean4-draft-manuscripts`)

## 1. KaTeX & Markdown Math Hygiene
- **Never use custom LaTeX preamble `\newcommand` macros inside `$...$` or `$$...$$` math spans** in chat responses, Markdown files (`.md`), or artefacts. Always expand macros to standard KaTeX / LaTeX primitives:
  - Use `\mathcal{C}`, `\mathcal{D}`, `\det_{\mathrm{stam}}`, `\mathbb{N}`, `\mathbb{Z}`, `\mathbb{Q}`, and `\mathbb{R}` directly.

## 2. Lean 4 Build & Verification Sync Discipline
- Run plain `lake build` inside `stern-brocot-delta2-cycles/lean4/` (builds `defaultTargets = ["KernelVerification"]`; do not pass library names such as `CollatzLean`).
- Keep zero `sorryAx` and zero `Lean.ofReduceBool` (`native_decide`) across all formalisations.
- Keep `lean4/KernelVerification.lean`, `simulations/verify_lean4_kernel.py`, and `lean4/MANIFEST.md` synchronised whenever theorem declarations change.

## 3. Anti-Treadmill Structural Gate (`collatz-anti-treadmill`)
- Before proposing, planning, or formalising any new Collatz theorem or discovery track, read and enforce [`.agents/skills/collatz-anti-treadmill/SKILL.md`](.agents/skills/collatz-anti-treadmill/SKILL.md): reject incremental finite-`m` Hercher bumps, `+k`-bit sieve extensions, and bounded-`S` `decide` tables in favour of universal (`m \to \infty`, `\forall S`, `\forall n`, `\forall p`) structural theorems and sharp barriers.
- Screen candidate invariants through `invariant-discovery-lab/rust_sieve` (`query-profile` and `check <batch.json> --record`) per `collatz-anti-treadmill` Section 4 so certified failures persist in [`invariant-discovery-lab/AGENT_FAILED_INVARIANT_LEDGER.md`](invariant-discovery-lab/AGENT_FAILED_INVARIANT_LEDGER.md).

## 4. Mandatory Git Push & Zenodo Sync Gate (`zenodo-git-push-sync`)
- Every `git push` to `origin` MUST synchronise Zenodo under permanent Concept DOI `10.5281/zenodo.24750297` (Concept RecID `24750297`) by following [`.agents/skills/zenodo-git-push-sync/SKILL.md`](.agents/skills/zenodo-git-push-sync/SKILL.md):
  1. Bump `CITATION.cff` and `.zenodo.json` (`python3 scripts/zenodo_deposit.py --bump patch`, or `minor` for new modules/tracks) before committing, keeping `doi: "10.5281/zenodo.24750297"`.
  2. Stage explicit file paths (never `git add .` / `-A` over unrelated work) and commit cleanly.
  3. Run `python3 scripts/zenodo_deposit.py --sync-push` (tags `vX.Y.Z`, pushes `origin main vX.Y.Z`, archives strictly from committed Git history, and publishes a new Version DOI on Zenodo).

<!-- APAF Bioinformatics | GEMINI.md | Approved | 2026-12-04 -->
