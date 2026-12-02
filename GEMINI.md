# Workspace Rules (`collatz-lean4-draft-manuscripts`)

## 1. KaTeX & Markdown Math Hygiene
- **Never use custom `.tex` preamble `\newcommand` macros inside `$...$` or `$$...$$` math spans** in chat responses, Markdown files (`.md`), or artifacts. KaTeX does not read `manuscript/main.tex` preambles and will fail with `Undefined control sequence`.
- Always expand manuscript macros to standard KaTeX / LaTeX primitives in Markdown and chat math:
  - Use `\mathcal{C}` instead of `` `\Drift` ``
  - Use `\mathcal{D}` instead of `` `\CycleDen` ``
  - Use `\det_{\mathrm{stam}}` instead of `` `\StamDet` ``
  - Use `\mathbb{N}`, `\mathbb{Z}`, `\mathbb{Q}`, `\mathbb{R}` instead of `` `\N` ``, `` `\Z` ``, `` `\Q` ``, `` `\R` ``
  - Never write `` `\leanref` `` or `` `\simref` `` outside `.tex` files.

## 2. Lean 4 Build & Manuscript Sync Discipline
- Run plain `lake build` inside `stern-brocot-delta2-cycles/lean4/` (builds `defaultTargets = ["ManuscriptVerification"]`; do not pass library names such as `CollatzLean`).
- Keep zero `sorryAx` and zero `Lean.ofReduceBool` (`native_decide`) across all formalisations.
- Keep `lean4/ManuscriptVerification.lean`, `simulations/verify_lean4_kernel.py`, `simulations/sync_lean_manuscript.py`, `simulations/verify_manuscript_claims.py`, `lean4/MANIFEST.md`, and `manuscript/main.tex` synchronised whenever theorem declarations change.

## 3. Anti-Treadmill Structural Gate (`collatz-anti-treadmill`)
- Before proposing, planning, or formalising any new Collatz theorem or discovery track, read and enforce [`.agents/skills/collatz-anti-treadmill/SKILL.md`](.agents/skills/collatz-anti-treadmill/SKILL.md): reject incremental finite-`m` Hercher bumps, `+k`-bit sieve extensions, and bounded-`S` `decide` tables in favour of universal (`m \to \infty`, `\forall S`, `\forall n`, `\forall p`) structural theorems and sharp barriers.

<!-- APAF Bioinformatics | GEMINI.md | Approved | 2026-12-02 -->
