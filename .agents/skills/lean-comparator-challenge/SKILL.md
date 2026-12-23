---
name: lean_comparator_challenge
description: Multi-kernel adversarial verification workflow for Lean 4 (v4.35.0+) using native `lake comparator --paranoid`, a Mathlib-only `Challenge.lean` contract, a zero-`sorry` `Solution.lean` bridge, and Linux `bubblewrap` CI / macOS local runners.
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-12-24 -->
<!-- apaf_approved: true -->
<!-- apaf_version: 1.1.0 -->
<!-- apaf_org: APAF Bioinformatics -->

# Lean 4 Multi-Kernel Comparator Challenge (`lean_comparator_challenge`)

External reviewers and Lean Zulip readers rarely have time to audit hundreds of files to confirm
that definitions were not subtly weakened, axioms were not smuggled, or a compiler quirk was not
exploited. Starting in Lean 4 `v4.35.0`, `lake comparator --paranoid` judges a `Solution` module
against a minimal, pure-Mathlib `Challenge` specification across six independent kernels:

- `Lean paranoid` (`leanchecker-paranoid`)
- `lean4lean`
- `nanoda` (`nanoda_bin`)
- `con-leche`
- `con-ron`
- `Lean default` (`leanchecker`)

---

## 1. Four `Lake.Check.Compare` Rules (Avoid Subtle Mismatches)

1. **Pure-Mathlib `Challenge.lean` (zero internal project imports):**
   Import only standard Lean/Mathlib modules (`Mathlib`, `Std`, `Init`, `Lean`, `Batteries`,
   `Aesop`, `Qq`, `ProofWidgets`, `Plausible`). Inline textbook definitions with `let` inside
   each theorem type (e.g. `let collatz : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1`)
   so reviewers can audit every hypothesis and conclusion in under two minutes.
2. **Identical elaboration context (never diverge on `open Classical`):**
   `Lake/Check/Compare.lean` requires structural `ConstantInfo` equality (`cc.toConstantVal == sc.toConstantVal`)
   on every constant referenced in the theorem statement. Do **not** put `open Classical` or
   `open scoped Classical` at top level in either `Challenge.lean` or `Solution.lean`. Copy
   theorem headers character-for-character and prefer `Set.ncard` (no `[DecidablePred]` instance
   arguments) or explicit `Bool`/`decide` predicates in challenge signatures. Use `Classical.decPred`
   strictly inside proof bodies (`letI := ...`) when bridging to internal definitions.
3. **Keep `Challenge` out of `defaultTargets` in `lakefile.toml`:**
   Add both `[[lean_lib]]` entries (`Challenge` and `Solution`), put `"Solution"` in
   `defaultTargets`, and leave `"Challenge"` out so plain `lake build` compiles with zero errors
   and zero `declaration uses 'sorry'` warnings. Do not put `#print axioms` inside `Solution.lean`
   if your repository pins an exact axiom-log count; `lake comparator` enforces `permitted_axioms`
   automatically via `Lake.Check.checkAxioms`.
4. **Two-tier configs & platform sandboxing:**
   - **Fast tier (`comparator.json`):** small-cone theorems (e.g. `5-40` files) for quick
     local checks and fast reviewer replay.
   - **Full tier (`comparator_full.json`):** full headline theorem set including deep real-analysis
     or natural-density cones.
   - **Linux CI (`bwrap`):** `lake comparator` checks `System.Platform.isLinux` for `bubblewrap`
     namespace sandboxing. Run `--paranoid` without `--inadvisably-no-sandbox` on Linux CI.
   - **macOS local:** pass `--inadvisably-no-sandbox` explicitly and record `sandboxed: false`
     in logs (`run_lake_comparator.py` selects this automatically and prints a clear notice).
   - **Large Mathlib `Real` exports (`con-ron` timeout) & `--five-kernel` local workaround:** On
     Lean `v4.36.0` packages whose `Real` export payload reaches `~339 MB`, `con-ron` can exceed
     `90` minutes locally on macOS. Use a `--five-kernel` mode locally (verifying `Lean paranoid`,
     `lean4lean`, `nanoda`, `con-leche`, and `Lean default`), record `skipped_kernels: ["con-ron"]`
     explicitly in `COMPARATOR_AUDIT_LOG.json`, and retain full `6`-kernel
     `lake comparator --paranoid` in Linux CI (`bubblewrap`).

---

## 2. Minimal Project Layout

```text
lean4/
├── lakefile.toml          # Solution in defaultTargets; Challenge excluded
├── lake-manifest.json     # Required by lake comparator
├── Challenge.lean         # Mathlib-only contract (`:= by sorry` holes)
├── Solution.lean          # Zero-sorry bridge importing project modules
├── comparator.json        # Fast multi-kernel tier
└── comparator_full.json   # Full headline tier (optional)
```

Example `comparator.json`:

```json
{
  "challenge_module": "Challenge",
  "solution_module": "Solution",
  "theorem_names": [
    "MyChallenge.headline_theorem_one",
    "MyChallenge.headline_theorem_two"
  ],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]
}
```

---

## 3. Reusable Zero-Loop CLI Runner

```bash
# Self-test AST loop-freeness, import isolation, and 6-kernel parser
python3 ~/.gemini/config/skills/lean_comparator_challenge/scripts/run_lake_comparator.py --self-test

# Run multi-kernel audit against any Lean v4.35.0+ package
python3 ~/.gemini/config/skills/lean_comparator_challenge/scripts/run_lake_comparator.py \
  --lean-dir path/to/lean4 \
  --config comparator.json \
  --paranoid \
  --badge-md \
  --json-out path/to/lean4/COMPARATOR_AUDIT_LOG.json
```

---

## 4. Linux `bubblewrap` GitHub Actions Workflow Template

```yaml
name: Lean Multi-Kernel Comparator
on: [push, pull_request]
jobs:
  comparator:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - name: Install bubblewrap
        run: sudo apt-get update && sudo apt-get install -y bubblewrap
      - name: Install elan
        run: |
          curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
          echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
      - name: Build and verify with 6 independent kernels
        working-directory: lean4
        run: |
          lake build
          lake comparator --config comparator.json --paranoid
```

---

## 5. Honest Zulip / README Disclosure Template (Sin 41 / Gate D8)

When sharing a formalised result alongside an unformalised paper or script, state the boundary
explicitly right next to the comparator output:

- **Lean toolchain & Mathlib revision:** exact `lean-toolchain` and `lake-manifest.json` rev.
- **Challenge contract:** `Challenge.lean` (Mathlib-only imports; `N` theorems).
- **Comparator result:** `lake comparator --config comparator.json --paranoid` (`Lean paranoid`,
  `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default`; note if macOS `--inadvisably-no-sandbox`,
  and for any local `--five-kernel` run state `skipped_kernels`, for example `con-ron` skipped
  locally and retained in CI).
- **Permitted axioms:** `[propext, Quot.sound, Classical.choice]`.
- **Not formalised in Lean:** list every external theorem, analytic inequality, numerical/interval
  certificate, or unproved conjecture left outside the kernel.

<!-- APAF Bioinformatics | lean_comparator_challenge/SKILL.md | Approved | 2026-12-24 -->
