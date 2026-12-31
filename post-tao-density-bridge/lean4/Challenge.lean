/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Mathlib-Only Reviewer Contract for `post-tao-density-bridge` (`Challenge`)

Self-contained specification module importing **only** Mathlib and Lean Core (zero imports from
`PostTaoBridge`, `CollatzAnalytic`, `PostTaoCore`, `OddCFrontier`, `KernelVerification`, or
`Solution`). Every theorem is phrased directly with inline textbook definitions (`collatz`,
`shortcut`, and the Terras/Cramér binary-entropy exponent `1 - h_2(1 / log_2 3)`) and `Set.ncard`
so external reviewers can audit all hypotheses and conclusions in under two minutes and verify
`Solution` against `Challenge` across independent Lean `v4.36.0` kernels via:

```bash
lake comparator --config comparator.json --paranoid
```

## Scope & Honest Closure Disclosure (Gate D8 / Sin 41)
- Theorems 1 to 6 certify the unconditional `PT #337` fixed-barrier power-saving ceiling
  `c' = 1 - h_2(1 / log_2 3) - ε = 0.05004447... - ε` (and explicit rational `c' = 1 / 20`)
  uniformly in `(N0, X)` for the literal textbook `3n + 1` Collatz map and every odd-`c` shortcut
  map (`c ≥ 1` odd, `3 ∤ c`), with zero `MeasureTheory`, zero `sorry`, zero `native_decide`, and
  permitted axioms `[propext, Quot.sound, Classical.choice]`.
- None of these theorems closes the Collatz conjecture (`collatz_conjecture_closed = false`,
  `wall3_q1_closed_ours = false`). The proved exponent `c' ≈ 0.05004447` remains roughly `20x`
  below the `c' = 1` Lundberg cycle-exclusion threshold (`PT #323`).
- External attribution: Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`),
  Raghav Banthia (`anotb/collatz-density-local`, `1 / 312`),
  Idris Ali Shaik (`SSRN 7290240`, `aiXiv:2610.02411`, `FirstPassageLinearTransport`),
  Lech Mazur (`aiXiv:2609.01706`, ProofAtlas / `Erdos1135`),
  Jaan Allikvere (`doi:10.5281/zenodo.21499244`),
  Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`, `24665380`),
  `rStation` (`collatz_10`, `collatz_55`, `collatz_67`, `collatz_93`, `collatz_102`, `collatz_448`, `collatz_498`),
  and Terence Tao (`arXiv:1909.03562`).
- All `sorry` bodies below are intentional comparator contract holes; `Challenge` is excluded
  from `defaultTargets` in `lakefile.toml` so plain `lake build` remains strictly zero-`sorry`.
-/

namespace PostTaoChallenge

/-- **Theorem 1 (`PT #337`, Literal `3n + 1`, Rational `c' = 1 / 20`):**
Unconditional uniform-in-`(N0, X)` fixed-barrier power saving at explicit rational exponent
`1 / 20 = 0.05` (`> 14,260x` Nashida `r8`, `15.6x` Banthia `1 / 312`) for the literal textbook
Collatz map `n ↦ n / 2` (even) or `3 * n + 1` (odd). -/
theorem collatz_fixed_barrier_rational_one_twentieth :
    let collatz : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
    ∃ K : ℝ, 0 < K ∧
      ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (({N : ℕ | 1 ≤ N ∧ N ≤ X ∧ ∀ m : ℕ, N0 < collatz^[m] N}.ncard : ℝ)) ≤
          K * (N0 : ℝ) ^ (-(1 / 20 : ℝ)) * (X : ℝ) := by
  sorry

/-- **Theorem 2 (`PT #337`, Literal `3n + 1`, Sharp Terras/Cramér Ceiling):**
Unconditional uniform-in-`(N0, X)` fixed-barrier power saving at exponent
`1 - h_2(1 / log_2 3) - eps` for every `eps > 0` (`≈ 0.05004447 - eps`, `14,273x` Nashida `r8`)
for the literal textbook Collatz map. -/
theorem collatz_fixed_barrier_sharp_cramer_ceiling :
    let collatz : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
    let p : ℝ := Real.log 2 / Real.log 3
    let cStar : ℝ := 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2
    ∀ eps : ℝ, 0 < eps →
      ∃ K : ℝ, 0 < K ∧
        ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
          (({N : ℕ | 1 ≤ N ∧ N ≤ X ∧ ∀ m : ℕ, N0 < collatz^[m] N}.ncard : ℝ)) ≤
            K * (N0 : ℝ) ^ (-(cStar - eps)) * (X : ℝ) := by
  sorry

/-- **Theorem 3 (`PT #337`, All Odd `c ≥ 1, 3 ∤ c`, Rational `c' = 1 / 20`):**
Unconditional uniform-in-`(N0, X)` fixed-barrier power saving at explicit rational exponent
`1 / 20 = 0.05` for every odd-`c` shortcut Collatz map with `3 ∤ c`. -/
theorem odd_c_shortcut_fixed_barrier_rational_one_twentieth :
    ∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      ∃ K : ℝ, 0 < K ∧
        ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
          (({N : ℕ | 1 ≤ N ∧ N ≤ X ∧ ∀ k : ℕ, N0 < shortcut^[k] N}.ncard : ℝ)) ≤
            K * (N0 : ℝ) ^ (-(1 / 20 : ℝ)) * (X : ℝ) := by
  sorry

/-- **Theorem 4 (`PT #337`, All Odd `c ≥ 1, 3 ∤ c`, Sharp Terras/Cramér Ceiling):**
Unconditional uniform-in-`(N0, X)` fixed-barrier power saving at exponent
`1 - h_2(1 / log_2 3) - eps` for every `eps > 0` and every odd-`c` shortcut Collatz map with
`3 ∤ c`. -/
theorem odd_c_shortcut_fixed_barrier_sharp_cramer_ceiling :
    ∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let p : ℝ := Real.log 2 / Real.log 3
      let cStar : ℝ := 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2
      ∀ eps : ℝ, 0 < eps →
        ∃ K : ℝ, 0 < K ∧
          ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
            (({N : ℕ | 1 ≤ N ∧ N ≤ X ∧ ∀ k : ℕ, N0 < shortcut^[k] N}.ncard : ℝ)) ≤
              K * (N0 : ℝ) ^ (-(cStar - eps)) * (X : ℝ) := by
  sorry

/-- **Theorem 5 (`PT #336`/`#337`, Pure-Kernel Rational Enclosure of `cStar`):**
Certifies inside the Lean kernel (`< 8e-9` width) that the textbook constant
`cStar = 1 - h_2(1 / log_2 3)` satisfies `0.050044468 ≤ cStar ≤ 0.050044476`,
strictly exceeds `1 / 20`, and remains strictly below `1 / 10 < 1`. -/
theorem cramer_power_saving_ceiling_certified_bracket :
    let p : ℝ := Real.log 2 / Real.log 3
    let cStar : ℝ := 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2
    (50044468 / 1000000000 : ℝ) ≤ cStar ∧
      cStar ≤ (50044476 / 1000000000 : ℝ) ∧
      (1 / 20 : ℝ) < cStar ∧
      cStar < (1 / 10 : ℝ) := by
  sorry

/-- **Theorem 6 (Non-Vacuity & Multi-Foil Separation Witnesses):**
Confirms concrete dynamics for literal `3n + 1`, non-trivial cycles on `3n + 5` (`19`, `23`),
`3n - 1` (`5`), and `5n + 1` (`13`), and exact `c = 3` scaling degeneracy. -/
theorem fixed_barrier_multi_foil_nonvacuity_witnesses :
    let collatz : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
    let shortcut : ℕ → ℕ → ℕ := fun c n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
    collatz 1 = 4 ∧
      collatz 4 = 2 ∧
      collatz 2 = 1 ∧
      (shortcut 5)^[5] 19 = 19 ∧
      (shortcut 5)^[5] 23 = 23 ∧
      (∀ n : ℕ, shortcut 3 (3 * n) = 3 * shortcut 1 n) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[3] 5 = 5) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[7] 13 = 13) := by
  sorry

end PostTaoChallenge

/- APAF Bioinformatics | Challenge.lean | Approved | 2026-12-31 -/
