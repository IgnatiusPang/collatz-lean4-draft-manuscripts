/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCWidenedTopTransferCore
import PostTaoBridge.OddCTier3CramerRationalBoundsBase
import PostTaoBridge.OddCBSplineSmoothedRecursionBase

/-!
# Odd-`c` Unconditional Target Tier 3 Sharp Cramér Power-Saving Headline (`PT #337`)

Stitches the three unconditional `0`-axiom Wave 106 pillars into Target Tier 3 for literal
standard `collatzStep` (`if n % 2 = 0 then n / 2 else 3 * n + 1`) and every odd `c ≥ 1` with
`3 ∤ c`:
1. `OddCWidenedTopTransferCore` (`PT #335`): `WidenedTopTransferHyp c` (`2 * X^(-1/10)` tail).
2. `OddCTier3CramerRationalBoundsBase` (`PT #336`): pure-kernel `artanh` brackets and parametric
   Tier 3 master stitch engine (`c' = 1 / 20` and `∀ ε > 0, c' = cramerPowerSavingCeiling - ε`).
3. `OddCBSplineSmoothedRecursionBase`: `odd_c_arbitrary_A_recursion_uncond` (`ArbitraryARecursionHyp c`)
   via `k = A + 35` trapezoidal B-spline smoothing, `κ = 9` irrationality measure (`PT #333`),
   Abel renewal inversion, and 4-plateau covering domination.

## Unconditional Power-Saving Headlines
- Explicit rational: `c' = 1 / 20 = 0.05` with machine-checked `14260 * cPrimeNashida < 1 / 20`
  (`> 14,260x` Nashida `r8`).
- Sharp Terras/Cramér ceiling: `∀ ε > 0, c' = 1 - h_2(1 / log_2 3) - ε = 0.05004447... - ε` with
  machine-checked `14273 * cPrimeNashida < cramerPowerSavingCeiling < 1 / 10 < 1`
  (`14,273.38x` Nashida `r8`).

External attribution: Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`),
Idris Ali Shaik (`SSRN 7290240`, `aiXiv:2610.02411`, `FirstPassageLinearTransport`),
Lech Mazur (`aiXiv:2609.01706`, ProofAtlas / `Erdos1135`),
Jaan Allikvere (`doi:10.5281/zenodo.21499244`),
Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`, `24665380`),
rStation `collatz_10` (`fourier_wren`),
Maxwell Siegel & Rory O'Dwyer (`arXiv:2609.33018`),
and Terence Tao (`arXiv:1909.03562`).

Honest closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
Tier 3 remains roughly `20x` below `PT #323`'s `c' = 1` Lundberg cycle-exclusion threshold.
-/

namespace PostTaoBridge.OddCTier3SharpCramerHeadlineCore

open Filter Real
open scoped BigOperators Classical
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCShaikParityAndAffineBase
open PostTaoBridge.OddCShaikFixedBarrierCore
open PostTaoBridge.OddCShaikMazurTwoPieceStitchCore
open PostTaoBridge.OddCSharpCramerFixedBarrierCore
open PostTaoBridge.OddCTier1FixedBarrierHeadlineCore
open PostTaoBridge.OddCTier2FixedBarrierHeadlineCore
open PostTaoBridge.OddCWidenedTopTransferCore
open PostTaoBridge.OddCTier3CramerRationalBoundsBase
open PostTaoBridge.OddCBSplineSmoothedRecursionBase

noncomputable section

/-! ## 1. Unconditional `WidenedTopTransferHyp c` & Tier 3 Instantiations -/

/-- Unconditional `PT #335` hypothesis witness for every odd `c ≥ 1` with `3 ∤ c`. -/
theorem odd_c_widened_top_transfer_hyp_uncond {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    WidenedTopTransferHyp c :=
  fun A hA => oddSyracuseBadRatioC_widened_top_transfer_uncond hc_odd hc3 A hA

/-- **Unconditional Target Tier 3 (sharp Terras/Cramér ceiling, all odd `c ≥ 1, 3 ∤ c`).** -/
theorem odd_c_shortcut_tier3_uncond {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-(cramerPowerSavingCeiling - eps)) * (X : ℝ) :=
  odd_c_shortcut_tier3_of_widened_top_and_arbitrary_A hc_odd hc3
    (odd_c_widened_top_transfer_hyp_uncond hc_odd hc3)
    (odd_c_arbitrary_A_recursion_uncond hc_odd hc3)

/-- **Unconditional Target Tier 3 (explicit rational `c' = 1 / 20`, all odd `c ≥ 1, 3 ∤ c`).** -/
theorem odd_c_shortcut_tier3_rational_uncond {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-cPrimeTier3Rational) * (X : ℝ) :=
  odd_c_shortcut_tier3_rational_of_widened_top_and_arbitrary_A hc_odd hc3
    (odd_c_widened_top_transfer_hyp_uncond hc_odd hc3)
    (odd_c_arbitrary_A_recursion_uncond hc_odd hc3)

/-- **Unconditional Target Tier 3 (literal standard `collatzStep`, sharp Cramér ceiling).** -/
theorem collatzStep_tier3_uncond :
    ∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
        (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-(cramerPowerSavingCeiling - eps)) * (X : ℝ) :=
  collatzStep_tier3_of_widened_top_and_arbitrary_A
    (odd_c_widened_top_transfer_hyp_uncond (by decide) (by decide))
    (odd_c_arbitrary_A_recursion_uncond (by decide) (by decide))

/-- **Unconditional Target Tier 3 (literal standard `collatzStep`, rational `c' = 1 / 20`).** -/
theorem collatzStep_tier3_rational_uncond :
    ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
        (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-cPrimeTier3Rational) * (X : ℝ) :=
  collatzStep_tier3_rational_of_widened_top_and_arbitrary_A
    (odd_c_widened_top_transfer_hyp_uncond (by decide) (by decide))
    (odd_c_arbitrary_A_recursion_uncond (by decide) (by decide))

/-! ## 2. Non-Vacuity, Multi-Foil Witnesses, & Principal Declaration (`PT #337`) -/

/-- **Principal Declaration (`PT #337`, Unconditional Target Tier 3 Sharp Cramér Headline Core):**
zero custom axioms (`[propext, Classical.choice, Quot.sound]` only), zero `MeasureTheory`,
zero `sorryAx`, zero `native_decide`. Bundles:
- Unconditional `c' = 1 / 20` and `∀ ε > 0, c' = cramerPowerSavingCeiling - ε` bounds for literal
  standard `collatzStep` and every odd `c ≥ 1` with `3 ∤ c`.
- Pure-kernel `artanh` rational enclosures (`50044468 / 10^9 ≤ cramerPowerSavingCeiling ≤ 50044476 / 10^9`),
  Nashida `r8` comparisons (`14260 * cPrimeNashida < 1 / 20`, `14273 * cPrimeNashida < cramerPowerSavingCeiling < 1 / 10 < 1`),
  and the complete Flagship 1 exponent ladder.
- Non-vacuity and multi-foil witnesses (`3x + 1`, `3x + 5@19,23`, `3x - 1@5`, `5x + 1@13`) and the
  honest closure flag `collatz_conjecture_closed = false`. -/
theorem odd_c_tier3_sharp_cramer_headline_core :
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤
          K * (N0 : ℝ) ^ (-cPrimeTier3Rational) * (X : ℝ)) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter (ExcShortcutC c N0)).card : ℝ) ≤
          K * (N0 : ℝ) ^ (-(cramerPowerSavingCeiling - eps)) * (X : ℝ)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
        (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-cPrimeTier3Rational) * (X : ℝ)) ∧
    (∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧ ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
        (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)).card : ℝ) ≤
        K * (N0 : ℝ) ^ (-(cramerPowerSavingCeiling - eps)) * (X : ℝ)) ∧
    (cPrimeTier3Rational = 1 / 20 ∧
      (50044468 / 1000000000 : ℝ) ≤ cramerPowerSavingCeiling ∧
      cramerPowerSavingCeiling ≤ (50044476 / 1000000000 : ℝ) ∧
      14260 * cPrimeNashida < cPrimeTier3Rational ∧
      14273 * cPrimeNashida < cramerPowerSavingCeiling ∧
      cramerPowerSavingCeiling < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1) ∧
    (cPrimeNashida < cPrimeTier1Concrete ∧ cPrimeTier1Concrete < cPrimeTier2Concrete ∧
      cPrimeTier2Concrete < cPrimeTier2Supremum ∧ cPrimeTier2Supremum < cPrimeTier3Rational ∧
      cPrimeTier3Rational < cramerPowerSavingCeiling ∧ cramerPowerSavingCeiling < (1 / 10 : ℝ) ∧
      (1 / 10 : ℝ) < 1) ∧
    ((∀ n : ℕ, PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep n =
        if n % 2 = 0 then n / 2 else 3 * n + 1) ∧
      PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep 1 = 4 ∧
      (collatzShortcutC 5)^[5] 19 = 19 ∧ (collatzShortcutC 5)^[5] 23 = 23 ∧
      (∀ n : ℕ, collatzShortcutC 3 (3 * n) = 3 * collatzShortcutC 1 n) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[3] 5 = 5) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[7] 13 = 13) ∧
      (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false)) := by
  have hb := cramerPowerSavingCeiling_rational_bounds
  have ht := tier3_cramer_nashida_comparisons
  have hbase := odd_c_tier3_cramer_rational_bounds_base
  exact ⟨fun hc hc3 => odd_c_shortcut_tier3_rational_uncond hc hc3,
    fun hc hc3 eps heps => odd_c_shortcut_tier3_uncond hc hc3 eps heps,
    collatzStep_tier3_rational_uncond,
    collatzStep_tier3_uncond,
    ⟨rfl, hb.1, hb.2, ht.2.2.2.2.1, ht.2.2.2.2.2, ht.2.2.1, ht.2.2.2.1⟩,
    flagship1_full_exponent_ladder,
    hbase.2.2.2.2.2.2.2⟩

end

end PostTaoBridge.OddCTier3SharpCramerHeadlineCore

/- APAF Bioinformatics | OddCTier3SharpCramerHeadlineCore.lean | Approved | 2026-12-30 -/
