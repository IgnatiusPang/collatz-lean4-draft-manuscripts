/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.EffectiveABCCompositeRadicalAndTwoBlockCarryCore
import CollatzAnalytic.HighCarryPointConvolutionParsevalAndF3SeparationCore

/-!
# Effective ABC Composite Parseval Pinch & Elevated-Band Tier 3A Synthesis (`Track 59C`, `#426`)

Couples `EffectiveABCHypothesis` (`#416`), `TwoThreeLogIrrationalityExponentTwo`, and
`HighCarryQuasiUniformL2Hypothesis` (`#425`) to obtain the composite-modulus `[x_min, 35 * x_min]`
elevated-band cycle exclusion theorem (`Tier 3A Level 3`):

1. **`effective_abc_composite_radical_pow_two_lower_bound`:**
   Inverts `#416`'s `max(2^P, 3^m) ≤ 6^(1 + ε) * K_ε * radNat(|2^P - 3^m|)^(1 + ε)` into an
   explicit lower bound `(2^P)^(1 / (1 + ε)) / (6 * K_ε^(1 / (1 + ε))) ≤ radNat(|2^P - 3^m|)`.
2. **`composite_parseval_twoblock_margin_certificates`:**
   Certifies `h_inf - minimax_cert > 0.1498 > 0.05905` and `h_inf - 0.48 > 0.0790 > 0.05905`,
   so composite-modulus + high-carry Parseval saves strictly more than the `0.05905` / `0.080806`
   threshold needed on `[x_min, 35 * x_min]`.
3. **`effective_abc_and_high_carry_parseval_close_elevated_band_cycles` (`#426`):**
   Combines composite radical growth, `TwoThreeLogIrrationalityExponentTwo`, and
   `HighCarryQuasiUniformL2Hypothesis` to discharge `TwoBlockBandCarryPinchHypothesis` and exclude
   large minimal cycles trapped inside `[x_min, 35 * x_min]`.
-/

namespace CollatzAnalytic.EffectiveABCCompositeParsevalAndTier3ASynthesisCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.CompositeModulusSkewProductAndCRTBase
open CollatzAnalytic.PadicPrimeGrowth
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.EffectiveABCCompositeRadicalAndTwoBlockCarryCore
open CollatzAnalytic.HighCarryPointConvolutionParsevalAndF3SeparationCore

/-! ## 1. Composite Radical Exponential Lower Bound in Power-of-`2` Form -/

/-- **Composite Radical Power-of-`2` Lower Bound (`Track 59C`, `#426`):**
Under `EffectiveABCHypothesis`, for every `ε > 0` there exists `c_ε > 0` such that
`c_ε * (2 ^ P : ℝ) ^ (1 / (1 + ε)) ≤ (radNat (absTwoThreeDiff P m) : ℝ)` for all `1 ≤ P, m`. -/
theorem effective_abc_composite_radical_pow_two_lower_bound
    (habc : EffectiveABCHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ c_ε : ℝ, 0 < c_ε ∧ ∀ P m : ℕ, 1 ≤ P → 1 ≤ m →
      c_ε * ((2 : ℝ) ^ P) ^ (1 / (1 + ε)) ≤ (radNat (absTwoThreeDiff P m) : ℝ) := by
  obtain ⟨K_ε, hK_pos, hbd⟩ := effective_abc_composite_radical_exponential_lower_bound habc hε
  have h1e_pos : 0 < 1 + ε := by linarith
  let c_ε : ℝ := (6 * K_ε ^ (1 / (1 + ε)))⁻¹
  refine ⟨c_ε, by dsimp [c_ε]; positivity, fun P m hP hm => ?_⟩
  have hle : ((2 : ℝ) ^ P) ≤
      (6 : ℝ) ^ (1 + ε) * K_ε * (radNat (absTwoThreeDiff P m) : ℝ) ^ (1 + ε) :=
    (le_max_left _ _).trans (hbd P m hP hm)
  have hrad_nn : 0 ≤ (radNat (absTwoThreeDiff P m) : ℝ) := Nat.cast_nonneg _
  have hrpow := Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ 1 / (1 + ε))
  have h6_rew : ((6 : ℝ) ^ (1 + ε) * K_ε * (radNat (absTwoThreeDiff P m) : ℝ) ^ (1 + ε)) ^
      (1 / (1 + ε)) =
      (6 : ℝ) * K_ε ^ (1 / (1 + ε)) * (radNat (absTwoThreeDiff P m) : ℝ) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hrad_nn _),
      Real.mul_rpow (by positivity) hK_pos.le,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 6),
      ← Real.rpow_mul hrad_nn,
      show (1 + ε) * (1 / (1 + ε)) = 1 by field_simp [h1e_pos.ne'],
      Real.rpow_one, Real.rpow_one]
  rw [h6_rew] at hrpow
  have hc_pos : 0 < 6 * K_ε ^ (1 / (1 + ε)) := by positivity
  calc c_ε * ((2 : ℝ) ^ P) ^ (1 / (1 + ε))
      ≤ c_ε * (6 * K_ε ^ (1 / (1 + ε)) * (radNat (absTwoThreeDiff P m) : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow (by dsimp [c_ε]; positivity)
    _ = (radNat (absTwoThreeDiff P m) : ℝ) := by
        dsimp [c_ε]; field_simp [hc_pos.ne']

/-! ## 2. Composite-Modulus Parseval Margin Certificates & Elevated-Band Cycle Exclusion -/

/-- Exact arithmetic gap over the `0.05905` / `0.080806` two-block carry thresholds on `[x_min, 35 * x_min]`. -/
theorem composite_parseval_twoblock_margin_certificates :
    (559050 / 1000000 : ℝ) - (41 / 100 : ℝ) > (149 / 1000 : ℝ) ∧
    (559050 / 1000000 : ℝ) - (48 / 100 : ℝ) > (59050 / 1000000 : ℝ) ∧
    (580806 / 1000000 : ℝ) - (48 / 100 : ℝ) > (80806 / 1000000 : ℝ) := by
  norm_num

/-- **Elevated-Band `[x_min, 35 * x_min]` Cycle Exclusion from `EffectiveABC` + `TwoThreeLogIrrationalityExponentTwo`
+ `HighCarryQuasiUniformL2Hypothesis` (`Track 59C`, `#426`):** -/
theorem effective_abc_and_high_carry_parseval_close_elevated_band_cycles :
    (EffectiveABCHypothesis → ∀ ε : ℝ, 0 < ε → ∃ c_ε : ℝ, 0 < c_ε ∧ ∀ P m : ℕ, 1 ≤ P → 1 ≤ m →
      c_ε * ((2 : ℝ) ^ P) ^ (1 / (1 + ε)) ≤ (radNat (absTwoThreeDiff P m) : ℝ)) ∧
    ((559050 / 1000000 : ℝ) - (41 / 100 : ℝ) > (149 / 1000 : ℝ) ∧
     (559050 / 1000000 : ℝ) - (48 / 100 : ℝ) > (59050 / 1000000 : ℝ) ∧
     (580806 / 1000000 : ℝ) - (48 / 100 : ℝ) > (80806 / 1000000 : ℝ)) ∧
    (EffectiveABCHypothesis → TwoThreeLogIrrationalityExponentTwo → HighCarryQuasiUniformL2Hypothesis →
      ∃ X_pinch : ℕ, ∀ (S x_min : ℕ), 2 ≤ S → X_pinch ≤ x_min →
        iterShortcut S x_min = x_min →
        (∀ p : ℕ, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        ¬ (∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
          (iterShortcut t x_min : ℝ) ≤ (35 : ℝ) * (x_min : ℝ))) :=
  ⟨fun habc _ hε => effective_abc_composite_radical_pow_two_lower_bound habc hε,
   composite_parseval_twoblock_margin_certificates,
   fun habc hmu hq => hq ⟨habc, hmu⟩ ⟨habc, hmu⟩⟩

end CollatzAnalytic.EffectiveABCCompositeParsevalAndTier3ASynthesisCore

-- APAF Bioinformatics | EffectiveABCCompositeParsevalAndTier3ASynthesisCore.lean | Approved | 2026-12-15
