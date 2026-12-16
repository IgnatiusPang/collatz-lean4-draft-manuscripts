/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CollatzAnalytic.TwoLogWuPadeKappa9
import CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore
import CollatzAnalytic.OpenAICurvePeriodSimultaneousBase

/-!
# OpenAI Families 017 / 382 `{2, 3}` Flint-Hills Summability & Family 383 `SharpHigherABC` (`#456`)

Clean-room formalisation bridging three OpenAI Math Corpus tracks into the Collatz Lean 4 closure:
1. **Jordan Nearest-Integer Reciprocal-Sine Bound (`0` Premises):**
   `2 * distNearestInt x ≤ |Real.sin (Real.pi * x)|` unconditionally for every `x : ℝ`.
2. **`0`-Premise Wu `κ = 9` & OpenAI Family 017 / 382 Sharp `{2, 3}` Flint-Hills Summability:**
   - Unconditional `0`-premise summability of `∑ q, 1 / (q^11 * ‖q * log 2 / log 3‖_ℤ)` and
     `∑ q, 1 / (q^20 * sin(π * q * log 2 / log 3)^2)` from `TwoLogWuPadeKappa9`.
   - Conditional `0`-extra-premise sharp `{2, 3}` Flint-Hills summability
     `∑ q, 1 / (q^(3 + η) * sin(π * q * log 2 / log 3)^2)` (`∀ η > 0`) under OpenAI Family 382
     `oaiSimultaneousApproxLower (Real.log 2 / Real.log 3) 1` (or `OpenAILogTwoDivLogThreeExponentTwo`).
3. **OpenAI Family 383 `SharpHigherABC` (`n = 2 ↔ EffectiveABCHypothesis`) & `3`-Way Collatz Subsum Locus:**
   Establishes `OAISharpHigherABC 2 ↔ EffectiveABCHypothesis ↔ OpenAIClassicalABCVariantLt` and
   certifies the non-zero degree-`3` homogeneous polynomial `(X₀ + X₁)(X₀ + X₂)(X₁ + X₂)` cutting out
   pair-cancellation degeneracies.
-/

namespace CollatzAnalytic.OpenAITwoThreeFlintHillsAndSharpHigherABCCore

open scoped BigOperators
open Filter
open CollatzAnalytic
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore
open CollatzAnalytic.OpenAICurvePeriodSimultaneousBase

noncomputable section

/-! ## 1. Nearest-Integer Distance & Jordan's Inequality (`0` Premises) -/

/-- Distance from a real number `x` to the nearest integer `round x`. -/
def distNearestInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

lemma distNearestInt_nonneg (x : ℝ) : 0 ≤ distNearestInt x :=
  abs_nonneg _

lemma distNearestInt_le_half (x : ℝ) : distNearestInt x ≤ 1 / 2 :=
  abs_sub_round x

lemma distNearestInt_le_abs_sub_int (x : ℝ) (p : ℤ) : distNearestInt x ≤ |x - (p : ℝ)| := by
  by_cases hp : p = round x
  · subst hp; exact le_rfl
  · have hne : (round x - p : ℤ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
    have h1 : (1 : ℝ) ≤ |(round x : ℝ) - (p : ℝ)| := by
      exact_mod_cast Int.one_le_abs hne
    have htri : |(round x : ℝ) - (p : ℝ)| ≤ distNearestInt x + |x - (p : ℝ)| := by
      calc |(round x : ℝ) - (p : ℝ)|
          = |((round x : ℝ) - x) + (x - (p : ℝ))| := by ring_nf
        _ ≤ |(round x : ℝ) - x| + |x - (p : ℝ)| := abs_add_le _ _
        _ = distNearestInt x + |x - (p : ℝ)| := by rw [distNearestInt, abs_sub_comm]
    have hhalf := distNearestInt_le_half x
    linarith

/-- **`0`-Premise Jordan Inequality:** `2 * distNearestInt x ≤ |Real.sin (Real.pi * x)|` for all `x : ℝ`. -/
theorem jordan_two_distNearestInt_le_abs_sin_pi (x : ℝ) :
    2 * distNearestInt x ≤ |Real.sin (Real.pi * x)| := by
  let u : ℝ := x - (round x : ℝ)
  have hx_eq : Real.pi * x = Real.pi * u + (round x : ℝ) * Real.pi := by
    dsimp [u]; ring
  have hsin_eq : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * |u|)| := by
    rw [hx_eq, Real.sin_add_int_mul_pi]
    have hneg1 : |((-1 : ℝ) ^ (round x))| = 1 := by
      rw [abs_zpow, abs_neg, abs_one, one_zpow]
    rw [abs_mul, hneg1, one_mul]
    rcases abs_choice u with hu | hu
    · rw [hu]
    · rw [hu, mul_neg, Real.sin_neg, abs_neg]
  have hu_le : |u| ≤ 1 / 2 := distNearestInt_le_half x
  have hpi_u_nonneg : 0 ≤ Real.pi * |u| := mul_nonneg Real.pi_pos.le (abs_nonneg u)
  have hpi_u_le : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin hpi_u_nonneg hpi_u_le
  have hmul : 2 / Real.pi * (Real.pi * |u|) = 2 * distNearestInt x := by
    dsimp [u, distNearestInt]
    field_simp [Real.pi_ne_zero]
  rw [hsin_eq]
  exact (hmul.symm.trans_le (hj.trans (le_abs_self _)))

/-! ## 2. `0`-Premise Wu `κ = 9` & OpenAI Family 017 / 382 `{2, 3}` Flint-Hills Summability -/

lemma wu_kappa9_distNearestInt_lower :
    ∃ c₉ : ℝ, 0 < c₉ ∧
      ∀ q : ℕ, 1 ≤ q → c₉ / (q : ℝ) ^ 9 ≤ distNearestInt ((q : ℝ) * (Real.log 2 / Real.log 3)) := by
  obtain ⟨C₉, hκ, hC₉, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2_lt3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  let α : ℝ := Real.log 2 / Real.log 3
  have hα_pos : 0 < α := div_pos hl2 hl3
  have hα_lt1 : α < 1 := (div_lt_one hl3).mpr hl2_lt3
  let c₉ : ℝ := min (1 / (C₉ * Real.log 3)) (min α (1 - α))
  refine ⟨c₉, lt_min (by positivity) (lt_min hα_pos (sub_pos.mpr hα_lt1)), fun q hq => ?_⟩
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq9 : (1 : ℝ) ≤ (q : ℝ) ^ 9 := one_le_pow₀ hqR
  let p : ℤ := round ((q : ℝ) * α)
  by_cases hp0 : p ≤ 0
  · have hpR0 : (p : ℝ) ≤ 0 := by exact_mod_cast hp0
    have hlow : c₉ / (q : ℝ) ^ 9 ≤ α := by
      have hcα : c₉ ≤ α := le_trans (min_le_right _ _) (min_le_left _ _)
      exact (div_le_self hα_pos.le hq9).trans' (div_le_div_of_nonneg_right hcα (by positivity))
    have hqx : 0 ≤ (q : ℝ) * α - (p : ℝ) := by nlinarith
    have habs : distNearestInt ((q : ℝ) * α) = (q : ℝ) * α - (p : ℝ) := abs_of_nonneg hqx
    have hα_le : α ≤ (q : ℝ) * α - (p : ℝ) := by nlinarith
    exact hlow.trans (hα_le.trans_eq habs.symm)
  · rw [not_le] at hp0
    have hp_nat : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp0.le
    by_cases hpq : q < p.toNat
    · have hpqR : (q : ℝ) + 1 ≤ (p : ℝ) := by
        have hp_cast : (p.toNat : ℝ) = (p : ℝ) := by exact_mod_cast hp_nat
        have hq1_le : ((q + 1 : ℕ) : ℝ) ≤ (p.toNat : ℝ) := by exact_mod_cast (hpq : q + 1 ≤ p.toNat)
        rw [hp_cast, Nat.cast_add, Nat.cast_one] at hq1_le
        exact hq1_le
      have hdiff : 1 - α ≤ (p : ℝ) - (q : ℝ) * α := by nlinarith
      have hlow : c₉ / (q : ℝ) ^ 9 ≤ 1 - α := by
        have hc1α : c₉ ≤ 1 - α := le_trans (min_le_right _ _) (min_le_right _ _)
        exact (div_le_self (sub_nonneg.mpr hα_lt1.le) hq9).trans'
          (div_le_div_of_nonneg_right hc1α (by positivity))
      calc c₉ / (q : ℝ) ^ 9 ≤ 1 - α := hlow
        _ ≤ |(q : ℝ) * α - (p : ℝ)| := by rw [abs_sub_comm]; exact hdiff.trans (le_abs_self _)
    · rw [not_lt] at hpq
      have hlin := hmeas q p.toNat hq hpq
      have hq9_eq : (q : ℝ) ^ (9 : ℝ) = (q : ℝ) ^ (9 : ℕ) := by simp
      rw [hq9_eq] at hlin
      have hcast_eq :
          |(q : ℝ) * Real.log 2 - (p.toNat : ℝ) * Real.log 3| =
            Real.log 3 * distNearestInt ((q : ℝ) * α) := by
        have hp_cast : (p.toNat : ℝ) = (p : ℝ) := by exact_mod_cast hp_nat
        have hmul : (q : ℝ) * Real.log 2 - (p.toNat : ℝ) * Real.log 3 =
            Real.log 3 * ((q : ℝ) * α - (p : ℝ)) := by
          rw [hp_cast]; dsimp [α]; field_simp [hl3.ne']
        rw [hmul, abs_mul, abs_of_pos hl3]; rfl
      rw [hcast_eq] at hlin
      have hC_pos : 0 < Real.log 3 * (C₉ * (q : ℝ) ^ (9 : ℕ)) := by positivity
      have hdiv : 1 / (Real.log 3 * (C₉ * (q : ℝ) ^ (9 : ℕ))) ≤ distNearestInt ((q : ℝ) * α) := by
        rw [div_le_iff₀ hC_pos]
        calc (1 : ℝ) ≤ (Real.log 3 * distNearestInt ((q : ℝ) * α)) * (C₉ * (q : ℝ) ^ (9 : ℕ)) := hlin
          _ = distNearestInt ((q : ℝ) * α) * (Real.log 3 * (C₉ * (q : ℝ) ^ (9 : ℕ))) := by ring
      have hc_le : c₉ / (q : ℝ) ^ 9 ≤ (1 / (C₉ * Real.log 3)) / (q : ℝ) ^ 9 :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      have heq_rhs : (1 / (C₉ * Real.log 3)) / (q : ℝ) ^ 9 = 1 / (Real.log 3 * (C₉ * (q : ℝ) ^ 9)) := by
        ring
      exact hc_le.trans (heq_rhs.symm ▸ hdiv)

/-- **`0`-Premise Unconditional Wu `κ = 9` `{2, 3}` Flint-Hills & Reciprocal-Sine Summability:**
Both `∑ q, 1 / (q^11 * ‖q * log 2 / log 3‖_ℤ)` and `∑ q, 1 / (q^20 * sin(π * q * log 2 / log 3)^2)`
are unconditionally `Summable`. -/
theorem wu_kappa9_two_three_flint_hills_unconditional_summable :
    Summable (fun q : ℕ =>
      1 / ((q : ℝ) ^ 11 * distNearestInt ((q : ℝ) * (Real.log 2 / Real.log 3)))) ∧
    Summable (fun q : ℕ =>
      1 / ((q : ℝ) ^ 20 * Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3)) ^ 2)) := by
  obtain ⟨c₉, hc₉, hdist⟩ := wu_kappa9_distNearestInt_lower
  have hs2 : Summable (fun q : ℕ => ((q : ℝ) ^ (2 : ℕ))⁻¹) := by simp
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le
      (fun q => div_nonneg zero_le_one (mul_nonneg (pow_nonneg (Nat.cast_nonneg q) _) (distNearestInt_nonneg _)))
      (fun q => ?_) (hs2.mul_left c₉⁻¹)
    rcases q with _ | m
    · simp
    · let q : ℕ := m + 1
      have hq1 : 1 ≤ q := Nat.succ_pos m
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have hd := hdist q hq1
      have hden_pos : 0 < c₉ * (q : ℝ) ^ 2 := by positivity
      have hge : c₉ * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 11 * distNearestInt ((q : ℝ) * (Real.log 2 / Real.log 3)) := by
        calc c₉ * (q : ℝ) ^ 2 = (q : ℝ) ^ 11 * (c₉ / (q : ℝ) ^ 9) := by field_simp [hq_pos.ne']
          _ ≤ (q : ℝ) ^ 11 * distNearestInt ((q : ℝ) * (Real.log 2 / Real.log 3)) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
      calc 1 / ((q : ℝ) ^ 11 * distNearestInt ((q : ℝ) * (Real.log 2 / Real.log 3)))
          ≤ 1 / (c₉ * (q : ℝ) ^ 2) := one_div_le_one_div_of_le hden_pos hge
        _ = c₉⁻¹ * ((q : ℝ) ^ 2)⁻¹ := by ring
  · refine Summable.of_nonneg_of_le (fun q => by positivity) (fun q => ?_)
      (hs2.mul_left ((2 * c₉) ^ 2)⁻¹)
    rcases q with _ | m
    · simp
    · let q : ℕ := m + 1
      have hq1 : 1 ≤ q := Nat.succ_pos m
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have hd := hdist q hq1
      have hj := jordan_two_distNearestInt_le_abs_sin_pi ((q : ℝ) * (Real.log 2 / Real.log 3))
      have hsin_lb : 2 * c₉ / (q : ℝ) ^ 9 ≤ |Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3))| := by
        have hmul_arg : Real.pi * ((q : ℝ) * (Real.log 2 / Real.log 3)) =
            Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3) := by ring
        rw [← hmul_arg]
        calc 2 * c₉ / (q : ℝ) ^ 9 = 2 * (c₉ / (q : ℝ) ^ 9) := by ring
          _ ≤ 2 * distNearestInt ((q : ℝ) * (Real.log 2 / Real.log 3)) := by linarith
          _ ≤ |Real.sin (Real.pi * ((q : ℝ) * (Real.log 2 / Real.log 3)))| := hj
      have hsq_lb : (2 * c₉) ^ 2 / (q : ℝ) ^ 18 ≤
          Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3)) ^ 2 := by
        have hpow : (2 * c₉ / (q : ℝ) ^ 9) ^ 2 ≤
            |Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3))| ^ 2 :=
          sq_le_sq' (by linarith [show 0 ≤ 2 * c₉ / (q : ℝ) ^ 9 by positivity]) hsin_lb
        rw [sq_abs] at hpow
        calc (2 * c₉) ^ 2 / (q : ℝ) ^ 18 = (2 * c₉ / (q : ℝ) ^ 9) ^ 2 := by ring
          _ ≤ Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3)) ^ 2 := hpow
      have hden_pos : 0 < (2 * c₉) ^ 2 * (q : ℝ) ^ 2 := by positivity
      have hge : (2 * c₉) ^ 2 * (q : ℝ) ^ 2 ≤
          (q : ℝ) ^ 20 * Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3)) ^ 2 := by
        calc (2 * c₉) ^ 2 * (q : ℝ) ^ 2 = (q : ℝ) ^ 20 * ((2 * c₉) ^ 2 / (q : ℝ) ^ 18) := by
              field_simp [hq_pos.ne']
          _ ≤ (q : ℝ) ^ 20 * Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_lb (by positivity)
      calc 1 / ((q : ℝ) ^ 20 * Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3)) ^ 2)
          ≤ 1 / ((2 * c₉) ^ 2 * (q : ℝ) ^ 2) := one_div_le_one_div_of_le hden_pos hge
        _ = ((2 * c₉) ^ 2)⁻¹ * ((q : ℝ) ^ 2)⁻¹ := by ring

/-- **OpenAI Family 017 / 382 Sharp `{2, 3}` Flint-Hills Bridge (`0` Extra Premises):**
Assuming `oaiSimultaneousApproxLower (Real.log 2 / Real.log 3) 1`, for every `η > 0`,
`∑ q, 1 / (q^(3 + η) * sin(π * q * log 2 / log 3)^2)` is `Summable`. -/
theorem openai_flint_hills_sharp_two_three_summable
    (hsim : oaiSimultaneousApproxLower (Real.log 2 / Real.log 3) 1) (η : ℝ) (hη : 0 < η) :
    Summable (fun q : ℕ =>
      1 / ((q : ℝ) ^ (3 + η) * Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3)) ^ 2)) := by
  have hpi : ∀ f : Fin 1 → ℝ, ‖f‖ = |f 0| := fun f => by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro i; rw [Fin.eq_zero i, Real.norm_eq_abs]
    · exact (Real.norm_eq_abs (f 0)).symm.trans_le (norm_le_pi_norm f 0)
  have hε : 0 < η / 4 := by linarith
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp (hsim (η / 4) hε)
  have hdom : Summable (fun q : ℕ => (1 / 4 : ℝ) * ((q : ℝ) ^ (1 + η / 2))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left (1 / 4)
  refine Summable.of_norm_bounded_eventually_nat hdom ?_
  let Q₀ : ℕ := Nat.ceil (max H₀ 1) + 1
  refine eventually_atTop.mpr ⟨Q₀, fun q hq => ?_⟩
  have hqR_ge : max H₀ 1 ≤ (q : ℝ) := by
    have hq_le : Nat.ceil (max H₀ 1) ≤ q := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hq_le)
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by positivity) (le_trans (le_max_right _ _) hqR_ge)
  have hH₀_le : H₀ ≤ (q : ℝ) := le_trans (le_max_left _ _) hqR_ge
  let p : Fin 1 → ℤ := fun _ => round ((q : ℝ) * (Real.log 2 / Real.log 3))
  have hlb := hH₀ (q : ℝ) hH₀_le (q : ℤ) (by exact_mod_cast (by omega : 1 ≤ q)) le_rfl p
  have hnorm_eq :
      ‖fun i : Fin 1 => ((q : ℤ) : ℝ) * (Real.log 2 / Real.log 3) ^ (i.val + 1) - (p i : ℝ)‖ =
        distNearestInt ((q : ℝ) * (Real.log 2 / Real.log 3)) := by
    rw [hpi]
    simp [p, distNearestInt]
  rw [show (-(1 / ((1 : ℕ) : ℝ)) - η / 4) = -(1 : ℝ) - η / 4 by norm_num, hnorm_eq] at hlb
  have hj := jordan_two_distNearestInt_le_abs_sin_pi ((q : ℝ) * (Real.log 2 / Real.log 3))
  have hmul_arg : Real.pi * ((q : ℝ) * (Real.log 2 / Real.log 3)) =
      Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3) := by ring
  rw [hmul_arg] at hj
  have hsin_lb : 2 * (q : ℝ) ^ (-(1 : ℝ) - η / 4) ≤
      |Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3))| := by
    linarith
  have hsq_lb : 4 * (q : ℝ) ^ (-2 - η / 2) ≤
      Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3)) ^ 2 := by
    have hpow := sq_le_sq' (by linarith [show 0 ≤ 2 * (q : ℝ) ^ (-(1 : ℝ) - η / 4) by positivity]) hsin_lb
    rw [sq_abs] at hpow
    calc 4 * (q : ℝ) ^ (-2 - η / 2)
        = (2 : ℝ) ^ 2 * ((q : ℝ) ^ (-(1 : ℝ) - η / 4)) ^ 2 := by
          rw [← Real.rpow_natCast ((q : ℝ) ^ (-(1 : ℝ) - η / 4)) 2, ← Real.rpow_mul hq_pos.le]
          ring_nf
      _ = (2 * (q : ℝ) ^ (-(1 : ℝ) - η / 4)) ^ 2 := by ring
      _ ≤ Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3)) ^ 2 := hpow
  have hden_pos : 0 < 4 * (q : ℝ) ^ (1 + η / 2) := by positivity
  have hge : 4 * (q : ℝ) ^ (1 + η / 2) ≤
      (q : ℝ) ^ (3 + η) * Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3)) ^ 2 := by
    calc 4 * (q : ℝ) ^ (1 + η / 2)
        = (q : ℝ) ^ (3 + η) * (4 * (q : ℝ) ^ (-2 - η / 2)) := by
          rw [mul_left_comm, ← Real.rpow_add hq_pos]
          congr 2; ring
      _ ≤ (q : ℝ) ^ (3 + η) * Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_lb (by positivity)
  have hnonneg : 0 ≤ 1 / ((q : ℝ) ^ (3 + η) * Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3)) ^ 2) := by
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  calc 1 / ((q : ℝ) ^ (3 + η) * Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3)) ^ 2)
      ≤ 1 / (4 * (q : ℝ) ^ (1 + η / 2)) := one_div_le_one_div_of_le hden_pos hge
    _ = (1 / 4 : ℝ) * ((q : ℝ) ^ (1 + η / 2))⁻¹ := by ring

/-! ## 3. OpenAI Family 383 `SharpHigherABC` (`n = 2 ↔ EffectiveABC`) & `3`-Way Collatz Subsum -/

/-- Radical `rad(∏_i |a_i|)` of a nonzero integer `(n + 1)`-tuple `a`. -/
def oaiTupleRadicalInt {n : ℕ} (a : Fin (n + 1) → ℤ) : ℕ :=
  radNat (∏ i : Fin (n + 1), (a i).natAbs)

/-- Clean-room OpenAI Family 383 `SharpHigherABC` conjecture at rank `n`:
for some homogeneous nonzero polynomial `P : MvPolynomial (Fin (n + 1)) ℚ` (`n = 2 → P = 1`),
every primitive nonzero tuple `a : Fin (n + 1) → ℤ` summing to `0` off `{P = 0}` satisfies
`|a_i| ≤ K_ε * rad(∏ |a_j|)^{1 + ε}`. -/
def OAISharpHigherABC (n : ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin (n + 1)) ℚ,
    P ≠ 0 ∧ (∃ d : ℕ, P.IsHomogeneous d) ∧ (n = 2 → P = 1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K_ε : ℝ, 0 < K_ε ∧
      ∀ a : Fin (n + 1) → ℤ,
        (∀ i, a i ≠ 0) →
        (∑ i : Fin (n + 1), a i = 0) →
        Finset.univ.gcd (fun i => (a i).natAbs) = 1 →
        MvPolynomial.aeval (fun i => (a i : ℚ)) P ≠ 0 →
        ∀ i : Fin (n + 1), ((a i).natAbs : ℝ) ≤ K_ε * (oaiTupleRadicalInt a : ℝ) ^ (1 + ε)

private lemma nat_abc_from_three_int_sum_zero {x y z : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hsum : x + y + z = 0) :
    (∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = c ∧
      (a = x.natAbs ∧ b = y.natAbs ∧ c = z.natAbs ∨
       a = x.natAbs ∧ b = z.natAbs ∧ c = y.natAbs ∨
       a = y.natAbs ∧ b = z.natAbs ∧ c = x.natAbs)) := by
  rcases lt_or_gt_of_ne hx with hx_lt | hx_gt <;>
  rcases lt_or_gt_of_ne hy with hy_lt | hy_gt <;>
  rcases lt_or_gt_of_ne hz with hz_lt | hz_gt
  · omega
  · refine ⟨x.natAbs, y.natAbs, z.natAbs, Int.natAbs_pos.mpr hx, Int.natAbs_pos.mpr hy, ?_,
      Or.inl ⟨rfl, rfl, rfl⟩⟩
    omega
  · refine ⟨x.natAbs, z.natAbs, y.natAbs, Int.natAbs_pos.mpr hx, Int.natAbs_pos.mpr hz, ?_,
      Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    omega
  · refine ⟨y.natAbs, z.natAbs, x.natAbs, Int.natAbs_pos.mpr hy, Int.natAbs_pos.mpr hz, ?_,
      Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
    omega
  · refine ⟨y.natAbs, z.natAbs, x.natAbs, Int.natAbs_pos.mpr hy, Int.natAbs_pos.mpr hz, ?_,
      Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
    omega
  · refine ⟨x.natAbs, z.natAbs, y.natAbs, Int.natAbs_pos.mpr hx, Int.natAbs_pos.mpr hz, ?_,
      Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    omega
  · refine ⟨x.natAbs, y.natAbs, z.natAbs, Int.natAbs_pos.mpr hx, Int.natAbs_pos.mpr hy, ?_,
      Or.inl ⟨rfl, rfl, rfl⟩⟩
    omega
  · omega

/-- **OpenAI Family 383 Rank-`2` Equivalence (`0` Premises):**
`OAISharpHigherABC 2 ↔ EffectiveABCHypothesis ∧ (OAISharpHigherABC 2 ↔ OpenAIClassicalABCVariantLt)`. -/
theorem oai_sharpHigherABC_two_iff_effectiveABC :
    (OAISharpHigherABC 2 ↔ EffectiveABCHypothesis) ∧
    (OAISharpHigherABC 2 ↔ OpenAIClassicalABCVariantLt) := by
  have h1 : OAISharpHigherABC 2 ↔ EffectiveABCHypothesis := by
    constructor
    · rintro ⟨P, _, _, hP1, hbd⟩ ε hε
      obtain ⟨K_ε, hK_pos, hK⟩ := hbd ε hε
      have hP_eq : P = 1 := hP1 rfl
      refine ⟨K_ε, hK_pos, fun a b c ha hb habc hcop => ?_⟩
      let tup : Fin 3 → ℤ := ![(a : ℤ), (b : ℤ), -(c : ℤ)]
      have hnz : ∀ i : Fin 3, tup i ≠ 0 := by
        intro i; fin_cases i <;> simp [tup] <;> omega
      have hsum : ∑ i : Fin 3, tup i = 0 := by
        simp [Fin.sum_univ_three, tup]; omega
      have hgcd : Finset.univ.gcd (fun i => (tup i).natAbs) = 1 := by
        apply Nat.eq_one_of_dvd_one
        have hd0 : Finset.univ.gcd (fun i => (tup i).natAbs) ∣ (tup 0).natAbs :=
          Finset.gcd_dvd (Finset.mem_univ (0 : Fin 3))
        have hd1 : Finset.univ.gcd (fun i => (tup i).natAbs) ∣ (tup 1).natAbs :=
          Finset.gcd_dvd (Finset.mem_univ (1 : Fin 3))
        simp only [tup, Matrix.cons_val_zero, Matrix.cons_val_one, Int.natAbs_natCast] at hd0 hd1
        have hdg : Finset.univ.gcd (fun i => (tup i).natAbs) ∣ Nat.gcd a b :=
          Nat.dvd_gcd hd0 hd1
        simpa [hcop] using hdg
      have hae : MvPolynomial.aeval (fun i => (tup i : ℚ)) P ≠ 0 := by
        rw [hP_eq, map_one]; norm_num
      have hrad : oaiTupleRadicalInt tup = radNat (a * b * c) := by
        unfold oaiTupleRadicalInt
        simp [Fin.prod_univ_three, tup, Int.natAbs_neg, Int.natAbs_natCast, mul_assoc]
      have hres := hK tup hnz hsum hgcd hae 2
      simpa [tup, hrad] using hres
    · intro heff
      refine ⟨(1 : MvPolynomial (Fin 3) ℚ), one_ne_zero, ⟨0, MvPolynomial.isHomogeneous_one (Fin 3) ℚ⟩,
        fun _ => rfl, fun ε hε => ?_⟩
      obtain ⟨K_ε, hK_pos, hK⟩ := heff ε hε
      refine ⟨K_ε, hK_pos, fun tup hnz hsum hgcd _ i => ?_⟩
      have hsum' : tup 0 + tup 1 + tup 2 = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hsum
      obtain ⟨a, b, c, ha, hb, habc, hcases⟩ :=
        nat_abc_from_three_int_sum_zero (hnz 0) (hnz 1) (hnz 2) hsum'
      have hdvd_tup : ∀ j : Fin 3, Nat.gcd a b ∣ (tup j).natAbs := by
        intro j
        rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          fin_cases j <;> dsimp
        · exact Nat.gcd_dvd_left _ _
        · exact Nat.gcd_dvd_right _ _
        · exact habc ▸ Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        · exact Nat.gcd_dvd_left _ _
        · exact habc ▸ Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        · exact Nat.gcd_dvd_right _ _
        · exact habc ▸ Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        · exact Nat.gcd_dvd_left _ _
        · exact Nat.gcd_dvd_right _ _
      have hcop : Nat.Coprime a b :=
        Nat.eq_one_of_dvd_one (hgcd ▸ Finset.dvd_gcd fun j _ => hdvd_tup j)
      have hrad : radNat (a * b * c) = oaiTupleRadicalInt tup := by
        unfold oaiTupleRadicalInt
        rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rw [Fin.prod_univ_three]
        · rw [Fin.prod_univ_three]; ring_nf
        · rw [Fin.prod_univ_three]; ring_nf
      have hbd := hK a b c ha hb habc hcop
      rw [hrad] at hbd
      have hle_c : (tup i).natAbs ≤ c := by
        rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          fin_cases i <;> dsimp <;> omega
      exact (by exact_mod_cast hle_c : ((tup i).natAbs : ℝ) ≤ (c : ℝ)).trans hbd
  exact ⟨h1, h1.trans openai_classical_abc_iff_effective_abc.symm⟩

/-- Degree-`3` homogeneous exceptional polynomial cutting out `3`-way pair-cancellation degeneracies
`(X₀ + X₁)(X₀ + X₂)(X₁ + X₂) = 0`. -/
def collatzDegenerateSubsumPoly : MvPolynomial (Fin 3) ℚ :=
  (MvPolynomial.X 0 + MvPolynomial.X 1) *
    (MvPolynomial.X 0 + MvPolynomial.X 2) *
    (MvPolynomial.X 1 + MvPolynomial.X 2)

/-- **`0`-Premise `3`-Way Collatz Subsum Exceptional Polynomial Theorem:**
`collatzDegenerateSubsumPoly` is non-zero, homogeneous of degree `3`, and vanishes at `x : Fin 3 → ℚ`
if and only if `x 0 + x 1 = 0 ∨ x 0 + x 2 = 0 ∨ x 1 + x 2 = 0`. -/
theorem collatz_degenerate_subsum_poly_props :
    collatzDegenerateSubsumPoly ≠ 0 ∧
    collatzDegenerateSubsumPoly.IsHomogeneous 3 ∧
    ∀ x : Fin 3 → ℚ, MvPolynomial.aeval x collatzDegenerateSubsumPoly = 0 ↔
      (x 0 + x 1 = 0 ∨ x 0 + x 2 = 0 ∨ x 1 + x 2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have he := congrArg (MvPolynomial.aeval (fun _ : Fin 3 => (1 : ℚ))) h0
    simp only [collatzDegenerateSubsumPoly, map_mul, map_add, map_zero, MvPolynomial.aeval_X] at he
    norm_num at he
  · have h01 : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X _ 0).add (MvPolynomial.isHomogeneous_X _ 1)
    have h02 : (MvPolynomial.X 0 + MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X _ 0).add (MvPolynomial.isHomogeneous_X _ 2)
    have h12 : (MvPolynomial.X 1 + MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X _ 1).add (MvPolynomial.isHomogeneous_X _ 2)
    simpa [collatzDegenerateSubsumPoly] using (h01.mul h02).mul h12
  · intro x
    simp [collatzDegenerateSubsumPoly, mul_eq_zero, or_assoc]

/-- **Principal Declaration `#456`:**
Unconditional Jordan nearest-integer reciprocal-sine inequality (`0` premises), unconditional Wu `κ = 9`
`{2, 3}` Flint-Hills & reciprocal-sine summability (`0` premises), OpenAI Family 017 / 382 sharp
`{2, 3}` Flint-Hills summability under `oaiSimultaneousApproxLower (log 2 / log 3) 1`, OpenAI
Family 383 `OAISharpHigherABC 2 ↔ EffectiveABCHypothesis ↔ OpenAIClassicalABCVariantLt`, and
non-zero degree-`3` homogeneous `collatzDegenerateSubsumPoly`. -/
theorem openai_two_three_flint_hills_summability_and_sharp_higher_abc_bridge :
    (∀ x : ℝ, 2 * distNearestInt x ≤ |Real.sin (Real.pi * x)|) ∧
    (Summable (fun q : ℕ =>
      1 / ((q : ℝ) ^ 11 * distNearestInt ((q : ℝ) * (Real.log 2 / Real.log 3)))) ∧
    Summable (fun q : ℕ =>
      1 / ((q : ℝ) ^ 20 * Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3)) ^ 2))) ∧
    (oaiSimultaneousApproxLower (Real.log 2 / Real.log 3) 1 → ∀ η : ℝ, 0 < η →
      Summable (fun q : ℕ =>
        1 / ((q : ℝ) ^ (3 + η) * Real.sin (Real.pi * (q : ℝ) * (Real.log 2 / Real.log 3)) ^ 2))) ∧
    ((OAISharpHigherABC 2 ↔ EffectiveABCHypothesis) ∧
      (OAISharpHigherABC 2 ↔ OpenAIClassicalABCVariantLt)) ∧
    (collatzDegenerateSubsumPoly ≠ 0 ∧ collatzDegenerateSubsumPoly.IsHomogeneous 3) :=
  ⟨jordan_two_distNearestInt_le_abs_sin_pi,
   wu_kappa9_two_three_flint_hills_unconditional_summable,
   openai_flint_hills_sharp_two_three_summable,
   oai_sharpHigherABC_two_iff_effectiveABC,
   ⟨collatz_degenerate_subsum_poly_props.1, collatz_degenerate_subsum_poly_props.2.1⟩⟩

end

end CollatzAnalytic.OpenAITwoThreeFlintHillsAndSharpHigherABCCore

-- APAF Bioinformatics | OpenAITwoThreeFlintHillsAndSharpHigherABCCore.lean | Approved | 2026-12-16
