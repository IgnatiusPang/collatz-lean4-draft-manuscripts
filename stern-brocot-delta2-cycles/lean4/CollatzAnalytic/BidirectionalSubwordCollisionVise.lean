/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import CollatzAnalytic.BidirectionalEntropyHeight

namespace CollatzAnalytic.BidirectionalSubwordCollisionVise

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.SubshiftFreeSubwordVise
open CollatzAnalytic.UniformSpreadCycleExclusion
open CollatzAnalytic.LorenzBraidKnotRigidity
open CollatzAnalytic.MultiBlockTandemRunFiniteness
open CollatzAnalytic.CycleWordFoundations

/-- **Unconditional Superlinear Cycle Maximum Height Bound:**
1. `10526 / 10000 < 1 / binEntropy (Real.log 2 / Real.log 3)`.
2. For every primitive positive shortcut cycle (`2^S ≤ 3^m * (x_max + 2)`).
3. For every `ε > 0`, there exists `c_ε > 0` such that every primitive non-trivial positive
   Collatz cycle (`x₀ ∉ {1, 2}`) obeys
   `c_ε * (S : ℝ) ^ (1 / binEntropy (Real.log 2 / Real.log 3) - ε) ≤ (x_max : ℝ)`. -/
theorem unconditional_superlinear_cycle_max_height_bound :
    ((10526 / 10000 : ℝ) < 1 / binEntropy (Real.log 2 / Real.log 3)) ∧
    (∀ (S x₀ x_max : ℕ), 1 ≤ S → 1 ≤ x₀ →
      iterShortcut S x₀ = x₀ →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
      (∀ t < S, iterShortcut t x₀ ≤ x_max) →
      2 ^ S ≤ 3 ^ shortcutOnes (parityVec S x₀) * (x_max + 2)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ c_ε : ℝ, 0 < c_ε ∧
      ∀ (S x₀ x_max : ℕ), 1 ≤ S → 1 ≤ x₀ → ¬(x₀ = 1 ∨ x₀ = 2) →
        iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        (∀ t < S, iterShortcut t x₀ ≤ x_max) →
        c_ε * (S : ℝ) ^ (1 / binEntropy (Real.log 2 / Real.log 3) - ε) ≤ (x_max : ℝ)) := by
  have hH_bds := binEntropy_p0_bounds
  refine ⟨hH_bds.2, two_pow_le_three_pow_mul_max_add_two, ?_⟩
  intro ε hε
  set p₀ : ℝ := Real.log 2 / Real.log 3
  set h₀ : ℝ := binEntropy p₀
  have hH_pos : 0 < h₀ := hH_bds.1
  have hH_lt_1 : h₀ < 1 := by
    have : 1 < 1 / h₀ := lt_trans (by norm_num) hH_bds.2
    exact (one_lt_div hH_pos).mp this
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  by_cases hα_nonpos : 1 / h₀ - ε ≤ 0
  · refine ⟨1, by norm_num, fun S x₀ x_max hS hx _ _ _ hx_max => ?_⟩
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hrpow : (S : ℝ) ^ (1 / h₀ - ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 hα_nonpos
    have hxm1 : (1 : ℝ) ≤ (x_max : ℝ) := by
      exact_mod_cast le_trans hx (hx_max 0 hS)
    linarith
  · have hα_pos : 0 < 1 / h₀ - ε := lt_of_not_ge hα_nonpos
    set α : ℝ := 1 / h₀ - ε
    have hα_lt_2 : α < 2 := by
      have h1h : 1 / h₀ < 2 := by
        have hp0_gt : (1 / 2 : ℝ) < p₀ := by
          dsimp only [p₀]
          rw [lt_div_iff₀ hlog3_pos]
          have h23 : Real.log ((3 : ℝ) ^ 1) < Real.log ((2 : ℝ) ^ 2) :=
            Real.log_lt_log (by norm_num) (by norm_num)
          rw [Real.log_pow, Real.log_pow] at h23
          norm_num at h23; linarith only [h23]
        have hp0_lt : p₀ < 2 / 3 := by
          dsimp only [p₀]
          rw [div_lt_iff₀ hlog3_pos]
          have h23 : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
            Real.log_lt_log (by norm_num) (by norm_num)
          rw [Real.log_pow, Real.log_pow] at h23
          norm_num at h23; linarith only [h23]
        have hH_gt : binEntropy (2 / 3 : ℝ) < h₀ := by
          apply binEntropy_strictAntiOn
          · exact ⟨by linarith only [hp0_gt], by
              dsimp only [p₀]; rw [div_lt_one hlog3_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)⟩
          · exact ⟨by norm_num, by norm_num⟩
          · exact hp0_lt
        have hH23 : (1 / 2 : ℝ) < binEntropy (2 / 3 : ℝ) := by
          unfold binEntropy
          rw [lt_div_iff₀ hlog2_pos]
          have h1 : (1 / 2 : ℝ) * Real.log 2 < Real.log (3 / 2 : ℝ) := by
            have hl : Real.log ((2 : ℝ) ^ 1) < Real.log (((3 / 2 : ℝ)) ^ 2) :=
              Real.log_lt_log (by norm_num) (by norm_num)
            rw [Real.log_pow, Real.log_pow] at hl
            norm_num at hl; linarith only [hl]
          have h2 : Real.log (3 / 2 : ℝ) < -(2 / 3 : ℝ) * Real.log (2 / 3 : ℝ) -
              (1 - 2 / 3 : ℝ) * Real.log (1 - 2 / 3 : ℝ) := by
            have hinv1 : -Real.log (2 / 3 : ℝ) = Real.log (3 / 2 : ℝ) := by
              rw [← Real.log_inv]; norm_num
            have hinv2 : -Real.log (1 - 2 / 3 : ℝ) = Real.log 3 := by
              rw [show (1 - 2 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
            have h32 : Real.log (3 / 2 : ℝ) < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
            have heq : -(2 / 3 : ℝ) * Real.log (2 / 3 : ℝ) -
                (1 - 2 / 3 : ℝ) * Real.log (1 - 2 / 3 : ℝ) =
                (2 / 3 : ℝ) * Real.log (3 / 2 : ℝ) + (1 / 3 : ℝ) * Real.log 3 := by
              rw [show (2 / 3 : ℝ) * Real.log (3 / 2 : ℝ) = -(2 / 3 : ℝ) * Real.log (2 / 3 : ℝ) by
                rw [← hinv1]; ring, show (1 / 3 : ℝ) * Real.log 3 = -(1 - 2 / 3 : ℝ) * Real.log (1 - 2 / 3 : ℝ) by
                rw [← hinv2]; ring]
              ring
            linarith only [h32, heq]
          linarith only [h1, h2]
        have h12 : 1 / 2 < h₀ := lt_trans hH23 hH_gt
        rw [div_lt_iff₀ hH_pos]; linarith only [h12]
      linarith only [h1h, hε]
    have hp0_gt_half : (1 / 2 : ℝ) < p₀ := by
      dsimp only [p₀]
      rw [lt_div_iff₀ hlog3_pos]
      have h23 : Real.log ((3 : ℝ) ^ 1) < Real.log ((2 : ℝ) ^ 2) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at h23
      norm_num at h23; linarith only [h23]
    have hp0_lt_1 : p₀ < 1 := by
      dsimp only [p₀]; rw [div_lt_one hlog3_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
    -- Choose small parameters δ, δ', η > 0 so that ((1 - 2*η/p₀)*(1 - δ'))/(h₀ + δ) ≥ α
    have hcont : ContinuousAt binEntropy p₀ := by
      unfold binEntropy
      refine ContinuousAt.div_const ?_ _
      refine ContinuousAt.sub ?_ ?_
      · exact (continuousAt_id.neg).mul (Real.continuousAt_log (by linarith))
      · exact (continuousAt_const.sub continuousAt_id).mul
          ((Real.continuousAt_log (by linarith)).comp (continuousAt_const.sub continuousAt_id))
    have hgap_pos : 0 < 1 - α * h₀ := by
      have h1 : α * h₀ < (1 / h₀) * h₀ := mul_lt_mul_of_pos_right (by dsimp only [α]; linarith) hH_pos
      rw [one_div_mul_cancel hH_pos.ne'] at h1
      linarith
    set gap : ℝ := 1 - α * h₀
    set δ : ℝ := min 1 (gap / (4 * α))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hcont_iff := Metric.continuousAt_iff.mp hcont δ hδ_pos
    rcases hcont_iff with ⟨r_η, hrη_pos, hrη_bound⟩
    set η : ℝ := min ((p₀ - 1 / 2) / 4) (min (r_η / 3) (min (p₀ * gap / 8) (1 / 100)))
    have hη_pos : 0 < η := by
      dsimp only [η]
      refine lt_min (by linarith) (lt_min (by linarith) (lt_min (by positivity) (by norm_num)))
    have hη_half : 1 / 2 < p₀ - 2 * η := by
      have : η ≤ (p₀ - 1 / 2) / 4 := min_le_left _ _
      linarith
    have hη_cont : ∀ q : ℝ, p₀ - 2 * η ≤ q → q ≤ p₀ → binEntropy q ≤ h₀ + δ := by
      intro q hq1 hq2
      have hdist : dist q p₀ < r_η := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        have hle : η ≤ r_η / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      have hbd := hrη_bound hdist
      rw [Real.dist_eq] at hbd
      linarith [(abs_lt.mp hbd).2]
    set δ' : ℝ := min (1 / 4 : ℝ) (gap / 4)
    have hδ'_pos : 0 < δ' := lt_min (by norm_num) (by positivity)
    have hδ'_lt1 : δ' < 1 := by
      have : δ' ≤ 1 / 4 := min_le_left _ _; linarith
    have hgap_lt1 : gap < 1 := by
      dsimp only [gap]; nlinarith
    have hexp_ge_α : α ≤ ((p₀ - 2 * η) / p₀) * (1 - δ') / (h₀ + δ) := by
      have h1 : (p₀ - 2 * η) / p₀ = 1 - 2 * η / p₀ := by field_simp [hp0_gt_half.ne']
      have hη1 : 2 * η / p₀ ≤ gap / 4 := by
        have hle : η ≤ p₀ * gap / 8 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hδ1 : δ' ≤ gap / 4 := min_le_right _ _
      have hprod_ge : (1 - gap / 4) * (1 - gap / 4) ≤ ((p₀ - 2 * η) / p₀) * (1 - δ') := by
        rw [h1]
        exact mul_le_mul (by linarith only [hη1]) (by linarith only [hδ1])
          (by linarith only [hgap_lt1]) (by linarith only [hη1, hgap_lt1])
      have hprod2 : 1 - gap / 2 ≤ (1 - gap / 4) * (1 - gap / 4) := by
        have : (0 : ℝ) ≤ gap ^ 2 / 16 := by positivity
        linarith
      have hαδ : α * δ ≤ gap / 4 := by
        have hle : δ ≤ gap / (4 * α) := min_le_right _ _
        calc α * δ ≤ α * (gap / (4 * α)) := mul_le_mul_of_nonneg_left hle hα_pos.le
          _ = gap / 4 := by field_simp [hα_pos.ne']
      have hmain : α * (h₀ + δ) ≤ ((p₀ - 2 * η) / p₀) * (1 - δ') := by
        have h2 : α * (h₀ + δ) ≤ 1 - 3 * gap / 4 := by dsimp only [gap]; linarith
        linarith
      exact (le_div_iff₀ (by linarith)).mpr hmain
    -- Now pick explicit threshold S₀ ≥ 3
    have hlog_rpow : ∀ (r : ℝ) (x : ℝ), 0 < r → 1 ≤ x → Real.log x ≤ (1 / r) * x ^ r := by
      intro r x hr hx1
      have hx0 : 0 < x := by linarith
      have hpow_pos : 0 < x ^ r := Real.rpow_pos_of_pos hx0 r
      have hle := Real.log_le_sub_one_of_pos hpow_pos
      rw [Real.log_rpow hx0] at hle
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      linarith
    set A_L : ℝ := (1 - δ') / (Real.log 2 * (h₀ + δ))
    have hAL_pos : 0 < A_L := by dsimp only [A_L]; positivity
    set C_tail : ℝ := A_L * (2 / δ') + 1
    have hCtail_pos : 0 < C_tail := by dsimp only [C_tail]; positivity
    set S₁ : ℝ := (12 / (η * Real.log 3)) ^ 2 + 3
    set S₂ : ℝ := Real.exp (((2 / η + 3) * (h₀ + δ)) * Real.log 2 / (1 - δ')) + 3
    set S₃ : ℝ := (2 * A_L + 1) ^ 2 + 3
    set S₄ : ℝ := (2 * C_tail / η + 1) ^ (2 / δ') + 3
    set S₀_real : ℝ := max (max S₁ S₂) (max S₃ S₄)
    obtain ⟨S₀, hS0_ge⟩ := exists_nat_ge S₀_real
    have hS0_ge3 : 3 ≤ S₀ := by
      have h1 : (3 : ℝ) ≤ S₀_real := le_trans (by
          dsimp only [S₁]; linarith only [sq_nonneg (12 / (η * Real.log 3))])
        (le_trans (le_max_left _ _) (le_max_left _ _))
      exact_mod_cast le_trans h1 hS0_ge
    set c_ε : ℝ := min (1 / 3 : ℝ) (1 / (S₀ : ℝ) ^ 2)
    have hc_pos : 0 < c_ε := lt_min (by norm_num) (by positivity)
    refine ⟨c_ε, hc_pos, ?_⟩
    intro S x₀ x_max hS hx hnontriv hcyc hprim hx_max
    have hxm_ge1 : (1 : ℝ) ≤ (x_max : ℝ) := by exact_mod_cast le_trans hx (hx_max 0 hS)
    by_cases hsmall : S < S₀
    · have hS_le : (S : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hsmall.le
      have hS_pow : (S : ℝ) ^ α ≤ (S₀ : ℝ) ^ 2 := by
        have h1 : (S : ℝ) ^ α ≤ (S : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hS) hα_lt_2.le
        have h2 : (S : ℝ) ^ (2 : ℝ) ≤ (S₀ : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hS_le (by norm_num)
        simpa [Real.rpow_natCast] using le_trans h1 h2
      have hc_le : c_ε ≤ 1 / (S₀ : ℝ) ^ 2 := min_le_right _ _
      calc c_ε * (S : ℝ) ^ α
          ≤ (1 / (S₀ : ℝ) ^ 2) * (S₀ : ℝ) ^ 2 := by
            exact mul_le_mul hc_le hS_pow (by positivity) (by positivity)
        _ = 1 := by field_simp [Nat.cast_ne_zero.mpr (by omega : S₀ ≠ 0)]
        _ ≤ (x_max : ℝ) := hxm_ge1
    · have hS_ge_S0 : S₀ ≤ S := not_lt.mp hsmall
      have hS_ge_real : S₀_real ≤ (S : ℝ) := le_trans hS0_ge (by exact_mod_cast hS_ge_S0)
      by_cases hbig : S ^ 2 ≤ x_max
      · have hS_pow : (S : ℝ) ^ α ≤ (S : ℝ) ^ 2 := by
          have h1 : (S : ℝ) ^ α ≤ (S : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hS) hα_lt_2.le
          simpa using h1
        have hc_le : c_ε ≤ 1 / 3 := min_le_left _ _
        have hxm_R : (S : ℝ) ^ 2 ≤ (x_max : ℝ) := by exact_mod_cast hbig
        calc c_ε * (S : ℝ) ^ α ≤ 1 * (S : ℝ) ^ 2 :=
              mul_le_mul (by linarith) hS_pow (by positivity) (by norm_num)
          _ ≤ (x_max : ℝ) := by linarith
      · have hxm_lt : x_max < S ^ 2 := not_le.mp hbig
        have hS_ge_S1 : S₁ ≤ (S : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hS_ge_real
        have hS_ge_S2 : S₂ ≤ (S : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hS_ge_real
        have hS_ge_S3 : S₃ ≤ (S : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hS_ge_real
        have hS_ge_S4 : S₄ ≤ (S : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hS_ge_real
        have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
        have hS_ge3 : 3 ≤ S := le_trans hS0_ge3 hS_ge_S0
        set w := parityVec S x₀
        set m := shortcutOnes w
        have h2pow := two_pow_le_three_pow_mul_max_add_two S x₀ x_max hS hx hcyc hprim hx_max
        have h2pow_S2 : 2 ^ S ≤ 3 ^ m * (S ^ 2 + 2) := by
          have h1 : x_max + 2 ≤ S ^ 2 + 2 := by omega
          exact le_trans h2pow (Nat.mul_le_mul_left _ h1)
        have hm_lb : (p₀ - η / 2) * (S : ℝ) ≤ (m : ℝ) := by
          have hR : (2 : ℝ) ^ S ≤ (3 : ℝ) ^ m * ((S : ℝ) ^ 2 + 2) := by exact_mod_cast h2pow_S2
          have hl := Real.log_le_log (by positivity) hR
          rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
          have hS2_le : (S : ℝ) ^ 2 + 2 ≤ (S : ℝ) ^ 3 := by
            have hS3R : (3 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_ge3
            nlinarith
          have hlog_S2 : Real.log ((S : ℝ) ^ 2 + 2) ≤ 3 * Real.log (S : ℝ) := by
            have h := Real.log_le_log (by positivity) hS2_le
            rwa [Real.log_pow] at h
          have hlog_half : Real.log (S : ℝ) ≤ 2 * Real.sqrt (S : ℝ) := by
            have h := hlog_rpow (1 / 2) (S : ℝ) (by norm_num) (by exact_mod_cast hS)
            simpa [Real.sqrt_eq_rpow] using h
          have hsqrt_ge : 12 / (η * Real.log 3) ≤ Real.sqrt (S : ℝ) := by
            have h1 : (12 / (η * Real.log 3)) ^ 2 ≤ (S : ℝ) := by dsimp only [S₁] at hS_ge_S1; linarith
            rw [← Real.sqrt_sq (by positivity : 0 ≤ 12 / (η * Real.log 3))]
            exact Real.sqrt_le_sqrt h1
          have hdiv_err : 6 * Real.sqrt (S : ℝ) / ((S : ℝ) * Real.log 3) ≤ η / 2 := by
            have hsq : Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ) = (S : ℝ) := Real.mul_self_sqrt hS_posR.le
            have hsqrt_pos : 0 < Real.sqrt (S : ℝ) := Real.sqrt_pos.mpr hS_posR
            rw [div_le_iff₀ (mul_pos hS_posR hlog3_pos)]
            calc 6 * Real.sqrt (S : ℝ)
                ≤ (η / 2 * (Real.sqrt (S : ℝ) * Real.log 3)) * Real.sqrt (S : ℝ) := by
                  have hmul : 12 ≤ η * Real.log 3 * Real.sqrt (S : ℝ) := by
                    have h := (div_le_iff₀ (mul_pos hη_pos hlog3_pos)).mp hsqrt_ge
                    linarith only [h]
                  nlinarith only [hmul, hsqrt_pos]
              _ = (η / 2) * ((Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ)) * Real.log 3) := by ring
              _ = (η / 2) * ((S : ℝ) * Real.log 3) := by rw [hsq]
          have hfin : (S : ℝ) * Real.log 2 - 6 * Real.sqrt (S : ℝ) ≤ (m : ℝ) * Real.log 3 := by
            linarith only [hl, hlog_S2, hlog_half]
          have hfin2 := div_le_div_of_nonneg_right hfin hlog3_pos.le
          have heq1 : ((S : ℝ) * Real.log 2 - 6 * Real.sqrt (S : ℝ)) / Real.log 3 =
              p₀ * (S : ℝ) - (6 * Real.sqrt (S : ℝ) / ((S : ℝ) * Real.log 3)) * (S : ℝ) := by
            dsimp only [p₀]; field_simp [hlog3_pos.ne', hS_posR.ne']
          have heq2 : (m : ℝ) * Real.log 3 / Real.log 3 = (m : ℝ) := by field_simp [hlog3_pos.ne']
          rw [heq1, heq2] at hfin2
          have hmul_err : (6 * Real.sqrt (S : ℝ) / ((S : ℝ) * Real.log 3)) * (S : ℝ) ≤ (η / 2) * (S : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv_err hS_posR.le
          linarith only [hfin2, hmul_err]
        set L_real : ℝ := A_L * Real.log (S : ℝ)
        set L : ℕ := Nat.floor L_real
        have hL_real_ge : 2 / η + 3 ≤ L_real := by
          have hS2_le : Real.exp (((2 / η + 3) * (h₀ + δ)) * Real.log 2 / (1 - δ')) ≤ (S : ℝ) := by
            dsimp only [S₂] at hS_ge_S2; linarith
          have hl := Real.log_le_log (Real.exp_pos _) hS2_le
          rw [Real.log_exp] at hl
          dsimp only [L_real, A_L]
          rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hlog2_pos (by linarith))]
          have h1 : (2 / η + 3) * (Real.log 2 * (h₀ + δ)) ≤ (1 - δ') * Real.log (S : ℝ) := by
            have h2 := (div_le_iff₀ (by linarith : 0 < 1 - δ')).mp hl
            linarith
          exact h1
        have hL_ge : 2 / η + 2 ≤ (L : ℝ) := by
          have h1 : L_real - 1 < (L : ℝ) := Nat.sub_one_lt_floor L_real
          linarith
        have hL_le : (L : ℝ) ≤ L_real := Nat.floor_le (by positivity)
        have hL_ge2 : 2 ≤ L := by
          have h2 : (2 : ℝ) ≤ (L : ℝ) := by linarith [show 0 < 2 / η by positivity]
          exact_mod_cast h2
        have hL_lt_S : L < S := by
          have hlog_half : Real.log (S : ℝ) ≤ 2 * Real.sqrt (S : ℝ) := by
            have h := hlog_rpow (1 / 2) (S : ℝ) (by norm_num) (by exact_mod_cast hS)
            simpa [Real.sqrt_eq_rpow] using h
          have hsqrt_gt : 2 * A_L < Real.sqrt (S : ℝ) := by
            have h1 : (2 * A_L + 1) ^ 2 ≤ (S : ℝ) := by dsimp only [S₃] at hS_ge_S3; linarith
            have h2 : 2 * A_L + 1 ≤ Real.sqrt (S : ℝ) := by
              rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * A_L + 1)]
              exact Real.sqrt_le_sqrt h1
            linarith
          have hLR_lt : (L : ℝ) < (S : ℝ) := by
            calc (L : ℝ) ≤ A_L * Real.log (S : ℝ) := hL_le
              _ ≤ A_L * (2 * Real.sqrt (S : ℝ)) := mul_le_mul_of_nonneg_left hlog_half hAL_pos.le
              _ = (2 * A_L) * Real.sqrt (S : ℝ) := by ring
              _ < Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ) :=
                  mul_lt_mul_of_pos_right hsqrt_gt (Real.sqrt_pos.mpr hS_posR)
              _ = (S : ℝ) := Real.mul_self_sqrt hS_posR.le
          exact_mod_cast hLR_lt
        set M₀ : ℕ := Nat.floor ((p₀ - η) * (L : ℝ))
        have hM0_le_real : (M₀ : ℝ) ≤ (p₀ - η) * (L : ℝ) := Nat.floor_le (by
          have : 0 ≤ p₀ - η := by linarith only [hη_half, hη_pos]
          positivity)
        have hM0_ge_real : (p₀ - 2 * η) * (L : ℝ) ≤ (M₀ : ℝ) := by
          have h1 : (p₀ - η) * (L : ℝ) - 1 < (M₀ : ℝ) := Nat.sub_one_lt_floor _
          have h2 : 1 ≤ η * (L : ℝ) := by
            have : 2 / η ≤ (L : ℝ) := by linarith only [hL_ge]
            have := mul_le_mul_of_nonneg_left this hη_pos.le
            have heq : η * (2 / η) = 2 := by field_simp [hη_pos.ne']
            linarith only [this, heq]
          linarith only [h1, h2]
        have hM0_lt_L : M₀ < L := by
          have h1 : (M₀ : ℝ) < (L : ℝ) := by
            have : p₀ - η < 1 := by linarith only [hp0_lt_1, hη_pos]
            calc (M₀ : ℝ) ≤ (p₀ - η) * (L : ℝ) := hM0_le_real
              _ < 1 * (L : ℝ) := mul_lt_mul_of_pos_right this (by exact_mod_cast (by omega : 0 < L))
              _ = (L : ℝ) := one_mul _
          exact_mod_cast h1
        have hM0_half : L ≤ 2 * M₀ := by
          have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
          have hmul : (1 / 2 : ℝ) * (L : ℝ) ≤ (p₀ - 2 * η) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right hη_half.le hL_posR.le
          have h1 : (L : ℝ) ≤ 2 * (M₀ : ℝ) := by linarith only [hmul, hM0_ge_real]
          exact_mod_cast h1
        have hM0_pos : 1 ≤ M₀ := by omega
        have hbin_le : binEntropy ((M₀ : ℝ) / (L : ℝ)) ≤ h₀ + δ := by
          apply hη_cont
          · rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < L))]
            exact hM0_ge_real
          · rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < L))]
            calc (M₀ : ℝ) ≤ (p₀ - η) * (L : ℝ) := hM0_le_real
              _ ≤ p₀ * (L : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hη_pos]) (Nat.cast_nonneg _)
        have hchoose_sum : (∑ M ∈ Finset.Icc M₀ L, Nat.choose L M : ℝ) ≤
            ((L : ℝ) + 1) * (S : ℝ) ^ (1 - δ') := by
          have h1 : (∑ M ∈ Finset.Icc M₀ L, Nat.choose L M : ℝ) ≤
              ((L : ℝ) + 1) * (Nat.choose L M₀ : ℝ) := by
            exact_mod_cast sum_Icc_choose_le L M₀ hM0_lt_L.le hM0_half
          have h2 : (Nat.choose L M₀ : ℝ) ≤
              Real.exp ((L : ℝ) * binEntropy ((M₀ : ℝ) / (L : ℝ)) * Real.log 2) :=
            choose_le_two_pow_binEntropy L M₀ hM0_pos hM0_lt_L
          have h3 : Real.exp ((L : ℝ) * binEntropy ((M₀ : ℝ) / (L : ℝ)) * Real.log 2) ≤
              Real.exp ((L : ℝ) * (h₀ + δ) * Real.log 2) := by
            apply Real.exp_le_exp.mpr
            apply mul_le_mul_of_nonneg_right _ hlog2_pos.le
            exact mul_le_mul_of_nonneg_left hbin_le (Nat.cast_nonneg _)
          have h4 : Real.exp ((L : ℝ) * (h₀ + δ) * Real.log 2) ≤ (S : ℝ) ^ (1 - δ') := by
            rw [Real.rpow_def_of_pos hS_posR]
            apply Real.exp_le_exp.mpr
            have hstep : (L : ℝ) * (h₀ + δ) * Real.log 2 ≤ (A_L * Real.log (S : ℝ)) * (h₀ + δ) * Real.log 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hL_le (by linarith only [hH_pos, hδ_pos])) hlog2_pos.le
            have heq : (A_L * Real.log (S : ℝ)) * (h₀ + δ) * Real.log 2 = Real.log (S : ℝ) * (1 - δ') := by
              dsimp only [A_L]; field_simp [hlog2_pos.ne', (by linarith only [hH_pos, hδ_pos] : h₀ + δ ≠ 0)]
            linarith only [hstep, heq]
          exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 (le_trans h3 h4)) (by positivity))
        have hL1_le : (L : ℝ) + 1 ≤ C_tail * (S : ℝ) ^ (δ' / 2) := by
          have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
          have hlog_δ : Real.log (S : ℝ) ≤ (2 / δ') * (S : ℝ) ^ (δ' / 2) := by
            have h := hlog_rpow (δ' / 2) (S : ℝ) (by positivity) hS_ge1
            simpa [one_div_div] using h
          have hrpow_ge1 : 1 ≤ (S : ℝ) ^ (δ' / 2) := Real.one_le_rpow hS_ge1 (by positivity)
          dsimp only [C_tail]
          calc (L : ℝ) + 1 ≤ A_L * Real.log (S : ℝ) + 1 := by linarith only [hL_le]
            _ ≤ A_L * ((2 / δ') * (S : ℝ) ^ (δ' / 2)) + 1 * (S : ℝ) ^ (δ' / 2) := by
                have hALm := mul_le_mul_of_nonneg_left hlog_δ hAL_pos.le
                linarith only [hALm, hrpow_ge1]
            _ = (A_L * (2 / δ') + 1) * (S : ℝ) ^ (δ' / 2) := by ring
        have hS4_lt : C_tail < (η / 2) * (S : ℝ) ^ (δ' / 2) := by
          have h1 : (2 * C_tail / η + 1) ^ (2 / δ') ≤ (S : ℝ) := by dsimp only [S₄] at hS_ge_S4; linarith only [hS_ge_S4]
          have h2 : ((2 * C_tail / η + 1) ^ (2 / δ')) ^ (δ' / 2) ≤ (S : ℝ) ^ (δ' / 2) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
          rw [← Real.rpow_mul (by positivity), show (2 / δ') * (δ' / 2) = 1 by field_simp [hδ'_pos.ne'],
            Real.rpow_one] at h2
          have h3 : 2 * C_tail / η < (S : ℝ) ^ (δ' / 2) := by linarith only [h2]
          have h4 := (div_lt_iff₀ hη_pos).mp h3
          linarith only [h4]
        have htail_lt : ((L : ℝ) * ∑ M ∈ Finset.Icc M₀ L, (Nat.choose L M : ℝ)) <
            (η / 2) * (L : ℝ) * (S : ℝ) := by
          have hrpow_mul : (S : ℝ) ^ (δ' / 2) * (S : ℝ) ^ (1 - δ') ≤ (S : ℝ) ^ (1 - δ' / 2) := by
            rw [← Real.rpow_add hS_posR]
            apply le_of_eq; congr 1; ring
          have hprod_S : (S : ℝ) ^ (δ' / 2) * (S : ℝ) ^ (1 - δ' / 2) = (S : ℝ) := by
            rw [← Real.rpow_add hS_posR, show δ' / 2 + (1 - δ' / 2) = 1 by ring, Real.rpow_one]
          have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
          calc (L : ℝ) * ∑ M ∈ Finset.Icc M₀ L, (Nat.choose L M : ℝ)
              ≤ (L : ℝ) * (((L : ℝ) + 1) * (S : ℝ) ^ (1 - δ')) :=
                  mul_le_mul_of_nonneg_left hchoose_sum hL_posR.le
            _ ≤ (L : ℝ) * ((C_tail * (S : ℝ) ^ (δ' / 2)) * (S : ℝ) ^ (1 - δ')) := by
                  apply mul_le_mul_of_nonneg_left _ hL_posR.le
                  exact mul_le_mul_of_nonneg_right hL1_le (by positivity)
            _ = (L : ℝ) * (C_tail * ((S : ℝ) ^ (δ' / 2) * (S : ℝ) ^ (1 - δ'))) := by ring
            _ ≤ (L : ℝ) * (C_tail * (S : ℝ) ^ (1 - δ' / 2)) := by
                  apply mul_le_mul_of_nonneg_left _ hL_posR.le
                  exact mul_le_mul_of_nonneg_left hrpow_mul hCtail_pos.le
            _ < (L : ℝ) * (((η / 2) * (S : ℝ) ^ (δ' / 2)) * (S : ℝ) ^ (1 - δ' / 2)) := by
                  apply mul_lt_mul_of_pos_left _ hL_posR
                  exact mul_lt_mul_of_pos_right hS4_lt (Real.rpow_pos_of_pos hS_posR _)
            _ = (η / 2) * (L : ℝ) * ((S : ℝ) ^ (δ' / 2) * (S : ℝ) ^ (1 - δ' / 2)) := by ring
            _ = (η / 2) * (L : ℝ) * (S : ℝ) := by rw [hprod_S]
        have hpig_cond : (M₀ - 1) * S + L * ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M < L * m := by
          have hpig_real : ((M₀ - 1 : ℕ) : ℝ) * (S : ℝ) +
              (L : ℝ) * ∑ M ∈ Finset.Icc M₀ L, (Nat.choose L M : ℝ) < (L : ℝ) * (m : ℝ) := by
            have hM0_sub : ((M₀ - 1 : ℕ) : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast Nat.sub_le M₀ 1
            have h1 : ((M₀ - 1 : ℕ) : ℝ) * (S : ℝ) ≤ (p₀ - η) * (L : ℝ) * (S : ℝ) := by
              calc ((M₀ - 1 : ℕ) : ℝ) * (S : ℝ) ≤ (M₀ : ℝ) * (S : ℝ) :=
                    mul_le_mul_of_nonneg_right hM0_sub hS_posR.le
                _ ≤ ((p₀ - η) * (L : ℝ)) * (S : ℝ) :=
                    mul_le_mul_of_nonneg_right hM0_le_real hS_posR.le
                _ = (p₀ - η) * (L : ℝ) * (S : ℝ) := by ring
            have h2 : (p₀ - η / 2) * (L : ℝ) * (S : ℝ) ≤ (L : ℝ) * (m : ℝ) := by
              have hLm := mul_le_mul_of_nonneg_left hm_lb (Nat.cast_nonneg L)
              linarith only [hLm]
            linarith only [h1, h2, htail_lt]
          have hpig_cast : (((M₀ - 1) * S + L * ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M : ℕ) : ℝ) <
              ((L * m : ℕ) : ℝ) := by
            push_cast; exact hpig_real
          exact_mod_cast hpig_cast
        have hw_len : w.length = S := parityVec_length S x₀
        obtain ⟨t₁, t₂, ht1, ht2, hne, hsub_eq, hones_ge⟩ :=
          adversarial_weight_shell_entropy_pigeonhole.2 w L M₀ (by rw [hw_len]; exact hS)
            hM0_lt_L.le (by rwa [hw_len])
        rw [hw_len] at ht1 ht2
        set t₁' := (t₁ + L) % S
        set t₂' := (t₂ + L) % S
        have ht1' : t₁' < S := Nat.mod_lt _ hS
        have ht2' : t₂' < S := Nat.mod_lt _ hS
        have hne' : t₁' ≠ t₂' := add_mod_ne_add_mod t₁ t₂ L S ht1 ht2 hne
        set w_past := cyclicSubword w t₁ L
        have hP : w_past.length = L := cyclicSubword_length w t₁ L
        have hmod_cyc : ∀ a b, a % S = b % S → cyclicSubword w a L = cyclicSubword w b L := by
          intro a b hab
          unfold cyclicSubword
          congr 1; funext j
          rw [hw_len, Nat.add_mod, hab, ← Nat.add_mod]
        have hpast1 : cyclicSubword w (t₁' + L * S - L) L = w_past := by
          apply hmod_cyc
          rw [mod_sub_add_cancel_left t₁ L S hS, Nat.mod_eq_of_lt ht1]
        have hpast2 : cyclicSubword w (t₂' + L * S - L) L = w_past := by
          rw [hsub_eq]
          apply hmod_cyc
          rw [mod_sub_add_cancel_left t₂ L S hS, Nat.mod_eq_of_lt ht2]
        have hfut1 : cyclicSubword w t₁' 0 = [] := rfl
        have hfut2 : cyclicSubword w t₂' 0 = [] := rfl
        have hcol := distinct_cycle_states_bidirectional_collision_floor S x₀ L 0 t₁' t₂' x_max
          hS hx hcyc hprim ht1' ht2' hne' hx_max w_past [] hP rfl hpast1 hpast2 hfut1 hfut2
        have h3M0_lt : 3 ^ M₀ < x_max := by
          have h1 : 3 ^ M₀ ≤ 2 ^ 0 * 3 ^ shortcutOnes w_past := by
            rw [pow_zero, one_mul]; exact Nat.pow_le_pow_right (by decide) hones_ge
          exact lt_of_le_of_lt h1 (lt_of_lt_of_le hcol.1 hcol.2)
        have h3M0_ge : (1 / 3 : ℝ) * (S : ℝ) ^ α ≤ (3 : ℝ) ^ M₀ :=
          one_third_rpow_le_three_pow S L M₀ α p₀ η δ' h₀ δ L_real A_L
            hS rfl rfl rfl hH_pos hδ_pos hη_half hp0_lt_1 hη_pos
            hM0_ge_real (Nat.sub_one_lt_floor L_real).le hexp_ge_α
        have hxm_gt : (3 : ℝ) ^ M₀ < (x_max : ℝ) := by exact_mod_cast h3M0_lt
        have hc_le : c_ε ≤ 1 / 3 := min_le_left _ _
        have hc_mul : c_ε * (S : ℝ) ^ α ≤ (1 / 3 : ℝ) * (S : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right hc_le (by positivity)
        linarith only [h3M0_ge, hxm_gt, hc_mul]

/-! ## 5. Witt-Frobenius `(ZMod (2^k))[X]` Terras Equivalence Barrier -/

/-- **Witt-Frobenius `ZMod (2^k)` Polynomial Terras Equivalence Barrier:**
1. Over `ZMod (2^k)` for every `k : ℕ`, `(Polynomial.C 2 - Polynomial.X) ∣ P ↔ P.eval 2 = 0`.
2. On `wEvader65Short`, `shortcutWordDrift wEvader65Short % 2 = 1`, while `1915` obeys
   `(2 : ℤ)^13 ∣ ((3^41 - 2^65) * 1915 + d65)` and `¬ ((2 : ℤ)^14 ∣ ((3^41 - 2^65) * 1915 + d65))`. -/
theorem witt_frobenius_mod_two_pow_terras_equivalence_barrier :
    (∀ (k : ℕ) (P : Polynomial (ZMod (2 ^ k))),
      (Polynomial.C (2 : ZMod (2 ^ k)) - Polynomial.X) ∣ P ↔ P.eval 2 = 0) ∧
    shortcutWordDrift wEvader65Short % 2 = 1 ∧
    (2 : ℤ) ^ 13 ∣ (((3 : ℤ) ^ 41 - (2 : ℤ) ^ 65) * 1915 +
      (shortcutWordDrift wEvader65Short : ℤ)) ∧
    ¬ ((2 : ℤ) ^ 14 ∣ (((3 : ℤ) ^ 41 - (2 : ℤ) ^ 65) * 1915 +
      (shortcutWordDrift wEvader65Short : ℤ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k P
    have hneg : -(Polynomial.C (2 : ZMod (2 ^ k)) - Polynomial.X) =
        Polynomial.X - Polynomial.C (2 : ZMod (2 ^ k)) := by ring
    rw [← neg_dvd, hneg, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
  · have hd : shortcutWordDrift wEvader65Short = (fastOnesDrift wEvader65Short).2 :=
      (congrArg Prod.snd (fastOnesDrift_eq wEvader65Short)).symm
    rw [hd]; decide
  · have hd : shortcutWordDrift wEvader65Short = (fastOnesDrift wEvader65Short).2 :=
      (congrArg Prod.snd (fastOnesDrift_eq wEvader65Short)).symm
    rw [hd]; set_option exponentiation.threshold 256 in decide
  · have hd : shortcutWordDrift wEvader65Short = (fastOnesDrift wEvader65Short).2 :=
      (congrArg Prod.snd (fastOnesDrift_eq wEvader65Short)).symm
    rw [hd]; set_option exponentiation.threshold 256 in decide

end CollatzAnalytic.BidirectionalSubwordCollisionVise

