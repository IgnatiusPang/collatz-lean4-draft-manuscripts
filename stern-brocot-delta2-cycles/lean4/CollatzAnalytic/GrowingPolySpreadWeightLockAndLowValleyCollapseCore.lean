/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.RisingRunPeakAndUnconditionalPolyValleyMultiplicityBase
import CollatzAnalytic.DualArcTallExcursionPinskerCollapseCore

/-!
# Growing Polynomial Spread Weight Lock & `β = 1/32` Low-Valley Collapse (`Track 53A-I` Part 2)

Extends `ArbitrarySpreadWeightLockAndBandSplitHarmonicBase` (`#373`) across `0 ≤ β ≤ 1/32`:
tangent corridor `growing_poly_spread_beta_32_tangent_corridor_cert`, subword lock
`growing_spread_subword_weight_lock`, all-slice `all_slice_growing_poly_spread_superlinear_weight_lock`,
and `kappa_one_plus_eps_growing_spread_forces_power_valleys`.
-/

namespace CollatzAnalytic.GrowingPolySpreadWeightLockAndLowValleyCollapseCore

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.SharpEntropyValleyAndCarryModes
open CollatzAnalytic.SyracusePolyBoxDiscrepancyLock
open CollatzAnalytic.DiscrepancyRepetitionPinch
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.TwoBucketPairCarryForcing
open CollatzAnalytic.ArbitrarySpreadWeightLockAndBandSplitHarmonicBase
open CollatzAnalytic.DualArcTallExcursionPinskerCollapseCore

/-! ## 1. Rational Enclosures & Certified `β = 1 / 32` Tangent-Line Corridor -/

private lemma gpwl_p0_bounds :
    (306 / 485 : ℝ) < Real.log 2 / Real.log 3 ∧ Real.log 2 / Real.log 3 < (53 / 84 : ℝ) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · have hq : (3 : ℝ) ^ 19 / (2 : ℝ) ^ 30 < 1082441 / 1000000 := by norm_num
    have hq2 : ((3 : ℝ) ^ 19 / (2 : ℝ) ^ 30) ^ 2 < 117168 / 100000 := (pow_lt_pow_left₀ hq (by positivity) (by decide)).trans (by norm_num)
    have hq4 : ((3 : ℝ) ^ 19 / (2 : ℝ) ^ 30) ^ 4 < 137284 / 100000 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]; exact (pow_lt_pow_left₀ hq2 (by positivity) (by decide)).trans (by norm_num)
    have hq8 : ((3 : ℝ) ^ 19 / (2 : ℝ) ^ 30) ^ 8 < 188470 / 100000 := by rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul]; exact (pow_lt_pow_left₀ hq4 (by positivity) (by decide)).trans (by norm_num)
    have hq16 : ((3 : ℝ) ^ 19 / (2 : ℝ) ^ 30) ^ 16 < 35521 / 10000 := by rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul]; exact (pow_lt_pow_left₀ hq8 (by positivity) (by decide)).trans (by norm_num)
    have hprod_lt1 : ((3 : ℝ) ^ 19 / (2 : ℝ) ^ 30) ^ 16 * ((3 : ℝ) ^ 2 / (2 : ℝ) ^ 5) < 1 := by
      have : (3 : ℝ) ^ 2 / (2 : ℝ) ^ 5 = 9 / 32 := by norm_num
      nlinarith
    have hlog := Real.log_neg (by positivity) hprod_lt1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    exact (div_lt_div_iff₀ (by norm_num) hl3).mpr (by push_cast at hlog; linarith)
  · have hlt := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 84 < (3 : ℝ) ^ 53)
    rw [Real.log_pow, Real.log_pow] at hlt; exact (div_lt_div_iff₀ hl3 (by norm_num)).mpr (by push_cast at hlt; linarith)

private lemma gpwl_abs_binEntropyDeriv_bounds :
    (3 / 4 : ℝ) < |binEntropyDeriv (Real.log 2 / Real.log 3)| ∧
    |binEntropyDeriv (Real.log 2 / Real.log 3)| < (24 / 31 : ℝ) := by
  set p₀ := Real.log 2 / Real.log 3
  have hp := p0_between_half_and_one
  have hp_rat := gpwl_p0_bounds
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp_ne : p₀ ≠ 0 := by linarith [hp.1]
  have h1p_pos : 0 < 1 - p₀ := by linarith [hp.2]
  have habs : |binEntropyDeriv p₀| = Real.log (p₀ / (1 - p₀)) / Real.log 2 := by
    rw [abs_of_neg binEntropyDeriv_p0_neg]; unfold binEntropyDeriv
    rw [Real.log_div hp_ne h1p_pos.ne']; ring
  rw [habs]; constructor
  · have hratio_gt : (306 / 179 : ℝ) < p₀ / (1 - p₀) := by rw [lt_div_iff₀ h1p_pos]; nlinarith [hp_rat.1]
    have hpow : (2 : ℝ) ^ 3 < (306 / 179 : ℝ) ^ 4 := by norm_num
    have hl := Real.log_lt_log (by positivity) (hpow.trans (pow_lt_pow_left₀ hratio_gt (by positivity) (by decide)))
    rw [Real.log_pow, Real.log_pow] at hl
    exact (div_lt_div_iff₀ (by norm_num) hl2).mpr (by push_cast at hl; linarith)
  · have hratio_lt : p₀ / (1 - p₀) < (53 / 31 : ℝ) := by rw [div_lt_iff₀ h1p_pos]; nlinarith [hp_rat.2]
    have hpow : (53 / 31 : ℝ) ^ 31 < (2 : ℝ) ^ 24 := by norm_num
    have hl := Real.log_lt_log (by positivity) ((pow_lt_pow_left₀ hratio_lt (by positivity) (by decide)).trans hpow)
    rw [Real.log_pow, Real.log_pow] at hl
    exact (div_lt_div_iff₀ hl2 (by norm_num)).mpr (by push_cast at hl; linarith)

/-- **Certified `β = 1 / 32` Tangent-Line Corridor (`Track 53A-I`):** -/
theorem growing_poly_spread_beta_32_tangent_corridor_cert :
    let p₀ := Real.log 2 / Real.log 3
    (306 / 485 : ℝ) < p₀ ∧ p₀ < (53 / 84 : ℝ) ∧ |binEntropyDeriv p₀| < (24 / 31 : ℝ) ∧
    p₀ * |binEntropyDeriv p₀| < (106 / 217 : ℝ) ∧ binEntropy p₀ < (19 / 20 : ℝ) ∧
    (1 / 32 : ℝ) < (1 - binEntropy p₀) / (binEntropy p₀ + p₀ * |binEntropyDeriv p₀|) ∧
    (1 + (1 / 32 : ℝ)) * binEntropy p₀ + (1 / 32 : ℝ) * p₀ * |binEntropyDeriv p₀| < (995 / 1000 : ℝ) ∧
    (10053 / 10000 : ℝ) < (1 - (1 / 32 : ℝ) * p₀ * |binEntropyDeriv p₀|) / binEntropy p₀ - (1 / 32 : ℝ) := by
  intro p₀
  have hp := gpwl_p0_bounds; have hd := gpwl_abs_binEntropyDeriv_bounds
  have hh_lo : (18 / 19 : ℝ) < binEntropy p₀ := two_bucket_low_switch_strict_subentropy_bound.1.2
  have hh_hi : binEntropy p₀ < 19 / 20 := dyadic_shell_strict_valley_exact_binEntropy_bound.1
  have hprod : p₀ * |binEntropyDeriv p₀| < 106 / 217 := by nlinarith [hp.1, hp.2, hd.1, hd.2]
  have hden_pos : 0 < binEntropy p₀ + p₀ * |binEntropyDeriv p₀| := by positivity
  have hbeta : (1 / 32 : ℝ) < (1 - binEntropy p₀) / (binEntropy p₀ + p₀ * |binEntropyDeriv p₀|) := by rw [lt_div_iff₀ hden_pos]; nlinarith
  have hsub : (1 + (1 / 32 : ℝ)) * binEntropy p₀ + (1 / 32 : ℝ) * p₀ * |binEntropyDeriv p₀| < 995 / 1000 := by nlinarith
  have hxlow : (10053 / 10000 : ℝ) < (1 - (1 / 32 : ℝ) * p₀ * |binEntropyDeriv p₀|) / binEntropy p₀ - 1 / 32 := by
    have hsum : (10053 / 10000 : ℝ) + 1 / 32 < (1 - (1 / 32 : ℝ) * p₀ * |binEntropyDeriv p₀|) / binEntropy p₀ := by rw [lt_div_iff₀ (by linarith)]; nlinarith
    linarith
  exact ⟨hp.1, hp.2, hd.2, hprod, hh_hi, hbeta, hsub, hxlow⟩

/-! ## 2. Subword Weight Lock & Growing Polynomial-Spread `c₁ S^α ≤ x_low` -/

/-- Shared trajectory product upper bound `(2 : ℝ)^k * x_k ≤ (3 * (1 + 1/(3*x_low)))^A * x₀`. -/
lemma pow_two_iterShortcut_le_prod (x_low : ℕ) (hx_low : 1 ≤ x_low) :
    ∀ k x₀ : ℕ, (∀ j < k, x_low ≤ iterShortcut j x₀) →
      (2 : ℝ) ^ k * (iterShortcut k x₀ : ℝ) ≤
        (3 : ℝ) ^ shortcutOnes (parityVec k x₀) *
          (1 + 1 / (3 * (x_low : ℝ))) ^ shortcutOnes (parityVec k x₀) * (x₀ : ℝ) := by
  intro k; induction k with
  | zero => intro x₀ _; simp [iterShortcut, parityVec, shortcutOnes]
  | succ k ih =>
      intro x₀ hbd
      have ihk := ih (shortcutStep x₀) fun j hj => hbd (j + 1) (by omega)
      change (2 : ℝ) ^ (k + 1) * (iterShortcut k (shortcutStep x₀) : ℝ) ≤ _
      by_cases hodd : x₀ % 2 = 1
      · have hstep : (2 : ℝ) * (shortcutStep x₀ : ℝ) = 3 * (x₀ : ℝ) + 1 := by
          unfold shortcutStep; simp [show x₀ % 2 ≠ 0 by omega]
          exact_mod_cast (by omega : 2 * ((3 * x₀ + 1) / 2) = 3 * x₀ + 1)
        have hone : shortcutOnes (parityVec (k + 1) x₀) = shortcutOnes (parityVec k (shortcutStep x₀)) + 1 := by
          simp [parityVec, hodd, shortcutOnes, add_comm]
        have hx₀_ge : (x_low : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast hbd 0 (Nat.succ_pos k)
        have hstep_le : (2 : ℝ) * (shortcutStep x₀ : ℝ) ≤ (3 : ℝ) * (1 + 1 / (3 * (x_low : ℝ))) * (x₀ : ℝ) := by
          have h1x : (1 : ℝ) ≤ (x₀ : ℝ) / (x_low : ℝ) := (one_le_div (by positivity)).mpr hx₀_ge
          calc (2 : ℝ) * (shortcutStep x₀ : ℝ) = 3 * (x₀ : ℝ) + 1 := hstep
            _ ≤ 3 * (x₀ : ℝ) + (x₀ : ℝ) / (x_low : ℝ) := by linarith
            _ = (3 : ℝ) * (1 + 1 / (3 * (x_low : ℝ))) * (x₀ : ℝ) := by field_simp [(by positivity : (x_low : ℝ) ≠ 0)]
        calc (2 : ℝ) ^ (k + 1) * (iterShortcut k (shortcutStep x₀) : ℝ)
            = 2 * ((2 : ℝ) ^ k * (iterShortcut k (shortcutStep x₀) : ℝ)) := by rw [pow_succ']; ring
          _ ≤ 2 * ((3 : ℝ) ^ shortcutOnes (parityVec k (shortcutStep x₀)) *
                (1 + 1 / (3 * (x_low : ℝ))) ^ shortcutOnes (parityVec k (shortcutStep x₀)) * (shortcutStep x₀ : ℝ)) := by linarith
          _ = (3 : ℝ) ^ shortcutOnes (parityVec k (shortcutStep x₀)) *
                (1 + 1 / (3 * (x_low : ℝ))) ^ shortcutOnes (parityVec k (shortcutStep x₀)) * (2 * (shortcutStep x₀ : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hstep_le (by positivity) |>.trans_eq (by rw [hone, pow_succ, pow_succ]; ring)
      · have hstep : (2 : ℝ) * (shortcutStep x₀ : ℝ) = (x₀ : ℝ) := by
          unfold shortcutStep; simp [show x₀ % 2 = 0 by omega]
          exact_mod_cast (by omega : 2 * (x₀ / 2) = x₀)
        have hzero : shortcutOnes (parityVec (k + 1) x₀) = shortcutOnes (parityVec k (shortcutStep x₀)) := by
          simp [parityVec, show (x₀ % 2 == 1) = false by simp [hodd], shortcutOnes]
        calc (2 : ℝ) ^ (k + 1) * (iterShortcut k (shortcutStep x₀) : ℝ)
            = 2 * ((2 : ℝ) ^ k * (iterShortcut k (shortcutStep x₀) : ℝ)) := by rw [pow_succ']; ring
          _ ≤ 2 * ((3 : ℝ) ^ shortcutOnes (parityVec k (shortcutStep x₀)) *
                (1 + 1 / (3 * (x_low : ℝ))) ^ shortcutOnes (parityVec k (shortcutStep x₀)) * (shortcutStep x₀ : ℝ)) := by linarith
          _ = (3 : ℝ) ^ shortcutOnes (parityVec k (shortcutStep x₀)) *
                (1 + 1 / (3 * (x_low : ℝ))) ^ shortcutOnes (parityVec k (shortcutStep x₀)) * (2 * (shortcutStep x₀ : ℝ)) := by ring
          _ = _ := by rw [hzero, hstep]

private lemma gpwl_shortcutOnes_le_length (w : List Bool) : shortcutOnes w ≤ w.length := by
  induction w with
  | nil => simp [shortcutOnes]
  | cons b ws ih => cases b <;> simp [shortcutOnes] <;> omega

/-- **Growing-Spread Subword Weight Lock (`Track 53A-I`):** -/
theorem growing_spread_subword_weight_lock {C_sp β : ℝ} (hCsp : 2 ≤ C_sp) (_hβ : 0 ≤ β)
    {S k x₀ x_low : ℕ} (hS : 1 ≤ S) (hx : 3 ≤ x_low) (hk : k ≤ 3 * x_low)
    (hbd : ∀ j ≤ k, x_low ≤ iterShortcut j x₀ ∧ (iterShortcut j x₀ : ℝ) ≤ C_sp * (S : ℝ) ^ β * (x_low : ℝ)) :
    let A := shortcutOnes (parityVec k x₀); let p₀ := Real.log 2 / Real.log 3
    |(A : ℝ) - p₀ * (k : ℝ)| ≤ β * p₀ * (Real.log (S : ℝ) / Real.log 2) + Real.log C_sp / Real.log 3 + 1 := by
  intro A p₀
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num); have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx0_lo : x_low ≤ x₀ := (hbd 0 (Nat.zero_le k)).1; have hxk_hi := (hbd k le_rfl).2
  have hx0_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hC_pos : 0 < C_sp := by linarith
  have hupper : (A : ℝ) ≤ p₀ * (k : ℝ) + β * p₀ * (Real.log (S : ℝ) / Real.log 2) + Real.log C_sp / Real.log 3 := by
    have hdiophR : (3 : ℝ) ^ A * (x₀ : ℝ) ≤ (2 : ℝ) ^ k * (iterShortcut k x₀ : ℝ) := by
      exact_mod_cast (parityVec_shortcut_diophantine k x₀) ▸ Nat.le_add_right _ (shortcutWordDrift (parityVec k x₀))
    have hmul_ub : (3 : ℝ) ^ A * (x₀ : ℝ) ≤ ((2 : ℝ) ^ k * C_sp * (S : ℝ) ^ β) * (x₀ : ℝ) := calc
      (3 : ℝ) ^ A * (x₀ : ℝ) ≤ (2 : ℝ) ^ k * (iterShortcut k x₀ : ℝ) := hdiophR
      _ ≤ (2 : ℝ) ^ k * (C_sp * (S : ℝ) ^ β * (x_low : ℝ)) := mul_le_mul_of_nonneg_left hxk_hi (by positivity)
      _ ≤ (2 : ℝ) ^ k * (C_sp * (S : ℝ) ^ β * (x₀ : ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hx0_lo) (by positivity)) (by positivity)
      _ = ((2 : ℝ) ^ k * C_sp * (S : ℝ) ^ β) * (x₀ : ℝ) := by ring
    have h3A : (3 : ℝ) ^ A ≤ (2 : ℝ) ^ k * C_sp * (S : ℝ) ^ β := le_of_mul_le_mul_right hmul_ub hx0_pos
    have hl := Real.log_le_log (by positivity) h3A
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hS_pos β).ne', Real.log_mul (by positivity) hC_pos.ne', Real.log_pow, Real.log_pow, Real.log_rpow hS_pos] at hl
    have hdiv := (le_div_iff₀ hl3).mpr hl
    have hid : ((k : ℝ) * Real.log 2 + Real.log C_sp + β * Real.log (S : ℝ)) / Real.log 3 = p₀ * (k : ℝ) + β * p₀ * (Real.log (S : ℝ) / Real.log 2) + Real.log C_sp / Real.log 3 := by
      dsimp [p₀]; field_simp [hl2.ne', hl3.ne']; ring
    linarith
  have hlower : p₀ * (k : ℝ) - (β * p₀ * (Real.log (S : ℝ) / Real.log 2) + Real.log C_sp / Real.log 3 + 1) ≤ (A : ℝ) := by
    have hprod := pow_two_iterShortcut_le_prod x_low (by omega) k x₀ fun j hj => (hbd j hj.le).1
    have hA_le_k : A ≤ k := by simpa [A, parityVec_length] using gpwl_shortcutOnes_le_length (parityVec k x₀)
    have hA_le_3x : (A : ℝ) ≤ 3 * (x_low : ℝ) := by exact_mod_cast hA_le_k.trans hk
    have hexp_bd : (1 + 1 / (3 * (x_low : ℝ))) ^ A ≤ (3 : ℝ) := by
      have h1 : 1 + 1 / (3 * (x_low : ℝ)) ≤ Real.exp (1 / (3 * (x_low : ℝ))) := by linarith [Real.add_one_le_exp (1 / (3 * (x_low : ℝ)))]
      calc (1 + 1 / (3 * (x_low : ℝ))) ^ A ≤ (Real.exp (1 / (3 * (x_low : ℝ)))) ^ A := pow_le_pow_left₀ (by positivity) h1 A
        _ = Real.exp ((A : ℝ) * (1 / (3 * (x_low : ℝ)))) := (Real.exp_nat_mul _ A).symm
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by rw [mul_one_div]; exact (div_le_one (by positivity)).mpr hA_le_3x)
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2k_x0 : (2 : ℝ) ^ k * (x_low : ℝ) ≤ (3 : ℝ) ^ (A + 1) * (x₀ : ℝ) := by
      have hxk_lo : (x_low : ℝ) ≤ (iterShortcut k x₀ : ℝ) := by exact_mod_cast (hbd k le_rfl).1
      calc (2 : ℝ) ^ k * (x_low : ℝ) ≤ (2 : ℝ) ^ k * (iterShortcut k x₀ : ℝ) := mul_le_mul_of_nonneg_left hxk_lo (by positivity)
        _ ≤ (3 : ℝ) ^ A * 3 * (x₀ : ℝ) := hprod.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_bd (by positivity)) hx0_pos.le)
        _ = (3 : ℝ) ^ (A + 1) * (x₀ : ℝ) := by rw [pow_succ]
    have hx₀_ub : (x₀ : ℝ) ≤ C_sp * (S : ℝ) ^ β * (x_low : ℝ) := (hbd 0 (Nat.zero_le k)).2
    have h2k_le : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ (A + 1) * C_sp * (S : ℝ) ^ β := by
      have h1 : (2 : ℝ) ^ k * (x_low : ℝ) ≤ ((3 : ℝ) ^ (A + 1) * C_sp * (S : ℝ) ^ β) * (x_low : ℝ) :=
        h2k_x0.trans (mul_le_mul_of_nonneg_left hx₀_ub (by positivity) |>.trans_eq (by ring))
      exact le_of_mul_le_mul_right h1 (by exact_mod_cast (by omega : 0 < x_low))
    have hl := Real.log_le_log (by positivity) h2k_le
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hS_pos β).ne', Real.log_mul (by positivity) hC_pos.ne', Real.log_pow, Real.log_pow, Real.log_rpow hS_pos] at hl
    push_cast at hl
    have hdiv : ((k : ℝ) * Real.log 2 - Real.log C_sp - β * Real.log (S : ℝ)) / Real.log 3 ≤ (A : ℝ) + 1 := (div_le_iff₀ hl3).mpr (by linarith)
    have hid : ((k : ℝ) * Real.log 2 - Real.log C_sp - β * Real.log (S : ℝ)) / Real.log 3 = p₀ * (k : ℝ) - β * p₀ * (Real.log (S : ℝ) / Real.log 2) - Real.log C_sp / Real.log 3 := by
      dsimp [p₀]; field_simp [hl2.ne', hl3.ne']; ring
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma gpwl_two_mul_le_four_pow (n : ℕ) : 2 * n ≤ 4 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => cases k with | zero => decide | succ m => rw [pow_succ'] at ih ⊢; omega

private lemma gpwl_wordAt_eq_getElem {l : List Bool} {j : ℕ} (hj : j < l.length) : wordAt l j = l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons b l ih => cases j with | zero => rfl | succ j => exact ih (by simpa using hj)

private lemma gpwl_wordAt_cyclicSubword (w : List Bool) (t L j : ℕ) (hj : j < L) :
    wordAt (cyclicSubword w t L) j = wordAt w ((t + j) % w.length) := by
  rw [gpwl_wordAt_eq_getElem (by rw [cyclicSubword_length]; exact hj)]; simp [cyclicSubword]

private lemma gpwl_shortcutOnes_eq_sum_fin {n x : ℕ} :
    shortcutOnes (parityVec n x) = (Finset.univ.filter (fun i : Fin n => wordAt (parityVec n x) i.1 = true)).card := by
  induction n generalizing x with
  | zero => simp [parityVec, shortcutOnes]
  | succ n ih =>
      rw [Finset.card_filter, Fin.sum_univ_succ]
      have htail : (∑ i : Fin n, if wordAt (parityVec (n + 1) x) i.succ.1 = true then 1 else 0) =
          shortcutOnes (parityVec n (shortcutStep x)) := by
        rw [ih (x := shortcutStep x), Finset.card_filter]; exact Finset.sum_congr rfl fun i _ => rfl
      rw [htail]; cases hx2 : (x % 2 == 1) <;> simp [parityVec, shortcutOnes, wordAt, hx2]

private lemma gpwl_cyclicSubword_fin_injOn {S x₀ n₀ : ℕ}
    (hcomp : cyclicFactorComplexity (parityVec S x₀) n₀ = S) :
    Set.InjOn (fun (t : ℕ) (i : Fin n₀) => wordAt (cyclicSubword (parityVec S x₀) t n₀) i.1)
      (Finset.range S : Set ℕ) := by
  have hlen_w : (parityVec S x₀).length = S := parityVec_length S x₀
  intro t₁ ht1 t₂ ht2 heq
  have hcomp_inj := Finset.card_image_iff.mp (by simpa [cyclicFactorComplexity, hlen_w] using hcomp :
    ((Finset.range S).image (fun t => cyclicSubword (parityVec S x₀) t n₀)).card = (Finset.range S).card)
  refine hcomp_inj ht1 ht2 (List.ext_getElem (by simp [cyclicSubword_length]) fun j hj1 hj2 => ?_)
  have hj' : j < n₀ := by simpa [cyclicSubword_length] using hj1
  rw [← gpwl_wordAt_eq_getElem hj1, ← gpwl_wordAt_eq_getElem hj2]
  exact congrFun heq ⟨j, hj'⟩

private lemma gpwl_log_le_rpow {x r : ℝ} (hx : 1 ≤ x) (hr : 0 < r) : Real.log x ≤ (1 / r) * x ^ r := by
  have hx0 : 0 < x := by linarith
  have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 r)
  rw [Real.log_rpow hx0] at hle; rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith

private lemma gpwl_large_box_case {C_sp β α c_small δ₂ A_small B_small M_small S_cap : ℝ}
    (hCsp : 2 ≤ C_sp) (hβ : 0 ≤ β) (hα : 0 < α) (hδ2_pos : 0 < δ₂) (hδ2_eq : δ₂ + (β + δ₂) = 1)
    (hAs_pos : 0 < A_small) (hBs_nn : 0 ≤ B_small) (hScap_pos : 0 < S_cap)
    (hc_eq : c_small = 3 / S_cap ^ α) (hA_eq : A_small = Real.log (2 * C_sp) / Real.log 2)
    (hB_eq : B_small = β / Real.log 2) (hM_eq : M_small = 8 * C_sp * (A_small + B_small * (1 / δ₂)))
    (hScap_ge : M_small ^ (1 / δ₂) ≤ S_cap)
    {S B_nat n₀ x_low : ℕ} (hS : 1 ≤ S) (hx_low : 3 ≤ x_low) (hB_pos : 1 ≤ B_nat)
    (hn_gt : 3 * x_low ≤ Nat.log 2 (2 * B_nat))
    (h2n0_ub : (2 : ℝ) ^ n₀ ≤ 8 * C_sp * (S : ℝ) ^ β * (x_low : ℝ)) (hS_nat : S ≤ 2 ^ n₀)
    (hBnat_ub : (B_nat : ℝ) ≤ 2 * C_sp * (S : ℝ) ^ β * (x_low : ℝ)) : c_small * (S : ℝ) ^ α ≤ (x_low : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
  have h2_3x : (2 : ℝ) ^ (3 * x_low) ≤ 2 * (2 * C_sp * (S : ℝ) ^ β * (x_low : ℝ)) := by
    have hnat : (2 : ℝ) ^ (3 * x_low) ≤ 2 * (B_nat : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hn_gt).trans (Nat.pow_log_le_self 2 (by omega))
    linarith
  have h2_xlow : (2 : ℝ) ^ x_low ≤ 2 * C_sp * (S : ℝ) ^ β := by
    have hmul : (2 : ℝ) ^ x_low * (2 * (x_low : ℝ)) ≤ (2 * C_sp * (S : ℝ) ^ β) * (2 * (x_low : ℝ)) := calc
      (2 : ℝ) ^ x_low * (2 * (x_low : ℝ)) ≤ (2 : ℝ) ^ x_low * (4 : ℝ) ^ x_low :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast gpwl_two_mul_le_four_pow x_low) (by positivity)
      _ = (2 : ℝ) ^ (3 * x_low) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add, show x_low + 2 * x_low = 3 * x_low by omega]
      _ ≤ (2 * C_sp * (S : ℝ) ^ β) * (2 * (x_low : ℝ)) := by linarith
    exact le_of_mul_le_mul_right hmul (by exact_mod_cast (by omega : 0 < 2 * x_low))
  have hxl_log : (x_low : ℝ) ≤ A_small + B_small * Real.log (S : ℝ) := by
    have hl := Real.log_le_log (by positivity) h2_xlow
    rw [Real.log_pow, Real.log_mul (by linarith) (Real.rpow_pos_of_pos hS_pos β).ne', Real.log_rpow hS_pos] at hl
    have hdiv : (x_low : ℝ) ≤ (Real.log (2 * C_sp) + β * Real.log (S : ℝ)) / Real.log 2 := (le_div_iff₀ hl2).mpr hl
    have hid : (Real.log (2 * C_sp) + β * Real.log (S : ℝ)) / Real.log 2 = A_small + B_small * Real.log (S : ℝ) := by
      rw [hA_eq, hB_eq]; ring
    linarith
  have hS_le_M : (S : ℝ) ≤ M_small * (S : ℝ) ^ (β + δ₂) := by
    have h1d : (1 : ℝ) ≤ (S : ℝ) ^ δ₂ := Real.one_le_rpow hS_ge1 hδ2_pos.le
    have hAd : A_small ≤ A_small * (S : ℝ) ^ δ₂ := le_mul_of_one_le_right hAs_pos.le h1d
    have hBd : B_small * Real.log (S : ℝ) ≤ B_small * (1 / δ₂) * (S : ℝ) ^ δ₂ := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left (gpwl_log_le_rpow hS_ge1 hδ2_pos) hBs_nn
    have hxl_d : (x_low : ℝ) ≤ (A_small + B_small * (1 / δ₂)) * (S : ℝ) ^ δ₂ := by linarith
    calc (S : ℝ) ≤ (2 : ℝ) ^ n₀ := by exact_mod_cast hS_nat
      _ ≤ 8 * C_sp * (S : ℝ) ^ β * (x_low : ℝ) := h2n0_ub
      _ ≤ 8 * C_sp * (S : ℝ) ^ β * ((A_small + B_small * (1 / δ₂)) * (S : ℝ) ^ δ₂) :=
          mul_le_mul_of_nonneg_left hxl_d (by positivity)
      _ = M_small * (S : ℝ) ^ (β + δ₂) := by rw [hM_eq, Real.rpow_add hS_pos]; ring
  have hS_le_cap : (S : ℝ) ≤ S_cap := by
    have hdiv : (S : ℝ) ^ δ₂ ≤ M_small := by
      have hmul : (S : ℝ) ^ δ₂ * (S : ℝ) ^ (β + δ₂) = (S : ℝ) := by
        rw [← Real.rpow_add hS_pos, hδ2_eq, Real.rpow_one]
      have hmul' : (S : ℝ) ^ δ₂ * (S : ℝ) ^ (β + δ₂) ≤ M_small * (S : ℝ) ^ (β + δ₂) := by rw [hmul]; exact hS_le_M
      exact le_of_mul_le_mul_right hmul' (Real.rpow_pos_of_pos hS_pos _)
    have hrp := Real.rpow_le_rpow (by positivity) hdiv (one_div_pos.mpr hδ2_pos).le
    rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hδ2_pos.ne', Real.rpow_one] at hrp
    exact hrp.trans hScap_ge
  have hSα_le : (S : ℝ) ^ α ≤ S_cap ^ α := Real.rpow_le_rpow hS_pos.le hS_le_cap hα.le
  calc c_small * (S : ℝ) ^ α ≤ c_small * S_cap ^ α := mul_le_mul_of_nonneg_left hSα_le (by rw [hc_eq]; positivity)
    _ = 3 := by rw [hc_eq]; field_simp [(Real.rpow_pos_of_pos hScap_pos α).ne']
    _ ≤ (x_low : ℝ) := by exact_mod_cast hx_low

/-- **All-Slice Growing Polynomial-Spread Weight Lock (`Track 53A-I`):** -/
theorem all_slice_growing_poly_spread_superlinear_weight_lock {C_sp β α : ℝ} (hCsp : 2 ≤ C_sp) (hβ : 0 ≤ β) (hα : 0 < α)
    (hα_lt : α < (1 - β * (Real.log 2 / Real.log 3) * |binEntropyDeriv (Real.log 2 / Real.log 3)|) / binEntropy (Real.log 2 / Real.log 3) - β) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (S x₀ x_low x_max : ℕ), 1 ≤ S → 3 ≤ x_low → iterShortcut S x₀ = x₀ →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) → (∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) →
      (x_max : ℝ) ≤ C_sp * (S : ℝ) ^ β * (x_low : ℝ) → c₁ * (S : ℝ) ^ α ≤ (x_low : ℝ) := by
  set p₀ : ℝ := Real.log 2 / Real.log 3; set h : ℝ := binEntropy p₀
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp0_pos : 0 < p₀ := div_pos hl2 hl3; have hp0_lt1 : p₀ < 1 := p0_between_half_and_one.2; have hh_pos : 0 < h := binEntropy_p0_bounds.1
  have hβ_lt1 : β < 1 := by
    have hmul1 : (α + β) * h < 1 - β * p₀ * |binEntropyDeriv p₀| := (lt_div_iff₀ hh_pos).mp (by linarith [hα_lt])
    have hder_gt := gpwl_abs_binEntropyDeriv_bounds.1; have hp0_gt : (1 / 2 : ℝ) < p₀ := p0_between_half_and_one.1
    have hh_gt : (18 / 19 : ℝ) < h := two_bucket_low_switch_strict_subentropy_bound.1.2
    have hsum_gt1 : 1 < h + p₀ * |binEntropyDeriv p₀| := by nlinarith
    have hprod_lt : β * (h + p₀ * |binEntropyDeriv p₀|) < 1 := by nlinarith [mul_pos hα hh_pos]
    nlinarith
  set gap : ℝ := 1 - ((α + β) * h + β * p₀ * |binEntropyDeriv p₀|)
  have hgap_pos : 0 < gap := by have h2 := (lt_div_iff₀ hh_pos).mp (by linarith [hα_lt] : α + β < (1 - β * p₀ * |binEntropyDeriv p₀|) / h); dsimp [gap]; linarith
  set r_log : ℝ := gap / 2; have hrlog_pos : 0 < r_log := by positivity
  set K_const : ℝ := Real.log C_sp / Real.log 3 + 1
  have hK_nn : 0 ≤ K_const := by have := Real.log_nonneg (by linarith : 1 ≤ C_sp); dsimp [K_const]; positivity
  set C_pref : ℝ := 2 * (β * p₀ / Real.log 2) * (1 / r_log) + 2 * K_const + 2
  have hCpref_pos : 0 < C_pref := by dsimp [C_pref]; positivity
  set C_all : ℝ := C_pref * (2 : ℝ) ^ (K_const * |binEntropyDeriv p₀|) * (8 * C_sp) ^ h
  have hCall_pos : 0 < C_all := by dsimp [C_all]; positivity
  set c_main : ℝ := 1 / C_all ^ (1 / h); have hcmain_pos : 0 < c_main := by positivity
  set δ₂ : ℝ := (1 - β) / 2; have hδ2_pos : 0 < δ₂ := by dsimp [δ₂]; linarith
  set A_small : ℝ := Real.log (2 * C_sp) / Real.log 2; set B_small : ℝ := β / Real.log 2
  have hAs_pos : 0 < A_small := div_pos (Real.log_pos (by linarith)) hl2; have hBs_nn : 0 ≤ B_small := by positivity
  set M_small : ℝ := 8 * C_sp * (A_small + B_small * (1 / δ₂)); have hMs_pos : 0 < M_small := by positivity
  set S_cap : ℝ := max 1 (M_small ^ (1 / δ₂)); have hScap_pos : 0 < S_cap := by positivity
  set c_small : ℝ := 3 / S_cap ^ α
  refine ⟨min c_main c_small, lt_min hcmain_pos (by positivity), fun S x₀ x_low x_max hS hx_low hcyc hprim hbox hsp => ?_⟩
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
  have hCS_ge2 : (2 : ℝ) ≤ C_sp * (S : ℝ) ^ β := by have hSb1 : (1 : ℝ) ≤ (S : ℝ) ^ β := Real.one_le_rpow hS_ge1 hβ; nlinarith
  have hxl3 : (3 : ℝ) ≤ (x_low : ℝ) := by exact_mod_cast hx_low
  let B_nat : ℕ := Nat.ceil (C_sp * (S : ℝ) ^ β * (x_low : ℝ)); have hBnat_ge : C_sp * (S : ℝ) ^ β * (x_low : ℝ) ≤ (B_nat : ℝ) := Nat.le_ceil _
  have hBnat_ge6 : 6 ≤ B_nat := by
    have h1 : (6 : ℝ) ≤ C_sp * (S : ℝ) ^ β * (x_low : ℝ) := by nlinarith [hCS_ge2, hxl3]
    exact_mod_cast h1.trans hBnat_ge
  have hx0_ge3 : 3 ≤ x₀ := by have := (hbox 0 hS).1; change x_low ≤ x₀ at this; omega
  have hbox_lt : ∀ s < S, iterShortcut s x₀ < 2 * B_nat := fun s hs => by
    have hnat : iterShortcut s x₀ ≤ B_nat := by exact_mod_cast ((by exact_mod_cast (hbox s hs).2 : (iterShortcut s x₀ : ℝ) ≤ x_max).trans hsp).trans hBnat_ge
    omega
  have hcomp := (poly_box_two_sided_log_discrepancy_and_no_repeat S x₀ B_nat hS hx0_ge3 hcyc hprim hbox_lt).2
  let n₀ := Nat.log 2 (2 * B_nat) + 1
  have h2n0_le_nat : 2 ^ n₀ ≤ 4 * B_nat := by have := Nat.pow_log_le_self 2 (by omega : 2 * B_nat ≠ 0); dsimp [n₀]; rw [pow_succ']; omega
  have hBnat_ub : (B_nat : ℝ) ≤ 2 * C_sp * (S : ℝ) ^ β * (x_low : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ C_sp * (S : ℝ) ^ β * (x_low : ℝ))
    have h1 : (1 : ℝ) ≤ C_sp * (S : ℝ) ^ β * (x_low : ℝ) := by nlinarith [hCS_ge2, hxl3]
    dsimp [B_nat] at hceil ⊢; linarith
  have h2n0_ub : (2 : ℝ) ^ n₀ ≤ 8 * C_sp * (S : ℝ) ^ β * (x_low : ℝ) := calc
    (2 : ℝ) ^ n₀ ≤ 4 * (B_nat : ℝ) := by exact_mod_cast h2n0_le_nat
    _ ≤ 4 * (2 * C_sp * (S : ℝ) ^ β * (x_low : ℝ)) := by linarith [hBnat_ub]
    _ = 8 * C_sp * (S : ℝ) ^ β * (x_low : ℝ) := by ring
  have hlen_w : (parityVec S x₀).length = S := parityVec_length S x₀; have hinj := gpwl_cyclicSubword_fin_injOn hcomp
  by_cases hn_le : n₀ ≤ 3 * x_low
  · set Δ : ℝ := β * p₀ * (Real.log (S : ℝ) / Real.log 2) + K_const
    have hΔ_nn : 0 ≤ Δ := by have := Real.log_nonneg hS_ge1; dsimp [Δ]; positivity
    let S_strip := (Finset.univ : Finset (Fin n₀ → Bool)).filter (fun v =>
      |((Finset.univ.filter (fun i => v i = true)).card : ℝ) - p₀ * (n₀ : ℝ)| ≤ Δ)
    let f_w : ℕ → (Fin n₀ → Bool) := fun t i => wordAt (cyclicSubword (parityVec S x₀) t n₀) i.1
    have hsub : (Finset.range S).image f_w ⊆ S_strip := fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨t, _, rfl⟩
      have hxt_bd : ∀ j ≤ n₀, x_low ≤ iterShortcut j (iterShortcut t x₀) ∧
          (iterShortcut j (iterShortcut t x₀) : ℝ) ≤ C_sp * (S : ℝ) ^ β * (x_low : ℝ) := fun j _ => by
        rw [← iterShortcut_add, iterShortcut_periodic_mod hcyc (t + j)]
        have hb := hbox ((t + j) % S) (Nat.mod_lt _ hS)
        exact ⟨hb.1, (by exact_mod_cast hb.2 : (iterShortcut _ x₀ : ℝ) ≤ x_max).trans hsp⟩
      have hlock := growing_spread_subword_weight_lock hCsp hβ hS hx_low hn_le hxt_bd
      have hwt_eq : (Finset.univ.filter (fun i : Fin n₀ => f_w t i = true)).card =
          shortcutOnes (parityVec n₀ (iterShortcut t x₀)) := by
        have h1 : ∀ i : Fin n₀, f_w t i = wordAt (parityVec n₀ (iterShortcut t x₀)) i.1 := fun i => by
          dsimp [f_w]
          rw [gpwl_wordAt_cyclicSubword _ t n₀ i.1 i.2, hlen_w,
            wordAt_parityVec S x₀ ((t + i.1) % S) (Nat.mod_lt _ hS),
            ← iterShortcut_periodic_mod hcyc (t + i.1), iterShortcut_add,
            wordAt_parityVec n₀ (iterShortcut t x₀) i.1 i.2]
        simp_rw [h1]; exact gpwl_shortcutOnes_eq_sum_fin.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only at hlock; rw [hwt_eq]
      exact hlock.trans_eq (by dsimp [Δ, K_const]; ring)
    have hS_le_strip : (S : ℝ) ≤ (2 * Δ + 2) * (2 : ℝ) ^ (Δ * |binEntropyDeriv p₀|) * (2 : ℝ) ^ (h * (n₀ : ℝ)) := calc
      (S : ℝ) = ((Finset.range S).card : ℝ) := by simp
        _ = (((Finset.range S).image f_w).card : ℝ) := by exact_mod_cast (Finset.card_image_of_injOn hinj).symm
        _ ≤ (S_strip.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ (2 * Δ + 2) * (2 : ℝ) ^ (Δ * |binEntropyDeriv p₀|) * (2 : ℝ) ^ (h * (n₀ : ℝ)) :=
            tangent_line_binomial_strip_card_bound hp0_pos hp0_lt1 hΔ_nn n₀
    have hpref_ub : 2 * Δ + 2 ≤ C_pref * (S : ℝ) ^ r_log := by
      have h1r : (1 : ℝ) ≤ (S : ℝ) ^ r_log := Real.one_le_rpow hS_ge1 hrlog_pos.le
      have hmul : 2 * (β * p₀ / Real.log 2) * Real.log (S : ℝ) ≤ 2 * (β * p₀ / Real.log 2) * ((1 / r_log) * (S : ℝ) ^ r_log) :=
        mul_le_mul_of_nonneg_left (gpwl_log_le_rpow hS_ge1 hrlog_pos) (by positivity)
      calc 2 * Δ + 2 = 2 * (β * p₀ / Real.log 2) * Real.log (S : ℝ) + (2 * K_const + 2) := by dsimp [Δ]; ring
        _ ≤ 2 * (β * p₀ / Real.log 2) * ((1 / r_log) * (S : ℝ) ^ r_log) + (2 * K_const + 2) * (S : ℝ) ^ r_log := by nlinarith
        _ = C_pref * (S : ℝ) ^ r_log := by dsimp [C_pref]; ring
    have hder_ub : (2 : ℝ) ^ (Δ * |binEntropyDeriv p₀|) = (2 : ℝ) ^ (K_const * |binEntropyDeriv p₀|) * (S : ℝ) ^ (β * p₀ * |binEntropyDeriv p₀|) := by
      have hsplit : Δ * |binEntropyDeriv p₀| = K_const * |binEntropyDeriv p₀| + β * p₀ * |binEntropyDeriv p₀| * (Real.log (S : ℝ) / Real.log 2) := by dsimp [Δ]; ring
      have hS_pow : (2 : ℝ) ^ (β * p₀ * |binEntropyDeriv p₀| * (Real.log (S : ℝ) / Real.log 2)) = (S : ℝ) ^ (β * p₀ * |binEntropyDeriv p₀|) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hS_pos]; congr 1; field_simp [hl2.ne']
      rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2), hS_pow]
    have hn0_ub : (2 : ℝ) ^ (h * (n₀ : ℝ)) ≤ (8 * C_sp) ^ h * (S : ℝ) ^ (β * h) * (x_low : ℝ) ^ h := calc
      (2 : ℝ) ^ (h * (n₀ : ℝ)) = ((2 : ℝ) ^ n₀) ^ h := by rw [mul_comm h, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ (8 * C_sp * (S : ℝ) ^ β * (x_low : ℝ)) ^ h := Real.rpow_le_rpow (by positivity) h2n0_ub hh_pos.le
      _ = ((8 * C_sp) * (S : ℝ) ^ β) ^ h * (x_low : ℝ) ^ h := Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
      _ = (8 * C_sp) ^ h * (S : ℝ) ^ (β * h) * (x_low : ℝ) ^ h := by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hS_pos.le]
    set e₁ : ℝ := r_log + β * p₀ * |binEntropyDeriv p₀| + β * h
    have he1_sum : (S : ℝ) ^ r_log * (S : ℝ) ^ (β * p₀ * |binEntropyDeriv p₀|) * (S : ℝ) ^ (β * h) = (S : ℝ) ^ e₁ := by rw [← Real.rpow_add hS_pos, ← Real.rpow_add hS_pos]
    have hS_bd : (S : ℝ) ≤ C_all * (S : ℝ) ^ e₁ * (x_low : ℝ) ^ h := calc
      (S : ℝ) ≤ (2 * Δ + 2) * (2 : ℝ) ^ (Δ * |binEntropyDeriv p₀|) * (2 : ℝ) ^ (h * (n₀ : ℝ)) := hS_le_strip
      _ ≤ (C_pref * (S : ℝ) ^ r_log) * ((2 : ℝ) ^ (K_const * |binEntropyDeriv p₀|) * (S : ℝ) ^ (β * p₀ * |binEntropyDeriv p₀|)) *
            ((8 * C_sp) ^ h * (S : ℝ) ^ (β * h) * (x_low : ℝ) ^ h) := mul_le_mul (mul_le_mul hpref_ub (le_of_eq hder_ub) (by positivity) (by positivity)) hn0_ub (by positivity) (by positivity)
      _ = C_all * (S : ℝ) ^ e₁ * (x_low : ℝ) ^ h := by rw [← he1_sum]; dsimp [C_all]; ring
    have hdiv_Se1 : (S : ℝ) ^ (1 - e₁) ≤ C_all * (x_low : ℝ) ^ h := by
      have hmul : (S : ℝ) ^ (1 - e₁) * (S : ℝ) ^ e₁ = (S : ℝ) := by rw [← Real.rpow_add hS_pos]; norm_num
      exact le_of_mul_le_mul_right (by linarith [hS_bd]) (Real.rpow_pos_of_pos hS_pos e₁)
    have hSαh_le : (S : ℝ) ^ (α * h) ≤ C_all * (x_low : ℝ) ^ h :=
      (Real.rpow_le_rpow_of_exponent_le hS_ge1 (by dsimp [e₁, r_log, gap]; linarith)).trans hdiv_Se1
    have hrpow := Real.rpow_le_rpow (by positivity) hSαh_le (one_div_pos.mpr hh_pos).le
    rw [← Real.rpow_mul hS_pos.le, mul_assoc α h (1 / h), mul_one_div_cancel hh_pos.ne', mul_one,
      Real.mul_rpow hCall_pos.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_one_div_cancel hh_pos.ne', Real.rpow_one] at hrpow
    calc min c_main c_small * (S : ℝ) ^ α ≤ c_main * (S : ℝ) ^ α := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ c_main * (C_all ^ (1 / h) * (x_low : ℝ)) := mul_le_mul_of_nonneg_left hrpow hcmain_pos.le
      _ = (x_low : ℝ) := by dsimp [c_main]; field_simp [(Real.rpow_pos_of_pos hCall_pos (1 / h)).ne']
  · have hS_nat : S ≤ 2 ^ n₀ := calc
      S = (Finset.range S).card := (Finset.card_range S).symm
      _ = ((Finset.range S).image (fun (t : ℕ) (i : Fin n₀) =>
            wordAt (cyclicSubword (parityVec S x₀) t n₀) i.1)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin n₀ → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ n₀ := by simp
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (gpwl_large_box_case hCsp hβ hα hδ2_pos (by dsimp [δ₂]; ring) hAs_pos hBs_nn hScap_pos
        rfl rfl rfl rfl (le_max_right _ _) hS hx_low (by omega) (by omega) h2n0_ub hS_nat hBnat_ub)

/-! ## 3. `κ = 1 + ε` Growing-Spread Valley-Multiplicity Forcing (`Track 53A-I`) -/

/-- **`κ = 1 + ε` (`Find 1`) Growing-Spread Corridor Forces Power-Many Valleys (`Track 53A-I`):** -/
theorem kappa_one_plus_eps_growing_spread_forces_power_valleys
    {C_sp β α ε C_κ : ℝ} (hCsp : 2 ≤ C_sp) (hβ : 0 ≤ β) (hε0 : 0 < ε) (hε_lt : 1 + ε < α)
    (hα_lt : α < (1 - β * (Real.log 2 / Real.log 3) * |binEntropyDeriv (Real.log 2 / Real.log 3)|) / binEntropy (Real.log 2 / Real.log 3) - β)
    (hmeas : HasTwoLogMeasure (1 + ε) C_κ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ P₀ : ℕ, 1 ≤ P₀ ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (_hgt : ∀ t : Fin m, 1 < x t),
        let hm := hp.2.2.2.1; let V := cycleValleys hm a; let P := ∑ t : Fin m, a t
        ∀ v_min : Fin m, (∀ t : Fin m, x v_min ≤ x t) →
          (∀ t : Fin m, (x t : ℝ) ≤ C_sp * (P : ℝ) ^ β * (x v_min : ℝ)) → P₀ ≤ P → c₂ * (P : ℝ) ^ (α - 1 - ε) ≤ (V.card : ℝ) := by
  have hα_pos : 0 < α := by linarith
  have hCκ_pos : 0 < C_κ := hmeas.2.1
  set η : ℝ := α - 1 - ε; have hη_pos : 0 < η := by dsimp [η]; linarith
  obtain ⟨c₁, hc₁_pos, hlock⟩ := all_slice_growing_poly_spread_superlinear_weight_lock (C_sp := 2 * C_sp) (by linarith) hβ hα_pos hα_lt
  set c₂ : ℝ := c₁ / (2 * C_κ); set P₀ : ℕ := Nat.ceil ((2 * C_κ / c₁) ^ (1 / η)) + 1
  refine ⟨c₂, by positivity, P₀, by omega, fun {m} x a hp _hgt => ?_⟩
  dsimp only; intro v_min hmin_all hsp hPP0
  let hm := hp.2.2.2.1; let V := cycleValleys hm a; let P := ∑ t : Fin m, a t
  have hvinV : v_min ∈ V := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    set prev : Fin m := ⟨(v_min.1 + m - 1) % m, Nat.mod_lt _ hm⟩; have hstep := hp.2.2.2.2.2.2 prev
    have hnext : (⟨(prev.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = v_min := by
      ext; dsimp [prev]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show v_min.1 + m - 1 + 1 = v_min.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt v_min.isLt]
    rw [hnext] at hstep; have := hmin_all prev; by_contra hlt2; have ha1 : a prev = 1 := by have := (hp.2.2.2.2.2.1 prev).1; omega
    rw [ha1, pow_one] at hstep; omega
  have hP_posNat : 1 ≤ P := calc
    1 ≤ m := hm
    _ = ∑ _t : Fin m, 1 := by simp
    _ ≤ P := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_posNat
  have hband := band_split_valley_harmonic_xmin_bound x a hp _hgt hmeas P hP_posNat v_min hvinV (fun v _ => hmin_all v)
  have hxmin_ub : (x v_min : ℝ) ≤ C_κ * ((V.card : ℝ) + 1) * (P : ℝ) ^ (1 + ε) := by
    have hPdiv : (P : ℝ) / (P : ℝ) = 1 := div_self hP_pos.ne'
    have hV_r : ((V.filter (fun v => x v ≤ P * x v_min)).card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast Finset.card_filter_le V (fun v => x v ≤ P * x v_min)
    calc (x v_min : ℝ) ≤ (1 : ℕ) * C_κ * (((V.filter _).card : ℝ) + (P : ℝ) / (P : ℝ)) * (P : ℝ) ^ (1 + ε) := hband
      _ ≤ C_κ * ((V.card : ℝ) + 1) * (P : ℝ) ^ (1 + ε) := by rw [Nat.cast_one, one_mul, hPdiv]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCκ_pos.le) (by positivity)
  let seq_a : ℕ → ℕ := fun i => a ⟨i % m, Nat.mod_lt _ hm⟩; let seq_x : ℕ → ℕ := fun i => x ⟨i % m, Nat.mod_lt _ hm⟩
  let pref : ℕ → ℕ := fun k => ∑ i ∈ Finset.range k, seq_a i
  have hpref_m : pref m = P := by dsimp [pref, P, seq_a]; rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun t _ => by simp [Nat.mod_eq_of_lt t.isLt]
  have hiter_pref : ∀ k : ℕ, iterShortcut (pref k) (x ⟨0, hm⟩) = seq_x k := by
    intro k; induction k with
    | zero => simp [pref, iterShortcut, seq_x]
    | succ k ih =>
        dsimp [pref] at ih ⊢; rw [Finset.sum_range_succ, iterShortcut_add, ih]; set idx : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
        have hstep := hp.2.2.2.2.2.2 idx
        have hnext : (⟨(idx.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ := by ext; dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hnext] at hstep
        simpa using (iterShortcut_affine_block (seq_a k) (seq_x k) (seq_x (k + 1)) (hp.2.2.2.2.2.1 idx).1 (hp.2.2.2.2.2.1 idx).2.1 hstep).1 (seq_a k) (hp.2.2.2.2.2.1 idx).1 le_rfl
  have hcyc_P : iterShortcut P (x ⟨0, hm⟩) = x ⟨0, hm⟩ := by rw [← hpref_m, hiter_pref]; dsimp [seq_x]; simp [Nat.mod_self]
  have hprim_P : ∀ p, 1 ≤ p → p < P → iterShortcut p (x ⟨0, hm⟩) ≠ x ⟨0, hm⟩ := by
    intro p hp1 hpP; rw [← hpref_m] at hpP
    rcases exists_interval_lt_sum seq_a (fun i => (hp.2.2.2.2.2.1 _).1) m p hpP with ⟨k, hkm, hlo, hhi⟩
    have hj_lt : p - pref k < seq_a k := by dsimp [pref] at hlo hhi ⊢; rw [Finset.sum_range_succ] at hhi; omega
    rw [(Nat.add_sub_cancel' hlo).symm, iterShortcut_add, hiter_pref]; set idx0 : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
    by_cases hj0 : p - pref k = 0
    · rw [hj0]; change seq_x k ≠ x ⟨0, hm⟩; intro heq
      have hk0 : idx0 = ⟨0, hm⟩ := hp.2.2.2.2.1 heq
      have hk_val : k = 0 := by have := congrArg Fin.val hk0; simpa [idx0, Nat.mod_eq_of_lt hkm] using this
      subst hk_val; have hp0 : pref 0 = 0 := by simp [pref]
      rw [hp0] at hj0; omega
    · have hstep := hp.2.2.2.2.2.2 idx0
      have hnext : (⟨(idx0.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ := by ext; dsimp [idx0]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hnext] at hstep
      have heven := (iterShortcut_affine_block (seq_a k) (seq_x k) (seq_x (k + 1)) (hp.2.2.2.2.2.1 idx0).1 (hp.2.2.2.2.2.1 idx0).2.1 hstep).2 (p - pref k) (by omega) hj_lt
      intro heq; have hodd0 := (hp.2.2.2.2.2.1 ⟨0, hm⟩).2.1; rw [heq] at heven; omega
  let x_max_box := Finset.univ.sup x
  have hbox_P : ∀ p < P, x v_min ≤ iterShortcut p (x ⟨0, hm⟩) ∧ iterShortcut p (x ⟨0, hm⟩) ≤ 2 * x_max_box := by
    intro p hpP; rw [← hpref_m] at hpP
    rcases exists_interval_lt_sum seq_a (fun i => (hp.2.2.2.2.2.1 _).1) m p hpP with ⟨k, _, hlo, hhi⟩
    have hj_lt : p - pref k < seq_a k := by dsimp [pref] at hlo hhi ⊢; rw [Finset.sum_range_succ] at hhi; omega
    rw [(Nat.add_sub_cancel' hlo).symm, iterShortcut_add, hiter_pref]; set idx0 : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
    have hsp_k : seq_x k ≤ x_max_box := Finset.le_sup (f := x) (Finset.mem_univ idx0)
    by_cases hj0 : p - pref k = 0
    · rw [hj0]; change x v_min ≤ seq_x k ∧ seq_x k ≤ 2 * x_max_box; exact ⟨hmin_all _, hsp_k.trans (by omega)⟩
    · have hstep := hp.2.2.2.2.2.2 idx0
      have hnext : (⟨(idx0.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ := by ext; dsimp [idx0]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hnext] at hstep
      have hval := (iterShortcut_affine_block (seq_a k) (seq_x k) (seq_x (k + 1)) (hp.2.2.2.2.2.1 idx0).1 (hp.2.2.2.2.2.1 idx0).2.1 hstep).1 (p - pref k) (by omega) hj_lt.le
      rw [hval]; refine ⟨le_trans (hmin_all _) (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 2) _)), ?_⟩
      have hpow_le : 2 ^ (seq_a k - (p - pref k)) * seq_x (k + 1) ≤ 2 ^ (seq_a k - 1) * seq_x (k + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      have h2_mul : 2 * (2 ^ (seq_a k - 1) * seq_x (k + 1)) = 3 * seq_x k + 1 := by
        have h2a : 2 ^ seq_a k = 2 * 2 ^ (seq_a k - 1) := by have ha1 := (hp.2.2.2.2.2.1 idx0).1; change 1 ≤ seq_a k at ha1; conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_add, pow_one, mul_comm]
        calc 2 * (2 ^ (seq_a k - 1) * seq_x (k + 1)) = 2 ^ seq_a k * seq_x (k + 1) := by rw [← mul_assoc, ← h2a]
          _ = 3 * seq_x k + 1 := hstep
      omega
  have hxbox_ub : ((2 * x_max_box : ℕ) : ℝ) ≤ (2 * C_sp) * (P : ℝ) ^ β * (x v_min : ℝ) := by
    have hsup_le : (x_max_box : ℝ) ≤ C_sp * (P : ℝ) ^ β * (x v_min : ℝ) := by
      obtain ⟨t_max, _, ht_max⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin m)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x
      have hmx : x_max_box = x t_max := ht_max
      rw [hmx]; exact hsp t_max
    push_cast; linarith
  have hv_odd := (hp.2.2.2.2.2.1 v_min).2.1; have hv_gt1 := _hgt v_min; have hxmin_ge3 : 3 ≤ x v_min := by omega
  have hlock_P := hlock P (x ⟨0, hm⟩) (x v_min) (2 * x_max_box) hP_posNat hxmin_ge3 hcyc_P hprim_P hbox_P hxbox_ub
  have hV_ge_raw : (c₁ / C_κ) * (P : ℝ) ^ η ≤ (V.card : ℝ) + 1 := by
    have hsplit : (P : ℝ) ^ α = (P : ℝ) ^ η * (P : ℝ) ^ (1 + ε) := by rw [← Real.rpow_add hP_pos]; congr 1; dsimp [η]; ring
    have hdiv := div_le_div_of_nonneg_right (hlock_P.trans hxmin_ub) (by positivity : 0 ≤ C_κ * (P : ℝ) ^ (1 + ε))
    calc (c₁ / C_κ) * (P : ℝ) ^ η = (c₁ * (P : ℝ) ^ α) / (C_κ * (P : ℝ) ^ (1 + ε)) := by rw [hsplit]; field_simp [hCκ_pos.ne', (Real.rpow_pos_of_pos hP_pos (1 + ε)).ne']
      _ ≤ (C_κ * ((V.card : ℝ) + 1) * (P : ℝ) ^ (1 + ε)) / (C_κ * (P : ℝ) ^ (1 + ε)) := hdiv
      _ = (V.card : ℝ) + 1 := by field_simp [hCκ_pos.ne', (Real.rpow_pos_of_pos hP_pos (1 + ε)).ne']
  have h2_le : (2 : ℝ) ≤ (c₁ / C_κ) * (P : ℝ) ^ η := by
    have hceil : (2 * C_κ / c₁) ^ (1 / η) ≤ (P : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [P₀] at hPP0; omega))
    have hrp := Real.rpow_le_rpow (by positivity) hceil hη_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη_pos.ne', Real.rpow_one] at hrp
    simpa [div_mul_div_cancel₀, hc₁_pos.ne', hCκ_pos.ne'] using mul_le_mul_of_nonneg_left hrp (by positivity : 0 ≤ c₁ / C_κ)
  change c₂ * (P : ℝ) ^ η ≤ (V.card : ℝ); have hc2_eq : c₂ * (P : ℝ) ^ η = ((c₁ / C_κ) * (P : ℝ) ^ η) / 2 := by dsimp [c₂]; ring
  linarith

end CollatzAnalytic.GrowingPolySpreadWeightLockAndLowValleyCollapseCore

-- APAF Bioinformatics | GrowingPolySpreadWeightLockAndLowValleyCollapseCore.lean | Approved | 2026-12-14
