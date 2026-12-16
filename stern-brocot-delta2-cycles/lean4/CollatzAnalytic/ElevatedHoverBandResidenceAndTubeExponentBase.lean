/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
import CollatzAnalytic.GrowingPolySpreadWeightLockAndLowValleyCollapseCore
import CollatzAnalytic.ValleyTwoAdicSubgroupLockAndLowTubeExcursionCore

/-!
# Elevated Hover-Band `[B₁ x_min, B₂ x_min]` Residence & Tube-Exponent Base (`Track 54A` Part 1)
Extends `ValleyTwoAdicSubgroupLockAndLowTubeExcursionCore` (`[1, 5.30]`) to arbitrary elevated hover bands `[B₁ * x_min, B₂ * x_min]` (`1 ≤ B₁ ≤ B₂`) via `k_B = Nat.log 2 ((Nat.ceil B₂ + 1) * x_min) + 2` (`x_max`-free): `tube_65_41_w113_r64_cert`, `tube_65_41_w113_entropy_rate_bound`, `hover_band_local_box_word_inj`, `elevated_hover_band_general_tube_card_bound`, `elevated_hover_band_65_41_exponent_shaving_lock`, and `elevated_subcritical_53_10_strip_residence_expulsion`.
-/

namespace CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.SpitzerBallotCore CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.NoChristoffelCycles CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.GrowingPolySpreadWeightLockAndLowValleyCollapseCore

/-! ## 1. Certified `65/41` Elevated-Hover Tube Bounds (`W = 113`, `r = 64`) -/

/-- Certified `65/41` elevated-hover (`W = 113`, `r = 64`) tube count `154793410560 < 2^38`. -/
theorem tube_65_41_w113_r64_cert :
    (iterTubeTree 113 24 41 64 (initTubeTree 113)).foldMax = 154793410560 ∧
    154793410560 < 2 ^ 38 ∧
    (154793410560 : ℕ) ^ 29 < 2 ^ 1078 := by
  refine ⟨by decide, by decide, ?_⟩
  have hfac : (154793410560 : ℕ) = 2 ^ 19 * 295245 := by decide
  have hlin : 295245 * 71 < 80 * 2 ^ 18 := by decide
  have hpow80 : (80 : ℕ) ^ 29 < 32 * 71 ^ 29 := by norm_num
  have hmul : (295245 * 71) ^ 29 < (80 * 2 ^ 18) ^ 29 := Nat.pow_lt_pow_left hlin (by decide)
  have hodd : 295245 ^ 29 < 2 ^ 527 := by
    refine Nat.lt_of_mul_lt_mul_right (a := 71 ^ 29) (calc
      295245 ^ 29 * 71 ^ 29 = (295245 * 71) ^ 29 := (mul_pow _ _ 29).symm
      _ < (80 * 2 ^ 18) ^ 29 := hmul
      _ = 80 ^ 29 * 2 ^ 522 := by rw [mul_pow, ← pow_mul]
      _ < (32 * 71 ^ 29) * 2 ^ 522 := Nat.mul_lt_mul_of_pos_right hpow80 (by positivity)
      _ = (2 ^ 5 * 71 ^ 29) * 2 ^ 522 := by rw [show (32 : ℕ) = 2 ^ 5 by decide]
      _ = 2 ^ 527 * 71 ^ 29 := by rw [mul_right_comm, ← pow_add])
  calc (154793410560 : ℕ) ^ 29 = (2 ^ 19 * 295245) ^ 29 := by rw [hfac]
    _ = 2 ^ (19 * 29) * 295245 ^ 29 := by rw [mul_pow, ← pow_mul]
    _ < 2 ^ (19 * 29) * 2 ^ 527 := Nat.mul_lt_mul_of_pos_left hodd (by positivity)
    _ = 2 ^ 1078 := by rw [← pow_add]

/-- Entropy rate bound `h_cert < 539 / 928 < 10000 / 17217` (`1 / h_cert > 1.7217`). -/
theorem tube_65_41_w113_entropy_rate_bound :
    Real.log (154793410560 : ℝ) / ((64 : ℝ) * Real.log 2) < (539 / 928 : ℝ) ∧
    (539 / 928 : ℝ) < (10000 / 17217 : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := Real.log_lt_log (by norm_num) (by norm_num : (295245 : ℝ) * 71 < 80 * 2 ^ 18)
  have h2 := Real.log_lt_log (by norm_num) (by norm_num : (80 : ℝ) ^ 29 < 2 ^ 5 * 71 ^ 29)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
  push_cast at h1 h2
  have hlog_odd : (29 : ℝ) * Real.log 295245 < 527 * Real.log 2 := by linarith only [h1, h2]
  have hfacR : (154793410560 : ℝ) = (2 : ℝ) ^ 19 * 295245 := by norm_num
  have hlogF : Real.log (154793410560 : ℝ) = 19 * Real.log 2 + Real.log 295245 := by
    rw [hfacR, Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
  have hlt : 29 * Real.log (154793410560 : ℝ) < 1078 * Real.log 2 := by rw [hlogF]; linarith only [hlog_odd]
  exact ⟨(div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 64) hl2)).mpr (by linarith only [hlt]), by norm_num⟩

private lemma ehb_h65_err :
    |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 1056 / 100000 := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_gt : (1093 / 1000 : ℝ) < Real.log 3 := by
    have hl := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 3))
    rw [Real.log_div (Real.exp_pos 1).ne' (by norm_num), Real.log_exp] at hl; linarith [Real.exp_one_lt_d9]
  have h2_split : (65 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 32 * (2 : ℝ) ^ 33) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have h3_eq : (41 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ 41) := by rw [Real.log_pow]; push_cast; ring
  have h65_pos : 0 < (65 : ℝ) * (Real.log 2 / Real.log 3) - 41 := by
    have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 41 < (2 : ℝ) ^ 32 * (2 : ℝ) ^ 33)
    have hdiv := (lt_div_iff₀ hl3).mpr (by linarith : (41 : ℝ) * Real.log 3 < 65 * Real.log 2)
    rw [mul_div_assoc] at hdiv; linarith
  have hmul : 65 * Real.log 2 - 41 * Real.log 3 < 1153 / 100000 := by
    have hr : ((2 : ℝ) ^ 32 * (2 : ℝ) ^ 33) / (3 : ℝ) ^ 41 - 1 < 1153 / 100000 := by norm_num
    have hl := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 32 * (2 : ℝ) ^ 33) (by positivity : (0 : ℝ) < (3 : ℝ) ^ 41))
    rw [Real.log_div (by positivity) (by positivity), ← h2_split, ← h3_eq] at hl; linarith
  have hmul1 : (65 * (Real.log 2 / Real.log 3) - 41) * Real.log 3 = 65 * Real.log 2 - 41 * Real.log 3 := by field_simp [hl3.ne']
  rw [show (24 + 41 : ℕ) = 65 by decide, Nat.cast_ofNat, abs_of_pos h65_pos]
  nlinarith [mul_lt_mul_of_pos_left hlog3_gt h65_pos]

/-! ## 2. Hover-Band Sets, Local Box Scale, & Subword Injectivity -/

/-- Steps `t ∈ [0, S)` where the shortcut orbit lies in `[B₁ * x_min, B₂ * x_min]`. -/
noncomputable def hoverBandSet (S x_min : ℕ) (B₁ B₂ : ℝ) : Finset ℕ :=
  (Finset.range S).filter (fun t => B₁ * (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
    (iterShortcut t x_min : ℝ) ≤ B₂ * (x_min : ℝ))

/-- Steps `t ∈ hoverBandSet S x_min B₁ B₂` exiting `[B₁ * x_min, B₂ * x_min]` at `(t + 1) % S`. -/
noncomputable def hoverExitSet (S x_min : ℕ) (B₁ B₂ : ℝ) : Finset ℕ :=
  (hoverBandSet S x_min B₁ B₂).filter (fun t => (t + 1) % S ∉ hoverBandSet S x_min B₁ B₂)

/-- Local `2`-adic box scale `k_B = Nat.log 2 ((Nat.ceil B₂ + 1) * x_min) + 2` (independent of `x_max`). -/
noncomputable def hoverBoxScale (x_min : ℕ) (B₂ : ℝ) : ℕ :=
  Nat.log 2 ((Nat.ceil B₂ + 1) * x_min) + 2

private lemma ehb_shortcutOnes_le (w : List Bool) : shortcutOnes w ≤ w.length := by
  induction w with | nil => simp [shortcutOnes] | cons b ws ih => cases b <;> simp [shortcutOnes] <;> omega

private lemma ehb_prefix_parityVec : ∀ (t k₀ y₀ : ℕ), t ≤ k₀ →
    finOnesPrefix t (fun i : Fin k₀ => (parityVec k₀ y₀).getD i.1 false) = shortcutOnes (parityVec t y₀)
  | 0, _, _, _ => by simp [finOnesPrefix, parityVec, shortcutOnes]
  | _ + 1, 0, _, ht => by omega
  | t + 1, k + 1, y₀, ht => by
      rw [finOnesPrefix_succ_tail]
      have htail : (fun i : Fin k => (parityVec (k + 1) y₀).getD i.succ.1 false) =
          (fun i : Fin k => (parityVec k (shortcutStep y₀)).getD i.1 false) := by funext i; simp [parityVec]
      have h0 : (parityVec (k + 1) y₀).getD ((0 : Fin (k + 1)) : ℕ) false = (y₀ % 2 == 1) := by simp [parityVec]
      rw [htail, h0, ehb_prefix_parityVec t k (shortcutStep y₀) (Nat.le_of_succ_le_succ ht)]
      by_cases hy : y₀ % 2 = 1 <;> simp [parityVec, shortcutOnes, hy]

private lemma ehb_eq_of_getD {k₀ x y : ℕ}
    (heq : (fun i : Fin k₀ => (parityVec k₀ x).getD i.1 false) =
           (fun i : Fin k₀ => (parityVec k₀ y).getD i.1 false)) : parityVec k₀ x = parityVec k₀ y := by
  refine List.ext_getElem (by rw [parityVec_length, parityVec_length]) fun i hi1 hi2 => ?_
  have hi : i < k₀ := by simpa [parityVec_length] using hi1
  have hg1 : (parityVec k₀ x).getD i false = (parityVec k₀ x)[i] := by simp [List.getElem?_eq_getElem hi1]
  have hg2 : (parityVec k₀ y).getD i false = (parityVec k₀ y)[i] := by simp [List.getElem?_eq_getElem hi2]
  have hpt := congrFun heq ⟨i, hi⟩; rwa [← hg1, ← hg2]

/-- **Local-Box Subword Injectivity Inside `[B₁ * x_min, B₂ * x_min]` (`Track 54A`):**
Two steps `t₁, t₂ ∈ hoverBandSet S x_min B₁ B₂` sharing `parityVec (hoverBoxScale x_min B₂)` coincide. -/
theorem hover_band_local_box_word_inj {S x_min : ℕ} {B₁ B₂ : ℝ} (_hS : 1 ≤ S)
    (hx : 1 ≤ x_min) (hB1 : 1 ≤ B₁) (_hB12 : B₁ ≤ B₂)
    (hcyc : iterShortcut S x_min = x_min)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) :
    Set.InjOn (fun t => parityVec (hoverBoxScale x_min B₂) (iterShortcut t x_min))
      (hoverBandSet S x_min B₁ B₂ : Set ℕ) := by
  intro t₁ ht1 t₂ ht2 hw
  have h1m := Finset.mem_filter.mp (Finset.mem_coe.mp ht1); have h2m := Finset.mem_filter.mp (Finset.mem_coe.mp ht2)
  set k_B := hoverBoxScale x_min B₂; set y₁ := iterShortcut t₁ x_min; set y₂ := iterShortcut t₂ x_min
  change parityVec k_B y₁ = parityVec k_B y₂ at hw
  have h1d := parityVec_shortcut_diophantine k_B y₁; have h2d := parityVec_shortcut_diophantine k_B y₂; rw [← hw] at h2d
  have hdvd : (2 : ℤ) ^ k_B ∣ ((y₂ : ℤ) - y₁) :=
    ((by decide : Nat.Coprime 2 3).pow k_B _ |>.isCoprime).dvd_of_dvd_mul_left
      ⟨(iterShortcut k_B y₂ : ℤ) - iterShortcut k_B y₁, by
        have h1z : (2 : ℤ) ^ k_B * (iterShortcut k_B y₁ : ℤ) =
            (3 : ℤ) ^ shortcutOnes (parityVec k_B y₁) * (y₁ : ℤ) + (shortcutWordDrift (parityVec k_B y₁) : ℤ) := by exact_mod_cast h1d
        have h2z : (2 : ℤ) ^ k_B * (iterShortcut k_B y₂ : ℤ) =
            (3 : ℤ) ^ shortcutOnes (parityVec k_B y₁) * (y₂ : ℤ) + (shortcutWordDrift (parityVec k_B y₁) : ℤ) := by exact_mod_cast h2d
        calc (3 : ℤ) ^ shortcutOnes (parityVec k_B y₁) * ((y₂ : ℤ) - (y₁ : ℤ))
            = ((3 : ℤ) ^ shortcutOnes (parityVec k_B y₁) * (y₂ : ℤ) + (shortcutWordDrift (parityVec k_B y₁) : ℤ)) -
              ((3 : ℤ) ^ shortcutOnes (parityVec k_B y₁) * (y₁ : ℤ) + (shortcutWordDrift (parityVec k_B y₁) : ℤ)) := by ring
          _ = (2 : ℤ) ^ k_B * ((iterShortcut k_B y₂ : ℤ) - (iterShortcut k_B y₁ : ℤ)) := by rw [← h2z, ← h1z]; ring⟩
  have hk_lt : B₂ * (x_min : ℝ) < (2 : ℝ) ^ k_B := by
    have hlt_pow : ((Nat.ceil B₂ + 1) * x_min : ℕ) < 2 ^ (Nat.log 2 ((Nat.ceil B₂ + 1) * x_min) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((Nat.ceil B₂ + 1) * x_min)
    have hltR : (((Nat.ceil B₂ + 1) * x_min : ℕ) : ℝ) < (2 : ℝ) ^ k_B := by
      have hk_ge : Nat.log 2 ((Nat.ceil B₂ + 1) * x_min) + 1 ≤ k_B := by dsimp [k_B, hoverBoxScale]; omega
      exact_mod_cast hlt_pow.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk_ge)
    have hx_pos : (0 : ℝ) < (x_min : ℝ) := Nat.cast_pos.mpr hx
    calc B₂ * (x_min : ℝ) < ((Nat.ceil B₂ : ℝ) + 1) * (x_min : ℝ) := mul_lt_mul_of_pos_right (by linarith [Nat.le_ceil B₂]) hx_pos
      _ = (((Nat.ceil B₂ + 1) * x_min : ℕ) : ℝ) := by push_cast; ring
      _ < (2 : ℝ) ^ k_B := hltR
  have hy_eq : y₁ = y₂ := by
    have hx_nn : (0 : ℝ) ≤ (x_min : ℝ) := Nat.cast_nonneg _
    have hB1x : (0 : ℝ) ≤ B₁ * (x_min : ℝ) := mul_nonneg (by linarith) hx_nn
    have habs : |(y₂ : ℝ) - (y₁ : ℝ)| < (2 : ℝ) ^ k_B := by rw [abs_lt]; constructor <;> linarith [h1m.2.1, h1m.2.2, h2m.2.1, h2m.2.2]
    obtain ⟨q, hq⟩ := hdvd
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq; omega
    · have hqZ : (2 : ℤ) ^ k_B ≤ |((y₂ : ℤ) - y₁)| := by
        rw [hq, abs_mul, abs_of_pos (by positivity)]; exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq0)
      have hqR : (2 : ℝ) ^ k_B ≤ |(y₂ : ℝ) - (y₁ : ℝ)| := by exact_mod_cast hqZ
      linarith
  have hstep : ∀ a b : ℕ, a < b → b < S → iterShortcut a x_min = iterShortcut b x_min → False := fun a b hab hbS heqab => by
    have heq : iterShortcut (b - a) (iterShortcut a x_min) = iterShortcut a x_min := by
      rw [← iterShortcut_add, show a + (b - a) = b by omega]; exact heqab.symm
    have h1' : iterShortcut (S - a) (iterShortcut a x_min) = x_min := by
      rw [← iterShortcut_add, show a + (S - a) = S by omega, hcyc]
    exact hprim (b - a) (by omega) (by omega) (by calc
      iterShortcut (b - a) x_min = iterShortcut (b - a) (iterShortcut (S - a) (iterShortcut a x_min)) := by rw [h1']
      _ = iterShortcut (S - a) (iterShortcut (b - a) (iterShortcut a x_min)) := by
          rw [← iterShortcut_add, show (S - a) + (b - a) = (b - a) + (S - a) by omega, iterShortcut_add]
      _ = x_min := by rw [heq, h1'])
  have ht1_lt := Finset.mem_range.mp h1m.1; have ht2_lt := Finset.mem_range.mp h2m.1
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hstep t₁ t₂ hlt ht2_lt hy_eq
  · exact hstep t₂ t₁ hlt ht1_lt hy_eq.symm

/-! ## 3. General Elevated-Hover Tube Bound & `65/41` Exponent Shaving -/

private lemma ehb_inFixedStrip_of_band {x_min k₀ : ℕ} {B₁ B₂ η : ℝ} (_hx3 : 3 ≤ x_min)
    (hB1 : 1 ≤ B₁) (hB12 : B₁ ≤ B₂) (hη : 0 < η) (y₀ : ℕ)
    (horb : ∀ j ≤ k₀, B₁ * (x_min : ℝ) ≤ (iterShortcut j y₀ : ℝ) ∧ (iterShortcut j y₀ : ℝ) ≤ B₂ * (x_min : ℝ))
    (hk_gap : (k₀ : ℝ) / (3 * (x_min : ℝ)) < η) :
    -(Real.log (B₂ / B₁) / Real.log 3) ≤ -Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ))) / Real.log 3 ∧
    -Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ))) / Real.log 3 ≤ 0 ∧
    inFixedStrip (Real.log 2 / Real.log 3) (-Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ))) / Real.log 3 - η)
      (Real.log (B₂ / B₁) / Real.log 3 + 2 * η) k₀ (fun i : Fin k₀ => (parityVec k₀ y₀).getD i.1 false) := by
  set a_y := -Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ))) / Real.log 3
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num); have hx_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast (by omega : 0 < x_min)
  have hB1_pos : 0 < B₁ := by linarith
  have hden_pos : 0 < B₁ * (x_min : ℝ) := mul_pos hB1_pos hx_pos
  have hy0_lo := (horb 0 (Nat.zero_le _)).1; have hy0_hi := (horb 0 (Nat.zero_le _)).2
  have hy0_pos : (0 : ℝ) < (y₀ : ℝ) := lt_of_lt_of_le hden_pos hy0_lo
  have hratio_ub : (y₀ : ℝ) / (B₁ * (x_min : ℝ)) ≤ B₂ / B₁ := by
    rw [div_le_div_iff₀ hden_pos hB1_pos]; calc (y₀ : ℝ) * B₁ ≤ (B₂ * (x_min : ℝ)) * B₁ := mul_le_mul_of_nonneg_right hy0_hi hB1_pos.le
      _ = B₂ * (B₁ * (x_min : ℝ)) := by ring
  refine ⟨by rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (by positivity) hratio_ub)) hl3.le,
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg ((one_le_div hden_pos).mpr hy0_lo))) hl3.le, fun t ht => ?_⟩
  rw [ehb_prefix_parityVec t k₀ y₀ ht]
  have horb_nat : ∀ j < t, x_min ≤ iterShortcut j y₀ := fun j hj => by exact_mod_cast le_trans (le_mul_of_one_le_left hx_pos.le hB1) (horb j (hj.le.trans ht)).1
  have hprod_raw := pow_two_iterShortcut_le_prod x_min (by omega) t y₀ horb_nat
  have hA_le_t : (shortcutOnes (parityVec t y₀) : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by simpa [parityVec_length] using ehb_shortcutOnes_le (parityVec t y₀) : shortcutOnes (parityVec t y₀) ≤ t)
  have hexp_pow : (1 + 1 / (3 * (x_min : ℝ))) ^ shortcutOnes (parityVec t y₀) ≤ Real.exp ((t : ℝ) / (3 * (x_min : ℝ))) := calc
    (1 + 1 / (3 * (x_min : ℝ))) ^ shortcutOnes (parityVec t y₀) ≤ (Real.exp (1 / (3 * (x_min : ℝ)))) ^ shortcutOnes (parityVec t y₀) := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (3 * (x_min : ℝ)))]) _
    _ = Real.exp ((shortcutOnes (parityVec t y₀) : ℝ) / (3 * (x_min : ℝ))) := by rw [← Real.exp_nat_mul, mul_one_div]
    _ ≤ Real.exp ((t : ℝ) / (3 * (x_min : ℝ))) := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hA_le_t (by positivity))
  have hdioph_lo : (3 : ℝ) ^ shortcutOnes (parityVec t y₀) * (y₀ : ℝ) ≤ (2 : ℝ) ^ t * (iterShortcut t y₀ : ℝ) := by
    exact_mod_cast (parityVec_shortcut_diophantine t y₀) ▸ Nat.le_add_right _ (shortcutWordDrift (parityVec t y₀))
  have hlower_3 : (3 : ℝ) ^ shortcutOnes (parityVec t y₀) * ((y₀ : ℝ) / (B₁ * (x_min : ℝ))) ≤ (2 : ℝ) ^ t * (B₂ / B₁) := by
    have hm1 := hdioph_lo.trans (mul_le_mul_of_nonneg_left (horb t ht).2 (by positivity))
    calc (3 : ℝ) ^ shortcutOnes (parityVec t y₀) * ((y₀ : ℝ) / (B₁ * (x_min : ℝ)))
        = ((3 : ℝ) ^ shortcutOnes (parityVec t y₀) * (y₀ : ℝ)) / (B₁ * (x_min : ℝ)) := by ring
      _ ≤ ((2 : ℝ) ^ t * (B₂ * (x_min : ℝ))) / (B₁ * (x_min : ℝ)) := div_le_div_of_nonneg_right hm1 hden_pos.le
      _ = (2 : ℝ) ^ t * (B₂ / B₁) := by field_simp [hB1_pos.ne', hx_pos.ne']
  have hupper_2 : (2 : ℝ) ^ t * (B₁ * (x_min : ℝ)) ≤ (3 : ℝ) ^ shortcutOnes (parityVec t y₀) * Real.exp η * (y₀ : ℝ) := by
    have hexp_le : Real.exp ((t : ℝ) / (3 * (x_min : ℝ))) ≤ Real.exp η := Real.exp_le_exp.mpr ((div_le_div_of_nonneg_right (by exact_mod_cast ht) (by positivity)).trans hk_gap.le)
    calc (2 : ℝ) ^ t * (B₁ * (x_min : ℝ)) ≤ (2 : ℝ) ^ t * (iterShortcut t y₀ : ℝ) := mul_le_mul_of_nonneg_left (horb t ht).1 (by positivity)
      _ ≤ (3 : ℝ) ^ shortcutOnes (parityVec t y₀) * Real.exp ((t : ℝ) / (3 * (x_min : ℝ))) * (y₀ : ℝ) := hprod_raw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_pow (by positivity)) hy0_pos.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hy0_pos.le
  have hl_lo := Real.log_le_log (by positivity) hlower_3
  rw [Real.log_mul (by positivity) (div_pos hy0_pos hden_pos).ne', Real.log_pow, Real.log_mul (by positivity) (div_pos (by linarith : 0 < B₂) hB1_pos).ne', Real.log_pow] at hl_lo
  have hl_hi := Real.log_le_log (by positivity) hupper_2
  rw [Real.log_mul (by positivity) hden_pos.ne', Real.log_pow, Real.log_mul (by positivity) hy0_pos.ne', Real.log_mul (by positivity) (Real.exp_pos η).ne', Real.log_pow, Real.log_exp] at hl_hi
  have hlog3_gt1 : (1 : ℝ) ≤ Real.log 3 := by simpa using Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
  have hl_div : Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ))) = Real.log (y₀ : ℝ) - Real.log (B₁ * (x_min : ℝ)) := Real.log_div hy0_pos.ne' hden_pos.ne'
  constructor
  · have hdiv := (div_le_iff₀ hl3).mpr (by nlinarith [mul_le_mul_of_nonneg_left hlog3_gt1 hη.le] :
        (t : ℝ) * Real.log 2 - Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ))) - η * Real.log 3 ≤ (shortcutOnes (parityVec t y₀) : ℝ) * Real.log 3)
    have hid : ((t : ℝ) * Real.log 2 - Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ))) - η * Real.log 3) / Real.log 3 = a_y - η + (t : ℝ) * (Real.log 2 / Real.log 3) := by dsimp [a_y]; field_simp [hl3.ne']; ring
    linarith
  · have hdiv := (le_div_iff₀ hl3).mpr (by linarith : (shortcutOnes (parityVec t y₀) : ℝ) * Real.log 3 ≤ (t : ℝ) * Real.log 2 + Real.log (B₂ / B₁) - Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ))))
    have hid : ((t : ℝ) * Real.log 2 + Real.log (B₂ / B₁) - Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ)))) / Real.log 3 = (a_y - η) + (Real.log (B₂ / B₁) / Real.log 3 + 2 * η) + (t : ℝ) * (Real.log 2 / Real.log 3) - η := by dsimp [a_y]; field_simp [hl3.ne']; ring
    linarith

private lemma ehb_near_exits_le {S x_min k₀ : ℕ} {B₁ B₂ : ℝ} (hS : 1 ≤ S) (hcyc : iterShortcut S x_min = x_min) :
    let I_hov := hoverBandSet S x_min B₁ B₂
    let I_deep := I_hov.filter (fun t => ∀ j ≤ k₀, B₁ * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧ (iterShortcut (t + j) x_min : ℝ) ≤ B₂ * (x_min : ℝ))
    (I_hov \ I_deep).card ≤ (hoverExitSet S x_min B₁ B₂).card * (k₀ + 128) := by
  intro I_hov I_deep; let I_near := I_hov \ I_deep; let E_exit := hoverExitSet S x_min B₁ B₂
  have hex_j : ∀ t ∈ I_near, ∃ j : ℕ, 1 ≤ j ∧ j ≤ k₀ ∧ (t + j - 1) % S ∈ E_exit := fun t ht => by
    have ht_mem := Finset.mem_sdiff.mp ht; have ht_band := (Finset.mem_filter.mp ht_mem.1).2
    have hbad : ∃ j ≤ k₀, ¬ (B₁ * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧ (iterShortcut (t + j) x_min : ℝ) ≤ B₂ * (x_min : ℝ)) := by
      by_contra hnone; push Not at hnone; exact ht_mem.2 (Finset.mem_filter.mpr ⟨ht_mem.1, hnone⟩)
    let j := Nat.find hbad; have hj_spec := Nat.find_spec hbad
    have hj1 : 1 ≤ j := by
      by_contra hj0; have hjz : j = 0 := (by omega)
      have hj2' : ¬ (B₁ * (x_min : ℝ) ≤ (iterShortcut (t + 0) x_min : ℝ) ∧ (iterShortcut (t + 0) x_min : ℝ) ≤ B₂ * (x_min : ℝ)) := hjz ▸ hj_spec.2
      rw [add_zero] at hj2'; exact hj2' ht_band
    have hj_prev : ∀ i < j, B₁ * (x_min : ℝ) ≤ (iterShortcut (t + i) x_min : ℝ) ∧ (iterShortcut (t + i) x_min : ℝ) ≤ B₂ * (x_min : ℝ) := fun i hi => by
      by_contra hnot; exact Nat.find_min hbad hi ⟨by omega, hnot⟩
    refine ⟨j, hj1, hj_spec.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hS), ?_⟩, ?_⟩⟩
    · rw [← iterShortcut_periodic_mod hcyc (t + j - 1), show t + j - 1 = t + (j - 1) by omega]; exact hj_prev (j - 1) (by omega)
    · intro hnext; have hn2 := (Finset.mem_filter.mp hnext).2
      have hmod_next : ((t + j - 1) % S + 1) % S = (t + j) % S := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show t + j - 1 + 1 = t + j by omega]
      rw [hmod_next, ← iterShortcut_periodic_mod hcyc (t + j)] at hn2; exact hj_spec.2 hn2
  let phi : ℕ → ℕ × ℕ := fun t => if h : t ∈ I_near then let j := (hex_j t h).choose; ((t + j - 1) % S, j - 1) else (0, 0)
  have hmaps : Set.MapsTo phi (I_near : Set ℕ) ((E_exit ×ˢ Finset.range k₀ : Finset (ℕ × ℕ)) : Set _) := fun t ht => by
    have ht' := Finset.mem_coe.mp ht; simp only [phi, ht', ↓reduceDIte]
    rcases (hex_j t ht').choose_spec with ⟨_, _, he_mem⟩; exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨he_mem, Finset.mem_range.mpr (by omega)⟩)
  have hinj : Set.InjOn phi (I_near : Set ℕ) := fun t₁ ht1 t₂ ht2 heq => by
    have ht1' := Finset.mem_coe.mp ht1; have ht2' := Finset.mem_coe.mp ht2; simp only [phi, ht1', ht2', ↓reduceDIte] at heq
    have ht1_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht1').1).1
    have ht2_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht2').1).1
    set j₁ := (hex_j t₁ ht1').choose; set j₂ := (hex_j t₂ ht2').choose
    have hj1 := (hex_j t₁ ht1').choose_spec.1; have hj2 := (hex_j t₂ ht2').choose_spec.1; have hj_eq : j₁ - 1 = j₂ - 1 := congrArg Prod.snd heq
    have hmod1 : (t₁ + (j₁ - 1)) % S = (t₂ + (j₁ - 1)) % S := by
      have he_mod : (t₁ + j₁ - 1) % S = (t₂ + j₂ - 1) % S := congrArg Prod.fst heq
      rwa [show t₁ + (j₁ - 1) = t₁ + j₁ - 1 by omega, show t₂ + (j₁ - 1) = t₂ + j₂ - 1 by omega]
    have hdvdS : (S : ℤ) ∣ ((t₁ : ℤ) - t₂) := by
      apply Int.dvd_of_emod_eq_zero
      have hsub := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hmod1 : (((t₁ + (j₁ - 1) : ℕ) : ℤ) % S) = (((t₂ + (j₁ - 1) : ℕ) : ℤ) % S))
      push_cast at hsub; simpa [show (t₁ : ℤ) + (j₁ - 1) - ((t₂ : ℤ) + (j₁ - 1)) = (t₁ : ℤ) - t₂ by ring] using hsub
    obtain ⟨q, hq⟩ := hdvdS
    have hq0 : q = 0 := by
      by_contra hqn
      have h1 : (S : ℤ) ≤ |((t₁ : ℤ) - t₂)| := by rw [hq, abs_mul, abs_of_pos (by exact_mod_cast hS)]; exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hqn)
      have h2 : |((t₁ : ℤ) - t₂)| < (S : ℤ) := by rw [abs_lt]; constructor <;> omega
      linarith
    rw [hq0, mul_zero] at hq; omega
  exact (Finset.card_le_card_of_injOn phi hmaps hinj).trans (by rw [Finset.card_product, Finset.card_range]; exact Nat.mul_le_mul_left _ (by omega))

private lemma ehb_deep_tube_card_le {x_min k₀ N_buck F W : ℕ} {B₁ B₂ ε_s W_0 W_strip η : ℝ}
    (hx3 : 3 ≤ x_min) (hW : W < 128) (hB1 : 1 ≤ B₁) (hB12 : B₁ ≤ B₂) (hεs : 0 < ε_s) (hη : 0 < η)
    (hW0 : W_0 = Real.log (B₂ / B₁) / Real.log 3) (hWs : W_strip = W_0 + 2 * η + ε_s) (hW_nn : 0 ≤ W_strip)
    (hfit : ((24 + 41 : ℕ) : ℝ) * W_strip + (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < W + 1)
    (hNb : N_buck = Nat.floor ((W_0 + η) / ε_s) + 1) (hF_cert : (iterTubeTree W 24 41 64 (initTubeTree W)).foldMax ≤ F)
    (hk_gap : (k₀ : ℝ) / (3 * (x_min : ℝ)) < η)
    {I_deep : Finset ℕ} (hI_sub : ∀ t ∈ I_deep, ∀ j ≤ k₀,
      B₁ * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧ (iterShortcut (t + j) x_min : ℝ) ≤ B₂ * (x_min : ℝ))
    (hinj_word : Set.InjOn (fun t => parityVec k₀ (iterShortcut t x_min)) (I_deep : Set ℕ)) :
    (I_deep.card : ℝ) ≤ (N_buck : ℝ) * (2 : ℝ) ^ (64 : ℕ) * (F : ℝ) ^ (k₀ / 64) := by
  let toFun : List Bool → Fin k₀ → Bool := fun l i => l.getD i.1 false
  let Img := I_deep.image (fun t => parityVec k₀ (iterShortcut t x_min))
  let U : Finset (Fin k₀ → Bool) := (Finset.range N_buck).biUnion fun j =>
    Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) (-((j : ℝ) + 1) * ε_s) W_strip k₀)
  have hinj_toFun : Set.InjOn toFun (Img : Set (List Bool)) := fun _ hl1 _ hl2 heq => by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hl1) with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp (Finset.mem_coe.mp hl2) with ⟨_, _, rfl⟩; exact ehb_eq_of_getD heq
  have hmaps_U : Set.MapsTo toFun (Img : Set (List Bool)) (U : Set (Fin k₀ → Bool)) := fun l hl => by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hl) with ⟨t, ht, rfl⟩
    have horb_t : ∀ j ≤ k₀, B₁ * (x_min : ℝ) ≤ (iterShortcut j (iterShortcut t x_min) : ℝ) ∧ (iterShortcut j (iterShortcut t x_min) : ℝ) ≤ B₂ * (x_min : ℝ) := fun j hj => by rw [← iterShortcut_add]; exact hI_sub t ht j hj
    have hstrip := ehb_inFixedStrip_of_band hx3 hB1 hB12 hη (iterShortcut t x_min) horb_t hk_gap
    rw [Finset.mem_coe, Finset.mem_biUnion]
    set a_y := -Real.log ((iterShortcut t x_min : ℝ) / (B₁ * (x_min : ℝ))) / Real.log 3
    set j := Nat.floor (-(a_y - η) / ε_s)
    have hneg_nn : 0 ≤ -(a_y - η) := by linarith [hstrip.2.1]
    have hj_lt : j < N_buck := by have := Nat.floor_mono (div_le_div_of_nonneg_right (by rw [hW0]; linarith [hstrip.1] : -(a_y - η) ≤ W_0 + η) hεs.le); omega
    refine ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hs => ?_⟩⟩
    have hj_lo : (j : ℝ) * ε_s ≤ -(a_y - η) := (le_div_iff₀ hεs).mp (Nat.floor_le (div_nonneg hneg_nn hεs.le))
    have hj_hi : -(a_y - η) < ((j : ℝ) + 1) * ε_s := (div_lt_iff₀ hεs).mp (Nat.lt_floor_add_one _)
    have hsub := hstrip.2.2 s hs
    have hj_hi' : -(↑j + 1) * ε_s < a_y - η := by rw [neg_mul]; linarith
    have hj_lo' : a_y - η ≤ -(↑j + 1) * ε_s + ε_s := by rw [show -(↑j + 1 : ℝ) * ε_s + ε_s = -(↑j * ε_s) by ring]; linarith
    exact ⟨by linarith [hsub.1, hj_hi'], by rw [hWs, hW0]; linarith [hsub.2, hj_lo']⟩
  have hcard_le_U : I_deep.card ≤ U.card := by rw [(Finset.card_image_of_injOn hinj_word).symm]; exact Finset.card_le_card_of_injOn toFun hmaps_U hinj_toFun
  have hrow : ∀ j ∈ Finset.range N_buck, (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) (-((j : ℝ) + 1) * ε_s) W_strip k₀)).card ≤ 2 ^ 64 * F ^ (k₀ / 64) := fun _ _ =>
    (fixedStrip_tube_card_bound hW (by decide : 1 ≤ 64) _ W_strip hW_nn hfit).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_cert _))
  exact (by exact_mod_cast hcard_le_U.trans (Finset.card_biUnion_le.trans ((Finset.sum_le_sum hrow).trans (by simp))) :
    (I_deep.card : ℝ) ≤ ((N_buck * (2 ^ 64 * F ^ (k₀ / 64)) : ℕ) : ℝ)).trans_eq (by push_cast; ring)

private lemma ehb_small_xmin_cap {x_min k₀ C_ceil X_small : ℕ} {η : ℝ} (_hx3 : 3 ≤ x_min) (_hC : 4 ≤ C_ceil)
    (hη : 0 < η) (hk0_le : 2 ^ k₀ ≤ C_ceil * x_min) (hk_ge : η * (3 * (x_min : ℝ)) ≤ (k₀ : ℝ))
    (hXs : (3 / (3 * η * Real.log 2) + (C_ceil : ℝ) + 1) ^ 2 ≤ (X_small : ℝ)) : (x_min : ℝ) ≤ (X_small : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast (by omega : 0 < x_min)
  have hC_pos : (0 : ℝ) < (C_ceil : ℝ) := by exact_mod_cast (by omega : 0 < C_ceil)
  have h2k_ub : (k₀ : ℝ) ≤ Real.log ((C_ceil : ℝ) * (x_min : ℝ)) / Real.log 2 := by
    have hl := Real.log_le_log (by positivity) (by exact_mod_cast hk0_le : (2 : ℝ) ^ k₀ ≤ (C_ceil : ℝ) * (x_min : ℝ))
    rw [Real.log_pow] at hl; exact (le_div_iff₀ hl2).mpr hl
  have hlogx : Real.log ((C_ceil : ℝ) * (x_min : ℝ)) ≤ 2 * Real.sqrt (x_min : ℝ) + (C_ceil : ℝ) := by
    have h1 := Real.log_mul hC_pos.ne' hx_pos.ne'
    have hC_log : Real.log (C_ceil : ℝ) ≤ (C_ceil : ℝ) := (Real.log_le_sub_one_of_pos hC_pos).trans (by linarith)
    have hsqrt : Real.log (x_min : ℝ) ≤ 2 * Real.sqrt (x_min : ℝ) := by
      have hls := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)
      have h2 : Real.log (x_min : ℝ) = 2 * Real.log (Real.sqrt (x_min : ℝ)) := by rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]; ring
      linarith
    linarith
  have hcomb : 3 * η * Real.log 2 * (x_min : ℝ) ≤ 2 * Real.sqrt (x_min : ℝ) + (C_ceil : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right (hk_ge.trans h2k_ub) hl2.le; rw [div_mul_cancel₀ _ hl2.ne'] at hmul; linarith
  have hx_nn : 0 ≤ (x_min : ℝ) := Nat.cast_nonneg x_min
  have hsqrt_le : Real.sqrt (x_min : ℝ) ≤ 3 / (3 * η * Real.log 2) + (C_ceil : ℝ) + 1 := by
    have h1 : 3 * η * Real.log 2 * (Real.sqrt (x_min : ℝ)) ^ 2 ≤ 2 * Real.sqrt (x_min : ℝ) + (C_ceil : ℝ) := by rw [Real.sq_sqrt hx_nn]; linarith
    by_contra hgt
    have hs_gt : 3 / (3 * η * Real.log 2) + (C_ceil : ℝ) + 1 < Real.sqrt (x_min : ℝ) := not_le.mp hgt
    have hlin : (3 * η * Real.log 2) * (Real.sqrt (x_min : ℝ)) > 3 := by
      have hm := mul_lt_mul_of_pos_left (by linarith : 3 / (3 * η * Real.log 2) < Real.sqrt (x_min : ℝ)) (by positivity : 0 < 3 * η * Real.log 2)
      rwa [mul_div_cancel₀ _ (by positivity)] at hm
    have hs_C : (C_ceil : ℝ) < Real.sqrt (x_min : ℝ) := by linarith [(by positivity : 0 ≤ 3 / (3 * η * Real.log 2))]
    nlinarith [Real.sqrt_nonneg (x_min : ℝ)]
  calc (x_min : ℝ) = (Real.sqrt (x_min : ℝ)) ^ 2 := (Real.sq_sqrt hx_nn).symm
    _ ≤ (3 / (3 * η * Real.log 2) + (C_ceil : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    _ ≤ (X_small : ℝ) := hXs

private lemma ehb_deep_card_bound {S x_min k₀ N_buck F W C_ceil X_small : ℕ} {B₁ B₂ ε_s W_0 W_strip η h_r B_exp C_F C_main C_small C_tube : ℝ}
    (_hS : 1 ≤ S) (hx3 : 3 ≤ x_min) (hW : W < 128) (hF : 1 ≤ F) (hC4 : 4 ≤ C_ceil) (hB1 : 1 ≤ B₁) (hB12 : B₁ ≤ B₂)
    (hεs : 0 < ε_s) (hη : 0 < η) (hW0 : W_0 = Real.log (B₂ / B₁) / Real.log 3) (hWs : W_strip = W_0 + 2 * η + ε_s) (hW_nn : 0 ≤ W_strip)
    (hfit : ((24 + 41 : ℕ) : ℝ) * W_strip + (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < W + 1)
    (hNb : N_buck = Nat.floor ((W_0 + η) / ε_s) + 1) (hF_cert : (iterTubeTree W 24 41 64 (initTubeTree W)).foldMax ≤ F)
    (hhr_eq : h_r = Real.log (F : ℝ) / ((64 : ℝ) * Real.log 2)) (hBexp_eq : B_exp = (C_ceil : ℝ) / B₂)
    (hCF_eq : C_F = (F : ℝ) * Real.exp (Real.log (F : ℝ) * Real.log B_exp / ((64 : ℝ) * Real.log 2)))
    (hCM_eq : C_main = (N_buck : ℝ) * (2 : ℝ) ^ (64 : ℕ) * C_F)
    (hXs : (3 / (3 * η * Real.log 2) + (C_ceil : ℝ) + 1) ^ 2 ≤ (X_small : ℝ)) (hCS_eq : C_small = (C_ceil : ℝ) * (X_small : ℝ))
    (hCt_eq : C_tube = max C_main C_small + 1) (hk_le_cx : 2 ^ k₀ ≤ C_ceil * x_min)
    {I_deep : Finset ℕ} (hI_sub : ∀ t ∈ I_deep, ∀ j ≤ k₀, B₁ * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧ (iterShortcut (t + j) x_min : ℝ) ≤ B₂ * (x_min : ℝ))
    (hinj_word : Set.InjOn (fun t => parityVec k₀ (iterShortcut t x_min)) (I_deep : Set ℕ)) :
    (I_deep.card : ℝ) ≤ C_tube * (B₂ * (x_min : ℝ)) ^ h_r := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB2_1 : (1 : ℝ) ≤ B₂ := by linarith
  have hBexp_pos : 0 < B_exp := by rw [hBexp_eq]; exact div_pos (by exact_mod_cast (by omega : 0 < C_ceil)) (by linarith)
  have hhr_nn : 0 ≤ h_r := by rw [hhr_eq]; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hF)) (by positivity)
  have hBx_pos : 0 < B₂ * (x_min : ℝ) := mul_pos (by linarith) (by exact_mod_cast (by omega : 0 < x_min))
  have hBx_ge1 : (1 : ℝ) ≤ B₂ * (x_min : ℝ) := one_le_mul_of_one_le_of_one_le hB2_1 (by exact_mod_cast (by omega : 1 ≤ x_min))
  have hCF_nn : 0 ≤ C_F := by rw [hCF_eq]; positivity
  have hCM_nn : 0 ≤ C_main := by rw [hCM_eq]; positivity
  have hCS_nn : 0 ≤ C_small := by rw [hCS_eq]; positivity
  have hCt_pos : 0 < C_tube := by rw [hCt_eq]; positivity
  by_cases hk_gap : (k₀ : ℝ) / (3 * (x_min : ℝ)) < η
  · have hdeep_U := ehb_deep_tube_card_le hx3 hW hB1 hB12 hεs hη hW0 hWs hW_nn hfit hNb hF_cert hk_gap hI_sub hinj_word
    have h2k_ub : (2 : ℝ) ^ k₀ ≤ B_exp * (B₂ * (x_min : ℝ)) := by
      have h1 : (2 : ℝ) ^ k₀ ≤ (C_ceil : ℝ) * (x_min : ℝ) := by exact_mod_cast hk_le_cx
      rw [hBexp_eq, ← mul_assoc, div_mul_cancel₀ _ (by linarith : B₂ ≠ 0)]; exact h1
    have hk_log : (k₀ : ℝ) ≤ (Real.log B_exp + Real.log (B₂ * (x_min : ℝ))) / Real.log 2 := by
      have hl := Real.log_le_log (by positivity) h2k_ub
      have hBmul : (B_exp * (B₂ * (x_min : ℝ))) ≠ 0 := (mul_pos hBexp_pos hBx_pos).ne'
      rw [Real.log_pow, Real.log_mul hBexp_pos.ne' hBx_pos.ne'] at hl; exact (le_div_iff₀ hl2).mpr hl
    have hkdiv_le : ((k₀ / 64 : ℕ) : ℝ) ≤ (Real.log B_exp + Real.log (B₂ * (x_min : ℝ))) / ((64 : ℝ) * Real.log 2) + 1 := by
      have h1 : ((k₀ / 64 : ℕ) : ℝ) ≤ (k₀ : ℝ) / 64 := (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_le_self k₀ 64)
      have h2 := div_le_div_of_nonneg_right hk_log (by norm_num : (0 : ℝ) ≤ 64); rw [div_div, mul_comm (Real.log 2) 64] at h2; linarith
    have hFk_le : (F : ℝ) ^ (k₀ / 64) ≤ C_F * (B₂ * (x_min : ℝ)) ^ h_r := by
      have hF_ge1 : (1 : ℝ) ≤ (F : ℝ) := by exact_mod_cast hF
      have hF_pos : (0 : ℝ) < (F : ℝ) := by linarith
      rw [← Real.rpow_natCast (F : ℝ) (k₀ / 64)]
      refine (Real.rpow_le_rpow_of_exponent_le hF_ge1 hkdiv_le).trans_eq ?_
      rw [Real.rpow_add hF_pos, Real.rpow_one, Real.rpow_def_of_pos hF_pos, Real.rpow_def_of_pos hBx_pos]
      have harg : Real.log (F : ℝ) * ((Real.log B_exp + Real.log (B₂ * (x_min : ℝ))) / ((64 : ℝ) * Real.log 2)) =
          Real.log (F : ℝ) * Real.log B_exp / ((64 : ℝ) * Real.log 2) + h_r * Real.log (B₂ * (x_min : ℝ)) := by rw [hhr_eq]; field_simp [hl2.ne']
      rw [harg, Real.exp_add, mul_comm h_r (Real.log (B₂ * (x_min : ℝ)))]
      calc _ = ((F : ℝ) * Real.exp (Real.log (F : ℝ) * Real.log B_exp / ((64 : ℝ) * Real.log 2))) * Real.exp (Real.log (B₂ * (x_min : ℝ)) * h_r) := by ring
        _ = C_F * Real.exp (Real.log (B₂ * (x_min : ℝ)) * h_r) := by rw [← hCF_eq]
    calc (I_deep.card : ℝ) ≤ (N_buck : ℝ) * (2 : ℝ) ^ (64 : ℕ) * (F : ℝ) ^ (k₀ / 64) := hdeep_U
      _ ≤ (N_buck : ℝ) * (2 : ℝ) ^ (64 : ℕ) * (C_F * (B₂ * (x_min : ℝ)) ^ h_r) := mul_le_mul_of_nonneg_left hFk_le (by positivity)
      _ = C_main * (B₂ * (x_min : ℝ)) ^ h_r := by rw [hCM_eq]; ring
      _ ≤ C_tube * (B₂ * (x_min : ℝ)) ^ h_r := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by rw [hCt_eq]; linarith)) (by positivity)
  · have hx_cap := ehb_small_xmin_cap hx3 hC4 hη hk_le_cx ((le_div_iff₀ (by positivity)).mp (not_lt.mp hk_gap)) hXs
    have hcard_word : I_deep.card ≤ 2 ^ k₀ := by
      have hmaps : Set.MapsTo (fun t => (fun i : Fin k₀ => (parityVec k₀ (iterShortcut t x_min)).getD i.1 false)) (I_deep : Set ℕ) ((Finset.univ : Finset (Fin k₀ → Bool)) : Set _) := fun _ _ => Finset.mem_univ _
      have hinj_fin : Set.InjOn (fun t => (fun i : Fin k₀ => (parityVec k₀ (iterShortcut t x_min)).getD i.1 false)) (I_deep : Set ℕ) := fun t₁ ht1 t₂ ht2 heq => hinj_word ht1 ht2 (ehb_eq_of_getD heq)
      simpa using Finset.card_le_card_of_injOn _ hmaps hinj_fin
    calc (I_deep.card : ℝ) ≤ (2 : ℝ) ^ k₀ := by exact_mod_cast hcard_word
      _ ≤ (C_ceil : ℝ) * (x_min : ℝ) := by exact_mod_cast hk_le_cx
      _ ≤ C_small := by rw [hCS_eq]; exact mul_le_mul_of_nonneg_left hx_cap (Nat.cast_nonneg _)
      _ ≤ C_tube := (le_max_right _ _).trans (by rw [hCt_eq]; linarith)
      _ ≤ C_tube * (B₂ * (x_min : ℝ)) ^ h_r := le_mul_of_one_le_right hCt_pos.le (Real.one_le_rpow hBx_ge1 hhr_nn)

/-- **General Arbitrary-Altitude Hover-Band Tube Bound (`Track 54A`):** -/
theorem elevated_hover_band_general_tube_card_bound
    {W F : ℕ} {B₁ B₂ : ℝ} (hW : W < 128) (hF : 1 ≤ F) (hF_cert : (iterTubeTree W 24 41 64 (initTubeTree W)).foldMax ≤ F)
    (hB1 : 1 ≤ B₁) (hB12 : B₁ ≤ B₂)
    (hfit0 : (65 : ℝ) * (Real.log (B₂ / B₁) / Real.log 3) +
      (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < (W + 1 : ℝ)) :
    ∃ C_tube : ℝ, 0 < C_tube ∧
      ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        ((hoverBandSet S x_min B₁ B₂).card : ℝ) ≤
          ((hoverExitSet S x_min B₁ B₂).card : ℝ) * ((hoverBoxScale x_min B₂ + 128 : ℕ) : ℝ) +
          C_tube * (B₂ * (x_min : ℝ)) ^ (Real.log (F : ℝ) / ((64 : ℝ) * Real.log 2)) := by
  let err_r : ℝ := (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)|
  obtain ⟨W_0, hW0_eq⟩ : ∃ x : ℝ, x = Real.log (B₂ / B₁) / Real.log 3 := ⟨_, rfl⟩
  let gap_W : ℝ := (W + 1 : ℝ) - (65 * W_0 + err_r)
  have hgap_pos : 0 < gap_W := by dsimp [gap_W, err_r]; rw [hW0_eq]; linarith
  obtain ⟨ε_s, hεs_eq⟩ : ∃ x : ℝ, x = gap_W / (4 * 65) := ⟨_, rfl⟩
  obtain ⟨η, hη_eq⟩ : ∃ x : ℝ, x = gap_W / (4 * 65) := ⟨_, rfl⟩
  have hεs_pos : 0 < ε_s := by rw [hεs_eq]; positivity
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  obtain ⟨W_strip, hWs_eq⟩ : ∃ x : ℝ, x = W_0 + 2 * η + ε_s := ⟨_, rfl⟩
  have hW0_nn : 0 ≤ W_0 := by rw [hW0_eq]; exact div_nonneg (Real.log_nonneg ((one_le_div (by linarith : 0 < B₁)).mpr hB12)) (Real.log_pos (by norm_num)).le
  have hW_nn : 0 ≤ W_strip := by rw [hWs_eq]; positivity
  have hfit : ((24 + 41 : ℕ) : ℝ) * W_strip + err_r < W + 1 := by
    have hmul : (65 : ℝ) * (2 * η + ε_s) = (3 / 4 : ℝ) * gap_W := by rw [hη_eq, hεs_eq]; ring
    rw [show (24 + 41 : ℕ) = 65 by decide, Nat.cast_ofNat, hWs_eq]; linarith [mul_add (65 : ℝ) W_0 (2 * η + ε_s)]
  obtain ⟨N_buck, hNb_eq⟩ : ∃ n : ℕ, n = Nat.floor ((W_0 + η) / ε_s) + 1 := ⟨_, rfl⟩
  obtain ⟨C_ceil, hCc_eq⟩ : ∃ n : ℕ, n = 4 * (Nat.ceil B₂ + 1) := ⟨_, rfl⟩
  have hC4 : 4 ≤ C_ceil := by have : 1 ≤ Nat.ceil B₂ := Nat.one_le_ceil_iff.mpr (by linarith); omega
  obtain ⟨h_r, hhr_eq⟩ : ∃ x : ℝ, x = Real.log (F : ℝ) / ((64 : ℝ) * Real.log 2) := ⟨_, rfl⟩
  obtain ⟨B_exp, hBexp_eq⟩ : ∃ x : ℝ, x = (C_ceil : ℝ) / B₂ := ⟨_, rfl⟩
  obtain ⟨C_F, hCF_eq⟩ : ∃ x : ℝ, x = (F : ℝ) * Real.exp (Real.log (F : ℝ) * Real.log B_exp / ((64 : ℝ) * Real.log 2)) := ⟨_, rfl⟩
  obtain ⟨C_main, hCM_eq⟩ : ∃ x : ℝ, x = (N_buck : ℝ) * (2 : ℝ) ^ (64 : ℕ) * C_F := ⟨_, rfl⟩
  obtain ⟨X_small, hXs⟩ := exists_nat_ge ((3 / (3 * η * Real.log 2) + (C_ceil : ℝ) + 1) ^ 2)
  obtain ⟨C_small, hCS_eq⟩ : ∃ x : ℝ, x = (C_ceil : ℝ) * (X_small : ℝ) := ⟨_, rfl⟩
  obtain ⟨C_tube, hCt_eq⟩ : ∃ x : ℝ, x = max C_main C_small + 1 := ⟨_, rfl⟩
  have hCF_nn : 0 ≤ C_F := by rw [hCF_eq]; positivity
  have hCM_nn : 0 ≤ C_main := by rw [hCM_eq]; positivity
  have hCS_nn : 0 ≤ C_small := by rw [hCS_eq]; positivity
  have hCt_pos : 0 < C_tube := by rw [hCt_eq]; positivity
  refine ⟨C_tube, hCt_pos, fun S x_min hS hx3 hcyc hprim => ?_⟩
  set k_B := hoverBoxScale x_min B₂; let I_hov := hoverBandSet S x_min B₁ B₂
  let I_deep := I_hov.filter (fun t => ∀ j ≤ k_B, B₁ * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧ (iterShortcut (t + j) x_min : ℝ) ≤ B₂ * (x_min : ℝ))
  have hI_split : (I_hov.card : ℝ) = ((I_hov \ I_deep).card : ℝ) + (I_deep.card : ℝ) := by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.filter_subset _ _)] : I_hov.card = (I_hov \ I_deep).card + I_deep.card)
  have hnear_le : ((I_hov \ I_deep).card : ℝ) ≤ ((hoverExitSet S x_min B₁ B₂).card : ℝ) * ((k_B + 128 : ℕ) : ℝ) := by
    exact_mod_cast ehb_near_exits_le (B₁ := B₁) (B₂ := B₂) (k₀ := k_B) hS hcyc
  have hk_le_cx : 2 ^ k_B ≤ C_ceil * x_min := by
    have hlog := Nat.pow_log_le_self 2 (Nat.mul_ne_zero (Nat.succ_ne_zero (Nat.ceil B₂)) (by omega : x_min ≠ 0))
    have hk_pow : 2 ^ k_B = 4 * 2 ^ Nat.log 2 ((Nat.ceil B₂ + 1) * x_min) := by dsimp [k_B, hoverBoxScale]; rw [pow_add]; norm_num; ring
    calc 2 ^ k_B = 4 * 2 ^ Nat.log 2 ((Nat.ceil B₂ + 1) * x_min) := hk_pow
      _ ≤ 4 * ((Nat.ceil B₂ + 1) * x_min) := Nat.mul_le_mul_left 4 hlog
      _ = C_ceil * x_min := by rw [hCc_eq]; ring
  have hinj_word : Set.InjOn (fun t => parityVec k_B (iterShortcut t x_min)) (I_deep : Set ℕ) :=
    (hover_band_local_box_word_inj hS (by omega) hB1 hB12 hcyc hprim).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hdeep_le := ehb_deep_card_bound hS hx3 hW hF hC4 hB1 hB12 hεs_pos hη_pos hW0_eq hWs_eq hW_nn hfit hNb_eq hF_cert
    hhr_eq hBexp_eq hCF_eq hCM_eq hXs hCS_eq hCt_eq hk_le_cx (fun t ht => (Finset.mem_filter.mp ht).2) hinj_word
  rw [← hhr_eq]; linarith

/-- **General Arbitrary-Altitude Deep-Subset Card Bound (`Track 54A`, reused in `#525`):**
Bounds any subset `I_sub ⊆ hoverBandSet S x_min B₁ B₂` whose points remain in `[B₁ * x_min, B₂ * x_min]`
throughout `[t, t + hoverBoxScale x_min B₂]`, with zero `hoverExitSet` overhead. -/
theorem elevated_hover_band_deep_subset_card_bound
    {W F : ℕ} {B₁ B₂ : ℝ} (hW : W < 128) (hF : 1 ≤ F) (hF_cert : (iterTubeTree W 24 41 64 (initTubeTree W)).foldMax ≤ F)
    (hB1 : 1 ≤ B₁) (hB12 : B₁ ≤ B₂)
    (hfit0 : (65 : ℝ) * (Real.log (B₂ / B₁) / Real.log 3) +
      (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < (W + 1 : ℝ)) :
    ∃ C_tube : ℝ, 0 < C_tube ∧
      ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        ∀ (I_sub : Finset ℕ), I_sub ⊆ hoverBandSet S x_min B₁ B₂ →
          (∀ t ∈ I_sub, ∀ j ≤ hoverBoxScale x_min B₂,
            B₁ * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
            (iterShortcut (t + j) x_min : ℝ) ≤ B₂ * (x_min : ℝ)) →
          (I_sub.card : ℝ) ≤ C_tube * (B₂ * (x_min : ℝ)) ^ (Real.log (F : ℝ) / ((64 : ℝ) * Real.log 2)) := by
  let err_r : ℝ := (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)|
  obtain ⟨W_0, hW0_eq⟩ : ∃ x : ℝ, x = Real.log (B₂ / B₁) / Real.log 3 := ⟨_, rfl⟩
  let gap_W : ℝ := (W + 1 : ℝ) - (65 * W_0 + err_r)
  have hgap_pos : 0 < gap_W := by dsimp [gap_W, err_r]; rw [hW0_eq]; linarith
  obtain ⟨ε_s, hεs_eq⟩ : ∃ x : ℝ, x = gap_W / (4 * 65) := ⟨_, rfl⟩
  obtain ⟨η, hη_eq⟩ : ∃ x : ℝ, x = gap_W / (4 * 65) := ⟨_, rfl⟩
  have hεs_pos : 0 < ε_s := by rw [hεs_eq]; positivity
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  obtain ⟨W_strip, hWs_eq⟩ : ∃ x : ℝ, x = W_0 + 2 * η + ε_s := ⟨_, rfl⟩
  have hW0_nn : 0 ≤ W_0 := by rw [hW0_eq]; exact div_nonneg (Real.log_nonneg ((one_le_div (by linarith : 0 < B₁)).mpr hB12)) (Real.log_pos (by norm_num)).le
  have hW_nn : 0 ≤ W_strip := by rw [hWs_eq]; positivity
  have hfit : ((24 + 41 : ℕ) : ℝ) * W_strip + err_r < W + 1 := by
    have hmul : (65 : ℝ) * (2 * η + ε_s) = (3 / 4 : ℝ) * gap_W := by rw [hη_eq, hεs_eq]; ring
    rw [show (24 + 41 : ℕ) = 65 by decide, Nat.cast_ofNat, hWs_eq]; linarith [mul_add (65 : ℝ) W_0 (2 * η + ε_s)]
  obtain ⟨N_buck, hNb_eq⟩ : ∃ n : ℕ, n = Nat.floor ((W_0 + η) / ε_s) + 1 := ⟨_, rfl⟩
  obtain ⟨C_ceil, hCc_eq⟩ : ∃ n : ℕ, n = 4 * (Nat.ceil B₂ + 1) := ⟨_, rfl⟩
  have hC4 : 4 ≤ C_ceil := by have : 1 ≤ Nat.ceil B₂ := Nat.one_le_ceil_iff.mpr (by linarith); omega
  obtain ⟨h_r, hhr_eq⟩ : ∃ x : ℝ, x = Real.log (F : ℝ) / ((64 : ℝ) * Real.log 2) := ⟨_, rfl⟩
  obtain ⟨B_exp, hBexp_eq⟩ : ∃ x : ℝ, x = (C_ceil : ℝ) / B₂ := ⟨_, rfl⟩
  obtain ⟨C_F, hCF_eq⟩ : ∃ x : ℝ, x = (F : ℝ) * Real.exp (Real.log (F : ℝ) * Real.log B_exp / ((64 : ℝ) * Real.log 2)) := ⟨_, rfl⟩
  obtain ⟨C_main, hCM_eq⟩ : ∃ x : ℝ, x = (N_buck : ℝ) * (2 : ℝ) ^ (64 : ℕ) * C_F := ⟨_, rfl⟩
  obtain ⟨X_small, hXs⟩ := exists_nat_ge ((3 / (3 * η * Real.log 2) + (C_ceil : ℝ) + 1) ^ 2)
  obtain ⟨C_small, hCS_eq⟩ : ∃ x : ℝ, x = (C_ceil : ℝ) * (X_small : ℝ) := ⟨_, rfl⟩
  obtain ⟨C_tube, hCt_eq⟩ : ∃ x : ℝ, x = max C_main C_small + 1 := ⟨_, rfl⟩
  have hCF_nn : 0 ≤ C_F := by rw [hCF_eq]; positivity
  have hCM_nn : 0 ≤ C_main := by rw [hCM_eq]; positivity
  have hCS_nn : 0 ≤ C_small := by rw [hCS_eq]; positivity
  have hCt_pos : 0 < C_tube := by rw [hCt_eq]; positivity
  refine ⟨C_tube, hCt_pos, fun S x_min hS hx3 hcyc hprim I_sub hsub hstay => ?_⟩
  set k_B := hoverBoxScale x_min B₂
  have hk_le_cx : 2 ^ k_B ≤ C_ceil * x_min := by
    have hlog := Nat.pow_log_le_self 2 (Nat.mul_ne_zero (Nat.succ_ne_zero (Nat.ceil B₂)) (by omega : x_min ≠ 0))
    have hk_pow : 2 ^ k_B = 4 * 2 ^ Nat.log 2 ((Nat.ceil B₂ + 1) * x_min) := by dsimp [k_B, hoverBoxScale]; rw [pow_add]; norm_num; ring
    calc 2 ^ k_B = 4 * 2 ^ Nat.log 2 ((Nat.ceil B₂ + 1) * x_min) := hk_pow
      _ ≤ 4 * ((Nat.ceil B₂ + 1) * x_min) := Nat.mul_le_mul_left 4 hlog
      _ = C_ceil * x_min := by rw [hCc_eq]; ring
  have hinj_word : Set.InjOn (fun t => parityVec k_B (iterShortcut t x_min)) (I_sub : Set ℕ) :=
    (hover_band_local_box_word_inj hS (by omega) hB1 hB12 hcyc hprim).mono (Finset.coe_subset.mpr hsub)
  have hdeep_le := ehb_deep_card_bound hS hx3 hW hF hC4 hB1 hB12 hεs_pos hη_pos hW0_eq hWs_eq hW_nn hfit hNb_eq hF_cert
    hhr_eq hBexp_eq hCF_eq hCM_eq hXs hCS_eq hCt_eq hk_le_cx hstay hinj_word
  rwa [← hhr_eq]

/-- **Elevated Hover-Band `65/41` Exponent-Shaving Lock (`Track 54A`, `> 72.1%`):** -/
theorem elevated_hover_band_65_41_exponent_shaving_lock
    {B₁ B₂ c₀ : ℝ} (hB1 : 1 ≤ B₁) (hB12 : B₁ ≤ B₂) (hRatio : B₂ / B₁ ≤ 350 / 53)
    (hc0 : 0 < c₀) (_hc0_le : c₀ ≤ 1) :
    ∃ c_hov : ℝ, 0 < c_hov ∧
      ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        c₀ * (S : ℝ) ≤ ((hoverBandSet S x_min B₁ B₂).card : ℝ) -
          ((hoverExitSet S x_min B₁ B₂).card : ℝ) * ((hoverBoxScale x_min B₂ + 128 : ℕ) : ℝ) →
        c_hov * (S : ℝ) ^ (17217 / 10000 : ℝ) ≤ B₂ * (x_min : ℝ) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_ratio : Real.log (B₂ / B₁) / Real.log 3 < 43 / 25 := by
    have hlt := Real.log_lt_log (by positivity) (by norm_num : (350 / 53 : ℝ) ^ 25 < (3 : ℝ) ^ 43)
    rw [Real.log_pow, Real.log_pow] at hlt
    have hle : Real.log (B₂ / B₁) ≤ Real.log (350 / 53 : ℝ) := Real.log_le_log (div_pos (by linarith) (by linarith)) hRatio
    exact (div_lt_div_iff₀ hl3 (by norm_num)).mpr (by push_cast at hlt; linarith)
  have hfit0 : (65 : ℝ) * (Real.log (B₂ / B₁) / Real.log 3) +
      (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < (113 + 1 : ℝ) := by nlinarith [ehb_h65_err]
  obtain ⟨C_tube, hCt_pos, htube⟩ := elevated_hover_band_general_tube_card_bound (W := 113) (F := 154793410560)
    (by decide) (by decide) (le_of_eq tube_65_41_w113_r64_cert.1) hB1 hB12 hfit0
  let h_cert : ℝ := Real.log (154793410560 : ℝ) / ((64 : ℝ) * Real.log 2)
  have hh_pos : 0 < h_cert := div_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  have hh_le : h_cert ≤ 10000 / 17217 := (tube_65_41_w113_entropy_rate_bound.1.trans tube_65_41_w113_entropy_rate_bound.2).le
  let c_hov : ℝ := (c₀ / C_tube) ^ (1 / h_cert); have hc_pos : 0 < c_hov := Real.rpow_pos_of_pos (div_pos hc0 hCt_pos) _
  refine ⟨c_hov, hc_pos, fun S x_min hS hx3 hcyc hprim hres => ?_⟩
  have htube_S := htube S x_min hS hx3 hcyc hprim
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hB2_nn : 0 ≤ B₂ := by linarith
  have hpow_le : (c₀ / C_tube) * (S : ℝ) ≤ (B₂ * (x_min : ℝ)) ^ h_cert := by
    have h1 : c₀ * (S : ℝ) ≤ C_tube * (B₂ * (x_min : ℝ)) ^ h_cert := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hCt_pos]; linarith
  have hrp := Real.rpow_le_rpow (mul_nonneg (div_pos hc0 hCt_pos).le hS_pos.le) hpow_le (one_div_pos.mpr hh_pos).le
  rw [Real.mul_rpow (div_pos hc0 hCt_pos).le hS_pos.le, ← Real.rpow_mul (mul_nonneg hB2_nn (Nat.cast_nonneg _)),
    mul_one_div_cancel hh_pos.ne', Real.rpow_one] at hrp
  have hexp_ge : (17217 / 10000 : ℝ) ≤ 1 / h_cert :=
    (le_div_iff₀ hh_pos).mpr (by linarith [mul_le_mul_of_nonneg_left hh_le (by norm_num : (0 : ℝ) ≤ 17217 / 10000)])
  calc c_hov * (S : ℝ) ^ (17217 / 10000 : ℝ) ≤ c_hov * (S : ℝ) ^ (1 / h_cert) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hS_ge1 hexp_ge) hc_pos.le
    _ ≤ B₂ * (x_min : ℝ) := hrp

/-- **Elevated Sub-Critical `(53 / 10)` Strip Residence Expulsion (`Track 54A`):** -/
theorem elevated_subcritical_53_10_strip_residence_expulsion
    (ε C_κ B₁ B₂ : ℝ) (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 32)
    (hmeas : CollatzAnalytic.HasTwoLogMeasure (1 + ε) C_κ)
    (hB1 : 1 ≤ B₁) (hB12 : B₁ ≤ B₂) (hRatio : B₂ / B₁ ≤ 53 / 10) :
    ∃ C_exp : ℝ, 0 < C_exp ∧
      ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        ((hoverBandSet S x_min B₁ B₂).card : ℝ) ≤
          ((hoverExitSet S x_min B₁ B₂).card : ℝ) * ((hoverBoxScale x_min B₂ + 128 : ℕ) : ℝ) +
          C_exp * (S : ℝ) ^ (985 / 1000 : ℝ) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num); have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_53_10 : Real.log (B₂ / B₁) / Real.log 3 < 76 / 50 := by
    have hl := Real.log_lt_log (by positivity) (by norm_num : (53 / 10 : ℝ) ^ 50 < (3 : ℝ) ^ 76)
    rw [Real.log_pow, Real.log_pow] at hl
    have hle : Real.log (B₂ / B₁) ≤ Real.log (53 / 10 : ℝ) := Real.log_le_log (div_pos (by linarith) (by linarith)) hRatio
    exact (div_lt_div_iff₀ hl3 (by norm_num)).mpr (by push_cast at hl; linarith)
  have hfit0 : (65 : ℝ) * (Real.log (B₂ / B₁) / Real.log 3) +
      (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < (100 + 1 : ℝ) := by nlinarith [ehb_h65_err]
  obtain ⟨C_tube, hCt_pos, htube⟩ := elevated_hover_band_general_tube_card_bound (W := 100) (F := 2176782336)
    (by decide) (by decide) (le_of_eq tube_65_41_w100_r64_cert.1) hB1 hB12 hfit0
  have hcap := CollatzAnalytic.shortcut_cycle_kappa13_and_parametric_min_cap.1 (1 + ε) C_κ hmeas
  let h_r : ℝ := Real.log (2176782336 : ℝ) / ((64 : ℝ) * Real.log 2)
  have hhr_pos : 0 < h_r := div_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) hl2)
  have hhr_lt : h_r < 1551 / 3200 := by
    have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 100 * (3 : ℝ) ^ 100 < (2 : ℝ) ^ 159 * (2 : ℝ) ^ 158)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hl
    have hF_fac : (2176782336 : ℝ) = (2 : ℝ) ^ 12 * (3 : ℝ) ^ 12 := by norm_num
    dsimp [h_r]; rw [hF_fac, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 64) hl2)]
    push_cast at hl ⊢; linarith
  have hB2_nn : 0 ≤ B₂ := by linarith
  let B_c := B₂ * (C_κ / 3); have hBc_pos : 0 < B_c := mul_pos (by linarith) (div_pos hmeas.2.1 (by norm_num))
  let C_exp : ℝ := C_tube * B_c ^ h_r + 1
  refine ⟨C_exp, by dsimp [C_exp]; positivity, fun S x_min hS hx3 hcyc hprim hmin => ?_⟩
  have htube_S := htube S x_min hS hx3 hcyc hprim
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hcap_S : (x_min : ℝ) ≤ (C_κ / 3) * (S : ℝ) ^ (2 + ε) := by simpa [show (1 + ε + 1 : ℝ) = 2 + ε by ring] using hcap S x_min hS (by omega) hcyc hmin
  have hBx_ub : B₂ * (x_min : ℝ) ≤ B_c * (S : ℝ) ^ (2 + ε) := by
    calc B₂ * (x_min : ℝ) ≤ B₂ * ((C_κ / 3) * (S : ℝ) ^ (2 + ε)) := mul_le_mul_of_nonneg_left hcap_S hB2_nn
      _ = B_c * (S : ℝ) ^ (2 + ε) := by dsimp [B_c]; ring
  have hrp : (B₂ * (x_min : ℝ)) ^ h_r ≤ B_c ^ h_r * (S : ℝ) ^ ((2 + ε) * h_r) := by
    calc (B₂ * (x_min : ℝ)) ^ h_r ≤ (B_c * (S : ℝ) ^ (2 + ε)) ^ h_r := Real.rpow_le_rpow (mul_nonneg hB2_nn (Nat.cast_nonneg _)) hBx_ub hhr_pos.le
      _ = B_c ^ h_r * ((S : ℝ) ^ (2 + ε)) ^ h_r := Real.mul_rpow hBc_pos.le (Real.rpow_pos_of_pos hS_pos _).le
      _ = B_c ^ h_r * (S : ℝ) ^ ((2 + ε) * h_r) := by rw [← Real.rpow_mul hS_pos.le]
  have hexp_le : (2 + ε) * h_r ≤ 985 / 1000 := by
    have hmul : (2 + ε) * h_r < (2 + 1 / 32) * (1551 / 3200) := by nlinarith only [hε0, hε_hi, hhr_pos, hhr_lt]
    linarith
  have hSr_le : (S : ℝ) ^ ((2 + ε) * h_r) ≤ (S : ℝ) ^ (985 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS_ge1 hexp_le
  have hterm : C_tube * (B₂ * (x_min : ℝ)) ^ h_r ≤ C_exp * (S : ℝ) ^ (985 / 1000 : ℝ) := calc
    C_tube * (B₂ * (x_min : ℝ)) ^ h_r ≤ C_tube * (B_c ^ h_r * (S : ℝ) ^ ((2 + ε) * h_r)) := mul_le_mul_of_nonneg_left hrp hCt_pos.le
    _ ≤ C_tube * (B_c ^ h_r * (S : ℝ) ^ (985 / 1000 : ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSr_le (Real.rpow_pos_of_pos hBc_pos h_r).le) hCt_pos.le
    _ = (C_tube * B_c ^ h_r) * (S : ℝ) ^ (985 / 1000 : ℝ) := by ring
    _ ≤ C_exp * (S : ℝ) ^ (985 / 1000 : ℝ) := mul_le_mul_of_nonneg_right (by dsimp [C_exp]; linarith) (by positivity)
  linarith

end CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
-- APAF Bioinformatics | ElevatedHoverBandResidenceAndTubeExponentBase.lean | Approved | 2026-12-14
