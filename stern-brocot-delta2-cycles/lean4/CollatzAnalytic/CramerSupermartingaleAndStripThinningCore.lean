/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DeterministicCrossingAndCorridorPinchCore

/-!
# Cramér Supermartingale, Zero-Stirling `90000`-Bit Thinning, & `swap3Avg` Decay (`Step 5A`)

Formalises unconditional Cramér-tilted supermartingale strip thinning and conditional `swap3Avg`
exponential decay under the multi-corridor Ridout checkpoint budget `RidoutStubbornPathBudget`:

1. **`binom_90000_le_one_div_36` & `width6_strip_binom_90000_le_one_sixth`:** Zero-Stirling unimodal
   lower-plateau argument capping every `Binomial(90000, cramerP0)` weight by `≤ 1 / 36` and any
   cardinality-`≤ 6` strip sum by `≤ 1 / 6`.
2. **`tiltedNSliceMat` & `tiltedNSliceMat_le_binom`:** Composed `n`-slice Cramér kernel dominated
   pointwise by `Binomial(3 * n, cramerP0)` weights and supported on `2 ^ (3 * (r₀ + n)) < 3 ^ a`.
3. **`tilted_superstep_30003_contraction_add_stubborn`:** Unconditional `30003`-slice contraction by
   `1 - 1 / 121500` up to `(1 / 101250) * tiltedStubbornMass L ξ (r₀ + 30000)`.
4. **`srem_proj3Residue_ne_zero_of_circDist_lt` & `swap3Avg_exponential_decay_of_stubborn_budget`:**
   Non-vanishing `srem ≠ 0` throughout the first-half horizon `3 * r ≤ L / 2` for `circDist < 2^(L/2)`,
   and exponential `2 ^ (-bridge1AvgDecayRate * L)` decay of `swap3Avg L ξ` from
   `RidoutStubbornPathBudget` (`R2`, isolated for Campaign 33+ formalisation).
-/

namespace CollatzAnalytic.CramerSupermartingaleAndStripThinningCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.DeterministicCrossingAndCorridorPinchCore
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise

/-! ## 1. Zero-Stirling `N = 90000` Binomial Mode Cap (`≤ 1 / 36`) & Width-`6` Strip Cap -/

noncomputable def cramerBinomW (m j : ℕ) : ℝ :=
  if j ≤ m then (Nat.choose m j : ℝ) * cramerP0 ^ j * cramerQ0 ^ (m - j) else 0

lemma cramerBinomW_nonneg (m j : ℕ) : 0 ≤ cramerBinomW m j := by
  unfold cramerBinomW; split_ifs
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg cramerP0_pos.le _)) (pow_nonneg cramerQ0_pos.le _)
  · exact le_rfl

lemma cramerBinomW_eq_of_le {m j : ℕ} (hj : j ≤ m) :
    cramerBinomW m j = (Nat.choose m j : ℝ) * cramerP0 ^ j * cramerQ0 ^ (m - j) := by
  unfold cramerBinomW; simp [hj]

lemma binom_sum_90000_eq_one : ∑ j ∈ Finset.range 90001, cramerBinomW 90000 j = 1 := by
  have h := (Commute.all cramerP0 cramerQ0).add_pow 90000; rw [cramerP0_add_cramerQ0, one_pow] at h
  calc _ = ∑ j ∈ Finset.range 90001, cramerP0 ^ j * cramerQ0 ^ (90000 - j) * (Nat.choose 90000 j : ℝ) :=
          Finset.sum_congr rfl fun j hj => by rw [cramerBinomW_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; ring
    _ = 1 := h.symm

private lemma binom_90000_near_mode_step {m₉ i : ℕ} (hm_eq : m₉ = Nat.floor (((90000 : ℝ) + 1) * cramerP0))
    (hi_hi : i ≤ 60000) (him : i + 1 ≤ m₉) (hgap : m₉ - (i + 1) ≤ 39) :
    (449 / 450 : ℝ) * cramerBinomW 90000 (i + 1) ≤ cramerBinomW 90000 i := by
  have hm_lt : ((90000 : ℝ) + 1) * cramerP0 < (m₉ : ℝ) + 1 := by rw [hm_eq]; exact Nat.lt_floor_add_one _
  have hm_sub : (m₉ : ℝ) - ((i : ℝ) + 1) ≤ 39 := by
    have hsub : ((m₉ - (i + 1) : ℕ) : ℝ) ≤ 39 := by exact_mod_cast hgap
    rwa [Nat.cast_sub him, Nat.cast_add, Nat.cast_one] at hsub
  have hi_lt : i < 90000 := by omega
  have hcr : (Nat.choose 90000 (i + 1) : ℝ) * ((i : ℝ) + 1) = (Nat.choose 90000 i : ℝ) * ((90000 : ℝ) - (i : ℝ)) := by
    have hcr' : (Nat.choose 90000 (i + 1) : ℝ) * ((i : ℝ) + 1) = (Nat.choose 90000 i : ℝ) * ((90000 - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq 90000 i
    rwa [Nat.cast_sub hi_lt.le] at hcr'
  have hq_id : ((i : ℝ) + 1) * cramerQ0 = ((90000 : ℝ) - (i : ℝ)) * cramerP0 + (((i : ℝ) + 1) - 90001 * cramerP0) := by
    linear_combination ((i : ℝ) + 1) * cramerP0_add_cramerQ0
  have hp_rem : (18000 : ℝ) ≤ ((90000 : ℝ) - (i : ℝ)) * cramerP0 := by
    have hsub_ge : (30000 : ℝ) ≤ (90000 : ℝ) - (i : ℝ) := by
      have h2 : (30000 : ℝ) ≤ ((90000 - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 30000 ≤ 90000 - i)
      rwa [Nat.cast_sub hi_lt.le] at h2
    linarith [mul_le_mul hsub_ge cramerP0_bounds.1.le (by norm_num) (by linarith)]
  have hq_ge : (449 / 450 : ℝ) * (((90000 : ℝ) - (i : ℝ)) * cramerP0) ≤ ((i : ℝ) + 1) * cramerQ0 := by linarith
  have hrem_pos : 0 < ((90000 : ℝ) - (i : ℝ)) * cramerP0 := by linarith
  rw [cramerBinomW_eq_of_le (by omega), cramerBinomW_eq_of_le hi_lt.le]
  have hch_nn : 0 ≤ (Nat.choose 90000 (i + 1) : ℝ) * cramerP0 ^ (i + 1) * cramerQ0 ^ (90000 - (i + 1)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg cramerP0_pos.le _)) (pow_nonneg cramerQ0_pos.le _)
  have hrel : ((90000 : ℝ) - (i : ℝ)) * cramerP0 * ((Nat.choose 90000 i : ℝ) * cramerP0 ^ i * cramerQ0 ^ (90000 - i)) =
      ((i : ℝ) + 1) * cramerQ0 * ((Nat.choose 90000 (i + 1) : ℝ) * cramerP0 ^ (i + 1) * cramerQ0 ^ (90000 - (i + 1))) := by
    rw [show 90000 - i = (90000 - (i + 1)) + 1 by omega, pow_succ cramerQ0 (90000 - (i + 1)), pow_succ cramerP0 i]
    calc _ = ((Nat.choose 90000 i : ℝ) * ((90000 : ℝ) - (i : ℝ))) * (cramerP0 ^ i * cramerP0 * cramerQ0 ^ (90000 - (i + 1)) * cramerQ0) := by ring
      _ = ((Nat.choose 90000 (i + 1) : ℝ) * ((i : ℝ) + 1)) * (cramerP0 ^ i * cramerP0 * cramerQ0 ^ (90000 - (i + 1)) * cramerQ0) := by rw [← hcr]
      _ = _ := by ring
  have hmul : (((90000 : ℝ) - (i : ℝ)) * cramerP0) * ((449 / 450 : ℝ) * ((Nat.choose 90000 (i + 1) : ℝ) * cramerP0 ^ (i + 1) * cramerQ0 ^ (90000 - (i + 1)))) ≤
      (((90000 : ℝ) - (i : ℝ)) * cramerP0) * ((Nat.choose 90000 i : ℝ) * cramerP0 ^ i * cramerQ0 ^ (90000 - i)) := by
    calc _ = (449 / 450 : ℝ) * (((90000 : ℝ) - (i : ℝ)) * cramerP0) * ((Nat.choose 90000 (i + 1) : ℝ) * cramerP0 ^ (i + 1) * cramerQ0 ^ (90000 - (i + 1))) := by ring
      _ ≤ (((i : ℝ) + 1) * cramerQ0) * ((Nat.choose 90000 (i + 1) : ℝ) * cramerP0 ^ (i + 1) * cramerQ0 ^ (90000 - (i + 1))) :=
          mul_le_mul_of_nonneg_right hq_ge hch_nn
      _ = _ := hrel.symm
  exact le_of_mul_le_mul_left hmul hrem_pos

lemma sub_injOn_range {m N : ℕ} (hm : N ≤ m) :
    Set.InjOn (fun d : ℕ => m - d) (Finset.range (N + 1)) := by
  intro d₁ hd₁ d₂ hd₂ heq
  have h1 : d₁ ≤ m := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₁)) hm
  have h2 : d₂ ≤ m := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₂)) hm
  dsimp only at heq; omega

theorem binom_90000_le_one_div_36 (j : ℕ) :
    (Nat.choose 90000 j : ℝ) * cramerP0 ^ j * cramerQ0 ^ (90000 - j) ≤ 1 / 36 := by
  by_cases hj_le : j ≤ 90000
  · set m₉ := Nat.floor (((90000 : ℝ) + 1) * cramerP0) with hm₉_def
    have hm_bounds : 54000 ≤ m₉ ∧ m₉ ≤ 60000 :=
      ⟨Nat.le_floor (by norm_num; linarith [cramerP0_bounds.1]),
       Nat.lt_succ_iff.mp ((Nat.floor_lt (mul_pos (by norm_num) cramerP0_pos).le).mpr
         (by norm_num; linarith [cramerP0_bounds.2]))⟩
    have hunim := binom_unimodal_max_at_mode 90000 cramerP0 cramerQ0 cramerP0_pos cramerQ0_pos cramerP0_add_cramerQ0
    have hmax : ∀ k ≤ 90000, cramerBinomW 90000 k ≤ cramerBinomW 90000 m₉ := fun k hk => by
      rw [cramerBinomW_eq_of_le hk, cramerBinomW_eq_of_le (hm_bounds.2.trans (by decide : 60000 ≤ 90000))]
      exact hunim.2 k hk
    have hnear : ∀ d : ℕ, d ≤ 40 → (1 - (d : ℝ) / 450) * cramerBinomW 90000 m₉ ≤ cramerBinomW 90000 (m₉ - d) := by
      intro d hd; induction d with
      | zero => simp
      | succ d ih =>
          have ih' := ih (by omega)
          have hstep := binom_90000_near_mode_step hm₉_def (i := m₉ - (d + 1)) (by omega) (by omega) (by omega)
          rw [show m₉ - (d + 1) + 1 = m₉ - d by omega] at hstep
          have hle_m : cramerBinomW 90000 (m₉ - d) ≤ cramerBinomW 90000 m₉ := hmax _ (by omega)
          push_cast; linarith
    have hsum_plat : 36 * cramerBinomW 90000 m₉ ≤ ∑ d ∈ Finset.range 41, cramerBinomW 90000 (m₉ - d) := by
      have h1 : ∀ d ∈ Finset.range 41, (41 / 45 : ℝ) * cramerBinomW 90000 m₉ ≤ cramerBinomW 90000 (m₉ - d) := fun d hd => by
        have hd40 : d ≤ 40 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        have hdr : (d : ℝ) ≤ 40 := by exact_mod_cast hd40
        exact le_trans (mul_le_mul_of_nonneg_right (by linarith : (41 / 45 : ℝ) ≤ 1 - (d : ℝ) / 450)
          (cramerBinomW_nonneg _ _)) (hnear d hd40)
      calc (36 : ℝ) * cramerBinomW 90000 m₉ ≤ 41 * ((41 / 45 : ℝ) * cramerBinomW 90000 m₉) := by nlinarith [cramerBinomW_nonneg 90000 m₉]
        _ = ∑ _d ∈ Finset.range 41, (41 / 45 : ℝ) * cramerBinomW 90000 m₉ := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ d ∈ Finset.range 41, cramerBinomW 90000 (m₉ - d) := Finset.sum_le_sum h1
    have hsub_sum : ∑ d ∈ Finset.range 41, cramerBinomW 90000 (m₉ - d) ≤ 1 := by
      have hinj := sub_injOn_range (N := 40) (show 40 ≤ m₉ by omega)
      have hsub : (Finset.range 41).image (fun d => m₉ - d) ⊆ Finset.range 90001 := fun k hk => by
        rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩
        have : d ≤ 40 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd); exact Finset.mem_range.mpr (by omega)
      calc _ = ∑ k ∈ (Finset.range 41).image (fun d => m₉ - d), cramerBinomW 90000 k :=
              (Finset.sum_image (fun d₁ hd₁ d₂ hd₂ h => hinj hd₁ hd₂ h)).symm
        _ ≤ ∑ k ∈ Finset.range 90001, cramerBinomW 90000 k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => cramerBinomW_nonneg _ _)
        _ = 1 := binom_sum_90000_eq_one
    have hm_le : cramerBinomW 90000 m₉ ≤ 1 / 36 := by linarith
    calc _ = cramerBinomW 90000 j := (cramerBinomW_eq_of_le hj_le).symm
      _ ≤ cramerBinomW 90000 m₉ := hmax j hj_le
      _ ≤ 1 / 36 := hm_le
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj_le)]

theorem width6_strip_binom_90000_le_one_sixth (S : Finset ℕ) (hcard : S.card ≤ 6) :
    ∑ j ∈ S, (Nat.choose 90000 j : ℝ) * cramerP0 ^ j * cramerQ0 ^ (90000 - j) ≤ 1 / 6 := by
  calc ∑ j ∈ S, (Nat.choose 90000 j : ℝ) * cramerP0 ^ j * cramerQ0 ^ (90000 - j)
      ≤ ∑ _j ∈ S, (1 / 36 : ℝ) := Finset.sum_le_sum fun j _ => binom_90000_le_one_div_36 j
    _ = (S.card : ℝ) * (1 / 36 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 6 * (1 / 36 : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    _ = 1 / 6 := by norm_num

/-! ## 2. `n`-Slice Composed Cramér Kernel `tiltedNSliceMat` & Binomial Dominance -/

lemma tiltedStepMat_eq_zero_of_out {L r a a' : ℕ} (ξ : ZMod (2 ^ L))
    (h : a' < a ∨ a + 3 < a') : tiltedStepMat L ξ r a a' = 0 := by
  unfold tiltedStepMat
  refine Finset.sum_eq_zero fun t _ => ?_
  have hbw : bitWeight3 t.1 t.2.1 t.2.2 ≤ 3 := by
    unfold bitWeight3; cases t.1 <;> cases t.2.1 <;> cases t.2.2 <;> decide
  have hne : ¬ (a + bitWeight3 t.1 t.2.1 t.2.2 = a') := by omega
  simp [hne]

lemma tiltedDPBlock_eq_zero_of_gt {L : ℕ} (ξ : ZMod (2 ^ L)) :
    ∀ k a, 3 * k < a → tiltedDPBlock L ξ k a = 0
  | 0, a, ha => by unfold tiltedDPBlock; split_ifs with h <;> simp_all
  | k + 1, a', ha' => by
      unfold tiltedDPBlock
      refine Finset.sum_eq_zero fun a ha => ?_
      have ha_le : a ≤ 3 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [tiltedStepMat_eq_zero_of_out ξ (Or.inr (by omega)), mul_zero]

/-- `n`-slice Cramér-tilted transition matrix starting at slice `r₀`. -/
noncomputable def tiltedNSliceMat (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, a₀, a => if a = a₀ then 1 else 0
  | n + 1, a₀, a' =>
      ∑ a ∈ Finset.range (3 * (r₀ + n) + 1),
        tiltedNSliceMat L ξ r₀ n a₀ a * tiltedStepMat L ξ (r₀ + n) a a'

private lemma tiltedDPBlock_succ_eq (L : ℕ) (ξ : ZMod (2 ^ L)) (k a' : ℕ) :
    tiltedDPBlock L ξ (k + 1) a' =
      ∑ a ∈ Finset.range (3 * k + 1), tiltedDPBlock L ξ k a * tiltedStepMat L ξ k a a' := rfl

private lemma tiltedNSliceMat_succ_eq (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ n a₀ a' : ℕ) :
    tiltedNSliceMat L ξ r₀ (n + 1) a₀ a' =
      ∑ a ∈ Finset.range (3 * (r₀ + n) + 1),
        tiltedNSliceMat L ξ r₀ n a₀ a * tiltedStepMat L ξ (r₀ + n) a a' := rfl

lemma tiltedNSliceMat_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ : ℕ) :
    ∀ n a₀ a, 0 ≤ tiltedNSliceMat L ξ r₀ n a₀ a
  | 0, a₀, a => by unfold tiltedNSliceMat; split_ifs <;> norm_num
  | n + 1, a₀, a' => Finset.sum_nonneg fun a _ =>
      mul_nonneg (tiltedNSliceMat_nonneg L ξ r₀ n a₀ a) (tiltedStepMat_nonneg L ξ (r₀ + n) a a')

lemma tiltedNSliceMat_eq_zero_of_lt (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ : ℕ) :
    ∀ n a₀ a, a < a₀ → tiltedNSliceMat L ξ r₀ n a₀ a = 0
  | 0, a₀, a, h => by unfold tiltedNSliceMat; split_ifs <;> [omega; rfl]
  | n + 1, a₀, a', h => by
      rw [tiltedNSliceMat_succ_eq]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : a < a₀
      · rw [tiltedNSliceMat_eq_zero_of_lt L ξ r₀ n a₀ a ha, zero_mul]
      · rw [tiltedStepMat_eq_zero_of_out ξ (Or.inl (by omega)), mul_zero]

lemma tiltedDPBlock_add_nslice (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ : ℕ) :
    ∀ n a', tiltedDPBlock L ξ (r₀ + n) a' =
      ∑ a₀ ∈ Finset.range (3 * r₀ + 1), tiltedDPBlock L ξ r₀ a₀ * tiltedNSliceMat L ξ r₀ n a₀ a'
  | 0, a' => by
      by_cases ha : a' ∈ Finset.range (3 * r₀ + 1)
      · rw [Nat.add_zero, Finset.sum_eq_single a']
        · unfold tiltedNSliceMat; simp
        · intro a₀ _ hne; unfold tiltedNSliceMat; simp [hne.symm]
        · intro h; exact absurd ha h
      · have hgt : 3 * r₀ < a' := Nat.le_of_not_lt (by simpa using ha)
        rw [Nat.add_zero, tiltedDPBlock_eq_zero_of_gt ξ r₀ a' hgt]; symm
        refine Finset.sum_eq_zero fun a₀ h0 => ?_
        have h0_le : a₀ ≤ 3 * r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp h0)
        unfold tiltedNSliceMat; simp [show a' ≠ a₀ by omega]
  | n + 1, a' => by
      rw [show r₀ + (n + 1) = (r₀ + n) + 1 by omega, tiltedDPBlock_succ_eq]
      simp_rw [tiltedDPBlock_add_nslice L ξ r₀ n]
      calc _ = ∑ a ∈ Finset.range (3 * (r₀ + n) + 1), ∑ a₀ ∈ Finset.range (3 * r₀ + 1),
              tiltedDPBlock L ξ r₀ a₀ * (tiltedNSliceMat L ξ r₀ n a₀ a * tiltedStepMat L ξ (r₀ + n) a a') := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a₀ _ => by ring
        _ = ∑ a₀ ∈ Finset.range (3 * r₀ + 1),
              tiltedDPBlock L ξ r₀ a₀ * tiltedNSliceMat L ξ r₀ (n + 1) a₀ a' := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₀ _ => ?_
              rw [tiltedNSliceMat_succ_eq, Finset.mul_sum]

lemma tiltedNSliceMat_row_sum_le_one (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ : ℕ) :
    ∀ n a₀ S, ∑ a ∈ Finset.range S, tiltedNSliceMat L ξ r₀ n a₀ a ≤ 1
  | 0, a₀, S => by
      unfold tiltedNSliceMat
      by_cases ha : a₀ ∈ Finset.range S
      · rw [Finset.sum_eq_single a₀]
        · simp
        · intro a _ hne; simp [hne]
        · intro h; exact absurd ha h
      · refine le_trans (le_of_eq (Finset.sum_eq_zero fun a ha' => ?_)) (by norm_num)
        split_ifs with heq
        · exact absurd (heq ▸ ha') ha
        · rfl
  | n + 1, a₀, S => by
      simp_rw [tiltedNSliceMat_succ_eq]; rw [Finset.sum_comm]
      calc ∑ a ∈ Finset.range (3 * (r₀ + n) + 1),
              ∑ a' ∈ Finset.range S, tiltedNSliceMat L ξ r₀ n a₀ a * tiltedStepMat L ξ (r₀ + n) a a'
          = ∑ a ∈ Finset.range (3 * (r₀ + n) + 1),
              tiltedNSliceMat L ξ r₀ n a₀ a * ∑ a' ∈ Finset.range S, tiltedStepMat L ξ (r₀ + n) a a' := by
              refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ a ∈ Finset.range (3 * (r₀ + n) + 1), tiltedNSliceMat L ξ r₀ n a₀ a * 1 := by
              refine Finset.sum_le_sum fun a _ =>
                mul_le_mul_of_nonneg_left (tiltedStepMat_row_sum_le_one L S ξ (r₀ + n) a)
                  (tiltedNSliceMat_nonneg L ξ r₀ n a₀ a)
        _ ≤ 1 := by simpa only [mul_one] using tiltedNSliceMat_row_sum_le_one L ξ r₀ n a₀ (3 * (r₀ + n) + 1)

lemma tiltedNSliceMat_support_valid {L r₀ n a₀ a : ℕ} (ξ : ZMod (2 ^ L)) (hn : 1 ≤ n)
    (hpow : 3 ^ a ≤ 2 ^ (3 * (r₀ + n))) : tiltedNSliceMat L ξ r₀ n a₀ a = 0 := by
  rcases n with _ | m
  · omega
  · rw [tiltedNSliceMat_succ_eq]
    refine Finset.sum_eq_zero fun ap _ => ?_
    suffices h : tiltedStepMat L ξ (r₀ + m) ap a = 0 by rw [h, mul_zero]
    unfold tiltedStepMat
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hc : blockValid3 (r₀ + m) ap t.1 t.2.1 t.2.2 = true ∧ ap + bitWeight3 t.1 t.2.1 t.2.2 = a
    · exfalso
      have hv := hc.1; unfold blockValid3 at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have hba : bitWeight3 t.1 t.2.1 t.2.2 =
          (if t.1 then (1 : ℕ) else 0) + (if t.2.1 then (1 : ℕ) else 0) + (if t.2.2 then (1 : ℕ) else 0) := rfl
      have ha_eq : ((ap + if t.1 then (1 : ℕ) else 0) + if t.2.1 then (1 : ℕ) else 0) +
          (if t.2.2 then (1 : ℕ) else 0) = a := by
        have := hc.2; rw [hba] at this; omega
      have hlt := hv.2; rw [ha_eq] at hlt
      have hexp : 3 * (r₀ + (m + 1)) = 3 * (r₀ + m) + 3 := by omega
      rw [hexp] at hpow; omega
    · simp [hc]

private lemma cramerBinomW_succ (m j : ℕ) :
    cramerBinomW (m + 1) j =
      cramerQ0 * cramerBinomW m j + cramerP0 * (if j = 0 then 0 else cramerBinomW m (j - 1)) := by
  rcases j with _ | k
  · simp [cramerBinomW_eq_of_le (Nat.zero_le _), pow_succ']
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hk_lt : k + 1 ≤ m
    · rw [cramerBinomW_eq_of_le (by omega), cramerBinomW_eq_of_le hk_lt, cramerBinomW_eq_of_le (by omega)]
      have hc : (Nat.choose (m + 1) (k + 1) : ℝ) = (Nat.choose m k : ℝ) + (Nat.choose m (k + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ m k
      rw [hc, show m + 1 - (k + 1) = (m - (k + 1)) + 1 by omega, show m - k = (m - (k + 1)) + 1 by omega,
        pow_succ cramerP0 k, pow_succ cramerQ0 (m - (k + 1))]
      ring
    · by_cases hk_eq : k = m
      · rw [hk_eq, cramerBinomW_eq_of_le le_rfl]
        have hz : cramerBinomW m (m + 1) = 0 := by unfold cramerBinomW; simp
        rw [hz, cramerBinomW_eq_of_le le_rfl]
        simp [pow_succ']
      · unfold cramerBinomW
        simp [show ¬ (k + 1 ≤ m + 1) by omega, show ¬ (k + 1 ≤ m) by omega, show ¬ (k ≤ m) by omega]

private lemma cramerBinomW_add_three (m j : ℕ) :
    cramerBinomW (m + 3) j =
      ∑ t : Bool × Bool × Bool,
        cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
          (if bitWeight3 t.1 t.2.1 t.2.2 ≤ j then cramerBinomW m (j - bitWeight3 t.1 t.2.1 t.2.2) else 0) := by
  have hr : ∑ t : Bool × Bool × Bool,
      cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
        (if bitWeight3 t.1 t.2.1 t.2.2 ≤ j then cramerBinomW m (j - bitWeight3 t.1 t.2.1 t.2.2) else 0) =
      cramerQ0 ^ 3 * cramerBinomW m j +
        3 * cramerP0 * cramerQ0 ^ 2 * (if 1 ≤ j then cramerBinomW m (j - 1) else 0) +
        3 * cramerP0 ^ 2 * cramerQ0 * (if 2 ≤ j then cramerBinomW m (j - 2) else 0) +
        cramerP0 ^ 3 * (if 3 ≤ j then cramerBinomW m (j - 3) else 0) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, bitWeight3]
    norm_num
    by_cases h1 : 1 ≤ j <;> by_cases h2 : 2 ≤ j <;> by_cases h3 : 3 ≤ j <;>
      simp [h1, h2, h3] <;> ring
  rw [hr]; clear hr
  rcases j with _ | _ | _ | k
  · simp [cramerBinomW_succ]; ring
  · simp [cramerBinomW_succ]; ring
  · simp [cramerBinomW_succ]; ring
  · have hb1 : 1 ≤ k + 3 := by omega
    have hb2 : 2 ≤ k + 3 := by omega
    have hb3 : 3 ≤ k + 3 := by omega
    simp only [hb1, hb2, hb3, ↓reduceIte, show k + 3 - 1 = k + 2 by omega,
      show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega]
    rw [cramerBinomW_succ, cramerBinomW_succ, cramerBinomW_succ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [cramerBinomW_succ, cramerBinomW_succ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [cramerBinomW_succ, cramerBinomW_succ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring

lemma tiltedNSliceMat_le_binom (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ : ℕ) :
    ∀ n a₀ a, a₀ ≤ a → tiltedNSliceMat L ξ r₀ n a₀ a ≤ cramerBinomW (3 * n) (a - a₀)
  | 0, a₀, a, ha => by unfold tiltedNSliceMat cramerBinomW; split_ifs <;> simp_all
  | n + 1, a₀, a', ha' => by
      have ih := tiltedNSliceMat_le_binom L ξ r₀ n a₀
      rw [tiltedNSliceMat_succ_eq]
      have hterm_le : ∀ t : Bool × Bool × Bool,
          ∑ a ∈ Finset.range (3 * (r₀ + n) + 1),
            tiltedNSliceMat L ξ r₀ n a₀ a *
              (if blockValid3 (r₀ + n) a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a'
               then tiltedBlockWeight L ξ (r₀ + n) a t.1 t.2.1 t.2.2 else 0) ≤
          cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
            (if bitWeight3 t.1 t.2.1 t.2.2 ≤ a' - a₀ then
              cramerBinomW (3 * n) ((a' - a₀) - bitWeight3 t.1 t.2.1 t.2.2) else 0) := by
        intro t
        let w := bitWeight3 t.1 t.2.1 t.2.2
        have hw_nn : 0 ≤ cramerP0 ^ w * cramerQ0 ^ (3 - w) :=
          mul_nonneg (pow_nonneg cramerP0_pos.le _) (pow_nonneg cramerQ0_pos.le _)
        by_cases hcond : w ≤ a' - a₀ ∧ a' - w ∈ Finset.range (3 * (r₀ + n) + 1)
        · have honly : ∀ a ∈ Finset.range (3 * (r₀ + n) + 1), a ≠ a' - w →
              tiltedNSliceMat L ξ r₀ n a₀ a *
                (if blockValid3 (r₀ + n) a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a'
                 then tiltedBlockWeight L ξ (r₀ + n) a t.1 t.2.1 t.2.2 else 0) = 0 := by
            intro a _ hne
            have hna : ¬ (a + bitWeight3 t.1 t.2.1 t.2.2 = a') := by dsimp only [w] at hcond hne; omega
            simp [hna]
          rw [Finset.sum_eq_single (a' - w) honly (fun h => absurd hcond.2 h)]
          simp only [show bitWeight3 t.1 t.2.1 t.2.2 ≤ a' - a₀ from hcond.1, ↓reduceIte]
          have hwt : (if blockValid3 (r₀ + n) (a' - w) t.1 t.2.1 t.2.2 = true ∧ (a' - w) + bitWeight3 t.1 t.2.1 t.2.2 = a'
              then tiltedBlockWeight L ξ (r₀ + n) (a' - w) t.1 t.2.1 t.2.2 else 0) ≤
              cramerP0 ^ w * cramerQ0 ^ (3 - w) := by
            split_ifs
            · unfold tiltedBlockWeight
              dsimp only [w] at hw_nn ⊢
              simpa only [mul_one] using
                mul_le_mul_of_nonneg_left (blockWeight_le_one L ξ (r₀ + n) (a' - bitWeight3 t.1 t.2.1 t.2.2) t.1 t.2.1 t.2.2) hw_nn
            · exact hw_nn
          have hsub_le := ih (a' - w) (by omega)
          rw [show (a' - w) - a₀ = (a' - a₀) - w by omega] at hsub_le
          dsimp only [w] at hwt hw_nn hsub_le ⊢
          rw [mul_comm (cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2))]
          exact mul_le_mul hsub_le hwt (by split_ifs <;> [exact tiltedBlockWeight_nonneg _ _ _ _ _ _ _; exact le_rfl])
            (cramerBinomW_nonneg _ _)
        · have hzero : ∑ a ∈ Finset.range (3 * (r₀ + n) + 1),
              tiltedNSliceMat L ξ r₀ n a₀ a *
                (if blockValid3 (r₀ + n) a t.1 t.2.1 t.2.2 = true ∧ a + w = a'
                 then tiltedBlockWeight L ξ (r₀ + n) a t.1 t.2.1 t.2.2 else 0) = 0 := by
            refine Finset.sum_eq_zero fun a ha => ?_
            by_cases ha_lt : a < a₀
            · rw [tiltedNSliceMat_eq_zero_of_lt L ξ r₀ n a₀ a ha_lt, zero_mul]
            · have ha_ge : a₀ ≤ a := by omega
              have hna : ¬ (a + w = a') := fun heq => hcond ⟨by omega, by simpa [← heq] using ha⟩
              simp [hna]
          rw [hzero]
          split_ifs
          · exact mul_nonneg hw_nn (cramerBinomW_nonneg _ _)
          · exact mul_nonneg hw_nn le_rfl
      have hswap : ∑ a ∈ Finset.range (3 * (r₀ + n) + 1),
            tiltedNSliceMat L ξ r₀ n a₀ a * tiltedStepMat L ξ (r₀ + n) a a' =
          ∑ t : Bool × Bool × Bool, ∑ a ∈ Finset.range (3 * (r₀ + n) + 1),
            tiltedNSliceMat L ξ r₀ n a₀ a *
              (if blockValid3 (r₀ + n) a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a'
               then tiltedBlockWeight L ξ (r₀ + n) a t.1 t.2.1 t.2.2 else 0) := by
        calc _ = ∑ a ∈ Finset.range (3 * (r₀ + n) + 1), ∑ t : Bool × Bool × Bool,
                  tiltedNSliceMat L ξ r₀ n a₀ a *
                    (if blockValid3 (r₀ + n) a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a'
                     then tiltedBlockWeight L ξ (r₀ + n) a t.1 t.2.1 t.2.2 else 0) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                unfold tiltedStepMat; rw [Finset.mul_sum]
          _ = _ := Finset.sum_comm
      rw [hswap, show 3 * (n + 1) = 3 * n + 3 by omega, cramerBinomW_add_three]
      exact Finset.sum_le_sum fun t _ => hterm_le t

/-! ## 3. Unconditional `30003`-Slice Super-Step Contraction + Stubborn Defect -/

/-- Total active Cramér-tilted DP mass on slice `r`. -/
noncomputable def tiltedSliceMass (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a

/-- Total Cramér-tilted DP mass concentrated on `IsStubbornState L ξ r` at slice `r`. -/
noncomputable def tiltedStubbornMass (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) : ℝ :=
  ∑ a ∈ (Finset.range (3 * r + 1)).filter (IsStubbornState L ξ r), tiltedDPBlock L ξ r a

lemma tiltedSliceMass_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) : 0 ≤ tiltedSliceMass L ξ r :=
  Finset.sum_nonneg fun a _ => tiltedDPBlock_nonneg L ξ r a

lemma tiltedStubbornMass_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) : 0 ≤ tiltedStubbornMass L ξ r :=
  Finset.sum_nonneg fun a _ => tiltedDPBlock_nonneg L ξ r a

lemma tiltedSliceMass_zero (L : ℕ) (ξ : ZMod (2 ^ L)) : tiltedSliceMass L ξ 0 = 1 := by
  unfold tiltedSliceMass tiltedDPBlock; simp

lemma tiltedSliceMass_add_nslice (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ n : ℕ) :
    tiltedSliceMass L ξ (r₀ + n) =
      ∑ a₀ ∈ Finset.range (3 * r₀ + 1),
        tiltedDPBlock L ξ r₀ a₀ * ∑ a' ∈ Finset.range (3 * (r₀ + n) + 1), tiltedNSliceMat L ξ r₀ n a₀ a' := by
  unfold tiltedSliceMass; simp_rw [tiltedDPBlock_add_nslice]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₀ _ => (Finset.mul_sum _ _ _).symm

lemma tiltedSliceMass_mono {L r₁ r₂ : ℕ} (ξ : ZMod (2 ^ L)) (h : r₁ ≤ r₂) :
    tiltedSliceMass L ξ r₂ ≤ tiltedSliceMass L ξ r₁ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [tiltedSliceMass_add_nslice]
  calc _ ≤ ∑ a₀ ∈ Finset.range (3 * r₁ + 1), tiltedDPBlock L ξ r₁ a₀ * 1 := Finset.sum_le_sum fun a₀ _ =>
        mul_le_mul_of_nonneg_left (tiltedNSliceMat_row_sum_le_one L ξ r₁ n a₀ _) (tiltedDPBlock_nonneg L ξ r₁ a₀)
    _ = tiltedSliceMass L ξ r₁ := by simp only [mul_one]; rfl

private lemma tiltedDPTail_sum_le (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ m : ℕ, ∑ a ∈ Finset.range (3 * (L / 3) + m + 1), tiltedDPTail L ξ m a ≤ tiltedSliceMass L ξ (L / 3)
  | 0 => by unfold tiltedSliceMass tiltedDPTail; simp only [Nat.add_zero, le_rfl]
  | m + 1 => by
      have ih := tiltedDPTail_sum_le L ξ m; unfold tiltedDPTail; rw [Finset.sum_comm]
      calc _ = ∑ a ∈ Finset.range (3 * (L / 3) + m + 1), tiltedDPTail L ξ m a *
                ∑ a' ∈ Finset.range (3 * (L / 3) + (m + 1) + 1), tiltedTailMat (3 * (L / 3) + m) a a' :=
              Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ a ∈ Finset.range (3 * (L / 3) + m + 1), tiltedDPTail L ξ m a * 1 := Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (tiltedTailMat_row_sum_le_one _ a _) (tiltedDPTail_nonneg L ξ m a)
        _ ≤ tiltedSliceMass L ξ (L / 3) := by simpa only [mul_one] using ih

lemma tiltedTransferDP_le_sliceMass {L r : ℕ} (ξ : ZMod (2 ^ L)) (hrL : 3 * r ≤ L) :
    tiltedTransferDP L ξ ≤ tiltedSliceMass L ξ r := by
  have h1 := tiltedDPTail_sum_le L ξ (L - 3 * (L / 3))
  have hm : 3 * (L / 3) + (L - 3 * (L / 3)) + 1 = L + 1 := by omega
  have hdp : tiltedTransferDP L ξ ≤ tiltedSliceMass L ξ (L / 3) := by unfold tiltedTransferDP; rwa [← hm]
  exact hdp.trans (tiltedSliceMass_mono ξ ((Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by linarith)))

private lemma tiltedNSliceMat_strip_le_one_sixth_aux (L r₀ r₁ n a₀ : ℕ) (ξ : ZMod (2 ^ L))
    (hr₁ : r₁ = r₀ + n) (hn : 3 * n = 90000) :
    ∑ a₁ ∈ (Finset.range (3 * r₁ + 1)).filter (fun a₁ => ¬ IsThreeStepCushioned r₁ a₁),
      tiltedNSliceMat L ξ r₀ n a₀ a₁ ≤ 1 / 6 := by
  have hn1 : 1 ≤ n := by omega
  let A_strip := (Finset.range (3 * r₁ + 1)).filter
    (fun a₁ => 2 ^ (3 * r₁) < 3 ^ a₁ ∧ 3 ^ a₁ ≤ 2 ^ (3 * (r₁ + 2) + 2))
  have hA_card : A_strip.card ≤ 6 := by
    have hsub : A_strip ⊆ (Finset.range (3 * r₁ + 9)).filter
        (fun a => 2 ^ (3 * r₁) < 3 ^ a ∧ 3 ^ a ≤ 2 ^ (3 * (r₁ + 2) + 2)) := by
      intro a ha; rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp ha.1) (by omega)), ha.2⟩
    exact (Finset.card_le_card hsub).trans (three_step_meander_strip_card_le_six r₁)
  let F := A_strip.filter (fun a₁ => a₀ ≤ a₁)
  have hF_sub : F ⊆ (Finset.range (3 * r₁ + 1)).filter (fun a₁ => ¬ IsThreeStepCushioned r₁ a₁) := by
    intro a₁ ha₁; rw [Finset.mem_filter] at ha₁ ⊢; rcases ha₁ with ⟨hA, _⟩
    rw [Finset.mem_filter] at hA
    refine ⟨hA.1, ?_⟩; unfold IsThreeStepCushioned
    exact not_lt.mpr hA.2.2
  have hsum_eq : ∑ a₁ ∈ (Finset.range (3 * r₁ + 1)).filter (fun a₁ => ¬ IsThreeStepCushioned r₁ a₁),
        tiltedNSliceMat L ξ r₀ n a₀ a₁ =
      ∑ a₁ ∈ F, tiltedNSliceMat L ξ r₀ n a₀ a₁ := by
    symm; refine Finset.sum_subset hF_sub fun a₁ ha₁ hnF => ?_
    rw [Finset.mem_filter] at ha₁
    by_cases hpow : 3 ^ a₁ ≤ 2 ^ (3 * r₁)
    · subst hr₁; exact tiltedNSliceMat_support_valid ξ hn1 hpow
    · by_cases ha_lt : a₁ < a₀
      · exact tiltedNSliceMat_eq_zero_of_lt L ξ r₀ n a₀ a₁ ha_lt
      · exfalso; apply hnF
        have hnc : 3 ^ a₁ ≤ 2 ^ (3 * r₁ + 8) := by unfold IsThreeStepCushioned at ha₁; exact Nat.le_of_not_lt ha₁.2
        have hhi : 3 ^ a₁ ≤ 2 ^ (3 * (r₁ + 2) + 2) := by rwa [show 3 * (r₁ + 2) + 2 = 3 * r₁ + 8 by omega]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha₁.1, Nat.lt_of_not_ge hpow, hhi⟩, Nat.le_of_not_lt ha_lt⟩
  let S := F.image (fun a₁ => a₁ - a₀)
  have hS_card : S.card ≤ 6 := (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hA_card
  have hinj : Set.InjOn (fun a₁ : ℕ => a₁ - a₀) F := fun x hx y hy heq => by
    have hx0 : a₀ ≤ x := (Finset.mem_filter.mp hx).2
    have hy0 : a₀ ≤ y := (Finset.mem_filter.mp hy).2
    dsimp only at heq; omega
  rw [hsum_eq]
  calc ∑ a₁ ∈ F, tiltedNSliceMat L ξ r₀ n a₀ a₁ ≤ ∑ a₁ ∈ F, cramerBinomW 90000 (a₁ - a₀) :=
        Finset.sum_le_sum fun a₁ ha₁ => by
          simpa only [hn] using tiltedNSliceMat_le_binom L ξ r₀ n a₀ a₁ (Finset.mem_filter.mp ha₁).2
    _ = ∑ j ∈ S, cramerBinomW 90000 j := (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ j ∈ S, (Nat.choose 90000 j : ℝ) * cramerP0 ^ j * cramerQ0 ^ (90000 - j) :=
        Finset.sum_le_sum fun j _ => by
          by_cases hj : j ≤ 90000
          · rw [cramerBinomW_eq_of_le hj]
          · unfold cramerBinomW; simp only [hj, ↓reduceIte]
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg cramerP0_pos.le _))
              (pow_nonneg cramerQ0_pos.le _)
    _ ≤ 1 / 6 := width6_strip_binom_90000_le_one_sixth S hS_card

lemma tiltedNSliceMat_30000_strip_le_one_sixth (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ a₀ : ℕ) :
    ∑ a₁ ∈ (Finset.range (3 * (r₀ + 30000) + 1)).filter (fun a₁ => ¬ IsThreeStepCushioned (r₀ + 30000) a₁),
      tiltedNSliceMat L ξ r₀ 30000 a₀ a₁ ≤ 1 / 6 :=
  tiltedNSliceMat_strip_le_one_sixth_aux L r₀ (r₀ + 30000) 30000 a₀ ξ rfl (by decide)

private lemma superstep_lin_arith {M₀ M₁ M₂ Mstrip Mstub : ℝ}
    (hm1 : M₁ ≤ M₀) (hstrip : Mstrip ≤ (1 / 6 : ℝ) * M₀)
    (hm2 : M₂ ≤ (1 - 1 / 101250 : ℝ) * M₁ + (1 / 101250 : ℝ) * Mstrip + (1 / 101250 : ℝ) * Mstub) :
    M₂ ≤ (1 - 1 / 121500 : ℝ) * M₀ + (1 / 101250 : ℝ) * Mstub := by linarith

/-- Unconditional `30003`-slice Cramér-tilted supermartingale contraction up to the stubborn defect
`(1 / 101250) * tiltedStubbornMass L ξ (r₀ + 30000)`. -/
theorem tilted_superstep_30003_contraction_add_stubborn {L r₀ : ℕ} (ξ : ZMod (2 ^ L))
    (hr : 3 * (r₀ + 30003) ≤ L) :
    tiltedSliceMass L ξ (r₀ + 30003) ≤
      (1 - 1 / 121500 : ℝ) * tiltedSliceMass L ξ r₀ +
        (1 / 101250 : ℝ) * tiltedStubbornMass L ξ (r₀ + 30000) := by
  set r₁ := r₀ + 30000 with hr₁_def
  let α : ℝ := 1 / 101250
  have hrL2 : 3 * (r₁ + 2) < L := by omega
  have hstep3 : tiltedSliceMass L ξ (r₁ + 3) =
      ∑ a₁ ∈ Finset.range (3 * r₁ + 1), tiltedDPBlock L ξ r₁ a₁ *
        ∑ a₃ ∈ Finset.range (3 * (r₁ + 3) + 1), tiltedThreeStepMat L ξ r₁ a₁ a₃ := by
    unfold tiltedSliceMass; simp_rw [tiltedDPBlock_add_three]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => (Finset.mul_sum _ _ _).symm
  have hrow_pt : ∀ a₁ ∈ Finset.range (3 * r₁ + 1),
      ∑ a₃ ∈ Finset.range (3 * (r₁ + 3) + 1), tiltedThreeStepMat L ξ r₁ a₁ a₃ ≤
        (1 - α) + (if ¬ IsThreeStepCushioned r₁ a₁ then α else 0) +
          (if IsStubbornState L ξ r₁ a₁ then α else 0) := by
    intro a₁ ha₁
    have ha₁_le : a₁ ≤ 3 * r₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)
    have hrow1 := tiltedThreeStepMat_row_sum_le_one L ξ r₁ a₁ (3 * (r₁ + 3) + 1)
    by_cases hcush : IsThreeStepCushioned r₁ a₁
    · by_cases hstub : IsStubbornState L ξ r₁ a₁
      · simp [hcush, hstub]; linarith
      · have hdrop := classC_three_step_cramer_contraction ξ hrL2 ha₁_le hcush hstub
          (S := 3 * (r₁ + 3) + 1)
        simp only [hcush, not_true_eq_false, ↓reduceIte, hstub, add_zero]
        exact hdrop
    · simp only [hcush, not_false_eq_true, ↓reduceIte]
      have hnon : 0 ≤ if IsStubbornState L ξ r₁ a₁ then α else 0 := by split_ifs <;> positivity
      linarith
  have hm3_le : tiltedSliceMass L ξ (r₁ + 3) ≤
      (1 - α) * tiltedSliceMass L ξ r₁ +
        α * (∑ a₁ ∈ (Finset.range (3 * r₁ + 1)).filter (fun a₁ => ¬ IsThreeStepCushioned r₁ a₁),
          tiltedDPBlock L ξ r₁ a₁) + α * tiltedStubbornMass L ξ r₁ := by
    have hsum1 : tiltedSliceMass L ξ (r₁ + 3) ≤ ∑ a₁ ∈ Finset.range (3 * r₁ + 1), tiltedDPBlock L ξ r₁ a₁ *
        ((1 - α) + (if ¬ IsThreeStepCushioned r₁ a₁ then α else 0) + (if IsStubbornState L ξ r₁ a₁ then α else 0)) := by
      rw [hstep3]
      exact Finset.sum_le_sum fun a₁ ha₁ => mul_le_mul_of_nonneg_left (hrow_pt a₁ ha₁) (tiltedDPBlock_nonneg L ξ r₁ a₁)
    have hexp : ∀ a₁ ∈ Finset.range (3 * r₁ + 1),
        tiltedDPBlock L ξ r₁ a₁ * ((1 - α) + (if ¬ IsThreeStepCushioned r₁ a₁ then α else 0) +
            (if IsStubbornState L ξ r₁ a₁ then α else 0)) =
          (1 - α) * tiltedDPBlock L ξ r₁ a₁ + α * (if ¬ IsThreeStepCushioned r₁ a₁ then tiltedDPBlock L ξ r₁ a₁ else 0) +
            α * (if IsStubbornState L ξ r₁ a₁ then tiltedDPBlock L ξ r₁ a₁ else 0) := fun a₁ _ => by
      by_cases h1 : ¬ IsThreeStepCushioned r₁ a₁ <;> by_cases h2 : IsStubbornState L ξ r₁ a₁ <;> simp [h1, h2] <;> ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter] at hsum1
    exact hsum1
  have hstrip_le : ∑ a₁ ∈ (Finset.range (3 * r₁ + 1)).filter (fun a₁ => ¬ IsThreeStepCushioned r₁ a₁),
      tiltedDPBlock L ξ r₁ a₁ ≤ (1 / 6 : ℝ) * tiltedSliceMass L ξ r₀ := by
    rw [hr₁_def]; simp_rw [tiltedDPBlock_add_nslice]; rw [Finset.sum_comm]
    calc _ = ∑ a₀ ∈ Finset.range (3 * r₀ + 1), tiltedDPBlock L ξ r₀ a₀ *
            ∑ a₁ ∈ (Finset.range (3 * (r₀ + 30000) + 1)).filter (fun a₁ => ¬ IsThreeStepCushioned (r₀ + 30000) a₁),
              tiltedNSliceMat L ξ r₀ 30000 a₀ a₁ := Finset.sum_congr rfl fun a₀ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ a₀ ∈ Finset.range (3 * r₀ + 1), tiltedDPBlock L ξ r₀ a₀ * (1 / 6 : ℝ) := Finset.sum_le_sum fun a₀ _ =>
            mul_le_mul_of_nonneg_left (tiltedNSliceMat_30000_strip_le_one_sixth L ξ r₀ a₀) (tiltedDPBlock_nonneg L ξ r₀ a₀)
      _ = (1 / 6 : ℝ) * tiltedSliceMass L ξ r₀ := by rw [← Finset.sum_mul, mul_comm]; rfl
  have hm1_le : tiltedSliceMass L ξ r₁ ≤ tiltedSliceMass L ξ r₀ := tiltedSliceMass_mono ξ (by omega)
  rw [show r₀ + 30003 = r₁ + 3 by omega]
  exact superstep_lin_arith hm1_le hstrip_le hm3_le

/-! ## 4. Non-Vanishing First-Half Sanity, `RidoutStubbornPathBudget`, & `swap3Avg` Decay -/

/-- Whenever `3 * r ≤ L`, `ξ ≠ 0`, and `circDist L ξ < 2 ^ (L - 3 * r)`, `srem` never vanishes. -/
theorem srem_proj3Residue_ne_zero_of_circDist_lt {L r a : ℕ} (_hrL : 3 * r ≤ L)
    (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L - 3 * r)) :
    srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 := by
  intro hs0
  let M := L - 3 * r
  let f := ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * r))) (ZMod (2 ^ M))
  have hproj0 : f (ξ * (inv3ZMod L) ^ (a + 1)) = 0 := by
    have hs' : ((srem M (proj3Residue L ξ r a) : ℤ) : ZMod (2 ^ M)) = 0 := by rw [hs0, Int.cast_zero]
    unfold proj3Residue at hs'; rwa [srem_cast_zmod] at hs'
  have hinv_inv3 : f (inv3ZMod L) = inv3ZMod M := by
    have hz : f (3 : ZMod (2 ^ L)) = (3 : ZMod (2 ^ M)) := map_natCast f 3
    have h1 : (3 : ZMod (2 ^ M)) * f (inv3ZMod L) = 1 := by
      calc (3 : ZMod (2 ^ M)) * f (inv3ZMod L)
          = f (3 : ZMod (2 ^ L)) * f (inv3ZMod L) := by rw [hz]
        _ = f ((3 : ZMod (2 ^ L)) * inv3ZMod L) := (map_mul f _ _).symm
        _ = f 1 := by rw [three_inv3_cancel L]
        _ = 1 := map_one f
    calc f (inv3ZMod L) = (inv3ZMod M * (3 : ZMod (2 ^ M))) * f (inv3ZMod L) := by
          rw [mul_comm (inv3ZMod M) 3, three_inv3_cancel M, one_mul]
      _ = inv3ZMod M * ((3 : ZMod (2 ^ M)) * f (inv3ZMod L)) := by ring
      _ = inv3ZMod M := by rw [h1, mul_one]
  have hf_zero : f ξ = 0 := by
    rw [map_mul, map_pow, hinv_inv3] at hproj0
    calc f ξ = (f ξ * (inv3ZMod M) ^ (a + 1)) * (3 : ZMod (2 ^ M)) ^ (a + 1) := by
          rw [mul_assoc, mul_comm ((inv3ZMod M) ^ (a + 1)), inv3_pow_cancel, mul_one]
      _ = 0 := by rw [hproj0, zero_mul]
  have hdvd_val : 2 ^ M ∣ ξ.val := by
    have hnat : ((ξ.val : ℕ) : ZMod (2 ^ M)) = 0 := by
      have hcast : ((ξ.val : ℕ) : ZMod (2 ^ L)) = ξ := ZMod.natCast_zmod_val ξ
      have := congrArg f hcast; rwa [map_natCast, hf_zero] at this
    exact (ZMod.natCast_eq_zero_iff ξ.val (2 ^ M)).mp hnat
  have hval_pos : 0 < ξ.val := by
    by_contra h0; apply hξ
    rw [← ZMod.natCast_zmod_val ξ, show ξ.val = 0 by omega, Nat.cast_zero]
  have hval_ge : 2 ^ M ≤ ξ.val := Nat.le_of_dvd hval_pos hdvd_val
  have hrem_pos : 0 < 2 ^ L - ξ.val := by have := ξ.val_lt; omega
  have hrem_ge : 2 ^ M ≤ 2 ^ L - ξ.val :=
    Nat.le_of_dvd hrem_pos (Nat.dvd_sub (pow_dvd_pow 2 (Nat.sub_le L (3 * r))) hdvd_val)
  exact absurd hdist (not_lt.mpr (le_min hval_ge hrem_ge))

/-- Explicit exponential decay rate `5 * 10^(-12)` for `swap3Avg L ξ` under `RidoutStubbornPathBudget`. -/
noncomputable def bridge1AvgDecayRate : ℝ := 1 / (2 * (10 : ℝ) ^ 11)

/-- Explicit exponential frequency cutoff `R_bridge1 L = 2 ^ ⌊L / (4 * 10^11)⌋`. -/
def R_bridge1 (L : ℕ) : ℕ := 2 ^ (L / (4 * 10 ^ 11))

/-- **Multi-Corridor Ridout Checkpoint Budget (`R2`, isolated for Campaign 33+ formalisation):**
at the `30000`-slice checkpoints inside the first-half horizon `3 * (30003 * (j + 1)) ≤ L / 2`,
non-zero low-pass frequencies `0 < circDist L ξ < R_fn L` place at most `1 / 3` of active Cramér
mass onto `IsStubbornState` corridors. -/
def RidoutStubbornPathBudget (R_fn : ℕ → ℕ) : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R_fn L →
      ∀ j : ℕ, 3 * (30003 * (j + 1)) ≤ L / 2 →
        tiltedStubbornMass L ξ (30003 * j + 30000) ≤
          (1 / 3 : ℝ) * tiltedSliceMass L ξ (30003 * j)

private lemma superstep_third_arith {M₀ M₁ S₀ : ℝ}
    (h1 : M₁ ≤ (1 - 1 / 121500 : ℝ) * M₀ + (1 / 101250 : ℝ) * S₀)
    (h2 : S₀ ≤ (1 / 3 : ℝ) * M₀) :
    M₁ ≤ (202499 / 202500 : ℝ) * M₀ := by linarith

private lemma tiltedSliceMass_superstep_iter {L : ℕ} (ξ : ZMod (2 ^ L))
    (hstep : ∀ j : ℕ, 3 * (30003 * (j + 1)) ≤ L / 2 →
      tiltedStubbornMass L ξ (30003 * j + 30000) ≤ (1 / 3 : ℝ) * tiltedSliceMass L ξ (30003 * j)) :
    ∀ J : ℕ, 3 * (30003 * J) ≤ L / 2 →
      tiltedSliceMass L ξ (30003 * J) ≤ (202499 / 202500 : ℝ) ^ J := by
  intro J
  induction J with
  | zero => intro _; rw [Nat.mul_zero, tiltedSliceMass_zero, pow_zero]
  | succ J ih =>
      intro hJ
      have ih' := ih (by omega)
      have hsup := tilted_superstep_30003_contraction_add_stubborn ξ (r₀ := 30003 * J) (by omega)
      rw [show 30003 * (J + 1) = 30003 * J + 30003 by omega]
      calc tiltedSliceMass L ξ (30003 * J + 30003)
          ≤ (202499 / 202500 : ℝ) * tiltedSliceMass L ξ (30003 * J) :=
            superstep_third_arith hsup (hstep J hJ)
        _ ≤ (202499 / 202500 : ℝ) * (202499 / 202500 : ℝ) ^ J :=
            mul_le_mul_of_nonneg_left ih' (by norm_num)
        _ = (202499 / 202500 : ℝ) ^ (J + 1) := by rw [pow_succ']

theorem swap3Avg_exponential_decay_of_stubborn_budget {R_fn : ℕ → ℕ}
    (hbud : RidoutStubbornPathBudget R_fn) :
    ∃ C_avg : ℝ, 0 < C_avg ∧ ∃ L₁ : ℕ, 1 ≤ L₁ ∧
      ∀ L : ℕ, L₁ ≤ L →
        ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R_fn L →
          swap3Avg L ξ ≤ C_avg * (2 : ℝ) ^ (-bridge1AvgDecayRate * (L : ℝ)) := by
  obtain ⟨L₀, hL₀⟩ := hbud
  obtain ⟨c₀, hc₀_pos, hspitzer⟩ := spitzer_ballot_k_inv_three_halves_lower_bound
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp_sq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt).le
  let C_poly : ℝ := 64 * (10 : ℝ) ^ 22
  let C_avg : ℝ := C_poly / c₀ + 1
  let L₁ : ℕ := max L₀ 360036
  refine ⟨C_avg, by positivity, L₁, by omega, fun L hL ξ hξ hdist => ?_⟩
  have hL_pos_nat : 1 ≤ L := by omega
  have hL360 : 360036 ≤ L := le_trans (le_max_right _ _) hL
  let J := L / 180018
  have hJ_bound : 3 * (30003 * J) ≤ L / 2 := by dsimp [J]; omega
  have hJ_lb : L ≤ 360036 * J := by
    have hq2 : 2 ≤ L / 180018 := (Nat.le_div_iff_mul_le (by decide : 0 < 180018)).mpr hL360
    have hrem := Nat.div_add_mod L 180018
    have hm := Nat.mod_lt L (by decide : 0 < 180018)
    dsimp [J]; nlinarith
  have hmass := tiltedSliceMass_superstep_iter ξ (hL₀ L (le_trans (le_max_left _ _) hL) ξ hξ hdist)
    J hJ_bound
  have htilted_le : tiltedTransferDP L ξ ≤ (202499 / 202500 : ℝ) ^ J :=
    (tiltedTransferDP_le_sliceMass ξ (by omega)).trans hmass
  have hpow_exp : (202499 / 202500 : ℝ) ^ J ≤ Real.exp (-(J : ℝ) / 202500) := by
    have h1 : (202499 / 202500 : ℝ) ≤ Real.exp (-(1 / 202500 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 202500 : ℝ))]
    calc _ ≤ (Real.exp (-(1 / 202500 : ℝ))) ^ J := pow_le_pow_left₀ (by norm_num) h1 J
      _ = Real.exp ((J : ℝ) * (-(1 / 202500 : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(J : ℝ) / 202500) := by ring_nf
  have hbase_two : Real.exp (-(J : ℝ) / 202500) ≤ (2 : ℝ) ^ (-(1 / (10 : ℝ) ^ 11) * (L : ℝ)) := by
    have hJr : (L : ℝ) ≤ 360036 * (J : ℝ) := by exact_mod_cast hJ_lb
    have hJ_real : (L : ℝ) / (10 : ℝ) ^ 11 ≤ (J : ℝ) / 202500 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hexp_le : -(J : ℝ) / 202500 ≤ Real.log 2 * (-(1 / (10 : ℝ) ^ 11) * (L : ℝ)) := by
      have h1 : Real.log 2 * ((L : ℝ) / (10 : ℝ) ^ 11) ≤ 1 * ((L : ℝ) / (10 : ℝ) ^ 11) :=
        mul_le_mul_of_nonneg_right hlog2_le1 (by positivity)
      linarith
    calc _ ≤ Real.exp (Real.log 2 * (-(1 / (10 : ℝ) ^ 11) * (L : ℝ))) := Real.exp_le_exp.mpr hexp_le
      _ = (2 : ℝ) ^ (-(1 / (10 : ℝ) ^ 11) * (L : ℝ)) := by rw [Real.rpow_def_of_pos (by norm_num)]
  have hLsqrt : (L : ℝ) * Real.sqrt (L : ℝ) ≤ C_poly * (2 : ℝ) ^ (bridge1AvgDecayRate * (L : ℝ)) := by
    let u : ℝ := (Real.log 2 / (4 * (10 : ℝ) ^ 11)) * (L : ℝ)
    have hu_nn : 0 ≤ u := by positivity
    have hu_sq : u ^ 2 ≤ (2 : ℝ) ^ (bridge1AvgDecayRate * (L : ℝ)) := by
      have hu_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have h1 : u ^ 2 ≤ Real.exp (2 * u) := calc u ^ 2 = u * u := sq u
        _ ≤ Real.exp u * Real.exp u := mul_le_mul hu_exp hu_exp hu_nn (Real.exp_pos u).le
        _ = Real.exp (u + u) := (Real.exp_add u u).symm
        _ = Real.exp (2 * u) := by ring_nf
      rwa [show Real.exp (2 * u) = (2 : ℝ) ^ (bridge1AvgDecayRate * (L : ℝ)) by
        rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; unfold bridge1AvgDecayRate; dsimp [u]; ring] at h1
    have hL_le_sq : (L : ℝ) * Real.sqrt (L : ℝ) ≤ (L : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos_nat
      have hsq : Real.sqrt (L : ℝ) ≤ (L : ℝ) := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
      nlinarith
    have hLsq_eq : (L : ℝ) ^ 2 = ((4 * (10 : ℝ) ^ 11 / Real.log 2) ^ 2) * u ^ 2 := by dsimp [u]; field_simp [hlog2_pos.ne']
    have hfac_le : (4 * (10 : ℝ) ^ 11 / Real.log 2) ^ 2 ≤ C_poly := by
      have hinv : 4 * (10 : ℝ) ^ 11 / Real.log 2 ≤ 8 * (10 : ℝ) ^ 11 := by rw [div_le_iff₀ hlog2_pos]; nlinarith
      calc _ ≤ (8 * (10 : ℝ) ^ 11) ^ 2 := by gcongr
        _ = C_poly := by dsimp [C_poly]; ring
    calc _ ≤ (L : ℝ) ^ 2 := hL_le_sq
      _ = ((4 * (10 : ℝ) ^ 11 / Real.log 2) ^ 2) * u ^ 2 := hLsq_eq
      _ ≤ C_poly * (2 : ℝ) ^ (bridge1AvgDecayRate * (L : ℝ)) := mul_le_mul hfac_le hu_sq (sq_nonneg u) (by positivity)
  have hsp_L := hspitzer L hL_pos_nat
  have hcard_pos : (0 : ℝ) < ((ballotWords L).card : ℝ) := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos_nat
    linarith [show 0 < c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) / ((L : ℝ) * Real.sqrt (L : ℝ)) by positivity]
  have hdp_le : swap3TransferDP L ξ ≤ (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (2 : ℝ) ^ (-(1 / (10 : ℝ) ^ 11) * (L : ℝ)) :=
    (swap3TransferDP_le_two_pow_binEntropy_mul_tilted hL_pos_nat ξ).trans
      (mul_le_mul_of_nonneg_left (htilted_le.trans (hpow_exp.trans hbase_two)) (by positivity))
  have hsplit_exp : (2 : ℝ) ^ (-(1 / (10 : ℝ) ^ 11) * (L : ℝ)) =
      (2 : ℝ) ^ (-bridge1AvgDecayRate * (L : ℝ)) * (2 : ℝ) ^ (-bridge1AvgDecayRate * (L : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; unfold bridge1AvgDecayRate; ring
  have hcancel_b : (2 : ℝ) ^ (bridge1AvgDecayRate * (L : ℝ)) * (2 : ℝ) ^ (-bridge1AvgDecayRate * (L : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
  have hH2_pos : (0 : ℝ) < (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by positivity
  have hlow_inv : (((ballotWords L).card : ℝ))⁻¹ ≤ ((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ))) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hcard_pos (by positivity)]
    rw [div_le_iff₀ (show (0 : ℝ) < (L : ℝ) * Real.sqrt (L : ℝ) by positivity)] at hsp_L; nlinarith
  rw [swap3Avg_eq_transfer_dp, div_eq_mul_inv]
  calc swap3TransferDP L ξ * (((ballotWords L).card : ℝ))⁻¹
      ≤ ((2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (2 : ℝ) ^ (-(1 / (10 : ℝ) ^ 11) * (L : ℝ))) *
          (((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)))) :=
          mul_le_mul hdp_le hlow_inv (inv_nonneg.mpr hcard_pos.le) (by positivity)
    _ ≤ ((2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) *
            ((2 : ℝ) ^ (-bridge1AvgDecayRate * (L : ℝ)) * (2 : ℝ) ^ (-bridge1AvgDecayRate * (L : ℝ)))) *
          ((C_poly * (2 : ℝ) ^ (bridge1AvgDecayRate * (L : ℝ))) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)))) := by
          rw [hsplit_exp]; gcongr
    _ = (C_poly / c₀) * (2 : ℝ) ^ (-bridge1AvgDecayRate * (L : ℝ)) := by
          calc _ = (C_poly / c₀) * (((2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) / (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ))) *
                ((2 : ℝ) ^ (bridge1AvgDecayRate * (L : ℝ)) * (2 : ℝ) ^ (-bridge1AvgDecayRate * (L : ℝ))) *
                (2 : ℝ) ^ (-bridge1AvgDecayRate * (L : ℝ))) := by ring
            _ = _ := by rw [div_self hH2_pos.ne', hcancel_b, one_mul, one_mul]
    _ ≤ C_avg * (2 : ℝ) ^ (-bridge1AvgDecayRate * (L : ℝ)) := mul_le_mul_of_nonneg_right (by dsimp [C_avg]; linarith) (by positivity)

end CollatzAnalytic.CramerSupermartingaleAndStripThinningCore

-- APAF Bioinformatics | CramerSupermartingaleAndStripThinningCore.lean | Approved | 2026-12-11
