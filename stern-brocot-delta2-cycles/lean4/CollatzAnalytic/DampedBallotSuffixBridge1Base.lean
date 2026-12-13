/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeometricBlockUnconditionalBridge1Core

/-!
# Damped Cramér Ballot-Suffix Factorisation & `O(L^(-1/2))` Suffix Bound (`Track 46A` Part 1)

Establishes the exact damped Cramér endpoint identity and zero-Stirling Binomial suffix saving
for `Bridge 1`:

1. **`swap3TransferDP_eq_two_pow_binEntropy_mul_damped`:**
   `swap3TransferDP L ξ = 2^(H₂(p₀) L) * ∑ a > L p₀, (q₀ / p₀)^(a - p₀ L) * tiltedDPTail L ξ (L - 3(L/3)) a`.
2. **`cramer_binom_peak_le_sixteen_div_sqrt`:**
   Zero-Stirling Bernoulli plateau bound `cramerBinomW N k ≤ 16 / Real.sqrt N` for all `N ≥ 1`.
3. **`swap3TransferDP_le_damped_sqrt_sliceMass` & `swap3Avg_le_linear_mul_tiltedSliceMass`:**
   Saves a full `√L` factor over Campaign 45 (`L` instead of `L^(3/2)`):
   `swap3Avg L ξ ≤ C_lin * L * tiltedSliceMass L ξ (L / 6)`.
-/

namespace CollatzAnalytic.DampedBallotSuffixBridge1Base

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic CollatzAnalytic.BilinearCarryConvolutionEnergy CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.ValuationShellCore CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise

/-! ## 1. Exact Damped Cramér Endpoint Identity -/

private lemma dbsb_damped_cramer_pointwise {L A : ℕ} (hAL : A ≤ L) :
    (2 : ℝ) ^ (-(binEntropy cramerP0 * (L : ℝ))) *
        (cramerP0 / cramerQ0) ^ ((A : ℝ) - cramerP0 * (L : ℝ)) =
      cramerP0 ^ A * cramerQ0 ^ (L - A) := by
  have hpq_pos : 0 < cramerP0 / cramerQ0 := div_pos cramerP0_pos cramerQ0_pos
  rw [two_pow_neg_binEntropy_factorisation, cramer_pow_factorisation hAL, mul_assoc,
    ← Real.rpow_add hpq_pos]
  congr 2; ring

private lemma dbsb_damped_reciprocal_eq {L A : ℕ} (ξ : ZMod (2 ^ L)) (hAL : A ≤ L) :
    dpTail L ξ (L - 3 * (L / 3)) A =
      (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) *
        ((cramerQ0 / cramerP0) ^ ((A : ℝ) - cramerP0 * (L : ℝ)) *
          tiltedDPTail L ξ (L - 3 * (L / 3)) A) := by
  have hp_pos := cramerP0_pos
  have hq_pos := cramerQ0_pos
  have hm_eq : 3 * (L / 3) + (L - 3 * (L / 3)) = L := by omega
  have hdt := dpTail_mul_cramer_eq L ξ (L - 3 * (L / 3)) A (by omega)
  rw [hm_eq] at hdt
  have hfac := dbsb_damped_cramer_pointwise hAL
  have hinv_exp : (cramerQ0 / cramerP0) ^ ((A : ℝ) - cramerP0 * (L : ℝ)) =
      ((cramerP0 / cramerQ0) ^ ((A : ℝ) - cramerP0 * (L : ℝ)))⁻¹ := by
    rw [← inv_div cramerP0 cramerQ0, Real.inv_rpow (div_pos hp_pos hq_pos).le]
  have h2_inv : ((2 : ℝ) ^ (-(binEntropy cramerP0 * (L : ℝ))))⁻¹ =
      (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
  have hpow_ne : (cramerP0 ^ A * cramerQ0 ^ (L - A) : ℝ) ≠ 0 := by positivity
  calc dpTail L ξ (L - 3 * (L / 3)) A
      = (cramerP0 ^ A * cramerQ0 ^ (L - A))⁻¹ * tiltedDPTail L ξ (L - 3 * (L / 3)) A := by
          rw [← hdt, ← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
    _ = ((2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) *
          (cramerQ0 / cramerP0) ^ ((A : ℝ) - cramerP0 * (L : ℝ))) *
          tiltedDPTail L ξ (L - 3 * (L / 3)) A := by
          congr 1
          rw [← hfac, mul_inv, mul_comm (((2 : ℝ) ^ _)⁻¹) (((cramerP0 / cramerQ0) ^ _)⁻¹), h2_inv, hinv_exp]
          ring
    _ = _ := by ring

/-- **Exact Damped Cramér Endpoint Identity (`Track 46A`):**
For every `L ≥ 1` and `ξ : ZMod (2 ^ L)`,
`swap3TransferDP L ξ = 2^(H₂(p₀) L) * ∑ a > L p₀, (q₀ / p₀)^(a - p₀ L) * tiltedDPTail L ξ (L - 3*(L/3)) a`. -/
theorem swap3TransferDP_eq_two_pow_binEntropy_mul_damped {L : ℕ} (hL : 1 ≤ L)
    (ξ : ZMod (2 ^ L)) :
    swap3TransferDP L ξ =
      (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) *
        ∑ a ∈ (Finset.range (L + 1)).filter (fun a => 2 ^ L < 3 ^ a),
          (cramerQ0 / cramerP0) ^ ((a : ℝ) - cramerP0 * (L : ℝ)) *
            tiltedDPTail L ξ (L - 3 * (L / 3)) a := by
  unfold swap3TransferDP
  have hm_eq : 3 * (L / 3) + (L - 3 * (L / 3)) = L := by omega
  have hsplit : ∑ a ∈ Finset.range (L + 1), dpTail L ξ (L - 3 * (L / 3)) a =
      ∑ a ∈ (Finset.range (L + 1)).filter (fun a => 2 ^ L < 3 ^ a),
        dpTail L ξ (L - 3 * (L / 3)) a := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (L + 1)) (fun a => 2 ^ L < 3 ^ a)]
    have hzero : ∑ a ∈ (Finset.range (L + 1)).filter (fun a => ¬ 2 ^ L < 3 ^ a),
        dpTail L ξ (L - 3 * (L / 3)) a = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_filter] at ha
      apply dpTail_support_valid ξ (L - 3 * (L / 3)) a (by omega)
      rw [hm_eq]; exact Nat.le_of_not_lt ha.2
    rw [hzero, add_zero]
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haL : a ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  exact dbsb_damped_reciprocal_eq ξ haL

/-! ## 2. Zero-Stirling Bernoulli Binomial Peak & `O(1 / √L)` Damped Suffix Bound -/

private lemma dbsb_binom_near_mode_step {N m i : ℕ} (hN : 100 < N)
    (hm_eq : m = Nat.floor (((N : ℝ) + 1) * cramerP0))
    (hi1 : i + 1 ≤ m) (hgap : m - (i + 1) ≤ Nat.sqrt (N / 10)) :
    (1 - (Nat.sqrt (N / 10) + 1 : ℝ) / ((N : ℝ) / 5)) * cramerBinomW N (i + 1) ≤ cramerBinomW N i := by
  have hm_lt : ((N : ℝ) + 1) * cramerP0 < (m : ℝ) + 1 := by rw [hm_eq]; exact Nat.lt_floor_add_one _
  have hm_le_real : (m : ℝ) ≤ ((N : ℝ) + 1) * cramerP0 := by
    rw [hm_eq]; exact Nat.floor_le (mul_nonneg (by positivity) cramerP0_pos.le)
  have hm_le_N : m ≤ N := by
    have : (m : ℝ) < (N : ℝ) + 1 := by nlinarith [hm_le_real, cramerP0_bounds.2]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  let d := Nat.sqrt (N / 10)
  have hi_lt : i < N := by omega
  have hcr : (Nat.choose N (i + 1) : ℝ) * ((i : ℝ) + 1) = (Nat.choose N i : ℝ) * ((N : ℝ) - (i : ℝ)) := by
    have hcr' : (Nat.choose N (i + 1) : ℝ) * ((i : ℝ) + 1) = (Nat.choose N i : ℝ) * ((N - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N i
    rwa [Nat.cast_sub hi_lt.le] at hcr'
  have hq_id : ((i : ℝ) + 1) * cramerQ0 = ((N : ℝ) - (i : ℝ)) * cramerP0 + (((i : ℝ) + 1) - ((N : ℝ) + 1) * cramerP0) := by
    linear_combination ((i : ℝ) + 1) * cramerP0_add_cramerQ0
  have hm_sub : (m : ℝ) - ((i : ℝ) + 1) ≤ (d : ℝ) := by
    have h1 : ((m - (i + 1) : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hgap
    rwa [Nat.cast_sub hi1, Nat.cast_add, Nat.cast_one] at h1
  have hgap_r : ((N : ℝ) + 1) * cramerP0 - ((i : ℝ) + 1) ≤ (d : ℝ) + 1 := by linarith
  have hrem_p : (N : ℝ) / 5 ≤ ((N : ℝ) - (i : ℝ)) * cramerP0 := by
    have hNm : (N : ℝ) / 3 - 1 ≤ (N : ℝ) - (m : ℝ) := by
      have h3 : cramerP0 < 2 / 3 := cramerP0_bounds.2
      have : (m : ℝ) ≤ ((N : ℝ) + 1) * (2 / 3) := le_trans hm_le_real (mul_le_mul_of_nonneg_left h3.le (by positivity))
      linarith
    have hNi : (N : ℝ) - (m : ℝ) ≤ (N : ℝ) - (i : ℝ) := by
      have : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : i ≤ m)
      linarith
    have hN100 : (100 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    nlinarith [cramerP0_bounds.1]
  have hcoef : (1 - ((d : ℝ) + 1) / ((N : ℝ) / 5)) * (((N : ℝ) - (i : ℝ)) * cramerP0) ≤ ((i : ℝ) + 1) * cramerQ0 := by
    have hN5 : (0 : ℝ) < (N : ℝ) / 5 := by positivity
    have hdiv : ((d : ℝ) + 1) / ((N : ℝ) / 5) * (((N : ℝ) - (i : ℝ)) * cramerP0) ≥ (d : ℝ) + 1 := by
      have hmul := mul_le_mul_of_nonneg_left hrem_p (show (0 : ℝ) ≤ ((d : ℝ) + 1) / ((N : ℝ) / 5) by positivity)
      have heq : ((d : ℝ) + 1) / ((N : ℝ) / 5) * ((N : ℝ) / 5) = (d : ℝ) + 1 := by field_simp [hN5.ne']
      linarith
    linarith
  have hrem_pos : 0 < ((N : ℝ) - (i : ℝ)) * cramerP0 := by
    have : (100 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [cramerBinomW_eq_of_le (by omega), cramerBinomW_eq_of_le hi_lt.le]
  have hch_nn : 0 ≤ (Nat.choose N (i + 1) : ℝ) * cramerP0 ^ (i + 1) * cramerQ0 ^ (N - (i + 1)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg cramerP0_pos.le _)) (pow_nonneg cramerQ0_pos.le _)
  have hrel : ((N : ℝ) - (i : ℝ)) * cramerP0 * ((Nat.choose N i : ℝ) * cramerP0 ^ i * cramerQ0 ^ (N - i)) =
      ((i : ℝ) + 1) * cramerQ0 * ((Nat.choose N (i + 1) : ℝ) * cramerP0 ^ (i + 1) * cramerQ0 ^ (N - (i + 1))) := by
    rw [show N - i = (N - (i + 1)) + 1 by omega, pow_succ cramerQ0 (N - (i + 1)), pow_succ cramerP0 i]
    calc _ = ((Nat.choose N i : ℝ) * ((N : ℝ) - (i : ℝ))) * (cramerP0 ^ i * cramerP0 * cramerQ0 ^ (N - (i + 1)) * cramerQ0) := by ring
      _ = ((Nat.choose N (i + 1) : ℝ) * ((i : ℝ) + 1)) * (cramerP0 ^ i * cramerP0 * cramerQ0 ^ (N - (i + 1)) * cramerQ0) := by rw [← hcr]
      _ = _ := by ring
  have hmul : (((N : ℝ) - (i : ℝ)) * cramerP0) *
        ((1 - ((d : ℝ) + 1) / ((N : ℝ) / 5)) * ((Nat.choose N (i + 1) : ℝ) * cramerP0 ^ (i + 1) * cramerQ0 ^ (N - (i + 1)))) ≤
      (((N : ℝ) - (i : ℝ)) * cramerP0) * ((Nat.choose N i : ℝ) * cramerP0 ^ i * cramerQ0 ^ (N - i)) := by
    calc _ = (1 - ((d : ℝ) + 1) / ((N : ℝ) / 5)) * (((N : ℝ) - (i : ℝ)) * cramerP0) *
            ((Nat.choose N (i + 1) : ℝ) * cramerP0 ^ (i + 1) * cramerQ0 ^ (N - (i + 1))) := by ring
      _ ≤ (((i : ℝ) + 1) * cramerQ0) *
            ((Nat.choose N (i + 1) : ℝ) * cramerP0 ^ (i + 1) * cramerQ0 ^ (N - (i + 1))) :=
          mul_le_mul_of_nonneg_right hcoef hch_nn
      _ = _ := hrel.symm
  exact le_of_mul_le_mul_left hmul hrem_pos

/-- **Zero-Stirling Bernoulli Binomial Peak Bound (`Track 46A`):**
For every `N ≥ 1` and `k : ℕ`, `cramerBinomW N k ≤ 16 / Real.sqrt (N : ℝ)`. -/
theorem cramer_binom_peak_le_sixteen_div_sqrt {N k : ℕ} (hN : 1 ≤ N) :
    cramerBinomW N k ≤ 16 / Real.sqrt (N : ℝ) := by
  have hbinom_sum : ∑ j ∈ Finset.range (N + 1), cramerBinomW N j = 1 := by
    have h := (Commute.all cramerP0 cramerQ0).add_pow N
    rw [cramerP0_add_cramerQ0, one_pow] at h
    calc ∑ j ∈ Finset.range (N + 1), cramerBinomW N j
        = ∑ j ∈ Finset.range (N + 1), cramerP0 ^ j * cramerQ0 ^ (N - j) * (Nat.choose N j : ℝ) :=
            Finset.sum_congr rfl fun j hj => by
              rw [cramerBinomW_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; ring
      _ = 1 := h.symm
  by_cases hk : k ≤ N
  · have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
    by_cases hN100 : N ≤ 100
    · have hk_le1 : cramerBinomW N k ≤ 1 := by
        calc cramerBinomW N k ≤ ∑ j ∈ Finset.range (N + 1), cramerBinomW N j :=
              Finset.single_le_sum (fun j _ => cramerBinomW_nonneg N j) (Finset.mem_range.mpr (by omega))
          _ = 1 := hbinom_sum
      have hsq_le : Real.sqrt (N : ℝ) ≤ 10 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by exact_mod_cast (by omega : N ≤ 100)⟩
      have h16 : (1 : ℝ) ≤ 16 / Real.sqrt (N : ℝ) := by rw [le_div_iff₀ hsqrt_pos]; linarith
      exact hk_le1.trans h16
    · have hN_gt : 100 < N := by omega
      let m := Nat.floor (((N : ℝ) + 1) * cramerP0)
      let d := Nat.sqrt (N / 10)
      have hd_ge3 : 3 ≤ d := Nat.le_sqrt.mpr (by omega)
      have hd_sq : d ^ 2 ≤ N / 10 := by dsimp [d]; rw [sq]; exact Nat.sqrt_le (N / 10)
      have h10d2 : 10 * d ^ 2 ≤ N := by omega
      have hN_lt_10dp1 : N < 10 * (d + 1) ^ 2 := by
        have hlt : N / 10 < (d + 1) ^ 2 := by dsimp [d]; rw [sq]; exact Nat.lt_succ_sqrt (N / 10)
        omega
      have hm_bounds : d + 1 ≤ m ∧ m ≤ N := by
        have hm1 : (N : ℝ) * (3 / 5 : ℝ) - 1 < (m : ℝ) := by
          have h1 : ((N : ℝ) + 1) * cramerP0 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
          nlinarith [cramerP0_bounds.1]
        have hm2 : (m : ℝ) ≤ ((N : ℝ) + 1) * (2 / 3 : ℝ) :=
          (Nat.floor_le (mul_nonneg (by positivity) cramerP0_pos.le)).trans
            (mul_le_mul_of_nonneg_left cramerP0_bounds.2.le (by positivity))
        have h10d_r : 10 * (d : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast h10d2
        have hN_ge : (101 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 101 ≤ N)
        have hd3_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge3
        have hdr : (d : ℝ) ≤ (N : ℝ) / 10 := by nlinarith
        exact ⟨Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (d : ℝ) + 1 < (m : ℝ) + 1)),
          Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (m : ℝ) < (N : ℝ) + 1))⟩
      have hunim := binom_unimodal_max_at_mode N cramerP0 cramerQ0 cramerP0_pos cramerQ0_pos cramerP0_add_cramerQ0
      have hk_le_m : cramerBinomW N k ≤ cramerBinomW N m := by
        rw [cramerBinomW_eq_of_le hk, cramerBinomW_eq_of_le hm_bounds.2]
        exact hunim.2 k hk
      have hm_le_self : ∀ j ≤ N, cramerBinomW N j ≤ cramerBinomW N m := fun j hj => by
        rw [cramerBinomW_eq_of_le hj, cramerBinomW_eq_of_le hm_bounds.2]
        exact hunim.2 j hj
      let α : ℝ := ((d : ℝ) + 1) / ((N : ℝ) / 5)
      have hα_nn : 0 ≤ α := by dsimp [α]; positivity
      have hnear : ∀ t : ℕ, t ≤ d → (1 - (t : ℝ) * α) * cramerBinomW N m ≤ cramerBinomW N (m - t) := fun t ht => by
        induction t with
        | zero => simp
        | succ t ih =>
            have ih' := ih (by omega)
            have hstep := dbsb_binom_near_mode_step hN_gt (rfl : m = Nat.floor (((N : ℝ) + 1) * cramerP0))
              (i := m - (t + 1)) (by omega) (by omega)
            rw [show m - (t + 1) + 1 = m - t by omega] at hstep
            change (1 - α) * cramerBinomW N (m - t) ≤ cramerBinomW N (m - (t + 1)) at hstep
            have hle_m : cramerBinomW N (m - t) ≤ cramerBinomW N m := hm_le_self _ (by omega)
            have h1a : cramerBinomW N (m - t) - α * cramerBinomW N m ≤ (1 - α) * cramerBinomW N (m - t) := by
              nlinarith [hα_nn, hle_m]
            have hlin_t : (1 - ((t : ℝ) + 1) * α) * cramerBinomW N m =
                (1 - (t : ℝ) * α) * cramerBinomW N m - α * cramerBinomW N m := by ring
            push_cast
            linarith only [hlin_t, ih', h1a, hstep]
      have hdα : (d : ℝ) * α ≤ 2 / 3 := by
        have h10 : 10 * (d : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast h10d2
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge3
        dsimp [α]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [h10, hd3]
      have hsum_plat : ((d + 1 : ℕ) : ℝ) * ((1 / 3 : ℝ) * cramerBinomW N m) ≤
          ∑ t ∈ Finset.range (d + 1), cramerBinomW N (m - t) := by
        have h1 : ∀ t ∈ Finset.range (d + 1), (1 / 3 : ℝ) * cramerBinomW N m ≤ cramerBinomW N (m - t) := fun t ht => by
          have ht_le : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          have htr : (t : ℝ) ≤ (d : ℝ) := by exact_mod_cast ht_le
          have hta : 1 / 3 ≤ 1 - (t : ℝ) * α := by nlinarith [hα_nn, hdα, htr]
          exact le_trans (mul_le_mul_of_nonneg_right hta (cramerBinomW_nonneg N m)) (hnear t ht_le)
        calc ((d + 1 : ℕ) : ℝ) * ((1 / 3 : ℝ) * cramerBinomW N m)
            = ∑ _t ∈ Finset.range (d + 1), (1 / 3 : ℝ) * cramerBinomW N m := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ t ∈ Finset.range (d + 1), cramerBinomW N (m - t) := Finset.sum_le_sum h1
      have hsub_sum : ∑ t ∈ Finset.range (d + 1), cramerBinomW N (m - t) ≤ 1 := by
        have hinj := sub_injOn_range (N := d) (show d ≤ m by omega)
        have hsub : (Finset.range (d + 1)).image (fun t => m - t) ⊆ Finset.range (N + 1) := fun j hj => by
          rcases Finset.mem_image.mp hj with ⟨t, ht, rfl⟩
          have : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          exact Finset.mem_range.mpr (by omega)
        calc ∑ t ∈ Finset.range (d + 1), cramerBinomW N (m - t)
            = ∑ j ∈ (Finset.range (d + 1)).image (fun t => m - t), cramerBinomW N j :=
              (Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h => hinj ht₁ ht₂ h)).symm
          _ ≤ ∑ j ∈ Finset.range (N + 1), cramerBinomW N j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => cramerBinomW_nonneg _ _)
          _ = 1 := hbinom_sum
      have hdp1_sq : Real.sqrt (N : ℝ) ≤ 4 * ((d : ℝ) + 1) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have hN16 : (N : ℝ) ≤ 10 * ((d : ℝ) + 1) ^ 2 := by exact_mod_cast hN_lt_10dp1.le
        nlinarith [show (0 : ℝ) ≤ ((d : ℝ) + 1) ^ 2 by positivity]
      have hwm_bound : cramerBinomW N m ≤ 3 / ((d : ℝ) + 1) := by
        have h3 : ((d + 1 : ℕ) : ℝ) * ((1 / 3 : ℝ) * cramerBinomW N m) ≤ 1 := hsum_plat.trans hsub_sum
        push_cast at h3 ⊢
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h3_16 : 3 / ((d : ℝ) + 1) ≤ 16 / Real.sqrt (N : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
        linarith
      exact hk_le_m.trans (hwm_bound.trans h3_16)
  · simp [cramerBinomW, hk]
    positivity

private lemma tiltedTailMat_le_cramer_succ (t a' : ℕ) (f : ℕ → ℝ) (hf_nn : ∀ a, 0 ≤ f a) :
    (∑ a ∈ Finset.range (t + 1), f a * tiltedTailMat t a a') ≤
      cramerQ0 * f a' + cramerP0 * (if a' = 0 then 0 else f (a' - 1)) := by
  have hpt : ∀ a ∈ Finset.range (t + 1),
      f a * tiltedTailMat t a a' ≤
        (if a = a' then cramerQ0 * f a' else 0) +
          (if a' ≠ 0 ∧ a = a' - 1 then cramerP0 * f (a' - 1) else 0) := fun a _ => by
    unfold tiltedTailMat
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, pow_zero, one_mul, Nat.sub_zero,
      pow_one, Nat.sub_self, mul_one, mul_add]
    have hfa := hf_nn a
    have h0 : f a * (if 2 ^ (t + 1) < 3 ^ a ∧ a = a' then cramerQ0 else 0) ≤
        if a = a' then cramerQ0 * f a' else 0 := by
      by_cases h2 : a = a'
      · subst h2
        by_cases h1 : 2 ^ (t + 1) < 3 ^ a
        · simp [h1]; exact le_of_eq (mul_comm _ _)
        · simp [h1]; exact mul_nonneg cramerQ0_pos.le hfa
      · simp [h2]
    have h1 : f a * (if 2 ^ (t + 1) < 3 ^ (a + 1) ∧ a + 1 = a' then cramerP0 else 0) ≤
        if a' ≠ 0 ∧ a = a' - 1 then cramerP0 * f (a' - 1) else 0 := by
      by_cases h2 : a' ≠ 0 ∧ a = a' - 1
      · have ha1 : a + 1 = a' := by omega
        have ha_sub : a' - 1 + 1 = a' := by omega
        simp only [h2.1, h2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        rw [ha_sub]
        by_cases hlt : 2 ^ (t + 1) < 3 ^ a'
        · simp [hlt]; exact le_of_eq (mul_comm _ _)
        · simp [hlt]; exact mul_nonneg cramerP0_pos.le (hf_nn (a' - 1))
      · have hne1 : ¬ (2 ^ (t + 1) < 3 ^ (a + 1) ∧ a + 1 = a') := fun hh => h2 ⟨by omega, by omega⟩
        simp [h2, hne1]
    linarith only [h0, h1]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib] at hsum
  have hs0 : ∑ a ∈ Finset.range (t + 1), (if a = a' then cramerQ0 * f a' else 0) ≤ cramerQ0 * f a' := by
    by_cases ha : a' ∈ Finset.range (t + 1)
    · rw [Finset.sum_eq_single a' (fun _ _ hne => by simp [hne]) (fun h => absurd ha h), if_pos rfl]
    · rw [Finset.sum_eq_zero (fun a hmem => by simp [show a ≠ a' from fun heq => ha (heq ▸ hmem)])]
      exact mul_nonneg cramerQ0_pos.le (hf_nn a')
  have hs1 : ∑ a ∈ Finset.range (t + 1), (if a' ≠ 0 ∧ a = a' - 1 then cramerP0 * f (a' - 1) else 0) ≤
      cramerP0 * (if a' = 0 then 0 else f (a' - 1)) := by
    by_cases ha0 : a' = 0
    · simp [ha0]
    · simp only [ha0, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      by_cases hm : a' - 1 ∈ Finset.range (t + 1)
      · rw [Finset.sum_eq_single (a' - 1) (fun _ _ hne => by simp [hne]) (fun h => absurd hm h), if_pos rfl]
      · rw [Finset.sum_eq_zero (fun a hmem => by simp [show a ≠ a' - 1 from fun heq => hm (heq ▸ hmem)])]
        exact mul_nonneg cramerP0_pos.le (hf_nn _)
  linarith only [hsum, hs0, hs1]

private lemma tiltedDPTail_le_sum_tiltedDPBlock_mul_binom {L R : ℕ} (hRL : R ≤ L / 3)
    (ξ : ZMod (2 ^ L)) :
    ∀ m a_L : ℕ,
      tiltedDPTail L ξ m a_L ≤
        ∑ a₀ ∈ Finset.range (3 * R + 1),
          tiltedDPBlock L ξ R a₀ * (if a₀ ≤ a_L then cramerBinomW (3 * (L / 3 - R) + m) (a_L - a₀) else 0)
  | 0, a_L => by
      unfold tiltedDPTail
      conv_lhs => rw [show L / 3 = R + (L / 3 - R) by omega, tiltedDPBlock_add_nslice L ξ R (L / 3 - R) a_L]
      rw [Nat.add_zero]
      refine Finset.sum_le_sum fun a₀ _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (tiltedDPBlock_nonneg L ξ R a₀)
      by_cases h : a₀ ≤ a_L
      · simp only [h, ↓reduceIte]; exact tiltedNSliceMat_le_binom L ξ R (L / 3 - R) a₀ a_L h
      · simp only [h, ↓reduceIte]; exact le_of_eq (tiltedNSliceMat_eq_zero_of_lt L ξ R (L / 3 - R) a₀ a_L (by omega))
  | m + 1, a_L => by
      have ih := tiltedDPTail_le_sum_tiltedDPBlock_mul_binom hRL ξ m
      let t := 3 * (L / 3) + m
      unfold tiltedDPTail
      change ∑ a ∈ Finset.range (t + 1), tiltedDPTail L ξ m a * tiltedTailMat t a a_L ≤ _
      have h1 : ∑ a ∈ Finset.range (t + 1), tiltedDPTail L ξ m a * tiltedTailMat t a a_L ≤
          ∑ a ∈ Finset.range (t + 1),
            (∑ a₀ ∈ Finset.range (3 * R + 1),
              tiltedDPBlock L ξ R a₀ *
                (if a₀ ≤ a then cramerBinomW (3 * (L / 3 - R) + m) (a - a₀) else 0)) *
              tiltedTailMat t a a_L :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_right (ih a) (tiltedTailMat_nonneg t a a_L)
      have hswap : ∑ a ∈ Finset.range (t + 1),
            (∑ a₀ ∈ Finset.range (3 * R + 1),
              tiltedDPBlock L ξ R a₀ *
                (if a₀ ≤ a then cramerBinomW (3 * (L / 3 - R) + m) (a - a₀) else 0)) *
              tiltedTailMat t a a_L =
          ∑ a₀ ∈ Finset.range (3 * R + 1),
            tiltedDPBlock L ξ R a₀ *
              ∑ a ∈ Finset.range (t + 1),
                (if a₀ ≤ a then cramerBinomW (3 * (L / 3 - R) + m) (a - a₀) else 0) * tiltedTailMat t a a_L := by
        calc _ = ∑ a ∈ Finset.range (t + 1), ∑ a₀ ∈ Finset.range (3 * R + 1),
                tiltedDPBlock L ξ R a₀ *
                  ((if a₀ ≤ a then cramerBinomW (3 * (L / 3 - R) + m) (a - a₀) else 0) * tiltedTailMat t a a_L) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a₀ _ => by ring
          _ = _ := by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₀ _ => (Finset.mul_sum _ _ _).symm
      have hinner : ∀ a₀ ∈ Finset.range (3 * R + 1),
          ∑ a ∈ Finset.range (t + 1),
            (if a₀ ≤ a then cramerBinomW (3 * (L / 3 - R) + m) (a - a₀) else 0) * tiltedTailMat t a a_L ≤
            if a₀ ≤ a_L then cramerBinomW (3 * (L / 3 - R) + (m + 1)) (a_L - a₀) else 0 := fun a₀ _ => by
        let g : ℕ → ℝ := fun a => if a₀ ≤ a then cramerBinomW (3 * (L / 3 - R) + m) (a - a₀) else 0
        have hg_nn : ∀ a, 0 ≤ g a := fun a => by dsimp [g]; split_ifs <;> [exact cramerBinomW_nonneg _ _; exact le_rfl]
        have hstep := tiltedTailMat_le_cramer_succ t a_L g hg_nn
        refine hstep.trans ?_
        by_cases hle : a₀ ≤ a_L
        · simp only [hle, ↓reduceIte, g]
          rw [show 3 * (L / 3 - R) + (m + 1) = (3 * (L / 3 - R) + m) + 1 by omega, cramerBinomW_succ]
          by_cases haL0 : a_L = 0
          · have ha00 : a₀ = 0 := by omega
            simp [haL0, ha00]
          · simp only [haL0, ↓reduceIte]
            by_cases hsub0 : a_L - a₀ = 0
            · have haeq : a₀ = a_L := by omega
              subst haeq
              simp [show ¬ (a₀ ≤ a₀ - 1) by omega]
            · have ha0_prev : a₀ ≤ a_L - 1 := by omega
              simp [ha0_prev, hsub0, show a_L - 1 - a₀ = (a_L - a₀) - 1 by omega]
        · have hnot1 : ¬ (a₀ ≤ a_L - 1) := by omega
          simp only [hle, ↓reduceIte, g]
          by_cases haL0 : a_L = 0 <;> simp [haL0, hnot1]
      exact h1.trans (hswap ▸ Finset.sum_le_sum fun a₀ ha₀ =>
        mul_le_mul_of_nonneg_left (hinner a₀ ha₀) (tiltedDPBlock_nonneg L ξ R a₀))

private lemma dbsb_geom_damped_sum (L : ℕ) :
    ∑ a_L ∈ (Finset.range (L + 1)).filter (fun a => 2 ^ L < 3 ^ a),
      (cramerQ0 / cramerP0) ^ ((a_L : ℝ) - cramerP0 * (L : ℝ)) ≤ 3 := by
  let ρ : ℝ := cramerQ0 / cramerP0
  have hρ_pos : 0 < ρ := div_pos cramerQ0_pos cramerP0_pos
  have hρ_lt : ρ < 2 / 3 := by
    dsimp [ρ]; rw [div_lt_iff₀ cramerP0_pos]; linarith [cramerP0_bounds.1, cramerQ0_bounds.2]
  have hρ_le1 : ρ ≤ 1 := by linarith
  let a₀ : ℕ := Nat.floor (cramerP0 * (L : ℝ)) + 1
  have ha0_ge : cramerP0 * (L : ℝ) < (a₀ : ℝ) := by
    dsimp [a₀]; push_cast; exact Nat.lt_floor_add_one _
  have hcp_nn : 0 ≤ cramerP0 * (L : ℝ) := mul_nonneg cramerP0_pos.le (Nat.cast_nonneg _)
  have hterm_le : ∀ a_L ∈ (Finset.range (L + 1)).filter (fun a => 2 ^ L < 3 ^ a),
      ρ ^ ((a_L : ℝ) - cramerP0 * (L : ℝ)) ≤ ρ ^ (a_L - a₀) := fun a_L ha => by
    have hpow : 2 ^ L < 3 ^ a_L := (Finset.mem_filter.mp ha).2
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hLp : cramerP0 * (L : ℝ) < (a_L : ℝ) := by
      have hl := Real.log_lt_log (by positivity) (by exact_mod_cast hpow : (2 : ℝ) ^ L < (3 : ℝ) ^ a_L)
      rw [Real.log_pow, Real.log_pow] at hl
      unfold cramerP0; rw [div_mul_eq_mul_div, div_lt_iff₀ hlog3]; linarith
    have ha0_le : a₀ ≤ a_L := by
      dsimp [a₀]; have hf := (Nat.floor_lt hcp_nn).mpr hLp; omega
    have hexp_ge : ((a_L - a₀ : ℕ) : ℝ) ≤ (a_L : ℝ) - cramerP0 * (L : ℝ) := by
      rw [Nat.cast_sub ha0_le]; linarith only [ha0_ge]
    rw [← Real.rpow_natCast ρ (a_L - a₀)]
    exact Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le1 hexp_ge
  have hsub : (Finset.range (L + 1)).filter (fun a => 2 ^ L < 3 ^ a) ⊆
      (Finset.range (L + 1)).image (fun j => a₀ + j) := fun a_L ha => by
    have haL : a_L ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    have hpow : 2 ^ L < 3 ^ a_L := (Finset.mem_filter.mp ha).2
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hLp : cramerP0 * (L : ℝ) < (a_L : ℝ) := by
      have hl := Real.log_lt_log (by positivity) (by exact_mod_cast hpow : (2 : ℝ) ^ L < (3 : ℝ) ^ a_L)
      rw [Real.log_pow, Real.log_pow] at hl
      unfold cramerP0; rw [div_mul_eq_mul_div, div_lt_iff₀ hlog3]; linarith
    have ha0_le : a₀ ≤ a_L := by
      dsimp [a₀]; have hf := (Nat.floor_lt hcp_nn).mpr hLp; omega
    refine Finset.mem_image.mpr ⟨a_L - a₀, Finset.mem_range.mpr (by omega), by omega⟩
  have h1 := Finset.sum_le_sum hterm_le
  have h2 : ∑ a_L ∈ (Finset.range (L + 1)).filter (fun a => 2 ^ L < 3 ^ a), ρ ^ (a_L - a₀) ≤
      ∑ a_L ∈ (Finset.range (L + 1)).image (fun j => a₀ + j), ρ ^ (a_L - a₀) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hρ_pos.le _)
  have h3 : ∑ a_L ∈ (Finset.range (L + 1)).image (fun j => a₀ + j), ρ ^ (a_L - a₀) =
      ∑ j ∈ Finset.range (L + 1), ρ ^ j := by
    rw [Finset.sum_image (fun j₁ _ j₂ _ h => by omega)]
    exact Finset.sum_congr rfl fun j _ => by simp
  have hgeom : ∑ j ∈ Finset.range (L + 1), ρ ^ j ≤ 3 := by
    have hsub1 : (∑ j ∈ Finset.range (L + 1), ρ ^ j) * (1 - ρ) = 1 - ρ ^ (L + 1) :=
      geom_sum_mul_neg ρ (L + 1)
    have hpos_1r : 1 / 3 ≤ 1 - ρ := by linarith
    have hnn_sum : 0 ≤ ∑ j ∈ Finset.range (L + 1), ρ ^ j := Finset.sum_nonneg fun _ _ => pow_nonneg hρ_pos.le _
    nlinarith [pow_nonneg hρ_pos.le (L + 1)]
  exact h1.trans (h2.trans (h3 ▸ hgeom))

/-- **Unconditional `O(1 / √L)` Damped Ballot-Suffix Bound on `swap3TransferDP` (`Track 46A`):** -/
theorem swap3TransferDP_le_damped_sqrt_sliceMass {L : ℕ} (hL : 12 ≤ L)
    (ξ : ZMod (2 ^ L)) :
    swap3TransferDP L ξ ≤
      (96 / Real.sqrt (L : ℝ)) * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) *
        tiltedSliceMass L ξ (L / 6) := by
  let R := L / 6
  have hRL : R ≤ L / 3 := by dsimp [R]; omega
  let N := L - 3 * R
  have hN1 : 1 ≤ N := by dsimp [N, R]; omega
  have h2N : L ≤ 2 * N := by dsimp [N, R]; omega
  have hm_eq : 3 * (L / 3 - R) + (L - 3 * (L / 3)) = N := by dsimp [N, R]; omega
  rw [swap3TransferDP_eq_two_pow_binEntropy_mul_damped (by omega)]
  let S_L := (Finset.range (L + 1)).filter (fun a => 2 ^ L < 3 ^ a)
  let d : ℕ → ℝ := fun a_L => (cramerQ0 / cramerP0) ^ ((a_L : ℝ) - cramerP0 * (L : ℝ))
  have hd_nn : ∀ a_L, 0 ≤ d a_L := fun a_L => Real.rpow_nonneg (div_pos cramerQ0_pos cramerP0_pos).le _
  have hsum_dp : ∑ a_L ∈ S_L, d a_L * tiltedDPTail L ξ (L - 3 * (L / 3)) a_L ≤
      ∑ a₀ ∈ Finset.range (3 * R + 1), tiltedDPBlock L ξ R a₀ *
        ∑ a_L ∈ S_L, d a_L * cramerBinomW N (a_L - a₀) := by
    calc ∑ a_L ∈ S_L, d a_L * tiltedDPTail L ξ (L - 3 * (L / 3)) a_L
        ≤ ∑ a_L ∈ S_L, d a_L * ∑ a₀ ∈ Finset.range (3 * R + 1),
            tiltedDPBlock L ξ R a₀ * (if a₀ ≤ a_L then cramerBinomW N (a_L - a₀) else 0) := by
          refine Finset.sum_le_sum fun a_L _ => mul_le_mul_of_nonneg_left ?_ (hd_nn a_L)
          simpa [hm_eq] using tiltedDPTail_le_sum_tiltedDPBlock_mul_binom hRL ξ (L - 3 * (L / 3)) a_L
      _ = ∑ a_L ∈ S_L, ∑ a₀ ∈ Finset.range (3 * R + 1),
            tiltedDPBlock L ξ R a₀ * (d a_L * if a₀ ≤ a_L then cramerBinomW N (a_L - a₀) else 0) := by
          refine Finset.sum_congr rfl fun a_L _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₀ _ => by ring
      _ = ∑ a₀ ∈ Finset.range (3 * R + 1), tiltedDPBlock L ξ R a₀ *
            ∑ a_L ∈ S_L, (d a_L * if a₀ ≤ a_L then cramerBinomW N (a_L - a₀) else 0) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₀ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ a₀ ∈ Finset.range (3 * R + 1), tiltedDPBlock L ξ R a₀ *
            ∑ a_L ∈ S_L, d a_L * cramerBinomW N (a_L - a₀) := by
          refine Finset.sum_le_sum fun a₀ _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a_L _ => ?_)
            (tiltedDPBlock_nonneg L ξ R a₀)
          by_cases h : a₀ ≤ a_L
          · simp [h]
          · simp only [h, ↓reduceIte, mul_zero]; exact mul_nonneg (hd_nn a_L) (cramerBinomW_nonneg _ _)
  have hinner_le : ∀ a₀ : ℕ, ∑ a_L ∈ S_L, d a_L * cramerBinomW N (a_L - a₀) ≤ 96 / Real.sqrt (L : ℝ) := fun a₀ => by
    have hbinom_bd : ∀ a_L ∈ S_L, d a_L * cramerBinomW N (a_L - a₀) ≤ d a_L * (16 / Real.sqrt (N : ℝ)) :=
      fun a_L _ => mul_le_mul_of_nonneg_left (cramer_binom_peak_le_sixteen_div_sqrt hN1) (hd_nn a_L)
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hsqrt_rel : Real.sqrt (L : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have hsq_2 : Real.sqrt (L : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast h2N)
      have h2_le4 : Real.sqrt (2 * (N : ℝ)) ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      have h4N : Real.sqrt (4 * (N : ℝ)) = 2 * Real.sqrt (N : ℝ) := by
        rw [show (4 : ℝ) * (N : ℝ) = 2 ^ 2 * (N : ℝ) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      linarith only [hsq_2, h2_le4, h4N]
    have h16N : 16 / Real.sqrt (N : ℝ) ≤ 32 / Real.sqrt (L : ℝ) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hN_pos) (Real.sqrt_pos.mpr hL_pos)]; linarith only [hsqrt_rel]
    have hgeom := dbsb_geom_damped_sum L
    calc ∑ a_L ∈ S_L, d a_L * cramerBinomW N (a_L - a₀)
        ≤ ∑ a_L ∈ S_L, d a_L * (16 / Real.sqrt (N : ℝ)) := Finset.sum_le_sum hbinom_bd
      _ = (∑ a_L ∈ S_L, d a_L) * (16 / Real.sqrt (N : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ 3 * (32 / Real.sqrt (L : ℝ)) := mul_le_mul hgeom h16N (by positivity) (by norm_num)
      _ = 96 / Real.sqrt (L : ℝ) := by ring
  have h2H_nn : 0 ≤ (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by positivity
  calc (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * ∑ a_L ∈ S_L, d a_L * tiltedDPTail L ξ (L - 3 * (L / 3)) a_L
      ≤ (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) *
          ∑ a₀ ∈ Finset.range (3 * R + 1), tiltedDPBlock L ξ R a₀ * (96 / Real.sqrt (L : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (hsum_dp.trans (Finset.sum_le_sum fun a₀ _ => ?_)) h2H_nn
        exact mul_le_mul_of_nonneg_left (hinner_le a₀) (tiltedDPBlock_nonneg L ξ R a₀)
    _ = (96 / Real.sqrt (L : ℝ)) * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * tiltedSliceMass L ξ R := by
        rw [← Finset.sum_mul]; unfold tiltedSliceMass; ring

/-- **Unconditional Linear-Factor Damped `swap3Avg` Bound (`Track 46A`):**
Saves a full `√L` factor over Campaign 45 (`L` instead of `L^(3/2)`). -/
theorem swap3Avg_le_linear_mul_tiltedSliceMass :
    ∃ C_lin : ℝ, 0 < C_lin ∧ ∀ {L : ℕ}, 64 ≤ L → ∀ ξ : ZMod (2 ^ L),
      swap3Avg L ξ ≤ C_lin * (L : ℝ) * tiltedSliceMass L ξ (L / 6) := by
  obtain ⟨c₀, hc₀_pos, hspitz⟩ := spitzer_ballot_k_inv_three_halves_lower_bound
  refine ⟨96 / c₀, div_pos (by norm_num) hc₀_pos, fun {L} hL ξ => ?_⟩
  have hdp := swap3TransferDP_le_damped_sqrt_sliceMass (by omega : 12 ≤ L) ξ
  have hsp := hspitz L (by omega)
  have h2H_pos : 0 < (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by positivity
  have hB_pos : 0 < ((SwapHypercubeCore.ballotWords L).card : ℝ) := lt_of_lt_of_le (by positivity) hsp
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hsq_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hLr_pos
  have hlow_inv : (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ ≤
      ((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ))) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hB_pos (by positivity)]
    rw [div_le_iff₀ (mul_pos hLr_pos hsq_pos)] at hsp
    linarith only [hsp]
  calc swap3Avg L ξ = swap3TransferDP L ξ * (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ := by
        rw [swap3Avg_eq_transfer_dp, div_eq_mul_inv]
    _ ≤ ((96 / Real.sqrt (L : ℝ)) * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * tiltedSliceMass L ξ (L / 6)) *
          (((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)))) :=
        mul_le_mul hdp hlow_inv (inv_nonneg.mpr hB_pos.le) (mul_nonneg (by positivity) (tiltedSliceMass_nonneg L ξ (L / 6)))
    _ = (96 / c₀) * (L : ℝ) * tiltedSliceMass L ξ (L / 6) := by
        field_simp [hc₀_pos.ne', h2H_pos.ne', hsq_pos.ne']

end CollatzAnalytic.DampedBallotSuffixBridge1Base

-- APAF Bioinformatics | DampedBallotSuffixBridge1Base.lean | Approved | 2026-12-13
