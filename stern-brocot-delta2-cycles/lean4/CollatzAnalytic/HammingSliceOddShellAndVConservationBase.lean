/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase
import CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
import CollatzAnalytic.BlockPrefixRigidityAndCosetAMGMBase
import CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase

/-!
# Odd-Conductor Source, Hamming Odd-Shell `choose B m`, & `V_B` Conservation (`#593` Base 1b)

Helper module splitting out:
1. Exact odd-conductor cross-correlation source formula `dirichletEnergyE_odd_source`.
2. Exact Hamming-slice odd-shell `L^2` sum `hammingSliceMu_odd_shell_l2_sum_eq` via `#592`'s
   `wordC_mod_two_pow_pred_injective_of_onesTotal_eq`.
3. Binomial-weighted generating energy `weightedHammingV`, exact twin conservation
   `weightedHammingV_twin_conservation`, unit odd-shell mean `weightedHammingV_odd_shell_avg_eq_one`,
   and elementary Binomial saddle inequality `weighted_choose_sq_le_sqrt_sum_pow`.
-/

namespace CollatzAnalytic.HammingSliceOddShellAndVConservationBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BlockPrefixRigidityAndCosetAMGMBase
open CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase

/-! ## 1. Odd-Conductor Cross-Correlation Source Formula -/

/-- Odd-conductor source cross-correlation term for `dirichletEnergyE p (L + 2) L u` (`Odd u`). -/
def crossSourceTerm (p : ℝ) (L m : ℕ) : ℝ :=
  4 * p * (1 - p) *
    (addCharB (L + 2) (((3 : ZMod (2 ^ (L + 2)))⁻¹ * (3 : ZMod (2 ^ (L + 2))) ^ m)) *
      muTwoAdic p (L + 1) ((3 : ZMod (2 ^ (L + 1))) ^ m) *
      starRingEnd ℂ (muTwoAdic p (L + 1)
        ((3 : ZMod (2 ^ (L + 1)))⁻¹ * (3 : ZMod (2 ^ (L + 1))) ^ m))).re

theorem dirichletEnergyE_odd_source (p : ℝ) (L u : ℕ) (hL : 2 ≤ L) (hu : Odd u) :
    dirichletEnergyE p (L + 2) L u =
      ∑ m ∈ Finset.range (2 ^ (L - 1)), (crossSourceTerm p L m : ℂ) * e2Pow L (u * m) := by
  unfold dirichletEnergyE
  have hexp : L + 2 - 2 = L := by omega
  have hpow : 2 ^ (L + 2 - 2) = 2 * 2 ^ (L - 1) := by
    have : L = (L - 1) + 1 := by omega
    conv_lhs => rw [hexp, this, pow_succ']
  have hrange : Finset.range (2 ^ (L + 2 - 2)) = Finset.range (2 * 2 ^ (L - 1)) :=
    congrArg Finset.range hpow
  rw [hrange, range_split_half_c]
  have hL1 : 3 ≤ L + 1 := by omega
  refine Finset.sum_congr rfl fun m _ => ?_
  have he_half : e2Pow L (u * (m + 2 ^ (L - 1))) = -e2Pow L (u * m) := by
    have hmul : u * (m + 2 ^ (L - 1)) = u * m + u * 2 ^ (L - 1) := by ring
    rw [hmul, e2Pow_add]
    have he1 : e2Pow L (u * 2 ^ (L - 1)) = -1 := by
      have hdiv : u * 2 ^ (L - 1) = (u / 2) * 2 ^ L + 2 ^ (L - 1) := by
        have hu2 : 2 * (u / 2) + 1 = u := by have := Nat.odd_iff.mp hu; omega
        have hp : 2 ^ L = 2 * 2 ^ (L - 1) := by
          have : L = (L - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        calc u * 2 ^ (L - 1) = (2 * (u / 2) + 1) * 2 ^ (L - 1) := by rw [hu2]
          _ = (u / 2) * (2 * 2 ^ (L - 1)) + 2 ^ (L - 1) := by ring
          _ = (u / 2) * 2 ^ L + 2 ^ (L - 1) := by rw [hp]
      rw [hdiv, e2Pow_mul_two_pow_add]
      have hhalf : ((2 ^ (L - 1) : ℕ) : ℂ) / ((2 ^ L : ℕ) : ℂ) = 1 / 2 := by
        have hp : ((2 ^ L : ℕ) : ℂ) = 2 * ((2 ^ (L - 1) : ℕ) : ℂ) := by
          have hnat : 2 ^ L = 2 * 2 ^ (L - 1) := by
            have : L = (L - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          exact_mod_cast hnat
        have hnz : ((2 ^ (L - 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        rw [hp]; field_simp [hnz]
      unfold e2Pow
      rw [hhalf]
      have harg : (2 : ℂ) * Real.pi * Complex.I * (1 / 2) = Real.pi * Complex.I := by ring
      rw [harg, Complex.exp_pi_mul_I]
    rw [he1, mul_neg_one]
  have hpow_half : (3 : ZMod (2 ^ (L + 2))) ^ (m + 2 ^ (L - 1)) =
      (3 : ZMod (2 ^ (L + 2))) ^ m + ((2 ^ (L + 1) : ℕ) : ZMod (2 ^ (L + 2))) := by
    have hpre : (L + 1) - 2 = L - 1 := by omega
    rw [pow_add (3 : ZMod (2 ^ (L + 2))) m (2 ^ (L - 1)), ← hpre,
      three_pow_two_pow_pred_eq_add_half_zmod (L + 1) hL1, mul_add, mul_one]
    have hunit' : IsUnit ((3 : ZMod (2 ^ (L + 2))) ^ m) :=
      IsUnit.pow m ⟨⟨3, (3 : ZMod (2 ^ (L + 2)))⁻¹, three_mul_inv_zmod _,
        by rw [mul_comm]; exact three_mul_inv_zmod _⟩, rfl⟩
    rw [mul_comm ((3 : ZMod (2 ^ (L + 2))) ^ m) _, odd_mul_half_zmod (L + 1) _ hunit']
  set A : ℂ := ((1 - p : ℝ) : ℂ) *
      muTwoAdic p (L + 1) ((3 : ZMod (2 ^ (L + 1))) ^ m)
  set C : ℂ := ((p : ℝ) : ℂ) *
      addCharB (L + 2) (-((3 : ZMod (2 ^ (L + 2)))⁻¹ * (3 : ZMod (2 ^ (L + 2))) ^ m)) *
      muTwoAdic p (L + 1) ((3 : ZMod (2 ^ (L + 1)))⁻¹ * (3 : ZMod (2 ^ (L + 1))) ^ m)
  have h1 : muTwoAdic p (L + 2) ((3 : ZMod (2 ^ (L + 2))) ^ m) = A + C := by
    rw [muTwoAdic_succ]
    have hc1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (L + 1))) (ZMod (2 ^ (L + 1)))
        ((3 : ZMod (2 ^ (L + 2))) ^ m) = (3 : ZMod (2 ^ (L + 1))) ^ m := castHom_three_pow _ _
    have hc2 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (L + 1))) (ZMod (2 ^ (L + 1)))
        ((3 : ZMod (2 ^ (L + 2)))⁻¹ * (3 : ZMod (2 ^ (L + 2))) ^ m) =
        (3 : ZMod (2 ^ (L + 1)))⁻¹ * (3 : ZMod (2 ^ (L + 1))) ^ m := by
      rw [map_mul, castHom_three_inv, castHom_three_pow]
    rw [hc1, hc2]
  have h2 : muTwoAdic p (L + 2) ((3 : ZMod (2 ^ (L + 2))) ^ (m + 2 ^ (L - 1))) = A - C := by
    rw [hpow_half, muTwoAdic_succ]
    have hcast_half := castHom_two_pow_self (L + 1)
    have hc1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (L + 1))) (ZMod (2 ^ (L + 1)))
        ((3 : ZMod (2 ^ (L + 2))) ^ m + ((2 ^ (L + 1) : ℕ) : ZMod (2 ^ (L + 2)))) =
        (3 : ZMod (2 ^ (L + 1))) ^ m := by
      rw [map_add, hcast_half, add_zero, castHom_three_pow]
    have hc2 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (L + 1))) (ZMod (2 ^ (L + 1)))
        ((3 : ZMod (2 ^ (L + 2)))⁻¹ * ((3 : ZMod (2 ^ (L + 2))) ^ m +
          ((2 ^ (L + 1) : ℕ) : ZMod (2 ^ (L + 2))))) =
        (3 : ZMod (2 ^ (L + 1)))⁻¹ * (3 : ZMod (2 ^ (L + 1))) ^ m := by
      rw [map_mul, map_add, hcast_half, add_zero, ← map_mul, map_mul, castHom_three_inv,
        castHom_three_pow]
    have hneg_ph : addCharB (L + 2) (-((3 : ZMod (2 ^ (L + 2)))⁻¹ *
        ((3 : ZMod (2 ^ (L + 2))) ^ m + ((2 ^ (L + 1) : ℕ) : ZMod (2 ^ (L + 2)))))) =
        -addCharB (L + 2) (-((3 : ZMod (2 ^ (L + 2)))⁻¹ * (3 : ZMod (2 ^ (L + 2))) ^ m)) := by
      have harg : -((3 : ZMod (2 ^ (L + 2)))⁻¹ * ((3 : ZMod (2 ^ (L + 2))) ^ m +
          ((2 ^ (L + 1) : ℕ) : ZMod (2 ^ (L + 2))))) =
          -((3 : ZMod (2 ^ (L + 2)))⁻¹ * (3 : ZMod (2 ^ (L + 2))) ^ m) +
            (-(((2 ^ (L + 1) : ℕ) : ZMod (2 ^ (L + 2))) * (3 : ZMod (2 ^ (L + 2)))⁻¹)) := by ring
      rw [harg, odd_mul_half_zmod (L + 1) _ (inv_three_isUnit_two_pow (L + 2)), neg_half_zmod_eq,
        addCharB_add_half]
    rw [hc1, hc2, hneg_ph]
    dsimp [A, C]; ring
  have hdiff_sq : ‖A + C‖ ^ 2 - ‖A - C‖ ^ 2 = 4 * (A * starRingEnd ℂ C).re := by
    have hn : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hn (A + C), hn (A - C)]
    simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hcross_eq : 4 * (A * starRingEnd ℂ C).re = crossSourceTerm p L m := by
    unfold crossSourceTerm
    have hconj_ph : starRingEnd ℂ (addCharB (L + 2)
        (-((3 : ZMod (2 ^ (L + 2)))⁻¹ * (3 : ZMod (2 ^ (L + 2))) ^ m))) =
        addCharB (L + 2) ((3 : ZMod (2 ^ (L + 2)))⁻¹ * (3 : ZMod (2 ^ (L + 2))) ^ m) := by
      rw [← addCharB_neg_zmod, neg_neg]
    dsimp [A, C]
    rw [map_mul, map_mul, Complex.conj_ofReal, hconj_ph]
    have hmul_c : ((1 - p : ℝ) : ℂ) * muTwoAdic p (L + 1) ((3 : ZMod (2 ^ (L + 1))) ^ m) *
        (((p : ℝ) : ℂ) * addCharB (L + 2) ((3 : ZMod (2 ^ (L + 2)))⁻¹ * (3 : ZMod (2 ^ (L + 2))) ^ m) *
          starRingEnd ℂ (muTwoAdic p (L + 1) ((3 : ZMod (2 ^ (L + 1)))⁻¹ * (3 : ZMod (2 ^ (L + 1))) ^ m))) =
        ((p * (1 - p) : ℝ) : ℂ) * (addCharB (L + 2) ((3 : ZMod (2 ^ (L + 2)))⁻¹ * (3 : ZMod (2 ^ (L + 2))) ^ m) *
          muTwoAdic p (L + 1) ((3 : ZMod (2 ^ (L + 1))) ^ m) *
          starRingEnd ℂ (muTwoAdic p (L + 1) ((3 : ZMod (2 ^ (L + 1)))⁻¹ * (3 : ZMod (2 ^ (L + 1))) ^ m))) := by
      push_cast; ring
    rw [hmul_c, Complex.re_ofReal_mul]
    ring
  rw [he_half, h1, h2]
  have hreal : (‖A + C‖ ^ 2 : ℂ) * e2Pow L (u * m) + (‖A - C‖ ^ 2 : ℂ) * (-e2Pow L (u * m)) =
      ((‖A + C‖ ^ 2 - ‖A - C‖ ^ 2 : ℝ) : ℂ) * e2Pow L (u * m) := by
    push_cast; ring
  rw [hreal, hdiff_sq, hcross_eq]

/-! ## 2. Exact Hamming-Slice Odd-Shell `choose B m` & `V_B` Conservation -/

lemma card_finOnes_eq (B m : ℕ) :
    (Finset.univ.filter (fun w : Fin B → Bool => finOnes B w = m)).card = B.choose m := by
  have hfin : ∀ w : Fin B → Bool, finOnes B w =
      (Finset.univ.filter (fun i : Fin B => w i = true)).card := fun w => by
    unfold finOnes onesTotal
    refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)⟩)
      (fun i hi => ?_) (fun i₁ _ i₂ _ h => by simpa using congrArg Fin.val h) (fun i hi => ?_)
    · rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, by simpa [extWord, Finset.mem_range.mp hi.1] using hi.2⟩
    · rw [Finset.mem_filter] at hi
      exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2,
        by simpa [extWord, i.2] using hi.2⟩, rfl⟩
  simp_rw [hfin]
  have heqv : (Finset.univ.filter (fun w : Fin B → Bool =>
      (Finset.univ.filter (fun i : Fin B => w i = true)).card = m)).card =
      ((Finset.univ : Finset (Fin B)).powersetCard m).card := by
    refine Finset.card_bij (fun w _ => Finset.univ.filter (fun i : Fin B => w i = true))
      (fun w hw => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩)
      (fun w₁ _ w₂ _ heq => ?_) (fun s hs => ?_)
    · funext i
      by_cases h1 : w₁ i = true
      · have hi : i ∈ Finset.univ.filter (fun j => w₂ j = true) := by
          rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        rw [h1, (Finset.mem_filter.mp hi).2]
      · have h1f : w₁ i = false := Bool.eq_false_iff.mpr h1
        have hi : i ∉ Finset.univ.filter (fun j => w₂ j = true) := by
          rw [← heq]; simp [h1f]
        have h2f : w₂ i = false := Bool.eq_false_iff.mpr (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        rw [h1f, h2f]
    · refine ⟨fun i => decide (i ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have : Finset.univ.filter (fun i => decide (i ∈ s) = true) = s := by ext i; simp
        rw [this]; exact (Finset.mem_powersetCard.mp hs).2
      · ext i; simp
  rw [heqv, Finset.card_powersetCard, Finset.card_fin]

private lemma zPreimage_cast_injOn_finOnes (B M m : ℕ) (hMB : M ≤ B) (hM : B - 1 ≤ M) (hB : 1 ≤ B) :
    Set.InjOn (fun w : Fin B → Bool =>
      ZMod.castHom (pow_dvd_pow 2 hMB) (ZMod (2 ^ M)) (zPreimage B w))
      (Finset.univ.filter (fun w : Fin B → Bool => finOnes B w = m)) := by
  intro w₁ hw₁ w₂ hw₂ heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
  have hm₁ : finOnes B w₁ = m := hw₁
  have hm₂ : finOnes B w₂ = m := hw₂
  have hcast3 : ∀ w : Fin B → Bool, finOnes B w = m →
      ((3 : ZMod (2 ^ M)) ^ m) *
        ZMod.castHom (pow_dvd_pow 2 hMB) (ZMod (2 ^ M)) (zPreimage B w) =
      -((finWordC B w : ℕ) : ZMod (2 ^ M)) := fun w hw => by
    have h1 := congrArg (ZMod.castHom (pow_dvd_pow 2 hMB) (ZMod (2 ^ M))) (three_pow_mul_zPreimage B w)
    rw [hw] at h1
    simpa [map_mul, map_pow, map_neg, map_natCast, map_ofNat] using h1
  have hmul : ((3 : ZMod (2 ^ M)) ^ m) *
      ZMod.castHom (pow_dvd_pow 2 hMB) (ZMod (2 ^ M)) (zPreimage B w₁) =
      ((3 : ZMod (2 ^ M)) ^ m) *
      ZMod.castHom (pow_dvd_pow 2 hMB) (ZMod (2 ^ M)) (zPreimage B w₂) :=
    congrArg (fun x => ((3 : ZMod (2 ^ M)) ^ m) * x) heq
  rw [hcast3 w₁ hm₁, hcast3 w₂ hm₂] at hmul
  have hwc_eq : ((finWordC B w₁ : ℕ) : ZMod (2 ^ M)) = ((finWordC B w₂ : ℕ) : ZMod (2 ^ M)) :=
    neg_inj.mp hmul
  have hmod_M : finWordC B w₁ % 2 ^ M = finWordC B w₂ % 2 ^ M := by
    have hv := congrArg ZMod.val hwc_eq; simpa [ZMod.val_natCast] using hv
  have hdvd : 2 ^ (B - 1) ∣ 2 ^ M := pow_dvd_pow 2 hM
  have hmod_eq : wordC B (extWord B w₁) % 2 ^ (B - 1) = wordC B (extWord B w₂) % 2 ^ (B - 1) := by
    calc wordC B (extWord B w₁) % 2 ^ (B - 1)
        = (finWordC B w₁ % 2 ^ M) % 2 ^ (B - 1) := (Nat.mod_mod_of_dvd _ hdvd).symm
      _ = (finWordC B w₂ % 2 ^ M) % 2 ^ (B - 1) := by rw [hmod_M]
      _ = wordC B (extWord B w₂) % 2 ^ (B - 1) := Nat.mod_mod_of_dvd _ hdvd
  have hones_eq : onesTotal B (extWord B w₁) = onesTotal B (extWord B w₂) := by
    simpa [finOnes] using hm₁.trans hm₂.symm
  have hall := wordC_mod_two_pow_pred_injective_of_onesTotal_eq hB
    (extWord B w₁) (extWord B w₂) hones_eq hmod_eq
  funext i; have hi := hall i.1 i.2; simpa [extWord, i.2] using hi

private lemma sum_norm_addCharB_slice_eq (B M m : ℕ) (hMB : M ≤ B)
    (hinj : Set.InjOn (fun w : Fin B → Bool =>
      ZMod.castHom (pow_dvd_pow 2 hMB) (ZMod (2 ^ M)) (zPreimage B w))
      (Finset.univ.filter (fun w : Fin B → Bool => finOnes B w = m))) :
    (∑ r ∈ Finset.range (2 ^ M),
      ‖∑ w : Fin B → Bool, if finOnes B w = m then
        addCharB M (ZMod.castHom (pow_dvd_pow 2 hMB) (ZMod (2 ^ M)) ((r : ZMod (2 ^ M)).val * zPreimage B w))
      else 0‖ ^ 2) =
      (2 ^ M : ℝ) * (B.choose m : ℝ) := by
  let W : Finset (Fin B → Bool) := Finset.univ.filter (fun w => finOnes B w = m)
  let phi : (Fin B → Bool) → ZMod (2 ^ M) := fun w =>
    ZMod.castHom (pow_dvd_pow 2 hMB) (ZMod (2 ^ M)) (zPreimage B w)
  have hinner : ∀ r ∈ Finset.range (2 ^ M),
      (∑ w : Fin B → Bool, if finOnes B w = m then
        addCharB M (ZMod.castHom (pow_dvd_pow 2 hMB) (ZMod (2 ^ M)) ((r : ZMod (2 ^ M)).val * zPreimage B w))
      else 0) = ∑ w ∈ W, e2Pow M (r * (phi w).val) := fun r hr => by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · have hrval : (r : ZMod (2 ^ M)).val = r := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
      have harg : ZMod.castHom (pow_dvd_pow 2 hMB) (ZMod (2 ^ M)) (r * zPreimage B w) =
          ((r * (phi w).val : ℕ) : ZMod (2 ^ M)) := by
        rw [map_mul, map_natCast]; push_cast; rw [ZMod.natCast_zmod_val]
      rw [hrval, harg, addCharB_natCast]
    · rfl
  have hcomplex : ((∑ r ∈ Finset.range (2 ^ M),
      ‖∑ w ∈ W, e2Pow M (r * (phi w).val)‖ ^ 2 : ℝ) : ℂ) =
      ((2 ^ M : ℝ) * (B.choose m : ℝ) : ℂ) := by
    have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    simp_rw [Complex.ofReal_sum, hsq]
    have hexp : ∀ r : ℕ, (∑ w ∈ W, e2Pow M (r * (phi w).val)) *
        starRingEnd ℂ (∑ v ∈ W, e2Pow M (r * (phi v).val)) =
        ∑ w ∈ W, ∑ v ∈ W,
          e2Pow M (r * ((phi w).val + (2 ^ M - (phi v).val % 2 ^ M) % 2 ^ M)) := fun r => by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [star_e2Pow, ← e2Pow_add]
      apply e2Pow_congr
      have hv_lt : (phi v).val % 2 ^ M < 2 ^ M := Nat.mod_lt _ (by positivity)
      have hrv_lt : (r * (phi v).val) % 2 ^ M < 2 ^ M := Nat.mod_lt _ (by positivity)
      have hc : (((r * (phi w).val + (2 ^ M - (r * (phi v).val) % 2 ^ M) % 2 ^ M : ℕ) : ZMod (2 ^ M))) =
          ((r * ((phi w).val + (2 ^ M - (phi v).val % 2 ^ M) % 2 ^ M) : ℕ) : ZMod (2 ^ M)) := by
        refine add_right_cancel (b := ((r * (phi v).val : ℕ) : ZMod (2 ^ M))) ?_
        have hzero1 : (((2 ^ M - (r * (phi v).val) % 2 ^ M) % 2 ^ M + r * (phi v).val : ℕ) : ZMod (2 ^ M)) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]
          by_cases h0 : (r * (phi v).val) % 2 ^ M = 0
          · simp [h0, Nat.dvd_of_mod_eq_zero]
          · have hs : 2 ^ M - (r * (phi v).val) % 2 ^ M < 2 ^ M := by omega
            rw [Nat.mod_eq_of_lt hs]
            refine ⟨1 + (r * (phi v).val) / 2 ^ M, ?_⟩
            have h1 : 2 ^ M - (r * (phi v).val) % 2 ^ M + r * (phi v).val =
                2 ^ M + 2 ^ M * ((r * (phi v).val) / 2 ^ M) := by
              have hd := Nat.div_add_mod (r * (phi v).val) (2 ^ M)
              omega
            rw [h1]; ring
        have hzero2 : (((2 ^ M - (phi v).val % 2 ^ M) % 2 ^ M + (phi v).val : ℕ) : ZMod (2 ^ M)) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]
          by_cases h0 : (phi v).val % 2 ^ M = 0
          · simp [h0, Nat.dvd_of_mod_eq_zero]
          · have hs : 2 ^ M - (phi v).val % 2 ^ M < 2 ^ M := by omega
            rw [Nat.mod_eq_of_lt hs]
            refine ⟨1 + (phi v).val / 2 ^ M, ?_⟩
            have h1 : 2 ^ M - (phi v).val % 2 ^ M + (phi v).val =
                2 ^ M + 2 ^ M * ((phi v).val / 2 ^ M) := by
              have hd := Nat.div_add_mod (phi v).val (2 ^ M)
              omega
            rw [h1]; ring
        push_cast at hzero1 hzero2 ⊢
        calc ((r : ZMod (2 ^ M)) * ((phi w).val : ZMod _) +
              (((2 ^ M - (r * (phi v).val) % 2 ^ M) % 2 ^ M : ℕ) : ZMod _)) +
              (r : ZMod _) * ((phi v).val : ZMod _)
            = (r : ZMod _) * ((phi w).val : ZMod _) +
                ((((2 ^ M - (r * (phi v).val) % 2 ^ M) % 2 ^ M : ℕ) : ZMod _) +
                  (r : ZMod _) * ((phi v).val : ZMod _)) := by ring
          _ = (r : ZMod _) * ((phi w).val : ZMod _) := by rw [hzero1, add_zero]
          _ = (r : ZMod _) * ((phi w).val : ZMod _) + (r : ZMod _) *
                ((((2 ^ M - (phi v).val % 2 ^ M) % 2 ^ M : ℕ) : ZMod _) + ((phi v).val : ZMod _)) := by
              rw [hzero2, mul_zero, add_zero]
          _ = (r : ZMod _) * (((phi w).val : ZMod _) +
                (((2 ^ M - (phi v).val % 2 ^ M) % 2 ^ M : ℕ) : ZMod _)) +
                (r : ZMod _) * ((phi v).val : ZMod _) := by ring
      have hv := congrArg ZMod.val hc
      rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : (∑ w ∈ W, ∑ r ∈ Finset.range (2 ^ M), ∑ v ∈ W,
        e2Pow M (r * ((phi w).val + (2 ^ M - (phi v).val % 2 ^ M) % 2 ^ M))) =
        ∑ w ∈ W, ∑ v ∈ W, ∑ r ∈ Finset.range (2 ^ M),
          e2Pow M (((phi w).val + (2 ^ M - (phi v).val % 2 ^ M) % 2 ^ M) * r) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun r _ => by rw [mul_comm]
    rw [hswap]
    have hdiag : ∀ w ∈ W, (∑ v ∈ W, ∑ r ∈ Finset.range (2 ^ M),
        e2Pow M (((phi w).val + (2 ^ M - (phi v).val % 2 ^ M) % 2 ^ M) * r)) =
        ((2 ^ M : ℕ) : ℂ) := fun w hw => by
      have hterm : ∀ v ∈ W, (∑ r ∈ Finset.range (2 ^ M),
          e2Pow M (((phi w).val + (2 ^ M - (phi v).val % 2 ^ M) % 2 ^ M) * r)) =
          if v = w then ((2 ^ M : ℕ) : ℂ) else 0 := fun v hv => by
        rw [sum_range_e2Pow_eq_ite]
        have hiff : ((phi w).val + (2 ^ M - (phi v).val % 2 ^ M) % 2 ^ M) % 2 ^ M = 0 ↔ v = w := by
          have hv_lt : (phi v).val < 2 ^ M := ZMod.val_lt _
          have hw_lt : (phi w).val < 2 ^ M := ZMod.val_lt _
          rw [Nat.mod_eq_of_lt hv_lt]
          constructor
          · intro hz
            have h0 : (phi w).val = (phi v).val := by
              by_cases hv0 : (phi v).val = 0
              · rw [hv0, Nat.sub_zero, Nat.mod_self, add_zero, Nat.mod_eq_of_lt hw_lt] at hz; omega
              · have hs : 2 ^ M - (phi v).val < 2 ^ M := by omega
                rw [Nat.mod_eq_of_lt hs] at hz
                have hd := Nat.dvd_of_mod_eq_zero hz
                rcases hd with ⟨q, hq⟩
                have hq1 : q = 1 := by
                  by_contra hne
                  rcases (by omega : q = 0 ∨ 2 ≤ q) with rfl | hq2
                  · rw [mul_zero] at hq; omega
                  · have hle : 2 * 2 ^ M ≤ 2 ^ M * q := by
                      rw [Nat.mul_comm 2 (2 ^ M)]
                      exact Nat.mul_le_mul_left _ hq2
                    omega
                rw [hq1, mul_one] at hq
                omega
            have hphi : phi w = phi v := by
              rw [← ZMod.natCast_zmod_val (phi w), ← ZMod.natCast_zmod_val (phi v), h0]
            exact (hinj (Finset.mem_coe.mpr hw) (Finset.mem_coe.mpr hv) hphi).symm
          · intro heq; subst heq
            by_cases hv0 : (phi v).val = 0
            · simp [hv0]
            · have hs : 2 ^ M - (phi v).val < 2 ^ M := by omega
              rw [Nat.mod_eq_of_lt hs, Nat.add_sub_cancel' hv_lt.le, Nat.mod_self]
        simp only [hiff]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hw]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul, card_finOnes_eq]
    push_cast; ring
  have hreal : (∑ r ∈ Finset.range (2 ^ M),
      ‖∑ w : Fin B → Bool, if finOnes B w = m then
        addCharB M (ZMod.castHom (pow_dvd_pow 2 hMB) (ZMod (2 ^ M)) ((r : ZMod (2 ^ M)).val * zPreimage B w))
      else 0‖ ^ 2) =
      ∑ r ∈ Finset.range (2 ^ M), ‖∑ w ∈ W, e2Pow M (r * (phi w).val)‖ ^ 2 :=
    Finset.sum_congr rfl fun r hr => by rw [hinner r hr]
  rw [hreal]
  exact Complex.ofReal_injective (by
    simpa [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow] using hcomplex)

/-- **Exact Closed-Form Hamming-Slice Odd-Shell `L^2` Sum:** For all `B ≥ 1` and `m`,
`∑_{u < 2^(B-1)} ‖hammingSliceMu B m (2*u + 1)‖^2 = 2^(B - 1) * B.choose m`. -/
theorem hammingSliceMu_odd_shell_l2_sum_eq (B m : ℕ) (hB : 1 ≤ B) :
    (∑ u ∈ Finset.range (2 ^ (B - 1)),
        ‖hammingSliceMu B m ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 2) =
      (2 ^ (B - 1) : ℝ) * (B.choose m : ℝ) := by
  have hsplit : (∑ r ∈ Finset.range (2 ^ B),
      ‖hammingSliceMu B m (r : ZMod (2 ^ B))‖ ^ 2) =
      (∑ u ∈ Finset.range (2 ^ (B - 1)), ‖hammingSliceMu B m ((2 * u : ℕ) : ZMod (2 ^ B))‖ ^ 2) +
        ∑ u ∈ Finset.range (2 ^ (B - 1)), ‖hammingSliceMu B m ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 2 := by
    have hmul : ∀ k (g : ℕ → ℝ), (∑ r ∈ Finset.range (2 * k), g r) =
        (∑ u ∈ Finset.range k, g (2 * u)) + ∑ u ∈ Finset.range k, g (2 * u + 1) := fun k g => by
      induction k with
      | zero => simp
      | succ k' ih =>
          rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
          ring
    have h2B : 2 ^ B = 2 * 2 ^ (B - 1) := by
      have : B = (B - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hrange : Finset.range (2 ^ B) = Finset.range (2 * 2 ^ (B - 1)) :=
      congrArg Finset.range h2B
    rw [hrange]; exact hmul (2 ^ (B - 1)) _
  have hall : (∑ r ∈ Finset.range (2 ^ B), ‖hammingSliceMu B m (r : ZMod (2 ^ B))‖ ^ 2) =
      (2 ^ B : ℝ) * (B.choose m : ℝ) := by
    have hinj := zPreimage_cast_injOn_finOnes B B m le_rfl (Nat.sub_le B 1) hB
    have heq : (∑ r ∈ Finset.range (2 ^ B), ‖hammingSliceMu B m (r : ZMod (2 ^ B))‖ ^ 2) =
        ∑ r ∈ Finset.range (2 ^ B), ‖∑ w : Fin B → Bool, if finOnes B w = m then
          addCharB B (ZMod.castHom (pow_dvd_pow 2 le_rfl) (ZMod (2 ^ B))
            ((r : ZMod (2 ^ B)).val * zPreimage B w)) else 0‖ ^ 2 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hinner : hammingSliceMu B m (r : ZMod (2 ^ B)) =
          ∑ w : Fin B → Bool, if finOnes B w = m then
            addCharB B (ZMod.castHom (pow_dvd_pow 2 le_rfl) (ZMod (2 ^ B))
              ((r : ZMod (2 ^ B)).val * zPreimage B w)) else 0 := by
        unfold hammingSliceMu
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs
        · rw [ZMod.castHom_self, RingHom.id_apply, ZMod.val_natCast,
            Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
        · rfl
      rw [hinner]
    rw [heq]; exact sum_norm_addCharB_slice_eq B B m le_rfl hinj
  have heven : (∑ u ∈ Finset.range (2 ^ (B - 1)),
      ‖hammingSliceMu B m ((2 * u : ℕ) : ZMod (2 ^ B))‖ ^ 2) =
      (2 ^ (B - 1) : ℝ) * (B.choose m : ℝ) := by
    have hinj := zPreimage_cast_injOn_finOnes B (B - 1) m (Nat.sub_le B 1) le_rfl hB
    have heq : (∑ u ∈ Finset.range (2 ^ (B - 1)),
        ‖hammingSliceMu B m ((2 * u : ℕ) : ZMod (2 ^ B))‖ ^ 2) =
        ∑ u ∈ Finset.range (2 ^ (B - 1)),
          ‖∑ w : Fin B → Bool, if finOnes B w = m then
            addCharB (B - 1) (ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le B 1)) (ZMod (2 ^ (B - 1)))
              ((u : ZMod (2 ^ (B - 1))).val * zPreimage B w)) else 0‖ ^ 2 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hinner : hammingSliceMu B m ((2 * u : ℕ) : ZMod (2 ^ B)) =
          ∑ w : Fin B → Bool, if finOnes B w = m then
            addCharB (B - 1) (ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le B 1)) (ZMod (2 ^ (B - 1)))
              ((u : ZMod (2 ^ (B - 1))).val * zPreimage B w)) else 0 := by
        unfold hammingSliceMu
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs
        · have hu_lt : u < 2 ^ (B - 1) := Finset.mem_range.mp hu
          have h2B : B = (B - 1) + 1 := by omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt]
          have hL : ((2 * u * (zPreimage B w).val : ℕ) : ZMod (2 ^ B)) =
              ((2 * u : ℕ) : ZMod (2 ^ B)) * zPreimage B w := by
            push_cast; rw [ZMod.natCast_zmod_val]
          have hR : ((u * (zPreimage B w).val : ℕ) : ZMod (2 ^ (B - 1))) =
              ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le B 1)) (ZMod (2 ^ (B - 1)))
                ((u : ZMod (2 ^ B)) * zPreimage B w) := by
            rw [map_mul, map_natCast]
            have hz : ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le B 1)) (ZMod (2 ^ (B - 1)))
                (zPreimage B w) = ((zPreimage B w).val : ZMod (2 ^ (B - 1))) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val (zPreimage B w)]
              rw [map_natCast]
            rw [hz]; push_cast; rfl
          rw [← hL, ← hR, addCharB_natCast, addCharB_natCast]
          unfold e2Pow; congr 1
          have hnat : 2 ^ B = 2 * 2 ^ (B - 1) := by
            conv_lhs => rw [h2B, pow_succ']
          have hp : ((2 ^ B : ℕ) : ℂ) = 2 * ((2 ^ (B - 1) : ℕ) : ℂ) := by
            exact_mod_cast hnat
          have hnz : ((2 ^ (B - 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
          rw [hp]; push_cast; field_simp [hnz]
        · rfl
      rw [hinner]
    rw [heq]; exact sum_norm_addCharB_slice_eq B (B - 1) m (Nat.sub_le B 1) hinj
  rw [hall, heven] at hsplit
  have h2B : (2 ^ B : ℝ) = 2 * (2 ^ (B - 1) : ℝ) := by
    have hnat : 2 ^ B = 2 * 2 ^ (B - 1) := by
      have hB1 : B = (B - 1) + 1 := by omega
      conv_lhs => rw [hB1, pow_succ']
    exact_mod_cast hnat
  rw [h2B] at hsplit
  linarith

/-- Binomial-weighted Hamming generating energy
`V_B(r) = ∑_{m=0}^B p^m (1 - p)^(B - m) ‖hammingSliceMu B m r‖^2`. -/
def weightedHammingV (p : ℝ) (B : ℕ) (r : ZMod (2 ^ B)) : ℝ :=
  ∑ m ∈ Finset.range (B + 1), p ^ m * (1 - p) ^ (B - m) * ‖hammingSliceMu B m r‖ ^ 2

theorem weightedHammingV_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (B : ℕ) (r : ZMod (2 ^ B)) : 0 ≤ weightedHammingV p B r := by
  unfold weightedHammingV
  exact Finset.sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (pow_nonneg hp0 m) (pow_nonneg (sub_nonneg.mpr hp1) _)) (sq_nonneg _)

/-- **Exact `V_B` Twin Parallelogram Conservation:**
`V_{B+1}(r) + V_{B+1}(r + 2^B) = 2*(1 - p) * V_B(r) + 2*p * V_B(3⁻¹ * r)`. -/
theorem weightedHammingV_twin_conservation (p : ℝ) (B : ℕ) (r : ZMod (2 ^ (B + 1))) :
    weightedHammingV p (B + 1) r +
        weightedHammingV p (B + 1) (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1)))) =
      2 * (1 - p) *
          weightedHammingV p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r) +
        2 * p *
          weightedHammingV p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
            ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) := by
  unfold weightedHammingV
  rw [← Finset.sum_add_distrib, Finset.sum_range_succ']
  have hm0 : hammingSliceMu (B + 1) 0 (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1)))) =
      hammingSliceMu B 0 (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r) := by
    rw [hammingSliceMu_succ]; simp only [↓reduceIte, add_zero, map_add, castHom_two_pow_self]
  have hm0_r : hammingSliceMu (B + 1) 0 r =
      hammingSliceMu B 0 (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r) := by
    rw [hammingSliceMu_succ]; simp only [↓reduceIte, add_zero]
  have hterm : ∀ m ∈ Finset.range (B + 1),
      p ^ (m + 1) * (1 - p) ^ (B + 1 - (m + 1)) * ‖hammingSliceMu (B + 1) (m + 1) r‖ ^ 2 +
        p ^ (m + 1) * (1 - p) ^ (B + 1 - (m + 1)) *
          ‖hammingSliceMu (B + 1) (m + 1) (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))))‖ ^ 2 =
      2 * (1 - p) * (p ^ (m + 1) * (1 - p) ^ (B - (m + 1)) *
          ‖hammingSliceMu B (m + 1) (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r)‖ ^ 2) +
        2 * p * (p ^ m * (1 - p) ^ (B - m) *
          ‖hammingSliceMu B m (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
            ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r))‖ ^ 2) := fun m hm => by
    have hm_lt : m < B + 1 := Finset.mem_range.mp hm
    have hpar := hammingSliceMu_twin_parallelogram B (m + 1) (by omega) r
    have hlhs : p ^ (m + 1) * (1 - p) ^ (B + 1 - (m + 1)) * ‖hammingSliceMu (B + 1) (m + 1) r‖ ^ 2 +
        p ^ (m + 1) * (1 - p) ^ (B + 1 - (m + 1)) *
          ‖hammingSliceMu (B + 1) (m + 1) (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))))‖ ^ 2 =
        p ^ (m + 1) * (1 - p) ^ (B - m) *
          (2 * ‖hammingSliceMu B (m + 1) (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r)‖ ^ 2 +
            2 * ‖hammingSliceMu B m (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
              ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r))‖ ^ 2) := by
      rw [show B + 1 - (m + 1) = B - m by omega, ← mul_add, hpar, show m + 1 - 1 = m by omega]
    rw [hlhs]
    by_cases hmB : m = B
    · have hzero : hammingSliceMu B (m + 1)
          (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r) = 0 := by
        unfold hammingSliceMu
        refine Finset.sum_eq_zero fun w _ => ?_
        have hle := finOnes_le B w
        have hne : finOnes B w ≠ m + 1 := by omega
        simp [hne]
      rw [hzero]
      simp [hmB, pow_succ]; ring
    · have hm_ltB : m + 1 ≤ B := by omega
      have hp1 : (1 - p) ^ (B - m) = (1 - p) * (1 - p) ^ (B - (m + 1)) := by
        rw [← pow_succ', show B - (m + 1) + 1 = B - m by omega]
      have hp2 : p ^ (m + 1) = p * p ^ m := by rw [pow_succ']
      rw [mul_add]
      congr 1
      · conv_lhs => rw [hp1]
        ring
      · conv_lhs => rw [hp2]
        ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hm0_r, hm0]
  have hsplit_r : (∑ m ∈ Finset.range (B + 1),
      p ^ m * (1 - p) ^ (B - m) *
        ‖hammingSliceMu B m (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r)‖ ^ 2) =
      (∑ m ∈ Finset.range B, p ^ (m + 1) * (1 - p) ^ (B - (m + 1)) *
        ‖hammingSliceMu B (m + 1) (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r)‖ ^ 2) +
        (1 - p) ^ B * ‖hammingSliceMu B 0 (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r)‖ ^ 2 := by
    rw [Finset.sum_range_succ']
    simp [pow_zero, one_mul]
  have hzero_top : hammingSliceMu B (B + 1)
      (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r) = 0 := by
    unfold hammingSliceMu
    refine Finset.sum_eq_zero fun w _ => ?_
    have hle := finOnes_le B w
    have hne : finOnes B w ≠ B + 1 := by omega
    simp [hne]
  have hsum_drop : (∑ m ∈ Finset.range (B + 1), p ^ (m + 1) * (1 - p) ^ (B - (m + 1)) *
      ‖hammingSliceMu B (m + 1) (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r)‖ ^ 2) =
      ∑ m ∈ Finset.range B, p ^ (m + 1) * (1 - p) ^ (B - (m + 1)) *
        ‖hammingSliceMu B (m + 1) (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r)‖ ^ 2 := by
    rw [Finset.sum_range_succ, hzero_top]
    simp
  rw [hsum_drop, hsplit_r]
  simp only [pow_zero, one_mul, show B + 1 - 0 = B + 1 by omega, pow_succ]
  ring

/-- **Exact `V_B` Unit Odd-Shell Mean:** For every `B ≥ 1` and `p`,
`(1 / 2^(B - 1)) * ∑_{u < 2^(B - 1)} V_B(2*u + 1) = 1`. -/
theorem weightedHammingV_odd_shell_avg_eq_one (p : ℝ) {B : ℕ} (hB : 1 ≤ B) :
    (1 / (2 ^ (B - 1) : ℝ)) *
        (∑ u ∈ Finset.range (2 ^ (B - 1)),
          weightedHammingV p B ((2 * u + 1 : ℕ) : ZMod (2 ^ B))) = 1 := by
  unfold weightedHammingV
  rw [Finset.sum_comm]
  have hterm : ∀ m ∈ Finset.range (B + 1),
      (∑ u ∈ Finset.range (2 ^ (B - 1)), p ^ m * (1 - p) ^ (B - m) *
        ‖hammingSliceMu B m ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 2) =
      (2 ^ (B - 1) : ℝ) * (p ^ m * (1 - p) ^ (B - m) * (B.choose m : ℝ)) := fun m _ => by
    rw [← Finset.mul_sum, hammingSliceMu_odd_shell_l2_sum_eq B m hB]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbinom : (∑ m ∈ Finset.range (B + 1), p ^ m * (1 - p) ^ (B - m) * (B.choose m : ℝ)) = 1 := by
    have hb := add_pow p (1 - p) B
    rw [add_sub_cancel, one_pow] at hb
    rw [← hb]
  rw [hbinom, mul_one]
  have h2B : (2 ^ (B - 1) : ℝ) ≠ 0 := by positivity
  field_simp [h2B]

/-- **Elementary Binomial Saddle Inequality (`#593`):** For `0 ≤ p ≤ 1` and `n : ℕ`,
`∑_{j=0}^n p^j (1 - p)^(n - j) (n.choose j)^2 ≤ (√p + √(1 - p)) ^ (2 * n)`. -/
theorem weighted_choose_sq_le_sqrt_sum_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), p ^ j * (1 - p) ^ (n - j) * ((n.choose j : ℝ) ^ 2)) ≤
      (Real.sqrt p + Real.sqrt (1 - p)) ^ (2 * n) := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hsq : ∀ j ∈ Finset.range (n + 1),
      p ^ j * (1 - p) ^ (n - j) * ((n.choose j : ℝ) ^ 2) =
        ((Real.sqrt p) ^ j * (Real.sqrt (1 - p)) ^ (n - j) * (n.choose j : ℝ)) ^ 2 := fun j _ => by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2, mul_comm (n - j) 2,
      pow_mul, pow_mul, Real.sq_sqrt hp0, Real.sq_sqrt hq0]
  rw [Finset.sum_congr rfl hsq]
  have hsum_eq : ∑ j ∈ Finset.range (n + 1),
      (Real.sqrt p) ^ j * (Real.sqrt (1 - p)) ^ (n - j) * (n.choose j : ℝ) =
      (Real.sqrt p + Real.sqrt (1 - p)) ^ n :=
    (add_pow (Real.sqrt p) (Real.sqrt (1 - p)) n).symm
  have hsum_sq_le : (∑ j ∈ Finset.range (n + 1),
      ((Real.sqrt p) ^ j * (Real.sqrt (1 - p)) ^ (n - j) * (n.choose j : ℝ)) ^ 2) ≤
      (∑ j ∈ Finset.range (n + 1),
        (Real.sqrt p) ^ j * (Real.sqrt (1 - p)) ^ (n - j) * (n.choose j : ℝ)) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg p) j)
        (pow_nonneg (Real.sqrt_nonneg (1 - p)) _)) (Nat.cast_nonneg _)
  rw [hsum_eq, ← pow_mul, mul_comm n 2] at hsum_sq_le
  exact hsum_sq_le

end

end CollatzAnalytic.HammingSliceOddShellAndVConservationBase

/- APAF Bioinformatics | HammingSliceOddShellAndVConservationBase.lean | Approved | 2026-12-19 -/
