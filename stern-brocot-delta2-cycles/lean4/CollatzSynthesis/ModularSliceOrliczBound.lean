/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section6ZModFourier
import CollatzSynthesis.TwistedZModFourierCore
import CollatzSynthesis.TwistedZModKLCore
import CollatzSynthesis.TwistedMultiscaleL1Core
import CollatzSynthesis.TwistedMultiscaleDFT
import CollatzSynthesis.ModularSliceEntropyCore

/-!
# `CollatzSynthesis.ModularSliceOrliczBound`
-/

namespace CollatzSynthesis.Tier3BClosure

open scoped BigOperators Classical
open CollatzLean CollatzAnalytic CollatzSynthesis
noncomputable section

private lemma t22Orl_dft_orthog (M a b : ℕ) (hM : 1 ≤ M) (ha : a < M) (hb : b < M) :
    (∑ r ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ))) =
      if a = b then (M : ℂ) else 0 := by
  by_cases hab : a = b
  · subst hab; simp [Finset.sum_const, nsmul_eq_mul]
  · simp only [hab, ↓reduceIte]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) / (M : ℂ))
    have hrew : ∀ r : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ)) =
          ζ ^ r := fun r => by dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hrew]
    have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1; dsimp [ζ] at h1; rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hk_eq : (((a : ℤ) - (b : ℤ)) : ℂ) = (k : ℂ) * (M : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc (2 * Real.pi * Complex.I) * (((a : ℤ) - (b : ℤ)) : ℂ)
            = (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) / (M : ℂ)) * (M : ℂ) := by
              field_simp [hM_ne]
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) * (M : ℂ) := congrArg (· * (M : ℂ)) hk
          _ = (2 * Real.pi * Complex.I) * ((k : ℂ) * (M : ℂ)) := by ring
      have hkZ : (a : ℤ) - (b : ℤ) = k * (M : ℤ) := by exact_mod_cast hk_eq
      rcases lt_or_gt_of_ne (show k ≠ 0 by intro hk0; subst hk0; omega) with hk_neg | hk_pos
      · have : k * (M : ℤ) ≤ -(M : ℤ) := by nlinarith
        omega
      · have : (M : ℤ) ≤ k * (M : ℤ) := by nlinarith
        omega
    rw [geom_sum_eq hζ_ne1]
    have hζM : ζ ^ M = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]
      have heq : (M : ℂ) * (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) / (M : ℂ)) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hM_ne]
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    rw [hζM, sub_self, zero_div]

theorem sliceDFT_parseval (M : ℕ) (c : ℕ → ℝ) (hM : 1 ≤ M) :
    (1 / (M : ℝ)) * (∑ r ∈ Finset.range M, ‖sliceDFT M c r‖ ^ 2) =
      ∑ a ∈ Finset.range M, (c a) ^ 2 := by
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_neC : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hnorm_re : ∀ r : ℕ,
      (‖sliceDFT M c r‖ ^ 2 : ℝ) = (sliceDFT M c r * starRingEnd ℂ (sliceDFT M c r)).re := fun r => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hnorm_re]; rw [← Complex.re_sum]
  have hprod_sum :
      (∑ r ∈ Finset.range M, sliceDFT M c r * starRingEnd ℂ (sliceDFT M c r)) =
        ((M : ℂ) * ∑ a ∈ Finset.range M, ((c a : ℂ) ^ 2)) := by
    have hexpand : ∀ r : ℕ,
        sliceDFT M c r * starRingEnd ℂ (sliceDFT M c r) =
          ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
            (c a : ℂ) * (c b : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ)) := by
      intro r; unfold sliceDFT; rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      have hconj_exp :
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ))) =
            Complex.exp (-(2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ))) := by
        set θ_br : ℝ := 2 * Real.pi * ((b * r : ℕ) : ℝ) / (M : ℝ)
        have harg : 2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ) =
            (θ_br : ℂ) * Complex.I := by dsimp [θ_br]; push_cast; ring
        rw [harg, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
      rw [hconj_exp]
      have hexp_mul :
          Complex.exp (2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ))) =
            Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hM_neC]; ring
      calc ((c a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ))) *
            ((c b : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ))))
          = (c a : ℂ) * (c b : ℂ) *
              (Complex.exp (2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ)) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ)))) := by ring
        _ = (c a : ℂ) * (c b : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ)) := by
              rw [hexp_mul]
    simp_rw [hexpand]; rw [Finset.sum_comm]
    have hinner : ∀ a ∈ Finset.range M,
        (∑ r ∈ Finset.range M, ∑ b ∈ Finset.range M,
          (c a : ℂ) * (c b : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ))) =
          (M : ℂ) * ((c a : ℂ) ^ 2) := by
      intro a ha; rw [Finset.sum_comm]
      have hb_term : ∀ b ∈ Finset.range M,
          (∑ r ∈ Finset.range M,
            (c a : ℂ) * (c b : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ))) =
            if a = b then (M : ℂ) * ((c a : ℂ) ^ 2) else 0 := by
        intro b hb
        rw [← Finset.mul_sum, t22Orl_dft_orthog M a b hM
          (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)]
        by_cases hab : a = b <;> [ (subst hab; simp; ring); simp [hab] ]
      rw [Finset.sum_congr rfl hb_term]; simp [ha]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hprod_sum]
  have hcast_sum : ((M : ℂ) * ∑ a ∈ Finset.range M, ((c a : ℂ) ^ 2)) =
      (((M : ℝ) * ∑ a ∈ Finset.range M, (c a) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast_sum, Complex.ofReal_re]; field_simp [hM_posR.ne']

/-- **Unconditional Modular-Slice `L log L` Orlicz Uniformity (`unconditional_modular_slice_orlicz_bound`).** -/
theorem unconditional_modular_slice_orlicz_bound :
    ∃ C_Orlicz : ℝ, 0 < C_Orlicz ∧ ∀ s : ℕ, 1 ≤ s →
      let F := canonicalDriftSlice s
      let p := boundedJointLaw s (3 * s + 1)
      (∑ a ∈ F, syrSliceQ s F p a *
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          orliczPsi (modularSliceDensity s a w))) ≤ C_Orlicz := by
  obtain ⟨C_KL, hCKL_nn, hKL⟩ := syracIterDist_kl_regularity
  obtain ⟨C₃, hC₃_pos, hfour⟩ := unconditional_track_3_1_weighted_dft_collision_bound
  let C_Orlicz : ℝ := 1 + C_KL + 1 / Real.exp 1 + gibbsGaussianConst 2 + max 0 (Real.log C₃)
  have h8_gt1 : 1 < 8 * Real.sqrt 2 + 8 := by linarith [Real.sqrt_nonneg (2 : ℝ)]
  have hgibbs_pos : 0 < gibbsGaussianConst 2 := by
    unfold gibbsGaussianConst; have := Real.log_pos h8_gt1; positivity
  refine ⟨C_Orlicz, by
    dsimp [C_Orlicz]
    have : 0 ≤ max 0 (Real.log C₃) := le_max_left _ _
    positivity, fun s hs => ?_⟩
  intro F p
  set M := 3 * s + 1
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  have hs_posR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hsqrt_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_posR
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hFM : F ⊆ Finset.range M := Finset.filter_subset _ _
  have hFM1 : F ⊆ Finset.range (M + 1) := hFM.trans (Finset.range_mono (Nat.le_succ M))
  have hp_nn : ∀ a ∈ F, ∀ w, 0 ≤ p a w := fun a _ w => boundedJointLaw_nonneg s M a w
  have hq_nn : ∀ a ∈ F, 0 ≤ syrSliceQ s F p a := fun a ha =>
    Finset.sum_nonneg fun w _ => hp_nn a ha w
  set M_F := ∑ a ∈ F, syrSliceQ s F p a
  have hM_nn : 0 ≤ M_F := Finset.sum_nonneg hq_nn
  have hM_le1 : M_F ≤ 1 := syrSliceQ_boundedJointLaw_mass_le_one hFM1
  have hvar : (∑ a ∈ F, syrSliceQ s F p a * ((a : ℝ) - 2 * (s : ℝ)) ^ 2) ≤ 2 * (s : ℝ) :=
    syrSliceQ_boundedJointLaw_variance_le_two_s s M hFM1
  have hcol_eq :
      syrWeightedCollision s F p =
        ∑ w : ZMod (3 ^ s),
          if syrSlicePi s F p w = 0 then 0
          else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
            ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ^ 2) / syrSlicePi s F p w := by
    unfold syrWeightedCollision
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [sliceDFT_parseval M (fun a => if a ∈ F then p a w else 0) hM]
    have hsq_eq : (∑ a ∈ Finset.range M, (if a ∈ F then p a w else 0) ^ 2) =
        ∑ a ∈ F, (p a w) ^ 2 := by
      have hite : ∀ a : ℕ, (if a ∈ F then p a w else 0) ^ 2 = if a ∈ F then (p a w) ^ 2 else 0 :=
        fun _ => by split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
      congr 1; ext a; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun ha => ⟨hFM ha, ha⟩⟩
    rw [hsq_eq]
  have hmi_ub : syrSliceMI s F p ≤ gibbsGaussianConst 2 + max 0 (Real.log C₃) := by
    by_cases hM0 : M_F = 0
    · have hp0_all : ∀ a ∈ F, ∀ w, p a w = 0 := fun a ha w => by
        have hqa0 : syrSliceQ s F p a = 0 :=
          le_antisymm ((Finset.single_le_sum hq_nn ha).trans_eq hM0) (hq_nn a ha)
        exact le_antisymm
          ((Finset.single_le_sum (fun u _ => hp_nn a ha u) (Finset.mem_univ w)).trans_eq hqa0)
          (hp_nn a ha w)
      have hmi0 : syrSliceMI s F p = 0 := by
        unfold syrSliceMI
        exact Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun w _ => by simp [hp0_all a ha w]
      have hmax_nn : 0 ≤ max 0 (Real.log C₃) := le_max_left _ _
      linarith
    · have hM_pos : 0 < M_F := lt_of_le_of_ne hM_nn (Ne.symm hM0)
      obtain ⟨a₀, ha₀, w₀, hw₀_pos⟩ : ∃ a ∈ F, ∃ w : ZMod (3 ^ s), 0 < p a w := by
        by_contra hall; push Not at hall
        have hp0 : ∀ a ∈ F, ∀ w, p a w = 0 := fun a ha w => le_antisymm (hall a ha w) (hp_nn a ha w)
        exact hM0 (Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun w _ => hp0 a ha w)
      have hcol_pos : 0 < syrWeightedCollision s F p := by
        unfold syrWeightedCollision
        have hpi0_pos : 0 < syrSlicePi s F p w₀ :=
          lt_of_lt_of_le hw₀_pos (Finset.single_le_sum (fun b hb => hp_nn b hb w₀) ha₀)
        have hsq_pos : 0 < ∑ a ∈ F, (p a w₀) ^ 2 :=
          lt_of_lt_of_le (pow_pos hw₀_pos 2)
            (Finset.single_le_sum (fun b _ => sq_nonneg (p b w₀)) ha₀)
        have hterm_pos : 0 < (if syrSlicePi s F p w₀ = 0 then 0
            else (∑ a ∈ F, (p a w₀) ^ 2) / syrSlicePi s F p w₀) := by
          simp only [hpi0_pos.ne', ↓reduceIte]; positivity
        refine lt_of_lt_of_le hterm_pos (Finset.single_le_sum
          (f := fun w : ZMod (3 ^ s) => if syrSlicePi s F p w = 0 then 0
            else (∑ a ∈ F, (p a w) ^ 2) / syrSlicePi s F p w)
          (fun w _ => ?_) (Finset.mem_univ w₀))
        by_cases hz : syrSlicePi s F p w = 0
        · simp [hz]
        · simp only [hz, ↓reduceIte]
          exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.sum_nonneg fun b hb => hp_nn b hb w)
      have hrenyi := weighted_renyi_bound_mutual_info s F p hp_nn hM_pos
      have hgibbs := slice_halving_gibbs_gaussian_entropy_bound s 2 F p hs (by norm_num) hp_nn hM_le1 hvar
      have hcol_le : syrWeightedCollision s F p ≤ C₃ * M_F / Real.sqrt (s : ℝ) := by
        rw [hcol_eq]; exact hfour s hs
      have hrat_le : syrWeightedCollision s F p / M_F ≤ C₃ / Real.sqrt (s : ℝ) := by
        rw [div_le_iff₀ hM_pos]
        calc syrWeightedCollision s F p ≤ C₃ * M_F / Real.sqrt (s : ℝ) := hcol_le
          _ = (C₃ / Real.sqrt (s : ℝ)) * M_F := by ring
      have hlog_rat : Real.log (syrWeightedCollision s F p / M_F) ≤
          Real.log C₃ - (1 / 2 : ℝ) * Real.log (s : ℝ) := by
        have hl := Real.log_le_log (by positivity) hrat_le
        rw [Real.log_div hC₃_pos.ne' hsqrt_pos.ne', Real.log_sqrt hs_posR.le] at hl
        linarith
      have hmul_log : M_F * Real.log (syrWeightedCollision s F p / M_F) ≤
          M_F * Real.log C₃ - (M_F / 2) * Real.log (s : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hlog_rat hM_pos.le
        linarith
      have hMC3 : M_F * Real.log C₃ ≤ max 0 (Real.log C₃) := by
        rcases le_or_gt (Real.log C₃) 0 with hle | hgt
        · exact (mul_nonpos_of_nonneg_of_nonpos hM_pos.le hle).trans (le_max_left _ _)
        · exact (mul_le_of_le_one_left hgt.le hM_le1).trans (le_max_right _ _)
      linarith [hrenyi, hgibbs, hmul_log, hMC3]
  have horlicz := slice_orlicz_le_kl_plus_mutual_info.1 s F p hp_nn hM_le1
  have hpiF_sub : ∀ w, 0 ≤ syrSlicePi s F p w ∧ syrSlicePi s F p w ≤ syracIterDist s s w := fun w =>
    ⟨Finset.sum_nonneg fun a ha => hp_nn a ha w, syrSlicePi_boundedJointLaw_le_syracIterDist hFM1 w⟩
  have hkl_mono := slice_orlicz_le_kl_plus_mutual_info.2 s (syrSlicePi s F p) (syracIterDist s s) hpiF_sub
  have hkl_s := hKL s hs
  change (∑ a ∈ F, syrSliceQ s F p a *
    ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
      let f := if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a
      f * Real.log (1 + f))) ≤ C_Orlicz
  dsimp [C_Orlicz]
  linarith [horlicz, hkl_mono, hkl_s, hmi_ub]

end
end CollatzSynthesis.Tier3BClosure

/- APAF Bioinformatics | ModularSliceOrliczBound.lean | Approved | 2026-12-07 -/
