/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.TwistedSection6ParsevalCore

/-!
# Campaign 16 Phase 2B (Part 1C): Complex Twisted Section 6 `liftDiffC` Decay & KL Regularity

Combines `goodS_liftDiffC_l1_bound` with bad-prefix rational Chernoff tail bounds to prove
uniform `O((j + 1)^(-2))` `ℓ¹` single-step decay (`twisted_liftDiffC_l1_inv_sq_decay`),
and instantiates `θ = 0` to prove `kl_regularity_of_twisted_fourier_decay`.
-/

namespace PostTaoBridge.TwistedSection6StepDecay

open scoped BigOperators Classical
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity

noncomputable section

/-! ## 1. Complex Twisted Section 6 `liftDiffC` `O((j + 1)^(-2))` Decay -/

/-- **Complex Twisted Section 6 `liftDiffC` Decay (`twisted_liftDiffC_l1_inv_sq_decay`):**
    Assuming `AllLevelTwistedFourierDecay`, there exists `C_step > 0` independent of `θ` and `j`
    such that `∑ w, ‖syrTwistedDist (j+1) θ w - (1/3) * τ(θ) * syrTwistedDist j θ (proj w)‖ ≤ C_step / (j + 1)^2`
    for all `θ : ℝ` and all `j : ℕ`. -/
theorem twisted_liftDiffC_l1_inv_sq_decay (hdec_all : AllLevelTwistedFourierDecay) :
    ∃ C_step : ℝ, 0 < C_step ∧ ∀ (θ : ℝ) (j : ℕ),
      ∑ w : ZMod (3 ^ (j + 1)),
        ‖syrTwistedDist (j + 1) θ w -
          (1 / 3 : ℂ) * twistedStepChar θ *
            syrTwistedDist j θ (projMod3Pow (j + 1) j (Nat.le_succ j) w)‖ ≤
        C_step / (((j + 1 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨C_dec, hC_pos, hdec⟩ := hdec_all 200
  obtain ⟨C_exp1, _, hC1⟩ := exp_mul_poly_le_const (r := (78125 / 82944 : ℝ))
    (by norm_num) (by norm_num) 2
  obtain ⟨C_exp2, _, hC2⟩ := exp_mul_poly_le_const
    (r := ((9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5)) (by norm_num) (by norm_num) 2
  let C_hi : ℝ :=
    (40 : ℝ) ^ 200 * (4 : ℝ) ^ 32 * 16 * C_dec +
      (2 + 2 * (8 : ℝ) ^ 2 * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ 2 * C_exp2)
  let C_step : ℝ := max (2 * (60 : ℝ) ^ 2) C_hi
  refine ⟨C_step, by positivity, fun θ j => ?_⟩
  have := neZero_three_pow (j + 1)
  have := neZero_three_pow j
  have hrew_lift : ∀ w : ZMod (3 ^ (j + 1)),
      syrTwistedDist (j + 1) θ w -
        (1 / 3 : ℂ) * twistedStepChar θ *
          syrTwistedDist j θ (projMod3Pow (j + 1) j (Nat.le_succ j) w) =
      liftDiffC j (syrTwistedDist (j + 1) θ) w := fun w => by
    unfold liftDiffC; rw [marginal3C_syrTwistedDist, mul_assoc]
  simp_rw [hrew_lift]
  by_cases hj_lt : j < 60
  · have h2 : ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (syrTwistedDist (j + 1) θ) w‖ ≤ 2 :=
      (sum_liftDiffC_norm_le_two j _).trans
        (by linarith [sum_norm_syrTwistedDist_le_one (j + 1) θ])
    have hj_sq : (((j + 1 : ℕ) : ℝ) ^ 2) ≤ (60 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : j + 1 ≤ 60)) 2
    rw [le_div_iff₀ (by positivity)]
    calc (∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (syrTwistedDist (j + 1) θ) w‖) *
          (((j + 1 : ℕ) : ℝ) ^ 2)
        ≤ 2 * (60 : ℝ) ^ 2 := mul_le_mul h2 hj_sq (by positivity) (by norm_num)
      _ ≤ C_step := le_max_left _ _
  · have hj : 60 ≤ j := Nat.le_of_not_lt hj_lt
    let j₀ : ℕ := (19 * j) / 20
    let j₁ : ℕ := j + 1 - j₀
    have hj_add : j₀ + j₁ = j + 1 := by dsimp [j₀, j₁]; omega
    let D₀ : ℕ := 64 * (Nat.log 2 (j + 2) + 1)
    let GoodB : List ℕ → Prop := fun l =>
      PrefixGood D₀ l ∧ 7 * j₀ < 4 * l.sum ∧ 5 * l.sum < 11 * j₀
    let D_goodS : ℕ → ZMod (3 ^ (j + 1)) → ℂ := fun S_B w =>
      geomTupleExpect (j₀ + j₁) (fun l =>
        if syracIterOffset (halfMod3Pow (j + 1)) l = w then
          (if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
        else 0)
    let D_bad : ZMod (3 ^ (j + 1)) → ℂ := fun w =>
      geomTupleExpect (j₀ + j₁) (fun l =>
        if syracIterOffset (halfMod3Pow (j + 1)) l = w then
          (if ¬ GoodB (l.take j₀) then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
        else 0)
    have hdecomp : ∀ w : ZMod (3 ^ (j + 1)),
        syrTwistedDist (j + 1) θ w =
          (∑ S_B ∈ Finset.range (3 * j₀ + 1), D_goodS S_B w) + D_bad w := by
      intro w
      dsimp [syrTwistedDist, D_goodS, D_bad]
      conv_lhs => arg 1; rw [← hj_add]
      rw [← geomTupleExpect_finset_sum_of_bd (Finset.range (3 * j₀ + 1)) (j₀ + j₁) 1 (by norm_num) _
        (fun _ _ _ _ _ => by split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])]
      rw [← geomTupleExpect_add_of_bd (j₀ + j₁) 1 (by norm_num) _ _
        (fun l _ _ => by
          by_cases hw : syracIterOffset (halfMod3Pow (j + 1)) l = w
          · simp only [hw, ↓reduceIte]
            by_cases hg : GoodB (l.take j₀)
            · by_cases hs : (l.take j₀).sum ∈ Finset.range (3 * j₀ + 1)
              · have hite : (∑ S_B ∈ Finset.range (3 * j₀ + 1),
                    if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then
                      Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) =
                    Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) := by
                  have h1 : ∀ S_B, (if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then
                      Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) =
                      if S_B = (l.take j₀).sum then
                        Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0 :=
                    fun _ => by simp [hg, eq_comm]
                  simp_rw [h1]; rw [Finset.sum_ite_eq' (Finset.range (3 * j₀ + 1))]; simp [hs]
                rw [hite, norm_exp_twist]
              · simp [hg, hs]
            · simp [hg]
          · simp [hw])
        (fun _ _ _ => by split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])]
      refine geomTupleExpect_congr_len (j₀ + j₁) _ _ fun l _ _ => ?_
      by_cases hw : syracIterOffset (halfMod3Pow (j + 1)) l = w
      · simp only [hw, ↓reduceIte]
        by_cases hg : GoodB (l.take j₀)
        · have hs_mem : (l.take j₀).sum ∈ Finset.range (3 * j₀ + 1) :=
            Finset.mem_range.mpr (by have := hg.2.2; omega)
          have h1 : ∀ S_B, (if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then
              Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) =
              if S_B = (l.take j₀).sum then
                Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0 :=
            fun _ => by simp [hg, eq_comm]
          simp_rw [h1]; rw [Finset.sum_ite_eq' (Finset.range (3 * j₀ + 1))]; simp [hs_mem, hg]
        · simp [hg]
      · simp [hw]
    have h_sum_good : ∀ S_B ∈ Finset.range (3 * j₀ + 1),
        ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (D_goodS S_B) w‖ ≤
          (C_dec * (j₁ : ℝ) ^ (-(200 : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2) :=
      fun S_B _ => goodS_liftDiffC_l1_bound hC_pos hdec θ j hj S_B
    have h_sum_bad :
        ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j D_bad w‖ ≤
          2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
      refine (sum_liftDiffC_norm_le_two j D_bad).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have hpt : ∀ w, ‖D_bad w‖ ≤ geomRealTupleExpect (j₀ + j₁) (fun l =>
          if syracIterOffset (halfMod3Pow (j + 1)) l = w then
            (if ¬ GoodB (l.take j₀) then (1 : ℝ) else 0) else 0) := fun w => by
        refine (norm_geomTupleExpect_le_real (j₀ + j₁) 1 (by norm_num) _
          (fun _ _ _ => by split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])).trans_eq ?_
        exact geomRealTupleExpect_congr_len _ _ _ fun _ _ _ => by
          split_ifs <;> simp only [norm_exp_twist, norm_zero]
      refine (Finset.sum_le_sum fun w _ => hpt w).trans_eq ?_
      rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ (j₀ + j₁) 1 (by norm_num) _
        (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
      have hcol : (fun l => ∑ w : ZMod (3 ^ (j + 1)),
          if syracIterOffset (halfMod3Pow (j + 1)) l = w then
            (if ¬ GoodB (l.take j₀) then (1 : ℝ) else 0) else 0) =
          fun l => if ¬ GoodB (l.take j₀) then 1 else 0 := funext fun l => by
        have h1 : ∀ w, (if syracIterOffset (halfMod3Pow (j + 1)) l = w then
            (if ¬ GoodB (l.take j₀) then (1 : ℝ) else 0) else 0) =
            if w = syracIterOffset (halfMod3Pow (j + 1)) l then
              (if ¬ GoodB (l.take j₀) then 1 else 0) else 0 := fun _ => by simp [eq_comm]
        simp_rw [h1]; rw [Finset.sum_ite_eq' Finset.univ]; simp
      rw [hcol, geomRealTupleExpect_append_split j₀ j₁ (fun l₁ _ => if ¬ GoodB l₁ then (1 : ℝ) else 0)]
      congr 1; funext l₁
      rw [show (fun _ : List ℕ => if ¬ GoodB l₁ then (1 : ℝ) else 0) =
          fun _ => (if ¬ GoodB l₁ then (1 : ℝ) else 0) * 1 by funext _; ring,
        geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]
    have hlift_decomp : ∀ w : ZMod (3 ^ (j + 1)),
        liftDiffC j (syrTwistedDist (j + 1) θ) w =
          (∑ S_B ∈ Finset.range (3 * j₀ + 1), liftDiffC j (D_goodS S_B) w) + liftDiffC j D_bad w := by
      intro w
      unfold liftDiffC marginal3C
      simp_rw [hdecomp]
      have h1 : (∑ x : ZMod (3 ^ (j + 1)),
          if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
            (∑ S_B ∈ Finset.range (3 * j₀ + 1), D_goodS S_B x) + D_bad x else 0) =
          (∑ S_B ∈ Finset.range (3 * j₀ + 1), ∑ x : ZMod (3 ^ (j + 1)),
            if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
              D_goodS S_B x else 0) +
          (∑ x : ZMod (3 ^ (j + 1)),
            if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
              D_bad x else 0) := by
        have ha : (∑ x : ZMod (3 ^ (j + 1)),
            if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
              (∑ S_B ∈ Finset.range (3 * j₀ + 1), D_goodS S_B x) + D_bad x else 0) =
            (∑ x : ZMod (3 ^ (j + 1)),
              if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
                ∑ S_B ∈ Finset.range (3 * j₀ + 1), D_goodS S_B x else 0) +
            ∑ x : ZMod (3 ^ (j + 1)),
              if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
                D_bad x else 0 := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        rw [ha]; congr 1
        rw [show (∑ x : ZMod (3 ^ (j + 1)),
            if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
              ∑ S_B ∈ Finset.range (3 * j₀ + 1), D_goodS S_B x else 0) =
            ∑ x : ZMod (3 ^ (j + 1)), ∑ S_B ∈ Finset.range (3 * j₀ + 1),
              if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
                D_goodS S_B x else 0 from
          Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp, Finset.sum_comm]
      rw [h1, Finset.sum_sub_distrib]; simp_rw [← Finset.mul_sum]; ring
    have hgood_tot :
        ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (syrTwistedDist (j + 1) θ) w‖ ≤
          (3 * (j₀ : ℝ) + 1) * ((C_dec * (j₁ : ℝ) ^ (-(200 : ℝ))) *
            ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) +
          2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
      have hpt : ∀ w, ‖liftDiffC j (syrTwistedDist (j + 1) θ) w‖ ≤
          (∑ S_B ∈ Finset.range (3 * j₀ + 1), ‖liftDiffC j (D_goodS S_B) w‖) +
            ‖liftDiffC j D_bad w‖ := fun w => by
        rw [hlift_decomp w]
        exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
      calc ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (syrTwistedDist (j + 1) θ) w‖
          ≤ (∑ S_B ∈ Finset.range (3 * j₀ + 1), ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (D_goodS S_B) w‖) +
              ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j D_bad w‖ := by
            refine (Finset.sum_le_sum fun w _ => hpt w).trans_eq ?_
            rw [Finset.sum_add_distrib, Finset.sum_comm]
        _ ≤ (∑ _S_B ∈ Finset.range (3 * j₀ + 1),
              (C_dec * (j₁ : ℝ) ^ (-(200 : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) +
              2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) :=
            add_le_add (Finset.sum_le_sum h_sum_good) h_sum_bad
        _ = (3 * (j₀ : ℝ) + 1) * ((C_dec * (j₁ : ℝ) ^ (-(200 : ℝ))) *
              ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) +
              2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hj_ge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
    have hrpow2_eq : ((j + 1 : ℕ) : ℝ) ^ (-((2 : ℕ) : ℝ)) = 1 / (((j + 1 : ℕ) : ℝ) ^ 2) := by
      rw [Real.rpow_neg hj_pos.le, Real.rpow_natCast, one_div]
    have hj1_bd :
        (3 * (j₀ : ℝ) + 1) * ((C_dec * (j₁ : ℝ) ^ (-(200 : ℝ))) *
          ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) ≤
        ((40 : ℝ) ^ 200 * (4 : ℝ) ^ 32 * 16 * C_dec) / (((j + 1 : ℕ) : ℝ) ^ 2) := by
      have hj1_pos : (0 : ℝ) < (j₁ : ℝ) := by exact_mod_cast (by dsimp [j₀, j₁]; omega : 0 < j₁)
      have hj1_r : ((j + 1 : ℕ) : ℝ) ≤ 40 * (j₁ : ℝ) := by exact_mod_cast (by dsimp [j₀, j₁]; omega : j + 1 ≤ 40 * j₁)
      have hrpow1 : (j₁ : ℝ) ^ (-(200 : ℝ)) ≤
          (40 : ℝ) ^ 200 * ((j + 1 : ℕ) : ℝ) ^ (-((200 : ℕ) : ℝ)) := by
        rw [show (200 : ℝ) = ((200 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hj1_pos.le, Real.rpow_neg hj_pos.le, Real.rpow_natCast, Real.rpow_natCast]
        rw [le_mul_inv_iff₀ (pow_pos hj_pos _), inv_mul_le_iff₀ (pow_pos hj1_pos _)]
        calc (((j + 1 : ℕ) : ℝ) ^ 200) ≤ (40 * (j₁ : ℝ)) ^ 200 := pow_le_pow_left₀ (by positivity) hj1_r _
          _ = (j₁ : ℝ) ^ 200 * (40 : ℝ) ^ 200 := by rw [mul_pow]; ring
      have hpow2 : (2 : ℝ) ^ (Nat.log 2 (j + 2) + 1) ≤ 4 * ((j + 1 : ℕ) : ℝ) := by
        have hlog_pow : 2 ^ (Nat.log 2 (j + 2)) ≤ j + 2 := Nat.pow_log_le_self 2 (by omega)
        exact_mod_cast (show 2 ^ (Nat.log 2 (j + 2) + 1) ≤ 4 * (j + 1) by rw [pow_succ]; omega)
      have hD0_r : (2 : ℝ) ^ (D₀ / 2) ≤ (4 : ℝ) ^ 32 * ((j + 1 : ℕ) : ℝ) ^ 32 := by
        have hD0_le : D₀ / 2 ≤ 32 * (Nat.log 2 (j + 2) + 1) := by
          rw [show D₀ = 2 * (32 * (Nat.log 2 (j + 2) + 1)) by dsimp [D₀]; ring,
            Nat.mul_div_right _ (by decide)]
        calc (2 : ℝ) ^ (D₀ / 2)
            ≤ (2 : ℝ) ^ (32 * (Nat.log 2 (j + 2) + 1)) := pow_le_pow_right₀ (by norm_num) hD0_le
          _ = ((2 : ℝ) ^ (Nat.log 2 (j + 2) + 1)) ^ 32 := by rw [mul_comm, pow_mul]
          _ ≤ (4 * ((j + 1 : ℕ) : ℝ)) ^ 32 := pow_le_pow_left₀ (by positivity) hpow2 _
          _ = (4 : ℝ) ^ 32 * ((j + 1 : ℕ) : ℝ) ^ 32 := mul_pow _ _ _
      have h3j0 : (3 * (j₀ : ℝ) + 1) ≤ 4 * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 * j₀ + 1 ≤ 4 * (j + 1))
      have hj01_r : ((j₀ : ℝ) + 1) ≤ 4 * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j₀ + 1 ≤ 4 * (j + 1))
      have hexp_dom : ((j + 1 : ℕ) : ℝ) ^ 34 * ((j + 1 : ℕ) : ℝ) ^ (-((200 : ℕ) : ℝ)) ≤
          1 / (((j + 1 : ℕ) : ℝ) ^ 2) := by
        rw [← hrpow2_eq, ← Real.rpow_natCast ((j + 1 : ℕ) : ℝ) 34, ← Real.rpow_add hj_pos]
        exact Real.rpow_le_rpow_of_exponent_le hj_ge1 (by norm_num)
      calc (3 * (j₀ : ℝ) + 1) * ((C_dec * (j₁ : ℝ) ^ (-(200 : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2))
          ≤ (4 * ((j + 1 : ℕ) : ℝ)) * ((C_dec * ((40 : ℝ) ^ 200 * ((j + 1 : ℕ) : ℝ) ^ (-((200 : ℕ) : ℝ)))) *
              (4 * ((j + 1 : ℕ) : ℝ)) * ((4 : ℝ) ^ 32 * ((j + 1 : ℕ) : ℝ) ^ 32)) := by
            refine mul_le_mul h3j0 ?_ (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hrpow1 hC_pos.le) hj01_r
              (by positivity) (by positivity)) hD0_r (by positivity) (by positivity)
        _ = ((40 : ℝ) ^ 200 * (4 : ℝ) ^ 32 * 16 * C_dec) *
              (((j + 1 : ℕ) : ℝ) ^ 34 * ((j + 1 : ℕ) : ℝ) ^ (-((200 : ℕ) : ℝ))) := by
            rw [show (34 : ℕ) = 32 + 2 by decide, pow_add ((j + 1 : ℕ) : ℝ) 32 2, pow_two]; ring
        _ ≤ ((40 : ℝ) ^ 200 * (4 : ℝ) ^ 32 * 16 * C_dec) * (1 / (((j + 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_dom (by positivity)
        _ = ((40 : ℝ) ^ 200 * (4 : ℝ) ^ 32 * 16 * C_dec) / (((j + 1 : ℕ) : ℝ) ^ 2) := by ring
    have hbad_split :
        geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) ≤
          geomRealTupleExpect j₀ (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) +
            (geomRealTupleExpect j₀ (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) +
              geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0)) := by
      have hpt : ∀ l : List ℕ, l.length = j₀ → (∀ c ∈ l, 1 ≤ c) →
          (if ¬ GoodB l then (1 : ℝ) else 0) ≤
            (if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) +
              ((if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) +
                (if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0)) := by
        intro l _ _
        by_cases hg : GoodB l
        · simp only [hg, not_true_eq_false, ↓reduceIte]; positivity
        · simp only [hg, not_false_eq_true, ↓reduceIte]
          by_cases h1 : PrefixGood D₀ l
          · by_cases h2 : 7 * j₀ < 4 * l.sum
            · have h3 : 11 * j₀ ≤ 5 * l.sum := by
                by_contra hlt; exact hg ⟨h1, h2, Nat.lt_of_not_ge hlt⟩
              simp only [h1, not_true_eq_false, ↓reduceIte, h3, zero_add]
              split_ifs <;> norm_num
            · simp only [h1, not_true_eq_false, ↓reduceIte, Nat.le_of_not_lt h2, zero_add]
              split_ifs <;> norm_num
          · simp only [h1, not_false_eq_true, ↓reduceIte]
            have : 0 ≤ (if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) +
                (if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0) := by positivity
            linarith
      have hmono := geomRealTupleExpect_mono_of_bd j₀ 3 (by norm_num) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun _ _ _ => ⟨by positivity, by split_ifs <;> norm_num⟩) hpt
      have hadd1 := geomRealTupleExpect_add_of_bd j₀ 2 (by norm_num)
        (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0)
        (fun l => (if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) +
          (if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0))
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun _ _ _ => ⟨by positivity, by split_ifs <;> norm_num⟩)
      have hadd2 := geomRealTupleExpect_add_of_bd j₀ 1 (by norm_num)
        (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0)
        (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0)
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun _ _ _ => by split_ifs <;> norm_num)
      linarith
    have hbad_t1 : 2 * geomRealTupleExpect j₀ (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) ≤
        2 / (((j + 1 : ℕ) : ℝ) ^ 2) := by
      have hpu := geomRealTupleExpect_prefixBad_union j₀ D₀
      have hlt_pow : j + 1 < 2 ^ (Nat.log 2 (j + 2) + 1) :=
        lt_of_lt_of_le (by omega : j + 1 < j + 2) (Nat.lt_pow_succ_log_self (by decide) (j + 2)).le
      have hinv_le : (1 / 2 : ℝ) ^ (Nat.log 2 (j + 2) + 1) ≤ ((j + 1 : ℕ) : ℝ)⁻¹ := by
        rw [one_div, inv_pow]; exact inv_anti₀ hj_pos (by exact_mod_cast hlt_pow.le)
      have h34_le : (3 / 4 : ℝ) ^ D₀ ≤ (((j + 1 : ℕ) : ℝ)⁻¹) ^ 3 := by
        have hD_ge : 9 * (Nat.log 2 (j + 2) + 1) ≤ D₀ := by
          dsimp [D₀]; exact Nat.mul_le_mul_right _ (by decide)
        calc (3 / 4 : ℝ) ^ D₀
            ≤ (3 / 4 : ℝ) ^ (9 * (Nat.log 2 (j + 2) + 1)) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hD_ge
          _ = ((3 / 4 : ℝ) ^ 3) ^ (3 * (Nat.log 2 (j + 2) + 1)) := by
              rw [show 9 * (Nat.log 2 (j + 2) + 1) = 3 * (3 * (Nat.log 2 (j + 2) + 1)) by ring, pow_mul]
          _ ≤ (1 / 2 : ℝ) ^ (3 * (Nat.log 2 (j + 2) + 1)) :=
              pow_le_pow_left₀ (by positivity) (by norm_num : (3 / 4 : ℝ) ^ 3 ≤ 1 / 2) _
          _ = ((1 / 2 : ℝ) ^ (Nat.log 2 (j + 2) + 1)) ^ 3 := by rw [mul_comm, pow_mul]
          _ ≤ (((j + 1 : ℕ) : ℝ)⁻¹) ^ 3 := pow_le_pow_left₀ (by positivity) hinv_le 3
      have hj0_le : (j₀ : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j₀ ≤ j + 1)
      calc 2 * geomRealTupleExpect j₀ (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0)
          ≤ 2 * ((j₀ : ℝ) * (3 / 4 : ℝ) ^ D₀) := mul_le_mul_of_nonneg_left hpu (by norm_num)
        _ ≤ 2 * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ)⁻¹) ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hj0_le h34_le (by positivity) (by positivity)) (by norm_num)
        _ = 2 / (((j + 1 : ℕ) : ℝ) ^ 2) := by field_simp [hj_pos.ne']
    have hbad_t2 : 2 * geomRealTupleExpect j₀ (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) ≤
        (2 * (8 : ℝ) ^ 2 * C_exp1) / (((j + 1 : ℕ) : ℝ) ^ 2) := by
      have hlc := geomRealTupleExpect_lower_chernoff_pow j₀
      have hj_8r : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ (8 : ℝ) ^ 2 * ((j₀ / 4 + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : ((j + 1 : ℕ) : ℝ) ≤ 8 * ((j₀ / 4 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by dsimp [j₀]; omega : j + 1 ≤ 8 * (j₀ / 4 + 1))
        calc ((j + 1 : ℕ) : ℝ) ^ 2 ≤ (8 * ((j₀ / 4 + 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          _ = (8 : ℝ) ^ 2 * ((j₀ / 4 + 1 : ℕ) : ℝ) ^ 2 := mul_pow _ _ _
      have hdiv : (78125 / 82944 : ℝ) ^ (j₀ / 4) ≤
          ((8 : ℝ) ^ 2 * C_exp1) / (((j + 1 : ℕ) : ℝ) ^ 2) := by
        rw [le_div_iff₀ (pow_pos hj_pos 2)]
        calc (78125 / 82944 : ℝ) ^ (j₀ / 4) * ((j + 1 : ℕ) : ℝ) ^ 2
            ≤ (78125 / 82944 : ℝ) ^ (j₀ / 4) * ((8 : ℝ) ^ 2 * ((j₀ / 4 + 1 : ℕ) : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hj_8r (by positivity)
          _ = (8 : ℝ) ^ 2 * (((j₀ / 4 + 1 : ℕ) : ℝ) ^ 2 * (78125 / 82944 : ℝ) ^ (j₀ / 4)) := by ring
          _ ≤ (8 : ℝ) ^ 2 * C_exp1 := mul_le_mul_of_nonneg_left (hC1 (j₀ / 4)) (by positivity)
      calc 2 * geomRealTupleExpect j₀ (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0)
          ≤ 2 * (((8 : ℝ) ^ 2 * C_exp1) / (((j + 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (hlc.trans hdiv) (by norm_num)
        _ = (2 * (8 : ℝ) ^ 2 * C_exp1) / (((j + 1 : ℕ) : ℝ) ^ 2) := by ring
    have hbad_t3 : 2 * geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0) ≤
        (2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ 2 * C_exp2) / (((j + 1 : ℕ) : ℝ) ^ 2) := by
      have huc := geomRealTupleExpect_upper_chernoff_eleven_fifths j₀
      let q : ℕ := j₀ / 5
      let r₂ : ℝ := (9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5
      have hr_bound : (9 / 10 : ℝ) ^ ((11 * j₀ + 4) / 5) * (5 / 4 : ℝ) ^ j₀ ≤
          (5 / 4 : ℝ) ^ 4 * r₂ ^ q := by
        have h9 : (9 / 10 : ℝ) ^ ((11 * j₀ + 4) / 5) ≤ (9 / 10 : ℝ) ^ (11 * q) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [q]; omega)
        have h5 : (5 / 4 : ℝ) ^ j₀ ≤ (5 / 4 : ℝ) ^ (4 + 5 * q) :=
          pow_le_pow_right₀ (by norm_num) (by dsimp [q]; omega)
        refine (mul_le_mul h9 h5 (by positivity) (by positivity)).trans_eq ?_
        dsimp [r₂]
        rw [pow_add (5 / 4 : ℝ) 4 (5 * q), pow_mul (9 / 10 : ℝ) 11 q, pow_mul (5 / 4 : ℝ) 5 q, mul_pow]
        ring
      have hj_10r : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ (10 : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : ((j + 1 : ℕ) : ℝ) ≤ 10 * ((q + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by dsimp [q, j₀]; omega : j + 1 ≤ 10 * (q + 1))
        calc ((j + 1 : ℕ) : ℝ) ^ 2 ≤ (10 * ((q + 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          _ = (10 : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 := mul_pow _ _ _
      have hdiv : (5 / 4 : ℝ) ^ 4 * r₂ ^ q ≤
          ((5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ 2 * C_exp2) / (((j + 1 : ℕ) : ℝ) ^ 2) := by
        rw [le_div_iff₀ (pow_pos hj_pos 2)]
        calc ((5 / 4 : ℝ) ^ 4 * r₂ ^ q) * ((j + 1 : ℕ) : ℝ) ^ 2
            ≤ ((5 / 4 : ℝ) ^ 4 * r₂ ^ q) * ((10 : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hj_10r (by dsimp [r₂]; positivity)
          _ = ((5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ 2) * (((q + 1 : ℕ) : ℝ) ^ 2 * r₂ ^ q) := by ring
          _ ≤ ((5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ 2) * C_exp2 :=
              mul_le_mul_of_nonneg_left (hC2 q) (by positivity)
          _ = (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ 2 * C_exp2 := by ring
      calc 2 * geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0)
          ≤ 2 * (((5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ 2 * C_exp2) / (((j + 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left ((huc.trans hr_bound).trans hdiv) (by norm_num)
        _ = (2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ 2 * C_exp2) / (((j + 1 : ℕ) : ℝ) ^ 2) := by ring
    have htot_hi : ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (syrTwistedDist (j + 1) θ) w‖ ≤
        C_hi / (((j + 1 : ℕ) : ℝ) ^ 2) := by
      have hcomb : ((40 : ℝ) ^ 200 * (4 : ℝ) ^ 32 * 16 * C_dec) / (((j + 1 : ℕ) : ℝ) ^ 2) +
          (2 / (((j + 1 : ℕ) : ℝ) ^ 2) +
            ((2 * (8 : ℝ) ^ 2 * C_exp1) / (((j + 1 : ℕ) : ℝ) ^ 2) +
              (2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ 2 * C_exp2) / (((j + 1 : ℕ) : ℝ) ^ 2))) =
          C_hi / (((j + 1 : ℕ) : ℝ) ^ 2) := by dsimp [C_hi]; ring
      linarith [hgood_tot, hj1_bd, hbad_split, hbad_t1, hbad_t2, hbad_t3, hcomb]
    exact htot_hi.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ## 2. Instantiation at `θ = 0`: Exact Stationary Identity & Uniform KL Regularity -/

/-- At `θ = 0`, `twistedStepChar 0 = 1`. -/
theorem twistedStepChar_zero : twistedStepChar 0 = 1 := by
  unfold twistedStepChar; simp; norm_num

/-- At `θ = 0` (`1 ≤ s`), `syrTwistedDist s 0` equals `(stationarySyracuseMeasure s : ZMod (3^s) → ℂ)`. -/
theorem syrTwistedDist_zero_eq_stationarySyracuseMeasure (s : ℕ) (hs : 1 ≤ s) (w : ZMod (3 ^ s)) :
    syrTwistedDist s 0 w = (stationarySyracuseMeasure s w : ℂ) := by
  have := neZero_three_pow s
  let p_iter : ZMod (3 ^ s) → ℝ := fun u =>
    geomRealTupleExpect s (fun l => if syracIterOffset (halfMod3Pow s) l = u then 1 else 0)
  have htw_eq : ∀ u : ZMod (3 ^ s), syrTwistedDist s 0 u = (p_iter u : ℂ) := fun u => by
    unfold syrTwistedDist
    refine (geomTupleExpect_congr_len s _
      (fun l => ((if syracIterOffset (halfMod3Pow s) l = u then (1 : ℝ) else 0 : ℝ) : ℂ))
      fun _ _ _ => by split_ifs <;> simp).trans ?_
    exact geomTupleExpect_ofReal s 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num
  rw [htw_eq w]; congr 1
  have hp_sum : ∑ u : ZMod (3 ^ s), p_iter u = 1 := by
    dsimp [p_iter]
    rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ s 1 (by norm_num) _
      (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
    have h1 : (fun l => ∑ u : ZMod (3 ^ s),
        if syracIterOffset (halfMod3Pow s) l = u then (1 : ℝ) else 0) = fun _ => 1 :=
      funext fun _ => by rw [Finset.sum_ite_eq Finset.univ]; simp
    rw [h1, geomRealTupleExpect_const_one]
  have hstat_prob := stationarySyracuseMeasure_prob s
  obtain ⟨C_poly, _, hCp⟩ := exp_mul_poly_le_const (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num) s
  have hdiff_le : ∀ M : ℕ, |p_iter w - stationarySyracuseMeasure s w| ≤
      ((s : ℝ) * C_poly) * (2 / 3 : ℝ) ^ M := by
    intro M
    let d_M : ZMod (3 ^ s) → ℝ := fun u =>
      ∑ ks ∈ posTuplesLe s M, if foldSyrZMod s ks 0 = u then (1 / 2 : ℝ) ^ ks.sum else 0
    have hd_stat : ∀ u, d_M u ≤ stationarySyracuseMeasure s u :=
      fun u => stationarySyracuseMeasure_ge_posTuplesLe s M hs u
    have hd_iter : ∀ u, d_M u ≤ p_iter u := by
      intro u
      have hrev : d_M u = ∑ l ∈ posTuplesLe s M,
          if syracIterOffset (halfMod3Pow s) l = u then (1 / 2 : ℝ) ^ l.sum else 0 := by
        dsimp [d_M]
        refine Finset.sum_nbij' List.reverse List.reverse
          (fun ks hks => by
            rw [posTuplesLe_mem_iff] at hks ⊢
            exact ⟨by simp [hks.1], fun c hc => hks.2.1 c (List.mem_reverse.mp hc), by simp [hks.2.2]⟩)
          (fun l hl => by
            rw [posTuplesLe_mem_iff] at hl ⊢
            exact ⟨by simp [hl.1], fun c hc => hl.2.1 c (List.mem_reverse.mp hc), by simp [hl.2.2]⟩)
          (fun _ _ => List.reverse_reverse _) (fun _ _ => List.reverse_reverse _)
          (fun ks hks => by
            rw [posTuplesLe_mem_iff] at hks
            rw [foldSyrZMod_zero_eq_syracIterOffset_reverse s ks hks.2.1, List.sum_reverse])
      have hS_split : (∑ l ∈ posTuplesLe s M,
          if syracIterOffset (halfMod3Pow s) l = u then (1 / 2 : ℝ) ^ l.sum else 0) =
          ∑ S ∈ Finset.range (M + 1),
            (((boundedTuples M s).filter (fun l => l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = u)).card : ℝ) *
              (1 / 2 : ℝ) ^ S := by
        have hset : (posTuplesLe s M).filter (fun l => syracIterOffset (halfMod3Pow s) l = u) =
            (Finset.range (M + 1)).biUnion fun S =>
              (boundedTuples M s).filter (fun l => l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = u) := by
          ext l
          simp only [Finset.mem_filter, posTuplesLe_mem_iff, Finset.mem_biUnion, Finset.mem_range,
            mem_boundedTuples_iff]
          constructor
          · rintro ⟨⟨hlen, hpos, hsum⟩, hoff⟩
            exact ⟨l.sum, by omega, ⟨hlen, fun a ha => ⟨hpos a ha, (nat_le_list_sum ha).trans hsum⟩⟩, rfl, hoff⟩
          · rintro ⟨S, hSM, ⟨hlen, hbd⟩, rfl, hoff⟩
            exact ⟨⟨hlen, fun a ha => (hbd a ha).1, by omega⟩, hoff⟩
        rw [← Finset.sum_filter, hset, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_congr rfl (fun l hl => show (1 / 2 : ℝ) ^ l.sum = (1 / 2 : ℝ) ^ S by
            rw [(Finset.mem_filter.mp hl).2.1]), Finset.sum_const, nsmul_eq_mul]
        · intro S₁ _ S₂ _ hne
          refine Finset.disjoint_left.mpr fun l h1 h2 => ?_
          exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      have hterm_re : ∀ S ∈ Finset.range (M + 1),
          (((boundedTuples M s).filter (fun l => l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = u)).card : ℝ) *
            (1 / 2 : ℝ) ^ S =
          geomRealTupleExpect s (fun l => if l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = u then 1 else 0) := by
        intro S hS
        have hc := congrArg Complex.re (geomTupleExpect_eq_finset_sum_of_sum_eq s S M
          (by have := Finset.mem_range.mp hS; omega)
          (fun l => syracIterOffset (halfMod3Pow s) l = u))
        have hof := congrArg Complex.re (geomTupleExpect_ofReal s 1 (by norm_num)
          (fun l => if l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = u then (1 : ℝ) else 0)
          (fun _ _ _ => by split_ifs <;> norm_num))
        simp only [Complex.ofReal_re] at hof
        have hcon : geomTupleExpect s
            (fun l => if l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = u then (1 : ℂ) else 0) =
            geomTupleExpect s (fun l => ((if l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = u
              then (1 : ℝ) else 0 : ℝ) : ℂ)) :=
          geomTupleExpect_congr_len s _ _ fun _ _ _ => by split_ifs <;> simp
        rw [hcon] at hc
        have hrhs_re : ((((boundedTuples M s).filter
            (fun l => l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = u)).card : ℂ) *
            (1 / 2 : ℂ) ^ S).re =
            (((boundedTuples M s).filter
              (fun l => l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = u)).card : ℝ) *
              (1 / 2 : ℝ) ^ S := by
          have hcast : ((((boundedTuples M s).filter
              (fun l => l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = u)).card : ℂ) *
              (1 / 2 : ℂ) ^ S) =
              (((((boundedTuples M s).filter
                (fun l => l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = u)).card : ℝ) *
                (1 / 2 : ℝ) ^ S : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast, Complex.ofReal_re]
        linarith
      rw [hrev, hS_split, Finset.sum_congr rfl hterm_re,
        ← geomRealTupleExpect_finset_sum_of_bd (Finset.range (M + 1)) s 1 (by norm_num) _
          (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
      refine geomRealTupleExpect_mono_of_bd s 1 (by norm_num) _ _
        (fun l _ _ => ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num, ?_⟩)
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun l _ _ => ?_)
      · by_cases hlu : syracIterOffset (halfMod3Pow s) l = u
        · by_cases hlM : l.sum ∈ Finset.range (M + 1)
          · have h1 : ∀ S, (if l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = u then (1 : ℝ) else 0) =
                if S = l.sum then 1 else 0 := fun _ => by simp [hlu, eq_comm]
            simp_rw [h1]; rw [Finset.sum_ite_eq' (Finset.range (M + 1))]; simp [hlM]
          · simp [hlu, hlM]
        · simp [hlu]
      · by_cases hlu : syracIterOffset (halfMod3Pow s) l = u
        · simp only [hlu, ↓reduceIte]
          by_cases hlM : l.sum ∈ Finset.range (M + 1)
          · have h1 : ∀ S, (if l.sum = S ∧ True then (1 : ℝ) else 0) = if S = l.sum then 1 else 0 :=
              fun _ => by simp [eq_comm]
            simp_rw [h1]; rw [Finset.sum_ite_eq' (Finset.range (M + 1))]; simp [hlM]
          · simp [hlM]
        · simp [hlu]
    have hsum_dM : 1 - ∑ u : ZMod (3 ^ s), d_M u ≤ ((s : ℝ) * C_poly) * (2 / 3 : ℝ) ^ M := by
      have htot : ∑ u : ZMod (3 ^ s), d_M u = ∑ ks ∈ posTuplesLe s M, (1 / 2 : ℝ) ^ ks.sum := by
        dsimp [d_M]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ks _ => ?_
        rw [Finset.sum_ite_eq Finset.univ (foldSyrZMod s ks 0)]; simp
      rw [htot, posTuplesLe_sum_weight s M]
      have hchoose_sum : ∑ j ∈ Finset.range s, (Nat.choose M j : ℝ) ≤
          (s : ℝ) * ((M + 1 : ℕ) : ℝ) ^ s := by
        calc ∑ j ∈ Finset.range s, (Nat.choose M j : ℝ)
            ≤ ∑ _j ∈ Finset.range s, ((M + 1 : ℕ) : ℝ) ^ s := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_le : j ≤ s := (Finset.mem_range.mp hj).le
              have hc1 : Nat.choose M j ≤ (M + 1) ^ j :=
                (choose_le_pow_nat M j).trans (Nat.pow_le_pow_left (Nat.le_succ M) j)
              exact_mod_cast hc1.trans (Nat.pow_le_pow_right (by omega) hj_le)
          _ = (s : ℝ) * ((M + 1 : ℕ) : ℝ) ^ s := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hhalf_split : (1 / 2 : ℝ) ^ M = (3 / 4 : ℝ) ^ M * (2 / 3 : ℝ) ^ M := by
        rw [← mul_pow]; norm_num
      calc (1 / 2 : ℝ) ^ M * ∑ j ∈ Finset.range s, (Nat.choose M j : ℝ)
          ≤ ((3 / 4 : ℝ) ^ M * (2 / 3 : ℝ) ^ M) * ((s : ℝ) * ((M + 1 : ℕ) : ℝ) ^ s) := by
            rw [← hhalf_split]; exact mul_le_mul_of_nonneg_left hchoose_sum (by positivity)
        _ = (s : ℝ) * (((M + 1 : ℕ) : ℝ) ^ s * (3 / 4 : ℝ) ^ M) * (2 / 3 : ℝ) ^ M := by ring
        _ ≤ ((s : ℝ) * C_poly) * (2 / 3 : ℝ) ^ M :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hCp M) (by positivity)) (by positivity)
    have hp_sub : p_iter w - d_M w ≤ 1 - ∑ u : ZMod (3 ^ s), d_M u := by
      have hle := Finset.single_le_sum (s := Finset.univ)
        (f := fun u => p_iter u - d_M u) (fun u _ => sub_nonneg.mpr (hd_iter u)) (Finset.mem_univ w)
      rwa [Finset.sum_sub_distrib, hp_sum] at hle
    have hq_sub : stationarySyracuseMeasure s w - d_M w ≤ 1 - ∑ u : ZMod (3 ^ s), d_M u := by
      have hle := Finset.single_le_sum (s := Finset.univ)
        (f := fun u => stationarySyracuseMeasure s u - d_M u)
        (fun u _ => sub_nonneg.mpr (hd_stat u)) (Finset.mem_univ w)
      rwa [Finset.sum_sub_distrib, hstat_prob.2] at hle
    have habs : |p_iter w - stationarySyracuseMeasure s w| ≤ 1 - ∑ u : ZMod (3 ^ s), d_M u := by
      rw [abs_le]; exact ⟨by linarith [hd_iter w, hq_sub], by linarith [hd_stat w, hp_sub]⟩
    exact habs.trans hsum_dM
  have htend : Filter.Tendsto (fun M : ℕ => ((s : ℝ) * C_poly) * (2 / 3 : ℝ) ^ M)
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (2 / 3 : ℝ) < 1)).const_mul ((s : ℝ) * C_poly)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto htend (Filter.Eventually.of_forall hdiff_le)))

/-- **Uniform `3`-Adic KL Regularity from Twisted Fourier Decay (`kl_regularity_of_twisted_fourier_decay`):**
    Instantiating `twisted_liftDiffC_l1_inv_sq_decay` at `θ = 0` immediately discharges the
    `tv_decay` hypothesis of `syracuse_three_adic_kl_uniform_bound_of_tv_decay`. -/
theorem kl_regularity_of_twisted_fourier_decay (hdec_all : AllLevelTwistedFourierDecay) :
    ∃ C_KL : ℝ, 0 < C_KL ∧
      ∀ s : ℕ, 1 ≤ s → syrUniformKL s (stationarySyracuseMeasure s) ≤ C_KL := by
  obtain ⟨C_step, hCs_pos, hstep⟩ := twisted_liftDiffC_l1_inv_sq_decay hdec_all
  refine ⟨Real.log 3 + 6 * C_step, by positivity, ?_⟩
  have htv : ∀ k : ℕ, 1 ≤ k →
      ∑ w : ZMod (3 ^ (k + 1)),
        |stationarySyracuseMeasure (k + 1) w -
          (1 / 3 : ℝ) * stationarySyracuseMeasure k
            (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) w)| ≤
        C_step / ((k : ℝ) ^ 2) := by
    intro k hk
    have := neZero_three_pow (k + 1)
    have h0 := hstep 0 k
    rw [twistedStepChar_zero, mul_one] at h0
    have hpt : ∀ w : ZMod (3 ^ (k + 1)),
        |stationarySyracuseMeasure (k + 1) w -
          (1 / 3 : ℝ) * stationarySyracuseMeasure k
            (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) w)| =
        ‖syrTwistedDist (k + 1) 0 w -
          (1 / 3 : ℂ) * syrTwistedDist k 0 (projMod3Pow (k + 1) k (Nat.le_succ k) w)‖ := by
      intro w
      rw [syrTwistedDist_zero_eq_stationarySyracuseMeasure (k + 1) (by omega),
        syrTwistedDist_zero_eq_stationarySyracuseMeasure k hk]
      unfold projMod3Pow
      have hcast : ((stationarySyracuseMeasure (k + 1) w : ℂ) -
          (1 / 3 : ℂ) * (stationarySyracuseMeasure k
            (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) w) : ℂ)) =
          ((stationarySyracuseMeasure (k + 1) w -
            (1 / 3 : ℝ) * stationarySyracuseMeasure k
              (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) w) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [hpt]
    have hsq : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ k) 2
    exact h0.trans (div_le_div_of_nonneg_left hCs_pos.le (by positivity) hsq)
  have hkl := (syracuse_three_adic_kl_uniform_bound_of_tv_decay C_step hCs_pos.le htv).1
  exact fun s hs => (hkl s hs).2

end
end PostTaoBridge.TwistedSection6StepDecay

/- APAF Bioinformatics | TwistedSection6StepDecay.lean | Approved | 2026-12-07 -/
