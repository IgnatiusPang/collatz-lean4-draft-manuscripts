/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ChernoffDiscretePMF
import CollatzAnalytic.ChernoffExpTail
import CollatzAnalytic.Section7PascalCore
import CollatzAnalytic.Section7HoldPMF
import CollatzAnalytic.Section7StopProcess
import CollatzAnalytic.Section7StopTailBounds

/-!
# `CollatzAnalytic.Section7StopLemma77`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology
noncomputable section
open Classical

private theorem tao_lemma_7_7_pointwise_aux :
    ∃ c_pt C_pt : ℝ, 0 < c_pt ∧ 0 < C_pt ∧ ∀ (r : ℕ) (v : Fin 2 → ℤ),
      stopAt r v ≤
        C_pt * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
          taoG r (c_pt * |(v 1 : ℝ) - 4 * (r : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (r : ℝ)|) := by
  obtain ⟨c_mgf, C_mgf, hcm_pos, hCm_pos, _⟩ := stopAt_drift_chernoff
  obtain ⟨c_h, C_h, hch_pos, hCh_pos, hhold_pt, _⟩ := tao_lemma_7_6_hold
  set c₀ : ℝ := Real.log (25 / 24) / 2
  set C₀ : ℝ := (1 / 4 : ℝ) * (25 / 24 : ℝ) ^ 3
  have hc₀_pos : 0 < c₀ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  set c_w : ℝ := min (c_h / 40) (min (c₀ / 96) (min (c₀ / 80) (Real.sqrt (c₀ / (16 * (25 * C_mgf + 1))))))
  have hcw_pos : 0 < c_w := by
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))))
  obtain ⟨C_Ico, hCI_pos, hIco⟩ := sum_Ico_m_inv_taoG_le (c := c_h / 2) (by positivity)
  obtain ⟨C_q, hCq_pos, hquad_m⟩ := centered_mgf_quad_bound holdPMF_isDiscretePMF holdPMF_hasExpTail
  set c_s : ℝ := min (c₀ / 80) (Real.sqrt (c₀ / (16 * (25 * C_q + 1))))
  have hcs_pos : 0 < c_s := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  set c_pt : ℝ := min c_w (c_s / 2)
  have hcpt_pos : 0 < c_pt := lt_min hcw_pos (half_pos hcs_pos)
  have hcpt_le_cw : c_pt ≤ c_w := min_le_left _ _
  have hcpt_le_cs2 : c_pt ≤ c_s / 2 := min_le_right _ _
  have hcpt_le_ch40 : c_pt ≤ c_h / 40 := le_trans hcpt_le_cw (min_le_left _ _)
  have hcpt_le_c096 : c_pt ≤ c₀ / 96 := le_trans hcpt_le_cw (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr_exp_bd : ∀ a : ℝ, 0 < a → ∃ C_a : ℝ, 0 < C_a ∧
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) * Real.exp (-a * (r : ℝ)) ≤ C_a * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro a ha
    refine ⟨(2 / a) ^ 2, by positivity, fun r hr1 => ?_⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hpoly : (a * (r : ℝ)) ^ 2 / 2 ≤ Real.exp (a * (r : ℝ)) := by
      have h2 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a * (r : ℝ)) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_one, Nat.cast_ofNat, div_one] at h2
      nlinarith only [h2, ha, hr_pos]
    have hinv : Real.exp (-a * (r : ℝ)) ≤ 2 / (a ^ 2 * (r : ℝ) ^ 2) := by
      rw [show -a * (r : ℝ) = -(a * (r : ℝ)) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
      calc
        (Real.exp (a * (r : ℝ)))⁻¹ * (a ^ 2 * (r : ℝ) ^ 2)
          ≤ (Real.exp (a * (r : ℝ)))⁻¹ * (2 * Real.exp (a * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left (by nlinarith [hpoly]) (by positivity)
        _ = 2 := by field_simp [(Real.exp_pos _).ne']
    have hinv2 : (r : ℝ)⁻¹ ≤ (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hr_pow : (1 : ℝ) ≤ (r : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast hr1) (by norm_num)
      rw [Real.rpow_neg hr_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hr_pos _)
        ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr1) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _))
    have hmax : max (r : ℝ) 1 = (r : ℝ) := max_eq_left (by exact_mod_cast hr1)
    rw [hmax]
    calc
      (r : ℝ) * Real.exp (-a * (r : ℝ)) ≤ (r : ℝ) * (2 / (a ^ 2 * (r : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hinv hr_pos.le
      _ = (2 / a ^ 2) * (r : ℝ)⁻¹ := by field_simp [hr_pos.ne']
      _ ≤ (2 / a) ^ 2 * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hle_a : 2 / a ^ 2 ≤ (2 / a) ^ 2 := by rw [div_pow]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg a)
        exact mul_le_mul hle_a hinv2 (by positivity) (by positivity)
  obtain ⟨C_e0, hCe0_pos, hCe0⟩ := hr_exp_bd (c₀ / 4) (by positivity)
  obtain ⟨C_e1, hCe1_pos, hCe1⟩ := hr_exp_bd (c₀ / 16) (by positivity)
  have hz_summable : Summable (fun z : Fin 2 → ℤ => Real.exp (-(c₀ / 8) * intVecL2Norm z)) :=
    summable_exp_neg_intVecL2Norm (c := c₀ / 8) (by positivity)
  set C_zsum : ℝ := ∑' z : Fin 2 → ℤ, Real.exp (-(c₀ / 8) * intVecL2Norm z)
  have hCz_nn : 0 ≤ C_zsum := tsum_nonneg fun _ => (Real.exp_pos _).le
  set C_pt : ℝ := max 1 (C₀ * C_e0 + 2 * C₀ * C_e1 + 2 * C_h * C_Ico * C₀ * C_zsum)
  have hCpt_pos : 0 < C_pt := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact ⟨c_pt, C_pt, hcpt_pos, hCpt_pos, fun r v => by
    by_cases hsv : stopAt r v = 0
    · rw [hsv]
      exact mul_nonneg (mul_nonneg (mul_nonneg hCpt_pos.le (Real.rpow_nonneg (by positivity) _)) (taoG_nonneg _ _))
        (Real.exp_pos _).le
    have hv0 : (r : ℤ) ≤ v 0 := stopAt_support_ge hsv
    cases r with
    | zero =>
      have hv_eq : v = 0 := by
        by_contra hne
        unfold stopAt at hsv; simp [hne] at hsv
      subst hv_eq
      have h1 : (1 : ℝ) ≤ C_pt := le_max_left _ _
      have htg0 : taoG 0 (c_pt * |((0 : Fin 2 → ℤ) 1 : ℝ) - 4 * ((0 : ℕ) : ℝ)|) = 1 := by simp [taoG]
      have hexp0 : Real.exp (-c_pt * |((0 : Fin 2 → ℤ) 0 : ℝ) - ((0 : ℕ) : ℝ)|) = 1 := by simp
      have hst0 : stopAt 0 (0 : Fin 2 → ℤ) = 1 := by simp [stopAt]
      have hmax0 : (max ((0 : ℕ) : ℝ) 1) ^ (-(1 / 2 : ℝ)) = 1 := by simp
      rw [hst0, hmax0, htg0, hexp0, mul_one, mul_one, mul_one]
      exact h1
    | succ r =>
      set R : ℕ := r + 1
      have hR1 : 1 ≤ R := by omega
      have hmax : max (R : ℝ) 1 = (R : ℝ) := max_eq_left (by exact_mod_cast hR1)
      have htg_exp : ∀ x : ℝ, 0 ≤ x → Real.exp (-c_pt * x) ≤ taoG R (c_pt * x) := fun x hx => by
        unfold taoG
        rw [if_neg (by omega : R ≠ 0), abs_of_nonneg (mul_nonneg hcpt_pos.le hx),
          show -c_pt * x = -(c_pt * x) by ring]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
      have hstop_val : stopAt R v =
          (∑' w : Fin 2 → ℤ, stopPre 0 R w * holdPMF (v - w)) +
            ∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) := by
        have hdef : stopAt R v = if (R : ℤ) ≤ v 0 then
            ∑ m ∈ Finset.range R, ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) else 0 := by
          dsimp [R, stopAt]
        rw [hdef, if_pos hv0, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hR1]
      -- Case `m = 0`:
      have hm0_val : ∑' w : Fin 2 → ℤ, stopPre 0 R w * holdPMF (v - w) = holdPMF v := by
        have hfn : (fun w : Fin 2 → ℤ => stopPre 0 R w * holdPMF (v - w)) =
            fun w => if w = 0 then holdPMF v else 0 := by
          ext w; unfold stopPre; by_cases hw : w = 0 <;> simp [hw, hR1]
        rw [hfn, tsum_ite_eq]
      have hm0_bd : holdPMF v ≤
          C₀ * C_e0 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
        have hht := holdPMF_hasExpTail.2.2 v
        have hnorm_R : (R : ℝ) ≤ intVecL2Norm v := by
          have : |(v 0 : ℝ)| ≤ intVecL2Norm v := abs_coord_le_vecL2Norm _ 0
          have hv0r : (R : ℝ) ≤ (v 0 : ℝ) := by exact_mod_cast hv0
          exact le_trans (le_trans hv0r (le_abs_self _)) this
        have hnorm_v0 : |(v 0 : ℝ) - (R : ℝ)| ≤ intVecL2Norm v := by
          have h0_nn : |(v 0 : ℝ)| ≤ intVecL2Norm v := abs_coord_le_vecL2Norm _ 0
          have hv0r : (R : ℝ) ≤ (v 0 : ℝ) := by exact_mod_cast hv0
          have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
          have hv0_nn : 0 ≤ (v 0 : ℝ) := le_trans hR_nn hv0r
          rw [abs_of_nonneg (sub_nonneg.mpr hv0r)]
          rw [abs_of_nonneg hv0_nn] at h0_nn
          linarith only [hv0r, hR_nn, h0_nn]
        have hnorm_v1 : |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ 5 * intVecL2Norm v := by
          have h1 : |(v 1 : ℝ)| ≤ intVecL2Norm v := abs_coord_le_vecL2Norm _ 1
          have htri : |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ |(v 1 : ℝ)| + 4 * (R : ℝ) := by
            simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (R : ℝ))] using abs_sub (v 1 : ℝ) (4 * (R : ℝ))
          linarith only [h1, htri, hnorm_R]
        have hexp_split : Real.exp (-c₀ * intVecL2Norm v) ≤
            Real.exp (-(c₀ / 4) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hc1 : c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ (c₀ / 2) * intVecL2Norm v := by
            have hca : c_pt ≤ c₀ / 10 := hcpt_le_c096.trans (by linarith only [hc₀_pos])
            exact (mul_le_mul hca hnorm_v1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have hc2 : c_pt * |(v 0 : ℝ) - (R : ℝ)| ≤ (c₀ / 4) * intVecL2Norm v := by
            have hcb : c_pt ≤ c₀ / 4 := hcpt_le_c096.trans (by linarith only [hc₀_pos])
            exact mul_le_mul hcb hnorm_v0 (abs_nonneg _) (by positivity)
          have hc3 : (c₀ / 4) * (R : ℝ) ≤ (c₀ / 4) * intVecL2Norm v :=
            mul_le_mul_of_nonneg_left hnorm_R (by positivity)
          linarith only [hc1, hc2, hc3]
        have hR1_le : Real.exp (-(c₀ / 4) * (R : ℝ)) ≤ C_e0 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have hce := hCe0 R hR1
          have h1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
          have hle1 : Real.exp (-(c₀ / 4) * (R : ℝ)) ≤ (R : ℝ) * Real.exp (-(c₀ / 4) * (R : ℝ)) :=
            le_mul_of_one_le_left (Real.exp_pos _).le h1R
          exact hle1.trans (hce.trans_eq (by rw [hmax]))
        calc
          holdPMF v ≤ C₀ * Real.exp (-c₀ * intVecL2Norm v) := hht
          _ ≤ C₀ * (Real.exp (-(c₀ / 4) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|)) :=
            mul_le_mul_of_nonneg_left hexp_split hC₀_pos.le
          _ ≤ C₀ * ((C_e0 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ))) * taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|)) := by
            refine mul_le_mul_of_nonneg_left ?_ hC₀_pos.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul hR1_le (htg_exp _ (abs_nonneg _)) (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le
          _ = C₀ * C_e0 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) * taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by ring
      -- Split `1 ≤ m < R` into `2 * w 0 < R` and `R ≤ 2 * w 0`:
      have hm_split : ∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) =
          (∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ, if 2 * w 0 < (R : ℤ) then stopPre m R w * holdPMF (v - w) else 0) +
          (∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ, if (R : ℤ) ≤ 2 * w 0 then stopPre m R w * holdPMF (v - w) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hs_all : Summable (fun w : Fin 2 → ℤ => stopPre m R w * holdPMF (v - w)) :=
          Summable.of_nonneg_of_le (fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _))
            (fun w => mul_le_of_le_one_right (stopPre_nonneg m R w)
              ((holdPMF_isDiscretePMF.summable.le_tsum (v - w) fun _ _ => holdPMF_nonneg _).trans_eq holdPMF_isDiscretePMF.tsum_eq_one))
            (stopPre_summable m R)
        have hs1 : Summable (fun w : Fin 2 → ℤ => if 2 * w 0 < (R : ℤ) then stopPre m R w * holdPMF (v - w) else 0) :=
          Summable.of_nonneg_of_le (fun w => by split_ifs; exact mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _); exact le_rfl)
            (fun w => by split_ifs; exact le_rfl; exact mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)) hs_all
        have hs2 : Summable (fun w : Fin 2 → ℤ => if (R : ℤ) ≤ 2 * w 0 then stopPre m R w * holdPMF (v - w) else 0) :=
          Summable.of_nonneg_of_le (fun w => by split_ifs; exact mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _); exact le_rfl)
            (fun w => by split_ifs; exact le_rfl; exact mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)) hs_all
        rw [← hs1.tsum_add hs2]
        refine tsum_congr fun w => ?_
        by_cases h : 2 * w 0 < (R : ℤ)
        · rw [if_pos h, if_neg (by omega), add_zero]
        · rw [if_neg h, if_pos (by omega), zero_add]
      -- Subcase A: `2 * w 0 < R`
      have hlow_bd : (∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ, if 2 * w 0 < (R : ℤ) then stopPre m R w * holdPMF (v - w) else 0) ≤
          2 * C₀ * C_e1 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) :=
        tao_lemma_7_7_low_aux rfl rfl hc₀_pos hC₀_pos hcpt_pos hcs_pos hCq_pos hcpt_le_cs2 hcpt_le_c096
          (min_le_left _ _) (min_le_right _ _) hquad_m hCe1 hR1 hv0 htg_exp
      -- Subcase B: `R ≤ 2 * w 0`
      have hhigh_bd : (∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ, if (R : ℤ) ≤ 2 * w 0 then stopPre m R w * holdPMF (v - w) else 0) ≤
          2 * C_h * C_Ico * C₀ * C_zsum * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
        let G_z : ℕ → (Fin 2 → ℤ) → ℝ := fun m z =>
          if (R : ℤ) ≤ 2 * (v - z) 0 ∧ (v - z) 0 < (R : ℤ) then
            stopPre m R (v - z) * holdPMF z
          else 0
        have hreindex_m : ∀ m ∈ Finset.Ico 1 R,
            (∑' w : Fin 2 → ℤ, if (R : ℤ) ≤ 2 * w 0 then stopPre m R w * holdPMF (v - w) else 0) =
              ∑' z : Fin 2 → ℤ, G_z m z := by
          intro m _
          let e_sub : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
            ⟨fun z => v - z, fun w => v - w, fun _ => by simp, fun _ => by simp⟩
          rw [← e_sub.tsum_eq]
          refine tsum_congr fun z => ?_
          dsimp [e_sub, G_z]
          rw [show v - (v - z) = z by simp]
          by_cases hs : stopPre m R (v - z) = 0
          · simp [hs]
          · have hlt : v 0 - z 0 < (R : ℤ) := by simpa using (stopPre_support hs).2.1
            by_cases h1 : (R : ℤ) ≤ 2 * (v 0 - z 0) <;> simp [h1, hlt]
        have hG_sum : ∀ m : ℕ, Summable (G_z m) := fun m =>
          Summable.of_nonneg_of_le (fun z => by dsimp [G_z]; split_ifs; exact mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _); exact le_rfl)
            (fun z => by
              dsimp [G_z]; split_ifs
              · exact mul_le_of_le_one_left (holdPMF_nonneg z) (le_trans (stopPre_le_pmfConv _ _ _) (pmfConv_le_one holdPMF_isDiscretePMF _ _))
              · exact holdPMF_nonneg z)
            holdPMF_isDiscretePMF.summable
        have hswap : (∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ, if (R : ℤ) ≤ 2 * w 0 then stopPre m R w * holdPMF (v - w) else 0) =
            ∑' z : Fin 2 → ℤ, ∑ m ∈ Finset.Ico 1 R, G_z m z := by
          rw [Finset.sum_congr rfl hreindex_m, ← tsum_finset_sum' (Finset.Ico 1 R) fun m _ => hG_sum m]
        rw [hswap]
        have hz_pt : ∀ z : Fin 2 → ℤ,
            (∑ m ∈ Finset.Ico 1 R, G_z m z) ≤
              2 * C_h * C_Ico * C₀ * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
                Real.exp (-(c₀ / 8) * intVecL2Norm z) := by
          intro z
          by_cases hz_cond : (R : ℤ) ≤ 2 * (v - z) 0 ∧ (v - z) 0 < (R : ℤ)
          · have hhalf : (R : ℝ) / 2 ≤ ((v - z) 0 : ℝ) := by
              have h1 : (R : ℝ) ≤ 2 * ((v - z) 0 : ℝ) := by exact_mod_cast hz_cond.1
              linarith
            have hz0_ge : |(v 0 : ℝ) - (R : ℝ)| ≤ intVecL2Norm z := by
              have h0 : 0 ≤ (v 0 : ℝ) - (R : ℝ) := sub_nonneg.mpr (by exact_mod_cast hv0)
              have hz_ge : (v 0 : ℝ) - (R : ℝ) ≤ (z 0 : ℝ) := by
                have : (v - z) 0 < (R : ℤ) := hz_cond.2
                have h2 : v 0 - (R : ℤ) ≤ z 0 := by simp at this; omega
                exact_mod_cast h2
              rw [abs_of_nonneg h0]
              exact le_trans hz_ge (le_trans (le_abs_self _) (abs_coord_le_vecL2Norm _ 0))
            have hm_le_term : ∀ m ∈ Finset.Ico 1 R,
                G_z m z ≤ holdPMF z * (C_h * (m : ℝ)⁻¹ *
                  taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - 4 * (m : ℝ)|) *
                  taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)) := by
              intro m hm
              have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
              have hmR : m < R := (Finset.mem_Ico.mp hm).2
              dsimp [G_z]; rw [if_pos (by simpa using hz_cond), mul_comm (stopPre m R (v - z)) (holdPMF z)]
              refine mul_le_mul_of_nonneg_left ?_ (holdPMF_nonneg z)
              refine le_trans (stopPre_le_pmfConv m R (v - z)) (le_trans (hhold_pt m (v - z)) ?_)
              have hmax_m : (max (m : ℝ) 1) ^ (-(1 : ℝ)) = (m : ℝ)⁻¹ := by
                rw [max_eq_left (by exact_mod_cast hm1), Real.rpow_neg_one]
              rw [hmax_m]
              let dvec : Fin 2 → ℝ := fun i => ((v - z) i : ℝ) - (m : ℝ) * (if i = 0 then 4 else 16)
              have hnorm0 : |((v - z) 0 : ℝ) - 4 * (m : ℝ)| ≤ vecL2Norm dvec := by
                simpa [dvec, mul_comm] using abs_coord_le_vecL2Norm dvec 0
              have hnorm1 : |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)| ≤ 5 * vecL2Norm dvec := by
                have hA : |((v - z) 1 : ℝ) - 16 * (m : ℝ)| ≤ vecL2Norm dvec := by
                  simpa [dvec, mul_comm] using abs_coord_le_vecL2Norm dvec 1
                have heq : ((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ) =
                    (((v - z) 1 : ℝ) - 16 * (m : ℝ)) - 4 * (((v - z) 0 : ℝ) - 4 * (m : ℝ)) := by ring
                rw [heq]
                have hsub := abs_sub (((v - z) 1 : ℝ) - 16 * (m : ℝ)) (4 * (((v - z) 0 : ℝ) - 4 * (m : ℝ)))
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hsub
                linarith
              have htg_prod := taoG_le_mul_of_max_le m
                ((c_h / 2) * |((v - z) 0 : ℝ) - 4 * (m : ℝ)|)
                ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)
                ((c_h / 2) * vecL2Norm dvec)
                (by rw [abs_of_nonneg (by positivity)]; nlinarith [hch_pos])
                (by rw [abs_of_nonneg (by positivity)]; nlinarith [hch_pos])
              have hmono_a : taoG m (c_h * vecL2Norm dvec) ≤ taoG m (2 * ((c_h / 2) * vecL2Norm dvec)) :=
                taoG_mono_abs (by rw [show 2 * ((c_h / 2) * vecL2Norm dvec) = c_h * vecL2Norm dvec by ring])
              have hmono_y : taoG m ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) ≤
                  taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) :=
                taoG_mono_scale hm1 hmR.le _
              calc
                C_h * (m : ℝ)⁻¹ * taoG m (c_h * vecL2Norm dvec)
                  ≤ C_h * (m : ℝ)⁻¹ * (taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - 4 * (m : ℝ)|) *
                      taoG m ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)) :=
                    mul_le_mul_of_nonneg_left (le_trans hmono_a htg_prod) (by positivity)
                _ ≤ C_h * (m : ℝ)⁻¹ * (taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - 4 * (m : ℝ)|) *
                      taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono_y (taoG_nonneg _ _)) (by positivity)
                _ = C_h * (m : ℝ)⁻¹ * taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - 4 * (m : ℝ)|) *
                      taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) := by ring
            have hsum_Ico := hIco R ((v - z) 0 : ℝ) hR1 hhalf
            have hsum_m : ∑ m ∈ Finset.Ico 1 R, G_z m z ≤
                holdPMF z * C_h * C_Ico * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                  taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) := by
              refine le_trans (Finset.sum_le_sum hm_le_term) ?_
              have hfac : ∀ m ∈ Finset.Ico 1 R,
                  holdPMF z * (C_h * (m : ℝ)⁻¹ * taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - 4 * (m : ℝ)|) *
                    taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)) =
                    (holdPMF z * C_h * taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)) *
                      ((m : ℝ)⁻¹ * taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - 4 * (m : ℝ)|)) := fun m _ => by ring
              rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
              calc
                (holdPMF z * C_h * taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)) *
                    ∑ m ∈ Finset.Ico 1 R, (m : ℝ)⁻¹ * taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - 4 * (m : ℝ)|)
                  ≤ (holdPMF z * C_h * taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)) *
                      (C_Ico * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ))) :=
                    mul_le_mul_of_nonneg_left hsum_Ico (mul_nonneg (mul_nonneg (holdPMF_nonneg z) hCh_pos.le) (taoG_nonneg _ _))
                _ = holdPMF z * C_h * C_Ico * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                      taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) := by ring
            have hhold_z := holdPMF_hasExpTail.2.2 z
            have htg_shift : Real.exp (-(c₀ / 4) * intVecL2Norm z) *
                taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) ≤
                2 * taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) := by
              by_cases hz_v1 : |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ 12 * intVecL2Norm z
              · have h1 : Real.exp (-(c₀ / 4) * intVecL2Norm z) ≤ Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) := by
                  refine Real.exp_le_exp.mpr ?_
                  have hc48 : c_pt ≤ c₀ / 48 := le_trans hcpt_le_c096 (by linarith only [hc₀_pos])
                  have h1a : c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ (c₀ / 48) * (12 * intVecL2Norm z) :=
                    mul_le_mul hc48 hz_v1 (abs_nonneg _) (by positivity)
                  linarith only [h1a]
                have htg_le2 : taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) ≤ 2 := by
                  unfold taoG; rw [if_neg (by omega : R ≠ 0)]
                  have ha1 : -(((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) ^ 2 / (R : ℝ)) ≤ 0 :=
                    neg_nonpos.mpr (by positivity)
                  have ha2 : -abs ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) ≤ 0 :=
                    neg_nonpos.mpr (abs_nonneg _)
                  linarith only [Real.exp_le_one_iff.mpr ha1, Real.exp_le_one_iff.mpr ha2]
                have h2 := htg_exp |(v 1 : ℝ) - 4 * (R : ℝ)| (abs_nonneg _)
                calc
                  Real.exp (-(c₀ / 4) * intVecL2Norm z) * taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)
                    ≤ taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * 2 :=
                      mul_le_mul (le_trans h1 h2) htg_le2 (taoG_nonneg _ _) (taoG_nonneg _ _)
                  _ = 2 * taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) := mul_comm _ _
              · have hgt : 12 * intVecL2Norm z < |(v 1 : ℝ) - 4 * (R : ℝ)| := lt_of_not_ge hz_v1
                have hz0_n : |(z 0 : ℝ)| ≤ intVecL2Norm z := abs_coord_le_vecL2Norm _ 0
                have hz1_n : |(z 1 : ℝ)| ≤ intVecL2Norm z := abs_coord_le_vecL2Norm _ 1
                have htri : |(v 1 : ℝ) - 4 * (R : ℝ)| ≤
                    |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)| + |(z 1 : ℝ)| + 4 * |(z 0 : ℝ)| + 4 * |(v 0 : ℝ) - (R : ℝ)| := by
                  have heq : (v 1 : ℝ) - 4 * (R : ℝ) =
                      (((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)) + (z 1 : ℝ) - 4 * (z 0 : ℝ) + 4 * ((v 0 : ℝ) - (R : ℝ)) := by
                    simp; ring
                  rw [heq]
                  have h1 := abs_add_le ((((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)) + (z 1 : ℝ) - 4 * (z 0 : ℝ)) (4 * ((v 0 : ℝ) - (R : ℝ)))
                  have h2 := abs_sub ((((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)) + (z 1 : ℝ)) (4 * (z 0 : ℝ))
                  have h3 := abs_add_le (((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)) (z 1 : ℝ)
                  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h1 h2
                  linarith only [h1, h2, h3]
                have h4th : |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ 4 * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)| := by
                  linarith only [hgt, hz0_n, hz1_n, hz0_ge, htri]
                have hmono := taoG_mono_abs (n := R)
                  (y := c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|)
                  (x := (c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)
                  (by
                    rw [abs_of_nonneg (mul_nonneg hcpt_pos.le (abs_nonneg _)),
                      abs_of_nonneg (mul_nonneg (div_nonneg hch_pos.le (by norm_num)) (abs_nonneg _))]
                    have ha := mul_le_mul_of_nonneg_left h4th hcpt_pos.le
                    have hb : c_pt * (4 * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) =
                        (4 * c_pt) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)| := by ring
                    have hc4 : 4 * c_pt ≤ c_h / 10 := by linarith only [hcpt_le_ch40]
                    rw [hb] at ha
                    exact ha.trans (mul_le_mul_of_nonneg_right hc4 (abs_nonneg _)))
                have hexp1 : Real.exp (-(c₀ / 4) * intVecL2Norm z) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc₀_pos])
                    (vecL2Norm_nonneg (fun i => (z i : ℝ))))
                linarith only [mul_le_mul hexp1 hmono (taoG_nonneg _ _) zero_le_one,
                  taoG_nonneg R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|)]
            have hz_exp_rem : Real.exp (-(3 * c₀ / 4) * intVecL2Norm z) ≤
                Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) * Real.exp (-(c₀ / 8) * intVecL2Norm z) := by
              rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have hc3 : c_pt ≤ c₀ / 2 := le_trans hcpt_le_c096 (by linarith only [hc₀_pos])
              have hzm : c_pt * |(v 0 : ℝ) - (R : ℝ)| ≤ (c₀ / 2) * intVecL2Norm z :=
                mul_le_mul hc3 hz0_ge (abs_nonneg _) (div_nonneg hc₀_pos.le (by norm_num))
              have h58 : (c₀ / 2) * intVecL2Norm z + (c₀ / 8) * intVecL2Norm z =
                  (5 * c₀ / 8) * intVecL2Norm z := by ring
              have h34 : (5 * c₀ / 8) * intVecL2Norm z ≤ (3 * c₀ / 4) * intVecL2Norm z :=
                mul_le_mul_of_nonneg_right (by linarith only [hc₀_pos]) (vecL2Norm_nonneg _)
              linarith only [hzm, h58, h34]
            calc
              ∑ m ∈ Finset.Ico 1 R, G_z m z
                ≤ holdPMF z * C_h * C_Ico * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                    taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) := hsum_m
              _ ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm z)) * C_h * C_Ico * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                    taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) := by
                  refine mul_le_mul_of_nonneg_right ?_ (taoG_nonneg _ _)
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhold_z hCh_pos.le) hCI_pos.le)
                    (Real.rpow_nonneg (by positivity) _)
              _ = C_h * C_Ico * C₀ * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                    (Real.exp (-(c₀ / 4) * intVecL2Norm z) * taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)) *
                    Real.exp (-(3 * c₀ / 4) * intVecL2Norm z) := by
                  have hex : Real.exp (-c₀ * intVecL2Norm z) =
                      Real.exp (-(c₀ / 4) * intVecL2Norm z) * Real.exp (-(3 * c₀ / 4) * intVecL2Norm z) := by
                    rw [← Real.exp_add]; congr 1; ring
                  rw [hex]; ring
              _ ≤ C_h * C_Ico * C₀ * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                    (2 * taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|)) *
                    (Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) * Real.exp (-(c₀ / 8) * intVecL2Norm z)) := by
                  have hfac_nn : 0 ≤ C_h * C_Ico * C₀ * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
                    mul_nonneg (mul_nonneg (mul_nonneg hCh_pos.le hCI_pos.le) hC₀_pos.le)
                      (Real.rpow_nonneg (by positivity) _)
                  refine mul_le_mul (mul_le_mul_of_nonneg_left htg_shift hfac_nn) hz_exp_rem
                    (Real.exp_pos _).le (mul_nonneg hfac_nn (mul_nonneg (by norm_num) (taoG_nonneg _ _)))
              _ = 2 * C_h * C_Ico * C₀ * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                    taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
                    Real.exp (-(c₀ / 8) * intVecL2Norm z) := by ring
          · have hz_zero : ∑ m ∈ Finset.Ico 1 R, G_z m z = 0 :=
              Finset.sum_eq_zero fun m _ => by dsimp [G_z]; rw [if_neg (by simpa using hz_cond)]
            rw [hz_zero]
            refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (taoG_nonneg _ _)) (Real.exp_pos _).le) (Real.exp_pos _).le
            exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
        have hs_fin : Summable (fun z : Fin 2 → ℤ => ∑ m ∈ Finset.Ico 1 R, G_z m z) :=
          summable_sum fun m _ => hG_sum m
        refine le_trans (hs_fin.tsum_le_tsum hz_pt (hz_summable.mul_left _)) ?_
        rw [tsum_mul_left]
        exact le_of_eq (by ring)
      -- Combine `m = 0`, `low`, `high`:
      rw [hstop_val, hm0_val, hm_split]
      have hCpt_le : C₀ * C_e0 + 2 * C₀ * C_e1 + 2 * C_h * C_Ico * C₀ * C_zsum ≤ C_pt := le_max_right _ _
      calc
        holdPMF v + ((∑ m ∈ Finset.Ico 1 R, ∑' w, if 2 * w 0 < (R : ℤ) then stopPre m R w * holdPMF (v - w) else 0) +
            ∑ m ∈ Finset.Ico 1 R, ∑' w, if (R : ℤ) ≤ 2 * w 0 then stopPre m R w * holdPMF (v - w) else 0)
          ≤ (C₀ * C_e0 + 2 * C₀ * C_e1 + 2 * C_h * C_Ico * C₀ * C_zsum) *
              (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
              taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
            linarith only [hm0_bd, hlow_bd, hhigh_bd]
        _ ≤ C_pt * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
              taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpt_le
              (Real.rpow_nonneg (by positivity) _)) (taoG_nonneg _ _)) (Real.exp_pos _).le
  ⟩

/-- **Tao (2022), Lemma 7.7 (`stop`):**
    Pointwise `O(max(r, 1)^{-1/2} G_r(c |L - 4 r|) e^{-c |j - r|})` local concentration and
    Chernoff tail concentration `O(G_r(c λ))` for the stopped holding-time process `stopAt r`. -/
theorem tao_lemma_7_7_stop :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (r : ℕ) (v : Fin 2 → ℤ),
        stopAt r v ≤
          C * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            taoG r (c * |(v 1 : ℝ) - 4 * (r : ℝ)|) * Real.exp (-c * |(v 0 : ℝ) - (r : ℝ)|)) ∧
      (∀ (r : ℕ) (lam : ℝ), 0 ≤ lam →
        (∑' v : Fin 2 → ℤ, if lam ≤ |(v 1 : ℝ) - 4 * (r : ℝ)| then stopAt r v else 0) ≤
          C * taoG r (c * lam)) := by
  obtain ⟨c_tail, hct_pos, htail_bd⟩ := tao_lemma_7_7_tail_aux
  obtain ⟨c_pt, C_pt, hcpt_pos, hCpt_pos, hpt_bd⟩ := tao_lemma_7_7_pointwise_aux
  set c : ℝ := min c_tail c_pt
  have hc_pos : 0 < c := lt_min hct_pos hcpt_pos
  have hc_le_tail : c ≤ c_tail := min_le_left _ _
  have hc_le_pt : c ≤ c_pt := min_le_right _ _
  refine ⟨c, max 4 C_pt, hc_pos, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_, ?_⟩
  · intro r v
    have hmono := taoG_mono_abs (n := r) (y := c * |(v 1 : ℝ) - 4 * (r : ℝ)|)
      (x := c_pt * |(v 1 : ℝ) - 4 * (r : ℝ)|) (by
        rw [abs_of_nonneg (mul_nonneg hc_pos.le (abs_nonneg _)),
          abs_of_nonneg (mul_nonneg hcpt_pos.le (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right hc_le_pt (abs_nonneg _))
    have hexp : Real.exp (-c_pt * |(v 0 : ℝ) - (r : ℝ)|) ≤ Real.exp (-c * |(v 0 : ℝ) - (r : ℝ)|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc_le_pt) (abs_nonneg _))
    refine le_trans (hpt_bd r v) ?_
    have hr_rpow_nn : 0 ≤ (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have h4_le : (0 : ℝ) ≤ max 4 C_pt := (lt_of_lt_of_le (by norm_num) (le_max_left 4 C_pt)).le
    refine mul_le_mul ?_ hexp (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg h4_le hr_rpow_nn) (taoG_nonneg _ _))
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right 4 C_pt) hr_rpow_nn) hmono
      (taoG_nonneg _ _) (mul_nonneg h4_le hr_rpow_nn)
  · intro r lam hlam
    exact le_trans (htail_bd c hc_pos hc_le_tail r lam hlam)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (taoG_nonneg _ _))

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7StopLemma77.lean | Approved | 2026-12-07 -/
