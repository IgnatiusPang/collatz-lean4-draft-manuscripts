/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ChernoffDiscretePMF
import CollatzAnalytic.Section7PascalCore
import CollatzAnalytic.Section7HoldPMF
import CollatzAnalytic.Section7StopProcess

/-!
# `CollatzAnalytic.Section7StopTailBounds`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology
noncomputable section
open Classical

theorem tao_lemma_7_7_tail_aux :
    ∃ c_tail : ℝ, 0 < c_tail ∧ ∀ c : ℝ, 0 < c → c ≤ c_tail → ∀ (r : ℕ) (lam : ℝ), 0 ≤ lam →
      (∑' v : Fin 2 → ℤ, if lam ≤ |(v 1 : ℝ) - 4 * (r : ℝ)| then stopAt r v else 0) ≤
        4 * taoG r (c * lam) := by
  obtain ⟨c_mgf, C_mgf, hcm_pos, hCm_pos, hchern⟩ := stopAt_drift_chernoff
  set c_tail : ℝ := min (Real.log (4 / 3) / 16) (min (c_mgf / 4) (Real.sqrt (1 / (16 * C_mgf))))
  have hct_pos : 0 < c_tail := by
    refine lt_min (div_pos (Real.log_pos (by norm_num)) (by norm_num))
      (lt_min (div_pos hcm_pos (by norm_num)) (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨c_tail, hct_pos, fun c hc_pos hc_le r lam hlam => ?_⟩
  · by_cases hr0 : r = 0
    · subst hr0
      by_cases hlam0 : lam = 0
      · subst hlam0
        have hsum_eq1 : (∑' v : Fin 2 → ℤ, if (0 : ℝ) ≤ |(v 1 : ℝ) - 4 * ((0 : ℕ) : ℝ)| then stopAt 0 v else 0) ≤ 1 := by
          have hle : ∀ v : Fin 2 → ℤ, (if (0 : ℝ) ≤ |(v 1 : ℝ) - 4 * ((0 : ℕ) : ℝ)| then stopAt 0 v else 0) ≤ stopAt 0 v := fun v => by
            split_ifs; exact le_rfl; exact stopAt_nonneg 0 v
          have hs : Summable (fun v : Fin 2 → ℤ => if (0 : ℝ) ≤ |(v 1 : ℝ) - 4 * ((0 : ℕ) : ℝ)| then stopAt 0 v else 0) :=
            Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg 0 v; exact le_rfl)
              hle (stopAt_isDiscretePMF 0).summable
          exact (hs.tsum_le_tsum hle (stopAt_isDiscretePMF 0).summable).trans_eq (stopAt_isDiscretePMF 0).tsum_eq_one
        have htg0 : taoG 0 (c * 0) = 1 := by simp [taoG]
        rw [htg0]; linarith
      · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
        have hz : (fun v : Fin 2 → ℤ => if lam ≤ |(v 1 : ℝ) - 4 * ((0 : ℕ) : ℝ)| then stopAt 0 v else 0) =
            fun _ => 0 := by
          ext v; split_ifs with h
          · by_cases hv : v = 0
            · subst hv; simp only [Nat.cast_zero, mul_zero, sub_zero, Pi.zero_apply, Int.cast_zero, abs_zero] at h; linarith
            · simp [stopAt, hv]
          · rfl
        rw [hz, tsum_zero]
        exact mul_nonneg (by norm_num) (taoG_nonneg _ _)
    set K : ℕ := Nat.floor (lam / 8)
    have hK_le : (K : ℝ) ≤ lam / 8 := Nat.floor_le (by positivity)
    have hK_ge : lam / 8 - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
    have hpt_split : ∀ v : Fin 2 → ℤ,
        (if lam ≤ |(v 1 : ℝ) - 4 * (r : ℝ)| then stopAt r v else 0) ≤
          (if (r + K : ℤ) ≤ v 0 then stopAt r v else 0) +
            (if lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)| then stopAt r v else 0) := by
      intro v
      have hif_nn : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then stopAt r v else 0 := fun P _ => by
        split_ifs; exact stopAt_nonneg r v; exact le_rfl
      by_cases hsv : stopAt r v = 0
      · simp [hsv]
      have hv0 : (r : ℤ) ≤ v 0 := stopAt_support_ge hsv
      by_cases h1 : lam ≤ |(v 1 : ℝ) - 4 * (r : ℝ)|
      · by_cases h2 : (r + K : ℤ) ≤ v 0
        · rw [if_pos h1, if_pos h2]
          linarith only [hif_nn (lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)|)]
        · have hv_lt : (v 0 : ℝ) - (r : ℝ) < (K : ℝ) := by
            have : v 0 - (r : ℤ) < (K : ℤ) := by omega
            exact_mod_cast this
          have htri : |(v 1 : ℝ) - 4 * (r : ℝ)| ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)| + 4 * ((v 0 : ℝ) - (r : ℝ)) := by
            have heq : (v 1 : ℝ) - 4 * (r : ℝ) = ((v 1 : ℝ) - 4 * (v 0 : ℝ)) + 4 * ((v 0 : ℝ) - (r : ℝ)) := by ring
            have h0 : 0 ≤ (v 0 : ℝ) - (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast hv0)
            rw [heq]
            linarith [abs_add_le ((v 1 : ℝ) - 4 * (v 0 : ℝ)) (4 * ((v 0 : ℝ) - (r : ℝ))),
              abs_of_nonneg (by positivity : 0 ≤ 4 * ((v 0 : ℝ) - (r : ℝ)))]
          have h2' : lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)| := by linarith
          rw [if_pos h1, if_pos h2']
          linarith only [hif_nn ((r + K : ℤ) ≤ v 0)]
      · rw [if_neg h1]
        exact add_nonneg (hif_nn _) (hif_nn _)
    have hs_L : Summable (fun v : Fin 2 → ℤ => if lam ≤ |(v 1 : ℝ) - 4 * (r : ℝ)| then stopAt r v else 0) :=
      Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg _ _; exact le_rfl)
        (fun v => by split_ifs; exact le_rfl; exact stopAt_nonneg _ _) (stopAt_isDiscretePMF r).summable
    have hs_A : Summable (fun v : Fin 2 → ℤ => if (r + K : ℤ) ≤ v 0 then stopAt r v else 0) :=
      Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg _ _; exact le_rfl)
        (fun v => by split_ifs; exact le_rfl; exact stopAt_nonneg _ _) (stopAt_isDiscretePMF r).summable
    have hs_B : Summable (fun v : Fin 2 → ℤ => if lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)| then stopAt r v else 0) :=
      Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg _ _; exact le_rfl)
        (fun v => by split_ifs; exact le_rfl; exact stopAt_nonneg _ _) (stopAt_isDiscretePMF r).summable
    have hsum_le : (∑' v : Fin 2 → ℤ, if lam ≤ |(v 1 : ℝ) - 4 * (r : ℝ)| then stopAt r v else 0) ≤
        (∑' v : Fin 2 → ℤ, if (r + K : ℤ) ≤ v 0 then stopAt r v else 0) +
          (∑' v : Fin 2 → ℤ, if lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)| then stopAt r v else 0) := by
      rw [← hs_A.tsum_add hs_B]
      exact hs_L.tsum_le_tsum hpt_split (hs_A.add hs_B)
    have hA_bd : (∑' v : Fin 2 → ℤ, if (r + K : ℤ) ≤ v 0 then stopAt r v else 0) ≤
        2 * taoG r (c * lam) := by
      have hov := stopAt_overshoot_tail r K
      have h34_exp : (3 / 4 : ℝ) ^ K ≤ (4 / 3 : ℝ) * Real.exp (-(c * lam)) := by
        have hlog : (3 / 4 : ℝ) = Real.exp (-Real.log (4 / 3)) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        rw [hlog, ← Real.exp_nat_mul]
        have hc_lt : c ≤ Real.log (4 / 3) / 16 := le_trans hc_le (min_le_left _ _)
        have hexp_k : -(K : ℝ) * Real.log (4 / 3) ≤ Real.log (4 / 3) - (c * lam) := by
          nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)]
        calc
          Real.exp ((K : ℝ) * -Real.log (4 / 3))
            ≤ Real.exp (Real.log (4 / 3) - c * lam) := Real.exp_le_exp.mpr (by linarith)
          _ = (4 / 3 : ℝ) * Real.exp (-(c * lam)) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]
      have hexp_tg : Real.exp (-(c * lam)) ≤ taoG r (c * lam) := by
        unfold taoG; rw [if_neg hr0, abs_of_nonneg (mul_nonneg hc_pos.le hlam)]
        linarith [Real.exp_pos (-((c * lam) ^ 2 / (r : ℝ)))]
      exact le_trans hov (le_trans h34_exp (by linarith [taoG_nonneg r (c * lam)]))
    have hB_bd : (∑' v : Fin 2 → ℤ, if lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)| then stopAt r v else 0) ≤
        2 * taoG r (c * lam) := by
      set t₀ : ℝ := min c_mgf (lam / (4 * C_mgf * (max r 1 : ℝ)))
      have ht0_nn : 0 ≤ t₀ := le_min hcm_pos.le (by positivity)
      have ht0_le : |t₀| ≤ c_mgf := by rw [abs_of_nonneg ht0_nn]; exact min_le_left _ _
      have ht0_neg : |-t₀| ≤ c_mgf := by rw [abs_neg]; exact ht0_le
      obtain ⟨hs_pos, hbd_pos⟩ := hchern r t₀ ht0_le
      obtain ⟨hs_neg, hbd_neg⟩ := hchern r (-t₀) ht0_neg
      have hmarkov_pos : (∑' v : Fin 2 → ℤ, if lam / 2 ≤ (v 1 : ℝ) - 4 * (v 0 : ℝ) then stopAt r v else 0) ≤
          Real.exp (C_mgf * (r : ℝ) * t₀ ^ 2 - t₀ * (lam / 2)) := by
        have hpt : ∀ v : Fin 2 → ℤ,
            (if lam / 2 ≤ (v 1 : ℝ) - 4 * (v 0 : ℝ) then stopAt r v else 0) ≤
              Real.exp (-(t₀ * (lam / 2))) * (stopAt r v * Real.exp (t₀ * ((v 1 : ℝ) - 4 * (v 0 : ℝ)))) := fun v => by
          split_ifs with h
          · rw [← mul_assoc, mul_comm (Real.exp _) (stopAt r v), mul_assoc, ← Real.exp_add]
            refine le_mul_of_one_le_right (stopAt_nonneg r v) (Real.one_le_exp (by nlinarith [ht0_nn]))
          · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (stopAt_nonneg _ _) (Real.exp_pos _).le)
        have hsi : Summable (fun v => if lam / 2 ≤ (v 1 : ℝ) - 4 * (v 0 : ℝ) then stopAt r v else 0) :=
          Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg _ _; exact le_rfl)
            (fun v => by split_ifs; exact le_rfl; exact stopAt_nonneg _ _) (stopAt_isDiscretePMF r).summable
        refine le_trans (hsi.tsum_le_tsum hpt (hs_pos.mul_left _)) ?_
        rw [tsum_mul_left]
        calc
          Real.exp (-(t₀ * (lam / 2))) * ∑' v : Fin 2 → ℤ, stopAt r v * Real.exp (t₀ * ((v 1 : ℝ) - 4 * (v 0 : ℝ)))
            ≤ Real.exp (-(t₀ * (lam / 2))) * Real.exp (C_mgf * (r : ℝ) * t₀ ^ 2) :=
              mul_le_mul_of_nonneg_left hbd_pos (Real.exp_pos _).le
          _ = Real.exp (C_mgf * (r : ℝ) * t₀ ^ 2 - t₀ * (lam / 2)) := by rw [← Real.exp_add]; congr 1; ring
      have hmarkov_neg : (∑' v : Fin 2 → ℤ, if lam / 2 ≤ -((v 1 : ℝ) - 4 * (v 0 : ℝ)) then stopAt r v else 0) ≤
          Real.exp (C_mgf * (r : ℝ) * t₀ ^ 2 - t₀ * (lam / 2)) := by
        have hpt : ∀ v : Fin 2 → ℤ,
            (if lam / 2 ≤ -((v 1 : ℝ) - 4 * (v 0 : ℝ)) then stopAt r v else 0) ≤
              Real.exp (-(t₀ * (lam / 2))) * (stopAt r v * Real.exp ((-t₀) * ((v 1 : ℝ) - 4 * (v 0 : ℝ)))) := fun v => by
          split_ifs with h
          · rw [← mul_assoc, mul_comm (Real.exp _) (stopAt r v), mul_assoc, ← Real.exp_add]
            refine le_mul_of_one_le_right (stopAt_nonneg r v) (Real.one_le_exp (by nlinarith [ht0_nn]))
          · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (stopAt_nonneg _ _) (Real.exp_pos _).le)
        have hsi : Summable (fun v => if lam / 2 ≤ -((v 1 : ℝ) - 4 * (v 0 : ℝ)) then stopAt r v else 0) :=
          Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg _ _; exact le_rfl)
            (fun v => by split_ifs; exact le_rfl; exact stopAt_nonneg _ _) (stopAt_isDiscretePMF r).summable
        refine le_trans (hsi.tsum_le_tsum hpt (hs_neg.mul_left _)) ?_
        rw [tsum_mul_left]
        calc
          Real.exp (-(t₀ * (lam / 2))) * ∑' v : Fin 2 → ℤ, stopAt r v * Real.exp ((-t₀) * ((v 1 : ℝ) - 4 * (v 0 : ℝ)))
            ≤ Real.exp (-(t₀ * (lam / 2))) * Real.exp (C_mgf * (r : ℝ) * (-t₀) ^ 2) :=
              mul_le_mul_of_nonneg_left hbd_neg (Real.exp_pos _).le
          _ = Real.exp (C_mgf * (r : ℝ) * t₀ ^ 2 - t₀ * (lam / 2)) := by rw [← Real.exp_add]; congr 1; ring
      have hunion : (∑' v : Fin 2 → ℤ, if lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)| then stopAt r v else 0) ≤
          (∑' v : Fin 2 → ℤ, if lam / 2 ≤ (v 1 : ℝ) - 4 * (v 0 : ℝ) then stopAt r v else 0) +
            (∑' v : Fin 2 → ℤ, if lam / 2 ≤ -((v 1 : ℝ) - 4 * (v 0 : ℝ)) then stopAt r v else 0) := by
        have hpt : ∀ v : Fin 2 → ℤ,
            (if lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)| then stopAt r v else 0) ≤
              (if lam / 2 ≤ (v 1 : ℝ) - 4 * (v 0 : ℝ) then stopAt r v else 0) +
                (if lam / 2 ≤ -((v 1 : ℝ) - 4 * (v 0 : ℝ)) then stopAt r v else 0) := fun v => by
          have hif_nn : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then stopAt r v else 0 := fun P _ => by
            split_ifs; exact stopAt_nonneg r v; exact le_rfl
          by_cases h : lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)|
          · rw [if_pos h]
            rcases le_abs.mp h with hp | hn
            · rw [if_pos hp]; linarith only [hif_nn (lam / 2 ≤ -((v 1 : ℝ) - 4 * (v 0 : ℝ)))]
            · rw [if_pos hn]; linarith only [hif_nn (lam / 2 ≤ (v 1 : ℝ) - 4 * (v 0 : ℝ))]
          · rw [if_neg h]; exact add_nonneg (hif_nn _) (hif_nn _)
        have hs1 : Summable (fun v => if lam / 2 ≤ (v 1 : ℝ) - 4 * (v 0 : ℝ) then stopAt r v else 0) :=
          Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg _ _; exact le_rfl)
            (fun v => by split_ifs; exact le_rfl; exact stopAt_nonneg _ _) (stopAt_isDiscretePMF r).summable
        have hs2 : Summable (fun v => if lam / 2 ≤ -((v 1 : ℝ) - 4 * (v 0 : ℝ)) then stopAt r v else 0) :=
          Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg _ _; exact le_rfl)
            (fun v => by split_ifs; exact le_rfl; exact stopAt_nonneg _ _) (stopAt_isDiscretePMF r).summable
        rw [← hs1.tsum_add hs2]
        exact hs_B.tsum_le_tsum hpt (hs1.add hs2)
      have hexp_tg : Real.exp (C_mgf * (r : ℝ) * t₀ ^ 2 - t₀ * (lam / 2)) ≤ taoG r (c * lam) := by
        have hmr : (r : ℝ) ≤ (max r 1 : ℝ) := by exact_mod_cast le_max_left r 1
        have ht0_bd1 : t₀ ≤ lam / (4 * C_mgf * (max r 1 : ℝ)) := min_le_right _ _
        have hquad_le : C_mgf * (r : ℝ) * t₀ ^ 2 ≤ t₀ * (lam / 4) := by
          have hm1 : C_mgf * (max r 1 : ℝ) * t₀ ≤ lam / 4 := by
            have := mul_le_mul_of_nonneg_left ht0_bd1 (by positivity : 0 ≤ C_mgf * (max r 1 : ℝ))
            have hne : (max r 1 : ℝ) ≠ 0 := by positivity
            have heq : C_mgf * (max r 1 : ℝ) * (lam / (4 * C_mgf * (max r 1 : ℝ))) = lam / 4 := by
              field_simp [hCm_pos.ne', hne]
            linarith only [this, heq]
          have hmr1 : C_mgf * (r : ℝ) * t₀ ≤ C_mgf * (max r 1 : ℝ) * t₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmr hCm_pos.le) ht0_nn
          calc
            C_mgf * (r : ℝ) * t₀ ^ 2 = t₀ * (C_mgf * (r : ℝ) * t₀) := by ring
            _ ≤ t₀ * (lam / 4) := mul_le_mul_of_nonneg_left (hmr1.trans hm1) ht0_nn
        have hneg_le : C_mgf * (r : ℝ) * t₀ ^ 2 - t₀ * (lam / 2) ≤ -(t₀ * (lam / 4)) := by linarith
        refine le_trans (Real.exp_le_exp.mpr hneg_le) ?_
        unfold taoG
        have hc1 : c ≤ c_mgf / 4 := le_trans hc_le (le_trans (min_le_right _ _) (min_le_left _ _))
        have hc2 : c ≤ Real.sqrt (1 / (16 * C_mgf)) := le_trans hc_le (le_trans (min_le_right _ _) (min_le_right _ _))
        by_cases hbranch : c_mgf ≤ lam / (4 * C_mgf * (max r 1 : ℝ))
        · have ht0_eq : t₀ = c_mgf := min_eq_left hbranch
          rw [ht0_eq, if_neg hr0]
          have hlin : -(c_mgf * (lam / 4)) ≤ -|c * lam| := by
            rw [abs_of_nonneg (mul_nonneg hc_pos.le hlam)]
            nlinarith [hlam]
          linarith [Real.exp_le_exp.mpr hlin, Real.exp_pos (-((c * lam) ^ 2 / (r : ℝ)))]
        · have ht0_eq : t₀ = lam / (4 * C_mgf * (max r 1 : ℝ)) := min_eq_right (le_of_not_ge hbranch)
          have hr1 : max (r : ℝ) 1 = (r : ℝ) := max_eq_left (by exact_mod_cast Nat.pos_of_ne_zero hr0)
          rw [ht0_eq, if_neg hr0, hr1]
          have hsq_c : c ^ 2 ≤ 1 / (16 * C_mgf) :=
            (pow_le_pow_left₀ hc_pos.le hc2 2).trans_eq (Real.sq_sqrt (by positivity))
          have hquad_exp : -((lam / (4 * C_mgf * (r : ℝ))) * (lam / 4)) ≤ -((c * lam) ^ 2 / (r : ℝ)) := by
            have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
            have heq : (lam / (4 * C_mgf * (r : ℝ))) * (lam / 4) = (lam ^ 2 / (16 * C_mgf)) / (r : ℝ) := by ring
            rw [heq, neg_le_neg_iff]
            refine div_le_div_of_nonneg_right ?_ hr_pos.le
            calc
              (c * lam) ^ 2 = c ^ 2 * lam ^ 2 := by ring
              _ ≤ (1 / (16 * C_mgf)) * lam ^ 2 := mul_le_mul_of_nonneg_right hsq_c (sq_nonneg _)
              _ = lam ^ 2 / (16 * C_mgf) := by ring
          linarith [Real.exp_le_exp.mpr hquad_exp, Real.exp_pos (-|c * lam|)]
      linarith [hunion, hmarkov_pos, hmarkov_neg, hexp_tg]
    linarith [hsum_le, hA_bd, hB_bd]

theorem tao_lemma_7_7_low_aux
    {c₀ C₀ c_pt c_s C_q C_e1 : ℝ}
    (hc₀_eq : c₀ = Real.log (25 / 24) / 2)
    (hC₀_eq : C₀ = (1 / 4 : ℝ) * (25 / 24 : ℝ) ^ 3)
    (hc₀_pos : 0 < c₀) (hC₀_pos : 0 < C₀) (hcpt_pos : 0 < c_pt) (hcs_pos : 0 < c_s) (hCq_pos : 0 < C_q)
    (hcpt_le_cs2 : c_pt ≤ c_s / 2) (hcpt_le_c096 : c_pt ≤ c₀ / 96)
    (hcs_le_80 : c_s ≤ c₀ / 80) (hcs_le_sq : c_s ≤ Real.sqrt (c₀ / (16 * (25 * C_q + 1))))
    (hquad_m : ∀ lam : Fin 2 → ℝ,
      vecL2Norm lam ≤ Real.log (25 / 24) / 2 / (4 * (max (2 : ℕ) 1 : ℝ)) →
        Real.exp (-vecDot lam (pmfMean holdPMF)) * realMGF holdPMF lam ≤ 1 + C_q * vecL2Norm lam ^ 2)
    (hCe1 : ∀ r : ℕ, 1 ≤ r → (r : ℝ) * Real.exp (-(c₀ / 16) * (r : ℝ)) ≤ C_e1 * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    {R : ℕ} (hR1 : 1 ≤ R) {v : Fin 2 → ℤ} (hv0 : (R : ℤ) ≤ v 0)
    (htg_exp : ∀ x : ℝ, 0 ≤ x → Real.exp (-c_pt * x) ≤ taoG R (c_pt * x)) :
    (∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ, if 2 * w 0 < (R : ℤ) then stopPre m R w * holdPMF (v - w) else 0) ≤
      2 * C₀ * C_e1 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
        taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
  let lamP : Fin 2 → ℝ := ![-(4 * c_s), c_s]
  let lamN : Fin 2 → ℝ := ![4 * c_s, -c_s]
  have hnormP : vecL2Norm lamP ≤ Real.log (25 / 24) / 2 / (4 * (max (2 : ℕ) 1 : ℝ)) := by
    rw [← hc₀_eq]
    have hsq : vecL2Norm lamP ^ 2 = 17 * c_s ^ 2 := by rw [vecL2Norm_sq, Fin.sum_univ_two]; dsimp [lamP]; ring
    have hle : vecL2Norm lamP ≤ 5 * c_s := by
      have h1 : vecL2Norm lamP ^ 2 ≤ (5 * c_s) ^ 2 := by rw [hsq]; nlinarith [sq_nonneg c_s]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (vecL2Norm_nonneg _), Real.sqrt_sq (by positivity)] at h2
    have hm : (4 * (max (2 : ℕ) 1 : ℝ)) = 8 := by norm_num
    rw [hm]; linarith only [hle, hcs_le_80, hc₀_pos]
  have hnormN : vecL2Norm lamN ≤ Real.log (25 / 24) / 2 / (4 * (max (2 : ℕ) 1 : ℝ)) := by
    have heq : vecL2Norm lamN = vecL2Norm lamP := by
      unfold vecL2Norm; rw [Fin.sum_univ_two, Fin.sum_univ_two]; dsimp [lamP, lamN]; ring_nf
    rwa [heq]
  have hm_term : ∀ m ∈ Finset.Ico 1 R,
      (∑' w : Fin 2 → ℤ, if 2 * w 0 < (R : ℤ) then stopPre m R w * holdPMF (v - w) else 0) ≤
        2 * C₀ * Real.exp (-(c₀ / 16) * (R : ℝ)) *
          Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmR : m < R := (Finset.mem_Ico.mp hm).2
    have hnormP' : vecL2Norm lamP ≤ c₀ / (4 * (max (2 : ℕ) 1 : ℝ)) := hc₀_eq ▸ hnormP
    have hnormN' : vecL2Norm lamN ≤ c₀ / (4 * (max (2 : ℕ) 1 : ℝ)) := hc₀_eq ▸ hnormN
    have hconvP := pmfConv_tilted_summable_and_tsum holdPMF_nonneg lamP
      (tilted_term_summable holdPMF_isDiscretePMF holdPMF_hasExpTail (hc₀_eq ▸ hnormP)) m
    have hconvN := pmfConv_tilted_summable_and_tsum holdPMF_nonneg lamN
      (tilted_term_summable holdPMF_isDiscretePMF holdPMF_hasExpTail (hc₀_eq ▸ hnormN)) m
    have hqP := hquad_m lamP hnormP
    have hqN := hquad_m lamN hnormN
    have hmeanP : vecDot lamP (pmfMean holdPMF) = 0 := by
      unfold vecDot; rw [Fin.sum_univ_two]; dsimp [lamP]; rw [holdPMF_mean_zero, holdPMF_mean_one]; ring
    have hmeanN : vecDot lamN (pmfMean holdPMF) = 0 := by
      unfold vecDot; rw [Fin.sum_univ_two]; dsimp [lamN]; rw [holdPMF_mean_zero, holdPMF_mean_one]; ring
    rw [hmeanP, neg_zero, Real.exp_zero, one_mul] at hqP
    rw [hmeanN, neg_zero, Real.exp_zero, one_mul] at hqN
    have hMGF_bd : (∑' v_u : Fin 2 → ℤ, holdPMF v_u * Real.exp (vecDot lamP (fun i => (v_u i : ℝ)))) ≤
        Real.exp (25 * C_q * c_s ^ 2) := by
      have hsq : vecL2Norm lamP ^ 2 ≤ 25 * c_s ^ 2 := by
        rw [vecL2Norm_sq, Fin.sum_univ_two]; dsimp [lamP]; nlinarith only [sq_nonneg c_s]
      calc
        realMGF holdPMF lamP ≤ 1 + C_q * vecL2Norm lamP ^ 2 := hqP
        _ ≤ 1 + C_q * (25 * c_s ^ 2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq hCq_pos.le)
        _ = 1 + 25 * C_q * c_s ^ 2 := by ring
        _ ≤ Real.exp (25 * C_q * c_s ^ 2) := (add_comm (1 : ℝ) _).trans_le (Real.add_one_le_exp _)
    have hMGF_bdN : (∑' v_u : Fin 2 → ℤ, holdPMF v_u * Real.exp (vecDot lamN (fun i => (v_u i : ℝ)))) ≤
        Real.exp (25 * C_q * c_s ^ 2) := by
      have hsq : vecL2Norm lamN ^ 2 ≤ 25 * c_s ^ 2 := by
        rw [vecL2Norm_sq, Fin.sum_univ_two]; dsimp [lamN]; nlinarith only [sq_nonneg c_s]
      calc
        realMGF holdPMF lamN ≤ 1 + C_q * vecL2Norm lamN ^ 2 := hqN
        _ ≤ 1 + C_q * (25 * c_s ^ 2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq hCq_pos.le)
        _ = 1 + 25 * C_q * c_s ^ 2 := by ring
        _ ≤ Real.exp (25 * C_q * c_s ^ 2) := (add_comm (1 : ℝ) _).trans_le (Real.add_one_le_exp _)
    have hpow_cs : (m : ℝ) * (25 * C_q * c_s ^ 2) ≤ (c₀ / 16) * (R : ℝ) := by
      have hcs2 : c_s ^ 2 ≤ c₀ / (16 * (25 * C_q + 1)) :=
        (pow_le_pow_left₀ hcs_pos.le hcs_le_sq 2).trans_eq (Real.sq_sqrt (by positivity))
      have hmR_r : (m : ℝ) ≤ (R : ℝ) := by exact_mod_cast hmR.le
      have h1 : 25 * C_q * c_s ^ 2 ≤ c₀ / 16 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
        have hle' : c_s ^ 2 * (16 * (25 * C_q + 1)) ≤ c₀ := (le_div_iff₀ (by positivity)).mp hcs2
        nlinarith only [hle', sq_nonneg c_s]
      exact (mul_le_mul hmR_r h1 (mul_nonneg (by positivity) (sq_nonneg c_s)) (Nat.cast_nonneg R)).trans_eq
        (mul_comm _ _)
    have hpt_w : ∀ w : Fin 2 → ℤ,
        (if 2 * w 0 < (R : ℤ) then stopPre m R w * holdPMF (v - w) else 0) ≤
          C₀ * Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) *
            Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
            (pmfConv holdPMF m w * Real.exp (vecDot lamP (fun i => (w i : ℝ))) +
             pmfConv holdPMF m w * Real.exp (vecDot lamN (fun i => (w i : ℝ)))) := by
      intro w
      split_ifs with hw_lt
      · by_cases hw0_z : stopPre m R w = 0
        · rw [hw0_z, zero_mul]
          exact mul_nonneg (by positivity)
            (add_nonneg (mul_nonneg (pmfConv_nonneg holdPMF_nonneg _ _) (Real.exp_pos _).le)
              (mul_nonneg (pmfConv_nonneg holdPMF_nonneg _ _) (Real.exp_pos _).le))
        obtain ⟨hm_le, _, _⟩ := stopPre_support hw0_z
        have hzw0 : (R : ℝ) / 2 ≤ ((v - w) 0 : ℝ) := by
          have hvR' : (R : ℤ) ≤ v 0 := hv0
          have h2 : (R : ℤ) ≤ 2 * ((v - w) 0) := by simp; omega
          have h2r : (R : ℝ) ≤ 2 * ((v - w) 0 : ℝ) := by exact_mod_cast h2
          linarith only [h2r]
        have hv0r : |(v 0 : ℝ) - (R : ℝ)| ≤ ((v - w) 0 : ℝ) := by
          have hvr' : (R : ℝ) ≤ (v 0 : ℝ) := by exact_mod_cast hv0
          have hge0 : 0 ≤ (v 0 : ℝ) - (R : ℝ) := sub_nonneg.mpr hvr'
          have hw_le_R : (w 0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (stopPre_support hw0_z).2.1.le
          rw [abs_of_nonneg hge0]
          have hvsub : ((v - w) 0 : ℝ) = (v 0 : ℝ) - (w 0 : ℝ) := by simp
          linarith only [hvsub, hw_le_R]
        have hnorm_ge0 : (R : ℝ) / 2 ≤ intVecL2Norm (v - w) :=
          le_trans hzw0 (le_trans (le_abs_self _) (abs_coord_le_vecL2Norm _ 0))
        have hnorm_ge_v0 : |(v 0 : ℝ) - (R : ℝ)| ≤ intVecL2Norm (v - w) :=
          le_trans hv0r (le_trans (le_abs_self _) (abs_coord_le_vecL2Norm _ 0))
        have hnorm_ge1 : |((v - w) 1 : ℝ)| ≤ intVecL2Norm (v - w) := abs_coord_le_vecL2Norm _ 1
        have hhold_vw : holdPMF (v - w) ≤ C₀ * Real.exp (-c₀ * intVecL2Norm (v - w)) := by
          rw [hc₀_eq, hC₀_eq]
          exact holdPMF_hasExpTail.2.2 (v - w)
        have hdotP : vecDot lamP (fun i => (w i : ℝ)) = c_s * ((w 1 : ℝ) - 4 * (w 0 : ℝ)) := by
          unfold vecDot; rw [Fin.sum_univ_two]; dsimp [lamP]; ring
        have hdotN : vecDot lamN (fun i => (w i : ℝ)) = -(c_s * ((w 1 : ℝ) - 4 * (w 0 : ℝ))) := by
          unfold vecDot; rw [Fin.sum_univ_two]; dsimp [lamN]; ring
        have hcs_abs : Real.exp (c_s * |(w 1 : ℝ) - 4 * (w 0 : ℝ)|) ≤
            Real.exp (vecDot lamP (fun i => (w i : ℝ))) + Real.exp (vecDot lamN (fun i => (w i : ℝ))) := by
          rw [hdotP, hdotN]
          rcases le_total 0 ((w 1 : ℝ) - 4 * (w 0 : ℝ)) with hp | hn
          · rw [abs_of_nonneg hp]; linarith [Real.exp_pos (-(c_s * ((w 1 : ℝ) - 4 * (w 0 : ℝ))))]
          · rw [abs_of_nonpos hn, mul_neg]; linarith [Real.exp_pos (c_s * ((w 1 : ℝ) - 4 * (w 0 : ℝ)))]
        have hexp_pt : Real.exp (-c₀ * intVecL2Norm (v - w)) ≤
            Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) *
              Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) * Real.exp (c_s * |(w 1 : ℝ) - 4 * (w 0 : ℝ)|) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hN_nn : 0 ≤ intVecL2Norm (v - w) := vecL2Norm_nonneg _
          have hc0N : 0 ≤ c₀ * intVecL2Norm (v - w) := mul_nonneg hc₀_pos.le hN_nn
          by_cases hv1R : |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ 8 * (R : ℝ)
          · have hcs_nn : 0 ≤ c_s * |(w 1 : ℝ) - 4 * (w 0 : ℝ)| := mul_nonneg hcs_pos.le (abs_nonneg _)
            have h1 : c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ (c₀ / 12) * (R : ℝ) := by
              have h1a : c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ c_pt * (8 * (R : ℝ)) :=
                mul_le_mul_of_nonneg_left hv1R hcpt_pos.le
              have h1b : 8 * c_pt ≤ c₀ / 12 := by linarith only [hcpt_le_c096]
              have h1c : c_pt * (8 * (R : ℝ)) = (8 * c_pt) * (R : ℝ) := by ring
              exact h1a.trans (h1c ▸ mul_le_mul_of_nonneg_right h1b (Nat.cast_nonneg R))
            have h2 : c_pt * |(v 0 : ℝ) - (R : ℝ)| ≤ (c₀ / 8) * intVecL2Norm (v - w) :=
              mul_le_mul (hcpt_le_c096.trans (by linarith only [hc₀_pos])) hnorm_ge_v0 (abs_nonneg _) (by positivity)
            have h3 : (c₀ / 8) * (R : ℝ) ≤ (c₀ / 4) * intVecL2Norm (v - w) := by
              have := mul_le_mul_of_nonneg_left hnorm_ge0 (by positivity : 0 ≤ c₀ / 4)
              linarith only [this]
            have h4 : (c₀ / 12) * (R : ℝ) ≤ (c₀ / 4) * intVecL2Norm (v - w) := by
              have h4a : (c₀ / 12) * (R : ℝ) ≤ (c₀ / 8) * (R : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith only [hc₀_pos]) (Nat.cast_nonneg R)
              exact h4a.trans h3
            have h5 : (c₀ / 8) * (R : ℝ) + c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)| + c_pt * |(v 0 : ℝ) - (R : ℝ)| ≤
                c₀ * intVecL2Norm (v - w) := by
              linarith only [h1, h2, h3, h4, hc0N]
            linarith only [h5, hcs_nn]
          · have h8R : 8 * (R : ℝ) < |(v 1 : ℝ) - 4 * (R : ℝ)| := lt_of_not_ge hv1R
            have h4wR : 4 * |(w 0 : ℝ) - (R : ℝ)| ≤ 4 * (R : ℝ) := by
              have hw0_nn : (0 : ℝ) ≤ (w 0 : ℝ) := by exact_mod_cast (by omega : 0 ≤ w 0)
              have hwR_r : (w 0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : w 0 < R)
              rw [abs_of_nonpos (by linarith only [hwR_r])]; linarith only [hw0_nn, hwR_r]
            have htri : |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ |((v - w) 1 : ℝ)| + |(w 1 : ℝ) - 4 * (w 0 : ℝ)| + 4 * |(w 0 : ℝ) - (R : ℝ)| := by
              have heq : (v 1 : ℝ) - 4 * (R : ℝ) = ((v - w) 1 : ℝ) + ((w 1 : ℝ) - 4 * (w 0 : ℝ)) + 4 * ((w 0 : ℝ) - (R : ℝ)) := by
                simp; ring
              rw [heq]
              have h1 := abs_add_le (((v - w) 1 : ℝ) + ((w 1 : ℝ) - 4 * (w 0 : ℝ))) (4 * ((w 0 : ℝ) - (R : ℝ)))
              have h2 := abs_add_le ((v - w) 1 : ℝ) ((w 1 : ℝ) - 4 * (w 0 : ℝ))
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h1
              linarith only [h1, h2]
            have hhalf : |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ 2 * |((v - w) 1 : ℝ)| + 2 * |(w 1 : ℝ) - 4 * (w 0 : ℝ)| := by
              linarith only [htri, h4wR, h8R]
            have h1 : c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ (c₀ / 4) * intVecL2Norm (v - w) + c_s * |(w 1 : ℝ) - 4 * (w 0 : ℝ)| := by
              have hc_1 : 2 * c_pt ≤ c₀ / 4 := by linarith only [hcpt_le_c096, hc₀_pos]
              have hc_2 : 2 * c_pt ≤ c_s := by linarith only [hcpt_le_cs2]
              have ha := mul_le_mul_of_nonneg_left hhalf hcpt_pos.le
              have hb : 2 * c_pt * |((v - w) 1 : ℝ)| ≤ (c₀ / 4) * intVecL2Norm (v - w) :=
                mul_le_mul hc_1 hnorm_ge1 (abs_nonneg _) (by positivity)
              have hc' : 2 * c_pt * |(w 1 : ℝ) - 4 * (w 0 : ℝ)| ≤ c_s * |(w 1 : ℝ) - 4 * (w 0 : ℝ)| :=
                mul_le_mul_of_nonneg_right hc_2 (abs_nonneg _)
              linarith only [ha, hb, hc']
            have h2 : c_pt * |(v 0 : ℝ) - (R : ℝ)| ≤ (c₀ / 4) * intVecL2Norm (v - w) :=
              mul_le_mul (hcpt_le_c096.trans (by linarith only [hc₀_pos])) hnorm_ge_v0 (abs_nonneg _) (by positivity)
            have h3 : (c₀ / 8) * (R : ℝ) ≤ (c₀ / 4) * intVecL2Norm (v - w) := by
              have := mul_le_mul_of_nonneg_left hnorm_ge0 (by positivity : 0 ≤ c₀ / 4)
              linarith only [this]
            linarith only [h1, h2, h3, hc0N]
        calc
          stopPre m R w * holdPMF (v - w)
            ≤ pmfConv holdPMF m w * (C₀ * Real.exp (-c₀ * intVecL2Norm (v - w))) :=
              mul_le_mul (stopPre_le_pmfConv m R w) hhold_vw (holdPMF_nonneg _) (pmfConv_nonneg holdPMF_nonneg _ _)
          _ ≤ pmfConv holdPMF m w * (C₀ * (Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) *
                Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) * Real.exp (c_s * |(w 1 : ℝ) - 4 * (w 0 : ℝ)|))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_pt hC₀_pos.le) (pmfConv_nonneg holdPMF_nonneg _ _)
          _ ≤ pmfConv holdPMF m w * (C₀ * (Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) *
                Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
                (Real.exp (vecDot lamP (fun i => (w i : ℝ))) + Real.exp (vecDot lamN (fun i => (w i : ℝ)))))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs_abs (by positivity)) hC₀_pos.le) (pmfConv_nonneg holdPMF_nonneg _ _)
          _ = C₀ * Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) *
                Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
                (pmfConv holdPMF m w * Real.exp (vecDot lamP (fun i => (w i : ℝ))) +
                 pmfConv holdPMF m w * Real.exp (vecDot lamN (fun i => (w i : ℝ)))) := by ring
      · exact mul_nonneg (by positivity)
          (add_nonneg (mul_nonneg (pmfConv_nonneg holdPMF_nonneg _ _) (Real.exp_pos _).le)
            (mul_nonneg (pmfConv_nonneg holdPMF_nonneg _ _) (Real.exp_pos _).le))
    have hs_term : Summable (fun w : Fin 2 → ℤ =>
        if 2 * w 0 < (R : ℤ) then stopPre m R w * holdPMF (v - w) else 0) :=
      Summable.of_nonneg_of_le (fun w => by split_ifs; exact mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _); exact le_rfl)
        (fun w => by
          split_ifs
          · exact mul_le_of_le_one_right (stopPre_nonneg _ _ _)
              ((holdPMF_isDiscretePMF.summable.le_tsum (v - w) fun _ _ => holdPMF_nonneg _).trans_eq holdPMF_isDiscretePMF.tsum_eq_one)
          · exact stopPre_nonneg m R w)
        (stopPre_summable m R)
    have hsum_P := hconvP.1
    have hsum_N := hconvN.1
    have hsum_rhs : Summable (fun w : Fin 2 → ℤ =>
        C₀ * Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) *
          Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
          (pmfConv holdPMF m w * Real.exp (vecDot lamP (fun i => (w i : ℝ))) +
           pmfConv holdPMF m w * Real.exp (vecDot lamN (fun i => (w i : ℝ))))) :=
      (hsum_P.add hsum_N).mul_left _
    refine le_trans (hs_term.tsum_le_tsum hpt_w hsum_rhs) ?_
    rw [tsum_mul_left, hsum_P.tsum_add hsum_N, hconvP.2, hconvN.2]
    have hpow1 : (∑' v_u, holdPMF v_u * Real.exp (vecDot lamP (fun i => (v_u i : ℝ)))) ^ m ≤
        Real.exp ((c₀ / 16) * (R : ℝ)) := by
      calc
        _ ≤ (Real.exp (25 * C_q * c_s ^ 2)) ^ m := pow_le_pow_left₀ (tsum_nonneg fun _ => mul_nonneg (holdPMF_nonneg _) (Real.exp_pos _).le) hMGF_bd m
        _ = Real.exp ((m : ℝ) * (25 * C_q * c_s ^ 2)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((c₀ / 16) * (R : ℝ)) := Real.exp_le_exp.mpr hpow_cs
    have hpow2 : (∑' v_u, holdPMF v_u * Real.exp (vecDot lamN (fun i => (v_u i : ℝ)))) ^ m ≤
        Real.exp ((c₀ / 16) * (R : ℝ)) := by
      calc
        _ ≤ (Real.exp (25 * C_q * c_s ^ 2)) ^ m := pow_le_pow_left₀ (tsum_nonneg fun _ => mul_nonneg (holdPMF_nonneg _) (Real.exp_pos _).le) hMGF_bdN m
        _ = Real.exp ((m : ℝ) * (25 * C_q * c_s ^ 2)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((c₀ / 16) * (R : ℝ)) := Real.exp_le_exp.mpr hpow_cs
    have hexp_comb : Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp ((c₀ / 16) * (R : ℝ)) =
        Real.exp (-(c₀ / 16) * (R : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      C₀ * Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) *
          Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
          ((∑' v_u, holdPMF v_u * Real.exp (vecDot lamP (fun i => (v_u i : ℝ)))) ^ m +
           (∑' v_u, holdPMF v_u * Real.exp (vecDot lamN (fun i => (v_u i : ℝ)))) ^ m)
        ≤ C₀ * Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) *
            Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) * (2 * Real.exp ((c₀ / 16) * (R : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * C₀ * (Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp ((c₀ / 16) * (R : ℝ))) *
            Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by ring
      _ = 2 * C₀ * Real.exp (-(c₀ / 16) * (R : ℝ)) *
            Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
          rw [hexp_comb]
  refine le_trans (Finset.sum_le_sum hm_term) ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hR_le : (((R - 1 : ℕ) : ℝ)) ≤ (R : ℝ) := by exact_mod_cast (by omega : R - 1 ≤ R)
  have hRe := hCe1 R hR1
  calc
    (((R - 1 : ℕ) : ℝ)) * (2 * C₀ * Real.exp (-(c₀ / 16) * (R : ℝ)) *
        Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|))
      ≤ 2 * C₀ * ((R : ℝ) * Real.exp (-(c₀ / 16) * (R : ℝ))) *
          Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
        have h1 := mul_le_mul_of_nonneg_right hR_le (by positivity : 0 ≤ 2 * C₀ * Real.exp (-(c₀ / 16) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|))
        linarith
    _ ≤ 2 * C₀ * (C_e1 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
          taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
        have hCe1_nn : 0 ≤ C_e1 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          le_trans (mul_nonneg (Nat.cast_nonneg R) (Real.exp_pos _).le) hRe
        refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hRe (by positivity))
          (htg_exp _ (abs_nonneg _)) (Real.exp_pos _).le (mul_nonneg (by positivity) hCe1_nn)) (Real.exp_pos _).le
    _ = 2 * C₀ * C_e1 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
          taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by ring

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7StopTailBounds.lean | Approved | 2026-12-07 -/
