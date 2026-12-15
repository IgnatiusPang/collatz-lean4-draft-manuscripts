/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.SyracuseGeomExpectation
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section7Lemma710LargeTriangles
import CollatzAnalytic.Section6ZModFourier
import CollatzAnalytic.Section6PrefixInjectivity
import CollatzAnalytic.Section6ParsevalSplit
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# `CollatzAnalytic.Section6StepOscillation`
-/

namespace CollatzAnalytic

noncomputable section

open Classical in
theorem geomRealTupleExpect_triangle_split_step (A : ℕ)
    {C_dec : ℝ} (hC_pos : 0 < C_dec)
    (hdec : ∀ N m : ℕ, 1 ≤ N → N ≤ m → ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val →
      ‖syracIterCharAt N m ξ‖ ≤ C_dec * (N : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) :
    ∃ C_step : ℝ, 0 < C_step ∧ ∀ j : ℕ, 60 ≤ j →
      have := neZero_three_pow (j + 1)
      ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (syracIterDist (j + 1) (j + 1)) w| ≤
        C_step * ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
  obtain ⟨C_exp1, hC1_pos, hC1⟩ := exp_mul_poly_le_const (r := (78125 / 82944 : ℝ))
    (by norm_num) (by norm_num) (A + 2)
  obtain ⟨C_exp2, hC2_pos, hC2⟩ := exp_mul_poly_le_const
    (r := ((9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5)) (by norm_num) (by norm_num) (A + 2)
  let C_step : ℝ :=
    (40 : ℝ) ^ (40 * A + 200) * (4 : ℝ) ^ (8 * (A + 4)) * 16 * C_dec +
      (2 + 2 * (8 : ℝ) ^ (A + 2) * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ (A + 2) * C_exp2)
  refine ⟨C_step, by positivity, fun j hj => ?_⟩
  have := neZero_three_pow (j + 1)
  let j₀ : ℕ := (19 * j) / 20
  let j₁ : ℕ := j + 1 - j₀
  have hj_add : j₀ + j₁ = j + 1 := by dsimp [j₀, j₁]; omega
  have hj₀1 : 1 ≤ j₀ := by dsimp [j₀]; omega
  have hj₁1 : 1 ≤ j₁ := by dsimp [j₀, j₁]; omega
  have hj_le_20 : j ≤ 20 * j₁ := by dsimp [j₀, j₁]; omega
  let D₀ : ℕ := 16 * (A + 4) * (Nat.log 2 (j + 2) + 1)
  have : NeZero (3 ^ j₁) := neZero_three_pow j₁
  let GoodB : List ℕ → Prop := fun l =>
    PrefixGood D₀ l ∧ 7 * j₀ < 4 * l.sum ∧ 5 * l.sum < 11 * j₀
  let φ_good : ℕ → List ℕ → ℝ := fun S_B l =>
    if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then 1 else 0
  let φ_bad : List ℕ → ℝ := fun l => if ¬ GoodB (l.take j₀) then 1 else 0
  let D_goodS : ℕ → ZMod (3 ^ (j + 1)) → ℝ := fun S_B w =>
    geomRealTupleExpect (j₀ + j₁) (fun l =>
      if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_good S_B l else 0)
  let D_bad : ZMod (3 ^ (j + 1)) → ℝ := fun w =>
    geomRealTupleExpect (j₀ + j₁) (fun l =>
      if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_bad l else 0)
  have hdecomp : ∀ w : ZMod (3 ^ (j + 1)),
      syracIterDist (j + 1) (j + 1) w =
        (∑ S_B ∈ Finset.range (3 * j₀ + 1), D_goodS S_B w) + D_bad w := by
    intro w
    dsimp [syracIterDist, D_goodS, D_bad]
    conv_lhs => arg 1; rw [← hj_add]
    have hbd : ∀ S_B ∈ Finset.range (3 * j₀ + 1), ∀ l : List ℕ, l.length = j₀ + j₁ →
        (∀ a ∈ l, 1 ≤ a) →
        0 ≤ (if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_good S_B l else 0) ∧
          (if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_good S_B l else 0) ≤ 1 := by
      intro S_B _ l _ _; dsimp [φ_good]; split_ifs <;> norm_num
    rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.range (3 * j₀ + 1)) (j₀ + j₁) 1
      (by norm_num) _ hbd]
    have hadd := geomRealTupleExpect_add_of_bd (j₀ + j₁) 1 (by norm_num)
      (fun l => ∑ S_B ∈ Finset.range (3 * j₀ + 1),
        if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_good S_B l else 0)
      (fun l => if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_bad l else 0)
      (fun l _ _ => by
        by_cases hw : syracIterOffset (halfMod3Pow (j + 1)) l = w
        · simp only [hw, ↓reduceIte]; dsimp [φ_good]
          constructor
          · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          · by_cases hg : GoodB (l.take j₀)
            · by_cases hs : (l.take j₀).sum ∈ Finset.range (3 * j₀ + 1)
              · simp only [hg, true_and]
                have hite : (∑ S_B ∈ Finset.range (3 * j₀ + 1), if (l.take j₀).sum = S_B then (1 : ℝ) else 0) = 1 := by
                  have h1 : ∀ S_B, (if (l.take j₀).sum = S_B then (1 : ℝ) else 0) =
                      (if S_B = (l.take j₀).sum then 1 else 0) := fun S_B => by simp [eq_comm]
                  simp_rw [h1]
                  rw [Finset.sum_ite_eq' (Finset.range (3 * j₀ + 1)) (l.take j₀).sum]
                  simp [hs]
                rw [hite]
              · simp [hg, hs]
            · simp [hg]
        · simp [hw])
      (fun _ _ _ => by dsimp [φ_bad]; split_ifs <;> norm_num)
    rw [← hadd]
    refine geomRealTupleExpect_congr_len _ _ _ fun l _ _ => ?_
    by_cases hw : syracIterOffset (halfMod3Pow (j + 1)) l = w
    · simp only [hw, ↓reduceIte]
      by_cases hg : GoodB (l.take j₀)
      · have hs_lt : (l.take j₀).sum < 3 * j₀ + 1 := by have := hg.2.2; omega
        have hs_mem : (l.take j₀).sum ∈ Finset.range (3 * j₀ + 1) := Finset.mem_range.mpr hs_lt
        have hbad0 : φ_bad l = 0 := by simp [φ_bad, hg]
        have hgood_sum : (∑ S_B ∈ Finset.range (3 * j₀ + 1), φ_good S_B l) = 1 := by
          dsimp [φ_good]
          have h1 : ∀ S_B, (if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then (1 : ℝ) else 0) =
              if S_B = (l.take j₀).sum then 1 else 0 := fun S_B => by simp [hg, eq_comm]
          simp_rw [h1]
          rw [Finset.sum_ite_eq' (Finset.range (3 * j₀ + 1)) (l.take j₀).sum]
          simp [hs_mem]
        rw [hgood_sum, hbad0, add_zero]
      · have hbad1 : φ_bad l = 1 := by simp [φ_bad, hg]
        have hgood0 : (∑ S_B ∈ Finset.range (3 * j₀ + 1), φ_good S_B l) = 0 :=
          Finset.sum_eq_zero fun S_B _ => by simp [φ_good, hg]
        rw [hgood0, hbad1, zero_add]
    · simp only [hw, ↓reduceIte, Finset.sum_const_zero, zero_add]
  have h_sum_good : ∀ S_B ∈ Finset.range (3 * j₀ + 1),
      ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (D_goodS S_B) w| ≤
        (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) *
          ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2) := by
    intro S_B hSB_mem
    by_cases hSB_cond : 7 * j₀ < 4 * S_B ∧ 5 * S_B < 11 * j₀
    · have h3_le_2 : 3 ^ (j + 1) ≤ 2 ^ S_B := pow_three_mul_lt_sum_cond hj hSB_cond.1
      let P_B : ZMod (3 ^ (j + 1)) → ℝ := fun u =>
        geomRealTupleExpect j₀ (fun l_B =>
          if GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u then 1 else 0)
      have hPB_nonneg : ∀ u, 0 ≤ P_B u := fun u =>
        geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
      have hPB_sum_le : ∑ u : ZMod (3 ^ (j + 1)), P_B u ≤ 1 := by
        dsimp [P_B]
        rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ j₀ 1 (by norm_num)
          (fun u l_B => if GoodB l_B ∧ l_B.sum = S_B ∧
            syracIterOffset (halfMod3Pow (j + 1)) l_B = u then (1 : ℝ) else 0)
          (fun _ _ _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
        refine geomRealTupleExpect_le_const j₀ 1 (by norm_num) _ fun l_B _ _ => ⟨?_, ?_⟩
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        · by_cases hc : GoodB l_B ∧ l_B.sum = S_B
          · have heq : (∑ u : ZMod (3 ^ (j + 1)), if GoodB l_B ∧ l_B.sum = S_B ∧
                syracIterOffset (halfMod3Pow (j + 1)) l_B = u then (1 : ℝ) else 0) =
                ∑ u : ZMod (3 ^ (j + 1)), if u = syracIterOffset (halfMod3Pow (j + 1)) l_B then 1 else 0 :=
              Finset.sum_congr rfl fun u _ => by simp [hc, eq_comm]
            rw [heq, Finset.sum_ite_eq' Finset.univ (syracIterOffset (halfMod3Pow (j + 1)) l_B)]
            simp only [Finset.mem_univ, ↓reduceIte, le_refl]
          · have hzero : (∑ u : ZMod (3 ^ (j + 1)), if GoodB l_B ∧ l_B.sum = S_B ∧
                syracIterOffset (halfMod3Pow (j + 1)) l_B = u then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun u _ => ?_
              by_cases h : GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u
              · exact absurd ⟨h.1, h.2.1⟩ hc
              · simp [h]
            rw [hzero]
            exact zero_le_one
      have hPB_point : ∀ u : ZMod (3 ^ (j + 1)),
          P_B u ≤ ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) / (3 : ℝ) ^ (j + 1) := by
        intro u
        dsimp [P_B]
        have hswap_P : (fun l_B : List ℕ =>
            if GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u then (1 : ℝ) else 0) =
            fun l_B => if l_B.sum = S_B ∧
              (PrefixGood D₀ l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u) then
              (1 : ℝ) else 0 := by
          funext l_B
          by_cases h : l_B.sum = S_B
          · by_cases hg1 : PrefixGood D₀ l_B
            · by_cases ho : syracIterOffset (halfMod3Pow (j + 1)) l_B = u
              · simp [GoodB, h, hSB_cond.1, hSB_cond.2, hg1, ho]
              · simp [GoodB, h, ho]
            · simp [GoodB, h, hg1]
          · simp [h]
        rw [hswap_P, geomRealTupleExpect_eq_finset_sum_of_sum_eq j₀ S_B S_B le_rfl]
        have hflt_card :
            ((boundedTuples S_B j₀).filter (fun l => l.sum = S_B ∧
              (PrefixGood D₀ l ∧ l.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l = u))).card =
            ((boundedTuples S_B j₀).filter (fun l => PrefixGood D₀ l ∧ l.sum = S_B ∧
              syracIterOffset (halfMod3Pow (j + 1)) l = u)).card := by
          congr 1; exact Finset.filter_congr fun _ _ => by tauto
        rw [hflt_card]
        have hcard := rescaled_fiber_card_le hj₀1 (k := j + 1) (S_B := S_B) (D₀ := D₀) u
        have hcard' :
            (((boundedTuples S_B j₀).filter (fun l => PrefixGood D₀ l ∧ l.sum = S_B ∧
              syracIterOffset (halfMod3Pow (j + 1)) l = u)).card : ℝ) ≤
              (j₀ : ℝ) * (2 : ℝ) ^ D₀ * (2 : ℝ) ^ S_B / (3 : ℝ) ^ (j + 1) + 1 := by
          convert hcard using 2
        have hQ3 : (3 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ S_B := by exact_mod_cast h3_le_2
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ S_B := by positivity
        have hinv2 : (1 / 2 : ℝ) ^ S_B = ((2 : ℝ) ^ S_B)⁻¹ := by simp [one_div]
        rw [hinv2]
        have hinv_le : ((2 : ℝ) ^ S_B)⁻¹ ≤ ((3 : ℝ) ^ (j + 1))⁻¹ :=
          (inv_le_inv₀ hpos2 (by positivity)).mpr hQ3
        calc (((boundedTuples S_B j₀).filter _).card : ℝ) * ((2 : ℝ) ^ S_B)⁻¹
            ≤ ((j₀ : ℝ) * (2 : ℝ) ^ D₀ * (2 : ℝ) ^ S_B / (3 : ℝ) ^ (j + 1) + 1) * ((2 : ℝ) ^ S_B)⁻¹ :=
              mul_le_mul_of_nonneg_right hcard' (inv_nonneg.mpr hpos2.le)
          _ = ((j₀ : ℝ) * (2 : ℝ) ^ D₀) / (3 : ℝ) ^ (j + 1) + ((2 : ℝ) ^ S_B)⁻¹ := by
              field_simp [hpos2.ne']
          _ ≤ ((j₀ : ℝ) * (2 : ℝ) ^ D₀) / (3 : ℝ) ^ (j + 1) + ((3 : ℝ) ^ (j + 1))⁻¹ := by
              linarith
          _ = ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) / (3 : ℝ) ^ (j + 1) := by ring
      have hparseval_PB :
          ∑ ξ : ZMod (3 ^ (j + 1)), ‖zmodFT (3 ^ (j + 1)) P_B ξ‖ ^ 2 ≤
            (j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1 := by
        rw [parseval_zmodFT (3 ^ (j + 1)) (Nat.one_le_pow _ _ (by decide)) P_B]
        have hsq_le : ∑ u : ZMod (3 ^ (j + 1)), (P_B u) ^ 2 ≤
            (((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) / (3 : ℝ) ^ (j + 1)) * ∑ u : ZMod (3 ^ (j + 1)), P_B u := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun u _ => ?_
          rw [sq, mul_comm (P_B u) _]
          exact mul_le_mul_of_nonneg_right (hPB_point u) (hPB_nonneg u)
        calc ((3 ^ (j + 1) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ (j + 1)), (P_B u) ^ 2
            ≤ (3 : ℝ) ^ (j + 1) *
                ((((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) / (3 : ℝ) ^ (j + 1)) *
                  ∑ u : ZMod (3 ^ (j + 1)), P_B u) := by
              push_cast; exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
          _ = ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) * ∑ u : ZMod (3 ^ (j + 1)), P_B u := by
              have hne : (3 : ℝ) ^ (j + 1) ≠ 0 := by positivity
              field_simp [hne]
          _ ≤ ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) * 1 :=
              mul_le_mul_of_nonneg_left hPB_sum_le (by positivity)
          _ = (j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1 := mul_one _
      have hFT_fac : ∀ ξ : ZMod (3 ^ (j + 1)), ¬ 3 ∣ ξ.val →
          ‖zmodFT (3 ^ (j + 1)) (D_goodS S_B) ξ‖ ≤
            ‖zmodFT (3 ^ (j + 1)) P_B ξ‖ *
              (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) := by
        intro ξ hndvd
        let ξ₁ : ZMod (3 ^ j₁) := projMod3Pow (j + 1) j₁ (by omega)
          (ξ * (halfMod3Pow (j + 1)) ^ S_B)
        have hndvd1 : ¬ 3 ∣ ξ₁.val := by
          have hnz := not_three_dvd_mul_halfMod3Pow (n := j + 1) (L₀ := S_B) (by omega) hndvd
          have hval_m : ξ₁.val = (ξ * (halfMod3Pow (j + 1)) ^ S_B).val % 3 ^ j₁ := by
            have hcast : ξ₁ = (((ξ * (halfMod3Pow (j + 1)) ^ S_B).val : ℕ) : ZMod (3 ^ j₁)) := by
              dsimp [ξ₁]
              have := map_natCast (projMod3Pow (j + 1) j₁ (by omega))
                (ξ * (halfMod3Pow (j + 1)) ^ S_B).val
              simpa [ZMod.natCast_zmod_val] using this
            rw [hcast, ZMod.val_natCast]
          have h3pow : 3 ∣ 3 ^ j₁ := dvd_pow_self 3 (by omega)
          rw [hval_m]
          intro h3
          exact hnz (Nat.dvd_of_mod_eq_zero (by
            have hm := Nat.mod_mod_of_dvd (ξ * (halfMod3Pow (j + 1)) ^ S_B).val h3pow
            rw [← hm]; exact Nat.dvd_iff_mod_eq_zero.mp h3))
        have hFT_D :
            zmodFT (3 ^ (j + 1)) (D_goodS S_B) ξ =
              zmodFT (3 ^ (j + 1)) P_B ξ * syracIterChar j₁ ξ₁ := by
          dsimp [D_goodS, φ_good, P_B, ξ₁]
          convert goodS_zmodFT_eq j j₀ j₁ hj_add hj₁1 S_B GoodB ξ
        rw [hFT_D, norm_mul]
        exact mul_le_mul_of_nonneg_left (hdec j₁ j₁ hj₁1 le_rfl ξ₁ hndvd1) (norm_nonneg _)
      have hsq_all :
          (∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (D_goodS S_B) w|) ^ 2 ≤
            ((C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) *
              ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) ^ 2 := by
        have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.univ : Finset (ZMod (3 ^ (j + 1))))
          (fun _ : ZMod (3 ^ (j + 1)) => (1 : ℝ))
          (fun w => |liftDiff j (D_goodS S_B) w|)
        have hcs : (∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (D_goodS S_B) w|) ^ 2 ≤
            ((Finset.univ : Finset (ZMod (3 ^ (j + 1)))).card : ℝ) *
              ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (D_goodS S_B) w| ^ 2 := by
          simpa using hcs_raw
        have hcard3 : ((Finset.univ : Finset (ZMod (3 ^ (j + 1)))).card : ℝ) = (3 ^ (j + 1) : ℕ) := by
          rw [Finset.card_univ, ZMod.card]
        have hsq_abs : (∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (D_goodS S_B) w| ^ 2) =
            ∑ w : ZMod (3 ^ (j + 1)), (liftDiff j (D_goodS S_B) w) ^ 2 := by
          refine Finset.sum_congr rfl fun w _ => sq_abs _
        rw [hcard3, hsq_abs, ← parseval_zmodFT (3 ^ (j + 1)) (Nat.one_le_pow _ _ (by decide))] at hcs
        have hFT_sq :
            ∑ ξ : ZMod (3 ^ (j + 1)), ‖zmodFT (3 ^ (j + 1)) (liftDiff j (D_goodS S_B)) ξ‖ ^ 2 ≤
              (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) ^ 2 *
                ∑ ξ : ZMod (3 ^ (j + 1)), ‖zmodFT (3 ^ (j + 1)) P_B ξ‖ ^ 2 := by
          calc ∑ ξ : ZMod (3 ^ (j + 1)), ‖zmodFT (3 ^ (j + 1)) (liftDiff j (D_goodS S_B)) ξ‖ ^ 2
              ≤ ∑ ξ : ZMod (3 ^ (j + 1)),
                  (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) ^ 2 *
                    ‖zmodFT (3 ^ (j + 1)) P_B ξ‖ ^ 2 := by
                refine Finset.sum_le_sum fun ξ _ => ?_
                rw [zmodFT_liftDiff j (D_goodS S_B) ξ]
                split_ifs with h3
                · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
                  positivity
                · have hle := hFT_fac ξ h3
                  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
                  calc ‖zmodFT (3 ^ (j + 1)) (D_goodS S_B) ξ‖ ^ 2
                      ≤ (‖zmodFT (3 ^ (j + 1)) P_B ξ‖ *
                          (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ)))) ^ 2 := hsq
                    _ = (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) ^ 2 *
                          ‖zmodFT (3 ^ (j + 1)) P_B ξ‖ ^ 2 := by ring
            _ = (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) ^ 2 *
                  ∑ ξ : ZMod (3 ^ (j + 1)), ‖zmodFT (3 ^ (j + 1)) P_B ξ‖ ^ 2 :=
                (Finset.mul_sum _ _ _).symm
        have hD0_even : 2 * (D₀ / 2) = D₀ := by
          have hmul : D₀ = 2 * (8 * (A + 4) * (Nat.log 2 (j + 2) + 1)) := by dsimp [D₀]; ring
          rw [hmul, Nat.mul_div_right _ (by decide)]
        have hPB_sq : (j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1 ≤ (((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) ^ 2 := by
          have h2pow : ((2 : ℝ) ^ (D₀ / 2)) ^ 2 = (2 : ℝ) ^ D₀ := by
            rw [← pow_mul, mul_comm, hD0_even]
          have hj_ge1 : (1 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj₀1
          have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ D₀ := one_le_pow₀ (by norm_num)
          have hsq1 : (j₀ : ℝ) + 1 ≤ ((j₀ : ℝ) + 1) ^ 2 := by
            rw [sq]; exact le_mul_of_one_le_right (by linarith) (by linarith)
          have hmul2 : (j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1 ≤ ((j₀ : ℝ) + 1) ^ 2 * (2 : ℝ) ^ D₀ := by
            have hstep : (j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1 ≤ (j₀ : ℝ) * (2 : ℝ) ^ D₀ + (2 : ℝ) ^ D₀ := by
              linarith
            have hstep2 : ((j₀ : ℝ) + 1) * (2 : ℝ) ^ D₀ ≤ ((j₀ : ℝ) + 1) ^ 2 * (2 : ℝ) ^ D₀ :=
              mul_le_mul_of_nonneg_right hsq1 (pow_nonneg (by norm_num) D₀)
            linarith
          rw [mul_pow, h2pow]
          exact hmul2
        calc (∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (D_goodS S_B) w|) ^ 2
            ≤ ∑ ξ : ZMod (3 ^ (j + 1)), ‖zmodFT (3 ^ (j + 1)) (liftDiff j (D_goodS S_B)) ξ‖ ^ 2 := hcs
          _ ≤ (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) ^ 2 *
                ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) :=
              le_trans hFT_sq (mul_le_mul_of_nonneg_left hparseval_PB (by positivity))
          _ ≤ (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) ^ 2 *
                (((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) ^ 2 :=
              mul_le_mul_of_nonneg_left hPB_sq (by positivity)
          _ = ((C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) *
                ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp hsq_all
    · have hzero_fn : D_goodS S_B = 0 := by
        funext w
        dsimp [D_goodS]
        have h00 : geomRealTupleExpect (j₀ + j₁) (fun _ => (0 : ℝ)) = 0 := by
          rw [show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring,
            geomRealTupleExpect_mul_left, zero_mul]
        refine Eq.trans ?_ h00
        refine geomRealTupleExpect_congr_len _ _ _ fun l _ _ => ?_
        by_cases h1 : GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B
        · exact absurd ⟨by rw [← h1.2]; exact h1.1.2.1, by rw [← h1.2]; exact h1.1.2.2⟩ hSB_cond
        · have hfg : φ_good S_B l = 0 := by simp [φ_good, h1]
          simp [hfg]
      have hzero_lift : liftDiff j (D_goodS S_B) = 0 := by
        funext w; unfold liftDiff marginal3; simp [hzero_fn]
      simp only [hzero_lift, Pi.zero_apply, abs_zero, Finset.sum_const_zero]
      positivity
  have h_sum_bad :
      ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j D_bad w| ≤
        2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
    have hpt : ∀ w, |liftDiff j D_bad w| ≤
        D_bad w + (1 / 3 : ℝ) * marginal3 (j + 1) j (Nat.le_succ j) D_bad (projMod3Pow (j + 1) j (Nat.le_succ j) w) := by
      intro w
      have hnn1 : 0 ≤ D_bad w :=
        geomRealTupleExpect_nonneg fun _ _ _ => by dsimp [φ_bad]; split_ifs <;> norm_num
      have hnn2 : 0 ≤ marginal3 (j + 1) j (Nat.le_succ j) D_bad (projMod3Pow (j + 1) j (Nat.le_succ j) w) :=
        marginal3_nonneg (Nat.le_succ j) (fun _ =>
          geomRealTupleExpect_nonneg fun _ _ _ => by dsimp [φ_bad]; split_ifs <;> norm_num) _
      unfold liftDiff
      have hsub := abs_sub_le (D_bad w) 0
        ((1 / 3 : ℝ) * marginal3 (j + 1) j (Nat.le_succ j) D_bad (projMod3Pow (j + 1) j (Nat.le_succ j) w))
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hnn1,
        abs_of_nonneg (mul_nonneg (by norm_num) hnn2)] at hsub
      exact hsub
    have hsum_Dbad : ∑ w : ZMod (3 ^ (j + 1)), D_bad w =
        geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
      dsimp [D_bad]
      rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ (j₀ + j₁) 1 (by norm_num)
        (fun w l => if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_bad l else 0)
        (fun _ _ _ _ _ => by dsimp [φ_bad]; split_ifs <;> norm_num)]
      have hcol : (fun l => ∑ w : ZMod (3 ^ (j + 1)),
          if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_bad l else 0) = φ_bad := by
        funext l
        have h1 : ∀ w, (if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_bad l else 0) =
            if w = syracIterOffset (halfMod3Pow (j + 1)) l then φ_bad l else 0 := fun w => by simp [eq_comm]
        simp_rw [h1]
        rw [Finset.sum_ite_eq' Finset.univ (syracIterOffset (halfMod3Pow (j + 1)) l)]
        simp
      rw [hcol]
      dsimp [φ_bad]
      rw [geomRealTupleExpect_append_split j₀ j₁ (fun l₁ _ => if ¬ GoodB l₁ then (1 : ℝ) else 0)]
      congr 1; funext l₁
      rw [show (fun _ : List ℕ => if ¬ GoodB l₁ then (1 : ℝ) else 0) =
          fun _ => (if ¬ GoodB l₁ then (1 : ℝ) else 0) * 1 by funext _; ring,
        geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]
    have hsum_mrg :
        (1 / 3 : ℝ) * ∑ w : ZMod (3 ^ (j + 1)),
          marginal3 (j + 1) j (Nat.le_succ j) D_bad (projMod3Pow (j + 1) j (Nat.le_succ j) w) =
          ∑ w : ZMod (3 ^ (j + 1)), D_bad w := by
      have : NeZero (3 ^ j) := neZero_three_pow j
      let F := marginal3 (j + 1) j (Nat.le_succ j) D_bad
      let p : ZMod (3 ^ (j + 1)) → ℝ := fun w => F (projMod3Pow (j + 1) j (Nat.le_succ j) w)
      have hmarg_p : ∀ y : ZMod (3 ^ j), marginal3 (j + 1) j (Nat.le_succ j) p y = 3 * F y := by
        intro y
        let w₀ : ZMod (3 ^ (j + 1)) := (y.val : ZMod (3 ^ (j + 1)))
        have hpw0 : projMod3Pow (j + 1) j (Nat.le_succ j) w₀ = y := by
          dsimp [w₀]
          have hm := map_natCast (projMod3Pow (j + 1) j (Nat.le_succ j)) y.val
          change projMod3Pow (j + 1) j (Nat.le_succ j) (y.val : ZMod (3 ^ (j + 1))) = y
          rw [hm, ZMod.natCast_zmod_val]
        rw [← hpw0]
        have hconst : ∑ r ∈ Finset.range 3, p (w₀ + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) =
            ∑ _r ∈ Finset.range 3, F (projMod3Pow (j + 1) j (Nat.le_succ j) w₀) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp [p]
          rw [projMod3Pow_add_kernel]
        rw [← sum_fiber_eq_marginal3 j p w₀, hconst, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]; norm_num
      have hsum_p := marginal3_sum (Nat.le_succ j) p
      have hsum_Fy : ∑ y : ZMod (3 ^ j), F y = ∑ w : ZMod (3 ^ (j + 1)), D_bad w :=
        marginal3_sum (Nat.le_succ j) D_bad
      have hsum_3F : ∑ y : ZMod (3 ^ j), marginal3 (j + 1) j (Nat.le_succ j) p y =
          3 * ∑ y : ZMod (3 ^ j), F y := by
        simp_rw [hmarg_p, ← Finset.mul_sum]
      calc (1 / 3 : ℝ) * ∑ w : ZMod (3 ^ (j + 1)), p w
          = (1 / 3 : ℝ) * (3 * ∑ y : ZMod (3 ^ j), F y) := by rw [← hsum_p, hsum_3F]
        _ = ∑ y : ZMod (3 ^ j), F y := by ring
        _ = ∑ w : ZMod (3 ^ (j + 1)), D_bad w := hsum_Fy
    calc ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j D_bad w|
        ≤ ∑ w : ZMod (3 ^ (j + 1)),
            (D_bad w + (1 / 3 : ℝ) * marginal3 (j + 1) j (Nat.le_succ j) D_bad
              (projMod3Pow (j + 1) j (Nat.le_succ j) w)) := Finset.sum_le_sum fun w _ => hpt w
      _ = ∑ w : ZMod (3 ^ (j + 1)), D_bad w +
            (1 / 3 : ℝ) * ∑ w : ZMod (3 ^ (j + 1)),
              marginal3 (j + 1) j (Nat.le_succ j) D_bad (projMod3Pow (j + 1) j (Nat.le_succ j) w) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
            rw [hsum_mrg, hsum_Dbad]; ring
  have hlift_decomp : ∀ w : ZMod (3 ^ (j + 1)),
      liftDiff j (syracIterDist (j + 1) (j + 1)) w =
        (∑ S_B ∈ Finset.range (3 * j₀ + 1), liftDiff j (D_goodS S_B) w) + liftDiff j D_bad w := by
    intro w
    unfold liftDiff marginal3
    have h1 : (∑ x : ZMod (3 ^ (j + 1)),
        if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
          (∑ S_B ∈ Finset.range (3 * j₀ + 1), D_goodS S_B x) + D_bad x
        else 0) =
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
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      rw [ha]
      congr 1
      have hpush : (∑ x : ZMod (3 ^ (j + 1)),
          if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
            ∑ S_B ∈ Finset.range (3 * j₀ + 1), D_goodS S_B x else 0) =
          ∑ x : ZMod (3 ^ (j + 1)), ∑ S_B ∈ Finset.range (3 * j₀ + 1),
            if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
              D_goodS S_B x else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      rw [hpush, Finset.sum_comm]
    simp_rw [hdecomp, h1]
    rw [Finset.sum_sub_distrib]
    simp_rw [← Finset.mul_sum]
    ring
  have hgood_tot :
      ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (syracIterDist (j + 1) (j + 1)) w| ≤
        (3 * (j₀ : ℝ) + 1) * ((C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) *
          ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) +
        2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
    let Gstep : ℕ → ZMod (3 ^ (j + 1)) → ℝ := D_goodS
    let Bstep : ZMod (3 ^ (j + 1)) → ℝ := D_bad
    have hpt : ∀ w : ZMod (3 ^ (j + 1)),
        |liftDiff j (syracIterDist (j + 1) (j + 1)) w| ≤
          (∑ S_B ∈ Finset.range (3 * j₀ + 1), |liftDiff j (Gstep S_B) w|) + |liftDiff j Bstep w| := by
      intro w
      have hld := hlift_decomp w
      change liftDiff j (syracIterDist (j + 1) (j + 1)) w =
        (∑ S_B ∈ Finset.range (3 * j₀ + 1), liftDiff j (Gstep S_B) w) + liftDiff j Bstep w at hld
      rw [hld]
      have hsum_abs : |∑ S_B ∈ Finset.range (3 * j₀ + 1), liftDiff j (Gstep S_B) w| ≤
          ∑ S_B ∈ Finset.range (3 * j₀ + 1), |liftDiff j (Gstep S_B) w| :=
        Finset.abs_sum_le_sum_abs (fun S_B => liftDiff j (Gstep S_B) w) (Finset.range (3 * j₀ + 1))
      exact le_trans
        (abs_add_le (∑ S_B ∈ Finset.range (3 * j₀ + 1), liftDiff j (Gstep S_B) w) (liftDiff j Bstep w))
        (add_le_add hsum_abs le_rfl)
    calc ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (syracIterDist (j + 1) (j + 1)) w|
        ≤ ∑ w : ZMod (3 ^ (j + 1)),
            ((∑ S_B ∈ Finset.range (3 * j₀ + 1), |liftDiff j (Gstep S_B) w|) +
              |liftDiff j Bstep w|) := Finset.sum_le_sum fun w _ => hpt w
      _ = (∑ S_B ∈ Finset.range (3 * j₀ + 1), ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (Gstep S_B) w|) +
            ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j Bstep w| := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ ≤ (∑ _S_B ∈ Finset.range (3 * j₀ + 1),
              (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) +
            2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
          exact add_le_add (Finset.sum_le_sum h_sum_good) h_sum_bad
      _ = (3 * (j₀ : ℝ) + 1) * ((C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) *
            ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) +
            2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hj_ge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
  have hj1_bd :
      (3 * (j₀ : ℝ) + 1) * ((C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) *
        ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) ≤
      ((40 : ℝ) ^ (40 * A + 200) * (4 : ℝ) ^ (8 * (A + 4)) * 16 * C_dec) *
        ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
    have hj1_pos : (0 : ℝ) < (j₁ : ℝ) := by positivity
    have hj1_r : ((j + 1 : ℕ) : ℝ) ≤ 40 * (j₁ : ℝ) := by
      exact_mod_cast (by omega : j + 1 ≤ 40 * j₁)
    have hrpow1 : (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ)) ≤
        (40 : ℝ) ^ (40 * A + 200) * ((j + 1 : ℕ) : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg hj1_pos.le, Real.rpow_neg hj_pos.le, Real.rpow_natCast, Real.rpow_natCast]
      rw [le_mul_inv_iff₀ (pow_pos hj_pos _), inv_mul_le_iff₀ (pow_pos hj1_pos _)]
      calc (((j + 1 : ℕ) : ℝ) ^ (40 * A + 200))
          ≤ (40 * (j₁ : ℝ)) ^ (40 * A + 200) := pow_le_pow_left₀ (by positivity) hj1_r _
        _ = (40 : ℝ) ^ (40 * A + 200) * (j₁ : ℝ) ^ (40 * A + 200) := by rw [mul_pow]
        _ = (j₁ : ℝ) ^ (40 * A + 200) * (40 : ℝ) ^ (40 * A + 200) := by ring
    have hlog_pow : 2 ^ (Nat.log 2 (j + 2)) ≤ j + 2 := Nat.pow_log_le_self 2 (by omega)
    have hpow2 : (2 : ℝ) ^ (Nat.log 2 (j + 2) + 1) ≤ 4 * ((j + 1 : ℕ) : ℝ) := by
      have hnat : 2 ^ (Nat.log 2 (j + 2) + 1) ≤ 4 * (j + 1) := by rw [pow_succ]; omega
      exact_mod_cast hnat
    have hD0_le : D₀ / 2 ≤ 8 * (A + 4) * (Nat.log 2 (j + 2) + 1) := by
      have hD0_eq : D₀ = 2 * (8 * (A + 4) * (Nat.log 2 (j + 2) + 1)) := by dsimp [D₀]; ring
      rw [hD0_eq, Nat.mul_div_right _ (by decide)]
    have hD0_r : (2 : ℝ) ^ (D₀ / 2) ≤
        (4 : ℝ) ^ (8 * (A + 4)) * ((j + 1 : ℕ) : ℝ) ^ (8 * (A + 4)) := by
      calc (2 : ℝ) ^ (D₀ / 2)
          ≤ (2 : ℝ) ^ (8 * (A + 4) * (Nat.log 2 (j + 2) + 1)) :=
            pow_le_pow_right₀ (by norm_num) hD0_le
        _ = ((2 : ℝ) ^ (Nat.log 2 (j + 2) + 1)) ^ (8 * (A + 4)) := by
            rw [mul_comm, pow_mul]
        _ ≤ (4 * ((j + 1 : ℕ) : ℝ)) ^ (8 * (A + 4)) := pow_le_pow_left₀ (by positivity) hpow2 _
        _ = (4 : ℝ) ^ (8 * (A + 4)) * ((j + 1 : ℕ) : ℝ) ^ (8 * (A + 4)) := mul_pow _ _ _
    have h3j0 : (3 * (j₀ : ℝ) + 1) ≤ 4 * ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 * j₀ + 1 ≤ 4 * (j + 1))
    have hj01_r : ((j₀ : ℝ) + 1) ≤ 4 * ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j₀ + 1 ≤ 4 * (j + 1))
    have hexp_dom : ((j + 1 : ℕ) : ℝ) ^ (8 * (A + 4) + 2) *
        ((j + 1 : ℕ) : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ)) ≤
        ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast ((j + 1 : ℕ) : ℝ) (8 * (A + 4) + 2), ← Real.rpow_add hj_pos]
      refine Real.rpow_le_rpow_of_exponent_le hj_ge1 ?_
      have hle_n : 8 * (A + 4) + 2 + (A + 2) ≤ 40 * A + 200 := by omega
      have hle_r : ((8 * (A + 4) + 2 + (A + 2) : ℕ) : ℝ) ≤ ((40 * A + 200 : ℕ) : ℝ) := by
        exact_mod_cast hle_n
      push_cast at hle_r ⊢
      linarith
    calc (3 * (j₀ : ℝ) + 1) * ((C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) *
            ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2))
        ≤ (4 * ((j + 1 : ℕ) : ℝ)) *
            ((C_dec * ((40 : ℝ) ^ (40 * A + 200) * ((j + 1 : ℕ) : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ)))) *
              (4 * ((j + 1 : ℕ) : ℝ)) * ((4 : ℝ) ^ (8 * (A + 4)) * ((j + 1 : ℕ) : ℝ) ^ (8 * (A + 4)))) := by
          refine mul_le_mul h3j0 ?_ (by positivity) (by positivity)
          refine mul_le_mul (mul_le_mul
            (mul_le_mul_of_nonneg_left hrpow1 hC_pos.le) hj01_r (by positivity) (by positivity))
            hD0_r (by positivity) (by positivity)
      _ = ((40 : ℝ) ^ (40 * A + 200) * (4 : ℝ) ^ (8 * (A + 4)) * 16 * C_dec) *
            (((j + 1 : ℕ) : ℝ) ^ (8 * (A + 4) + 2) *
              ((j + 1 : ℕ) : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) := by
          rw [pow_add ((j + 1 : ℕ) : ℝ) (8 * (A + 4)) 2, pow_two]; ring
      _ ≤ ((40 : ℝ) ^ (40 * A + 200) * (4 : ℝ) ^ (8 * (A + 4)) * 16 * C_dec) *
            ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_dom (by positivity)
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
      · simp only [hg, not_true_eq_false, ↓reduceIte]
        have : 0 ≤ (if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have : 0 ≤ (if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have : 0 ≤ (if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
      · simp only [hg, not_false_eq_true, ↓reduceIte]
        by_cases h1 : PrefixGood D₀ l
        · by_cases h2 : 7 * j₀ < 4 * l.sum
          · have h3 : 11 * j₀ ≤ 5 * l.sum := by
              by_contra hlt
              exact hg ⟨h1, h2, Nat.lt_of_not_ge hlt⟩
            simp only [h1, not_true_eq_false, ↓reduceIte, h3, zero_add]
            have : 0 ≤ (if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            linarith
          · have h2' : 4 * l.sum ≤ 7 * j₀ := Nat.le_of_not_lt h2
            simp only [h1, not_true_eq_false, ↓reduceIte, h2', zero_add]
            have : 0 ≤ (if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            linarith
        · simp only [h1, not_false_eq_true, ↓reduceIte]
          have : 0 ≤ (if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          have : 0 ≤ (if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0) := by split_ifs <;> norm_num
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
      2 * ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
    have hpu := geomRealTupleExpect_prefixBad_union j₀ D₀
    have hlt_pow : j + 1 < 2 ^ (Nat.log 2 (j + 2) + 1) :=
      lt_of_lt_of_le (by omega : j + 1 < j + 2) (Nat.lt_pow_succ_log_self (by decide) (j + 2)).le
    have hinv_le : (1 / 2 : ℝ) ^ (Nat.log 2 (j + 2) + 1) ≤ ((j + 1 : ℕ) : ℝ)⁻¹ := by
      rw [one_div, inv_pow]
      refine inv_anti₀ hj_pos ?_
      exact_mod_cast hlt_pow.le
    have h34_le : (3 / 4 : ℝ) ^ D₀ ≤ (((j + 1 : ℕ) : ℝ)⁻¹) ^ (A + 3) := by
      have hD_ge : 3 * (A + 3) * (Nat.log 2 (j + 2) + 1) ≤ D₀ := by
        dsimp [D₀]
        exact Nat.mul_le_mul_right _ (by omega)
      calc (3 / 4 : ℝ) ^ D₀
          ≤ (3 / 4 : ℝ) ^ (3 * (A + 3) * (Nat.log 2 (j + 2) + 1)) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hD_ge
        _ = ((3 / 4 : ℝ) ^ 3) ^ ((A + 3) * (Nat.log 2 (j + 2) + 1)) := by
            rw [mul_assoc, pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ ((A + 3) * (Nat.log 2 (j + 2) + 1)) :=
            pow_le_pow_left₀ (by positivity) (by norm_num : (3 / 4 : ℝ) ^ 3 ≤ 1 / 2) _
        _ = ((1 / 2 : ℝ) ^ (Nat.log 2 (j + 2) + 1)) ^ (A + 3) := by
            rw [mul_comm, pow_mul]
        _ ≤ (((j + 1 : ℕ) : ℝ)⁻¹) ^ (A + 3) := pow_le_pow_left₀ (by positivity) hinv_le _
    have hj0_le : (j₀ : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j₀ ≤ j + 1)
    have hpow_eq : ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ)⁻¹) ^ (A + 3) =
        ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg hj_pos.le, Real.rpow_natCast, inv_pow, pow_succ']
      field_simp [hj_pos.ne']
    calc 2 * geomRealTupleExpect j₀ (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0)
        ≤ 2 * ((j₀ : ℝ) * (3 / 4 : ℝ) ^ D₀) := mul_le_mul_of_nonneg_left hpu (by norm_num)
      _ ≤ 2 * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ)⁻¹) ^ (A + 3)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hj0_le h34_le (by positivity) (by positivity)) (by norm_num)
      _ = 2 * ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by rw [hpow_eq]
  have hbad_t2 : 2 * geomRealTupleExpect j₀ (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) ≤
      (2 * (8 : ℝ) ^ (A + 2) * C_exp1) * ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
    have hlc := geomRealTupleExpect_lower_chernoff_pow j₀
    have hj_8 : j + 1 ≤ 8 * (j₀ / 4 + 1) := by dsimp [j₀]; omega
    have hj_8r : ((j + 1 : ℕ) : ℝ) ^ (A + 2) ≤
        (8 : ℝ) ^ (A + 2) * ((j₀ / 4 + 1 : ℕ) : ℝ) ^ (A + 2) := by
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ 8 * ((j₀ / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast hj_8
      calc ((j + 1 : ℕ) : ℝ) ^ (A + 2)
          ≤ (8 * ((j₀ / 4 + 1 : ℕ) : ℝ)) ^ (A + 2) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
        _ = (8 : ℝ) ^ (A + 2) * ((j₀ / 4 + 1 : ℕ) : ℝ) ^ (A + 2) := mul_pow _ _ _
    have hprod : ((j + 1 : ℕ) : ℝ) ^ (A + 2) * (78125 / 82944 : ℝ) ^ (j₀ / 4) ≤
        (8 : ℝ) ^ (A + 2) * C_exp1 := by
      calc ((j + 1 : ℕ) : ℝ) ^ (A + 2) * (78125 / 82944 : ℝ) ^ (j₀ / 4)
          ≤ ((8 : ℝ) ^ (A + 2) * ((j₀ / 4 + 1 : ℕ) : ℝ) ^ (A + 2)) * (78125 / 82944 : ℝ) ^ (j₀ / 4) :=
            mul_le_mul_of_nonneg_right hj_8r (pow_nonneg (by norm_num) _)
        _ = (8 : ℝ) ^ (A + 2) * (((j₀ / 4 + 1 : ℕ) : ℝ) ^ (A + 2) * (78125 / 82944 : ℝ) ^ (j₀ / 4)) := by
            ring
        _ ≤ (8 : ℝ) ^ (A + 2) * C_exp1 :=
            mul_le_mul_of_nonneg_left (hC1 (j₀ / 4)) (pow_nonneg (by norm_num) _)
    rw [Real.rpow_neg hj_pos.le, Real.rpow_natCast]
    have hdiv : (78125 / 82944 : ℝ) ^ (j₀ / 4) ≤
        ((8 : ℝ) ^ (A + 2) * C_exp1) * (((j + 1 : ℕ) : ℝ) ^ (A + 2))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hj_pos _), mul_comm]
      exact hprod
    calc 2 * geomRealTupleExpect j₀ (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0)
        ≤ 2 * (78125 / 82944 : ℝ) ^ (j₀ / 4) := mul_le_mul_of_nonneg_left hlc (by norm_num)
      _ ≤ 2 * (((8 : ℝ) ^ (A + 2) * C_exp1) * (((j + 1 : ℕ) : ℝ) ^ (A + 2))⁻¹) :=
          mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ = (2 * (8 : ℝ) ^ (A + 2) * C_exp1) * (((j + 1 : ℕ) : ℝ) ^ (A + 2))⁻¹ := by ring
  have hbad_t3 : 2 * geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0) ≤
      (2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ (A + 2) * C_exp2) *
        ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
    have huc := geomRealTupleExpect_upper_chernoff_eleven_fifths j₀ 0
    simp only [Nat.add_zero] at huc
    let q : ℕ := j₀ / 5
    let r₂ : ℝ := (9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5
    have hq_exp : 11 * q ≤ (11 * j₀ + 4) / 5 := by dsimp [q]; omega
    have hj0_le_q : j₀ ≤ 4 + 5 * q := by dsimp [q]; omega
    have hr_bound : (9 / 10 : ℝ) ^ ((11 * j₀ + 4) / 5) * (5 / 4 : ℝ) ^ j₀ ≤
        (5 / 4 : ℝ) ^ 4 * r₂ ^ q := by
      have h9 : (9 / 10 : ℝ) ^ ((11 * j₀ + 4) / 5) ≤ (9 / 10 : ℝ) ^ (11 * q) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hq_exp
      have h5 : (5 / 4 : ℝ) ^ j₀ ≤ (5 / 4 : ℝ) ^ (4 + 5 * q) :=
        pow_le_pow_right₀ (by norm_num) hj0_le_q
      have h95 : (9 / 10 : ℝ) ^ (11 * q) * (5 / 4 : ℝ) ^ (4 + 5 * q) =
          (5 / 4 : ℝ) ^ 4 * r₂ ^ q := by
        dsimp [r₂]
        rw [pow_add (5 / 4 : ℝ) 4 (5 * q), pow_mul (9 / 10 : ℝ) 11 q,
          pow_mul (5 / 4 : ℝ) 5 q, mul_pow]
        ring
      exact (mul_le_mul h9 h5 (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)).trans_eq h95
    have hj_10 : j + 1 ≤ 10 * (q + 1) := by dsimp [q, j₀]; omega
    have hj_10r : ((j + 1 : ℕ) : ℝ) ^ (A + 2) ≤
        (10 : ℝ) ^ (A + 2) * ((q + 1 : ℕ) : ℝ) ^ (A + 2) := by
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ 10 * ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hj_10
      calc ((j + 1 : ℕ) : ℝ) ^ (A + 2)
          ≤ (10 * ((q + 1 : ℕ) : ℝ)) ^ (A + 2) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
        _ = (10 : ℝ) ^ (A + 2) * ((q + 1 : ℕ) : ℝ) ^ (A + 2) := mul_pow _ _ _
    have hprod : ((j + 1 : ℕ) : ℝ) ^ (A + 2) * r₂ ^ q ≤ (10 : ℝ) ^ (A + 2) * C_exp2 := by
      have hr2_nn : 0 ≤ r₂ := by dsimp [r₂]; positivity
      calc ((j + 1 : ℕ) : ℝ) ^ (A + 2) * r₂ ^ q
          ≤ ((10 : ℝ) ^ (A + 2) * ((q + 1 : ℕ) : ℝ) ^ (A + 2)) * r₂ ^ q :=
            mul_le_mul_of_nonneg_right hj_10r (pow_nonneg hr2_nn q)
        _ = (10 : ℝ) ^ (A + 2) * (((q + 1 : ℕ) : ℝ) ^ (A + 2) * r₂ ^ q) := by ring
        _ ≤ (10 : ℝ) ^ (A + 2) * C_exp2 :=
            mul_le_mul_of_nonneg_left (hC2 q) (pow_nonneg (by norm_num) _)
    rw [Real.rpow_neg hj_pos.le, Real.rpow_natCast]
    have hdiv : r₂ ^ q ≤
        ((10 : ℝ) ^ (A + 2) * C_exp2) * (((j + 1 : ℕ) : ℝ) ^ (A + 2))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hj_pos _), mul_comm]
      exact hprod
    calc 2 * geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0)
        ≤ 2 * ((5 / 4 : ℝ) ^ 4 * r₂ ^ q) :=
          mul_le_mul_of_nonneg_left (le_trans huc hr_bound) (by norm_num)
      _ ≤ 2 * ((5 / 4 : ℝ) ^ 4 *
            (((10 : ℝ) ^ (A + 2) * C_exp2) * (((j + 1 : ℕ) : ℝ) ^ (A + 2))⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv (by positivity)) (by norm_num)
      _ = (2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ (A + 2) * C_exp2) *
            (((j + 1 : ℕ) : ℝ) ^ (A + 2))⁻¹ := by ring
  have hbad_tot : 2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) ≤
      (2 + 2 * (8 : ℝ) ^ (A + 2) * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ (A + 2) * C_exp2) *
        ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
    calc 2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0)
        ≤ 2 * geomRealTupleExpect j₀ (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) +
            (2 * geomRealTupleExpect j₀ (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) +
              2 * geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0)) := by
          linarith [hbad_split]
      _ ≤ 2 * ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) +
            ((2 * (8 : ℝ) ^ (A + 2) * C_exp1) * ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) +
              (2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ (A + 2) * C_exp2) *
                ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) :=
          add_le_add hbad_t1 (add_le_add hbad_t2 hbad_t3)
      _ = (2 + 2 * (8 : ℝ) ^ (A + 2) * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ (A + 2) * C_exp2) *
            ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by ring
  refine le_trans hgood_tot ?_
  calc (3 * (j₀ : ℝ) + 1) * ((C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) *
          ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) +
        2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0)
      ≤ ((40 : ℝ) ^ (40 * A + 200) * (4 : ℝ) ^ (8 * (A + 4)) * 16 * C_dec) *
            ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) +
          (2 + 2 * (8 : ℝ) ^ (A + 2) * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ (A + 2) * C_exp2) *
            ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := add_le_add hj1_bd hbad_tot
    _ = C_step * ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by dsimp [C_step]; ring

end
end CollatzAnalytic

/- APAF Bioinformatics | Section6StepOscillation.lean | Approved | 2026-12-07 -/
