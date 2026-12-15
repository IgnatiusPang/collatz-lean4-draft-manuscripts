/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.ChernoffDiscretePMF
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section7PascalCore
import CollatzAnalytic.Section7HoldPMF
import CollatzAnalytic.Section7PairCombinators
import CollatzAnalytic.Section7RenewalStopEquivA

/-!
# `CollatzAnalytic.Section7RenewalStopEquivB`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology CollatzLean
noncomputable section
open Classical

/-- **Exact `Pascal`–`Stop` Equivalence (`firstThreeFrom R` vs `stopAt R`):**
    Under `geomPairTupleExpect M`, stopping at the first `3` at index `j ≥ R` and conditioning on the
    remaining `M - j` steps equals the `stopAt R` expectation! -/
theorem geomPairTupleExpect_firstThreeFrom_eq_stopAt (R M : ℕ) (hR : 1 ≤ R) (F : ℕ → ℕ → List ℕ → ℝ)
    (hF0 : ∀ j L cs, 0 ≤ F j L cs) (hF1 : ∀ j L cs, F j L cs ≤ 1) :
    geomPairTupleExpect M (fun cs =>
        match firstThreeFrom R cs with
        | none => 0
        | some j => F j (cs.take j).sum (cs.drop j)) =
      ∑ j ∈ Finset.Icc R M, ∑' L : ℕ,
        stopAt R ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L) := by
  induction M using Nat.strong_induction_on generalizing R F with
  | ind M ih =>
    simp only [firstThreeFrom]
    let F' : ℕ → ℕ → List ℕ → ℝ := fun j₀ L₀ rem =>
      if R ≤ j₀ then F j₀ L₀ rem
      else match firstThreeAfter (R - j₀ - 1) rem with
        | none => 0
        | some j' => F (j' + j₀) (L₀ + (rem.take j').sum) (rem.drop j')
    have hsplit : geomPairTupleExpect M (fun cs =>
          match firstThreeAfter (R - 1) cs with
          | none => 0
          | some j => F j (cs.take j).sum (cs.drop j)) =
        geomPairTupleExpect M (fun cs =>
          match firstThreeAfter 0 cs with
          | none => 0
          | some j₀ => F' j₀ (cs.take j₀).sum (cs.drop j₀)) := by
      refine geomPairTupleExpect_congr_len M _ _ fun cs _ _ => ?_
      rw [firstThreeAfter_step_one R hR cs]
      cases hm : firstThreeAfter 0 cs with
      | none => rfl
      | some j₀ =>
        dsimp only [F']
        by_cases hRj : R ≤ j₀
        · rw [if_pos hRj, if_pos hRj]
        · rw [if_neg hRj, if_neg hRj]
          cases hm2 : firstThreeAfter (R - j₀ - 1) (cs.drop j₀) with
          | none => simp
          | some j' =>
            simp only [Option.map_some]
            have hadd_take : (cs.take (j' + j₀)).sum = (cs.take j₀).sum + ((cs.drop j₀).take j').sum := by
              rw [add_comm j' j₀, List.take_add, List.sum_append]
            have hadd_drop : cs.drop (j' + j₀) = (cs.drop j₀).drop j' := by
              rw [add_comm j' j₀, List.drop_drop]
            rw [hadd_take, hadd_drop]
    have hF'0 : ∀ j₀ L₀ rem, 0 ≤ F' j₀ L₀ rem := fun j₀ L₀ rem => by
      dsimp [F']; split_ifs
      · exact hF0 _ _ _
      · cases firstThreeAfter (R - j₀ - 1) rem with
        | none => norm_num
        | some j' => exact hF0 _ _ _
    have hF'1 : ∀ j₀ L₀ rem, F' j₀ L₀ rem ≤ 1 := fun j₀ L₀ rem => by
      dsimp [F']; split_ifs
      · exact hF1 _ _ _
      · cases firstThreeAfter (R - j₀ - 1) rem with
        | none => norm_num
        | some j' => exact hF1 _ _ _
    rw [hsplit]
    erw [firstThreeAfter_zero_eq_hold M F' hF'0 hF'1]
    have hsplit_sum : (∑ j₀ ∈ Finset.Icc 1 M, ∑' L₀ : ℕ,
          holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))] * geomPairTupleExpect (M - j₀) (F' j₀ L₀)) =
        (∑ j₀ ∈ Finset.Icc R M, ∑' L₀ : ℕ, holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))] * geomPairTupleExpect (M - j₀) (F j₀ L₀)) +
          (∑ j₀ ∈ Finset.Ico 1 (min R (M + 1)), ∑' L₀ : ℕ, holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))] *
            ∑ j' ∈ Finset.Icc (R - j₀) (M - j₀), ∑' L' : ℕ,
              stopAt (R - j₀) ![((j' : ℤ)), ((L' : ℤ))] * geomPairTupleExpect ((M - j₀) - j') (F (j' + j₀) (L₀ + L'))) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun j₀ => R ≤ j₀)]
      congr 1
      · have hf_eq : (Finset.Icc 1 M).filter (fun j₀ => R ≤ j₀) = Finset.Icc R M := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; constructor <;> intro h <;> omega
        rw [hf_eq]
        refine Finset.sum_congr rfl fun j₀ hj₀ => tsum_congr fun L₀ => ?_
        have hRj : R ≤ j₀ := (Finset.mem_Icc.mp hj₀).1
        congr 1
        exact geomPairTupleExpect_congr_len (M - j₀) _ _ fun rem _ _ => by dsimp [F']; rw [if_pos hRj]
      · have hf_eq : (Finset.Icc 1 M).filter (fun j₀ => ¬ R ≤ j₀) = Finset.Ico 1 (min R (M + 1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; constructor <;> intro h <;> omega
        rw [hf_eq]
        refine Finset.sum_congr rfl fun j₀ hj₀ => tsum_congr fun L₀ => ?_
        have hj₀_bd := Finset.mem_Ico.mp hj₀
        have hj₀1 : 1 ≤ j₀ := hj₀_bd.1
        have hj₀R : j₀ < R := lt_min_iff.mp hj₀_bd.2 |>.1
        have hj₀M : j₀ ≤ M := Nat.lt_succ_iff.mp (lt_min_iff.mp hj₀_bd.2 |>.2)
        congr 1
        have hcon : geomPairTupleExpect (M - j₀) (F' j₀ L₀) =
            geomPairTupleExpect (M - j₀) (fun rem =>
              match firstThreeFrom (R - j₀) rem with
              | none => 0
              | some j' => F (j' + j₀) (L₀ + (rem.take j').sum) (rem.drop j')) :=
          geomPairTupleExpect_congr_len (M - j₀) _ _ fun rem _ _ => by dsimp [F']; rw [if_neg (by omega)]; rfl
        rw [hcon]
        exact ih (M - j₀) (by omega) (R - j₀) (by omega) (fun j' L' rem => F (j' + j₀) (L₀ + L') rem)
          (fun _ _ _ => hF0 _ _ _) (fun _ _ _ => hF1 _ _ _)
    rw [hsplit_sum]
    have hRHS_expand : (∑ j ∈ Finset.Icc R M, ∑' L : ℕ,
          stopAt R ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L)) =
        (∑ j ∈ Finset.Icc R M, ∑' L : ℕ, holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L)) +
          ∑ j ∈ Finset.Icc R M, ∑' L : ℕ,
            (∑' w : Fin 2 → ℤ, if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then
              holdPMF w * stopAt (R - (w 0).toNat) (![((j : ℤ)), ((L : ℤ))] - w) else 0) *
              geomPairTupleExpect (M - j) (F j L) := by
      have hs_j : ∀ j ∈ Finset.Icc R M,
          (∑' L : ℕ, stopAt R ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L)) =
            (∑' L : ℕ, holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L)) +
            ∑' L : ℕ, (∑' w : Fin 2 → ℤ, if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then
              holdPMF w * stopAt (R - (w 0).toNat) (![((j : ℤ)), ((L : ℤ))] - w) else 0) *
              geomPairTupleExpect (M - j) (F j L) := by
        intro j hj
        have hjR : (R : ℤ) ≤ (j : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have hs_rec : ∀ L : ℕ, stopAt R ![((j : ℤ)), ((L : ℤ))] =
            holdPMF ![((j : ℤ)), ((L : ℤ))] +
              ∑' w : Fin 2 → ℤ, if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then
                holdPMF w * stopAt (R - (w 0).toNat) (![((j : ℤ)), ((L : ℤ))] - w) else 0 := fun L => by
          rw [stopAt_rec_hold R hR ![((j : ℤ)), ((L : ℤ))]]; simp [hjR]
        have hs1 : Summable (fun L : ℕ => holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L)) :=
          Summable.of_nonneg_of_le (fun L => mul_nonneg (holdPMF_nonneg _) (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _))
            (fun L => mul_le_of_le_one_right (holdPMF_nonneg _)
              (geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩))
            (holdPMF_isDiscretePMF.summable.comp_injective (vec2_inj_snd (j : ℤ)))
        have hs_stop : Summable (fun L : ℕ => stopAt R ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L)) :=
          Summable.of_nonneg_of_le (fun L => mul_nonneg (stopAt_nonneg _ _) (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _))
            (fun L => mul_le_of_le_one_right (stopAt_nonneg _ _)
              (geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩))
            ((stopAt_isDiscretePMF R).summable.comp_injective (vec2_inj_snd (j : ℤ)))
        have hs2 : Summable (fun L : ℕ =>
            (∑' w : Fin 2 → ℤ, if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then
              holdPMF w * stopAt (R - (w 0).toNat) (![((j : ℤ)), ((L : ℤ))] - w) else 0) *
              geomPairTupleExpect (M - j) (F j L)) := by
          have hle_st : ∀ L : ℕ,
              (∑' w : Fin 2 → ℤ, if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then
                holdPMF w * stopAt (R - (w 0).toNat) (![((j : ℤ)), ((L : ℤ))] - w) else 0) *
                geomPairTupleExpect (M - j) (F j L) ≤
              stopAt R ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L) := fun L => by
            refine mul_le_mul_of_nonneg_right ?_ (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _)
            rw [hs_rec L]; linarith [holdPMF_nonneg ![((j : ℤ)), ((L : ℤ))]]
          exact Summable.of_nonneg_of_le (fun L => mul_nonneg (tsum_nonneg fun w => by
              split_ifs; exact mul_nonneg (holdPMF_nonneg _) (stopAt_nonneg _ _); exact le_rfl)
            (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _)) hle_st hs_stop
        simp_rw [hs_rec, add_mul]
        exact hs1.tsum_add hs2
      rw [Finset.sum_congr rfl hs_j, Finset.sum_add_distrib]
    rw [hRHS_expand]
    congr 1
    -- For each `j₀ ∈ Ico 1 (min R (M + 1))` and `j ∈ Icc R M`, match the `L`-`L₀` convolution directly via `tsum_prod'`!
    let term : ℕ → ℕ → ℕ → ℕ → ℝ := fun j₀ L₀ j L' =>
      holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))] *
        (stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L' : ℤ))] * geomPairTupleExpect (M - j) (F j (L₀ + L')))
    have hterm_nn : ∀ j₀ L₀ j L', 0 ≤ term j₀ L₀ j L' := fun j₀ L₀ j L' =>
      mul_nonneg (holdPMF_nonneg _) (mul_nonneg (stopAt_nonneg _ _) (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _))
    have hterm_sum_L' : ∀ j₀ L₀ j, Summable (fun L' : ℕ => term j₀ L₀ j L') := by
      intro j₀ L₀ j
      refine Summable.of_nonneg_of_le (fun L' => hterm_nn j₀ L₀ j L') (fun L' => ?_)
        (((stopAt_isDiscretePMF (R - j₀)).summable.comp_injective (vec2_inj_snd ((j - j₀ : ℕ) : ℤ))).mul_left
          (holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))]))
      dsimp [term]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (stopAt_nonneg _ _)
        (geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩)) (holdPMF_nonneg _)
    have hterm_sum_L₀ : ∀ j₀ j, Summable (fun L₀ : ℕ => ∑' L' : ℕ, term j₀ L₀ j L') := by
      intro j₀ j
      refine Summable.of_nonneg_of_le (fun L₀ => tsum_nonneg fun L' => hterm_nn j₀ L₀ j L') (fun L₀ => ?_)
        ((holdPMF_isDiscretePMF.summable.comp_injective (vec2_inj_snd (j₀ : ℤ))).mul_right 1)
      have hs1 : ∑' L' : ℕ, stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L' : ℤ))] * geomPairTupleExpect (M - j) (F j (L₀ + L')) ≤ 1 := by
        have hcomp : Summable (fun L' : ℕ => stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L' : ℤ))]) :=
          (stopAt_isDiscretePMF (R - j₀)).summable.comp_injective (vec2_inj_snd ((j - j₀ : ℕ) : ℤ))
        have hle1 : (∑' L' : ℕ, stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L' : ℤ))]) ≤ ∑' v, stopAt (R - j₀) v :=
          tsum_comp_le_of_nonneg' (stopAt_nonneg _) (stopAt_isDiscretePMF (R - j₀)).summable
            (vec2_inj_snd ((j - j₀ : ℕ) : ℤ))
        refine le_trans (Summable.of_nonneg_of_le (fun L' => mul_nonneg (stopAt_nonneg _ _)
            (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _))
            (fun L' => mul_le_of_le_one_right (stopAt_nonneg _ _)
              (geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩)) hcomp |>.tsum_le_tsum
            (fun L' => mul_le_of_le_one_right (stopAt_nonneg _ _)
              (geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩)) hcomp) ?_
        exact hle1.trans_eq (stopAt_isDiscretePMF (R - j₀)).tsum_eq_one
      rw [show (fun L' : ℕ => term j₀ L₀ j L') = fun L' : ℕ => holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))] *
          (stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L' : ℤ))] * geomPairTupleExpect (M - j) (F j (L₀ + L'))) by ext; rfl]
      rw [tsum_mul_left, mul_one]
      exact mul_le_of_le_one_right (holdPMF_nonneg _) hs1
    -- Express RHS over `(j, j₀, L, L₀)` and shift `L = L₀ + L'`!
    have hRHS_j : ∀ j ∈ Finset.Icc R M,
        (∑' L : ℕ, (∑' w : Fin 2 → ℤ, if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then
            holdPMF w * stopAt (R - (w 0).toNat) (![((j : ℤ)), ((L : ℤ))] - w) else 0) *
            geomPairTupleExpect (M - j) (F j L)) =
        ∑ j₀ ∈ Finset.Ico 1 (min R (M + 1)), ∑' L₀ : ℕ, ∑' L' : ℕ, term j₀ L₀ j L' := by
      intro j hj
      have hjR : R ≤ j := (Finset.mem_Icc.mp hj).1
      have hjM : j ≤ M := (Finset.mem_Icc.mp hj).2
      have hmin : min R (M + 1) = R := min_eq_left (by omega)
      rw [hmin]
      have hterm_w : ∀ L : ℕ,
          (∑' w : Fin 2 → ℤ, if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then
            holdPMF w * stopAt (R - (w 0).toNat) (![((j : ℤ)), ((L : ℤ))] - w) else 0) =
          ∑ j₀ ∈ Finset.Ico 1 R, ∑' L₀ : ℕ, holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))] *
            if L₀ ≤ L then stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L - L₀ : ℕ) : ℤ)] else 0 := by
        intro L
        rw [tsum_hold_fib_eq _ fun w hw => by
          split_ifs with hw0
          · have h0 : holdPMF w = 0 := by unfold holdPMF; rw [if_neg hw]
            rw [h0, zero_mul]
          · rfl]
        have hs_fib : Summable (fun p : ℕ × ℕ =>
            if 1 ≤ (p.1 : ℤ) + 1 ∧ (p.1 : ℤ) + 1 < (R : ℤ) then
              holdPMF ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] *
                stopAt (R - (((p.1 : ℤ) + 1)).toNat) (![((j : ℤ)), ((L : ℤ))] - ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)])
            else 0) :=
          Summable.of_nonneg_of_le
            (fun p => by
              by_cases hp : 1 ≤ (p.1 : ℤ) + 1 ∧ (p.1 : ℤ) + 1 < (R : ℤ)
              · rw [if_pos hp]; exact mul_nonneg (holdPMF_nonneg _) (stopAt_nonneg _ _)
              · rw [if_neg hp])
            (fun p => by
              by_cases hp : 1 ≤ (p.1 : ℤ) + 1 ∧ (p.1 : ℤ) + 1 < (R : ℤ)
              · rw [if_pos hp]
                exact mul_le_of_le_one_right (holdPMF_nonneg _) (isDiscretePMF_le_one (stopAt_isDiscretePMF _) _)
              · rw [if_neg hp]; exact holdPMF_nonneg _)
            (summable_hold_fib holdPMF_isDiscretePMF.summable)
        have hcongr_fib : (∑' p : ℕ × ℕ,
            if 1 ≤ ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] 0 ∧ ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] 0 < (R : ℤ) then
              holdPMF ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] *
                stopAt (R - (![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] 0).toNat) (![((j : ℤ)), ((L : ℤ))] - ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)])
            else 0) =
            ∑' p : ℕ × ℕ,
              if 1 ≤ (p.1 : ℤ) + 1 ∧ (p.1 : ℤ) + 1 < (R : ℤ) then
                holdPMF ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] *
                  stopAt (R - ((p.1 : ℤ) + 1).toNat) (![((j : ℤ)), ((L : ℤ))] - ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)])
              else 0 := tsum_congr fun p => by
          by_cases hp : 1 ≤ (p.1 : ℤ) + 1 ∧ (p.1 : ℤ) + 1 < (R : ℤ)
          · rw [if_pos (by simpa using hp), if_pos hp]; simp only [Matrix.cons_val_zero]
          · rw [if_neg (by simpa using hp), if_neg hp]
        rw [hcongr_fib, hs_fib.tsum_prod' fun p => hs_fib.comp_injective (i := Prod.mk p) (fun _ _ h => (Prod.mk.inj h).2)]
        rw [tsum_eq_sum (s := Finset.range (R - 1)) fun a ha => by
          have ha' : ¬ ((a : ℤ) + 1 < (R : ℤ)) := by simp only [Finset.mem_range] at ha; omega
          rw [tsum_congr fun c => if_neg (fun h => ha' h.2), tsum_zero]]
        refine Finset.sum_bij (fun a _ => a + 1) (fun a ha => Finset.mem_Ico.mpr (by have := Finset.mem_range.mp ha; omega))
          (fun _ _ _ _ h => by omega) (fun j₀ hj₀ => by have ⟨h1, h2⟩ := Finset.mem_Ico.mp hj₀; exact ⟨j₀ - 1, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun a ha => ?_)
        have haR : 1 ≤ (a : ℤ) + 1 ∧ (a : ℤ) + 1 < (R : ℤ) := by have := Finset.mem_range.mp ha; omega
        simp only [haR, and_self, ↓reduceIte, show ((a : ℤ) + 1).toNat = a + 1 by omega]
        have hs_p2 : Summable (fun L₀ : ℕ => holdPMF ![((a + 1 : ℕ) : ℤ), ((L₀ : ℤ))] *
            if L₀ ≤ L then stopAt (R - (a + 1)) ![((j - (a + 1) : ℕ) : ℤ), ((L - L₀ : ℕ) : ℤ)] else 0) :=
          Summable.of_nonneg_of_le (fun L₀ => by split_ifs; exact mul_nonneg (holdPMF_nonneg _) (stopAt_nonneg _ _); exact mul_nonneg (holdPMF_nonneg _) le_rfl)
            (fun L₀ => by split_ifs; exact mul_le_of_le_one_right (holdPMF_nonneg _) (isDiscretePMF_le_one (stopAt_isDiscretePMF _) _); exact mul_le_of_le_one_right (holdPMF_nonneg _) zero_le_one)
            (holdPMF_isDiscretePMF.summable.comp_injective (vec2_inj_snd ((a + 1 : ℕ) : ℤ)))
        have hsub3 := ((hasSum_nat_add_iff' 3).mpr hs_p2.hasSum).tsum_eq
        have h0_lt3 : (∑ i ∈ Finset.range 3, holdPMF ![((a + 1 : ℕ) : ℤ), ((i : ℕ) : ℤ)] *
            (if i ≤ L then stopAt (R - (a + 1)) ![((j - (a + 1) : ℕ) : ℤ), ((L - i : ℕ) : ℤ)] else 0)) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hi3 : i < 3 := Finset.mem_range.mp hi
            have h0' : holdPMF ![((a + 1 : ℕ) : ℤ), ((i : ℕ) : ℤ)] = 0 := by
              unfold holdPMF; rw [if_neg (fun h => by simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h; omega)]
            rw [h0', zero_mul]
        rw [h0_lt3, sub_zero] at hsub3
        rw [← hsub3]
        refine tsum_congr fun p2 => ?_
        have hvec_eq : (![((j : ℤ)), ((L : ℤ))] - ![((a : ℤ) + 1), ((p2 : ℤ) + 3)]) =
            ![((j - (a + 1) : ℕ) : ℤ), (L : ℤ) - ((p2 + 3 : ℕ) : ℤ)] := by
          ext idx; fin_cases idx <;> simp <;> omega
        rw [hvec_eq, show ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) by push_cast; rfl,
          show ((p2 : ℤ) + 3) = ((p2 + 3 : ℕ) : ℤ) by push_cast; rfl]
        by_cases hL : p2 + 3 ≤ L
        · rw [if_pos (by omega), show (L : ℤ) - ((p2 + 3 : ℕ) : ℤ) = ((L - (p2 + 3) : ℕ) : ℤ) by omega]
        · rw [if_neg (by omega), mul_zero]
          have hstop_neg : stopAt (R - (a + 1)) ![((j - (a + 1) : ℕ) : ℤ), (L : ℤ) - ((p2 + 3 : ℕ) : ℤ)] = 0 := by
            by_contra hne
            have h1 := stopAt_support_coord1_nonneg hne
            simp at h1; omega
          rw [hstop_neg, mul_zero]
      have hsumm_j0 : ∀ L : ℕ, ∀ j₀ ∈ Finset.Ico 1 R, Summable (fun L₀ : ℕ =>
          (holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))] *
            if L₀ ≤ L then stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L - L₀ : ℕ) : ℤ)] else 0) *
          geomPairTupleExpect (M - j) (F j L)) := by
        intro L j₀ _
        have hstop_ite_nn : ∀ L₀ : ℕ, 0 ≤ (if L₀ ≤ L then
            stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L - L₀ : ℕ) : ℤ)] else 0) := fun L₀ => by
          by_cases hL : L₀ ≤ L
          · rw [if_pos hL]; exact stopAt_nonneg _ _
          · rw [if_neg hL]
        have hstop_ite_le1 : ∀ L₀ : ℕ, (if L₀ ≤ L then
            stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L - L₀ : ℕ) : ℤ)] else 0) ≤ 1 := fun L₀ => by
          by_cases hL : L₀ ≤ L
          · rw [if_pos hL]; exact isDiscretePMF_le_one (stopAt_isDiscretePMF _) _
          · rw [if_neg hL]; exact zero_le_one
        exact Summable.of_nonneg_of_le
          (fun L₀ => mul_nonneg (mul_nonneg (holdPMF_nonneg _) (hstop_ite_nn L₀))
            (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _))
          (fun L₀ => mul_le_of_le_one_right (mul_nonneg (holdPMF_nonneg _) (hstop_ite_nn L₀))
            (geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩))
          (Summable.of_nonneg_of_le
            (fun L₀ => mul_nonneg (holdPMF_nonneg _) (hstop_ite_nn L₀))
            (fun L₀ => mul_le_of_le_one_right (holdPMF_nonneg _) (hstop_ite_le1 L₀))
            (holdPMF_isDiscretePMF.summable.comp_injective (vec2_inj_snd (j₀ : ℤ))))
      have hpull_L : ∀ L : ℕ,
          (∑' w : Fin 2 → ℤ, if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then
            holdPMF w * stopAt (R - (w 0).toNat) (![((j : ℤ)), ((L : ℤ))] - w) else 0) *
            geomPairTupleExpect (M - j) (F j L) =
          ∑ j₀ ∈ Finset.Ico 1 R, ∑' L₀ : ℕ,
            if L₀ ≤ L then term j₀ L₀ j (L - L₀) else 0 := by
        intro L
        rw [hterm_w L, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₀ _ => ?_
        rw [← tsum_mul_right]
        refine tsum_congr fun L₀ => ?_
        dsimp [term]
        by_cases hL : L₀ ≤ L
        · rw [if_pos hL, if_pos hL, show L₀ + (L - L₀) = L by omega]; ring
        · rw [if_neg hL, if_neg hL, mul_zero, zero_mul]
      -- For each `j₀ ∈ Ico 1 R`, form `T₂ (L₀, L) = if L₀ ≤ L then term j₀ L₀ j (L - L₀) else 0`
      have hconv_j₀ : ∀ j₀ ∈ Finset.Ico 1 R,
          Summable (fun p : ℕ × ℕ => if p.1 ≤ p.2 then term j₀ p.1 j (p.2 - p.1) else 0) ∧
          (∑' L : ℕ, ∑' L₀ : ℕ, if L₀ ≤ L then term j₀ L₀ j (L - L₀) else 0) =
            ∑' L₀ : ℕ, ∑' L' : ℕ, term j₀ L₀ j L' := by
        intro j₀ _
        let T₂ : ℕ × ℕ → ℝ := fun p => if p.1 ≤ p.2 then term j₀ p.1 j (p.2 - p.1) else 0
        have hT₂_nn : ∀ p, 0 ≤ T₂ p := fun p => by dsimp [T₂]; split_ifs; exact hterm_nn _ _ _ _; exact le_rfl
        have hrow_L₀ : ∀ L₀ : ℕ, HasSum (fun L : ℕ => T₂ (L₀, L)) (∑' L' : ℕ, term j₀ L₀ j L') := by
          intro L₀
          rw [← hasSum_nat_add_iff' L₀]
          have h0 : ∑ i ∈ Finset.range L₀, T₂ (L₀, i) = 0 := Finset.sum_eq_zero fun i hi => by
            have : ¬ L₀ ≤ i := by have := Finset.mem_range.mp hi; omega
            dsimp [T₂]; rw [if_neg this]
          rw [h0, sub_zero]
          have hfn : (fun L' : ℕ => T₂ (L₀, L' + L₀)) = fun L' => term j₀ L₀ j L' := by
            ext L'; dsimp [T₂]; rw [if_pos (by omega), Nat.add_sub_cancel]
          rw [hfn]
          exact (hterm_sum_L' j₀ L₀ j).hasSum
        have hprod_T₂ : Summable T₂ := (summable_prod_of_nonneg hT₂_nn).mpr
          ⟨fun L₀ => (hrow_L₀ L₀).summable, by simpa [fun L₀ => (hrow_L₀ L₀).tsum_eq] using hterm_sum_L₀ j₀ j⟩
        refine ⟨hprod_T₂, ?_⟩
        have hswap1 := ((Equiv.prodComm _ _).summable_iff.mpr hprod_T₂).tsum_prod'
          fun L => ((Equiv.prodComm _ _).summable_iff.mpr hprod_T₂).comp_injective fun _ _ h => (Prod.mk.inj h).2
        have hswap2 := hprod_T₂.tsum_prod' fun L₀ => (hrow_L₀ L₀).summable
        calc (∑' L : ℕ, ∑' L₀ : ℕ, T₂ (L₀, L))
            = ∑' q : ℕ × ℕ, T₂ q.swap := hswap1.symm
          _ = ∑' p : ℕ × ℕ, T₂ p := (Equiv.prodComm ℕ ℕ).tsum_eq T₂
          _ = ∑' L₀ : ℕ, ∑' L : ℕ, T₂ (L₀, L) := hswap2
          _ = ∑' L₀ : ℕ, ∑' L' : ℕ, term j₀ L₀ j L' := tsum_congr fun L₀ => (hrow_L₀ L₀).tsum_eq
      have hs_outer_L : ∀ j₀ ∈ Finset.Ico 1 R,
          Summable (fun L : ℕ => ∑' L₀ : ℕ, if L₀ ≤ L then term j₀ L₀ j (L - L₀) else 0) := by
        intro j₀ hj₀
        have hs_swap : Summable (fun p : ℕ × ℕ => if p.2 ≤ p.1 then term j₀ p.2 j (p.1 - p.2) else 0) :=
          ((Equiv.prodComm ℕ ℕ).summable_iff.mpr (hconv_j₀ j₀ hj₀).1).congr fun _ => rfl
        exact ((summable_prod_of_nonneg fun p : ℕ × ℕ => by
          dsimp; split_ifs; exact hterm_nn _ _ _ _; exact le_rfl).mp hs_swap).2
      rw [tsum_congr hpull_L, tsum_finset_sum' (Finset.Ico 1 R) hs_outer_L]
      exact Finset.sum_congr rfl fun j₀ hj₀ => (hconv_j₀ j₀ hj₀).2
    rw [Finset.sum_congr rfl hRHS_j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₀ hj₀ => ?_
    have hj₀R : j₀ < R := lt_min_iff.mp (Finset.mem_Ico.mp hj₀).2 |>.1
    have hj₀M : j₀ ≤ M := Nat.lt_succ_iff.mp (lt_min_iff.mp (Finset.mem_Ico.mp hj₀).2 |>.2)
    have hsum_L₀ : ∀ j ∈ Finset.Icc R M, Summable (fun L₀ : ℕ => ∑' L' : ℕ, term j₀ L₀ j L') :=
      fun j _ => hterm_sum_L₀ j₀ j
    rw [← tsum_finset_sum' (Finset.Icc R M) hsum_L₀]
    refine tsum_congr fun L₀ => ?_
    have heq_f : ∀ j ∈ Finset.Icc R M, (∑' L' : ℕ, term j₀ L₀ j L') =
        holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))] * ∑' L' : ℕ,
          stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L' : ℤ))] * geomPairTupleExpect (M - j) (F j (L₀ + L')) := by
      intro j _; dsimp [term]; rw [← tsum_mul_left]
    rw [Finset.sum_congr rfl heq_f, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun j' _ => j' + j₀)
      (fun j' hj' => by have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj'; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun a _ b _ h => by omega)
      (fun j hj => by have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj; exact ⟨j - j₀, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j' hj' => by
        have := Finset.mem_Icc.mp hj'
        rw [show j' + j₀ - j₀ = j' by omega, show M - (j' + j₀) = M - j₀ - j' by omega])

/-- Centered representative at `(k, l)` without dependent proof argument. -/
def symRepAt (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℤ :=
  if hk : k ≤ n then symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)) else 0

/-- 2-adic valuation of centered representative at `(k, l)`. -/
def pointVal2 (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℕ :=
  val2 (symRepAt n k l ξ).natAbs

/-- Right triangle wall `l + pointVal2 n k l ξ`. -/
def pointWall (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℕ :=
  l + pointVal2 n k l ξ

theorem isBlack_iff_symRepAt {n k l : ℕ} {ξ : ZMod (3 ^ n)} :
    isBlack n k l ξ ↔ k ≤ n ∧ 13 ≤ k ∧ |symRepAt n k l ξ| < (3 : ℤ) ^ (k - 12) := by
  constructor
  · rintro ⟨hk, hk13, hlt⟩; refine ⟨hk, hk13, ?_⟩; simpa [symRepAt, hk] using hlt
  · rintro ⟨hk, hk13, hlt⟩; refine ⟨hk, hk13, ?_⟩; simpa [symRepAt, hk] using hlt

private theorem two_pow_shift_symRepAt_zmod {n k l t : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (ξ : ZMod (3 ^ n)) :
    (2 : ZMod (3 ^ k)) ^ t * ((symRepAt n k (l + t) ξ : ℤ) : ZMod (3 ^ k)) =
      ((symRepAt n k l ξ : ℤ) : ZMod (3 ^ k)) := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  simp only [symRepAt, dif_pos hk, symRep_zmod]
  have hhalf : projMod3Pow n k hk (halfMod3Pow n) = halfMod3Pow k := projMod3Pow_halfMod3Pow n k hk
  have hmul : (2 : ZMod (3 ^ k)) * halfMod3Pow k = 1 := two_mul_halfMod3Pow k
  calc (2 : ZMod (3 ^ k)) ^ t * projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + t))
      = (2 : ZMod (3 ^ k)) ^ t * (projMod3Pow n k hk ξ * (halfMod3Pow k) ^ (l + t)) := by
        rw [map_mul, map_pow, hhalf]
    _ = ((2 : ZMod (3 ^ k)) * halfMod3Pow k) ^ t * (projMod3Pow n k hk ξ * (halfMod3Pow k) ^ l) := by
        rw [mul_pow, pow_add]; ring
    _ = projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l) := by
        rw [hmul, one_pow, one_mul, map_mul, map_pow, hhalf]

/-- **Vertical Concentration After a Wall (`vertical_concentration_after_wall`):**
    If two black points `(k₁, l_wall + t₁)` and `(k₂, l_wall + t₂)` (`k₁ ≤ k₂ ≤ k₁ + H`, `1 ≤ t₁, t₂ ≤ T`)
    share the same odd wall residue `u` at `l_wall`, both have triangle width `val2 ≥ S` with `T + 2*H ≤ S`,
    and `|u| < 3^(k₁ - 12)`, then `3^(k₂ - k₁) < 2^T`, forcing `k₂ - k₁ < T`. -/
theorem vertical_concentration_after_wall {n k₁ k₂ l_wall t₁ t₂ T S H : ℕ}
    (hk₁15 : 15 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂n : k₂ ≤ n) (hH : k₂ - k₁ ≤ H)
    (ht₁1 : 1 ≤ t₁) (ht₁T : t₁ ≤ T) (ht₂1 : 1 ≤ t₂) (ht₂T : t₂ ≤ T)
    (hS_cond : T + 2 * H ≤ S)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (hb₁ : isBlack n k₁ (l_wall + t₁) ξ) (hb₂ : isBlack n k₂ (l_wall + t₂) ξ)
    (hS₁ : S ≤ pointVal2 n k₁ (l_wall + t₁) ξ) (hS₂ : S ≤ pointVal2 n k₂ (l_wall + t₂) ξ)
    (hu_odd : (symRepAt n k₁ l_wall ξ).natAbs % 2 = 1)
    (hu_eq : symRepAt n k₁ l_wall ξ = symRepAt n k₂ l_wall ξ)
    (hu_bd : |symRepAt n k₁ l_wall ξ| < (3 : ℤ) ^ (k₁ - 12)) :
    k₂ - k₁ < T := by
  have : NeZero (3 ^ k₁) := ⟨pow_ne_zero k₁ (by norm_num)⟩
  have : NeZero (3 ^ k₂) := ⟨pow_ne_zero k₂ (by norm_num)⟩
  set u := symRepAt n k₁ l_wall ξ
  set r₁ := symRepAt n k₁ (l_wall + t₁) ξ
  set r₂ := symRepAt n k₂ (l_wall + t₂) ξ
  have hk₁n : k₁ ≤ n := le_trans hk₁₂ hk₂n
  have hmod1 := two_pow_shift_symRepAt_zmod (by omega : 1 ≤ k₁) hk₁n ξ (l := l_wall) (t := t₁)
  have hmod2 := two_pow_shift_symRepAt_zmod (by omega : 1 ≤ k₂) hk₂n ξ (l := l_wall) (t := t₂)
  change ((2 : ZMod (3 ^ k₁)) ^ t₁ * (r₁ : ZMod (3 ^ k₁))) = (u : ZMod (3 ^ k₁)) at hmod1
  change ((2 : ZMod (3 ^ k₂)) ^ t₂ * (r₂ : ZMod (3 ^ k₂))) = ((symRepAt n k₂ l_wall ξ : ℤ) : ZMod (3 ^ k₂)) at hmod2
  rw [← hu_eq] at hmod2
  have hdvd1 : (3 : ℤ) ^ k₁ ∣ (2 : ℤ) ^ t₁ * r₁ - u := by
    have hz : (((2 : ℤ) ^ t₁ * r₁ - u : ℤ) : ZMod (3 ^ k₁)) = 0 := by
      push_cast; exact sub_eq_zero.mpr hmod1
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ t₁ * r₁ - u) (3 ^ k₁)).mp hz
  have hdvd2 : (3 : ℤ) ^ k₂ ∣ (2 : ℤ) ^ t₂ * r₂ - u := by
    have hz : (((2 : ℤ) ^ t₂ * r₂ - u : ℤ) : ZMod (3 ^ k₂)) = 0 := by
      push_cast; exact sub_eq_zero.mpr hmod2
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ t₂ * r₂ - u) (3 ^ k₂)).mp hz
  have h2S_dvd1 : (2 : ℤ) ^ S ∣ r₁ := by
    have hr1_ne : r₁ ≠ 0 := by
      simpa [r₁, symRepAt, hk₁n] using symRep_unit_ne_zero (by omega : 1 ≤ k₁) hk₁n hξ
    have hf := two_pow_val2_mul_oddPart r₁.natAbs (Int.natAbs_pos.mpr hr1_ne)
    exact Int.natCast_dvd.mpr ⟨2 ^ (pointVal2 n k₁ (l_wall + t₁) ξ - S) * oddPart r₁.natAbs, by
      have : pointVal2 n k₁ (l_wall + t₁) ξ = val2 r₁.natAbs := rfl
      calc r₁.natAbs = 2 ^ val2 r₁.natAbs * oddPart r₁.natAbs := hf.symm
        _ = 2 ^ (S + (pointVal2 n k₁ (l_wall + t₁) ξ - S)) * oddPart r₁.natAbs := by rw [← this, Nat.add_sub_cancel' hS₁]
        _ = 2 ^ S * (2 ^ (pointVal2 n k₁ (l_wall + t₁) ξ - S) * oddPart r₁.natAbs) := by rw [pow_add]; ring⟩
  have h2S_dvd2 : (2 : ℤ) ^ S ∣ r₂ := by
    have hr2_ne : r₂ ≠ 0 := by
      simpa [r₂, symRepAt, hk₂n] using symRep_unit_ne_zero (by omega : 1 ≤ k₂) hk₂n hξ
    have hf := two_pow_val2_mul_oddPart r₂.natAbs (Int.natAbs_pos.mpr hr2_ne)
    exact Int.natCast_dvd.mpr ⟨2 ^ (pointVal2 n k₂ (l_wall + t₂) ξ - S) * oddPart r₂.natAbs, by
      have : pointVal2 n k₂ (l_wall + t₂) ξ = val2 r₂.natAbs := rfl
      calc r₂.natAbs = 2 ^ val2 r₂.natAbs * oddPart r₂.natAbs := hf.symm
        _ = 2 ^ (S + (pointVal2 n k₂ (l_wall + t₂) ξ - S)) * oddPart r₂.natAbs := by rw [← this, Nat.add_sub_cancel' hS₂]
        _ = 2 ^ S * (2 ^ (pointVal2 n k₂ (l_wall + t₂) ξ - S) * oddPart r₂.natAbs) := by rw [pow_add]; ring⟩
  have hdvd3_diff : (3 : ℤ) ^ k₁ ∣ (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ := by
    have hk12_dvd : (3 : ℤ) ^ k₁ ∣ (3 : ℤ) ^ k₂ := pow_dvd_pow 3 hk₁₂
    have h2' := dvd_trans hk12_dvd hdvd2
    have hsub := dvd_sub hdvd1 h2'
    rwa [show ((2 : ℤ) ^ t₁ * r₁ - u) - ((2 : ℤ) ^ t₂ * r₂ - u) = (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ by ring] at hsub
  have hdvd2_diff : (2 : ℤ) ^ S ∣ (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ :=
    dvd_sub (dvd_mul_of_dvd_right h2S_dvd1 _) (dvd_mul_of_dvd_right h2S_dvd2 _)
  have hcop : IsCoprime ((2 : ℤ) ^ S) ((3 : ℤ) ^ k₁) :=
    (by decide : IsCoprime (2 : ℤ) 3).pow
  have hdvd_prod : (2 : ℤ) ^ S * (3 : ℤ) ^ k₁ ∣ (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ :=
    hcop.mul_dvd hdvd2_diff hdvd3_diff
  have hr1_bd := (isBlack_iff_symRepAt.mp hb₁).2.2
  have hr2_bd := (isBlack_iff_symRepAt.mp hb₂).2.2
  have hdiff_lt : |(2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂| < (2 : ℤ) ^ S * (3 : ℤ) ^ k₁ := by
    have h1 : |(2 : ℤ) ^ t₁ * r₁| ≤ (2 : ℤ) ^ T * |r₁| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht₁T) (abs_nonneg _)
    have h2 : |(2 : ℤ) ^ t₂ * r₂| ≤ (2 : ℤ) ^ T * |r₂| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht₂T) (abs_nonneg _)
    have htri := abs_sub ((2 : ℤ) ^ t₁ * r₁) ((2 : ℤ) ^ t₂ * r₂)
    have h3_le : (3 : ℤ) ^ (k₂ - 12) ≤ (2 : ℤ) ^ (2 * H) * (3 : ℤ) ^ (k₁ - 12) := by
      have hk_split : k₂ - 12 = (k₂ - k₁) + (k₁ - 12) := by omega
      rw [hk_split, pow_add]
      have h34 : (3 : ℤ) ^ (k₂ - k₁) ≤ (2 : ℤ) ^ (2 * H) := calc
        (3 : ℤ) ^ (k₂ - k₁) ≤ (4 : ℤ) ^ (k₂ - k₁) := pow_le_pow_left₀ (by positivity) (by norm_num) _
        _ = (2 : ℤ) ^ (2 * (k₂ - k₁)) := by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
        _ ≤ (2 : ℤ) ^ (2 * H) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact mul_le_mul_of_nonneg_right h34 (by positivity)
    have hsum_lt : |(2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂| <
        (2 : ℤ) ^ T * (1 + (2 : ℤ) ^ (2 * H)) * (3 : ℤ) ^ (k₁ - 12) := by
      nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) T]
    have hpow_2H : (2 : ℤ) ^ T * (1 + (2 : ℤ) ^ (2 * H)) ≤ 2 * (2 : ℤ) ^ S := by
      have h1_le : (1 : ℤ) ≤ (2 : ℤ) ^ (2 * H) := one_le_pow₀ (by norm_num)
      calc (2 : ℤ) ^ T * (1 + (2 : ℤ) ^ (2 * H))
          ≤ (2 : ℤ) ^ T * (2 * (2 : ℤ) ^ (2 * H)) := by nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) T]
        _ = 2 * (2 : ℤ) ^ (T + 2 * H) := by rw [pow_add]; ring
        _ ≤ 2 * (2 : ℤ) ^ S := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hS_cond) (by norm_num)
    have h3_12 : (2 : ℤ) * (3 : ℤ) ^ (k₁ - 12) < (3 : ℤ) ^ k₁ := by
      have heq : (3 : ℤ) ^ k₁ = (3 : ℤ) ^ 12 * (3 : ℤ) ^ (k₁ - 12) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : 12 ≤ k₁)]
      rw [heq]
      nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) (k₁ - 12), show (2 : ℤ) < (3 : ℤ) ^ 12 by norm_num]
    calc |(2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂|
        < (2 : ℤ) ^ T * (1 + (2 : ℤ) ^ (2 * H)) * (3 : ℤ) ^ (k₁ - 12) := hsum_lt
      _ ≤ (2 * (2 : ℤ) ^ S) * (3 : ℤ) ^ (k₁ - 12) := mul_le_mul_of_nonneg_right hpow_2H (by positivity)
      _ = (2 : ℤ) ^ S * (2 * (3 : ℤ) ^ (k₁ - 12)) := by ring
      _ < (2 : ℤ) ^ S * (3 : ℤ) ^ k₁ := mul_lt_mul_of_pos_left h3_12 (by positivity)
  have heq_zero : (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ = 0 := by
    by_contra hne
    have hdvd_abs : (2 : ℤ) ^ S * (3 : ℤ) ^ k₁ ∣ |(2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂| := by
      rcases abs_choice ((2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂) with hpos | hneg
      · exact hpos.symm ▸ hdvd_prod
      · exact hneg.symm ▸ hdvd_prod.neg_right
    have hle := Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
    omega
  have heq_sides : (2 : ℤ) ^ t₁ * r₁ = (2 : ℤ) ^ t₂ * r₂ := sub_eq_zero.mp heq_zero
  obtain ⟨a₁, ha₁⟩ := hdvd1
  obtain ⟨a₂, ha₂⟩ := hdvd2
  have ha12 : a₁ = a₂ * (3 : ℤ) ^ (k₂ - k₁) := by
    have hk_eq : (3 : ℤ) ^ k₂ = (3 : ℤ) ^ k₁ * (3 : ℤ) ^ (k₂ - k₁) := by
      rw [← pow_add, Nat.add_sub_cancel' hk₁₂]
    have hmul : (3 : ℤ) ^ k₁ * a₁ = (3 : ℤ) ^ k₁ * (a₂ * (3 : ℤ) ^ (k₂ - k₁)) := by
      calc (3 : ℤ) ^ k₁ * a₁ = (2 : ℤ) ^ t₁ * r₁ - u := ha₁.symm
        _ = (2 : ℤ) ^ t₂ * r₂ - u := by rw [heq_sides]
        _ = (3 : ℤ) ^ k₂ * a₂ := ha₂
        _ = (3 : ℤ) ^ k₁ * (a₂ * (3 : ℤ) ^ (k₂ - k₁)) := by rw [hk_eq]; ring
    exact mul_left_cancel₀ (by positivity) hmul
  have ha1_ne : a₁ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ha₁
    have heven : ((2 : ℤ) ^ t₁ * r₁).natAbs % 2 = 0 := by
      have : (2 : ℤ) ∣ (2 : ℤ) ^ t₁ * r₁ := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) r₁
      obtain ⟨q, hq⟩ := this
      have : ((2 : ℤ) ^ t₁ * r₁).natAbs = 2 * q.natAbs := by rw [hq, Int.natAbs_mul]; norm_num
      omega
    have hu_e : u.natAbs % 2 = ((2 : ℤ) ^ t₁ * r₁).natAbs % 2 := by
      have : u = (2 : ℤ) ^ t₁ * r₁ := by linarith
      rw [this]
    omega
  have ha2_ne : a₂ ≠ 0 := fun h0 => ha1_ne (by rw [ha12, h0, zero_mul])
  have h3_le_a1 : (3 : ℤ) ^ (k₂ - k₁) ≤ |a₁| := by
    rw [ha12, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (k₂ - k₁))]
    have h1 : 1 ≤ |a₂| := Int.one_le_abs ha2_ne
    have h3pos : (0 : ℤ) < (3 : ℤ) ^ (k₂ - k₁) := by positivity
    nlinarith
  have ha1_lt : |a₁| < (2 : ℤ) ^ T := by
    have htri : |(2 : ℤ) ^ t₁ * r₁ - u| ≤ (2 : ℤ) ^ t₁ * |r₁| + |u| := by
      have := abs_sub ((2 : ℤ) ^ t₁ * r₁) u
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ t₁)] at this
      exact this
    have hm : (3 : ℤ) ^ k₁ * |a₁| < (3 : ℤ) ^ k₁ * (2 : ℤ) ^ T := by
      calc
        (3 : ℤ) ^ k₁ * |a₁| = |(3 : ℤ) ^ k₁ * a₁| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ k₁)]
        _ = |(2 : ℤ) ^ t₁ * r₁ - u| := by rw [ha₁]
        _ ≤ (2 : ℤ) ^ t₁ * |r₁| + |u| := htri
        _ < (2 : ℤ) ^ T * (3 : ℤ) ^ (k₁ - 12) + (3 : ℤ) ^ (k₁ - 12) := by
          have h1 : (2 : ℤ) ^ t₁ * |r₁| < (2 : ℤ) ^ T * (3 : ℤ) ^ (k₁ - 12) :=
            lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht₁T) (abs_nonneg _))
              (mul_lt_mul_of_pos_left hr1_bd (by positivity))
          linarith
        _ = ((2 : ℤ) ^ T + 1) * (3 : ℤ) ^ (k₁ - 12) := by ring
        _ ≤ (2 : ℤ) ^ T * (3 : ℤ) ^ 12 * (3 : ℤ) ^ (k₁ - 12) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (1 : ℤ) ≤ (2 : ℤ) ^ T := one_le_pow₀ (by norm_num)
          nlinarith [show (2 : ℤ) ≤ (3 : ℤ) ^ 12 by norm_num]
        _ = (3 : ℤ) ^ k₁ * (2 : ℤ) ^ T := by
          have hk_eq : (3 : ℤ) ^ k₁ = (3 : ℤ) ^ 12 * (3 : ℤ) ^ (k₁ - 12) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega : 12 ≤ k₁)]
          rw [hk_eq]; ring
    exact lt_of_mul_lt_mul_left hm (by positivity)
  have h3_lt_2 : (3 : ℤ) ^ (k₂ - k₁) < (2 : ℤ) ^ T := lt_of_le_of_lt h3_le_a1 ha1_lt
  by_contra hnot
  have h3T : (2 : ℤ) ^ T ≤ (3 : ℤ) ^ T := pow_le_pow_left₀ (by norm_num) (by norm_num) T
  have h3k : (3 : ℤ) ^ T ≤ (3 : ℤ) ^ (k₂ - k₁) := pow_le_pow_right₀ (by norm_num) (by omega)
  omega

/-- Odd part of centered representative at `(k, l)`. -/
def oddPartAt (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℕ :=
  oddPart (symRepAt n k l ξ).natAbs

/-- Signed odd representative at wall `pointWall n k l ξ`. -/
def sgnUnitAt (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℤ :=
  if 0 ≤ symRepAt n k l ξ then (oddPartAt n k l ξ : ℤ) else -(oddPartAt n k l ξ : ℤ)

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7RenewalStopEquivB.lean | Approved | 2026-12-07 -/
