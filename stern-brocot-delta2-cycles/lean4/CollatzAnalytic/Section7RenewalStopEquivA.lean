/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ChernoffDiscretePMF
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section7PascalCore
import CollatzAnalytic.Section7HoldPMF
import CollatzAnalytic.Section7PairCombinators

/-!
# `CollatzAnalytic.Section7RenewalStopEquivA`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology CollatzLean
noncomputable section
open Classical

/-- Auxiliary shifted first-`3` search: stops at first `3` once `rem = 0`. -/
def firstThreeAfter : ℕ → List ℕ → Option ℕ
  | _, [] => none
  | 0, c :: cs => if c = 3 then some 1 else (firstThreeAfter 0 cs).map (· + 1)
  | r + 1, _ :: cs => (firstThreeAfter r cs).map (· + 1)

/-- 1-based step index `j` (`R ≤ j ≤ cs.length`) of the first `3` at or after step `R` (requiring `1 ≤ R`). -/
def firstThreeFrom (R : ℕ) (cs : List ℕ) : Option ℕ :=
  firstThreeAfter (R - 1) cs

theorem firstThreeAfter_step_one (R : ℕ) (hR : 1 ≤ R) (cs : List ℕ) :
    firstThreeAfter (R - 1) cs =
      match firstThreeAfter 0 cs with
      | none => none
      | some j₀ =>
        if R ≤ j₀ then some j₀
        else (firstThreeAfter (R - j₀ - 1) (cs.drop j₀)).map (· + j₀) := by
  induction cs generalizing R with
  | nil => simp [firstThreeAfter]
  | cons c cs ih =>
    cases R with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        simp only [Nat.sub_self, firstThreeAfter]
        split_ifs with hc
        · simp
        · cases hm : firstThreeAfter 0 cs with
          | none => simp [hm]
          | some j₀ =>
            simp [hm, show 1 ≤ j₀ + 1 by omega]
      | succ r' =>
        simp only [Nat.succ_sub_one, firstThreeAfter]
        have hih := ih (r' + 1) (by omega)
        simp only [Nat.succ_sub_one] at hih
        by_cases hc : c = 3
        · simp only [hc, ↓reduceIte]
          have hnot : ¬ r' + 2 ≤ 1 := by omega
          simp [hnot, show r' + 2 - 1 - 1 = r' by omega]
        · simp only [hc, ↓reduceIte]
          cases hm : firstThreeAfter 0 cs with
          | none =>
            have hnone : firstThreeAfter r' cs = none := by rw [hih, hm]
            simp [hnone]
          | some j₀ =>
            have hs : firstThreeAfter r' cs =
                if r' + 1 ≤ j₀ then some j₀
                else (firstThreeAfter (r' + 1 - j₀ - 1) (cs.drop j₀)).map (· + j₀) := by
              simpa [hm] using hih
            rw [hs]
            simp only [Option.map_some, List.drop_succ_cons]
            by_cases h1 : r' + 2 ≤ j₀ + 1
            · rw [if_pos (by omega), if_pos h1, Option.map_some]
            · rw [if_neg (by omega), if_neg h1]
              have heq : r' + 1 - j₀ - 1 = r' + 2 - (j₀ + 1) - 1 := by omega
              have heq2 : r' + 2 - (j₀ + 1) - 1 = r' + 1 + 1 - (j₀ + 1) - 1 := by omega
              rw [heq, heq2]; simp only [Option.map_map]
              exact congrArg (fun f => Option.map f _) (funext fun x => by dsimp; omega)

theorem firstThreeAfter_zero_eq_hold (M : ℕ) (F : ℕ → ℕ → List ℕ → ℝ)
    (hF0 : ∀ j L cs, 0 ≤ F j L cs) (hF1 : ∀ j L cs, F j L cs ≤ 1) :
    geomPairTupleExpect M (fun cs =>
        match firstThreeAfter 0 cs with
        | none => 0
        | some j => F j (cs.take j).sum (cs.drop j)) =
      ∑ j ∈ Finset.Icc 1 M, ∑' L : ℕ,
        holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L) := by
  induction M generalizing F with
  | zero => simp [geomPairTupleExpect, firstThreeAfter]
  | @succ M ih =>
    simp only [geomPairTupleExpect, geomPairExpect_eq_pascal_tsum]
    have hsplit_b : ∀ b : ℕ,
        pascalW b * geomPairTupleExpect M (fun cs =>
          match firstThreeAfter 0 (b :: cs) with
          | none => 0
          | some j => F j ((b :: cs).take j).sum ((b :: cs).drop j)) =
        (if b = 3 then (1 / 4 : ℝ) * geomPairTupleExpect M (F 1 3) else 0) +
          ((3 / 4 : ℝ) * pascalPrimeW b *
            ∑ j ∈ Finset.Icc 1 M, ∑' L : ℕ,
              holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) (b + L))) := by
      intro b
      by_cases hb3 : b = 3
      · subst hb3
        rw [pascalW_three, if_pos rfl, pascalPrimeW_three, mul_zero, zero_mul, add_zero]
        have hcon : geomPairTupleExpect M (fun cs =>
              match firstThreeAfter 0 (3 :: cs) with
              | none => 0
              | some j => F j ((3 :: cs).take j).sum ((3 :: cs).drop j)) =
            geomPairTupleExpect M (F 1 3) :=
          geomPairTupleExpect_congr_len M _ _ fun cs _ _ => by simp [firstThreeAfter]
        rw [hcon]
      · rw [pascalW_eq_split b, if_neg hb3, if_neg hb3, zero_add]
        have hcon : geomPairTupleExpect M (fun cs =>
              match firstThreeAfter 0 (b :: cs) with
              | none => 0
              | some j => F j ((b :: cs).take j).sum ((b :: cs).drop j)) =
            geomPairTupleExpect M (fun cs =>
              match firstThreeAfter 0 cs with
              | none => 0
              | some j => F (j + 1) (b + (cs.take j).sum) (cs.drop j)) := by
          refine geomPairTupleExpect_congr_len M _ _ fun cs _ _ => ?_
          simp only [firstThreeAfter, if_neg hb3]
          cases hm : firstThreeAfter 0 cs with
          | none => rfl
          | some j => simp [List.take_succ_cons, List.sum_cons, List.drop_succ_cons]
        rw [hcon, ih (fun j L cs => F (j + 1) (b + L) cs) (fun _ _ _ => hF0 _ _ _) (fun _ _ _ => hF1 _ _ _)]
        ring
    have hs_r1 : Summable (fun b : ℕ => if b = 3 then (1 / 4 : ℝ) * geomPairTupleExpect M (F 1 3) else 0) :=
      summable_of_ne_finset_zero (s := {3}) fun b hb => if_neg (by simpa using hb)
    have hs_r2 : Summable (fun b : ℕ => (3 / 4 : ℝ) * pascalPrimeW b *
        ∑ j ∈ Finset.Icc 1 M, ∑' L : ℕ, holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) (b + L))) := by
      refine Summable.of_nonneg_of_le (fun b => mul_nonneg (mul_nonneg (by norm_num) (pascalPrimeW_nonneg b))
        (Finset.sum_nonneg fun j _ => tsum_nonneg fun L => mul_nonneg (holdPMF_nonneg _)
          (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _))) (fun b => ?_)
        (hasSum_pascalPrimeW.summable.mul_left (3 / 4 : ℝ))
      have hsum_le1 : ∑ j ∈ Finset.Icc 1 M, ∑' L : ℕ,
            holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) (b + L)) ≤ 1 := by
        rw [← ih (fun j L cs => F (j + 1) (b + L) cs) (fun _ _ _ => hF0 _ _ _) (fun _ _ _ => hF1 _ _ _)]
        exact geomPairTupleExpect_le_const M 1 zero_le_one _ fun cs _ _ => by
          cases firstThreeAfter 0 cs with
          | none => norm_num
          | some j => exact ⟨hF0 _ _ _, hF1 _ _ _⟩
      exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (pascalPrimeW_nonneg b)) hsum_le1
    have hIcc_split : (∑ j ∈ Finset.Icc 1 (M + 1), ∑' L : ℕ,
          holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M + 1 - j) (F j L)) =
        (∑' L : ℕ, holdPMF ![((1 : ℕ) : ℤ), ((L : ℤ))] * geomPairTupleExpect (M + 1 - 1) (F 1 L)) +
          ∑ j ∈ Finset.Ioc 1 (M + 1), ∑' L : ℕ,
            holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M + 1 - j) (F j L) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (M + 1)) (fun j => j = 1)]
      congr 1
      · have heq : (Finset.Icc 1 (M + 1)).filter (fun j => j = 1) = {1} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; constructor <;> intro h <;> omega
        rw [heq, Finset.sum_singleton]
      · have heq : (Finset.Icc 1 (M + 1)).filter (fun j => j ≠ 1) = Finset.Ioc 1 (M + 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; constructor <;> intro h <;> omega
        rw [heq]
    rw [tsum_congr hsplit_b, hs_r1.tsum_add hs_r2, tsum_ite_eq, hIcc_split]
    have h1_term : (∑' L : ℕ, holdPMF ![((1 : ℕ) : ℤ), ((L : ℤ))] * geomPairTupleExpect (M + 1 - 1) (F 1 L)) =
        (1 / 4 : ℝ) * geomPairTupleExpect M (F 1 3) := by
      have hfn : ∀ L : ℕ, L ≠ 3 → holdPMF ![((1 : ℕ) : ℤ), ((L : ℤ))] * geomPairTupleExpect (M + 1 - 1) (F 1 L) = 0 := by
        intro L hL3
        by_cases hL3_ge : 3 ≤ L
        · have hp := holdPMF_fib_eq 0 (L - 3)
          have hconv : pascalPrimeConv 0 (L - 3) = 0 := by simp [pascalPrimeConv, show L - 3 ≠ 0 by omega]
          rw [hconv, mul_zero, show ((0 + 1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) by rfl,
            show ((L - 3 + 3 : ℕ) : ℤ) = (L : ℤ) by omega] at hp
          rw [hp, zero_mul]
        · have h0 : holdPMF ![((1 : ℕ) : ℤ), ((L : ℤ))] = 0 := by unfold holdPMF; simp [hL3_ge]
          rw [h0, zero_mul]
      rw [tsum_eq_single 3 hfn]
      have hpmf3 : holdPMF ![((1 : ℕ) : ℤ), ((3 : ℕ) : ℤ)] = 1 / 4 := by
        unfold holdPMF; simp [pascalPrimeConv]
      rw [hpmf3, Nat.add_sub_cancel]
    rw [h1_term]
    congr 1
    have hshift_sum : (∑ j ∈ Finset.Ioc 1 (M + 1), ∑' L : ℕ,
          holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M + 1 - j) (F j L)) =
        ∑ j ∈ Finset.Icc 1 M, ∑' L : ℕ,
          holdPMF ![((j + 1 : ℕ) : ℤ), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) L) := by
      have hIoc : Finset.Ioc 1 (M + 1) = Finset.Ico 2 (M + 2) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro h <;> omega
      rw [hIoc]
      refine Finset.sum_bij (fun j _ => j - 1) (fun j hj => by
        rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega)
        (fun a ha b hb h => by rw [Finset.mem_Ico] at ha hb; omega)
        (fun k hk => by rw [Finset.mem_Icc] at hk; exact ⟨k + 1, Finset.mem_Ico.mpr (by omega), by omega⟩)
        (fun j hj => by rw [Finset.mem_Ico] at hj; rw [show (j - 1 + 1) = j by omega, show M + 1 - j = M - (j - 1) by omega])
    rw [hshift_sum]
    have hs_b_j : ∀ j ∈ Finset.Icc 1 M, Summable (fun b : ℕ =>
        (3 / 4 : ℝ) * pascalPrimeW b * ∑' L : ℕ,
          holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) (b + L))) := by
      intro j _
      refine Summable.of_nonneg_of_le (fun b => mul_nonneg (mul_nonneg (by norm_num) (pascalPrimeW_nonneg b))
        (tsum_nonneg fun L => mul_nonneg (holdPMF_nonneg _) (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _)))
        (fun b => mul_le_of_le_one_right (mul_nonneg (by norm_num) (pascalPrimeW_nonneg b)) ?_)
        (hasSum_pascalPrimeW.summable.mul_left (3 / 4 : ℝ))
      have hsL : Summable (fun L : ℕ => holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) (b + L))) :=
        Summable.of_nonneg_of_le (fun L => mul_nonneg (holdPMF_nonneg _) (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _))
          (fun L => mul_le_of_le_one_right (holdPMF_nonneg _)
            (geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩))
          (holdPMF_isDiscretePMF.summable.comp_injective (vec2_inj_snd (j : ℤ)))
      have htot_le : (∑' L : ℕ, holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) (b + L))) ≤
          ∑' v : Fin 2 → ℤ, holdPMF v := by
        have hcomp : (∑' L : ℕ, holdPMF ![((j : ℤ)), ((L : ℤ))]) ≤ ∑' v : Fin 2 → ℤ, holdPMF v :=
          tsum_comp_le_of_nonneg' holdPMF_nonneg holdPMF_isDiscretePMF.summable (vec2_inj_snd (j : ℤ))
        exact le_trans (hsL.tsum_le_tsum (fun L => mul_le_of_le_one_right (holdPMF_nonneg _)
          (geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩))
          (holdPMF_isDiscretePMF.summable.comp_injective (vec2_inj_snd (j : ℤ)))) hcomp
      exact htot_le.trans_eq holdPMF_isDiscretePMF.tsum_eq_one
    have hpush_b : (∑' b : ℕ, (3 / 4 : ℝ) * pascalPrimeW b * ∑ j ∈ Finset.Icc 1 M, ∑' L : ℕ,
          holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) (b + L))) =
        ∑' b : ℕ, ∑ j ∈ Finset.Icc 1 M, (3 / 4 : ℝ) * pascalPrimeW b * ∑' L : ℕ,
          holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) (b + L)) :=
      tsum_congr fun b => Finset.mul_sum _ _ _
    rw [hpush_b, tsum_finset_sum' (Finset.Icc 1 M) hs_b_j]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    let g_j : ℕ → ℝ := fun L => geomPairTupleExpect (M - j) (F (j + 1) L)
    have hg0 : ∀ L, 0 ≤ g_j L := fun L => geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _
    have hg1 : ∀ L, g_j L ≤ 1 := fun L =>
      geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩
    have hLHS_shift : (∑' L : ℕ, holdPMF ![((j + 1 : ℕ) : ℤ), ((L : ℤ))] * g_j L) =
        ∑' L' : ℕ, holdPMF ![((j + 1 : ℕ) : ℤ), ((L' + 3 : ℕ) : ℤ)] * g_j (L' + 3) := by
      have hsL_g : Summable (fun L : ℕ => holdPMF ![((j + 1 : ℕ) : ℤ), ((L : ℤ))] * g_j L) :=
        Summable.of_nonneg_of_le (fun L => mul_nonneg (holdPMF_nonneg _) (hg0 L))
          (fun L => mul_le_of_le_one_right (holdPMF_nonneg _) (hg1 L))
          (holdPMF_isDiscretePMF.summable.comp_injective (vec2_inj_snd ((j + 1 : ℕ) : ℤ)))
      have hsub := ((hasSum_nat_add_iff' 3).mpr hsL_g.hasSum).tsum_eq
      have h0 : ∑ i ∈ Finset.range 3, holdPMF ![((j + 1 : ℕ) : ℤ), ((i : ℕ) : ℤ)] * g_j i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hi3 : i < 3 := Finset.mem_range.mp hi
          have hpmf0 : holdPMF ![((j + 1 : ℕ) : ℤ), ((i : ℕ) : ℤ)] = 0 := by
            unfold holdPMF; rw [if_neg (fun h => by simp at h; omega)]
          rw [hpmf0, zero_mul]
      rw [h0, sub_zero] at hsub
      exact hsub.symm
    have hRHS_shift : (∑' b : ℕ, (3 / 4 : ℝ) * pascalPrimeW b *
          ∑' L : ℕ, holdPMF ![((j : ℤ)), ((L : ℤ))] * g_j (b + L)) =
        ∑' b : ℕ, (3 / 4 : ℝ) * pascalPrimeW b *
          ∑' L' : ℕ, holdPMF ![((j : ℤ)), ((L' + 3 : ℕ) : ℤ)] * g_j (b + (L' + 3)) := by
      refine tsum_congr fun b => ?_; congr 1
      have hsL_g : Summable (fun L : ℕ => holdPMF ![((j : ℤ)), ((L : ℤ))] * g_j (b + L)) :=
        Summable.of_nonneg_of_le (fun L => mul_nonneg (holdPMF_nonneg _) (hg0 _))
          (fun L => mul_le_of_le_one_right (holdPMF_nonneg _) (hg1 _))
          (holdPMF_isDiscretePMF.summable.comp_injective (vec2_inj_snd (j : ℤ)))
      have hsub := ((hasSum_nat_add_iff' 3).mpr hsL_g.hasSum).tsum_eq
      have h0 : ∑ i ∈ Finset.range 3, holdPMF ![((j : ℤ)), ((i : ℕ) : ℤ)] * g_j (b + i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hi3 : i < 3 := Finset.mem_range.mp hi
          have hpmf0 : holdPMF ![((j : ℤ)), ((i : ℕ) : ℤ)] = 0 := by
            unfold holdPMF; rw [if_neg (fun h => by simp at h; omega)]
          rw [hpmf0, zero_mul]
      rw [h0, sub_zero] at hsub
      exact hsub.symm
    rw [hRHS_shift, hLHS_shift]
    have hL_pmf : (∑' L' : ℕ, holdPMF ![((j + 1 : ℕ) : ℤ), ((L' + 3 : ℕ) : ℤ)] * g_j (L' + 3)) =
        ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j) * ∑' L' : ℕ, pascalPrimeConv j L' * g_j (L' + 3) := by
      have heq : (fun L' : ℕ => holdPMF ![((j + 1 : ℕ) : ℤ), ((L' + 3 : ℕ) : ℤ)] * g_j (L' + 3)) =
          fun L' => ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j) * (pascalPrimeConv j L' * g_j (L' + 3)) := by
        ext L'; rw [holdPMF_fib_eq]; ring
      rw [heq, tsum_mul_left]
    rw [hL_pmf, show j = (j - 1) + 1 by omega]
    rw [pascalPrimeConv_succ_sum (j - 1) (fun L => g_j (L + 3)) (fun _ => hg0 _) (fun _ => hg1 _)]
    have hpow : (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ ((j - 1) + 1) =
        (3 / 4 : ℝ) * ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1)) := by rw [pow_succ']; ring
    rw [hpow, ← tsum_mul_left]
    refine tsum_congr fun b => ?_
    have heq_b : (3 / 4 : ℝ) * ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1)) *
          (pascalPrimeW b * ∑' L' : ℕ, pascalPrimeConv (j - 1) L' * g_j (b + L' + 3)) =
        (3 / 4 : ℝ) * pascalPrimeW b * ∑' L' : ℕ, holdPMF ![(((j - 1) + 1 : ℕ) : ℤ), ((L' + 3 : ℕ) : ℤ)] *
          g_j (b + (L' + 3)) := by
      have hts : (∑' L' : ℕ, ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1)) *
            (pascalPrimeConv (j - 1) L' * g_j (b + L' + 3))) =
          ∑' L' : ℕ, holdPMF ![(((j - 1) + 1 : ℕ) : ℤ), ((L' + 3 : ℕ) : ℤ)] * g_j (b + (L' + 3)) := by
        refine tsum_congr fun L' => ?_
        have hp := holdPMF_fib_eq (j - 1) L'
        rw [hp, show b + (L' + 3) = b + L' + 3 by omega]
        ring
      calc (3 / 4 : ℝ) * ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1)) *
              (pascalPrimeW b * ∑' L' : ℕ, pascalPrimeConv (j - 1) L' * g_j (b + L' + 3))
          = (3 / 4 : ℝ) * pascalPrimeW b *
              (((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1)) * ∑' L' : ℕ, pascalPrimeConv (j - 1) L' * g_j (b + L' + 3)) := by ring
        _ = (3 / 4 : ℝ) * pascalPrimeW b *
              ∑' L' : ℕ, ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1)) *
                (pascalPrimeConv (j - 1) L' * g_j (b + L' + 3)) := by rw [← tsum_mul_left]
        _ = (3 / 4 : ℝ) * pascalPrimeW b *
              ∑' L' : ℕ, holdPMF ![(((j - 1) + 1 : ℕ) : ℤ), ((L' + 3 : ℕ) : ℤ)] * g_j (b + (L' + 3)) := by rw [hts]
    rw [heq_b]

private theorem stopPre_shift_step (m R : ℕ) (hR : 1 ≤ R) (v : Fin 2 → ℤ) :
    stopPre (m + 1) R v = if v 0 < (R : ℤ) then
      ∑' w₁ : Fin 2 → ℤ, (if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
        holdPMF w₁ * stopPre m (R - (w₁ 0).toNat) (v - w₁) else 0) else 0 := by
  induction m generalizing R v with
  | zero =>
    unfold stopPre
    split_ifs with hvR
    · have h1 : (∑' u : Fin 2 → ℤ, if 1 ≤ u 0 then (if 1 ≤ R ∧ v - u = 0 then (1 : ℝ) else 0) * holdPMF u else 0) =
          holdPMF v := by
        have hfn : (fun u : Fin 2 → ℤ => if 1 ≤ u 0 then (if 1 ≤ R ∧ v - u = 0 then (1 : ℝ) else 0) * holdPMF u else 0) =
            fun u => if u = v then holdPMF v else 0 := by
          ext u; by_cases huv : u = v
          · subst huv; by_cases hu1 : 1 ≤ u 0
            · rw [if_pos hu1, if_pos ⟨hR, sub_self u⟩, one_mul, if_pos rfl]
            · have h0 : holdPMF u = 0 := by unfold holdPMF; rw [if_neg (fun h => hu1 h.1)]
              rw [if_neg hu1, if_pos rfl, h0]
          · have hne : ¬ (v - u = 0) := fun h => huv (sub_eq_zero.mp h).symm
            by_cases h1 : 1 ≤ u 0
            · rw [if_pos h1, if_neg (fun h => hne h.2), zero_mul, if_neg huv]
            · rw [if_neg h1, if_neg huv]
        rw [hfn, tsum_eq_single v (fun _ hx => if_neg hx), if_pos rfl]
      have h2 : (∑' w₁ : Fin 2 → ℤ, if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
            holdPMF w₁ * (if 1 ≤ R - (w₁ 0).toNat ∧ v - w₁ = 0 then (1 : ℝ) else 0) else 0) =
          holdPMF v := by
        have hfn : (fun w₁ : Fin 2 → ℤ => if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
              holdPMF w₁ * (if 1 ≤ R - (w₁ 0).toNat ∧ v - w₁ = 0 then (1 : ℝ) else 0) else 0) =
            fun w₁ => if w₁ = v then holdPMF v else 0 := by
          ext w₁; by_cases hwv : w₁ = v
          · subst hwv; by_cases hw1 : 1 ≤ w₁ 0
            · have hsub : 1 ≤ R - (w₁ 0).toNat := by omega
              rw [if_pos ⟨hw1, hvR⟩, if_pos ⟨hsub, sub_self w₁⟩, mul_one, if_pos rfl]
            · have h0 : holdPMF w₁ = 0 := by unfold holdPMF; rw [if_neg (fun h => hw1 h.1)]
              rw [if_neg (fun h => hw1 h.1), if_pos rfl, h0]
          · have hne : ¬ (v - w₁ = 0) := fun h => hwv (sub_eq_zero.mp h).symm
            by_cases h1 : 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ)
            · rw [if_pos h1, if_neg (fun h => hne h.2), mul_zero, if_neg hwv]
            · rw [if_neg h1, if_neg hwv]
        rw [hfn, tsum_eq_single v (fun _ hx => if_neg hx), if_pos rfl]
      simp only [stopPre]; rw [h1, h2]
    · rfl
  | @succ m ih =>
    unfold stopPre
    split_ifs with hvR
    · -- LHS sums over last jump `u`, apply `ih` to `(v - u)`, swap `(u, w₁)`!
      let G : (Fin 2 → ℤ) × (Fin 2 → ℤ) → ℝ := fun p =>
        if 1 ≤ p.1 0 ∧ 1 ≤ p.2 0 ∧ p.2 0 < (R : ℤ) ∧ (v - p.1) 0 < (R : ℤ) then
          holdPMF p.1 * holdPMF p.2 * stopPre m (R - (p.2 0).toNat) ((v - p.2) - p.1)
        else 0
      have hG_nn : ∀ p, 0 ≤ G p := fun p => by
        dsimp [G]; split_ifs
        · exact mul_nonneg (mul_nonneg (holdPMF_nonneg _) (holdPMF_nonneg _)) (stopPre_nonneg _ _ _)
        · exact le_rfl
      have hG_prod : Summable G := by
        refine Summable.of_nonneg_of_le hG_nn (fun p => ?_)
          ((summable_prod_of_nonneg fun p => mul_nonneg (holdPMF_nonneg p.1) (holdPMF_nonneg p.2)).mpr
            ⟨fun u => Summable.mul_left (holdPMF u) holdPMF_isDiscretePMF.summable,
              holdPMF_isDiscretePMF.summable.congr fun u => by
                dsimp only; rw [tsum_mul_left, holdPMF_isDiscretePMF.tsum_eq_one, mul_one]⟩)
        dsimp [G]; split_ifs
        · exact mul_le_of_le_one_right (mul_nonneg (holdPMF_nonneg _) (holdPMF_nonneg _))
            ((stopPre_le_pmfConv _ _ _).trans (pmfConv_le_one holdPMF_isDiscretePMF _ _))
        · exact mul_nonneg (holdPMF_nonneg _) (holdPMF_nonneg _)
      have hrow : ∀ u : Fin 2 → ℤ,
          (∑' w₁ : Fin 2 → ℤ, G (u, w₁)) =
            (if 1 ≤ u 0 then
              (if (v - u) 0 < (R : ℤ) then
                ∑' w₁ : Fin 2 → ℤ, if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
                  holdPMF w₁ * stopPre m (R - (w₁ 0).toNat) (v - u - w₁) else 0 else 0) * holdPMF u else 0) := by
        intro u; by_cases hu1 : 1 ≤ u 0
        · by_cases hvu : (v - u) 0 < (R : ℤ)
          · rw [if_pos hu1, if_pos hvu]
            rw [← tsum_mul_right]
            refine tsum_congr fun w₁ => ?_
            dsimp [G]
            by_cases hw : 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ)
            · rw [if_pos ⟨hu1, hw.1, hw.2, hvu⟩, if_pos hw]
              have hsub : v - w₁ - u = v - u - w₁ := sub_right_comm v w₁ u
              rw [hsub]; ring
            · rw [if_neg hw, if_neg (fun h => hw ⟨h.2.1, h.2.2.1⟩), zero_mul]
          · have h0 : (fun w₁ => G (u, w₁)) = fun _ => 0 := by ext w₁; dsimp [G]; rw [if_neg (fun h => hvu h.2.2.2)]
            rw [h0, tsum_zero, if_pos hu1, if_neg hvu, zero_mul]
        · have h0 : (fun w₁ => G (u, w₁)) = fun _ => 0 := by ext w₁; dsimp [G]; rw [if_neg (fun h => hu1 h.1)]
          rw [h0, tsum_zero, if_neg hu1]
      have hcol : ∀ w₁ : Fin 2 → ℤ,
          (∑' u : Fin 2 → ℤ, G (u, w₁)) =
            (if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
              holdPMF w₁ * (if (v - w₁) 0 < (R : ℤ) then
                ∑' u : Fin 2 → ℤ, if 1 ≤ u 0 then stopPre m (R - (w₁ 0).toNat) ((v - w₁) - u) * holdPMF u else 0 else 0)
            else 0) := by
        intro w₁; by_cases hw : 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ)
        · have hvw_t : (v - w₁) 0 < (R : ℤ) := by simp; omega
          simp only [hw.1, hw.2, and_self, ↓reduceIte, hvw_t]
          rw [← tsum_mul_left]
          refine tsum_congr fun u => ?_
          dsimp [G]
          by_cases hu1 : 1 ≤ u 0
          · have hvu_t : (v - u) 0 < (R : ℤ) := by simp; omega
            rw [if_pos hu1, if_pos ⟨hu1, hw.1, hw.2, hvu_t⟩]; ring
          · rw [if_neg hu1, if_neg (fun h => hu1 h.1), mul_zero]
        · have h0 : (fun u => G (u, w₁)) = fun _ => 0 := by
            ext u; dsimp [G]; rw [if_neg (fun h => hw ⟨h.2.1, h.2.2.1⟩)]
          rw [h0, tsum_zero, if_neg hw]
      have hswap := hG_prod.tsum_prod' (fun u => hG_prod.comp_injective (prod_mk_inj_right u))
      have hswap2 := ((Equiv.prodComm _ _).summable_iff.mpr hG_prod).tsum_prod'
        (fun w₁ => ((Equiv.prodComm _ _).summable_iff.mpr hG_prod).comp_injective (prod_mk_inj_right w₁))
      have heq1 : (∑' u : Fin 2 → ℤ, if 1 ≤ u 0 then
            (if (v - u) 0 < (R : ℤ) then ∑' w₁ : Fin 2 → ℤ, if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
              holdPMF w₁ * stopPre m (R - (w₁ 0).toNat) (v - u - w₁) else 0 else 0) * holdPMF u else 0) =
          (∑' w₁ : Fin 2 → ℤ, if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
            holdPMF w₁ * (if (v - w₁) 0 < (R : ℤ) then ∑' u : Fin 2 → ℤ, if 1 ≤ u 0 then
              stopPre m (R - (w₁ 0).toNat) ((v - w₁) - u) * holdPMF u else 0 else 0) else 0) := by
        calc _ = ∑' u, ∑' w₁, G (u, w₁) := tsum_congr fun u => (hrow u).symm
          _ = ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), G p := hswap.symm
          _ = ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), G p.swap := (Equiv.prodComm _ _).tsum_eq G |>.symm
          _ = ∑' w₁, ∑' u, G (u, w₁) := hswap2
          _ = _ := tsum_congr hcol
      -- Match the inner recursive calls to `ih` on LHS and `stopPre (m+1)` on RHS!
      have hLHS_ih : ∀ u : Fin 2 → ℤ, stopPre (m + 1) R (v - u) =
          if (v - u) 0 < (R : ℤ) then ∑' w₁ : Fin 2 → ℤ, if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
            holdPMF w₁ * stopPre m (R - (w₁ 0).toNat) (v - u - w₁) else 0 else 0 :=
        fun u => ih R hR (v - u)
      have hRHS_rec : ∀ w₁ : Fin 2 → ℤ, 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) →
          stopPre (m + 1) (R - (w₁ 0).toNat) (v - w₁) =
            if (v - w₁) 0 < (R : ℤ) then ∑' u : Fin 2 → ℤ, if 1 ≤ u 0 then
              stopPre m (R - (w₁ 0).toNat) ((v - w₁) - u) * holdPMF u else 0 else 0 := by
        intro w₁ hw
        have hlt_eq : ((v - w₁) 0 < (R - (w₁ 0).toNat : ℕ)) ↔ (v - w₁) 0 < (R : ℤ) := by
          have : (v - w₁) 0 = v 0 - w₁ 0 := by simp
          omega
        conv_lhs => unfold stopPre
        by_cases h1 : (v - w₁) 0 < (R : ℤ)
        · rw [if_pos (hlt_eq.mpr h1), if_pos h1]
        · rw [if_neg (mt hlt_eq.mp h1), if_neg h1]
      calc ∑' u : Fin 2 → ℤ, (if 1 ≤ u 0 then stopPre (m + 1) R (v - u) * holdPMF u else 0)
          = ∑' u : Fin 2 → ℤ, (if 1 ≤ u 0 then
              (if (v - u) 0 < (R : ℤ) then ∑' w₁ : Fin 2 → ℤ, if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
                holdPMF w₁ * stopPre m (R - (w₁ 0).toNat) (v - u - w₁) else 0 else 0) * holdPMF u else 0) :=
            tsum_congr fun u => by
              by_cases hu : 1 ≤ u 0
              · rw [if_pos hu, if_pos hu, hLHS_ih u]
              · rw [if_neg hu, if_neg hu]
        _ = _ := heq1
        _ = ∑' w₁ : Fin 2 → ℤ, if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
              holdPMF w₁ * stopPre (m + 1) (R - (w₁ 0).toNat) (v - w₁) else 0 :=
            tsum_congr fun w₁ => by
              by_cases hw : 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ)
              · rw [if_pos hw, if_pos hw, hRHS_rec w₁ hw]
              · rw [if_neg hw, if_neg hw]
    · rfl

theorem stopAt_rec_hold (R : ℕ) (hR : 1 ≤ R) (v : Fin 2 → ℤ) :
    stopAt R v = if (R : ℤ) ≤ v 0 then
      holdPMF v + ∑' w : Fin 2 → ℤ,
        (if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then holdPMF w * stopAt (R - (w 0).toNat) (v - w) else 0)
    else 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0) with ⟨r, rfl⟩
  have hsr : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
  conv_lhs => simp only [stopAt]
  rw [hsr]
  by_cases hvR : (r : ℤ) + 1 ≤ v 0
  · rw [if_pos hvR, if_pos hvR, Finset.sum_range_succ']
    have hm0 : (∑' w : Fin 2 → ℤ, stopPre 0 (r + 1) w * holdPMF (v - w)) = holdPMF v := by
      have hfn : (fun w : Fin 2 → ℤ => stopPre 0 (r + 1) w * holdPMF (v - w)) =
          fun w => if w = 0 then holdPMF v else 0 := by
        ext w; unfold stopPre; by_cases hw : w = 0
        · subst hw; rw [if_pos ⟨hR, rfl⟩, one_mul, sub_zero, if_pos rfl]
        · rw [if_neg (fun h => hw h.2), zero_mul, if_neg hw]
      rw [hfn, tsum_eq_single 0 (fun _ hw => if_neg hw), if_pos rfl]
    rw [hm0, add_comm]
    congr 1
    let K : ℕ → (Fin 2 → ℤ) → ℝ := fun m w₁ =>
      if 1 ≤ w₁ 0 ∧ w₁ 0 < (r : ℤ) + 1 then
        holdPMF w₁ * ∑' w' : Fin 2 → ℤ, stopPre m ((r + 1) - (w₁ 0).toNat) w' * holdPMF ((v - w₁) - w')
      else 0
    have hK_step : ∀ m : ℕ, (∑' w : Fin 2 → ℤ, stopPre (m + 1) (r + 1) w * holdPMF (v - w)) =
        ∑' w₁ : Fin 2 → ℤ, K m w₁ := by
      intro m
      let H : (Fin 2 → ℤ) × (Fin 2 → ℤ) → ℝ := fun p =>
        if 1 ≤ p.2 0 ∧ p.2 0 < (r : ℤ) + 1 ∧ p.1 0 < (r : ℤ) + 1 then
          holdPMF p.2 * stopPre m ((r + 1) - (p.2 0).toNat) (p.1 - p.2) * holdPMF (v - p.1)
        else 0
      have hH_nn : ∀ p, 0 ≤ H p := fun p => by
        dsimp [H]; split_ifs
        · exact mul_nonneg (mul_nonneg (holdPMF_nonneg _) (stopPre_nonneg _ _ _)) (holdPMF_nonneg _)
        · exact le_rfl
      have hH_sum : Summable H := by
        refine Summable.of_nonneg_of_le hH_nn (fun p => ?_)
          ((summable_prod_of_nonneg fun p => mul_nonneg (holdPMF_nonneg (v - p.1)) (holdPMF_nonneg p.2)).mpr
            ⟨fun w => Summable.mul_left (holdPMF (v - w)) holdPMF_isDiscretePMF.summable,
              ((Equiv.subLeft v).summable_iff.mpr holdPMF_isDiscretePMF.summable).congr fun w => by
                simp only [Function.comp_apply, Equiv.subLeft_apply]
                rw [tsum_mul_left, holdPMF_isDiscretePMF.tsum_eq_one, mul_one]⟩)
        dsimp [H]; split_ifs
        · calc holdPMF p.2 * stopPre m ((r + 1) - (p.2 0).toNat) (p.1 - p.2) * holdPMF (v - p.1)
              ≤ holdPMF p.2 * 1 * holdPMF (v - p.1) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  ((stopPre_le_pmfConv _ _ _).trans (pmfConv_le_one holdPMF_isDiscretePMF _ _)) (holdPMF_nonneg _))
                  (holdPMF_nonneg _)
            _ = holdPMF (v - p.1) * holdPMF p.2 := by ring
        · exact mul_nonneg (holdPMF_nonneg _) (holdPMF_nonneg _)
      have hH_row : ∀ w : Fin 2 → ℤ, (∑' w₁ : Fin 2 → ℤ, H (w, w₁)) = stopPre (m + 1) (r + 1) w * holdPMF (v - w) := by
        intro w
        have hsh := stopPre_shift_step m (r + 1) hR w
        simp only [hsr] at hsh
        rw [hsh]
        by_cases hwR : w 0 < (r : ℤ) + 1
        · rw [if_pos hwR, ← tsum_mul_right]
          refine tsum_congr fun w₁ => ?_; dsimp [H]
          by_cases hw1 : 1 ≤ w₁ 0 ∧ w₁ 0 < (r : ℤ) + 1
          · rw [if_pos hw1, if_pos ⟨hw1.1, hw1.2, hwR⟩]
          · have hnot : ¬ (1 ≤ w₁ 0 ∧ w₁ 0 < (r : ℤ) + 1 ∧ w 0 < (r : ℤ) + 1) := fun h => hw1 ⟨h.1, h.2.1⟩
            rw [if_neg hw1, if_neg hnot, zero_mul]
        · have hz : (fun w₁ => H (w, w₁)) = fun _ => 0 := by ext w₁; dsimp [H]; rw [if_neg (fun h => hwR h.2.2)]
          rw [hz, tsum_zero, if_neg hwR, zero_mul]
      have hH_col : ∀ w₁ : Fin 2 → ℤ, (∑' w : Fin 2 → ℤ, H (w, w₁)) = K m w₁ := by
        intro w₁; dsimp [K]
        by_cases hw1 : 1 ≤ w₁ 0 ∧ w₁ 0 < (r : ℤ) + 1
        · rw [if_pos hw1]
          let sh : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) := Equiv.addRight w₁
          rw [← sh.tsum_eq, ← tsum_mul_left]
          refine tsum_congr fun w' => ?_; dsimp [H, sh]
          by_cases hstop0 : stopPre m ((r + 1) - (w₁ 0).toNat) w' = 0
          · by_cases hlt : (w' + w₁) 0 < (r : ℤ) + 1
            · rw [if_pos ⟨hw1.1, hw1.2, hlt⟩, add_sub_cancel_right, hstop0, mul_zero, zero_mul, zero_mul, mul_zero]
            · rw [if_neg (fun h => hlt h.2.2), hstop0, zero_mul, mul_zero]
          · have hsupp := (stopPre_support hstop0).2.1
            have hlt : (w' + w₁) 0 < (r : ℤ) + 1 := by simp; omega
            have heq_sub : v - (w' + w₁) = (v - w₁) - w' := by ext i; simp; ring
            rw [if_pos ⟨hw1.1, hw1.2, hlt⟩, add_sub_cancel_right, heq_sub]
            ring
        · have hz : (fun w => H (w, w₁)) = fun _ => 0 := by ext w; dsimp [H]; rw [if_neg (fun h => hw1 ⟨h.1, h.2.1⟩)]
          rw [hz, tsum_zero, if_neg hw1]
      have hsw : (∑' p, H p) = ∑' w₁, ∑' w, H (w, w₁) := by
        rw [← (Equiv.prodComm (Fin 2 → ℤ) (Fin 2 → ℤ)).tsum_eq H]
        exact ((Equiv.prodComm _ _).summable_iff.mpr hH_sum).tsum_prod'
          (fun w₁ => ((Equiv.prodComm _ _).summable_iff.mpr hH_sum).comp_injective (prod_mk_inj_right w₁))
      rw [← tsum_congr hH_row, ← hH_sum.tsum_prod' (fun w => hH_sum.comp_injective (prod_mk_inj_right w)), hsw]
      exact tsum_congr hH_col
    simp_rw [hK_step]
    have hK_sum : ∀ m ∈ Finset.range r, Summable (K m) := by
      intro m _
      refine Summable.of_nonneg_of_le (fun w₁ => by
        dsimp [K]; split_ifs
        · exact mul_nonneg (holdPMF_nonneg _) (tsum_nonneg fun w' => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _))
        · exact le_rfl) (fun w₁ => ?_) holdPMF_isDiscretePMF.summable
      dsimp [K]; split_ifs
      · have hs' : Summable (fun w' => stopPre m ((r + 1) - (w₁ 0).toNat) w' * holdPMF ((v - w₁) - w')) :=
          Summable.of_nonneg_of_le (fun w' => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _))
            (fun w' => mul_le_of_le_one_left (holdPMF_nonneg _)
              ((stopPre_le_pmfConv _ _ _).trans (pmfConv_le_one holdPMF_isDiscretePMF _ _)))
            ((Equiv.subLeft (v - w₁)).summable_iff.mpr holdPMF_isDiscretePMF.summable)
        have hle1 : (∑' w', stopPre m ((r + 1) - (w₁ 0).toNat) w' * holdPMF ((v - w₁) - w')) ≤ 1 :=
          (hs'.tsum_le_tsum (fun w' => mul_le_of_le_one_left (holdPMF_nonneg _)
            ((stopPre_le_pmfConv _ _ _).trans (pmfConv_le_one holdPMF_isDiscretePMF _ _)))
            ((Equiv.subLeft (v - w₁)).summable_iff.mpr holdPMF_isDiscretePMF.summable)).trans_eq
            (((Equiv.subLeft (v - w₁)).tsum_eq holdPMF).trans holdPMF_isDiscretePMF.tsum_eq_one)
        exact mul_le_of_le_one_right (holdPMF_nonneg _) hle1
      · exact holdPMF_nonneg _
    rw [← tsum_finset_sum' (Finset.range r) hK_sum]
    refine tsum_congr fun w => ?_
    by_cases hw : 1 ≤ w 0 ∧ w 0 < (r : ℤ) + 1
    · have hK_eq : ∀ m, K m w = holdPMF w * ∑' w' : Fin 2 → ℤ,
          stopPre m ((r + 1) - (w 0).toNat) w' * holdPMF ((v - w) - w') := fun m => if_pos hw
      simp_rw [hK_eq]
      rw [if_pos hw, ← Finset.mul_sum]
      congr 1
      have hRw : ((r + 1) - (w 0).toNat : ℕ) = ((r + 1) - (w 0).toNat - 1) + 1 := by omega
      have hvw_ge : (((r + 1) - (w 0).toNat : ℕ) : ℤ) ≤ (v - w) 0 := by simp; omega
      have hstop_eq : stopAt ((r + 1) - (w 0).toNat) (v - w) =
          ∑ m ∈ Finset.range ((r + 1) - (w 0).toNat), ∑' w' : Fin 2 → ℤ,
            stopPre m ((r + 1) - (w 0).toNat) w' * holdPMF ((v - w) - w') := by
        conv_lhs => rw [hRw]; simp only [stopAt]
        rw [show (((r + 1) - (w 0).toNat - 1 : ℕ) : ℤ) + 1 = (((r + 1) - (w 0).toNat : ℕ) : ℤ) by omega,
          show (r + 1) - (w 0).toNat - 1 + 1 = (r + 1) - (w 0).toNat by omega, if_pos hvw_ge]
      rw [hstop_eq]
      have hge_zero : ∀ m : ℕ, (r + 1) - (w 0).toNat ≤ m →
          (∑' w' : Fin 2 → ℤ, stopPre m ((r + 1) - (w 0).toNat) w' * holdPMF ((v - w) - w')) = 0 := by
        intro m hm
        simp [stopPre_eq_zero_of_le hm]
      have hsub_le : (r + 1) - (w 0).toNat ≤ r := by omega
      rw [← Finset.sum_subset (Finset.range_mono hsub_le) fun m _ hm_not =>
        hge_zero m (by rw [Finset.mem_range] at hm_not; omega)]
    · have hz : ∀ m ∈ Finset.range r, K m w = 0 := fun m _ => by dsimp [K]; rw [if_neg hw]
      rw [Finset.sum_eq_zero hz, if_neg hw]
  · rw [if_neg hvR, if_neg hvR]

theorem stopAt_support_coord1_nonneg {R : ℕ} {v : Fin 2 → ℤ} (h : stopAt R v ≠ 0) : 0 ≤ v 1 := by
  induction R with
  | zero => simp only [stopAt] at h; split_ifs at h with hv; rw [hv]; simp; contradiction
  | succ R _ =>
    simp only [stopAt] at h; split_ifs at h with hv
    · by_contra hneg
      have hz : ∑ m ∈ Finset.range (R + 1), ∑' w : Fin 2 → ℤ, stopPre m (R + 1) w * holdPMF (v - w) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        have hfun : (fun w : Fin 2 → ℤ => stopPre m (R + 1) w * holdPMF (v - w)) = fun _ => 0 := by
          ext w
          by_cases hpre : stopPre m (R + 1) w = 0
          · simp [hpre]
          · have hw1 := (stopPre_support_nonneg hpre).2
            have h0 : holdPMF (v - w) = 0 := by unfold holdPMF; rw [if_neg (fun hh => by simp at hh; omega)]
            simp [h0]
        rw [hfun, tsum_zero]
      exact h hz
    · contradiction

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7RenewalStopEquivA.lean | Approved | 2026-12-07 -/
