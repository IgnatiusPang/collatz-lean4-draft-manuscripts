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
import CollatzAnalytic.Section7StopLemma77
import CollatzAnalytic.Section7PairCombinators
import CollatzAnalytic.Section7RenewalStopEquivA
import CollatzAnalytic.Section7RenewalStopEquivB
import CollatzAnalytic.Section7Lemma79Vertical

/-!
# `CollatzAnalytic.Section7StripCovering`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology CollatzLean
noncomputable section
open Classical

private theorem geomPairExpect_eq_three :
    geomPairExpect (fun c => if c = 3 then (1 : ℝ) else 0) = 1 / 4 := by
  rw [geomPairExpect_eq_pascal_tsum]
  have hfn : (fun b : ℕ => pascalW b * (if b = 3 then (1 : ℝ) else 0)) =
      fun b => if b = 3 then (1 / 4 : ℝ) else 0 := by
    ext b; by_cases hb : b = 3
    · subst hb; simp [pascalW]; norm_num
    · simp [hb]
  rw [hfn, tsum_ite_eq]

private theorem firstThreeAfter_append_single (l : List ℕ) (c : ℕ) :
    firstThreeAfter l.length (l ++ [c]) = if c = 3 then some (l.length + 1) else none := by
  induction l with
  | nil =>
    simp only [List.length_nil, List.nil_append, firstThreeAfter, zero_add]
    split_ifs with hc
    · rfl
    · simp [firstThreeAfter]
  | cons a l ih =>
    simp only [List.length_cons, List.cons_append, firstThreeAfter, ih]
    split_ifs <;> rfl

private theorem firstThreeFrom_succ_append_three {j : ℕ} {l : List ℕ} (hl : l.length = j) (c : ℕ) :
    firstThreeFrom (j + 1) (l ++ [c]) = if c = 3 then some (j + 1) else none := by
  simp only [firstThreeFrom, Nat.add_sub_cancel]
  simpa [hl] using firstThreeAfter_append_single l c

theorem geomPairTupleExpect_sum_eq_eq_four_stopAt (j L₀ : ℕ) :
    geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) =
      4 * stopAt (j + 1) ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] := by
  let F : ℕ → ℕ → List ℕ → ℝ := fun _ L _ => if L = L₀ + 3 then 1 else 0
  have hst := geomPairTupleExpect_firstThreeFrom_eq_stopAt (j + 1) (j + 1) (Nat.succ_pos j) F
    (fun _ _ _ => by dsimp [F]; split_ifs <;> norm_num)
    (fun _ _ _ => by dsimp [F]; split_ifs <;> norm_num)
  have hlhs :
      geomPairTupleExpect (j + 1) (fun cs =>
        match firstThreeFrom (j + 1) cs with
        | none => 0
        | some k => F k (cs.take k).sum (cs.drop k)) =
      (1 / 4 : ℝ) * geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) := by
    rw [geomPairTupleExpect_snoc j]
    have hcon : geomPairTupleExpect j (fun l =>
          geomPairExpect (fun c =>
            match firstThreeFrom (j + 1) (l ++ [c]) with
            | none => 0
            | some k => F k ((l ++ [c]).take k).sum ((l ++ [c]).drop k))) =
        geomPairTupleExpect j (fun l => (1 / 4 : ℝ) * (if l.sum = L₀ then 1 else 0)) := by
      refine geomPairTupleExpect_congr_len j _ _ fun l hl _ => ?_
      have hcon1 : geomPairExpect (fun c =>
            match firstThreeFrom (j + 1) (l ++ [c]) with
            | none => 0
            | some k => F k ((l ++ [c]).take k).sum ((l ++ [c]).drop k)) =
          geomPairExpect (fun c => (if l.sum = L₀ then (1 : ℝ) else 0) *
            (if c = 3 then (1 : ℝ) else 0)) := by
        congr 1; funext c
        rw [firstThreeFrom_succ_append_three hl c]
        by_cases hc : c = 3
        · subst hc
          have hlen_eq : (l ++ [3]).length = j + 1 := by simp [hl]
          simp only [↓reduceIte, ← hlen_eq, List.take_length]
          dsimp [F]; simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
          by_cases hs : l.sum = L₀ <;> simp [hs]
        · simp [hc]
      rw [hcon1, geomPairExpect_mul_left, geomPairExpect_eq_three, mul_comm]
    rw [hcon, geomPairTupleExpect_mul_const]
  have hrhs :
      (∑ k ∈ Finset.Icc (j + 1) (j + 1), ∑' L : ℕ,
        stopAt (j + 1) ![(k : ℤ), (L : ℤ)] * geomPairTupleExpect (j + 1 - k) (F k L)) =
      stopAt (j + 1) ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] := by
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self]
    have hfn : (fun L : ℕ => stopAt (j + 1) ![((j + 1 : ℕ) : ℤ), (L : ℤ)] *
        geomPairTupleExpect 0 (F (j + 1) L)) =
        fun L => if L = L₀ + 3 then stopAt (j + 1) ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] else 0 := by
      ext L; simp only [geomPairTupleExpect, F]
      by_cases hL : L = L₀ + 3
      · subst hL; simp
      · simp [hL]
    rw [hfn, tsum_ite_eq]
  erw [hlhs, hrhs] at hst
  linarith

theorem geomPairTupleExpect_sum_eq_le :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ j L₀ : ℕ,
        geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) ≤
          4 * C * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
            taoG (j + 1) (c * |(L₀ + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|)) ∧
      (∀ (j : ℕ) (Δ : ℝ), 0 ≤ Δ →
        geomPairTupleExpect j (fun l => if Δ + 1 ≤ |(l.sum : ℝ) - 4 * (j : ℝ)| then (1 : ℝ) else 0) ≤
          4 * C * taoG (j + 1) (c * Δ)) := by
  obtain ⟨c, C, hc, hC, hpt, htail⟩ := tao_lemma_7_7_stop
  refine ⟨c, C, hc, hC, ?_, ?_⟩
  · intro j L₀
    rw [geomPairTupleExpect_sum_eq_eq_four_stopAt]
    have h1 := hpt (j + 1) ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)]
    have hmax : max ((j + 1 : ℕ) : ℝ) 1 = ((j + 1 : ℕ) : ℝ) :=
      max_eq_left (by exact_mod_cast (by omega : 1 ≤ j + 1))
    have hv1 : ((![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] 1 : ℤ) : ℝ) = (L₀ + 3 : ℝ) := by
      simp [Matrix.cons_val_one]
    have hv0 : ((![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] 0 : ℤ) : ℝ) = ((j + 1 : ℕ) : ℝ) := by
      simp [Matrix.cons_val_zero]
    rw [hmax, hv1, hv0, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one] at h1
    push_cast at h1 ⊢
    linarith
  · intro j Δ hΔ
    let F : ℕ → ℕ → List ℕ → ℝ := fun _ L _ => if Δ ≤ |(L : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)| then 1 else 0
    have hst := geomPairTupleExpect_firstThreeFrom_eq_stopAt (j + 1) (j + 1) (Nat.succ_pos j) F
      (fun _ _ _ => by dsimp [F]; split_ifs <;> norm_num)
      (fun _ _ _ => by dsimp [F]; split_ifs <;> norm_num)
    have hlhs :
        (1 / 4 : ℝ) * geomPairTupleExpect j (fun l =>
            if Δ + 1 ≤ |(l.sum : ℝ) - 4 * (j : ℝ)| then (1 : ℝ) else 0) ≤
          geomPairTupleExpect (j + 1) (fun cs =>
            match firstThreeFrom (j + 1) cs with
            | none => 0
            | some k => F k (cs.take k).sum (cs.drop k)) := by
      rw [geomPairTupleExpect_snoc j]
      have hmul : (1 / 4 : ℝ) * geomPairTupleExpect j (fun l =>
            if Δ + 1 ≤ |(l.sum : ℝ) - 4 * (j : ℝ)| then (1 : ℝ) else 0) =
          geomPairTupleExpect j (fun l => (1 / 4 : ℝ) *
            (if Δ + 1 ≤ |(l.sum : ℝ) - 4 * (j : ℝ)| then 1 else 0)) :=
        (geomPairTupleExpect_mul_const j _ _).symm
      rw [hmul]
      refine geomPairTupleExpect_mono_of_bd j 1 _ _
        (fun l _ _ => by split_ifs <;> norm_num)
        (fun l hl _ => ?_)
        (fun l hl _ => ?_)
      · have heq_ex : geomPairExpect (fun c =>
              (if Δ + 1 ≤ |(l.sum : ℝ) - 4 * (j : ℝ)| then (1 : ℝ) else 0) *
                (if c = 3 then 1 else 0)) =
            (1 / 4 : ℝ) * (if Δ + 1 ≤ |(l.sum : ℝ) - 4 * (j : ℝ)| then 1 else 0) := by
          rw [geomPairExpect_mul_left, geomPairExpect_eq_three, mul_comm]
        rw [← heq_ex]
        refine geomPairExpect_mono_of_bd 1
          (fun c _ => mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
          (fun c _ => ?_)
          (fun c _ => ?_)
        · rw [firstThreeFrom_succ_append_three hl c]
          by_cases hc : c = 3
          · subst hc
            have hlen_eq : (l ++ [3]).length = j + 1 := by simp [hl]
            simp only [↓reduceIte, ← hlen_eq, List.take_length]
            dsimp [F]; simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, mul_one]
            by_cases hcond : Δ + 1 ≤ |(l.sum : ℝ) - 4 * (j : ℝ)|
            · have hdiff : Δ ≤ |((l.sum + 3 : ℕ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)| := by
                have hcast : ((l.sum + 3 : ℕ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ) =
                    ((l.sum : ℝ) - 4 * (j : ℝ)) - 1 := by push_cast; ring
                rw [hcast]
                have h := abs_sub_abs_le_abs_sub ((l.sum : ℝ) - 4 * (j : ℝ)) 1
                rw [abs_one] at h; linarith
              simp only [hcond, hdiff, ↓reduceIte, le_rfl]
            · simp only [hcond, ↓reduceIte]; split_ifs <;> norm_num
          · simp [hc]
        · rw [firstThreeFrom_succ_append_three hl c]
          by_cases hc : c = 3
          · subst hc; simp only [↓reduceIte]; dsimp [F]; split_ifs <;> norm_num
          · simp [hc]
      · refine le_trans ?_ (le_of_eq (geomPairExpect_const' (1 : ℝ)))
        refine geomPairExpect_mono_of_bd 1
          (fun c _ => by
            rw [firstThreeFrom_succ_append_three hl c]
            by_cases hc : c = 3
            · subst hc; simp only [↓reduceIte]; dsimp [F]; split_ifs <;> norm_num
            · simp [hc])
          (fun c _ => by
            rw [firstThreeFrom_succ_append_three hl c]
            by_cases hc : c = 3
            · subst hc; simp only [↓reduceIte]; dsimp [F]; split_ifs <;> norm_num
            · simp [hc])
          (fun _ _ => le_rfl)
    have hrhs_le :
        (∑ k ∈ Finset.Icc (j + 1) (j + 1), ∑' L : ℕ,
          stopAt (j + 1) ![(k : ℤ), (L : ℤ)] * geomPairTupleExpect (j + 1 - k) (F k L)) ≤
        C * taoG (j + 1) (c * Δ) := by
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self]
      have hfn : (fun L : ℕ => stopAt (j + 1) ![((j + 1 : ℕ) : ℤ), (L : ℤ)] *
          geomPairTupleExpect 0 (F (j + 1) L)) =
          fun L : ℕ => if Δ ≤ |((L : ℤ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)| then
            stopAt (j + 1) ![((j + 1 : ℕ) : ℤ), (L : ℤ)] else 0 := by
        ext L; simp only [geomPairTupleExpect, F]
        by_cases hL : Δ ≤ |((L : ℕ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|
        · have hL' : Δ ≤ |((L : ℤ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)| := by simpa using hL
          simp [hL, hL']
        · have hL' : ¬ Δ ≤ |((L : ℤ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)| := by simpa using hL
          simp [hL, hL']
      rw [hfn]
      let Gv : (Fin 2 → ℤ) → ℝ := fun v =>
        if Δ ≤ |(v 1 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)| then stopAt (j + 1) v else 0
      have hGv_sum : Summable Gv :=
        Summable.of_nonneg_of_le
          (fun v => by dsimp [Gv]; split_ifs; exact stopAt_nonneg _ _; exact le_rfl)
          (fun v => by dsimp [Gv]; split_ifs; exact le_rfl; exact stopAt_nonneg _ _)
          (stopAt_isDiscretePMF (j + 1)).summable
      have hinj : Function.Injective (fun L : ℕ => ![((j + 1 : ℕ) : ℤ), (L : ℤ)]) := by
        intro a b hab
        have h1 : (a : ℤ) = (b : ℤ) := by
          have hc := congrFun hab 1
          simpa [Matrix.cons_val_one] using hc
        exact Int.ofNat.inj h1
      have hcomp_eq : (fun L : ℕ => if Δ ≤ |((L : ℤ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)| then
            stopAt (j + 1) ![((j + 1 : ℕ) : ℤ), (L : ℤ)] else 0) =
          fun L : ℕ => Gv ![((j + 1 : ℕ) : ℤ), (L : ℤ)] := by
        ext L; dsimp [Gv]; simp [Matrix.cons_val_one]
      rw [hcomp_eq]
      have htsum_le : ∑' L : ℕ, Gv ![((j + 1 : ℕ) : ℤ), (L : ℤ)] ≤ ∑' v : Fin 2 → ℤ, Gv v :=
        tsum_comp_le_tsum_of_inj hGv_sum (fun v => by dsimp [Gv]; split_ifs; exact stopAt_nonneg _ _; exact le_rfl) hinj
      exact htsum_le.trans (htail (j + 1) Δ hΔ)
    erw [hst] at hlhs
    have h4 : (4 : ℝ) * ((1 / 4 : ℝ) * geomPairTupleExpect j (fun l =>
        if Δ + 1 ≤ |(l.sum : ℝ) - 4 * (j : ℝ)| then (1 : ℝ) else 0)) ≤
        4 * (C * taoG (j + 1) (c * Δ)) := by linarith [hlhs, hrhs_le]
    linarith

private theorem taoG_le_two (n : ℕ) (x : ℝ) : taoG n x ≤ 2 := by
  unfold taoG
  split_ifs
  · exact le_trans (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])) (by norm_num)
  · have h1 : Real.exp (-(x ^ 2 / (n : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])
    linarith

theorem geomPairTupleExpect_finset_sum_le {α : Type*} (S : Finset α) (m : ℕ)
    (F : α → List ℕ → ℝ) (hF0 : ∀ a cs, 0 ≤ F a cs) (hF1 : ∀ a cs, F a cs ≤ 1) :
    geomPairTupleExpect m (fun cs => ∑ a ∈ S, F a cs) ≤
      ∑ a ∈ S, geomPairTupleExpect m (F a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [geomPairTupleExpect_const]
  | @insert a s has ih =>
    have hsum_bd : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
        0 ≤ (∑ b ∈ s, F b cs) ∧ (∑ b ∈ s, F b cs) ≤ (s.card + 1 : ℝ) := fun cs _ _ =>
      ⟨Finset.sum_nonneg fun b _ => hF0 b cs,
        le_trans (Finset.sum_le_card_nsmul _ _ 1 fun b _ => hF1 b cs) (by simp only [nsmul_eq_mul, mul_one]; linarith)⟩
    have ha_bd : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
        0 ≤ F a cs ∧ F a cs ≤ (s.card + 1 : ℝ) := fun cs _ _ =>
      ⟨hF0 a cs, le_trans (hF1 a cs) (by linarith [Nat.cast_nonneg (α := ℝ) s.card])⟩
    have hadd := geomPairTupleExpect_add_of_bd m (s.card + 1 : ℝ) (F a) (fun cs => ∑ b ∈ s, F b cs)
      ha_bd hsum_bd
    have hcon : geomPairTupleExpect m (fun cs => ∑ x ∈ insert a s, F x cs) =
        geomPairTupleExpect m (fun cs => F a cs + ∑ b ∈ s, F b cs) :=
      geomPairTupleExpect_congr_len m _ _ fun cs _ _ => Finset.sum_insert has
    rw [hcon, hadd, Finset.sum_insert has]
    linarith

/-- Uniform per-step jump upper bound `c ≤ C_max`. -/
def HasSmallJumps (C_max : ℕ) (cs : List ℕ) : Prop :=
  ∀ c ∈ cs, c ≤ C_max

private theorem wall_symRep_preserved {n k_x l_x j : ℕ} (hk15 : 15 ≤ k_x - 2 * j) (hk : k_x ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k_x l_x ξ)
    (hj_dx : 16 * j ≤ 5 * pointVal2 n k_x l_x ξ) :
    symRepAt n (k_x - 2 * j) (pointWall n k_x l_x ξ) ξ = sgnUnitAt n k_x l_x ξ ∧
      (symRepAt n (k_x - 2 * j) (pointWall n k_x l_x ξ) ξ).natAbs % 2 = 1 ∧
      |symRepAt n (k_x - 2 * j) (pointWall n k_x l_x ξ) ξ| < (3 : ℤ) ^ (k_x - 2 * j - 12) := by
  set d_x := pointVal2 n k_x l_x ξ
  set l_wall := pointWall n k_x l_x ξ
  set r := symRepAt n k_x l_x ξ
  set sgnU := sgnUnitAt n k_x l_x ξ
  have hr_ne : r ≠ 0 := by
    simp only [r, symRepAt, hk, ↓reduceDIte]
    exact symRep_unit_ne_zero (by omega) hk hξ
  have hr_pos : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
  have hfact : 2 ^ d_x * oddPartAt n k_x l_x ξ = r.natAbs := two_pow_val2_mul_oddPart r.natAbs hr_pos
  have hu_odd : oddPartAt n k_x l_x ξ % 2 = 1 := oddPart_odd r.natAbs hr_pos
  have hsgn_mul : (2 : ℤ) ^ d_x * sgnU = r := by
    have hnat : ((2 ^ d_x * oddPart r.natAbs : ℕ) : ℤ) = (r.natAbs : ℤ) := congrArg Nat.cast hfact
    dsimp [sgnU, sgnUnitAt, oddPartAt]
    change (2 : ℤ) ^ d_x * (if 0 ≤ r then (oddPart r.natAbs : ℤ) else -(oddPart r.natAbs : ℤ)) = r
    split_ifs with hr0
    · rw [Int.natAbs_of_nonneg hr0] at hnat; push_cast at hnat ⊢; exact hnat
    · have hrneg : r ≤ 0 := le_of_not_ge hr0
      have hneg : (r.natAbs : ℤ) = -r := Int.ofNat_natAbs_of_nonpos hrneg
      rw [hneg] at hnat; push_cast at hnat; rw [mul_neg]; linarith
  have hpow32 : (3 : ℤ) ^ (2 * j) ≤ (2 : ℤ) ^ d_x := by
    have hnat : 3 ^ (2 * j) ≤ 2 ^ d_x := by
      refine (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp ?_
      calc (3 ^ (2 * j)) ^ 5 = (3 ^ 10) ^ j := by rw [← pow_mul, ← pow_mul, show 2 * j * 5 = 10 * j by ring]
        _ ≤ (2 ^ 16) ^ j := Nat.pow_le_pow_left (by decide : 3 ^ 10 ≤ 2 ^ 16) j
        _ = 2 ^ (16 * j) := by rw [← pow_mul]
        _ ≤ 2 ^ (5 * d_x) := Nat.pow_le_pow_right (by decide) hj_dx
        _ = (2 ^ d_x) ^ 5 := by rw [← pow_mul, mul_comm d_x 5]
    exact_mod_cast hnat
  have hr_bd : |r| < (3 : ℤ) ^ (k_x - 12) := (isBlack_iff_symRepAt.mp hb).2.2
  have hsgn_bd : |sgnU| < (3 : ℤ) ^ (k_x - 2 * j - 12) := by
    have hmul : (3 : ℤ) ^ (2 * j) * |sgnU| ≤ (2 : ℤ) ^ d_x * |sgnU| :=
      mul_le_mul_of_nonneg_right hpow32 (abs_nonneg _)
    have heq_r : (2 : ℤ) ^ d_x * |sgnU| = |r| := by
      calc (2 : ℤ) ^ d_x * |sgnU| = |(2 : ℤ) ^ d_x| * |sgnU| := by
              rw [abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) d_x)]
        _ = |(2 : ℤ) ^ d_x * sgnU| := (abs_mul _ _).symm
        _ = |r| := by rw [hsgn_mul]
    have hk_eq : (3 : ℤ) ^ (k_x - 12) = (3 : ℤ) ^ (2 * j) * (3 : ℤ) ^ (k_x - 2 * j - 12) := by
      rw [← pow_add, show 2 * j + (k_x - 2 * j - 12) = k_x - 12 by omega]
    have hlt : (3 : ℤ) ^ (2 * j) * |sgnU| < (3 : ℤ) ^ (2 * j) * (3 : ℤ) ^ (k_x - 2 * j - 12) := by
      linarith
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have h2sgn : 2 * |sgnU| < (3 : ℤ) ^ (k_x - 2 * j) := by
    have h1 : (3 : ℤ) ^ (k_x - 2 * j) = (3 : ℤ) ^ 12 * (3 : ℤ) ^ (k_x - 2 * j - 12) := by
      rw [← pow_add, show 12 + (k_x - 2 * j - 12) = k_x - 2 * j by omega]
    rw [h1]
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) (k_x - 2 * j - 12),
      show (2 : ℤ) < (3 : ℤ) ^ 12 by norm_num]
  have hk2j_le : k_x - 2 * j ≤ n := by omega
  have : NeZero (3 ^ k_x) := ⟨pow_ne_zero k_x (by norm_num)⟩
  have : NeZero (3 ^ (k_x - 2 * j)) := ⟨pow_ne_zero (k_x - 2 * j) (by norm_num)⟩
  have hz_eq : (sgnU : ZMod (3 ^ (k_x - 2 * j))) =
      projMod3Pow n (k_x - 2 * j) hk2j_le (ξ * (halfMod3Pow n) ^ l_wall) := by
    let ψ : ZMod (3 ^ k_x) →+* ZMod (3 ^ (k_x - 2 * j)) :=
      ZMod.castHom (pow_dvd_pow 3 (by omega : k_x - 2 * j ≤ k_x)) (ZMod (3 ^ (k_x - 2 * j)))
    have hrz : (r : ZMod (3 ^ (k_x - 2 * j))) =
        projMod3Pow n (k_x - 2 * j) hk2j_le (ξ * (halfMod3Pow n) ^ l_x) := by
      have h1 := congrArg ψ (symRep_zmod (3 ^ k_x) (projMod3Pow n k_x hk (ξ * (halfMod3Pow n) ^ l_x)))
      rw [projMod3Pow_comp (by omega) hk, map_intCast] at h1
      simpa [r, symRepAt, hk] using h1
    have hmul_z : (2 : ZMod (3 ^ (k_x - 2 * j))) ^ d_x * (sgnU : ZMod (3 ^ (k_x - 2 * j))) =
        (r : ZMod (3 ^ (k_x - 2 * j))) := by
      have h := congrArg (Int.cast : ℤ → ZMod (3 ^ (k_x - 2 * j))) hsgn_mul
      push_cast at h; exact h
    have hhalf := projMod3Pow_halfMod3Pow n (k_x - 2 * j) hk2j_le
    have hinv : (halfMod3Pow (k_x - 2 * j)) ^ d_x * (2 : ZMod (3 ^ (k_x - 2 * j))) ^ d_x = 1 := by
      rw [← mul_pow, mul_comm (halfMod3Pow (k_x - 2 * j)) 2, two_mul_halfMod3Pow (k_x - 2 * j), one_pow]
    have hlw : l_wall = l_x + d_x := rfl
    calc (sgnU : ZMod (3 ^ (k_x - 2 * j)))
        = ((halfMod3Pow (k_x - 2 * j)) ^ d_x * (2 : ZMod (3 ^ (k_x - 2 * j))) ^ d_x) *
            (sgnU : ZMod (3 ^ (k_x - 2 * j))) := by rw [hinv, one_mul]
      _ = (halfMod3Pow (k_x - 2 * j)) ^ d_x *
            ((2 : ZMod (3 ^ (k_x - 2 * j))) ^ d_x * (sgnU : ZMod (3 ^ (k_x - 2 * j)))) := mul_assoc _ _ _
      _ = (halfMod3Pow (k_x - 2 * j)) ^ d_x *
            projMod3Pow n (k_x - 2 * j) hk2j_le (ξ * (halfMod3Pow n) ^ l_x) := by rw [hmul_z, hrz]
      _ = (halfMod3Pow (k_x - 2 * j)) ^ d_x *
            (projMod3Pow n (k_x - 2 * j) hk2j_le ξ * (halfMod3Pow (k_x - 2 * j)) ^ l_x) := by
          rw [map_mul, map_pow, hhalf]
      _ = projMod3Pow n (k_x - 2 * j) hk2j_le ξ * (halfMod3Pow (k_x - 2 * j)) ^ l_wall := by
          rw [hlw, pow_add]; ring
      _ = projMod3Pow n (k_x - 2 * j) hk2j_le (ξ * (halfMod3Pow n) ^ l_wall) := by
          rw [map_mul, map_pow, hhalf]
  have hsym : symRepAt n (k_x - 2 * j) l_wall ξ = sgnU := by
    simp only [symRepAt, hk2j_le, ↓reduceDIte]
    rw [← hz_eq]
    exact symRep_eq_of_abs_lt (3 ^ (k_x - 2 * j)) sgnU h2sgn
  have hodd : sgnU.natAbs % 2 = 1 := by
    have hu_abs : sgnU.natAbs = oddPartAt n k_x l_x ξ := by
      dsimp [sgnU, sgnUnitAt]; split_ifs <;> simp
    rw [hu_abs]; exact hu_odd
  exact ⟨hsym, by rw [hsym]; exact hodd, by rw [hsym]; exact hsgn_bd⟩

noncomputable def badStripSet (n k_x l_x T D_y j_lo j_hi : ℕ) (ξ : ZMod (3 ^ n)) : Finset ℕ :=
  (Finset.Icc j_lo j_hi).filter fun j =>
    ∃ t ∈ Finset.Icc 1 T,
      isBlack n (k_x - 2 * j) (pointWall n k_x l_x ξ + t) ξ ∧
        D_y ≤ pointVal2 n (k_x - 2 * j) (pointWall n k_x l_x ξ + t) ξ

private theorem badS_strip_diam_lt_T {n k_x l_x T D_y j_lo j_hi : ℕ} {ξ : ZMod (3 ^ n)}
    (hk : k_x ≤ n) (h2T : 2 * T ≤ D_y) (h8D : 8 ≤ D_y)
    (hstep : j_hi - j_lo ≤ D_y / 8)
    (hk15 : 15 ≤ k_x - 2 * j_hi) (hj_dx : 16 * j_hi ≤ 5 * pointVal2 n k_x l_x ξ)
    (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k_x l_x ξ)
    {j₁ j₂ : ℕ} (hj₁ : j₁ ∈ badStripSet n k_x l_x T D_y j_lo j_hi ξ)
    (hj₂ : j₂ ∈ badStripSet n k_x l_x T D_y j_lo j_hi ξ) (hj₁₂ : j₁ ≤ j₂) :
    j₂ - j₁ < T := by
  unfold badStripSet at hj₁ hj₂
  simp only [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
  rcases hj₁.2 with ⟨t₁, ht₁, hb₁, hS₁⟩
  rcases hj₂.2 with ⟨t₂, ht₂, hb₂, hS₂⟩
  set l_wall := pointWall n k_x l_x ξ
  have hw1 := wall_symRep_preserved (by omega : 15 ≤ k_x - 2 * j₂) hk hξ hb (by omega)
  have hw2 := wall_symRep_preserved (by omega : 15 ≤ k_x - 2 * j₁) hk hξ hb (by omega)
  have hvc := vertical_concentration_after_wall
    (k₁ := k_x - 2 * j₂) (k₂ := k_x - 2 * j₁) (l_wall := l_wall)
    (t₁ := t₂) (t₂ := t₁) (T := T) (S := D_y) (H := 2 * (D_y / 8))
    (by omega) (by omega) (by omega) (by omega)
    ht₂.1 ht₂.2 ht₁.1 ht₁.2 (by omega) hξ hb₂ hb₁ hS₂ hS₁
    hw1.2.1 (hw1.1.trans hw2.1.symm) hw1.2.2
  omega

def stripHitEv (n k_x l_x T C_max D_y j_lo j_hi : ℕ) (ξ : ZMod (3 ^ n)) (rem : List ℕ) : Prop :=
  HasSmallJumps C_max rem ∧
    ∃ j ∈ badStripSet n k_x l_x T D_y j_lo j_hi ξ,
      ∃ t ∈ Finset.Icc 1 T, (rem.take j).sum = pointVal2 n k_x l_x ξ + t

theorem strip_hit_prob_le {n k_x l_x T C_max D_y m_rem j_lo j_hi : ℕ} {ξ : ZMod (3 ^ n)}
    (hk : k_x ≤ n) (h2T : 2 * T ≤ D_y) (h8D : 8 ≤ D_y)
    (hstep : j_hi - j_lo ≤ D_y / 8)
    (hjm : j_hi ≤ m_rem) (hm15 : 2 * m_rem + 15 ≤ k_x)
    (hj_lo_dx : pointVal2 n k_x l_x ξ / 8 ≤ j_lo)
    (hj_hi_dx : 16 * j_hi ≤ 5 * pointVal2 n k_x l_x ξ)
    (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k_x l_x ξ)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hpt : ∀ j L₀ : ℕ, geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) ≤
      4 * C * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
        taoG (j + 1) (c * |(L₀ + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|)) :
    geomPairTupleExpect m_rem (fun rem =>
      if stripHitEv n k_x l_x T C_max D_y j_lo j_hi ξ rem then (1 : ℝ) else 0) ≤
      8 * C * ((T * (C_max + 1) : ℕ) : ℝ) *
        ((((pointVal2 n k_x l_x ξ / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
  set d_x := pointVal2 n k_x l_x ξ
  set Bset := badStripSet n k_x l_x T D_y j_lo j_hi ξ
  by_cases hne : Bset.Nonempty
  · set j₀ := Bset.min' hne
    have hj₀_mem : j₀ ∈ Bset := Finset.min'_mem Bset hne
    have hj₀_bounds : j_lo ≤ j₀ ∧ j₀ ≤ j_hi := by
      have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀_mem).1
      exact h
    have hj₀_m : j₀ ≤ m_rem := le_trans hj₀_bounds.2 hjm
    let L_win : Finset ℕ := Finset.Icc (d_x + 1 - T * C_max) (d_x + T)
    have hL_card : L_win.card ≤ T * (C_max + 1) := by
      have hmul : T * (C_max + 1) = T * C_max + T := by ring
      rw [Nat.card_Icc]; omega
    have hmono :
        geomPairTupleExpect m_rem (fun rem =>
          if stripHitEv n k_x l_x T C_max D_y j_lo j_hi ξ rem then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m_rem (fun rem => ∑ L₀ ∈ L_win,
          if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0) := by
      refine geomPairTupleExpect_mono_of_bd m_rem ((L_win.card + 1 : ℕ) : ℝ) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun rem hlen _ => ?_)
        (fun rem _ _ => le_trans (Finset.sum_le_card_nsmul _ _ 1 fun L₀ _ => by split_ifs <;> norm_num)
          (by simp only [nsmul_eq_mul, mul_one]; push_cast; linarith))
      by_cases hcond : stripHitEv n k_x l_x T C_max D_y j_lo j_hi ξ rem
      · simp only [hcond, ↓reduceIte]
        rcases hcond with ⟨hsmall, j, hj_mem, t, ht_mem, hsum_j⟩
        have ht_bd := Finset.mem_Icc.mp ht_mem
        have hj_bd := Finset.mem_Icc.mp (Finset.mem_filter.mp hj_mem).1
        have hj₀_le_j : j₀ ≤ j := Finset.min'_le Bset j hj_mem
        have hj_diff_lt : j - j₀ < T :=
          badS_strip_diam_lt_T hk h2T h8D hstep (by omega) hj_hi_dx hξ hb hj₀_mem hj_mem hj₀_le_j
        have hdrop_le : ((rem.drop j₀).take (j - j₀)).sum ≤ T * C_max := by
          have hle_c : ∀ x ∈ (rem.drop j₀).take (j - j₀), x ≤ C_max := fun x hx =>
            hsmall x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
          have hs := List.sum_le_length_nsmul ((rem.drop j₀).take (j - j₀)) C_max hle_c
          have hlen_d : ((rem.drop j₀).take (j - j₀)).length ≤ T := by
            have := List.length_take_le (j - j₀) (rem.drop j₀); omega
          exact le_trans hs (by simpa [smul_eq_mul] using Nat.mul_le_mul_right C_max hlen_d)
        have htake_eq : (rem.take j).sum = (rem.take j₀).sum + ((rem.drop j₀).take (j - j₀)).sum := by
          have hsplit : rem.take j = rem.take j₀ ++ (rem.drop j₀).take (j - j₀) := by
            have h1 : rem.take (j₀ + (j - j₀)) = rem.take j₀ ++ (rem.drop j₀).take (j - j₀) :=
              List.take_add
            rwa [Nat.add_sub_cancel' hj₀_le_j] at h1
          rw [hsplit, List.sum_append]
        have hL₀_mem : (rem.take j₀).sum ∈ L_win := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h1_le : (1 : ℝ) ≤ if (rem.take j₀).sum = (rem.take j₀).sum then (1 : ℝ) else 0 := by simp
        exact le_trans h1_le (Finset.single_le_sum
          (f := fun L₀ => if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hL₀_mem)
      · simp only [hcond, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hsum_le :
        geomPairTupleExpect m_rem (fun rem => ∑ L₀ ∈ L_win,
          if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0) ≤
        ∑ L₀ ∈ L_win, geomPairTupleExpect m_rem (fun rem =>
          if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0) :=
      geomPairTupleExpect_finset_sum_le L_win m_rem _ (fun _ _ => by split_ifs <;> norm_num)
        (fun _ _ => by split_ifs <;> norm_num)
    have hterm_le : ∀ L₀ ∈ L_win,
        geomPairTupleExpect m_rem (fun rem => if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0) ≤
          8 * C * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
      intro L₀ _
      rw [geomPairTupleExpect_take j₀ m_rem hj₀_m (fun l => if l.sum = L₀ then (1 : ℝ) else 0)]
      have h1 := hpt j₀ L₀
      have hG2 := taoG_le_two (j₀ + 1) (c * |(L₀ + 3 : ℝ) - 4 * ((j₀ + 1 : ℕ) : ℝ)|)
      have hj₀_ge : (((d_x / 8 : ℕ) : ℝ) + 1) ≤ (j₀ + 1 : ℝ) := by
        exact_mod_cast (by omega : d_x / 8 + 1 ≤ j₀ + 1)
      have hrpow_le : ((j₀ + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ≤ ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hj₀_ge (by norm_num)
      calc geomPairTupleExpect j₀ (fun l => if l.sum = L₀ then (1 : ℝ) else 0)
          ≤ 4 * C * ((j₀ + 1 : ℝ) ^ (-(1 / 2 : ℝ))) * 2 := by
            refine le_trans h1 (mul_le_mul_of_nonneg_left hG2 (by positivity))
        _ = 8 * C * ((j₀ + 1 : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ 8 * C * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    have htot := le_trans (le_trans hmono hsum_le) (Finset.sum_le_card_nsmul _ _ _ hterm_le)
    simp only [nsmul_eq_mul] at htot
    refine le_trans htot ?_
    have hcard_r : (L_win.card : ℝ) ≤ ((T * (C_max + 1) : ℕ) : ℝ) := by exact_mod_cast hL_card
    calc (L_win.card : ℝ) * (8 * C * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))))
        ≤ ((T * (C_max + 1) : ℕ) : ℝ) * (8 * C * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ = 8 * C * ((T * (C_max + 1) : ℕ) : ℝ) * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by ring
  · have hzero : geomPairTupleExpect m_rem (fun rem =>
        if stripHitEv n k_x l_x T C_max D_y j_lo j_hi ξ rem then (1 : ℝ) else 0) = 0 := by
      have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
      have hcon : geomPairTupleExpect m_rem (fun rem =>
            if stripHitEv n k_x l_x T C_max D_y j_lo j_hi ξ rem then (1 : ℝ) else 0) =
          geomPairTupleExpect m_rem (fun _ => (0 : ℝ)) := by
        refine geomPairTupleExpect_congr_len m_rem _ _ fun rem _ _ => ?_
        have hnot : ¬ stripHitEv n k_x l_x T C_max D_y j_lo j_hi ξ rem :=
          fun ⟨_, j, hj, _⟩ => by rw [show badStripSet n k_x l_x T D_y j_lo j_hi ξ = ∅ from hemp] at hj; exact Finset.notMem_empty j hj
        simp [hnot]
      rw [hcon, geomPairTupleExpect_const]
    rw [hzero]
    positivity

theorem window_strip_algebra (d_x T D_y L_cut K_c N_strips TC : ℕ) {C : ℝ}
    (hC : 0 < C) (hL1 : 1 ≤ L_cut) (hKc1 : 1 ≤ K_c) (hdx_pos : 1 ≤ d_x)
    (hN_bound : (N_strips : ℝ) ≤ 3 + 4 * ((K_c * L_cut * (Nat.sqrt (d_x + 1) + 1) : ℕ) : ℝ) / (D_y : ℝ)) :
    (N_strips : ℝ) * (8 * C * (TC : ℝ) * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) ≤
      256 * (K_c : ℝ) * C * (TC : ℝ) *
        (1 / Real.sqrt (d_x + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) := by
  have hrpow_dx : ((d_x / 8 : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 4 / Real.sqrt (d_x + 1 : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (d_x + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [le_div_iff₀ hsq_pos]
    have hsq16 : (d_x + 1 : ℝ) ≤ 16 * ((d_x / 8 : ℕ) + 1 : ℝ) := by
      have : d_x + 1 ≤ 16 * (d_x / 8 + 1) := by omega
      exact_mod_cast this
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_le : Real.sqrt (d_x + 1 : ℝ) ≤ 4 * Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ) := by
      calc Real.sqrt (d_x + 1 : ℝ) ≤ Real.sqrt (16 * ((d_x / 8 : ℕ) + 1 : ℝ)) := Real.sqrt_le_sqrt hsq16
        _ = 4 * Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ) := by rw [Real.sqrt_mul (by norm_num), h16]
    have hrp_eq : ((d_x / 8 : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]
    rw [hrp_eq]
    calc (Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ))⁻¹ * Real.sqrt (d_x + 1 : ℝ)
        ≤ (Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ))⁻¹ * (4 * Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = 4 := by
          rw [← mul_assoc, mul_comm _ 4, mul_assoc,
            inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), mul_one]
  have hsqrt_nat : ((Nat.sqrt (d_x + 1) : ℝ) + 1) ≤ 2 * Real.sqrt (d_x + 1 : ℝ) := by
    have h1 : 1 ≤ Real.sqrt (d_x + 1 : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d_x + 1))
    have h2 : (Nat.sqrt (d_x + 1) : ℝ) ≤ Real.sqrt (d_x + 1 : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le (d_x + 1))
    linarith
  have hΔ_div_sqrt : ((K_c * L_cut * (Nat.sqrt (d_x + 1) + 1) : ℕ) : ℝ) / Real.sqrt (d_x + 1 : ℝ) ≤
      2 * (K_c : ℝ) * (L_cut : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (d_x + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hsq_pos]
    push_cast
    calc (K_c : ℝ) * (L_cut : ℝ) * ((Nat.sqrt (d_x + 1) : ℝ) + 1)
        ≤ (K_c : ℝ) * (L_cut : ℝ) * (2 * Real.sqrt (d_x + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_nat (by positivity)
      _ = 2 * (K_c : ℝ) * (L_cut : ℝ) * Real.sqrt (d_x + 1 : ℝ) := by ring
  have hmid : 8 * C * (TC : ℝ) * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ≤
      32 * C * (TC : ℝ) / Real.sqrt (d_x + 1 : ℝ) := by
    calc 8 * C * (TC : ℝ) * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
        ≤ 8 * C * (TC : ℝ) * (4 / Real.sqrt (d_x + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_dx (by positivity)
      _ = 32 * C * (TC : ℝ) / Real.sqrt (d_x + 1 : ℝ) := by ring
  have h32_prod := mul_le_mul hN_bound hmid (by positivity) (by positivity)
  refine le_trans h32_prod ?_
  have hKc_r : (1 : ℝ) ≤ (K_c : ℝ) := by exact_mod_cast hKc1
  calc (3 + 4 * ((K_c * L_cut * (Nat.sqrt (d_x + 1) + 1) : ℕ) : ℝ) / (D_y : ℝ)) *
          (32 * C * (TC : ℝ) / Real.sqrt (d_x + 1 : ℝ))
      = 96 * C * (TC : ℝ) * (1 / Real.sqrt (d_x + 1 : ℝ)) +
          128 * C * (TC : ℝ) *
            ((((K_c * L_cut * (Nat.sqrt (d_x + 1) + 1) : ℕ) : ℝ) / Real.sqrt (d_x + 1 : ℝ)) / (D_y : ℝ)) := by
        ring
    _ ≤ 256 * (K_c : ℝ) * C * (TC : ℝ) * (1 / Real.sqrt (d_x + 1 : ℝ)) +
          128 * C * (TC : ℝ) * ((2 * (K_c : ℝ) * (L_cut : ℝ)) / (D_y : ℝ)) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hΔ_div_sqrt (by positivity)) (by positivity))
        have h96 : 96 * C ≤ 256 * (K_c : ℝ) * C := by nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h96 (by positivity)) (by positivity)
    _ = 256 * (K_c : ℝ) * C * (TC : ℝ) * (1 / Real.sqrt (d_x + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) := by
        ring

theorem n_strips_real_le (j_min j_max Δ T D_y : ℕ) (h2T : 2 * T ≤ D_y) (h8D : 8 ≤ D_y)
    (hj_diff : j_max - j_min ≤ (2 * Δ + T) / 4 + 1) :
    (((j_max - j_min) / (D_y / 8 + 1) + 1 : ℕ) : ℝ) ≤ 3 + 4 * (Δ : ℝ) / (D_y : ℝ) := by
  set stepW := D_y / 8 + 1
  have hstep_ge : D_y ≤ 8 * stepW := by dsimp [stepW]; omega
  have hdiv_r : (((j_max - j_min) / stepW + 1 : ℕ) : ℝ) ≤
      1 + ((j_max - j_min : ℕ) : ℝ) / (stepW : ℝ) := by
    have hdiv : (((j_max - j_min) / stepW : ℕ) : ℝ) ≤ ((j_max - j_min : ℕ) : ℝ) / (stepW : ℝ) :=
      Nat.cast_div_le
    push_cast; linarith
  have hstep_pos : (0 : ℝ) < (stepW : ℝ) := by positivity
  have hDy_pos : (0 : ℝ) < (D_y : ℝ) := by positivity
  have hj_r : ((j_max - j_min : ℕ) : ℝ) ≤ (2 * (Δ : ℝ) + (T : ℝ)) / 4 + 1 := by
    have h1 : ((j_max - j_min : ℕ) : ℝ) ≤ (((2 * Δ + T) / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast hj_diff
    have h2 : (((2 * Δ + T) / 4 : ℕ) : ℝ) ≤ (2 * (Δ : ℝ) + (T : ℝ)) / 4 := by
      have : (4 : ℝ) * (((2 * Δ + T) / 4 : ℕ) : ℝ) ≤ 2 * (Δ : ℝ) + (T : ℝ) := by
        exact_mod_cast Nat.mul_div_le (2 * Δ + T) 4
      linarith
    push_cast at h1; linarith
  have hinv : (stepW : ℝ)⁻¹ ≤ 8 / (D_y : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hstep_pos hDy_pos]
    have : (D_y : ℝ) ≤ 8 * (stepW : ℝ) := by exact_mod_cast hstep_ge
    linarith
  have hterm1 : ((j_max - j_min : ℕ) : ℝ) / (stepW : ℝ) ≤ (4 * (Δ : ℝ) + 2 * (T : ℝ) + 8) / (D_y : ℝ) := by
    calc ((j_max - j_min : ℕ) : ℝ) / (stepW : ℝ)
        = ((j_max - j_min : ℕ) : ℝ) * (stepW : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((2 * (Δ : ℝ) + (T : ℝ)) / 4 + 1) * (8 / (D_y : ℝ)) :=
        mul_le_mul hj_r hinv (by positivity) (by positivity)
      _ = (4 * (Δ : ℝ) + 2 * (T : ℝ) + 8) / (D_y : ℝ) := by ring
  have h2_bound : (2 * (T : ℝ) + 8) / (D_y : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hDy_pos]
    have h1 : (2 * T : ℝ) ≤ (D_y : ℝ) := by exact_mod_cast h2T
    have h2 : (8 : ℝ) ≤ (D_y : ℝ) := by exact_mod_cast h8D
    linarith
  have hsplit_div : (4 * (Δ : ℝ) + 2 * (T : ℝ) + 8) / (D_y : ℝ) =
      4 * (Δ : ℝ) / (D_y : ℝ) + (2 * (T : ℝ) + 8) / (D_y : ℝ) := by ring
  linarith

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7StripCovering.lean | Approved | 2026-12-07 -/
