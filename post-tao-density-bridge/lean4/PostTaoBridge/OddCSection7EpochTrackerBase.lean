/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCSection7Lemma79Base
import PostTaoBridge.OddCSection7EpochPigeonholeCore

/-!
# Odd-`c` Section 7 Epoch Tracker Invariants & Interval Covering

Completes the odd-`c` (`c % 3 ≠ 0`) port of `CollatzAnalytic.Section7EpochSetup` and
`CollatzAnalytic.Section7EpochTracker` atop `OddCSection7EpochPigeonholeCore` (`PT #289`) and
`OddCSection7Lemma79Base`:

1. `geomPairTupleExpect_subslice` & `geomPairTupleExpect_subinterval_bad_le_c`.
2. `epochStartStepC_spec`, `epochEndStepC_bounds`, `epoch_order_c`.
3. `epoch_width_step_bound_c`, `whiteCountC_idx_ge`, `triangleExitCountC_idx_ge`,
   `epochCountC_le_one_add_white_add_tri`, `runEpochTrkC_not_clear_spec`, and
   `epoch_interval_covering_c`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSection7EpochTrackerBase

open scoped BigOperators
open PostTaoBridge.OddCSection7TriangleGeometryBase
open PostTaoBridge.OddCSection7PairExpectationBase
open PostTaoBridge.OddCSection7WhiteContractionCore
open PostTaoBridge.OddCSection7PairCombinatorsBase
open PostTaoBridge.OddCSection7PairCombinatorsCore
open PostTaoBridge.OddCSection7WallCoordinatesBase
open PostTaoBridge.OddCSection7Lemma79Base
open PostTaoBridge.OddCSection7EpochPigeonholeCore

noncomputable section
open Classical

/-! ## 1. Subinterval Deviation Bad-Event Probability Bound -/

theorem geomPairTupleExpect_subslice_zero (t m : ℕ) (htm : t ≤ m) (P : List ℕ → Prop) :
    geomPairTupleExpect m (fun cs => if P (cs.take t) then (1 : ℝ) else 0) =
      geomPairTupleExpect t (fun ls => if P ls then (1 : ℝ) else 0) := by
  induction t generalizing m P with
  | zero =>
    have hcon : geomPairTupleExpect m (fun cs => if P (cs.take 0) then (1 : ℝ) else 0) =
        geomPairTupleExpect m (fun _ => if P [] then (1 : ℝ) else 0) :=
      geomPairTupleExpect_congr_len m _ _ fun cs _ _ => by by_cases hp : P [] <;> simp [hp]
    rw [hcon, geomPairTupleExpect_const]; rfl
  | succ t ih =>
    cases m with
    | zero => omega
    | succ m' =>
      change geomPairExpect (fun d => geomPairTupleExpect m'
          (fun cs => if P (d :: cs.take t) then (1 : ℝ) else 0)) =
        geomPairExpect (fun d => geomPairTupleExpect t
          (fun ls => if P (d :: ls) then (1 : ℝ) else 0))
      unfold geomPairExpect; congr 1; funext s; congr 1
      exact ih m' (by omega) (fun ls => P ((s + 2) :: ls))

theorem geomPairTupleExpect_subslice (i t m : ℕ) (hit : i + t ≤ m) (P : List ℕ → Prop) :
    geomPairTupleExpect m (fun cs => if P ((cs.drop i).take t) then (1 : ℝ) else 0) =
      geomPairTupleExpect t (fun ls => if P ls then (1 : ℝ) else 0) := by
  induction i generalizing m P with
  | zero => simpa using geomPairTupleExpect_subslice_zero t m (by omega) P
  | succ i ih =>
    cases m with
    | zero => omega
    | succ m' =>
      change geomPairExpect (fun _ => geomPairTupleExpect m'
          (fun cs => if P ((cs.drop i).take t) then (1 : ℝ) else 0)) = _
      unfold geomPairExpect
      have hcon : (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
          geomPairTupleExpect m' (fun cs => if P ((cs.drop i).take t) then (1 : ℝ) else 0)) =
        fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
          geomPairTupleExpect t (fun ls => if P ls then (1 : ℝ) else 0) := by
        funext s; congr 1; exact ih m' (by omega) P
      rw [hcon]; exact geomPairExpect_const_val _

theorem geomPairTupleExpect_subinterval_single_bad_c (i t m L₂ : ℕ)
    (hit : i + t ≤ m) (hL : 2 ≤ L₂) (htL : L₂ ^ 3 ≤ t) :
    geomPairTupleExpect m
        (fun cs => if (Nat.sqrt t : ℝ) * (L₂ : ℝ) ≤
            |(((cs.drop i).take t).sum : ℝ) - 4 * (t : ℝ)| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by
  have ht4 : 4 ≤ t := by have : 2 ^ 3 ≤ L₂ ^ 3 := Nat.pow_le_pow_left hL 3; omega
  have ht1 : 1 ≤ t := by omega
  rw [geomPairTupleExpect_subslice i t m hit
    (fun ls => (Nat.sqrt t : ℝ) * (L₂ : ℝ) ≤ |(ls.sum : ℝ) - 4 * (t : ℝ)|)]
  set D : ℕ := Nat.sqrt t * L₂
  have hD_cast : (D : ℝ) = (Nat.sqrt t : ℝ) * (L₂ : ℝ) := by dsimp [D]; push_cast; rfl
  have hch := geomPairTupleExpect_chernoff_dev t D ht1
  dsimp only at hch; rw [hD_cast] at hch
  refine hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hsq_ge : (t : ℝ) / 4 ≤ (Nat.sqrt t : ℝ) ^ 2 := by
    have hs1 : 1 ≤ Nat.sqrt t := Nat.sqrt_pos.mpr (by omega)
    have hlt_sq : t < (Nat.sqrt t + 1) ^ 2 := by have h := Nat.lt_succ_sqrt t; nlinarith
    have hlt4 : t < 4 * (Nat.sqrt t) ^ 2 := by
      calc t < (Nat.sqrt t + 1) ^ 2 := hlt_sq
        _ ≤ (2 * Nat.sqrt t) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * (Nat.sqrt t) ^ 2 := by ring
    have hlt4_r : (t : ℝ) < 4 * (Nat.sqrt t : ℝ) ^ 2 := by exact_mod_cast hlt4
    linarith
  by_cases hsmall : (D : ℝ) ≤ 5 * (t : ℝ)
  · rw [min_eq_right (by rw [div_le_iff₀ (by positivity)]; linarith)]
    have hD2 : (t : ℝ) / 4 * (L₂ : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
      rw [hD_cast]
      calc (t : ℝ) / 4 * (L₂ : ℝ) ^ 2 ≤ (Nat.sqrt t : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq_ge (by positivity)
        _ = ((Nat.sqrt t : ℝ) * (L₂ : ℝ)) ^ 2 := by ring
    have hdiv : ((L₂ : ℝ) ^ 2) / 800 ≤ (D : ℝ) * ((D : ℝ) / (20 * (t : ℝ))) / 10 := by
      rw [show (D : ℝ) * ((D : ℝ) / (20 * (t : ℝ))) / 10 = (D : ℝ) ^ 2 / (200 * (t : ℝ)) by ring,
        le_div_iff₀ (by positivity)]
      calc (L₂ : ℝ) ^ 2 / 800 * (200 * (t : ℝ)) = (t : ℝ) / 4 * (L₂ : ℝ) ^ 2 := by ring
        _ ≤ (D : ℝ) ^ 2 := hD2
    have hneg : -((D : ℝ) * ((D : ℝ) / (20 * (t : ℝ))) / 10) ≤ -((L₂ : ℝ) ^ 2) / 800 := by linarith
    rw [← hD_cast]; simpa [neg_div, neg_mul] using hneg
  · push Not at hsmall
    rw [min_eq_left (by rw [le_div_iff₀ (by positivity)]; linarith)]
    have hL2_le_t : (L₂ : ℝ) ^ 2 ≤ (t : ℝ) := by
      exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)) htL
    linarith

theorem geomPairTupleExpect_subinterval_bad_le_c (m L₂ : ℕ) (hL : 2 ≤ L₂) :
    geomPairTupleExpect m (fun cs => if SubintervalGood L₂ m cs then (0 : ℝ) else 1) ≤
      2 * ((m : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by
  set S : Finset (ℕ × ℕ) :=
    (Finset.range m ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 ≤ m ∧ L₂ ^ 3 ≤ p.2)
  let Q : (ℕ × ℕ) → List ℕ → Prop := fun p cs =>
    (Nat.sqrt p.2 : ℝ) * (L₂ : ℝ) ≤ |(((cs.drop p.1).take p.2).sum : ℝ) - 4 * (p.2 : ℝ)|
  have himp : ∀ cs : List ℕ, cs.length = m → (∀ d ∈ cs, 2 ≤ d) →
      ¬ SubintervalGood L₂ m cs → ∃ p ∈ S, Q p cs := fun cs _ _ hnot => by
    simp only [SubintervalGood, not_forall, not_lt] at hnot
    rcases hnot with ⟨i, t, hit, htL, hbad⟩
    have ht1 : 1 ≤ t := le_trans (Nat.one_le_pow 3 L₂ (by omega)) htL
    exact ⟨(i, t), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ⟨hit, htL⟩⟩, hbad⟩
  have hmono_u :
      geomPairTupleExpect m (fun cs => if ¬ SubintervalGood L₂ m cs then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m (fun cs => ∑ p ∈ S, if Q p cs then (1 : ℝ) else 0) :=
    geomPairTupleExpect_mono_of_bd m (S.card + 1 : ℝ) _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun cs hlen h2 => by
        by_cases hbad : ¬ SubintervalGood L₂ m cs
        · rcases himp cs hlen h2 hbad with ⟨p, hp, hq⟩
          rw [ite_eq_left hbad]
          exact (by simp [hq] : (1 : ℝ) ≤ if Q p cs then 1 else 0).trans
            (Finset.single_le_sum (f := fun p => if Q p cs then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hp)
        · rw [ite_eq_right hbad]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      (fun _ _ _ => le_trans (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> norm_num)
        (by simp only [nsmul_eq_mul, mul_one]; linarith))
  have hunion := hmono_u.trans (geomPairTupleExpect_finset_sum_le S m
    (fun p cs => if Q p cs then (1 : ℝ) else 0)
    (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num))
  have hcongr : geomPairTupleExpect m (fun cs => if SubintervalGood L₂ m cs then (0 : ℝ) else 1) =
      geomPairTupleExpect m (fun cs => if ¬ SubintervalGood L₂ m cs then (1 : ℝ) else 0) :=
    geomPairTupleExpect_congr_len m _ _ fun cs _ _ => by by_cases h : SubintervalGood L₂ m cs <;> simp [h]
  rw [hcongr]
  have hsum_bd : ∑ p ∈ S, geomPairTupleExpect m (fun cs => if Q p cs then (1 : ℝ) else 0) ≤
      (S.card : ℝ) * (2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800)) :=
    (Finset.sum_le_sum fun p hp => by
      rcases (Finset.mem_filter.mp hp).2 with ⟨hit, htL⟩
      exact geomPairTupleExpect_subinterval_single_bad_c p.1 p.2 m L₂ hit hL htL).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcard_le : S.card ≤ m ^ 2 := by
    let S' := (Finset.range m ×ˢ Finset.Icc 1 m).filter (fun p => p.1 + p.2 ≤ m ∧ L₂ ^ 3 ≤ p.2)
    have hsub : S ⊆ S' := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hm, hit, htL⟩
      rcases Finset.mem_product.mp hm with ⟨hp1, _⟩
      have hp2_1 : 1 ≤ p.2 := le_trans (Nat.one_le_pow 3 L₂ (by omega)) htL
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hp1, Finset.mem_Icc.mpr ⟨hp2_1, by omega⟩⟩, hit, htL⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_le_card (Finset.filter_subset _ _))
    rw [Finset.card_product, Finset.card_range, Nat.card_Icc] at hc
    simpa [sq] using hc
  calc geomPairTupleExpect m (fun cs => if ¬ SubintervalGood L₂ m cs then (1 : ℝ) else 0)
      ≤ (S.card : ℝ) * (2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800)) := hunion.trans hsum_bd
    _ ≤ ((m : ℝ) ^ 2) * (2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
    _ = 2 * ((m : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by ring

/-! ## 2. Odd-`c` Epoch Tracker Specification & Ordering -/

theorem exists_epochStartStepC {c : ℤ} {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} (cs : List ℕ)
    {z : ℕ} (hz : z < epochCountC c n t_s L₀ ξ cs) :
    ∃ j < cs.length, isEpochStartAtC c n t_s L₀ ξ z (cs.take j) = true := by
  let S := (Finset.range (cs.length + 1)).filter
    fun k => z < (runEpochTrkC c n t_s L₀ ξ (cs.take k)).epCount
  have hne : S.Nonempty := ⟨cs.length, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by simpa [epochCountC] using hz⟩⟩
  let k := S.min' hne
  have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
  have hk_le : k ≤ cs.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem.1)
  have hk_pos : 0 < k := by
    by_contra h0
    have hzero : (runEpochTrkC c n t_s L₀ ξ (cs.take k)).epCount = 0 := by
      rw [show k = 0 by omega, List.take_zero]; rfl
    have := hk_mem.2; rw [hzero] at this; omega
  set j := k - 1
  have hj_lt : j < cs.length := by omega
  have hj_le_z : (runEpochTrkC c n t_s L₀ ξ (cs.take j)).epCount ≤ z := by
    by_contra hnot
    have hmem : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Nat.lt_of_not_ge hnot⟩
    have := Finset.min'_le S j hmem; omega
  have htake : cs.take k = cs.take j ++ [cs[j]] := by
    have := List.take_succ_eq_append_getElem (i := j) (l := cs) hj_lt
    simp [show j + 1 = k by omega]
  have hinc := hk_mem.2
  rw [htake, runEpochTrkC_append, List.foldl_cons, List.foldl_nil] at hinc
  unfold stepEpochTrkC at hinc; dsimp only at hinc
  by_cases hent : (trkClear (runEpochTrkC c n t_s L₀ ξ (cs.take j)) &&
      decide (isBlackC c n (n - (t_s + 2 * (runEpochTrkC c n t_s L₀ ξ (cs.take j)).steps))
        (runEpochTrkC c n t_s L₀ ξ (cs.take j)).curL ξ)) = true
  · rw [ite_eq_left hent] at hinc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hent
    refine ⟨j, hj_lt, ?_⟩
    unfold isEpochStartAtC
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hent.1, hent.2⟩, by dsimp only at hinc; omega⟩
  · have hf : (trkClear (runEpochTrkC c n t_s L₀ ξ (cs.take j)) &&
        decide (isBlackC c n (n - (t_s + 2 * (runEpochTrkC c n t_s L₀ ξ (cs.take j)).steps))
          (runEpochTrkC c n t_s L₀ ξ (cs.take j)).curL ξ)) = false :=
      Bool.eq_false_iff.mpr hent
    rw [hf] at hinc; simp only [Bool.false_eq_true, ↓reduceIte] at hinc
    exact absurd (lt_of_lt_of_le hinc hj_le_z) (Nat.lt_irrefl _)

theorem epochStartStepC_spec {c : ℤ} {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ} {z : ℕ}
    (hz : z < epochCountC c n t_s L₀ ξ cs) :
    epochStartStepC c n t_s L₀ ξ cs z < cs.length ∧
      isEpochStartAtC c n t_s L₀ ξ z (cs.take (epochStartStepC c n t_s L₀ ξ cs z)) = true := by
  obtain ⟨j, hj_lt, hst⟩ := exists_epochStartStepC cs hz
  have heq := (epochStartStepC_eq_of_isStart hj_lt hst).2
  rw [heq]; exact ⟨hj_lt, hst⟩

theorem epochEndStepC_bounds {c : ℤ} {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ} {z : ℕ}
    (hz : z < epochCountC c n t_s L₀ ξ cs) :
    epochStartStepC c n t_s L₀ ξ cs z < epochEndStepC c n t_s L₀ ξ cs z ∧
      epochEndStepC c n t_s L₀ ξ cs z ≤ cs.length ∧
      (∀ j, epochStartStepC c n t_s L₀ ξ cs z < j → j < epochEndStepC c n t_s L₀ ξ cs z →
        L₀ + 2 + (cs.take j).sum ≤ epochWallC c n t_s L₀ ξ cs z) ∧
      (epochEndStepC c n t_s L₀ ξ cs z < cs.length →
        epochWallC c n t_s L₀ ξ cs z < L₀ + 2 + (cs.take (epochEndStepC c n t_s L₀ ξ cs z)).sum) := by
  have hs_lt := (epochStartStepC_spec hz).1
  unfold epochEndStepC; dsimp only
  set s := epochStartStepC c n t_s L₀ ξ cs z
  set w := epochWallC c n t_s L₀ ξ cs z
  set E := (Finset.range (cs.length + 1)).filter
    fun j => s < j ∧ (w < L₀ + 2 + (cs.take j).sum ∨ j = cs.length)
  have hne : E.Nonempty := ⟨cs.length, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hs_lt, Or.inr rfl⟩⟩
  simp only [hne, ↓reduceDIte]
  have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem E hne)
  have hmin_le : E.min' hne ≤ cs.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmin_mem.1)
  refine ⟨hmin_mem.2.1, hmin_le, ?_, ?_⟩
  · intro j hlj hjlt
    by_contra hnot
    have := Finset.min'_le E j (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hlj, Or.inl (Nat.not_le.mp hnot)⟩)
    omega
  · intro hlt; rcases hmin_mem.2.2 with hw | heq <;> [exact hw; omega]

theorem runEpochTrkC_during_epoch {c : ℤ} {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ} {z : ℕ}
    (hz : z < epochCountC c n t_s L₀ ξ cs) :
    ∀ j, epochStartStepC c n t_s L₀ ξ cs z < j → j ≤ epochEndStepC c n t_s L₀ ξ cs z →
      (runEpochTrkC c n t_s L₀ ξ (cs.take j)).active = true ∧
        (runEpochTrkC c n t_s L₀ ξ (cs.take j)).wall = epochWallC c n t_s L₀ ξ cs z ∧
        (runEpochTrkC c n t_s L₀ ξ (cs.take j)).epCount = z + 1 := by
  have hspec := epochStartStepC_spec hz
  have heb := epochEndStepC_bounds hz
  set s := epochStartStepC c n t_s L₀ ξ cs z
  set w := epochWallC c n t_s L₀ ξ cs z
  intro j hlt hjle
  obtain ⟨d, rfl⟩ : ∃ d, j = s + 1 + d := ⟨j - (s + 1), by omega⟩
  induction d with
  | zero =>
    have htake : cs.take (s + 1) = cs.take s ++ [cs[s]] := List.take_succ_eq_append_getElem hspec.1
    rw [htake, runEpochTrkC_append, List.foldl_cons, List.foldl_nil]
    have hst := hspec.2; unfold isEpochStartAtC at hst
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
    dsimp [stepEpochTrkC]
    simp only [hst.1.1, hst.1.2, decide_true, Bool.and_self, ↓reduceIte, hst.2]
    have hweq : (runEpochTrkC c n t_s L₀ ξ (cs.take s)).curL +
        pointVal2C c n (n - (t_s + 2 * (runEpochTrkC c n t_s L₀ ξ (cs.take s)).steps))
          (runEpochTrkC c n t_s L₀ ξ (cs.take s)).curL ξ = w := by
      dsimp [w, epochWallC, epochWidthC]
      rw [runEpochTrkC_steps, runEpochTrkC_curL, List.length_take_of_le hspec.1.le]
    exact ⟨trivial, hweq, trivial⟩
  | succ d ih =>
    have ih' := ih (by omega) (by omega)
    have hidx_lt : s + 1 + d < cs.length := by have := heb.2.1; omega
    have htake : cs.take (s + 1 + (d + 1)) = cs.take (s + 1 + d) ++ [cs[s + 1 + d]] :=
      List.take_succ_eq_append_getElem hidx_lt
    rw [htake, runEpochTrkC_append, List.foldl_cons, List.foldl_nil]
    have hw_le := heb.2.2.1 (s + 1 + d) (by omega) (by omega)
    have hclr : trkClear (runEpochTrkC c n t_s L₀ ξ (cs.take (s + 1 + d))) = false := by
      dsimp [trkClear]; rw [ih'.1, ih'.2.1, runEpochTrkC_curL]
      simp [Nat.not_lt.mpr hw_le]
    dsimp [stepEpochTrkC]
    simp [hclr, ih'.1, ih'.2.1, ih'.2.2]

theorem epoch_order_c {c : ℤ} {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ} {x y : ℕ}
    (hxy : x < y) (hy : y < epochCountC c n t_s L₀ ξ cs) :
    epochEndStepC c n t_s L₀ ξ cs x ≤ epochStartStepC c n t_s L₀ ξ cs y := by
  have hx := lt_trans hxy hy
  have hdur := runEpochTrkC_during_epoch hx
  have hsy := epochStartStepC_spec hy
  have hsy_ep : (runEpochTrkC c n t_s L₀ ξ (cs.take (epochStartStepC c n t_s L₀ ξ cs y))).epCount = y := by
    have h := hsy.2; unfold isEpochStartAtC at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  by_contra hlt
  have h_le : epochStartStepC c n t_s L₀ ξ cs y < epochEndStepC c n t_s L₀ ξ cs x := Nat.lt_of_not_ge hlt
  have hsx_lt_sy : epochStartStepC c n t_s L₀ ξ cs x < epochStartStepC c n t_s L₀ ξ cs y := by
    by_contra hnot
    have hle2 := Nat.not_lt.mp hnot
    have hsplit : cs.take (epochStartStepC c n t_s L₀ ξ cs x) =
        cs.take (epochStartStepC c n t_s L₀ ξ cs y) ++
          (cs.take (epochStartStepC c n t_s L₀ ξ cs x)).drop (epochStartStepC c n t_s L₀ ξ cs y) := by
      have h := (List.take_append_drop (epochStartStepC c n t_s L₀ ξ cs y)
        (cs.take (epochStartStepC c n t_s L₀ ξ cs x))).symm
      rwa [List.take_take, Nat.min_eq_left hle2] at h
    have hm := runEpochTrkC_epCount_mono c n t_s L₀ ξ
      (cs.take (epochStartStepC c n t_s L₀ ξ cs y))
      ((cs.take (epochStartStepC c n t_s L₀ ξ cs x)).drop (epochStartStepC c n t_s L₀ ξ cs y))
    rw [← hsplit] at hm
    have hx_ep : (runEpochTrkC c n t_s L₀ ξ (cs.take (epochStartStepC c n t_s L₀ ξ cs x))).epCount = x := by
      have h := (epochStartStepC_spec hx).2; unfold isEpochStartAtC at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
    omega
  have hst_sy := hsy.2; unfold isEpochStartAtC at hst_sy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_sy
  have hdur' := hdur _ hsx_lt_sy h_le.le
  have hw_le := (epochEndStepC_bounds hx).2.2.1 _ hsx_lt_sy h_le
  have hclr_f : trkClear (runEpochTrkC c n t_s L₀ ξ (cs.take (epochStartStepC c n t_s L₀ ξ cs y))) = false := by
    dsimp [trkClear]; rw [hdur'.1, hdur'.2.1, runEpochTrkC_curL]
    simp [Nat.not_lt.mpr hw_le]
  rw [hst_sy.1.1] at hclr_f; cases hclr_f

/-! ## 3. Width-Step Bound, White/Triangle Counts, & Interval Covering -/

theorem epoch_width_step_bound_c {c : ℤ} {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    (h2 : ∀ d ∈ cs, 2 ≤ d) {z : ℕ} (hz : z < epochCountC c n t_s L₀ ξ cs) :
    epochEndStepC c n t_s L₀ ξ cs z - epochStartStepC c n t_s L₀ ξ cs z ≤
      epochWidthC c n t_s L₀ ξ cs z + 1 := by
  have heb := epochEndStepC_bounds hz
  set s := epochStartStepC c n t_s L₀ ξ cs z
  set e := epochEndStepC c n t_s L₀ ξ cs z
  have hge2 : ∀ l : List ℕ, (∀ d ∈ l, 2 ≤ d) → 2 * l.length ≤ l.sum := fun l hl => by
    induction l with
    | nil => simp
    | cons a l ih =>
      have := hl a (by simp); have := ih fun y hy => hl y (by simp [hy]); simp; omega
  have htake : cs.take (e - 1) = cs.take s ++ (cs.take (e - 1)).drop s := by
    have h := (List.take_append_drop s (cs.take (e - 1))).symm
    rwa [List.take_take, Nat.min_eq_left (by omega)] at h
  have hs := congrArg List.sum htake; rw [List.sum_append] at hs
  have hdl : ((cs.take (e - 1)).drop s).length = e - 1 - s := by
    simp [List.length_drop, List.length_take, Nat.min_eq_left (by omega : e - 1 ≤ cs.length)]
  have hsub := hge2 ((cs.take (e - 1)).drop s) fun d hd =>
    h2 d (List.mem_of_mem_take (List.mem_of_mem_drop hd))
  by_cases he1 : e - 1 = s
  · omega
  · have hw_e1 := heb.2.2.1 (e - 1) (by omega) (by omega)
    change L₀ + 2 + (cs.take (e - 1)).sum ≤ L₀ + 2 + (cs.take s).sum + epochWidthC c n t_s L₀ ξ cs z at hw_e1
    omega

theorem whiteCountC_idx_ge {c : ℤ} {n t L : ℕ} {ξ : ZMod (3 ^ n)} (cs : List ℕ)
    (W : Finset ℕ) (hW : ∀ i ∈ W, i < cs.length ∧
      isWhiteC c n (n - (t + 2 * i)) (L + 2 + (cs.take i).sum) ξ) :
    W.card ≤ whiteCountC c n t L ξ cs := by
  induction cs generalizing t L W with
  | nil =>
    have : W = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by simpa using (hW i hi).1
    subst this; simp [whiteCountC]
  | cons d cs ih =>
    let W' := (W.filter (0 < ·)).image (· - 1)
    have ih' := ih (t := t + 2) (L := L + d) W' fun j hj => by
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      rcases Finset.mem_filter.mp hi with ⟨hiW, hi0⟩
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hsp := hW (j + 1) hiW
      refine ⟨by simpa using hsp.1, ?_⟩
      have htw := hsp.2
      rw [show t + 2 * (j + 1) = t + 2 + 2 * j by omega, List.take_succ_cons, List.sum_cons,
        show L + 2 + (d + (cs.take j).sum) = L + d + 2 + (cs.take j).sum by omega] at htw
      exact htw
    have hcard_split : W.card ≤ (if 0 ∈ W then 1 else 0) + W'.card := by
      have himg : (W'.image (· + 1)).card ≤ W'.card := Finset.card_image_le
      by_cases h0 : 0 ∈ W
      · have hsub : W ⊆ insert 0 (W'.image (· + 1)) := fun i hi => by
          cases i with
          | zero => simp
          | succ j =>
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_image.mpr
              ⟨j + 1, Finset.mem_filter.mpr ⟨hi, Nat.zero_lt_succ j⟩, rfl⟩, rfl⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 (W'.image (· + 1)))
        simp only [h0, ↓reduceIte]; omega
      · have hsub : W ⊆ W'.image (· + 1) := fun i hi => by
          cases i with
          | zero => exact absurd hi h0
          | succ j =>
            exact Finset.mem_image.mpr ⟨j, Finset.mem_image.mpr
              ⟨j + 1, Finset.mem_filter.mpr ⟨hi, Nat.zero_lt_succ j⟩, rfl⟩, rfl⟩
        have h1 := Finset.card_le_card hsub
        simp only [h0, ↓reduceIte, zero_add]; omega
    rw [whiteCountC_cons]
    by_cases h0 : 0 ∈ W
    · have h0w : isWhiteC c n (n - t) (L + 2) ξ := by simpa using (hW 0 h0).2
      simp only [h0, h0w, ↓reduceIte] at hcard_split ⊢; omega
    · simp only [h0, ↓reduceIte, zero_add] at hcard_split; split_ifs <;> omega

theorem triangleExitCountC_idx_ge {c : ℤ} {n t L : ℕ} {ξ : ZMod (3 ^ n)} (cs : List ℕ)
    (T : Finset ℕ) (hT : ∀ i ∈ T, ∃ h : i + 1 < cs.length,
      isBlackC c n (n - (t + 2 * i)) (L + 2 + (cs.take i).sum) ξ ∧
        pointVal2C c n (n - (t + 2 * i)) (L + 2 + (cs.take i).sum) ξ < cs[i]) :
    T.card ≤ triangleExitCountC c n t L ξ cs := by
  induction cs generalizing t L T with
  | nil =>
    have : T = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      rcases hT i hi with ⟨h, _⟩; simp at h
    subst this; simp [triangleExitCountC]
  | cons d cs ih =>
    cases cs with
    | nil =>
      have : T = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
        rcases hT i hi with ⟨h, _⟩; simp at h
      subst this; simp [triangleExitCountC]
    | cons d₂ rest =>
      let T' := (T.filter (0 < ·)).image (· - 1)
      have ih' := ih (t := t + 2) (L := L + d) T' fun j hj => by
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        rcases Finset.mem_filter.mp hi with ⟨hiT, hi0⟩
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rcases hT (j + 1) hiT with ⟨hi_len, hblk, hpv⟩
        refine ⟨by simpa using hi_len, ?_⟩
        rw [show t + 2 * (j + 1) = t + 2 + 2 * j by omega, List.take_succ_cons, List.sum_cons,
          show L + 2 + (d + ((d₂ :: rest).take j).sum) = L + d + 2 + ((d₂ :: rest).take j).sum by omega]
          at hblk hpv
        exact ⟨hblk, hpv⟩
      rw [triangleExitCountC]
      by_cases h0 : 0 ∈ T
      · rcases hT 0 h0 with ⟨_, hblk0, hpv0⟩
        have h0' : isBlackC c n (n - t) (L + 2) ξ ∧ pointVal2C c n (n - t) (L + 2) ξ < d := by
          simpa using ⟨hblk0, hpv0⟩
        have hsub : T ⊆ insert 0 (T'.image (· + 1)) := fun i hi => by
          cases i with
          | zero => simp
          | succ j =>
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_image.mpr
              ⟨j + 1, Finset.mem_filter.mpr ⟨hi, Nat.zero_lt_succ j⟩, rfl⟩, rfl⟩)
        have hc1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 (T'.image (· + 1)))
        have hc2 := Finset.card_image_le (f := (· + 1)) (s := T')
        rw [ite_eq_left h0']; omega
      · have hsub : T ⊆ T'.image (· + 1) := fun i hi => by
          cases i with
          | zero => exact absurd hi h0
          | succ j =>
            exact Finset.mem_image.mpr ⟨j, Finset.mem_image.mpr
              ⟨j + 1, Finset.mem_filter.mpr ⟨hi, Nat.zero_lt_succ j⟩, rfl⟩, rfl⟩
        have hc1 := (Finset.card_le_card hsub).trans Finset.card_image_le
        split_ifs <;> omega

theorem runEpochTrkC_not_clear_spec {c : ℤ} {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    (k : ℕ) (hk : k ≤ cs.length) (hnclr : trkClear (runEpochTrkC c n t_s L₀ ξ (cs.take k)) = false) :
    0 < (runEpochTrkC c n t_s L₀ ξ (cs.take k)).epCount ∧
      let z := (runEpochTrkC c n t_s L₀ ξ (cs.take k)).epCount - 1
      z < epochCountC c n t_s L₀ ξ cs ∧
        (runEpochTrkC c n t_s L₀ ξ (cs.take k)).active = true ∧
        (runEpochTrkC c n t_s L₀ ξ (cs.take k)).wall = epochWallC c n t_s L₀ ξ cs z ∧
        epochStartStepC c n t_s L₀ ξ cs z < k ∧
        k ≤ epochEndStepC c n t_s L₀ ξ cs z := by
  induction k with
  | zero => simp [runEpochTrkC, initEpochTrk, trkClear] at hnclr
  | succ k ih =>
    have hk_lt : k < cs.length := by omega
    have htake : cs.take (k + 1) = cs.take k ++ [cs[k]] := List.take_succ_eq_append_getElem hk_lt
    set st := runEpochTrkC c n t_s L₀ ξ (cs.take k)
    rw [htake, runEpochTrkC_append, List.foldl_cons, List.foldl_nil] at hnclr
    change trkClear (stepEpochTrkC c n t_s ξ st cs[k]) = false at hnclr
    have hst_steps : st.steps = k := (runEpochTrkC_steps c n t_s L₀ ξ _).trans (List.length_take_of_le (by omega))
    have hst_curL : st.curL = L₀ + 2 + (cs.take k).sum := runEpochTrkC_curL c n t_s L₀ ξ _
    by_cases hclr : trkClear st = true
    · by_cases hblk : isBlackC c n (n - (t_s + 2 * st.steps)) st.curL ξ
      · have his : isEpochStartAtC c n t_s L₀ ξ st.epCount (cs.take k) = true := by
          unfold isEpochStartAtC; simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hclr, hblk⟩, rfl⟩
        rcases epochStartStepC_eq_of_isStart hk_lt his with ⟨hz_ec, hsz_eq⟩
        have hw_eq : st.curL + pointVal2C c n (n - (t_s + 2 * st.steps)) st.curL ξ =
            epochWallC c n t_s L₀ ξ cs st.epCount := by
          dsimp [epochWallC, epochWidthC]; rw [hsz_eq, hst_steps, hst_curL]
        have hstep_ep : (stepEpochTrkC c n t_s ξ st cs[k]).epCount = st.epCount + 1 := by
          dsimp [stepEpochTrkC]; simp [hclr, hblk]
        have hstep_act : (stepEpochTrkC c n t_s ξ st cs[k]).active = true := by
          dsimp [stepEpochTrkC]; simp [hclr, hblk]
        have hstep_wall : (stepEpochTrkC c n t_s ξ st cs[k]).wall =
            epochWallC c n t_s L₀ ξ cs st.epCount := by
          dsimp [stepEpochTrkC]; simp only [hclr, hblk, decide_true, Bool.and_self, ↓reduceIte]; exact hw_eq
        have hcurL_next : (stepEpochTrkC c n t_s ξ st cs[k]).curL = L₀ + 2 + (cs.take (k + 1)).sum := by
          rw [htake, List.sum_append, List.sum_singleton]; dsimp [stepEpochTrkC]; simp [hclr, hblk]; omega
        have hle_w : L₀ + 2 + (cs.take (k + 1)).sum ≤ epochWallC c n t_s L₀ ξ cs st.epCount := by
          dsimp [trkClear] at hnclr; rw [hstep_act, hstep_wall, hcurL_next] at hnclr
          simpa [decide_eq_false_iff_not, not_lt] using hnclr
        have heb := epochEndStepC_bounds hz_ec
        have hk1_le : k + 1 ≤ epochEndStepC c n t_s L₀ ξ cs st.epCount := by
          by_contra hnot
          have hek : epochEndStepC c n t_s L₀ ξ cs st.epCount = k := by omega
          have hlt := heb.2.2.2 (by omega)
          rw [hek] at hlt
          have hms : (cs.take k).sum ≤ (cs.take (k + 1)).sum := by
            rw [htake, List.sum_append, List.sum_singleton]; omega
          omega
        rw [htake, runEpochTrkC_append, List.foldl_cons, List.foldl_nil]
        change 0 < (stepEpochTrkC c n t_s ξ st cs[k]).epCount ∧ _
        rw [hstep_ep, Nat.add_sub_cancel]
        exact ⟨Nat.zero_lt_succ _, hz_ec, hstep_act, hstep_wall, by omega, hk1_le⟩
      · have hact : (stepEpochTrkC c n t_s ξ st cs[k]).active = false := by
          dsimp [stepEpochTrkC]; simp [hclr, hblk]
        have : trkClear (stepEpochTrkC c n t_s ξ st cs[k]) = true := by
          dsimp [trkClear]; simp [hact]
        rw [this] at hnclr; cases hnclr
    · have hclr_f : trkClear st = false := Bool.eq_false_iff.mpr hclr
      rcases ih (by omega) hclr_f with ⟨hep0, hz_ec, hact_st, hw_st, hs_lt, hk_le⟩
      have hstep_ep : (stepEpochTrkC c n t_s ξ st cs[k]).epCount = st.epCount := by
        dsimp [stepEpochTrkC]; simp [hclr_f]
      have hstep_act : (stepEpochTrkC c n t_s ξ st cs[k]).active = true := by
        dsimp [stepEpochTrkC]; simp [hclr_f, hact_st]
      have hstep_wall : (stepEpochTrkC c n t_s ξ st cs[k]).wall =
          epochWallC c n t_s L₀ ξ cs (st.epCount - 1) := by
        dsimp [stepEpochTrkC]; simp [hclr_f, hw_st]
      have hcurL_next : (stepEpochTrkC c n t_s ξ st cs[k]).curL = L₀ + 2 + (cs.take (k + 1)).sum := by
        rw [htake, List.sum_append, List.sum_singleton]; dsimp [stepEpochTrkC]; simp [hclr_f]; omega
      have hle_w : L₀ + 2 + (cs.take (k + 1)).sum ≤ epochWallC c n t_s L₀ ξ cs (st.epCount - 1) := by
        dsimp [trkClear] at hnclr; rw [hstep_act, hstep_wall, hcurL_next] at hnclr
        simpa [decide_eq_false_iff_not, not_lt] using hnclr
      have heb := epochEndStepC_bounds hz_ec
      have hk1_le : k + 1 ≤ epochEndStepC c n t_s L₀ ξ cs (st.epCount - 1) := by
        by_contra hnot
        have hek : epochEndStepC c n t_s L₀ ξ cs (st.epCount - 1) = k := by omega
        have hlt := heb.2.2.2 (by omega)
        rw [hek] at hlt
        have hms : (cs.take k).sum ≤ (cs.take (k + 1)).sum := by
          rw [htake, List.sum_append, List.sum_singleton]; omega
        omega
      rw [htake, runEpochTrkC_append, List.foldl_cons, List.foldl_nil]
      change 0 < (stepEpochTrkC c n t_s ξ st cs[k]).epCount ∧ _
      rw [hstep_ep]
      exact ⟨hep0, hz_ec, hstep_act, hstep_wall, by omega, hk1_le⟩

theorem epochCountC_le_one_add_white_add_tri {c : ℤ} (hc : c % 3 ≠ 0) {n t_s L₀ : ℕ}
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (cs : List ℕ) (htm : t_s + 2 * cs.length + 15 ≤ n) :
    epochCountC c n t_s L₀ ξ cs ≤
      1 + whiteCountC c n t_s L₀ ξ cs + triangleExitCountC c n t_s L₀ ξ cs := by
  set ec := epochCountC c n t_s L₀ ξ cs
  rcases le_or_gt ec 1 with hec1 | hec_gt1
  · omega
  · have h_choice : ∀ z < ec - 1,
        (∃ i, epochStartStepC c n t_s L₀ ξ cs z ≤ i ∧ i < epochEndStepC c n t_s L₀ ξ cs z ∧
          isWhiteC c n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ) ∨
        (let e := epochEndStepC c n t_s L₀ ξ cs z
         ∃ h : (e - 1) + 1 < cs.length,
           isBlackC c n (n - (t_s + 2 * (e - 1))) (L₀ + 2 + (cs.take (e - 1)).sum) ξ ∧
             pointVal2C c n (n - (t_s + 2 * (e - 1))) (L₀ + 2 + (cs.take (e - 1)).sum) ξ < cs[e - 1]) := by
      intro z hz
      have hz_ec : z < ec := by omega
      have hsp := epochStartStepC_spec hz_ec
      have heb := epochEndStepC_bounds hz_ec
      have hord := epoch_order_c (show z < z + 1 by omega) (show z + 1 < ec by omega)
      have hsy_lt := (epochStartStepC_spec (show z + 1 < ec by omega)).1
      set s := epochStartStepC c n t_s L₀ ξ cs z
      set e := epochEndStepC c n t_s L₀ ξ cs z
      set w := epochWallC c n t_s L₀ ξ cs z
      have he_lt_len : e < cs.length := by omega
      by_cases hexw : ∃ i, s ≤ i ∧ i < e ∧
          isWhiteC c n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ
      · exact Or.inl hexw
      · right
        have hall_blk : ∀ j, s ≤ j → j < e →
            isBlackC c n (n - (t_s + 2 * j)) (L₀ + 2 + (cs.take j).sum) ξ ∧
              pointWallC c n (n - (t_s + 2 * j)) (L₀ + 2 + (cs.take j).sum) ξ = w := by
          intro j hsj hje
          obtain ⟨d, rfl⟩ : ∃ d, j = s + d := ⟨j - s, by omega⟩
          induction d with
          | zero =>
            have hst := hsp.2; unfold isEpochStartAtC at hst
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
            rw [Nat.add_zero]
            have hsteps : (runEpochTrkC c n t_s L₀ ξ (cs.take s)).steps = s :=
              (runEpochTrkC_steps c n t_s L₀ ξ _).trans (List.length_take_of_le hsp.1.le)
            have hcurL : (runEpochTrkC c n t_s L₀ ξ (cs.take s)).curL = L₀ + 2 + (cs.take s).sum :=
              runEpochTrkC_curL c n t_s L₀ ξ _
            have hb_s := hst.1.2; rw [hsteps, hcurL] at hb_s; exact ⟨hb_s, rfl⟩
          | succ d ih =>
            have ih' := ih (by omega) (by omega)
            have hnot_w := fun hw => hexw ⟨s + (d + 1), by omega, hje, hw⟩
            have hblk_next : isBlackC c n (n - (t_s + 2 * (s + (d + 1))))
                (L₀ + 2 + (cs.take (s + (d + 1))).sum) ξ :=
              (isBlackC_or_isWhiteC c (by omega) (Nat.sub_le _ _) ξ).resolve_right hnot_w
            have hs_take' : cs.take (s + (d + 1)) = cs.take (s + d) ++ [cs[s + d]] := by
              have hidx : s + d < cs.length := by have := heb.2.1; omega
              rw [show s + (d + 1) = (s + d) + 1 by omega, List.take_succ_eq_append_getElem hidx]
            have hsum_next : L₀ + 2 + (cs.take (s + (d + 1))).sum =
                (L₀ + 2 + (cs.take (s + d)).sum) + cs[s + d] := by
              rw [hs_take', List.sum_append, List.sum_singleton]; omega
            have hw_next := heb.2.2.1 (s + (d + 1)) (by omega) hje
            have hpw := ih'.2; dsimp [pointWallC] at hpw
            have hj_le_v : cs[s + d] ≤ pointVal2C c n (n - (t_s + 2 * (s + d)))
                (L₀ + 2 + (cs.take (s + d)).sum) ξ := by rw [hsum_next] at hw_next; omega
            have hsame := symRep_same_wall_of_le_val2_c (j := cs[s + d]) (by omega) (Nat.sub_le _ _)
              hc hξ ih'.1 hj_le_v
            refine ⟨hblk_next, ?_⟩
            rw [show n - (t_s + 2 * (s + (d + 1))) = n - (t_s + 2 * (s + d)) - 2 by omega, hsum_next]
            exact hsame.2.1.trans ih'.2
        have hb_e1 := hall_blk (e - 1) (by have := heb.1; omega) (by have := heb.1; omega)
        have he1_take : cs.take e = cs.take (e - 1) ++ [cs[e - 1]] := by
          have hidx : e - 1 < cs.length := by have := heb.1; omega
          have heq_e : e = (e - 1) + 1 := by have := heb.1; omega
          conv_lhs => rw [heq_e]
          exact List.take_succ_eq_append_getElem hidx
        have hlt_w := heb.2.2.2 he_lt_len
        rw [he1_take, List.sum_append, List.sum_singleton] at hlt_w
        have hpw_eq := hb_e1.2; dsimp [pointWallC] at hpw_eq
        refine ⟨by have := heb.1; omega, hb_e1.1, ?_⟩
        have hlt_w' : w < L₀ + 2 + (cs.take (e - 1)).sum + cs[e - 1] := by
          dsimp only [w, e] at hlt_w ⊢; omega
        rw [← hpw_eq] at hlt_w'
        have hlt_v : pointVal2C c n (n - (t_s + 2 * (e - 1))) (L₀ + 2 + (cs.take (e - 1)).sum) ξ <
            cs[e - 1] := by omega
        exact hlt_v
    let Z_w := (Finset.range (ec - 1)).filter fun z =>
      ∃ i, epochStartStepC c n t_s L₀ ξ cs z ≤ i ∧ i < epochEndStepC c n t_s L₀ ξ cs z ∧
        isWhiteC c n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ
    let Z_t := Finset.range (ec - 1) \ Z_w
    have hsplit_card : ec - 1 ≤ Z_w.card + Z_t.card := by
      have hc := Finset.card_sdiff_add_card_eq_card (show Z_w ⊆ Finset.range (ec - 1) from
        Finset.filter_subset _ (Finset.range (ec - 1)))
      dsimp only [Z_t] at *; rw [Finset.card_range] at hc; omega
    let pickW : ℕ → ℕ := fun z => if h : z ∈ Z_w then Classical.choose (Finset.mem_filter.mp h).2 else 0
    have hpickW_inj : ∀ z₁ ∈ Z_w, ∀ z₂ ∈ Z_w, pickW z₁ = pickW z₂ → z₁ = z₂ := by
      intro z₁ hz₁ z₂ hz₂ heq
      have h1 := Classical.choose_spec (Finset.mem_filter.mp hz₁).2
      have h2 := Classical.choose_spec (Finset.mem_filter.mp hz₂).2
      simp only [pickW, hz₁, hz₂, ↓reduceDIte] at heq
      rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
      · have hord := epoch_order_c (c := c) (n := n) (t_s := t_s) (L₀ := L₀) (ξ := ξ) (cs := cs)
          hlt (by have := Finset.mem_range.mp (Finset.mem_filter.mp hz₂).1; omega)
        have h1' : pickW z₁ = Classical.choose (Finset.mem_filter.mp hz₁).2 := by simp [pickW, hz₁]
        have h2' : pickW z₂ = Classical.choose (Finset.mem_filter.mp hz₂).2 := by simp [pickW, hz₂]
        omega
      · rfl
      · have hord := epoch_order_c (c := c) (n := n) (t_s := t_s) (L₀ := L₀) (ξ := ξ) (cs := cs)
          hgt (by have := Finset.mem_range.mp (Finset.mem_filter.mp hz₁).1; omega)
        omega
    have hW_card : Z_w.card = (Z_w.image pickW).card := (Finset.card_image_of_injOn hpickW_inj).symm
    have hW_le : (Z_w.image pickW).card ≤ whiteCountC c n t_s L₀ ξ cs :=
      whiteCountC_idx_ge cs _ fun i hi => by
        rcases Finset.mem_image.mp hi with ⟨z, hz, rfl⟩
        have hsp := Classical.choose_spec (Finset.mem_filter.mp hz).2
        have hebb := epochEndStepC_bounds (c := c) (n := n) (t_s := t_s) (L₀ := L₀) (ξ := ξ) (cs := cs)
          (by have := Finset.mem_range.mp (Finset.mem_filter.mp hz).1; omega : z < epochCountC c n t_s L₀ ξ cs)
        simp only [pickW, hz, ↓reduceDIte]
        have hlt_e : Classical.choose (Finset.mem_filter.mp hz).2 <
            epochEndStepC c n t_s L₀ ξ cs z := hsp.2.1
        have he_le : epochEndStepC c n t_s L₀ ξ cs z ≤ cs.length := hebb.2.1
        exact ⟨lt_of_lt_of_le hlt_e he_le, hsp.2.2⟩
    let pickT : ℕ → ℕ := fun z => epochEndStepC c n t_s L₀ ξ cs z - 1
    have hpickT_inj : ∀ z₁ ∈ Z_t, ∀ z₂ ∈ Z_t, pickT z₁ = pickT z₂ → z₁ = z₂ := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hz₁' := Finset.mem_range.mp (Finset.mem_sdiff.mp hz₁).1
      have hz₂' := Finset.mem_range.mp (Finset.mem_sdiff.mp hz₂).1
      have hb1 := epochEndStepC_bounds (by omega : z₁ < ec)
      have hb2 := epochEndStepC_bounds (by omega : z₂ < ec)
      rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
      · have hord := epoch_order_c hlt (by omega : z₂ < ec)
        have h1 := hb1.1; have h2 := hb2.1; dsimp [pickT] at heq; omega
      · rfl
      · have hord := epoch_order_c hgt (by omega : z₁ < ec)
        have h1 := hb1.1; have h2 := hb2.1; dsimp [pickT] at heq; omega
    have hT_card : Z_t.card = (Z_t.image pickT).card := (Finset.card_image_of_injOn hpickT_inj).symm
    have hT_le : (Z_t.image pickT).card ≤ triangleExitCountC c n t_s L₀ ξ cs :=
      triangleExitCountC_idx_ge cs _ fun i hi => by
        rcases Finset.mem_image.mp hi with ⟨z, hz, rfl⟩
        have hz_sd := Finset.mem_sdiff.mp hz
        rcases h_choice z (Finset.mem_range.mp hz_sd.1) with hex | htri
        · exact absurd (Finset.mem_filter.mpr ⟨hz_sd.1, hex⟩) hz_sd.2
        · exact htri
    omega

theorem epoch_interval_covering_c {c : ℤ} {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    (htm : t_s + 2 * cs.length + 15 ≤ n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ cs.length) :
    b - a ≤ whiteCountC c n t_s L₀ ξ cs +
      ∑ z ∈ (Finset.range (epochCountC c n t_s L₀ ξ cs)).filter
          (fun z => a < epochEndStepC c n t_s L₀ ξ cs z ∧ epochStartStepC c n t_s L₀ ξ cs z < b),
        (epochEndStepC c n t_s L₀ ξ cs z - epochStartStepC c n t_s L₀ ξ cs z) := by
  let I := Finset.Ico a b
  let Iw := I.filter fun i => isWhiteC c n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ
  let Ie := I \ Iw
  let Z := (Finset.range (epochCountC c n t_s L₀ ξ cs)).filter
    fun z => a < epochEndStepC c n t_s L₀ ξ cs z ∧ epochStartStepC c n t_s L₀ ξ cs z < b
  have hI_card : b - a = Iw.card + Ie.card := by
    have hc := Finset.card_sdiff_add_card_eq_card (s := Iw) (t := I) (Finset.filter_subset _ I)
    dsimp only [Ie, Iw] at hc ⊢; rw [Nat.card_Ico] at hc; omega
  have hIw_le : Iw.card ≤ whiteCountC c n t_s L₀ ξ cs :=
    whiteCountC_idx_ge cs Iw fun i hi => by
      rcases Finset.mem_filter.mp hi with ⟨hiI, hiw⟩
      exact ⟨by have := Finset.mem_Ico.mp hiI; omega, hiw⟩
  have hie_sub : Ie ⊆ Z.biUnion (fun z => Finset.Ico (epochStartStepC c n t_s L₀ ξ cs z)
      (epochEndStepC c n t_s L₀ ξ cs z)) := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiI, hinw⟩
    have hib := Finset.mem_Ico.mp hiI
    have hblk : isBlackC c n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ :=
      (isBlackC_or_isWhiteC c (by omega) (Nat.sub_le _ _) ξ).resolve_right
        fun hw => hinw (Finset.mem_filter.mpr ⟨hiI, hw⟩)
    set st := runEpochTrkC c n t_s L₀ ξ (cs.take i)
    have hsteps : st.steps = i := (runEpochTrkC_steps c n t_s L₀ ξ _).trans (List.length_take_of_le (by omega))
    have hcurL : st.curL = L₀ + 2 + (cs.take i).sum := runEpochTrkC_curL c n t_s L₀ ξ _
    by_cases hclr : trkClear st = true
    · have his : isEpochStartAtC c n t_s L₀ ξ st.epCount (cs.take i) = true := by
        unfold isEpochStartAtC; simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hclr, by rw [hsteps, hcurL]; exact hblk⟩, rfl⟩
      rcases epochStartStepC_eq_of_isStart (by omega) his with ⟨hz_ec, hsz_eq⟩
      have heb := epochEndStepC_bounds hz_ec
      exact Finset.mem_biUnion.mpr ⟨st.epCount, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hz_ec, by omega, by omega⟩, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    · have hclr_f : trkClear st = false := Bool.eq_false_iff.mpr hclr
      rcases runEpochTrkC_not_clear_spec i (by omega) hclr_f with ⟨_, hz_ec, hact, hwall, hs_lt, hi_le⟩
      set z := st.epCount - 1
      by_cases hi_eq_e : i = epochEndStepC c n t_s L₀ ξ cs z
      · have hw_lt := (epochEndStepC_bounds hz_ec).2.2.2 (by omega)
        rw [← hi_eq_e] at hw_lt
        dsimp [trkClear] at hclr_f; rw [hact, hwall, hcurL] at hclr_f; simp [hw_lt] at hclr_f
      · exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hz_ec, by omega, by omega⟩, Finset.mem_Ico.mpr ⟨hs_lt.le, by omega⟩⟩
  have hIe_le : Ie.card ≤ ∑ z ∈ Z, (epochEndStepC c n t_s L₀ ξ cs z - epochStartStepC c n t_s L₀ ξ cs z) :=
    (Finset.card_le_card hie_sub).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => by rw [Nat.card_Ico]))
  dsimp only [Z] at hIe_le; omega

end
end PostTaoBridge.OddCSection7EpochTrackerBase

/- APAF Bioinformatics | OddCSection7EpochTrackerBase.lean | Approved | 2026-12-26 -/
