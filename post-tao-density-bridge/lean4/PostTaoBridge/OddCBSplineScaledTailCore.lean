/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCBSplineScaledChernoffAndCoverBase

/-!
# `A`-Scaled B-Spline Chernoff, Fine-Tuple, Bad-Trajectory, & `none`-Tail Bounds

Modular split of the `O_A((log x)^(-A))` tail bounds from `OddCBSplineScaledChernoffAndCoverBase`:
`tupleBad_A_le`, `fineTupleTail_sum_le_A` (`O_A((log x)^(-2A-24))`, dominating `2 ^ tD_jump_A`),
`bsplineShell_bad_traj_le_A`, and `passDistC_bspline_none_le_A`. Zero `MeasureTheory` tokens,
zero `maxHeartbeats`, zero `sorry`, zero `native_decide`.
Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCBSplineScaledTailCore

open scoped BigOperators
open Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCFirstPassageShellBadTailCore
open PostTaoBridge.OddCFirstPassageNoneTailCore
open PostTaoBridge.OddCFirstPassageCoarseCouplingCore
open PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore
open PostTaoBridge.OddCUnconditionalOneStepRecursionCore
open PostTaoBridge.OddCBSplineScaledChernoffAndCoverBase

noncomputable section

private lemma exp_dev_A_sharp {A L t : ℕ} (hL32 : 2 ^ 32 ≤ L) (ht_lo : 1 ≤ t) (ht_hi : t ≤ tM_max L) :
    2 * Real.exp (-(min ((tDelta_S_A A L : ℝ) ^ 2 / (32 * (t : ℝ))) ((tDelta_S_A A L : ℝ) / 8))) ≤
      2 * (1 / 2 : ℝ) ^ ((2 * A + 26) * tt_log L) := by
  have h34 := tt_log_ge_34 hL32; have hsq := half_L_le_sq_tq_sqrt hL32
  have hM_le : 33 * tM_max L ≤ 10 * L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
  have hb1 : (((2 * A + 26) * tt_log L : ℕ) : ℝ) ≤ (tDelta_S_A A L : ℝ) ^ 2 / (32 * (t : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; dsimp [tDelta_S_A]; push_cast
    have ht_nat : 33 * t ≤ 10 * L := by omega
    have ht_r : (t : ℝ) ≤ (10 / 33 : ℝ) * (L : ℝ) := by
      have h33 : (33 : ℝ) * (t : ℝ) ≤ 10 * (L : ℝ) := by exact_mod_cast ht_nat
      linarith
    have hsq_r : (L : ℝ) ≤ 2 * (tq_sqrt L : ℝ) ^ 2 := by exact_mod_cast hsq
    have h34_r : (34 : ℝ) ≤ (tt_log L : ℝ) := by exact_mod_cast h34
    have hq : (320 / 33 : ℝ) * (2 * (A : ℝ) + 26) ≤ 17 * ((A : ℝ) + 10) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) A]
    have hlt : 17 * (L : ℝ) * (tt_log L : ℝ) ≤ (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ^ 2 := by
      have h1 : 34 * (L : ℝ) ≤ 2 * (tt_log L : ℝ) * (tq_sqrt L : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc (2 * (A : ℝ) + 26) * (tt_log L : ℝ) * (32 * (t : ℝ))
        ≤ (2 * (A : ℝ) + 26) * (tt_log L : ℝ) * ((320 / 33 : ℝ) * (L : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((320 / 33 : ℝ) * (2 * (A : ℝ) + 26)) * ((L : ℝ) * (tt_log L : ℝ)) := by ring
      _ ≤ (17 * ((A : ℝ) + 10) ^ 2) * ((L : ℝ) * (tt_log L : ℝ)) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = ((A : ℝ) + 10) ^ 2 * (17 * (L : ℝ) * (tt_log L : ℝ)) := by ring
      _ ≤ ((A : ℝ) + 10) ^ 2 * ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hlt (sq_nonneg _)
      _ = _ := by ring
  have hb2 : (((2 * A + 26) * tt_log L : ℕ) : ℝ) ≤ (tDelta_S_A A L : ℝ) / 8 := by
    have hsq_n : 2 ^ 16 ≤ tq_sqrt L := by dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
    have hsq_r : (65536 : ℝ) ≤ (tq_sqrt L : ℝ) := by exact_mod_cast hsq_n
    dsimp [tDelta_S_A]; push_cast
    have h2 : 2 * (A : ℝ) + 26 ≤ ((A : ℝ) + 10) * (tq_sqrt L : ℝ) / 8 := by nlinarith [Nat.cast_nonneg (α := ℝ) A]
    nlinarith [show (0 : ℝ) ≤ (tt_log L : ℝ) by positivity]
  exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (neg_le_neg (le_min hb1 hb2))).trans (exp_neg_nat_le_half_pow _)) (by norm_num)

lemma ind01_bd (P : Prop) [Decidable P] : 0 ≤ (if P then (1 : ℝ) else 0) ∧ (if P then (1 : ℝ) else 0) ≤ 1 :=
  ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩

lemma tupleBad_A_le {A L m : ℕ} (hL32 : 2 ^ 32 ≤ L) (hm_lo : 1 ≤ m) (hm_hi : m ≤ tM_max L)
    (Pred : List ℕ → Prop) [DecidablePred Pred]
    (himp : ∀ l : List ℕ, l.length = m → (∀ a ∈ l, 1 ≤ a) → PrefixGood (tD0_A A L) l →
      2 * m ≤ l.sum + tDelta_S_A A L → l.sum ≤ 2 * m + tDelta_S_A A L → Pred l) :
    geomRealTupleExpect m (fun l => if ¬ Pred l then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L) := by
  classical
  have hM_le : tM_max L ≤ L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
  let fp : List ℕ → ℝ := fun l => if ¬ PrefixGood (tD0_A A L) l then (1 : ℝ) else 0
  let fd : List ℕ → ℝ := fun l => if 2 * m + tDelta_S_A A L ≤ l.sum ∨ l.sum + tDelta_S_A A L ≤ 2 * m then (1 : ℝ) else 0
  have hmono : geomRealTupleExpect m (fun l => if ¬ Pred l then (1 : ℝ) else 0) ≤ geomRealTupleExpect m fp + geomRealTupleExpect m fd := by
    rw [← geomRealTupleExpect_add_of_bd m 1 (by norm_num) fp fd (fun l _ _ => ind01_bd _) (fun l _ _ => ind01_bd _)]
    exact geomRealTupleExpect_mono_of_bd m 2 (by norm_num) _ (fun l => fp l + fd l)
      (fun l _ _ => ⟨(ind01_bd _).1, (ind01_bd _).2.trans (by norm_num)⟩)
      (fun l _ _ => ⟨add_nonneg (ind01_bd _).1 (ind01_bd _).1, by linarith [(ind01_bd (¬ PrefixGood (tD0_A A L) l)).2, (ind01_bd (2 * m + tDelta_S_A A L ≤ l.sum ∨ l.sum + tDelta_S_A A L ≤ 2 * m)).2]⟩)
      (fun l hl hp => by
        by_cases hg : Pred l
        · simp only [hg, not_true_eq_false, ↓reduceIte]; exact add_nonneg (ind01_bd _).1 (ind01_bd _).1
        · by_cases hpg : PrefixGood (tD0_A A L) l
          · have hd : 2 * m + tDelta_S_A A L ≤ l.sum ∨ l.sum + tDelta_S_A A L ≤ 2 * m := by by_contra h; push Not at h; exact hg (himp l hl hp hpg (by omega) (by omega))
            dsimp [fp, fd]; simp [hg, hpg, hd]
          · dsimp [fp, fd]; simp [hg, hpg]; split_ifs <;> norm_num)
  have h34 : (3 / 4 : ℝ) ^ tD0_A A L ≤ (1 / 2 : ℝ) ^ (2 * ((2 * A + 26) * tt_log L)) := by
    have h52 : (3 / 4 : ℝ) ^ 5 ≤ (1 / 2 : ℝ) ^ 2 := by norm_num
    calc (3 / 4 : ℝ) ^ tD0_A A L = ((3 / 4 : ℝ) ^ 5) ^ ((2 * A + 26) * tt_log L) := by
            rw [← pow_mul]; congr 1; dsimp [tD0_A]; ring
      _ ≤ ((1 / 2 : ℝ) ^ 2) ^ ((2 * A + 26) * tt_log L) := pow_le_pow_left₀ (by positivity) h52 _
      _ = (1 / 2 : ℝ) ^ (2 * ((2 * A + 26) * tt_log L)) := by rw [← pow_mul]
  have hL_tt : ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 :=
    (mul_le_mul_of_nonneg_left (half_pow_tt_log_le L) (by positivity)).trans (by field_simp [show (L : ℝ) + 2 ≠ 0 by positivity]; norm_num)
  have hpref : geomRealTupleExpect m fp ≤ (1 / 2 : ℝ) ^ ((2 * A + 26) * tt_log L) := by
    have h1 := geomRealTupleExpect_prefixBad_union m (tD0_A A L)
    have hcong : geomRealTupleExpect m fp = geomRealTupleExpect m (fun l => if ¬ PrefixGood (tD0_A A L) l then (1 : ℝ) else 0) :=
      geomRealTupleExpect_congr_len m fp _ fun l _ _ => by dsimp [fp]
    have h2 : geomRealTupleExpect m fp ≤ (m : ℝ) * (3 / 4 : ℝ) ^ tD0_A A L := hcong.le.trans h1
    have hexp_le : tt_log L + (2 * A + 26) * tt_log L ≤ 2 * ((2 * A + 26) * tt_log L) := by
      have : 1 ≤ 2 * A + 26 := by omega
      calc tt_log L + (2 * A + 26) * tt_log L = (1 + (2 * A + 26)) * tt_log L := by ring
        _ ≤ (2 * (2 * A + 26)) * tt_log L := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((2 * A + 26) * tt_log L) := by ring
    have hp : (1 / 2 : ℝ) ^ (2 * ((2 * A + 26) * tt_log L)) ≤ (1 / 2 : ℝ) ^ (tt_log L + (2 * A + 26) * tt_log L) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_le
    have hmL : (m : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (by omega : m ≤ L + 2)
    calc geomRealTupleExpect m fp ≤ (m : ℝ) * (3 / 4 : ℝ) ^ tD0_A A L := h2
      _ ≤ ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (tt_log L + (2 * A + 26) * tt_log L) :=
          mul_le_mul hmL (h34.trans hp) (by positivity) (by positivity)
      _ = (((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L) * (1 / 2 : ℝ) ^ ((2 * A + 26) * tt_log L) := by rw [pow_add]; ring
      _ ≤ 1 * (1 / 2 : ℝ) ^ ((2 * A + 26) * tt_log L) := mul_le_mul_of_nonneg_right hL_tt (by positivity)
      _ = _ := one_mul _
  have hd := (geomRealTupleExpect_dev_two_mul_le m (tDelta_S_A A L) hm_lo).trans (exp_dev_A_sharp hL32 hm_lo hm_hi)
  have h3 : 3 * (1 / 2 : ℝ) ^ (2 * tt_log L) ≤ 1 := by
    have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by have := tt_log_ge_34 hL32; omega : 2 ≤ 2 * tt_log L)
    norm_num at hp; linarith
  have hsum : geomRealTupleExpect m (fun l => if ¬ Pred l then (1 : ℝ) else 0) ≤ 3 * (1 / 2 : ℝ) ^ ((2 * A + 26) * tt_log L) := by linarith
  exact hsum.trans (by rw [show (2 * A + 26) * tt_log L = 2 * tt_log L + (2 * A + 24) * tt_log L by ring, pow_add, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq (one_mul _))

open Classical in
/-- **`A`-scaled `fineTupleTail_sum_le_A` (`O_A((log x)^(-2A - 24))`, dominates `2 ^ tD_jump_A`).** -/
theorem fineTupleTail_sum_le_A {A L m' : ℕ} (hL : L0_A A ≤ L) (hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max L) :
    have := neZero_three_pow m'
    (∀ w : ZMod (3 ^ m'), 0 ≤ syracIterDist m' m' w -
      ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter (fun l₂ => FineTupleGoodA A L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w), (1 / 2 : ℝ) ^ l₂.sum) ∧
    (∑ w : ZMod (3 ^ m'), (syracIterDist m' m' w -
      ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter (fun l₂ => FineTupleGoodA A L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w), (1 / 2 : ℝ) ^ l₂.sum)) ≤
      2 * (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L) := by
  classical
  have hpar := A_scale_param_facts hL; have hL32 := hpar.1; have : NeZero (3 ^ m') := neZero_three_pow m'; set K := tK_sum L
  let S_fg := (boundedLists m' K).filter (fun l₂ => FineTupleGoodA A L m' l₂)
  have hsum_K : ∀ l : List ℕ, l.sum ≤ 2 * m' + tDelta_S_A A L → l.sum ≤ K := fun l hls => by
    have h1 := hpar.2.1; have h2 := Nat.lt_div_mul_add (by norm_num : 0 < 33) (a := L)
    have hm' : m' ≤ 10 * (L / 33) := hm_hi
    have hK_eq : K = 30 * (L / 33) := by dsimp [K, tK_sum, tM_max]; ring
    omega
  have hnn : ∀ w : ZMod (3 ^ m'), 0 ≤ syracIterDist m' m' w -
      ∑ l₂ ∈ (boundedLists m' K).filter (fun l₂ => FineTupleGoodA A L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w), (1 / 2 : ℝ) ^ l₂.sum := fun w => by
    have h1 : ∑ l₂ ∈ (boundedLists m' K).filter (fun l₂ => FineTupleGoodA A L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w), (1 / 2 : ℝ) ^ l₂.sum ≤
        ∑ l₂ ∈ boundedLists m' K, (1 / 2 : ℝ) ^ l₂.sum * (if syracIterOffset (halfMod3Pow m') l₂ = w then (1 : ℝ) else 0) := by
      rw [Finset.sum_filter]; exact Finset.sum_le_sum fun _ _ => by split_ifs <;> simp_all
    have h2 := sum_boundedLists_le_geomRealTupleExpect m' K (fun l => if syracIterOffset (halfMod3Pow m') l = w then 1 else 0) (fun _ _ _ => ind01_bd _)
    change _ ≤ syracIterDist m' m' w at h2; linarith
  refine ⟨hnn, ?_⟩
  have hpart : (∑ w : ZMod (3 ^ m'), ∑ l₂ ∈ (boundedLists m' K).filter (fun l₂ => FineTupleGoodA A L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w), (1 / 2 : ℝ) ^ l₂.sum) =
      ∑ l₂ ∈ S_fg, (1 / 2 : ℝ) ^ l₂.sum := by
    have hrew : ∀ w : ZMod (3 ^ m'), ∑ l₂ ∈ (boundedLists m' K).filter (fun l₂ => FineTupleGoodA A L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w), (1 / 2 : ℝ) ^ l₂.sum =
        ∑ l₂ ∈ S_fg, if syracIterOffset (halfMod3Pow m') l₂ = w then (1 / 2 : ℝ) ^ l₂.sum else 0 := fun w => by
      rw [Finset.sum_filter, show S_fg = _ from rfl, Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp_all
    simp_rw [hrew]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_ite_eq Finset.univ]; simp
  rw [Finset.sum_sub_distrib, syracIterDist_sum_eq_one m' m', hpart]
  have hsum1 : geomRealTupleExpect m' (fun l => if FineTupleGoodA A L m' l then (1 : ℝ) else 0) +
      geomRealTupleExpect m' (fun l => if ¬ FineTupleGoodA A L m' l then (1 : ℝ) else 0) = 1 := by
    rw [← geomRealTupleExpect_add_of_bd m' 1 (by norm_num) _ _ (fun _ _ _ => ind01_bd _) (fun _ _ _ => ind01_bd _),
      show (fun l => (if FineTupleGoodA A L m' l then (1 : ℝ) else 0) + (if ¬ FineTupleGoodA A L m' l then (1 : ℝ) else 0)) = fun _ => 1 from
        funext fun l => by by_cases h : FineTupleGoodA A L m' l <;> simp [h], geomRealTupleExpect_const_one]
  have habs := abs_geomRealTupleExpect_sub_boundedLists m' K (fun l => if FineTupleGoodA A L m' l then 1 else 0) (fun _ _ _ => ind01_bd _)
  rw [show ∑ l ∈ boundedLists m' K, (1 / 2 : ℝ) ^ l.sum * (if FineTupleGoodA A L m' l then 1 else 0) = ∑ l ∈ S_fg, (1 / 2 : ℝ) ^ l.sum by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring] at habs
  have hbad := tupleBad_A_le hL32 hm_lo hm_hi (FineTupleGoodA A L m') (fun l hl hp hpg h1 h2 => ⟨hl, hp, hsum_K l h2, hpg, h1, h2⟩)
  have hK_ge : (2 * A + 25) * tt_log L ≤ K := by
    have h1 : 1000000 * ((A + 20) * tt_log L) ≤ L := hpar.2.2.2.1
    have h2 := Nat.lt_div_mul_add (by norm_num : 0 < 33) (a := L)
    have hK_eq : K = 30 * (L / 33) := by dsimp [K, tK_sum, tM_max]; ring
    have h3 : (2 * A + 25) * tt_log L ≤ 2 * ((A + 20) * tt_log L) := by
      have : 2 * A + 25 ≤ 2 * (A + 20) := by omega
      exact (Nat.mul_le_mul_right _ this).trans_eq (by ring)
    omega
  have hm_tail : (m' : ℝ) * (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L) := by
    have hm_L : (m' : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by dsimp [tM_max] at hm_hi; omega : m' ≤ L)
    exact (mul_le_mul hm_L (pow_le_pow_of_le_one (by norm_num) (by norm_num) hK_ge) (by positivity) (Nat.cast_nonneg _)).trans
      (by rw [show (2 * A + 25) * tt_log L = tt_log L + (2 * A + 24) * tt_log L by ring, pow_add, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right (L_mul_half_pow_tt_log_le_one L) (by positivity)).trans_eq (one_mul _))
  linarith [(abs_le.mp habs).2]

private lemma geom_take_eq_A (v r : ℕ) (G : List ℕ → ℝ) : geomRealTupleExpect (v + r) (fun l => G (l.take v)) = geomRealTupleExpect v G := by
  induction v generalizing r G with
  | zero => simp only [Nat.zero_add, List.take_zero, geomRealTupleExpect]; rw [show (fun _ : List ℕ => G []) = fun _ => G [] * 1 by funext _; ring, geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]
  | succ v ih => rw [Nat.succ_add]; simp only [geomRealTupleExpect, geomRealExpect]; congr 1; funext k; congr 1; exact ih r (fun l => G ((k + 1) :: l))

private lemma geom_drop_eq_A (u v : ℕ) (G : List ℕ → ℝ) : geomRealTupleExpect (u + v) (fun l => G (l.drop u)) = geomRealTupleExpect v G := by
  induction u with
  | zero => simp
  | succ u ih => rw [Nat.succ_add]; change geomRealExpect (fun _ => geomRealTupleExpect (u + v) (fun l => G (l.drop u))) = _; rw [geomRealExpect_const, ih]

private lemma geom_maxJump_A (m D : ℕ) :
    letI : DecidablePred (MaxJumpGood D) := Classical.decPred _
    geomRealTupleExpect m (fun l => if ¬ MaxJumpGood D l then (1 : ℝ) else 0) ≤ (m : ℝ) * (1 / 2 : ℝ) ^ D := by
  classical
  let ind : ℕ → List ℕ → ℝ := fun i l => if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0
  have hmono := geomRealTupleExpect_mono_of_bd m (m : ℝ) (Nat.cast_nonneg m)
    (fun l => if ¬ MaxJumpGood D l then (1 : ℝ) else 0) (fun l => ∑ i ∈ Finset.range m, ind i l)
    (fun l hl _ => by
      by_cases hm0 : m = 0
      · subst hm0; rw [List.eq_nil_of_length_eq_zero hl]; simp [show MaxJumpGood D [] from fun _ h => by simp at h]
      · have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
        by_cases hg : MaxJumpGood D l <;> [simp [hg, Nat.cast_nonneg]; simp [hg, h1m]])
    (fun l _ _ => ⟨Finset.sum_nonneg fun i _ => (ind01_bd (D + 1 ≤ l.getD i 0)).1, (Finset.sum_le_sum fun i _ => (ind01_bd (D + 1 ≤ l.getD i 0)).2).trans (by simp)⟩)
    (fun l hl _ => by
      by_cases hg : MaxJumpGood D l
      · simp only [hg, not_true_eq_false, ↓reduceIte]; exact Finset.sum_nonneg fun i _ => (ind01_bd (D + 1 ≤ l.getD i 0)).1
      · simp only [hg, not_false_eq_true, ↓reduceIte]; dsimp [MaxJumpGood] at hg; push Not at hg; obtain ⟨a, hm, hgt⟩ := hg; obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
        have h1 : (1 : ℝ) ≤ ind (i : ℕ) l := by
          dsimp [ind]; rw [List.getD_eq_getElem?_getD]; simp [i.isLt]
          rw [ite_eq_left (by simpa [List.get_eq_getElem] using hgt : D < l[(i : ℕ)])]
        exact h1.trans (Finset.single_le_sum (fun j _ => (ind01_bd (D + 1 ≤ l.getD j 0)).1) (Finset.mem_range.mpr (by rw [← hl]; exact i.isLt))))
  rw [geomRealTupleExpect_finset_sum_of_bd (Finset.range m) m 1 (by norm_num) ind (fun i _ l _ _ => ind01_bd _)] at hmono
  refine hmono.trans ((Finset.sum_le_sum (g := fun _ => (1 / 2 : ℝ) ^ D) fun i hi => ?_).trans_eq (by simp))
  have him := Finset.mem_range.mp hi
  have hc : geomRealTupleExpect m (ind i) = geomRealTupleExpect m (fun l => if D + 1 ≤ ((l.drop i).take 1).headD 0 then (1 : ℝ) else 0) :=
    geomRealTupleExpect_congr_len _ _ _ fun l hl _ => by
      cases hd : l.drop i with
      | nil =>
        have hlen : (l.drop i).length = 0 := by rw [hd]; simp
        rw [List.length_drop] at hlen; omega
      | cons a t =>
        have hg := List.getElem?_drop (xs := l) (i := i) (j := 0); rw [hd] at hg; simp only [add_zero, List.getElem?_cons_zero] at hg
        dsimp [ind]; simp [List.getD_eq_getElem?_getD, ← hg]
  rw [hc, show m = i + (1 + (m - i - 1)) by omega,
    geom_drop_eq_A i (1 + (m - i - 1)) (fun u => if D + 1 ≤ (u.take 1).headD 0 then (1 : ℝ) else 0),
    geom_take_eq_A 1 (m - i - 1) (fun u => if D + 1 ≤ u.headD 0 then (1 : ℝ) else 0)]
  simp only [geomRealTupleExpect, List.headD_cons]
  have ht := (geomRealExpect_tail_ge (D + 1) (by omega)).le
  simpa [Nat.add_sub_cancel, one_div, inv_pow] using ht

lemma x_ge_four_and_Y200 {c A : ℕ} {x Y : ℝ} (hx : X0_stab_cA c A ≤ x) (hY_lo : x ^ α_stab ≤ Y) :
    4 ≤ x ∧ x ≤ Y ∧ (2 : ℝ) ^ (200 : ℝ) ≤ Y := by
  have hx200 : (2 : ℝ) ^ (200 : ℝ) ≤ x := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (200 : ℝ) ≤ (2 : ℝ) ^ 33)).trans
    (((X₀_stab_le_X₀_stab_c c).trans (X0_stab_c_le_X0_stab_cA c A)).trans hx)
  have hx4 : 4 ≤ x := ((by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))).trans hx200
  have hxy : x ≤ Y := ((Real.rpow_one x).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab]))).trans hY_lo
  exact ⟨hx4, hxy, hx200.trans hxy⟩

private lemma bspline_tail_transfer {k c A : ℕ} (hc_odd : c % 2 = 1) (hk : 1 ≤ k) {x Y : ℝ}
    (hx : X0_stab_cA c A ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) (hkY : (k : ℝ) ≤ Y / 1000)
    (Bad : List ℕ → Prop) [DecidablePred Bad]
    (hexp : geomRealTupleExpect (tM_max (Nat.log 2 ⌊x⌋₊)) (fun l => if Bad l then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ ((A + 2) * tt_log (Nat.log 2 ⌊x⌋₊))) :
    (∑ n ∈ (oddShell Y α_stab).filter (fun n => Bad (syrHalvingTupleC c (tM_max (Nat.log 2 ⌊x⌋₊)) n)), bsplineShellPMF k Y α_stab n) ≤
      32 * (Real.log x) ^ (-(A : ℝ)) := by
  classical
  set B := ⌊x⌋₊; set L := Nat.log 2 B; set M := tM_max L
  obtain ⟨hx4, hxy, hY200⟩ := x_ge_four_and_Y200 hx hY_lo
  have hx0 : X₀_stab ≤ x := ((X₀_stab_le_X₀_stab_c c).trans (X0_stab_c_le_X0_stab_cA c A)).trans hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi; obtain ⟨hL_A, _⟩ := L_ge_L0_A_of_x hx
  have hpar := A_scale_param_facts hL_A; have hL32 : 2 ^ 32 ≤ L := hpar.1
  have hsh := oddShellWeight_shell_ge hx0 hY_lo hY_hi
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hf.2.2.1 (by omega)
  have hw_ge1 : 1 ≤ oddShellWeight Y α_stab := by
    have hLr : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL32
    have hsh1 : (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab := hsh.1
    linarith
  have hM_le : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
  have hM27 : (M : ℝ) * (27 / 32 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ ((A + 2) * tt_log L) :=
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast hM_le) (by positivity)).trans hpar.2.2.2.2).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
  have htail_a : (2 : ℝ) ^ (3 * M + 1) / (⌈Y⌉₊ : ℝ) ≤ (1 / 2 : ℝ) ^ ((A + 2) * tt_log L) := by
    have hB_ne : B ≠ 0 := by
      intro h0; have hL0 : L = 0 := by dsimp [L]; rw [h0, Nat.log_zero_right]
      have : 2 ^ 32 ≤ 0 := hL32.trans_eq hL0; norm_num at this
    have h2L : (2 : ℝ) ^ L ≤ (⌈Y⌉₊ : ℝ) := (by exact_mod_cast Nat.pow_log_le_self 2 hB_ne : (2 : ℝ) ^ L ≤ B).trans ((Nat.floor_le (by linarith)).trans (hxy.trans (Nat.le_ceil Y)))
    have hexp_le : 3 * M + 1 + (A + 2) * tt_log L ≤ L := by
      have h1 : 1000000 * ((A + 20) * tt_log L) ≤ L := hpar.2.2.2.1
      have h2 : 33 * M ≤ 10 * L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
      have h3 : (A + 2) * tt_log L ≤ (A + 20) * tt_log L := Nat.mul_le_mul_right _ (by omega)
      have h4 : 1 ≤ tt_log L := by have := tt_log_ge_34 hL32; omega
      have h5 : 1000 * (A + 2) * tt_log L ≤ L := by linarith
      omega
    rw [one_div, inv_pow, ← one_div, div_le_div_iff₀ (by linarith [Nat.le_ceil Y]) (by positivity), one_mul]
    have hpow2 : (2 : ℝ) ^ (3 * M + 1) * (2 : ℝ) ^ ((A + 2) * tt_log L) ≤ (2 : ℝ) ^ L := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hexp_le
    exact hpow2.trans h2L
  have ha1 : 1 ≤ ⌈Y⌉₊ := by exact_mod_cast (by linarith [Nat.le_ceil Y] : (1 : ℝ) ≤ (⌈Y⌉₊ : ℝ))
  have hb_ge : ⌈Y⌉₊ ≤ ⌈Y ^ α_stab⌉₊ := by have := hf.2.2.2.1; omega
  have hbw := oddShell_bad_tuple_weight_le_odd_c hc_odd ha1 hb_ge (le_refl M) Bad
  have hodd_le : (∑ n ∈ (oddShell Y α_stab).filter (fun n => Bad (syrHalvingTupleC c M n)), oddShellPMF Y α_stab n) ≤ 8 * (Real.log x) ^ (-(A : ℝ)) := by
    rw [show ∑ n ∈ (oddShell Y α_stab).filter (fun n => Bad (syrHalvingTupleC c M n)), oddShellPMF Y α_stab n =
        (∑ n ∈ (Finset.Ico ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊).filter (fun n => n % 2 = 1 ∧ Bad (syrHalvingTupleC c M n)), (n : ℝ)⁻¹) / oddShellWeight Y α_stab by
      rw [Finset.sum_div]; exact Finset.sum_congr (by ext n; simp [oddShell, and_assoc]) fun n hn => by
        have hm : n ∈ oddShell Y α_stab := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.1⟩
        unfold oddShellPMF; simp [hm]]
    rw [div_le_iff₀ hw_pos]
    have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) :=
      mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr ha1)).mpr (by exact_mod_cast hb_ge)))
    have hM1 : (M : ℝ) * (27 / 32 : ℝ) ^ M ≤ 1 := hM27.trans (pow_le_one₀ (by norm_num) (by norm_num))
    have hP : (1 / 2 : ℝ) ^ ((A + 2) * tt_log L) ≤ (Real.log x) ^ (-(A : ℝ)) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_right _ (by omega : A ≤ A + 2))).trans (half_pow_A_le_log_pow_neg hx)
    have hsh2 : (1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) ≤ 4 * oddShellWeight Y α_stab := by linarith [hsh.2]
    have ht1 : ((M : ℝ) * (27 / 32 : ℝ) ^ M + geomRealTupleExpect M (fun l => if Bad l then 1 else 0)) * ((1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ))) ≤
        (2 * (1 / 2 : ℝ) ^ ((A + 2) * tt_log L)) * (4 * oddShellWeight Y α_stab) :=
      mul_le_mul ((add_le_add hM27 hexp).trans_eq (by ring)) hsh2 hlog_nn (by positivity)
    have ht2 : (1 + (M : ℝ) * (27 / 32 : ℝ) ^ M) * ((2 : ℝ) ^ (3 * M + 1) / (⌈Y⌉₊ : ℝ)) ≤ 2 * (1 / 2 : ℝ) ^ ((A + 2) * tt_log L) :=
      mul_le_mul (by linarith) htail_a (by positivity) (by norm_num)
    have h10 := (hbw.trans (add_le_add ht1 ht2)).trans
      (by linarith [mul_le_mul_of_nonneg_left hw_ge1 (show 0 ≤ (1 / 2 : ℝ) ^ ((A + 2) * tt_log L) by positivity)] :
        2 * (1 / 2 : ℝ) ^ ((A + 2) * tt_log L) * (4 * oddShellWeight Y α_stab) + 2 * (1 / 2 : ℝ) ^ ((A + 2) * tt_log L) ≤
          10 * (1 / 2 : ℝ) ^ ((A + 2) * tt_log L) * oddShellWeight Y α_stab)
    have h2' : 10 * (1 / 2 : ℝ) ^ ((A + 2) * tt_log L) ≤ 8 * (Real.log x) ^ (-(A : ℝ)) := by
      have h16 : (1 / 2 : ℝ) ^ (2 * tt_log L) ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ (2 * tt_log L) ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := tt_log_ge_34 hL32; omega)
          _ = 1 / 2 := pow_one _
      rw [show (A + 2) * tt_log L = 2 * tt_log L + A * tt_log L by ring, pow_add, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (by linarith : 10 * (1 / 2 : ℝ) ^ (2 * tt_log L) ≤ 5) (by positivity)).trans
        (by have hnn : 0 ≤ (Real.log x) ^ (-(A : ℝ)) := Real.rpow_nonneg (Real.log_pos (by linarith)).le _
            linarith [half_pow_A_le_log_pow_neg hx])
    exact h10.trans (mul_le_mul_of_nonneg_right h2' hw_pos.le)
  exact (Finset.sum_le_sum fun n _ => bsplineShellPMF_le_four_oddShellPMF hk hY200 hkY n).trans (by rw [← Finset.mul_sum]; linarith)

/-- **`A`-scaled `bsplineShell_bad_traj_le_A` (`O_A((log x)^(-A))`).** -/
theorem bsplineShell_bad_traj_le_A {c A k : ℕ} (hc_odd : c % 2 = 1) (hk : 1 ≤ k) {x Y : ℝ}
    (hx : X0_stab_cA c A ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) (hkY : (k : ℝ) ≤ Y / 1000) :
    open Classical in
    (∑ n ∈ (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGoodA A (Nat.log 2 ⌊x⌋₊) (syrHalvingTupleC c (tM_max (Nat.log 2 ⌊x⌋₊)) n)),
        bsplineShellPMF k Y α_stab n) ≤ 32 * (Real.log x) ^ (-(A : ℝ)) := by
  classical
  set L := Nat.log 2 ⌊x⌋₊; set M := tM_max L; set k_c := tk_coarse L
  obtain ⟨hL_A, _⟩ := L_ge_L0_A_of_x hx; have hpar := A_scale_param_facts hL_A; have hL32 : 2 ^ 32 ≤ L := hpar.1
  refine bspline_tail_transfer hc_odd hk hx hY_lo hY_hi hkY (fun l => ¬ TrajTupleGoodA A L l) ?_
  have hM_lo : 1 ≤ M := by dsimp [M, tM_max]; omega
  have hM_le : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
  have hk_le : 2 * k_c ≤ M := by have := Nat.mul_div_le L 200; have := Nat.lt_div_mul_add (by norm_num : 0 < 33) (a := L); dsimp [M, tM_max, k_c, tk_coarse]; omega
  have hsum_K : ∀ l : List ℕ, l.sum ≤ 2 * M + tDelta_S_A A L → l.sum ≤ tK_sum L := fun l hls => by
    have h1 : 50 * tDelta_S_A A L ≤ L := hpar.2.1; have h2 := Nat.lt_div_mul_add (by norm_num : 0 < 33) (a := L)
    have hK_eq : tK_sum L = 30 * (L / 33) := by dsimp [tK_sum, tM_max]; ring
    have hM_eq : M = 10 * (L / 33) := rfl
    have h10 : tDelta_S_A A L ≤ 10 * (L / 33) := by omega
    rw [hM_eq] at hls; rw [hK_eq]; omega
  let S_e := Finset.Icc 1 (2 * k_c); let S_l := Finset.Icc (2 * k_c + 1) M
  let F_j : List ℕ → ℝ := fun l => if ¬ MaxJumpGood (tD_jump_A A L) l then 1 else 0
  let F_s : List ℕ → ℝ := fun l => if 2 * M + tDelta_S_A A L ≤ l.sum ∨ l.sum + tDelta_S_A A L ≤ 2 * M then 1 else 0
  let F_e : ℕ → List ℕ → ℝ := fun t l => if 2 * t + 2 * tDelta_1_A A L ≤ (l.take t).sum ∨ (l.take t).sum + 2 * tDelta_1_A A L ≤ 2 * t then 1 else 0
  let F_c : ℕ → List ℕ → ℝ := fun t l => if ¬ CoarseTupleGoodA A L ((l.drop (t - k_c)).take k_c).reverse then 1 else 0
  let F_f : ℕ → List ℕ → ℝ := fun t l => if ¬ FineTupleGoodA A L (t - k_c) (l.take (t - k_c)).reverse then 1 else 0
  have hce : (S_e.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by simp [S_e]; omega : S_e.card ≤ L)
  have hcl : (S_l.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by simp [S_l]; omega : S_l.card ≤ L)
  have hse_bd : ∀ l, 0 ≤ ∑ t ∈ S_e, F_e t l ∧ ∑ t ∈ S_e, F_e t l ≤ L := fun l => ⟨Finset.sum_nonneg fun t _ => (ind01_bd _).1, (Finset.sum_le_sum fun t _ => (ind01_bd _).2).trans (by simpa using hce)⟩
  have hsl_bd : ∀ l, 0 ≤ ∑ t ∈ S_l, (F_c t l + F_f t l) ∧ ∑ t ∈ S_l, (F_c t l + F_f t l) ≤ 2 * L := fun l =>
    ⟨Finset.sum_nonneg fun t _ => add_nonneg (ind01_bd _).1 (ind01_bd _).1,
      (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun t _ => by linarith [(ind01_bd (¬ CoarseTupleGoodA A L ((l.drop (t - k_c)).take k_c).reverse)).2, (ind01_bd (¬ FineTupleGoodA A L (t - k_c) (l.take (t - k_c)).reverse)).2]).trans (by simp; linarith)⟩
  have hmono := geomRealTupleExpect_mono_of_bd M ((L : ℝ) * 4 + 2) (by positivity)
    (fun l => if ¬ TrajTupleGoodA A L l then (1 : ℝ) else 0) (fun l => F_j l + F_s l + (∑ t ∈ S_e, F_e t l) + ∑ t ∈ S_l, (F_c t l + F_f t l))
    (fun _ _ _ => ⟨(ind01_bd _).1, (ind01_bd _).2.trans (by linarith)⟩)
    (fun l _ _ => ⟨by linarith [(ind01_bd (¬ MaxJumpGood (tD_jump_A A L) l)).1, (ind01_bd (2 * M + tDelta_S_A A L ≤ l.sum ∨ l.sum + tDelta_S_A A L ≤ 2 * M)).1, (hse_bd l).1, (hsl_bd l).1],
      by linarith [(ind01_bd (¬ MaxJumpGood (tD_jump_A A L) l)).2, (ind01_bd (2 * M + tDelta_S_A A L ≤ l.sum ∨ l.sum + tDelta_S_A A L ≤ 2 * M)).2, (hse_bd l).2, (hsl_bd l).2]⟩)
    (fun l _ _ => by
      by_cases hg : TrajTupleGoodA A L l; · rw [ite_eq_right (not_not.mpr hg)]; linarith [(ind01_bd (¬ MaxJumpGood (tD_jump_A A L) l)).1, (ind01_bd (2 * M + tDelta_S_A A L ≤ l.sum ∨ l.sum + tDelta_S_A A L ≤ 2 * M)).1, (hse_bd l).1, (hsl_bd l).1]
      · rw [ite_eq_left hg]
        by_cases hj : MaxJumpGood (tD_jump_A A L) l
        · by_cases hs : 2 * M ≤ l.sum + tDelta_S_A A L ∧ l.sum ≤ 2 * M + tDelta_S_A A L
          · by_cases he : ∀ t ∈ S_e, (l.take t).sum ≤ 2 * t + 2 * tDelta_1_A A L
            · have hl : ¬ ∀ t ∈ S_l, CoarseTupleGoodA A L ((l.drop (t - k_c)).take k_c).reverse ∧ FineTupleGoodA A L (t - k_c) (l.take (t - k_c)).reverse := fun h => hg ⟨hsum_K l hs.2, hj, hs, he, h⟩
              push Not at hl; obtain ⟨t, htm, htb⟩ := hl
              have h1 : 1 ≤ F_c t l + F_f t l := by
                dsimp [F_c, F_f]; by_cases hc : CoarseTupleGoodA A L ((l.drop (t - k_c)).take k_c).reverse
                · rw [ite_eq_right (not_not.mpr hc), ite_eq_left (htb hc)]; norm_num
                · rw [ite_eq_left hc]; linarith [(ind01_bd (¬ FineTupleGoodA A L (t - k_c) (l.take (t - k_c)).reverse)).1]
              linarith [Finset.single_le_sum (f := fun u => F_c u l + F_f u l) (fun u _ => add_nonneg (ind01_bd _).1 (ind01_bd _).1) htm, (ind01_bd (¬ MaxJumpGood (tD_jump_A A L) l)).1, (ind01_bd (2 * M + tDelta_S_A A L ≤ l.sum ∨ l.sum + tDelta_S_A A L ≤ 2 * M)).1, (hse_bd l).1]
            · push Not at he; obtain ⟨t, htm, htb⟩ := he
              have h1 : F_e t l = 1 := ite_eq_left (Or.inl (by omega))
              linarith [Finset.single_le_sum (f := fun u => F_e u l) (fun u _ => (ind01_bd _).1) htm, (ind01_bd (¬ MaxJumpGood (tD_jump_A A L) l)).1, (ind01_bd (2 * M + tDelta_S_A A L ≤ l.sum ∨ l.sum + tDelta_S_A A L ≤ 2 * M)).1, (hsl_bd l).1]
          · have h1 : F_s l = 1 := ite_eq_left (by omega)
            linarith [(ind01_bd (¬ MaxJumpGood (tD_jump_A A L) l)).1, (hse_bd l).1, (hsl_bd l).1]
        · have h1 : F_j l = 1 := ite_eq_left hj
          linarith [(ind01_bd (2 * M + tDelta_S_A A L ≤ l.sum ∨ l.sum + tDelta_S_A A L ≤ 2 * M)).1, (hse_bd l).1, (hsl_bd l).1])
  rw [geomRealTupleExpect_add_of_bd M ((L : ℝ) * 4 + 2) (by positivity) (fun l => F_j l + F_s l + ∑ t ∈ S_e, F_e t l) (fun l => ∑ t ∈ S_l, (F_c t l + F_f t l))
      (fun l _ _ => ⟨by linarith [(ind01_bd (¬ MaxJumpGood (tD_jump_A A L) l)).1, (ind01_bd (2 * M + tDelta_S_A A L ≤ l.sum ∨ l.sum + tDelta_S_A A L ≤ 2 * M)).1, (hse_bd l).1], by linarith [(ind01_bd (¬ MaxJumpGood (tD_jump_A A L) l)).2, (ind01_bd (2 * M + tDelta_S_A A L ≤ l.sum ∨ l.sum + tDelta_S_A A L ≤ 2 * M)).2, (hse_bd l).2]⟩)
      (fun l _ _ => ⟨(hsl_bd l).1, (hsl_bd l).2.trans (by linarith)⟩),
    geomRealTupleExpect_add_of_bd M ((L : ℝ) + 2) (by positivity) (fun l => F_j l + F_s l) (fun l => ∑ t ∈ S_e, F_e t l)
      (fun l _ _ => ⟨add_nonneg (ind01_bd _).1 (ind01_bd _).1, by linarith [(ind01_bd (¬ MaxJumpGood (tD_jump_A A L) l)).2, (ind01_bd (2 * M + tDelta_S_A A L ≤ l.sum ∨ l.sum + tDelta_S_A A L ≤ 2 * M)).2]⟩) (fun l _ _ => ⟨(hse_bd l).1, (hse_bd l).2.trans (by linarith)⟩),
    geomRealTupleExpect_add_of_bd M 1 (by norm_num) F_j F_s (fun _ _ _ => ind01_bd _) (fun _ _ _ => ind01_bd _),
    geomRealTupleExpect_finset_sum_of_bd S_e M 1 (by norm_num) F_e (fun _ _ _ _ _ => ind01_bd _),
    geomRealTupleExpect_finset_sum_of_bd S_l M 2 (by norm_num) (fun t l => F_c t l + F_f t l)
      (fun t _ l _ _ => ⟨add_nonneg (ind01_bd _).1 (ind01_bd _).1, by
        have h1 := (ind01_bd (¬ CoarseTupleGoodA A L ((l.drop (t - k_c)).take k_c).reverse)).2
        have h2 := (ind01_bd (¬ FineTupleGoodA A L (t - k_c) (l.take (t - k_c)).reverse)).2
        dsimp [F_c, F_f]; linarith⟩)] at hmono
  have hL_tt := L_mul_half_pow_tt_log_le_one L; have h34_t := tt_log_ge_34 hL32
  have h14 : ∀ k0 : ℕ, 3 ≤ k0 → 2 * (1 / 2 : ℝ) ^ (k0 * tt_log L) ≤ 1 / 4 := fun k0 hk0 => by
    have hk3 : 3 ≤ k0 * tt_log L := le_trans (by omega : 3 ≤ k0) (Nat.le_mul_of_pos_right k0 (by omega))
    have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hk3; norm_num at hpow; linarith
  have hEj : geomRealTupleExpect M F_j ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ((A + 2) * tt_log L) :=
    ((geom_maxJump_A M (tD_jump_A A L)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hM_le) (by positivity))).trans (by
      rw [show tD_jump_A A L = tt_log L + 17 * tt_log L + (A + 2) * tt_log L by dsimp [tD_jump_A]; ring, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hL_tt (by positivity)).trans (by linarith [h14 17 (by omega)])) (by positivity))
  have hEs : geomRealTupleExpect M F_s ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ((A + 2) * tt_log L) :=
    ((geomRealTupleExpect_dev_two_mul_le M (tDelta_S_A A L) hM_lo).trans (exp_dev_A_sharp hL32 hM_lo le_rfl)).trans (by
      rw [show (2 * A + 26) * tt_log L = (A + 24) * tt_log L + (A + 2) * tt_log L by ring, pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h14 (A + 24) (by omega)) (by positivity))
  have hEe : ∑ t ∈ S_e, geomRealTupleExpect M (F_e t) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ((A + 2) * tt_log L) :=
    (Finset.sum_le_sum (g := fun _ => 2 * (1 / 2 : ℝ) ^ ((2 * A + 26) * tt_log L)) fun t ht => by
      have htc := Finset.mem_Icc.mp ht
      rw [show M = t + (M - t) by omega,
        geom_take_eq_A t (M - t) (fun u => if 2 * t + 2 * tDelta_1_A A L ≤ u.sum ∨ u.sum + 2 * tDelta_1_A A L ≤ 2 * t then (1 : ℝ) else 0)]
      have htM : (t : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : t ≤ M)
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr htc.1
      have h1d : (tDelta_S_A A L : ℝ) ^ 2 / (32 * (M : ℝ)) ≤ ((2 * tDelta_1_A A L : ℕ) : ℝ) ^ 2 / (32 * (t : ℝ)) := by
        have heq : (tDelta_S_A A L : ℝ) = (tDelta_1_A A L : ℝ) := rfl
        have hsq_le : (tDelta_S_A A L : ℝ) ^ 2 ≤ ((2 * tDelta_1_A A L : ℕ) : ℝ) ^ 2 := by
          set d : ℝ := (tDelta_1_A A L : ℝ); rw [heq, Nat.cast_mul, Nat.cast_ofNat]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) (tDelta_1_A A L)]) 2
        exact div_le_div₀ (sq_nonneg _) hsq_le (mul_pos (by norm_num) ht_pos) (by linarith)
      have h2d : (tDelta_S_A A L : ℝ) / 8 ≤ ((2 * tDelta_1_A A L : ℕ) : ℝ) / 8 := by
        have heq : (tDelta_S_A A L : ℝ) = (tDelta_1_A A L : ℝ) := rfl
        rw [heq]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (tDelta_1_A A L)]
      exact (geomRealTupleExpect_dev_two_mul_le t (2 * tDelta_1_A A L) htc.1).trans
        ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (min_le_min h1d h2d))) (by norm_num)).trans
          (exp_dev_A_sharp hL32 hM_lo le_rfl))).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc (S_e.card : ℝ) * (2 * (1 / 2 : ℝ) ^ ((2 * A + 26) * tt_log L)) ≤ (L : ℝ) * (2 * (1 / 2 : ℝ) ^ ((2 * A + 26) * tt_log L)) := mul_le_mul_of_nonneg_right hce (by positivity)
        _ = ((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (2 * (1 / 2 : ℝ) ^ ((A + 23) * tt_log L)) * (1 / 2 : ℝ) ^ ((A + 2) * tt_log L) := by
            rw [show (2 * A + 26) * tt_log L = tt_log L + (A + 23) * tt_log L + (A + 2) * tt_log L by ring, pow_add, pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_le_mul hL_tt (h14 (A + 23) (by omega)) (by positivity) (by norm_num)]) (by positivity))
  have hEl : ∑ t ∈ S_l, geomRealTupleExpect M (fun l => F_c t l + F_f t l) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ((A + 2) * tt_log L) :=
    (Finset.sum_le_sum (g := fun _ => 2 * (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L)) fun t ht => by
      have htc := Finset.mem_Icc.mp ht
      rw [geomRealTupleExpect_add_of_bd M 1 (by norm_num) (F_c t) (F_f t) (fun _ _ _ => ind01_bd _) (fun _ _ _ => ind01_bd _)]
      have hc1 : geomRealTupleExpect M (F_c t) = geomRealTupleExpect k_c (fun u => if ¬ CoarseTupleGoodA A L u then 1 else 0) := by
        rw [show M = (t - k_c) + (k_c + (M - t)) by omega,
          geom_drop_eq_A (t - k_c) (k_c + (M - t)) (fun u => if ¬ CoarseTupleGoodA A L (u.take k_c).reverse then (1 : ℝ) else 0),
          geom_take_eq_A k_c (M - t) (fun u => if ¬ CoarseTupleGoodA A L u.reverse then (1 : ℝ) else 0)]
        exact geomRealTupleExpect_reverse k_c (fun u => if ¬ CoarseTupleGoodA A L u then (1 : ℝ) else 0) (fun _ _ _ => ind01_bd _)
      have hf1 : geomRealTupleExpect M (F_f t) = geomRealTupleExpect (t - k_c) (fun u => if ¬ FineTupleGoodA A L (t - k_c) u then 1 else 0) := by
        rw [show M = (t - k_c) + (M - (t - k_c)) by omega,
          geom_take_eq_A (t - k_c) (M - (t - k_c)) (fun u => if ¬ FineTupleGoodA A L (t - k_c) u.reverse then (1 : ℝ) else 0)]
        exact geomRealTupleExpect_reverse (t - k_c) (fun u => if ¬ FineTupleGoodA A L (t - k_c) u then (1 : ℝ) else 0) (fun _ _ _ => ind01_bd _)
      rw [hc1, hf1]
      linarith [tupleBad_A_le hL32 (by dsimp [k_c, tk_coarse]; omega : 1 ≤ k_c) (by omega : k_c ≤ M) (CoarseTupleGoodA A L)
          (fun l hl hp hpg h1 h2 => ⟨hl, hp, hsum_K l (by dsimp [tDelta_S_A, tDelta_1_A] at *; omega), hpg, h1, h2⟩),
        tupleBad_A_le hL32 (by omega : 1 ≤ t - k_c) (by omega : t - k_c ≤ M) (FineTupleGoodA A L (t - k_c))
          (fun l hl hp hpg h1 h2 => ⟨hl, hp, hsum_K l (by omega), hpg, h1, h2⟩)]).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc (S_l.card : ℝ) * (2 * (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L)) ≤ (L : ℝ) * (2 * (1 / 2 : ℝ) ^ ((2 * A + 24) * tt_log L)) := mul_le_mul_of_nonneg_right hcl (by positivity)
        _ = ((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (2 * (1 / 2 : ℝ) ^ ((A + 21) * tt_log L)) * (1 / 2 : ℝ) ^ ((A + 2) * tt_log L) := by
            rw [show (2 * A + 24) * tt_log L = tt_log L + (A + 21) * tt_log L + (A + 2) * tt_log L by ring, pow_add, pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_le_mul hL_tt (h14 (A + 21) (by omega)) (by positivity) (by norm_num)]) (by positivity))
  linarith

private lemma three_pow_le_two_rpow (M : ℕ) : (3 : ℝ) ^ M ≤ (2 : ℝ) ^ ((8 / 5 : ℝ) * (M : ℝ)) := by
  have h32 : (3 : ℝ) ≤ (2 : ℝ) ^ ((8 / 5 : ℝ)) := by
    have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 3 ^ 5) (show (3 : ℝ) ^ 5 ≤ (2 : ℝ) ^ 8 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast (3 : ℝ) 5, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num)] at h1
    push_cast at h1
    rwa [show (5 : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one, show (8 : ℝ) * (1 / 5 : ℝ) = 8 / 5 by norm_num] at h1
  exact ((Real.rpow_natCast (3 : ℝ) M).symm.le.trans (Real.rpow_le_rpow (by norm_num) h32 (Nat.cast_nonneg _))).trans_eq (by rw [← Real.rpow_mul (by norm_num)])

/-- **`A`-scaled `passDistC_bspline_none_le_A` (`O_A((log x)^(-A))`).** -/
theorem passDistC_bspline_none_le_A {c A k : ℕ} (hc_odd : c % 2 = 1) (hk : 1 ≤ k) {x Y : ℝ}
    (hx : X0_stab_cA c A ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) (hkY : (k : ℝ) ≤ Y / 1000) :
    passDistC c ⌊x⌋₊ (bsplineShellPMF k Y α_stab) (oddShell Y α_stab) none ≤ 32 * (Real.log x) ^ (-(A : ℝ)) := by
  classical
  set B := ⌊x⌋₊; set L := Nat.log 2 B; set M := tM_max L; set Δ := tDelta_S_A A L
  obtain ⟨hx4, hxy, hY200⟩ := x_ge_four_and_Y200 hx hY_lo
  have hx0 : X₀_stab ≤ x := ((X₀_stab_le_X₀_stab_c c).trans (X0_stab_c_le_X0_stab_cA c A)).trans hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi; obtain ⟨hL_A, hc_L⟩ := L_ge_L0_A_of_x hx
  have hpar := A_scale_param_facts hL_A; have hL32 : 2 ^ 32 ≤ L := hpar.1
  have hM_lo : 1 ≤ M := by dsimp [M, tM_max]; omega
  have hsub : (oddShell Y α_stab).filter (fun n => passOptC c B n = none) ⊆
      (oddShell Y α_stab).filter (fun n => (syrHalvingTupleC c M n).sum + Δ + 1 ≤ 2 * M) := fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨hns, hnone⟩; refine Finset.mem_filter.mpr ⟨hns, ?_⟩
    have hgt : B < (syrOddStepC c)^[M] n := by by_contra hle; exact (passOptC_eq_none_iff c B n).mp hnone ⟨M, not_lt.mp hle⟩
    by_contra hge; have hge' : 2 * M - Δ ≤ (syrHalvingTupleC c M n).sum := by omega
    have hB_ne : B ≠ 0 := by
      intro h0; have hL0 : L = 0 := by dsimp [L]; rw [h0, Nat.log_zero_right]
      have : 2 ^ 32 ≤ 0 := hL32.trans_eq hL0; norm_num at this
    have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 hB_ne
    have hM_hi : 33 * M ≤ 10 * L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
    have hB2_pow : 2 ^ (L - 1) ≤ B / 2 := by
      have hp : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
    have h3M_B : c * 3 ^ M ≤ B / 2 := ((Nat.mul_le_mul (Nat.lt_pow_succ_log_self Nat.one_lt_two c).le
      ((Nat.pow_le_pow_left (by norm_num : 3 ≤ 2 ^ 2) M).trans_eq (by rw [← pow_mul]))).trans_eq (by rw [← pow_add])).trans
      ((two_pow_le_of_le_L (by change 5000 * (Nat.log 2 c + 1) ≤ L at hc_L; omega : Nat.log 2 c + 1 + 2 * M ≤ L - 1)).trans hB2_pow)
    have h3n_B : 3 ^ M * n ≤ 2 ^ (2 * M - Δ) * (B / 2) := by
      have hn_lt : (n : ℝ) < Y ^ α_stab := by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hns).1).2; by_contra h; push Not at h; exact absurd (Nat.ceil_le.mpr h) (not_le_of_gt this)
      have h1f := Nat.lt_floor_add_one x; have h2f : (B : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two B
      have hx_lt : x < (2 : ℝ) ^ (L + 1) := by linarith
      have hY3 : Y ^ α_stab ≤ (2 : ℝ) ^ (((L : ℝ) + 1) * α_stab ^ 3) :=
        ((Real.rpow_le_rpow (by linarith) hY_hi (by norm_num [α_stab])).trans_eq (by rw [← Real.rpow_mul (by linarith)])).trans
          ((Real.rpow_le_rpow (by linarith) hx_lt.le (by norm_num [α_stab])).trans_eq (by rw [← Real.rpow_natCast (2 : ℝ) (L + 1), ← Real.rpow_mul (by norm_num)]; push_cast; rfl))
      have hM_lo_r : (10 : ℝ) * (L : ℝ) ≤ 33 * (M : ℝ) + 330 := by
        have hlt := Nat.lt_div_mul_add (by norm_num : 0 < 33) (a := L)
        have hnat : 10 * L ≤ 33 * M + 330 := by dsimp [M, tM_max]; omega
        exact_mod_cast hnat
      have hΔ_r : (50 : ℝ) * (Δ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hpar.2.1
      have hLr : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL32
      have hΔM : Δ ≤ 2 * M := by exact_mod_cast (by linarith : (Δ : ℝ) ≤ 2 * (M : ℝ))
      have hexp : ((L : ℝ) + 1) * α_stab ^ 3 + (8 / 5 : ℝ) * (M : ℝ) ≤ ((2 * M - Δ : ℕ) : ℝ) + ((L - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hΔM, Nat.cast_sub (by omega : 1 ≤ L)]; push_cast; norm_num [α_stab]; linarith
      have hB2_r : (2 : ℝ) ^ (L - 1) ≤ ((B / 2 : ℕ) : ℝ) := by exact_mod_cast hB2_pow
      exact_mod_cast (show (3 : ℝ) ^ M * (n : ℝ) ≤ (2 : ℝ) ^ (2 * M - Δ) * ((B / 2 : ℕ) : ℝ) by
        calc (3 : ℝ) ^ M * (n : ℝ) ≤ (2 : ℝ) ^ ((8 / 5 : ℝ) * M) * (2 : ℝ) ^ (((L : ℝ) + 1) * α_stab ^ 3) := mul_le_mul (three_pow_le_two_rpow M) (hn_lt.le.trans hY3) (Nat.cast_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (((L : ℝ) + 1) * α_stab ^ 3 + (8 / 5 : ℝ) * M) := by rw [← Real.rpow_add (by norm_num)]; ring_nf
          _ ≤ (2 : ℝ) ^ (((2 * M - Δ : ℕ) : ℝ) + ((L - 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = (2 : ℝ) ^ (2 * M - Δ) * (2 : ℝ) ^ (L - 1) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
          _ ≤ _ := mul_le_mul_of_nonneg_left hB2_r (by positivity))
    have hn_ge1 : 1 ≤ n := by
      have hceil : 1 ≤ ⌈Y⌉₊ := Nat.ceil_pos.mpr (by linarith)
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hns).1).1; omega
    have hfwd := iterSyracuseC_le_affine c M n hn_ge1
    have hle_B : 2 ^ (syrHalvingTupleC c M n).sum * (syrOddStepC c)^[M] n ≤ 2 ^ (syrHalvingTupleC c M n).sum * B := by
      have h1 : 3 ^ M * n ≤ 2 ^ (syrHalvingTupleC c M n).sum * (B / 2) := h3n_B.trans (Nat.mul_le_mul_right _ (two_pow_le_of_le_L hge'))
      have h2 : c * 3 ^ M * 2 ^ (syrHalvingTupleC c M n).sum ≤ 2 ^ (syrHalvingTupleC c M n).sum * (B / 2) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ h3M_B
      have h3 : 2 ^ (syrHalvingTupleC c M n).sum * (B / 2) + 2 ^ (syrHalvingTupleC c M n).sum * (B / 2) ≤ 2 ^ (syrHalvingTupleC c M n).sum * B := by
        rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      have h4 : 2 ^ (syrHalvingTupleC c M n).sum * (syrOddStepC c)^[M] n ≤ 3 ^ M * n + c * 3 ^ M * 2 ^ (syrHalvingTupleC c M n).sum := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hfwd
      omega
    exact absurd (Nat.le_of_mul_le_mul_left hle_B (Nat.pow_pos (by norm_num))) (not_le_of_gt hgt)
  rw [show passDistC c B (bsplineShellPMF k Y α_stab) (oddShell Y α_stab) none = ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOptC c B n = none), bsplineShellPMF k Y α_stab n by unfold passDistC; rw [Finset.sum_filter]]
  have hdev : geomRealTupleExpect M (fun l => if l.sum + Δ + 1 ≤ 2 * M then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ ((A + 2) * tt_log L) := by
    have hm := geomRealTupleExpect_mono_of_bd M 1 (by norm_num) (fun l => if l.sum + Δ + 1 ≤ 2 * M then (1 : ℝ) else 0)
      (fun l => if 2 * M + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * M then (1 : ℝ) else 0)
      (fun _ _ _ => ind01_bd _) (fun _ _ _ => ind01_bd _)
      (fun l _ _ => by
        by_cases h : l.sum + Δ + 1 ≤ 2 * M
        · rw [ite_eq_left h, ite_eq_left (Or.inr (by omega))]
        · rw [ite_eq_right h]; exact (ind01_bd _).1)
    have h1 := hm.trans ((geomRealTupleExpect_dev_two_mul_le M Δ hM_lo).trans (exp_dev_A_sharp hL32 hM_lo le_rfl))
    have h18 : 2 * (1 / 2 : ℝ) ^ ((A + 24) * tt_log L) ≤ 1 := by
      have hpos : 1 ≤ (A + 24) * tt_log L := Nat.mul_pos (by omega) (by have := tt_log_ge_34 hL32; omega)
      have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hpos
      norm_num at hp; linarith
    exact h1.trans (by rw [show (2 * A + 26) * tt_log L = (A + 24) * tt_log L + (A + 2) * tt_log L by ring, pow_add, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right h18 (by positivity)).trans_eq (one_mul _))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => bsplineShellPMF_nonneg hk (by linarith) (by norm_num [α_stab]) n).trans
    (bspline_tail_transfer hc_odd hk hx hY_lo hY_hi hkY (fun l => l.sum + Δ + 1 ≤ 2 * M) hdev)

/-! ## 3. Shared `A`-Scale & Modular Residue Helpers -/

lemma A_scale_extra_facts {A L : ℕ} (hL : L0_A A ≤ L) :
    tD0_A A L ≤ 10 * tD_jump_A A L ∧ 100000 * tD0_A A L ≤ L ∧ 800 * tDelta_1_A A L ≤ L ∧
    50 * tDelta_S_A A L ≤ L ∧ 1000000 * tD_jump_A A L ≤ L ∧ 2 ^ 32 ≤ L := by
  have hp := A_scale_param_facts hL
  have hD0 : tD0_A A L ≤ 10 * tD_jump_A A L := by
    have h1 : 5 * (2 * A + 26) ≤ 10 * (A + 20) := by omega
    calc tD0_A A L = (5 * (2 * A + 26)) * tt_log L := rfl
      _ ≤ (10 * (A + 20)) * tt_log L := Nat.mul_le_mul_right _ h1
      _ = 10 * tD_jump_A A L := by dsimp [tD_jump_A]; ring
  exact ⟨hD0, by omega, hp.2.2.1, hp.2.1, hp.2.2.2.1, hp.1⟩

lemma three_pow_le_two_pow_85 (k : ℕ) : 3 ^ k ≤ 2 ^ (8 * (k / 5 + 1)) := by
  have hq : k ≤ 5 * (k / 5 + 1) := by have := Nat.lt_div_mul_add (by norm_num : 0 < 5) (a := k); omega
  calc 3 ^ k ≤ 3 ^ (5 * (k / 5 + 1)) := Nat.pow_le_pow_right (by norm_num) hq
    _ = (3 ^ 5) ^ (k / 5 + 1) := pow_mul 3 5 _
    _ ≤ (2 ^ 8) ^ (k / 5 + 1) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (8 * (k / 5 + 1)) := (pow_mul 2 8 _).symm

lemma L_pow_two_tt_log (L : ℕ) : L + 2 < 2 ^ tt_log L := by
  dsimp [tt_log]
  exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self Nat.one_lt_two (L + 2))
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))

lemma z_mod_3pow_uniq {k₁ k₂ S₁ sc : ℕ} {w : ZMod (3 ^ k₂)} :
    ∃ r₀ : ℕ, ∀ z : ℕ,
      (let zm := (2 ^ S₁ * z - sc) / 3 ^ k₁
       sc ≤ 2 ^ S₁ * z ∧ 3 ^ k₁ ∣ (2 ^ S₁ * z - sc) ∧ (zm : ZMod (3 ^ k₂)) = w) →
      z % 3 ^ (k₁ + k₂) = r₀ := by
  have : NeZero (3 ^ (k₁ + k₂)) := neZero_three_pow (k₁ + k₂)
  have : NeZero (3 ^ k₂) := neZero_three_pow k₂
  by_cases hex : ∃ z₀ : ℕ, sc ≤ 2 ^ S₁ * z₀ ∧ 3 ^ k₁ ∣ (2 ^ S₁ * z₀ - sc) ∧
      (((2 ^ S₁ * z₀ - sc) / 3 ^ k₁ : ℕ) : ZMod (3 ^ k₂)) = w
  · obtain ⟨z₀, hz₀⟩ := hex
    refine ⟨z₀ % 3 ^ (k₁ + k₂), fun z hz => ?_⟩
    have hunit : IsUnit ((2 ^ S₁ : ℕ) : ZMod (3 ^ (k₁ + k₂))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr ((by decide : Nat.Coprime 2 3).pow S₁ (k₁ + k₂))
    have heq : ∀ u : ℕ, sc ≤ 2 ^ S₁ * u ∧ 3 ^ k₁ ∣ (2 ^ S₁ * u - sc) ∧
        (((2 ^ S₁ * u - sc) / 3 ^ k₁ : ℕ) : ZMod (3 ^ k₂)) = w →
        ((2 ^ S₁ : ℕ) : ZMod (3 ^ (k₁ + k₂))) * (u : ZMod (3 ^ (k₁ + k₂))) =
          ((3 ^ k₁ * w.val + sc : ℕ) : ZMod (3 ^ (k₁ + k₂))) := fun u ⟨hle, hdvd, hw⟩ => by
      set zm := (2 ^ S₁ * u - sc) / 3 ^ k₁
      have hdiv_eq : 3 ^ k₁ * zm + sc = 2 ^ S₁ * u := by rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hle]
      have hmod_val : zm % 3 ^ k₂ = w.val := by
        simpa [ZMod.val_natCast, ZMod.val_lt] using congrArg ZMod.val hw
      have hdz : zm = w.val + 3 ^ k₂ * (zm / 3 ^ k₂) := by
          have := Nat.div_add_mod zm (3 ^ k₂); rw [hmod_val] at this; linarith
      have hnat : 2 ^ S₁ * u = (3 ^ k₁ * w.val + sc) + 3 ^ (k₁ + k₂) * (zm / 3 ^ k₂) := by
        rw [← hdiv_eq, pow_add]
        conv_lhs => rw [hdz]
        ring
      have hc : (((2 ^ S₁ * u : ℕ) : ZMod (3 ^ (k₁ + k₂)))) =
          (((3 ^ k₁ * w.val + sc + 3 ^ (k₁ + k₂) * (zm / 3 ^ k₂) : ℕ) : ZMod (3 ^ (k₁ + k₂)))) :=
        congrArg Nat.cast hnat
      push_cast at hc
      have hz0 : (3 : ZMod (3 ^ (k₁ + k₂))) ^ (k₁ + k₂) = 0 := by
        rw [show (3 : ZMod (3 ^ (k₁ + k₂))) ^ (k₁ + k₂) = ((3 ^ (k₁ + k₂) : ℕ) : ZMod (3 ^ (k₁ + k₂))) by push_cast; rfl,
          ZMod.natCast_self]
      rw [hz0, zero_mul, add_zero] at hc
      simpa [Nat.cast_mul, Nat.cast_add] using hc
    simpa [ZMod.val_natCast] using congrArg ZMod.val (hunit.mul_left_cancel ((heq z hz).trans (heq z₀ hz₀).symm))
  · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hex⟩

lemma card_Ico_mod_le (b Q r : ℕ) (hQ : 1 ≤ Q) :
    (((Finset.Ico 0 b).filter (fun z => z % Q = r)).card : ℝ) ≤ (b : ℝ) / (Q : ℝ) + 1 := by
  have hinj : Set.InjOn (fun z => z / Q) (((Finset.Ico 0 b).filter (fun z => z % Q = r)) : Set ℕ) :=
    fun x hx y hy heq => by
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      dsimp only at heq; rw [← Nat.div_add_mod x Q, ← Nat.div_add_mod y Q, heq, hx', hy']
  have himg : Set.MapsTo (fun z => z / Q) (((Finset.Ico 0 b).filter (fun z => z % Q = r)) : Set ℕ)
      ((Finset.range (b / Q + 1)) : Set ℕ) := fun z hz =>
    Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).1).2.le)))
  have hcard : (((Finset.Ico 0 b).filter (fun z => z % Q = r)).card : ℝ) ≤ ((b / Q : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by simpa [Finset.card_range] using Finset.card_le_card_of_injOn _ himg hinj :
      ((Finset.Ico 0 b).filter (fun z => z % Q = r)).card ≤ b / Q + 1)
  have hdiv : ((b / Q : ℕ) : ℝ) ≤ (b : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hQ)]; exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le b Q)
  linarith

end
end PostTaoBridge.OddCBSplineScaledTailCore
/- APAF Bioinformatics | OddCBSplineScaledTailCore.lean | Approved | 2026-12-30 -/
