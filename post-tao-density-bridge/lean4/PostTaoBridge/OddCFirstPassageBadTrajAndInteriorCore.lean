/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCFirstPassageCoarseCouplingCore

/-!
# Odd-`c` First-Passage Bad-Trajectory Bound & Interior Steps (`1A-ii` Phase 3 / `#252`)

Ports `FirstPassageBadTrajBound.lean` and `FirstPassageInteriorSteps.lean` into `PostTaoBridge`
for arbitrary odd `c ≥ 1, 3 ∤ c`, defining `TrajTupleGood`, `nBackOfC`, and `InteriorSteps`, and
proving `oddShell_bad_traj_le_odd_c`, `early_clearance_and_inv_approx_odd_c`, and
`interiorSteps_range_auto_odd_c`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore

open scoped BigOperators
open Filter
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

noncomputable section

/-! ## 1. `geomRealTupleExpect` Bad-Trajectory Union Bounds -/

private theorem geomRealTupleExpect_take_eq (v r : ℕ) (G : List ℕ → ℝ) :
    geomRealTupleExpect (v + r) (fun l => G (l.take v)) = geomRealTupleExpect v G := by
  induction v generalizing r G with
  | zero =>
    simp only [Nat.zero_add, List.take_zero, geomRealTupleExpect]
    rw [show (fun _ : List ℕ => G []) = fun _ => G [] * 1 by funext _; ring,
      geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]
  | succ v ih =>
    rw [Nat.succ_add]; simp only [geomRealTupleExpect, geomRealExpect]
    congr 1; funext k; congr 1; exact ih r (fun l => G ((k + 1) :: l))

private theorem geomRealTupleExpect_drop_eq (u v : ℕ) (G : List ℕ → ℝ) :
    geomRealTupleExpect (u + v) (fun l => G (l.drop u)) = geomRealTupleExpect v G := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.succ_add]
    change geomRealExpect (fun _ => geomRealTupleExpect (u + v) (fun l => G (l.drop u))) = _
    rw [geomRealExpect_const, ih]

private theorem geomRealTupleExpect_take_drop_eq {u v m : ℕ} (huv : u + v ≤ m) (G : List ℕ → ℝ) :
    geomRealTupleExpect m (fun l => G ((l.drop u).take v)) = geomRealTupleExpect v G := by
  rw [show m = u + (v + (m - u - v)) by omega,
    geomRealTupleExpect_drop_eq u (v + (m - u - v)) (fun t => G (t.take v)),
    geomRealTupleExpect_take_eq v (m - u - v) G]

private theorem geomRealTupleExpect_maxJumpBad_le (m D : ℕ) :
    letI : DecidablePred (MaxJumpGood D) := Classical.decPred _
    geomRealTupleExpect m (fun l => if ¬ MaxJumpGood D l then (1 : ℝ) else 0) ≤
      (m : ℝ) * (1 / 2 : ℝ) ^ D := by
  classical
  have h1 : ∀ l : List ℕ, l.length = m → (∀ c ∈ l, 1 ≤ c) →
      (if ¬ MaxJumpGood D l then (1 : ℝ) else 0) ≤
        ∑ i ∈ Finset.range m, if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0 := fun l hlen _ => by
    by_cases hg : MaxJumpGood D l
    · rw [ite_eq_right (not_not.mpr hg)]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · rw [ite_eq_left hg]; dsimp [MaxJumpGood] at hg; push Not at hg
      obtain ⟨a, ha_mem, ha_gt⟩ := hg; obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha_mem
      have hge : D + 1 ≤ l.getD (i : ℕ) 0 := by simp [List.getD_eq_getElem?_getD, i.isLt]; exact ha_gt
      exact le_trans (by rw [ite_eq_left hge])
        (Finset.single_le_sum (f := fun j => if D + 1 ≤ l.getD j 0 then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_range.mpr (by omega)))
  have hm_eq := geomRealTupleExpect_mono_of_bd m (m : ℝ) (Nat.cast_nonneg m) _ _
    (fun l hl _ => by
      by_cases hm0 : m = 0
      · subst hm0; have := List.eq_nil_of_length_eq_zero hl; subst this
        simp [show MaxJumpGood D [] from fun _ h => by simp at h]
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
        split_ifs <;> constructor <;> linarith)
    (fun _ _ _ => ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num,
      le_trans (Finset.sum_le_sum (s := Finset.range m)
        fun _ _ => show (if D + 1 ≤ _ then (1 : ℝ) else 0) ≤ 1 by split_ifs <;> norm_num) (by simp)⟩) h1
  have hfin := geomRealTupleExpect_finset_sum_of_bd (Finset.range m) m 1 (by norm_num)
    (fun i l => if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0)
    (fun _ _ _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  have hterm : ∀ i ∈ Finset.range m,
      geomRealTupleExpect m (fun l => if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ D :=
    fun i hi => by
      have hi_m := Finset.mem_range.mp hi
      have hc : geomRealTupleExpect m (fun l => if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) =
          geomRealTupleExpect m (fun l => if D + 1 ≤ ((l.drop i).take 1).headD 0 then (1 : ℝ) else 0) :=
        geomRealTupleExpect_congr_len _ _ _ fun l hlen _ => by
          have hh : ((l.drop i).take 1).headD 0 = l.getD i 0 := by
            cases hd : l.drop i with
            | nil =>
              have h0 : (l.drop i).length = 0 := by rw [hd]; simp
              rw [List.length_drop] at h0; omega
            | cons a t =>
              simp only [List.take_succ_cons, List.take_zero, List.headD_cons]
              have := List.getElem?_drop (xs := l) (i := i) (j := 0)
              rw [hd] at this; simp only [add_zero, List.getElem?_cons_zero] at this
              simp [List.getD_eq_getElem?_getD, ← this]
          rw [hh]
      rw [hc, geomRealTupleExpect_take_drop_eq (by omega : i + 1 ≤ m)
        (fun t => if D + 1 ≤ t.headD 0 then (1 : ℝ) else 0)]
      simp only [geomRealTupleExpect, List.headD_cons]
      simpa [Nat.add_sub_cancel] using (geomRealExpect_tail_ge (D + 1) (by omega)).le
  calc _ ≤ geomRealTupleExpect m (fun l => ∑ i ∈ Finset.range m, if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) := hm_eq
    _ = ∑ i ∈ Finset.range m, geomRealTupleExpect m (fun l => if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) := hfin
    _ ≤ ∑ _i ∈ Finset.range m, (1 / 2 : ℝ) ^ D := Finset.sum_le_sum hterm
    _ = (m : ℝ) * (1 / 2 : ℝ) ^ D := by simp

private theorem exp_dev_two_tDelta_1_le {L t : ℕ} (hL : 2 ^ 32 ≤ L) (ht_lo : 1 ≤ t)
    (ht_hi : t ≤ 2 * tk_coarse L) :
    2 * Real.exp (-(min (((2 * tDelta_1 L : ℕ) : ℝ) ^ 2 / (32 * (t : ℝ)))
      (((2 * tDelta_1 L : ℕ) : ℝ) / 8))) ≤ 2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := by
  have h34 := tt_log_ge_34 hL; have hsq := half_L_le_sq_tq_sqrt hL
  have hk_le : 200 * tk_coarse L ≤ L := by dsimp [tk_coarse]; exact Nat.mul_div_le L 200
  have hb1 : (96 * (tt_log L : ℝ)) ≤ ((2 * tDelta_1 L : ℕ) : ℝ) ^ 2 / (32 * (t : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hk_r : 200 * (tk_coarse L : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk_le
    have ht_r : (t : ℝ) ≤ 2 * (tk_coarse L : ℝ) := by exact_mod_cast ht_hi
    have hsq_r : (L : ℝ) ≤ 2 * (tq_sqrt L : ℝ) ^ 2 := by exact_mod_cast hsq
    have h34_r : (34 : ℝ) ≤ (tt_log L : ℝ) := by exact_mod_cast h34
    have hdt : ((2 * tDelta_1 L : ℕ) : ℝ) ^ 2 = 4 * (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ^ 2 := by
      dsimp [tDelta_1]; push_cast; ring
    rw [hdt]
    nlinarith [sq_nonneg (tq_sqrt L : ℝ), sq_nonneg (tt_log L : ℝ)]
  have hb2 : (96 * (tt_log L : ℝ)) ≤ ((2 * tDelta_1 L : ℕ) : ℝ) / 8 := by
    dsimp [tDelta_1]
    have hsq_r : (65536 : ℝ) ≤ (tq_sqrt L : ℝ) := by
      exact_mod_cast (show 2 ^ 16 ≤ tq_sqrt L by dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega))
    push_cast; nlinarith [show (0 : ℝ) ≤ (tt_log L : ℝ) by positivity]
  have hmin : ((96 * tt_log L : ℕ) : ℝ) ≤
      min (((2 * tDelta_1 L : ℕ) : ℝ) ^ 2 / (32 * (t : ℝ))) (((2 * tDelta_1 L : ℕ) : ℝ) / 8) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]; exact le_min hb1 hb2
  exact mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr (neg_le_neg hmin)).trans (exp_neg_nat_le_half_pow _)) (by norm_num)

private theorem geomRealTupleExpect_tupleBad_helper {L m Δ : ℕ} (hL : 2 ^ 32 ≤ L)
    (hm_lo : 1 ≤ m) (hm_le_L : m ≤ L)
    (Pred : List ℕ → Prop) [DecidablePred Pred]
    (himp_sum : ∀ l : List ℕ, l.length = m → (∀ a ∈ l, 1 ≤ a) →
      PrefixGood (tD0 L) l → 2 * m ≤ l.sum + Δ → l.sum ≤ 2 * m + Δ → Pred l)
    (hdev : 2 * Real.exp (-(min ((Δ : ℝ) ^ 2 / (32 * (m : ℝ))) ((Δ : ℝ) / 8))) ≤
      2 * (1 / 2 : ℝ) ^ (96 * tt_log L)) :
    geomRealTupleExpect m (fun l => if ¬ Pred l then (1 : ℝ) else 0) ≤
      ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
  classical
  have himp : ∀ l : List ℕ, l.length = m → (∀ a ∈ l, 1 ≤ a) →
      (if ¬ Pred l then (1 : ℝ) else 0) ≤
        (if ¬ PrefixGood (tD0 L) l then (1 : ℝ) else 0) +
          (if 2 * m + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * m then (1 : ℝ) else 0) := fun l hlen hpos => by
    by_cases hp : Pred l
    · rw [ite_eq_right (not_not.mpr hp)]; positivity
    · rw [ite_eq_left hp]
      by_cases hpg : PrefixGood (tD0 L) l
      · have hfail : ¬ (2 * m ≤ l.sum + Δ ∧ l.sum ≤ 2 * m + Δ) := fun h => hp (himp_sum l hlen hpos hpg h.1 h.2)
        have hdisj : 2 * m + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * m := by omega
        simp [hpg, hdisj]
      · simp only [hpg, not_false_eq_true, ite_true]
        linarith [show (0 : ℝ) ≤ (if 2 * m + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * m then 1 else 0) by split_ifs <;> norm_num]
  have hmono := geomRealTupleExpect_mono_of_bd m 2 (by norm_num) _ _
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun _ _ _ => ⟨by positivity, by split_ifs <;> norm_num⟩) himp
  rw [geomRealTupleExpect_add_of_bd m 1 (by norm_num) _ _
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)] at hmono
  have hpref := geomRealTupleExpect_prefixBad_union m (tD0 L)
  have hd := le_trans (geomRealTupleExpect_dev_two_mul_le m Δ hm_lo) hdev
  have hg34 : (3 / 4 : ℝ) ^ tD0 L ≤ (1 / 2 : ℝ) ^ (32 * tt_log L) :=
    geom_34_pow_96_le_half_pow_32 (tt_log L)
  have h96_32 : (1 / 2 : ℝ) ^ (96 * tt_log L) ≤ (1 / 2 : ℝ) ^ (32 * tt_log L) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hm_r : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hm_le_L
  linarith [mul_le_mul hm_r hg34 (by positivity) (Nat.cast_nonneg _)]

theorem geomRealTupleExpect_coarseTupleBad_le {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    letI : DecidablePred (CoarseTupleGood L) := Classical.decPred _
    geomRealTupleExpect (tk_coarse L) (fun l => if ¬ CoarseTupleGood L l then (1 : ℝ) else 0) ≤
      ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
  classical
  refine geomRealTupleExpect_tupleBad_helper hL (by omega) (Nat.div_le_self L 200)
    (CoarseTupleGood L) (fun l hlen hpos hpg h1 h2 => ⟨hlen, hpos, ?_, hpg, h1, h2⟩)
    (exp_dev_tDelta_1_le hL)
  have hΔ1 := tDelta_1_le_div_800 hL
  have hk_le : 200 * tk_coarse L ≤ L := by dsimp [tk_coarse]; exact Nat.mul_div_le L 200
  have hM_ge : 10 * L ≤ 33 * tM_max L + 320 := by
    dsimp [tM_max]; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
  dsimp [tK_sum]; omega

theorem geomRealTupleExpect_fineTupleBad_le {L m' : ℕ} (hL : 2 ^ 32 ≤ L)
    (hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max L) :
    letI : DecidablePred (FineTupleGood L m') := Classical.decPred _
    geomRealTupleExpect m' (fun l => if ¬ FineTupleGood L m' l then (1 : ℝ) else 0) ≤
      ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
  classical
  have hM_le : tM_max L ≤ L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
  have hmin_le : min ((tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ))) ((tDelta_S L : ℝ) / 8) ≤
      min ((tDelta_S L : ℝ) ^ 2 / (32 * (m' : ℝ))) ((tDelta_S L : ℝ) / 8) :=
    min_le_min_right _ (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hm_hi) (by norm_num)))
  refine geomRealTupleExpect_tupleBad_helper hL hm_lo (le_trans hm_hi hM_le)
    (FineTupleGood L m') (fun l hlen hpos hpg h1 h2 => ⟨hlen, hpos, ?_, hpg, h1, h2⟩)
    (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hmin_le)) (by norm_num))
      (exp_dev_tDelta_S_le hL))
  have hΔS := tDelta_S_le_div_50 hL
  have hM_ge : 10 * L ≤ 33 * tM_max L + 320 := by
    dsimp [tM_max]; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
  dsimp [tK_sum]; omega

def TrajTupleGood (L : ℕ) (l : List ℕ) : Prop :=
  l.sum ≤ tK_sum L ∧
  MaxJumpGood (tD_jump L) l ∧
  (2 * tM_max L ≤ l.sum + tDelta_S L ∧ l.sum ≤ 2 * tM_max L + tDelta_S L) ∧
  (∀ t ∈ Finset.Icc 1 (2 * tk_coarse L), (l.take t).sum ≤ 2 * t + 2 * tDelta_1 L) ∧
  (∀ t ∈ Finset.Icc (2 * tk_coarse L + 1) (tM_max L),
    CoarseTupleGood L ((l.drop (t - tk_coarse L)).take (tk_coarse L)).reverse ∧
    FineTupleGood L (t - tk_coarse L) (l.take (t - tk_coarse L)).reverse)

theorem geomRealTupleExpect_trajTupleBad_le {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    letI : DecidablePred (TrajTupleGood L) := Classical.decPred _
    geomRealTupleExpect (tM_max L) (fun l => if ¬ TrajTupleGood L l then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ (2 * tt_log L) := by
  classical
  let M := tM_max L; let k_c := tk_coarse L
  have hM_pos : 1 ≤ M := by dsimp [M, tM_max]; omega
  have hM_le_L : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
  have hk_le_M : 2 * k_c ≤ M := by
    have := Nat.mul_div_le L 200; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L)
    dsimp [M, tM_max, k_c, tk_coarse]; omega
  have hsum_K : ∀ l : List ℕ, l.sum ≤ 2 * M + tDelta_S L → l.sum ≤ tK_sum L := fun l hls => by
    have hΔS := tDelta_S_le_div_50 hL
    have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); dsimp [tK_sum, M, tM_max] at *; omega
  let F_j : List ℕ → ℝ := fun l => if ¬ MaxJumpGood (tD_jump L) l then 1 else 0
  let F_s : List ℕ → ℝ := fun l => if 2 * M + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * M then 1 else 0
  let F_e : ℕ → List ℕ → ℝ := fun t l =>
    if 2 * t + 2 * tDelta_1 L ≤ (l.take t).sum ∨ (l.take t).sum + 2 * tDelta_1 L ≤ 2 * t then 1 else 0
  let F_c : ℕ → List ℕ → ℝ := fun t l =>
    if ¬ CoarseTupleGood L ((l.drop (t - k_c)).take k_c).reverse then 1 else 0
  let F_f : ℕ → List ℕ → ℝ := fun t l =>
    if ¬ FineTupleGood L (t - k_c) (l.take (t - k_c)).reverse then 1 else 0
  let S_e := Finset.Icc 1 (2 * k_c); let S_l := Finset.Icc (2 * k_c + 1) M
  let F_tot : List ℕ → ℝ := fun l => F_j l + F_s l + (∑ t ∈ S_e, F_e t l) + (∑ t ∈ S_l, (F_c t l + F_f t l))
  have hcard_e : (S_e.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by simp [S_e]; omega : S_e.card ≤ L)
  have hcard_l : (S_l.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by simp [S_l]; omega : S_l.card ≤ L)
  have hF_le : ∀ l : List ℕ, l.length = M → (∀ a ∈ l, 1 ≤ a) →
      (if ¬ TrajTupleGood L l then (1 : ℝ) else 0) ≤ F_tot l := fun l _ _ => by
    by_cases htg : TrajTupleGood L l
    · rw [ite_eq_right (not_not.mpr htg)]
      exact add_nonneg (add_nonneg (add_nonneg (by dsimp [F_j]; split_ifs <;> norm_num)
        (by dsimp [F_s]; split_ifs <;> norm_num))
        (Finset.sum_nonneg fun _ _ => by dsimp [F_e]; split_ifs <;> norm_num))
        (Finset.sum_nonneg fun _ _ => by dsimp [F_c, F_f]; positivity)
    · rw [ite_eq_left htg]
      have h0e : 0 ≤ ∑ t ∈ S_e, F_e t l := Finset.sum_nonneg fun _ _ => by dsimp [F_e]; split_ifs <;> norm_num
      have h0l : 0 ≤ ∑ t ∈ S_l, (F_c t l + F_f t l) := Finset.sum_nonneg fun _ _ => by dsimp [F_c, F_f]; positivity
      have h0j : 0 ≤ F_j l := by dsimp [F_j]; split_ifs <;> norm_num
      have h0s : 0 ≤ F_s l := by dsimp [F_s]; split_ifs <;> norm_num
      by_cases hj : MaxJumpGood (tD_jump L) l
      · by_cases hs : 2 * M ≤ l.sum + tDelta_S L ∧ l.sum ≤ 2 * M + tDelta_S L
        · by_cases he : ∀ t ∈ S_e, (l.take t).sum ≤ 2 * t + 2 * tDelta_1 L
          · have hl : ¬ ∀ t ∈ S_l, CoarseTupleGood L ((l.drop (t - k_c)).take k_c).reverse ∧
                FineTupleGood L (t - k_c) (l.take (t - k_c)).reverse := fun h => htg ⟨hsum_K l hs.2, hj, hs, he, h⟩
            push Not at hl; obtain ⟨t, htm, htb⟩ := hl
            have h1 : 1 ≤ F_c t l + F_f t l := by
              dsimp [F_c, F_f]
              by_cases hc : CoarseTupleGood L ((l.drop (t - k_c)).take k_c).reverse
              · simp [hc, htb hc]
              · split_ifs <;> norm_num
            have h1l := le_trans h1 (Finset.single_le_sum (f := fun u => F_c u l + F_f u l)
              (fun _ _ => by dsimp [F_c, F_f]; positivity) htm)
            dsimp [F_tot]; linarith
          · push Not at he; obtain ⟨t, htm, htb⟩ := he
            have h1e := le_trans (show (1 : ℝ) ≤ F_e t l by dsimp [F_e]; rw [ite_eq_left (Or.inl (by omega))])
              (Finset.single_le_sum (f := fun u => F_e u l)
                (fun _ _ => by dsimp [F_e]; split_ifs <;> norm_num) htm)
            dsimp [F_tot]; linarith
        · have h1s : F_s l = 1 := by dsimp [F_s]; rw [ite_eq_left (by omega)]
          dsimp [F_tot]; linarith
      · have h1j : F_j l = 1 := by dsimp [F_j]; rw [ite_eq_left hj]
        dsimp [F_tot]; linarith
  have hB : 0 ≤ (L : ℝ) * 4 + 2 := by positivity
  have hb_tot : ∀ l : List ℕ, l.length = M → (∀ a ∈ l, 1 ≤ a) → 0 ≤ F_tot l ∧ F_tot l ≤ (L : ℝ) * 4 + 2 :=
    fun l _ _ => by
      have h1 : F_j l ≤ 1 := by dsimp [F_j]; split_ifs <;> norm_num
      have h2 : F_s l ≤ 1 := by dsimp [F_s]; split_ifs <;> norm_num
      have h3 : ∑ t ∈ S_e, F_e t l ≤ (L : ℝ) :=
        le_trans (Finset.sum_le_sum fun _ _ => show F_e _ l ≤ 1 by dsimp [F_e]; split_ifs <;> norm_num)
          (by simpa using hcard_e)
      have h4 : ∑ t ∈ S_l, (F_c t l + F_f t l) ≤ 2 * (L : ℝ) :=
        le_trans (Finset.sum_le_sum fun _ _ => show F_c _ l + F_f _ l ≤ 2 by dsimp [F_c, F_f]; split_ifs <;> norm_num)
          (by simp only [Finset.sum_const, nsmul_eq_mul]; linarith [hcard_l])
      refine ⟨add_nonneg (add_nonneg (add_nonneg (by dsimp [F_j]; split_ifs <;> norm_num)
        (by dsimp [F_s]; split_ifs <;> norm_num))
        (Finset.sum_nonneg fun _ _ => by dsimp [F_e]; split_ifs <;> norm_num))
        (Finset.sum_nonneg fun _ _ => by dsimp [F_c, F_f]; positivity), by dsimp [F_tot]; linarith⟩
  have hmono := geomRealTupleExpect_mono_of_bd M ((L : ℝ) * 4 + 2) hB _ _
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> linarith⟩) hb_tot hF_le
  have hexp_eq : geomRealTupleExpect M F_tot = geomRealTupleExpect M F_j + geomRealTupleExpect M F_s +
      ∑ t ∈ S_e, geomRealTupleExpect M (F_e t) +
      ∑ t ∈ S_l, (geomRealTupleExpect M (F_c t) + geomRealTupleExpect M (F_f t)) := by
    have hadd1 := geomRealTupleExpect_add_of_bd M ((L : ℝ) * 4 + 2) hB
      (fun l => F_j l + F_s l + ∑ t ∈ S_e, F_e t l) (fun l => ∑ t ∈ S_l, (F_c t l + F_f t l))
      (fun l _ _ => ⟨add_nonneg (add_nonneg (by dsimp [F_j]; split_ifs <;> norm_num)
        (by dsimp [F_s]; split_ifs <;> norm_num))
        (Finset.sum_nonneg fun _ _ => by dsimp [F_e]; split_ifs <;> norm_num),
        by have h3 : ∑ t ∈ S_e, F_e t l ≤ (L : ℝ) :=
             le_trans (Finset.sum_le_sum fun _ _ => show F_e _ l ≤ 1 by dsimp [F_e]; split_ifs <;> norm_num)
               (by simpa using hcard_e)
           have : F_j l ≤ 1 := by dsimp [F_j]; split_ifs <;> norm_num
           have : F_s l ≤ 1 := by dsimp [F_s]; split_ifs <;> norm_num
           linarith [Nat.cast_nonneg (α := ℝ) L]⟩)
      (fun l _ _ => ⟨Finset.sum_nonneg fun _ _ => by dsimp [F_c, F_f]; positivity,
        by have h4 : ∑ t ∈ S_l, (F_c t l + F_f t l) ≤ 2 * (L : ℝ) :=
             le_trans (Finset.sum_le_sum fun _ _ => show F_c _ l + F_f _ l ≤ 2 by dsimp [F_c, F_f]; split_ifs <;> norm_num)
               (by simp only [Finset.sum_const, nsmul_eq_mul]; linarith [hcard_l])
           linarith [Nat.cast_nonneg (α := ℝ) L]⟩)
    have hadd2 := geomRealTupleExpect_add_of_bd M ((L : ℝ) + 2) (by positivity)
      (fun l => F_j l + F_s l) (fun l => ∑ t ∈ S_e, F_e t l)
      (fun l _ _ => ⟨add_nonneg (by dsimp [F_j]; split_ifs <;> norm_num) (by dsimp [F_s]; split_ifs <;> norm_num),
        by have : F_j l ≤ 1 := by dsimp [F_j]; split_ifs <;> norm_num
           have : F_s l ≤ 1 := by dsimp [F_s]; split_ifs <;> norm_num
           linarith [Nat.cast_nonneg (α := ℝ) L]⟩)
      (fun l _ _ => ⟨Finset.sum_nonneg fun _ _ => by dsimp [F_e]; split_ifs <;> norm_num,
        by have h3 : ∑ t ∈ S_e, F_e t l ≤ (L : ℝ) :=
             le_trans (Finset.sum_le_sum fun _ _ => show F_e _ l ≤ 1 by dsimp [F_e]; split_ifs <;> norm_num)
               (by simpa using hcard_e); linarith⟩)
    have hadd3 := geomRealTupleExpect_add_of_bd M 1 (by norm_num) F_j F_s
      (fun _ _ _ => ⟨by dsimp [F_j]; split_ifs <;> norm_num, by dsimp [F_j]; split_ifs <;> norm_num⟩)
      (fun _ _ _ => ⟨by dsimp [F_s]; split_ifs <;> norm_num, by dsimp [F_s]; split_ifs <;> norm_num⟩)
    have hse := geomRealTupleExpect_finset_sum_of_bd S_e M 1 (by norm_num) F_e
      (fun _ _ _ _ _ => ⟨by dsimp [F_e]; split_ifs <;> norm_num, by dsimp [F_e]; split_ifs <;> norm_num⟩)
    have hsl := geomRealTupleExpect_finset_sum_of_bd S_l M 2 (by norm_num)
      (fun t l => F_c t l + F_f t l)
      (fun _ _ _ _ _ => ⟨by dsimp [F_c, F_f]; positivity, by dsimp [F_c, F_f]; split_ifs <;> norm_num⟩)
    have hcf : ∀ t ∈ S_l, geomRealTupleExpect M (fun l => F_c t l + F_f t l) =
        geomRealTupleExpect M (F_c t) + geomRealTupleExpect M (F_f t) := fun t _ =>
      geomRealTupleExpect_add_of_bd M 1 (by norm_num) (F_c t) (F_f t)
        (fun _ _ _ => ⟨by dsimp [F_c]; split_ifs <;> norm_num, by dsimp [F_c]; split_ifs <;> norm_num⟩)
        (fun _ _ _ => ⟨by dsimp [F_f]; split_ifs <;> norm_num, by dsimp [F_f]; split_ifs <;> norm_num⟩)
    change geomRealTupleExpect M (fun l => (F_j l + F_s l + ∑ t ∈ S_e, F_e t l) +
      ∑ t ∈ S_l, (F_c t l + F_f t l)) = _
    rw [hadd1, hadd2, hadd3, hse, hsl, Finset.sum_congr rfl hcf]
  have hEj := le_trans (geomRealTupleExpect_maxJumpBad_le M (tD_jump L))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hM_le_L) (by positivity))
  have hEs := le_trans (geomRealTupleExpect_dev_two_mul_le M (tDelta_S L) hM_pos) (exp_dev_tDelta_S_le hL)
  have hEe : ∑ t ∈ S_e, geomRealTupleExpect M (F_e t) ≤ 2 * (L : ℝ) * (1 / 2 : ℝ) ^ (96 * tt_log L) :=
    calc _ ≤ ∑ _t ∈ S_e, 2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := Finset.sum_le_sum fun t ht => by
            have htc := Finset.mem_Icc.mp ht
            have heq : geomRealTupleExpect M (F_e t) =
                geomRealTupleExpect t (fun u => if 2 * t + 2 * tDelta_1 L ≤ u.sum ∨ u.sum + 2 * tDelta_1 L ≤ 2 * t then 1 else 0) := by
              rw [show M = t + (M - t) by omega]
              exact geomRealTupleExpect_take_eq t (M - t)
                (fun u => if 2 * t + 2 * tDelta_1 L ≤ u.sum ∨ u.sum + 2 * tDelta_1 L ≤ 2 * t then 1 else 0)
            rw [heq]
            exact le_trans (geomRealTupleExpect_dev_two_mul_le t (2 * tDelta_1 L) htc.1)
              (exp_dev_two_tDelta_1_le hL htc.1 htc.2)
      _ = (S_e.card : ℝ) * (2 * (1 / 2 : ℝ) ^ (96 * tt_log L)) := by simp
      _ ≤ 2 * (L : ℝ) * (1 / 2 : ℝ) ^ (96 * tt_log L) := by
          linarith [mul_le_mul_of_nonneg_right hcard_e (by positivity : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (96 * tt_log L))]
  have hEl : ∑ t ∈ S_l, (geomRealTupleExpect M (F_c t) + geomRealTupleExpect M (F_f t)) ≤
      2 * (L : ℝ) * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) :=
    calc _ ≤ ∑ _t ∈ S_l, 2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := Finset.sum_le_sum fun t ht => by
            have htc := Finset.mem_Icc.mp ht
            have hc_eq : geomRealTupleExpect M (F_c t) =
                geomRealTupleExpect k_c (fun u => if ¬ CoarseTupleGood L u then 1 else 0) := by
              have h1 := geomRealTupleExpect_take_drop_eq (u := t - k_c) (v := k_c) (m := M) (by omega)
                (fun u => if ¬ CoarseTupleGood L u.reverse then (1 : ℝ) else 0)
              have h2 := geomRealTupleExpect_reverse k_c
                (fun u => if ¬ CoarseTupleGood L u then (1 : ℝ) else 0)
                (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
              exact h1.trans h2
            have hf_eq : geomRealTupleExpect M (F_f t) =
                geomRealTupleExpect (t - k_c) (fun u => if ¬ FineTupleGood L (t - k_c) u then 1 else 0) := by
              have h1 : geomRealTupleExpect M (F_f t) =
                  geomRealTupleExpect (t - k_c) (fun u => if ¬ FineTupleGood L (t - k_c) u.reverse then 1 else 0) := by
                rw [show M = (t - k_c) + (M - (t - k_c)) by omega]
                exact geomRealTupleExpect_take_eq (t - k_c) (M - (t - k_c))
                  (fun u => if ¬ FineTupleGood L (t - k_c) u.reverse then 1 else 0)
              have h2 := geomRealTupleExpect_reverse (t - k_c)
                (fun u => if ¬ FineTupleGood L (t - k_c) u then (1 : ℝ) else 0)
                (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
              exact h1.trans h2
            rw [hc_eq, hf_eq]
            linarith [geomRealTupleExpect_coarseTupleBad_le hL,
              geomRealTupleExpect_fineTupleBad_le hL (m' := t - k_c) (by omega) (by omega)]
      _ = (S_l.card : ℝ) * (2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L)) := by simp
      _ ≤ 2 * (L : ℝ) * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
          linarith [mul_le_mul_of_nonneg_right hcard_l
            (by positivity : (0 : ℝ) ≤ 2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L))]
  have hhp1 : (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 :=
    (mul_le_mul_of_nonneg_left (half_pow_tt_log_le L) (Nat.cast_nonneg _)).trans
      (by rw [mul_one_div, div_le_one (by positivity)]; linarith)
  have hhp2 : ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 :=
    (mul_le_mul_of_nonneg_left (half_pow_tt_log_le L) (by positivity)).trans
      (by rw [mul_one_div, div_le_one (by positivity)]; linarith)
  have htt := tt_log_ge_34 hL
  set P2 := (1 / 2 : ℝ) ^ (2 * tt_log L)
  have hP2_nn : 0 ≤ P2 := by positivity
  have h1t : (L : ℝ) * (1 / 2 : ℝ) ^ (tD_jump L) ≤ (1 / 4 : ℝ) * P2 := by
    have h17 : (1 / 2 : ℝ) ^ (17 * tt_log L) ≤ (1 / 4 : ℝ) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ 17 * tt_log L)).trans_eq (by norm_num)
    calc (L : ℝ) * (1 / 2 : ℝ) ^ (tD_jump L)
        = ((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (1 / 2 : ℝ) ^ (17 * tt_log L) * P2 := by
          dsimp [P2]; rw [show tD_jump L = tt_log L + 17 * tt_log L + 2 * tt_log L by dsimp [tD_jump]; omega, pow_add, pow_add]; ring
      _ ≤ (1 * (1 / 4 : ℝ)) * P2 := mul_le_mul_of_nonneg_right (mul_le_mul hhp1 h17 (by positivity) (by positivity)) hP2_nn
      _ = _ := by ring
  have h2t : 2 * (1 / 2 : ℝ) ^ (96 * tt_log L) ≤ (1 / 4 : ℝ) * P2 := by
    have h94 : (1 / 2 : ℝ) ^ (94 * tt_log L) ≤ (1 / 8 : ℝ) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ 94 * tt_log L)).trans_eq (by norm_num)
    calc 2 * (1 / 2 : ℝ) ^ (96 * tt_log L) = (2 * (1 / 2 : ℝ) ^ (94 * tt_log L)) * P2 := by
          dsimp [P2]; rw [show 96 * tt_log L = 94 * tt_log L + 2 * tt_log L by omega, pow_add]; ring
      _ ≤ (2 * (1 / 8 : ℝ)) * P2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h94 (by norm_num)) hP2_nn
      _ = _ := by ring
  have h3t : 2 * (L : ℝ) * (1 / 2 : ℝ) ^ (96 * tt_log L) ≤ (1 / 4 : ℝ) * P2 := by
    have h93 : (1 / 2 : ℝ) ^ (93 * tt_log L) ≤ (1 / 8 : ℝ) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ 93 * tt_log L)).trans_eq (by norm_num)
    calc 2 * (L : ℝ) * (1 / 2 : ℝ) ^ (96 * tt_log L)
        = (2 * (((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (1 / 2 : ℝ) ^ (93 * tt_log L))) * P2 := by
          dsimp [P2]; rw [show 96 * tt_log L = tt_log L + 93 * tt_log L + 2 * tt_log L by omega, pow_add, pow_add]; ring
      _ ≤ (2 * (1 * (1 / 8 : ℝ))) * P2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul hhp1 h93 (by positivity) (by positivity)) (by norm_num)) hP2_nn
      _ = _ := by ring
  have h4t : 2 * (L : ℝ) * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) ≤ (1 / 4 : ℝ) * P2 := by
    have h28 : (1 / 2 : ℝ) ^ (28 * tt_log L) ≤ (1 / 8 : ℝ) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ 28 * tt_log L)).trans_eq (by norm_num)
    have hp12 := mul_le_mul hhp1 hhp2 (by positivity) (by positivity)
    calc 2 * (L : ℝ) * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L)
        = (2 * ((((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L)) *
            (1 / 2 : ℝ) ^ (28 * tt_log L))) * P2 := by
          dsimp [P2]; rw [show 32 * tt_log L = tt_log L + tt_log L + 28 * tt_log L + 2 * tt_log L by omega,
            pow_add, pow_add, pow_add]; ring
      _ ≤ (2 * ((1 * 1) * (1 / 8 : ℝ))) * P2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul hp12 h28 (by positivity) (by positivity)) (by norm_num)) hP2_nn
      _ = _ := by ring
  linarith [hmono, hexp_eq, hEj, hEs, hEe, hEl, h1t, h2t, h3t, h4t]

/-! ## 2. Odd-`c` Bad-Trajectory Shell Bound, `nBackOfC`, & `InteriorSteps` -/

theorem oddShell_bad_traj_le_odd_c {c : ℕ} (hc_odd : c % 2 = 1) {x Y : ℝ}
    (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    open Classical in
    let B := ⌊x⌋₊; let L := Nat.log 2 B; let M := tM_max L
    (∑ n ∈ (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syrHalvingTupleC c M n)),
        (n : ℝ)⁻¹) / oddShellWeight Y α_stab ≤ 25 * (Real.log x) ^ (-c_stab) := by
  classical
  dsimp only
  set B := ⌊x⌋₊; set L := Nat.log 2 B; set M := tM_max L
  have hx0 : X₀_stab ≤ x := le_trans (X₀_stab_le_X₀_stab_c c) hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi
  have hL_ge : 2 ^ 32 ≤ L := hf.1; have hY_ge2 : 2 ≤ Y := hf.2.2.1; have hgap := hf.2.2.2.1
  have ha_ge1 : 1 ≤ ⌈Y⌉₊ := by exact_mod_cast (by linarith [Nat.le_ceil Y] : (1 : ℝ) ≤ (⌈Y⌉₊ : ℝ))
  have hab : ⌈Y⌉₊ ≤ ⌈Y ^ α_stab⌉₊ := by omega
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY_ge2 (by omega)
  have hbad := oddShell_bad_tuple_weight_le_odd_c (c := c) (a := ⌈Y⌉₊) (b := ⌈Y ^ α_stab⌉₊)
    (m := M) (M_max := M) hc_odd ha_ge1 hab le_rfl (fun l => ¬ TrajTupleGood L l)
  have hexp := geomRealTupleExpect_trajTupleBad_le hL_ge
  have hM27 := M_mul_2732_le hL_ge
  have hsw := oddShellWeight_shell_ge hx0 hY_lo hY_hi
  have hw_ge1 : 1 ≤ oddShellWeight Y α_stab := by
    have hLr : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    linarith [hsw.1]
  have htail := tail_3M_plus_1_div_a_le hx0 hY_lo; dsimp only at htail
  have hhalf_2 : (1 / 2 : ℝ) ^ (2 * tt_log L) ≤ (1 / 2 : ℝ) ^ tt_log L :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hc1 : (M : ℝ) * (27 / 32 : ℝ) ^ M +
      geomRealTupleExpect M (fun l => if ¬ TrajTupleGood L l then 1 else 0) ≤
      2 * (1 / 2 : ℝ) ^ tt_log L := by linarith
  have hc2 : (1 + (M : ℝ) * (27 / 32 : ℝ) ^ M) * ((2 : ℝ) ^ (3 * M + 1) / (⌈Y⌉₊ : ℝ)) ≤
      2 * (1 / 2 : ℝ) ^ tt_log L :=
    mul_le_mul (by linarith [le_trans hM27 (pow_le_one₀ (by norm_num) (by norm_num))])
      htail (by positivity) (by norm_num)
  have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr ha_ge1)).mpr (by exact_mod_cast hab)))
  have hsum_num : ∑ n ∈ (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syrHalvingTupleC c M n)),
      (n : ℝ)⁻¹ ≤ 2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1) := by
    rw [show (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syrHalvingTupleC c M n)) =
        (Finset.Ico ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊).filter (fun n => n % 2 = 1 ∧ ¬ TrajTupleGood L (syrHalvingTupleC c M n)) by
      ext n; unfold oddShell; simp only [Finset.mem_filter]; tauto]
    exact le_trans hbad (by
      linarith [mul_le_mul hc1 (show (1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) ≤
        4 * oddShellWeight Y α_stab by linarith [hsw.2]) hlog_nn (by positivity)])
  have hdiv1 : (2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1)) /
      oddShellWeight Y α_stab ≤ 10 * (1 / 2 : ℝ) ^ tt_log L := by
    rw [div_le_iff₀ hw_pos]
    linarith [mul_le_mul_of_nonneg_left (show 4 * oddShellWeight Y α_stab + 1 ≤ 5 * oddShellWeight Y α_stab by linarith)
      (by positivity : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ tt_log L)]
  have hhp : (1 / 2 : ℝ) ^ tt_log L ≤ (L : ℝ)⁻¹ :=
    le_trans (half_pow_tt_log_le L) (by
      rw [← one_div]; exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < L)) (by linarith))
  have hinvL := inv_L_le_log_pow_neg hx0; dsimp only at hinvL
  have h4_x0 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hlogx_nn : 0 ≤ (Real.log x) ^ (-c_stab) :=
    Real.rpow_nonneg (Real.log_pos (by linarith [X₀_stab_le_X₀_stab_c c])).le _
  exact le_trans (div_le_div_of_nonneg_right hsum_num hw_pos.le) (by linarith)

/-- Odd-`c` backward fine-stage preimage seed `nBackOfC c z_mid m' l₂`. -/
def nBackOfC (c z_mid m' : ℕ) (l₂ : List ℕ) : ℕ :=
  (2 ^ l₂.sum * z_mid - c * syracIterScaledNat l₂.sum l₂) / 3 ^ m'

theorem early_clearance_and_inv_approx_odd_c {c B z m' n : ℕ} {l₁ l₂ : List ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hL : 2 ^ 32 ≤ Nat.log 2 B) (hc_L : 5000 * (Nat.log 2 c + 1) ≤ Nat.log 2 B)
    (hcv : CoarseValidC c B z hc3 l₁) (hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max (Nat.log 2 B))
    (hfg : FineTupleGood (Nat.log 2 B) m' l₂) (hn_pos : 1 ≤ n)
    (hn_tup : (syrHalvingTupleC c m' n).reverse = l₂)
    (hn_iter : (syrOddStepC c)^[m'] n = zMidOfC c (Nat.log 2 B) z l₁) :
    (∀ s < m', B < (syrOddStepC c)^[s] n) ∧
      passOptC c B n = some z ∧
      2 ^ l₂.sum * zMidOfC c (Nat.log 2 B) z l₁ ≤ 2 * 3 ^ m' * n ∧
      3 ^ m' * n ≤ 2 ^ l₂.sum * zMidOfC c (Nat.log 2 B) z l₁ ∧
      0 ≤ (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (zMidOfC c (Nat.log 2 B) z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ∧
      (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (zMidOfC c (Nat.log 2 B) z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ≤
        (1 / 2 : ℝ) ^ (90 * tt_log (Nat.log 2 B)) * (n : ℝ)⁻¹ := by
  set L := Nat.log 2 B; set k_c := tk_coarse L; set z_mid := zMidOfC c L z l₁
  have hzp := coarseValidC_zMid_props hc_odd hc3 hL hc_L hcv
  have hzmid_big : c * 2 ^ (2 * tD0 L + 14) * B ≤ z_mid := hzp.2.2.2.2.2.1
  have hzmid_pos : 1 ≤ z_mid := hzp.1
  have hB_pos : 1 ≤ B := Nat.pos_of_ne_zero (by intro h0; subst h0; exact absurd hL (by decide))
  have hM_le_L : tM_max L ≤ L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
  have hL_pow : L + 2 < 2 ^ tt_log L := by
    dsimp [tt_log]
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) (L + 2))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have htt := tt_log_ge_34 hL
  have hm_pow : m' * 2 ^ tD0 L ≤ 2 ^ (tD0 L + tt_log L) :=
    calc m' * 2 ^ tD0 L ≤ 2 ^ tt_log L * 2 ^ tD0 L := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (tD0 L + tt_log L) := by rw [add_comm, pow_add]
  have hclear : ∀ s < m', B < (syrOddStepC c)^[s] n := fun s hs => by
    let u := m' - s
    have hpg_u := prefixGood_take (u := u) hfg.2.2.2.1
    have hlu_len : (l₂.take u).length = u := List.length_take_of_le (by rw [hfg.1]; omega)
    have hsc_u : syracIterScaledNat (l₂.take u).sum (l₂.take u) ≤ u * 2 ^ tD0 L * 2 ^ (l₂.take u).sum := by
      simpa [hlu_len] using syracIterScaledNat_le_of_prefixGood hpg_u
    have h3u : 3 ^ u ≤ 2 ^ tD0 L * 2 ^ (l₂.take u).sum := by
      have hne : l₂.take u ≠ [] := by intro h0; rw [h0] at hlu_len; simp at hlu_len; omega
      simpa [hlu_len] using pow_le_pow_two_of_prefixGood hpg_u hne
    have hiter_u : (syrOddStepC c)^[u] ((syrOddStepC c)^[s] n) = z_mid := by
      rw [← Function.iterate_add_apply, show u + s = m' by omega, hn_iter]
    have htup_u : (syrHalvingTupleC c u ((syrOddStepC c)^[s] n)).reverse = l₂.take u := by
      rw [syrHalvingTupleC_reverse_sub_take, show s + u = m' by omega, hn_tup]
    have hfwd : 2 ^ (l₂.take u).sum * z_mid =
        3 ^ u * (syrOddStepC c)^[s] n + c * syracIterScaledNat (l₂.take u).sum (l₂.take u) := by
      have h := forward_syracuse_scaled_eq_odd_c c u ((syrOddStepC c)^[s] n) (syrOddStepC_iter_pos hn_pos)
      rw [hiter_u, syracuseTupleCC_eq_mul_syracIterScaledNat_reverse,
        show (syrHalvingTupleC c u ((syrOddStepC c)^[s] n)).sum = (l₂.take u).sum by
          rw [← List.sum_reverse, htup_u], htup_u] at h
      exact h
    have h2sc : 2 * (c * syracIterScaledNat (l₂.take u).sum (l₂.take u)) ≤ 2 ^ (l₂.take u).sum * z_mid := by
      have hu2 : 2 * c * u * 2 ^ tD0 L ≤ z_mid :=
        calc 2 * c * u * 2 ^ tD0 L = c * (2 * (u * 2 ^ tD0 L)) := by ring
          _ ≤ c * (2 * (m' * 2 ^ tD0 L)) :=
              Nat.mul_le_mul_left c (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega : u ≤ m')))
          _ ≤ c * (2 * 2 ^ (tD0 L + tt_log L)) := Nat.mul_le_mul_left c (Nat.mul_le_mul_left 2 hm_pow)
          _ ≤ c * 2 ^ (2 * tD0 L + 14) := Nat.mul_le_mul_left c (by
              rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by dsimp [tD0]; omega))
          _ ≤ c * 2 ^ (2 * tD0 L + 14) * B := Nat.le_mul_of_pos_right _ hB_pos
          _ ≤ z_mid := hzmid_big
      calc 2 * (c * syracIterScaledNat (l₂.take u).sum (l₂.take u))
          ≤ 2 * (c * (u * 2 ^ tD0 L * 2 ^ (l₂.take u).sum)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left c hsc_u)
        _ = (2 * c * u * 2 ^ tD0 L) * 2 ^ (l₂.take u).sum := by ring
        _ ≤ z_mid * 2 ^ (l₂.take u).sum := Nat.mul_le_mul_right _ hu2
        _ = _ := by ring
    have h3uy : 2 ^ (l₂.take u).sum * z_mid ≤ 2 * 3 ^ u * (syrOddStepC c)^[s] n := by
      have hsc_le : c * syracIterScaledNat (l₂.take u).sum (l₂.take u) ≤ 3 ^ u * (syrOddStepC c)^[s] n := by
        have : 2 * (c * syracIterScaledNat (l₂.take u).sum (l₂.take u)) ≤
            3 ^ u * (syrOddStepC c)^[s] n + c * syracIterScaledNat (l₂.take u).sum (l₂.take u) := by
          simpa [hfwd] using h2sc
        rw [two_mul] at this; exact Nat.le_of_add_le_add_right this
      calc 2 ^ (l₂.take u).sum * z_mid
          = 3 ^ u * (syrOddStepC c)^[s] n + c * syracIterScaledNat (l₂.take u).sum (l₂.take u) := hfwd
        _ ≤ 3 ^ u * (syrOddStepC c)^[s] n + 3 ^ u * (syrOddStepC c)^[s] n := Nat.add_le_add_left hsc_le _
        _ = _ := by ring
    have hlt_B : 2 * 3 ^ u * B < 2 ^ (l₂.take u).sum * z_mid :=
      calc 2 * 3 ^ u * B ≤ 2 * (2 ^ tD0 L * 2 ^ (l₂.take u).sum) * B :=
            Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 h3u)
        _ = 2 ^ (tD0 L + 1) * B * 2 ^ (l₂.take u).sum := by rw [pow_succ']; ring
        _ < 2 ^ (2 * tD0 L + 14) * B * 2 ^ (l₂.take u).sum :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
              (Nat.pow_lt_pow_right (by decide) (by omega)) hB_pos) (Nat.pow_pos (by decide))
        _ ≤ (c * 2 ^ (2 * tD0 L + 14) * B) * 2 ^ (l₂.take u).sum :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right B (Nat.le_mul_of_pos_left _ (by omega)))
        _ ≤ z_mid * 2 ^ (l₂.take u).sum := Nat.mul_le_mul_right _ hzmid_big
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt_B h3uy)
  have hpass : passOptC c B n = some z := passOptC_eq_some_of_first (t := m' + k_c)
    (by rw [add_comm, Function.iterate_add_apply, hn_iter, hzp.2.2.2.1]) hcv.2.1 fun s hs => by
      by_cases hsm : s < m'
      · exact hclear s hsm
      · rw [show s = (s - m') + m' by omega, Function.iterate_add_apply, hn_iter]
        exact hcv.2.2.2.2.2.2 (s - m') (by
          show s - m' < tk_coarse (Nat.log 2 B)
          have hk_eq : tk_coarse (Nat.log 2 B) = k_c := rfl
          omega)
  have hfwd0 : 2 ^ l₂.sum * z_mid = 3 ^ m' * n + c * syracIterScaledNat l₂.sum l₂ := by
    have h := forward_syracuse_scaled_eq_odd_c c m' n hn_pos
    rw [hn_iter, syracuseTupleCC_eq_mul_syracIterScaledNat_reverse,
      show (syrHalvingTupleC c m' n).sum = l₂.sum by rw [← List.sum_reverse, hn_tup], hn_tup] at h
    exact h
  have hsc0 : syracIterScaledNat l₂.sum l₂ ≤ m' * 2 ^ tD0 L * 2 ^ l₂.sum := by
    simpa [hfg.1] using syracIterScaledNat_le_of_prefixGood hfg.2.2.2.1
  have h2sc0 : 2 * (c * syracIterScaledNat l₂.sum l₂) ≤ 2 ^ l₂.sum * z_mid := by
    have hm2 : 2 * c * m' * 2 ^ tD0 L ≤ z_mid :=
      calc 2 * c * m' * 2 ^ tD0 L = c * (2 * (m' * 2 ^ tD0 L)) := by ring
        _ ≤ c * (2 * 2 ^ (tD0 L + tt_log L)) := Nat.mul_le_mul_left c (Nat.mul_le_mul_left 2 hm_pow)
        _ ≤ c * 2 ^ (2 * tD0 L + 14) := Nat.mul_le_mul_left c (by
            rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by dsimp [tD0]; omega))
        _ ≤ c * 2 ^ (2 * tD0 L + 14) * B := Nat.le_mul_of_pos_right _ hB_pos
        _ ≤ z_mid := hzmid_big
    calc 2 * (c * syracIterScaledNat l₂.sum l₂) ≤ 2 * (c * (m' * 2 ^ tD0 L * 2 ^ l₂.sum)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left c hsc0)
      _ = (2 * c * m' * 2 ^ tD0 L) * 2 ^ l₂.sum := by ring
      _ ≤ z_mid * 2 ^ l₂.sum := Nat.mul_le_mul_right _ hm2
      _ = _ := by ring
  have h2zm0 : 2 ^ l₂.sum * z_mid ≤ 2 * 3 ^ m' * n := by
    have hsc_le : c * syracIterScaledNat l₂.sum l₂ ≤ 3 ^ m' * n := by
      have : 2 * (c * syracIterScaledNat l₂.sum l₂) ≤ 3 ^ m' * n + c * syracIterScaledNat l₂.sum l₂ := by
        simpa [hfwd0] using h2sc0
      rw [two_mul] at this; exact Nat.le_of_add_le_add_right this
    calc 2 ^ l₂.sum * z_mid = 3 ^ m' * n + c * syracIterScaledNat l₂.sum l₂ := hfwd0
      _ ≤ 3 ^ m' * n + 3 ^ m' * n := Nat.add_le_add_left hsc_le _
      _ = _ := by ring
  have h3mn0 : 3 ^ m' * n ≤ 2 ^ l₂.sum * z_mid := by rw [hfwd0]; exact Nat.le_add_right _ _
  have hz_r : (0 : ℝ) < (z_mid : ℝ) := Nat.cast_pos.mpr hzmid_pos
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h2s : (0 : ℝ) < (2 : ℝ) ^ l₂.sum := by positivity
  have hdiff_eq : (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum =
      ((c * syracIterScaledNat l₂.sum l₂ : ℝ) / ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ))) * (n : ℝ)⁻¹ := by
    have hfr : (2 : ℝ) ^ l₂.sum * (z_mid : ℝ) =
        (3 : ℝ) ^ m' * (n : ℝ) + (c : ℝ) * (syracIterScaledNat l₂.sum l₂ : ℝ) := by exact_mod_cast hfwd0
    rw [one_div, inv_pow]; field_simp [hn_r.ne', hz_r.ne', h2s.ne']; linarith [hfr]
  have h_err : (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ≤
      (1 / 2 : ℝ) ^ (90 * tt_log L) * (n : ℝ)⁻¹ := by
    rw [hdiff_eq]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hrat_r : (c : ℝ) * (m' : ℝ) * (2 : ℝ) ^ tD0 L * (2 : ℝ) ^ (90 * tt_log L) ≤ (z_mid : ℝ) := by
      exact_mod_cast (show c * m' * 2 ^ tD0 L * 2 ^ (90 * tt_log L) ≤ z_mid from
        calc c * m' * 2 ^ tD0 L * 2 ^ (90 * tt_log L)
            = c * (m' * 2 ^ tD0 L * 2 ^ (90 * tt_log L)) := by ring
          _ ≤ c * (2 ^ (tD0 L + tt_log L) * 2 ^ (90 * tt_log L)) :=
              Nat.mul_le_mul_left c (Nat.mul_le_mul_right _ hm_pow)
          _ ≤ c * 2 ^ (2 * tD0 L + 14) := Nat.mul_le_mul_left c (by
              rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by dsimp [tD0]; omega))
          _ ≤ c * 2 ^ (2 * tD0 L + 14) * B := Nat.le_mul_of_pos_right _ hB_pos
          _ ≤ z_mid := hzmid_big)
    have hsc_r : (c : ℝ) * (syracIterScaledNat l₂.sum l₂ : ℝ) ≤
        (c : ℝ) * (m' : ℝ) * (2 : ℝ) ^ tD0 L * (2 : ℝ) ^ l₂.sum := by
      have := mul_le_mul_of_nonneg_left (show (syracIterScaledNat l₂.sum l₂ : ℝ) ≤
          (m' : ℝ) * (2 : ℝ) ^ tD0 L * (2 : ℝ) ^ l₂.sum by exact_mod_cast hsc0) (Nat.cast_nonneg c)
      linarith
    have hcan : (1 / 2 : ℝ) ^ (90 * tt_log L) * (2 : ℝ) ^ (90 * tt_log L) = 1 := by
      rw [← mul_pow]; norm_num
    rw [div_le_iff₀ (mul_pos h2s hz_r)]
    calc (c : ℝ) * (syracIterScaledNat l₂.sum l₂ : ℝ)
        ≤ ((1 / 2 : ℝ) ^ (90 * tt_log L) * (2 : ℝ) ^ (90 * tt_log L)) *
            ((c : ℝ) * (m' : ℝ) * (2 : ℝ) ^ tD0 L * (2 : ℝ) ^ l₂.sum) := by rw [hcan, one_mul]; exact hsc_r
      _ = (1 / 2 : ℝ) ^ (90 * tt_log L) *
            ((2 : ℝ) ^ l₂.sum * ((c : ℝ) * (m' : ℝ) * (2 : ℝ) ^ tD0 L * (2 : ℝ) ^ (90 * tt_log L))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrat_r h2s.le) (by positivity)
  exact ⟨hclear, hpass, h2zm0, h3mn0, by rw [hdiff_eq]; positivity, h_err⟩

def InteriorSteps (a b z_mid L : ℕ) : Finset ℕ :=
  (Finset.Icc (tk_coarse L + 1) (tM_max L - tk_coarse L)).filter
    (fun m' => 3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 2 ^ (2 * m') * z_mid ∧
      2 ^ (2 * m' + tDelta_S L) * z_mid < 3 ^ m' * b)

theorem interiorSteps_range_auto_odd_c {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {x Y : ℝ} (hx : X₀_stab_c c ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    {z m' : ℕ} {l₁ : List ℕ} (hcv : CoarseValidC c ⌊x⌋₊ z hc3 l₁)
    (hlo : 3 ^ m' * 2 ^ (tDelta_S (Nat.log 2 ⌊x⌋₊) + 1) * ⌈Y⌉₊ ≤
      2 ^ (2 * m') * zMidOfC c (Nat.log 2 ⌊x⌋₊) z l₁)
    (hhi : 2 ^ (2 * m' + tDelta_S (Nat.log 2 ⌊x⌋₊)) * zMidOfC c (Nat.log 2 ⌊x⌋₊) z l₁ <
      3 ^ m' * ⌈Y ^ α_stab⌉₊) :
    tk_coarse (Nat.log 2 ⌊x⌋₊) + 1 ≤ m' ∧ m' ≤ tM_max (Nat.log 2 ⌊x⌋₊) - tk_coarse (Nat.log 2 ⌊x⌋₊) := by
  set B := ⌊x⌋₊; set L := Nat.log 2 B; set k_c := tk_coarse L; set M := tM_max L
  set a := ⌈Y⌉₊; set b := ⌈Y ^ α_stab⌉₊; set z_mid := zMidOfC c L z l₁
  have hx0 : X₀_stab ≤ x := le_trans (X₀_stab_le_X₀_stab_c c) hx
  have hf := two_pow_32_shell_facts hx0 hY_lo hY_hi
  obtain ⟨hc_L, hL, _, _⟩ := c_shell_log_facts hx
  have hB : 2 ^ 32 ≤ B := hf.2.1; have hB_pos : 1 ≤ B := by omega
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hB_lt : B < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
  have hzp := coarseValidC_zMid_props hc_odd hc3 hL hc_L hcv
  have hcg := hcv.2.2.2.2.1; have hΔS := tDelta_S_le_div_50 hL; have hΔ1 := tDelta_1_le_div_800 hL
  have hk_le : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
  have hM_ge : 10 * L ≤ 33 * M + 320 := by
    dsimp [M, tM_max]; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
  have hzmid_hi_sq : z_mid ^ 2 ≤ 2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2 := by
    have h3z : (3 ^ k_c * z_mid) ^ 2 ≤ (2 ^ (2 * k_c + tDelta_1 L) * B) ^ 2 :=
      Nat.pow_le_pow_left (le_trans (le_trans (Nat.le_add_right _ _) hzp.2.2.2.2.1.le)
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hcg.2.2.2.2.2) hcv.2.1)) 2
    have hmul : (3 ^ k_c) ^ 2 * z_mid ^ 2 ≤ (3 ^ k_c) ^ 2 * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2) :=
      calc (3 ^ k_c) ^ 2 * z_mid ^ 2 = (3 ^ k_c * z_mid) ^ 2 := (mul_pow _ _ 2).symm
        _ ≤ (2 ^ (2 * k_c)) ^ 2 * 2 ^ (2 * tDelta_1 L) * B ^ 2 := by
            simpa [mul_pow, pow_add, ← pow_mul, mul_comm] using h3z
        _ ≤ ((3 ^ k_c) ^ 2 * 2 ^ (k_c + 1)) * 2 ^ (2 * tDelta_1 L) * B ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (le_trans (nat_two_sq_pow_le k_c) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))))
        _ = (3 ^ k_c) ^ 2 * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2) := by rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (Nat.pow_pos (by decide : 0 < 3)) 2)
  have ha_sq_ge : 2 ^ (L / 50) * B ^ 2 ≤ a ^ 2 := by
    have h4 : (4 : ℝ) ≤ X₀_stab := by
      dsimp [X₀_stab]
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have ha_r : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) ≤ (a : ℝ) :=
      calc (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) = ((2 : ℝ) ^ (L : ℝ)) ^ α_stab := by
            dsimp [α_stab]; rw [Real.rpow_mul (by norm_num)]
        _ ≤ x ^ α_stab := Real.rpow_le_rpow (by positivity)
            (by rw [Real.rpow_natCast]; exact le_trans (by exact_mod_cast h2L) (Nat.floor_le (by linarith)))
            (by norm_num [α_stab])
        _ ≤ (a : ℝ) := le_trans hY_lo (Nat.le_ceil Y)
    have hL50 : ((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ) ≤ 2 * ((L : ℝ) * (51 / 50)) := by
      have : (50 : ℝ) * ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.mul_div_le L 50
      have : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      rw [Nat.cast_add, Nat.cast_one]; linarith
    have ha_sq_r : (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * (B : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 :=
      calc (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * (B : ℝ) ^ 2
          ≤ (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * ((2 : ℝ) ^ ((L + 1 : ℕ) : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by exact_mod_cast hB_lt.le : (B : ℝ) ≤ _) 2) (by positivity)
        _ = (2 : ℝ) ^ (((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; push_cast; ring
        _ ≤ ((2 : ℝ) ^ ((L : ℝ) * (51 / 50))) ^ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hL50).trans_eq
              (by rw [mul_comm 2, Real.rpow_mul (by norm_num), show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast])
        _ ≤ (a : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ha_r 2
    rw [Real.rpow_natCast] at ha_sq_r; exact_mod_cast ha_sq_r
  have hm_lo_ge : k_c + 1 ≤ m' := by
    have hpow2 : (3 ^ m') ^ 2 * (2 ^ (L / 50) * B ^ 2) ≤
        (3 ^ m') ^ 2 * (2 ^ (m' + (k_c + 1 + 2 * tDelta_1 L)) * B ^ 2) :=
      calc (3 ^ m') ^ 2 * (2 ^ (L / 50) * B ^ 2)
          ≤ (3 ^ m' * 2 ^ (tDelta_S L + 1) * a) ^ 2 := by
            rw [mul_pow, mul_pow, show (3 ^ m') ^ 2 * (2 ^ (tDelta_S L + 1)) ^ 2 * a ^ 2 =
                (3 ^ m') ^ 2 * (a ^ 2 * (2 ^ (tDelta_S L + 1)) ^ 2) by ring]
            exact Nat.mul_le_mul_left _ (le_trans ha_sq_ge
              (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pow_pos (by decide : 0 < 2)) 2)))
        _ ≤ (2 ^ (2 * m')) ^ 2 * z_mid ^ 2 := by simpa [mul_pow] using Nat.pow_le_pow_left hlo 2
        _ ≤ ((3 ^ m') ^ 2 * 2 ^ m') * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2) :=
            Nat.mul_le_mul (nat_two_sq_pow_le m') hzmid_hi_sq
        _ = _ := by rw [pow_add]; ring
    have hexp_le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left hpow2
        (pow_pos (Nat.pow_pos (by decide : 0 < 3)) 2)) (pow_pos hB_pos 2))
    have h50 := Nat.lt_div_mul_add (by decide : 0 < 50) (a := L)
    dsimp only [B, L, k_c, M] at *; omega
  have hm_hi_le : m' ≤ M - k_c := by
    have hb_5 : b ^ 5 ≤ 2 ^ (54 * L / 10 + 16) := by
      have hbp : (b : ℝ) ≤ (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1) :=
        calc (b : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ)) := by
              rw [Real.rpow_one]
              exact le_trans hf.2.2.2.2.2.1 (mul_le_mul_of_nonneg_left hf.2.2.2.2.2.2 (by norm_num))
          _ = _ := by rw [← Real.rpow_add (by norm_num)]; ring_nf
      have h5_exp : 5 * ((L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1) ≤ ((54 * L / 10 + 16 : ℕ) : ℝ) := by
        have : (54 * (L : ℝ)) < ((54 * L / 10 : ℕ) : ℝ) * 10 + 10 := by
          exact_mod_cast Nat.lt_div_mul_add (by decide : 0 < 10) (a := 54 * L)
        have : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        rw [Nat.cast_add, Nat.cast_ofNat]; linarith
      have hb_5_r : (b : ℝ) ^ 5 ≤ (2 : ℝ) ^ ((54 * L / 10 + 16 : ℕ) : ℝ) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hbp 5).trans
          (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [Nat.cast_ofNat]; linarith))
      rw [Real.rpow_natCast] at hb_5_r; exact_mod_cast hb_5_r
    have hz_5 : 2 ^ (5 * L) ≤ z_mid ^ 5 := by
      have hL_z : 2 ^ L ≤ z_mid := le_trans h2L
        (le_trans (Nat.le_mul_of_pos_left B (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))) hzp.2.2.2.2.2.1)
      rw [show 2 ^ (5 * L) = (2 ^ L) ^ 5 by rw [← pow_mul, mul_comm L 5]]
      exact Nat.pow_le_pow_left hL_z 5
    have hpow5 : (3 ^ m') ^ 5 * (2 ^ (2 * m') * z_mid ^ 5) < (3 ^ m') ^ 5 * b ^ 5 :=
      calc (3 ^ m') ^ 5 * (2 ^ (2 * m') * z_mid ^ 5)
          = ((3 ^ m') ^ 5 * 2 ^ (2 * m')) * z_mid ^ 5 := by ring
        _ ≤ (2 ^ (2 * m') * z_mid) ^ 5 := by
            rw [mul_pow]; exact Nat.mul_le_mul_right _ (nat_three_pow_five_mul_le m')
        _ ≤ (2 ^ (2 * m' + tDelta_S L) * z_mid) ^ 5 :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))) 5
        _ < (3 ^ m' * b) ^ 5 := Nat.pow_lt_pow_left hhi (by decide)
        _ = _ := mul_pow _ _ 5
    have hlt2 : 2 ^ (2 * m' + 5 * L) < 2 ^ (54 * L / 10 + 16) := by
      rw [pow_add]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hz_5) (lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left hpow5) hb_5)
    have hexp_lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
    have hmul_div := Nat.mul_div_le (54 * L) 10
    dsimp only [B, L, k_c, M] at *; omega
  exact ⟨hm_lo_ge, hm_hi_le⟩

end
end PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore

/- APAF Bioinformatics | OddCFirstPassageBadTrajAndInteriorCore.lean | Approved | 2026-12-26 -/
