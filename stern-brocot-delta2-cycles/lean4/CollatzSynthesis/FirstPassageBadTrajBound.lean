/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseGeomExpectation
import CollatzAnalytic.Section6PrefixInjectivity
import CollatzSynthesis.FirstPassageStabParams
import CollatzSynthesis.FirstPassageShellBadTail
import CollatzSynthesis.FirstPassageNoneTail

/-!
# `CollatzSynthesis.FirstPassageBadTrajBound`
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter CollatzLean CollatzAnalytic
noncomputable section

private theorem geomRealExpect_const (c : ℝ) :
    geomRealExpect (fun _ => c) = c := by
  rw [show (fun _ : ℕ => c) = fun _ => c * 1 by funext _; ring,
    geomRealExpect_mul_left, geomRealExpect_const_one, mul_one]

private theorem geomRealTupleExpect_take_eq (v r : ℕ) (G : List ℕ → ℝ) :
    geomRealTupleExpect (v + r) (fun l => G (l.take v)) = geomRealTupleExpect v G := by
  induction v generalizing r G with
  | zero =>
    simp only [Nat.zero_add, List.take_zero, geomRealTupleExpect]
    rw [show (fun _ : List ℕ => G []) = fun _ => G [] * 1 by funext _; ring,
      geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]
  | succ v ih =>
    rw [Nat.succ_add]
    simp only [geomRealTupleExpect, geomRealExpect]
    congr 1; funext k
    congr 1
    exact ih r (fun l => G ((k + 1) :: l))

private theorem geomRealTupleExpect_drop_eq (u v : ℕ) (G : List ℕ → ℝ) :
    geomRealTupleExpect (u + v) (fun l => G (l.drop u)) = geomRealTupleExpect v G := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.succ_add]
    change geomRealExpect (fun _ => geomRealTupleExpect (u + v) (fun l => G (l.drop u))) =
      geomRealTupleExpect v G
    rw [geomRealExpect_const]
    exact ih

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
        ∑ i ∈ Finset.range m, if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0 := by
    intro l hlen _
    by_cases hg : MaxJumpGood D l
    · simp only [hg, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · simp only [hg, not_false_eq_true, ↓reduceIte]
      dsimp [MaxJumpGood] at hg
      push Not at hg
      obtain ⟨a, ha_mem, ha_gt⟩ := hg
      obtain ⟨i, hi_len, rfl⟩ := List.mem_iff_get.mp ha_mem
      have hi_m : (i : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hget : l.getD (i : ℕ) 0 = l.get i := by
        simp [List.getD_eq_getElem?_getD, i.isLt]
      have ha_ge : D + 1 ≤ l.getD (i : ℕ) 0 := by rw [hget]; exact ha_gt
      calc (1 : ℝ) = if D + 1 ≤ l.getD (i : ℕ) 0 then 1 else 0 := by simp only [ha_ge, ↓reduceIte]
        _ ≤ ∑ j ∈ Finset.range m, if D + 1 ≤ l.getD j 0 then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun j => if D + 1 ≤ l.getD j 0 then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hi_m
  have h01_bd : ∀ l : List ℕ, l.length = m → (∀ c ∈ l, 1 ≤ c) →
      0 ≤ (if ¬ MaxJumpGood D l then (1 : ℝ) else 0) ∧
        (if ¬ MaxJumpGood D l then (1 : ℝ) else 0) ≤ (m : ℝ) := by
    intro l hl hm
    by_cases hm0 : m = 0
    · subst hm0; have : l = [] := List.eq_nil_of_length_eq_zero hl
      subst this; have hg : MaxJumpGood D [] := fun _ h => by simp at h
      simp [hg]
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      split_ifs <;> constructor <;> linarith
  have hsum_bd : ∀ l : List ℕ, l.length = m → (∀ c ∈ l, 1 ≤ c) →
      0 ≤ ∑ i ∈ Finset.range m, (if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) ∧
        (∑ i ∈ Finset.range m, (if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0)) ≤ (m : ℝ) := by
    intro l _ _
    refine ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num, ?_⟩
    calc ∑ i ∈ Finset.range m, (if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0)
        ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = (m : ℝ) := by simp
  have hm_eq := geomRealTupleExpect_mono_of_bd m (m : ℝ) (Nat.cast_nonneg m) _ _ h01_bd hsum_bd h1
  have hfin_eq : geomRealTupleExpect m
      (fun l => ∑ i ∈ Finset.range m, if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.range m, geomRealTupleExpect m (fun l => if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) :=
    geomRealTupleExpect_finset_sum_of_bd (Finset.range m) m 1 (by norm_num) _
      (fun _ _ _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  have hterm : ∀ i ∈ Finset.range m,
      geomRealTupleExpect m (fun l => if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ D := by
    intro i hi
    have hi_m : i < m := Finset.mem_range.mp hi
    have hcongr : geomRealTupleExpect m (fun l => if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) =
        geomRealTupleExpect m (fun l => if D + 1 ≤ ((l.drop i).take 1).headD 0 then (1 : ℝ) else 0) := by
      refine geomRealTupleExpect_congr_len _ _ _ fun l hlen _ => ?_
      have hi_len : i < l.length := by omega
      have hhead : ((l.drop i).take 1).headD 0 = l.getD i 0 := by
        cases hd : l.drop i with
        | nil =>
          have h0 : (l.drop i).length = 0 := by rw [hd]; simp
          rw [List.length_drop] at h0; omega
        | cons a t =>
          simp only [List.take_succ_cons, List.take_zero, List.headD_cons]
          have hget : l.getD i 0 = a := by
            have := List.getElem?_drop (xs := l) (i := i) (j := 0)
            rw [hd] at this
            simp only [add_zero, List.getElem?_cons_zero] at this
            simp [List.getD_eq_getElem?_getD, ← this]
          exact hget.symm
      rw [hhead]
    rw [hcongr, geomRealTupleExpect_take_drop_eq (by omega : i + 1 ≤ m)
      (fun t => if D + 1 ≤ t.headD 0 then (1 : ℝ) else 0)]
    simp only [geomRealTupleExpect, List.headD_cons]
    simpa [Nat.add_sub_cancel] using geomRealExpect_tail_ge (D + 1)
  calc geomRealTupleExpect m (fun l => if ¬ MaxJumpGood D l then (1 : ℝ) else 0)
      ≤ geomRealTupleExpect m (fun l => ∑ i ∈ Finset.range m, if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) := hm_eq
    _ = ∑ i ∈ Finset.range m, geomRealTupleExpect m (fun l => if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) := hfin_eq
    _ ≤ ∑ _i ∈ Finset.range m, (1 / 2 : ℝ) ^ D := Finset.sum_le_sum hterm
    _ = (m : ℝ) * (1 / 2 : ℝ) ^ D := by simp

private theorem exp_dev_two_tDelta_1_le {L t : ℕ} (hL : 2 ^ 32 ≤ L) (ht_lo : 1 ≤ t)
    (ht_hi : t ≤ 2 * tk_coarse L) :
    2 * Real.exp (-(min (((2 * tDelta_1 L : ℕ) : ℝ) ^ 2 / (32 * (t : ℝ))) (((2 * tDelta_1 L : ℕ) : ℝ) / 8))) ≤
      2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := by
  have h34 := tt_log_ge_34 hL
  have hsq := half_L_le_sq_tq_sqrt hL
  have hk_le : 200 * tk_coarse L ≤ L := by dsimp [tk_coarse]; exact Nat.mul_div_le L 200
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_lo
  have ht_le_r : (t : ℝ) ≤ 2 * (tk_coarse L : ℝ) := by exact_mod_cast ht_hi
  have hbranch1 : (96 * (tt_log L : ℝ)) ≤ ((2 * tDelta_1 L : ℕ) : ℝ) ^ 2 / (32 * (t : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hk_r : 200 * (tk_coarse L : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk_le
    have hsq_r : (L : ℝ) ≤ 2 * (tq_sqrt L : ℝ) ^ 2 := by exact_mod_cast hsq
    have h34_r : (34 : ℝ) ≤ (tt_log L : ℝ) := by exact_mod_cast h34
    have hd_eq : ((2 * tDelta_1 L : ℕ) : ℝ) ^ 2 = 4 * (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ^ 2 := by
      dsimp [tDelta_1]; push_cast; ring
    rw [hd_eq]
    nlinarith [sq_nonneg (tq_sqrt L : ℝ), sq_nonneg (tt_log L : ℝ)]
  have hbranch2 : (96 * (tt_log L : ℝ)) ≤ ((2 * tDelta_1 L : ℕ) : ℝ) / 8 := by
    dsimp [tDelta_1]
    have hsq_ge : 2 ^ 16 ≤ tq_sqrt L := by dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
    have hsq_r : (65536 : ℝ) ≤ (tq_sqrt L : ℝ) := by exact_mod_cast hsq_ge
    push_cast
    nlinarith [show (0 : ℝ) ≤ (tt_log L : ℝ) by positivity]
  have hmin : (96 * tt_log L : ℕ) ≤
      min (((2 * tDelta_1 L : ℕ) : ℝ) ^ 2 / (32 * (t : ℝ))) (((2 * tDelta_1 L : ℕ) : ℝ) / 8) := by
    rw [Nat.cast_mul, Nat.cast_ofNat] at hbranch1 hbranch2
    push_cast; exact le_min hbranch1 hbranch2
  have hexp : Real.exp (-(min (((2 * tDelta_1 L : ℕ) : ℝ) ^ 2 / (32 * (t : ℝ))) (((2 * tDelta_1 L : ℕ) : ℝ) / 8))) ≤
      Real.exp (-((96 * tt_log L : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg hmin)
  exact mul_le_mul_of_nonneg_left (le_trans hexp (exp_neg_nat_le_half_pow (96 * tt_log L))) (by norm_num)

private theorem geomRealTupleExpect_coarseTupleBad_le {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    letI : DecidablePred (CoarseTupleGood L) := Classical.decPred _
    geomRealTupleExpect (tk_coarse L) (fun l => if ¬ CoarseTupleGood L l then (1 : ℝ) else 0) ≤
      ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
  classical
  let k_c : ℕ := tk_coarse L
  have hk_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have hsum_le_K : ∀ l : List ℕ, l.length = k_c → l.sum ≤ 2 * k_c + tDelta_1 L → l.sum ≤ tK_sum L := by
    intro l _ hls
    have hΔ1 := tDelta_1_le_div_800 hL
    have hk_le : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
    have hM_ge : 10 * L ≤ 33 * tM_max L + 320 := by
      dsimp [tM_max]; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
    dsimp [tK_sum]; omega
  have himp : ∀ l : List ℕ, l.length = k_c → (∀ a ∈ l, 1 ≤ a) →
      (if ¬ CoarseTupleGood L l then (1 : ℝ) else 0) ≤
        (if ¬ PrefixGood (tD0 L) l then (1 : ℝ) else 0) +
          (if 2 * k_c + tDelta_1 L ≤ l.sum ∨ l.sum + tDelta_1 L ≤ 2 * k_c then (1 : ℝ) else 0) := by
    intro l hlen hpos
    by_cases hcg : CoarseTupleGood L l
    · simp only [hcg, not_true_eq_false, ↓reduceIte]
      exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    · simp only [hcg, not_false_eq_true, ↓reduceIte]
      by_cases hp : PrefixGood (tD0 L) l
      · have hfail : ¬ (2 * k_c ≤ l.sum + tDelta_1 L ∧ l.sum ≤ 2 * k_c + tDelta_1 L) := by
          intro hpair; exact hcg ⟨hlen, hpos, hsum_le_K l hlen hpair.2, hp, hpair⟩
        have hdisj : 2 * k_c + tDelta_1 L ≤ l.sum ∨ l.sum + tDelta_1 L ≤ 2 * k_c := by omega
        simp [hp, hdisj]
      · simp only [hp, not_false_eq_true, ↓reduceIte]
        have hnn : 0 ≤ (if 2 * k_c + tDelta_1 L ≤ l.sum ∨ l.sum + tDelta_1 L ≤ 2 * k_c then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        linarith
  have hmono := geomRealTupleExpect_mono_of_bd k_c 2 (by norm_num) _ _
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun _ _ _ => ⟨add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num),
      by split_ifs <;> norm_num⟩)
    himp
  have hadd := geomRealTupleExpect_add_of_bd k_c 1 (by norm_num)
    (fun l => if ¬ PrefixGood (tD0 L) l then (1 : ℝ) else 0)
    (fun l => if 2 * k_c + tDelta_1 L ≤ l.sum ∨ l.sum + tDelta_1 L ≤ 2 * k_c then (1 : ℝ) else 0)
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  have hpref := geomRealTupleExpect_prefixBad_union k_c (tD0 L)
  have hdev := le_trans (geomRealTupleExpect_dev_two_mul_le k_c (tDelta_1 L) hk_pos)
    (exp_dev_tDelta_1_le hL)
  have hg34 : (3 / 4 : ℝ) ^ tD0 L ≤ (1 / 2 : ℝ) ^ (32 * tt_log L) := by
    dsimp [tD0]; exact geom_34_pow_96_le_half_pow_32 (tt_log L)
  have h96_32 : (1 / 2 : ℝ) ^ (96 * tt_log L) ≤ (1 / 2 : ℝ) ^ (32 * tt_log L) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hk_le_L : (k_c : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (by dsimp [k_c, tk_coarse]; exact Nat.div_le_self L 200)
  calc geomRealTupleExpect k_c (fun l => if ¬ CoarseTupleGood L l then (1 : ℝ) else 0)
      ≤ geomRealTupleExpect k_c (fun l => if ¬ PrefixGood (tD0 L) l then (1 : ℝ) else 0) +
          geomRealTupleExpect k_c (fun l => if 2 * k_c + tDelta_1 L ≤ l.sum ∨ l.sum + tDelta_1 L ≤ 2 * k_c then (1 : ℝ) else 0) := by
        rw [← hadd]; exact hmono
    _ ≤ (k_c : ℝ) * (3 / 4 : ℝ) ^ tD0 L + 2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := add_le_add hpref hdev
    _ ≤ (L : ℝ) * (1 / 2 : ℝ) ^ (32 * tt_log L) + 2 * (1 / 2 : ℝ) ^ (32 * tt_log L) :=
        add_le_add (mul_le_mul hk_le_L hg34 (by positivity) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left h96_32 (by norm_num))
    _ = ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by ring

theorem geomRealTupleExpect_fineTupleBad_le {L m' : ℕ} (hL : 2 ^ 32 ≤ L)
    (hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max L) :
    letI : DecidablePred (FineTupleGood L m') := Classical.decPred _
    geomRealTupleExpect m' (fun l => if ¬ FineTupleGood L m' l then (1 : ℝ) else 0) ≤
      ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
  classical
  have hsum_le_K : ∀ l : List ℕ, l.length = m' → l.sum ≤ 2 * m' + tDelta_S L → l.sum ≤ tK_sum L := by
    intro l _ hls
    have hΔS := tDelta_S_le_div_50 hL
    have hM_ge : 10 * L ≤ 33 * tM_max L + 320 := by
      dsimp [tM_max]; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
    dsimp [tK_sum]; omega
  have himp : ∀ l : List ℕ, l.length = m' → (∀ a ∈ l, 1 ≤ a) →
      (if ¬ FineTupleGood L m' l then (1 : ℝ) else 0) ≤
        (if ¬ PrefixGood (tD0 L) l then (1 : ℝ) else 0) +
          (if 2 * m' + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * m' then (1 : ℝ) else 0) := by
    intro l hlen hpos
    by_cases hfg : FineTupleGood L m' l
    · simp only [hfg, not_true_eq_false, ↓reduceIte]
      exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    · simp only [hfg, not_false_eq_true, ↓reduceIte]
      by_cases hp : PrefixGood (tD0 L) l
      · have hfail : ¬ (2 * m' ≤ l.sum + tDelta_S L ∧ l.sum ≤ 2 * m' + tDelta_S L) := by
          intro hpair; exact hfg ⟨hlen, hpos, hsum_le_K l hlen hpair.2, hp, hpair⟩
        have hdisj : 2 * m' + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * m' := by omega
        simp [hp, hdisj]
      · simp only [hp, not_false_eq_true, ↓reduceIte]
        have hnn : 0 ≤ (if 2 * m' + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * m' then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        linarith
  have hmono := geomRealTupleExpect_mono_of_bd m' 2 (by norm_num) _ _
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun _ _ _ => ⟨add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num),
      by split_ifs <;> norm_num⟩)
    himp
  have hadd := geomRealTupleExpect_add_of_bd m' 1 (by norm_num)
    (fun l => if ¬ PrefixGood (tD0 L) l then (1 : ℝ) else 0)
    (fun l => if 2 * m' + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * m' then (1 : ℝ) else 0)
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  have hpref := geomRealTupleExpect_prefixBad_union m' (tD0 L)
  have hm_pos_r : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm_lo
  have hm_le_M : (m' : ℝ) ≤ (tM_max L : ℝ) := by exact_mod_cast hm_hi
  have hmin_le : min ((tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ))) ((tDelta_S L : ℝ) / 8) ≤
      min ((tDelta_S L : ℝ) ^ 2 / (32 * (m' : ℝ))) ((tDelta_S L : ℝ) / 8) := by
    exact min_le_min_right _ (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hm_le_M (by norm_num)))
  have hexp_m : 2 * Real.exp (-(min ((tDelta_S L : ℝ) ^ 2 / (32 * (m' : ℝ))) ((tDelta_S L : ℝ) / 8))) ≤
      2 * (1 / 2 : ℝ) ^ (96 * tt_log L) :=
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hmin_le)) (by norm_num))
      (exp_dev_tDelta_S_le hL)
  have hdev := le_trans (geomRealTupleExpect_dev_two_mul_le m' (tDelta_S L) hm_lo) hexp_m
  have hg34 : (3 / 4 : ℝ) ^ tD0 L ≤ (1 / 2 : ℝ) ^ (32 * tt_log L) := by
    dsimp [tD0]; exact geom_34_pow_96_le_half_pow_32 (tt_log L)
  have h96_32 : (1 / 2 : ℝ) ^ (96 * tt_log L) ≤ (1 / 2 : ℝ) ^ (32 * tt_log L) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hm_le_L : (m' : ℝ) ≤ (L : ℝ) := by
    have hM_le : tM_max L ≤ L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
    exact_mod_cast le_trans hm_hi hM_le
  calc geomRealTupleExpect m' (fun l => if ¬ FineTupleGood L m' l then (1 : ℝ) else 0)
      ≤ geomRealTupleExpect m' (fun l => if ¬ PrefixGood (tD0 L) l then (1 : ℝ) else 0) +
          geomRealTupleExpect m' (fun l => if 2 * m' + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * m' then (1 : ℝ) else 0) := by
        rw [← hadd]; exact hmono
    _ ≤ (m' : ℝ) * (3 / 4 : ℝ) ^ tD0 L + 2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := add_le_add hpref hdev
    _ ≤ (L : ℝ) * (1 / 2 : ℝ) ^ (32 * tt_log L) + 2 * (1 / 2 : ℝ) ^ (32 * tt_log L) :=
        add_le_add (mul_le_mul hm_le_L hg34 (by positivity) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left h96_32 (by norm_num))
    _ = ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by ring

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
  let M : ℕ := tM_max L
  let k_c : ℕ := tk_coarse L
  have hM_pos : 1 ≤ M := by dsimp [M, tM_max]; omega
  have hM_le_L : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
  have hk_le_M : 2 * k_c ≤ M := by
    have hk_le : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
    have hM_ge : 10 * L ≤ 33 * M + 320 := by
      dsimp [M, tM_max]; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
    omega
  have hsum_le_K : ∀ l : List ℕ, l.sum ≤ 2 * M + tDelta_S L → l.sum ≤ tK_sum L := by
    intro l hls
    have hΔS := tDelta_S_le_div_50 hL
    have hM_ge : 10 * L ≤ 33 * M + 320 := by
      dsimp [M, tM_max]; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
    dsimp [tK_sum, M] at *; omega
  let F_jump : List ℕ → ℝ := fun l => if ¬ MaxJumpGood (tD_jump L) l then 1 else 0
  let F_sum : List ℕ → ℝ := fun l => if 2 * M + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * M then 1 else 0
  let F_early : ℕ → List ℕ → ℝ := fun t l =>
    if 2 * t + 2 * tDelta_1 L ≤ (l.take t).sum ∨ (l.take t).sum + 2 * tDelta_1 L ≤ 2 * t then 1 else 0
  let F_coarse : ℕ → List ℕ → ℝ := fun t l =>
    if ¬ CoarseTupleGood L ((l.drop (t - k_c)).take k_c).reverse then 1 else 0
  let F_fine : ℕ → List ℕ → ℝ := fun t l =>
    if ¬ FineTupleGood L (t - k_c) (l.take (t - k_c)).reverse then 1 else 0
  let S_early := Finset.Icc 1 (2 * k_c)
  let S_late := Finset.Icc (2 * k_c + 1) M
  let F_tot : List ℕ → ℝ := fun l =>
    F_jump l + F_sum l + (∑ t ∈ S_early, F_early t l) + (∑ t ∈ S_late, (F_coarse t l + F_fine t l))
  have hF_le : ∀ l : List ℕ, l.length = M → (∀ a ∈ l, 1 ≤ a) →
      (if ¬ TrajTupleGood L l then (1 : ℝ) else 0) ≤ F_tot l := by
    intro l _ _
    by_cases htg : TrajTupleGood L l
    · simp only [htg, not_true_eq_false, ↓reduceIte]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
      · dsimp [F_jump]; split_ifs <;> norm_num
      · dsimp [F_sum]; split_ifs <;> norm_num
      · exact Finset.sum_nonneg fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num
      · exact Finset.sum_nonneg fun _ _ => add_nonneg (by dsimp [F_coarse]; split_ifs <;> norm_num)
          (by dsimp [F_fine]; split_ifs <;> norm_num)
    · simp only [htg, not_false_eq_true, ↓reduceIte]
      have h0_jump : 0 ≤ F_jump l := by dsimp [F_jump]; split_ifs <;> norm_num
      have h0_sum : 0 ≤ F_sum l := by dsimp [F_sum]; split_ifs <;> norm_num
      have h0_early : 0 ≤ ∑ t ∈ S_early, F_early t l :=
        Finset.sum_nonneg fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num
      have h0_late : 0 ≤ ∑ t ∈ S_late, (F_coarse t l + F_fine t l) :=
        Finset.sum_nonneg fun _ _ => add_nonneg (by dsimp [F_coarse]; split_ifs <;> norm_num)
          (by dsimp [F_fine]; split_ifs <;> norm_num)
      by_cases hj : MaxJumpGood (tD_jump L) l
      · by_cases hs : 2 * M ≤ l.sum + tDelta_S L ∧ l.sum ≤ 2 * M + tDelta_S L
        · by_cases he : ∀ t ∈ S_early, (l.take t).sum ≤ 2 * t + 2 * tDelta_1 L
          · have hlate : ¬ ∀ t ∈ S_late,
                CoarseTupleGood L ((l.drop (t - k_c)).take k_c).reverse ∧
                FineTupleGood L (t - k_c) (l.take (t - k_c)).reverse := by
              intro hl; exact htg ⟨hsum_le_K l hs.2, hj, hs, he, hl⟩
            push Not at hlate
            obtain ⟨t, ht_mem, ht_bad⟩ := hlate
            have h1_cf : 1 ≤ F_coarse t l + F_fine t l := by
              dsimp [F_coarse, F_fine]
              by_cases hc : CoarseTupleGood L ((l.drop (t - k_c)).take k_c).reverse
              · have hf : ¬ FineTupleGood L (t - k_c) (l.take (t - k_c)).reverse := ht_bad hc
                simp [hc, hf]
              · split_ifs <;> norm_num
            have h1_late : 1 ≤ ∑ u ∈ S_late, (F_coarse u l + F_fine u l) :=
              le_trans h1_cf (Finset.single_le_sum (f := fun u => F_coarse u l + F_fine u l)
                (fun _ _ => add_nonneg (by dsimp [F_coarse]; split_ifs <;> norm_num)
                  (by dsimp [F_fine]; split_ifs <;> norm_num)) ht_mem)
            dsimp [F_tot]; linarith
          · push Not at he
            obtain ⟨t, ht_mem, ht_bad⟩ := he
            have h1_e : F_early t l = 1 := by
              have hdisj : 2 * t + 2 * tDelta_1 L ≤ (l.take t).sum ∨ (l.take t).sum + 2 * tDelta_1 L ≤ 2 * t :=
                Or.inl (by omega)
              simp [F_early, hdisj]
            have h1_se : 1 ≤ ∑ u ∈ S_early, F_early u l :=
              le_trans (by linarith) (Finset.single_le_sum (f := fun u => F_early u l)
                (fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num) ht_mem)
            dsimp [F_tot]; linarith
        · have h1_s : F_sum l = 1 := by
            have hdisj : 2 * M + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * M := by omega
            simp [F_sum, hdisj]
          dsimp [F_tot]; linarith
      · have h1_j : F_jump l = 1 := by simp [F_jump, hj]
        dsimp [F_tot]; linarith
  have hB : 0 ≤ (L : ℝ) * 4 + 2 := by positivity
  have hbd_tot : ∀ l : List ℕ, l.length = M → (∀ a ∈ l, 1 ≤ a) → 0 ≤ F_tot l ∧ F_tot l ≤ (L : ℝ) * 4 + 2 := by
    intro l _ _
    have h1 : F_jump l ≤ 1 := by dsimp [F_jump]; split_ifs <;> norm_num
    have h2 : F_sum l ≤ 1 := by dsimp [F_sum]; split_ifs <;> norm_num
    have h3 : ∑ t ∈ S_early, F_early t l ≤ (S_early.card : ℝ) := by
      calc ∑ t ∈ S_early, F_early t l ≤ ∑ _t ∈ S_early, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num
        _ = (S_early.card : ℝ) := by simp
    have h4 : ∑ t ∈ S_late, (F_coarse t l + F_fine t l) ≤ 2 * (S_late.card : ℝ) := by
      calc ∑ t ∈ S_late, (F_coarse t l + F_fine t l) ≤ ∑ _t ∈ S_late, (2 : ℝ) :=
            Finset.sum_le_sum fun _ _ => by dsimp [F_coarse, F_fine]; split_ifs <;> norm_num
        _ = 2 * (S_late.card : ℝ) := by simp [mul_comm]
    have hcard1 : (S_early.card : ℝ) ≤ (L : ℝ) := by
      have : S_early.card ≤ M := by
        calc S_early.card ≤ (2 * k_c) := by simp [S_early]
          _ ≤ M := hk_le_M
      exact_mod_cast le_trans this hM_le_L
    have hcard2 : (S_late.card : ℝ) ≤ (L : ℝ) := by
      have : S_late.card ≤ M := by
        calc S_late.card ≤ M + 1 - (2 * k_c + 1) := by simp [S_late]
          _ ≤ M := by omega
      exact_mod_cast le_trans this hM_le_L
    refine ⟨add_nonneg (add_nonneg (add_nonneg (by dsimp [F_jump]; split_ifs <;> norm_num)
      (by dsimp [F_sum]; split_ifs <;> norm_num))
      (Finset.sum_nonneg fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num))
      (Finset.sum_nonneg fun _ _ => add_nonneg (by dsimp [F_coarse]; split_ifs <;> norm_num)
        (by dsimp [F_fine]; split_ifs <;> norm_num)), ?_⟩
    dsimp [F_tot]; linarith
  have hmono := geomRealTupleExpect_mono_of_bd M ((L : ℝ) * 4 + 2) hB _ _
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> linarith⟩) hbd_tot hF_le
  have hexp_eq : geomRealTupleExpect M F_tot =
      geomRealTupleExpect M F_jump + geomRealTupleExpect M F_sum +
        ∑ t ∈ S_early, geomRealTupleExpect M (F_early t) +
        ∑ t ∈ S_late, (geomRealTupleExpect M (F_coarse t) + geomRealTupleExpect M (F_fine t)) := by
    have hB1 : 0 ≤ max ((1 : ℝ) + 1) ((L : ℝ) * 4) := by positivity
    have hadd1 := geomRealTupleExpect_add_of_bd M ((L : ℝ) * 4 + 2) hB
      (fun l => F_jump l + F_sum l + ∑ t ∈ S_early, F_early t l)
      (fun l => ∑ t ∈ S_late, (F_coarse t l + F_fine t l))
      (fun l _ _ => ⟨add_nonneg (add_nonneg (by dsimp [F_jump]; split_ifs <;> norm_num)
        (by dsimp [F_sum]; split_ifs <;> norm_num))
        (Finset.sum_nonneg fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num),
        by have : (S_early.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by simp [S_early]; omega : S_early.card ≤ L)
           calc F_jump l + F_sum l + ∑ t ∈ S_early, F_early t l
               ≤ 1 + 1 + (S_early.card : ℝ) := by
                 have h1 : F_jump l ≤ 1 := by dsimp [F_jump]; split_ifs <;> norm_num
                 have h2 : F_sum l ≤ 1 := by dsimp [F_sum]; split_ifs <;> norm_num
                 have h3 : ∑ t ∈ S_early, F_early t l ≤ (S_early.card : ℝ) := by
                   calc ∑ t ∈ S_early, F_early t l ≤ ∑ _t ∈ S_early, (1 : ℝ) :=
                         Finset.sum_le_sum fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num
                     _ = (S_early.card : ℝ) := by simp
                 linarith
             _ ≤ (L : ℝ) * 4 + 2 := by linarith⟩)
      (fun l _ _ => ⟨Finset.sum_nonneg fun _ _ => add_nonneg (by dsimp [F_coarse]; split_ifs <;> norm_num)
        (by dsimp [F_fine]; split_ifs <;> norm_num),
        by have : (S_late.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by simp [S_late]; omega : S_late.card ≤ L)
           calc ∑ t ∈ S_late, (F_coarse t l + F_fine t l) ≤ ∑ _t ∈ S_late, (2 : ℝ) :=
                 Finset.sum_le_sum fun _ _ => by dsimp [F_coarse, F_fine]; split_ifs <;> norm_num
             _ = 2 * (S_late.card : ℝ) := by simp [mul_comm]
             _ ≤ (L : ℝ) * 4 + 2 := by linarith⟩)
    have hadd2 := geomRealTupleExpect_add_of_bd M ((L : ℝ) + 2) (by positivity)
      (fun l => F_jump l + F_sum l) (fun l => ∑ t ∈ S_early, F_early t l)
      (fun l _ _ => ⟨add_nonneg (by dsimp [F_jump]; split_ifs <;> norm_num)
        (by dsimp [F_sum]; split_ifs <;> norm_num),
        by have h1 : F_jump l ≤ 1 := by dsimp [F_jump]; split_ifs <;> norm_num
           have h2 : F_sum l ≤ 1 := by dsimp [F_sum]; split_ifs <;> norm_num
           linarith⟩)
      (fun l _ _ => ⟨Finset.sum_nonneg fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num,
        by have : (S_early.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by simp [S_early]; omega : S_early.card ≤ L)
           calc ∑ t ∈ S_early, F_early t l ≤ ∑ _t ∈ S_early, (1 : ℝ) :=
                 Finset.sum_le_sum fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num
             _ = (S_early.card : ℝ) := by simp
             _ ≤ (L : ℝ) + 2 := by linarith⟩)
    have hadd3 := geomRealTupleExpect_add_of_bd M 1 (by norm_num) F_jump F_sum
      (fun _ _ _ => ⟨by dsimp [F_jump]; split_ifs <;> norm_num, by dsimp [F_jump]; split_ifs <;> norm_num⟩)
      (fun _ _ _ => ⟨by dsimp [F_sum]; split_ifs <;> norm_num, by dsimp [F_sum]; split_ifs <;> norm_num⟩)
    have hse := geomRealTupleExpect_finset_sum_of_bd S_early M 1 (by norm_num) F_early
      (fun _ _ _ _ _ => ⟨by dsimp [F_early]; split_ifs <;> norm_num, by dsimp [F_early]; split_ifs <;> norm_num⟩)
    have hsl := geomRealTupleExpect_finset_sum_of_bd S_late M 2 (by norm_num)
      (fun t l => F_coarse t l + F_fine t l)
      (fun _ _ _ _ _ => ⟨add_nonneg (by dsimp [F_coarse]; split_ifs <;> norm_num)
        (by dsimp [F_fine]; split_ifs <;> norm_num),
        by dsimp [F_coarse, F_fine]; split_ifs <;> norm_num⟩)
    have hcf_split : ∀ t ∈ S_late, geomRealTupleExpect M (fun l => F_coarse t l + F_fine t l) =
        geomRealTupleExpect M (F_coarse t) + geomRealTupleExpect M (F_fine t) := by
      intro t _
      exact geomRealTupleExpect_add_of_bd M 1 (by norm_num) (F_coarse t) (F_fine t)
        (fun _ _ _ => ⟨by dsimp [F_coarse]; split_ifs <;> norm_num, by dsimp [F_coarse]; split_ifs <;> norm_num⟩)
        (fun _ _ _ => ⟨by dsimp [F_fine]; split_ifs <;> norm_num, by dsimp [F_fine]; split_ifs <;> norm_num⟩)
    rw [show F_tot = fun l => (F_jump l + F_sum l + ∑ t ∈ S_early, F_early t l) +
        ∑ t ∈ S_late, (F_coarse t l + F_fine t l) from rfl, hadd1, hadd2, hadd3, hse, hsl,
      Finset.sum_congr rfl hcf_split]
  have hE_jump : geomRealTupleExpect M F_jump ≤ (L : ℝ) * (1 / 2 : ℝ) ^ (tD_jump L) :=
    le_trans (geomRealTupleExpect_maxJumpBad_le M (tD_jump L))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hM_le_L) (by positivity))
  have hE_sum : geomRealTupleExpect M F_sum ≤ 2 * (1 / 2 : ℝ) ^ (96 * tt_log L) :=
    le_trans (geomRealTupleExpect_dev_two_mul_le M (tDelta_S L) hM_pos) (exp_dev_tDelta_S_le hL)
  have hE_early : ∑ t ∈ S_early, geomRealTupleExpect M (F_early t) ≤
      2 * (L : ℝ) * (1 / 2 : ℝ) ^ (96 * tt_log L) := by
    have hterm : ∀ t ∈ S_early, geomRealTupleExpect M (F_early t) ≤ 2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := by
      intro t ht
      have htc := Finset.mem_Icc.mp ht
      have heq : geomRealTupleExpect M (F_early t) =
          geomRealTupleExpect t (fun u => if 2 * t + 2 * tDelta_1 L ≤ u.sum ∨ u.sum + 2 * tDelta_1 L ≤ 2 * t then 1 else 0) :=
        geomRealTupleExpect_take_drop_eq (u := 0) (v := t) (by omega)
          (fun u => if 2 * t + 2 * tDelta_1 L ≤ u.sum ∨ u.sum + 2 * tDelta_1 L ≤ 2 * t then 1 else 0)
      rw [heq]
      exact le_trans (geomRealTupleExpect_dev_two_mul_le t (2 * tDelta_1 L) htc.1)
        (exp_dev_two_tDelta_1_le hL htc.1 htc.2)
    have hcard : (S_early.card : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (by simp [S_early]; omega : S_early.card ≤ L)
    calc ∑ t ∈ S_early, geomRealTupleExpect M (F_early t)
        ≤ ∑ _t ∈ S_early, (2 * (1 / 2 : ℝ) ^ (96 * tt_log L)) := Finset.sum_le_sum hterm
      _ = (S_early.card : ℝ) * (2 * (1 / 2 : ℝ) ^ (96 * tt_log L)) := by simp
      _ ≤ (L : ℝ) * (2 * (1 / 2 : ℝ) ^ (96 * tt_log L)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * (L : ℝ) * (1 / 2 : ℝ) ^ (96 * tt_log L) := by ring
  have hE_late : ∑ t ∈ S_late, (geomRealTupleExpect M (F_coarse t) + geomRealTupleExpect M (F_fine t)) ≤
      2 * (L : ℝ) * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
    have hterm : ∀ t ∈ S_late,
        geomRealTupleExpect M (F_coarse t) + geomRealTupleExpect M (F_fine t) ≤
          2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
      intro t ht
      have htc := Finset.mem_Icc.mp ht
      have hc_eq : geomRealTupleExpect M (F_coarse t) =
          geomRealTupleExpect k_c (fun u => if ¬ CoarseTupleGood L u then (1 : ℝ) else 0) := by
        have htd := geomRealTupleExpect_take_drop_eq (u := t - k_c) (v := k_c) (m := M) (by omega)
          (fun u => if ¬ CoarseTupleGood L u.reverse then (1 : ℝ) else 0)
        dsimp [F_coarse]
        rw [htd, ← geomRealTupleExpect_reverse k_c (fun u => if ¬ CoarseTupleGood L u then (1 : ℝ) else 0)
          (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
      have hf_eq : geomRealTupleExpect M (F_fine t) =
          geomRealTupleExpect (t - k_c) (fun u => if ¬ FineTupleGood L (t - k_c) u then (1 : ℝ) else 0) := by
        have htk := geomRealTupleExpect_take_eq (t - k_c) (M - (t - k_c))
          (fun u => if ¬ FineTupleGood L (t - k_c) u.reverse then (1 : ℝ) else 0)
        dsimp [F_fine]
        rw [show M = (t - k_c) + (M - (t - k_c)) by omega, htk,
          ← geomRealTupleExpect_reverse (t - k_c) (fun u => if ¬ FineTupleGood L (t - k_c) u then (1 : ℝ) else 0)
            (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
      rw [hc_eq, hf_eq]
      have hcb := geomRealTupleExpect_coarseTupleBad_le hL
      have hfb := geomRealTupleExpect_fineTupleBad_le hL (m' := t - k_c)
        (by omega) (by omega)
      linarith
    have hcard : (S_late.card : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (by simp [S_late]; omega : S_late.card ≤ L)
    calc ∑ t ∈ S_late, (geomRealTupleExpect M (F_coarse t) + geomRealTupleExpect M (F_fine t))
        ≤ ∑ _t ∈ S_late, (2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L)) := Finset.sum_le_sum hterm
      _ = (S_late.card : ℝ) * (2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L)) := by simp
      _ ≤ (L : ℝ) * (2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * (L : ℝ) * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by ring
  have hhp1 : (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 := by
    have h1 := half_pow_tt_log_le L
    have hL2_nonneg : (0 : ℝ) ≤ (L : ℝ) + 2 := by positivity
    calc (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L
        ≤ (L : ℝ) * (1 / (2 * ((L : ℝ) + 2))) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ (2 * ((L : ℝ) + 2)) * (1 / (2 * ((L : ℝ) + 2))) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 := by field_simp [(show (0 : ℝ) < 2 * ((L : ℝ) + 2) by positivity).ne']
  have hhp2 : ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 := by
    have h1 := half_pow_tt_log_le L
    calc ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L
        ≤ ((L : ℝ) + 2) * (1 / (2 * ((L : ℝ) + 2))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 2 := by field_simp [(show (0 : ℝ) < (L : ℝ) + 2 by positivity).ne']
      _ ≤ 1 := by norm_num
  have htt_ge : 34 ≤ tt_log L := tt_log_ge_34 hL
  have h1_term : (L : ℝ) * (1 / 2 : ℝ) ^ (tD_jump L) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
    have hsplit : (1 / 2 : ℝ) ^ (tD_jump L) =
        (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (17 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
      dsimp [tD_jump]
      rw [show 20 * tt_log L = tt_log L + 17 * tt_log L + 2 * tt_log L by omega, pow_add, pow_add]
    have h17 : (1 / 2 : ℝ) ^ (17 * tt_log L) ≤ (1 / 4 : ℝ) := by
      calc (1 / 2 : ℝ) ^ (17 * tt_log L) ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    rw [hsplit]
    calc (L : ℝ) * ((1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (17 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L))
        = ((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (1 / 2 : ℝ) ^ (17 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
      _ ≤ 1 * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hhp1 h17 (by positivity) (by positivity)) (by positivity)
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
  have h2_term : 2 * (1 / 2 : ℝ) ^ (96 * tt_log L) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
    have hsplit : (1 / 2 : ℝ) ^ (96 * tt_log L) =
        (1 / 2 : ℝ) ^ (94 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
      rw [show 96 * tt_log L = 94 * tt_log L + 2 * tt_log L by omega, pow_add]
    have h94 : (1 / 2 : ℝ) ^ (94 * tt_log L) ≤ (1 / 8 : ℝ) := by
      calc (1 / 2 : ℝ) ^ (94 * tt_log L) ≤ (1 / 2 : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 8 := by norm_num
    rw [hsplit]
    calc 2 * ((1 / 2 : ℝ) ^ (94 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L))
        ≤ 2 * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h94 (by positivity)) (by norm_num)
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
  have h3_term : 2 * (L : ℝ) * (1 / 2 : ℝ) ^ (96 * tt_log L) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
    have hsplit : (1 / 2 : ℝ) ^ (96 * tt_log L) =
        (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (93 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
      rw [show 96 * tt_log L = tt_log L + 93 * tt_log L + 2 * tt_log L by omega, pow_add, pow_add]
    have h93 : (1 / 2 : ℝ) ^ (93 * tt_log L) ≤ (1 / 8 : ℝ) := by
      calc (1 / 2 : ℝ) ^ (93 * tt_log L) ≤ (1 / 2 : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 8 := by norm_num
    rw [hsplit]
    calc 2 * (L : ℝ) * ((1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (93 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L))
        = 2 * ((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (1 / 2 : ℝ) ^ (93 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
      _ ≤ 2 * 1 * (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hhp1 (by norm_num)) h93 (by positivity) (by positivity)) (by positivity)
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
  have h4_term : 2 * (L : ℝ) * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
    have hsplit : (1 / 2 : ℝ) ^ (32 * tt_log L) =
        (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (28 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
      rw [show 32 * tt_log L = tt_log L + tt_log L + 28 * tt_log L + 2 * tt_log L by omega,
        pow_add, pow_add, pow_add]
    have h28 : (1 / 2 : ℝ) ^ (28 * tt_log L) ≤ (1 / 8 : ℝ) := by
      calc (1 / 2 : ℝ) ^ (28 * tt_log L) ≤ (1 / 2 : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 8 := by norm_num
    rw [hsplit]
    calc 2 * (L : ℝ) * ((L : ℝ) + 2) *
          ((1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (28 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L))
        = 2 * (((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L)) *
            (1 / 2 : ℝ) ^ (28 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
      _ ≤ 2 * (1 * 1) * (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul hhp1 hhp2 (by positivity) (by positivity)) (by norm_num)) h28
            (by positivity) (by positivity)) (by positivity)
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
  calc geomRealTupleExpect M (fun l => if ¬ TrajTupleGood L l then (1 : ℝ) else 0)
      ≤ geomRealTupleExpect M F_tot := hmono
    _ ≤ (L : ℝ) * (1 / 2 : ℝ) ^ (tD_jump L) + 2 * (1 / 2 : ℝ) ^ (96 * tt_log L) +
          2 * (L : ℝ) * (1 / 2 : ℝ) ^ (96 * tt_log L) +
          2 * (L : ℝ) * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
        rw [hexp_eq]; linarith [hE_jump, hE_sum, hE_early, hE_late]
    _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) +
          (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
        linarith [h1_term, h2_term, h3_term, h4_term]
    _ = (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring

end
end CollatzSynthesis

/- APAF Bioinformatics | FirstPassageBadTrajBound.lean | Approved | 2026-12-07 -/
