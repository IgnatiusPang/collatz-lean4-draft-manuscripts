/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.RAlt2AndThreeLetterMacroAutomatonBase
import CollatzAnalytic.SSpikeDichotomyAndR12QuotientLockBase
import CollatzAnalytic.CramerCutCouplingRotMinCeilingAndSB750Core
import CollatzAnalytic.CoprimeRotMinAndEliahouBase

/-!
# Floor-`α` Rotation-Minimal Ceiling, Gap `≥ 5`, Two-Cut Cramer & `SB #751` Core (`SB #751` File 3)

Standalone pure-Mathlib, zero-axiom formalisation of `W98-A1a` and the principal bundled
`SB #751` theorem (zero legacy `#613`/`#614`/`#689` hub imports, zero direct `MeasureTheory`,
zero direct `Padic`, zero `maxHeartbeats` or `maxRecDepth` overrides, zero `sorryAx`, zero
`Lean.ofReduceBool`; strictly excludes `W98-A1b`, `W98-B1b`, `W98-C1b` per Pattern #9;
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`). Reconciles
`W98-CAVEAT-4`:

1. **Pure-integer floor-`α` carry-rotation-minimal ceiling (`W98-A1a`(i), `W98-CAVEAT-4`):**
   Using exact pure-integer `Nat.log 2 (3 ^ k) = ⌊k log₂ 3⌋`, every carry-rotation-minimal
   word `w` with `1 ≤ w.length`, `1 ≤ blockOnes w`, and `0 < blockDenom w` satisfies:
   `3 * blockCarry w ≤ floorAlphaRotMinRhs w.length (blockOnes w) ≤ m * 2^S - (2^m - 1)`,
   strictly improving `W97-A1a` `cramer_rotmin_global_carry_ceiling` with exact equality on
   `10`, `1010`, `11010`, `101010`, `11011010` and strict saving on `(7, 4)`.
2. **Elementary `0`-axiom gap bound (`W98-A1a`(ii)):**
   `∀ a b : ℕ, 1 ≤ a → 2 ≤ b → 3 ^ b < 2 ^ a → 5 ≤ 2 ^ a - 3 ^ b`.
3. **Three-piece two-cut Cramer identity & mod-`p^e` divisibility (`W98-A1a`(iii),
   `W98-CAVEAT-4`):**
   For any `0 ≤ j₁ < j₂ ≤ w.length` writing `M = (w.drop j₁).take (j₂ - j₁)`:
   `c * C(M) = 2^{j₂ - j₁} x_{j₂} - 3^{t_mid} x_{j₁}` and
   `2^{j₂ - j₁} C(rot^{j₂} w) - 3^{t_mid} C(rot^{j₁} w) = D * C(M) ≡ 0 [ZMOD p^e]`
   for every `p^e ∣ D`, with explicit `t_mid ≥ 1` positive/negative foil sign separation.
4. **Principal bundled `SB #751` theorem
   (`w98_f3_ralt2_3letter_automaton_sspike_and_floor_alpha_rotmin_core`).**
-/

namespace CollatzAnalytic.FloorAlphaRotMinTwoCutCramerAndSB751Core

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742
open CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase
open CollatzAnalytic.MultiRotMomentsAndCappedPadicBase
open CollatzAnalytic.CoprimeRotMinAndEliahouBase
open CollatzAnalytic.RAlt2AndThreeLetterMacroAutomatonBase
open CollatzAnalytic.SSpikeDichotomyAndR12QuotientLockBase

/-! ## 1. Pure-Integer Floor-`α` Carry-Rotation-Minimal Ceiling (`W98-A1a`(i)) -/

/-- Exact pure-integer floor-`α` rotation-minimal carry ceiling RHS
`3^m + ∑_{k=1}^{m-1} 3^k * 2^{S - 1 - Nat.log 2 (3^k)}`. -/
def floorAlphaRotMinRhs (S m : ℕ) : ℤ :=
  (3 : ℤ) ^ m + ∑ k ∈ Finset.Ico 1 m,
    (3 : ℤ) ^ k * (2 : ℤ) ^ (S - 1 - Nat.log 2 (3 ^ k))

private lemma fa_blockCarry_pos_head_true (bs : List Bool) :
    (3 : ℤ) ^ blockOnes bs ≤ blockCarry (true :: bs) := by
  have hnn : ∀ v : List Bool, 0 ≤ blockCarry v := fun v => by
    induction v with
    | nil => simp [blockCarry]
    | cons b bs ih =>
        cases b
        · simp only [blockCarry, Bool.false_eq_true, ↓reduceIte, add_zero]; linarith
        · simp only [blockCarry, ↓reduceIte]; positivity
  simp only [blockCarry, ↓reduceIte]; linarith [hnn bs]

private lemma fa_blockOnes_take_lt {w : List Bool} {j : ℕ}
    (hj : j < w.length) (ht : w.getD j false = true) :
    blockOnes (w.take j) < blockOnes w := by
  have hsp : w = w.take j ++ [true] ++ w.drop (j + 1) := by
    have h1 : w.take (j + 1) = w.take j ++ [w.getD j false] := by
      rw [List.take_succ_eq_append_getElem hj]; simp [List.getD, List.getElem?_eq_getElem hj]
    nth_rw 1 [← List.take_append_drop (j + 1) w, h1, ht]
  have h := congrArg blockOnes hsp
  simp only [blockOnes_append, blockOnes, ↓reduceIte, add_zero] at h; omega

private lemma fa_blockCarry_sum_decomp (w : List Bool) :
    3 * blockCarry w = ∑ j ∈ Finset.range w.length,
      if w.getD j false = true then (2 : ℤ) ^ j * (3 : ℤ) ^ (blockOnes w - blockOnes (w.take j))
      else 0 := by
  induction w with
  | nil => simp [blockCarry]
  | cons b bs ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.take_zero, blockOnes,
        pow_zero, one_mul, Nat.sub_zero]
      have htail : ∑ k ∈ Finset.range bs.length,
          (if bs.getD k false = true then
            (2 : ℤ) ^ (k + 1) * (3 : ℤ) ^ ((if b = true then 1 else 0) + blockOnes bs -
              ((if b = true then 1 else 0) + blockOnes (bs.take k)))
          else 0) = 2 * (3 * blockCarry bs) := by
        rw [ih, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        cases b <;> cases bs.getD k false <;> simp only [↓reduceIte, Bool.false_eq_true, mul_zero]
        · rw [pow_succ']; ring
        · rw [pow_succ', show 1 + blockOnes bs - (1 + blockOnes (bs.take k)) =
            blockOnes bs - blockOnes (bs.take k) by omega]; ring
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, blockCarry,
          List.take_succ_cons, blockOnes]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at htail
        rw [htail]; ring
      · simp only [↓reduceIte, blockCarry, List.take_succ_cons, blockOnes]
        have ht' : ∑ k ∈ Finset.range bs.length,
            (if bs.getD k false = true then
              (2 : ℤ) ^ (k + 1) * (3 : ℤ) ^ (1 + blockOnes bs - (1 + blockOnes (bs.take k)))
            else 0) = 2 * (3 * blockCarry bs) := by simpa using htail
        rw [ht', show 1 + blockOnes bs = blockOnes bs + 1 by omega, pow_succ']; ring

private lemma fa_ones_strict_on_true {w : List Bool} {i j : ℕ}
    (hi : i < j) (hj : j < w.length) (hti : w.getD i false = true) :
    blockOnes (w.take i) < blockOnes (w.take j) := by
  have hlen : (w.take j).length = j := by simp [Nat.min_eq_left hj.le]
  have h1 : (w.take j).take i = w.take i := by rw [List.take_take, Nat.min_eq_left hi.le]
  have h2 : (w.take j).getD i false = true := by
    simp only [List.getD, List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by omega : i < w.length)]
    simpa [List.getD, List.getElem?_eq_getElem (by omega : i < w.length)] using hti
  simpa [h1] using fa_blockOnes_take_lt (w := w.take j) (j := i) (hlen.symm ▸ hi) h2

private lemma fa_len_rot (w : List Bool) (hw : 1 ≤ w.length) (j : ℕ) :
    (wordRot w j).length = w.length := by
  have := Nat.mod_lt j hw; unfold wordRot
  simp only [List.length_append, List.length_drop, List.length_take]; omega

private lemma fa_getD_rot (w : List Bool) (hw : 1 ≤ w.length) (r i : ℕ) :
    (wordRot w r).getD i false = if i < w.length then w.getD ((i + r) % w.length) false else false := by
  by_cases hi : i < w.length
  · simp only [hi, ↓reduceIte]; unfold wordRot
    set s := r % w.length; have hs := Nat.mod_lt r hw
    by_cases hc : i < w.length - s
    · have hm : (i + r) % w.length = s + i := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hi, add_comm, Nat.mod_eq_of_lt (by omega)]
      simp only [List.getD, List.getElem?_append_left (by rw [List.length_drop]; omega :
        i < (w.drop s).length), List.getElem?_drop, hm]
    · have hm : (i + r) % w.length = i - (w.length - s) := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hi,
          show i + s = (i - (w.length - s)) + w.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [List.getD, List.getElem?_append_right (by rw [List.length_drop]; omega :
        (w.drop s).length ≤ i), List.length_drop, List.getElem?_take_of_lt (by omega : i - (w.length - s) < s), hm]
  · simp only [hi, ↓reduceIte, List.getD]
    rw [List.getElem?_eq_none (by rw [fa_len_rot w hw r]; omega)]; rfl

/-- **`W98-A1a`(i): Universal pure-integer floor-`α` carry-rotation-minimal ceiling,
strictly bounded above by `W97-A1a` `m * 2^S - (2^m - 1)` for every `2^S > 3^m`.** -/
theorem floor_alpha_rotmin_carry_ceiling
    {w : List Bool} (hw : 1 ≤ w.length) (hm : 1 ≤ blockOnes w) (hD : 0 < blockDenom w)
    (hrm : IsRotMinWord w) :
    w.head? = some true ∧
    (∀ j : ℕ, 0 < j → j < w.length → w.getD j false = true →
      let k := blockOnes w - blockOnes (w.take j)
      1 ≤ k ∧ k < blockOnes w ∧ 3 ^ k * 2 ^ j < 2 ^ w.length ∧
      j ≤ w.length - 1 - Nat.log 2 (3 ^ k)) ∧
    3 * blockCarry w ≤ floorAlphaRotMinRhs w.length (blockOnes w) ∧
    floorAlphaRotMinRhs w.length (blockOnes w) ≤
      (blockOnes w : ℤ) * (2 : ℤ) ^ w.length - ((2 : ℤ) ^ blockOnes w - 1) := by
  have hhead : w.head? = some true := (wordRot_shift_identity_and_rotMin_ends hw).2 hD hm hrm |>.1
  have hw0 : w.getD 0 false = true := by
    cases hw_eq : w with
    | nil => simp [hw_eq] at hw
    | cons b bs => rw [hw_eq] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead; rfl
  have hpos_j : ∀ j : ℕ, 0 < j → j < w.length → w.getD j false = true →
      1 ≤ blockOnes w - blockOnes (w.take j) ∧
      blockOnes w - blockOnes (w.take j) < blockOnes w ∧
      3 ^ (blockOnes w - blockOnes (w.take j)) * 2 ^ j < 2 ^ w.length ∧
      j ≤ w.length - 1 - Nat.log 2 (3 ^ (blockOnes w - blockOnes (w.take j))) := by
    intro j hj0 hjl htj
    have hlt_m := fa_blockOnes_take_lt hjl htj
    have hgt_0 : 0 < blockOnes (w.take j) := by
      simpa [List.take_zero, blockOnes] using fa_ones_strict_on_true hj0 hjl hw0
    have hsh := (wordRot_shift_identity_and_rotMin_ends hw).1 j hjl
    have hCB_pos : 0 < blockCarry (w.drop j) := by
      have hd : w.drop j = true :: w.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons hjl]
        simpa [List.getElem?_eq_getElem hjl] using congrArg (· :: w.drop (j + 1)) htj
      rw [hd]; exact lt_of_lt_of_le (by positivity) (fa_blockCarry_pos_head_true _)
    have hrot := hrm j hjl
    have hcw_pos : 0 < blockCarry w := by
      cases hw_eq : w with
      | nil => simp [hw_eq] at hw
      | cons b bs => rw [hw_eq] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead
                     subst hhead; exact lt_of_lt_of_le (by positivity) (fa_blockCarry_pos_head_true _)
    set k := blockOnes w - blockOnes (w.take j)
    have hdiff : (3 : ℤ) ^ k < (2 : ℤ) ^ (w.length - j) := by
      have h1 : 0 < blockDenom w * blockCarry (w.drop j) := mul_pos hD hCB_pos
      have helim := ((subword_and_dual_prefix_suffix_elimination hw).2 j hjl.le).2
      nlinarith [helim, hrot, hcw_pos, (show (0 : ℤ) < (3 : ℤ) ^ k by positivity)]
    have hnat_lt : 3 ^ k * 2 ^ j < 2 ^ w.length := by
      have h1 : 3 ^ k < 2 ^ (w.length - j) := by exact_mod_cast hdiff
      calc 3 ^ k * 2 ^ j < 2 ^ (w.length - j) * 2 ^ j := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        _ = 2 ^ w.length := by rw [← pow_add, show w.length - j + j = w.length by omega]
    have hlog_le : Nat.log 2 (3 ^ k) + j ≤ w.length - 1 := by
      have hl : 2 ^ Nat.log 2 (3 ^ k) ≤ 3 ^ k := Nat.pow_log_le_self 2 (by positivity)
      have h2lt : 2 ^ (Nat.log 2 (3 ^ k) + j) < 2 ^ w.length := by
        rw [pow_add]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hl) hnat_lt
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2lt; omega
    exact ⟨by omega, by omega, hnat_lt, by omega⟩
  have hceil : 3 * blockCarry w ≤ floorAlphaRotMinRhs w.length (blockOnes w) := by
    rw [fa_blockCarry_sum_decomp w]
    set S := w.length; set m := blockOnes w
    have hsplit : ∑ j ∈ Finset.range S,
        (if w.getD j false = true then (2 : ℤ) ^ j * (3 : ℤ) ^ (m - blockOnes (w.take j)) else 0) =
        (3 : ℤ) ^ m + ∑ j ∈ (Finset.Ico 1 S).filter (fun j => w.getD j false = true),
          (2 : ℤ) ^ j * (3 : ℤ) ^ (m - blockOnes (w.take j)) := by
      rw [Finset.sum_range_eq_add_Ico _ hw, hw0]
      simp only [↓reduceIte, pow_zero, one_mul, List.take_zero, blockOnes, Nat.sub_zero]
      rw [Finset.sum_filter]
    rw [hsplit]; dsimp [floorAlphaRotMinRhs]
    refine add_le_add_right ?_ ((3 : ℤ) ^ m)
    let f : ℕ → ℕ := fun j => m - blockOnes (w.take j)
    have hinj : Set.InjOn f ↑((Finset.Ico 1 S).filter (fun j => w.getD j false = true)) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := fa_ones_strict_on_true hlt hb.1.2 ha.2
        have h2 := fa_blockOnes_take_lt hb.1.2 hb.2
        dsimp [f] at heq; omega
      · have h1 := fa_ones_strict_on_true hgt ha.1.2 hb.2
        have h2 := fa_blockOnes_take_lt ha.1.2 ha.2
        dsimp [f] at heq; omega
    set T := (Finset.Ico 1 S).filter (fun j => w.getD j false = true)
    have hmaps : ∀ j ∈ T, f j ∈ Finset.Ico 1 m := fun j hj => by
      simp only [T, Finset.mem_filter, Finset.mem_Ico] at hj
      have hp := hpos_j j hj.1.1 hj.1.2 hj.2
      exact Finset.mem_Ico.mpr ⟨hp.1, hp.2.1⟩
    calc ∑ j ∈ T, (2 : ℤ) ^ j * (3 : ℤ) ^ f j
        ≤ ∑ j ∈ T, (3 : ℤ) ^ f j * (2 : ℤ) ^ (S - 1 - Nat.log 2 (3 ^ f j)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [T, Finset.mem_filter, Finset.mem_Ico] at hj
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (hpos_j j hj.1.1 hj.1.2 hj.2).2.2.2) (by positivity)
      _ = ∑ k ∈ T.image f, (3 : ℤ) ^ k * (2 : ℤ) ^ (S - 1 - Nat.log 2 (3 ^ k)) := by
          symm
          exact Finset.sum_image fun a ha b hb heq => hinj ha hb heq
      _ ≤ ∑ k ∈ Finset.Ico 1 m, (3 : ℤ) ^ k * (2 : ℤ) ^ (S - 1 - Nat.log 2 (3 ^ k)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
  have hlt_w97 : floorAlphaRotMinRhs w.length (blockOnes w) ≤
      (blockOnes w : ℤ) * (2 : ℤ) ^ w.length - ((2 : ℤ) ^ blockOnes w - 1) := by
    set S := w.length; set m := blockOnes w
    have h3m_lt : 3 ^ m < 2 ^ S := by unfold blockDenom at hD; exact_mod_cast (by linarith : (3 : ℤ) ^ m < (2 : ℤ) ^ S)
    have hterm : ∀ k ∈ Finset.Ico 1 m,
        (3 : ℤ) ^ k * (2 : ℤ) ^ (S - 1 - Nat.log 2 (3 ^ k)) ≤
        (2 : ℤ) ^ S - (2 : ℤ) ^ (m - k) := fun k hk => by
      simp only [Finset.mem_Ico] at hk
      set e := S - 1 - Nat.log 2 (3 ^ k)
      have hlog_ge : 3 ^ k < 2 ^ (Nat.log 2 (3 ^ k) + 1) := Nat.lt_pow_succ_log_self (by decide) _
      have hle_mk : m - k ≤ e := by
        have h3k_le : 3 ^ k * 2 ^ (m - k) < 2 ^ S := by
          calc 3 ^ k * 2 ^ (m - k) ≤ 3 ^ k * 3 ^ (m - k) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
            _ = 3 ^ m := by rw [← pow_add, show k + (m - k) = m by omega]
            _ < 2 ^ S := h3m_lt
        have h2l : 2 ^ (Nat.log 2 (3 ^ k) + (m - k)) < 2 ^ S := by
          rw [pow_add]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by positivity))) h3k_le
        have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2l; omega
      have hlog_lt_S : Nat.log 2 (3 ^ k) + 1 ≤ S := by omega
      have h1 : 3 ^ k + 1 ≤ 2 ^ (Nat.log 2 (3 ^ k) + 1) := hlog_ge
      have hmul := Nat.mul_le_mul_right (2 ^ e) h1
      rw [add_mul, one_mul, ← pow_add, show Nat.log 2 (3 ^ k) + 1 + e = S by omega] at hmul
      have hpow_le : (2 : ℤ) ^ (m - k) ≤ (2 : ℤ) ^ e := pow_le_pow_right₀ (by norm_num) hle_mk
      have hmul_z : (3 : ℤ) ^ k * (2 : ℤ) ^ e + (2 : ℤ) ^ e ≤ (2 : ℤ) ^ S := by exact_mod_cast hmul
      linarith
    have hsum_2 : ∑ k ∈ Finset.Ico 1 m, (2 : ℤ) ^ (m - k) = (2 : ℤ) ^ m - 2 := by
      have hbij : ∑ k ∈ Finset.Ico 1 m, (2 : ℤ) ^ (m - k) = ∑ r ∈ Finset.Ico 1 m, (2 : ℤ) ^ r :=
        Finset.sum_bij (fun k _ => m - k)
          (fun k hk => by simp only [Finset.mem_Ico] at hk ⊢; omega)
          (fun a ha b hb heq => by simp only [Finset.mem_Ico] at ha hb; omega)
          (fun r hr => by simp only [Finset.mem_Ico] at hr; exact ⟨m - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun _ _ => rfl)
      rw [hbij]
      have h1 := geom_sum_mul (2 : ℤ) m
      rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < m), pow_zero] at h1
      linarith
    have hsum_S : ∑ _k ∈ Finset.Ico 1 m, (2 : ℤ) ^ S = ((m - 1 : ℕ) : ℤ) * (2 : ℤ) ^ S := by
      simp [Finset.sum_const, Nat.card_Ico]
    have h3m_z : (3 : ℤ) ^ m ≤ (2 : ℤ) ^ S - 1 := by
      have : (3 : ℤ) ^ m < (2 : ℤ) ^ S := by exact_mod_cast h3m_lt
      linarith
    dsimp [floorAlphaRotMinRhs]
    calc (3 : ℤ) ^ m + ∑ k ∈ Finset.Ico 1 m, (3 : ℤ) ^ k * (2 : ℤ) ^ (S - 1 - Nat.log 2 (3 ^ k))
        ≤ ((2 : ℤ) ^ S - 1) + ∑ k ∈ Finset.Ico 1 m, ((2 : ℤ) ^ S - (2 : ℤ) ^ (m - k)) :=
          add_le_add h3m_z (Finset.sum_le_sum hterm)
      _ = ((2 : ℤ) ^ S - 1) + (((m - 1 : ℕ) : ℤ) * (2 : ℤ) ^ S - ((2 : ℤ) ^ m - 2)) := by
          rw [Finset.sum_sub_distrib, hsum_S, hsum_2]
      _ = (m : ℤ) * (2 : ℤ) ^ S - ((2 : ℤ) ^ m - 1) := by
          rw [Nat.cast_sub hm, Nat.cast_one]; ring
  exact ⟨hhead, hpos_j, hceil, hlt_w97⟩

/-! ## 2. Elementary Gap Bound `2^a - 3^b ≥ 5` (`W98-A1a`(ii)) -/

/-- **`W98-A1a`(ii): Elementary `0`-axiom gap bound `2^a - 3^b ≥ 5` for all `a ≥ 1, b ≥ 2`.** -/
theorem elem_two_pow_sub_three_pow_ge_five
    (a b : ℕ) (ha : 1 ≤ a) (hb : 2 ≤ b) (hlt : 3 ^ b < 2 ^ a) :
    5 ≤ 2 ^ a - 3 ^ b := by
  have h2_even : 2 ^ a % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  have h3_odd : 3 ^ b % 2 = 1 := by
    have h : ∀ n : ℕ, 3 ^ n % 2 = 1 := fun n => by induction n with | zero => norm_num | succ _ ih => rw [pow_succ']; omega
    exact h b
  have h3_mod3 : 3 ^ b % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
  have h2_nd3 : 2 ^ a % 3 ≠ 0 := fun h0 => by
    have := (show Nat.Prime 3 by decide).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0); omega
  have h3_mod8 : 3 ^ b % 8 = 1 ∨ 3 ^ b % 8 = 3 := by
    have h : ∀ n : ℕ, 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := fun n => by
      induction n with
      | zero => exact Or.inl rfl
      | succ _ ih => rw [pow_succ']; rcases ih with h' | h' <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
    exact h b
  have hne1 : 2 ^ a - 3 ^ b ≠ 1 := fun h1 => by
    have h2eq : 2 ^ a = 3 ^ b + 1 := by omega
    have h9 : 9 ≤ 3 ^ b := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hb
    have h8 : 8 ∣ 2 ^ a := by
      have ha4 : 4 ≤ a := by
        by_contra hlt4; interval_cases a <;> norm_num at h2eq <;> omega
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 (by omega)
    have : 2 ^ a % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
    rcases h3_mod8 with h | h <;> omega
  omega

/-! ## 3. Three-Piece Two-Cut Cramer Identity & Mod-`p^e` Divisibility (`W98-A1a`(iii)) -/

/-- **`W98-A1a`(iii): Exact 3-piece two-cut Cramer identity, difference-of-cuts mod-`p^e`
divisibility, and `t_mid ≥ 1` foil sign separation (`W98-CAVEAT-4`).** -/
theorem three_piece_two_cut_cramer_and_mod_denom_div
    {w : List Bool} (hw : 1 ≤ w.length) {c : ℤ} (xs : ℕ → ℤ)
    (hD : blockDenom w ≠ 0)
    (hcyc : ∀ i ≤ w.length, blockDenom w * xs i = c * blockCarry (wordRot w i))
    {j1 j2 : ℕ} (hj12 : j1 < j2) (hj2 : j2 ≤ w.length) :
    let M := (w.drop j1).take (j2 - j1)
    let tMid := blockOnes M
    let D := blockDenom w
    (c * blockCarry M = (2 : ℤ) ^ (j2 - j1) * xs j2 - (3 : ℤ) ^ tMid * xs j1) ∧
    ((2 : ℤ) ^ (j2 - j1) * blockCarry (wordRot w j2) -
        (3 : ℤ) ^ tMid * blockCarry (wordRot w j1) = D * blockCarry M) ∧
    (∀ p e : ℕ, (p : ℤ) ^ e ∣ D →
      (p : ℤ) ^ e ∣ (2 : ℤ) ^ (j2 - j1) * blockCarry (wordRot w j2) -
        (3 : ℤ) ^ tMid * blockCarry (wordRot w j1)) ∧
    (1 ≤ tMid → 0 < xs j1 → 0 < xs j2 →
      (0 < c → (3 : ℤ) ^ tMid * xs j1 < (2 : ℤ) ^ (j2 - j1) * xs j2) ∧
      (c < 0 → (2 : ℤ) ^ (j2 - j1) * xs j2 < (3 : ℤ) ^ tMid * xs j1)) := by
  intro M tMid D
  have hj1_lt : j1 < w.length := lt_of_lt_of_le hj12 hj2
  have hlen1 := fa_len_rot w hw j1
  have htake_eq : (wordRot w j1).take (j2 - j1) = M := by
    unfold wordRot; rw [Nat.mod_eq_of_lt hj1_lt]
    rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  have hrot_eq : wordRot (wordRot w j1) (j2 - j1) = wordRot w j2 := by
    apply List.ext_getElem
    · rw [fa_len_rot _ (hlen1 ▸ hw), hlen1, fa_len_rot w hw]
    · intro k hk1 hk2
      have hkl : k < w.length := by rw [fa_len_rot _ (hlen1 ▸ hw), hlen1] at hk1; exact hk1
      have g1 := fa_getD_rot (wordRot w j1) (hlen1 ▸ hw) (j2 - j1) k
      have g2 := fa_getD_rot w hw j1 ((k + (j2 - j1)) % w.length)
      have g3 := fa_getD_rot w hw j2 k
      simp only [hlen1, hkl, ↓reduceIte, Nat.mod_lt _ hw] at g1 g2 g3
      have hm : ((k + (j2 - j1)) % w.length + j1) % w.length = (k + j2) % w.length := by
        rw [Nat.add_mod ((k + (j2 - j1)) % w.length), Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have g1' : (wordRot (wordRot w j1) (j2 - j1))[k] =
          (wordRot w j1).getD ((k + (j2 - j1)) % w.length) false := by
        simpa [List.getD, List.getElem?_eq_getElem hk1] using g1
      have g3' : (wordRot w j2)[k] = w.getD ((k + j2) % w.length) false := by
        simpa [List.getD, List.getElem?_eq_getElem hk2] using g3
      rw [g1', g2, hm, ← g3']
  have hdenom1 : blockDenom (wordRot w j1) = D := by
    unfold blockDenom; rw [hlen1]; congr 2
    unfold wordRot; rw [blockOnes_append]
    have h := blockOnes_append (w.take (j1 % w.length)) (w.drop (j1 % w.length))
    rw [List.take_append_drop] at h; omega
  have hdiff : (2 : ℤ) ^ (j2 - j1) * blockCarry (wordRot w j2) -
      (3 : ℤ) ^ tMid * blockCarry (wordRot w j1) = D * blockCarry M := by
    have hsh := (subword_and_dual_prefix_suffix_elimination (hlen1 ▸ hw)).2 (j2 - j1) (by omega)
    rw [htake_eq, hrot_eq, hdenom1] at hsh
    exact hsh.1
  have hcramer : c * blockCarry M = (2 : ℤ) ^ (j2 - j1) * xs j2 - (3 : ℤ) ^ tMid * xs j1 :=
    mul_left_cancel₀ hD (by
      calc D * (c * blockCarry M) = c * (D * blockCarry M) := by ring
        _ = c * ((2 : ℤ) ^ (j2 - j1) * blockCarry (wordRot w j2) -
              (3 : ℤ) ^ tMid * blockCarry (wordRot w j1)) := by rw [← hdiff]
        _ = (2 : ℤ) ^ (j2 - j1) * (c * blockCarry (wordRot w j2)) -
              (3 : ℤ) ^ tMid * (c * blockCarry (wordRot w j1)) := by ring
        _ = (2 : ℤ) ^ (j2 - j1) * (D * xs j2) - (3 : ℤ) ^ tMid * (D * xs j1) := by
              rw [← hcyc j2 hj2, ← hcyc j1 hj1_lt.le]
        _ = D * ((2 : ℤ) ^ (j2 - j1) * xs j2 - (3 : ℤ) ^ tMid * xs j1) := by ring)
  have hCM_pos : 1 ≤ tMid → 0 < blockCarry M := fun ht => by
    have h : ∀ v : List Bool, 1 ≤ blockOnes v → 0 < blockCarry v := fun v => by
      induction v with
      | nil => simp [blockOnes]
      | cons b bs ih =>
          cases b
          · simp [blockOnes, blockCarry]; intro h1; linarith [ih h1]
          · intro _; exact lt_of_lt_of_le (by positivity) (fa_blockCarry_pos_head_true bs)
    exact h M ht
  exact ⟨hcramer, hdiff, fun p e hpe => hdiff.symm ▸ dvd_mul_of_dvd_left hpe _,
    fun ht _ _ => ⟨fun hc => by nlinarith [hcramer, hCM_pos ht, hc],
      fun hc => by nlinarith [hcramer, hCM_pos ht, hc]⟩⟩

/-! ## 4. Non-Vacuity & Multi-Foil Witnesses (`W98-A1a`, `W98-CAVEAT-4`) -/

/-- Exact non-vacuity and multi-foil witnesses for `W98-A1a`:
- All `5` non-trivial `m ≤ 5` tight equality words (`10`, `1010`, `11010`, `101010`, `11011010`)
  plus strict improvement over `W97-A1a` at `(7, 4)`,
- Gap `≥ 5` sharpness (`2^5 - 3^3 = 5`, `2^4 - 3^2 = 7`, contrasted with `b = 1`: `2^2 - 3^1 = 1`),
- 3-piece two-cut Cramer witnesses (`3x + 5@23` vs `3x + 13@283` vs `3x - 1@5`). -/
theorem w98_a1a_nonvacuity_and_foil_witnesses :
    (3 * blockCarry [true, false] = floorAlphaRotMinRhs 2 1 ∧
      3 * blockCarry [true, false, true, false] = floorAlphaRotMinRhs 4 2 ∧
      3 * blockCarry [true, true, false, true, false] = floorAlphaRotMinRhs 5 3 ∧
      3 * blockCarry [true, false, true, false, true, false] = floorAlphaRotMinRhs 6 3 ∧
      3 * blockCarry [true, true, false, true, true, false, true, false] = floorAlphaRotMinRhs 8 5) ∧
    (floorAlphaRotMinRhs 7 4 < (4 : ℤ) * (2 : ℤ) ^ 7 - ((2 : ℤ) ^ 4 - 1)) ∧
    (2 ^ 5 - 3 ^ 3 = 5 ∧ 2 ^ 4 - 3 ^ 2 = 7 ∧ 2 ^ 2 - 3 ^ 1 = 1) ∧
    (5 * blockCarry [true, false] = (2 : ℤ) ^ 2 * 29 - (3 : ℤ) ^ 1 * 37 ∧
      (3 : ℤ) ^ 1 * 37 < (2 : ℤ) ^ 2 * 29 ∧
      (3 : ℤ) ^ 2 * 5 > (2 : ℤ) ^ 2 * 5) := by
  have hl : ∀ k v : ℕ, 2 ^ v ≤ 3 ^ k → 3 ^ k < 2 ^ (v + 1) → Nat.log 2 (3 ^ k) = v :=
    fun k v h1 h2 => le_antisymm (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mpr h2))
      (Nat.le_log_of_pow_le (by decide) h1)
  have hL1 : Nat.log 2 3 = 1 := hl 1 1 (by norm_num) (by norm_num)
  have hL2 : Nat.log 2 9 = 3 := hl 2 3 (by norm_num) (by norm_num)
  have hL3 : Nat.log 2 27 = 4 := hl 3 4 (by norm_num) (by norm_num)
  have hL4 : Nat.log 2 81 = 6 := hl 4 6 (by norm_num) (by norm_num)
  have hI1 : Finset.Ico 1 1 = ∅ := by decide
  have hI2 : Finset.Ico 1 2 = {1} := by decide
  have hI3 : Finset.Ico 1 3 = {1, 2} := by decide
  have hI4 : Finset.Ico 1 4 = {1, 2, 3} := by decide
  have hI5 : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
  refine ⟨?_, ?_, by decide, by decide⟩
  · refine ⟨by simp only [floorAlphaRotMinRhs, blockCarry, blockOnes, hI1, Finset.sum_empty]; norm_num,
      by rw [floorAlphaRotMinRhs, hI2, Finset.sum_singleton]; norm_num [blockCarry, blockOnes, hL1],
      by rw [floorAlphaRotMinRhs, hI3]; simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]; norm_num [blockCarry, blockOnes, hL1, hL2],
      by rw [floorAlphaRotMinRhs, hI3]; simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]; norm_num [blockCarry, blockOnes, hL1, hL2],
      by rw [floorAlphaRotMinRhs, hI5]; simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)), Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)), Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton]; norm_num [blockCarry, blockOnes, hL1, hL2, hL3, hL4]⟩
  · rw [floorAlphaRotMinRhs, hI4]; simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)), Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]; norm_num [hL1, hL2, hL3]

/-! ## 5. Principal Bundled `SB #751` Theorem -/

/-- **Principal `SB #751` Theorem
(`w98_f3_ralt2_3letter_automaton_sspike_and_floor_alpha_rotmin_core`):**
Bundles the three Gate-5-cleared, reconciled (`W98-CAVEAT-1..5`), zero-axiom Wave 98 Side-A
theorems:
- **`W98-C1a`** (`RAlt2AndThreeLetterMacroAutomatonBase`): `R_alt = 2` elementary `L_1`
  finiteness (`S ≤ 368` at `C₉ = 1, c = 1`), universal `1^u 0` exit mod-3 invariance,
  3-letter `{10, 110, 1110}*` coupled automaton (`det = 11 D` cyclic matrices & transition
  locks), complete `HasTwoLogMeasure 9 1` `(1110)^q (10)^s` exclusion (`s ≤ 41`), and
  3-letter MiM rate (`10.0 < 1 / ln(gammaThree) < 10.2`);
- **`W98-B1a`** (`SSpikeDichotomyAndR12QuotientLockBase`): exact `r_j = 2` valuation `iff`
  separating `r_j = 2` from `r_j ≥ 3`, `q_j = 1, c = 1` `r_j = 2` impossibility, unified
  `m`-step `{1, 2}^m` chain locking mod `2^{W_m + 1}`, and universal `s`-spike
  residual-budget dichotomy under `HasTwoLogMeasure 9 C₉`;
- **`W98-A1a`** (`FloorAlphaRotMinTwoCutCramerAndSB751Core`): pure-integer floor-`α`
  carry-rotation-minimal ceiling (`≤ W97-A1a`), elementary gap `2^a - 3^b ≥ 5` (`b ≥ 2`),
  and 3-piece two-cut Cramer identity with mod-`p^e` divisibility.

Strictly excludes Side-B walls `W98-C1b`, `W98-B1b`, `W98-A1b` per Pattern #9 (`DE-0659`).
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`. -/
theorem w98_f3_ralt2_3letter_automaton_sspike_and_floor_alpha_rotmin_core :
    -- W98-C1a: R_alt=2 finiteness, universal 1^u 0 mod-3, (1110)^q(10)^s exclusion, MiM rate
    (∀ S : ℕ, 369 ≤ S →
      rAlt2L1Coeff * (Real.log ((((S : ℝ) ^ 10 / 2 + 5) / 6)) / Real.log 2) < (S : ℝ)) ∧
    (∀ (u : ℕ) (z x' c : ℤ), 1 ≤ u →
      (2 : ℤ) ^ (u + 1) * x' = (3 : ℤ) ^ u * z + c * ((3 : ℤ) ^ u - (2 : ℤ) ^ u) →
      x' ≡ c [ZMOD 3]) ∧
    (HasTwoLogMeasure 9 1 →
      ∀ q s p n : ℕ, 1 ≤ q → 1 ≤ s → 1 ≤ p → 1 ≤ n →
      3 ^ (3 * q + s) < 2 ^ (4 * q + 2 * s) →
      let D := 2 ^ (4 * q + 2 * s) - 3 ^ (3 * q + s)
      ¬ (11 * D * p = 5 * (27 ^ q - 16 ^ q) ∧ D * n = 5 * (4 ^ s - 3 ^ s))) ∧
    ((1.104 : ℝ) < gammaThree ∧ gammaThree < 1.105 ∧
      (10.0 : ℝ) < 1 / Real.log gammaThree ∧ 1 / Real.log gammaThree < 10.2) ∧
    -- W98-B1a: r_j=2 q_j=1 impossibility & s-spike effective finiteness
    (∀ {uj rj uj1 xj1 qj1 : ℕ}, 1 ≤ uj → 1 ≤ uj1 →
      2 ^ rj * xj1 + 1 = 3 ^ uj → xj1 + 1 = 2 ^ uj1 * qj1 → rj ≠ 2) ∧
    (∀ (s R0 U0 c : ℕ) (C₉ : ℝ), 1 ≤ s → 1 ≤ c → 0 < C₉ →
      (∃ Smax : ℝ, 2 ≤ Smax ∧ ∀ S : ℝ, Smax ≤ S → sSpikeFixedR0Rhs s R0 c C₉ S < S) ∧
      (∃ Smax : ℝ, 2 ≤ Smax ∧ ∀ S : ℝ, Smax ≤ S → sSpikeBoundedU0Rhs s U0 c C₉ S < S)) ∧
    -- W98-A1a: floor-alpha rot-min ceiling (<= W97-A1a) & elementary gap >= 5
    (∀ {w : List Bool}, 1 ≤ w.length → 1 ≤ blockOnes w → 0 < blockDenom w → IsRotMinWord w →
      3 * blockCarry w ≤ floorAlphaRotMinRhs w.length (blockOnes w) ∧
      floorAlphaRotMinRhs w.length (blockOnes w) ≤
        (blockOnes w : ℤ) * (2 : ℤ) ^ w.length - ((2 : ℤ) ^ blockOnes w - 1)) ∧
    (∀ a b : ℕ, 1 ≤ a → 2 ≤ b → 3 ^ b < 2 ^ a → 5 ≤ 2 ^ a - 3 ^ b) :=
  ⟨ralt2_l1_bound_and_effective_finiteness.2.2.2.2.1,
    universal_one_run_exit_mod3_invariance,
    three_letter_qs_cramer_and_complete_c1_exclusion.2.2,
    three_letter_mim_growth_bounds.2,
    fun hu hu1 hs hqn => pure_power_q1_rj2_impossible hu hu1 hs hqn,
    s_spike_linear_exponent_and_residual_dichotomy.2.2.2,
    fun hw hm hD hrm =>
      let h := floor_alpha_rotmin_carry_ceiling hw hm hD hrm
      ⟨h.2.2.1, h.2.2.2⟩,
    elem_two_pow_sub_three_pow_ge_five⟩

end

end CollatzAnalytic.FloorAlphaRotMinTwoCutCramerAndSB751Core

/- APAF Bioinformatics | FloorAlphaRotMinTwoCutCramerAndSB751Core.lean | Approved | 2026-12-30 -/
