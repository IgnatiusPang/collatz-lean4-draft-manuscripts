/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.FloorAlphaRotMinTwoCutCramerAndSB751Core
import CollatzAnalytic.CramerCutCouplingRotMinCeilingAndSB750Core

/-!
# Exact Christoffel Minimax Carry Supremum & Regime-II-Free Bi-Radix Lock (`SB #761` File 2)

Standalone pure-Mathlib, zero-axiom formalisation (zero legacy `#613`/`#614`/`#689` hub imports,
zero direct `MeasureTheory`, zero direct `Padic`, zero `maxHeartbeats`, zero `sorryAx`, zero
`Lean.ofReduceBool`; `collatz_conjecture_closed = false`, `wall3_q1_closed = false`):

1. `christoffel_minimax_carry_supremum`: for every `w : List Bool` with `1 ≤ w.length` and
   `1 ≤ blockOnes w` (**no** `0 < blockDenom w` hypothesis), there exists a cyclic rotation
   `u = wordRot w r` with non-negative prefix excess and `blockCarry u ≤ christoffelCarryRhs S m`;
   in particular, `IsRotMinWord w → blockCarry w ≤ christoffelCarryRhs S m`.
2. `christoffel_carry_dominates_sb751_floorAlpha_and_beatty_iff`: proves
   `3 * christoffelCarryRhs S m ≤ floorAlphaRotMinRhs S m` for all `3^m < 2^S`, with exact
   Beatty-complement equality `iff`, explicit strict improvement at `(7, 4)` (`303 < 357`), and
   exact equality at `(8, 5)` (`957 = 957`).
3. `christoffelCarryRhs_lt_denom_of_two_mul_lt`: excludes every `c = 1` positive cycle with
   `2 * m < S` (`christoffelCarryRhs S m < 2^S - 3^m`).
4. `regime_ii_free_bulk_and_midpoint_biradix_lock`: exact no-wrap bulk and exponential midpoint
   `0 < x_j < min(3^(m/2), 2^(S - j))` locks without any Regime-I polynomial-box premise.
-/

namespace CollatzAnalytic.ChristoffelCarrySupremumAndBiRadixLockBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742
open CollatzAnalytic.CoprimeRotMinAndEliahouBase
open CollatzAnalytic.CramerCutCouplingRotMinCeilingAndSB750Core
open CollatzAnalytic.FloorAlphaRotMinTwoCutCramerAndSB751Core

/-! ## 1. Definitions & Elementary `blockCarry` / `wordRot` Helpers -/

/-- Exact all-`(S, m)` minimax Christoffel carry supremum RHS:
`∑_{n=0}^{m-1} 3^{m - 1 - n} * 2^{⌊n S / m⌋}`. -/
def christoffelCarryRhs (S m : ℕ) : ℤ :=
  ∑ n ∈ Finset.range m, (3 : ℤ) ^ (m - 1 - n) * (2 : ℤ) ^ ((n * S) / m)

/-- Integer prefix excess `S * ones(w.take r) - m * r`. -/
def prefixExcess (w : List Bool) (r : ℕ) : ℤ :=
  (w.length : ℤ) * (blockOnes (w.take r) : ℤ) - (blockOnes w : ℤ) * (r : ℤ)

private lemma cs_len_rot (w : List Bool) (hw : 1 ≤ w.length) (j : ℕ) :
    (wordRot w j).length = w.length := by
  have := Nat.mod_lt j hw; unfold wordRot
  simp only [List.length_append, List.length_drop, List.length_take]; omega

private lemma cs_ones_rot (w : List Bool) (j : ℕ) :
    blockOnes (wordRot w j) = blockOnes w := by
  unfold wordRot; rw [blockOnes_append]
  have h := blockOnes_append (w.take (j % w.length)) (w.drop (j % w.length))
  rw [List.take_append_drop] at h; omega

private lemma cs_ones_take_rot (w : List Bool) (hw : 1 ≤ w.length) {r j : ℕ}
    (hr : r < w.length) (hj : j ≤ w.length) :
    (blockOnes ((wordRot w r).take j) : ℤ) =
      if r + j ≤ w.length then
        (blockOnes (w.take (r + j)) : ℤ) - (blockOnes (w.take r) : ℤ)
      else
        (blockOnes w : ℤ) - (blockOnes (w.take r) : ℤ) + (blockOnes (w.take (r + j - w.length)) : ℤ) := by
  have hwr : wordRot w r = w.drop r ++ w.take r := by
    unfold wordRot; rw [Nat.mod_eq_of_lt hr]
  rw [hwr]
  by_cases hle : r + j ≤ w.length
  · simp only [hle, ↓reduceIte]
    have ht : (w.drop r ++ w.take r).take j = (w.drop r).take j :=
      List.take_append_of_le_length (by rw [List.length_drop]; omega)
    rw [ht]
    have hsp : w.take (r + j) = w.take r ++ (w.drop r).take j := List.take_add
    have ho := congrArg blockOnes hsp
    rw [blockOnes_append] at ho; omega
  · simp only [hle, ↓reduceIte]
    have hlen_d : (w.drop r).length = w.length - r := List.length_drop
    rw [List.take_append, hlen_d, List.take_of_length_le (by rw [hlen_d]; omega), blockOnes_append]
    have hfull := blockOnes_append (w.take r) (w.drop r)
    rw [List.take_append_drop] at hfull
    rw [show j - (w.length - r) = r + j - w.length by omega]
    have htk : (w.take r).take (r + j - w.length) = w.take (r + j - w.length) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [htk]
    have h1 : (blockOnes (w.drop r) : ℤ) + (blockOnes (w.take r) : ℤ) = (blockOnes w : ℤ) := by
      exact_mod_cast (by omega : blockOnes (w.drop r) + blockOnes (w.take r) = blockOnes w)
    push_cast; linarith

private lemma cs_blockCarry_sum_decomp (w : List Bool) :
    blockCarry w = ∑ j ∈ Finset.range w.length,
      if w.getD j false = true then (2 : ℤ) ^ j * (3 : ℤ) ^ (blockOnes w - blockOnes (w.take j) - 1)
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
              ((if b = true then 1 else 0) + blockOnes (bs.take k)) - 1)
          else 0) = 2 * blockCarry bs := by
        rw [ih, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        cases b <;> cases bs.getD k false <;>
          simp only [↓reduceIte, Bool.false_eq_true, zero_add, mul_zero]
        · rw [pow_succ']; ring
        · rw [pow_succ', show 1 + blockOnes bs - (1 + blockOnes (bs.take k)) - 1 =
            blockOnes bs - blockOnes (bs.take k) - 1 by omega]; ring
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, blockCarry,
          List.take_succ_cons, blockOnes]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at htail; exact htail.symm
      · simp only [↓reduceIte, blockCarry, List.take_succ_cons, blockOnes]
        have ht' : ∑ k ∈ Finset.range bs.length,
            (if bs.getD k false = true then
              (2 : ℤ) ^ (k + 1) * (3 : ℤ) ^ (1 + blockOnes bs - (1 + blockOnes (bs.take k)) - 1)
            else 0) = 2 * blockCarry bs := by simpa using htail
        rw [ht', show 1 + blockOnes bs - 1 = blockOnes bs by omega]

private lemma cs_blockOnes_take_lt {w : List Bool} {j : ℕ}
    (hj : j < w.length) (ht : w.getD j false = true) :
    blockOnes (w.take j) < blockOnes w := by
  have hsp : w = w.take j ++ [true] ++ w.drop (j + 1) := by
    have h1 : w.take (j + 1) = w.take j ++ [w.getD j false] := by
      rw [List.take_succ_eq_append_getElem hj]; simp [List.getD, List.getElem?_eq_getElem hj]
    nth_rw 1 [← List.take_append_drop (j + 1) w, h1, ht]
  have h := congrArg blockOnes hsp
  simp only [blockOnes_append, blockOnes, ↓reduceIte, add_zero] at h; omega

private lemma cs_ones_strict_on_true {w : List Bool} {i j : ℕ}
    (hi : i < j) (hj : j < w.length) (hti : w.getD i false = true) :
    blockOnes (w.take i) < blockOnes (w.take j) := by
  have hlen : (w.take j).length = j := by simp [Nat.min_eq_left hj.le]
  have h1 : (w.take j).take i = w.take i := by rw [List.take_take, Nat.min_eq_left hi.le]
  have h2 : (w.take j).getD i false = true := by
    simp only [List.getD, List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by omega : i < w.length)]
    simpa [List.getD, List.getElem?_eq_getElem (by omega : i < w.length)] using hti
  simpa [h1] using cs_blockOnes_take_lt (w := w.take j) (j := i) (hlen.symm ▸ hi) h2

/-! ## 2. Exact Cyclic Prefix-Excess Christoffel Minimax Carry Supremum -/

/-- Every binary word `w` (`w.length ≥ 1`) admits a cyclic rotation with non-negative
prefix excess `m * j ≤ S * ones(u.take j)` at every `j ≤ S`. -/
theorem exists_rot_nonneg_prefix_excess {w : List Bool} (hw : 1 ≤ w.length) :
    ∃ r < w.length, ∀ j ≤ w.length,
      blockOnes w * j ≤ blockOnes ((wordRot w r).take j) * w.length := by
  have hne : (Finset.range w.length).Nonempty := ⟨0, Finset.mem_range.mpr hw⟩
  obtain ⟨r, hr_mem, hr_min⟩ := Finset.exists_min_image (Finset.range w.length) (prefixExcess w) hne
  have hr_lt : r < w.length := Finset.mem_range.mp hr_mem
  refine ⟨r, hr_lt, fun j hj => ?_⟩
  have hcalc : (blockOnes w : ℤ) * (j : ℤ) ≤
      (blockOnes ((wordRot w r).take j) : ℤ) * (w.length : ℤ) := by
    rw [cs_ones_take_rot w hw hr_lt hj]
    by_cases hle : r + j ≤ w.length
    · simp only [hle, ↓reduceIte]
      by_cases heq : r + j = w.length
      · have hm0 := hr_min 0 (Finset.mem_range.mpr hw)
        unfold prefixExcess at hm0
        simp only [List.take_zero, blockOnes, Nat.cast_zero, mul_zero, sub_zero] at hm0
        rw [heq, List.take_length]
        have heqz : (r : ℤ) + (j : ℤ) = (w.length : ℤ) := by exact_mod_cast heq
        nlinarith [hm0, heqz]
      · have hm := hr_min (r + j) (Finset.mem_range.mpr (by omega))
        unfold prefixExcess at hm; push_cast at hm ⊢; linarith
    · simp only [hle, ↓reduceIte]
      have hm := hr_min (r + j - w.length) (Finset.mem_range.mpr (by omega))
      unfold prefixExcess at hm
      rw [Nat.cast_sub (by omega : w.length ≤ r + j)] at hm
      push_cast at hm ⊢; linarith
  exact_mod_cast hcalc

/-- **Exact All-`(S, m)` Christoffel Minimax Carry Supremum (`0` Axioms, No `D > 0` Needed).** -/
theorem christoffel_minimax_carry_supremum {w : List Bool}
    (hw : 1 ≤ w.length) (hm : 1 ≤ blockOnes w) :
    (∃ r < w.length, blockCarry (wordRot w r) ≤ christoffelCarryRhs w.length (blockOnes w)) ∧
    (IsRotMinWord w → blockCarry w ≤ christoffelCarryRhs w.length (blockOnes w)) := by
  obtain ⟨r, hr_lt, hpref⟩ := exists_rot_nonneg_prefix_excess hw
  set u := wordRot w r
  have hu_len : u.length = w.length := cs_len_rot w hw r
  have hu_ones : blockOnes u = blockOnes w := cs_ones_rot w r
  have hbound : blockCarry u ≤ christoffelCarryRhs w.length (blockOnes w) := by
    rw [cs_blockCarry_sum_decomp u, hu_len, hu_ones]
    set S := w.length; set m := blockOnes w
    have hflt : ∑ j ∈ Finset.range S,
        (if u.getD j false = true then (2 : ℤ) ^ j * (3 : ℤ) ^ (m - blockOnes (u.take j) - 1) else 0) =
        ∑ j ∈ (Finset.range S).filter (fun j => u.getD j false = true),
          (2 : ℤ) ^ j * (3 : ℤ) ^ (m - blockOnes (u.take j) - 1) := by rw [Finset.sum_filter]
    rw [hflt]; unfold christoffelCarryRhs
    let f : ℕ → ℕ := fun j => blockOnes (u.take j)
    have hinj : Set.InjOn f ↑((Finset.range S).filter (fun j => u.getD j false = true)) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := cs_ones_strict_on_true (w := u) hlt (by omega) ha.2
        dsimp [f] at heq; omega
      · have h1 := cs_ones_strict_on_true (w := u) hgt (by omega) hb.2
        dsimp [f] at heq; omega
    have hmaps : ∀ j ∈ (Finset.range S).filter (fun j => u.getD j false = true), f j ∈ Finset.range m := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      have := cs_blockOnes_take_lt (w := u) (j := j) (by omega) hj.2
      dsimp [f]; omega
    have hsum_le : ∑ j ∈ (Finset.range S).filter (fun j => u.getD j false = true),
        (2 : ℤ) ^ j * (3 : ℤ) ^ (m - f j - 1) ≤
        ∑ j ∈ (Finset.range S).filter (fun j => u.getD j false = true),
          (3 : ℤ) ^ (m - 1 - f j) * (2 : ℤ) ^ ((f j * S) / m) := by
      refine Finset.sum_le_sum fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hp := hpref j hj.1.le
      have hj_le : j ≤ (f j * S) / m :=
        (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by dsimp [f]; linarith)
      have h2_le : (2 : ℤ) ^ j ≤ (2 : ℤ) ^ ((f j * S) / m) := pow_le_pow_right₀ (by norm_num) hj_le
      have hexp : m - f j - 1 = m - 1 - f j := by omega
      rw [hexp, mul_comm]
      exact mul_le_mul_of_nonneg_left h2_le (by positivity)
    refine hsum_le.trans ?_
    rw [← Finset.sum_image (f := fun n => (3 : ℤ) ^ (m - 1 - n) * (2 : ℤ) ^ ((n * S) / m)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩; exact hmaps j hj)
      (fun _ _ _ => by positivity)
  exact ⟨⟨r, hr_lt, hbound⟩, fun hrm => (hrm r hr_lt).trans hbound⟩

/-! ## 3. Strict Improvement Over `SB #751` & Beatty-Complement Equality `iff` -/

/-- **Christoffel carry supremum strictly dominates `SB #751`'s `floorAlphaRotMinRhs` (`0` Axioms).** -/
theorem christoffel_carry_dominates_sb751_floorAlpha_and_beatty_iff
    {S m : ℕ} (hm : 1 ≤ m) (hD : 3 ^ m < 2 ^ S) :
    (∀ n ∈ Finset.Ico 1 m, (n * S) / m + Nat.log 2 (3 ^ (m - n)) ≤ S - 1) ∧
    3 * christoffelCarryRhs S m ≤ floorAlphaRotMinRhs S m ∧
    (3 * christoffelCarryRhs S m = floorAlphaRotMinRhs S m ↔
      ∀ n ∈ Finset.Ico 1 m, (n * S) / m + Nat.log 2 (3 ^ (m - n)) = S - 1) := by
  have hle_n : ∀ n ∈ Finset.Ico 1 m, (n * S) / m + Nat.log 2 (3 ^ (m - n)) ≤ S - 1 := by
    intro n hn
    have hnm : n < m := (Finset.mem_Ico.mp hn).2
    set q := (n * S) / m
    have hqm : q * m ≤ n * S := Nat.div_mul_le_self (n * S) m
    have hq_le : q ≤ S := by
      have : q * m ≤ S * m := hqm.trans (by nlinarith)
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have hpow_gt : (3 ^ (m - n)) ^ m < (2 ^ (S - q)) ^ m := by
      have h1 : 3 ^ (m * (m - n)) < 2 ^ (S * (m - n)) := by
        rw [pow_mul, pow_mul]; exact Nat.pow_lt_pow_left hD (by omega)
      have hexp : S * (m - n) ≤ (S - q) * m := by
        have hS1 : S * (m - n) + n * S = S * m := by
          zify [hnm.le]; ring
        have hS2 : (S - q) * m + q * m = S * m := by
          zify [hq_le]; ring
        omega
      calc (3 ^ (m - n)) ^ m = 3 ^ (m * (m - n)) := by rw [← pow_mul, mul_comm]
        _ < 2 ^ (S * (m - n)) := h1
        _ ≤ 2 ^ ((S - q) * m) := Nat.pow_le_pow_right (by decide) hexp
        _ = (2 ^ (S - q)) ^ m := by rw [← pow_mul, mul_comm]
    have hlt_sq : 3 ^ (m - n) < 2 ^ (S - q) := by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (Nat.pow_le_pow_left hge m) hpow_gt
    have hlog_le : 2 ^ Nat.log 2 (3 ^ (m - n)) ≤ 3 ^ (m - n) := Nat.pow_log_le_self 2 (by positivity)
    have hlt_e : Nat.log 2 (3 ^ (m - n)) < S - q :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hlog_le hlt_sq)
    omega
  have hrewrite : 3 * christoffelCarryRhs S m =
      (3 : ℤ) ^ m + ∑ k ∈ Finset.Ico 1 m,
        (3 : ℤ) ^ k * (2 : ℤ) ^ (((m - k) * S) / m) := by
    unfold christoffelCarryRhs
    rw [Finset.mul_sum, Finset.sum_range_eq_add_Ico _ hm]
    simp only [Nat.sub_zero, Nat.zero_mul, Nat.zero_div, pow_zero, mul_one]
    have hhead : 3 * (3 : ℤ) ^ (m - 1) = (3 : ℤ) ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    rw [hhead]; congr 1
    refine Finset.sum_bij (fun n _ => m - n)
      (fun n hn => by have := Finset.mem_Ico.mp hn; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun a ha b hb heq => by
        have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
      (fun k hk => by
        have := Finset.mem_Ico.mp hk
        exact ⟨m - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun n hn => by
        have := Finset.mem_Ico.mp hn
        rw [show m - 1 - n = m - n - 1 by omega, show m - (m - n) = n by omega,
          show 3 * ((3 : ℤ) ^ (m - n - 1) * (2 : ℤ) ^ ((n * S) / m)) =
            (3 * (3 : ℤ) ^ (m - n - 1)) * (2 : ℤ) ^ ((n * S) / m) by ring,
          ← pow_succ', show m - n - 1 + 1 = m - n by omega])
  have hterm_le : ∀ k ∈ Finset.Ico 1 m,
      (3 : ℤ) ^ k * (2 : ℤ) ^ (((m - k) * S) / m) ≤
        (3 : ℤ) ^ k * (2 : ℤ) ^ (S - 1 - Nat.log 2 (3 ^ k)) := by
    intro k hk
    have hkm := Finset.mem_Ico.mp hk
    have hbn := hle_n (m - k) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [show m - (m - k) = k by omega] at hbn
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hdom : 3 * christoffelCarryRhs S m ≤ floorAlphaRotMinRhs S m := by
    rw [hrewrite]; unfold floorAlphaRotMinRhs
    exact add_le_add_right (Finset.sum_le_sum hterm_le) _
  have hiff : 3 * christoffelCarryRhs S m = floorAlphaRotMinRhs S m ↔
      ∀ n ∈ Finset.Ico 1 m, (n * S) / m + Nat.log 2 (3 ^ (m - n)) = S - 1 := by
    rw [hrewrite]; unfold floorAlphaRotMinRhs
    constructor
    · intro heq n hn
      have hnm := Finset.mem_Ico.mp hn
      have hsum_eq : ∑ k ∈ Finset.Ico 1 m, (3 : ℤ) ^ k * (2 : ℤ) ^ (((m - k) * S) / m) =
          ∑ k ∈ Finset.Ico 1 m, (3 : ℤ) ^ k * (2 : ℤ) ^ (S - 1 - Nat.log 2 (3 ^ k)) := by linarith
      have hk_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq (m - n)
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [show m - (m - n) = n by omega] at hk_eq
      have h2eq := mul_left_cancel₀ (by positivity : (3 : ℤ) ^ (m - n) ≠ 0) hk_eq
      have hexp_eq : (n * S) / m = S - 1 - Nat.log 2 (3 ^ (m - n)) :=
        Nat.pow_right_injective (by decide : 2 ≤ 2) (by exact_mod_cast h2eq)
      have hle := hle_n n hn
      have hlt_log : Nat.log 2 (3 ^ (m - n)) ≤ S - 1 := by omega
      omega
    · intro hall
      congr 1; refine Finset.sum_congr rfl fun k hk => ?_
      have hkm := Finset.mem_Ico.mp hk
      have he := hall (m - k) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [show m - (m - k) = k by omega] at he
      rw [show ((m - k) * S) / m = S - 1 - Nat.log 2 (3 ^ k) from Nat.eq_sub_of_add_eq he]
  exact ⟨hle_n, hdom, hiff⟩

/-- Concrete strict-improvement witness at `(7, 4)` (`303 < 357`) and Beatty equality at `(8, 5)`. -/
theorem christoffel_vs_sb751_witnesses :
    christoffelCarryRhs 7 4 = 101 ∧
    floorAlphaRotMinRhs 7 4 = 357 ∧
    3 * christoffelCarryRhs 7 4 < floorAlphaRotMinRhs 7 4 ∧
    christoffelCarryRhs 8 5 = 319 ∧
    floorAlphaRotMinRhs 8 5 = 957 ∧
    3 * christoffelCarryRhs 8 5 = floorAlphaRotMinRhs 8 5 := by
  have hlog : Nat.log 2 3 = 1 ∧ Nat.log 2 9 = 3 ∧ Nat.log 2 27 = 4 ∧ Nat.log 2 81 = 6 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).mpr (by norm_num)
  unfold christoffelCarryRhs floorAlphaRotMinRhs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, show Finset.Ico 1 4 = {1, 2, 3} by decide,
    show Finset.Ico 1 5 = {1, 2, 3, 4} by decide, Finset.mem_insert,
    Finset.mem_singleton, Finset.sum_singleton, not_or, not_false_eq_true, reduceCtorEq,
    Nat.reducePow, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv,
    hlog.1, hlog.2.1, hlog.2.2.1, hlog.2.2.2]
  norm_num

/-! ## 4. Elementary `S > 2 m` Positive Cycle Exclusion (`0` Axioms) -/

/-- For every `m ≥ 1` and `S > 2 m`, `christoffelCarryRhs S m < 2^S - 3^m`. -/
theorem christoffelCarryRhs_lt_denom_of_two_mul_lt {S m : ℕ} (hm : 1 ≤ m) (hS : 2 * m < S) :
    christoffelCarryRhs S m < (2 : ℤ) ^ S - (3 : ℤ) ^ m := by
  have hfloor : ∀ n < m, (n * S) / m ≤ S - 3 - 2 * (m - 1 - n) := by
    intro n hn
    set t := S - 3 - 2 * (m - 1 - n)
    have hS3 : 2 * (m - 1 - n) + 3 ≤ S := by omega
    have htm : (t + 1) * m > n * S := by
      have h1 : (t + 1) * m + (2 * (m - 1 - n) + 2) * m = S * m := by
        rw [← Nat.add_mul, show t + 1 + (2 * (m - 1 - n) + 2) = S by omega]
      have h2 : n * S + (m - n) * S = S * m := by
        rw [← Nat.add_mul, show n + (m - n) = m by omega, mul_comm]
      have h3 : (2 * (m - 1 - n) + 2) * m < (m - n) * S := by
        have hm_n : 1 ≤ m - n := by omega
        have heq_m : 2 * (m - 1 - n) + 2 = 2 * (m - n) := by omega
        rw [heq_m]; nlinarith [show 2 * m < S from hS]
      omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  have hsum_geom : ∀ k : ℕ, ∑ i ∈ Finset.range k, (3 : ℤ) ^ i * (4 : ℤ) ^ (k - 1 - i) =
      (4 : ℤ) ^ k - (3 : ℤ) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, show k + 1 - 1 - k = 0 by omega, pow_zero, mul_one]
        have hprev : ∑ i ∈ Finset.range k, (3 : ℤ) ^ i * (4 : ℤ) ^ (k + 1 - 1 - i) =
            4 * ∑ i ∈ Finset.range k, (3 : ℤ) ^ i * (4 : ℤ) ^ (k - 1 - i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
          have hlt := Finset.mem_range.mp hi
          rw [show k + 1 - 1 - i = (k - 1 - i) + 1 by omega, pow_succ']; ring
        rw [hprev, ih, pow_succ', pow_succ']; ring
  have hS_ge : 2 * m + 1 ≤ S := by omega
  have hle_sum' : christoffelCarryRhs S m ≤ (2 : ℤ) ^ (S - 2 * m - 1) * ((4 : ℤ) ^ m - (3 : ℤ) ^ m) := by
    unfold christoffelCarryRhs
    have hreindex : ∑ n ∈ Finset.range m, (3 : ℤ) ^ (m - 1 - n) * (2 : ℤ) ^ ((n * S) / m) =
        ∑ i ∈ Finset.range m, (3 : ℤ) ^ i * (2 : ℤ) ^ (((m - 1 - i) * S) / m) :=
      Finset.sum_bij (fun n _ => m - 1 - n)
        (fun n hn => by have := Finset.mem_range.mp hn; exact Finset.mem_range.mpr (by omega))
        (fun a ha b hb heq => by
          have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
        (fun i hi => by
          have := Finset.mem_range.mp hi
          exact ⟨m - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun n hn => by
          have := Finset.mem_range.mp hn
          rw [show m - 1 - (m - 1 - n) = n by omega])
    rw [hreindex, ← hsum_geom m, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hlt := Finset.mem_range.mp hi
    have hf := hfloor (m - 1 - i) (by omega)
    rw [show m - 1 - (m - 1 - i) = i by omega] at hf
    have hexp : S - 3 - 2 * i = (S - 2 * m - 1) + 2 * (m - 1 - i) := by omega
    have h2le : (2 : ℤ) ^ (((m - 1 - i) * S) / m) ≤ (2 : ℤ) ^ (S - 2 * m - 1) * (4 : ℤ) ^ (m - 1 - i) := by
      calc (2 : ℤ) ^ (((m - 1 - i) * S) / m) ≤ (2 : ℤ) ^ (S - 3 - 2 * i) :=
            pow_le_pow_right₀ (by norm_num) hf
        _ = (2 : ℤ) ^ ((S - 2 * m - 1) + 2 * (m - 1 - i)) := by rw [hexp]
        _ = (2 : ℤ) ^ (S - 2 * m - 1) * (4 : ℤ) ^ (m - 1 - i) := by rw [pow_add, pow_mul]; norm_num
    calc (3 : ℤ) ^ i * (2 : ℤ) ^ (((m - 1 - i) * S) / m)
        ≤ (3 : ℤ) ^ i * ((2 : ℤ) ^ (S - 2 * m - 1) * (4 : ℤ) ^ (m - 1 - i)) :=
          mul_le_mul_of_nonneg_left h2le (by positivity)
      _ = (2 : ℤ) ^ (S - 2 * m - 1) * ((3 : ℤ) ^ i * (4 : ℤ) ^ (m - 1 - i)) := by ring
  have h2m_lt_S : (2 : ℤ) ^ (S - 2 * m - 1) * (4 : ℤ) ^ m = (2 : ℤ) ^ (S - 1) := by
    rw [show (4 : ℤ) ^ m = (2 : ℤ) ^ (2 * m) by rw [pow_mul]; norm_num, ← pow_add,
      show S - 2 * m - 1 + 2 * m = S - 1 by omega]
  have h3_gt : (3 : ℤ) ^ m < (2 : ℤ) ^ (S - 2 * m - 1) * (3 : ℤ) ^ m + (2 : ℤ) ^ (S - 1) := by
    have hp1 : (1 : ℤ) ≤ (2 : ℤ) ^ (S - 2 * m - 1) := one_le_pow₀ (by norm_num)
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) m, pow_pos (by norm_num : (0 : ℤ) < 2) (S - 1)]
  have h2S_eq : (2 : ℤ) ^ S = 2 * (2 : ℤ) ^ (S - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ S)]
  linarith [hle_sum', h2m_lt_S, h3_gt, h2S_eq]

/-! ## 5. Regime-II-Free Bulk & Midpoint Bi-Radix State Lock (`0` Axioms) -/

/-- **Regime-II-Free Bulk & Midpoint Bi-Radix Lock (`0` Axioms, Zero Polynomial-Box Premise).** -/
theorem regime_ii_free_bulk_and_midpoint_biradix_lock
    {w : List Bool} (hw : 2 ≤ w.length) (hm : 2 ≤ blockOnes w)
    {c : ℤ} (hc : 1 ≤ c) (xs : ℕ → ℤ)
    (hD : 0 < blockDenom w) (hx0 : 1 ≤ xs 0)
    (hcyc : ∀ j ≤ w.length, blockDenom w * xs j = c * blockCarry (wordRot w j)) :
    let S := w.length
    let m := blockOnes w
    -- (i) Exact bulk no-wrap bounds at every interior cut `0 < t < m`
    (∀ j ≤ S, let t := blockOnes (w.take j)
      0 < t → t < m →
      (xs 0 ≤ (3 : ℤ) ^ (m - t) → 0 < xs j ∧ xs j < (2 : ℤ) ^ (S - j)) ∧
      ((2 : ℤ) ^ S * xs 0 ≤ (2 : ℤ) ^ j * (3 : ℤ) ^ m → 0 < xs j ∧ xs j < (3 : ℤ) ^ t)) ∧
    -- (ii) Existence of midpoint cut `t = m / 2` with `m / 2 ≤ j < S`
    (∃ j < S, blockOnes (w.take j) = m / 2 ∧ m / 2 ≤ j) ∧
    -- (iii) Exponential midpoint contraction for all `2^S ≤ 2 * 3^m`
    ((2 : ℤ) ^ S ≤ 2 * (3 : ℤ) ^ m → ∀ j < S, blockOnes (w.take j) = m / 2 →
      (9 : ℤ) ^ (m / 2) * (2 : ℤ) ^ S <
        2 * (8 : ℤ) ^ (m / 2) * ((2 : ℤ) ^ j * (3 : ℤ) ^ m) ∧
      (2 * (8 : ℤ) ^ (m / 2) * xs 0 ≤ (9 : ℤ) ^ (m / 2) →
        0 < xs j ∧ xs j < (3 : ℤ) ^ (m / 2) ∧ xs j < (2 : ℤ) ^ (S - j))) := by
  intro S m
  have hlaw := pointwise_2x2_cramer_cut_laws_and_sign_cone (by omega : 1 ≤ w.length) xs (ne_of_gt hD) hcyc
  have hbulk : ∀ j ≤ S, let t := blockOnes (w.take j)
      0 < t → t < m →
      (xs 0 ≤ (3 : ℤ) ^ (m - t) → 0 < xs j ∧ xs j < (2 : ℤ) ^ (S - j)) ∧
      ((2 : ℤ) ^ S * xs 0 ≤ (2 : ℤ) ^ j * (3 : ℤ) ^ m → 0 < xs j ∧ xs j < (3 : ℤ) ^ t) := by
    intro j hj t ht0 htm
    have ⟨_, hpos, _⟩ := hlaw j hj
    have ⟨hlo_r, hhi_r⟩ := hpos ht0 htm (by linarith) (by linarith)
    have hxj_pos : 0 < xs j := by
      have : (0 : ℝ) < (xs j : ℝ) / (xs 0 : ℝ) := lt_trans (by positivity) hlo_r
      have : (0 : ℝ) < (xs j : ℝ) := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < xs 0)).mp this
      exact_mod_cast this
    have hB_lt : (3 : ℤ) ^ (m - t) * xs j < (2 : ℤ) ^ (S - j) * xs 0 := by
      have : (xs j : ℝ) * (3 : ℝ) ^ (m - t) < (2 : ℝ) ^ (S - j) * (xs 0 : ℝ) := by
        have := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < xs 0) (by positivity : (0 : ℝ) < 3 ^ (m - t))).mp hhi_r
        linarith
      exact_mod_cast (by linarith : (3 : ℝ) ^ (m - t) * (xs j : ℝ) < (2 : ℝ) ^ (S - j) * (xs 0 : ℝ))
    refine ⟨fun hx_le => ⟨hxj_pos, ?_⟩, fun hpow_le => ⟨hxj_pos, ?_⟩⟩
    · nlinarith [show (0 : ℤ) < (3 : ℤ) ^ (m - t) by positivity]
    · have h2j : (2 : ℤ) ^ j * (3 : ℤ) ^ (m - t) * xs j < (2 : ℤ) ^ S * xs 0 := by
        calc (2 : ℤ) ^ j * (3 : ℤ) ^ (m - t) * xs j
            = (2 : ℤ) ^ j * ((3 : ℤ) ^ (m - t) * xs j) := by ring
          _ < (2 : ℤ) ^ j * ((2 : ℤ) ^ (S - j) * xs 0) :=
              mul_lt_mul_of_pos_left hB_lt (by positivity)
          _ = (2 : ℤ) ^ S * xs 0 := by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
      have h3m : (3 : ℤ) ^ m = (3 : ℤ) ^ t * (3 : ℤ) ^ (m - t) := by
        rw [← pow_add, Nat.add_sub_cancel' htm.le]
      have hlt_prod : (2 : ℤ) ^ j * (3 : ℤ) ^ (m - t) * xs j < (2 : ℤ) ^ j * (3 : ℤ) ^ (m - t) * (3 : ℤ) ^ t := by
        calc (2 : ℤ) ^ j * (3 : ℤ) ^ (m - t) * xs j < (2 : ℤ) ^ S * xs 0 := h2j
          _ ≤ (2 : ℤ) ^ j * (3 : ℤ) ^ m := hpow_le
          _ = (2 : ℤ) ^ j * (3 : ℤ) ^ (m - t) * (3 : ℤ) ^ t := by rw [h3m]; ring
      exact lt_of_mul_lt_mul_left hlt_prod (by positivity)
  have hmid_ex : ∃ j < S, blockOnes (w.take j) = m / 2 ∧ m / 2 ≤ j := by
    have hstep : ∀ k ≤ S, blockOnes (w.take (k + 1)) ≤ blockOnes (w.take k) + 1 := fun k hk => by
      by_cases hlt : k < S
      · rw [List.take_succ_eq_append_getElem hlt, blockOnes_append]
        cases w[k] <;> simp [blockOnes]
      · rw [show k = S by omega, List.take_of_length_le (by omega), List.take_length]; omega
    have hle_j : ∀ j, blockOnes (w.take j) ≤ j := fun j => by
      induction j with | zero => simp [blockOnes] | succ j ih =>
        by_cases hj : j < S
        · rw [List.take_succ_eq_append_getElem hj, blockOnes_append]
          cases w[j] <;> simp [blockOnes] <;> omega
        · rw [List.take_of_length_le (by omega)] at ih ⊢; omega
    have hreach : ∃ j ≤ S, m / 2 ≤ blockOnes (w.take j) := ⟨S, le_rfl, by rw [List.take_length]; omega⟩
    set j := Nat.find hreach
    have hj : j ≤ S ∧ m / 2 ≤ blockOnes (w.take j) := Nat.find_spec hreach
    have hj_lt : j < S := by
      by_contra hge
      have hjeq : j = S := by omega
      have hprev := Nat.find_min hreach (by omega : S - 1 < j)
      have := hstep (S - 1) (by omega)
      rw [show S - 1 + 1 = S by omega, List.take_length] at this
      omega
    have hj_eq : blockOnes (w.take j) = m / 2 := by
      by_cases hj0 : j = 0
      · exfalso; have h0 := hj.2; rw [hj0, List.take_zero, blockOnes] at h0; omega
      · have hprev := Nat.find_min hreach (by omega : j - 1 < j)
        have hstep_j := hstep (j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at hstep_j
        have hlt_prev : blockOnes (w.take (j - 1)) < m / 2 := by
          by_contra hge; exact hprev ⟨by omega, not_lt.mp hge⟩
        have hge_j : m / 2 ≤ blockOnes (w.take j) := hj.2
        omega
    exact ⟨j, hj_lt, hj_eq, hj_eq ▸ hle_j j⟩
  refine ⟨hbulk, hmid_ex, fun hslope j hj htj => ?_⟩
  set k := m / 2
  have hk_pos : 1 ≤ k := by omega
  have hj_ge_k : k ≤ j := by
    have hle_j : ∀ i, blockOnes (w.take i) ≤ i := fun i => by
      induction i with | zero => simp [blockOnes] | succ i ih =>
        by_cases hi : i < S
        · rw [List.take_succ_eq_append_getElem hi, blockOnes_append]
          cases w[i] <;> simp [blockOnes] <;> omega
        · rw [List.take_of_length_le (by omega)] at ih ⊢; omega
    exact htj ▸ hle_j j
  have h2j_ge : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ j := pow_le_pow_right₀ (by norm_num) hj_ge_k
  have h_ineq : (9 : ℤ) ^ k * (2 : ℤ) ^ S < 2 * (8 : ℤ) ^ k * ((2 : ℤ) ^ j * (3 : ℤ) ^ m) := by
    have h9_lt_16 : (9 : ℤ) ^ k < (16 : ℤ) ^ k :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    have h16 : (16 : ℤ) ^ k = (8 : ℤ) ^ k * (2 : ℤ) ^ k := by rw [← mul_pow]; norm_num
    calc (9 : ℤ) ^ k * (2 : ℤ) ^ S
        ≤ (9 : ℤ) ^ k * (2 * (3 : ℤ) ^ m) := mul_le_mul_of_nonneg_left hslope (by positivity)
      _ < (16 : ℤ) ^ k * (2 * (3 : ℤ) ^ m) := mul_lt_mul_of_pos_right h9_lt_16 (by positivity)
      _ = 2 * (8 : ℤ) ^ k * ((2 : ℤ) ^ k * (3 : ℤ) ^ m) := by rw [h16]; ring
      _ ≤ 2 * (8 : ℤ) ^ k * ((2 : ℤ) ^ j * (3 : ℤ) ^ m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2j_ge (by positivity)) (by positivity)
  exact ⟨h_ineq, fun hxs => by
    have ⟨hlo_ok, hhi_ok⟩ := hbulk j hj.le (by omega) (by omega)
    rw [htj] at hlo_ok hhi_ok
    have h1 := hlo_ok (by
      have h3m_ge : (9 : ℤ) ^ k ≤ 2 * (8 : ℤ) ^ k * (3 : ℤ) ^ (m - k) := by
        have h9 : (9 : ℤ) ^ k = (3 : ℤ) ^ k * (3 : ℤ) ^ k := by rw [← mul_pow]; norm_num
        have h3le : (3 : ℤ) ^ k ≤ (3 : ℤ) ^ (m - k) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h38 : (3 : ℤ) ^ k ≤ (8 : ℤ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
        rw [h9]; nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) k]
      have hmul : 2 * (8 : ℤ) ^ k * xs 0 ≤ 2 * (8 : ℤ) ^ k * (3 : ℤ) ^ (m - k) := hxs.trans h3m_ge
      exact le_of_mul_le_mul_left hmul (by positivity))
    have h2 := hhi_ok (by
      have hmul : (9 : ℤ) ^ k * ((2 : ℤ) ^ S * xs 0) ≤ (9 : ℤ) ^ k * ((2 : ℤ) ^ j * (3 : ℤ) ^ m) := by
        calc (9 : ℤ) ^ k * ((2 : ℤ) ^ S * xs 0)
            = ((9 : ℤ) ^ k * (2 : ℤ) ^ S) * xs 0 := by ring
          _ ≤ (2 * (8 : ℤ) ^ k * ((2 : ℤ) ^ j * (3 : ℤ) ^ m)) * xs 0 :=
              mul_le_mul_of_nonneg_right h_ineq.le (by linarith)
          _ = (2 * (8 : ℤ) ^ k * xs 0) * ((2 : ℤ) ^ j * (3 : ℤ) ^ m) := by ring
          _ ≤ (9 : ℤ) ^ k * ((2 : ℤ) ^ j * (3 : ℤ) ^ m) :=
              mul_le_mul_of_nonneg_right hxs (by positivity)
      exact le_of_mul_le_mul_left hmul (by positivity))
    exact ⟨h1.1, h2.2, h1.2⟩⟩

end

end CollatzAnalytic.ChristoffelCarrySupremumAndBiRadixLockBase

/- APAF Bioinformatics | ChristoffelCarrySupremumAndBiRadixLockBase.lean | Approved | 2026-12-30 -/
