/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BitAdderPolytopeFormalModelBase
import CollatzAnalytic.BitAdderPolytopeSoundnessBase

/-!
# `2/3`-Stationary Full-Adder Polytope Phantom & `mod 3` Lifting Impossibility (`#617`, Side B)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) that the unwrapped `B`-bit `{0, 1}` ripple-carry full-adder LP
relaxation `CollatzMod3PolytopePoint B L` (with `v_2(x_t + 1)` `1`-run cuts, prefix-bit
implication cuts, `0`-run positivity cuts, and alternating-bit `mod 3` quotient lifting)
is **non-empty for every `B ≥ 4` and every `L ≥ 1`**, via an explicit 5-bit-support
closed-form rational point entering the stationary `(2/3, 2/3, 0, ...)` state at `t = 4`:

1. **Elementary ballot slope bound (`ballotMinM_le_two_thirds_succ`):**
   `3 * ballotMinM t ≤ 2 * t + 2` for all `t ≥ 1` (from `8 ^ t < 9 ^ t`, zero logarithms).
2. **Closed-form rational witness (`twoThirdsPhantomPoint B L hB`):**
   Exact denominators dividing `6`, zero violations across all full-adder, mux, ballot,
   `v_2`, `0`-run, and `mod 3` constraints for all `B ≥ 4, L ≥ 1`.
3. **Farkas impossibility (`no_farkas_refutation_collatz_mod3_polytope`):**
   No non-negative combination of valid linear inequalities on `CollatzMod3PolytopePoint B L`
   can prove unsatisfiability.
4. **Principal Declaration `#617` (`two_thirds_bit_polytope_phantom_and_mod3_lifting_impossibility`):**
   Bundles soundness, all-`(B, L)` fractional feasibility with explicit parity sum
   `(2 * L + 2) / 3` (`L ≥ 2`), the certified empty-integer-hull gap at `(4, 7)`, and
   Farkas impossibility.

Honest scope: Side-B impossibility theorem formalising the `DE-0301`--`DE-0304` relaxation
barrier (`collatz_conjecture_closed = False`). Does **not** close the Collatz conjecture.
-/

namespace CollatzAnalytic.TwoThirdsBitPolytopePhantomCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.BitAdderPolytopeFormalModelBase
open CollatzAnalytic.BitAdderPolytopeSoundnessBase

/-! ## 1. Elementary Strict-Ballot Slope Bound (`2/3 > log_3 2`) -/

/-- Elementary zero-logarithm bound: `3 * ballotMinM t ≤ 2 * t + 2` for all `t ≥ 1`. -/
theorem ballotMinM_le_two_thirds_succ {t : ℕ} (ht : 1 ≤ t) :
    3 * ballotMinM t ≤ 2 * t + 2 := by
  by_contra h; push Not at h
  have h1 : 3 ^ (3 * (ballotMinM t - 1)) ≤ 2 ^ (3 * t) := by
    rw [mul_comm 3 (ballotMinM t - 1), mul_comm 3 t, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (three_pow_pred_ballotMinM_le_two_pow t) 3
  have h2 : 2 ^ (3 * t) < 3 ^ (2 * t) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (by decide : 2 ^ 3 < 3 ^ 2) (by omega)
  have hlt : 3 * (ballotMinM t - 1) < 2 * t :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (lt_of_le_of_lt h1 h2)
  have hp := ballotMinM_pos t
  omega

/-! ## 2. Closed-Form 5-Bit-Support Rational Witness -/

/-- Closed-form bit coordinates `x_t[i]` entering `(2/3, 2/3, 0, ...)` at `t = 4`. -/
def phantomX (t i : ℕ) : ℝ :=
  match t, i with
  | 0, 0 => 1
  | 0, 1 => 1
  | 0, 2 => 2 / 3
  | 0, 3 => 1 / 3
  | 1, 0 => 1
  | 1, 1 => 2 / 3
  | 1, 2 => 2 / 3
  | 1, 3 => 1 / 3
  | 1, 4 => 1 / 3
  | 2, 0 => 2 / 3
  | 2, 1 => 1 / 3
  | 2, 2 => 2 / 3
  | 2, 3 => 2 / 3
  | 2, 4 => 2 / 3
  | 3, 0 => 2 / 3
  | 3, 1 => 2 / 3
  | 3, 5 => 1 / 3
  | _ + 4, 0 => 2 / 3
  | _ + 4, 1 => 2 / 3
  | _, _ => 0

/-- Matching full-adder sum coordinates `s_t[i]`. -/
def phantomS (t i : ℕ) : ℝ :=
  match t, i with
  | 0, 0 => 1
  | 0, 1 => 2 / 3
  | 0, 2 => 2 / 3
  | 0, 3 => 1 / 3
  | 0, 4 => 1 / 3
  | 1, 0 => 2 / 3
  | 1, 1 => 1 / 3
  | 1, 2 => 2 / 3
  | 1, 3 => 2 / 3
  | 1, 4 => 2 / 3
  | 2, 0 => 2 / 3
  | 2, 1 => 1 / 3
  | 2, 2 => 1 / 3
  | 2, 3 => 1 / 6
  | 2, 4 => 1 / 3
  | 2, 5 => 2 / 3
  | 3, 0 => 1
  | 3, 1 => 2 / 3
  | 3, 2 => 1 / 3
  | 3, 4 => 1 / 3
  | 3, 5 => 1 / 3
  | _ + 4, 0 => 1
  | _ + 4, 1 => 2 / 3
  | _ + 4, 2 => 1 / 3
  | _, _ => 0

/-- Matching full-adder carry coordinates `k_t[i]` (`k_t[0] = 1`). -/
def phantomK (t i : ℕ) : ℝ :=
  match t, i with
  | 0, 0 => 1
  | 0, 1 => 1
  | 0, 2 => 1
  | 0, 3 => 2 / 3
  | 0, 4 => 1 / 3
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, 2 => 1
  | 1, 3 => 2 / 3
  | 1, 4 => 1 / 3
  | 2, 0 => 1
  | 2, 1 => 2 / 3
  | 2, 2 => 2 / 3
  | 2, 3 => 5 / 6
  | 2, 4 => 1
  | 2, 5 => 2 / 3
  | 3, 0 => 1
  | 3, 1 => 2 / 3
  | 3, 2 => 1 / 3
  | _ + 4, 0 => 1
  | _ + 4, 1 => 2 / 3
  | _ + 4, 2 => 1 / 3
  | _, _ => 0

/-- One-hot `mod 3` distribution (`r3_t = (0, 0, 1)` for `t ≤ 2`, `(0, 1/3, 2/3)` for `t ≥ 3`). -/
def phantomR3 (t : ℕ) (j : Fin 3) : ℝ :=
  if t ≤ 2 then (if j = 2 then 1 else 0)
  else match j with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1 / 3
    | ⟨2, _⟩ => 2 / 3

/-- Uniformly spread binary-encoded ternary quotient coordinate `q3_t[p]`. -/
def phantomQ3 (B t _p : ℕ) : ℝ :=
  let W := bitWidth B t
  let nQ := q3Bits W
  let qShift := (altBitSum W (phantomX t) - (phantomR3 t 1 + 2 * phantomR3 t 2)) / 3 - (q3Min W : ℝ)
  qShift / (((2 ^ nQ - 1 : ℕ) : ℝ))

private lemma phantomX_box (t i : ℕ) : 0 ≤ phantomX t i ∧ phantomX t i ≤ 1 := by
  match t, i with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, _ + 4 => norm_num [phantomX]
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, _ + 5 => norm_num [phantomX]
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, _ + 5 => norm_num [phantomX]
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, _ + 6 => norm_num [phantomX]
  | _ + 4, 0 | _ + 4, 1 | _ + 4, _ + 2 => norm_num [phantomX]

private lemma phantomX_zero_hi {B : ℕ} (hB : 4 ≤ B) (t i : ℕ) (hi : bitWidth B t ≤ i) :
    phantomX t i = 0 := by
  match t with
  | 0 =>
      have : 4 ≤ i := by rw [bitWidth_zero hB] at hi; omega
      match i with | n + 4 => rfl
  | 1 =>
      have : 5 ≤ i := by rw [bitWidth_one hB] at hi; omega
      match i with | n + 5 => rfl
  | 2 =>
      have : 6 ≤ i := by rw [bitWidth_two hB] at hi; omega
      match i with | n + 6 => rfl
  | 3 =>
      have : 6 ≤ i := le_trans (bitWidth_three_ge_six hB) hi
      match i with | n + 6 => rfl
  | n + 4 =>
      have : 4 ≤ i := le_trans (bitWidth_ge_four hB (n + 4)) hi
      match i with | m + 2 => rfl

private lemma phantom_adder_hull (t i : ℕ) :
    FullAdderHull (phantomX t i) (phantomX t (i + 1)) (phantomK t i) (phantomS t i) (phantomK t (i + 1)) := by
  match t, i with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, _ + 5 => norm_num [FullAdderHull, phantomX, phantomK, phantomS]
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, _ + 5 => norm_num [FullAdderHull, phantomX, phantomK, phantomS]
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 2, _ + 6 => norm_num [FullAdderHull, phantomX, phantomK, phantomS]
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, _ + 6 => norm_num [FullAdderHull, phantomX, phantomK, phantomS]
  | _ + 4, 0 | _ + 4, 1 | _ + 4, 2 | _ + 4, _ + 3 => norm_num [FullAdderHull, phantomX, phantomK, phantomS]

private lemma phantom_mux_hull (t i : ℕ) :
    MuxHull (phantomX t 0) (phantomX t (i + 1)) (phantomS t i) (phantomX (t + 1) i) := by
  match t, i with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, _ + 5 => norm_num [MuxHull, phantomX, phantomS]
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, _ + 5 => norm_num [MuxHull, phantomX, phantomS]
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 2, _ + 6 => norm_num [MuxHull, phantomX, phantomS]
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, _ + 6 => norm_num [MuxHull, phantomX, phantomS]
  | _ + 4, 0 | _ + 4, 1 | _ + 4, 2 | _ + 4, _ + 3 => norm_num [MuxHull, phantomX, phantomS]

private lemma phantomX_lsb (t : ℕ) : phantomX t 0 = if t ≤ 1 then 1 else 2 / 3 := by
  match t with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => simp [phantomX]

private lemma phantomX_lsb_sum (n : ℕ) :
    ∑ j ∈ Finset.range n, phantomX j 0 =
      match n with
      | 0 => 0
      | 1 => 1
      | k + 2 => (2 * (k + 2) + 2 : ℝ) / 3 := by
  induction n with
  | zero => simp
  | succ m ih =>
      match m with
      | 0 => norm_num [phantomX]
      | 1 => norm_num [Finset.sum_range_succ, phantomX]
      | k + 2 =>
          rw [Finset.sum_range_succ, ih]
          have : phantomX (k + 2) 0 = 2 / 3 := by simp [phantomX_lsb]
          rw [this]; push_cast; ring

private lemma phantomX_lsb_window_sum (t km : ℕ) :
    ∑ j ∈ Finset.range km, phantomX (t + j) 0 ≤ (km : ℝ) := by
  calc _ ≤ ∑ _j ∈ Finset.range km, (1 : ℝ) := Finset.sum_le_sum fun j _ => (phantomX_box (t + j) 0).2
    _ = (km : ℝ) := by simp

private lemma phantomX_lsb_window_le_two_thirds_plus {t km : ℕ} (hkm : 5 ≤ km) :
    ∑ j ∈ Finset.range km, phantomX (t + j) 0 ≤ (km - 1 : ℝ) := by
  have hbound : ∑ j ∈ Finset.range km, phantomX (t + j) 0 ≤ 2 + (2 / 3 : ℝ) * (km - 2 : ℕ) := by
    have hsplit : ∑ j ∈ Finset.range km, phantomX (t + j) 0 ≤
        (if t = 0 then (1 : ℝ) else if t = 1 then 1 else 2 / 3) +
        (if t = 0 then (1 : ℝ) else 2 / 3) +
        ∑ j ∈ Finset.range (km - 2), (2 / 3 : ℝ) := by
      have hre : km = 2 + (km - 2) := by omega
      rw [hre, Finset.sum_range_add]
      have hhead : ∑ j ∈ Finset.range 2, phantomX (t + j) 0 = phantomX t 0 + phantomX (t + 1) 0 := by
        simp [Finset.sum_range_succ]
      rw [hhead]
      have htail : ∑ j ∈ Finset.range (km - 2), phantomX (t + (2 + j)) 0 =
          ∑ _j ∈ Finset.range (km - 2), (2 / 3 : ℝ) :=
        Finset.sum_congr rfl fun j _ => by simp [phantomX_lsb, show ¬ (t + (2 + j) ≤ 1) by omega]
      rw [htail]
      match t with
      | 0 => norm_num [phantomX]
      | 1 => norm_num [phantomX]
      | n + 2 => norm_num [phantomX_lsb]
    have h2 : (if t = 0 then (1 : ℝ) else if t = 1 then 1 else 2 / 3) + (if t = 0 then (1 : ℝ) else 2 / 3) ≤ 2 := by
      split_ifs <;> norm_num
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsplit
    linarith
  have hsub : ((km - 2 : ℕ) : ℝ) = (km : ℝ) - 2 := Nat.cast_sub (by omega)
  have hkmR : (5 : ℝ) ≤ (km : ℝ) := by exact_mod_cast hkm
  rw [hsub] at hbound; linarith

private lemma phantomX_ge4 (k i : ℕ) : phantomX (k + 4) i = if i ≤ 1 then 2 / 3 else 0 := by
  cases i with
  | zero => rfl
  | succ j => cases j <;> rfl

private lemma phantom_v2_prefix_bit {B : ℕ} (_hB : 4 ≤ B) {t km i : ℕ}
    (hkm2 : 2 ≤ km) (hi : i < km) :
    ∑ j ∈ Finset.range km, phantomX (t + j) 0 - phantomX t i ≤ (km - 1 : ℝ) := by
  by_cases hkm5 : 5 ≤ km
  · have := phantomX_lsb_window_le_two_thirds_plus (t := t) hkm5
    have hx_nn := (phantomX_box t i).1
    linarith
  · have hsum_le : ∑ j ∈ Finset.range km, phantomX (t + j) 0 =
        ∑ j ∈ Finset.range km, (if t + j ≤ 1 then (1 : ℝ) else 2 / 3) :=
      Finset.sum_congr rfl fun j _ => phantomX_lsb (t + j)
    rw [hsum_le]
    have hkm_cases : km = 2 ∨ km = 3 ∨ km = 4 := by omega
    rcases hkm_cases with rfl | rfl | rfl
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      by_cases ht3 : t ≤ 3
      · interval_cases t <;> interval_cases i <;> norm_num [phantomX]
      · have hx : phantomX t i = if i ≤ 1 then 2 / 3 else 0 := by
          match t with | n + 4 => exact phantomX_ge4 n i
        rw [hx]
        interval_cases i <;> norm_num [show ¬ (t ≤ 1) by omega, show ¬ (t + 1 ≤ 1) by omega]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      by_cases ht3 : t ≤ 3
      · interval_cases t <;> interval_cases i <;> norm_num [phantomX]
      · have hx : phantomX t i = if i ≤ 1 then 2 / 3 else 0 := by
          match t with | n + 4 => exact phantomX_ge4 n i
        rw [hx]
        interval_cases i <;> norm_num [show ¬ (t ≤ 1) by omega, show ¬ (t + 1 ≤ 1) by omega, show ¬ (t + 2 ≤ 1) by omega]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      by_cases ht3 : t ≤ 3
      · interval_cases t <;> interval_cases i <;> norm_num [phantomX]
      · have hx : phantomX t i = if i ≤ 1 then 2 / 3 else 0 := by
          match t with | n + 4 => exact phantomX_ge4 n i
        rw [hx]
        interval_cases i <;> norm_num [show ¬ (t ≤ 1) by omega, show ¬ (t + 1 ≤ 1) by omega, show ¬ (t + 2 ≤ 1) by omega, show ¬ (t + 3 ≤ 1) by omega]

private lemma phantom_r3_box_sum (t : ℕ) :
    phantomR3 t 0 + phantomR3 t 1 + phantomR3 t 2 = 1 ∧
      ∀ j : Fin 3, 0 ≤ phantomR3 t j ∧ phantomR3 t j ≤ 1 := by
  by_cases ht : t ≤ 2
  · refine ⟨by simp [phantomR3, ht], fun j => by fin_cases j <;> norm_num [phantomR3, ht]⟩
  · refine ⟨by simp [phantomR3, ht]; norm_num, fun j => by fin_cases j <;> norm_num [phantomR3, ht]⟩

private lemma phantom_r3_mux (t : ℕ) :
    Mod3MuxHull (phantomX t 0) (phantomR3 t) (phantomR3 (t + 1)) := by
  refine ⟨(phantom_r3_box_sum t).1, (phantom_r3_box_sum t).2, ?_, ?_, ?_⟩
  all_goals
    match t with
    | 0 => norm_num [Mod3MuxHull, MuxHull, phantomX, phantomR3]
    | 1 => norm_num [Mod3MuxHull, MuxHull, phantomX, phantomR3]
    | 2 => norm_num [Mod3MuxHull, MuxHull, phantomX, phantomR3]
    | 3 => norm_num [Mod3MuxHull, MuxHull, phantomX, phantomR3]
    | _ + 4 => norm_num [Mod3MuxHull, MuxHull, phantomX, phantomR3]

private lemma phantom_q3_box {B : ℕ} (hB : 4 ≤ B) (t p : ℕ) :
    0 ≤ phantomQ3 B t p ∧ phantomQ3 B t p ≤ 1 := by
  set W := bitWidth B t
  have hW4 : 4 ≤ W := bitWidth_ge_four hB t
  have hspan : 2 * W + 2 < 2 ^ q3Bits W := q3_span_covers (by omega)
  have hden_pos : (0 : ℝ) < ((2 ^ q3Bits W - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 ^ q3Bits W - 1 := by omega
    exact_mod_cast this
  have hs_lo : -(W : ℝ) ≤ altBitSum W (phantomX t) := by
    calc -(W : ℝ) = ∑ _i ∈ Finset.range W, (-1 : ℝ) := by simp
      _ ≤ altBitSum W (phantomX t) := Finset.sum_le_sum fun i _ => by
          have hb := phantomX_box t i
          by_cases he : Even i <;> simp only [he, ↓reduceIte] <;> linarith
  have hs_hi : altBitSum W (phantomX t) ≤ (W : ℝ) := by
    calc altBitSum W (phantomX t) ≤ ∑ _i ∈ Finset.range W, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have hb := phantomX_box t i
          by_cases he : Even i <;> simp only [he, ↓reduceIte] <;> linarith
      _ = (W : ℝ) := by simp
  have hr_bd : 0 ≤ phantomR3 t 1 + 2 * phantomR3 t 2 ∧ phantomR3 t 1 + 2 * phantomR3 t 2 ≤ 2 := by
    by_cases ht : t ≤ 2 <;> norm_num [phantomR3, ht]
  have hq_lo : 0 ≤ (altBitSum W (phantomX t) - (phantomR3 t 1 + 2 * phantomR3 t 2)) / 3 - (q3Min W : ℝ) := by
    simp only [q3Min]; push_cast
    have hWR : (4 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW4
    linarith
  have hq_hi : (altBitSum W (phantomX t) - (phantomR3 t 1 + 2 * phantomR3 t 2)) / 3 - (q3Min W : ℝ) ≤
      ((2 ^ q3Bits W - 1 : ℕ) : ℝ) := by
    simp only [q3Min]; push_cast
    have hden_ge : (2 * W + 2 : ℝ) ≤ ((2 ^ q3Bits W - 1 : ℕ) : ℝ) := by
      have : 2 * W + 2 ≤ 2 ^ q3Bits W - 1 := by omega
      exact_mod_cast this
    have hWR : (4 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW4
    linarith
  dsimp only [phantomQ3]
  exact ⟨div_nonneg hq_lo hden_pos.le, (div_le_one hden_pos).mpr hq_hi⟩

/-- Explicit closed-form `2/3`-stationary rational point valid for ALL `B ≥ 4` and ALL `L ≥ 1`. -/
def twoThirdsPhantomPoint (B L : ℕ) (hB : 4 ≤ B) : CollatzMod3PolytopePoint B L where
  x := phantomX
  s := phantomS
  k := phantomK
  r3 := phantomR3
  q3 := phantomQ3 B
  x_box := phantomX_box
  x_zero_hi := phantomX_zero_hi hB
  x0_odd := rfl
  cin_one := fun t _ => by match t with | 0 | 1 | 2 | 3 | _ + 4 => rfl
  adder_hull := fun t _ i _ => phantom_adder_hull t i
  mux_hull := fun t _ i _ => phantom_mux_hull t i
  ballot_ge := fun t _ => by
    rw [phantomX_lsb_sum (t + 1)]
    match t with
    | 0 =>
        have : ballotMinM 1 = 1 := le_antisymm (ballotMinM_le_of_lt (by norm_num)) (ballotMinM_pos 1)
        simp [this]
    | k + 1 =>
        have hslope := ballotMinM_le_two_thirds_succ (t := k + 2) (by omega)
        have hR : (3 : ℝ) * (ballotMinM (k + 2) : ℝ) ≤ 2 * (k + 2 : ℝ) + 2 := by exact_mod_cast hslope
        show (ballotMinM (k + 2) : ℝ) ≤ (2 * ((k : ℝ) + 2) + 2) / 3
        linarith
  v2_one_run := fun t _ => by
    have hW4 := bitWidth_ge_four hB t
    have := phantomX_lsb_window_le_two_thirds_plus (t := t) (km := bitWidth B t + 1) (by omega)
    push_cast at this; linarith
  v2_prefix_bit := fun t km i hkm2 _ _ hi => phantom_v2_prefix_bit hB hkm2 hi
  zero_run_pos := fun t _ => by
    have hW4 := bitWidth_ge_four hB t
    calc (1 : ℝ) = phantomX t 0 + (1 - phantomX t 0) := by ring
      _ ≤ (phantomX t 0 + phantomX (t + 1) 0) := by
          have h1 := phantomX_lsb t; have h2 := phantomX_lsb (t + 1)
          rw [h1, h2]; split_ifs <;> norm_num
      _ ≤ ∑ j ∈ Finset.range (bitWidth B t), phantomX (t + j) 0 := by
          have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (bitWidth B t) := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            exact Finset.mem_range.mpr (by omega)
          calc phantomX t 0 + phantomX (t + 1) 0
              = ∑ j ∈ ({0, 1} : Finset ℕ), phantomX (t + j) 0 := by simp
            _ ≤ ∑ j ∈ Finset.range (bitWidth B t), phantomX (t + j) 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (phantomX_box _ _).1
  r3_box_sum := fun t _ => phantom_r3_box_sum t
  r3_mux := fun t _ => phantom_r3_mux t
  q3_box := fun t _ p _ => phantom_q3_box hB t p
  q3_eq := fun t _ => by
    set W := bitWidth B t
    set nQ := q3Bits W
    have hW4 : 4 ≤ W := bitWidth_ge_four hB t
    have hspan : 2 * W + 2 < 2 ^ nQ := q3_span_covers W
    have hgeom : ∑ p ∈ Finset.range nQ, ((2 ^ p : ℕ) : ℝ) = ((2 ^ nQ - 1 : ℕ) : ℝ) := by
      have hg : ∑ p ∈ Finset.range nQ, 2 ^ p = 2 ^ nQ - 1 := by
        induction nQ with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, ihm, pow_succ]; have := Nat.one_le_pow m 2 (by decide); omega
      exact_mod_cast hg
    have hden_ne : ((2 ^ nQ - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 1 ≤ 2 ^ nQ - 1 := by omega
      exact_mod_cast (by omega : 2 ^ nQ - 1 ≠ 0)
    have hsum : ∑ p ∈ Finset.range nQ, ((2 ^ p : ℕ) : ℝ) * phantomQ3 B t p =
        (altBitSum W (phantomX t) - (phantomR3 t 1 + 2 * phantomR3 t 2)) / 3 - (q3Min W : ℝ) := by
      dsimp only [phantomQ3]
      rw [← Finset.sum_mul, hgeom]
      change ((2 ^ nQ - 1 : ℕ) : ℝ) *
          (((altBitSum W (phantomX t) - (phantomR3 t 1 + 2 * phantomR3 t 2)) / 3 - (q3Min W : ℝ)) /
            ((2 ^ nQ - 1 : ℕ) : ℝ)) = _
      exact mul_div_cancel₀ _ hden_ne
    rw [hsum]; ring

/-! ## 3. Farkas Impossibility & Principal Declaration `#617` -/

/-- **Farkas Impossibility (`0` Axioms, Side B):** No non-negative linear combination of valid
inequalities on `CollatzMod3PolytopePoint B L` can certify `0 < -rhs` (refute feasibility). -/
theorem no_farkas_refutation_collatz_mod3_polytope {B L : ℕ} (hB : 4 ≤ B)
    {ι : Type*} (J : Finset ι) (f : ι → CollatzMod3PolytopePoint B L → ℝ) (b μ : ι → ℝ)
    (hμ : ∀ j ∈ J, 0 ≤ μ j)
    (hvalid : ∀ j ∈ J, ∀ P : CollatzMod3PolytopePoint B L, f j P ≤ b j) :
    ∑ j ∈ J, μ j * f j (twoThirdsPhantomPoint B L hB) ≤ ∑ j ∈ J, μ j * b j :=
  Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hvalid j hj _) (hμ j hj)

/-- **Principal Declaration `#617` (`0` Extra Axioms, Side B):**
Exact `2/3`-stationary rational phantom and `mod 3` lifting impossibility for all `B ≥ 4, L ≥ 1`:
1. Integer strict-ballot orbit soundness into `CollatzMod3PolytopePoint B L`.
2. Non-emptiness for all `B ≥ 4, L ≥ 1` with explicit strict-ballot parity sum `(2 * L + 2) / 3`
   (`L ≥ 2`), surviving all full-adder, mux, `v_2(x_t + 1)`, `0`-run, and `mod 3` quotient constraints.
3. Certified integrality-gap witness at `(B, L) = (4, 7)` (empty binary hull, non-empty LP hull).
4. Farkas impossibility for every finite family of valid inequalities on `CollatzMod3PolytopePoint B L`. -/
theorem two_thirds_bit_polytope_phantom_and_mod3_lifting_impossibility :
    (∀ B L x₀ : ℕ, 4 ≤ B → Odd x₀ → x₀ < 2 ^ B →
      (∀ t < L, 2 ^ (t + 1) < 3 ^ oddCount x₀ (t + 1)) →
      ∃ P : CollatzMod3PolytopePoint B L,
        (∀ t i, P.x t i = 0 ∨ P.x t i = 1) ∧
        (∀ t < L, P.x t 0 = ((collatzOrbit x₀ t % 2 : ℕ) : ℝ))) ∧
    (∀ B L : ℕ, 4 ≤ B → 1 ≤ L →
      ∃ P : CollatzMod3PolytopePoint B L,
        (2 ≤ L → ∑ j ∈ Finset.range L, P.x j 0 = (2 * (L : ℝ) + 2) / 3) ∧
        (∀ t, 4 ≤ t → P.x t 0 = 2 / 3 ∧ P.x t 1 = 2 / 3 ∧ ∀ i, 2 ≤ i → P.x t i = 0)) ∧
    ((¬ ∃ P : CollatzMod3PolytopePoint 4 7, ∀ t i, P.x t i = 0 ∨ P.x t i = 1) ∧
      Nonempty (CollatzMod3PolytopePoint 4 7)) ∧
    (∀ B L : ℕ, 4 ≤ B → ∀ (J : Finset ℕ) (f : ℕ → CollatzMod3PolytopePoint B L → ℝ) (b μ : ℕ → ℝ),
      (∀ j ∈ J, 0 ≤ μ j) →
      (∀ j ∈ J, ∀ P : CollatzMod3PolytopePoint B L, f j P ≤ b j) →
      (∀ P : CollatzMod3PolytopePoint B L, ∑ j ∈ J, μ j * f j P = 0) →
      0 ≤ ∑ j ∈ J, μ j * b j) := by
  refine ⟨fun _ _ _ hB hodd hlt hbal => integer_strict_ballot_orbit_mem_polytope hB hodd hlt hbal,
    fun B L hB _ => ⟨twoThirdsPhantomPoint B L hB, fun hL2 => ?_, fun t ht => ?_⟩,
    ⟨no_binary_polytope_point_B4_L7, ⟨twoThirdsPhantomPoint 4 7 (by decide)⟩⟩,
    fun B L hB J f b μ hμ hvalid hzero => ?_⟩
  · show ∑ j ∈ Finset.range L, phantomX j 0 = (2 * (L : ℝ) + 2) / 3
    rw [phantomX_lsb_sum L]
    match L with
    | k + 2 => push_cast; ring
  · match t with
    | k + 4 =>
        refine ⟨rfl, rfl, fun i hi => ?_⟩
        match i with
        | m + 2 => rfl
  · have h := no_farkas_refutation_collatz_mod3_polytope hB J f b μ hμ hvalid
    rwa [hzero (twoThirdsPhantomPoint B L hB)] at h

end

end CollatzAnalytic.TwoThirdsBitPolytopePhantomCore

/- APAF Bioinformatics | TwoThirdsBitPolytopePhantomCore.lean | Approved | 2026-12-22 -/
