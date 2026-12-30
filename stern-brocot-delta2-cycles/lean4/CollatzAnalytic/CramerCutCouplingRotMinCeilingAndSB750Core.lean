/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.B2MacroPhaseAutomatonAndMiMFloorBase
import CollatzAnalytic.SpikeQuotientLockAndPrefixTelescopingBase

/-!
# Pointwise `2x2` Cramer Cut Laws, Rotation-Minimal Ceiling & `SB #750` Core (`SB #750` File 3)

Standalone pure-Mathlib, zero-axiom formalisation of `W97-A1a` and the principal bundled
`SB #750` theorem (zero legacy `#613`/`#614`/`#689` hub imports, zero direct `MeasureTheory`,
zero direct `Padic`, zero `maxHeartbeats` or `maxRecDepth` overrides, zero `sorryAx`, zero
`Lean.ofReduceBool`; strictly excludes `W97-A1b`, `W97-B1b`, `W97-C1b` per Pattern #9;
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`). Reconciles
`W97-CAVEAT-1` and `W97-CAVEAT-6`:

1. **Pointwise `2 × 2` Cramer cut laws & sign-cone separation (`W97-A1a`(i)):**
   `c C(A_j) = 2^j x_j - 3^t x_0` and `c C(B_j) = 2^{S - j} x_0 - 3^{m - t} x_j`; on every
   interior-weight cut `0 < t < m` (`x_0 > 0`), `c > 0` forces
   `3^t / 2^j < x_j / x_0 < 2^{S - j} / 3^{m - t}`, whereas `c < 0` reverses both strictly.
2. **Endpoint-pinned sub-word carry envelopes (`W97-A1a`(ii)):**
   `3^t - 2^t ≤ C(v) ≤ 2^{L - t}(3^t - 2^t)`, tightened when `v.head? = some true` (`1 ≤ t`)
   to `C(v) ≤ 3^{t - 1} + 2^{L - t + 1}(3^{t - 1} - 2^{t - 1}) < 2^{L - t} 3^t`, and when
   `v.getLast? = some false` (`t < L`) to `C(v) ≤ 2^{L - t - 1}(3^t - 2^t)`.
3. **Universal `0`-axiom Cramer rotation-minimal global carry ceiling (`W97-A1a`(iii),
   `W97-CAVEAT-6`):**
   Across ALL `D = 2^S - 3^m > 0` carry-rotation-minimal words (including non-coprime):
   `3 C(w) ≤ m * 2^S - (2^m - 1)` (sharp equality at `(2, 1)`, `w = 10`).
4. **Interior mid-cut `HasTwoLogMeasure 9 C₉` sub-slope valley pinching (`W97-A1a`(iv),
   `W97-CAVEAT-1`, `W97-CAVEAT-6`):**
   Strictly for interior cuts `1 ≤ j < S` (`1 ≤ t ≤ j`, `w_0 = true`, `c ≥ 1`, `x_0 = min x_i > 0`):
   `3^{m - t} < 2^{S - j}`, `c (3^{m - t} - 2^{m - t}) ≤ (2^{S - j} - 3^{m - t}) x_0`, and
   either `2^j < 3^t` or `3^t < 2^j ∧ x_0 < c * C₉ * j^9 * 2^{j - t}`.
5. **Principal bundled `SB #750` theorem
   (`w97_f3_b2_macro_automaton_spike_quotient_lock_and_cramer_rotmin_core`).**
-/

namespace CollatzAnalytic.CramerCutCouplingRotMinCeilingAndSB750Core

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742
open CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase
open CollatzAnalytic.MultiRotMomentsAndCappedPadicBase
open CollatzAnalytic.B2MacroPhaseAutomatonAndMiMFloorBase
open CollatzAnalytic.SpikeQuotientLockAndPrefixTelescopingBase

/-! ## 1. Elementary `blockCarry` Helpers -/

private lemma cc_blockOnes_le_length : ∀ v : List Bool, blockOnes v ≤ v.length
  | [] => by simp [blockOnes]
  | b :: bs => by
      have ih := cc_blockOnes_le_length bs
      cases b <;> simp [blockOnes] <;> omega

private lemma cc_blockCarry_nonneg : ∀ v : List Bool, 0 ≤ blockCarry v
  | [] => by simp [blockCarry]
  | b :: bs => by
      have ih := cc_blockCarry_nonneg bs
      cases b <;> simp [blockCarry] <;> positivity

private lemma cc_blockCarry_pos_of_ones {v : List Bool} (hv : 1 ≤ blockOnes v) :
    0 < blockCarry v := by
  induction v with
  | nil => simp [blockOnes] at hv
  | cons b bs ih =>
      cases b
      · simp only [blockOnes, Bool.false_eq_true, ↓reduceIte, zero_add] at hv
        simp only [blockCarry, Bool.false_eq_true, ↓reduceIte, add_zero]
        linarith [ih hv]
      · simp only [blockCarry, ↓reduceIte]
        have := cc_blockCarry_nonneg bs
        have : (0 : ℤ) < (3 : ℤ) ^ blockOnes bs := by positivity
        linarith

private lemma cc_blockCarry_pos_head_true (bs : List Bool) :
    (3 : ℤ) ^ blockOnes bs ≤ blockCarry (true :: bs) := by
  simp only [blockCarry, ↓reduceIte]
  linarith [cc_blockCarry_nonneg bs]

private lemma cc_blockCarry_sum_decomp (w : List Bool) :
    blockCarry w = ∑ j ∈ Finset.range w.length,
      if w.getD j false = true then (2 : ℤ) ^ j * (3 : ℤ) ^ (blockOnes w - blockOnes (w.take j) - 1)
      else 0 := by
  induction w with
  | nil => simp [blockCarry]
  | cons b bs ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.take_zero, blockOnes,
        pow_zero, one_mul, Nat.sub_zero]
      have hsum_eq : ∑ k ∈ Finset.range bs.length,
          (if bs.getD k false = true then
            (2 : ℤ) ^ (k + 1) * (3 : ℤ) ^ ((if b = true then 1 else 0) + blockOnes bs -
              ((if b = true then 1 else 0) + blockOnes (bs.take k)) - 1)
          else 0) = 2 * blockCarry bs := by
        rw [ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        cases b <;> cases hbk : bs.getD k false <;> simp only [↓reduceIte, Bool.false_eq_true,
          mul_zero, zero_add]
        · rw [pow_succ']; ring
        · rw [pow_succ']
          have : 1 + blockOnes bs - (1 + blockOnes (bs.take k)) - 1 =
              blockOnes bs - blockOnes (bs.take k) - 1 := by omega
          rw [this]; ring
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, blockCarry,
          List.take_succ_cons, blockOnes]
        simpa [Bool.false_eq_true, zero_add] using hsum_eq.symm
      · simp only [↓reduceIte, blockCarry, List.take_succ_cons, blockOnes]
        have hsub : 1 + blockOnes bs - 1 = blockOnes bs := by omega
        rw [hsub]
        have htail : ∑ k ∈ Finset.range bs.length,
            (if bs.getD k false = true then
              (2 : ℤ) ^ (k + 1) * (3 : ℤ) ^ (1 + blockOnes bs - (1 + blockOnes (bs.take k)) - 1)
            else 0) = 2 * blockCarry bs := by
          simpa using hsum_eq
        rw [htail]

private lemma cc_sum_two_pow_ones_ge (w : List Bool) :
    (2 : ℤ) ^ blockOnes w - 1 ≤
      ∑ j ∈ Finset.range w.length, if w.getD j false = true then (2 : ℤ) ^ j else 0 := by
  induction w with
  | nil => simp [blockOnes]
  | cons b bs ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero]
      have htail : ∑ k ∈ Finset.range bs.length,
          (if bs.getD k false = true then (2 : ℤ) ^ (k + 1) else 0) =
          2 * ∑ k ∈ Finset.range bs.length,
            if bs.getD k false = true then (2 : ℤ) ^ k else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        cases bs.getD k false <;> simp [pow_succ']
      rw [htail]
      cases b
      · simp only [blockOnes, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
        have : (1 : ℤ) ≤ (2 : ℤ) ^ blockOnes bs := by
          exact_mod_cast Nat.one_le_pow (blockOnes bs) 2 (by decide)
        linarith
      · simp only [blockOnes, ↓reduceIte]
        rw [show 1 + blockOnes bs = blockOnes bs + 1 by omega, pow_succ']; linarith

private lemma cc_blockOnes_take_lt_of_getD_true {w : List Bool} {j : ℕ}
    (hj : j < w.length) (h : w.getD j false = true) :
    blockOnes (w.take j) < blockOnes w := by
  have hsp : w = w.take j ++ [true] ++ w.drop (j + 1) := by
    have ht : w.take (j + 1) = w.take j ++ [w.getD j false] := by
      rw [List.take_succ_eq_append_getElem hj]; simp [List.getD, List.getElem?_eq_getElem hj]
    nth_rw 1 [← List.take_append_drop (j + 1) w, ht, h]
  have h1 := congrArg blockOnes hsp
  simp only [blockOnes_append, blockOnes, ↓reduceIte, add_zero] at h1
  omega

private lemma cc_count_ones_sum (w : List Bool) :
    (∑ j ∈ Finset.range w.length, if w.getD j false = true then (1 : ℤ) else 0) =
      (blockOnes w : ℤ) := by
  induction w with
  | nil => simp [blockOnes]
  | cons b bs ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, ih, blockOnes]
      cases b <;> simp [add_comm]

/-! ## 2. Pointwise `2 × 2` Cramer Cut Laws & Sign-Cone Separation (`W97-A1a`(i)) -/

/-- **`W97-A1a`(i): Exact pointwise `2 × 2` Cramer cut laws & interior sign-cone separation.** -/
theorem pointwise_2x2_cramer_cut_laws_and_sign_cone
    {w : List Bool} (hw : 1 ≤ w.length) {c : ℤ} (xs : ℕ → ℤ)
    (hD : blockDenom w ≠ 0)
    (hcyc : ∀ j ≤ w.length, blockDenom w * xs j = c * blockCarry (wordRot w j)) :
    ∀ j ≤ w.length,
      let A := w.take j
      let B := w.drop j
      let t := blockOnes A
      let m := blockOnes w
      let S := w.length
      (c * blockCarry A = (2 : ℤ) ^ j * xs j - (3 : ℤ) ^ t * xs 0 ∧
       c * blockCarry B = (2 : ℤ) ^ (S - j) * xs 0 - (3 : ℤ) ^ (m - t) * xs j) ∧
      (0 < t → t < m → 0 < xs 0 → 0 < c →
        (3 : ℝ) ^ t / (2 : ℝ) ^ j < (xs j : ℝ) / (xs 0 : ℝ) ∧
        (xs j : ℝ) / (xs 0 : ℝ) < (2 : ℝ) ^ (S - j) / (3 : ℝ) ^ (m - t)) ∧
      (0 < t → t < m → 0 < xs 0 → c < 0 →
        (xs j : ℝ) / (xs 0 : ℝ) < (3 : ℝ) ^ t / (2 : ℝ) ^ j ∧
        (2 : ℝ) ^ (S - j) / (3 : ℝ) ^ (m - t) < (xs j : ℝ) / (xs 0 : ℝ)) := by
  intro j hj A B t m S
  have helim := (subword_and_dual_prefix_suffix_elimination hw).2 j hj
  have hx0 : blockDenom w * xs 0 = c * blockCarry w := by
    have := hcyc 0 (Nat.zero_le _); rwa [wordRot_of_dvd (dvd_zero _)] at this
  have hxj := hcyc j hj
  have hA_eq : c * blockCarry A = (2 : ℤ) ^ j * xs j - (3 : ℤ) ^ t * xs 0 :=
    mul_left_cancel₀ hD (by
      calc blockDenom w * (c * blockCarry A)
          = c * (blockDenom w * blockCarry A) := by ring
        _ = c * ((2 : ℤ) ^ j * blockCarry (wordRot w j) - (3 : ℤ) ^ t * blockCarry w) := by
            rw [← helim.1]
        _ = (2 : ℤ) ^ j * (c * blockCarry (wordRot w j)) - (3 : ℤ) ^ t * (c * blockCarry w) := by
            ring
        _ = (2 : ℤ) ^ j * (blockDenom w * xs j) - (3 : ℤ) ^ t * (blockDenom w * xs 0) := by
            rw [← hxj, ← hx0]
        _ = blockDenom w * ((2 : ℤ) ^ j * xs j - (3 : ℤ) ^ t * xs 0) := by ring)
  have hB_eq : c * blockCarry B = (2 : ℤ) ^ (S - j) * xs 0 - (3 : ℤ) ^ (m - t) * xs j :=
    mul_left_cancel₀ hD (by
      calc blockDenom w * (c * blockCarry B)
          = c * (blockDenom w * blockCarry B) := by ring
        _ = c * ((2 : ℤ) ^ (S - j) * blockCarry w - (3 : ℤ) ^ (m - t) * blockCarry (wordRot w j)) := by
            rw [← helim.2]
        _ = (2 : ℤ) ^ (S - j) * (c * blockCarry w) - (3 : ℤ) ^ (m - t) * (c * blockCarry (wordRot w j)) := by
            ring
        _ = (2 : ℤ) ^ (S - j) * (blockDenom w * xs 0) - (3 : ℤ) ^ (m - t) * (blockDenom w * xs j) := by
            rw [← hx0, ← hxj]
        _ = blockDenom w * ((2 : ℤ) ^ (S - j) * xs 0 - (3 : ℤ) ^ (m - t) * xs j) := by ring)
  have hones_B : blockOnes B = m - t := by
    have h := blockOnes_append A B; rw [List.take_append_drop] at h; omega
  refine ⟨⟨hA_eq, hB_eq⟩, fun ht0 htm hx0_pos hc_pos => ?_, fun ht0 htm hx0_pos hc_neg => ?_⟩
  · have hCA : 0 < blockCarry A := cc_blockCarry_pos_of_ones ht0
    have hCB : 0 < blockCarry B := cc_blockCarry_pos_of_ones (by omega)
    have h1 : (3 : ℝ) ^ t * (xs 0 : ℝ) < (2 : ℝ) ^ j * (xs j : ℝ) := by
      exact_mod_cast (by nlinarith [hA_eq, hCA, hc_pos] : (3 : ℤ) ^ t * xs 0 < (2 : ℤ) ^ j * xs j)
    have h2 : (3 : ℝ) ^ (m - t) * (xs j : ℝ) < (2 : ℝ) ^ (S - j) * (xs 0 : ℝ) := by
      exact_mod_cast (by nlinarith [hB_eq, hCB, hc_pos] :
        (3 : ℤ) ^ (m - t) * xs j < (2 : ℤ) ^ (S - j) * xs 0)
    have hx0r : (0 : ℝ) < (xs 0 : ℝ) := by exact_mod_cast hx0_pos
    exact ⟨(div_lt_div_iff₀ (by positivity) hx0r).mpr (by linarith),
      (div_lt_div_iff₀ hx0r (by positivity)).mpr (by linarith)⟩
  · have hCA : 0 < blockCarry A := cc_blockCarry_pos_of_ones ht0
    have hCB : 0 < blockCarry B := cc_blockCarry_pos_of_ones (by omega)
    have h1 : (2 : ℝ) ^ j * (xs j : ℝ) < (3 : ℝ) ^ t * (xs 0 : ℝ) := by
      exact_mod_cast (by nlinarith [hA_eq, hCA, hc_neg] : (2 : ℤ) ^ j * xs j < (3 : ℤ) ^ t * xs 0)
    have h2 : (2 : ℝ) ^ (S - j) * (xs 0 : ℝ) < (3 : ℝ) ^ (m - t) * (xs j : ℝ) := by
      exact_mod_cast (by nlinarith [hB_eq, hCB, hc_neg] :
        (2 : ℤ) ^ (S - j) * xs 0 < (3 : ℤ) ^ (m - t) * xs j)
    have hx0r : (0 : ℝ) < (xs 0 : ℝ) := by exact_mod_cast hx0_pos
    exact ⟨(div_lt_div_iff₀ hx0r (by positivity)).mpr (by linarith),
      (div_lt_div_iff₀ (by positivity) hx0r).mpr (by linarith)⟩

/-! ## 3. Endpoint-Pinned Sub-Word Carry Envelopes (`W97-A1a`(ii)) -/

/-- **`W97-A1a`(ii): Exact unconstrained and endpoint-pinned sub-word carry envelopes.** -/
theorem endpoint_pinned_subword_carry_envelopes (v : List Bool) :
    let L := v.length
    let t := blockOnes v
    ((3 : ℤ) ^ t - (2 : ℤ) ^ t ≤ blockCarry v ∧
      blockCarry v ≤ (2 : ℤ) ^ (L - t) * ((3 : ℤ) ^ t - (2 : ℤ) ^ t)) ∧
    (v.head? = some true →
      blockCarry v ≤ (3 : ℤ) ^ (t - 1) + (2 : ℤ) ^ (L - t + 1) * ((3 : ℤ) ^ (t - 1) - (2 : ℤ) ^ (t - 1)) ∧
      (3 : ℤ) ^ (t - 1) + (2 : ℤ) ^ (L - t + 1) * ((3 : ℤ) ^ (t - 1) - (2 : ℤ) ^ (t - 1)) <
        (2 : ℤ) ^ (L - t) * (3 : ℤ) ^ t) ∧
    (v.getLast? = some false →
      blockCarry v ≤ (2 : ℤ) ^ (L - t - 1) * ((3 : ℤ) ^ t - (2 : ℤ) ^ t)) := by
  have hgen : ∀ w : List Bool,
      (3 : ℤ) ^ blockOnes w - (2 : ℤ) ^ blockOnes w ≤ blockCarry w ∧
      blockCarry w ≤ (2 : ℤ) ^ (w.length - blockOnes w) * ((3 : ℤ) ^ blockOnes w - (2 : ℤ) ^ blockOnes w) := by
    intro w; induction w with
    | nil => simp [blockOnes, blockCarry]
    | cons b bs ih =>
        have hle := cc_blockOnes_le_length bs
        cases b
        · simp only [blockOnes, blockCarry, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero,
            List.length_cons]
          have hsub : bs.length + 1 - blockOnes bs = (bs.length - blockOnes bs) + 1 := by omega
          have hnn : (0 : ℤ) ≤ (3 : ℤ) ^ blockOnes bs - (2 : ℤ) ^ blockOnes bs := by
            have : (2 : ℤ) ^ blockOnes bs ≤ (3 : ℤ) ^ blockOnes bs :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) _
            linarith
          exact ⟨by linarith [ih.1], by rw [hsub, pow_succ']; linarith [ih.2]⟩
        · simp only [blockOnes, blockCarry, ↓reduceIte, List.length_cons]
          have hsub : bs.length + 1 - (1 + blockOnes bs) = bs.length - blockOnes bs := by omega
          have h1_le : (1 : ℤ) ≤ (2 : ℤ) ^ (bs.length - blockOnes bs) := by
            exact_mod_cast Nat.one_le_pow _ 2 (by decide)
          refine ⟨by rw [show 1 + blockOnes bs = blockOnes bs + 1 by omega, pow_succ', pow_succ']; linarith [ih.1], ?_⟩
          rw [hsub, show 1 + blockOnes bs = blockOnes bs + 1 by omega, pow_succ', pow_succ']
          nlinarith [ih.2, h1_le, (show (0 : ℤ) < (3 : ℤ) ^ blockOnes bs by positivity)]
  refine ⟨hgen v, fun hhead => ?_, fun hlast => ?_⟩
  · cases v with
    | nil => simp at hhead
    | cons b bs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        have hle := cc_blockOnes_le_length bs
        have ht : blockOnes (true :: bs) = 1 + blockOnes bs := rfl
        have hl : (true :: bs).length = bs.length + 1 := rfl
        have hsub : bs.length + 1 - (1 + blockOnes bs) + 1 = bs.length - blockOnes bs + 1 := by omega
        have hsub' : 1 + blockOnes bs - 1 = blockOnes bs := by omega
        have hsub0 : bs.length + 1 - (1 + blockOnes bs) = bs.length - blockOnes bs := by omega
        rw [ht, hl, hsub, hsub']
        refine ⟨by
          simp only [blockCarry, ↓reduceIte, pow_succ']
          linarith [(hgen bs).2], ?_⟩
        rw [hsub0, pow_succ' (2 : ℤ) (bs.length - blockOnes bs), show 1 + blockOnes bs = blockOnes bs + 1 by omega, pow_succ' (3 : ℤ) (blockOnes bs)]
        have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ (bs.length - blockOnes bs) := by
          exact_mod_cast Nat.one_le_pow _ 2 (by decide)
        have h3p : (0 : ℤ) < (3 : ℤ) ^ blockOnes bs := by positivity
        have h2p : (0 : ℤ) < (2 : ℤ) ^ (bs.length - blockOnes bs) := by positivity
        have h2bp : (0 : ℤ) < (2 : ℤ) ^ blockOnes bs := by positivity
        nlinarith [h1, h3p, h2p, h2bp]
  · have hsp : ∃ p : List Bool, v = p ++ [false] := by
      cases hv : v.reverse with
      | nil => rw [List.reverse_eq_nil_iff] at hv; simp [hv] at hlast
      | cons x xs =>
          have hxv : v = xs.reverse ++ [x] := by
            have := congrArg List.reverse hv
            simpa using this
          rw [hxv, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          exact ⟨xs.reverse, by rw [hxv, hlast]⟩
    obtain ⟨p, rfl⟩ := hsp
    have hle := cc_blockOnes_le_length p
    have hlen : (p ++ [false]).length = p.length + 1 := by simp
    have hon : blockOnes (p ++ [false]) = blockOnes p := by
      rw [blockOnes_append]; simp [blockOnes]
    have hcar : blockCarry (p ++ [false]) = blockCarry p := by
      rw [blockCarry_append]; simp [blockCarry, blockOnes]
    have hsub : p.length + 1 - blockOnes p - 1 = p.length - blockOnes p := by omega
    rw [hlen, hon, hcar, hsub]
    exact (hgen p).2

/-! ## 4. Universal `0`-Axiom Cramer Rotation-Minimal Global Carry Ceiling (`W97-A1a`(iii)) -/

/-- **`W97-A1a`(iii): Universal `0`-axiom Cramer rotation-minimal global carry ceiling
(`W97-CAVEAT-6`).**
For EVERY word `w` with `1 ≤ w.length`, `1 ≤ blockOnes w`, `0 < blockDenom w`, and
`∀ j < w.length, blockCarry w ≤ blockCarry (wordRot w j)` (including non-coprime words):
`3 * blockCarry w ≤ blockOnes w * 2 ^ w.length - (2 ^ blockOnes w - 1)`. -/
theorem cramer_rotmin_global_carry_ceiling
    {w : List Bool} (hw : 1 ≤ w.length) (hm : 1 ≤ blockOnes w) (hD : 0 < blockDenom w)
    (hrm : ∀ j < w.length, blockCarry w ≤ blockCarry (wordRot w j)) :
    3 * blockCarry w ≤ (blockOnes w : ℤ) * (2 : ℤ) ^ w.length - ((2 : ℤ) ^ blockOnes w - 1) := by
  have hcw_pos : 0 < blockCarry w := cc_blockCarry_pos_of_ones hm
  have hstep_le : ∀ j ∈ Finset.range w.length, w.getD j false = true →
      (2 : ℤ) ^ j * (3 : ℤ) ^ (blockOnes w - blockOnes (w.take j)) ≤
        (2 : ℤ) ^ w.length - (2 : ℤ) ^ j := fun j hj htrue => by
    have hjl : j < w.length := Finset.mem_range.mp hj
    have helim := ((subword_and_dual_prefix_suffix_elimination hw).2 j hjl.le).2
    have hB_head : (w.drop j).head? = some true := by
      have : w.drop j = w.getD j false :: w.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons hjl]; simp [List.getD, List.getElem?_eq_getElem hjl]
      rw [this, htrue]; rfl
    have hCB_pos : 0 < blockCarry (w.drop j) := by
      cases hdj : w.drop j with
      | nil => rw [hdj] at hB_head; simp at hB_head
      | cons b bs =>
          rw [hdj] at hB_head; simp only [List.head?_cons, Option.some.injEq] at hB_head
          subst hB_head; exact lt_of_lt_of_le (by positivity) (cc_blockCarry_pos_head_true bs)
    have hrot_ge : blockCarry w ≤ blockCarry (wordRot w j) := hrm j hjl
    have hdiff_pos : 0 < (2 : ℤ) ^ (w.length - j) - (3 : ℤ) ^ (blockOnes w - blockOnes (w.take j)) := by
      have h1 : 0 < blockDenom w * blockCarry (w.drop j) := mul_pos hD hCB_pos
      nlinarith [helim, hrot_ge, hcw_pos, (show (0 : ℤ) < (3 : ℤ) ^ (blockOnes w - blockOnes (w.take j)) by positivity)]
    have hle1 : (3 : ℤ) ^ (blockOnes w - blockOnes (w.take j)) ≤ (2 : ℤ) ^ (w.length - j) - 1 := by
      omega
    have hmul := mul_le_mul_of_nonneg_left hle1 (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ j)
    have hpow : (2 : ℤ) ^ j * (2 : ℤ) ^ (w.length - j) = (2 : ℤ) ^ w.length := by
      rw [← pow_add, show j + (w.length - j) = w.length by omega]
    linarith [hmul, hpow]
  have h3C : 3 * blockCarry w = ∑ j ∈ Finset.range w.length,
      if w.getD j false = true then
        (2 : ℤ) ^ j * (3 : ℤ) ^ (blockOnes w - blockOnes (w.take j))
      else 0 := by
    rw [cc_blockCarry_sum_decomp w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    cases hb : w.getD j false
    · simp
    · simp only [↓reduceIte]
      have hlt := cc_blockOnes_take_lt_of_getD_true (Finset.mem_range.mp hj) hb
      have hexp : blockOnes w - blockOnes (w.take j) - 1 + 1 =
          blockOnes w - blockOnes (w.take j) := by omega
      calc 3 * ((2 : ℤ) ^ j * (3 : ℤ) ^ (blockOnes w - blockOnes (w.take j) - 1))
          = (2 : ℤ) ^ j * ((3 : ℤ) ^ (blockOnes w - blockOnes (w.take j) - 1) * 3) := by ring
        _ = (2 : ℤ) ^ j * (3 : ℤ) ^ (blockOnes w - blockOnes (w.take j)) := by
            rw [← pow_succ, hexp]
  calc 3 * blockCarry w
      = ∑ j ∈ Finset.range w.length,
          if w.getD j false = true then
            (2 : ℤ) ^ j * (3 : ℤ) ^ (blockOnes w - blockOnes (w.take j))
          else 0 := h3C
    _ ≤ ∑ j ∈ Finset.range w.length,
          if w.getD j false = true then (2 : ℤ) ^ w.length - (2 : ℤ) ^ j else 0 := by
        refine Finset.sum_le_sum fun j hj => ?_
        cases hb : w.getD j false
        · simp
        · simp only [↓reduceIte]; exact hstep_le j hj hb
    _ = (∑ j ∈ Finset.range w.length, if w.getD j false = true then (2 : ℤ) ^ w.length else 0) -
          (∑ j ∈ Finset.range w.length, if w.getD j false = true then (2 : ℤ) ^ j else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases w.getD j false <;> simp
    _ = (blockOnes w : ℤ) * (2 : ℤ) ^ w.length -
          (∑ j ∈ Finset.range w.length, if w.getD j false = true then (2 : ℤ) ^ j else 0) := by
        have : (∑ j ∈ Finset.range w.length,
            if w.getD j false = true then (2 : ℤ) ^ w.length else 0) =
            (∑ j ∈ Finset.range w.length, if w.getD j false = true then (1 : ℤ) else 0) *
              (2 : ℤ) ^ w.length := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
          cases w.getD j false <;> simp
        rw [this, cc_count_ones_sum]
    _ ≤ (blockOnes w : ℤ) * (2 : ℤ) ^ w.length - ((2 : ℤ) ^ blockOnes w - 1) := by
        linarith [cc_sum_two_pow_ones_ge w]

/-! ## 5. Interior Mid-Cut `HasTwoLogMeasure 9 C₉` Valley Pinching (`W97-A1a`(iv)) -/

/-- **`W97-A1a`(iv): Interior mid-cut `HasTwoLogMeasure 9 C₉` sub-slope valley pinching
(`W97-CAVEAT-1`, `W97-CAVEAT-6`).**
Strictly for interior cuts `1 ≤ j < S` (`1 ≤ t ≤ j`, `w_0 = true`, `c ≥ 1`, `x_0 = min x_i > 0`). -/
theorem mid_cut_hasTwoLogMeasure9_valley_pinching
    {w : List Bool} (hw : 1 ≤ w.length) {c : ℕ} (xs : ℕ → ℕ)
    (hc : 1 ≤ c) (hx0 : 1 ≤ xs 0) (hmin : ∀ i ≤ w.length, xs 0 ≤ xs i)
    (hD : 0 < blockDenom w) (hw0 : w.head? = some true)
    (hcyc : ∀ i ≤ w.length, blockDenom w * (xs i : ℤ) = (c : ℤ) * blockCarry (wordRot w i))
    {j : ℕ} (hj_lo : 1 ≤ j) (hj_hi : j < w.length) :
    let A := w.take j
    let _B := w.drop j
    let t := blockOnes A
    let m := blockOnes w
    let S := w.length
    (1 ≤ t ∧ t ≤ j ∧ 3 ^ (m - t) < 2 ^ (S - j) ∧
      c * (3 ^ (m - t) - 2 ^ (m - t)) ≤ (2 ^ (S - j) - 3 ^ (m - t)) * xs 0) ∧
    (2 ^ j < 3 ^ t ∨
      (3 ^ t < 2 ^ j ∧
        ∀ {C₉ : ℝ}, HasTwoLogMeasure 9 C₉ →
          (xs 0 : ℝ) < (c : ℝ) * C₉ * (j : ℝ) ^ 9 * (2 : ℝ) ^ (j - t))) := by
  intro A B t m S
  have hAlen : A.length = j := by simp [A, List.length_take, Nat.min_eq_left hj_hi.le]
  have hBlen : B.length = S - j := by simp [B, S, List.length_drop]
  have ht_le_j : t ≤ j := hAlen ▸ cc_blockOnes_le_length A
  have hA_head : A.head? = some true := by
    cases hw_eq : w with
    | nil => simp [hw_eq] at hw
    | cons b bs =>
        rw [hw_eq] at hw0; simp only [List.head?_cons, Option.some.injEq] at hw0; subst hw0
        cases j with
        | zero => omega
        | succ k => simp [A, hw_eq]
  have ht_pos : 1 ≤ t := by
    cases hA : A with
    | nil => rw [hA] at hA_head; simp at hA_head
    | cons b bs =>
        rw [hA] at hA_head; simp only [List.head?_cons, Option.some.injEq] at hA_head
        subst hA_head; simp [t, hA, blockOnes]
  have hcut := (pointwise_2x2_cramer_cut_laws_and_sign_cone hw (fun i => (xs i : ℤ))
    hD.ne' hcyc j hj_hi.le).1
  have hones_B : blockOnes B = m - t := by
    have h := blockOnes_append A B; rw [List.take_append_drop] at h; omega
  have hB_env := (endpoint_pinned_subword_carry_envelopes B).1.1
  rw [hones_B] at hB_env
  have hcutB : (c : ℤ) * blockCarry B = (2 : ℤ) ^ (S - j) * (xs 0 : ℤ) - (3 : ℤ) ^ (m - t) * (xs j : ℤ) :=
    hcut.2
  have hxj_ge : (xs 0 : ℤ) ≤ (xs j : ℤ) := by exact_mod_cast hmin j hj_hi.le
  have hsub_pos : (3 : ℤ) ^ (m - t) < (2 : ℤ) ^ (S - j) := by
    have hcb : 0 ≤ blockCarry B := cc_blockCarry_nonneg B
    have : 0 ≤ ((2 : ℤ) ^ (S - j) - (3 : ℤ) ^ (m - t)) * (xs 0 : ℤ) := by
      nlinarith [hcutB, hcb, hxj_ge, (show (0 : ℤ) < (3 : ℤ) ^ (m - t) by positivity)]
    have hne : (3 : ℤ) ^ (m - t) ≠ (2 : ℤ) ^ (S - j) := fun heq => by
      have hmt : m - t = 0 := by
        by_contra h0
        have h3 : (3 : ℤ) ∣ (2 : ℤ) ^ (S - j) :=
          heq ▸ dvd_pow_self 3 h0
        have := (show Nat.Prime 3 by decide).dvd_of_dvd_pow
          (by simpa [Int.natAbs_pow] using Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h3))
        omega
      have hSj : S - j = 0 := by
        rw [hmt, pow_zero] at heq
        by_contra h0
        have : (2 : ℤ) ≤ (2 : ℤ) ^ (S - j) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : 1 ≤ S - j)
        linarith
      omega
    have hx0z : (0 : ℤ) < (xs 0 : ℤ) := by exact_mod_cast hx0
    exact lt_of_le_of_ne (by nlinarith [this, hx0z]) hne
  have hsub_nat : 3 ^ (m - t) < 2 ^ (S - j) := by exact_mod_cast hsub_pos
  have hB_ineq : c * (3 ^ (m - t) - 2 ^ (m - t)) ≤ (2 ^ (S - j) - 3 ^ (m - t)) * xs 0 := by
    have hz : (c : ℤ) * ((3 : ℤ) ^ (m - t) - (2 : ℤ) ^ (m - t)) ≤
        ((2 : ℤ) ^ (S - j) - (3 : ℤ) ^ (m - t)) * (xs 0 : ℤ) := by
      nlinarith [hcutB, hB_env, hxj_ge, (show (0 : ℤ) < (3 : ℤ) ^ (m - t) by positivity)]
    have h2le3 : 2 ^ (m - t) ≤ 3 ^ (m - t) := Nat.pow_le_pow_left (by decide) _
    zify [h2le3, hsub_nat.le]; exact hz
  refine ⟨⟨ht_pos, ht_le_j, hsub_nat, hB_ineq⟩, ?_⟩
  have hne_jt : 2 ^ j ≠ 3 ^ t := fun heq => by
    have h3 : 3 ∣ 2 ^ j := heq ▸ dvd_pow_self 3 (by omega)
    have := (show Nat.Prime 3 by decide).dvd_of_dvd_pow h3
    omega
  by_cases hgt : 2 ^ j < 3 ^ t
  · exact Or.inl hgt
  · have hlt : 3 ^ t < 2 ^ j := by omega
    refine Or.inr ⟨hlt, fun {C₉} hmeas => ?_⟩
    have hA_env := (endpoint_pinned_subword_carry_envelopes A).2.1 hA_head
    rw [hAlen] at hA_env
    have hCA_lt : blockCarry A < (2 : ℤ) ^ (j - t) * (3 : ℤ) ^ t := lt_of_le_of_lt hA_env.1 hA_env.2
    have hcutA : (c : ℤ) * blockCarry A = (2 : ℤ) ^ j * (xs j : ℤ) - (3 : ℤ) ^ t * (xs 0 : ℤ) :=
      hcut.1
    have hgap_x0 : ((2 : ℝ) ^ j - (3 : ℝ) ^ t) * (xs 0 : ℝ) <
        (c : ℝ) * (2 : ℝ) ^ (j - t) * (3 : ℝ) ^ t := by
      have hz : ((2 : ℤ) ^ j - (3 : ℤ) ^ t) * (xs 0 : ℤ) <
          (c : ℤ) * (2 : ℤ) ^ (j - t) * (3 : ℤ) ^ t := by
        nlinarith [hcutA, hCA_lt, hxj_ge, (show (0 : ℤ) < (2 : ℤ) ^ j by positivity),
          (show (0 : ℤ) < (c : ℤ) by exact_mod_cast hc)]
      exact_mod_cast hz
    have hm_ineq := hmeas.2.2 j t hj_lo ht_le_j
    have hlog_pos : 0 < (j : ℝ) * Real.log 2 - (t : ℝ) * Real.log 3 := by
      have h := Real.log_lt_log (by positivity) (by exact_mod_cast hlt : (3 : ℝ) ^ t < (2 : ℝ) ^ j)
      rw [Real.log_pow, Real.log_pow] at h; linarith
    rw [abs_of_pos hlog_pos] at hm_ineq
    have hgap_lb : (3 : ℝ) ^ t * ((j : ℝ) * Real.log 2 - (t : ℝ) * Real.log 3) ≤
        (2 : ℝ) ^ j - (3 : ℝ) ^ t := by
      have hrat : (2 : ℝ) ^ j / (3 : ℝ) ^ t =
          Real.exp ((j : ℝ) * Real.log 2 - (t : ℝ) * Real.log 3) := by
        rw [Real.exp_sub, show (j : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ j) by rw [Real.log_pow],
          show (t : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ t) by rw [Real.log_pow],
          Real.exp_log (by positivity), Real.exp_log (by positivity)]
      have hexp := Real.add_one_le_exp ((j : ℝ) * Real.log 2 - (t : ℝ) * Real.log 3)
      rw [← hrat] at hexp
      have h3p : (0 : ℝ) < (3 : ℝ) ^ t := by positivity
      have hmul := mul_le_mul_of_nonneg_left hexp h3p.le
      have hcanc : (3 : ℝ) ^ t * ((2 : ℝ) ^ j / (3 : ℝ) ^ t) = (2 : ℝ) ^ j := by field_simp [h3p.ne']
      linarith
    have hC9p : 0 < C₉ * (j : ℝ) ^ 9 := mul_pos hmeas.2.1 (by positivity)
    have h3t_lb : (3 : ℝ) ^ t ≤ ((2 : ℝ) ^ j - (3 : ℝ) ^ t) * (C₉ * (j : ℝ) ^ 9) := by
      have h1 := mul_le_mul_of_nonneg_right hgap_lb hC9p.le
      have h2 := mul_le_mul_of_nonneg_left hm_ineq (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ t)
      rw [show (j : ℝ) ^ (9 : ℝ) = (j : ℝ) ^ (9 : ℕ) from Real.rpow_natCast _ 9] at h2
      linarith
    have hprod_lt : (3 : ℝ) ^ t * (xs 0 : ℝ) <
        ((c : ℝ) * C₉ * (j : ℝ) ^ 9 * (2 : ℝ) ^ (j - t)) * (3 : ℝ) ^ t := by
      have hmul := mul_lt_mul_of_pos_right hgap_x0 hC9p
      have hl : (3 : ℝ) ^ t * (xs 0 : ℝ) ≤ ((2 : ℝ) ^ j - (3 : ℝ) ^ t) * (xs 0 : ℝ) * (C₉ * (j : ℝ) ^ 9) := by
        nlinarith [h3t_lb, (show (0 : ℝ) ≤ (xs 0 : ℝ) by positivity)]
      linarith
    exact lt_of_mul_lt_mul_right
      (by linarith [hprod_lt] : (xs 0 : ℝ) * (3 : ℝ) ^ t <
        ((c : ℝ) * C₉ * (j : ℝ) ^ 9 * (2 : ℝ) ^ (j - t)) * (3 : ℝ) ^ t) (by positivity)

/-! ## 6. Non-Vacuity & Multi-Foil Witnesses (`W97-A1a`) -/

/-- Exact non-vacuity and multi-foil witnesses for `W97-A1a`:
- Sharp equality of Cramer rot-min ceiling on `(2, 1)`, `w = 10` (`3 * 1 = 1 * 4 - (2 - 1)`),
- Non-coprime `(4, 2)`, `w = 1010` (`C = 5, 3 * 5 = 15 ≤ 2 * 16 - 3 = 29`),
- `3x + 5@23` (`j = 2, A = 11, B = 010`) interior positivity cone vs `3x - 1@5` / `3x - 1@17`
  sign-cone reversal (`c < 0`). -/
theorem w97_a1a_nonvacuity_and_foil_witnesses :
    (3 * blockCarry [true, false] =
      (blockOnes [true, false] : ℤ) * (2 : ℤ) ^ 2 - ((2 : ℤ) ^ blockOnes [true, false] - 1) ∧
      blockDenom [true, false] = 1) ∧
    (blockDenom [true, false, true, false] = 7 ∧
      3 * blockCarry [true, false, true, false] ≤
        (blockOnes [true, false, true, false] : ℤ) * (2 : ℤ) ^ 4 -
          ((2 : ℤ) ^ blockOnes [true, false, true, false] - 1)) ∧
    ((3 : ℤ) ^ 2 * 23 < (2 : ℤ) ^ 2 * 58 ∧ (3 : ℤ) ^ 1 * 58 < (2 : ℤ) ^ 3 * 23) ∧
    (5 * blockCarry [true, true] = (2 : ℤ) ^ 2 * 58 - (3 : ℤ) ^ 2 * 23 ∧
      5 * blockCarry [false, true, false] = (2 : ℤ) ^ 3 * 23 - (3 : ℤ) ^ 1 * 58) ∧
    ((3 : ℤ) ^ 2 * 17 > (2 : ℤ) ^ 2 * 17) := by
  decide

/-! ## 7. Principal Bundled `SB #750` Theorem -/

/-- **Principal `SB #750` Theorem (`w97_f3_b2_macro_automaton_spike_quotient_lock_and_cramer_rotmin_core`):**
Bundles the three Gate-5-cleared, reconciled (`W97-CAVEAT-1..6`), zero-axiom Wave 97 Side-A theorems:
- **`W97-C1a`** (`B2MacroPhaseAutomatonAndMiMFloorBase`): universal `{10, 110}*` mod-3
  block-exit invariance, coupled `(2, 3)`-adic integer automaton (`¬ 3 ∣ c`,
  `gcd(m_i, 6) = gcd(n_i, 6) = 1`), `R_alt = 1 & 2` Cramer laws & complete `HasTwoLogMeasure 9 1`
  `R_alt = 1` exclusion, non-trivial `c = 1` climbing peak floor (`y ≥ 266,809`, `x_peak ≥ 355,745`),
  and zero-constant bidirectional MiM floor (`x_0 > c`, rate `> 22`);
- **`W97-B1a`** (`SpikeQuotientLockAndPrefixTelescopingBase`): `r_j = 1` mod-4 parity lock &
  quotient recurrence, pure-power `q_j = 1` LTE spike collapse, `m`-step `mod 2^{W_m + 1}` locking,
  pure-integer prefix telescoping, residual non-spike bounds, and two-regime `HasTwoLogMeasure 9 C₉`
  effective finiteness;
- **`W97-A1a`** (`CramerCutCouplingRotMinCeilingAndSB750Core`): pointwise `2 × 2` Cramer cut laws
  & sign-cone separation, endpoint-pinned carry envelopes, universal `0`-axiom rotation-minimal
  ceiling `3 C(w) ≤ m 2^S - (2^m - 1)`, and interior mid-cut `HasTwoLogMeasure 9 C₉` sub-slope
  valley pinching.

Strictly excludes Side-B walls `W97-C1b`, `W97-B1b`, `W97-A1b` per Pattern #9 (`DE-0659`).
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`. -/
theorem w97_f3_b2_macro_automaton_spike_quotient_lock_and_cramer_rotmin_core :
    -- W97-C1a: mod-3 invariance, complete R_alt = 1 exclusion under HasTwoLogMeasure 9 1, climbing peak floor >= 355,745
    (∀ (R : ℕ) (rs ss : ℕ → ℕ) (xs ys : ℕ → ℤ) (c : ℤ),
      1 ≤ R → (∀ i < R, 1 ≤ rs i) → (∀ i < R, 1 ≤ ss i) → xs R = xs 0 →
      (∀ i < R, (8 : ℤ) ^ rs i * (ys i + 5 * c) = (9 : ℤ) ^ rs i * (xs i + 5 * c)) →
      (∀ i < R, (4 : ℤ) ^ ss i * (xs (i + 1) - c) = (3 : ℤ) ^ ss i * (ys i - c)) →
      ∀ i < R, xs i ≡ c [ZMOD 3] ∧ ys i ≡ c [ZMOD 3]) ∧
    (HasTwoLogMeasure 9 1 →
      ∀ r1 s1 m1 n1 : ℕ, 1 ≤ r1 → 1 ≤ s1 → 1 ≤ m1 → 1 ≤ n1 →
      3 ^ (s1 + 2 * r1) < 2 ^ (2 * s1 + 3 * r1) →
      let D := 2 ^ (2 * s1 + 3 * r1) - 3 ^ (s1 + 2 * r1)
      ¬ (D * m1 = 4 ^ s1 - 3 ^ s1 ∧ D * n1 = 9 ^ r1 - 8 ^ r1)) ∧
    (∀ (r s r' m n m' : ℕ),
      1 ≤ r → 1 ≤ s → 1 ≤ r' → 1 ≤ m → 1 ≤ n → 1 ≤ m' →
      Nat.gcd m 6 = 1 → Nat.gcd n 6 = 1 → Nat.gcd m' 6 = 1 →
      9 ^ r * m = 4 ^ s * n + 1 → 8 ^ r' * m' = 3 ^ s * n + 1 →
      6 * 8 ^ r * m - 5 ≤ 6 * 3 ^ s * n + 1 →
      187387 ≤ 6 * 8 ^ r * m - 5 ∧ 266809 ≤ 6 * 9 ^ r * m - 5 ∧ 355745 ≤ 8 * 9 ^ r * m - 7) ∧
    ((1 : ℝ) < gammaAlt ∧ gammaAlt < 2 ∧ 0 < cAltPref ∧ cAltPref < 54 ∧
      (22 : ℝ) < 1 / Real.log gammaAlt) ∧
    -- W97-B1a: pure-power q_j = 1 LTE collapse & prefix telescoping & two-regime finiteness
    (∀ {uj rj uj1 xj1 qj1 : ℕ}, 1 ≤ uj → xj1 % 2 = 1 → qj1 % 2 = 1 →
      2 ^ rj * xj1 + 1 = 3 ^ uj → xj1 + 1 = 2 ^ uj1 * qj1 →
      (Even uj → rj = 2 + padicValNat 2 uj ∧ 3 ≤ rj) ∧
      (Odd uj → rj = 1 ∧ padicValNat 2 (3 ^ uj + 1) = 2 ∧ uj1 = 1)) ∧
    (∀ {k : ℕ} (us rs xs qs : ℕ → ℕ) {c : ℕ}, 1 ≤ c →
      (∀ j < k, 1 ≤ us j) → (∀ j < k, 1 ≤ rs j) → (∀ j ≤ k, 1 ≤ xs j) → (∀ j < k, 1 ≤ qs j) →
      xs k = xs 0 → (∀ j < k, xs j + c = 2 ^ us j * qs j) →
      (∀ j < k, 2 ^ rs j * xs (j + 1) + c = 3 ^ us j * qs j) →
      ∀ j ≤ k, 2 ^ (prefU us j + prefU rs j) * (2 * xs j + c) ≤
        3 ^ prefU us j * (2 * xs 0 + 2 ^ prefU rs j * c)) ∧
    (∀ (R0 U0 c : ℕ) (C₉ : ℝ), 1 ≤ c → 0 < C₉ →
      (∃ Smax : ℝ, 2 ≤ Smax ∧ ∀ S : ℝ, Smax ≤ S → fixedR0Rhs R0 c C₉ S < S) ∧
      (∃ Smax : ℝ, 2 ≤ Smax ∧ ∀ S : ℝ, Smax ≤ S → boundedU0Rhs U0 c C₉ S < S)) ∧
    -- W97-A1a: universal 0-axiom Cramer rotation-minimal global carry ceiling
    (∀ {w : List Bool}, 1 ≤ w.length → 1 ≤ blockOnes w → 0 < blockDenom w →
      (∀ j < w.length, blockCarry w ≤ blockCarry (wordRot w j)) →
      3 * blockCarry w ≤ (blockOnes w : ℤ) * (2 : ℤ) ^ w.length - ((2 : ℤ) ^ blockOnes w - 1)) := by
  have hmim := b2_zero_const_mim_floor_and_rate (R := 1) (fun _ => 1) (fun _ => 1)
    (fun _ => 23) (fun _ => 29) (fun _ => 1) (fun _ => 1) (c := 5)
    (by decide) (by decide) (by decide) (fun _ _ => le_rfl) rfl
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => by decide) (fun _ _ => by decide)
    (fun i hi => by interval_cases i; norm_num)
    (fun i hi => by interval_cases i; norm_num)
    (fun i hi => by interval_cases i; norm_num)
    (fun i hi => by interval_cases i; norm_num)
  refine ⟨b2_block_exit_mod3_invariance.2.2,
    b2_ralt_1_exclusion_and_general_finiteness.2.2,
    fun r s r' m n m' hr hs hr' hm hn hm' hmg hng hm'g h1 h2 hcl =>
      let h := b2_c1_climbing_peak_floor_355745.1 r s r' m n m' hr hs hr' hm hn hm' hmg hng hm'g h1 h2 hcl
      ⟨h.1, h.2.1, h.2.2.1⟩,
    hmim.2.2.2,
    fun {uj rj uj1 xj1 qj1} hu hx1 hq1 hs hqn =>
      let h := pure_power_q1_lte_spike_collapse hu hx1 hq1 hs hqn
      ⟨fun he => ⟨(h.1 he).1, (h.1 he).2.1⟩, h.2⟩,
    fun {k} us rs xs qs {c} hc hu hr hx hq hxc hqd hst =>
      (prefix_telescoping_and_residual_nonspike_bounds us rs xs qs hc hu hr hx hq hxc hqd hst).1,
    fun R0 U0 c C₉ hc hC₉ =>
      ⟨two_regime_hasTwoLogMeasure9_finiteness.2.1 R0 c C₉ hc hC₉,
       two_regime_hasTwoLogMeasure9_finiteness.2.2.1 U0 c C₉ hc hC₉⟩,
    fun {w} hw hm hD hrm => cramer_rotmin_global_carry_ceiling hw hm hD hrm⟩

end

end CollatzAnalytic.CramerCutCouplingRotMinCeilingAndSB750Core

/- APAF Bioinformatics | CramerCutCouplingRotMinCeilingAndSB750Core.lean | Approved | 2026-12-30 -/
