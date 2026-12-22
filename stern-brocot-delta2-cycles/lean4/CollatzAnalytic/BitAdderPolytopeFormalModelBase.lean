/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BallotShellParsevalBase

/-!
# Bit-Adder Polytope Formal Model (`#617` Base 1)

Defines the unwrapped `B`-bit `{0, 1}` ripple-carry full-adder convex-hull polytope
`CollatzMod3PolytopePoint B L` for `3x + 1` on `[1, 2 ^ B)` matching `build_mod3_extended_polytope`
in `proof_complexity_cuts_ops.py`:

1. Shortcut orbit `collatzShortcut`, `collatzOrbit`, `oddCount`, and width schedule `maxStepVal`, `bitWidth`.
2. Exact 6-facet majority convex hull `FullAdderHull`, 4-facet `MuxHull`, and `Mod3MuxHull`.
3. Full constraint bundle `CollatzMod3PolytopePoint B L` (box `[0, 1]`, `x 0 0 = 1`, full-adder + mux
   layers, strict-ballot cuts, `v_2(x_t + 1)` `1`-run and prefix-bit cuts, `0`-run positivity cuts,
   `mod 3` mux transitions, and binary-encoded alternating-bit quotient).
4. Shared binary/modular helper lemmas (`sum_testBit_eq_mod`, `altBitSum_nat_modEq_three`,
   `consecutive_odd_dvd_succ`, `consecutive_even_dvd`).

Honest scope: foundational model for Side-B relaxation impossibility (`#617`); does **not**
close the Collatz conjecture.
-/

namespace CollatzAnalytic.BitAdderPolytopeFormalModelBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.BallotShellParsevalBase

/-! ## 1. Shortcut Orbit & Exact Bit-Width Schedule -/

/-- Compressed `3x + 1` shortcut step on `ℕ`. -/
def collatzShortcut (x : ℕ) : ℕ :=
  if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- Iterated `3x + 1` shortcut orbit. -/
def collatzOrbit (x₀ : ℕ) : ℕ → ℕ
  | 0 => x₀
  | t + 1 => collatzShortcut (collatzOrbit x₀ t)

/-- Number of odd steps among `t = 0, ..., n - 1`. -/
def oddCount (x₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => oddCount x₀ t + (collatzOrbit x₀ t % 2)

/-- Worst-case upper bound on `collatzOrbit x₀ t` for `x₀ < 2 ^ B`. -/
def maxStepVal (B : ℕ) : ℕ → ℕ
  | 0 => 2 ^ B - 1
  | t + 1 => (3 * maxStepVal B t + 1) / 2

/-- Bit-width schedule `W_t` matching `bit_circuit_proof_ops.py`. -/
def bitWidth (B t : ℕ) : ℕ :=
  max 1 (Nat.log2 (maxStepVal B t) + 1)

/-- Lower offset for the alternating-bit `mod 3` quotient encoding. -/
def q3Min (W : ℕ) : ℤ := -(W : ℤ)

/-- Bit count for the alternating-bit `mod 3` quotient encoding. -/
def q3Bits (W : ℕ) : ℕ := Nat.log2 (2 * W + 2) + 1

lemma collatzShortcut_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ collatzShortcut x := by
  unfold collatzShortcut
  by_cases ho : x % 2 = 1
  · simp only [ho, ↓reduceIte]; omega
  · simp only [ho, ↓reduceIte]; omega

lemma collatzOrbit_pos {x₀ : ℕ} (hx : 1 ≤ x₀) (t : ℕ) : 1 ≤ collatzOrbit x₀ t := by
  induction t with
  | zero => exact hx
  | succ _ ih => exact collatzShortcut_pos ih

lemma collatzOrbit_le_maxStepVal {B x₀ : ℕ} (hx : x₀ < 2 ^ B) (t : ℕ) :
    collatzOrbit x₀ t ≤ maxStepVal B t := by
  induction t with
  | zero => simp only [collatzOrbit, maxStepVal]; omega
  | succ k ih =>
      simp only [collatzOrbit, maxStepVal, collatzShortcut]
      by_cases ho : collatzOrbit x₀ k % 2 = 1
      · simp only [ho, ↓reduceIte]; omega
      · simp only [ho, ↓reduceIte]; omega

lemma orbit_shift (x₀ t j : ℕ) :
    collatzOrbit (collatzOrbit x₀ t) j = collatzOrbit x₀ (t + j) := by
  induction j with
  | zero => simp [collatzOrbit]
  | succ r ih => rw [collatzOrbit, ih]; rfl

lemma maxStepVal_pos {B : ℕ} (hB : 1 ≤ B) (t : ℕ) : 1 ≤ maxStepVal B t := by
  induction t with
  | zero =>
      simp only [maxStepVal]
      have : 2 ≤ 2 ^ B :=
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
      omega
  | succ _ ih => simp only [maxStepVal]; omega

lemma maxStepVal_lt_two_pow_bitWidth {B : ℕ} (hB : 1 ≤ B) (t : ℕ) :
    maxStepVal B t < 2 ^ bitWidth B t := by
  have _hp := maxStepVal_pos hB t
  exact lt_of_lt_of_le (Nat.lt_log2_self (n := maxStepVal B t))
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

lemma log2_eq_of_bounds {n k : ℕ} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    Nat.log2 n = k := by
  have hne : n ≠ 0 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  have h1 : k ≤ Nat.log2 n := (Nat.le_log2 hne).mpr hlo
  have h2 : Nat.log2 n < k + 1 := (Nat.log2_lt hne).mpr hhi
  omega

lemma bitWidth_zero {B : ℕ} (hB : 4 ≤ B) : bitWidth B 0 = B := by
  have hB2 : 2 ^ B = 2 * 2 ^ (B - 1) := by
    conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ']
  have h1 : 1 ≤ 2 ^ (B - 1) := Nat.one_le_pow _ 2 (by decide)
  have hlog := log2_eq_of_bounds (n := 2 ^ B - 1) (k := B - 1) (by omega)
    (by rw [show (B - 1) + 1 = B by omega]; omega)
  simp only [bitWidth, maxStepVal, hlog]; omega

lemma bitWidth_one {B : ℕ} (hB : 4 ≤ B) : bitWidth B 1 = B + 1 := by
  have hB2 : 2 ^ B = 2 * 2 ^ (B - 1) := by
    conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ']
  have hB4 : 2 ^ (B + 1) = 4 * 2 ^ (B - 1) := by
    rw [show B + 1 = (B - 1) + 2 by omega, pow_add]; norm_num [mul_comm]
  have h1 : maxStepVal B 1 = 3 * 2 ^ (B - 1) - 1 := by simp only [maxStepVal]; omega
  have hge2 : 2 ≤ 2 ^ (B - 1) :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (B - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlog := log2_eq_of_bounds (n := 3 * 2 ^ (B - 1) - 1) (k := B) (by omega) (by omega)
  simp only [bitWidth, h1, hlog]; omega

lemma bitWidth_two {B : ℕ} (hB : 4 ≤ B) : bitWidth B 2 = B + 2 := by
  have hBm1 : 2 ^ (B - 1) = 2 * 2 ^ (B - 2) := by
    conv_lhs => rw [show B - 1 = (B - 2) + 1 by omega, pow_succ']
  have hB2 : 2 ^ B = 2 * 2 ^ (B - 1) := by
    conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ']
  have h1 : maxStepVal B 1 = 3 * 2 ^ (B - 1) - 1 := by simp only [maxStepVal]; omega
  have h2 : maxStepVal B 2 = 9 * 2 ^ (B - 2) - 1 := by
    have hs : maxStepVal B 2 = (3 * maxStepVal B 1 + 1) / 2 := rfl
    rw [hs, h1, hBm1]; omega
  have hge4 : 4 ≤ 2 ^ (B - 2) :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (B - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlo_p : 2 ^ (B + 1) = 8 * 2 ^ (B - 2) := by
    rw [show B + 1 = (B - 2) + 3 by omega, pow_add]; norm_num [mul_comm]
  have hhi_p : 2 ^ (B + 2) = 16 * 2 ^ (B - 2) := by
    rw [show B + 2 = (B - 2) + 4 by omega, pow_add]; norm_num [mul_comm]
  have hlog := log2_eq_of_bounds (n := 9 * 2 ^ (B - 2) - 1) (k := B + 1) (by omega) (by omega)
  simp only [bitWidth, h2, hlog]; omega

lemma maxStepVal_mono_B {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) (t : ℕ) :
    maxStepVal B₁ t ≤ maxStepVal B₂ t := by
  induction t with
  | zero =>
      simp only [maxStepVal]
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) h) 1
  | succ _ ih => simp only [maxStepVal]; omega

lemma bitWidth_three_ge_six {B : ℕ} (hB : 4 ≤ B) : 6 ≤ bitWidth B 3 := by
  have hm : 53 ≤ maxStepVal B 3 := by
    have h4 : maxStepVal 4 3 = 53 := by norm_num [maxStepVal]
    rw [← h4]; exact maxStepVal_mono_B hB 3
  have hlog : 5 ≤ Nat.log2 (maxStepVal B 3) := (Nat.le_log2 (by omega)).mpr (by omega)
  simp only [bitWidth]; omega

lemma bitWidth_step_bounds {B : ℕ} (hB : 4 ≤ B) (t : ℕ) :
    bitWidth B t ≤ bitWidth B (t + 1) ∧ bitWidth B (t + 1) ≤ bitWidth B t + 1 := by
  have hp := maxStepVal_pos (by omega : 1 ≤ B) t
  have hp' := maxStepVal_pos (by omega : 1 ≤ B) (t + 1)
  have hlo : maxStepVal B t ≤ maxStepVal B (t + 1) := by simp only [maxStepVal]; omega
  have hhi : maxStepVal B (t + 1) ≤ 2 * maxStepVal B t := by simp only [maxStepVal]; omega
  have hlog_lo : Nat.log2 (maxStepVal B t) ≤ Nat.log2 (maxStepVal B (t + 1)) :=
    (Nat.le_log2 (by omega)).mpr (le_trans (Nat.log2_self_le (by omega)) hlo)
  have hlog_hi : Nat.log2 (maxStepVal B (t + 1)) ≤ Nat.log2 (maxStepVal B t) + 1 := by
    have h1 : 2 * maxStepVal B t < 2 ^ (Nat.log2 (maxStepVal B t) + 2) := by
      have := Nat.lt_log2_self (n := maxStepVal B t)
      rw [show Nat.log2 (maxStepVal B t) + 2 = (Nat.log2 (maxStepVal B t) + 1) + 1 by omega, pow_succ']
      omega
    have h2 : Nat.log2 (maxStepVal B (t + 1)) < Nat.log2 (maxStepVal B t) + 2 :=
      (Nat.log2_lt (by omega)).mpr (lt_of_le_of_lt hhi h1)
    omega
  simp only [bitWidth]; omega

lemma bitWidth_ge_four {B : ℕ} (hB : 4 ≤ B) (t : ℕ) : 4 ≤ bitWidth B t := by
  induction t with
  | zero => rw [bitWidth_zero hB]; exact hB
  | succ k ih => exact le_trans ih (bitWidth_step_bounds hB k).1

/-! ## 2. Exact Convex-Hull Gate Predicates & Polytope Structure -/

/-- Exact convex hull of a single binary full adder `a + b + k = s + 2 * kp`. -/
def FullAdderHull (a b k s kp : ℝ) : Prop :=
  (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ kp ∧ kp ≤ 1) ∧
  a + b + k = s + 2 * kp ∧
  kp ≤ a + b ∧ kp ≤ a + k ∧ kp ≤ b + k ∧
  a + b - 1 ≤ kp ∧ a + k - 1 ≤ kp ∧ b + k - 1 ≤ kp

/-- Exact convex hull of a 2-to-1 mux `xn = if w = 1 then od else ev`. -/
def MuxHull (w ev od xn : ℝ) : Prop :=
  xn - ev ≤ w ∧ ev - xn ≤ w ∧ xn - od ≤ 1 - w ∧ od - xn ≤ 1 - w

/-- Exact convex hull of the one-hot `mod 3` transition mux for `3x + 1`. -/
def Mod3MuxHull (w : ℝ) (r_cur r_nxt : Fin 3 → ℝ) : Prop :=
  r_cur 0 + r_cur 1 + r_cur 2 = 1 ∧
  (∀ j : Fin 3, 0 ≤ r_cur j ∧ r_cur j ≤ 1) ∧
  MuxHull w (r_cur 0) 0 (r_nxt 0) ∧
  MuxHull w (r_cur 2) 0 (r_nxt 1) ∧
  MuxHull w (r_cur 1) 1 (r_nxt 2)

lemma fullAdderHull_of_binary {a b k : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hk : k ≤ 1) :
    FullAdderHull (a : ℝ) (b : ℝ) (k : ℝ) (((a + b + k) % 2 : ℕ) : ℝ) (((a + b + k) / 2 : ℕ) : ℝ) := by
  interval_cases a <;> interval_cases b <;> interval_cases k <;> norm_num [FullAdderHull]

lemma not_fullAdderHull_half_carry : ¬ FullAdderHull 1 0 0 0 (1 / 2) := by
  intro h; linarith [h.2.2.2.2.2.1]

/-- Alternating-bit `mod 3` signed digit sum `∑_{i < W} (-1)^i * x i`. -/
def altBitSum (W : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range W, (if Even i then (1 : ℝ) else -1) * f i

/-- Full unwrapped `B`-bit `{0, 1}` full-adder LP relaxation with `v_2(x_t + 1)` cuts,
`0`-run positivity cuts, and `mod 3` alternating-bit quotient lifting. -/
structure CollatzMod3PolytopePoint (B L : ℕ) where
  x : ℕ → ℕ → ℝ
  s : ℕ → ℕ → ℝ
  k : ℕ → ℕ → ℝ
  r3 : ℕ → Fin 3 → ℝ
  q3 : ℕ → ℕ → ℝ
  x_box : ∀ t i, 0 ≤ x t i ∧ x t i ≤ 1
  x_zero_hi : ∀ t i, bitWidth B t ≤ i → x t i = 0
  x0_odd : x 0 0 = 1
  cin_one : ∀ t < L, k t 0 = 1
  adder_hull : ∀ t < L, ∀ i < bitWidth B (t + 1),
    FullAdderHull (x t i) (x t (i + 1)) (k t i) (s t i) (k t (i + 1))
  mux_hull : ∀ t < L, ∀ i < bitWidth B (t + 1),
    MuxHull (x t 0) (x t (i + 1)) (s t i) (x (t + 1) i)
  ballot_ge : ∀ t < L, (ballotMinM (t + 1) : ℝ) ≤ ∑ j ∈ Finset.range (t + 1), x j 0
  v2_one_run : ∀ t, t + bitWidth B t < L →
    ∑ j ∈ Finset.range (bitWidth B t + 1), x (t + j) 0 ≤ (bitWidth B t : ℝ)
  v2_prefix_bit : ∀ t km i, 2 ≤ km → km ≤ bitWidth B t → t + km ≤ L → i < km →
    ∑ j ∈ Finset.range km, x (t + j) 0 - x t i ≤ (km - 1 : ℝ)
  zero_run_pos : ∀ t, t + bitWidth B t - 1 < L →
    (1 : ℝ) ≤ ∑ j ∈ Finset.range (bitWidth B t), x (t + j) 0
  r3_box_sum : ∀ t ≤ L, r3 t 0 + r3 t 1 + r3 t 2 = 1 ∧ (∀ j : Fin 3, 0 ≤ r3 t j ∧ r3 t j ≤ 1)
  r3_mux : ∀ t < L, Mod3MuxHull (x t 0) (r3 t) (r3 (t + 1))
  q3_box : ∀ t ≤ L, ∀ p < q3Bits (bitWidth B t), 0 ≤ q3 t p ∧ q3 t p ≤ 1
  q3_eq : ∀ t ≤ L,
    altBitSum (bitWidth B t) (x t) -
      (r3 t 1 + 2 * r3 t 2) -
      3 * (∑ p ∈ Finset.range (q3Bits (bitWidth B t)), ((2 ^ p : ℕ) : ℝ) * q3 t p) =
      3 * (q3Min (bitWidth B t) : ℝ)

/-! ## 3. Shared Binary & Modular Helper Lemmas -/

/-- Sum of `n` binary bits equals `x % 2 ^ n`. -/
lemma sum_testBit_eq_mod (x n : ℕ) :
    ∑ i ∈ Finset.range n, (x / 2 ^ i % 2) * 2 ^ i = x % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ, Nat.mod_mul]
      ring

private lemma two_pow_modEq_alt (k : ℕ) :
    ((2 ^ k : ℕ) : ℤ) ≡ (if Even k then (1 : ℤ) else -1) [ZMOD 3] := by
  induction k with
  | zero => simp [Int.ModEq]
  | succ j ih =>
      rw [pow_succ, Nat.cast_mul]
      by_cases he : Even j
      · have hne : ¬ Even (j + 1) := by rcases he with ⟨u, hu⟩; rintro ⟨v, hv⟩; omega
        simp only [he, ↓reduceIte] at ih; simp only [hne, ↓reduceIte]
        have h := ih.mul_right 2; rw [Int.ModEq] at h ⊢; omega
      · have he' : Even (j + 1) := by
          rw [Nat.not_even_iff_odd] at he; rcases he with ⟨u, hu⟩; exact ⟨u + 1, by omega⟩
        simp only [he, ↓reduceIte] at ih; simp only [he', ↓reduceIte]
        have h := ih.mul_right 2; rw [Int.ModEq] at h ⊢; omega

/-- Alternating bit sum is congruent to `x` modulo `3`. -/
lemma altBitSum_nat_modEq_three (x n : ℕ) :
    (∑ i ∈ Finset.range n, (if Even i then (1 : ℤ) else -1) * ((x / 2 ^ i % 2 : ℕ) : ℤ)) ≡
      ((x % 2 ^ n : ℕ) : ℤ) [ZMOD 3] := by
  induction n with
  | zero => simp [Int.ModEq, Nat.mod_one]
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hsplit : ((x % 2 ^ (k + 1) : ℕ) : ℤ) =
          ((x % 2 ^ k : ℕ) : ℤ) + ((x / 2 ^ k % 2 : ℕ) : ℤ) * ((2 ^ k : ℕ) : ℤ) := by
        rw [← sum_testBit_eq_mod x (k + 1), Finset.sum_range_succ, sum_testBit_eq_mod x k]
        push_cast; ring
      rw [hsplit]
      have hterm := (two_pow_modEq_alt k).symm.mul_right ((x / 2 ^ k % 2 : ℕ) : ℤ)
      have hadd := ih.add hterm
      convert hadd using 1; ring

lemma q3_span_covers (W : ℕ) : 2 * W + 2 < 2 ^ q3Bits W :=
  Nat.lt_log2_self (n := 2 * W + 2)

lemma sum_bits_lt_two_pow (m : ℕ) (f : ℕ → ℕ) (hf : ∀ j < m, f j ≤ 1) :
    ∑ j ∈ Finset.range m, f j * 2 ^ j < 2 ^ m := by
  induction m with
  | zero => simp
  | succ r ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h1 := ih (fun j hj => hf j (by omega))
      have h2 := hf r (by omega)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with hr | hr <;> simp [hr] <;> omega

/-- `k` consecutive odd `3x + 1` steps force `2 ^ k ∣ x + 1`. -/
lemma consecutive_odd_dvd_succ {x k : ℕ}
    (hodd : ∀ j < k, collatzOrbit x j % 2 = 1) : 2 ^ k ∣ x + 1 := by
  induction k generalizing x with
  | zero => simp
  | succ m ih =>
      have hx0 : x % 2 = 1 := hodd 0 (by omega)
      have htail : ∀ j < m, collatzOrbit (collatzShortcut x) j % 2 = 1 := fun j hj => by
        have hs : collatzOrbit (collatzShortcut x) j = collatzOrbit x (1 + j) := orbit_shift x 1 j
        rw [hs]; exact hodd (1 + j) (by omega)
      rcases ih htail with ⟨q, hq⟩
      have hst : 2 * (collatzShortcut x + 1) = 3 * (x + 1) := by
        simp only [collatzShortcut, hx0, ↓reduceIte]; omega
      have hmul : 2 ^ (m + 1) ∣ 3 * (x + 1) := ⟨q, by rw [pow_succ', ← hst, hq]; ring⟩
      exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left _ (by decide)) hmul

/-- `k` consecutive even `3x + 1` steps force `2 ^ k ∣ x`. -/
lemma consecutive_even_dvd {x k : ℕ}
    (heven : ∀ j < k, collatzOrbit x j % 2 = 0) : 2 ^ k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ m ih =>
      have hx0 : x % 2 = 0 := heven 0 (by omega)
      have htail : ∀ j < m, collatzOrbit (collatzShortcut x) j % 2 = 0 := fun j hj => by
        have hs : collatzOrbit (collatzShortcut x) j = collatzOrbit x (1 + j) := orbit_shift x 1 j
        rw [hs]; exact heven (1 + j) (by omega)
      rcases ih htail with ⟨q, hq⟩
      have hst : 2 * collatzShortcut x = x := by
        simp only [collatzShortcut, show x % 2 ≠ 1 by omega, ↓reduceIte]; omega
      exact ⟨q, by rw [pow_succ', ← hst, hq]; ring⟩

end

end CollatzAnalytic.BitAdderPolytopeFormalModelBase

/- APAF Bioinformatics | BitAdderPolytopeFormalModelBase.lean | Approved | 2026-12-22 -/
