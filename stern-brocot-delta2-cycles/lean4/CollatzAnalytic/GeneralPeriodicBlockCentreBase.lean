/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.TwoLogWuPadeKappa9

/-!
# Universal Arbitrary-Period Rational-Centre Law & `(P₁^L, P₂^M)` Cycle Finiteness (`#633` Base)

Generalises `#631`/`#632` from period-`2` (`v ∈ {1, 2}`) to arbitrary finite shortcut parity
blocks `P : List Bool` (`false` = even step `x / 2`, `true` = odd step `(3x + c) / 2`):

1. **Affine carry & homogeneous rational-centre law (`blockStep_affine_eq`,
   `blockStep_iter_centre_eq`):**
   With `p = P.length`, `m = blockOnes P`, `D_P = 2^p - 3^m`, and `C_P = blockCarry P`,
   every `k` iterations satisfy
   `2^(p * k) * (D_P * x_k - c * C_P) = 3^(m * k) * (D_P * x_0 - c * C_P)`.
2. **Generalised Pillai dual divisibility lock (`twoBlock_pillai_dual_divisibility_lock`):**
   For any ascending block `P₁` (`3^m₁ > 2^p₁`, `E₁ = 3^m₁ - 2^p₁ > 0`) and descending block
   `P₂` (`3^m₂ < 2^p₂`, `D₂ = 2^p₂ - 3^m₂ > 0`), any `(P₁^L, P₂^M)` positive cycle satisfies
   `2^(p₁ * L) ∣ D₂ * (E₁ * x₀ + c * C₁)` and `3^(m₂ * M) ∣ E₁ * (D₂ * x₀ - c * C₂)`.
3. **Universal effective finiteness (`all_general_twoBlock_pos_cycles_finite`):**
   Intersecting with `TwoLogWuPadeKappa9.linear_form_two_log_kappa9_unconditional` (`κ = 9`,
   `0` axioms) proves finiteness of all positive `(P₁^L, P₂^M)` cycles for every `c ≥ 1` and
   every ascending/descending pair `(P₁, P₂)`, contrasted with exact witnesses `3x + 5@19`
   (`P₁ = [true], P₂ = [true, false, false], L = 2, M = 1`), `3x + 5@23`
   (`P₁ = [true], P₂ = [true, false], L = 1, M = 2`), and `3x - 1@5` (`c = -1, L = 1, M = 1`).
-/

namespace CollatzAnalytic.GeneralPeriodicBlockCentreBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.TwoLogWuPadeKappa9

/-- Number of odd (`true`) steps in a shortcut parity block `P`. -/
def blockOnes : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + blockOnes bs

/-- Exact affine carry `C(P)` such that `2^(P.length) * x' = 3^(blockOnes P) * x + c * C(P)`. -/
def blockCarry : List Bool → ℤ
  | [] => 0
  | b :: bs => 2 * blockCarry bs + (if b then (3 : ℤ) ^ blockOnes bs else 0)

/-- Denominator `D_P = 2^(P.length) - 3^(blockOnes P)`. -/
def blockDenom (P : List Bool) : ℤ :=
  (2 : ℤ) ^ P.length - (3 : ℤ) ^ blockOnes P

/-- Single rational shortcut step for map `(3x + c) / 2` (odd) / `x / 2` (even). -/
def qShortcut (c : ℤ) (b : Bool) (x : ℚ) : ℚ :=
  if b then (3 * x + (c : ℚ)) / 2 else x / 2

/-- Apply a parity block `P` sequentially over `ℚ`. -/
def blockApplyQ (c : ℤ) : List Bool → ℚ → ℚ
  | [], x => x
  | b :: bs, x => blockApplyQ c bs (qShortcut c b x)

lemma blockCarry_nonneg : ∀ P : List Bool, 0 ≤ blockCarry P
  | [] => le_rfl
  | b :: bs => by
      have ih := blockCarry_nonneg bs
      unfold blockCarry
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> positivity

lemma blockCarry_pos_of_ones_pos : ∀ {P : List Bool}, 1 ≤ blockOnes P → 1 ≤ blockCarry P
  | [], h => by simp [blockOnes] at h
  | true :: bs, _ => by
      have ih := blockCarry_nonneg bs
      have h3 : (1 : ℤ) ≤ (3 : ℤ) ^ blockOnes bs := one_le_pow₀ (by norm_num)
      unfold blockCarry; simp only [↓reduceIte]; omega
  | false :: bs, h => by
      have h' : 1 ≤ blockOnes bs := by simpa [blockOnes] using h
      have ih := blockCarry_pos_of_ones_pos h'
      unfold blockCarry; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- Exact affine identity for applying any parity block `P` over `ℚ`. -/
theorem blockApplyQ_affine_eq (c : ℤ) : ∀ (P : List Bool) (x : ℚ),
    (2 : ℚ) ^ P.length * blockApplyQ c P x =
      (3 : ℚ) ^ blockOnes P * x + (c : ℚ) * (blockCarry P : ℚ)
  | [], x => by simp [blockApplyQ, blockOnes, blockCarry]
  | b :: bs, x => by
      have ih := blockApplyQ_affine_eq c bs (qShortcut c b x)
      simp only [List.length_cons, pow_succ', blockApplyQ, blockOnes, blockCarry]
      rw [mul_assoc, ih]
      cases b with
      | false =>
          simp only [qShortcut, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
          push_cast; ring
      | true =>
          simp only [qShortcut, ↓reduceIte, pow_succ', pow_add]
          push_cast; ring

/-- Exact one-block rational-centre identity over `ℤ` whenever `2^p * x' = 3^m * x + c * C_P`. -/
theorem block_one_step_centre_eq (p m : ℕ) (c C x x' : ℤ)
    (hstep : (2 : ℤ) ^ p * x' = (3 : ℤ) ^ m * x + c * C) :
    let D : ℤ := (2 : ℤ) ^ p - (3 : ℤ) ^ m
    (2 : ℤ) ^ p * (D * x' - c * C) = (3 : ℤ) ^ m * (D * x - c * C) := by
  intro D; dsimp only [D]
  have h1 : (2 : ℤ) ^ p * (((2 : ℤ) ^ p - (3 : ℤ) ^ m) * x' - c * C) =
      ((2 : ℤ) ^ p - (3 : ℤ) ^ m) * ((2 : ℤ) ^ p * x') - (2 : ℤ) ^ p * (c * C) := by ring
  rw [h1, hstep]; ring

/-- Universal `k`-iteration rational-centre identity for any parity block `P` (`0` axioms). -/
theorem block_iter_centre_eq (c : ℤ) (P : List Bool) (x : ℕ → ℤ)
    (hrec : ∀ t : ℕ,
      (2 : ℤ) ^ P.length * x (t + 1) = (3 : ℤ) ^ blockOnes P * x t + c * blockCarry P) :
    ∀ k : ℕ,
      (2 : ℤ) ^ (P.length * k) * (blockDenom P * x k - c * blockCarry P) =
        (3 : ℤ) ^ (blockOnes P * k) * (blockDenom P * x 0 - c * blockCarry P)
  | 0 => by simp
  | k + 1 => by
      have ih := block_iter_centre_eq c P x hrec k
      have hstep := block_one_step_centre_eq P.length (blockOnes P) c (blockCarry P) (x k) (x (k + 1)) (hrec k)
      change (2 : ℤ) ^ P.length * (blockDenom P * x (k + 1) - c * blockCarry P) =
        (3 : ℤ) ^ blockOnes P * (blockDenom P * x k - c * blockCarry P) at hstep
      rw [show P.length * (k + 1) = P.length * k + P.length by ring, pow_add, mul_assoc, hstep,
        show (2 : ℤ) ^ (P.length * k) * ((3 : ℤ) ^ blockOnes P * (blockDenom P * x k - c * blockCarry P)) =
          (3 : ℤ) ^ blockOnes P * ((2 : ℤ) ^ (P.length * k) * (blockDenom P * x k - c * blockCarry P)) by ring,
        ih, show blockOnes P * (k + 1) = blockOnes P * k + blockOnes P by ring, pow_add]
      ring

/-- Predicate stating that `P` is an ascending shortcut block (`3^m > 2^p`, so `m ≥ 1` and `C_P ≥ 1`). -/
def IsAscendingBlock (P : List Bool) : Prop :=
  1 ≤ P.length ∧ 2 ^ P.length < 3 ^ blockOnes P

/-- Predicate stating that `P` is a descending shortcut block (`3^m < 2^p` and `m ≥ 1`). -/
def IsDescendingBlock (P : List Bool) : Prop :=
  1 ≤ blockOnes P ∧ 3 ^ blockOnes P < 2 ^ P.length

/-- Dual integer equations characterising a positive `(P₁^L, P₂^M)` two-block cycle starting at `x₀`. -/
def IsPosGeneralTwoBlockCycle (c : ℤ) (P₁ P₂ : List Bool) (p : ℕ × ℕ × ℤ) : Prop :=
  let (L, M, x0) := p
  let p1 := P₁.length; let m1 := blockOnes P₁; let E1 : ℤ := (3 : ℤ) ^ m1 - (2 : ℤ) ^ p1
  let p2 := P₂.length; let m2 := blockOnes P₂; let D2 : ℤ := (2 : ℤ) ^ p2 - (3 : ℤ) ^ m2
  let C1 := blockCarry P₁; let C2 := blockCarry P₂
  let G : ℤ := E1 * C2 + D2 * C1
  let S := p1 * L + p2 * M; let A := m1 * L + m2 * M
  1 ≤ L ∧ 1 ≤ M ∧ 1 ≤ x0 ∧
  D2 * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) * (E1 * x0 + c * C1) =
    c * G * (2 : ℤ) ^ (p1 * L) * ((2 : ℤ) ^ (p2 * M) - (3 : ℤ) ^ (m2 * M)) ∧
  E1 * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) * (D2 * x0 - c * C2) =
    c * G * (3 : ℤ) ^ (m2 * M) * ((3 : ℤ) ^ (m1 * L) - (2 : ℤ) ^ (p1 * L))

/-- Linking two rational-centre segments `P₁^L : x₀ → y` and `P₂^M : y → x₀` yields the exact
`IsPosGeneralTwoBlockCycle` dual equations. -/
theorem twoBlock_cycle_from_two_segments {c : ℤ} {P₁ P₂ : List Bool} {L M : ℕ} {x0 y : ℤ}
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hx0 : 1 ≤ x0)
    (hseg1 :
      let E1 : ℤ := (3 : ℤ) ^ blockOnes P₁ - (2 : ℤ) ^ P₁.length
      (2 : ℤ) ^ (P₁.length * L) * (E1 * y + c * blockCarry P₁) =
        (3 : ℤ) ^ (blockOnes P₁ * L) * (E1 * x0 + c * blockCarry P₁))
    (hseg2 :
      let D2 : ℤ := (2 : ℤ) ^ P₂.length - (3 : ℤ) ^ blockOnes P₂
      (2 : ℤ) ^ (P₂.length * M) * (D2 * x0 - c * blockCarry P₂) =
        (3 : ℤ) ^ (blockOnes P₂ * M) * (D2 * y - c * blockCarry P₂)) :
    IsPosGeneralTwoBlockCycle c P₁ P₂ (L, M, x0) := by
  refine ⟨hL, hM, hx0, ?_, ?_⟩
  · dsimp only at hseg1 hseg2 ⊢
    rw [pow_add, pow_add]
    have h1 := congrArg (fun z => (2 : ℤ) ^ (P₁.length * L) * ((3 : ℤ) ^ blockOnes P₁ - (2 : ℤ) ^ P₁.length) * z) hseg2
    have h2 := congrArg (fun z => (3 : ℤ) ^ (blockOnes P₂ * M) * ((2 : ℤ) ^ P₂.length - (3 : ℤ) ^ blockOnes P₂) * z) hseg1
    linarith
  · dsimp only at hseg1 hseg2 ⊢
    rw [pow_add, pow_add]
    have h1 := congrArg (fun z => (2 : ℤ) ^ (P₁.length * L) * ((3 : ℤ) ^ blockOnes P₁ - (2 : ℤ) ^ P₁.length) * z) hseg2
    have h2 := congrArg (fun z => (3 : ℤ) ^ (blockOnes P₂ * M) * ((2 : ℤ) ^ P₂.length - (3 : ℤ) ^ blockOnes P₂) * z) hseg1
    linarith

private lemma coprime_pow2_two_pow_sub_three_pow (a b c : ℕ) :
    IsCoprime ((2 : ℤ) ^ a) ((2 : ℤ) ^ (b + 1) - (3 : ℤ) ^ c) := by
  refine (show IsCoprime (2 : ℤ) ((2 : ℤ) ^ (b + 1) - (3 : ℤ) ^ c) from ?_).pow_left
  have hodd : ((2 : ℤ) ^ (b + 1) - (3 : ℤ) ^ c) % 2 = 1 := by
    have h2 : (2 : ℤ) ^ (b + 1) % 2 = 0 := by rw [pow_succ']; omega
    have h3 : (3 : ℤ) ^ c % 2 = 1 := by
      induction c with
      | zero => norm_num
      | succ n ih => rw [pow_succ']; omega
    omega
  refine ⟨((2 : ℤ) ^ (b + 1) - (3 : ℤ) ^ c) / 2 + 1, -1, ?_⟩
  omega

private lemma coprime_pow3_two_pow_sub_three_pow (a b c : ℕ) :
    IsCoprime ((3 : ℤ) ^ a) ((2 : ℤ) ^ b - (3 : ℤ) ^ (c + 1)) := by
  refine (show IsCoprime (3 : ℤ) ((2 : ℤ) ^ b - (3 : ℤ) ^ (c + 1)) from ?_).pow_left
  have h2m3 : (2 : ℤ) ^ b % 3 ≠ 0 := by
    induction b with
    | zero => norm_num
    | succ n ih => rw [pow_succ']; omega
  have h3m : (3 : ℤ) ^ (c + 1) % 3 = 0 := by rw [pow_succ']; omega
  set d : ℤ := (2 : ℤ) ^ b - (3 : ℤ) ^ (c + 1)
  have hdm : d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hdm with h1 | h2
  · exact ⟨-(d / 3), 1, by omega⟩
  · exact ⟨d / 3 + 1, -1, by omega⟩

/-- **Universal Generalised Pillai Dual Divisibility Lock (`0` Axioms).** -/
theorem twoBlock_pillai_dual_divisibility_lock
    {c : ℤ} (hc : 1 ≤ c) {P₁ P₂ : List Bool}
    (h1 : IsAscendingBlock P₁) (h2 : IsDescendingBlock P₂)
    {L M : ℕ} {x0 : ℤ}
    (hcyc : IsPosGeneralTwoBlockCycle c P₁ P₂ (L, M, x0)) :
    let p1 := P₁.length; let m1 := blockOnes P₁; let E1 : ℤ := (3 : ℤ) ^ m1 - (2 : ℤ) ^ p1
    let p2 := P₂.length; let m2 := blockOnes P₂; let D2 : ℤ := (2 : ℤ) ^ p2 - (3 : ℤ) ^ m2
    let C1 := blockCarry P₁; let C2 := blockCarry P₂
    let G : ℤ := E1 * C2 + D2 * C1
    let S := p1 * L + p2 * M; let A := m1 * L + m2 * M
    let D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ A
    0 < D ∧
    3 ^ A < 2 ^ S ∧
    c * C2 < D2 * x0 ∧
    ((2 : ℤ) ^ (p1 * L)) ∣ (D2 * (E1 * x0 + c * C1)) ∧
    ((3 : ℤ) ^ (m2 * M)) ∣ (E1 * (D2 * x0 - c * C2)) ∧
    D < c * G * (3 : ℤ) ^ (m1 * L) ∧
    E1 * D2 * x0 ≤ c * (G * (3 : ℤ) ^ (m1 * L + m2 * M) + E1 * C2) := by
  obtain ⟨hL, hM, hx0, hplus, hminus⟩ := hcyc
  intro p1 m1 E1 p2 m2 D2 C1 C2 G S A D
  have hm1_pos : 1 ≤ m1 := by
    by_contra hz
    have hm0 : m1 = 0 := by omega
    have hlt := h1.2; change 2 ^ p1 < 3 ^ m1 at hlt; rw [hm0, pow_zero] at hlt
    have : 2 ≤ 2 ^ p1 := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1.1
    omega
  have hp2_pos : 1 ≤ p2 := by
    by_contra hz
    have hp0 : p2 = 0 := by omega
    have hlt := h2.2; change 3 ^ m2 < 2 ^ p2 at hlt; rw [hp0, pow_zero] at hlt
    have : 3 ≤ 3 ^ m2 := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) h2.1
    omega
  have hE1_pos : 0 < E1 := by
    have : (2 : ℤ) ^ p1 < (3 : ℤ) ^ m1 := by exact_mod_cast h1.2
    dsimp only [E1]; linarith
  have hD2_pos : 0 < D2 := by
    have : (3 : ℤ) ^ m2 < (2 : ℤ) ^ p2 := by exact_mod_cast h2.2
    dsimp only [D2]; linarith
  have hC1_pos : 1 ≤ C1 := blockCarry_pos_of_ones_pos hm1_pos
  have hC2_pos : 1 ≤ C2 := blockCarry_pos_of_ones_pos h2.1
  have hG_pos : 0 < G := by dsimp only [G]; nlinarith
  have h2p2M_gt : (3 : ℤ) ^ (m2 * M) < (2 : ℤ) ^ (p2 * M) := by
    rw [pow_mul, pow_mul]
    exact pow_lt_pow_left₀ (by exact_mod_cast h2.2) (by positivity) (by omega)
  have h3m1L_gt : (2 : ℤ) ^ (p1 * L) < (3 : ℤ) ^ (m1 * L) := by
    rw [pow_mul, pow_mul]
    exact pow_lt_pow_left₀ (by exact_mod_cast h1.2) (by positivity) (by omega)
  have hD_pos : 0 < D := by
    have hlhs_pos : 0 < D2 * (E1 * x0 + c * C1) :=
      mul_pos hD2_pos (add_pos (mul_pos hE1_pos (by omega)) (mul_pos (by omega) (by omega)))
    have hrhs_pos : 0 < c * G * (2 : ℤ) ^ (p1 * L) * ((2 : ℤ) ^ (p2 * M) - (3 : ℤ) ^ (m2 * M)) :=
      mul_pos (mul_pos (mul_pos (by omega) hG_pos) (by positivity)) (by linarith)
    have hD_mul : D * (D2 * (E1 * x0 + c * C1)) =
        c * G * (2 : ℤ) ^ (p1 * L) * ((2 : ℤ) ^ (p2 * M) - (3 : ℤ) ^ (m2 * M)) := by
      change D2 * D * (E1 * x0 + c * C1) = _ at hplus; linarith
    exact pos_of_mul_pos_left (hD_mul.symm ▸ hrhs_pos) hlhs_pos.le
  have h3A_lt : 3 ^ A < 2 ^ S := by
    have : (3 : ℤ) ^ A < (2 : ℤ) ^ S := by dsimp only [D] at hD_pos; linarith
    exact_mod_cast this
  have hcx : c * C2 < D2 * x0 := by
    have hrhs_pos : 0 < c * G * (3 : ℤ) ^ (m2 * M) * ((3 : ℤ) ^ (m1 * L) - (2 : ℤ) ^ (p1 * L)) :=
      mul_pos (mul_pos (mul_pos (by omega) hG_pos) (by positivity)) (by linarith)
    have hE1D_pos : 0 < E1 * D := mul_pos hE1_pos hD_pos
    have hsub_pos : 0 < D2 * x0 - c * C2 := by
      change E1 * D * (D2 * x0 - c * C2) = _ at hminus
      exact pos_of_mul_pos_right (hminus.symm ▸ hrhs_pos) hE1D_pos.le
    linarith
  have hS_pos : 1 ≤ S := by
    have : 1 ≤ p2 * M := Nat.mul_pos hp2_pos hM
    dsimp only [S]; omega
  have hA_pos : 1 ≤ A := by
    have : 1 ≤ m2 * M := Nat.mul_pos h2.1 hM
    dsimp only [A]; omega
  have hcop2 : IsCoprime ((2 : ℤ) ^ (p1 * L)) D := by
    rw [show D = (2 : ℤ) ^ ((S - 1) + 1) - (3 : ℤ) ^ A by dsimp only [D]; congr 2; omega]
    exact coprime_pow2_two_pow_sub_three_pow (p1 * L) (S - 1) A
  have hcop3 : IsCoprime ((3 : ℤ) ^ (m2 * M)) D := by
    rw [show D = (2 : ℤ) ^ S - (3 : ℤ) ^ ((A - 1) + 1) by dsimp only [D]; congr 2; omega]
    exact coprime_pow3_two_pow_sub_three_pow (m2 * M) S (A - 1)
  have hdvd2 : ((2 : ℤ) ^ (p1 * L)) ∣ (D2 * (E1 * x0 + c * C1)) := by
    apply hcop2.dvd_of_dvd_mul_left
    refine ⟨c * G * ((2 : ℤ) ^ (p2 * M) - (3 : ℤ) ^ (m2 * M)), ?_⟩
    change D2 * D * (E1 * x0 + c * C1) = _ at hplus; linarith
  have hdvd3 : ((3 : ℤ) ^ (m2 * M)) ∣ (E1 * (D2 * x0 - c * C2)) := by
    apply hcop3.dvd_of_dvd_mul_left
    refine ⟨c * G * ((3 : ℤ) ^ (m1 * L) - (2 : ℤ) ^ (p1 * L)), ?_⟩
    change E1 * D * (D2 * x0 - c * C2) = _ at hminus; linarith
  obtain ⟨u, hu⟩ := hdvd3
  have h3mM_pos : (0 : ℤ) < (3 : ℤ) ^ (m2 * M) := by positivity
  have hu_pos : 1 ≤ u := by
    have hl_pos : 0 < E1 * (D2 * x0 - c * C2) := mul_pos hE1_pos (sub_pos.mpr hcx)
    have : 0 < u := pos_of_mul_pos_right (hu ▸ hl_pos) h3mM_pos.le
    omega
  have hDu : D * u = c * G * ((3 : ℤ) ^ (m1 * L) - (2 : ℤ) ^ (p1 * L)) := by
    change E1 * D * (D2 * x0 - c * C2) = _ at hminus
    have hmul : (3 : ℤ) ^ (m2 * M) * (D * u) =
        (3 : ℤ) ^ (m2 * M) * (c * G * ((3 : ℤ) ^ (m1 * L) - (2 : ℤ) ^ (p1 * L))) := by
      calc (3 : ℤ) ^ (m2 * M) * (D * u) = D * ((3 : ℤ) ^ (m2 * M) * u) := by ring
        _ = D * (E1 * (D2 * x0 - c * C2)) := by rw [← hu]
        _ = E1 * D * (D2 * x0 - c * C2) := by ring
        _ = _ := by rw [hminus]; ring
    exact mul_left_cancel₀ h3mM_pos.ne' hmul
  have hD_lt : D < c * G * (3 : ℤ) ^ (m1 * L) := by
    have h2pL_pos : (0 : ℤ) < (2 : ℤ) ^ (p1 * L) := by positivity
    have hcG_pos : 0 < c * G := mul_pos (by omega) hG_pos
    have h1_lt : D * u < c * G * (3 : ℤ) ^ (m1 * L) := by
      rw [hDu]
      exact mul_lt_mul_of_pos_left (by linarith) hcG_pos
    have hD_le : D ≤ D * u := le_mul_of_one_le_right hD_pos.le hu_pos
    exact lt_of_le_of_lt hD_le h1_lt
  have hu_le : u ≤ c * G * (3 : ℤ) ^ (m1 * L) := by
    have h2pL_pos : (0 : ℤ) < (2 : ℤ) ^ (p1 * L) := by positivity
    have hcG_pos : 0 < c * G := mul_pos (by omega) hG_pos
    have h1_lt : D * u < c * G * (3 : ℤ) ^ (m1 * L) := by
      rw [hDu]
      exact mul_lt_mul_of_pos_left (by linarith) hcG_pos
    have hu_le_Du : u ≤ D * u := le_mul_of_one_le_left (by omega) (by omega)
    exact hu_le_Du.trans h1_lt.le
  have hEx0_le : E1 * D2 * x0 ≤ c * (G * (3 : ℤ) ^ (m1 * L + m2 * M) + E1 * C2) := by
    have hmul : E1 * (D2 * x0 - c * C2) ≤ (3 : ℤ) ^ (m2 * M) * (c * G * (3 : ℤ) ^ (m1 * L)) := by
      rw [hu]; exact mul_le_mul_of_nonneg_left hu_le h3mM_pos.le
    have hpow : (3 : ℤ) ^ (m2 * M) * (c * G * (3 : ℤ) ^ (m1 * L)) =
        c * G * (3 : ℤ) ^ (m1 * L + m2 * M) := by rw [pow_add]; ring
    linarith
  exact ⟨hD_pos, h3A_lt, hcx, hdvd2, ⟨u, hu⟩, hD_lt, hEx0_le⟩

private lemma pow_ten_div_factorial_le_three_pow_gp (M : ℕ) :
    (M : ℝ) ^ (10 : ℕ) / (Nat.factorial 10 : ℝ) ≤ (3 : ℝ) ^ M := by
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_lt_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at h
  have harg_nn : 0 ≤ (M : ℝ) * Real.log 3 := by positivity
  have hterm : ((M : ℝ) * Real.log 3) ^ (10 : ℕ) / (Nat.factorial 10 : ℝ) ≤
      Real.exp ((M : ℝ) * Real.log 3) := by
    have hsum := Real.sum_le_exp_of_nonneg harg_nn 11
    have hsingle : ((M : ℝ) * Real.log 3) ^ (10 : ℕ) / (Nat.factorial 10 : ℝ) ≤
        ∑ i ∈ Finset.range 11, ((M : ℝ) * Real.log 3) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => ((M : ℝ) * Real.log 3) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by decide))
    exact hsingle.trans hsum
  rw [exp_nat_mul_log 3 (by norm_num) M] at hterm
  have hle : (M : ℝ) ≤ (M : ℝ) * Real.log 3 := by
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith only [hlog3_gt1, hMnn]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg M) hle 10)
    (by positivity)).trans hterm

/-- **Universal Effective Finiteness of All Positive `(P₁^L, P₂^M)` Two-Block Cycles (`0` Axioms).**
For every `c ≥ 1`, every ascending parity block `P₁`, and every descending parity block `P₂`,
the set of positive `(P₁^L, P₂^M)` cycles is finite (explicitly bounded via Wu `κ = 9`),
contrasted with the exact positive witnesses `3x + 5@19` (`(1^2, 3)`) and `3x + 5@23` (`(1, 2^2)`)
and the sign-reversed foil `3x - 1@5` (`(1, 2)`). -/
theorem all_general_twoBlock_pos_cycles_finite_and_sharp :
    (∀ (c : ℤ), 1 ≤ c → ∀ (P₁ P₂ : List Bool),
      IsAscendingBlock P₁ → IsDescendingBlock P₂ →
      {p : ℕ × ℕ × ℤ | IsPosGeneralTwoBlockCycle c P₁ P₂ p}.Finite) ∧
    IsPosGeneralTwoBlockCycle 5 [true] [true, false, false] (2, 1, 19) ∧
    IsPosGeneralTwoBlockCycle 5 [true] [true, false] (1, 2, 23) ∧
    IsPosGeneralTwoBlockCycle (-1) [true] [true, false] (1, 1, 5) := by
  obtain ⟨C₉, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  refine ⟨fun c hc P₁ P₂ h1 h2 => ?_,
    by simp [IsPosGeneralTwoBlockCycle, blockOnes, blockCarry],
    by simp [IsPosGeneralTwoBlockCycle, blockOnes, blockCarry],
    by simp [IsPosGeneralTwoBlockCycle, blockOnes, blockCarry]⟩
  set p1 := P₁.length; set m1 := blockOnes P₁
  set p2 := P₂.length; set m2 := blockOnes P₂
  set E1 : ℤ := (3 : ℤ) ^ m1 - (2 : ℤ) ^ p1
  set D2 : ℤ := (2 : ℤ) ^ p2 - (3 : ℤ) ^ m2
  set C1 := blockCarry P₁; set C2 := blockCarry P₂
  set G : ℤ := E1 * C2 + D2 * C1
  have hm1_pos : 1 ≤ m1 := by
    by_contra hz; have hm0 : m1 = 0 := by omega
    have hlt := h1.2; change 2 ^ p1 < 3 ^ m1 at hlt; rw [hm0, pow_zero] at hlt
    have : 2 ≤ 2 ^ p1 := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1.1
    omega
  have hp2_pos : 1 ≤ p2 := by
    by_contra hz; have hp0 : p2 = 0 := by omega
    have hlt := h2.2; change 3 ^ m2 < 2 ^ p2 at hlt; rw [hp0, pow_zero] at hlt
    have : 3 ≤ 3 ^ m2 := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) h2.1
    omega
  have hE1_pos : 0 < E1 := by
    have : (2 : ℤ) ^ p1 < (3 : ℤ) ^ m1 := by exact_mod_cast h1.2
    dsimp only [E1]; linarith
  have hD2_pos : 0 < D2 := by
    have : (3 : ℤ) ^ m2 < (2 : ℤ) ^ p2 := by exact_mod_cast h2.2
    dsimp only [D2]; linarith
  have hC1_pos : 1 ≤ C1 := blockCarry_pos_of_ones_pos hm1_pos
  have hC2_pos : 1 ≤ C2 := blockCarry_pos_of_ones_pos h2.1
  have hG_pos : 0 < G := add_pos (mul_pos hE1_pos (by omega)) (mul_pos hD2_pos (by omega))
  have hδ1_pos : 0 < (m1 : ℝ) * Real.log 3 - (p1 : ℝ) * Real.log 2 := by
    have hpow : ((2 : ℝ) ^ p1) < ((3 : ℝ) ^ m1) := by exact_mod_cast h1.2
    have hlg := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; linarith
  set K12 : ℝ := ((p2 : ℝ) * Real.log 2) / ((m1 : ℝ) * Real.log 3 - (p1 : ℝ) * Real.log 2)
  have hK12_pos : 0 < K12 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [K12]; positivity
  set Ks : ℝ := (p1 : ℝ) * K12 + (p2 : ℝ)
  have hKs_pos : 0 < Ks := by dsimp only [Ks]; positivity
  set M₀ : ℕ := Nat.ceil ((Nat.factorial 10 : ℝ) * (c : ℝ) * (G : ℝ) * C₉ * Ks ^ (9 : ℕ)) + 1
  set L₀ : ℕ := Nat.ceil (K12 * (M₀ : ℝ)) + 1
  set X₀ : ℤ := c * (G * (3 : ℤ) ^ (m1 * L₀ + m2 * M₀) + E1 * C2)
  let fullBox : Finset (ℕ × ℕ × ℤ) :=
    (Finset.Ico 1 L₀).biUnion fun L =>
      (Finset.Ico 1 M₀).biUnion fun M =>
        (Finset.Icc (1 : ℤ) X₀).image fun x0 => (L, M, x0)
  refine fullBox.finite_toSet.subset ?_
  rintro ⟨L, M, x0⟩ hcyc
  have hlock := twoBlock_pillai_dual_divisibility_lock hc h1 h2 hcyc
  obtain ⟨hD_pos, h3A_lt, _, _, _, hD_lt, hEx0_le⟩ := hlock
  have hL : 1 ≤ L := hcyc.1
  have hM : 1 ≤ M := hcyc.2.1
  have hx0 : 1 ≤ x0 := hcyc.2.2.1
  set S : ℕ := p1 * L + p2 * M
  set A : ℕ := m1 * L + m2 * M
  have hL_le_KM : (L : ℝ) ≤ K12 * (M : ℝ) := by
    have hlf : 0 < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := linear_form_pos A S h3A_lt
    have h2 : (L : ℝ) * ((m1 : ℝ) * Real.log 3 - (p1 : ℝ) * Real.log 2) <
        (M : ℝ) * ((p2 : ℝ) * Real.log 2 - (m2 : ℝ) * Real.log 3) := by
      push_cast [S, A] at hlf; linarith
    have hm2_nn : 0 ≤ (m2 : ℝ) * Real.log 3 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    have h3 : (L : ℝ) * ((m1 : ℝ) * Real.log 3 - (p1 : ℝ) * Real.log 2) ≤ (M : ℝ) * ((p2 : ℝ) * Real.log 2) := by
      have : (0 : ℝ) ≤ (M : ℝ) * ((m2 : ℝ) * Real.log 3) := mul_nonneg (Nat.cast_nonneg _) hm2_nn
      linarith
    dsimp only [K12]
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ1_pos]
    linarith
  have hS_le : (S : ℝ) ≤ Ks * (M : ℝ) := by
    push_cast [S]; dsimp only [Ks]
    have hp := mul_le_mul_of_nonneg_left hL_le_KM (Nat.cast_nonneg p1)
    linarith
  have hAS : A < S := exponent_lt A S h3A_lt
  have hlf_pos : 0 < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := linear_form_pos A S h3A_lt
  have hA1 : 1 ≤ A := by
    have h1M : 1 ≤ m2 * M := Nat.mul_pos h2.1 hM
    dsimp only [A]; omega
  have hmeas_bd := hmeas.2.2 S A (by omega) hAS.le
  rw [abs_of_pos hlf_pos, show (S : ℝ) ^ (9 : ℝ) = (S : ℝ) ^ (9 : ℕ) by norm_cast] at hmeas_bd
  have hbridge := pow_sub_ge_linear_form A S
  have hwu_int : (3 : ℝ) ^ A ≤ ((2 : ℝ) ^ S - (3 : ℝ) ^ A) * (C₉ * (S : ℝ) ^ (9 : ℕ)) := by
    have hK_nn : 0 ≤ C₉ * (S : ℝ) ^ (9 : ℕ) := mul_nonneg hmeas.2.1.le (by positivity)
    calc (3 : ℝ) ^ A = (3 : ℝ) ^ A * 1 := (mul_one _).symm
      _ ≤ (3 : ℝ) ^ A * (((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) * (C₉ * (S : ℝ) ^ (9 : ℕ))) :=
          mul_le_mul_of_nonneg_left hmeas_bd (by positivity)
      _ = ((3 : ℝ) ^ A * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3)) * (C₉ * (S : ℝ) ^ (9 : ℕ)) := by ring
      _ ≤ ((2 : ℝ) ^ S - (3 : ℝ) ^ A) * (C₉ * (S : ℝ) ^ (9 : ℕ)) :=
          mul_le_mul_of_nonneg_right hbridge hK_nn
  have hD_lt_r : (2 : ℝ) ^ S - (3 : ℝ) ^ A < (c : ℝ) * (G : ℝ) * (3 : ℝ) ^ (m1 * L) := by
    have hz : (((2 : ℤ) ^ S - (3 : ℤ) ^ A : ℤ) : ℝ) < ((c * G * (3 : ℤ) ^ (m1 * L) : ℤ) : ℝ) :=
      Int.cast_lt.mpr hD_lt
    push_cast at hz; exact hz
  have hS9_le : (S : ℝ) ^ (9 : ℕ) ≤ (Ks * (M : ℝ)) ^ (9 : ℕ) :=
    pow_le_pow_left₀ (Nat.cast_nonneg S) hS_le 9
  have hD_pos_r : 0 < (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
    have : (3 : ℝ) ^ A < (2 : ℝ) ^ S := by exact_mod_cast h3A_lt
    linarith
  have hmul_lt : (3 : ℝ) ^ A < ((c : ℝ) * (G : ℝ) * (3 : ℝ) ^ (m1 * L)) * (C₉ * (Ks * (M : ℝ)) ^ (9 : ℕ)) := by
    have h1' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS9_le hmeas.2.1.le) hD_pos_r.le
    have h2' := mul_lt_mul_of_pos_right hD_lt_r
      (mul_pos hmeas.2.1 (pow_pos (mul_pos hKs_pos (Nat.cast_pos.mpr (by omega : 0 < M))) 9))
    exact lt_of_le_of_lt (hwu_int.trans h1') h2'
  have h3m2M_lt : (3 : ℝ) ^ (m2 * M) < (c : ℝ) * (G : ℝ) * C₉ * (Ks * (M : ℝ)) ^ (9 : ℕ) := by
    have h3L_pos : (0 : ℝ) < (3 : ℝ) ^ (m1 * L) := by positivity
    rw [show A = m1 * L + m2 * M from rfl, pow_add] at hmul_lt
    exact lt_of_mul_lt_mul_left (by linarith : (3 : ℝ) ^ (m1 * L) * (3 : ℝ) ^ (m2 * M) <
      (3 : ℝ) ^ (m1 * L) * ((c : ℝ) * (G : ℝ) * C₉ * (Ks * (M : ℝ)) ^ (9 : ℕ))) h3L_pos.le
  have h3M_le : (3 : ℝ) ^ M ≤ (3 : ℝ) ^ (m2 * M) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left M h2.1)
  have htay := (pow_ten_div_factorial_le_three_pow_gp M).trans_lt (h3M_le.trans_lt h3m2M_lt)
  have hfac_pos : (0 : ℝ) < (Nat.factorial 10 : ℝ) := by positivity
  have hmul_fac : (M : ℝ) ^ (10 : ℕ) <
      (Nat.factorial 10 : ℝ) * (c : ℝ) * (G : ℝ) * C₉ * Ks ^ (9 : ℕ) * (M : ℝ) ^ (9 : ℕ) := by
    have h := (div_lt_iff₀ hfac_pos).mp htay
    rw [mul_pow] at h; linarith
  have hM_lt_r : (M : ℝ) < (Nat.factorial 10 : ℝ) * (c : ℝ) * (G : ℝ) * C₉ * Ks ^ (9 : ℕ) := by
    have hM9_pos : (0 : ℝ) < (M : ℝ) ^ (9 : ℕ) := by exact_mod_cast (pow_pos (by omega : 0 < M) 9)
    rw [show (M : ℝ) ^ (10 : ℕ) = (M : ℝ) * (M : ℝ) ^ (9 : ℕ) by rw [pow_succ']] at hmul_fac
    exact lt_of_mul_lt_mul_right hmul_fac hM9_pos.le
  have hM_lt : M < M₀ := by
    have hceil : (M : ℝ) < (M₀ : ℝ) := by
      dsimp only [M₀]; push_cast
      linarith [Nat.le_ceil ((Nat.factorial 10 : ℝ) * (c : ℝ) * (G : ℝ) * C₉ * Ks ^ (9 : ℕ))]
    exact_mod_cast hceil
  have hL_lt : L < L₀ := by
    have hL_r : (L : ℝ) < (L₀ : ℝ) := by
      have : K12 * (M : ℝ) ≤ K12 * (M₀ : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hM_lt.le) hK12_pos.le
      dsimp only [L₀]; push_cast
      linarith [Nat.le_ceil (K12 * (M₀ : ℝ))]
    exact_mod_cast hL_r
  have hx0_hi : x0 ≤ X₀ := by
    have hED : (1 : ℤ) ≤ E1 * D2 :=
      Int.mul_le_mul (Int.add_one_le_of_lt hE1_pos) (Int.add_one_le_of_lt hD2_pos) zero_le_one hE1_pos.le
    have h1x : x0 ≤ E1 * D2 * x0 := le_mul_of_one_le_left (by omega) hED
    have h3m : (3 : ℤ) ^ (m1 * L + m2 * M) ≤ (3 : ℤ) ^ (m1 * L₀ + m2 * M₀) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add (Nat.mul_le_mul_left m1 hL_lt.le) (Nat.mul_le_mul_left m2 hM_lt.le))
    have hmulG : G * (3 : ℤ) ^ (m1 * L + m2 * M) ≤ G * (3 : ℤ) ^ (m1 * L₀ + m2 * M₀) :=
      mul_le_mul_of_nonneg_left h3m hG_pos.le
    have hmulc : c * (G * (3 : ℤ) ^ (m1 * L + m2 * M) + E1 * C2) ≤
        c * (G * (3 : ℤ) ^ (m1 * L₀ + m2 * M₀) + E1 * C2) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hmulG _) (by omega)
    exact h1x.trans (hEx0_le.trans hmulc)
  simp only [fullBox, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
    Finset.mem_Icc]
  exact ⟨L, ⟨hL, hL_lt⟩, M, ⟨hM, hM_lt⟩, x0, ⟨hx0, hx0_hi⟩, rfl⟩

end

end CollatzAnalytic.GeneralPeriodicBlockCentreBase

/- APAF Bioinformatics | GeneralPeriodicBlockCentreBase.lean | Approved | 2026-12-24 -/
