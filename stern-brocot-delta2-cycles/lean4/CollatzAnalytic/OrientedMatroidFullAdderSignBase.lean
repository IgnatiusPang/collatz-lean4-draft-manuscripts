/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CollatzAnalytic.BitAdderPolytopeFormalModelBase

/-!
# Oriented-Matroid Sign Calculus, `K2` Full-Adder Collapse, & `K4` Reorientation (`#619` Base)

Foundational module for the Round 8 / `DE-0312` Side-B impossibility barrier (`0` extra axioms,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides):

1. Realisable sign calculus `realSign : ℝ → ℤ`, oriented-matroid orthogonality `SignOrthogonal`,
   and realisable orthogonality `∑ i ∈ S, x i * y i = 0 → SignOrthogonal S (realSign ∘ x) (realSign ∘ y)`.
2. `K2` full-adder pure-sign abstraction collapse: all `8/8` valid binary triples satisfy both
   `FullAdderHull` and `FullAdderSignAbstraction`, whereas invalid tuples `(1, 1, 1, 0, 1)` and
   `(1, 1, 0, 1, 1)` satisfy `FullAdderSignAbstraction` (and all 6 majority facets) yet violate
   `FullAdderHull`.
3. `K4a` universal element-set reorientation (`~q`) invariance for sign vectors, orthogonality,
   and 3-term Grassmann-Plücker chirotope syzygies, plus realisable determinant-sign agreement.
4. `K4b` local Config `1A` carry-mux-ballot hyperplane normal identity for every `c ≡ 1 (mod 8)`
   and `5x + 1` (contrasting `3x - 1`).

Honest scope: foundational base for Side-B barrier `#619` (`collatz_conjecture_closed = False`).
Does **not** close the Collatz conjecture.
-/

namespace CollatzAnalytic.OrientedMatroidFullAdderSignBase

noncomputable section

open scoped BigOperators Classical Matrix
open CollatzAnalytic.BitAdderPolytopeFormalModelBase

/-! ## 1. Sign Calculus & Realisable Oriented-Matroid Orthogonality -/

/-- Standard sign map `ℝ → {-1, 0, +1}`. -/
def realSign (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

lemma realSign_mem (x : ℝ) : realSign x = -1 ∨ realSign x = 0 ∨ realSign x = 1 := by
  unfold realSign; split_ifs <;> simp

lemma realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  unfold realSign
  by_cases h1 : 0 < x
  · have h2 : ¬ 0 < -x := by linarith
    have h3 : -x < 0 := by linarith
    simp [h1, h2, h3]
  · by_cases h2 : x < 0
    · have h3 : 0 < -x := by linarith
      simp [h1, h2, h3]
    · have hx0 : x = 0 := by linarith
      simp [hx0]

lemma realSign_pos_iff (x : ℝ) : realSign x = 1 ↔ 0 < x := by
  unfold realSign; split_ifs with h1 h2 <;> simp [h1]

lemma realSign_neg_iff (x : ℝ) : realSign x = -1 ↔ x < 0 := by
  unfold realSign; split_ifs with h1 h2
  · simp; linarith
  · simp [h2]
  · simp [h2]

lemma realSign_zero_iff (x : ℝ) : realSign x = 0 ↔ x = 0 := by
  unfold realSign; split_ifs with h1 h2 <;> simp <;> linarith

lemma realSign_nonneg_iff (x : ℝ) : 0 ≤ realSign x ↔ 0 ≤ x := by
  unfold realSign; split_ifs with h1 h2 <;> simp <;> linarith

lemma realSign_mul (x y : ℝ) : realSign (x * y) = realSign x * realSign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hxy : 0 < x * y := mul_pos_of_neg_of_neg hx hy
    rw [(realSign_neg_iff x).mpr hx, (realSign_neg_iff y).mpr hy, (realSign_pos_iff _).mpr hxy]; norm_num
  · simp [(realSign_zero_iff 0).mpr rfl]
  · have hxy : x * y < 0 := mul_neg_of_neg_of_pos hx hy
    rw [(realSign_neg_iff x).mpr hx, (realSign_pos_iff y).mpr hy, (realSign_neg_iff _).mpr hxy]; norm_num
  · simp [(realSign_zero_iff 0).mpr rfl]
  · simp [(realSign_zero_iff 0).mpr rfl]
  · simp [(realSign_zero_iff 0).mpr rfl]
  · have hxy : x * y < 0 := mul_neg_of_pos_of_neg hx hy
    rw [(realSign_pos_iff x).mpr hx, (realSign_neg_iff y).mpr hy, (realSign_neg_iff _).mpr hxy]; norm_num
  · simp [(realSign_zero_iff 0).mpr rfl]
  · have hxy : 0 < x * y := mul_pos hx hy
    rw [(realSign_pos_iff x).mpr hx, (realSign_pos_iff y).mpr hy, (realSign_pos_iff _).mpr hxy]; norm_num

/-- Oriented-matroid sign orthogonality `X ⊥ Y` on a finite support index set `S`. -/
def SignOrthogonal {ι : Type*} (S : Finset ι) (X Y : ι → ℤ) : Prop :=
  (∀ i ∈ S, X i * Y i = 0) ∨
    ((∃ i ∈ S, 0 < X i * Y i) ∧ (∃ j ∈ S, X j * Y j < 0))

/-- Realisable orthogonality: orthogonal real vectors have orthogonal sign vectors. -/
theorem realisable_sign_orthogonal {ι : Type*} (S : Finset ι) (x y : ι → ℝ)
    (h : ∑ i ∈ S, x i * y i = 0) :
    SignOrthogonal S (fun i => realSign (x i)) (fun i => realSign (y i)) := by
  by_cases hall : ∀ i ∈ S, x i * y i = 0
  · left; intro i hi
    rw [← realSign_mul, hall i hi, (realSign_zero_iff 0).mpr rfl]
  · right
    push Not at hall
    rcases hall with ⟨i₀, hi₀, hne⟩
    refine ⟨?_, ?_⟩
    · by_contra hnopos
      push Not at hnopos
      have hle : ∀ i ∈ S, x i * y i ≤ 0 := fun i hi => by
        by_contra hgt; push Not at hgt
        have := hnopos i hi
        rw [← realSign_mul, (realSign_pos_iff _).mpr hgt] at this; omega
      have hlt : x i₀ * y i₀ < 0 := lt_of_le_of_ne (hle i₀ hi₀) hne
      have hsum_neg : ∑ i ∈ S, x i * y i < 0 := by
        rw [← Finset.sum_erase_add S (fun i => x i * y i) hi₀]
        have h1 : ∑ i ∈ S.erase i₀, x i * y i ≤ 0 :=
          Finset.sum_nonpos fun i hi => hle i (Finset.mem_of_mem_erase hi)
        linarith
      linarith
    · by_contra hnoneg
      push Not at hnoneg
      have hge : ∀ i ∈ S, 0 ≤ x i * y i := fun i hi => by
        by_contra hlt; push Not at hlt
        have := hnoneg i hi
        rw [← realSign_mul, (realSign_neg_iff _).mpr hlt] at this; omega
      have hgt : 0 < x i₀ * y i₀ := lt_of_le_of_ne (hge i₀ hi₀) hne.symm
      have hsum_pos : 0 < ∑ i ∈ S, x i * y i :=
        Finset.sum_pos' hge ⟨i₀, hi₀, hgt⟩
      linarith

/-- Two nonnegative sign vectors with a strictly positive overlap cannot be orthogonal. -/
theorem not_signOrthogonal_of_nonneg_and_pos_overlap {ι : Type*} {S : Finset ι}
    {X Y : ι → ℤ} {i₀ : ι} (hi₀ : i₀ ∈ S)
    (hX : ∀ i ∈ S, 0 ≤ X i) (hY : ∀ i ∈ S, 0 ≤ Y i)
    (hXi₀ : 0 < X i₀) (hYi₀ : 0 < Y i₀) :
    ¬ SignOrthogonal S X Y := by
  rintro (hall | ⟨_, ⟨j, hj, hneg⟩⟩)
  · have := hall i₀ hi₀; nlinarith
  · have := mul_nonneg (hX j hj) (hY j hj); linarith

/-! ## 2. `K2` Full-Adder Pure-Sign Abstraction Collapse -/

/-- Pure sign vector of the full-adder row `a + b + k - s - 2 * kp = 0`. -/
def fullAdderRowSign : Fin 5 → ℤ := ![1, 1, 1, -1, -1]

/-- Pure-sign relaxation of `FullAdderHull` replacing `a + b + k = s + 2 * kp` with
oriented-matroid sign orthogonality against `![1, 1, 1, -1, -1]`. -/
def FullAdderSignAbstraction (a b k s kp : ℝ) : Prop :=
  (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ kp ∧ kp ≤ 1) ∧
  SignOrthogonal Finset.univ fullAdderRowSign (fun i => realSign (![a, b, k, s, kp] i)) ∧
  kp ≤ a + b ∧ kp ≤ a + k ∧ kp ≤ b + k ∧
  a + b - 1 ≤ kp ∧ a + k - 1 ≤ kp ∧ b + k - 1 ≤ kp

/-- Every point in `FullAdderHull` satisfies `FullAdderSignAbstraction`. -/
theorem fullAdderHull_implies_signAbstraction {a b k s kp : ℝ}
    (h : FullAdderHull a b k s kp) : FullAdderSignAbstraction a b k s kp := by
  rcases h with ⟨hs, hkp, heq, h1, h2, h3, h4, h5, h6⟩
  refine ⟨hs, hkp, ?_, h1, h2, h3, h4, h5, h6⟩
  have hsum : ∑ i : Fin 5, (![1, 1, 1, -1, (-2 : ℝ)] i) * (![a, b, k, s, kp] i) = 0 := by
    simp [Fin.sum_univ_five]; linarith
  have horth := realisable_sign_orthogonal Finset.univ ![1, 1, 1, -1, (-2 : ℝ)] ![a, b, k, s, kp] hsum
  have hsgn : (fun i : Fin 5 => realSign (![1, 1, 1, -1, (-2 : ℝ)] i)) = fullAdderRowSign := by
    ext i; fin_cases i <;> norm_num [realSign, fullAdderRowSign]
  rwa [hsgn] at horth

/-- All `8/8` valid binary triples satisfy both `FullAdderHull` and `FullAdderSignAbstraction`. -/
theorem fullAdder_valid_binary_eight :
    ∀ a b k : ℕ, a ≤ 1 → b ≤ 1 → k ≤ 1 →
      FullAdderHull (a : ℝ) (b : ℝ) (k : ℝ)
        (((a + b + k) % 2 : ℕ) : ℝ) (((a + b + k) / 2 : ℕ) : ℝ) ∧
      FullAdderSignAbstraction (a : ℝ) (b : ℝ) (k : ℝ)
        (((a + b + k) % 2 : ℕ) : ℝ) (((a + b + k) / 2 : ℕ) : ℝ) := fun _ _ _ ha hb hk =>
  let h := fullAdderHull_of_binary ha hb hk
  ⟨h, fullAdderHull_implies_signAbstraction h⟩

/-- **`K2` Pure-Sign Full-Adder Collapse (`DE-0312`):** Exact invalid binary tuples
`(1, 1, 1, 0, 1)` and `(1, 1, 0, 1, 1)` pass `FullAdderSignAbstraction` (including all six
majority facets) yet violate `FullAdderHull`. -/
theorem fullAdderSignAbstraction_leaks_invalid_binary :
    (FullAdderSignAbstraction 1 1 1 0 1 ∧ ¬ FullAdderHull 1 1 1 0 1) ∧
    (FullAdderSignAbstraction 1 1 0 1 1 ∧ ¬ FullAdderHull 1 1 0 1 1) := by
  refine ⟨⟨⟨by norm_num, by norm_num, ?_, by norm_num⟩, fun h => by linarith [h.2.2.1]⟩,
    ⟨⟨by norm_num, by norm_num, ?_, by norm_num⟩, fun h => by linarith [h.2.2.1]⟩⟩
  · right
    exact ⟨⟨0, Finset.mem_univ _, by norm_num [fullAdderRowSign, realSign]⟩,
      ⟨4, Finset.mem_univ _, by norm_num [fullAdderRowSign, realSign]⟩⟩
  · right
    exact ⟨⟨0, Finset.mem_univ _, by norm_num [fullAdderRowSign, realSign]⟩,
      ⟨3, Finset.mem_univ _, by norm_num [fullAdderRowSign, realSign]⟩⟩

/-! ## 3. `K4a` Universal Reorientation (`~q`) Invariance -/

/-- Reorientation of a sign vector flipping all coordinates in `A`. -/
def reorientVec {ι : Type*} [DecidableEq ι] (A : Finset ι) (X : ι → ℤ) (i : ι) : ℤ :=
  if i ∈ A then -X i else X i

lemma reorientVec_involutive {ι : Type*} [DecidableEq ι] (A : Finset ι) (X : ι → ℤ) :
    reorientVec A (reorientVec A X) = X := by
  ext i; unfold reorientVec; split_ifs <;> ring

lemma reorientVec_preserves_support {ι : Type*} [DecidableEq ι] (A : Finset ι) (X : ι → ℤ) (i : ι) :
    reorientVec A X i ≠ 0 ↔ X i ≠ 0 := by
  unfold reorientVec; split_ifs <;> simp

lemma reorientVec_mul {ι : Type*} [DecidableEq ι] (A : Finset ι) (X Y : ι → ℤ) (i : ι) :
    reorientVec A X i * reorientVec A Y i = X i * Y i := by
  unfold reorientVec; split_ifs <;> ring

/-- Reorientation preserves oriented-matroid sign orthogonality identically. -/
theorem reorientVec_preserves_orthogonal {ι : Type*} [DecidableEq ι] (A S : Finset ι) (X Y : ι → ℤ) :
    SignOrthogonal S (reorientVec A X) (reorientVec A Y) ↔ SignOrthogonal S X Y := by
  simp only [SignOrthogonal, reorientVec_mul]

/-- 3-term Grassmann-Plücker sign axiom `{0,0,0}` or contains both `+1` and `-1`. -/
def GPAxiom (s₁ s₂ s₃ : ℤ) : Prop :=
  (s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0) ∨
    ((s₁ = 1 ∨ s₂ = 1 ∨ s₃ = 1) ∧ (s₁ = -1 ∨ s₂ = -1 ∨ s₃ = -1))

lemma gpAxiom_neg_iff (s₁ s₂ s₃ : ℤ) : GPAxiom (-s₁) (-s₂) (-s₃) ↔ GPAxiom s₁ s₂ s₃ := by
  unfold GPAxiom
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨hp, hn⟩)
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rcases hn with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      · rcases hp with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
  · rintro (⟨h1, h2, h3⟩ | ⟨hp, hn⟩)
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rcases hn with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      · rcases hp with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))

/-- Append two indices `x, y` to a rank-`r` prefix `τ`. -/
def appendTwo {n r : ℕ} (τ : Fin r → Fin n) (x y : Fin n) : Fin (r + 2) → Fin n :=
  Fin.snoc (Fin.snoc τ x) y

/-- Exhaustive 3-term Grassmann-Plücker axiom on a chirotope `χ : (Fin (r+2) → Fin n) → ℤ`. -/
def ThreeTermGP {n r : ℕ} (χ : (Fin (r + 2) → Fin n) → ℤ) : Prop :=
  ∀ (τ : Fin r → Fin n) (a b c d : Fin n),
    GPAxiom
      (χ (appendTwo τ a b) * χ (appendTwo τ c d))
      (-(χ (appendTwo τ a c) * χ (appendTwo τ b d)))
      (χ (appendTwo τ a d) * χ (appendTwo τ b c))

/-- Chirotope reorientation multiplying `χ(B)` by `(-1) ^ |{j | B j ∈ A}|`. -/
def reorientChiro {n m : ℕ} (A : Finset (Fin n)) (χ : (Fin m → Fin n) → ℤ)
    (B : Fin m → Fin n) : ℤ :=
  (-1 : ℤ) ^ ((Finset.univ.filter fun j : Fin m => B j ∈ A).card) * χ B

lemma reorientChiro_involutive {n m : ℕ} (A : Finset (Fin n)) (χ : (Fin m → Fin n) → ℤ) :
    reorientChiro A (reorientChiro A χ) = χ := by
  ext B; unfold reorientChiro
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

private lemma card_appendTwo {n r : ℕ} (A : Finset (Fin n)) (τ : Fin r → Fin n) (x y : Fin n) :
    (Finset.univ.filter fun j : Fin (r + 2) => appendTwo τ x y j ∈ A).card =
      (Finset.univ.filter fun j : Fin r => τ j ∈ A).card +
      (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0) := by
  have hsum : ∀ (k : ℕ) (f : Fin k → Fin n),
      (Finset.univ.filter fun j : Fin k => f j ∈ A).card =
        ∑ j : Fin k, (if f j ∈ A then (1 : ℕ) else 0) := fun k f => by
    rw [Finset.sum_boole]; norm_cast
  rw [hsum, hsum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [appendTwo, Fin.snoc_last, Fin.snoc_castSucc]

private lemma reorientChiro_gp_factor {n r : ℕ} (A : Finset (Fin n)) (χ : (Fin (r + 2) → Fin n) → ℤ)
    (τ : Fin r → Fin n) (a b c d : Fin n) :
    let σ : ℤ := (-1 : ℤ) ^ ((if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0) +
      (if c ∈ A then 1 else 0) + (if d ∈ A then 1 else 0))
    reorientChiro A χ (appendTwo τ a b) * reorientChiro A χ (appendTwo τ c d) =
      σ * (χ (appendTwo τ a b) * χ (appendTwo τ c d)) ∧
    -(reorientChiro A χ (appendTwo τ a c) * reorientChiro A χ (appendTwo τ b d)) =
      σ * (-(χ (appendTwo τ a c) * χ (appendTwo τ b d))) ∧
    reorientChiro A χ (appendTwo τ a d) * reorientChiro A χ (appendTwo τ b c) =
      σ * (χ (appendTwo τ a d) * χ (appendTwo τ b c)) := by
  have hpair : ∀ x y z w : Fin n,
      reorientChiro A χ (appendTwo τ x y) * reorientChiro A χ (appendTwo τ z w) =
        (-1 : ℤ) ^ ((if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0) +
          (if z ∈ A then 1 else 0) + (if w ∈ A then 1 else 0)) *
          (χ (appendTwo τ x y) * χ (appendTwo τ z w)) := fun x y z w => by
    unfold reorientChiro
    rw [card_appendTwo, card_appendTwo]
    set kτ := (Finset.univ.filter fun j : Fin r => τ j ∈ A).card
    have hkill : (-1 : ℤ) ^ (kτ + kτ) = 1 := by rw [← two_mul, pow_mul]; norm_num
    set e₁ : ℕ := (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0)
    set e₂ : ℕ := (if z ∈ A then 1 else 0) + (if w ∈ A then 1 else 0)
    have hpow : (-1 : ℤ) ^ (kτ + (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0)) *
        (-1 : ℤ) ^ (kτ + (if z ∈ A then 1 else 0) + (if w ∈ A then 1 else 0)) =
        (-1 : ℤ) ^ (e₁ + e₂) := by
      rw [← pow_add]
      have hexp : kτ + (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0) +
          (kτ + (if z ∈ A then 1 else 0) + (if w ∈ A then 1 else 0)) = (kτ + kτ) + (e₁ + e₂) := by
        dsimp only [e₁, e₂]; omega
      rw [hexp, pow_add, hkill, one_mul]
    calc ((-1 : ℤ) ^ (kτ + (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0)) * χ (appendTwo τ x y)) *
          ((-1 : ℤ) ^ (kτ + (if z ∈ A then 1 else 0) + (if w ∈ A then 1 else 0)) * χ (appendTwo τ z w))
        = ((-1 : ℤ) ^ (kτ + (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0)) *
            (-1 : ℤ) ^ (kτ + (if z ∈ A then 1 else 0) + (if w ∈ A then 1 else 0))) *
          (χ (appendTwo τ x y) * χ (appendTwo τ z w)) := by ring
      _ = (-1 : ℤ) ^ (e₁ + e₂) * (χ (appendTwo τ x y) * χ (appendTwo τ z w)) := by rw [hpow]
      _ = _ := by dsimp only [e₁, e₂]; ring_nf
  dsimp only
  refine ⟨hpair a b c d, ?_, ?_⟩
  · have h := hpair a c b d
    have heq : (if a ∈ A then 1 else 0) + (if c ∈ A then 1 else 0) +
        (if b ∈ A then 1 else 0) + (if d ∈ A then 1 else 0) =
        (if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0) +
        (if c ∈ A then 1 else 0) + (if d ∈ A then 1 else 0) := by omega
    rw [heq] at h; rw [h]; ring
  · have h := hpair a d b c
    have heq : (if a ∈ A then 1 else 0) + (if d ∈ A then 1 else 0) +
        (if b ∈ A then 1 else 0) + (if c ∈ A then 1 else 0) =
        (if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0) +
        (if c ∈ A then 1 else 0) + (if d ∈ A then 1 else 0) := by omega
    rw [heq] at h; exact h

/-- **Universal `K4a` Chirotope Reorientation Invariance:** Flipping any subset `A` of elements
preserves the 3-term Grassmann-Plücker axiom identically. -/
theorem reorientChiro_preserves_threeTermGP {n r : ℕ} (A : Finset (Fin n))
    (χ : (Fin (r + 2) → Fin n) → ℤ) :
    ThreeTermGP (reorientChiro A χ) ↔ ThreeTermGP χ := by
  have hfwd : ∀ (ψ : (Fin (r + 2) → Fin n) → ℤ), ThreeTermGP ψ → ThreeTermGP (reorientChiro A ψ) := by
    intro ψ hψ τ a b c d
    have hf := reorientChiro_gp_factor A ψ τ a b c d
    dsimp only at hf
    rw [hf.1, hf.2.1, hf.2.2]
    set k : ℕ := (if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0) +
      (if c ∈ A then 1 else 0) + (if d ∈ A then 1 else 0)
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hs : (-1 : ℤ) ^ k = 1 := by rw [ht, ← two_mul, pow_mul]; norm_num
      simp only [hs, one_mul]; exact hψ τ a b c d
    · have hs : (-1 : ℤ) ^ k = -1 := by rw [ht, pow_succ, pow_mul]; norm_num
      simp only [hs, neg_one_mul]
      exact (gpAxiom_neg_iff _ _ _).mpr (hψ τ a b c d)
  exact ⟨fun h => by simpa [reorientChiro_involutive] using hfwd _ h, hfwd χ⟩

/-- Column-negated matrix for realisable chirotope reorientation. -/
def colNeg {n m : ℕ} (A : Finset (Fin n)) (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => if j ∈ A then -M i j else M i j

/-- Determinant-sign chirotope of a real matrix `M`. -/
def detSignChiro {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → Fin n) : ℤ :=
  realSign (Matrix.det (M.submatrix id B))

/-- Realisable agreement: negating columns in `A` equals `reorientChiro A` on `detSignChiro`. -/
theorem detSignChiro_colNeg {n m : ℕ} (A : Finset (Fin n)) (M : Matrix (Fin m) (Fin n) ℝ) :
    detSignChiro (colNeg A M) = reorientChiro A (detSignChiro M) := by
  ext B
  unfold detSignChiro reorientChiro
  have hsub : (colNeg A M).submatrix id B =
      Matrix.of fun i j => (if B j ∈ A then (-1 : ℝ) else 1) * (M.submatrix id B) i j := by
    ext i j
    change (if B j ∈ A then -M i (B j) else M i (B j)) = (if B j ∈ A then (-1 : ℝ) else 1) * M i (B j)
    split_ifs <;> ring
  have hdet_mul : Matrix.det (Matrix.of fun i j => (if B j ∈ A then (-1 : ℝ) else 1) * (M.submatrix id B) i j) =
      (∏ j : Fin m, (if B j ∈ A then (-1 : ℝ) else 1)) * (M.submatrix id B).det := by
    rw [← Matrix.det_transpose, ← Matrix.det_transpose (M.submatrix id B)]
    simpa [Matrix.transpose_apply] using
      Matrix.det_mul_column (fun j : Fin m => if B j ∈ A then (-1 : ℝ) else 1) (M.submatrix id B).transpose
  rw [hsub, hdet_mul, realSign_mul]
  have hprod : ∏ j : Fin m, (if B j ∈ A then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ (Finset.univ.filter fun j : Fin m => B j ∈ A).card := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [hprod]
  have hsign : ∀ k : ℕ, realSign ((-1 : ℝ) ^ k) = (-1 : ℤ) ^ k := fun k => by
    induction k with
    | zero => norm_num [realSign]
    | succ r ih => rw [pow_succ, pow_succ, realSign_mul, ih]; norm_num [realSign]
  rw [hsign]

/-! ## 4. `K4b` Local Config `1A` Hyperplane Identity (`c ≡ 1 (mod 8)` & `5x + 1`) -/

/-- Carry-in bit matching `oriented_matroid_ops.build_compact_carry_ballot_arrangement`. -/
def localCIn (a c : ℤ) : ℤ := if a = 5 then 1 else ((c + 1) / 2) % 2

/-- High-carry bit matching `oriented_matroid_ops.build_compact_carry_ballot_arrangement`. -/
def localDHiBit (a c : ℤ) : ℤ := if a = 5 then 0 else (((c + 1) / 2) / 2) % 2

/-- Exact 11-element rank-5 Config `1A` local carry-mux-ballot hyperplane arrangement. -/
def config1ACol (a c : ℤ) (dyadicShell : Bool) (mMinParity : ℤ) : Fin 11 → Fin 5 → ℤ :=
  let cIn := localCIn a c
  let dHi := localDHiBit a c
  let sh : ℤ := if dyadicShell then 1 else 0
  let sgn : ℤ := if dyadicShell then -1 else 1
  ![![1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![1, -1, 0, 0, 0],
    ![0, 0, 1, 0, 0],
    ![1, 0, -1, 0, 0],
    ![cIn, -1, 0, 1, 0],
    ![1 - cIn, 1, 0, -1, 0],
    ![dHi, 1, 1, -1, -1],
    ![1, -1, -1, 0, 1],
    ![1 - sh, 0, sgn, 0, 1],
    ![1, 0, 0, 1, 1 - mMinParity]]

/-- **`K4b` Local Hyperplane Identity (`DE-0312`):** Every `3x + c` with `c ≡ 1 (mod 8)`
(including `3x + 1`, `3x + 9`, `3x + 17`) and `5x + 1` share identical Config `1A` normals,
contrasting `3x - 1` (`c_in = 0 ≠ 1`). -/
theorem config1A_identical_mod8_and_5x1 (c : ℤ) (hc : c % 8 = 1)
    (dyadicShell : Bool) (mMinParity : ℤ) :
    config1ACol 3 c dyadicShell mMinParity = config1ACol 3 1 dyadicShell mMinParity ∧
    config1ACol 5 1 dyadicShell mMinParity = config1ACol 3 1 dyadicShell mMinParity ∧
    localCIn 3 (-1) ≠ localCIn 3 1 := by
  have hcin : localCIn 3 c = 1 := by unfold localCIn; norm_num; omega
  have hdhi : localDHiBit 3 c = 0 := by unfold localDHiBit; norm_num; omega
  have hcin1 : localCIn 3 1 = 1 := by norm_num [localCIn]
  have hdhi1 : localDHiBit 3 1 = 0 := by norm_num [localDHiBit]
  have hcin5 : localCIn 5 1 = 1 := by norm_num [localCIn]
  have hdhi5 : localDHiBit 5 1 = 0 := by norm_num [localDHiBit]
  refine ⟨?_, ?_, by norm_num [localCIn]⟩
  · unfold config1ACol; simp [hcin, hdhi, hcin1, hdhi1]
  · unfold config1ACol; simp [hcin5, hdhi5, hcin1, hdhi1]

end

end CollatzAnalytic.OrientedMatroidFullAdderSignBase

/- APAF Bioinformatics | OrientedMatroidFullAdderSignBase.lean | Approved | 2026-12-22 -/
