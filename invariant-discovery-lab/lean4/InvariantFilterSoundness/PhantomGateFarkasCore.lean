/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# `F8` Convex `[0, 1]`-LP Phantom Barrier & Farkas/Positivstellensatz Soundness (`PhantomGateFarkasCore`)

Core rational box-LP convexity, Boolean-defect characterisation, explicit `[1, 2, 2]` `F8` phantom
witness, and exact rational Farkas / `{0, 1}`-Positivstellensatz / `LDL^T` dual soundness.
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial

/-- Convexity helper for `[0, 1]`-bounded rational polynomials. -/
def isBoxNewmanPolyQ (P : Polynomial ℚ) : Prop :=
  ∀ i : ℕ, 0 ≤ P.coeff i ∧ P.coeff i ≤ 1

private lemma boolean_defect_rat_neg_iff (c : ℚ) :
    c ^ 2 - c < 0 ↔ 0 < c ∧ c < 1 := by
  have hid : c ^ 2 - c = c * (c - 1) := by ring
  rw [hid]
  constructor
  · intro h
    by_cases hc : 0 < c
    · refine ⟨hc, ?_⟩
      by_contra hge
      have h1 : 0 ≤ c - 1 := by linarith
      linarith [mul_nonneg hc.le h1]
    · have hle : c ≤ 0 := by linarith
      have h1le : c - 1 < 0 := by linarith
      linarith [mul_nonneg_of_nonpos_of_nonpos hle h1le.le]
  · rintro ⟨hc0, hc1⟩
    nlinarith

/-- **Theorem 14 (`F8` Convex `[0, 1]`-LP Phantom Barrier, Side B Impossibility Result):**
1. Universal convexity: for every `m` and halving word `k : ℕ → ℕ`, any convex combination of
   two solutions `(F₁, R₁)` and `(F₂, R₂)` to the rational Frey-carry cycle equations in
   `[0, 1][X]` (`0 ≤ coeff ≤ 1`, `coeff 0 = 1`) again solves all cycle equations in `[0, 1][X]`,
   and strictly fractional entries suffer strictly negative Boolean defect `c^2 - c < 0 ↔ 0 < c < 1`.
2. Closed-form `F8` phantom on `[1, 2, 2]` (`S = 5, m = 3, F₀(2) = 23/5`): constructs explicit
   rational polynomials `F₀, F₁, F₂, R₀, R₁, R₂ ∈ ℚ[X]` satisfying `F_t(0) = 1`, `0 ≤ coeff ≤ 1`,
   all 3 exact Frey-carry cycle identities in `ℚ[X]`, and strict negative Boolean defect
   `c^2 - c = -1359/25600 < 0`, while no natural number cycle solves `5 * x₀ = 23`. -/
theorem f8_convex_newman_lp_phantom_barrier :
    (∀ (m : ℕ) (k : ℕ → ℕ) (F1 F2 R1 R2 : ℕ → Polynomial ℚ) (lam : ℚ),
      0 ≤ lam → lam ≤ 1 →
      (∀ t < m, (F1 t).coeff 0 = 1 ∧ (F2 t).coeff 0 = 1) →
      (∀ t < m, isBoxNewmanPolyQ (F1 t) ∧ isBoxNewmanPolyQ (F2 t) ∧
        isBoxNewmanPolyQ (R1 t) ∧ isBoxNewmanPolyQ (R2 t)) →
      (∀ t < m,
        (Polynomial.X + 1) * F1 t + 1 - Polynomial.X ^ k t * F1 ((t + 1) % m) =
          (2 - Polynomial.X) * (∑ j ∈ Finset.range (k t), Polynomial.X ^ j +
            Polynomial.X ^ k t * R1 t)) →
      (∀ t < m,
        (Polynomial.X + 1) * F2 t + 1 - Polynomial.X ^ k t * F2 ((t + 1) % m) =
          (2 - Polynomial.X) * (∑ j ∈ Finset.range (k t), Polynomial.X ^ j +
            Polynomial.X ^ k t * R2 t)) →
      let F := fun t => Polynomial.C lam * F1 t + Polynomial.C (1 - lam) * F2 t
      let R := fun t => Polynomial.C lam * R1 t + Polynomial.C (1 - lam) * R2 t
      (∀ t < m, (F t).coeff 0 = 1 ∧ isBoxNewmanPolyQ (F t) ∧ isBoxNewmanPolyQ (R t)) ∧
      (∀ t < m,
        (Polynomial.X + 1) * F t + 1 - Polynomial.X ^ k t * F ((t + 1) % m) =
          (2 - Polynomial.X) * (∑ j ∈ Finset.range (k t), Polynomial.X ^ j +
            Polynomial.X ^ k t * R t))) ∧
    (∀ c : ℚ, c ^ 2 - c < 0 ↔ 0 < c ∧ c < 1) ∧
    (∃ F₀ F₁ F₂ R₀ R₁ R₂ : Polynomial ℚ,
      F₀.coeff 0 = 1 ∧ F₁.coeff 0 = 1 ∧ F₂.coeff 0 = 1 ∧
      isBoxNewmanPolyQ F₀ ∧ isBoxNewmanPolyQ F₁ ∧ isBoxNewmanPolyQ F₂ ∧
      isBoxNewmanPolyQ R₀ ∧ isBoxNewmanPolyQ R₁ ∧ isBoxNewmanPolyQ R₂ ∧
      F₀.eval 2 = 23 / 5 ∧ F₁.eval 2 = 37 / 5 ∧ F₂.eval 2 = 29 / 5 ∧
      (Polynomial.X + 1) * F₀ + 1 - Polynomial.X ^ 1 * F₁ =
        (2 - Polynomial.X) * (1 + Polynomial.X ^ 1 * R₀) ∧
      (Polynomial.X + 1) * F₁ + 1 - Polynomial.X ^ 2 * F₂ =
        (2 - Polynomial.X) * ((1 + Polynomial.X) + Polynomial.X ^ 2 * R₁) ∧
      (Polynomial.X + 1) * F₂ + 1 - Polynomial.X ^ 2 * F₀ =
        (2 - Polynomial.X) * ((1 + Polynomial.X) + Polynomial.X ^ 2 * R₂) ∧
      (F₀.coeff 6) ^ 2 - F₀.coeff 6 < 0 ∧
      ¬ ∃ x₀ : ℕ, 2 ^ 5 * x₀ = 3 ^ 3 * x₀ + 23) := by
  refine ⟨?_, boolean_defect_rat_neg_iff, ?_⟩
  · intro m k F1 F2 R1 R2 lam hlam0 hlam1 hc0 hbox hstep1 hstep2 F R
    have hconv_box : ∀ P1 P2 : Polynomial ℚ, isBoxNewmanPolyQ P1 → isBoxNewmanPolyQ P2 →
        isBoxNewmanPolyQ (Polynomial.C lam * P1 + Polynomial.C (1 - lam) * P2) := by
      intro P1 P2 h1 h2 i
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
      rcases h1 i with ⟨ha0, ha1⟩
      rcases h2 i with ⟨hb0, hb1⟩
      constructor <;> nlinarith
    refine ⟨?_, ?_⟩
    · intro t ht
      refine ⟨?_, hconv_box _ _ (hbox t ht).1 (hbox t ht).2.1,
        hconv_box _ _ (hbox t ht).2.2.1 (hbox t ht).2.2.2⟩
      dsimp [F]
      simp only [Polynomial.coeff_C_mul, (hc0 t ht).1, (hc0 t ht).2]
      ring
    · intro t ht
      dsimp [F, R]
      have hs1 := hstep1 t ht
      have hs2 := hstep2 t ht
      calc (Polynomial.X + 1) * (Polynomial.C lam * F1 t + Polynomial.C (1 - lam) * F2 t) + 1 -
              Polynomial.X ^ k t *
                (Polynomial.C lam * F1 ((t + 1) % m) + Polynomial.C (1 - lam) * F2 ((t + 1) % m))
          = Polynomial.C lam *
              ((Polynomial.X + 1) * F1 t + 1 - Polynomial.X ^ k t * F1 ((t + 1) % m)) +
            Polynomial.C (1 - lam) *
              ((Polynomial.X + 1) * F2 t + 1 - Polynomial.X ^ k t * F2 ((t + 1) % m)) := by
            simp only [Polynomial.C_sub, Polynomial.C_1]
            ring
        _ = Polynomial.C lam * ((2 - Polynomial.X) *
              (∑ j ∈ Finset.range (k t), Polynomial.X ^ j + Polynomial.X ^ k t * R1 t)) +
            Polynomial.C (1 - lam) * ((2 - Polynomial.X) *
              (∑ j ∈ Finset.range (k t), Polynomial.X ^ j + Polynomial.X ^ k t * R2 t)) := by
            rw [hs1, hs2]
        _ = (2 - Polynomial.X) * (∑ j ∈ Finset.range (k t), Polynomial.X ^ j +
              Polynomial.X ^ k t * (Polynomial.C lam * R1 t + Polynomial.C (1 - lam) * R2 t)) := by
            simp only [Polynomial.C_sub, Polynomial.C_1]
            ring
  · let F₀ : Polynomial ℚ := 1 + Polynomial.C (9 / 160) * Polynomial.X ^ 6
    let F₁ : Polynomial ℚ := 1 + Polynomial.C (1 / 10) * Polynomial.X ^ 6
    let F₂ : Polynomial ℚ := 1 + Polynomial.C (3 / 40) * Polynomial.X ^ 6
    let R₀ : Polynomial ℚ :=
      Polynomial.C (1 / 2) + Polynomial.C (1 / 4) * Polynomial.X +
      Polynomial.C (1 / 8) * Polynomial.X ^ 2 + Polynomial.C (1 / 16) * Polynomial.X ^ 3 +
      Polynomial.C (1 / 32) * Polynomial.X ^ 4 + Polynomial.C (7 / 160) * Polynomial.X ^ 5
    let R₁ : Polynomial ℚ :=
      Polynomial.C (1 / 20) * Polynomial.X ^ 4 + Polynomial.C (3 / 40) * Polynomial.X ^ 5
    let R₂ : Polynomial ℚ :=
      Polynomial.C (3 / 80) * Polynomial.X ^ 4 + Polynomial.C (9 / 160) * Polynomial.X ^ 5
    refine ⟨F₀, F₁, F₂, R₀, R₁, R₂, ?_⟩
    have hc_monom : ∀ (a : ℚ) (d i : ℕ),
        (Polynomial.C a * Polynomial.X ^ d).coeff i = if i = d then a else 0 := by
      intro a d i
      rw [Polynomial.coeff_C_mul_X_pow]
    have hc_F : ∀ (a : ℚ), 0 ≤ a → a ≤ 1 →
        (1 + Polynomial.C a * Polynomial.X ^ 6).coeff 0 = 1 ∧
        isBoxNewmanPolyQ (1 + Polynomial.C a * Polynomial.X ^ 6) := by
      intro a ha0 ha1
      constructor
      · simp [hc_monom]
      · intro i
        rw [Polynomial.coeff_add, hc_monom, Polynomial.coeff_one]
        rcases eq_or_ne i 0 with rfl | h0
        · simp
        · by_cases h6 : i = 6 <;> simp [h0, h6]
          constructor <;> linarith
    have hc_R0 : isBoxNewmanPolyQ R₀ := by
      intro i
      dsimp [R₀]
      have hc_x : (Polynomial.C (1 / 4 : ℚ) * Polynomial.X).coeff i = if i = 1 then 1 / 4 else 0 := by
        simpa using hc_monom (1 / 4) 1 i
      simp only [Polynomial.coeff_C, hc_monom, hc_x]
      rcases eq_or_ne i 0 with rfl | h0
      · norm_num
      rcases eq_or_ne i 1 with rfl | h1
      · norm_num
      rcases eq_or_ne i 2 with rfl | h2
      · norm_num
      rcases eq_or_ne i 3 with rfl | h3
      · norm_num
      rcases eq_or_ne i 4 with rfl | h4
      · norm_num
      rcases eq_or_ne i 5 with rfl | h5
      · norm_num
      simp [h0, h1, h2, h3, h4, h5]
    have hc_R2terms : ∀ (a b : ℚ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        isBoxNewmanPolyQ (Polynomial.C a * Polynomial.X ^ 4 + Polynomial.C b * Polynomial.X ^ 5) := by
      intro a b ha0 ha1 hb0 hb1 i
      rw [Polynomial.coeff_add, hc_monom, hc_monom]
      rcases eq_or_ne i 4 with rfl | h4
      · simp; constructor <;> linarith
      rcases eq_or_ne i 5 with rfl | h5
      · simp; constructor <;> linarith
      simp [h4, h5]
    have hF0_160 : (160 : Polynomial ℚ) * F₀ = 160 + 9 * Polynomial.X ^ 6 := by
      dsimp [F₀]
      have h9 : (160 : Polynomial ℚ) * Polynomial.C (9 / 160) = 9 := by
        rw [← Polynomial.C_ofNat, ← Polynomial.C_mul, show (160 : ℚ) * (9 / 160) = 9 by norm_num,
          Polynomial.C_ofNat]
      rw [mul_add, mul_one, ← mul_assoc, h9]
    have hF1_160 : (160 : Polynomial ℚ) * F₁ = 160 + 16 * Polynomial.X ^ 6 := by
      dsimp [F₁]
      have h16 : (160 : Polynomial ℚ) * Polynomial.C (1 / 10) = 16 := by
        rw [← Polynomial.C_ofNat, ← Polynomial.C_mul, show (160 : ℚ) * (1 / 10) = 16 by norm_num,
          Polynomial.C_ofNat]
      rw [mul_add, mul_one, ← mul_assoc, h16]
    have hF2_160 : (160 : Polynomial ℚ) * F₂ = 160 + 12 * Polynomial.X ^ 6 := by
      dsimp [F₂]
      have h12 : (160 : Polynomial ℚ) * Polynomial.C (3 / 40) = 12 := by
        rw [← Polynomial.C_ofNat, ← Polynomial.C_mul, show (160 : ℚ) * (3 / 40) = 12 by norm_num,
          Polynomial.C_ofNat]
      rw [mul_add, mul_one, ← mul_assoc, h12]
    have hR0_160 : (160 : Polynomial ℚ) * R₀ =
        80 + 40 * Polynomial.X + 20 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 +
          5 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 5 := by
      dsimp [R₀]
      rw [← Polynomial.C_ofNat]
      simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul]
      norm_num
      simp only [Polynomial.C_ofNat]
    have hR1_160 : (160 : Polynomial ℚ) * R₁ = 8 * Polynomial.X ^ 4 + 12 * Polynomial.X ^ 5 := by
      dsimp [R₁]
      rw [← Polynomial.C_ofNat]
      simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul]
      norm_num
      simp only [Polynomial.C_ofNat]
    have hR2_160 : (160 : Polynomial ℚ) * R₂ = 6 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 5 := by
      dsimp [R₂]
      rw [← Polynomial.C_ofNat]
      simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul]
      norm_num
      simp only [Polynomial.C_ofNat]
    have h160_ne : (160 : Polynomial ℚ) ≠ 0 := by norm_num
    refine ⟨(hc_F (9 / 160) (by norm_num) (by norm_num)).1,
      (hc_F (1 / 10) (by norm_num) (by norm_num)).1,
      (hc_F (3 / 40) (by norm_num) (by norm_num)).1,
      (hc_F (9 / 160) (by norm_num) (by norm_num)).2,
      (hc_F (1 / 10) (by norm_num) (by norm_num)).2,
      (hc_F (3 / 40) (by norm_num) (by norm_num)).2,
      hc_R0,
      hc_R2terms (1 / 20) (3 / 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hc_R2terms (3 / 80) (9 / 160) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [F₀]; norm_num
    · dsimp [F₁]; norm_num
    · dsimp [F₂]; norm_num
    · refine mul_left_cancel₀ h160_ne ?_
      calc (160 : Polynomial ℚ) * ((Polynomial.X + 1) * F₀ + 1 - Polynomial.X ^ 1 * F₁)
          = (Polynomial.X + 1) * ((160 : Polynomial ℚ) * F₀) + 160 -
              Polynomial.X ^ 1 * ((160 : Polynomial ℚ) * F₁) := by ring
        _ = (Polynomial.X + 1) * (160 + 9 * Polynomial.X ^ 6) + 160 -
              Polynomial.X ^ 1 * (160 + 16 * Polynomial.X ^ 6) := by
            rw [hF0_160, hF1_160]
        _ = (2 - Polynomial.X) * (160 + Polynomial.X ^ 1 *
              (80 + 40 * Polynomial.X + 20 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 +
                5 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 5)) := by ring
        _ = (160 : Polynomial ℚ) * ((2 - Polynomial.X) * (1 + Polynomial.X ^ 1 * R₀)) := by
            rw [← hR0_160]; ring
    · refine mul_left_cancel₀ h160_ne ?_
      calc (160 : Polynomial ℚ) * ((Polynomial.X + 1) * F₁ + 1 - Polynomial.X ^ 2 * F₂)
          = (Polynomial.X + 1) * ((160 : Polynomial ℚ) * F₁) + 160 -
              Polynomial.X ^ 2 * ((160 : Polynomial ℚ) * F₂) := by ring
        _ = (Polynomial.X + 1) * (160 + 16 * Polynomial.X ^ 6) + 160 -
              Polynomial.X ^ 2 * (160 + 12 * Polynomial.X ^ 6) := by
            rw [hF1_160, hF2_160]
        _ = (2 - Polynomial.X) * (160 + 160 * Polynomial.X + Polynomial.X ^ 2 *
              (8 * Polynomial.X ^ 4 + 12 * Polynomial.X ^ 5)) := by ring
        _ = (160 : Polynomial ℚ) *
              ((2 - Polynomial.X) * ((1 + Polynomial.X) + Polynomial.X ^ 2 * R₁)) := by
            rw [← hR1_160]; ring
    · refine mul_left_cancel₀ h160_ne ?_
      calc (160 : Polynomial ℚ) * ((Polynomial.X + 1) * F₂ + 1 - Polynomial.X ^ 2 * F₀)
          = (Polynomial.X + 1) * ((160 : Polynomial ℚ) * F₂) + 160 -
              Polynomial.X ^ 2 * ((160 : Polynomial ℚ) * F₀) := by ring
        _ = (Polynomial.X + 1) * (160 + 12 * Polynomial.X ^ 6) + 160 -
              Polynomial.X ^ 2 * (160 + 9 * Polynomial.X ^ 6) := by
            rw [hF2_160, hF0_160]
        _ = (2 - Polynomial.X) * (160 + 160 * Polynomial.X + Polynomial.X ^ 2 *
              (6 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 5)) := by ring
        _ = (160 : Polynomial ℚ) *
              ((2 - Polynomial.X) * ((1 + Polynomial.X) + Polynomial.X ^ 2 * R₂)) := by
            rw [← hR2_160]; ring
    · have hc6 : F₀.coeff 6 = 9 / 160 := by
        dsimp [F₀]
        simp only [hc_monom, Polynomial.coeff_one]
        norm_num
      rw [hc6]
      norm_num
    · rintro ⟨x₀, hx0⟩
      omega

/-- **Theorem 15 (Farkas & Positivstellensatz Dual Exclusion Soundness, Side A Verifier):**
Turns any exact `rust_sieve v0.4.0` certificate into a formal infeasibility theorem over `ℚ`:
1. Exact rational Farkas box soundness (`FarkasDualCertificate`): if `0 ≤ u_upper, u_lower`,
   `∑_i y_i A_{i,j} + u_upper_j - u_lower_j = 0`, and `∑_i y_i b_i + ∑_j u_upper_j < 0`, then
   no box vector `0 ≤ z_j ≤ 1` solves `A z = b`.
2. Exact Boolean `{0, 1}`-Positivstellensatz soundness: even when enriched with arbitrary
   Boolean quadratic multipliers `γ_j` on `z_j^2 - z_j = 0`, any `{0, 1}`-valued vector `z`
   satisfies `z_j^2 - z_j = 0` identically, preserving dual exclusion.
3. Exact rational `LDL^T` PSD block soundness: `0 ≤ ∑_k d_k * (∑_i L_{i,k} * v_i)^2` whenever
   `∀ k, 0 ≤ d_k`. -/
theorem farkas_positivstellensatz_dual_exclusion_soundness :
    (∀ (r N : ℕ) (A : Fin r → Fin N → ℚ) (b y : Fin r → ℚ) (u_upper u_lower : Fin N → ℚ),
      (∀ j, 0 ≤ u_upper j ∧ 0 ≤ u_lower j) →
      (∀ j, (∑ i, y i * A i j) + u_upper j - u_lower j = 0) →
      (∑ i, y i * b i) + (∑ j, u_upper j) < 0 →
      ¬ ∃ z : Fin N → ℚ, (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧ (∀ i, ∑ j, A i j * z j = b i)) ∧
    (∀ (r N : ℕ) (A : Fin r → Fin N → ℚ) (b y : Fin r → ℚ) (u_upper u_lower γ : Fin N → ℚ),
      (∀ j, 0 ≤ u_upper j ∧ 0 ≤ u_lower j) →
      (∀ j, (∑ i, y i * A i j) + u_upper j - u_lower j = 0) →
      (∑ i, y i * b i) + (∑ j, u_upper j) < 0 →
      ¬ ∃ z : Fin N → ℚ,
        (∀ j, (z j = 0 ∨ z j = 1) ∧ γ j * (z j ^ 2 - z j) = 0) ∧
        (∀ i, ∑ j, A i j * z j = b i)) ∧
    (∀ (K : ℕ) (d : Fin K → ℚ) (L : Fin K → Fin K → ℚ) (v : Fin K → ℚ),
      (∀ k, 0 ≤ d k) →
      0 ≤ ∑ k, d k * (∑ i, L i k * v i) ^ 2) := by
  have hfarkas :
      ∀ (r N : ℕ) (A : Fin r → Fin N → ℚ) (b y : Fin r → ℚ) (u_upper u_lower : Fin N → ℚ),
        (∀ j, 0 ≤ u_upper j ∧ 0 ≤ u_lower j) →
        (∀ j, (∑ i, y i * A i j) + u_upper j - u_lower j = 0) →
        (∑ i, y i * b i) + (∑ j, u_upper j) < 0 →
        ¬ ∃ z : Fin N → ℚ, (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧ (∀ i, ∑ j, A i j * z j = b i) := by
    intro r N A b y u_upper u_lower hu hdual hneg ⟨z, hz, hAx⟩
    have hyb : (∑ i, y i * b i) = ∑ j, (∑ i, y i * A i j) * z j := by
      calc ∑ i, y i * b i
          = ∑ i, y i * (∑ j, A i j * z j) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [hAx i]
        _ = ∑ i, ∑ j, y i * A i j * z j := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro j _
              ring
        _ = ∑ j, ∑ i, y i * A i j * z j := Finset.sum_comm
        _ = ∑ j, (∑ i, y i * A i j) * z j := by
              refine Finset.sum_congr rfl ?_
              intro j _
              rw [← Finset.sum_mul]
    have hident : (∑ i, y i * b i) + (∑ j, u_upper j) =
        ∑ j, (u_lower j * z j + u_upper j * (1 - z j)) := by
      rw [hyb, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hj := hdual j
      have hAz : (∑ i, y i * A i j) = u_lower j - u_upper j := by linarith
      rw [hAz]
      ring
    have hnn : 0 ≤ ∑ j, (u_lower j * z j + u_upper j * (1 - z j)) := by
      refine Finset.sum_nonneg ?_
      intro j _
      exact add_nonneg (mul_nonneg (hu j).2 (hz j).1) (mul_nonneg (hu j).1 (by linarith [(hz j).2]))
    linarith [hident, hnn, hneg]
  refine ⟨hfarkas, ?_, ?_⟩
  · intro r N A b y u_upper u_lower γ hu hdual hneg ⟨z, hz, hAx⟩
    apply hfarkas r N A b y u_upper u_lower hu hdual hneg
    refine ⟨z, fun j => ?_, hAx⟩
    rcases (hz j).1 with h0 | h1
    · simp [h0]
    · simp [h1]
  · intro K d L v hd
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hd k) (sq_nonneg _))

end InvariantFilterSoundness
