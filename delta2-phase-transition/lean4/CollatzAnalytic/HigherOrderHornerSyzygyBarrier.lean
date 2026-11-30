/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.CyclicShiftHornerResultant
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Barrier `B-44`: Higher-Order Multi-Shift Horner Syzygy & Padé Amplification Collapse

Extends `B-10` (`CyclicShiftHornerResultant`, `3 × 3` determinant `= 0`) to arbitrary
degree-`k`, `m`-shift multivariate polynomials `P : MvPolynomial (Fin (m + 1)) ℤ` in the
cyclic-shift numerators `C_{r_i} = wordC S (rotateWord (r_i) w)` and `D = 2^S - 3^A`:

1. **Universal Bivariate Collapse (`horner_scaled_multishift_eq_bivariate`):**
   Substituting the Horner prefix syzygy `2^{r_i} C_{r_i} = 3^{A_{r_i}} C_0 + D · wordC(r_i, w)`
   reduces `scaledShiftEval S w r P` to `(hornerCollapsePoly S w r P).eval (wordC S w : ℤ)` for
   ALL `S`-periodic words `w` and ALL `m, r, P`.
2. **Ghost-Blindness & `D^k` Collapse (`horner_c0_elim_dvd_every_word_and_ghost`):**
   If `P` is homogeneous of degree `k` and eliminates `C_0`-growth (`∀ d ≥ 1, coeff d = 0`),
   then `D^k ∣ scaledShiftEval S w r P` holds identically for **every** `S`-periodic word `w`
   (including `ℤ[1/6]` ghosts with `D ∤ wordC`, and after clearing any `2^M` denominator when
   `1 ≤ S`).
3. **Integer Size-Contradiction Obstruction (`int_dvd_pow_size_floor`,
   `horner_multishift_pade_amplification_barrier`):**
   Over `ℤ`, `D^k ∣ Φ` and `Φ ≠ 0` imply `|D|^k ≤ |Φ|`, blocking `0 < |Φ| < |D|^k` size
   contradictions for every pure polynomial combination of `(C_{r_i}, D)`.
   Explicit non-vacuity above `2^27`: `ghostWord28` (`S = 28, A = 2, D = 2^28 - 9 > 2^27,
   wordC = 5`, `D ∤ 5`) with cubic form `(9 Y_0 - 3 Y_1)^3 = -216 · D^3 ≠ 0`.
-/

namespace CollatzAnalytic.HigherOrderHornerSyzygyBarrier

open scoped BigOperators
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclicShiftHornerResultant

/-- Denominator `D(S, w) = 2^S - 3^A` over `ℤ`. -/
def D_of (S : ℕ) (w : ℕ → Bool) : ℤ :=
  (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w

/-- Scaled shift assignment `Fin (m + 1) → ℤ`: sends `j < m` to `2^(r j) * C_{r j}` and
`m` to `D = 2^S - 3^A`. -/
def scaledShiftVal (S : ℕ) (w : ℕ → Bool) (r : Fin m → ℕ) : Fin (m + 1) → ℤ :=
  Fin.snoc (fun j => (2 : ℤ) ^ (r j) * (wordC S (rotateWord (r j) w) : ℤ)) (D_of S w)

/-- Evaluate `P : MvPolynomial (Fin (m + 1)) ℤ` at the scaled shift tuple `(2^(r j) C_{r j}, D)`. -/
def scaledShiftEval {m : ℕ} (S : ℕ) (w : ℕ → Bool) (r : Fin m → ℕ)
    (P : MvPolynomial (Fin (m + 1)) ℤ) : ℤ :=
  MvPolynomial.eval (scaledShiftVal S w r) P

/-- Horner-collapsed univariate polynomial in `C_0` (`Polynomial ℤ`): substitutes each
`2^(r j) * C_{r j}` by `3^(A_{r j}) * X + D * wordC(r j, w)` and `D` by `C D`. -/
noncomputable def hornerCollapsePoly {m : ℕ} (S : ℕ) (w : ℕ → Bool) (r : Fin m → ℕ)
    (P : MvPolynomial (Fin (m + 1)) ℤ) : Polynomial ℤ :=
  MvPolynomial.eval₂ Polynomial.C
    (Fin.snoc
      (fun j => Polynomial.C ((3 : ℤ) ^ onesTotal (r j) w) * Polynomial.X +
        Polynomial.C (D_of S w * (wordC (r j) w : ℤ)))
      (Polynomial.C (D_of S w))) P

private lemma eval_hornerCollapsePoly {m : ℕ} (S : ℕ) (w : ℕ → Bool) (r : Fin m → ℕ)
    (P : MvPolynomial (Fin (m + 1)) ℤ) (c0 : ℤ) :
    (hornerCollapsePoly S w r P).eval c0 =
      MvPolynomial.eval
        (Fin.snoc
          (fun j => (3 : ℤ) ^ onesTotal (r j) w * c0 + D_of S w * (wordC (r j) w : ℤ))
          (D_of S w)) P := by
  unfold hornerCollapsePoly
  let lhs : MvPolynomial (Fin (m + 1)) ℤ →+* ℤ :=
    (Polynomial.evalRingHom c0).comp
      (MvPolynomial.eval₂Hom Polynomial.C
        (Fin.snoc
          (fun j => Polynomial.C ((3 : ℤ) ^ onesTotal (r j) w) * Polynomial.X +
            Polynomial.C (D_of S w * (wordC (r j) w : ℤ)))
          (Polynomial.C (D_of S w))))
  let rhs : MvPolynomial (Fin (m + 1)) ℤ →+* ℤ :=
    MvPolynomial.eval
      (Fin.snoc
        (fun j => (3 : ℤ) ^ onesTotal (r j) w * c0 + D_of S w * (wordC (r j) w : ℤ))
        (D_of S w))
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [lhs, rhs]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [lhs, rhs]
      · intro j
        simp [lhs, rhs]
  exact congrArg (fun f => f P) heq

/-- **1. Universal Bivariate Collapse:**
For every `S`-periodic word `w`, shift tuple `r : Fin m → ℕ`, and polynomial
`P : MvPolynomial (Fin (m + 1)) ℤ`, `scaledShiftEval S w r P` equals
`(hornerCollapsePoly S w r P).eval (wordC S w : ℤ)`. -/
theorem horner_scaled_multishift_eq_bivariate {m : ℕ} (S : ℕ) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) (r : Fin m → ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ) :
    scaledShiftEval S w r P = (hornerCollapsePoly S w r P).eval (wordC S w : ℤ) := by
  rw [eval_hornerCollapsePoly]
  unfold scaledShiftEval scaledShiftVal
  refine congrArg (fun f => MvPolynomial.eval f P) ?_
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp only [Fin.snoc_castSucc]
    have hsyz := wordC_cyclic_shift_horner_syzygy w h_per (r j)
    change (2 : ℤ) ^ (r j) * (wordC S (rotateWord (r j) w) : ℤ) =
      (3 : ℤ) ^ onesTotal (r j) w * (wordC S w : ℤ) + D_of S w * (wordC (r j) w : ℤ)
    unfold D_of
    linarith

private lemma prod_fin_smul_dvd {α : Type*} (s : Finset α) (D : ℤ) (f : α → ℤ) (e : α → ℕ) :
    D ^ (∑ i ∈ s, e i) ∣ ∏ i ∈ s, (D * f i) ^ (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, mul_pow]
    have h1 : D ^ (e a) * (f a ^ (e a) * ∏ i ∈ s, (D * f i) ^ (e i)) =
        (D * f a) ^ (e a) * ∏ i ∈ s, (D * f i) ^ (e i) := by
      rw [mul_pow, mul_assoc]
    rcases ih with ⟨q, hq⟩
    refine ⟨f a ^ (e a) * q, ?_⟩
    rw [hq]
    ring

private lemma eval_homogeneous_mul_dvd {σ : Type*} [Fintype σ] {k : ℕ}
    {P : MvPolynomial σ ℤ} (hP : P.IsHomogeneous k) (D : ℤ) (f : σ → ℤ) :
    D ^ k ∣ MvPolynomial.eval (fun i => D * f i) P := by
  classical
  rw [P.as_sum, map_sum]
  apply Finset.dvd_sum
  intro d hd
  have hdeg : ∑ i, d i = k := by
    have hc := MvPolynomial.mem_support_iff.mp hd
    have hdeg' := hP hc
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg'
  rw [MvPolynomial.eval_monomial]
  have hprod_eq : (d.prod fun n e => (D * f n) ^ e) = ∏ i : σ, (D * f i) ^ (d i) :=
    Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => by simp)
  rw [hprod_eq]
  have hprod : D ^ k ∣ ∏ i : σ, (D * f i) ^ (d i) := by
    rw [← hdeg]
    exact prod_fin_smul_dvd Finset.univ D f d
  exact dvd_mul_of_dvd_right hprod _

/-- **2. Universal Ghost-Blindness of `C₀`-Eliminating Forms:**
For any homogeneous degree-`k` polynomial `P` in `(2^{r_j} C_{r_j}, D)` whose collapsed
polynomial eliminates all `C₀^d` (`d ≥ 1`) terms, `(D_of S w)^k ∣ scaledShiftEval S w r P`
holds unconditionally for **every** `S`-periodic word `w` (including `ℤ[1/6]` ghosts). -/
theorem horner_c0_elim_dvd_every_word_and_ghost {m k : ℕ} (S : ℕ) (w : ℕ → Bool)
    (h_per : ∀ j, w (j + S) = w j) (r : Fin m → ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ)
    (hP : P.IsHomogeneous k)
    (helim : ∀ d : ℕ, 1 ≤ d → (hornerCollapsePoly S w r P).coeff d = 0) :
    D_of S w ^ k ∣ scaledShiftEval S w r P := by
  have hconst : hornerCollapsePoly S w r P =
      Polynomial.C ((hornerCollapsePoly S w r P).coeff 0) := by
    ext d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [helim d hd, Polynomial.coeff_C_of_ne_zero (Nat.ne_of_gt hd)]
  have h0 : (hornerCollapsePoly S w r P).coeff 0 = (hornerCollapsePoly S w r P).eval 0 := by
    conv_rhs => rw [hconst]; simp
  rw [horner_scaled_multishift_eq_bivariate S w h_per r P, hconst, Polynomial.eval_C, h0,
    eval_hornerCollapsePoly]
  have hmul :
      Fin.snoc (α := fun _ => ℤ)
        (fun j => (3 : ℤ) ^ onesTotal (r j) w * 0 + D_of S w * (wordC (r j) w : ℤ))
        (D_of S w) =
      fun i => D_of S w * Fin.snoc (α := fun _ => ℤ) (fun j => (wordC (r j) w : ℤ)) (1 : ℤ) i := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp
  rw [hmul]
  exact eval_homogeneous_mul_dvd hP (D_of S w) _

/-- Even after clearing any `2^M` scaling denominator (`1 ≤ S`), `D^k ∣ Φ_raw` transfers directly
to `D^k ∣ Φ_unscaled` because `D = 2^S - 3^A` is odd. -/
theorem coprime_two_pow_dvd_of_D_pow {S M k : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    {Φ : ℤ} (hdvd : D_of S w ^ k ∣ (2 : ℤ) ^ M * Φ) :
    D_of S w ^ k ∣ Φ := by
  have h2S_even : ((2 : ℤ) ^ S) % 2 = 0 := by
    rw [show S = (S - 1) + 1 by omega, pow_succ']
    omega
  have h3_odd : ((3 : ℤ) ^ onesTotal S w) % 2 = 1 := by
    induction onesTotal S w with
    | zero => decide
    | succ j ih => rw [pow_succ']; omega
  have hD_odd : D_of S w % 2 = 1 := by
    unfold D_of
    omega
  have hcop2 : IsCoprime (D_of S w) 2 := ⟨1, -(D_of S w / 2), by omega⟩
  exact (hcop2.pow_left.pow_right).dvd_of_dvd_mul_left hdvd

/-- **3. Integer Size-Contradiction Obstruction (`|Φ| ≥ |D|^k`):**
No nonzero integer form `Φ` divisible by `D^k` can ever satisfy `|Φ| < |D|^k`. -/
theorem int_dvd_pow_size_floor {D Φ : ℤ} {k : ℕ} (hdvd : D ^ k ∣ Φ) (hne : Φ ≠ 0) :
    |D| ^ k ≤ |Φ| := by
  rcases hdvd with ⟨q, rfl⟩
  have hq0 : q ≠ 0 := by
    intro h
    apply hne
    simp [h]
  have hq1 : 1 ≤ |q| := Int.one_le_abs hq0
  rw [abs_mul, abs_pow]
  exact le_mul_of_one_le_right (pow_nonneg (abs_nonneg D) k) hq1

/-- Canonical `28`-periodic `ℤ[1/6]` ghost word `[1, 1, 0, ..., 0]` with
`D = 2^28 - 9 = 268435447 > 2^27` and `wordC 28 ghostWord28 = 5`, so `D ∤ wordC`. -/
def ghostWord28 : ℕ → Bool
  | k => (k % 28 == 0) || (k % 28 == 1)

theorem ghostWord28_periodic (k : ℕ) : ghostWord28 (k + 28) = ghostWord28 k := by
  simp [ghostWord28]

/-- Explicit cubic witness form `P(Y₀, Y₁, D) = (9 Y₀ - 3 Y₁)^3` (`m = 2, k = 3`), homogeneous
of degree `3`, eliminating `C₀`, and evaluating on `ghostWord28` (`r = ![1, 2]`) to
`-216 · (2^28 - 9)^3 ≠ 0`. -/
noncomputable def witnessCubicForm : MvPolynomial (Fin 3) ℤ :=
  (9 * MvPolynomial.X (Fin.castSucc (0 : Fin 2)) -
    3 * MvPolynomial.X (Fin.castSucc (1 : Fin 2))) ^ 3

theorem witnessCubicForm_isHomogeneous : witnessCubicForm.IsHomogeneous 3 := by
  unfold witnessCubicForm
  have h0 : (MvPolynomial.X (Fin.castSucc (0 : Fin 2)) : MvPolynomial (Fin 3) ℤ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℤ _
  have h1 : (MvPolynomial.X (Fin.castSucc (1 : Fin 2)) : MvPolynomial (Fin 3) ℤ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℤ _
  have hlin : (9 * MvPolynomial.X 0 - 3 * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℤ).IsHomogeneous 1 :=
    (h0.C_mul 9).sub (h1.C_mul 3)
  simpa using hlin.pow 3

/-- **Barrier `B-44` Master Theorem (`horner_multishift_pade_amplification_barrier`):**
1. Every polynomial in `(2^{r_j} C_{r_j}, D)` collapses modulo the Horner syzygy to a univariate
   polynomial in `C₀`;
2. Every homogeneous degree-`k` form eliminating `C₀` is divisible by `D^k` for ALL words
   (including `ℤ[1/6]` ghosts), and after clearing any `2^M` factor (`1 ≤ S`);
3. Any nonzero integer `Φ` with `D^k ∣ Φ` satisfies `|D|^k ≤ |Φ|` (never `0 < |Φ| < |D|^k`);
4. Above `2^27`, `ghostWord28` (`D = 2^28 - 9 > 2^27`, `wordC = 5`, `D ∤ 5`) witnesses
   `witnessCubicForm` eliminating `C₀`, satisfying `D^3 ∣ Φ`, `Φ ≠ 0`, and `|D|^3 ≤ |Φ|`. -/
theorem horner_multishift_pade_amplification_barrier :
    (∀ {m : ℕ} (S : ℕ) (w : ℕ → Bool), (∀ j, w (j + S) = w j) →
      ∀ (r : Fin m → ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ),
      scaledShiftEval S w r P = (hornerCollapsePoly S w r P).eval (wordC S w : ℤ)) ∧
    (∀ {m k : ℕ} (S : ℕ) (w : ℕ → Bool), (∀ j, w (j + S) = w j) →
      ∀ (r : Fin m → ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ),
      P.IsHomogeneous k → (∀ d : ℕ, 1 ≤ d → (hornerCollapsePoly S w r P).coeff d = 0) →
      D_of S w ^ k ∣ scaledShiftEval S w r P) ∧
    (∀ (D Φ : ℤ) (k : ℕ), D ^ k ∣ Φ → Φ ≠ 0 → |D| ^ k ≤ |Φ|) ∧
    ((2 : ℤ) ^ 27 < D_of 28 ghostWord28 ∧
      ¬ D_of 28 ghostWord28 ∣ (wordC 28 ghostWord28 : ℤ) ∧
      (∀ d : ℕ, 1 ≤ d → (hornerCollapsePoly 28 ghostWord28 ![1, 2] witnessCubicForm).coeff d = 0) ∧
      scaledShiftEval 28 ghostWord28 ![1, 2] witnessCubicForm ≠ 0 ∧
      D_of 28 ghostWord28 ^ 3 ∣ scaledShiftEval 28 ghostWord28 ![1, 2] witnessCubicForm ∧
      |D_of 28 ghostWord28| ^ 3 ≤ |scaledShiftEval 28 ghostWord28 ![1, 2] witnessCubicForm|) := by
  have hcol : ∀ {m : ℕ} (S : ℕ) (w : ℕ → Bool), (∀ j, w (j + S) = w j) →
      ∀ (r : Fin m → ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ),
      scaledShiftEval S w r P = (hornerCollapsePoly S w r P).eval (wordC S w : ℤ) :=
    fun S w hw r P => horner_scaled_multishift_eq_bivariate S w hw r P
  have hdvd_all : ∀ {m k : ℕ} (S : ℕ) (w : ℕ → Bool), (∀ j, w (j + S) = w j) →
      ∀ (r : Fin m → ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ),
      P.IsHomogeneous k → (∀ d : ℕ, 1 ≤ d → (hornerCollapsePoly S w r P).coeff d = 0) →
      D_of S w ^ k ∣ scaledShiftEval S w r P :=
    fun S w hw r P hP he => horner_c0_elim_dvd_every_word_and_ghost S w hw r P hP he
  have hfloor : ∀ (D Φ : ℤ) (k : ℕ), D ^ k ∣ Φ → Φ ≠ 0 → |D| ^ k ≤ |Φ| :=
    fun _ _ _ hd hn => int_dvd_pow_size_floor hd hn
  have hA28 : onesTotal 28 ghostWord28 = 2 := by decide
  have hC28 : wordC 28 ghostWord28 = 5 := by decide
  have hD28 : D_of 28 ghostWord28 = 2 ^ 28 - 9 := by
    unfold D_of
    rw [hA28]
    norm_num
  have hD_gt : (2 : ℤ) ^ 27 < D_of 28 ghostWord28 := by rw [hD28]; norm_num
  have hD_ndvd : ¬ D_of 28 ghostWord28 ∣ (wordC 28 ghostWord28 : ℤ) := by
    rw [hD28, hC28]
    norm_num
  have hA1 : onesTotal 1 ghostWord28 = 1 := by decide
  have hA2 : onesTotal 2 ghostWord28 = 2 := by decide
  have hP1 : wordC 1 ghostWord28 = 1 := by decide
  have hP2 : wordC 2 ghostWord28 = 5 := by decide
  have hpoly : hornerCollapsePoly 28 ghostWord28 ![1, 2] witnessCubicForm =
      Polynomial.C (-6 * D_of 28 ghostWord28) ^ 3 := by
    have hX0 : hornerCollapsePoly 28 ghostWord28 ![1, 2] (MvPolynomial.X (Fin.castSucc (0 : Fin 2))) =
        Polynomial.C 3 * Polynomial.X + Polynomial.C (D_of 28 ghostWord28) := by
      unfold hornerCollapsePoly
      rw [MvPolynomial.eval₂_X, Fin.snoc_castSucc]
      simp [hA1, hP1]
    have hX1 : hornerCollapsePoly 28 ghostWord28 ![1, 2] (MvPolynomial.X (Fin.castSucc (1 : Fin 2))) =
        Polynomial.C 9 * Polynomial.X + Polynomial.C (D_of 28 ghostWord28 * 5) := by
      unfold hornerCollapsePoly
      rw [MvPolynomial.eval₂_X, Fin.snoc_castSucc]
      simp [hA2, hP2]
    unfold hornerCollapsePoly witnessCubicForm
    change ((MvPolynomial.eval₂Hom Polynomial.C _)
        ((9 * MvPolynomial.X (Fin.castSucc (0 : Fin 2)) -
          3 * MvPolynomial.X (Fin.castSucc (1 : Fin 2))) ^ 3)) = _
    rw [map_pow, map_sub, map_mul, map_mul, map_ofNat, map_ofNat]
    change (9 * hornerCollapsePoly 28 ghostWord28 ![1, 2] (MvPolynomial.X (Fin.castSucc (0 : Fin 2))) -
      3 * hornerCollapsePoly 28 ghostWord28 ![1, 2] (MvPolynomial.X (Fin.castSucc (1 : Fin 2)))) ^ 3 = _
    rw [hX0, hX1]
    simp only [Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_ofNat]
    ring
  have helim_w : ∀ d : ℕ, 1 ≤ d →
      (hornerCollapsePoly 28 ghostWord28 ![1, 2] witnessCubicForm).coeff d = 0 := by
    intro d hd
    rw [hpoly, ← Polynomial.C_pow, Polynomial.coeff_C_of_ne_zero (Nat.ne_of_gt hd)]
  have hdvd_w : D_of 28 ghostWord28 ^ 3 ∣
      scaledShiftEval 28 ghostWord28 ![1, 2] witnessCubicForm :=
    horner_c0_elim_dvd_every_word_and_ghost 28 ghostWord28 ghostWord28_periodic ![1, 2]
      witnessCubicForm witnessCubicForm_isHomogeneous helim_w
  have heval_w : scaledShiftEval 28 ghostWord28 ![1, 2] witnessCubicForm =
      (-6 * D_of 28 ghostWord28) ^ 3 := by
    rw [horner_scaled_multishift_eq_bivariate 28 ghostWord28 ghostWord28_periodic ![1, 2]
      witnessCubicForm, hpoly, Polynomial.eval_pow, Polynomial.eval_C]
  have hne_w : scaledShiftEval 28 ghostWord28 ![1, 2] witnessCubicForm ≠ 0 := by
    rw [heval_w, hD28]
    norm_num
  exact ⟨@hcol, @hdvd_all, hfloor, hD_gt, hD_ndvd, helim_w, hne_w, hdvd_w,
    int_dvd_pow_size_floor hdvd_w hne_w⟩

end CollatzAnalytic.HigherOrderHornerSyzygyBarrier

#print axioms CollatzAnalytic.HigherOrderHornerSyzygyBarrier.horner_scaled_multishift_eq_bivariate
#print axioms CollatzAnalytic.HigherOrderHornerSyzygyBarrier.horner_c0_elim_dvd_every_word_and_ghost
#print axioms CollatzAnalytic.HigherOrderHornerSyzygyBarrier.coprime_two_pow_dvd_of_D_pow
#print axioms CollatzAnalytic.HigherOrderHornerSyzygyBarrier.int_dvd_pow_size_floor
#print axioms CollatzAnalytic.HigherOrderHornerSyzygyBarrier.horner_multishift_pade_amplification_barrier
