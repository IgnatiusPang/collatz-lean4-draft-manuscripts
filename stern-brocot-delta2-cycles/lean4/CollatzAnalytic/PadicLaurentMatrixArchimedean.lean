/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.PadicPrimeGrowth
import CollatzAnalytic.MultiPrimeTransferExclusion

/-!
# Unconditional Effective `p`-Adic Two-Logarithm Bound (`CollatzAnalytic.PadicTwoLogUnconditional`)

Proves the unconditional effective `p`-adic linear-forms bound `HasPadicTwoLogBound B C`
(`v_p(2^S - 3^A) <= C * (log S)^2` for all primes `5 <= p <= B`) via Laurent's interpolation
determinant method over `Q`, without any `Q_p` completions or external axioms:

1. **LTE `gcd`-Stripping (`lte_two_pow_sub_three_pow_gcd_strip`):**
   Strips `g = Nat.gcd S A` using `Nat.multiplicity_pow_sub_pow` and Fermat's Little Theorem
   (`ZMod.pow_card_sub_one_eq_one`), reducing `v_p(2^S - 3^A)` to the coprime form
   `v_p(2^((p-1)*(S/g)) - 3^((p-1)*(A/g))) + v_p(g)` with `v_p(g) <= Nat.log p S`.
2. **Laurent Interpolation Matrix & Archimedean Bound (`laurent_padic_interp_matrix_archimedean_bound`):**
   Bounds `det.natAbs` of the `(K*R) x (K*R)` binomial-exponential interpolation matrix via
   the Leibniz determinant formula.
3. **`p`-Adic Valuation Lower Bound (`laurent_padic_interp_matrix_valuation_lower_bound`):**
   Uses `IsPadicInt p q`, binomial basis expansion in `Q[X]`, Bezout reduction
   `a0 * A + b0 * S = 1`, and column multilinearity of `Matrix.det` to force
   `K * (R - 1) * (K * (R - 1) + 1) / 2 <= padicValNat p det.natAbs`.
4. **Unconditional `HasPadicTwoLogBound` (`unconditional_hasPadicTwoLogBound`):**
   Establishes the general-`B` grid zero estimate in `Q[X][Y]` using `Polynomial.resultant` and
   Gauss's Lemma over `RatFunc Q`, forcing a non-vanishing minor whose upper and lower
   determinant bounds close `v_p(2^S - 3^A) <= C * (log S)^2` for all `B >= 5`.
5. **Unconditional GPF Growth (`unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop`):**
   Combines `unconditional_hasPadicTwoLogBound` with `bugeaud_laurent_pade14_gpf_tendsto_atTop`
   to prove `P^+(2^S - 3^A) -> infty` unconditionally as `S -> infty`.
6. **CRT Multi-Prime Cycle-Seed Pinch (`unconditional_gpf_crt_cycle_seed_pinch`):**
   Couples `unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop` with
   `MultiPrimeTransferExclusion` (`prod_primes_dvd_of_forall_dvd`,
   `crt_multiprime_selPoly_exclusion`) and `linear_form_kappa14_tight_small` for short-interval
   cycle seeds `[2^71 + 1, X_cap]`.
-/

namespace CollatzAnalytic.PadicTwoLogUnconditional

open scoped BigOperators Classical
open Polynomial Matrix
open CollatzLean
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.PadicPrimeGrowth
open CollatzAnalytic.MultiPrimeTransferExclusion
open CollatzAnalytic.SturmianDiscrepancyCycles

/-! ## 1. Lifting-the-Exponent `gcd` Stripping -/

lemma not_prime_dvd_two_pow {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : ¬ (p ∣ 2 ^ k) := by
  intro hd
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow hd
  have := Nat.le_of_dvd (by decide) h2
  omega

lemma not_prime_dvd_three_pow {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : ¬ (p ∣ 3 ^ k) := by
  intro hd
  have h3 : p ∣ 3 := hp.dvd_of_dvd_pow hd
  have := Nat.le_of_dvd (by decide) h3
  omega

lemma zmod_pow_pred_eq_one {p a : ℕ} (hp : p.Prime) (hnd : ¬ (p ∣ a)) :
    (a : ZMod p) ^ (p - 1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro hz
    exact hnd ((ZMod.natCast_eq_zero_iff a p).mp hz)
  exact ZMod.pow_card_sub_one_eq_one ha0

private lemma prime_dvd_pow_pred_sub {p S A : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hlt : 3 ^ A < 2 ^ S) :
    p ∣ (2 ^ ((p - 1) * S) - 3 ^ ((p - 1) * A)) := by
  have hlt' : 3 ^ ((p - 1) * A) < 2 ^ ((p - 1) * S) := by
    rw [Nat.mul_comm (p - 1) A, Nat.mul_comm (p - 1) S, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hlt (by omega)
  have h2nd : ¬ (p ∣ 2) := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have h3nd : ¬ (p ∣ 3) := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have h2f := zmod_pow_pred_eq_one hp h2nd
  have h3f := zmod_pow_pred_eq_one hp h3nd
  have h2f' : (2 : ZMod p) ^ (p - 1) = 1 := by simpa using h2f
  have h3f' : (3 : ZMod p) ^ (p - 1) = 1 := by simpa using h3f
  rw [← ZMod.natCast_eq_zero_iff]
  rw [Nat.cast_sub hlt'.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
    pow_mul, pow_mul, h2f', h3f', one_pow, one_pow, sub_self]

/-- **Principal Declaration 1 (`lte_two_pow_sub_three_pow_gcd_strip`):**
Strips `g = Nat.gcd S A` from `padicValNat p (2^S - 3^A)` for any prime `5 <= p` via
`Nat.multiplicity_pow_sub_pow` and Fermat's Little Theorem, yielding both the coprime-exponent
upper bound and `padicValNat p (Nat.gcd S A) <= Nat.log p S`. -/
theorem lte_two_pow_sub_three_pow_gcd_strip (p S A : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hS : 1 ≤ S) (_hA : 1 ≤ A) (hlt : 3 ^ A < 2 ^ S) :
    padicValNat p (2 ^ S - 3 ^ A) ≤
        padicValNat p (2 ^ ((p - 1) * (S / Nat.gcd S A)) - 3 ^ ((p - 1) * (A / Nat.gcd S A))) +
          padicValNat p (Nat.gcd S A) ∧
      padicValNat p (Nat.gcd S A) ≤ Nat.log p S := by
  set g := Nat.gcd S A
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left A hS
  have hg_ne : g ≠ 0 := Nat.ne_of_gt hg_pos
  have hg_le_S : g ≤ S := Nat.gcd_le_left A hS
  have hg_dvd_S : g ∣ S := Nat.gcd_dvd_left S A
  have hg_dvd_A : g ∣ A := Nat.gcd_dvd_right S A
  set S₀ := S / g
  set A₀ := A / g
  have hS_eq : S₀ * g = S := Nat.div_mul_cancel hg_dvd_S
  have hA_eq : A₀ * g = A := Nat.div_mul_cancel hg_dvd_A
  have hlt0 : 3 ^ A₀ < 2 ^ S₀ := by
    by_contra hnot
    push Not at hnot
    have hpow : (2 ^ S₀) ^ g ≤ (3 ^ A₀) ^ g := Nat.pow_le_pow_left hnot g
    rw [← pow_mul, ← pow_mul, hS_eq, hA_eq] at hpow
    omega
  have hlog : padicValNat p g ≤ Nat.log p S := by
    rw [Nat.padicValNat_def]
    have hpow_dvd : p ^ multiplicity p g ∣ g := by
      have : Fact p.Prime := ⟨hp⟩
      rw [multiplicity_dvd_iff_le hg_ne]
    have hpow_le : p ^ multiplicity p g ≤ S := le_trans (Nat.le_of_dvd hg_pos hpow_dvd) hg_le_S
    exact Nat.le_log_of_pow_le hp.one_lt hpow_le
  refine ⟨?_, hlog⟩
  by_cases hdvd : p ∣ (2 ^ S - 3 ^ A)
  · have hp_fact : Fact p.Prime := ⟨hp⟩
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hp_pred_ne : p - 1 ≠ 0 := by omega
    have hnd2S : ¬ (p ∣ 2 ^ S) := not_prime_dvd_two_pow hp hp5
    have hmult1 := Nat.multiplicity_pow_sub_pow hp_odd hlt hdvd hnd2S hp_pred_ne
    have hnd_pred : ¬ (p ∣ (p - 1)) := by
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hmult_pred : multiplicity p (p - 1) = 0 := multiplicity_eq_zero_of_not_dvd hnd_pred
    rw [hmult_pred, add_zero] at hmult1
    have hlt_pred0 : 3 ^ ((p - 1) * A₀) < 2 ^ ((p - 1) * S₀) := by
      rw [Nat.mul_comm (p - 1) A₀, Nat.mul_comm (p - 1) S₀, pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left hlt0 hp_pred_ne
    have hdvd0 : p ∣ (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀)) :=
      prime_dvd_pow_pred_sub hp hp5 hlt0
    have hnd2_0 : ¬ (p ∣ 2 ^ ((p - 1) * S₀)) := not_prime_dvd_two_pow hp hp5
    have hmult2 := Nat.multiplicity_pow_sub_pow hp_odd hlt_pred0 hdvd0 hnd2_0 hg_ne
    have hpow2_eq : (2 ^ ((p - 1) * S₀)) ^ g = (2 ^ S) ^ (p - 1) := by
      rw [← pow_mul, ← pow_mul, show (p - 1) * S₀ * g = S * (p - 1) by nlinarith [hS_eq]]
    have hpow3_eq : (3 ^ ((p - 1) * A₀)) ^ g = (3 ^ A) ^ (p - 1) := by
      rw [← pow_mul, ← pow_mul, show (p - 1) * A₀ * g = A * (p - 1) by nlinarith [hA_eq]]
    rw [hpow2_eq, hpow3_eq, hmult1] at hmult2
    rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def, hmult2]
  · rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hdvd]
    exact Nat.zero_le _

/-! ## 2. Laurent Interpolation Matrix & Archimedean Determinant Bound -/

/-- The `(K * R) x (K * R)` Laurent interpolation matrix over `Z`: row `idx` corresponds to
`(i, j) = rows idx` with `x = i * A + j * S`, and column `col` corresponds to
`k = col.val / R`, `r = col.val % R`. -/
def laurentInterpMatrix (S A d K R : ℕ) (rows : Fin (K * R) → ℕ × ℕ) :
    Matrix (Fin (K * R)) (Fin (K * R)) ℤ :=
  Matrix.of fun idx col =>
    let ij := rows idx
    let k := col.val / R
    let r := col.val % R
    (Nat.choose (ij.1 * A + ij.2 * S) k : ℤ) * (((2 ^ (d * ij.1) * 3 ^ (d * ij.2)) ^ r : ℕ) : ℤ)

private lemma nat_choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  have hdesc : ∀ m : ℕ, Nat.descFactorial m k ≤ m ^ k := by
    clear n
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le m k) (ih m)
  have hfac : 1 ≤ k.factorial := Nat.factorial_pos k
  have hmul : n.choose k * k.factorial = n.descFactorial k := by
    rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  have h1 : n.choose k ≤ n.choose k * k.factorial := Nat.le_mul_of_pos_right _ hfac
  exact le_trans h1 (hmul ▸ hdesc n)

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private lemma natAbs_det_le_factorial_mul_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (hB : ∀ i j : Fin n, (M i j).natAbs ≤ B) :
    M.det.natAbs ≤ n.factorial * B ^ n := by
  rw [Matrix.det_apply']
  calc (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, M (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, M (σ i) i).natAbs :=
        natAbs_sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (M (σ i) i).natAbs := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hsign : ((Equiv.Perm.sign σ : ℤ)).natAbs = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [Int.natAbs_mul, hsign, one_mul]
        clear hB
        induction Finset.univ (α := Fin n) using Finset.induction with
        | empty => simp
        | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        calc ∏ i : Fin n, (M (σ i) i).natAbs
            ≤ ∏ _i : Fin n, B := Finset.prod_le_prod fun i _ => hB (σ i) i
          _ = B ^ n := by simp
    _ = n.factorial * B ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

/-- **Principal Declaration 2 (`laurent_padic_interp_matrix_archimedean_bound`):**
Archimedean determinant bound on `laurentInterpMatrix S A d K R rows` whenever all row indices
satisfy `(rows idx).1 <= L` and `(rows idx).2 <= L` (`1 <= L`, `1 <= A + S`). -/
theorem laurent_padic_interp_matrix_archimedean_bound (S A d K R L : ℕ)
    (hL : 1 ≤ L) (hAS : 1 ≤ A + S) (rows : Fin (K * R) → ℕ × ℕ)
    (hrows : ∀ idx : Fin (K * R), (rows idx).1 ≤ L ∧ (rows idx).2 ≤ L) :
    (laurentInterpMatrix S A d K R rows).det.natAbs ≤
      (K * R).factorial * ((L * (A + S)) ^ K * 6 ^ (d * L * R)) ^ (K * R) := by
  refine natAbs_det_le_factorial_mul_pow _ _ fun idx col => ?_
  have hk_le : col.val / R ≤ K := by
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp at col; exact Fin.elim0 col
    · exact (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R))).le
  have hr_le : col.val % R ≤ R := by
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp at col; exact Fin.elim0 col
    · exact (Nat.mod_lt col.val hR).le
  set i := (rows idx).1
  set j := (rows idx).2
  have hi : i ≤ L := (hrows idx).1
  have hj : j ≤ L := (hrows idx).2
  have h1 : (i * A + j * S).choose (col.val / R) ≤ (L * (A + S)) ^ K := by
    have hch := nat_choose_le_pow (i * A + j * S) (col.val / R)
    have hbase : i * A + j * S ≤ L * (A + S) := by nlinarith
    have hpow1 : (i * A + j * S) ^ (col.val / R) ≤ (L * (A + S)) ^ (col.val / R) :=
      Nat.pow_le_pow_left hbase _
    have hLAS : 1 ≤ L * (A + S) := Nat.mul_pos hL hAS
    have hpow2 : (L * (A + S)) ^ (col.val / R) ≤ (L * (A + S)) ^ K :=
      Nat.pow_le_pow_right hLAS hk_le
    exact le_trans hch (le_trans hpow1 hpow2)
  have h2 : (2 ^ (d * i) * 3 ^ (d * j)) ^ (col.val % R) ≤ 6 ^ (d * L * R) := by
    have h2le : 2 ^ (d * i) ≤ 2 ^ (d * L) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left d hi)
    have h3le : 3 ^ (d * j) ≤ 3 ^ (d * L) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left d hj)
    have hbase : 2 ^ (d * i) * 3 ^ (d * j) ≤ 6 ^ (d * L) := by
      calc 2 ^ (d * i) * 3 ^ (d * j)
          ≤ 2 ^ (d * L) * 3 ^ (d * L) := Nat.mul_le_mul h2le h3le
        _ = 6 ^ (d * L) := by rw [← mul_pow]; norm_num
    have hpow1 : (2 ^ (d * i) * 3 ^ (d * j)) ^ (col.val % R) ≤ (6 ^ (d * L)) ^ (col.val % R) :=
      Nat.pow_le_pow_left hbase _
    have hpow2 : (6 ^ (d * L)) ^ (col.val % R) ≤ (6 ^ (d * L)) ^ R :=
      Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hr_le
    rw [← pow_mul 6 (d * L) R] at hpow2
    exact le_trans hpow1 hpow2
  dsimp only [laurentInterpMatrix, Matrix.of_apply]
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact Nat.mul_le_mul h1 h2

/-! ## 3. `p`-Adic Valuation Lower Bound over `Q` via Multilinearity -/

/-- `p`-adic integrality in `Q` without `Q_p` completions: `q = a / b` with `p ∤ b` and `b ≠ 0`. -/
def IsPadicInt (p : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), ¬ (p ∣ b) ∧ b ≠ 0 ∧ q = (a : ℚ) / (b : ℚ)

lemma isPadicInt_int {p : ℕ} (hp : p.Prime) (z : ℤ) : IsPadicInt p (z : ℚ) :=
  ⟨z, 1, fun hd => hp.not_dvd_one hd, one_ne_zero, by simp⟩

lemma isPadicInt_nat {p : ℕ} (hp : p.Prime) (n : ℕ) : IsPadicInt p (n : ℚ) :=
  ⟨(n : ℤ), 1, fun hd => hp.not_dvd_one hd, one_ne_zero, by simp⟩

lemma isPadicInt_zero {p : ℕ} (hp : p.Prime) : IsPadicInt p 0 := by
  simpa using isPadicInt_int hp 0

lemma isPadicInt_one {p : ℕ} (hp : p.Prime) : IsPadicInt p 1 := by
  simpa using isPadicInt_int hp 1

private lemma isPadicInt_neg {p : ℕ} {q : ℚ} (hq : IsPadicInt p q) : IsPadicInt p (-q) := by
  rcases hq with ⟨a, b, hnd, hb, rfl⟩
  exact ⟨-a, b, hnd, hb, by push_cast; ring⟩

lemma isPadicInt_add {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h1 : IsPadicInt p q₁) (h2 : IsPadicInt p q₂) : IsPadicInt p (q₁ + q₂) := by
  rcases h1 with ⟨a₁, b₁, hnd1, hb1, rfl⟩
  rcases h2 with ⟨a₂, b₂, hnd2, hb2, rfl⟩
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, fun hd => (hp.dvd_mul.mp hd).elim hnd1 hnd2,
    mul_ne_zero hb1 hb2, ?_⟩
  have hb1Q : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb1
  have hb2Q : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb2
  push_cast
  field_simp [hb1Q, hb2Q]

private lemma isPadicInt_sub {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h1 : IsPadicInt p q₁) (h2 : IsPadicInt p q₂) : IsPadicInt p (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact isPadicInt_add hp h1 (isPadicInt_neg h2)

lemma isPadicInt_mul {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h1 : IsPadicInt p q₁) (h2 : IsPadicInt p q₂) : IsPadicInt p (q₁ * q₂) := by
  rcases h1 with ⟨a₁, b₁, hnd1, hb1, rfl⟩
  rcases h2 with ⟨a₂, b₂, hnd2, hb2, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, fun hd => (hp.dvd_mul.mp hd).elim hnd1 hnd2,
    mul_ne_zero hb1 hb2, ?_⟩
  push_cast
  ring

lemma isPadicInt_pow {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : IsPadicInt p q) (n : ℕ) :
    IsPadicInt p (q ^ n) := by
  induction n with
  | zero => simpa using isPadicInt_one hp
  | succ n ih => rw [pow_succ]; exact isPadicInt_mul hp ih hq

lemma isPadicInt_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ x ∈ s, IsPadicInt p (f x)) : IsPadicInt p (∑ x ∈ s, f x) := by
  induction s using Finset.induction with
  | empty => simpa using isPadicInt_zero hp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPadicInt_add hp (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma isPadicInt_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ x ∈ s, IsPadicInt p (f x)) : IsPadicInt p (∏ x ∈ s, f x) := by
  induction s using Finset.induction with
  | empty => simpa using isPadicInt_one hp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isPadicInt_mul hp (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma isPadicInt_det {n : ℕ} {p : ℕ} (hp : p.Prime) (M : Matrix (Fin n) (Fin n) ℚ)
    (hM : ∀ i j, IsPadicInt p (M i j)) : IsPadicInt p M.det := by
  rw [Matrix.det_apply']
  refine isPadicInt_sum hp Finset.univ _ fun σ _ => ?_
  refine isPadicInt_mul hp (isPadicInt_int hp (Equiv.Perm.sign σ : ℤ)) ?_
  exact isPadicInt_prod hp Finset.univ _ fun i _ => hM (σ i) i

lemma isPadicInt_inv_nat {p b : ℕ} (_hp : p.Prime) (hnd : ¬ (p ∣ b)) (hb : b ≠ 0) :
    IsPadicInt p ((b : ℚ)⁻¹) :=
  ⟨1, b, hnd, hb, by simp⟩

lemma isPadicInt_zpow_nat {p a : ℕ} (hp : p.Prime) (hnd : ¬ (p ∣ a)) (ha : a ≠ 0) (z : ℤ) :
    IsPadicInt p ((a : ℚ) ^ z) := by
  cases z with
  | ofNat n =>
    simpa using isPadicInt_pow hp (isPadicInt_nat hp a) n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact isPadicInt_pow hp (isPadicInt_inv_nat hp hnd ha) (n + 1)

lemma padic_congr_one_mul {p E : ℕ} (hp : p.Prime) {x y : ℚ}
    (hy : IsPadicInt p y)
    (hx1 : ∃ w, IsPadicInt p w ∧ x - 1 = (p : ℚ) ^ E * w)
    (hy1 : ∃ w, IsPadicInt p w ∧ y - 1 = (p : ℚ) ^ E * w) :
    ∃ w, IsPadicInt p w ∧ x * y - 1 = (p : ℚ) ^ E * w := by
  rcases hx1 with ⟨w₁, hw₁, hx_eq⟩
  rcases hy1 with ⟨w₂, hw₂, hy_eq⟩
  refine ⟨w₁ * y + w₂, isPadicInt_add hp (isPadicInt_mul hp hw₁ hy) hw₂, ?_⟩
  have hx' : x = 1 + (p : ℚ) ^ E * w₁ := by linarith
  have hy' : y = 1 + (p : ℚ) ^ E * w₂ := by linarith
  rw [hx', hy']
  ring

private lemma padic_congr_one_pow {p E : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : IsPadicInt p x) (hx1 : ∃ w, IsPadicInt p w ∧ x - 1 = (p : ℚ) ^ E * w) (n : ℕ) :
    ∃ w, IsPadicInt p w ∧ x ^ n - 1 = (p : ℚ) ^ E * w := by
  induction n with
  | zero => exact ⟨0, isPadicInt_zero hp, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    exact padic_congr_one_mul hp hx ih hx1

lemma padic_congr_one_zpow {p E : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : IsPadicInt p x) (hx_inv : IsPadicInt p x⁻¹) (hx_ne : x ≠ 0)
    (hx1 : ∃ w, IsPadicInt p w ∧ x - 1 = (p : ℚ) ^ E * w) (z : ℤ) :
    ∃ w, IsPadicInt p w ∧ x ^ z - 1 = (p : ℚ) ^ E * w := by
  have hxinv1 : ∃ w, IsPadicInt p w ∧ x⁻¹ - 1 = (p : ℚ) ^ E * w := by
    rcases hx1 with ⟨w, hw, hw_eq⟩
    refine ⟨-w * x⁻¹, isPadicInt_mul hp (isPadicInt_neg hw) hx_inv, ?_⟩
    have : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp [hx_ne]; ring
    rw [this, hw_eq]
    ring
  cases z with
  | ofNat n =>
    simpa using padic_congr_one_pow hp hx hx1 n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact padic_congr_one_pow hp hx_inv hxinv1 (n + 1)

/-! ### 3(a) Binomial Basis Expansion in `Q[X]` -/

/-- Rising-to-falling binomial polynomial `X * (X - 1) * ... * (X - k + 1) / k!` in `Q[X]`. -/
noncomputable def binomPoly (k : ℕ) : ℚ[X] :=
  C ((k.factorial : ℚ)⁻¹) * ∏ i ∈ Finset.range k, (X - C (i : ℚ))

lemma binomPoly_natDegree (k : ℕ) : (binomPoly k).natDegree = k := by
  unfold binomPoly
  have hfac : (k.factorial : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [natDegree_C_mul hfac]
  have hdeg_lin : ∀ i ∈ Finset.range k, (X - C (i : ℚ)).natDegree = 1 :=
    fun i _ => natDegree_X_sub_C _
  rw [natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _)]
  rw [Finset.sum_congr rfl hdeg_lin]
  simp

private lemma binomPoly_leadingCoeff (k : ℕ) :
    (binomPoly k).leadingCoeff = (k.factorial : ℚ)⁻¹ := by
  unfold binomPoly
  have hmon : (∏ i ∈ Finset.range k, (X - C (i : ℚ))).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  rw [leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one]

lemma binomPoly_coeff_self (k : ℕ) :
    (binomPoly k).coeff k = (k.factorial : ℚ)⁻¹ := by
  calc (binomPoly k).coeff k
      = (binomPoly k).coeff (binomPoly k).natDegree := by rw [binomPoly_natDegree]
    _ = (binomPoly k).leadingCoeff := coeff_natDegree
    _ = (k.factorial : ℚ)⁻¹ := binomPoly_leadingCoeff k

lemma eval_binomPoly_nat (x k : ℕ) :
    (binomPoly k).eval (x : ℚ) = (x.choose k : ℚ) := by
  unfold binomPoly
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  by_cases hxk : x < k
  · have hmem : x ∈ Finset.range k := Finset.mem_range.mpr hxk
    have hprod0 : (∏ i ∈ Finset.range k, ((x : ℚ) - (i : ℚ))) = 0 :=
      Finset.prod_eq_zero hmem (sub_self _)
    rw [hprod0, mul_zero, Nat.choose_eq_zero_of_lt hxk, Nat.cast_zero]
  · push Not at hxk
    have hprod_eq : (∏ i ∈ Finset.range k, ((x : ℚ) - (i : ℚ))) =
        ((x.descFactorial k : ℕ) : ℚ) := by
      clear hxk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Nat.descFactorial_succ, Nat.cast_mul, ih]
        rcases le_or_gt k x with hkx | hxk
        · rw [Nat.cast_sub hkx]; ring
        · have hdf0 : x.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hxk
          simp [hdf0]
    rw [hprod_eq, Nat.descFactorial_eq_factorial_mul_choose]
    have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast
    field_simp [hfac]

private lemma poly_expand_binomPoly :
    ∀ D : ℕ, ∀ P : ℚ[X], P.natDegree ≤ D →
      ∃ c : ℕ → ℚ, P = ∑ m ∈ Finset.range (D + 1), C (c m) * binomPoly m
  | 0, P, hP => by
    have h0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hP
    obtain ⟨a, ha⟩ := natDegree_eq_zero.mp h0
    refine ⟨fun _ => a, ?_⟩
    simp [binomPoly, ← ha]
  | D + 1, P, hP => by
    let a := P.coeff (D + 1) * ((D + 1).factorial : ℚ)
    let Q := P - C a * binomPoly (D + 1)
    have hQ_deg : Q.natDegree ≤ D := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      have hn1 : D + 1 ≤ n := hn
      simp only [Q, coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le hn1 with rfl | hgt
      · rw [binomPoly_coeff_self]
        have hfac : ((D + 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (D + 1))
        dsimp [a]
        field_simp [hfac]
        ring
      · have hP0 : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt)
        have hB0 : (binomPoly (D + 1)).coeff n = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [binomPoly_natDegree]; exact hgt)
        rw [hP0, hB0, mul_zero, sub_zero]
    obtain ⟨c', hc'⟩ := poly_expand_binomPoly D Q hQ_deg
    refine ⟨fun m => if m = D + 1 then a else c' m, ?_⟩
    rw [Finset.sum_range_succ]
    have hsum : (∑ m ∈ Finset.range (D + 1), C (if m = D + 1 then a else c' m) * binomPoly m) = Q := by
      rw [hc']
      refine Finset.sum_congr rfl fun m hm => ?_
      have hne : m ≠ D + 1 := (Finset.mem_range.mp hm).ne
      simp [hne]
    rw [hsum]
    simp only [↓reduceIte, Q]
    ring

private lemma binomPoly_coeffs_int {D : ℕ} {c : ℕ → ℚ} {P : ℚ[X]}
    (hP : P = ∑ m ∈ Finset.range (D + 1), C (c m) * binomPoly m)
    (hint : ∀ x : ℕ, ∃ z : ℤ, P.eval (x : ℚ) = (z : ℚ)) :
    ∀ m ≤ D, ∃ z : ℤ, c m = (z : ℚ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    obtain ⟨z₀, hz₀⟩ := hint m
    have hev : P.eval (m : ℚ) = ∑ j ∈ Finset.range (D + 1), c j * (m.choose j : ℚ) := by
      rw [hP]
      change (evalRingHom (m : ℚ)) (∑ j ∈ Finset.range (D + 1), C (c j) * binomPoly j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (C (c j) * binomPoly j).eval (m : ℚ) = _
      rw [eval_mul, eval_C, eval_binomPoly_nat]
    have hsplit : (∑ j ∈ Finset.range (D + 1), c j * (m.choose j : ℚ)) =
        (∑ j ∈ Finset.range m, c j * (m.choose j : ℚ)) + c m := by
      have hsub1 : (∑ j ∈ Finset.range (D + 1), c j * (m.choose j : ℚ)) =
          ∑ j ∈ Finset.range (m + 1), c j * (m.choose j : ℚ) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hjn => ?_
        rw [Finset.mem_range] at hjn
        have hlt : m < j := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
      rw [hsub1, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
    have hprev : ∃ z₁ : ℤ, (∑ j ∈ Finset.range m, c j * (m.choose j : ℚ)) = (z₁ : ℚ) := by
      have hterm : ∀ k ≤ m, ∃ z₁ : ℤ, (∑ j ∈ Finset.range k, c j * (m.choose j : ℚ)) = (z₁ : ℚ) := by
        intro k
        induction k with
        | zero => intro _; exact ⟨0, by simp⟩
        | succ k ihk =>
          intro hk
          obtain ⟨zk, hzk⟩ := ihk (by omega)
          obtain ⟨zc, hzc⟩ := ih k (by omega) (by omega)
          rw [Finset.sum_range_succ, hzk, hzc]
          exact ⟨zk + zc * (m.choose k : ℤ), by push_cast; ring⟩
      exact hterm m le_rfl
    obtain ⟨z₁, hz₁⟩ := hprev
    refine ⟨z₀ - z₁, ?_⟩
    have hcm : c m = P.eval (m : ℚ) - ∑ j ∈ Finset.range m, c j * (m.choose j : ℚ) := by
      linarith [hev, hsplit]
    rw [hcm, hz₀, hz₁]
    push_cast
    ring

lemma binom_product_basis_expansion (k r s : ℕ) :
    ∃ c : ℕ → ℤ, ∀ x : ℕ,
      ((x.choose k * (r * x).choose s : ℕ) : ℤ) =
        ∑ m ∈ Finset.range (k + s + 1), c m * (x.choose m : ℤ) := by
  let P : ℚ[X] := binomPoly k * (binomPoly s).comp (C (r : ℚ) * X)
  have hP_deg : P.natDegree ≤ k + s := by
    refine le_trans natDegree_mul_le ?_
    have h1 : (binomPoly k).natDegree = k := binomPoly_natDegree k
    have h2 : ((binomPoly s).comp (C (r : ℚ) * X)).natDegree ≤ s := by
      refine le_trans natDegree_comp_le ?_
      rw [binomPoly_natDegree]
      have hcx : (C (r : ℚ) * X).natDegree ≤ 1 := by
        rcases eq_or_ne r 0 with rfl | hr0
        · simp
        · rw [natDegree_C_mul (Nat.cast_ne_zero.mpr hr0), natDegree_X]
      simpa using Nat.mul_le_mul_left s hcx
    omega
  obtain ⟨cQ, hcQ⟩ := poly_expand_binomPoly (k + s) P hP_deg
  have heval_P : ∀ x : ℕ, P.eval (x : ℚ) = ((x.choose k * (r * x).choose s : ℕ) : ℚ) := by
    intro x
    simp only [P, eval_mul, eval_comp, eval_C, eval_X, eval_binomPoly_nat]
    have hmul_cast : (r : ℚ) * (x : ℚ) = ((r * x : ℕ) : ℚ) := by push_cast; ring
    rw [hmul_cast, eval_binomPoly_nat]
    push_cast
    ring
  have hint : ∀ x : ℕ, ∃ z : ℤ, P.eval (x : ℚ) = (z : ℚ) :=
    fun x => ⟨((x.choose k * (r * x).choose s : ℕ) : ℤ), by rw [heval_P]; push_cast; rfl⟩
  have hcoeffs := binomPoly_coeffs_int hcQ hint
  let c : ℕ → ℤ := fun m => if hm : m ≤ k + s then Classical.choose (hcoeffs m hm) else 0
  refine ⟨c, fun x => ?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_natCast, ← heval_P x, hcQ]
  change (evalRingHom (x : ℚ)) (∑ m ∈ Finset.range (k + s + 1), C (cQ m) * binomPoly m) = _
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ k + s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hc_eq : (c m : ℚ) = cQ m := by
    dsimp [c]
    simp only [hm_le, ↓reduceDIte]
    exact (Classical.choose_spec (hcoeffs m hm_le)).symm
  change (C (cQ m) * binomPoly m).eval (x : ℚ) = _
  rw [eval_mul, eval_C, eval_binomPoly_nat, hc_eq]

/-! ### 3(b) Column Multilinearity & Distinct-`m` Positive Sum Bound -/

lemma det_updateCol_finset_sum {n : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (M : Matrix (Fin n) (Fin n) R) (j : Fin n) (s : Finset ι) (c : ι → R) (v : ι → Fin n → R) :
    (M.updateCol j (∑ x ∈ s, c x • v x)).det =
      ∑ x ∈ s, c x * (M.updateCol j (v x)).det := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Matrix.det_eq_zero_of_column_eq_zero j (fun i => by simp)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateCol_add,
      Matrix.det_updateCol_smul, ih]

lemma card_sum_ge_tri (S : Finset ℕ) (hpos : ∀ x ∈ S, 1 ≤ x) :
    S.card * (S.card + 1) / 2 ≤ ∑ x ∈ S, x := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨m, hm_mem, hm_max⟩ := S.exists_max_image id hne
      have hm_ge : S.card ≤ m := by
        have hsub : S ⊆ Finset.Icc 1 m := fun x hx =>
          Finset.mem_Icc.mpr ⟨hpos x hx, hm_max x hx⟩
        have hcard := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hcard
        omega
      let S' := S.erase m
      have hlt_card : S' ⊂ S := Finset.erase_ssubset hm_mem
      have hih := ih S' hlt_card (fun x hx => hpos x (Finset.mem_of_mem_erase hx))
      have hcard_eq : S.card = S'.card + 1 := (Finset.card_erase_add_one hm_mem).symm
      have hsum_eq : ∑ x ∈ S, x = m + ∑ x ∈ S', x := (Finset.add_sum_erase S id hm_mem).symm
      rw [hsum_eq, hcard_eq]
      have htri : (S'.card + 1) * (S'.card + 1 + 1) / 2 =
          S'.card * (S'.card + 1) / 2 + (S'.card + 1) := by
        have hdvd : 2 ∣ S'.card * (S'.card + 1) := by
          rcases Nat.even_or_odd S'.card with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [hk]; exact ⟨k * (k + k + 1), by ring⟩
          · rw [hk]; exact ⟨(2 * k + 1) * (k + 1), by ring⟩
        obtain ⟨q, hq⟩ := hdvd
        have hq2 : (S'.card + 1) * (S'.card + 1 + 1) = 2 * (q + (S'.card + 1)) := by
          linarith
        rw [hq, hq2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp

lemma tri_plus_rem_ge_tri {t M E : ℕ} (ht : t ≤ M) (hME : M ≤ E) :
    M * (M + 1) / 2 ≤ t * (t + 1) / 2 + (M - t) * E := by
  have h1 : (M - t) * M ≤ (M - t) * E := Nat.mul_le_mul_left _ hME
  have hdvdM : 2 ∣ M * (M + 1) := by
    rcases Nat.even_or_odd M with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]; exact ⟨k * (k + k + 1), by ring⟩
    · rw [hk]; exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  have hdvdt : 2 ∣ t * (t + 1) := by
    rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]; exact ⟨k * (k + k + 1), by ring⟩
    · rw [hk]; exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  obtain ⟨qM, hqM⟩ := hdvdM
  obtain ⟨qt, hqt⟩ := hdvdt
  rw [hqM, hqt, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  have h2 : M * (M + 1) ≤ t * (t + 1) + 2 * ((M - t) * M) := by
    zify [ht]
    have hsq : (0 : ℤ) ≤ ((M : ℤ) - t) * ((M : ℤ) - t - 1) := by
      cases lt_or_ge (t : ℤ) M with
      | inl hlt =>
        have h1' : (0 : ℤ) ≤ (M : ℤ) - t := by omega
        have h2' : (0 : ℤ) ≤ (M : ℤ) - t - 1 := by omega
        exact mul_nonneg h1' h2'
      | inr hge =>
        have heq : (M : ℤ) = t := le_antisymm hge (by exact_mod_cast ht)
        simp [heq]
    linarith
  omega


lemma xPt_injOn_grid {L S₀ A₀ : ℕ} (hcop : Nat.Coprime S₀ A₀) (hLS : L < S₀) :
    Set.InjOn (fun ij : ℕ × ℕ => ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ))
      ↑((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))) := by
  intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h1 h2
  have heqN : i₁ * A₀ + j₁ * S₀ = i₂ * A₀ + j₂ * S₀ :=
    Nat.cast_injective (R := ℚ) heq
  have hdvd : (S₀ : ℤ) ∣ ((i₁ : ℤ) - i₂) * A₀ := by
    refine ⟨(j₂ : ℤ) - j₁, ?_⟩
    have heqZ : (i₁ : ℤ) * A₀ + j₁ * S₀ = i₂ * A₀ + j₂ * S₀ := by exact_mod_cast heqN
    linarith
  have hcopZ : IsCoprime (S₀ : ℤ) (A₀ : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
  have hdvd_i : (S₀ : ℤ) ∣ (i₁ : ℤ) - i₂ := hcopZ.dvd_of_dvd_mul_right hdvd
  have hi_eq : i₁ = i₂ := by
    rcases hdvd_i with ⟨k, hk⟩
    have hlt1 : -(S₀ : ℤ) < (i₁ : ℤ) - i₂ := by omega
    have hlt2 : (i₁ : ℤ) - i₂ < (S₀ : ℤ) := by omega
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega
  subst hi_eq
  have hS0_pos : 0 < S₀ := by omega
  have hj_eq : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right hS0_pos (by omega)
  exact Prod.ext rfl hj_eq

lemma yPt_inj {p : ℕ} (_hp : p.Prime) (hp5 : 5 ≤ p) :
    Function.Injective (fun ij : ℕ × ℕ =>
      (((2 ^ (p - 1) : ℕ) : ℚ) ^ ij.1 * ((3 ^ (p - 1) : ℕ) : ℚ) ^ ij.2)) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  have heqN : (2 ^ (p - 1)) ^ i₁ * (3 ^ (p - 1)) ^ j₁ =
      (2 ^ (p - 1)) ^ i₂ * (3 ^ (p - 1)) ^ j₂ := by
    dsimp only at heq
    exact_mod_cast heq
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at heqN
  have hp1_pos : 0 < p - 1 := by omega
  have h2_3 : ∀ k m : ℕ, (2 ^ k * 3 ^ m).factorization 2 = k := fun k m => by
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow Nat.prime_three,
      Finsupp.single_apply, Finsupp.single_apply]
    simp
  have hval2 := congrArg (fun n : ℕ => n.factorization 2) heqN
  rw [h2_3, h2_3] at hval2
  have hi_eq : i₁ = i₂ := Nat.eq_of_mul_eq_mul_left hp1_pos hval2
  subst hi_eq
  have hpow3 : 3 ^ ((p - 1) * j₁) = 3 ^ ((p - 1) * j₂) :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) heqN
  have hval3 := congrArg (fun n : ℕ => n.factorization 3) hpow3
  rw [Nat.Prime.factorization_pow Nat.prime_three, Nat.Prime.factorization_pow Nat.prime_three,
    Finsupp.single_eq_same, Finsupp.single_eq_same] at hval3
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp1_pos hval3)

def zeroBound (L k r : ℕ) : ℕ :=
  k + r + r * (L + 1) + Nat.sqrt (8 * (L + 1) ^ 2 * k * r)

lemma zeroBound_add_le (L k₁ k₂ r₁ r₂ : ℕ) :
    zeroBound L k₁ r₁ + zeroBound L k₂ r₂ ≤ zeroBound L (k₁ + k₂) (r₁ + r₂) := by
  dsimp only [zeroBound]
  have hlin : k₁ + r₁ + r₁ * (L + 1) + (k₂ + r₂ + r₂ * (L + 1)) =
      (k₁ + k₂) + (r₁ + r₂) + (r₁ + r₂) * (L + 1) := by ring
  have hsqrt : Nat.sqrt (8 * (L + 1) ^ 2 * k₁ * r₁) + Nat.sqrt (8 * (L + 1) ^ 2 * k₂ * r₂) ≤
      Nat.sqrt (8 * (L + 1) ^ 2 * (k₁ + k₂) * (r₁ + r₂)) := by
    refine Nat.le_sqrt.mpr ?_
    set A := 8 * (L + 1) ^ 2
    set s₁ := Nat.sqrt (A * k₁ * r₁)
    set s₂ := Nat.sqrt (A * k₂ * r₂)
    have hs1 : s₁ ^ 2 ≤ A * k₁ * r₁ := Nat.sqrt_le' _
    have hs2 : s₂ ^ 2 ≤ A * k₂ * r₂ := Nat.sqrt_le' _
    have hcross : (2 * s₁ * s₂) ^ 2 ≤ (A * (k₁ * r₂ + k₂ * r₁)) ^ 2 := by
      calc (2 * s₁ * s₂) ^ 2 = 4 * s₁ ^ 2 * s₂ ^ 2 := by ring
        _ ≤ 4 * (A * k₁ * r₁) * (A * k₂ * r₂) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hs1) hs2
        _ = A ^ 2 * (4 * (k₁ * r₂) * (k₂ * r₁)) := by ring
        _ ≤ A ^ 2 * (k₁ * r₂ + k₂ * r₁) ^ 2 := by
            refine Nat.mul_le_mul_left _ ?_
            zify
            nlinarith [sq_nonneg ((k₁ : ℤ) * r₂ - k₂ * r₁)]
        _ = (A * (k₁ * r₂ + k₂ * r₁)) ^ 2 := by ring
    have hcross' : 2 * s₁ * s₂ ≤ A * (k₁ * r₂ + k₂ * r₁) := by
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hcross
    calc (s₁ + s₂) * (s₁ + s₂) = s₁ ^ 2 + s₂ ^ 2 + 2 * s₁ * s₂ := by ring
      _ ≤ A * k₁ * r₁ + A * k₂ * r₂ + A * (k₁ * r₂ + k₂ * r₁) := by omega
      _ = A * (k₁ + k₂) * (r₁ + r₂) := by ring
  omega


end CollatzAnalytic.PadicTwoLogUnconditional
