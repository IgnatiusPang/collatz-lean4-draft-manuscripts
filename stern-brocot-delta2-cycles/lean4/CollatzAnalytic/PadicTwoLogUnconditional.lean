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

private lemma not_prime_dvd_two_pow {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : ¬ (p ∣ 2 ^ k) := by
  intro hd
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow hd
  have := Nat.le_of_dvd (by decide) h2
  omega

private lemma not_prime_dvd_three_pow {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : ¬ (p ∣ 3 ^ k) := by
  intro hd
  have h3 : p ∣ 3 := hp.dvd_of_dvd_pow hd
  have := Nat.le_of_dvd (by decide) h3
  omega

private lemma zmod_pow_pred_eq_one {p a : ℕ} (hp : p.Prime) (hnd : ¬ (p ∣ a)) :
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

private lemma isPadicInt_int {p : ℕ} (hp : p.Prime) (z : ℤ) : IsPadicInt p (z : ℚ) :=
  ⟨z, 1, fun hd => hp.not_dvd_one hd, one_ne_zero, by simp⟩

private lemma isPadicInt_nat {p : ℕ} (hp : p.Prime) (n : ℕ) : IsPadicInt p (n : ℚ) :=
  ⟨(n : ℤ), 1, fun hd => hp.not_dvd_one hd, one_ne_zero, by simp⟩

private lemma isPadicInt_zero {p : ℕ} (hp : p.Prime) : IsPadicInt p 0 := by
  simpa using isPadicInt_int hp 0

private lemma isPadicInt_one {p : ℕ} (hp : p.Prime) : IsPadicInt p 1 := by
  simpa using isPadicInt_int hp 1

private lemma isPadicInt_neg {p : ℕ} {q : ℚ} (hq : IsPadicInt p q) : IsPadicInt p (-q) := by
  rcases hq with ⟨a, b, hnd, hb, rfl⟩
  exact ⟨-a, b, hnd, hb, by push_cast; ring⟩

private lemma isPadicInt_add {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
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

private lemma isPadicInt_mul {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h1 : IsPadicInt p q₁) (h2 : IsPadicInt p q₂) : IsPadicInt p (q₁ * q₂) := by
  rcases h1 with ⟨a₁, b₁, hnd1, hb1, rfl⟩
  rcases h2 with ⟨a₂, b₂, hnd2, hb2, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, fun hd => (hp.dvd_mul.mp hd).elim hnd1 hnd2,
    mul_ne_zero hb1 hb2, ?_⟩
  push_cast
  ring

private lemma isPadicInt_pow {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : IsPadicInt p q) (n : ℕ) :
    IsPadicInt p (q ^ n) := by
  induction n with
  | zero => simpa using isPadicInt_one hp
  | succ n ih => rw [pow_succ]; exact isPadicInt_mul hp ih hq

private lemma isPadicInt_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ x ∈ s, IsPadicInt p (f x)) : IsPadicInt p (∑ x ∈ s, f x) := by
  induction s using Finset.induction with
  | empty => simpa using isPadicInt_zero hp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPadicInt_add hp (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma isPadicInt_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ x ∈ s, IsPadicInt p (f x)) : IsPadicInt p (∏ x ∈ s, f x) := by
  induction s using Finset.induction with
  | empty => simpa using isPadicInt_one hp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isPadicInt_mul hp (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma isPadicInt_det {n : ℕ} {p : ℕ} (hp : p.Prime) (M : Matrix (Fin n) (Fin n) ℚ)
    (hM : ∀ i j, IsPadicInt p (M i j)) : IsPadicInt p M.det := by
  rw [Matrix.det_apply']
  refine isPadicInt_sum hp Finset.univ _ fun σ _ => ?_
  refine isPadicInt_mul hp (isPadicInt_int hp (Equiv.Perm.sign σ : ℤ)) ?_
  exact isPadicInt_prod hp Finset.univ _ fun i _ => hM (σ i) i

private lemma isPadicInt_inv_nat {p b : ℕ} (_hp : p.Prime) (hnd : ¬ (p ∣ b)) (hb : b ≠ 0) :
    IsPadicInt p ((b : ℚ)⁻¹) :=
  ⟨1, b, hnd, hb, by simp⟩

private lemma isPadicInt_zpow_nat {p a : ℕ} (hp : p.Prime) (hnd : ¬ (p ∣ a)) (ha : a ≠ 0) (z : ℤ) :
    IsPadicInt p ((a : ℚ) ^ z) := by
  cases z with
  | ofNat n =>
    simpa using isPadicInt_pow hp (isPadicInt_nat hp a) n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact isPadicInt_pow hp (isPadicInt_inv_nat hp hnd ha) (n + 1)

private lemma padic_congr_one_mul {p E : ℕ} (hp : p.Prime) {x y : ℚ}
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

private lemma padic_congr_one_zpow {p E : ℕ} (hp : p.Prime) {x : ℚ}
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
private noncomputable def binomPoly (k : ℕ) : ℚ[X] :=
  C ((k.factorial : ℚ)⁻¹) * ∏ i ∈ Finset.range k, (X - C (i : ℚ))

private lemma binomPoly_natDegree (k : ℕ) : (binomPoly k).natDegree = k := by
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

private lemma binomPoly_coeff_self (k : ℕ) :
    (binomPoly k).coeff k = (k.factorial : ℚ)⁻¹ := by
  calc (binomPoly k).coeff k
      = (binomPoly k).coeff (binomPoly k).natDegree := by rw [binomPoly_natDegree]
    _ = (binomPoly k).leadingCoeff := coeff_natDegree
    _ = (k.factorial : ℚ)⁻¹ := binomPoly_leadingCoeff k

private lemma eval_binomPoly_nat (x k : ℕ) :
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

private lemma binom_product_basis_expansion (k r s : ℕ) :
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

private lemma det_updateCol_finset_sum {n : ℕ} {R : Type*} [CommRing R] {ι : Type*}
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

private lemma card_sum_ge_tri (S : Finset ℕ) (hpos : ∀ x ∈ S, 1 ≤ x) :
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

private lemma tri_plus_rem_ge_tri {t M E : ℕ} (ht : t ≤ M) (hME : M ≤ E) :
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

private lemma det_expand_over_finset {N : ℕ} (T : Finset (Fin N))
    (opt : Fin N → Finset (Option (ℕ × ℕ)))
    (c : Fin N → Option (ℕ × ℕ) → ℚ) (v : Fin N → Option (ℕ × ℕ) → Fin N → ℚ)
    (A : Matrix (Fin N) (Fin N) ℚ)
    (hA : ∀ j ∈ T, (fun idx => A idx j) = ∑ o ∈ opt j, c j o • v j o) :
    A.det = ∑ f ∈ Fintype.piFinset (fun j => if j ∈ T then opt j else {none}),
      (∏ j ∈ T, c j (f j)) *
        (Matrix.of fun idx j => if j ∈ T then v j (f j) idx else A idx j).det := by
  induction T using Finset.induction generalizing A with
  | empty =>
    have hset : Fintype.piFinset (fun j : Fin N => if j ∈ (∅ : Finset (Fin N)) then opt j else {none}) =
        {fun _ => none} := by
      ext f
      simp only [Finset.notMem_empty, ↓reduceIte, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h j => congrFun h j⟩
    rw [hset, Finset.sum_singleton]
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.prod_empty, one_mul]
    rfl
  | @insert a s ha ih =>
    have hAa : A = A.updateCol a (∑ o ∈ opt a, c a o • v a o) := by
      ext idx j
      by_cases hj : j = a
      · subst hj
        rw [Matrix.updateCol_self]
        exact congrFun (hA j (Finset.mem_insert_self j s)) idx
      · rw [Matrix.updateCol_ne hj]
    conv_lhs => rw [hAa]
    rw [det_updateCol_finset_sum]
    have hsum_ih : ∀ o ∈ opt a,
        (A.updateCol a (v a o)).det =
          ∑ f ∈ Fintype.piFinset (fun j => if j ∈ s then opt j else {none}),
            (∏ j ∈ s, c j (f j)) *
              (Matrix.of fun idx j =>
                if j ∈ insert a s then v j (Function.update f a o j) idx else A idx j).det := by
      intro o _
      have hA_upd : ∀ j ∈ s, (fun idx => (A.updateCol a (v a o)) idx j) = ∑ o' ∈ opt j, c j o' • v j o' := by
        intro j hj
        have hja : j ≠ a := fun heq => ha (heq ▸ hj)
        ext idx
        rw [Matrix.updateCol_ne hja]
        exact congrFun (hA j (Finset.mem_insert_of_mem hj)) idx
      rw [ih (A.updateCol a (v a o)) hA_upd]
      refine Finset.sum_congr rfl fun f _ => ?_
      congr 2
      ext idx j
      by_cases hj_s : j ∈ s
      · have hja : j ≠ a := fun heq => ha (heq ▸ hj_s)
        simp [hj_s, Function.update_of_ne hja]
      · by_cases hja : j = a
        · subst hja
          simp [ha, Function.update_self, Matrix.updateCol_self]
        · simp [Finset.mem_insert, hj_s, hja]
    calc ∑ o ∈ opt a, c a o * (A.updateCol a (v a o)).det
        = ∑ o ∈ opt a, c a o *
            ∑ f ∈ Fintype.piFinset (fun j => if j ∈ s then opt j else {none}),
              (∏ j ∈ s, c j (f j)) *
                (Matrix.of fun idx j =>
                  if j ∈ insert a s then v j (Function.update f a o j) idx else A idx j).det := by
          refine Finset.sum_congr rfl fun o ho => by rw [hsum_ih o ho]
      _ = ∑ o ∈ opt a, ∑ f ∈ Fintype.piFinset (fun j => if j ∈ s then opt j else {none}),
            (∏ j ∈ insert a s, c j (Function.update f a o j)) *
              (Matrix.of fun idx j =>
                if j ∈ insert a s then v j (Function.update f a o j) idx else A idx j).det := by
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.prod_insert ha, Function.update_self]
          have hprod : ∏ j ∈ s, c j (Function.update f a o j) = ∏ j ∈ s, c j (f j) :=
            Finset.prod_congr rfl fun j hj => by
              have hja : j ≠ a := fun h => ha (h ▸ hj)
              rw [Function.update_of_ne hja]
          rw [hprod, mul_assoc]
      _ = ∑ p ∈ (opt a) ×ˢ Fintype.piFinset (fun j => if j ∈ s then opt j else {none}),
            (∏ j ∈ insert a s, c j (Function.update p.2 a p.1 j)) *
              (Matrix.of fun idx j =>
                if j ∈ insert a s then v j (Function.update p.2 a p.1 j) idx else A idx j).det := by
          rw [Finset.sum_product]
      _ = ∑ g ∈ Fintype.piFinset (fun j => if j ∈ insert a s then opt j else {none}),
            (∏ j ∈ insert a s, c j (g j)) *
              (Matrix.of fun idx j => if j ∈ insert a s then v j (g j) idx else A idx j).det := by
          refine Finset.sum_bij (fun p _ => Function.update p.2 a p.1) ?_ ?_ ?_ ?_
          · intro ⟨o, f⟩ hof
            rw [Finset.mem_product, Fintype.mem_piFinset] at hof
            rw [Fintype.mem_piFinset]
            intro j
            by_cases hja : j = a
            · subst hja; simp [Function.update_self, hof.1]
            · have h2 := hof.2 j
              rw [Function.update_of_ne hja]
              simp only [Finset.mem_insert, hja, false_or] at h2 ⊢
              exact h2
          · intro ⟨o₁, f₁⟩ h1 ⟨o₂, f₂⟩ h2 heq
            rw [Finset.mem_product, Fintype.mem_piFinset] at h1 h2
            have ho : o₁ = o₂ := by
              have := congrFun heq a
              simpa [Function.update_self] using this
            have hf : f₁ = f₂ := by
              funext j
              by_cases hja : j = a
              · subst hja
                have h1a := h1.2 j
                have h2a := h2.2 j
                simp only [ha, ↓reduceIte, Finset.mem_singleton] at h1a h2a
                rw [h1a, h2a]
              · have := congrFun heq j
                rw [Function.update_of_ne hja, Function.update_of_ne hja] at this
                exact this
            exact Prod.ext ho hf
          · intro g hg
            rw [Fintype.mem_piFinset] at hg
            refine ⟨(g a, Function.update g a none), ?_, ?_⟩
            · rw [Finset.mem_product, Fintype.mem_piFinset]
              refine ⟨by simpa [Finset.mem_insert_self] using hg a, fun j => ?_⟩
              by_cases hja : j = a
              · subst hja; simp [ha, Function.update_self]
              · have hgj := hg j
                simp only [Finset.mem_insert, hja, false_or] at hgj
                simp only [Function.update_of_ne hja]
                exact hgj
            · ext j
              by_cases hja : j = a
              · subst hja; simp [Function.update_self]
              · simp [Function.update_of_ne hja]
          · intro _ _; rfl

/-- **Principal Declaration 3 (`laurent_padic_interp_matrix_valuation_lower_bound`):**
For prime `5 <= p`, coprime `S, A >= 1`, `3^A < 2^S`, `1 <= K`, `2 <= R`,
`K * (R - 1) <= E <= padicValNat p (2^((p-1)*S) - 3^((p-1)*A))`, and non-vanishing
`laurentInterpMatrix S A (p - 1) K R rows`, proves
`K * (R - 1) * (K * (R - 1) + 1) / 2 <= padicValNat p (laurentInterpMatrix S A (p - 1) K R rows).det.natAbs`. -/
theorem laurent_padic_interp_matrix_valuation_lower_bound
    (p S A K R E : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcop : Nat.Coprime S A) (_hS : 1 ≤ S) (_hA : 1 ≤ A) (hlt : 3 ^ A < 2 ^ S)
    (hK : 1 ≤ K) (hR : 2 ≤ R)
    (hE_le : E ≤ padicValNat p (2 ^ ((p - 1) * S) - 3 ^ ((p - 1) * A)))
    (hKR_le : K * (R - 1) ≤ E)
    (rows : Fin (K * R) → ℕ × ℕ)
    (hdet : (laurentInterpMatrix S A (p - 1) K R rows).det ≠ 0) :
    K * (R - 1) * (K * (R - 1) + 1) / 2 ≤
      padicValNat p (laurentInterpMatrix S A (p - 1) K R rows).det.natAbs := by
  set d := p - 1
  let N := K * R
  set M_cnt := K * (R - 1)
  have hR_pos : 0 < R := by omega
  have hp_pos : 0 < p := hp.pos
  have h2nd : ¬ (p ∣ 2) := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have h3nd : ¬ (p ∣ 3) := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hu1_nd : ¬ (p ∣ 2 ^ d) := not_prime_dvd_two_pow hp hp5
  have hu2_nd : ¬ (p ∣ 3 ^ d) := not_prime_dvd_three_pow hp hp5
  let u₁ : ℚ := ((2 ^ d : ℕ) : ℚ)
  let u₂ : ℚ := ((3 ^ d : ℕ) : ℚ)
  have hu1_ne : u₁ ≠ 0 := by positivity
  have hu2_ne : u₂ ≠ 0 := by positivity
  -- Bezout a₀ * A + b₀ * S = 1
  have hcopZ : IsCoprime (A : ℤ) (S : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop.symm
  obtain ⟨a₀, b₀, hbez⟩ := hcopZ
  -- γ = u₁^a₀ * u₂^b₀ ≡ 1 (mod p)
  let γ : ℚ := u₁ ^ a₀ * u₂ ^ b₀
  have h2pow_ne : 2 ^ d ≠ 0 := pow_ne_zero d (by decide)
  have h3pow_ne : 3 ^ d ≠ 0 := pow_ne_zero d (by decide)
  have hγ_int : IsPadicInt p γ :=
    isPadicInt_mul hp (isPadicInt_zpow_nat hp hu1_nd h2pow_ne a₀)
      (isPadicInt_zpow_nat hp hu2_nd h3pow_ne b₀)
  have hu1_congr : ∃ w, IsPadicInt p w ∧ u₁ - 1 = (p : ℚ) ^ 1 * w := by
    have h2f := zmod_pow_pred_eq_one hp h2nd
    have hdvd : p ∣ (2 ^ d - 1) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      exact sub_eq_zero.mpr h2f
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨(m : ℚ), isPadicInt_nat hp m, ?_⟩
    have h1le : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have hmZ : ((2 ^ d : ℕ) : ℤ) - 1 = (p : ℤ) * (m : ℤ) := by
      have hm' := congrArg (Nat.cast (R := ℤ)) hm
      rw [Int.ofNat_sub h1le] at hm'
      simpa using hm'
    have hm' : ((2 ^ d : ℕ) : ℚ) - 1 = (p : ℚ) * (m : ℚ) := by exact_mod_cast hmZ
    simpa [u₁, pow_one] using hm'
  have hu2_congr : ∃ w, IsPadicInt p w ∧ u₂ - 1 = (p : ℚ) ^ 1 * w := by
    have h3f := zmod_pow_pred_eq_one hp h3nd
    have hdvd : p ∣ (3 ^ d - 1) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      exact sub_eq_zero.mpr h3f
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨(m : ℚ), isPadicInt_nat hp m, ?_⟩
    have h1le : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by decide)
    have hmZ : ((3 ^ d : ℕ) : ℤ) - 1 = (p : ℤ) * (m : ℤ) := by
      have hm' := congrArg (Nat.cast (R := ℤ)) hm
      rw [Int.ofNat_sub h1le] at hm'
      simpa using hm'
    have hm' : ((3 ^ d : ℕ) : ℚ) - 1 = (p : ℚ) * (m : ℚ) := by exact_mod_cast hmZ
    simpa [u₂, pow_one] using hm'
  have hγ_congr : ∃ w₀, IsPadicInt p w₀ ∧ γ - 1 = (p : ℚ) * w₀ := by
    have ha := padic_congr_one_zpow hp (isPadicInt_nat hp (2 ^ d))
      (isPadicInt_inv_nat hp hu1_nd h2pow_ne) hu1_ne hu1_congr a₀
    have hb := padic_congr_one_zpow hp (isPadicInt_nat hp (3 ^ d))
      (isPadicInt_inv_nat hp hu2_nd h3pow_ne) hu2_ne hu2_congr b₀
    have hmul := padic_congr_one_mul hp
      (isPadicInt_zpow_nat hp hu2_nd h3pow_ne b₀) ha hb
    rcases hmul with ⟨w₀, hw₀, heq⟩
    exact ⟨w₀, hw₀, by simpa only [γ, pow_one] using heq⟩
  rcases hγ_congr with ⟨w₀, hw₀, hγ_eq⟩
  have hγ_add : γ = 1 + (p : ℚ) * w₀ := by linarith
  -- t = u₁^S / u₂^A ≡ 1 (mod p^E)
  let t : ℚ := u₁ ^ S * (u₂ ^ A)⁻¹
  have ht_int : IsPadicInt p t := by
    dsimp [t]
    rw [← inv_pow]
    exact isPadicInt_mul hp (isPadicInt_pow hp (isPadicInt_nat hp (2 ^ d)) S)
      (isPadicInt_pow hp (isPadicInt_inv_nat hp hu2_nd h3pow_ne) A)
  have ht_inv_int : IsPadicInt p t⁻¹ := by
    have : t⁻¹ = u₂ ^ A * (u₁ ^ S)⁻¹ := by
      dsimp [t]; field_simp [pow_ne_zero S hu1_ne, pow_ne_zero A hu2_ne]
    rw [this, ← inv_pow]
    exact isPadicInt_mul hp (isPadicInt_pow hp (isPadicInt_nat hp (3 ^ d)) A)
      (isPadicInt_pow hp (isPadicInt_inv_nat hp hu1_nd h2pow_ne) S)
  have ht_ne : t ≠ 0 := by positivity
  have ht_congr : ∃ w, IsPadicInt p w ∧ t - 1 = (p : ℚ) ^ E * w := by
    have hlt_pow : 3 ^ (d * A) < 2 ^ (d * S) := by
      rw [Nat.mul_comm d A, Nat.mul_comm d S, pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left hlt (by omega)
    have hdiff_dvd : p ^ E ∣ (2 ^ (d * S) - 3 ^ (d * A)) := by
      have hsub_pos : 2 ^ (d * S) - 3 ^ (d * A) ≠ 0 := by omega
      have : Fact p.Prime := ⟨hp⟩
      rw [Nat.padicValNat_def] at hE_le
      exact (multiplicity_dvd_iff_le hsub_pos).mpr hE_le
    obtain ⟨m, hm⟩ := hdiff_dvd
    have hsubQ : u₁ ^ S - u₂ ^ A = (p : ℚ) ^ E * (m : ℚ) := by
      have hmZ : ((2 ^ (d * S) : ℕ) : ℤ) - ((3 ^ (d * A) : ℕ) : ℤ) = (p : ℤ) ^ E * (m : ℤ) := by
        have hm' := congrArg (Nat.cast (R := ℤ)) hm
        rw [Int.ofNat_sub hlt_pow.le] at hm'
        simpa using hm'
      have hmQ : ((2 ^ (d * S) : ℕ) : ℚ) - ((3 ^ (d * A) : ℕ) : ℚ) = (p : ℚ) ^ E * (m : ℚ) := by
        exact_mod_cast hmZ
      simpa [u₁, u₂, ← pow_mul] using hmQ
    refine ⟨(m : ℚ) * (u₂ ^ A)⁻¹, ?_, ?_⟩
    · rw [← inv_pow]
      exact isPadicInt_mul hp (isPadicInt_nat hp m)
        (isPadicInt_pow hp (isPadicInt_inv_nat hp hu2_nd h3pow_ne) A)
    · have ht1 : t - 1 = (u₁ ^ S - u₂ ^ A) * (u₂ ^ A)⁻¹ := by
        dsimp [t]; field_simp [pow_ne_zero A hu2_ne]
      rw [ht1, hsubQ]
      ring
  -- Relation: (u₁^i * u₂^j)^r = γ^(r * (i*A + j*S)) * t^(r * (i*b₀ - j*a₀))
  have hpow_rel : ∀ i j r : ℕ,
      (u₁ ^ i * u₂ ^ j) ^ r =
        γ ^ (r * (i * A + j * S)) * t ^ ((r : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀)) := by
    intro i j r
    have hbase : u₁ ^ i * u₂ ^ j =
        γ ^ (i * A + j * S) * t ^ ((i : ℤ) * b₀ - (j : ℤ) * a₀) := by
      have hγ_zpow : γ ^ ((i * A + j * S : ℕ) : ℤ) =
          u₁ ^ (a₀ * ((i * A + j * S : ℕ) : ℤ)) * u₂ ^ (b₀ * ((i * A + j * S : ℕ) : ℤ)) := by
        dsimp [γ]
        rw [mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul]
      have ht_zpow : t ^ ((i : ℤ) * b₀ - (j : ℤ) * a₀) =
          u₁ ^ ((S : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀)) *
            u₂ ^ (-(A : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀)) := by
        have ht' : t = u₁ ^ (S : ℤ) * u₂ ^ (-(A : ℤ)) := by
          dsimp [t]; rw [zpow_natCast, _root_.zpow_neg, zpow_natCast]
        rw [ht', mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul]
      rw [← zpow_natCast γ, hγ_zpow, ht_zpow]
      have hexp1 : a₀ * ((i * A + j * S : ℕ) : ℤ) + (S : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀) = (i : ℤ) := by
        push_cast
        calc a₀ * ((i : ℤ) * A + (j : ℤ) * S) + S * ((i : ℤ) * b₀ - (j : ℤ) * a₀)
            = (i : ℤ) * (a₀ * A + b₀ * S) := by ring
          _ = (i : ℤ) * 1 := by rw [hbez]
          _ = (i : ℤ) := mul_one _
      have hexp2 : b₀ * ((i * A + j * S : ℕ) : ℤ) + (-(A : ℤ)) * ((i : ℤ) * b₀ - (j : ℤ) * a₀) = (j : ℤ) := by
        push_cast
        calc b₀ * ((i : ℤ) * A + (j : ℤ) * S) + (-A) * ((i : ℤ) * b₀ - (j : ℤ) * a₀)
            = (j : ℤ) * (a₀ * A + b₀ * S) := by ring
          _ = (j : ℤ) * 1 := by rw [hbez]
          _ = (j : ℤ) := mul_one _
      calc u₁ ^ i * u₂ ^ j
          = u₁ ^ (i : ℤ) * u₂ ^ (j : ℤ) := by rw [zpow_natCast, zpow_natCast]
        _ = (u₁ ^ (a₀ * ((i * A + j * S : ℕ) : ℤ)) * u₁ ^ ((S : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀))) *
              (u₂ ^ (b₀ * ((i * A + j * S : ℕ) : ℤ)) * u₂ ^ (-(A : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀))) := by
            rw [← zpow_add₀ hu1_ne, ← zpow_add₀ hu2_ne, hexp1, hexp2]
        _ = (u₁ ^ (a₀ * ((i * A + j * S : ℕ) : ℤ)) * u₂ ^ (b₀ * ((i * A + j * S : ℕ) : ℤ))) *
              (u₁ ^ ((S : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀)) *
                u₂ ^ (-(A : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀))) := by ring
    rw [hbase, mul_pow, ← pow_mul, ← zpow_natCast (t ^ _), ← _root_.zpow_mul, mul_comm _ (r : ℤ)]
    congr 2
    ring
  -- Basis vectors and matrix over Q
  let xRow : Fin N → ℕ := fun idx => (rows idx).1 * A + (rows idx).2 * S
  let basisVec : ℕ → Fin N → ℚ := fun m idx => ((xRow idx).choose m : ℚ)
  let M_Q : Matrix (Fin N) (Fin N) ℚ :=
    (laurentInterpMatrix S A d K R rows).map (Int.castRingHom ℚ)
  have hM_Q_det : M_Q.det = ((laurentInterpMatrix S A d K R rows).det : ℚ) := by
    simpa [M_Q] using ((Int.castRingHom ℚ).map_det (laurentInterpMatrix S A d K R rows)).symm
  let C₀ : Finset (Fin N) := Finset.univ.filter fun col => col.val % R = 0
  let C₁ : Finset (Fin N) := Finset.univ.filter fun col => col.val % R ≠ 0
  have hdisj : Disjoint C₀ C₁ := by
    rw [Finset.disjoint_left]
    intro col h0 h1
    simp only [C₀, C₁, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact h1 h0
  have hC1_card : C₁.card = M_cnt := by
    have hC0_card : C₀.card = K := by
      have hbij : C₀ = Finset.image (fun k : Fin K => ⟨k.val * R, by
          have hk : k.val < K := k.isLt
          have hlt_mul : k.val * R < K * R := Nat.mul_lt_mul_of_pos_right hk hR_pos
          exact hlt_mul⟩) Finset.univ := by
        ext col
        simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        constructor
        · intro hmod
          have hdiv : col.val / R < K := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact col.isLt)
          refine ⟨⟨col.val / R, hdiv⟩, ?_⟩
          have hdm := Nat.div_add_mod col.val R
          rw [hmod, add_zero, mul_comm] at hdm
          exact hdm
        · rintro ⟨k, hk⟩
          rw [← hk, Nat.mul_mod_left]
      rw [hbij, Finset.card_image_of_injective _ fun k₁ k₂ heq => by
        have := congrArg Fin.val heq
        dsimp at this
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hR_pos this)]
      simp
    have hunion : C₀ ∪ C₁ = Finset.univ := by
      ext col
      simp only [C₀, C₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hsum_card := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hC0_card] at hsum_card
    have hN_eq : N = K + K * (R - 1) := by
      dsimp [N]
      rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ R) with ⟨R', rfl⟩
      simp [Nat.mul_add]
      ring
    omega
  -- Column expansion for C₁
  have hcol_binom : ∀ k r s : ℕ, ∃ c : ℕ → ℤ, ∀ x : ℕ,
      ((x.choose k * (r * x).choose s : ℕ) : ℚ) =
        ∑ m ∈ Finset.range (k + s + 1), (c m : ℚ) * (x.choose m : ℚ) := by
    intro k r s
    obtain ⟨c, hc⟩ := binom_product_basis_expansion k r s
    refine ⟨c, fun x => ?_⟩
    have := congrArg (Int.cast (R := ℚ)) (hc x)
    simpa using this
  let cExp : ℕ → ℕ → ℕ → ℕ → ℤ :=
    fun k r s => Classical.choose (hcol_binom k r s)
  have hcExp_spec : ∀ k r s x : ℕ,
      ((x.choose k * (r * x).choose s : ℕ) : ℚ) =
        ∑ m ∈ Finset.range (k + s + 1), (cExp k r s m : ℚ) * (x.choose m : ℚ) :=
    fun k r s x => Classical.choose_spec (hcol_binom k r s) x
  -- Construct remVec, opt, termCoeff, termVec
  let remVec : Fin N → Fin N → ℚ := fun col idx =>
    let i := (rows idx).1
    let j := (rows idx).2
    let k := col.val / R
    let r := col.val % R
    let x := xRow idx
    let ξt := Classical.choose (padic_congr_one_zpow hp ht_int ht_inv_int ht_ne ht_congr
      ((r : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀)))
    let rem_binom := ∑ s ∈ Finset.Ico E (r * x + 1),
      ((r * x).choose s : ℚ) * (p : ℚ) ^ (s - E) * w₀ ^ s
    ((x.choose k : ℚ) * (rem_binom + γ ^ (r * x) * ξt))
  have hremVec_int : ∀ col idx, IsPadicInt p (remVec col idx) := by
    intro col idx
    dsimp only [remVec]
    refine isPadicInt_mul hp (isPadicInt_nat hp _) (isPadicInt_add hp ?_ ?_)
    · refine isPadicInt_sum hp _ _ fun s _ => ?_
      exact isPadicInt_mul hp (isPadicInt_mul hp (isPadicInt_nat hp _)
        (isPadicInt_pow hp (isPadicInt_nat hp p) _)) (isPadicInt_pow hp hw₀ s)
    · have hξt := (Classical.choose_spec (padic_congr_one_zpow hp ht_int ht_inv_int ht_ne ht_congr
        ((col.val % R : ℤ) * (((rows idx).1 : ℤ) * b₀ - ((rows idx).2 : ℤ) * a₀)))).1
      exact isPadicInt_mul hp (isPadicInt_pow hp hγ_int _) hξt
  let sPairs : Fin N → Finset (ℕ × ℕ) := fun col =>
    (Finset.range E).biUnion fun s =>
      (Finset.range (col.val / R + s + 1)).image fun m => (s, m)
  let opt : Fin N → Finset (Option (ℕ × ℕ)) := fun col =>
    if col ∈ C₁ then insert none ((sPairs col).image some) else {none}
  let termCoeff : Fin N → Option (ℕ × ℕ) → ℚ := fun col o =>
    match o with
    | none => (p : ℚ) ^ E
    | some sm => (p : ℚ) ^ sm.1 * w₀ ^ sm.1 * (cExp (col.val / R) (col.val % R) sm.1 sm.2 : ℚ)
  let termVec : Fin N → Option (ℕ × ℕ) → Fin N → ℚ := fun col o =>
    match o with
    | none => remVec col
    | some sm => basisVec sm.2
  have hM_Q_expand : ∀ col ∈ C₁, (fun idx => M_Q idx col) =
      ∑ o ∈ opt col, termCoeff col o • termVec col o := by
    intro col hcol
    ext idx
    simp only [opt, hcol, ↓reduceIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_insert (by simp)]
    have hinj : Function.Injective (some : ℕ × ℕ → Option (ℕ × ℕ)) := Option.some_injective _
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have hM_entry : M_Q idx col =
        ((xRow idx).choose (col.val / R) : ℚ) * (u₁ ^ (rows idx).1 * u₂ ^ (rows idx).2) ^ (col.val % R) := by
      simp only [M_Q, Matrix.map_apply, Int.coe_castRingHom, laurentInterpMatrix, Matrix.of_apply,
        Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_mul, u₁, u₂, xRow, d]
      rw [pow_mul, pow_mul]
      push_cast
      rfl
    set x := xRow idx
    set k := col.val / R
    set r := col.val % R
    set ξt := Classical.choose (padic_congr_one_zpow hp ht_int ht_inv_int ht_ne ht_congr
      ((r : ℤ) * (((rows idx).1 : ℤ) * b₀ - ((rows idx).2 : ℤ) * a₀)))
    have hξ := (Classical.choose_spec (padic_congr_one_zpow hp ht_int ht_inv_int ht_ne ht_congr
      ((r : ℤ) * (((rows idx).1 : ℤ) * b₀ - ((rows idx).2 : ℤ) * a₀)))).2
    have ht_eq : t ^ ((r : ℤ) * (((rows idx).1 : ℤ) * b₀ - ((rows idx).2 : ℤ) * a₀)) =
        1 + (p : ℚ) ^ E * ξt := by
      linarith
    rw [hM_entry, hpow_rel (rows idx).1 (rows idx).2 r, ht_eq]
    have hγ_binom : γ ^ (r * x) =
        (∑ s ∈ Finset.range E, ((r * x).choose s : ℚ) * ((p : ℚ) * w₀) ^ s) +
          (p : ℚ) ^ E * ∑ s ∈ Finset.Ico E (r * x + 1),
            ((r * x).choose s : ℚ) * (p : ℚ) ^ (s - E) * w₀ ^ s := by
      rw [hγ_add, add_pow]
      have hbin : (∑ s ∈ Finset.range (r * x + 1),
          ((1 : ℚ) ^ s * ((p : ℚ) * w₀) ^ (r * x - s) * ((r * x).choose s : ℚ))) =
          ∑ s ∈ Finset.range (r * x + 1), ((r * x).choose s : ℚ) * ((p : ℚ) * w₀) ^ s := by
        rw [← Finset.sum_range_reflect (fun s => ((r * x).choose s : ℚ) * ((p : ℚ) * w₀) ^ s) (r * x + 1)]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs_le : s ≤ r * x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [one_pow, one_mul, Nat.add_sub_cancel, Nat.choose_symm hs_le]
        ring
      rw [hbin]
      rcases le_or_gt E (r * x + 1) with hE_le_rx | hrx_lt_E
      · have hsplit := Finset.sum_range_add_sum_Ico
          (fun s => ((r * x).choose s : ℚ) * ((p : ℚ) * w₀) ^ s) hE_le_rx
        rw [← hsplit, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s hs => ?_
        have hEs : E ≤ s := (Finset.mem_Ico.mp hs).1
        rw [mul_pow, show (p : ℚ) ^ s = (p : ℚ) ^ E * (p : ℚ) ^ (s - E) by
          rw [← pow_add, Nat.add_sub_cancel' hEs]]
        ring
      · have hIco_empty : Finset.Ico E (r * x + 1) = ∅ := Finset.Ico_eq_empty_of_le hrx_lt_E.le
        rw [hIco_empty, Finset.sum_empty, mul_zero, add_zero]
        refine Finset.sum_subset (Finset.range_mono (by omega : r * x + 1 ≤ E)) fun s hs hsn => ?_
        rw [Finset.mem_range] at hsn
        rw [Nat.choose_eq_zero_of_lt (by omega : r * x < s), Nat.cast_zero, zero_mul]
    have hfirst_sum :
        ((x.choose k : ℚ) * ∑ s ∈ Finset.range E, ((r * x).choose s : ℚ) * ((p : ℚ) * w₀) ^ s) =
          ∑ sm ∈ sPairs col, termCoeff col (some sm) * termVec col (some sm) idx := by
      rw [Finset.mul_sum]
      have hdisj_bi : ∀ s₁ ∈ Finset.range E, ∀ s₂ ∈ Finset.range E, s₁ ≠ s₂ →
          Disjoint ((Finset.range (k + s₁ + 1)).image fun m => (s₁, m))
            ((Finset.range (k + s₂ + 1)).image fun m => (s₂, m)) := by
        intro s₁ _ s₂ _ hne
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ ha hb
        simp only [Finset.mem_image, Prod.mk.injEq] at ha hb
        rcases ha with ⟨_, _, ha_eq, _⟩
        rcases hb with ⟨_, _, hb_eq, _⟩
        exact hne (ha_eq.trans hb_eq.symm)
      dsimp only [sPairs]
      rw [Finset.sum_biUnion (fun s₁ hs₁ s₂ hs₂ hne => hdisj_bi s₁ hs₁ s₂ hs₂ hne)]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hinj_m : Function.Injective (fun m : ℕ => (s, m)) := fun m₁ m₂ h => (Prod.mk.inj h).2
      rw [Finset.sum_image (fun m₁ _ m₂ _ h => hinj_m h)]
      have hce := hcExp_spec k r s x
      calc (x.choose k : ℚ) * (((r * x).choose s : ℚ) * ((p : ℚ) * w₀) ^ s)
          = ((x.choose k * (r * x).choose s : ℕ) : ℚ) * ((p : ℚ) * w₀) ^ s := by push_cast; ring
        _ = (∑ m ∈ Finset.range (k + s + 1), (cExp k r s m : ℚ) * (x.choose m : ℚ)) * ((p : ℚ) * w₀) ^ s := by
            rw [hce]
        _ = ∑ m ∈ Finset.range (k + s + 1),
              (p : ℚ) ^ s * w₀ ^ s * (cExp k r s m : ℚ) * (basisVec m idx) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [mul_pow]; dsimp [basisVec, xRow]; ring
    have hpart1 : (x.choose k : ℚ) * γ ^ (r * x) =
        ((x.choose k : ℚ) * ∑ s ∈ Finset.range E, ((r * x).choose s : ℚ) * ((p : ℚ) * w₀) ^ s) +
          (p : ℚ) ^ E * ((x.choose k : ℚ) *
            ∑ s ∈ Finset.Ico E (r * x + 1), ((r * x).choose s : ℚ) * (p : ℚ) ^ (s - E) * w₀ ^ s) := by
      conv_lhs => rw [hγ_binom]
      ring
    calc (x.choose k : ℚ) * (γ ^ (r * x) * (1 + (p : ℚ) ^ E * ξt))
        = (x.choose k : ℚ) * γ ^ (r * x) + (p : ℚ) ^ E * ((x.choose k : ℚ) * (γ ^ (r * x) * ξt)) := by ring
      _ = ((x.choose k : ℚ) * ∑ s ∈ Finset.range E, ((r * x).choose s : ℚ) * ((p : ℚ) * w₀) ^ s) +
            (p : ℚ) ^ E * remVec col idx := by
          rw [hpart1]
          dsimp [remVec, x, k, r, ξt, xRow]
          ring
      _ = termCoeff col none * termVec col none idx +
            ∑ sm ∈ sPairs col, termCoeff col (some sm) * termVec col (some sm) idx := by
          rw [hfirst_sum]
          dsimp [termCoeff, termVec]
          ring
  -- Apply det_expand_over_finset on C₁
  have hdet_exp := det_expand_over_finset C₁ opt termCoeff termVec M_Q hM_Q_expand
  -- Show each summand is (p : Q)^(M_cnt * (M_cnt + 1) / 2) * y_f with IsPadicInt p y_f
  let targetVal := M_cnt * (M_cnt + 1) / 2
  have hterm_padic : ∀ f ∈ Fintype.piFinset (fun j => if j ∈ C₁ then opt j else {none}),
      ∃ yf : ℚ, IsPadicInt p yf ∧
        (∏ j ∈ C₁, termCoeff j (f j)) *
          (Matrix.of fun idx j => if j ∈ C₁ then termVec j (f j) idx else M_Q idx j).det =
          (p : ℚ) ^ targetVal * yf := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    let Mf : Matrix (Fin N) (Fin N) ℚ :=
      Matrix.of fun idx j => if j ∈ C₁ then termVec j (f j) idx else M_Q idx j
    have hMf_int : IsPadicInt p Mf.det := by
      refine isPadicInt_det hp Mf fun idx col => ?_
      dsimp only [Mf, Matrix.of_apply]
      by_cases hcol : col ∈ C₁
      · simp only [hcol, ↓reduceIte]
        cases hfcol : f col with
        | none => exact hremVec_int col idx
        | some sm => exact isPadicInt_nat hp _
      · simp only [hcol, ↓reduceIte]
        have hM_entry : M_Q idx col =
            (((xRow idx).choose (col.val / R) *
              ((2 ^ (d * (rows idx).1) * 3 ^ (d * (rows idx).2)) ^ (col.val % R)) : ℕ) : ℚ) := by
          simp [M_Q, laurentInterpMatrix, xRow]
        rw [hM_entry]
        exact isPadicInt_nat hp _
    by_cases hMf_zero : Mf.det = 0
    · refine ⟨0, isPadicInt_zero hp, ?_⟩
      dsimp only [Mf] at hMf_zero
      rw [hMf_zero, mul_zero, mul_zero]
    · -- Non-zero determinant forces all basis choices m in C₁ to be >= K and pairwise distinct!
      let J := C₁.filter fun col => (f col).isSome
      have hJ_sub : J ⊆ C₁ := Finset.filter_subset _ _
      have hf_some : ∀ col ∈ J, ∃ s m, f col = some (s, m) ∧ (s, m) ∈ sPairs col := by
        intro col hcol
        have hcol1 := hJ_sub hcol
        have hmem := hf col
        simp only [hcol1, ↓reduceIte, opt, Finset.mem_insert, Finset.mem_image] at hmem
        have his : (f col).isSome = true := (Finset.mem_filter.mp hcol).2
        rcases hmem with hnone | ⟨sm, hsm, heq⟩
        · simp [hnone] at his
        · exact ⟨sm.1, sm.2, heq.symm, hsm⟩
      let mOf : Fin N → ℕ := fun col => match f col with | none => 0 | some sm => sm.2
      let sOf : Fin N → ℕ := fun col => match f col with | none => 0 | some sm => sm.1
      have hm_ge_K : ∀ col ∈ J, K ≤ mOf col := by
        intro col hcol
        obtain ⟨s, m, hfeq, _⟩ := hf_some col hcol
        have hm_eq : mOf col = m := by simp [mOf, hfeq]
        rw [hm_eq]
        by_contra hltK
        push Not at hltK
        have hmK : m < K := by omega
        let col₀ : Fin N := ⟨m * R, Nat.mul_lt_mul_of_pos_right hmK hR_pos⟩
        have hcol₀_C0 : col₀ ∈ C₀ := by
          simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and, col₀, Nat.mul_mod_left]
        have hcol₀_not_C1 : col₀ ∉ C₁ := fun h => (Finset.disjoint_left.mp hdisj hcol₀_C0) h
        have hne_cols : col₀ ≠ col := fun heq => hcol₀_not_C1 (heq ▸ hJ_sub hcol)
        have hsame : ∀ idx, Mf idx col₀ = Mf idx col := by
          intro idx
          dsimp only [Mf, Matrix.of_apply]
          simp only [hcol₀_not_C1, ↓reduceIte, hJ_sub hcol]
          have hk0 : col₀.val / R = m := Nat.mul_div_left m hR_pos
          have hr0 : col₀.val % R = 0 := Nat.mul_mod_left m R
          have hM0 : M_Q idx col₀ = basisVec m idx := by
            simp [M_Q, laurentInterpMatrix, hk0, hr0, basisVec, xRow]
          rw [hM0]
          simp [termVec, hfeq]
        exact hMf_zero (Matrix.det_zero_of_column_eq hne_cols hsame)
      have hm_inj : ∀ col₁ ∈ J, ∀ col₂ ∈ J, mOf col₁ = mOf col₂ → col₁ = col₂ := by
        intro col₁ h1 col₂ h2 heq_m
        by_contra hne
        obtain ⟨s₁, m₁, hfeq1, _⟩ := hf_some col₁ h1
        obtain ⟨s₂, m₂, hfeq2, _⟩ := hf_some col₂ h2
        have hm1 : mOf col₁ = m₁ := by simp [mOf, hfeq1]
        have hm2 : mOf col₂ = m₂ := by simp [mOf, hfeq2]
        have hm12 : m₁ = m₂ := by omega
        have hsame : ∀ idx, Mf idx col₁ = Mf idx col₂ := by
          intro idx
          dsimp only [Mf, Matrix.of_apply]
          simp only [hJ_sub h1, hJ_sub h2, ↓reduceIte]
          simp [termVec, hfeq1, hfeq2, hm12]
        exact hMf_zero (Matrix.det_zero_of_column_eq hne hsame)
      have hs_ge_m : ∀ col ∈ J, mOf col - (K - 1) ≤ sOf col := by
        intro col hcol
        obtain ⟨s, m, hfeq, hsm⟩ := hf_some col hcol
        have hm_eq : mOf col = m := by simp [mOf, hfeq]
        have hs_eq : sOf col = s := by simp [sOf, hfeq]
        simp only [sPairs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq] at hsm
        rcases hsm with ⟨s', _, m', hm', heq_s, heq_m⟩
        have hcol_k : col.val / R ≤ K - 1 := by
          have := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R))
          omega
        omega
      -- Factor out p^s_j from J and p^E from C₁ \ J
      have hterm_J : ∀ col ∈ J, ∃ w : ℚ, IsPadicInt p w ∧
          termCoeff col (f col) = (p : ℚ) ^ (mOf col - (K - 1)) * w := by
        intro col hcol
        obtain ⟨s, m, hfeq, _⟩ := hf_some col hcol
        have hs_ge : mOf col - (K - 1) ≤ s := by simpa [sOf, hfeq] using hs_ge_m col hcol
        have hw : IsPadicInt p ((p : ℚ) ^ (s - (mOf col - (K - 1))) * w₀ ^ s *
            (cExp (col.val / R) (col.val % R) s m : ℚ)) :=
          isPadicInt_mul hp (isPadicInt_mul hp (isPadicInt_pow hp (isPadicInt_nat hp p) _)
            (isPadicInt_pow hp hw₀ s)) (isPadicInt_int hp _)
        refine ⟨_, hw, ?_⟩
        rw [hfeq]
        dsimp only [termCoeff]
        have hp_split : (p : ℚ) ^ s = (p : ℚ) ^ (mOf col - (K - 1)) * (p : ℚ) ^ (s - (mOf col - (K - 1))) := by
          rw [← pow_add, Nat.add_sub_cancel' hs_ge]
        rw [hp_split]
        ring
      have hterm_rem : ∀ col ∈ C₁ \ J, ∃ w : ℚ, IsPadicInt p w ∧
          termCoeff col (f col) = (p : ℚ) ^ E * w := by
        intro col hcol
        rw [Finset.mem_sdiff] at hcol
        have hf_none : f col = none := by
          by_cases his : (f col).isSome
          · exfalso; exact hcol.2 (Finset.mem_filter.mpr ⟨hcol.1, his⟩)
          · exact Option.not_isSome_iff_eq_none.mp his
        refine ⟨1, isPadicInt_one hp, ?_⟩
        simp [termCoeff, hf_none]
      -- Combine product over C₁ = J ∪ (C₁ \ J)
      let wJ : Fin N → ℚ := fun col =>
        if h : col ∈ J then Classical.choose (hterm_J col h)
        else if h2 : col ∈ C₁ \ J then Classical.choose (hterm_rem col h2)
        else 1
      have hwJ_int : ∀ col ∈ C₁, IsPadicInt p (wJ col) := by
        intro col hcol
        by_cases h1 : col ∈ J
        · simp only [wJ, h1, ↓reduceDIte]
          exact (Classical.choose_spec (hterm_J col h1)).1
        · have h2 : col ∈ C₁ \ J := Finset.mem_sdiff.mpr ⟨hcol, h1⟩
          simp only [wJ, h1, ↓reduceDIte, h2]
          exact (Classical.choose_spec (hterm_rem col h2)).1
      let expCol : Fin N → ℕ := fun col =>
        if col ∈ J then mOf col - (K - 1) else E
      have hprod_eq : ∏ col ∈ C₁, termCoeff col (f col) =
          (p : ℚ) ^ (∑ col ∈ C₁, expCol col) * ∏ col ∈ C₁, wJ col := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun col hcol => ?_
        by_cases h1 : col ∈ J
        · simp only [expCol, wJ, h1, ↓reduceIte, ↓reduceDIte]
          exact (Classical.choose_spec (hterm_J col h1)).2
        · have h2 : col ∈ C₁ \ J := Finset.mem_sdiff.mpr ⟨hcol, h1⟩
          simp only [expCol, wJ, h1, ↓reduceIte, ↓reduceDIte, h2]
          exact (Classical.choose_spec (hterm_rem col h2)).2
      -- Lower bound ∑ col ∈ C₁, expCol col ≥ targetVal
      have hexp_ge : targetVal ≤ ∑ col ∈ C₁, expCol col := by
        have hsplit_sum : ∑ col ∈ C₁, expCol col =
            (∑ col ∈ J, (mOf col - (K - 1))) + (C₁.card - J.card) * E := by
          have hpart : C₁ = J ∪ (C₁ \ J) := (Finset.union_sdiff_of_subset hJ_sub).symm
          have hdisjJ : Disjoint J (C₁ \ J) := disjoint_sdiff_self_right
          conv_lhs => rw [hpart, Finset.sum_union hdisjJ]
          have hsum1 : ∑ col ∈ J, expCol col = ∑ col ∈ J, (mOf col - (K - 1)) :=
            Finset.sum_congr rfl fun col hcol => by simp only [expCol, hcol, ↓reduceIte]
          have hsum2 : ∑ col ∈ C₁ \ J, expCol col = (C₁.card - J.card) * E := by
            have heq : ∑ col ∈ C₁ \ J, expCol col = ∑ _col ∈ C₁ \ J, E :=
              Finset.sum_congr rfl fun col hcol => by
                simp only [expCol, (Finset.mem_sdiff.mp hcol).2, ↓reduceIte]
            rw [heq, Finset.sum_const, Finset.card_sdiff_of_subset hJ_sub, smul_eq_mul]
          rw [hsum1, hsum2]
        let S_m := J.image (fun col => mOf col - (K - 1))
        have hSm_card : S_m.card = J.card := by
          refine Finset.card_image_of_injOn fun col₁ h1 col₂ h2 heq => ?_
          have hm1 := hm_ge_K col₁ h1
          have hm2 := hm_ge_K col₂ h2
          exact hm_inj col₁ h1 col₂ h2 (by omega)
        have hSm_pos : ∀ x ∈ S_m, 1 ≤ x := by
          intro x hx
          rw [Finset.mem_image] at hx
          rcases hx with ⟨col, hcol, rfl⟩
          have := hm_ge_K col hcol
          omega
        have htri := card_sum_ge_tri S_m hSm_pos
        rw [hSm_card] at htri
        have hsum_Sm : ∑ x ∈ S_m, x = ∑ col ∈ J, (mOf col - (K - 1)) := by
          refine Finset.sum_image fun col₁ h1 col₂ h2 heq => ?_
          have hm1 := hm_ge_K col₁ h1
          have hm2 := hm_ge_K col₂ h2
          exact hm_inj col₁ h1 col₂ h2 (by omega)
        rw [hsum_Sm] at htri
        have hJ_le : J.card ≤ C₁.card := Finset.card_le_card hJ_sub
        have hrem_tri := tri_plus_rem_ge_tri (t := J.card) (M := M_cnt) (E := E)
          (by rw [← hC1_card]; exact hJ_le) hKR_le
        dsimp only [targetVal]
        rw [hsplit_sum, hC1_card]
        omega
      let diffExp := (∑ col ∈ C₁, expCol col) - targetVal
      refine ⟨(p : ℚ) ^ diffExp * (∏ col ∈ C₁, wJ col) * Mf.det,
        isPadicInt_mul hp (isPadicInt_mul hp (isPadicInt_pow hp (isPadicInt_nat hp p) diffExp)
          (isPadicInt_prod hp C₁ wJ hwJ_int)) hMf_int, ?_⟩
      rw [hprod_eq]
      have hp_split : (p : ℚ) ^ (∑ col ∈ C₁, expCol col) = (p : ℚ) ^ targetVal * (p : ℚ) ^ diffExp := by
        rw [← pow_add, Nat.add_sub_cancel' hexp_ge]
      rw [hp_split]
      ring
  -- Sum over all f in Fintype.piFinset
  let Fset := Fintype.piFinset (fun j => if j ∈ C₁ then opt j else {none})
  let wTotal : ℚ := ∑ f ∈ Fset.attach, Classical.choose (hterm_padic f.1 f.2)
  have hwTotal_int : IsPadicInt p wTotal :=
    isPadicInt_sum hp _ _ fun f _ => (Classical.choose_spec (hterm_padic f.1 f.2)).1
  have hM_Q_eq : M_Q.det = (p : ℚ) ^ targetVal * wTotal := by
    rw [hdet_exp, ← Finset.sum_attach Fset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    exact (Classical.choose_spec (hterm_padic f.1 f.2)).2
  rw [hM_Q_det] at hM_Q_eq
  rcases hwTotal_int with ⟨a, b, hb_nd, hb_ne, hw_eq⟩
  rw [hw_eq] at hM_Q_eq
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_ne
  have hclearQ : ((laurentInterpMatrix S A d K R rows).det : ℚ) * (b : ℚ) = (p : ℚ) ^ targetVal * (a : ℚ) := by
    rw [hM_Q_eq]
    field_simp [hbQ]
  have hclearZ : (laurentInterpMatrix S A d K R rows).det * (b : ℤ) = (p : ℤ) ^ targetVal * a := by
    exact_mod_cast hclearQ
  have hclearNat : (laurentInterpMatrix S A d K R rows).det.natAbs * b = p ^ targetVal * a.natAbs := by
    have := congrArg Int.natAbs hclearZ
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
  have hdvd_mul : p ^ targetVal ∣ (laurentInterpMatrix S A d K R rows).det.natAbs * b :=
    ⟨a.natAbs, hclearNat⟩
  have hcop_pb : Nat.Coprime (p ^ targetVal) b :=
    ((hp.coprime_iff_not_dvd).mpr hb_nd).pow_left targetVal
  have hdvd_det : p ^ targetVal ∣ (laurentInterpMatrix S A d K R rows).det.natAbs :=
    hcop_pb.dvd_of_dvd_mul_right hdvd_mul
  have hdet_ne : (laurentInterpMatrix S A d K R rows).det.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr hdet
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, ← multiplicity_dvd_iff_le hdet_ne]
  exact hdvd_det

/-! ## 4. Bivariate Polynomial Zero Estimate & Unconditional `HasPadicTwoLogBound` -/

/-! ### 4(a) Linear Dependence from Vanishing Minors -/

private lemma linearIndependent_exists_nonvanishing_minor {α : Type*} :
    ∀ (m : ℕ) (f : Fin m → α → ℚ), LinearIndependent ℚ f →
      ∃ rows : Fin m → α, (Matrix.of fun i j => f j (rows i)).det ≠ 0
  | 0, _, _ => ⟨fun i => Fin.elim0 i, by simp⟩
  | m + 1, f, hf => by
    let f' : Fin m → α → ℚ := fun j => f j.castSucc
    have hf' : LinearIndependent ℚ f' := hf.comp Fin.castSucc (Fin.castSucc_injective m)
    obtain ⟨rows', hrows'⟩ := linearIndependent_exists_nonvanishing_minor m f' hf'
    by_contra hnone
    push Not at hnone
    let c : Fin (m + 1) → ℚ := fun j =>
      (-1 : ℚ) ^ (m + j.val) *
        ((Matrix.of fun (i : Fin m) (k : Fin (m + 1)) => f k (rows' i)).submatrix id j.succAbove).det
    have hc_last : c (Fin.last m) ≠ 0 := by
      have hsub : ((Matrix.of fun (i : Fin m) (k : Fin (m + 1)) => f k (rows' i)).submatrix
          id (Fin.last m).succAbove) = Matrix.of fun i j => f' j (rows' i) := by
        ext i j; simp [f']
      dsimp only [c]
      rw [hsub]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hrows'
    have hsum_zero : ∑ j : Fin (m + 1), c j • f j = 0 := by
      ext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      let snocA : Fin (m + 1) → α := Fin.snoc (α := fun _ => α) rows' a
      let Ma : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
        Matrix.of fun i j => f j (snocA i)
      have hdet0 : Ma.det = 0 := hnone snocA
      rw [Matrix.det_succ_row Ma (Fin.last m)] at hdet0
      have hmatch : (∑ j : Fin (m + 1),
          (-1 : ℚ) ^ ((Fin.last m : ℕ) + (j : ℕ)) * Ma (Fin.last m) j *
            (Ma.submatrix (Fin.last m).succAbove j.succAbove).det) =
          ∑ j : Fin (m + 1), c j * f j a := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : Ma.submatrix (Fin.last m).succAbove j.succAbove =
            (Matrix.of fun (i : Fin m) (k : Fin (m + 1)) => f k (rows' i)).submatrix id j.succAbove := by
          ext i k
          simp [Ma, snocA, Fin.succAbove_last, Fin.snoc_castSucc]
        rw [hsub]
        simp only [Ma, snocA, Matrix.of_apply, Fin.snoc_last, Fin.val_last, c]
        ring
      rw [hmatch] at hdet0
      exact hdet0
    have h0 := congrArg (fun l => l (Fin.last m))
      ((linearIndependent_iff.mp hf) (Finsupp.onFinset Finset.univ c fun _ _ => Finset.mem_univ _)
        (by simpa [Finsupp.linearCombination_apply] using hsum_zero))
    exact hc_last (by simpa using h0)

/-! ### 4(b) Bivariate Polynomial Algebra in `Q[X][Y]` -/

private abbrev BivPoly := Polynomial ℚ[X]

private lemma poly_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (lcoeff R n) f s

private noncomputable def degX (P : BivPoly) : ℕ :=
  P.support.sup fun m => (P.coeff m).natDegree

private lemma coeff_natDegree_le_degX (P : BivPoly) (m : ℕ) :
    (P.coeff m).natDegree ≤ degX P := by
  by_cases hm : m ∈ P.support
  · exact Finset.le_sup (f := fun k => (P.coeff k).natDegree) hm
  · rw [notMem_support_iff.mp hm, natDegree_zero]
    exact Nat.zero_le _

private lemma degX_zero : degX 0 = 0 := by simp [degX]

private lemma degX_C (g : ℚ[X]) : degX (C g) = g.natDegree := by
  by_cases hg : g = 0
  · simp [hg, degX]
  · simp [degX, Polynomial.support_C hg]

private lemma degX_X : degX (X : BivPoly) = 0 := by
  simp [degX, Polynomial.support_X]

private lemma degX_add_le (A B : BivPoly) : degX (A + B) ≤ max (degX A) (degX B) := by
  refine Finset.sup_le fun m _ => ?_
  rw [coeff_add]
  exact le_trans (natDegree_add_le _ _) (max_le_max (coeff_natDegree_le_degX A m) (coeff_natDegree_le_degX B m))

private lemma degX_sum_le {ι : Type*} (s : Finset ι) (f : ι → BivPoly) (D : ℕ)
    (hf : ∀ x ∈ s, degX (f x) ≤ D) : degX (∑ x ∈ s, f x) ≤ D := by
  induction s using Finset.induction with
  | empty => simp [degX_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (degX_add_le _ _) (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma degX_mul_le (A B : BivPoly) : degX (A * B) ≤ degX A + degX B := by
  refine Finset.sup_le fun m _ => ?_
  rw [coeff_mul]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun ij _ => ?_)
  exact le_trans natDegree_mul_le (Nat.add_le_add (coeff_natDegree_le_degX A ij.1)
    (coeff_natDegree_le_degX B ij.2))

private lemma degX_mul {A B : BivPoly} (hA : A ≠ 0) (hB : B ≠ 0) :
    degX (A * B) = degX A + degX B := by
  refine le_antisymm (degX_mul_le A B) ?_
  by_cases hsum0 : degX A + degX B = 0
  · omega
  have hAsupp : A.support.Nonempty := Polynomial.support_nonempty.mpr hA
  have hBsupp : B.support.Nonempty := Polynomial.support_nonempty.mpr hB
  obtain ⟨mA₀, hmA₀_mem, hmA₀_eq⟩ := Finset.exists_mem_eq_sup A.support hAsupp (fun m => (A.coeff m).natDegree)
  obtain ⟨mB₀, hmB₀_mem, hmB₀_eq⟩ := Finset.exists_mem_eq_sup B.support hBsupp (fun m => (B.coeff m).natDegree)
  let SA := A.support.filter fun m => (A.coeff m).natDegree = degX A
  let SB := B.support.filter fun m => (B.coeff m).natDegree = degX B
  have hSA_ne : SA.Nonempty := ⟨mA₀, Finset.mem_filter.mpr ⟨hmA₀_mem, hmA₀_eq.symm⟩⟩
  have hSB_ne : SB.Nonempty := ⟨mB₀, Finset.mem_filter.mpr ⟨hmB₀_mem, hmB₀_eq.symm⟩⟩
  obtain ⟨mA, hmA_mem, hmA_max⟩ := SA.exists_max_image id hSA_ne
  obtain ⟨mB, hmB_mem, hmB_max⟩ := SB.exists_max_image id hSB_ne
  have hmA_spec := Finset.mem_filter.mp hmA_mem
  have hmB_spec := Finset.mem_filter.mp hmB_mem
  have hmain_deg : (A.coeff mA * B.coeff mB).natDegree = degX A + degX B := by
    rw [natDegree_mul (mem_support_iff.mp hmA_spec.1) (mem_support_iff.mp hmB_spec.1),
      hmA_spec.2, hmB_spec.2]
  have hsplit : (A * B).coeff (mA + mB) = A.coeff mA * B.coeff mB +
      ∑ ij ∈ (Finset.antidiagonal (mA + mB)).erase (mA, mB), A.coeff ij.1 * B.coeff ij.2 := by
    let term : ℕ × ℕ → ℚ[X] := fun ij => A.coeff ij.1 * B.coeff ij.2
    have hmem_diag : (mA, mB) ∈ Finset.antidiagonal (mA + mB) :=
      Finset.mem_antidiagonal.mpr (rfl : mA + mB = mA + mB)
    have hsplit0 := Finset.add_sum_erase (Finset.antidiagonal (mA + mB)) term hmem_diag
    rw [coeff_mul]
    exact hsplit0.symm
  have htail_lt : (∑ ij ∈ (Finset.antidiagonal (mA + mB)).erase (mA, mB),
      A.coeff ij.1 * B.coeff ij.2).natDegree < degX A + degX B := by
    refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (Nat.pos_of_ne_zero hsum0)).mpr fun ij hij => ?_
    dsimp only [Function.comp_apply]
    have hmem := Finset.mem_erase.mp hij
    have hsum_ij : ij.1 + ij.2 = mA + mB := Finset.mem_antidiagonal.mp hmem.2
    have hgt_branch : mA < ij.1 ∨ mB < ij.2 := by
      by_contra hle
      push Not at hle
      have : ij = (mA, mB) := Prod.ext (by omega) (by omega)
      exact hmem.1 this
    rcases hgt_branch with hAgt | hBgt
    · by_cases h0 : A.coeff ij.1 = 0
      · rw [h0, zero_mul, natDegree_zero]; exact Nat.pos_of_ne_zero hsum0
      · have hnotSA : ij.1 ∉ SA := fun hmem_SA => by
          have := hmA_max ij.1 hmem_SA
          dsimp only [id] at this
          omega
        have hltA : (A.coeff ij.1).natDegree < degX A := by
          have hleA := coeff_natDegree_le_degX A ij.1
          have hneA : (A.coeff ij.1).natDegree ≠ degX A := fun heq =>
            hnotSA (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h0, heq⟩)
          omega
        exact lt_of_le_of_lt natDegree_mul_le (Nat.add_lt_add_of_lt_of_le hltA (coeff_natDegree_le_degX B ij.2))
    · by_cases h0 : B.coeff ij.2 = 0
      · rw [h0, mul_zero, natDegree_zero]; exact Nat.pos_of_ne_zero hsum0
      · have hnotSB : ij.2 ∉ SB := fun hmem_SB => by
          have := hmB_max ij.2 hmem_SB
          dsimp only [id] at this
          omega
        have hltB : (B.coeff ij.2).natDegree < degX B := by
          have hleB := coeff_natDegree_le_degX B ij.2
          have hneB : (B.coeff ij.2).natDegree ≠ degX B := fun heq =>
            hnotSB (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h0, heq⟩)
          omega
        exact lt_of_le_of_lt natDegree_mul_le (Nat.add_lt_add_of_le_of_lt (coeff_natDegree_le_degX A ij.1) hltB)
  have hcoeff_deg : ((A * B).coeff (mA + mB)).natDegree = degX A + degX B := by
    rw [hsplit, natDegree_add_eq_left_of_natDegree_lt (by rw [hmain_deg]; exact htail_lt), hmain_deg]
  exact hcoeff_deg ▸ coeff_natDegree_le_degX (A * B) (mA + mB)

private lemma degX_X_mul (P : BivPoly) : degX (X * P) = degX P := by
  by_cases hP : P = 0
  · simp [hP, degX_zero]
  · rw [degX_mul X_ne_zero hP, degX_X, zero_add]

private noncomputable def evalXY (P : BivPoly) (x y : ℚ) : ℚ :=
  (P.map (evalRingHom x)).eval y

private lemma evalXY_C (g : ℚ[X]) (x y : ℚ) : evalXY (C g) x y = g.eval x := by
  simp [evalXY]

private lemma evalXY_X (x y : ℚ) : evalXY (X : BivPoly) x y = y := by
  simp [evalXY]

private lemma evalXY_add (A B : BivPoly) (x y : ℚ) :
    evalXY (A + B) x y = evalXY A x y + evalXY B x y := by
  simp [evalXY, Polynomial.map_add, eval_add]

private lemma evalXY_mul (A B : BivPoly) (x y : ℚ) :
    evalXY (A * B) x y = evalXY A x y * evalXY B x y := by
  simp [evalXY, Polynomial.map_mul, eval_mul]

private lemma evalXY_degX_zero {P : BivPoly} (h0 : degX P = 0) (x y : ℚ) :
    evalXY P x y = (P.map (evalRingHom 0)).eval y := by
  have hmap : P.map (evalRingHom x) = P.map (evalRingHom 0) := by
    ext m
    simp only [coeff_map, coe_evalRingHom]
    have hm : (P.coeff m).natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ coeff_natDegree_le_degX P m)
    obtain ⟨q, hq⟩ := natDegree_eq_zero.mp hm
    rw [← hq, eval_C, eval_C]
  rw [evalXY, hmap]

private noncomputable def P_shift (P : BivPoly) (Δ lam : ℚ) : BivPoly :=
  ∑ m ∈ P.support, C ((P.coeff m).comp (X + C Δ) * C (lam ^ m)) * X ^ m

private lemma coeff_P_shift (P : BivPoly) (Δ lam : ℚ) (m : ℕ) :
    (P_shift P Δ lam).coeff m = (P.coeff m).comp (X + C Δ) * C (lam ^ m) := by
  by_cases hm : m ∈ P.support
  · dsimp only [P_shift]
    rw [poly_sum_coeff, Finset.sum_eq_single m]
    · rw [coeff_C_mul_X_pow]
      split_ifs with h
      · rfl
      · exact False.elim (h rfl)
    · intro b _ hbm
      rw [coeff_C_mul_X_pow]
      split_ifs with h
      · exact False.elim (hbm h.symm)
      · rfl
    · intro habs; exact False.elim (habs hm)
  · have hpm : P.coeff m = 0 := notMem_support_iff.mp hm
    rw [hpm, zero_comp, zero_mul]
    dsimp only [P_shift]
    rw [poly_sum_coeff]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbm : b ≠ m := fun h => hm (h ▸ hb)
    rw [coeff_C_mul_X_pow]
    split_ifs with h
    · exact False.elim (hbm h.symm)
    · rfl

private lemma P_shift_natDegree_le (P : BivPoly) (Δ lam : ℚ) :
    (P_shift P Δ lam).natDegree ≤ P.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [coeff_P_shift, coeff_eq_zero_of_natDegree_lt hm, zero_comp, zero_mul]

private lemma degX_P_shift_le (P : BivPoly) (Δ lam : ℚ) :
    degX (P_shift P Δ lam) ≤ degX P := by
  refine Finset.sup_le fun m _ => ?_
  rw [coeff_P_shift]
  refine le_trans natDegree_mul_le ?_
  rw [natDegree_C, add_zero]
  refine le_trans natDegree_comp_le ?_
  rw [natDegree_X_add_C, mul_one]
  exact coeff_natDegree_le_degX P m

private lemma evalXY_P_shift (P : BivPoly) (Δ lam x y : ℚ) :
    evalXY (P_shift P Δ lam) x y = evalXY P (x + Δ) (lam * y) := by
  have hev_sum : ∀ (s : Finset ℕ) (f : ℕ → BivPoly) (u v : ℚ),
      evalXY (∑ m ∈ s, f m) u v = ∑ m ∈ s, evalXY (f m) u v := by
    intro s f u v
    simp only [evalXY, Polynomial.map_sum]
    change (evalRingHom v) (∑ m ∈ s, (f m).map (evalRingHom u)) = _
    rw [map_sum]
    rfl
  dsimp only [P_shift]
  rw [hev_sum]
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [hev_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [evalXY_mul, evalXY_C, evalXY_mul, evalXY_C]
  have hX1 : evalXY ((X : BivPoly) ^ m) x y = y ^ m := by simp [evalXY]
  have hX2 : evalXY ((X : BivPoly) ^ m) (x + Δ) (lam * y) = (lam * y) ^ m := by simp [evalXY]
  rw [hX1, hX2, eval_mul, eval_comp, eval_add, eval_X, eval_C, eval_C, mul_pow]
  ring

private lemma not_dvd_P_shift (P : BivPoly) (hP_deg : 1 ≤ P.natDegree) (hP0 : P.coeff 0 ≠ 0)
    (Δ lam : ℚ) (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1) :
    ¬ (P ∣ P_shift P Δ lam) := by
  rintro ⟨c, hQ⟩
  have hP_ne : P ≠ 0 := fun h => by rw [h, natDegree_zero] at hP_deg; omega
  have hP_top_ne : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP_ne
  have hcomp_ne : ∀ f : ℚ[X], f ≠ 0 → f.comp (X + C Δ) ≠ 0 := fun f hf h0_c => by
    have hinv : (f.comp (X + C Δ)).comp (X - C Δ) = f := by rw [comp_assoc]; simp
    rw [h0_c, zero_comp] at hinv
    exact hf hinv.symm
  have hcomp_deg : ∀ f : ℚ[X], (f.comp (X + C Δ)).natDegree = f.natDegree := fun f => by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hcomp_lc : ∀ f : ℚ[X], (f.comp (X + C Δ)).leadingCoeff = f.leadingCoeff := fun f => by
    rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
      (monic_X_add_C Δ).leadingCoeff, one_pow, mul_one]
  have hPs_top_ne : (P_shift P Δ lam).coeff P.natDegree ≠ 0 := by
    rw [coeff_P_shift]
    exact mul_ne_zero (hcomp_ne _ hP_top_ne) (C_ne_zero.mpr (pow_ne_zero _ hlam_pos.ne'))
  have hPs_ne : P_shift P Δ lam ≠ 0 := fun h => hPs_top_ne (by rw [h, coeff_zero])
  have hPs_deg : (P_shift P Δ lam).natDegree = P.natDegree :=
    le_antisymm (P_shift_natDegree_le P Δ lam) (le_natDegree_of_ne_zero hPs_top_ne)
  have hc_ne : c ≠ 0 := fun h => hPs_ne (by rw [hQ, h, mul_zero])
  have hc_deg0 : c.natDegree = 0 := by
    have hd := congrArg natDegree hQ
    rw [hPs_deg, natDegree_mul hP_ne hc_ne] at hd
    omega
  obtain ⟨q, hq⟩ := natDegree_eq_zero.mp hc_deg0
  rw [← hq] at hQ
  have hq_ne : q ≠ 0 := fun h => hc_ne (by rw [← hq, h, C_0])
  have hcoeff_top : (P.coeff P.natDegree).comp (X + C Δ) * C (lam ^ P.natDegree) =
      P.coeff P.natDegree * q := by
    have h := congrArg (fun F : BivPoly => F.coeff P.natDegree) hQ
    rw [coeff_P_shift, coeff_mul_C] at h
    exact h
  have hq_deg0 : q.natDegree = 0 := by
    have hC_ne : C (lam ^ P.natDegree) ≠ 0 := C_ne_zero.mpr (pow_ne_zero _ hlam_pos.ne')
    have hd1 : ((P.coeff P.natDegree).comp (X + C Δ) * C (lam ^ P.natDegree)).natDegree =
        (P.coeff P.natDegree).natDegree := by
      rw [natDegree_mul (hcomp_ne _ hP_top_ne) hC_ne, hcomp_deg, natDegree_C, add_zero]
    have hd2 : (P.coeff P.natDegree * q).natDegree = (P.coeff P.natDegree).natDegree + q.natDegree :=
      natDegree_mul hP_top_ne hq_ne
    rw [hcoeff_top, hd2] at hd1
    omega
  obtain ⟨q₀, hq₀⟩ := natDegree_eq_zero.mp hq_deg0
  rw [← hq₀] at hcoeff_top hQ
  have hq₀_eq : q₀ = lam ^ P.natDegree := by
    have hlc := congrArg leadingCoeff hcoeff_top
    rw [leadingCoeff_mul, leadingCoeff_mul, hcomp_lc, leadingCoeff_C, leadingCoeff_C] at hlc
    exact (mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hP_top_ne) hlc).symm
  have hcoeff_zero : (P.coeff 0).comp (X + C Δ) * C (lam ^ 0) = P.coeff 0 * C (lam ^ P.natDegree) := by
    have h := congrArg (fun F : BivPoly => F.coeff 0) hQ
    rw [coeff_P_shift, coeff_mul_C, hq₀_eq] at h
    exact h
  have hlc0 := congrArg leadingCoeff hcoeff_zero
  rw [leadingCoeff_mul, leadingCoeff_mul, hcomp_lc, pow_zero, leadingCoeff_C, leadingCoeff_C] at hlc0
  have hlam_pow : lam ^ P.natDegree = 1 :=
    (mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hP0) (by simpa using hlc0)).symm
  rcases lt_or_gt_of_ne hlam_ne with hlt1 | hgt1
  · have hpow_lt : lam ^ P.natDegree < 1 := pow_lt_one₀ hlam_pos.le hlt1 (by omega)
    linarith
  · have hpow_gt : 1 < lam ^ P.natDegree := one_lt_pow₀ hgt1 (by omega)
    linarith

private lemma resultant_natDegree_le (P Q : BivPoly) :
    (Polynomial.resultant P Q).natDegree ≤ (P.natDegree + Q.natDegree) * max (degX P) (degX Q) := by
  dsimp only [Polynomial.resultant]
  rw [Matrix.det_apply']
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun σ _ => ?_)
  refine le_trans natDegree_mul_le ?_
  have hsign : (Equiv.Perm.sign σ : ℚ[X]).natDegree = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, zero_add]
  refine le_trans (natDegree_prod_le _ _) ?_
  have hle : ∀ i : Fin (P.natDegree + Q.natDegree),
      ((sylvester P Q P.natDegree Q.natDegree) (σ i) i).natDegree ≤ max (degX P) (degX Q) := by
    intro i
    dsimp only [sylvester, Matrix.of_apply]
    induction i using Fin.addCases with
    | left j₁ =>
      simp only [Fin.addCases_left]
      split_ifs
      · exact le_max_right _ _ |>.trans' (coeff_natDegree_le_degX Q _)
      · simp
    | right j₁ =>
      simp only [Fin.addCases_right]
      split_ifs
      · exact le_max_left _ _ |>.trans' (coeff_natDegree_le_degX P _)
      · simp
  calc ∑ i : Fin (P.natDegree + Q.natDegree),
          ((sylvester P Q P.natDegree Q.natDegree) (σ i) i).natDegree
      ≤ ∑ _i : Fin (P.natDegree + Q.natDegree), max (degX P) (degX Q) :=
        Finset.sum_le_sum fun i _ => hle i
    _ = (P.natDegree + Q.natDegree) * max (degX P) (degX Q) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### 4(c) Grid Point Injectivity & Strong Induction Zero Bound -/

private lemma xPt_injOn_grid {L S₀ A₀ : ℕ} (hcop : Nat.Coprime S₀ A₀) (hLS : L < S₀) :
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

private lemma yPt_inj {p : ℕ} (_hp : p.Prime) (hp5 : 5 ≤ p) :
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

private def zeroBound (L k r : ℕ) : ℕ :=
  k + r + r * (L + 1) + Nat.sqrt (8 * (L + 1) ^ 2 * k * r)

private lemma zeroBound_add_le (L k₁ k₂ r₁ r₂ : ℕ) :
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

private noncomputable def gridZeroSet (L S₀ A₀ : ℕ) (u₁ u₂ : ℚ) (P : BivPoly) : Finset (ℕ × ℕ) :=
  ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter fun ij =>
    evalXY P ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) = 0

private lemma card_gridZeroSet_le_of_xRoot {L S₀ A₀ : ℕ} (hcop : Nat.Coprime S₀ A₀) (hLS : L < S₀)
    {g : ℚ[X]} (hg : g ≠ 0) :
    (((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter fun ij =>
      g.eval ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) = 0).card ≤ g.natDegree := by
  set S := ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter fun ij =>
    g.eval ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) = 0
  let f : ℕ × ℕ → ℚ := fun ij => ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ)
  have hinj : Set.InjOn f ↑S := (xPt_injOn_grid hcop hLS).mono (by
    intro ij hij; exact (Finset.mem_filter.mp hij).1)
  have hsub : Finset.image f S ⊆ g.roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨ij, hij, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
    exact (Finset.mem_filter.mp hij).2
  have hcard1 : S.card = (Finset.image f S).card := (Finset.card_image_of_injOn hinj).symm
  have hcard2 : (Finset.image f S).card ≤ g.roots.toFinset.card := Finset.card_le_card hsub
  have hcard3 : g.roots.toFinset.card ≤ g.roots.card := Multiset.toFinset_card_le _
  have hcard4 : g.roots.card ≤ g.natDegree := Polynomial.card_roots' g
  omega

private lemma gridZeroSet_bound_strong {L S₀ A₀ p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcop : Nat.Coprime S₀ A₀) (hLS : L < S₀) (_hA0 : 1 ≤ A₀) :
    ∀ n : ℕ, ∀ P : BivPoly, P ≠ 0 → degX P + P.natDegree ≤ n →
      (gridZeroSet L S₀ A₀ ((2 ^ (p - 1) : ℕ) : ℚ) ((3 ^ (p - 1) : ℕ) : ℚ) P).card ≤
        zeroBound L (degX P) P.natDegree := by
  let u₁ : ℚ := ((2 ^ (p - 1) : ℕ) : ℚ)
  let u₂ : ℚ := ((3 ^ (p - 1) : ℕ) : ℚ)
  have hu1_pos : (0 : ℚ) < u₁ := by positivity
  have hu2_pos : (0 : ℚ) < u₂ := by positivity
  have hy_inj := yPt_inj hp hp5
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hP_ne hdeg_sum
    by_cases hr0 : P.natDegree = 0
    · obtain ⟨g, hg⟩ := natDegree_eq_zero.mp hr0
      have hg_ne : g ≠ 0 := fun h => hP_ne (by rw [← hg, h, C_0])
      have hset : gridZeroSet L S₀ A₀ u₁ u₂ P =
          ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter fun ij =>
            g.eval ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) = 0 := by
        ext ij
        simp [gridZeroSet, ← hg, evalXY_C]
      rw [hset]
      have hle := card_gridZeroSet_le_of_xRoot hcop hLS hg_ne
      rw [← hg, degX_C, natDegree_C]
      dsimp only [zeroBound]
      omega
    · by_cases hk0 : degX P = 0
      · let Q : ℚ[X] := P.map (evalRingHom 0)
        have hQ_ne : Q ≠ 0 := by
          intro hQ0
          apply hP_ne
          ext m
          have hm : (P.coeff m).natDegree = 0 := Nat.eq_zero_of_le_zero (hk0 ▸ coeff_natDegree_le_degX P m)
          obtain ⟨q, hq⟩ := natDegree_eq_zero.mp hm
          have hqm : (Q.coeff m) = 0 := by rw [hQ0, coeff_zero]
          simp only [Q, coeff_map, coe_evalRingHom] at hqm
          rw [← hq] at hqm ⊢
          simp at hqm
          simp [hqm]
        have hQ_deg : Q.natDegree ≤ P.natDegree := natDegree_map_le
        have hsub : (gridZeroSet L S₀ A₀ u₁ u₂ P).image (fun ij => u₁ ^ ij.1 * u₂ ^ ij.2) ⊆
            Q.roots.toFinset := by
          intro y hy
          rw [Finset.mem_image] at hy
          rcases hy with ⟨ij, hij, rfl⟩
          rw [Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot.def]
          have hev := (Finset.mem_filter.mp hij).2
          rw [evalXY_degX_zero hk0] at hev
          exact hev
        have hinj_on : Set.InjOn (fun ij : ℕ × ℕ => u₁ ^ ij.1 * u₂ ^ ij.2)
            ↑(gridZeroSet L S₀ A₀ u₁ u₂ P) :=
          fun a _ b _ h => hy_inj h
        have hcard1 : (gridZeroSet L S₀ A₀ u₁ u₂ P).card =
            ((gridZeroSet L S₀ A₀ u₁ u₂ P).image (fun ij => u₁ ^ ij.1 * u₂ ^ ij.2)).card :=
          (Finset.card_image_of_injOn hinj_on).symm
        have hcard2 := Finset.card_le_card hsub
        have hcard3 : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le _
        have hcard4 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
        rw [hk0]
        dsimp only [zeroBound]
        simp only [mul_zero, zero_mul, Nat.sqrt_zero, add_zero]
        have htotal : (gridZeroSet L S₀ A₀ u₁ u₂ P).card ≤ P.natDegree :=
          le_trans hcard1.le (le_trans hcard2 (le_trans hcard3 (le_trans hcard4 hQ_deg)))
        exact le_trans htotal (by omega)
      · -- Both degX P >= 1 and P.natDegree >= 1
        have hk_pos : 1 ≤ degX P := Nat.pos_of_ne_zero hk0
        have hr_pos : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hr0
        by_cases hP0 : P.coeff 0 = 0
        · -- Strip factor Y (`X` in `BivPoly`)
          have hXdvd : X ∣ P := X_dvd_iff.mpr hP0
          obtain ⟨P', hP'⟩ := hXdvd
          have hP'_ne : P' ≠ 0 := fun h => hP_ne (by rw [hP', h, mul_zero])
          have hP'_degY : P.natDegree = P'.natDegree + 1 := by
            rw [hP', natDegree_X_mul hP'_ne]
          have hP'_degX : degX P = degX P' := by
            rw [hP', degX_X_mul]
          have hsub : gridZeroSet L S₀ A₀ u₁ u₂ P ⊆ gridZeroSet L S₀ A₀ u₁ u₂ P' := by
            intro ij hij
            rw [gridZeroSet, Finset.mem_filter] at hij ⊢
            refine ⟨hij.1, ?_⟩
            have hmul := hij.2
            rw [hP', evalXY_mul, evalXY_X] at hmul
            have hy_ne : u₁ ^ ij.1 * u₂ ^ ij.2 ≠ 0 := by positivity
            exact (mul_eq_zero.mp hmul).resolve_left hy_ne
          have hih := ih (degX P' + P'.natDegree) (by omega) P' hP'_ne le_rfl
          have hle_zb : zeroBound L (degX P') P'.natDegree ≤ zeroBound L (degX P) P.natDegree := by
            rw [hP'_degX, hP'_degY]
            dsimp only [zeroBound]
            have hsq : Nat.sqrt (8 * (L + 1) ^ 2 * degX P' * P'.natDegree) ≤
                Nat.sqrt (8 * (L + 1) ^ 2 * degX P' * (P'.natDegree + 1)) :=
              Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ (Nat.le_succ _))
            nlinarith
          exact le_trans (Finset.card_le_card hsub) (le_trans hih hle_zb)
        · -- Now P.coeff 0 ≠ 0; check content `P.content`
          by_cases hcont_deg : 0 < P.content.natDegree
          · have hc_ne : P.content ≠ 0 := content_eq_zero_iff.not.mpr hP_ne
            have hpp_ne : P.primPart ≠ 0 := P.primPart_ne_zero
            have hdecomp := P.eq_C_content_mul_primPart
            have hP_degY : P.natDegree = P.primPart.natDegree := P.natDegree_primPart.symm
            have hP_degX : degX P = P.content.natDegree + degX P.primPart := by
              conv_lhs => rw [hdecomp]
              rw [degX_mul (C_ne_zero.mpr hc_ne) hpp_ne, degX_C]
            have hsub : gridZeroSet L S₀ A₀ u₁ u₂ P ⊆
                (((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter fun ij =>
                  P.content.eval ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) = 0) ∪
                  gridZeroSet L S₀ A₀ u₁ u₂ P.primPart := by
              intro ij hij
              rw [gridZeroSet, Finset.mem_filter] at hij
              rw [Finset.mem_union, Finset.mem_filter, gridZeroSet, Finset.mem_filter]
              have hmul := hij.2
              conv_lhs at hmul => rw [hdecomp]
              rw [evalXY_mul, evalXY_C] at hmul
              rcases mul_eq_zero.mp hmul with h1 | h2
              · exact Or.inl ⟨hij.1, h1⟩
              · exact Or.inr ⟨hij.1, h2⟩
            have hc1 := card_gridZeroSet_le_of_xRoot hcop hLS hc_ne
            have hih := ih (degX P.primPart + P.primPart.natDegree) (by omega) P.primPart hpp_ne le_rfl
            have hle_zb : P.content.natDegree + zeroBound L (degX P.primPart) P.primPart.natDegree ≤
                zeroBound L (degX P) P.natDegree := by
              rw [hP_degX, hP_degY]
              dsimp only [zeroBound]
              have hsq : Nat.sqrt (8 * (L + 1) ^ 2 * degX P.primPart * P.primPart.natDegree) ≤
                  Nat.sqrt (8 * (L + 1) ^ 2 * (P.content.natDegree + degX P.primPart) * P.primPart.natDegree) :=
                Nat.sqrt_le_sqrt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
              omega
            exact le_trans (Finset.card_le_card hsub)
              (le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add hc1 hih) hle_zb))
          · -- P.content.natDegree = 0 -> P is associated to P.primPart, so P.IsPrimitive!
            have hP_prim : P.IsPrimitive := by
              have hc_ne : P.content ≠ 0 := content_eq_zero_iff.not.mpr hP_ne
              have hc_deg0 : P.content.natDegree = 0 := by omega
              obtain ⟨q, hq⟩ := natDegree_eq_zero.mp hc_deg0
              have hq_ne : q ≠ 0 := fun h => hc_ne (by rw [← hq, h, C_0])
              have hu : IsUnit P.content := by
                rw [← hq]; exact isUnit_C.mpr hq_ne.isUnit
              rw [isPrimitive_iff_isUnit_of_C_dvd]
              intro r hr
              have hrc : r ∣ P.content := (dvd_content_iff_C_dvd).mpr hr
              exact isUnit_of_dvd_unit hrc hu
            let P_rat : Polynomial (RatFunc ℚ) := P.map (algebraMap ℚ[X] (RatFunc ℚ))
            by_cases hIrr : Irreducible P_rat
            · -- Irreducible in (RatFunc Q)[Y]: use Resultant + Pigeonhole on offDiag!
              set Z := gridZeroSet L S₀ A₀ u₁ u₂ P
              by_contra hbig
              push Not at hbig
              set N_z := 8 * (L + 1) ^ 2 * degX P * P.natDegree
              have hZ_ge : Nat.sqrt N_z + 2 ≤ Z.card := by
                change degX P + P.natDegree + P.natDegree * (L + 1) + Nat.sqrt N_z < Z.card at hbig
                have h1 : 1 ≤ degX P + P.natDegree + P.natDegree * (L + 1) := by omega
                omega
              have hZ_prod_gt : N_z < Z.card * (Z.card - 1) := by
                have hsq_lt : N_z < (Nat.sqrt N_z + 1) ^ 2 := by
                  simpa [sq] using Nat.lt_succ_sqrt N_z
                have h1 : Nat.sqrt N_z + 1 ≤ Z.card - 1 := by omega
                have h2 : Nat.sqrt N_z + 1 ≤ Z.card := by omega
                nlinarith
              -- Map offDiag pairs (p₁, p₂) to shifts (a, b) in [-L, L]^2 \ {(0,0)}
              let shifts : Finset (ℤ × ℤ) :=
                (Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L).erase (0, 0)
              let diffMap : (ℕ × ℕ) × (ℕ × ℕ) → ℤ × ℤ :=
                fun pp => ((pp.2.1 : ℤ) - pp.1.1, (pp.2.2 : ℤ) - pp.1.2)
              have hmaps : ∀ pp ∈ Z.offDiag, diffMap pp ∈ shifts := by
                intro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hpp
                rw [Finset.mem_offDiag] at hpp
                dsimp only at hpp
                have hp1 := Finset.mem_product.mp (Finset.mem_filter.mp hpp.1).1
                have hp2 := Finset.mem_product.mp (Finset.mem_filter.mp hpp.2.1).1
                simp only [Finset.mem_range] at hp1 hp2
                have hp1_1 : (x₁ : ℤ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hp1.1
                have hp1_2 : (y₁ : ℤ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hp1.2
                have hp2_1 : (x₂ : ℤ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hp2.1
                have hp2_2 : (y₂ : ℤ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hp2.2
                rw [Finset.mem_erase]
                dsimp only [diffMap]
                refine ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                  Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
                intro heq
                have h1 : (x₂ : ℤ) - x₁ = 0 := by simpa [diffMap] using (Prod.mk.inj heq).1
                have h2 : (y₂ : ℤ) - y₁ = 0 := by simpa [diffMap] using (Prod.mk.inj heq).2
                exact hpp.2.2 (Prod.ext (by omega) (by omega))
              have hshifts_card : shifts.card ≤ 4 * (L + 1) ^ 2 := by
                have hsub : shifts ⊆ Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L :=
                  Finset.erase_subset _ _
                have hle := Finset.card_le_card hsub
                rw [Finset.card_product, Int.card_Icc] at hle
                have hcc : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
                rw [hcc] at hle
                nlinarith
              have hfiber_bound : ∀ ab ∈ shifts,
                  (Z.offDiag.filter fun pp => diffMap pp = ab).card ≤ 2 * degX P * P.natDegree := by
                intro ab hab
                have hab_ne : ab ≠ (0, 0) := (Finset.mem_erase.mp hab).1
                let Δ : ℚ := (ab.1 : ℚ) * A₀ + (ab.2 : ℚ) * S₀
                let lam : ℚ := u₁ ^ ab.1 * u₂ ^ ab.2
                have hlam_pos : 0 < lam := by positivity
                have hlam_ne : lam ≠ 1 := by
                  intro hlam1
                  have hnum : (2 : ℤ) ^ 0 = 1 := rfl
                  -- Separate positive and negative exponents via zpow in Q -> Nat equality!
                  have heq_pos : u₁ ^ ab.1.toNat * u₂ ^ ab.2.toNat =
                      u₁ ^ (-ab.1).toNat * u₂ ^ (-ab.2).toNat := by
                    have h1 : u₁ ^ ab.1 = u₁ ^ (ab.1.toNat : ℤ) * (u₁ ^ ((-ab.1).toNat : ℤ))⁻¹ := by
                      rcases le_or_gt 0 ab.1 with h | h
                      · have : ((-ab.1).toNat : ℤ) = 0 := by omega
                        rw [this, zpow_zero, inv_one, mul_one, Int.toNat_of_nonneg h]
                      · have h1' : (ab.1.toNat : ℤ) = 0 := by omega
                        have h2' : ((-ab.1).toNat : ℤ) = -ab.1 := by omega
                        rw [h1', zpow_zero, one_mul, h2', _root_.zpow_neg, inv_inv]
                    have h2 : u₂ ^ ab.2 = u₂ ^ (ab.2.toNat : ℤ) * (u₂ ^ ((-ab.2).toNat : ℤ))⁻¹ := by
                      rcases le_or_gt 0 ab.2 with h | h
                      · have : ((-ab.2).toNat : ℤ) = 0 := by omega
                        rw [this, zpow_zero, inv_one, mul_one, Int.toNat_of_nonneg h]
                      · have h1' : (ab.2.toNat : ℤ) = 0 := by omega
                        have h2' : ((-ab.2).toNat : ℤ) = -ab.2 := by omega
                        rw [h1', zpow_zero, one_mul, h2', _root_.zpow_neg, inv_inv]
                    dsimp [lam] at hlam1
                    rw [h1, h2] at hlam1
                    have hu1_pos_p : u₁ ^ (-ab.1).toNat ≠ 0 := by positivity
                    have hu2_pos_p : u₂ ^ (-ab.2).toNat ≠ 0 := by positivity
                    rw [zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast] at hlam1
                    field_simp [hu1_pos_p, hu2_pos_p] at hlam1
                    exact hlam1
                  dsimp only [u₁, u₂] at heq_pos
                  have hinj_eq := hy_inj (a₁ := (ab.1.toNat, ab.2.toNat))
                    (a₂ := ((-ab.1).toNat, (-ab.2).toNat)) heq_pos
                  have h1 : ab.1 = 0 := by
                    have := (Prod.mk.inj hinj_eq).1
                    omega
                  have h2 : ab.2 = 0 := by
                    have := (Prod.mk.inj hinj_eq).2
                    omega
                  exact hab_ne (Prod.ext h1 h2)
                let Q := P_shift P Δ lam
                have hnot_dvd : ¬ (P ∣ Q) := not_dvd_P_shift P hr_pos hP0 Δ lam hlam_pos hlam_ne
                let Q_rat : Polynomial (RatFunc ℚ) := Q.map (algebraMap ℚ[X] (RatFunc ℚ))
                have hnot_dvd_rat : ¬ (P_rat ∣ Q_rat) := by
                  rwa [← IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (RatFunc ℚ) hP_prim]
                have hcop_rat : IsCoprime P_rat Q_rat :=
                  hIrr.coprime_iff_not_dvd.mpr hnot_dvd_rat
                have hres_rat_ne : Polynomial.resultant P_rat Q_rat ≠ 0 :=
                  Polynomial.resultant_ne_zero P_rat Q_rat hcop_rat
                have hres_ne : Polynomial.resultant P Q ≠ 0 := by
                  intro h0
                  apply hres_rat_ne
                  have hinj_alg : Function.Injective (algebraMap ℚ[X] (RatFunc ℚ)) :=
                    FaithfulSMul.algebraMap_injective ℚ[X] (RatFunc ℚ)
                  have h1 : P_rat.natDegree = P.natDegree := natDegree_map_eq_of_injective hinj_alg P
                  have h2 : Q_rat.natDegree = Q.natDegree := natDegree_map_eq_of_injective hinj_alg Q
                  change Polynomial.resultant P_rat Q_rat P_rat.natDegree Q_rat.natDegree = 0
                  rw [h1, h2]
                  dsimp [P_rat, Q_rat]
                  rw [Polynomial.resultant_map_map, h0, map_zero]
                have hres_deg : (Polynomial.resultant P Q).natDegree ≤ 2 * degX P * P.natDegree := by
                  have hd := resultant_natDegree_le P Q
                  have hQ_degY : Q.natDegree ≤ P.natDegree := P_shift_natDegree_le P Δ lam
                  have hQ_degX : degX Q ≤ degX P := degX_P_shift_le P Δ lam
                  have hmax : max (degX P) (degX Q) = degX P := max_eq_left hQ_degX
                  rw [hmax] at hd
                  nlinarith
                -- Every pp ∈ fiber gives xPt pp.1 as a root of resultant P Q!
                have hbez_res := Polynomial.exists_mul_add_mul_eq_C_resultant P Q le_rfl le_rfl (Or.inl (by omega))
                rcases hbez_res with ⟨A_res, B_res, _, _, hres_eq⟩
                let fib := Z.offDiag.filter fun pp => diffMap pp = ab
                have hinj_fib : Set.InjOn (fun pp : (ℕ × ℕ) × (ℕ × ℕ) => pp.1) ↑fib := by
                  intro ⟨a₁, b₁⟩ ha1 ⟨a₂, b₂⟩ ha2 heq1
                  dsimp at heq1
                  subst heq1
                  have hda := (Finset.mem_filter.mp (Finset.mem_coe.mp ha1)).2
                  have hdb := (Finset.mem_filter.mp (Finset.mem_coe.mp ha2)).2
                  dsimp [diffMap] at hda hdb
                  have h1 : (b₁.1 : ℤ) - a₁.1 = (b₂.1 : ℤ) - a₁.1 := (Prod.mk.inj (hda.trans hdb.symm)).1
                  have h2 : (b₁.2 : ℤ) - a₁.2 = (b₂.2 : ℤ) - a₁.2 := (Prod.mk.inj (hda.trans hdb.symm)).2
                  have hb_eq : b₁ = b₂ := Prod.ext (by omega) (by omega)
                  exact Prod.ext rfl hb_eq
                have hfib_sub : fib.image (fun pp => pp.1) ⊆
                    ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter fun ij =>
                      (Polynomial.resultant P Q).eval ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) = 0 := by
                  intro p₁ hp1
                  rw [Finset.mem_image] at hp1
                  rcases hp1 with ⟨⟨p₁', p₂'⟩, hmem, rfl⟩
                  have hmem' := Finset.mem_filter.mp hmem
                  have hp1_Z := Finset.mem_filter.mp (Finset.mem_offDiag.mp hmem'.1).1
                  have hp2_Z := Finset.mem_filter.mp (Finset.mem_offDiag.mp hmem'.1).2.1
                  rw [Finset.mem_filter]
                  refine ⟨hp1_Z.1, ?_⟩
                  have hx_shift : ((p₁'.1 * A₀ + p₁'.2 * S₀ : ℕ) : ℚ) + Δ =
                      ((p₂'.1 * A₀ + p₂'.2 * S₀ : ℕ) : ℚ) := by
                    have hdiff := hmem'.2
                    dsimp [diffMap] at hdiff
                    have ha1 : (ab.1 : ℚ) = (p₂'.1 : ℚ) - p₁'.1 := by
                      exact_mod_cast (Prod.mk.inj hdiff).1.symm
                    have ha2 : (ab.2 : ℚ) = (p₂'.2 : ℚ) - p₁'.2 := by
                      exact_mod_cast (Prod.mk.inj hdiff).2.symm
                    dsimp [Δ]; rw [ha1, ha2]; push_cast; ring
                  have hy_shift : lam * (u₁ ^ p₁'.1 * u₂ ^ p₁'.2) = u₁ ^ p₂'.1 * u₂ ^ p₂'.2 := by
                    have hdiff := hmem'.2
                    dsimp [diffMap] at hdiff
                    have ha1 : ab.1 = (p₂'.1 : ℤ) - p₁'.1 := (Prod.mk.inj hdiff).1.symm
                    have ha2 : ab.2 = (p₂'.2 : ℤ) - p₁'.2 := (Prod.mk.inj hdiff).2.symm
                    dsimp [lam]; rw [ha1, ha2]
                    rw [← zpow_natCast u₁ p₁'.1, ← zpow_natCast u₂ p₁'.2,
                      ← zpow_natCast u₁ p₂'.1, ← zpow_natCast u₂ p₂'.2]
                    calc (u₁ ^ ((p₂'.1 : ℤ) - p₁'.1) * u₂ ^ ((p₂'.2 : ℤ) - p₁'.2)) * (u₁ ^ (p₁'.1 : ℤ) * u₂ ^ (p₁'.2 : ℤ))
                        = (u₁ ^ ((p₂'.1 : ℤ) - p₁'.1) * u₁ ^ (p₁'.1 : ℤ)) * (u₂ ^ ((p₂'.2 : ℤ) - p₁'.2) * u₂ ^ (p₁'.2 : ℤ)) := by ring
                      _ = u₁ ^ (((p₂'.1 : ℤ) - p₁'.1) + p₁'.1) * u₂ ^ (((p₂'.2 : ℤ) - p₁'.2) + p₁'.2) := by
                          rw [← zpow_add₀ hu1_pos.ne', ← zpow_add₀ hu2_pos.ne']
                      _ = u₁ ^ (p₂'.1 : ℤ) * u₂ ^ (p₂'.2 : ℤ) := by ring_nf
                  have hP1 : evalXY P ((p₁'.1 * A₀ + p₁'.2 * S₀ : ℕ) : ℚ) (u₁ ^ p₁'.1 * u₂ ^ p₁'.2) = 0 :=
                    hp1_Z.2
                  have hQ1 : evalXY Q ((p₁'.1 * A₀ + p₁'.2 * S₀ : ℕ) : ℚ) (u₁ ^ p₁'.1 * u₂ ^ p₁'.2) = 0 := by
                    dsimp [Q]; rw [evalXY_P_shift, hx_shift, hy_shift]; exact hp2_Z.2
                  have hev_res := congrArg (fun F => evalXY F ((p₁'.1 * A₀ + p₁'.2 * S₀ : ℕ) : ℚ) (u₁ ^ p₁'.1 * u₂ ^ p₁'.2)) hres_eq
                  rw [evalXY_add, evalXY_mul, evalXY_mul, evalXY_C, hP1, hQ1, zero_mul, zero_mul, add_zero] at hev_res
                  exact hev_res.symm
                have hcard_fib : fib.card = (fib.image (fun pp => pp.1)).card :=
                  (Finset.card_image_of_injOn hinj_fib).symm
                have hcard_root := card_gridZeroSet_le_of_xRoot hcop hLS hres_ne
                exact le_trans (hcard_fib ▸ Finset.card_le_card hfib_sub) (le_trans hcard_root hres_deg)
              -- Sum fiber sizes over shifts to contradict N_z < Z.card * (Z.card - 1)
              have hcard_off : Z.offDiag.card = Z.card * (Z.card - 1) := by
                rw [Finset.offDiag_card]
                calc Z.card * Z.card - Z.card = Z.card * Z.card - Z.card * 1 := by rw [mul_one]
                  _ = Z.card * (Z.card - 1) := (Nat.mul_sub_left_distrib Z.card Z.card 1).symm
              have hsum_eq : Z.offDiag.card = ∑ ab ∈ shifts, (Z.offDiag.filter fun pp => diffMap pp = ab).card := by
                rw [← Finset.card_biUnion]
                · congr 1
                  ext pp
                  simp only [Finset.mem_biUnion, Finset.mem_filter]
                  constructor
                  · intro hpp; exact ⟨diffMap pp, hmaps pp hpp, hpp, rfl⟩
                  · rintro ⟨_, _, hpp, _⟩; exact hpp
                · intro ab₁ _ ab₂ _ hne
                  exact Finset.disjoint_left.mpr fun pp h1 h2 =>
                    hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
              have hsum_le : Z.offDiag.card ≤ shifts.card * (2 * degX P * P.natDegree) := by
                rw [hsum_eq]
                calc ∑ ab ∈ shifts, (Z.offDiag.filter fun pp => diffMap pp = ab).card
                    ≤ ∑ _ab ∈ shifts, (2 * degX P * P.natDegree) := Finset.sum_le_sum hfiber_bound
                  _ = shifts.card * (2 * degX P * P.natDegree) := by simp [smul_eq_mul]
              have hfin : Z.card * (Z.card - 1) ≤ N_z := by
                calc Z.card * (Z.card - 1) = Z.offDiag.card := hcard_off.symm
                  _ ≤ shifts.card * (2 * degX P * P.natDegree) := hsum_le
                  _ ≤ (4 * (L + 1) ^ 2) * (2 * degX P * P.natDegree) := Nat.mul_le_mul_right _ hshifts_card
                  _ = N_z := by dsimp [N_z]; ring
              omega
            · -- Reducible case: P = A * B with 1 <= A.natDegree, 1 <= B.natDegree
              have hnot_irr : ¬ Irreducible P := by
                rwa [IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ) hP_prim]
              have hnot_unit : ¬ IsUnit P := by
                intro hu
                rcases hu with ⟨u, hu⟩
                have hmul1 : (u : BivPoly) * ((u⁻¹ : (BivPoly)ˣ) : BivPoly) = 1 := u.mul_inv
                have hu_ne : (u : BivPoly) ≠ 0 := u.ne_zero
                have hui_ne : ((u⁻¹ : (BivPoly)ˣ) : BivPoly) ≠ 0 := u⁻¹.ne_zero
                have hd := congrArg natDegree hmul1
                rw [natDegree_mul hu_ne hui_ne, natDegree_one, hu] at hd
                omega
              have hdecomp_exists : ∃ A B : BivPoly, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
                by_contra hnone
                push Not at hnone
                exact hnot_irr ⟨hnot_unit, fun a b hab => by
                  by_contra hboth
                  rw [not_or] at hboth
                  exact hboth.2 (hnone a b hab hboth.1)⟩
              rcases hdecomp_exists with ⟨A, B, hAB, hAnu, hBnu⟩
              have hA_ne : A ≠ 0 := fun h => hP_ne (by rw [hAB, h, zero_mul])
              have hB_ne : B ≠ 0 := fun h => hP_ne (by rw [hAB, h, mul_zero])
              have hA_prim : A.IsPrimitive := isPrimitive_of_dvd hP_prim ⟨B, hAB⟩
              have hB_prim : B.IsPrimitive := isPrimitive_of_dvd hP_prim ⟨A, by rw [hAB, mul_comm]⟩
              have hA_degY : 1 ≤ A.natDegree := by
                by_contra h0
                have hdeg0 : A.natDegree = 0 := by omega
                obtain ⟨g, hg⟩ := natDegree_eq_zero.mp hdeg0
                have hg_prim : (C g).IsPrimitive := hg ▸ hA_prim
                have hg_unit : IsUnit g := isPrimitive_iff_isUnit_of_C_dvd.mp hg_prim g dvd_rfl
                exact hAnu (by rw [← hg]; exact IsUnit.map C hg_unit)
              have hB_degY : 1 ≤ B.natDegree := by
                by_contra h0
                have hdeg0 : B.natDegree = 0 := by omega
                obtain ⟨g, hg⟩ := natDegree_eq_zero.mp hdeg0
                have hg_prim : (C g).IsPrimitive := hg ▸ hB_prim
                have hg_unit : IsUnit g := isPrimitive_iff_isUnit_of_C_dvd.mp hg_prim g dvd_rfl
                exact hBnu (by rw [← hg]; exact IsUnit.map C hg_unit)
              have hdegY_add : P.natDegree = A.natDegree + B.natDegree := by
                rw [hAB, natDegree_mul hA_ne hB_ne]
              have hdegX_add : degX P = degX A + degX B := by
                rw [hAB, degX_mul hA_ne hB_ne]
              have hsub : gridZeroSet L S₀ A₀ u₁ u₂ P ⊆
                  gridZeroSet L S₀ A₀ u₁ u₂ A ∪ gridZeroSet L S₀ A₀ u₁ u₂ B := by
                intro ij hij
                rw [gridZeroSet, Finset.mem_filter] at hij
                rw [Finset.mem_union, gridZeroSet, Finset.mem_filter, gridZeroSet, Finset.mem_filter]
                have hmul := hij.2
                rw [hAB, evalXY_mul] at hmul
                rcases mul_eq_zero.mp hmul with h1 | h2
                · exact Or.inl ⟨hij.1, h1⟩
                · exact Or.inr ⟨hij.1, h2⟩
              have ihA := ih (degX A + A.natDegree) (by omega) A hA_ne le_rfl
              have ihB := ih (degX B + B.natDegree) (by omega) B hB_ne le_rfl
              have hzb := zeroBound_add_le L (degX A) (degX B) A.natDegree B.natDegree
              rw [← hdegX_add, ← hdegY_add] at hzb
              exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add ihA ihB) hzb))

/-! ### 4(d) Parameter Selection & Unconditional `HasPadicTwoLogBound` -/

private lemma exists_nonvanishing_minor_of_params
    (p S₀ A₀ K R L : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcop : Nat.Coprime S₀ A₀) (hLS : L < S₀) (hA0 : 1 ≤ A₀)
    (hK : 1 ≤ K) (hR : 4 ≤ R)
    (hgrid_big : zeroBound L (K - 1) (R - 1) < (L + 1) ^ 2) :
    ∃ rows : Fin (K * R) → ℕ × ℕ,
      (∀ idx, (rows idx).1 ≤ L ∧ (rows idx).2 ≤ L) ∧
      (laurentInterpMatrix S₀ A₀ (p - 1) K R rows).det ≠ 0 := by
  let Grid := (Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))
  let α := {ij : ℕ × ℕ // ij ∈ Grid}
  let u₁ : ℚ := ((2 ^ (p - 1) : ℕ) : ℚ)
  let u₂ : ℚ := ((3 ^ (p - 1) : ℕ) : ℚ)
  let colsFn : Fin (K * R) → α → ℚ := fun col ij =>
    let k := col.val / R
    let r := col.val % R
    (((ij.1.1 * A₀ + ij.1.2 * S₀).choose k : ℕ) : ℚ) * (u₁ ^ ij.1.1 * u₂ ^ ij.1.2) ^ r
  by_cases hlin : LinearIndependent ℚ colsFn
  · obtain ⟨rows_sub, hrows_det⟩ := linearIndependent_exists_nonvanishing_minor (K * R) colsFn hlin
    let rows : Fin (K * R) → ℕ × ℕ := fun idx => (rows_sub idx).1
    refine ⟨rows, fun idx => ?_, fun hdet0 => hrows_det ?_⟩
    · have hmem := Finset.mem_product.mp (rows_sub idx).2
      simp only [Finset.mem_range] at hmem
      exact ⟨Nat.lt_succ_iff.mp hmem.1, Nat.lt_succ_iff.mp hmem.2⟩
    · have hmat : (Matrix.of fun idx col => colsFn col (rows_sub idx)) =
          (laurentInterpMatrix S₀ A₀ (p - 1) K R rows).map (Int.castRingHom ℚ) := by
        ext idx col
        simp only [Matrix.of_apply, colsFn, Matrix.map_apply, Int.coe_castRingHom,
          laurentInterpMatrix, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_mul,
          u₁, u₂, rows]
        rw [pow_mul, pow_mul]
        push_cast
        rfl
      rw [hmat]
      change ((Int.castRingHom ℚ).mapMatrix (laurentInterpMatrix S₀ A₀ (p - 1) K R rows)).det = 0
      rw [← RingHom.map_det, hdet0, map_zero]
  · exfalso
    rw [Fintype.not_linearIndependent_iff] at hlin
    rcases hlin with ⟨c, hsum, col₀, hc0⟩
    have hR_pos : 0 < R := by omega
    let cKR : ℕ → ℕ → ℚ := fun k r =>
      if h : k < K ∧ r < R then c ⟨k * R + r, by nlinarith⟩ else 0
    let P : BivPoly := ∑ r ∈ Finset.range R,
      C (∑ k ∈ Finset.range K, C (cKR k r) * binomPoly k) * (X : BivPoly) ^ r
    have hP_coeff : ∀ r < R, P.coeff r = ∑ k ∈ Finset.range K, C (cKR k r) * binomPoly k := by
      intro r hr
      dsimp only [P]
      rw [poly_sum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single r]
      · simp
      · intro b _ hbr; simp [hbr.symm]
      · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr hr)
    have hP_ne : P ≠ 0 := by
      let r₀ := col₀.val % R
      let k₀ := col₀.val / R
      have hr0 : r₀ < R := Nat.mod_lt col₀.val hR_pos
      have hk0 : k₀ < K := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col₀.isLt (Nat.mul_comm K R))
      have hcKR0 : cKR k₀ r₀ ≠ 0 := by
        dsimp only [cKR]
        split_ifs with hkr
        · have hcol_eq : (⟨k₀ * R + r₀, by nlinarith⟩ : Fin (K * R)) = col₀ := by
            ext
            dsimp [k₀, r₀]
            rw [mul_comm, Nat.div_add_mod]
          convert hc0 using 1
          exact congrArg c hcol_eq
        · exact False.elim (hkr ⟨hk0, hr0⟩)
      let Sk := (Finset.range K).filter fun k => cKR k r₀ ≠ 0
      have hSk_ne : Sk.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk0, hcKR0⟩⟩
      let kmax := Sk.max' hSk_ne
      have hkmax_mem := Finset.max'_mem Sk hSk_ne
      have hkmax_spec := Finset.mem_filter.mp hkmax_mem
      have hkmax_max : ∀ k ∈ Sk, k ≤ kmax := fun k hk => Finset.le_max' Sk k hk
      have hcoeff_top : (P.coeff r₀).coeff kmax ≠ 0 := by
        rw [hP_coeff r₀ hr0, poly_sum_coeff]
        have hsum_single : (∑ k ∈ Finset.range K, (C (cKR k r₀) * binomPoly k).coeff kmax) =
            cKR kmax r₀ * (kmax.factorial : ℚ)⁻¹ := by
          rw [Finset.sum_eq_single kmax]
          · rw [coeff_C_mul, binomPoly_coeff_self]
          · intro k hk hkne
            rw [coeff_C_mul]
            rcases lt_or_gt_of_ne hkne with hlt | hgt
            · rw [coeff_eq_zero_of_natDegree_lt (by rw [binomPoly_natDegree]; exact hlt), mul_zero]
            · have hk_not : k ∉ Sk := fun hmem => by have := hkmax_max k hmem; omega
              have hck0 : cKR k r₀ = 0 := by
                by_contra hne
                exact hk_not (Finset.mem_filter.mpr ⟨hk, hne⟩)
              rw [hck0, zero_mul]
          · intro hmem; exfalso; exact hmem hkmax_spec.1
        rw [hsum_single]
        exact mul_ne_zero hkmax_spec.2 (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero kmax)))
      intro hP0
      apply hcoeff_top
      rw [hP0, coeff_zero, coeff_zero]
    have hP_degY : P.natDegree ≤ R - 1 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_
      dsimp only [P]
      rw [poly_sum_coeff]
      refine Finset.sum_eq_zero fun b hb => ?_
      simp only [coeff_C_mul_X_pow]
      have hbr : b ≠ r := by
        have := Finset.mem_range.mp hb
        omega
      simp [hbr.symm]
    have hP_degX : degX P ≤ K - 1 := by
      refine Finset.sup_le fun r _ => ?_
      by_cases hr : r < R
      · rw [hP_coeff r hr]
        refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun k hk => ?_)
        refine le_trans natDegree_mul_le ?_
        rw [natDegree_C, zero_add, binomPoly_natDegree]
        have := Finset.mem_range.mp hk
        omega
      · have h0 : P.coeff r = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, natDegree_zero]
        exact Nat.zero_le _
    have hvanish : ∀ ij ∈ Grid, evalXY P ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) = 0 := by
      intro ij hij
      have hsum_ij := congrFun hsum ⟨ij, hij⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum_ij
      have hev_P : evalXY P ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) =
          ∑ col : Fin (K * R), c col * colsFn col ⟨ij, hij⟩ := by
        have heval_sum : ∀ (s : Finset ℕ) (f : ℕ → BivPoly) (x y : ℚ),
            evalXY (∑ m ∈ s, f m) x y = ∑ m ∈ s, evalXY (f m) x y := by
          intro s f x y
          simp only [evalXY, Polynomial.map_sum]
          change (evalRingHom y) (∑ m ∈ s, (f m).map (evalRingHom x)) = _
          rw [map_sum]
          rfl
        dsimp only [P]
        rw [heval_sum]
        have hterm_r : ∀ r ∈ Finset.range R,
            evalXY (C (∑ k ∈ Finset.range K, C (cKR k r) * binomPoly k) * (X : BivPoly) ^ r)
              ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) =
            ∑ k ∈ Finset.range K, cKR k r *
              (((ij.1 * A₀ + ij.2 * S₀).choose k : ℕ) : ℚ) * (u₁ ^ ij.1 * u₂ ^ ij.2) ^ r := by
          intro r _
          rw [evalXY_mul, evalXY_C]
          have hY : evalXY ((X : BivPoly) ^ r : BivPoly) ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) =
              (u₁ ^ ij.1 * u₂ ^ ij.2) ^ r := by
            simp [evalXY]
          rw [hY]
          change (evalRingHom ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ))
              (∑ k ∈ Finset.range K, C (cKR k r) * binomPoly k) * _ = _
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          change ((C (cKR k r) * binomPoly k).eval ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ)) * _ = _
          rw [eval_mul, eval_C, eval_binomPoly_nat, mul_assoc]
        rw [Finset.sum_congr rfl hterm_r]
        rw [Finset.sum_comm]
        -- Reindex Fin K × Fin R to Fin (K * R)
        have hkr_sum : (∑ k ∈ Finset.range K, ∑ r ∈ Finset.range R,
            cKR k r * (((ij.1 * A₀ + ij.2 * S₀).choose k : ℕ) : ℚ) * (u₁ ^ ij.1 * u₂ ^ ij.2) ^ r) =
            ∑ col : Fin (K * R), c col * colsFn col ⟨ij, hij⟩ := by
          rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_congr rfl fun k _ => Fin.sum_univ_eq_sum_range _ R]
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun (kr : Fin K × Fin R) _ =>
              (⟨kr.1.val * R + kr.2.val, by have := kr.1.isLt; have := kr.2.isLt; nlinarith⟩ : Fin (K * R)))
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro ⟨k₁, r₁⟩ _ ⟨k₂, r₂⟩ _ heq
            have hv := congrArg Fin.val heq
            dsimp at hv
            have hk_eq : k₁ = k₂ := Fin.ext (by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith [r₁.isLt, r₂.isLt])
            have hr_eq : r₁ = r₂ := Fin.ext (by
              have h1 : k₁.val = k₂.val := congrArg Fin.val hk_eq
              nlinarith [r₁.isLt, r₂.isLt])
            exact Prod.ext hk_eq hr_eq
          · intro col _
            have hdiv : col.val / R < K := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R))
            have hmod : col.val % R < R := Nat.mod_lt col.val hR_pos
            refine ⟨(⟨col.val / R, hdiv⟩, ⟨col.val % R, hmod⟩), Finset.mem_univ _, ?_⟩
            ext; dsimp; rw [mul_comm, Nat.div_add_mod]
          · intro ⟨k, r⟩ _
            have hkr : k.val < K ∧ r.val < R := ⟨k.isLt, r.isLt⟩
            have hdiv : (k.val * R + r.val) / R = k.val := by
              rw [add_comm, Nat.mul_comm k.val R, Nat.add_mul_div_left _ _ hR_pos,
                Nat.div_eq_of_lt r.isLt, zero_add]
            have hmod : (k.val * R + r.val) % R = r.val := by
              rw [add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
            dsimp only [cKR, colsFn]
            split_ifs
            rw [hdiv, hmod]
            ring
        exact hkr_sum
      rw [hev_P, hsum_ij]
    have hzero_all : (gridZeroSet L S₀ A₀ u₁ u₂ P).card = (L + 1) ^ 2 := by
      have heq_grid : gridZeroSet L S₀ A₀ u₁ u₂ P = Grid := by
        ext ij
        simp only [gridZeroSet, Finset.mem_filter]
        exact ⟨fun h => h.1, fun h => ⟨h, hvanish ij h⟩⟩
      rw [heq_grid]
      simp [Grid, Finset.card_product, sq]
    dsimp only [u₁, u₂] at hzero_all
    have hzb := gridZeroSet_bound_strong hp hp5 hcop hLS hA0 (degX P + P.natDegree) P hP_ne le_rfl
    have hzb_mono : zeroBound L (degX P) P.natDegree ≤ zeroBound L (K - 1) (R - 1) := by
      dsimp only [zeroBound]
      set s1 := Nat.sqrt (8 * (L + 1) ^ 2 * degX P * P.natDegree)
      set s2 := Nat.sqrt (8 * (L + 1) ^ 2 * (K - 1) * (R - 1))
      have hsq : s1 ≤ s2 :=
        Nat.sqrt_le_sqrt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hP_degX) hP_degY)
      have h1 : degX P ≤ K - 1 := hP_degX
      have h2 : P.natDegree ≤ R - 1 := hP_degY
      have h3 : P.natDegree * (L + 1) ≤ (R - 1) * (L + 1) := Nat.mul_le_mul_right _ h2
      omega
    omega

private lemma fact_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    have hpow : n ^ n ≤ (n + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ n) n
    exact Nat.mul_le_mul_left (n + 1) (le_trans ih hpow)

private lemma real_log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← hsq, Real.log_pow]
    push_cast; rfl
  have hle : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs_pos
  linarith

private lemma real_log_five_gt_one : (1 : ℝ) < Real.log 5 := by
  have hexp : Real.exp 1 < 5 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hexp

private lemma real_log_six_lt_eight_seventh_log_five :
    Real.log 6 < (8 / 7 : ℝ) * Real.log 5 := by
  have hpow : ((6 : ℝ) ^ 7) < (5 : ℝ) ^ 8 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma padicValNat_coprime_rhs_bound
    (p S₀ A₀ K L R : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hAS0 : A₀ ≤ S₀) (hS0_ge2 : 2 ≤ S₀)
    (hK_eq : K = 144 * p ^ 2 * R) (hL_eq : L = 36 * p * R)
    (hR_ge_min : 20000000 * p ≤ R)
    (hR_ge_log : 20 * Real.log (S₀ : ℝ) ≤ (R : ℝ)) :
    (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) +
      (K * R : ℝ) * ((K : ℝ) * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ) +
        (((p - 1) * L * R : ℕ) : ℝ) * Real.log 6) <
      (49 / 128 : ℝ) * (144 * (p : ℝ) ^ 2) ^ 2 * (R : ℝ) ^ 4 * Real.log (p : ℝ) := by
  have hK_pos_N : 1 ≤ K := by rw [hK_eq]; nlinarith
  have hL_pos_N : 1 ≤ L := by rw [hL_eq]; nlinarith
  have hR_pos_N : 1 ≤ R := by omega
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos_N
  have hL_pos_R : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos_N
  have hR_pos_R : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos_N
  have hS0_pos_R : (0 : ℝ) < (S₀ : ℝ) := by exact_mod_cast (by omega : 0 < S₀)
  have hAS_pos_R : (0 : ℝ) < (A₀ : ℝ) + (S₀ : ℝ) := by positivity
  have hp_pos_R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogp_gt : (1 : ℝ) < Real.log (p : ℝ) :=
    lt_of_lt_of_le real_log_five_gt_one (Real.log_le_log (by norm_num) (by exact_mod_cast hp5))
  have hlog6_lt : Real.log 6 < (8 / 7 : ℝ) * Real.log (p : ℝ) :=
    lt_of_lt_of_le real_log_six_lt_eight_seventh_log_five
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast hp5)) (by norm_num))
  have hterm1 : (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) ≤ 3456 * (p : ℝ) ^ 3 * (R : ℝ) ^ 3 := by
    have hsqrt_KR : Real.sqrt ((K * R : ℕ) : ℝ) = 12 * (p : ℝ) * (R : ℝ) := by
      have hsq : ((K * R : ℕ) : ℝ) = (12 * (p : ℝ) * (R : ℝ)) ^ 2 := by
        rw [hK_eq]; push_cast; ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hl := real_log_le_two_sqrt
      (show (0 : ℝ) < ((K * R : ℕ) : ℝ) by exact_mod_cast Nat.mul_pos hK_pos_N hR_pos_N)
    rw [hsqrt_KR] at hl
    have hKR_eq : (K * R : ℝ) = 144 * (p : ℝ) ^ 2 * (R : ℝ) ^ 2 := by
      rw [hK_eq]; push_cast; ring
    calc (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ)
        ≤ (144 * (p : ℝ) ^ 2 * (R : ℝ) ^ 2) * (2 * (12 * (p : ℝ) * (R : ℝ))) := by
          rw [hKR_eq]; exact mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 3456 * (p : ℝ) ^ 3 * (R : ℝ) ^ 3 := by ring
  have hterm2 : (K * R : ℝ) * ((K : ℝ) * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ)) ≤
      72000 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3 +
        (1 / 1000 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 +
        (1 / 20 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 := by
    have hAS_le : ((L * (A₀ + S₀) : ℕ) : ℝ) ≤ (72 * (p : ℝ) * 1000) * ((R : ℝ) / 1000) * (S₀ : ℝ) := by
      have h1 : A₀ + S₀ ≤ 2 * S₀ := by omega
      have h2 : ((L * (A₀ + S₀) : ℕ) : ℝ) ≤ (L : ℝ) * (2 * (S₀ : ℝ)) := by
        exact_mod_cast Nat.mul_le_mul_left L h1
      have hL_eqR : (L : ℝ) = 36 * (p : ℝ) * (R : ℝ) := by rw [hL_eq]; push_cast; ring
      exact le_trans h2 (le_of_eq (by rw [hL_eqR]; ring))
    have hlog_LA : Real.log ((L * (A₀ + S₀) : ℕ) : ℝ) ≤
        72000 * (p : ℝ) + (R : ℝ) / 1000 + (R : ℝ) / 20 := by
      have hLA_pos : (0 : ℝ) < ((L * (A₀ + S₀) : ℕ) : ℝ) := by
        push_cast; exact mul_pos hL_pos_R hAS_pos_R
      have hlog_mono := Real.log_le_log hLA_pos hAS_le
      have h1_pos : (0 : ℝ) < 72 * (p : ℝ) * 1000 := by positivity
      have h2_pos : (0 : ℝ) < (R : ℝ) / 1000 := by positivity
      rw [Real.log_mul (mul_pos h1_pos h2_pos).ne' hS0_pos_R.ne',
        Real.log_mul h1_pos.ne' h2_pos.ne'] at hlog_mono
      have hlog1 : Real.log (72 * (p : ℝ) * 1000) ≤ 72000 * (p : ℝ) := by
        have := Real.log_le_sub_one_of_pos h1_pos; linarith
      have hlog2 : Real.log ((R : ℝ) / 1000) ≤ (R : ℝ) / 1000 := by
        have := Real.log_le_sub_one_of_pos h2_pos; linarith
      have hlog3 : Real.log (S₀ : ℝ) ≤ (R : ℝ) / 20 := by linarith
      linarith
    have hKKR : (K * R : ℝ) * (K : ℝ) = 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 3 := by
      rw [hK_eq]; push_cast; ring
    calc (K * R : ℝ) * ((K : ℝ) * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ))
        = 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 3 * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ) := by
          rw [← hKKR]; ring
      _ ≤ 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 3 * (72000 * (p : ℝ) + (R : ℝ) / 1000 + (R : ℝ) / 20) :=
          mul_le_mul_of_nonneg_left hlog_LA (by positivity)
      _ = 72000 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3 +
            (1 / 1000 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 +
            (1 / 20 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 := by ring
  have hterm3 : (K * R : ℝ) * ((((p - 1) * L * R : ℕ) : ℝ) * Real.log 6) ≤
      (288 / 7 : ℝ) * 144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 * Real.log (p : ℝ) := by
    have hp_le : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
    have hK_eqR : (K : ℝ) = 144 * (p : ℝ) ^ 2 * (R : ℝ) := by rw [hK_eq]; push_cast; ring
    have hL_eqR : (L : ℝ) = 36 * (p : ℝ) * (R : ℝ) := by rw [hL_eq]; push_cast; ring
    have hcoef_le : (K * R : ℝ) * (((p - 1) * L * R : ℕ) : ℝ) ≤
        36 * 144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 := by
      have h1 : (((p - 1) * L * R : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) * (L : ℝ) * (R : ℝ) := by
        push_cast; ring
      have h2 : (K * R : ℝ) * (((p - 1) * L * R : ℕ) : ℝ) =
          ((p - 1 : ℕ) : ℝ) * (36 * 144 * (p : ℝ) ^ 3 * (R : ℝ) ^ 4) := by
        rw [h1, hK_eqR, hL_eqR]; ring
      rw [h2]
      calc ((p - 1 : ℕ) : ℝ) * (36 * 144 * (p : ℝ) ^ 3 * (R : ℝ) ^ 4)
          ≤ (p : ℝ) * (36 * 144 * (p : ℝ) ^ 3 * (R : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right hp_le (by positivity)
        _ = 36 * 144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 := by ring
    calc (K * R : ℝ) * ((((p - 1) * L * R : ℕ) : ℝ) * Real.log 6)
        = ((K * R : ℝ) * (((p - 1) * L * R : ℕ) : ℝ)) * Real.log 6 := by ring
      _ ≤ (36 * 144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4) * ((8 / 7 : ℝ) * Real.log (p : ℝ)) :=
          mul_le_mul hcoef_le hlog6_lt.le (Real.log_pos (by norm_num)).le (by positivity)
      _ = (288 / 7 : ℝ) * 144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 * Real.log (p : ℝ) := by ring
  set M : ℝ := 144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4
  have hM_pos : 0 < M := by positivity
  set X : ℝ := M * Real.log (p : ℝ)
  have hX_pos : 0 < X := mul_pos hM_pos (lt_trans zero_lt_one hlogp_gt)
  have hR_min_real : (20000000 : ℝ) * (p : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_min
  have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hR3_abs : 3456 * (p : ℝ) ^ 3 * (R : ℝ) ^ 3 + 72000 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3 < 1 * X := by
    have h1 : 3456 * (p : ℝ) ^ 3 * (R : ℝ) ^ 3 ≤ 100 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3 := by
      have hp2_ge : (25 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith [hp_real]
      have hcoef : (3456 : ℝ) ≤ 100 * 144 ^ 2 * (p : ℝ) ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (p : ℝ) ^ 3 * (R : ℝ) ^ 3)
      linarith
    have h2 : 72100 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3 < M := by
      calc 72100 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3
          = (72100 * 144 * (p : ℝ)) * (144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 3) := by ring
        _ < (20000000 * (p : ℝ)) * (144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 3) := by
            refine mul_lt_mul_of_pos_right ?_ (by positivity); linarith
        _ ≤ (R : ℝ) * (144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right hR_min_real (by positivity)
        _ = M := by dsimp only [M]; ring
    calc 3456 * (p : ℝ) ^ 3 * (R : ℝ) ^ 3 + 72000 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3
        ≤ 72100 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3 := by linarith [h1]
      _ < M := h2
      _ = M * 1 := (mul_one M).symm
      _ < M * Real.log (p : ℝ) := mul_lt_mul_of_pos_left hlogp_gt hM_pos
      _ = 1 * X := by dsimp only [X]; ring
  have hrhs_12 : (1 / 1000 + 1 / 20 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 <
      ((1 / 1000 + 1 / 20 : ℝ) * 144) * X := by
    have hpos : 0 < ((1 / 1000 + 1 / 20 : ℝ) * 144) * M := by positivity
    calc (1 / 1000 + 1 / 20 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4
        = (((1 / 1000 + 1 / 20 : ℝ) * 144) * M) * 1 := by dsimp only [M]; ring
      _ < (((1 / 1000 + 1 / 20 : ℝ) * 144) * M) * Real.log (p : ℝ) :=
          mul_lt_mul_of_pos_left hlogp_gt hpos
      _ = ((1 / 1000 + 1 / 20 : ℝ) * 144) * X := by dsimp only [X]; ring
  have h12_lt : (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) +
      (K * R : ℝ) * ((K : ℝ) * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ)) <
      1 * X + ((1 / 1000 + 1 / 20 : ℝ) * 144) * X := by
    have h12_eq : 3456 * (p : ℝ) ^ 3 * (R : ℝ) ^ 3 +
        (72000 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3 +
          (1 / 1000 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 +
          (1 / 20 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4) =
        (3456 * (p : ℝ) ^ 3 * (R : ℝ) ^ 3 + 72000 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3) +
          (1 / 1000 + 1 / 20 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 := by ring
    exact lt_of_le_of_lt (add_le_add hterm1 hterm2)
      (h12_eq ▸ add_lt_add hR3_abs hrhs_12)
  have hterm3' : (K * R : ℝ) * ((((p - 1) * L * R : ℕ) : ℝ) * Real.log 6) ≤ (288 / 7 : ℝ) * X := by
    have heq : (288 / 7 : ℝ) * 144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 * Real.log (p : ℝ) = (288 / 7 : ℝ) * X := by
      dsimp only [X, M]; ring
    exact heq ▸ hterm3
  have hcoef_sum : (1 + (1 / 1000 + 1 / 20) * 144 + 288 / 7 : ℝ) < (49 / 128 : ℝ) * 144 := by norm_num
  have h123 : (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) +
      (K * R : ℝ) * ((K : ℝ) * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ) +
        (((p - 1) * L * R : ℕ) : ℝ) * Real.log 6) =
      (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) +
      (K * R : ℝ) * ((K : ℝ) * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ)) +
      (K * R : ℝ) * ((((p - 1) * L * R : ℕ) : ℝ) * Real.log 6) := by ring
  calc (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) +
        (K * R : ℝ) * ((K : ℝ) * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ) +
          (((p - 1) * L * R : ℕ) : ℝ) * Real.log 6)
      = _ := h123
    _ < (1 * X + ((1 / 1000 + 1 / 20 : ℝ) * 144) * X) + (288 / 7 : ℝ) * X :=
        add_lt_add_of_lt_of_le h12_lt hterm3'
    _ = (1 + (1 / 1000 + 1 / 20) * 144 + 288 / 7 : ℝ) * X := by ring
    _ < ((49 / 128 : ℝ) * 144) * X := mul_lt_mul_of_pos_right hcoef_sum hX_pos
    _ = (49 / 128 : ℝ) * (144 * (p : ℝ) ^ 2) ^ 2 * (R : ℝ) ^ 4 * Real.log (p : ℝ) := by
        dsimp only [X, M]; ring

private lemma padicValNat_coprime_contradiction
    (p S₀ A₀ K L R : ℕ) (rows : Fin (K * R) → ℕ × ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hAS0 : A₀ ≤ S₀) (hS0_ge2 : 2 ≤ S₀)
    (hK_eq : K = 144 * p ^ 2 * R) (hL_eq : L = 36 * p * R)
    (hR_ge_8 : 8 ≤ R) (hR_ge_min : 20000000 * p ≤ R)
    (hR_ge_log : 20 * Real.log (S₀ : ℝ) ≤ (R : ℝ))
    (hlow_val : K * (R - 1) * (K * (R - 1) + 1) / 2 ≤
      padicValNat p (laurentInterpMatrix S₀ A₀ (p - 1) K R rows).det.natAbs)
    (hup_det : (laurentInterpMatrix S₀ A₀ (p - 1) K R rows).det.natAbs ≤
      (K * R).factorial * ((L * (A₀ + S₀)) ^ K * 6 ^ ((p - 1) * L * R)) ^ (K * R))
    (hdet_ne : (laurentInterpMatrix S₀ A₀ (p - 1) K R rows).det ≠ 0) : False := by
  set D_abs := (laurentInterpMatrix S₀ A₀ (p - 1) K R rows).det.natAbs
  have hD_pos : 0 < D_abs := Int.natAbs_pos.mpr hdet_ne
  have hp_pow_le : p ^ (K * (R - 1) * (K * (R - 1) + 1) / 2) ≤ D_abs := by
    have : Fact p.Prime := ⟨hp⟩
    have hdvd : p ^ padicValNat p D_abs ∣ D_abs := by
      rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le hD_pos.ne').mpr le_rfl
    exact le_trans (Nat.pow_le_pow_right hp.pos hlow_val) (Nat.le_of_dvd hD_pos hdvd)
  have hcomb_nat : p ^ (K * (R - 1) * (K * (R - 1) + 1) / 2) ≤
      (K * R) ^ (K * R) * ((L * (A₀ + S₀)) ^ K * 6 ^ ((p - 1) * L * R)) ^ (K * R) :=
    le_trans hp_pow_le (le_trans hup_det (Nat.mul_le_mul_right _ (fact_le_pow_self (K * R))))
  have hK_pos_N : 1 ≤ K := by rw [hK_eq]; nlinarith
  have hL_pos_N : 1 ≤ L := by rw [hL_eq]; nlinarith
  have hcomb_real : ((p : ℝ) ^ (K * (R - 1) * (K * (R - 1) + 1) / 2)) ≤
      ((K * R : ℕ) : ℝ) ^ (K * R) *
        ((((L * (A₀ + S₀) : ℕ) : ℝ) ^ K * (6 : ℝ) ^ ((p - 1) * L * R)) ^ (K * R)) := by
    exact_mod_cast hcomb_nat
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos_N
  have hL_pos_R : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos_N
  have hAS_pos_R : (0 : ℝ) < (A₀ : ℝ) + (S₀ : ℝ) := by positivity
  have hlog_ineq := Real.log_le_log (by positivity) hcomb_real
  have hlog_lhs : Real.log ((p : ℝ) ^ (K * (R - 1) * (K * (R - 1) + 1) / 2)) =
      ((K * (R - 1) * (K * (R - 1) + 1) / 2 : ℕ) : ℝ) * Real.log (p : ℝ) := Real.log_pow _ _
  have hlog_rhs :
      Real.log (((K * R : ℕ) : ℝ) ^ (K * R) *
        ((((L * (A₀ + S₀) : ℕ) : ℝ) ^ K * (6 : ℝ) ^ ((p - 1) * L * R)) ^ (K * R))) =
      (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) +
        (K * R : ℝ) * ((K : ℝ) * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ) +
          (((p - 1) * L * R : ℕ) : ℝ) * Real.log 6) := by
    have h1 : (0 : ℝ) < ((K * R : ℕ) : ℝ) ^ (K * R) := pow_pos (by exact_mod_cast Nat.mul_pos hK_pos_N (by omega)) _
    have hLAS_pos : (0 : ℝ) < ((L * (A₀ + S₀) : ℕ) : ℝ) := by
      push_cast; exact mul_pos hL_pos_R hAS_pos_R
    have h2 : (0 : ℝ) < (((L * (A₀ + S₀) : ℕ) : ℝ) ^ K * (6 : ℝ) ^ ((p - 1) * L * R)) ^ (K * R) :=
      pow_pos (mul_pos (pow_pos hLAS_pos _) (by positivity)) _
    have h3 : (0 : ℝ) < ((L * (A₀ + S₀) : ℕ) : ℝ) ^ K := pow_pos hLAS_pos _
    have h4 : (0 : ℝ) < (6 : ℝ) ^ ((p - 1) * L * R) := by positivity
    rw [Real.log_mul h1.ne' h2.ne', Real.log_pow, Real.log_pow,
      Real.log_mul h3.ne' h4.ne', Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hlog_lhs, hlog_rhs] at hlog_ineq
  have hlhs_exp : (49 / 128 : ℝ) * (144 * (p : ℝ) ^ 2) ^ 2 * (R : ℝ) ^ 4 ≤
      ((K * (R - 1) * (K * (R - 1) + 1) / 2 : ℕ) : ℝ) := by
    have hdiv2 : 2 ∣ K * (R - 1) * (K * (R - 1) + 1) := by
      rcases Nat.even_or_odd (K * (R - 1)) with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm]; exact ⟨m * (m + m + 1), by ring⟩
      · rw [hm]; exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    obtain ⟨q, hq⟩ := hdiv2
    have hq_real : ((K * (R - 1) * (K * (R - 1) + 1) / 2 : ℕ) : ℝ) =
        ((K : ℝ) * ((R : ℝ) - 1) * ((K : ℝ) * ((R : ℝ) - 1) + 1)) / 2 := by
      rw [hq, Nat.mul_div_cancel_left _ (by decide)]
      have hqR : (2 : ℝ) * (q : ℝ) = ((K * (R - 1) * (K * (R - 1) + 1) : ℕ) : ℝ) := by
        exact_mod_cast hq.symm
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ R),
        Nat.cast_one] at hqR
      linarith
    rw [hq_real]
    have hR78 : (7 / 8 : ℝ) * (R : ℝ) ≤ (R : ℝ) - 1 := by
      have : (8 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_8
      linarith
    have hK_eqR : (K : ℝ) = 144 * (p : ℝ) ^ 2 * (R : ℝ) := by rw [hK_eq]; push_cast; ring
    have hmul_ge : (7 / 8 : ℝ) * (K : ℝ) * (R : ℝ) ≤ (K : ℝ) * ((R : ℝ) - 1) := by nlinarith
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
    calc (49 / 128 : ℝ) * (144 * (p : ℝ) ^ 2) ^ 2 * (R : ℝ) ^ 4
        = ((7 / 8 : ℝ) * (K : ℝ) * (R : ℝ)) ^ 2 / 2 := by rw [hK_eqR]; ring
      _ ≤ ((K : ℝ) * ((R : ℝ) - 1)) ^ 2 / 2 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmul_ge 2) (by norm_num)
      _ ≤ ((K : ℝ) * ((R : ℝ) - 1) * ((K : ℝ) * ((R : ℝ) - 1) + 1)) / 2 := by
          nlinarith [mul_nonneg hK_pos_R.le (sub_nonneg.mpr hR1)]
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    lt_trans zero_lt_one (lt_of_lt_of_le real_log_five_gt_one
      (Real.log_le_log (by norm_num) (by exact_mod_cast hp5)))
  have hlhs_bound : (49 / 128 : ℝ) * (144 * (p : ℝ) ^ 2) ^ 2 * (R : ℝ) ^ 4 * Real.log (p : ℝ) ≤
      ((K * (R - 1) * (K * (R - 1) + 1) / 2 : ℕ) : ℝ) * Real.log (p : ℝ) :=
    mul_le_mul_of_nonneg_right hlhs_exp hlogp_pos.le
  have hrhs_bound := padicValNat_coprime_rhs_bound p S₀ A₀ K L R hp hp5 hAS0 hS0_ge2
    hK_eq hL_eq hR_ge_min hR_ge_log
  exact lt_irrefl _ (lt_of_le_of_lt (le_trans hlhs_bound hlog_ineq) hrhs_bound)

private lemma padicValNat_coprime_two_log_bound (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ C_p : ℝ, 0 ≤ C_p ∧
      ∀ S₀ A₀ : ℕ, Nat.Coprime S₀ A₀ → 1 ≤ S₀ → 1 ≤ A₀ → 3 ^ A₀ < 2 ^ S₀ →
        (padicValNat p (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀)) : ℝ) ≤
          C_p * (Real.log (S₀ : ℝ)) ^ 2 := by
  let S_cut : ℕ := 10 ^ 18 * p ^ 4
  let C_small : ℝ := (p * S_cut : ℝ) / (Real.log 2) ^ 2
  let facR : ℝ := (20000000 * (p : ℝ)) / Real.log 2 + 20 + 1 / Real.log 2
  let C_large : ℝ := 144 * (p : ℝ) ^ 2 * facR ^ 2
  refine ⟨max C_small C_large, le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro S₀ A₀ hcop hS0 hA0 hlt0
  have hS0_ge2 : 2 ≤ S₀ := by
    by_contra hlt2
    have hS1 : S₀ = 1 := by omega
    have h3 : 3 ≤ 3 ^ A₀ := Nat.le_self_pow (by omega) 3
    rw [hS1] at hlt0
    omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogS_ge : Real.log 2 ≤ Real.log (S₀ : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hS0_ge2)
  have hlogS_pos : 0 < Real.log (S₀ : ℝ) := lt_of_lt_of_le hlog2_pos hlogS_ge
  have hAS0 : A₀ ≤ S₀ := by
    by_contra hnot
    have h2le3 : 2 ^ A₀ ≤ 3 ^ A₀ := Nat.pow_le_pow_left (by decide) A₀
    have h2lt : 2 ^ S₀ < 2 ^ A₀ := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  set E₀ := padicValNat p (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀))
  by_cases hsmall : S₀ ≤ S_cut
  · have hsub_pos : 0 < 2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀) := by
      rw [mul_comm (p - 1) S₀, mul_comm (p - 1) A₀, pow_mul, pow_mul]
      have hpow := Nat.pow_lt_pow_left hlt0 (by omega : p - 1 ≠ 0)
      omega
    have hp_fact : Fact p.Prime := ⟨hp⟩
    have hpow_dvd : p ^ E₀ ∣ (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀)) := by
      dsimp only [E₀]
      rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le hsub_pos.ne').mpr le_rfl
    have hpow_le : p ^ E₀ ≤ 2 ^ ((p - 1) * S₀) :=
      le_trans (Nat.le_of_dvd hsub_pos hpow_dvd) (Nat.sub_le _ _)
    have hE0_le_2 : 2 ^ E₀ ≤ 2 ^ (p * S_cut) := by
      have h2le : 2 ^ E₀ ≤ p ^ E₀ := Nat.pow_le_pow_left (by omega) E₀
      have h2mono : 2 ^ ((p - 1) * S₀) ≤ 2 ^ (p * S_cut) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.sub_le p 1) hsmall)
      exact le_trans h2le (le_trans hpow_le h2mono)
    have hE0_nat : E₀ ≤ p * S_cut := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hE0_le_2
    have hE0_real : (E₀ : ℝ) ≤ (p * S_cut : ℝ) := by exact_mod_cast hE0_nat
    have hlog_sq : 1 ≤ (Real.log (S₀ : ℝ)) ^ 2 / (Real.log 2) ^ 2 := by
      rw [one_le_div (pow_pos hlog2_pos 2)]
      exact pow_le_pow_left₀ hlog2_pos.le hlogS_ge 2
    calc (E₀ : ℝ) ≤ (p * S_cut : ℝ) * 1 := by linarith
      _ ≤ (p * S_cut : ℝ) * ((Real.log (S₀ : ℝ)) ^ 2 / (Real.log 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ = C_small * (Real.log (S₀ : ℝ)) ^ 2 := by dsimp [C_small]; ring
      _ ≤ max C_small C_large * (Real.log (S₀ : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · push Not at hsmall
    let R_min : ℕ := 20000000 * p
    let R : ℕ := max R_min (Nat.ceil (20 * Real.log (S₀ : ℝ)))
    let L : ℕ := 36 * p * R
    let K : ℕ := 144 * p ^ 2 * R
    have hR_ge_min : R_min ≤ R := le_max_left _ _
    have hR_ge_4 : 4 ≤ R := by
      have : 4 ≤ R_min := by dsimp [R_min]; omega
      omega
    have hR_ge_8 : 8 ≤ R := by
      have : 8 ≤ R_min := by dsimp [R_min]; omega
      omega
    have hR_ge_log : 20 * Real.log (S₀ : ℝ) ≤ (R : ℝ) := by
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right R_min _)
    have hR_upper : (R : ℝ) ≤ facR * Real.log (S₀ : ℝ) := by
      have hceil_lt : (Nat.ceil (20 * Real.log (S₀ : ℝ)) : ℝ) < 20 * Real.log (S₀ : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1 : (R : ℝ) ≤ (R_min : ℝ) + (20 * Real.log (S₀ : ℝ) + 1) := by
        dsimp only [R]
        rcases max_cases R_min (Nat.ceil (20 * Real.log (S₀ : ℝ))) with ⟨hmax, _⟩ | ⟨hmax, _⟩
        · rw [hmax]; linarith
        · rw [hmax]; linarith
      have hRmin_le : (R_min : ℝ) ≤ ((20000000 * (p : ℝ)) / Real.log 2) * Real.log (S₀ : ℝ) := by
        have : (R_min : ℝ) = 20000000 * (p : ℝ) := by dsimp [R_min]; push_cast; ring
        rw [this, div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
        exact mul_le_mul_of_nonneg_left hlogS_ge (by positivity)
      have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (S₀ : ℝ) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hlog2_pos]; linarith
      dsimp [facR]
      linarith
    have hK_pos : 1 ≤ K := by dsimp [K]; nlinarith
    have hL_pos : 1 ≤ L := by dsimp [L]; nlinarith
    have hLS : L < S₀ := by
      have hsqrt_ge : 10 ^ 9 * (p : ℝ) ^ 2 ≤ Real.sqrt (S₀ : ℝ) := by
        have hsq : (10 ^ 9 * (p : ℝ) ^ 2) ^ 2 ≤ (S₀ : ℝ) := by
          have : (S_cut : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hsmall.le
          have heq : (10 ^ 9 * (p : ℝ) ^ 2) ^ 2 = (S_cut : ℝ) := by
            dsimp [S_cut]; push_cast; ring
          linarith
        exact (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
      have hlog_sqrt := real_log_le_two_sqrt (by positivity : (0 : ℝ) < S₀)
      have hL_real : (L : ℝ) ≤ 36 * (p : ℝ) * ((R_min : ℝ) + 20 * Real.log (S₀ : ℝ) + 1) := by
        have hceil_lt : (Nat.ceil (20 * Real.log (S₀ : ℝ)) : ℝ) < 20 * Real.log (S₀ : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hR_le : (R : ℝ) ≤ (R_min : ℝ) + 20 * Real.log (S₀ : ℝ) + 1 := by
          dsimp only [R]
          rcases max_cases R_min (Nat.ceil (20 * Real.log (S₀ : ℝ))) with ⟨hmax, _⟩ | ⟨hmax, _⟩
          · rw [hmax]; linarith
          · rw [hmax]; linarith
        have hL_eq : (L : ℝ) = 36 * (p : ℝ) * (R : ℝ) := by dsimp [L]; push_cast; ring
        rw [hL_eq]
        exact mul_le_mul_of_nonneg_left hR_le (by positivity)
      have h1 : 36 * (p : ℝ) * (R_min : ℝ) + 36 * (p : ℝ) < (S₀ : ℝ) / 2 := by
        have hScut_lt : (S_cut : ℝ) < (S₀ : ℝ) := by exact_mod_cast hsmall
        have h1' : 36 * (p : ℝ) * (R_min : ℝ) + 36 * (p : ℝ) ≤ 720000036 * (p : ℝ) ^ 2 := by
          dsimp [R_min]; push_cast
          have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
          nlinarith
        have h2' : 720000036 * (p : ℝ) ^ 2 < (S_cut : ℝ) / 2 := by
          have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
          have hp2_pos : 0 < (p : ℝ) ^ 2 := by positivity
          have hScut_eq : (S_cut : ℝ) / 2 = (10 ^ 18 * (p : ℝ) ^ 2 / 2) * (p : ℝ) ^ 2 := by
            dsimp [S_cut]; push_cast; ring
          rw [hScut_eq]
          refine mul_lt_mul_of_pos_right ?_ hp2_pos
          nlinarith
        linarith
      have h2 : 36 * (p : ℝ) * (20 * Real.log (S₀ : ℝ)) < (S₀ : ℝ) / 2 := by
        have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
        have hS_sq : Real.sqrt (S₀ : ℝ) ^ 2 = (S₀ : ℝ) := Real.sq_sqrt (by positivity)
        have hsqrt_pos : 0 < Real.sqrt (S₀ : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hmul : 1440 * (p : ℝ) * Real.sqrt (S₀ : ℝ) < (S₀ : ℝ) / 2 := by
          nlinarith [hsqrt_ge, hS_sq]
        nlinarith [hlog_sqrt]
      have hL_lt_real : (L : ℝ) < (S₀ : ℝ) := by linarith
      exact_mod_cast hL_lt_real
    have hgrid_big : zeroBound L (K - 1) (R - 1) < (L + 1) ^ 2 := by
      dsimp only [zeroBound]
      have hsqrt_ub : Nat.sqrt (8 * (L + 1) ^ 2 * (K - 1) * (R - 1)) ≤ (L + 1) * (34 * p * R) := by
        have h1 : (K - 1) * (R - 1) ≤ 144 * p ^ 2 * R ^ 2 := by
          calc (K - 1) * (R - 1) ≤ K * R := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
            _ = 144 * p ^ 2 * R ^ 2 := by dsimp [K]; ring
        have hsq : 8 * (L + 1) ^ 2 * (K - 1) * (R - 1) ≤
            ((L + 1) * (34 * p * R)) * ((L + 1) * (34 * p * R)) := by
          calc 8 * (L + 1) ^ 2 * (K - 1) * (R - 1)
              = 8 * (L + 1) ^ 2 * ((K - 1) * (R - 1)) := by ring
            _ ≤ 8 * (L + 1) ^ 2 * (144 * p ^ 2 * R ^ 2) := Nat.mul_le_mul_left _ h1
            _ = (L + 1) ^ 2 * (1152 * p ^ 2 * R ^ 2) := by ring
            _ ≤ (L + 1) ^ 2 * (34 * p * R) ^ 2 := by
                refine Nat.mul_le_mul_left _ ?_
                have : 1152 * p ^ 2 * R ^ 2 ≤ 1156 * p ^ 2 * R ^ 2 := by
                  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
                simpa [mul_pow] using this
            _ = ((L + 1) * (34 * p * R)) * ((L + 1) * (34 * p * R)) := by ring
        exact le_trans (Nat.sqrt_le_sqrt hsq) (by rw [Nat.sqrt_eq])
      have hL_sq : (L + 1) ^ 2 = 1296 * p ^ 2 * R ^ 2 + 72 * p * R + 1 := by
        dsimp only [L]; ring
      have hprod : (L + 1) * (34 * p * R) = 1224 * p ^ 2 * R ^ 2 + 34 * p * R := by
        dsimp only [L]; ring
      have hlin_ub : (K - 1) + (R - 1) + (R - 1) * (L + 1) ≤ 144 * p ^ 2 * R + 36 * p * R ^ 2 + 2 * R := by
        have hRL : (R - 1) * (L + 1) ≤ R * (L + 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have hRmul : R * (L + 1) = 36 * p * R ^ 2 + R := by dsimp only [L]; ring
        have hK_le : K - 1 ≤ 144 * p ^ 2 * R := by dsimp only [K]; exact Nat.sub_le _ _
        have hR_le : R - 1 ≤ R := Nat.sub_le _ _
        omega
      have hgap : 144 * p ^ 2 * R + 36 * p * R ^ 2 + 2 * R < 72 * p ^ 2 * R ^ 2 + 38 * p * R + 1 := by
        have h1 : 144 * p ^ 2 * R ≤ 18 * p ^ 2 * R ^ 2 := by
          calc 144 * p ^ 2 * R = (18 * p ^ 2 * R) * 8 := by ring
            _ ≤ (18 * p ^ 2 * R) * R := Nat.mul_le_mul_left _ hR_ge_8
            _ = 18 * p ^ 2 * R ^ 2 := by ring
        have h2 : 36 * p * R ^ 2 ≤ 8 * p ^ 2 * R ^ 2 := by
          calc 36 * p * R ^ 2 ≤ (8 * 5) * p * R ^ 2 := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
            _ ≤ (8 * p) * p * R ^ 2 := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hp5))
            _ = 8 * p ^ 2 * R ^ 2 := by ring
        have h3 : 2 * R ≤ 38 * p * R := by
          calc 2 * R ≤ (38 * 5) * R := Nat.mul_le_mul_right _ (by decide)
            _ ≤ (38 * p) * R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 38 hp5)
        have h4 : 18 * p ^ 2 * R ^ 2 + 8 * p ^ 2 * R ^ 2 < 72 * p ^ 2 * R ^ 2 := by
          have hpR_pos : 0 < p ^ 2 * R ^ 2 := by positivity
          calc 18 * p ^ 2 * R ^ 2 + 8 * p ^ 2 * R ^ 2 = 26 * (p ^ 2 * R ^ 2) := by ring
            _ < 72 * (p ^ 2 * R ^ 2) := Nat.mul_lt_mul_of_pos_right (by decide) hpR_pos
            _ = 72 * p ^ 2 * R ^ 2 := by ring
        calc 144 * p ^ 2 * R + 36 * p * R ^ 2 + 2 * R
            ≤ 18 * p ^ 2 * R ^ 2 + 8 * p ^ 2 * R ^ 2 + 38 * p * R := by omega
          _ < 72 * p ^ 2 * R ^ 2 + 38 * p * R + 1 := by omega
      calc (K - 1) + (R - 1) + (R - 1) * (L + 1) + Nat.sqrt (8 * (L + 1) ^ 2 * (K - 1) * (R - 1))
          ≤ (144 * p ^ 2 * R + 36 * p * R ^ 2 + 2 * R) + (L + 1) * (34 * p * R) :=
            Nat.add_le_add hlin_ub hsqrt_ub
        _ < (72 * p ^ 2 * R ^ 2 + 38 * p * R + 1) + (1224 * p ^ 2 * R ^ 2 + 34 * p * R) := by
            rw [hprod]; exact Nat.add_lt_add_right hgap _
        _ = (L + 1) ^ 2 := by rw [hL_sq]; ring
    -- Either E₀ < K * (R - 1) (done!) or K * (R - 1) <= E₀ (contradiction!)
    by_cases hE_lt : E₀ ≤ K * (R - 1)
    · have hE_real : (E₀ : ℝ) ≤ (K : ℝ) * (R : ℝ) := by
        have : E₀ ≤ K * R := le_trans hE_lt (Nat.mul_le_mul_left K (Nat.sub_le _ _))
        exact_mod_cast this
      have hKR_real : (K : ℝ) * (R : ℝ) = 144 * (p : ℝ) ^ 2 * (R : ℝ) ^ 2 := by
        dsimp [K]; push_cast; ring
      have hR_sq : (R : ℝ) ^ 2 ≤ (facR * Real.log (S₀ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg R) hR_upper 2
      have hKR_bound : 144 * (p : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤ C_large * (Real.log (S₀ : ℝ)) ^ 2 := by
        dsimp [C_large]
        calc 144 * (p : ℝ) ^ 2 * (R : ℝ) ^ 2
            ≤ 144 * (p : ℝ) ^ 2 * (facR * Real.log (S₀ : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hR_sq (by positivity)
          _ = 144 * (p : ℝ) ^ 2 * facR ^ 2 * (Real.log (S₀ : ℝ)) ^ 2 := by ring
      exact le_trans hE_real (by
        rw [hKR_real]
        exact le_trans hKR_bound (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    · exfalso
      push Not at hE_lt
      obtain ⟨rows, hrows_le, hdet_ne⟩ :=
        exists_nonvanishing_minor_of_params p S₀ A₀ K R L hp hp5 hcop hLS hA0 hK_pos hR_ge_4 hgrid_big
      have hlow_val := laurent_padic_interp_matrix_valuation_lower_bound p S₀ A₀ K R (K * (R - 1))
        hp hp5 hcop hS0 hA0 hlt0 hK_pos (by omega) hE_lt.le le_rfl rows hdet_ne
      have hup_det := laurent_padic_interp_matrix_archimedean_bound S₀ A₀ (p - 1) K R L
        hL_pos (by omega) rows hrows_le
      exact padicValNat_coprime_contradiction p S₀ A₀ K L R rows hp hp5 hAS0 hS0_ge2
        rfl rfl hR_ge_8 hR_ge_min hR_ge_log hlow_val hup_det hdet_ne

/-- **Principal Declaration 4 (`unconditional_hasPadicTwoLogBound`):**
Unconditional effective Bugeaud-Laurent `p`-adic linear-forms bound: for every cutoff `B >= 5`,
there exists `C >= 0` satisfying `HasPadicTwoLogBound B C` (`v_p(2^S - 3^A) <= C * (log S)^2`
for all primes `5 <= p <= B`, `S >= 2`, `A >= 1`, `3^A < 2^S`). -/
theorem unconditional_hasPadicTwoLogBound :
    ∀ B : ℕ, 5 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ CollatzAnalytic.PadicPrimeGrowth.HasPadicTwoLogBound B C := by
  intro B _hB5
  let primesB := (Finset.Icc 5 B).filter Nat.Prime
  have hCp : ∀ p ∈ primesB, ∃ C_p : ℝ, 0 ≤ C_p ∧
      ∀ S₀ A₀ : ℕ, Nat.Coprime S₀ A₀ → 1 ≤ S₀ → 1 ≤ A₀ → 3 ^ A₀ < 2 ^ S₀ →
        (padicValNat p (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀)) : ℝ) ≤
          C_p * (Real.log (S₀ : ℝ)) ^ 2 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact padicValNat_coprime_two_log_bound p hp.2 hp.1.1
  let Cp : ℕ → ℝ := fun p => if hp : p ∈ primesB then Classical.choose (hCp p hp) else 0
  let C_sum : ℝ := ∑ p ∈ primesB, Cp p
  have hC_nonneg : 0 ≤ C_sum := by
    refine Finset.sum_nonneg fun p hp => ?_
    dsimp [Cp]
    simp only [hp, ↓reduceDIte]
    exact (Classical.choose_spec (hCp p hp)).1
  refine ⟨C_sum + 1 / Real.log 2, add_nonneg hC_nonneg (by positivity), ?_⟩
  intro p hp hp5 hpB S A hS2 hA1 hlt
  have hp_mem : p ∈ primesB := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hpB⟩, hp⟩
  have hstrip := lte_two_pow_sub_three_pow_gcd_strip p S A hp hp5 (by omega) hA1 hlt
  set g := Nat.gcd S A
  set S₀ := S / g
  set A₀ := A / g
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left A (by omega)
  have hcop0 : Nat.Coprime S₀ A₀ := Nat.coprime_div_gcd_div_gcd hg_pos
  have hg_dvd_S : g ∣ S := Nat.gcd_dvd_left S A
  have hg_dvd_A : g ∣ A := Nat.gcd_dvd_right S A
  have hS0_pos : 1 ≤ S₀ := Nat.div_pos (Nat.gcd_le_left A (by omega)) hg_pos
  have hA0_pos : 1 ≤ A₀ := Nat.div_pos (Nat.gcd_le_right S hA1) hg_pos
  have hS_eq : S₀ * g = S := Nat.div_mul_cancel hg_dvd_S
  have hA_eq : A₀ * g = A := Nat.div_mul_cancel hg_dvd_A
  have hlt0 : 3 ^ A₀ < 2 ^ S₀ := by
    by_contra hnot
    push Not at hnot
    have hpow : (2 ^ S₀) ^ g ≤ (3 ^ A₀) ^ g := Nat.pow_le_pow_left hnot g
    rw [← pow_mul, ← pow_mul, hS_eq, hA_eq] at hpow
    omega
  have hS0_le_S : S₀ ≤ S := Nat.div_le_self S g
  have hCp_spec := (Classical.choose_spec (hCp p hp_mem)).2 S₀ A₀ hcop0 hS0_pos hA0_pos hlt0
  have hCp_nonneg : 0 ≤ Cp p := by
    dsimp [Cp]; simp only [hp_mem, ↓reduceDIte]
    exact (Classical.choose_spec (hCp p hp_mem)).1
  have hCp_le_sum : Cp p ≤ C_sum := by
    refine Finset.single_le_sum (fun q hq => ?_) hp_mem
    dsimp [Cp]; simp only [hq, ↓reduceDIte]
    exact (Classical.choose_spec (hCp q hq)).1
  have hlogS0_nonneg : 0 ≤ Real.log (S₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hS0_pos)
  have hlogS0_le : Real.log (S₀ : ℝ) ≤ Real.log (S : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hS0_le_S)
  have hlog_sq_le : (Real.log (S₀ : ℝ)) ^ 2 ≤ (Real.log (S : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlogS0_nonneg hlogS0_le 2
  have hterm_cop : (padicValNat p (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀)) : ℝ) ≤
      C_sum * (Real.log (S : ℝ)) ^ 2 := by
    have h1 : (padicValNat p (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀)) : ℝ) ≤
        Cp p * (Real.log (S₀ : ℝ)) ^ 2 := by
      dsimp [Cp]; simp only [hp_mem, ↓reduceDIte]; exact hCp_spec
    calc (padicValNat p (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀)) : ℝ)
        ≤ Cp p * (Real.log (S₀ : ℝ)) ^ 2 := h1
      _ ≤ C_sum * (Real.log (S₀ : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hCp_le_sum (sq_nonneg _)
      _ ≤ C_sum * (Real.log (S : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hlog_sq_le hC_nonneg
  have hlog_g : (padicValNat p g : ℝ) ≤ (1 / Real.log 2) * (Real.log (S : ℝ)) ^ 2 := by
    have hp_pow : p ^ Nat.log p S ≤ S := Nat.pow_log_le_self p (by omega)
    have hp_powR : (p : ℝ) ^ Nat.log p S ≤ (S : ℝ) := by exact_mod_cast hp_pow
    have hlog_nat : (Nat.log p S : ℝ) * Real.log (p : ℝ) ≤ Real.log (S : ℝ) := by
      have := Real.log_le_log (by positivity) hp_powR
      rwa [Real.log_pow] at this
    have hlogp_gt : (1 : ℝ) < Real.log (p : ℝ) :=
      lt_of_lt_of_le real_log_five_gt_one (Real.log_le_log (by norm_num) (by exact_mod_cast hp5))
    have hlog_le_S : (Nat.log p S : ℝ) ≤ Real.log (S : ℝ) := by
      have : (Nat.log p S : ℝ) ≤ (Nat.log p S : ℝ) * Real.log (p : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hlogp_gt.le
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogS_ge : Real.log 2 ≤ Real.log (S : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hS2)
    have h1_le : 1 ≤ (1 / Real.log 2) * Real.log (S : ℝ) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hlog2_pos]; linarith [hlogS_ge]
    have hg_le_nat : (padicValNat p g : ℝ) ≤ (Nat.log p S : ℝ) := by exact_mod_cast hstrip.2
    calc (padicValNat p g : ℝ) ≤ Real.log (S : ℝ) := le_trans hg_le_nat hlog_le_S
      _ = Real.log (S : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.log (S : ℝ) * ((1 / Real.log 2) * Real.log (S : ℝ)) :=
          mul_le_mul_of_nonneg_left h1_le (le_trans hlog2_pos.le hlogS_ge)
      _ = (1 / Real.log 2) * (Real.log (S : ℝ)) ^ 2 := by ring
  have hcast_sum : (padicValNat p (2 ^ S - 3 ^ A) : ℝ) ≤
      (padicValNat p (2 ^ ((p - 1) * S₀) - 3 ^ ((p - 1) * A₀)) : ℝ) + (padicValNat p g : ℝ) := by
    exact_mod_cast hstrip.1
  linarith

/-! ## 5. Unconditional GPF Growth & CRT Multi-Prime Cycle-Seed Pinch -/

/-- **Principal Declaration 5 (`unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop`):**
Unconditional `P^+(2^S - 3^A) -> infty` as `S -> infty`: for every cutoff `B`, there exists `S₀`
such that for all `S >= S₀`, `A >= 1` with `3^A < 2^S`, `2^S - 3^A` has a prime divisor `q > B`. -/
theorem unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop :
    ∀ B : ℕ, ∃ S₀ : ℕ, ∀ S A : ℕ, S₀ ≤ S → 1 ≤ A → 3 ^ A < 2 ^ S →
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (2 ^ S - 3 ^ A) := by
  intro B
  obtain ⟨C, hC, hbl⟩ := unconditional_hasPadicTwoLogBound (max 5 B) (le_max_left _ _)
  obtain ⟨S₀, hS₀⟩ := bugeaud_laurent_pade14_gpf_tendsto_atTop (max 5 B) C hC hbl
  refine ⟨S₀, fun S A hS hA hlt => ?_⟩
  obtain ⟨q, hq, hq_gt, hq_dvd⟩ := hS₀ S A hS hA hlt
  exact ⟨q, hq, lt_of_le_of_lt (le_max_right 5 B) hq_gt, hq_dvd⟩

/-- **Principal Declaration 6 (`unconditional_gpf_crt_cycle_seed_pinch`):**
Connects `unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop` with
`MultiPrimeTransferExclusion` (`prod_primes_dvd_of_forall_dvd`,
`crt_multiprime_selPoly_exclusion`) and `linear_form_kappa14_tight_small` (`rhin1987`) for
short-interval cycle seeds `[2^71 + 1, X_cap]` (`barina2025`). -/
theorem unconditional_gpf_crt_cycle_seed_pinch
    (U V : List Bool) (a b : ℕ)
    (hsmooth : listStammerDet U V = (2 : ℤ) ^ a * (3 : ℤ) ^ b)
    (hdet_pos : 0 < listStammerDet U V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (hV_ones : 1 ≤ shortcutOnes V)
    (B : ℕ) :
    ∃ S₀ : ℕ, ∀ s : List Bool, true ∈ s →
      let w := asyncBlocksWord U V s
      S₀ ≤ w.length → 2 ≤ w.length → 3 ^ shortcutOnes w < 2 ^ w.length →
      ∀ P : Finset ℕ, (∀ r ∈ P, r.Prime ∧ 5 ≤ r) → (∀ r ∈ P, r ∣ cycleDen w) →
      ∃ q : ℕ, q.Prime ∧ max 5 B ≤ q ∧ B < q ∧ q ∣ cycleDen w ∧
        (2 : ℝ) ^ w.length / ((30 * 10 ^ 55 : ℝ) * (w.length : ℝ) ^ 14) ≤ (cycleDen w : ℝ) ∧
        (∀ x₀ X_cap : ℕ, 2 ^ 71 + 1 ≤ x₀ → x₀ ≤ X_cap →
          x₀ * cycleDen w = shortcutWordDrift w →
          (∀ [Fact q.Prime], blockTransferMat q w = 1) ∧
          (∏ r ∈ insert q P, r) ∣ asyncSelPoly U V s ∧
          ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (2 ^ 71 + 1 : ℤ) -
              (shortcutWordDrift U : ℤ) ≤
            (2 : ℤ) ^ a * (3 : ℤ) ^ b * ((asyncSelPoly U V s / cycleDen w : ℕ) : ℤ) ∧
          (2 : ℤ) ^ a * (3 : ℤ) ^ b * ((asyncSelPoly U V s / cycleDen w : ℕ) : ℤ) ≤
            ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (X_cap : ℤ) -
              (shortcutWordDrift U : ℤ)) ∧
        (2 ^ (s.count false * U.length) * 3 ^ (s.count true * shortcutOnes V) ≤
            (3 ^ shortcutOnes V - 2 ^ V.length) * ∏ r ∈ insert q P, r →
          ∀ x₀ : ℕ, ¬ (x₀ * cycleDen w = shortcutWordDrift w)) := by
  obtain ⟨S₀, hS₀⟩ := unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop (max 5 B)
  refine ⟨S₀, fun s hs_true => ?_⟩
  intro w hSw hS2 hlt P hP_prime hP_dvd
  have hw_ones : 1 ≤ shortcutOnes w := by
    change 1 ≤ shortcutOnes (asyncBlocksWord U V s)
    rw [asyncBlocksWord_shortcutOnes]
    have hs1 : 1 ≤ s.count true := List.count_pos_iff.mpr hs_true
    nlinarith
  obtain ⟨q, hq_prime, hq_gt, hq_dvd⟩ := hS₀ w.length (shortcutOnes w) hSw hw_ones hlt
  have hq5 : 5 ≤ q := le_trans (le_max_left 5 B) hq_gt.le
  have hqB : B < q := lt_of_le_of_lt (le_max_right 5 B) hq_gt
  have hq_max : max 5 B ≤ q := hq_gt.le
  have hq_D : q ∣ cycleDen w := hq_dvd
  have hP'_prime : ∀ r ∈ insert q P, r.Prime ∧ 5 ≤ r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrP
    · exact ⟨hq_prime, hq5⟩
    · exact hP_prime r hrP
  have hP'_dvd : ∀ r ∈ insert q P, r ∣ cycleDen w := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrP
    · exact hq_D
    · exact hP_dvd r hrP
  -- Rhin 1987 / Padé κ = 14 lower bound on cycleDen w
  have hD_pade : (2 : ℝ) ^ w.length / ((30 * 10 ^ 55 : ℝ) * (w.length : ℝ) ^ 14) ≤ (cycleDen w : ℝ) := by
    have hAS : shortcutOnes w ≤ w.length := shortcutOnes_le_length w
    have hlin := CollatzAnalytic.linear_form_kappa14_tight_small w.length (shortcutOnes w) (by omega) hAS
    have hlin_pos : 0 < (w.length : ℝ) * Real.log 2 - (shortcutOnes w : ℝ) * Real.log 3 := by
      have : Real.log ((3 : ℝ) ^ shortcutOnes w) < Real.log ((2 : ℝ) ^ w.length) :=
        Real.log_lt_log (by positivity) (by exact_mod_cast hlt)
      rw [Real.log_pow, Real.log_pow] at this
      linarith
    rw [abs_of_pos hlin_pos] at hlin
    have hD_cast : (cycleDen w : ℝ) = (2 : ℝ) ^ w.length - (3 : ℝ) ^ shortcutOnes w := by
      unfold cycleDen; rw [Nat.cast_sub hlt.le]; push_cast; rfl
    rw [hD_cast]
    have hmvt : (w.length : ℝ) * Real.log 2 - (shortcutOnes w : ℝ) * Real.log 3 ≤
        ((2 : ℝ) ^ w.length - (3 : ℝ) ^ shortcutOnes w) / (3 : ℝ) ^ shortcutOnes w := by
      have heq : (w.length : ℝ) * Real.log 2 - (shortcutOnes w : ℝ) * Real.log 3 =
          Real.log ((2 : ℝ) ^ w.length / (3 : ℝ) ^ shortcutOnes w) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      rw [heq]
      calc Real.log ((2 : ℝ) ^ w.length / (3 : ℝ) ^ shortcutOnes w)
          ≤ (2 : ℝ) ^ w.length / (3 : ℝ) ^ shortcutOnes w - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = ((2 : ℝ) ^ w.length - (3 : ℝ) ^ shortcutOnes w) / (3 : ℝ) ^ shortcutOnes w := by field_simp
    have hden_pos : 0 < (2 : ℝ) ^ w.length - (3 : ℝ) ^ shortcutOnes w := by
      have : (3 : ℝ) ^ shortcutOnes w < (2 : ℝ) ^ w.length := by exact_mod_cast hlt
      linarith
    by_cases hhalf : (2 : ℝ) ^ w.length / 2 ≤ (3 : ℝ) ^ shortcutOnes w
    · have hmvt2 : (w.length : ℝ) * Real.log 2 - (shortcutOnes w : ℝ) * Real.log 3 ≤
          ((2 : ℝ) ^ w.length - (3 : ℝ) ^ shortcutOnes w) / ((2 : ℝ) ^ w.length / 2) :=
        le_trans hmvt (div_le_div_of_nonneg_left hden_pos.le (by positivity) hhalf)
      have hdiv_ge : (1 : ℝ) / ((15 * 10 ^ 55 : ℝ) * (w.length : ℝ) ^ 14) ≤
          (w.length : ℝ) * Real.log 2 - (shortcutOnes w : ℝ) * Real.log 3 :=
        (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hlin)
      have hcomb := le_trans hdiv_ge hmvt2
      calc (2 : ℝ) ^ w.length / ((30 * 10 ^ 55 : ℝ) * (w.length : ℝ) ^ 14)
          = (1 / ((15 * 10 ^ 55 : ℝ) * (w.length : ℝ) ^ 14)) * ((2 : ℝ) ^ w.length / 2) := by ring
        _ ≤ (((2 : ℝ) ^ w.length - (3 : ℝ) ^ shortcutOnes w) / ((2 : ℝ) ^ w.length / 2)) *
              ((2 : ℝ) ^ w.length / 2) := mul_le_mul_of_nonneg_right hcomb (by positivity)
        _ = (2 : ℝ) ^ w.length - (3 : ℝ) ^ shortcutOnes w := by
            have hne : (2 : ℝ) ^ w.length / 2 ≠ 0 := by positivity
            field_simp [hne]
    · push Not at hhalf
      have hS14 : (1 : ℝ) ≤ (15 * 10 ^ 55 : ℝ) * (w.length : ℝ) ^ 14 := by
        have h1 : (1 : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast (by omega : 1 ≤ w.length)
        have h14 : (1 : ℝ) ≤ (w.length : ℝ) ^ 14 := one_le_pow₀ h1
        nlinarith
      calc (2 : ℝ) ^ w.length / ((30 * 10 ^ 55 : ℝ) * (w.length : ℝ) ^ 14)
          = ((2 : ℝ) ^ w.length / 2) * (1 / ((15 * 10 ^ 55 : ℝ) * (w.length : ℝ) ^ 14)) := by ring
        _ ≤ ((2 : ℝ) ^ w.length / 2) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hS14) (by positivity)
        _ ≤ (2 : ℝ) ^ w.length - (3 : ℝ) ^ shortcutOnes w := by linarith
  refine ⟨q, hq_prime, hq_max, hqB, hq_D, hD_pade, ?_, ?_⟩
  · intro x₀ X_cap hx_lo hx_hi hcyc
    have hdvd_cyc : cycleDen w ∣ shortcutWordDrift w := ⟨x₀, by linarith⟩
    have hprod_dvd : (∏ r ∈ insert q P, r) ∣ asyncSelPoly U V s := by
      refine prod_primes_dvd_of_forall_dvd (insert q P) _ (fun r hr => (hP'_prime r hr).1) ?_
      intro r hr
      exact smooth_det_prime_dvd_selPoly_of_dvd_drift U V a b hsmooth s r
        (hP'_prime r hr).1 (hP'_prime r hr).2 hlt (hP'_dvd r hr) (dvd_trans (hP'_dvd r hr) hdvd_cyc)
    have hD_pos : 0 < cycleDen w := by unfold cycleDen; omega
    have hsel_dvd : cycleDen w ∣ asyncSelPoly U V s := by
      have hid := asyncBlocksWord_drift_det_identity U V s
      have hD_def : ((cycleDen w : ℕ) : ℤ) = (2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w := by
        unfold cycleDen; rw [Nat.cast_sub hlt.le]; push_cast; rfl
      change ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift w : ℤ) -
          (shortcutWordDrift U : ℤ) * ((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w) =
          listStammerDet U V * (asyncSelPoly U V s : ℤ) at hid
      rw [hsmooth, ← hD_def] at hid
      have hdvdZ : ((cycleDen w : ℕ) : ℤ) ∣ (shortcutWordDrift w : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_cyc
      have hmulZ : ((cycleDen w : ℕ) : ℤ) ∣ ((2 ^ a * 3 ^ b : ℕ) : ℤ) * (asyncSelPoly U V s : ℤ) := by
        push_cast; rw [← hid]; exact dvd_sub (dvd_mul_of_dvd_right hdvdZ _) (dvd_mul_left _ _)
      have hmulN : cycleDen w ∣ (2 ^ a * 3 ^ b) * asyncSelPoly U V s := Int.natCast_dvd.mp hmulZ
      have hc2 : Nat.Coprime (cycleDen w) 2 := by
        have h2even : 2 ^ w.length % 2 = 0 := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ w.length)
          rw [hk, pow_succ, Nat.mul_mod_left]
        have h3odd : 3 ^ shortcutOnes w % 2 = 1 := by
          generalize shortcutOnes w = m
          induction m with
          | zero => decide
          | succ m ihm => rw [pow_succ, Nat.mul_mod, ihm]
        have hodd : cycleDen w % 2 = 1 := by unfold cycleDen; omega
        exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd => by
          have := Nat.mod_eq_zero_of_dvd hd; omega).symm
      have hc3 : Nat.Coprime (cycleDen w) 3 := by
        have h3div : 3 ^ shortcutOnes w % 3 = 0 := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hw_ones
          rw [hk, pow_succ, Nat.mul_mod_left]
        have h2nd : 2 ^ w.length % 3 ≠ 0 := by
          intro hd
          have := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hd)
          omega
        have hnd : ¬ 3 ∣ cycleDen w := by unfold cycleDen; intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
        exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd).symm
      have hcop : Nat.Coprime (cycleDen w) (2 ^ a * 3 ^ b) :=
        (hc2.pow_right a).mul_right (hc3.pow_right b)
      exact hcop.dvd_of_dvd_mul_left hmulN
    have hid_div : ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x₀ : ℤ) - (shortcutWordDrift U : ℤ) =
        (2 : ℤ) ^ a * (3 : ℤ) ^ b * ((asyncSelPoly U V s / cycleDen w : ℕ) : ℤ) := by
      have hid := asyncBlocksWord_drift_det_identity U V s
      have hD_def : ((cycleDen w : ℕ) : ℤ) = (2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w := by
        unfold cycleDen; rw [Nat.cast_sub hlt.le]; push_cast; rfl
      change ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift w : ℤ) -
          (shortcutWordDrift U : ℤ) * ((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w) =
          listStammerDet U V * (asyncSelPoly U V s : ℤ) at hid
      rw [hsmooth, ← hD_def] at hid
      have hdrift_eq : (shortcutWordDrift w : ℤ) = (x₀ : ℤ) * (cycleDen w : ℤ) := by
        exact_mod_cast hcyc.symm
      have hsel_eq : (asyncSelPoly U V s : ℤ) =
          ((asyncSelPoly U V s / cycleDen w : ℕ) : ℤ) * (cycleDen w : ℤ) := by
        exact_mod_cast (Nat.div_mul_cancel hsel_dvd).symm
      rw [hdrift_eq, hsel_eq] at hid
      have hmul_eq : (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x₀ : ℤ) -
            (shortcutWordDrift U : ℤ)) * (cycleDen w : ℤ) =
          ((2 : ℤ) ^ a * (3 : ℤ) ^ b * ((asyncSelPoly U V s / cycleDen w : ℕ) : ℤ)) * (cycleDen w : ℤ) := by
        calc (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x₀ : ℤ) -
              (shortcutWordDrift U : ℤ)) * (cycleDen w : ℤ)
            = ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * ((x₀ : ℤ) * (cycleDen w : ℤ)) -
                (shortcutWordDrift U : ℤ) * (cycleDen w : ℤ) := by ring
          _ = (2 : ℤ) ^ a * (3 : ℤ) ^ b *
                (((asyncSelPoly U V s / cycleDen w : ℕ) : ℤ) * (cycleDen w : ℤ)) := hid
          _ = ((2 : ℤ) ^ a * (3 : ℤ) ^ b * ((asyncSelPoly U V s / cycleDen w : ℕ) : ℤ)) *
                (cycleDen w : ℤ) := by ring
      exact mul_right_cancel₀ (by exact_mod_cast hD_pos.ne') hmul_eq
    have hDU_pos : (0 : ℤ) < (2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U := by
      have : (3 : ℤ) ^ shortcutOnes U < (2 : ℤ) ^ U.length := by exact_mod_cast hU_sub
      linarith
    have hx_loZ : (2 ^ 71 + 1 : ℤ) ≤ (x₀ : ℤ) := by exact_mod_cast hx_lo
    have hx_hiZ : (x₀ : ℤ) ≤ (X_cap : ℤ) := by exact_mod_cast hx_hi
    refine ⟨fun [Fact q.Prime] => cycle_implies_blockTransferMat_eq_one q hq5 w hlt hq_D hdvd_cyc,
      hprod_dvd, ?_, ?_⟩
    · rw [← hid_div]
      nlinarith
    · rw [← hid_div]
      nlinarith
  · intro hprod_big x₀ hcyc
    have hdvd_cyc : cycleDen w ∣ shortcutWordDrift w := ⟨x₀, by linarith⟩
    exact crt_multiprime_selPoly_exclusion U V a b hsmooth hdet_pos hU_sub hV_sup s hs_true hlt
      (insert q P) hP'_prime hP'_dvd hprod_big hdvd_cyc

end CollatzAnalytic.PadicTwoLogUnconditional




