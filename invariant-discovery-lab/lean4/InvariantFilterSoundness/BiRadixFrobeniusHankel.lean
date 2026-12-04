/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import InvariantFilterSoundness.DualRadixCarryConservation
import InvariantFilterSoundness.BalancedInteriorCompleteness
import InvariantFilterSoundness.NewmanQuotientCycleRigidity

/-!
# Bi-Radix `(2, 3)` Curves, Frobenius Defect & Hankel Antidiagonal Rigidity (`BiRadixFrobeniusHankel`)

Formalises Track B and the anti-pseudorandomness pillars (`carlson1921`, `schafke-singer2019`, `tao2019`):
1. `parseval_boolean_defect_iff_zero_one_coeffs`: `E₂(P) - P(1) ≥ 0` with equality iff `isNewmanPoly P`.
2. `frobenius_defect_autocorrelation_and_char_zero_clash`: exact `2`-Frobenius autocorrelation
   polynomial `(f_n^2 - f_n(X^2)) / 2`, `eval 1 = C(s₂(n), 2)`, and char-`0` clash `(α+1)^2 ≠ α^2 + 1`.
3. `ternary_frey_carry_curve_step_identity`: `ternPoly n ∈ {0, 1, 2}[Y]`, carry-free `g_{3n+1} = Y g_n + 1`,
   downward curve `2^k g_{T_odd(n)} - (Y g_n + 1) = (3 - Y) C_n^(3)(Y)` with non-negative coefficients,
   and Foil `F1` (`3n - 1`) upward borrow obstruction.
4. `biradix_downward_ternary_carry_floor_and_asymmetry`: exact universal constant-carry floor
   `C_n^(3)(0) = (4^⌈k/2⌉ - 1) / 3 ≥ 1` (`∀ n` odd) vs infinite base-`2` fibbinary carry-free family.
5. `biradix_glued_cycle_characteristic_system`: simultaneous `(X^S - (X+1)^m)` base-`2` and
   `(2^S - Y^m)` base-`3` cycle equations glued via `f_{x_t}(2) = g_{x_t}(3) = x_t`.
6. `hankel_determinant_unit_antidiagonal_rigidity`: universal `det H_D(f_n) = (-1)^{D(D+1)/2}`
   (`|det| = 1`, zero above `D`), invariant across all Foil `F6` balanced-interior witnesses.
7. `gowers_u2_bit_energy_and_biradix_hankel_synthesis`: `(2 L₂(n) - 1) E₂(f_n^2) ≥ s₂(n)^4`
   synthesised with unit Hankel rigidity, ternary carry positivity, and cycle residual divergence.
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial Matrix

/-- Exact `2`-Frobenius autocorrelation defect polynomial `∑_{i < j} c_i c_j X^{i + j}`. -/
noncomputable def frobeniusAutocorrPoly (P : Polynomial ℤ) : Polynomial ℤ :=
  ∑ i ∈ P.support, ∑ j ∈ P.support.filter (i < ·),
    Polynomial.C (P.coeff i * P.coeff j) * Polynomial.X ^ (i + j)

/-- Base-`3` generating polynomial `g_n(Y) ∈ {0, 1, 2}[Y]` (`g_n(3) = n`, `g_n(1) = s₃(n)`). -/
noncomputable def ternPoly (n : ℕ) : Polynomial ℤ :=
  if h : n = 0 then 0
  else Polynomial.C ((n % 3 : ℕ) : ℤ) + Polynomial.X * ternPoly (n / 3)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Integer encoding base-`3` carries emitted when computing `2 * a + c` (`c ∈ {0, 1}`). -/
def ternDoubleCarryBits (a : ℕ) (c : Bool) : ℕ :=
  if h : a = 0 then 0
  else
    let sum := 2 * (a % 3) + (if c then 1 else 0)
    let c' := decide (3 ≤ sum)
    (if c' then 1 else 0) + 3 * ternDoubleCarryBits (a / 3) c'
termination_by a
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Non-negative polynomial tracking all base-`3` carries along `k` doublings `m ↦ 2^k * m`. -/
noncomputable def ternPowTwoCarryPoly (m : ℕ) : ℕ → Polynomial ℤ
  | 0 => 0
  | k + 1 =>
    2 * ternPowTwoCarryPoly m k + ternPoly (ternDoubleCarryBits (2 ^ k * m) false)

/-- Base-`3` downward Syracuse carry polynomial `C_n^{(3)}(Y)`. -/
noncomputable def ternSyracuseCarryPoly (n : ℕ) : Polynomial ℤ :=
  ternPowTwoCarryPoly (syracuseOdd n) (padicValNat 2 (3 * n + 1))

/-- `(N + 1) × (N + 1)` integer Hankel matrix `H_{i,j}(P) = coeff_{i + j}(P)`. -/
noncomputable def hankelMatrix (P : Polynomial ℤ) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ :=
  fun i j => P.coeff (i.val + j.val)

@[simp] lemma ternPoly_zero : ternPoly 0 = 0 := by rw [ternPoly]; simp

lemma ternPoly_ne_zero_eq {n : ℕ} (hn : n ≠ 0) :
    ternPoly n = Polynomial.C ((n % 3 : ℕ) : ℤ) + Polynomial.X * ternPoly (n / 3) := by
  conv_lhs => rw [ternPoly]
  simp [hn]

lemma ternPoly_step_decomp (n : ℕ) :
    ternPoly n = Polynomial.C ((n % 3 : ℕ) : ℤ) + Polynomial.X * ternPoly (n / 3) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact ternPoly_ne_zero_eq hn

lemma ternPoly_three_mul_add_rem {q r : ℕ} (hr : r < 3) :
    ternPoly (3 * q + r) = Polynomial.C (r : ℤ) + Polynomial.X * ternPoly q := by
  rcases eq_or_ne (3 * q + r) 0 with h0 | hne
  · have hq : q = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hq; subst hr0; simp
  · rw [ternPoly_ne_zero_eq hne]
    have hmod : (3 * q + r) % 3 = r := by omega
    have hdiv : (3 * q + r) / 3 = q := by omega
    rw [hmod, hdiv]

@[simp] lemma ternDoubleCarryBits_zero (c : Bool) : ternDoubleCarryBits 0 c = 0 := by
  rw [ternDoubleCarryBits]; simp

lemma ternDoubleCarryBits_step {a : ℕ} (ha : a ≠ 0) (c : Bool) :
    ternDoubleCarryBits a c =
      (if decide (3 ≤ 2 * (a % 3) + if c then 1 else 0) then 1 else 0) +
        3 * ternDoubleCarryBits (a / 3)
          (decide (3 ≤ 2 * (a % 3) + if c then 1 else 0)) := by
  conv_lhs => rw [ternDoubleCarryBits]
  simp [ha]

private lemma sum_poly_coeff_br {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma sum_poly_eval_br {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℤ) (z : ℤ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

/-- **Theorem 1 (Parseval Boolean Defect `IFF` Characterisation):**
For every integer polynomial `P ∈ ℤ[X]`, `E₂(P) - P(1) ≥ 0`, with exact equality `E₂(P) = P(1)`
if and only if `P ∈ {0, 1}[X]` (`isNewmanPoly P`). -/
theorem parseval_boolean_defect_iff_zero_one_coeffs (P : Polynomial ℤ) :
    0 ≤ polyEnergy2 P - P.eval 1 ∧
    (polyEnergy2 P = P.eval 1 ↔ isNewmanPoly P) := by
  have hev1 : P.eval 1 = ∑ i ∈ P.support, P.coeff i := by
    rw [Polynomial.eval_eq_sum]
    simp [Polynomial.sum]
  have hdiff_eq : polyEnergy2 P - P.eval 1 =
      ∑ i ∈ P.support, ((P.coeff i) ^ 2 - P.coeff i) := by
    rw [polyEnergy2, hev1, ← Finset.sum_sub_distrib]
  have hterm_nn : ∀ i ∈ P.support, 0 ≤ (P.coeff i) ^ 2 - P.coeff i := by
    intro i _
    have hlt0_or_ge1 : P.coeff i ≤ 0 ∨ 1 ≤ P.coeff i := by omega
    rcases hlt0_or_ge1 with h0 | h1 <;> nlinarith
  have hge0 : 0 ≤ polyEnergy2 P - P.eval 1 := by
    rw [hdiff_eq]
    exact Finset.sum_nonneg hterm_nn
  refine ⟨hge0, ?_⟩
  constructor
  · intro heq i
    have hsum0 : ∑ j ∈ P.support, ((P.coeff j) ^ 2 - P.coeff j) = 0 := by
      rw [← hdiff_eq, heq, sub_self]
    by_cases hi : i ∈ P.support
    · have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 i hi
      have hmul : P.coeff i * (P.coeff i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with hz | h1
      · exact Or.inl hz
      · exact Or.inr (sub_eq_zero.mp h1)
    · left
      exact Polynomial.notMem_support_iff.mp hi
  · intro hnew
    have hsum0 : ∑ i ∈ P.support, ((P.coeff i) ^ 2 - P.coeff i) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i _
      rcases hnew i with h | h <;> simp [h]
    rw [← hdiff_eq] at hsum0
    linarith

/-- **Theorem 2 (2-Frobenius Autocorrelation Defect & Characteristic-0 Separation):**
For all `n : ℕ`:
1. `2 * frobeniusAutocorrPoly (binPoly n) = (binPoly n)^2 - (binPoly n).comp (X^2)` in `ℤ[X]`,
2. all coefficients of `frobeniusAutocorrPoly (binPoly n)` are non-negative,
3. evaluating at `X = 1` recovers `(popcount2 n).choose 2`, and
4. over `ℂ`, every root `α` of `X^S = (X + 1)^m` (`1 ≤ m < S`) satisfies `(α+1)^2 - (α^2 + 1) = 2α ≠ 0`. -/
theorem frobenius_defect_autocorrelation_and_char_zero_clash (n : ℕ) :
    2 * frobeniusAutocorrPoly (binPoly n) =
      (binPoly n) ^ 2 - (binPoly n).comp (Polynomial.X ^ 2) ∧
    (∀ k : ℕ, 0 ≤ (frobeniusAutocorrPoly (binPoly n)).coeff k) ∧
    (frobeniusAutocorrPoly (binPoly n)).eval 1 = ((popcount2 n).choose 2 : ℤ) ∧
    (∀ S m : ℕ, 1 ≤ m → m < S → ∀ α : ℂ, α ^ S = (α + 1) ^ m →
      (α + 1) ^ 2 - (α ^ 2 + 1) = 2 * α ∧ 2 * α ≠ 0) := by
  set P := binPoly n
  have hnew : isNewmanPoly P := (binPoly_coeff_zero_or_one_and_evals n).1
  have hsq_coeff : ∀ i : ℕ, P.coeff i ^ 2 = P.coeff i := by
    intro i
    rcases hnew i with h | h <;> simp [h]
  have hid : 2 * frobeniusAutocorrPoly P = P ^ 2 - P.comp (Polynomial.X ^ 2) := by
    have hcomp : P.comp (Polynomial.X ^ 2) =
        ∑ i ∈ P.support, Polynomial.C (P.coeff i) * Polynomial.X ^ (2 * i) := by
      conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
      rw [Polynomial.sum_comp]
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, ← pow_mul]
    have hpsq : P ^ 2 =
        ∑ i ∈ P.support, ∑ j ∈ P.support, Polynomial.C (P.coeff i * P.coeff j) * Polynomial.X ^ (i + j) := by
      rw [sq]
      conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [Polynomial.C_mul, pow_add]
      ring
    have hdiag_split :
        ∀ i ∈ P.support,
          (∑ j ∈ P.support, Polynomial.C (P.coeff i * P.coeff j) * Polynomial.X ^ (i + j)) =
          Polynomial.C (P.coeff i) * Polynomial.X ^ (2 * i) +
            (∑ j ∈ P.support.filter (i < ·),
              Polynomial.C (P.coeff i * P.coeff j) * Polynomial.X ^ (i + j)) +
            (∑ j ∈ P.support.filter (· < i),
              Polynomial.C (P.coeff i * P.coeff j) * Polynomial.X ^ (i + j)) := by
      intro i hi
      have h1 : P.support = insert i (P.support.erase i) := (Finset.insert_erase hi).symm
      have hsub : P.support.erase i = P.support.filter (i < ·) ∪ P.support.filter (· < i) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hne, hj⟩
          rcases lt_or_gt_of_ne (Ne.symm hne) with hlt | hgt
          · exact Or.inl ⟨hj, hlt⟩
          · exact Or.inr ⟨hj, hgt⟩
        · rintro (⟨hj, hlt⟩ | ⟨hj, hgt⟩) <;> exact ⟨by omega, hj⟩
      have hdisj : Disjoint (P.support.filter (i < ·)) (P.support.filter (· < i)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter] at hj1 hj2
        omega
      conv_lhs => rw [h1]
      rw [Finset.sum_insert (Finset.notMem_erase i P.support), hsub, Finset.sum_union hdisj]
      have hd : Polynomial.C (P.coeff i * P.coeff i) * Polynomial.X ^ (i + i) =
          Polynomial.C (P.coeff i) * Polynomial.X ^ (2 * i) := by
        rw [← sq, hsq_coeff i, two_mul]
      rw [hd]
      ring
    have hswap :
        (∑ i ∈ P.support, ∑ j ∈ P.support.filter (· < i),
          Polynomial.C (P.coeff i * P.coeff j) * Polynomial.X ^ (i + j)) =
        frobeniusAutocorrPoly P := by
      unfold frobeniusAutocorrPoly
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      split_ifs with hij
      · rw [mul_comm (P.coeff j) (P.coeff i), add_comm j i]
      · rfl
    rw [hpsq]
    have hsum_all :
        (∑ i ∈ P.support, ∑ j ∈ P.support, Polynomial.C (P.coeff i * P.coeff j) * Polynomial.X ^ (i + j)) =
        (∑ i ∈ P.support, Polynomial.C (P.coeff i) * Polynomial.X ^ (2 * i)) +
          frobeniusAutocorrPoly P +
          (∑ i ∈ P.support, ∑ j ∈ P.support.filter (· < i),
            Polynomial.C (P.coeff i * P.coeff j) * Polynomial.X ^ (i + j)) := by
      calc (∑ i ∈ P.support, ∑ j ∈ P.support, Polynomial.C (P.coeff i * P.coeff j) * Polynomial.X ^ (i + j))
          = ∑ i ∈ P.support,
              (Polynomial.C (P.coeff i) * Polynomial.X ^ (2 * i) +
                (∑ j ∈ P.support.filter (i < ·),
                  Polynomial.C (P.coeff i * P.coeff j) * Polynomial.X ^ (i + j)) +
                (∑ j ∈ P.support.filter (· < i),
                  Polynomial.C (P.coeff i * P.coeff j) * Polynomial.X ^ (i + j))) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact hdiag_split i hi
        _ = (∑ i ∈ P.support, Polynomial.C (P.coeff i) * Polynomial.X ^ (2 * i)) +
              frobeniusAutocorrPoly P +
              (∑ i ∈ P.support, ∑ j ∈ P.support.filter (· < i),
                Polynomial.C (P.coeff i * P.coeff j) * Polynomial.X ^ (i + j)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            rfl
    rw [hsum_all, hcomp, hswap]
    ring
  have hnn : ∀ k : ℕ, 0 ≤ (frobeniusAutocorrPoly P).coeff k := by
    intro k
    unfold frobeniusAutocorrPoly
    rw [sum_poly_coeff_br]
    refine Finset.sum_nonneg ?_
    intro i _
    rw [sum_poly_coeff_br]
    refine Finset.sum_nonneg ?_
    intro j _
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · have hi : 0 ≤ P.coeff i := by rcases hnew i with h0 | h1 <;> omega
      have hj : 0 ≤ P.coeff j := by rcases hnew j with h0 | h1 <;> omega
      exact mul_nonneg hi hj
    · exact le_rfl
  have hev1 : (frobeniusAutocorrPoly P).eval 1 = ((popcount2 n).choose 2 : ℤ) := by
    have h1 := congrArg (Polynomial.eval 1) hid
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_comp, Polynomial.eval_X, one_pow] at h1
    have hp1 : P.eval 1 = (popcount2 n : ℤ) := (binPoly_coeff_zero_or_one_and_evals n).2.2.1
    rw [hp1] at h1
    have hch : 2 * ((popcount2 n).choose 2 : ℤ) = (popcount2 n : ℤ) ^ 2 - (popcount2 n : ℤ) := by
      have h2c : (popcount2 n).choose 2 * 2 = popcount2 n * (popcount2 n - 1) := by
        rw [Nat.choose_two_right]
        have h_dvd : 2 ∣ popcount2 n * (popcount2 n - 1) := Nat.even_mul_pred_self (popcount2 n) |>.two_dvd
        exact Nat.div_mul_cancel h_dvd
      have h2cZ : ((popcount2 n).choose 2 : ℤ) * 2 =
          ((popcount2 n * (popcount2 n - 1) : ℕ) : ℤ) := by exact_mod_cast h2c
      rcases eq_or_ne (popcount2 n) 0 with hp0 | hp_ne
      · simp [hp0]
      · have hp1' : 1 ≤ popcount2 n := Nat.pos_of_ne_zero hp_ne
        rw [Nat.cast_mul, Nat.cast_sub hp1', Nat.cast_one] at h2cZ
        nlinarith [h2cZ]
    linarith
  refine ⟨hid, hnn, hev1, ?_⟩
  intro S m hm hmS α hroot
  constructor
  · ring
  · intro h0
    have hα0 : α = 0 := by
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h0).resolve_left h2
    subst hα0
    rw [zero_pow (by omega : S ≠ 0), zero_add, one_pow] at hroot
    exact zero_ne_one hroot

private lemma ternPoly_coeff_and_evals (n : ℕ) :
    (∀ i, 0 ≤ (ternPoly n).coeff i ∧ (ternPoly n).coeff i ≤ 2) ∧
    (ternPoly n).eval 3 = (n : ℤ) ∧
    (ternPoly n).eval 1 = (popcount3 n : ℤ) ∧
    (ternPoly n).eval 0 = ((n % 3 : ℕ) : ℤ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [popcount3_zero]
    · obtain ⟨ih_c, ih3, ih1, _⟩ := ih (n / 3) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      rw [ternPoly_ne_zero_eq hn]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        cases i with
        | zero =>
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
            add_zero]
          have hm3 : n % 3 < 3 := Nat.mod_lt n (by decide)
          omega
        | succ i =>
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul,
            zero_add]
          exact ih_c i
      · simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
          ih3]
        omega
      · have hpop : popcount3 n = n % 3 + popcount3 (n / 3) := by
          conv_lhs => rw [popcount3]
          simp [hn]
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
          ih1, hpop]
        omega
      · simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
          zero_mul, add_zero]

private lemma ternPoly_two_mul_carry_eq (a : ℕ) (c : Bool) :
    2 * ternPoly a + (if c then (1 : Polynomial ℤ) else 0) -
        ternPoly (2 * a + if c then 1 else 0) =
      (3 - Polynomial.X) * ternPoly (ternDoubleCarryBits a c) := by
  induction a using Nat.strongRecOn generalizing c with
  | ind a ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · cases c <;> simp [ternDoubleCarryBits_zero, show ternPoly 1 = 1 by
        simpa using ternPoly_three_mul_add_rem (q := 0) (r := 1) (by decide)]
    · have ha_lt : a / 3 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
      let cin : ℕ := if c then 1 else 0
      let sum := 2 * (a % 3) + cin
      let c' : Bool := decide (3 ≤ sum)
      let cout : ℕ := if c' then 1 else 0
      have ih_sub := ih (a / 3) ha_lt c'
      have hcr : ternDoubleCarryBits a c = cout + 3 * ternDoubleCarryBits (a / 3) c' :=
        ternDoubleCarryBits_step ha c
      have hcout_lt : cout < 3 := by dsimp [cout]; cases c' <;> decide
      have htern_c : ternPoly (ternDoubleCarryBits a c) =
          Polynomial.C (cout : ℤ) + Polynomial.X * ternPoly (ternDoubleCarryBits (a / 3) c') := by
        rw [hcr, add_comm cout _, ternPoly_three_mul_add_rem hcout_lt]
      have ha_dec : ternPoly a = Polynomial.C ((a % 3 : ℕ) : ℤ) + Polynomial.X * ternPoly (a / 3) :=
        ternPoly_step_decomp a
      have hbit : sum % 3 + 3 * cout = sum := by
        dsimp [cout, c', sum, cin]
        rcases c <;> rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h | h | h <;>
          simp [h]
      have htot_eq : 2 * a + cin = sum % 3 + 3 * (2 * (a / 3) + cout) := by
        dsimp [sum]; omega
      have htot_mod : (2 * a + cin) % 3 = sum % 3 := by omega
      have htot_div : (2 * a + cin) / 3 = 2 * (a / 3) + cout := by omega
      have htern_sum : ternPoly (2 * a + cin) =
          Polynomial.C ((sum % 3 : ℕ) : ℤ) + Polynomial.X * ternPoly (2 * (a / 3) + cout) := by
        rw [ternPoly_step_decomp (2 * a + cin), htot_mod, htot_div]
      have hc_eq : (if c then (1 : Polynomial ℤ) else 0) = Polynomial.C (cin : ℤ) := by
        cases c <;> simp [cin]
      have hcout_eq : (if c' then (1 : Polynomial ℤ) else 0) = Polynomial.C (cout : ℤ) := by
        dsimp [cout]
        by_cases hcs : c' = true <;> simp [hcs]
      have hC_sum : 2 * Polynomial.C ((a % 3 : ℕ) : ℤ) + Polynomial.C (cin : ℤ) -
          Polynomial.C ((sum % 3 : ℕ) : ℤ) = 3 * Polynomial.C (cout : ℤ) := by
        have hZ : 2 * ((a % 3 : ℕ) : ℤ) + (cin : ℤ) - ((sum % 3 : ℕ) : ℤ) = 3 * (cout : ℤ) := by
          dsimp [sum] at hbit ⊢; omega
        have hC := congrArg (Polynomial.C : ℤ → Polynomial ℤ) hZ
        simpa only [map_sub, map_add, map_mul, map_ofNat] using hC
      change 2 * ternPoly a + (if c then 1 else 0) - ternPoly (2 * a + cin) =
        (3 - Polynomial.X) * ternPoly (ternDoubleCarryBits a c)
      rw [ha_dec, htern_sum, htern_c, hc_eq]
      calc 2 * (Polynomial.C ((a % 3 : ℕ) : ℤ) + Polynomial.X * ternPoly (a / 3)) +
              Polynomial.C (cin : ℤ) -
            (Polynomial.C ((sum % 3 : ℕ) : ℤ) + Polynomial.X * ternPoly (2 * (a / 3) + cout))
          = (2 * Polynomial.C ((a % 3 : ℕ) : ℤ) + Polynomial.C (cin : ℤ) -
              Polynomial.C ((sum % 3 : ℕ) : ℤ)) -
              Polynomial.C (cout : ℤ) * Polynomial.X +
            Polynomial.X * (2 * ternPoly (a / 3) + Polynomial.C (cout : ℤ) -
              ternPoly (2 * (a / 3) + cout)) := by ring
        _ = 3 * Polynomial.C (cout : ℤ) - Polynomial.C (cout : ℤ) * Polynomial.X +
            Polynomial.X * ((3 - Polynomial.X) * ternPoly (ternDoubleCarryBits (a / 3) c')) := by
            rw [hC_sum, ← hcout_eq, ih_sub]
        _ = (3 - Polynomial.X) *
            (Polynomial.C (cout : ℤ) + Polynomial.X * ternPoly (ternDoubleCarryBits (a / 3) c')) := by
            ring

private lemma ternPowTwoCarryPoly_identity (m k : ℕ) :
    (2 : Polynomial ℤ) ^ k * ternPoly m - ternPoly (2 ^ k * m) =
      (3 - Polynomial.X) * ternPowTwoCarryPoly m k ∧
    (∀ i : ℕ, 0 ≤ (ternPowTwoCarryPoly m k).coeff i) := by
  induction k with
  | zero => simp [ternPowTwoCarryPoly]
  | succ k ih =>
    obtain ⟨ih_id, ih_nn⟩ := ih
    have hdbl := ternPoly_two_mul_carry_eq (2 ^ k * m) false
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hdbl
    have hexp_mul : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by rw [pow_succ']; ring
    constructor
    · rw [ternPowTwoCarryPoly, pow_succ', hexp_mul]
      calc (2 : Polynomial ℤ) * 2 ^ k * ternPoly m - ternPoly (2 * (2 ^ k * m))
          = 2 * ((2 : Polynomial ℤ) ^ k * ternPoly m - ternPoly (2 ^ k * m)) +
            (2 * ternPoly (2 ^ k * m) - ternPoly (2 * (2 ^ k * m))) := by ring
        _ = 2 * ((3 - Polynomial.X) * ternPowTwoCarryPoly m k) +
            (3 - Polynomial.X) * ternPoly (ternDoubleCarryBits (2 ^ k * m) false) := by
            rw [ih_id, hdbl]
        _ = (3 - Polynomial.X) *
            (2 * ternPowTwoCarryPoly m k + ternPoly (ternDoubleCarryBits (2 ^ k * m) false)) := by
            ring
    · intro i
      rw [ternPowTwoCarryPoly, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul]
      have h1 := ih_nn i
      have h2 := (ternPoly_coeff_and_evals (ternDoubleCarryBits (2 ^ k * m) false)).1 i |>.1
      omega

/-- **Theorem 3 (Ternary Frey–Carry Curve Upward/Downward Step Law & Foil `F1` Contrast):**
Every integer `n` admits `ternPoly n ∈ {0, 1, 2}[Y]` (`g_n(3) = n`, `g_n(1) = s₃(n)`, `g_n(0) = n mod 3`):
1. Upward `3n + 1` expansion is identically carry-free: `ternPoly (3 * n + 1) = Y * ternPoly n + 1`.
2. Every odd step `n ↦ T_odd(n)` concentrates all ternary carries in non-negative
   `ternSyracuseCarryPoly n` (`C_n^(3)(Y)`):
   `2^k * g_{T_odd(n)}(Y) - (Y * g_n(Y) + 1) = (3 - Y) * C_n^(3)(Y)` with
   `2 * C_n^(3)(1) = 2^k * s₃(T_odd(n)) - s₃(n) - 1`.
3. By contrast, Foil `F1` (`3n - 1`) forces an upward ternary borrow (`g_{3n-1}(Y) ≠ Y * g_n(Y) - 1`
   for all `n ≥ 1`). -/
theorem ternary_frey_carry_curve_step_identity (n : ℕ) :
    ((∀ i : ℕ, 0 ≤ (ternPoly n).coeff i ∧ (ternPoly n).coeff i ≤ 2) ∧
      (ternPoly n).eval 3 = (n : ℤ) ∧
      (ternPoly n).eval 1 = (popcount3 n : ℤ) ∧
      (ternPoly n).eval 0 = ((n % 3 : ℕ) : ℤ)) ∧
    (ternPoly (3 * n + 1) = Polynomial.X * ternPoly n + 1) ∧
    (n % 2 = 1 →
      let k := padicValNat 2 (3 * n + 1)
      ((2 : Polynomial ℤ) ^ k * ternPoly (syracuseOdd n) - (Polynomial.X * ternPoly n + 1) =
          (3 - Polynomial.X) * ternSyracuseCarryPoly n) ∧
        (∀ i : ℕ, 0 ≤ (ternSyracuseCarryPoly n).coeff i) ∧
        2 * (ternSyracuseCarryPoly n).eval 1 =
          (2 : ℤ) ^ k * (popcount3 (syracuseOdd n) : ℤ) - (popcount3 n : ℤ) - 1) ∧
    (1 ≤ n → ternPoly (3 * n - 1) ≠ Polynomial.X * ternPoly n - 1) := by
  refine ⟨ternPoly_coeff_and_evals n, ?_, ?_, ?_⟩
  · rw [ternPoly_three_mul_add_rem (by decide)]
    simp only [Nat.cast_one, map_one]
    ring
  · intro _
    let k := padicValNat 2 (3 * n + 1)
    have hpow_eq : 2 ^ k * syracuseOdd n = 3 * n + 1 := by
      unfold syracuseOdd
      refine Nat.mul_div_cancel' ?_
      dsimp [k]
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
    obtain ⟨hid, hnn⟩ := ternPowTwoCarryPoly_identity (syracuseOdd n) k
    have hup : ternPoly (3 * n + 1) = Polynomial.X * ternPoly n + 1 := by
      rw [ternPoly_three_mul_add_rem (by decide)]
      simp only [Nat.cast_one, map_one]; ring
    rw [hpow_eq, hup] at hid
    refine ⟨hid, hnn, ?_⟩
    have hev1 := congrArg (Polynomial.eval 1) hid
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_ofNat,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one] at hev1
    rw [(ternPoly_coeff_and_evals (syracuseOdd n)).2.2.1,
      (ternPoly_coeff_and_evals n).2.2.1] at hev1
    have heq_t : ternSyracuseCarryPoly n = ternPowTwoCarryPoly (syracuseOdd n) k := rfl
    rw [← heq_t] at hev1
    linarith
  · intro hn heq
    have h0 := congrArg (Polynomial.eval 0) heq
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      zero_mul, zero_sub] at h0
    have hev0 := (ternPoly_coeff_and_evals (3 * n - 1)).2.2.2
    rw [h0] at hev0
    omega

private def fibOddSeq : ℕ → ℕ
  | 0 => 1
  | r + 1 => 4 * fibOddSeq r + 1

/-- **Theorem 4 (Bi-Radix Downward Ternary Carry Floor & Fibbinary Asymmetry, Track B):**
1. For *every* odd integer `n` (`k = v₂(3n + 1)`), the constant term of the downward ternary
   carry polynomial satisfies `C_n^(3)(0) = (4^⌈k/2⌉ - 1) / 3 ≥ 1`, proving **zero**
   ternary-carry-free odd integers exist.
2. In sharp contrast, the infinite strictly increasing odd fibbinary sequence `fibOdd r` satisfies
   `syracuseResidualCarryPoly (fibOdd r) = 0` everywhere (`R_n = 0`) while its downward ternary
   constant carry explodes exponentially: `C_{fibOdd r}^(3)(0) = (4^(r + 1) - 1) / 3 ≥ 1`. -/
theorem biradix_downward_ternary_carry_floor_and_asymmetry :
    (∀ n : ℕ, n % 2 = 1 →
      let k := padicValNat 2 (3 * n + 1)
      (ternSyracuseCarryPoly n).eval 0 = (((4 ^ ((k + 1) / 2) - 1) / 3 : ℕ) : ℤ) ∧
      (1 : ℤ) ≤ (ternSyracuseCarryPoly n).eval 0 ∧
      ternSyracuseCarryPoly n ≠ 0) ∧
    (∃ fibOdd : ℕ → ℕ,
      StrictMono fibOdd ∧
      (∀ r : ℕ, fibOdd r % 2 = 1) ∧
      (∀ r : ℕ, syracuseResidualCarryPoly (fibOdd r) = 0) ∧
      (∀ r : ℕ, (ternSyracuseCarryPoly (fibOdd r)).eval 0 = (((4 ^ (r + 1) - 1) / 3 : ℕ) : ℤ) ∧
        (1 : ℤ) ≤ (ternSyracuseCarryPoly (fibOdd r)).eval 0)) := by
  have hfloor : ∀ n : ℕ, n % 2 = 1 →
      let k := padicValNat 2 (3 * n + 1)
      (ternSyracuseCarryPoly n).eval 0 = (((4 ^ ((k + 1) / 2) - 1) / 3 : ℕ) : ℤ) ∧
      (1 : ℤ) ≤ (ternSyracuseCarryPoly n).eval 0 ∧
      ternSyracuseCarryPoly n ≠ 0 := by
    intro n hodd
    let k := padicValNat 2 (3 * n + 1)
    have hk_pos : 1 ≤ k := by
      have hd : 2 ^ 1 ∣ 3 * n + 1 := by omega
      dsimp [k]
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hd
    obtain ⟨hid, _, _⟩ := (ternary_frey_carry_curve_step_identity n).2.2.1 hodd
    have hev0 := congrArg (Polynomial.eval 0) hid
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_ofNat,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
      zero_mul, zero_add, sub_zero] at hev0
    rw [(ternPoly_coeff_and_evals (syracuseOdd n)).2.2.2] at hev0
    have hpow_eq : 2 ^ k * syracuseOdd n = 3 * n + 1 := by
      unfold syracuseOdd
      refine Nat.mul_div_cancel' ?_
      dsimp [k]
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
    have hmod_step : 2 ^ k * (syracuseOdd n % 3) % 3 = 1 := by
      have h1 : (2 ^ k * syracuseOdd n) % 3 = (3 * n + 1) % 3 := congrArg (· % 3) hpow_eq
      rw [Nat.mul_mod, show (3 * n + 1) % 3 = 1 by omega] at h1
      rw [← Nat.mul_mod] at h1
      simpa [Nat.mul_mod] using h1
    have h2mod_two_mul : ∀ t : ℕ, 2 ^ (2 * t) % 3 = 1 := by
      intro t
      induction t with
      | zero => decide
      | succ t ih =>
        rw [show 2 * (t + 1) = 2 * t + 2 by ring, pow_add, Nat.mul_mod, ih]
        decide
    have h4pow_mod3 : ∀ r : ℕ, 3 ∣ (4 ^ r - 1) := by
      intro r
      induction r with
      | zero => decide
      | succ r ih =>
        have hp1 : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by decide)
        rcases ih with ⟨q, hq⟩
        refine ⟨4 * q + 1, ?_⟩
        rw [pow_succ']
        omega
    have hnat_eq : 3 * ((4 ^ ((k + 1) / 2) - 1) / 3) = 4 ^ ((k + 1) / 2) - 1 :=
      Nat.mul_div_cancel' (h4pow_mod3 _)
    have h2exp_eq : 2 ^ k * (syracuseOdd n % 3) = 4 ^ ((k + 1) / 2) := by
      rcases Nat.even_or_odd k with ⟨r, hk_eq⟩ | ⟨r, hk_eq⟩
      · have h2r : (k + 1) / 2 = r := by rw [hk_eq]; omega
        have hm1 : 2 ^ k % 3 = 1 := by rw [hk_eq, ← two_mul]; exact h2mod_two_mul r
        have hrem_t : syracuseOdd n % 3 < 3 := Nat.mod_lt _ (by decide)
        have ht1 : syracuseOdd n % 3 = 1 := by
          rw [Nat.mul_mod, hm1, one_mul, Nat.mod_mod] at hmod_step
          simpa [Nat.mod_eq_of_lt hrem_t] using hmod_step
        rw [ht1, mul_one, h2r, hk_eq, ← two_mul, pow_mul]
        norm_num
      · have h2r : (k + 1) / 2 = r + 1 := by rw [hk_eq]; omega
        have hm2 : 2 ^ k % 3 = 2 := by
          rw [hk_eq, pow_succ, Nat.mul_mod, h2mod_two_mul r]
        have hrem_t : syracuseOdd n % 3 < 3 := Nat.mod_lt _ (by decide)
        have ht2 : syracuseOdd n % 3 = 2 := by
          rw [Nat.mul_mod, hm2] at hmod_step
          omega
        rw [ht2, h2r, hk_eq, pow_succ, mul_assoc, show 2 * 2 = 4 by decide, pow_succ,
          show 2 ^ (2 * r) = (2 ^ 2) ^ r by rw [← pow_mul]]
        norm_num
    have hp4 : 1 ≤ 4 ^ ((k + 1) / 2) := Nat.one_le_pow _ 4 (by decide)
    have hev0_eq : (ternSyracuseCarryPoly n).eval 0 = (((4 ^ ((k + 1) / 2) - 1) / 3 : ℕ) : ℤ) := by
      have h2Z : ((2 ^ k * (syracuseOdd n % 3) : ℕ) : ℤ) = ((4 ^ ((k + 1) / 2) : ℕ) : ℤ) := by
        exact_mod_cast h2exp_eq
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h2Z
      have h3Z : (3 : ℤ) * (((4 ^ ((k + 1) / 2) - 1) / 3 : ℕ) : ℤ) =
          (4 : ℤ) ^ ((k + 1) / 2) - 1 := by
        have h' : ((3 * ((4 ^ ((k + 1) / 2) - 1) / 3) : ℕ) : ℤ) =
            ((4 ^ ((k + 1) / 2) - 1 : ℕ) : ℤ) := congrArg Nat.cast hnat_eq
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp4, Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one] at h'
        exact h'
      linarith
    have hge1_nat : 1 ≤ (4 ^ ((k + 1) / 2) - 1) / 3 := by
      have hk_half : 1 ≤ (k + 1) / 2 := by omega
      have hp4_ge : 4 ^ 1 ≤ 4 ^ ((k + 1) / 2) := Nat.pow_le_pow_right (by decide) hk_half
      omega
    have hge1 : (1 : ℤ) ≤ (ternSyracuseCarryPoly n).eval 0 := by
      rw [hev0_eq]
      exact_mod_cast hge1_nat
    have hne0 : ternSyracuseCarryPoly n ≠ 0 := by
      intro h0
      rw [h0, Polynomial.eval_zero] at hge1
      linarith
    exact ⟨hev0_eq, hge1, hne0⟩
  refine ⟨hfloor, ?_⟩
  have hfib_odd : ∀ r, fibOddSeq r % 2 = 1 := by
    intro r
    induction r with
    | zero => decide
    | succ r _ => simp [fibOddSeq]; omega
  have hfib_adj : ∀ r, adjOnes2 (fibOddSeq r) = 0 := by
    intro r
    induction r with
    | zero => rw [show fibOddSeq 0 = 1 by rfl, adjOnes2_step (by decide)]; simp
    | succ r ih =>
      dsimp [fibOddSeq]
      rw [adjOnes2_step (by omega)]
      have h4 : (4 * fibOddSeq r + 1) % 4 ≠ 3 := by omega
      have hdiv : (4 * fibOddSeq r + 1) / 2 = 2 * fibOddSeq r := by omega
      simp only [h4, ↓reduceIte, zero_add, hdiv]
      rw [adjOnes2_step (by have := hfib_odd r; omega)]
      have h4b : (2 * fibOddSeq r) % 4 ≠ 3 := by omega
      have hdivb : (2 * fibOddSeq r) / 2 = fibOddSeq r := by omega
      simp [h4b, hdivb, ih]
  have hfib_val : ∀ r, padicValNat 2 (3 * fibOddSeq r + 1) = 2 * (r + 1) := by
    intro r
    induction r with
    | zero =>
      rw [show fibOddSeq 0 = 1 by rfl, show 3 * 1 + 1 = 2 ^ 2 * 1 by decide, Nat.padicValNat_def]
      have h2ne1 : (2 : ℕ) ≠ 1 := by decide
      refine le_antisymm ?_ ?_
      · by_contra hgt
        have h3 : 3 ≤ multiplicity 2 (2 ^ 2 * 1) := by omega
        have hd := (Nat.pow_dvd_iff_le_multiplicity h2ne1 (by decide)).mpr h3
        norm_num at hd
      · exact (Nat.pow_dvd_iff_le_multiplicity h2ne1 (by decide)).mp dvd_rfl
    | succ r ih =>
      have hexp : 3 * fibOddSeq (r + 1) + 1 = 4 * (3 * fibOddSeq r + 1) := by
        dsimp [fibOddSeq]; ring
      have hmul2 : ∀ z : ℕ, z ≠ 0 → padicValNat 2 (2 * z) = padicValNat 2 z + 1 := by
        intro z hz
        rw [Nat.padicValNat_def, Nat.padicValNat_def]
        have h2ne1 : (2 : ℕ) ≠ 1 := by decide
        refine le_antisymm ?_ ?_
        · by_contra hgt
          have hg : multiplicity 2 z + 2 ≤ multiplicity 2 (2 * z) := by omega
          have hd := (Nat.pow_dvd_iff_le_multiplicity h2ne1 (by omega)).mpr hg
          rw [show multiplicity 2 z + 2 = 1 + (multiplicity 2 z + 1) by ring, pow_add, pow_one] at hd
          have hd' := (Nat.mul_dvd_mul_iff_left (by decide)).mp hd
          have hm := (Nat.pow_dvd_iff_le_multiplicity h2ne1 hz).mp hd'
          omega
        · have hd : 2 ^ (multiplicity 2 z + 1) ∣ 2 * z := by
            rw [add_comm, pow_add, pow_one]
            exact Nat.mul_dvd_mul_left 2 ((Nat.pow_dvd_iff_le_multiplicity h2ne1 hz).mpr le_rfl)
          exact (Nat.pow_dvd_iff_le_multiplicity h2ne1 (by omega)).mp hd
      rw [hexp, show 4 * (3 * fibOddSeq r + 1) = 2 * (2 * (3 * fibOddSeq r + 1)) by ring,
        hmul2 _ (by omega), hmul2 _ (by omega), ih]
      ring
  refine ⟨fibOddSeq, ?_, hfib_odd, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ ?_
    intro r
    dsimp [fibOddSeq]
    have := hfib_odd r
    omega
  · intro r
    exact ((residual_carry_fibbinary_and_paired_run_rigidity (hfib_odd r)).1).mpr (hfib_adj r)
  · intro r
    obtain ⟨h0, h1, _⟩ := hfloor (fibOddSeq r) (hfib_odd r)
    rw [hfib_val r, show (2 * (r + 1) + 1) / 2 = r + 1 by omega] at h0
    exact ⟨h0, h1⟩

/-- **Theorem 5 (Glued Bi-Radix `(×2, ×3)` Cycle Characteristic System, `schafke-singer2019`):**
Along any `m`-step odd Syracuse cycle (`1 ≤ m`, `x m = x 0`, `S = ∑_{j<m} v₂(3 x_j + 1)`):
1. `((X + 1)^m - X^S) * f_{x_0}(X) + B_2(X) = (2 - X) * Q_2(X)`,
2. `(2^S - Y^m) * g_{x_0}(Y) - B_3(Y) = (3 - Y) * C_3(Y)`,
3. scalar gluing at every orbit point `t`: `f_{x_t}(2) = g_{x_t}(3) = x_t`. -/
theorem biradix_glued_cycle_characteristic_system (m : ℕ) (hm : 1 ≤ m)
    (x : ℕ → ℕ) (hodd : ∀ t, x t % 2 = 1)
    (hstep : ∀ t, x (t + 1) = syracuseOdd (x t)) (hper : x m = x 0) :
    let P := fun t => ∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)
    let S := P m
    let B2 := ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t
    let Q2 := ∑ t ∈ Finset.range m,
      (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ P t * syracuseCarryPoly (x t)
    let B3 : Polynomial ℤ :=
      ∑ t ∈ Finset.range m, Polynomial.X ^ (m - 1 - t) * (2 : Polynomial ℤ) ^ P t
    let C3 : Polynomial ℤ :=
      ∑ t ∈ Finset.range m,
        Polynomial.X ^ (m - 1 - t) * (2 : Polynomial ℤ) ^ P t * ternSyracuseCarryPoly (x t)
    (((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * binPoly (x 0) + B2 = (2 - Polynomial.X) * Q2) ∧
    (((2 : Polynomial ℤ) ^ S - Polynomial.X ^ m) * ternPoly (x 0) - B3 =
      (3 - Polynomial.X) * C3) ∧
    (∀ t : ℕ, (binPoly (x t)).eval 2 = (ternPoly (x t)).eval 3 ∧
      (ternPoly (x t)).eval 3 = (x t : ℤ)) := by
  intro P S B2 Q2 B3 C3
  refine ⟨(syracuse_cycle_curve_and_zariski_jet_divisibility m hm x hodd hstep hper).1, ?_, ?_⟩
  · -- Prove Base-3 open trajectory telescoping by induction on u, then evaluate at u = m
    have hopen3 : ∀ u : ℕ,
        (2 : Polynomial ℤ) ^ P u * ternPoly (x u) - Polynomial.X ^ u * ternPoly (x 0) -
          (∑ t ∈ Finset.range u, Polynomial.X ^ (u - 1 - t) * (2 : Polynomial ℤ) ^ P t) =
        (3 - Polynomial.X) *
          (∑ t ∈ Finset.range u,
            Polynomial.X ^ (u - 1 - t) * (2 : Polynomial ℤ) ^ P t * ternSyracuseCarryPoly (x t)) := by
      intro u
      induction u with
      | zero => simp [P]
      | succ u ih =>
        have hP_succ : P (u + 1) = P u + padicValNat 2 (3 * x u + 1) := by
          simp [P, Finset.sum_range_succ]
        have hstep_u := ((ternary_frey_carry_curve_step_identity (x u)).2.2.1 (hodd u)).1
        rw [← hstep u] at hstep_u
        let b_u : Polynomial ℤ :=
          ∑ t ∈ Finset.range u, Polynomial.X ^ (u - 1 - t) * (2 : Polynomial ℤ) ^ P t
        let c_u : Polynomial ℤ :=
          ∑ t ∈ Finset.range u,
            Polynomial.X ^ (u - 1 - t) * (2 : Polynomial ℤ) ^ P t * ternSyracuseCarryPoly (x t)
        have hB_succ :
            (∑ t ∈ Finset.range (u + 1),
              Polynomial.X ^ (u + 1 - 1 - t) * (2 : Polynomial ℤ) ^ P t) =
            Polynomial.X * b_u + (2 : Polynomial ℤ) ^ P u := by
          rw [Finset.sum_range_succ, show u + 1 - 1 - u = 0 by omega, pow_zero, one_mul]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro t ht
          have ht_lt : t < u := Finset.mem_range.mp ht
          have hexp : u + 1 - 1 - t = (u - 1 - t) + 1 := by omega
          rw [hexp, pow_succ']
          ring
        have hC_succ :
            (∑ t ∈ Finset.range (u + 1),
              Polynomial.X ^ (u + 1 - 1 - t) * (2 : Polynomial ℤ) ^ P t * ternSyracuseCarryPoly (x t)) =
            Polynomial.X * c_u + (2 : Polynomial ℤ) ^ P u * ternSyracuseCarryPoly (x u) := by
          rw [Finset.sum_range_succ, show u + 1 - 1 - u = 0 by omega, pow_zero, one_mul]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro t ht
          have ht_lt : t < u := Finset.mem_range.mp ht
          have hexp : u + 1 - 1 - t = (u - 1 - t) + 1 := by omega
          rw [hexp, pow_succ']
          ring
        change (2 : Polynomial ℤ) ^ P u * ternPoly (x u) - Polynomial.X ^ u * ternPoly (x 0) - b_u =
            (3 - Polynomial.X) * c_u at ih
        rw [hB_succ, hC_succ, hP_succ, pow_add, pow_succ']
        calc (2 : Polynomial ℤ) ^ P u * (2 : Polynomial ℤ) ^ padicValNat 2 (3 * x u + 1) *
                ternPoly (x (u + 1)) -
              Polynomial.X * Polynomial.X ^ u * ternPoly (x 0) -
              (Polynomial.X * b_u + (2 : Polynomial ℤ) ^ P u)
            = Polynomial.X * ((2 : Polynomial ℤ) ^ P u * ternPoly (x u) -
                Polynomial.X ^ u * ternPoly (x 0) - b_u) +
              (2 : Polynomial ℤ) ^ P u *
                ((2 : Polynomial ℤ) ^ padicValNat 2 (3 * x u + 1) * ternPoly (x (u + 1)) -
                  (Polynomial.X * ternPoly (x u) + 1)) := by ring
          _ = Polynomial.X * ((3 - Polynomial.X) * c_u) +
                (2 : Polynomial ℤ) ^ P u * ((3 - Polynomial.X) * ternSyracuseCarryPoly (x u)) := by
              rw [ih, hstep_u]
          _ = (3 - Polynomial.X) * (Polynomial.X * c_u +
                (2 : Polynomial ℤ) ^ P u * ternSyracuseCarryPoly (x u)) := by ring
    have hm3 := hopen3 m
    rw [hper] at hm3
    simpa [S, B3, C3, sub_mul] using hm3
  · intro t
    have hf := (binPoly_coeff_zero_or_one_and_evals (x t)).2.1
    have hg := (ternPoly_coeff_and_evals (x t)).2.1
    exact ⟨by rw [hf, hg], hg⟩

private lemma det_antidiagonal_one_of_zero_below :
    ∀ {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ),
    (∀ i j : Fin (N + 1), i.val + j.val = N → M i j = 1) →
    (∀ i j : Fin (N + 1), N < i.val + j.val → M i j = 0) →
    M.det = (-1 : ℤ) ^ (N * (N + 1) / 2)
  | 0, M, hdiag, _ => by
    rw [Matrix.det_fin_one]
    exact hdiag 0 0 rfl
  | N + 1, M, hdiag, hbelow => by
    rw [Matrix.det_succ_row M (Fin.last (N + 1)), Fin.sum_univ_succ]
    have hzero : ∀ j : Fin (N + 1),
        (-1 : ℤ) ^ ((Fin.last (N + 1) : Fin (N + 2)) + j.succ : ℕ) * M (Fin.last (N + 1)) j.succ *
          Matrix.det (M.submatrix (Fin.last (N + 1)).succAbove j.succ.succAbove) = 0 := by
      intro j
      have hgt : N + 1 < (Fin.last (N + 1) : Fin (N + 2)).val + j.succ.val := by
        simp only [Fin.val_last, Fin.val_succ]
        omega
      rw [hbelow _ _ hgt, mul_zero, zero_mul]
    rw [Finset.sum_eq_zero (fun j _ => hzero j), add_zero]
    have h0_eq : M (Fin.last (N + 1)) 0 = 1 := hdiag (Fin.last (N + 1)) 0 (by simp)
    have hsub : Matrix.det (M.submatrix (Fin.last (N + 1)).succAbove (0 : Fin (N + 2)).succAbove) =
        (-1 : ℤ) ^ (N * (N + 1) / 2) := by
      apply det_antidiagonal_one_of_zero_below
      · intro i j hij
        rw [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero]
        apply hdiag
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      · intro i j hij
        rw [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero]
        apply hbelow
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
    have hexp_idx : ((Fin.last (N + 1) : Fin (N + 2)) + (0 : Fin (N + 2)) : ℕ) = N + 1 := by
      simp
    have hexp_tri : N + 1 + N * (N + 1) / 2 = (N + 1) * (N + 2) / 2 := by
      have hnum : (N + 1) * (N + 2) = 2 * (N + 1) + N * (N + 1) := by ring
      rw [hnum, Nat.mul_add_div (by decide : 0 < 2)]
    rw [hexp_idx, h0_eq, mul_one, hsub, ← pow_add, hexp_tri]

private lemma binPoly_coeff_zero_of_lt {n k : ℕ} (hk : n < 2 ^ k) :
    (binPoly n).coeff k = 0 := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hk; exact hk
    subst hn0; simp
  | succ k ih =>
    rw [binPoly_step_decomp n]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, zero_add]
    exact ih (by rw [pow_succ'] at hk; omega)

private lemma binPoly_coeff_one_of_shell {n i : ℕ} (hlo : 2 ^ i ≤ n) (hhi : n < 2 ^ (i + 1)) :
    (binPoly n).coeff i = 1 := by
  induction i generalizing n with
  | zero =>
    have hn1 : n = 1 := by simp at hlo hhi; omega
    subst hn1
    rw [binPoly_step_decomp 1]
    simp
  | succ i ih =>
    rw [binPoly_step_decomp n]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, zero_add]
    exact ih (by rw [pow_succ'] at hlo; omega) (by rw [pow_succ'] at hhi; omega)

private lemma det_row_last_zero_eq_zero {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ)
    (hlast : ∀ j : Fin (N + 1), M (Fin.last N) j = 0) :
    M.det = 0 := by
  cases N with
  | zero =>
    rw [Matrix.det_fin_one]
    exact hlast 0
  | succ N =>
    rw [Matrix.det_succ_row M (Fin.last (N + 1))]
    refine Finset.sum_eq_zero ?_
    intro j _
    rw [hlast j, mul_zero, zero_mul]

/-- **Theorem 6 (Hankel Antidiagonal Unit Rigidity, Carlson / Dimitrov Invariance):**
For every positive integer `n ≥ 1`, letting `D = bitLength2 n - 1`:
1. The `(D + 1) × (D + 1)` integer Hankel matrix `H_D(f_n)` has exact unit determinant
   `det H_D(f_n) = (-1)^{D(D+1)/2}`, hence `|det H_D(f_n)| = 1` regardless of interior bits.
2. Every larger Hankel matrix (`K > D`) vanishes identically (`det H_K(f_n) = 0`).
3. Every Foil `F6` balanced-interior witness `balancedWitnessW r` satisfies
   `|det H_{D_r}(f_{W_r})| = 1`. -/
theorem hankel_determinant_unit_antidiagonal_rigidity :
    (∀ n : ℕ, 1 ≤ n →
      let D := bitLength2 n - 1
      (hankelMatrix (binPoly n) D).det = (-1 : ℤ) ^ (D * (D + 1) / 2) ∧
      |(hankelMatrix (binPoly n) D).det| = 1) ∧
    (∀ n K : ℕ, 1 ≤ n → bitLength2 n - 1 < K →
      (hankelMatrix (binPoly n) K).det = 0) ∧
    (∀ r : ℕ,
      let D := bitLength2 (balancedWitnessW r) - 1
      |(hankelMatrix (binPoly (balancedWitnessW r)) D).det| = 1) := by
  have hmain : ∀ n : ℕ, 1 ≤ n →
      let D := bitLength2 n - 1
      (hankelMatrix (binPoly n) D).det = (-1 : ℤ) ^ (D * (D + 1) / 2) ∧
      |(hankelMatrix (binPoly n) D).det| = 1 := by
    intro n hn D
    have hL_pos : 1 ≤ bitLength2 n := bitLength2_pos_of_ne_zero (by omega)
    obtain ⟨hn_lo, hn_hi⟩ := bitLength2_bounds hn
    have hD_add : D + 1 = bitLength2 n := by dsimp [D]; omega
    have hdet : (hankelMatrix (binPoly n) D).det = (-1 : ℤ) ^ (D * (D + 1) / 2) := by
      apply det_antidiagonal_one_of_zero_below
      · intro i j hij
        dsimp [hankelMatrix]
        rw [hij]
        exact binPoly_coeff_one_of_shell (by simpa [hD_add] using hn_lo) (by rwa [hD_add])
      · intro i j hij
        dsimp [hankelMatrix]
        apply binPoly_coeff_zero_of_lt
        have hpow : 2 ^ bitLength2 n ≤ 2 ^ (i.val + j.val) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact lt_of_lt_of_le hn_hi hpow
    refine ⟨hdet, ?_⟩
    rw [hdet, abs_pow, abs_neg, abs_one, one_pow]
  refine ⟨hmain, ?_, ?_⟩
  · intro n K hn hKD
    have hL_pos : 1 ≤ bitLength2 n := bitLength2_pos_of_ne_zero (by omega)
    obtain ⟨_, hn_hi⟩ := bitLength2_bounds hn
    apply det_row_last_zero_eq_zero
    intro j
    dsimp [hankelMatrix]
    apply binPoly_coeff_zero_of_lt
    have hle : bitLength2 n ≤ (Fin.last K).val + j.val := by
      simp only [Fin.val_last]
      omega
    exact lt_of_lt_of_le hn_hi (Nat.pow_le_pow_right (by decide) hle)
  · intro r D
    have hprof := balancedWitnessW_exact_profile r
    have hW_ne0 : balancedWitnessW r ≠ 0 := by
      intro h0
      have hb := hprof.2.1
      rw [h0] at hb
      have h0L : bitLength2 0 = 0 := by simp
      omega
    exact (hmain (balancedWitnessW r) (Nat.pos_of_ne_zero hW_ne0)).2

/-- **Theorem 7 (Gowers-`U^2` Bit-Energy Floor & Bi-Radix Hankel Cycle Synthesis):**
1. For every `n ≥ 1`, Cauchy–Schwarz over `[0, 2 * L₂(n) - 2]` forces the `Ω(L₂(n)^3)` Gowers-`U^2`
   bit-energy lower bound `(popcount2 n : ℤ)^4 ≤ (2 * L₂(n) - 1) * E₂(f_n^2)`, paired with
   Hankel unit determinant rigidity and (for odd `n`) strict ternary constant carry positivity.
2. Along any `m`-step positive odd Syracuse cycle `(x_0, ..., x_{m-1})`, Hankel rigidity,
   Gowers-`U^2` energy, ternary carry positivity, and glued `(X^S - (X+1)^m, 2^S - Y^m)`
   bi-radix characteristic equations hold simultaneously. -/
theorem gowers_u2_bit_energy_and_biradix_hankel_synthesis :
    (∀ n : ℕ, 1 ≤ n →
      (popcount2 n : ℤ) ^ 4 ≤ (2 * (bitLength2 n : ℤ) - 1) * polyEnergy2 (binPoly n ^ 2) ∧
      |(hankelMatrix (binPoly n) (bitLength2 n - 1)).det| = 1 ∧
      (n % 2 = 1 → 1 ≤ (ternSyracuseCarryPoly n).coeff 0)) ∧
    (∀ (m : ℕ) (x : ℕ → ℕ), 1 ≤ m →
      (∀ t, 1 ≤ x t ∧ x t % 2 = 1) →
      (∀ t, x (t + 1) = syracuseOdd (x t)) →
      x m = x 0 →
      let S := ∑ t ∈ Finset.range m, padicValNat 2 (3 * x t + 1)
      (popcount2 (x 0) : ℤ) ^ 4 ≤
          (2 * (bitLength2 (x 0) : ℤ) - 1) * polyEnergy2 (binPoly (x 0) ^ 2) ∧
      |(hankelMatrix (binPoly (x 0)) (bitLength2 (x 0) - 1)).det| = 1 ∧
      1 ≤ (ternSyracuseCarryPoly (x 0)).coeff 0 ∧
      (binPoly (x 0)).eval 2 = (ternPoly (x 0)).eval 3 ∧
      (ternPoly (x 0)).eval 3 = (x 0 : ℤ) ∧
      (∃ B2 Q2 : Polynomial ℤ,
        ((Polynomial.X ^ S - (Polynomial.X + 1) ^ m) * binPoly (x 0) =
          B2 - (2 - Polynomial.X) * Q2)) ∧
      (∃ B3 C3 : Polynomial ℤ,
        (((2 : Polynomial ℤ) ^ S - Polynomial.X ^ m) * ternPoly (x 0) =
          B3 + (3 - Polynomial.X) * C3 ∧
        (∀ i : ℕ, 0 ≤ B3.coeff i) ∧
        (∀ i : ℕ, 0 ≤ C3.coeff i)))) := by
  have henergy : ∀ n : ℕ, 1 ≤ n →
      (popcount2 n : ℤ) ^ 4 ≤ (2 * (bitLength2 n : ℤ) - 1) * polyEnergy2 (binPoly n ^ 2) := by
    intro n hn
    set L := bitLength2 n
    have hL_pos : 1 ≤ L := bitLength2_pos_of_ne_zero (by omega)
    obtain ⟨_, hn_hi⟩ := bitLength2_bounds hn
    have hzero : ∀ k : ℕ, L ≤ k → (binPoly n).coeff k = 0 := by
      intro k hk
      exact binPoly_coeff_zero_of_lt (lt_of_lt_of_le hn_hi (Nat.pow_le_pow_right (by decide) hk))
    have hzero_sq : ∀ k : ℕ, 2 * L - 1 ≤ k → (binPoly n ^ 2).coeff k = 0 := by
      intro k hk
      rw [sq, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero ?_
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : L ≤ a
      · rw [hzero a ha, zero_mul]
      · have hb : L ≤ b := by omega
        rw [hzero b hb, mul_zero]
    have hsub : (binPoly n ^ 2).support ⊆ Finset.range (2 * L - 1) := by
      intro k hk
      rw [Finset.mem_range]
      by_contra hge
      exact Polynomial.mem_support_iff.mp hk (hzero_sq k (by omega))
    have hsum_eval : ∑ k ∈ Finset.range (2 * L - 1), (binPoly n ^ 2).coeff k =
        (popcount2 n : ℤ) ^ 2 := by
      have hev_pop : (binPoly n ^ 2).eval 1 = (popcount2 n : ℤ) ^ 2 := by
        rw [sq, Polynomial.eval_mul, (binPoly_coeff_zero_or_one_and_evals n).2.2.1, ← sq]
      rw [← hev_pop, Polynomial.eval_eq_sum]
      simp only [Polynomial.sum_def, one_pow, mul_one]
      exact (Finset.sum_subset hsub (fun k _ hk => by
        rw [Polynomial.notMem_support_iff.mp hk])).symm
    have hsum_sq : ∑ k ∈ Finset.range (2 * L - 1), ((binPoly n ^ 2).coeff k) ^ 2 =
        polyEnergy2 (binPoly n ^ 2) := by
      rw [polyEnergy2]
      exact (Finset.sum_subset hsub (fun k _ hk => by
        rw [Polynomial.notMem_support_iff.mp hk]; norm_num)).symm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 * L - 1))
      (fun _ => (1 : ℤ)) (fun k => (binPoly n ^ 2).coeff k)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    rw [hsum_eval, hsum_sq] at hcs
    have hcard_cast : ((2 * L - 1 : ℕ) : ℤ) = 2 * (L : ℤ) - 1 := by
      have h12 : 1 ≤ 2 * L := by omega
      omega
    rw [hcard_cast] at hcs
    calc (popcount2 n : ℤ) ^ 4 = ((popcount2 n : ℤ) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (L : ℤ) - 1) * polyEnergy2 (binPoly n ^ 2) := hcs
  have hcarry0 : ∀ n : ℕ, 1 ≤ n → n % 2 = 1 → 1 ≤ (ternSyracuseCarryPoly n).coeff 0 := by
    intro n _ hn_odd
    have hfl := (biradix_downward_ternary_carry_floor_and_asymmetry.1 n hn_odd).2.1
    rwa [← Polynomial.coeff_zero_eq_eval_zero] at hfl
  refine ⟨fun n hn => ⟨henergy n hn, (hankel_determinant_unit_antidiagonal_rigidity.1 n hn).2,
    fun hodd => hcarry0 n hn hodd⟩, ?_⟩
  intro m x hm hx hstep hper S
  have hx0_1 : 1 ≤ x 0 := (hx 0).1
  have hx0_odd : x 0 % 2 = 1 := (hx 0).2
  have hgl := biradix_glued_cycle_characteristic_system m hm x (fun t => (hx t).2) hstep hper
  have heq2 : (Polynomial.X ^ S - (Polynomial.X + 1) ^ m) * binPoly (x 0) =
      (∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) *
        Polynomial.X ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1))) -
      (2 - Polynomial.X) * (∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) *
        Polynomial.X ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) * syracuseCarryPoly (x t)) := by
    linear_combination -hgl.1
  have heq3 : ((2 : Polynomial ℤ) ^ S - Polynomial.X ^ m) * ternPoly (x 0) =
      (∑ t ∈ Finset.range m, Polynomial.X ^ (m - 1 - t) *
        (2 : Polynomial ℤ) ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1))) +
      (3 - Polynomial.X) * (∑ t ∈ Finset.range m, Polynomial.X ^ (m - 1 - t) *
        (2 : Polynomial ℤ) ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) *
        ternSyracuseCarryPoly (x t)) := by
    linear_combination hgl.2.1
  have hpow2_nn : ∀ (k : ℕ) (i : ℕ), 0 ≤ ((2 : Polynomial ℤ) ^ k).coeff i := by
    intro k i
    have hc : ((2 : Polynomial ℤ) ^ k) = Polynomial.C ((2 ^ k : ℕ) : ℤ) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, ih, Nat.cast_mul, Nat.cast_ofNat, Polynomial.C_mul, Polynomial.C_ofNat]
    rw [hc, Polynomial.coeff_C]
    split_ifs <;> positivity
  have hmon_nn : ∀ (a k : ℕ) (i : ℕ),
      0 ≤ (Polynomial.X ^ a * (2 : Polynomial ℤ) ^ k).coeff i := by
    intro a k i
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact hpow2_nn k _
    · exact le_rfl
  have hB3_nn : ∀ i : ℕ, 0 ≤ (∑ t ∈ Finset.range m, Polynomial.X ^ (m - 1 - t) *
      (2 : Polynomial ℤ) ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1))).coeff i := by
    intro i
    rw [sum_poly_coeff_br]
    exact Finset.sum_nonneg (fun t _ => hmon_nn _ _ i)
  have hC3_nn : ∀ i : ℕ, 0 ≤ (∑ t ∈ Finset.range m, Polynomial.X ^ (m - 1 - t) *
      (2 : Polynomial ℤ) ^ (∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)) *
      ternSyracuseCarryPoly (x t)).coeff i := by
    intro i
    rw [sum_poly_coeff_br]
    refine Finset.sum_nonneg (fun t _ => ?_)
    rw [Polynomial.coeff_mul]
    refine Finset.sum_nonneg (fun ab _ => mul_nonneg (hmon_nn _ _ _) ?_)
    exact (ternary_frey_carry_curve_step_identity (x t)).2.2.1 (hx t).2 |>.2.1 _
  exact ⟨henergy (x 0) hx0_1,
    (hankel_determinant_unit_antidiagonal_rigidity.1 (x 0) hx0_1).2,
    hcarry0 (x 0) hx0_1 hx0_odd,
    (hgl.2.2 0).1,
    (hgl.2.2 0).2,
    ⟨_, _, heq2⟩,
    ⟨_, _, heq3, hB3_nn, hC3_nn⟩⟩

end InvariantFilterSoundness

