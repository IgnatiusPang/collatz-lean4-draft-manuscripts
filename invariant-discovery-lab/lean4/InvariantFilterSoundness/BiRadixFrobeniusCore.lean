/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import InvariantFilterSoundness.CarryPolyFoundations
import InvariantFilterSoundness.DualRadixCarryConservation
import InvariantFilterSoundness.BalancedInteriorCompleteness
import InvariantFilterSoundness.NewmanQuotientCycleRigidity

/-!
# Bi-Radix `(2, 3)` Core Definitions, Frobenius Defect & Ternary Frey-Carry Curve (`BiRadixFrobeniusCore`)

Core definitions (`frobeniusAutocorrPoly`, `ternPoly`, `ternDoubleCarryBits`,
`ternPowTwoCarryPoly`, `ternSyracuseCarryPoly`, `hankelMatrix`) and Theorems 1–3
(`parseval_boolean_defect_iff_zero_one_coeffs`, `frobenius_defect_autocorrelation_and_char_zero_clash`,
`ternary_frey_carry_curve_step_identity`).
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
    rw [sum_poly_coeff]
    refine Finset.sum_nonneg ?_
    intro i _
    rw [sum_poly_coeff]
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

lemma ternPoly_coeff_and_evals (n : ℕ) :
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

end InvariantFilterSoundness
