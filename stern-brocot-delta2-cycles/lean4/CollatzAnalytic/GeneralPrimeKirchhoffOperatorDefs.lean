/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# General Odd-Prime Backward Kirchhoff Operator Definitions (Base 1A)

Extracted core definitions, basic properties, top-digit `p`-to-`1` fibre averages, coprime-class
cardinality, and Euler period lemmas for `CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase`
(same namespace for exact API parity).
-/

namespace CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase

open scoped BigOperators

/-! ## 1. Core Definitions & Basic Properties -/

/-- Canonical representative of `n : ℤ` in `{0, 1, ..., p^r - 1}`. -/
def intModPrimePow (p r : ℕ) (n : ℤ) : ℕ :=
  (n % ((p : ℤ) ^ r)).toNat

/-- Multiplication by `c : ℤ` modulo `p^r` on `ℕ`. -/
def mulModPrimePow (p : ℕ) (c : ℤ) (r y : ℕ) : ℕ :=
  intModPrimePow p r (c * (y : ℤ))

/-- Reduced residue classes `(ℤ / p^r ℤ)^×` represented in `{0, ..., p^r - 1}`. -/
def primeCoprimeClasses (p r : ℕ) : Finset ℕ :=
  (Finset.range (p ^ r)).filter (fun x => x % p ≠ 0)

/-- Empirical mean over `(ℤ / p^r ℤ)^×`. -/
noncomputable def primeCoprimeMean (p r : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ x ∈ primeCoprimeClasses p r, f x) / ((primeCoprimeClasses p r).card : ℝ)

/-- Top-digit fibre average projection from `mod p^r` down to `mod p^(r - 1)`. -/
noncomputable def primeFibreAvg (p r : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, f (x % p ^ (r - 1) + j * p ^ (r - 1))

/-- Parametric backward step weight `p^s * 2^(s * (P - a)) / (2^(s * P) - 1)`. -/
noncomputable def primeStepWeight (p : ℕ) (s : ℝ) (P a : ℕ) : ℝ :=
  (p : ℝ) ^ s * (2 : ℝ) ^ (s * ((P - a : ℕ) : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1)

/-- General odd-prime backward Kirchhoff operator `K_{p, r}^{(c)}(s)`. -/
noncomputable def primeKirchhoffOp (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  let Q : ℤ := (p : ℤ) ^ r
  let P : ℕ := (p - 1) * p ^ r
  let ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
  (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
    ∑ a ∈ Finset.Icc 1 P,
      let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
      if num % (p : ℤ) = 0 ∧ (intModPrimePow p r (num / (p : ℤ))) % p ≠ 0 then
        primeStepWeight p s P a * f (intModPrimePow p r (num / (p : ℤ)))
      else 0

/-- Exact unique non-zero eigenvalue `λ_p(s) = p^(s - 1) / (2^s - 1)`. -/
noncomputable def primeKirchhoffEigenval (p : ℕ) (s : ℝ) : ℝ :=
  (p : ℝ) ^ (s - 1) / ((2 : ℝ) ^ s - 1)

/-- Normalised stationary eigenweight `h_{p, r}^{(c, s)} = λ_p(s)^(-r) * (K_{p, r}^{(c)}(s))^[r] 1`. -/
noncomputable def primeKirchhoffWeight (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (y : ℕ) : ℝ :=
  (primeKirchhoffEigenval p s)⁻¹ ^ r * ((primeKirchhoffOp p c s r)^[r] (fun _ => 1) y)

lemma mem_primeCoprimeClasses_iff {p r x : ℕ} :
    x ∈ primeCoprimeClasses p r ↔ x < p ^ r ∧ x % p ≠ 0 := by
  simp [primeCoprimeClasses, Finset.mem_filter, Finset.mem_range]

lemma primeCoprimeClasses_nonempty {p r : ℕ} (hp : Nat.Prime p) (hr : 1 ≤ r) :
    (primeCoprimeClasses p r).Nonempty := by
  refine ⟨1, mem_primeCoprimeClasses_iff.mpr ⟨Nat.one_lt_pow (by omega) hp.one_lt, ?_⟩⟩
  rw [Nat.mod_eq_of_lt hp.one_lt]; decide

lemma intModPrimePow_lt {p : ℕ} (hp : 0 < p) (r : ℕ) (n : ℤ) :
    intModPrimePow p r n < p ^ r := by
  have hQ : (0 : ℤ) < (p : ℤ) ^ r := pow_pos (by exact_mod_cast hp) r
  have hnn : 0 ≤ n % ((p : ℤ) ^ r) := Int.emod_nonneg n hQ.ne'
  have hlt : n % ((p : ℤ) ^ r) < (p : ℤ) ^ r := Int.emod_lt_of_pos n hQ
  unfold intModPrimePow
  exact_mod_cast (show ((n % ((p : ℤ) ^ r)).toNat : ℤ) < (p : ℤ) ^ r by omega)

lemma intModPrimePow_coe {p : ℕ} (hp : 0 < p) (r : ℕ) (n : ℤ) :
    (intModPrimePow p r n : ℤ) = n % ((p : ℤ) ^ r) := by
  have hQ : (0 : ℤ) < (p : ℤ) ^ r := pow_pos (by exact_mod_cast hp) r
  unfold intModPrimePow
  exact Int.toNat_of_nonneg (Int.emod_nonneg n hQ.ne')

lemma intModPrimePow_mod_eq {p : ℕ} (hp : 0 < p) {r s : ℕ} (hsr : s ≤ r) (n : ℤ) :
    intModPrimePow p r n % p ^ s = intModPrimePow p s n := by
  have hdvd : ((p : ℤ) ^ s) ∣ ((p : ℤ) ^ r) := pow_dvd_pow (p : ℤ) hsr
  have hZ : ((intModPrimePow p r n % p ^ s : ℕ) : ℤ) = (intModPrimePow p s n : ℤ) := by
    rw [Int.natCast_emod, intModPrimePow_coe hp, intModPrimePow_coe hp]
    push_cast
    exact Int.emod_emod_of_dvd n hdvd
  exact_mod_cast hZ

lemma intModPrimePow_mod_p {p : ℕ} (hp : 0 < p) {r : ℕ} (hr : 1 ≤ r) (n : ℤ) :
    intModPrimePow p r n % p = (n % (p : ℤ)).toNat := by
  have hdvd : (p : ℤ) ∣ (p : ℤ) ^ r := dvd_pow_self (p : ℤ) (by omega)
  have hZ : ((intModPrimePow p r n % p : ℕ) : ℤ) = n % (p : ℤ) := by
    rw [Int.natCast_emod, intModPrimePow_coe hp]
    exact Int.emod_emod_of_dvd n hdvd
  have hnn : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n (by exact_mod_cast hp.ne')
  omega

lemma intModPrimePow_add_mul (p r : ℕ) (n k : ℤ) :
    intModPrimePow p r (n + k * (p : ℤ) ^ r) = intModPrimePow p r n := by
  unfold intModPrimePow; rw [Int.add_mul_emod_self_right]

lemma intModPrimePow_eq_iff {p : ℕ} (hp : 0 < p) {r : ℕ} {a b : ℤ} :
    intModPrimePow p r a = intModPrimePow p r b ↔ a % (p : ℤ) ^ r = b % (p : ℤ) ^ r := by
  constructor
  · intro h; simpa [intModPrimePow_coe hp] using congrArg (fun x : ℕ => (x : ℤ)) h
  · intro h; unfold intModPrimePow; rw [h]

lemma primeKirchhoffEigenval_pos {p : ℕ} (hp : 0 < p) {s : ℝ} (hs : 0 < s) :
    0 < primeKirchhoffEigenval p s := by
  unfold primeKirchhoffEigenval
  exact div_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp) _)
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs))

lemma primeStepWeight_pos {p : ℕ} (hp : 0 < p) {s : ℝ} {P a : ℕ} (hs : 0 < s) (hP : 1 ≤ P) :
    0 < primeStepWeight p s P a := by
  unfold primeStepWeight
  have hsP : 0 < s * (P : ℝ) := mul_pos hs (by exact_mod_cast (by omega : 0 < P))
  exact div_pos
    (mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp) _) (Real.rpow_pos_of_pos (by norm_num) _))
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hsP))

lemma primeKirchhoffOp_mod_eq (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (f : ℕ → ℝ) (y : ℕ) :
    primeKirchhoffOp p c s r f (y % p ^ r) = primeKirchhoffOp p c s r f y := by
  simp only [primeKirchhoffOp, Nat.mod_mod]

lemma primeKirchhoffOp_smul (p : ℕ) (c : ℤ) (s : ℝ) (r : ℕ) (α : ℝ) (f : ℕ → ℝ) (y : ℕ) :
    primeKirchhoffOp p c s r (fun x => α * f x) y = α * primeKirchhoffOp p c s r f y := by
  unfold primeKirchhoffOp; dsimp only
  have hterm : ∀ j a : ℕ,
      (if ((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) % (p : ℤ) = 0 ∧
          intModPrimePow p r (((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) / (p : ℤ)) % p ≠ 0
       then primeStepWeight p s ((p - 1) * p ^ r) a *
            (α * f (intModPrimePow p r (((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) / (p : ℤ))))
       else 0) =
      α * (if ((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) % (p : ℤ) = 0 ∧
          intModPrimePow p r (((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) / (p : ℤ)) % p ≠ 0
       then primeStepWeight p s ((p - 1) * p ^ r) a *
            f (intModPrimePow p r (((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) / (p : ℤ)))
       else 0) := fun j a => by split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

lemma primeKirchhoffOp_congr_mod {p : ℕ} (hp : 0 < p) {c : ℤ} {s : ℝ} {r : ℕ}
    {f g : ℕ → ℝ} (hfg : ∀ x < p ^ r, x % p ≠ 0 → f x = g x) (y : ℕ) :
    primeKirchhoffOp p c s r f y = primeKirchhoffOp p c s r g y := by
  unfold primeKirchhoffOp; dsimp only; congr 1
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs with h
  · rw [hfg _ (intModPrimePow_lt hp r _) h.2]
  · rfl

lemma primeKirchhoffOp_zero_of_dvd_p {p : ℕ} (_hp : Nat.Prime p) {c : ℤ} {s : ℝ} {r y : ℕ}
    (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (hy : y % p = 0) (f : ℕ → ℝ) :
    primeKirchhoffOp p c s r f y = 0 := by
  unfold primeKirchhoffOp; dsimp only
  have hpQ : (p : ℤ) ∣ (p : ℤ) ^ r := dvd_pow_self (p : ℤ) (by omega)
  have hym : ((y % p ^ r : ℕ) : ℤ) % (p : ℤ) = 0 := by
    have : (y % p ^ r) % p = 0 := by rw [Nat.mod_mod_of_dvd y (dvd_pow_self p (by omega)), hy]
    exact_mod_cast this
  have hzero : ∀ j ∈ Finset.range p, ∀ a ∈ Finset.Icc 1 ((p - 1) * p ^ r),
      (if ((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) % (p : ℤ) = 0 ∧
          intModPrimePow p r (((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) / (p : ℤ)) % p ≠ 0
       then primeStepWeight p s ((p - 1) * p ^ r) a *
            f (intModPrimePow p r (((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) / (p : ℤ)))
       else 0) = 0 := by
    intro j _ a _
    have hnd : ((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) % (p : ℤ) ≠ 0 := by
      have ht : (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) % (p : ℤ) = 0 := by
        rw [Int.add_emod, hym, Int.mul_emod, Int.emod_eq_zero_of_dvd hpQ]; simp
      intro h0
      have hd : (p : ℤ) ∣ -c := by
        have h1 : (((2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - c) -
            (2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r)) = -c := by ring
        have hd1 : (p : ℤ) ∣ (2 : ℤ) ^ a * (((y % p ^ r : ℕ) : ℤ) + (j : ℤ) * (p : ℤ) ^ r) :=
          dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero ht) _
        rw [← h1]
        exact dvd_sub (Int.dvd_of_emod_eq_zero h0) hd1
      exact hc (Int.emod_eq_zero_of_dvd (dvd_neg.mp hd))
    simp only [hnd, false_and, ↓reduceIte]
  rw [Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero (hzero j hj), mul_zero]

lemma primeFibreAvg_mod_eq (p r : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    primeFibreAvg p r f (x % p ^ (r - 1)) = primeFibreAvg p r f x := by
  simp only [primeFibreAvg, Nat.mod_mod]

lemma primeFibreAvg_smul (p r : ℕ) (α : ℝ) (f : ℕ → ℝ) (x : ℕ) :
    primeFibreAvg p r (fun z => α * f z) x = α * primeFibreAvg p r f x := by
  unfold primeFibreAvg; rw [← Finset.mul_sum]; ring

lemma primeFibreAvg_idem {p : ℕ} (hp : 0 < p) (r : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    primeFibreAvg p r (primeFibreAvg p r f) x = primeFibreAvg p r f x := by
  unfold primeFibreAvg
  have hcongr : ∀ j ∈ Finset.range p,
      primeFibreAvg p r f (x % p ^ (r - 1) + j * p ^ (r - 1)) = primeFibreAvg p r f x := fun j _ => by
    unfold primeFibreAvg; simp only [Nat.add_mul_mod_self_right, Nat.mod_mod]
  change (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
    primeFibreAvg p r f (x % p ^ (r - 1) + j * p ^ (r - 1)) = primeFibreAvg p r f x
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp [hp_ne]

/-! ## 2. `p`-to-`1` Top-Digit Fibres, Cardinality, & Euler Period -/

lemma sum_primeCoprimeClasses_succ {p r : ℕ} (hp : Nat.Prime p) (hr : 1 ≤ r) (f : ℕ → ℝ) :
    ∑ x ∈ primeCoprimeClasses p (r + 1), f x =
      ∑ x₀ ∈ primeCoprimeClasses p r, ∑ j ∈ Finset.range p, f (x₀ + j * p ^ r) := by
  have hpow_pos : 0 < p ^ r := pow_pos hp.pos r
  have hp_dvd : p ∣ p ^ r := dvd_pow_self p (by omega)
  let S := primeCoprimeClasses p r ×ˢ Finset.range p
  rw [show ∑ x₀ ∈ primeCoprimeClasses p r, ∑ j ∈ Finset.range p, f (x₀ + j * p ^ r) =
      ∑ q ∈ S, f (q.1 + q.2 * p ^ r) from
      (Finset.sum_product (primeCoprimeClasses p r) (Finset.range p) (fun q => f (q.1 + q.2 * p ^ r))).symm]
  symm
  refine Finset.sum_bij (fun q _ => q.1 + q.2 * p ^ r) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x₀, j⟩ hq
    rcases Finset.mem_product.mp hq with ⟨hx₀, hj⟩
    rw [mem_primeCoprimeClasses_iff] at hx₀ ⊢
    have hj_lt : j < p := Finset.mem_range.mp hj
    have hlt : x₀ + j * p ^ r < p ^ (r + 1) := by rw [pow_succ']; nlinarith [hx₀.1, hj_lt]
    have hm : (x₀ + j * p ^ r) % p = x₀ % p := by
      rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right hp_dvd j), add_zero, Nat.mod_mod]
    exact ⟨hlt, by rw [hm]; exact hx₀.2⟩
  · rintro ⟨x₁, j₁⟩ h₁ ⟨x₂, j₂⟩ h₂ heq
    rcases Finset.mem_product.mp h₁ with ⟨hx₁, _⟩
    rcases Finset.mem_product.mp h₂ with ⟨hx₂, _⟩
    rw [mem_primeCoprimeClasses_iff] at hx₁ hx₂
    have hj : j₁ = j₂ := by
      have q1 : (x₁ + j₁ * p ^ r) / p ^ r = j₁ := by
        rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hx₁.1, zero_add]
      have q2 : (x₂ + j₂ * p ^ r) / p ^ r = j₂ := by
        rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hx₂.1, zero_add]
      rw [← q1, ← q2, heq]
    subst hj; exact Prod.ext (Nat.add_right_cancel heq) rfl
  · intro x hx
    rw [mem_primeCoprimeClasses_iff] at hx
    let x₀ := x % p ^ r
    let j := x / p ^ r
    have hj : j < p := by
      have hxlt : x < p ^ r * p := by rw [pow_succ] at hx; exact hx.1
      exact Nat.div_lt_of_lt_mul hxlt
    have hx₀ : x₀ ∈ primeCoprimeClasses p r := mem_primeCoprimeClasses_iff.mpr
      ⟨Nat.mod_lt x hpow_pos, by rw [Nat.mod_mod_of_dvd x hp_dvd]; exact hx.2⟩
    refine ⟨(x₀, j), Finset.mem_product.mpr ⟨hx₀, Finset.mem_range.mpr hj⟩, ?_⟩
    dsimp [x₀, j]; rw [add_comm, mul_comm]; exact Nat.div_add_mod x (p ^ r)

lemma primeCoprimeClasses_card {p r : ℕ} (hp : Nat.Prime p) (hr : 1 ≤ r) :
    (primeCoprimeClasses p r).card = (p - 1) * p ^ (r - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction n with
  | zero =>
      simp only [Nat.add_sub_cancel, pow_zero, mul_one]
      have heq : primeCoprimeClasses p 1 = Finset.Ico 1 p := by
        ext x; rw [mem_primeCoprimeClasses_iff, Finset.mem_Ico, pow_one]
        constructor
        · rintro ⟨hlt, hnd⟩
          have : x ≠ 0 := fun h => by subst h; simp at hnd
          omega
        · rintro ⟨h1, hlt⟩; exact ⟨hlt, by rw [Nat.mod_eq_of_lt hlt]; omega⟩
      rw [heq, Nat.card_Ico]
  | succ m ih =>
      have hsumR := sum_primeCoprimeClasses_succ hp (by omega : 1 ≤ m + 1) (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsumR
      have hcardR : ((primeCoprimeClasses p (m + 2)).card : ℝ) =
          (p : ℝ) * ((primeCoprimeClasses p (m + 1)).card : ℝ) := by linarith only [hsumR]
      have hcard : (primeCoprimeClasses p (m + 2)).card = p * (primeCoprimeClasses p (m + 1)).card := by
        exact_mod_cast hcardR
      rw [hcard, ih, show m + 2 - 1 = (m + 1 - 1) + 1 by omega, pow_succ']; ring

lemma primeCoprimeMean_primeFibreAvg {p r : ℕ} (hp : Nat.Prime p) (hr : 1 ≤ r) (f : ℕ → ℝ) :
    primeCoprimeMean p r (primeFibreAvg p (r + 1) f) = primeCoprimeMean p (r + 1) f := by
  have hsum : ∑ x₀ ∈ primeCoprimeClasses p r, primeFibreAvg p (r + 1) f x₀ =
      (1 / (p : ℝ)) * ∑ x ∈ primeCoprimeClasses p (r + 1), f x := by
    rw [sum_primeCoprimeClasses_succ hp hr f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₀ hx₀ => ?_
    unfold primeFibreAvg
    rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt (mem_primeCoprimeClasses_iff.mp hx₀).1]
  have hcard_rel : ((primeCoprimeClasses p (r + 1)).card : ℝ) =
      (p : ℝ) * ((primeCoprimeClasses p r).card : ℝ) := by
    rw [primeCoprimeClasses_card hp (by omega : 1 ≤ r + 1), primeCoprimeClasses_card hp hr]
    simp only [Nat.add_sub_cancel]
    push_cast
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    ring
  have hne : ((primeCoprimeClasses p r).card : ℝ) ≠ 0 := by
    rw [primeCoprimeClasses_card hp hr]
    have h1 : 0 < p - 1 := by have := hp.two_le; omega
    have h2 : 0 < p ^ (r - 1) := pow_pos hp.pos (r - 1)
    exact_mod_cast (Nat.mul_pos h1 h2).ne'
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  unfold primeCoprimeMean; rw [hsum, hcard_rel]; field_simp [hne, hp_ne]

lemma isCoprime_prime_pow_of_not_dvd {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {r : ℕ}
    (hc : c % (p : ℤ) ≠ 0) : IsCoprime ((p : ℤ) ^ r) c := by
  have hpc : IsCoprime (p : ℤ) c := by
    refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
    have hd1 : Nat.gcd p c.natAbs ∣ p := Nat.gcd_dvd_left p c.natAbs
    have hd2 : Nat.gcd p c.natAbs ∣ c.natAbs := Nat.gcd_dvd_right p c.natAbs
    rcases hp.eq_one_or_self_of_dvd _ hd1 with h1 | hpp
    · exact h1
    · exfalso; rw [hpp] at hd2
      have : (p : ℤ) ∣ c := Int.natCast_dvd.mpr hd2
      exact hc (Int.emod_eq_zero_of_dvd this)
  exact hpc.pow_left

lemma mulModPrimePow_mem_coprimeClasses {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {r y : ℕ}
    (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (hy : y % p ≠ 0) :
    mulModPrimePow p c r y ∈ primeCoprimeClasses p r := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  refine mem_primeCoprimeClasses_iff.mpr ⟨intModPrimePow_lt hp.pos r _, ?_⟩
  unfold mulModPrimePow; rw [intModPrimePow_mod_p hp.pos hr]
  intro h0
  have hd : (p : ℤ) ∣ c * (y : ℤ) := Int.dvd_of_emod_eq_zero (by
    have hnn : 0 ≤ (c * (y : ℤ)) % (p : ℤ) :=
      Int.emod_nonneg (c * (y : ℤ)) (by exact_mod_cast hp.pos.ne')
    omega)
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h1 | h2
  · exact hc (Int.emod_eq_zero_of_dvd h1)
  · have : p ∣ y := by exact_mod_cast h2
    exact hy (Nat.mod_eq_zero_of_dvd this)

lemma primeCoprimeMean_conj {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {r : ℕ}
    (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (f : ℕ → ℝ) :
    primeCoprimeMean p r (fun x => f (mulModPrimePow p c r x)) = primeCoprimeMean p r f := by
  unfold primeCoprimeMean; congr 1
  refine Finset.sum_bij (fun x _ => mulModPrimePow p c r x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx; exact mulModPrimePow_mem_coprimeClasses hp hr hc (mem_primeCoprimeClasses_iff.mp hx).2
  · intro x₁ hx₁ x₂ hx₂ heq
    have hm1 := mem_primeCoprimeClasses_iff.mp hx₁
    have hm2 := mem_primeCoprimeClasses_iff.mp hx₂
    have hZ := (intModPrimePow_eq_iff hp.pos).mp heq
    have hdvd : (p : ℤ) ^ r ∣ c * ((x₁ : ℤ) - (x₂ : ℤ)) := by
      have : (c * (x₁ : ℤ) - c * (x₂ : ℤ)) % (p : ℤ) ^ r = 0 := by
        rw [Int.sub_emod, hZ, sub_self, Int.zero_emod]
      rw [show c * ((x₁ : ℤ) - (x₂ : ℤ)) = c * (x₁ : ℤ) - c * (x₂ : ℤ) by ring]
      exact Int.dvd_of_emod_eq_zero this
    obtain ⟨k, hk⟩ := (isCoprime_prime_pow_of_not_dvd hp hc).dvd_of_dvd_mul_left hdvd
    have hlt1 : (x₁ : ℤ) < (p : ℤ) ^ r := by exact_mod_cast hm1.1
    have hlt2 : (x₂ : ℤ) < (p : ℤ) ^ r := by exact_mod_cast hm2.1
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  · intro z hz
    have hm := mem_primeCoprimeClasses_iff.mp hz
    obtain ⟨u, v, huv⟩ := (isCoprime_prime_pow_of_not_dvd hp hc).symm
    let x : ℕ := intModPrimePow p r (u * (z : ℤ))
    have hmul : mulModPrimePow p c r x = z := by
      unfold mulModPrimePow
      have hZ : intModPrimePow p r (c * (x : ℤ)) = intModPrimePow p r (z : ℤ) := by
        rw [intModPrimePow_eq_iff hp.pos, Int.mul_emod, intModPrimePow_coe hp.pos,
          Int.emod_emod, ← Int.mul_emod]
        have : c * (u * (z : ℤ)) = (z : ℤ) + (-v * (z : ℤ)) * (p : ℤ) ^ r := by
          linear_combination (z : ℤ) * huv
        rw [this, Int.add_mul_emod_self_right]
      rw [hZ]; unfold intModPrimePow
      have hlt : (z : ℤ) < (p : ℤ) ^ r := by exact_mod_cast hm.1
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg z) hlt]; omega
    have hx_nd : x % p ≠ 0 := by
      rw [show x = intModPrimePow p r (u * (z : ℤ)) from rfl, intModPrimePow_mod_p hp.pos hr]
      intro h0
      have hd : (p : ℤ) ∣ u * (z : ℤ) := Int.dvd_of_emod_eq_zero (by
        have hnn : 0 ≤ (u * (z : ℤ)) % (p : ℤ) :=
          Int.emod_nonneg (u * (z : ℤ)) (by exact_mod_cast hp.pos.ne')
        omega)
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h1 | h2
      · have hpQ : (p : ℤ) ∣ (p : ℤ) ^ r := dvd_pow_self (p : ℤ) (by omega)
        have h1d : (p : ℤ) ∣ 1 := by
          have := dvd_add (dvd_mul_of_dvd_right h1 c) (dvd_mul_of_dvd_right hpQ v)
          rwa [show c * u + v * (p : ℤ) ^ r = 1 by linarith only [huv]] at this
        have h1n : p ∣ 1 := by exact_mod_cast h1d
        exact hp.not_dvd_one h1n
      · exact hm.2 (Nat.mod_eq_zero_of_dvd (by exact_mod_cast h2))
    exact ⟨x, mem_primeCoprimeClasses_iff.mpr ⟨intModPrimePow_lt hp.pos r _, hx_nd⟩, hmul⟩

/-- **Universal Euler Period (`∀` odd prime `p`, `∀ r ≥ 1`).** -/
lemma two_pow_totient_mod_prime_pow {p r : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hr : 1 ≤ r) :
    2 ^ ((p - 1) * p ^ (r - 1)) % p ^ r = 1 := by
  have hcop : Nat.Coprime 2 (p ^ r) :=
    ((Nat.coprime_primes (by decide : Nat.Prime 2) hp).mpr hp2.symm).pow_right r
  have hmod := Nat.ModEq.pow_totient hcop
  have htot : Nat.totient (p ^ r) = (p - 1) * p ^ (r - 1) := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < r), mul_comm]
  rw [htot] at hmod
  have hgt : 1 < p ^ r := Nat.one_lt_pow (by omega) hp.one_lt
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hgt] using hmod

end CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase

-- APAF Bioinformatics | GeneralPrimeKirchhoffOperatorDefs.lean | Approved | 2026-12-26
