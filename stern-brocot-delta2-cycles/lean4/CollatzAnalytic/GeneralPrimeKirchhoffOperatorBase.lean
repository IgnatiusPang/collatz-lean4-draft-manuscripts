/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# General Odd-Prime Backward Kirchhoff Operator `K_{p, r}^{(c)}(s)` (Base Theory)

Generalises the `3`-adic backward Kirchhoff operator to every odd prime `p ≥ 3`, every real
exponent `s > 0`, every level `r ≥ 1`, and every `c : ℤ` with `p ∤ c`:

1. **`primeCoprimeClasses_card`, `sum_primeCoprimeClasses_succ`, `primeCoprimeMean_primeFibreAvg`,
   & `primeCoprimeMean_conj`:** `p`-to-`1` top-digit fibre decomposition on `(ℤ / p^r ℤ)^×`.
2. **`two_pow_totient_mod_prime_pow`:** Universal Euler period `2^((p - 1) * p^(r - 1)) ≡ 1 (mod p^r)`.
3. **`primeKirchhoffOp_eq_of_primeFibreAvg` (`∀ r ≥ 2`):** Top-digit fibre factorisation.
4. **`primeFibreAvg_primeKirchhoffOp_eq` (`∀ r ≥ 2`):** Exact projection commutation via period-`p`
   geometric-sum collapse (`geom_sum_mul`).
5. **`primeKirchhoffOp_odd_c_conjugacy` (`∀ r ≥ 1, p ∤ c`):** Multiplication by `c (mod p^r)`
   conjugates `K_{p, r}^{(+1)}(s)` to `K_{p, r}^{(c)}(s)`.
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

/-! ## 3. Affine Bijection on `Finset.range p` & Top-Digit Fibre Factorisation -/

/-- For any odd prime `p` and `p ∤ a`, `j ↦ (b + j * a) mod p` permutes `Finset.range p`. -/
lemma sum_range_prime_affine_bij {p : ℕ} (hp : Nat.Prime p) {a : ℤ} (ha : a % (p : ℤ) ≠ 0)
    (b : ℤ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range p, g (((b + (j : ℤ) * a) % (p : ℤ)).toNat) = ∑ k ∈ Finset.range p, g k := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have ha_ne : (a : ZMod p) ≠ 0 := fun h => by
    have hd : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h
    exact ha (Int.emod_eq_zero_of_dvd hd)
  let φ : ℕ → ℕ := fun j => ((b + (j : ℤ) * a) % (p : ℤ)).toNat
  have hφ_lt : ∀ j, φ j < p := fun j => by
    dsimp [φ]
    have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hnn := Int.emod_nonneg (b + (j : ℤ) * a) hpZ.ne'
    have hlt := Int.emod_lt_of_pos (b + (j : ℤ) * a) hpZ
    omega
  have hφ_zmod : ∀ j, ((φ j : ℕ) : ZMod p) = (b : ZMod p) + (j : ZMod p) * (a : ZMod p) := fun j => by
    dsimp [φ]
    have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hZ : ((((b + (j : ℤ) * a) % (p : ℤ)).toNat : ℕ) : ℤ) = (b + (j : ℤ) * a) % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
    have hcast := congrArg (fun x : ℤ => (x : ZMod p)) hZ
    rw [Int.cast_natCast] at hcast
    rw [hcast, ZMod.intCast_mod]; push_cast; rfl
  refine Finset.sum_bij (fun j _ => φ j) (fun j _ => Finset.mem_range.mpr (hφ_lt j)) ?_ ?_ (fun _ _ => rfl)
  · intro j₁ h₁ j₂ h₂ heq
    have hz : (b : ZMod p) + (j₁ : ZMod p) * (a : ZMod p) = (b : ZMod p) + (j₂ : ZMod p) * (a : ZMod p) := by
      rw [← hφ_zmod j₁, ← hφ_zmod j₂, heq]
    have hmul : (j₁ : ZMod p) * (a : ZMod p) = (j₂ : ZMod p) * (a : ZMod p) := add_left_cancel hz
    have hjz : (j₁ : ZMod p) = (j₂ : ZMod p) := mul_right_cancel₀ ha_ne hmul
    have hv := congrArg ZMod.val hjz
    rwa [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Finset.mem_range.mp h₁), Nat.mod_eq_of_lt (Finset.mem_range.mp h₂)] at hv
  · intro k hk
    let jz : ZMod p := ((k : ZMod p) - (b : ZMod p)) * (a : ZMod p)⁻¹
    refine ⟨jz.val, Finset.mem_range.mpr (ZMod.val_lt jz), ?_⟩
    have hz : ((φ jz.val : ℕ) : ZMod p) = (k : ZMod p) := by
      rw [hφ_zmod, ZMod.natCast_zmod_val]; dsimp [jz]
      rw [mul_assoc, inv_mul_cancel₀ ha_ne, mul_one]; ring
    have hv := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hφ_lt jz.val), Nat.mod_eq_of_lt (Finset.mem_range.mp hk)] at hv

lemma two_pow_not_dvd_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (a : ℕ) :
    ((2 : ℤ) ^ a) % (p : ℤ) ≠ 0 := by
  intro h0
  have hd : (p : ℤ) ∣ (2 : ℤ) ^ a := Int.dvd_of_emod_eq_zero h0
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (by exact_mod_cast hd)
  rcases (Nat.prime_two.eq_one_or_self_of_dvd p h2) with h1 | h2'
  · exact hp.ne_one h1
  · exact hp2 h2'

lemma sum_top_digit_shift_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (x₀ : ℤ) (a : ℕ) :
    (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
      f (intModPrimePow p r (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1))) =
    primeFibreAvg p r f (intModPrimePow p r x₀) := by
  let Q' : ℕ := p ^ (r - 1)
  have hQ'_pos : 0 < Q' := pow_pos hp.pos (r - 1)
  have hQ_eq : p ^ r = p * Q' := by
    dsimp [Q']; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hQ_Z : (p : ℤ) ^ r = (p : ℤ) * (Q' : ℤ) := by exact_mod_cast hQ_eq
  let x' : ℕ := intModPrimePow p (r - 1) x₀
  have hx'_mod : intModPrimePow p r x₀ % Q' = x' := intModPrimePow_mod_eq hp.pos (by omega) x₀
  have hx'_lt : x' < Q' := intModPrimePow_lt hp.pos (r - 1) x₀
  let q₀ : ℤ := (x₀ / (Q' : ℤ)) % (p : ℤ)
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hx0_decomp : x₀ % (p : ℤ) ^ r = (x' : ℤ) + q₀ * (Q' : ℤ) := by
    have hx'Z : (x' : ℤ) = x₀ % (Q' : ℤ) := intModPrimePow_coe hp.pos (r - 1) x₀
    have hdiv1 := Int.mul_ediv_add_emod x₀ (Q' : ℤ)
    have hdiv2 := Int.mul_ediv_add_emod (x₀ / (Q' : ℤ)) (p : ℤ)
    have hdecomp : x₀ = (x' : ℤ) + q₀ * (Q' : ℤ) + ((x₀ / (Q' : ℤ)) / (p : ℤ)) * (p : ℤ) ^ r := by
      rw [hQ_Z]; dsimp [q₀]
      have : (Q' : ℤ) * (x₀ / (Q' : ℤ)) + (x' : ℤ) = x₀ := by rw [hx'Z]; linarith only [hdiv1]
      nlinarith only [this, hdiv2]
    calc x₀ % (p : ℤ) ^ r
        = ((x' : ℤ) + q₀ * (Q' : ℤ) + ((x₀ / (Q' : ℤ)) / (p : ℤ)) * (p : ℤ) ^ r) % (p : ℤ) ^ r := by
          conv_lhs => rw [hdecomp]
      _ = ((x' : ℤ) + q₀ * (Q' : ℤ)) % (p : ℤ) ^ r := Int.add_mul_emod_self_right _ _ _
      _ = (x' : ℤ) + q₀ * (Q' : ℤ) := by
          have hnn : 0 ≤ (x' : ℤ) + q₀ * (Q' : ℤ) := by
            have := Int.emod_nonneg (x₀ / (Q' : ℤ)) hpZ_pos.ne'; nlinarith
          have hlt : (x' : ℤ) + q₀ * (Q' : ℤ) < (p : ℤ) ^ r := by
            have := Int.emod_lt_of_pos (x₀ / (Q' : ℤ)) hpZ_pos; rw [hQ_Z]; nlinarith
          exact Int.emod_eq_of_lt hnn hlt
  have hshift : ∀ j : ℕ,
      intModPrimePow p r (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1)) =
        x' + (((q₀ + (j : ℤ) * (2 : ℤ) ^ a) % (p : ℤ)).toNat) * Q' := by
    intro j
    have hQZ : (p : ℤ) ^ (r - 1) = (Q' : ℤ) := by dsimp [Q']
    have h1 : (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (Q' : ℤ)) % (p : ℤ) ^ r =
        ((x' : ℤ) + (q₀ + (j : ℤ) * (2 : ℤ) ^ a) * (Q' : ℤ)) % (p : ℤ) ^ r := by
      calc (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (Q' : ℤ)) % (p : ℤ) ^ r
          = (x₀ % (p : ℤ) ^ r + ((j : ℤ) * (2 : ℤ) ^ a * (Q' : ℤ)) % (p : ℤ) ^ r) % (p : ℤ) ^ r :=
            Int.add_emod _ _ _
        _ = ((x' : ℤ) + q₀ * (Q' : ℤ) + ((j : ℤ) * (2 : ℤ) ^ a * (Q' : ℤ)) % (p : ℤ) ^ r) % (p : ℤ) ^ r := by
            rw [hx0_decomp]
        _ = (((x' : ℤ) + q₀ * (Q' : ℤ)) % (p : ℤ) ^ r +
              ((j : ℤ) * (2 : ℤ) ^ a * (Q' : ℤ)) % (p : ℤ) ^ r) % (p : ℤ) ^ r := by
            rw [Int.add_emod ((x' : ℤ) + q₀ * (Q' : ℤ)), Int.emod_emod, ← Int.add_emod,
              Int.add_emod ((x' : ℤ) + q₀ * (Q' : ℤ))]
        _ = ((x' : ℤ) + (q₀ + (j : ℤ) * (2 : ℤ) ^ a) * (Q' : ℤ)) % (p : ℤ) ^ r := by
            rw [← Int.add_emod]; ring_nf
    set t := q₀ + (j : ℤ) * (2 : ℤ) ^ a
    have ht := Int.mul_ediv_add_emod t (p : ℤ)
    have h2 : ((x' : ℤ) + t * (Q' : ℤ)) % (p : ℤ) ^ r = (x' : ℤ) + (t % (p : ℤ)) * (Q' : ℤ) := by
      have hsplit : (x' : ℤ) + t * (Q' : ℤ) =
          (x' : ℤ) + (t % (p : ℤ)) * (Q' : ℤ) + (t / (p : ℤ)) * (p : ℤ) ^ r := by
        rw [hQ_Z]; nlinarith only [ht]
      rw [hsplit, Int.add_mul_emod_self_right]
      have hnn : 0 ≤ (x' : ℤ) + (t % (p : ℤ)) * (Q' : ℤ) := by
        have := Int.emod_nonneg t hpZ_pos.ne'; nlinarith
      have hlt : (x' : ℤ) + (t % (p : ℤ)) * (Q' : ℤ) < (p : ℤ) ^ r := by
        have := Int.emod_lt_of_pos t hpZ_pos; rw [hQ_Z]; nlinarith
      exact Int.emod_eq_of_lt hnn hlt
    have hZ : (intModPrimePow p r (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1)) : ℤ) =
        ((x' + ((t % (p : ℤ)).toNat) * Q' : ℕ) : ℤ) := by
      rw [intModPrimePow_coe hp.pos, hQZ, h1, h2]; push_cast
      rw [Int.toNat_of_nonneg (Int.emod_nonneg t hpZ_pos.ne')]
    exact_mod_cast hZ
  simp_rw [hshift]
  unfold primeFibreAvg; rw [hx'_mod]; congr 1
  exact sum_range_prime_affine_bij hp (two_pow_not_dvd_prime hp hp2 a) q₀ (fun k => f (x' + k * Q'))

private lemma primeKirchhoffOp_eq_sum_fibreAvg {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    primeKirchhoffOp p c s r f y =
      ∑ a ∈ Finset.Icc 1 ((p - 1) * p ^ r),
        let num₀ : ℤ := (2 : ℤ) ^ a * ((y % p ^ r : ℕ) : ℤ) - c
        if num₀ % (p : ℤ) = 0 ∧ (intModPrimePow p r (num₀ / (p : ℤ))) % p ≠ 0 then
          primeStepWeight p s ((p - 1) * p ^ r) a *
            primeFibreAvg p r f (intModPrimePow p r (num₀ / (p : ℤ)))
        else 0 := by
  unfold primeKirchhoffOp; dsimp only
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  set ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
  set num₀ : ℤ := (2 : ℤ) ^ a * ym - c
  have hQ_eq : (p : ℤ) ^ r = (p : ℤ) * (p : ℤ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hpZ_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hnum_eq : ∀ j : ℕ, (2 : ℤ) ^ a * (ym + (j : ℤ) * (p : ℤ) ^ r) - c =
      num₀ + (p : ℤ) * ((j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1)) := fun j => by
    dsimp [num₀]; rw [hQ_eq]; ring
  have hdiv_eq : ∀ j : ℕ, ((2 : ℤ) ^ a * (ym + (j : ℤ) * (p : ℤ) ^ r) - c) / (p : ℤ) =
      num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1) := fun j => by
    rw [hnum_eq j, Int.add_mul_ediv_left _ _ hpZ_ne]
  have hmodp_eq : ∀ j : ℕ, ((2 : ℤ) ^ a * (ym + (j : ℤ) * (p : ℤ) ^ r) - c) % (p : ℤ) =
      num₀ % (p : ℤ) := fun j => by rw [hnum_eq j, Int.add_mul_emod_self_left]
  have hp_dvd_Q' : (p : ℤ) ∣ (p : ℤ) ^ (r - 1) := dvd_pow_self (p : ℤ) (by omega)
  have hxp_eq : ∀ j : ℕ,
      intModPrimePow p r (((2 : ℤ) ^ a * (ym + (j : ℤ) * (p : ℤ) ^ r) - c) / (p : ℤ)) % p =
        intModPrimePow p r (num₀ / (p : ℤ)) % p := fun j => by
    rw [hdiv_eq j, intModPrimePow_mod_p hp.pos (by omega : 1 ≤ r),
      intModPrimePow_mod_p hp.pos (by omega : 1 ≤ r)]
    congr 1; rw [Int.add_emod, Int.mul_emod, Int.emod_eq_zero_of_dvd hp_dvd_Q']; simp
  by_cases hcond : num₀ % (p : ℤ) = 0 ∧ intModPrimePow p r (num₀ / (p : ℤ)) % p ≠ 0
  · simp_rw [hmodp_eq, hxp_eq, hdiv_eq]
    rw [ite_eq_left hcond]
    have hcongr : ∑ j ∈ Finset.range p,
        (if num₀ % (p : ℤ) = 0 ∧ intModPrimePow p r (num₀ / (p : ℤ)) % p ≠ 0 then
          primeStepWeight p s ((p - 1) * p ^ r) a *
            f (intModPrimePow p r (num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1)))
         else 0) =
        primeStepWeight p s ((p - 1) * p ^ r) a *
          ∑ j ∈ Finset.range p,
            f (intModPrimePow p r (num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ite_eq_left hcond
    rw [hcongr]
    have hswap : (1 / (p : ℝ)) * (primeStepWeight p s ((p - 1) * p ^ r) a *
        ∑ j ∈ Finset.range p,
          f (intModPrimePow p r (num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1)))) =
        primeStepWeight p s ((p - 1) * p ^ r) a *
        ((1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
          f (intModPrimePow p r (num₀ / (p : ℤ) + (j : ℤ) * (2 : ℤ) ^ a * (p : ℤ) ^ (r - 1)))) := by ring
    rw [hswap, sum_top_digit_shift_prime hp hp2 hr f (num₀ / (p : ℤ)) a]
  · simp_rw [hmodp_eq, hxp_eq]
    rw [ite_eq_right hcond, Finset.sum_eq_zero (fun j _ => ite_eq_right hcond), mul_zero]

/-- **Universal Top-Digit Fibre Factorisation (`∀` odd prime `p`, `r ≥ 2`, `s : ℝ`, `c : ℤ`).** -/
theorem primeKirchhoffOp_eq_of_primeFibreAvg {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    primeKirchhoffOp p c s r f y = primeKirchhoffOp p c s r (primeFibreAvg p r f) y := by
  rw [primeKirchhoffOp_eq_sum_fibreAvg hp hp2 hr f y,
    primeKirchhoffOp_eq_sum_fibreAvg hp hp2 hr (primeFibreAvg p r f) y]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [primeFibreAvg_idem hp.pos]

/-! ## 4. Exact Period-`p` Collapse & Projection Commutation -/

private lemma two_rpow_nat_mul_prime {s : ℝ} {x : ℕ} (n : ℕ) :
    (2 : ℝ) ^ (s * ((n * x : ℕ) : ℝ)) = ((2 : ℝ) ^ (s * (x : ℝ))) ^ n := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (s * (x : ℝ))) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; push_cast; ring

lemma geom_period_p_collapse_param {p : ℕ} (hp : Nat.Prime p) {s : ℝ} {P' b : ℕ}
    (hs : 0 < s) (hP'_pos : 1 ≤ P') (hbP : b ≤ P') :
    ∑ q ∈ Finset.range p, primeStepWeight p s (p * P') (b + q * P') =
      primeStepWeight p s P' b := by
  set X : ℝ := (2 : ℝ) ^ (s * (P' : ℝ))
  set B : ℝ := (2 : ℝ) ^ (s * ((P' - b : ℕ) : ℝ))
  have hX_gt : (1 : ℝ) < X :=
    Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast (by omega : 0 < P')))
  have hden1 : X - 1 ≠ 0 := by linarith
  have hdenp : X ^ p - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ hX_gt hp.pos.ne'))
  have hpP' : (2 : ℝ) ^ (s * ((p * P' : ℕ) : ℝ)) = X ^ p := two_rpow_nat_mul_prime p
  have hterm : ∀ q ∈ Finset.range p,
      primeStepWeight p s (p * P') (b + q * P') =
        ((p : ℝ) ^ s * B / (X ^ p - 1)) * X ^ (p - 1 - q) := by
    intro q hq
    have hq_lt : q < p := Finset.mem_range.mp hq
    have hnat : p * P' - (b + q * P') = (P' - b) + (p - 1 - q) * P' := by
      have h1 : (p - 1 - q) * P' + (q + 1) * P' = p * P' := by
        rw [← add_mul]; congr 1; omega
      have h2 : (q + 1) * P' = P' + q * P' := by ring
      omega
    unfold primeStepWeight
    rw [hpP', hnat, Nat.cast_add, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      two_rpow_nat_mul_prime (p - 1 - q)]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hrev : ∑ q ∈ Finset.range p, X ^ (p - 1 - q) = ∑ i ∈ Finset.range p, X ^ i := by
    refine Finset.sum_bij (fun q _ => p - 1 - q)
      (fun q hq => Finset.mem_range.mpr (by have := Finset.mem_range.mp hq; omega))
      (fun q₁ h₁ q₂ h₂ heq => by
        have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
      (fun i hi => ⟨p - 1 - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
        by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ => rfl)
  rw [hrev]
  have hgeom : (∑ i ∈ Finset.range p, X ^ i) * (X - 1) = X ^ p - 1 := geom_sum_mul X p
  have hsum_eq : ∑ i ∈ Finset.range p, X ^ i = (X ^ p - 1) / (X - 1) :=
    (eq_div_iff hden1).mpr hgeom
  rw [hsum_eq]; unfold primeStepWeight; change (p : ℝ) ^ s * B / (X ^ p - 1) * ((X ^ p - 1) / (X - 1)) = (p : ℝ) ^ s * B / (X - 1)
  field_simp [hden1, hdenp]

/-- **Universal Exact Projection Commutation (`∀` odd prime `p`, `r ≥ 2`, `s > 0`, `c : ℤ`).** -/
theorem primeFibreAvg_primeKirchhoffOp_eq {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    primeFibreAvg p r (primeKirchhoffOp p c s r f) y =
      primeKirchhoffOp p c s (r - 1) (primeFibreAvg p r f) y := by
  let P' : ℕ := (p - 1) * p ^ (r - 1)
  have hP'_pos : 1 ≤ P' := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos (r - 1))
  have hP_eq : (p - 1) * p ^ r = p * P' := by
    dsimp [P']; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    ring
  have hpZ_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hcollapse : ∀ z : ℕ, primeKirchhoffOp p c s r f z =
      ∑ b ∈ Finset.Icc 1 P',
        let num₀ : ℤ := (2 : ℤ) ^ b * ((z % p ^ r : ℕ) : ℤ) - c
        if num₀ % (p : ℤ) = 0 ∧ (intModPrimePow p (r - 1) (num₀ / (p : ℤ))) % p ≠ 0 then
          primeStepWeight p s P' b * primeFibreAvg p r f (intModPrimePow p (r - 1) (num₀ / (p : ℤ)))
        else 0 := by
    intro z
    rw [primeKirchhoffOp_eq_sum_fibreAvg hp hp2 hr f z]
    have hsplit : ∑ a ∈ Finset.Icc 1 ((p - 1) * p ^ r),
          (let num₀ : ℤ := (2 : ℤ) ^ a * ((z % p ^ r : ℕ) : ℤ) - c
           if num₀ % (p : ℤ) = 0 ∧ intModPrimePow p r (num₀ / (p : ℤ)) % p ≠ 0 then
             primeStepWeight p s ((p - 1) * p ^ r) a *
               primeFibreAvg p r f (intModPrimePow p r (num₀ / (p : ℤ)))
           else 0) =
        ∑ pr ∈ Finset.Icc 1 P' ×ˢ Finset.range p,
          (let a := pr.1 + pr.2 * P'
           let num₀ : ℤ := (2 : ℤ) ^ a * ((z % p ^ r : ℕ) : ℤ) - c
           if num₀ % (p : ℤ) = 0 ∧ intModPrimePow p r (num₀ / (p : ℤ)) % p ≠ 0 then
             primeStepWeight p s (p * P') a *
               primeFibreAvg p r f (intModPrimePow p r (num₀ / (p : ℤ)))
           else 0) := by
      rw [hP_eq]; symm
      refine Finset.sum_bij (fun pr _ => pr.1 + pr.2 * P') ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨b, q⟩ hpr
        rcases Finset.mem_product.mp hpr with ⟨hb, hq⟩
        rw [Finset.mem_Icc] at hb ⊢; rw [Finset.mem_range] at hq
        dsimp only; exact ⟨by omega, by nlinarith⟩
      · rintro ⟨b₁, q₁⟩ h₁ ⟨b₂, q₂⟩ h₂ heq
        rcases Finset.mem_product.mp h₁ with ⟨hb₁, _⟩
        rcases Finset.mem_product.mp h₂ with ⟨hb₂, _⟩
        rw [Finset.mem_Icc] at hb₁ hb₂; dsimp only at heq
        have hq : q₁ = q₂ := by nlinarith
        subst hq; exact Prod.ext (by omega) rfl
      · intro a ha; rw [Finset.mem_Icc] at ha
        let b := (a - 1) % P' + 1; let q := (a - 1) / P'
        have hdm : P' * q + (a - 1) % P' = a - 1 := Nat.div_add_mod (a - 1) P'
        have hq_lt : q < p := by
          by_contra hge; have : p * P' ≤ P' * q := by nlinarith
          omega
        refine ⟨(b, q), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by
            have := Nat.mod_lt (a - 1) hP'_pos; omega⟩, Finset.mem_range.mpr hq_lt⟩, ?_⟩
        dsimp only [b, q] at hdm ⊢
        have hm : (a - 1) % P' + (a - 1) / P' * P' = a - 1 := by linarith only [hdm]
        omega
    rw [hsplit, Finset.sum_product]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb_m := Finset.mem_Icc.mp hb
    set zm : ℤ := ((z % p ^ r : ℕ) : ℤ)
    set num_b : ℤ := (2 : ℤ) ^ b * zm - c
    have hQ_eq : (p : ℤ) ^ r = (p : ℤ) * (p : ℤ) ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    have hq_rel : ∀ q : ℕ, ∃ k : ℤ,
        (2 : ℤ) ^ (b + q * P') * zm - c = num_b + k * (p : ℤ) ^ r := fun q => by
      have hpow_q : ((2 : ℤ) ^ P') ^ q % (p : ℤ) ^ r = 1 := by
        have hn : (2 ^ P') ^ q % p ^ r = 1 := by
          rw [Nat.pow_mod, two_pow_totient_mod_prime_pow hp hp2 (by omega : 1 ≤ r), one_pow]
          exact Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) hp.one_lt)
        exact_mod_cast hn
      have hdiv := Int.mul_ediv_add_emod (((2 : ℤ) ^ P') ^ q) ((p : ℤ) ^ r)
      rw [hpow_q] at hdiv
      set tq : ℤ := ((2 : ℤ) ^ P') ^ q / (p : ℤ) ^ r
      refine ⟨tq * (2 : ℤ) ^ b * zm, ?_⟩
      have h2 : (2 : ℤ) ^ (b + q * P') = (2 : ℤ) ^ b * ((2 : ℤ) ^ P') ^ q := by
        rw [pow_add, mul_comm q P', pow_mul]
      dsimp [num_b]; rw [h2, show ((2 : ℤ) ^ P') ^ q = 1 + tq * (p : ℤ) ^ r by dsimp [tq]; linarith only [hdiv]]
      ring
    have hcond_eq : ∀ q : ℕ,
        (((2 : ℤ) ^ (b + q * P') * zm - c) % (p : ℤ) = 0 ∧
          intModPrimePow p r (((2 : ℤ) ^ (b + q * P') * zm - c) / (p : ℤ)) % p ≠ 0) ↔
        (num_b % (p : ℤ) = 0 ∧ intModPrimePow p (r - 1) (num_b / (p : ℤ)) % p ≠ 0) := fun q => by
      obtain ⟨k, hk⟩ := hq_rel q
      rw [hk, show num_b + k * (p : ℤ) ^ r = num_b + (p : ℤ) * (k * (p : ℤ) ^ (r - 1)) by rw [hQ_eq]; ring,
        Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ hpZ_ne]
      have hp_eq : intModPrimePow p r (num_b / (p : ℤ) + k * (p : ℤ) ^ (r - 1)) % p =
          intModPrimePow p (r - 1) (num_b / (p : ℤ)) % p := by
        rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : r - 1 ≠ 0)),
          intModPrimePow_mod_eq hp.pos (by omega : r - 1 ≤ r), intModPrimePow_add_mul]
      exact and_congr_right fun _ => by rw [hp_eq]
    have hf_eq : ∀ q : ℕ,
        primeFibreAvg p r f (intModPrimePow p r (((2 : ℤ) ^ (b + q * P') * zm - c) / (p : ℤ))) =
          primeFibreAvg p r f (intModPrimePow p (r - 1) (num_b / (p : ℤ))) := fun q => by
      obtain ⟨k, hk⟩ := hq_rel q
      rw [hk, show num_b + k * (p : ℤ) ^ r = num_b + (p : ℤ) * (k * (p : ℤ) ^ (r - 1)) by rw [hQ_eq]; ring,
        Int.add_mul_ediv_left _ _ hpZ_ne, ← primeFibreAvg_mod_eq p r f,
        intModPrimePow_mod_eq hp.pos (by omega : r - 1 ≤ r), intModPrimePow_add_mul]
    by_cases hcb : num_b % (p : ℤ) = 0 ∧ intModPrimePow p (r - 1) (num_b / (p : ℤ)) % p ≠ 0
    · have hterm : ∀ q ∈ Finset.range p,
          (if ((2 : ℤ) ^ (b + q * P') * zm - c) % (p : ℤ) = 0 ∧
              intModPrimePow p r (((2 : ℤ) ^ (b + q * P') * zm - c) / (p : ℤ)) % p ≠ 0 then
            primeStepWeight p s (p * P') (b + q * P') *
              primeFibreAvg p r f (intModPrimePow p r (((2 : ℤ) ^ (b + q * P') * zm - c) / (p : ℤ)))
           else 0) =
          primeStepWeight p s (p * P') (b + q * P') *
            primeFibreAvg p r f (intModPrimePow p (r - 1) (num_b / (p : ℤ))) := fun q _ => by
        rw [ite_eq_left ((hcond_eq q).mpr hcb), hf_eq q]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, geom_period_p_collapse_param hp hs hP'_pos hb_m.2]
      exact (ite_eq_left hcb).symm
    · have hterm : ∀ q ∈ Finset.range p,
          (if ((2 : ℤ) ^ (b + q * P') * zm - c) % (p : ℤ) = 0 ∧
              intModPrimePow p r (((2 : ℤ) ^ (b + q * P') * zm - c) / (p : ℤ)) % p ≠ 0 then
            primeStepWeight p s (p * P') (b + q * P') *
              primeFibreAvg p r f (intModPrimePow p r (((2 : ℤ) ^ (b + q * P') * zm - c) / (p : ℤ)))
           else 0) = 0 := fun q _ => ite_eq_right (fun h => hcb ((hcond_eq q).mp h))
      rw [Finset.sum_eq_zero hterm]
      exact (ite_eq_right hcb).symm
  let Q' : ℕ := p ^ (r - 1)
  have hQ'_pos : 0 < Q' := pow_pos hp.pos (r - 1)
  have hQ_eq : p ^ r = p * Q' := by dsimp [Q']; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hstep_eq : ∀ j ∈ Finset.range p,
      primeKirchhoffOp p c s r f (y % Q' + j * Q') =
      ∑ b ∈ Finset.Icc 1 P',
        let num₀ : ℤ := (2 : ℤ) ^ b * (((y % Q' : ℕ) : ℤ) + (j : ℤ) * (Q' : ℤ)) - c
        if num₀ % (p : ℤ) = 0 ∧ (intModPrimePow p (r - 1) (num₀ / (p : ℤ))) % p ≠ 0 then
          primeStepWeight p s P' b * primeFibreAvg p r f (intModPrimePow p (r - 1) (num₀ / (p : ℤ)))
        else 0 := fun j hj => by
    have hlt : y % Q' + j * Q' < p ^ r := by
      have := Nat.mod_lt y hQ'_pos; have := Finset.mem_range.mp hj; rw [hQ_eq]; nlinarith
    rw [hcollapse (y % Q' + j * Q'), Nat.mod_eq_of_lt hlt]; push_cast; rfl
  change (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, primeKirchhoffOp p c s r f (y % Q' + j * Q') =
    (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
      ∑ b ∈ Finset.Icc 1 P',
        let num₀ : ℤ := (2 : ℤ) ^ b * (((y % Q' : ℕ) : ℤ) + (j : ℤ) * (Q' : ℤ)) - c
        if num₀ % (p : ℤ) = 0 ∧ (intModPrimePow p (r - 1) (num₀ / (p : ℤ))) % p ≠ 0 then
          primeStepWeight p s P' b * primeFibreAvg p r f (intModPrimePow p (r - 1) (num₀ / (p : ℤ)))
        else 0
  congr 1; exact Finset.sum_congr rfl hstep_eq

/-! ## 5. Universal `p ∤ c` Automorphism Conjugacy -/

/-- **Universal `p ∤ c` Automorphism Conjugacy (`∀` odd prime `p`, `r ≥ 1`, `s : ℝ`, `p ∤ c`).** -/
theorem primeKirchhoffOp_odd_c_conjugacy {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (f : ℕ → ℝ) (y : ℕ) :
    primeKirchhoffOp p c s r f (mulModPrimePow p c r y) =
      primeKirchhoffOp p 1 s r (fun x => f (mulModPrimePow p c r x)) y := by
  let Q : ℤ := (p : ℤ) ^ r
  let ym : ℤ := ((y % p ^ r : ℕ) : ℤ)
  have hpZ_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hz_mod : (((mulModPrimePow p c r y) % p ^ r : ℕ) : ℤ) = (c * ym) % Q := by
    have hlt : mulModPrimePow p c r y < p ^ r := intModPrimePow_lt hp.pos r _
    rw [Nat.mod_eq_of_lt hlt]
    unfold mulModPrimePow; rw [intModPrimePow_coe hp.pos]
    have hdm := Nat.div_add_mod y (p ^ r)
    have hy_Z : (y : ℤ) = ym + ((y / p ^ r : ℕ) : ℤ) * Q := by
      dsimp [ym, Q]; exact_mod_cast (by linarith : y = y % p ^ r + y / p ^ r * p ^ r)
    rw [hy_Z, show c * (ym + ((y / p ^ r : ℕ) : ℤ) * Q) = c * ym + (c * (y / p ^ r : ℕ)) * Q by ring,
      Int.add_mul_emod_self_right]
  let m : ℤ := (c * ym) / Q
  have hzm_eq : (c * ym) % Q = c * ym - m * Q := by
    have := Int.mul_ediv_add_emod (c * ym) Q; dsimp [m]; linarith
  have hz_mod' : (mulModPrimePow p c r y : ℤ) % (p : ℤ) ^ r = c * ym - m * Q := by
    have h1 : (mulModPrimePow p c r y : ℤ) % (p : ℤ) ^ r = ((mulModPrimePow p c r y % p ^ r : ℕ) : ℤ) := by
      rw [Int.natCast_emod]; push_cast; rfl
    exact h1.trans (hz_mod.trans hzm_eq)
  unfold primeKirchhoffOp; dsimp only; congr 1
  have hbij := sum_range_prime_affine_bij hp hc m (fun j =>
    ∑ a ∈ Finset.Icc 1 ((p - 1) * p ^ r),
      let num : ℤ := (2 : ℤ) ^ a * ((((mulModPrimePow p c r y % p ^ r : ℕ) : ℤ)) + (j : ℤ) * (p : ℤ) ^ r) - c
      if num % (p : ℤ) = 0 ∧ intModPrimePow p r (num / (p : ℤ)) % p ≠ 0 then
        primeStepWeight p s ((p - 1) * p ^ r) a * f (intModPrimePow p r (num / (p : ℤ)))
      else 0)
  rw [← hbij]
  refine Finset.sum_congr rfl fun j' _ => ?_
  let j : ℕ := ((m + (j' : ℤ) * c) % (p : ℤ)).toNat
  let t : ℤ := (m + (j' : ℤ) * c) / (p : ℤ)
  have hj_eq : (j : ℤ) = c * (j' : ℤ) + m - (p : ℤ) * t := by
    have hnn := Int.emod_nonneg (m + (j' : ℤ) * c) hpZ_ne
    have hdiv := Int.mul_ediv_add_emod (m + (j' : ℤ) * c) (p : ℤ)
    dsimp [j, t]; rw [Int.toNat_of_nonneg hnn]; linarith
  refine Finset.sum_congr rfl fun a _ => ?_
  set num₁ : ℤ := (2 : ℤ) ^ a * (ym + (j' : ℤ) * Q) - 1
  set num_c : ℤ := (2 : ℤ) ^ a * (((mulModPrimePow p c r y : ℤ) % (p : ℤ) ^ r) + (j : ℤ) * Q) - c
  have hnum_id : num_c = c * num₁ - (p : ℤ) * (t * (2 : ℤ) ^ a * Q) := by
    dsimp [num_c, num₁]; rw [hz_mod', hj_eq]; ring
  have hmodp_iff : num_c % (p : ℤ) = 0 ↔ num₁ % (p : ℤ) = 0 := by
    have hd_iff : (p : ℤ) ∣ num_c ↔ (p : ℤ) ∣ c * num₁ := by
      rw [hnum_id]; exact ⟨fun h => by
        have := dvd_add h (dvd_mul_right (p : ℤ) (t * (2 : ℤ) ^ a * Q))
        rwa [sub_add_cancel] at this,
        fun h => dvd_sub h (dvd_mul_right (p : ℤ) _)⟩
    constructor
    · intro h0
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (hd_iff.mp (Int.dvd_of_emod_eq_zero h0)) with h1 | h2
      · exact absurd (Int.emod_eq_zero_of_dvd h1) hc
      · exact Int.emod_eq_zero_of_dvd h2
    · intro h0; exact Int.emod_eq_zero_of_dvd (hd_iff.mpr (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h0) c))
  have hxc_eq : num₁ % (p : ℤ) = 0 →
      intModPrimePow p r (num_c / (p : ℤ)) = mulModPrimePow p c r (intModPrimePow p r (num₁ / (p : ℤ))) := by
    intro h1
    have hdiv_ok : num_c / (p : ℤ) = c * (num₁ / (p : ℤ)) - t * (2 : ℤ) ^ a * Q := by
      have hdm := Int.mul_ediv_add_emod num₁ (p : ℤ)
      rw [h1, add_zero] at hdm
      have hmul : num_c = (p : ℤ) * (c * (num₁ / (p : ℤ)) - t * (2 : ℤ) ^ a * Q) := by
        rw [hnum_id]
        calc c * num₁ - (p : ℤ) * (t * (2 : ℤ) ^ a * Q)
            = c * ((p : ℤ) * (num₁ / (p : ℤ))) - (p : ℤ) * (t * (2 : ℤ) ^ a * Q) := by rw [hdm]
          _ = (p : ℤ) * (c * (num₁ / (p : ℤ)) - t * (2 : ℤ) ^ a * Q) := by ring
      rw [hmul, Int.mul_ediv_cancel_left _ hpZ_ne]
    unfold mulModPrimePow
    rw [intModPrimePow_eq_iff hp.pos, hdiv_ok,
      show c * (num₁ / (p : ℤ)) - t * (2 : ℤ) ^ a * Q =
        c * (num₁ / (p : ℤ)) + (-(t * (2 : ℤ) ^ a)) * Q by ring,
      Int.add_mul_emod_self_right, Int.mul_emod c (intModPrimePow p r (num₁ / (p : ℤ)) : ℤ),
      intModPrimePow_coe hp.pos, Int.emod_emod, ← Int.mul_emod]
  change (if num_c % (p : ℤ) = 0 ∧ intModPrimePow p r (num_c / (p : ℤ)) % p ≠ 0 then
      primeStepWeight p s ((p - 1) * p ^ r) a * f (intModPrimePow p r (num_c / (p : ℤ)))
    else 0) =
    (if num₁ % (p : ℤ) = 0 ∧ intModPrimePow p r (num₁ / (p : ℤ)) % p ≠ 0 then
      primeStepWeight p s ((p - 1) * p ^ r) a *
        f (mulModPrimePow p c r (intModPrimePow p r (num₁ / (p : ℤ))))
    else 0)
  by_cases h1 : num₁ % (p : ℤ) = 0
  · have hxc := hxc_eq h1
    have hxp_iff : intModPrimePow p r (num_c / (p : ℤ)) % p ≠ 0 ↔
        intModPrimePow p r (num₁ / (p : ℤ)) % p ≠ 0 := by
      rw [hxc]; unfold mulModPrimePow; rw [intModPrimePow_mod_p hp.pos hr]
      constructor
      · intro hne h0; apply hne
        have hp_d : (p : ℤ) ∣ c * (intModPrimePow p r (num₁ / (p : ℤ)) : ℤ) :=
          dvd_mul_of_dvd_right (by exact_mod_cast Nat.dvd_of_mod_eq_zero h0) c
        rw [Int.emod_eq_zero_of_dvd hp_d]; rfl
      · intro hne h0; apply hne
        have hp_d : (p : ℤ) ∣ c * (intModPrimePow p r (num₁ / (p : ℤ)) : ℤ) :=
          Int.dvd_of_emod_eq_zero (by
            have := Int.emod_nonneg (c * (intModPrimePow p r (num₁ / (p : ℤ)) : ℤ)) hpZ_ne; omega)
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp_d with hc_d | hx_d
        · exact absurd (Int.emod_eq_zero_of_dvd hc_d) hc
        · exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast hx_d)
    by_cases hx1 : intModPrimePow p r (num₁ / (p : ℤ)) % p ≠ 0
    · rw [ite_eq_left ⟨hmodp_iff.mpr h1, hxp_iff.mpr hx1⟩, ite_eq_left ⟨h1, hx1⟩, hxc]
    · rw [ite_eq_right (fun h => hx1 (hxp_iff.mp h.2)), ite_eq_right (fun h => hx1 h.2)]
  · rw [ite_eq_right (fun h => h1 (hmodp_iff.mp h.1)), ite_eq_right (fun h => h1 h.1)]

/-- Iterated `p ∤ c` conjugacy. -/
theorem primeKirchhoffOp_iterate_odd_c_conjugacy {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((primeKirchhoffOp p c s r)^[n] f) (mulModPrimePow p c r y) =
        ((primeKirchhoffOp p 1 s r)^[n] (fun x => f (mulModPrimePow p c r x))) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        primeKirchhoffOp_odd_c_conjugacy hp hr hc]
      exact primeKirchhoffOp_congr_mod hp.pos
        (fun x _ _ => primeKirchhoffOp_iterate_odd_c_conjugacy hp hr hc n f x) y

end CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase

-- APAF Bioinformatics | GeneralPrimeKirchhoffOperatorBase.lean | Approved | 2026-12-23
