/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoPowOrderModThreePowLTEBase
import CollatzAnalytic.ModThreePowMartingaleTowerResolventBase

/-!
# Universal `3`-Adic Backward Kirchhoff Operator: Fibre Factorisation, Commutation & Odd-`c` Conjugacy

Defines the exact backward `3`-adic Kirchhoff operator `kirchhoffOp c r` on reduced residue classes
`(ℤ / 3^r ℤ)^×` for all `r ≥ 1` and all `c : ℤ` with `3 ∤ c`, matching `disjoint_kirchhoff_symbolic_ops.py`:

1. **`kirchhoffOp_mod_eq`, `kirchhoffOp_zero_of_dvd_three`, `kirchhoffOp_smul`, `kirchhoffOp_congr_mod`:**
   Basic periodicity, vanishing on `3 ℤ`, homogeneity, and congruence on reduced classes.
2. **`kirchhoffOp_eq_of_fibreAvg` (`∀ r ≥ 2`, `∀ c : ℤ`):**
   Top-trit fibre factorisation showing `(K_r^{(c)} f)(y) = (K_r^{(c)} (F_r f))(y)`.
3. **`fibreAvg_kirchhoffOp_eq` (`∀ r ≥ 2`, `∀ c : ℤ`):**
   Exact projection commutation `F_r (K_r^{(c)} f) = K_{r-1}^{(c)} (F_r f)` via period-`3`
   geometric-sum collapse modulo `2 * 3^(r - 1)`.
4. **`kirchhoffOp_odd_c_conjugacy` (`∀ r ≥ 1`, `∀ c : ℤ`, `c % 3 ≠ 0`):**
   Multiplication by `c (mod 3^r)` conjugates `K_r^{(+1)}` to `K_r^{(c)}`, proving exact spectral
   blindness across all `3 ∤ c` maps (`3x+1`, `3x-1`, `3x+5`, `3x+13`).
-/

namespace CollatzAnalytic.KirchhoffOperatorNilpotencyBase

open scoped BigOperators
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase

/-! ## 1. Core Definitions & Elementary Properties -/

/-- Canonical representative of `n : ℤ` in `{0, 1, ..., 3^r - 1}`. -/
def intModThreePow (r : ℕ) (n : ℤ) : ℕ :=
  (n % ((3 : ℤ) ^ r)).toNat

/-- Multiplication by `c : ℤ` modulo `3^r` on `ℕ`. -/
def mulModThreePow (c : ℤ) (r y : ℕ) : ℕ :=
  intModThreePow r (c * (y : ℤ))

/-- Exact backward `3`-adic Kirchhoff operator `K_r^{(c)}` on `(ℤ / 3^r ℤ)^×`. -/
noncomputable def kirchhoffOp (c : ℤ) (r : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  let Q : ℤ := (3 : ℤ) ^ r
  let P : ℕ := 2 * 3 ^ r
  let ym : ℤ := ((y % 3 ^ r : ℕ) : ℤ)
  (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
    ∑ a ∈ Finset.Icc 1 P,
      let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
      if num % 3 = 0 ∧ (intModThreePow r (num / 3)) % 3 ≠ 0 then
        ((3 : ℝ) * (2 : ℝ) ^ (P - a) / ((2 : ℝ) ^ P - 1)) * f (intModThreePow r (num / 3))
      else 0

/-- Top-trit fibre average projection `F_r f` from `mod 3^r` down to `mod 3^(r - 1)`. -/
noncomputable def fibreAvg (r : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  (1 / 3 : ℝ) * (f (x % 3 ^ (r - 1)) + f (x % 3 ^ (r - 1) + 3 ^ (r - 1)) +
    f (x % 3 ^ (r - 1) + 2 * 3 ^ (r - 1)))

lemma intModThreePow_lt (r : ℕ) (n : ℤ) : intModThreePow r n < 3 ^ r := by
  have hQ : (0 : ℤ) < (3 : ℤ) ^ r := by positivity
  have hnn : 0 ≤ n % ((3 : ℤ) ^ r) := Int.emod_nonneg n hQ.ne'
  have hlt : n % ((3 : ℤ) ^ r) < (3 : ℤ) ^ r := Int.emod_lt_of_pos n hQ
  unfold intModThreePow
  exact_mod_cast (show ((n % ((3 : ℤ) ^ r)).toNat : ℤ) < (3 : ℤ) ^ r by omega)

lemma intModThreePow_coe (r : ℕ) (n : ℤ) :
    (intModThreePow r n : ℤ) = n % ((3 : ℤ) ^ r) := by
  have hQ : (0 : ℤ) < (3 : ℤ) ^ r := by positivity
  unfold intModThreePow
  exact Int.toNat_of_nonneg (Int.emod_nonneg n hQ.ne')

lemma intModThreePow_mod_eq {r s : ℕ} (hsr : s ≤ r) (n : ℤ) :
    intModThreePow r n % 3 ^ s = intModThreePow s n := by
  have hdvd : ((3 : ℤ) ^ s) ∣ ((3 : ℤ) ^ r) := pow_dvd_pow 3 hsr
  have hZ : ((intModThreePow r n % 3 ^ s : ℕ) : ℤ) = (intModThreePow s n : ℤ) := by
    rw [Int.natCast_emod, intModThreePow_coe, intModThreePow_coe]
    push_cast
    exact Int.emod_emod_of_dvd n hdvd
  exact_mod_cast hZ

lemma intModThreePow_mod_three {r : ℕ} (hr : 1 ≤ r) (n : ℤ) :
    ((intModThreePow r n) % 3 : ℕ) = (n % 3).toNat := by
  have hdvd : (3 : ℤ) ∣ (3 : ℤ) ^ r := dvd_pow_self 3 (by omega)
  have hZ : ((intModThreePow r n % 3 : ℕ) : ℤ) = n % 3 := by
    rw [Int.natCast_emod, intModThreePow_coe]
    exact Int.emod_emod_of_dvd n hdvd
  omega

lemma intModThreePow_add_mul (r : ℕ) (n k : ℤ) :
    intModThreePow r (n + k * (3 : ℤ) ^ r) = intModThreePow r n := by
  unfold intModThreePow
  rw [Int.add_mul_emod_self_right]

lemma intModThreePow_eq_iff {r : ℕ} {a b : ℤ} :
    intModThreePow r a = intModThreePow r b ↔ a % (3 : ℤ) ^ r = b % (3 : ℤ) ^ r := by
  constructor
  · intro h
    have := congrArg (fun x : ℕ => (x : ℤ)) h
    simpa [intModThreePow_coe] using this
  · intro h; unfold intModThreePow; rw [h]

lemma mulModThreePow_mem_coprimeClasses {c : ℤ} {r y : ℕ} (hr : 1 ≤ r)
    (hc : c % 3 ≠ 0) (hy : y % 3 ≠ 0) :
    mulModThreePow c r y ∈ coprimeClasses r := by
  rw [mem_coprimeClasses_iff]
  refine ⟨intModThreePow_lt r _, ?_⟩
  unfold mulModThreePow
  rw [intModThreePow_mod_three hr]
  have hcm : c % 3 = 1 ∨ c % 3 = 2 := by omega
  have hym : (y : ℤ) % 3 = 1 ∨ (y : ℤ) % 3 = 2 := by omega
  have hmul : (c * (y : ℤ)) % 3 = (c % 3 * ((y : ℤ) % 3)) % 3 := Int.mul_emod _ _ _
  rcases hcm with h1 | h1 <;> rcases hym with h2 | h2 <;> simp [hmul, h1, h2]

lemma kirchhoffOp_mod_eq (c : ℤ) (r : ℕ) (f : ℕ → ℝ) (y : ℕ) :
    kirchhoffOp c r f (y % 3 ^ r) = kirchhoffOp c r f y := by
  simp only [kirchhoffOp, Nat.mod_mod]

lemma kirchhoffOp_zero_of_dvd_three {c : ℤ} {r y : ℕ} (hr : 1 ≤ r)
    (hc : c % 3 ≠ 0) (hy : y % 3 = 0) (f : ℕ → ℝ) :
    kirchhoffOp c r f y = 0 := by
  unfold kirchhoffOp
  dsimp only
  have h3Q : (3 : ℤ) ∣ (3 : ℤ) ^ r := dvd_pow_self 3 (by omega)
  have hym3 : ((y % 3 ^ r : ℕ) : ℤ) % 3 = 0 := by
    have : (y % 3 ^ r) % 3 = 0 := by rw [mod_three_of_mod_three_pow y r hr, hy]
    exact_mod_cast this
  have hzero : ∀ j ∈ Finset.range 3, ∀ a ∈ Finset.Icc 1 (2 * 3 ^ r),
      (if ((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) % 3 = 0 ∧
          intModThreePow r (((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3) % 3 ≠ 0
       then (3 * (2 : ℝ) ^ (2 * 3 ^ r - a) / ((2 : ℝ) ^ (2 * 3 ^ r) - 1)) *
            f (intModThreePow r (((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3))
       else 0) = 0 := by
    intro j _ a _
    have hnd : ((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) % 3 ≠ 0 := by
      have hterm : (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) % 3 = 0 := by
        rw [Int.add_emod, hym3, Int.mul_emod, Int.emod_eq_zero_of_dvd h3Q]; omega
      rw [Int.sub_emod, Int.mul_emod, hterm]; omega
    simp only [hnd, false_and, ↓reduceIte]
  rw [Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero (hzero j hj), mul_zero]

lemma kirchhoffOp_smul (c : ℤ) (r : ℕ) (α : ℝ) (f : ℕ → ℝ) (y : ℕ) :
    kirchhoffOp c r (fun x => α * f x) y = α * kirchhoffOp c r f y := by
  unfold kirchhoffOp
  dsimp only
  have hterm : ∀ j a : ℕ,
      (if ((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) % 3 = 0 ∧
          intModThreePow r (((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3) % 3 ≠ 0
       then ((3 : ℝ) * (2 : ℝ) ^ (2 * 3 ^ r - a) / ((2 : ℝ) ^ (2 * 3 ^ r) - 1)) *
            (α * f (intModThreePow r (((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3)))
       else 0) =
      α * (if ((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) % 3 = 0 ∧
          intModThreePow r (((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3) % 3 ≠ 0
       then ((3 : ℝ) * (2 : ℝ) ^ (2 * 3 ^ r - a) / ((2 : ℝ) ^ (2 * 3 ^ r) - 1)) *
            f (intModThreePow r (((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3))
       else 0) := fun j a => by split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

lemma kirchhoffOp_congr_mod {c : ℤ} {r : ℕ} {f g : ℕ → ℝ}
    (hfg : ∀ x < 3 ^ r, x % 3 ≠ 0 → f x = g x) (y : ℕ) :
    kirchhoffOp c r f y = kirchhoffOp c r g y := by
  unfold kirchhoffOp
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs with h
  · rw [hfg _ (intModThreePow_lt r _) h.2]
  · rfl

lemma fibreAvg_mod_eq (r : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    fibreAvg r f (x % 3 ^ (r - 1)) = fibreAvg r f x := by
  simp only [fibreAvg, Nat.mod_mod]

lemma fibreAvg_smul (r : ℕ) (α : ℝ) (f : ℕ → ℝ) (x : ℕ) :
    fibreAvg r (fun z => α * f z) x = α * fibreAvg r f x := by
  unfold fibreAvg; ring

lemma fibreAvg_idem (r : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    fibreAvg r (fibreAvg r f) x = fibreAvg r f x := by
  unfold fibreAvg
  have h1 : (x % 3 ^ (r - 1) + 3 ^ (r - 1)) % 3 ^ (r - 1) = x % 3 ^ (r - 1) := by
    rw [Nat.add_mod_right, Nat.mod_mod]
  have h2 : (x % 3 ^ (r - 1) + 2 * 3 ^ (r - 1)) % 3 ^ (r - 1) = x % 3 ^ (r - 1) := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  rw [Nat.mod_mod, h1, h2]
  ring

/-! ## 2. Top-Trit Fibre Factorisation (`kirchhoffOp_eq_of_fibreAvg`) -/

private lemma two_pow_mod_three_eq_one_or_two (a : ℕ) :
    ((2 : ℤ) ^ a) % 3 = 1 ∨ ((2 : ℤ) ^ a) % 3 = 2 := by
  induction a with
  | zero => left; decide
  | succ n ih =>
      rw [pow_succ, Int.mul_emod]
      rcases ih with h | h <;> simp [h]

private lemma sum_top_trit_shift {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (x₀ : ℤ) (a : ℕ) :
    (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
      f (intModThreePow r (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1))) =
    fibreAvg r f (intModThreePow r x₀) := by
  let Q' : ℕ := 3 ^ (r - 1)
  have hQ'_pos : 0 < Q' := pow_pos (by decide) (r - 1)
  have hQ_eq : 3 ^ r = 3 * Q' := by
    dsimp [Q']; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hQ_Z : (3 : ℤ) ^ r = 3 * (Q' : ℤ) := by exact_mod_cast hQ_eq
  let x' : ℕ := intModThreePow (r - 1) x₀
  have hx'_mod : intModThreePow r x₀ % Q' = x' := intModThreePow_mod_eq (by omega) x₀
  have hx'_lt : x' < Q' := intModThreePow_lt (r - 1) x₀
  let q₀ : ℤ := (x₀ / (Q' : ℤ)) % 3
  have hx0_decomp : x₀ % (3 : ℤ) ^ r = (x' : ℤ) + (x₀ / (Q' : ℤ) % 3) * (Q' : ℤ) := by
    have hx'Z : (x' : ℤ) = x₀ % (Q' : ℤ) := intModThreePow_coe (r - 1) x₀
    have hdiv1 := Int.mul_ediv_add_emod x₀ (Q' : ℤ)
    have hdiv2 := Int.mul_ediv_add_emod (x₀ / (Q' : ℤ)) 3
    have hdecomp : x₀ = (x' : ℤ) + (x₀ / (Q' : ℤ) % 3) * (Q' : ℤ) +
        ((x₀ / (Q' : ℤ)) / 3) * (3 : ℤ) ^ r := by
      rw [hQ_Z]
      have : (Q' : ℤ) * (x₀ / (Q' : ℤ)) + (x' : ℤ) = x₀ := by rw [hx'Z]; linarith only [hdiv1]
      nlinarith only [this, hdiv2]
    calc x₀ % (3 : ℤ) ^ r
        = ((x' : ℤ) + (x₀ / (Q' : ℤ) % 3) * (Q' : ℤ) +
            ((x₀ / (Q' : ℤ)) / 3) * (3 : ℤ) ^ r) % (3 : ℤ) ^ r := by conv_lhs => rw [hdecomp]
      _ = ((x' : ℤ) + (x₀ / (Q' : ℤ) % 3) * (Q' : ℤ)) % (3 : ℤ) ^ r := Int.add_mul_emod_self_right _ _ _
      _ = (x' : ℤ) + (x₀ / (Q' : ℤ) % 3) * (Q' : ℤ) := by
          have hnn : 0 ≤ (x' : ℤ) + (x₀ / (Q' : ℤ) % 3) * (Q' : ℤ) := by
            have : 0 ≤ x₀ / (Q' : ℤ) % 3 := Int.emod_nonneg _ (by decide)
            nlinarith
          have hlt : (x' : ℤ) + (x₀ / (Q' : ℤ) % 3) * (Q' : ℤ) < (3 : ℤ) ^ r := by
            have : x₀ / (Q' : ℤ) % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
            rw [hQ_Z]; nlinarith
          exact Int.emod_eq_of_lt hnn hlt
  have hshift : ∀ j : ℕ,
      intModThreePow r (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1)) =
        x' + (((q₀ + (j : ℤ) * ((2 : ℤ) ^ a % 3)) % 3).toNat) * Q' := by
    intro j
    have hQZ : (3 : ℤ) ^ (r - 1) = (Q' : ℤ) := by dsimp [Q']
    have h1 : (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (Q' : ℤ)) % (3 : ℤ) ^ r =
        ((x' : ℤ) + (q₀ + (j : ℤ) * ((2 : ℤ) ^ a % 3)) * (Q' : ℤ)) % (3 : ℤ) ^ r := by
      have h2a := Int.mul_ediv_add_emod ((2 : ℤ) ^ a) 3
      have hdiff : ((j : ℤ) * (2 : ℤ) ^ a * (Q' : ℤ)) =
          (j : ℤ) * ((2 : ℤ) ^ a % 3) * (Q' : ℤ) + ((j : ℤ) * ((2 : ℤ) ^ a / 3)) * (3 : ℤ) ^ r := by
        rw [hQ_Z]
        calc (j : ℤ) * (2 : ℤ) ^ a * (Q' : ℤ)
            = (j : ℤ) * (3 * ((2 : ℤ) ^ a / 3) + (2 : ℤ) ^ a % 3) * (Q' : ℤ) := by rw [h2a]
          _ = (j : ℤ) * ((2 : ℤ) ^ a % 3) * (Q' : ℤ) + ((j : ℤ) * ((2 : ℤ) ^ a / 3)) * (3 * (Q' : ℤ)) := by ring
      calc (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (Q' : ℤ)) % (3 : ℤ) ^ r
          = (x₀ % (3 : ℤ) ^ r + ((j : ℤ) * (2 : ℤ) ^ a * (Q' : ℤ)) % (3 : ℤ) ^ r) % (3 : ℤ) ^ r :=
            Int.add_emod _ _ _
        _ = (((x' : ℤ) + q₀ * (Q' : ℤ)) +
              ((j : ℤ) * ((2 : ℤ) ^ a % 3) * (Q' : ℤ) + ((j : ℤ) * ((2 : ℤ) ^ a / 3)) * (3 : ℤ) ^ r) % (3 : ℤ) ^ r) % (3 : ℤ) ^ r := by
            rw [hx0_decomp, hdiff]
        _ = (((x' : ℤ) + q₀ * (Q' : ℤ)) + ((j : ℤ) * ((2 : ℤ) ^ a % 3) * (Q' : ℤ)) % (3 : ℤ) ^ r) % (3 : ℤ) ^ r := by
            rw [Int.add_mul_emod_self_right]
        _ = (((x' : ℤ) + q₀ * (Q' : ℤ)) % (3 : ℤ) ^ r + ((j : ℤ) * ((2 : ℤ) ^ a % 3) * (Q' : ℤ)) % (3 : ℤ) ^ r) % (3 : ℤ) ^ r := by
            rw [Int.add_emod ((x' : ℤ) + q₀ * (Q' : ℤ)), Int.emod_emod, ← Int.add_emod,
              Int.add_emod ((x' : ℤ) + q₀ * (Q' : ℤ))]
        _ = (((x' : ℤ) + q₀ * (Q' : ℤ)) + (j : ℤ) * ((2 : ℤ) ^ a % 3) * (Q' : ℤ)) % (3 : ℤ) ^ r :=
            (Int.add_emod _ _ _).symm
        _ = ((x' : ℤ) + (q₀ + (j : ℤ) * ((2 : ℤ) ^ a % 3)) * (Q' : ℤ)) % (3 : ℤ) ^ r := by ring_nf
    have h2 : ((x' : ℤ) + (q₀ + (j : ℤ) * ((2 : ℤ) ^ a % 3)) * (Q' : ℤ)) % (3 : ℤ) ^ r =
        (x' : ℤ) + ((q₀ + (j : ℤ) * ((2 : ℤ) ^ a % 3)) % 3) * (Q' : ℤ) := by
      set s := q₀ + (j : ℤ) * ((2 : ℤ) ^ a % 3)
      have hs := Int.mul_ediv_add_emod s 3
      have hsplit : (x' : ℤ) + s * (Q' : ℤ) =
          (x' : ℤ) + (s % 3) * (Q' : ℤ) + (s / 3) * (3 : ℤ) ^ r := by
        rw [hQ_Z]; nlinarith only [hs]
      rw [hsplit, Int.add_mul_emod_self_right]
      have hnn : 0 ≤ (x' : ℤ) + (s % 3) * (Q' : ℤ) := by
        have := Int.emod_nonneg s (by decide : (3 : ℤ) ≠ 0); nlinarith
      have hlt : (x' : ℤ) + (s % 3) * (Q' : ℤ) < (3 : ℤ) ^ r := by
        have := Int.emod_lt_of_pos s (by decide : (0 : ℤ) < 3); rw [hQ_Z]; nlinarith
      exact Int.emod_eq_of_lt hnn hlt
    have hZ : (intModThreePow r (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1)) : ℤ) =
        ((x' + (((q₀ + (j : ℤ) * ((2 : ℤ) ^ a % 3)) % 3).toNat) * Q' : ℕ) : ℤ) := by
      rw [intModThreePow_coe, hQZ, h1, h2]
      push_cast
      have htn := Int.toNat_of_nonneg (Int.emod_nonneg (q₀ + (j : ℤ) * ((2 : ℤ) ^ a % 3)) (by decide : (3 : ℤ) ≠ 0))
      rw [htn]
    exact_mod_cast hZ
  have hr3 : (Finset.range 3 : Finset ℕ) = {0, 1, 2} := by decide
  rw [hr3, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  rw [hshift 0, hshift 1, hshift 2]
  unfold fibreAvg
  change (1 / 3 : ℝ) * _ = (1 / 3 : ℝ) * (f (intModThreePow r x₀ % Q') +
    f (intModThreePow r x₀ % Q' + Q') + f (intModThreePow r x₀ % Q' + 2 * Q'))
  rw [hx'_mod]
  have hq0_cases : q₀ = 0 ∨ q₀ = 1 ∨ q₀ = 2 := by
    dsimp [q₀]; have := Int.emod_nonneg (x₀ / (Q' : ℤ)) (by decide : (3 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (x₀ / (Q' : ℤ)) (by decide : (0 : ℤ) < 3); omega
  rcases two_pow_mod_three_eq_one_or_two a with h2a | h2a <;>
    rcases hq0_cases with hq | hq | hq <;>
    simp [h2a, hq] <;> ring

private lemma kirchhoffOp_eq_sum_fibreAvg {c : ℤ} {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    kirchhoffOp c r f y =
      ∑ a ∈ Finset.Icc 1 (2 * 3 ^ r),
        let num₀ : ℤ := (2 : ℤ) ^ a * ((y % 3 ^ r : ℕ) : ℤ) - c
        if num₀ % 3 = 0 ∧ (intModThreePow r (num₀ / 3)) % 3 ≠ 0 then
          ((3 : ℝ) * (2 : ℝ) ^ (2 * 3 ^ r - a) / ((2 : ℝ) ^ (2 * 3 ^ r) - 1)) *
            fibreAvg r f (intModThreePow r (num₀ / 3))
        else 0 := by
  unfold kirchhoffOp
  dsimp only
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  set ym : ℤ := ((y % 3 ^ r : ℕ) : ℤ)
  set num₀ : ℤ := (2 : ℤ) ^ a * ym - c
  have hQ_eq : (3 : ℤ) ^ r = 3 * (3 : ℤ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hnum_eq : ∀ j : ℕ, (2 : ℤ) ^ a * (ym + (j : ℤ) * (3 : ℤ) ^ r) - c =
      num₀ + 3 * ((j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1)) := fun j => by
    dsimp [num₀]; rw [hQ_eq]; ring
  have hdiv_eq : ∀ j : ℕ, ((2 : ℤ) ^ a * (ym + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3 =
      num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1) := fun j => by
    rw [hnum_eq j, Int.add_mul_ediv_left _ _ (by decide : (3 : ℤ) ≠ 0)]
  have hmod3_eq : ∀ j : ℕ, ((2 : ℤ) ^ a * (ym + (j : ℤ) * (3 : ℤ) ^ r) - c) % 3 = num₀ % 3 := fun j => by
    rw [hnum_eq j, Int.add_mul_emod_self_left]
  have h3_dvd_Q' : (3 : ℤ) ∣ (3 : ℤ) ^ (r - 1) := dvd_pow_self 3 (by omega)
  have hx3_eq : ∀ j : ℕ,
      intModThreePow r (((2 : ℤ) ^ a * (ym + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3) % 3 =
        intModThreePow r (num₀ / 3) % 3 := fun j => by
    rw [hdiv_eq j]
    have h1 := intModThreePow_mod_three (by omega : 1 ≤ r) (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1))
    have h2 := intModThreePow_mod_three (by omega : 1 ≤ r) (num₀ / 3)
    rw [h1, h2]
    congr 1
    rw [Int.add_emod, Int.mul_emod, Int.emod_eq_zero_of_dvd h3_dvd_Q']; omega
  by_cases hcond : num₀ % 3 = 0 ∧ intModThreePow r (num₀ / 3) % 3 ≠ 0
  · simp_rw [hmod3_eq, hx3_eq, hdiv_eq]
    rw [ite_eq_left hcond]
    have hcongr : ∑ j ∈ Finset.range 3,
        (if num₀ % 3 = 0 ∧ intModThreePow r (num₀ / 3) % 3 ≠ 0 then
          (3 * (2 : ℝ) ^ (2 * 3 ^ r - a) / ((2 : ℝ) ^ (2 * 3 ^ r) - 1)) *
            f (intModThreePow r (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1)))
         else 0) =
        (3 * (2 : ℝ) ^ (2 * 3 ^ r - a) / ((2 : ℝ) ^ (2 * 3 ^ r) - 1)) *
          ∑ j ∈ Finset.range 3,
            f (intModThreePow r (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ite_eq_left hcond
    rw [hcongr]
    have hswap : (1 / 3 : ℝ) * ((3 * (2 : ℝ) ^ (2 * 3 ^ r - a) / ((2 : ℝ) ^ (2 * 3 ^ r) - 1)) *
        ∑ j ∈ Finset.range 3, f (intModThreePow r (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1)))) =
        (3 * (2 : ℝ) ^ (2 * 3 ^ r - a) / ((2 : ℝ) ^ (2 * 3 ^ r) - 1)) *
        ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
          f (intModThreePow r (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1)))) := by ring
    rw [hswap, sum_top_trit_shift hr f (num₀ / 3) a]
  · simp_rw [hmod3_eq, hx3_eq]
    rw [ite_eq_right hcond, Finset.sum_eq_zero (fun j _ => ite_eq_right hcond), mul_zero]

/-- **Theorem 1 (Top-Trit Fibre Factorisation, `∀ r ≥ 2, ∀ c : ℤ`):**
`(K_r^{(c)} f)(y) = (K_r^{(c)} (F_r f))(y)`. -/
theorem kirchhoffOp_eq_of_fibreAvg {c : ℤ} {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    kirchhoffOp c r f y = kirchhoffOp c r (fibreAvg r f) y := by
  rw [kirchhoffOp_eq_sum_fibreAvg hr f y, kirchhoffOp_eq_sum_fibreAvg hr (fibreAvg r f) y]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [fibreAvg_idem]

/-! ## 3. Exact Projection Commutation (`fibreAvg_kirchhoffOp_eq`) -/

private lemma geom_period_three_collapse {P' b : ℕ} (hP'_pos : 1 ≤ P') (hb1 : 1 ≤ b) (hbP : b ≤ P') :
    ∑ q ∈ Finset.range 3,
      ((3 : ℝ) * (2 : ℝ) ^ (3 * P' - (b + q * P')) / ((2 : ℝ) ^ (3 * P') - 1)) =
    (3 : ℝ) * (2 : ℝ) ^ (P' - b) / ((2 : ℝ) ^ P' - 1) := by
  have hr3 : (Finset.range 3 : Finset ℕ) = {0, 1, 2} := by decide
  rw [hr3, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  have h2P : (1 : ℝ) < (2 : ℝ) ^ P' := by
    have : (2 : ℕ) ≤ 2 ^ P' := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hP'_pos)
    exact_mod_cast (by omega : 1 < 2 ^ P')
  have hden1 : (2 : ℝ) ^ P' - 1 ≠ 0 := by linarith
  have hden3 : (2 : ℝ) ^ (3 * P') - 1 ≠ 0 := by
    have : (2 : ℝ) ^ (3 * P') = ((2 : ℝ) ^ P') ^ 3 := by rw [← pow_mul, mul_comm]
    rw [this]; nlinarith [sq_nonneg ((2 : ℝ) ^ P')]
  have he0 : (2 : ℝ) ^ (3 * P' - (b + 0 * P')) = (2 : ℝ) ^ (P' - b) * ((2 : ℝ) ^ P') ^ 2 := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have he1 : (2 : ℝ) ^ (3 * P' - (b + 1 * P')) = (2 : ℝ) ^ (P' - b) * (2 : ℝ) ^ P' := by
    rw [← pow_add]; congr 1; omega
  have he2 : (2 : ℝ) ^ (3 * P' - (b + 2 * P')) = (2 : ℝ) ^ (P' - b) := by
    congr 1; omega
  have h3p : (2 : ℝ) ^ (3 * P') = ((2 : ℝ) ^ P') ^ 3 := by rw [← pow_mul, mul_comm]
  rw [he0, he1, he2, h3p]
  have hden3' : ((2 : ℝ) ^ P') ^ 3 - 1 ≠ 0 := by rwa [← h3p]
  field_simp [hden1, hden3']
  ring

private lemma kirchhoffOp_collapsed_to_prev {c : ℤ} {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    kirchhoffOp c r f y =
      ∑ b ∈ Finset.Icc 1 (2 * 3 ^ (r - 1)),
        let num₀ : ℤ := (2 : ℤ) ^ b * ((y % 3 ^ r : ℕ) : ℤ) - c
        if num₀ % 3 = 0 ∧ (intModThreePow (r - 1) (num₀ / 3)) % 3 ≠ 0 then
          ((3 : ℝ) * (2 : ℝ) ^ (2 * 3 ^ (r - 1) - b) / ((2 : ℝ) ^ (2 * 3 ^ (r - 1)) - 1)) *
            fibreAvg r f (intModThreePow (r - 1) (num₀ / 3))
        else 0 := by
  rw [kirchhoffOp_eq_sum_fibreAvg hr f y]
  let P' : ℕ := 2 * 3 ^ (r - 1)
  have hP'_pos : 1 ≤ P' := Nat.mul_pos (by decide) (pow_pos (by decide) (r - 1))
  have hP_eq : 2 * 3 ^ r = 3 * P' := by
    dsimp [P']; have hr_eq : r = (r - 1) + 1 := by omega
    calc 2 * 3 ^ r = 2 * 3 ^ ((r - 1) + 1) := by rw [← hr_eq]
      _ = 2 * (3 * 3 ^ (r - 1)) := by rw [pow_succ']
      _ = 3 * (2 * 3 ^ (r - 1)) := by ring
  have h2P'_mod : (2 : ℤ) ^ P' % (3 : ℤ) ^ r = 1 := by
    have hnat : 2 ^ P' % 3 ^ r = 1 := two_pow_period_mod_three_pow (by omega : 1 ≤ r)
    exact_mod_cast hnat
  have hsplit : ∑ a ∈ Finset.Icc 1 (2 * 3 ^ r),
        (let num₀ : ℤ := (2 : ℤ) ^ a * ((y % 3 ^ r : ℕ) : ℤ) - c
         if num₀ % 3 = 0 ∧ intModThreePow r (num₀ / 3) % 3 ≠ 0 then
           (3 * (2 : ℝ) ^ (2 * 3 ^ r - a) / ((2 : ℝ) ^ (2 * 3 ^ r) - 1)) *
             fibreAvg r f (intModThreePow r (num₀ / 3))
         else 0) =
      ∑ p ∈ Finset.Icc 1 P' ×ˢ Finset.range 3,
        (let a := p.1 + p.2 * P'
         let num₀ : ℤ := (2 : ℤ) ^ a * ((y % 3 ^ r : ℕ) : ℤ) - c
         if num₀ % 3 = 0 ∧ intModThreePow r (num₀ / 3) % 3 ≠ 0 then
           (3 * (2 : ℝ) ^ (3 * P' - a) / ((2 : ℝ) ^ (3 * P') - 1)) *
             fibreAvg r f (intModThreePow r (num₀ / 3))
         else 0) := by
    rw [hP_eq]
    symm
    refine Finset.sum_bij (fun p _ => p.1 + p.2 * P') ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨b, q⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hb, hq⟩
      rw [Finset.mem_Icc] at hb ⊢; rw [Finset.mem_range] at hq
      dsimp only
      exact ⟨by omega, by nlinarith⟩
    · rintro ⟨b₁, q₁⟩ hp₁ ⟨b₂, q₂⟩ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨hb₁, _⟩; rcases Finset.mem_product.mp hp₂ with ⟨hb₂, _⟩
      rw [Finset.mem_Icc] at hb₁ hb₂
      dsimp only at heq
      have hq : q₁ = q₂ := by nlinarith
      subst hq; exact Prod.ext (by omega) rfl
    · intro a ha
      rw [Finset.mem_Icc] at ha
      let b := (a - 1) % P' + 1
      let q := (a - 1) / P'
      have hdm : P' * q + (a - 1) % P' = a - 1 := Nat.div_add_mod (a - 1) P'
      have hq_lt : q < 3 := by
        by_contra hge
        have : 3 * P' ≤ P' * q := by nlinarith
        omega
      refine ⟨(b, q), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by
          have := Nat.mod_lt (a - 1) hP'_pos; omega⟩,
        Finset.mem_range.mpr hq_lt⟩, ?_⟩
      dsimp only [b, q] at hdm ⊢
      have hm : (a - 1) % P' + (a - 1) / P' * P' = a - 1 := by linarith only [hdm]
      omega
  rw [hsplit, Finset.sum_product]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb_m := Finset.mem_Icc.mp hb
  set ym : ℤ := ((y % 3 ^ r : ℕ) : ℤ)
  set num_b : ℤ := (2 : ℤ) ^ b * ym - c
  have hQ_eq : (3 : ℤ) ^ r = 3 * (3 : ℤ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hq_rel : ∀ q : ℕ, ∃ k : ℤ,
      (2 : ℤ) ^ (b + q * P') * ym - c = num_b + k * (3 : ℤ) ^ r := by
    intro q
    have hpow_q : ((2 : ℤ) ^ P') ^ q % (3 : ℤ) ^ r = 1 := by
      have hn : (2 ^ P') ^ q % 3 ^ r = 1 := by
        rw [Nat.pow_mod, two_pow_period_mod_three_pow (by omega : 1 ≤ r), one_pow]
        exact Nat.mod_eq_of_lt (by
          have : 3 ≤ 3 ^ r := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
          omega)
      exact_mod_cast hn
    have hdiv := Int.mul_ediv_add_emod (((2 : ℤ) ^ P') ^ q) ((3 : ℤ) ^ r)
    rw [hpow_q] at hdiv
    set tq : ℤ := ((2 : ℤ) ^ P') ^ q / (3 : ℤ) ^ r
    refine ⟨tq * (2 : ℤ) ^ b * ym, ?_⟩
    have h2 : (2 : ℤ) ^ (b + q * P') = (2 : ℤ) ^ b * ((2 : ℤ) ^ P') ^ q := by
      rw [pow_add, mul_comm q P', pow_mul]
    dsimp [num_b]
    rw [h2]
    have hq_eq : ((2 : ℤ) ^ P') ^ q = 1 + tq * (3 : ℤ) ^ r := by
      dsimp [tq]; linarith only [hdiv]
    rw [hq_eq]; ring
  have hcond_eq : ∀ q : ℕ,
      (((2 : ℤ) ^ (b + q * P') * ym - c) % 3 = 0 ∧
        intModThreePow r (((2 : ℤ) ^ (b + q * P') * ym - c) / 3) % 3 ≠ 0) ↔
      (num_b % 3 = 0 ∧ intModThreePow (r - 1) (num_b / 3) % 3 ≠ 0) := by
    intro q
    obtain ⟨k, hk⟩ := hq_rel q
    rw [hk, show num_b + k * (3 : ℤ) ^ r = num_b + 3 * (k * (3 : ℤ) ^ (r - 1)) by rw [hQ_eq]; ring,
      Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (by decide : (3 : ℤ) ≠ 0)]
    have h3_eq : intModThreePow r (num_b / 3 + k * (3 : ℤ) ^ (r - 1)) % 3 =
        intModThreePow (r - 1) (num_b / 3) % 3 := by
      have h1 := intModThreePow_mod_eq (by omega : r - 1 ≤ r) (num_b / 3 + k * (3 : ℤ) ^ (r - 1))
      have h2 := intModThreePow_add_mul (r - 1) (num_b / 3) k
      have hdvd : 3 ∣ 3 ^ (r - 1) := dvd_pow_self 3 (by omega)
      rw [← Nat.mod_mod_of_dvd _ hdvd, h1, h2]
    exact and_congr_right fun _ => by rw [h3_eq]
  have hf_eq : ∀ q : ℕ,
      fibreAvg r f (intModThreePow r (((2 : ℤ) ^ (b + q * P') * ym - c) / 3)) =
        fibreAvg r f (intModThreePow (r - 1) (num_b / 3)) := by
    intro q
    obtain ⟨k, hk⟩ := hq_rel q
    rw [hk, show num_b + k * (3 : ℤ) ^ r = num_b + 3 * (k * (3 : ℤ) ^ (r - 1)) by rw [hQ_eq]; ring,
      Int.add_mul_ediv_left _ _ (by decide : (3 : ℤ) ≠ 0), ← fibreAvg_mod_eq r f,
      intModThreePow_mod_eq (by omega : r - 1 ≤ r), intModThreePow_add_mul]
  by_cases hc_b : num_b % 3 = 0 ∧ intModThreePow (r - 1) (num_b / 3) % 3 ≠ 0
  · have hterm : ∀ q ∈ Finset.range 3,
        (if ((2 : ℤ) ^ (b + q * P') * ym - c) % 3 = 0 ∧
            intModThreePow r (((2 : ℤ) ^ (b + q * P') * ym - c) / 3) % 3 ≠ 0 then
          (3 * (2 : ℝ) ^ (3 * P' - (b + q * P')) / ((2 : ℝ) ^ (3 * P') - 1)) *
            fibreAvg r f (intModThreePow r (((2 : ℤ) ^ (b + q * P') * ym - c) / 3))
         else 0) =
        (3 * (2 : ℝ) ^ (3 * P' - (b + q * P')) / ((2 : ℝ) ^ (3 * P') - 1)) *
          fibreAvg r f (intModThreePow (r - 1) (num_b / 3)) := by
      intro q _
      have hcq := (hcond_eq q).mpr hc_b
      rw [ite_eq_left_iff.mpr (fun h => absurd hcq h), hf_eq q]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, geom_period_three_collapse hP'_pos hb_m.1 hb_m.2]
    exact (ite_eq_left_iff.mpr (fun h => absurd hc_b h)).symm
  · have hterm : ∀ q ∈ Finset.range 3,
        (if ((2 : ℤ) ^ (b + q * P') * ym - c) % 3 = 0 ∧
            intModThreePow r (((2 : ℤ) ^ (b + q * P') * ym - c) / 3) % 3 ≠ 0 then
          (3 * (2 : ℝ) ^ (3 * P' - (b + q * P')) / ((2 : ℝ) ^ (3 * P') - 1)) *
            fibreAvg r f (intModThreePow r (((2 : ℤ) ^ (b + q * P') * ym - c) / 3))
         else 0) = 0 := by
      intro q _
      have hncq : ¬ (((2 : ℤ) ^ (b + q * P') * ym - c) % 3 = 0 ∧
          intModThreePow r (((2 : ℤ) ^ (b + q * P') * ym - c) / 3) % 3 ≠ 0) :=
        fun h => hc_b ((hcond_eq q).mp h)
      exact ite_eq_right_iff.mpr (fun h => absurd h hncq)
    rw [Finset.sum_eq_zero hterm]
    exact (ite_eq_right_iff.mpr (fun h => absurd h hc_b)).symm

/-- **Theorem 2 (Exact Projection Commutation, `∀ r ≥ 2, ∀ c : ℤ`):**
`F_r (K_r^{(c)} f) = K_{r-1}^{(c)} (F_r f)`. -/
theorem fibreAvg_kirchhoffOp_eq {c : ℤ} {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    fibreAvg r (kirchhoffOp c r f) y = kirchhoffOp c (r - 1) (fibreAvg r f) y := by
  let Q' : ℕ := 3 ^ (r - 1)
  have hQ'_pos : 0 < Q' := pow_pos (by decide) (r - 1)
  have hQ_eq : 3 ^ r = 3 * Q' := by
    dsimp [Q']; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hlt : ∀ j : ℕ, j < 3 → y % Q' + j * Q' < 3 ^ r := fun j hj => by
    have := Nat.mod_lt y hQ'_pos; rw [hQ_eq]; nlinarith
  unfold fibreAvg
  change (1 / 3 : ℝ) * (kirchhoffOp c r f (y % Q') + kirchhoffOp c r f (y % Q' + Q') +
    kirchhoffOp c r f (y % Q' + 2 * Q')) = kirchhoffOp c (r - 1) (fibreAvg r f) y
  have hsum_eq : (1 / 3 : ℝ) * (kirchhoffOp c r f (y % Q') + kirchhoffOp c r f (y % Q' + Q') +
      kirchhoffOp c r f (y % Q' + 2 * Q')) =
      (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, kirchhoffOp c r f (y % Q' + j * Q') := by
    have hr3 : (Finset.range 3 : Finset ℕ) = {0, 1, 2} := by decide
    rw [hr3, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [zero_mul, add_zero, one_mul]; ring
  rw [hsum_eq]
  have hrhs : kirchhoffOp c (r - 1) (fibreAvg r f) y =
      (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
        ∑ b ∈ Finset.Icc 1 (2 * 3 ^ (r - 1)),
          let num₀ : ℤ := (2 : ℤ) ^ b * (((y % 3 ^ (r - 1) : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ (r - 1)) - c
          if num₀ % 3 = 0 ∧ (intModThreePow (r - 1) (num₀ / 3)) % 3 ≠ 0 then
            ((3 : ℝ) * (2 : ℝ) ^ (2 * 3 ^ (r - 1) - b) / ((2 : ℝ) ^ (2 * 3 ^ (r - 1)) - 1)) *
              fibreAvg r f (intModThreePow (r - 1) (num₀ / 3))
          else 0 := rfl
  rw [hrhs]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < 3 := Finset.mem_range.mp hj
  rw [kirchhoffOp_collapsed_to_prev hr f (y % Q' + j * Q'), Nat.mod_eq_of_lt (hlt j hj_lt)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [fibreAvg]
  rfl

/-! ## 4. Odd-`c` Automorphism Conjugacy (`kirchhoffOp_odd_c_conjugacy`) -/

private lemma range3_conj_bij {c : ℤ} (hc : c % 3 ≠ 0) (m : ℤ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range 3, g j =
      ∑ j' ∈ Finset.range 3, g (((c * (j' : ℤ) - m) % 3).toNat) := by
  have hr3 : (Finset.range 3 : Finset ℕ) = {0, 1, 2} := by decide
  rw [hr3]
  simp only [Finset.sum_insert (by simp : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by simp : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  have hcm : c % 3 = 1 ∨ c % 3 = 2 := by omega
  have hmm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hcm with h1 | h1 <;> rcases hmm with h2 | h2 | h2 <;>
    (have e0 : ((c * (0 : ℤ) - m) % 3) = (0 - m % 3) % 3 := by omega;
     have e1 : ((c * (1 : ℤ) - m) % 3) = (c % 3 - m % 3) % 3 := by omega;
     have e2 : ((c * (2 : ℤ) - m) % 3) = (2 * (c % 3) - m % 3) % 3 := by omega;
     simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, e0, e1, e2, h1, h2];
     norm_num)
  · ring
  · ring
  · ring
  · ring
  · ring

/-- **Theorem 4 (Odd-`c` Automorphism Conjugacy, `∀ r ≥ 1, ∀ c : ℤ, c % 3 ≠ 0`):**
Multiplication by `c (mod 3^r)` conjugates `K_r^{(+1)}` to `K_r^{(c)}`. -/
theorem kirchhoffOp_odd_c_conjugacy {c : ℤ} {r : ℕ} (hr : 1 ≤ r) (hc : c % 3 ≠ 0)
    (f : ℕ → ℝ) (y : ℕ) :
    kirchhoffOp c r f (mulModThreePow c r y) =
      kirchhoffOp 1 r (fun x => f (mulModThreePow c r x)) y := by
  let Q : ℤ := (3 : ℤ) ^ r
  have hQ_pos : 0 < Q := by positivity
  let ym : ℤ := ((y % 3 ^ r : ℕ) : ℤ)
  have hz_mod : (((mulModThreePow c r y) % 3 ^ r : ℕ) : ℤ) = (c * ym) % Q := by
    have hlt : mulModThreePow c r y < 3 ^ r := intModThreePow_lt r _
    rw [Nat.mod_eq_of_lt hlt]
    unfold mulModThreePow
    rw [intModThreePow_coe]
    have hdm := Nat.div_add_mod y (3 ^ r)
    have hy_Z : (y : ℤ) = ym + ((y / 3 ^ r : ℕ) : ℤ) * Q := by
      dsimp [ym, Q]; exact_mod_cast (by linarith : y = y % 3 ^ r + y / 3 ^ r * 3 ^ r)
    rw [hy_Z, show c * (ym + ((y / 3 ^ r : ℕ) : ℤ) * Q) = c * ym + (c * (y / 3 ^ r : ℕ)) * Q by ring,
      Int.add_mul_emod_self_right]
  let m : ℤ := (c * ym) / Q
  have hzm_eq : (c * ym) % Q = c * ym - m * Q := by
    have := Int.mul_ediv_add_emod (c * ym) Q; dsimp [m]; linarith
  unfold kirchhoffOp
  dsimp only
  congr 1
  rw [range3_conj_bij hc (-m)]
  refine Finset.sum_congr rfl fun j' _ => ?_
  let j : ℕ := ((c * (j' : ℤ) - (-m)) % 3).toNat
  let t : ℤ := (c * (j' : ℤ) + m) / 3
  have hj_eq : (j : ℤ) = c * (j' : ℤ) + m - 3 * t := by
    have hsub : c * (j' : ℤ) - (-m) = c * (j' : ℤ) + m := by ring
    have hnn := Int.emod_nonneg (c * (j' : ℤ) + m) (by decide : (3 : ℤ) ≠ 0)
    have hdiv := Int.mul_ediv_add_emod (c * (j' : ℤ) + m) 3
    dsimp [j, t]; rw [hsub, Int.toNat_of_nonneg hnn]; linarith
  refine Finset.sum_congr rfl fun a _ => ?_
  set num₁ : ℤ := (2 : ℤ) ^ a * (ym + (j' : ℤ) * Q) - 1
  set num_c : ℤ := (2 : ℤ) ^ a * (((mulModThreePow c r y : ℤ) % (3 : ℤ) ^ r) + (j : ℤ) * Q) - c
  have hz_mod' : (mulModThreePow c r y : ℤ) % (3 : ℤ) ^ r = c * ym - m * Q := by
    have h1 : (mulModThreePow c r y : ℤ) % (3 : ℤ) ^ r = ((mulModThreePow c r y % 3 ^ r : ℕ) : ℤ) := by
      rw [Int.natCast_emod]; push_cast; rfl
    rw [h1]; exact hz_mod.trans hzm_eq
  have hnum_id : num_c = c * num₁ - 3 * (t * (2 : ℤ) ^ a * Q) := by
    dsimp [num_c, num₁]; rw [hz_mod', hj_eq]; ring
  have hmod3_iff : num_c % 3 = 0 ↔ num₁ % 3 = 0 := by
    rw [hnum_id, Int.sub_emod, Int.mul_emod (3 : ℤ), show (3 : ℤ) % 3 = 0 by decide, zero_mul,
      Int.zero_emod, sub_zero, Int.emod_emod, Int.mul_emod]
    have hcm : c % 3 = 1 ∨ c % 3 = 2 := by omega
    have hm1 : num₁ % 3 = 0 ∨ num₁ % 3 = 1 ∨ num₁ % 3 = 2 := by omega
    rcases hcm with h1 | h1 <;> rcases hm1 with h2 | h2 | h2 <;> simp [h1, h2]
  have hxc_eq : num₁ % 3 = 0 →
      intModThreePow r (num_c / 3) = mulModThreePow c r (intModThreePow r (num₁ / 3)) := by
    intro h1
    have hdiv_ok : num_c / 3 = c * (num₁ / 3) - t * (2 : ℤ) ^ a * Q := by
      have hdm := Int.mul_ediv_add_emod num₁ 3
      rw [h1, add_zero] at hdm
      have hmul : num_c = 3 * (c * (num₁ / 3) - t * (2 : ℤ) ^ a * Q) := by
        rw [hnum_id]
        calc c * num₁ - 3 * (t * (2 : ℤ) ^ a * Q)
            = c * (3 * (num₁ / 3)) - 3 * (t * (2 : ℤ) ^ a * Q) := by rw [hdm]
          _ = 3 * (c * (num₁ / 3) - t * (2 : ℤ) ^ a * Q) := by ring
      rw [hmul, Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)]
    unfold mulModThreePow
    rw [intModThreePow_eq_iff, hdiv_ok,
      show c * (num₁ / 3) - t * (2 : ℤ) ^ a * Q = c * (num₁ / 3) + (-(t * (2 : ℤ) ^ a)) * Q by ring,
      Int.add_mul_emod_self_right, Int.mul_emod c (intModThreePow r (num₁ / 3) : ℤ),
      intModThreePow_coe, Int.emod_emod, ← Int.mul_emod]
  change (if num_c % 3 = 0 ∧ intModThreePow r (num_c / 3) % 3 ≠ 0 then
      (3 * (2 : ℝ) ^ (2 * 3 ^ r - a) / ((2 : ℝ) ^ (2 * 3 ^ r) - 1)) * f (intModThreePow r (num_c / 3))
    else 0) =
    (if num₁ % 3 = 0 ∧ intModThreePow r (num₁ / 3) % 3 ≠ 0 then
      (3 * (2 : ℝ) ^ (2 * 3 ^ r - a) / ((2 : ℝ) ^ (2 * 3 ^ r) - 1)) * f (mulModThreePow c r (intModThreePow r (num₁ / 3)))
    else 0)
  by_cases h1 : num₁ % 3 = 0
  · have hcc : num_c % 3 = 0 := hmod3_iff.mpr h1
    have hxc := hxc_eq h1
    have hx3_iff : intModThreePow r (num_c / 3) % 3 ≠ 0 ↔ intModThreePow r (num₁ / 3) % 3 ≠ 0 := by
      rw [hxc]; unfold mulModThreePow; rw [intModThreePow_mod_three hr]
      have h3 : (intModThreePow r (num₁ / 3) : ℤ) % 3 = ((intModThreePow r (num₁ / 3) % 3 : ℕ) : ℤ) :=
        (Int.natCast_emod _ _).symm
      rw [Int.mul_emod, h3]
      have hcm : c % 3 = 1 ∨ c % 3 = 2 := by omega
      have hxm : intModThreePow r (num₁ / 3) % 3 = 0 ∨ intModThreePow r (num₁ / 3) % 3 = 1 ∨
          intModThreePow r (num₁ / 3) % 3 = 2 := by omega
      rcases hcm with ha | ha <;> rcases hxm with hb | hb | hb <;> simp [ha, hb]
    by_cases hx1 : intModThreePow r (num₁ / 3) % 3 ≠ 0
    · rw [ite_eq_left ⟨hcc, hx3_iff.mpr hx1⟩, ite_eq_left ⟨h1, hx1⟩, hxc]
    · rw [ite_eq_right (fun h => hx1 (hx3_iff.mp h.2)), ite_eq_right (fun h => hx1 h.2)]
  · rw [ite_eq_right (fun h => h1 (hmod3_iff.mp h.1)), ite_eq_right (fun h => h1 h.1)]

/-- Iterated odd-`c` conjugacy `(K_r^{(c)})^[n] f (c y mod 3^r) = (K_r^{(+1)})^[n] (f ∘ (c * ·)) y`. -/
theorem kirchhoffOp_iterate_odd_c_conjugacy {c : ℤ} {r : ℕ} (hr : 1 ≤ r) (hc : c % 3 ≠ 0) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((kirchhoffOp c r)^[n] f) (mulModThreePow c r y) =
        ((kirchhoffOp 1 r)^[n] (fun x => f (mulModThreePow c r x))) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [kirchhoffOp_odd_c_conjugacy hr hc]
      refine kirchhoffOp_congr_mod (fun x _ _ => ?_) y
      exact kirchhoffOp_iterate_odd_c_conjugacy hr hc n f x

end CollatzAnalytic.KirchhoffOperatorNilpotencyBase

-- APAF Bioinformatics | KirchhoffOperatorNilpotencyBase.lean | Approved | 2026-12-23
