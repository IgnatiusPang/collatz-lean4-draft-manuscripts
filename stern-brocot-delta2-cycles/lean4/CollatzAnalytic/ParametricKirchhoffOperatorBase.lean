/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.KirchhoffOperatorNilpotencyBase
import CollatzAnalytic.KirchhoffOperatorNilpotencyCore

/-!
# Parametric `3`-Adic Backward Kirchhoff Operator `K_r^{(c)}(s)` (Base Theory)

Generalises `KirchhoffOperatorNilpotencyBase` from critical `s = 1` to all real exponents `s > 0`
and all `c : ℤ` with `3 ∤ c`:

1. **`kirchhoffStepWeight`, `kirchhoffOpParam`, `kirchhoffEigenval`, `kirchhoffWeightParam`:**
   Exact parametric operator with step weight `3^s * 2^(s * (P - a)) / (2^(s * P) - 1)`
   (`P = 2 * 3^r`), eigenvalue `λ_3(s) = 3^(s - 1) / (2^s - 1)`, and exact recovery of `#623`
   at `s = 1`.
2. **`kirchhoffOpParam_eq_of_fibreAvg` (`∀ r ≥ 2, ∀ s > 0, ∀ c : ℤ`):**
   Top-trit fibre factorisation `(K_r^{(c)}(s) f)(y) = (K_r^{(c)}(s) (F_r f))(y)`.
3. **`fibreAvg_kirchhoffOpParam_eq` (`∀ r ≥ 2, ∀ s > 0, ∀ c : ℤ`):**
   Exact projection commutation `F_r (K_r^{(c)}(s) f) = K_{r-1}^{(c)}(s) (F_r f)` via period-`3`
   geometric-sum collapse.
4. **`kirchhoffOpParam_odd_c_conjugacy` (`∀ r ≥ 1, ∀ s > 0, ∀ c : ℤ, c % 3 ≠ 0`):**
   Multiplication by `c (mod 3^r)` conjugates `K_r^{(+1)}(s)` to `K_r^{(c)}(s)`.
-/

namespace CollatzAnalytic.ParametricKirchhoffOperatorBase

open scoped BigOperators
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase
open CollatzAnalytic.KirchhoffOperatorNilpotencyBase

/-! ## 1. Core Definitions & Recovery of `#623` at `s = 1` -/

/-- Parametric backward step weight `3^s * 2^(s * (P - a)) / (2^(s * P) - 1)`. -/
noncomputable def kirchhoffStepWeight (s : ℝ) (P a : ℕ) : ℝ :=
  (3 : ℝ) ^ s * (2 : ℝ) ^ (s * ((P - a : ℕ) : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1)

/-- Parametric backward `3`-adic Kirchhoff operator `K_r^{(c)}(s)` on `(ℤ / 3^r ℤ)^×`. -/
noncomputable def kirchhoffOpParam (c : ℤ) (s : ℝ) (r : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  let Q : ℤ := (3 : ℤ) ^ r
  let P : ℕ := 2 * 3 ^ r
  let ym : ℤ := ((y % 3 ^ r : ℕ) : ℤ)
  (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
    ∑ a ∈ Finset.Icc 1 P,
      let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
      if num % 3 = 0 ∧ (intModThreePow r (num / 3)) % 3 ≠ 0 then
        kirchhoffStepWeight s P a * f (intModThreePow r (num / 3))
      else 0

/-- Exact unique non-zero eigenvalue `λ_3(s) = 3^(s - 1) / (2^s - 1)`. -/
noncomputable def kirchhoffEigenval (s : ℝ) : ℝ :=
  (3 : ℝ) ^ (s - 1) / ((2 : ℝ) ^ s - 1)

/-- Normalised stationary eigenweight `h_r^{(c, s)} = λ_3(s)^(-r) * (K_r^{(c)}(s))^[r] 1`. -/
noncomputable def kirchhoffWeightParam (c : ℤ) (s : ℝ) (r : ℕ) (y : ℕ) : ℝ :=
  (kirchhoffEigenval s)⁻¹ ^ r * ((kirchhoffOpParam c s r)^[r] (fun _ => 1) y)

lemma two_rpow_gt_one {x : ℝ} (hx : 0 < x) : (1 : ℝ) < (2 : ℝ) ^ x :=
  Real.one_lt_rpow (by norm_num) hx

lemma kirchhoffEigenval_pos {s : ℝ} (hs : 0 < s) : 0 < kirchhoffEigenval s := by
  unfold kirchhoffEigenval
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (sub_pos.mpr (two_rpow_gt_one hs))

lemma kirchhoffEigenval_at_one : kirchhoffEigenval 1 = 1 := by
  unfold kirchhoffEigenval; norm_num

lemma kirchhoffStepWeight_pos {s : ℝ} {P a : ℕ} (hs : 0 < s) (hP : 1 ≤ P) :
    0 < kirchhoffStepWeight s P a := by
  unfold kirchhoffStepWeight
  have hsP : 0 < s * (P : ℝ) := mul_pos hs (by exact_mod_cast (by omega : 0 < P))
  exact div_pos
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _))
    (sub_pos.mpr (two_rpow_gt_one hsP))

lemma kirchhoffStepWeight_at_one (P a : ℕ) :
    kirchhoffStepWeight 1 P a = (3 : ℝ) * (2 : ℝ) ^ (P - a) / ((2 : ℝ) ^ P - 1) := by
  unfold kirchhoffStepWeight
  simp only [Real.rpow_one, one_mul, Real.rpow_natCast]

lemma kirchhoffOpParam_at_one (c : ℤ) (r : ℕ) (f : ℕ → ℝ) (y : ℕ) :
    kirchhoffOpParam c 1 r f y = kirchhoffOp c r f y := by
  unfold kirchhoffOpParam kirchhoffOp
  simp_rw [kirchhoffStepWeight_at_one]

lemma kirchhoffOpParam_mod_eq (c : ℤ) (s : ℝ) (r : ℕ) (f : ℕ → ℝ) (y : ℕ) :
    kirchhoffOpParam c s r f (y % 3 ^ r) = kirchhoffOpParam c s r f y := by
  simp only [kirchhoffOpParam, Nat.mod_mod]

lemma kirchhoffOpParam_zero_of_dvd_three {c : ℤ} {s : ℝ} {r y : ℕ} (hr : 1 ≤ r)
    (hc : c % 3 ≠ 0) (hy : y % 3 = 0) (f : ℕ → ℝ) :
    kirchhoffOpParam c s r f y = 0 := by
  unfold kirchhoffOpParam
  dsimp only
  have h3Q : (3 : ℤ) ∣ (3 : ℤ) ^ r := dvd_pow_self 3 (by omega)
  have hym3 : ((y % 3 ^ r : ℕ) : ℤ) % 3 = 0 := by
    have : (y % 3 ^ r) % 3 = 0 := by rw [mod_three_of_mod_three_pow y r hr, hy]
    exact_mod_cast this
  have hzero : ∀ j ∈ Finset.range 3, ∀ a ∈ Finset.Icc 1 (2 * 3 ^ r),
      (if ((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) % 3 = 0 ∧
          intModThreePow r (((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3) % 3 ≠ 0
       then kirchhoffStepWeight s (2 * 3 ^ r) a *
            f (intModThreePow r (((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3))
       else 0) = 0 := by
    intro j _ a _
    have hnd : ((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) % 3 ≠ 0 := by
      have hterm : (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) % 3 = 0 := by
        rw [Int.add_emod, hym3, Int.mul_emod, Int.emod_eq_zero_of_dvd h3Q]; omega
      rw [Int.sub_emod, Int.mul_emod, hterm]; omega
    simp only [hnd, false_and, ↓reduceIte]
  rw [Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero (hzero j hj), mul_zero]

lemma kirchhoffOpParam_smul (c : ℤ) (s : ℝ) (r : ℕ) (α : ℝ) (f : ℕ → ℝ) (y : ℕ) :
    kirchhoffOpParam c s r (fun x => α * f x) y = α * kirchhoffOpParam c s r f y := by
  unfold kirchhoffOpParam
  dsimp only
  have hterm : ∀ j a : ℕ,
      (if ((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) % 3 = 0 ∧
          intModThreePow r (((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3) % 3 ≠ 0
       then kirchhoffStepWeight s (2 * 3 ^ r) a *
            (α * f (intModThreePow r (((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3)))
       else 0) =
      α * (if ((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) % 3 = 0 ∧
          intModThreePow r (((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3) % 3 ≠ 0
       then kirchhoffStepWeight s (2 * 3 ^ r) a *
            f (intModThreePow r (((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3))
       else 0) := fun j a => by split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

lemma kirchhoffOpParam_congr_mod {c : ℤ} {s : ℝ} {r : ℕ} {f g : ℕ → ℝ}
    (hfg : ∀ x < 3 ^ r, x % 3 ≠ 0 → f x = g x) (y : ℕ) :
    kirchhoffOpParam c s r f y = kirchhoffOpParam c s r g y := by
  unfold kirchhoffOpParam
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs with h
  · rw [hfg _ (intModThreePow_lt r _) h.2]
  · rfl

lemma kirchhoffOpParam_nonneg {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s)
    {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (y : ℕ) :
    0 ≤ kirchhoffOpParam c s r f y := by
  unfold kirchhoffOpParam
  dsimp only
  have hP : 1 ≤ 2 * 3 ^ r := Nat.mul_pos (by decide) (pow_pos (by decide) r)
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun a _ => ?_)
  split_ifs
  · exact mul_nonneg (kirchhoffStepWeight_pos hs hP).le (hf _)
  · exact le_rfl

lemma kirchhoffOpParam_iterate_smul (c : ℤ) (s : ℝ) (r : ℕ) (α : ℝ) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((kirchhoffOpParam c s r)^[n] (fun x => α * f x)) y =
        α * ((kirchhoffOpParam c s r)^[n] f) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hcongr := kirchhoffOpParam_congr_mod (c := c) (s := s) (r := r)
        (fun x _ _ => kirchhoffOpParam_iterate_smul c s r α n f x) y
      rw [hcongr, kirchhoffOpParam_smul]

/-! ## 2. Top-Trit Fibre Factorisation (`kirchhoffOpParam_eq_of_fibreAvg`) -/

private lemma two_pow_mod_three_eq_one_or_two (a : ℕ) :
    ((2 : ℤ) ^ a) % 3 = 1 ∨ ((2 : ℤ) ^ a) % 3 = 2 := by
  induction a with
  | zero => left; decide
  | succ n ih =>
      rw [pow_succ, Int.mul_emod]
      rcases ih with h | h <;> simp [h]

private lemma sum_top_trit_shift_param {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (x₀ : ℤ) (a : ℕ) :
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
  have hx0_decomp : x₀ % (3 : ℤ) ^ r = (x' : ℤ) + q₀ * (Q' : ℤ) := by
    have hx'Z : (x' : ℤ) = x₀ % (Q' : ℤ) := intModThreePow_coe (r - 1) x₀
    have hdiv1 := Int.mul_ediv_add_emod x₀ (Q' : ℤ)
    have hdiv2 := Int.mul_ediv_add_emod (x₀ / (Q' : ℤ)) 3
    have hdecomp : x₀ = (x' : ℤ) + q₀ * (Q' : ℤ) +
        ((x₀ / (Q' : ℤ)) / 3) * (3 : ℤ) ^ r := by
      rw [hQ_Z]; dsimp [q₀]
      have : (Q' : ℤ) * (x₀ / (Q' : ℤ)) + (x' : ℤ) = x₀ := by rw [hx'Z]; linarith only [hdiv1]
      nlinarith only [this, hdiv2]
    calc x₀ % (3 : ℤ) ^ r
        = ((x' : ℤ) + q₀ * (Q' : ℤ) + ((x₀ / (Q' : ℤ)) / 3) * (3 : ℤ) ^ r) % (3 : ℤ) ^ r := by
          conv_lhs => rw [hdecomp]
      _ = ((x' : ℤ) + q₀ * (Q' : ℤ)) % (3 : ℤ) ^ r := Int.add_mul_emod_self_right _ _ _
      _ = (x' : ℤ) + q₀ * (Q' : ℤ) := by
          have hnn : 0 ≤ (x' : ℤ) + q₀ * (Q' : ℤ) := by
            have : 0 ≤ q₀ := Int.emod_nonneg _ (by decide); nlinarith
          have hlt : (x' : ℤ) + q₀ * (Q' : ℤ) < (3 : ℤ) ^ r := by
            have : q₀ < 3 := Int.emod_lt_of_pos _ (by decide); rw [hQ_Z]; nlinarith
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
      set t := q₀ + (j : ℤ) * ((2 : ℤ) ^ a % 3)
      have ht := Int.mul_ediv_add_emod t 3
      have hsplit : (x' : ℤ) + t * (Q' : ℤ) =
          (x' : ℤ) + (t % 3) * (Q' : ℤ) + (t / 3) * (3 : ℤ) ^ r := by
        rw [hQ_Z]; nlinarith only [ht]
      rw [hsplit, Int.add_mul_emod_self_right]
      have hnn : 0 ≤ (x' : ℤ) + (t % 3) * (Q' : ℤ) := by
        have := Int.emod_nonneg t (by decide : (3 : ℤ) ≠ 0); nlinarith
      have hlt : (x' : ℤ) + (t % 3) * (Q' : ℤ) < (3 : ℤ) ^ r := by
        have := Int.emod_lt_of_pos t (by decide : (0 : ℤ) < 3); rw [hQ_Z]; nlinarith
      exact Int.emod_eq_of_lt hnn hlt
    have hZ : (intModThreePow r (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1)) : ℤ) =
        ((x' + (((q₀ + (j : ℤ) * ((2 : ℤ) ^ a % 3)) % 3).toNat) * Q' : ℕ) : ℤ) := by
      rw [intModThreePow_coe, hQZ, h1, h2]
      push_cast
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (3 : ℤ) ≠ 0))]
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

private lemma kirchhoffOpParam_eq_sum_fibreAvg {c : ℤ} {s : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (f : ℕ → ℝ) (y : ℕ) :
    kirchhoffOpParam c s r f y =
      ∑ a ∈ Finset.Icc 1 (2 * 3 ^ r),
        let num₀ : ℤ := (2 : ℤ) ^ a * ((y % 3 ^ r : ℕ) : ℤ) - c
        if num₀ % 3 = 0 ∧ (intModThreePow r (num₀ / 3)) % 3 ≠ 0 then
          kirchhoffStepWeight s (2 * 3 ^ r) a * fibreAvg r f (intModThreePow r (num₀ / 3))
        else 0 := by
  unfold kirchhoffOpParam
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
    rw [h1, h2]; congr 1
    rw [Int.add_emod, Int.mul_emod, Int.emod_eq_zero_of_dvd h3_dvd_Q']; omega
  by_cases hcond : num₀ % 3 = 0 ∧ intModThreePow r (num₀ / 3) % 3 ≠ 0
  · simp_rw [hmod3_eq, hx3_eq, hdiv_eq]
    rw [ite_eq_left hcond]
    have hcongr : ∑ j ∈ Finset.range 3,
        (if num₀ % 3 = 0 ∧ intModThreePow r (num₀ / 3) % 3 ≠ 0 then
          kirchhoffStepWeight s (2 * 3 ^ r) a *
            f (intModThreePow r (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1)))
         else 0) =
        kirchhoffStepWeight s (2 * 3 ^ r) a *
          ∑ j ∈ Finset.range 3,
            f (intModThreePow r (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ite_eq_left hcond
    rw [hcongr]
    have hswap : (1 / 3 : ℝ) * (kirchhoffStepWeight s (2 * 3 ^ r) a *
        ∑ j ∈ Finset.range 3, f (intModThreePow r (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1)))) =
        kirchhoffStepWeight s (2 * 3 ^ r) a *
        ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
          f (intModThreePow r (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1)))) := by ring
    rw [hswap, sum_top_trit_shift_param hr f (num₀ / 3) a]
  · simp_rw [hmod3_eq, hx3_eq]
    rw [ite_eq_right hcond, Finset.sum_eq_zero (fun j _ => ite_eq_right hcond), mul_zero]

/-- **Theorem 1 (All-`s` Top-Trit Fibre Factorisation, `∀ r ≥ 2, ∀ s : ℝ, ∀ c : ℤ`):** -/
theorem kirchhoffOpParam_eq_of_fibreAvg {c : ℤ} {s : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (f : ℕ → ℝ) (y : ℕ) :
    kirchhoffOpParam c s r f y = kirchhoffOpParam c s r (fibreAvg r f) y := by
  rw [kirchhoffOpParam_eq_sum_fibreAvg hr f y, kirchhoffOpParam_eq_sum_fibreAvg hr (fibreAvg r f) y]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [fibreAvg_idem]

/-! ## 3. Exact All-`s` Projection Commutation (`fibreAvg_kirchhoffOpParam_eq`) -/

private lemma two_rpow_nat_mul_eq {s : ℝ} {x : ℕ} (n : ℕ) :
    (2 : ℝ) ^ (s * ((n * x : ℕ) : ℝ)) = ((2 : ℝ) ^ (s * (x : ℝ))) ^ n := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (s * (x : ℝ))) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; push_cast; ring

private lemma geom_period_three_collapse_param {s : ℝ} {P' b : ℕ}
    (hs : 0 < s) (hP'_pos : 1 ≤ P') (hbP : b ≤ P') :
    ∑ q ∈ Finset.range 3, kirchhoffStepWeight s (3 * P') (b + q * P') =
      kirchhoffStepWeight s P' b := by
  have hr3 : (Finset.range 3 : Finset ℕ) = {0, 1, 2} := by decide
  rw [hr3, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  set X : ℝ := (2 : ℝ) ^ (s * (P' : ℝ))
  set B : ℝ := (2 : ℝ) ^ (s * ((P' - b : ℕ) : ℝ))
  have hsP' : 0 < s * (P' : ℝ) := mul_pos hs (by exact_mod_cast (by omega : 0 < P'))
  have hX_gt : (1 : ℝ) < X := two_rpow_gt_one hsP'
  have hden1 : X - 1 ≠ 0 := by linarith
  have hden3 : X ^ 3 - 1 ≠ 0 := by nlinarith [sq_nonneg X]
  have h3P' : (2 : ℝ) ^ (s * ((3 * P' : ℕ) : ℝ)) = X ^ 3 := two_rpow_nat_mul_eq 3
  have heq_shift : ∀ q : ℕ, q < 3 →
      (2 : ℝ) ^ (s * ((3 * P' - (b + q * P') : ℕ) : ℝ)) = B * X ^ (2 - q) := fun q hq => by
    have hnat : 3 * P' - (b + q * P') = (P' - b) + (2 - q) * P' := by
      have : (2 - q) * P' + q * P' = 2 * P' := by rw [← add_mul]; congr 1; omega
      omega
    rw [hnat, Nat.cast_add, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      two_rpow_nat_mul_eq (2 - q)]
  unfold kirchhoffStepWeight
  rw [h3P', heq_shift 0 (by decide), heq_shift 1 (by decide), heq_shift 2 (by decide)]
  simp only [show 2 - 0 = 2 by decide, show 2 - 1 = 1 by decide, show 2 - 2 = 0 by decide,
    pow_one, pow_zero, mul_one]
  change (3 : ℝ) ^ s * (B * X ^ 2) / (X ^ 3 - 1) +
    ((3 : ℝ) ^ s * (B * X) / (X ^ 3 - 1) + (3 : ℝ) ^ s * B / (X ^ 3 - 1)) =
    (3 : ℝ) ^ s * B / (X - 1)
  field_simp [hden1, hden3]
  ring

/-- **Collapsed Previous-Level Representation (`∀ r ≥ 2, ∀ s > 0, ∀ c : ℤ`):** -/
theorem kirchhoffOpParam_collapsed_to_prev {c : ℤ} {s : ℝ} {r : ℕ}
    (hs : 0 < s) (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    kirchhoffOpParam c s r f y =
      ∑ b ∈ Finset.Icc 1 (2 * 3 ^ (r - 1)),
        let num₀ : ℤ := (2 : ℤ) ^ b * ((y % 3 ^ r : ℕ) : ℤ) - c
        if num₀ % 3 = 0 ∧ (intModThreePow (r - 1) (num₀ / 3)) % 3 ≠ 0 then
          kirchhoffStepWeight s (2 * 3 ^ (r - 1)) b *
            fibreAvg r f (intModThreePow (r - 1) (num₀ / 3))
        else 0 := by
  rw [kirchhoffOpParam_eq_sum_fibreAvg hr f y]
  let P' : ℕ := 2 * 3 ^ (r - 1)
  have hP'_pos : 1 ≤ P' := Nat.mul_pos (by decide) (pow_pos (by decide) (r - 1))
  have hP_eq : 2 * 3 ^ r = 3 * P' := by
    dsimp [P']; have hr_eq : r = (r - 1) + 1 := by omega
    calc 2 * 3 ^ r = 2 * 3 ^ ((r - 1) + 1) := by rw [← hr_eq]
      _ = 2 * (3 * 3 ^ (r - 1)) := by rw [pow_succ']
      _ = 3 * (2 * 3 ^ (r - 1)) := by ring
  have hsplit : ∑ a ∈ Finset.Icc 1 (2 * 3 ^ r),
        (let num₀ : ℤ := (2 : ℤ) ^ a * ((y % 3 ^ r : ℕ) : ℤ) - c
         if num₀ % 3 = 0 ∧ intModThreePow r (num₀ / 3) % 3 ≠ 0 then
           kirchhoffStepWeight s (2 * 3 ^ r) a * fibreAvg r f (intModThreePow r (num₀ / 3))
         else 0) =
      ∑ p ∈ Finset.Icc 1 P' ×ˢ Finset.range 3,
        (let a := p.1 + p.2 * P'
         let num₀ : ℤ := (2 : ℤ) ^ a * ((y % 3 ^ r : ℕ) : ℤ) - c
         if num₀ % 3 = 0 ∧ intModThreePow r (num₀ / 3) % 3 ≠ 0 then
           kirchhoffStepWeight s (3 * P') a * fibreAvg r f (intModThreePow r (num₀ / 3))
         else 0) := by
    rw [hP_eq]; symm
    refine Finset.sum_bij (fun p _ => p.1 + p.2 * P') ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨b, q⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hb, hq⟩
      rw [Finset.mem_Icc] at hb ⊢; rw [Finset.mem_range] at hq
      dsimp only; exact ⟨by omega, by nlinarith⟩
    · rintro ⟨b₁, q₁⟩ hp₁ ⟨b₂, q₂⟩ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨hb₁, _⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hb₂, _⟩
      rw [Finset.mem_Icc] at hb₁ hb₂; dsimp only at heq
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
    dsimp [num_b]; rw [h2]
    have hq_eq : ((2 : ℤ) ^ P') ^ q = 1 + tq * (3 : ℤ) ^ r := by
      dsimp [tq]; linarith only [hdiv]
    rw [hq_eq]; ring
  have hcond_eq : ∀ q : ℕ,
      (((2 : ℤ) ^ (b + q * P') * ym - c) % 3 = 0 ∧
        intModThreePow r (((2 : ℤ) ^ (b + q * P') * ym - c) / 3) % 3 ≠ 0) ↔
      (num_b % 3 = 0 ∧ intModThreePow (r - 1) (num_b / 3) % 3 ≠ 0) := by
    intro q; obtain ⟨k, hk⟩ := hq_rel q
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
    intro q; obtain ⟨k, hk⟩ := hq_rel q
    rw [hk, show num_b + k * (3 : ℤ) ^ r = num_b + 3 * (k * (3 : ℤ) ^ (r - 1)) by rw [hQ_eq]; ring,
      Int.add_mul_ediv_left _ _ (by decide : (3 : ℤ) ≠ 0), ← fibreAvg_mod_eq r f,
      intModThreePow_mod_eq (by omega : r - 1 ≤ r), intModThreePow_add_mul]
  by_cases hc_b : num_b % 3 = 0 ∧ intModThreePow (r - 1) (num_b / 3) % 3 ≠ 0
  · have hterm : ∀ q ∈ Finset.range 3,
        (if ((2 : ℤ) ^ (b + q * P') * ym - c) % 3 = 0 ∧
            intModThreePow r (((2 : ℤ) ^ (b + q * P') * ym - c) / 3) % 3 ≠ 0 then
          kirchhoffStepWeight s (3 * P') (b + q * P') *
            fibreAvg r f (intModThreePow r (((2 : ℤ) ^ (b + q * P') * ym - c) / 3))
         else 0) =
        kirchhoffStepWeight s (3 * P') (b + q * P') *
          fibreAvg r f (intModThreePow (r - 1) (num_b / 3)) := by
      intro q _
      have hcq := (hcond_eq q).mpr hc_b
      rw [ite_eq_left_iff.mpr (fun h => absurd hcq h), hf_eq q]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, geom_period_three_collapse_param hs hP'_pos hb_m.2]
    exact (ite_eq_left_iff.mpr (fun h => absurd hc_b h)).symm
  · have hterm : ∀ q ∈ Finset.range 3,
        (if ((2 : ℤ) ^ (b + q * P') * ym - c) % 3 = 0 ∧
            intModThreePow r (((2 : ℤ) ^ (b + q * P') * ym - c) / 3) % 3 ≠ 0 then
          kirchhoffStepWeight s (3 * P') (b + q * P') *
            fibreAvg r f (intModThreePow r (((2 : ℤ) ^ (b + q * P') * ym - c) / 3))
         else 0) = 0 := by
      intro q _
      have hncq : ¬ (((2 : ℤ) ^ (b + q * P') * ym - c) % 3 = 0 ∧
          intModThreePow r (((2 : ℤ) ^ (b + q * P') * ym - c) / 3) % 3 ≠ 0) :=
        fun h => hc_b ((hcond_eq q).mp h)
      exact ite_eq_right_iff.mpr (fun h => absurd h hncq)
    rw [Finset.sum_eq_zero hterm]
    exact (ite_eq_right_iff.mpr (fun h => absurd h hc_b)).symm

/-- **Theorem 2 (All-`s` Exact Projection Commutation, `∀ r ≥ 2, ∀ s > 0, ∀ c : ℤ`):** -/
theorem fibreAvg_kirchhoffOpParam_eq {c : ℤ} {s : ℝ} {r : ℕ}
    (hs : 0 < s) (hr : 2 ≤ r) (f : ℕ → ℝ) (y : ℕ) :
    fibreAvg r (kirchhoffOpParam c s r f) y =
      kirchhoffOpParam c s (r - 1) (fibreAvg r f) y := by
  let Q' : ℕ := 3 ^ (r - 1)
  have hQ'_pos : 0 < Q' := pow_pos (by decide) (r - 1)
  have hQ_eq : 3 ^ r = 3 * Q' := by
    dsimp [Q']; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hlt : ∀ j : ℕ, j < 3 → y % Q' + j * Q' < 3 ^ r := fun j hj => by
    have := Nat.mod_lt y hQ'_pos; rw [hQ_eq]; nlinarith
  unfold fibreAvg
  change (1 / 3 : ℝ) * (kirchhoffOpParam c s r f (y % Q') + kirchhoffOpParam c s r f (y % Q' + Q') +
    kirchhoffOpParam c s r f (y % Q' + 2 * Q')) = kirchhoffOpParam c s (r - 1) (fibreAvg r f) y
  have hsum_eq : (1 / 3 : ℝ) * (kirchhoffOpParam c s r f (y % Q') + kirchhoffOpParam c s r f (y % Q' + Q') +
      kirchhoffOpParam c s r f (y % Q' + 2 * Q')) =
      (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, kirchhoffOpParam c s r f (y % Q' + j * Q') := by
    have hr3 : (Finset.range 3 : Finset ℕ) = {0, 1, 2} := by decide
    rw [hr3, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [zero_mul, add_zero, one_mul]; ring
  rw [hsum_eq]
  have hrhs : kirchhoffOpParam c s (r - 1) (fibreAvg r f) y =
      (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
        ∑ b ∈ Finset.Icc 1 (2 * 3 ^ (r - 1)),
          let num₀ : ℤ := (2 : ℤ) ^ b * (((y % 3 ^ (r - 1) : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ (r - 1)) - c
          if num₀ % 3 = 0 ∧ (intModThreePow (r - 1) (num₀ / 3)) % 3 ≠ 0 then
            kirchhoffStepWeight s (2 * 3 ^ (r - 1)) b *
              fibreAvg r f (intModThreePow (r - 1) (num₀ / 3))
          else 0 := rfl
  rw [hrhs]; congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < 3 := Finset.mem_range.mp hj
  rw [kirchhoffOpParam_collapsed_to_prev hs hr f (y % Q' + j * Q'), Nat.mod_eq_of_lt (hlt j hj_lt)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [fibreAvg]; rfl

/-! ## 4. All-`s` Odd-`c` Automorphism Conjugacy -/

private lemma range3_conj_bij_param {c : ℤ} (hc : c % 3 ≠ 0) (m : ℤ) (g : ℕ → ℝ) :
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

/-- **Theorem 4 (All-`s` Odd-`c` Automorphism Conjugacy, `∀ r ≥ 1, ∀ s : ℝ, ∀ c : ℤ, c % 3 ≠ 0`):** -/
theorem kirchhoffOpParam_odd_c_conjugacy {c : ℤ} {s : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hc : c % 3 ≠ 0) (f : ℕ → ℝ) (y : ℕ) :
    kirchhoffOpParam c s r f (mulModThreePow c r y) =
      kirchhoffOpParam 1 s r (fun x => f (mulModThreePow c r x)) y := by
  let Q : ℤ := (3 : ℤ) ^ r
  let ym : ℤ := ((y % 3 ^ r : ℕ) : ℤ)
  have hz_mod : (((mulModThreePow c r y) % 3 ^ r : ℕ) : ℤ) = (c * ym) % Q := by
    have hlt : mulModThreePow c r y < 3 ^ r := intModThreePow_lt r _
    rw [Nat.mod_eq_of_lt hlt]
    unfold mulModThreePow; rw [intModThreePow_coe]
    have hdm := Nat.div_add_mod y (3 ^ r)
    have hy_Z : (y : ℤ) = ym + ((y / 3 ^ r : ℕ) : ℤ) * Q := by
      dsimp [ym, Q]; exact_mod_cast (by linarith : y = y % 3 ^ r + y / 3 ^ r * 3 ^ r)
    rw [hy_Z, show c * (ym + ((y / 3 ^ r : ℕ) : ℤ) * Q) = c * ym + (c * (y / 3 ^ r : ℕ)) * Q by ring,
      Int.add_mul_emod_self_right]
  let m : ℤ := (c * ym) / Q
  have hzm_eq : (c * ym) % Q = c * ym - m * Q := by
    have := Int.mul_ediv_add_emod (c * ym) Q; dsimp [m]; linarith
  unfold kirchhoffOpParam; dsimp only; congr 1
  rw [range3_conj_bij_param hc (-m)]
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
      kirchhoffStepWeight s (2 * 3 ^ r) a * f (intModThreePow r (num_c / 3))
    else 0) =
    (if num₁ % 3 = 0 ∧ intModThreePow r (num₁ / 3) % 3 ≠ 0 then
      kirchhoffStepWeight s (2 * 3 ^ r) a * f (mulModThreePow c r (intModThreePow r (num₁ / 3)))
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

/-- Iterated all-`s` odd-`c` conjugacy. -/
theorem kirchhoffOpParam_iterate_odd_c_conjugacy {c : ℤ} {s : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hc : c % 3 ≠ 0) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((kirchhoffOpParam c s r)^[n] f) (mulModThreePow c r y) =
        ((kirchhoffOpParam 1 s r)^[n] (fun x => f (mulModThreePow c r x))) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        kirchhoffOpParam_odd_c_conjugacy hr hc]
      exact kirchhoffOpParam_congr_mod
        (fun x _ _ => kirchhoffOpParam_iterate_odd_c_conjugacy hr hc n f x) y

end CollatzAnalytic.ParametricKirchhoffOperatorBase

-- APAF Bioinformatics | ParametricKirchhoffOperatorBase.lean | Approved | 2026-12-23
