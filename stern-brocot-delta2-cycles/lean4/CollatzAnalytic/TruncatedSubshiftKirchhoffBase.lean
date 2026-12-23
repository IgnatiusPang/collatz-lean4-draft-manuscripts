/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ParametricKirchhoffOperatorBase
import CollatzAnalytic.KirchhoffOperatorNilpotencyCore

/-!
# Truncated `0^A`-Free Subshift Kirchhoff Operator (Base Theory)

Defines the bounded-valuation (`1 ≤ a ≤ A`) truncated `3`-adic backward Kirchhoff operator
`truncKirchhoffOp` and establishes:
1. Exact closed-form eigenvalue `truncKirchhoffEigenval A s = 3^(s - 1) * (1 - 2^(-s * A)) / (2^s - 1)`,
   its `s = 1` value `1 - 2^(-A)`, strict dominance `< kirchhoffEigenval s`, and limit as `A → ∞`.
2. Top-trit fibre factorisation (`truncKirchhoffOp_eq_of_fibreAvg`), exact term-by-term projection
   commutation (`fibreAvg_truncKirchhoffOp_eq`), and odd-`c` conjugacy (`truncKirchhoffOp_odd_c_conjugacy`).
-/

namespace CollatzAnalytic.TruncatedSubshiftKirchhoffBase

open scoped BigOperators
open Filter
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.KirchhoffOperatorNilpotencyBase
open CollatzAnalytic.KirchhoffOperatorNilpotencyCore
open CollatzAnalytic.ParametricKirchhoffOperatorBase

/-! ## 1. Core Definitions, Finite-Sum Eigenvalue, & Limit to `#624` -/

/-- Exact truncated step weight `3^s * 2^(-s * a)` for `0^A`-free backward transitions. -/
noncomputable def truncStepWeight (s : ℝ) (a : ℕ) : ℝ :=
  (3 : ℝ) ^ s * (2 : ℝ) ^ (-(s * (a : ℝ)))

/-- Truncated `3`-adic backward Kirchhoff operator `K_r^{(c, A)}(s)` restricted to `1 ≤ a ≤ A`. -/
noncomputable def truncKirchhoffOp (c : ℤ) (s : ℝ) (A r : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  let Q : ℤ := (3 : ℤ) ^ r
  let ym : ℤ := ((y % 3 ^ r : ℕ) : ℤ)
  (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
    ∑ a ∈ Finset.Icc 1 A,
      let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
      if num % 3 = 0 ∧ (intModThreePow r (num / 3)) % 3 ≠ 0 then
        truncStepWeight s a * f (intModThreePow r (num / 3))
      else 0

/-- Exact closed-form eigenvalue `λ_3^{(A)}(s) = 3^(s - 1) * (1 - 2^(-s * A)) / (2^s - 1)`. -/
noncomputable def truncKirchhoffEigenval (A : ℕ) (s : ℝ) : ℝ :=
  (3 : ℝ) ^ (s - 1) * (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) / ((2 : ℝ) ^ s - 1)

/-- Normalised stationary eigenweight `h_r^{(c, s, A)}`. -/
noncomputable def truncKirchhoffWeight (c : ℤ) (s : ℝ) (A r : ℕ) (y : ℕ) : ℝ :=
  (truncKirchhoffEigenval A s)⁻¹ ^ r * ((truncKirchhoffOp c s A r)^[r] (fun _ => 1) y)

/-- Level-`r` top-trit fluctuation `Δh_r^{(c, s, A)}`. -/
noncomputable def truncTopTritFluc (c : ℤ) (s : ℝ) (A r y : ℕ) : ℝ :=
  truncKirchhoffWeight c s A r y - truncKirchhoffWeight c s A (r - 1) y

/-- Smooth continuation `g_A(s) = (1/3) ∑_{a=1}^A (3 / 2^a)^s` defined at all `s : ℝ`. -/
noncomputable def truncEigFn (A : ℕ) (s : ℝ) : ℝ :=
  (1 / 3 : ℝ) * ∑ a ∈ Finset.Icc 1 A, ((3 : ℝ) / (2 : ℝ) ^ a) ^ s

lemma two_pow_int_mod_three (a : ℕ) : ((2 : ℤ) ^ a) % 3 = 1 ∨ ((2 : ℤ) ^ a) % 3 = 2 := by
  induction a with
  | zero => left; decide
  | succ n ih => rw [pow_succ, Int.mul_emod]; rcases ih with h | h <;> simp [h]

lemma truncStepWeight_pos (s : ℝ) (a : ℕ) : 0 < truncStepWeight s a := by
  unfold truncStepWeight
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)

lemma truncStepWeight_eq_ratio (s : ℝ) (a : ℕ) :
    (1 / 3 : ℝ) * truncStepWeight s a = (1 / 3 : ℝ) * ((3 : ℝ) / (2 : ℝ) ^ a) ^ s := by
  unfold truncStepWeight
  rw [Real.div_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast (2 : ℝ) a, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm (a : ℝ) s, ← div_eq_mul_inv]

lemma truncKirchhoffEigenval_eq_sum (A : ℕ) {s : ℝ} (hs : 0 < s) :
    truncKirchhoffEigenval A s = (1 / 3 : ℝ) * ∑ a ∈ Finset.Icc 1 A, truncStepWeight s a := by
  set q : ℝ := (2 : ℝ) ^ (-s)
  have hq_lt1 : q < 1 := by
    dsimp [q]; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (inv_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr (two_rpow_gt_one hs)
  have hsum_q : ∑ a ∈ Finset.Icc 1 A, q ^ a = q * (1 - q ^ A) / (1 - q) := by
    have h1 : ∑ a ∈ Finset.Icc 1 A, q ^ a = ∑ k ∈ Finset.range A, q * q ^ k := by
      rw [show Finset.Icc 1 A = (Finset.range A).image (· + 1) by
        ext a; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨a - 1, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega]
      rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
      exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']
    rw [h1, ← Finset.mul_sum, geom_sum_eq hq_lt1.ne]
    field_simp [show q - 1 ≠ 0 by linarith, show 1 - q ≠ 0 by linarith]; ring
  have hrew : ∀ a : ℕ, (2 : ℝ) ^ (-(s * (a : ℝ))) = q ^ a := fun a => by
    dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) a,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
  have hq_frac : q / (1 - q) = 1 / ((2 : ℝ) ^ s - 1) := by
    have h2s : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2m1 : (2 : ℝ) ^ s - 1 ≠ 0 := (sub_pos.mpr (two_rpow_gt_one hs)).ne'
    rw [show q = ((2 : ℝ) ^ s)⁻¹ from Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) s]
    field_simp [h2s, h2m1]
  have h3s : (1 / 3 : ℝ) * (3 : ℝ) ^ s = (3 : ℝ) ^ (s - 1) := by
    calc (1 / 3 : ℝ) * (3 : ℝ) ^ s
        = (3 : ℝ) ^ (-1 : ℝ) * (3 : ℝ) ^ s := by norm_num
      _ = (3 : ℝ) ^ (-1 + s) := (Real.rpow_add (by norm_num) _ _).symm
      _ = (3 : ℝ) ^ (s - 1) := by ring_nf
  unfold truncStepWeight truncKirchhoffEigenval
  simp_rw [hrew, ← Finset.mul_sum]
  rw [hsum_q, (hrew A).symm, ← mul_assoc, h3s]
  have hmul : (3 : ℝ) ^ (s - 1) * (q * (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) / (1 - q)) =
      (3 : ℝ) ^ (s - 1) * (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) * (q / (1 - q)) := by ring
  rw [hmul, hq_frac]; ring

lemma truncKirchhoffEigenval_eq_truncEigFn (A : ℕ) {s : ℝ} (hs : 0 < s) :
    truncKirchhoffEigenval A s = truncEigFn A s := by
  rw [truncKirchhoffEigenval_eq_sum A hs, Finset.mul_sum]
  unfold truncEigFn; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => truncStepWeight_eq_ratio s a

lemma truncKirchhoffEigenval_pos {A : ℕ} (hA : 1 ≤ A) {s : ℝ} (hs : 0 < s) :
    0 < truncKirchhoffEigenval A s := by
  rw [truncKirchhoffEigenval_eq_sum A hs]
  exact mul_pos (by norm_num)
    (Finset.sum_pos (fun a _ => truncStepWeight_pos s a) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hA⟩⟩)

lemma truncKirchhoffEigenval_at_one (A : ℕ) :
    truncKirchhoffEigenval A 1 = 1 - (2 : ℝ) ^ (-(A : ℝ)) := by
  unfold truncKirchhoffEigenval; norm_num

lemma truncKirchhoffEigenval_lt_full (A : ℕ) {s : ℝ} (hs : 0 < s) :
    truncKirchhoffEigenval A s < kirchhoffEigenval s := by
  unfold truncKirchhoffEigenval kirchhoffEigenval
  have hden : 0 < (2 : ℝ) ^ s - 1 := sub_pos.mpr (two_rpow_gt_one hs)
  have h3p : 0 < (3 : ℝ) ^ (s - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have h2p : 0 < (2 : ℝ) ^ (-(s * (A : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  exact div_lt_div_of_pos_right (by nlinarith) hden

lemma tendsto_truncKirchhoffEigenval {s : ℝ} (hs : 0 < s) :
    Tendsto (fun A : ℕ => truncKirchhoffEigenval A s) atTop (nhds (kirchhoffEigenval s)) := by
  have hq0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-s) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hq1 : (2 : ℝ) ^ (-s) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (inv_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr (two_rpow_gt_one hs)
  have hpow : Tendsto (fun A : ℕ => (2 : ℝ) ^ (-(s * (A : ℝ)))) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).congr fun A => by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) A,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
  have h1 : Tendsto (fun A : ℕ =>
      (3 : ℝ) ^ (s - 1) * (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) / ((2 : ℝ) ^ s - 1))
      atTop (nhds ((3 : ℝ) ^ (s - 1) * (1 - 0) / ((2 : ℝ) ^ s - 1))) :=
    ((hpow.const_sub 1).const_mul _).div_const _
  simpa [truncKirchhoffEigenval, kirchhoffEigenval] using h1

/-! ## 2. Basic Properties, Fibre Factorisation, & Odd-`c` Conjugacy -/

lemma truncKirchhoffOp_mod_eq (c : ℤ) (s : ℝ) (A r : ℕ) (f : ℕ → ℝ) (y : ℕ) :
    truncKirchhoffOp c s A r f (y % 3 ^ r) = truncKirchhoffOp c s A r f y := by
  simp only [truncKirchhoffOp, Nat.mod_mod]

lemma truncKirchhoffOp_zero_of_dvd_three {c : ℤ} {s : ℝ} {A r y : ℕ} (hr : 1 ≤ r)
    (hc : c % 3 ≠ 0) (hy : y % 3 = 0) (f : ℕ → ℝ) :
    truncKirchhoffOp c s A r f y = 0 := by
  unfold truncKirchhoffOp; dsimp only
  have h3Q : (3 : ℤ) ∣ (3 : ℤ) ^ r := dvd_pow_self 3 (by omega)
  have hym3 : ((y % 3 ^ r : ℕ) : ℤ) % 3 = 0 := by
    have : (y % 3 ^ r) % 3 = 0 := by rw [mod_three_of_mod_three_pow y r hr, hy]
    exact_mod_cast this
  rw [Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => ?_, mul_zero]
  have hnd : ((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) % 3 ≠ 0 := by
    have hterm : (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) % 3 = 0 := by
      rw [Int.add_emod, hym3, Int.mul_emod, Int.emod_eq_zero_of_dvd h3Q]; omega
    rw [Int.sub_emod, Int.mul_emod, hterm]; omega
  simp only [hnd, false_and, ↓reduceIte]

lemma truncKirchhoffOp_smul (c : ℤ) (s : ℝ) (A r : ℕ) (α : ℝ) (f : ℕ → ℝ) (y : ℕ) :
    truncKirchhoffOp c s A r (fun x => α * f x) y = α * truncKirchhoffOp c s A r f y := by
  unfold truncKirchhoffOp; dsimp only
  have hterm : ∀ j a : ℕ,
      (if ((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) % 3 = 0 ∧
          intModThreePow r (((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3) % 3 ≠ 0
       then truncStepWeight s a *
            (α * f (intModThreePow r (((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3)))
       else 0) =
      α * (if ((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) % 3 = 0 ∧
          intModThreePow r (((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3) % 3 ≠ 0
       then truncStepWeight s a *
            f (intModThreePow r (((2 : ℤ) ^ a * (((y % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3))
       else 0) := fun _ _ => by split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

lemma truncKirchhoffOp_congr_mod {c : ℤ} {s : ℝ} {A r : ℕ} {f g : ℕ → ℝ}
    (hfg : ∀ x < 3 ^ r, x % 3 ≠ 0 → f x = g x) (y : ℕ) :
    truncKirchhoffOp c s A r f y = truncKirchhoffOp c s A r g y := by
  unfold truncKirchhoffOp; dsimp only; congr 1
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs with h
  · rw [hfg _ (intModThreePow_lt r _) h.2]
  · rfl

private lemma trunc_sum_top_trit_shift {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) (x₀ : ℤ) (a : ℕ) :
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
    have hd1 := Int.mul_ediv_add_emod x₀ (Q' : ℤ)
    have hd2 := Int.mul_ediv_add_emod (x₀ / (Q' : ℤ)) 3
    have hdec : x₀ = (x' : ℤ) + q₀ * (Q' : ℤ) + ((x₀ / (Q' : ℤ)) / 3) * (3 : ℤ) ^ r := by
      rw [hQ_Z]; dsimp [q₀]
      have : (Q' : ℤ) * (x₀ / (Q' : ℤ)) + (x' : ℤ) = x₀ := by rw [hx'Z]; linarith only [hd1]
      nlinarith only [this, hd2]
    rw [show x₀ = (x' : ℤ) + q₀ * (Q' : ℤ) + ((x₀ / (Q' : ℤ)) / 3) * (3 : ℤ) ^ r from hdec,
      Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt
      (by have := Int.emod_nonneg (x₀ / (Q' : ℤ)) (by decide : (3 : ℤ) ≠ 0); nlinarith)
      (by have := Int.emod_lt_of_pos (x₀ / (Q' : ℤ)) (by decide : (0 : ℤ) < 3); rw [hQ_Z]; nlinarith)
  have hshift : ∀ j : ℕ,
      intModThreePow r (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1)) =
        x' + (((q₀ + (j : ℤ) * ((2 : ℤ) ^ a % 3)) % 3).toNat) * Q' := fun j => by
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
      rw [Int.add_emod, hx0_decomp, hdiff, Int.add_mul_emod_self_right,
        Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; ring
    have h2 : ((x' : ℤ) + (q₀ + (j : ℤ) * ((2 : ℤ) ^ a % 3)) * (Q' : ℤ)) % (3 : ℤ) ^ r =
        (x' : ℤ) + ((q₀ + (j : ℤ) * ((2 : ℤ) ^ a % 3)) % 3) * (Q' : ℤ) := by
      set t := q₀ + (j : ℤ) * ((2 : ℤ) ^ a % 3)
      have ht := Int.mul_ediv_add_emod t 3
      rw [show (x' : ℤ) + t * (Q' : ℤ) = (x' : ℤ) + (t % 3) * (Q' : ℤ) + (t / 3) * (3 : ℤ) ^ r by
          rw [hQ_Z]; nlinarith only [ht], Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt
        (by have := Int.emod_nonneg t (by decide : (3 : ℤ) ≠ 0); nlinarith)
        (by have := Int.emod_lt_of_pos t (by decide : (0 : ℤ) < 3); rw [hQ_Z]; nlinarith)
    have hZ : (intModThreePow r (x₀ + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1)) : ℤ) =
        ((x' + (((q₀ + (j : ℤ) * ((2 : ℤ) ^ a % 3)) % 3).toNat) * Q' : ℕ) : ℤ) := by
      rw [intModThreePow_coe, hQZ, h1, h2]; push_cast
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (3 : ℤ) ≠ 0))]
    exact_mod_cast hZ
  have hr3 : (Finset.range 3 : Finset ℕ) = {0, 1, 2} := by decide
  rw [hr3, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    hshift 0, hshift 1, hshift 2]
  unfold fibreAvg
  change (1 / 3 : ℝ) * _ = (1 / 3 : ℝ) * (f (intModThreePow r x₀ % Q') +
    f (intModThreePow r x₀ % Q' + Q') + f (intModThreePow r x₀ % Q' + 2 * Q'))
  rw [hx'_mod]
  have hq0m : q₀ = 0 ∨ q₀ = 1 ∨ q₀ = 2 := by dsimp [q₀]; omega
  congr 1
  rcases two_pow_int_mod_three a with h2 | h2 <;> rcases hq0m with hq | hq | hq <;>
    (simp only [h2, hq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; norm_num; ring)

/-- **Top-Trit Fibre Factorisation (`∀ r ≥ 2, ∀ A : ℕ, ∀ s : ℝ, ∀ c : ℤ`).** -/
theorem truncKirchhoffOp_eq_of_fibreAvg {c : ℤ} {s : ℝ} {A r : ℕ} (hr : 2 ≤ r)
    (f : ℕ → ℝ) (y : ℕ) :
    truncKirchhoffOp c s A r f y = truncKirchhoffOp c s A r (fibreAvg r f) y := by
  let Q : ℤ := (3 : ℤ) ^ r
  let Q' : ℤ := (3 : ℤ) ^ (r - 1)
  have hQ_eq : Q = 3 * Q' := by
    dsimp [Q, Q']; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  let ym : ℤ := ((y % 3 ^ r : ℕ) : ℤ)
  unfold truncKirchhoffOp; dsimp only
  rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; symm
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  set num₀ : ℤ := (2 : ℤ) ^ a * ym - c
  have hnum_j : ∀ j : ℕ, (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c =
      num₀ + 3 * ((j : ℤ) * (2 : ℤ) ^ a * Q') := fun j => by dsimp [num₀]; rw [hQ_eq]; ring
  have hmod3_j : ∀ j : ℕ, ((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) % 3 = num₀ % 3 := fun j => by
    rw [hnum_j j, Int.add_emod, Int.mul_emod (3 : ℤ), show (3 : ℤ) % 3 = 0 by decide,
      zero_mul, Int.zero_emod, add_zero, Int.emod_emod]
  have hdiv_j : ∀ j : ℕ, ((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3 =
      num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * Q' := fun j => by
    rw [hnum_j j, Int.add_mul_ediv_left _ _ (by decide : (3 : ℤ) ≠ 0)]
  have hx3_j : ∀ j : ℕ, intModThreePow r (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * Q') % 3 =
      intModThreePow r (num₀ / 3) % 3 := fun j => by
    rw [intModThreePow_mod_three (by omega), intModThreePow_mod_three (by omega)]
    have h3Q' : (3 : ℤ) ∣ Q' := dvd_pow_self 3 (by omega)
    rw [show (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * Q') % 3 = (num₀ / 3) % 3 by
      rw [Int.add_emod, Int.mul_emod _ Q', Int.emod_eq_zero_of_dvd h3Q', mul_zero,
        Int.zero_emod, add_zero, Int.emod_emod]]
  by_cases hcond : num₀ % 3 = 0 ∧ intModThreePow r (num₀ / 3) % 3 ≠ 0
  · have hlhs_c : ∀ j : ℕ,
        (if ((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) % 3 = 0 ∧
            intModThreePow r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3) % 3 ≠ 0
         then truncStepWeight s a * f (intModThreePow r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3))
         else 0) = truncStepWeight s a * f (intModThreePow r (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * Q')) :=
      fun j => by rw [hmod3_j j, hdiv_j j, hx3_j j, ite_eq_left hcond]
    have hrhs_c : ∀ j : ℕ,
        (if ((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) % 3 = 0 ∧
            intModThreePow r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3) % 3 ≠ 0
         then truncStepWeight s a *
              fibreAvg r f (intModThreePow r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3))
         else 0) = truncStepWeight s a * fibreAvg r f (intModThreePow r (num₀ / 3)) := fun j => by
      rw [hmod3_j j, hdiv_j j, hx3_j j, ite_eq_left hcond]; congr 1
      have hmod_eq : intModThreePow r (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * Q') % 3 ^ (r - 1) =
          intModThreePow r (num₀ / 3) % 3 ^ (r - 1) := by
        rw [intModThreePow_mod_eq (by omega), intModThreePow_mod_eq (by omega)]
        unfold intModThreePow
        rw [show num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * Q' =
          num₀ / 3 + ((j : ℤ) * (2 : ℤ) ^ a) * (3 : ℤ) ^ (r - 1) by dsimp [Q'],
          Int.add_mul_emod_self_right]
      unfold fibreAvg; rw [hmod_eq]
    have hsum_l : ∑ j ∈ Finset.range 3,
        (if ((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) % 3 = 0 ∧
            intModThreePow r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3) % 3 ≠ 0
         then truncStepWeight s a * f (intModThreePow r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3))
         else 0) = truncStepWeight s a * ∑ j ∈ Finset.range 3,
           f (intModThreePow r (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * Q')) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => hlhs_c j
    have hsum_r : ∑ j ∈ Finset.range 3,
        (if ((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) % 3 = 0 ∧
            intModThreePow r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3) % 3 ≠ 0
         then truncStepWeight s a *
              fibreAvg r f (intModThreePow r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3))
         else 0) = truncStepWeight s a * (3 * fibreAvg r f (intModThreePow r (num₀ / 3))) := by
      rw [show ∑ j ∈ Finset.range 3, _ = ∑ _j ∈ Finset.range 3,
          truncStepWeight s a * fibreAvg r f (intModThreePow r (num₀ / 3)) from
        Finset.sum_congr rfl fun j _ => hrhs_c j,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    rw [hsum_l, hsum_r]
    have havg := trunc_sum_top_trit_shift hr f (num₀ / 3) a
    have havg3 : ∑ j ∈ Finset.range 3,
        f (intModThreePow r (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * Q')) =
        3 * fibreAvg r f (intModThreePow r (num₀ / 3)) := by dsimp [Q']; linarith only [havg]
    rw [havg3]
  · have hz : ∀ g : ℕ → ℝ, ∑ j ∈ Finset.range 3,
        (if ((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) % 3 = 0 ∧
            intModThreePow r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3) % 3 ≠ 0
         then truncStepWeight s a * g (intModThreePow r (((2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c) / 3))
         else 0) = 0 := fun g => Finset.sum_eq_zero fun j _ => by
      rw [hmod3_j j, hdiv_j j, hx3_j j, ite_eq_right hcond]
    rw [hz f, hz (fibreAvg r f)]

/-- **Term-by-Term Exact Projection Commutation (`∀ r ≥ 2, ∀ A : ℕ, ∀ s : ℝ, ∀ c : ℤ`).** -/
theorem fibreAvg_truncKirchhoffOp_eq {c : ℤ} {s : ℝ} {A r : ℕ} (hr : 2 ≤ r)
    (f : ℕ → ℝ) (y : ℕ) :
    fibreAvg r (truncKirchhoffOp c s A r f) y =
      truncKirchhoffOp c s A (r - 1) (fibreAvg r f) y := by
  let Q' : ℕ := 3 ^ (r - 1)
  have hQ'_pos : 0 < Q' := pow_pos (by decide) (r - 1)
  have hQ_eq : 3 ^ r = 3 * Q' := by
    dsimp [Q']; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hlt : ∀ j : ℕ, j < 3 → y % Q' + j * Q' < 3 ^ r := fun j hj => by
    have := Nat.mod_lt y hQ'_pos; rw [hQ_eq]; nlinarith
  have hstep : ∀ z : ℕ, truncKirchhoffOp c s A r f z =
      (1 / 3 : ℝ) * ∑ a ∈ Finset.Icc 1 A,
        let num₀ : ℤ := (2 : ℤ) ^ a * ((z % 3 ^ r : ℕ) : ℤ) - c
        if num₀ % 3 = 0 ∧ intModThreePow (r - 1) (num₀ / 3) % 3 ≠ 0 then
          3 * truncStepWeight s a * fibreAvg r f (intModThreePow (r - 1) (num₀ / 3))
        else 0 := fun z => by
    rw [truncKirchhoffOp_eq_of_fibreAvg hr f z]
    unfold truncKirchhoffOp; dsimp only; rw [Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    set num₀ : ℤ := (2 : ℤ) ^ a * ((z % 3 ^ r : ℕ) : ℤ) - c
    have hmod_r : ∀ j : ℕ,
        ((2 : ℤ) ^ a * (((z % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) % 3 = num₀ % 3 := fun j => by
      have : (2 : ℤ) ^ a * (((z % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c =
          num₀ + 3 * ((j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1)) := by
        dsimp [num₀]; have : (3 : ℤ) ^ r = 3 * (3 : ℤ) ^ (r - 1) := by exact_mod_cast hQ_eq
        rw [this]; ring
      rw [this, Int.add_emod, Int.mul_emod (3 : ℤ), show (3 : ℤ) % 3 = 0 by decide,
        zero_mul, Int.zero_emod, add_zero, Int.emod_emod]
    have hdiv_r : ∀ j : ℕ,
        ((2 : ℤ) ^ a * (((z % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3 =
          num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1) := fun j => by
      have : (2 : ℤ) ^ a * (((z % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c =
          num₀ + 3 * ((j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1)) := by
        dsimp [num₀]; have : (3 : ℤ) ^ r = 3 * (3 : ℤ) ^ (r - 1) := by exact_mod_cast hQ_eq
        rw [this]; ring
      rw [this, Int.add_mul_ediv_left _ _ (by decide : (3 : ℤ) ≠ 0)]
    have hmod_x : ∀ j : ℕ,
        intModThreePow r (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1)) % 3 ^ (r - 1) =
          intModThreePow (r - 1) (num₀ / 3) := fun j => by
      rw [intModThreePow_mod_eq (by omega)]; unfold intModThreePow
      rw [show num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1) =
        num₀ / 3 + ((j : ℤ) * (2 : ℤ) ^ a) * (3 : ℤ) ^ (r - 1) by ring,
        Int.add_mul_emod_self_right]
    have hmod3_x : ∀ j : ℕ,
        intModThreePow r (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ (r - 1)) % 3 =
          intModThreePow (r - 1) (num₀ / 3) % 3 := fun j => by
      rw [← mod_three_of_mod_three_pow _ (r - 1) (by omega), hmod_x j]
    by_cases hc : num₀ % 3 = 0 ∧ intModThreePow (r - 1) (num₀ / 3) % 3 ≠ 0
    · rw [ite_eq_left hc]
      have ht : ∀ j : ℕ,
          (if ((2 : ℤ) ^ a * (((z % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) % 3 = 0 ∧
              intModThreePow r (((2 : ℤ) ^ a * (((z % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3) % 3 ≠ 0
           then truncStepWeight s a *
                fibreAvg r f (intModThreePow r (((2 : ℤ) ^ a * (((z % 3 ^ r : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ r) - c) / 3))
           else 0) = truncStepWeight s a * fibreAvg r f (intModThreePow (r - 1) (num₀ / 3)) := fun j => by
        rw [hmod_r j, hdiv_r j, hmod3_x j, ite_eq_left hc]
        congr 1; unfold fibreAvg; rw [hmod_x j, Nat.mod_eq_of_lt (intModThreePow_lt (r - 1) _)]
      simp_rw [ht]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    · rw [ite_eq_right hc]
      exact Finset.sum_eq_zero fun j _ => by rw [hmod_r j, hdiv_r j, hmod3_x j, ite_eq_right hc]
  unfold fibreAvg
  have hsum_eq : (1 / 3 : ℝ) * (truncKirchhoffOp c s A r f (y % Q') +
      truncKirchhoffOp c s A r f (y % Q' + Q') + truncKirchhoffOp c s A r f (y % Q' + 2 * Q')) =
      (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, truncKirchhoffOp c s A r f (y % Q' + j * Q') := by
    have hr3 : (Finset.range 3 : Finset ℕ) = {0, 1, 2} := by decide
    rw [hr3, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [zero_mul, add_zero, one_mul]; ring
  rw [hsum_eq]; simp_rw [hstep]
  have hpull : (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
      (1 / 3 : ℝ) * ∑ a ∈ Finset.Icc 1 A,
        (if ((2 : ℤ) ^ a * (((y % Q' + j * Q') % 3 ^ r : ℕ) : ℤ) - c) % 3 = 0 ∧
            intModThreePow (r - 1) (((2 : ℤ) ^ a * (((y % Q' + j * Q') % 3 ^ r : ℕ) : ℤ) - c) / 3) % 3 ≠ 0
         then 3 * truncStepWeight s a *
              fibreAvg r f (intModThreePow (r - 1) (((2 : ℤ) ^ a * (((y % Q' + j * Q') % 3 ^ r : ℕ) : ℤ) - c) / 3))
         else 0) =
      (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, ∑ a ∈ Finset.Icc 1 A,
        (if ((2 : ℤ) ^ a * (((y % Q' + j * Q') % 3 ^ r : ℕ) : ℤ) - c) % 3 = 0 ∧
            intModThreePow (r - 1) (((2 : ℤ) ^ a * (((y % Q' + j * Q') % 3 ^ r : ℕ) : ℤ) - c) / 3) % 3 ≠ 0
         then truncStepWeight s a *
              fibreAvg r f (intModThreePow (r - 1) (((2 : ℤ) ^ a * (((y % Q' + j * Q') % 3 ^ r : ℕ) : ℤ) - c) / 3))
         else 0) := by
    congr 1; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  rw [hpull]; unfold truncKirchhoffOp; dsimp only; congr 1
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun _ _ => ?_
  rw [Nat.mod_eq_of_lt (hlt j (Finset.mem_range.mp hj))]; push_cast; rfl

private lemma trunc_range3_conj_bij {c : ℤ} (hc : c % 3 ≠ 0) (m : ℤ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range 3, g j = ∑ j' ∈ Finset.range 3, g (((c * (j' : ℤ) - m) % 3).toNat) := by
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
     simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, e0, e1, e2, h1, h2]; norm_num)
  all_goals ring

/-- **Odd-`c` Automorphism Conjugacy (`∀ r ≥ 1, ∀ A : ℕ, ∀ s : ℝ, ∀ 3 ∤ c`).** -/
theorem truncKirchhoffOp_odd_c_conjugacy {c : ℤ} {s : ℝ} {A r : ℕ}
    (hr : 1 ≤ r) (hc : c % 3 ≠ 0) (f : ℕ → ℝ) (y : ℕ) :
    truncKirchhoffOp c s A r f (mulModThreePow c r y) =
      truncKirchhoffOp 1 s A r (fun x => f (mulModThreePow c r x)) y := by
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
  unfold truncKirchhoffOp; dsimp only; congr 1
  rw [trunc_range3_conj_bij hc (-m)]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun a _ => ?_
  let j : ℕ := ((c * (j' : ℤ) - (-m)) % 3).toNat
  let t : ℤ := (c * (j' : ℤ) + m) / 3
  have hj_eq : (j : ℤ) = c * (j' : ℤ) + m - 3 * t := by
    have hsub : c * (j' : ℤ) - (-m) = c * (j' : ℤ) + m := by ring
    have hnn := Int.emod_nonneg (c * (j' : ℤ) + m) (by decide : (3 : ℤ) ≠ 0)
    have hdiv := Int.mul_ediv_add_emod (c * (j' : ℤ) + m) 3
    dsimp [j, t]; rw [hsub, Int.toNat_of_nonneg hnn]; linarith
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
      intModThreePow r (num_c / 3) = mulModThreePow c r (intModThreePow r (num₁ / 3)) := fun h1 => by
    have hdiv_ok : num_c / 3 = c * (num₁ / 3) - t * (2 : ℤ) ^ a * Q := by
      have hdm := Int.mul_ediv_add_emod num₁ 3; rw [h1, add_zero] at hdm
      have hmul : num_c = 3 * (c * (num₁ / 3) - t * (2 : ℤ) ^ a * Q) := by
        rw [hnum_id]; calc c * num₁ - 3 * (t * (2 : ℤ) ^ a * Q)
            = c * (3 * (num₁ / 3)) - 3 * (t * (2 : ℤ) ^ a * Q) := by rw [hdm]
          _ = 3 * (c * (num₁ / 3) - t * (2 : ℤ) ^ a * Q) := by ring
      rw [hmul, Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)]
    unfold mulModThreePow
    rw [intModThreePow_eq_iff, hdiv_ok,
      show c * (num₁ / 3) - t * (2 : ℤ) ^ a * Q = c * (num₁ / 3) + (-(t * (2 : ℤ) ^ a)) * Q by ring,
      Int.add_mul_emod_self_right, Int.mul_emod c (intModThreePow r (num₁ / 3) : ℤ),
      intModThreePow_coe, Int.emod_emod, ← Int.mul_emod]
  change (if num_c % 3 = 0 ∧ intModThreePow r (num_c / 3) % 3 ≠ 0 then
      truncStepWeight s a * f (intModThreePow r (num_c / 3)) else 0) =
    (if num₁ % 3 = 0 ∧ intModThreePow r (num₁ / 3) % 3 ≠ 0 then
      truncStepWeight s a * f (mulModThreePow c r (intModThreePow r (num₁ / 3))) else 0)
  by_cases h1 : num₁ % 3 = 0
  · have hcc := hmod3_iff.mpr h1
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

lemma truncKirchhoffOp_iterate_odd_c_conjugacy {c : ℤ} {s : ℝ} {A r : ℕ}
    (hr : 1 ≤ r) (hc : c % 3 ≠ 0) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      ((truncKirchhoffOp c s A r)^[n] f) (mulModThreePow c r y) =
        ((truncKirchhoffOp 1 s A r)^[n] (fun x => f (mulModThreePow c r x))) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        truncKirchhoffOp_odd_c_conjugacy hr hc]
      exact truncKirchhoffOp_congr_mod
        (fun x _ _ => truncKirchhoffOp_iterate_odd_c_conjugacy hr hc n f x) y

end CollatzAnalytic.TruncatedSubshiftKirchhoffBase

-- APAF Bioinformatics | TruncatedSubshiftKirchhoffBase.lean | Approved | 2026-12-23
