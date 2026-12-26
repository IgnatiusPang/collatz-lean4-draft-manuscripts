/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoAdicFourierTransferAndOddShellDefs

/-!
# Exact 2-Adic Fourier Transfer Operator, Scale Collapse, & Odd-Shell L2 Energy (`#592` Base 1)

Re-exports foundational definitions from `TwoAdicFourierTransferAndOddShellDefs` under the same
namespace and proves the 1-step transfer recurrence, `2^v` scale collapse, twin parallelogram,
exact odd-shell L2 energy, complex convexity deficit, and Minkowski window bound.
-/

namespace CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase

/-- **Exact 1-Step 2-Adic Fourier Transfer Operator:**
`μ_{B+1}(r) = (1 - p) * μ_B(r.cast) + p * e(-3⁻¹ r / 2^{B+1}) * μ_B((3⁻¹ r).cast)`. -/
theorem muTwoAdic_succ (p : ℝ) (B : ℕ) (r : ZMod (2 ^ (B + 1))) :
    muTwoAdic p (B + 1) r =
      ((1 - p : ℝ) : ℂ) * muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r) +
        ((p : ℝ) : ℂ) * addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) *
          muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
            ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) := by
  unfold muTwoAdic
  rw [sum_fin_succ_bool]
  have hfalse : (∑ x : Fin B → Bool,
      ((p ^ finOnes (B + 1) (consWord false x) *
          (1 - p) ^ (B + 1 - finOnes (B + 1) (consWord false x)) : ℝ) : ℂ) *
        addCharB (B + 1) (r * zPreimage (B + 1) (consWord false x))) =
      ((1 - p : ℝ) : ℂ) *
        ∑ x : Fin B → Bool,
          ((p ^ finOnes B x * (1 - p) ^ (B - finOnes B x) : ℝ) : ℂ) *
            addCharB B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r * zPreimage B x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hle := finOnes_le B x
    have hones : finOnes (B + 1) (consWord false x) = finOnes B x := by simp [finOnes_cons]
    have hsub : B + 1 - finOnes B x = (B - finOnes B x) + 1 := by omega
    rw [hones, hsub, pow_succ, zPreimage_cons_false]
    have hchar : addCharB (B + 1)
          (r * ((2 : ZMod (2 ^ (B + 1))) * ((zPreimage B x).val : ZMod (2 ^ (B + 1))))) =
        addCharB B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r * zPreimage B x) := by
      have hmul : r * ((2 : ZMod (2 ^ (B + 1))) * ((zPreimage B x).val : ZMod (2 ^ (B + 1)))) =
          (2 : ZMod (2 ^ (B + 1))) * r * ((zPreimage B x).val : ZMod (2 ^ (B + 1))) := by ring
      rw [hmul]
      exact addCharB_cast_two_mul B r (zPreimage B x)
    rw [hchar]
    push_cast
    ring
  have htrue : (∑ x : Fin B → Bool,
      ((p ^ finOnes (B + 1) (consWord true x) *
          (1 - p) ^ (B + 1 - finOnes (B + 1) (consWord true x)) : ℝ) : ℂ) *
        addCharB (B + 1) (r * zPreimage (B + 1) (consWord true x))) =
      ((p : ℝ) : ℂ) * addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) *
        ∑ x : Fin B → Bool,
          ((p ^ finOnes B x * (1 - p) ^ (B - finOnes B x) : ℝ) : ℂ) *
            addCharB B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
              ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) * zPreimage B x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hones : finOnes (B + 1) (consWord true x) = 1 + finOnes B x := by simp [finOnes_cons]
    have hsub : B + 1 - (1 + finOnes B x) = B - finOnes B x := by omega
    rw [hones, hsub, pow_add, pow_one, zPreimage_cons_true]
    have harg : r * ((3 : ZMod (2 ^ (B + 1)))⁻¹ *
          ((2 : ZMod (2 ^ (B + 1))) * ((zPreimage B x).val : ZMod (2 ^ (B + 1))) - 1)) =
        -((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) +
          (2 : ZMod (2 ^ (B + 1))) * ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) *
            ((zPreimage B x).val : ZMod (2 ^ (B + 1))) := by
      ring
    rw [harg, addCharB_add, addCharB_cast_two_mul]
    push_cast
    ring
  rw [hfalse, htrue]

/-- **Exact 1-Step Hamming-Slice Fourier Transfer Recurrence:**
For every `B`, `m`, and `r : ZMod (2 ^ (B + 1))`. -/
theorem hammingSliceMu_succ (B m : ℕ) (r : ZMod (2 ^ (B + 1))) :
    hammingSliceMu (B + 1) m r =
      hammingSliceMu B m (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r) +
        (if m = 0 then 0 else
          addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) *
            hammingSliceMu B (m - 1) (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
              ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r))) := by
  unfold hammingSliceMu
  rw [sum_fin_succ_bool]
  have hfalse : (∑ x : Fin B → Bool,
      if finOnes (B + 1) (consWord false x) = m then
        addCharB (B + 1) (r * zPreimage (B + 1) (consWord false x))
      else 0) =
      ∑ x : Fin B → Bool, if finOnes B x = m then
        addCharB B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r * zPreimage B x)
      else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hones : finOnes (B + 1) (consWord false x) = finOnes B x := by simp [finOnes_cons]
    simp_rw [hones]
    split_ifs with hx
    · rw [zPreimage_cons_false]
      have hmul : r * ((2 : ZMod (2 ^ (B + 1))) * ((zPreimage B x).val : ZMod (2 ^ (B + 1)))) =
          (2 : ZMod (2 ^ (B + 1))) * r * ((zPreimage B x).val : ZMod (2 ^ (B + 1))) := by ring
      rw [hmul, addCharB_cast_two_mul]
    · rfl
  have htrue : (∑ x : Fin B → Bool,
      if finOnes (B + 1) (consWord true x) = m then
        addCharB (B + 1) (r * zPreimage (B + 1) (consWord true x))
      else 0) =
      if m = 0 then 0 else
        addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) *
          ∑ x : Fin B → Bool, if finOnes B x = m - 1 then
            addCharB B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
              ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) * zPreimage B x)
          else 0 := by
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hones : finOnes (B + 1) (consWord true x) = 1 + finOnes B x := by simp [finOnes_cons]
      have hne : finOnes (B + 1) (consWord true x) ≠ 0 := by omega
      simp [hne]
    · simp only [hm, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hones : finOnes (B + 1) (consWord true x) = 1 + finOnes B x := by simp [finOnes_cons]
      have hiff : (finOnes (B + 1) (consWord true x) = m) ↔ (finOnes B x = m - 1) := by omega
      by_cases hx : finOnes B x = m - 1
      · have hx' : finOnes (B + 1) (consWord true x) = m := hiff.mpr hx
        simp only [hx, hx', ↓reduceIte, zPreimage_cons_true]
        have harg : r * ((3 : ZMod (2 ^ (B + 1)))⁻¹ *
              ((2 : ZMod (2 ^ (B + 1))) * ((zPreimage B x).val : ZMod (2 ^ (B + 1))) - 1)) =
            -((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) +
              (2 : ZMod (2 ^ (B + 1))) * ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) *
                ((zPreimage B x).val : ZMod (2 ^ (B + 1))) := by ring
        rw [harg, addCharB_add, addCharB_cast_two_mul]
      · have hx' : ¬ finOnes (B + 1) (consWord true x) = m := fun h => hx (hiff.mp h)
        simp [hx, hx']
  rw [hfalse, htrue]

/-- **Exact Dyadic Scale Collapse (1 Step):** `μ_{B+1}(2 * u) = μ_B(u)`. -/
theorem muTwoAdic_mul_two (p : ℝ) (B : ℕ) (u : ℕ) :
    muTwoAdic p (B + 1) ((2 * u : ℕ) : ZMod (2 ^ (B + 1))) =
      muTwoAdic p B (u : ZMod (2 ^ B)) := by
  induction B generalizing u with
  | zero =>
      rw [muTwoAdic_succ]
      have hz0 : ∀ a b : ZMod (2 ^ 0), a = b := fun a b => by
        have ha : a.val = 0 := by
          have h : a.val < 1 := Nat.lt_of_lt_of_eq (ZMod.val_lt a) (pow_zero 2)
          omega
        have hb : b.val = 0 := by
          have h : b.val < 1 := Nat.lt_of_lt_of_eq (ZMod.val_lt b) (pow_zero 2)
          omega
        rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ha, hb]
      have hcast1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ 0)) (ZMod (2 ^ 0))
          ((2 * u : ℕ) : ZMod (2 ^ 1)) = 0 := hz0 _ _
      have hcast2 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ 0)) (ZMod (2 ^ 0))
          ((3 : ZMod (2 ^ 1))⁻¹ * ((2 * u : ℕ) : ZMod (2 ^ 1))) = 0 := hz0 _ _
      have hzero_b : (u : ZMod (2 ^ 0)) = 0 := hz0 _ _
      have hz2 : ((2 * u : ℕ) : ZMod (2 ^ 1)) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact ⟨u, rfl⟩
      rw [hcast1, hcast2, hzero_b, muTwoAdic_zero, hz2, mul_zero, neg_zero, addCharB_zero]
      push_cast
      ring
  | succ B' ih =>
      rw [muTwoAdic_succ]
      have hcast1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (B' + 1))) (ZMod (2 ^ (B' + 1)))
          ((2 * u : ℕ) : ZMod (2 ^ (B' + 1 + 1))) = ((2 * u : ℕ) : ZMod (2 ^ (B' + 1))) := by
        rw [map_natCast]
      have hphase : addCharB (B' + 1 + 1)
            (-((3 : ZMod (2 ^ (B' + 1 + 1)))⁻¹ * ((2 * u : ℕ) : ZMod (2 ^ (B' + 1 + 1))))) =
          addCharB (B' + 1) (-((3 : ZMod (2 ^ (B' + 1)))⁻¹ * (u : ZMod (2 ^ (B' + 1))))) := by
        set c := -((3 : ZMod (2 ^ (B' + 1 + 1)))⁻¹)
        have harg : -((3 : ZMod (2 ^ (B' + 1 + 1)))⁻¹ * ((2 * u : ℕ) : ZMod (2 ^ (B' + 1 + 1)))) =
            (2 : ZMod (2 ^ (B' + 1 + 1))) * (c * (u : ZMod (2 ^ (B' + 1 + 1)))) := by
          dsimp [c]; push_cast; ring
        have : NeZero (2 ^ (B' + 1)) := ⟨Nat.pos_iff_ne_zero.mp (by positivity)⟩
        have h1_lt : 1 < 2 ^ (B' + 1) := Nat.one_lt_two_pow (by omega)
        have : Fact (1 < 2 ^ (B' + 1)) := ⟨h1_lt⟩
        have hval1 : (2 : ZMod (2 ^ (B' + 1 + 1))) * (c * (u : ZMod (2 ^ (B' + 1 + 1)))) =
            (2 : ZMod (2 ^ (B' + 1 + 1))) * (c * (u : ZMod (2 ^ (B' + 1 + 1)))) *
              ((1 : ZMod (2 ^ (B' + 1))).val : ZMod (2 ^ (B' + 1 + 1))) := by
          rw [ZMod.val_one, Nat.cast_one, mul_one]
        rw [harg, hval1, addCharB_cast_two_mul]
        congr 1
        dsimp [c]
        rw [mul_one, ← ZMod.castHom_apply (R := ZMod (2 ^ (B' + 1)))
          (h := pow_dvd_pow 2 (Nat.le_succ (B' + 1))), map_mul, map_neg, castHom_three_inv,
          map_natCast]
        ring
      set x : ZMod (2 ^ (B' + 1)) := (3 : ZMod (2 ^ (B' + 1)))⁻¹ * (u : ZMod (2 ^ (B' + 1)))
      have hcast2 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (B' + 1))) (ZMod (2 ^ (B' + 1)))
          ((3 : ZMod (2 ^ (B' + 1 + 1)))⁻¹ * ((2 * u : ℕ) : ZMod (2 ^ (B' + 1 + 1)))) =
          ((2 * x.val : ℕ) : ZMod (2 ^ (B' + 1))) := by
        rw [map_mul, castHom_three_inv, map_natCast]
        push_cast
        rw [ZMod.natCast_zmod_val]
        dsimp [x]
        ring
      have hcast3 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B')) (ZMod (2 ^ B')) x =
          (3 : ZMod (2 ^ B'))⁻¹ * (u : ZMod (2 ^ B')) := by
        dsimp [x]
        rw [← ZMod.castHom_apply (R := ZMod (2 ^ B')) (h := pow_dvd_pow 2 (Nat.le_succ B'))]
        rw [map_mul, castHom_three_inv, map_natCast]
      have hx_cast : (x.val : ZMod (2 ^ B')) =
          ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B')) (ZMod (2 ^ B')) x := by
        have hv : (x.val : ZMod (2 ^ (B' + 1))) = x := ZMod.natCast_zmod_val x
        conv_rhs => rw [← hv, map_natCast]
      have hcast4 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B')) (ZMod (2 ^ B'))
          (u : ZMod (2 ^ (B' + 1))) = (u : ZMod (2 ^ B')) := by
        rw [map_natCast]
      rw [hcast1, hphase, hcast2, ih u, ih x.val, hx_cast, hcast3]
      rw [muTwoAdic_succ p B' (u : ZMod (2 ^ (B' + 1))), hcast4]
      rw [map_mul, castHom_three_inv, map_natCast]

/-- **Universal `2^v` Dyadic Scale Collapse:** `μ_{B + v}(2^v * u) = μ_B(u)`. -/
theorem muTwoAdic_mul_two_pow (p : ℝ) (B v u : ℕ) :
    muTwoAdic p (B + v) ((2 ^ v * u : ℕ) : ZMod (2 ^ (B + v))) =
      muTwoAdic p B (u : ZMod (2 ^ B)) := by
  induction v with
  | zero => simp
  | succ v' ih =>
      have hmul : 2 ^ (v' + 1) * u = 2 * (2 ^ v' * u) := by
        rw [pow_succ']
        ring
      rw [hmul]
      change muTwoAdic p ((B + v') + 1) ((2 * (2 ^ v' * u) : ℕ) : ZMod (2 ^ ((B + v') + 1))) =
        muTwoAdic p B (u : ZMod (2 ^ B))
      rw [muTwoAdic_mul_two p (B + v') (2 ^ v' * u), ih]

/-! ## 3. Twin Parallelogram, Exact Odd-Shell L2 Energy, & Minkowski Window Bound -/

/-- **Twin-Lift Complex `L^2` Parallelogram Conservation:**
For every `p`, `B`, `r : ZMod (2 ^ (B + 1))`, summing sibling lifts `{r, r + 2^B}` cancels the
cross-term identically and conserves `L^2` mass cleanly on `ZMod (2 ^ B)`. -/
theorem muTwoAdic_twin_parallelogram (p : ℝ) (B : ℕ) (r : ZMod (2 ^ (B + 1))) :
    ‖muTwoAdic p (B + 1) r‖ ^ 2 +
        ‖muTwoAdic p (B + 1) (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))))‖ ^ 2 =
      2 * (1 - p) ^ 2 *
          ‖muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r)‖ ^ 2 +
        2 * p ^ 2 *
          ‖muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
            ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r))‖ ^ 2 := by
  set A : ℂ := ((1 - p : ℝ) : ℂ) *
      muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r)
  set C : ℂ := ((p : ℝ) : ℂ) * addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) *
      muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
        ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r))
  have h1 : muTwoAdic p (B + 1) r = A + C := muTwoAdic_succ p B r
  have hcast_half := castHom_two_pow_self B
  have h2 : muTwoAdic p (B + 1) (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1)))) = A - C := by
    rw [muTwoAdic_succ p B (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))))]
    have hc1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1)))) =
        ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r := by
      rw [map_add, hcast_half, add_zero]
    have hc2 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          ((3 : ZMod (2 ^ (B + 1)))⁻¹ * (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))))) =
        ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) := by
      rw [map_mul, map_add, hcast_half, add_zero, ← map_mul]
    have hneg_phase : addCharB (B + 1)
          (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1)))))) =
        -addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) := by
      have harg : -((3 : ZMod (2 ^ (B + 1)))⁻¹ * (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))))) =
          -((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) +
            (-(((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))) * (3 : ZMod (2 ^ (B + 1)))⁻¹)) := by ring
      rw [harg, odd_mul_half_zmod B ((3 : ZMod (2 ^ (B + 1)))⁻¹) (inv_three_isUnit_two_pow (B + 1)),
        neg_half_zmod_eq, addCharB_add_half]
    rw [hc1, hc2, hneg_phase]
    dsimp [A, C]
    ring
  rw [h1, h2]
  have hpar : ‖A + C‖ ^ 2 + ‖A - C‖ ^ 2 = 2 * ‖A‖ ^ 2 + 2 * ‖C‖ ^ 2 := by
    have h := parallelogram_law_with_norm ℝ A C
    linarith
  rw [hpar]
  have hnA : ‖A‖ ^ 2 = (1 - p) ^ 2 *
      ‖muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r)‖ ^ 2 := by
    dsimp [A]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnC : ‖C‖ ^ 2 = p ^ 2 *
      ‖muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
        ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r))‖ ^ 2 := by
    dsimp [C]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_addCharB, mul_one, mul_pow,
      sq_abs]
  rw [hnA, hnC]
  ring

/-- **Twin-Lift Hamming-Slice `L^2` Parallelogram Conservation:** Exact `S_{B+1, m}` conservation
on `{r, r + 2^B}` (`m ≥ 1`). -/
theorem hammingSliceMu_twin_parallelogram (B m : ℕ) (hm : 1 ≤ m) (r : ZMod (2 ^ (B + 1))) :
    ‖hammingSliceMu (B + 1) m r‖ ^ 2 +
        ‖hammingSliceMu (B + 1) m (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))))‖ ^ 2 =
      2 * ‖hammingSliceMu B m (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r)‖ ^ 2 +
        2 * ‖hammingSliceMu B (m - 1) (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r))‖ ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  set A : ℂ := hammingSliceMu B m (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r)
  set C : ℂ := addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) *
      hammingSliceMu B (m - 1) (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
        ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r))
  have hite : ∀ (c : ℂ), (if m = 0 then (0 : ℂ) else c) = c := fun c => by simp [hm0]
  have h1 : hammingSliceMu (B + 1) m r = A + C := by
    rw [hammingSliceMu_succ, hite]
  have hcast_half := castHom_two_pow_self B
  have h2 : hammingSliceMu (B + 1) m (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1)))) = A - C := by
    rw [hammingSliceMu_succ, hite]
    have hc1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1)))) =
        ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r := by
      rw [map_add, hcast_half, add_zero]
    have hc2 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          ((3 : ZMod (2 ^ (B + 1)))⁻¹ * (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))))) =
        ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) := by
      rw [map_mul, map_add, hcast_half, add_zero, ← map_mul]
    have hneg_phase : addCharB (B + 1)
          (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1)))))) =
        -addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) := by
      have harg : -((3 : ZMod (2 ^ (B + 1)))⁻¹ * (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))))) =
          -((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) +
            (-(((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))) * (3 : ZMod (2 ^ (B + 1)))⁻¹)) := by ring
      rw [harg, odd_mul_half_zmod B ((3 : ZMod (2 ^ (B + 1)))⁻¹) (inv_three_isUnit_two_pow (B + 1)),
        neg_half_zmod_eq, addCharB_add_half]
    rw [hc1, hc2, hneg_phase]
    dsimp [A, C]
    ring
  rw [h1, h2]
  have hpar : ‖A + C‖ ^ 2 + ‖A - C‖ ^ 2 = 2 * ‖A‖ ^ 2 + 2 * ‖C‖ ^ 2 := by
    have h := parallelogram_law_with_norm ℝ A C
    linarith
  rw [hpar]
  have hnC : ‖C‖ ^ 2 =
      ‖hammingSliceMu B (m - 1) (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
        ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r))‖ ^ 2 := by
    dsimp [C]
    rw [norm_mul, norm_addCharB, one_mul]
  rw [hnC]

private lemma sum_range_two_pow_split_half (B : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range (2 ^ (B + 1)), f r) =
      ∑ r ∈ Finset.range (2 ^ B), (f r + f (r + 2 ^ B)) := by
  have h2B : 2 ^ (B + 1) = 2 ^ B + 2 ^ B := by rw [pow_succ']; ring
  rw [h2B, Finset.sum_range_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun r _ => by rw [add_comm])

private lemma sum_range_two_mul (k : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range (2 * k), f r) =
      (∑ u ∈ Finset.range k, f (2 * u)) + ∑ u ∈ Finset.range k, f (2 * u + 1) := by
  induction k with
  | zero => simp
  | succ k' ih =>
      rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ring

private lemma sum_range_two_pow_split_parity (B : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range (2 ^ (B + 1)), f r) =
      (∑ u ∈ Finset.range (2 ^ B), f (2 * u)) +
        ∑ u ∈ Finset.range (2 ^ B), f (2 * u + 1) := by
  rw [pow_succ']
  exact sum_range_two_mul (2 ^ B) f

private lemma sum_range_inv_three_perm (B : ℕ) (g : ZMod (2 ^ B) → ℝ) :
    (∑ r ∈ Finset.range (2 ^ B), g ((3 : ZMod (2 ^ B))⁻¹ * (r : ZMod (2 ^ B)))) =
      ∑ r ∈ Finset.range (2 ^ B), g (r : ZMod (2 ^ B)) := by
  have : NeZero (2 ^ B) := ⟨Nat.pos_iff_ne_zero.mp (by positivity)⟩
  refine Finset.sum_bij (fun r _ => ((3 : ZMod (2 ^ B))⁻¹ * (r : ZMod (2 ^ B))).val)
    (fun _ _ => Finset.mem_range.mpr (ZMod.val_lt _))
    (fun r₁ hr₁ r₂ hr₂ h => ?_) (fun s hs => ?_) (fun r _ => by rw [ZMod.natCast_zmod_val])
  · have hmod : (3 : ZMod (2 ^ B))⁻¹ * (r₁ : ZMod (2 ^ B)) =
        (3 : ZMod (2 ^ B))⁻¹ * (r₂ : ZMod (2 ^ B)) := by
      rw [← ZMod.natCast_zmod_val ((3 : ZMod (2 ^ B))⁻¹ * (r₁ : ZMod (2 ^ B))),
        ← ZMod.natCast_zmod_val ((3 : ZMod (2 ^ B))⁻¹ * (r₂ : ZMod (2 ^ B))), h]
    have hmul := congrArg (fun t => (3 : ZMod (2 ^ B)) * t) hmod
    have hc1 : (3 : ZMod (2 ^ B)) * ((3 : ZMod (2 ^ B))⁻¹ * (r₁ : ZMod (2 ^ B))) =
        (r₁ : ZMod (2 ^ B)) := by
      rw [← mul_assoc, three_mul_inv_zmod, one_mul]
    have hc2 : (3 : ZMod (2 ^ B)) * ((3 : ZMod (2 ^ B))⁻¹ * (r₂ : ZMod (2 ^ B))) =
        (r₂ : ZMod (2 ^ B)) := by
      rw [← mul_assoc, three_mul_inv_zmod, one_mul]
    rw [hc1, hc2] at hmul
    have hval := congrArg ZMod.val hmul
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Finset.mem_range.mp hr₁),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hr₂)] at hval
    exact hval
  · refine ⟨((3 : ZMod (2 ^ B)) * (s : ZMod (2 ^ B))).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_comm (3 : ZMod (2 ^ B))⁻¹, three_mul_inv_zmod,
      one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hs)]

/-- **Exact Closed-Form Full-Spectrum `L^2` Energy:**
For all `B` and `p`, `∑_{r < 2^B} ‖μ_B(r)‖^2 = (2 * (p^2 + (1 - p)^2))^B`. -/
theorem muTwoAdic_all_shell_l2_sum_eq (p : ℝ) (B : ℕ) :
    (∑ r ∈ Finset.range (2 ^ B), ‖muTwoAdic p B (r : ZMod (2 ^ B))‖ ^ 2) =
      ((2 : ℝ) * (p ^ 2 + (1 - p) ^ 2)) ^ B := by
  induction B with
  | zero =>
      simp only [pow_zero, Finset.range_one, Finset.sum_singleton]
      have h0 : ((0 : ℕ) : ZMod (2 ^ 0)) = 0 := by simp
      rw [h0, muTwoAdic_zero]
      simp
  | succ B' ih =>
      rw [sum_range_two_pow_split_half]
      have htwin : (∑ r ∈ Finset.range (2 ^ B'),
          (‖muTwoAdic p (B' + 1) (r : ZMod (2 ^ (B' + 1)))‖ ^ 2 +
            ‖muTwoAdic p (B' + 1) ((r + 2 ^ B' : ℕ) : ZMod (2 ^ (B' + 1)))‖ ^ 2)) =
          ∑ r ∈ Finset.range (2 ^ B'),
            (2 * (1 - p) ^ 2 * ‖muTwoAdic p B' (r : ZMod (2 ^ B'))‖ ^ 2 +
              2 * p ^ 2 * ‖muTwoAdic p B' ((3 : ZMod (2 ^ B'))⁻¹ * (r : ZMod (2 ^ B')))‖ ^ 2) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hpar := muTwoAdic_twin_parallelogram p B' (r : ZMod (2 ^ (B' + 1)))
        have hc1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B')) (ZMod (2 ^ B'))
            (r : ZMod (2 ^ (B' + 1))) = (r : ZMod (2 ^ B')) := by simp
        have hc2 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B')) (ZMod (2 ^ B'))
            ((3 : ZMod (2 ^ (B' + 1)))⁻¹ * (r : ZMod (2 ^ (B' + 1)))) =
            (3 : ZMod (2 ^ B'))⁻¹ * (r : ZMod (2 ^ B')) := by
          rw [map_mul, castHom_three_inv, map_natCast]
        rw [Nat.cast_add, hpar, hc1, hc2]
      rw [htwin, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hperm := sum_range_inv_three_perm B' (fun z => ‖muTwoAdic p B' z‖ ^ 2)
      rw [hperm, ih, pow_succ ((2 : ℝ) * (p ^ 2 + (1 - p) ^ 2)) B']
      ring

/-- Normalised full-spectrum `L^2` energy `(1 / 2^B) * ∑_{r < 2^B} ‖μ_B(r)‖^2 = (p^2 + (1-p)^2)^B`. -/
theorem muTwoAdic_all_shell_l2_eq (p : ℝ) (B : ℕ) :
    (1 / (2 ^ B : ℝ)) * (∑ r ∈ Finset.range (2 ^ B), ‖muTwoAdic p B (r : ZMod (2 ^ B))‖ ^ 2) =
      (p ^ 2 + (1 - p) ^ 2) ^ B := by
  rw [muTwoAdic_all_shell_l2_sum_eq, mul_pow]
  have h2B : ((2 : ℝ) ^ B) ≠ 0 := by positivity
  field_simp [h2B]

/-- **Exact Closed-Form Odd-Shell `L^2` Energy:**
For every `B ≥ 1` and `p`,
`(1 / 2^(B-1)) * ∑_{u < 2^(B-1)} ‖μ_B(2*u + 1)‖^2 = (2*p - 1)^2 * (p^2 + (1 - p)^2)^(B - 1)`. -/
theorem muTwoAdic_odd_shell_l2_eq (p : ℝ) {B : ℕ} (hB : 1 ≤ B) :
    (1 / (2 ^ (B - 1) : ℝ)) *
        (∑ u ∈ Finset.range (2 ^ (B - 1)), ‖muTwoAdic p B ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 2) =
      (2 * p - 1) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ (B - 1) := by
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  rw [show B' + 1 - 1 = B' by omega]
  have hsplit := sum_range_two_pow_split_parity B'
    (fun r => ‖muTwoAdic p (B' + 1) (r : ZMod (2 ^ (B' + 1)))‖ ^ 2)
  have heven : (∑ u ∈ Finset.range (2 ^ B'),
        ‖muTwoAdic p (B' + 1) ((2 * u : ℕ) : ZMod (2 ^ (B' + 1)))‖ ^ 2) =
      ∑ u ∈ Finset.range (2 ^ B'), ‖muTwoAdic p B' (u : ZMod (2 ^ B'))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [muTwoAdic_mul_two]
  have hodd_sum : (∑ u ∈ Finset.range (2 ^ B'),
        ‖muTwoAdic p (B' + 1) ((2 * u + 1 : ℕ) : ZMod (2 ^ (B' + 1)))‖ ^ 2) =
      (2 : ℝ) ^ B' * (2 * p - 1) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ B' := by
    have hall := muTwoAdic_all_shell_l2_sum_eq p (B' + 1)
    have hallB := muTwoAdic_all_shell_l2_sum_eq p B'
    rw [hsplit, heven, hallB] at hall
    rw [pow_succ ((2 : ℝ) * (p ^ 2 + (1 - p) ^ 2)) B', mul_pow] at hall
    have hcalc : (∑ u ∈ Finset.range (2 ^ B'),
          ‖muTwoAdic p (B' + 1) ((2 * u + 1 : ℕ) : ZMod (2 ^ (B' + 1)))‖ ^ 2) =
        ((2 : ℝ) ^ B' * (p ^ 2 + (1 - p) ^ 2) ^ B') * (2 * (p ^ 2 + (1 - p) ^ 2)) -
          (2 : ℝ) ^ B' * (p ^ 2 + (1 - p) ^ 2) ^ B' := by
      linarith
    rw [hcalc]
    ring
  rw [hodd_sum]
  have h2B : ((2 : ℝ) ^ B') ≠ 0 := by positivity
  field_simp [h2B]

/-- **Exact Complex Convexity `L^2` Deficit:**
`‖(1 - p)*z₀ + p*z₁‖^2 = (1 - p)*‖z₀‖^2 + p*‖z₁‖^2 - p*(1 - p)*‖z₀ - z₁‖^2`. -/
theorem complex_convex_l2_deficit (p : ℝ) (z₀ z₁ : ℂ) :
    ‖((1 - p : ℝ) : ℂ) * z₀ + ((p : ℝ) : ℂ) * z₁‖ ^ 2 =
      (1 - p) * ‖z₀‖ ^ 2 + p * ‖z₁‖ ^ 2 - p * (1 - p) * ‖z₀ - z₁‖ ^ 2 := by
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hn, hn, hn, hn]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  ring

/-- **Minkowski `ℓ^2` Window Reduction:**
For any frequency window `S : Finset α` and `0 ≤ p ≤ 1`,
`√(∑_{r ∈ S} ‖(1 - p)*z₀ r + p*z₁ r‖^2) ≤ (1 - p)*√(∑_{r ∈ S} ‖z₀ r‖^2) + p*√(∑_{r ∈ S} ‖z₁ r‖^2)`. -/
theorem muTwoAdic_minkowski_window_le {α : Type*} (S : Finset α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z₀ z₁ : α → ℂ) :
    Real.sqrt (∑ r ∈ S, ‖((1 - p : ℝ) : ℂ) * z₀ r + ((p : ℝ) : ℂ) * z₁ r‖ ^ 2) ≤
      (1 - p) * Real.sqrt (∑ r ∈ S, ‖z₀ r‖ ^ 2) +
        p * Real.sqrt (∑ r ∈ S, ‖z₁ r‖ ^ 2) := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hB_nn : 0 ≤ ∑ r ∈ S, ‖z₀ r‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC_nn : 0 ≤ ∑ r ∈ S, ‖z₁ r‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR_nn : 0 ≤ (1 - p) * Real.sqrt (∑ r ∈ S, ‖z₀ r‖ ^ 2) +
      p * Real.sqrt (∑ r ∈ S, ‖z₁ r‖ ^ 2) := by positivity
  rw [Real.sqrt_le_left hR_nn]
  have hpt : (∑ r ∈ S, ‖((1 - p : ℝ) : ℂ) * z₀ r + ((p : ℝ) : ℂ) * z₁ r‖ ^ 2) ≤
      ∑ r ∈ S, ((1 - p) * ‖z₀ r‖ + p * ‖z₁ r‖) ^ 2 := by
    refine Finset.sum_le_sum fun r _ => ?_
    have htri : ‖((1 - p : ℝ) : ℂ) * z₀ r + ((p : ℝ) : ℂ) * z₁ r‖ ≤
        (1 - p) * ‖z₀ r‖ + p * ‖z₁ r‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hq0, Real.norm_of_nonneg hp0]
    exact sq_le_sq' (by linarith [norm_nonneg (((1 - p : ℝ) : ℂ) * z₀ r + ((p : ℝ) : ℂ) * z₁ r)]) htri
  have hexp : (∑ r ∈ S, ((1 - p) * ‖z₀ r‖ + p * ‖z₁ r‖) ^ 2) =
      (1 - p) ^ 2 * (∑ r ∈ S, ‖z₀ r‖ ^ 2) +
        2 * (1 - p) * p * (∑ r ∈ S, ‖z₀ r‖ * ‖z₁ r‖) +
        p ^ 2 * (∑ r ∈ S, ‖z₁ r‖ ^ 2) := by
    have hterm : ∀ r : α, ((1 - p) * ‖z₀ r‖ + p * ‖z₁ r‖) ^ 2 =
        (1 - p) ^ 2 * ‖z₀ r‖ ^ 2 + 2 * (1 - p) * p * (‖z₀ r‖ * ‖z₁ r‖) + p ^ 2 * ‖z₁ r‖ ^ 2 := by
      intro r; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq S (fun r => ‖z₀ r‖) (fun r => ‖z₁ r‖)
  have hcs : ∑ r ∈ S, ‖z₀ r‖ * ‖z₁ r‖ ≤
      Real.sqrt (∑ r ∈ S, ‖z₀ r‖ ^ 2) * Real.sqrt (∑ r ∈ S, ‖z₁ r‖ ^ 2) := by
    rw [← Real.sqrt_mul hB_nn]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hrhs : ((1 - p) * Real.sqrt (∑ r ∈ S, ‖z₀ r‖ ^ 2) +
        p * Real.sqrt (∑ r ∈ S, ‖z₁ r‖ ^ 2)) ^ 2 =
      (1 - p) ^ 2 * (∑ r ∈ S, ‖z₀ r‖ ^ 2) +
        2 * (1 - p) * p * (Real.sqrt (∑ r ∈ S, ‖z₀ r‖ ^ 2) * Real.sqrt (∑ r ∈ S, ‖z₁ r‖ ^ 2)) +
        p ^ 2 * (∑ r ∈ S, ‖z₁ r‖ ^ 2) := by
    calc ((1 - p) * Real.sqrt (∑ r ∈ S, ‖z₀ r‖ ^ 2) +
          p * Real.sqrt (∑ r ∈ S, ‖z₁ r‖ ^ 2)) ^ 2
        = (1 - p) ^ 2 * (Real.sqrt (∑ r ∈ S, ‖z₀ r‖ ^ 2)) ^ 2 +
            2 * (1 - p) * p *
              (Real.sqrt (∑ r ∈ S, ‖z₀ r‖ ^ 2) * Real.sqrt (∑ r ∈ S, ‖z₁ r‖ ^ 2)) +
            p ^ 2 * (Real.sqrt (∑ r ∈ S, ‖z₁ r‖ ^ 2)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hB_nn, Real.sq_sqrt hC_nn]
  nlinarith [mul_nonneg hq0 hp0]

end

end CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase

-- APAF Bioinformatics | TwoAdicFourierTransferAndOddShellBase.lean | Approved | 2026-12-26
