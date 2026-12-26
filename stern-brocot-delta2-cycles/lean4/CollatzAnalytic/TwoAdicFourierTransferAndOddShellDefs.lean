/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase

/-!
# Exact 2-Adic Fourier Transfer Operator Definitions (`#592` Base 1A)

Extracted foundational definitions and character lemmas for
`CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase` (same namespace for exact API parity):
`ZMod (2 ^ B)` invertibility, additive characters `addCharB`, `extWord`/`consWord`, `zPreimage`,
`equivCons`, `muTwoAdic`, and `hammingSliceMu`.
-/

namespace CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase

/-! ## 1. ZMod (2 ^ B) Invertibility & Additive Characters -/

lemma coprime_three_two_pow (B : ℕ) : Nat.Coprime 3 (2 ^ B) :=
  Nat.Coprime.pow_right B (by decide)

lemma three_mul_inv_zmod (B : ℕ) :
    (3 : ZMod (2 ^ B)) * (3 : ZMod (2 ^ B))⁻¹ = 1 := by
  simpa using ZMod.coe_mul_inv_eq_one 3 (coprime_three_two_pow B)

lemma three_pow_mul_inv_zmod (B m : ℕ) :
    (3 : ZMod (2 ^ B)) ^ m * ((3 : ZMod (2 ^ B)) ^ m)⁻¹ = 1 := by
  have h := ZMod.coe_mul_inv_eq_one (3 ^ m) ((coprime_three_two_pow B).pow_left m)
  simpa [Nat.cast_pow] using h

lemma inv_three_isUnit_two_pow (B : ℕ) : IsUnit ((3 : ZMod (2 ^ B))⁻¹) :=
  ⟨⟨(3 : ZMod (2 ^ B))⁻¹, (3 : ZMod (2 ^ B)),
    by rw [mul_comm]; exact three_mul_inv_zmod B, three_mul_inv_zmod B⟩, rfl⟩

lemma zmod_inv_three_mul_left_cancel {B : ℕ} {x y : ZMod (2 ^ B)}
    (h : (3 : ZMod (2 ^ B)) * x = (3 : ZMod (2 ^ B)) * y) : x = y := by
  have hinv := congrArg (fun t => (3 : ZMod (2 ^ B))⁻¹ * t) h
  have h1 : (3 : ZMod (2 ^ B))⁻¹ * ((3 : ZMod (2 ^ B)) * x) = x := by
    rw [← mul_assoc, mul_comm (3 : ZMod (2 ^ B))⁻¹, three_mul_inv_zmod, one_mul]
  have h2 : (3 : ZMod (2 ^ B))⁻¹ * ((3 : ZMod (2 ^ B)) * y) = y := by
    rw [← mul_assoc, mul_comm (3 : ZMod (2 ^ B))⁻¹, three_mul_inv_zmod, one_mul]
  rwa [h1, h2] at hinv

lemma zmod_inv_three_pow_mul_left_cancel {B m : ℕ} {x y : ZMod (2 ^ B)}
    (h : (3 : ZMod (2 ^ B)) ^ m * x = (3 : ZMod (2 ^ B)) ^ m * y) : x = y := by
  have hinv := congrArg (fun t => ((3 : ZMod (2 ^ B)) ^ m)⁻¹ * t) h
  have h1 : ((3 : ZMod (2 ^ B)) ^ m)⁻¹ * ((3 : ZMod (2 ^ B)) ^ m * x) = x := by
    rw [← mul_assoc, mul_comm ((3 : ZMod (2 ^ B)) ^ m)⁻¹, three_pow_mul_inv_zmod, one_mul]
  have h2 : ((3 : ZMod (2 ^ B)) ^ m)⁻¹ * ((3 : ZMod (2 ^ B)) ^ m * y) = y := by
    rw [← mul_assoc, mul_comm ((3 : ZMod (2 ^ B)) ^ m)⁻¹, three_pow_mul_inv_zmod, one_mul]
  rwa [h1, h2] at hinv

/-- Primitive `2^B`-th root-of-unity phase on `ℕ`. -/
def e2Pow (B n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) / ((2 ^ B : ℕ) : ℂ)))

lemma e2Pow_add (B n₁ n₂ : ℕ) :
    e2Pow B (n₁ + n₂) = e2Pow B n₁ * e2Pow B n₂ := by
  unfold e2Pow
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e2Pow_mul_two_pow_add (B k m : ℕ) :
    e2Pow B (k * 2 ^ B + m) = e2Pow B m := by
  unfold e2Pow
  have h2B_ne : ((2 ^ B : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have harg : 2 * Real.pi * Complex.I * (((k * 2 ^ B + m : ℕ) : ℂ) / ((2 ^ B : ℕ) : ℂ)) =
      (k : ℂ) * (2 * Real.pi * Complex.I) +
        2 * Real.pi * Complex.I * ((m : ℂ) / ((2 ^ B : ℕ) : ℂ)) := by
    push_cast
    field_simp [h2B_ne]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

/-- Exact `ZMod (2 ^ B)` additive character `e(x / 2^B)`. -/
def addCharB (B : ℕ) (x : ZMod (2 ^ B)) : ℂ :=
  e2Pow B x.val

lemma addCharB_zero (B : ℕ) : addCharB B 0 = 1 := by
  simp [addCharB, e2Pow]

lemma addCharB_natCast (B n : ℕ) :
    addCharB B (n : ZMod (2 ^ B)) = e2Pow B n := by
  have : NeZero (2 ^ B) := ⟨Nat.pos_iff_ne_zero.mp (by positivity)⟩
  unfold addCharB
  rw [ZMod.val_natCast]
  have hdiv : n / 2 ^ B * 2 ^ B + n % 2 ^ B = n := Nat.div_add_mod' n (2 ^ B)
  conv_rhs => rw [← hdiv]
  exact (e2Pow_mul_two_pow_add B (n / 2 ^ B) (n % 2 ^ B)).symm

lemma addCharB_add (B : ℕ) (x y : ZMod (2 ^ B)) :
    addCharB B (x + y) = addCharB B x * addCharB B y := by
  have hxy : ((x.val + y.val : ℕ) : ZMod (2 ^ B)) = x + y := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hxy, addCharB_natCast, e2Pow_add]
  simp only [addCharB]

lemma norm_addCharB (B : ℕ) (x : ZMod (2 ^ B)) : ‖addCharB B x‖ = 1 := by
  unfold addCharB e2Pow
  have harg : 2 * Real.pi * Complex.I * ((x.val : ℂ) / ((2 ^ B : ℕ) : ℂ)) =
      (((2 * Real.pi * ((x.val : ℝ) / ((2 ^ B : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma addCharB_add_half (B : ℕ) (x : ZMod (2 ^ (B + 1))) :
    addCharB (B + 1) (x + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1)))) = -addCharB (B + 1) x := by
  rw [addCharB_add, addCharB_natCast]
  have he : e2Pow (B + 1) (2 ^ B) = -1 := by
    unfold e2Pow
    have h2B_ne : ((2 ^ B : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have harg : 2 * Real.pi * Complex.I * (((2 ^ B : ℕ) : ℂ) / ((2 ^ (B + 1) : ℕ) : ℂ)) =
        Real.pi * Complex.I := by
      have hp : ((2 ^ (B + 1) : ℕ) : ℂ) = 2 * ((2 ^ B : ℕ) : ℂ) := by
        rw [pow_succ']
        push_cast
        ring
      rw [hp]
      field_simp [h2B_ne]
    rw [harg, Complex.exp_pi_mul_I]
  rw [he, mul_neg_one]

lemma addCharB_cast_two_mul (B : ℕ) (r : ZMod (2 ^ (B + 1))) (z : ZMod (2 ^ B)) :
    addCharB (B + 1) ((2 : ZMod (2 ^ (B + 1))) * r * ((z.val : ℕ) : ZMod (2 ^ (B + 1)))) =
      addCharB B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r * z) := by
  have hL : ((2 * (r.val * z.val) : ℕ) : ZMod (2 ^ (B + 1))) =
      (2 : ZMod (2 ^ (B + 1))) * r * ((z.val : ℕ) : ZMod (2 ^ (B + 1))) := by
    push_cast
    rw [ZMod.natCast_zmod_val, mul_assoc]
  have hR : ((r.val * z.val : ℕ) : ZMod (2 ^ B)) =
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r * z := by
    have hcast : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r =
        (r.val : ZMod (2 ^ B)) := by
      have hvr : (r.val : ZMod (2 ^ (B + 1))) = r := ZMod.natCast_zmod_val r
      conv_lhs => rw [← hvr]
      simp
    rw [hcast]
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [← hL, ← hR, addCharB_natCast, addCharB_natCast]
  unfold e2Pow
  congr 1
  have hp : ((2 ^ (B + 1) : ℕ) : ℂ) = 2 * ((2 ^ B : ℕ) : ℂ) := by
    rw [pow_succ']
    push_cast
    ring
  have h2B_ne : ((2 ^ B : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [hp]
  push_cast
  field_simp [h2B_ne]

lemma castHom_three_inv (B : ℕ) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) ((3 : ZMod (2 ^ (B + 1)))⁻¹) =
      (3 : ZMod (2 ^ B))⁻¹ := by
  have hmul : (3 : ZMod (2 ^ B)) *
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) ((3 : ZMod (2 ^ (B + 1)))⁻¹) = 1 := by
    have h3 : (3 : ZMod (2 ^ B)) =
        ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) (3 : ZMod (2 ^ (B + 1))) :=
      (map_ofNat _ 3).symm
    rw [h3, ← map_mul, three_mul_inv_zmod, map_one]
  have heq : (3 : ZMod (2 ^ B)) *
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) ((3 : ZMod (2 ^ (B + 1)))⁻¹) =
      (3 : ZMod (2 ^ B)) * (3 : ZMod (2 ^ B))⁻¹ := by
    rw [hmul, three_mul_inv_zmod]
  exact zmod_inv_three_mul_left_cancel heq

lemma castHom_two_pow_self (B : ℕ) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
      ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))) = 0 := by
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

lemma odd_mul_half_zmod (B : ℕ) (c : ZMod (2 ^ (B + 1)))
    (hc : IsUnit c) :
    ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))) * c = ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))) := by
  have hunit := ZMod.isUnit_iff_coprime c.val (2 ^ (B + 1))
  have hcop : Nat.Coprime c.val (2 ^ (B + 1)) := by
    rw [← hunit, ZMod.natCast_zmod_val]
    exact hc
  have hodd : c.val % 2 = 1 := by
    have h2 : Nat.Coprime c.val 2 := hcop.coprime_dvd_right (dvd_pow_self 2 (by omega))
    have hnot2 : ¬ 2 ∣ c.val := by
      intro hd
      have : 2 ∣ Nat.gcd c.val 2 := Nat.dvd_gcd hd dvd_rfl
      rw [h2.gcd_eq_one] at this
      omega
    omega
  have hval : c.val = 2 * (c.val / 2) + 1 := by omega
  have hmul : ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))) * c =
      ((2 ^ B * c.val : ℕ) : ZMod (2 ^ (B + 1))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    push_cast; rfl
  rw [hmul]
  have heq : 2 ^ B * c.val = (c.val / 2) * 2 ^ (B + 1) + 2 ^ B := by
    calc 2 ^ B * c.val = 2 ^ B * (2 * (c.val / 2) + 1) := congrArg (2 ^ B * ·) hval
      _ = (c.val / 2) * (2 * 2 ^ B) + 2 ^ B := by ring
      _ = (c.val / 2) * 2 ^ (B + 1) + 2 ^ B := by rw [← pow_succ']
  rw [heq]
  have hzero : (((c.val / 2) * 2 ^ (B + 1) : ℕ) : ZMod (2 ^ (B + 1))) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact dvd_mul_left _ _
  rw [Nat.cast_add, hzero, zero_add]

lemma neg_half_zmod_eq (B : ℕ) :
    -((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))) = ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))) := by
  refine eq_neg_of_add_eq_zero_left ?_ |>.symm
  have hsum : ((2 ^ B + 2 ^ B : ℕ) : ZMod (2 ^ (B + 1))) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, pow_succ']
    exact ⟨1, by ring⟩
  simpa [Nat.cast_add] using hsum

/-! ## 2. Preimage Coordinate, Cons Equivalence, & Exact 1-Step Transfer Operator -/

/-- Extend a `Fin B → Bool` word by `false` beyond index `B`. -/
def extWord (B : ℕ) (w : Fin B → Bool) : ℕ → Bool :=
  fun i => if h : i < B then w ⟨i, h⟩ else false

/-- Prepend bit `b` at index `0` to `w : Fin B → Bool`. -/
def consWord {B : ℕ} (b : Bool) (w : Fin B → Bool) : Fin (B + 1) → Bool :=
  Fin.cases b w

/-- Popcount of `w : Fin B → Bool`. -/
def finOnes (B : ℕ) (w : Fin B → Bool) : ℕ :=
  onesTotal B (extWord B w)

/-- Cycle numerator `C(w)` of `w : Fin B → Bool`. -/
def finWordC (B : ℕ) (w : Fin B → Bool) : ℕ :=
  wordC B (extWord B w)

lemma finOnes_le (B : ℕ) (w : Fin B → Bool) : finOnes B w ≤ B := by
  unfold finOnes onesTotal
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma extWord_cons_zero {B : ℕ} (b : Bool) (w : Fin B → Bool) :
    extWord (B + 1) (consWord b w) 0 = b := by
  simp [extWord, consWord]

lemma extWord_cons_shift {B : ℕ} (b : Bool) (w : Fin B → Bool) :
    (fun i => extWord (B + 1) (consWord b w) (i + 1)) = extWord B w := by
  funext i
  by_cases hi : i < B
  · have hi1 : i + 1 < B + 1 := by omega
    simp only [extWord, hi, hi1, ↓reduceDIte, consWord]
    rfl
  · have hi1 : ¬ (i + 1 < B + 1) := by omega
    simp [extWord, hi, hi1]

lemma finOnes_cons {B : ℕ} (b : Bool) (w : Fin B → Bool) :
    finOnes (B + 1) (consWord b w) = (if b then 1 else 0) + finOnes B w := by
  unfold finOnes
  rw [onesTotal_tail_shift, extWord_cons_zero, extWord_cons_shift]

lemma finWordC_cons {B : ℕ} (b : Bool) (w : Fin B → Bool) :
    finWordC (B + 1) (consWord b w) =
      (if b then 3 ^ finOnes B w else 0) + 2 * finWordC B w := by
  unfold finWordC finOnes
  rw [wordC_tail_shift, extWord_cons_zero, extWord_cons_shift]

/-- Exact 2-adic preimage coordinate `z_B(w) = -C_B(w) * 3^{-ones(w)}` in `ZMod (2 ^ B)`. -/
def zPreimage (B : ℕ) (w : Fin B → Bool) : ZMod (2 ^ B) :=
  -((finWordC B w : ℕ) : ZMod (2 ^ B)) * ((3 : ZMod (2 ^ B)) ^ finOnes B w)⁻¹

lemma three_pow_mul_zPreimage (B : ℕ) (w : Fin B → Bool) :
    (3 : ZMod (2 ^ B)) ^ finOnes B w * zPreimage B w = -((finWordC B w : ℕ) : ZMod (2 ^ B)) := by
  unfold zPreimage
  calc (3 : ZMod (2 ^ B)) ^ finOnes B w *
        (-((finWordC B w : ℕ) : ZMod (2 ^ B)) * ((3 : ZMod (2 ^ B)) ^ finOnes B w)⁻¹)
      = -((finWordC B w : ℕ) : ZMod (2 ^ B)) *
          ((3 : ZMod (2 ^ B)) ^ finOnes B w * ((3 : ZMod (2 ^ B)) ^ finOnes B w)⁻¹) := by ring
    _ = -((finWordC B w : ℕ) : ZMod (2 ^ B)) := by rw [three_pow_mul_inv_zmod, mul_one]

private lemma two_mul_val_zPreimage_eq (B : ℕ) (w : Fin B → Bool) :
    (3 : ZMod (2 ^ (B + 1))) ^ finOnes B w *
        ((2 : ZMod (2 ^ (B + 1))) * ((zPreimage B w).val : ZMod (2 ^ (B + 1)))) =
      -(2 : ZMod (2 ^ (B + 1))) * ((finWordC B w : ℕ) : ZMod (2 ^ (B + 1))) := by
  have hzB : ((3 ^ finOnes B w * (zPreimage B w).val + finWordC B w : ℕ) : ZMod (2 ^ B)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, three_pow_mul_zPreimage, neg_add_cancel]
  rw [ZMod.natCast_eq_zero_iff] at hzB
  have hdvd : 2 ^ (B + 1) ∣ 2 * (3 ^ finOnes B w * (zPreimage B w).val + finWordC B w) := by
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left 2 hzB
  rw [← ZMod.natCast_eq_zero_iff] at hdvd
  have hcast : ((2 * (3 ^ finOnes B w * (zPreimage B w).val + finWordC B w) : ℕ) :
        ZMod (2 ^ (B + 1))) =
      (3 : ZMod (2 ^ (B + 1))) ^ finOnes B w *
        ((2 : ZMod (2 ^ (B + 1))) * ((zPreimage B w).val : ZMod (2 ^ (B + 1)))) +
        (2 : ZMod (2 ^ (B + 1))) * ((finWordC B w : ℕ) : ZMod (2 ^ (B + 1))) := by
    push_cast
    ring
  rw [hcast] at hdvd
  exact eq_neg_of_add_eq_zero_left hdvd |>.trans (by ring)

lemma zPreimage_cons_false (B : ℕ) (w : Fin B → Bool) :
    zPreimage (B + 1) (consWord false w) =
      (2 : ZMod (2 ^ (B + 1))) * ((zPreimage B w).val : ZMod (2 ^ (B + 1))) := by
  refine zmod_inv_three_pow_mul_left_cancel (m := finOnes B w) ?_
  have hones : finOnes (B + 1) (consWord false w) = finOnes B w := by
    simp [finOnes_cons]
  have hwc : finWordC (B + 1) (consWord false w) = 2 * finWordC B w := by
    simp [finWordC_cons]
  calc (3 : ZMod (2 ^ (B + 1))) ^ finOnes B w * zPreimage (B + 1) (consWord false w)
      = (3 : ZMod (2 ^ (B + 1))) ^ finOnes (B + 1) (consWord false w) *
          zPreimage (B + 1) (consWord false w) := by rw [hones]
    _ = -((finWordC (B + 1) (consWord false w) : ℕ) : ZMod (2 ^ (B + 1))) :=
          three_pow_mul_zPreimage (B + 1) (consWord false w)
    _ = -(2 : ZMod (2 ^ (B + 1))) * ((finWordC B w : ℕ) : ZMod (2 ^ (B + 1))) := by
          rw [hwc]; push_cast; ring
    _ = (3 : ZMod (2 ^ (B + 1))) ^ finOnes B w *
          ((2 : ZMod (2 ^ (B + 1))) * ((zPreimage B w).val : ZMod (2 ^ (B + 1)))) :=
          (two_mul_val_zPreimage_eq B w).symm

lemma zPreimage_cons_true (B : ℕ) (w : Fin B → Bool) :
    zPreimage (B + 1) (consWord true w) =
      (3 : ZMod (2 ^ (B + 1)))⁻¹ *
        ((2 : ZMod (2 ^ (B + 1))) * ((zPreimage B w).val : ZMod (2 ^ (B + 1))) - 1) := by
  refine zmod_inv_three_pow_mul_left_cancel (m := 1 + finOnes B w) ?_
  have hones : finOnes (B + 1) (consWord true w) = 1 + finOnes B w := by
    simp [finOnes_cons]
  have hwc : finWordC (B + 1) (consWord true w) = 3 ^ finOnes B w + 2 * finWordC B w := by
    simp [finWordC_cons]
  have hL : (3 : ZMod (2 ^ (B + 1))) ^ (1 + finOnes B w) * zPreimage (B + 1) (consWord true w) =
      -((3 : ZMod (2 ^ (B + 1))) ^ finOnes B w +
        (2 : ZMod (2 ^ (B + 1))) * ((finWordC B w : ℕ) : ZMod (2 ^ (B + 1)))) := by
    rw [← hones, three_pow_mul_zPreimage, hwc]
    push_cast
    ring
  have hR : (3 : ZMod (2 ^ (B + 1))) ^ (1 + finOnes B w) *
      ((3 : ZMod (2 ^ (B + 1)))⁻¹ *
        ((2 : ZMod (2 ^ (B + 1))) * ((zPreimage B w).val : ZMod (2 ^ (B + 1))) - 1)) =
      -((3 : ZMod (2 ^ (B + 1))) ^ finOnes B w +
        (2 : ZMod (2 ^ (B + 1))) * ((finWordC B w : ℕ) : ZMod (2 ^ (B + 1)))) := by
    have h3 : (3 : ZMod (2 ^ (B + 1))) ^ (1 + finOnes B w) * (3 : ZMod (2 ^ (B + 1)))⁻¹ =
        (3 : ZMod (2 ^ (B + 1))) ^ finOnes B w := by
      calc (3 : ZMod (2 ^ (B + 1))) ^ (1 + finOnes B w) * (3 : ZMod (2 ^ (B + 1)))⁻¹
          = (3 : ZMod (2 ^ (B + 1))) ^ finOnes B w *
              ((3 : ZMod (2 ^ (B + 1))) * (3 : ZMod (2 ^ (B + 1)))⁻¹) := by rw [pow_add, pow_one]; ring
        _ = (3 : ZMod (2 ^ (B + 1))) ^ finOnes B w := by rw [three_mul_inv_zmod, mul_one]
    calc (3 : ZMod (2 ^ (B + 1))) ^ (1 + finOnes B w) *
          ((3 : ZMod (2 ^ (B + 1)))⁻¹ *
            ((2 : ZMod (2 ^ (B + 1))) * ((zPreimage B w).val : ZMod (2 ^ (B + 1))) - 1))
        = (3 : ZMod (2 ^ (B + 1))) ^ finOnes B w *
            ((2 : ZMod (2 ^ (B + 1))) * ((zPreimage B w).val : ZMod (2 ^ (B + 1))) - 1) := by
            rw [← mul_assoc, h3]
      _ = (3 : ZMod (2 ^ (B + 1))) ^ finOnes B w *
            ((2 : ZMod (2 ^ (B + 1))) * ((zPreimage B w).val : ZMod (2 ^ (B + 1)))) -
            (3 : ZMod (2 ^ (B + 1))) ^ finOnes B w := by ring
      _ = -(2 : ZMod (2 ^ (B + 1))) * ((finWordC B w : ℕ) : ZMod (2 ^ (B + 1))) -
            (3 : ZMod (2 ^ (B + 1))) ^ finOnes B w := by rw [two_mul_val_zPreimage_eq]
      _ = -((3 : ZMod (2 ^ (B + 1))) ^ finOnes B w +
            (2 : ZMod (2 ^ (B + 1))) * ((finWordC B w : ℕ) : ZMod (2 ^ (B + 1)))) := by ring
  rw [hL, hR]

/-- Equivalence splitting `Fin (B + 1) → Bool` into head bit `b : Bool` and tail `w : Fin B → Bool`. -/
def equivCons (B : ℕ) : Bool × (Fin B → Bool) ≃ (Fin (B + 1) → Bool) where
  toFun bw := consWord bw.1 bw.2
  invFun w := (w 0, fun i => w i.succ)
  left_inv bw := by
    ext <;> simp [consWord]
  right_inv w := by
    ext i
    cases i using Fin.cases with
    | zero => simp [consWord]
    | succ j => simp [consWord]

lemma sum_fin_succ_bool {B : ℕ} (f : (Fin (B + 1) → Bool) → ℂ) :
    (∑ w : Fin (B + 1) → Bool, f w) =
      (∑ x : Fin B → Bool, f (consWord false x)) +
        (∑ x : Fin B → Bool, f (consWord true x)) := by
  rw [← Equiv.sum_comp (equivCons B), Fintype.sum_prod_type, Fintype.sum_bool]
  dsimp [equivCons]
  rw [add_comm]

/-- Cramér-tilted 2-adic preimage Fourier transform `μ_B(r) = E_{Bern(p)^B}[e(r z_B(w) / 2^B)]`. -/
def muTwoAdic (p : ℝ) (B : ℕ) (r : ZMod (2 ^ B)) : ℂ :=
  ∑ w : Fin B → Bool,
    ((p ^ finOnes B w * (1 - p) ^ (B - finOnes B w) : ℝ) : ℂ) *
      addCharB B (r * zPreimage B w)

/-- Unnormalised fixed-popcount Hamming-slice 2-adic Fourier sum `S_{B,m}(r)`. -/
def hammingSliceMu (B m : ℕ) (r : ZMod (2 ^ B)) : ℂ :=
  ∑ w : Fin B → Bool, if finOnes B w = m then addCharB B (r * zPreimage B w) else 0

@[simp] lemma muTwoAdic_zero (p : ℝ) (r : ZMod (2 ^ 0)) : muTwoAdic p 0 r = 1 := by
  unfold muTwoAdic
  have h0 : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i => i.elim0} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i
    exact i.elim0
  rw [h0, Finset.sum_singleton]
  have ho : finOnes 0 (fun i => i.elim0) = 0 := by simp [finOnes, onesTotal]
  have hw : finWordC 0 (fun i => i.elim0) = 0 := by simp [finWordC, wordC]
  have hz : zPreimage 0 (fun i => i.elim0) = 0 := by simp [zPreimage, hw]
  rw [ho, hz, mul_zero, addCharB_zero]
  simp

end

end CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase

-- APAF Bioinformatics | TwoAdicFourierTransferAndOddShellDefs.lean | Approved | 2026-12-26
