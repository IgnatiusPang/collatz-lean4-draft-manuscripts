/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.OddQuotientRunPairAndExponentialHorizonUpwardExitCore
import CollatzAnalytic.StrictBallotThreeAdicFiberCollapseAndCollisionPinchCore

/-!
# Three-Block Zero-Wrap Bohr Buffer, Injective Lifting, & Slab Collinearity (`#584` Base)

Extracted Sections 1 to 3 for `ThreeBlockBohrZeroWrapLiftingAndLinearZeroRunCore` (same namespace
for exact API parity): three-block carry-free convolution, zero-wrap annihilation, `100 <-> 001`
merge witness, injective `(q, r)` lifting map, and 2D lattice quiet-slab collinearity.
-/

namespace CollatzAnalytic.ThreeBlockBohrZeroWrapLiftingAndLinearZeroRunCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.StrictBallotThreeAdicFiberCollapseAndCollisionPinchCore
open CollatzAnalytic.DivergenceUpwardExitFrequentShellCore
open CollatzAnalytic.OddQuotientRunPairAndExponentialHorizonUpwardExitCore

/-! ## 1. Three-Block Carry-Free Convolution, Zero-Wrap Annihilation, & `100 <-> 001` Witness -/

/-- Three-block binary parity word concatenation `u ⧺ v ⧺ w` at cut boundaries `B₁` and `B₁ + B₂`. -/
def concat3NatWord (B₁ B₂ : ℕ) (u v w : ℕ → Bool) : ℕ → Bool :=
  concatNatWord (B₁ + B₂) (concatNatWord B₁ u v) w

private lemma neZero_three_pow_local (M : ℕ) : NeZero (3 ^ M) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 3) M)⟩

private lemma two_pow_mul_inv2_local (M k : ℕ) :
    (2 : ZMod (3 ^ M)) ^ k * (inv2ThreePow M) ^ k = 1 := by
  have : NeZero (3 ^ M) := neZero_three_pow_local M
  have hcop : Nat.Coprime 2 (3 ^ M) := Nat.Coprime.pow_right M (by decide : Nat.Coprime 2 3)
  let u := ZMod.unitOfCoprime 2 hcop
  have hmul1 : (2 : ZMod (3 ^ M)) * inv2ThreePow M = 1 := by
    change (u : ZMod (3 ^ M)) * ((u⁻¹ : (ZMod (3 ^ M))ˣ) : ZMod (3 ^ M)) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [← mul_pow, hmul1, one_pow]

/-- Exact `3`-block `onesTotal`, `wordC`, and carry-free `ZMod (3^(a₁ + a₂ + a₃))` splitting. -/
theorem three_block_carry_free_convolution (B₁ B₂ B₃ : ℕ) (u v w : ℕ → Bool) :
    onesTotal (B₁ + B₂ + B₃) (concat3NatWord B₁ B₂ u v w) =
      onesTotal B₁ u + onesTotal B₂ v + onesTotal B₃ w ∧
    wordC (B₁ + B₂ + B₃) (concat3NatWord B₁ B₂ u v w) =
      3 ^ (onesTotal B₂ v + onesTotal B₃ w) * wordC B₁ u +
        3 ^ onesTotal B₃ w * 2 ^ B₁ * wordC B₂ v +
        2 ^ (B₁ + B₂) * wordC B₃ w ∧
    (let a₁ := onesTotal B₁ u
     let a₂ := onesTotal B₂ v
     let a₃ := onesTotal B₃ w
     let inv := inv2ThreePow (a₁ + a₂ + a₃)
     inv ^ (B₁ + B₂ + B₃) *
         (wordC (B₁ + B₂ + B₃) (concat3NatWord B₁ B₂ u v w) : ZMod (3 ^ (a₁ + a₂ + a₃))) =
       (3 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ (a₂ + a₃) *
           (inv ^ (B₁ + B₂ + B₃) * (wordC B₁ u : ZMod (3 ^ (a₁ + a₂ + a₃)))) +
         (3 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ a₃ *
           (inv ^ (B₂ + B₃) * (wordC B₂ v : ZMod (3 ^ (a₁ + a₂ + a₃)))) +
         inv ^ B₃ * (wordC B₃ w : ZMod (3 ^ (a₁ + a₂ + a₃)))) := by
  have h12 := two_block_carry_free_convolution_and_bohr_grid_inj.1 B₁ B₂ u v
  have h123 := two_block_carry_free_convolution_and_bohr_grid_inj.1 (B₁ + B₂) B₃ (concatNatWord B₁ u v) w
  have ho : onesTotal (B₁ + B₂ + B₃) (concat3NatWord B₁ B₂ u v w) =
      onesTotal B₁ u + onesTotal B₂ v + onesTotal B₃ w := by
    change onesTotal ((B₁ + B₂) + B₃) (concatNatWord (B₁ + B₂) (concatNatWord B₁ u v) w) = _
    rw [h123.1, h12.1]
  have hC : wordC (B₁ + B₂ + B₃) (concat3NatWord B₁ B₂ u v w) =
      3 ^ (onesTotal B₂ v + onesTotal B₃ w) * wordC B₁ u +
        3 ^ onesTotal B₃ w * 2 ^ B₁ * wordC B₂ v +
        2 ^ (B₁ + B₂) * wordC B₃ w := by
    change wordC ((B₁ + B₂) + B₃) (concatNatWord (B₁ + B₂) (concatNatWord B₁ u v) w) = _
    rw [h123.2.1, h12.2.1, pow_add]
    ring
  refine ⟨ho, hC, ?_⟩
  dsimp only
  set a₁ := onesTotal B₁ u
  set a₂ := onesTotal B₂ v
  set a₃ := onesTotal B₃ w
  set inv := inv2ThreePow (a₁ + a₂ + a₃)
  have hcan1 : inv ^ (B₁ + B₂ + B₃) * (2 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ B₁ = inv ^ (B₂ + B₃) := by
    have hadd1 : B₁ + B₂ + B₃ = (B₂ + B₃) + B₁ := by ring
    have hp : inv ^ (B₁ + B₂ + B₃) = inv ^ (B₂ + B₃) * inv ^ B₁ := by
      calc inv ^ (B₁ + B₂ + B₃) = inv ^ ((B₂ + B₃) + B₁) := congrArg (inv ^ ·) hadd1
        _ = inv ^ (B₂ + B₃) * inv ^ B₁ := pow_add inv (B₂ + B₃) B₁
    calc inv ^ (B₁ + B₂ + B₃) * (2 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ B₁
        = inv ^ (B₂ + B₃) * ((2 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ B₁ * inv ^ B₁) := by
            rw [hp]; ring
      _ = inv ^ (B₂ + B₃) := by rw [two_pow_mul_inv2_local, mul_one]
  have hcan2 : inv ^ (B₁ + B₂ + B₃) * (2 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ (B₁ + B₂) = inv ^ B₃ := by
    have hadd2 : B₁ + B₂ + B₃ = B₃ + (B₁ + B₂) := by ring
    have hp : inv ^ (B₁ + B₂ + B₃) = inv ^ B₃ * inv ^ (B₁ + B₂) := by
      calc inv ^ (B₁ + B₂ + B₃) = inv ^ (B₃ + (B₁ + B₂)) := congrArg (inv ^ ·) hadd2
        _ = inv ^ B₃ * inv ^ (B₁ + B₂) := pow_add inv B₃ (B₁ + B₂)
    calc inv ^ (B₁ + B₂ + B₃) * (2 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ (B₁ + B₂)
        = inv ^ B₃ * ((2 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ (B₁ + B₂) * inv ^ (B₁ + B₂)) := by
            rw [hp]; ring
      _ = inv ^ B₃ := by rw [two_pow_mul_inv2_local, mul_one]
  rw [hC]
  push_cast
  calc inv ^ (B₁ + B₂ + B₃) *
        ((3 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ (a₂ + a₃) * (wordC B₁ u : ZMod (3 ^ (a₁ + a₂ + a₃))) +
          (3 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ a₃ * (2 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ B₁ *
            (wordC B₂ v : ZMod (3 ^ (a₁ + a₂ + a₃))) +
          (2 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ (B₁ + B₂) *
            (wordC B₃ w : ZMod (3 ^ (a₁ + a₂ + a₃))))
      = (3 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ (a₂ + a₃) *
            (inv ^ (B₁ + B₂ + B₃) * (wordC B₁ u : ZMod (3 ^ (a₁ + a₂ + a₃)))) +
          (3 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ a₃ *
            ((inv ^ (B₁ + B₂ + B₃) * (2 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ B₁) *
              (wordC B₂ v : ZMod (3 ^ (a₁ + a₂ + a₃)))) +
          (inv ^ (B₁ + B₂ + B₃) * (2 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ (B₁ + B₂)) *
            (wordC B₃ w : ZMod (3 ^ (a₁ + a₂ + a₃))) := by ring
    _ = (3 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ (a₂ + a₃) *
            (inv ^ (B₁ + B₂ + B₃) * (wordC B₁ u : ZMod (3 ^ (a₁ + a₂ + a₃)))) +
          (3 : ZMod (3 ^ (a₁ + a₂ + a₃))) ^ a₃ *
            (inv ^ (B₂ + B₃) * (wordC B₂ v : ZMod (3 ^ (a₁ + a₂ + a₃)))) +
          inv ^ B₃ * (wordC B₃ w : ZMod (3 ^ (a₁ + a₂ + a₃))) := by rw [hcan1, hcan2]

/-- **Zero-Wrap `k < B₂` Buffer Annihilation (`DE-0209` Fix):**
Whenever `2^(B₃ + k) * 3^a₁ ≤ 3^m₁`, no nonzero `|η_tilde| < 3^a₁` can satisfy the `2`-block
small-frequency resonance `(3 : ℤ)^m₁ ∣ 2^(B₃ + k) * η_tilde - ξ` with `|ξ| < 2^k`. -/
theorem three_block_zero_wrap_small_eta_annihilation
    {B₃ k a₁ m₁ : ℕ} {η_tilde ξ : ℤ}
    (hη_pos : 0 < |η_tilde|) (hη_lt : |η_tilde| < (3 : ℤ) ^ a₁)
    (hξ_lt : |ξ| < (2 : ℤ) ^ k)
    (hbuf : (2 : ℤ) ^ (B₃ + k) * (3 : ℤ) ^ a₁ ≤ (3 : ℤ) ^ m₁) :
    ¬ ((3 : ℤ) ^ m₁ ∣ (2 : ℤ) ^ (B₃ + k) * η_tilde - ξ) := by
  intro hdvd
  have h2_le : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (B₃ + k) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hη_ge1 : 1 ≤ |η_tilde| := by omega
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ (B₃ + k) := by positivity
  have hprod_ge : (2 : ℤ) ^ (B₃ + k) ≤ |(2 : ℤ) ^ (B₃ + k) * η_tilde| := by
    rw [abs_mul, abs_of_pos hpow_pos]
    exact le_mul_of_one_le_right (le_of_lt hpow_pos) hη_ge1
  have hne : (2 : ℤ) ^ (B₃ + k) * η_tilde - ξ ≠ 0 := by
    intro h0
    have heq : (2 : ℤ) ^ (B₃ + k) * η_tilde = ξ := sub_eq_zero.mp h0
    have h1 : |(2 : ℤ) ^ (B₃ + k) * η_tilde| = |ξ| := by rw [heq]
    linarith
  have hdvd_abs : (3 : ℤ) ^ m₁ ∣ |(2 : ℤ) ^ (B₃ + k) * η_tilde - ξ| := by
    rcases abs_choice ((2 : ℤ) ^ (B₃ + k) * η_tilde - ξ) with h | h
    · rw [h]; exact hdvd
    · rw [h]; exact hdvd.neg_right
  have hle_abs : (3 : ℤ) ^ m₁ ≤ |(2 : ℤ) ^ (B₃ + k) * η_tilde - ξ| :=
    Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
  have htri : |(2 : ℤ) ^ (B₃ + k) * η_tilde - ξ| ≤
      (2 : ℤ) ^ (B₃ + k) * |η_tilde| + |ξ| := by
    calc |(2 : ℤ) ^ (B₃ + k) * η_tilde - ξ|
        = |(2 : ℤ) ^ (B₃ + k) * η_tilde + -ξ| := by ring_nf
      _ ≤ |(2 : ℤ) ^ (B₃ + k) * η_tilde| + |-ξ| := abs_add_le _ _
      _ = (2 : ℤ) ^ (B₃ + k) * |η_tilde| + |ξ| := by
          rw [abs_mul, abs_of_pos hpow_pos, abs_neg]
  have hupper : (2 : ℤ) ^ (B₃ + k) * |η_tilde| + |ξ| < (2 : ℤ) ^ (B₃ + k) * (3 : ℤ) ^ a₁ := by
    have hη_le : |η_tilde| ≤ (3 : ℤ) ^ a₁ - 1 := by omega
    nlinarith
  linarith

/-- Parity word `100` on length `3`. -/
def word100 : ℕ → Bool := fun t => (t == 0)

/-- Parity word `001` on length `3`. -/
def word001 : ℕ → Bool := fun t => (t == 2)

/-- **Universal `100 <-> 001` Equal-Weight Prefix-Merge Witness (`DE-0208` Algebra):**
For every suffix length `L : ℕ` and suffix word `v : ℕ → Bool`, prepending `word100` vs. `word001`
preserves total odd weight `1 + onesTotal L v` identically while shifting `wordC` by `3^(1 + a)`,
forcing unconditional equal-weight `ZMod (3^(1 + a))` collision on unconstrained `W_{B₁, a₁}`. -/
theorem unconstrained_prefix_merge_100_001 (L : ℕ) (v : ℕ → Bool) :
    onesTotal 3 word100 = 1 ∧ wordC 3 word100 = 1 ∧
    onesTotal 3 word001 = 1 ∧ wordC 3 word001 = 4 ∧
    onesTotal (3 + L) (concatNatWord 3 word100 v) = 1 + onesTotal L v ∧
    onesTotal (3 + L) (concatNatWord 3 word001 v) = 1 + onesTotal L v ∧
    wordC (3 + L) (concatNatWord 3 word001 v) =
      wordC (3 + L) (concatNatWord 3 word100 v) + 3 ^ (1 + onesTotal L v) ∧
    wordC (3 + L) (concatNatWord 3 word001 v) % 3 ^ (1 + onesTotal L v) =
      wordC (3 + L) (concatNatWord 3 word100 v) % 3 ^ (1 + onesTotal L v) := by
  have ho100 : onesTotal 3 word100 = 1 := by decide
  have hC100 : wordC 3 word100 = 1 := by decide
  have ho001 : onesTotal 3 word001 = 1 := by decide
  have hC001 : wordC 3 word001 = 4 := by decide
  have hs100 := two_block_carry_free_convolution_and_bohr_grid_inj.1 3 L word100 v
  have hs001 := two_block_carry_free_convolution_and_bohr_grid_inj.1 3 L word001 v
  have hshift : wordC (3 + L) (concatNatWord 3 word001 v) =
      wordC (3 + L) (concatNatWord 3 word100 v) + 3 ^ (1 + onesTotal L v) := by
    rw [hs001.2.1, hs100.2.1, hC001, hC100, pow_add, pow_one]
    ring
  have hmod : wordC (3 + L) (concatNatWord 3 word001 v) % 3 ^ (1 + onesTotal L v) =
      wordC (3 + L) (concatNatWord 3 word100 v) % 3 ^ (1 + onesTotal L v) := by
    rw [hshift, Nat.add_mod_right]
  refine ⟨ho100, hC100, ho001, hC001, ?_, ?_, hshift, hmod⟩
  · rw [hs100.1, ho100]
  · rw [hs001.1, ho001]

/-! ## 2. Exact Injective `(q, r)` Depth-`d` Fourier Lifting Map -/

/-- **Injective `(q, r)` Depth-`d` Fourier Lifting Map:**
For every `k, d : ℕ`, the lifted frequency `t = 2^k * q - 3^d * r` never vanishes and is
strictly injective over `(q, r) ∈ [1, 3^d) × [1, 2^k)`. -/
theorem fourier_lift_qr_pair_inj_and_ne_zero (k d : ℕ) :
    (∀ q r : ℕ, 1 ≤ q → q < 3 ^ d → 1 ≤ r → r < 2 ^ k →
      (2 : ℤ) ^ k * (q : ℤ) - (3 : ℤ) ^ d * (r : ℤ) ≠ 0) ∧
    Set.InjOn (fun p : ℕ × ℕ => (2 : ℤ) ^ k * (p.1 : ℤ) - (3 : ℤ) ^ d * (p.2 : ℤ))
      (((Finset.Ico 1 (3 ^ d)) ×ˢ (Finset.Ico 1 (2 ^ k)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  have hcop_nat : Nat.Coprime (2 ^ k) (3 ^ d) :=
    Nat.Coprime.pow k d (by decide : Nat.Coprime 2 3)
  have hcop_z : IsCoprime ((2 : ℤ) ^ k) ((3 : ℤ) ^ d) := by
    exact_mod_cast hcop_nat.isCoprime
  constructor
  · intro q r hq1 hqd hr1 hrk h0
    have heq : (2 : ℤ) ^ k * (q : ℤ) = (3 : ℤ) ^ d * (r : ℤ) := sub_eq_zero.mp h0
    have hdvd_lhs : (3 : ℤ) ^ d ∣ (2 : ℤ) ^ k * (q : ℤ) := ⟨(r : ℤ), heq⟩
    have hdvd_q : (3 : ℤ) ^ d ∣ (q : ℤ) := hcop_z.symm.dvd_of_dvd_mul_left hdvd_lhs
    have hq_ge : (3 : ℤ) ^ d ≤ (q : ℤ) := Int.le_of_dvd (by omega) hdvd_q
    have hq_lt : (q : ℤ) < (3 : ℤ) ^ d := by exact_mod_cast hqd
    omega
  · rintro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at h₁ h₂
    have heq2 : (2 : ℤ) ^ k * ((q₁ : ℤ) - (q₂ : ℤ)) = (3 : ℤ) ^ d * ((r₁ : ℤ) - (r₂ : ℤ)) := by
      linarith
    have hdvd_q : (3 : ℤ) ^ d ∣ (q₁ : ℤ) - (q₂ : ℤ) :=
      hcop_z.symm.dvd_of_dvd_mul_left ⟨(r₁ : ℤ) - (r₂ : ℤ), heq2⟩
    have hdvd_r : (2 : ℤ) ^ k ∣ (r₁ : ℤ) - (r₂ : ℤ) :=
      hcop_z.dvd_of_dvd_mul_left ⟨(q₁ : ℤ) - (q₂ : ℤ), heq2.symm⟩
    have hq_zero : (q₁ : ℤ) - (q₂ : ℤ) = 0 := by
      by_contra hnz
      have hdvd_abs : (3 : ℤ) ^ d ∣ |(q₁ : ℤ) - (q₂ : ℤ)| := by
        rcases abs_choice ((q₁ : ℤ) - (q₂ : ℤ)) with h | h <;> rw [h]
        · exact hdvd_q
        · exact hdvd_q.neg_right
      have hle := Int.le_of_dvd (abs_pos.mpr hnz) hdvd_abs
      have hq1_lt : (q₁ : ℤ) < (3 : ℤ) ^ d := by exact_mod_cast h₁.1.2
      have hq2_lt : (q₂ : ℤ) < (3 : ℤ) ^ d := by exact_mod_cast h₂.1.2
      have habs : |(q₁ : ℤ) - (q₂ : ℤ)| < (3 : ℤ) ^ d := by
        rw [abs_lt]
        omega
      omega
    have hr_zero : (r₁ : ℤ) - (r₂ : ℤ) = 0 := by
      by_contra hnz
      have hdvd_abs : (2 : ℤ) ^ k ∣ |(r₁ : ℤ) - (r₂ : ℤ)| := by
        rcases abs_choice ((r₁ : ℤ) - (r₂ : ℤ)) with h | h <;> rw [h]
        · exact hdvd_r
        · exact hdvd_r.neg_right
      have hle := Int.le_of_dvd (abs_pos.mpr hnz) hdvd_abs
      have hr1_lt : (r₁ : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast h₁.2.2
      have hr2_lt : (r₂ : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast h₂.2.2
      have habs : |(r₁ : ℤ) - (r₂ : ℤ)| < (2 : ℤ) ^ k := by
        rw [abs_lt]
        omega
      omega
    ext <;> omega

/-! ## 3. Two-Dimensional Lattice Quiet-Slab Collinearity Theorem (`#581` Upgrade) -/

/-- **`2D`-Lattice `1/26` Quiet-Slab Collinearity Theorem (Zero Ridout):**
Whenever `j_a ≤ J` and `2^(2 * k) < 13 * 3^(J - j_a)`, any two solutions `(u₁, ξ₁), (u₂, ξ₂)`
to `(3 : ℤ)^(J + 1) ∣ 2^r * u_i - ξ_i` inside `26 * |u_i| < 3^(j_a + 1)` and `|ξ_i| ≤ 2^(2 * k)`
are linearly dependent (`u₁ * ξ₂ = u₂ * ξ₁`). -/
theorem bohr_quiet_slab_two_dim_lattice_collinear
    {r J j_a k : ℕ} (hj : j_a ≤ J) {u₁ ξ₁ u₂ ξ₂ : ℤ}
    (hdvd₁ : (3 : ℤ) ^ (J + 1) ∣ (2 : ℤ) ^ r * u₁ - ξ₁)
    (hdvd₂ : (3 : ℤ) ^ (J + 1) ∣ (2 : ℤ) ^ r * u₂ - ξ₂)
    (hu₁ : 26 * |u₁| < (3 : ℤ) ^ (j_a + 1)) (hu₂ : 26 * |u₂| < (3 : ℤ) ^ (j_a + 1))
    (hξ₁ : |ξ₁| ≤ (2 : ℤ) ^ (2 * k)) (hξ₂ : |ξ₂| ≤ (2 : ℤ) ^ (2 * k))
    (hgap : (2 : ℤ) ^ (2 * k) < 13 * (3 : ℤ) ^ (J - j_a)) :
    u₁ * ξ₂ = u₂ * ξ₁ := by
  set Δ : ℤ := u₁ * ξ₂ - u₂ * ξ₁
  have hdvd_neg : (3 : ℤ) ^ (J + 1) ∣ -Δ := by
    have hcomb := dvd_sub (dvd_mul_of_dvd_right hdvd₂ u₁) (dvd_mul_of_dvd_right hdvd₁ u₂)
    have hrew : u₁ * ((2 : ℤ) ^ r * u₂ - ξ₂) - u₂ * ((2 : ℤ) ^ r * u₁ - ξ₁) = -Δ := by
      dsimp [Δ]; ring
    rwa [hrew] at hcomb
  have hdvd_Δ : (3 : ℤ) ^ (J + 1) ∣ Δ := dvd_neg.mp hdvd_neg
  have h26Δ_le : 26 * |Δ| ≤ 26 * (|u₁| * |ξ₂| + |u₂| * |ξ₁|) := by
    have htri : |Δ| ≤ |u₁| * |ξ₂| + |u₂| * |ξ₁| := by
      calc |Δ| = |u₁ * ξ₂ + -(u₂ * ξ₁)| := by dsimp [Δ]; ring_nf
        _ ≤ |u₁ * ξ₂| + |-(u₂ * ξ₁)| := abs_add_le _ _
        _ = |u₁| * |ξ₂| + |u₂| * |ξ₁| := by rw [abs_mul, abs_neg, abs_mul]
    linarith
  have hpow2_pos : (0 : ℤ) < (2 : ℤ) ^ (2 * k) := by positivity
  have ht1 : (26 * |u₁|) * |ξ₂| < (3 : ℤ) ^ (j_a + 1) * (2 : ℤ) ^ (2 * k) := by
    have h1 : 26 * |u₁| ≤ (3 : ℤ) ^ (j_a + 1) - 1 := by omega
    have h_a : (26 * |u₁|) * |ξ₂| ≤ (26 * |u₁|) * (2 : ℤ) ^ (2 * k) :=
      mul_le_mul_of_nonneg_left hξ₂ (by positivity)
    have h_b : (26 * |u₁|) * (2 : ℤ) ^ (2 * k) ≤ ((3 : ℤ) ^ (j_a + 1) - 1) * (2 : ℤ) ^ (2 * k) :=
      mul_le_mul_of_nonneg_right h1 hpow2_pos.le
    linarith
  have ht2 : (26 * |u₂|) * |ξ₁| < (3 : ℤ) ^ (j_a + 1) * (2 : ℤ) ^ (2 * k) := by
    have h1 : 26 * |u₂| ≤ (3 : ℤ) ^ (j_a + 1) - 1 := by omega
    have h_a : (26 * |u₂|) * |ξ₁| ≤ (26 * |u₂|) * (2 : ℤ) ^ (2 * k) :=
      mul_le_mul_of_nonneg_left hξ₁ (by positivity)
    have h_b : (26 * |u₂|) * (2 : ℤ) ^ (2 * k) ≤ ((3 : ℤ) ^ (j_a + 1) - 1) * (2 : ℤ) ^ (2 * k) :=
      mul_le_mul_of_nonneg_right h1 hpow2_pos.le
    linarith
  have h3pos : (0 : ℤ) < (3 : ℤ) ^ (j_a + 1) := by positivity
  have h3mul : (3 : ℤ) ^ (j_a + 1) * (3 : ℤ) ^ (J - j_a) = (3 : ℤ) ^ (J + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hgap_mul : 2 * ((3 : ℤ) ^ (j_a + 1) * (2 : ℤ) ^ (2 * k)) < 26 * (3 : ℤ) ^ (J + 1) := by
    calc 2 * ((3 : ℤ) ^ (j_a + 1) * (2 : ℤ) ^ (2 * k))
        < 2 * ((3 : ℤ) ^ (j_a + 1) * (13 * (3 : ℤ) ^ (J - j_a))) := by
          exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hgap h3pos) (by norm_num)
      _ = 26 * ((3 : ℤ) ^ (j_a + 1) * (3 : ℤ) ^ (J - j_a)) := by ring
      _ = 26 * (3 : ℤ) ^ (J + 1) := by rw [h3mul]
  have hΔ_lt : |Δ| < (3 : ℤ) ^ (J + 1) := by
    have hcomb : 26 * |Δ| < 26 * (3 : ℤ) ^ (J + 1) := by linarith
    omega
  by_contra hne
  have hnz : Δ ≠ 0 := sub_ne_zero.mpr hne
  have hdvd_abs : (3 : ℤ) ^ (J + 1) ∣ |Δ| := by
    rcases abs_choice Δ with h | h <;> rw [h]
    · exact hdvd_Δ
    · exact hdvd_Δ.neg_right
  have hle := Int.le_of_dvd (abs_pos.mpr hnz) hdvd_abs
  linarith

end CollatzAnalytic.ThreeBlockBohrZeroWrapLiftingAndLinearZeroRunCore

-- APAF Bioinformatics | ThreeBlockBohrZeroWrapLiftingBase.lean | Approved | 2026-12-26
