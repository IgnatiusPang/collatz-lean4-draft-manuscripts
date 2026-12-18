/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.OddQuotientRunPairAndExponentialHorizonUpwardExitCore
import CollatzAnalytic.StrictBallotThreeAdicFiberCollapseAndCollisionPinchCore

/-!
# Three-Block Zero-Wrap Bohr Buffer, Injective Lifting, Slab Collinearity, & Linear Zero-Run Evacuation (`#584`)

Formalises the four unconditional (`0`-premise) structural theorems from the Wall 1 Core Attack
(`WALL1_CORE_ATTACK_PLAN_20261218.md`), bypassing `DE-0208` and `DE-0209`:

1. **`3`-Block Carry-Free `3`-Adic Convolution, Zero-Wrap Buffer Annihilation, & `100 <-> 001` Witness:**
   Splits `concat3NatWord B₁ B₂ u v w` carry-free in `ZMod (3 ^ (a₁ + a₂ + a₃))`; proves that
   when the middle block buffer satisfies `2^(B₃ + k) * 3^a₁ ≤ 3^m₁` (`k < B₂`), every small
   frequency lift `0 < |η_tilde| < 3^a₁` misses every approximation remainder `|ξ| < 2^k`
   (`¬ 3^m₁ ∣ 2^(B₃ + k) * η_tilde - ξ`, eliminating `DE-0209` `2`-block resonances); and
   certifies the universal `100 <-> 001` equal-weight prefix-merge collision (`DE-0208` algebra)
   contrasted against `#577`'s strict-ballot `m ≤ 14` injectivity.
2. **Exact Injective `(q, r)` Depth-`d` Fourier Lifting Map:**
   Proves `(q, r) ↦ 2^k * q - 3^d * r` is non-zero and strictly injective on
   `Finset.Ico 1 (3^d) ×ˢ Finset.Ico 1 (2^k)` via `Nat.Coprime (2^k) (3^d)`.
3. **`2D`-Lattice Quiet-Slab Collinearity Theorem (`#581` Upgrade, Zero Ridout):**
   Every pair of `#581` `1/26` quiet-slab solutions `(u₁, ξ₁), (u₂, ξ₂)` with
   `3^(J + 1) ∣ 2^r * u_i - ξ_i`, `26 * |u_i| < 3^(j_a + 1)`, `|ξ_i| ≤ 2^(2 * k)`, and
   `2^(2 * k) < 13 * 3^(J - j_a)` satisfies exact integer collinearity `u₁ * ξ₂ = u₂ * ξ₁`.
4. **Universal `∀ k` Exponential-in-`k` Horizon Ceiling & Linear-in-`B` Zero-Run Floor:**
   Establishes the exact inductive altitude law `y_{S_j} + 1 ≤ 2 ^ ((B + 1) * α^(j + 1))`
   (`α = log 3 / log 2`) and horizon cap `S k ≤ (B + 2) * (α^(k + 1) - 1) / (α - 1)` for all `k`,
   recovering `#582`'s `k ≤ 4` `< 21 * B` exclusion (`6 ≤ B`) via `3^17 < 2^27`, and proving
   that every upward-exit witness on `#583`'s exponential horizon `⌊c₀ * 2^(B/10)⌋` must undergo
   at least `Ω(B)` zero-runs (`(1 / 20) * B ≤ k` for `B ≥ B_lin`).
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

/-! ## 4. Universal `∀ k` Exponential Horizon Ceiling & Linear-in-`B` Zero-Run Evacuation -/

private lemma iterShortcut_pos_of_pos {x₀ : ℕ} (hx : 1 ≤ x₀) (t : ℕ) : 1 ≤ iterShortcut t x₀ := by
  induction t with
  | zero => exact hx
  | succ t ih =>
      rw [iterShortcut_succ_right, shortcutStep]
      split_ifs <;> omega

private lemma iterShortcut_zero_run_eq {x₀ a b : ℕ}
    (hzero : ∀ j : ℕ, a ≤ j → j < b → (iterShortcut j x₀ % 2 == 1) = false) (hab : a ≤ b) :
    2 ^ (b - a) * iterShortcut b x₀ = iterShortcut a x₀ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  rw [Nat.add_sub_cancel_left]
  induction r with
  | zero => simp
  | succ r ih =>
      have h_ev : iterShortcut (a + r) x₀ % 2 = 0 := by
        have hf := hzero (a + r) (by omega) (by omega)
        simp only [beq_eq_false_iff_ne, ne_eq] at hf
        omega
      have hstep : 2 * iterShortcut (a + (r + 1)) x₀ = iterShortcut (a + r) x₀ := by
        rw [← Nat.add_assoc, iterShortcut_succ_right, shortcutStep]
        split_ifs
        omega
      have ih' := ih (fun j hj1 hj2 => hzero j hj1 (by omega))
      calc 2 ^ (r + 1) * iterShortcut (a + (r + 1)) x₀
          = 2 ^ r * (2 * iterShortcut (a + (r + 1)) x₀) := by rw [pow_succ]; ring
        _ = 2 ^ r * iterShortcut (a + r) x₀ := by rw [hstep]
        _ = iterShortcut a x₀ := ih'

private lemma iterShortcut_one_run_eq {x₀ a b : ℕ}
    (hone : ∀ j : ℕ, a ≤ j → j < b → (iterShortcut j x₀ % 2 == 1) = true) (hab : a ≤ b) :
    2 ^ (b - a) * (iterShortcut b x₀ + 1) = 3 ^ (b - a) * (iterShortcut a x₀ + 1) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  rw [Nat.add_sub_cancel_left]
  induction u with
  | zero => simp
  | succ u ih =>
      have h_odd : iterShortcut (a + u) x₀ % 2 = 1 := by
        have ht := hone (a + u) (by omega) (by omega)
        simpa using ht
      have hstep : 2 * (iterShortcut (a + (u + 1)) x₀ + 1) = 3 * (iterShortcut (a + u) x₀ + 1) := by
        rw [← Nat.add_assoc, iterShortcut_succ_right, shortcutStep]
        simp [h_odd]
        omega
      have ih' := ih (fun j hj1 hj2 => hone j hj1 (by omega))
      calc 2 ^ (u + 1) * (iterShortcut (a + (u + 1)) x₀ + 1)
          = 2 ^ u * (2 * (iterShortcut (a + (u + 1)) x₀ + 1)) := by rw [pow_succ]; ring
        _ = 2 ^ u * (3 * (iterShortcut (a + u) x₀ + 1)) := by rw [hstep]
        _ = 3 * (2 ^ u * (iterShortcut (a + u) x₀ + 1)) := by ring
        _ = 3 * (3 ^ u * (iterShortcut a x₀ + 1)) := by rw [ih']
        _ = 3 ^ (u + 1) * (iterShortcut a x₀ + 1) := by rw [pow_succ']; ring

private lemma one_run_rpow_step_le {y₀ y₁ u : ℕ} (hy₀ : 1 ≤ y₀)
    (heq : 2 ^ u * (y₁ + 1) = 3 ^ u * (y₀ + 1)) :
    2 ^ u ≤ y₀ + 1 ∧
      ((y₁ + 1 : ℕ) : ℝ) ≤ ((y₀ + 1 : ℕ) : ℝ) ^ (Real.log 3 / Real.log 2) := by
  have hdvd : 2 ^ u ∣ 3 ^ u * (y₀ + 1) := ⟨y₁ + 1, heq.symm⟩
  have hcop : Nat.Coprime (2 ^ u) (3 ^ u) := Nat.Coprime.pow u u (by decide : Nat.Coprime 2 3)
  have hdvd_y : 2 ^ u ∣ y₀ + 1 := hcop.dvd_of_dvd_mul_left hdvd
  have hpow_le : 2 ^ u ≤ y₀ + 1 := Nat.le_of_dvd (by omega) hdvd_y
  refine ⟨hpow_le, ?_⟩
  set Y : ℝ := ((y₀ + 1 : ℕ) : ℝ)
  set Z : ℝ := ((y₁ + 1 : ℕ) : ℝ)
  set α : ℝ := Real.log 3 / Real.log 2
  have hY_ge2 : (2 : ℝ) ≤ Y := by dsimp [Y]; exact_mod_cast (by omega : 2 ≤ y₀ + 1)
  have hY_pos : 0 < Y := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_gt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hpow_r : (2 : ℝ) ^ u ≤ Y := by dsimp [Y]; exact_mod_cast hpow_le
  have hlog_pow : (u : ℝ) * Real.log 2 ≤ Real.log Y := by
    have hl := Real.log_le_log (by positivity) hpow_r
    simpa [Real.log_pow] using hl
  have hu_le_div : (u : ℝ) ≤ Real.log Y / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hlog_pow
  have hdiff_pos : 0 ≤ Real.log 3 - Real.log 2 := sub_nonneg.mpr (le_of_lt hlog3_gt)
  have hlog_eq : (u : ℝ) * (Real.log 3 - Real.log 2) + Real.log Y ≤ α * Real.log Y := by
    have hmul := mul_le_mul_of_nonneg_right hu_le_div hdiff_pos
    have hid : (Real.log Y / Real.log 2) * (Real.log 3 - Real.log 2) + Real.log Y =
        α * Real.log Y := by
      dsimp [α]; field_simp [hlog2_pos.ne']; ring
    linarith
  have heq_r : (2 : ℝ) ^ u * Z = (3 : ℝ) ^ u * Y := by dsimp [Y, Z]; exact_mod_cast heq
  have hZ_eq : Z = Real.exp ((u : ℝ) * (Real.log 3 - Real.log 2) + Real.log Y) := by
    have h2p : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
    rw [Real.exp_add, Real.exp_log hY_pos, mul_sub, Real.exp_sub,
      mul_comm (u : ℝ) (Real.log 3), Real.exp_mul, Real.exp_log (by norm_num),
      mul_comm (u : ℝ) (Real.log 2), Real.exp_mul, Real.exp_log (by norm_num),
      Real.rpow_natCast, Real.rpow_natCast]
    field_simp [h2p.ne']
    linarith [heq_r]
  have hY_rpow : Y ^ α = Real.exp (α * Real.log Y) := by
    rw [Real.rpow_def_of_pos hY_pos, mul_comm]
  rw [hZ_eq, hY_rpow]
  exact Real.exp_le_exp.mpr hlog_eq

/-- **Universal `∀ k` Inductive Run-Chain Altitude & Geometric Horizon Ceiling:**
On any trajectory `1 ≤ x₀ < 2^(B + 1)` decomposed into alternating `0`-runs `[S (j - 1), H j)` and
`1`-runs `[H j, S j)` (`j ≤ k`), for `α = log 3 / log 2`:
1. `S 0 ≤ B + 1` and `((iterShortcut (S j) x₀ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((B + 1 : ℝ) * α ^ (j + 1))`.
2. `(S (j + 1) - S j : ℝ) ≤ 1 + (B + 1) * α ^ (j + 1)` for every `j < k`.
3. `(S k : ℝ) ≤ (B + 2) * (α ^ (k + 1) - 1) / (α - 1)` for every `k : ℕ`. -/
theorem universal_k_run_chain_altitude_and_horizon_ceiling
    {B x₀ k : ℕ} (hx_lo : 1 ≤ x₀) (hx_hi : x₀ < 2 ^ (B + 1))
    (H S : ℕ → ℕ)
    (hHS : ∀ j ≤ k, H j ≤ S j)
    (hSH : ∀ j < k, S j ≤ H (j + 1))
    (hz0 : ∀ t : ℕ, t < H 0 → (iterShortcut t x₀ % 2 == 1) = false)
    (hone : ∀ j ≤ k, ∀ t : ℕ, H j ≤ t → t < S j → (iterShortcut t x₀ % 2 == 1) = true)
    (hzero : ∀ j < k, ∀ t : ℕ, S j ≤ t → t < H (j + 1) → (iterShortcut t x₀ % 2 == 1) = false) :
    S 0 < B + 2 ∧
    (∀ j ≤ k, ((iterShortcut (S j) x₀ + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((B + 1 : ℝ) * (Real.log 3 / Real.log 2) ^ (j + 1))) ∧
    (∀ j < k, ((S (j + 1) - S j : ℕ) : ℝ) ≤
      1 + (B + 1 : ℝ) * (Real.log 3 / Real.log 2) ^ (j + 1)) ∧
    ((S k : ℝ) ≤ ((B + 2 : ℝ)) * ((Real.log 3 / Real.log 2) ^ (k + 1) - 1) /
      (Real.log 3 / Real.log 2 - 1)) := by
  set α : ℝ := Real.log 3 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_gt1 : 1 < α := by
    rw [one_lt_div hlog2_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hS0_le : S 0 ≤ B + 1 := by
    have hz_eq : 2 ^ H 0 * iterShortcut (H 0) x₀ = x₀ := by
      simpa [iterShortcut] using iterShortcut_zero_run_eq (x₀ := x₀) (a := 0) (b := H 0)
        (fun t _ ht => hz0 t ht) (Nat.zero_le _)
    have h1_eq := iterShortcut_one_run_eq (x₀ := x₀) (a := H 0) (b := S 0)
      (hone 0 (Nat.zero_le k)) (hHS 0 (Nat.zero_le k))
    have hyH0_pos : 1 ≤ iterShortcut (H 0) x₀ := iterShortcut_pos_of_pos hx_lo (H 0)
    have hpow1 := (one_run_rpow_step_le hyH0_pos h1_eq).1
    have hcomb : 2 ^ (H 0 + (S 0 - H 0)) ≤ x₀ + 2 ^ (H 0) := by
      rw [pow_add]
      calc 2 ^ (H 0) * 2 ^ (S 0 - H 0)
          ≤ 2 ^ (H 0) * (iterShortcut (H 0) x₀ + 1) := Nat.mul_le_mul_left _ hpow1
        _ = 2 ^ (H 0) * iterShortcut (H 0) x₀ + 2 ^ (H 0) := by ring
        _ = x₀ + 2 ^ (H 0) := congr_arg (· + 2 ^ (H 0)) hz_eq
    have hH0_lt : 2 ^ (H 0) ≤ x₀ := by
      calc 2 ^ (H 0) ≤ 2 ^ (H 0) * iterShortcut (H 0) x₀ :=
            Nat.le_mul_of_pos_right _ hyH0_pos
        _ = x₀ := hz_eq
    have hS0_pow : 2 ^ (S 0) < 2 ^ (B + 2) := by
      have hS0_rew : H 0 + (S 0 - H 0) = S 0 := Nat.add_sub_cancel' (hHS 0 (Nat.zero_le k))
      rw [hS0_rew] at hcomb
      have h2b2 : 2 ^ (B + 2) = 2 ^ (B + 1) + 2 ^ (B + 1) := by
        rw [show B + 2 = (B + 1) + 1 by ring, pow_succ']; omega
      omega
    have hexp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hS0_pow
    omega
  have halt : ∀ j ≤ k, ((iterShortcut (S j) x₀ + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((B + 1 : ℝ) * α ^ (j + 1)) := by
    intro j hj
    induction j with
    | zero =>
        have hz_eq : 2 ^ H 0 * iterShortcut (H 0) x₀ = x₀ := by
          simpa [iterShortcut] using iterShortcut_zero_run_eq (x₀ := x₀) (a := 0) (b := H 0)
            (fun t _ ht => hz0 t ht) (Nat.zero_le _)
        have h1_eq := iterShortcut_one_run_eq (x₀ := x₀) (a := H 0) (b := S 0)
          (hone 0 (Nat.zero_le k)) (hHS 0 (Nat.zero_le k))
        have hyH0_pos : 1 ≤ iterShortcut (H 0) x₀ := iterShortcut_pos_of_pos hx_lo (H 0)
        have hrp := (one_run_rpow_step_le hyH0_pos h1_eq).2
        have hH0_le : iterShortcut (H 0) x₀ ≤ x₀ := by
          have h1 : 1 ≤ 2 ^ (H 0) := Nat.one_le_pow (H 0) 2 (by decide)
          have := Nat.le_mul_of_pos_left (iterShortcut (H 0) x₀) h1
          omega
        have h2B1 : ((iterShortcut (H 0) x₀ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (B + 1 : ℝ) := by
          have : iterShortcut (H 0) x₀ + 1 ≤ 2 ^ (B + 1) := by omega
          exact_mod_cast (by simpa [Real.rpow_natCast] using this)
        have hpow := Real.rpow_le_rpow (by positivity) h2B1 (by linarith : 0 ≤ α)
        refine hrp.trans (hpow.trans_eq ?_)
        rw [← Real.rpow_mul (by norm_num), pow_one]
    | succ j ih =>
        have ih' := ih (by omega)
        have hSHj := hSH j (by omega)
        have hHSj := hHS (j + 1) hj
        have hz_eq := iterShortcut_zero_run_eq (x₀ := x₀) (a := S j) (b := H (j + 1))
          (hzero j (by omega)) hSHj
        have h1_eq := iterShortcut_one_run_eq (x₀ := x₀) (a := H (j + 1)) (b := S (j + 1))
          (hone (j + 1) hj) hHSj
        have hyHj1_pos : 1 ≤ iterShortcut (H (j + 1)) x₀ := iterShortcut_pos_of_pos hx_lo (H (j + 1))
        have hrp := (one_run_rpow_step_le hyHj1_pos h1_eq).2
        have hle_Sj : iterShortcut (H (j + 1)) x₀ ≤ iterShortcut (S j) x₀ := by
          have h1 : 1 ≤ 2 ^ (H (j + 1) - S j) := Nat.one_le_pow _ 2 (by decide)
          have := Nat.le_mul_of_pos_left (iterShortcut (H (j + 1)) x₀) h1
          omega
        have h2_le : ((iterShortcut (H (j + 1)) x₀ + 1 : ℕ) : ℝ) ≤
            ((iterShortcut (S j) x₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : _ ≤ _)
        have hcomb : ((iterShortcut (H (j + 1)) x₀ + 1 : ℕ) : ℝ) ≤
            (2 : ℝ) ^ ((B + 1 : ℝ) * α ^ (j + 1)) := h2_le.trans ih'
        have hpow := Real.rpow_le_rpow (by positivity) hcomb (by linarith : 0 ≤ α)
        refine hrp.trans (hpow.trans_eq ?_)
        rw [← Real.rpow_mul (by norm_num), pow_succ]
        ring_nf
  have hstep_gap : ∀ j < k, ((S (j + 1) - S j : ℕ) : ℝ) ≤
      1 + (B + 1 : ℝ) * α ^ (j + 1) := by
    intro j hj
    have hSHj := hSH j hj
    have hHSj := hHS (j + 1) (by omega)
    have hz_eq := iterShortcut_zero_run_eq (x₀ := x₀) (a := S j) (b := H (j + 1))
      (hzero j hj) hSHj
    have h1_eq := iterShortcut_one_run_eq (x₀ := x₀) (a := H (j + 1)) (b := S (j + 1))
      (hone (j + 1) (by omega)) hHSj
    have hyHj1_pos : 1 ≤ iterShortcut (H (j + 1)) x₀ := iterShortcut_pos_of_pos hx_lo (H (j + 1))
    have hpow1 := (one_run_rpow_step_le hyHj1_pos h1_eq).1
    have h2r_le : 2 ^ (H (j + 1) - S j) ≤ iterShortcut (S j) x₀ := by
      calc 2 ^ (H (j + 1) - S j)
          ≤ 2 ^ (H (j + 1) - S j) * iterShortcut (H (j + 1)) x₀ :=
            Nat.le_mul_of_pos_right _ hyHj1_pos
        _ = iterShortcut (S j) x₀ := hz_eq
    have hcomb : 2 ^ (S (j + 1) - S j) ≤ 2 * (iterShortcut (S j) x₀ + 1) := by
      have hrew : S (j + 1) - S j = (H (j + 1) - S j) + (S (j + 1) - H (j + 1)) := by omega
      rw [hrew, pow_add]
      calc 2 ^ (H (j + 1) - S j) * 2 ^ (S (j + 1) - H (j + 1))
          ≤ 2 ^ (H (j + 1) - S j) * (iterShortcut (H (j + 1)) x₀ + 1) :=
            Nat.mul_le_mul_left _ hpow1
        _ = iterShortcut (S j) x₀ + 2 ^ (H (j + 1) - S j) := by rw [mul_add, mul_one, hz_eq]
        _ ≤ 2 * (iterShortcut (S j) x₀ + 1) := by omega
    have halt_j := halt j (by omega)
    have hcomb_r : (2 : ℝ) ^ (((S (j + 1) - S j : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (1 + (B + 1 : ℝ) * α ^ (j + 1)) := by
      have hc1 : ((2 ^ (S (j + 1) - S j) : ℕ) : ℝ) ≤ 2 * ((iterShortcut (S j) x₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcomb
      have hc2 : 2 * ((iterShortcut (S j) x₀ + 1 : ℕ) : ℝ) ≤
          2 * (2 : ℝ) ^ ((B + 1 : ℝ) * α ^ (j + 1)) := by linarith
      have hc3 : (2 : ℝ) * (2 : ℝ) ^ ((B + 1 : ℝ) * α ^ (j + 1)) =
          (2 : ℝ) ^ (1 + (B + 1 : ℝ) * α ^ (j + 1)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
      have hcast : ((2 ^ (S (j + 1) - S j) : ℕ) : ℝ) = (2 : ℝ) ^ (((S (j + 1) - S j : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]; push_cast; rfl
      linarith
    have hlog := Real.log_le_log (by positivity) hcomb_r
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
    exact le_of_mul_le_mul_right hlog hlog2_pos
  have hSk_bound : ∀ n : ℕ, n ≤ k →
      (S n : ℝ) ≤ (B + 2 : ℝ) * (α ^ (n + 1) - 1) / (α - 1) := by
    intro n hn
    induction n with
    | zero =>
        have hS0_r : (S 0 : ℝ) ≤ (B + 1 : ℝ) := by exact_mod_cast hS0_le
        have hαm1 : 0 < α - 1 := sub_pos.mpr hα_gt1
        rw [pow_one, mul_div_cancel_right₀ _ hαm1.ne']
        linarith
    | succ n ih =>
        have ihn := ih (by omega)
        have hSn_le : S n ≤ S (n + 1) := le_trans (hSH n (by omega)) (hHS (n + 1) hn)
        have hgap_n := hstep_gap n (by omega)
        have hgap_cast : ((S (n + 1) - S n : ℕ) : ℝ) = (S (n + 1) : ℝ) - (S n : ℝ) := by
          rw [Nat.cast_sub hSn_le]
        rw [hgap_cast] at hgap_n
        have hαn_ge1 : 1 ≤ α ^ (n + 1) := one_le_pow₀ (le_of_lt hα_gt1)
        have h1_step : 1 + (B + 1 : ℝ) * α ^ (n + 1) ≤ (B + 2 : ℝ) * α ^ (n + 1) := by
          linarith
        have hαm1 : 0 < α - 1 := sub_pos.mpr hα_gt1
        have hgeo : (B + 2 : ℝ) * (α ^ (n + 1) - 1) / (α - 1) + (B + 2 : ℝ) * α ^ (n + 1) =
            (B + 2 : ℝ) * (α ^ (n + 2) - 1) / (α - 1) := by
          field_simp [hαm1.ne']
          rw [pow_succ]
          ring
        linarith
  exact ⟨by omega, halt, hstep_gap, hSk_bound k le_rfl⟩

/-- **Recovery of `#582` (`k ≤ 4 < 21 * B` for all `B ≥ 6`) via `3 ^ 17 < 2 ^ 27`:**
For any `B ≥ 6` and `k ≤ 4`, the universal geometric horizon ceiling `(B + 2) * (α^(k+1) - 1) / (α - 1)`
is strictly less than `21 * B`, ruling out `k ≤ 4` witnesses at `L = 21 * B` without `k = 4` casework. -/
theorem geometric_horizon_ceiling_recover_k_le_4 {B k : ℕ} (hB : 6 ≤ B) (hk : k ≤ 4) :
    ((B + 2 : ℝ)) * ((Real.log 3 / Real.log 2) ^ (k + 1) - 1) / (Real.log 3 / Real.log 2 - 1) <
      21 * (B : ℝ) := by
  set α : ℝ := Real.log 3 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_gt1 : 1 < α := by
    rw [one_lt_div hlog2_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hα_lt : α < (27 / 17 : ℝ) := by
    rw [div_lt_iff₀ hlog2_pos]
    have hpow : (3 : ℝ) ^ (17 : ℕ) < (2 : ℝ) ^ (27 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hsum_eq : ∀ n : ℕ, (α ^ (n + 1) - 1) / (α - 1) = ∑ j ∈ Finset.range (n + 1), α ^ j := by
    intro n
    have hαm1 : α - 1 ≠ 0 := (sub_pos.mpr hα_gt1).ne'
    rw [div_eq_iff hαm1]
    exact (geom_sum_mul α (n + 1)).symm
  have hsum_le_4 : ∑ j ∈ Finset.range (k + 1), α ^ j ≤ ∑ j ∈ Finset.range 5, α ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun j _ _ => pow_nonneg (by linarith) j)
  have hsum_expand : ∑ j ∈ Finset.range 5, α ^ j = 1 + α + α ^ 2 + α ^ 3 + α ^ 4 := by
    simp [Finset.sum_range_succ]
  have h1 : α < 27 / 17 := hα_lt
  have h2 : α ^ 2 < (27 / 17 : ℝ) ^ 2 := pow_lt_pow_left₀ hα_lt (by linarith) (by decide)
  have h3 : α ^ 3 < (27 / 17 : ℝ) ^ 3 := pow_lt_pow_left₀ hα_lt (by linarith) (by decide)
  have h4 : α ^ 4 < (27 / 17 : ℝ) ^ 4 := pow_lt_pow_left₀ hα_lt (by linarith) (by decide)
  have h_num : (1 : ℝ) + (27 / 17 : ℝ) + (27 / 17 : ℝ) ^ 2 + (27 / 17 : ℝ) ^ 3 +
      (27 / 17 : ℝ) ^ 4 < 1548 / 100 := by norm_num
  have hfrac_lt : (α ^ (k + 1) - 1) / (α - 1) < (1548 / 100 : ℝ) := by
    rw [hsum_eq k]
    linarith [hsum_le_4, hsum_expand, h1, h2, h3, h4, h_num]
  have hB_r : (6 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hBp_pos : (0 : ℝ) < (B + 2 : ℝ) := by linarith
  calc ((B + 2 : ℝ)) * (α ^ (k + 1) - 1) / (α - 1)
      = (B + 2 : ℝ) * ((α ^ (k + 1) - 1) / (α - 1)) := by ring
    _ < (B + 2 : ℝ) * (1548 / 100 : ℝ) := mul_lt_mul_of_pos_left hfrac_lt hBp_pos
    _ ≤ 21 * (B : ℝ) := by linarith

private lemma nat_linear_lt_two_pow_div20 (K : ℕ) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → K * (B + 2) < 2 ^ (B / 20) := by
  have h2m_step : ∀ m : ℕ, 4 ≤ m → 2 * m + 2 < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
        have h2m : 4 ≤ 2 ^ m :=
          le_trans (by decide : 4 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hm)
        rw [pow_succ']
        omega
  set Q := max 4 (K * 40 + 1)
  refine ⟨20 * (2 * Q + 4), fun B hB => ?_⟩
  set q := B / 20
  set m := q / 2
  have hm4 : 4 ≤ m := by omega
  have hQm : Q ≤ m := by omega
  have hq_lt : q + 1 < 2 ^ m := by
    have hm_lt := h2m_step m hm4
    omega
  have hQ_lt : K * 40 + 1 < 2 ^ m := by
    have hQ2 : Q < 2 ^ Q := Nat.lt_two_pow_self
    have hQm2 : 2 ^ Q ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hQm
    omega
  have h2q : 2 ^ m * 2 ^ m ≤ 2 ^ q := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hB_le : B + 2 ≤ 20 * (q + 1) + 2 := by omega
  have hK_prod : K * (B + 2) ≤ (K * 40 + 1) * (q + 1) := by nlinarith
  have hmul_lt : (K * 40 + 1) * (q + 1) < 2 ^ m * 2 ^ m := by
    have ht1 : (K * 40 + 1) * (q + 1) < 2 ^ m * (q + 1) :=
      Nat.mul_lt_mul_of_pos_right hQ_lt (Nat.succ_pos q)
    have ht2 : 2 ^ m * (q + 1) < 2 ^ m * 2 ^ m :=
      Nat.mul_lt_mul_of_pos_left hq_lt (pow_pos (by decide) m)
    exact ht1.trans ht2
  omega

/-- **Linear-in-`B` Zero-Run Floor on `#583`'s Exponential Horizon (`Ω(B)` Zero-Runs Unconditionally):**
There exist explicit universal constants `c₀ > 0` and `B_lin` such that at `#583`'s exponential
horizon `L_exp = ⌊c₀ * 2^(B / 10)⌋`, every upward-exit witness `x₀ ∈ upwardExitFinset B L_exp`
(`B ≥ B_lin`) covering `L_exp ≤ S k` must perform at least `k ≥ B / 20` zero-runs. -/
theorem exponential_upward_exit_forces_linear_zero_runs :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ B_lin : ℕ, ∀ B : ℕ, B_lin ≤ B →
      let L : ℕ := Nat.floor (c₀ * (2 : ℝ) ^ ((B : ℝ) / 10))
      ∀ x₀ ∈ upwardExitFinset B L, ∀ k : ℕ, ∀ H S : ℕ → ℕ,
        (∀ j ≤ k, H j ≤ S j) → (∀ j < k, S j ≤ H (j + 1)) →
        (∀ t : ℕ, t < H 0 → (iterShortcut t x₀ % 2 == 1) = false) →
        (∀ j ≤ k, ∀ t : ℕ, H j ≤ t → t < S j → (iterShortcut t x₀ % 2 == 1) = true) →
        (∀ j < k, ∀ t : ℕ, S j ≤ t → t < H (j + 1) → (iterShortcut t x₀ % 2 == 1) = false) →
        L ≤ S k →
        (B : ℝ) / 20 ≤ (k : ℝ) := by
  obtain ⟨c₀, hc₀_pos, B_exp, h583⟩ :=
    odd_quotient_run_pair_exponential_upward_exit_and_two_block_convolution.2.2.2.1.2
  set K_nat : ℕ := Nat.ceil (8 / c₀) + 1
  obtain ⟨B₀, hB₀⟩ := nat_linear_lt_two_pow_div20 K_nat
  refine ⟨c₀, hc₀_pos, max (max B_exp B₀) 1, fun B hB => ?_⟩
  intro L x₀ hx₀ k H S hHS hSH hz0 hone hzero hL_le_Sk
  have hB_exp : B_exp ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB
  have hB_B0 : B₀ ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hB
  have hB1 : 1 ≤ B := le_trans (le_max_right _ _) hB
  obtain ⟨h21B_lt, _hL_3p, hsub, _hcomp⟩ := h583 B hB_exp
  have hmem := hsub hx₀
  rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hmem
  rcases hmem with ⟨⟨hx_2B, hx_hi⟩, _hw_wit⟩
  have hx_lo : 1 ≤ x₀ := le_trans (Nat.one_le_pow B 2 (by decide)) hx_2B
  have hchain := universal_k_run_chain_altitude_and_horizon_ceiling hx_lo hx_hi H S
    hHS hSH hz0 hone hzero
  set α : ℝ := Real.log 3 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_gt_half : (3 / 2 : ℝ) < α := by
    rw [lt_div_iff₀ hlog2_pos]
    have hpow : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hα_lt_two : α < 2 := by
    rw [div_lt_iff₀ hlog2_pos]
    have hpow : (3 : ℝ) < (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hαm1_gt : (1 / 2 : ℝ) < α - 1 := by linarith
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ L)
  have hc0_le_2L : c₀ * (2 : ℝ) ^ ((B : ℝ) / 10) ≤ 2 * (L : ℝ) := by
    have hlt_floor : c₀ * (2 : ℝ) ^ ((B : ℝ) / 10) < (L : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  have hL_le_Sk_r : (L : ℝ) ≤ (S k : ℝ) := by exact_mod_cast hL_le_Sk
  have hSk_le_r : (S k : ℝ) ≤ (B + 2 : ℝ) * (α ^ (k + 1) - 1) / (α - 1) := hchain.2.2.2
  have hα_pow_lt : α ^ (k + 1) - 1 < (2 : ℝ) ^ (k + 1) := by
    have hp : α ^ (k + 1) < (2 : ℝ) ^ (k + 1) :=
      pow_lt_pow_left₀ hα_lt_two (by linarith) (Nat.succ_ne_zero k)
    linarith
  have hSk_lt_2 : (S k : ℝ) ≤ 4 * (B + 2 : ℝ) * (2 : ℝ) ^ k := by
    have hnum_nn : 0 ≤ α ^ (k + 1) - 1 := by
      have hge1 : 1 ≤ α ^ (k + 1) := one_le_pow₀ (by linarith)
      linarith
    have hdiv_le : (α ^ (k + 1) - 1) / (α - 1) ≤ (2 : ℝ) ^ (k + 1) / (1 / 2 : ℝ) :=
      div_le_div₀ (by positivity) (le_of_lt hα_pow_lt) (by norm_num) (le_of_lt hαm1_gt)
    have hBp_nn : 0 ≤ (B + 2 : ℝ) := by positivity
    calc (S k : ℝ)
        ≤ (B + 2 : ℝ) * ((α ^ (k + 1) - 1) / (α - 1)) := by
          simpa [mul_div_assoc] using hSk_le_r
      _ ≤ (B + 2 : ℝ) * ((2 : ℝ) ^ (k + 1) / (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_le hBp_nn
      _ = 4 * (B + 2 : ℝ) * (2 : ℝ) ^ k := by rw [pow_succ]; ring
  have h2_b10_le : (2 : ℝ) ^ ((B : ℝ) / 10) ≤ (8 / c₀) * (B + 2 : ℝ) * (2 : ℝ) ^ k := by
    have hcomb2 : (2 : ℝ) ^ ((B : ℝ) / 10) ≤ (8 * (B + 2 : ℝ) * (2 : ℝ) ^ k) / c₀ :=
      (le_div_iff₀ hc₀_pos).mpr (by linarith)
    refine hcomb2.trans_eq ?_
    ring
  have hK_bd : (8 / c₀) * (B + 2 : ℝ) < (2 : ℝ) ^ ((B : ℝ) / 20) := by
    have hnat := hB₀ B hB_B0
    have hnat_r : ((K_nat * (B + 2) : ℕ) : ℝ) < ((2 ^ (B / 20) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hK_ge : 8 / c₀ ≤ (K_nat : ℝ) := by
      have hc := Nat.le_ceil (8 / c₀)
      have h1 : (Nat.ceil (8 / c₀) : ℝ) ≤ (K_nat : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (8 / c₀) ≤ K_nat)
      exact hc.trans h1
    have h2div_le : ((2 ^ (B / 20) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((B : ℝ) / 20) := by
      push_cast
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hdiv_r : ((B / 20 : ℕ) : ℝ) * 20 ≤ (B : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self B 20
      linarith
    have hBp_pos : 0 < (B + 2 : ℝ) := by positivity
    calc (8 / c₀) * (B + 2 : ℝ)
        ≤ (K_nat : ℝ) * (B + 2 : ℝ) := mul_le_mul_of_nonneg_right hK_ge hBp_pos.le
      _ < ((2 ^ (B / 20) : ℕ) : ℝ) := by simpa using hnat_r
      _ ≤ (2 : ℝ) ^ ((B : ℝ) / 20) := h2div_le
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpow_comb : (2 : ℝ) ^ ((B : ℝ) / 10) ≤ (2 : ℝ) ^ ((B : ℝ) / 20 + (k : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right hK_bd.le h2k_pos.le
    have h2k_cast : (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
    calc (2 : ℝ) ^ ((B : ℝ) / 10)
        ≤ (8 / c₀) * (B + 2 : ℝ) * (2 : ℝ) ^ k := h2_b10_le
      _ ≤ (2 : ℝ) ^ ((B : ℝ) / 20) * (2 : ℝ) ^ k := hm
      _ = (2 : ℝ) ^ ((B : ℝ) / 20) * (2 : ℝ) ^ (k : ℝ) := by rw [h2k_cast]
      _ = (2 : ℝ) ^ ((B : ℝ) / 20 + (k : ℝ)) := by rw [← Real.rpow_add (by norm_num)]
  have hexp_le := Real.log_le_log (by positivity) hpow_comb
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hexp_le
  have h_lin : (B : ℝ) / 10 ≤ (B : ℝ) / 20 + (k : ℝ) := le_of_mul_le_mul_right hexp_le hlog2_pos
  linarith

/-! ## 5. Packaged Principal Declaration (`#584`) -/

/-- **Principal Declaration `#584`:** Unconditional (`0`-premise) Three-Block Zero-Wrap Bohr Buffer,
Injective `(q, r)` Lifting Map, `2D`-Lattice Quiet-Slab Collinearity, & Universal `∀ k` Linear-in-`B`
Zero-Run Evacuation Theorem:
1. `3`-block carry-free `3`-adic additive splitting in `ZMod (3^(a₁ + a₂ + a₃))`, `k < B₂`
   zero-wrap buffer annihilation of small `|η_tilde| < 3^a₁` Bohr spikes (`DE-0209` fix), and
   the universal `100 <-> 001` equal-weight merge witness (`DE-0208` algebra).
2. Strict injectivity and non-vanishing of `(q, r) ↦ 2^k * q - 3^d * r` on `[1, 3^d) × [1, 2^k)`.
3. Exact `2D`-lattice collinearity `u₁ * ξ₂ = u₂ * ξ₁` for `#581` `1/26` quiet-slab solutions
   whenever `2^(2 * k) < 13 * 3^(J - j_a)` (zero Ridout).
4. Universal `∀ k` inductive run-chain altitude and geometric horizon ceiling recovering `#582`
   (`k ≤ 4 < 21 * B` for `B ≥ 6`) and forcing `k ≥ B / 20 = Ω(B)` zero-runs on `#583`'s
   exponential upward-exit horizon `⌊c₀ * 2^(B / 10)⌋`. -/
theorem three_block_bohr_zero_wrap_lifting_slab_collinearity_and_linear_zero_run_evacuation :
    ((∀ (B₁ B₂ B₃ : ℕ) (u v w : ℕ → Bool),
        onesTotal (B₁ + B₂ + B₃) (concat3NatWord B₁ B₂ u v w) =
          onesTotal B₁ u + onesTotal B₂ v + onesTotal B₃ w ∧
        wordC (B₁ + B₂ + B₃) (concat3NatWord B₁ B₂ u v w) =
          3 ^ (onesTotal B₂ v + onesTotal B₃ w) * wordC B₁ u +
            3 ^ onesTotal B₃ w * 2 ^ B₁ * wordC B₂ v +
            2 ^ (B₁ + B₂) * wordC B₃ w) ∧
      (∀ {B₃ k a₁ m₁ : ℕ} {η_tilde ξ : ℤ},
        0 < |η_tilde| → |η_tilde| < (3 : ℤ) ^ a₁ → |ξ| < (2 : ℤ) ^ k →
        (2 : ℤ) ^ (B₃ + k) * (3 : ℤ) ^ a₁ ≤ (3 : ℤ) ^ m₁ →
        ¬ ((3 : ℤ) ^ m₁ ∣ (2 : ℤ) ^ (B₃ + k) * η_tilde - ξ)) ∧
      (∀ (L : ℕ) (v : ℕ → Bool),
        onesTotal (3 + L) (concatNatWord 3 word100 v) = 1 + onesTotal L v ∧
        onesTotal (3 + L) (concatNatWord 3 word001 v) = 1 + onesTotal L v ∧
        wordC (3 + L) (concatNatWord 3 word001 v) =
          wordC (3 + L) (concatNatWord 3 word100 v) + 3 ^ (1 + onesTotal L v))) ∧
    (∀ (k d : ℕ),
      (∀ q r : ℕ, 1 ≤ q → q < 3 ^ d → 1 ≤ r → r < 2 ^ k →
        (2 : ℤ) ^ k * (q : ℤ) - (3 : ℤ) ^ d * (r : ℤ) ≠ 0) ∧
      Set.InjOn (fun p : ℕ × ℕ => (2 : ℤ) ^ k * (p.1 : ℤ) - (3 : ℤ) ^ d * (p.2 : ℤ))
        (((Finset.Ico 1 (3 ^ d)) ×ˢ (Finset.Ico 1 (2 ^ k)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) ∧
    (∀ {r J j_a k : ℕ}, j_a ≤ J → ∀ {u₁ ξ₁ u₂ ξ₂ : ℤ},
      (3 : ℤ) ^ (J + 1) ∣ (2 : ℤ) ^ r * u₁ - ξ₁ →
      (3 : ℤ) ^ (J + 1) ∣ (2 : ℤ) ^ r * u₂ - ξ₂ →
      26 * |u₁| < (3 : ℤ) ^ (j_a + 1) → 26 * |u₂| < (3 : ℤ) ^ (j_a + 1) →
      |ξ₁| ≤ (2 : ℤ) ^ (2 * k) → |ξ₂| ≤ (2 : ℤ) ^ (2 * k) →
      (2 : ℤ) ^ (2 * k) < 13 * (3 : ℤ) ^ (J - j_a) →
      u₁ * ξ₂ = u₂ * ξ₁) ∧
    ((∀ {B x₀ k : ℕ}, 1 ≤ x₀ → x₀ < 2 ^ (B + 1) → ∀ (H S : ℕ → ℕ),
        (∀ j ≤ k, H j ≤ S j) → (∀ j < k, S j ≤ H (j + 1)) →
        (∀ t : ℕ, t < H 0 → (iterShortcut t x₀ % 2 == 1) = false) →
        (∀ j ≤ k, ∀ t : ℕ, H j ≤ t → t < S j → (iterShortcut t x₀ % 2 == 1) = true) →
        (∀ j < k, ∀ t : ℕ, S j ≤ t → t < H (j + 1) → (iterShortcut t x₀ % 2 == 1) = false) →
        ((S k : ℝ) ≤ ((B + 2 : ℝ)) * ((Real.log 3 / Real.log 2) ^ (k + 1) - 1) /
          (Real.log 3 / Real.log 2 - 1))) ∧
      (∀ {B k : ℕ}, 6 ≤ B → k ≤ 4 →
        ((B + 2 : ℝ)) * ((Real.log 3 / Real.log 2) ^ (k + 1) - 1) /
          (Real.log 3 / Real.log 2 - 1) < 21 * (B : ℝ)) ∧
      (∃ c₀ : ℝ, 0 < c₀ ∧ ∃ B_lin : ℕ, ∀ B : ℕ, B_lin ≤ B →
        let L : ℕ := Nat.floor (c₀ * (2 : ℝ) ^ ((B : ℝ) / 10))
        ∀ x₀ ∈ upwardExitFinset B L, ∀ k : ℕ, ∀ H S : ℕ → ℕ,
          (∀ j ≤ k, H j ≤ S j) → (∀ j < k, S j ≤ H (j + 1)) →
          (∀ t : ℕ, t < H 0 → (iterShortcut t x₀ % 2 == 1) = false) →
          (∀ j ≤ k, ∀ t : ℕ, H j ≤ t → t < S j → (iterShortcut t x₀ % 2 == 1) = true) →
          (∀ j < k, ∀ t : ℕ, S j ≤ t → t < H (j + 1) → (iterShortcut t x₀ % 2 == 1) = false) →
          L ≤ S k →
          (B : ℝ) / 20 ≤ (k : ℝ))) :=
  ⟨⟨fun B₁ B₂ B₃ u v w => ⟨(three_block_carry_free_convolution B₁ B₂ B₃ u v w).1,
      (three_block_carry_free_convolution B₁ B₂ B₃ u v w).2.1⟩,
    fun hη1 hη2 hξ hbuf => three_block_zero_wrap_small_eta_annihilation hη1 hη2 hξ hbuf,
    fun L v => ⟨(unconstrained_prefix_merge_100_001 L v).2.2.2.2.1,
      (unconstrained_prefix_merge_100_001 L v).2.2.2.2.2.1,
      (unconstrained_prefix_merge_100_001 L v).2.2.2.2.2.2.1⟩⟩,
   fourier_lift_qr_pair_inj_and_ne_zero,
   fun {_r _J _j_a _k} hj {_u₁ _ξ₁ _u₂ _ξ₂} hd1 hd2 hu1 hu2 hξ1 hξ2 hgap =>
     bohr_quiet_slab_two_dim_lattice_collinear hj hd1 hd2 hu1 hu2 hξ1 hξ2 hgap,
   ⟨fun hx1 hx2 H S hHS hSH hz0 hone hzero =>
      (universal_k_run_chain_altitude_and_horizon_ceiling hx1 hx2 H S hHS hSH hz0 hone hzero).2.2.2,
    fun hB hk => geometric_horizon_ceiling_recover_k_le_4 hB hk,
    exponential_upward_exit_forces_linear_zero_runs⟩⟩

end CollatzAnalytic.ThreeBlockBohrZeroWrapLiftingAndLinearZeroRunCore

-- APAF Bioinformatics | ThreeBlockBohrZeroWrapLiftingAndLinearZeroRunCore.lean | Approved | 2026-12-18
