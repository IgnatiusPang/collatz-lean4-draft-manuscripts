/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.TwoSwapCutRotation

/-!
# Bilinear Prefix-Suffix Carry-Quotient Convolution & Centred Additive Energy (`Track 23A`)

Formalises the exact algebraic and physical-space additive-energy framework of Campaign 23 (`Track 23A`):

1. **`bilinear_prefix_suffix_wordC_and_carry_convolution`:**
   For any parity-word cut `K₁ + L` (`shiftWord K₁ w i := w (K₁ + i)`), proves exact `wordC`
   splitting and exact `ZMod (2 ^ L)` carry-quotient convolution between the upper prefix lift
   `α₁ / 2 ^ K₁` and the scaled suffix lift `3⁻¹ ^ A₁ * β₂`, giving exact equivalence for
   landing in `[2 ^ (K₁ + K₂), 2 ^ (K₁ + K₂ + 1))` when `L = K₂ + M`.
2. **`two_pow_filtered_additive_energy_variance_identity`:**
   For any `M ≤ L` and `f : ZMod (2 ^ L) → ℝ`, proves the exact physical-space `2 ^ M`-fibre
   variance identity `∑ s, (r_f(s) - proj(s) / 2 ^ M)^2 = E^+(f) - E^+(π_M f) / 2 ^ M ≥ 0`,
   together with unit-dilation invariance in `(ZMod (2 ^ L))ˣ`.
3. **`bilinear_convolution_centred_energy_bound`:**
   Proves in physical space (zero complex DFT) the exact autocorrelation variance identity
   `∑ s, (conv(s) - M_A M_B / 2^L)^2 = ∑ d, (auto_A(d) - M_A^2 / 2^L)(auto_B(d) - M_B^2 / 2^L)`,
   the excess-energy norm `∑ d, (auto_A(d) - M_A^2 / 2^L)^2 = excAddEnergy L μA`, and the
   exact Hölder-`(2, 4, 4)` dyadic-window discrepancy bound for `L = K₂ + M` (`1 ≤ M`), paired
   with an explicit `> 2 ^ 27` non-vacuity scale witness.
-/

namespace CollatzAnalytic.BilinearCarryConvolutionEnergy

open scoped BigOperators
open Real
open CollatzAnalytic.TwoSwapCutRotation

private instance instNeZeroTwoPow (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Bilinear Prefix-Suffix Carry-Quotient Convolution (`K₁ + L`) -/

/-- Shifted suffix parity word starting at index `K₁`. -/
def shiftWord (K₁ : ℕ) (w : ℕ → Bool) : ℕ → Bool :=
  fun i => w (K₁ + i)

/-- Unit inverse of `3` in `ZMod (2 ^ n)`. -/
noncomputable def inv3ZMod (n : ℕ) : ZMod (2 ^ n) :=
  ((ZMod.unitOfCoprime 3 ((Nat.coprime_two_left.mpr (by decide : Odd 3)).pow n 1).symm)⁻¹ :
    (ZMod (2 ^ n))ˣ)

private lemma three_mul_inv3ZMod (n : ℕ) : (3 : ZMod (2 ^ n)) * inv3ZMod n = 1 := by
  have hcop : Nat.Coprime 3 (2 ^ n) :=
    ((Nat.coprime_two_left.mpr (by decide : Odd 3)).pow n 1).symm
  let u := ZMod.unitOfCoprime 3 hcop
  change (u : ZMod (2 ^ n)) * ((u⁻¹ : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) = 1
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

private lemma inv3ZMod_pow_mul_pow (n A : ℕ) :
    (3 : ZMod (2 ^ n)) ^ A * (inv3ZMod n) ^ A = 1 := by
  rw [← mul_pow, three_mul_inv3ZMod, one_pow]

private lemma neg_inv3_lift_congr (n A C : ℕ) :
    2 ^ n ∣ 3 ^ A * (-((inv3ZMod n) ^ A * (C : ZMod (2 ^ n)))).val + C := by
  rw [← ZMod.natCast_eq_zero_iff _ (2 ^ n)]
  set αZ : ZMod (2 ^ n) := -((inv3ZMod n) ^ A * (C : ZMod (2 ^ n)))
  calc (((3 ^ A * αZ.val + C : ℕ) : ZMod (2 ^ n)))
      = (3 : ZMod (2 ^ n)) ^ A * (αZ.val : ZMod (2 ^ n)) + (C : ZMod (2 ^ n)) := by
          push_cast; ring
    _ = (3 : ZMod (2 ^ n)) ^ A * αZ + (C : ZMod (2 ^ n)) := by
          rw [ZMod.natCast_zmod_val αZ]
    _ = -((3 : ZMod (2 ^ n)) ^ A * (inv3ZMod n) ^ A) * (C : ZMod (2 ^ n)) + (C : ZMod (2 ^ n)) := by
          dsimp [αZ]; ring
    _ = -1 * (C : ZMod (2 ^ n)) + (C : ZMod (2 ^ n)) := by rw [inv3ZMod_pow_mul_pow]
    _ = 0 := by ring

private lemma shiftWord_onesTotal (K₁ L : ℕ) (w : ℕ → Bool) :
    onesTotal L (fun k => w (k + K₁)) = onesTotal L (shiftWord K₁ w) :=
  onesTotal_congr fun k _ => by dsimp [shiftWord]; rw [Nat.add_comm]

private lemma shiftWord_wordC (K₁ L : ℕ) (w : ℕ → Bool) :
    wordC L (fun k => w (k + K₁)) = wordC L (shiftWord K₁ w) :=
  wordC_congr fun k _ => by dsimp [shiftWord]; rw [Nat.add_comm]

/-- **Principal Declaration 1 (`bilinear_prefix_suffix_wordC_and_carry_convolution`):**
Exact bilinear prefix-suffix splitting of `wordC (K₁ + L) w` and exact `ZMod (2 ^ L)`
carry-quotient convolution law for `(y₀ / 2 ^ K₁ : ℕ)` in `[2 ^ K₂, 2 ^ (K₂ + 1))`. -/
theorem bilinear_prefix_suffix_wordC_and_carry_convolution (K₁ L : ℕ) (w : ℕ → Bool) :
    let A₁ : ℕ := onesTotal K₁ w
    let A₂ : ℕ := onesTotal L (shiftWord K₁ w)
    let C₁ : ℕ := wordC K₁ w
    let C₂ : ℕ := wordC L (shiftWord K₁ w)
    let α₁ : ℕ := (-((inv3ZMod (K₁ + L)) ^ A₁ * (C₁ : ZMod (2 ^ (K₁ + L))))).val
    let β₂ : ℕ := (-((inv3ZMod L) ^ A₂ * (C₂ : ZMod (2 ^ L)))).val
    onesTotal (K₁ + L) w = A₁ + A₂ ∧
    wordC (K₁ + L) w = 3 ^ A₂ * C₁ + 2 ^ K₁ * C₂ ∧
    ∀ y₀ : ℕ, ((3 ^ (A₁ + A₂) * y₀ + wordC (K₁ + L) w : ℕ) : ZMod (2 ^ (K₁ + L))) = 0 →
      y₀ % 2 ^ K₁ = α₁ % 2 ^ K₁ ∧
      ((y₀ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) =
        ((α₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) + (inv3ZMod L) ^ A₁ * (β₂ : ZMod (2 ^ L)) ∧
      ∀ K₂ M : ℕ, L = K₂ + M →
        ((2 ^ (K₁ + K₂) ≤ y₀ % 2 ^ (K₁ + L) ∧ y₀ % 2 ^ (K₁ + L) < 2 ^ (K₁ + K₂ + 1)) ↔
          (2 ^ K₂ ≤ (((α₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) + (inv3ZMod L) ^ A₁ * (β₂ : ZMod (2 ^ L))).val ∧
            (((α₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) + (inv3ZMod L) ^ A₁ * (β₂ : ZMod (2 ^ L))).val < 2 ^ (K₂ + 1))) := by
  intro A₁ A₂ C₁ C₂ α₁ β₂
  have hA : onesTotal (K₁ + L) w = A₁ + A₂ := by
    rw [onesTotal_append K₁ L w, shiftWord_onesTotal]
  have hC : wordC (K₁ + L) w = 3 ^ A₂ * C₁ + 2 ^ K₁ * C₂ := by
    rw [wordC_append K₁ L w, shiftWord_onesTotal, shiftWord_wordC]
  refine ⟨hA, hC, fun y₀ hy0 => ?_⟩
  have hdvd_full : 2 ^ (K₁ + L) ∣ 3 ^ (A₁ + A₂) * y₀ + (3 ^ A₂ * C₁ + 2 ^ K₁ * C₂) := by
    rw [← hC]; exact (ZMod.natCast_eq_zero_iff _ (2 ^ (K₁ + L))).mp hy0
  have hdvd_α₁ : 2 ^ (K₁ + L) ∣ 3 ^ A₁ * α₁ + C₁ := neg_inv3_lift_congr (K₁ + L) A₁ C₁
  have hdvd_β₂ : 2 ^ L ∣ 3 ^ A₂ * β₂ + C₂ := neg_inv3_lift_congr L A₂ C₂
  have hmodK1 : y₀ % 2 ^ K₁ = α₁ % 2 ^ K₁ := by
    have hK1_dvd_full : 2 ^ K₁ ∣ 2 ^ (K₁ + L) := Nat.pow_dvd_pow 2 (Nat.le_add_right K₁ L)
    have h_y : 2 ^ K₁ ∣ 3 ^ A₂ * (3 ^ A₁ * y₀ + C₁) := by
      have hd1 : 2 ^ K₁ ∣ 3 ^ (A₁ + A₂) * y₀ + (3 ^ A₂ * C₁ + 2 ^ K₁ * C₂) :=
        dvd_trans hK1_dvd_full hdvd_full
      have hrew : 3 ^ (A₁ + A₂) * y₀ + (3 ^ A₂ * C₁ + 2 ^ K₁ * C₂) =
          3 ^ A₂ * (3 ^ A₁ * y₀ + C₁) + 2 ^ K₁ * C₂ := by
        rw [pow_add]; ring
      rw [hrew] at hd1
      exact (Nat.dvd_add_left ⟨C₂, rfl⟩).mp hd1
    have hcop3A2 : Nat.Coprime (2 ^ K₁) (3 ^ A₂) :=
      (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow K₁ A₂
    have h_y1 : 2 ^ K₁ ∣ 3 ^ A₁ * y₀ + C₁ := hcop3A2.dvd_of_dvd_mul_left h_y
    have h_a1 : 2 ^ K₁ ∣ 3 ^ A₁ * α₁ + C₁ := dvd_trans hK1_dvd_full hdvd_α₁
    have hyZ : (3 : ZMod (2 ^ K₁)) ^ A₁ * (y₀ : ZMod (2 ^ K₁)) + (C₁ : ZMod (2 ^ K₁)) = 0 := by
      have h0 := (ZMod.natCast_eq_zero_iff (3 ^ A₁ * y₀ + C₁) (2 ^ K₁)).mpr h_y1
      push_cast at h0; exact h0
    have haZ : (3 : ZMod (2 ^ K₁)) ^ A₁ * (α₁ : ZMod (2 ^ K₁)) + (C₁ : ZMod (2 ^ K₁)) = 0 := by
      have h0 := (ZMod.natCast_eq_zero_iff (3 ^ A₁ * α₁ + C₁) (2 ^ K₁)).mpr h_a1
      push_cast at h0; exact h0
    have hsub : (3 : ZMod (2 ^ K₁)) ^ A₁ * ((y₀ : ZMod (2 ^ K₁)) - (α₁ : ZMod (2 ^ K₁))) = 0 := by
      linear_combination hyZ - haZ
    have hval_eq : (y₀ : ZMod (2 ^ K₁)) = (α₁ : ZMod (2 ^ K₁)) := by
      calc (y₀ : ZMod (2 ^ K₁))
          = (α₁ : ZMod (2 ^ K₁)) + ((inv3ZMod K₁) ^ A₁) *
              ((3 : ZMod (2 ^ K₁)) ^ A₁ * ((y₀ : ZMod (2 ^ K₁)) - (α₁ : ZMod (2 ^ K₁)))) := by
            have hmul : (inv3ZMod K₁) ^ A₁ * (3 : ZMod (2 ^ K₁)) ^ A₁ = 1 := by
              rw [mul_comm, inv3ZMod_pow_mul_pow]
            calc (y₀ : ZMod (2 ^ K₁))
                = (α₁ : ZMod (2 ^ K₁)) + 1 * ((y₀ : ZMod (2 ^ K₁)) - (α₁ : ZMod (2 ^ K₁))) := by ring
              _ = (α₁ : ZMod (2 ^ K₁)) + ((inv3ZMod K₁) ^ A₁ * (3 : ZMod (2 ^ K₁)) ^ A₁) *
                    ((y₀ : ZMod (2 ^ K₁)) - (α₁ : ZMod (2 ^ K₁))) := by rw [hmul]
              _ = _ := by ring
        _ = (α₁ : ZMod (2 ^ K₁)) := by rw [hsub, mul_zero, add_zero]
    have hv := congrArg ZMod.val hval_eq
    simpa [ZMod.val_natCast] using hv
  have hconv : ((y₀ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) =
      ((α₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) + (inv3ZMod L) ^ A₁ * (β₂ : ZMod (2 ^ L)) := by
    have hd1 : (2 ^ (K₁ + L) : ℤ) ∣
        (3 ^ (A₁ + A₂) : ℤ) * (y₀ : ℤ) + (3 ^ A₂ : ℤ) * (C₁ : ℤ) + (2 ^ K₁ : ℤ) * (C₂ : ℤ) := by
      exact_mod_cast (by simpa [add_assoc] using hdvd_full)
    have hd2 : (2 ^ (K₁ + L) : ℤ) ∣ (3 ^ A₂ : ℤ) * ((3 ^ A₁ : ℤ) * (α₁ : ℤ) + (C₁ : ℤ)) :=
      dvd_mul_of_dvd_right (by exact_mod_cast hdvd_α₁) _
    have hdiff_int : (2 ^ (K₁ + L) : ℤ) ∣
        (3 ^ (A₁ + A₂) : ℤ) * ((y₀ : ℤ) - (α₁ : ℤ)) + (2 ^ K₁ : ℤ) * (C₂ : ℤ) := by
      have hrew : (3 ^ (A₁ + A₂) : ℤ) * ((y₀ : ℤ) - (α₁ : ℤ)) + (2 ^ K₁ : ℤ) * (C₂ : ℤ) =
          ((3 ^ (A₁ + A₂) : ℤ) * (y₀ : ℤ) + (3 ^ A₂ : ℤ) * (C₁ : ℤ) + (2 ^ K₁ : ℤ) * (C₂ : ℤ)) -
            (3 ^ A₂ : ℤ) * ((3 ^ A₁ : ℤ) * (α₁ : ℤ) + (C₁ : ℤ)) := by
        rw [pow_add]; ring
      rw [hrew]
      exact Int.dvd_sub hd1 hd2
    have hy_div : (y₀ : ℤ) - (α₁ : ℤ) =
        (2 ^ K₁ : ℤ) * (((y₀ / 2 ^ K₁ : ℕ) : ℤ) - ((α₁ / 2 ^ K₁ : ℕ) : ℤ)) := by
      have hy0' : (y₀ : ℤ) = (2 ^ K₁ : ℤ) * ((y₀ / 2 ^ K₁ : ℕ) : ℤ) + ((y₀ % 2 ^ K₁ : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod y₀ (2 ^ K₁)).symm
      have ha1' : (α₁ : ℤ) = (2 ^ K₁ : ℤ) * ((α₁ / 2 ^ K₁ : ℕ) : ℤ) + ((α₁ % 2 ^ K₁ : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod α₁ (2 ^ K₁)).symm
      have hm' : ((y₀ % 2 ^ K₁ : ℕ) : ℤ) = ((α₁ % 2 ^ K₁ : ℕ) : ℤ) := by exact_mod_cast hmodK1
      linarith
    have hfac : (2 ^ K₁ : ℤ) * (2 ^ L : ℤ) ∣
        (2 ^ K₁ : ℤ) * ((3 ^ (A₁ + A₂) : ℤ) * (((y₀ / 2 ^ K₁ : ℕ) : ℤ) - ((α₁ / 2 ^ K₁ : ℕ) : ℤ)) +
          (C₂ : ℤ)) := by
      have hpowK : (2 ^ (K₁ + L) : ℤ) = (2 ^ K₁ : ℤ) * (2 ^ L : ℤ) := by rw [pow_add]
      rw [← hpowK]
      convert hdiff_int using 1
      rw [hy_div]; ring
    have hdvd_L : (2 ^ L : ℤ) ∣
        (3 ^ (A₁ + A₂) : ℤ) * (((y₀ / 2 ^ K₁ : ℕ) : ℤ) - ((α₁ / 2 ^ K₁ : ℕ) : ℤ)) + (C₂ : ℤ) :=
      Int.dvd_of_mul_dvd_mul_left (by positivity : (2 ^ K₁ : ℤ) ≠ 0) hfac
    have hzL : (3 : ZMod (2 ^ L)) ^ (A₁ + A₂) *
          (((y₀ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) - ((α₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L))) +
          (C₂ : ZMod (2 ^ L)) = 0 := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ L)).mpr hdvd_L
      rw [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat,
        Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at h0
      exact h0
    have hzβ : (3 : ZMod (2 ^ L)) ^ A₂ * (β₂ : ZMod (2 ^ L)) + (C₂ : ZMod (2 ^ L)) = 0 := by
      have h0 := (ZMod.natCast_eq_zero_iff (3 ^ A₂ * β₂ + C₂) (2 ^ L)).mpr hdvd_β₂
      push_cast at h0; exact h0
    have hz_sub : (3 : ZMod (2 ^ L)) ^ A₁ * (3 : ZMod (2 ^ L)) ^ A₂ *
        (((y₀ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) - ((α₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) -
          (inv3ZMod L) ^ A₁ * (β₂ : ZMod (2 ^ L))) = 0 := by
      have hmul3 : (3 : ZMod (2 ^ L)) ^ A₁ * (3 : ZMod (2 ^ L)) ^ A₂ *
            ((inv3ZMod L) ^ A₁ * (β₂ : ZMod (2 ^ L))) =
          (3 : ZMod (2 ^ L)) ^ A₂ * (β₂ : ZMod (2 ^ L)) := by
        calc (3 : ZMod (2 ^ L)) ^ A₁ * (3 : ZMod (2 ^ L)) ^ A₂ *
              ((inv3ZMod L) ^ A₁ * (β₂ : ZMod (2 ^ L)))
            = ((3 : ZMod (2 ^ L)) ^ A₁ * (inv3ZMod L) ^ A₁) *
                ((3 : ZMod (2 ^ L)) ^ A₂ * (β₂ : ZMod (2 ^ L))) := by ring
          _ = 1 * ((3 : ZMod (2 ^ L)) ^ A₂ * (β₂ : ZMod (2 ^ L))) := by rw [inv3ZMod_pow_mul_pow]
          _ = (3 : ZMod (2 ^ L)) ^ A₂ * (β₂ : ZMod (2 ^ L)) := one_mul _
      calc (3 : ZMod (2 ^ L)) ^ A₁ * (3 : ZMod (2 ^ L)) ^ A₂ *
            (((y₀ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) - ((α₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) -
              (inv3ZMod L) ^ A₁ * (β₂ : ZMod (2 ^ L)))
          = (3 : ZMod (2 ^ L)) ^ (A₁ + A₂) *
              (((y₀ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) - ((α₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L))) -
            (3 : ZMod (2 ^ L)) ^ A₁ * (3 : ZMod (2 ^ L)) ^ A₂ *
              ((inv3ZMod L) ^ A₁ * (β₂ : ZMod (2 ^ L))) := by
              rw [pow_add]; ring
        _ = ((3 : ZMod (2 ^ L)) ^ (A₁ + A₂) *
              (((y₀ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) - ((α₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L))) +
              (C₂ : ZMod (2 ^ L))) -
            ((3 : ZMod (2 ^ L)) ^ A₂ * (β₂ : ZMod (2 ^ L)) + (C₂ : ZMod (2 ^ L))) := by
              rw [hmul3]; ring
        _ = 0 - 0 := by rw [hzL, hzβ]
        _ = 0 := by ring
    have hinv12 : (inv3ZMod L) ^ A₂ * (inv3ZMod L) ^ A₁ *
        ((3 : ZMod (2 ^ L)) ^ A₁ * (3 : ZMod (2 ^ L)) ^ A₂) = 1 := by
      calc (inv3ZMod L) ^ A₂ * (inv3ZMod L) ^ A₁ *
            ((3 : ZMod (2 ^ L)) ^ A₁ * (3 : ZMod (2 ^ L)) ^ A₂)
          = ((3 : ZMod (2 ^ L)) ^ A₂ * (inv3ZMod L) ^ A₂) *
            ((3 : ZMod (2 ^ L)) ^ A₁ * (inv3ZMod L) ^ A₁) := by ring
        _ = 1 * 1 := by rw [inv3ZMod_pow_mul_pow, inv3ZMod_pow_mul_pow]
        _ = 1 := one_mul 1
    calc ((y₀ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L))
        = ((α₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) + (inv3ZMod L) ^ A₁ * (β₂ : ZMod (2 ^ L)) +
            1 * (((y₀ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) - ((α₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) -
              (inv3ZMod L) ^ A₁ * (β₂ : ZMod (2 ^ L))) := by ring
      _ = ((α₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) + (inv3ZMod L) ^ A₁ * (β₂ : ZMod (2 ^ L)) +
            ((inv3ZMod L) ^ A₂ * (inv3ZMod L) ^ A₁) *
              ((3 : ZMod (2 ^ L)) ^ A₁ * (3 : ZMod (2 ^ L)) ^ A₂ *
                (((y₀ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) - ((α₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) -
                  (inv3ZMod L) ^ A₁ * (β₂ : ZMod (2 ^ L)))) := by
          rw [← mul_assoc, hinv12]
      _ = ((α₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) + (inv3ZMod L) ^ A₁ * (β₂ : ZMod (2 ^ L)) := by
          rw [hz_sub, mul_zero, add_zero]
  refine ⟨hmodK1, hconv, fun K₂ M _ => ?_⟩
  have hn_eq : y₀ % 2 ^ (K₁ + L) = 2 ^ K₁ * ((y₀ / 2 ^ K₁) % 2 ^ L) + y₀ % 2 ^ K₁ := by
    rw [pow_add, Nat.mod_mul]; ring
  have hval_eq : (((α₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ L)) + (inv3ZMod L) ^ A₁ * (β₂ : ZMod (2 ^ L))).val =
      (y₀ / 2 ^ K₁) % 2 ^ L := by
    rw [← hconv, ZMod.val_natCast]
  rw [hn_eq, hval_eq]
  set q : ℕ := (y₀ / 2 ^ K₁) % 2 ^ L
  set r : ℕ := y₀ % 2 ^ K₁
  have hr_lt : r < 2 ^ K₁ := Nat.mod_lt y₀ (pow_pos (by decide) K₁)
  have hpowK2 : 2 ^ (K₁ + K₂) = 2 ^ K₁ * 2 ^ K₂ := pow_add 2 K₁ K₂
  have hpowK2p : 2 ^ (K₁ + K₂ + 1) = 2 ^ K₁ * 2 ^ (K₂ + 1) := by
    rw [Nat.add_assoc, pow_add]
  have hposK1 : 0 < 2 ^ K₁ := pow_pos (by decide) K₁
  constructor
  · rintro ⟨hle, hlt⟩
    constructor
    · by_contra hltq
      have hq_le : q + 1 ≤ 2 ^ K₂ := Nat.lt_of_not_ge hltq
      have hmul : 2 ^ K₁ * q + r < 2 ^ K₁ * (q + 1) := by nlinarith
      have hmul2 : 2 ^ K₁ * (q + 1) ≤ 2 ^ K₁ * 2 ^ K₂ := Nat.mul_le_mul_left _ hq_le
      omega
    · by_contra hgeq
      have hq_ge : 2 ^ (K₂ + 1) ≤ q := Nat.le_of_not_lt hgeq
      have hmul : 2 ^ K₁ * 2 ^ (K₂ + 1) ≤ 2 ^ K₁ * q := Nat.mul_le_mul_left _ hq_ge
      omega
  · rintro ⟨hle, hlt⟩
    constructor
    · have hmul : 2 ^ K₁ * 2 ^ K₂ ≤ 2 ^ K₁ * q := Nat.mul_le_mul_left _ hle
      omega
    · have hq1 : q + 1 ≤ 2 ^ (K₂ + 1) := hlt
      have hmul : 2 ^ K₁ * (q + 1) ≤ 2 ^ K₁ * 2 ^ (K₂ + 1) := Nat.mul_le_mul_left _ hq1
      have hmul_eq : 2 ^ K₁ * (q + 1) = 2 ^ K₁ * q + 2 ^ K₁ := by ring
      omega

/-! ## 2. Exact `2^M`-Filtered Additive-Energy Variance & Unit-Dilation Invariance -/

/-- Convolution representation count `r_f(s) = ∑ x, f x * f (s - x)` on `ZMod (2 ^ L)`. -/
noncomputable def sumRep (L : ℕ) (f : ZMod (2 ^ L) → ℝ) (s : ZMod (2 ^ L)) : ℝ :=
  ∑ x : ZMod (2 ^ L), f x * f (s - x)

/-- Additive energy `E^+(f) = ∑ s, r_f(s)^2` on `ZMod (2 ^ L)`. -/
noncomputable def addEnergy (L : ℕ) (f : ZMod (2 ^ L) → ℝ) : ℝ :=
  ∑ s : ZMod (2 ^ L), (sumRep L f s) ^ 2

/-- Projected representation count onto residues `r : ZMod (2 ^ (L - M))`. -/
noncomputable def projSumRep (L M : ℕ) (f : ZMod (2 ^ L) → ℝ) (r : ZMod (2 ^ (L - M))) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val), sumRep L f s

/-- Projected additive energy `E^+(π_M f)` on `ZMod (2 ^ (L - M))`. -/
noncomputable def projAddEnergy (L M : ℕ) (f : ZMod (2 ^ L) → ℝ) : ℝ :=
  ∑ r : ZMod (2 ^ (L - M)), (projSumRep L M f r) ^ 2

private lemma fiber_card_two_pow {L M : ℕ} (hML : M ≤ L) (r : ZMod (2 ^ (L - M))) :
    (Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val)).card = 2 ^ M := by
  have hpowL : 2 ^ L = 2 ^ (L - M) * 2 ^ M := by rw [← pow_add]; congr 1; omega
  have hr_lt : r.val < 2 ^ (L - M) := ZMod.val_lt r
  let φ : Fin (2 ^ M) → ZMod (2 ^ L) :=
    fun q => ((r.val + q.val * 2 ^ (L - M) : ℕ) : ZMod (2 ^ L))
  have hcard_fin : (Finset.univ : Finset (Fin (2 ^ M))).card = 2 ^ M := Finset.card_fin _
  rw [← hcard_fin]
  refine (Finset.card_bij (fun q _ => φ q) ?_ ?_ ?_).symm
  · intro q _
    have hlt : r.val + q.val * 2 ^ (L - M) < 2 ^ L := by nlinarith [q.isLt]
    have hval : (φ q).val = r.val + q.val * 2 ^ (L - M) := by
      dsimp [φ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
  · intro q₁ _ q₂ _ hq
    have hlt1 : r.val + q₁.val * 2 ^ (L - M) < 2 ^ L := by nlinarith [q₁.isLt]
    have hlt2 : r.val + q₂.val * 2 ^ (L - M) < 2 ^ L := by nlinarith [q₂.isLt]
    have hv := congrArg ZMod.val hq
    simp only [φ, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    have hmul : q₁.val * 2 ^ (L - M) = q₂.val * 2 ^ (L - M) := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) (L - M)) hmul)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hs_lt : s.val < 2 ^ L := ZMod.val_lt s
    have hq_lt : s.val / 2 ^ (L - M) < 2 ^ M := by
      have hmul : (s.val / 2 ^ (L - M)) * 2 ^ (L - M) ≤ s.val := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le s.val (2 ^ (L - M))
      nlinarith
    refine ⟨⟨s.val / 2 ^ (L - M), hq_lt⟩, Finset.mem_univ _, ?_⟩
    apply ZMod.val_injective
    have hdm : s.val % 2 ^ (L - M) + (s.val / 2 ^ (L - M)) * 2 ^ (L - M) = s.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have heq_nat : r.val + (s.val / 2 ^ (L - M)) * 2 ^ (L - M) = s.val := by rw [← hs]; exact hdm
    have hlt : r.val + (s.val / 2 ^ (L - M)) * 2 ^ (L - M) < 2 ^ L := heq_nat.symm ▸ hs_lt
    dsimp [φ]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, heq_nat]

/-- **Principal Declaration 2 (`two_pow_filtered_additive_energy_variance_identity`):**
Exact physical-space `2 ^ M`-fibre variance identity showing non-negativity of the `2 ^ M`-filtered
additive energy `E^+(f) - E^+(π_M f) / 2 ^ M` and exact unit-dilation invariance on `ZMod (2 ^ L)`. -/
theorem two_pow_filtered_additive_energy_variance_identity (L M : ℕ) (hML : M ≤ L)
    (f : ZMod (2 ^ L) → ℝ) :
    (∑ s : ZMod (2 ^ L),
      (sumRep L f s -
        projSumRep L M f ((s.val % 2 ^ (L - M) : ℕ) : ZMod (2 ^ (L - M))) / (2 : ℝ) ^ M) ^ 2 =
      addEnergy L f - projAddEnergy L M f / (2 : ℝ) ^ M) ∧
    0 ≤ addEnergy L f - projAddEnergy L M f / (2 : ℝ) ^ M ∧
    ∀ u : (ZMod (2 ^ L))ˣ, addEnergy L (fun x => f ((u : ZMod (2 ^ L)) * x)) = addEnergy L f := by
  let g : ZMod (2 ^ L) → ZMod (2 ^ (L - M)) :=
    fun s => ((s.val % 2 ^ (L - M) : ℕ) : ZMod (2 ^ (L - M)))
  have hfib_eq : ∀ r : ZMod (2 ^ (L - M)),
      Finset.univ.filter (fun s : ZMod (2 ^ L) => g s = r) =
        Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val) := by
    intro r
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    have hs_lt : s.val % 2 ^ (L - M) < 2 ^ (L - M) :=
      Nat.mod_lt s.val (pow_pos (by decide : 0 < 2) _)
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hs_lt] at hv
      exact hv
    · intro h
      apply ZMod.val_injective
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hs_lt]
      exact h
  have h_part : ∀ (φ : ZMod (2 ^ L) → ℝ),
      ∑ s : ZMod (2 ^ L), φ s =
        ∑ r : ZMod (2 ^ (L - M)),
          ∑ s ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val), φ s := by
    intro φ
    have h1 := (Finset.sum_fiberwise (Finset.univ : Finset (ZMod (2 ^ L))) g φ).symm
    refine h1.trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [hfib_eq r]
  have h_id : ∑ s : ZMod (2 ^ L),
      (sumRep L f s - projSumRep L M f (g s) / (2 : ℝ) ^ M) ^ 2 =
      addEnergy L f - projAddEnergy L M f / (2 : ℝ) ^ M := by
    rw [h_part (fun s => (sumRep L f s - projSumRep L M f (g s) / (2 : ℝ) ^ M) ^ 2)]
    have h_inner : ∀ r : ZMod (2 ^ (L - M)),
        ∑ s ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val),
          (sumRep L f s - projSumRep L M f (g s) / (2 : ℝ) ^ M) ^ 2 =
        (∑ s ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val),
          (sumRep L f s) ^ 2) - (projSumRep L M f r) ^ 2 / (2 : ℝ) ^ M := by
      intro r
      set F := Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = r.val)
      have hcard : (F.card : ℝ) = (2 : ℝ) ^ M := by
        exact_mod_cast fiber_card_two_pow hML r
      have h2M_ne : (2 : ℝ) ^ M ≠ 0 := by positivity
      set μ : ℝ := projSumRep L M f r / (2 : ℝ) ^ M
      have hcongr : ∑ s ∈ F, (sumRep L f s - projSumRep L M f (g s) / (2 : ℝ) ^ M) ^ 2 =
          ∑ s ∈ F, ((sumRep L f s) ^ 2 - 2 * μ * sumRep L f s + μ ^ 2) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hgs : g s = r := by
          have hs' : s ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => g s = r) := by
            rw [hfib_eq r]; exact hs
          exact (Finset.mem_filter.mp hs').2
        rw [hgs]; dsimp [μ]; ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hcard]
      change (∑ s ∈ F, (sumRep L f s) ^ 2) - 2 * μ * projSumRep L M f r + (2 : ℝ) ^ M * μ ^ 2 =
        (∑ s ∈ F, (sumRep L f s) ^ 2) - (projSumRep L M f r) ^ 2 / (2 : ℝ) ^ M
      dsimp [μ]
      field_simp [h2M_ne]
      ring
    simp_rw [h_inner, Finset.sum_sub_distrib, ← h_part (fun s => (sumRep L f s) ^ 2),
      ← Finset.sum_div]
    rfl
  refine ⟨h_id, ?_, fun u => ?_⟩
  · rw [← h_id]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · let fu : ZMod (2 ^ L) → ℝ := fun x => f ((u : ZMod (2 ^ L)) * x)
    have hrep : ∀ s : ZMod (2 ^ L), sumRep L fu s = sumRep L f ((u : ZMod (2 ^ L)) * s) := by
      intro s
      unfold sumRep
      refine Fintype.sum_equiv (Units.mulLeft u) _ _ fun x => ?_
      dsimp [fu, Units.mulLeft]
      rw [mul_sub]
    change addEnergy L fu = addEnergy L f
    dsimp only [addEnergy]
    simp only [hrep]
    exact Fintype.sum_equiv (Units.mulLeft u) _ _ fun _ => rfl

/-! ## 3. Exact Autocorrelation Variance & Physical-Space Hölder-`(2, 4, 4)` Bound -/

/-- Circular convolution `(μA * μB)(s) = ∑ a, μA a * μB (s - a)` on `ZMod (2 ^ L)`. -/
noncomputable def zmodConv (L : ℕ) (μA μB : ZMod (2 ^ L) → ℝ) (s : ZMod (2 ^ L)) : ℝ :=
  ∑ a : ZMod (2 ^ L), μA a * μB (s - a)

/-- Total mass `∑ x, μ x` on `ZMod (2 ^ L)`. -/
noncomputable def mass (L : ℕ) (μ : ZMod (2 ^ L) → ℝ) : ℝ :=
  ∑ x : ZMod (2 ^ L), μ x

/-- Centred excess additive energy `E^+(μ) - mass(μ)^4 / 2 ^ L` on `ZMod (2 ^ L)`. -/
noncomputable def excAddEnergy (L : ℕ) (μ : ZMod (2 ^ L) → ℝ) : ℝ :=
  addEnergy L μ - (mass L μ) ^ 4 / (2 : ℝ) ^ L

/-- Dyadic window `[2 ^ K₂, 2 ^ (K₂ + 1))` embedded inside `ZMod (2 ^ (K₂ + M))`. -/
def dyadicWindow (K₂ M : ℕ) : Finset (ZMod (2 ^ (K₂ + M))) :=
  Finset.univ.filter (fun s : ZMod (2 ^ (K₂ + M)) => 2 ^ K₂ ≤ s.val ∧ s.val < 2 ^ (K₂ + 1))

private lemma sum_zmodConv (L : ℕ) (μA μB : ZMod (2 ^ L) → ℝ) :
    ∑ s : ZMod (2 ^ L), zmodConv L μA μB s = mass L μA * mass L μB := by
  unfold zmodConv mass
  rw [Finset.sum_comm]
  calc ∑ a : ZMod (2 ^ L), ∑ s : ZMod (2 ^ L), μA a * μB (s - a)
      = ∑ a : ZMod (2 ^ L), μA a * ∑ s : ZMod (2 ^ L), μB (s - a) := by
          refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ a : ZMod (2 ^ L), μA a * ∑ b : ZMod (2 ^ L), μB b := by
          refine Finset.sum_congr rfl fun a _ => congrArg (μA a * ·) ?_
          exact Fintype.sum_equiv (Equiv.subRight a) _ _ fun _ => rfl
    _ = (∑ a : ZMod (2 ^ L), μA a) * (∑ b : ZMod (2 ^ L), μB b) :=
          (Finset.sum_mul Finset.univ μA _).symm

private lemma sum_sq_zmodConv_eq_sum_auto (L : ℕ) (μA μB : ZMod (2 ^ L) → ℝ) :
    ∑ s : ZMod (2 ^ L), (zmodConv L μA μB s) ^ 2 =
      ∑ d : ZMod (2 ^ L),
        (∑ a : ZMod (2 ^ L), μA a * μA (a + d)) * (∑ b : ZMod (2 ^ L), μB b * μB (b - d)) := by
  have hsq : ∀ s : ZMod (2 ^ L), (zmodConv L μA μB s) ^ 2 =
      ∑ a : ZMod (2 ^ L), ∑ c : ZMod (2 ^ L), μA a * μB (s - a) * (μA c * μB (s - c)) := by
    intro s; rw [zmodConv, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  simp_rw [hsq]
  have hshift_c : ∀ s a : ZMod (2 ^ L),
      (∑ c : ZMod (2 ^ L), μA a * μB (s - a) * (μA c * μB (s - c))) =
        ∑ d : ZMod (2 ^ L), μA a * μB (s - a) * (μA (a + d) * μB (s - (a + d))) := by
    intro s a
    exact (Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ => rfl).symm
  simp_rw [hshift_c]
  rw [Finset.sum_comm]
  have hswap1 :
      (∑ a : ZMod (2 ^ L), ∑ s : ZMod (2 ^ L), ∑ d : ZMod (2 ^ L),
          μA a * μB (s - a) * (μA (a + d) * μB (s - (a + d)))) =
        ∑ d : ZMod (2 ^ L), ∑ a : ZMod (2 ^ L), ∑ s : ZMod (2 ^ L),
          μA a * μB (s - a) * (μA (a + d) * μB (s - (a + d))) := by
    calc (∑ a : ZMod (2 ^ L), ∑ s : ZMod (2 ^ L), ∑ d : ZMod (2 ^ L),
            μA a * μB (s - a) * (μA (a + d) * μB (s - (a + d))))
        = ∑ a : ZMod (2 ^ L), ∑ d : ZMod (2 ^ L), ∑ s : ZMod (2 ^ L),
            μA a * μB (s - a) * (μA (a + d) * μB (s - (a + d))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hinner : ∀ a : ZMod (2 ^ L),
      (∑ s : ZMod (2 ^ L), μA a * μB (s - a) * (μA (a + d) * μB (s - (a + d)))) =
        (μA a * μA (a + d)) * (∑ b : ZMod (2 ^ L), μB b * μB (b - d)) := by
    intro a
    calc (∑ s : ZMod (2 ^ L), μA a * μB (s - a) * (μA (a + d) * μB (s - (a + d))))
        = ∑ s : ZMod (2 ^ L), (μA a * μA (a + d)) * (μB (s - a) * μB ((s - a) - d)) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have hsd : s - (a + d) = (s - a) - d := by ring
            rw [hsd]; ring
      _ = (μA a * μA (a + d)) * ∑ s : ZMod (2 ^ L), μB (s - a) * μB ((s - a) - d) :=
            (Finset.mul_sum _ _ _).symm
      _ = (μA a * μA (a + d)) * ∑ b : ZMod (2 ^ L), μB b * μB (b - d) := by
            refine congrArg ((μA a * μA (a + d)) * ·) ?_
            exact Fintype.sum_equiv (Equiv.subRight a) _ _ fun _ => rfl
  simp_rw [hinner, ← Finset.sum_mul]

private lemma sum_auto_add (L : ℕ) (μ : ZMod (2 ^ L) → ℝ) :
    ∑ d : ZMod (2 ^ L), ∑ a : ZMod (2 ^ L), μ a * μ (a + d) = (mass L μ) ^ 2 := by
  rw [Finset.sum_comm]
  calc ∑ a : ZMod (2 ^ L), ∑ d : ZMod (2 ^ L), μ a * μ (a + d)
      = ∑ a : ZMod (2 ^ L), μ a * ∑ d : ZMod (2 ^ L), μ (a + d) :=
          Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ a : ZMod (2 ^ L), μ a * mass L μ := by
          refine Finset.sum_congr rfl fun a _ => congrArg (μ a * ·) ?_
          exact Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ => rfl
    _ = mass L μ * mass L μ := by rw [← Finset.sum_mul]; rfl
    _ = (mass L μ) ^ 2 := (sq _).symm

private lemma sum_auto_sub (L : ℕ) (μ : ZMod (2 ^ L) → ℝ) :
    ∑ d : ZMod (2 ^ L), ∑ b : ZMod (2 ^ L), μ b * μ (b - d) = (mass L μ) ^ 2 := by
  rw [Finset.sum_comm]
  calc ∑ b : ZMod (2 ^ L), ∑ d : ZMod (2 ^ L), μ b * μ (b - d)
      = ∑ b : ZMod (2 ^ L), μ b * ∑ d : ZMod (2 ^ L), μ (b - d) :=
          Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ b : ZMod (2 ^ L), μ b * mass L μ := by
          refine Finset.sum_congr rfl fun b _ => congrArg (μ b * ·) ?_
          exact Fintype.sum_equiv (Equiv.subLeft b) _ _ fun _ => rfl
    _ = mass L μ * mass L μ := by rw [← Finset.sum_mul]; rfl
    _ = (mass L μ) ^ 2 := (sq _).symm

private lemma auto_sub_eq_auto_add (L : ℕ) (μ : ZMod (2 ^ L) → ℝ) (d : ZMod (2 ^ L)) :
    (∑ b : ZMod (2 ^ L), μ b * μ (b - d)) = ∑ a : ZMod (2 ^ L), μ a * μ (a + d) := by
  refine Fintype.sum_equiv (Equiv.subRight d) _ _ fun b => ?_
  have hb : b - d + d = b := by ring
  rw [Equiv.subRight_apply, hb, mul_comm]

private lemma dyadicWindow_card {K₂ M : ℕ} (hM : 1 ≤ M) :
    (dyadicWindow K₂ M).card = 2 ^ K₂ := by
  have hle : 2 ^ (K₂ + 1) ≤ 2 ^ (K₂ + M) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h1 : 2 ^ K₂ + 2 ^ K₂ = 2 ^ (K₂ + 1) := by rw [pow_succ]; ring
  let φ : Fin (2 ^ K₂) → ZMod (2 ^ (K₂ + M)) := fun q => ((2 ^ K₂ + q.val : ℕ) : ZMod (2 ^ (K₂ + M)))
  rw [← Finset.card_fin (2 ^ K₂)]
  refine (Finset.card_bij (fun q _ => φ q) ?_ ?_ ?_).symm
  · intro q _
    have hlt : 2 ^ K₂ + q.val < 2 ^ (K₂ + M) := by omega
    simp only [dyadicWindow, Finset.mem_filter, Finset.mem_univ, true_and, φ, ZMod.val_natCast,
      Nat.mod_eq_of_lt hlt]
    omega
  · intro q₁ _ q₂ _ hq
    have hlt1 : 2 ^ K₂ + q₁.val < 2 ^ (K₂ + M) := by omega
    have hlt2 : 2 ^ K₂ + q₂.val < 2 ^ (K₂ + M) := by omega
    have hv := congrArg ZMod.val hq
    simp only [φ, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    exact Fin.ext (by omega)
  · intro s hs
    simp only [dyadicWindow, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨⟨s.val - 2 ^ K₂, by omega⟩, Finset.mem_univ _, ?_⟩
    apply ZMod.val_injective
    have heq : 2 ^ K₂ + (s.val - 2 ^ K₂) = s.val := Nat.add_sub_of_le hs.1
    have hlt : 2 ^ K₂ + (s.val - 2 ^ K₂) < 2 ^ (K₂ + M) := heq.symm ▸ (ZMod.val_lt s)
    dsimp [φ]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, heq]

/-- **Principal Declaration 3 (`bilinear_convolution_centred_energy_bound`):**
Physical-space autocorrelation variance identity, exact excess additive-energy norm, and
zero-Fourier Hölder-`(2, 4, 4)` discrepancy bound over `dyadicWindow K₂ M`, paired with an
explicit `> 2 ^ 27` non-vacuity scale witness. -/
theorem bilinear_convolution_centred_energy_bound (K₂ M : ℕ) (hM : 1 ≤ M)
    (μA μB : ZMod (2 ^ (K₂ + M)) → ℝ) :
    (∑ s : ZMod (2 ^ (K₂ + M)),
        (zmodConv (K₂ + M) μA μB s -
          mass (K₂ + M) μA * mass (K₂ + M) μB / (2 : ℝ) ^ (K₂ + M)) ^ 2 =
      ∑ d : ZMod (2 ^ (K₂ + M)),
        ((∑ a : ZMod (2 ^ (K₂ + M)), μA a * μA (a + d)) -
          (mass (K₂ + M) μA) ^ 2 / (2 : ℝ) ^ (K₂ + M)) *
        ((∑ b : ZMod (2 ^ (K₂ + M)), μB b * μB (b - d)) -
          (mass (K₂ + M) μB) ^ 2 / (2 : ℝ) ^ (K₂ + M))) ∧
    ((∑ d : ZMod (2 ^ (K₂ + M)),
        ((∑ a : ZMod (2 ^ (K₂ + M)), μA a * μA (a + d)) -
          (mass (K₂ + M) μA) ^ 2 / (2 : ℝ) ^ (K₂ + M)) ^ 2 =
        excAddEnergy (K₂ + M) μA) ∧
      0 ≤ excAddEnergy (K₂ + M) μA) ∧
    (|∑ s ∈ dyadicWindow K₂ M, (zmodConv (K₂ + M) μA μB s) -
        mass (K₂ + M) μA * mass (K₂ + M) μB / (2 : ℝ) ^ M| ≤
      Real.sqrt ((2 : ℝ) ^ K₂) *
        Real.sqrt (Real.sqrt (excAddEnergy (K₂ + M) μA)) *
        Real.sqrt (Real.sqrt (excAddEnergy (K₂ + M) μB))) ∧
    (∃ K₁ K₂' M' : ℕ, 1 ≤ M' ∧ 2 ^ 27 < 2 ^ (K₁ + K₂') ∧ (dyadicWindow K₂' M').card = 2 ^ K₂') := by
  let L : ℕ := K₂ + M
  have hcard : (Fintype.card (ZMod (2 ^ L)) : ℝ) = (2 : ℝ) ^ L := by
    simp [ZMod.card]
  have hN_ne : (2 : ℝ) ^ L ≠ 0 := by positivity
  have h_auto : ∀ A B : ZMod (2 ^ L) → ℝ,
      ∑ s : ZMod (2 ^ L), (zmodConv L A B s - mass L A * mass L B / (2 : ℝ) ^ L) ^ 2 =
        ∑ d : ZMod (2 ^ L),
          ((∑ a : ZMod (2 ^ L), A a * A (a + d)) - (mass L A) ^ 2 / (2 : ℝ) ^ L) *
            ((∑ b : ZMod (2 ^ L), B b * B (b - d)) - (mass L B) ^ 2 / (2 : ℝ) ^ L) := by
    intro A B
    set c : ℝ := mass L A * mass L B / (2 : ℝ) ^ L
    set cA : ℝ := (mass L A) ^ 2 / (2 : ℝ) ^ L
    set cB : ℝ := (mass L B) ^ 2 / (2 : ℝ) ^ L
    have hL : ∑ s : ZMod (2 ^ L), (zmodConv L A B s - c) ^ 2 =
        (∑ s : ZMod (2 ^ L), (zmodConv L A B s) ^ 2) - (mass L A * mass L B) ^ 2 / (2 : ℝ) ^ L := by
      have h1 : ∑ s : ZMod (2 ^ L), (zmodConv L A B s - c) ^ 2 =
          ∑ s : ZMod (2 ^ L), ((zmodConv L A B s) ^ 2 - 2 * c * zmodConv L A B s + c ^ 2) := by
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, sum_zmodConv]
      dsimp [c]; field_simp [hN_ne]; ring
    have hR : ∑ d : ZMod (2 ^ L),
        ((∑ a : ZMod (2 ^ L), A a * A (a + d)) - cA) *
          ((∑ b : ZMod (2 ^ L), B b * B (b - d)) - cB) =
        (∑ s : ZMod (2 ^ L), (zmodConv L A B s) ^ 2) - (mass L A * mass L B) ^ 2 / (2 : ℝ) ^ L := by
      have h1 : ∑ d : ZMod (2 ^ L),
          ((∑ a : ZMod (2 ^ L), A a * A (a + d)) - cA) *
            ((∑ b : ZMod (2 ^ L), B b * B (b - d)) - cB) =
          ∑ d : ZMod (2 ^ L),
            ((∑ a, A a * A (a + d)) * (∑ b, B b * B (b - d)) -
              cA * (∑ b, B b * B (b - d)) - cB * (∑ a, A a * A (a + d)) + cA * cB) := by
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcard, ← sum_sq_zmodConv_eq_sum_auto, sum_auto_sub, sum_auto_add]
      dsimp [cA, cB]; field_simp [hN_ne]; ring
    exact hL.trans hR.symm
  have h_exc_fn : ∀ A : ZMod (2 ^ L) → ℝ,
      (∑ d : ZMod (2 ^ L), ((∑ a : ZMod (2 ^ L), A a * A (a + d)) - (mass L A) ^ 2 / (2 : ℝ) ^ L) ^ 2 =
        excAddEnergy L A) ∧ 0 ≤ excAddEnergy L A := by
    intro A
    have h0 := h_auto A A
    have hLHS : ∑ s : ZMod (2 ^ L), (zmodConv L A A s - mass L A * mass L A / (2 : ℝ) ^ L) ^ 2 =
        excAddEnergy L A := by
      have h1 : ∑ s : ZMod (2 ^ L), (zmodConv L A A s - mass L A * mass L A / (2 : ℝ) ^ L) ^ 2 =
          (∑ s : ZMod (2 ^ L), (zmodConv L A A s) ^ 2) - (mass L A) ^ 4 / (2 : ℝ) ^ L := by
        have hx : ∑ s : ZMod (2 ^ L), (zmodConv L A A s - mass L A * mass L A / (2 : ℝ) ^ L) ^ 2 =
            ∑ s : ZMod (2 ^ L), ((zmodConv L A A s) ^ 2 -
              2 * (mass L A * mass L A / (2 : ℝ) ^ L) * zmodConv L A A s +
              (mass L A * mass L A / (2 : ℝ) ^ L) ^ 2) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, sum_zmodConv]
        field_simp [hN_ne]; ring
      rw [h1]
      have hconv_rep : zmodConv L A A = sumRep L A := rfl
      unfold excAddEnergy addEnergy; rw [hconv_rep]
    have hRHS : (∑ d : ZMod (2 ^ L),
        ((∑ a : ZMod (2 ^ L), A a * A (a + d)) - (mass L A) ^ 2 / (2 : ℝ) ^ L) *
          ((∑ b : ZMod (2 ^ L), A b * A (b - d)) - (mass L A) ^ 2 / (2 : ℝ) ^ L)) =
        ∑ d : ZMod (2 ^ L),
          ((∑ a : ZMod (2 ^ L), A a * A (a + d)) - (mass L A) ^ 2 / (2 : ℝ) ^ L) ^ 2 := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [auto_sub_eq_auto_add, ← sq]
    have heq : (∑ d : ZMod (2 ^ L),
        ((∑ a : ZMod (2 ^ L), A a * A (a + d)) - (mass L A) ^ 2 / (2 : ℝ) ^ L) ^ 2) =
        excAddEnergy L A := (h0.trans hRHS).symm.trans hLHS
    refine ⟨heq, ?_⟩
    rw [← heq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨h_auto μA μB, h_exc_fn μA, ?_, 16, 12, 4, by decide, by decide, dyadicWindow_card (by decide)⟩
  let W := dyadicWindow K₂ M
  have hWcard : (W.card : ℝ) = (2 : ℝ) ^ K₂ := by exact_mod_cast dyadicWindow_card hM
  have h2M_ne : (2 : ℝ) ^ M ≠ 0 := by positivity
  have h2K2M : (2 : ℝ) ^ L = (2 : ℝ) ^ K₂ * (2 : ℝ) ^ M := by dsimp [L]; rw [pow_add]
  set Mprod : ℝ := mass L μA * mass L μB
  have hsum_diff : ∑ s ∈ W, (zmodConv L μA μB s - Mprod / (2 : ℝ) ^ L) =
      ∑ s ∈ W, zmodConv L μA μB s - Mprod / (2 : ℝ) ^ M := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hWcard, h2K2M]
    congr 1
    field_simp [h2M_ne]
  rw [show (∑ s ∈ dyadicWindow K₂ M, zmodConv (K₂ + M) μA μB s -
        mass (K₂ + M) μA * mass (K₂ + M) μB / (2 : ℝ) ^ M) =
      ∑ s ∈ W, (zmodConv L μA μB s - Mprod / (2 : ℝ) ^ L) from hsum_diff.symm]
  have hCS1 : (∑ s ∈ W, (1 : ℝ) * (zmodConv L μA μB s - Mprod / (2 : ℝ) ^ L)) ^ 2 ≤
      (∑ _s ∈ W, (1 : ℝ) ^ 2) * ∑ s ∈ W, (zmodConv L μA μB s - Mprod / (2 : ℝ) ^ L) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq W _ _
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hWcard] at hCS1
  have hW_sub_univ :
      (∑ s ∈ W, (zmodConv L μA μB s - Mprod / (2 : ℝ) ^ L) ^ 2) ≤
        ∑ s : ZMod (2 ^ L), (zmodConv L μA μB s - Mprod / (2 : ℝ) ^ L) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have hCS2 :
      (∑ d : ZMod (2 ^ L),
        ((∑ a, μA a * μA (a + d)) - (mass L μA) ^ 2 / (2 : ℝ) ^ L) *
          ((∑ b, μB b * μB (b - d)) - (mass L μB) ^ 2 / (2 : ℝ) ^ L)) ^ 2 ≤
      (∑ d : ZMod (2 ^ L), ((∑ a, μA a * μA (a + d)) - (mass L μA) ^ 2 / (2 : ℝ) ^ L) ^ 2) *
      (∑ d : ZMod (2 ^ L), ((∑ b, μB b * μB (b - d)) - (mass L μB) ^ 2 / (2 : ℝ) ^ L) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have h_excA_norm := (h_exc_fn μA).1
  have h_excB_norm :
      (∑ d : ZMod (2 ^ L), ((∑ b, μB b * μB (b - d)) - (mass L μB) ^ 2 / (2 : ℝ) ^ L) ^ 2) =
        excAddEnergy L μB := by
    have he := (h_exc_fn μB).1
    refine (Finset.sum_congr rfl fun d _ => ?_).trans he
    rw [auto_sub_eq_auto_add]
  rw [h_excA_norm, h_excB_norm] at hCS2
  have hE_nonnegA := (h_exc_fn μA).2
  have hE_nonnegB := (h_exc_fn μB).2
  have h_sum_d_le :
      ∑ d : ZMod (2 ^ L),
        ((∑ a, μA a * μA (a + d)) - (mass L μA) ^ 2 / (2 : ℝ) ^ L) *
          ((∑ b, μB b * μB (b - d)) - (mass L μB) ^ 2 / (2 : ℝ) ^ L) ≤
      Real.sqrt (excAddEnergy L μA) * Real.sqrt (excAddEnergy L μB) := by
    have hsq_rhs :
        (Real.sqrt (excAddEnergy L μA) * Real.sqrt (excAddEnergy L μB)) ^ 2 =
          excAddEnergy L μA * excAddEnergy L μB := by
      rw [mul_pow, Real.sq_sqrt hE_nonnegA, Real.sq_sqrt hE_nonnegB]
    have hle_sq :
        (∑ d : ZMod (2 ^ L),
          ((∑ a, μA a * μA (a + d)) - (mass L μA) ^ 2 / (2 : ℝ) ^ L) *
            ((∑ b, μB b * μB (b - d)) - (mass L μB) ^ 2 / (2 : ℝ) ^ L)) ^ 2 ≤
        (Real.sqrt (excAddEnergy L μA) * Real.sqrt (excAddEnergy L μB)) ^ 2 := by
      rw [hsq_rhs]; exact hCS2
    exact le_of_sq_le_sq hle_sq (by positivity)
  have h_full :
      (∑ s ∈ W, (zmodConv L μA μB s - Mprod / (2 : ℝ) ^ L)) ^ 2 ≤
        (Real.sqrt ((2 : ℝ) ^ K₂) * Real.sqrt (Real.sqrt (excAddEnergy L μA)) *
          Real.sqrt (Real.sqrt (excAddEnergy L μB))) ^ 2 := by
    calc (∑ s ∈ W, (zmodConv L μA μB s - Mprod / (2 : ℝ) ^ L)) ^ 2
        ≤ (2 : ℝ) ^ K₂ * ∑ s ∈ W, (zmodConv L μA μB s - Mprod / (2 : ℝ) ^ L) ^ 2 := hCS1
      _ ≤ (2 : ℝ) ^ K₂ * ∑ s : ZMod (2 ^ L), (zmodConv L μA μB s - Mprod / (2 : ℝ) ^ L) ^ 2 :=
            mul_le_mul_of_nonneg_left hW_sub_univ (by positivity)
      _ = (2 : ℝ) ^ K₂ *
            ∑ d : ZMod (2 ^ L),
              ((∑ a, μA a * μA (a + d)) - (mass L μA) ^ 2 / (2 : ℝ) ^ L) *
                ((∑ b, μB b * μB (b - d)) - (mass L μB) ^ 2 / (2 : ℝ) ^ L) := by
            rw [h_auto μA μB]
      _ ≤ (2 : ℝ) ^ K₂ * (Real.sqrt (excAddEnergy L μA) * Real.sqrt (excAddEnergy L μB)) :=
            mul_le_mul_of_nonneg_left h_sum_d_le (by positivity)
      _ = (Real.sqrt ((2 : ℝ) ^ K₂) * Real.sqrt (Real.sqrt (excAddEnergy L μA)) *
            Real.sqrt (Real.sqrt (excAddEnergy L μB))) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
              Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _)]
            ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' h_full (by positivity))

end CollatzAnalytic.BilinearCarryConvolutionEnergy

/- APAF Bioinformatics | BilinearCarryConvolutionEnergy.lean | Approved | 2026-12-10 -/
