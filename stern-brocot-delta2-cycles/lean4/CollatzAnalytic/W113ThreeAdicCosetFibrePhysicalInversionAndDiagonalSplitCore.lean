/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreCore

/-!
# Subgroup Fourier Inversion & Diagonal Split for `cosetFibreFejerAvg` (`Track 75C`, `#511`)

Establishes the exact physical-space duality for `#510`'s coset-fibre Fejér average `I_{U₂}(η₁)`:

1. **Subgroup Orthogonality (`0` Premises):**
   `sum_stdChar_cosetFreq_zero`: summing `stdChar (3^{A₁ + A₂}) (cosetFreq A₁ A₂ 0 η₂ * z)`
   over `η₂ : ZMod (3^{A₂})` yields `3^{A₂}` if `3^{A₂} ∣ z.val`, and `0` otherwise.
2. **Exact Physical-Space Subgroup Fourier Inversion (`0` Premises):**
   `cosetFibreFejerAvg_eq_physical_sum`: converts `cosetFibreFejerAvg` identically into the real
   Fejér double-sum over `j₁, j₂ ∈ Finset.range (2 * T + 1)` and `3^{A₂}`-aligned pairs
   `3^{A₂} ∣ (r₁ - r₂ + (j₁ - j₂) * s).val`, weighted by
   `(stdChar (3^{A₁ + A₂}) (cosetFreq A₁ A₂ η₁ 0 * Δ)).re`.
3. **Exact `t = 0` (`j₁ = j₂`) Diagonal Cap & `η₁ = 0` Zero-Mode Lower Bound (`0` Premises):**
   - `cosetFibreFejerAvg_diag_le_three_A2_div_card`: bounds the diagonal `j₁ = j₂` sum on any
     strip slice `U₂ ⊆ w113TubeStrip a_base₂ W_strip K₂ A₂` (`W_strip < 2`, `1 ≤ A₂`) unconditionally
     by `3 * A₂ / |U₂|`.
   - `cosetFibreFejerAvg_zero_mode_lower_bound`: proves `(2 * T + 1) / 3^{A₂} ≤ I_{U₂}(0)` (and
     `2 * 3^{A₁} / 2^M ≤ I_{U₂}(0)` for `T = (2 * 3^{A₁ + A₂}) / 2^M`), demonstrating why phase
     cancellation at `η₁ ≠ 0` is structurally essential when `3^{A₁} ≥ 2^M`.
-/

namespace CollatzAnalytic.W113ThreeAdicCosetFibrePhysicalInversionAndDiagonalSplitCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore
open CollatzAnalytic.W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore
open CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore
open CollatzAnalytic.W113DE0163FourierSpikeBarrierAndDirectTwoToThreeAdicL2DualityCore
open CollatzAnalytic.W113ThreeAdicFejerBohrKernelDualityCore
open CollatzAnalytic.W113ThreeAdicWordCInjectivityAndDiagonalL2CapCore
open CollatzAnalytic.W113ThreeAdicFejerLeeDecayAndHighValuationTailCore
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreBase
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreCore

/-! ## 1. Subgroup Orthogonality & Physical-Space Fourier Inversion (`0` Premises) -/

/-- **Subgroup Character Orthogonality on `3^{A₁} ℤ / 3^{A₁ + A₂} ℤ` (`0` Premises, `#511`):** -/
theorem sum_stdChar_cosetFreq_zero (A₁ A₂ : ℕ) (z : ZMod (3 ^ (A₁ + A₂))) :
    ∑ η₂ : ZMod (3 ^ A₂), stdChar (3 ^ (A₁ + A₂)) (cosetFreq A₁ A₂ 0 η₂ * z) =
      if 3 ^ A₂ ∣ z.val then ((3 ^ A₂ : ℕ) : ℂ) else 0 := by
  have hterm : ∀ η₂ : ZMod (3 ^ A₂),
      stdChar (3 ^ (A₁ + A₂)) (cosetFreq A₁ A₂ 0 η₂ * z) =
        stdChar (3 ^ A₂) ((z.val : ZMod (3 ^ A₂)) * η₂) := fun η₂ => by
    have harg : cosetFreq A₁ A₂ 0 η₂ * z =
        ((3 ^ A₁ * (η₂.val * z.val) : ℕ) : ZMod (3 ^ (A₁ + A₂))) := by
      unfold cosetFreq
      simp only [ZMod.val_zero, zero_add]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rw [harg, stdChar_mul_three_pow_lift_left A₁ A₂ (η₂.val * z.val)]
    have hmul : ((η₂.val * z.val : ℕ) : ZMod (3 ^ A₂)) = (z.val : ZMod (3 ^ A₂)) * η₂ := by
      push_cast; rw [ZMod.natCast_zmod_val, mul_comm]
    rw [hmul]
  simp_rw [hterm]
  rw [sum_stdChar_mul (3 ^ A₂) (Nat.one_le_pow A₂ 3 (by decide)) (z.val : ZMod (3 ^ A₂))]
  have hiff : (z.val : ZMod (3 ^ A₂)) = 0 ↔ 3 ^ A₂ ∣ z.val := ZMod.natCast_eq_zero_iff z.val (3 ^ A₂)
  by_cases hd : 3 ^ A₂ ∣ z.val
  · have hz0 : (z.val : ZMod (3 ^ A₂)) = 0 := hiff.mpr hd
    simp only [hz0, hd, ↓reduceIte]
  · have hnz : (z.val : ZMod (3 ^ A₂)) ≠ 0 := fun h0 => hd (hiff.mp h0)
    simp only [hnz, hd, ↓reduceIte]

private lemma sum_eta2_cosetFreq_stdChar (A₁ A₂ : ℕ) (η₁ : ZMod (3 ^ A₁))
    (Δ : ZMod (3 ^ (A₁ + A₂))) :
    (1 / (3 : ℂ) ^ A₂) * ∑ η₂ : ZMod (3 ^ A₂), stdChar (3 ^ (A₁ + A₂)) (cosetFreq A₁ A₂ η₁ η₂ * Δ) =
      if 3 ^ A₂ ∣ Δ.val then stdChar (3 ^ (A₁ + A₂)) (cosetFreq A₁ A₂ η₁ 0 * Δ) else 0 := by
  have hsplit : ∀ η₂ : ZMod (3 ^ A₂),
      cosetFreq A₁ A₂ η₁ η₂ = cosetFreq A₁ A₂ η₁ 0 + cosetFreq A₁ A₂ 0 η₂ := fun η₂ => by
    unfold cosetFreq
    simp only [ZMod.val_zero, mul_zero, add_zero, zero_add]
    push_cast; ring
  have hterm : ∀ η₂ : ZMod (3 ^ A₂),
      stdChar (3 ^ (A₁ + A₂)) (cosetFreq A₁ A₂ η₁ η₂ * Δ) =
        stdChar (3 ^ (A₁ + A₂)) (cosetFreq A₁ A₂ η₁ 0 * Δ) *
          stdChar (3 ^ (A₁ + A₂)) (cosetFreq A₁ A₂ 0 η₂ * Δ) := fun η₂ => by
    rw [hsplit η₂, add_mul, stdChar_add]
  have hsum_eq : ∑ η₂ : ZMod (3 ^ A₂), stdChar (3 ^ (A₁ + A₂)) (cosetFreq A₁ A₂ η₁ η₂ * Δ) =
      stdChar (3 ^ (A₁ + A₂)) (cosetFreq A₁ A₂ η₁ 0 * Δ) *
        ∑ η₂ : ZMod (3 ^ A₂), stdChar (3 ^ (A₁ + A₂)) (cosetFreq A₁ A₂ 0 η₂ * Δ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun η₂ _ => hterm η₂
  rw [hsum_eq, sum_stdChar_cosetFreq_zero]
  have h3A2_ne : (3 : ℂ) ^ A₂ ≠ 0 := pow_ne_zero A₂ (by norm_num)
  split_ifs with hd
  · have hrw : (1 / (3 : ℂ) ^ A₂) * (stdChar (3 ^ (A₁ + A₂)) (cosetFreq A₁ A₂ η₁ 0 * Δ) *
        ((3 ^ A₂ : ℕ) : ℂ)) =
        stdChar (3 ^ (A₁ + A₂)) (cosetFreq A₁ A₂ η₁ 0 * Δ) * ((1 / (3 : ℂ) ^ A₂) * (3 : ℂ) ^ A₂) := by
      push_cast; ring
    rw [hrw, one_div_mul_cancel h3A2_ne, mul_one]
  · simp

private lemma zmodFT_norm_sq_mul_fejer_eq_complex (N T : ℕ) [NeZero N] (s : ZMod N)
    (ν : ZMod N → ℝ) (η : ZMod N) :
    ((‖zmodFT N ν η‖ ^ 2 * fejerBohrKernel N T s η : ℝ) : ℂ) =
      (1 / (2 * (T : ℂ) + 1)) *
        ∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
          ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
            ((ν r₁ * ν r₂ : ℝ) : ℂ) *
              stdChar N (η * (r₁ - r₂ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s)) := by
  have hnsq_ft : ((‖zmodFT N ν η‖ ^ 2 : ℝ) : ℂ) = zmodFT N ν η * star (zmodFT N ν η) := by
    calc ((‖zmodFT N ν η‖ ^ 2 : ℝ) : ℂ)
        = ((Complex.normSq (zmodFT N ν η) : ℝ) : ℂ) := by rw [Complex.normSq_eq_norm_sq]
      _ = zmodFT N ν η * star (zmodFT N ν η) := by rw [Complex.star_def, Complex.mul_conj]
  have hnsq_k : ((‖zmodFT N (fejerStepIndicator N T s) η‖ ^ 2 : ℝ) : ℂ) =
      zmodFT N (fejerStepIndicator N T s) η * star (zmodFT N (fejerStepIndicator N T s) η) := by
    calc ((‖zmodFT N (fejerStepIndicator N T s) η‖ ^ 2 : ℝ) : ℂ)
        = ((Complex.normSq (zmodFT N (fejerStepIndicator N T s) η) : ℝ) : ℂ) := by
            rw [Complex.normSq_eq_norm_sq]
      _ = zmodFT N (fejerStepIndicator N T s) η * star (zmodFT N (fejerStepIndicator N T s) η) := by
            rw [Complex.star_def, Complex.mul_conj]
  have hstar_char : ∀ w : ZMod N, star (stdChar N w) = stdChar N (-w) := fun w => by
    have hmul : stdChar N w * stdChar N (-w) = 1 := by rw [← stdChar_add, add_neg_cancel, stdChar_zero]
    have hunit : stdChar N w * star (stdChar N w) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_stdChar]; norm_num
    exact mul_left_cancel₀ (fun h0 => by
      have := congrArg norm h0; simp [norm_stdChar] at this) (hunit.trans hmul.symm)
  have hstar_ft : ∀ g : ZMod N → ℝ,
      star (zmodFT N g η) = ∑ v : ZMod N, (g v : ℂ) * stdChar N (-η * v) := fun g => by
    unfold zmodFT; rw [star_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hstar_char, neg_mul, mul_comm]
  have hpow_char : ∀ j : ℕ, stdChar N (η * s) ^ j = stdChar N (η * (((j : ℕ) : ZMod N) * s)) := fun j => by
    rw [show η * (((j : ℕ) : ZMod N) * s) = (η * s) * (j : ZMod N) by ring]
    induction j with
    | zero => simp [stdChar_zero]
    | succ j ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, stdChar_add]
  have hft_k : zmodFT N (fejerStepIndicator N T s) η =
      ∑ j ∈ Finset.range (2 * T + 1), stdChar N (η * (((j : ℕ) : ZMod N) * s)) := by
    rw [zmodFT_fejerStepIndicator_eq_geom]
    exact Finset.sum_congr rfl fun j _ => hpow_char j
  have hft_k_star : star (zmodFT N (fejerStepIndicator N T s) η) =
      ∑ j ∈ Finset.range (2 * T + 1), stdChar N (-η * (((j : ℕ) : ZMod N) * s)) := by
    rw [hft_k, star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hstar_char, neg_mul]
  have hdiv : ((‖zmodFT N ν η‖ ^ 2 * fejerBohrKernel N T s η : ℝ) : ℂ) =
      (1 / (2 * (T : ℂ) + 1)) *
        (((‖zmodFT N (fejerStepIndicator N T s) η‖ ^ 2 : ℝ) : ℂ) *
          ((‖zmodFT N ν η‖ ^ 2 : ℝ) : ℂ)) := by
    unfold fejerBohrKernel
    push_cast
    ring
  rw [hdiv, hnsq_ft, hnsq_k]
  congr 1
  rw [hft_k_star, hft_k, hstar_ft ν, zmodFT]
  calc ((∑ j₁ ∈ Finset.range (2 * T + 1), stdChar N (η * (((j₁ : ℕ) : ZMod N) * s))) *
          (∑ j₂ ∈ Finset.range (2 * T + 1), stdChar N (-η * (((j₂ : ℕ) : ZMod N) * s)))) *
        ((∑ r₁ : ZMod N, (ν r₁ : ℂ) * stdChar N (η * r₁)) *
          (∑ r₂ : ZMod N, (ν r₂ : ℂ) * stdChar N (-η * r₂)))
      = (∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
            stdChar N (η * ((((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s))) *
          (∑ r₁ : ZMod N, ∑ r₂ : ZMod N, ((ν r₁ * ν r₂ : ℝ) : ℂ) * stdChar N (η * (r₁ - r₂))) := by
        congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₂ _ => ?_
          rw [← stdChar_add]; congr 1; push_cast; ring
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          have h1 : stdChar N (η * r₁) * stdChar N (-η * r₂) = stdChar N (η * (r₁ - r₂)) := by
            rw [← stdChar_add]; congr 1; ring
          push_cast; rw [← h1]; ring
    _ = ∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
          ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
            ((ν r₁ * ν r₂ : ℝ) : ℂ) *
              stdChar N (η * (r₁ - r₂ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        have hch : stdChar N (η * ((((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s)) *
            stdChar N (η * (r₁ - r₂)) =
            stdChar N (η * (r₁ - r₂ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s)) := by
          rw [← stdChar_add]; congr 1; ring
        rw [← hch]; ring

/-- **Exact Subgroup Fourier Inversion for `cosetFibreFejerAvg` (`0` Premises, `#511`):** -/
theorem cosetFibreFejerAvg_eq_physical_sum (A₁ A₂ T : ℕ) (s : ZMod (3 ^ (A₁ + A₂)))
    (ν₂ : ZMod (3 ^ (A₁ + A₂)) → ℝ) (η₁ : ZMod (3 ^ A₁)) :
    cosetFibreFejerAvg A₁ A₂ T s ν₂ η₁ =
      (1 / (2 * (T : ℝ) + 1)) *
        ∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
          ∑ r₁ : ZMod (3 ^ (A₁ + A₂)), ∑ r₂ : ZMod (3 ^ (A₁ + A₂)),
            if 3 ^ A₂ ∣ (r₁ - r₂ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod (3 ^ (A₁ + A₂))) * s).val then
              ν₂ r₁ * ν₂ r₂ *
                (stdChar (3 ^ (A₁ + A₂)) (cosetFreq A₁ A₂ η₁ 0 *
                  (r₁ - r₂ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod (3 ^ (A₁ + A₂))) * s))).re
            else 0 := by
  let N := 3 ^ (A₁ + A₂)
  have hC : ((cosetFibreFejerAvg A₁ A₂ T s ν₂ η₁ : ℝ) : ℂ) =
      (1 / (2 * (T : ℂ) + 1)) *
        ∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
          ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
            if 3 ^ A₂ ∣ (r₁ - r₂ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s).val then
              ((ν₂ r₁ * ν₂ r₂ : ℝ) : ℂ) * stdChar N (cosetFreq A₁ A₂ η₁ 0 *
                (r₁ - r₂ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s))
            else 0 := by
    unfold cosetFibreFejerAvg
    have hpush_sum : ∀ f : ZMod (3 ^ A₂) → ℝ,
        (((1 / (3 : ℝ) ^ A₂) * ∑ η₂ : ZMod (3 ^ A₂), f η₂ : ℝ) : ℂ) =
          (1 / (3 : ℂ) ^ A₂) * ∑ η₂ : ZMod (3 ^ A₂), (f η₂ : ℂ) := by
      intro f; push_cast; rfl
    rw [hpush_sum]
    simp_rw [zmodFT_norm_sq_mul_fejer_eq_complex]
    rw [← Finset.mul_sum, mul_left_comm (1 / (3 : ℂ) ^ A₂) (1 / (2 * (T : ℂ) + 1)) _]
    congr 1
    rw [Finset.mul_sum]
    have hsw1 : (∑ η₂ : ZMod (3 ^ A₂), (1 / (3 : ℂ) ^ A₂) *
          ∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
            ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
              ((ν₂ r₁ * ν₂ r₂ : ℝ) : ℂ) * stdChar N (cosetFreq A₁ A₂ η₁ η₂ *
                (r₁ - r₂ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s))) =
        ∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
          ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
            ((ν₂ r₁ * ν₂ r₂ : ℝ) : ℂ) * ((1 / (3 : ℂ) ^ A₂) *
              ∑ η₂ : ZMod (3 ^ A₂), stdChar N (cosetFreq A₁ A₂ η₁ η₂ *
                (r₁ - r₂ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₂ _ => ?_
      simp_rw [← Finset.mul_sum]; ring
    rw [hsw1]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
      Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    rw [sum_eta2_cosetFreq_stdChar]
    split_ifs <;> simp [N]
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re] at hre
  have hc1 : (1 / (2 * (T : ℂ) + 1) : ℂ) = (((1 / (2 * (T : ℝ) + 1)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hc1, Complex.mul_re] at hre
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  rw [hre]
  congr 1
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
    Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  split_ifs with hd
  · have hc_re : (((ν₂ r₁ * ν₂ r₂ : ℝ) : ℂ) *
        stdChar N (cosetFreq A₁ A₂ η₁ 0 * (r₁ - r₂ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s))).re =
        ν₂ r₁ * ν₂ r₂ *
          (stdChar N (cosetFreq A₁ A₂ η₁ 0 * (r₁ - r₂ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s))).re := by
      rw [Complex.mul_re]; simp [Complex.ofReal_re, Complex.ofReal_im]
    exact hc_re
  · simp

/-! ## 2. `t = 0` Diagonal Cap (`≤ 3 * A₂ / |U₂|`) & Zero-Mode Lower Bound (`0` Premises) -/

private lemma isUnit_two_pow_mod_three_pow_pi (k A : ℕ) : IsUnit ((2 ^ k : ℕ) : ZMod (3 ^ A)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_left k (Nat.Coprime.pow_right A (by decide : Nat.Coprime 2 3))

/-- **Exact `t = 0` (`j₁ = j₂`) Diagonal Cap inside `cosetFibreFejerAvg` (`0` Premises, `#511`):**
On any suffix slice `U₂ ⊆ w113TubeStrip a_base₂ W_strip K₂ A₂` (`W_strip < 2`, `1 ≤ A₂`), the
diagonal `j₁ = j₂` sum in `cosetFibreFejerAvg_eq_physical_sum` is unconditionally bounded by
`3 * A₂ / |U₂|`. -/
theorem cosetFibreFejerAvg_diag_le_three_A2_div_card (a_base₂ W_strip : ℝ) (hW2 : W_strip < 2)
    (K₁ K₂ T A₁ A₂ : ℕ) (hA2 : 1 ≤ A₂)
    (U₂ : Finset (Fin K₂ → Bool)) (hU2_ne : U₂.Nonempty)
    (hU2_sub : U₂ ⊆ w113TubeStrip a_base₂ W_strip K₂ A₂) (η₁ : ZMod (3 ^ A₁)) :
    let N := 3 ^ (A₁ + A₂)
    let ν₂ := wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂
    (1 / (2 * (T : ℝ) + 1)) *
      ∑ _j ∈ Finset.range (2 * T + 1),
        ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
          (if 3 ^ A₂ ∣ (r₁ - r₂).val then
            ν₂ r₁ * ν₂ r₂ * (stdChar N (cosetFreq A₁ A₂ η₁ 0 * (r₁ - r₂))).re
          else 0) ≤
      3 * (A₂ : ℝ) / (U₂.card : ℝ) := by
  intro N ν₂
  have hν₂_nn : ∀ r : ZMod N, 0 ≤ ν₂ r := fun r => zmodPushforwardMeasure_nonneg N U₂ _ r
  have hpt : ∀ r₁ r₂ : ZMod N,
      (if 3 ^ A₂ ∣ (r₁ - r₂).val then
        ν₂ r₁ * ν₂ r₂ * (stdChar N (cosetFreq A₁ A₂ η₁ 0 * (r₁ - r₂))).re
      else 0) ≤
      if 3 ^ A₂ ∣ (r₁ - r₂).val then ν₂ r₁ * ν₂ r₂ else 0 := fun r₁ r₂ => by
    split_ifs
    · have hre : (stdChar N (cosetFreq A₁ A₂ η₁ 0 * (r₁ - r₂))).re ≤ 1 :=
        (Complex.re_le_norm _).trans_eq (norm_stdChar N _)
      exact mul_le_of_le_one_right (mul_nonneg (hν₂_nn r₁) (hν₂_nn r₂)) hre
    · exact le_rfl
  have hdrop : (1 / (2 * (T : ℝ) + 1)) *
      ∑ _j ∈ Finset.range (2 * T + 1),
        ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
          (if 3 ^ A₂ ∣ (r₁ - r₂).val then
            ν₂ r₁ * ν₂ r₂ * (stdChar N (cosetFreq A₁ A₂ η₁ 0 * (r₁ - r₂))).re
          else 0) ≤
      ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
        if 3 ^ A₂ ∣ (r₁ - r₂).val then ν₂ r₁ * ν₂ r₂ else 0 := by
    have hsum1 : ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
          (if 3 ^ A₂ ∣ (r₁ - r₂).val then
            ν₂ r₁ * ν₂ r₂ * (stdChar N (cosetFreq A₁ A₂ η₁ 0 * (r₁ - r₂))).re
          else 0) ≤
        ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
          if 3 ^ A₂ ∣ (r₁ - r₂).val then ν₂ r₁ * ν₂ r₂ else 0 :=
      Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => hpt r₁ r₂
    have hconst : ∑ _j ∈ Finset.range (2 * T + 1),
          ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
            (if 3 ^ A₂ ∣ (r₁ - r₂).val then
              ν₂ r₁ * ν₂ r₂ * (stdChar N (cosetFreq A₁ A₂ η₁ 0 * (r₁ - r₂))).re
            else 0) =
        (2 * (T : ℝ) + 1) * ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
          (if 3 ^ A₂ ∣ (r₁ - r₂).val then
            ν₂ r₁ * ν₂ r₂ * (stdChar N (cosetFreq A₁ A₂ η₁ 0 * (r₁ - r₂))).re
          else 0) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    rw [hconst, ← mul_assoc]
    have h2T1_ne : (2 * (T : ℝ) + 1) ≠ 0 := by positivity
    rw [one_div_mul_cancel h2T1_ne, one_mul]
    exact hsum1
  have hdvd_iff : ∀ r₁ r₂ : ZMod N,
      3 ^ A₂ ∣ (r₁ - r₂).val ↔ (ZMod.cast r₁ : ZMod (3 ^ A₂)) = (ZMod.cast r₂ : ZMod (3 ^ A₂)) := by
    intro r₁ r₂
    have hdvd : 3 ^ A₂ ∣ N := Nat.pow_dvd_pow 3 (Nat.le_add_left A₂ A₁)
    rw [← ZMod.natCast_eq_zero_iff (r₁ - r₂).val (3 ^ A₂)]
    have hcast : ((r₁ - r₂).val : ZMod (3 ^ A₂)) = (ZMod.cast (r₁ - r₂) : ZMod (3 ^ A₂)) := by
      conv_rhs => rw [← ZMod.natCast_zmod_val (r₁ - r₂)]
      exact (ZMod.cast_natCast hdvd _).symm
    have hsub_cast : (ZMod.cast (r₁ - r₂) : ZMod (3 ^ A₂)) =
        (ZMod.cast r₁ : ZMod (3 ^ A₂)) - (ZMod.cast r₂ : ZMod (3 ^ A₂)) :=
      map_sub (ZMod.castHom hdvd (ZMod (3 ^ A₂))) r₁ r₂
    rw [hcast, hsub_cast, sub_eq_zero]
  let f₂ : (Fin K₂ → Bool) → ZMod (3 ^ A₂) :=
    fun u₂ => ((2 ^ K₁ * wordC K₂ (extendWord K₂ u₂) : ℕ) : ZMod (3 ^ A₂))
  let ν₂_proj := zmodPushforwardMeasure (3 ^ A₂) U₂ f₂
  have hproj_eq : ∀ x : ZMod (3 ^ A₂),
      ∑ r : ZMod N, (if (ZMod.cast r : ZMod (3 ^ A₂)) = x then ν₂ r else 0) = ν₂_proj x := by
    intro x
    have hU2_neR : (U₂.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hU2_ne.card_pos).ne'
    let g : (Fin K₂ → Bool) → ZMod N := fun u₂ => ((2 ^ K₁ * wordC K₂ (extendWord K₂ u₂) : ℕ) : ZMod N)
    have hcast_g : ∀ u₂, (ZMod.cast (g u₂) : ZMod (3 ^ A₂)) = f₂ u₂ := fun u₂ => by
      have hdvd : 3 ^ A₂ ∣ N := Nat.pow_dvd_pow 3 (Nat.le_add_left A₂ A₁)
      exact ZMod.cast_natCast hdvd _
    have hν2_eq : ∀ r : ZMod N, ν₂ r = ((U₂.filter (fun u₂ => g u₂ = r)).card : ℝ) / (U₂.card : ℝ) := by
      intro r; dsimp [ν₂, wordCScaledThreeAdicMeasure, zmodPushforwardMeasure, g]
      exact ite_eq_left_iff.mpr fun h => (h hU2_ne).elim
    have hsum_filt : ∑ r : ZMod N,
          (if (ZMod.cast r : ZMod (3 ^ A₂)) = x then (U₂.filter (fun u₂ => g u₂ = r)).card else 0) =
        (U₂.filter (fun u₂ => f₂ u₂ = x)).card := by
      let S_x : Finset (ZMod N) := Finset.univ.filter (fun r : ZMod N => (ZMod.cast r : ZMod (3 ^ A₂)) = x)
      have hite : ∑ r : ZMod N,
            (if (ZMod.cast r : ZMod (3 ^ A₂)) = x then (U₂.filter (fun u₂ => g u₂ = r)).card else 0) =
          ∑ r ∈ S_x, (U₂.filter (fun u₂ => g u₂ = r)).card := by
        rw [Finset.sum_filter]
      rw [hite, ← Finset.card_biUnion]
      · congr 1; ext u₂; simp only [Finset.mem_biUnion, Finset.mem_filter, S_x, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, hrx, hu2, rfl⟩; exact ⟨hu2, (hcast_g u₂).symm.trans hrx⟩
        · rintro ⟨hu2, hx⟩; exact ⟨g u₂, (hcast_g u₂).trans hx, hu2, rfl⟩
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro u₂ hu1 hu2
        exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
    have hR : ∑ r : ZMod N, (if (ZMod.cast r : ZMod (3 ^ A₂)) = x then ν₂ r else 0) =
        ((∑ r : ZMod N, if (ZMod.cast r : ZMod (3 ^ A₂)) = x then
            ((U₂.filter (fun u₂ => g u₂ = r)).card : ℝ) else 0) / (U₂.card : ℝ)) := by
      have hrw : ∀ r : ZMod N,
          (if (ZMod.cast r : ZMod (3 ^ A₂)) = x then ν₂ r else 0) =
          (if (ZMod.cast r : ZMod (3 ^ A₂)) = x then
            ((U₂.filter (fun u₂ => g u₂ = r)).card : ℝ) else 0) / (U₂.card : ℝ) := fun r => by
        rw [hν2_eq r]; split_ifs <;> simp
      simp_rw [hrw, ← Finset.sum_div]
    rw [hR]
    have hsum_cast : (∑ r : ZMod N, if (ZMod.cast r : ZMod (3 ^ A₂)) = x then
          ((U₂.filter (fun u₂ => g u₂ = r)).card : ℝ) else 0) =
        ((U₂.filter (fun u₂ => f₂ u₂ = x)).card : ℝ) := by
      have hs : ∑ r : ZMod N, (if (ZMod.cast r : ZMod (3 ^ A₂)) = x then
            ((U₂.filter (fun u₂ => g u₂ = r)).card : ℝ) else 0) =
          ((∑ r : ZMod N, if (ZMod.cast r : ZMod (3 ^ A₂)) = x then
            (U₂.filter (fun u₂ => g u₂ = r)).card else 0 : ℕ) : ℝ) := by
        push_cast; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> rfl
      rw [hs, hsum_filt]
    rw [hsum_cast]
    dsimp [ν₂_proj, zmodPushforwardMeasure]
    exact (ite_eq_left_iff.mpr fun h => (h hU2_ne).elim).symm
  have hsum_proj_eq : ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
        (if 3 ^ A₂ ∣ (r₁ - r₂).val then ν₂ r₁ * ν₂ r₂ else 0) =
      ∑ x : ZMod (3 ^ A₂), ν₂_proj x ^ 2 := by
    have hsplit : ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
          (if 3 ^ A₂ ∣ (r₁ - r₂).val then ν₂ r₁ * ν₂ r₂ else 0) =
        ∑ r₁ : ZMod N, ∑ r₂ : ZMod N, ∑ x : ZMod (3 ^ A₂),
          if (ZMod.cast r₁ : ZMod (3 ^ A₂)) = x ∧ (ZMod.cast r₂ : ZMod (3 ^ A₂)) = x
          then ν₂ r₁ * ν₂ r₂ else 0 := by
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      have hiff := hdvd_iff r₁ r₂
      by_cases hd : 3 ^ A₂ ∣ (r₁ - r₂).val
      · have hcast_eq : (ZMod.cast r₁ : ZMod (3 ^ A₂)) = (ZMod.cast r₂ : ZMod (3 ^ A₂)) := hiff.mp hd
        simp only [hd, ↓reduceIte]
        have huniq : ∑ x : ZMod (3 ^ A₂),
              (if (ZMod.cast r₁ : ZMod (3 ^ A₂)) = x ∧ (ZMod.cast r₂ : ZMod (3 ^ A₂)) = x
                then ν₂ r₁ * ν₂ r₂ else 0) =
            ∑ x : ZMod (3 ^ A₂),
              if x = (ZMod.cast r₂ : ZMod (3 ^ A₂)) then ν₂ r₁ * ν₂ r₂ else 0 := by
          refine Finset.sum_congr rfl fun x _ => by
            rw [hcast_eq]
            by_cases hx : x = (ZMod.cast r₂ : ZMod (3 ^ A₂))
            · simp only [hx, ↓reduceIte, and_self]
            · have hnot' : ¬ ((ZMod.cast r₂ : ZMod (3 ^ A₂)) = x ∧
                  (ZMod.cast r₂ : ZMod (3 ^ A₂)) = x) := fun h => hx h.1.symm
              simp only [hnot', hx, ↓reduceIte]
        rw [huniq, Finset.sum_ite_eq']
        simp
      · have hcast_ne : (ZMod.cast r₁ : ZMod (3 ^ A₂)) ≠ (ZMod.cast r₂ : ZMod (3 ^ A₂)) :=
          fun h => hd (hiff.mpr h)
        simp only [hd, ↓reduceIte]
        exact (Finset.sum_eq_zero fun x _ => by
          have hnot : ¬ ((ZMod.cast r₁ : ZMod (3 ^ A₂)) = x ∧
              (ZMod.cast r₂ : ZMod (3 ^ A₂)) = x) := fun ⟨h1, h2⟩ => hcast_ne (h1.trans h2.symm)
          simp only [hnot, ↓reduceIte]).symm
    rw [hsplit]
    have hsw : ∑ r₁ : ZMod N, ∑ r₂ : ZMod N, ∑ x : ZMod (3 ^ A₂),
          (if (ZMod.cast r₁ : ZMod (3 ^ A₂)) = x ∧ (ZMod.cast r₂ : ZMod (3 ^ A₂)) = x
            then ν₂ r₁ * ν₂ r₂ else 0) =
        ∑ x : ZMod (3 ^ A₂), ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
          (if (ZMod.cast r₁ : ZMod (3 ^ A₂)) = x ∧ (ZMod.cast r₂ : ZMod (3 ^ A₂)) = x
            then ν₂ r₁ * ν₂ r₂ else 0) := by
      have h1 : ∀ r₁ : ZMod N, ∑ r₂ : ZMod N, ∑ x : ZMod (3 ^ A₂),
            (if (ZMod.cast r₁ : ZMod (3 ^ A₂)) = x ∧ (ZMod.cast r₂ : ZMod (3 ^ A₂)) = x
              then ν₂ r₁ * ν₂ r₂ else 0) =
          ∑ x : ZMod (3 ^ A₂), ∑ r₂ : ZMod N,
            (if (ZMod.cast r₁ : ZMod (3 ^ A₂)) = x ∧ (ZMod.cast r₂ : ZMod (3 ^ A₂)) = x
              then ν₂ r₁ * ν₂ r₂ else 0) := fun _ => Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    calc ∑ r₁ : ZMod N, ∑ r₂ : ZMod N, ∑ x : ZMod (3 ^ A₂),
          (if (ZMod.cast r₁ : ZMod (3 ^ A₂)) = x ∧ (ZMod.cast r₂ : ZMod (3 ^ A₂)) = x
            then ν₂ r₁ * ν₂ r₂ else 0)
        = ∑ x : ZMod (3 ^ A₂), ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
            (if (ZMod.cast r₁ : ZMod (3 ^ A₂)) = x ∧ (ZMod.cast r₂ : ZMod (3 ^ A₂)) = x
              then ν₂ r₁ * ν₂ r₂ else 0) := hsw
      _ = ∑ x : ZMod (3 ^ A₂), ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
            (if (ZMod.cast r₁ : ZMod (3 ^ A₂)) = x then ν₂ r₁ else 0) *
              (if (ZMod.cast r₂ : ZMod (3 ^ A₂)) = x then ν₂ r₂ else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r₁ _ =>
            Finset.sum_congr rfl fun r₂ _ => ?_
          by_cases h1 : (ZMod.cast r₁ : ZMod (3 ^ A₂)) = x <;>
            by_cases h2 : (ZMod.cast r₂ : ZMod (3 ^ A₂)) = x <;>
            simp [h1, h2]
      _ = ∑ x : ZMod (3 ^ A₂),
            (∑ r₁ : ZMod N, if (ZMod.cast r₁ : ZMod (3 ^ A₂)) = x then ν₂ r₁ else 0) *
              (∑ r₂ : ZMod N, if (ZMod.cast r₂ : ZMod (3 ^ A₂)) = x then ν₂ r₂ else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r₁ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x : ZMod (3 ^ A₂), ν₂_proj x ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => by rw [hproj_eq x, sq]
  have hfib_cap : ∀ x : ZMod (3 ^ A₂), (U₂.filter (fun u₂ => f₂ u₂ = x)).card ≤ 3 * A₂ := fun x => by
    rcases isUnit_two_pow_mod_three_pow_pi K₁ A₂ with ⟨u2k, hu2k⟩
    have heq_f : U₂.filter (fun u₂ => f₂ u₂ = x) =
        U₂.filter (fun u₂ => (wordC K₂ (extendWord K₂ u₂) : ZMod (3 ^ A₂)) = (u2k⁻¹ : ZMod (3 ^ A₂)) * x) := by
      ext u₂
      simp only [Finset.mem_filter, f₂, Nat.cast_mul]
      rw [← hu2k]
      refine and_congr_right fun _ => ?_
      constructor <;> intro heq
      · calc (wordC K₂ (extendWord K₂ u₂) : ZMod (3 ^ A₂))
            = (u2k⁻¹ : ZMod (3 ^ A₂)) * ((u2k : ZMod (3 ^ A₂)) *
                (wordC K₂ (extendWord K₂ u₂) : ZMod (3 ^ A₂))) := by
              rw [← mul_assoc]; simp
          _ = (u2k⁻¹ : ZMod (3 ^ A₂)) * x := by rw [heq]
      · calc (u2k : ZMod (3 ^ A₂)) * (wordC K₂ (extendWord K₂ u₂) : ZMod (3 ^ A₂))
            = (u2k : ZMod (3 ^ A₂)) * ((u2k⁻¹ : ZMod (3 ^ A₂)) * x) := by rw [heq]
          _ = x := by rw [← mul_assoc]; simp
    rw [heq_f]
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hU2_sub)).trans
      (w113TubeStrip_three_adic_fibre_card_le a_base₂ W_strip hW2 K₂ A₂ hA2 _)
  have hl2_le := three_adic_l2_le_div_card_of_fibre_cap (3 ^ A₂) U₂ hU2_ne f₂ (3 * A₂) hfib_cap
  have hrw : ((3 * A₂ : ℕ) : ℝ) / (U₂.card : ℝ) = 3 * (A₂ : ℝ) / (U₂.card : ℝ) := by
    push_cast; rfl
  exact hdrop.trans (hsum_proj_eq ▸ (hl2_le.trans_eq hrw))

/-- **Zero-Mode Lower Bound (`0` Premises, `#511`):**
For any probability measure `ν₂` on `ZMod (3^{A₁ + A₂})`,
`(2 * T + 1) / 3^{A₂} ≤ cosetFibreFejerAvg A₁ A₂ T s ν₂ 0`, and when `T = (2 * 3^{A₁ + A₂}) / 2^M`,
`2 * 3^{A₁} / 2^M ≤ cosetFibreFejerAvg A₁ A₂ T s ν₂ 0`, formalising why phase cancellation from
`η₁ ≠ 0` is mandatory whenever `3^{A₁} ≥ 2^M`. -/
theorem cosetFibreFejerAvg_zero_mode_lower_bound (A₁ A₂ T M : ℕ) (s : ZMod (3 ^ (A₁ + A₂)))
    (ν₂ : ZMod (3 ^ (A₁ + A₂)) → ℝ) (hν₂_sum : ∑ r, ν₂ r = 1) :
    (2 * (T : ℝ) + 1) / (3 : ℝ) ^ A₂ ≤ cosetFibreFejerAvg A₁ A₂ T s ν₂ 0 ∧
      (T = (2 * 3 ^ (A₁ + A₂)) / 2 ^ M →
        2 * (3 : ℝ) ^ A₁ / (2 : ℝ) ^ M ≤ cosetFibreFejerAvg A₁ A₂ T s ν₂ 0) := by
  let N := 3 ^ (A₁ + A₂)
  have hcos0 : cosetFreq A₁ A₂ 0 0 = 0 := by simp [cosetFreq]
  have hft0 : ‖zmodFT N ν₂ (cosetFreq A₁ A₂ 0 0)‖ ^ 2 = 1 := by
    rw [hcos0]
    have h1 : zmodFT N ν₂ 0 = 1 := by
      unfold zmodFT
      simp only [zero_mul, stdChar_zero, mul_one]
      exact_mod_cast hν₂_sum
    rw [h1, norm_one, one_pow]
  have hk0 : fejerBohrKernel N T s (cosetFreq A₁ A₂ 0 0) = 2 * (T : ℝ) + 1 := by
    rw [hcos0]
    unfold fejerBohrKernel
    rw [zmodFT_fejerStepIndicator_eq_geom]
    simp only [zero_mul, stdChar_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    have hne : (2 * (T : ℝ) + 1) ≠ 0 := by positivity
    have hn : ‖((2 * T + 1 : ℕ) : ℂ)‖ = 2 * (T : ℝ) + 1 := by
      have hc : (((2 * T + 1 : ℕ) : ℝ) : ℂ) = ((2 * T + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [← hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      push_cast; rfl
    rw [hn, sq, mul_div_cancel_right₀ _ hne]
  have hlb : (2 * (T : ℝ) + 1) / (3 : ℝ) ^ A₂ ≤ cosetFibreFejerAvg A₁ A₂ T s ν₂ 0 := by
    unfold cosetFibreFejerAvg
    have hterm_nn : ∀ η₂ : ZMod (3 ^ A₂), 0 ≤
        ‖zmodFT N ν₂ (cosetFreq A₁ A₂ 0 η₂)‖ ^ 2 * fejerBohrKernel N T s (cosetFreq A₁ A₂ 0 η₂) :=
      fun _ => mul_nonneg (sq_nonneg _) (fejerBohrKernel_nonneg _ _ _ _)
    have hsingle := Finset.single_le_sum (fun η₂ _ => hterm_nn η₂) (Finset.mem_univ (0 : ZMod (3 ^ A₂)))
    have hmul := mul_le_mul_of_nonneg_left hsingle (by positivity : 0 ≤ 1 / (3 : ℝ) ^ A₂)
    rw [hft0, hk0, one_mul, one_div_mul_eq_div] at hmul
    exact hmul
  refine ⟨hlb, fun hT => ?_⟩
  have hdiv_T : 2 * (3 : ℝ) ^ (A₁ + A₂) ≤ (2 * (T : ℝ) + 1) * (2 : ℝ) ^ M := by
    have hnat_lt : 2 * 3 ^ (A₁ + A₂) < (T + 1) * 2 ^ M := by
      have h2M_pos : 0 < 2 ^ M := pow_pos (by decide) M
      have hdm := Nat.div_add_mod (2 * 3 ^ (A₁ + A₂)) (2 ^ M)
      have hmod := Nat.mod_lt (2 * 3 ^ (A₁ + A₂)) h2M_pos
      rw [hT]; nlinarith
    have hR : 2 * (3 : ℝ) ^ (A₁ + A₂) ≤ ((T : ℝ) + 1) * (2 : ℝ) ^ M := by exact_mod_cast hnat_lt.le
    have hT_le : (T : ℝ) + 1 ≤ 2 * (T : ℝ) + 1 := by linarith
    exact hR.trans (mul_le_mul_of_nonneg_right hT_le (pow_nonneg (by norm_num) M))
  have h3pow : (3 : ℝ) ^ (A₁ + A₂) = (3 : ℝ) ^ A₁ * (3 : ℝ) ^ A₂ := pow_add 3 A₁ A₂
  have h3A2_pos : (0 : ℝ) < (3 : ℝ) ^ A₂ := by positivity
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hfrac : 2 * (3 : ℝ) ^ A₁ / (2 : ℝ) ^ M ≤ (2 * (T : ℝ) + 1) / (3 : ℝ) ^ A₂ := by
    rw [div_le_div_iff₀ h2M_pos h3A2_pos]
    linarith [hdiv_T, h3pow]
  exact hfrac.trans hlb

/-- **Principal Declaration `#511` (`Track 75C`: Subgroup Fourier Inversion & Diagonal Split):** -/
theorem w113_three_adic_coset_fibre_physical_inversion_and_diagonal_split :
    (∀ (A₁ A₂ : ℕ) (z : ZMod (3 ^ (A₁ + A₂))),
      ∑ η₂ : ZMod (3 ^ A₂), stdChar (3 ^ (A₁ + A₂)) (cosetFreq A₁ A₂ 0 η₂ * z) =
        if 3 ^ A₂ ∣ z.val then ((3 ^ A₂ : ℕ) : ℂ) else 0) ∧
    (∀ (A₁ A₂ T : ℕ) (s : ZMod (3 ^ (A₁ + A₂))) (ν₂ : ZMod (3 ^ (A₁ + A₂)) → ℝ)
      (η₁ : ZMod (3 ^ A₁)),
      cosetFibreFejerAvg A₁ A₂ T s ν₂ η₁ =
        (1 / (2 * (T : ℝ) + 1)) *
          ∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
            ∑ r₁ : ZMod (3 ^ (A₁ + A₂)), ∑ r₂ : ZMod (3 ^ (A₁ + A₂)),
              if 3 ^ A₂ ∣ (r₁ - r₂ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod (3 ^ (A₁ + A₂))) * s).val then
                ν₂ r₁ * ν₂ r₂ *
                  (stdChar (3 ^ (A₁ + A₂)) (cosetFreq A₁ A₂ η₁ 0 *
                    (r₁ - r₂ + (((j₁ : ℤ) - j₂ : ℤ) : ZMod (3 ^ (A₁ + A₂))) * s))).re
              else 0) ∧
    (∀ (a_base₂ W_strip : ℝ), W_strip < 2 →
      ∀ (K₁ K₂ T A₁ A₂ : ℕ), 1 ≤ A₂ →
      ∀ (U₂ : Finset (Fin K₂ → Bool)), U₂.Nonempty → U₂ ⊆ w113TubeStrip a_base₂ W_strip K₂ A₂ →
      ∀ (η₁ : ZMod (3 ^ A₁)),
      let N := 3 ^ (A₁ + A₂)
      let ν₂ := wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂
      (1 / (2 * (T : ℝ) + 1)) *
        ∑ _j ∈ Finset.range (2 * T + 1),
          ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
            (if 3 ^ A₂ ∣ (r₁ - r₂).val then
              ν₂ r₁ * ν₂ r₂ * (stdChar N (cosetFreq A₁ A₂ η₁ 0 * (r₁ - r₂))).re
            else 0) ≤
        3 * (A₂ : ℝ) / (U₂.card : ℝ)) ∧
    (∀ (A₁ A₂ T M : ℕ) (s : ZMod (3 ^ (A₁ + A₂)))
      (ν₂ : ZMod (3 ^ (A₁ + A₂)) → ℝ), ∑ r, ν₂ r = 1 →
      (2 * (T : ℝ) + 1) / (3 : ℝ) ^ A₂ ≤ cosetFibreFejerAvg A₁ A₂ T s ν₂ 0 ∧
        (T = (2 * 3 ^ (A₁ + A₂)) / 2 ^ M →
          2 * (3 : ℝ) ^ A₁ / (2 : ℝ) ^ M ≤ cosetFibreFejerAvg A₁ A₂ T s ν₂ 0)) :=
  ⟨sum_stdChar_cosetFreq_zero,
   cosetFibreFejerAvg_eq_physical_sum,
   fun a W hW K₁ K₂ T A₁ A₂ hA2 U₂ hne hsub η₁ =>
     cosetFibreFejerAvg_diag_le_three_A2_div_card a W hW K₁ K₂ T A₁ A₂ hA2 U₂ hne hsub η₁,
   cosetFibreFejerAvg_zero_mode_lower_bound⟩

end CollatzAnalytic.W113ThreeAdicCosetFibrePhysicalInversionAndDiagonalSplitCore

-- APAF Bioinformatics | W113ThreeAdicCosetFibrePhysicalInversionAndDiagonalSplitCore.lean | Approved | 2026-12-17
