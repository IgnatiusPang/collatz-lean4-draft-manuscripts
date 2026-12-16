/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113BohrProgressionUpperTailDischargeAndSmallBallDiophantineCore

/-!
# Adaptive-Cut Centered `L⁴ × L⁴` Bohr-Progression Decoupling (`Track 78A`, `#521`)

Bypasses `DE-0161` (prefix additive-energy `3^{-A₁}` plateau floor), `DE-0162` (strip-diagonal
`1 / |U₂|²` floor), `DE-0163`/`DE-0164` (`L^∞` spike/coset blow-up), and `DE-0165` (balanced-cut
prefix-peeling saturation) by decoupling the `1D` Bohr progression via a **zero-coset-free,
centered `L⁴ × L⁴` Cauchy-Schwarz inequality** at an adaptive prefix cut `L' < 3^{A₁}`:

1. **Centered `3`-Adic `L⁴` Variance Identity (`0` Premises):**
   Defines `centeredThreeAdicL4Energy N ν := (1 / N) ∑_{ξ ≠ 0} ‖FT ν ξ‖⁴` and proves
   `centeredThreeAdicL4Energy_eq_conv_variance`:
   `centeredThreeAdicL4Energy N ν = ∑ x, (ν * ν)(x)² - 1 / N = ∑ x, ((ν * ν)(x) - 1 / N)² ≥ 0`.
2. **Zero-Coset-Free Prefix Bohr `L⁴` Embedding (`0` Premises):**
   `adaptive_cut_prefix_bohr_l4_le_centered_energy`: whenever `1 ≤ L' < 3^{A₁}`, the map
   `k ↦ k s₁⁻¹ mod 3^{A₁}` injects `Icc 1 L'` into nonzero frequencies, giving
   `(1 / L') ∑_{k = 1}^{L'} ‖FT ν₁ (k s₁⁻¹)‖⁴ ≤ (3^{A₁} / L') * centeredThreeAdicL4Energy (3^{A₁}) ν₁`.
3. **Principal Declaration `#521` (`w113_adaptive_cut_centered_l4_bohr_decoupling`):**
   Combines exact `#510` Fourier product factorisation with `L⁴ × L⁴` Cauchy-Schwarz across
   `Icc 1 L'`, bounding `(1 / L') ∑_{k=1}^{L'} ‖FT ν_{U₁×U₂} (k s⁻¹)‖²` by the geometric mean
   of the centered `3`-adic prefix `L⁴` variance and the suffix Bohr `L⁴` average.
-/

namespace CollatzAnalytic.W113AdaptiveCutCenteredL4BohrDecouplingCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core
open CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore
open CollatzAnalytic.W113ThreeAdicWordCTowerSubmultiplicativityCore
open CollatzAnalytic.W113DE0163FourierSpikeBarrierAndDirectTwoToThreeAdicL2DualityCore
open CollatzAnalytic.W113ThreeAdicFejerBohrKernelDualityCore
open CollatzAnalytic.W113ThreeAdicWordCInjectivityAndDiagonalL2CapCore
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreBase
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreCore
open CollatzAnalytic.W113BohrProgressionProductDecouplingAnd135ExpulsionCore

/-! ## 1. Centered `3`-Adic `L⁴` Energy & Exact Convolution Variance Identity (`0` Premises) -/

/-- Centered (zero-mode-subtracted) `L⁴` Fourier energy on `ZMod N`:
`(1 / N) * ∑_{ξ ≠ 0} ‖zmodFT N ν ξ‖⁴`. -/
noncomputable def centeredThreeAdicL4Energy (N : ℕ) [NeZero N] (ν : ZMod N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ ξ ∈ Finset.univ.erase (0 : ZMod N), ‖zmodFT N ν ξ‖ ^ 4

lemma centeredThreeAdicL4Energy_nonneg (N : ℕ) [NeZero N] (ν : ZMod N → ℝ) :
    0 ≤ centeredThreeAdicL4Energy N ν := by
  unfold centeredThreeAdicL4Energy
  positivity

private lemma addGroupConv_self_sum_eq_one {N : ℕ} [NeZero N] (ν : ZMod N → ℝ)
    (hν_sum : ∑ r : ZMod N, ν r = 1) :
    ∑ x : ZMod N, addGroupConv ν ν x = 1 := by
  unfold addGroupConv
  rw [Finset.sum_comm]
  have hinner : ∀ y : ZMod N, (∑ x : ZMod N, ν y * ν (x - y)) = ν y := fun y => by
    rw [← Finset.mul_sum]
    have hshift : ∑ x : ZMod N, ν (x - y) = ∑ z : ZMod N, ν z :=
      Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ => rfl
    rw [hshift, hν_sum, mul_one]
  simp_rw [hinner, hν_sum]

/-- **Exact Centered `3`-Adic `L⁴` Convolution Variance Identity (`0` Premises, `#521`):**
For any real probability measure `ν` on `ZMod N` (`1 ≤ N`, `∑ ν = 1`),
`centeredThreeAdicL4Energy N ν = (∑ x, (ν * ν)(x)²) - 1 / N = ∑ x, ((ν * ν)(x) - 1 / N)²`. -/
theorem centeredThreeAdicL4Energy_eq_conv_variance {N : ℕ} [NeZero N] (hN : 1 ≤ N)
    (ν : ZMod N → ℝ) (hν_sum : ∑ r : ZMod N, ν r = 1) :
    centeredThreeAdicL4Energy N ν = (∑ x : ZMod N, addGroupConv ν ν x ^ 2) - 1 / (N : ℝ) ∧
    centeredThreeAdicL4Energy N ν = ∑ x : ZMod N, (addGroupConv ν ν x - 1 / (N : ℝ)) ^ 2 := by
  have hplanch := zmod_addGroupConv_plancherel_dc_ac_identity (N := N) hN ν ν
  rw [hν_sum] at hplanch
  have hpow4 : ∑ ξ ∈ Finset.univ.erase (0 : ZMod N), ‖zmodFT N ν ξ‖ ^ 2 * ‖zmodFT N ν ξ‖ ^ 2 =
      ∑ ξ ∈ Finset.univ.erase (0 : ZMod N), ‖zmodFT N ν ξ‖ ^ 4 := by
    refine Finset.sum_congr rfl fun ξ _ => by ring
  rw [hpow4] at hplanch
  have hconv_id : (∑ x : ZMod N, addGroupConv ν ν x ^ 2) =
      1 / (N : ℝ) + centeredThreeAdicL4Energy N ν := by
    unfold centeredThreeAdicL4Energy
    linarith [hplanch]
  have h1 : centeredThreeAdicL4Energy N ν = (∑ x : ZMod N, addGroupConv ν ν x ^ 2) - 1 / (N : ℝ) := by
    linarith [hconv_id]
  have hsum_conv := addGroupConv_self_sum_eq_one ν hν_sum
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvar_exp : ∑ x : ZMod N, (addGroupConv ν ν x - 1 / (N : ℝ)) ^ 2 =
      (∑ x : ZMod N, addGroupConv ν ν x ^ 2) - 1 / (N : ℝ) := by
    have hpt : ∀ x : ZMod N, (addGroupConv ν ν x - 1 / (N : ℝ)) ^ 2 =
        addGroupConv ν ν x ^ 2 - (2 / (N : ℝ)) * addGroupConv ν ν x + (1 / (N : ℝ)) ^ 2 :=
      fun x => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_conv]
    have hconst : ∑ _x : ZMod N, (1 / (N : ℝ)) ^ 2 = 1 / (N : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card N, nsmul_eq_mul]
      field_simp [hN_ne]
    rw [hconst]
    ring
  exact ⟨h1, h1.trans hvar_exp.symm⟩

/-! ## 2. Zero-Coset-Free Prefix Embedding & `L⁴ × L⁴` Decoupling (`0` Premises) -/

/-- **Zero-Coset-Free Prefix Bohr `L⁴` Embedding (`0` Premises, `#521`):**
Whenever `1 ≤ A₁`, `1 ≤ L' < 3^{A₁}`, and `s_inv₁ * s₁ = 1`, the progression `k ↦ k s₁⁻¹ mod 3^{A₁}`
injects `Icc 1 L'` into nonzero frequencies, avoiding `k ≡ 0 (mod 3^{A₁})` completely. -/
theorem adaptive_cut_prefix_bohr_l4_le_centered_energy (A₁ L' : ℕ) (_hA1 : 1 ≤ A₁)
    (hL' : 1 ≤ L') (hL'_lt : L' < 3 ^ A₁)
    (s₁ s_inv₁ : ZMod (3 ^ A₁)) (hinv₁ : s_inv₁ * s₁ = 1) (ν₁ : ZMod (3 ^ A₁) → ℝ) :
    (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
        ‖zmodFT (3 ^ A₁) ν₁ (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 4 ≤
      ((3 : ℝ) ^ A₁ / (L' : ℝ)) * centeredThreeAdicL4Energy (3 ^ A₁) ν₁ := by
  let f : ℕ → ZMod (3 ^ A₁) := fun k => ((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁
  have hinj : Set.InjOn f ((Finset.Icc (1 : ℕ) L' : Finset ℕ) : Set ℕ) := by
    intro k₁ hk1 k₂ hk2 heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hk1 hk2
    dsimp only [f] at heq
    have hmul : (((k₁ : ℕ) : ZMod (3 ^ A₁)) * s_inv₁) * s₁ =
        (((k₂ : ℕ) : ZMod (3 ^ A₁)) * s_inv₁) * s₁ := by rw [heq]
    rw [mul_assoc, hinv₁, mul_one, mul_assoc, hinv₁, mul_one] at hmul
    have hv := congrArg ZMod.val hmul
    rwa [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hk1.2.trans_lt hL'_lt), Nat.mod_eq_of_lt (hk2.2.trans_lt hL'_lt)] at hv
  have hmaps : (Finset.Icc (1 : ℕ) L').image f ⊆ Finset.univ.erase (0 : ZMod (3 ^ A₁)) := by
    intro η hη
    rcases Finset.mem_image.mp hη with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    refine Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩
    dsimp only [f] at h0
    have hmul : (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁) * s₁ = 0 := by rw [h0, zero_mul]
    rw [mul_assoc, hinv₁, mul_one] at hmul
    have hv := congrArg ZMod.val hmul
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hk.2.trans_lt hL'_lt), ZMod.val_zero] at hv
    omega
  have hsum_le : ∑ k ∈ Finset.Icc (1 : ℕ) L', ‖zmodFT (3 ^ A₁) ν₁ (f k)‖ ^ 4 ≤
      ∑ η ∈ Finset.univ.erase (0 : ZMod (3 ^ A₁)), ‖zmodFT (3 ^ A₁) ν₁ η‖ ^ 4 := by
    rw [← Finset.sum_image (f := fun η => ‖zmodFT (3 ^ A₁) ν₁ η‖ ^ 4) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
  have h3A1_ne : ((3 : ℝ) ^ A₁) ≠ 0 := by positivity
  have hcent_eq : ∑ η ∈ Finset.univ.erase (0 : ZMod (3 ^ A₁)), ‖zmodFT (3 ^ A₁) ν₁ η‖ ^ 4 =
      (3 : ℝ) ^ A₁ * centeredThreeAdicL4Energy (3 ^ A₁) ν₁ := by
    unfold centeredThreeAdicL4Energy
    have hcast : ((3 ^ A₁ : ℕ) : ℝ) = (3 : ℝ) ^ A₁ := by push_cast; rfl
    rw [hcast]
    field_simp [h3A1_ne]
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.mpr hL'
  calc (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L', ‖zmodFT (3 ^ A₁) ν₁ (f k)‖ ^ 4
      ≤ (1 / (L' : ℝ)) * ((3 : ℝ) ^ A₁ * centeredThreeAdicL4Energy (3 ^ A₁) ν₁) := by
        rw [← hcent_eq]
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((3 : ℝ) ^ A₁ / (L' : ℝ)) * centeredThreeAdicL4Energy (3 ^ A₁) ν₁ := by ring

/-- **Adaptive-Cut Centered `L⁴ × L⁴` Bohr-Progression Decoupling (`0` Premises, `#521`):**
Combines `#510` product Fourier factorisation with `L⁴ × L⁴` Cauchy-Schwarz across `Icc 1 L'`
(`1 ≤ L' < 3^{A₁}`), bounding the product Bohr average by `sqrt((3^{A₁}/L') E₊^∘(ν₁))` times
`sqrt((1/L') ∑_{k=1}^{L'} ‖FT ν₂ (k s⁻¹)‖⁴)`. -/
theorem w113_adaptive_cut_centered_l4_bohr_decoupling
    (K₁ K₂ A₁ A₂ L' : ℕ) (hA1 : 1 ≤ A₁) (hL' : 1 ≤ L') (hL'_lt : L' < 3 ^ A₁)
    (U₁ : Finset (Fin K₁ → Bool)) (U₂ : Finset (Fin K₂ → Bool))
    (hU2_ones : ∀ u₂ ∈ U₂, onesTotal K₂ (extendWord K₂ u₂) = A₂)
    (s_inv : ZMod (3 ^ (A₁ + A₂))) (s₁ s_inv₁ : ZMod (3 ^ A₁))
    (hinv₁ : s_inv₁ * s₁ = 1) (hcast_inv : (ZMod.cast s_inv : ZMod (3 ^ A₁)) = s_inv₁) :
    let ν₁ := wordCThreeAdicMeasure K₁ A₁ U₁
    let ν₂ := wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂
    (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
        ‖zmodFT (3 ^ (A₁ + A₂)) (wordCThreeAdicMeasure (K₁ + K₂) (A₁ + A₂)
          (wordCProductSet U₁ U₂)) (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 2 ≤
      Real.sqrt (((3 : ℝ) ^ A₁ / (L' : ℝ)) * centeredThreeAdicL4Energy (3 ^ A₁) ν₁) *
        Real.sqrt ((1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
          ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 4) := by
  intro ν₁ ν₂
  have hdvd : 3 ^ A₁ ∣ 3 ^ (A₁ + A₂) := Nat.pow_dvd_pow 3 (Nat.le_add_right A₁ A₂)
  have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) L',
      ‖zmodFT (3 ^ (A₁ + A₂)) (wordCThreeAdicMeasure (K₁ + K₂) (A₁ + A₂)
        (wordCProductSet U₁ U₂)) (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 2 =
      ‖zmodFT (3 ^ A₁) ν₁ (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 2 *
        ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 2 := fun k _ => by
    rw [zmodFT_wordCProduct_eq_mul K₁ K₂ A₁ A₂ U₁ U₂ hU2_ones]
    have hcast_prod : (ZMod.cast (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv) : ZMod (3 ^ A₁)) =
        ((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁ := by
      let hom := ZMod.castHom hdvd (ZMod (3 ^ A₁))
      change hom (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv) = _
      rw [map_mul hom, map_natCast hom]
      exact congrArg (((k : ℕ) : ZMod (3 ^ A₁)) * ·) hcast_inv
    rw [hcast_prod, norm_mul, mul_pow]
  rw [Finset.sum_congr rfl hterm]
  let f₁ : ℕ → ℝ := fun k => ‖zmodFT (3 ^ A₁) ν₁ (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 2
  let f₂ : ℕ → ℝ := fun k => ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (1 : ℕ) L') f₁ f₂
  have hf1_pow : ∀ k : ℕ, f₁ k ^ 2 = ‖zmodFT (3 ^ A₁) ν₁ (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 4 :=
    fun k => by dsimp [f₁]; ring
  have hf2_pow : ∀ k : ℕ, f₂ k ^ 2 =
      ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 4 :=
    fun k => by dsimp [f₂]; ring
  simp_rw [hf1_pow, hf2_pow] at hcs
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) L', f₁ k * f₂ k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsqrt_cs : ∑ k ∈ Finset.Icc (1 : ℕ) L', f₁ k * f₂ k ≤
      Real.sqrt (∑ k ∈ Finset.Icc (1 : ℕ) L',
        ‖zmodFT (3 ^ A₁) ν₁ (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 4) *
      Real.sqrt (∑ k ∈ Finset.Icc (1 : ℕ) L',
        ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 4) := by
    have hs := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => by positivity)] at hs
    exact hs
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.mpr hL'
  have hsqrt_avg : (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L', f₁ k * f₂ k ≤
      Real.sqrt ((1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
        ‖zmodFT (3 ^ A₁) ν₁ (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 4) *
      Real.sqrt ((1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
        ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 4) := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt_cs (by positivity : 0 ≤ 1 / (L' : ℝ))
    have hrw1 : (1 / (L' : ℝ)) = Real.sqrt (1 / (L' : ℝ)) * Real.sqrt (1 / (L' : ℝ)) :=
      (Real.mul_self_sqrt (by positivity)).symm
    have h_eq : (1 / (L' : ℝ)) *
        (Real.sqrt (∑ k ∈ Finset.Icc (1 : ℕ) L',
          ‖zmodFT (3 ^ A₁) ν₁ (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 4) *
        Real.sqrt (∑ k ∈ Finset.Icc (1 : ℕ) L',
          ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 4)) =
        Real.sqrt ((1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
          ‖zmodFT (3 ^ A₁) ν₁ (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 4) *
        Real.sqrt ((1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
          ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 4) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 1 / (L' : ℝ)),
        Real.sqrt_mul (by positivity : 0 ≤ 1 / (L' : ℝ))]
      calc (1 / (L' : ℝ)) * (Real.sqrt _ * Real.sqrt _)
          = (Real.sqrt (1 / (L' : ℝ)) * Real.sqrt (1 / (L' : ℝ))) * (Real.sqrt _ * Real.sqrt _) :=
              congrArg (· * _) hrw1
        _ = _ := by ring
    exact hmul.trans_eq h_eq
  have hpref_sqrt : Real.sqrt ((1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
        ‖zmodFT (3 ^ A₁) ν₁ (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 4) ≤
      Real.sqrt (((3 : ℝ) ^ A₁ / (L' : ℝ)) * centeredThreeAdicL4Energy (3 ^ A₁) ν₁) :=
    Real.sqrt_le_sqrt (adaptive_cut_prefix_bohr_l4_le_centered_energy A₁ L' hA1 hL' hL'_lt
      s₁ s_inv₁ hinv₁ ν₁)
  exact hsqrt_avg.trans (mul_le_mul_of_nonneg_right hpref_sqrt (Real.sqrt_nonneg _))

/-! ## 3. Principal Declaration `#521` (`Track 78A`) -/

/-- **Principal Declaration `#521` (`Track 78A`: Adaptive-Cut Centered `L⁴ × L⁴` Bohr Decoupling):**
1. Exact convolution variance identity for `centeredThreeAdicL4Energy`.
2. Zero-coset-free prefix Bohr `L⁴` embedding (`1 ≤ L' < 3^{A₁}`).
3. Adaptive-cut centered `L⁴ × L⁴` Bohr-progression decoupling on product subsets. -/
theorem w113_adaptive_cut_centered_l4_bohr_decoupling_suite :
    (∀ {N : ℕ} [NeZero N], 1 ≤ N → ∀ (ν : ZMod N → ℝ), (∑ r : ZMod N, ν r = 1) →
      centeredThreeAdicL4Energy N ν = (∑ x : ZMod N, addGroupConv ν ν x ^ 2) - 1 / (N : ℝ) ∧
      centeredThreeAdicL4Energy N ν = ∑ x : ZMod N, (addGroupConv ν ν x - 1 / (N : ℝ)) ^ 2) ∧
    (∀ (A₁ L' : ℕ), 1 ≤ A₁ → 1 ≤ L' → L' < 3 ^ A₁ →
      ∀ (s₁ s_inv₁ : ZMod (3 ^ A₁)), s_inv₁ * s₁ = 1 → ∀ (ν₁ : ZMod (3 ^ A₁) → ℝ),
      (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
          ‖zmodFT (3 ^ A₁) ν₁ (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 4 ≤
        ((3 : ℝ) ^ A₁ / (L' : ℝ)) * centeredThreeAdicL4Energy (3 ^ A₁) ν₁) ∧
    (∀ (K₁ K₂ A₁ A₂ L' : ℕ), 1 ≤ A₁ → 1 ≤ L' → L' < 3 ^ A₁ →
      ∀ (U₁ : Finset (Fin K₁ → Bool)) (U₂ : Finset (Fin K₂ → Bool)),
      (∀ u₂ ∈ U₂, onesTotal K₂ (extendWord K₂ u₂) = A₂) →
      ∀ (s_inv : ZMod (3 ^ (A₁ + A₂))) (s₁ s_inv₁ : ZMod (3 ^ A₁)),
      s_inv₁ * s₁ = 1 → (ZMod.cast s_inv : ZMod (3 ^ A₁)) = s_inv₁ →
      let ν₁ := wordCThreeAdicMeasure K₁ A₁ U₁
      let ν₂ := wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂
      (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
          ‖zmodFT (3 ^ (A₁ + A₂)) (wordCThreeAdicMeasure (K₁ + K₂) (A₁ + A₂)
            (wordCProductSet U₁ U₂)) (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 2 ≤
        Real.sqrt (((3 : ℝ) ^ A₁ / (L' : ℝ)) * centeredThreeAdicL4Energy (3 ^ A₁) ν₁) *
          Real.sqrt ((1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
            ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 4)) :=
  ⟨fun hN ν hsum => centeredThreeAdicL4Energy_eq_conv_variance hN ν hsum,
   adaptive_cut_prefix_bohr_l4_le_centered_energy,
   w113_adaptive_cut_centered_l4_bohr_decoupling⟩

end CollatzAnalytic.W113AdaptiveCutCenteredL4BohrDecouplingCore

-- APAF Bioinformatics | W113AdaptiveCutCenteredL4BohrDecouplingCore.lean | Approved | 2026-12-17
