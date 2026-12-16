/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113AdaptiveCutCenteredL4BohrDecouplingCore

/-!
# Centered `L⁴ × L⁴` Expulsion Bridge & Four-Fold Suffix Bohr-Ball Energy (`Track 78B`, `#522`)

Bridges `#521`'s adaptive-cut centered `L⁴ × L⁴` decoupling to both physical `3`-adic geometry
and `[1, 35]` cycle expulsion:

1. **Pure `3`-Adic Prefix & Suffix `L⁴` Interfaces:**
   Defines `W113PrefixCenteredThreeAdicL4Bound` (`centeredThreeAdicL4Energy (3^{A₁}) ν₁ ≤ C₁ (A₁ / |U₁|)²`,
   independent of `M, L', 2^{K+M}`) and `W113SuffixBohrProgressionL4Bound` on `ν₂`.
2. **Four-Fold `3`-Adic Bohr-Ball Additive-Energy Bridge (`0` Premises):**
   Defines `fourFoldBohrBallEnergy` and proves `suffix_bohr_l4_le_fourfold_bohr_ball_energy`:
   whenever `4 * (2 * T + 1) * L' ≤ N` and `s_inv * s = 1`,
   `(1 / L') ∑_{k=1}^{L'} ‖FT ν (k s⁻¹)‖⁴ ≤ (2 N / ((2 T + 1) L')) * fourFoldBohrBallEnergy N (2 T) s ν`.
3. **Principal Declaration `#522` (`w113_centered_l4_discharges_bohr_progression_and_1_35_expulsion`):**
   Combines Track 78A (`#521`) on `L' < 3^{A₁} ≤ 3 L'` with `#519`'s unconditional upper tail
   (`3^A / 4 ≤ L'`) to discharge product-slice Bohr-progression averages, alongside `#515`'s
   `W113BohrProgressionL2Bound → TubeOutputModTwoPowL2BoundAt58` & `[1, 35]` cycle expulsion.
-/

namespace CollatzAnalytic.W113CenteredL4To135ExpulsionAndSuffixBohrL4BridgeCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core
open CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore
open CollatzAnalytic.W113DE0163FourierSpikeBarrierAndDirectTwoToThreeAdicL2DualityCore
open CollatzAnalytic.W113ThreeAdicFejerBohrKernelDualityCore
open CollatzAnalytic.W113ThreeAdicWordCInjectivityAndDiagonalL2CapCore
open CollatzAnalytic.W113ThreeAdicWordCTowerSubmultiplicativityCore
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreBase
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreCore
open CollatzAnalytic.W113ThreeAdicFejerLeeDecayAndHighValuationTailCore
open CollatzAnalytic.W113BohrProgressionProductDecouplingAnd135ExpulsionCore
open CollatzAnalytic.W113BohrProgressionUpperTailDischargeAndSmallBallDiophantineCore
open CollatzAnalytic.W113AdaptiveCutCenteredL4BohrDecouplingCore

/-! ## 1. Centered Prefix & Suffix `L⁴` Bounds and Four-Fold Bohr-Ball Energy -/

/-- Pure `3`-adic centered `L⁴` variance bound on prefix strips (`0` dependence on `M, L', 2^{K+M}`). -/
def W113PrefixCenteredThreeAdicL4Bound : Prop :=
  ∀ W_strip : ℝ, 0 ≤ W_strip → W_strip < 2 →
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ (a_base : ℝ) (K₁ A₁ : ℕ), 1 ≤ A₁ →
        ∀ (U₁ : Finset (Fin K₁ → Bool)), U₁.Nonempty →
          U₁ ⊆ w113TubeStrip a_base W_strip K₁ A₁ →
          centeredThreeAdicL4Energy (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁) ≤
            C₁ * ((A₁ : ℝ) / (U₁.card : ℝ)) ^ 2

/-- Suffix 1D Bohr-progression `L⁴` average bound (`1 ≤ L' < 3^{A₁}`, `L' < 3^{A₁ + A₂} / 4`). -/
def W113SuffixBohrProgressionL4Bound : Prop :=
  ∀ W_strip : ℝ, 0 ≤ W_strip → W_strip < 2 →
    ∃ C₂ : ℝ, 1 ≤ C₂ ∧
      ∀ (a_base : ℝ) (K₁ K₂ A₁ A₂ L' : ℕ), 1 ≤ A₁ → 1 ≤ A₂ →
        1 ≤ L' → L' < 3 ^ A₁ → L' < 3 ^ (A₁ + A₂) / 4 →
        ∀ (U₂ : Finset (Fin K₂ → Bool)), U₂.Nonempty →
          U₂ ⊆ w113TubeStrip a_base W_strip K₂ A₂ →
          ∀ (s_inv : ZMod (3 ^ (A₁ + A₂))),
          (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
              ‖zmodFT (3 ^ (A₁ + A₂)) (wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂)
                (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 4 ≤
            C₂ * ((A₂ : ℝ) / (U₂.card : ℝ)) ^ 2

/-- Four-fold `3`-adic Bohr-ball additive energy `∑_{|t| ≤ T} ∑_r (ν * ν)(r) * (ν * ν)(r + t s)`. -/
noncomputable def fourFoldBohrBallEnergy (N T : ℕ) [NeZero N] (s : ZMod N) (ν : ZMod N → ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
    ∑ r : ZMod N, addGroupConv ν ν r * addGroupConv ν ν (r + (t : ZMod N) * s)

private lemma addGroupConv_self_nonneg {N : ℕ} [NeZero N] (ν : ZMod N → ℝ) (hν_nn : ∀ r, 0 ≤ ν r)
    (x : ZMod N) : 0 ≤ addGroupConv ν ν x := by
  unfold addGroupConv
  exact Finset.sum_nonneg fun y _ => mul_nonneg (hν_nn y) (hν_nn (x - y))

private lemma fejerBohrKernel_bohr_ge_half {N T k : ℕ} [NeZero N]
    (hN_bound : 4 * (2 * T + 1) * k ≤ N) (hk1 : 1 ≤ k) (s s_inv : ZMod N) (hinv : s_inv * s = 1) :
    (2 * (T : ℝ) + 1) / 2 ≤ fejerBohrKernel N T s (((k : ℕ) : ZMod N) * s_inv) := by
  have hk_lt : k < N := by
    have h1 : 1 ≤ 2 * T + 1 := by omega
    have h4 : 4 * k ≤ 4 * (2 * T + 1) * k := by nlinarith
    omega
  let η : ZMod N := ((k : ℕ) : ZMod N) * s_inv
  have hηs : η * s = ((k : ℕ) : ZMod N) := by
    dsimp [η]
    rw [mul_assoc, hinv, mul_one]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hstd_k : stdChar N (η * s) =
      Complex.exp (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [hηs]
    unfold stdChar
    have hk_val : ((k : ℕ) : ZMod N).val = k := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
    rw [hk_val]
    push_cast
    congr 1
    ring
  have hpow : ∀ j : ℕ, (stdChar N (η * s)) ^ j =
      Complex.exp (((2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := fun j => by
    rw [hstd_k, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  let z := zmodFT N (fejerStepIndicator N T s) η
  have hgeom : z = ∑ j ∈ Finset.range (2 * T + 1), (stdChar N (η * s)) ^ j :=
    zmodFT_fejerStepIndicator_eq_geom N T s η
  have hsum_re : z.re = ∑ j ∈ Finset.range (2 * T + 1),
      Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) := by
    rw [hgeom, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpow j, Complex.exp_ofReal_mul_I_re]
  have hsum_im : z.im = ∑ j ∈ Finset.range (2 * T + 1),
      Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) := by
    rw [hgeom, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpow j, Complex.exp_ofReal_mul_I_im]
  have hsum_ge : 2 * (T : ℝ) + 1 ≤ z.re + z.im := by
    rw [hsum_re, hsum_im, ← Finset.sum_add_distrib]
    calc 2 * (T : ℝ) + 1
        = ∑ _j ∈ Finset.range (2 * T + 1), (1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; ring
      _ ≤ ∑ j ∈ Finset.range (2 * T + 1),
            (Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ)) +
              Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j < 2 * T + 1 := Finset.mem_range.mp hj
          have h4jk : 4 * (k : ℝ) * (j : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (by
              calc 4 * k * j ≤ 4 * (2 * T + 1) * k := by nlinarith
                _ ≤ N := hN_bound : 4 * k * j ≤ N)
          have h0 : 0 ≤ 2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ) := by positivity
          have hpi : 2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
            rw [div_le_div_iff₀ hN_pos (by norm_num)]
            nlinarith [Real.pi_pos]
          exact cos_add_sin_ge_one_of_mem_Icc h0 hpi
  have h2T1_pos : (0 : ℝ) < 2 * (T : ℝ) + 1 := by positivity
  have hsq_ge : (2 * (T : ℝ) + 1) ^ 2 ≤ (z.re + z.im) ^ 2 :=
    pow_le_pow_left₀ h2T1_pos.le hsum_ge 2
  have hnorm_sq : (z.re + z.im) ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re - z.im)]
  have hhalf_le : (2 * (T : ℝ) + 1) ^ 2 / 2 ≤ ‖z‖ ^ 2 := by linarith
  unfold fejerBohrKernel
  rw [le_div_iff₀ h2T1_pos]
  linarith [hhalf_le, show ((2 * (T : ℝ) + 1) / 2) * (2 * (T : ℝ) + 1) =
    (2 * (T : ℝ) + 1) ^ 2 / 2 by ring]

/-- **Suffix Bohr `L⁴` Dominated by Four-Fold `3`-Adic Bohr-Ball Energy (`0` Premises, `#522`):**
Whenever `4 * (2 * T + 1) * L' ≤ N` (`1 ≤ N`, `1 ≤ L'`) and `s_inv * s = 1`, for every
non-negative `ν : ZMod N → ℝ`,
`(1 / L') ∑_{k = 1}^{L'} ‖FT ν (k s⁻¹)‖⁴ ≤ (2 N / ((2 T + 1) L')) * fourFoldBohrBallEnergy N (2 T) s ν`. -/
theorem suffix_bohr_l4_le_fourfold_bohr_ball_energy {N T L' : ℕ} [NeZero N] (hN : 1 ≤ N)
    (hL' : 1 ≤ L') (h4 : 4 * (2 * T + 1) * L' ≤ N) (s s_inv : ZMod N) (hinv : s_inv * s = 1)
    (ν : ZMod N → ℝ) (hν_nn : ∀ r, 0 ≤ ν r) :
    (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
        ‖zmodFT N ν (((k : ℕ) : ZMod N) * s_inv)‖ ^ 4 ≤
      (2 * (N : ℝ) / ((2 * (T : ℝ) + 1) * (L' : ℝ))) * fourFoldBohrBallEnergy N (2 * T) s ν := by
  let μ := addGroupConv ν ν
  have hμ_nn : ∀ r : ZMod N, 0 ≤ μ r := fun r => addGroupConv_self_nonneg ν hν_nn r
  have hplanch := zmod_addGroupConv_plancherel_dc_ac_identity (N := N) hN μ (fejerStepIndicator N T s)
  rw [fejerStepIndicator_sum N T s] at hplanch
  have hdc_nn : 0 ≤ (1 / (N : ℝ)) * (∑ x : ZMod N, μ x) ^ 2 * (2 * (T : ℝ) + 1) ^ 2 := by positivity
  have h2T1_pos : (0 : ℝ) < 2 * (T : ℝ) + 1 := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hac_eq : ∑ η ∈ Finset.univ.erase (0 : ZMod N),
        ‖zmodFT N μ η‖ ^ 2 * ‖zmodFT N (fejerStepIndicator N T s) η‖ ^ 2 =
      (2 * (T : ℝ) + 1) * ∑ η ∈ Finset.univ.erase (0 : ZMod N),
        ‖zmodFT N ν η‖ ^ 4 * fejerBohrKernel N T s η := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    have hft_μ : ‖zmodFT N μ η‖ ^ 2 = ‖zmodFT N ν η‖ ^ 4 := by
      dsimp [μ]
      rw [zmodFT_addGroupConv hN, norm_mul]
      ring
    have hfejer_eq : ‖zmodFT N (fejerStepIndicator N T s) η‖ ^ 2 =
        (2 * (T : ℝ) + 1) * fejerBohrKernel N T s η := by
      unfold fejerBohrKernel
      field_simp [h2T1_pos.ne']
    rw [hft_μ, hfejer_eq]
    ring
  have hfejer_le_conv : ((2 * (T : ℝ) + 1) / (N : ℝ)) *
      ∑ η ∈ Finset.univ.erase (0 : ZMod N), ‖zmodFT N ν η‖ ^ 4 * fejerBohrKernel N T s η ≤
      ∑ x : ZMod N, addGroupConv μ (fejerStepIndicator N T s) x ^ 2 := by
    rw [hplanch, hac_eq]
    linarith [hdc_nn, show (1 / (N : ℝ)) * ((2 * (T : ℝ) + 1) * ∑ η ∈ Finset.univ.erase (0 : ZMod N),
        ‖zmodFT N ν η‖ ^ 4 * fejerBohrKernel N T s η) =
      ((2 * (T : ℝ) + 1) / (N : ℝ)) * ∑ η ∈ Finset.univ.erase (0 : ZMod N),
        ‖zmodFT N ν η‖ ^ 4 * fejerBohrKernel N T s η by ring]
  have hconv_le : ∑ x : ZMod N, addGroupConv μ (fejerStepIndicator N T s) x ^ 2 ≤
      (2 * (T : ℝ) + 1) * fourFoldBohrBallEnergy N (2 * T) s ν := by
    rw [addGroupConv_fejerStepIndicator_l2_eq N T s μ]
    have hinner : ∀ j₁ ∈ Finset.range (2 * T + 1),
        ∑ j₂ ∈ Finset.range (2 * T + 1),
          ∑ r : ZMod N, μ r * μ (r + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s) ≤
        fourFoldBohrBallEnergy N (2 * T) s ν := fun j₁ hj1 => by
      have hj1_lt : j₁ < 2 * T + 1 := Finset.mem_range.mp hj1
      let g : ℤ → ℝ := fun t => ∑ r : ZMod N, μ r * μ (r + (t : ZMod N) * s)
      let φ : ℕ → ℤ := fun j₂ => (j₁ : ℤ) - (j₂ : ℤ)
      have hinj_φ : Set.InjOn φ ((Finset.range (2 * T + 1) : Finset ℕ) : Set ℕ) :=
        fun a _ b _ hab => by dsimp [φ] at hab; omega
      have hmaps_φ : (Finset.range (2 * T + 1)).image φ ⊆
          Finset.Icc (-(2 * (T : ℤ))) (2 * (T : ℤ)) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨j₂, hj2, rfl⟩
        have hj2_lt : j₂ < 2 * T + 1 := Finset.mem_range.mp hj2
        rw [Finset.mem_Icc]
        dsimp [φ]
        omega
      have hg_nn : ∀ t : ℤ, 0 ≤ g t := fun t =>
        Finset.sum_nonneg fun r _ => mul_nonneg (hμ_nn r) (hμ_nn (r + (t : ZMod N) * s))
      calc ∑ j₂ ∈ Finset.range (2 * T + 1), g (φ j₂)
          = ∑ t ∈ (Finset.range (2 * T + 1)).image φ, g t :=
            (Finset.sum_image (fun a ha b hb heq => hinj_φ ha hb heq)).symm
        _ ≤ ∑ t ∈ Finset.Icc (-(2 * (T : ℤ))) (2 * (T : ℤ)), g t :=
            Finset.sum_le_sum_of_subset_of_nonneg hmaps_φ fun t _ _ => hg_nn t
        _ = fourFoldBohrBallEnergy N (2 * T) s ν := rfl
    calc ∑ j₁ ∈ Finset.range (2 * T + 1), ∑ j₂ ∈ Finset.range (2 * T + 1),
          ∑ r : ZMod N, μ r * μ (r + (((j₁ : ℤ) - j₂ : ℤ) : ZMod N) * s)
        ≤ ∑ _j₁ ∈ Finset.range (2 * T + 1), fourFoldBohrBallEnergy N (2 * T) s ν :=
          Finset.sum_le_sum hinner
      _ = (2 * (T : ℝ) + 1) * fourFoldBohrBallEnergy N (2 * T) s ν := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hcomb_fejer : ∑ η ∈ Finset.univ.erase (0 : ZMod N),
      ‖zmodFT N ν η‖ ^ 4 * fejerBohrKernel N T s η ≤
      (N : ℝ) * fourFoldBohrBallEnergy N (2 * T) s ν := by
    have h1 := hfejer_le_conv.trans hconv_le
    have hdiv_pos : (0 : ℝ) < (2 * (T : ℝ) + 1) / (N : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (N : ℝ) / (2 * (T : ℝ) + 1))
    have hlhs : ((N : ℝ) / (2 * (T : ℝ) + 1)) * (((2 * (T : ℝ) + 1) / (N : ℝ)) *
        ∑ η ∈ Finset.univ.erase (0 : ZMod N), ‖zmodFT N ν η‖ ^ 4 * fejerBohrKernel N T s η) =
        ∑ η ∈ Finset.univ.erase (0 : ZMod N), ‖zmodFT N ν η‖ ^ 4 * fejerBohrKernel N T s η := by
      field_simp [h2T1_pos.ne', hN_pos.ne']
    have hrhs : ((N : ℝ) / (2 * (T : ℝ) + 1)) * ((2 * (T : ℝ) + 1) * fourFoldBohrBallEnergy N (2 * T) s ν) =
        (N : ℝ) * fourFoldBohrBallEnergy N (2 * T) s ν := by
      field_simp [h2T1_pos.ne']
    linarith [hlhs, hrhs, hmul]
  have h4L' : 4 * L' ≤ N := by
    have h2T : 1 ≤ 2 * T + 1 := by omega
    nlinarith
  let f : ℕ → ZMod N := fun k => ((k : ℕ) : ZMod N) * s_inv
  have hinj_f : Set.InjOn f ((Finset.Icc (1 : ℕ) L' : Finset ℕ) : Set ℕ) := by
    intro k₁ hk1 k₂ hk2 heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hk1 hk2
    dsimp only [f] at heq
    have hmul : (((k₁ : ℕ) : ZMod N) * s_inv) * s = (((k₂ : ℕ) : ZMod N) * s_inv) * s := by rw [heq]
    rw [mul_assoc, hinv, mul_one, mul_assoc, hinv, mul_one] at hmul
    have hv := congrArg ZMod.val hmul
    rwa [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : k₁ < N), Nat.mod_eq_of_lt (by omega : k₂ < N)] at hv
  have hmaps_f : (Finset.Icc (1 : ℕ) L').image f ⊆ Finset.univ.erase (0 : ZMod N) := by
    intro η hη
    rcases Finset.mem_image.mp hη with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    refine Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩
    dsimp only [f] at h0
    have hmul : (((k : ℕ) : ZMod N) * s_inv) * s = 0 := by rw [h0, zero_mul]
    rw [mul_assoc, hinv, mul_one] at hmul
    have hv := congrArg ZMod.val hmul
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < N), ZMod.val_zero] at hv
    omega
  have hbohr_le_full : ((2 * (T : ℝ) + 1) / 2) * ∑ k ∈ Finset.Icc (1 : ℕ) L', ‖zmodFT N ν (f k)‖ ^ 4 ≤
      ∑ η ∈ Finset.univ.erase (0 : ZMod N), ‖zmodFT N ν η‖ ^ 4 * fejerBohrKernel N T s η := by
    have hpt : ∀ k ∈ Finset.Icc (1 : ℕ) L',
        ((2 * (T : ℝ) + 1) / 2) * ‖zmodFT N ν (f k)‖ ^ 4 ≤
          ‖zmodFT N ν (f k)‖ ^ 4 * fejerBohrKernel N T s (f k) := fun k hk => by
      have hk_icc := Finset.mem_Icc.mp hk
      have h4k : 4 * (2 * T + 1) * k ≤ N := by nlinarith [hk_icc.2]
      have hfk := fejerBohrKernel_bohr_ge_half h4k hk_icc.1 s s_inv hinv
      rw [mul_comm ((2 * (T : ℝ) + 1) / 2) _]
      exact mul_le_mul_of_nonneg_left hfk (by positivity)
    have hsum1 : ((2 * (T : ℝ) + 1) / 2) * ∑ k ∈ Finset.Icc (1 : ℕ) L', ‖zmodFT N ν (f k)‖ ^ 4 ≤
        ∑ k ∈ Finset.Icc (1 : ℕ) L', ‖zmodFT N ν (f k)‖ ^ 4 * fejerBohrKernel N T s (f k) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
    have hsum2 : ∑ k ∈ Finset.Icc (1 : ℕ) L', ‖zmodFT N ν (f k)‖ ^ 4 * fejerBohrKernel N T s (f k) ≤
        ∑ η ∈ Finset.univ.erase (0 : ZMod N), ‖zmodFT N ν η‖ ^ 4 * fejerBohrKernel N T s η := by
      rw [← Finset.sum_image (f := fun η => ‖zmodFT N ν η‖ ^ 4 * fejerBohrKernel N T s η) hinj_f]
      exact Finset.sum_le_sum_of_subset_of_nonneg hmaps_f fun η _ _ =>
        mul_nonneg (by positivity) (fejerBohrKernel_nonneg N T s η)
    exact hsum1.trans hsum2
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.mpr hL'
  have hfinal := hbohr_le_full.trans hcomb_fejer
  have hscale_pos : 0 ≤ 2 / ((2 * (T : ℝ) + 1) * (L' : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hfinal hscale_pos
  have hlhs_eq : (2 / ((2 * (T : ℝ) + 1) * (L' : ℝ))) *
      (((2 * (T : ℝ) + 1) / 2) * ∑ k ∈ Finset.Icc (1 : ℕ) L', ‖zmodFT N ν (f k)‖ ^ 4) =
      (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L', ‖zmodFT N ν (f k)‖ ^ 4 := by
    field_simp [h2T1_pos.ne', hL'_pos.ne']
  have hrhs_eq : (2 / ((2 * (T : ℝ) + 1) * (L' : ℝ))) * ((N : ℝ) * fourFoldBohrBallEnergy N (2 * T) s ν) =
      (2 * (N : ℝ) / ((2 * (T : ℝ) + 1) * (L' : ℝ))) * fourFoldBohrBallEnergy N (2 * T) s ν := by
    ring
  linarith [hmul, hlhs_eq, hrhs_eq]

/-! ## 2. Discharging Product-Slice Bohr Averages & `[1, 35]` Expulsion (`#522`) -/

/-- **Centered `L⁴ × L⁴` Discharges Product-Slice Bohr-Progression Averages (`0` Extra Premises, `#522`):**
Combining `W113PrefixCenteredThreeAdicL4Bound` and `W113SuffixBohrProgressionL4Bound` with `#521`
(for `L' < 3^{A₁} ≤ 3 * L'`, `L' < 3^{A₁ + A₂} / 4`) and `#519` (unconditional for `3^{A₁ + A₂} / 4 ≤ L'`)
caps the product-slice Bohr average across the full range `1 ≤ L' ≤ (3^{A₁ + A₂} - 1) / 2`. -/
theorem centered_l4_discharges_product_bohr_progression
    (hpref : W113PrefixCenteredThreeAdicL4Bound) (hsuf : W113SuffixBohrProgressionL4Bound)
    (W_strip : ℝ) (hW_nn : 0 ≤ W_strip) (hW2 : W_strip < 2) :
    ∃ C_prod : ℝ, 1 ≤ C_prod ∧
      ∀ (a_base : ℝ) (K₁ K₂ A₁ A₂ L' : ℕ), 1 ≤ A₁ → 1 ≤ A₂ →
        1 ≤ L' → L' ≤ (3 ^ (A₁ + A₂) - 1) / 2 →
        (L' < 3 ^ (A₁ + A₂) / 4 → L' < 3 ^ A₁ ∧ 3 ^ A₁ ≤ 3 * L') →
        ∀ (U₁ : Finset (Fin K₁ → Bool)) (U₂ : Finset (Fin K₂ → Bool)),
        U₁.Nonempty → U₂.Nonempty →
        U₁ ⊆ w113TubeStrip a_base W_strip K₁ A₁ →
        U₂ ⊆ w113TubeStrip a_base W_strip K₂ A₂ →
        wordCProductSet U₁ U₂ ⊆ w113TubeStrip a_base W_strip (K₁ + K₂) (A₁ + A₂) →
        ∀ (s s_inv : ZMod (3 ^ (A₁ + A₂))), s_inv * s = 1 →
        ∀ (s₁ s_inv₁ : ZMod (3 ^ A₁)), s_inv₁ * s₁ = 1 →
        (ZMod.cast s_inv : ZMod (3 ^ A₁)) = s_inv₁ →
        (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
            ‖zmodFT (3 ^ (A₁ + A₂)) (wordCThreeAdicMeasure (K₁ + K₂) (A₁ + A₂)
              (wordCProductSet U₁ U₂)) (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 2 ≤
          C_prod * ((A₁ : ℝ) + (A₂ : ℝ)) ^ 2 / ((U₁.card : ℝ) * (U₂.card : ℝ)) := by
  obtain ⟨C₁, hC1_ge, hp_inst⟩ := hpref W_strip hW_nn hW2
  obtain ⟨C₂, hC2_ge, hs_inst⟩ := hsuf W_strip hW_nn hW2
  let C_prod : ℝ := max 24 (Real.sqrt (3 * C₁ * C₂))
  have hCp_ge : 1 ≤ C_prod := le_trans (by norm_num) (le_max_left 24 _)
  refine ⟨C_prod, hCp_ge, fun a_base K₁ K₂ A₁ A₂ L' hA1 hA2 hL' hL'_half hcut
      U₁ U₂ hU1_ne hU2_ne hU1_sub hU2_sub hProd_sub s s_inv hinv s₁ s_inv₁ hinv₁ hcast_inv => ?_⟩
  by_cases hlow : L' < 3 ^ (A₁ + A₂) / 4
  · obtain ⟨hL'_lt_3A1, h3A1_le_3L'⟩ := hcut hlow
    have hU2_ones : ∀ u₂ ∈ U₂, onesTotal K₂ (extendWord K₂ u₂) = A₂ :=
      fun u₂ hu2 => (Finset.mem_filter.mp (hU2_sub hu2)).2
    have hdec := w113_adaptive_cut_centered_l4_bohr_decoupling K₁ K₂ A₁ A₂ L'
      hA1 hL' hL'_lt_3A1 U₁ U₂ hU2_ones s_inv s₁ s_inv₁ hinv₁ hcast_inv
    dsimp only at hdec
    have hL'_pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.mpr hL'
    have hratio_le : (3 : ℝ) ^ A₁ / (L' : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hL'_pos]
      exact_mod_cast h3A1_le_3L'
    have hp1 := hp_inst a_base K₁ A₁ hA1 U₁ hU1_ne hU1_sub
    have hs1 := hs_inst a_base K₁ K₂ A₁ A₂ L' hA1 hA2 hL' hL'_lt_3A1 hlow U₂ hU2_ne hU2_sub s_inv
    have hp_bound : ((3 : ℝ) ^ A₁ / (L' : ℝ)) *
        centeredThreeAdicL4Energy (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁) ≤
        3 * (C₁ * ((A₁ : ℝ) / (U₁.card : ℝ)) ^ 2) :=
      mul_le_mul hratio_le hp1 (centeredThreeAdicL4Energy_nonneg _ _) (by norm_num)
    have hsq1 : Real.sqrt (((3 : ℝ) ^ A₁ / (L' : ℝ)) *
        centeredThreeAdicL4Energy (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁)) ≤
        Real.sqrt (3 * C₁) * ((A₁ : ℝ) / (U₁.card : ℝ)) := by
      calc Real.sqrt (((3 : ℝ) ^ A₁ / (L' : ℝ)) *
            centeredThreeAdicL4Energy (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁))
          ≤ Real.sqrt ((3 * C₁) * ((A₁ : ℝ) / (U₁.card : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt (by
              have hrew : 3 * (C₁ * ((A₁ : ℝ) / (U₁.card : ℝ)) ^ 2) =
                  (3 * C₁) * ((A₁ : ℝ) / (U₁.card : ℝ)) ^ 2 := by ring
              linarith)
        _ = Real.sqrt (3 * C₁) * ((A₁ : ℝ) / (U₁.card : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hsq2 : Real.sqrt ((1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
        ‖zmodFT (3 ^ (A₁ + A₂)) (wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂)
          (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 4) ≤
        Real.sqrt C₂ * ((A₂ : ℝ) / (U₂.card : ℝ)) := by
      calc Real.sqrt ((1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
            ‖zmodFT (3 ^ (A₁ + A₂)) (wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂)
              (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 4)
          ≤ Real.sqrt (C₂ * ((A₂ : ℝ) / (U₂.card : ℝ)) ^ 2) := Real.sqrt_le_sqrt hs1
        _ = Real.sqrt C₂ * ((A₂ : ℝ) / (U₂.card : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hprod_le : Real.sqrt (((3 : ℝ) ^ A₁ / (L' : ℝ)) *
          centeredThreeAdicL4Energy (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁)) *
        Real.sqrt ((1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
          ‖zmodFT (3 ^ (A₁ + A₂)) (wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂)
            (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 4) ≤
        Real.sqrt (3 * C₁ * C₂) * (((A₁ : ℝ) * (A₂ : ℝ)) / ((U₁.card : ℝ) * (U₂.card : ℝ))) := by
      calc Real.sqrt (((3 : ℝ) ^ A₁ / (L' : ℝ)) *
              centeredThreeAdicL4Energy (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁)) *
            Real.sqrt ((1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
              ‖zmodFT (3 ^ (A₁ + A₂)) (wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂)
                (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 4)
          ≤ (Real.sqrt (3 * C₁) * ((A₁ : ℝ) / (U₁.card : ℝ))) *
              (Real.sqrt C₂ * ((A₂ : ℝ) / (U₂.card : ℝ))) :=
            mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)
        _ = (Real.sqrt (3 * C₁) * Real.sqrt C₂) *
              (((A₁ : ℝ) * (A₂ : ℝ)) / ((U₁.card : ℝ) * (U₂.card : ℝ))) := by ring
        _ = Real.sqrt (3 * C₁ * C₂) *
              (((A₁ : ℝ) * (A₂ : ℝ)) / ((U₁.card : ℝ) * (U₂.card : ℝ))) := by
            rw [← Real.sqrt_mul (by positivity)]
    have hA_sq : (A₁ : ℝ) * (A₂ : ℝ) ≤ ((A₁ : ℝ) + (A₂ : ℝ)) ^ 2 := by
      have hnn1 : 0 ≤ (A₁ : ℝ) := by positivity
      have hnn2 : 0 ≤ (A₂ : ℝ) := by positivity
      nlinarith
    have hfin : Real.sqrt (3 * C₁ * C₂) * (((A₁ : ℝ) * (A₂ : ℝ)) / ((U₁.card : ℝ) * (U₂.card : ℝ))) ≤
        C_prod * ((A₁ : ℝ) + (A₂ : ℝ)) ^ 2 / ((U₁.card : ℝ) * (U₂.card : ℝ)) := by
      have hC_le : Real.sqrt (3 * C₁ * C₂) ≤ C_prod := le_max_right _ _
      have hdiv : (A₁ : ℝ) * (A₂ : ℝ) / ((U₁.card : ℝ) * (U₂.card : ℝ)) ≤
          ((A₁ : ℝ) + (A₂ : ℝ)) ^ 2 / ((U₁.card : ℝ) * (U₂.card : ℝ)) :=
        div_le_div_of_nonneg_right hA_sq (by positivity)
      calc Real.sqrt (3 * C₁ * C₂) * (((A₁ : ℝ) * (A₂ : ℝ)) / ((U₁.card : ℝ) * (U₂.card : ℝ)))
          ≤ C_prod * (((A₁ : ℝ) + (A₂ : ℝ)) ^ 2 / ((U₁.card : ℝ) * (U₂.card : ℝ))) :=
            mul_le_mul hC_le hdiv (by positivity) (by positivity)
        _ = C_prod * ((A₁ : ℝ) + (A₂ : ℝ)) ^ 2 / ((U₁.card : ℝ) * (U₂.card : ℝ)) := by ring
    exact hdec.trans (hprod_le.trans hfin)
  · have h3A_div_le : 3 ^ (A₁ + A₂) / 4 ≤ L' := Nat.le_of_not_lt hlow
    have hUp_ne : (wordCProductSet U₁ U₂).Nonempty := by
      rcases hU1_ne with ⟨u₁, hu1⟩
      rcases hU2_ne with ⟨u₂, hu2⟩
      exact ⟨concatWord K₁ K₂ u₁ u₂,
        Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu1, hu2⟩, rfl⟩⟩
    have hup := w113_bohr_progression_upper_tail_unconditional a_base W_strip hW2
      (K₁ + K₂) (A₁ + A₂) L' (by omega) hL' h3A_div_le hL'_half (wordCProductSet U₁ U₂)
      hUp_ne hProd_sub s s_inv hinv
    have hcard_prod : (wordCProductSet U₁ U₂).card = U₁.card * U₂.card := by
      unfold wordCProductSet
      rw [Finset.card_image_of_injective _ (concatWord_injective K₁ K₂), Finset.card_product]
    rw [hcard_prod] at hup
    push_cast at hup
    have hA_le_sq : 24 * ((A₁ : ℝ) + (A₂ : ℝ)) ≤ C_prod * ((A₁ : ℝ) + (A₂ : ℝ)) ^ 2 := by
      have hsum_ge2 : (2 : ℝ) ≤ (A₁ : ℝ) + (A₂ : ℝ) := by exact_mod_cast (by omega : 2 ≤ A₁ + A₂)
      have h24_le : (24 : ℝ) ≤ C_prod := le_max_left _ _
      nlinarith
    have hdiv_le : 24 * ((A₁ : ℝ) + (A₂ : ℝ)) / ((U₁.card : ℝ) * (U₂.card : ℝ)) ≤
        C_prod * ((A₁ : ℝ) + (A₂ : ℝ)) ^ 2 / ((U₁.card : ℝ) * (U₂.card : ℝ)) :=
      div_le_div_of_nonneg_right hA_le_sq (by positivity)
    exact hup.trans hdiv_le

/-! ## 3. Principal Declaration `#522` (`Track 78B`) -/

/-- **Principal Declaration `#522` (`Track 78B`: Centered `L⁴ × L⁴` Expulsion Bridge & Four-Fold Suffix Energy):**
1. Dominates suffix Bohr `L⁴` averages by `fourFoldBohrBallEnergy` (`0` premises).
2. Discharges product-slice Bohr-progression averages uniformly from `W113PrefixCenteredThreeAdicL4Bound`
   and `W113SuffixBohrProgressionL4Bound` alongside `#519`'s upper tail.
3. Wires `W113BohrProgressionL2Bound` to `TubeOutputModTwoPowL2BoundAt58` and `EffectiveABC`-free
   `[1, 35]` cycle expulsion under `TwoThreeLogIrrationalityExponentTwo`. -/
theorem w113_centered_l4_discharges_bohr_progression_and_1_35_expulsion :
    (∀ {N T L' : ℕ} [NeZero N], 1 ≤ N → 1 ≤ L' → 4 * (2 * T + 1) * L' ≤ N →
      ∀ (s s_inv : ZMod N), s_inv * s = 1 → ∀ (ν : ZMod N → ℝ), (∀ r, 0 ≤ ν r) →
      (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
          ‖zmodFT N ν (((k : ℕ) : ZMod N) * s_inv)‖ ^ 4 ≤
        (2 * (N : ℝ) / ((2 * (T : ℝ) + 1) * (L' : ℝ))) * fourFoldBohrBallEnergy N (2 * T) s ν) ∧
    (W113PrefixCenteredThreeAdicL4Bound → W113SuffixBohrProgressionL4Bound →
      ∀ W_strip : ℝ, 0 ≤ W_strip → W_strip < 2 →
      ∃ C_prod : ℝ, 1 ≤ C_prod ∧
        ∀ (a_base : ℝ) (K₁ K₂ A₁ A₂ L' : ℕ), 1 ≤ A₁ → 1 ≤ A₂ →
          1 ≤ L' → L' ≤ (3 ^ (A₁ + A₂) - 1) / 2 →
          (L' < 3 ^ (A₁ + A₂) / 4 → L' < 3 ^ A₁ ∧ 3 ^ A₁ ≤ 3 * L') →
          ∀ (U₁ : Finset (Fin K₁ → Bool)) (U₂ : Finset (Fin K₂ → Bool)),
          U₁.Nonempty → U₂.Nonempty →
          U₁ ⊆ w113TubeStrip a_base W_strip K₁ A₁ →
          U₂ ⊆ w113TubeStrip a_base W_strip K₂ A₂ →
          wordCProductSet U₁ U₂ ⊆ w113TubeStrip a_base W_strip (K₁ + K₂) (A₁ + A₂) →
          ∀ (s s_inv : ZMod (3 ^ (A₁ + A₂))), s_inv * s = 1 →
          ∀ (s₁ s_inv₁ : ZMod (3 ^ A₁)), s_inv₁ * s₁ = 1 →
          (ZMod.cast s_inv : ZMod (3 ^ A₁)) = s_inv₁ →
          (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
              ‖zmodFT (3 ^ (A₁ + A₂)) (wordCThreeAdicMeasure (K₁ + K₂) (A₁ + A₂)
                (wordCProductSet U₁ U₂)) (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 2 ≤
            C_prod * ((A₁ : ℝ) + (A₂ : ℝ)) ^ 2 / ((U₁.card : ℝ) * (U₂.card : ℝ))) ∧
    (W113BohrProgressionL2Bound →
      TubeOutputModTwoPowL2BoundAt58 ∧
      (TwoThreeLogIrrationalityExponentTwo →
        ∃ (C_135 : ℝ) (S₀ : ℕ), 0 < C_135 ∧ 2 ≤ S₀ ∧
          ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
            (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
            (∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
              (iterShortcut t x_min : ℝ) ≤ 35 * (x_min : ℝ)) →
            let E_low := (Finset.range S).filter (fun t =>
              10 * iterShortcut t x_min ≤ 53 * x_min ∧ 53 * x_min < 10 * iterShortcut ((t + 1) % S) x_min)
            let E_hov := hoverExitSet S x_min (53 / 10) 35
            (S : ℝ) ≤ ((E_low.card : ℝ) + 2 * (E_hov.card : ℝ)) *
                ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) +
                C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) ∧
            (E_low = ∅ → E_hov = ∅ → S < S₀))) :=
  ⟨fun hN hL' h4 s s_inv hinv ν hν =>
      suffix_bohr_l4_le_fourfold_bohr_ball_energy hN hL' h4 s s_inv hinv ν hν,
   fun hp hs W hW_nn hW2 => centered_l4_discharges_product_bohr_progression hp hs W hW_nn hW2,
   w113_bohr_progression_l2_discharges_1_35_expulsion⟩

end CollatzAnalytic.W113CenteredL4To135ExpulsionAndSuffixBohrL4BridgeCore

-- APAF Bioinformatics | W113CenteredL4To135ExpulsionAndSuffixBohrL4BridgeCore.lean | Approved | 2026-12-17
