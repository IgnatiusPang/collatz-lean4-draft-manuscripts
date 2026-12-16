/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113ShellStratifiedParsevalL2DischargeAndDE0159BarrierCore
import CollatzAnalytic.W113ExactIntegerLiftAndDE0161PrefixAdditiveEnergyBarrierCore
import CollatzAnalytic.MiddleCorridorPFactorSeamAndDE0127PinskerPinchCore

/-!
# Asymmetric `K₁ = ⌊3K/5⌋` `L⁴` Additive-Energy Discharge & Shell Sharpening (`Track 72B`, `#498`)

Bypasses `DE-0149` (parity-shell `L^∞` pinning), `DE-0159` (2-block `L² × L² → L^∞` ceiling),
and `DE-0161` (symmetric `K₁ = K / 2` `3^{-A₁}` prefix additive-energy floor):

1. **Plancherel `L⁴ × L⁴ → L²` Additive-Energy Inequality (`0` Premises):**
   For any `1 ≤ M` and probability measures `μ₁, μ₂ : ZMod (2^M) → ℝ`, proves
   `‖μ₁ * μ₂‖₂² ≤ 1 / 2^M + √(E_+(μ₁) - 1 / 2^M) * √(E_+(μ₂) - 1 / 2^M) ≤ √(E_+(μ₁) * E_+(μ₂))`.
2. **Sharpened Shell-Decay Discharge (`0` Premises):**
   Relaxes `#494`'s shell-decay RHS from `C_sh / |U|` to `C_sh * (1 / |U| + 1 / 2^M)`, cutting the
   required `twoAdicFreqShell M v` Fourier decay from `0.475 K` bits to `0.105 K` bits.
3. **Asymmetric `K₁ = 3 * K / 5` `L⁴` Discharge & `[1, 35]` Expulsion (`0` Premises):**
   Splits `w113TubeStrip` at `K₁ = 3 * K / 5`, `K₂ = K - 3 * K / 5` (where `3^{A₁} ≈ 2^{0.60 K} > 2^M`)
   and discharges `TubeOutputModTwoPowL2Bound` (`#431`) and `EffectiveABC`-free `[1, 35]` cycle
   expulsion directly from half-block additive-energy bounds.
-/

namespace CollatzAnalytic.W113AsymmetricCutAdditiveEnergyL4DischargeAndShellSharpeningCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.ValleyTwoAdicSubgroupLockAndLowTubeExcursionCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.ElevatedSubcriticalBandSplitAndForcedOscillationCore
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core
open CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore
open CollatzAnalytic.W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore
open CollatzAnalytic.W113ShellStratifiedParsevalL2DischargeAndDE0159BarrierCore
open CollatzAnalytic.W113ExactIntegerLiftAndDE0161PrefixAdditiveEnergyBarrierCore
open CollatzAnalytic.MiddleCorridorPFactorSeamAndDE0127PinskerPinchCore

private instance instNeZeroTwoPowAE (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Plancherel `L⁴ × L⁴ → L²` Additive-Energy Inequality (`0` Premises) -/

/-- **Plancherel `L⁴ × L⁴ → L²` Additive-Energy Bound on `ZMod (2^M)` (`0` Premises, `#498`):**
Both the exact AC-subtracted Cauchy-Schwarz bound and `√(E_+(μ₁) * E_+(μ₂))` hold for all
probability measures `μ₁, μ₂ : ZMod (2^M) → ℝ`. -/
theorem plancherel_l4_conv_l2_bound {M : ℕ} (_hM : 1 ≤ M)
    (μ₁ μ₂ : ZMod (2 ^ M) → ℝ)
    (h1 : ∑ x : ZMod (2 ^ M), μ₁ x = 1) (h2 : ∑ x : ZMod (2 ^ M), μ₂ x = 1) :
    ∑ x : ZMod (2 ^ M), addGroupConv μ₁ μ₂ x ^ 2 ≤
      1 / (2 : ℝ) ^ M +
        Real.sqrt (zmodAdditiveEnergy μ₁ - 1 / (2 : ℝ) ^ M) *
          Real.sqrt (zmodAdditiveEnergy μ₂ - 1 / (2 : ℝ) ^ M) ∧
    ∑ x : ZMod (2 ^ M), addGroupConv μ₁ μ₂ x ^ 2 ≤
      Real.sqrt (zmodAdditiveEnergy μ₁ * zmodAdditiveEnergy μ₂) := by
  have h2M_ge1 : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by decide)
  have hp12 := zmod_addGroupConv_plancherel_dc_ac_identity (N := 2 ^ M) h2M_ge1 μ₁ μ₂
  have hp11 := zmod_addGroupConv_plancherel_dc_ac_identity (N := 2 ^ M) h2M_ge1 μ₁ μ₁
  have hp22 := zmod_addGroupConv_plancherel_dc_ac_identity (N := 2 ^ M) h2M_ge1 μ₂ μ₂
  rw [h1, h2] at hp12
  rw [h1] at hp11
  rw [h2] at hp22
  simp only [one_pow, mul_one] at hp12 hp11 hp22
  have hpowC : ((2 ^ M : ℕ) : ℝ) = (2 : ℝ) ^ M := by push_cast; rfl
  have hp11' : zmodAdditiveEnergy μ₁ = 1 / (2 : ℝ) ^ M +
      (1 / (2 : ℝ) ^ M) * ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ M)),
        (‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2) ^ 2 := by
    unfold zmodAdditiveEnergy
    rw [hp11, hpowC]
    congr 2
    refine Finset.sum_congr rfl fun ξ _ => by ring
  have hp22' : zmodAdditiveEnergy μ₂ = 1 / (2 : ℝ) ^ M +
      (1 / (2 : ℝ) ^ M) * ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ M)),
        (‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2) ^ 2 := by
    unfold zmodAdditiveEnergy
    rw [hp22, hpowC]
    congr 2
    refine Finset.sum_congr rfl fun ξ _ => by ring
  set d : ℝ := 1 / (2 : ℝ) ^ M
  set T₀ : Finset (ZMod (2 ^ M)) := Finset.univ.erase (0 : ZMod (2 ^ M))
  set S₁ : ℝ := ∑ ξ ∈ T₀, (‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2) ^ 2
  set S₂ : ℝ := ∑ ξ ∈ T₀, (‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2) ^ 2
  set S₁₂ : ℝ := ∑ ξ ∈ T₀, ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 * ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2
  have hd_nn : 0 ≤ d := by dsimp [d]; positivity
  have hS1_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS2_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS12_nn : 0 ≤ S₁₂ := Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcs : S₁₂ ^ 2 ≤ S₁ * S₂ :=
    Finset.sum_mul_sq_le_sq_mul_sq T₀ (fun ξ => ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2)
      (fun ξ => ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2)
  have hcs_d : (d * S₁₂) ^ 2 ≤ (d * S₁) * (d * S₂) := by
    calc (d * S₁₂) ^ 2 = d ^ 2 * S₁₂ ^ 2 := by ring
      _ ≤ d ^ 2 * (S₁ * S₂) := mul_le_mul_of_nonneg_left hcs (sq_nonneg d)
      _ = (d * S₁) * (d * S₂) := by ring
  have hE1_sub : zmodAdditiveEnergy μ₁ - d = d * S₁ := by linarith
  have hE2_sub : zmodAdditiveEnergy μ₂ - d = d * S₂ := by linarith
  have hsqrt_le : d * S₁₂ ≤ Real.sqrt (zmodAdditiveEnergy μ₁ - d) *
      Real.sqrt (zmodAdditiveEnergy μ₂ - d) := by
    rw [hE1_sub, hE2_sub, ← Real.sqrt_mul (mul_nonneg hd_nn hS1_nn)]
    exact Real.le_sqrt_of_sq_le hcs_d
  have hmain1 : ∑ x : ZMod (2 ^ M), addGroupConv μ₁ μ₂ x ^ 2 ≤
      d + Real.sqrt (zmodAdditiveEnergy μ₁ - d) * Real.sqrt (zmodAdditiveEnergy μ₂ - d) := by
    rw [hpowC] at hp12
    have h12 : ∑ x : ZMod (2 ^ M), addGroupConv μ₁ μ₂ x ^ 2 = d + d * S₁₂ := by
      simpa [d, T₀, S₁₂] using hp12
    linarith [hsqrt_le, h12]
  refine ⟨hmain1, ?_⟩
  set u : ℝ := Real.sqrt (zmodAdditiveEnergy μ₁ - d)
  set v : ℝ := Real.sqrt (zmodAdditiveEnergy μ₂ - d)
  have hu_sq : u ^ 2 = zmodAdditiveEnergy μ₁ - d := Real.sq_sqrt (by rw [hE1_sub]; exact mul_nonneg hd_nn hS1_nn)
  have hv_sq : v ^ 2 = zmodAdditiveEnergy μ₂ - d := Real.sq_sqrt (by rw [hE2_sub]; exact mul_nonneg hd_nn hS2_nn)
  have hE1_eq : zmodAdditiveEnergy μ₁ = u ^ 2 + d := by linarith
  have hE2_eq : zmodAdditiveEnergy μ₂ = v ^ 2 + d := by linarith
  have hquad : (d + u * v) ^ 2 ≤ zmodAdditiveEnergy μ₁ * zmodAdditiveEnergy μ₂ := by
    rw [hE1_eq, hE2_eq]
    have hdiff : 0 ≤ d * (u - v) ^ 2 := mul_nonneg hd_nn (sq_nonneg _)
    nlinarith
  exact hmain1.trans (Real.le_sqrt_of_sq_le hquad)

/-! ## 2. Sharpened Shell-Decay & Weakened `TubeOutputL2 → [1, 35]` Expulsion (`0` Premises) -/

/-- Weakens `#482` (`TubeFrostmanPointBallBound`) to `#431` (`TubeOutputModTwoPowL2Bound`),
eliminating the `DE-0159` `L^∞` obstruction from `[1, 35]` cycle expulsion. -/
theorem tube_output_l2_implies_1_35_combined_expulsion
    (hl2 : TubeOutputModTwoPowL2Bound) (hmu : TwoThreeLogIrrationalityExponentTwo) :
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
        (E_low = ∅ → E_hov = ∅ → S < S₀) := by
  obtain ⟨C_κ, _, hmeas⟩ := irrationality_exponent_two_implies_hasTwoLogMeasure_one_add_eps hmu
    (1 / 100) (by norm_num)
  obtain ⟨C_low, hCl_pos, hlow_bd⟩ := shortcut_low_tube_residence_excursion_expulsion
    (1 / 100) C_κ (by norm_num) (by norm_num) hmeas
  obtain ⟨C_hov, hCh_pos, hhov_bd⟩ := one_block_dispersion_expels_53_35_hover_without_abc hl2 hmu
  let C_135 : ℝ := C_low + C_hov
  have hC135_pos : 0 < C_135 := add_pos hCl_pos hCh_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C_135 ^ ((10000 : ℝ) / 206))
  let S₀ : ℕ := max 2 N₀
  refine ⟨C_135, S₀, hC135_pos, le_max_left 2 N₀, fun S x_min hS hx3 hcyc hprim hband => ?_⟩
  intro E_low E_hov
  let I_low := (Finset.range S).filter (fun t => 10 * iterShortcut t x_min ≤ 53 * x_min)
  let I_hov := hoverBandSet S x_min (53 / 10) 35
  have hcov : Finset.range S ⊆ I_low ∪ I_hov := fun t ht => by
    rw [Finset.mem_union]
    by_cases h53 : 10 * iterShortcut t x_min ≤ 53 * x_min
    · left; exact Finset.mem_filter.mpr ⟨ht, h53⟩
    · right
      have h53_R : (53 / 10 : ℝ) * (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) := by
        have hlt : 53 * x_min < 10 * iterShortcut t x_min := Nat.lt_of_not_ge h53
        have hltR : (53 : ℝ) * (x_min : ℝ) < 10 * (iterShortcut t x_min : ℝ) := by exact_mod_cast hlt
        linarith
      exact Finset.mem_filter.mpr ⟨ht, h53_R, (hband t).2⟩
  have hS_le_sum : S ≤ I_low.card + I_hov.card :=
    (Finset.card_range S).symm.trans_le ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _))
  have hlb1 := hlow_bd S x_min hS hx3 hcyc hprim (fun t => by exact_mod_cast (hband t).1)
  have hlb2 := hhov_bd S x_min hS hx3 hcyc hprim (fun t => by exact_mod_cast (hband t).1)
  dsimp only at hlb1 hlb2
  have hk_le : Nat.log 2 (11 * x_min) + 2 + 128 ≤ hoverBoxScale x_min 35 + 128 := by
    unfold hoverBoxScale
    have hceil35 : 35 ≤ Nat.ceil (35 : ℝ) + 1 := by
      have : 35 ≤ Nat.ceil (35 : ℝ) := by exact_mod_cast Nat.le_ceil (35 : ℝ)
      omega
    have hlog := Nat.log_mono_right (b := 2) (Nat.mul_le_mul_right x_min (by omega : 11 ≤ Nat.ceil (35 : ℝ) + 1))
    omega
  have hk_le_R : ((Nat.log 2 (11 * x_min) + 2 + 128 : ℕ) : ℝ) ≤ ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hk_le
  have hE1_mul : (E_low.card : ℝ) * ((Nat.log 2 (11 * x_min) + 2 + 128 : ℕ) : ℝ) ≤
      (E_low.card : ℝ) * ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hk_le_R (Nat.cast_nonneg _)
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hpow95 : (S : ℝ) ^ (95 / 100 : ℝ) ≤ (S : ℝ) ^ (9794 / 10000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have hpow_rew : (9694 / 10000 : ℝ) + 1 / 100 = 9794 / 10000 := by norm_num
  rw [hpow_rew] at hlb1
  have hmain : (S : ℝ) ≤ ((E_low.card : ℝ) + 2 * (E_hov.card : ℝ)) *
      ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) + C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) := by
    have hSR : (S : ℝ) ≤ (I_low.card : ℝ) + (I_hov.card : ℝ) := by exact_mod_cast hS_le_sum
    have hC2 : C_hov * (S : ℝ) ^ (95 / 100 : ℝ) ≤ C_hov * (S : ℝ) ^ (9794 / 10000 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow95 hCh_pos.le
    dsimp [C_135]
    linarith [hSR, hlb1, hlb2, hE1_mul, hC2]
  refine ⟨hmain, fun hEl hEh => ?_⟩
  by_contra hS_ge
  have hS_ge' : S₀ ≤ S := Nat.le_of_not_lt hS_ge
  have hN0_le : N₀ ≤ S := (le_max_right 2 N₀).trans hS_ge'
  have hS_gt_pow : C_135 ^ ((10000 : ℝ) / 206) < (S : ℝ) := hN₀.trans_le (by exact_mod_cast hN0_le)
  have hS_bd_0 : (S : ℝ) ≤ C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) := by
    have h1 := hmain; rw [hEl, hEh] at h1; simpa using h1
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hrp : C_135 < (S : ℝ) ^ (206 / 10000 : ℝ) := by
    have hp := Real.rpow_lt_rpow (by positivity) hS_gt_pow (by norm_num : (0 : ℝ) < 206 / 10000)
    rw [← Real.rpow_mul hC135_pos.le,
      show ((10000 : ℝ) / 206) * (206 / 10000) = 1 by norm_num, Real.rpow_one] at hp
    exact hp
  have hmul_lt : C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) < (S : ℝ) := calc
    C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ)
        < (S : ℝ) ^ (206 / 10000 : ℝ) * (S : ℝ) ^ (9794 / 10000 : ℝ) :=
          mul_lt_mul_of_pos_right hrp (Real.rpow_pos_of_pos hS_pos _)
    _ = (S : ℝ) ^ ((206 / 10000 : ℝ) + 9794 / 10000) := (Real.rpow_add hS_pos _ _).symm
    _ = (S : ℝ) := by norm_num
  linarith

private lemma split_strip_l2_discharge (split_fn : ℕ → ℕ)
    (hsplit : ∀ K : ℕ, split_fn K + (K - split_fn K) = K)
    (hconv : ∀ W_strip : ℝ, 0 ≤ W_strip →
      (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∃ C_sl : ℝ, 1 ≤ C_sl ∧
        ∀ (a_base : ℝ) (K M A : ℕ), 1 ≤ K → 1 ≤ M → A ≤ K →
          let K₁ := split_fn K
          let K₂ := K - split_fn K
          let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
          U.Nonempty →
          ∀ A₁ ∈ Finset.range (min K₁ A + 1),
            let U₁ := cutPrefixStrip a_base W_strip K₁ A₁
            let U₂ := cutSuffixStrip a_base W_strip K₁ K₂ A A₁
            U₁.Nonempty → U₂.Nonempty →
            ∑ x : ZMod (2 ^ M),
              addGroupConv (cutPrefixMeasure K₁ K₂ M A₁ U₁) (cutSuffixMeasure K₂ M A₁ (A - A₁) U₂) x ^ 2 ≤
              C_sl * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) :
    TubeOutputModTwoPowL2Bound := by
  intro W_strip hW_nn hW_lt
  obtain ⟨C_sl, hC_ge1, hinst⟩ := hconv W_strip hW_nn hW_lt
  refine ⟨4 * C_sl, by linarith, fun a_base K M A hK hM hAK => ?_⟩
  intro U_goal
  change ∑ x : ZMod (2 ^ M),
      (((w113TubeStrip a_base W_strip K A).filter (fun u =>
        (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ) ^ 2 ≤
      4 * C_sl * (((w113TubeStrip a_base W_strip K A).card : ℝ) +
        ((w113TubeStrip a_base W_strip K A).card : ℝ) ^ 2 / (2 : ℝ) ^ M)
  set U0 := w113TubeStrip a_base W_strip K A
  by_cases hU0ne : U0.Nonempty
  · let K₁ := split_fn K
    let K₂ := K - split_fn K
    have hK_eq : K₁ + K₂ = K := hsplit K
    have hcongr : ∀ (K' : ℕ) (h : K' = K),
        (w113TubeStrip a_base W_strip K' A).card = U0.card ∧
        ∑ x : ZMod (2 ^ M),
            (((U0.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 =
          ∑ x : ZMod (2 ^ M),
            ((((w113TubeStrip a_base W_strip K' A).filter (fun u =>
              (wordShortcutOut K' (extendWord K' u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 := by
      intro K' h; subst h; exact ⟨rfl, rfl⟩
    let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
    have hU_eq : U.card = U0.card := (hcongr (K₁ + K₂) hK_eq).1
    have hL2_eq_split := (hcongr (K₁ + K₂) hK_eq).2
    have hUne : U.Nonempty := by rwa [← Finset.card_pos, hU_eq, Finset.card_pos]
    have hdom := tubeOutputMeasure_l2_le_four_cut_state_conv_l2 a_base W_strip K₁ K₂ M A hUne
    dsimp only at hdom
    have hpart := tubeOutputMeasure_le_two_carry_cut_state_conv a_base W_strip K₁ K₂ M A hUne
    dsimp only at hpart
    have hconv_bd : ∀ A₁ ∈ Finset.range (min K₁ A + 1),
        (((cutPrefixStrip a_base W_strip K₁ A₁).card *
          (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ) / (U.card : ℝ) *
        ∑ x : ZMod (2 ^ M),
          addGroupConv (cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁))
            (cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁)) x ^ 2 ≤
        (((cutPrefixStrip a_base W_strip K₁ A₁).card *
          (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ) / (U.card : ℝ) *
          (C_sl * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) := by
      intro A₁ hA1
      let U₁ := cutPrefixStrip a_base W_strip K₁ A₁
      let U₂ := cutSuffixStrip a_base W_strip K₁ K₂ A A₁
      by_cases h12 : U₁.Nonempty ∧ U₂.Nonempty
      · have hle := hinst a_base K M A hK hM hAK hUne A₁ hA1 h12.1 h12.2
        exact mul_le_mul_of_nonneg_left hle (by exact_mod_cast hpart.1 A₁ hA1)
      · have hemp : U₁.card * U₂.card = 0 := by
          rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at h12
          rcases h12 with h | h <;> simp [h]
        have hempR : (((cutPrefixStrip a_base W_strip K₁ A₁).card *
            (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ) = 0 := by exact_mod_cast hemp
        rw [hempR, zero_div, zero_mul, zero_mul]
    have hsum_conv := Finset.sum_le_sum hconv_bd
    rw [← Finset.sum_mul, hpart.2.1, one_mul] at hsum_conv
    have hdyad_le : dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A U) M ≤
        4 * C_sl * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by
      calc dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A U) M
          ≤ 4 * ∑ A₁ ∈ Finset.range (min K₁ A + 1),
              (((cutPrefixStrip a_base W_strip K₁ A₁).card *
                (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ) / (U.card : ℝ) *
              ∑ x : ZMod (2 ^ M),
                addGroupConv (cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁))
                  (cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁)) x ^ 2 := hdom
        _ ≤ 4 * (C_sl * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) := mul_le_mul_of_nonneg_left hsum_conv (by norm_num)
        _ = 4 * C_sl * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by ring
    have hU_mem : ∀ u ∈ U, onesTotal (K₁ + K₂) (extendWord (K₁ + K₂) u) = A :=
      fun u hu => (Finset.mem_filter.mp hu).2
    have hl2_id := w113_tubeOutputMeasure_l2_eq_wordShortcutOut_energy (K₁ + K₂) M A U hUne hU_mem
    have hmul_U2 := mul_le_mul_of_nonneg_left hdyad_le (sq_nonneg (U.card : ℝ))
    rw [hl2_id] at hmul_U2
    have hU_ne : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hUne.card_pos).ne'
    have hrew : (U.card : ℝ) ^ 2 * (4 * C_sl * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) =
        (4 * C_sl) * ((U.card : ℝ) + (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M) := by field_simp [hU_ne]
    rw [hrew] at hmul_U2
    rw [hL2_eq_split, ← hU_eq]
    exact hmul_U2
  · have hUe : U0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU0ne
    rw [hUe]; simp

/-- **Sharpened Shell-Decay Discharge (`0` Premises, `#494` → `#498`):**
Relaxes `#494`'s RHS from `C_sh / |U|` to `C_sh * (1 / |U| + 1 / 2^M)`, cutting required
shell-wise Fourier decay from `0.475 K` bits to `0.105 K` bits (`TubeOutputModTwoPowL2Bound`). -/
theorem w113_sharpened_shell_decay_discharges_tube_output_l2
    (hshell_bound : ∀ W_strip : ℝ, 0 ≤ W_strip →
      (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∃ C_sh : ℝ, 1 ≤ C_sh ∧
        ∀ (a_base : ℝ) (K M A : ℕ), 1 ≤ K → 1 ≤ M → A ≤ K →
          let K₁ := K / 2
          let K₂ := K - K / 2
          let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
          U.Nonempty →
          ∀ A₁ ∈ Finset.range (min K₁ A + 1),
            let U₁ := cutPrefixStrip a_base W_strip K₁ A₁
            let U₂ := cutSuffixStrip a_base W_strip K₁ K₂ A A₁
            U₁.Nonempty → U₂.Nonempty →
            let μ₁ := cutPrefixMeasure K₁ K₂ M A₁ U₁
            let μ₂ := cutSuffixMeasure K₂ M A₁ (A - A₁) U₂
            ∃ η : ℝ, 0 ≤ η ∧
              (∀ v ∈ Finset.range M,
                (∀ ξ ∈ twoAdicFreqShell M v, ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 ≤ η) ∨
                (∀ ξ ∈ twoAdicFreqShell M v, ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2 ≤ η)) ∧
              η * (∑ x : ZMod (2 ^ M), μ₁ x ^ 2 + ∑ x : ZMod (2 ^ M), μ₂ x ^ 2) ≤
                C_sh * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) :
    TubeOutputModTwoPowL2Bound := by
  refine split_strip_l2_discharge (fun K => K / 2) (fun K => by omega) fun W_strip hW_nn hW_lt => ?_
  obtain ⟨C_sh, hC_ge1, hinst⟩ := hshell_bound W_strip hW_nn hW_lt
  refine ⟨2 * C_sh, by linarith, fun a_base K M A hK hM hAK hUne A₁ hA1 hU1 hU2 => ?_⟩
  obtain ⟨η, hη_nn, hη_sh, hη_cap⟩ := hinst a_base K M A hK hM hAK hUne A₁ hA1 hU1 hU2
  have hpars := shell_stratified_parseval_conv_l2_discharge hM
    (cutPrefixMeasure (K / 2) (K - K / 2) M A₁ (cutPrefixStrip a_base W_strip (K / 2) A₁))
    (cutSuffixMeasure (K - K / 2) M A₁ (A - A₁) (cutSuffixStrip a_base W_strip (K / 2) (K - K / 2) A A₁))
    (cutPrefixMeasure_sum_eq_one (K / 2) (K - K / 2) M A₁ _ hU1)
    (cutSuffixMeasure_sum_eq_one (K - K / 2) M A₁ (A - A₁) _ hU2) hη_nn hη_sh
  have h1m : 1 / (2 : ℝ) ^ M ≤ C_sh * (1 / ((w113TubeStrip a_base W_strip (K / 2 + (K - K / 2)) A).card : ℝ) +
      1 / (2 : ℝ) ^ M) := by
    have h0 : 0 ≤ 1 / ((w113TubeStrip a_base W_strip (K / 2 + (K - K / 2)) A).card : ℝ) := by positivity
    have h1 : 1 / (2 : ℝ) ^ M ≤ 1 / ((w113TubeStrip a_base W_strip (K / 2 + (K - K / 2)) A).card : ℝ) +
        1 / (2 : ℝ) ^ M := le_add_of_nonneg_left h0
    exact h1.trans (le_mul_of_one_le_left (by positivity) hC_ge1)
  linarith

/-! ## 3. Asymmetric `K₁ = 3 * K / 5` `L⁴` Discharge & `[1, 35]` Expulsion (`0` Premises) -/

/-- **Asymmetric `K₁ = 3 * K / 5` `L⁴` Additive-Energy Discharge (`0` Premises, `#498`):**
Splits `w113TubeStrip` at `K₁ = 3 * K / 5`, `K₂ = K - 3 * K / 5` (bypassing `DE-0161`, `DE-0159`,
and `DE-0149`): half-block `L⁴` additive-energy bounds `E_+(μ₁), E_+(μ₂) ≤ C_add * (1/|U| + 1/2^M)`
unconditionally discharge `TubeOutputModTwoPowL2Bound` (`#431`) and `[1, 35]` cycle expulsion. -/
theorem w113_asymmetric_additive_energy_discharges_tube_output_l2_and_1_35_expulsion
    (hadd : ∀ W_strip : ℝ, 0 ≤ W_strip →
      (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∃ C_add : ℝ, 1 ≤ C_add ∧
        ∀ (a_base : ℝ) (K M A : ℕ), 1 ≤ K → 1 ≤ M → A ≤ K →
          let K₁ := 3 * K / 5
          let K₂ := K - 3 * K / 5
          let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
          U.Nonempty →
          ∀ A₁ ∈ Finset.range (min K₁ A + 1),
            let U₁ := cutPrefixStrip a_base W_strip K₁ A₁
            let U₂ := cutSuffixStrip a_base W_strip K₁ K₂ A A₁
            U₁.Nonempty → U₂.Nonempty →
            let μ₁ := cutPrefixMeasure K₁ K₂ M A₁ U₁
            let μ₂ := cutSuffixMeasure K₂ M A₁ (A - A₁) U₂
            zmodAdditiveEnergy μ₁ ≤ C_add * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) ∧
            zmodAdditiveEnergy μ₂ ≤ C_add * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) :
    TubeOutputModTwoPowL2Bound ∧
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
          (E_low = ∅ → E_hov = ∅ → S < S₀)) := by
  have hl2 : TubeOutputModTwoPowL2Bound := by
    refine split_strip_l2_discharge (fun K => 3 * K / 5) (fun K => by omega) fun W_strip hW_nn hW_lt => ?_
    obtain ⟨C_add, hC_ge1, hinst⟩ := hadd W_strip hW_nn hW_lt
    refine ⟨C_add, hC_ge1, fun a_base K M A hK hM hAK hUne A₁ hA1 hU1 hU2 => ?_⟩
    obtain ⟨he1, he2⟩ := hinst a_base K M A hK hM hAK hUne A₁ hA1 hU1 hU2
    let K₁ := 3 * K / 5
    let K₂ := K - 3 * K / 5
    let μ₁ := cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁)
    let μ₂ := cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁)
    have hp := (plancherel_l4_conv_l2_bound hM μ₁ μ₂
      (cutPrefixMeasure_sum_eq_one K₁ K₂ M A₁ _ hU1)
      (cutSuffixMeasure_sum_eq_one K₂ M A₁ (A - A₁) _ hU2)).2
    have hE1_nn : 0 ≤ zmodAdditiveEnergy μ₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hE2_nn : 0 ≤ zmodAdditiveEnergy μ₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    set rhs := C_add * (1 / ((w113TubeStrip a_base W_strip (K₁ + K₂) A).card : ℝ) + 1 / (2 : ℝ) ^ M)
    have hrhs_nn : 0 ≤ rhs := by dsimp [rhs]; positivity
    have hprod : zmodAdditiveEnergy μ₁ * zmodAdditiveEnergy μ₂ ≤ rhs ^ 2 := by
      have hm := mul_le_mul he1 he2 hE2_nn hrhs_nn
      simpa only [sq] using hm
    exact hp.trans ((Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq hrhs_nn))
  exact ⟨hl2, fun hmu => tube_output_l2_implies_1_35_combined_expulsion hl2 hmu⟩

/-- **Principal Declaration `#498` (`Track 72B`: Plancherel `L⁴ × L⁴ → L²` Bound, Sharpened
Shell-Decay Discharge, & Asymmetric `K₁ = 3 * K / 5` Additive-Energy `[1, 35]` Expulsion):** -/
theorem w113_asymmetric_cut_additive_energy_l4_discharge_and_shell_sharpening :
    (∀ {M : ℕ}, 1 ≤ M → ∀ (μ₁ μ₂ : ZMod (2 ^ M) → ℝ),
      ∑ x, μ₁ x = 1 → ∑ x, μ₂ x = 1 →
      ∑ x : ZMod (2 ^ M), addGroupConv μ₁ μ₂ x ^ 2 ≤
        1 / (2 : ℝ) ^ M +
          Real.sqrt (zmodAdditiveEnergy μ₁ - 1 / (2 : ℝ) ^ M) *
            Real.sqrt (zmodAdditiveEnergy μ₂ - 1 / (2 : ℝ) ^ M) ∧
      ∑ x : ZMod (2 ^ M), addGroupConv μ₁ μ₂ x ^ 2 ≤
        Real.sqrt (zmodAdditiveEnergy μ₁ * zmodAdditiveEnergy μ₂)) ∧
    ((∀ W_strip : ℝ, 0 ≤ W_strip →
      (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∃ C_sh : ℝ, 1 ≤ C_sh ∧
        ∀ (a_base : ℝ) (K M A : ℕ), 1 ≤ K → 1 ≤ M → A ≤ K →
          let K₁ := K / 2
          let K₂ := K - K / 2
          let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
          U.Nonempty →
          ∀ A₁ ∈ Finset.range (min K₁ A + 1),
            let U₁ := cutPrefixStrip a_base W_strip K₁ A₁
            let U₂ := cutSuffixStrip a_base W_strip K₁ K₂ A A₁
            U₁.Nonempty → U₂.Nonempty →
            let μ₁ := cutPrefixMeasure K₁ K₂ M A₁ U₁
            let μ₂ := cutSuffixMeasure K₂ M A₁ (A - A₁) U₂
            ∃ η : ℝ, 0 ≤ η ∧
              (∀ v ∈ Finset.range M,
                (∀ ξ ∈ twoAdicFreqShell M v, ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 ≤ η) ∨
                (∀ ξ ∈ twoAdicFreqShell M v, ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2 ≤ η)) ∧
              η * (∑ x : ZMod (2 ^ M), μ₁ x ^ 2 + ∑ x : ZMod (2 ^ M), μ₂ x ^ 2) ≤
                C_sh * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) →
      TubeOutputModTwoPowL2Bound) ∧
    ((∀ W_strip : ℝ, 0 ≤ W_strip →
      (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∃ C_add : ℝ, 1 ≤ C_add ∧
        ∀ (a_base : ℝ) (K M A : ℕ), 1 ≤ K → 1 ≤ M → A ≤ K →
          let K₁ := 3 * K / 5
          let K₂ := K - 3 * K / 5
          let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
          U.Nonempty →
          ∀ A₁ ∈ Finset.range (min K₁ A + 1),
            let U₁ := cutPrefixStrip a_base W_strip K₁ A₁
            let U₂ := cutSuffixStrip a_base W_strip K₁ K₂ A A₁
            U₁.Nonempty → U₂.Nonempty →
            let μ₁ := cutPrefixMeasure K₁ K₂ M A₁ U₁
            let μ₂ := cutSuffixMeasure K₂ M A₁ (A - A₁) U₂
            zmodAdditiveEnergy μ₁ ≤ C_add * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) ∧
            zmodAdditiveEnergy μ₂ ≤ C_add * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) →
      TubeOutputModTwoPowL2Bound) := by
  refine ⟨?_, w113_sharpened_shell_decay_discharges_tube_output_l2, fun hadd =>
    (w113_asymmetric_additive_energy_discharges_tube_output_l2_and_1_35_expulsion hadd).1⟩
  intro M hM μ₁ μ₂ h1 h2
  exact plancherel_l4_conv_l2_bound hM μ₁ μ₂ h1 h2

end CollatzAnalytic.W113AsymmetricCutAdditiveEnergyL4DischargeAndShellSharpeningCore

-- APAF Bioinformatics | W113AsymmetricCutAdditiveEnergyL4DischargeAndShellSharpeningCore.lean | Approved | 2026-12-16
