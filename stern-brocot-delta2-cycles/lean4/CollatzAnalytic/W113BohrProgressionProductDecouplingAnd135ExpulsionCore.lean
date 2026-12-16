/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113BohrProgressionDyadicShellsAndPrefixPlateauCapCore

/-!
# Bohr-Progression Closure Interface, Product Decoupling, & `[1, 35]` Expulsion (`Track 76C`, `#515`)

Combines Track 76B (`#514`) with `#505`, `#506`, `#510`, and `#501`:

1. **Bohr-Progression Sufficiency & `[1, 35]` Expulsion (`0` Extra Premises):**
   Defines `W113BohrProgressionL2Bound` (capping uniform Bohr-progression averages
   `(1 / L') ∑_{k=1}^{L'} ‖ν̂(k s⁻¹)‖²` on `L' ∈ [max 1 (2^M / 4), (3^A - 1) / 2]`) and proves
   `w113_bohr_progression_l2_discharges_1_35_expulsion`: `W113BohrProgressionL2Bound` directly
   discharges `#501`'s `TubeOutputModTwoPowL2BoundAt58` and `EffectiveABC`-free `[1, 35]` cycle
   expulsion under `TwoThreeLogIrrationalityExponentTwo`.
2. **Bohr-Progression Product Decoupling & Weighted Suffix Sufficiency (`0` Premises):**
   Using `#510`'s exact factorisation, proves the Bohr-progression product decoupling identity
   and shows that a prefix-weighted suffix plateau cap closes the product plateau at
   `O(A₁ / (|U₁| * |U₂|))`.
3. **Dual Physical-Space Fejér Majorant (`0` Premises):**
   `bohr_progression_fejer_majorant`: bounds the uniform `1..⌊L/2⌋` Bohr plateau cleanly by the
   non-negative Fejér-weighted sum `∑_{k=1}^L (1 - k / (L + 1)) f(k)`.
-/

namespace CollatzAnalytic.W113BohrProgressionProductDecouplingAnd135ExpulsionCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore
open CollatzAnalytic.W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore
open CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore
open CollatzAnalytic.W113DE0162UniversalMDiagonalBarrierAndAt58WeakeningCore
open CollatzAnalytic.W113DE0163FourierSpikeBarrierAndDirectTwoToThreeAdicL2DualityCore
open CollatzAnalytic.W113ThreeAdicFejerBohrKernelDualityCore
open CollatzAnalytic.W113ThreeAdicWordCInjectivityAndDiagonalL2CapCore
open CollatzAnalytic.W113ThreeAdicWordCTowerSubmultiplicativityCore
open CollatzAnalytic.W113ThreeAdicFejerLeeDecayAndHighValuationTailCore
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreBase
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreCore
open CollatzAnalytic.W113DE0164CosetFibreResonantBarrierAndBohrProgressionReductionCore
open CollatzAnalytic.W113BohrProgressionDyadicShellsAndPrefixPlateauCapCore

/-! ## 1. `W113BohrProgressionL2Bound` & Wiring to `[1, 35]` Cycle Expulsion -/

/-- Uniform 1D Bohr-progression `L²` average hypothesis on `W = 113` strips at `M = ⌊0.58 K⌋`. -/
def W113BohrProgressionL2Bound : Prop :=
  ∀ W_strip : ℝ, 0 ≤ W_strip →
    (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
    ∃ C_bohr : ℝ, 1 ≤ C_bohr ∧
      ∀ (a_base : ℝ) (K A : ℕ), 128 ≤ K → 1 ≤ A → A ≤ K →
        let M := (58 * K) / 100
        let U := w113TubeStrip a_base W_strip K A
        U.Nonempty → 2 ^ M ≤ 3 ^ A →
        let L := max 1 (2 ^ M / 4)
        let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
        ∀ s_inv : ZMod (3 ^ A), s_inv * s = 1 →
        ∀ L' ∈ Finset.Icc (L : ℕ) ((3 ^ A - 1) / 2),
          (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
              ‖zmodFT (3 ^ A) (wordCThreeAdicMeasure K A U)
                (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 ≤
            C_bohr * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)

lemma exists_zmod_left_inv_two_pow (k A : ℕ) :
    ∃ s_inv : ZMod (3 ^ A), s_inv * ((2 ^ k : ℕ) : ZMod (3 ^ A)) = 1 := by
  have hcop : Nat.Coprime (2 ^ k) (3 ^ A) :=
    Nat.Coprime.pow_left k (Nat.Coprime.pow_right A (by decide : Nat.Coprime 2 3))
  have hunit : IsUnit ((2 ^ k : ℕ) : ZMod (3 ^ A)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  obtain ⟨u, hu⟩ := hunit
  refine ⟨((u⁻¹ : (ZMod (3 ^ A))ˣ) : ZMod (3 ^ A)), ?_⟩
  rw [← hu]
  have hmul : ((u⁻¹ : (ZMod (3 ^ A))ˣ) : ZMod (3 ^ A)) * ((u : (ZMod (3 ^ A))ˣ) : ZMod (3 ^ A)) =
      (((u⁻¹ * u : (ZMod (3 ^ A))ˣ) : ZMod (3 ^ A))) := (Units.val_mul u⁻¹ u).symm
  rw [hmul, inv_mul_cancel, Units.val_one]

/-- **`W113BohrProgressionL2Bound` Discharges `TubeOutputModTwoPowL2BoundAt58` & `[1, 35]` Expulsion (`0` Extra Premises, `#515`):**
Every non-empty `W = 113` strip automatically satisfies `M ≥ 2`, `1 ≤ A`, `2^M ≤ 3^A`, and an
invertible Bohr step `s = 2^{K+M} mod 3^A`, so `W113BohrProgressionL2Bound` suffices unconditionally
for `EffectiveABC`-free `[1, 35]` cycle expulsion under `TwoThreeLogIrrationalityExponentTwo`. -/
theorem w113_bohr_progression_l2_discharges_1_35_expulsion
    (hbohr : W113BohrProgressionL2Bound) :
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
          (E_low = ∅ → E_hov = ∅ → S < S₀)) := by
  have hl2 : TubeOutputModTwoPowL2BoundAt58 := by
    intro W_strip hW_nn hW_lt
    have hW2 : W_strip < 2 := by
      have habs : 0 ≤ (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| := by positivity
      linarith
    obtain ⟨C_bohr, hCb_ge, hinst⟩ := hbohr W_strip hW_nn hW_lt
    let C_act : ℝ := 10 + 40 * C_bohr
    refine ⟨C_act, by dsimp [C_act]; linarith, fun a_base K A hK128 hAK => ?_⟩
    intro M U
    by_cases hUne : U.Nonempty
    · have hU_ones : ∀ u ∈ U, onesTotal K (extendWord K u) = A :=
        fun u hu => (Finset.mem_filter.mp hu).2
      have h2K_93A : 2 ^ K < 9 * 3 ^ A := nonempty_inFixedStrip_two_pow_lt hW2 hUne
      have hA1 : 1 ≤ A := by
        by_contra h0
        have hA0 : A = 0 := by omega
        subst hA0
        have h2_128 : 2 ^ 128 ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK128
        have hbig : 9 * 3 ^ 0 < 2 ^ 128 := by decide
        omega
      have hM2 : 2 ≤ M := by dsimp [M]; omega
      have h2M_le_3A : 2 ^ M ≤ 3 ^ A := by
        have hM4 : M + 4 ≤ K := by dsimp [M]; omega
        have hpow : 2 ^ (M + 4) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hM4
        have h16 : 2 ^ (M + 4) = 16 * 2 ^ M := by rw [pow_add]; norm_num; ring
        omega
      let T := (2 * 3 ^ A) / 2 ^ M
      let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
      obtain ⟨s_inv, hinv⟩ := exists_zmod_left_inv_two_pow (K + M) A
      let ν := wordCThreeAdicMeasure K A U
      have hν_nn : ∀ r, 0 ≤ ν r := fun r => zmodPushforwardMeasure_nonneg (3 ^ A) U _ r
      have hν_sum : ∑ r, ν r = 1 := zmodPushforwardMeasure_sum_eq_one (3 ^ A) U hUne _
      have h1 := tubeOutputMeasure_l2_le_three_adic_shifted_autocorr K M A U hUne hU_ones
      have h2 := three_adic_shifted_autocorr_le_fejer_parseval (Nat.one_le_pow A 3 (by decide))
        T s ν hν_nn hν_sum
      have hzero := fejer_zero_mode_le_ten_div_two_pow_M A M h2M_le_3A
      have h4_le_2M : 4 ≤ 2 ^ M := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM2
      have hmax_eq : max 1 (2 ^ M / 4) = 2 ^ M / 4 := max_eq_right (by omega)
      have havg_bd : ∀ L' ∈ Finset.Icc (2 ^ M / 4 : ℕ) ((3 ^ A - 1) / 2),
          (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
              ‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 ≤
            C_bohr * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := fun L' hL' => by
        exact hinst a_base K A hK128 hA1 hAK hUne h2M_le_3A s_inv hinv L' (by
          simpa [M, hmax_eq] using hL')
      have hB_nn : 0 ≤ C_bohr * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by positivity
      have hmaj := bohr_progression_avg_discharges_fejer_sum A M hA1 hM2 h2M_le_3A s s_inv hinv ν
        hB_nn havg_bd
      have hpowC : ((3 ^ A : ℕ) : ℝ) = (3 : ℝ) ^ A := by push_cast; rfl
      dsimp only [T, s] at h2 hzero hmaj
      rw [hpowC] at h2
      have hdyad_le : dyadicL2CollisionEnergy (tubeOutputMeasure K M A U) M ≤
          10 / (2 : ℝ) ^ M + 40 * (C_bohr * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) := by
        linarith [h1, h2, hzero, hmaj]
      have hact_le : 10 / (2 : ℝ) ^ M + 40 * (C_bohr * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) ≤
          C_act * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by
        dsimp [C_act]
        have h0U : (0 : ℝ) ≤ 10 / (U.card : ℝ) := by positivity
        have hexp : (10 + 40 * C_bohr) * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) =
            10 / (U.card : ℝ) + 10 / (2 : ℝ) ^ M + 40 * (C_bohr * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) := by
          ring
        linarith [hexp, h0U]
      have hmul := mul_le_mul_of_nonneg_left (hdyad_le.trans hact_le) (sq_nonneg (U.card : ℝ))
      rw [w113_tubeOutputMeasure_l2_eq_wordShortcutOut_energy K M A U hUne hU_ones] at hmul
      have hU_ne : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hUne.card_pos).ne'
      have hrew : (U.card : ℝ) ^ 2 * (C_act * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) =
          C_act * ((U.card : ℝ) + (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M) := by
        field_simp [hU_ne]
      exact hmul.trans_eq hrew
    · rw [Finset.not_nonempty_iff_eq_empty] at hUne
      simp [U, hUne]
  exact ⟨hl2, fun hmu => tube_output_l2_at58_implies_1_35_combined_expulsion hl2 hmu⟩

/-! ## 2. Product Decoupling & Physical-Space Fejér Majorant (`0` Premises) -/

/-- **Bohr-Progression Product Decoupling & Weighted Suffix Sufficiency (`0` Premises, `#515`):**
Uses `#510`'s `zmodFT_wordCProduct_eq_mul` and `#514`'s balanced-cut prefix plateau cap to close
product plateau averages at `48 * C₂ * A₁ / (|U₁| * |U₂|)` from a prefix-weighted suffix cap. -/
theorem bohr_progression_product_decoupling_and_weighted_suffix_cap
    (a_base W_strip : ℝ) (hW2 : W_strip < 2)
    (K₁ K₂ A₁ A₂ M L : ℕ) (hA1 : 1 ≤ A₁) (hL : 1 ≤ L)
    (h3A_lt : 3 ^ A₁ < 3 * 2 ^ M) (h2M_4L : 2 ^ M ≤ 4 * L) (hL_lt : L < 3 ^ A₁)
    (U₁ : Finset (Fin K₁ → Bool)) (hU1_ne : U₁.Nonempty)
    (hU1_sub : U₁ ⊆ w113TubeStrip a_base W_strip K₁ A₁)
    (U₂ : Finset (Fin K₂ → Bool))
    (hU2_ones : ∀ u₂ ∈ U₂, onesTotal K₂ (extendWord K₂ u₂) = A₂)
    (s_inv : ZMod (3 ^ (A₁ + A₂)))
    (s₁ s_inv₁ : ZMod (3 ^ A₁)) (hinv₁ : s_inv₁ * s₁ = 1)
    (hcast_inv : (ZMod.cast s_inv : ZMod (3 ^ A₁)) = s_inv₁)
    {C₂ : ℝ} (hC2_nn : 0 ≤ C₂)
    (hsuf : ∑ k ∈ Finset.Icc (1 : ℕ) L,
        ‖zmodFT (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁)
          (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 2 *
        ‖zmodFT (3 ^ (A₁ + A₂)) (wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂)
          (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 2 ≤
      (C₂ / (U₂.card : ℝ)) *
        ∑ k ∈ Finset.Icc (1 : ℕ) L,
          ‖zmodFT (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁)
            (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 2) :
    (1 / (L : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L,
        ‖zmodFT (3 ^ (A₁ + A₂)) (wordCThreeAdicMeasure (K₁ + K₂) (A₁ + A₂)
          (wordCProductSet U₁ U₂)) (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 2 ≤
      48 * C₂ * (A₁ : ℝ) / ((U₁.card : ℝ) * (U₂.card : ℝ)) := by
  have hdvd : 3 ^ A₁ ∣ 3 ^ (A₁ + A₂) := Nat.pow_dvd_pow 3 (Nat.le_add_right A₁ A₂)
  have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) L,
      ‖zmodFT (3 ^ (A₁ + A₂)) (wordCThreeAdicMeasure (K₁ + K₂) (A₁ + A₂)
        (wordCProductSet U₁ U₂)) (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 2 =
      ‖zmodFT (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁)
        (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 2 *
      ‖zmodFT (3 ^ (A₁ + A₂)) (wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂)
        (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 2 := fun k _ => by
    rw [zmodFT_wordCProduct_eq_mul K₁ K₂ A₁ A₂ U₁ U₂ hU2_ones]
    have hcast_prod : (ZMod.cast (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv) : ZMod (3 ^ A₁)) =
        ((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁ := by
      change ZMod.castHom hdvd (ZMod (3 ^ A₁)) (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv) = _
      rw [map_mul (ZMod.castHom hdvd (ZMod (3 ^ A₁))), map_natCast]
      exact congrArg (((k : ℕ) : ZMod (3 ^ A₁)) * ·) hcast_inv
    rw [hcast_prod, norm_mul, mul_pow]
  rw [Finset.sum_congr rfl hterm]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hpref := balanced_cut_prefix_bohr_plateau_l2_cap a_base W_strip hW2 K₁ A₁ M L hA1 hL
    h3A_lt h2M_4L hL_lt U₁ hU1_ne hU1_sub s₁ s_inv₁ hinv₁
  dsimp only at hpref
  calc (1 / (L : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L, _
      ≤ (1 / (L : ℝ)) * ((C₂ / (U₂.card : ℝ)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) L,
            ‖zmodFT (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁)
              (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsuf (by positivity)
    _ = (C₂ / (U₂.card : ℝ)) * ((1 / (L : ℝ)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) L,
            ‖zmodFT (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁)
              (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 2) := by ring
    _ ≤ (C₂ / (U₂.card : ℝ)) * (48 * (A₁ : ℝ) / (U₁.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hpref (by positivity)
    _ = 48 * C₂ * (A₁ : ℝ) / ((U₁.card : ℝ) * (U₂.card : ℝ)) := by ring

/-- **Physical-Space Fejér Majorant on Bohr Progressions (`0` Premises, `#515`):**
For any non-negative `f : ℕ → ℝ` and `L ≥ 2`, bounds the half-plateau average `(1 / (2 L)) ∑_{k=1}^{L/2} f(k)`
above by the smooth Fejér sum `(1 / L) ∑_{k=1}^L (1 - k / (L + 1)) f(k)`. -/
theorem bohr_progression_fejer_majorant (f : ℕ → ℝ) (hf_nn : ∀ k, 0 ≤ f k) {L : ℕ} (hL : 2 ≤ L) :
    (1 / (2 * (L : ℝ))) * ∑ k ∈ Finset.Icc (1 : ℕ) (L / 2), f k ≤
      (1 / (L : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L, (1 - (k : ℝ) / ((L + 1 : ℕ) : ℝ)) * f k := by
  have hsub : Finset.Icc (1 : ℕ) (L / 2) ⊆ Finset.Icc (1 : ℕ) L :=
    Finset.Icc_subset_Icc_right (Nat.div_le_self L 2)
  have hpt_sub : ∀ k ∈ Finset.Icc (1 : ℕ) (L / 2),
      (1 / 2 : ℝ) * f k ≤ (1 - (k : ℝ) / ((L + 1 : ℕ) : ℝ)) * f k := fun k hk => by
    have hk_le : k ≤ L / 2 := (Finset.mem_Icc.mp hk).2
    have h2k : 2 * (k : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ L + 1)
    have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    have hhalf : (1 / 2 : ℝ) ≤ 1 - (k : ℝ) / ((L + 1 : ℕ) : ℝ) := by
      have hdiv : (k : ℝ) / ((L + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hL1_pos (by norm_num)]
        linarith
      linarith
    exact mul_le_mul_of_nonneg_right hhalf (hf_nn k)
  have hnn_all : ∀ k ∈ Finset.Icc (1 : ℕ) L,
      0 ≤ (1 - (k : ℝ) / ((L + 1 : ℕ) : ℝ)) * f k := fun k hk => by
    have hk_le : k ≤ L := (Finset.mem_Icc.mp hk).2
    have hkR : (k : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ L + 1)
    have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    have h1_nn : 0 ≤ 1 - (k : ℝ) / ((L + 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr ((div_le_one hL1_pos).mpr hkR)
    exact mul_nonneg h1_nn (hf_nn k)
  have hsum : (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (L / 2), f k ≤
      ∑ k ∈ Finset.Icc (1 : ℕ) L, (1 - (k : ℝ) / ((L + 1 : ℕ) : ℝ)) * f k := by
    calc (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (L / 2), f k
        = ∑ k ∈ Finset.Icc (1 : ℕ) (L / 2), (1 / 2 : ℝ) * f k := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (L / 2), (1 - (k : ℝ) / ((L + 1 : ℕ) : ℝ)) * f k :=
          Finset.sum_le_sum hpt_sub
      _ ≤ ∑ k ∈ Finset.Icc (1 : ℕ) L, (1 - (k : ℝ) / ((L + 1 : ℕ) : ℝ)) * f k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hnn_all k hk
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (L : ℝ))
  have hrw : (1 / (L : ℝ)) * ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (L / 2), f k) =
      (1 / (2 * (L : ℝ))) * ∑ k ∈ Finset.Icc (1 : ℕ) (L / 2), f k := by ring
  exact hrw.symm.trans_le hmul

/-! ## 3. Principal Declaration `#515` (`Track 76C`) -/

/-- **Principal Declaration `#515` (`Track 76C`: Bohr-Progression Sufficiency, Product Decoupling, & `[1, 35]` Expulsion):**
1. Discharges `TubeOutputModTwoPowL2BoundAt58` and `[1, 35]` cycle expulsion cleanly from
   `W113BohrProgressionL2Bound` (`0` extra premises beyond `W113BohrProgressionL2Bound`).
2. Proves exact Bohr-progression product decoupling and weighted suffix plateau closure at
   `48 * C₂ * A₁ / (|U₁| * |U₂|)`.
3. Proves the physical-space Fejér majorant for uniform Bohr-plateau sums. -/
theorem w113_bohr_progression_product_decoupling_and_135_expulsion :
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
            (E_low = ∅ → E_hov = ∅ → S < S₀))) ∧
    (∀ (a_base W_strip : ℝ), W_strip < 2 →
      ∀ (K₁ K₂ A₁ A₂ M L : ℕ), 1 ≤ A₁ → 1 ≤ L →
      3 ^ A₁ < 3 * 2 ^ M → 2 ^ M ≤ 4 * L → L < 3 ^ A₁ →
      ∀ (U₁ : Finset (Fin K₁ → Bool)), U₁.Nonempty →
      U₁ ⊆ w113TubeStrip a_base W_strip K₁ A₁ →
      ∀ (U₂ : Finset (Fin K₂ → Bool)), (∀ u₂ ∈ U₂, onesTotal K₂ (extendWord K₂ u₂) = A₂) →
      ∀ (s_inv : ZMod (3 ^ (A₁ + A₂))) (s₁ s_inv₁ : ZMod (3 ^ A₁)),
      s_inv₁ * s₁ = 1 → (ZMod.cast s_inv : ZMod (3 ^ A₁)) = s_inv₁ →
      ∀ {C₂ : ℝ}, 0 ≤ C₂ →
      (∑ k ∈ Finset.Icc (1 : ℕ) L,
        ‖zmodFT (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁)
          (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 2 *
        ‖zmodFT (3 ^ (A₁ + A₂)) (wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂)
          (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 2 ≤
        (C₂ / (U₂.card : ℝ)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) L,
            ‖zmodFT (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁)
              (((k : ℕ) : ZMod (3 ^ A₁)) * s_inv₁)‖ ^ 2) →
      (1 / (L : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L,
          ‖zmodFT (3 ^ (A₁ + A₂)) (wordCThreeAdicMeasure (K₁ + K₂) (A₁ + A₂)
            (wordCProductSet U₁ U₂)) (((k : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)‖ ^ 2 ≤
        48 * C₂ * (A₁ : ℝ) / ((U₁.card : ℝ) * (U₂.card : ℝ))) ∧
    (∀ (f : ℕ → ℝ), (∀ k, 0 ≤ f k) → ∀ {L : ℕ}, 2 ≤ L →
      (1 / (2 * (L : ℝ))) * ∑ k ∈ Finset.Icc (1 : ℕ) (L / 2), f k ≤
        (1 / (L : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L, (1 - (k : ℝ) / ((L + 1 : ℕ) : ℝ)) * f k) :=
  ⟨fun hbohr => w113_bohr_progression_l2_discharges_1_35_expulsion hbohr,
   fun a_base W_strip hW2 K₁ K₂ A₁ A₂ M L hA1 hL h3A h2M4 hLlt U₁ hU1_ne hU1_sub U₂ hU2_ones
      s_inv s₁ s_inv₁ hinv₁ hcast _ hC2 hsuf =>
      bohr_progression_product_decoupling_and_weighted_suffix_cap a_base W_strip hW2 K₁ K₂ A₁ A₂ M L
        hA1 hL h3A h2M4 hLlt U₁ hU1_ne hU1_sub U₂ hU2_ones s_inv s₁ s_inv₁ hinv₁ hcast hC2 hsuf,
   fun f hf_nn _ hL => bohr_progression_fejer_majorant f hf_nn hL⟩

end CollatzAnalytic.W113BohrProgressionProductDecouplingAnd135ExpulsionCore

-- APAF Bioinformatics | W113BohrProgressionProductDecouplingAnd135ExpulsionCore.lean | Approved | 2026-12-17
