/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113DE0162UniversalMDiagonalBarrierAndAt58WeakeningCore
import CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore

/-!
# `DE-0163` Fourier-Spike Barrier & Direct Full-Word `2`-Adic-to-`3`-Adic `L²` Duality (`Track 74A`, `#505`)

Resolves `#501`'s `L^∞ × L²` prefix-Fourier frontier and pivots cleanly to full-word `3`-adic
autocorrelations:

1. **Sharp `DE-0163` Prefix Fourier-Spike Barrier (`0` Premises):**
   Whenever `3^{A₁} * (2^{K₁ + K₂} + 2^{K₁}) ≤ 2^{K₁ + K₂ + M - 2}` and `2 ≤ M`, every
   element of `cutPrefixMeasure K₁ K₂ M A₁ U₁` multiplied by frequency `ξ = 3^{A₁}` lands in
   `{0} ∪ [2^M - 2^{M - 2}, 2^M - 1]` modulo `2^M`, pinning every character phase in `[0, π/2]`
   (up to conjugation) and forcing `1 / 2 ≤ ‖zmodFT (2^M) μ₁ (3^{A₁})‖²`. This refutes
   `#501`'s uniform `C₁ / |U₁|` Fourier hypothesis whenever `|U₁| > 2 C₁`.
2. **Direct Full-Word `2`-Adic-to-`3`-Adic `L²` Bounded-Wrap Lift (`0` Premises):**
   Bypassing all 2-block cut-state decompositions (`DE-0161`, `DE-0162`, `DE-0163`), any
   full-word `q`-collision lifts with bounded wrap `|t| ≤ T := (2 * 3^A) / 2^M` to
   `wordC(K, u) - wordC(K, v) ≡ t * 2^{K + M} (mod 3^A)`.
3. **Shifted-Autocorrelation Duality & `[1, 35]` Expulsion Bridge (`0` Premises):**
   Proves `dyadicL2CollisionEnergy (tubeOutputMeasure K M A U) M ≤ ∑_{|t| ≤ T} ⟨ν_U, T_{t * 2^{K+M}} ν_U⟩`
   and wires `O(1 / |U| + 1 / 2^M)` autocorrelation decay directly into `#501`'s
   `TubeOutputModTwoPowL2BoundAt58` and `EffectiveABC`-free `[1, 35]` cycle expulsion.
-/

namespace CollatzAnalytic.W113DE0163FourierSpikeBarrierAndDirectTwoToThreeAdicL2DualityCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore
open CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore
open CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore
open CollatzAnalytic.W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore
open CollatzAnalytic.W113ExactIntegerLiftAndDE0161PrefixAdditiveEnergyBarrierCore
open CollatzAnalytic.W113DE0162UniversalMDiagonalBarrierAndAt58WeakeningCore
open CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore

private instance instNeZeroTwoPowDE0163 (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

private instance instNeZeroThreePowDE0163 (n : ℕ) : NeZero (3 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 3) n)⟩

/-! ## 1. Sharp `DE-0163` Prefix Fourier-Spike Barrier (`0` Premises) -/

lemma cos_add_sin_ge_one_of_mem_Icc {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) :
    1 ≤ Real.cos θ + Real.sin θ := by
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi⟩
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hsq : 1 ≤ (Real.cos θ + Real.sin θ) ^ 2 := by
    have hid := Real.cos_sq_add_sin_sq θ
    nlinarith [mul_nonneg hc hs]
  nlinarith

private lemma cutPrefixCell_mul_three_pow_quarter_phase (K₁ K₂ M A₁ : ℕ) (hM2 : 2 ≤ M)
    (hbound : 3 ^ A₁ * (2 ^ (K₁ + K₂) + 2 ^ K₁) ≤ 2 ^ (K₁ + K₂ + M - 2))
    (u : Fin K₁ → Bool) (hu_ones : onesTotal K₁ (extendWord K₁ u) = A₁) :
    ∃ b : ℕ, b < 2 ^ (M - 2) ∧
      (3 : ZMod (2 ^ M)) ^ A₁ * cutPrefixCell K₁ K₂ M A₁ u = -((b : ℕ) : ZMod (2 ^ M)) := by
  set L := zeroPadLiftVal K₁ (K₂ + M) A₁ (extendWord K₁ u)
  set q := L / 2 ^ (K₁ + K₂)
  set r := L % 2 ^ (K₁ + K₂)
  let S : ℕ := 3 ^ A₁ * r + wordC K₁ (extendWord K₁ u)
  have hr_lt : r < 2 ^ (K₁ + K₂) := Nat.mod_lt L (pow_pos (by decide) _)
  have hwc_lt : wordC K₁ (extendWord K₁ u) < 3 ^ A₁ * 2 ^ K₁ := by
    have hlt := wordC_lt_three_pow_mul_two_pow K₁ (extendWord K₁ u)
    rwa [hu_ones] at hlt
  have hS_lt : S < 2 ^ (K₁ + K₂ + M - 2) := by
    have hsum_lt : S < 3 ^ A₁ * (2 ^ (K₁ + K₂) + 2 ^ K₁) := by
      dsimp [S]
      nlinarith [Nat.one_le_pow A₁ 3 (by decide)]
    exact lt_of_lt_of_le hsum_lt hbound
  have hdvd : 2 ^ (K₁ + K₂ + M) ∣ 3 ^ A₁ * L + wordC K₁ (extendWord K₁ u) :=
    cutPrefixLift_dvd K₁ K₂ M A₁ u
  have hL_split : L = 2 ^ (K₁ + K₂) * q + r := (Nat.div_add_mod L (2 ^ (K₁ + K₂))).symm
  have hrew : 3 ^ A₁ * L + wordC K₁ (extendWord K₁ u) =
      2 ^ (K₁ + K₂) * (3 ^ A₁ * q) + S := by
    dsimp [S]
    rw [hL_split]
    ring
  rw [hrew] at hdvd
  have hdvd_KK : 2 ^ (K₁ + K₂) ∣ 2 ^ (K₁ + K₂ + M) :=
    Nat.pow_dvd_pow 2 (Nat.le_add_right _ _)
  have hdvd_S : 2 ^ (K₁ + K₂) ∣ S := by
    have h1 := hdvd_KK.trans hdvd
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h1
  let b := S / 2 ^ (K₁ + K₂)
  have hS_eq : S = 2 ^ (K₁ + K₂) * b := (Nat.mul_div_cancel' hdvd_S).symm
  have hb_lt : b < 2 ^ (M - 2) := by
    have hpow_eq : K₁ + K₂ + M - 2 = (K₁ + K₂) + (M - 2) := by omega
    rw [hS_eq, hpow_eq, pow_add (2 : ℕ) (K₁ + K₂) (M - 2)] at hS_lt
    exact Nat.lt_of_mul_lt_mul_left hS_lt
  have hdvd_M : 2 ^ M ∣ 3 ^ A₁ * q + b := by
    rw [hS_eq, ← Nat.mul_add, pow_add] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide) (K₁ + K₂)) hdvd
  have hzM : ((3 ^ A₁ * q + b : ℕ) : ZMod (2 ^ M)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_M
  refine ⟨b, hb_lt, ?_⟩
  have hcell : cutPrefixCell K₁ K₂ M A₁ u = (q : ZMod (2 ^ M)) := rfl
  rw [hcell]
  push_cast at hzM
  exact eq_neg_of_add_eq_zero_left hzM

private lemma stdChar_neg_nat_quarter_phase (M b : ℕ) (hM2 : 2 ≤ M) (hb : b < 2 ^ (M - 2)) :
    let z := stdChar (2 ^ M) (-((b : ℕ) : ZMod (2 ^ M)))
    1 ≤ z.re - z.im := by
  have hb_lt_2M : b < 2 ^ M := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
  let φ : ℝ := 2 * Real.pi * (b : ℝ) / (2 ^ M : ℝ)
  have h2M_pos : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
  have hφ0 : 0 ≤ φ := by positivity
  have hφ_pi2 : φ ≤ Real.pi / 2 := by
    have hbR : (b : ℝ) ≤ (2 ^ (M - 2) : ℝ) := by exact_mod_cast hb.le
    have hpow4 : (2 ^ M : ℝ) = 4 * (2 ^ (M - 2) : ℝ) := by
      have hMeq : M = (M - 2) + 2 := by omega
      have hN : 2 ^ M = 4 * 2 ^ (M - 2) := by
        conv_lhs => rw [hMeq]
        rw [pow_add]; ring
      exact_mod_cast hN
    dsimp [φ]
    rw [hpow4]
    have hpi : 2 * Real.pi * (b : ℝ) ≤ 2 * Real.pi * (2 ^ (M - 2) : ℝ) :=
      mul_le_mul_of_nonneg_left hbR (by positivity)
    calc 2 * Real.pi * (b : ℝ) / (4 * (2 ^ (M - 2) : ℝ))
        ≤ 2 * Real.pi * (2 ^ (M - 2) : ℝ) / (4 * (2 ^ (M - 2) : ℝ)) :=
          div_le_div_of_nonneg_right hpi (by positivity)
      _ = Real.pi / 2 := by
          have hne : (2 ^ (M - 2) : ℝ) ≠ 0 := by positivity
          field_simp [hne]; ring
  have hz_pos : stdChar (2 ^ M) ((b : ℕ) : ZMod (2 ^ M)) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
    unfold stdChar
    have hval : (((b : ℕ) : ZMod (2 ^ M)).val : ℂ) = (b : ℂ) := by
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt hb_lt_2M]
    rw [hval]
    congr 1
    dsimp [φ]
    push_cast
    ring
  have hmul1 : stdChar (2 ^ M) (-((b : ℕ) : ZMod (2 ^ M))) *
      stdChar (2 ^ M) ((b : ℕ) : ZMod (2 ^ M)) = 1 := by
    rw [← stdChar_add, neg_add_cancel, stdChar_zero]
  have hinv_exp : stdChar (2 ^ M) (-((b : ℕ) : ZMod (2 ^ M))) =
      Complex.exp ((-(φ : ℝ) : ℂ) * Complex.I) := by
    have hprod : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((-(φ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      have h0 : (φ : ℂ) * Complex.I + (-(φ : ℝ) : ℂ) * Complex.I = 0 := by ring
      rw [h0, Complex.exp_zero]
    rw [hz_pos] at hmul1
    have hne : Complex.exp ((φ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    exact mul_right_cancel₀ hne (hmul1.trans hprod.symm |>.trans
      (mul_comm (Complex.exp ((φ : ℂ) * Complex.I)) _))
  have hrw : (-(φ : ℝ) : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; rfl
  have hz_re : (stdChar (2 ^ M) (-((b : ℕ) : ZMod (2 ^ M)))).re = Real.cos φ := by
    rw [hinv_exp, hrw, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hz_im : (stdChar (2 ^ M) (-((b : ℕ) : ZMod (2 ^ M)))).im = -Real.sin φ := by
    rw [hinv_exp, hrw, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  change 1 ≤ (stdChar (2 ^ M) (-((b : ℕ) : ZMod (2 ^ M)))).re -
      (stdChar (2 ^ M) (-((b : ℕ) : ZMod (2 ^ M)))).im
  rw [hz_re, hz_im, sub_neg_eq_add]
  exact cos_add_sin_ge_one_of_mem_Icc hφ0 hφ_pi2

/-- **Sharp `DE-0163` Prefix Fourier-Spike Barrier (`0` Premises, `#505`):**
Whenever `3^{A₁} * (2^{K₁ + K₂} + 2^{K₁}) ≤ 2^{K₁ + K₂ + M - 2}` and `2 ≤ M`, every element
of `cutPrefixMeasure K₁ K₂ M A₁ U₁` at frequency `ξ = 3^{A₁}` satisfies `re - im ≥ 1`, forcing
`1 / 2 ≤ ‖zmodFT (2^M) μ₁ (3^{A₁})‖²`. This refutes `#501`'s uniform `C₁ / |U₁|` prefix
Fourier bound whenever `|U₁| > 2 C₁`. -/
theorem de0163_prefix_fourier_spike_barrier (K₁ K₂ M A₁ : ℕ) (hM2 : 2 ≤ M)
    (U₁ : Finset (Fin K₁ → Bool)) (hU1ne : U₁.Nonempty)
    (hU1_ones : ∀ u ∈ U₁, onesTotal K₁ (extendWord K₁ u) = A₁)
    (h_small3 : 3 ^ A₁ * (2 ^ (K₁ + K₂) + 2 ^ K₁) ≤ 2 ^ (K₁ + K₂ + M - 2)) :
    let μ₁ := cutPrefixMeasure K₁ K₂ M A₁ U₁
    let ξ₀ : ZMod (2 ^ M) := (3 : ZMod (2 ^ M)) ^ A₁
    1 / 2 ≤ ‖zmodFT (2 ^ M) μ₁ ξ₀‖ ^ 2 := by
  intro μ₁ ξ₀
  have hU1_pos : (0 : ℝ) < (U₁.card : ℝ) := Nat.cast_pos.mpr hU1ne.card_pos
  have hU1_ne : (U₁.card : ℝ) ≠ 0 := hU1_pos.ne'
  have hft_sum : zmodFT (2 ^ M) μ₁ ξ₀ =
      ((1 / (U₁.card : ℝ) : ℝ) : ℂ) *
        ∑ u ∈ U₁, stdChar (2 ^ M) (ξ₀ * cutPrefixCell K₁ K₂ M A₁ u) := by
    unfold zmodFT
    have hfib : ∑ x : ZMod (2 ^ M), (μ₁ x : ℂ) * stdChar (2 ^ M) (ξ₀ * x) =
        ((1 / (U₁.card : ℝ) : ℝ) : ℂ) *
          ∑ x : ZMod (2 ^ M),
            (((U₁.filter (fun u => cutPrefixCell K₁ K₂ M A₁ u = x)).card : ℝ) : ℂ) *
              stdChar (2 ^ M) (ξ₀ * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hμ : μ₁ x =
          ((U₁.filter (fun u => cutPrefixCell K₁ K₂ M A₁ u = x)).card : ℝ) / (U₁.card : ℝ) := by
        dsimp [μ₁, cutPrefixMeasure]
        simp [hU1ne]
      rw [hμ, div_eq_mul_inv]
      push_cast
      ring
    rw [hfib]
    congr 1
    have hpart : U₁ = (Finset.univ : Finset (ZMod (2 ^ M))).biUnion
        (fun x => U₁.filter (fun u => cutPrefixCell K₁ K₂ M A₁ u = x)) := by
      ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun hu => ⟨_, hu, rfl⟩, fun ⟨_, hu, _⟩ => hu⟩
    have hdisj : ((Finset.univ : Finset (ZMod (2 ^ M))) : Set (ZMod (2 ^ M))).PairwiseDisjoint
        (fun x => U₁.filter (fun u => cutPrefixCell K₁ K₂ M A₁ u = x)) := by
      intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [Finset.mem_filter] at hu1 hu2
      exact hne (hu1.2.symm.trans hu2.2)
    calc ∑ x : ZMod (2 ^ M),
          (((U₁.filter (fun u => cutPrefixCell K₁ K₂ M A₁ u = x)).card : ℝ) : ℂ) *
            stdChar (2 ^ M) (ξ₀ * x)
        = ∑ x : ZMod (2 ^ M),
            ∑ _u ∈ U₁.filter (fun u => cutPrefixCell K₁ K₂ M A₁ u = x),
              stdChar (2 ^ M) (ξ₀ * x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            norm_cast
      _ = ∑ x : ZMod (2 ^ M),
            ∑ u ∈ U₁.filter (fun u => cutPrefixCell K₁ K₂ M A₁ u = x),
              stdChar (2 ^ M) (ξ₀ * cutPrefixCell K₁ K₂ M A₁ u) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u hu => ?_
            rw [(Finset.mem_filter.mp hu).2]
      _ = ∑ u ∈ (Finset.univ : Finset (ZMod (2 ^ M))).biUnion
            (fun x => U₁.filter (fun u => cutPrefixCell K₁ K₂ M A₁ u = x)),
            stdChar (2 ^ M) (ξ₀ * cutPrefixCell K₁ K₂ M A₁ u) :=
            (Finset.sum_biUnion hdisj).symm
      _ = ∑ u ∈ U₁, stdChar (2 ^ M) (ξ₀ * cutPrefixCell K₁ K₂ M A₁ u) := by
            rw [← hpart]
  have hterm_ge : ∀ u ∈ U₁,
      1 ≤ (stdChar (2 ^ M) (ξ₀ * cutPrefixCell K₁ K₂ M A₁ u)).re -
          (stdChar (2 ^ M) (ξ₀ * cutPrefixCell K₁ K₂ M A₁ u)).im := fun u hu => by
    obtain ⟨b, hb, hmod⟩ := cutPrefixCell_mul_three_pow_quarter_phase K₁ K₂ M A₁ hM2
      h_small3 u (hU1_ones u hu)
    dsimp [ξ₀]
    rw [hmod]
    exact stdChar_neg_nat_quarter_phase M b hM2 hb
  have hsum_ge : (U₁.card : ℝ) ≤
      ∑ u ∈ U₁, ((stdChar (2 ^ M) (ξ₀ * cutPrefixCell K₁ K₂ M A₁ u)).re -
          (stdChar (2 ^ M) (ξ₀ * cutPrefixCell K₁ K₂ M A₁ u)).im) := by
    calc (U₁.card : ℝ) = ∑ _u ∈ U₁, (1 : ℝ) := by simp
      _ ≤ ∑ u ∈ U₁, ((stdChar (2 ^ M) (ξ₀ * cutPrefixCell K₁ K₂ M A₁ u)).re -
          (stdChar (2 ^ M) (ξ₀ * cutPrefixCell K₁ K₂ M A₁ u)).im) := Finset.sum_le_sum hterm_ge
  have hre_im_ge : 1 ≤ (zmodFT (2 ^ M) μ₁ ξ₀).re - (zmodFT (2 ^ M) μ₁ ξ₀).im := by
    rw [hft_sum]
    have hre_mul : (((1 / (U₁.card : ℝ) : ℝ) : ℂ) *
        ∑ u ∈ U₁, stdChar (2 ^ M) (ξ₀ * cutPrefixCell K₁ K₂ M A₁ u)).re =
        (1 / (U₁.card : ℝ)) *
          ∑ u ∈ U₁, (stdChar (2 ^ M) (ξ₀ * cutPrefixCell K₁ K₂ M A₁ u)).re := by
      rw [Complex.re_ofReal_mul, Complex.re_sum]
    have him_mul : (((1 / (U₁.card : ℝ) : ℝ) : ℂ) *
        ∑ u ∈ U₁, stdChar (2 ^ M) (ξ₀ * cutPrefixCell K₁ K₂ M A₁ u)).im =
        (1 / (U₁.card : ℝ)) *
          ∑ u ∈ U₁, (stdChar (2 ^ M) (ξ₀ * cutPrefixCell K₁ K₂ M A₁ u)).im := by
      rw [Complex.im_ofReal_mul, Complex.im_sum]
    rw [hre_mul, him_mul, ← mul_sub, ← Finset.sum_sub_distrib]
    calc (1 : ℝ) = (1 / (U₁.card : ℝ)) * (U₁.card : ℝ) := (one_div_mul_cancel hU1_ne).symm
      _ ≤ (1 / (U₁.card : ℝ)) *
          ∑ u ∈ U₁, ((stdChar (2 ^ M) (ξ₀ * cutPrefixCell K₁ K₂ M A₁ u)).re -
              (stdChar (2 ^ M) (ξ₀ * cutPrefixCell K₁ K₂ M A₁ u)).im) :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hnorm_sq : ‖zmodFT (2 ^ M) μ₁ ξ₀‖ ^ 2 =
      (zmodFT (2 ^ M) μ₁ ξ₀).re ^ 2 + (zmodFT (2 ^ M) μ₁ ξ₀).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  nlinarith [sq_nonneg ((zmodFT (2 ^ M) μ₁ ξ₀).re + (zmodFT (2 ^ M) μ₁ ξ₀).im)]

/-! ## 2. Direct Full-Word `2`-Adic-to-`3`-Adic `L²` Bounded-Wrap Lift & Duality (`0` Premises) -/

/-- Direct full-word `2`-adic-to-`3`-adic collision lift (`0` Premises, `#505`):
any collision `zeroPadLiftVal K M A u / 2^K = zeroPadLiftVal K M A v / 2^K` lifts with bounded wrap
`|t| ≤ (2 * 3^A) / 2^M` to `wordC u - wordC v ≡ t * 2^{K + M} (mod 3^A)`. -/
theorem fullWord_q_collision_bounded_wrap_mod_three_pow (K M A : ℕ) (u v : Fin K → Bool)
    (hu : onesTotal K (extendWord K u) = A) (hv : onesTotal K (extendWord K v) = A)
    (hcoll : zeroPadLiftVal K M A (extendWord K u) / 2 ^ K =
      zeroPadLiftVal K M A (extendWord K v) / 2 ^ K) :
    let T_bound : ℕ := (2 * 3 ^ A) / 2 ^ M
    ∃ t : ℤ, |t| ≤ (T_bound : ℤ) ∧
      ((wordC K (extendWord K u) : ℤ) - wordC K (extendWord K v) : ZMod (3 ^ A)) =
        ((t * (2 : ℤ) ^ (K + M) : ℤ) : ZMod (3 ^ A)) := by
  intro T_bound
  set Lu := zeroPadLiftVal K M A (extendWord K u)
  set Lv := zeroPadLiftVal K M A (extendWord K v)
  set q := Lu / 2 ^ K
  set ru := Lu % 2 ^ K
  set rv := Lv % 2 ^ K
  have hLu_split : (Lu : ℤ) = (2 : ℤ) ^ K * (q : ℤ) + (ru : ℤ) := by
    exact_mod_cast (Nat.div_add_mod Lu (2 ^ K)).symm
  have hLv_split : (Lv : ℤ) = (2 : ℤ) ^ K * (q : ℤ) + (rv : ℤ) := by
    have hq_eq : q = Lv / 2 ^ K := hcoll
    rw [hq_eq]
    exact_mod_cast (Nat.div_add_mod Lv (2 ^ K)).symm
  have hdvd_fn : ∀ x : Fin K → Bool,
      2 ^ (K + M) ∣ 3 ^ A * zeroPadLiftVal K M A (extendWord K x) + wordC K (extendWord K x) := by
    intro x
    refine (ZMod.natCast_eq_zero_iff _ (2 ^ (K + M))).mp ?_
    unfold zeroPadLiftVal zeroPadLiftZMod
    push_cast
    rw [ZMod.natCast_zmod_val]
    calc (3 : ZMod (2 ^ (K + M))) ^ A *
          (-((inv3ZMod (K + M)) ^ A * (wordC K (extendWord K x) : ZMod (2 ^ (K + M))))) +
          (wordC K (extendWord K x) : ZMod (2 ^ (K + M)))
        = -((3 : ZMod (2 ^ (K + M))) ^ A * (inv3ZMod (K + M)) ^ A) *
            (wordC K (extendWord K x) : ZMod (2 ^ (K + M))) +
          (wordC K (extendWord K x) : ZMod (2 ^ (K + M))) := by ring
      _ = 0 := by rw [inv3_pow_cancel]; ring
  have hdu : ((2 : ℤ) ^ (K + M)) ∣
      ((3 : ℤ) ^ A * (Lu : ℤ) + (wordC K (extendWord K u) : ℤ)) := by
    exact_mod_cast hdvd_fn u
  have hdv : ((2 : ℤ) ^ (K + M)) ∣
      ((3 : ℤ) ^ A * (Lv : ℤ) + (wordC K (extendWord K v) : ℤ)) := by
    exact_mod_cast hdvd_fn v
  let m_diff : ℤ := (3 : ℤ) ^ A * ((ru : ℤ) - rv) +
    ((wordC K (extendWord K u) : ℤ) - wordC K (extendWord K v))
  have hm_eq : m_diff =
      ((3 : ℤ) ^ A * (Lu : ℤ) + (wordC K (extendWord K u) : ℤ)) -
      ((3 : ℤ) ^ A * (Lv : ℤ) + (wordC K (extendWord K v) : ℤ)) := by
    dsimp [m_diff]
    rw [hLu_split, hLv_split]
    ring
  have hdvd_diff : ((2 : ℤ) ^ (K + M)) ∣ m_diff := by
    rw [hm_eq]; exact Int.dvd_sub hdu hdv
  obtain ⟨t, ht_eq⟩ := hdvd_diff
  have hru_lt : (ru : ℤ) < (2 : ℤ) ^ K := by
    exact_mod_cast Nat.mod_lt Lu (pow_pos (by decide) K)
  have hrv_lt : (rv : ℤ) < (2 : ℤ) ^ K := by
    exact_mod_cast Nat.mod_lt Lv (pow_pos (by decide) K)
  have hwu_lt : (wordC K (extendWord K u) : ℤ) < (3 : ℤ) ^ A * (2 : ℤ) ^ K := by
    have hlt := wordC_lt_three_pow_mul_two_pow K (extendWord K u)
    rw [hu] at hlt
    exact_mod_cast hlt
  have hwv_lt : (wordC K (extendWord K v) : ℤ) < (3 : ℤ) ^ A * (2 : ℤ) ^ K := by
    have hlt := wordC_lt_three_pow_mul_two_pow K (extendWord K v)
    rw [hv] at hlt
    exact_mod_cast hlt
  have hm_abs_lt : |m_diff| < 2 * (3 : ℤ) ^ A * (2 : ℤ) ^ K := by
    have h3pos : (0 : ℤ) < (3 : ℤ) ^ A := by positivity
    rw [abs_lt]
    constructor
    · dsimp [m_diff]; nlinarith
    · dsimp [m_diff]; nlinarith
  have ht_mul_lt : |t| * (2 : ℤ) ^ M < 2 * (3 : ℤ) ^ A := by
    have hpow : (2 : ℤ) ^ (K + M) = (2 : ℤ) ^ K * (2 : ℤ) ^ M := by rw [pow_add]
    have h2K_pos : (0 : ℤ) < (2 : ℤ) ^ K := by positivity
    have habs : |t| * (2 : ℤ) ^ K * (2 : ℤ) ^ M < (2 * (3 : ℤ) ^ A) * (2 : ℤ) ^ K := by
      have h1 : |t| * (2 : ℤ) ^ K * (2 : ℤ) ^ M = |t * (2 : ℤ) ^ (K + M)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (K + M)), hpow]; ring
      rw [h1, mul_comm t _, ← ht_eq]
      exact hm_abs_lt
    nlinarith
  have ht_le : |t| ≤ (T_bound : ℤ) := by
    have ht_nat : t.natAbs * 2 ^ M < 2 * 3 ^ A := by
      exact_mod_cast (show (t.natAbs : ℤ) * (2 : ℤ) ^ M < 2 * (3 : ℤ) ^ A by
        rw [Int.natCast_natAbs]; exact ht_mul_lt)
    have hdiv_le : t.natAbs ≤ (2 * 3 ^ A) / 2 ^ M := by
      by_contra hgt
      have hge1 : (2 * 3 ^ A) / 2 ^ M + 1 ≤ t.natAbs := by omega
      have h2M_pos : 0 < 2 ^ M := pow_pos (by decide) M
      have hdm := Nat.div_add_mod (2 * 3 ^ A) (2 ^ M)
      have hmod := Nat.mod_lt (2 * 3 ^ A) h2M_pos
      have hm : ((2 * 3 ^ A) / 2 ^ M + 1) * 2 ^ M ≤ t.natAbs * 2 ^ M :=
        Nat.mul_le_mul_right _ hge1
      nlinarith
    have hleZ : |t| ≤ ((2 * 3 ^ A) / 2 ^ M : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hdiv_le
    exact hleZ
  refine ⟨t, ht_le, ?_⟩
  have hz3 : (((3 : ℤ) ^ A * ((ru : ℤ) - rv) +
      ((wordC K (extendWord K u) : ℤ) - wordC K (extendWord K v)) : ℤ) : ZMod (3 ^ A)) =
      ((t * (2 : ℤ) ^ (K + M) : ℤ) : ZMod (3 ^ A)) := by
    congr 1
    simpa [m_diff, mul_comm] using ht_eq
  push_cast at hz3 ⊢
  have hkill : ((3 : ZMod (3 ^ A))) ^ A = 0 := by
    norm_cast
    exact ZMod.natCast_self (3 ^ A)
  rw [hkill, zero_mul, zero_add] at hz3
  exact hz3

/-- Direct full-word shifted-autocorrelation duality (`0` Premises, `#505`):
`dyadicL2CollisionEnergy (tubeOutputMeasure K M A U) M ≤ ∑_{|t| ≤ T} ∑_r ν_U(r) ν_U(r + t * 2^{K+M})`. -/
theorem tubeOutputMeasure_l2_le_three_adic_shifted_autocorr (K M A : ℕ)
    (U : Finset (Fin K → Bool)) (hUne : U.Nonempty)
    (hU : ∀ u ∈ U, onesTotal K (extendWord K u) = A) :
    let T_bound : ℕ := (2 * 3 ^ A) / 2 ^ M
    let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
    let ν := wordCThreeAdicMeasure K A U
    dyadicL2CollisionEnergy (tubeOutputMeasure K M A U) M ≤
      ∑ t ∈ Finset.Icc (-(T_bound : ℤ)) (T_bound : ℤ),
        ∑ r : ZMod (3 ^ A), ν r * ν (r + (t : ZMod (3 ^ A)) * s) := by
  intro T_bound s ν
  let qf : (Fin K → Bool) → ℕ := fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K
  let fc : (Fin K → Bool) → ZMod (3 ^ A) := fun u => (wordC K (extendWord K u) : ZMod (3 ^ A))
  let shifts : Finset ℤ := Finset.Icc (-(T_bound : ℤ)) (T_bound : ℤ)
  have hmaps : ∀ u ∈ U, qf u < 2 ^ M := fun u _ => by
    have hlt : zeroPadLiftVal K M A (extendWord K u) < 2 ^ K * 2 ^ M := by
      unfold zeroPadLiftVal
      rw [← pow_add]
      exact ZMod.val_lt _
    exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hlt)
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
  have hU_ne : (U.card : ℝ) ≠ 0 := hU_pos.ne'
  have hl2_pair : dyadicL2CollisionEnergy (tubeOutputMeasure K M A U) M =
      (((U ×ˢ U).filter (fun p => qf p.1 = qf p.2)).card : ℝ) / (U.card : ℝ) ^ 2 := by
    have hpart : (U ×ˢ U).filter (fun p => qf p.1 = qf p.2) =
        (Finset.range (2 ^ M)).biUnion (fun q =>
          U.filter (fun u => qf u = q) ×ˢ U.filter (fun v => qf v = q)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, heq⟩
        exact ⟨qf p.1, hmaps p.1 hp1, ⟨hp1, rfl⟩, ⟨hp2, heq.symm⟩⟩
      · rintro ⟨q, _, ⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
        exact ⟨⟨hp1, hp2⟩, h1.trans h2.symm⟩
    have hdisj : (Finset.range (2 ^ M) : Set ℕ).PairwiseDisjoint
        (fun q => U.filter (fun u => qf u = q) ×ˢ U.filter (fun v => qf v = q)) := by
      intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_product, Finset.mem_filter] at hp1 hp2
      exact hne (hp1.1.2.symm.trans hp2.1.2)
    have hcnt : ((U ×ˢ U).filter (fun p => qf p.1 = qf p.2)).card =
        ∑ q ∈ Finset.range (2 ^ M), (U.filter (fun u => qf u = q)).card ^ 2 := by
      rw [hpart, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.card_product, sq]
    have hcntR : (((U ×ˢ U).filter (fun p => qf p.1 = qf p.2)).card : ℝ) =
        ∑ q ∈ Finset.range (2 ^ M), ((U.filter (fun u => qf u = q)).card : ℝ) ^ 2 := by
      exact_mod_cast hcnt
    rw [hcntR, Finset.sum_div]
    unfold dyadicL2CollisionEnergy
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_lt : q < 2 ^ M := Finset.mem_range.mp hq
    unfold tubeOutputMeasure
    simp [hUne, hq_lt, div_pow, qf]
  have hsub : (U ×ˢ U).filter (fun p => qf p.1 = qf p.2) ⊆
      shifts.biUnion (fun t =>
        (U ×ˢ U).filter (fun p => fc p.2 = fc p.1 + (t : ZMod (3 ^ A)) * s)) := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hpm := Finset.mem_product.mp hpf.1
    obtain ⟨t, ht_abs, hcon⟩ := fullWord_q_collision_bounded_wrap_mod_three_pow K M A
      p.1 p.2 (hU p.1 hpm.1) (hU p.2 hpm.2) hpf.2
    have hneg_mem : (-t) ∈ shifts := by
      rw [Finset.mem_Icc]
      have ha := abs_le.mp ht_abs
      constructor <;> omega
    refine Finset.mem_biUnion.mpr ⟨-t, hneg_mem, Finset.mem_filter.mpr ⟨hpf.1, ?_⟩⟩
    have hcon' : fc p.1 - fc p.2 = (t : ZMod (3 ^ A)) * s := by
      dsimp [fc, s]
      push_cast at hcon ⊢
      exact hcon
    calc fc p.2 = fc p.1 - (fc p.1 - fc p.2) := by ring
      _ = fc p.1 - (t : ZMod (3 ^ A)) * s := by rw [hcon']
      _ = fc p.1 + ((-t : ℤ) : ZMod (3 ^ A)) * s := by push_cast; ring
  have hcard_le : (((U ×ˢ U).filter (fun p => qf p.1 = qf p.2)).card : ℝ) ≤
      ∑ t ∈ shifts, (((U ×ˢ U).filter (fun p => fc p.2 = fc p.1 + (t : ZMod (3 ^ A)) * s)).card : ℝ) := by
    have hNat : ((U ×ˢ U).filter (fun p => qf p.1 = qf p.2)).card ≤
        ∑ t ∈ shifts, ((U ×ˢ U).filter (fun p => fc p.2 = fc p.1 + (t : ZMod (3 ^ A)) * s)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hNat
  have hshift_id : ∀ t : ℤ,
      (((U ×ˢ U).filter (fun p => fc p.2 = fc p.1 + (t : ZMod (3 ^ A)) * s)).card : ℝ) /
          (U.card : ℝ) ^ 2 =
        ∑ r : ZMod (3 ^ A), ν r * ν (r + (t : ZMod (3 ^ A)) * s) := fun t => by
    let c := (t : ZMod (3 ^ A)) * s
    have hpart : (U ×ˢ U).filter (fun p => fc p.2 = fc p.1 + c) =
        (Finset.univ : Finset (ZMod (3 ^ A))).biUnion (fun r =>
          U.filter (fun u => fc u = r) ×ˢ U.filter (fun v => fc v = r + c)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, heq⟩; exact ⟨fc p.1, ⟨hp1, rfl⟩, ⟨hp2, heq⟩⟩
      · rintro ⟨r, ⟨hp1, h1⟩, ⟨hp2, h2⟩⟩; exact ⟨⟨hp1, hp2⟩, by rw [h1, h2]⟩
    have hdisj : ((Finset.univ : Finset (ZMod (3 ^ A))) : Set (ZMod (3 ^ A))).PairwiseDisjoint
        (fun r => U.filter (fun u => fc u = r) ×ˢ U.filter (fun v => fc v = r + c)) := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_product, Finset.mem_filter] at hp1 hp2
      exact hne (hp1.1.2.symm.trans hp2.1.2)
    have hcnt : ((U ×ˢ U).filter (fun p => fc p.2 = fc p.1 + c)).card =
        ∑ r : ZMod (3 ^ A),
          (U.filter (fun u => fc u = r)).card * (U.filter (fun v => fc v = r + c)).card := by
      rw [hpart, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun r _ => Finset.card_product _ _
    have hcntR : (((U ×ˢ U).filter (fun p => fc p.2 = fc p.1 + c)).card : ℝ) =
        ∑ r : ZMod (3 ^ A), ((U.filter (fun u => fc u = r)).card : ℝ) *
          ((U.filter (fun v => fc v = r + c)).card : ℝ) := by exact_mod_cast hcnt
    rw [hcntR, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hνr : ν r = ((U.filter (fun u => fc u = r)).card : ℝ) / (U.card : ℝ) := by
      dsimp [ν, wordCThreeAdicMeasure, fc]; simp [hUne]
    have hνrc : ν (r + c) = ((U.filter (fun v => fc v = r + c)).card : ℝ) / (U.card : ℝ) := by
      dsimp [ν, wordCThreeAdicMeasure, fc]; simp [hUne]
    rw [hνr, hνrc]
    field_simp [hU_ne]
  rw [hl2_pair]
  calc (((U ×ˢ U).filter (fun p => qf p.1 = qf p.2)).card : ℝ) / (U.card : ℝ) ^ 2
      ≤ (∑ t ∈ shifts, (((U ×ˢ U).filter (fun p =>
            fc p.2 = fc p.1 + (t : ZMod (3 ^ A)) * s)).card : ℝ)) / (U.card : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hcard_le (by positivity)
    _ = ∑ t ∈ shifts, (((U ×ˢ U).filter (fun p =>
          fc p.2 = fc p.1 + (t : ZMod (3 ^ A)) * s)).card : ℝ) / (U.card : ℝ) ^ 2 := Finset.sum_div _ _ _
    _ = ∑ t ∈ shifts, ∑ r : ZMod (3 ^ A), ν r * ν (r + (t : ZMod (3 ^ A)) * s) :=
          Finset.sum_congr rfl fun t _ => hshift_id t

/-- Direct full-word `3`-adic shifted-autocorrelation bound discharges `TubeOutputModTwoPowL2BoundAt58`
and `[1, 35]` cycle expulsion without `EffectiveABC` (`0` Premises, `#505`). -/
theorem w113_three_adic_shifted_autocorr_discharges_1_35_expulsion
    (h_autocorr : ∀ W_strip : ℝ, 0 ≤ W_strip →
      (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∃ C₃ : ℝ, 1 ≤ C₃ ∧
        ∀ (a_base : ℝ) (K A : ℕ), 128 ≤ K → A ≤ K →
          let M := (58 * K) / 100
          let T_bound := (2 * 3 ^ A) / 2 ^ M
          let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
          let U := w113TubeStrip a_base W_strip K A
          U.Nonempty →
          let ν := wordCThreeAdicMeasure K A U
          ∑ t ∈ Finset.Icc (-(T_bound : ℤ)) (T_bound : ℤ),
              ∑ r : ZMod (3 ^ A), ν r * ν (r + (t : ZMod (3 ^ A)) * s) ≤
            C₃ * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) :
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
    obtain ⟨C₃, hC3, hinst⟩ := h_autocorr W_strip hW_nn hW_lt
    refine ⟨C₃, hC3, fun a_base K A hK128 hAK => ?_⟩
    intro M U
    by_cases hUne : U.Nonempty
    · have hU_ones : ∀ u ∈ U, onesTotal K (extendWord K u) = A :=
        fun u hu => (Finset.mem_filter.mp hu).2
      have hbd := (tubeOutputMeasure_l2_le_three_adic_shifted_autocorr K M A U hUne hU_ones).trans
        (hinst a_base K A hK128 hAK hUne)
      have hmul := mul_le_mul_of_nonneg_left hbd (sq_nonneg (U.card : ℝ))
      rw [w113_tubeOutputMeasure_l2_eq_wordShortcutOut_energy K M A U hUne hU_ones] at hmul
      have hU_ne : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hUne.card_pos).ne'
      have hrew : (U.card : ℝ) ^ 2 * (C₃ * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) =
          C₃ * ((U.card : ℝ) + (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M) := by
        field_simp [hU_ne]
      exact hmul.trans_eq hrew
    · rw [Finset.not_nonempty_iff_eq_empty] at hUne
      simp [hUne]
  exact ⟨hl2, fun hmu => tube_output_l2_at58_implies_1_35_combined_expulsion hl2 hmu⟩

/-- **Principal Declaration `#505` (`Track 74A`: `DE-0163` Fourier-Spike Barrier & Direct `2`-Adic-to-`3`-Adic Duality):** -/
theorem w113_de0163_fourier_spike_barrier_and_direct_two_to_three_adic_l2_duality :
    (∀ (K₁ K₂ M A₁ : ℕ), 2 ≤ M → ∀ (U₁ : Finset (Fin K₁ → Bool)), U₁.Nonempty →
      (∀ u ∈ U₁, onesTotal K₁ (extendWord K₁ u) = A₁) →
      3 ^ A₁ * (2 ^ (K₁ + K₂) + 2 ^ K₁) ≤ 2 ^ (K₁ + K₂ + M - 2) →
      1 / 2 ≤ ‖zmodFT (2 ^ M) (cutPrefixMeasure K₁ K₂ M A₁ U₁) ((3 : ZMod (2 ^ M)) ^ A₁)‖ ^ 2) ∧
    (∀ (K M A : ℕ) (U : Finset (Fin K → Bool)), U.Nonempty →
      (∀ u ∈ U, onesTotal K (extendWord K u) = A) →
      let T_bound : ℕ := (2 * 3 ^ A) / 2 ^ M
      let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
      let ν := wordCThreeAdicMeasure K A U
      dyadicL2CollisionEnergy (tubeOutputMeasure K M A U) M ≤
        ∑ t ∈ Finset.Icc (-(T_bound : ℤ)) (T_bound : ℤ),
          ∑ r : ZMod (3 ^ A), ν r * ν (r + (t : ZMod (3 ^ A)) * s)) ∧
    ((∀ W_strip : ℝ, 0 ≤ W_strip →
      (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∃ C₃ : ℝ, 1 ≤ C₃ ∧
        ∀ (a_base : ℝ) (K A : ℕ), 128 ≤ K → A ≤ K →
          let M := (58 * K) / 100
          let T_bound := (2 * 3 ^ A) / 2 ^ M
          let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
          let U := w113TubeStrip a_base W_strip K A
          U.Nonempty →
          let ν := wordCThreeAdicMeasure K A U
          ∑ t ∈ Finset.Icc (-(T_bound : ℤ)) (T_bound : ℤ),
              ∑ r : ZMod (3 ^ A), ν r * ν (r + (t : ZMod (3 ^ A)) * s) ≤
            C₃ * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) →
      TubeOutputModTwoPowL2BoundAt58) := by
  refine ⟨fun K₁ K₂ M A₁ hM2 U₁ hU1 hones hbd =>
      de0163_prefix_fourier_spike_barrier K₁ K₂ M A₁ hM2 U₁ hU1 hones hbd,
    fun K M A U hUne hones =>
      tubeOutputMeasure_l2_le_three_adic_shifted_autocorr K M A U hUne hones,
    fun hauto => (w113_three_adic_shifted_autocorr_discharges_1_35_expulsion hauto).1⟩

end CollatzAnalytic.W113DE0163FourierSpikeBarrierAndDirectTwoToThreeAdicL2DualityCore

-- APAF Bioinformatics | W113DE0163FourierSpikeBarrierAndDirectTwoToThreeAdicL2DualityCore.lean | Approved | 2026-12-17
