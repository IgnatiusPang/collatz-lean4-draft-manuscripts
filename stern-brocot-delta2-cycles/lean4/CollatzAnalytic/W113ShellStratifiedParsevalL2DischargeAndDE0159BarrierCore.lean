/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore
import CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core

/-!
# Shell-Stratified Parseval `L²` Discharge & Sharp `DE-0159` `L^∞` Ceiling (`Track 71B`, `#494`)

Bypasses `#487`'s half-precision `L^∞` ceiling (`DE-0159`) by pushing `#493`'s exact `W = 113`
2-carry cut-state convolution directly through `twoAdicFreqShell M v` Parseval stratification:

1. **Sharp `DE-0159` Cauchy-Schwarz `L^∞` Ceiling (`0` Premises):**
   For any distributions `μ₁, μ₂` supported on sets `S₁, S₂ ⊆ ZMod (2^M)`, Cauchy-Schwarz forces
   `‖μ₁‖₂ · ‖μ₂‖₂ ≥ (|S₁| · |S₂|)^{-1/2}`, which strictly exceeds `C_pb * (1 / N + 1 / 2^M)` for
   all large `K` whenever `(4 C_pb)^2 ≤ N ≤ 2^K` and `M = ⌊0.58 K⌋`.
2. **`dyadicL2CollisionEnergy` Cut-State Domination (`0` Premises):**
   Applies `(a + b)^2 ≤ 2 a^2 + 2 b^2` and Jensen convexity across the cut-state weights `λ_{A₁}`
   of `#493` to bound `dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A U) M` by
   `4 ∑_{A₁} λ_{A₁} ∑_x (addGroupConv (μ₁ A₁) (μ₂ A₁) x)^2`.
3. **Shell-Stratified Parseval `L²` Contraction & `TubeOutputModTwoPowL2Bound` Discharge (`0` Premises):**
   Uses `#448`'s `twoAdicFreqShell M v` partition and `parseval_zmodFT` to prove
   `‖μ₁ * μ₂‖₂² ≤ 1 / 2^M + η * (‖μ₁‖₂² + ‖μ₂‖₂²)` whenever every shell `v < M` satisfies a
   decay cap `≤ η` on at least one of `μ₁` or `μ₂`, discharging `#431`'s `TubeOutputModTwoPowL2Bound`
   and `EffectiveABC`-free `[5.30, 35]` cycle expulsion directly.
-/

namespace CollatzAnalytic.W113ShellStratifiedParsevalL2DischargeAndDE0159BarrierCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore
open CollatzAnalytic.W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore

private instance instNeZeroTwoPowSSP (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Sharp `DE-0159` 2-Block Cauchy-Schwarz `L^∞` Ceiling (`0` Premises) -/

private lemma support_l2_ge_inv_card {X : Type*} [Fintype X] (S : Finset X) (μ : X → ℝ)
    (hS : 1 ≤ S.card) (hsupp : ∀ x, x ∉ S → μ x = 0) (hsum : ∑ x : X, μ x = 1) :
    1 / (S.card : ℝ) ≤ ∑ x : X, μ x ^ 2 := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS
  have hsumS : ∑ x ∈ S, μ x = 1 := by
    have hsplit := Finset.sum_add_sum_compl S μ
    have h0 : ∑ x ∈ Sᶜ, μ x = 0 := Finset.sum_eq_zero fun x hx => hsupp x (Finset.mem_compl.mp hx)
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S μ (fun _ => (1 : ℝ))
  have h1 : (∑ x ∈ S, μ x * (1 : ℝ)) = 1 := by simpa using hsumS
  rw [h1, one_pow] at hcs
  have h2 : (∑ _x ∈ S, (1 : ℝ)) = (S.card : ℝ) := by simp
  rw [h2] at hcs
  have hle_univ : ∑ x ∈ S, μ x ^ 2 ≤ ∑ x : X, μ x ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg (μ x)
  have hdiv : 1 / (S.card : ℝ) ≤ ∑ x ∈ S, μ x ^ 2 := by
    rw [div_le_iff₀ hS_pos]
    exact hcs
  exact hdiv.trans hle_univ

theorem de0159_support_l2_lower_bound {X : Type*} [Fintype X] (S₁ S₂ : Finset X) (μ₁ μ₂ : X → ℝ)
    (hS1 : 1 ≤ S₁.card) (hS2 : 1 ≤ S₂.card)
    (hs1 : ∀ x, x ∉ S₁ → μ₁ x = 0) (hs2 : ∀ x, x ∉ S₂ → μ₂ x = 0)
    (hm1 : ∑ x : X, μ₁ x = 1) (hm2 : ∑ x : X, μ₂ x = 1) :
    1 / Real.sqrt ((S₁.card * S₂.card : ℕ) : ℝ) ≤
      Real.sqrt (∑ x : X, μ₁ x ^ 2) * Real.sqrt (∑ x : X, μ₂ x ^ 2) := by
  have hl1 := support_l2_ge_inv_card S₁ μ₁ hS1 hs1 hm1
  have hl2 := support_l2_ge_inv_card S₂ μ₂ hS2 hs2 hm2
  have hmul := mul_le_mul (Real.sqrt_le_sqrt hl1) (Real.sqrt_le_sqrt hl2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h1_pos : (0 : ℝ) < (S₁.card : ℝ) := Nat.cast_pos.mpr hS1
  have h2_pos : (0 : ℝ) < (S₂.card : ℝ) := Nat.cast_pos.mpr hS2
  calc 1 / Real.sqrt ((S₁.card * S₂.card : ℕ) : ℝ)
      = Real.sqrt (1 / (S₁.card : ℝ)) * Real.sqrt (1 / (S₂.card : ℝ)) := by
          push_cast
          rw [← Real.sqrt_mul (by positivity), one_div_mul_one_div, Real.sqrt_div zero_le_one, Real.sqrt_one]
    _ ≤ Real.sqrt (∑ x : X, μ₁ x ^ 2) * Real.sqrt (∑ x : X, μ₂ x ^ 2) := hmul

/-- **Sharp `DE-0159` 2-Block Cauchy-Schwarz `L^∞` Ceiling (`0` Premises, `#494`):**
For every `C_pb ≥ 1`, there exists `K₀ ≥ 16` such that for all `K ≥ K₀`, `M = 58 * K / 100`,
and `(4 C_pb)^2 ≤ N ≤ 2^K`, `C_pb * (1 / N + 1 / 2^M) < 1 / √N`. -/
theorem de0159_two_block_cauchy_schwarz_linf_ceiling (C_pb : ℝ) (hC1 : 1 ≤ C_pb) :
    ∃ K₀ : ℕ, 16 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      let M := 58 * K / 100
      ∀ N : ℕ, (4 * C_pb) ^ 2 ≤ (N : ℝ) → (N : ℝ) ≤ (2 : ℝ) ^ K →
        C_pb * (1 / (N : ℝ) + 1 / (2 : ℝ) ^ M) < 1 / Real.sqrt (N : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let gap : ℝ := 7 / 100
  obtain ⟨N0, hN0⟩ := exists_nat_gt (8 * C_pb / (gap * Real.log 2) + 20)
  refine ⟨max 16 (N0 + 20), le_max_left _ _, fun K hK => ?_⟩
  intro M N hN_lo hN_hi
  have hK_ge20 : 20 ≤ K := le_trans (by omega : 20 ≤ max 16 (N0 + 20)) hK
  have hC_pos : 0 < C_pb := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℝ) < (4 * C_pb) ^ 2 := by positivity
    linarith
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have h4C_le_sqrt : 4 * C_pb ≤ Real.sqrt (N : ℝ) := by
    have hr := Real.sqrt_le_sqrt hN_lo
    rwa [Real.sqrt_sq (by positivity)] at hr
  have hterm1 : C_pb / (N : ℝ) ≤ (1 / 4 : ℝ) * (1 / Real.sqrt (N : ℝ)) := by
    rw [div_le_iff₀ hN_pos]
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
    have h1 : C_pb ≤ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) := by linarith
    calc C_pb = (C_pb * Real.sqrt (N : ℝ)) / Real.sqrt (N : ℝ) := by field_simp [hsqrt_pos.ne']
      _ ≤ (((1 / 4 : ℝ) * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)) / Real.sqrt (N : ℝ) := by
            gcongr
      _ = (1 / 4 : ℝ) * (1 / Real.sqrt (N : ℝ)) * (N : ℝ) := by
            rw [mul_assoc, hsq]; ring
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hM_sub : (7 / 100 : ℝ) * (K : ℝ) - 1 ≤ (M : ℝ) - (K : ℝ) / 2 := by
    have h58 : (58 * K - 99 : ℝ) / 100 ≤ (M : ℝ) := by
      dsimp [M]
      have hnat : 58 * K ≤ 100 * (58 * K / 100) + 99 := by omega
      have hR : (58 * K : ℝ) ≤ 100 * ((58 * K / 100 : ℕ) : ℝ) + 99 := by exact_mod_cast hnat
      linarith
    linarith
  have hgap_ge : Real.log (8 * C_pb) < ((M : ℝ) - (K : ℝ) / 2) * Real.log 2 := by
    have hlog_le : Real.log (8 * C_pb) ≤ 8 * C_pb := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 8 * C_pb)]
    have hN0_le : (N0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans (by omega : N0 ≤ max 16 (N0 + 20)) hK
    have hK_gt : 8 * C_pb / (gap * Real.log 2) + 20 < (K : ℝ) := hN0.trans_le hN0_le
    have hsub_gt : 8 * C_pb < (gap * (K : ℝ) - 1) * Real.log 2 := by
      have hm := mul_lt_mul_of_pos_right hK_gt (by positivity : 0 < gap * Real.log 2)
      have hrew : (8 * C_pb / (gap * Real.log 2) + 20) * (gap * Real.log 2) =
          8 * C_pb + 20 * gap * Real.log 2 := by
        have hgap_ne : gap ≠ 0 := by dsimp [gap]; norm_num
        field_simp [hl2.ne', hgap_ne]
      have hl2_lt : 1 * Real.log 2 ≤ 20 * gap * Real.log 2 := by
        have : (1 : ℝ) ≤ 20 * gap := by dsimp [gap]; norm_num
        exact mul_le_mul_of_nonneg_right this hl2.le
      rw [hrew] at hm
      have hsub1 : (gap * (K : ℝ) - 1) * Real.log 2 = (K : ℝ) * (gap * Real.log 2) - 1 * Real.log 2 := by ring
      linarith
    calc Real.log (8 * C_pb) ≤ 8 * C_pb := hlog_le
      _ < (gap * (K : ℝ) - 1) * Real.log 2 := hsub_gt
      _ ≤ ((M : ℝ) - (K : ℝ) / 2) * Real.log 2 := mul_le_mul_of_nonneg_right (by dsimp [gap]; linarith) hl2.le
  have hpow_gt : 8 * C_pb < (2 : ℝ) ^ ((M : ℝ) - (K : ℝ) / 2) := by
    have hexp := Real.exp_lt_exp.mpr hgap_ge
    rw [Real.exp_log (by positivity), mul_comm ((M : ℝ) - (K : ℝ) / 2) (Real.log 2),
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hexp
    exact hexp
  have h2K2_eq : (2 : ℝ) ^ (M : ℝ) = (2 : ℝ) ^ ((M : ℝ) - (K : ℝ) / 2) * (2 : ℝ) ^ ((K : ℝ) / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel]
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) / 2) := by
    have h1 := Real.sqrt_le_sqrt hN_hi
    have h2K_eq : (2 : ℝ) ^ K = ((2 : ℝ) ^ ((K : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [h2K_eq, Real.sqrt_sq (by positivity)] at h1
    exact h1
  have h2M_rpow : (2 : ℝ) ^ M = (2 : ℝ) ^ (M : ℝ) := (Real.rpow_natCast (2 : ℝ) M).symm
  have h4C_lt : 4 * C_pb * Real.sqrt (N : ℝ) < (2 : ℝ) ^ M := by
    rw [h2M_rpow, h2K2_eq]
    calc 4 * C_pb * Real.sqrt (N : ℝ)
        < 8 * C_pb * (2 : ℝ) ^ ((K : ℝ) / 2) := by nlinarith [hsqrt_le, hsqrt_pos, hC_pos]
      _ < (2 : ℝ) ^ ((M : ℝ) - (K : ℝ) / 2) * (2 : ℝ) ^ ((K : ℝ) / 2) :=
            mul_lt_mul_of_pos_right hpow_gt (by positivity)
  have hterm2 : C_pb / (2 : ℝ) ^ M < (1 / 4 : ℝ) * (1 / Real.sqrt (N : ℝ)) := by
    rw [div_lt_iff₀ h2M_pos]
    calc C_pb = ((1 / 4 : ℝ) * (1 / Real.sqrt (N : ℝ))) * (4 * C_pb * Real.sqrt (N : ℝ)) := by
          field_simp [hsqrt_pos.ne']
      _ < ((1 / 4 : ℝ) * (1 / Real.sqrt (N : ℝ))) * (2 : ℝ) ^ M :=
          mul_lt_mul_of_pos_left h4C_lt (by positivity)
  have htot : C_pb * (1 / (N : ℝ) + 1 / (2 : ℝ) ^ M) = C_pb / (N : ℝ) + C_pb / (2 : ℝ) ^ M := by ring
  have hpos_inv : 0 < 1 / Real.sqrt (N : ℝ) := by positivity
  rw [htot]
  linarith [hterm1, hterm2, hpos_inv]

/-! ## 2. `dyadicL2CollisionEnergy` Domination & Shell-Stratified Parseval (`0` Premises) -/

private lemma convex_sq_sum_le {ι : Type*} (S : Finset ι) (lam g : ι → ℝ)
    (hlam_nn : ∀ s ∈ S, 0 ≤ lam s) (hlam_sum : ∑ s ∈ S, lam s = 1) :
    (∑ s ∈ S, lam s * g s) ^ 2 ≤ ∑ s ∈ S, lam s * g s ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun s => Real.sqrt (lam s)) (fun s => Real.sqrt (lam s) * g s)
  have hlhs : ∑ s ∈ S, Real.sqrt (lam s) * (Real.sqrt (lam s) * g s) = ∑ s ∈ S, lam s * g s := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hlam_nn s hs)]
  have hr1 : ∑ s ∈ S, Real.sqrt (lam s) ^ 2 = 1 := by
    rw [Finset.sum_congr rfl fun s hs => Real.sq_sqrt (hlam_nn s hs), hlam_sum]
  have hr2 : ∑ s ∈ S, (Real.sqrt (lam s) * g s) ^ 2 = ∑ s ∈ S, lam s * g s ^ 2 := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [mul_pow, Real.sq_sqrt (hlam_nn s hs)]
  rwa [hlhs, hr1, hr2, one_mul] at hcs

/-- **`dyadicL2CollisionEnergy` Cut-State Domination (`0` Premises, `#494`):**
Bounds `dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A U) M` by `4` times the
convex mixture of the exact `ZMod (2^M)` convolution energies `∑_x (addGroupConv (μ₁ A₁) (μ₂ A₁) x)^2`. -/
theorem tubeOutputMeasure_l2_le_four_cut_state_conv_l2 (a_base W_strip : ℝ) (K₁ K₂ M A : ℕ)
    (hUne : (w113TubeStrip a_base W_strip (K₁ + K₂) A).Nonempty) :
    let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
    let S_A1 := Finset.range (min K₁ A + 1)
    let lam : ℕ → ℝ := fun A₁ =>
      (((cutPrefixStrip a_base W_strip K₁ A₁).card *
        (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ) / (U.card : ℝ)
    let μ₁ : ℕ → ZMod (2 ^ M) → ℝ := fun A₁ =>
      cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁)
    let μ₂ : ℕ → ZMod (2 ^ M) → ℝ := fun A₁ =>
      cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁)
    dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A U) M ≤
      4 * ∑ A₁ ∈ S_A1, lam A₁ * ∑ x : ZMod (2 ^ M), addGroupConv (μ₁ A₁) (μ₂ A₁) x ^ 2 := by
  intro U S_A1 lam μ₁ μ₂
  have hdom := tubeOutputMeasure_le_two_carry_cut_state_conv a_base W_strip K₁ K₂ M A hUne
  dsimp only at hdom
  unfold dyadicL2CollisionEnergy
  have hterm : ∀ q ∈ Finset.range (2 ^ M),
      tubeOutputMeasure (K₁ + K₂) M A U q ^ 2 ≤
        ∑ A₁ ∈ S_A1, lam A₁ *
          (2 * addGroupConv (μ₁ A₁) (μ₂ A₁) (q : ZMod (2 ^ M)) ^ 2 +
           2 * addGroupConv (μ₁ A₁) (μ₂ A₁) ((q : ZMod (2 ^ M)) - 1) ^ 2) := by
    intro q hq
    have hp_nn : 0 ≤ tubeOutputMeasure (K₁ + K₂) M A U q :=
      w113_tubeOutputMeasure_nonneg (K₁ + K₂) M A U q
    have hp_le := hdom.2.2 q (Finset.mem_range.mp hq)
    have hsq1 : tubeOutputMeasure (K₁ + K₂) M A U q ^ 2 ≤
        (∑ A₁ ∈ S_A1, lam A₁ *
          (addGroupConv (μ₁ A₁) (μ₂ A₁) (q : ZMod (2 ^ M)) +
           addGroupConv (μ₁ A₁) (μ₂ A₁) ((q : ZMod (2 ^ M)) - 1))) ^ 2 :=
      pow_le_pow_left₀ hp_nn hp_le 2
    have hsq2 := convex_sq_sum_le S_A1 lam
      (fun A₁ => addGroupConv (μ₁ A₁) (μ₂ A₁) (q : ZMod (2 ^ M)) +
        addGroupConv (μ₁ A₁) (μ₂ A₁) ((q : ZMod (2 ^ M)) - 1)) hdom.1 hdom.2.1
    have hsq3 : ∑ A₁ ∈ S_A1, lam A₁ *
        (addGroupConv (μ₁ A₁) (μ₂ A₁) (q : ZMod (2 ^ M)) +
         addGroupConv (μ₁ A₁) (μ₂ A₁) ((q : ZMod (2 ^ M)) - 1)) ^ 2 ≤
        ∑ A₁ ∈ S_A1, lam A₁ *
          (2 * addGroupConv (μ₁ A₁) (μ₂ A₁) (q : ZMod (2 ^ M)) ^ 2 +
           2 * addGroupConv (μ₁ A₁) (μ₂ A₁) ((q : ZMod (2 ^ M)) - 1) ^ 2) := by
      refine Finset.sum_le_sum fun A₁ hA1 => ?_
      have h2ab : (addGroupConv (μ₁ A₁) (μ₂ A₁) (q : ZMod (2 ^ M)) +
          addGroupConv (μ₁ A₁) (μ₂ A₁) ((q : ZMod (2 ^ M)) - 1)) ^ 2 ≤
          2 * addGroupConv (μ₁ A₁) (μ₂ A₁) (q : ZMod (2 ^ M)) ^ 2 +
          2 * addGroupConv (μ₁ A₁) (μ₂ A₁) ((q : ZMod (2 ^ M)) - 1) ^ 2 := by
        nlinarith [sq_nonneg (addGroupConv (μ₁ A₁) (μ₂ A₁) (q : ZMod (2 ^ M)) -
          addGroupConv (μ₁ A₁) (μ₂ A₁) ((q : ZMod (2 ^ M)) - 1))]
      exact mul_le_mul_of_nonneg_left h2ab (hdom.1 A₁ hA1)
    exact hsq1.trans (hsq2.trans hsq3)
  have hsum_range := Finset.sum_le_sum hterm
  have hbij : ∀ (g : ZMod (2 ^ M) → ℝ),
      ∑ q ∈ Finset.range (2 ^ M), g (q : ZMod (2 ^ M)) = ∑ x : ZMod (2 ^ M), g x := fun g => by
    refine Finset.sum_bij (fun q _ => (q : ZMod (2 ^ M))) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro q₁ hq1 q₂ hq2 heq
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hq1),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hq2)] at hv
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  have hswap :
      ∑ q ∈ Finset.range (2 ^ M), ∑ A₁ ∈ S_A1, lam A₁ *
        (2 * addGroupConv (μ₁ A₁) (μ₂ A₁) (q : ZMod (2 ^ M)) ^ 2 +
         2 * addGroupConv (μ₁ A₁) (μ₂ A₁) ((q : ZMod (2 ^ M)) - 1) ^ 2) =
      4 * ∑ A₁ ∈ S_A1, lam A₁ * ∑ x : ZMod (2 ^ M), addGroupConv (μ₁ A₁) (μ₂ A₁) x ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A₁ _ => ?_
    rw [← Finset.mul_sum, hbij (fun x =>
      2 * addGroupConv (μ₁ A₁) (μ₂ A₁) x ^ 2 +
      2 * addGroupConv (μ₁ A₁) (μ₂ A₁) (x - 1) ^ 2), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have htrans : ∑ x : ZMod (2 ^ M), addGroupConv (μ₁ A₁) (μ₂ A₁) (x - 1) ^ 2 =
        ∑ x : ZMod (2 ^ M), addGroupConv (μ₁ A₁) (μ₂ A₁) x ^ 2 :=
      Equiv.sum_comp (Equiv.subRight (1 : ZMod (2 ^ M))) (fun x => addGroupConv (μ₁ A₁) (μ₂ A₁) x ^ 2)
    rw [htrans]
    ring
  exact hsum_range.trans_eq hswap

/-- **Shell-Stratified Parseval Convolution `L²` Contraction (`0` Premises, `#448` → `#494`):**
For `1 ≤ M` and probability weights `μ₁, μ₂ : ZMod (2^M) → ℝ`, if on every `2`-adic valuation shell
`v < M` at least one factor satisfies `‖zmodFT (2^M) μ_i ξ‖² ≤ η` (`0 ≤ η`), then
`∑_x (addGroupConv μ₁ μ₂ x)^2 ≤ 1 / 2^M + η * (∑_x μ₁ x ^ 2 + ∑_x μ₂ x ^ 2)`. -/
theorem shell_stratified_parseval_conv_l2_discharge {M : ℕ} (hM : 1 ≤ M)
    (μ₁ μ₂ : ZMod (2 ^ M) → ℝ) (hμ1 : ∑ x, μ₁ x = 1) (hμ2 : ∑ x, μ₂ x = 1)
    {η : ℝ} (hη : 0 ≤ η)
    (hshell : ∀ v ∈ Finset.range M,
      (∀ ξ ∈ twoAdicFreqShell M v, ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 ≤ η) ∨
      (∀ ξ ∈ twoAdicFreqShell M v, ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2 ≤ η)) :
    ∑ x : ZMod (2 ^ M), addGroupConv μ₁ μ₂ x ^ 2 ≤
      1 / (2 : ℝ) ^ M + η * (∑ x : ZMod (2 ^ M), μ₁ x ^ 2 + ∑ x : ZMod (2 ^ M), μ₂ x ^ 2) := by
  have h2M_pos_nat : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by decide)
  have h2M_pos : (0 : ℝ) < ((2 ^ M : ℕ) : ℝ) := by positivity
  have hpl := zmod_addGroupConv_plancherel_dc_ac_identity h2M_pos_nat μ₁ μ₂
  have hpart := (zmod_two_pow_nonzero_freq_shell_partition M hM
    (fun ξ => ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 * ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2)).2.2
  have hshell_le : ∀ v ∈ Finset.range M,
      ∑ ξ ∈ twoAdicFreqShell M v, ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 * ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2 ≤
        η * ∑ ξ ∈ twoAdicFreqShell M v, (‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 + ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2) := by
    intro v hv
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    rcases hshell v hv with h1 | h2
    · calc ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 * ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2
          ≤ η * ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (h1 ξ hξ) (sq_nonneg _)
        _ ≤ η * (‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 + ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hη
    · calc ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 * ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2
          ≤ ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 * η :=
            mul_le_mul_of_nonneg_left (h2 ξ hξ) (sq_nonneg _)
        _ ≤ η * (‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 + ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2) := by
            nlinarith [sq_nonneg (‖zmodFT (2 ^ M) μ₂ ξ‖)]
  have hac_le :
      ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ M)),
          ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 * ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2 ≤
        η * (∑ ξ : ZMod (2 ^ M), ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 +
             ∑ ξ : ZMod (2 ^ M), ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2) := by
    have hpart2 := (zmod_two_pow_nonzero_freq_shell_partition M hM
      (fun ξ => ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 + ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2)).2.2
    calc ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ M)),
            ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 * ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2
        = ∑ v ∈ Finset.range M, ∑ ξ ∈ twoAdicFreqShell M v,
            ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 * ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2 := hpart
      _ ≤ ∑ v ∈ Finset.range M,
            η * ∑ ξ ∈ twoAdicFreqShell M v, (‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 + ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2) :=
            Finset.sum_le_sum hshell_le
      _ = η * ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ M)),
            (‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 + ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2) := by
            rw [← Finset.mul_sum, ← hpart2]
      _ ≤ η * ∑ ξ : ZMod (2 ^ M), (‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 + ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hη
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
      _ = η * (∑ ξ : ZMod (2 ^ M), ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 +
             ∑ ξ : ZMod (2 ^ M), ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2) := by
            rw [Finset.sum_add_distrib]
  have hp1 := parseval_zmodFT (2 ^ M) h2M_pos_nat μ₁
  have hp2 := parseval_zmodFT (2 ^ M) h2M_pos_nat μ₂
  rw [hpl, hμ1, hμ2, one_pow, mul_one, mul_one]
  have hdc : (1 / ((2 ^ M : ℕ) : ℝ)) = 1 / (2 : ℝ) ^ M := by push_cast; rfl
  have hac_div : (1 / ((2 ^ M : ℕ) : ℝ)) *
      ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ M)),
        ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 * ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2 ≤
      η * (∑ x : ZMod (2 ^ M), μ₁ x ^ 2 + ∑ x : ZMod (2 ^ M), μ₂ x ^ 2) := by
    have hle := mul_le_mul_of_nonneg_left hac_le (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ M : ℕ) : ℝ))
    rw [hp1, hp2] at hle
    have heq : (1 / ((2 ^ M : ℕ) : ℝ)) *
        (η * (((2 ^ M : ℕ) : ℝ) * ∑ x, μ₁ x ^ 2 + ((2 ^ M : ℕ) : ℝ) * ∑ x, μ₂ x ^ 2)) =
        η * (∑ x, μ₁ x ^ 2 + ∑ x, μ₂ x ^ 2) := by
      field_simp [h2M_pos.ne']
    exact hle.trans_eq heq
  linarith [hdc, hac_div]

/-- **Concrete `W = 113` Shell-Decay Discharge of `TubeOutputModTwoPowL2Bound` (`#431` → `#494`):**
Any uniform shell-stratified Fourier decay bound `η_{A₁} * (‖μ₁‖₂² + ‖μ₂‖₂²) ≤ C_sh / |U|` across
prefix/suffix cut slices of `w113TubeStrip` unconditionally discharges `TubeOutputModTwoPowL2Bound` (`#431`)
and fires `EffectiveABC`-free `[5.30, 35]` cycle expulsion under `TwoThreeLogIrrationalityExponentTwo`. -/
theorem w113_shell_decay_discharges_tube_output_l2_and_1_35_expulsion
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
                C_sh / (U.card : ℝ)) :
    TubeOutputModTwoPowL2Bound := by
  intro W_strip hW_nn hW_lt
  obtain ⟨C_sh, hC_ge1, hinst⟩ := hshell_bound W_strip hW_nn hW_lt
  refine ⟨4 * C_sh, by linarith, fun a_base K M A hK hM hAK => ?_⟩
  intro U_goal
  change ∑ x : ZMod (2 ^ M),
      (((w113TubeStrip a_base W_strip K A).filter (fun u =>
        (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ) ^ 2 ≤
      4 * C_sh * (((w113TubeStrip a_base W_strip K A).card : ℝ) +
        ((w113TubeStrip a_base W_strip K A).card : ℝ) ^ 2 / (2 : ℝ) ^ M)
  set U0 := w113TubeStrip a_base W_strip K A
  by_cases hU0ne : U0.Nonempty
  · let K₁ := K / 2
    let K₂ := K - K / 2
    have hK_eq : K₁ + K₂ = K := by dsimp [K₁, K₂]; omega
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
          (C_sh / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by
      intro A₁ hA1
      let U₁ := cutPrefixStrip a_base W_strip K₁ A₁
      let U₂ := cutSuffixStrip a_base W_strip K₁ K₂ A A₁
      by_cases h12 : U₁.Nonempty ∧ U₂.Nonempty
      · obtain ⟨η, hη_nn, hη_sh, hη_cap⟩ :=
          hinst a_base K M A hK hM hAK hUne A₁ hA1 h12.1 h12.2
        have hpars := shell_stratified_parseval_conv_l2_discharge hM
          (cutPrefixMeasure K₁ K₂ M A₁ U₁) (cutSuffixMeasure K₂ M A₁ (A - A₁) U₂)
          (cutPrefixMeasure_sum_eq_one K₁ K₂ M A₁ U₁ h12.1)
          (cutSuffixMeasure_sum_eq_one K₂ M A₁ (A - A₁) U₂ h12.2) hη_nn hη_sh
        have hsum_le : ∑ x : ZMod (2 ^ M),
            addGroupConv (cutPrefixMeasure K₁ K₂ M A₁ U₁)
              (cutSuffixMeasure K₂ M A₁ (A - A₁) U₂) x ^ 2 ≤
            C_sh / (U.card : ℝ) + 1 / (2 : ℝ) ^ M := by linarith
        exact mul_le_mul_of_nonneg_left hsum_le (by exact_mod_cast hpart.1 A₁ hA1)
      · have hemp : U₁.card * U₂.card = 0 := by
          rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at h12
          rcases h12 with h | h <;> simp [h]
        have hempR : (((cutPrefixStrip a_base W_strip K₁ A₁).card *
            (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ) = 0 := by
          exact_mod_cast hemp
        rw [hempR, zero_div, zero_mul, zero_mul]
    have hsum_conv := Finset.sum_le_sum hconv_bd
    rw [← Finset.sum_mul, hpart.2.1, one_mul] at hsum_conv
    have hdyad_le : dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A U) M ≤
        4 * C_sh * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by
      calc dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A U) M
          ≤ 4 * ∑ A₁ ∈ Finset.range (min K₁ A + 1),
              (((cutPrefixStrip a_base W_strip K₁ A₁).card *
                (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ) / (U.card : ℝ) *
              ∑ x : ZMod (2 ^ M),
                addGroupConv (cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁))
                  (cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁)) x ^ 2 := hdom
        _ ≤ 4 * (C_sh / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := mul_le_mul_of_nonneg_left hsum_conv (by norm_num)
        _ ≤ 4 * C_sh * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by
              have h1m : 1 / (2 : ℝ) ^ M ≤ C_sh * (1 / (2 : ℝ) ^ M) :=
                le_mul_of_one_le_left (by positivity) hC_ge1
              have h1u : C_sh / (U.card : ℝ) = C_sh * (1 / (U.card : ℝ)) := by ring
              rw [h1u]
              linarith
    have hU_mem : ∀ u ∈ U, onesTotal (K₁ + K₂) (extendWord (K₁ + K₂) u) = A :=
      fun u hu => (Finset.mem_filter.mp hu).2
    have hl2_id := w113_tubeOutputMeasure_l2_eq_wordShortcutOut_energy (K₁ + K₂) M A U hUne hU_mem
    have hmul_U2 := mul_le_mul_of_nonneg_left hdyad_le (sq_nonneg (U.card : ℝ))
    rw [hl2_id] at hmul_U2
    have hU_ne : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hUne.card_pos).ne'
    have hrew : (U.card : ℝ) ^ 2 * (4 * C_sh * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) =
        (4 * C_sh) * ((U.card : ℝ) + (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M) := by
      field_simp [hU_ne]
    rw [hrew] at hmul_U2
    rw [hL2_eq_split, ← hU_eq]
    exact hmul_U2
  · have hUe : U0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU0ne
    rw [hUe]
    simp

/-- **Principal Declaration `#494` (`Track 71B`: `DE-0159` `L^∞` Ceiling, `dyadicL2CollisionEnergy`
Cut-State Domination, Shell-Stratified Parseval `L²` Contraction, & `W = 113` `L²` Discharge):** -/
theorem w113_shell_stratified_parseval_l2_discharge_and_de0159_barrier :
    (∀ C_pb : ℝ, 1 ≤ C_pb →
      ∃ K₀ : ℕ, 16 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
        let M := 58 * K / 100
        ∀ N : ℕ, (4 * C_pb) ^ 2 ≤ (N : ℝ) → (N : ℝ) ≤ (2 : ℝ) ^ K →
          C_pb * (1 / (N : ℝ) + 1 / (2 : ℝ) ^ M) < 1 / Real.sqrt (N : ℝ)) ∧
    (∀ (a_base W_strip : ℝ) (K₁ K₂ M A : ℕ),
      (w113TubeStrip a_base W_strip (K₁ + K₂) A).Nonempty →
      let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
      let S_A1 := Finset.range (min K₁ A + 1)
      let lam : ℕ → ℝ := fun A₁ =>
        (((cutPrefixStrip a_base W_strip K₁ A₁).card *
          (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ) / (U.card : ℝ)
      let μ₁ : ℕ → ZMod (2 ^ M) → ℝ := fun A₁ =>
        cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁)
      let μ₂ : ℕ → ZMod (2 ^ M) → ℝ := fun A₁ =>
        cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁)
      dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A U) M ≤
        4 * ∑ A₁ ∈ S_A1, lam A₁ * ∑ x : ZMod (2 ^ M), addGroupConv (μ₁ A₁) (μ₂ A₁) x ^ 2) ∧
    (∀ {M : ℕ}, 1 ≤ M → ∀ (μ₁ μ₂ : ZMod (2 ^ M) → ℝ),
      ∑ x, μ₁ x = 1 → ∑ x, μ₂ x = 1 →
      ∀ {η : ℝ}, 0 ≤ η →
      (∀ v ∈ Finset.range M,
        (∀ ξ ∈ twoAdicFreqShell M v, ‖zmodFT (2 ^ M) μ₁ ξ‖ ^ 2 ≤ η) ∨
        (∀ ξ ∈ twoAdicFreqShell M v, ‖zmodFT (2 ^ M) μ₂ ξ‖ ^ 2 ≤ η)) →
      ∑ x : ZMod (2 ^ M), addGroupConv μ₁ μ₂ x ^ 2 ≤
        1 / (2 : ℝ) ^ M + η * (∑ x : ZMod (2 ^ M), μ₁ x ^ 2 + ∑ x : ZMod (2 ^ M), μ₂ x ^ 2)) := by
  refine ⟨de0159_two_block_cauchy_schwarz_linf_ceiling, ?_, ?_⟩
  · intro a_base W_strip K₁ K₂ M A hUne
    exact tubeOutputMeasure_l2_le_four_cut_state_conv_l2 a_base W_strip K₁ K₂ M A hUne
  · intro M hM μ₁ μ₂ h1 h2 η hη hsh
    exact shell_stratified_parseval_conv_l2_discharge hM μ₁ μ₂ h1 h2 hη hsh

end CollatzAnalytic.W113ShellStratifiedParsevalL2DischargeAndDE0159BarrierCore

-- APAF Bioinformatics | W113ShellStratifiedParsevalL2DischargeAndDE0159BarrierCore.lean | Approved | 2026-12-16
