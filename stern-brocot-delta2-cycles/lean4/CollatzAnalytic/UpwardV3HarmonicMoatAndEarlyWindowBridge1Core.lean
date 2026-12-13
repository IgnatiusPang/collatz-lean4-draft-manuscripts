/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.QuarterSplitMeanderAndSublinearBridge1Core
import CollatzAnalytic.UpwardV3HarmonicMoatContractionCore

/-!
# Early-Window Harmonic Burn-In & Polylogarithmic Bridge 1 Closure (`Track 49A` Part 3)

Completes Track 49A on top of `UpwardV3HarmonicMoatContractionCore`:

1. **`harmonic_q0_burnin_logarithmic_slice_extinction`:**
   Chernoff `(91 / 100)^r₀` low-slope harmonic extinction plus total `q = 0` elimination above
   `r₀ = O(log L)`.
2. **`EarlyWindowHarmonicThreeAdicPinch`, `PolyLogPrefixThreeAdicPinch`, & `early_window_harmonic_v3_pinch_closes_bridge1`:**
   Reduces `PolyBandHarmonicSliceDecay δ` (`swap3Avg`, `cellTV`, `w1Dist`, and Post-Meander
   `K^(-3/2 - η)`) unconditionally to `EarlyWindowHarmonicThreeAdicPinch δ` and hence to
   polylogarithmic-prefix `3`-adic bounds `r ≤ (Nat.log 2 L + 1)^(A + 2)` where stubborn `q`
   heights obey `160 * |q| ≤ 3^(3 * (Nat.log 2 L + 1)^(A + 2) + 1) + 160`.
-/

namespace CollatzAnalytic.UpwardV3HarmonicMoatAndEarlyWindowBridge1Core

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.ValuationShellCore CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.ThreeBlockSwapFourierCore CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.Swap3MeanderTransferOperatorCore CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.PathConstrainedNonZeroQBase
open CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore
open CollatzAnalytic.LadderLockPathAndZ3DualityBase
open CollatzAnalytic.LadderLockSupermartingaleAndZ3DualityCore
open CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore
open CollatzAnalytic.DampedBallotSuffixAndQRepulsionBridge1Core
open CollatzAnalytic.DiffusiveGamblersRuinBridge1Core
open CollatzAnalytic.GeometricBlockUnconditionalBridge1Core
open CollatzAnalytic.QuarterSplitMeanderAndSublinearBridge1Core
open CollatzAnalytic.HarmonicMeanderSupermartingaleBridge1Core
open CollatzAnalytic.BallotConeBoxLockAndDeterministicV3ExhaustionBase
open CollatzAnalytic.UpwardV3HarmonicMoatContractionCore

/-! ## 1. Logarithmic `q = 0` Harmonic Burn-In Extinction (`O(log L)` Slices) -/

private noncomputable def uvh_kStepGen (L : ℕ) (ξ : ZMod (2 ^ L)) (g : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | _, 0, a => g a
  | r, k + 1, a =>
      ∑ a' ∈ Finset.range (3 * (r + 1) + 1),
        tiltedStepMat L ξ r a a' * uvh_kStepGen L ξ g (r + 1) k a'

private lemma uvh_dpBlock_sum_gen_eq (L : ℕ) (ξ : ZMod (2 ^ L)) (g : ℕ → ℝ) :
    ∀ k r : ℕ, ∑ a ∈ Finset.range (3 * (r + k) + 1), tiltedDPBlock L ξ (r + k) a * g a =
      ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a * uvh_kStepGen L ξ g r k a
  | 0, r => by simp [uvh_kStepGen]
  | k + 1, r => by
      have ih := uvh_dpBlock_sum_gen_eq L ξ g k (r + 1)
      rw [show r + (k + 1) = (r + 1) + k by omega, ih]
      have hexp : ∀ a' ∈ Finset.range (3 * (r + 1) + 1),
          tiltedDPBlock L ξ (r + 1) a' * uvh_kStepGen L ξ g (r + 1) k a' =
            ∑ a ∈ Finset.range (3 * r + 1),
              tiltedDPBlock L ξ r a * (tiltedStepMat L ξ r a a' * uvh_kStepGen L ξ g (r + 1) k a') :=
        fun a' _ => by
          change (∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a * tiltedStepMat L ξ r a a') *
              uvh_kStepGen L ξ g (r + 1) k a' = _
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum]; rfl

private lemma uvh_kStepGen_eq_tailPathSum (L : ℕ) (ξ : ZMod (2 ^ L)) (g : ℕ → ℝ) :
    ∀ k r a : ℕ, a ≤ 3 * r →
      uvh_kStepGen L ξ g r k a = tailPathSum L ξ k r a (fun ω => g (pathA a ω k))
  | 0, _, a, _ => by simp [uvh_kStepGen, tailPathSum, pathA]
  | k + 1, r, a, ha => by
      change ∑ a' ∈ Finset.range (3 * (r + 1) + 1),
          tiltedStepMat L ξ r a a' * uvh_kStepGen L ξ g (r + 1) k a' = _
      rw [tiltedStepMat_sum_fin4_eq_range ξ ha, tailPathSum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [uvh_kStepGen_eq_tailPathSum L ξ g k (r + 1) (a + b.1) (by have := b.2; omega)]
      exact congrArg (tiltedStepMat L ξ r a (a + b.1) * ·)
        (congrArg (tailPathSum L ξ k (r + 1) (a + b.1))
          (funext fun ω => congrArg g (by rw [pathA_succ_apply, Fin.cons_zero, Fin.tail_cons])))

/-- **Logarithmic `q = 0` Burn-In Harmonic Extinction (`Track 49A`):**
At any slice `r₀ ≤ L / 3`:
1. The entire low-slope harmonic band `2 * a < 3 * r₀` contributes at most
   `((3 * r₀ + 2 : ℕ) : ℝ) * (91 / 100 : ℝ) ^ r₀`.
2. Whenever `ξ ≠ 0`, `circDist L ξ < 2 ^ (L / 2)`, `2 * Nat.log 3 (circDist L ξ) + 2 ≤ 3 * r`,
   and `3 * r ≤ 2 * a` (`r < L / 6`), both `Nat.log 3 (circDist L ξ) < a` and `¬ isZeroQStubborn L ξ r a` hold. -/
theorem harmonic_q0_burnin_logarithmic_slice_extinction {L r₀ : ℕ} (_hrL : 3 * r₀ ≤ L)
    (ξ : ZMod (2 ^ L)) :
    (∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => 2 * a < 3 * r₀),
        tiltedDPBlock L ξ r₀ a * harmonicPot r₀ a ≤
      ((3 * r₀ + 2 : ℕ) : ℝ) * (91 / 100 : ℝ) ^ r₀) ∧
    (ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2) → ∀ r a : ℕ, r < L / 6 →
      2 * Nat.log 3 (circDist L ξ) + 2 ≤ 3 * r → 3 * r ≤ 2 * a →
      Nat.log 3 (circDist L ξ) < a ∧ (IsStubbornState L ξ r a → ¬ isZeroQStubborn L ξ r a)) := by
  refine ⟨?_, ?_⟩
  · let g : ℕ → ℝ := fun a => if 2 * a < 3 * r₀ then 1 else 0
    have hpot_le : ∀ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => 2 * a < 3 * r₀),
        tiltedDPBlock L ξ r₀ a * harmonicPot r₀ a ≤
          ((3 * r₀ + 2 : ℕ) : ℝ) * tiltedDPBlock L ξ r₀ a := fun a ha => by
      have ha_le : a ≤ 3 * r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      have hpot : harmonicPot r₀ a ≤ ((3 * r₀ + 2 : ℕ) : ℝ) := by
        unfold harmonicPot; push_cast
        have h0 : 0 ≤ 3 * cramerP0 * (r₀ : ℝ) := by nlinarith only [cramerP0_pos, Nat.cast_nonneg (α := ℝ) r₀]
        have ha_R : (a : ℝ) ≤ 3 * (r₀ : ℝ) := by exact_mod_cast ha_le
        linarith only [h0, ha_R]
      calc tiltedDPBlock L ξ r₀ a * harmonicPot r₀ a
          ≤ tiltedDPBlock L ξ r₀ a * ((3 * r₀ + 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hpot (tiltedDPBlock_nonneg L ξ r₀ a)
        _ = ((3 * r₀ + 2 : ℕ) : ℝ) * tiltedDPBlock L ξ r₀ a := mul_comm _ _
    have h_dp_eq : ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => 2 * a < 3 * r₀),
          tiltedDPBlock L ξ r₀ a =
        tailPathSum L ξ r₀ 0 0 (fun ω => if 2 * pathA 0 ω r₀ < 3 * r₀ then (1 : ℝ) else 0) := by
      have hf : ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => 2 * a < 3 * r₀),
            tiltedDPBlock L ξ r₀ a =
          ∑ a ∈ Finset.range (3 * (0 + r₀) + 1), tiltedDPBlock L ξ (0 + r₀) a * g a := by
        rw [Nat.zero_add, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => by dsimp [g]; split_ifs <;> ring
      rw [hf, uvh_dpBlock_sum_gen_eq L ξ g r₀ 0, Finset.range_one, Finset.sum_singleton]
      have hdp0 : tiltedDPBlock L ξ 0 0 = 1 := rfl
      rw [hdp0, one_mul, uvh_kStepGen_eq_tailPathSum L ξ g r₀ 0 0 le_rfl]
    calc ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => 2 * a < 3 * r₀),
            tiltedDPBlock L ξ r₀ a * harmonicPot r₀ a
        ≤ ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => 2 * a < 3 * r₀),
            ((3 * r₀ + 2 : ℕ) : ℝ) * tiltedDPBlock L ξ r₀ a :=
          Finset.sum_le_sum hpot_le
      _ = ((3 * r₀ + 2 : ℕ) : ℝ) *
            ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => 2 * a < 3 * r₀),
              tiltedDPBlock L ξ r₀ a := (Finset.mul_sum _ _ _).symm
      _ ≤ ((3 * r₀ + 2 : ℕ) : ℝ) * (91 / 100 : ℝ) ^ r₀ := by
          rw [h_dp_eq]
          exact mul_le_mul_of_nonneg_left (cramer_left_tail_chernoff_91_100 L r₀ ξ) (Nat.cast_nonneg _)
  · intro hξ hdist r a hr6 hlog_r h2a
    have hlog_lt : Nat.log 3 (circDist L ξ) < a := by omega
    refine ⟨hlog_lt, fun hst => ?_⟩
    have hrL1 : 3 * r ≤ L := by omega
    have hs_ne : srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 :=
      srem_proj3Residue_ne_zero_of_circDist_lt hrL1 ξ hξ
        (lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) (by omega : L / 2 ≤ L - 3 * r)))
    exact dgr_q0_elim_of_log_lt hrL1 ξ hs_ne hst hlog_lt

/-! ## 2. Early-Window & Polylogarithmic-Prefix `3`-Adic Pinches Close Bridge 1 -/

/-- Logarithmic burn-in slice schedule `r₀(δ, L) = O(log L)` covering both `(91/100)^r₀`
Chernoff decay and `q = 0` extinction across all `circDist L ξ < L^(4 δ)` (`δ ≤ 1 / 2`). -/
noncomputable def earlyBurnInSlices (δ : ℝ) (L : ℕ) : ℕ :=
  Nat.ceil (20 * (5 * δ + 1) * Real.log (L : ℝ)) + 4 * Nat.log 3 L + 10

/-- Logarithmic contraction-block count `K_blk(δ, L) = ceil(30375000 * 5 * δ * log L)`. -/
noncomputable def earlyHarmonicBlocks (δ : ℝ) (L : ℕ) : ℕ :=
  Nat.ceil (30375000 * (5 * δ) * Real.log (L : ℝ))

/-- Early-window `3`-adic valuation pinch restricted strictly to `[r₀(δ, L), r₀ + K_blk * (W + 4))`
inside the early prefix `≤ L / 12` (`q = 0` already eliminated by `3 * r₀ ≤ 2 * a`). -/
def EarlyWindowHarmonicThreeAdicPinch (δ : ℝ) : Prop :=
  ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∃ W : ℕ, earlyBurnInSlices δ L + earlyHarmonicBlocks δ L * (W + 4) ≤ L / 12 ∧
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → (circDist L ξ : ℝ) < (L : ℝ) ^ (4 * δ) →
        ∀ r a : ℕ, earlyBurnInSlices δ L ≤ r →
          r < earlyBurnInSlices δ L + earlyHarmonicBlocks δ L * (W + 4) →
          3 * earlyBurnInSlices δ L ≤ 2 * a → a ≤ 3 * r → IsStubbornState L ξ r a →
          padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs ≤ W

/-- Polylogarithmic-prefix `3`-adic pinch over `r ≤ (Nat.log 2 L + 1)^(A + 2)` where stubborn
`q` values are bounded sub-exponentially (`160 * |q| ≤ 3^(3 * r + 1) + 160`). -/
def PolyLogPrefixThreeAdicPinch (δ : ℝ) (A : ℕ) : Prop :=
  ∃ C_W : ℕ, 1 ≤ C_W ∧ ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → (circDist L ξ : ℝ) < (L : ℝ) ^ (4 * δ) →
      ∀ r a : ℕ, earlyBurnInSlices δ L ≤ r → r ≤ (Nat.log 2 L + 1) ^ (A + 2) →
        3 * earlyBurnInSlices δ L ≤ 2 * a → a ≤ 3 * r → IsStubbornState L ξ r a →
        padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs ≤
          C_W * (Nat.log 2 L + 1) ^ A

/-- Along the polylogarithmic prefix `r ≤ (Nat.log 2 L + 1)^(A + 2)` (`r < L / 6`,
`circDist L ξ < 2^(L/2)`), every stubborn state has non-zero `q` satisfying
`160 * |q| ≤ 3^(3 * (Nat.log 2 L + 1)^(A + 2) + 1) + 160`. -/
theorem polylog_prefix_stubborn_q_log_height {L A r a : ℕ} (hr6 : r < L / 6)
    (hr_poly : r ≤ (Nat.log 2 L + 1) ^ (A + 2)) (ha : a ≤ 3 * r)
    (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hlog_lt : Nat.log 3 (circDist L ξ) < a)
    (hst : IsStubbornState L ξ r a) :
    ∃ q : ℤ, q ≠ 0 ∧
      (3 : ℤ) ^ (a + 1 + padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs) *
          threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a)) =
        (2 : ℤ) ^ (L - 3 * r) * q + srem L ξ ∧
      160 * |q| ≤ (3 : ℤ) ^ (3 * (Nat.log 2 L + 1) ^ (A + 2) + 1) + 160 := by
  have h3r : 3 * r ≤ L := by omega
  have hs_ne : srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 :=
    srem_proj3Residue_ne_zero_of_circDist_lt h3r ξ hξ
      (lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) (by omega : L / 2 ≤ L - 3 * r)))
  have hnz := dgr_q0_elim_of_log_lt h3r ξ hs_ne hst hlog_lt
  obtain ⟨q, ⟨hq_eq, _, hq_nz⟩, _⟩ := stubborn_q_duality_and_q0_burnin_cap h3r ξ hs_ne hst.2.1
  have hq0 : q ≠ 0 := fun hqz => by
    apply hnz
    refine ⟨hst, ?_⟩
    have htf := (threeFreePart_spec hs_ne).1
    have h1 : (3 : ℤ) ^ (a + 1 + padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs) *
        threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a)) = srem L ξ := by
      rw [hq_eq, hqz, mul_zero, zero_add]
    calc (3 : ℤ) ^ (a + 1) * srem (L - 3 * r) (proj3Residue L ξ r a)
        = (3 : ℤ) ^ (a + 1) * ((3 : ℤ) ^ padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs *
            threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a))) := by rw [htf]
      _ = srem L ξ := by rw [← h1, pow_add]; ring
  have hcd_lt : |srem L ξ| < (2 : ℤ) ^ (L - 3 * r) := by
    have hcd : |srem L ξ| = (circDist L ξ : ℤ) := by rw [Int.abs_eq_natAbs, acorr_srem_natAbs_eq_circDist]
    rw [hcd]
    exact_mod_cast lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) (by omega : L / 2 ≤ L - 3 * r))
  have hq_bd := (hq_nz hq0).2 hcd_lt
  have h3_mono : (3 : ℤ) ^ (a + 1) ≤ (3 : ℤ) ^ (3 * (Nat.log 2 L + 1) ^ (A + 2) + 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : a + 1 ≤ 3 * (Nat.log 2 L + 1) ^ (A + 2) + 1)
  exact ⟨q, hq0, hq_eq, by linarith only [hq_bd, h3_mono]⟩

private lemma uvh_log_pow_eventually_le_div12 (E : ℕ) :
    ∃ L₁ : ℕ, 64 ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L → 12 * (Nat.log 2 L + 1) ^ E ≤ L := by
  by_cases hE0 : E = 0
  · subst hE0; exact ⟨64, le_rfl, fun L hL => by simpa using (by omega : 12 ≤ L)⟩
  · have hE1 : 1 ≤ E := Nat.one_le_iff_ne_zero.mpr hE0
    have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE1
    have hε_pos : (0 : ℝ) < 1 / (2 * (E : ℝ)) := by positivity
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let C : ℝ := 12 * (4 * (E : ℝ) / Real.log 2) ^ E
    have hC_pos : 0 < C := by dsimp [C]; positivity
    let L₁ : ℕ := max 64 (Nat.ceil (C ^ 2) + 1)
    refine ⟨L₁, le_max_left _ _, fun L hL => ?_⟩
    have hL64 : 64 ≤ L := le_trans (le_max_left _ _) hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have h2_le_L : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 ≤ L)
    have hm_le : ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ 2 * Real.log (L : ℝ) / Real.log 2 := by
      have hpow_le : (2 : ℝ) ^ Nat.log 2 L ≤ (L : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : L ≠ 0)
      have hlog_pow := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow] at hlog_pow
      have h1_le : (1 : ℝ) ≤ Real.log (L : ℝ) / Real.log 2 :=
        (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) h2_le_L)
      have hnl : (Nat.log 2 L : ℝ) ≤ Real.log (L : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr hlog_pow
      have h2eq : 2 * Real.log (L : ℝ) / Real.log 2 = 2 * (Real.log (L : ℝ) / Real.log 2) := by ring
      push_cast; linarith only [h1_le, hnl, h2eq]
    have hlog_rpow := Real.log_le_rpow_div hL_pos.le hε_pos
    have hlog_le_e : Real.log (L : ℝ) ≤ 2 * (E : ℝ) * (L : ℝ) ^ (1 / (2 * (E : ℝ))) := by
      calc Real.log (L : ℝ) ≤ (L : ℝ) ^ (1 / (2 * (E : ℝ))) / (1 / (2 * (E : ℝ))) := hlog_rpow
        _ = 2 * (E : ℝ) * (L : ℝ) ^ (1 / (2 * (E : ℝ))) := by field_simp [hE_pos.ne']
    have hm_rpow : ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤
        (4 * (E : ℝ) / Real.log 2) * (L : ℝ) ^ (1 / (2 * (E : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_le_e (by positivity : 0 ≤ 2 / Real.log 2)
      calc ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ 2 * Real.log (L : ℝ) / Real.log 2 := hm_le
        _ = (2 / Real.log 2) * Real.log (L : ℝ) := by ring
        _ ≤ (2 / Real.log 2) * (2 * (E : ℝ) * (L : ℝ) ^ (1 / (2 * (E : ℝ)))) := h1
        _ = (4 * (E : ℝ) / Real.log 2) * (L : ℝ) ^ (1 / (2 * (E : ℝ))) := by ring
    have hpowE : ((Nat.log 2 L + 1 : ℕ) : ℝ) ^ E ≤
        (4 * (E : ℝ) / Real.log 2) ^ E * (L : ℝ) ^ ((E : ℝ) * (1 / (2 * (E : ℝ)))) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_rpow E
      rw [mul_pow, ← Real.rpow_natCast ((L : ℝ) ^ (1 / (2 * (E : ℝ)))) E,
        ← Real.rpow_mul hL_pos.le, mul_comm (1 / (2 * (E : ℝ))) (E : ℝ)] at h1
      exact h1
    have hexp_half : (E : ℝ) * (1 / (2 * (E : ℝ))) = (1 / 2 : ℝ) := by field_simp [hE_pos.ne']
    rw [hexp_half, ← Real.sqrt_eq_rpow] at hpowE
    have hC_le_sqrt : C ≤ Real.sqrt (L : ℝ) := by
      have hC2_le : C ^ 2 ≤ (L : ℝ) := by
        have hc := Nat.le_ceil (C ^ 2)
        have hL_ge : Nat.ceil (C ^ 2) + 1 ≤ L := le_trans (le_max_right _ _) hL
        have hL_geR : (Nat.ceil (C ^ 2) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hL_ge
        linarith only [hc, hL_geR]
      exact (Real.le_sqrt hC_pos.le hL_pos.le).mpr hC2_le
    have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
    have h12_R : (12 : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ) ^ E ≤ (L : ℝ) := calc
      (12 : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ) ^ E
          ≤ C * Real.sqrt (L : ℝ) := by dsimp [C]; linarith [mul_le_mul_of_nonneg_left hpowE (by norm_num : (0 : ℝ) ≤ 12)]
      _ ≤ Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) := mul_le_mul_of_nonneg_right hC_le_sqrt hsqrt_pos.le
      _ = (L : ℝ) := Real.mul_self_sqrt hL_pos.le
    exact_mod_cast h12_R

/-- **Polylogarithmic Prefix Pinch Implies Early-Window Pinch (`Track 49A`):**
Every `PolyLogPrefixThreeAdicPinch δ A` bound on `r ≤ (Nat.log 2 L + 1)^(A + 2)` yields
`EarlyWindowHarmonicThreeAdicPinch δ`. -/
theorem polylog_prefix_pinch_implies_early_window_pinch {δ : ℝ} (hδ : 0 < δ) {A : ℕ}
    (hpoly : PolyLogPrefixThreeAdicPinch δ A) : EarlyWindowHarmonicThreeAdicPinch δ := by
  rcases hpoly with ⟨C_W, _, L₀, hL₀, hbd⟩
  obtain ⟨L₁, h64_1, hdiv12⟩ := uvh_log_pow_eventually_le_div12 (A + 2)
  let cB : ℕ := Nat.ceil (20 * (5 * δ + 1)) + 15
  let cK : ℕ := Nat.ceil (30375000 * (5 * δ))
  let cTot : ℕ := cB + cK * (C_W + 4)
  let L₂ : ℕ := max (max L₀ L₁) (2 ^ cTot)
  refine ⟨L₂, le_trans h64_1 (le_trans (le_max_right L₀ L₁) (le_max_left _ _)), fun L hL => ?_⟩
  have hL_L0 : L₀ ≤ L := le_trans (le_max_left L₀ L₁) (le_trans (le_max_left _ _) hL)
  have hL_L1 : L₁ ≤ L := le_trans (le_max_right L₀ L₁) (le_trans (le_max_left _ _) hL)
  have hL_cTot : 2 ^ cTot ≤ L := le_trans (le_max_right _ _) hL
  have hL_ne : L ≠ 0 := by have := le_trans hL₀ hL_L0; omega
  let m : ℕ := Nat.log 2 L + 1
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hm_cTot : cTot ≤ m := by
    have hlog := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hL_ne).mpr hL_cTot
    dsimp [m]; omega
  have hlogL_lt_m : Real.log (L : ℝ) ≤ (m : ℝ) := by
    have hlt2 : (L : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide) L
    have hlog_pos : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL_ne
    have hln := Real.log_lt_log hlog_pos hlt2
    rw [Real.log_pow] at hln
    have hlog2_lt1 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
    nlinarith only [hln, hlog2_lt1, show (0 : ℝ) ≤ (m : ℝ) by positivity]
  have hlog3_le_m : Nat.log 3 L ≤ m := by
    have h3_le : 3 ^ Nat.log 3 L ≤ L := Nat.pow_log_le_self 3 hL_ne
    have h2_le : 2 ^ Nat.log 3 L ≤ L := le_trans (Nat.pow_le_pow_left (by decide) _) h3_le
    have := (Nat.le_log_iff_pow_le (by decide) hL_ne).mpr h2_le
    dsimp [m]; omega
  have h5d : 0 ≤ 5 * δ := mul_nonneg (by norm_num) hδ.le
  have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hburn_le : earlyBurnInSlices δ L ≤ cB * m := by
    unfold earlyBurnInSlices
    have hceil1 : Nat.ceil (20 * (5 * δ + 1) * Real.log (L : ℝ)) ≤ Nat.ceil (20 * (5 * δ + 1)) * m := by
      apply Nat.ceil_le.mpr; push_cast
      have hc := Nat.le_ceil (20 * (5 * δ + 1))
      nlinarith only [hc, hlogL_lt_m, hlog_nn, show (0 : ℝ) ≤ 20 * (5 * δ + 1) by linarith only [h5d]]
    dsimp [cB]; nlinarith only [hceil1, hlog3_le_m, hm1]
  have hblk_le : earlyHarmonicBlocks δ L ≤ cK * m := by
    unfold earlyHarmonicBlocks
    apply Nat.ceil_le.mpr; push_cast
    have hc := Nat.le_ceil (30375000 * (5 * δ))
    nlinarith only [hc, hlogL_lt_m, hlog_nn, show (0 : ℝ) ≤ 30375000 * (5 * δ) by linarith only [h5d]]
  let W := C_W * m ^ A
  have hm1_le : m ≤ m ^ (A + 1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hm1 (by omega : 1 ≤ A + 1)
  have hW4_le : W + 4 ≤ (C_W + 4) * m ^ A := by
    have h1m : 1 ≤ m ^ A := Nat.one_le_pow A m hm1
    dsimp [W]; nlinarith only [h1m]
  have htot_m : earlyBurnInSlices δ L + earlyHarmonicBlocks δ L * (W + 4) ≤ m ^ (A + 2) := calc
    earlyBurnInSlices δ L + earlyHarmonicBlocks δ L * (W + 4)
        ≤ cB * m + (cK * m) * ((C_W + 4) * m ^ A) :=
          Nat.add_le_add hburn_le (Nat.mul_le_mul hblk_le hW4_le)
    _ = cB * m + (cK * (C_W + 4)) * (m * m ^ A) := by ring
    _ = cB * m + (cK * (C_W + 4)) * m ^ (A + 1) := by rw [pow_succ']
    _ ≤ cB * m ^ (A + 1) + (cK * (C_W + 4)) * m ^ (A + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left cB hm1_le) _
    _ = cTot * m ^ (A + 1) := by dsimp [cTot]; ring
    _ ≤ m * m ^ (A + 1) := Nat.mul_le_mul_right _ hm_cTot
    _ = m ^ (A + 2) := (pow_succ' m (A + 1)).symm
  have hdiv : earlyBurnInSlices δ L + earlyHarmonicBlocks δ L * (W + 4) ≤ L / 12 := by
    have h12 := hdiv12 L hL_L1
    change 12 * m ^ (A + 2) ≤ L at h12
    omega
  exact ⟨W, hdiv, fun ξ hξ hdist r a hr_lo hr_hi h2a ha hst =>
    hbd L hL_L0 ξ hξ hdist r a hr_lo (le_trans hr_hi.le htot_m) h2a ha hst⟩

/-- **Early-Window `3`-Adic Pinch Closes Harmonic Bridge 1 (`Track 49A`):**
For every `0 < δ ≤ 1 / 2`, `EarlyWindowHarmonicThreeAdicPinch δ` unconditionally implies
`PolyBandHarmonicSliceDecay δ` (`C = 3`), closing `swap3Avg = O(L^(-5δ))`,
`cellTV = O(L^(-δ))`, `w1Dist = O(L^(-δ))`, and Post-Meander `K^(-3/2 - η)` shell sparsity. -/
theorem early_window_harmonic_v3_pinch_closes_bridge1 {δ : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hpinch : EarlyWindowHarmonicThreeAdicPinch δ) :
    PolyBandHarmonicSliceDecay δ ∧
    ((∃ C_avg : ℝ, 0 < C_avg ∧ ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → (circDist L ξ : ℝ) < (L : ℝ) ^ (4 * δ) →
        swap3Avg L ξ ≤ C_avg * (L : ℝ) ^ (-(5 * δ))) ∧
     (∃ C_tv : ℝ, 0 < C_tv ∧ ∀ L : ℕ, 2 ≤ L →
      cellTV (a_poly_eps δ L) L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-δ) ∧
      w1Dist L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-δ)) ∧
     (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      let M : ℕ := Nat.floor ((δ / 4) * Real.logb 2 (K : ℝ))
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotLiftIndH 1 1 (K + M) x ≤
        (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
          (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)))) := by
  have hdec : PolyBandHarmonicSliceDecay δ := by
    rcases hpinch with ⟨L₀, h64, hL_pinch⟩
    refine ⟨3, by norm_num, L₀, h64, fun L hL ξ hξ hdist => ?_⟩
    rcases hL_pinch L hL with ⟨W, hR_star_le, hξ_pinch⟩
    have hv3 := hξ_pinch ξ hξ hdist
    let r₀ := earlyBurnInSlices δ L
    let K_blk := earlyHarmonicBlocks δ L
    let R_star := r₀ + K_blk * (W + 4)
    refine ⟨R_star, hR_star_le, ?_⟩
    have hL64 : 64 ≤ L := le_trans h64 hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hr0_pos : 0 < r₀ := by dsimp [r₀, earlyBurnInSlices]; omega
    have hR_lt_half : 3 * R_star < L := by dsimp [R_star, r₀, K_blk]; omega
    have hsplit : harmonicSliceMass L ξ R_star =
        ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => 2 * a < 3 * r₀),
          tiltedDPBlock L ξ r₀ a * tiltedKStepHarmonicSum L ξ r₀ (K_blk * (W + 4)) a +
        ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => ¬ (2 * a < 3 * r₀)),
          tiltedDPBlock L ξ r₀ a * tiltedKStepHarmonicSum L ξ r₀ (K_blk * (W + 4)) a := by
      rw [harmonicSliceMass_add_kstep L ξ (K_blk * (W + 4)) r₀]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.range (3 * r₀ + 1))
        (fun a => 2 * a < 3 * r₀)
        (fun a => tiltedDPBlock L ξ r₀ a * tiltedKStepHarmonicSum L ξ r₀ (K_blk * (W + 4)) a)).symm
    have h_low_sum : ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => 2 * a < 3 * r₀),
          tiltedDPBlock L ξ r₀ a * tiltedKStepHarmonicSum L ξ r₀ (K_blk * (W + 4)) a ≤
        ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => 2 * a < 3 * r₀),
          tiltedDPBlock L ξ r₀ a * harmonicPot r₀ a := by
      refine Finset.sum_le_sum fun a ha => ?_
      have ha_le : a ≤ 3 * r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      by_cases hz : tiltedDPBlock L ξ r₀ a = 0
      · simp [hz]
      · have hval : (r₀ = 0 ∧ a = 0) ∨ 2 ^ (3 * r₀) < 3 ^ a := by
          right; by_contra hnot
          exact hz (tiltedDPBlock_support_ballot hr0_pos ξ hnot)
        exact mul_le_mul_of_nonneg_left
          (tiltedKStepHarmonicSum_le_harmonicPot L ξ (K_blk * (W + 4)) r₀ a ha_le hval)
          (tiltedDPBlock_nonneg L ξ r₀ a)
    have h91_decay : (91 / 100 : ℝ) ^ r₀ ≤ (L : ℝ) ^ (-(5 * δ + 1)) := by
      have hlog91 : Real.log (91 / 100 : ℝ) ≤ -(1 / 20 : ℝ) :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have hr0_ge : 20 * (5 * δ + 1) * Real.log (L : ℝ) ≤ (r₀ : ℝ) := by
        dsimp [r₀, earlyBurnInSlices]; push_cast
        linarith [Nat.le_ceil (20 * (5 * δ + 1) * Real.log (L : ℝ)),
          show (0 : ℝ) ≤ (4 * Nat.log 3 L + 10 : ℕ) by positivity]
      have hmul : (r₀ : ℝ) * Real.log (91 / 100 : ℝ) ≤ -(5 * δ + 1) * Real.log (L : ℝ) := calc
        (r₀ : ℝ) * Real.log (91 / 100 : ℝ) ≤ (r₀ : ℝ) * (-(1 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog91 (Nat.cast_nonneg _)
        _ ≤ (20 * (5 * δ + 1) * Real.log (L : ℝ)) * (-(1 / 20 : ℝ)) := by nlinarith only [hr0_ge]
        _ = -(5 * δ + 1) * Real.log (L : ℝ) := by ring
      rw [← Real.rpow_natCast (91 / 100 : ℝ) r₀, Real.rpow_def_of_pos (by norm_num),
        Real.rpow_def_of_pos hL_pos]
      exact Real.exp_le_exp.mpr (by linarith only [hmul])
    have hlow_bd : ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => 2 * a < 3 * r₀),
          tiltedDPBlock L ξ r₀ a * tiltedKStepHarmonicSum L ξ r₀ (K_blk * (W + 4)) a ≤
        (L : ℝ) ^ (-(5 * δ)) := by
      have hr0_12 : r₀ ≤ L / 12 := by dsimp [r₀]; omega
      have h3r0_L : ((3 * r₀ + 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 3 * r₀ + 2 ≤ L)
      have hburn := (harmonic_q0_burnin_logarithmic_slice_extinction (by omega : 3 * r₀ ≤ L) ξ).1
      calc _ ≤ ((3 * r₀ + 2 : ℕ) : ℝ) * (91 / 100 : ℝ) ^ r₀ := h_low_sum.trans hburn
        _ ≤ (L : ℝ) * (L : ℝ) ^ (-(5 * δ + 1)) :=
            mul_le_mul h3r0_L h91_decay (by positivity) hL_pos.le
        _ = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(5 * δ + 1)) := by rw [Real.rpow_one]
        _ = (L : ℝ) ^ (-(5 * δ)) := by rw [← Real.rpow_add hL_pos]; congr 1; ring
    have hhigh_sum : ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => ¬ (2 * a < 3 * r₀)),
          tiltedDPBlock L ξ r₀ a * tiltedKStepHarmonicSum L ξ r₀ (K_blk * (W + 4)) a ≤
        (1 - 1 / 30375000 : ℝ) ^ K_blk * harmonicSliceMass L ξ r₀ := by
      have hpinch_r0 : ∀ r a : ℕ, r₀ ≤ r → r + (W + 4) ≤ R_star → 3 * (r + W + 4) < L →
          3 * r₀ ≤ 2 * a → a ≤ 3 * r → IsStubbornState L ξ r a →
          srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 ∧
            padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs ≤ W :=
        fun r a hr hrR _ h2a ha hst => by
          have h4d : 4 * δ ≤ 2 := by linarith only [hδ_half]
          have hL_ge2 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
          have hL_pow2 : (circDist L ξ : ℝ) < (L : ℝ) ^ (2 : ℕ) := by
            calc (circDist L ξ : ℝ) < (L : ℝ) ^ (4 * δ) := hdist
              _ ≤ (L : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge2 h4d
              _ = (L : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
          have hcd_sq : circDist L ξ < L ^ 2 := by exact_mod_cast hL_pow2
          have hpow_half : ∀ m : ℕ, 10 ≤ m → (2 * m + 1) ^ 2 < 2 ^ m := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => decide
            | succ k hk ih =>
                have hstep2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
                have h2 : (2 * (k + 1) + 1) ^ 2 ≤ 2 * (2 * k + 1) ^ 2 := by nlinarith only [hk]
                omega
          have hL_sq_lt : L ^ 2 < 2 ^ (L / 2) := by
            have hm10 : 10 ≤ L / 2 := by omega
            have h1 : L ^ 2 ≤ (2 * (L / 2) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            exact lt_of_le_of_lt h1 (hpow_half (L / 2) hm10)
          have hcd_lt : circDist L ξ < 2 ^ (L - 3 * r) := by
            have hle : L / 2 ≤ L - 3 * r := by dsimp [R_star, r₀, K_blk] at hrR; omega
            exact lt_of_lt_of_le (lt_trans hcd_sq hL_sq_lt) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
          exact ⟨srem_proj3Residue_ne_zero_of_circDist_lt (by omega) ξ hξ hcd_lt,
            hv3 r a hr (by dsimp [R_star, r₀, K_blk] at hrR; omega : r < earlyBurnInSlices δ L + earlyHarmonicBlocks δ L * (W + 4)) h2a ha hst⟩
      have hpt : ∀ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => ¬ (2 * a < 3 * r₀)),
          tiltedDPBlock L ξ r₀ a * tiltedKStepHarmonicSum L ξ r₀ (K_blk * (W + 4)) a ≤
            (1 - 1 / 30375000 : ℝ) ^ K_blk * (tiltedDPBlock L ξ r₀ a * harmonicPot r₀ a) := fun a ha => by
        have ha_mem := Finset.mem_filter.mp ha
        have ha_le : a ≤ 3 * r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_mem.1)
        have h2a : 3 * r₀ ≤ 2 * a := by omega
        by_cases hz : tiltedDPBlock L ξ r₀ a = 0
        · simp [hz]
        · have hval : (r₀ = 0 ∧ a = 0) ∨ 2 ^ (3 * r₀) < 3 ^ a := by
            right; by_contra hnot
            exact hz (tiltedDPBlock_support_ballot hr0_pos ξ hnot)
          have hpow_le := tiltedKStepHarmonicSum_block_pow_le (R_hi := R_star) ξ hpinch_r0
            K_blk r₀ a le_rfl le_rfl hR_lt_half h2a ha_le hval
          calc tiltedDPBlock L ξ r₀ a * tiltedKStepHarmonicSum L ξ r₀ (K_blk * (W + 4)) a
              ≤ tiltedDPBlock L ξ r₀ a * ((1 - 1 / 30375000 : ℝ) ^ K_blk * harmonicPot r₀ a) :=
                mul_le_mul_of_nonneg_left hpow_le (tiltedDPBlock_nonneg L ξ r₀ a)
            _ = (1 - 1 / 30375000 : ℝ) ^ K_blk * (tiltedDPBlock L ξ r₀ a * harmonicPot r₀ a) := by ring
      have hfilt_le : ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => ¬ (2 * a < 3 * r₀)),
            tiltedDPBlock L ξ r₀ a * harmonicPot r₀ a ≤ harmonicSliceMass L ξ r₀ := by
        unfold harmonicSliceMass
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ => by
          by_cases hz : tiltedDPBlock L ξ r₀ a = 0
          · simp [hz]
          · exact mul_nonneg (tiltedDPBlock_nonneg L ξ r₀ a)
              (harmonicPot_valid_bounds (w := 0) (Or.inr (by
                by_contra hnot; exact hz (tiltedDPBlock_support_ballot hr0_pos ξ hnot)))).2.2.le
      calc _ ≤ ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => ¬ (2 * a < 3 * r₀)),
              (1 - 1 / 30375000 : ℝ) ^ K_blk * (tiltedDPBlock L ξ r₀ a * harmonicPot r₀ a) :=
            Finset.sum_le_sum hpt
        _ = (1 - 1 / 30375000 : ℝ) ^ K_blk *
              ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => ¬ (2 * a < 3 * r₀)),
                tiltedDPBlock L ξ r₀ a * harmonicPot r₀ a := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 - 1 / 30375000 : ℝ) ^ K_blk * harmonicSliceMass L ξ r₀ :=
            mul_le_mul_of_nonneg_left hfilt_le (by positivity)
    have hK_decay : (1 - 1 / 30375000 : ℝ) ^ K_blk ≤ (L : ℝ) ^ (-(5 * δ)) := by
      have hlogq : Real.log (1 - 1 / 30375000 : ℝ) ≤ -(1 / 30375000 : ℝ) :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have hK_ge : 30375000 * (5 * δ) * Real.log (L : ℝ) ≤ (K_blk : ℝ) :=
        Nat.le_ceil _
      have hmul : (K_blk : ℝ) * Real.log (1 - 1 / 30375000 : ℝ) ≤ -(5 * δ) * Real.log (L : ℝ) := calc
        (K_blk : ℝ) * Real.log (1 - 1 / 30375000 : ℝ) ≤ (K_blk : ℝ) * (-(1 / 30375000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogq (Nat.cast_nonneg _)
        _ ≤ (30375000 * (5 * δ) * Real.log (L : ℝ)) * (-(1 / 30375000 : ℝ)) := by nlinarith only [hK_ge]
        _ = -(5 * δ) * Real.log (L : ℝ) := by ring
      rw [← Real.rpow_natCast (1 - 1 / 30375000 : ℝ) K_blk, Real.rpow_def_of_pos (by norm_num),
        Real.rpow_def_of_pos hL_pos]
      exact Real.exp_le_exp.mpr (by linarith only [hmul])
    have hhigh_bd : ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => ¬ (2 * a < 3 * r₀)),
          tiltedDPBlock L ξ r₀ a * tiltedKStepHarmonicSum L ξ r₀ (K_blk * (W + 4)) a ≤
        2 * (L : ℝ) ^ (-(5 * δ)) := by
      calc _ ≤ (1 - 1 / 30375000 : ℝ) ^ K_blk * harmonicSliceMass L ξ r₀ := hhigh_sum
        _ ≤ (L : ℝ) ^ (-(5 * δ)) * 2 :=
            mul_le_mul hK_decay (harmonicSliceMass_le_two L ξ r₀)
              (harmonicSliceMass_nonneg L ξ r₀) (by positivity)
        _ = 2 * (L : ℝ) ^ (-(5 * δ)) := mul_comm _ _
    have hrpow_div : (L : ℝ) ^ (-(5 * δ)) = 1 / (L : ℝ) ^ (5 * δ) := by
      rw [Real.rpow_neg hL_pos.le, one_div]
    rw [hsplit]
    calc _ ≤ (L : ℝ) ^ (-(5 * δ)) + 2 * (L : ℝ) ^ (-(5 * δ)) := add_le_add hlow_bd hhigh_bd
      _ = 3 / (L : ℝ) ^ (5 * δ) := by rw [hrpow_div]; ring
  exact ⟨hdec, poly_band_harmonic_slice_decay_closes_bridge1 hδ_pos hδ_half hdec⟩

end CollatzAnalytic.UpwardV3HarmonicMoatAndEarlyWindowBridge1Core

-- APAF Bioinformatics | UpwardV3HarmonicMoatAndEarlyWindowBridge1Core.lean | Approved | 2026-12-13
