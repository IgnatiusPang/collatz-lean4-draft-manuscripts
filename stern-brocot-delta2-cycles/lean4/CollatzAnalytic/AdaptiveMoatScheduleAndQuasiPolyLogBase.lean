/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.UnconditionalThreeAdicTwoLogLinearHeightCore
import CollatzAnalytic.UpwardV3HarmonicMoatAndEarlyWindowBridge1Core

/-!
# Adaptive Moat Schedule & Quasi-Polylogarithmic Scale Base (`Campaign 50`, Track 50A)

Breaks the adaptive-width upward `3`-adic harmonic moat infrastructure out cleanly under `< 550`
lines (`DE-0115` schedule + `aQuasi` asymptotic rate + `unconditional_adaptive_moat_kstep_contraction`),
feeding `UnconditionalQuasiPolyLogBridge1ClosureCore`.
-/

namespace CollatzAnalytic.AdaptiveMoatScheduleAndQuasiPolyLogBase

open scoped BigOperators Classical
open Real Filter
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
open CollatzAnalytic.UpwardV3HarmonicMoatAndEarlyWindowBridge1Core
open CollatzAnalytic.UnconditionalThreeAdicTwoLogLinearHeightCore

/-! ## 1. `DE-0115` Adaptive-Width Harmonic Moat Schedule & `k`-Block Contraction -/

/-- Recursive slice index `r_k` under adaptive moat width `r ↦ r + (W_fn r + 4)`. -/
def adaptOffset (W_fn : ℕ → ℕ) (r₀ : ℕ) : ℕ → ℕ
  | 0 => r₀
  | k + 1 =>
      let r := adaptOffset W_fn r₀ k
      r + (W_fn r + 4)

lemma adaptOffset_mono_le (W_fn : ℕ → ℕ) (r₀ : ℕ) : ∀ k : ℕ, r₀ ≤ adaptOffset W_fn r₀ k
  | 0 => le_rfl
  | k + 1 => (adaptOffset_mono_le W_fn r₀ k).trans (Nat.le_add_right _ _)

lemma adaptOffset_pow_ub (W_fn : ℕ → ℕ) {B r₀ : ℕ}
    (hW : ∀ r : ℕ, W_fn r + 4 ≤ B * (r + 1)) :
    ∀ k : ℕ, adaptOffset W_fn r₀ k + 1 ≤ (B + 1) ^ k * (r₀ + 1)
  | 0 => by simp [adaptOffset]
  | k + 1 => by
      have ih := @adaptOffset_pow_ub W_fn B r₀ hW k
      set r := adaptOffset W_fn r₀ k
      calc adaptOffset W_fn r₀ (k + 1) + 1
          = (adaptOffset W_fn r₀ k + (W_fn (adaptOffset W_fn r₀ k) + 4)) + 1 := rfl
        _ = (r + 1) + (W_fn r + 4) := by dsimp only [r]; omega
        _ ≤ (r + 1) + B * (r + 1) := Nat.add_le_add_left (hW r) _
        _ = (B + 1) * (r + 1) := by ring
        _ ≤ (B + 1) * ((B + 1) ^ k * (r₀ + 1)) := Nat.mul_le_mul_left _ ih
        _ = (B + 1) ^ (k + 1) * (r₀ + 1) := by rw [pow_succ']; ring

/-- **`DE-0115` Adaptive Growth Envelope:**
Under linear-in-`r` width `W_fn r = 6 * C₃ * r * (Nat.log 2 L + 2)^2`, `adaptOffset` grows
at most as `(B + 1)^k * (r₀ + 1)` while bounding any single step `r + c * r ≤ adaptOffset`. -/
theorem de0115_quadratic_vs_linear_adaptive_horizon :
    ∀ C₃ L r₀ k : ℕ, 1 ≤ C₃ → 4 ≤ L → 1 ≤ r₀ →
      let B := 6 * C₃ * (Nat.log 2 L + 2) ^ 2 + 4
      let W_fn := fun r => 6 * C₃ * r * (Nat.log 2 L + 2) ^ 2
      adaptOffset W_fn r₀ k ≤ (B + 1) ^ k * (r₀ + 1) ∧
      (∀ c r : ℕ, c * r ≤ adaptOffset (fun s => c * s) r 1) := by
  intro C₃ L r₀ k _ _ _ B W_fn
  refine ⟨?_, fun c r => by dsimp [adaptOffset]; omega⟩
  have hW : ∀ r : ℕ, W_fn r + 4 ≤ B * (r + 1) := fun r => by
    have hmul : W_fn r ≤ 6 * C₃ * (Nat.log 2 L + 2) ^ 2 * (r + 1) := by
      dsimp only [W_fn]
      calc 6 * C₃ * r * (Nat.log 2 L + 2) ^ 2
          = 6 * C₃ * (Nat.log 2 L + 2) ^ 2 * r := by ring
        _ ≤ 6 * C₃ * (Nat.log 2 L + 2) ^ 2 * (r + 1) := Nat.mul_le_mul_left _ (Nat.le_succ r)
    calc W_fn r + 4 ≤ 6 * C₃ * (Nat.log 2 L + 2) ^ 2 * (r + 1) + 4 := Nat.add_le_add_right hmul 4
      _ ≤ 6 * C₃ * (Nat.log 2 L + 2) ^ 2 * (r + 1) + 4 * (r + 1) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right 4 (Nat.succ_pos r)) _
      _ = B * (r + 1) := by dsimp only [B]; ring
  exact le_trans (Nat.le_succ _) (adaptOffset_pow_ub W_fn hW k)

/-- Exact `2`-logarithm height-based `W` bound from `unconditional_three_adic_two_log_linear_height_bound`
on any stubborn non-zero `q` state `(r, a)`. -/
lemma stubborn_adaptive_v3_le {C₃ L r a : ℕ}
    (hbd : ∀ (q ξ_z : ℤ) (M : ℕ), q ≠ 0 → ξ_z ≠ 0 → 2 ≤ M → ξ_z.natAbs < 2 ^ M →
      padicValNat 3 ((2 : ℤ) ^ M * q + ξ_z).natAbs ≤
        C₃ * (Nat.log 3 (max q.natAbs ξ_z.natAbs) + 1) * (Nat.log 2 M + 2) ^ 2)
    (hr1 : 1 ≤ r) (hrL : 6 * r ≤ L) (ha : a ≤ 3 * r) (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0)
    (hdist : circDist L ξ < 2 ^ (L / 2)) (hlog_lt : Nat.log 3 (circDist L ξ) < a)
    (hst : IsStubbornState L ξ r a) :
    srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 ∧
    padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs ≤
      6 * C₃ * r * (Nat.log 2 L + 2) ^ 2 := by
  have h3r : 3 * r ≤ L := by omega
  have hM2 : 2 ≤ L - 3 * r := by omega
  have hhalf_le : L / 2 ≤ L - 3 * r := by omega
  have hs_ne : srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 :=
    srem_proj3Residue_ne_zero_of_circDist_lt h3r ξ hξ
      (lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) hhalf_le))
  refine ⟨hs_ne, ?_⟩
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
  have hcd_nat : (srem L ξ).natAbs = circDist L ξ := acorr_srem_natAbs_eq_circDist L ξ
  have hxi_nz : srem L ξ ≠ 0 := fun h0 => by
    have hcd0 : circDist L ξ = 0 := by rw [← hcd_nat, h0, Int.natAbs_zero]
    exfalso; apply hξ
    have hlt := ξ.val_lt
    have hv0 : ξ.val = 0 := by
      rcases min_eq_iff.mp (hcd0 : min ξ.val (2 ^ L - ξ.val) = 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    exact ZMod.val_injective (2 ^ L) (by simpa using hv0)
  have hxi_lt_M : (srem L ξ).natAbs < 2 ^ (L - 3 * r) := by
    rw [hcd_nat]
    exact lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) hhalf_le)
  have hcd_lt_Z : |srem L ξ| < (2 : ℤ) ^ (L - 3 * r) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hxi_lt_M
  have hq_bd := (hq_nz hq0).2 hcd_lt_Z
  have hq_le : q.natAbs ≤ 3 ^ (3 * r + 1) + 1 := by
    have h160 : (160 : ℤ) * (q.natAbs : ℤ) ≤ (3 : ℤ) ^ (a + 1) + 160 := by
      simpa only [Int.abs_eq_natAbs] using hq_bd
    have h3a : (3 : ℤ) ^ (a + 1) ≤ (3 : ℤ) ^ (3 * r + 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : a + 1 ≤ 3 * r + 1)
    have h3pos : (0 : ℤ) ≤ (3 : ℤ) ^ (3 * r + 1) := by positivity
    have hq_Z : (q.natAbs : ℤ) ≤ (3 : ℤ) ^ (3 * r + 1) + 1 := by linarith only [h160, h3a, h3pos]
    exact_mod_cast hq_Z
  have hxi_le : (srem L ξ).natAbs < 3 ^ (a + 1) := by
    rw [hcd_nat]
    by_cases hcd0 : circDist L ξ = 0
    · rw [hcd0]; positivity
    · exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 3) (circDist L ξ))
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hlog_lt.le))
  have hmax_lt : max q.natAbs (srem L ξ).natAbs < 3 ^ (3 * r + 2) := by
    have h3a : 3 ^ (a + 1) ≤ 3 ^ (3 * r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3_ge : 2 ≤ 3 ^ (3 * r + 1) :=
      le_trans (by decide : 2 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have hlt2 : 3 ^ (3 * r + 1) + 1 < 3 ^ (3 * r + 2) := by
      change 3 ^ (3 * r + 1) + 1 < 3 ^ (3 * r + 1) * 3; omega
    exact max_lt (lt_of_le_of_lt hq_le hlt2)
      (lt_of_lt_of_le hxi_le (h3a.trans (Nat.pow_le_pow_right (by decide) (by omega))))
  have hlog3_le : Nat.log 3 (max q.natAbs (srem L ξ).natAbs) + 1 ≤ 3 * r + 2 := by
    by_cases hm0 : max q.natAbs (srem L ξ).natAbs = 0
    · rw [hm0, Nat.log_zero_right]; omega
    · have hlt := lt_of_le_of_lt (Nat.pow_log_le_self 3 hm0) hmax_lt
      have hll := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt
      omega
  have hbound := hbd q (srem L ξ) (L - 3 * r) hq0 hxi_nz hM2 hxi_lt_M
  set V := padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs
  have htf_ne : threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a)) ≠ 0 :=
    (threeFreePart_spec hs_ne).2.1
  have hpow_dvd : 3 ^ (a + 1 + V) ∣ ((2 : ℤ) ^ (L - 3 * r) * q + srem L ξ).natAbs := by
    refine ⟨(threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a))).natAbs, ?_⟩
    have ha1 := congrArg Int.natAbs hq_eq
    rw [Int.natAbs_mul, Int.natAbs_pow] at ha1
    change 3 ^ (a + 1 + V) * (threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a))).natAbs = _ at ha1
    exact ha1.symm
  have h_sum_ne : ((2 : ℤ) ^ (L - 3 * r) * q + srem L ξ).natAbs ≠ 0 := by
    intro hz
    have hq0z : (3 : ℤ) ^ (a + 1 + V) * threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a)) = 0 := by
      rw [hq_eq]; exact Int.natAbs_eq_zero.mp hz
    rcases mul_eq_zero.mp hq0z with h3z | htfz
    · exact absurd h3z (pow_ne_zero _ (by decide))
    · exact htf_ne htfz
  have hV_le : V ≤ padicValNat 3 ((2 : ℤ) ^ (L - 3 * r) * q + srem L ξ).natAbs := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have h_le : a + 1 + V ≤ padicValNat 3 ((2 : ℤ) ^ (L - 3 * r) * q + srem L ξ).natAbs := by
      rw [Nat.padicValNat_def, ← multiplicity_dvd_iff_le h_sum_ne]; exact hpow_dvd
    omega
  have hlogM_le : Nat.log 2 (L - 3 * r) + 2 ≤ Nat.log 2 L + 2 :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le L (3 * r))) 2
  have h3r6 : 3 * r + 2 ≤ 6 * r := by omega
  calc V ≤ C₃ * (Nat.log 3 (max q.natAbs (srem L ξ).natAbs) + 1) * (Nat.log 2 (L - 3 * r) + 2) ^ 2 :=
        hV_le.trans hbound
    _ ≤ C₃ * (6 * r) * (Nat.log 2 L + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left C₃ (hlog3_le.trans h3r6)) (Nat.pow_le_pow_left hlogM_le 2)
    _ = 6 * C₃ * r * (Nat.log 2 L + 2) ^ 2 := by ring

/-- Adaptive `k`-block Doob harmonic moat contraction over `adaptOffset W_fn r₀ k - r₀` steps. -/
lemma unconditional_adaptive_moat_kstep_contraction {C₃ L r₀ : ℕ}
    (hbd : ∀ (q ξ_z : ℤ) (M : ℕ), q ≠ 0 → ξ_z ≠ 0 → 2 ≤ M → ξ_z.natAbs < 2 ^ M →
      padicValNat 3 ((2 : ℤ) ^ M * q + ξ_z).natAbs ≤
        C₃ * (Nat.log 3 (max q.natAbs ξ_z.natAbs) + 1) * (Nat.log 2 M + 2) ^ 2)
    (ξ : ZMod (2 ^ L)) (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hr0_pos : 1 ≤ r₀) (hlog_r0 : 2 * Nat.log 3 (circDist L ξ) + 2 ≤ 3 * r₀) :
    let W_fn := fun r => 6 * C₃ * r * (Nat.log 2 L + 2) ^ 2
    ∀ k : ℕ, 6 * adaptOffset W_fn r₀ k < L →
      ∀ a : ℕ, 3 * r₀ ≤ 2 * a → a ≤ 3 * r₀ →
        ((r₀ = 0 ∧ a = 0) ∨ 2 ^ (3 * r₀) < 3 ^ a) →
        tiltedKStepHarmonicSum L ξ r₀ (adaptOffset W_fn r₀ k - r₀) a ≤
          (1 - 1 / 30375000 : ℝ) ^ k * harmonicPot r₀ a := by
  intro W_fn k hLt a h2a ha hval
  induction k generalizing a with
  | zero =>
      simp only [adaptOffset, Nat.sub_self, pow_zero, one_mul, tiltedKStepHarmonicSum.eq_1, le_refl]
  | succ k ih =>
      set r_k := adaptOffset W_fn r₀ k
      have hk_lt : 6 * r_k < L :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 6 (Nat.le_add_right _ _)) hLt
      have hW_lt : 3 * (r_k + W_fn r_k + 4) < L := by
        have h1 : r_k + W_fn r_k + 4 = adaptOffset W_fn r₀ (k + 1) := by
          dsimp [r_k, adaptOffset]; omega
        omega
      have hr0_le_rk : r₀ ≤ r_k := adaptOffset_mono_le W_fn r₀ k
      have hdiff_eq : adaptOffset W_fn r₀ (k + 1) - r₀ = (r_k - r₀) + (W_fn r_k + 4) := by
        dsimp [r_k, adaptOffset]; omega
      have hr_sum_eq : r₀ + (r_k - r₀) = r_k := Nat.add_sub_cancel' hr0_le_rk
      rw [hdiff_eq]
      have hC_nn : (0 : ℝ) ≤ (1 - 1 / 30375000 : ℝ) := by norm_num
      have hstep := tiltedKStepHarmonicSum_add_le_const_mul L ξ (W_fn r_k + 4) hC_nn (r_k - r₀) r₀ a ha hval
        (fun a_end ha_ge ha_le hval_end => by
          rw [hr_sum_eq] at ha_le hval_end ⊢
          have h2a_end : 3 * r₀ ≤ 2 * a_end := by omega
          have hlog_end : Nat.log 3 (circDist L ξ) < a_end := by omega
          by_cases hst : IsStubbornState L ξ r_k a_end
          · have hv3 := stubborn_adaptive_v3_le hbd (by omega) (by omega) ha_le ξ hξ hdist hlog_end hst
            exact harmonic_moat_escape_contraction ξ hW_lt ha_le hval_end (Or.inr hv3)
          · exact harmonic_moat_escape_contraction ξ hW_lt ha_le hval_end (Or.inl hst))
      have ihk := ih hk_lt a h2a ha hval
      calc tiltedKStepHarmonicSum L ξ r₀ ((r_k - r₀) + (W_fn r_k + 4)) a
          ≤ (1 - 1 / 30375000 : ℝ) * tiltedKStepHarmonicSum L ξ r₀ (r_k - r₀) a := hstep
        _ ≤ (1 - 1 / 30375000 : ℝ) * ((1 - 1 / 30375000 : ℝ) ^ k * harmonicPot r₀ a) :=
            mul_le_mul_of_nonneg_left ihk hC_nn
        _ = (1 - 1 / 30375000 : ℝ) ^ (k + 1) * harmonicPot r₀ a := by rw [pow_succ']; ring

/-! ## 2. Quasi-Polylogarithmic Scale Schedule & Super-Polylogarithmic Dominance -/

/-- Quasi-polylogarithmic scale constant chosen so `303750000 * aQuasi C₃ L` adaptive steps fit
inside `≤ L / 24`. -/
@[irreducible] def cSchedQuasi (C₃ : ℕ) : ℕ :=
  1215000000 * (Nat.log 2 (7 * C₃) + 12)

lemma cSchedQuasi_pos (C₃ : ℕ) : 0 < cSchedQuasi C₃ := by
  unfold cSchedQuasi; exact Nat.mul_pos (by decide) (Nat.succ_pos _)

lemma cSchedQuasi_eq (C₃ : ℕ) :
    cSchedQuasi C₃ = 4 * 303750000 * (Nat.log 2 (7 * C₃) + 12) := by
  unfold cSchedQuasi
  rw [show (1215000000 : ℕ) = 4 * 303750000 by decide, mul_assoc]

/-- Quasi-polylogarithmic triadic scale `aQuasi(C₃, L) = Θ(log L / log(log L))`. -/
noncomputable def aQuasi (C₃ L : ℕ) : ℕ :=
  Nat.log 2 L / (cSchedQuasi C₃ * (Nat.log 2 (Nat.log 2 L + 2) + 1))

private lemma inv_eight_mul_cancel {x : ℝ} (hx : x ≠ 0) :
    2 * (1 / (8 * x)) * (2 * x) = 1 / 2 := by
  rw [one_div, mul_inv, show (2 : ℝ) * (8⁻¹ * x⁻¹) * (2 * x) = (4 / 8 : ℝ) * (x⁻¹ * x) by ring,
    inv_mul_cancel₀ hx, mul_one]
  norm_num

private lemma sq_succ_le_two_pow : ∀ x : ℕ, 10 ≤ x → (x + 1) ^ 2 ≤ 2 ^ x := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have h1 : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith only [hk]
      calc (k + 1 + 1) ^ 2 = (k + 2) ^ 2 := by ring
        _ ≤ 2 * (k + 1) ^ 2 := h1
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- `aQuasi C₃ L` diverges to `+∞` and satisfies `c_q * (log L / log(log L)) ≤ aQuasi C₃ L`. -/
lemma aQuasi_lower_and_tendsto (C₃ : ℕ) :
    (∃ c_q : ℝ, 0 < c_q ∧ ∃ L₁ : ℕ, 32 ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L →
      c_q * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ≤ (aQuasi C₃ L : ℝ)) ∧
    Tendsto (aQuasi C₃) atTop atTop := by
  have hcS_pos : 0 < cSchedQuasi C₃ := cSchedQuasi_pos C₃
  have h_tend : Tendsto (aQuasi C₃) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    let m := max b 1
    let M := m * cSchedQuasi C₃
    let x0 := max 10 (2 * M)
    refine ⟨2 ^ (2 ^ x0), fun L hL => ?_⟩
    have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
    let n := Nat.log 2 L
    have hn_ge : 2 ^ x0 ≤ n := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hL_pos.ne').mpr hL
    have hn_ge2 : 2 ≤ n :=
      le_trans (le_trans (by decide : 2 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))) hn_ge
    let x := Nat.log 2 (n + 2)
    have hx_ge : x0 ≤ x :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (hn_ge.trans (Nat.le_add_right _ 2))
    have hx10 : 10 ≤ x := le_trans (le_max_left _ _) hx_ge
    have hx2M : 2 * M ≤ x := le_trans (le_max_right _ _) hx_ge
    have h2M_mul : 2 * M * (x + 1) ≤ 2 * n := calc
      2 * M * (x + 1) ≤ (x + 1) * (x + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = (x + 1) ^ 2 := by ring
      _ ≤ 2 ^ x := sq_succ_le_two_pow x hx10
      _ ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
      _ ≤ 2 * n := by omega
    have hD_le : m * (cSchedQuasi C₃ * (x + 1)) ≤ n := by
      have h1 : 2 * (m * (cSchedQuasi C₃ * (x + 1))) ≤ 2 * n := calc
        2 * (m * (cSchedQuasi C₃ * (x + 1))) = 2 * M * (x + 1) := by dsimp [M]; ring
        _ ≤ 2 * n := h2M_mul
      omega
    have hm_le : m ≤ aQuasi C₃ L := by
      dsimp [aQuasi, n, x]
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos hcS_pos (Nat.succ_pos _))).mpr hD_le
    exact le_trans (le_max_left _ _) hm_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]
    exact (Real.log_le_log (by norm_num)
      (le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9))).trans (by norm_num)
  obtain ⟨L_a1, hLa1⟩ := (tendsto_atTop_atTop.mp h_tend) 1
  let c_q : ℝ := 1 / (8 * (cSchedQuasi C₃ : ℝ))
  have hcq_pos : 0 < c_q := by
    dsimp [c_q]; exact div_pos one_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hcS_pos))
  let L₁ : ℕ := max L_a1 (2 ^ 36)
  refine ⟨⟨c_q, hcq_pos, L₁, le_trans (by decide : 32 ≤ 2 ^ 36) (le_max_right _ _), ?_⟩, h_tend⟩
  intro L hL
  have hL36 : 2 ^ 36 ≤ L := le_trans (le_max_right _ _) hL
  have ha1 : 1 ≤ aQuasi C₃ L := hLa1 L (le_trans (le_max_left _ _) hL)
  have hlog2L_36 : 36 ≤ Nat.log 2 L := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hL36
  have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have hsq : (Real.exp 1 : ℝ) < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hl := Real.log_lt_log (Real.exp_pos 1) hsq
    rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hl
    push_cast at hl; linarith only [hl]
  have hexp3_21 : Real.exp 3 ≤ 21 := by
    have h1 : Real.exp 1 ≤ 2.72 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have h1_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    calc Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := he3
      _ ≤ 2.72 * 2.72 * 2.72 :=
          mul_le_mul (mul_le_mul h1 h1 h1_nn (by norm_num)) h1 h1_nn (by norm_num)
      _ ≤ 21 := by norm_num
  have hlog2_35 : (3 / 5 : ℝ) < Real.log 2 := by
    have h25 : Real.exp 3 < (2 : ℝ) ^ 5 := by linarith only [hexp3_21, show (21 : ℝ) < 2 ^ 5 by norm_num]
    have hl := Real.log_lt_log (Real.exp_pos 3) h25
    rw [Real.log_exp, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
  have hlogL_ge21 : 21 ≤ Real.log (L : ℝ) := by
    have hp : (2 : ℝ) ^ 36 ≤ (L : ℝ) := by exact_mod_cast hL36
    have hl := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hl
    have hmul : (36 : ℝ) * (3 / 5 : ℝ) ≤ (36 : ℝ) * Real.log 2 := by nlinarith only [hlog2_35]
    push_cast at hl; linarith only [hl, hmul]
  have hll_ge3 : 3 ≤ Real.log (Real.log (L : ℝ)) := by
    rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) (by linarith only [hexp3_21, hlogL_ge21])
  have hll_pos : 0 < Real.log (Real.log (L : ℝ)) := by linarith only [hll_ge3]
  have hlog2L_lb : Real.log (L : ℝ) / (2 * Real.log 2) ≤ (Nat.log 2 L : ℝ) := by
    have hlt : (L : ℝ) < (2 : ℝ) ^ (Nat.log 2 L + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide) L
    have hl := Real.log_lt_log hL_posR hlt
    rw [Real.log_pow] at hl
    push_cast at hl
    have hlog2L_ge1 : (1 : ℝ) ≤ (Nat.log 2 L : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 L)
    have h2x : ((Nat.log 2 L : ℝ) + 1) * Real.log 2 ≤ (Nat.log 2 L : ℝ) * (2 * Real.log 2) := by
      nlinarith only [hlog2L_ge1, hlog2_pos]
    rw [div_le_iff₀ (by positivity)]
    linarith only [hl, h2x]
  have hll_ub : ((Nat.log 2 (Nat.log 2 L + 2) + 1 : ℕ) : ℝ) ≤
      2 * Real.log (Real.log (L : ℝ)) / Real.log 2 := by
    have h1 : ((Nat.log 2 (Nat.log 2 L) : ℕ) : ℝ) ≤ Real.log ((Nat.log 2 L : ℝ)) / Real.log 2 := by
      have hp : (2 : ℝ) ^ Nat.log 2 (Nat.log 2 L) ≤ (Nat.log 2 L : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hl := Real.log_le_log (by positivity) hp
      rw [Real.log_pow] at hl
      exact (le_div_iff₀ hlog2_pos).mpr hl
    have h2 : Nat.log 2 (Nat.log 2 L + 2) ≤ Nat.log 2 (2 * Nat.log 2 L) := Nat.log_mono_right (by omega)
    have h3 : Nat.log 2 (2 * Nat.log 2 L) = Nat.log 2 (Nat.log 2 L) + 1 := by
      rw [mul_comm]; exact Nat.log_mul_base (by decide) (by omega)
    have h4 : (Nat.log 2 L : ℝ) ≤ Real.log (L : ℝ) / Real.log 2 := by
      have hp : (2 : ℝ) ^ Nat.log 2 L ≤ (L : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hl := Real.log_le_log (by positivity) hp
      rw [Real.log_pow] at hl
      exact (le_div_iff₀ hlog2_pos).mpr hl
    have h5 : Real.log ((Nat.log 2 L : ℝ)) ≤ Real.log (Real.log (L : ℝ)) + 1 := by
      have hdiv : Real.log (L : ℝ) / Real.log 2 ≤ 2 * Real.log (L : ℝ) := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_gt_half, hlogL_ge21]
      have hl1 : Real.log ((Nat.log 2 L : ℝ)) ≤ Real.log (2 * Real.log (L : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < Nat.log 2 L)) (h4.trans hdiv)
      rw [Real.log_mul (by norm_num) (by linarith only [hlogL_ge21])] at hl1
      linarith only [hl1, hlog2_le1]
    have hsum_nat : (Nat.log 2 (Nat.log 2 L + 2) + 1 : ℕ) ≤ Nat.log 2 (Nat.log 2 L) + 2 := by omega
    have hcast : ((Nat.log 2 (Nat.log 2 L + 2) + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 (Nat.log 2 L) : ℕ) : ℝ) + 2 := by
      exact_mod_cast hsum_nat
    have hreal : ((Nat.log 2 (Nat.log 2 L + 2) + 1 : ℕ) : ℝ) ≤
        Real.log (Real.log (L : ℝ)) / Real.log 2 + 1 / Real.log 2 + 2 := calc
      _ ≤ Real.log ((Nat.log 2 L : ℝ)) / Real.log 2 + 2 := by linarith only [hcast, h1]
      _ ≤ (Real.log (Real.log (L : ℝ)) + 1) / Real.log 2 + 2 := by gcongr
      _ = Real.log (Real.log (L : ℝ)) / Real.log 2 + 1 / Real.log 2 + 2 := by ring
    have htail : 1 / Real.log 2 + 2 ≤ Real.log (Real.log (L : ℝ)) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have h1 : (1 / Real.log 2 + 2) * Real.log 2 = 1 + 2 * Real.log 2 := by
        rw [add_mul, div_mul_cancel₀ 1 hlog2_pos.ne']
      linarith only [h1, hll_ge3, hlog2_le1]
    linarith only [hreal, htail, show Real.log (Real.log (L : ℝ)) / Real.log 2 + Real.log (Real.log (L : ℝ)) / Real.log 2 = 2 * Real.log (Real.log (L : ℝ)) / Real.log 2 by ring]
  set D : ℕ := cSchedQuasi C₃ * (Nat.log 2 (Nat.log 2 L + 2) + 1)
  have hD_pos : 0 < D := Nat.mul_pos hcS_pos (Nat.succ_pos _)
  have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hD_R : (D : ℝ) ≤ 2 * (cSchedQuasi C₃ : ℝ) * (Real.log (Real.log (L : ℝ)) / Real.log 2) := by
    calc (D : ℝ) = (cSchedQuasi C₃ : ℝ) * ((Nat.log 2 (Nat.log 2 L + 2) + 1 : ℕ) : ℝ) := by
          dsimp [D]; rw [Nat.cast_mul]
      _ ≤ (cSchedQuasi C₃ : ℝ) * (2 * Real.log (Real.log (L : ℝ)) / Real.log 2) :=
          mul_le_mul_of_nonneg_left hll_ub (Nat.cast_nonneg _)
      _ = 2 * (cSchedQuasi C₃ : ℝ) * (Real.log (Real.log (L : ℝ)) / Real.log 2) := by ring
  have ha_ub : (Nat.log 2 L : ℝ) / (D : ℝ) ≤ 2 * (aQuasi C₃ L : ℝ) := by
    have hdiv : Nat.log 2 L < D * (aQuasi C₃ L + 1) := Nat.lt_mul_div_succ (Nat.log 2 L) hD_pos
    have h12 : aQuasi C₃ L + 1 ≤ 2 * aQuasi C₃ L :=
      (Nat.add_le_add_left ha1 (aQuasi C₃ L)).trans_eq (two_mul (aQuasi C₃ L)).symm
    have hle2 : Nat.log 2 L ≤ (2 * aQuasi C₃ L) * D :=
      (hdiv.le.trans (Nat.mul_le_mul_left D h12)).trans_eq (Nat.mul_comm D _)
    have hR : (Nat.log 2 L : ℝ) ≤ (2 * (aQuasi C₃ L : ℝ)) * (D : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hle2
    exact (div_le_iff₀ hD_posR).mpr hR
  have hmain_lb : 2 * c_q * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ≤ (Nat.log 2 L : ℝ) / (D : ℝ) := by
    have hCne : (cSchedQuasi C₃ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcS_pos.ne'
    have hcq_mul : 2 * c_q * (2 * (cSchedQuasi C₃ : ℝ)) = 1 / 2 := inv_eight_mul_cancel hCne
    have hnum : 2 * c_q * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) * (D : ℝ) ≤ (Nat.log 2 L : ℝ) := by
      calc 2 * c_q * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) * (D : ℝ)
          ≤ 2 * c_q * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
              (2 * (cSchedQuasi C₃ : ℝ) * (Real.log (Real.log (L : ℝ)) / Real.log 2)) :=
            mul_le_mul_of_nonneg_left hD_R
              (mul_nonneg (mul_nonneg (by norm_num) hcq_pos.le) (div_nonneg (by linarith only [hlogL_ge21]) hll_pos.le))
        _ = (2 * c_q * (2 * (cSchedQuasi C₃ : ℝ))) *
              ((Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) * (Real.log (Real.log (L : ℝ)) / Real.log 2)) := by ring
        _ = (1 / 2) * (Real.log (L : ℝ) / Real.log 2) := by
            rw [hcq_mul, div_mul_div_cancel₀ hll_pos.ne']
        _ = Real.log (L : ℝ) / (2 * Real.log 2) := by ring
        _ ≤ (Nat.log 2 L : ℝ) := hlog2L_lb
    exact (le_div_iff₀ hD_posR).mpr hnum
  calc c_q * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))
      = (1 / 2) * (2 * c_q * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) := by ring
    _ ≤ (1 / 2) * (2 * (aQuasi C₃ L : ℝ)) := mul_le_mul_of_nonneg_left (hmain_lb.trans ha_ub) (by norm_num)
    _ = (aQuasi C₃ L : ℝ) := by ring

/-- For every `A : ℕ`, `(3 : ℝ) ^ (aQuasi C₃ L)` super-polylogarithmically dominates `(Real.log L) ^ A`. -/
lemma three_pow_aQuasi_dominates_log_pow {C₃ : ℕ} (c_q : ℝ) (hcq : 0 < c_q) {L₁ : ℕ} (hL1 : 32 ≤ L₁)
    (hlow : ∀ L : ℕ, L₁ ≤ L → c_q * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ≤ (aQuasi C₃ L : ℝ)) :
    ∀ A : ℕ, ∃ C_A : ℝ, 0 < C_A ∧ ∀ L : ℕ, L₁ ≤ L →
      (Real.log (L : ℝ)) ^ A ≤ C_A * (3 : ℝ) ^ (aQuasi C₃ L) := by
  intro A
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  let c : ℝ := c_q * Real.log 3
  have hc_pos : 0 < c := by positivity
  have hz3_le : ∀ z : ℝ, 0 ≤ z → z ^ 3 ≤ 6 * Real.exp z := fun z hz => by
    have hsum := Real.sum_le_exp_of_nonneg hz 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hsum
    have h01 : 0 ≤ 1 + z + z ^ 2 / 2 := by positivity
    linarith only [hsum, h01]
  let C_const : ℝ := (A : ℝ) * (6 * (A : ℝ) / c + 1)
  refine ⟨Real.exp C_const, Real.exp_pos C_const, fun L hL => ?_⟩
  have hL32 : 32 ≤ L := le_trans hL1 hL
  have hl3 : 3 ≤ Real.log (L : ℝ) := by
    have hexp3 : Real.exp 3 ≤ 32 := by
      have h1 : Real.exp 1 ≤ 2.72 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have h1_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      calc Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := he3
        _ ≤ 2.72 * 2.72 * 2.72 :=
            mul_le_mul (mul_le_mul h1 h1 h1_nn (by norm_num)) h1 h1_nn (by norm_num)
        _ ≤ 32 := by norm_num
    rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) (hexp3.trans (by exact_mod_cast hL32))
  set u := Real.log (L : ℝ)
  set z := Real.log u
  have hu_pos : 0 < u := by linarith only [hl3]
  have hz_pos : 0 < z := Real.log_pos (by linarith only [hl3])
  have hu_eq : u = Real.exp z := (Real.exp_log hu_pos).symm
  have haz_le : (A : ℝ) * z ≤ c * (u / z) + C_const := by
    by_cases hzu : z ≤ 6 * (A : ℝ) / c
    · have h1 : (A : ℝ) * z ≤ (A : ℝ) * (6 * (A : ℝ) / c) :=
        mul_le_mul_of_nonneg_left hzu (Nat.cast_nonneg A)
      have hC_ge : (A : ℝ) * (6 * (A : ℝ) / c) ≤ C_const := by
        dsimp [C_const]; linarith only [show (0 : ℝ) ≤ (A : ℝ) by positivity]
      linarith only [h1, hC_ge, show 0 ≤ c * (u / z) by positivity]
    · push Not at hzu
      have h3 := hz3_le z hz_pos.le
      rw [← hu_eq] at h3
      have hz2_pos : 0 < z ^ 2 := by positivity
      have hmul : 6 * (A : ℝ) * z ^ 2 ≤ c * (6 * u) := by
        calc 6 * (A : ℝ) * z ^ 2 = (c * (6 * (A : ℝ) / c)) * z ^ 2 := by field_simp [hc_pos.ne']
          _ ≤ (c * z) * z ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzu.le hc_pos.le) hz2_pos.le
          _ = c * z ^ 3 := by ring
          _ ≤ c * (6 * u) := mul_le_mul_of_nonneg_left h3 hc_pos.le
      have hdiv : (A : ℝ) * z ≤ c * (u / z) := by
        have hmul' : (A : ℝ) * z * z ≤ c * u := by
          linarith only [hmul, show (A : ℝ) * z * z = (A : ℝ) * z ^ 2 by ring]
        rw [mul_div_assoc', le_div_iff₀ hz_pos]
        exact hmul'
      have hC_nn : 0 ≤ C_const := by dsimp [C_const]; positivity
      linarith only [hdiv, hC_nn]
  have huA_eq : u ^ A = Real.exp ((A : ℝ) * z) := by
    rw [hu_eq, ← Real.exp_nat_mul]
  have h3a_ge : Real.exp (c * (u / z)) ≤ (3 : ℝ) ^ (aQuasi C₃ L) := by
    have h1 := hlow L hL
    have hmul : c * (u / z) ≤ (aQuasi C₃ L : ℝ) * Real.log 3 := by
      dsimp [c, u, z]; nlinarith only [h1, hlog3_gt1]
    calc Real.exp (c * (u / z)) ≤ Real.exp ((aQuasi C₃ L : ℝ) * Real.log 3) := Real.exp_le_exp.mpr hmul
      _ = (3 : ℝ) ^ (aQuasi C₃ L) := by
          rw [← Real.rpow_natCast 3 (aQuasi C₃ L), Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  calc u ^ A = Real.exp ((A : ℝ) * z) := huA_eq
    _ ≤ Real.exp (C_const + c * (u / z)) := Real.exp_le_exp.mpr (by linarith only [haz_le])
    _ = Real.exp C_const * Real.exp (c * (u / z)) := Real.exp_add _ _
    _ ≤ Real.exp C_const * (3 : ℝ) ^ (aQuasi C₃ L) := mul_le_mul_of_nonneg_left h3a_ge (Real.exp_pos C_const).le

end CollatzAnalytic.AdaptiveMoatScheduleAndQuasiPolyLogBase

-- APAF Bioinformatics | AdaptiveMoatScheduleAndQuasiPolyLogBase.lean | Approved | 2026-12-13
