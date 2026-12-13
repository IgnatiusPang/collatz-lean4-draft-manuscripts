/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.ProjectiveRenewalMixtureBase
import PostTaoBridge.TwistedSection6StepDecay
import PostTaoBridge.CriticalL2SubpolyEndpoint

/-!
# Track A6 (Module 3B-ii, #216): Unconditional Projective Multi-Scale Decay & Twisted Upgrades

Combines the block-scale contraction `stationarySyracuse_block_scale_contraction` with
logarithmic scale telescoping, MVT summation, and `liftDiff_l1_le_sqrt_six_topTritDeficit` to
establish:

1. `topTritDeficit_stationary_power_decay`:
   unconditional inverse-power decay `topTritDeficit s π_{s+1} ≤ C_D * (s + 1)^(-1 / 250000)`.
2. `syrUniformKL_sublinear_power_bound`:
   unconditional strictly sublinear divergence `syrUniformKL s π_s ≤ C_KL * s^(249999 / 250000)`.
3. **Principal Declaration #216 (`projective_liftDiff_multiscale_pair_gain`):**
   unconditional quantitative projective `L^1` `liftDiffC` power-law decay at `θ = 0` alongside
   explicit `topTritDeficit` and sublinear `syrUniformKL` bounds.
4. `track_a6_twisted_projective_decay_upgrade`:
   couples `#216` with the conditional `AllLevelTwistedFourierDecay` /
   `DoubleExpTwistedFourierDecay` upgrades into `CriticalL2SubpolyEndpoint`.
-/

namespace PostTaoBridge.ProjectiveLiftMultiScaleDecayBridge

open scoped BigOperators Classical
open Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.Tao2022InterfaceBridge
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.DoubleExpStationaryLp
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.UnconditionalPolynomialNaturalDensity
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.CriticalL2SubpolyEndpoint
open PostTaoBridge.ThreeAdicEntropyCalculusBase
open PostTaoBridge.ProjectiveTopTritBase
open PostTaoBridge.ProjectiveRenewalMixtureBase

noncomputable section

/-! ## 1. Geometric Block-Scale Iteration to Power-Law Deficit Decay -/

private lemma topTritDeficit_stationary_geom_bound (r : ℕ) :
    topTritDeficit (660 * 20 ^ r) (stationarySyracuseMeasure (660 * 20 ^ r + 1)) ≤
      (1 - (1 / 80000 : ℝ)) ^ r * Real.log 3 := by
  induction r with
  | zero =>
    simp only [pow_zero]
    let s0 : ℕ := 660
    have hpi := stationarySyracuseMeasure_prob (s0 + 1)
    simpa [s0, one_mul] using topTritDeficit_le_log_three s0 hpi.1
  | succ k ih =>
    have hk_ge : 660 ≤ 660 * 20 ^ k := by
      have hpos : 1 ≤ 20 ^ k := Nat.one_le_pow k 20 (by norm_num)
      nlinarith
    have hstep := stationarySyracuse_block_scale_contraction (660 * 20 ^ k) hk_ge
    have hmul_eq : 20 * (660 * 20 ^ k) = 660 * 20 ^ (k + 1) := by ring
    rw [hmul_eq] at hstep
    have hq_nn : (0 : ℝ) ≤ 1 - (1 / 80000 : ℝ) := by norm_num
    calc topTritDeficit (660 * 20 ^ (k + 1)) (stationarySyracuseMeasure (660 * 20 ^ (k + 1) + 1))
        ≤ (1 - (1 / 80000 : ℝ)) *
            topTritDeficit (660 * 20 ^ k) (stationarySyracuseMeasure (660 * 20 ^ k + 1)) := hstep
      _ ≤ (1 - (1 / 80000 : ℝ)) * ((1 - (1 / 80000 : ℝ)) ^ k * Real.log 3) :=
          mul_le_mul_of_nonneg_left ih hq_nn
      _ = (1 - (1 / 80000 : ℝ)) ^ (k + 1) * Real.log 3 := by rw [pow_succ']; ring

private lemma contraction_base_le_twenty_rpow :
    (1 - (1 / 80000 : ℝ)) ≤ (20 : ℝ) ^ (-(1 / 250000 : ℝ)) := by
  have hq_pos : (0 : ℝ) < 1 - (1 / 80000 : ℝ) := by norm_num
  have hlog_q : Real.log (1 - (1 / 80000 : ℝ)) ≤ -(1 / 80000 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hq_pos
    linarith
  have hlog20_lt : Real.log 20 < 3 := by
    have hexp1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h20_lt : (20 : ℝ) < (Real.exp 1) ^ 3 := by
      have hpow : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by
        exact pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      have h20 : (20 : ℝ) < (2.718 : ℝ) ^ 3 := by norm_num
      linarith
    have hexp3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp3] at h20_lt
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h20_lt
  have hlog_cmp : Real.log (1 - (1 / 80000 : ℝ)) ≤ -(1 / 250000 : ℝ) * Real.log 20 := by
    linarith
  have hexp_cmp := Real.exp_le_exp.mpr hlog_cmp
  rw [Real.exp_log hq_pos] at hexp_cmp
  have hrpow : (20 : ℝ) ^ (-(1 / 250000 : ℝ)) = Real.exp (Real.log 20 * (-(1 / 250000 : ℝ))) :=
    Real.rpow_def_of_pos (by norm_num) _
  rw [hrpow, mul_comm]
  exact hexp_cmp

theorem topTritDeficit_stationary_power_decay :
    ∃ C_D : ℝ, 0 < C_D ∧
      ∀ s : ℕ, topTritDeficit s (stationarySyracuseMeasure (s + 1)) ≤
        C_D * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ)) := by
  let α : ℝ := 1 / 250000
  let C_D : ℝ := Real.log 3 * (13200 : ℝ) ^ α
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hCD_pos : 0 < C_D := mul_pos hlog3_pos (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨C_D, hCD_pos, fun s => ?_⟩
  have hα_nn : 0 ≤ α := by dsimp [α]; norm_num
  have hnegα : -(1 / 250000 : ℝ) ≤ 0 := by norm_num
  have hpi := stationarySyracuseMeasure_prob (s + 1)
  have hle_log3 := topTritDeficit_le_log_three s hpi.1
  by_cases hs : s < 660
  · have hs1 : ((s + 1 : ℕ) : ℝ) ≤ 13200 := by
      exact_mod_cast (by omega : s + 1 ≤ 13200)
    have hpow_le : (13200 : ℝ) ^ (-α) ≤ ((s + 1 : ℕ) : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hs1 hnegα
    have hmul1 : (13200 : ℝ) ^ α * (13200 : ℝ) ^ (-α) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    calc topTritDeficit s (stationarySyracuseMeasure (s + 1))
        ≤ Real.log 3 := hle_log3
      _ = C_D * (13200 : ℝ) ^ (-α) := by dsimp [C_D]; rw [mul_assoc, hmul1, mul_one]
      _ ≤ C_D * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le hCD_pos.le
  · have hs_ge : 660 ≤ s := by omega
    let r : ℕ := Nat.log 20 (s / 660)
    have hq_pos : 1 ≤ s / 660 := by omega
    have hr_lo : 20 ^ r ≤ s / 660 := Nat.pow_log_le_self 20 (by omega)
    have hr_hi : s / 660 < 20 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) (s / 660)
    have hbase_le : 660 * 20 ^ r ≤ s := by
      have : 660 * 20 ^ r ≤ 660 * (s / 660) := Nat.mul_le_mul_left 660 hr_lo
      have hdiv : 660 * (s / 660) ≤ s := Nat.mul_div_le s 660
      omega
    have hs1_le : s + 1 ≤ 13200 * 20 ^ r := by
      have hdiv_lt : s < 660 * (s / 660 + 1) := by omega
      have hmul_hi : 660 * (s / 660 + 1) ≤ 660 * 20 ^ (r + 1) := Nat.mul_le_mul_left 660 hr_hi
      have hpow_hi : 660 * 20 ^ (r + 1) = 13200 * 20 ^ r := by ring
      omega
    have hanti := topTritDeficit_stationary_antitone hbase_le
    have hgeom := topTritDeficit_stationary_geom_bound r
    have hq_nn : (0 : ℝ) ≤ 1 - (1 / 80000 : ℝ) := by norm_num
    have hpow_base : (1 - (1 / 80000 : ℝ)) ^ r ≤ ((20 : ℝ) ^ (-α)) ^ r :=
      pow_le_pow_left₀ hq_nn contraction_base_le_twenty_rpow r
    have h20r : ((20 : ℝ) ^ (-α)) ^ r = ((20 ^ r : ℕ) : ℝ) ^ (-α) := by
      rw [← Real.rpow_natCast ((20 : ℝ) ^ (-α)) r, ← Real.rpow_mul (by norm_num)]
      rw [show ((20 ^ r : ℕ) : ℝ) = (20 : ℝ) ^ r by push_cast; rfl]
      rw [← Real.rpow_natCast (20 : ℝ) r, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hs1_real : ((s + 1 : ℕ) : ℝ) ≤ 13200 * ((20 ^ r : ℕ) : ℝ) := by
      exact_mod_cast hs1_le
    have h20_pos : (0 : ℝ) < ((20 ^ r : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_pos (by norm_num : 0 < 20)
    have hpow_flip : (13200 * ((20 ^ r : ℕ) : ℝ)) ^ (-α) ≤ ((s + 1 : ℕ) : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hs1_real hnegα
    have hmul_rpow : (13200 * ((20 ^ r : ℕ) : ℝ)) ^ (-α) =
        (13200 : ℝ) ^ (-α) * ((20 ^ r : ℕ) : ℝ) ^ (-α) :=
      Real.mul_rpow (by norm_num) h20_pos.le
    have hmul1 : (13200 : ℝ) ^ α * (13200 : ℝ) ^ (-α) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    have h20r_le : ((20 ^ r : ℕ) : ℝ) ^ (-α) ≤ (13200 : ℝ) ^ α * ((s + 1 : ℕ) : ℝ) ^ (-α) := by
      calc ((20 ^ r : ℕ) : ℝ) ^ (-α)
          = (13200 : ℝ) ^ α * ((13200 : ℝ) ^ (-α) * ((20 ^ r : ℕ) : ℝ) ^ (-α)) := by
              rw [← mul_assoc, hmul1, one_mul]
        _ = (13200 : ℝ) ^ α * (13200 * ((20 ^ r : ℕ) : ℝ)) ^ (-α) := by rw [hmul_rpow]
        _ ≤ (13200 : ℝ) ^ α * ((s + 1 : ℕ) : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_left hpow_flip (by positivity)
    calc topTritDeficit s (stationarySyracuseMeasure (s + 1))
        ≤ topTritDeficit (660 * 20 ^ r) (stationarySyracuseMeasure (660 * 20 ^ r + 1)) := hanti
      _ ≤ (1 - (1 / 80000 : ℝ)) ^ r * Real.log 3 := hgeom
      _ ≤ ((20 ^ r : ℕ) : ℝ) ^ (-α) * Real.log 3 := by
          rw [← h20r]
          exact mul_le_mul_of_nonneg_right hpow_base hlog3_pos.le
      _ ≤ ((13200 : ℝ) ^ α * ((s + 1 : ℕ) : ℝ) ^ (-α)) * Real.log 3 :=
          mul_le_mul_of_nonneg_right h20r_le hlog3_pos.le
      _ = C_D * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ)) := by dsimp [C_D, α]; ring

/-! ## 2. Sublinear `syrUniformKL` Growth via Telescoping & MVT -/

private lemma syrUniformKL_zero_eq_zero (p : ZMod (3 ^ 0) → ℝ)
    (hp_sum : ∑ x : ZMod (3 ^ 0), p x = 1) : syrUniformKL 0 p = 0 := by
  have : NeZero (3 ^ 0) := ⟨by norm_num⟩
  unfold syrUniformKL
  have hx0 : ∀ x : ZMod (3 ^ 0), x = 0 := fun x => by
    apply ZMod.val_injective
    have hx : x.val < 1 := (ZMod.val_lt x).trans_eq (pow_zero 3)
    rw [ZMod.val_zero]
    omega
  have hp0 : p 0 = 1 := by
    have hsum : ∑ x : ZMod (3 ^ 0), p x = p 0 := by
      exact Finset.sum_eq_single 0 (fun b _ hb => absurd (hx0 b) hb) (fun h => absurd (Finset.mem_univ 0) h)
    linarith
  rw [Finset.sum_eq_single 0 (fun b _ hb => absurd (hx0 b) hb) (fun h => absurd (Finset.mem_univ 0) h)]
  simp [hp0]

private lemma syrUniformKL_stationary_eq_sum_deficit (s : ℕ) (hs : 1 ≤ s) :
    syrUniformKL s (stationarySyracuseMeasure s) =
      ∑ k ∈ Finset.range s, topTritDeficit k (stationarySyracuseMeasure (k + 1)) := by
  induction s with
  | zero => omega
  | succ r ih =>
    have hpi := stationarySyracuseMeasure_prob (r + 1)
    have hsub := topTritDeficit_eq_syrUniformKL_sub r hpi.2
    rw [Finset.sum_range_succ]
    by_cases hr0 : r = 0
    · subst hr0
      have h0 : syrUniformKL 0 (marginal3 1 0 (Nat.le_succ 0) (stationarySyracuseMeasure 1)) = 0 :=
        syrUniformKL_zero_eq_zero _ (marginal3_sum_eq_one_of_prob (Nat.le_succ 0) hpi.2)
      rw [h0, sub_zero] at hsub
      simp [hsub]
    · have hr1 : 1 ≤ r := by omega
      rw [stationarySyracuseMeasure_projective_consistency.1 r hr1] at hsub
      rw [← ih hr1]
      linarith

private lemma nat_rpow_neg_alpha_step_mvt (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ)) ≤
      (250000 / 249999 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (249999 / 250000 : ℝ) -
        (k : ℝ) ^ (249999 / 250000 : ℝ)) := by
  let β : ℝ := 249999 / 250000
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow]
    have hzero : (0 : ℝ) ^ (249999 / 250000 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [hzero]
    norm_num
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_lt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    have hcont : ContinuousOn (fun x : ℝ => x ^ β) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      refine ContinuousOn.rpow_const continuousOn_id fun x hx => ?_
      left; exact (lt_of_lt_of_le hk_pos hx.1).ne'
    have hderiv : ∀ x ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ => x ^ β) (β * x ^ (β - 1)) x := fun x hx =>
      Real.hasDerivAt_rpow_const (Or.inl (lt_trans hk_pos hx.1).ne')
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ β)
      (fun x => β * x ^ (β - 1)) hk1_lt hcont hderiv
    have hsub_one : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by
      push_cast; ring
    rw [hsub_one, div_one] at hξ_eq
    have hβ_sub : β - 1 = -(1 / 250000 : ℝ) := by dsimp [β]; norm_num
    rw [hβ_sub] at hξ_eq
    have hξ_pos : 0 < ξ := lt_trans hk_pos hξ_mem.1
    have hflip : ((k + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ)) ≤ ξ ^ (-(1 / 250000 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos hξ_mem.2.le (by norm_num)
    have hmul : β * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ)) ≤
        ((k + 1 : ℕ) : ℝ) ^ β - (k : ℝ) ^ β := by
      calc β * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ))
          ≤ β * ξ ^ (-(1 / 250000 : ℝ)) := mul_le_mul_of_nonneg_left hflip (by dsimp [β]; norm_num)
        _ = ((k + 1 : ℕ) : ℝ) ^ β - (k : ℝ) ^ β := hξ_eq
    have hinv : (0 : ℝ) ≤ 250000 / 249999 := by norm_num
    calc ((k + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ))
        = (250000 / 249999 : ℝ) * (β * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ))) := by
            dsimp [β]; ring
      _ ≤ (250000 / 249999 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ β - (k : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_left hmul hinv

private lemma sum_range_rpow_neg_alpha (s : ℕ) :
    ∑ k ∈ Finset.range s, ((k + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ)) ≤
      (250000 / 249999 : ℝ) * (s : ℝ) ^ (249999 / 250000 : ℝ) := by
  calc ∑ k ∈ Finset.range s, ((k + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ))
      ≤ ∑ k ∈ Finset.range s, (250000 / 249999 : ℝ) *
          (((k + 1 : ℕ) : ℝ) ^ (249999 / 250000 : ℝ) - (k : ℝ) ^ (249999 / 250000 : ℝ)) :=
        Finset.sum_le_sum fun k _ => nat_rpow_neg_alpha_step_mvt k
    _ = (250000 / 249999 : ℝ) * ∑ k ∈ Finset.range s,
          (((k + 1 : ℕ) : ℝ) ^ (249999 / 250000 : ℝ) - (k : ℝ) ^ (249999 / 250000 : ℝ)) := by
        rw [← Finset.mul_sum]
    _ = (250000 / 249999 : ℝ) * ((s : ℝ) ^ (249999 / 250000 : ℝ) - (0 : ℝ) ^ (249999 / 250000 : ℝ)) := by
        congr 1
        exact Finset.sum_range_sub (fun k : ℕ => (k : ℝ) ^ (249999 / 250000 : ℝ)) s
    _ = (250000 / 249999 : ℝ) * (s : ℝ) ^ (249999 / 250000 : ℝ) := by
        rw [Real.zero_rpow (by norm_num), sub_zero]

/-! ## 3. Principal Declaration #216 & Track A6 Twisted Projective Upgrade -/

/-- **Principal Declaration #216 (`projective_liftDiff_multiscale_pair_gain`):**
Unconditional power-law projective flattening of `stationarySyracuseMeasure`:
1. `topTritDeficit s π_{s+1} ≤ C_D * (s + 1)^(-1 / 250000)` for all `s`,
2. `‖liftDiffC (syrTwistedDist · 0)‖_{ℓ^1} ≤ C_L1 * (s + 1)^(-1 / 500000)` for `1 ≤ s`,
3. `syrUniformKL s π_s ≤ C_KL * s^(249999 / 250000)` for `1 ≤ s`. -/
theorem projective_liftDiff_multiscale_pair_gain :
    ∃ C_D C_L1 C_KL : ℝ, 0 < C_D ∧ 0 < C_L1 ∧ 0 < C_KL ∧
      (∀ s : ℕ, topTritDeficit s (stationarySyracuseMeasure (s + 1)) ≤
        C_D * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ))) ∧
      (∀ s : ℕ, 1 ≤ s →
        ∑ w : ZMod (3 ^ (s + 1)),
          ‖syrTwistedDist (s + 1) 0 w -
            (1 / 3 : ℂ) * syrTwistedDist s 0 (projMod3Pow (s + 1) s (Nat.le_succ s) w)‖ ≤
          C_L1 * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 500000 : ℝ))) ∧
      (∀ s : ℕ, 1 ≤ s →
        syrUniformKL s (stationarySyracuseMeasure s) ≤
          C_KL * (s : ℝ) ^ (249999 / 250000 : ℝ)) := by
  obtain ⟨C_D, hCD_pos, hD_bd⟩ := topTritDeficit_stationary_power_decay
  let C_L1 : ℝ := Real.sqrt (6 * C_D)
  let C_KL : ℝ := C_D * (250000 / 249999 : ℝ)
  have hCL1_pos : 0 < C_L1 := Real.sqrt_pos.mpr (by positivity)
  have hCKL_pos : 0 < C_KL := by dsimp [C_KL]; positivity
  refine ⟨C_D, C_L1, C_KL, hCD_pos, hCL1_pos, hCKL_pos, hD_bd, ?_, ?_⟩
  · intro s hs
    have := base_neZero_three_pow s
    have := base_neZero_three_pow (s + 1)
    have hpi := stationarySyracuseMeasure_prob (s + 1)
    have hl1 := liftDiff_l1_le_sqrt_six_topTritDeficit s hpi.1 hpi.2
    rw [stationarySyracuseMeasure_projective_consistency.1 s hs] at hl1
    have hnorm : ∀ w : ZMod (3 ^ (s + 1)),
        ‖syrTwistedDist (s + 1) 0 w -
          (1 / 3 : ℂ) * syrTwistedDist s 0 (projMod3Pow (s + 1) s (Nat.le_succ s) w)‖ =
        |stationarySyracuseMeasure (s + 1) w -
          (1 / 3 : ℝ) * stationarySyracuseMeasure s (projMod3Pow (s + 1) s (Nat.le_succ s) w)| :=
      fun w => by
        rw [syrTwistedDist_zero_eq_stationarySyracuseMeasure (s + 1) (by omega) w,
          syrTwistedDist_zero_eq_stationarySyracuseMeasure s hs]
        have hcast : ((stationarySyracuseMeasure (s + 1) w : ℝ) : ℂ) -
            (1 / 3 : ℂ) * ((stationarySyracuseMeasure s (projMod3Pow (s + 1) s (Nat.le_succ s) w) : ℝ) : ℂ) =
            ((stationarySyracuseMeasure (s + 1) w -
              (1 / 3 : ℝ) * stationarySyracuseMeasure s (projMod3Pow (s + 1) s (Nat.le_succ s) w) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [hnorm]
    have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
    have hsqrt_rpow : Real.sqrt (6 * C_D * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ))) =
        C_L1 * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 500000 : ℝ)) := by
      have h2 : Real.sqrt (((s + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ))) =
          ((s + 1 : ℕ) : ℝ) ^ (-(1 / 500000 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs1_pos.le]
        congr 1; norm_num
      rw [Real.sqrt_mul (by positivity), h2]
    calc ∑ w : ZMod (3 ^ (s + 1)),
          |stationarySyracuseMeasure (s + 1) w -
            (1 / 3 : ℝ) * stationarySyracuseMeasure s (projMod3Pow (s + 1) s (Nat.le_succ s) w)|
        ≤ Real.sqrt (6 * topTritDeficit s (stationarySyracuseMeasure (s + 1))) := hl1
      _ ≤ Real.sqrt (6 * (C_D * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ)))) := by
          exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hD_bd s) (by norm_num))
      _ = C_L1 * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 500000 : ℝ)) := by
          rw [← mul_assoc]; exact hsqrt_rpow
  · intro s hs
    rw [syrUniformKL_stationary_eq_sum_deficit s hs]
    calc ∑ k ∈ Finset.range s, topTritDeficit k (stationarySyracuseMeasure (k + 1))
        ≤ ∑ k ∈ Finset.range s, C_D * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ)) :=
          Finset.sum_le_sum fun k _ => hD_bd k
      _ = C_D * ∑ k ∈ Finset.range s, ((k + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ C_D * ((250000 / 249999 : ℝ) * (s : ℝ) ^ (249999 / 250000 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_range_rpow_neg_alpha s) hCD_pos.le
      _ = C_KL * (s : ℝ) ^ (249999 / 250000 : ℝ) := by dsimp [C_KL]; ring

/-- Track A6 unified theorem coupling unconditional `#216` projective decay with the
conditional twisted Fourier and critical-`L^2` upgrades (`TwistedSection6StepDecay`,
`CriticalL2SubpolyEndpoint`). -/
theorem track_a6_twisted_projective_decay_upgrade :
    (∃ C_D C_L1 C_KL : ℝ, 0 < C_D ∧ 0 < C_L1 ∧ 0 < C_KL ∧
      (∀ s : ℕ, topTritDeficit s (stationarySyracuseMeasure (s + 1)) ≤
        C_D * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ))) ∧
      (∀ s : ℕ, 1 ≤ s →
        ∑ w : ZMod (3 ^ (s + 1)),
          ‖syrTwistedDist (s + 1) 0 w -
            (1 / 3 : ℂ) * syrTwistedDist s 0 (projMod3Pow (s + 1) s (Nat.le_succ s) w)‖ ≤
          C_L1 * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 500000 : ℝ))) ∧
      (∀ s : ℕ, 1 ≤ s →
        syrUniformKL s (stationarySyracuseMeasure s) ≤
          C_KL * (s : ℝ) ^ (249999 / 250000 : ℝ))) ∧
    (AllLevelTwistedFourierDecay →
      (∃ C_step : ℝ, 0 < C_step ∧ ∀ (θ : ℝ) (j : ℕ),
        ∑ w : ZMod (3 ^ (j + 1)),
          ‖syrTwistedDist (j + 1) θ w -
            (1 / 3 : ℂ) * twistedStepChar θ *
              syrTwistedDist j θ (projMod3Pow (j + 1) j (Nat.le_succ j) w)‖ ≤
          C_step / (((j + 1 : ℕ) : ℝ) ^ 2)) ∧
      (∃ C_reg : ℝ, 0 < C_reg ∧
        ∀ s : ℕ, 1 ≤ s → syrUniformKL s (stationarySyracuseMeasure s) ≤ C_reg)) ∧
    (DoubleExpTwistedFourierDecay →
      ∃ C_0 C_1 : ℝ, 0 < C_0 ∧ 0 < C_1 ∧
        ∀ (f : ℕ → ℝ) (δ ε : ℝ), 0 < δ → δ ≤ 1 → 0 < ε →
          (∀ᶠ N in Filter.atTop, logDensityAt (collatzExceptionalSet (monoNatEnvelope f)) N ≤ δ) →
          ∀ᶠ K in Filter.atTop, dyadicShellDensity (collatzExceptionalSet f) K ≤
            C_0 * δ ^ (1 / 2 : ℝ) *
              Real.exp (C_1 * Real.log (2 + δ⁻¹) / Real.log (2 + Real.log (2 + δ⁻¹))) + ε) :=
  ⟨projective_liftDiff_multiscale_pair_gain,
    fun hdec => ⟨twisted_liftDiffC_l1_inv_sq_decay hdec, kl_regularity_of_twisted_fourier_decay hdec⟩,
    fun hdec2 => critical_l2_subpoly_asymptotic_shell_density_bound hdec2⟩

end

end PostTaoBridge.ProjectiveLiftMultiScaleDecayBridge

/- APAF Bioinformatics | ProjectiveLiftMultiScaleDecayBridge.lean | Approved | 2026-12-13 -/
