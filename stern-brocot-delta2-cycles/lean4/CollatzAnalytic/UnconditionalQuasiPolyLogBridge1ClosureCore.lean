/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdaptiveMoatScheduleAndQuasiPolyLogBase

/-!
# Unconditional Quasi-Polylogarithmic Bridge 1 Closure (`Campaign 50`, Track 50A)

Combines `AdaptiveMoatScheduleAndQuasiPolyLogBase` (`aQuasi`, `unconditional_adaptive_moat_kstep_contraction`)
with `HarmonicMeanderSupermartingaleBridge1Core`, `ThreeBlockSwapFourierCore`,
`WassersteinAntipodalCore`, and `WassersteinPrependingContraction` to prove the 100%
unconditional quasi-polylogarithmic closure theorem (`unconditional_quasi_polylog_bridge1_closure`):

- `a_quasi L → ∞` with `3 ^ a_quasi L` dominating `(log L)^A` for every `A`,
- `swap3Avg L ξ ≤ C_tv * exp(-c_tv * log L / log(log L))` on `0 < circDist L ξ < 3^(4 * a_quasi L)`,
- `cellTV (a_quasi L) L (ballotProbH 1 1 L) ≤ C_tv * exp(-c_tv * log L / log(log L))`,
- `w1Dist L (ballotProbH 1 1 L) ≤ C_tv * exp(-c_tv * log L / log(log L))`,
- Post-Meander shell sparsity `(C'' * exp(-η * log K / log(log K)) / (K * √K)) * 2^(H₂(log₃ 2) K)`.
-/

namespace CollatzAnalytic.UnconditionalQuasiPolyLogBridge1ClosureCore

open scoped BigOperators Classical
open Real Filter
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.SwapGridConstantZCore CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.ThreeBlockSwapFourierCore CollatzAnalytic.WassersteinAntipodalCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise CollatzAnalytic.SharpEntropyValleyAndCarryModes
open CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound
open CollatzAnalytic.WassersteinPrependingContraction
open CollatzAnalytic.QuarterSplitMeanderAndSublinearBridge1Core
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.HarmonicMeanderSupermartingaleBridge1Core
open CollatzAnalytic.BallotConeBoxLockAndDeterministicV3ExhaustionBase
open CollatzAnalytic.UpwardV3HarmonicMoatContractionCore
open CollatzAnalytic.GeometricBlockUnconditionalBridge1Core
open CollatzAnalytic.UpwardV3HarmonicMoatAndEarlyWindowBridge1Core
open CollatzAnalytic.UnconditionalThreeAdicTwoLogLinearHeightCore
open CollatzAnalytic.AdaptiveMoatScheduleAndQuasiPolyLogBase

/-! ## 1. Arithmetic Decay & Window-Fitting Helpers -/

private lemma linear_128_le_two_pow_div4 : ∀ x : ℕ, 72 ≤ x → 24 * (128 * x + 11) ≤ 2 ^ (x / 4) := by
  intro x hx
  have h18 : 18 ≤ x / 4 := by omega
  have hlin : 24 * (128 * x + 11) ≤ 3072 * (4 * (x / 4) + 4) := by omega
  have hstep : ∀ y : ℕ, 18 ≤ y → 3072 * (4 * y + 4) ≤ 2 ^ y := by
    intro y hy
    induction y, hy using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
        have hinc : 3072 * (4 * (k + 1) + 4) ≤ 2 * (3072 * (4 * k + 4)) := by omega
        calc 3072 * (4 * (k + 1) + 4) ≤ 2 * (3072 * (4 * k + 4)) := hinc
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by rw [pow_succ']
  exact hlin.trans (hstep (x / 4) h18)

private lemma burnin_coeff_mul_decay (n : ℕ) :
    ((3 * (128 * n + 10) + 2 : ℕ) : ℝ) * (91 / 100 : ℝ) ^ (128 * n + 10) ≤
      32 * (1 / 3 : ℝ) ^ (5 * n) := by
  have h91_8 : (91 / 100 : ℝ) ^ 8 ≤ (1 / 2 : ℝ) := by norm_num
  have h91_64 : (91 / 100 : ℝ) ^ 64 ≤ (1 / 3 : ℝ) ^ 5 := calc
    (91 / 100 : ℝ) ^ 64 = ((91 / 100 : ℝ) ^ 8) ^ 8 := by ring
    _ ≤ (1 / 2 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) h91_8 8
    _ ≤ (1 / 3 : ℝ) ^ 5 := by norm_num
  have h91_pow : (91 / 100 : ℝ) ^ (128 * n + 10) ≤
      (1 / 2 : ℝ) ^ (8 * n) * (1 / 3 : ℝ) ^ (5 * n) := by
    have hsplit : (91 / 100 : ℝ) ^ (128 * n + 10) =
        ((91 / 100 : ℝ) ^ 8) ^ (8 * n) * ((91 / 100 : ℝ) ^ 64) ^ n * (91 / 100 : ℝ) ^ 10 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1; ring
    rw [hsplit]
    have h1 : ((91 / 100 : ℝ) ^ 8) ^ (8 * n) ≤ (1 / 2 : ℝ) ^ (8 * n) :=
      pow_le_pow_left₀ (by positivity) h91_8 (8 * n)
    have h2 : ((91 / 100 : ℝ) ^ 64) ^ n ≤ (1 / 3 : ℝ) ^ (5 * n) :=
      (pow_le_pow_left₀ (by positivity) h91_64 n).trans_eq (by rw [pow_mul])
    have h3 : (91 / 100 : ℝ) ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    calc _ ≤ ((1 / 2 : ℝ) ^ (8 * n) * (1 / 3 : ℝ) ^ (5 * n)) * 1 :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ (8 * n) * (1 / 3 : ℝ) ^ (5 * n) := mul_one _
  have hnat_all : ∀ k : ℕ, 3 * (128 * k + 10) + 2 ≤ 32 * 256 ^ k := fun k => by
    induction k with
    | zero => decide
    | succ m ihm =>
        have hstep : 3 * (128 * (m + 1) + 10) + 2 ≤ 256 * (3 * (128 * m + 10) + 2) := by omega
        calc 3 * (128 * (m + 1) + 10) + 2 ≤ 256 * (3 * (128 * m + 10) + 2) := hstep
          _ ≤ 256 * (32 * 256 ^ m) := Nat.mul_le_mul_left 256 ihm
          _ = 32 * 256 ^ (m + 1) := by rw [pow_succ']; ring
  have hnat : 3 * (128 * n + 10) + 2 ≤ 32 * 256 ^ n := hnat_all n
  have hlin_bd : ((3 * (128 * n + 10) + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (8 * n) ≤ 32 := by
    have hR : ((3 * (128 * n + 10) + 2 : ℕ) : ℝ) ≤ 32 * (256 : ℝ) ^ n := by exact_mod_cast hnat
    have h256 : (1 / 2 : ℝ) ^ (8 * n) = ((256 : ℝ) ^ n)⁻¹ := by
      rw [pow_mul, show (1 / 2 : ℝ) ^ 8 = (256 : ℝ)⁻¹ by norm_num, ← inv_pow]
    calc ((3 * (128 * n + 10) + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (8 * n)
        ≤ (32 * (256 : ℝ) ^ n) * ((256 : ℝ) ^ n)⁻¹ := by
          rw [← h256]; exact mul_le_mul_of_nonneg_right hR (by positivity)
      _ = 32 := by field_simp [pow_ne_zero n (by norm_num : (256 : ℝ) ≠ 0)]
  calc ((3 * (128 * n + 10) + 2 : ℕ) : ℝ) * (91 / 100 : ℝ) ^ (128 * n + 10)
      ≤ ((3 * (128 * n + 10) + 2 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (8 * n) * (1 / 3 : ℝ) ^ (5 * n)) :=
        mul_le_mul_of_nonneg_left h91_pow (Nat.cast_nonneg _)
    _ = (((3 * (128 * n + 10) + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (8 * n)) * (1 / 3 : ℝ) ^ (5 * n) := by ring
    _ ≤ 32 * (1 / 3 : ℝ) ^ (5 * n) := mul_le_mul_of_nonneg_right hlin_bd (by positivity)

private lemma block_contraction_le_three_pow (n : ℕ) :
    (1 - 1 / 30375000 : ℝ) ^ (303750000 * n) ≤ (1 / 3 : ℝ) ^ (5 * n) := by
  have h1 : (1 - 1 / 30375000 : ℝ) ^ 303750000 ≤ Real.exp (-10) := by
    have hle_exp : (1 - 1 / 30375000 : ℝ) ≤ Real.exp (-1 / 30375000 : ℝ) := by
      linarith only [Real.add_one_le_exp (-1 / 30375000 : ℝ)]
    have hstep := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 - 1 / 30375000 : ℝ)) hle_exp 303750000
    have hexp_eq : (Real.exp (-1 / 30375000 : ℝ)) ^ 303750000 = Real.exp (-10) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    exact hstep.trans_eq hexp_eq
  have h35_exp : (3 : ℝ) ^ 5 ≤ Real.exp 10 := by
    have hgt : (27 / 10 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
    have h6 : (3 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 6 := calc
      (3 : ℝ) ^ 5 = 243 := by norm_num
      _ ≤ (27 / 10 : ℝ) ^ 6 := by norm_num
      _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) hgt 6
    have he6 : (Real.exp 1) ^ 6 = Real.exp 6 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    exact h6.trans (he6.le.trans (Real.exp_le_exp.mpr (by norm_num)))
  have hexp_3 : Real.exp (-10) ≤ (1 / 3 : ℝ) ^ 5 := by
    rw [Real.exp_neg, show (1 / 3 : ℝ) ^ 5 = ((3 : ℝ) ^ 5)⁻¹ by ring]
    exact inv_anti₀ (by positivity) h35_exp
  have hbase : (1 - 1 / 30375000 : ℝ) ^ 303750000 ≤ (1 / 3 : ℝ) ^ 5 := h1.trans hexp_3
  rw [pow_mul, pow_mul]
  exact pow_le_pow_left₀ (by positivity) hbase n

private lemma adaptOffset_fit_div24 {C₃ : ℕ} (hC3 : 1 ≤ C₃) :
    ∃ L₂ : ℕ, 2 ^ 72 ≤ L₂ ∧ ∀ L : ℕ, L₂ ≤ L →
      let a_q := aQuasi C₃ L
      let r₀ := 128 * a_q + 10
      let K_blk := 303750000 * a_q
      let W_fn := fun r => 6 * C₃ * r * (Nat.log 2 L + 2) ^ 2
      24 * (adaptOffset W_fn r₀ K_blk + 1) ≤ L ∧ 1 ≤ a_q ∧ 16 * a_q < L := by
  obtain ⟨L_a1, hLa1⟩ := (tendsto_atTop_atTop.mp (aQuasi_lower_and_tendsto C₃).2) 1
  refine ⟨max L_a1 (2 ^ 72), le_max_right _ _, fun L hL => ?_⟩
  have hL64 : 2 ^ 72 ≤ L := le_trans (le_max_right _ _) hL
  have ha1 : 1 ≤ aQuasi C₃ L := hLa1 L (le_trans (le_max_left _ _) hL)
  have hlog2L_64 : 72 ≤ Nat.log 2 L := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hL64
  set a_q := aQuasi C₃ L
  set r₀ := 128 * a_q + 10
  set K_blk := 303750000 * a_q
  set W_fn := fun r => 6 * C₃ * r * (Nat.log 2 L + 2) ^ 2
  set B := 6 * C₃ * (Nat.log 2 L + 2) ^ 2 + 4
  have hW_bd : ∀ r : ℕ, W_fn r + 4 ≤ B * (r + 1) := fun r => by
    have hmul : W_fn r ≤ 6 * C₃ * (Nat.log 2 L + 2) ^ 2 * (r + 1) := by
      dsimp only [W_fn]
      calc 6 * C₃ * r * (Nat.log 2 L + 2) ^ 2
          = 6 * C₃ * (Nat.log 2 L + 2) ^ 2 * r := by ring
        _ ≤ 6 * C₃ * (Nat.log 2 L + 2) ^ 2 * (r + 1) := Nat.mul_le_mul_left _ (Nat.le_succ r)
    calc W_fn r + 4 ≤ 6 * C₃ * (Nat.log 2 L + 2) ^ 2 * (r + 1) + 4 := Nat.add_le_add_right hmul 4
      _ ≤ 6 * C₃ * (Nat.log 2 L + 2) ^ 2 * (r + 1) + 4 * (r + 1) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right 4 (Nat.succ_pos r)) _
      _ = B * (r + 1) := by dsimp only [B]; ring
  have hpow_ub := @adaptOffset_pow_ub W_fn B r₀ hW_bd K_blk
  set b₀ := Nat.log 2 (7 * C₃) + 1
  set S_ll := Nat.log 2 (Nat.log 2 L + 2) + 1
  have hB1_le : B + 1 ≤ 2 ^ (b₀ + 2 * S_ll) := by
    have h5_le : 5 ≤ C₃ * (Nat.log 2 L + 2) ^ 2 := by
      have hsq : 16 ≤ (Nat.log 2 L + 2) ^ 2 := by nlinarith only [hlog2L_64]
      exact le_trans (by omega : 5 ≤ 16) (Nat.mul_le_mul hC3 hsq)
    have hB_7 : B + 1 ≤ 7 * C₃ * (Nat.log 2 L + 2) ^ 2 := by
      set X := C₃ * (Nat.log 2 L + 2) ^ 2
      have hBX : B + 1 = 6 * X + 5 := by dsimp [B, X]; ring
      have h5X : 5 ≤ X := h5_le
      have h7X : 7 * C₃ * (Nat.log 2 L + 2) ^ 2 = 7 * X := by dsimp [X]; ring
      omega
    have h7_lt : 7 * C₃ < 2 ^ b₀ := Nat.lt_pow_succ_log_self (by decide) _
    have hs_lt : Nat.log 2 L + 2 < 2 ^ S_ll := Nat.lt_pow_succ_log_self (by decide) _
    calc B + 1 ≤ (7 * C₃) * (Nat.log 2 L + 2) ^ 2 := hB_7
      _ ≤ 2 ^ b₀ * (2 ^ S_ll) ^ 2 := Nat.mul_le_mul h7_lt.le (Nat.pow_le_pow_left hs_lt.le 2)
      _ = 2 ^ (b₀ + 2 * S_ll) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hexp_le : K_blk * (b₀ + 2 * S_ll) ≤ Nat.log 2 L / 4 := by
    have hb_Sll : b₀ + 2 * S_ll ≤ (Nat.log 2 (7 * C₃) + 12) * S_ll := by
      have h1 : 1 ≤ S_ll := by dsimp [S_ll]; omega
      nlinarith only [h1, show b₀ = Nat.log 2 (7 * C₃) + 1 from rfl]
    have ha_mul : a_q * (cSchedQuasi C₃ * S_ll) ≤ Nat.log 2 L := Nat.div_mul_le_self _ _
    have h4K : 4 * (K_blk * (b₀ + 2 * S_ll)) ≤ Nat.log 2 L := by
      calc 4 * (K_blk * (b₀ + 2 * S_ll))
          = 4 * (303750000 * a_q * (b₀ + 2 * S_ll)) := rfl
        _ ≤ 4 * (303750000 * a_q * ((Nat.log 2 (7 * C₃) + 12) * S_ll)) := by gcongr
        _ = a_q * (cSchedQuasi C₃ * S_ll) := by rw [cSchedQuasi_eq]; ring
        _ ≤ Nat.log 2 L := ha_mul
    omega
  have haq_le_log : a_q ≤ Nat.log 2 L := Nat.div_le_self _ _
  have h16a : 16 * a_q < L := by
    have hlin := linear_128_le_two_pow_div4 (Nat.log 2 L) hlog2L_64
    have hp_le : 2 ^ (Nat.log 2 L / 4) ≤ 2 ^ Nat.log 2 L := Nat.pow_le_pow_right (by decide) (by omega)
    have hp_L : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
    omega
  have hr0_24 : 24 * (r₀ + 1) ≤ 2 ^ (Nat.log 2 L / 4) :=
    (by omega : 24 * (r₀ + 1) ≤ 24 * (128 * Nat.log 2 L + 11)).trans (linear_128_le_two_pow_div4 _ hlog2L_64)
  have hBK_pow : (B + 1) ^ K_blk ≤ 2 ^ (Nat.log 2 L / 4) := calc
    (B + 1) ^ K_blk ≤ (2 ^ (b₀ + 2 * S_ll)) ^ K_blk := Nat.pow_le_pow_left hB1_le K_blk
    _ = 2 ^ ((b₀ + 2 * S_ll) * K_blk) := by rw [← pow_mul]
    _ = 2 ^ (K_blk * (b₀ + 2 * S_ll)) := by rw [mul_comm]
    _ ≤ 2 ^ (Nat.log 2 L / 4) := Nat.pow_le_pow_right (by decide) hexp_le
  have h24_end : 24 * (adaptOffset W_fn r₀ K_blk + 1) ≤ L := calc
    24 * (adaptOffset W_fn r₀ K_blk + 1) ≤ 24 * ((B + 1) ^ K_blk * (r₀ + 1)) := Nat.mul_le_mul_left 24 hpow_ub
    _ = (B + 1) ^ K_blk * (24 * (r₀ + 1)) := by ring
    _ ≤ 2 ^ (Nat.log 2 L / 4) * 2 ^ (Nat.log 2 L / 4) := Nat.mul_le_mul hBK_pow hr0_24
    _ = 2 ^ (2 * (Nat.log 2 L / 4)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ Nat.log 2 L := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ L := Nat.pow_log_le_self 2 (by omega)
  exact ⟨h24_end, ha1, h16a⟩

private lemma real_log_quot_ge_half_sqrt {K : ℕ} (hK32 : 32 ≤ K) :
    (1 / 2 : ℝ) * Real.sqrt (Real.log (K : ℝ)) ≤ Real.log (K : ℝ) / Real.log (Real.log (K : ℝ)) ∧
    3 ≤ Real.log (K : ℝ) ∧ 1 ≤ Real.log (Real.log (K : ℝ)) := by
  have hexp3_21 : Real.exp 3 ≤ 21 := by
    have h1 : Real.exp 1 ≤ 2.72 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have h1_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    calc Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := he3
      _ ≤ 2.72 * 2.72 * 2.72 :=
          mul_le_mul (mul_le_mul h1 h1 h1_nn (by norm_num)) h1 h1_nn (by norm_num)
      _ ≤ 21 := by norm_num
  have hlog3 : 3 ≤ Real.log (K : ℝ) := by
    rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) (hexp3_21.trans (by exact_mod_cast (by omega : 21 ≤ K)))
  have hll1 : 1 ≤ Real.log (Real.log (K : ℝ)) := by
    have he1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (he1.trans hlog3)
  set u := Real.log (K : ℝ)
  have hu_pos : 0 < u := by linarith only [hlog3]
  have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hlog_u : Real.log u ≤ 2 * Real.sqrt u := by
    have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
      rw [← Real.sq_sqrt hu_pos.le, Real.log_pow]; norm_num
    have h2 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 := Real.log_le_sub_one_of_pos hs_pos
    linarith only [h1, h2]
  have hdiv : (1 / 2 : ℝ) * Real.sqrt u ≤ u / Real.log u := by
    rw [le_div_iff₀ (by linarith only [hll1])]
    calc (1 / 2 : ℝ) * Real.sqrt u * Real.log u ≤ (1 / 2 : ℝ) * Real.sqrt u * (2 * Real.sqrt u) :=
          mul_le_mul_of_nonneg_left hlog_u (by positivity)
      _ = Real.sqrt u ^ 2 := by ring
      _ = u := Real.sq_sqrt hu_pos.le
  exact ⟨hdiv, hlog3, hll1⟩

/-! ## 2. Main Unconditional Quasi-Polylogarithmic Bridge 1 Closure (`#366` Core) -/

/-- **Principal Declaration `#366` Core (`Track 50A`, 100% Unconditional):**
Breaks the polylogarithmic barrier to rate `exp(-c * log L / log(log L))` with `a_quasi L → ∞`,
closing `swap3Avg`, `cellTV`, `w1Dist`, and Post-Meander shell sparsity unconditionally. -/
theorem unconditional_quasi_polylog_bridge1_closure :
    ∃ a_quasi : ℕ → ℕ, Tendsto a_quasi atTop atTop ∧
      (∀ A : ℕ, ∃ C_A : ℝ, 0 < C_A ∧ ∃ L_A : ℕ, ∀ L : ℕ, L_A ≤ L →
        (Real.log (L : ℝ)) ^ A ≤ C_A * (3 : ℝ) ^ (a_quasi L)) ∧
      ∃ c_tv C_tv : ℝ, 0 < c_tv ∧ 0 < C_tv ∧ ∃ L₀ : ℕ, 32 ≤ L₀ ∧
        (∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < 3 ^ (4 * a_quasi L) →
          swap3Avg L ξ ≤ C_tv * Real.exp (-c_tv * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) ∧
        (∀ L : ℕ, L₀ ≤ L →
          cellTV (a_quasi L) L (ballotProbH 1 1 L) ≤
            C_tv * Real.exp (-c_tv * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) ∧
        (∀ L : ℕ, L₀ ≤ L →
          w1Dist L (ballotProbH 1 1 L) ≤
            C_tv * Real.exp (-c_tv * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) ∧
        (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 32 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
          let M : ℕ := Nat.floor ((c_tv / (8 * Real.log 2)) * (Real.log (K : ℝ) / Real.log (Real.log (K : ℝ))))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            (C'' * Real.exp (-η * Real.log (K : ℝ) / Real.log (Real.log (K : ℝ))) /
              ((K : ℝ) * Real.sqrt (K : ℝ))) *
              (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) := by
  obtain ⟨C₃, hC3, hbd3⟩ := unconditional_three_adic_two_log_linear_height_bound
  obtain ⟨⟨c_q, hcq_pos, L₁, hL1_32, hq_low⟩, hq_tend⟩ := aQuasi_lower_and_tendsto C₃
  obtain ⟨L₂, hL2_64, hfit⟩ := adaptOffset_fit_div24 hC3
  obtain ⟨C_H, hCH_pos, hswap_slice⟩ := swap3Avg_le_const_mul_harmonicSliceMass
  let a_q := aQuasi C₃
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  let L₀ : ℕ := max L₁ L₂
  have hL0_32 : 32 ≤ L₀ := le_trans hL1_32 (le_max_left _ _)
  have hL0_64 : 64 ≤ L₀ := le_trans (le_trans (by decide : 64 ≤ 2 ^ 72) hL2_64) (le_max_right _ _)
  let c_tv : ℝ := min c_q 1
  have hctv_pos : 0 < c_tv := lt_min hcq_pos one_pos
  have hexp_3a : ∀ L : ℕ, L₀ ≤ L →
      (1 / 3 : ℝ) ^ (a_q L) ≤ Real.exp (-c_tv * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
    intro L hL
    have hL_ge1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
    have hq_ge := (real_log_quot_ge_half_sqrt (le_trans hL1_32 hL_ge1)).2.2
    have hlow := hq_low L hL_ge1
    have hdiv_nn : 0 ≤ Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) := by positivity
    have hle_exp : c_tv * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ≤ (a_q L : ℝ) * Real.log 3 := calc
      c_tv * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))
          ≤ c_q * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := mul_le_mul_of_nonneg_right (min_le_left _ _) hdiv_nn
      _ ≤ (a_q L : ℝ) := hlow
      _ ≤ (a_q L : ℝ) * Real.log 3 := le_mul_of_one_le_right (Nat.cast_nonneg _) hlog3_gt1.le
    calc (1 / 3 : ℝ) ^ (a_q L) = ((3 : ℝ) ^ (a_q L))⁻¹ := by rw [one_div, inv_pow]
      _ = Real.exp (-((a_q L : ℝ) * Real.log 3)) := by
          rw [← Real.rpow_natCast 3 (a_q L), Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg]; congr 2; ring
      _ ≤ Real.exp (-c_tv * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
          apply Real.exp_le_exp.mpr
          linarith only [hle_exp, show -c_tv * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) =
            -(c_tv * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) by ring]
  have hswap_3a : ∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < 3 ^ (4 * a_q L) →
      swap3Avg L ξ ≤ (34 * C_H) * (1 / 3 : ℝ) ^ (5 * a_q L) := by
    intro L hL ξ hξ hdist
    have ⟨h24_end, ha1, h16a⟩ := hfit L (le_trans (le_max_right _ _) hL)
    have hL64 : 64 ≤ L := le_trans hL0_64 hL
    set r₀ := 128 * a_q L + 10
    set K_blk := 303750000 * a_q L
    set W_fn := fun r => 6 * C₃ * r * (Nat.log 2 L + 2) ^ 2
    set r_end := adaptOffset W_fn r₀ K_blk
    have hr_end_12 : r_end ≤ L / 12 := by omega
    have h6r_end : 6 * r_end < L := by omega
    have hr0_L3 : 3 * r₀ ≤ L := by have := adaptOffset_mono_le W_fn r₀ K_blk; omega
    have hr0_pos : 1 ≤ r₀ := by dsimp [r₀]; omega
    have hdist_2 : circDist L ξ < 2 ^ (L / 2) := by
      have h34_2 : 3 ^ (4 * a_q L) ≤ 2 ^ (8 * a_q L) := calc
        3 ^ (4 * a_q L) ≤ 4 ^ (4 * a_q L) := Nat.pow_le_pow_left (by decide) _
        _ = 2 ^ (8 * a_q L) := by rw [show 4 = 2 ^ 2 by decide, ← pow_mul]; congr 1; ring
      exact lt_of_lt_of_le (lt_of_lt_of_le hdist h34_2) (Nat.pow_le_pow_right (by decide) (by omega))
    have hlog_r0 : 2 * Nat.log 3 (circDist L ξ) + 2 ≤ 3 * r₀ := by
      have hlog_cd : Nat.log 3 (circDist L ξ) ≤ 4 * a_q L := by
        by_cases h0 : circDist L ξ = 0
        · rw [h0, Nat.log_zero_right]; exact Nat.zero_le _
        · exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
            (lt_of_le_of_lt (Nat.pow_log_le_self 3 h0) hdist)).le
      dsimp [r₀]; omega
    have hburn := (harmonic_q0_burnin_logarithmic_slice_extinction hr0_L3 ξ).1
    have hsplit : harmonicSliceMass L ξ r_end =
        (∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => 2 * a < 3 * r₀),
          tiltedDPBlock L ξ r₀ a * tiltedKStepHarmonicSum L ξ r₀ (r_end - r₀) a) +
        (∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => ¬ (2 * a < 3 * r₀)),
          tiltedDPBlock L ξ r₀ a * tiltedKStepHarmonicSum L ξ r₀ (r_end - r₀) a) := by
      have hadd := harmonicSliceMass_add_kstep L ξ (r_end - r₀) r₀
      rw [Nat.add_sub_cancel' (adaptOffset_mono_le W_fn r₀ K_blk)] at hadd
      rw [hadd, ← Finset.sum_filter_add_sum_filter_not (Finset.range (3 * r₀ + 1)) (fun a => 2 * a < 3 * r₀)]
    have hlow_sum : ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => 2 * a < 3 * r₀),
          tiltedDPBlock L ξ r₀ a * tiltedKStepHarmonicSum L ξ r₀ (r_end - r₀) a ≤
        32 * (1 / 3 : ℝ) ^ (5 * a_q L) := by
      have hpt : ∀ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => 2 * a < 3 * r₀),
          tiltedDPBlock L ξ r₀ a * tiltedKStepHarmonicSum L ξ r₀ (r_end - r₀) a ≤
            tiltedDPBlock L ξ r₀ a * harmonicPot r₀ a := fun a ha => by
        have ha_le : a ≤ 3 * r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        by_cases hz : tiltedDPBlock L ξ r₀ a = 0
        · simp [hz]
        · have hval : (r₀ = 0 ∧ a = 0) ∨ 2 ^ (3 * r₀) < 3 ^ a := by
            right; by_contra hnot; exact hz (tiltedDPBlock_support_ballot hr0_pos ξ hnot)
          exact mul_le_mul_of_nonneg_left
            (tiltedKStepHarmonicSum_le_harmonicPot L ξ (r_end - r₀) r₀ a ha_le hval)
            (tiltedDPBlock_nonneg L ξ r₀ a)
      exact (Finset.sum_le_sum hpt).trans (hburn.trans (burnin_coeff_mul_decay (a_q L)))
    have hhigh_sum : ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => ¬ (2 * a < 3 * r₀)),
          tiltedDPBlock L ξ r₀ a * tiltedKStepHarmonicSum L ξ r₀ (r_end - r₀) a ≤
        2 * (1 / 3 : ℝ) ^ (5 * a_q L) := by
      have hpt : ∀ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => ¬ (2 * a < 3 * r₀)),
          tiltedDPBlock L ξ r₀ a * tiltedKStepHarmonicSum L ξ r₀ (r_end - r₀) a ≤
            (1 - 1 / 30375000 : ℝ) ^ K_blk * (tiltedDPBlock L ξ r₀ a * harmonicPot r₀ a) := fun a ha => by
        have ha_le : a ≤ 3 * r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        have h2a : 3 * r₀ ≤ 2 * a := by have := (Finset.mem_filter.mp ha).2; omega
        by_cases hz : tiltedDPBlock L ξ r₀ a = 0
        · simp [hz]
        · have hval : (r₀ = 0 ∧ a = 0) ∨ 2 ^ (3 * r₀) < 3 ^ a := by
            right; by_contra hnot; exact hz (tiltedDPBlock_support_ballot hr0_pos ξ hnot)
          have hcon := unconditional_adaptive_moat_kstep_contraction hbd3 ξ hξ hdist_2 hr0_pos hlog_r0
            K_blk h6r_end a h2a ha_le hval
          calc tiltedDPBlock L ξ r₀ a * tiltedKStepHarmonicSum L ξ r₀ (r_end - r₀) a
              ≤ tiltedDPBlock L ξ r₀ a * ((1 - 1 / 30375000 : ℝ) ^ K_blk * harmonicPot r₀ a) :=
                mul_le_mul_of_nonneg_left hcon (tiltedDPBlock_nonneg L ξ r₀ a)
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
      calc _ ≤ (1 - 1 / 30375000 : ℝ) ^ K_blk *
              ∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => ¬ (2 * a < 3 * r₀)),
                tiltedDPBlock L ξ r₀ a * harmonicPot r₀ a := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
        _ ≤ (1 - 1 / 30375000 : ℝ) ^ K_blk * harmonicSliceMass L ξ r₀ :=
            mul_le_mul_of_nonneg_left hfilt_le (by positivity)
        _ ≤ (1 / 3 : ℝ) ^ (5 * a_q L) * 2 :=
            mul_le_mul (block_contraction_le_three_pow (a_q L)) (harmonicSliceMass_le_two L ξ r₀)
              (harmonicSliceMass_nonneg L ξ r₀) (by positivity)
        _ = 2 * (1 / 3 : ℝ) ^ (5 * a_q L) := mul_comm _ _
    have hslice_tot : harmonicSliceMass L ξ r_end ≤ 34 * (1 / 3 : ℝ) ^ (5 * a_q L) := by linarith only [hsplit, hlow_sum, hhigh_sum]
    calc swap3Avg L ξ ≤ C_H * harmonicSliceMass L ξ r_end := hswap_slice hL64 hr_end_12 ξ
      _ ≤ C_H * (34 * (1 / 3 : ℝ) ^ (5 * a_q L)) := mul_le_mul_of_nonneg_left hslice_tot hCH_pos.le
      _ = (34 * C_H) * (1 / 3 : ℝ) ^ (5 * a_q L) := by ring
  let C_tv : ℝ := 10 + 68 * C_H
  have hCtv_pos : 0 < C_tv := by positivity
  have hterm_3a : ∀ L : ℕ, L₀ ≤ L →
      2 / (3 ^ a_q L : ℝ) + cellTV (a_q L) L (ballotProbH 1 1 L) + (3 ^ a_q L : ℝ) / (2 ^ L : ℝ) ≤
        C_tv * (1 / 3 : ℝ) ^ (a_q L) := by
    intro L hL
    have ⟨_, ha1, h16a⟩ := hfit L (le_trans (le_max_right _ _) hL)
    set a := a_q L
    change 1 ≤ a at ha1
    change 16 * a < L at h16a
    set H := 2 ^ L / 3 ^ (2 * a)
    set R := 3 ^ (4 * a)
    have h3_pos : 0 < 3 ^ (2 * a) := by positivity
    have h32a_2L : 3 ^ (4 * a) ≤ 2 ^ L := calc
      3 ^ (4 * a) ≤ 4 ^ (4 * a) := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (8 * a) := by rw [show 4 = 2 ^ 2 by decide, ← pow_mul]; congr 1; ring
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    have h3a2_le : 3 ^ (2 * a) ≤ 2 ^ L :=
      (Nat.pow_le_pow_right (by decide) (by omega : 2 * a ≤ 4 * a)).trans h32a_2L
    have hH1 : 1 ≤ H := Nat.div_pos h3a2_le h3_pos
    have hR2 : 2 ≤ R := le_trans (by decide : 2 ≤ 3 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
    have hdiv_3a : (2 ^ L + 3 ^ a - 1) / 3 ^ a ≤ 2 ^ L / 3 + 1 :=
      le_trans (div_add_sub_one_div_le (2 ^ L) (3 ^ a) (by positivity))
        (Nat.add_le_add_right (Nat.div_le_div_left (le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)) (by decide)) 1)
    have hH_div9 : H ≤ 2 ^ L / 9 :=
      Nat.div_le_div_left (le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))) (by decide)
    have h2L36 : 36 ≤ 2 ^ L := le_trans (by decide : 36 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega))
    have hHL : H + (2 ^ L + 3 ^ a - 1) / 3 ^ a + 1 ≤ 2 ^ L := by omega
    let ε : ℝ := (34 * C_H) * (1 / 3 : ℝ) ^ (5 * a)
    have hcell := ballot_cellTV_le_swap3Avg ha1 hH1 hR2 h32a_2L hHL (sum_ballotLiftIndH_one_pos L) ε (by positivity)
      (fun ξ hne hdist => hswap_3a L hL ξ hne hdist)
    have h3a_pos : (0 : ℝ) < (3 ^ a : ℝ) := by positivity
    have h32a_pos : (0 : ℝ) < (3 ^ (2 * a) : ℝ) := by positivity
    have h13_eq : (1 / 3 : ℝ) ^ a = 1 / (3 ^ a : ℝ) := by rw [one_div, inv_pow]; simp
    have hinv_2a : (3 ^ a : ℝ) / (3 ^ (2 * a) : ℝ) = (1 / 3 : ℝ) ^ a := by
      rw [show 2 * a = a + a by ring, pow_add, h13_eq]; field_simp [h3a_pos.ne']
    have hH_box : (H : ℝ) * (3 ^ (2 * a) : ℝ) ≤ (2 ^ L : ℝ) := by exact_mod_cast Nat.div_mul_le_self (2 ^ L) (3 ^ (2 * a))
    have h2L_ub : (2 ^ L : ℝ) ≤ 2 * (H : ℝ) * (3 ^ (2 * a) : ℝ) := by
      have hdiv : 2 ^ L < 3 ^ (2 * a) * (H + 1) := Nat.lt_mul_div_succ (2 ^ L) h3_pos
      have hH2 : H + 1 ≤ 2 * H := (Nat.add_le_add_left hH1 H).trans_eq (two_mul H).symm
      have hle2 : 2 ^ L ≤ 2 * H * 3 ^ (2 * a) :=
        (hdiv.le.trans (Nat.mul_le_mul_left _ hH2)).trans_eq (Nat.mul_comm _ _)
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hle2
    have ht1 : 2 / (3 ^ a : ℝ) = 2 * (1 / 3 : ℝ) ^ a := by rw [h13_eq]; ring
    have ht2 : (3 ^ a : ℝ) / (2 ^ L : ℝ) ≤ (1 / 3 : ℝ) ^ a := by
      have h1 : (3 ^ (2 * a) : ℝ) ≤ (2 ^ L : ℝ) := by exact_mod_cast h3a2_le
      calc (3 ^ a : ℝ) / (2 ^ L : ℝ) ≤ (3 ^ a : ℝ) / (3 ^ (2 * a) : ℝ) :=
            div_le_div_of_nonneg_left h3a_pos.le h32a_pos h1
        _ = (1 / 3 : ℝ) ^ a := hinv_2a
    have ht3a : ((3 ^ a : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) ≤ (1 / 3 : ℝ) ^ a := by
      have hH_div : (H : ℝ) / (2 ^ L : ℝ) ≤ 1 / (3 ^ (2 * a) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) h32a_pos]; linarith only [hH_box]
      calc ((3 ^ a : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) = (3 ^ a : ℝ) * ((H : ℝ) / (2 ^ L : ℝ)) := by ring
        _ ≤ (3 ^ a : ℝ) * (1 / (3 ^ (2 * a) : ℝ)) := mul_le_mul_of_nonneg_left hH_div h3a_pos.le
        _ = (1 / 3 : ℝ) ^ a := by rw [mul_one_div, hinv_2a]
    have ht3b : ((3 ^ a : ℝ) / 2) * (1 / (2 ^ L : ℝ)) ≤ (1 / 3 : ℝ) ^ a := by
      calc ((3 ^ a : ℝ) / 2) * (1 / (2 ^ L : ℝ)) = (1 / 2 : ℝ) * ((3 ^ a : ℝ) / (2 ^ L : ℝ)) := by ring
        _ ≤ 1 * (1 / 3 : ℝ) ^ a := mul_le_mul (by norm_num) ht2 (by positivity) (by norm_num)
        _ = (1 / 3 : ℝ) ^ a := one_mul _
    have ht3c : ((3 ^ a : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) ≤ (1 / 3 : ℝ) ^ a := by
      have hR_eq : (R : ℝ) = (3 ^ (2 * a) : ℝ) * (3 ^ (2 * a) : ℝ) := by
        dsimp [R]; rw [show 4 * a = 2 * a + 2 * a by ring, pow_add]; push_cast; rfl
      have hHR_pos : 0 < (H : ℝ) * (R : ℝ) := by positivity
      have hdiv_le : (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)) ≤ 2 / (3 ^ (2 * a) : ℝ) := by
        rw [div_le_div_iff₀ hHR_pos h32a_pos, hR_eq]
        calc (2 ^ L : ℝ) * (3 ^ (2 * a) : ℝ) ≤ (2 * (H : ℝ) * (3 ^ (2 * a) : ℝ)) * (3 ^ (2 * a) : ℝ) :=
              mul_le_mul_of_nonneg_right h2L_ub h32a_pos.le
          _ = 2 * ((H : ℝ) * ((3 ^ (2 * a) : ℝ) * (3 ^ (2 * a) : ℝ))) := by ring
      calc ((3 ^ a : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)))
          ≤ ((3 ^ a : ℝ) / 2) * (2 / (3 ^ (2 * a) : ℝ)) := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = (3 ^ a : ℝ) / (3 ^ (2 * a) : ℝ) := by ring
        _ = (1 / 3 : ℝ) ^ a := hinv_2a
    have ht4_fac : 1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ) ≤ 2 := by
      have h3a_ge2 : 2 ≤ 3 ^ a := le_trans (by decide : 2 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
      have h2_3a : 2 * 3 ^ a ≤ 3 ^ (2 * a) := by
        rw [show 2 * a = a + a by ring, pow_add]; exact Nat.mul_le_mul_right _ h3a_ge2
      have hH2 : H + 1 ≤ 2 * H := by omega
      have hnumN : 3 ^ a * (H + 1) ≤ 2 ^ L := calc
        3 ^ a * (H + 1) ≤ 3 ^ a * (2 * H) := Nat.mul_le_mul_left _ hH2
        _ = (2 * 3 ^ a) * H := by ring
        _ ≤ 3 ^ (2 * a) * H := Nat.mul_le_mul_right H h2_3a
        _ = H * 3 ^ (2 * a) := by ring
        _ ≤ 2 ^ L := Nat.div_mul_le_self (2 ^ L) (3 ^ (2 * a))
      have hdiv1 : (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast hnumN)
      linarith only [hdiv1]
    have ht4 : (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε ≤ (68 * C_H) * (1 / 3 : ℝ) ^ a := by
      have hRe : (R : ℝ) * ε = (34 * C_H) * (1 / 3 : ℝ) ^ a := by
        dsimp [R, ε]
        rw [show 5 * a = 4 * a + a by ring, pow_add, one_div, inv_pow]
        push_cast; field_simp [show (3 : ℝ) ^ (4 * a) ≠ 0 by positivity]
      calc _ ≤ 2 * ((R : ℝ) * ε) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right ht4_fac (by positivity)
        _ = (68 * C_H) * (1 / 3 : ℝ) ^ a := by rw [hRe]; ring
    have hsplit : ((3 ^ a : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) =
        ((3 ^ a : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) + ((3 ^ a : ℝ) / 2) * (1 / (2 ^ L : ℝ)) +
          ((3 ^ a : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) := by ring
    rw [hsplit] at hcell
    dsimp [C_tv]
    have h13_nn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ a := by positivity
    linarith only [ht1, ht2, ht3a, ht3b, ht3c, ht4, hcell, h13_nn]
  let C_fin : ℝ := max (34 * C_H) C_tv
  have hCfin_pos : 0 < C_fin := lt_of_lt_of_le hCtv_pos (le_max_right _ _)
  have hswap_exp : ∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < 3 ^ (4 * a_q L) →
      swap3Avg L ξ ≤ C_fin * Real.exp (-c_tv * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := fun L hL ξ hξ hdist => by
    have h1 := hswap_3a L hL ξ hξ hdist
    have h35_le : (1 / 3 : ℝ) ^ (5 * a_q L) ≤ (1 / 3 : ℝ) ^ (a_q L) := by
      have ha1 := (hfit L (le_trans (le_max_right _ _) hL)).2.1
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc swap3Avg L ξ ≤ (34 * C_H) * (1 / 3 : ℝ) ^ (5 * a_q L) := h1
      _ ≤ C_fin * (1 / 3 : ℝ) ^ (a_q L) := mul_le_mul (le_max_left _ _) h35_le (by positivity) hCfin_pos.le
      _ ≤ C_fin * Real.exp (-c_tv * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (hexp_3a L hL) hCfin_pos.le
  have hcell_exp : ∀ L : ℕ, L₀ ≤ L →
      cellTV (a_q L) L (ballotProbH 1 1 L) ≤ C_fin * Real.exp (-c_tv * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) :=
    fun L hL => by
      have h1 := hterm_3a L hL
      have hnn1 : 0 ≤ 2 / (3 ^ a_q L : ℝ) := by positivity
      have hnn2 : 0 ≤ (3 ^ a_q L : ℝ) / (2 ^ L : ℝ) := by positivity
      calc cellTV (a_q L) L (ballotProbH 1 1 L) ≤ C_tv * (1 / 3 : ℝ) ^ (a_q L) := by linarith only [h1, hnn1, hnn2]
        _ ≤ C_fin * Real.exp (-c_tv * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) :=
            mul_le_mul (le_max_right _ _) (hexp_3a L hL) (by positivity) hCfin_pos.le
  have hw1_exp : ∀ L : ℕ, L₀ ≤ L →
      w1Dist L (ballotProbH 1 1 L) ≤ C_fin * Real.exp (-c_tv * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) :=
    fun L hL => by
      have hwL := ballotProbH_isProbWeight (sum_ballotLiftIndH_one_pos L)
      have h1 := w1Dist_le_cell_mesh_add_w1CellDist (a_q L) L hwL
      have h2 := w1CellDist_le_cellTV (a := a_q L) hwL
      have h3 := hterm_3a L hL
      calc w1Dist L (ballotProbH 1 1 L) ≤ C_tv * (1 / 3 : ℝ) ^ (a_q L) := by linarith only [h1, h2, h3]
        _ ≤ C_fin * Real.exp (-c_tv * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) :=
            mul_le_mul (le_max_right _ _) (hexp_3a L hL) (by positivity) hCfin_pos.le
  refine ⟨a_q, hq_tend,
    (fun A => let ⟨C_A, hCA, hbdA⟩ := three_pow_aQuasi_dominates_log_pow c_q hcq_pos hL1_32 hq_low A; ⟨C_A, hCA, L₁, hbdA⟩),
    c_tv, C_fin, hctv_pos, hCfin_pos, L₀, hL0_32, hswap_exp, hcell_exp, hw1_exp, ?_⟩
  -- Unconditional Post-Meander shell sparsity at rate `exp(-η * log K / log(log K)) / (K * √K)`
  set α : ℝ := binEntropy (Real.log 2 / Real.log 3)
  have hα_lt : α < 19 / 20 := dyadic_shell_strict_valley_exact_binEntropy_bound.1
  have h1mα : (1 / 20 : ℝ) < 1 - α := by linarith only [hα_lt]
  have hα_pos : 0 < α := binEntropy_p0_bounds.1
  rcases ballot_normalised_series_summable_and_k_inv_three_halves.2.1 with ⟨C₃₂, hC₃₂, hcnt⟩
  let η : ℝ := c_tv / 160
  have hη_pos : 0 < η := by dsimp [η]; positivity
  let C'' : ℝ := C₃₂ * (6 + 3 * Real.sqrt C_fin)
  have hC''_pos : 0 < C'' := by positivity
  let K₁ : ℕ := Nat.ceil (Real.exp ((16 / c_tv) ^ 2)) + 64
  refine ⟨η, C'', hη_pos, hC''_pos, max L₀ K₁, le_trans hL0_32 (le_max_left _ _), fun K hK => ?_⟩
  dsimp only
  set Q_K : ℝ := Real.log (K : ℝ) / Real.log (Real.log (K : ℝ))
  set M : ℕ := Nat.floor ((c_tv / (8 * Real.log 2)) * Q_K)
  let W := Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1))
  have hKL0 : L₀ ≤ K := le_trans (le_max_left _ _) hK
  have hKK1 : K₁ ≤ K := le_trans (le_max_right _ _) hK
  have hK32 : 32 ≤ K := le_trans hL0_32 hKL0
  have hKM_L0 : L₀ ≤ K + M := le_trans hKL0 (Nat.le_add_right K M)
  have ⟨hQK_lb, hlogK3, hllK1⟩ := real_log_quot_ge_half_sqrt hK32
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]
    exact (Real.log_le_log (by norm_num)
      (le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9))).trans (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
    have hsq : (Real.exp 1 : ℝ) < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hl := Real.log_lt_log (Real.exp_pos 1) hsq
    rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hl
    push_cast at hl; linarith only [hl]
  have hQK_nn : 0 ≤ Q_K := by positivity
  have hM_arg_nn : 0 ≤ (c_tv / (8 * Real.log 2)) * Q_K := by positivity
  have hM_hi : (M : ℝ) ≤ (c_tv / (8 * Real.log 2)) * Q_K := Nat.floor_le hM_arg_nn
  have hM_lo : (c_tv / (8 * Real.log 2)) * Q_K - 1 ≤ (M : ℝ) := by
    have := Nat.lt_floor_add_one ((c_tv / (8 * Real.log 2)) * Q_K); linarith only [this]
  have hM_le_K : M ≤ K := by
    have hdiv_le : c_tv / (8 * Real.log 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; have := min_le_right c_q 1; linarith only [this, hlog2_half]
    have hlogK_le_K : Real.log (K : ℝ) ≤ (K : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < K) : (0 : ℝ) < (K : ℝ))
      linarith only [this]
    have hQK_le : Q_K ≤ Real.log (K : ℝ) := div_le_self (by linarith only [hlogK3]) hllK1
    have hMR : (M : ℝ) ≤ (K : ℝ) := calc
      (M : ℝ) ≤ (c_tv / (8 * Real.log 2)) * Q_K := hM_hi
      _ ≤ 1 * Real.log (K : ℝ) := mul_le_mul hdiv_le hQK_le hQK_nn zero_le_one
      _ ≤ (K : ℝ) := by linarith only [hlogK_le_K]
    exact_mod_cast hMR
  have hM1 : 1 ≤ M := by
    have hexp_le_K : Real.exp ((16 / c_tv) ^ 2) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp ((16 / c_tv) ^ 2)) ≤ K))
    have hsq_le_log : (16 / c_tv) ^ 2 ≤ Real.log (K : ℝ) := by
      rw [← Real.log_exp ((16 / c_tv) ^ 2)]; exact Real.log_le_log (Real.exp_pos _) hexp_le_K
    have hsqrt_ge : 16 / c_tv ≤ Real.sqrt (Real.log (K : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 / c_tv)]; exact Real.sqrt_le_sqrt hsq_le_log
    have hmul_ge : 1 ≤ (c_tv / (8 * Real.log 2)) * Q_K := calc
      (1 : ℝ) = (c_tv / (8 * 1)) * (8 / c_tv) := by field_simp [hctv_pos.ne']
      _ ≤ (c_tv / (8 * Real.log 2)) * ((1 / 2 : ℝ) * Real.sqrt (Real.log (K : ℝ))) := by
          gcongr; linarith only [hsqrt_ge, show (8 : ℝ) / c_tv = (1 / 2 : ℝ) * (16 / c_tv) by ring]
      _ ≤ (c_tv / (8 * Real.log 2)) * Q_K := mul_le_mul_of_nonneg_left hQK_lb (by positivity)
    exact Nat.le_floor (by simpa using hmul_ge)
  by_cases htot : ballotWordCount (K + M) = 0
  · have hsum0 : ∑ x ∈ W, ballotLiftIndH 1 1 (K + M) x = 0 := Finset.sum_eq_zero fun x _ => by
      have htot_eq : (∑ y : ZMod (2 ^ (K + M)), ballotLiftIndH 1 1 (K + M) y) = 0 := by
        rw [← ballotWordCount_eq_sum_ballotLiftIndH, htot]; norm_num
      have hle := Finset.single_le_sum (fun y _ => ballotLiftIndH_nonneg 1 1 (K + M) y) (Finset.mem_univ x)
      linarith [ballotLiftIndH_nonneg 1 1 (K + M) x]
    change ∑ x ∈ W, ballotLiftIndH 1 1 (K + M) x ≤ _
    rw [hsum0]; positivity
  · have htot_pos : (0 : ℝ) < (ballotWordCount (K + M) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero htot
    have hprob_sum : ∑ x ∈ W, ballotLiftIndH 1 1 (K + M) x =
        (ballotWordCount (K + M) : ℝ) * ∑ x ∈ W, ballotProbH 1 1 (K + M) x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      unfold ballotProbH; rw [← ballotWordCount_eq_sum_ballotLiftIndH]; field_simp [htot_pos.ne']
    have hprob_wt : IsProbWeight (K + M) (ballotProbH 1 1 (K + M)) :=
      ballotProbH_isProbWeight (by rw [← ballotWordCount_eq_sum_ballotLiftIndH]; exact htot_pos)
    have htent := (tent_interval_bound_aux K M (ballotProbH 1 1 (K + M)) hprob_wt).2
    have hK_posR : (0 : ℝ) < (K : ℝ) := by positivity
    have hKM_posR : (0 : ℝ) < ((K + M : ℕ) : ℝ) := by positivity
    have hK_denom_pos : 0 < (K : ℝ) * Real.sqrt (K : ℝ) := by positivity
    have hdenom_mono : (K : ℝ) * Real.sqrt (K : ℝ) ≤ ((K + M : ℕ) : ℝ) * Real.sqrt ((K + M : ℕ) : ℝ) := by
      have hle : (K : ℝ) ≤ ((K + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right K M
      exact mul_le_mul hle (Real.sqrt_le_sqrt hle) (by positivity) (by positivity)
    have hcnt_bd' : (ballotWordCount (K + M) : ℝ) ≤
        (C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ))) * ((2 : ℝ) ^ (α * (K : ℝ)) * (2 : ℝ) ^ (α * (M : ℝ))) := by
      have hpow_sp : (2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ)) = (2 : ℝ) ^ (α * (K : ℝ)) * (2 : ℝ) ^ (α * (M : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
      rw [← hpow_sp]
      exact (hcnt (K + M) (by omega)).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hC₃₂.le hK_denom_pos hdenom_mono) (Real.rpow_pos_of_pos (by norm_num) _).le)
    have hQKM_lb : Q_K / 2 ≤ Real.log ((K + M : ℕ) : ℝ) / Real.log (Real.log ((K + M : ℕ) : ℝ)) := by
      have hle1 : (K : ℝ) ≤ ((K + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right K M
      have hle2 : ((K + M : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : K + M ≤ 2 * K)
      have hlog_num : Real.log (K : ℝ) ≤ Real.log ((K + M : ℕ) : ℝ) := Real.log_le_log hK_posR hle1
      have hlog_ub1 : Real.log ((K + M : ℕ) : ℝ) ≤ 2 * Real.log (K : ℝ) := by
        have hl := Real.log_le_log hKM_posR hle2
        rw [Real.log_mul (by norm_num) hK_posR.ne'] at hl
        linarith only [hl, hlog2_le1, hlogK3]
      have hll_ub : Real.log (Real.log ((K + M : ℕ) : ℝ)) ≤ 2 * Real.log (Real.log (K : ℝ)) := by
        have hl := Real.log_le_log (by linarith only [hlogK3, hlog_num]) hlog_ub1
        rw [Real.log_mul (by norm_num) (by linarith only [hlogK3])] at hl
        linarith only [hl, hlog2_le1, hllK1]
      have hllKM_pos : 0 < Real.log (Real.log ((K + M : ℕ) : ℝ)) :=
        lt_of_lt_of_le (by linarith only [hllK1]) (Real.log_le_log (by linarith only [hlogK3]) hlog_num)
      calc Q_K / 2 = Real.log (K : ℝ) / (2 * Real.log (Real.log (K : ℝ))) := by dsimp [Q_K]; ring
        _ ≤ Real.log ((K + M : ℕ) : ℝ) / Real.log (Real.log ((K + M : ℕ) : ℝ)) :=
            div_le_div₀ (by linarith only [hlogK3, hlog_num]) hlog_num hllKM_pos hll_ub
    have hw1_KM : w1Dist (K + M) (ballotProbH 1 1 (K + M)) ≤ C_fin * Real.exp (-(c_tv / 2) * Q_K) := by
      have hexp_le : -(c_tv * Real.log ((K + M : ℕ) : ℝ) / Real.log (Real.log ((K + M : ℕ) : ℝ))) ≤ -(c_tv / 2) * Q_K := by
        have h2 : (c_tv / 2) * Q_K ≤ c_tv * (Real.log ((K + M : ℕ) : ℝ) / Real.log (Real.log ((K + M : ℕ) : ℝ))) := by
          rw [show (c_tv / 2) * Q_K = c_tv * (Q_K / 2) by ring]
          exact mul_le_mul_of_nonneg_left hQKM_lb hctv_pos.le
        linarith only [h2, show c_tv * Real.log ((K + M : ℕ) : ℝ) / Real.log (Real.log ((K + M : ℕ) : ℝ)) =
          c_tv * (Real.log ((K + M : ℕ) : ℝ) / Real.log (Real.log ((K + M : ℕ) : ℝ))) by ring]
      have hneg_eq : -c_tv * Real.log ((K + M : ℕ) : ℝ) / Real.log (Real.log ((K + M : ℕ) : ℝ)) =
          -(c_tv * Real.log ((K + M : ℕ) : ℝ) / Real.log (Real.log ((K + M : ℕ) : ℝ))) := by ring
      exact (hw1_exp (K + M) hKM_L0).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hneg_eq ▸ hexp_le)) hCfin_pos.le)
    have hsqrt_w1 : Real.sqrt (w1Dist (K + M) (ballotProbH 1 1 (K + M))) ≤
        Real.sqrt C_fin * Real.exp (-(c_tv / 4) * Q_K) := by
      have h1 : Real.sqrt (w1Dist (K + M) (ballotProbH 1 1 (K + M))) ≤
          Real.sqrt (C_fin * Real.exp (-(c_tv / 2) * Q_K)) := Real.sqrt_le_sqrt hw1_KM
      have hsq : Real.exp (-(c_tv / 2) * Q_K) = (Real.exp (-(c_tv / 4) * Q_K)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h2 : Real.sqrt (C_fin * Real.exp (-(c_tv / 2) * Q_K)) =
          Real.sqrt C_fin * Real.exp (-(c_tv / 4) * Q_K) := by
        rw [hsq, Real.sqrt_mul hCfin_pos.le, Real.sqrt_sq (Real.exp_pos _).le]
      exact h1.trans_eq h2
    have h2aM : (2 : ℝ) ^ (α * (M : ℝ)) ≤ Real.exp ((c_tv / 8) * Q_K) := by
      have h1 : α * (M : ℝ) * Real.log 2 ≤ (c_tv / 8) * Q_K := calc
        α * (M : ℝ) * Real.log 2 ≤ 1 * (M : ℝ) * Real.log 2 := by gcongr; linarith only [hα_lt]
        _ = (M : ℝ) * Real.log 2 := by ring
        _ ≤ ((c_tv / (8 * Real.log 2)) * Q_K) * Real.log 2 := mul_le_mul_of_nonneg_right hM_hi hlog2_pos.le
        _ = (c_tv / 8) * Q_K := by field_simp [hlog2_pos.ne']
      rw [Real.rpow_def_of_pos (by norm_num)]; exact Real.exp_le_exp.mpr (by linarith only [h1])
    have htwoM : (1 : ℝ) / (2 ^ M : ℝ) + 2 / (2 ^ (K + M) : ℝ) ≤ 3 * (2 : ℝ) ^ (-(M : ℝ)) := by
      have h2M_pos : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
      have hpow_le : (2 ^ M : ℝ) ≤ (2 ^ (K + M) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
      have hdiv1 : (1 : ℝ) / (2 ^ M : ℝ) = (2 : ℝ) ^ (-(M : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
      have hdiv2 : (2 : ℝ) / (2 ^ (K + M) : ℝ) ≤ 2 * (2 : ℝ) ^ (-(M : ℝ)) := by
        rw [← hdiv1, mul_one_div]; exact div_le_div_of_nonneg_left (by norm_num) h2M_pos hpow_le
      linarith only [hdiv1, hdiv2]
    have hterm1 : (2 : ℝ) ^ (α * (M : ℝ)) * (3 * (2 : ℝ) ^ (-(M : ℝ))) ≤ 6 * Real.exp (-η * Q_K) := by
      have hexp_eq : (2 : ℝ) ^ (α * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ)) = (2 : ℝ) ^ (-(1 - α) * (M : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hexp_le : -(1 - α) * (M : ℝ) * Real.log 2 ≤ -η * Q_K + Real.log 2 := by
        have hmul1 : (1 / 20 : ℝ) * ((c_tv / (8 * Real.log 2)) * Q_K - 1) * Real.log 2 ≤
            (1 - α) * (M : ℝ) * Real.log 2 := by
          have hlo : (c_tv / (8 * Real.log 2)) * Q_K - 1 ≤ (M : ℝ) := hM_lo
          have hMnn : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
          have h_m : (1 / 20 : ℝ) * ((c_tv / (8 * Real.log 2)) * Q_K - 1) ≤ (1 - α) * (M : ℝ) := by
            nlinarith only [h1mα, hlo, hMnn]
          exact mul_le_mul_of_nonneg_right h_m hlog2_pos.le
        have hlin : (1 / 20 : ℝ) * ((c_tv / (8 * Real.log 2)) * Q_K - 1) * Real.log 2 =
            η * Q_K - (1 / 20 : ℝ) * Real.log 2 := by dsimp [η]; field_simp [hlog2_pos.ne']; ring
        have hl2 : (1 / 20 : ℝ) * Real.log 2 ≤ Real.log 2 := by linarith only [hlog2_pos]
        linarith only [hmul1, hlin, hl2]
      calc (2 : ℝ) ^ (α * (M : ℝ)) * (3 * (2 : ℝ) ^ (-(M : ℝ)))
          = 3 * ((2 : ℝ) ^ (α * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ))) := by ring
        _ = 3 * (2 : ℝ) ^ (-(1 - α) * (M : ℝ)) := by rw [hexp_eq]
        _ = 3 * Real.exp (-(1 - α) * (M : ℝ) * Real.log 2) := by
            rw [Real.rpow_def_of_pos (by norm_num)]; congr 2; ring
        _ ≤ 3 * Real.exp (-η * Q_K + Real.log 2) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
        _ = 3 * (Real.exp (-η * Q_K) * 2) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ = 6 * Real.exp (-η * Q_K) := by ring
    have hterm2 : (2 : ℝ) ^ (α * (M : ℝ)) * (3 * Real.sqrt (w1Dist (K + M) (ballotProbH 1 1 (K + M)))) ≤
        (3 * Real.sqrt C_fin) * Real.exp (-η * Q_K) := by
      have hprod_exp : Real.exp ((c_tv / 8) * Q_K) * Real.exp (-(c_tv / 4) * Q_K) ≤ Real.exp (-η * Q_K) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp [η]; nlinarith only [hctv_pos, hQK_nn]
      calc (2 : ℝ) ^ (α * (M : ℝ)) * (3 * Real.sqrt (w1Dist (K + M) (ballotProbH 1 1 (K + M))))
          ≤ Real.exp ((c_tv / 8) * Q_K) * (3 * (Real.sqrt C_fin * Real.exp (-(c_tv / 4) * Q_K))) :=
            mul_le_mul h2aM (mul_le_mul_of_nonneg_left hsqrt_w1 (by norm_num)) (by positivity) (by positivity)
        _ = (3 * Real.sqrt C_fin) * (Real.exp ((c_tv / 8) * Q_K) * Real.exp (-(c_tv / 4) * Q_K)) := by ring
        _ ≤ (3 * Real.sqrt C_fin) * Real.exp (-η * Q_K) := mul_le_mul_of_nonneg_left hprod_exp (by positivity)
    change ∑ x ∈ W, ballotLiftIndH 1 1 (K + M) x ≤ _
    calc ∑ x ∈ W, ballotLiftIndH 1 1 (K + M) x
        = (ballotWordCount (K + M) : ℝ) * ∑ x ∈ W, ballotProbH 1 1 (K + M) x := hprob_sum
      _ ≤ ((C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ))) * ((2 : ℝ) ^ (α * (K : ℝ)) * (2 : ℝ) ^ (α * (M : ℝ)))) *
            (3 * (2 : ℝ) ^ (-(M : ℝ)) + 3 * Real.sqrt (w1Dist (K + M) (ballotProbH 1 1 (K + M)))) := by
          refine mul_le_mul hcnt_bd' ?_ (Finset.sum_nonneg fun x _ => hprob_wt.1 x) (by positivity)
          linarith only [htent, htwoM]
      _ = (C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ))) *
            ((2 : ℝ) ^ (α * (M : ℝ)) * (3 * (2 : ℝ) ^ (-(M : ℝ))) +
              (2 : ℝ) ^ (α * (M : ℝ)) * (3 * Real.sqrt (w1Dist (K + M) (ballotProbH 1 1 (K + M))))) *
            (2 : ℝ) ^ (α * (K : ℝ)) := by ring
      _ ≤ (C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ))) *
            (6 * Real.exp (-η * Q_K) + (3 * Real.sqrt C_fin) * Real.exp (-η * Q_K)) *
            (2 : ℝ) ^ (α * (K : ℝ)) := by
          gcongr
      _ = (C'' * Real.exp (-η * Real.log (K : ℝ) / Real.log (Real.log (K : ℝ))) /
            ((K : ℝ) * Real.sqrt (K : ℝ))) * (2 : ℝ) ^ (α * (K : ℝ)) := by
          dsimp [C'', Q_K]
          rw [show -η * (Real.log (K : ℝ) / Real.log (Real.log (K : ℝ))) =
            -η * Real.log (K : ℝ) / Real.log (Real.log (K : ℝ)) by ring]
          ring

end CollatzAnalytic.UnconditionalQuasiPolyLogBridge1ClosureCore

-- APAF Bioinformatics | UnconditionalQuasiPolyLogBridge1ClosureCore.lean | Approved | 2026-12-13
