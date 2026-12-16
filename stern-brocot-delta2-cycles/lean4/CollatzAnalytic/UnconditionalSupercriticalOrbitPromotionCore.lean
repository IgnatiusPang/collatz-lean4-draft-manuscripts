/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.PSeries
import CollatzAnalytic.Tier3AFrontierProblem
import CollatzAnalytic.SupercriticalDampingPersistenceAndSuperlinearRankCore
import CollatzAnalytic.ForwardSpineTowerAmplificationAndDiagonalFloorCore
import CollatzAnalytic.AdelicIdeleNormProductFormulaAndSupercriticalTamePrimeHeightCore

/-!
# Track 84A (`stern-brocot-delta2-cycles`): Unconditional Tier 3C Stage 1 & Supercritical Promotion

Clean-room interface connecting the unconditional `0`-premise ergodic stopping-time law proved in
`PostTaoBridge.ExactErgodicStoppingTimeLaw.unconditional_collatz_exact_ergodic_stopping_upper_bound`
(`ExactErgodicQuasiPolylogShellDecay`, formulated verbatim over `iterShortcut` via
`iterShortcut t n = collatzShortcut^[t] n`) to every non-periodic Syracuse orbit and the entire
Campaigns 61–70 supercritical theorem suite (`#440`, `#447`, `#452`, `#453`, `#458`, `#464`, `#491`)
plus super-polynomial cycle shell confinement inside `E_ε` (`#537` and `#538`).
-/

namespace CollatzAnalytic.UnconditionalSupercriticalOrbitPromotionCore

open scoped BigOperators Classical
open Filter Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.SupercriticalBallotConeDichotomyAndEffectiveABCCore
open CollatzAnalytic.SupercriticalConeExitTelescopingAndWuPeriodHorizonCore
open CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore
open CollatzAnalytic.ForwardSpineTowerAmplificationAndDiagonalFloorCore
open CollatzAnalytic.SupercriticalLinearRankGrowthAndTandemClimbABCCore
open CollatzAnalytic.SupercriticalDampingPersistenceAndSuperlinearRankCore
open CollatzAnalytic.AdelicProductFormulaAndMultiEpisodeHeightRigidityCore
open CollatzAnalytic.AdelicIdeleNormProductFormulaAndSupercriticalTamePrimeHeightCore
open CollatzAnalytic.Tier3AFrontierProblem

/-! ## 1. Verbatim Ergodic Stopping-Time Shell Decay Interface (`PostTaoBridge` Bridge) -/

/-- Dyadic-shell cardinality density `|E ∩ [2^K, 2^(K+1))| / 2^K` matching `PostTaoBridge`. -/
noncomputable def ergodicShellDensity (E : Set ℕ) (K : ℕ) : ℝ :=
  (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ K

/-- Exact clean-room counterpart of `PostTaoBridge.ExactErgodicStoppingTimeLaw` theorem
    `unconditional_collatz_exact_ergodic_stopping_upper_bound` over `iterShortcut`. -/
def ExactErgodicQuasiPolylogShellDecay : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ C_ε : ℝ, 0 < C_ε ∧
      let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
      let τ_ε : ℕ → ℕ := fun n =>
        Nat.floor ((2 / (2 - Real.log 3 / Real.log 2) + ε) * (Nat.log 2 n : ℝ))
      let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧
        ∀ t ≤ τ_ε n, f_ε n < ((iterShortcut t n : ℕ) : ℝ)}
      (∀ K : ℕ, 4 ≤ K →
        ergodicShellDensity E_ε K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) ∧
      Tendsto (ergodicShellDensity E_ε) atTop (nhds 0)

/-! ## 2. Analytic Tail-Summability & Shortcut Embedding Helpers -/

private lemma usop_gamma_add_tenth_lt_five :
    2 / (2 - Real.log 3 / Real.log 2) + (1 / 10 : ℝ) < 5 := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 17 * Real.log 3 < 27 * Real.log 2 := by
    have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 17 < (2 : ℝ) ^ 27)
    rwa [Real.log_pow, Real.log_pow] at hl
  have hratio : Real.log 3 / Real.log 2 < 27 / 17 := (div_lt_iff₀ hl2).mpr (by linarith)
  have hfrac : 2 / (2 - Real.log 3 / Real.log 2) < 2 / (7 / 17) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  linarith

private lemma usop_exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hs : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
  have hmul : Real.exp (1 / 2 : ℝ) * (1 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) :=
    mul_lt_mul_of_pos_left hs (Real.exp_pos _)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

private lemma usop_exp_one_lt_four : Real.exp 1 < 4 := by
  calc Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by rw [← Real.exp_add]; norm_num
    _ < 2 * 2 := mul_lt_mul'' usop_exp_half_lt_two usop_exp_half_lt_two
        (Real.exp_pos _).le (Real.exp_pos _).le
    _ = 4 := by norm_num

private lemma usop_bad_shell_summable (p : ℕ) :
    Summable (fun K : ℕ =>
      (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
        (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) := by
  let m : ℕ := max 4 (2 ^ (p + 1))
  rw [← summable_nat_add_iff m]
  have h_inv_sq : Summable (fun n : ℕ => ((2 * Real.log 2) ^ p) / (((n + m : ℕ) : ℝ) ^ 2)) := by
    have hbase := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    exact Summable.congr (((summable_nat_add_iff m).mpr hbase).mul_left ((2 * Real.log 2) ^ p))
      fun n => by ring
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) h_inv_sq
  let K := n + m
  have hm4 : 4 ≤ m := le_max_left 4 (2 ^ (p + 1))
  have hKp : 2 ^ (p + 1) ≤ K := le_trans (le_max_right 4 (2 ^ (p + 1))) (Nat.le_add_left m n)
  have hK_posN : 0 < K := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hKp
  have hlogp : p + 1 ≤ Nat.log 2 K :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) hK_posN.ne').mpr hKp
  have hsq : (p + 2) * (Nat.log 2 K + 1) ≤ (Nat.log 2 K + 1) ^ 2 := by nlinarith
  have hpow_p2 : K ^ (p + 2) ≤ 2 ^ ((Nat.log 2 K + 1) ^ 2) :=
    calc K ^ (p + 2) ≤ (2 ^ (Nat.log 2 K + 1)) ^ (p + 2) :=
          Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le (p + 2)
      _ = 2 ^ ((p + 2) * (Nat.log 2 K + 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ ((Nat.log 2 K + 1) ^ 2) := Nat.pow_le_pow_right (by decide) hsq
  have hinv : (1 : ℝ) / (2 : ℝ) ^ ((Nat.log 2 K + 1) ^ 2) ≤ 1 / (K : ℝ) ^ (p + 2) :=
    one_div_le_one_div_of_le (by exact_mod_cast Nat.pow_pos hK_posN) (by exact_mod_cast hpow_p2)
  have hrpow : (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) =
      1 / (2 : ℝ) ^ ((Nat.log 2 K + 1) ^ 2) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hK1_le : ((K + 1 : ℕ) : ℝ) * Real.log 2 ≤ (K : ℝ) * (2 * Real.log 2) := by
    have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ 2 * K)
    calc ((K + 1 : ℕ) : ℝ) * Real.log 2 ≤ (2 * (K : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hK1 (Real.log_pos (by norm_num)).le
      _ = (K : ℝ) * (2 * Real.log 2) := by ring
  have hpow_num := pow_le_pow_left₀ (by positivity) hK1_le p
  change (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
      (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) ≤ ((2 * Real.log 2) ^ p) / ((K : ℝ) ^ 2)
  rw [hrpow]
  calc (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * (1 / (2 : ℝ) ^ ((Nat.log 2 K + 1) ^ 2))
      ≤ ((K : ℝ) * (2 * Real.log 2)) ^ p * (1 / (K : ℝ) ^ (p + 2)) :=
        mul_le_mul hpow_num hinv (by positivity) (by positivity)
    _ = ((2 * Real.log 2) ^ p) / ((K : ℝ) ^ 2) := by
        rw [mul_pow, pow_add]
        have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_posN
        field_simp [pow_ne_zero p hK_pos.ne']

private lemma usop_log_sq_div_eventually {C : ℝ} (hC : 0 < C) :
    ∀ᶠ K : ℕ in atTop,
      Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1 ≤
        2 * (2 : ℝ) ^ ((K : ℝ) / 4) := by
  have hc_pos : 0 < Real.log 2 / (4 * C) := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have htend_inv : Tendsto (fun K : ℕ => 64 * (2 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ)) atTop (nhds 0) := by
    have hcomp := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun K : ℕ => (1 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ)) atTop (nhds 0) :=
      hcomp.congr' (by filter_upwards [eventually_ge_atTop 1] with K _
                       simp [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg K), one_div])
    simpa [div_eq_mul_inv] using hpow.const_mul (64 * (2 : ℝ))
  filter_upwards [htend_inv.eventually (gt_mem_nhds hc_pos), eventually_ge_atTop 4] with K hKb hK4
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let y : ℝ := ((K + 1 : ℕ) : ℝ) * Real.log 2
  have hl2_lo : (1 / 2 : ℝ) < Real.log 2 := by
    have hl := Real.log_lt_log (Real.exp_pos _) usop_exp_half_lt_two
    rwa [Real.log_exp] at hl
  have hl2_le1 : Real.log 2 ≤ 1 := by
    have hl := Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
    rwa [Real.log_exp] at hl
  have hy_ge2 : 2 ≤ y := by
    have h5 : (5 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ K + 1)
    dsimp [y]; nlinarith
  have hy_pos : 0 < y := by linarith
  have hy_le_2K : y ≤ 2 * (K : ℝ) := by
    have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ 2 * K)
    dsimp [y]
    calc ((K + 1 : ℕ) : ℝ) * Real.log 2 ≤ (2 * (K : ℝ)) * 1 :=
          mul_le_mul hK1 hl2_le1 (Real.log_pos (by norm_num)).le (by positivity)
      _ = 2 * (K : ℝ) := by ring
  have hlog_y : Real.log y ≤ 8 * y ^ (1 / 8 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos (1 / 8 : ℝ))
    have hpow_log : Real.log y = 8 * Real.log (y ^ (1 / 8 : ℝ)) := by rw [Real.log_rpow hy_pos]; ring
    linarith
  have hlog_sq : (Real.log y) ^ 2 ≤ 64 * y ^ (1 / 4 : ℝ) := by
    have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_y 2
    have hrw : (8 * y ^ (1 / 8 : ℝ)) ^ 2 = 64 * y ^ (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (y ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hy_pos.le]; norm_num
    linarith
  have hy14_le : y ^ (1 / 4 : ℝ) ≤ (2 : ℝ) * (K : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow hy_pos.le hy_le_2K (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow (by norm_num) hK_pos.le] at h1
    have h2_le := Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    nlinarith [Real.rpow_pos_of_pos hK_pos (1 / 4 : ℝ)]
  have hdiv_lt : (Real.log y) ^ 2 / (K : ℝ) < Real.log 2 / (4 * C) := by
    have h1 : (Real.log y) ^ 2 / (K : ℝ) ≤ (64 * (2 * (K : ℝ) ^ (1 / 4 : ℝ))) / (K : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hK_pos.le
    have h2 : (64 * (2 * (K : ℝ) ^ (1 / 4 : ℝ))) / (K : ℝ) = 64 * (2 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ) := by
      calc (64 * (2 * (K : ℝ) ^ (1 / 4 : ℝ))) / (K : ℝ)
          = 64 * (2 : ℝ) * ((K : ℝ) ^ (1 / 4 : ℝ) / (K : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 64 * (2 : ℝ) * (K : ℝ) ^ ((1 / 4 : ℝ) - 1) := by rw [← Real.rpow_sub hK_pos]
        _ = 64 * (2 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ) := by
            rw [show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg hK_pos.le, div_eq_mul_inv]; ring
    have hk_norm : 64 * (2 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ) < Real.log 2 / (4 * C) := by
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ 64 * (2 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ))] using hKb
    exact (h1.trans_eq h2).trans_lt hk_norm
  have hmul : C * (Real.log y) ^ 2 ≤ Real.log 2 * ((K : ℝ) / 4) := by
    have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hK_pos).mp hdiv_lt) hC
    have hrew : C * (Real.log 2 / (4 * C) * (K : ℝ)) = Real.log 2 * ((K : ℝ) / 4) := by field_simp [hC.ne']
    linarith
  have hexp_le : Real.exp (C * (Real.log y) ^ (2 : ℝ)) ≤ (2 : ℝ) ^ ((K : ℝ) / 4) := by
    rw [Real.rpow_two, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr hmul
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) / 4) := Real.one_le_rpow (by norm_num) (by positivity)
  change Real.exp (C * (Real.log y) ^ (2 : ℝ)) + 1 ≤ 2 * (2 : ℝ) ^ ((K : ℝ) / 4)
  linarith

private lemma usop_poly_log_le_quarter_eventually (p : ℕ) :
    ∀ᶠ K : ℕ in atTop,
      (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * ((5 * K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) / 4) := by
  have hc : 0 < Real.log 2 / 4 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have ht0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (p + 1)).comp (tendsto_id.const_mul_atTop hc)
  have ht_x : Tendsto (fun x : ℝ => x ^ (p + 1) * Real.exp (-(Real.log 2 / 4 * x))) atTop (nhds 0) := by
    have hmul := ht0.const_mul ((4 / Real.log 2) ^ (p + 1))
    rw [mul_zero] at hmul
    refine hmul.congr' (by
      filter_upwards with x
      have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      simp only [Function.comp_apply, id_eq]
      rw [← mul_assoc, ← mul_pow, show (4 / Real.log 2) * (Real.log 2 / 4 * x) = x by field_simp [hl2]])
  have hC_pos : (0 : ℝ) < (Real.log 2) ^ p * (2 ^ p * 6) := by positivity
  filter_upwards [(ht_x.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (div_pos one_pos hC_pos)), eventually_ge_atTop 1] with K hKb hK1
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ 2 * K)
  have h5K_le : ((5 * K + 1 : ℕ) : ℝ) ≤ 6 * (K : ℝ) := by exact_mod_cast (by omega : 5 * K + 1 ≤ 6 * K)
  have hl2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hpoly_le : (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * ((5 * K + 1 : ℕ) : ℝ) ≤
      ((Real.log 2) ^ p * (2 ^ p * 6)) * (K : ℝ) ^ (p + 1) := by
    have hp1 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hl2_nn)
      (mul_le_mul_of_nonneg_right hK1_le hl2_nn) p
    calc (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * ((5 * K + 1 : ℕ) : ℝ)
        ≤ (2 * (K : ℝ) * Real.log 2) ^ p * (6 * (K : ℝ)) :=
          mul_le_mul hp1 h5K_le (by positivity) (by positivity)
      _ = ((Real.log 2) ^ p * (2 ^ p * 6)) * (K : ℝ) ^ (p + 1) := by rw [mul_pow, mul_pow, pow_succ]; ring
  have hKb' : (K : ℝ) ^ (p + 1) * Real.exp (-(Real.log 2 / 4 * (K : ℝ))) <
      1 / ((Real.log 2) ^ p * (2 ^ p * 6)) := by
    simpa [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity :
      0 ≤ (K : ℝ) ^ (p + 1) * Real.exp (-(Real.log 2 / 4 * (K : ℝ))))] using hKb
  have hmul_lt := mul_lt_mul_of_pos_left hKb' hC_pos
  rw [mul_one_div_cancel hC_pos.ne'] at hmul_lt
  have h2pow_eq : (2 : ℝ) ^ ((K : ℝ) / 4) = Real.exp ((Real.log 2 / 4) * (K : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [h2pow_eq]
  have hcan : Real.exp (-(Real.log 2 / 4 * (K : ℝ))) * Real.exp ((Real.log 2 / 4) * (K : ℝ)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1 := mul_le_mul_of_nonneg_right hmul_lt.le (Real.exp_pos ((Real.log 2 / 4) * (K : ℝ))).le
  calc (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * ((5 * K + 1 : ℕ) : ℝ)
      ≤ ((Real.log 2) ^ p * (2 ^ p * 6)) * (K : ℝ) ^ (p + 1) := hpoly_le
    _ = (((Real.log 2) ^ p * (2 ^ p * 6)) *
          ((K : ℝ) ^ (p + 1) * Real.exp (-(Real.log 2 / 4 * (K : ℝ))))) *
            Real.exp ((Real.log 2 / 4) * (K : ℝ)) := by
          calc _ = ((Real.log 2) ^ p * (2 ^ p * 6)) * (K : ℝ) ^ (p + 1) * 1 := by ring
            _ = _ := by rw [← hcan]; ring
    _ ≤ 1 * Real.exp ((Real.log 2 / 4) * (K : ℝ)) := h1
    _ = Real.exp ((Real.log 2 / 4) * (K : ℝ)) := one_mul _

private lemma usop_good_shell_summable (C : ℝ) (hC : 0 < C) (p : ℕ) :
    Summable (fun K : ℕ =>
      (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
        ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
          ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K)) := by
  have hgeom : Summable (fun K : ℕ => (2 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ K) :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))).mul_left 2
  have hev_le : ∀ᶠ K : ℕ in atTop,
      (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
        ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
          ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K) ≤
      2 * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ K := by
    filter_upwards [usop_poly_log_le_quarter_eventually p, usop_log_sq_div_eventually hC] with K hpoly hE
    have hnum : (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
        ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
          ((5 * K + 1 : ℕ) : ℝ)) ≤ 2 * (2 : ℝ) ^ ((K : ℝ) / 2) := by
      have hmul := mul_le_mul hE hpoly (by positivity) (by positivity)
      have hadd : (2 : ℝ) ^ ((K : ℝ) / 4) * (2 : ℝ) ^ ((K : ℝ) / 4) = (2 : ℝ) ^ ((K : ℝ) / 2) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      linarith
    have hdiv : (2 : ℝ) ^ ((K : ℝ) / 2) / (2 : ℝ) ^ K = ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ K := by
      rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_sub (by norm_num),
        ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) K,
        ← Real.rpow_mul (by norm_num), one_div, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    calc (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
          ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
            ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K)
        = ((((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
            ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
              ((5 * K + 1 : ℕ) : ℝ))) / (2 : ℝ) ^ K := by ring
      _ ≤ (2 * (2 : ℝ) ^ ((K : ℝ) / 2)) / (2 : ℝ) ^ K := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ K := by rw [← hdiv]; ring
  refine Summable.of_norm_bounded_eventually hgeom (by
    rw [Filter.eventually_cofinite]
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_le
    refine (Set.finite_lt_nat K₀).subset fun K hK => by
      by_contra hge
      apply hK
      have hnn : 0 ≤ (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
          ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
            ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K) := by positivity
      have hle' := hK₀ K (Nat.le_of_not_lt hge)
      change ‖(((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
          ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
            ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K)‖ ≤ 2 * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ K
      rwa [Real.norm_of_nonneg hnn])

private lemma usop_iterShortcut_pow2_mul (y k : ℕ) :
    ∀ j : ℕ, j ≤ k → iterShortcut j (2 ^ k * y) = 2 ^ (k - j) * y
  | 0, _ => by simp [iterShortcut]
  | j + 1, hj => by
      rw [iterShortcut_succ_right, usop_iterShortcut_pow2_mul y k j (by omega)]
      have hev : (2 ^ (k - j) * y) % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) y)
      unfold shortcutStep; simp only [hev, ↓reduceIte]
      rw [show 2 ^ (k - j) = 2 ^ (k - (j + 1)) * 2 by
        rw [← pow_succ, show k - (j + 1) + 1 = k - j by omega], mul_right_comm,
        Nat.mul_div_cancel _ (by decide)]

private lemma usop_syracuse_embeds_strictMono {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ (∀ t : ℕ, iterShortcut (idx t) (u 0) = u t) ∧
      Function.Injective (fun n : ℕ => iterShortcut n (u 0)) := by
  let a_seq : ℕ → ℕ := fun t => (hu.2.2 t).choose
  let idx : ℕ → ℕ := Nat.rec 0 (fun t acc => acc + a_seq t)
  have ha_ge : ∀ t : ℕ, 1 ≤ a_seq t := fun t => (hu.2.2 t).choose_spec.1
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ fun t => by
    change idx t < idx t + a_seq t; have := ha_ge t; omega
  have hemb : ∀ t : ℕ, iterShortcut (idx t) (u 0) = u t := by
    intro t
    induction t with
    | zero => simp [idx, iterShortcut]
    | succ t ih =>
      have hsc : shortcutStep (u t) = 2 ^ (a_seq t - 1) * u (t + 1) := by
        unfold shortcutStep; simp only [show u t % 2 ≠ 0 by have := (hu.1 t).2; omega, ↓reduceIte]
        have hpow : 2 ^ a_seq t = 2 * 2 ^ (a_seq t - 1) := by rw [← pow_succ', Nat.sub_add_cancel (ha_ge t)]
        rw [← (hu.2.2 t).choose_spec.2, hpow, mul_assoc, Nat.mul_div_right _ (by decide)]
      rw [show idx (t + 1) = idx t + (1 + (a_seq t - 1)) by
          change idx t + a_seq t = _; have := ha_ge t; omega,
        iterShortcut_add, ih, iterShortcut_add]
      change iterShortcut (a_seq t - 1) (shortcutStep (u t)) = u (t + 1)
      rw [hsc]
      simpa [Nat.sub_self, pow_zero, one_mul] using
        usop_iterShortcut_pow2_mul (u (t + 1)) (a_seq t - 1) (a_seq t - 1) le_rfl
  have hinj_sc : Function.Injective (fun n : ℕ => iterShortcut n (u 0)) := by
    by_contra hnot
    rw [Function.Injective] at hnot; push Not at hnot
    rcases hnot with ⟨n₁, n₂, heq, hne⟩
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this n₂ n₁ heq.symm hne.symm (by omega)
    let d := n₂ - n₁
    have hd : 1 ≤ d := by omega
    have hper : ∀ q : ℕ, iterShortcut (n₁ + q * d) (u 0) = iterShortcut n₁ (u 0) := by
      intro q; induction q with
      | zero => simp
      | succ q ih =>
        rw [show n₁ + (q + 1) * d = (n₁ + q * d) + d by ring, iterShortcut_add, ih,
          ← iterShortcut_add, show n₁ + d = n₂ by omega, heq]
    have hfin : ∀ n : ℕ, ∃ m < n₁ + d, iterShortcut n (u 0) = iterShortcut m (u 0) := fun n => by
      by_cases hn : n < n₁ + d
      · exact ⟨n, hn, rfl⟩
      · let q := (n - n₁) / d; let r := (n - n₁) % d
        have hr_lt : r < d := Nat.mod_lt _ hd
        have hdm : d * q + r = n - n₁ := Nat.div_add_mod (n - n₁) d
        have hdecomp : n = (n₁ + q * d) + r := by have := Nat.mul_comm q d; omega
        exact ⟨n₁ + r, by omega, by rw [hdecomp, iterShortcut_add, hper q, ← iterShortcut_add, add_comm n₁ r]⟩
    have hcov : Set.univ ⊆ ⋃ m : Fin (n₁ + d), {t : ℕ | iterShortcut (idx t) (u 0) = iterShortcut m.1 (u 0)} :=
      fun t _ => by obtain ⟨m, hm, hmeq⟩ := hfin (idx t); exact Set.mem_iUnion.mpr ⟨⟨m, hm⟩, hmeq⟩
    have hfinite_univ : (Set.univ : Set ℕ).Finite :=
      (Set.finite_iUnion fun m : Fin (n₁ + d) =>
        Set.Subsingleton.finite fun t₁ ht1 t₂ ht2 =>
          hu.2.1 (by rw [← hemb t₁, ← hemb t₂]; exact ht1.trans ht2.symm)).subset hcov
    exact Set.infinite_univ hfinite_univ
  exact ⟨idx, hstrict, hemb, hinj_sc⟩

/-! ## 3. Dyadic-Shell Cardinality Bound & Unconditional Syracuse Harmonic Convergence -/

private lemma usop_nonperiodic_shell_card_bound (h_erg : ExactErgodicQuasiPolylogShellDecay)
    {x₀ : ℕ} (hx : 1 ≤ x₀) (hinj : Function.Injective (fun n : ℕ => iterShortcut n x₀)) :
    ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ (N K : ℕ), 4 ≤ K →
        let M_K : ℝ := Real.exp (C_ε * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ))
        let S_K := (Finset.range N).filter (fun n =>
          2 ^ K ≤ iterShortcut n x₀ ∧ iterShortcut n x₀ < 2 ^ (K + 1))
        (S_K.card : ℝ) ≤
          (2 : ℝ) ^ K * (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) +
          (M_K + 1) * ((5 * K + 1 : ℕ) : ℝ) := by
  obtain ⟨C_ε, hC_pos, hspec⟩ := h_erg (1 / 10) (by norm_num)
  dsimp only at hspec
  rcases hspec with ⟨hshell, _⟩
  refine ⟨C_ε, hC_pos, fun N K hK => ?_⟩
  intro M_K S_K
  let α : ℝ := 2 / (2 - Real.log 3 / Real.log 2) + 1 / 10
  let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
  let τ_ε : ℕ → ℕ := fun n => Nat.floor (α * (Nat.log 2 n : ℝ))
  let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ t ≤ τ_ε n, f_ε n < ((iterShortcut t n : ℕ) : ℝ)}
  let S_bad := S_K.filter (fun n => iterShortcut n x₀ ∈ E_ε)
  let S_good := S_K.filter (fun n => iterShortcut n x₀ ∉ E_ε)
  have hS_split : S_K.card = S_bad.card + S_good.card :=
    (Finset.card_filter_add_card_filter_not (s := S_K) (p := fun n => iterShortcut n x₀ ∈ E_ε)).symm
  have hbad_le : S_bad.card ≤ ((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (· ∈ E_ε)).card := by
    refine Finset.card_le_card_of_injOn (fun n => iterShortcut n x₀) (fun n hn => ?_)
      (fun n₁ _ n₂ _ heq => hinj heq)
    have hn' := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
    exact Finset.mem_coe.mpr (by
      convert Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (Finset.mem_filter.mp hn'.1).2, hn'.2⟩)
  have hbad_R : (S_bad.card : ℝ) ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) := by
    have hdens := hshell K hK
    unfold ergodicShellDensity at hdens
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)] at hdens
    have hbadR : (S_bad.card : ℝ) ≤ ((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (· ∈ E_ε)).card := by
      exact_mod_cast hbad_le
    refine hbadR.trans (le_trans (le_of_eq ?_) (hdens.trans_eq (mul_comm _ _)))
    congr 1; apply congrArg Finset.card; ext x; simp [E_ε, τ_ε, f_ε, α]
  have hgood_hex : ∀ n ∈ S_good,
      ∃ r : ℕ, r < 5 * K + 1 ∧ iterShortcut (n + r) x₀ < Nat.floor M_K + 1 := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hKmem := (Finset.mem_filter.mp hn'.1).2
    have hy_pos : 1 ≤ iterShortcut n x₀ := iterShortcut_pos hx n
    have hex_t : ∃ t ≤ τ_ε (iterShortcut n x₀), ((iterShortcut t (iterShortcut n x₀) : ℕ) : ℝ) ≤
        f_ε (iterShortcut n x₀) := by
      by_contra hnone; push Not at hnone; exact hn'.2 ⟨hy_pos, hnone⟩
    rcases hex_t with ⟨r, hr_le, hr_val⟩
    have hlog_eq : Nat.log 2 (iterShortcut n x₀) = K := le_antisymm
      (Nat.lt_add_one_iff.mp ((Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hKmem.2))
      ((Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hKmem.1)
    have hr_lt_5K : r < 5 * K + 1 := by
      have hα_nn : 0 ≤ α := by
        have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        have hlog : 17 * Real.log 3 < 27 * Real.log 2 := by
          have hl := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 17 < (2 : ℝ) ^ 27)
          rwa [Real.log_pow, Real.log_pow] at hl
        have hratio : Real.log 3 / Real.log 2 < 27 / 17 := (div_lt_iff₀ hl2).mpr (by linarith)
        have hden : 0 < 2 - Real.log 3 / Real.log 2 := by linarith
        dsimp [α]; positivity
      have hmul_lt : α * (Nat.log 2 (iterShortcut n x₀) : ℝ) < ((5 * K + 1 : ℕ) : ℝ) := by
        rw [hlog_eq]
        have h1 := mul_le_mul_of_nonneg_right usop_gamma_add_tenth_lt_five.le (Nat.cast_nonneg K)
        dsimp [α]; push_cast; linarith
      have hfl := (Nat.floor_lt (mul_nonneg hα_nn (Nat.cast_nonneg _))).mpr hmul_lt
      change τ_ε (iterShortcut n x₀) < 5 * K + 1 at hfl
      omega
    have hf_le_MK : f_ε (iterShortcut n x₀) ≤ M_K := by
      have hy_ge16 : (16 : ℝ) ≤ (iterShortcut n x₀ : ℝ) :=
        by exact_mod_cast (le_trans (by norm_num : 16 ≤ 2 ^ 4)
          (le_trans (Nat.pow_le_pow_right (by decide) hK) hKmem.1))
      have hlog_ge : 1 < Real.log (iterShortcut n x₀ : ℝ) := by
        have hl := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (lt_trans usop_exp_one_lt_four (by norm_num)) hy_ge16)
        rwa [Real.log_exp] at hl
      have hlog_lt : Real.log (iterShortcut n x₀ : ℝ) < ((K + 1 : ℕ) : ℝ) * Real.log 2 := by
        have hl := Real.log_lt_log (by positivity) (by exact_mod_cast hKmem.2 : (iterShortcut n x₀ : ℝ) < (2 : ℝ) ^ (K + 1))
        rwa [Real.log_pow] at hl
      have hsq_le := Real.rpow_le_rpow (Real.log_pos hlog_ge).le
        (Real.log_le_log (by linarith) hlog_lt.le) (by norm_num : (0 : ℝ) ≤ 2)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq_le hC_pos.le)
    have hr_val' : ((iterShortcut (n + r) x₀ : ℕ) : ℝ) ≤ M_K := by
      rw [iterShortcut_add]; exact hr_val.trans hf_le_MK
    have hfl_r : iterShortcut (n + r) x₀ ≤ Nat.floor M_K :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mpr hr_val'
    exact ⟨r, hr_lt_5K, by omega⟩
  let phi : ℕ → ℕ × ℕ := fun n =>
    if h : n ∈ S_good then (iterShortcut (n + (hgood_hex n h).choose) x₀, (hgood_hex n h).choose) else (0, 0)
  have hgood_card : S_good.card ≤ (Nat.floor M_K + 1) * (5 * K + 1) := by
    have hmaps : Set.MapsTo phi (S_good : Set ℕ)
        ((Finset.range (Nat.floor M_K + 1) ×ˢ Finset.range (5 * K + 1) : Finset (ℕ × ℕ)) : Set _) := fun n hn => by
      have hn' := Finset.mem_coe.mp hn
      simp only [phi, hn', ↓reduceDIte]
      have hsp := (hgood_hex n hn').choose_spec
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hsp.2, Finset.mem_range.mpr hsp.1⟩)
    have hinj_phi : Set.InjOn phi (S_good : Set ℕ) := fun n₁ hn1 n₂ hn2 heq => by
      have hn1' := Finset.mem_coe.mp hn1; have hn2' := Finset.mem_coe.mp hn2
      simp only [phi, hn1', hn2', ↓reduceDIte, Prod.mk.injEq] at heq
      have hsum := hinj (heq.1.trans (congrArg (fun k => iterShortcut (n₂ + k) x₀) heq.2.symm))
      omega
    simpa [Finset.card_product, Finset.card_range] using Finset.card_le_card_of_injOn phi hmaps hinj_phi
  have hgood_R : (S_good.card : ℝ) ≤ (M_K + 1) * ((5 * K + 1 : ℕ) : ℝ) := by
    have h1 : (S_good.card : ℝ) ≤ ((Nat.floor M_K + 1 : ℕ) : ℝ) * ((5 * K + 1 : ℕ) : ℝ) := by exact_mod_cast hgood_card
    have hfl1 : ((Nat.floor M_K + 1 : ℕ) : ℝ) ≤ M_K + 1 := by
      push_cast; linarith [Nat.floor_le (Real.exp_pos (C_ε * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ))).le]
    exact h1.trans (mul_le_mul_of_nonneg_right hfl1 (Nat.cast_nonneg _))
  have htot : (S_K.card : ℝ) = (S_bad.card : ℝ) + (S_good.card : ℝ) := by exact_mod_cast hS_split
  linarith

private lemma usop_shortcut_log_pow_summable (h_erg : ExactErgodicQuasiPolylogShellDecay)
    {x₀ : ℕ} (hx : 1 ≤ x₀) (hinj : Function.Injective (fun n : ℕ => iterShortcut n x₀)) (p : ℕ) :
    Summable (fun n : ℕ => (Real.log ((iterShortcut n x₀ : ℕ) : ℝ)) ^ p /
        ((iterShortcut n x₀ : ℕ) : ℝ)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (Real.log ((iterShortcut n x₀ : ℕ) : ℝ)) ^ p /
        ((iterShortcut n x₀ : ℕ) : ℝ) ≤ C := by
  obtain ⟨C_ε, hC_pos, hshell_bd⟩ := usop_nonperiodic_shell_card_bound h_erg hx hinj
  let g_bad : ℕ → ℝ := fun K =>
    (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))
  let g_good : ℕ → ℝ := fun K =>
    (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
      ((Real.exp (C_ε * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
        ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K)
  have hg_bad_sum := usop_bad_shell_summable p
  have hg_good_sum := usop_good_shell_summable C_ε hC_pos p
  let C_bound : ℝ := 16 * (Real.log 16) ^ p + (∑' K : ℕ, g_bad K) + (∑' K : ℕ, g_good K) + 1
  have hC_bound_pos : 0 < C_bound := by
    have hlog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    have hb : 0 ≤ ∑' K : ℕ, g_bad K := tsum_nonneg (fun _ => by positivity)
    have hg : 0 ≤ ∑' K : ℕ, g_good K := tsum_nonneg (fun _ => by positivity)
    dsimp [C_bound]; positivity
  have hterm_nn : ∀ n : ℕ,
      0 ≤ (Real.log ((iterShortcut n x₀ : ℕ) : ℝ)) ^ p / ((iterShortcut n x₀ : ℕ) : ℝ) := fun n => by
    have hy1 : (1 : ℝ) ≤ (iterShortcut n x₀ : ℝ) := by exact_mod_cast iterShortcut_pos hx n
    have hlog_nn := Real.log_nonneg hy1; positivity
  have hrange_le : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (Real.log ((iterShortcut n x₀ : ℕ) : ℝ)) ^ p /
        ((iterShortcut n x₀ : ℕ) : ℝ) ≤ C_bound := fun N => by
    let maxVal := (Finset.range N).sup (fun n => iterShortcut n x₀)
    let Kmax := Nat.log 2 maxVal + 1
    let S_low := (Finset.range N).filter (fun n => iterShortcut n x₀ < 16)
    let S_sh : ℕ → Finset ℕ := fun K => (Finset.range N).filter (fun n =>
      2 ^ K ≤ iterShortcut n x₀ ∧ iterShortcut n x₀ < 2 ^ (K + 1))
    have hpart : (Finset.range N : Finset ℕ) = S_low ∪ (Finset.Ico 4 Kmax).biUnion S_sh := by
      ext n; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico,
        Finset.mem_range, S_low, S_sh]
      refine ⟨fun hn => ?_, fun h => by rcases h with ⟨hn, _⟩ | ⟨_, _, hn, _⟩ <;> exact hn⟩
      by_cases hlt16 : iterShortcut n x₀ < 16
      · exact Or.inl ⟨hn, hlt16⟩
      · right
        have hy_pos : 0 < iterShortcut n x₀ := iterShortcut_pos hx n
        have hK4 : 4 ≤ Nat.log 2 (iterShortcut n x₀) :=
          (Nat.le_log_iff_pow_le (by decide : 1 < 2) hy_pos.ne').mpr (by omega)
        have hK_lt : Nat.log 2 (iterShortcut n x₀) < Kmax :=
          Nat.lt_succ_of_le (Nat.log_mono_right (b := 2)
            (Finset.le_sup (f := fun m => iterShortcut m x₀) (Finset.mem_range.mpr hn)))
        exact ⟨Nat.log 2 (iterShortcut n x₀), ⟨hK4, hK_lt⟩, hn, Nat.pow_log_le_self 2 hy_pos.ne',
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩
    have hdisj_low : Disjoint S_low ((Finset.Ico 4 Kmax).biUnion S_sh) := by
      rw [Finset.disjoint_left]; intro n hn1 hn2
      rcases Finset.mem_biUnion.mp hn2 with ⟨K, hK, hnK⟩
      have h16 := (Finset.mem_filter.mp hn1).2
      have hlo := (Finset.mem_filter.mp hnK).2.1
      have h2K : 16 ≤ 2 ^ K := le_trans (by norm_num : 16 ≤ 2 ^ 4)
        (Nat.pow_le_pow_right (by decide) (Finset.mem_Ico.mp hK).1)
      omega
    have hdisj_sh : Set.PairwiseDisjoint (Finset.Ico 4 Kmax : Set ℕ) S_sh := by
      intro K₁ _ K₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n hn1 hn2
      have h1 := (Finset.mem_filter.mp hn1).2; have h2 := (Finset.mem_filter.mp hn2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : K₁ + 1 ≤ K₂); omega
      · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : K₂ + 1 ≤ K₁); omega
    have hlow_le : ∑ n ∈ S_low, (Real.log ((iterShortcut n x₀ : ℕ) : ℝ)) ^ p /
        ((iterShortcut n x₀ : ℕ) : ℝ) ≤ 16 * (Real.log 16) ^ p := by
      have hcard_low : S_low.card ≤ 16 := by
        simpa [Finset.card_range] using Finset.card_le_card_of_injOn (fun n => iterShortcut n x₀)
          (fun n hn => Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2))
          (fun n₁ _ n₂ _ heq => hinj heq)
      have hterm : ∑ n ∈ S_low, (Real.log ((iterShortcut n x₀ : ℕ) : ℝ)) ^ p /
          ((iterShortcut n x₀ : ℕ) : ℝ) ≤ (S_low.card : ℝ) * (Real.log 16) ^ p := by
        calc _ ≤ ∑ _n ∈ S_low, (Real.log 16) ^ p := Finset.sum_le_sum fun n hn => by
                have hy1 : (1 : ℝ) ≤ (iterShortcut n x₀ : ℝ) := by exact_mod_cast iterShortcut_pos hx n
                have hy_lt : (iterShortcut n x₀ : ℝ) ≤ 16 := by exact_mod_cast (Finset.mem_filter.mp hn).2.le
                have hpow_le := pow_le_pow_left₀ (Real.log_nonneg hy1) (Real.log_le_log (by positivity) hy_lt) p
                exact (div_le_self (by positivity) hy1).trans hpow_le
          _ = (S_low.card : ℝ) * (Real.log 16) ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
      exact hterm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_low) (by positivity))
    have hsh_le : ∀ K ∈ Finset.Ico 4 Kmax,
        ∑ n ∈ S_sh K, (Real.log ((iterShortcut n x₀ : ℕ) : ℝ)) ^ p /
            ((iterShortcut n x₀ : ℕ) : ℝ) ≤ g_bad K + g_good K := fun K hKmem => by
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hterm : ∑ n ∈ S_sh K, (Real.log ((iterShortcut n x₀ : ℕ) : ℝ)) ^ p /
            ((iterShortcut n x₀ : ℕ) : ℝ) ≤
          (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * (((S_sh K).card : ℝ) / (2 : ℝ) ^ K) := by
        calc _ ≤ ∑ _n ∈ S_sh K, (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p / (2 : ℝ) ^ K :=
                Finset.sum_le_sum fun n hn => by
                  have hmem := (Finset.mem_filter.mp hn).2
                  have hlo : (2 : ℝ) ^ K ≤ (iterShortcut n x₀ : ℝ) := by exact_mod_cast hmem.1
                  have hhi : (iterShortcut n x₀ : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast hmem.2
                  have hy_pos : (0 : ℝ) < (iterShortcut n x₀ : ℝ) := by exact_mod_cast iterShortcut_pos hx n
                  have hlog_nn := Real.log_nonneg (by exact_mod_cast iterShortcut_pos hx n : (1 : ℝ) ≤ (iterShortcut n x₀ : ℝ))
                  have hlog_le : Real.log ((iterShortcut n x₀ : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * Real.log 2 := by
                    have hl := Real.log_lt_log hy_pos hhi; rw [Real.log_pow] at hl; exact hl.le
                  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hlog_nn hlog_le p) h2K_pos hlo
          _ = (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * (((S_sh K).card : ℝ) / (2 : ℝ) ^ K) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hbd := div_le_div_of_nonneg_right (hshell_bd N K (Finset.mem_Ico.mp hKmem).1) h2K_pos.le
      have hmul := mul_le_mul_of_nonneg_left hbd
        (show 0 ≤ (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p by positivity)
      exact hterm.trans (hmul.trans_eq (by dsimp [g_bad, g_good]; field_simp [h2K_pos.ne']))
    have hsum_sh_le : ∑ K ∈ Finset.Ico 4 Kmax, ∑ n ∈ S_sh K,
        (Real.log ((iterShortcut n x₀ : ℕ) : ℝ)) ^ p / ((iterShortcut n x₀ : ℕ) : ℝ) ≤
          (∑' K : ℕ, g_bad K) + (∑' K : ℕ, g_good K) :=
      (Finset.sum_le_sum hsh_le).trans (by
        rw [Finset.sum_add_distrib]
        exact add_le_add (hg_bad_sum.sum_le_tsum _ (fun _ _ => by positivity))
          (hg_good_sum.sum_le_tsum _ (fun _ _ => by positivity)))
    have hsum_eq : ∑ n ∈ Finset.range N, (Real.log ((iterShortcut n x₀ : ℕ) : ℝ)) ^ p /
          ((iterShortcut n x₀ : ℕ) : ℝ) =
        ∑ n ∈ S_low, (Real.log ((iterShortcut n x₀ : ℕ) : ℝ)) ^ p / ((iterShortcut n x₀ : ℕ) : ℝ) +
          ∑ K ∈ Finset.Ico 4 Kmax, ∑ n ∈ S_sh K,
            (Real.log ((iterShortcut n x₀ : ℕ) : ℝ)) ^ p / ((iterShortcut n x₀ : ℕ) : ℝ) := by
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj_low, Finset.sum_biUnion hdisj_sh]
    rw [hsum_eq]; dsimp [C_bound]; linarith
  exact ⟨summable_of_sum_range_le hterm_nn hrange_le, C_bound, hC_bound_pos, hrange_le⟩

/-- **Tier 3C Stage 1 Unconditional Harmonic & Log-Power Convergence from Ergodic Shell Decay:** -/
theorem exact_ergodic_shell_decay_implies_syracuse_harmonic_convergence
    (h_erg : ExactErgodicQuasiPolylogShellDecay) {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
    (∀ p : ℕ, Summable (fun t : ℕ => (Real.log (u t : ℝ)) ^ p / (u t : ℝ))) := by
  obtain ⟨idx, hstrict, hemb, hinj_sc⟩ := usop_syracuse_embeds_strictMono hu
  obtain ⟨hsumm0, C, hC_pos, hbd⟩ := usop_shortcut_log_pow_summable h_erg (hu.1 0).1 hinj_sc 0
  have hsumm_u : Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ)) :=
    (hsumm0.comp_injective hstrict.injective).congr fun t => by simp [Function.comp_apply, hemb t]
  have hC_bd : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C := fun M => by
    let N := idx M + 1
    have hsub : Finset.image idx (Finset.Icc 1 M) ⊆ Finset.range N := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      exact Finset.mem_range.mpr (by have := hstrict.monotone (Finset.mem_Icc.mp ht).2; dsimp [N]; omega)
    calc ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ)
        = ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / ((iterShortcut (idx t) (u 0) : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun t _ => by rw [hemb t]
      _ = ∑ n ∈ Finset.image idx (Finset.Icc 1 M), (1 : ℝ) / ((iterShortcut n (u 0) : ℕ) : ℝ) := by
            symm
            exact Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / ((iterShortcut n (u 0) : ℕ) : ℝ))
              fun a _ b _ hab => hstrict.injective hab
      _ ≤ ∑ n ∈ Finset.range N, (1 : ℝ) / ((iterShortcut n (u 0) : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ n ∈ Finset.range N, (Real.log ((iterShortcut n (u 0) : ℕ) : ℝ)) ^ 0 /
            ((iterShortcut n (u 0) : ℕ) : ℝ) := by simp
      _ ≤ C := hbd N
  have hlogp : ∀ p : ℕ, Summable (fun t : ℕ => (Real.log (u t : ℝ)) ^ p / (u t : ℝ)) := fun p => by
    obtain ⟨hsummp, _⟩ := usop_shortcut_log_pow_summable h_erg (hu.1 0).1 hinj_sc p
    exact (hsummp.comp_injective hstrict.injective).congr fun t => by simp [Function.comp_apply, hemb t]
  exact ⟨hsumm_u, ⟨C, hC_pos, hC_bd⟩, hlogp⟩

/-! ## 4. Principal Declarations `#537` & `#538` -/

/-- **Principal Declaration `#537` (`Track 84A`: Unconditional Supercritical Tier 3C Promotion Suite):**
Given `ExactErgodicQuasiPolylogShellDecay` (proved unconditionally in `PostTaoBridge`), discharges
the harmonic convergence hypothesis `∑_{t ∈ [1, M]} 1 / u(t) ≤ C` for every non-periodic
Syracuse orbit `u` and promotes the Campaigns 61–70 supercritical suite (`#440`, `#447`, `#452`,
`#453`, `#458`, `#464`, `#491`) plus `(log u(t))^p / u(t)` summability unconditionally. -/
theorem unconditional_supercritical_tier3c_promotion_suite
    (h_erg : ExactErgodicQuasiPolylogShellDecay)
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ)) ∧
    (∀ p : ℕ, Summable (fun t : ℕ => (Real.log (u t : ℝ)) ^ p / (u t : ℝ))) ∧
    ∃ C : ℝ, 0 < C ∧ (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
      ((∀ K : ℕ, (2 : ℝ) ^ (∑ i ∈ Finset.range K, syrExp u hu i) * (u K : ℝ) <
          (3 : ℝ) ^ K * syrArchimedeanLimit u hu) ∧
        (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
          ((∑ i ∈ Finset.range K, syrExp u hu i : ℕ) : ℝ) / (K : ℝ) <
            Real.log 3 / Real.log 2 + ε)) ∧
      (∀ {N : ℕ}, 5 ≤ u N → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
        (∀ K : ℕ, 1 ≤ K → 2 ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) < 3 ^ K) ∨
        (Real.log (1 + 2 / ((u N : ℝ) + 1)) < syrValleyHarmonicTail u hu N ∧
          (1 : ℝ) / (u N : ℝ) < syrValleyHarmonicTail u hu N)) ∧
      (∀ N : ℕ,
        Summable (fun k : ℕ => (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1)) ∧
        ((3 / 4 : ℝ) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N ≤
          ∑' k : ℕ, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1)) ∧
        (∑' k : ℕ, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) ≤
          Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N) ∧
        (∀ S : Finset ℕ, (∀ k ∈ S, 3 ^ (k + 1) ≤ 2 ^ syrDeltaS hu N (k + 1)) →
          (S.card : ℝ) ≤
            Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N)) ∧
      ((∀ (N K : ℕ), padicValNat 2 (u N + 1) ≤ K →
          let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
          0 < Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) -
              ((K : ℝ) * Real.log 3 - (ΔS : ℝ) * Real.log 2) ∧
          Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) -
              ((K : ℝ) * Real.log 3 - (ΔS : ℝ) * Real.log 2) < syrValleyHarmonicTail u hu N) ∧
        (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
          |Real.log ((u K : ℝ) + 1) / (K : ℝ) +
              ((∑ i ∈ Finset.range K, syrExp u hu i : ℕ) : ℝ) * Real.log 2 / (K : ℝ) - Real.log 3| < ε)) ∧
      (∀ {N : ℕ}, 1 ≤ N → ∀ K : ℕ,
        ((2 : ℝ) ^ syrDeltaS hu N K * ((u (N + K) : ℝ) + 1) ≤
          Real.exp (syrValleyHarmonicTail u hu N) * (3 : ℝ) ^ K * ((u N : ℝ) + 1)) ∧
        (7 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N)) ≤
          towerEigVec (K + 1) (u (N + K)) / (u (N + K) : ℝ)) ∧
        (∀ D : ℕ, K + 1 ≤ D →
          7 / ((D : ℝ) * ((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N)) ≤
            spineFullCesaroPot (u (N + K)) D)) ∧
      (((∀ N : ℕ, 0 < syrFullHarmonicTail u N) ∧ Tendsto (syrFullHarmonicTail u) atTop (nhds 0)) ∧
        (∀ (N : ℕ) (B : ℝ), 0 < B → ∀ S : Finset ℕ,
          (∀ k ∈ S, (u (N + k + 1) : ℝ) ≤ B) → (S.card : ℝ) ≤ B * syrFullHarmonicTail u N) ∧
        (∀ (N : ℕ) (S : Finset ℕ), S.Nonempty →
          ∃ k ∈ S, (S.card : ℝ) / syrFullHarmonicTail u N ≤ (u (N + k + 1) : ℝ)) ∧
        (∀ M_slope : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ S : Finset ℕ, S.Nonempty →
          ∃ k ∈ S, M_slope * (S.card : ℝ) ≤ (u (N + k + 1) : ℝ)) ∧
        (∀ (N : ℕ) (η : ℝ), 0 < η → ∀ S : Finset ℕ,
          (∀ k ∈ S, η ≤ (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1)) →
          (S.card : ℝ) ≤
            (1 / η) * Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N)) ∧
      (∀ {N₁ : ℕ}, 1 ≤ N₁ → ∀ {η : ℝ}, 0 < η →
        (∀ H₀ : ℕ, 2 ≤ H₀ → ∃ H : ℕ, H₀ ≤ H ∧ η ≤ spineFullRieszC2Pot (u N₁) H) →
        (∀ N₂ : ℕ, N₁ ≤ N₂ → ∀ H₀ : ℕ, 2 ≤ H₀ → ∃ H : ℕ, H₀ ≤ H ∧
          ((1 / 2) * Real.exp (-(2 / 3 * C)) * η) / 2 < spineFullRieszC2Pot (u N₂) H) ∧
        (∃ δ_star : ℝ, 0 < δ_star ∧ ∀ N₂ : ℕ, N₁ ≤ N₂ → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
          δ_star * (X : ℝ) < (seedReachCount (ReachesSeed (u N₂)) X : ℝ)) ∧
        ¬ AlmostAllBoundedOrbits) ∧
      (∀ {N : ℕ}, 1 ≤ N → ∀ K : ℕ,
        (2 : ℝ) ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) * (u (N + K) : ℝ) ≤
          Real.exp ((1 / 3 : ℝ) * C) * (3 : ℝ) ^ K * (u N : ℝ)) ∧
      ((∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, tameIdeleNorm (u t) ≤ C) ∧
        (∀ {N : ℕ}, 1 ≤ N → ∀ K : ℕ,
          -Real.log (tameIdeleNorm (u (N + K))) ≤
            (1 / 3 : ℝ) * C + (K : ℝ) * Real.log 3 -
              (∑ j ∈ Finset.range K, syrExp u hu (N + j) : ℕ) * Real.log 2 +
              Real.log (u N : ℝ))) := by
  obtain ⟨hsumm, ⟨C, hC_pos, hser⟩, hlogp⟩ :=
    exact_ergodic_shell_decay_implies_syracuse_harmonic_convergence h_erg hu
  refine ⟨hsumm, hlogp, C, hC_pos, hser, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact supercritical_asymptotic_halving_starvation hu hC_pos hser
  · intro N hN5 hrec
    exact supercritical_post_record_forever_cone_or_linear_tail_dichotomy hu hC_pos hser hN5 hrec
  · intro N
    exact supercritical_cone_series_sandwich_exit_summability_and_parity_free_abc.1 hu hC_pos hser N
  · exact supercritical_two_sided_log_growth_starvation_law hu hC_pos hser
  · intro N hN K
    exact supercritical_diagonal_spine_tower_density_floor hu hC_pos hser hN K
  · exact supercritical_sublevel_occupation_and_linear_rank_growth hu hC_pos hser
  · intro N₁ hN₁ η hη hpos
    exact supercritical_single_node_riesz_propagates_to_global_nat_density hu hC_pos hser hN₁ hη hpos
  · intro N hN K
    exact adelic_rational_product_formula_and_multivalley_height_rigidity.2.2.1 hu hC_pos hser hN K
  · exact supercritical_tame_idele_norm_height_law hu hC_pos hser

/-- **Principal Declaration `#538` (`Track 84A`: Frontier Cycle Super-Polynomial Shell Confinement):**
For every `W : FrontierCycleWitness`, every iterate `iterShortcut t W.x_min` in a dyadic shell
`[2^K, 2^(K+1))` (`K ≥ 4`) whose quasi-polylogarithmic threshold `M(K)` sits strictly below `W.x_min`
is unconditionally forced into the ergodic exceptional set `E_ε` (`ergodicShellDensity E_ε K ≤ 2^{-(⌊log₂ K⌋ + 1)²}`). -/
theorem frontier_cycle_superpoly_shell_forced_into_ergodic_exceptional_set
    (h_erg : ExactErgodicQuasiPolylogShellDecay) :
    ∃ C_ε : ℝ, 0 < C_ε ∧
      let α : ℝ := 2 / (2 - Real.log 3 / Real.log 2) + 1 / 10
      let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
      let τ_ε : ℕ → ℕ := fun n => Nat.floor (α * (Nat.log 2 n : ℝ))
      let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ t ≤ τ_ε n, f_ε n < ((iterShortcut t n : ℕ) : ℝ)}
      (∀ K : ℕ, 4 ≤ K →
        ergodicShellDensity E_ε K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) ∧
      ∀ (W : FrontierCycleWitness) (K t : ℕ), 4 ≤ K →
        Real.exp (C_ε * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) < (W.x_min : ℝ) →
        2 ^ K ≤ iterShortcut t W.x_min → iterShortcut t W.x_min < 2 ^ (K + 1) →
        iterShortcut t W.x_min ∈ E_ε := by
  obtain ⟨C_ε, hC_pos, hspec⟩ := h_erg (1 / 10) (by norm_num)
  dsimp only at hspec
  refine ⟨C_ε, hC_pos, hspec.1, fun W K t hK hMK hlo hhi => ?_⟩
  have hy_pos : 1 ≤ iterShortcut t W.x_min := by have := W.hmin t; omega
  refine ⟨hy_pos, fun r _ => ?_⟩
  have h16 : (16 : ℝ) ≤ (iterShortcut t W.x_min : ℝ) := by exact_mod_cast
    (le_trans (by norm_num : 16 ≤ 2 ^ 4) (le_trans (Nat.pow_le_pow_right (by decide) hK) hlo))
  have hlog_ge : 1 < Real.log (iterShortcut t W.x_min : ℝ) := by
    have hl := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (lt_trans usop_exp_one_lt_four (by norm_num)) h16)
    rwa [Real.log_exp] at hl
  have hlog_lt : Real.log (iterShortcut t W.x_min : ℝ) < ((K + 1 : ℕ) : ℝ) * Real.log 2 := by
    have hl := Real.log_lt_log (by positivity)
      (by exact_mod_cast hhi : (iterShortcut t W.x_min : ℝ) < (2 : ℝ) ^ (K + 1))
    rwa [Real.log_pow] at hl
  have hsq_le := Real.rpow_le_rpow (Real.log_pos hlog_ge).le
    (Real.log_le_log (by linarith) hlog_lt.le) (by norm_num : (0 : ℝ) ≤ 2)
  have hf_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq_le hC_pos.le)
  have hmin_r : (W.x_min : ℝ) ≤ ((iterShortcut r (iterShortcut t W.x_min) : ℕ) : ℝ) := by
    rw [← iterShortcut_add]; exact_mod_cast W.hmin (t + r)
  exact (hf_le.trans_lt hMK).trans_le hmin_r

end CollatzAnalytic.UnconditionalSupercriticalOrbitPromotionCore

-- APAF Bioinformatics | UnconditionalSupercriticalOrbitPromotionCore.lean | Approved | 2026-12-17
