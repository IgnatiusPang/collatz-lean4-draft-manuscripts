/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
import CollatzAnalytic.AdaptiveBallotSupermartingaleBase
import CollatzAnalytic.AdaptiveQuietStreakAndRidoutH7Base
import CollatzAnalytic.RidoutWeylEquidistributionAndDeltaZeroClearanceCore

/-!
# Actual Strict-Ballot Pruned-Tree Weyl Equidistribution & Free-Step Annihilation (`#602` Core)

Moves `#601`'s `δ = 0` Weyl-equidistribution & `100.000%` fixed-window clearance directly from
the Cramér Bernoulli model `μ_B` onto the **actual unweighted Collatz strict-ballot tree** `C_L`:
- `strict_ballot_gt_Jmax_of_depth` (eliminates Step A drift tail automatically)
- `ballotAdaptU2_le_of_depth_bound` (convexity propagation from `[T_thr, T_thr + 4]` to root)
- `ridout_ballotAdaptU2_tendsto_zero_odd` (uniform-in-`L ≥ L_eff` decay)
- `ridout_actual_ballot_tree_fourier_tendsto_zero_all_nonzero` (`∀ r ≠ 0`, `ballotNu 0 0 L r → 0`)
- `ridout_actual_ballot_tree_weyl_equidistribution` (`∀ c ≠ 0`, all finite trig polynomials on `C_L`)
- `ridout_actual_ballot_tree_fixed_window_clearance` (`100.000%` `[1, 2^K)` clearance on `C_L`)
- Principal declaration `#602`:
  `actual_strict_ballot_tree_weyl_equidistribution_and_fork_annihilation_core`

Scientific scope: `0`-axiom tree-branching & `36.9%` free-step annihilation theorems plus `Side A`
conditional (`n = 1` Ridout via `#598`'s `SchlickeweiSAdicSubspaceProp`) Weyl equidistribution at
`δ = 0` directly on actual `C_L`. Explicitly **NOT** a crossing of `#595`'s linear `δ = 0.06`
ceiling (`96.693%`, `DE-0257`, `DE-0259`) or a closure of the open aperiodic Collatz core
(`#596` / `#599`).
-/

namespace CollatzAnalytic.ActualBallotTreeWeylEquidistributionCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.SchlickeweiOrderedSlackBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
open CollatzAnalytic.RidoutWeylEquidistributionAndDeltaZeroClearanceCore
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.AdaptiveQuietStreakAndRidoutH7Base

/-! ## 1. Automatic Depth Clearance (`2 * (J_max + 1) ≤ t → J_max < m`) -/

/-- Strict ballot forces `J_max < m` automatically at every depth `t ≥ 2 * (J_max + 1)`
(using only `3 < 4`), eliminating Step A's drift tail completely. -/
lemma strict_ballot_gt_Jmax_of_depth {J_max t m : ℕ}
    (hle : 2 ^ t ≤ 3 ^ m) (ht : 2 * (J_max + 1) ≤ t) : J_max < m := by
  by_contra hnot
  have hm : m ≤ J_max := by omega
  have h1 : 3 ^ m ≤ 3 ^ J_max := Nat.pow_le_pow_right (by decide) hm
  have h2 : 3 ^ J_max < 4 ^ (J_max + 1) := by
    calc 3 ^ J_max ≤ 4 ^ J_max := Nat.pow_le_pow_left (by decide) J_max
      _ < 4 ^ (J_max + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have h3 : 4 ^ (J_max + 1) = 2 ^ (2 * (J_max + 1)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h4 : 2 ^ (2 * (J_max + 1)) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  omega

/-- Convexity propagation from the depth band `[T_thr, T_thr + 4]` back to any earlier alive node. -/
lemma ballotAdaptU2_le_of_depth_bound (L L_eff r T_thr : ℕ) (M : ℝ)
    (hL : L_eff ≤ L) (hT : T_thr + 16 ≤ L_eff)
    (hdep : ∀ t m : ℕ, T_thr ≤ t → t ≤ T_thr + 4 → 2 ^ t ≤ 3 ^ m → m ≤ t →
      ballotAdaptU2 L L_eff t m r ≤ M) :
    ∀ (gap t m : ℕ), T_thr - t ≤ gap → t ≤ T_thr + 4 → 2 ^ t ≤ 3 ^ m → m ≤ t →
      ballotAdaptU2 L L_eff t m r ≤ M := by
  intro gap
  induction gap with
  | zero =>
      intro t m hgap ht_hi hle hmt
      exact hdep t m (by omega) ht_hi hle hmt
  | succ gap ih =>
      intro t m hgap ht_hi hle hmt
      by_cases ht_ge : T_thr ≤ t
      · exact hdep t m ht_ge ht_hi hle hmt
      · have hrange : t + 16 ≤ L_eff ∧ L_eff ≤ L := ⟨by omega, hL⟩
        unfold ballotAdaptU2
        simp only [hrange]
        set b := forcedOnes t m
        set t₁ := t + b
        set m₁ := m + b
        set t₂ := t₁ + 2
        have hb := forcedOnes_le_two t m
        have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
        have ht2_hi : t₂ ≤ T_thr + 4 := by omega
        have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
          have h1 : 2 ^ t₂ < 3 ^ (m₁ + 1) := by
            rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
          exact h1.le
        have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) := le_trans hle_m1 (Nat.pow_le_pow_right (by decide) (by omega))
        have hih1 := ih t₂ (m₁ + 1) (by omega) ht2_hi hle_m1 (by omega)
        have hih2 := ih t₂ (m₁ + 2) (by omega) ht2_hi hle_m2 (by omega)
        have hcnt_eq : ballotCount t₁ m₁ (L - t₁) =
            (if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0) +
            2 * ballotCount t₂ (m₁ + 1) (L - t₂) +
            ballotCount t₂ (m₁ + 2) (L - t₂) := by
          have hlen : L - t₁ = (L - t₂) + 2 := by omega
          rw [hlen]; exact ballotCount_two_step_interior hint
        have hcnt_pos : (0 : ℝ) < (ballotCount t₁ m₁ (L - t₁) : ℝ) := by
          exact_mod_cast ballotCount_pos_of_ge
            (le_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : t₁ < t₁ + 1)) hint.le))
        set w0 : ℝ := ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
        set w1 : ℝ := (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
        set w2 : ℝ := (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
        have hsum_one : w0 + 2 * w1 + w2 = 1 := by
          have hcr : (ballotCount t₁ m₁ (L - t₁) : ℝ) =
              ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) +
              2 * (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) +
              (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) := by exact_mod_cast hcnt_eq
          dsimp only [w0, w1, w2]; field_simp [ne_of_gt hcnt_pos]; linarith
        have h0_bd : w0 * ballotAdaptU2 L L_eff t₂ m₁ r ≤ w0 * M := by
          dsimp only [w0]; split_ifs with ha
          · exact mul_le_mul_of_nonneg_left (ih t₂ m₁ (by omega) ht2_hi ha.le (by omega)) (by positivity)
          · simp
        have hcos : |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))| ≤ 1 :=
          Real.abs_cos_le_one _
        have hu1_nn := ballotAdaptU2_nonneg L L_eff t₂ (m₁ + 1) r
        have hd01_nn : 0 ≤ w1 := by dsimp only [w1]; positivity
        have hd11_nn : 0 ≤ w2 := by dsimp only [w2]; positivity
        calc w0 * ballotAdaptU2 L L_eff t₂ m₁ r +
              (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
                ballotAdaptU2 L L_eff t₂ (m₁ + 1) r +
              w2 * ballotAdaptU2 L L_eff t₂ (m₁ + 2) r
            ≤ w0 * M + 2 * w1 * M + w2 * M := by
                have hm1 : (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
                    ballotAdaptU2 L L_eff t₂ (m₁ + 1) r ≤ 2 * w1 * M := by
                  calc _ ≤ (2 * w1 * 1) * ballotAdaptU2 L L_eff t₂ (m₁ + 1) r :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) hu1_nn
                    _ ≤ 2 * w1 * M := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hih1 (by positivity)
                have hm2 : w2 * ballotAdaptU2 L L_eff t₂ (m₁ + 2) r ≤ w2 * M :=
                  mul_le_mul_of_nonneg_left hih2 hd11_nn
                linarith
          _ = M := by linear_combination M * hsum_one

/-! ## 2. Uniform Odd Decay, All Non-Zero `r`, Weyl Equidistribution, & `[1, 2^K)` Clearance -/

/-- **Ridout Uniform-in-`L ≥ L_eff` Decay on `ballotAdaptU2` for Every Odd `r`.** -/
theorem ridout_ballotAdaptU2_tendsto_zero_odd
    (hSch : SchlickeweiSAdicSubspaceProp)
    {r : ℕ} (hr_odd : Odd r) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L L_eff : ℕ, L₀ ≤ L_eff → L_eff ≤ L →
      ballotAdaptU2 L L_eff 0 0 r < η := by
  intro η hη
  set c_lam : ℝ := -Real.log lamBal
  have hclam_pos : 0 < c_lam := by
    have := Real.log_neg lamBal_pos lamBal_lt_one; linarith
  set T_need : ℝ := max 1 (Real.log (2 / η) / c_lam)
  have hTneed_pos : 0 < T_need := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set ε : ℝ := min (1 / 4 : ℝ) (1 / (64 * T_need))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 / 2 := by linarith [min_le_left (1 / 4 : ℝ) (1 / (64 * T_need))]
  obtain ⟨J_max, C_rad, hC_nn, hcap_all⟩ :=
    ridout_caps_qAh7_of_schlickewei hSch hr_odd hε_pos hε_lt
  set T_thr : ℕ := 2 * (J_max + 1)
  set L₀ : ℕ := max (8 * T_thr + 128) (Nat.ceil (max (4 * (C_rad + 2) / ε) (64 * T_need)))
  refine ⟨L₀, fun L L_eff hL_eff hLe => ?_⟩
  set d_max : ℕ := Nat.floor ((3 / 2 : ℝ) * ε * (L_eff : ℝ) + C_rad)
  set γ : ℝ := lamBal ^ ((1 : ℝ) / ((d_max + 1 : ℕ) : ℝ))
  set M : ℝ := γ ^ ((L_eff : ℝ) / 8 - 4 - (d_max : ℝ))
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos lamBal_pos _
  have hγ_le1 : γ ≤ 1 := Real.rpow_le_one lamBal_pos.le lamBal_lt_one.le (by positivity)
  have hL_ge_big : 8 * T_thr + 128 ≤ L_eff := le_trans (le_max_left _ _) hL_eff
  have hdep : ∀ t m : ℕ, T_thr ≤ t → t ≤ T_thr + 4 → 2 ^ t ≤ 3 ^ m → m ≤ t →
      ballotAdaptU2 L L_eff t m r ≤ M := by
    intro t m ht ht_hi hle hmt
    have hdec := ballotAdaptU2_bounded_streak_decay L L_eff r d_max hLe t m hle hmt
      (fun t' m' ht' hm' hmt' =>
        Nat.le_floor (hcap_all L_eff t' m' hm' hmt' (strict_ballot_gt_Jmax_of_depth hm' (by omega))))
    refine hdec.trans ?_
    refine Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_le1 ?_
    have hqt_le : (qAh7 L_eff r t m : ℝ) ≤ (d_max : ℝ) := by
      exact_mod_cast Nat.le_floor (hcap_all L_eff t m hle hmt (strict_ballot_gt_Jmax_of_depth hle ht))
    have hlen_ge : (L_eff : ℝ) / 2 ≤ ((L_eff - t : ℕ) : ℝ) := by
      have h1 : L_eff ≤ 2 * (L_eff - t) := by omega
      have : (L_eff : ℝ) ≤ 2 * ((L_eff - t : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    linarith
  have hroot := ballotAdaptU2_le_of_depth_bound L L_eff r T_thr M hLe (by omega) hdep
    T_thr 0 0 le_rfl (by omega) (by norm_num) le_rfl
  refine hroot.trans_lt ?_
  have hB_r : (4 * (C_rad + 2) / ε) ≤ (L_eff : ℝ) := by
    have : Nat.ceil (max (4 * (C_rad + 2) / ε) (64 * T_need)) ≤ L_eff :=
      le_trans (le_max_right _ _) hL_eff
    exact le_trans (le_max_left _ _) (le_trans (Nat.le_ceil _) (by exact_mod_cast this))
  have hd_ub : ((d_max + 1 : ℕ) : ℝ) ≤ 2 * ε * (L_eff : ℝ) := by
    have hfl_le : (d_max : ℝ) ≤ (3 / 2 : ℝ) * ε * (L_eff : ℝ) + C_rad := Nat.floor_le (by positivity)
    have hC_le : C_rad + 1 ≤ (1 / 2 : ℝ) * ε * (L_eff : ℝ) := by
      have := (div_le_iff₀ hε_pos).mp hB_r; linarith
    push_cast; linarith
  have hL128 : (128 : ℝ) ≤ (L_eff : ℝ) := by exact_mod_cast (by omega : 128 ≤ L_eff)
  have hε_small : 2 * ε ≤ 1 / 32 := by
    have hT1 : (1 : ℝ) ≤ T_need := le_max_left _ _
    have hε_t : ε ≤ 1 / (64 * T_need) := min_le_right _ _
    have : 1 / (64 * T_need) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hd_small : (d_max : ℝ) ≤ (L_eff : ℝ) / 32 := by
    have : (d_max : ℝ) ≤ ((d_max + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hT_lb : (L_eff : ℝ) / 32 ≤ (L_eff : ℝ) / 8 - 4 - (d_max : ℝ) := by linarith
  have hexp_ge : T_need ≤ ((L_eff : ℝ) / 8 - 4 - (d_max : ℝ)) / ((d_max + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((d_max + 1 : ℕ) : ℝ))]
    have hε_t : ε ≤ 1 / (64 * T_need) := min_le_right _ _
    have h1 : T_need * ε ≤ 1 / 64 := by
      have := mul_le_mul_of_nonneg_left hε_t hTneed_pos.le
      have hsimp : T_need * (1 / (64 * T_need)) = 1 / 64 := by field_simp [ne_of_gt hTneed_pos]
      linarith
    have hmul : T_need * (2 * ε * (L_eff : ℝ)) ≤ (L_eff : ℝ) / 32 := by nlinarith
    have := mul_le_mul_of_nonneg_left hd_ub hTneed_pos.le
    linarith
  have hlog_M : Real.log M ≤ -Real.log (2 / η) := by
    have hM_eq : M = lamBal ^ (((L_eff : ℝ) / 8 - 4 - (d_max : ℝ)) / ((d_max + 1 : ℕ) : ℝ)) := by
      dsimp only [M, γ]; rw [← Real.rpow_mul lamBal_pos.le]; congr 1; ring
    rw [hM_eq, Real.log_rpow lamBal_pos]
    have hT_ge : Real.log (2 / η) / c_lam ≤ T_need := le_max_right _ _
    have := mul_le_mul_of_nonneg_right (hT_ge.trans hexp_ge) hclam_pos.le
    rw [div_mul_cancel₀ _ (ne_of_gt hclam_pos)] at this
    dsimp only [c_lam] at this
    linarith
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hγ_pos _
  have hinv : Real.log η = -Real.log (1 / η) := by
    rw [one_div, Real.log_inv, neg_neg]
  have hlt12 : Real.log (1 / η) < Real.log (2 / η) :=
    Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by norm_num) hη)
  exact (Real.log_lt_log_iff hM_pos hη).mp (by linarith)

/-- **Actual Strict-Ballot Tree Vanishing for All Non-Zero `r : ℤ` (Odd & Even):**
Under `SchlickeweiSAdicSubspaceProp`, `ballotNu 0 0 L (r : ZMod (2^L)) → 0` for every `r ≠ 0`. -/
theorem ridout_actual_ballot_tree_fourier_tendsto_zero_all_nonzero
    (hSch : SchlickeweiSAdicSubspaceProp) {r : ℤ} (hr : r ≠ 0) :
    Filter.Tendsto (fun L : ℕ => ballotNu 0 0 L (r : ZMod (2 ^ L))) Filter.atTop (nhds 0) := by
  have hex : ∃ (v r_odd : ℕ), Odd r_odd ∧ r.natAbs = 2 ^ v * r_odd := by
    have hn_ne : r.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr
    refine ⟨r.natAbs.factorization 2, r.natAbs / 2 ^ (r.natAbs.factorization 2), ?_,
      (Nat.mul_div_cancel' (Nat.ordProj_dvd r.natAbs 2)).symm⟩
    have hnot2 : ¬ 2 ∣ (r.natAbs / 2 ^ (r.natAbs.factorization 2)) := by
      intro hd
      have h2v1 : 2 ^ (r.natAbs.factorization 2 + 1) ∣ r.natAbs := by
        have hfac := (Nat.mul_div_cancel' (Nat.ordProj_dvd r.natAbs 2)).symm
        conv_rhs => rw [hfac]
        rw [pow_succ]
        exact mul_dvd_mul_left _ hd
      have hle := (Nat.factorization_le_iff_dvd (by positivity) hn_ne).mpr h2v1 2
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self (by decide : Nat.Prime 2), mul_one] at hle
      omega
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨v, r_odd, hr_odd, hfac⟩ := hex
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨L₀, hL₀⟩ := ridout_ballotAdaptU2_tendsto_zero_odd hSch hr_odd η hη
  refine ⟨L₀ + v, fun L hL => ?_⟩
  rw [dist_zero_right]
  have hsign : ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ = ‖ballotNu 0 0 L (r.natAbs : ZMod (2 ^ L))‖ := by
    rcases Int.natAbs_eq r with hpos | hneg
    · conv_lhs => rw [hpos]
      rw [Int.cast_natCast]
    · have : (r : ZMod (2 ^ L)) = -(r.natAbs : ZMod (2 ^ L)) := by
        conv_lhs => rw [hneg]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [this, norm_ballotNu_neg_eq]
  have hL_eq : L = (L - v) + v := by omega
  have hle := norm_ballotNu_le_ballotAdaptU2 L (L - v) v r_odd hL_eq 0 0 (by decide)
  rw [Nat.sub_zero, pow_zero, one_mul] at hle
  rw [hsign, hfac, Nat.cast_mul]
  exact hle.trans_lt (hL₀ L (L - v) (by omega) (by omega))

/-- **Actual Strict-Ballot Tree Weyl Equidistribution (`δ = 0`):**
For every non-zero offset `c : ℤ`, every finite frequency set `S : Finset ℤ`, and every
coefficient map `a : ℤ → ℂ`, the unweighted average over the actual strict-ballot tree `C_L`
converges to `a 0` (or `0` if `0 ∉ S`). -/
theorem ridout_actual_ballot_tree_weyl_equidistribution
    (hSch : SchlickeweiSAdicSubspaceProp)
    {c : ℤ} (hc : c ≠ 0) (S : Finset ℤ) (a : ℤ → ℂ) :
    Filter.Tendsto
      (fun L : ℕ =>
        (∑ w ∈ ballotFinset 0 0 L,
          ∑ r ∈ S, a r * addCharB L (((r * c : ℤ) : ZMod (2 ^ L)) * zPreimage L w)) /
        ((ballotCount 0 0 L : ℝ) : ℂ))
      Filter.atTop (nhds (if 0 ∈ S then a 0 else 0)) := by
  have hswap : ∀ L : ℕ,
      (∑ w ∈ ballotFinset 0 0 L,
        ∑ r ∈ S, a r * addCharB L (((r * c : ℤ) : ZMod (2 ^ L)) * zPreimage L w)) /
        ((ballotCount 0 0 L : ℝ) : ℂ) =
      ∑ r ∈ S, a r * ballotNu 0 0 L ((r * c : ℤ) : ZMod (2 ^ L)) := fun L => by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold ballotNu ballotFourierSum
    rw [← Finset.mul_sum, mul_div_assoc]
  simp_rw [hswap]
  have hterm : ∀ r ∈ S,
      Filter.Tendsto (fun L : ℕ => a r * ballotNu 0 0 L ((r * c : ℤ) : ZMod (2 ^ L)))
        Filter.atTop (nhds (if r = 0 then a 0 else 0)) := by
    intro r _
    by_cases hr0 : r = 0
    · subst hr0
      simp only [zero_mul, Int.cast_zero, ↓reduceIte]
      have hone : ∀ L : ℕ, ballotNu 0 0 L 0 = 1 := fun L => ballotNu_zero_freq (by norm_num)
      simp_rw [hone, mul_one]; exact tendsto_const_nhds
    · simp only [hr0, ↓reduceIte]
      simpa [mul_zero] using
        (ridout_actual_ballot_tree_fourier_tendsto_zero_all_nonzero hSch (mul_ne_zero hr0 hc)).const_mul (a r)
  simpa [Finset.sum_ite_eq'] using finset_sum_tendsto_nhds S
    (fun r L => a r * ballotNu 0 0 L ((r * c : ℤ) : ZMod (2 ^ L)))
    (fun r => if r = 0 then a 0 else 0) hterm

/-- **`100.000%` Fixed-Window Physical Clearance Directly on Actual `C_L` (`δ = 0`):**
For every fixed window width `K ≥ 1`, `∑_{1 ≤ r < 2^K, 2 ∤ r} ‖ballotNu 0 0 L r‖^2 → 0`. -/
theorem ridout_actual_ballot_tree_fixed_window_clearance
    (hSch : SchlickeweiSAdicSubspaceProp) {K : ℕ} (_hK : 1 ≤ K) :
    Filter.Tendsto
      (fun L : ℕ =>
        ∑ j ∈ Finset.range (2 ^ (K - 1)),
          ‖ballotNu 0 0 L ((2 * j + 1 : ℕ) : ZMod (2 ^ L))‖ ^ 2)
      Filter.atTop (nhds 0) := by
  have hterm : ∀ j ∈ Finset.range (2 ^ (K - 1)),
      Filter.Tendsto
        (fun L : ℕ => ‖ballotNu 0 0 L ((2 * j + 1 : ℕ) : ZMod (2 ^ L))‖ ^ 2)
        Filter.atTop (nhds 0) := fun j _ => by
    have hlim := ridout_actual_ballot_tree_fourier_tendsto_zero_all_nonzero hSch
      (r := ((2 * j + 1 : ℕ) : ℤ)) (by omega)
    simpa using (hlim.norm).pow 2
  simpa using finset_sum_tendsto_nhds (Finset.range (2 ^ (K - 1)))
    (fun j L => ‖ballotNu 0 0 L ((2 * j + 1 : ℕ) : ZMod (2 ^ L))‖ ^ 2)
    (fun _ => (0 : ℝ)) hterm

/-! ## 3. Principal Declaration (`#602`) -/

/-- **Principal Declaration (`#602`):**
Bundles the unconditional `0`-axiom tree-branching theorems on the **actual unweighted Collatz
strict-ballot tree** `C_L` (`111`-prefix `8`-to-`1` ratio, `1/11` interior cosine-weight floor,
exact `36.9%` pure-free Sturmian top-shell odd-frequency annihilation, adaptive `h = 7` integer
forcing `16 + 81 = 97 < 128`, and unified odd/even `ballotAdaptU2` bound) plus (under `n = 1`
Ridout via `#598`'s `SchlickeweiSAdicSubspaceProp`) `ballotNu 0 0 L r → 0` for every `r ≠ 0`,
full Weyl equidistribution of `c Z_L^{(+1)} / 2^L` for every `c ≠ 0`, and `100.000%` fixed-window
`[1, 2^K)` clearance directly on `C_L` at `δ = 0`. -/
theorem actual_strict_ballot_tree_weyl_equidistribution_and_fork_annihilation_core :
    (∀ (t m n : ℕ), 2 ^ t ≤ 3 ^ m → ballotCount t (m + 1) n ≤ 8 * ballotCount t m n) ∧
    (∀ (t m n : ℕ), 2 ^ (t + 1) < 3 ^ m → ballotCount t m (n + 2) ≤ 11 * ballotCount (t + 2) (m + 1) n) ∧
    (∀ (n : ℕ), 1 ≤ n → (∀ m : ℕ, 2 ^ n < 3 ^ m → 2 ^ (n + 1) < 3 ^ m) →
      ∀ r : ZMod (2 ^ (n + 1)), IsUnit r →
        ballotFourierSum 0 0 (n + 1) r = 0 ∧ ballotNu 0 0 (n + 1) r = 0) ∧
    (∀ (n_chi dn dj j r : ℕ), 9 ≤ n_chi → dn ≤ 4 → dj ≤ 4 →
      isQuiet7 (n_chi + dn) j r = true → isQuiet7 n_chi (j + dj) r = true →
      signedRes (n_chi + dn) j r = (3 : ℤ) ^ dj * signedRes n_chi (j + dj) r) ∧
    (∀ (L L_eff v r : ℕ), L = L_eff + v → ∀ t m : ℕ, 2 ^ t ≤ 3 ^ m →
      ‖ballotNu t m (L - t) (((2 ^ v : ℕ) : ZMod (2 ^ (L - t))) *
        ((3 : ZMod (2 ^ (L - t)))⁻¹ ^ m * (r : ZMod (2 ^ (L - t)))))‖ ≤
      ballotAdaptU2 L L_eff t m r) ∧
    (SchlickeweiSAdicSubspaceProp →
      (∀ r : ℤ, r ≠ 0 →
        Filter.Tendsto (fun L : ℕ => ballotNu 0 0 L (r : ZMod (2 ^ L))) Filter.atTop (nhds 0)) ∧
      (∀ c : ℤ, c ≠ 0 → ∀ (S : Finset ℤ) (a : ℤ → ℂ),
        Filter.Tendsto
          (fun L : ℕ =>
            (∑ w ∈ ballotFinset 0 0 L,
              ∑ r ∈ S, a r * addCharB L (((r * c : ℤ) : ZMod (2 ^ L)) * zPreimage L w)) /
            ((ballotCount 0 0 L : ℝ) : ℂ))
          Filter.atTop (nhds (if 0 ∈ S then a 0 else 0))) ∧
      (∀ K : ℕ, 1 ≤ K →
        Filter.Tendsto
          (fun L : ℕ =>
            ∑ j ∈ Finset.range (2 ^ (K - 1)),
              ‖ballotNu 0 0 L ((2 * j + 1 : ℕ) : ZMod (2 ^ L))‖ ^ 2)
          Filter.atTop (nhds 0))) :=
  ⟨fun _ _ n hle => ballotCount_succ_m_le_eight_mul hle n,
   fun _ _ _ hint => ballotCount_le_eleven_mul_mid hint,
   fun _ hn hfree _ hr => ballotFourierSum_odd_eq_zero_of_free_step hn hfree hr,
   fun _ _ _ _ _ hn hdn hdj hp hc => h7_adaptive_parent_child_forcing hn hdn hdj hp hc,
   fun L L_eff v r hL t m hle => norm_ballotNu_le_ballotAdaptU2 L L_eff v r hL t m hle,
   fun hSch =>
     ⟨fun _ hr => ridout_actual_ballot_tree_fourier_tendsto_zero_all_nonzero hSch hr,
      fun _ hc S a => ridout_actual_ballot_tree_weyl_equidistribution hSch hc S a,
      fun _ hK => ridout_actual_ballot_tree_fixed_window_clearance hSch hK⟩⟩

end

end CollatzAnalytic.ActualBallotTreeWeylEquidistributionCore

/- APAF Bioinformatics | ActualBallotTreeWeylEquidistributionCore.lean | Approved | 2026-12-20 -/
