/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase

/-!
# Unconditional `3`-Adic Weyl Equidistribution & Arc Discrepancy on Actual `C_L` (`#607` Base 1B)

Proves Corollary 1B (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`) directly on the
actual unweighted Collatz strict-ballot tree `C_L`:
- `unconditional_actual_ballot_tree_three_adic_equidistribution_and_discrepancy`:
  1. Full `3`-adic Weyl equidistribution of `z3Output L w / 3^{finOnes L w}` on `C_L`.
  2. Quantitative `exp(-c_disc * log L / log log L)` arc discrepancy on `C_L`.
-/

namespace CollatzAnalytic.ThreeAdicBallotEquidistributionBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase

/-! ## 4. Corollary 1B: `0`-Axiom `3`-Adic Weyl Equidistribution & Arc Discrepancy on `C_L` -/

/-- **Corollary 1B (`0` Axioms, `3`-Adic Weyl Equidistribution & Arc Discrepancy on Actual `C_L`):**
1. Full `3`-adic Weyl equidistribution of `z3Output L w / 3^{finOnes L w}` on `C_L`.
2. Quantitative `exp(-c_disc * log L / log log L)` arc discrepancy on `C_L`. -/
theorem unconditional_actual_ballot_tree_three_adic_equidistribution_and_discrepancy :
    (∀ c : ℤ, c ≠ 0 → ∀ (S : Finset ℤ) (a : ℤ → ℂ),
      Filter.Tendsto
        (fun L : ℕ =>
          (∑ w ∈ ballotFinset 0 0 L,
            ∑ r ∈ S, a r * eReal (((r * c : ℤ) : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w)) /
          ((ballotCount 0 0 L : ℝ) : ℂ))
        Filter.atTop (nhds (if 0 ∈ S then a 0 else 0))) ∧
    (∃ (c_disc : ℝ) (L₀ : ℕ), 0 < c_disc ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 1 →
        |(((ballotFinset 0 0 L).filter
            (fun w => α ≤ (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w ∧
              (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w < β)).card : ℝ) /
          (ballotCount 0 0 L : ℝ) - (β - α)| ≤
        Real.exp (-c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) := by
  have hL2_zero : Filter.Tendsto (fun L : ℕ => (L : ℝ) / (2 : ℝ) ^ L) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun L : ℕ => (1 : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Filter.Eventually.of_forall fun L => by positivity) ?_ hinv
    filter_upwards [Filter.eventually_ge_atTop 4] with L hL4
    have hquad : L ^ 2 ≤ 2 ^ L := by
      induction L, hL4 using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
          calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith only [hk]
            _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm
    have hq_r : (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ L := by exact_mod_cast hquad
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    rw [div_le_div_iff₀ (by positivity) hL_pos]; nlinarith only [hq_r]
  constructor
  · intro c hc S a
    have h2 := unconditional_actual_ballot_tree_weyl_equidistribution hc S a
    have hdiff_zero : Filter.Tendsto
        (fun L : ℕ =>
          (∑ w ∈ ballotFinset 0 0 L,
            ∑ r ∈ S, a r * eReal (((r * c : ℤ) : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w)) /
            ((ballotCount 0 0 L : ℝ) : ℂ) -
          (∑ w ∈ ballotFinset 0 0 L,
            ∑ r ∈ S, a r * addCharB L (((r * c : ℤ) : ZMod (2 ^ L)) * zPreimage L w)) /
            ((ballotCount 0 0 L : ℝ) : ℂ))
        Filter.atTop (nhds 0) := by
      set C_S : ℝ := ∑ r ∈ S, ‖a r‖ * (2 * Real.pi * ((r * c).natAbs : ℝ) / 3)
      have hbd_zero : Filter.Tendsto (fun L : ℕ => C_S * ((L : ℝ) / (2 : ℝ) ^ L))
          Filter.atTop (nhds 0) := by
        simpa [mul_zero] using hL2_zero.const_mul C_S
      rw [Metric.tendsto_atTop]; intro η hη
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hbd_zero η hη
      refine ⟨max N 1, fun L hL => ?_⟩
      have hL1 : 1 ≤ L := (le_max_right N 1).trans hL
      have hswap : ∀ f : ℤ → (Fin L → Bool) → ℂ,
          (∑ w ∈ ballotFinset 0 0 L, ∑ r ∈ S, a r * f (r * c) w) /
            ((ballotCount 0 0 L : ℝ) : ℂ) =
          ∑ r ∈ S, a r * ((∑ w ∈ ballotFinset 0 0 L, f (r * c) w) / ((ballotCount 0 0 L : ℝ) : ℂ)) :=
        fun f => by rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => ?_; rw [← Finset.mul_sum, mul_div_assoc]
      rw [dist_zero_right]
      have heq :
          (∑ w ∈ ballotFinset 0 0 L,
            ∑ r ∈ S, a r * eReal (((r * c : ℤ) : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w)) /
            ((ballotCount 0 0 L : ℝ) : ℂ) -
          (∑ w ∈ ballotFinset 0 0 L,
            ∑ r ∈ S, a r * addCharB L (((r * c : ℤ) : ZMod (2 ^ L)) * zPreimage L w)) /
            ((ballotCount 0 0 L : ℝ) : ℂ) =
          ∑ r ∈ S, a r * (ballotNu3Raw L (r * c) - ballotNu 0 0 L ((r * c : ℤ) : ZMod (2 ^ L))) := by
        rw [hswap (fun m w => eReal ((m : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w)),
          hswap (fun m w => addCharB L ((m : ZMod (2 ^ L)) * zPreimage L w)), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [ballotNu3Raw, ballotNu, ballotFourierSum, Int.cast_mul]; ring
      rw [heq]
      have hnorm : ‖∑ r ∈ S, a r * (ballotNu3Raw L (r * c) - ballotNu 0 0 L ((r * c : ℤ) : ZMod (2 ^ L)))‖ ≤
          C_S * ((L : ℝ) / (2 : ℝ) ^ L) := by
        calc _ ≤ ∑ r ∈ S, ‖a r‖ * ‖ballotNu3Raw L (r * c) - ballotNu 0 0 L ((r * c : ℤ) : ZMod (2 ^ L))‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => (norm_mul _ _).le)
          _ ≤ ∑ r ∈ S, ‖a r‖ * (2 * Real.pi * ((r * c).natAbs : ℝ) * (L : ℝ) / (3 * (2 : ℝ) ^ L)) :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
                (by rw [norm_sub_rev]; exact exact_adelic_two_three_duality_and_fourier_transfer hL1 (r * c))
                (norm_nonneg _)
          _ = C_S * ((L : ℝ) / (2 : ℝ) ^ L) := by
              dsimp only [C_S]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      have hlt := hN L ((le_max_left N 1).trans hL)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp only [C_S]; positivity)] at hlt
      exact hnorm.trans_lt hlt
    simpa [sub_add_cancel, zero_add] using hdiff_zero.add h2
  · obtain ⟨c₂, L₁, hc₂_pos, hdisc₂⟩ := unconditional_actual_ballot_tree_discrepancy (c := 1) one_ne_zero
    let c_disc : ℝ := c₂ / 2
    have hc_disc_pos : 0 < c_disc := by dsimp only [c_disc]; positivity
    have hpow_small : ∀ᶠ L : ℕ in Filter.atTop,
        (2 * (L : ℝ) + 4) / (2 : ℝ) ^ L ≤
          Real.exp (-c₂ * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
      have hlog_dom : ∀ᶠ L : ℕ in Filter.atTop,
          Real.log (2 * (L : ℝ) + 4) + c₂ * Real.log (L : ℝ) ≤ (L : ℝ) * Real.log 2 := by
        have ht : Filter.Tendsto (fun L : ℕ => (L : ℝ)) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop
        have h1 : ∀ᶠ L : ℕ in Filter.atTop,
            (c₂ + 1) * Real.log (L : ℝ) ≤ (L : ℝ) * (Real.log 2 / 2) := by
          have hlog2 := Real.log_two_gt_d9
          filter_upwards [Filter.eventually_ge_atTop (max 4 (Nat.ceil (16 * (c₂ + 1) ^ 2 / (Real.log 2) ^ 2)))] with L hL
          have hL4 : 4 ≤ L := (le_max_left _ _).trans hL
          have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
          have hsqrt_le : Real.log (L : ℝ) ≤ 2 * Real.sqrt (L : ℝ) := by
            have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
            have h2 : Real.log (L : ℝ) = 2 * Real.log (Real.sqrt (L : ℝ)) := by
              calc Real.log (L : ℝ) = Real.log (Real.sqrt (L : ℝ) ^ 2) := by rw [Real.sq_sqrt hL_pos.le]
                _ = 2 * Real.log (Real.sqrt (L : ℝ)) := by rw [Real.log_pow]; norm_num
            linarith
          have hsq : 16 * (c₂ + 1) ^ 2 / (Real.log 2) ^ 2 ≤ (L : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
          have h2 : 4 * (c₂ + 1) ≤ Real.log 2 * Real.sqrt (L : ℝ) := by
            have hm := (div_le_iff₀ (by positivity : 0 < (Real.log 2) ^ 2)).mp hsq
            have hsq_eq : (Real.log 2 * Real.sqrt (L : ℝ)) ^ 2 = (L : ℝ) * Real.log 2 ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hL_pos.le, mul_comm]
            have hlhs_nn : 0 ≤ 4 * (c₂ + 1) := by linarith only [hc₂_pos]
            have hrhs_nn : 0 ≤ Real.log 2 * Real.sqrt (L : ℝ) :=
              mul_nonneg (by linarith only [hlog2]) (Real.sqrt_nonneg _)
            nlinarith only [hm, hsq_eq, hlhs_nn, hrhs_nn]
          nlinarith [Real.sq_sqrt hL_pos.le, Real.sqrt_nonneg (L : ℝ), hc₂_pos]
        have h2 : ∀ᶠ L : ℕ in Filter.atTop,
            Real.log (2 * (L : ℝ) + 4) ≤ Real.log (L : ℝ) + (L : ℝ) * (Real.log 2 / 2) := by
          filter_upwards [Filter.eventually_ge_atTop (max 4 (Nat.ceil (8 / Real.log 2)))] with L hL
          have hL4 : 4 ≤ L := (le_max_left _ _).trans hL
          have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
          have hle : 2 * (L : ℝ) + 4 ≤ (L : ℝ) * 4 := by
            have : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
            linarith
          have hlog1 := Real.log_le_log (by positivity) hle
          rw [Real.log_mul hL_pos.ne' (by norm_num)] at hlog1
          have h4_le : Real.log 4 ≤ (L : ℝ) * (Real.log 2 / 2) := by
            have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
            rw [h4]; have : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
            nlinarith [Real.log_two_gt_d9]
          linarith
        filter_upwards [h1, h2] with L hl1 hl2; linarith
      filter_upwards [hlog_dom, Filter.eventually_ge_atTop 4,
        CollatzAnalytic.UnconditionalMinLoudAndSubexpBase.tendsto_log_log_atTop.eventually_ge_atTop 1] with L hdom hL4 hll1
      have hdiv_le : c₂ * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) ≤ c₂ * Real.log (L : ℝ) :=
        div_le_self (mul_nonneg hc₂_pos.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L)))) hll1
      have hlog_lhs : Real.log ((2 * (L : ℝ) + 4) / (2 : ℝ) ^ L) ≤
          -c₂ * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
        have : -(c₂ * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) =
            -c₂ * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) := by ring
        linarith
      exact (Real.exp_log (by positivity : (0 : ℝ) < (2 * (L : ℝ) + 4) / (2 : ℝ) ^ L)).symm.trans_le
        (Real.exp_le_exp.mpr hlog_lhs)
    have h2e_le : ∀ᶠ L : ℕ in Filter.atTop,
        2 * Real.exp (-c₂ * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ≤
          Real.exp (-c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
      filter_upwards [CollatzAnalytic.UnconditionalMinLoudAndSubexpBase.tendsto_log_div_log_log_atTop.eventually_ge_atTop
        (Real.log 2 / c_disc)] with L hL
      have h1 : Real.log 2 ≤ c_disc * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
        have := (div_le_iff₀ hc_disc_pos).mp hL; linarith
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h2
      have hm := mul_le_mul_of_nonneg_right h2
        (Real.exp_pos (-c₂ * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))).le
      rw [← Real.exp_add] at hm
      have heq : c_disc * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) +
          -c₂ * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) =
          -c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) := by dsimp only [c_disc]; ring
      rwa [heq] at hm
    obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
      ((Filter.eventually_ge_atTop L₁).and ((Filter.eventually_ge_atTop 4).and (hpow_small.and h2e_le)))
    refine ⟨c_disc, L₀, hc_disc_pos, fun L hL α β hα0 hαβ hβ1 => ?_⟩
    obtain ⟨hLL₁, hL4, hps, h2e⟩ := hL₀ L hL
    have hL1 : 1 ≤ L := by omega
    have : NeZero (2 ^ L) := ⟨by positivity⟩
    have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
      exact_mod_cast ballotCount_pos_of_ge (by simp : 2 ^ 0 ≤ 3 ^ 0)
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    set S3 := (ballotFinset 0 0 L).filter
      (fun w => α ≤ (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w ∧
        (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w < β)
    have harc : ∀ (A_nat W : ℕ), A_nat + W ≤ 2 ^ L →
        |(((ballotFinset 0 0 L).filter
            (fun w => A_nat ≤ (zPreimage L w).val ∧ (zPreimage L w).val < A_nat + W)).card : ℝ) /
          (ballotCount 0 0 L : ℝ) - (W : ℝ) / (2 : ℝ) ^ L| ≤
        Real.exp (-c₂ * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
      intro A_nat W hAW
      have hfeq : (ballotFinset 0 0 L).filter
          (fun w => A_nat ≤ (zPreimage L w).val ∧ (zPreimage L w).val < A_nat + W) =
          (ballotFinset 0 0 L).filter
          (fun w => ((1 : ZMod (2 ^ L)) * zPreimage L w - (A_nat : ZMod (2 ^ L))).val < W) := by
        ext w; simp only [Finset.mem_filter, one_mul, and_congr_right_iff]; intro _
        have hv : (zPreimage L w).val < 2 ^ L := ZMod.val_lt _
        by_cases hW0 : W = 0
        · subst hW0; simp
        · have hmod : (A_nat : ZMod (2 ^ L)).val = A_nat := ZMod.val_natCast_of_lt (by omega)
          by_cases hle : A_nat ≤ (zPreimage L w).val
          · have hsub : (zPreimage L w - (A_nat : ZMod (2 ^ L))).val = (zPreimage L w).val - A_nat := by
              rw [ZMod.val_sub (by rwa [hmod]), hmod]
            rw [hsub]; omega
          · have hlt : (zPreimage L w).val < A_nat := by omega
            have hadd_eq : zPreimage L w - (A_nat : ZMod (2 ^ L)) =
                ((2 ^ L + (zPreimage L w).val - A_nat : ℕ) : ZMod (2 ^ L)) := by
              rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
                ZMod.natCast_zmod_val]
            have hsub : (zPreimage L w - (A_nat : ZMod (2 ^ L))).val =
                2 ^ L + (zPreimage L w).val - A_nat := by
              rw [hadd_eq, ZMod.val_natCast_of_lt (by omega)]
            rw [hsub]; omega
      rw [hfeq]
      simpa only [Int.cast_one] using hdisc₂ L hLL₁ (A_nat : ZMod (2 ^ L)) W (by omega)
    -- Wait: cleanly use `z2 ∈ [a_lo, b_hi)` via `Nat.floor` and `Nat.ceil` inside `[0, 2^L]`.
    let a_lo : ℕ := Nat.floor (α * (2 : ℝ) ^ L) - L
    let b_hi : ℕ := min (2 ^ L) (Nat.ceil (β * (2 : ℝ) ^ L) + 1)
    have hhi_sub : S3 ⊆ (ballotFinset 0 0 L).filter
        (fun w => a_lo ≤ (zPreimage L w).val ∧ (zPreimage L w).val < b_hi) := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨hw.1, ?_, ?_⟩
      · have ⟨_, _, _, _, hdl⟩ := z3Output_exact_and_no_wrap hL1 hw.1
        have hz2_ge : α * (2 : ℝ) ^ L - (L : ℝ) ≤ ((zPreimage L w).val : ℝ) := by
          have : α - (L : ℝ) / (3 * (2 : ℝ) ^ L) ≤ ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L := by linarith [hw.2.1]
          have hm := mul_le_mul_of_nonneg_right this h2L_pos.le
          have hr : (L : ℝ) / (3 * (2 : ℝ) ^ L) * (2 : ℝ) ^ L = (L : ℝ) / 3 := by field_simp [h2L_pos.ne']
          rw [sub_mul, hr, div_mul_cancel₀ _ h2L_pos.ne'] at hm
          linarith
        have hfl : (Nat.floor (α * (2 : ℝ) ^ L) : ℝ) ≤ α * (2 : ℝ) ^ L :=
          Nat.floor_le (by positivity)
        have hal : (a_lo : ℝ) ≤ ((zPreimage L w).val : ℝ) := by
          by_cases hcmp : L ≤ Nat.floor (α * (2 : ℝ) ^ L)
          · have : (a_lo : ℝ) = (Nat.floor (α * (2 : ℝ) ^ L) : ℝ) - (L : ℝ) := by
              dsimp only [a_lo]; rw [Nat.cast_sub hcmp]
            linarith
          · have : a_lo = 0 := by dsimp only [a_lo]; omega
            rw [this]; exact Nat.cast_nonneg _
        exact_mod_cast hal
      · have ⟨_, _, _, hdp, _⟩ := z3Output_exact_and_no_wrap hL1 hw.1
        have hz2_lt : ((zPreimage L w).val : ℝ) < β * (2 : ℝ) ^ L := by
          have : ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L < β := by linarith [hw.2.2]
          exact (div_lt_iff₀ h2L_pos).mp this
        have hceil : β * (2 : ℝ) ^ L ≤ (Nat.ceil (β * (2 : ℝ) ^ L) : ℝ) := Nat.le_ceil _
        have hnat_lt : (zPreimage L w).val < Nat.ceil (β * (2 : ℝ) ^ L) + 1 := by
          have : ((zPreimage L w).val : ℝ) < (Nat.ceil (β * (2 : ℝ) ^ L) : ℝ) := lt_of_lt_of_le hz2_lt hceil
          have h1 : (zPreimage L w).val < Nat.ceil (β * (2 : ℝ) ^ L) := by exact_mod_cast this
          omega
        exact lt_min (ZMod.val_lt _) hnat_lt
    let a_hi : ℕ := min (2 ^ L) (Nat.ceil (α * (2 : ℝ) ^ L))
    let b_lo : ℕ := Nat.floor (β * (2 : ℝ) ^ L) - L
    have hlo_sub : (ballotFinset 0 0 L).filter
        (fun w => a_hi ≤ (zPreimage L w).val ∧ (zPreimage L w).val < b_lo) ⊆ S3 := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      have ⟨_, _, _, hdp, hdl⟩ := z3Output_exact_and_no_wrap hL1 hw.1
      refine ⟨hw.1, ?_, ?_⟩
      · have ha_le : α * (2 : ℝ) ^ L ≤ (a_hi : ℝ) := by
          have hcl_le : Nat.ceil (α * (2 : ℝ) ^ L) ≤ 2 ^ L :=
            Nat.ceil_le.mpr (by push_cast; nlinarith only [hαβ, hβ1, h2L_pos])
          have : a_hi = Nat.ceil (α * (2 : ℝ) ^ L) := min_eq_right hcl_le
          rw [this]; exact Nat.le_ceil _
        have hz2_ge : α ≤ ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L :=
          (le_div_iff₀ h2L_pos).mpr (ha_le.trans (by exact_mod_cast hw.2.1))
        linarith
      · have hb_lt : b_lo ≤ Nat.floor (β * (2 : ℝ) ^ L) - L := le_rfl
        have hfl_ge : L ≤ Nat.floor (β * (2 : ℝ) ^ L) := by
          have : 0 < b_lo := lt_of_le_of_lt (Nat.zero_le _) hw.2.2
          dsimp only [b_lo] at this; omega
        have hz2_lt_r : ((zPreimage L w).val : ℝ) < β * (2 : ℝ) ^ L - (L : ℝ) := by
          have h1 : ((zPreimage L w).val : ℝ) + 1 ≤ (b_lo : ℝ) := by exact_mod_cast hw.2.2
          have h2 : (b_lo : ℝ) = (Nat.floor (β * (2 : ℝ) ^ L) : ℝ) - (L : ℝ) := by
            dsimp only [b_lo]; rw [Nat.cast_sub hfl_ge]
          have h3 : (Nat.floor (β * (2 : ℝ) ^ L) : ℝ) ≤ β * (2 : ℝ) ^ L :=
            Nat.floor_le (mul_nonneg (hα0.trans hαβ) h2L_pos.le)
          linarith
        have hz2_div : ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L < β - (L : ℝ) / (2 : ℝ) ^ L := by
          rw [lt_sub_iff_add_lt, ← add_div]
          rw [div_lt_iff₀ h2L_pos]; linarith
        linarith [show (L : ℝ) / (3 * (2 : ℝ) ^ L) ≤ (L : ℝ) / (2 : ℝ) ^ L by
          exact div_le_div_of_nonneg_left (by positivity) h2L_pos (by linarith)]
    -- Upper and lower cardinality bounds via `#605` Theorem 4D!
    have hhi_ok : a_lo ≤ b_hi ∧ b_hi ≤ 2 ^ L := by
      refine ⟨?_, min_le_left _ _⟩
      have h1 : Nat.floor (α * (2 : ℝ) ^ L) ≤ Nat.ceil (β * (2 : ℝ) ^ L) :=
        (Nat.floor_le_ceil _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_right hαβ h2L_pos.le))
      have h2 : Nat.floor (α * (2 : ℝ) ^ L) ≤ 2 ^ L :=
        Nat.floor_le_of_le (by push_cast; nlinarith only [hαβ, hβ1, h2L_pos])
      dsimp only [a_lo, b_hi]; omega
    have hhi_card : (S3.card : ℝ) / (ballotCount 0 0 L : ℝ) ≤
        ((b_hi - a_lo : ℕ) : ℝ) / (2 : ℝ) ^ L +
          Real.exp (-c₂ * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
      have hc : (S3.card : ℝ) ≤
          (((ballotFinset 0 0 L).filter
            (fun w => a_lo ≤ (zPreimage L w).val ∧ (zPreimage L w).val < b_hi)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hhi_sub
      have hd := div_le_div_of_nonneg_right hc hcnt_pos.le
      have ha := harc a_lo (b_hi - a_lo) (by omega)
      rw [show a_lo + (b_hi - a_lo) = b_hi by omega] at ha
      linarith [(abs_le.mp ha).2]
    have hhi_len : ((b_hi - a_lo : ℕ) : ℝ) / (2 : ℝ) ^ L ≤ (β - α) + (2 * (L : ℝ) + 4) / (2 : ℝ) ^ L := by
      have hb_r : (b_hi : ℝ) ≤ β * (2 : ℝ) ^ L + 2 := by
        have h1 : (b_hi : ℝ) ≤ (Nat.ceil (β * (2 : ℝ) ^ L) : ℝ) + 1 := by
          dsimp only [b_hi]
          exact_mod_cast (min_le_right (2 ^ L) (Nat.ceil (β * (2 : ℝ) ^ L) + 1))
        have h2 : (Nat.ceil (β * (2 : ℝ) ^ L) : ℝ) ≤ β * (2 : ℝ) ^ L + 1 :=
          (Nat.ceil_lt_add_one (mul_nonneg (hα0.trans hαβ) h2L_pos.le)).le
        linarith
      have ha_r : α * (2 : ℝ) ^ L - (L : ℝ) - 1 ≤ (a_lo : ℝ) := by
        have h1 : α * (2 : ℝ) ^ L - 1 ≤ (Nat.floor (α * (2 : ℝ) ^ L) : ℝ) :=
          (Nat.sub_one_lt_floor _).le
        have h2 : (Nat.floor (α * (2 : ℝ) ^ L) : ℝ) - (L : ℝ) ≤ (a_lo : ℝ) := by
          by_cases hcmp : L ≤ Nat.floor (α * (2 : ℝ) ^ L)
          · dsimp only [a_lo]; rw [Nat.cast_sub hcmp]
          · have : (Nat.floor (α * (2 : ℝ) ^ L) : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : Nat.floor (α * (2 : ℝ) ^ L) < L)
            have : (0 : ℝ) ≤ (a_lo : ℝ) := Nat.cast_nonneg _; linarith
        linarith
      rw [Nat.cast_sub hhi_ok.1, div_le_iff₀ h2L_pos]
      have : ((β - α) + (2 * (L : ℝ) + 4) / (2 : ℝ) ^ L) * (2 : ℝ) ^ L =
          (β - α) * (2 : ℝ) ^ L + (2 * (L : ℝ) + 4) := by field_simp [h2L_pos.ne']
      linarith
    have hlo_card : (β - α) - (2 * (L : ℝ) + 4) / (2 : ℝ) ^ L -
        Real.exp (-c₂ * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ≤
        (S3.card : ℝ) / (ballotCount 0 0 L : ℝ) := by
      by_cases hcmp : a_hi ≤ b_lo
      · have hblo_le : b_lo ≤ 2 ^ L := by
          have : Nat.floor (β * (2 : ℝ) ^ L) ≤ 2 ^ L :=
            Nat.floor_le_of_le (by push_cast; nlinarith only [hβ1, h2L_pos])
          dsimp only [b_lo]; omega
        have hc : (((ballotFinset 0 0 L).filter
            (fun w => a_hi ≤ (zPreimage L w).val ∧ (zPreimage L w).val < b_lo)).card : ℝ) ≤
            (S3.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hlo_sub
        have hd := div_le_div_of_nonneg_right hc hcnt_pos.le
        have ha := harc a_hi (b_lo - a_hi) (by omega)
        rw [show a_hi + (b_lo - a_hi) = b_lo by omega] at ha
        have hb_r : β * (2 : ℝ) ^ L - (L : ℝ) - 1 ≤ (b_lo : ℝ) := by
          have h1 : β * (2 : ℝ) ^ L - 1 ≤ (Nat.floor (β * (2 : ℝ) ^ L) : ℝ) :=
            (Nat.sub_one_lt_floor _).le
          by_cases hfl : L ≤ Nat.floor (β * (2 : ℝ) ^ L)
          · have : (b_lo : ℝ) = (Nat.floor (β * (2 : ℝ) ^ L) : ℝ) - (L : ℝ) := by
              dsimp only [b_lo]; rw [Nat.cast_sub hfl]
            linarith
          · have : (Nat.floor (β * (2 : ℝ) ^ L) : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : Nat.floor (β * (2 : ℝ) ^ L) < L)
            have : (0 : ℝ) ≤ (b_lo : ℝ) := Nat.cast_nonneg _; linarith
        have ha_r : (a_hi : ℝ) ≤ α * (2 : ℝ) ^ L + 1 := by
          have h1 : (a_hi : ℝ) ≤ (Nat.ceil (α * (2 : ℝ) ^ L) : ℝ) := by
            dsimp only [a_hi]
            exact_mod_cast (min_le_right (2 ^ L) (Nat.ceil (α * (2 : ℝ) ^ L)))
          have h2 : (Nat.ceil (α * (2 : ℝ) ^ L) : ℝ) ≤ α * (2 : ℝ) ^ L + 1 :=
            (Nat.ceil_lt_add_one (mul_nonneg hα0 h2L_pos.le)).le
          linarith
        have hlen_lo : (β - α) - (2 * (L : ℝ) + 4) / (2 : ℝ) ^ L ≤ ((b_lo - a_hi : ℕ) : ℝ) / (2 : ℝ) ^ L := by
          rw [Nat.cast_sub hcmp, le_div_iff₀ h2L_pos]
          have : ((β - α) - (2 * (L : ℝ) + 4) / (2 : ℝ) ^ L) * (2 : ℝ) ^ L =
              (β - α) * (2 : ℝ) ^ L - (2 * (L : ℝ) + 4) := by field_simp [h2L_pos.ne']
          linarith
        linarith [(abs_le.mp ha).1]
      · have hshort : (β - α) * (2 : ℝ) ^ L ≤ (L : ℝ) + 2 := by
          have hcl_le : Nat.ceil (α * (2 : ℝ) ^ L) ≤ 2 ^ L :=
            Nat.ceil_le.mpr (by push_cast; nlinarith only [hαβ, hβ1, h2L_pos])
          have h1 : (b_lo : ℝ) ≤ (a_hi : ℝ) := by exact_mod_cast (by omega : b_lo ≤ a_hi)
          have ha_r : (a_hi : ℝ) ≤ α * (2 : ℝ) ^ L + 1 := by
            rw [show a_hi = Nat.ceil (α * (2 : ℝ) ^ L) from min_eq_right hcl_le]
            exact (Nat.ceil_lt_add_one (by positivity)).le
          have hb_r : β * (2 : ℝ) ^ L - (L : ℝ) - 1 ≤ (b_lo : ℝ) := by
            have hf1 : β * (2 : ℝ) ^ L - 1 ≤ (Nat.floor (β * (2 : ℝ) ^ L) : ℝ) :=
              (Nat.sub_one_lt_floor _).le
            by_cases hfl : L ≤ Nat.floor (β * (2 : ℝ) ^ L)
            · have : (b_lo : ℝ) = (Nat.floor (β * (2 : ℝ) ^ L) : ℝ) - (L : ℝ) := by
                dsimp only [b_lo]; rw [Nat.cast_sub hfl]
              linarith
            · have : (Nat.floor (β * (2 : ℝ) ^ L) : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : Nat.floor (β * (2 : ℝ) ^ L) < L)
              have : (0 : ℝ) ≤ (b_lo : ℝ) := Nat.cast_nonneg _; linarith
          linarith
        have hdiv_s : (β - α) ≤ (2 * (L : ℝ) + 4) / (2 : ℝ) ^ L := by
          rw [le_div_iff₀ h2L_pos]; linarith
        have hcard_nn : 0 ≤ (S3.card : ℝ) / (ballotCount 0 0 L : ℝ) := by positivity
        linarith [Real.exp_pos (-c₂ * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end CollatzAnalytic.ThreeAdicBallotEquidistributionBase

/- APAF Bioinformatics | ThreeAdicBallotEquidistributionBase.lean | Approved | 2026-12-20 -/
