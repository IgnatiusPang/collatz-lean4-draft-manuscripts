/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
import CollatzAnalytic.BallotTrapezoidDiscrepancyBase
import CollatzAnalytic.RidoutWeylEquidistributionAndDeltaZeroClearanceCore

/-!
# Unconditional Effective `2`-Adic Two-Logarithm Ballot Equidistribution (`#605` Core, `0` Axioms)

Moves the actual unweighted Collatz strict-ballot tree `C_L` to **100% unconditional (`0`-axiom)**
effective Fourier decay, full Weyl equidistribution, `100.000%` fixed-window `[1, 2^K)`
clearance, and quantitative `exp(-c_disc log L / log log L)` arc-discrepancy decay:
- **Theorem 4A:** `unconditional_actual_ballot_tree_fourier_tendsto_zero`
- **Theorem 4B:** `unconditional_actual_ballot_tree_weyl_equidistribution`
- **Theorem 4C:** `unconditional_actual_ballot_tree_fixed_window_clearance`
- **Theorem 4D:** `unconditional_actual_ballot_tree_discrepancy`
- **Principal Declaration `#605`:**
  `unconditional_two_adic_two_log_and_actual_ballot_tree_equidistribution_core`

Scientific scope: `Side A` unconditional (`0`-axiom) theorem. Explicitly **NOT** linear
bandwidth `K = ⌊δ L⌋` (still conditional on `MultiVariableRSchlickeweiProp` in `#604`), **NOT** a
crossing of `#595`'s `δ = 0.06` `L^2` window-sum ceiling (`96.693%`), and **NOT** a closure of
the open aperiodic Collatz core `3 z_L^{+1}(w) > C₉ (L + 1)^{10}` on `C_L^{aper}`.
-/

namespace CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase
open CollatzAnalytic.TwoAdicTwoLogTheoremBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
open CollatzAnalytic.BallotTrapezoidDiscrepancyBase
open CollatzAnalytic.RidoutWeylEquidistributionAndDeltaZeroClearanceCore

/-! ## 1. Theorem 4: Unconditional Weyl Equidistribution, Window Clearance, & Discrepancy -/

/-- **Theorem 4A (`0` Axioms):** Unconditional `ballotNu 0 0 L r → 0` for every `r ≠ 0`. -/
theorem unconditional_actual_ballot_tree_fourier_tendsto_zero {r : ℤ} (hr : r ≠ 0) :
    Filter.Tendsto (fun L : ℕ => ballotNu 0 0 L (r : ZMod (2 ^ L))) Filter.atTop (nhds 0) := by
  obtain ⟨c_h, L₀, hc_pos, hbd⟩ :=
    unconditional_subexponential_ballot_fourier_decay (ε := 1 / 2) (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop]; intro η hη
  have h1 : Filter.Tendsto (fun L : ℕ => Real.exp (-c_h * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))
      Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun L : ℕ => -c_h * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))
        Filter.atTop Filter.atBot := by
      simpa only [← mul_div_assoc] using tendsto_log_div_log_log_atTop.const_mul_atTop_of_neg (by linarith : -c_h < 0)
    exact Real.tendsto_exp_atBot.comp hneg
  have hev_lt : ∀ᶠ L : ℕ in Filter.atTop,
      Real.exp (-c_h * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) < η := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h1 η hη
    exact Filter.eventually_atTop.mpr ⟨N, fun L hL => by
      simpa [Real.dist_eq, abs_of_pos (Real.exp_pos _)] using hN L hL⟩
  have hev_r : ∀ᶠ L : ℕ in Filter.atTop,
      r.natAbs < 2 ^ Nat.floor ((L : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
    have ht : Filter.Tendsto (fun L : ℕ => (L : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop ((r.natAbs + 1 : ℕ) : ℝ)] with L hL
    have hf : r.natAbs + 1 ≤ Nat.floor ((L : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; exact Nat.le_floor hL
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop L₀).and (hev_lt.and hev_r))
  refine ⟨N, fun L hL => ?_⟩
  obtain ⟨hL_ge, hlt_η, hr_b⟩ := hN L hL
  rw [dist_zero_right]
  exact (hbd L hL_ge r (Int.natAbs_pos.mpr hr) hr_b).trans_lt hlt_η

/-- **Theorem 4B (`0` Axioms):** Unconditional full Weyl equidistribution directly on `C_L`. -/
theorem unconditional_actual_ballot_tree_weyl_equidistribution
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
    unfold ballotNu ballotFourierSum; rw [← Finset.mul_sum, mul_div_assoc]
  simp_rw [hswap]
  have hterm : ∀ r ∈ S,
      Filter.Tendsto (fun L : ℕ => a r * ballotNu 0 0 L ((r * c : ℤ) : ZMod (2 ^ L)))
        Filter.atTop (nhds (if r = 0 then a 0 else 0)) := fun r _ => by
    by_cases hr0 : r = 0
    · subst hr0; simp only [zero_mul, Int.cast_zero, ↓reduceIte]
      have hone : ∀ L : ℕ, ballotNu 0 0 L 0 = 1 := fun L => ballotNu_zero_freq (by norm_num)
      simp_rw [hone, mul_one]; exact tendsto_const_nhds
    · simp only [hr0, ↓reduceIte]
      simpa [mul_zero] using
        (unconditional_actual_ballot_tree_fourier_tendsto_zero (mul_ne_zero hr0 hc)).const_mul (a r)
  simpa [Finset.sum_ite_eq'] using finset_sum_tendsto_nhds S
    (fun r L => a r * ballotNu 0 0 L ((r * c : ℤ) : ZMod (2 ^ L)))
    (fun r => if r = 0 then a 0 else 0) hterm

/-- **Theorem 4C (`0` Axioms):** Unconditional `100.000%` fixed-window `[1, 2^K)` clearance. -/
theorem unconditional_actual_ballot_tree_fixed_window_clearance {K : ℕ} (_hK : 1 ≤ K) :
    Filter.Tendsto
      (fun L : ℕ =>
        ∑ j ∈ Finset.range (2 ^ (K - 1)),
          ‖ballotNu 0 0 L ((2 * j + 1 : ℕ) : ZMod (2 ^ L))‖ ^ 2)
      Filter.atTop (nhds 0) := by
  have hterm : ∀ j ∈ Finset.range (2 ^ (K - 1)),
      Filter.Tendsto
        (fun L : ℕ => ‖ballotNu 0 0 L ((2 * j + 1 : ℕ) : ZMod (2 ^ L))‖ ^ 2)
        Filter.atTop (nhds 0) := fun j _ => by
    have hlim := unconditional_actual_ballot_tree_fourier_tendsto_zero
      (r := ((2 * j + 1 : ℕ) : ℤ)) (by omega)
    simpa using (hlim.norm).pow 2
  simpa using finset_sum_tendsto_nhds (Finset.range (2 ^ (K - 1)))
    (fun j L => ‖ballotNu 0 0 L ((2 * j + 1 : ℕ) : ZMod (2 ^ L))‖ ^ 2)
    (fun _ => (0 : ℝ)) hterm

/-- **Theorem 4D (`0` Axioms):** Unconditional effective arc-discrepancy decay on actual `C_L`. -/
theorem unconditional_actual_ballot_tree_discrepancy {c : ℤ} (hc : c ≠ 0) :
    ∃ (c_disc : ℝ) (L₀ : ℕ), 0 < c_disc ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ (A : ZMod (2 ^ L)) (W : ℕ), W ≤ 2 ^ L →
        |(((ballotFinset 0 0 L).filter
            (fun w => ((c : ZMod (2 ^ L)) * zPreimage L w - A).val < W)).card : ℝ) /
          (ballotCount 0 0 L : ℝ) - (W : ℝ) / (2 : ℝ) ^ L| ≤
        Real.exp (-c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
  obtain ⟨c_h, L₁, hc_h_pos, hbd⟩ :=
    unconditional_subexponential_ballot_fourier_decay (ε := 1 / 2) (by norm_num) (by norm_num)
  let c_disc : ℝ := c_h / 8
  have hc_disc_pos : 0 < c_disc := by dsimp only [c_disc]; positivity
  have hR_big : ∀ᶠ L : ℕ in Filter.atTop,
      16 ≤ Real.exp ((c_h / 2) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) :=
    (Real.tendsto_exp_atTop.comp (by
      simpa [mul_div_assoc] using tendsto_log_div_log_log_atTop.const_mul_atTop (by positivity : 0 < c_h / 2))).eventually_ge_atTop 16
  have hE16 : ∀ᶠ L : ℕ in Filter.atTop,
      16 ≤ Real.exp ((c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) :=
    (Real.tendsto_exp_atTop.comp (by
      simpa [mul_div_assoc] using tendsto_log_div_log_log_atTop.const_mul_atTop (by positivity : 0 < c_h / 8))).eventually_ge_atTop 16
  have hE_small : ∀ᶠ L : ℕ in Filter.atTop,
      8 * (1 + Real.log (Real.exp ((c_h / 2) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))) ≤
        Real.exp ((c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
    have hlin := exp_mul_ge_lin_of_big (a := c_h / 8) (b := 8 * (1 + c_h / 2)) (by positivity) (by positivity)
    filter_upwards [tendsto_log_div_log_log_atTop.eventually hlin,
      tendsto_log_div_log_log_atTop.eventually_ge_atTop 0] with L hL hnn
    rw [Real.log_exp]
    have hl : 8 * (1 + (c_h / 2) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ≤
        8 * (1 + c_h / 2) * (1 + Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
      rw [mul_div_assoc]; nlinarith
    have hrw : (c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) =
        (c_h / 8) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by ring
    rw [hrw]; exact hl.trans hL
  have hcR_lt : ∀ᶠ L : ℕ in Filter.atTop,
      (c.natAbs : ℝ) * Real.exp ((c_h / 2) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) <
        (2 : ℝ) ^ Nat.floor ((L : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
    have hlog_dom : ∀ᶠ L : ℕ in Filter.atTop,
        Real.log ((c.natAbs : ℝ) + 1) + (c_h / 2) * Real.log (L : ℝ) <
          (1 / 2 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) * Real.log 2 := by
      have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : ∀ᶠ L : ℕ in Filter.atTop,
          (c_h / 2) * Real.log (L : ℝ) < (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) * Real.log 2 := by
        have ht : Filter.Tendsto (fun x : ℝ => x ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop :=
          tendsto_rpow_atTop (by norm_num)
        filter_upwards [(ht.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
          (16 * (c_h / 2) / Real.log 2), Filter.eventually_ge_atTop 4] with L hL hL4
        have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
        have hlog_le : Real.log (L : ℝ) ≤ 4 * (L : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ))
          have h2 : Real.log (L : ℝ) = 4 * Real.log ((L : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [Real.log_rpow hL_pos]; ring
          linarith
        have hsp : (L : ℝ) ^ (1 / 2 : ℝ) = (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hL_pos]; norm_num
        have hm := (div_lt_iff₀ hlog2_pos).mp hL
        dsimp only [Function.comp_apply] at hm
        have hq_pos : 0 < (L : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ)
        have h2 : 16 * (c_h / 2) * (L : ℝ) ^ (1 / 4 : ℝ) <
            (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ) * Real.log 2 := by nlinarith only [hm, hq_pos]
        have h3 : (c_h / 2) * Real.log (L : ℝ) ≤ 4 * (c_h / 2) * (L : ℝ) ^ (1 / 4 : ℝ) := by
          nlinarith only [hlog_le, hc_h_pos]
        rw [hsp]; linarith only [h2, h3]
      have h2 : ∀ᶠ L : ℕ in Filter.atTop,
          Real.log ((c.natAbs : ℝ) + 1) < (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) * Real.log 2 := by
        filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop).eventually_gt_atTop
            (Real.log ((c.natAbs : ℝ) + 1) / ((1 / 4 : ℝ) * Real.log 2))] with L hL
        dsimp only [Function.comp_apply] at hL
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (1 / 4 : ℝ) * Real.log 2)).mp hL
        linarith
      filter_upwards [h1, h2] with L hl1 hl2; linarith
    filter_upwards [hlog_dom, Filter.eventually_ge_atTop 16,
      tendsto_log_log_atTop.eventually_ge_atTop 1] with L hdom hL16 hll1
    have hlog_lhs : Real.log ((c.natAbs : ℝ) *
        Real.exp ((c_h / 2) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) ≤
        Real.log ((c.natAbs : ℝ) + 1) + (c_h / 2) * Real.log (L : ℝ) := by
      have hc1 : (1 : ℝ) ≤ (c.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hc
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
      have h1 : Real.log (c.natAbs : ℝ) ≤ Real.log ((c.natAbs : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 : (c_h / 2) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) ≤
          (c_h / 2) * Real.log (L : ℝ) :=
        div_le_self (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L)))) hll1
      linarith
    have hlog_rhs : (1 / 2 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) * Real.log 2 ≤
        Real.log ((2 : ℝ) ^ Nat.floor ((L : ℝ) ^ (1 - (1 / 2 : ℝ)))) := by
      rw [Real.log_pow, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      have hf : (L : ℝ) ^ (1 / 2 : ℝ) - 1 ≤ (Nat.floor ((L : ℝ) ^ (1 / 2 : ℝ)) : ℝ) :=
        (Nat.sub_one_lt_floor _).le
      have hge4 : (4 : ℝ) ≤ (L : ℝ) ^ (1 / 2 : ℝ) := by
        calc (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
          _ ≤ (L : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hL16) (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [Real.log_two_gt_d9])
    have he := Real.exp_lt_exp.mpr (lt_of_le_of_lt hlog_lhs (lt_of_lt_of_le hdom hlog_rhs))
    rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at he
  have hev : ∀ᶠ L : ℕ in Filter.atTop,
      L₁ ≤ L ∧ 16 ≤ L ∧
      16 ≤ Real.exp ((c_h / 2) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ∧
      16 ≤ Real.exp ((c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ∧
      8 * (1 + Real.log (Real.exp ((c_h / 2) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))) ≤
        Real.exp ((c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ∧
      (c.natAbs : ℝ) * Real.exp ((c_h / 2) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) <
        (2 : ℝ) ^ Nat.floor ((L : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop L₁, Filter.eventually_ge_atTop 16,
      hR_big, hE16, hE_small, hcR_lt] with L h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨c_disc, L₀, hc_disc_pos, fun L hL A W hW => ?_⟩
  obtain ⟨hLL1, hL16, hR16_r, hE16_r, hE_bd, hprod_lt⟩ := hL₀ L hL
  set E_u : ℝ := Real.exp ((c_h / 2) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))
  let R : ℕ := Nat.floor E_u
  have hR16 : 16 ≤ R := Nat.le_floor hR16_r
  have hR_le : (R : ℝ) ≤ E_u := Nat.floor_le (Real.exp_pos _).le
  have hR_ge_half : E_u / 2 ≤ (R : ℝ) := by linarith [(Nat.sub_one_lt_floor E_u).le]
  have hR_hi : R ≤ 2 ^ (L - 2) := by
    have hfl_le : Nat.floor ((L : ℝ) ^ (1 - (1 / 2 : ℝ))) ≤ L - 2 := by
      have h1 : (L : ℝ) ^ (1 / 2 : ℝ) ≤ (L : ℝ) - 2 := by
        have hL16_r : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL16
        have hsq : ((L : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (L : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (L : ℝ)) (1 / 2 : ℝ)]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      exact Nat.floor_le_of_le (by rwa [Nat.cast_sub (by omega)])
    have hR_lt_2fl : (R : ℝ) < (2 : ℝ) ^ Nat.floor ((L : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
      have hc1 : (1 : ℝ) ≤ (c.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hc
      nlinarith
    have hR_lt_nat : R < 2 ^ Nat.floor ((L : ℝ) ^ (1 - (1 / 2 : ℝ))) := by exact_mod_cast hR_lt_2fl
    exact hR_lt_nat.le.trans (Nat.pow_le_pow_right (by decide) hfl_le)
  let Δ : ℕ := Nat.floor ((2 : ℝ) ^ L / Real.sqrt (R : ℝ))
  have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (R : ℝ) := by
    calc (4 : ℝ) = Real.sqrt 16 := by norm_num
      _ ≤ Real.sqrt (R : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hR16)
  have hΔ_hi : Δ ≤ 2 ^ (L - 2) := by
    have hpow : (2 : ℝ) ^ L = 4 * (2 : ℝ) ^ (L - 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, show 2 + (L - 2) = L by omega]
    exact Nat.floor_le_of_le (by
      push_cast; rw [hpow, div_le_iff₀ (by linarith)]
      nlinarith only [hsqrt_ge4, show (0 : ℝ) ≤ (2 : ℝ) ^ (L - 2) by positivity])
  have hΔ1 : 1 ≤ Δ := Nat.floor_pos.mpr (by
    rw [one_le_div (by linarith)]
    have hsq : Real.sqrt (R : ℝ) ≤ (R : ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg R)]
    exact hsq.trans (by exact_mod_cast (hR_hi.trans (Nat.pow_le_pow_right (by decide) (by omega)))))
  have htrap := ballot_arc_discrepancy_le_trapezoid (c := c) (by omega : 2 ≤ L) hΔ1 hΔ_hi
    (by omega : 1 ≤ R) hR_hi hW A
  have hΔ_le : (Δ : ℝ) ≤ (2 : ℝ) ^ L / Real.sqrt (R : ℝ) := Nat.floor_le (by positivity)
  have hΔ_ge : (2 : ℝ) ^ L / (2 * Real.sqrt (R : ℝ)) ≤ (Δ : ℝ) := by
    have h2 : 1 ≤ (2 : ℝ) ^ L / (2 * Real.sqrt (R : ℝ)) := by
      rw [one_le_div (by linarith)]
      have hsq : Real.sqrt (R : ℝ) ≤ (R : ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg R)]
      have h2R : 2 * (R : ℝ) ≤ (2 : ℝ) ^ L := by
        exact_mod_cast (show 2 * R ≤ 2 ^ L by
          calc 2 * R ≤ 2 * 2 ^ (L - 2) := Nat.mul_le_mul_left 2 hR_hi
            _ ≤ 2 ^ L := by
                have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : L - 2 + 1 ≤ L)
                rwa [pow_succ'] at this)
      linarith
    have hhalf_eq : (2 : ℝ) ^ L / Real.sqrt (R : ℝ) = 2 * ((2 : ℝ) ^ L / (2 * Real.sqrt (R : ℝ))) := by ring
    linarith [(Nat.sub_one_lt_floor ((2 : ℝ) ^ L / Real.sqrt (R : ℝ))).le, hhalf_eq]
  have hterm12 : 2 * (Δ : ℝ) / (2 : ℝ) ^ L + (2 : ℝ) ^ L / ((Δ : ℝ) * (R : ℝ)) ≤
      4 / Real.sqrt (R : ℝ) := by
    have ht1 : 2 * (Δ : ℝ) / (2 : ℝ) ^ L ≤ 2 / Real.sqrt (R : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      linarith [(le_div_iff₀ (by linarith : 0 < Real.sqrt (R : ℝ))).mp hΔ_le]
    have ht2 : (2 : ℝ) ^ L / ((Δ : ℝ) * (R : ℝ)) ≤ 2 / Real.sqrt (R : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have h1 : (2 : ℝ) ^ L ≤ 2 * Real.sqrt (R : ℝ) * (Δ : ℝ) := by
        linarith [(div_le_iff₀ (by linarith : 0 < 2 * Real.sqrt (R : ℝ))).mp hΔ_ge]
      have hsq : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg R)
      nlinarith
    have h4eq : 2 / Real.sqrt (R : ℝ) + 2 / Real.sqrt (R : ℝ) = 4 / Real.sqrt (R : ℝ) := by ring
    linarith [h4eq]
  have hsup_le : (Finset.Icc 1 R).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (by omega : 1 ≤ R)⟩⟩
      (fun r : ℕ => ‖ballotNu 0 0 L ((c * (r : ℤ) : ℤ) : ZMod (2 ^ L))‖) ≤
      Real.exp (-c_h * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
    refine Finset.sup'_le _ _ fun r hr => ?_
    have hr' := Finset.mem_Icc.mp hr
    have hr_abs : (c * (r : ℤ)).natAbs = c.natAbs * r := by rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hr_lt : (c * (r : ℤ)).natAbs < 2 ^ Nat.floor ((L : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
      have : ((c.natAbs * r : ℕ) : ℝ) < (2 : ℝ) ^ Nat.floor ((L : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
        calc ((c.natAbs * r : ℕ) : ℝ) = (c.natAbs : ℝ) * (r : ℝ) := by push_cast; ring
          _ ≤ (c.natAbs : ℝ) * E_u :=
              mul_le_mul_of_nonneg_left ((by exact_mod_cast hr'.2 : (r : ℝ) ≤ (R : ℝ)).trans hR_le) (by positivity)
          _ < _ := hprod_lt
      rw [hr_abs]; exact_mod_cast this
    have hr1 : 1 ≤ (c * (r : ℤ)).natAbs := by
      rw [hr_abs]; exact Nat.mul_pos (Int.natAbs_pos.mpr hc) (by omega)
    exact hbd L hLL1 (c * (r : ℤ)) hr1 hr_lt
  have hsqrt_inv : 4 / Real.sqrt (R : ℝ) ≤
      8 * Real.exp (-(c_h / 4) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
    have hE4 : Real.exp ((c_h / 4) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ^ 2 = E_u := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hR_sq : Real.exp ((c_h / 4) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) / 2 ≤
        Real.sqrt (R : ℝ) := by
      have : (Real.exp ((c_h / 4) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) / 2) ^ 2 ≤ (R : ℝ) := by
        rw [div_pow, hE4]; linarith
      nlinarith [Real.sqrt_nonneg (R : ℝ), Real.sq_sqrt (Nat.cast_nonneg R),
        Real.exp_pos ((c_h / 4) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))]
    rw [show -(c_h / 4) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) =
      -((c_h / 4) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) by ring, Real.exp_neg]
    rw [div_le_iff₀ (by linarith)]
    calc (4 : ℝ) = 8 * (Real.exp ((c_h / 4) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))⁻¹ *
            (Real.exp ((c_h / 4) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) / 2) := by
              field_simp [(Real.exp_pos _).ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR_sq (by positivity)
  have hlogR_le : Real.log (R : ℝ) ≤ Real.log E_u := Real.log_le_log (by positivity) hR_le
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
  have ht3_le : 2 * (1 + Real.log (R : ℝ)) *
      Real.exp (-c_h * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ≤
      Real.exp (-(c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) / 2 := by
    have h4 : 2 * (1 + Real.log (R : ℝ)) ≤ (1 / 2) *
        Real.exp ((c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by linarith
    have h2 : Real.exp ((c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
        Real.exp (-c_h * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) =
        Real.exp (-(7 * c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdiv_nn : 0 ≤ Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) := by
      have hle := (Real.log_le_log (by norm_num) hR16_r).trans_eq (Real.log_exp _)
      have h16 : (0 : ℝ) ≤ Real.log 16 := Real.log_nonneg (by norm_num)
      have hmul_nn : 0 ≤ (c_h / 2) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
        linarith [show (c_h / 2) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) =
          (c_h / 2) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) by ring]
      exact nonneg_of_mul_nonneg_right hmul_nn (by positivity)
    have h3 : Real.exp (-(7 * c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ≤
        Real.exp (-(c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) :=
      Real.exp_le_exp.mpr (by
        have hl1 : -(7 * c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) =
            -(7 * c_h / 8) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by ring
        have hl2 : -(c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) =
            -(c_h / 8) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by ring
        rw [hl1, hl2]; nlinarith)
    calc 2 * (1 + Real.log (R : ℝ)) * Real.exp (-c_h * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))
        ≤ ((1 / 2) * Real.exp ((c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) *
            Real.exp (-c_h * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) :=
            mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = (1 / 2) * Real.exp (-(7 * c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
            rw [mul_assoc, h2]
      _ ≤ Real.exp (-(c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) / 2 := by linarith
  have h8_le : 8 * Real.exp (-(c_h / 4) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ≤
      Real.exp (-(c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) / 2 := by
    have hm := mul_le_mul_of_nonneg_right hE16_r
      (Real.exp_pos (-(c_h / 4) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))).le
    have hprod : Real.exp ((c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
        Real.exp (-(c_h / 4) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) =
        Real.exp (-(c_h / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have ht3_full := mul_le_mul_of_nonneg_left hsup_le (by linarith : 0 ≤ 2 * (1 + Real.log (R : ℝ)))
  dsimp only [c_disc]
  linarith

/-! ## 2. Principal Declaration (`#605`) -/

/-- **Principal Declaration (`#605`, `0` Axioms, Zero Diophantine Hypotheses):**
Unconditional effective `2`-adic two-logarithm lower bound (`C_2log = 94080000`), run-pair
transition cap, `minLoud = Ω(log L / log log L)` telescoping bound, effective subexponential
(`K = ⌊L^{1-ε}⌋`) and quasi-linear (`log(L / (K + 1)) / log log L → ∞`) Fourier decay,
unconditional full Weyl equidistribution, `100.000%` fixed-window `[1, 2^K)` clearance, and
quantitative `exp(-c_disc log L / log log L)` arc-discrepancy decay directly on the actual
unweighted Collatz strict-ballot tree `C_L`. -/
theorem unconditional_two_adic_two_log_and_actual_ballot_tree_equidistribution_core :
    (∀ (e H r : ℕ) (b : ℤ), Odd b → Odd r → 1 ≤ H → b.natAbs < 2 ^ H → r < 2 ^ H →
      (3 : ℤ) ^ e * b ≠ (r : ℤ) →
      (padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs : ℝ) ≤
        (C_2log : ℝ) * (H : ℝ) * (Real.log (max (e : ℝ) 4)) ^ 2) ∧
    (∀ (u r H q : ℕ), Odd q → 1 ≤ H → q < 2 ^ H → r ≤ H →
      (padicValNat 2 (3 ^ u * q + (2 ^ r - 1)) : ℝ) ≤
        (C_2log : ℝ) * (H : ℝ) * (Real.log (max (u : ℝ) 4)) ^ 2) ∧
    (∀ (L_eff K_eff r t m : ℕ), 16 ≤ L_eff → Odd r → r < 2 ^ K_eff →
      K_eff ≤ t → t < L_eff → 2 ^ t ≤ 3 ^ m → m ≤ t →
      Real.log (((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37)) ≤
        (((minLoud L_eff (L_eff - 14) r t m : ℕ) : ℝ) + 2) *
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L_eff : ℝ)))) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (c_ε : ℝ) (L₀ : ℕ), 0 < c_ε ∧
        ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ, 1 ≤ r.natAbs →
          r.natAbs < 2 ^ Nat.floor ((L : ℝ) ^ (1 - ε)) →
          ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤
            Real.exp (-c_ε * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) ∧
    (∀ K : ℕ → ℕ, (∀ L, 1 ≤ K L) → (∀ᶠ L in Filter.atTop, 2 * K L ≤ L) →
      Filter.Tendsto (fun L : ℕ => Real.log ((L : ℝ) / ((K L : ℝ) + 1)) / Real.log (Real.log (L : ℝ)))
        Filter.atTop Filter.atTop →
      ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ,
        1 ≤ r.natAbs → r.natAbs < 2 ^ (K L) →
        ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ < η) ∧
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
        Filter.atTop (nhds 0)) ∧
    (∀ c : ℤ, c ≠ 0 →
      ∃ (c_disc : ℝ) (L₀ : ℕ), 0 < c_disc ∧
        ∀ L : ℕ, L₀ ≤ L → ∀ (A : ZMod (2 ^ L)) (W : ℕ), W ≤ 2 ^ L →
          |(((ballotFinset 0 0 L).filter
              (fun w => ((c : ZMod (2 ^ L)) * zPreimage L w - A).val < W)).card : ℝ) /
            (ballotCount 0 0 L : ℝ) - (W : ℝ) / (2 : ℝ) ^ L| ≤
          Real.exp (-c_disc * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) :=
  ⟨fun _ _ _ _ hb hr hH hbl hrl hne =>
     unconditional_two_adic_two_log_three_pow_mul_sub_bound hb hr hH hbl hrl hne,
   fun _ _ _ _ hq hH hql hrl =>
     unconditional_two_adic_two_log_run_pair_cap hq hH hql hrl,
   fun L_eff K_eff r t m hL hr hrlt hKt ht hle hmt =>
     unconditional_minLoud_log_bound L_eff K_eff r t m hL hr hrlt hKt ht hle hmt,
   fun _ h0 h1 => unconditional_subexponential_ballot_fourier_decay h0 h1,
   fun K h1 h2 h3 => unconditional_quasilinear_ballot_fourier_vanishing K h1 h2 h3,
   fun _ hr => unconditional_actual_ballot_tree_fourier_tendsto_zero hr,
   fun _ hc S a => unconditional_actual_ballot_tree_weyl_equidistribution hc S a,
   fun _ hK => unconditional_actual_ballot_tree_fixed_window_clearance hK,
   fun _ hc => unconditional_actual_ballot_tree_discrepancy hc⟩

end

end CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore

/- APAF Bioinformatics | UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore.lean | Approved | 2026-12-20 -/
