/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ZeroPremiseSubUnitOrbitSummabilityAndBallotHorizonCore
import CollatzAnalytic.TwoLogWuPadeKappa9
import CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore
import CollatzAnalytic.ConstantBandSliceExtinctionCore

/-!
# Universal `FrontierCycleWitness` Median Floor & Two-Sided Ballot Asymmetry (`Track 86A`, `#542`)

Establishes universal structural constraints across ALL `FrontierCycleWitness` cycles (including
`Seam2B_MacroscopicHighAltitudeResidence`) with zero extra hypotheses for (1)–(3):

1. **`frontier_cycle_half_elements_super_power_floor` (`0` Premises):**
   For every `σ > binaryEntropy (log 2 / log 3)`, at least half of all cycle elements satisfy
   `c_σ * S^(1/σ) < x_t` (`c_19 * S^(20/19)` at `σ = 19 / 20`).
2. **`frontier_cycle_backward_ballot_strict` (`0` Premises):**
   Global backward ballot cone: for EVERY `1 ≤ L ≤ W.S`, the trailing length-`L` block ending at
   `W.x_min` obeys `3 ^ m_back < 2 ^ L`.
3. **`frontier_cycle_forward_ballot_wu_and_openai_repulsion` (`0` Premises for Wu `κ = 9`):**
   Forward ballot cone + repulsion from `W.x_min`: `2 ^ L < 3 ^ m_fwd` and
   `W.x_min / (C * L^κ) < iterShortcut L W.x_min - W.x_min` across `C₉ * L^10 < 3 * W.x_min`
   unconditionally (`κ = 9`), and `C_ε * L^(2 + ε) < 3 * W.x_min` under OpenAI Family `382`.
4. **`universal_frontier_cycle_median_floor_and_two_sided_ballot_repulsion` (`#542`):**
   Principal declaration bundling (1), (2), and (3).
-/

namespace CollatzAnalytic.UniversalCycleMedianFloorAndTwoSidedBallotCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore
open CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
open CollatzAnalytic.ZeroPremiseSubUnitOrbitSummabilityAndBallotHorizonCore
open CollatzAnalytic.TwoLogWuPadeKappa9

/-! ## 1. Universal Half-Cycle `c_σ * S^(1/σ)` Median Altitude Floor (`0` Premises) -/

/-- For every `σ > binaryEntropy (log 2 / log 3)`, at least half the elements of every
`FrontierCycleWitness` exceed `c_σ * W.S ^ (1 / σ)` (`c_19 * W.S ^ (20 / 19)` at `σ = 19 / 20`). -/
theorem frontier_cycle_half_elements_super_power_floor
    {σ : ℝ} (hσ : binaryEntropy (Real.log 2 / Real.log 3) < σ) :
    ∃ c_σ : ℝ, 0 < c_σ ∧
      ∀ W : FrontierCycleWitness,
        (W.S : ℝ) / 2 ≤
          (((Finset.range W.S).filter (fun t =>
            c_σ * (W.S : ℝ) ^ (1 / σ) < (iterShortcut t W.x_min : ℝ))).card : ℝ) := by
  obtain ⟨C_σ, hCσ_pos, hsum_unif, _⟩ := frontier_cycle_uniform_rpow_sum_and_seam2a_sub_power_discharge hσ
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hl3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hH_pos := binaryEntropy_pos_of_mem (div_pos hl2 hl3)
    ((div_lt_one hl3).mpr (Real.log_lt_log (by norm_num) (by norm_num)))
  have hσ_pos : 0 < σ := by linarith
  let c_σ : ℝ := (1 / (2 * C_σ)) ^ (1 / σ)
  have hc_pos : 0 < c_σ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨c_σ, hc_pos, fun W => ?_⟩
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  let A_hi := (Finset.range W.S).filter (fun t => c_σ * (W.S : ℝ) ^ (1 / σ) < (iterShortcut t W.x_min : ℝ))
  let B_lo := (Finset.range W.S).filter (fun t => (iterShortcut t W.x_min : ℝ) ≤ c_σ * (W.S : ℝ) ^ (1 / σ))
  have hsplit : W.S = A_hi.card + B_lo.card := by
    have hs := Finset.card_filter_add_card_filter_not (s := Finset.range W.S)
      (p := fun t => c_σ * (W.S : ℝ) ^ (1 / σ) < (iterShortcut t W.x_min : ℝ))
    rw [Finset.card_range] at hs
    simpa only [A_hi, B_lo, not_lt] using hs.symm
  have hBlo_gt : (W.S : ℝ) / 2 < (B_lo.card : ℝ) := by
    have hR : (W.S : ℝ) = (A_hi.card : ℝ) + (B_lo.card : ℝ) := by exact_mod_cast hsplit
    linarith
  have hS_pos : (0 : ℝ) < (W.S : ℝ) := by exact_mod_cast W.hS
  have hc_pow : (c_σ * (W.S : ℝ) ^ (1 / σ)) ^ σ = (W.S : ℝ) / (2 * C_σ) := by
    rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hS_pos.le _),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (2 * C_σ)),
      ← Real.rpow_mul hS_pos.le, one_div_mul_cancel hσ_pos.ne',
      Real.rpow_one, Real.rpow_one]
    ring
  have hsum_Blo : (B_lo.card : ℝ) * ((2 * C_σ) / (W.S : ℝ)) ≤
      ∑ t ∈ B_lo, (1 : ℝ) / (iterShortcut t W.x_min : ℝ) ^ σ := by
    have hpt : ∀ t ∈ B_lo, (2 * C_σ) / (W.S : ℝ) ≤ (1 : ℝ) / (iterShortcut t W.x_min : ℝ) ^ σ := by
      intro t ht
      have hle := (Finset.mem_filter.mp ht).2
      have hxt_pos : (0 : ℝ) < (iterShortcut t W.x_min : ℝ) := by
        exact_mod_cast le_trans (by have := W.hx_ge3; omega) (W.hmin t)
      have hrp := Real.rpow_le_rpow hxt_pos.le hle hσ_pos.le
      rw [hc_pow] at hrp
      have hdiv_le : (2 * C_σ) / (W.S : ℝ) ≤ 1 / (iterShortcut t W.x_min : ℝ) ^ σ := by
        calc (2 * C_σ) / (W.S : ℝ)
            = 1 / ((W.S : ℝ) / (2 * C_σ)) := by field_simp [hCσ_pos.ne', hS_pos.ne']
          _ ≤ 1 / (iterShortcut t W.x_min : ℝ) ^ σ :=
              one_div_le_one_div_of_le (Real.rpow_pos_of_pos hxt_pos σ) hrp
      exact hdiv_le
    calc (B_lo.card : ℝ) * ((2 * C_σ) / (W.S : ℝ))
        = ∑ _t ∈ B_lo, (2 * C_σ) / (W.S : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ B_lo, (1 : ℝ) / (iterShortcut t W.x_min : ℝ) ^ σ := Finset.sum_le_sum hpt
  have hsum_le_C : ∑ t ∈ B_lo, (1 : ℝ) / (iterShortcut t W.x_min : ℝ) ^ σ ≤ C_σ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
      (hsum_unif W)
  have hC_lt : C_σ < (B_lo.card : ℝ) * ((2 * C_σ) / (W.S : ℝ)) := by
    have hm := mul_lt_mul_of_pos_right hBlo_gt (show 0 < (2 * C_σ) / (W.S : ℝ) by positivity)
    have hid : ((W.S : ℝ) / 2) * ((2 * C_σ) / (W.S : ℝ)) = C_σ := by
      field_simp [hS_pos.ne']
    linarith
  linarith

/-! ## 2. Exact Shortcut Multiplicative Drift & Global Backward Ballot Cone (`0` Premises) -/

private lemma onesTotal_pos_of_first {L : ℕ} (hL : 1 ≤ L) {w : ℕ → Bool} (hw0 : w 0 = true) :
    1 ≤ onesTotal L w := by
  induction L with
  | zero => omega
  | succ L ih =>
      rw [onesTotal_succ]
      by_cases hL0 : L = 0
      · subst hL0; simp [onesTotal, hw0]
      · have := ih (by omega); omega

/-- Exact shortcut `L`-step multiplicative drift `3^m * y ≤ 2^L * iterShortcut L y`, with
strict inequality whenever `1 ≤ m`. -/
theorem iterShortcut_three_pow_mul_le_two_pow_mul (L y : ℕ) :
    let m := onesTotal L (fun k => (iterShortcut k y % 2 == 1))
    3 ^ m * y ≤ 2 ^ L * iterShortcut L y ∧ (1 ≤ m → 3 ^ m * y < 2 ^ L * iterShortcut L y) := by
  induction L with
  | zero =>
      intro m
      exact ⟨by simp [m, onesTotal, iterShortcut], fun h => by
        exfalso
        simp [m, onesTotal] at h⟩
  | succ L ih =>
      intro m
      let mL := onesTotal L (fun k => (iterShortcut k y % 2 == 1))
      have hm_eq : m = mL + if (iterShortcut L y % 2 == 1) = true then 1 else 0 := by
        dsimp [m, mL]; exact onesTotal_succ L _
      rw [iterShortcut_succ_right]
      by_cases hev : iterShortcut L y % 2 = 0
      · have hm' : m = mL := by
          rw [hm_eq]; have hb : (iterShortcut L y % 2 == 1) = false := by simp [hev]
          simp [hb]
        have hsc : 2 * shortcutStep (iterShortcut L y) = iterShortcut L y := by
          unfold shortcutStep; simp [hev]; omega
        rw [hm', pow_succ', mul_comm 2 (2 ^ L), mul_assoc (2 ^ L), hsc]
        exact ih
      · have hodd : iterShortcut L y % 2 = 1 := by omega
        have hm' : m = mL + 1 := by
          rw [hm_eq]; have hb : (iterShortcut L y % 2 == 1) = true := by simp [hodd]
          simp [hb]
        have hsc : 2 * shortcutStep (iterShortcut L y) = 3 * iterShortcut L y + 1 := by
          unfold shortcutStep; simp [hodd]; omega
        have h2_pos : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
        rw [hm', pow_succ', pow_succ', mul_assoc 3, mul_comm 2 (2 ^ L), mul_assoc (2 ^ L), hsc]
        have hstrict : 3 * (3 ^ mL * y) < 2 ^ L * (3 * iterShortcut L y + 1) := by
          have hns := ih.1
          calc 3 * (3 ^ mL * y) ≤ 3 * (2 ^ L * iterShortcut L y) := Nat.mul_le_mul_left 3 hns
            _ = 2 ^ L * (3 * iterShortcut L y) := by ring
            _ < 2 ^ L * (3 * iterShortcut L y + 1) := by nlinarith
        exact ⟨hstrict.le, fun _ => hstrict⟩

/-- **Universal Backward Ballot Cone Across the Entire Cycle (`0` Premises):**
For every `W : FrontierCycleWitness` and every `1 ≤ L ≤ W.S`, the trailing length-`L` block
ending at `W.x_min` satisfies `3 ^ m_back < 2 ^ L`. -/
theorem frontier_cycle_backward_ballot_strict (W : FrontierCycleWitness)
    {L : ℕ} (hL1 : 1 ≤ L) (hLS : L ≤ W.S) :
    let m_back := onesTotal L (fun k => (iterShortcut (W.S - L + k) W.x_min % 2 == 1))
    3 ^ m_back < 2 ^ L := by
  intro m_back
  let y := iterShortcut (W.S - L) W.x_min
  have hy_eq : ∀ k : ℕ, iterShortcut (W.S - L + k) W.x_min = iterShortcut k y := fun k => by
    dsimp [y]; rw [iterShortcut_add]
  have hm_eq : m_back = onesTotal L (fun k => (iterShortcut k y % 2 == 1)) := by
    dsimp [m_back]; congr 1; ext k; rw [hy_eq k]
  have hcyc_y : iterShortcut L y = W.x_min := by
    dsimp [y]; rw [← iterShortcut_add, show W.S - L + L = W.S by omega, W.hcyc]
  have hmul := (iterShortcut_three_pow_mul_le_two_pow_mul L y).1
  rw [← hm_eq, hcyc_y] at hmul
  have hy_ge : W.x_min ≤ y := W.hmin (W.S - L)
  have hx_pos : 0 < W.x_min := by have := W.hx_ge3; omega
  have hpow_le : 3 ^ m_back ≤ 2 ^ L := by
    have h1 : 3 ^ m_back * W.x_min ≤ 3 ^ m_back * y := Nat.mul_le_mul_left _ hy_ge
    nlinarith
  have hne : 3 ^ m_back ≠ 2 ^ L := by
    by_cases hm0 : m_back = 0
    · rw [hm0]; simp; have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL1; omega
    · have hev : (2 ^ L) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
      have hodd : (3 ^ m_back) % 2 = 1 := three_pow_mod_two m_back
      omega
  exact lt_of_le_of_ne hpow_le hne

/-! ## 3. Forward Ballot Horizon & Repulsion from `W.x_min` (`Wu κ = 9` & `OAI 382`) -/

private lemma frontier_cycle_forward_log_cap (W : FrontierCycleWitness) (L : ℕ) :
    let m := onesTotal L (fun k => (iterShortcut k W.x_min % 2 == 1))
    (L : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (L : ℝ) / (3 * (W.x_min : ℝ)) := by
  intro m
  have hx_pos : (0 : ℝ) < (W.x_min : ℝ) := by exact_mod_cast (by have := W.hx_ge3; omega : 0 < W.x_min)
  have hcard : (((Finset.range L).filter (fun t => iterShortcut t W.x_min % 2 == 1)).card : ℝ) = (m : ℝ) := by
    exact_mod_cast by
      dsimp [m]
      induction L with
      | zero => simp [onesTotal]
      | succ L ih =>
          rw [Finset.range_add_one, Finset.filter_insert, onesTotal_succ]
          split_ifs with hb
          · rw [Finset.card_insert_of_notMem (by simp), ih]
          · rw [ih]; omega
  have htel : ∑ t ∈ Finset.range L,
      (Real.log (iterShortcut (t + 1) W.x_min : ℝ) - Real.log (iterShortcut t W.x_min : ℝ)) =
      Real.log (iterShortcut L W.x_min : ℝ) - Real.log (W.x_min : ℝ) := by
    rw [Finset.sum_range_sub (fun t => Real.log (iterShortcut t W.x_min : ℝ))]
    rfl
  have htel_nn : 0 ≤ Real.log (iterShortcut L W.x_min : ℝ) - Real.log (W.x_min : ℝ) := by
    have hle : (W.x_min : ℝ) ≤ (iterShortcut L W.x_min : ℝ) := by exact_mod_cast W.hmin L
    linarith [Real.log_le_log hx_pos hle]
  have hterm : ∑ t ∈ Finset.range L,
      (Real.log (iterShortcut (t + 1) W.x_min : ℝ) - Real.log (iterShortcut t W.x_min : ℝ)) ≤
      ∑ t ∈ Finset.range L,
        ((if iterShortcut t W.x_min % 2 = 1 then Real.log 3 else 0) +
          (1 / 3 : ℝ) / (iterShortcut t W.x_min : ℝ) - Real.log 2) := by
    refine Finset.sum_le_sum fun t _ => ?_
    rw [iterShortcut_succ_right]
    have hx1 : 1 ≤ iterShortcut t W.x_min := le_trans (by have := W.hx_ge3; omega) (W.hmin t)
    have hst := shortcutStep_log_step_bound hx1
    have h13 : (1 / 3 : ℝ) / (iterShortcut t W.x_min : ℝ) = 1 / (3 * (iterShortcut t W.x_min : ℝ)) := by ring
    have hpos3 : (0 : ℝ) ≤ (1 / 3 : ℝ) / (iterShortcut t W.x_min : ℝ) := by positivity
    by_cases hodd : iterShortcut t W.x_min % 2 = 1
    · simp only [hodd, ↓reduceIte] at hst ⊢; linarith
    · simp only [hodd, ↓reduceIte] at hst ⊢; linarith
  have hm_eq : ∑ t ∈ Finset.range L,
      (if iterShortcut t W.x_min % 2 = 1 then Real.log 3 else 0) = (m : ℝ) * Real.log 3 := by
    have hfil : ∀ t : ℕ, (if iterShortcut t W.x_min % 2 = 1 then Real.log 3 else 0) =
        if (iterShortcut t W.x_min % 2 == 1) = true then Real.log 3 else 0 := fun t => by
      by_cases h : iterShortcut t W.x_min % 2 = 1 <;> simp [h]
    simp_rw [hfil, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
  have h13_sum : ∑ t ∈ Finset.range L, (1 / 3 : ℝ) / (iterShortcut t W.x_min : ℝ) ≤
      (L : ℝ) / (3 * (W.x_min : ℝ)) := by
    calc ∑ t ∈ Finset.range L, (1 / 3 : ℝ) / (iterShortcut t W.x_min : ℝ)
        ≤ ∑ _t ∈ Finset.range L, (1 : ℝ) / (3 * (W.x_min : ℝ)) := Finset.sum_le_sum fun t _ => by
          have hge : 3 * (W.x_min : ℝ) ≤ 3 * (iterShortcut t W.x_min : ℝ) := by
            gcongr; exact_mod_cast W.hmin t
          rw [show (1 / 3 : ℝ) / (iterShortcut t W.x_min : ℝ) =
              1 / (3 * (iterShortcut t W.x_min : ℝ)) by ring]
          exact one_div_le_one_div_of_le (by positivity) hge
      _ = (L : ℝ) / (3 * (W.x_min : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hrec : ∑ t ∈ Finset.range L,
      ((if iterShortcut t W.x_min % 2 = 1 then Real.log 3 else 0) +
        (1 / 3 : ℝ) / (iterShortcut t W.x_min : ℝ) - Real.log 2) =
      (m : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 +
        ∑ t ∈ Finset.range L, (1 / 3 : ℝ) / (iterShortcut t W.x_min : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, hm_eq]
    ring
  linarith

private lemma frontier_cycle_forward_ballot_of_measure (W : FrontierCycleWitness)
    {L : ℕ} (hL1 : 1 ≤ L) {κ C_κ : ℝ} (hmeas : HasTwoLogMeasure κ C_κ)
    (hbig : C_κ * (L : ℝ) ^ (κ + 1) < 3 * (W.x_min : ℝ)) :
    let m := onesTotal L (fun k => (iterShortcut k W.x_min % 2 == 1))
    2 ^ L < 3 ^ m ∧ (W.x_min : ℝ) / (C_κ * (L : ℝ) ^ κ) < (iterShortcut L W.x_min : ℝ) - (W.x_min : ℝ) := by
  intro m
  have hm_pos : 1 ≤ m := onesTotal_pos_of_first hL1 (by
    simp [iterShortcut, Nat.odd_iff.mp W.hx_odd])
  have hm_le : m ≤ L := by
    have hle_gen : ∀ k : ℕ, onesTotal k (fun j => (iterShortcut j W.x_min % 2 == 1)) ≤ k := fun k => by
      induction k with
      | zero => simp [onesTotal]
      | succ k ih =>
          rw [onesTotal_succ]
          split_ifs <;> omega
    exact hle_gen L
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hx_pos : (0 : ℝ) < (W.x_min : ℝ) := by exact_mod_cast (by have := W.hx_ge3; omega : 0 < W.x_min)
  have hCκ_pos : 0 < C_κ := hmeas.2.1
  have hlf := hmeas.2.2 L m hL1 hm_le
  have hgap := frontier_cycle_forward_log_cap W L
  have h2L_lt_3m : 2 ^ L < 3 ^ m := by
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
    · have hev : (2 ^ L) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
      have hodd : (3 ^ m) % 2 = 1 := three_pow_mod_two m
      omega
    · have h3_lt_2 : (3 : ℝ) ^ m < (2 : ℝ) ^ L := by exact_mod_cast hlt
      have hlin_pos : 0 < (L : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
        have hl := Real.log_lt_log (by positivity) h3_lt_2
        rw [Real.log_pow, Real.log_pow] at hl; linarith
      rw [abs_of_pos hlin_pos] at hlf
      have hmul : 1 ≤ ((L : ℝ) / (3 * (W.x_min : ℝ))) * (C_κ * (L : ℝ) ^ κ) :=
        hlf.trans (mul_le_mul_of_nonneg_right hgap (by positivity))
      have hrew : ((L : ℝ) / (3 * (W.x_min : ℝ))) * (C_κ * (L : ℝ) ^ κ) =
          (C_κ * (L : ℝ) ^ (κ + 1)) / (3 * (W.x_min : ℝ)) := by
        have hLp : (L : ℝ) * (L : ℝ) ^ κ = (L : ℝ) ^ (κ + 1) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (L : ℝ)]
          rw [← Real.rpow_add hL_pos]; ring_nf
        calc ((L : ℝ) / (3 * (W.x_min : ℝ))) * (C_κ * (L : ℝ) ^ κ)
            = C_κ * ((L : ℝ) * (L : ℝ) ^ κ) / (3 * (W.x_min : ℝ)) := by ring
          _ = (C_κ * (L : ℝ) ^ (κ + 1)) / (3 * (W.x_min : ℝ)) := by rw [hLp]
      rw [hrew, one_le_div (by positivity)] at hmul
      linarith
  have h3_gt : (2 : ℝ) ^ L < (3 : ℝ) ^ m := by exact_mod_cast h2L_lt_3m
  have hlog_pos : 0 < (m : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 := by
    have hl := Real.log_lt_log (by positivity) h3_gt
    rw [Real.log_pow, Real.log_pow] at hl; linarith
  rw [abs_of_neg (by linarith : (L : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 < 0)] at hlf
  have hneg_eq : -((L : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) =
      (m : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 := by ring
  rw [hneg_eq] at hlf
  have hden_pos : 0 < C_κ * (L : ℝ) ^ κ := by positivity
  have hlog_lb : 1 / (C_κ * (L : ℝ) ^ κ) ≤ (m : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 :=
    (div_le_iff₀ hden_pos).mpr (by linarith)
  have hexp_ge : 1 + ((m : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2) ≤ (3 : ℝ) ^ m / (2 : ℝ) ^ L := by
    have he := Real.add_one_le_exp ((m : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2)
    have hid : Real.exp ((m : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2) = (3 : ℝ) ^ m / (2 : ℝ) ^ L := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
        Real.exp_log (by norm_num)]
    linarith
  have hsyr_strict : (3 : ℝ) ^ m * (W.x_min : ℝ) < (2 : ℝ) ^ L * (iterShortcut L W.x_min : ℝ) := by
    exact_mod_cast (iterShortcut_three_pow_mul_le_two_pow_mul L W.x_min).2 hm_pos
  have hdiff_gt : (W.x_min : ℝ) * (((3 : ℝ) ^ m - (2 : ℝ) ^ L) / (2 : ℝ) ^ L) <
      (iterShortcut L W.x_min : ℝ) - (W.x_min : ℝ) := by
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    rw [mul_div_assoc', div_lt_iff₀ h2L_pos]
    linarith
  have hrat_lb : 1 / (C_κ * (L : ℝ) ^ κ) ≤ ((3 : ℝ) ^ m - (2 : ℝ) ^ L) / (2 : ℝ) ^ L := by
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    rw [sub_div, div_self h2L_pos.ne']; linarith
  have hfinal_le : (W.x_min : ℝ) / (C_κ * (L : ℝ) ^ κ) ≤
      (W.x_min : ℝ) * (((3 : ℝ) ^ m - (2 : ℝ) ^ L) / (2 : ℝ) ^ L) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hrat_lb hx_pos.le
  exact ⟨h2L_lt_3m, hfinal_le.trans_lt hdiff_gt⟩

/-- **Principal Declaration `#542` (`Track 86A`: Universal `FrontierCycleWitness` Median Floor & Two-Sided Ballot Asymmetry):**
Bundles unconditionally (`0` extra hypotheses for `(1)`–`(3a)`):
1. Half-cycle altitude floor `c_σ * S^(1/σ)` (`∀ σ > H₂(log₃ 2)`) and explicit `c_19 * S^(20/19)`.
2. Global backward ballot cone `3 ^ m_back < 2 ^ L` for every `1 ≤ L ≤ W.S`.
3. Forward ballot cone `2 ^ L < 3 ^ m_fwd` and repulsion `W.x_min / (C * L^κ) < u(L) - W.x_min`
   up to `C₉ * L^10 < 3 * W.x_min` unconditionally (`κ = 9`), and `C_ε * L^(2 + ε) < 3 * W.x_min`
   under `OpenAILogTwoDivLogThreeExponentTwo`. -/
theorem universal_frontier_cycle_median_floor_and_two_sided_ballot_repulsion :
    (∀ {σ : ℝ}, binaryEntropy (Real.log 2 / Real.log 3) < σ →
      ∃ c_σ : ℝ, 0 < c_σ ∧ ∀ W : FrontierCycleWitness,
        (W.S : ℝ) / 2 ≤ (((Finset.range W.S).filter (fun t =>
          c_σ * (W.S : ℝ) ^ (1 / σ) < (iterShortcut t W.x_min : ℝ))).card : ℝ)) ∧
    (∃ c_19 : ℝ, 0 < c_19 ∧ ∀ W : FrontierCycleWitness,
      (W.S : ℝ) / 2 ≤ (((Finset.range W.S).filter (fun t =>
        c_19 * (W.S : ℝ) ^ (20 / 19 : ℝ) < (iterShortcut t W.x_min : ℝ))).card : ℝ)) ∧
    (∀ (W : FrontierCycleWitness) {L : ℕ}, 1 ≤ L → L ≤ W.S →
      3 ^ onesTotal L (fun k => (iterShortcut (W.S - L + k) W.x_min % 2 == 1)) < 2 ^ L) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧ ∀ (W : FrontierCycleWitness) {L : ℕ}, 1 ≤ L →
      C₉ * (L : ℝ) ^ (10 : ℕ) < 3 * (W.x_min : ℝ) →
      let m_fwd := onesTotal L (fun k => (iterShortcut k W.x_min % 2 == 1))
      2 ^ L < 3 ^ m_fwd ∧ (W.x_min : ℝ) / (C₉ * (L : ℝ) ^ (9 : ℕ)) < (iterShortcut L W.x_min : ℝ) - (W.x_min : ℝ)) ∧
    (OpenAILogTwoDivLogThreeExponentTwo → ∀ ε : ℝ, 0 < ε →
      ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ (W : FrontierCycleWitness) {L : ℕ}, 1 ≤ L →
        C_ε * (L : ℝ) ^ (2 + ε) < 3 * (W.x_min : ℝ) →
        let m_fwd := onesTotal L (fun k => (iterShortcut k W.x_min % 2 == 1))
        2 ^ L < 3 ^ m_fwd ∧ (W.x_min : ℝ) / (C_ε * (L : ℝ) ^ (1 + ε)) < (iterShortcut L W.x_min : ℝ) - (W.x_min : ℝ)) := by
  refine ⟨fun {_σ} hσ => frontier_cycle_half_elements_super_power_floor hσ, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c_19, hc_pos, hbd⟩ :=
      frontier_cycle_half_elements_super_power_floor binaryEntropy_log3_two_lt_nineteen_twentieths
    refine ⟨c_19, hc_pos, fun W => ?_⟩
    simpa [show (1 : ℝ) / (19 / 20 : ℝ) = 20 / 19 by norm_num] using hbd W
  · intro W L hL1 hLS
    exact frontier_cycle_backward_ballot_strict W hL1 hLS
  · obtain ⟨C₉, hmeas9⟩ := linear_form_two_log_kappa9_unconditional
    refine ⟨C₉, hmeas9.2.1, fun W {L} hL1 hbig => ?_⟩
    have hbig' : C₉ * (L : ℝ) ^ ((9 : ℝ) + 1) < 3 * (W.x_min : ℝ) := by
      rw [show (9 : ℝ) + 1 = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hbig
    have hf := frontier_cycle_forward_ballot_of_measure W hL1 hmeas9 hbig'
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hf
    exact hf
  · intro h_ai ε hε
    have hmu := openai_period_exponent_two_iff_two_three_log_exponent_two.mp h_ai
    obtain ⟨C_ε, _, hmeas_ε⟩ :=
      ConstantBandSliceExtinctionCore.irrationality_exponent_two_implies_hasTwoLogMeasure_one_add_eps hmu ε hε
    refine ⟨C_ε, hmeas_ε.2.1, fun W {L} hL1 hbig => ?_⟩
    have hbig' : C_ε * (L : ℝ) ^ ((1 + ε) + 1) < 3 * (W.x_min : ℝ) := by
      simpa [show (1 + ε) + 1 = 2 + ε by ring] using hbig
    exact frontier_cycle_forward_ballot_of_measure W hL1 hmeas_ε hbig'

end CollatzAnalytic.UniversalCycleMedianFloorAndTwoSidedBallotCore

-- APAF Bioinformatics | UniversalCycleMedianFloorAndTwoSidedBallotCore.lean | Approved | 2026-12-17
