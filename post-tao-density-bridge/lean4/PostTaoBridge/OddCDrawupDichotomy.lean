/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PostTaoBridge.OddCMartingaleTruncBase

/-!
# Running-Maximum Drawup / Drawdown Dichotomy (`PT #322` Part 1b)

Builds directly on `OddCDrawupChernoffBase` to establish the sharp `p = 3` vs all odd `p ≥ 5`
running-maximum drawup / drawdown dichotomy on `dyadicOddShell M`:

- `ratioWalk`, `maxDrawupRatio`, `maxDrawdownRatio`, `muPlusP`, `thetaPlusP`, `bStarP`, `gStarP`.
- `drawup_drawdown_rational_certificates`: `66706983 / 71663616 < (99 / 100)^4`,
  `3125 / 3456 < (97 / 100)^3`, `(7 / 6)^6 * (13 / 14)^13 < (199 / 200)^6`.
- `oddShell_p3_drawup_exp_tail_and_log_mean`: `O(log K)` drawup (`≤ log2 K + 5`) and linear
  `Ω(K)` drawdown (`≥ (128 / 81)^(K / 4)` with failure probability `≤ (7 / 6) * (99 / 100)^K`).
- `oddShell_p_ge5_drawup_linear_and_drawdown_exp_tail`: linear `Ω(K)` drawup (zero carry loss
  under `p^K ≤ 2^{M - 1}`, failure probability `≤ 2 * (gStarP p)^K`) and logarithmic drawdown tail.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCDrawupDichotomy

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCWienerHopfMultiLadderBase
open PostTaoBridge.OddCWienerHopfMultiLadderConc
open PostTaoBridge.OddCDrawupChernoffBase
open PostTaoBridge.OddCMartingaleTruncBase

/-! ## 1. Running-Maximum Definitions & Rational Certificates -/

/-- Multiplicative ratio walk `Z_t(x) = p^t / 2^{S_t(x)}`. -/
noncomputable def ratioWalk (p c x t : ℕ) : ℝ :=
  (p : ℝ) ^ t / (2 : ℝ) ^ syrValSumP p c x t

/-- Running-maximum drawup ratio `max_{0 ≤ s ≤ t ≤ K} Z_t(x) / Z_s(x)`. -/
noncomputable def maxDrawupRatio (p c x K : ℕ) : ℝ :=
  Finset.sup' (Finset.Icc 0 K) (by simp)
    (fun s => Finset.sup' (Finset.Icc 0 K) (by simp)
      (fun t => if s ≤ t then ratioWalk p c x t / ratioWalk p c x s else 1))

/-- Running-maximum drawdown ratio `max_{0 ≤ s ≤ t ≤ K} Z_s(x) / Z_t(x)`. -/
noncomputable def maxDrawdownRatio (p c x K : ℕ) : ℝ :=
  Finset.sup' (Finset.Icc 0 K) (by simp)
    (fun s => Finset.sup' (Finset.Icc 0 K) (by simp)
      (fun t => if s ≤ t then ratioWalk p c x s / ratioWalk p c x t else 1))

/-- Exact drift exponent `μ_+(p) = (log_2 p - 2) / 2 > 0` for all odd `p ≥ 5`. -/
noncomputable def muPlusP (p : ℕ) : ℝ := (Real.logb 2 (p : ℝ) - 2) / 2

/-- Upper-tail Chernoff exponent `θ_+(p) = (log_2 p + 2) / 2` for all odd `p ≥ 5`. -/
noncomputable def thetaPlusP (p : ℕ) : ℝ := (Real.logb 2 (p : ℝ) + 2) / 2

/-- Optimal upper-tail Chernoff parameter `b_*(p) = 2 * (θ_+(p) - 1) / θ_+(p)`. -/
noncomputable def bStarP (p : ℕ) : ℝ := 2 * (thetaPlusP p - 1) / thetaPlusP p

/-- Optimal upper-tail contraction factor `g_*(p) = (b_*(p) / (2 - b_*(p))) * b_*(p)^(-θ_+(p))`. -/
noncomputable def gStarP (p : ℕ) : ℝ :=
  (bStarP p / (2 - bStarP p)) * (bStarP p) ^ (-(thetaPlusP p))

lemma ratioWalk_div_eq {p c x s h : ℕ} (hp : 1 ≤ p) :
    ratioWalk p c x (s + h) / ratioWalk p c x s =
      (p : ℝ) ^ h / (2 : ℝ) ^ syrValSumP p c ((syrOddStepP p c)^[s] x) h := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  unfold ratioWalk
  rw [syrValSumP_add_steps, pow_add, pow_add]
  field_simp [hp_pos.ne', (by positivity : (2 : ℝ) ^ syrValSumP p c x s ≠ 0),
    (by positivity : (2 : ℝ) ^ syrValSumP p c ((syrOddStepP p c)^[s] x) h ≠ 0)]

lemma maxDrawupRatio_ge_one (p c x K : ℕ) (hp : 1 ≤ p) :
    1 ≤ maxDrawupRatio p c x K := by
  have _ := hp
  have hpos : ratioWalk p c x 0 ≠ 0 := by unfold ratioWalk; simp [syrValSumP]
  calc (1 : ℝ) = if 0 ≤ 0 then ratioWalk p c x 0 / ratioWalk p c x 0 else 1 := by
          simp [div_self hpos]
    _ ≤ Finset.sup' (Finset.Icc 0 K) (by simp)
          (fun t => if 0 ≤ t then ratioWalk p c x t / ratioWalk p c x 0 else 1) :=
          Finset.le_sup' (f := fun t => if 0 ≤ t then ratioWalk p c x t / ratioWalk p c x 0 else 1) (by simp)
    _ ≤ maxDrawupRatio p c x K :=
          Finset.le_sup' (f := fun s => Finset.sup' (Finset.Icc 0 K) (by simp)
            (fun t => if s ≤ t then ratioWalk p c x t / ratioWalk p c x s else 1)) (by simp)

lemma maxDrawupRatio_le_iff {p c x K : ℕ} {B : ℝ} (hB : 1 ≤ B) :
    maxDrawupRatio p c x K ≤ B ↔
      ∀ s ≤ K, ∀ t, s ≤ t → t ≤ K → ratioWalk p c x t / ratioWalk p c x s ≤ B := by
  unfold maxDrawupRatio
  simp only [Finset.sup'_le_iff, Finset.mem_Icc, zero_le, true_and]
  constructor
  · intro h s hs t hst ht
    have := h s hs t ht; simpa only [hst, ↓reduceIte] using this
  · intro h s hs t ht
    split_ifs with hst
    · exact h s hs t hst ht
    · exact hB

lemma maxDrawupRatio_lt_iff {p c x K : ℕ} {B : ℝ} (hB : 1 < B) :
    maxDrawupRatio p c x K < B ↔
      ∀ s ≤ K, ∀ t, s ≤ t → t ≤ K → ratioWalk p c x t / ratioWalk p c x s < B := by
  unfold maxDrawupRatio
  simp only [Finset.sup'_lt_iff, Finset.mem_Icc, zero_le, true_and]
  constructor
  · intro h s hs t hst ht
    have := h s hs t ht; simpa only [hst, ↓reduceIte] using this
  · intro h s hs t ht
    split_ifs with hst
    · exact h s hs t hst ht
    · exact hB

lemma maxDrawdownRatio_lt_iff {p c x K : ℕ} {B : ℝ} (hB : 1 < B) :
    maxDrawdownRatio p c x K < B ↔
      ∀ s ≤ K, ∀ t, s ≤ t → t ≤ K → ratioWalk p c x s / ratioWalk p c x t < B := by
  unfold maxDrawdownRatio
  simp only [Finset.sup'_lt_iff, Finset.mem_Icc, zero_le, true_and]
  constructor
  · intro h s hs t hst ht
    have := h s hs t ht; simpa only [hst, ↓reduceIte] using this
  · intro h s hs t ht
    split_ifs with hst
    · exact h s hs t hst ht
    · exact hB

lemma maxDrawupRatio_le_three_halves_pow {c x K : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) :
    maxDrawupRatio 3 c x K ≤ ((3 : ℝ) / 2) ^ K := by
  refine (maxDrawupRatio_le_iff (one_le_pow₀ (by norm_num))).mpr fun s _ t hst htK => ?_
  have hiter_odd : ∀ (n y : ℕ), y % 2 = 1 → ((syrOddStepP 3 c)^[n] y) % 2 = 1 := fun n => by
    induction n with
    | zero => intro y hy; simpa
    | succ n ih =>
        intro y hy; rw [Function.iterate_succ_apply]
        exact ih _ (syrOddStepP_spec (p := 3) (by decide) hc hy).2.2
  rw [show t = s + (t - s) by omega, ratioWalk_div_eq (by decide)]
  calc (3 : ℝ) ^ (t - s) / (2 : ℝ) ^ syrValSumP 3 c ((syrOddStepP 3 c)^[s] x) (t - s)
      ≤ (3 : ℝ) ^ (t - s) / (2 : ℝ) ^ (t - s) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (valsum_ge_step_count (by decide) hc (hiter_odd s x hx) (t - s)))
    _ = ((3 : ℝ) / 2) ^ (t - s) := by rw [div_pow]
    _ ≤ ((3 : ℝ) / 2) ^ K := pow_le_pow_right₀ (by norm_num) (by omega)

/-- Exact rational certificates for `p = 3` drawdown (`a = 6/7, θ = 7/4` and `a = 4/5, θ = 5/3`)
and `p = 5` drawup (`b = 14/13, θ = 13/6`). -/
theorem drawup_drawdown_rational_certificates :
    ((66706983 : ℝ) / 71663616 < (99 / 100 : ℝ) ^ 4) ∧
    ((3125 : ℝ) / 3456 < (97 / 100 : ℝ) ^ 3) ∧
    (((7 : ℝ) / 6) ^ 6 * ((13 : ℝ) / 14) ^ 13 < (199 / 200 : ℝ) ^ 6) ∧
    ((3 : ℕ) ^ 4 < 2 ^ 7 ∧ (3 : ℕ) ^ 3 < 2 ^ 5 ∧ (5 : ℕ) ^ 6 > 2 ^ 13) := by
  norm_num

/-- Sharp elementary bound `K * (27 / 32)^K < 2` for all `K ≥ 12`. -/
lemma mul_pow_27_32_lt_two {K : ℕ} (hK : 12 ≤ K) :
    (K : ℝ) * (27 / 32 : ℝ) ^ K < 2 := by
  have hdec : ∀ n : ℕ, 12 ≤ n →
      ((n + 1 : ℕ) : ℝ) * (27 / 32 : ℝ) ^ (n + 1) ≤ (n : ℝ) * (27 / 32 : ℝ) ^ n := fun n hn => by
    have hnr : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [pow_succ]; push_cast
    have h1 : ((n : ℝ) + 1) * (27 / 32 : ℝ) ≤ (n : ℝ) := by linarith
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 32) n]
  have hle : (K : ℝ) * (27 / 32 : ℝ) ^ K ≤ (12 : ℝ) * (27 / 32 : ℝ) ^ 12 := by
    induction K with
    | zero => omega
    | succ n ih =>
        by_cases h12 : n < 12
        · have : n + 1 = 12 := by omega
          rw [this]; norm_num
        · exact le_trans (hdec n (by omega)) (ih (by omega))
  exact lt_of_le_of_lt hle (by norm_num)

/-! ## 2. `p = 3` Drawup Exponential Tail, `O(log K)` Mean, & Linear Drawdown -/

/-- Unconditional `p = 3` running-maximum drawup exponential tail, `O(log K)` mean (`≤ log2 K + 5`),
and linear drawdown lower bound (`≥ (128 / 81)^(K / 4)`) on `dyadicOddShell M`. -/
theorem oddShell_p3_drawup_exp_tail_and_log_mean {c M K u : ℕ}
    (hc : c % 2 = 1) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    ((((dyadicOddShell M).filter (fun x => (2 : ℝ) ^ u ≤ maxDrawupRatio 3 c x K)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤
      (K : ℝ) * (2 : ℝ) ^ (-(u : ℤ)) + (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (M - 1)) ∧
    (3 * K ≤ M - 1 →
      (((dyadicOddShell M).filter (fun x => (2 : ℝ) ^ u ≤ maxDrawupRatio 3 c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ ((K : ℝ) + 1) * (27 / 32 : ℝ) ^ u ∧
      (∑ x ∈ dyadicOddShell M, Real.logb 2 (maxDrawupRatio 3 c x K)) /
        ((dyadicOddShell M).card : ℝ) ≤ Real.logb 2 (K : ℝ) + 5) ∧
    (7 * K ≤ 4 * (M - 1) →
      (((dyadicOddShell M).filter
        (fun x => maxDrawdownRatio 3 c x K < ((128 : ℝ) / 81) ^ ((K : ℝ) / 4))).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ (7 / 6 : ℝ) * (99 / 100 : ℝ) ^ K) := by
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  have hraw : ∀ v : ℕ,
      (((dyadicOddShell M).filter (fun x => (2 : ℝ) ^ v ≤ maxDrawupRatio 3 c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤
        (K : ℝ) * (2 : ℝ) ^ (-(v : ℤ)) + (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (M - 1) := fun v => by
    have hsub : (dyadicOddShell M).filter (fun x => (2 : ℝ) ^ v ≤ maxDrawupRatio 3 c x K) ⊆
        ((Finset.range K).biUnion (fun s => (dyadicOddShell M).filter (fun x =>
          (∃ h ≤ K - s, (2 : ℝ) ^ v * (2 : ℝ) ^ syrValSumP 3 c ((syrOddStepP 3 c)^[s] x) h ≤
            (3 : ℝ) ^ h) ∧ syrValSumP 3 c x K ≤ M - 1))) ∪
        (dyadicOddShell M).filter (fun x => M - 1 < syrValSumP 3 c x K) := by
      intro x hx
      obtain ⟨hxS, hge⟩ := Finset.mem_filter.mp hx
      by_cases hSK : syrValSumP 3 c x K ≤ M - 1
      · by_cases hv0 : v = 0
        · subst hv0
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hK,
            Finset.mem_filter.mpr ⟨hxS, ⟨0, by omega, by simp [syrValSumP]⟩, hSK⟩⟩)
        · have hnot : ¬ maxDrawupRatio 3 c x K < (2 : ℝ) ^ v := not_lt.mpr hge
          have h2gt : (1 : ℝ) < (2 : ℝ) ^ v := by
            simpa using pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega : 0 < v)
          rw [maxDrawupRatio_lt_iff h2gt] at hnot; push Not at hnot
          obtain ⟨s, hsK, t, hst, htK, hrt⟩ := hnot
          have hlt_K : s < K := by
            by_contra heq
            have hst_eq : s = t := by omega
            rw [hst_eq, div_self (by unfold ratioWalk; positivity)] at hrt
            linarith
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr hlt_K,
            Finset.mem_filter.mpr ⟨hxS, ⟨t - s, by omega, ?_⟩, hSK⟩⟩)
          rw [show t = s + (t - s) by omega, ratioWalk_div_eq (by decide)] at hrt
          exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ _)).mp hrt
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxS, by omega⟩)
    have hsh_bd : ∀ s ∈ Finset.range K,
        (((dyadicOddShell M).filter (fun x =>
          (∃ h ≤ K - s, (2 : ℝ) ^ v * (2 : ℝ) ^ syrValSumP 3 c ((syrOddStepP 3 c)^[s] x) h ≤
            (3 : ℝ) ^ h) ∧ syrValSumP 3 c x K ≤ M - 1)).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤ (2 : ℝ) ^ (-(v : ℤ)) := fun s hs => by
      have hsK : s < K := Finset.mem_range.mp hs
      rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
      have hsh := cyl_shifted_event_le_sup (p := 3) (c := c) (s := s) (H := K - s)
        (R := M - 1) (x0 := 2 ^ M + 1) (a := 1) (B := (2 : ℝ) ^ (-(v : ℤ)))
        (P := fun y H => ∃ h ≤ H, (2 : ℝ) ^ v * (2 : ℝ) ^ syrValSumP 3 c y h ≤ (3 : ℝ) ^ h)
        (by decide) hc (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide)
        (by positivity)
        (fun x' a' R' hx' ha' => by
          have hm := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ R')).mp
            (p3_upward_martingale_trunc_bound (c := c) (H := K - s) (R := R')
              (x0 := x') (a := a') (β := (2 : ℝ) ^ v) (α := 1)
              hc hx' ha' (by positivity) one_pos le_rfl)
          have hpow_eq : ((2 : ℝ) ^ v) ^ (-(1 : ℝ)) = (2 : ℝ) ^ (-(v : ℤ)) := by
            rw [Real.rpow_neg_one, zpow_neg, zpow_natCast]
          rw [hpow_eq] at hm
          convert hm)
      rw [show s + (K - s) = K by omega] at hsh
      rw [div_le_iff₀ (by positivity)]
      convert (by simpa only [one_mul] using hsh : _ ≤ (2 : ℝ) ^ (-(v : ℤ)) * (2 : ℝ) ^ (M - 1))
    have hch_bd : (((dyadicOddShell M).filter (fun x => M - 1 < syrValSumP 3 c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (M - 1) := by
      rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
      simpa only [one_mul] using cyl_valsum_gt_R_chernoff (p := 3) (c := c) (K := K) (R := M - 1)
        (x0 := 2 ^ M + 1) (a := 1) (by decide) (by decide) hc
        (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide)
    have hcard_le : (((dyadicOddShell M).filter
        (fun x => (2 : ℝ) ^ v ≤ maxDrawupRatio 3 c x K)).card : ℝ) ≤
        (∑ s ∈ Finset.range K, (((dyadicOddShell M).filter (fun x =>
          (∃ h ≤ K - s, (2 : ℝ) ^ v * (2 : ℝ) ^ syrValSumP 3 c ((syrOddStepP 3 c)^[s] x) h ≤
            (3 : ℝ) ^ h) ∧ syrValSumP 3 c x K ≤ M - 1)).card : ℝ)) +
        (((dyadicOddShell M).filter (fun x => M - 1 < syrValSumP 3 c x K)).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right Finset.card_biUnion_le _))
    have hdiv := div_le_div_of_nonneg_right hcard_le hS_pos.le
    rw [add_div, Finset.sum_div] at hdiv
    have hsum_le := Finset.sum_le_sum hsh_bd
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    linarith
  refine ⟨hraw u, fun h3K => ?_, fun h7K => ?_⟩
  · have hsimp : ∀ v : ℕ,
        (((dyadicOddShell M).filter (fun x => (2 : ℝ) ^ v ≤ maxDrawupRatio 3 c x K)).card : ℝ) /
          ((dyadicOddShell M).card : ℝ) ≤ ((K : ℝ) + 1) * (27 / 32 : ℝ) ^ v := fun v => by
      by_cases hvK : v ≤ K
      · have h1 := hraw v
        have h2v : (2 : ℝ) ^ (-(v : ℤ)) ≤ (27 / 32 : ℝ) ^ v := by
          rw [zpow_neg, zpow_natCast, ← inv_pow]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) v
        have hch : (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (M - 1) ≤ (27 / 32 : ℝ) ^ v := by
          have h34 : (3 / 4 : ℝ) ^ (M - 1) ≤ (3 / 4 : ℝ) ^ (3 * K) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) h3K
          have h27 : (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (3 * K) = (27 / 32 : ℝ) ^ K := by
            rw [pow_mul, ← mul_pow]; norm_num
          exact le_trans (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ K by positivity])
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hvK)
        nlinarith [show (0 : ℝ) ≤ (K : ℝ) by positivity]
      · have hemp : (dyadicOddShell M).filter
            (fun x => (2 : ℝ) ^ v ≤ maxDrawupRatio 3 c x K) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
          intro hxS
          calc maxDrawupRatio 3 c x K
              ≤ ((3 : ℝ) / 2) ^ K := maxDrawupRatio_le_three_halves_pow hc (Finset.mem_filter.mp hxS).2
            _ < (2 : ℝ) ^ K := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
            _ ≤ (2 : ℝ) ^ v := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [hemp]; simp; positivity
    refine ⟨hsimp u, ?_⟩
    by_cases hK11 : K ≤ 11
    · have hdet : ∀ x ∈ dyadicOddShell M,
          Real.logb 2 (maxDrawupRatio 3 c x K) ≤ Real.logb 2 (K : ℝ) + 5 := fun x hx => by
        have hle1 := maxDrawupRatio_le_three_halves_pow hc (Finset.mem_filter.mp hx).2 (K := K)
        have h32K : (3 : ℝ) ^ K ≤ 32 * (K : ℝ) * (2 : ℝ) ^ K := by
          exact_mod_cast (by interval_cases K <;> norm_num : 3 ^ K ≤ 32 * K * 2 ^ K)
        have hbound : maxDrawupRatio 3 c x K ≤ (2 : ℝ) ^ (5 : ℕ) * (K : ℝ) := by
          have : ((3 : ℝ) / 2) ^ K ≤ 32 * (K : ℝ) := by
            rw [div_pow, div_le_iff₀ (by positivity)]; exact h32K
          linarith
        have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (lt_of_lt_of_le zero_lt_one (maxDrawupRatio_ge_one 3 c x K (by decide))) hbound
        rw [Real.logb_mul (by positivity) (by positivity),
          Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
        norm_num at hlog; linarith
      calc (∑ x ∈ dyadicOddShell M, Real.logb 2 (maxDrawupRatio 3 c x K)) /
              ((dyadicOddShell M).card : ℝ)
          ≤ (∑ _x ∈ dyadicOddShell M, (Real.logb 2 (K : ℝ) + 5)) /
              ((dyadicOddShell M).card : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum hdet) hS_pos.le
        _ = Real.logb 2 (K : ℝ) + 5 := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hS_pos.ne']
    · have hK12 : 12 ≤ K := by omega
      let fl : ℕ → ℕ := fun x => Nat.floor (Real.logb 2 (maxDrawupRatio 3 c x K))
      have hfl_le : ∀ x ∈ dyadicOddShell M, fl x ≤ K := fun x hx => by
        have hlt : maxDrawupRatio 3 c x K < (2 : ℝ) ^ K :=
          lt_of_le_of_lt (maxDrawupRatio_le_three_halves_pow hc (Finset.mem_filter.mp hx).2)
            (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))
        have hlog_lt : Real.logb 2 (maxDrawupRatio 3 c x K) < (K : ℝ) := by
          have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
            (lt_of_lt_of_le zero_lt_one (maxDrawupRatio_ge_one 3 c x K (by decide))) hlt
          rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
        exact Nat.floor_le_of_le hlog_lt.le
      have hmean_fl : (∑ x ∈ dyadicOddShell M, (fl x : ℝ)) / ((dyadicOddShell M).card : ℝ) =
          ∑ v ∈ Finset.range K,
            (((dyadicOddShell M).filter (fun x => v < fl x)).card : ℝ) /
              ((dyadicOddShell M).card : ℝ) := by
        simpa using shell_moment_eq_sum_tail (dyadicOddShell M) fl K 1 le_rfl hfl_le
      have hfl_tail : ∀ v : ℕ, v < K →
          (((dyadicOddShell M).filter (fun x => v < fl x)).card : ℝ) /
            ((dyadicOddShell M).card : ℝ) ≤
            (K : ℝ) * (2 : ℝ) ^ (-((v + 1 : ℕ) : ℤ)) + (27 / 32 : ℝ) ^ K := fun v _ => by
        have hsub : (dyadicOddShell M).filter (fun x => v < fl x) ⊆
            (dyadicOddShell M).filter (fun x => (2 : ℝ) ^ (v + 1) ≤ maxDrawupRatio 3 c x K) := by
          intro x hx
          obtain ⟨hxS, hlt⟩ := Finset.mem_filter.mp hx
          have hlog_ge : ((v + 1 : ℕ) : ℝ) ≤ Real.logb 2 (maxDrawupRatio 3 c x K) :=
            le_trans (by exact_mod_cast (show v + 1 ≤ fl x by omega))
              (Nat.floor_le (Real.logb_nonneg (by norm_num) (maxDrawupRatio_ge_one 3 c x K (by decide))))
          have hpow : (2 : ℝ) ^ (v + 1) ≤ maxDrawupRatio 3 c x K := by
            have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_ge
            rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num)
              (lt_of_lt_of_le zero_lt_one (maxDrawupRatio_ge_one 3 c x K (by decide)))] at this
          exact Finset.mem_filter.mpr ⟨hxS, hpow⟩
        have hcard_s : (((dyadicOddShell M).filter (fun x => v < fl x)).card : ℝ) ≤
            (((dyadicOddShell M).filter (fun x => (2 : ℝ) ^ (v + 1) ≤ maxDrawupRatio 3 c x K)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        have h1 := le_trans (div_le_div_of_nonneg_right hcard_s hS_pos.le) (hraw (v + 1))
        have hch : (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (M - 1) ≤ (27 / 32 : ℝ) ^ K := by
          have h34 : (3 / 4 : ℝ) ^ (M - 1) ≤ (3 / 4 : ℝ) ^ (3 * K) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) h3K
          have h27 : (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (3 * K) = (27 / 32 : ℝ) ^ K := by
            rw [pow_mul, ← mul_pow]; norm_num
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ K by positivity]
        linarith
      set u0 := Nat.log 2 K
      have hu0_lt_K : u0 < K := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_log_le_self 2 (by omega))
      have hu0_le_log : (u0 : ℝ) ≤ Real.logb 2 (K : ℝ) := by
        have h1 : (2 : ℝ) ^ u0 ≤ (K : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
      have hK_lt_2u0 : (K : ℝ) < (2 : ℝ) ^ (u0 + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
      have hsplit_r : ∑ v ∈ Finset.range K,
            (((dyadicOddShell M).filter (fun x => v < fl x)).card : ℝ) /
              ((dyadicOddShell M).card : ℝ) =
          (∑ v ∈ Finset.range (u0 + 1),
            (((dyadicOddShell M).filter (fun x => v < fl x)).card : ℝ) /
              ((dyadicOddShell M).card : ℝ)) +
          ∑ v ∈ Finset.Ico (u0 + 1) K,
            (((dyadicOddShell M).filter (fun x => v < fl x)).card : ℝ) /
              ((dyadicOddShell M).card : ℝ) :=
        (Finset.sum_range_add_sum_Ico _ (by omega : u0 + 1 ≤ K)).symm
      have hhead : ∑ v ∈ Finset.range (u0 + 1),
            (((dyadicOddShell M).filter (fun x => v < fl x)).card : ℝ) /
              ((dyadicOddShell M).card : ℝ) ≤ (u0 + 1 : ℝ) := by
        calc _ ≤ ∑ _v ∈ Finset.range (u0 + 1), (1 : ℝ) := Finset.sum_le_sum fun _ _ =>
                (div_le_one hS_pos).mpr (by exact_mod_cast Finset.card_filter_le _ _)
          _ = (u0 + 1 : ℝ) := by simp
      have htail : ∑ v ∈ Finset.Ico (u0 + 1) K,
            (((dyadicOddShell M).filter (fun x => v < fl x)).card : ℝ) /
              ((dyadicOddShell M).card : ℝ) ≤
          (K : ℝ) * (2 : ℝ) ^ (-(u0 + 1 : ℤ)) + (K : ℝ) * (27 / 32 : ℝ) ^ K := by
        calc _ ≤ ∑ v ∈ Finset.Ico (u0 + 1) K,
                ((K : ℝ) * (2 : ℝ) ^ (-((v + 1 : ℕ) : ℤ)) + (27 / 32 : ℝ) ^ K) :=
              Finset.sum_le_sum fun v hv => hfl_tail v (Finset.mem_Ico.mp hv).2
          _ = (K : ℝ) * (∑ v ∈ Finset.Ico (u0 + 1) K, (2 : ℝ) ^ (-((v + 1 : ℕ) : ℤ))) +
                ((Finset.Ico (u0 + 1) K).card : ℝ) * (27 / 32 : ℝ) ^ K := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K : ℝ) * (2 : ℝ) ^ (-(u0 + 1 : ℤ)) + (K : ℝ) * (27 / 32 : ℝ) ^ K := by
              have hre : ∑ v ∈ Finset.Ico (u0 + 1) K, (2 : ℝ) ^ (-((v + 1 : ℕ) : ℤ)) =
                  (2 : ℝ) ^ (-(u0 + 1 : ℤ)) *
                    ∑ j ∈ Finset.Icc 1 (K - (u0 + 1)), ((1 : ℝ) / 2) ^ j := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun v _ => v - u0)
                  (fun v hv => by simp only [Finset.mem_Ico, Finset.mem_Icc] at hv ⊢; omega)
                  (fun v1 h1 v2 h2 _ => by simp only [Finset.mem_Ico] at h1 h2; omega)
                  (fun j hj => ⟨u0 + j, by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
                  (fun v hv => by
                    have hlo : u0 + 1 ≤ v := (Finset.mem_Ico.mp hv).1
                    rw [one_div_pow, one_div, show (2 : ℝ) ^ (v - u0) = (2 : ℝ) ^ ((v - u0 : ℕ) : ℤ) by simp,
                      ← zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                    congr 1; omega)
              have hg : ∑ j ∈ Finset.Icc 1 (K - (u0 + 1)), ((1 : ℝ) / 2) ^ j ≤ 1 := by
                have h := geom_half_ratio_sum_le (r := 1) (by norm_num) (by norm_num) (K - (u0 + 1))
                norm_num at h ⊢; exact h
              have hcard_le_K : ((Finset.Ico (u0 + 1) K).card : ℝ) ≤ (K : ℝ) := by
                exact_mod_cast (by rw [Nat.card_Ico]; omega : (Finset.Ico (u0 + 1) K).card ≤ K)
              rw [hre]
              have ht1 : (K : ℝ) * ((2 : ℝ) ^ (-(u0 + 1 : ℤ)) *
                    ∑ j ∈ Finset.Icc 1 (K - (u0 + 1)), ((1 : ℝ) / 2) ^ j) ≤
                  (K : ℝ) * (2 : ℝ) ^ (-(u0 + 1 : ℤ)) := by
                have hm := mul_le_mul_of_nonneg_left hg
                  (mul_nonneg (Nat.cast_nonneg K) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(u0 + 1 : ℤ))))
                linarith
              have ht2 : ((Finset.Ico (u0 + 1) K).card : ℝ) * (27 / 32 : ℝ) ^ K ≤
                  (K : ℝ) * (27 / 32 : ℝ) ^ K :=
                mul_le_mul_of_nonneg_right hcard_le_K (by positivity)
              linarith
      have hK_2u0 : (K : ℝ) * (2 : ℝ) ^ (-(u0 + 1 : ℤ)) < 1 := by
        rw [zpow_neg, show (u0 + 1 : ℤ) = ((u0 + 1 : ℕ) : ℤ) by omega, zpow_natCast,
          ← div_eq_mul_inv, div_lt_one (by positivity)]
        exact hK_lt_2u0
      have h27_lt2 := mul_pow_27_32_lt_two hK12
      calc (∑ x ∈ dyadicOddShell M, Real.logb 2 (maxDrawupRatio 3 c x K)) /
              ((dyadicOddShell M).card : ℝ)
          ≤ (∑ x ∈ dyadicOddShell M, ((fl x : ℝ) + 1)) / ((dyadicOddShell M).card : ℝ) :=
              div_le_div_of_nonneg_right
                (Finset.sum_le_sum fun x _ => (Nat.lt_floor_add_one _).le) hS_pos.le
        _ = (∑ x ∈ dyadicOddShell M, (fl x : ℝ)) / ((dyadicOddShell M).card : ℝ) + 1 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, add_div,
                div_self hS_pos.ne']
        _ ≤ Real.logb 2 (K : ℝ) + 5 := by linarith
  · set R0 := (7 * K) / 4
    have hR0_le : R0 ≤ M - 1 := by omega
    have hsub : (dyadicOddShell M).filter
          (fun x => maxDrawdownRatio 3 c x K < ((128 : ℝ) / 81) ^ ((K : ℝ) / 4)) ⊆
        (dyadicOddShell M).filter (fun x => syrValSumP 3 c x K ≤ R0) := by
      intro x hx
      obtain ⟨hxS, hlt⟩ := Finset.mem_filter.mp hx
      have hge_K : (2 : ℝ) ^ syrValSumP 3 c x K / (3 : ℝ) ^ K ≤ maxDrawdownRatio 3 c x K := by
        have h0K : ratioWalk 3 c x 0 / ratioWalk 3 c x K =
            (2 : ℝ) ^ syrValSumP 3 c x K / (3 : ℝ) ^ K := by
          unfold ratioWalk; simp [syrValSumP]
        rw [← h0K]
        unfold maxDrawdownRatio
        calc ratioWalk 3 c x 0 / ratioWalk 3 c x K
            = if 0 ≤ K then ratioWalk 3 c x 0 / ratioWalk 3 c x K else 1 := by simp
          _ ≤ Finset.sup' (Finset.Icc 0 K) (by simp)
                (fun t => if 0 ≤ t then ratioWalk 3 c x 0 / ratioWalk 3 c x t else 1) :=
                Finset.le_sup' (f := fun t => if 0 ≤ t then ratioWalk 3 c x 0 / ratioWalk 3 c x t else 1) (by simp)
          _ ≤ _ := Finset.le_sup' (f := fun s => Finset.sup' (Finset.Icc 0 K) (by simp)
                (fun t => if s ≤ t then ratioWalk 3 c x s / ratioWalk 3 c x t else 1)) (by simp)
      have hlt_K := lt_of_le_of_lt hge_K hlt
      have h2_lt : (2 : ℝ) ^ syrValSumP 3 c x K < (2 : ℝ) ^ ((7 * (K : ℝ)) / 4) := by
        have heq : ((128 : ℝ) / 81) ^ ((K : ℝ) / 4) * (3 : ℝ) ^ K = (2 : ℝ) ^ ((7 * (K : ℝ)) / 4) := by
          rw [show (128 : ℝ) / 81 = (2 : ℝ) ^ (7 : ℕ) / (3 : ℝ) ^ (4 : ℕ) by norm_num,
            Real.div_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (2 : ℝ) 7, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (3 : ℝ) 4, ← Real.rpow_mul (by norm_num),
            show ((4 : ℕ) : ℝ) * ((K : ℝ) / 4) = (K : ℝ) by push_cast; ring, Real.rpow_natCast]
          field_simp [(by positivity : (3 : ℝ) ^ K ≠ 0)]
          congr 1; push_cast; ring
        linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ K)).mp hlt_K]
      have hS_lt : (syrValSumP 3 c x K : ℝ) < 7 * (K : ℝ) / 4 := by
        have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h2_lt
        rwa [Real.logb_pow, Real.logb_rpow (by norm_num) (by norm_num),
          Real.logb_self_eq_one (by norm_num), mul_one] at h
      refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
      by_contra hgt; push Not at hgt
      have hR : 7 * (K : ℝ) < 4 * (syrValSumP 3 c x K : ℝ) := by exact_mod_cast (by omega : 7 * K < 4 * syrValSumP 3 c x K)
      linarith
    have hch := cyl_valsum_le_R0_chernoff (p := 3) (c := c) (K := K) (R := M - 1) (R0 := R0)
      (x0 := 2 ^ M + 1) (a := 1) (α := 6 / 7) (by decide) (by decide) hc
      (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) hR0_le
      (by norm_num) (by norm_num)
    have hshell : (((dyadicOddShell M).filter (fun x => syrValSumP 3 c x K ≤ R0)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ ((3 : ℝ) / 4) ^ K * ((7 : ℝ) / 6) ^ R0 := by
      rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
      have h1 : (((6 : ℝ) / 7) / (2 - 6 / 7)) ^ K * ((6 : ℝ) / 7) ^ (-(R0 : ℤ)) =
          ((3 : ℝ) / 4) ^ K * ((7 : ℝ) / 6) ^ R0 := by
        rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
      simpa only [one_mul, h1] using hch
    have hR0_real : (R0 : ℝ) ≤ 7 * (K : ℝ) / 4 := by
      have hR : 4 * (R0 : ℝ) ≤ 7 * (K : ℝ) := by exact_mod_cast Nat.mul_div_le (7 * K) 4
      linarith
    have hpow_le : ((3 : ℝ) / 4) ^ K * ((7 : ℝ) / 6) ^ R0 ≤ (99 / 100 : ℝ) ^ K := by
      have h1 : ((7 : ℝ) / 6) ^ R0 ≤ ((7 : ℝ) / 6) ^ (7 * (K : ℝ) / 4) := by
        rw [← Real.rpow_natCast ((7 : ℝ) / 6) R0]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hR0_real
      have h4 : (((3 : ℝ) / 4) ^ K * ((7 : ℝ) / 6) ^ (7 * (K : ℝ) / 4)) ^ 4 =
          ((66706983 : ℝ) / 71663616) ^ K := by
        rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (((7 : ℝ) / 6) ^ (7 * (K : ℝ) / 4)) 4,
          ← Real.rpow_mul (by norm_num), show 7 * (K : ℝ) / 4 * (4 : ℕ) = ((7 * K : ℕ) : ℝ) by
            push_cast; ring, Real.rpow_natCast,
          show ((3 : ℝ) / 4) ^ (K * 4) = (((3 : ℝ) / 4) ^ 4) ^ K by rw [← pow_mul, mul_comm],
          show ((7 : ℝ) / 6) ^ (7 * K) = (((7 : ℝ) / 6) ^ 7) ^ K by rw [← pow_mul],
          ← mul_pow]
        norm_num
      have h4_le : (((3 : ℝ) / 4) ^ K * ((7 : ℝ) / 6) ^ (7 * (K : ℝ) / 4)) ^ 4 ≤
          ((99 / 100 : ℝ) ^ K) ^ 4 := by
        rw [h4, show ((99 / 100 : ℝ) ^ K) ^ 4 = ((99 / 100 : ℝ) ^ 4) ^ K by
          rw [← pow_mul, mul_comm, pow_mul]]
        exact pow_le_pow_left₀ (by norm_num) drawup_drawdown_rational_certificates.1.le K
      have hroot : ((3 : ℝ) / 4) ^ K * ((7 : ℝ) / 6) ^ (7 * (K : ℝ) / 4) ≤ (99 / 100 : ℝ) ^ K := by
        by_contra hgt; push Not at hgt
        exact not_lt.mpr h4_le (pow_lt_pow_left₀ hgt (by positivity) (by decide : 4 ≠ 0))
      exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) hroot
    have hcard_s : (((dyadicOddShell M).filter
        (fun x => maxDrawdownRatio 3 c x K < ((128 : ℝ) / 81) ^ ((K : ℝ) / 4))).card : ℝ) ≤
        (((dyadicOddShell M).filter (fun x => syrValSumP 3 c x K ≤ R0)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hcard_le := le_trans (div_le_div_of_nonneg_right hcard_s hS_pos.le) hshell
    linarith [hpow_le, show (0 : ℝ) ≤ (99 / 100 : ℝ) ^ K by positivity]

/-! ## 3. All Odd `p ≥ 5` Linear Drawup & Logarithmic Drawdown -/

lemma muPlusP_pos_and_gStarP_lt_one {p : ℕ} (hp5 : 5 ≤ p) :
    0 < muPlusP p ∧ 2 < thetaPlusP p ∧ 1 < bStarP p ∧ bStarP p < 2 ∧
    0 < gStarP p ∧ gStarP p < 1 := by
  have hp_gt4 : (4 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 4 < p)
  have hlog_gt2 : 2 < Real.logb 2 (p : ℝ) := by
    have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4) hp_gt4
    rwa [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at this
  have hmu : 0 < muPlusP p := by unfold muPlusP; linarith
  have hth : 2 < thetaPlusP p := by unfold thetaPlusP; linarith
  have hb1 : 1 < bStarP p := by unfold bStarP; rw [one_lt_div (by linarith)]; linarith
  have hb2 : bStarP p < 2 := by unfold bStarP; rw [div_lt_iff₀ (by linarith)]; linarith
  have hg0 : 0 < gStarP p := by unfold gStarP; positivity
  have hg1 : gStarP p < 1 := by
    let f : ℝ → ℝ := fun θ => Real.log (θ - 1) - θ * Real.log (2 - 2 / θ)
    have hf2 : f 2 = 0 := by dsimp [f]; norm_num
    have hderiv : ∀ θ : ℝ, 2 ≤ θ → HasDerivAt f (-Real.log (2 - 2 / θ)) θ := fun θ hθ => by
      have hlog1 : HasDerivAt (fun x => Real.log (x - 1)) (1 / (θ - 1)) θ := by
        have h := ((hasDerivAt_id θ).sub_const 1).log (show id θ - 1 ≠ 0 by dsimp; linarith)
        simpa [one_div] using h
      have hdiv : HasDerivAt (fun x => 2 - 2 / x) (2 / θ ^ 2) θ := by
        have h2 := ((hasDerivAt_inv (by linarith : θ ≠ 0)).const_mul 2).const_sub 2
        convert h2 using 1
        · ext x; simp [div_eq_mul_inv]
        · field_simp [show θ ≠ 0 by linarith]
      have hlog2 : HasDerivAt (fun x => Real.log (2 - 2 / x)) ((2 / θ ^ 2) / (2 - 2 / θ)) θ :=
        hdiv.log (by have : 2 / θ < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith); linarith)
      have hcomb := hlog1.sub ((hasDerivAt_id θ).mul hlog2)
      have hne2 : 2 - 2 / θ ≠ 0 := by
        have : 2 / θ < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith); linarith
      have hf_eq : f = (fun x => Real.log (x - 1)) - id * fun x => Real.log (2 - 2 / x) := by
        ext x; simp [f]
      rw [hf_eq]
      convert hcomb using 1
      simp only [id_eq]
      field_simp [show θ ≠ 0 by linarith, show θ - 1 ≠ 0 by linarith, hne2]; ring
    have hanti : StrictAntiOn f (Set.Ici 2) :=
      strictAntiOn_of_deriv_neg (convex_Ici 2)
        (fun θ hθ => (hderiv θ hθ).continuousAt.continuousWithinAt)
        (fun θ hθ => by
          rw [interior_Ici] at hθ
          have hgt2 : 2 < θ := hθ
          rw [(hderiv θ hgt2.le).deriv]
          have hgt1 : 1 < 2 - 2 / θ := by
            have : 2 / θ < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
          linarith [Real.log_pos hgt1])
    have hf_neg : f (thetaPlusP p) < 0 := by
      rw [← hf2]; exact hanti (by norm_num) hth.le hth
    have hlog_g : Real.log (gStarP p) = f (thetaPlusP p) := by
      unfold gStarP bStarP; dsimp [f]
      have hth0 : thetaPlusP p ≠ 0 := by linarith
      have hratio : 2 * (thetaPlusP p - 1) / thetaPlusP p /
          (2 - 2 * (thetaPlusP p - 1) / thetaPlusP p) = thetaPlusP p - 1 := by
        field_simp [hth0]; ring
      have hb_eq : 2 * (thetaPlusP p - 1) / thetaPlusP p = 2 - 2 / thetaPlusP p := by
        field_simp [hth0]
      have hpos2 : 0 < 2 - 2 / thetaPlusP p := by
        have : 2 / thetaPlusP p < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith); linarith
      rw [hratio, hb_eq, Real.log_mul (by linarith) (Real.rpow_pos_of_pos hpos2 _).ne',
        Real.log_rpow hpos2]
      ring
    rw [← Real.exp_log hg0, hlog_g]
    exact Real.exp_lt_one_iff.mpr hf_neg
  exact ⟨hmu, hth, hb1, hb2, hg0, hg1⟩

/-- Unconditional all-odd `p ≥ 5` linear drawup (`Ω(K)`, zero carry loss under `p^K ≤ 2^{M - 1}`)
and logarithmic drawdown exponential tail on `dyadicOddShell M`. -/
theorem oddShell_p_ge5_drawup_linear_and_drawdown_exp_tail {p c M K u : ℕ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    ((((dyadicOddShell M).filter (fun x => (2 : ℝ) ^ u ≤ maxDrawdownRatio p c x K)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤
      (K : ℝ) * (2 : ℝ) ^ (-(u : ℝ) * thetaMinusP p) + (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (M - 1)) ∧
    ((p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) →
      (((dyadicOddShell M).filter (fun x : ℕ => ∀ t ≤ K,
        ((syrOddStepP p c)^[t] x : ℝ) <
          (2 : ℝ) ^ (muPlusP p * (K : ℝ)) * (x : ℝ))).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ 2 * (gStarP p) ^ K) := by
  have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
  refine ⟨?_, fun hcond => ?_⟩
  · have hsub : (dyadicOddShell M).filter (fun x => (2 : ℝ) ^ u ≤ maxDrawdownRatio p c x K) ⊆
        ((Finset.range K).biUnion (fun s => (dyadicOddShell M).filter (fun x =>
          (∃ h ≤ K - s, (p : ℝ) ^ h ≤ (2 : ℝ) ^ (-(u : ℝ)) *
            (2 : ℝ) ^ syrValSumP p c ((syrOddStepP p c)^[s] x) h) ∧
          syrValSumP p c x K ≤ M - 1))) ∪
        (dyadicOddShell M).filter (fun x => M - 1 < syrValSumP p c x K) := by
      intro x hx
      obtain ⟨hxS, hge⟩ := Finset.mem_filter.mp hx
      by_cases hSK : syrValSumP p c x K ≤ M - 1
      · by_cases hu0 : u = 0
        · subst hu0
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hK,
            Finset.mem_filter.mpr ⟨hxS, ⟨0, by omega, by simp [syrValSumP]⟩, hSK⟩⟩)
        · have hnot : ¬ maxDrawdownRatio p c x K < (2 : ℝ) ^ u := not_lt.mpr hge
          have h2gt : (1 : ℝ) < (2 : ℝ) ^ u := by
            simpa using pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega : 0 < u)
          rw [maxDrawdownRatio_lt_iff h2gt] at hnot; push Not at hnot
          obtain ⟨s, hsK, t, hst, htK, hrt⟩ := hnot
          have hlt_K : s < K := by
            by_contra heq
            have hst_eq : s = t := by omega
            rw [hst_eq, div_self (by unfold ratioWalk; positivity)] at hrt
            linarith
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr hlt_K,
            Finset.mem_filter.mpr ⟨hxS, ⟨t - s, by omega, ?_⟩, hSK⟩⟩)
          have hdiv_eq : ratioWalk p c x s / ratioWalk p c x t =
              (2 : ℝ) ^ syrValSumP p c ((syrOddStepP p c)^[s] x) (t - s) / (p : ℝ) ^ (t - s) := by
            have hr := ratioWalk_div_eq (p := p) (c := c) (x := x) (s := s) (h := t - s) (by omega)
            rw [show s + (t - s) = t by omega] at hr
            rw [show ratioWalk p c x s / ratioWalk p c x t =
              (ratioWalk p c x t / ratioWalk p c x s)⁻¹ by field_simp, hr, inv_div]
          rw [hdiv_eq, le_div_iff₀ (by positivity)] at hrt
          have hinv := mul_le_mul_of_nonneg_left hrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(u : ℝ)))
          rw [← mul_assoc, show (2 : ℝ) ^ (-(u : ℝ)) * (2 : ℝ) ^ u = 1 by
            rw [← Real.rpow_natCast 2 u, ← Real.rpow_add (by norm_num)]; simp, one_mul] at hinv
          exact hinv
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxS, by omega⟩)
    have hsh_bd : ∀ s ∈ Finset.range K,
        (((dyadicOddShell M).filter (fun x =>
          (∃ h ≤ K - s, (p : ℝ) ^ h ≤ (2 : ℝ) ^ (-(u : ℝ)) *
            (2 : ℝ) ^ syrValSumP p c ((syrOddStepP p c)^[s] x) h) ∧
          syrValSumP p c x K ≤ M - 1)).card : ℝ) / ((dyadicOddShell M).card : ℝ) ≤
          (2 : ℝ) ^ (-(u : ℝ) * thetaMinusP p) := fun s hs => by
      have hsK : s < K := Finset.mem_range.mp hs
      rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
      have hsh := cyl_shifted_event_le_sup (p := p) (c := c) (s := s) (H := K - s)
        (R := M - 1) (x0 := 2 ^ M + 1) (a := 1) (B := (2 : ℝ) ^ (-(u : ℝ) * thetaMinusP p))
        (P := fun y H => ∃ h ≤ H, (p : ℝ) ^ h ≤ (2 : ℝ) ^ (-(u : ℝ)) * (2 : ℝ) ^ syrValSumP p c y h)
        hp hc (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide)
        (by positivity)
        (fun x' a' R' hx' ha' => by
          have hm := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ R')).mp
            (p_ge5_downward_martingale_trunc_bound (p := p) (c := c) (H := K - s) (R := R')
              (x0 := x') (a := a') (α := (2 : ℝ) ^ (-(u : ℝ)))
              hp hp5 hc hx' ha' (by positivity)
              (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                    (show -(u : ℝ) ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) u])))
          rw [← Real.rpow_mul (by norm_num)] at hm
          convert hm)
      rw [show s + (K - s) = K by omega] at hsh
      rw [div_le_iff₀ (by positivity)]
      convert (by simpa only [one_mul] using hsh : _ ≤ (2 : ℝ) ^ (-(u : ℝ) * thetaMinusP p) * (2 : ℝ) ^ (M - 1))
    have hch_bd : (((dyadicOddShell M).filter (fun x => M - 1 < syrValSumP p c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (M - 1) := by
      rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
      simpa only [one_mul] using cyl_valsum_gt_R_chernoff (p := p) (c := c) (K := K) (R := M - 1)
        (x0 := 2 ^ M + 1) (a := 1) hp (by omega) hc
        (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide)
    have hcard_le : (((dyadicOddShell M).filter
        (fun x => (2 : ℝ) ^ u ≤ maxDrawdownRatio p c x K)).card : ℝ) ≤
        (∑ s ∈ Finset.range K, (((dyadicOddShell M).filter (fun x =>
          (∃ h ≤ K - s, (p : ℝ) ^ h ≤ (2 : ℝ) ^ (-(u : ℝ)) *
            (2 : ℝ) ^ syrValSumP p c ((syrOddStepP p c)^[s] x) h) ∧
          syrValSumP p c x K ≤ M - 1)).card : ℝ)) +
        (((dyadicOddShell M).filter (fun x => M - 1 < syrValSumP p c x K)).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right Finset.card_biUnion_le _))
    have hdiv := div_le_div_of_nonneg_right hcard_le hS_pos.le
    rw [add_div, Finset.sum_div] at hdiv
    have hsum_le := Finset.sum_le_sum hsh_bd
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    linarith
  · obtain ⟨_, _, hb1, hb2, _, _⟩ := muPlusP_pos_and_gStarP_lt_one hp5
    set R0 := Nat.floor (thetaPlusP p * (K : ℝ))
    have hR0_le : R0 ≤ M - 1 := by
      apply Nat.floor_le_of_le
      have hlog_p : (K : ℝ) * Real.logb 2 (p : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
        have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcond
        rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
      have hth_lt : thetaPlusP p < Real.logb 2 (p : ℝ) := by
        have hp_gt4 : (4 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 4 < p)
        have h2 : 2 < Real.logb 2 (p : ℝ) := by
          have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4) hp_gt4
          rwa [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num), mul_one] at this
        unfold thetaPlusP; linarith
      nlinarith [show (0 : ℝ) ≤ (K : ℝ) by positivity]
    have hsub : (dyadicOddShell M).filter (fun x : ℕ => ∀ t ≤ K,
          ((syrOddStepP p c)^[t] x : ℝ) < (2 : ℝ) ^ (muPlusP p * (K : ℝ)) * (x : ℝ)) ⊆
        (dyadicOddShell M).filter (fun x => R0 < syrValSumP p c x K) := by
      intro x hx
      obtain ⟨hxS, hall⟩ := Finset.mem_filter.mp hx
      have hmem := Finset.mem_filter.mp hxS
      have haff : (2 : ℝ) ^ syrValSumP p c x K * ((syrOddStepP p c)^[K] x : ℝ) =
          (p : ℝ) ^ K * (x : ℝ) + (syrTupleCP p c x K : ℝ) := by
        exact_mod_cast syr_affine_identity_general_p p c K x hp hc hmem.2
      have hx_pos : (0 : ℝ) < (x : ℝ) := by
        have : 2 ^ M ≤ x := (Finset.mem_Ico.mp hmem.1).1
        exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 2 ^ M) this)
      have h1 : (p : ℝ) ^ K < (2 : ℝ) ^ syrValSumP p c x K * (2 : ℝ) ^ (muPlusP p * (K : ℝ)) := by
        nlinarith [hall K le_rfl, Nat.cast_nonneg (α := ℝ) (syrTupleCP p c x K),
          show (0 : ℝ) < (2 : ℝ) ^ syrValSumP p c x K by positivity]
      have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h1
      rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Real.logb_rpow (by norm_num) (by norm_num)] at hlog
      have hS_gt : thetaPlusP p * (K : ℝ) < (syrValSumP p c x K : ℝ) := by
        unfold thetaPlusP muPlusP at *; linarith
      exact Finset.mem_filter.mpr ⟨hxS, Nat.floor_lt (by positivity) |>.mpr hS_gt⟩
    have hch := cyl_valsum_gt_R0_chernoff (p := p) (c := c) (K := K) (R := M - 1) (R0 := R0)
      (x0 := 2 ^ M + 1) (a := 1) (b := bStarP p) hp (by omega) hc
      (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) hR0_le hb1.le hb2
    have hshell : (((dyadicOddShell M).filter (fun x => R0 < syrValSumP p c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ (bStarP p / (2 - bStarP p)) ^ K * (bStarP p) ^ (-(R0 : ℤ)) := by
      rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
      simpa only [one_mul] using hch
    have hR0_lb : thetaPlusP p * (K : ℝ) - 1 < (R0 : ℝ) := by
      linarith [Nat.lt_floor_add_one (thetaPlusP p * (K : ℝ))]
    have hpow_le : (bStarP p / (2 - bStarP p)) ^ K * (bStarP p) ^ (-(R0 : ℤ)) ≤
        2 * (gStarP p) ^ K := by
      have hb_inv : (bStarP p) ^ (-(R0 : ℤ)) ≤ (bStarP p) ^ (1 - thetaPlusP p * (K : ℝ)) := by
        rw [← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le hb1.le (by push_cast; linarith)
      have heq : (bStarP p / (2 - bStarP p)) ^ K * (bStarP p) ^ (1 - thetaPlusP p * (K : ℝ)) =
          bStarP p * (gStarP p) ^ K := by
        unfold gStarP
        rw [mul_pow, ← Real.rpow_natCast ((bStarP p) ^ (-(thetaPlusP p))) K,
          ← Real.rpow_mul (by linarith), show 1 - thetaPlusP p * (K : ℝ) =
            1 + -(thetaPlusP p) * (K : ℝ) by ring, Real.rpow_add (by linarith), Real.rpow_one]
        ring
      calc _ ≤ (bStarP p / (2 - bStarP p)) ^ K * (bStarP p) ^ (1 - thetaPlusP p * (K : ℝ)) :=
              mul_le_mul_of_nonneg_left hb_inv (by positivity)
        _ = bStarP p * (gStarP p) ^ K := heq
        _ ≤ 2 * (gStarP p) ^ K := mul_le_mul_of_nonneg_right hb2.le (by positivity)
    exact le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card hsub) hS_pos.le) (le_trans hshell hpow_le)

end PostTaoBridge.OddCDrawupDichotomy

/- APAF Bioinformatics | OddCDrawupDichotomy.lean | Approved | 2026-12-28 -/
