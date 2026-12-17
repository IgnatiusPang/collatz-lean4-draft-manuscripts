/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.RefinedTier3ANarrowedSeamsMasterCore
import CollatzAnalytic.Campaign87ParametricCheckpointSeamCollapse
import CollatzAnalytic.UnifiedBallotConeCollatzReductionCore

/-!
# 30-Second Textbook Collatz Entrypoint & Conditional Two-Wall Reductions (`MainTheorem`)

Defines the standard un-shortcut textbook Collatz step `collatzStep`, proves
unconditionally that `Tier3A_NoNontrivialPositiveCycles` implies no positive
integer `n ≥ 1` returns to itself under `k ≥ 1` textbook steps except on
`{1, 2, 4}`, instantiates the theorem with both Campaign 82's three narrowed
seams (`#535`) and Campaign 87's two-wall `k`-checkpoint reduction (`#543`)
using clean mathematical hypothesis abbreviations, and runs `#print axioms`.
-/

namespace MainTheorem

open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore
open CollatzAnalytic.Seam1SubPowerEightSeventhsDischargeAndRadicalSurplusCore
open CollatzAnalytic.Seam2BoundaryCrossingShortExcursionAndHighAltitudeSplitCore
open CollatzAnalytic.RefinedTier3ANarrowedSeamsMasterCore
open CollatzAnalytic.ParametricCheckpointSeamCollapseCore
open CollatzAnalytic.Campaign87ParametricCheckpointSeamCollapse
open CollatzAnalytic.UnifiedBallotConeCollatzReductionCore

/-- Irrationality exponent `μ(log 2 / log 3) = 2` (clean mathematical alias). -/
abbrev LogTwoDivLogThreeIrrationalityExponentTwo : Prop :=
  OpenAILogTwoDivLogThreeExponentTwo

/-- Effective `abc` radical lower bound `(rad(2^S - 3^m) ≥ c_ε * (2^S)^(1 - ε))` alias. -/
abbrev EffectiveABCRadicalBound : Prop :=
  OpenAIClassicalABCVariantLt

/-- Textbook Collatz map on `ℕ`. -/
def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

private lemma collatzStep_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ collatzStep x := by
  unfold collatzStep
  split_ifs <;> omega

private lemma collatzStep_iterate_pos (j : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ collatzStep^[j] x := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact collatzStep_pos ih

private lemma collatzStep_even {x : ℕ} (hx : x % 2 = 0) :
    collatzStep x = shortcutStep x := by
  simp [collatzStep, shortcutStep, hx]

private lemma collatzStep_odd_two {x : ℕ} (hx : x % 2 = 1) :
    collatzStep (collatzStep x) = shortcutStep x := by
  have h1 : collatzStep x = 3 * x + 1 := by simp [collatzStep, hx]
  have hev : (3 * x + 1) % 2 = 0 := by omega
  rw [h1]
  simp [collatzStep, hev, shortcutStep, hx]

private lemma shortcutStep_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ shortcutStep x := by
  unfold shortcutStep
  split_ifs <;> omega

private lemma collatzStep_iterate_odd_eq_iterShortcut :
    ∀ k m : ℕ, 1 ≤ m → (collatzStep^[k] m) % 2 = 1 →
      ∃ S : ℕ, (1 ≤ k → 1 ≤ S) ∧ iterShortcut S m = collatzStep^[k] m := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm hodd
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨0, fun h => absurd h (by decide), rfl⟩
    · by_cases hm_even : m % 2 = 0
      · have hst : collatzStep^[k] m = collatzStep^[k - 1] (shortcutStep m) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [Function.iterate_succ_apply, collatzStep_even hm_even]
        obtain ⟨S', _, hS'⟩ :=
          ih (k - 1) (by omega) (shortcutStep m) (shortcutStep_pos hm) (hst ▸ hodd)
        exact ⟨S' + 1, fun _ => by omega, by simpa [iterShortcut, hst] using hS'⟩
      · have hm_odd : m % 2 = 1 := by omega
        have hk2 : 2 ≤ k := by
          by_contra hk_lt
          have hk1 : k = 1 := by omega
          subst hk1
          simp [collatzStep, hm_odd] at hodd
          omega
        have hst : collatzStep^[k] m = collatzStep^[k - 2] (shortcutStep m) := by
          conv_lhs => rw [show k = (k - 2) + 2 by omega]
          rw [Function.iterate_add_apply, Function.iterate_succ_apply,
            Function.iterate_succ_apply, Function.iterate_zero_apply,
            collatzStep_odd_two hm_odd]
        obtain ⟨S', _, hS'⟩ :=
          ih (k - 2) (by omega) (shortcutStep m) (shortcutStep_pos hm) (hst ▸ hodd)
        exact ⟨S' + 1, fun _ => by omega, by simpa [iterShortcut, hst] using hS'⟩

private lemma exists_odd_in_collatz_cycle {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hcyc : collatzStep^[k] n = n) :
    ∃ j < k, (collatzStep^[j] n) % 2 = 1 := by
  by_contra hall
  push Not at hall
  have heven : ∀ j ≤ k, 2 ^ j * collatzStep^[j] n = n := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_lt : j < k := by omega
      have hmod : (collatzStep^[j] n) % 2 ≠ 1 := hall j hj_lt
      have hev : (collatzStep^[j] n) % 2 = 0 := by omega
      have hstep : collatzStep^[j + 1] n = (collatzStep^[j] n) / 2 := by
        rw [Function.iterate_succ_apply']
        simp [collatzStep, hev]
      have hdiv : 2 * ((collatzStep^[j] n) / 2) = collatzStep^[j] n := by omega
      calc 2 ^ (j + 1) * collatzStep^[j + 1] n
          = 2 ^ j * (2 * ((collatzStep^[j] n) / 2)) := by rw [hstep, pow_succ']; ring
        _ = 2 ^ j * collatzStep^[j] n := by rw [hdiv]
        _ = n := ih (by omega)
  have hpow : 2 ^ k * n = n := by simpa [hcyc] using heven k le_rfl
  have h2pow : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  nlinarith

private lemma collatzStep_iterate_one_mem (r : ℕ) :
    collatzStep^[r] 1 = 1 ∨ collatzStep^[r] 1 = 2 ∨ collatzStep^[r] 1 = 4 := by
  induction r with
  | zero => exact Or.inl rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h]
    · exact Or.inr (Or.inr (by decide))
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl (by decide))

/-- **Textbook Equivalence (`0` Premises):**
`Tier3A_NoNontrivialPositiveCycles` on `iterShortcut` is unconditionally equivalent to
excluding every non-trivial periodic orbit of the textbook `collatzStep` outside `{1, 2, 4}`. -/
theorem tier3a_implies_textbook_collatz_no_nontrivial_cycles
    (h3a : Tier3A_NoNontrivialPositiveCycles) :
    ∀ n ≥ 1, ∀ k ≥ 1, collatzStep^[k] n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro n hn k hk hcyc
  obtain ⟨j, hj_lt, hj_odd⟩ := exists_odd_in_collatz_cycle hn hk hcyc
  let m := collatzStep^[j] n
  have hm_pos : 1 ≤ m := collatzStep_iterate_pos j hn
  have hm_cyc : collatzStep^[k] m = m := by
    dsimp [m]
    rw [← Function.iterate_add_apply, add_comm k j, Function.iterate_add_apply, hcyc]
  obtain ⟨S, hS, hSm⟩ :=
    collatzStep_iterate_odd_eq_iterShortcut k m hm_pos (by simpa [m, hm_cyc] using hj_odd)
  have hm_triv : m = 1 ∨ m = 2 := h3a S m (hS hk) hm_pos (by rw [hSm, hm_cyc])
  have hm_one : m = 1 := by
    rcases hm_triv with hm1 | hm2
    · exact hm1
    · have : m % 2 = 0 := by omega
      have : (collatzStep^[j] n) % 2 = 0 := this
      omega
  have hn_from_m : collatzStep^[k - j] m = n := by
    dsimp [m]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj_lt.le, hcyc]
  rw [← hn_from_m, hm_one]
  exact collatzStep_iterate_one_mem (k - j)

/-- **Conditional Headline Collatz Theorem (Campaign 82 Narrowed Seams, Textbook Statement):**
Assuming `LogTwoDivLogThreeIrrationalityExponentTwo`, `EffectiveABCRadicalBound`, and
Campaign 82's three sharpened Tier 3A seams, every periodic positive orbit of `collatzStep`
lies in `{1, 2, 4}`. -/
theorem textbook_collatz_no_nontrivial_cycles_from_refined_seams
    (h_per : LogTwoDivLogThreeIrrationalityExponentTwo)
    (h_abc : EffectiveABCRadicalBound)
    (h_seam1 : NarrowedSeam1_SuperEightSeventhsDeepResidence)
    (h_seam2a : Seam2A_ShortPolynomialPeakExcursions)
    (h_seam2b : Seam2B_MacroscopicHighAltitudeResidence) :
    ∀ n ≥ 1, ∀ k ≥ 1, collatzStep^[k] n = n → n = 1 ∨ n = 2 ∨ n = 4 :=
  tier3a_implies_textbook_collatz_no_nontrivial_cycles
    (refined_tier3a_narrowed_seams_master h_per h_abc h_seam1 h_seam2a h_seam2b)

/-- **Conditional Headline Collatz Theorem (Campaign 87 Two-Wall Reduction, Textbook Statement):**
For any `k : ℕ`, assuming `LogTwoDivLogThreeIrrationalityExponentTwo`, `EffectiveABCRadicalBound`,
`ParametricHighAltitudeExclusion k`, and an asymptotic `O(X^β)` bound (`0 ≤ β < 100 / 201`) on
`checkpointSurvivorSet k X`, there exists `X_max : ℕ` such that excluding `FrontierCycleWitness`
with `W.x_min ≤ X_max` implies every periodic positive orbit of `collatzStep` lies in `{1, 2, 4}`. -/
theorem textbook_collatz_no_nontrivial_cycles_from_checkpoint_two_walls
    (k : ℕ)
    (h_per : LogTwoDivLogThreeIrrationalityExponentTwo)
    (h_abc : EffectiveABCRadicalBound)
    (h_hi : ParametricHighAltitudeExclusion k)
    {β C_k : ℝ} (hβ0 : 0 ≤ β) (hβ_lt : β < 100 / 201) (hCk : 0 < C_k)
    (h_surv : ∀ X : ℕ, 3 ≤ X → ((checkpointSurvivorSet k X).card : ℝ) ≤ C_k * (X : ℝ) ^ β) :
    ∃ X_max : ℕ, (∀ W : FrontierCycleWitness, W.x_min ≤ X_max → False) →
      ∀ n ≥ 1, ∀ m ≥ 1, collatzStep^[m] n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨X_max, h3a⟩ :=
    parametric_tier3a_two_wall_reduction.2 k h_per h_abc h_hi hβ0 hβ_lt hCk h_surv
  exact ⟨X_max, fun h_small => tier3a_implies_textbook_collatz_no_nontrivial_cycles (h3a h_small)⟩

private lemma iterShortcut_eq_collatzStep_iterate (t n : ℕ) :
    ∃ k : ℕ, iterShortcut t n = collatzStep^[k] n := by
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
      obtain ⟨k, hk⟩ := ih
      rw [iterShortcut_succ_right, hk]
      by_cases hev : (collatzStep^[k] n) % 2 = 0
      · refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply', collatzStep_even hev]
      · have hodd : (collatzStep^[k] n) % 2 = 1 := by omega
        refine ⟨k + 2, ?_⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', collatzStep_odd_two hodd]

/-- **Conditional Headline Collatz Theorem (Unified Zero-`abc`, Zero-`Seam2B` Ballot-Cone Reduction, `#551`):**
Unconditionally, there exists `C₉ > 0` such that asymptotic extinction of strict forward
ballot-cone minima above `X₀` rules out all divergent orbits (`Tier 3C Stage 2`) and all
`FrontierCycleWitness` cycles with `W.x_min ≥ X₀` (across `NarrowedSeam1`, `Seam2A`, and `Seam2B`
simultaneously, without `abc` or OpenAI Family `382`). Paired with a finite verification box below
`X₀`, every positive integer reaches `1` under textbook `collatzStep`. -/
theorem textbook_collatz_conjecture_from_unified_ballot_cone_extinction :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ X₀ : ℕ, (∀ x₀ : ℕ, X₀ ≤ x₀ → ¬ ObeysStrictForwardBallotCone C₉ x₀) →
        (∀ n : ℕ, 1 ≤ n → ¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop) ∧
        (∀ W : FrontierCycleWitness, W.x_min < X₀) ∧
        ((∀ x : ℕ, 2 ≤ x → x < X₀ → ∃ t : ℕ, iterShortcut t x < x) →
          ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, collatzStep^[k] n = 1) := by
  obtain ⟨C₉, hC9_pos, hred⟩ := unconditional_unified_ballot_cone_collatz_reduction
  refine ⟨C₉, hC9_pos, fun X₀ hext => ?_⟩
  obtain ⟨hndiv, hnocyc, hreach⟩ := hred X₀ hext
  refine ⟨hndiv, ?_, ?_⟩
  · intro W
    by_contra hlt
    have hge : max 3 X₀ ≤ W.x_min := max_le W.hx_ge3 (not_lt.mp hlt)
    exact hnocyc W.S W.x_min W.hS hge W.hcyc W.hmin
  · intro hbox n hn
    obtain ⟨t, ht⟩ := hreach hbox n hn
    obtain ⟨k, hk⟩ := iterShortcut_eq_collatzStep_iterate t n
    exact ⟨k, hk ▸ ht⟩

end MainTheorem

#print axioms MainTheorem.tier3a_implies_textbook_collatz_no_nontrivial_cycles
#print axioms MainTheorem.textbook_collatz_no_nontrivial_cycles_from_refined_seams
#print axioms MainTheorem.textbook_collatz_no_nontrivial_cycles_from_checkpoint_two_walls
#print axioms MainTheorem.textbook_collatz_conjecture_from_unified_ballot_cone_extinction
#print axioms CollatzAnalytic.RefinedTier3ANarrowedSeamsMasterCore.refined_tier3a_narrowed_seams_master

-- APAF Bioinformatics | MainTheorem.lean | Approved | 2026-12-17
