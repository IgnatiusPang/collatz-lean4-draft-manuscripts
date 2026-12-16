/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.RefinedTier3ANarrowedSeamsMasterCore
import CollatzAnalytic.Campaign79R545ThreeBandBranch2ClosureDE0166AndTier3ABridge

/-!
# 30-Second Textbook Collatz Entrypoint & Transitive Axiom Audit

Defines the standard un-shortcut textbook Collatz step `collatzStep`, proves
unconditionally that `Tier3A_NoNontrivialPositiveCycles` implies no positive
integer `n ≥ 1` returns to itself under `k ≥ 1` textbook steps except on
`{1, 2, 4}`, instantiates the theorem with Campaign 82's sharpened seam suite
(`#535`), and runs `#print axioms` on the headline declarations.
-/

namespace MainTheorem

open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore
open CollatzAnalytic.Seam1SubPowerEightSeventhsDischargeAndRadicalSurplusCore
open CollatzAnalytic.Seam2BoundaryCrossingShortExcursionAndHighAltitudeSplitCore
open CollatzAnalytic.RefinedTier3ANarrowedSeamsMasterCore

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

/-- **Conditional Headline Collatz Theorem (Textbook Statement):**
Assuming OpenAI Families `382`–`383` (`OpenAILogTwoDivLogThreeExponentTwo` and
`OpenAIClassicalABCVariantLt`) and Campaign 82's three sharpened Tier 3A seams,
every periodic positive orbit of `collatzStep` lies in `{1, 2, 4}`. -/
theorem textbook_collatz_no_nontrivial_cycles_from_refined_seams
    (h_per : OpenAILogTwoDivLogThreeExponentTwo)
    (h_abc : OpenAIClassicalABCVariantLt)
    (h_seam1 : NarrowedSeam1_SuperEightSeventhsDeepResidence)
    (h_seam2a : Seam2A_ShortPolynomialPeakExcursions)
    (h_seam2b : Seam2B_MacroscopicHighAltitudeResidence) :
    ∀ n ≥ 1, ∀ k ≥ 1, collatzStep^[k] n = n → n = 1 ∨ n = 2 ∨ n = 4 :=
  tier3a_implies_textbook_collatz_no_nontrivial_cycles
    (refined_tier3a_narrowed_seams_master h_per h_abc h_seam1 h_seam2a h_seam2b)

end MainTheorem

#print axioms MainTheorem.tier3a_implies_textbook_collatz_no_nontrivial_cycles
#print axioms MainTheorem.textbook_collatz_no_nontrivial_cycles_from_refined_seams
#print axioms CollatzAnalytic.RefinedTier3ANarrowedSeamsMasterCore.refined_tier3a_narrowed_seams_master
#print axioms CollatzAnalytic.Campaign79R545ThreeBandBranch2ClosureDE0166AndTier3ABridge.conditional_tier3a_r545_three_band_and_branch3_reduction_suite

-- APAF Bioinformatics | MainTheorem.lean | Approved | 2026-12-17
