/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
import CollatzAnalytic.TwoLogWuPadeKappa9

/-!
# Unconditional Unified Ballot-Cone Reduction of Tier 3A & Tier 3C (`#550`)

Establishes unconditionally (within the `82`-file Wu `κ = 9` dependency cone, with zero `abc`,
OpenAI Family `382`, `Seam2A`, or `Seam2B` assumptions) that asymptotic extinction of strict
forward ballot-cone minima above any threshold `X₀ : ℕ` simultaneously eliminates:
1. All divergent `iterShortcut` orbits (`Tier 3C Stage 2`),
2. All nontrivial positive `iterShortcut` cycles with `max 3 X₀ ≤ x_min` (`Tier 3A` across all seams), and
3. Paired with a finite verification box `2 ≤ x < X₀ → ∃ t, iterShortcut t x < x`, implies every
   positive integer reaches `1` under `iterShortcut`.
-/

namespace CollatzAnalytic.UnifiedBallotConeCollatzReductionCore

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
open CollatzAnalytic.TwoLogWuPadeKappa9

/-- Strict forward ballot cone up to Wu's `κ = 9` horizon `C₉ * L^10 < 3 * x₀`. -/
def ObeysStrictForwardBallotCone (C₉ : ℝ) (x₀ : ℕ) : Prop :=
  ∀ L : ℕ, 1 ≤ L → C₉ * (L : ℝ) ^ (10 : ℕ) < 3 * (x₀ : ℝ) →
    2 ^ L < 3 ^ onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1))

lemma onesTotal_parity_le (x₀ L : ℕ) :
    onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1)) ≤ L := by
  induction L with
  | zero => simp [onesTotal]
  | succ L ih =>
      rw [onesTotal_succ]
      split_ifs <;> omega

lemma onesTotal_parity_eq_card_filter (x₀ L : ℕ) :
    onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1)) =
      ((Finset.range L).filter (fun k => (iterShortcut k x₀ % 2 == 1) = true)).card := by
  induction L with
  | zero => simp [onesTotal]
  | succ L ih =>
      rw [onesTotal_succ, Finset.range_add_one, Finset.filter_insert]
      split_ifs with hb
      · rw [Finset.card_insert_of_notMem (by simp), ih]
      · rw [ih]; omega

/-- Any forward minimum `x₀ ≥ 2` (`∀ t, x₀ ≤ iterShortcut t x₀`) must be odd. -/
theorem forward_min_is_odd {x₀ : ℕ} (hx : 2 ≤ x₀)
    (hmin : ∀ t : ℕ, x₀ ≤ iterShortcut t x₀) : x₀ % 2 = 1 := by
  by_contra hnot
  have hev : x₀ % 2 = 0 := by omega
  have h1 := hmin 1
  have hstep : iterShortcut 1 x₀ = x₀ / 2 := by
    simp [iterShortcut, shortcutStep, hev]
  omega

/-- Finite-prefix logarithmic defect cap along `L` non-dropping steps (`t ≤ L → x₀ ≤ iterShortcut t x₀`)
from any `x₀ ≥ 3`: `L * log 2 - m * log 3 ≤ L / (3 * x₀)`. -/
theorem finite_prefix_min_log_cap {x₀ L : ℕ} (hx : 3 ≤ x₀)
    (hmin : ∀ t : ℕ, t ≤ L → x₀ ≤ iterShortcut t x₀) :
    (L : ℝ) * Real.log 2 -
        (onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1)) : ℝ) * Real.log 3 ≤
      (L : ℝ) / (3 * (x₀ : ℝ)) := by
  set m := onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1))
  have hx_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
  have hcard : m = ((Finset.range L).filter
      (fun k => (iterShortcut k x₀ % 2 == 1) = true)).card :=
    onesTotal_parity_eq_card_filter x₀ L
  have htel : ∑ t ∈ Finset.range L,
      (Real.log (iterShortcut (t + 1) x₀ : ℝ) - Real.log (iterShortcut t x₀ : ℝ)) =
      Real.log (iterShortcut L x₀ : ℝ) - Real.log (x₀ : ℝ) := by
    rw [Finset.sum_range_sub (fun t => Real.log (iterShortcut t x₀ : ℝ))]
    rfl
  have htel_nn : 0 ≤ Real.log (iterShortcut L x₀ : ℝ) - Real.log (x₀ : ℝ) := by
    have hle : (x₀ : ℝ) ≤ (iterShortcut L x₀ : ℝ) := by exact_mod_cast hmin L le_rfl
    linarith [Real.log_le_log hx_pos hle]
  have hterm : ∑ t ∈ Finset.range L,
      (Real.log (iterShortcut (t + 1) x₀ : ℝ) - Real.log (iterShortcut t x₀ : ℝ)) ≤
      ∑ t ∈ Finset.range L,
        ((if iterShortcut t x₀ % 2 = 1 then Real.log 3 else 0) +
          (1 / 3 : ℝ) / (iterShortcut t x₀ : ℝ) - Real.log 2) := by
    refine Finset.sum_le_sum fun t ht => ?_
    rw [iterShortcut_succ_right]
    have ht_le : t ≤ L := le_of_lt (Finset.mem_range.mp ht)
    have hx1 : 1 ≤ iterShortcut t x₀ := le_trans (by omega) (hmin t ht_le)
    have hst := shortcutStep_log_step_bound hx1
    have h13 : (1 / 3 : ℝ) / (iterShortcut t x₀ : ℝ) =
        1 / (3 * (iterShortcut t x₀ : ℝ)) := by ring
    have hpos3 : (0 : ℝ) ≤ (1 / 3 : ℝ) / (iterShortcut t x₀ : ℝ) := by positivity
    by_cases hodd : iterShortcut t x₀ % 2 = 1
    · simp only [hodd, ↓reduceIte] at hst ⊢; linarith
    · simp only [hodd, ↓reduceIte] at hst ⊢; linarith
  have hm_eq : ∑ t ∈ Finset.range L,
      (if iterShortcut t x₀ % 2 = 1 then Real.log 3 else 0) = (m : ℝ) * Real.log 3 := by
    have hfil : ∀ t : ℕ, (if iterShortcut t x₀ % 2 = 1 then Real.log 3 else 0) =
        if (iterShortcut t x₀ % 2 == 1) = true then Real.log 3 else 0 := fun t => by
      by_cases h : iterShortcut t x₀ % 2 = 1 <;> simp [h]
    simp_rw [hfil, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
  have h13_sum : ∑ t ∈ Finset.range L, (1 / 3 : ℝ) / (iterShortcut t x₀ : ℝ) ≤
      (L : ℝ) / (3 * (x₀ : ℝ)) := by
    calc ∑ t ∈ Finset.range L, (1 / 3 : ℝ) / (iterShortcut t x₀ : ℝ)
        ≤ ∑ _t ∈ Finset.range L, (1 : ℝ) / (3 * (x₀ : ℝ)) := Finset.sum_le_sum fun t ht => by
          have ht_le : t ≤ L := le_of_lt (Finset.mem_range.mp ht)
          have hge : 3 * (x₀ : ℝ) ≤ 3 * (iterShortcut t x₀ : ℝ) := by
            gcongr; exact_mod_cast hmin t ht_le
          rw [show (1 / 3 : ℝ) / (iterShortcut t x₀ : ℝ) =
              1 / (3 * (iterShortcut t x₀ : ℝ)) by ring]
          exact one_div_le_one_div_of_le (by positivity) hge
      _ = (L : ℝ) / (3 * (x₀ : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hrec : ∑ t ∈ Finset.range L,
      ((if iterShortcut t x₀ % 2 = 1 then Real.log 3 else 0) +
        (1 / 3 : ℝ) / (iterShortcut t x₀ : ℝ) - Real.log 2) =
      (m : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 +
        ∑ t ∈ Finset.range L, (1 / 3 : ℝ) / (iterShortcut t x₀ : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, hm_eq]
    ring
  linarith

/-- Logarithmic defect cap along `L` forward steps from any forward minimum `x₀ ≥ 3`:
`L * log 2 - m * log 3 ≤ L / (3 * x₀)`. -/
theorem forward_min_log_cap {x₀ : ℕ} (hx : 3 ≤ x₀)
    (hmin : ∀ t : ℕ, x₀ ≤ iterShortcut t x₀) (L : ℕ) :
    (L : ℝ) * Real.log 2 -
        (onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1)) : ℝ) * Real.log 3 ≤
      (L : ℝ) / (3 * (x₀ : ℝ)) :=
  finite_prefix_min_log_cap hx (fun t _ => hmin t)

/-- Unconditional Wu `κ = 9` forward ballot-cone theorem (`0` premises): every forward minimum
`x₀ ≥ 3` obeys the strict forward ballot cone up to `C₉ * L^10 < 3 * x₀`. -/
theorem forward_min_obeys_strict_ballot_cone_of_wu_kappa9 :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ x₀ : ℕ, 3 ≤ x₀ → (∀ t : ℕ, x₀ ≤ iterShortcut t x₀) →
        ObeysStrictForwardBallotCone C₉ x₀ := by
  obtain ⟨C₉, hmeas9⟩ := linear_form_two_log_kappa9_unconditional
  refine ⟨C₉, hmeas9.2.1, fun x₀ hx hmin L hL1 hbig => ?_⟩
  set m := onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1))
  have hm_le : m ≤ L := onesTotal_parity_le x₀ L
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hC9_pos : 0 < C₉ := hmeas9.2.1
  have hlf := hmeas9.2.2 L m hL1 hm_le
  have hgap := forward_min_log_cap hx hmin L
  by_contra hnot
  rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
  · have hev : (2 ^ L) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    have hodd : (3 ^ m) % 2 = 1 := three_pow_mod_two m
    omega
  · have h3_lt_2 : (3 : ℝ) ^ m < (2 : ℝ) ^ L := by exact_mod_cast hlt
    have hlin_pos : 0 < (L : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
      have hl := Real.log_lt_log (by positivity) h3_lt_2
      rw [Real.log_pow, Real.log_pow] at hl
      linarith
    rw [abs_of_pos hlin_pos] at hlf
    have hmul : 1 ≤ ((L : ℝ) / (3 * (x₀ : ℝ))) * (C₉ * (L : ℝ) ^ (9 : ℝ)) :=
      hlf.trans (mul_le_mul_of_nonneg_right hgap (by positivity))
    have hrew : ((L : ℝ) / (3 * (x₀ : ℝ))) * (C₉ * (L : ℝ) ^ (9 : ℝ)) =
        (C₉ * (L : ℝ) ^ (10 : ℕ)) / (3 * (x₀ : ℝ)) := by
      have hLp : (L : ℝ) * (L : ℝ) ^ (9 : ℝ) = (L : ℝ) ^ (10 : ℕ) := by
        rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      calc ((L : ℝ) / (3 * (x₀ : ℝ))) * (C₉ * (L : ℝ) ^ (9 : ℝ))
          = C₉ * ((L : ℝ) * (L : ℝ) ^ (9 : ℝ)) / (3 * (x₀ : ℝ)) := by ring
        _ = (C₉ * (L : ℝ) ^ (10 : ℕ)) / (3 * (x₀ : ℝ)) := by rw [hLp]
    have hx_pos : (0 : ℝ) < 3 * (x₀ : ℝ) := by positivity
    rw [hrew, one_le_div hx_pos] at hmul
    linarith

/-- If every integer `x₀ ≥ X₀` fails `ObeysStrictForwardBallotCone C₉`, then every integer
`x₀ ≥ max 3 X₀` drops strictly below itself in finitely many shortcut steps. -/
theorem ballot_cone_extinction_implies_finite_stopping_time_above
    {C₉ : ℝ}
    (hwu : ∀ x₀ : ℕ, 3 ≤ x₀ → (∀ t : ℕ, x₀ ≤ iterShortcut t x₀) →
      ObeysStrictForwardBallotCone C₉ x₀)
    {X₀ : ℕ} (hext : ∀ x₀ : ℕ, X₀ ≤ x₀ → ¬ ObeysStrictForwardBallotCone C₉ x₀)
    {x₀ : ℕ} (hx : max 3 X₀ ≤ x₀) :
    ∃ t : ℕ, iterShortcut t x₀ < x₀ := by
  by_contra hnot
  push Not at hnot
  exact hext x₀ (le_trans (le_max_right 3 X₀) hx)
    (hwu x₀ (le_trans (le_max_left 3 X₀) hx) hnot)

/-- Ballot-cone extinction above `X₀` rules out all divergent `iterShortcut` orbits (`Tier 3C Stage 2`). -/
theorem ballot_cone_extinction_implies_no_divergent_shortcut_orbits
    {C₉ : ℝ}
    (hwu : ∀ x₀ : ℕ, 3 ≤ x₀ → (∀ t : ℕ, x₀ ≤ iterShortcut t x₀) →
      ObeysStrictForwardBallotCone C₉ x₀)
    {X₀ : ℕ} (hext : ∀ x₀ : ℕ, X₀ ≤ x₀ → ¬ ObeysStrictForwardBallotCone C₉ x₀)
    {n : ℕ} (_hn : 1 ≤ n) :
    ¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop := by
  intro hdiv
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hdiv (max 3 X₀))
  classical
  let P : ℕ → Prop := fun y => ∃ t : ℕ, N ≤ t ∧ iterShortcut t n = y
  have hne : ∃ y : ℕ, P y := ⟨iterShortcut N n, N, le_rfl, rfl⟩
  let x₀ := Nat.find hne
  obtain ⟨t₀, ht₀, hx₀_eq⟩ := Nat.find_spec hne
  have hx₀_ge : max 3 X₀ ≤ x₀ := by
    dsimp only [x₀]
    rw [← hx₀_eq]
    exact hN t₀ ht₀
  have hx₀_min : ∀ t : ℕ, x₀ ≤ iterShortcut t x₀ := by
    intro t
    apply Nat.find_min' hne
    refine ⟨t₀ + t, by omega, ?_⟩
    dsimp only [x₀]
    rw [iterShortcut_add, hx₀_eq]
  obtain ⟨t₁, ht₁⟩ := ballot_cone_extinction_implies_finite_stopping_time_above hwu hext hx₀_ge
  exact absurd (hx₀_min t₁) (not_le_of_gt ht₁)

/-- Ballot-cone extinction above `X₀` rules out every positive `iterShortcut` cycle with `max 3 X₀ ≤ x_min`. -/
theorem ballot_cone_extinction_implies_no_large_shortcut_cycles
    {C₉ : ℝ}
    (hwu : ∀ x₀ : ℕ, 3 ≤ x₀ → (∀ t : ℕ, x₀ ≤ iterShortcut t x₀) →
      ObeysStrictForwardBallotCone C₉ x₀)
    {X₀ : ℕ} (hext : ∀ x₀ : ℕ, X₀ ≤ x₀ → ¬ ObeysStrictForwardBallotCone C₉ x₀)
    {S x_min : ℕ} (_hS : 1 ≤ S) (hx : max 3 X₀ ≤ x_min)
    (_hcyc : iterShortcut S x_min = x_min)
    (hmin : ∀ t : ℕ, x_min ≤ iterShortcut t x_min) : False := by
  obtain ⟨t, ht⟩ := ballot_cone_extinction_implies_finite_stopping_time_above hwu hext hx
  exact absurd (hmin t) (not_le_of_gt ht)

/-- Combining ballot-cone extinction above `X₀` with finite stopping-time verification below `X₀`
implies every positive integer reaches `1` under `iterShortcut`. -/
theorem ballot_cone_extinction_and_finite_box_implies_all_reach_one_shortcut
    {C₉ : ℝ}
    (hwu : ∀ x₀ : ℕ, 3 ≤ x₀ → (∀ t : ℕ, x₀ ≤ iterShortcut t x₀) →
      ObeysStrictForwardBallotCone C₉ x₀)
    {X₀ : ℕ} (hext : ∀ x₀ : ℕ, X₀ ≤ x₀ → ¬ ObeysStrictForwardBallotCone C₉ x₀)
    (hbox : ∀ x : ℕ, 2 ≤ x → x < X₀ → ∃ t : ℕ, iterShortcut t x < x)
    {n : ℕ} (hn : 1 ≤ n) : ∃ t : ℕ, iterShortcut t n = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases eq_or_lt_of_le hn with rfl | hn_gt1
      · exact ⟨0, rfl⟩
      · have hn2 : 2 ≤ n := hn_gt1
        rcases eq_or_lt_of_le hn2 with rfl | hn_gt2
        · exact ⟨1, by simp [iterShortcut, shortcutStep]⟩
        · have hdrop : ∃ t₁ : ℕ, iterShortcut t₁ n < n := by
            by_cases hlt : n < X₀
            · exact hbox n (by omega) hlt
            · exact ballot_cone_extinction_implies_finite_stopping_time_above hwu hext (by omega)
          obtain ⟨t₁, ht₁⟩ := hdrop
          have hm1 : 1 ≤ iterShortcut t₁ n := iterShortcut_pos hn t₁
          obtain ⟨t₂, ht₂⟩ := ih (iterShortcut t₁ n) ht₁ hm1
          refine ⟨t₁ + t₂, ?_⟩
          rw [iterShortcut_add, ht₂]

/-- **Principal Declaration `#550` (Unified Ballot-Cone Reduction of Tier 3A & Tier 3C):**
Unconditionally (`0` extra assumptions, independent of `abc`, OAI `382`, `Seam2A`, and `Seam2B`),
there exists `C₉ > 0` such that asymptotic extinction of strict forward ballot-cone minima above
`X₀` eliminates all divergent `iterShortcut` orbits, all cycles with `max 3 X₀ ≤ x_min`, and
(paired with finite stopping-time checks below `X₀`) proves every positive integer reaches `1`. -/
theorem unconditional_unified_ballot_cone_collatz_reduction :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ X₀ : ℕ, (∀ x₀ : ℕ, X₀ ≤ x₀ → ¬ ObeysStrictForwardBallotCone C₉ x₀) →
        (∀ n : ℕ, 1 ≤ n → ¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop) ∧
        (∀ S x_min : ℕ, 1 ≤ S → max 3 X₀ ≤ x_min →
          iterShortcut S x_min = x_min → (∀ t : ℕ, x_min ≤ iterShortcut t x_min) → False) ∧
        ((∀ x : ℕ, 2 ≤ x → x < X₀ → ∃ t : ℕ, iterShortcut t x < x) →
          ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, iterShortcut t n = 1) := by
  obtain ⟨C₉, hC9_pos, hwu⟩ := forward_min_obeys_strict_ballot_cone_of_wu_kappa9
  refine ⟨C₉, hC9_pos, fun X₀ hext => ⟨?_, ?_, ?_⟩⟩
  · intro n hn
    exact ballot_cone_extinction_implies_no_divergent_shortcut_orbits hwu hext hn
  · intro S x_min hS hx hcyc hmin
    exact ballot_cone_extinction_implies_no_large_shortcut_cycles hwu hext hS hx hcyc hmin
  · intro hbox n hn
    exact ballot_cone_extinction_and_finite_box_implies_all_reach_one_shortcut hwu hext hbox hn

end CollatzAnalytic.UnifiedBallotConeCollatzReductionCore

-- APAF Bioinformatics | UnifiedBallotConeCollatzReductionCore.lean | Approved | 2026-12-17
