/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# `CollatzSynthesis.DensityAndOrbitMin`
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter Topology CollatzLean
noncomputable section
open Classical

/-- Harmonic-weighted indicator sum `∑_{n=1}^N 1_{P(n)} / n` over `ℚ`. -/
def logWeight (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℚ :=
  ∑ i ∈ Finset.range N, if P (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0

/-- Natural counting function `∑_{n=1}^N 1_{P(n)}` over `ℕ`. -/
def natCount (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, if P (i + 1) then 1 else 0

@[simp]
theorem natCount_zero (P : ℕ → Prop) [DecidablePred P] : natCount P 0 = 0 := by
  simp [natCount]

theorem natCount_compl_add (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    natCount P N + natCount (fun n => ¬ P n) N = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [natCount, Finset.sum_range_succ] at ih ⊢
    by_cases h : P (N + 1)
    · simp only [h, not_true_eq_false, ↓reduceIte]; omega
    · simp only [h, not_false_eq_true, ↓reduceIte]; omega

/-- Total logarithmic weight on `[1, N]` equals `harmonic N`. -/
@[simp]
theorem logWeight_true (N : ℕ) : logWeight (fun _ => True) N = harmonic N := by
  induction N with
  | zero =>
    simp [logWeight, harmonic_zero]
  | succ N ih =>
    simp only [logWeight, Finset.sum_range_succ, ↓reduceIte, harmonic_succ]
    simp only [logWeight, ↓reduceIte] at ih
    rw [ih]

theorem logWeight_nonneg (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : 0 ≤ logWeight P N := by
  unfold logWeight
  refine Finset.sum_nonneg ?_
  intro i _
  by_cases h : P (i + 1)
  · simp only [h, ↓reduceIte]; positivity
  · simp only [h, ↓reduceIte]; positivity

theorem logWeight_le_harmonic (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    logWeight P N ≤ harmonic N := by
  rw [← logWeight_true N]
  unfold logWeight
  refine Finset.sum_le_sum ?_
  intro i _
  by_cases h : P (i + 1)
  · simp only [h, ↓reduceIte]; exact le_rfl
  · simp only [h, ↓reduceIte]; positivity

theorem harmonic_pos_of_pos {N : ℕ} (hN : 1 ≤ N) : 0 < harmonic N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [harmonic_succ, harmonic_zero]
      norm_num
    · rw [harmonic_succ]
      have h1 := ih hn
      positivity

/-- Divergence of the harmonic series `(harmonic N : ℝ) → +∞` via `log N ≤ harmonic N`. -/
theorem tendsto_harmonic_atTop :
    Filter.Tendsto (fun N : ℕ => (harmonic N : ℝ)) Filter.atTop Filter.atTop := by
  have hlog : ∀ N : ℕ, Real.log (N : ℝ) ≤ (harmonic N : ℝ) := by
    intro N
    have h := log_le_harmonic_floor (N : ℝ) (Nat.cast_nonneg N)
    simpa [Nat.floor_natCast] using h
  have hnat : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨Nat.ceil b, fun n hn =>
      le_trans (Nat.le_ceil b) (by exact_mod_cast hn)⟩
  exact Filter.tendsto_atTop_mono hlog (Real.tendsto_log_atTop.comp hnat)

/-- Predicate `P : ℕ → Prop` has asymptotic natural density `0`. -/
def HasNatDensityZero (P : ℕ → Prop) [DecidablePred P] : Prop :=
  Filter.Tendsto (fun N : ℕ => (natCount P N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)

/-- Predicate `P : ℕ → Prop` has asymptotic natural density `1`. -/
def HasNatDensityOne (P : ℕ → Prop) [DecidablePred P] : Prop :=
  Filter.Tendsto (fun N : ℕ => (natCount P N : ℝ) / (N : ℝ)) Filter.atTop (nhds 1)

/-- Tao's (2019) Logarithmic-Density Almost-Bounded Orbits Statement:
    for every function `f(n) → +∞`, the set `{n ≥ 1 : inf_k T^k(n) > f(n)}` has
    asymptotic logarithmic density `0`. -/
def TaoAlmostBoundedOrbits : Prop :=
  ∀ f : ℕ → ℕ, Filter.Tendsto f Filter.atTop Filter.atTop →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (logWeight (fun n => ¬ ∃ k, iterCollatz k n ≤ f n) N : ℝ) ≤ ε * (harmonic N : ℝ)

/-- Minimal value attained along the Collatz orbit of `n`: `Col_min(n) = inf_k T^k(n)`. -/
noncomputable def collatzMin (n : ℕ) : ℕ :=
  sInf { m : ℕ | ∃ k : ℕ, iterCollatz k n = m }

theorem collatzMin_attained (n : ℕ) : ∃ k : ℕ, iterCollatz k n = collatzMin n := by
  have hne : ({ m : ℕ | ∃ k : ℕ, iterCollatz k n = m }).Nonempty :=
    ⟨iterCollatz 0 n, 0, rfl⟩
  exact Nat.sInf_mem hne

theorem collatzMin_le_iter (k n : ℕ) : collatzMin n ≤ iterCollatz k n :=
  Nat.sInf_le ⟨k, rfl⟩

theorem collatzMin_lt_real_iff (n : ℕ) (r : ℝ) :
    (collatzMin n : ℝ) < r ↔ ∃ k : ℕ, (iterCollatz k n : ℝ) < r := by
  constructor
  · intro hlt
    obtain ⟨k, hk⟩ := collatzMin_attained n
    exact ⟨k, by simpa [hk] using hlt⟩
  · rintro ⟨k, hk⟩
    have hle : (collatzMin n : ℝ) ≤ (iterCollatz k n : ℝ) := by
      exact_mod_cast collatzMin_le_iter k n
    exact lt_of_le_of_lt hle hk

end
end CollatzSynthesis

/- APAF Bioinformatics | DensityAndOrbitMin.lean | Approved | 2026-12-07 -/
