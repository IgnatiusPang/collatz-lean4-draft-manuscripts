/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LogDensityTreePackingAndCarryLockCore

/-!
# Abelian Summation by Parts & `DE-0122` Subcritical Saturation (`Track 52C` Part 1)

Establishes the exact bridge between natural-density reach counts `seedReachCount S n` and
logarithmic harmonic sums `logHarmonicSum S X`:

1. **`abelian_summation_by_parts_logHarmonic_eq`:** Exact identity for every `S : ℕ → Prop` and
   `1 ≤ X`: `logHarmonicSum S X = seedReachCount S X / X + ∑_{n=1}^{X-1} seedReachCount S n / (n (n + 1))`.
2. **`cesaro_linear_counting_implies_logHarmonic_lower_bound`:** Lower bound
   `c * log ((X + 1) / (X₀ + 1)) ≤ logHarmonicSum S X` whenever `seedReachCount S n ≥ c * n` on `[X₀, X]`.
3. **`de0122_subcritical_abelian_sbp_saturation`:** Formalises why subcritical growth
   `seedReachCount S n ≤ C * n ^ α` (`0 < α < 1`) saturates `logHarmonicSum S X ≤ C * (2 + 1 / (1 - α))`,
   failing to keep pace with `log X`.
-/

namespace CollatzAnalytic.AbelianSummationByPartsAndSubcriticalSaturationBase

open scoped BigOperators Classical
open Real
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore

/-! ## 1. Exact Abelian Summation-by-Parts Identity & Lower-Bound Transfer -/

private lemma icc_one_succ (X : ℕ) :
    Finset.Icc 1 (X + 1) = insert (X + 1) (Finset.Icc 1 X) := by
  ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma logHarmonicSum_succ (S : ℕ → Prop) (X : ℕ) :
    logHarmonicSum S (X + 1) =
      logHarmonicSum S X + (if S (X + 1) then (1 : ℝ) / ((X : ℝ) + 1) else 0) := by
  classical
  unfold logHarmonicSum
  rw [icc_one_succ, Finset.filter_insert]
  by_cases hS : S (X + 1)
  · have hnot : X + 1 ∉ (Finset.Icc 1 X).filter S := by simp
    simp [hS, Finset.sum_insert hnot, Nat.cast_add]; ring
  · simp [hS]

private lemma seedReachCount_succ (S : ℕ → Prop) (X : ℕ) :
    (seedReachCount S (X + 1) : ℝ) =
      (seedReachCount S X : ℝ) + (if S (X + 1) then (1 : ℝ) else 0) := by
  classical
  unfold seedReachCount
  rw [icc_one_succ, Finset.filter_insert]
  by_cases hS : S (X + 1)
  · have hnot : X + 1 ∉ (Finset.Icc 1 X).filter S := by simp
    simp [hS, Finset.card_insert_of_notMem hnot, Nat.cast_add]
  · simp [hS]

/-- **Abelian Summation by Parts for `logHarmonicSum` (`Track 52C`):**
Exact identity `∑_{n ≤ X, S n} 1 / n = A(X) / X + ∑_{n=1}^{X-1} A(n) * (1 / n - 1 / (n + 1))` for `1 ≤ X`. -/
theorem abelian_summation_by_parts_logHarmonic_eq (S : ℕ → Prop) :
    ∀ X : ℕ, 1 ≤ X →
      logHarmonicSum S X = (seedReachCount S X : ℝ) / (X : ℝ) +
        ∑ n ∈ Finset.Icc 1 (X - 1), (seedReachCount S n : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))
  | 0, h => by omega
  | 1, _ => by
      classical
      have hIcc : Finset.Icc 1 1 = {1} := by ext n; simp
      unfold logHarmonicSum seedReachCount
      rw [show (1 - 1 : ℕ) = 0 by rfl, Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty, hIcc,
        Finset.filter_singleton]
      by_cases hS : S 1 <;> simp [hS]
  | k + 2, _ => by
      have hk1 : 1 ≤ k + 1 := by omega
      have ih := abelian_summation_by_parts_logHarmonic_eq S (k + 1) hk1
      rw [show k + 1 - 1 = k by omega] at ih
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := icc_one_succ k
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [logHarmonicSum_succ, ih, show k + 2 - 1 = k + 1 by omega, hIcc, Finset.sum_insert hnot]
      conv_rhs => rw [seedReachCount_succ S (k + 1)]
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
      have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      by_cases hS : S (k + 2) <;> simp only [hS, ↓reduceIte] <;> field_simp [hk_pos.ne', hk2_pos.ne'] <;> ring

private lemma telescope_log_Icc (X₀ : ℕ) (hX₀ : 1 ≤ X₀) :
    ∀ X : ℕ, X₀ ≤ X →
      ∑ n ∈ Finset.Icc X₀ (X - 1), (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) =
        Real.log ((X : ℝ) + 1) - Real.log ((X₀ : ℝ) + 1) := by
  intro X
  induction X with
  | zero => intro h; omega
  | succ k ih =>
      intro hk
      by_cases hEq : k + 1 = X₀
      · rw [hEq, Finset.Icc_eq_empty (by omega : ¬ (X₀ ≤ X₀ - 1)), Finset.sum_empty, sub_self]
      · have hk_ge : X₀ ≤ k := by omega
        have hk1 : 1 ≤ k := by omega
        have hIcc : Finset.Icc X₀ k = insert k (Finset.Icc X₀ (k - 1)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k ∉ Finset.Icc X₀ (k - 1) := by simp; omega
        rw [show k + 1 - 1 = k by omega, hIcc, Finset.sum_insert hnot, ih hk_ge]
        push_cast; rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]; ring

/-- **Cesàro Linear Counting Implies Log-Harmonic Lower Bound (`Track 52C`):**
If `seedReachCount S n ≥ c * n` across `n ∈ [X₀, X]` (`c > 0`, `1 ≤ X₀ ≤ X`), then summation by
parts transfers it into `c * log ((X + 1) / (X₀ + 1)) ≤ logHarmonicSum S X`. -/
theorem cesaro_linear_counting_implies_logHarmonic_lower_bound
    (S : ℕ → Prop) {c : ℝ} (hc : 0 < c) {X₀ X : ℕ} (hX0 : 1 ≤ X₀) (hX : X₀ ≤ X)
    (hbd : ∀ n ∈ Finset.Icc X₀ X, c * (n : ℝ) ≤ (seedReachCount S n : ℝ)) :
    c * Real.log (((X : ℝ) + 1) / ((X₀ : ℝ) + 1)) ≤ logHarmonicSum S X := by
  have hX1 : 1 ≤ X := hX0.trans hX
  rw [abelian_summation_by_parts_logHarmonic_eq S X hX1]
  have hterm_nn : ∀ n ∈ Finset.Icc 1 (X - 1),
      0 ≤ (seedReachCount S n : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := fun n hn => by
    have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hdiff : 0 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := sub_nonneg.mpr (one_div_le_one_div_of_le hn1 (by linarith))
    exact mul_nonneg (Nat.cast_nonneg _) hdiff
  have hsub_icc : Finset.Icc X₀ (X - 1) ⊆ Finset.Icc 1 (X - 1) := fun n hn => by
    rw [Finset.mem_Icc] at hn ⊢; omega
  have hsum_sub : ∑ n ∈ Finset.Icc X₀ (X - 1), (seedReachCount S n : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) ≤
      ∑ n ∈ Finset.Icc 1 (X - 1), (seedReachCount S n : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun n hn _ => hterm_nn n hn
  have hsum_ge : c * ∑ n ∈ Finset.Icc X₀ (X - 1), (1 / ((n : ℝ) + 1)) ≤
      ∑ n ∈ Finset.Icc X₀ (X - 1), (seedReachCount S n : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn' := Finset.mem_Icc.mp hn
    have hn_mem : n ∈ Finset.Icc X₀ X := Finset.mem_Icc.mpr ⟨hn'.1, by omega⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiff_eq : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
    have hmul := mul_le_mul_of_nonneg_right (hbd n hn_mem) (by rw [hdiff_eq]; positivity : 0 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1))
    calc c * (1 / ((n : ℝ) + 1)) = (c * (n : ℝ)) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
          rw [hdiff_eq]; field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
      _ ≤ _ := hmul
  have hlog_step : ∀ n ∈ Finset.Icc X₀ (X - 1),
      Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := fun n hn => by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤ ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have h2 : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
    linarith
  have hlog_eq : Real.log (((X : ℝ) + 1) / ((X₀ : ℝ) + 1)) =
      ∑ n ∈ Finset.Icc X₀ (X - 1), (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) := by
    rw [telescope_log_Icc X₀ hX0 X hX, Real.log_div (by positivity) (by positivity)]
  have hbd_nn : 0 ≤ (seedReachCount S X : ℝ) / (X : ℝ) := by positivity
  calc c * Real.log (((X : ℝ) + 1) / ((X₀ : ℝ) + 1))
      = c * ∑ n ∈ Finset.Icc X₀ (X - 1), (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) := by rw [hlog_eq]
    _ ≤ c * ∑ n ∈ Finset.Icc X₀ (X - 1), (1 / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlog_step) hc.le
    _ ≤ ∑ n ∈ Finset.Icc X₀ (X - 1), (seedReachCount S n : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := hsum_ge
    _ ≤ (seedReachCount S X : ℝ) / (X : ℝ) +
          ∑ n ∈ Finset.Icc 1 (X - 1), (seedReachCount S n : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
        linarith [hsum_sub, hbd_nn]

/-! ## 2. `DE-0122` Subcritical Power-Bound Saturation (`O(X^α)`, `0 < α < 1`) -/

private lemma telescope_rpow_Icc (γ : ℝ) :
    ∀ X : ℕ, 2 ≤ X →
      ∑ n ∈ Finset.Icc 2 (X - 1), (((n : ℝ) - 1) ^ γ - (n : ℝ) ^ γ) =
        (1 : ℝ) - (((X : ℝ) - 1) ^ γ) := by
  intro X hX2
  induction X with
  | zero => omega
  | succ k ih =>
      by_cases hk2 : k = 1
      · subst hk2
        rw [show (1 + 1 - 1 : ℕ) = 1 by rfl, Finset.Icc_eq_empty (by omega : ¬ (2 ≤ 1)), Finset.sum_empty]
        rw [show ((1 + 1 : ℕ) : ℝ) - 1 = 1 by norm_num, Real.one_rpow, sub_self]
      · have hk_ge : 2 ≤ k := by omega
        have hIcc : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k ∉ Finset.Icc 2 (k - 1) := by simp; omega
        rw [show k + 1 - 1 = k by omega, hIcc, Finset.sum_insert hnot, ih hk_ge]
        push_cast; rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring]; ring

/-- **`DE-0122` Subcritical Power-Bound Saturation (`Track 52C`):**
If `seedReachCount S n ≤ C * n ^ α` (`0 < α < 1`, `C > 0`) for all `n ≥ 1`, then Abelian summation
by parts saturates the logarithmic harmonic sum `logHarmonicSum S X ≤ C * (2 + 1 / (1 - α))`
uniformly for all `X ≥ 1` (preventing logarithmic `log X` growth). -/
theorem de0122_subcritical_abelian_sbp_saturation
    (S : ℕ → Prop) {α C : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) (hC : 0 < C)
    (hub : ∀ n : ℕ, 1 ≤ n → (seedReachCount S n : ℝ) ≤ C * (n : ℝ) ^ α) :
    ∀ X : ℕ, 1 ≤ X → logHarmonicSum S X ≤ C * (2 + 1 / (1 - α)) := by
  intro X hX1
  rw [abelian_summation_by_parts_logHarmonic_eq S X hX1]
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hbd_top : (seedReachCount S X : ℝ) / (X : ℝ) ≤ C := by
    have hpow : (X : ℝ) ^ α ≤ (X : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX_ge1 hα1.le
    calc (seedReachCount S X : ℝ) / (X : ℝ) ≤ (C * (X : ℝ) ^ α) / (X : ℝ) :=
          div_le_div_of_nonneg_right (hub X hX1) hX_pos.le
      _ ≤ (C * (X : ℝ)) / (X : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) hX_pos.le
      _ = C := by field_simp [hX_pos.ne']
  by_cases hX_lt3 : X < 3
  · interval_cases X
    · rw [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty]
      have hnon : 0 ≤ C * (1 + 1 / (1 - α)) := by positivity
      linarith
    · have hIcc : Finset.Icc 1 1 = {1} := by ext n; simp
      rw [show (2 - 1 : ℕ) = 1 by rfl, hIcc, Finset.sum_singleton]
      have h1_le : (seedReachCount S 1 : ℝ) * (1 / ((1 : ℕ) : ℝ) - 1 / (((1 : ℕ) : ℝ) + 1)) ≤ C / 2 := by
        have hu1 := hub 1 le_rfl; rw [Nat.cast_one, Real.one_rpow, mul_one] at hu1
        norm_num at hu1 ⊢; linarith
      have hnon : 0 ≤ C / (1 - α) := by positivity
      have hrhs : C * (2 + 1 / (1 - α)) = C + C + C / (1 - α) := by ring
      linarith
  · have hX3 : 3 ≤ X := by omega
    have hIcc1 : Finset.Icc 1 (X - 1) = insert 1 (Finset.Icc 2 (X - 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : 1 ∉ Finset.Icc 2 (X - 1) := by simp
    rw [hIcc1, Finset.sum_insert hnot1]
    have hn1_le : (seedReachCount S 1 : ℝ) * (1 / ((1 : ℕ) : ℝ) - 1 / (((1 : ℕ) : ℝ) + 1)) ≤ C / 2 := by
      have hu1 := hub 1 le_rfl; rw [Nat.cast_one, Real.one_rpow, mul_one] at hu1
      norm_num at hu1 ⊢; linarith
    have hstep_mvt : ∀ n ∈ Finset.Icc 2 (X - 1),
        (seedReachCount S n : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) ≤
          (C / (1 - α)) * (((n : ℝ) - 1) ^ (α - 1) - (n : ℝ) ^ (α - 1)) := fun n hn => by
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have h2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      let f : ℝ → ℝ := fun t => -(1 / (1 - α)) * t ^ (α - 1)
      have hf_deriv : ∀ t ∈ Set.Icc ((n : ℝ) - 1) (n : ℝ), HasDerivAt f (t ^ (α - 2)) t := fun t ht => by
        have ht_pos : 0 < t := lt_of_lt_of_le hnm1_pos ht.1
        have hd := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl ht_pos.ne')).const_mul (-(1 / (1 - α)))
        have hval_eq : -(1 / (1 - α)) * ((α - 1) * t ^ (α - 1 - 1)) = t ^ (α - 2) := by
          rw [show α - 1 - 1 = α - 2 by ring]; field_simp [h1α_pos.ne']; ring
        rw [hval_eq] at hd; exact hd
      have hf_cont : ContinuousOn f (Set.Icc ((n : ℝ) - 1) (n : ℝ)) := fun t ht =>
        (hf_deriv t ht).continuousAt.continuousWithinAt
      have hf_diff : ∀ t ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ), HasDerivAt f (t ^ (α - 2)) t := fun t ht =>
        hf_deriv t ⟨ht.1.le, ht.2.le⟩
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f (fun t => t ^ (α - 2))
        (by linarith : (n : ℝ) - 1 < (n : ℝ)) hf_cont hf_diff
      have hξ_pos : 0 < ξ := lt_trans hnm1_pos hξ_mem.1
      have hslope_eq : (f (n : ℝ) - f ((n : ℝ) - 1)) / ((n : ℝ) - ((n : ℝ) - 1)) =
          (1 / (1 - α)) * (((n : ℝ) - 1) ^ (α - 1) - (n : ℝ) ^ (α - 1)) := by
        dsimp only [f]; rw [show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, div_one]; ring
      have hn2_le_ξ : (n : ℝ) ^ (α - 2) ≤ ξ ^ (α - 2) :=
        Real.rpow_le_rpow_of_nonpos hξ_pos hξ_mem.2.le (by linarith : α - 2 ≤ 0)
      have hfrac_le : (n : ℝ) ^ α * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (n : ℝ) ^ (α - 2) := by
        have hdiff_eq : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
          field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
        have hdiv_le : (n : ℝ) ^ α / ((n : ℝ) * ((n : ℝ) + 1)) ≤ (n : ℝ) ^ α / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le α) (by positivity) (by nlinarith)
        have hrpow_sub : (n : ℝ) ^ α / (n : ℝ) ^ 2 = (n : ℝ) ^ (α - 2) := by
          rw [show (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hn_pos]
        calc (n : ℝ) ^ α * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) = (n : ℝ) ^ α / ((n : ℝ) * ((n : ℝ) + 1)) := by rw [hdiff_eq]; ring
          _ ≤ (n : ℝ) ^ α / (n : ℝ) ^ 2 := hdiv_le
          _ = (n : ℝ) ^ (α - 2) := hrpow_sub
      have hdiff_pos : 0 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hn_pos (by linarith))
      calc (seedReachCount S n : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))
          ≤ (C * (n : ℝ) ^ α) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (hub n (by omega)) hdiff_pos
        _ = C * ((n : ℝ) ^ α * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))) := by ring
        _ ≤ C * (n : ℝ) ^ (α - 2) := mul_le_mul_of_nonneg_left hfrac_le hC.le
        _ ≤ C * ((1 / (1 - α)) * (((n : ℝ) - 1) ^ (α - 1) - (n : ℝ) ^ (α - 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ hC.le
            linarith [hn2_le_ξ, hξ_eq, hslope_eq]
        _ = (C / (1 - α)) * (((n : ℝ) - 1) ^ (α - 1) - (n : ℝ) ^ (α - 1)) := by ring
    have hsum_le : ∑ n ∈ Finset.Icc 2 (X - 1), (seedReachCount S n : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) ≤
        C / (1 - α) := calc
      _ ≤ ∑ n ∈ Finset.Icc 2 (X - 1), (C / (1 - α)) * (((n : ℝ) - 1) ^ (α - 1) - (n : ℝ) ^ (α - 1)) :=
          Finset.sum_le_sum hstep_mvt
      _ = (C / (1 - α)) * ∑ n ∈ Finset.Icc 2 (X - 1), (((n : ℝ) - 1) ^ (α - 1) - (n : ℝ) ^ (α - 1)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (C / (1 - α)) * (1 - ((X : ℝ) - 1) ^ (α - 1)) := by rw [telescope_rpow_Icc (α - 1) X (by omega)]
      _ ≤ (C / (1 - α)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hnn : 0 ≤ ((X : ℝ) - 1) ^ (α - 1) := Real.rpow_nonneg (by exact_mod_cast (by omega : 0 ≤ X - 1)) _
          linarith
      _ = C / (1 - α) := mul_one _
    have heq_rhs : C * (2 + 1 / (1 - α)) = C + C + C / (1 - α) := by ring
    linarith

end CollatzAnalytic.AbelianSummationByPartsAndSubcriticalSaturationBase

-- APAF Bioinformatics | AbelianSummationByPartsAndSubcriticalSaturationBase.lean | Approved | 2026-12-14
