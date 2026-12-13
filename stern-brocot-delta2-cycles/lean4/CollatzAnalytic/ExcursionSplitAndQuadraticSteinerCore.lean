/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore

/-!
# Excursion-Split & Quadratic Taylor Affine Steiner-`κ = 9` Bounds

Formalises Track 36C on top of `SyracuseSpineKirchhoffAndAffineSteinerCore`:

1. **Quadratic Taylor Log Bracket (`quadratic_taylor_log_one_add_bounds`):**
   `u - u^2 / 2 ≤ Real.log (1 + u) ≤ u - u^2 / (2 * (1 + u))` for every `0 ≤ u`.
2. **Excursion-Split & Quadratic-Deficit Affine Cycle Ceilings
   (`excursion_split_and_quadratic_affine_steiner_bounds`):**
   For any primitive scale-matched `3x + c` cycle (`c < x_t` everywhere, attaining `x_min` and
   `x_max`) with log-drift `δ = P * log 2 - m * log 3`:
   - `3 * x_min * x_max * δ ≤ c * ((m - 1) * x_max + x_min)`,
   - `δ ≤ (m * c) / (3 * x_min) - (m * c^2) / (2 * (3 * x_max + c)^2)`,
   - `∑ t, (c / (3 * x_t)) - (m * c^2) / (18 * x_min^2) ≤ δ`, and
   - Joint `(x_min, x_max)` `TwoLogWuPadeKappa9` cycle cap
     `3 * x_min * x_max ≤ C₉ * c * ((m - 1) * x_max + x_min) * P^9`.
-/

namespace CollatzAnalytic.ExcursionSplitAndQuadraticSteinerCore

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore

/-! ## 1. Quadratic Taylor Logarithm Bounds on `[0, ∞)` -/

private lemma qstein_log_lower_bound {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hcont : ContinuousOn f (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ ((continuous_id.sub ((continuous_pow 2).div_const 2)).continuousOn)
    refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn ?_
    intro t ht
    exact (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (Set.mem_Ici.mp ht)).ne'
  have hhas : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt f ((1 + t)⁻¹ - (1 - t)) t := fun t ht => by
    rw [interior_Ici] at ht
    have ht0 : (0 : ℝ) < t := ht
    have hlog : HasDerivAt (fun x => Real.log (1 + x)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log (by linarith : 1 + t ≠ 0)).comp t ((hasDerivAt_id t).const_add 1)
    have hpoly : HasDerivAt (fun x => x - x ^ 2 / 2) (1 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) t :=
      (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
    exact (hlog.sub hpoly).congr_deriv (by norm_num)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht => (hhas t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hhas t ht).deriv]
        rw [interior_Ici] at ht
        have ht0 : (0 : ℝ) < t := ht
        have hpos : (0 : ℝ) < 1 + t := by linarith
        have heq : (1 + t)⁻¹ - (1 - t) = t ^ 2 / (1 + t) := by
          field_simp [hpos.ne']; ring
        rw [heq]; positivity)
  have hle := hmono (by exact (le_rfl : (0 : ℝ) ≤ 0)) hu hu
  simp only [f] at hle
  norm_num at hle
  linarith

private lemma qstein_log_upper_bound {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u ^ 2 / (2 * (1 + u)) := by
  let f : ℝ → ℝ := fun t => (t - t ^ 2 / (2 * (1 + t))) - Real.log (1 + t)
  have hcont : ContinuousOn f (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.sub continuousOn_id ?_
      refine ContinuousOn.div (continuous_pow 2).continuousOn
        ((continuous_const.mul (continuous_const.add continuous_id)).continuousOn) ?_
      intro t ht
      have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
      have hpos : (0 : ℝ) < 2 * (1 + t) := by linarith
      exact hpos.ne'
    · refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn ?_
      intro t ht
      have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
      have hpos : (0 : ℝ) < 1 + t := by linarith
      exact hpos.ne'
  have hhas : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt f (t ^ 2 / (2 * (1 + t) ^ 2)) t := fun t ht => by
    rw [interior_Ici] at ht
    have ht0 : (0 : ℝ) < t := ht
    have hden_ne : 2 * (1 + t) ≠ 0 := by linarith
    have hden_deriv : HasDerivAt (fun x => 2 * (1 + x)) 2 t := by
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).const_mul (2 : ℝ)
    have hdiv : HasDerivAt (fun x => x ^ 2 / (2 * (1 + x)))
        ((((2 : ℕ) : ℝ) * t ^ (2 - 1) * (2 * (1 + t)) - t ^ 2 * 2) / (2 * (1 + t)) ^ 2) t :=
      (hasDerivAt_pow 2 t).div hden_deriv hden_ne
    have hlog : HasDerivAt (fun x => Real.log (1 + x)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log (by linarith : 1 + t ≠ 0)).comp t ((hasDerivAt_id t).const_add 1)
    have hpos1 : (0 : ℝ) < 1 + t := by linarith
    refine (((hasDerivAt_id t).sub hdiv).sub hlog).congr_deriv ?_
    norm_num
    field_simp [hpos1.ne']
    ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht => (hhas t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hhas t ht).deriv]
        rw [interior_Ici] at ht
        have ht0 : (0 : ℝ) < t := ht
        positivity)
  have hle := hmono (by exact (le_rfl : (0 : ℝ) ≤ 0)) hu hu
  simp only [f] at hle
  norm_num at hle
  linarith

/-- Pointwise quadratic Taylor bounds on `log (1 + u)` for every `0 ≤ u`. -/
theorem quadratic_taylor_log_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u - u ^ 2 / (2 * (1 + u)) :=
  ⟨qstein_log_lower_bound hu, qstein_log_upper_bound hu⟩

/-! ## 2. Excursion-Split & Quadratic-Deficit Affine Steiner Bounds (`Track 36C`) -/

private lemma qstein_excursion_split_bound {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (x_min x_max : ℕ) (hc : 1 ≤ c) (hx_min1 : 1 ≤ x_min) (hx : ∀ t : Fin m, c < x t)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c)
    (ht1 : ∃ t₁ : Fin m, x t₁ = x_max) (hbnds : ∀ t : Fin m, x_min ≤ x t ∧ x t ≤ x_max) :
    let P := ∑ t : Fin m, a t
    let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
    3 * (x_min : ℝ) * (x_max : ℝ) * δ ≤
      (c : ℝ) * (((m : ℝ) - 1) * (x_max : ℝ) + (x_min : ℝ)) := by
  intro P δ
  rcases ht1 with ⟨t₁, ht1_eq⟩
  have hid := steiner_log_sum_identity hm x a hc hx hstep
  have hx_pos : ∀ t : Fin m, (0 : ℝ) < (x t : ℝ) := fun t => by
    have := hx t; exact_mod_cast (by omega : 1 ≤ x t)
  have hxmin_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx_min1
  have hxmax_pos : (0 : ℝ) < (x_max : ℝ) := by
    have h2 := hx t₁
    have h3 : 1 ≤ x_max := by rw [← ht1_eq]; omega
    exact_mod_cast h3
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hterm_le : ∀ t : Fin m,
      Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) ≤ (c : ℝ) / (3 * (x t : ℝ)) := fun t => by
    have hu : 0 ≤ (c : ℝ) / (3 * (x t : ℝ)) := by positivity
    have hq := (quadratic_taylor_log_one_add_bounds hu).2
    have hqnn : 0 ≤ ((c : ℝ) / (3 * (x t : ℝ))) ^ 2 / (2 * (1 + (c : ℝ) / (3 * (x t : ℝ)))) := by
      positivity [hx_pos t]
    linarith
  have ht1_le : Real.log (1 + (c : ℝ) / (3 * (x t₁ : ℝ))) ≤ (c : ℝ) / (3 * (x_max : ℝ)) := by
    rw [← ht1_eq]; exact hterm_le t₁
  have hrest_le : ∀ t ∈ Finset.univ.erase t₁,
      Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) ≤ (c : ℝ) / (3 * (x_min : ℝ)) := fun t _ => by
    have hle_min : (x_min : ℝ) ≤ (x t : ℝ) := by exact_mod_cast (hbnds t).1
    have hdiv : (c : ℝ) / (3 * (x t : ℝ)) ≤ (c : ℝ) / (3 * (x_min : ℝ)) :=
      div_le_div_of_nonneg_left hc_pos.le (by positivity) (by linarith)
    exact (hterm_le t).trans hdiv
  have hcard_erase : ((Finset.univ.erase t₁ : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ t₁), Finset.card_fin]
    have hm1 : 1 ≤ m := hm
    rw [Nat.cast_sub hm1, Nat.cast_one]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun t : Fin m => Real.log (1 + (c : ℝ) / (3 * (x t : ℝ)))) (Finset.mem_univ t₁)
  have hδ_le : δ ≤ (c : ℝ) / (3 * (x_max : ℝ)) + ((m : ℝ) - 1) * ((c : ℝ) / (3 * (x_min : ℝ))) := by
    calc δ = ∑ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) := hid
      _ = Real.log (1 + (c : ℝ) / (3 * (x t₁ : ℝ))) +
            ∑ t ∈ Finset.univ.erase t₁, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) := hsplit.symm
      _ ≤ (c : ℝ) / (3 * (x_max : ℝ)) +
            ∑ _t ∈ Finset.univ.erase t₁, (c : ℝ) / (3 * (x_min : ℝ)) :=
          add_le_add ht1_le (Finset.sum_le_sum hrest_le)
      _ = (c : ℝ) / (3 * (x_max : ℝ)) + ((m : ℝ) - 1) * ((c : ℝ) / (3 * (x_min : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
  have hmul : 3 * (x_min : ℝ) * (x_max : ℝ) * δ ≤
      3 * (x_min : ℝ) * (x_max : ℝ) *
        ((c : ℝ) / (3 * (x_max : ℝ)) + ((m : ℝ) - 1) * ((c : ℝ) / (3 * (x_min : ℝ)))) :=
    mul_le_mul_of_nonneg_left hδ_le (by positivity)
  have hid_rhs : 3 * (x_min : ℝ) * (x_max : ℝ) *
        ((c : ℝ) / (3 * (x_max : ℝ)) + ((m : ℝ) - 1) * ((c : ℝ) / (3 * (x_min : ℝ)))) =
      (c : ℝ) * (((m : ℝ) - 1) * (x_max : ℝ) + (x_min : ℝ)) := by
    field_simp [hxmin_pos.ne', hxmax_pos.ne']; ring
  linarith

private lemma qstein_quadratic_deficit_bounds {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (x_min x_max : ℕ) (hc : 1 ≤ c) (hx_min1 : 1 ≤ x_min) (hx : ∀ t : Fin m, c < x t)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c)
    (hbnds : ∀ t : Fin m, x_min ≤ x t ∧ x t ≤ x_max) :
    let P := ∑ t : Fin m, a t
    let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
    δ ≤ ((m : ℝ) * (c : ℝ)) / (3 * (x_min : ℝ)) -
          ((m : ℝ) * (c : ℝ) ^ 2) / (2 * (3 * (x_max : ℝ) + (c : ℝ)) ^ 2) ∧
    (∑ t : Fin m, (c : ℝ) / (3 * (x t : ℝ))) -
          ((m : ℝ) * (c : ℝ) ^ 2) / (18 * (x_min : ℝ) ^ 2) ≤ δ := by
  intro P δ
  have hid := steiner_log_sum_identity hm x a hc hx hstep
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hxmin_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx_min1
  have hxmax_pos : (0 : ℝ) < (x_max : ℝ) := by
    have h1 := (hbnds ⟨0, hm⟩).2; have h2 := hx ⟨0, hm⟩
    have h3 : 1 ≤ x_max := by omega
    exact_mod_cast h3
  have hpt_ub : ∀ t : Fin m,
      Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) ≤
        (c : ℝ) / (3 * (x_min : ℝ)) - (c : ℝ) ^ 2 / (2 * (3 * (x_max : ℝ) + (c : ℝ)) ^ 2) := by
    intro t
    have hxt_pos : (0 : ℝ) < (x t : ℝ) := by have := hx t; exact_mod_cast (by omega : 1 ≤ x t)
    have hu_nn : 0 ≤ (c : ℝ) / (3 * (x t : ℝ)) := by positivity
    have hlog := (quadratic_taylor_log_one_add_bounds hu_nn).2
    have hle_min : (x_min : ℝ) ≤ (x t : ℝ) := by exact_mod_cast (hbnds t).1
    have hle_max : (x t : ℝ) ≤ (x_max : ℝ) := by exact_mod_cast (hbnds t).2
    have h1 : (c : ℝ) / (3 * (x t : ℝ)) ≤ (c : ℝ) / (3 * (x_min : ℝ)) :=
      div_le_div_of_nonneg_left hc_pos.le (by positivity) (by linarith)
    have hquad_eq : ((c : ℝ) / (3 * (x t : ℝ))) ^ 2 / (2 * (1 + (c : ℝ) / (3 * (x t : ℝ)))) =
        (c : ℝ) ^ 2 / (6 * (x t : ℝ) * (3 * (x t : ℝ) + (c : ℝ))) := by
      field_simp [hxt_pos.ne']; ring
    have hden_le : 6 * (x t : ℝ) * (3 * (x t : ℝ) + (c : ℝ)) ≤ 2 * (3 * (x_max : ℝ) + (c : ℝ)) ^ 2 := by
      nlinarith
    have h2 : (c : ℝ) ^ 2 / (2 * (3 * (x_max : ℝ) + (c : ℝ)) ^ 2) ≤
        ((c : ℝ) / (3 * (x t : ℝ))) ^ 2 / (2 * (1 + (c : ℝ) / (3 * (x t : ℝ)))) := by
      rw [hquad_eq]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
    linarith
  have hpt_lb : ∀ t : Fin m,
      (c : ℝ) / (3 * (x t : ℝ)) - (c : ℝ) ^ 2 / (18 * (x_min : ℝ) ^ 2) ≤
        Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) := by
    intro t
    have hxt_pos : (0 : ℝ) < (x t : ℝ) := by have := hx t; exact_mod_cast (by omega : 1 ≤ x t)
    have hu_nn : 0 ≤ (c : ℝ) / (3 * (x t : ℝ)) := by positivity
    have hlog := (quadratic_taylor_log_one_add_bounds hu_nn).1
    have hle_min : (x_min : ℝ) ≤ (x t : ℝ) := by exact_mod_cast (hbnds t).1
    have hquad_eq : ((c : ℝ) / (3 * (x t : ℝ))) ^ 2 / 2 = (c : ℝ) ^ 2 / (18 * (x t : ℝ) ^ 2) := by
      field_simp [hxt_pos.ne']; ring
    have hden_le : 18 * (x_min : ℝ) ^ 2 ≤ 18 * (x t : ℝ) ^ 2 := by nlinarith
    have h2 : (c : ℝ) ^ 2 / (18 * (x t : ℝ) ^ 2) ≤ (c : ℝ) ^ 2 / (18 * (x_min : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
    linarith
  have hub : δ ≤ ((m : ℝ) * (c : ℝ)) / (3 * (x_min : ℝ)) -
      ((m : ℝ) * (c : ℝ) ^ 2) / (2 * (3 * (x_max : ℝ) + (c : ℝ)) ^ 2) := by
    calc δ = ∑ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) := hid
      _ ≤ ∑ _t : Fin m, ((c : ℝ) / (3 * (x_min : ℝ)) - (c : ℝ) ^ 2 / (2 * (3 * (x_max : ℝ) + (c : ℝ)) ^ 2)) :=
          Finset.sum_le_sum fun t _ => hpt_ub t
      _ = ((m : ℝ) * (c : ℝ)) / (3 * (x_min : ℝ)) -
            ((m : ℝ) * (c : ℝ) ^ 2) / (2 * (3 * (x_max : ℝ) + (c : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
  have hlb : (∑ t : Fin m, (c : ℝ) / (3 * (x t : ℝ))) -
      ((m : ℝ) * (c : ℝ) ^ 2) / (18 * (x_min : ℝ) ^ 2) ≤ δ := by
    have hsum : ∑ t : Fin m, ((c : ℝ) / (3 * (x t : ℝ)) - (c : ℝ) ^ 2 / (18 * (x_min : ℝ) ^ 2)) ≤
        ∑ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) :=
      Finset.sum_le_sum fun t _ => hpt_lb t
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    calc (∑ t : Fin m, (c : ℝ) / (3 * (x t : ℝ))) - ((m : ℝ) * (c : ℝ) ^ 2) / (18 * (x_min : ℝ) ^ 2)
        = (∑ t : Fin m, (c : ℝ) / (3 * (x t : ℝ))) - (m : ℝ) * ((c : ℝ) ^ 2 / (18 * (x_min : ℝ) ^ 2)) := by ring
      _ ≤ ∑ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) := hsum
      _ = δ := hid.symm
  exact ⟨hub, hlb⟩

/-- **Excursion-Split & Quadratic Taylor Affine Steiner-`κ = 9` Bounds (`Track 36C`):**
Bundles pointwise quadratic Taylor bounds on `log(1 + u)`, excursion-split `(x_min, x_max)`
Steiner brackets, quadratic-deficit upper/lower bounds, and the joint `(x_min, x_max)`
`TwoLogWuPadeKappa9` cycle ceiling. -/
theorem excursion_split_and_quadratic_affine_steiner_bounds :
    (∀ {u : ℝ}, 0 < u →
      u - u ^ 2 / 2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u - u ^ 2 / (2 * (1 + u))) ∧
    (∀ {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ) (x_min x_max : ℕ),
      1 ≤ c → (∀ t : Fin m, c < x t ∧ 1 ≤ a t) →
      (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c) →
      (∃ _t₀ : Fin m, x _t₀ = x_min) → (∃ t₁ : Fin m, x t₁ = x_max) →
      (∀ t : Fin m, x_min ≤ x t ∧ x t ≤ x_max) →
      let P := ∑ t : Fin m, a t
      let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
      3 * (x_min : ℝ) * (x_max : ℝ) * δ ≤
        (c : ℝ) * (((m : ℝ) - 1) * (x_max : ℝ) + (x_min : ℝ)) ∧
      δ ≤ ((m : ℝ) * (c : ℝ)) / (3 * (x_min : ℝ)) -
          ((m : ℝ) * (c : ℝ) ^ 2) / (2 * (3 * (x_max : ℝ) + (c : ℝ)) ^ 2) ∧
      (∑ t : Fin m, (c : ℝ) / (3 * (x t : ℝ))) -
          ((m : ℝ) * (c : ℝ) ^ 2) / (18 * (x_min : ℝ) ^ 2) ≤ δ) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ) (x_min x_max : ℕ),
        1 ≤ c → (∀ t : Fin m, c < x t ∧ 1 ≤ a t) →
        (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c) →
        (∃ t₁ : Fin m, x t₁ = x_max) →
        (∀ t : Fin m, x_min ≤ x t ∧ x t ≤ x_max) →
        3 * (x_min : ℝ) * (x_max : ℝ) ≤
          C₉ * (c : ℝ) * (((m : ℝ) - 1) * (x_max : ℝ) + (x_min : ℝ)) *
            (((∑ t : Fin m, a t : ℕ) : ℝ) ^ 9)) := by
  refine ⟨fun {_} hu => quadratic_taylor_log_one_add_bounds hu.le, ?_, ?_⟩
  · intro c m hm x a x_min x_max hc hxa hstep ht0 ht1 hbnds
    have hx : ∀ t : Fin m, c < x t := fun t => (hxa t).1
    have hxmin1 : 1 ≤ x_min := by rcases ht0 with ⟨t₀, ht0_eq⟩; have := hx t₀; omega
    have hsplit := qstein_excursion_split_bound hm x a x_min x_max hc hxmin1 hx hstep ht1 hbnds
    have hquad := qstein_quadratic_deficit_bounds hm x a x_min x_max hc hxmin1 hx hstep hbnds
    exact ⟨hsplit, hquad.1, hquad.2⟩
  · obtain ⟨C₉, _, hC9_pos, hmeasure⟩ := linear_form_two_log_kappa9_unconditional
    refine ⟨C₉, hC9_pos, fun {c m} hm x a x_min x_max hc hxa hstep ht1 hbnds => ?_⟩
    by_cases hx_min0 : x_min = 0
    · subst hx_min0
      rcases ht1 with ⟨t₁, ht1_eq⟩
      have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hC9_pos.le (Nat.cast_nonneg _))
        (mul_nonneg hm1 (Nat.cast_nonneg _))) (by positivity)
    · have hxmin1 : 1 ≤ x_min := Nat.pos_of_ne_zero hx_min0
      have hx : ∀ t : Fin m, c < x t := fun t => (hxa t).1
      have hxa' : ∀ t : Fin m, 1 ≤ x t ∧ 1 ≤ a t := fun t => ⟨by have := (hxa t).1; omega, (hxa t).2⟩
      have hdich := affine_syracuse_trapping_basin_and_product_drift_dichotomy.2 hm x a hc hxa' hstep
      have hm_lt_P : m < ∑ t : Fin m, a t := (hdich.2.1 (fun t => (hxa t).1)).2.2.1
      let P := ∑ t : Fin m, a t
      have hP1 : 1 ≤ P := by dsimp [P]; omega
      have hmP : m ≤ P := by dsimp [P]; omega
      have hid := steiner_log_sum_identity hm x a hc hx hstep
      let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
      have hδ_pos : 0 < δ := by
        rw [show δ = ∑ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) from hid]
        refine Finset.sum_pos (fun t _ => ?_) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        have hxt_pos : (0 : ℝ) < (x t : ℝ) := by have := hx t; exact_mod_cast (by omega : 1 ≤ x t)
        have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
        exact Real.log_pos (by linarith [div_pos hc_pos (by linarith : 0 < 3 * (x t : ℝ))])
      have hm9 := hmeasure P m hP1 hmP
      have hpow9 : ((P : ℝ) ^ (9 : ℝ)) = (P : ℝ) ^ 9 := Real.rpow_natCast (P : ℝ) 9
      rw [hpow9, abs_of_pos hδ_pos] at hm9
      have hδ_lb : (1 : ℝ) ≤ δ * (C₉ * (P : ℝ) ^ 9) := hm9
      have hsplit_min := qstein_excursion_split_bound hm x a x_min x_max hc hxmin1 hx hstep ht1 hbnds
      have hCP_nn : 0 ≤ C₉ * (P : ℝ) ^ 9 := by positivity
      have hxm_nn : 0 ≤ 3 * (x_min : ℝ) * (x_max : ℝ) := by positivity
      calc 3 * (x_min : ℝ) * (x_max : ℝ)
          = (3 * (x_min : ℝ) * (x_max : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (3 * (x_min : ℝ) * (x_max : ℝ)) * (δ * (C₉ * (P : ℝ) ^ 9)) :=
            mul_le_mul_of_nonneg_left hδ_lb hxm_nn
        _ = (3 * (x_min : ℝ) * (x_max : ℝ) * δ) * (C₉ * (P : ℝ) ^ 9) := by ring
        _ ≤ ((c : ℝ) * (((m : ℝ) - 1) * (x_max : ℝ) + (x_min : ℝ))) * (C₉ * (P : ℝ) ^ 9) :=
            mul_le_mul_of_nonneg_right hsplit_min hCP_nn
        _ = C₉ * (c : ℝ) * (((m : ℝ) - 1) * (x_max : ℝ) + (x_min : ℝ)) * ((P : ℝ) ^ 9) := by ring

end CollatzAnalytic.ExcursionSplitAndQuadraticSteinerCore

-- APAF Bioinformatics | ExcursionSplitAndQuadraticSteinerCore.lean | Approved | 2026-12-12
