/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.MyhillPythagoreanSpread

/-!
# Narrow-Spread Myhill Dissonance Clamp (`Δ_k ≤ 2`)

Formalizes the archimedean Myhill clamp: every positive Collatz trajectory bounded in
`[x_min, 4 * x_min]` satisfies `spanWeight w k r₁ ≤ spanWeight w k r₂ + 2` for every window
length `k` obeying `2 * k ≤ 3 * x_min`.
-/

namespace CollatzAnalytic.PolynomialSpreadBroxMyhill

open CollatzAnalytic.MyhillPythagoreanSpread

/-! ## 1. Narrow-Spread Myhill Clamp `Δ_k ≤ 2` -/

private lemma spanWeight_le (w : ℕ → Bool) (k r : ℕ) : spanWeight w k r ≤ k := by
  induction k with
  | zero => simp [spanWeight_zero]
  | succ k ih =>
    rw [spanWeight_succ]
    cases w (r + k) <;> simp <;> omega

/-- **Narrow-Spread `[x_min, 4 * x_min]` Myhill Dissonance Clamp (`narrow_spread_four_forces_myhill_dissonance_le_two`):**
for **every** `x_min ≥ 1` and every Collatz trajectory bounded in `[x_min, 4 * x_min]`,
any window length `k` with `2 * k ≤ 3 * x_min` satisfies `spanWeight w k r₁ ≤ spanWeight w k r₂ + 2`
(`Δ_k(w) ≤ 2` globally). -/
-- [Manuscript: Section 2, Proposition 2.2(1) (prop:spread-four-clamp)]
theorem narrow_spread_four_forces_myhill_dissonance_le_two (w : ℕ → Bool) (x : ℕ → ℕ)
    (x_min x_max k r₁ r₂ : ℕ) (hx_pos : 1 ≤ x_min) (hx_spread : x_max ≤ 4 * x_min)
    (hk : 2 * k ≤ 3 * x_min)
    (hstep : ∀ j, CollatzAnalytic.NoChristoffelCycles.IsCollatzStep (w j) (x j) (x (j + 1)))
    (hbounds : ∀ j, x_min ≤ x j ∧ x j ≤ x_max) :
    spanWeight w k r₁ ≤ spanWeight w k r₂ + 2 := by
  by_contra hlt
  have hdiff : spanWeight w k r₂ + 3 ≤ spanWeight w k r₁ := by omega
  have hpump := pythagorean_comma_myhill_spread_pump w x x_min x_max k r₁ r₂ 3 hstep hbounds hdiff
  set W : ℕ := spanWeight w k r₂
  have hWk : W ≤ k := spanWeight_le w k r₂
  have h2W : 2 * W ≤ 3 * x_min := by omega
  have hxmax_sq : x_max ^ 2 ≤ 16 * x_min ^ 2 := by nlinarith
  have h27 : 27 * (3 * x_min) ^ W * x_min ^ 2 ≤ (3 * x_min + 1) ^ W * (16 * x_min ^ 2) := by
    calc 27 * (3 * x_min) ^ W * x_min ^ 2
        ≤ (3 * x_min + 1) ^ W * x_max ^ 2 := by simpa using hpump
      _ ≤ (3 * x_min + 1) ^ W * (16 * x_min ^ 2) := Nat.mul_le_mul_left _ hxmax_sq
  have hxsq_pos : 0 < x_min ^ 2 := by positivity
  have h27' : 27 * (3 * x_min) ^ W ≤ 16 * (3 * x_min + 1) ^ W := by
    have hre : 27 * (3 * x_min) ^ W * x_min ^ 2 ≤ (16 * (3 * x_min + 1) ^ W) * x_min ^ 2 := by
      linarith
    exact Nat.le_of_mul_le_mul_right hre hxsq_pos
  have h27R : (27 : ℝ) * ((3 * x_min : ℕ) : ℝ) ^ W ≤
      (16 : ℝ) * ((3 * x_min + 1 : ℕ) : ℝ) ^ W := by exact_mod_cast h27'
  have hxm_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx_pos
  have hbase_le : ((3 * x_min + 1 : ℕ) : ℝ) / ((3 * x_min : ℕ) : ℝ) ≤
      Real.exp (1 / (3 * (x_min : ℝ))) := by
    have heq : ((3 * x_min + 1 : ℕ) : ℝ) / ((3 * x_min : ℕ) : ℝ) =
        1 + 1 / (3 * (x_min : ℝ)) := by
      push_cast; field_simp
    rw [heq, add_comm]
    exact Real.add_one_le_exp _
  have hpow_le : (((3 * x_min + 1 : ℕ) : ℝ) / ((3 * x_min : ℕ) : ℝ)) ^ W ≤
      Real.exp ((W : ℝ) / (3 * (x_min : ℝ))) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase_le W
    rw [← Real.exp_nat_mul] at h1
    simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using h1
  have hW_div : (W : ℝ) / (3 * (x_min : ℝ)) ≤ (1 / 2 : ℝ) := by
    have h2WR : (2 : ℝ) * (W : ℝ) ≤ 3 * (x_min : ℝ) := by exact_mod_cast h2W
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) < (27 / 16 : ℝ) := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < ((27 / 16 : ℝ) ^ 2) := by
      rw [← Real.exp_nat_mul]
      have h1 : Real.exp ((2 : ℕ) * (1 / 2 : ℝ)) = Real.exp 1 := by norm_num
      rw [h1]
      have hlt := Real.exp_one_lt_d9
      norm_num at hlt ⊢
      linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hratio_lt : (((3 * x_min + 1 : ℕ) : ℝ) / ((3 * x_min : ℕ) : ℝ)) ^ W < (27 / 16 : ℝ) :=
    lt_of_le_of_lt (le_trans hpow_le (Real.exp_le_exp.mpr hW_div)) hexp_half
  rw [div_pow] at hratio_lt
  have h3xW_pos : (0 : ℝ) < ((3 * x_min : ℕ) : ℝ) ^ W := by positivity
  rw [div_lt_iff₀ h3xW_pos] at hratio_lt
  linarith

end CollatzAnalytic.PolynomialSpreadBroxMyhill

#print axioms CollatzAnalytic.PolynomialSpreadBroxMyhill.narrow_spread_four_forces_myhill_dissonance_le_two
