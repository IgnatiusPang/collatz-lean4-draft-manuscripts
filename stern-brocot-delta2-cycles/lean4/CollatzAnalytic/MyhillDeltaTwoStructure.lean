/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PolynomialSpreadBroxMyhill

/-!
# Direction #2 (Side A): Structure of `Δ(w) = 2` & Strict Spread `< 4` Orbits

`PolynomialSpreadBroxMyhill.lean` proved `narrow_spread_four_forces_myhill_dissonance_le_two`:
every Collatz cycle with `x_max ≤ 4 * x_min` has Myhill dissonance `Δ_k(w) ≤ 2` globally.
This module locks down the forbidden subwords `00` and `1111` at the `[x_min, 4 * x_min)` frontier.
-/

namespace CollatzAnalytic.MyhillDeltaTwoStructure

open CollatzAnalytic.NoChristoffelCycles

/-! ## 1. Forbidden Subwords `00` and `1111` Under Narrow Spread -/

/-- Under strict spread `x_max < 4 * x_min` (`1 ≤ x_min`), consecutive `false, false` (`00`) steps
cannot occur anywhere along a positive Collatz trajectory. -/
-- [Manuscript: Section 2, Proposition 2.2(2) (prop:spread-four-clamp)]
theorem strict_spread_four_forbids_double_zero (w : ℕ → Bool) (x : ℕ → ℕ)
    (x_min x_max : ℕ) (_hx_pos : 1 ≤ x_min) (hx_lt : x_max < 4 * x_min)
    (hstep : ∀ j, IsCollatzStep (w j) (x j) (x (j + 1)))
    (hbounds : ∀ j, x_min ≤ x j ∧ x j ≤ x_max) :
    ∀ j, ¬ (w j = false ∧ w (j + 1) = false) := by
  intro j ⟨h0, h1⟩
  have hs0 := hstep j
  have hs1 := hstep (j + 1)
  unfold IsCollatzStep at hs0 hs1
  rw [h0] at hs0
  rw [h1] at hs1
  simp only [Bool.false_eq_true, ↓reduceIte] at hs0 hs1
  rw [show (j + 1) + 1 = j + 2 by ring] at hs1
  have hxmax := (hbounds j).2
  have hxmin := (hbounds (j + 2)).1
  omega

/-- Under spread `x_max ≤ 4 * x_min` (`1 ≤ x_min`), four consecutive `true` (`1111`) steps
cannot occur anywhere along a positive Collatz trajectory. -/
theorem spread_four_forbids_quadruple_one (w : ℕ → Bool) (x : ℕ → ℕ)
    (x_min x_max : ℕ) (_hx_pos : 1 ≤ x_min) (hx_le : x_max ≤ 4 * x_min)
    (hstep : ∀ j, IsCollatzStep (w j) (x j) (x (j + 1)))
    (hbounds : ∀ j, x_min ≤ x j ∧ x j ≤ x_max) :
    ∀ j, ¬ (w j = true ∧ w (j + 1) = true ∧ w (j + 2) = true ∧ w (j + 3) = true) := by
  intro j ⟨h0, h1, h2, h3⟩
  have hs0 := hstep j
  have hs1 := hstep (j + 1)
  have hs2 := hstep (j + 2)
  have hs3 := hstep (j + 3)
  unfold IsCollatzStep at hs0 hs1 hs2 hs3
  rw [h0] at hs0; rw [h1] at hs1; rw [h2] at hs2; rw [h3] at hs3
  simp only [↓reduceIte] at hs0 hs1 hs2 hs3
  rw [show (j + 1) + 1 = j + 2 by ring] at hs1
  rw [show (j + 2) + 1 = j + 3 by ring] at hs2
  rw [show (j + 3) + 1 = j + 4 by ring] at hs3
  have hxmin := (hbounds j).1
  have hxmax := (hbounds (j + 4)).2
  omega

end CollatzAnalytic.MyhillDeltaTwoStructure

#print axioms CollatzAnalytic.MyhillDeltaTwoStructure.strict_spread_four_forbids_double_zero
#print axioms CollatzAnalytic.MyhillDeltaTwoStructure.spread_four_forbids_quadruple_one
