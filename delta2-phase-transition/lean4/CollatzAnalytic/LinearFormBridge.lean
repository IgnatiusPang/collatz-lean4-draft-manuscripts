import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# From a real linear form in `log 2`, `log 3` to the integer two-logarithm hypothesis

`CollatzLean/EffectiveMeasureHierarchy.lean` (Mathlib-free) shows that the hypothesis
`EffectiveLaurent23` follows from `EffectivePoly23 κ` for any `κ ≤ 420`. This file reduces
`EffectivePoly23 κ` to a statement purely about the real number `S * log 2 - A * log 3`:

* `pow_sub_ge_linear_form`: `3^A * (S * log 2 - A * log 3) ≤ 2^S - 3^A`.
* `effectivePoly23_of_linearFormBound`: a lower bound `1 ≤ (S * log 2 - A * log 3) * A^κ`
  implies the integer inequality `3^A ≤ (2^S - 3^A) * A^κ`.

The statement of `EffectivePoly23` is repeated here verbatim because this package does not
import the main library. No irrationality measure is proved in this file.
-/

namespace CollatzAnalytic

open Real

/-- Verbatim copy of `CollatzLean.EffectivePoly23`. -/
def EffectivePoly23 (κ : ℕ) : Prop :=
  ∀ A S : ℕ, 11801 ≤ A → 3 ^ A < 2 ^ S → 3 ^ A ≤ (2 ^ S - 3 ^ A) * A ^ κ

/-- The analytic obligation: an effective lower bound for the linear form
    `S * log 2 - A * log 3` with polynomial loss `A^κ`. -/
def LinearFormBound (κ : ℕ) : Prop :=
  ∀ A S : ℕ, 11801 ≤ A → 3 ^ A < 2 ^ S →
    1 ≤ ((S : ℝ) * log 2 - (A : ℝ) * log 3) * (A : ℝ) ^ κ

theorem exp_nat_mul_log (b : ℝ) (hb : 0 < b) (n : ℕ) : exp ((n : ℝ) * log b) = b ^ n := by
  rw [Real.exp_nat_mul, Real.exp_log hb]

/-- `2^S - 3^A` dominates `3^A` times the linear form. -/
theorem pow_sub_ge_linear_form (A S : ℕ) :
    (3 : ℝ) ^ A * ((S : ℝ) * log 2 - (A : ℝ) * log 3) ≤ (2 : ℝ) ^ S - 3 ^ A := by
  have h3 : (0 : ℝ) < 3 ^ A := by positivity
  have hexp : exp ((S : ℝ) * log 2 - (A : ℝ) * log 3) = (2 : ℝ) ^ S / 3 ^ A := by
    rw [Real.exp_sub, exp_nat_mul_log 2 (by norm_num), exp_nat_mul_log 3 (by norm_num)]
  have h1 := Real.add_one_le_exp ((S : ℝ) * log 2 - (A : ℝ) * log 3)
  rw [hexp] at h1
  have h2 : ((S : ℝ) * log 2 - (A : ℝ) * log 3) ≤ (2 : ℝ) ^ S / 3 ^ A - 1 := by linarith
  calc (3 : ℝ) ^ A * ((S : ℝ) * log 2 - (A : ℝ) * log 3)
      ≤ (3 : ℝ) ^ A * ((2 : ℝ) ^ S / 3 ^ A - 1) := by
        exact mul_le_mul_of_nonneg_left h2 h3.le
    _ = (2 : ℝ) ^ S - 3 ^ A := by field_simp

/-- **Bridge.** A real lower bound on the linear form gives the integer hypothesis. -/
theorem effectivePoly23_of_linearFormBound (κ : ℕ) (h : LinearFormBound κ) :
    EffectivePoly23 κ := by
  intro A S hA hlt
  have hb := h A S hA hlt
  have hlin := pow_sub_ge_linear_form A S
  have h3 : (0 : ℝ) ≤ 3 ^ A := by positivity
  have hAk : (0 : ℝ) ≤ (A : ℝ) ^ κ := by positivity
  have key : (3 : ℝ) ^ A ≤ ((2 : ℝ) ^ S - 3 ^ A) * (A : ℝ) ^ κ := by
    calc (3 : ℝ) ^ A = 3 ^ A * 1 := by ring
      _ ≤ 3 ^ A * (((S : ℝ) * log 2 - (A : ℝ) * log 3) * (A : ℝ) ^ κ) :=
        mul_le_mul_of_nonneg_left hb h3
      _ = (3 ^ A * ((S : ℝ) * log 2 - (A : ℝ) * log 3)) * (A : ℝ) ^ κ := by ring
      _ ≤ ((2 : ℝ) ^ S - 3 ^ A) * (A : ℝ) ^ κ := mul_le_mul_of_nonneg_right hlin hAk
  have hcast : (((2 ^ S - 3 ^ A : ℕ) : ℝ)) = (2 : ℝ) ^ S - 3 ^ A := by
    rw [Nat.cast_sub hlt.le]; push_cast; ring
  have : ((3 ^ A : ℕ) : ℝ) ≤ (((2 ^ S - 3 ^ A) * A ^ κ : ℕ) : ℝ) := by
    rw [Nat.cast_mul, hcast]; push_cast; exact key
  exact_mod_cast this

end CollatzAnalytic
