import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.LinearFormBridge

/-!
# Phase 36F: From Rhin's published statement to the integer hypothesis

`RhinStatement` is Rhin's 1987 bound as quoted in the Collatz-cycle literature (see
`references.md`): for integers `u₀, u₁, u₂` with `H = max(|u₁|, |u₂|) ≥ 2`,
`|u₀ + u₁ log 2 + u₂ log 3| ≥ H^(-13.3)`.

`effectiveRhinForm23_of_rhin` derives from it the integer statement `EffectiveRhinForm23`
(a verbatim copy of `CollatzLean.EffectiveRhinForm23`), from which the Mathlib-free library
derives `EffectiveLaurent23`, Steiner's theorem, finiteness for every circuit count and the
exclusion of cycles with at most `18` circuits.

`RhinStatement` itself is **not** proved here.
-/

namespace CollatzAnalytic

open Real

/-- Rhin's bound for linear forms in `1`, `log 2`, `log 3`, as quoted in the literature. -/
def RhinStatement : Prop :=
  ∀ u₀ u₁ u₂ : ℤ, 2 ≤ max |u₁| |u₂| →
    ((max |u₁| |u₂| : ℤ) : ℝ) ^ (-(13.3 : ℝ)) ≤ |(u₀ : ℝ) + (u₁ : ℝ) * log 2 + (u₂ : ℝ) * log 3|

/-- Verbatim copy of `CollatzLean.EffectiveRhinForm23`. -/
def EffectiveRhinForm23 : Prop :=
  ∀ A S : ℕ, 11801 ≤ A → 3 ^ A < 2 ^ S → 3 ^ A ≤ (2 ^ S - 3 ^ A) * S ^ 14

theorem linear_form_pos (A S : ℕ) (hlt : 3 ^ A < 2 ^ S) :
    0 < (S : ℝ) * log 2 - (A : ℝ) * log 3 := by
  have h : (3 : ℝ) ^ A < (2 : ℝ) ^ S := by exact_mod_cast hlt
  have := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at this
  linarith

theorem exponent_lt (A S : ℕ) (hlt : 3 ^ A < 2 ^ S) : A < S := by
  by_contra hge
  have h1 : 2 ^ S ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ A ≤ 3 ^ A := Nat.pow_le_pow_left (by norm_num) A
  omega

/-- **Rhin's statement implies the integer Rhin form.** -/
theorem effectiveRhinForm23_of_rhin (h : RhinStatement) : EffectiveRhinForm23 := by
  intro A S hA hlt
  have hAS := exponent_lt A S hlt
  have hpos := linear_form_pos A S hlt
  have hmax : max |(S : ℤ)| |-(A : ℤ)| = (S : ℤ) := by
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg S), abs_of_nonneg (Int.natCast_nonneg A)]
    exact max_eq_left (by omega)
  have hr := h 0 (S : ℤ) (-(A : ℤ)) (by rw [hmax]; omega)
  rw [hmax] at hr
  have hform : ((0 : ℤ) : ℝ) + ((S : ℤ) : ℝ) * log 2 + ((-(A : ℤ) : ℤ) : ℝ) * log 3
      = (S : ℝ) * log 2 - (A : ℝ) * log 3 := by
    push_cast; ring
  rw [hform, abs_of_pos hpos, Int.cast_natCast] at hr
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast (by omega : 1 ≤ S)
  have hS0 : (0 : ℝ) < S := by linarith
  have h07 : (1 : ℝ) ≤ (S : ℝ) ^ (-(13.3 : ℝ)) * (S : ℝ) ^ (14 : ℕ) := by
    have e : (S : ℝ) ^ (-(13.3 : ℝ)) * (S : ℝ) ^ (14 : ℕ) = (S : ℝ) ^ (0.7 : ℝ) := by
      rw [← Real.rpow_natCast (S : ℝ) 14, ← Real.rpow_add hS0]
      congr 1; norm_num
    rw [e]; exact Real.one_le_rpow hS1 (by norm_num)
  have hS14 : (0 : ℝ) ≤ (S : ℝ) ^ (14 : ℕ) := by positivity
  have hb : 1 ≤ ((S : ℝ) * log 2 - (A : ℝ) * log 3) * (S : ℝ) ^ (14 : ℕ) :=
    le_trans h07 (mul_le_mul_of_nonneg_right hr hS14)
  have hlin := pow_sub_ge_linear_form A S
  have h3 : (0 : ℝ) ≤ 3 ^ A := by positivity
  have key : (3 : ℝ) ^ A ≤ ((2 : ℝ) ^ S - 3 ^ A) * (S : ℝ) ^ (14 : ℕ) := by
    calc (3 : ℝ) ^ A = 3 ^ A * 1 := by ring
      _ ≤ 3 ^ A * (((S : ℝ) * log 2 - (A : ℝ) * log 3) * (S : ℝ) ^ (14 : ℕ)) :=
        mul_le_mul_of_nonneg_left hb h3
      _ = (3 ^ A * ((S : ℝ) * log 2 - (A : ℝ) * log 3)) * (S : ℝ) ^ (14 : ℕ) := by ring
      _ ≤ ((2 : ℝ) ^ S - 3 ^ A) * (S : ℝ) ^ (14 : ℕ) := mul_le_mul_of_nonneg_right hlin hS14
  have hcast : (((2 ^ S - 3 ^ A : ℕ) : ℝ)) = (2 : ℝ) ^ S - 3 ^ A := by
    rw [Nat.cast_sub hlt.le]; push_cast; ring
  have : ((3 ^ A : ℕ) : ℝ) ≤ (((2 ^ S - 3 ^ A) * S ^ 14 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, hcast]; push_cast; exact key
  exact_mod_cast this

end CollatzAnalytic
