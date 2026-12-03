import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Real-to-Integer Bridge for Linear Forms in `log 2`, `log 3`

* `exp_nat_mul_log`: `exp (n * log b) = b ^ n`.
* `pow_sub_ge_linear_form`: `3 ^ A * (S * log 2 - A * log 3) ≤ 2 ^ S - 3 ^ A`.
-/

namespace CollatzAnalytic

open Real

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

end CollatzAnalytic
