import CollatzAnalytic.LinearFormBridge

/-!
# Positivity and Exponent Ordering for Linear Forms in `log 2`, `log 3`

* `linear_form_pos`: `3^A < 2^S → 0 < S * log 2 - A * log 3`.
* `exponent_lt`: `3^A < 2^S → A < S`.
-/

namespace CollatzAnalytic

open Real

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

end CollatzAnalytic
