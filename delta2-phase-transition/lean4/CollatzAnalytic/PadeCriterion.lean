import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import CollatzAnalytic.RhinBridge

/-!
# Phase 38: From simultaneous approximants of `log 2`, `log 3` to a linear-form bound

Every known proof of an effective lower bound for `|S log 2 - A log 3|` has two halves:
construct integer sequences approximating `log 2` and `log 3` with a common denominator, then
turn them into the bound. This file formalizes the second half.

`Approximants C c Q σ` packages integer sequences `q, p, r` with

* growth `|q n| ≤ C * Q ^ n`,
* decay `|q n * log 2 - p n| ≤ c / σ ^ n` and `|q n * log 3 - r n| ≤ c / σ ^ n`,
* nondegeneracy `p n * r (n + 1) ≠ p (n + 1) * r n`.

Results:

* `linear_form_ge_of_approximants`: if `A ≤ S` and `4 c S ≤ σ ^ n` then
  `1 ≤ |S log 2 - A log 3| * (2 C Q ^ (n + 1))`.
* `linear_form_poly_bound`: if `Q ≤ σ ^ κ` then
  `1 ≤ |S log 2 - A log 3| * (2 C (4 c σ²) ^ κ * S ^ κ)`.
* `scaledRhinForm_of_approximants`: the integer statement `ScaledRhinForm23 K κ`
  (`3^A ≤ (2^S - 3^A) * (K * S^κ)`) for any natural `K ≥ 2 C (4 c σ²) ^ κ`.

No approximant sequence is constructed here; `Approximants` is a hypothesis.
-/

namespace CollatzAnalytic

open Real

/-- Simultaneous rational approximations `p n / q n ≈ log 2`, `r n / q n ≈ log 3`. -/
structure Approximants (C c Q σ : ℝ) where
  q : ℕ → ℤ
  p : ℕ → ℤ
  r : ℕ → ℤ
  growth : ∀ n, |(q n : ℝ)| ≤ C * Q ^ n
  decay2 : ∀ n, |(q n : ℝ) * log 2 - (p n : ℝ)| ≤ c / σ ^ n
  decay3 : ∀ n, |(q n : ℝ) * log 3 - (r n : ℝ)| ≤ c / σ ^ n
  nondeg : ∀ n, p n * r (n + 1) ≠ p (n + 1) * r n

/-- Verbatim copy of `CollatzLean.ScaledRhinForm23`. -/
def ScaledRhinForm23 (K κ : ℕ) : Prop :=
  ∀ A S : ℕ, 11801 ≤ A → 3 ^ A < 2 ^ S → 3 ^ A ≤ (2 ^ S - 3 ^ A) * (K * S ^ κ)

variable {C c Q σ : ℝ}

theorem Approximants.c_nonneg (a : Approximants C c Q σ) : 0 ≤ c := by
  have h := le_trans (abs_nonneg _) (a.decay2 0)
  simpa using h

/-- One of two consecutive approximants gives a nonzero integer combination. -/
theorem exists_nonvanishing_index (a : Approximants C c Q σ) (S A : ℤ) (hS : S ≠ 0) (n : ℕ) :
    S * a.p n - A * a.r n ≠ 0 ∨ S * a.p (n + 1) - A * a.r (n + 1) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hdet : S * (a.p n * a.r (n + 1) - a.p (n + 1) * a.r n) = 0 := by
    linear_combination a.r (n + 1) * h1 - a.r n * h2
  rcases mul_eq_zero.mp hdet with h0 | h0
  · exact hS h0
  · exact a.nondeg n (sub_eq_zero.mp h0)

/-- At an index where the integer combination is nonzero and the errors are small, the linear
    form is at least `1 / (2 |q m|)`. -/
theorem form_ge_at (a : Approximants C c Q σ) (hσ : 0 < σ) (S A m : ℕ) (hAS : A ≤ S)
    (hne : (S : ℤ) * a.p m - (A : ℤ) * a.r m ≠ 0) (hsmall : 4 * c * S ≤ σ ^ m) :
    1 ≤ |(S : ℝ) * log 2 - (A : ℝ) * log 3| * (2 * |(a.q m : ℝ)|) := by
  have hpow : 0 < σ ^ m := pow_pos hσ m
  have hd2 := a.decay2 m
  have hd3 := a.decay3 m
  have hid : (a.q m : ℝ) * ((S : ℝ) * log 2 - (A : ℝ) * log 3)
      = (((S : ℤ) * a.p m - (A : ℤ) * a.r m : ℤ) : ℝ)
        + -((S : ℝ) * ((a.q m : ℝ) * log 2 - (a.p m : ℝ)) * (-1))
        + -((A : ℝ) * ((a.q m : ℝ) * log 3 - (a.r m : ℝ))) := by
    push_cast; ring
  have hint : (1 : ℝ) ≤ |(((S : ℤ) * a.p m - (A : ℤ) * a.r m : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  have hbound : c * S / σ ^ m ≤ 1 / 4 := by
    rw [div_le_iff₀ hpow]; linarith
  have hSnn : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hA : (A : ℝ) ≤ S := by exact_mod_cast hAS
  have he2 : |(S : ℝ) * ((a.q m : ℝ) * log 2 - (a.p m : ℝ)) * (-1)| ≤ 1 / 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hSnn, abs_neg, abs_one, mul_one]
    calc (S : ℝ) * |(a.q m : ℝ) * log 2 - (a.p m : ℝ)| ≤ S * (c / σ ^ m) :=
          mul_le_mul_of_nonneg_left hd2 hSnn
      _ = c * S / σ ^ m := by ring
      _ ≤ 1 / 4 := hbound
  have he3 : |(A : ℝ) * ((a.q m : ℝ) * log 3 - (a.r m : ℝ))| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg A)]
    calc (A : ℝ) * |(a.q m : ℝ) * log 3 - (a.r m : ℝ)| ≤ S * (c / σ ^ m) :=
          mul_le_mul hA hd3 (abs_nonneg _) hSnn
      _ = c * S / σ ^ m := by ring
      _ ≤ 1 / 4 := hbound
  have hq : (1 : ℝ) / 2 ≤ |(a.q m : ℝ) * ((S : ℝ) * log 2 - (A : ℝ) * log 3)| := by
    have h3 := abs_add_three ((a.q m : ℝ) * ((S : ℝ) * log 2 - (A : ℝ) * log 3))
      ((S : ℝ) * ((a.q m : ℝ) * log 2 - (a.p m : ℝ)) * (-1))
      ((A : ℝ) * ((a.q m : ℝ) * log 3 - (a.r m : ℝ)))
    have e : (a.q m : ℝ) * ((S : ℝ) * log 2 - (A : ℝ) * log 3)
        + (S : ℝ) * ((a.q m : ℝ) * log 2 - (a.p m : ℝ)) * (-1)
        + (A : ℝ) * ((a.q m : ℝ) * log 3 - (a.r m : ℝ))
        = (((S : ℤ) * a.p m - (A : ℤ) * a.r m : ℤ) : ℝ) := by
      rw [hid]; ring
    rw [e] at h3
    linarith
  rw [abs_mul] at hq
  have e : |(S : ℝ) * log 2 - (A : ℝ) * log 3| * (2 * |(a.q m : ℝ)|)
      = 2 * (|(a.q m : ℝ)| * |(S : ℝ) * log 2 - (A : ℝ) * log 3|) := by ring
  rw [e]; linarith

/-- **Criterion, index form.** If the approximation errors at index `n` are below `1 / (4 S)`,
    the linear form is at least `1 / (2 C Q ^ (n + 1))`. -/
theorem linear_form_ge_of_approximants (a : Approximants C c Q σ) (hσ : 1 ≤ σ) (hQ : 1 ≤ Q)
    (hC : 0 < C) (S A n : ℕ) (hS : 1 ≤ S) (hAS : A ≤ S) (hsmall : 4 * c * S ≤ σ ^ n) :
    1 ≤ |(S : ℝ) * log 2 - (A : ℝ) * log 3| * (2 * C * Q ^ (n + 1)) := by
  have hσ0 : 0 < σ := by linarith
  have key : ∀ m, n ≤ m → m ≤ n + 1 → (S : ℤ) * a.p m - (A : ℤ) * a.r m ≠ 0 →
      1 ≤ |(S : ℝ) * log 2 - (A : ℝ) * log 3| * (2 * C * Q ^ (n + 1)) := by
    intro m h1 h2 hne
    have hs : 4 * c * S ≤ σ ^ m := le_trans hsmall (pow_le_pow_right₀ hσ h1)
    have h := form_ge_at a hσ0 S A m hAS hne hs
    have hq : |(a.q m : ℝ)| ≤ C * Q ^ (n + 1) :=
      le_trans (a.growth m) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ h2) hC.le)
    calc (1 : ℝ) ≤ |(S : ℝ) * log 2 - (A : ℝ) * log 3| * (2 * |(a.q m : ℝ)|) := h
      _ ≤ |(S : ℝ) * log 2 - (A : ℝ) * log 3| * (2 * C * Q ^ (n + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          linarith
  have hS0 : (S : ℤ) ≠ 0 := by exact_mod_cast (by omega : S ≠ 0)
  rcases exists_nonvanishing_index a (S : ℤ) (A : ℤ) hS0 n with h | h
  · exact key n le_rfl (by omega) h
  · exact key (n + 1) (by omega) le_rfl h

theorem exists_pow_window (σ x : ℝ) (hσ : 1 < σ) (hx : 1 ≤ x) :
    ∃ n : ℕ, x ≤ σ ^ n ∧ σ ^ n ≤ x * σ := by
  have hex : ∃ n : ℕ, x ≤ σ ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x hσ
    exact ⟨n, hn.le⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero]; nlinarith
  · have hlt : ¬ x ≤ σ ^ (Nat.find hex - 1) := Nat.find_min hex (by omega)
    push Not at hlt
    have e : σ ^ (Nat.find hex) = σ ^ (Nat.find hex - 1) * σ := by
      rw [← pow_succ]; congr 1; omega
    rw [e]
    exact mul_le_mul_of_nonneg_right hlt.le (by linarith)

/-- **Criterion, polynomial form.** If `Q ≤ σ ^ κ`, the linear form is at least
    `1 / (K S ^ κ)` with `K = 2 C (4 c σ²) ^ κ`. -/
theorem linear_form_poly_bound (a : Approximants C c Q σ) (hσ : 1 < σ) (hQ : 1 ≤ Q)
    (hC : 0 < C) (hc : 1 ≤ 4 * c) (κ : ℕ) (hκ : Q ≤ σ ^ κ) (S A : ℕ) (hS : 1 ≤ S)
    (hAS : A ≤ S) :
    1 ≤ |(S : ℝ) * log 2 - (A : ℝ) * log 3| * (2 * C * (4 * c * σ ^ 2) ^ κ * (S : ℝ) ^ κ) := by
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hx : 1 ≤ 4 * c * S := by nlinarith
  have hσ0 : 0 < σ := by linarith
  have hc0 : 0 < c := by linarith
  obtain ⟨n, hn1, hn2⟩ := exists_pow_window σ (4 * c * S) hσ hx
  have h := linear_form_ge_of_approximants a hσ.le hQ hC S A n hS hAS hn1
  have hpow : Q ^ (n + 1) ≤ (4 * c * σ ^ 2) ^ κ * (S : ℝ) ^ κ := by
    calc Q ^ (n + 1) ≤ (σ ^ κ) ^ (n + 1) := pow_le_pow_left₀ (by linarith) hκ _
      _ = (σ ^ (n + 1)) ^ κ := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (4 * c * S * σ * σ) ^ κ := by
          apply pow_le_pow_left₀ (by positivity)
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right hn2 hσ0.le
      _ = (4 * c * σ ^ 2) ^ κ * (S : ℝ) ^ κ := by rw [← mul_pow]; ring
  calc (1 : ℝ) ≤ |(S : ℝ) * log 2 - (A : ℝ) * log 3| * (2 * C * Q ^ (n + 1)) := h
    _ ≤ |(S : ℝ) * log 2 - (A : ℝ) * log 3|
          * (2 * C * ((4 * c * σ ^ 2) ^ κ * (S : ℝ) ^ κ)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left hpow (by linarith)
    _ = |(S : ℝ) * log 2 - (A : ℝ) * log 3| * (2 * C * (4 * c * σ ^ 2) ^ κ * (S : ℝ) ^ κ) := by
        ring

/-- A real bound `1 ≤ Λ * M` on the linear form gives `3^A ≤ (2^S - 3^A) * M`. -/
theorem nat_bound_of_linear_form (A S M : ℕ) (hlt : 3 ^ A < 2 ^ S)
    (hb : 1 ≤ ((S : ℝ) * log 2 - (A : ℝ) * log 3) * (M : ℝ)) :
    3 ^ A ≤ (2 ^ S - 3 ^ A) * M := by
  have hlin := pow_sub_ge_linear_form A S
  have h3 : (0 : ℝ) ≤ 3 ^ A := by positivity
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have key : (3 : ℝ) ^ A ≤ ((2 : ℝ) ^ S - 3 ^ A) * M := by
    calc (3 : ℝ) ^ A = 3 ^ A * 1 := by ring
      _ ≤ 3 ^ A * (((S : ℝ) * log 2 - (A : ℝ) * log 3) * M) :=
        mul_le_mul_of_nonneg_left hb h3
      _ = (3 ^ A * ((S : ℝ) * log 2 - (A : ℝ) * log 3)) * M := by ring
      _ ≤ ((2 : ℝ) ^ S - 3 ^ A) * M := mul_le_mul_of_nonneg_right hlin hM
  have hcast : (((2 ^ S - 3 ^ A : ℕ)) : ℝ) = (2 : ℝ) ^ S - 3 ^ A := by
    rw [Nat.cast_sub hlt.le]; push_cast; ring
  have : ((3 ^ A : ℕ) : ℝ) ≤ (((2 ^ S - 3 ^ A) * M : ℕ) : ℝ) := by
    rw [Nat.cast_mul, hcast]; push_cast; exact key
  exact_mod_cast this

/-- **Approximants imply the scaled integer Rhin form.** -/
theorem scaledRhinForm_of_approximants (a : Approximants C c Q σ) (hσ : 1 < σ) (hQ : 1 ≤ Q)
    (hC : 0 < C) (hc : 1 ≤ 4 * c) (κ : ℕ) (hκ : Q ≤ σ ^ κ) (K : ℕ)
    (hK : 2 * C * (4 * c * σ ^ 2) ^ κ ≤ K) : ScaledRhinForm23 K κ := by
  intro A S _ hlt
  have hAS := exponent_lt A S hlt
  have hpos := linear_form_pos A S hlt
  have h := linear_form_poly_bound a hσ hQ hC hc κ hκ S A (by omega) (by omega)
  rw [abs_of_pos hpos] at h
  have hSk : (0 : ℝ) ≤ (S : ℝ) ^ κ := by positivity
  have hb : 1 ≤ ((S : ℝ) * log 2 - (A : ℝ) * log 3) * ((K * S ^ κ : ℕ) : ℝ) := by
    push_cast
    calc (1 : ℝ) ≤ ((S : ℝ) * log 2 - (A : ℝ) * log 3)
          * (2 * C * (4 * c * σ ^ 2) ^ κ * (S : ℝ) ^ κ) := h
      _ ≤ ((S : ℝ) * log 2 - (A : ℝ) * log 3) * ((K : ℝ) * (S : ℝ) ^ κ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hSk) hpos.le
  exact nat_bound_of_linear_form A S (K * S ^ κ) hlt hb

end CollatzAnalytic
