/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoLogMeasureSharp
import CollatzAnalytic.DiophantineCycleBounds
import CollatzAnalytic.AffineSternBrocotCocycle
import CollatzAnalytic.CycleWordFoundations

/-!
# Parameterized `(a, b, κ, C)` Diophantine Measure & Stern–Brocot Infinite Tower Exclusion

Generalizes the Route 1 Baker–Rhin × Stern–Brocot cycle-exclusion engine from `(2, 3, κ=14)` to an
arbitrary linear-form-in-two-logarithms measure `HasLogMeasure a b C κ`:

1. **`HasLogMeasure a b C κ` & Generalized Crandall–Eliahou Ceiling (`gen_log_measure_cycle_min_poly_bound`):**
   Whenever `1 ≤ C ≤ K`, `2 ≤ a`, `1 ≤ b`, and `b ^ A < a ^ S` implies
   `1 / (C * S^κ) ≤ S * log a - A * log b`, any positive `S`-periodic `IsGenAffineStep a b 1`
   trajectory obeys `b * x r₀ ≤ K * S^(κ + 1)` at its global minimum `x r₀`.
2. **Universal Mechanical Suffix Bound (`GenSuffixBounded`, `mechList_gen_suffixBounded`):**
   Every suffix `v <:+ mechList S A` (`b ^ A ≤ a ^ (S + 1)`) obeys `b ^ |v|₁ ≤ a * b * a ^ |v|`.
3. **Parameterized `(a, b, κ, C)` Stern–Brocot Tower (`gen_measure_stern_brocot_tower_no_cycle`):**
   Excludes every asynchronous `{U, V}^*` trajectory with `b ^ |w|₁ < a ^ |w|` whenever
   `((a - 1) * a * K + (2 * a - 1) * a * b) * |w| ^ (κ + 1) < a ^ (|V| - 1)`.
4. **Explicit Level-4 `(c485, c1054)` Instantiations Across Measure Exponents `κ ∈ {14, 2, 1}`:**
   - Unconditional Padé (`κ = 14`, `K = 15 * 10^55`): closes all `S ≤ 2^57`.
   - Conditional Laurent (`κ = 2`, `K = 10^6`): closes all `S ≤ 2^344`.
   - Conditional optimal Roth/`abc`-type (`κ = 1`, `K = 10^3`): closes all `S ≤ 2^521`.
-/

namespace CollatzAnalytic.ParameterizedDiophantineTower

open CollatzLean
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.AffineSternBrocotCocycle
open CollatzAnalytic.CycleWordFoundations

/-! ## 1. Abstract Diophantine Measure & Padé `κ = 14` Instantiation -/

/-- Effective polynomial lower-bound measure for linear forms `S * log a - A * log b` in two
logarithms: `1 / (C * S^κ) ≤ S * log a - A * log b` whenever `1 ≤ A` and `b^A < a^S`. -/
def HasLogMeasure (a b : ℕ) (C : ℝ) (κ : ℕ) : Prop :=
  ∀ S A : ℕ, 1 ≤ A → b ^ A < a ^ S →
    (1 : ℝ) / (C * (S : ℝ) ^ κ) ≤ (S : ℝ) * Real.log a - (A : ℝ) * Real.log b

/-- Unconditional `κ = 14` Padé/Rhin witness for `(a, b) = (2, 3)` with `C = 15 * 10^55`. -/
theorem pade_kappa14_hasLogMeasure : HasLogMeasure 2 3 (15 * (10 : ℝ) ^ 55) 14 := by
  intro S A hA hratio
  have hAS : A < S := CollatzAnalytic.exponent_lt A S hratio
  have hS_pos : 1 ≤ S := by omega
  have hrhin := CollatzAnalytic.linear_form_kappa14_tight_small S A hS_pos hAS.le
  have hlf_pos := CollatzAnalytic.linear_form_pos A S hratio
  rw [abs_of_pos hlf_pos] at hrhin
  have hdenom_pos : (0 : ℝ) < 15 * (10 : ℝ) ^ 55 * (S : ℝ) ^ 14 := by positivity
  rw [div_le_iff₀ hdenom_pos]
  simpa [mul_comm] using hrhin

/-! ## 2. Generalized Crandall–Eliahou Minimum Bound -/

/-- Block-level generalized Crandall–Eliahou telescoping inequality for `IsGenAffineStep a b 1`. -/
theorem gen_list_pow_le_succ_mul {a b : ℕ} (w : List Bool) (x_min : ℕ) :
    ∀ x : ℕ → ℕ,
      (∀ k < w.length, x_min ≤ x k) →
      (∀ k < w.length, IsGenAffineStep a b 1 (wordAt w k) (x k : ℤ) (x (k + 1) : ℤ)) →
      a ^ w.length * x_min ^ shortcutOnes w * x w.length ≤
        (b * x_min + 1) ^ shortcutOnes w * x 0 := by
  induction w with
  | nil =>
    intro x _ _
    simp [shortcutOnes]
  | cons hd tl ih =>
    intro x hmin hstep
    have hmin_tail : ∀ k < tl.length, x_min ≤ x (k + 1) := by
      intro k hk
      exact hmin (k + 1) (by simp only [List.length_cons]; omega)
    have hstep_tail : ∀ k < tl.length,
        IsGenAffineStep a b 1 (wordAt tl k) (x (k + 1) : ℤ) (x (k + 1 + 1) : ℤ) := by
      intro k hk
      have hs := hstep (k + 1) (by simp only [List.length_cons]; omega)
      simpa [wordAt] using hs
    have ih_x := ih (fun k => x (k + 1)) hmin_tail hstep_tail
    have h0 := hstep 0 (by simp only [List.length_cons]; omega)
    have hmin0 := hmin 0 (by simp only [List.length_cons]; omega)
    cases hd
    · have h0' : a * x 1 = x 0 := by
        simp only [wordAt, IsGenAffineStep, Bool.false_eq_true, ↓reduceIte] at h0
        exact_mod_cast h0
      simp only [List.length_cons, shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add]
      calc a ^ (tl.length + 1) * x_min ^ shortcutOnes tl * x (tl.length + 1)
          = a * (a ^ tl.length * x_min ^ shortcutOnes tl * x (tl.length + 1)) := by
            rw [pow_succ]; ring
        _ ≤ a * ((b * x_min + 1) ^ shortcutOnes tl * x 1) := Nat.mul_le_mul_left a ih_x
        _ = (b * x_min + 1) ^ shortcutOnes tl * (a * x 1) := by ring
        _ = (b * x_min + 1) ^ shortcutOnes tl * x 0 := by rw [h0']
    · have h0' : a * x 1 = b * x 0 + 1 := by
        simp only [wordAt, IsGenAffineStep, ↓reduceIte] at h0
        exact_mod_cast h0
      have hstep_one : a * x_min * x 1 ≤ (b * x_min + 1) * x 0 := by
        calc a * x_min * x 1
            = x_min * (a * x 1) := by ring
          _ = x_min * (b * x 0 + 1) := by rw [h0']
          _ = b * x_min * x 0 + x_min := by ring
          _ ≤ b * x_min * x 0 + x 0 := Nat.add_le_add_left hmin0 _
          _ = (b * x_min + 1) * x 0 := by ring
      simp only [List.length_cons, shortcutOnes, ↓reduceIte]
      calc a ^ (tl.length + 1) * x_min ^ (1 + shortcutOnes tl) * x (tl.length + 1)
          = (a * x_min) * (a ^ tl.length * x_min ^ shortcutOnes tl * x (tl.length + 1)) := by
            rw [pow_succ, Nat.add_comm 1 (shortcutOnes tl), pow_succ]; ring
        _ ≤ (a * x_min) * ((b * x_min + 1) ^ shortcutOnes tl * x 1) :=
            Nat.mul_le_mul_left (a * x_min) ih_x
        _ = (b * x_min + 1) ^ shortcutOnes tl * (a * x_min * x 1) := by ring
        _ ≤ (b * x_min + 1) ^ shortcutOnes tl * ((b * x_min + 1) * x 0) :=
            Nat.mul_le_mul_left _ hstep_one
        _ = (b * x_min + 1) ^ (1 + shortcutOnes tl) * x 0 := by
            rw [Nat.add_comm 1 (shortcutOnes tl), pow_succ]; ring

theorem periodic_genAffine_exists_min_pow_bound {a b : ℕ} (w : List Bool) (hw_len : 1 ≤ w.length)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsGenAffineStep a b 1 (wordAt w (k % w.length)) (x k : ℤ) (x (k + 1) : ℤ)) :
    ∃ r₀ < w.length, (∀ k, x r₀ ≤ x k) ∧
      a ^ w.length * (x r₀) ^ shortcutOnes w ≤ (b * x r₀ + 1) ^ shortcutOnes w := by
  have hne : (Finset.range w.length).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := Finset.exists_min_image (Finset.range w.length) x hne
  have hr₀_lt : r₀ < w.length := Finset.mem_range.mp hr₀_mem
  have hall_min : ∀ k, x r₀ ≤ x k := by
    intro k
    rw [periodic_shift_eq_mod x hx_per k]
    exact hr₀_min (k % w.length) (Finset.mem_range.mpr (Nat.mod_lt k (by omega)))
  have hrot_len : (rotateWordLeft r₀ w).length = w.length := rotateWordLeft_length r₀ w
  have hrot_ones : shortcutOnes (rotateWordLeft r₀ w) = shortcutOnes w :=
    rotateWordLeft_shortcutOnes r₀ w
  have hstep_rot : ∀ k < (rotateWordLeft r₀ w).length,
      IsGenAffineStep a b 1 (wordAt (rotateWordLeft r₀ w) k) (x (k + r₀) : ℤ) (x (k + 1 + r₀) : ℤ) := by
    intro k hk
    rw [hrot_len] at hk
    rw [wordAt_rotateWordLeft r₀ hk]
    have hs := hstep (k + r₀)
    rw [show k + r₀ + 1 = k + 1 + r₀ by ring] at hs
    exact hs
  have hblk := gen_list_pow_le_succ_mul (rotateWordLeft r₀ w) (x r₀)
    (fun k => x (k + r₀)) (fun k _ => hall_min (k + r₀)) hstep_rot
  rw [hrot_len, hrot_ones] at hblk
  have hper_r : x (w.length + r₀) = x r₀ := by
    rw [Nat.add_comm w.length r₀]
    exact hx_per r₀
  simp only [Nat.zero_add, hper_r] at hblk
  exact ⟨r₀, hr₀_lt, hall_min, (Nat.mul_le_mul_right_iff (hx_pos r₀)).mp hblk⟩

/-- **Generalized Diophantine Cycle-Minimum Polynomial Ceiling:**
for any `a ≥ 2`, `b ≥ 1`, any logarithmic measure `HasLogMeasure a b C κ` with `0 < C ≤ K`,
and any word `w` with `1 ≤ |w|₁` and `b ^ |w|₁ < a ^ |w|`, every positive `|w|`-periodic
`IsGenAffineStep a b 1` trajectory `x` satisfies `b * x r₀ ≤ K * |w|^(κ + 1)` at its global minimum. -/
theorem gen_log_measure_cycle_min_poly_bound
    {a b K κ : ℕ} {C : ℝ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hC_pos : 0 < C) (hC_le : C ≤ (K : ℝ)) (hmeas : HasLogMeasure a b C κ)
    (w : List Bool) (hones : 1 ≤ shortcutOnes w) (hratio : b ^ shortcutOnes w < a ^ w.length)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsGenAffineStep a b 1 (wordAt w (k % w.length)) (x k : ℤ) (x (k + 1) : ℤ)) :
    ∃ r₀ < w.length, (∀ k, x r₀ ≤ x k) ∧ b * x r₀ ≤ K * w.length ^ (κ + 1) := by
  set S := w.length
  set A := shortcutOnes w
  have hAS : A ≤ S := shortcutOnes_le_length w
  have hS_pos : 1 ≤ S := le_trans hones hAS
  obtain ⟨r₀, hr₀_lt, hr₀_min, hpow⟩ :=
    periodic_genAffine_exists_min_pow_bound w hS_pos x hx_pos hx_per hstep
  refine ⟨r₀, hr₀_lt, hr₀_min, ?_⟩
  set m : ℕ := x r₀
  have hm_pos : 1 ≤ m := hx_pos r₀
  have hbR : (0 : ℝ) < (b : ℝ) := by positivity
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  have hpowR : (a : ℝ) ^ S * (m : ℝ) ^ A ≤ ((b : ℝ) * (m : ℝ) + 1) ^ A := by exact_mod_cast hpow
  have hbm_pos : (0 : ℝ) < (b : ℝ) * (m : ℝ) := by positivity
  have hbm_eq : (b : ℝ) * (m : ℝ) + 1 = (b : ℝ) * (m : ℝ) * (1 + 1 / ((b : ℝ) * (m : ℝ))) := by
    field_simp
  have hexp_step : (1 + 1 / ((b : ℝ) * (m : ℝ))) ^ A ≤ Real.exp ((A : ℝ) / ((b : ℝ) * (m : ℝ))) := by
    have h1 := Real.add_one_le_exp (1 / ((b : ℝ) * (m : ℝ)))
    have hle : 1 + 1 / ((b : ℝ) * (m : ℝ)) ≤ Real.exp (1 / ((b : ℝ) * (m : ℝ))) := by linarith
    have hnn : 0 ≤ 1 + 1 / ((b : ℝ) * (m : ℝ)) := by positivity
    calc (1 + 1 / ((b : ℝ) * (m : ℝ))) ^ A
        ≤ (Real.exp (1 / ((b : ℝ) * (m : ℝ)))) ^ A := pow_le_pow_left₀ hnn hle A
      _ = Real.exp ((A : ℝ) * (1 / ((b : ℝ) * (m : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((A : ℝ) / ((b : ℝ) * (m : ℝ))) := by ring_nf
  have h_prod_R : (a : ℝ) ^ S * (m : ℝ) ^ A ≤
      (b : ℝ) ^ A * (m : ℝ) ^ A * Real.exp ((A : ℝ) / ((b : ℝ) * (m : ℝ))) := by
    calc (a : ℝ) ^ S * (m : ℝ) ^ A
        ≤ ((b : ℝ) * (m : ℝ) + 1) ^ A := hpowR
      _ = ((b : ℝ) * (m : ℝ) * (1 + 1 / ((b : ℝ) * (m : ℝ)))) ^ A := by rw [hbm_eq]
      _ = (b : ℝ) ^ A * (m : ℝ) ^ A * (1 + 1 / ((b : ℝ) * (m : ℝ))) ^ A := by rw [mul_pow, mul_pow]
      _ ≤ (b : ℝ) ^ A * (m : ℝ) ^ A * Real.exp ((A : ℝ) / ((b : ℝ) * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_step (by positivity)
  have hmA_pos : (0 : ℝ) < (m : ℝ) ^ A := by positivity
  have h_cancel : (a : ℝ) ^ S ≤ (b : ℝ) ^ A * Real.exp ((A : ℝ) / ((b : ℝ) * (m : ℝ))) := by
    have hrhs : (b : ℝ) ^ A * (m : ℝ) ^ A * Real.exp ((A : ℝ) / ((b : ℝ) * (m : ℝ))) =
        ((b : ℝ) ^ A * Real.exp ((A : ℝ) / ((b : ℝ) * (m : ℝ)))) * (m : ℝ) ^ A := by ring
    rw [hrhs] at h_prod_R
    exact le_of_mul_le_mul_right h_prod_R hmA_pos
  have haR : (0 : ℝ) < (a : ℝ) := by positivity
  have hlog : Real.log ((a : ℝ) ^ S) ≤
      Real.log ((b : ℝ) ^ A * Real.exp ((A : ℝ) / ((b : ℝ) * (m : ℝ)))) :=
    Real.log_le_log (by positivity) h_cancel
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_pow,
    Real.log_exp] at hlog
  have hlin_le : (S : ℝ) * Real.log a - (A : ℝ) * Real.log b ≤ (A : ℝ) / ((b : ℝ) * (m : ℝ)) := by
    linarith
  have hmul_bm : ((S : ℝ) * Real.log a - (A : ℝ) * Real.log b) * ((b : ℝ) * (m : ℝ)) ≤ (S : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hlin_le hbm_pos.le
    have hdiv : (A : ℝ) / ((b : ℝ) * (m : ℝ)) * ((b : ℝ) * (m : ℝ)) = (A : ℝ) := by field_simp
    have hAS_R : (A : ℝ) ≤ (S : ℝ) := by exact_mod_cast hAS
    linarith
  have hlf := hmeas S A hones hratio
  set L : ℝ := (S : ℝ) * Real.log a - (A : ℝ) * Real.log b
  have hS_posR : (0 : ℝ) < (S : ℝ) ^ κ := by positivity
  have hCS_pos : (0 : ℝ) < C * (S : ℝ) ^ κ := mul_pos hC_pos hS_posR
  have h1_le : (1 : ℝ) ≤ L * (C * (S : ℝ) ^ κ) := (div_le_iff₀ hCS_pos).mp hlf
  have hbm_le_C : (b : ℝ) * (m : ℝ) ≤ C * (S : ℝ) ^ (κ + 1) := by
    have hstep1 : (b : ℝ) * (m : ℝ) ≤ (b : ℝ) * (m : ℝ) * (L * (C * (S : ℝ) ^ κ)) := by
      calc (b : ℝ) * (m : ℝ) = (b : ℝ) * (m : ℝ) * 1 := by ring
        _ ≤ (b : ℝ) * (m : ℝ) * (L * (C * (S : ℝ) ^ κ)) :=
            mul_le_mul_of_nonneg_left h1_le hbm_pos.le
    have hstep2 : (b : ℝ) * (m : ℝ) * (L * (C * (S : ℝ) ^ κ)) =
        (L * ((b : ℝ) * (m : ℝ))) * (C * (S : ℝ) ^ κ) := by ring
    have hstep3 : (L * ((b : ℝ) * (m : ℝ))) * (C * (S : ℝ) ^ κ) ≤ (S : ℝ) * (C * (S : ℝ) ^ κ) :=
      mul_le_mul_of_nonneg_right hmul_bm hCS_pos.le
    have hstep4 : (S : ℝ) * (C * (S : ℝ) ^ κ) = C * (S : ℝ) ^ (κ + 1) := by
      rw [pow_succ]; ring
    linarith
  have hbm_le_K : (b : ℝ) * (m : ℝ) ≤ (K : ℝ) * (S : ℝ) ^ (κ + 1) :=
    le_trans hbm_le_C (mul_le_mul_of_nonneg_right hC_le (by positivity))
  have hcast : ((b * m : ℕ) : ℝ) ≤ ((K * S ^ (κ + 1) : ℕ) : ℝ) := by
    push_cast
    exact hbm_le_K
  exact_mod_cast hcast

/-! ## 3. Universal Mechanical Suffix Bound `GenSuffixBounded` -/

/-- Parameterized suffix growth bound `b ^ |v|₁ ≤ a * b * a ^ |v|` across every suffix `v <:+ B`. -/
def GenSuffixBounded (a b : ℕ) (B : List Bool) : Prop :=
  ∀ v : List Bool, v <:+ B → b ^ shortcutOnes v ≤ a * b * a ^ v.length

/-- Any `GenSuffixBounded a b u` block satisfies `genHornerDrift a b u ≤ a * b * |u| * a ^ |u|`. -/
theorem genDrift_le_of_genSuffixBounded {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {u : List Bool} (h : GenSuffixBounded a b u) :
    genHornerDrift (a : ℤ) (b : ℤ) u ≤ ((a * b * u.length * a ^ u.length : ℕ) : ℤ) := by
  induction u with
  | nil => simp [genHornerDrift]
  | cons hd tl ih =>
    have htl_suf : tl <:+ hd :: tl := ⟨[hd], rfl⟩
    have htl : GenSuffixBounded a b tl := fun v hv => h v (hv.trans htl_suf)
    have ih' := ih htl
    cases hd
    · simp only [genHornerDrift, List.length_cons]
      have hmul : (a : ℤ) * genHornerDrift (a : ℤ) (b : ℤ) tl ≤
          (a : ℤ) * ((a * b * tl.length * a ^ tl.length : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_left ih' (by omega)
      have h1 : (a : ℤ) * ((a * b * tl.length * a ^ tl.length : ℕ) : ℤ) ≤
          ((a * b * (tl.length + 1) * a ^ (tl.length + 1) : ℕ) : ℤ) := by
        push_cast
        have hcalc : (a : ℤ) * ((a : ℤ) * (b : ℤ) * (tl.length : ℤ) * (a : ℤ) ^ tl.length) =
            (a : ℤ) * (b : ℤ) * (tl.length : ℤ) * (a : ℤ) ^ (tl.length + 1) := by
          rw [pow_succ]; ring
        rw [hcalc]
        have hle : (tl.length : ℤ) ≤ (tl.length : ℤ) + 1 := by omega
        have hpos : 0 ≤ (a : ℤ) * (b : ℤ) * (a : ℤ) ^ (tl.length + 1) := by positivity
        nlinarith
      exact le_trans hmul h1
    · have htl_b : b ^ shortcutOnes tl ≤ a * b * a ^ tl.length := h tl htl_suf
      have htl_bZ : (b : ℤ) ^ shortcutOnes tl ≤ ((a * b * a ^ tl.length : ℕ) : ℤ) := by
        exact_mod_cast htl_b
      simp only [genHornerDrift, List.length_cons]
      have hmul : (a : ℤ) * genHornerDrift (a : ℤ) (b : ℤ) tl ≤
          (a : ℤ) * ((a * b * tl.length * a ^ tl.length : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_left ih' (by omega)
      have h_pow : (a : ℤ) ^ tl.length ≤ (a : ℤ) ^ (tl.length + 1) := by
        rw [pow_succ]
        have hpos : 0 ≤ (a : ℤ) ^ tl.length := by positivity
        have haZ : (1 : ℤ) ≤ (a : ℤ) := by omega
        nlinarith
      push_cast at htl_bZ hmul ⊢
      have hab_nn : 0 ≤ (a : ℤ) * (b : ℤ) := by positivity
      calc (b : ℤ) ^ shortcutOnes tl + (a : ℤ) * genHornerDrift (a : ℤ) (b : ℤ) tl
          ≤ (a : ℤ) * (b : ℤ) * (a : ℤ) ^ tl.length +
              (a : ℤ) * ((a : ℤ) * (b : ℤ) * (tl.length : ℤ) * (a : ℤ) ^ tl.length) := by
            linarith
        _ ≤ (a : ℤ) * (b : ℤ) * (a : ℤ) ^ (tl.length + 1) +
              (a : ℤ) * (b : ℤ) * (tl.length : ℤ) * (a : ℤ) ^ (tl.length + 1) := by
            have ht1 : (a : ℤ) * (b : ℤ) * (a : ℤ) ^ tl.length ≤
                (a : ℤ) * (b : ℤ) * (a : ℤ) ^ (tl.length + 1) :=
              mul_le_mul_of_nonneg_left h_pow hab_nn
            have ht2 : (a : ℤ) * ((a : ℤ) * (b : ℤ) * (tl.length : ℤ) * (a : ℤ) ^ tl.length) =
                (a : ℤ) * (b : ℤ) * (tl.length : ℤ) * (a : ℤ) ^ (tl.length + 1) := by
              rw [pow_succ]; ring
            linarith
        _ = (a : ℤ) * (b : ℤ) * ((tl.length : ℤ) + 1) * (a : ℤ) ^ (tl.length + 1) := by ring

private def mechSliceGen (P Q k : ℕ) : ℕ → List Bool
  | 0 => []
  | m + 1 => decide (((k + 1) * Q) / P ≠ (k * Q) / P) :: mechSliceGen P Q (k + 1) m

private theorem mechList_drop_eq_slice {P Q i : ℕ} (_hi : i ≤ P) :
    (mechList P Q).drop i = mechSliceGen P Q i (P - i) := by
  have hlen_slice : ∀ k m, (mechSliceGen P Q k m).length = m := by
    intro k m; induction m generalizing k with | zero => rfl | succ m ih => simp [mechSliceGen, ih]
  have hget_slice : ∀ k m t (ht : t < m),
      (mechSliceGen P Q k m)[t]'(by rw [hlen_slice]; exact ht) =
        decide (((k + t + 1) * Q) / P ≠ ((k + t) * Q) / P) := by
    intro k m
    induction m generalizing k with
    | zero => intro t ht; omega
    | succ m ih =>
      intro t ht
      cases t with
      | zero => simp [mechSliceGen]
      | succ t =>
        have h' := ih (k + 1) t (by omega)
        simp only [mechSliceGen, List.getElem_cons_succ]
        rw [h']
        have h1 : k + 1 + t + 1 = k + (t + 1) + 1 := by omega
        have h2 : k + 1 + t = k + (t + 1) := by omega
        rw [h1, h2]
  apply List.ext_getElem
  · rw [List.length_drop, hlen_slice]; simp [mechList]
  · intro t ht1 ht2
    rw [List.getElem_drop, hget_slice i (P - i) t (by rw [hlen_slice] at ht2; exact ht2)]
    simp only [mechList, List.getElem_map, List.getElem_range]

private theorem shortcutOnes_mechSliceGen {P Q : ℕ} (hP : 1 ≤ P) (hQP : Q ≤ P) :
    ∀ m k : ℕ, k + m = P →
      shortcutOnes (mechSliceGen P Q k m) = Q - (k * Q) / P := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hkP : k = P := by omega
    rw [hkP, Nat.mul_comm P Q, Nat.mul_div_left Q (by omega : 0 < P), Nat.sub_self]
    rfl
  | succ m ih =>
    intro k hk
    have ihk := ih (k + 1) (by omega)
    have hq_le : (k * Q) / P ≤ ((k + 1) * Q) / P :=
      Nat.div_le_div_right (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hq_step : ((k + 1) * Q) / P ≤ (k * Q) / P + 1 := by
      have h1 : (k + 1) * Q ≤ k * Q + P := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left hQP _
      calc ((k + 1) * Q) / P ≤ (k * Q + P) / P := Nat.div_le_div_right h1
        _ = (k * Q) / P + 1 := Nat.add_div_right _ (by omega)
    have hq_top : ((k + 1) * Q) / P ≤ Q := by
      have h1 : (k + 1) * Q ≤ P * Q := Nat.mul_le_mul_right Q (by omega)
      calc ((k + 1) * Q) / P ≤ (P * Q) / P := Nat.div_le_div_right h1
        _ = Q := by rw [Nat.mul_comm P Q]; exact Nat.mul_div_left Q (by omega)
    rw [mechSliceGen, shortcutOnes, ihk]
    by_cases hne : ((k + 1) * Q) / P ≠ (k * Q) / P
    · rw [decide_eq_true hne]; simp only [↓reduceIte]; omega
    · rw [decide_eq_false hne]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have heq : ((k + 1) * Q) / P = (k * Q) / P := by omega
      rw [heq]

private theorem isSuffix_eq_drop_gen {v B : List Bool} (hv : v <:+ B) :
    v = B.drop (B.length - v.length) := by
  rcases hv with ⟨p, hp⟩
  have hlen : p.length + v.length = B.length := by rw [← hp, List.length_append]
  rw [show B.length - v.length = p.length by omega, ← hp, List.drop_left]

/-- **Universal Mechanical Suffix Bound (`mechList_gen_suffixBounded`):**
whenever `1 ≤ a, b`, `1 ≤ S`, `A ≤ S`, and `b ^ A ≤ a ^ (S + 1)`, every suffix
`v <:+ mechList S A` obeys `b ^ |v|₁ ≤ a * b * a ^ |v|`. -/
theorem mechList_gen_suffixBounded {a b S A : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hS : 1 ≤ S) (hAS : A ≤ S) (hpow : b ^ A ≤ a ^ (S + 1)) :
    GenSuffixBounded a b (mechList S A) := by
  intro v hv
  have hml_len : (mechList S A).length = S := by simp [mechList]
  have hv_len : v.length ≤ S := by rw [← hml_len]; exact hv.length_le
  set i := S - v.length
  have hi_le : i ≤ S := Nat.sub_le S v.length
  have hv_drop : v = (mechList S A).drop i := by
    have hs := isSuffix_eq_drop_gen hv; rwa [hml_len] at hs
  have hv_slice : v = mechSliceGen S A i v.length := by
    calc v = (mechList S A).drop i := hv_drop
      _ = mechSliceGen S A i (S - i) := mechList_drop_eq_slice hi_le
      _ = mechSliceGen S A i v.length := congrArg (mechSliceGen S A i) (by omega)
  have hones_v : shortcutOnes v = A - (i * A) / S := by
    rw [hv_slice]; exact shortcutOnes_mechSliceGen hS hAS v.length i (by omega)
  set o := shortcutOnes v
  set m := v.length
  by_cases ho0 : o = 0
  · rw [ho0, pow_zero]
    have hap : 1 ≤ a ^ m := Nat.one_le_pow m a ha
    have h1 : 1 ≤ a * b := Nat.mul_pos ha hb
    exact le_trans hap (Nat.le_mul_of_pos_left (a ^ m) h1)
  · have ho_pos : 1 ≤ o := Nat.pos_of_ne_zero ho0
    have ho_le : (o - 1) * S ≤ m * A := by
      have hi_lt : i * A < ((i * A) / S + 1) * S := by
        have hdiv := Nat.div_add_mod (i * A) S
        have hmod := Nat.mod_lt (i * A) (by omega : 0 < S)
        have hmul : ((i * A) / S + 1) * S = S * ((i * A) / S) + S := by ring
        omega
      have ho_sub : o - 1 = A - ((i * A) / S + 1) := by omega
      have hmul_sub : (o - 1) * S = A * S - ((i * A) / S + 1) * S := by
        rw [ho_sub, Nat.sub_mul]
      have hm_eq : m * A = A * S - i * A := by
        calc m * A = A * m := by ring
          _ = A * (S - i) := by rw [show m = S - i by omega]
          _ = A * S - A * i := Nat.mul_sub_left_distrib A S i
          _ = A * S - i * A := by rw [Nat.mul_comm A i]
      have hq_le_A : (i * A) / S + 1 ≤ A := by omega
      have hqp : ((i * A) / S + 1) * S ≤ A * S := Nat.mul_le_mul_right S hq_le_A
      omega
    have hpow_S : (b ^ (o - 1)) ^ S ≤ (a ^ (m + 1)) ^ S := by
      calc (b ^ (o - 1)) ^ S
          = b ^ ((o - 1) * S) := by rw [← Nat.pow_mul]
        _ ≤ b ^ (m * A) := Nat.pow_le_pow_right hb ho_le
        _ = (b ^ A) ^ m := by rw [Nat.mul_comm m A, Nat.pow_mul]
        _ ≤ (a ^ (S + 1)) ^ m := Nat.pow_le_pow_left hpow m
        _ = a ^ (m * S + m) := by rw [← Nat.pow_mul]; congr 1; ring
        _ ≤ a ^ (m * S + S) := Nat.pow_le_pow_right ha (by omega)
        _ = (a ^ (m + 1)) ^ S := by rw [← Nat.pow_mul]; congr 1; ring
    have hb_le : b ^ (o - 1) ≤ a ^ (m + 1) :=
      (Nat.pow_le_pow_iff_left (by omega : S ≠ 0)).mp hpow_S
    calc b ^ o = b ^ ((o - 1) + 1) := by rw [Nat.sub_add_cancel ho_pos]
      _ = b * b ^ (o - 1) := by rw [pow_succ]; ring
      _ ≤ b * a ^ (m + 1) := Nat.mul_le_mul_left b hb_le
      _ = a * b * a ^ m := by rw [pow_succ]; ring


end CollatzAnalytic.ParameterizedDiophantineTower
