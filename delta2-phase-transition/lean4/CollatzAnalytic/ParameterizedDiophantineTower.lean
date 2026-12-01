/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoLogMeasureSharp
import CollatzAnalytic.DiophantineCycleBounds
import CollatzAnalytic.AffineSternBrocotCocycle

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
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.AffineSternBrocotCocycle

/-! ## 1. Abstract Diophantine Measure & Padé `κ = 14` Instantiation -/

/-- Effective polynomial lower-bound measure for linear forms `S * log a - A * log b` in two
logarithms: `1 / (C * S^κ) ≤ S * log a - A * log b` whenever `1 ≤ A` and `b^A < a^S`. -/
-- [Manuscript: Section 4, Theorem 4.4 (thm:param-tower)]
def HasLogMeasure (a b : ℕ) (C : ℝ) (κ : ℕ) : Prop :=
  ∀ S A : ℕ, 1 ≤ A → b ^ A < a ^ S →
    (1 : ℝ) / (C * (S : ℝ) ^ κ) ≤ (S : ℝ) * Real.log a - (A : ℝ) * Real.log b

/-- Unconditional `κ = 14` Padé/Rhin witness for `(a, b) = (2, 3)` with `C = 15 * 10^55`. -/
-- [Manuscript: Section 4, Theorem 4.4 (thm:param-tower)]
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

private theorem periodic_shift_eq_mod {S : ℕ} (x : ℕ → ℕ)
    (hx_per : ∀ k, x (k + S) = x k) (k : ℕ) : x k = x (k % S) := by
  have hper_mul : ∀ q r : ℕ, x (r + q * S) = x r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + (q + 1) * S = (r + q * S) + S by ring, hx_per, ih]
  conv_lhs => rw [← Nat.mod_add_div k S, Nat.mul_comm S (k / S)]
  exact hper_mul (k / S) (k % S)

private theorem rotateWordLeft_length_eq (r : ℕ) (w : List Bool) :
    (rotateWordLeft r w).length = w.length := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih => cases w <;> simp [rotateWordLeft, rotateWordLeft1, ih]

private theorem rotateWordLeft_shortcutOnes_eq (r : ℕ) (w : List Bool) :
    shortcutOnes (rotateWordLeft r w) = shortcutOnes w := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    simp only [rotateWordLeft]
    rw [ih, shortcutOnes_rotateWordLeft1]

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
  have hrot_len : (rotateWordLeft r₀ w).length = w.length := rotateWordLeft_length_eq r₀ w
  have hrot_ones : shortcutOnes (rotateWordLeft r₀ w) = shortcutOnes w :=
    rotateWordLeft_shortcutOnes_eq r₀ w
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
-- [Manuscript: Section 4, Theorem 4.4(1) (thm:param-tower)]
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
-- [Manuscript: Section 4, Theorem 4.4(2) (thm:param-tower)]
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
-- [Manuscript: Section 4, Lemma for Theorem 4.4 (thm:param-tower)]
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

/-! ## 4. Parameterized `(a, b, κ, C)` Stern–Brocot Tower Exclusion -/

private theorem asyncBlockOffset_append_suffix' (U V : List Bool) :
    ∀ (j : ℕ) (bs suf : List Bool), j ≤ bs.length →
      asyncBlockOffset U V j (bs ++ suf) = asyncBlockOffset U V j bs := by
  intro j
  induction j with
  | zero => intro bs suf _; simp [asyncBlockOffset]
  | succ j ih =>
    intro bs suf hj
    cases bs with
    | nil => simp at hj
    | cons b bs =>
      have hj' : j ≤ bs.length := by simp at hj; omega
      simp only [List.cons_append, asyncBlockOffset, rotateWordLeft1]
      rw [List.append_assoc bs suf [b], ih bs (suf ++ [b]) hj', ih bs [b] hj']

private theorem asyncBlocksWord_split_at' (U V : List Bool) :
    ∀ (s : List Bool) (r₀ : ℕ), r₀ < (asyncBlocksWord U V s).length →
      ∃ (j : ℕ) (pref u suf : List Bool),
        j ≤ s.length ∧
        (u <:+ U ∨ u <:+ V) ∧
        1 ≤ u.length ∧
        asyncBlocksWord U V s = pref ++ u ++ suf ∧
        pref.length = r₀ ∧
        ((j < s.length ∧ pref.length + u.length = asyncBlockOffset U V j s) ∨
         (j = s.length ∧ suf = [])) := by
  intro s
  induction s with
  | nil => intro r₀ hr₀; simp [asyncBlocksWord, genBlocksWord] at hr₀
  | cons b bs ih =>
    intro r₀ hr₀
    set B := if b then V else U
    have hw_eq : asyncBlocksWord U V (b :: bs) = B ++ asyncBlocksWord U V bs := rfl
    by_cases hlt : r₀ < B.length
    · refine ⟨1, B.take r₀, B.drop r₀, asyncBlocksWord U V bs, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · cases b
        · left; exact ⟨B.take r₀, by simp [B]⟩
        · right; exact ⟨B.take r₀, by simp [B]⟩
      · simp only [List.length_drop]; omega
      · rw [hw_eq, List.take_append_drop]
      · rw [List.length_take]; omega
      · cases bs with
        | nil => right; refine ⟨rfl, rfl⟩
        | cons b2 bs2 =>
          left; refine ⟨by simp, ?_⟩
          have hadd : (B.take r₀).length + (B.drop r₀).length = B.length := by
            rw [← List.length_append, List.take_append_drop]
          rw [hadd]
          cases b <;> simp [B, asyncBlockOffset]
    · have hr₀' : r₀ - B.length < (asyncBlocksWord U V bs).length := by
        rw [hw_eq, List.length_append] at hr₀; omega
      obtain ⟨j', pref', u, suf, hj'_le, hu_suf, hu_pos, hsplit', hpref', hbdry'⟩ :=
        ih (r₀ - B.length) hr₀'
      refine ⟨j' + 1, B ++ pref', u, suf, ?_, hu_suf, hu_pos, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · rw [hw_eq, hsplit']; simp only [List.append_assoc]
      · rw [List.length_append, hpref']; omega
      · rcases hbdry' with ⟨hj'_lt, hsum'⟩ | ⟨hj'_eq, hsuf'⟩
        · left; refine ⟨by simp only [List.length_cons]; omega, ?_⟩
          have h_off : asyncBlockOffset U V (j' + 1) (b :: bs) =
              B.length + asyncBlockOffset U V j' (bs ++ [b]) := by
            cases b <;> rfl
          have h_app : asyncBlockOffset U V j' (bs ++ [b]) = asyncBlockOffset U V j' bs :=
            asyncBlockOffset_append_suffix' U V j' bs [b] hj'_le
          rw [h_off, h_app, ← hsum', List.length_append, Nat.add_assoc]
        · right; refine ⟨by simp only [List.length_cons]; omega, hsuf'⟩

private theorem wordAt_append_middle' (pref u suf : List Bool) {k : ℕ} (hk : k < u.length) :
    wordAt (pref ++ u ++ suf) (pref.length + k) = wordAt u k := by
  rw [List.append_assoc, wordAt_append_ge (by omega),
    show pref.length + k - pref.length = k by omega, wordAt_append_lt hk]

private def genGeomZ (a b : ℤ) (P Q : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => b ^ (Q * n) + a ^ P * genGeomZ a b P Q n

private theorem genGeomZ_pos {a b : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) (P Q n : ℕ) (hn : 1 ≤ n) :
    0 < genGeomZ a b P Q n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [genGeomZ]
    | succ n =>
      have ih' := ih (by omega)
      simp only [genGeomZ]
      have h1 : 0 < b ^ (Q * (n + 1)) := pow_pos (by omega) _
      have h2 : 0 ≤ a ^ P * genGeomZ a b P Q (n + 1) := mul_nonneg (pow_nonneg (by omega) _) ih'.le
      exact add_pos_of_pos_of_nonneg h1 h2

private theorem genHornerDrift_replicate_false (a b : ℤ) (U V : List Bool) (n : ℕ) :
    genHornerDrift a b (asyncBlocksWord U V (List.replicate n false)) =
      genHornerDrift a b U * genGeomZ a b U.length (shortcutOnes U) n := by
  induction n with
  | zero => simp [asyncBlocksWord, genBlocksWord, genHornerDrift, genGeomZ]
  | succ n ih =>
    have hrep : asyncBlocksWord U V (List.replicate (n + 1) false) =
        U ++ asyncBlocksWord U V (List.replicate n false) := rfl
    have hones : shortcutOnes (asyncBlocksWord U V (List.replicate n false)) =
        shortcutOnes U * n := by
      rw [asyncBlocksWord_shortcutOnes]
      simp [List.count_replicate]
    rw [hrep, genHornerDrift_append, hones, ih, genGeomZ]
    ring

private theorem pow_sub_pow_mul_geom {a b : ℤ} (P Q n : ℕ) :
    a ^ (P * n) - b ^ (Q * n) = (a ^ P - b ^ Q) * genGeomZ a b P Q n := by
  induction n with
  | zero => simp [genGeomZ]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.mul_succ, pow_add, pow_add, genGeomZ]
    calc a ^ (P * n) * a ^ P - b ^ (Q * n) * b ^ Q
        = a ^ P * (a ^ (P * n) - b ^ (Q * n)) + b ^ (Q * n) * (a ^ P - b ^ Q) := by ring
      _ = a ^ P * ((a ^ P - b ^ Q) * genGeomZ a b P Q n) + b ^ (Q * n) * (a ^ P - b ^ Q) := by
          rw [ih]
      _ = (a ^ P - b ^ Q) * (b ^ (Q * n) + a ^ P * genGeomZ a b P Q n) := by ring

private theorem true_not_mem_eq_replicate_false : ∀ l : List Bool, true ∉ l →
    l = List.replicate l.length false
  | [], _ => rfl
  | x :: xs, hx => by
    cases x
    · have hx' : true ∉ xs := fun h => hx (List.mem_cons_of_mem false h)
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (false :: ·) (true_not_mem_eq_replicate_false xs hx')
    · exact absurd (List.Mem.head xs) hx

private theorem abs_sub_le_add_of_int (A B : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (Int.natAbs (A - B) : ℤ) ≤ A + B := by
  rcases le_or_gt B A with h | h
  · rw [Int.natAbs_of_nonneg (sub_nonneg.mpr h)]; linarith
  · have hlt : A - B < 0 := sub_neg.mpr h
    rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega : 0 ≤ -(A - B))]; omega

/-- **Parameterized `(a, b, κ, C)` Stern–Brocot Tower Exclusion Theorem:**
for any coprime integers `a ≥ 2, b ≥ 2`, any effective two-logarithm measure `HasLogMeasure a b C κ`
with `0 < C ≤ K`, and any lower Stern–Brocot convergent pair `(U, V)` obeying straddling slopes,
base non-divisibility, and `GenSuffixBounded`, **every** asynchronous selector `s ≠ []` whose word
`w = asyncBlocksWord U V s` satisfies `b ^ |w|₁ < a ^ |w|` and
`((a - 1) * a * K + (2 * a - 1) * a * b) * |w| ^ (κ + 1) < a ^ (|V| - 1)`
admits **no** positive `|w|`-periodic `IsGenAffineStep a b 1` trajectory. -/
-- [Manuscript: Section 4, Theorem 4.4(2) (thm:param-tower)]
theorem gen_measure_stern_brocot_tower_no_cycle
    (a b K κ : ℕ) (C : ℝ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : IsCoprime (a : ℤ) (b : ℤ))
    (hC_pos : 0 < C) (hC_le : C ≤ (K : ℝ)) (hmeas : HasLogMeasure a b C κ)
    (U V : List Bool) (hsb : IsLowerSternBrocotPair U V)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : b ^ shortcutOnes U < a ^ U.length)
    (hU_two : a ^ U.length ≤ a * b ^ shortcutOnes U)
    (_hV_sup : a ^ V.length ≤ b ^ shortcutOnes V)
    (hnd_U : ¬ (((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) ∣ genHornerDrift (a : ℤ) (b : ℤ) U))
    (hsuf_U : GenSuffixBounded a b U) (hsuf_V : GenSuffixBounded a b V)
    (s : List Bool) (hs_ne : s ≠ [])
    (hratio : b ^ shortcutOnes (asyncBlocksWord U V s) < a ^ (asyncBlocksWord U V s).length)
    (hS_cap : ((a - 1) * a * K + (2 * a - 1) * a * b) *
      (asyncBlocksWord U V s).length ^ (κ + 1) < a ^ (V.length - 1)) :
    ∀ x : ℕ → ℕ,
      (∀ k, 1 ≤ x k) →
      (∀ k, x (k + (asyncBlocksWord U V s).length) = x k) →
      (∀ k, IsGenAffineStep a b 1
        (wordAt (asyncBlocksWord U V s) (k % (asyncBlocksWord U V s).length))
        (x k : ℤ) (x (k + 1) : ℤ)) →
      False := by
  set w := asyncBlocksWord U V s
  intro x hx_pos hx_per hstep
  by_cases htrue : true ∈ s
  · have hU_len_pos : 1 ≤ U.length := by
      have h1 : 1 ≤ b ^ shortcutOnes U := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 < a ^ U.length := lt_of_le_of_lt h1 hU_sub
      by_contra h0
      have hlen0 : U.length = 0 := by omega
      rw [hlen0] at h2; simp at h2
    have hV_len_pos : 1 ≤ V.length := le_trans hV_ones (shortcutOnes_le_length V)
    have hs_len_pos : 1 ≤ s.length := List.length_pos_of_ne_nil hs_ne
    have hcnt_pos : 1 ≤ s.count true := List.count_pos_iff.mpr htrue
    have hw_ones : 1 ≤ shortcutOnes w := by
      dsimp [w]; rw [asyncBlocksWord_shortcutOnes]; nlinarith
    have hU_le_w : U.length ≤ w.length := by
      dsimp [w]; rw [asyncBlocksWord_length]
      by_cases hf : 1 ≤ s.count false
      · nlinarith
      · have hcf0 : s.count false = 0 := by omega
        -- Actually if `a^U ≤ a*b^|U|₁` we only need `U.length ≤ w.length` when scaling `U.length` by `w.length`, wait:
        -- Let's avoid assuming `false ∈ s` if `s = [true]`! Wait: if `false ∉ s`, `s = replicate N true`,
        -- then `a^|V| ≤ b^|V|₁` -> `a^(|V|N) ≤ b^(|V|₁N)`, wait `hratio` says `b^|w|₁ < a^|w|`!
        have hbV : a ^ (V.length * s.count true) ≤ b ^ (shortcutOnes V * s.count true) := by
          rw [Nat.pow_mul, Nat.pow_mul]
          exact Nat.pow_le_pow_left _hV_sup (s.count true)
        have hw_len_f : w.length = V.length * s.count true := by
          dsimp [w]; rw [asyncBlocksWord_length, hcf0]; ring
        have hw_ones_f : shortcutOnes w = shortcutOnes V * s.count true := by
          dsimp [w]; rw [asyncBlocksWord_shortcutOnes, hcf0]; ring
        rw [← hw_len_f, ← hw_ones_f] at hbV
        omega
    obtain ⟨r₀, hr₀_lt, _, hr₀_poly⟩ :=
      gen_log_measure_cycle_min_poly_bound ha (by omega : 1 ≤ b) hC_pos hC_le hmeas
        w hw_ones hratio x hx_pos hx_per hstep
    obtain ⟨j, pref, u, suf, _, hu_suf, hu_pos, hw_split, hpref_len, hbdry⟩ :=
      asyncBlocksWord_split_at' U V s r₀ hr₀_lt
    have hsuf_u : GenSuffixBounded a b u := by
      rcases hu_suf with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · intro v hv; exact hsuf_U v (hv.trans ⟨p, rfl⟩)
      · intro v hv; exact hsuf_V v (hv.trans ⟨p, rfl⟩)
    have hw_len_split : w.length = pref.length + u.length + suf.length := by
      change (asyncBlocksWord U V s).length = pref.length + u.length + suf.length
      rw [hw_split, List.length_append, List.length_append]
    have hu_le_w : u.length ≤ w.length := by omega
    have hu_steps : ∀ k < u.length,
        IsGenAffineStep a b 1 (wordAt u k) (x (r₀ + k) : ℤ) (x (r₀ + k + 1) : ℤ) := by
      intro k hk
      have hlt_w : r₀ + k < w.length := by omega
      have hmod : (r₀ + k) % w.length = r₀ + k := Nat.mod_eq_of_lt hlt_w
      have hwat : wordAt w (r₀ + k) = wordAt u k := by
        dsimp [w]; rw [hw_split, ← hpref_len]; exact wordAt_append_middle' pref u suf hk
      have hs := hstep (r₀ + k)
      rw [hmod, hwat] at hs
      simpa [Int.natCast_add] using hs
    have hblk_u := isGenAffineStep_block_eq u (fun k => (x (r₀ + k) : ℤ))
      (fun k hk => by simpa [Nat.add_assoc] using hu_steps k hk)
    have hb_u : b ^ shortcutOnes u ≤ a * b * a ^ u.length := hsuf_u u ⟨[], rfl⟩
    have hdr_u : genHornerDrift (a : ℤ) (b : ℤ) u ≤ ((a * b * u.length * a ^ u.length : ℕ) : ℤ) :=
      genDrift_le_of_genSuffixBounded (by omega) (by omega) hsuf_u
    have hnext_le : x (r₀ + u.length) ≤ a * (b * x r₀) + a * b * u.length := by
      have ha_posZ : (0 : ℤ) < (a : ℤ) ^ u.length := by positivity
      have hb_uZ : (b : ℤ) ^ shortcutOnes u ≤ ((a * b * a ^ u.length : ℕ) : ℤ) := by exact_mod_cast hb_u
      have hxr₀_nn : (0 : ℤ) ≤ (x r₀ : ℤ) := by omega
      have hmulZ : (a : ℤ) ^ u.length * (x (r₀ + u.length) : ℤ) ≤
          (a : ℤ) ^ u.length * ((a * (b * x r₀) + a * b * u.length : ℕ) : ℤ) := by
        calc (a : ℤ) ^ u.length * (x (r₀ + u.length) : ℤ)
            = (b : ℤ) ^ shortcutOnes u * (x r₀ : ℤ) + 1 * genHornerDrift (a : ℤ) (b : ℤ) u := hblk_u
          _ ≤ ((a * b * a ^ u.length : ℕ) : ℤ) * (x r₀ : ℤ) +
                ((a * b * u.length * a ^ u.length : ℕ) : ℤ) := by
              have h1 := mul_le_mul_of_nonneg_right hb_uZ hxr₀_nn
              linarith
          _ = (a : ℤ) ^ u.length * ((a * (b * x r₀) + a * b * u.length : ℕ) : ℤ) := by
              push_cast; ring
      have hlt_Z := le_of_mul_le_mul_left hmulZ ha_posZ
      exact_mod_cast hlt_Z
    have hbdry_bound : ∃ j', x (asyncBlockOffset U V j' s) ≤ a * (b * x r₀) + a * b * u.length := by
      rcases hbdry with ⟨_, hsum_eq⟩ | ⟨_, hsuf_nil⟩
      · refine ⟨j, ?_⟩; rw [← hsum_eq, hpref_len]; exact hnext_le
      · refine ⟨0, ?_⟩
        have hlen_w : r₀ + u.length = w.length := by
          rw [hsuf_nil, List.length_nil, hpref_len] at hw_len_split; omega
        have hper0 : x (r₀ + u.length) = x 0 := by rw [hlen_w]; simpa using hx_per 0
        simpa [asyncBlockOffset, hper0] using hnext_le
    obtain ⟨j', hx_bdry⟩ := hbdry_bound
    have hfloor := gen_async_sternBrocot_divisibility_floor (a : ℤ) (b : ℤ) 1
      (by exact_mod_cast ha) (by omega) (by decide) hcop U V hsb hU_ones
      s hs_ne htrue j' (x (asyncBlockOffset U V j' s) : ℤ)
      (by
        have hcyc := periodic_genAffineStep_cycle_eq w (fun k => (x k : ℤ))
          (fun k => by exact_mod_cast hx_per k) hstep (asyncBlockOffset U V j' s)
        dsimp [w] at hcyc
        rwa [rotateWordLeft_asyncBlockOffset U V j' s] at hcyc)
      (by
        have hltZ : ((b : ℤ) ^ shortcutOnes w) < (a : ℤ) ^ w.length := by exact_mod_cast hratio
        exact sub_ne_zero.mpr hltZ.ne')
    have hfl_abs := hfloor.2
    have hDU_nn : (0 : ℤ) ≤ (a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U := by
      have : (b : ℤ) ^ shortcutOnes U < (a : ℤ) ^ U.length := by exact_mod_cast hU_sub
      omega
    have hdr_U_pos : 0 ≤ genHornerDrift (a : ℤ) (b : ℤ) U := by
      have hs : ∀ l : List Bool, 0 ≤ genHornerDrift (a : ℤ) (b : ℤ) l := by
        intro l; induction l with
        | nil => simp [genHornerDrift]
        | cons b bs ih =>
          cases b
          · simp only [genHornerDrift]; exact mul_nonneg (by omega) ih
          · simp only [genHornerDrift]
            exact add_nonneg (by positivity) (mul_nonneg (by omega) ih)
      exact hs U
    have habs_le : (Int.natAbs (((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) *
          (x (asyncBlockOffset U V j' s) : ℤ) - 1 * genHornerDrift (a : ℤ) (b : ℤ) U) : ℤ) ≤
        ((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) * (x (asyncBlockOffset U V j' s) : ℤ) +
          genHornerDrift (a : ℤ) (b : ℤ) U := by
      have h1 : 0 ≤ ((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) *
          (x (asyncBlockOffset U V j' s) : ℤ) := mul_nonneg hDU_nn (by omega)
      simpa using abs_sub_le_add_of_int _ (genHornerDrift (a : ℤ) (b : ℤ) U) h1 hdr_U_pos
    have hflZ : (a : ℤ) ^ (V.length - 1) * (b : ℤ) ^ shortcutOnes U ≤
        ((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) * (x (asyncBlockOffset U V j' s) : ℤ) +
          genHornerDrift (a : ℤ) (b : ℤ) U :=
      le_trans hfl_abs habs_le
    have hU_diff_le : (a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U ≤
        ((a : ℤ) - 1) * (b : ℤ) ^ shortcutOnes U := by
      have hU_twoZ : (a : ℤ) ^ U.length ≤ (a : ℤ) * (b : ℤ) ^ shortcutOnes U := by exact_mod_cast hU_two
      linarith
    have hdr_U_Z : genHornerDrift (a : ℤ) (b : ℤ) U ≤
        (a : ℤ) ^ 2 * (b : ℤ) * (w.length : ℤ) * (b : ℤ) ^ shortcutOnes U := by
      have hdr_U0 := genDrift_le_of_genSuffixBounded (by omega : 1 ≤ a) (by omega : 1 ≤ b) hsuf_U
      have hU_twoZ : (a : ℤ) ^ U.length ≤ (a : ℤ) * (b : ℤ) ^ shortcutOnes U := by exact_mod_cast hU_two
      have hU_le_wZ : (U.length : ℤ) ≤ (w.length : ℤ) := by exact_mod_cast hU_le_w
      have hpow_b : 0 ≤ (a : ℤ) * (b : ℤ) * (U.length : ℤ) := by positivity
      calc genHornerDrift (a : ℤ) (b : ℤ) U
          ≤ ((a * b * U.length * a ^ U.length : ℕ) : ℤ) := hdr_U0
        _ = (a : ℤ) * (b : ℤ) * (U.length : ℤ) * (a : ℤ) ^ U.length := by push_cast; ring
        _ ≤ (a : ℤ) * (b : ℤ) * (U.length : ℤ) * ((a : ℤ) * (b : ℤ) ^ shortcutOnes U) :=
            mul_le_mul_of_nonneg_left hU_twoZ hpow_b
        _ = (a : ℤ) ^ 2 * (b : ℤ) * (U.length : ℤ) * (b : ℤ) ^ shortcutOnes U := by ring
        _ ≤ (a : ℤ) ^ 2 * (b : ℤ) * (w.length : ℤ) * (b : ℤ) ^ shortcutOnes U := by
            have hn : 0 ≤ (a : ℤ) ^ 2 * (b : ℤ) := by positivity
            have hn2 : 0 ≤ (b : ℤ) ^ shortcutOnes U := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU_le_wZ hn) hn2
    have hw_pos : 1 ≤ w.length := le_trans hU_len_pos hU_le_w
    have hw_le_pow : w.length ≤ w.length ^ (κ + 1) :=
      Nat.le_self_pow (by omega : κ + 1 ≠ 0) w.length
    have hx_bdry_poly : (x (asyncBlockOffset U V j' s) : ℤ) ≤
        ((a * K + a * b : ℕ) : ℤ) * ((w.length ^ (κ + 1) : ℕ) : ℤ) := by
      have hmul1 : a * (b * x r₀) ≤ a * K * w.length ^ (κ + 1) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left a hr₀_poly
      have hmul2 : a * b * u.length ≤ a * b * w.length ^ (κ + 1) :=
        Nat.mul_le_mul_left (a * b) (le_trans hu_le_w hw_le_pow)
      have h1 : x (asyncBlockOffset U V j' s) ≤ (a * K + a * b) * w.length ^ (κ + 1) := by
        calc x (asyncBlockOffset U V j' s)
            ≤ a * (b * x r₀) + a * b * u.length := hx_bdry
          _ ≤ a * K * w.length ^ (κ + 1) + a * b * w.length ^ (κ + 1) :=
              Nat.add_le_add hmul1 hmul2
          _ = (a * K + a * b) * w.length ^ (κ + 1) := by rw [← Nat.add_mul]
      exact_mod_cast h1
    have hw_le_powZ : (w.length : ℤ) ≤ ((w.length ^ (κ + 1) : ℕ) : ℤ) := by exact_mod_cast hw_le_pow
    have hV_mul_le : (a : ℤ) ^ (V.length - 1) * (b : ℤ) ^ shortcutOnes U ≤
        (((a - 1) * a * K + (2 * a - 1) * a * b : ℕ) : ℤ) *
          ((w.length ^ (κ + 1) : ℕ) : ℤ) * (b : ℤ) ^ shortcutOnes U := by
      have hx_nn : 0 ≤ (x (asyncBlockOffset U V j' s) : ℤ) := by omega
      have hbU_nn : 0 ≤ (b : ℤ) ^ shortcutOnes U := by positivity
      have ha1_nn : 0 ≤ (a : ℤ) - 1 := by omega
      have hterm1 : ((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) *
          (x (asyncBlockOffset U V j' s) : ℤ) ≤
          ((a : ℤ) - 1) * ((a * K + a * b : ℕ) : ℤ) *
            ((w.length ^ (κ + 1) : ℕ) : ℤ) * (b : ℤ) ^ shortcutOnes U := by
        calc ((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) *
              (x (asyncBlockOffset U V j' s) : ℤ)
            ≤ (((a : ℤ) - 1) * (b : ℤ) ^ shortcutOnes U) *
                (x (asyncBlockOffset U V j' s) : ℤ) := mul_le_mul_of_nonneg_right hU_diff_le hx_nn
          _ ≤ (((a : ℤ) - 1) * (b : ℤ) ^ shortcutOnes U) *
                (((a * K + a * b : ℕ) : ℤ) * ((w.length ^ (κ + 1) : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_left hx_bdry_poly (mul_nonneg ha1_nn hbU_nn)
          _ = ((a : ℤ) - 1) * ((a * K + a * b : ℕ) : ℤ) *
                ((w.length ^ (κ + 1) : ℕ) : ℤ) * (b : ℤ) ^ shortcutOnes U := by ring
      have hterm2 : genHornerDrift (a : ℤ) (b : ℤ) U ≤
          (a : ℤ) ^ 2 * (b : ℤ) * ((w.length ^ (κ + 1) : ℕ) : ℤ) * (b : ℤ) ^ shortcutOnes U := by
        refine le_trans hdr_U_Z ?_
        have hn : 0 ≤ (a : ℤ) ^ 2 * (b : ℤ) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_le_powZ hn) hbU_nn
      have hcoeff : ((a : ℤ) - 1) * ((a * K + a * b : ℕ) : ℤ) + (a : ℤ) ^ 2 * (b : ℤ) =
          (((a - 1) * a * K + (2 * a - 1) * a * b : ℕ) : ℤ) := by
        have h1 : 1 ≤ a := by omega
        have h2 : 1 ≤ 2 * a := by omega
        zify [h1, h2]
        ring
      calc (a : ℤ) ^ (V.length - 1) * (b : ℤ) ^ shortcutOnes U
          ≤ ((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) *
              (x (asyncBlockOffset U V j' s) : ℤ) + genHornerDrift (a : ℤ) (b : ℤ) U := hflZ
        _ ≤ (((a : ℤ) - 1) * ((a * K + a * b : ℕ) : ℤ) + (a : ℤ) ^ 2 * (b : ℤ)) *
              ((w.length ^ (κ + 1) : ℕ) : ℤ) * (b : ℤ) ^ shortcutOnes U := by linarith
        _ = (((a - 1) * a * K + (2 * a - 1) * a * b : ℕ) : ℤ) *
              ((w.length ^ (κ + 1) : ℕ) : ℤ) * (b : ℤ) ^ shortcutOnes U := by rw [hcoeff]
    have hbU_posZ : (0 : ℤ) < (b : ℤ) ^ shortcutOnes U := by positivity
    have hV_ltZ : (a : ℤ) ^ (V.length - 1) ≤
        (((a - 1) * a * K + (2 * a - 1) * a * b : ℕ) : ℤ) * ((w.length ^ (κ + 1) : ℕ) : ℤ) :=
      le_of_mul_le_mul_right hV_mul_le hbU_posZ
    have hV_ltZ' : ((a ^ (V.length - 1) : ℕ) : ℤ) ≤
        ((((a - 1) * a * K + (2 * a - 1) * a * b) * w.length ^ (κ + 1) : ℕ) : ℤ) := by
      push_cast; exact hV_ltZ
    have hV_le : a ^ (V.length - 1) ≤
        ((a - 1) * a * K + (2 * a - 1) * a * b) * w.length ^ (κ + 1) :=
      Int.ofNat_le.mp hV_ltZ'
    exact absurd hV_le (not_le_of_gt hS_cap)
  · have hs_rep : s = List.replicate s.length false := true_not_mem_eq_replicate_false s htrue
    have hcyc0 := periodic_genAffineStep_cycle_eq w (fun k => (x k : ℤ))
      (fun k => by exact_mod_cast hx_per k) hstep 0
    simp only [rotateWordLeft] at hcyc0
    have hw_rep : w = asyncBlocksWord U V (List.replicate s.length false) := by
      dsimp [w]
      conv_lhs => rw [hs_rep]
    have hw_len_rep : w.length = U.length * s.length := by
      rw [hw_rep, asyncBlocksWord_length]; simp [List.count_replicate]
    have hw_ones_rep : shortcutOnes w = shortcutOnes U * s.length := by
      rw [hw_rep, asyncBlocksWord_shortcutOnes]; simp [List.count_replicate]
    rw [hw_len_rep, hw_ones_rep, hw_rep, pow_sub_pow_mul_geom, genHornerDrift_replicate_false] at hcyc0
    have hs_pos : 1 ≤ s.length := List.length_pos_of_ne_nil hs_ne
    have hG_pos : 0 < genGeomZ (a : ℤ) (b : ℤ) U.length (shortcutOnes U) s.length :=
      genGeomZ_pos (by omega) (by omega) U.length (shortcutOnes U) s.length hs_pos
    have heq_cancel :
        (((a : ℤ) ^ U.length - (b : ℤ) ^ shortcutOnes U) * (x 0 : ℤ) -
          genHornerDrift (a : ℤ) (b : ℤ) U) *
          genGeomZ (a : ℤ) (b : ℤ) U.length (shortcutOnes U) s.length = 0 := by
      linarith
    rcases mul_eq_zero.mp heq_cancel with hzero | hGz
    · apply hnd_U
      refine ⟨(x 0 : ℤ), ?_⟩
      linarith
    · omega

/-! ## 5. Level-4 Stern–Brocot `(c485, c1054)` Instantiations Across `κ ∈ {14, 2, 1}` -/

private theorem c485_c1054_tower_hypotheses :
    IsLowerSternBrocotPair c485List c1054List ∧
    c485List.length = 485 ∧ shortcutOnes c485List = 306 ∧
    c1054List.length = 1054 ∧ shortcutOnes c1054List = 665 ∧
    3 ^ 306 < 2 ^ 485 ∧ 2 ^ 485 ≤ 2 * 3 ^ 306 ∧
    2 ^ 1054 ≤ 3 ^ 665 ∧ 3 ^ 665 ≤ 2 ^ 1055 ∧
    ¬ (((2 : ℤ) ^ 485 - (3 : ℤ) ^ 306) ∣ genHornerDrift (2 : ℤ) (3 : ℤ) c485List) := by
  set_option exponentiation.threshold 2048 in
  have hml485 : c485List = mechList 485 306 := rfl
  have hml1054 : c1054List = mechList 1054 665 := rfl
  have hlen485 : c485List.length = 485 := by simp [c485List]
  have hlen1054 : c1054List.length = 1054 := by simp [c1054List, mechList]
  have hones485 : shortcutOnes c485List = 306 := by
    rw [← fastOnesDrift_fst c485List]; exact (c485_c84_fast_specs).2.1
  have hones1054 : shortcutOnes c1054List = 665 := by
    have : (fastOnesDrift c1054List).1 = 665 := by set_option maxRecDepth 8192 in decide
    rwa [← fastOnesDrift_fst c1054List]
  have happ : c485List ++ (c485List ++ c84List) = c1054List := by
    set_option maxRecDepth 8192 in decide
  have hsb : IsLowerSternBrocotPair c485List c1054List := by
    rw [← happ]; exact .right (.right cf_tower_levels_sternBrocot_witnesses.2.2)
  have hnd : ¬ (((2 : ℤ) ^ 485 - (3 : ℤ) ^ 306) ∣ genHornerDrift (2 : ℤ) (3 : ℤ) c485List) := by
    rw [genHornerDrift_two_three, ← fastOnesDrift_snd c485List]
    have hndN := (c485_c84_fast_specs).2.2.2.2.2.2.2.1
    intro ⟨k, hk⟩
    have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ 485 - (3 : ℤ) ^ 306 := by
      have : 3 ^ 306 < 2 ^ 485 := by decide
      omega
    have hdr_nn : (0 : ℤ) ≤ ((fastOnesDrift c485List).2 : ℤ) := by omega
    have hk_nn : 0 ≤ k := by nlinarith
    apply hndN
    refine ⟨k.natAbs, ?_⟩
    have hnat : ((2 ^ 485 - 3 ^ 306 : ℕ) : ℤ) = (2 : ℤ) ^ 485 - (3 : ℤ) ^ 306 := by
      have : 3 ^ 306 ≤ 2 ^ 485 := by decide
      rw [Nat.cast_sub this]; push_cast
    have heqZ : ((fastOnesDrift c485List).2 : ℤ) =
        ((2 ^ 485 - 3 ^ 306 : ℕ) : ℤ) * (k.natAbs : ℤ) := by
      rw [hnat, Int.natAbs_of_nonneg hk_nn]; exact hk
    exact_mod_cast heqZ
  refine ⟨hsb, hlen485, hones485, hlen1054, hones1054,
    by decide, by decide, by decide, by decide, hnd⟩

/-- **Unconditional Padé Instantiation (`κ = 14`, `K = 15 * 10^55`):**
closes every positive periodic trajectory in `{c485, c1054}^*` with `3^|w|₁ < 2^|w|`
up to `S ≤ 2^57`. -/
-- [Manuscript: Section 4, Table 2 Row 1 (tab:param-tower)]
theorem c485_c1054_unconditional_pade_no_cycle
    (s : List Bool) (hs_ne : s ≠ [])
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord c485List c1054List s) <
      2 ^ (asyncBlocksWord c485List c1054List s).length)
    (hS_le : (asyncBlocksWord c485List c1054List s).length ≤ 2 ^ 57) :
    ∀ x : ℕ → ℕ,
      (∀ k, 1 ≤ x k) →
      (∀ k, x (k + (asyncBlocksWord c485List c1054List s).length) = x k) →
      (∀ k, IsGenAffineStep 2 3 1
        (wordAt (asyncBlocksWord c485List c1054List s)
          (k % (asyncBlocksWord c485List c1054List s).length))
        (x k : ℤ) (x (k + 1) : ℤ)) →
      False := by
  have h := c485_c1054_tower_hypotheses
  rcases h with ⟨hsb, hl485, ho485, hl1054, ho1054, hsub, htwo, hsup, hbd1054, hnd⟩
  have hsuf485 : GenSuffixBounded 2 3 c485List :=
    mechList_gen_suffixBounded (by decide) (by decide) (by decide) (by decide)
      (by
        set_option exponentiation.threshold 2048 in
        exact le_trans hsub.le (Nat.pow_le_pow_right (by decide) (Nat.le_succ 485)))
  have hsuf1054 : GenSuffixBounded 2 3 c1054List :=
    mechList_gen_suffixBounded (by decide) (by decide) (by decide) (by decide) hbd1054
  have hS_cap : ((2 - 1) * 2 * (15 * 10 ^ 55) + (2 * 2 - 1) * 2 * 3) *
      (asyncBlocksWord c485List c1054List s).length ^ (14 + 1) < 2 ^ (c1054List.length - 1) := by
    rw [hl1054]
    have hconst : (2 - 1) * 2 * (15 * 10 ^ 55) + (2 * 2 - 1) * 2 * 3 < 2 ^ 189 := by norm_num
    have hpow : (asyncBlocksWord c485List c1054List s).length ^ 15 ≤ (2 ^ 57) ^ 15 :=
      Nat.pow_le_pow_left hS_le 15
    have hpow_pos : 0 < (2 ^ 57) ^ 15 := by positivity
    calc ((2 - 1) * 2 * (15 * 10 ^ 55) + (2 * 2 - 1) * 2 * 3) *
          (asyncBlocksWord c485List c1054List s).length ^ 15
        ≤ ((2 - 1) * 2 * (15 * 10 ^ 55) + (2 * 2 - 1) * 2 * 3) * (2 ^ 57) ^ 15 :=
          Nat.mul_le_mul_left _ hpow
      _ < 2 ^ 189 * (2 ^ 57) ^ 15 := Nat.mul_lt_mul_of_pos_right hconst hpow_pos
      _ = 2 ^ 1044 := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ (1054 - 1) := Nat.pow_le_pow_right (by decide) (by decide)
  exact gen_measure_stern_brocot_tower_no_cycle 2 3 (15 * 10 ^ 55) 14 (15 * (10 : ℝ) ^ 55)
    (by decide) (by decide) (by decide) (by positivity)
    (by exact_mod_cast le_refl (15 * 10 ^ 55)) pade_kappa14_hasLogMeasure
    c485List c1054List hsb (by rw [ho485]; decide) (by rw [ho1054]; decide)
    (by rw [hl485, ho485]; exact hsub) (by rw [hl485, ho485]; exact htwo)
    (by rw [hl1054, ho1054]; exact hsup) (by rw [hl485, ho485]; exact hnd)
    hsuf485 hsuf1054 s hs_ne hratio hS_cap

/-- **Conditional Laurent-Type Instantiation (`κ = 2`, `K = 10^6`):**
any effective `κ = 2` measure `HasLogMeasure 2 3 C 2` (`0 < C ≤ 10^6`) closes `{c485, c1054}^*`
all the way up to `S ≤ 2^344`. -/
-- [Manuscript: Section 4, Table 2 Row 2 (tab:param-tower)]
theorem c485_c1054_kappa2_no_cycle
    (C : ℝ) (hC_pos : 0 < C) (hC_le : C ≤ (10 ^ 6 : ℝ))
    (hmeas : HasLogMeasure 2 3 C 2)
    (s : List Bool) (hs_ne : s ≠ [])
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord c485List c1054List s) <
      2 ^ (asyncBlocksWord c485List c1054List s).length)
    (hS_le : (asyncBlocksWord c485List c1054List s).length ≤ 2 ^ 344) :
    ∀ x : ℕ → ℕ,
      (∀ k, 1 ≤ x k) →
      (∀ k, x (k + (asyncBlocksWord c485List c1054List s).length) = x k) →
      (∀ k, IsGenAffineStep 2 3 1
        (wordAt (asyncBlocksWord c485List c1054List s)
          (k % (asyncBlocksWord c485List c1054List s).length))
        (x k : ℤ) (x (k + 1) : ℤ)) →
      False := by
  have h := c485_c1054_tower_hypotheses
  rcases h with ⟨hsb, hl485, ho485, hl1054, ho1054, hsub, htwo, hsup, hbd1054, hnd⟩
  have hsuf485 : GenSuffixBounded 2 3 c485List :=
    mechList_gen_suffixBounded (by decide) (by decide) (by decide) (by decide)
      (by
        set_option exponentiation.threshold 2048 in
        exact le_trans hsub.le (Nat.pow_le_pow_right (by decide) (Nat.le_succ 485)))
  have hsuf1054 : GenSuffixBounded 2 3 c1054List :=
    mechList_gen_suffixBounded (by decide) (by decide) (by decide) (by decide) hbd1054
  have hS_cap : ((2 - 1) * 2 * (10 ^ 6) + (2 * 2 - 1) * 2 * 3) *
      (asyncBlocksWord c485List c1054List s).length ^ (2 + 1) < 2 ^ (c1054List.length - 1) := by
    rw [hl1054]
    have hconst : (2 - 1) * 2 * (10 ^ 6) + (2 * 2 - 1) * 2 * 3 < 2 ^ 21 := by norm_num
    have hpow : (asyncBlocksWord c485List c1054List s).length ^ 3 ≤ (2 ^ 344) ^ 3 :=
      Nat.pow_le_pow_left hS_le 3
    have hpow_pos : 0 < (2 ^ 344) ^ 3 := by positivity
    calc ((2 - 1) * 2 * (10 ^ 6) + (2 * 2 - 1) * 2 * 3) *
          (asyncBlocksWord c485List c1054List s).length ^ 3
        ≤ ((2 - 1) * 2 * (10 ^ 6) + (2 * 2 - 1) * 2 * 3) * (2 ^ 344) ^ 3 :=
          Nat.mul_le_mul_left _ hpow
      _ < 2 ^ 21 * (2 ^ 344) ^ 3 := Nat.mul_lt_mul_of_pos_right hconst hpow_pos
      _ = 2 ^ 1053 := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ = 2 ^ (1054 - 1) := by rfl
  exact gen_measure_stern_brocot_tower_no_cycle 2 3 (10 ^ 6) 2 C
    (by decide) (by decide) (by decide) hC_pos (le_trans hC_le (by norm_num)) hmeas
    c485List c1054List hsb (by rw [ho485]; decide) (by rw [ho1054]; decide)
    (by rw [hl485, ho485]; exact hsub) (by rw [hl485, ho485]; exact htwo)
    (by rw [hl1054, ho1054]; exact hsup) (by rw [hl485, ho485]; exact hnd)
    hsuf485 hsuf1054 s hs_ne hratio hS_cap

/-- **Conditional Optimal Roth/`abc`-Type Instantiation (`κ = 1`, `K = 10^3`):**
any effective `κ = 1` measure `HasLogMeasure 2 3 C 1` (`0 < C ≤ 10^3`) closes `{c485, c1054}^*`
all the way up to `S ≤ 2^521`. -/
-- [Manuscript: Section 4, Table 2 Row 3 (tab:param-tower)]
theorem c485_c1054_kappa1_no_cycle
    (C : ℝ) (hC_pos : 0 < C) (hC_le : C ≤ (10 ^ 3 : ℝ))
    (hmeas : HasLogMeasure 2 3 C 1)
    (s : List Bool) (hs_ne : s ≠ [])
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord c485List c1054List s) <
      2 ^ (asyncBlocksWord c485List c1054List s).length)
    (hS_le : (asyncBlocksWord c485List c1054List s).length ≤ 2 ^ 521) :
    ∀ x : ℕ → ℕ,
      (∀ k, 1 ≤ x k) →
      (∀ k, x (k + (asyncBlocksWord c485List c1054List s).length) = x k) →
      (∀ k, IsGenAffineStep 2 3 1
        (wordAt (asyncBlocksWord c485List c1054List s)
          (k % (asyncBlocksWord c485List c1054List s).length))
        (x k : ℤ) (x (k + 1) : ℤ)) →
      False := by
  have h := c485_c1054_tower_hypotheses
  rcases h with ⟨hsb, hl485, ho485, hl1054, ho1054, hsub, htwo, hsup, hbd1054, hnd⟩
  have hsuf485 : GenSuffixBounded 2 3 c485List :=
    mechList_gen_suffixBounded (by decide) (by decide) (by decide) (by decide)
      (by
        set_option exponentiation.threshold 2048 in
        exact le_trans hsub.le (Nat.pow_le_pow_right (by decide) (Nat.le_succ 485)))
  have hsuf1054 : GenSuffixBounded 2 3 c1054List :=
    mechList_gen_suffixBounded (by decide) (by decide) (by decide) (by decide) hbd1054
  have hS_cap : ((2 - 1) * 2 * (10 ^ 3) + (2 * 2 - 1) * 2 * 3) *
      (asyncBlocksWord c485List c1054List s).length ^ (1 + 1) < 2 ^ (c1054List.length - 1) := by
    rw [hl1054]
    have hconst : (2 - 1) * 2 * (10 ^ 3) + (2 * 2 - 1) * 2 * 3 < 2 ^ 11 := by norm_num
    have hpow : (asyncBlocksWord c485List c1054List s).length ^ 2 ≤ (2 ^ 521) ^ 2 :=
      Nat.pow_le_pow_left hS_le 2
    have hpow_pos : 0 < (2 ^ 521) ^ 2 := by positivity
    calc ((2 - 1) * 2 * (10 ^ 3) + (2 * 2 - 1) * 2 * 3) *
          (asyncBlocksWord c485List c1054List s).length ^ 2
        ≤ ((2 - 1) * 2 * (10 ^ 3) + (2 * 2 - 1) * 2 * 3) * (2 ^ 521) ^ 2 :=
          Nat.mul_le_mul_left _ hpow
      _ < 2 ^ 11 * (2 ^ 521) ^ 2 := Nat.mul_lt_mul_of_pos_right hconst hpow_pos
      _ = 2 ^ 1053 := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ = 2 ^ (1054 - 1) := by rfl
  exact gen_measure_stern_brocot_tower_no_cycle 2 3 (10 ^ 3) 1 C
    (by decide) (by decide) (by decide) hC_pos (le_trans hC_le (by norm_num)) hmeas
    c485List c1054List hsb (by rw [ho485]; decide) (by rw [ho1054]; decide)
    (by rw [hl485, ho485]; exact hsub) (by rw [hl485, ho485]; exact htwo)
    (by rw [hl1054, ho1054]; exact hsup) (by rw [hl485, ho485]; exact hnd)
    hsuf485 hsuf1054 s hs_ne hratio hS_cap

end CollatzAnalytic.ParameterizedDiophantineTower

#print axioms CollatzAnalytic.ParameterizedDiophantineTower.HasLogMeasure
#print axioms CollatzAnalytic.ParameterizedDiophantineTower.pade_kappa14_hasLogMeasure
#print axioms CollatzAnalytic.ParameterizedDiophantineTower.gen_log_measure_cycle_min_poly_bound
#print axioms CollatzAnalytic.ParameterizedDiophantineTower.mechList_gen_suffixBounded
#print axioms CollatzAnalytic.ParameterizedDiophantineTower.gen_measure_stern_brocot_tower_no_cycle
#print axioms CollatzAnalytic.ParameterizedDiophantineTower.c485_c1054_unconditional_pade_no_cycle
#print axioms CollatzAnalytic.ParameterizedDiophantineTower.c485_c1054_kappa2_no_cycle
#print axioms CollatzAnalytic.ParameterizedDiophantineTower.c485_c1054_kappa1_no_cycle
