/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoLogMeasureSharp
import CollatzAnalytic.AsyncSmoothDetFloor
import CollatzAnalytic.DeltaTwoPhaseTransition

/-!
# Diophantine Cycle Bounds (`CollatzAnalytic.DiophantineCycleBounds`)

Provides two unconditional machine-checked extensions closing key gaps in Collatz cycle
exclusion without external hypotheses (`zero sorry`, `zero native_decide`):

1. **Universal Crandall–Eliahou Telescoping Product Inequality (`periodic_collatz_exists_min_pow_bound`):**
   Every positive `S`-periodic `IsCollatzStep` trajectory on `w : List Bool` (`1 ≤ w.length`)
   admits a minimum element `x r₀` (`r₀ < w.length`, `∀ k, x r₀ ≤ x k`) satisfying
   `2 ^ w.length * (x r₀) ^ shortcutOnes w ≤ (3 * x r₀ + 1) ^ shortcutOnes w`.
2. **Route 2 — Unconditional Sub-`17/27` Cycle Exclusion (`no_nontrivial_cycle_of_slope_le_17_27`):**
   When `27 * shortcutOnes w ≤ 17 * w.length` (`1 ≤ w.length`), the telescoping inequality
   forces `x r₀ ≤ 146`, and finite Syracuse verification up to `146` (`≤ 77` steps) forces any
   positive periodic trajectory to collapse to the trivial `{1, 2}` cycle (`∀ k, x k ≤ 2`,
   impossible whenever `w.length < 2 * shortcutOnes w`).
3. **Route 1 — Baker–Rhin × Stern–Brocot Infinite Tower Exclusion (`baker_rhin_cycle_min_poly_bound`,
   `mechList_suffixBounded6`, `baker_rhin_stern_brocot_tower_no_cycle`, `c485_c1054_sub_two_pow_57_no_cycle`):**
   Coupling `CollatzAnalytic.linear_form_kappa14_tight_small` (`TwoLogMeasureSharp`) with
   `lowerSternBrocotPair_stammerDet` proves `x r₀ ≤ 5 * 10^55 * S^15` for all sub-critical
   trajectories (`3^A < 2^S`) and excludes all asynchronous `{U, V}^*` words (`3^A < 2^S`)
   with `2^189 * S^15 ≤ 2^(|V| - 1)` across the Stern–Brocot continued-fraction tower—explicitly
   closing all `S ≤ 2^57` at `(c485, c1054)` (`A/S → log₃ 2`, `x₀ → ∞`).
-/

namespace CollatzAnalytic.DiophantineCycleBounds

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.DeltaTwoPhaseTransition

/-! ## 1. Positivity & Universal Crandall–Eliahou Telescoping Product Inequality -/

private theorem onesTotal_eq_zero_of_all_false {S : ℕ} {f : ℕ → Bool}
    (hf : ∀ k < S, f k = false) : onesTotal S f = 0 := by
  unfold onesTotal
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk
  simp [hf k (Finset.mem_range.mp hk)]

private theorem periodic_zero_stays_zero {w : List Bool} (_hw : 1 ≤ w.length)
    (x : ℕ → ℕ)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1)))
    {r : ℕ} (hr : x r = 0) :
    ∀ t : ℕ, x (r + t) = 0 ∧ wordAt w ((r + t) % w.length) = false := by
  intro t
  induction t with
  | zero =>
    have hs := hstep r
    simp only [Nat.add_zero] at hs ⊢
    refine ⟨hr, ?_⟩
    cases hb : wordAt w (r % w.length)
    · rfl
    · rw [hb] at hs
      simp only [IsCollatzStep, ↓reduceIte] at hs
      rcases hs.1 with ⟨k, hk⟩
      omega
  | succ t ih =>
    have hs_prev := hstep (r + t)
    rcases ih with ⟨hx0, hb_prev⟩
    rw [hb_prev] at hs_prev
    simp only [IsCollatzStep, Bool.false_eq_true, ↓reduceIte] at hs_prev
    have hx_next : x (r + (t + 1)) = 0 := by
      rw [show r + (t + 1) = r + t + 1 by omega]
      omega
    have hs_next := hstep (r + (t + 1))
    refine ⟨hx_next, ?_⟩
    cases hb : wordAt w ((r + (t + 1)) % w.length)
    · rfl
    · rw [hb] at hs_next
      simp only [IsCollatzStep, ↓reduceIte] at hs_next
      rcases hs_next.1 with ⟨k, hk⟩
      omega

/-- Any `w.length`-periodic `IsCollatzStep` trajectory on a word with `1 ≤ shortcutOnes w`
is strictly positive everywhere (`∀ k, 1 ≤ x k`). -/
theorem periodic_collatz_pos_of_ones_pos (w : List Bool) (hones : 1 ≤ shortcutOnes w)
    (x : ℕ → ℕ)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1))) :
    ∀ k : ℕ, 1 ≤ x k := by
  have hw_pos : 0 < w.length := by
    by_contra h0
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hones
    simp [shortcutOnes] at hones
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hr0⟩ := hnot
  have hr_eq : x r = 0 := by omega
  have hall := periodic_zero_stays_zero hw_pos x hstep hr_eq
  have hfalse : ∀ k < w.length, wordAt w k = false := by
    intro k hk
    have hstep_mod := (hall (w.length - r % w.length + k)).2
    have hcong : (r + (w.length - r % w.length + k)) % w.length = k := by
      have hdiv : (r / w.length) * w.length + r % w.length = r := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod r w.length
      have hlt : r % w.length < w.length := Nat.mod_lt r hw_pos
      have hsum : r + (w.length - r % w.length + k) =
          k + w.length * (r / w.length + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm w.length (r / w.length)]
        omega
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    rwa [hcong] at hstep_mod
  have hzero := onesTotal_eq_zero_of_all_false hfalse
  rw [onesTotal_eq_shortcutOnes] at hzero
  omega

/-- **Block-Level Crandall–Eliahou Product Bound:** along any block `w : List Bool` where every
iterate satisfies `x_min ≤ x k`,
`2 ^ w.length * x_min ^ shortcutOnes w * x w.length ≤ (3 * x_min + 1) ^ shortcutOnes w * x 0`. -/
theorem collatz_list_pow_le_succ_mul (w : List Bool) (x_min : ℕ) :
    ∀ x : ℕ → ℕ,
      (∀ k < w.length, x_min ≤ x k) →
      (∀ k < w.length, IsCollatzStep (wordAt w k) (x k) (x (k + 1))) →
      2 ^ w.length * x_min ^ shortcutOnes w * x w.length ≤
        (3 * x_min + 1) ^ shortcutOnes w * x 0 := by
  induction w with
  | nil =>
    intro x _ _
    simp [shortcutOnes]
  | cons b bs ih =>
    intro x hmin hstep
    have hmin_tail : ∀ k < bs.length, x_min ≤ x (k + 1) := by
      intro k hk
      exact hmin (k + 1) (by simp only [List.length_cons]; omega)
    have hstep_tail : ∀ k < bs.length, IsCollatzStep (wordAt bs k) (x (k + 1)) (x (k + 1 + 1)) := by
      intro k hk
      have hs := hstep (k + 1) (by simp only [List.length_cons]; omega)
      simpa [wordAt] using hs
    have ih_x := ih (fun k => x (k + 1)) hmin_tail hstep_tail
    have h0 := hstep 0 (by simp only [List.length_cons]; omega)
    have hmin0 := hmin 0 (by simp only [List.length_cons]; omega)
    cases b
    · have h0' : 2 * x 1 = x 0 :=
        (by simpa [wordAt, IsCollatzStep] using h0 : Even (x 0) ∧ 2 * x 1 = x 0).2
      simp only [List.length_cons, shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add]
      calc 2 ^ (bs.length + 1) * x_min ^ shortcutOnes bs * x (bs.length + 1)
          = 2 * (2 ^ bs.length * x_min ^ shortcutOnes bs * x (bs.length + 1)) := by
            rw [pow_succ]; ring
        _ ≤ 2 * ((3 * x_min + 1) ^ shortcutOnes bs * x 1) :=
            Nat.mul_le_mul_left 2 ih_x
        _ = (3 * x_min + 1) ^ shortcutOnes bs * (2 * x 1) := by ring
        _ = (3 * x_min + 1) ^ shortcutOnes bs * x 0 := by rw [h0']
    · have h0' : 2 * x 1 = 3 * x 0 + 1 :=
        (by simpa [wordAt, IsCollatzStep] using h0 : Odd (x 0) ∧ 2 * x 1 = 3 * x 0 + 1).2
      have hstep_one : 2 * x_min * x 1 ≤ (3 * x_min + 1) * x 0 := by
        calc 2 * x_min * x 1
            = x_min * (2 * x 1) := by ring
          _ = x_min * (3 * x 0 + 1) := by rw [h0']
          _ = 3 * x_min * x 0 + x_min := by ring
          _ ≤ 3 * x_min * x 0 + x 0 := Nat.add_le_add_left hmin0 _
          _ = (3 * x_min + 1) * x 0 := by ring
      simp only [List.length_cons, shortcutOnes, ↓reduceIte]
      calc 2 ^ (bs.length + 1) * x_min ^ (1 + shortcutOnes bs) * x (bs.length + 1)
          = (2 * x_min) * (2 ^ bs.length * x_min ^ shortcutOnes bs * x (bs.length + 1)) := by
            rw [pow_succ, Nat.add_comm 1 (shortcutOnes bs), pow_succ]; ring
        _ ≤ (2 * x_min) * ((3 * x_min + 1) ^ shortcutOnes bs * x 1) :=
            Nat.mul_le_mul_left (2 * x_min) ih_x
        _ = (3 * x_min + 1) ^ shortcutOnes bs * (2 * x_min * x 1) := by ring
        _ ≤ (3 * x_min + 1) ^ shortcutOnes bs * ((3 * x_min + 1) * x 0) :=
            Nat.mul_le_mul_left _ hstep_one
        _ = (3 * x_min + 1) ^ (1 + shortcutOnes bs) * x 0 := by
            rw [Nat.add_comm 1 (shortcutOnes bs), pow_succ]; ring

private theorem periodic_shift_eq_mod {S : ℕ} (_hS : 0 < S) (x : ℕ → ℕ)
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
  | succ r ih =>
    cases w <;> simp [rotateWordLeft, rotateWordLeft1, ih]

private theorem rotateWordLeft_shortcutOnes_eq (r : ℕ) (w : List Bool) :
    shortcutOnes (rotateWordLeft r w) = shortcutOnes w := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    simp only [rotateWordLeft]
    rw [ih, shortcutOnes_rotateWordLeft1]

/-- **Periodic Crandall–Eliahou Minimum Bound:** any positive `w.length`-periodic `IsCollatzStep`
trajectory (`1 ≤ w.length`) admits a global minimum `x r₀` (`r₀ < w.length`) satisfying
`2 ^ w.length * (x r₀) ^ shortcutOnes w ≤ (3 * x r₀ + 1) ^ shortcutOnes w`. -/
theorem periodic_collatz_exists_min_pow_bound (w : List Bool) (hw_len : 1 ≤ w.length)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1))) :
    ∃ r₀ < w.length, (∀ k, x r₀ ≤ x k) ∧
      2 ^ w.length * (x r₀) ^ shortcutOnes w ≤ (3 * x r₀ + 1) ^ shortcutOnes w := by
  have hne : (Finset.range w.length).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := Finset.exists_min_image (Finset.range w.length) x hne
  have hr₀_lt : r₀ < w.length := Finset.mem_range.mp hr₀_mem
  have hall_min : ∀ k, x r₀ ≤ x k := by
    intro k
    rw [periodic_shift_eq_mod (by omega : 0 < w.length) x hx_per k]
    exact hr₀_min (k % w.length) (Finset.mem_range.mpr (Nat.mod_lt k (by omega)))
  have hrot_len : (rotateWordLeft r₀ w).length = w.length := rotateWordLeft_length_eq r₀ w
  have hrot_ones : shortcutOnes (rotateWordLeft r₀ w) = shortcutOnes w :=
    rotateWordLeft_shortcutOnes_eq r₀ w
  have hstep_rot : ∀ k < (rotateWordLeft r₀ w).length,
      IsCollatzStep (wordAt (rotateWordLeft r₀ w) k) (x (k + r₀)) (x (k + 1 + r₀)) := by
    intro k hk
    rw [hrot_len] at hk
    rw [wordAt_rotateWordLeft r₀ hk]
    have hs := hstep (k + r₀)
    rw [show k + r₀ + 1 = k + 1 + r₀ by ring] at hs
    exact hs
  have hblk := collatz_list_pow_le_succ_mul (rotateWordLeft r₀ w) (x r₀)
    (fun k => x (k + r₀)) (fun k _ => hall_min (k + r₀)) hstep_rot
  rw [hrot_len, hrot_ones] at hblk
  have hper_r : x (w.length + r₀) = x r₀ := by
    rw [Nat.add_comm w.length r₀]
    exact hx_per r₀
  simp only [Nat.zero_add] at hblk
  rw [hper_r] at hblk
  have hmul_le :
      (2 ^ w.length * (x r₀) ^ shortcutOnes w) * x r₀ ≤
        ((3 * x r₀ + 1) ^ shortcutOnes w) * x r₀ := hblk
  exact ⟨r₀, hr₀_lt, hall_min, (Nat.mul_le_mul_right_iff (hx_pos r₀)).mp hmul_le⟩

/-! ## 2. Route 2 — Unconditional Sub-`17/27` Cycle Exclusion (`x_min ≤ 146`) -/

/-- If `1 ≤ w.length`, `27 * shortcutOnes w ≤ 17 * w.length`, and `1 ≤ m` satisfies
`2 ^ w.length * m ^ shortcutOnes w ≤ (3 * m + 1) ^ shortcutOnes w`, then `m ≤ 146`. -/
theorem xmin_le_146_of_slope_le_17_27 (w : List Bool) (hw_len : 1 ≤ w.length)
    (hslope : 27 * shortcutOnes w ≤ 17 * w.length) {m : ℕ} (hm_pos : 1 ≤ m)
    (hpow : 2 ^ w.length * m ^ shortcutOnes w ≤ (3 * m + 1) ^ shortcutOnes w) :
    m ≤ 146 := by
  set S := w.length
  set A := shortcutOnes w
  by_cases hA0 : A = 0
  · rw [hA0, pow_zero, pow_zero, mul_one] at hpow
    have h2 : 2 ≤ 2 ^ S := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hw_len
    omega
  · have hA_pos : 1 ≤ A := Nat.pos_of_ne_zero hA0
    by_contra hm_ge
    have hm147 : 147 ≤ m := by omega
    have hpow17 :
        (2 ^ S * m ^ A) ^ 17 ≤ ((3 * m + 1) ^ A) ^ 17 := Nat.pow_le_pow_left hpow 17
    have h2_mono : 2 ^ (27 * A) ≤ 2 ^ (17 * S) := Nat.pow_le_pow_right (by decide) hslope
    have hA_pow : (2 ^ 27 * m ^ 17) ^ A ≤ ((3 * m + 1) ^ 17) ^ A := by
      calc (2 ^ 27 * m ^ 17) ^ A
          = 2 ^ (27 * A) * (m ^ 17) ^ A := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ ≤ 2 ^ (17 * S) * (m ^ 17) ^ A := Nat.mul_le_mul_right _ h2_mono
        _ = (2 ^ S) ^ 17 * (m ^ A) ^ 17 := by
            rw [Nat.mul_comm 17 S, Nat.pow_mul 2 S 17, ← Nat.pow_mul m 17 A,
              Nat.mul_comm 17 A, Nat.pow_mul m A 17]
        _ = (2 ^ S * m ^ A) ^ 17 := by rw [← Nat.mul_pow]
        _ ≤ ((3 * m + 1) ^ A) ^ 17 := hpow17
        _ = ((3 * m + 1) ^ 17) ^ A := by rw [← Nat.pow_mul, Nat.mul_comm A 17, Nat.pow_mul]
    have h17 : 2 ^ 27 * m ^ 17 ≤ (3 * m + 1) ^ 17 :=
      (Nat.pow_le_pow_iff_left (by omega : A ≠ 0)).mp hA_pow
    have hlin : 147 * (3 * m + 1) ≤ 442 * m := by nlinarith
    have h147_17 : (147 * (3 * m + 1)) ^ 17 ≤ (442 * m) ^ 17 :=
      Nat.pow_le_pow_left hlin 17
    have hconst : 442 ^ 17 < 147 ^ 17 * 2 ^ 27 := by decide
    have hstrict : (442 * m) ^ 17 < 147 ^ 17 * (2 ^ 27 * m ^ 17) := by
      have hm17_pos : 0 < m ^ 17 := Nat.pow_pos hm_pos
      calc (442 * m) ^ 17
          = 442 ^ 17 * m ^ 17 := by rw [Nat.mul_pow]
        _ < (147 ^ 17 * 2 ^ 27) * m ^ 17 := Nat.mul_lt_mul_of_pos_right hconst hm17_pos
        _ = 147 ^ 17 * (2 ^ 27 * m ^ 17) := by ring
    have hmul_147 : 147 ^ 17 * (2 ^ 27 * m ^ 17) ≤ 147 ^ 17 * (3 * m + 1) ^ 17 :=
      Nat.mul_le_mul_left _ h17
    rw [← Nat.mul_pow] at hmul_147
    omega

/-- Compressed Syracuse step `T(n)`. -/
def syracuseNext (n : ℕ) : ℕ :=
  if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

/-- Iterated compressed Syracuse map `T^[k](n)`. -/
def syracuseIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => syracuseIter k (syracuseNext n)

private theorem isCollatzStep_eq_syracuseNext {b : Bool} {u v : ℕ}
    (h : IsCollatzStep b u v) : v = syracuseNext u := by
  unfold IsCollatzStep at h
  unfold syracuseNext
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases h with ⟨⟨t, ht⟩, hmul⟩
    have hmod : u % 2 = 0 := by omega
    simp only [hmod, Nat.zero_ne_one, ↓reduceIte]
    omega
  · simp only [↓reduceIte] at h
    rcases h with ⟨⟨t, ht⟩, hmul⟩
    have hmod : u % 2 = 1 := by omega
    simp only [hmod, ↓reduceIte]
    omega

private theorem collatz_iter_eq_syracuseIter (w : List Bool) (x : ℕ → ℕ)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1)))
    (k r : ℕ) : x (r + k) = syracuseIter k (x r) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have h1 : x (r + (k + 1)) = x ((r + 1) + k) := by ring_nf
    rw [h1, ih (r + 1), syracuseIter, ← isCollatzStep_eq_syracuseNext (hstep r)]

private def syracuseReachesOneFuel : ℕ → ℕ → Bool
  | 0, n => n == 1
  | fuel + 1, n => n == 1 || syracuseReachesOneFuel fuel (syracuseNext n)

private theorem syracuseReachesOneFuel_sound (fuel n : ℕ)
    (h : syracuseReachesOneFuel fuel n = true) :
    ∃ k ≤ fuel, syracuseIter k n = 1 := by
  induction fuel generalizing n with
  | zero =>
    simp only [syracuseReachesOneFuel, beq_iff_eq] at h
    exact ⟨0, le_rfl, h⟩
  | succ fuel ih =>
    simp only [syracuseReachesOneFuel, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hrest
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨k, hk_le, hk_eq⟩ := ih (syracuseNext n) hrest
      exact ⟨k + 1, Nat.succ_le_succ hk_le, hk_eq⟩

private theorem syracuse_all_le_146_check :
    (List.range 147).all (fun n => n == 0 || syracuseReachesOneFuel 77 n) = true := by
  decide

theorem syracuse_reaches_one_le_146 {n : ℕ} (hn_pos : 1 ≤ n) (hn_le : n ≤ 146) :
    ∃ k ≤ 77, syracuseIter k n = 1 := by
  have hall := syracuse_all_le_146_check
  rw [List.all_eq_true] at hall
  have hmem := hall n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq] at hmem
  rcases hmem with hn0 | hfuel
  · omega
  · exact syracuseReachesOneFuel_sound 77 n hfuel

theorem syracuseIter_one_or_two (t : ℕ) :
    syracuseIter t 1 = 1 ∨ syracuseIter t 1 = 2 := by
  induction t with
  | zero => left; rfl
  | succ t ih =>
    have h12 : ∀ u, (u = 1 ∨ u = 2) → (syracuseNext u = 1 ∨ syracuseNext u = 2) := by
      intro u hu
      rcases hu with rfl | rfl <;> decide
    -- prove by shifting `syracuseIter (t + 1) 1` via step preservation
    have hgen : ∀ m u, (u = 1 ∨ u = 2) → (syracuseIter m u = 1 ∨ syracuseIter m u = 2) := by
      intro m
      induction m with
      | zero => intro u hu; exact hu
      | succ m ihm =>
        intro u hu
        exact ihm (syracuseNext u) (h12 u hu)
    exact hgen (t + 1) 1 (Or.inl rfl)

/-- **Theorem (Unconditional Sub-`17/27` Crandall–Eliahou Cycle Exclusion):**
for every parity word `w : List Bool` with `1 ≤ w.length` and `27 * shortcutOnes w ≤ 17 * w.length`:
1. Every positive `w.length`-periodic `IsCollatzStep` trajectory on `wordAt w` collapses to the
   trivial `{1, 2}` orbit (`∀ k, x k ≤ 2`).
2. Whenever `w.length < 2 * shortcutOnes w` (including the entire `(1/2, 17/27]` slope band and
   every `(23/37, 17/27)` CF-renormalization barrier family), **zero** `w.length`-periodic
   `IsCollatzStep` trajectories exist. -/
-- [Manuscript: Section 5, Theorem 5.2 (thm:sub-17-27-no-cycle)]
theorem no_nontrivial_cycle_of_slope_le_17_27 (w : List Bool)
    (hw_len : 1 ≤ w.length) (hslope : 27 * shortcutOnes w ≤ 17 * w.length) :
    (∀ x : ℕ → ℕ, (∀ k, 1 ≤ x k) → (∀ k, x (k + w.length) = x k) →
      (∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1))) →
      ∀ k, x k ≤ 2) ∧
    (w.length < 2 * shortcutOnes w →
      ∀ x : ℕ → ℕ, (∀ k, x (k + w.length) = x k) →
        (∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1))) →
        False) := by
  have h_collapse :
      ∀ x : ℕ → ℕ, (∀ k, 1 ≤ x k) → (∀ k, x (k + w.length) = x k) →
        (∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1))) →
        ∀ k, x k ≤ 2 := by
    intro x hx_pos hx_per hstep k
    obtain ⟨r₀, _, _, hpow⟩ :=
      periodic_collatz_exists_min_pow_bound w hw_len x hx_pos hx_per hstep
    have hr₀_le := xmin_le_146_of_slope_le_17_27 w hw_len hslope (hx_pos r₀) hpow
    obtain ⟨t, _, ht_eq⟩ := syracuse_reaches_one_le_146 (hx_pos r₀) hr₀_le
    have hx_one : x (r₀ + t) = 1 := by
      rw [collatz_iter_eq_syracuseIter w x hstep t r₀, ht_eq]
    have hbound_shift : ∀ m : ℕ, x (r₀ + t + m) ≤ 2 := by
      intro m
      rw [collatz_iter_eq_syracuseIter w x hstep m (r₀ + t), hx_one]
      rcases syracuseIter_one_or_two m with h1 | h2 <;> omega
    have hm_per : ∃ q, k ≤ r₀ + t + q * w.length := ⟨k + r₀ + t + 1, by nlinarith⟩
    have hk_eq : ∃ d, x k = x (r₀ + t + d) := by
      have hdiv : ∀ q r, x (r + q * w.length) = x r := by
        intro q
        induction q with
        | zero => intro r; simp
        | succ q ih =>
          intro r
          rw [show r + (q + 1) * w.length = (r + q * w.length) + w.length by ring, hx_per, ih]
      refine ⟨(k + (k + r₀ + t + 1) * w.length) - (r₀ + t), ?_⟩
      have hsum : r₀ + t + (k + (k + r₀ + t + 1) * w.length - (r₀ + t)) =
          k + (k + r₀ + t + 1) * w.length := by
        have hge : r₀ + t ≤ (k + r₀ + t + 1) * w.length := by nlinarith
        omega
      rw [hsum, hdiv (k + r₀ + t + 1) k]
    obtain ⟨d, hd⟩ := hk_eq
    rw [hd]
    exact hbound_shift d
  refine ⟨h_collapse, ?_⟩
  intro hgt2 x hx_per hstep
  have hones_pos : 1 ≤ shortcutOnes w := by omega
  have hx_pos := periodic_collatz_pos_of_ones_pos w hones_pos x hstep
  have hle2 := h_collapse x hx_pos hx_per hstep
  have hsum : ∀ t ≤ w.length,
      x t + t = x 0 + 2 * onesTotal t (wordAt w) := by
    intro t _
    induction t with
    | zero => simp [onesTotal]
    | succ t ih =>
      have iht := ih (by omega)
      have hs := hstep t
      have hx1 : 1 ≤ x t := hx_pos t
      have hx2 : x t ≤ 2 := hle2 t
      have hwt : wordAt w (t % w.length) = wordAt w t := by
        have hmod : t % w.length = t := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
      have hs' := hs
      rw [hwt] at hs'
      rw [onesTotal_succ]
      have hcases : x t = 1 ∨ x t = 2 := by omega
      rcases hcases with hx1_eq | hx2_eq
      · have hb : wordAt w t = true := by
          cases hb0 : wordAt w t
          · rw [hb0] at hs'
            simp only [IsCollatzStep, Bool.false_eq_true, ↓reduceIte] at hs'
            rcases hs'.1 with ⟨m, hm⟩
            omega
          · rfl
        rw [hb] at hs' ⊢
        simp only [IsCollatzStep, ↓reduceIte] at hs' ⊢
        omega
      · have hb : wordAt w t = false := by
          cases hb0 : wordAt w t
          · rfl
          · rw [hb0] at hs'
            simp only [IsCollatzStep, ↓reduceIte] at hs'
            rcases hs'.1 with ⟨m, hm⟩
            omega
        rw [hb] at hs' ⊢
        simp only [IsCollatzStep, Bool.false_eq_true, ↓reduceIte] at hs' ⊢
        omega
  have hS := hsum w.length le_rfl
  rw [show x w.length = x 0 by simpa using hx_per 0, onesTotal_eq_shortcutOnes] at hS
  omega

/-! ## 3. Route 1 — Baker–Rhin Universal Polynomial Ceiling & Infinite Stern–Brocot Tower Closure -/

/-- **Universal Baker–Rhin / Padé Cycle-Minimum Polynomial Ceiling:**
for **every** parity word `w : List Bool` with `1 ≤ shortcutOnes w` and `3 ^ shortcutOnes w < 2 ^ w.length`,
every `w.length`-periodic `IsCollatzStep` trajectory `x` along `wordAt w` satisfies
`x r₀ ≤ 5 * 10 ^ 55 * w.length ^ 15` at its global minimum `x r₀`. -/
-- [Manuscript: Section 4, Theorem 4.2(1) (thm:baker-rhin-tower)]
theorem baker_rhin_cycle_min_poly_bound (w : List Bool)
    (hones : 1 ≤ shortcutOnes w) (hratio : 3 ^ shortcutOnes w < 2 ^ w.length)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1))) :
    ∃ r₀ < w.length, (∀ k, x r₀ ≤ x k) ∧ x r₀ ≤ 5 * 10 ^ 55 * w.length ^ 15 := by
  set S := w.length
  set A := shortcutOnes w
  have hAS : A < S := CollatzAnalytic.exponent_lt A S hratio
  have hS_pos : 1 ≤ S := by omega
  have hx_pos := periodic_collatz_pos_of_ones_pos w hones x hstep
  obtain ⟨r₀, hr₀_lt, hr₀_min, hpow⟩ :=
    periodic_collatz_exists_min_pow_bound w hS_pos x hx_pos hx_per hstep
  refine ⟨r₀, hr₀_lt, hr₀_min, ?_⟩
  set m : ℕ := x r₀
  have hm_pos : 1 ≤ m := hx_pos r₀
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpowR : (2 : ℝ) ^ S * (m : ℝ) ^ A ≤ (3 * (m : ℝ) + 1) ^ A := by exact_mod_cast hpow
  have h3m_eq : 3 * (m : ℝ) + 1 = (3 : ℝ) * (m : ℝ) * (1 + 1 / (3 * (m : ℝ))) := by
    field_simp
  have hexp_step : (1 + 1 / (3 * (m : ℝ))) ^ A ≤ Real.exp ((A : ℝ) / (3 * (m : ℝ))) := by
    have h1 := Real.add_one_le_exp (1 / (3 * (m : ℝ)))
    have hle : 1 + 1 / (3 * (m : ℝ)) ≤ Real.exp (1 / (3 * (m : ℝ))) := by linarith
    have hnn : 0 ≤ 1 + 1 / (3 * (m : ℝ)) := by positivity
    calc (1 + 1 / (3 * (m : ℝ))) ^ A
        ≤ (Real.exp (1 / (3 * (m : ℝ)))) ^ A := pow_le_pow_left₀ hnn hle A
      _ = Real.exp ((A : ℝ) * (1 / (3 * (m : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((A : ℝ) / (3 * (m : ℝ))) := by ring_nf
  have h_prod_R : (2 : ℝ) ^ S * (m : ℝ) ^ A ≤
      (3 : ℝ) ^ A * (m : ℝ) ^ A * Real.exp ((A : ℝ) / (3 * (m : ℝ))) := by
    calc (2 : ℝ) ^ S * (m : ℝ) ^ A
        ≤ (3 * (m : ℝ) + 1) ^ A := hpowR
      _ = ((3 : ℝ) * (m : ℝ) * (1 + 1 / (3 * (m : ℝ)))) ^ A := by rw [h3m_eq]
      _ = (3 : ℝ) ^ A * (m : ℝ) ^ A * (1 + 1 / (3 * (m : ℝ))) ^ A := by
          rw [mul_pow, mul_pow]
      _ ≤ (3 : ℝ) ^ A * (m : ℝ) ^ A * Real.exp ((A : ℝ) / (3 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_step (by positivity)
  have hmA_pos : (0 : ℝ) < (m : ℝ) ^ A := by positivity
  have h_cancel : (2 : ℝ) ^ S ≤ (3 : ℝ) ^ A * Real.exp ((A : ℝ) / (3 * (m : ℝ))) := by
    have hrhs : (3 : ℝ) ^ A * (m : ℝ) ^ A * Real.exp ((A : ℝ) / (3 * (m : ℝ))) =
        ((3 : ℝ) ^ A * Real.exp ((A : ℝ) / (3 * (m : ℝ)))) * (m : ℝ) ^ A := by ring
    rw [hrhs] at h_prod_R
    exact le_of_mul_le_mul_right h_prod_R hmA_pos
  have hlog : Real.log ((2 : ℝ) ^ S) ≤ Real.log ((3 : ℝ) ^ A * Real.exp ((A : ℝ) / (3 * (m : ℝ)))) :=
    Real.log_le_log (by positivity) h_cancel
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_pow,
    Real.log_exp] at hlog
  have hlin_le : (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 ≤ (A : ℝ) / (3 * (m : ℝ)) := by
    linarith
  have h3m_pos : (0 : ℝ) < 3 * (m : ℝ) := by positivity
  have hmul_3m : ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) * (3 * (m : ℝ)) ≤ (S : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hlin_le h3m_pos.le
    have hdiv : (A : ℝ) / (3 * (m : ℝ)) * (3 * (m : ℝ)) = (A : ℝ) := by field_simp
    have hAS_R : (A : ℝ) ≤ (S : ℝ) := by exact_mod_cast hAS.le
    linarith
  have hrhin := CollatzAnalytic.linear_form_kappa14_tight_small S A hS_pos hAS.le
  have hlf_pos := CollatzAnalytic.linear_form_pos A S hratio
  rw [abs_of_pos hlf_pos] at hrhin
  set L : ℝ := (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3
  have h3m_le : 3 * (m : ℝ) ≤ (15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 15 := by
    have hstep1 : 3 * (m : ℝ) ≤
        3 * (m : ℝ) * (L * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)) := by
      calc 3 * (m : ℝ) = 3 * (m : ℝ) * 1 := by ring
        _ ≤ 3 * (m : ℝ) * (L * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)) :=
          mul_le_mul_of_nonneg_left hrhin h3m_pos.le
    have hstep2 : 3 * (m : ℝ) * (L * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)) =
        (L * (3 * (m : ℝ))) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) := by ring
    have hstep3 : (L * (3 * (m : ℝ))) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) ≤
        (S : ℝ) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) :=
      mul_le_mul_of_nonneg_right hmul_3m (by positivity)
    have hstep4 : (S : ℝ) * ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) =
        (15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 15 := by
      rw [show (15 : ℕ) = 14 + 1 by decide, pow_succ]; ring
    linarith
  have h15_eq : ((15 * 10 ^ 55 * S ^ 15 : ℕ) : ℝ) = (15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 15 := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  have hcast : ((3 * m : ℕ) : ℝ) ≤ ((15 * 10 ^ 55 * S ^ 15 : ℕ) : ℝ) := by
    rw [h15_eq, Nat.cast_mul, Nat.cast_ofNat]
    exact h3m_le
  have hnat : 3 * m ≤ 15 * 10 ^ 55 * S ^ 15 := by exact_mod_cast hcast
  omega

/-- Suffix growth bound `3 ^ |v|₁ ≤ 6 * 2 ^ |v|` across every suffix `v <:+ B`. -/
def SuffixBounded6 (B : List Bool) : Prop :=
  ∀ v : List Bool, v <:+ B → 3 ^ shortcutOnes v ≤ 6 * 2 ^ v.length

/-- Any `SuffixBounded6` block `u` satisfies `shortcutWordDrift u ≤ 6 * u.length * 2 ^ u.length`. -/
theorem drift_le_of_suffixBounded6 {u : List Bool} (h : SuffixBounded6 u) :
    shortcutWordDrift u ≤ 6 * u.length * 2 ^ u.length := by
  induction u with
  | nil => simp [shortcutWordDrift]
  | cons b bs ih =>
    have hbs_suf : bs <:+ b :: bs := ⟨[b], rfl⟩
    have hbs : SuffixBounded6 bs := fun v hv => h v (hv.trans hbs_suf)
    have ih' := ih hbs
    cases b
    · simp only [shortcutWordDrift, List.length_cons, pow_succ]
      have hmul : 2 * shortcutWordDrift bs ≤ 2 * (6 * bs.length * 2 ^ bs.length) :=
        Nat.mul_le_mul_left 2 ih'
      calc 2 * shortcutWordDrift bs
          ≤ 6 * bs.length * (2 ^ bs.length * 2) := by linarith
        _ ≤ 6 * (bs.length + 1) * (2 ^ bs.length * 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (Nat.le_succ _))
    · have h3bs : 3 ^ shortcutOnes bs ≤ 6 * 2 ^ bs.length := h bs hbs_suf
      simp only [shortcutWordDrift, List.length_cons, pow_succ]
      calc 3 ^ shortcutOnes bs + 2 * shortcutWordDrift bs
          ≤ 6 * 2 ^ bs.length + 2 * (6 * bs.length * 2 ^ bs.length) := by omega
        _ = 6 * (bs.length + 1) * (2 ^ bs.length * 2) - 6 * 2 ^ bs.length := by
            have : 6 * (bs.length + 1) * (2 ^ bs.length * 2) =
                6 * 2 ^ bs.length + 2 * (6 * bs.length * 2 ^ bs.length) + 6 * 2 ^ bs.length := by ring
            omega
        _ ≤ 6 * (bs.length + 1) * (2 ^ bs.length * 2) := Nat.sub_le _ _

/-- Lower mechanical word of length `P` and `Q` ones:
bit `k` is `true` iff `((k + 1) * Q) / P ≠ (k * Q) / P`. -/
def mechList (P Q : ℕ) : List Bool :=
  (List.range P).map fun k => decide (((k + 1) * Q) / P ≠ (k * Q) / P)

private def mechSlice (P Q k : ℕ) : ℕ → List Bool
  | 0 => []
  | m + 1 => decide (((k + 1) * Q) / P ≠ (k * Q) / P) :: mechSlice P Q (k + 1) m

private theorem mechList_drop_eq_mechSlice {P Q i : ℕ} (_hi : i ≤ P) :
    (mechList P Q).drop i = mechSlice P Q i (P - i) := by
  have hlen_slice : ∀ k m, (mechSlice P Q k m).length = m := by
    intro k m
    induction m generalizing k with
    | zero => rfl
    | succ m ih => simp [mechSlice, ih]
  have hget_slice : ∀ k m t (ht : t < m),
      (mechSlice P Q k m)[t]'(by rw [hlen_slice]; exact ht) =
        decide (((k + t + 1) * Q) / P ≠ ((k + t) * Q) / P) := by
    intro k m
    induction m generalizing k with
    | zero => intro t ht; omega
    | succ m ih =>
      intro t ht
      cases t with
      | zero => simp [mechSlice]
      | succ t =>
        have h' := ih (k + 1) t (by omega)
        simp only [mechSlice, List.getElem_cons_succ]
        rw [h']
        have h1 : k + 1 + t + 1 = k + (t + 1) + 1 := by omega
        have h2 : k + 1 + t = k + (t + 1) := by omega
        rw [h1, h2]
  apply List.ext_getElem
  · rw [List.length_drop, hlen_slice]; simp [mechList]
  · intro t ht1 ht2
    rw [List.getElem_drop, hget_slice i (P - i) t (by rw [hlen_slice] at ht2; exact ht2)]
    simp only [mechList, List.getElem_map, List.getElem_range]

private theorem shortcutOnes_mechSlice {P Q : ℕ} (hP : 1 ≤ P) (hQP : Q ≤ P) :
    ∀ m k : ℕ, k + m = P →
      shortcutOnes (mechSlice P Q k m) = Q - (k * Q) / P := by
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
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_left hQP _
      calc ((k + 1) * Q) / P ≤ (k * Q + P) / P := Nat.div_le_div_right h1
        _ = (k * Q) / P + 1 := Nat.add_div_right _ (by omega)
    have hq_top : ((k + 1) * Q) / P ≤ Q := by
      have h1 : (k + 1) * Q ≤ P * Q := Nat.mul_le_mul_right Q (by omega)
      calc ((k + 1) * Q) / P ≤ (P * Q) / P := Nat.div_le_div_right h1
        _ = Q := by rw [Nat.mul_comm P Q]; exact Nat.mul_div_left Q (by omega)
    rw [mechSlice, shortcutOnes, ihk]
    by_cases hne : ((k + 1) * Q) / P ≠ (k * Q) / P
    · have hbit : decide (((k + 1) * Q) / P ≠ (k * Q) / P) = true := decide_eq_true hne
      rw [hbit]
      simp only [↓reduceIte]
      omega
    · have hbit : decide (((k + 1) * Q) / P ≠ (k * Q) / P) = false :=
        decide_eq_false hne
      rw [hbit]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have heq : ((k + 1) * Q) / P = (k * Q) / P := by omega
      rw [heq]

private theorem isSuffix_eq_drop {v B : List Bool} (hv : v <:+ B) :
    v = B.drop (B.length - v.length) := by
  rcases hv with ⟨p, hp⟩
  have hlen : p.length + v.length = B.length := by
    rw [← hp, List.length_append]
  have hp_len : B.length - v.length = p.length := by omega
  rw [hp_len, ← hp, List.drop_left]

/-- **Unconditional Suffix Boundedness of Lower Mechanical Words:**
whenever `1 ≤ P`, `Q ≤ P`, and `3 ^ Q ≤ 2 ^ (P + 1)` (which holds for **every** convergent of
`log₃ 2`, both lower and upper!), every suffix `v <:+ mechList P Q` satisfies
`3 ^ shortcutOnes v ≤ 6 * 2 ^ v.length`. -/
-- [Manuscript: Section 4, Lemma for Theorem 4.2 (thm:baker-rhin-tower)]
theorem mechList_suffixBounded6 {P Q : ℕ} (hP : 1 ≤ P) (hQP : Q ≤ P) (hpow : 3 ^ Q ≤ 2 ^ (P + 1)) :
    SuffixBounded6 (mechList P Q) := by
  intro v hv
  have hml_len : (mechList P Q).length = P := by simp [mechList]
  have hv_len : v.length ≤ P := by
    rw [← hml_len]
    exact hv.length_le
  set i := P - v.length
  have hi_le : i ≤ P := Nat.sub_le P v.length
  have hv_drop : v = (mechList P Q).drop i := by
    have hs := isSuffix_eq_drop hv
    rwa [hml_len] at hs
  have hsub_len : P - i = v.length := by omega
  have hv_slice : v = mechSlice P Q i v.length := by
    calc v = (mechList P Q).drop i := hv_drop
      _ = mechSlice P Q i (P - i) := mechList_drop_eq_mechSlice hi_le
      _ = mechSlice P Q i v.length := congrArg (mechSlice P Q i) hsub_len
  have hones_v : shortcutOnes v = Q - (i * Q) / P := by
    rw [hv_slice]
    exact shortcutOnes_mechSlice hP hQP v.length i (by omega)
  set a := shortcutOnes v
  set m := v.length
  by_cases ha0 : a = 0
  · rw [ha0, pow_zero]
    have h2pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    omega
  · have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero ha0
    have ha_le : (a - 1) * P ≤ m * Q := by
      have hi_lt : i * Q < ((i * Q) / P + 1) * P := by
        have hdiv := Nat.div_add_mod (i * Q) P
        have hmod := Nat.mod_lt (i * Q) (by omega : 0 < P)
        have hmul : ((i * Q) / P + 1) * P = P * ((i * Q) / P) + P := by ring
        omega
      have ha_sub : a - 1 = Q - ((i * Q) / P + 1) := by omega
      have hmul_sub : (a - 1) * P = Q * P - ((i * Q) / P + 1) * P := by
        rw [ha_sub, Nat.sub_mul]
      have hm_eq : m * Q = Q * P - i * Q := by
        have hiP : i + m = P := by omega
        calc m * Q = Q * m := by ring
          _ = Q * (P - i) := by rw [show m = P - i by omega]
          _ = Q * P - Q * i := Nat.mul_sub_left_distrib Q P i
          _ = Q * P - i * Q := by rw [Nat.mul_comm Q i]
      have hq_le_Q : (i * Q) / P + 1 ≤ Q := by omega
      have hqp : ((i * Q) / P + 1) * P ≤ Q * P := Nat.mul_le_mul_right P hq_le_Q
      omega
    have hpow_P : (3 ^ (a - 1)) ^ P ≤ (2 ^ (m + 1)) ^ P := by
      calc (3 ^ (a - 1)) ^ P
          = 3 ^ ((a - 1) * P) := by rw [← Nat.pow_mul]
        _ ≤ 3 ^ (m * Q) := Nat.pow_le_pow_right (by decide) ha_le
        _ = (3 ^ Q) ^ m := by rw [Nat.mul_comm m Q, Nat.pow_mul]
        _ ≤ (2 ^ (P + 1)) ^ m := Nat.pow_le_pow_left hpow m
        _ = 2 ^ (m * P + m) := by rw [← Nat.pow_mul]; congr 1; ring
        _ ≤ 2 ^ (m * P + P) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2 ^ (m + 1)) ^ P := by rw [← Nat.pow_mul]; congr 1; ring
    have h3_le : 3 ^ (a - 1) ≤ 2 ^ (m + 1) :=
      (Nat.pow_le_pow_iff_left (by omega : P ≠ 0)).mp hpow_P
    calc 3 ^ a = 3 ^ ((a - 1) + 1) := by rw [Nat.sub_add_cancel ha_pos]
      _ = 3 * 3 ^ (a - 1) := by rw [pow_succ]; ring
      _ ≤ 3 * 2 ^ (m + 1) := Nat.mul_le_mul_left 3 h3_le
      _ = 6 * 2 ^ m := by rw [pow_succ]; ring

private theorem asyncBlockOffset_append_suffix (U V : List Bool) :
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
      have hl : bs ++ suf ++ [b] = bs ++ (suf ++ [b]) := List.append_assoc bs suf [b]
      have hr : j ≤ bs.length := hj'
      have hleft := ih bs (suf ++ [b]) hr
      have hright := ih bs [b] hr
      rw [hl, hleft, hright]

private theorem asyncBlocksWord_split_at (U V : List Bool) :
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
  | nil =>
    intro r₀ hr₀
    simp [asyncBlocksWord, genBlocksWord] at hr₀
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
        | nil =>
          right
          refine ⟨rfl, rfl⟩
        | cons b2 bs2 =>
          left
          refine ⟨by simp, ?_⟩
          have hadd : (B.take r₀).length + (B.drop r₀).length = B.length := by
            rw [← List.length_append, List.take_append_drop]
          rw [hadd]
          cases b <;> simp [B, asyncBlockOffset]
    · have hr₀' : r₀ - B.length < (asyncBlocksWord U V bs).length := by
        rw [hw_eq, List.length_append] at hr₀
        omega
      obtain ⟨j', pref', u, suf, hj'_le, hu_suf, hu_pos, hsplit', hpref', hbdry'⟩ :=
        ih (r₀ - B.length) hr₀'
      refine ⟨j' + 1, B ++ pref', u, suf, ?_, hu_suf, hu_pos, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · rw [hw_eq, hsplit']; simp only [List.append_assoc]
      · rw [List.length_append, hpref']; omega
      · rcases hbdry' with ⟨hj'_lt, hsum'⟩ | ⟨hj'_eq, hsuf'⟩
        · left
          refine ⟨by simp only [List.length_cons]; omega, ?_⟩
          have h_off : asyncBlockOffset U V (j' + 1) (b :: bs) =
              B.length + asyncBlockOffset U V j' (bs ++ [b]) := by
            cases b <;> rfl
          have h_app : asyncBlockOffset U V j' (bs ++ [b]) = asyncBlockOffset U V j' bs :=
            asyncBlockOffset_append_suffix U V j' bs [b] hj'_le
          rw [h_off, h_app, ← hsum', List.length_append, Nat.add_assoc]
        · right
          refine ⟨by simp only [List.length_cons]; omega, hsuf'⟩

private theorem wordAt_append_middle (pref u suf : List Bool) {k : ℕ} (hk : k < u.length) :
    wordAt (pref ++ u ++ suf) (pref.length + k) = wordAt u k := by
  rw [List.append_assoc, wordAt_append_ge (by omega),
    show pref.length + k - pref.length = k by omega, wordAt_append_lt hk]

private theorem baker_rhin_async_smooth_det_lt
    (U V : List Bool) (a b : ℕ)
    (hU_len_pos : 1 ≤ U.length) (hV_len_pos : 1 ≤ V.length)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hU_two : 2 ^ U.length ≤ 2 * 3 ^ shortcutOnes U)
    (hV_sup : 2 ^ V.length ≤ 3 ^ shortcutOnes V)
    (hdet : listStammerDet U V = (2 : ℤ) ^ a * (3 : ℤ) ^ b)
    (hnd_U : ¬ ((2 ^ U.length - 3 ^ shortcutOnes U) ∣ shortcutWordDrift U))
    (hsuf_U : SuffixBounded6 U) (hsuf_V : SuffixBounded6 V)
    (s : List Bool) (hs_ne : s ≠ [])
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord U V s) < 2 ^ (asyncBlocksWord U V s).length) :
    ∀ x : ℕ → ℕ,
      (∀ k, x (k + (asyncBlocksWord U V s).length) = x k) →
      (∀ k, IsCollatzStep (wordAt (asyncBlocksWord U V s)
        (k % (asyncBlocksWord U V s).length)) (x k) (x (k + 1))) →
      2 ^ a * 3 ^ b < 2 ^ 189 * (asyncBlocksWord U V s).length ^ 15 * 3 ^ shortcutOnes U := by
  set w := asyncBlocksWord U V s
  have hw_ones_ge : 1 ≤ shortcutOnes w := by
    have hc : 1 ≤ s.count false ∨ 1 ≤ s.count true := by
      cases s with
      | nil => contradiction
      | cons hd tl => cases hd <;> simp
    change 1 ≤ shortcutOnes (asyncBlocksWord U V s)
    rw [asyncBlocksWord_shortcutOnes]
    rcases hc with hf | ht <;> nlinarith
  have hf_mem : 1 ≤ s.count false := by
    by_contra hc0
    have hcf : s.count false = 0 := by omega
    have hw_len : w.length = V.length * s.count true := by
      dsimp [w]; rw [asyncBlocksWord_length, hcf]; ring
    have hw_ones : shortcutOnes w = shortcutOnes V * s.count true := by
      dsimp [w]; rw [asyncBlocksWord_shortcutOnes, hcf]; ring
    have hge : 2 ^ w.length ≤ 3 ^ shortcutOnes w := by
      rw [hw_len, hw_ones, Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_le_pow_left hV_sup (s.count true)
    omega
  have hU_le_w : U.length ≤ w.length := by
    dsimp [w]; rw [asyncBlocksWord_length]
    nlinarith
  intro x hx_per hstep
  obtain ⟨r₀, hr₀_lt, _, hr₀_poly⟩ :=
    baker_rhin_cycle_min_poly_bound w hw_ones_ge hratio x hx_per hstep
  obtain ⟨j, pref, u, suf, _, hu_suf, hu_pos, hw_split, hpref_len, hbdry⟩ :=
    asyncBlocksWord_split_at U V s r₀ hr₀_lt
  have hsuf_u : SuffixBounded6 u := by
    rcases hu_suf with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · intro v hv; exact hsuf_U v (hv.trans ⟨p, rfl⟩)
    · intro v hv; exact hsuf_V v (hv.trans ⟨p, rfl⟩)
  have hw_len_split : w.length = pref.length + u.length + suf.length := by
    change (asyncBlocksWord U V s).length = pref.length + u.length + suf.length
    rw [hw_split, List.length_append, List.length_append]
  have hu_le_w : u.length ≤ w.length := by omega
  have hu_steps : ∀ k < u.length, IsCollatzStep (wordAt u k) (x (r₀ + k)) (x (r₀ + k + 1)) := by
    intro k hk
    have hlt_w : r₀ + k < w.length := by omega
    have hmod : (r₀ + k) % w.length = r₀ + k := Nat.mod_eq_of_lt hlt_w
    have hwat : wordAt w (r₀ + k) = wordAt u k := by
      dsimp [w]
      rw [hw_split, ← hpref_len]
      exact wordAt_append_middle pref u suf hk
    have hs := hstep (r₀ + k)
    rw [hmod, hwat] at hs
    exact hs
  have hblk_u := collatz_block_eq_wordC u.length (wordAt u) (fun k => x (r₀ + k))
    (fun k hk => by simpa [Nat.add_assoc] using hu_steps k hk)
  rw [onesTotal_eq_shortcutOnes u, wordC_eq_shortcutWordDrift u] at hblk_u
  have h3_u : 3 ^ shortcutOnes u ≤ 6 * 2 ^ u.length := hsuf_u u ⟨[], rfl⟩
  have hdr_u : shortcutWordDrift u ≤ 6 * u.length * 2 ^ u.length :=
    drift_le_of_suffixBounded6 hsuf_u
  have hnext_le : x (r₀ + u.length) ≤ 6 * x r₀ + 6 * u.length := by
    have h2pos : 0 < 2 ^ u.length := Nat.pow_pos (by decide)
    have hmul : 2 ^ u.length * x (r₀ + u.length) ≤ 2 ^ u.length * (6 * x r₀ + 6 * u.length) := by
      calc 2 ^ u.length * x (r₀ + u.length)
          = 3 ^ shortcutOnes u * x r₀ + shortcutWordDrift u := hblk_u
        _ ≤ (6 * 2 ^ u.length) * x r₀ + 6 * u.length * 2 ^ u.length := by
            have h1 : 3 ^ shortcutOnes u * x r₀ ≤ (6 * 2 ^ u.length) * x r₀ :=
              Nat.mul_le_mul_right _ h3_u
            omega
        _ = 2 ^ u.length * (6 * x r₀ + 6 * u.length) := by ring
    exact Nat.le_of_mul_le_mul_left hmul h2pos
  have hfloor_bdry : ∀ j',
      2 ^ a * 3 ^ b ≤
        (2 ^ U.length - 3 ^ shortcutOnes U) * x (asyncBlockOffset U V j' s) +
          shortcutWordDrift U := by
    intro j'
    have hrot := periodic_collatz_trajectory_rot_eq w (by omega) hratio.le x hx_per hstep
      (asyncBlockOffset U V j' s)
    exact async_smooth_det_all_block_boundaries_floor U V a b
      hU_len_pos hV_len_pos hU_ones hV_ones hU_sub (Or.inl hdet) hnd_U
      s hs_ne hratio j' (x (asyncBlockOffset U V j' s)) hrot
  have hbdry_bound : ∃ j', x (asyncBlockOffset U V j' s) ≤ 6 * x r₀ + 6 * u.length := by
    rcases hbdry with ⟨_, hsum_eq⟩ | ⟨_, hsuf_nil⟩
    · refine ⟨j, ?_⟩
      rw [← hsum_eq, hpref_len]
      exact hnext_le
    · refine ⟨0, ?_⟩
      have hlen_w : r₀ + u.length = w.length := by
        rw [hsuf_nil, List.length_nil, hpref_len] at hw_len_split
        omega
      have hper0 : x (r₀ + u.length) = x 0 := by
        rw [hlen_w]
        simpa using hx_per 0
      simpa [asyncBlockOffset, hper0] using hnext_le
  obtain ⟨j', hx_bdry⟩ := hbdry_bound
  have hfl := hfloor_bdry j'
  have hdr_U : shortcutWordDrift U ≤ 6 * U.length * 2 ^ U.length :=
    drift_le_of_suffixBounded6 hsuf_U
  have hU_diff_le : 2 ^ U.length - 3 ^ shortcutOnes U ≤ 3 ^ shortcutOnes U := by omega
  have hdr_U_scaled : shortcutWordDrift U ≤ 12 * w.length * 3 ^ shortcutOnes U := by
    calc shortcutWordDrift U ≤ 6 * U.length * 2 ^ U.length := hdr_U
      _ ≤ 6 * U.length * (2 * 3 ^ shortcutOnes U) := Nat.mul_le_mul_left _ hU_two
      _ = 12 * U.length * 3 ^ shortcutOnes U := by ring
      _ ≤ 12 * w.length * 3 ^ shortcutOnes U :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 hU_le_w)
  have h3U_pos : 0 < 3 ^ shortcutOnes U := Nat.pow_pos (by decide)
  have h2V_mul : 2 ^ a * 3 ^ b ≤
      (x (asyncBlockOffset U V j' s) + 12 * w.length) * 3 ^ shortcutOnes U := by
    calc 2 ^ a * 3 ^ b
        ≤ (2 ^ U.length - 3 ^ shortcutOnes U) * x (asyncBlockOffset U V j' s) +
            shortcutWordDrift U := hfl
      _ ≤ 3 ^ shortcutOnes U * x (asyncBlockOffset U V j' s) +
            12 * w.length * 3 ^ shortcutOnes U := by
          have h1 := Nat.mul_le_mul_right (x (asyncBlockOffset U V j' s)) hU_diff_le
          omega
      _ = (x (asyncBlockOffset U V j' s) + 12 * w.length) * 3 ^ shortcutOnes U := by ring
  have hw_pos : 1 ≤ w.length := by omega
  have hw_le_pow15 : w.length ≤ w.length ^ 15 := Nat.le_self_pow (by decide) w.length
  have hconst_lt : 30 * 10 ^ 55 + 18 < 2 ^ 189 := by norm_num
  have hw15_pos : 0 < w.length ^ 15 := Nat.pow_pos hw_pos
  have h6x : 6 * x r₀ ≤ 6 * (5 * 10 ^ 55 * w.length ^ 15) := Nat.mul_le_mul_left 6 hr₀_poly
  have h6x' : 6 * (5 * 10 ^ 55 * w.length ^ 15) = 30 * 10 ^ 55 * w.length ^ 15 := by ring
  have h18_pow : 18 * w.length ≤ 18 * w.length ^ 15 := Nat.mul_le_mul_left 18 hw_le_pow15
  have hcap_lt : x (asyncBlockOffset U V j' s) + 12 * w.length < 2 ^ 189 * w.length ^ 15 := by
    calc x (asyncBlockOffset U V j' s) + 12 * w.length
        ≤ (6 * x r₀ + 6 * u.length) + 12 * w.length := Nat.add_le_add_right hx_bdry _
      _ ≤ 6 * x r₀ + 18 * w.length := by
          have : 6 * u.length ≤ 6 * w.length := Nat.mul_le_mul_left 6 hu_le_w
          omega
      _ ≤ 30 * 10 ^ 55 * w.length ^ 15 + 18 * w.length ^ 15 := by
          exact Nat.add_le_add (h6x' ▸ h6x) h18_pow
      _ = (30 * 10 ^ 55 + 18) * w.length ^ 15 := by ring
      _ < 2 ^ 189 * w.length ^ 15 := Nat.mul_lt_mul_of_pos_right hconst_lt hw15_pos
  exact lt_of_le_of_lt h2V_mul (Nat.mul_lt_mul_of_pos_right hcap_lt h3U_pos)

/-- **Theorem (Baker–Rhin × Lower Stern–Brocot Infinite Tower Exclusion):**
for **any** lower Stern–Brocot convergent pair `(U, V)` (`IsLowerSternBrocotPair U V`) satisfying:
- straddling slopes `3 ^ |U|₁ < 2 ^ |U| ≤ 2 * 3 ^ |U|₁` (`1 ≤ |U|₁`) and `2 ^ |V| ≤ 3 ^ |V|₁` (`1 ≤ |V|₁`),
- base non-divisibility `(2 ^ |U| - 3 ^ |U|₁) ∤ C(U)`, and
- suffix bounds `SuffixBounded6 U` and `SuffixBounded6 V` (proved unconditionally for all
  mechanical blocks in `mechList_suffixBounded6`),
**every** asynchronous selector `s ≠ []` whose word `w = asyncBlocksWord U V s` satisfies
`3 ^ |w|₁ < 2 ^ |w|` and `2 ^ 189 * |w| ^ 15 ≤ 2 ^ (|V| - 1)` admits **no** `|w|`-periodic
`IsCollatzStep` Collatz trajectory. -/
-- [Manuscript: Section 4, Theorem 4.2(2) (thm:baker-rhin-tower)]
theorem baker_rhin_stern_brocot_tower_no_cycle
    (U V : List Bool)
    (hsb : IsLowerSternBrocotPair U V)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hU_two : 2 ^ U.length ≤ 2 * 3 ^ shortcutOnes U)
    (hV_sup : 2 ^ V.length ≤ 3 ^ shortcutOnes V)
    (hnd_U : ¬ ((2 ^ U.length - 3 ^ shortcutOnes U) ∣ shortcutWordDrift U))
    (hsuf_U : SuffixBounded6 U) (hsuf_V : SuffixBounded6 V)
    (s : List Bool) (hs_ne : s ≠ [])
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord U V s) < 2 ^ (asyncBlocksWord U V s).length)
    (hS_cap : 2 ^ 189 * (asyncBlocksWord U V s).length ^ 15 ≤ 2 ^ (V.length - 1)) :
    ∀ x : ℕ → ℕ,
      (∀ k, x (k + (asyncBlocksWord U V s).length) = x k) →
      (∀ k, IsCollatzStep (wordAt (asyncBlocksWord U V s)
        (k % (asyncBlocksWord U V s).length)) (x k) (x (k + 1))) →
      False := by
  have hU_len_pos : 1 ≤ U.length := by
    have h2 : 1 < 2 ^ U.length := by
      have h3 : 1 ≤ 3 ^ shortcutOnes U := Nat.one_le_pow _ _ (by decide)
      omega
    by_contra h0
    have hlen0 : U.length = 0 := by omega
    rw [hlen0] at h2
    simp at h2
  have hV_len_pos : 1 ≤ V.length := by
    have hle := shortcutOnes_le_length V
    omega
  intro x hx_per hstep
  have hlt := baker_rhin_async_smooth_det_lt U V (V.length - 1) (shortcutOnes U)
    hU_len_pos hV_len_pos hU_ones hV_ones hU_sub hU_two hV_sup
    (lowerSternBrocotPair_stammerDet hsb) hnd_U hsuf_U hsuf_V s hs_ne hratio x hx_per hstep
  have h3U_pos : 0 < 3 ^ shortcutOnes U := Nat.pow_pos (by decide)
  have h2V_lt : 2 ^ (V.length - 1) < 2 ^ 189 * (asyncBlocksWord U V s).length ^ 15 :=
    Nat.lt_of_mul_lt_mul_right hlt
  exact absurd h2V_lt (not_lt_of_ge hS_cap)

/-- **Theorem (Baker–Rhin × Upper Stern–Brocot Infinite Tower Exclusion):**
for **any** upper Stern–Brocot convergent pair `(U, V)` (`IsUpperSternBrocotPair U V`) satisfying
the same straddling-slope, base non-divisibility, and suffix hypotheses, **every** asynchronous
selector `s ≠ []` whose word `w = asyncBlocksWord U V s` satisfies `3 ^ |w|₁ < 2 ^ |w|` and
`2 ^ 189 * |w| ^ 15 * 3 ^ |U|₁ ≤ 2 ^ (|U| - 1) * 3 ^ (|V|₁ - 1)` admits **no** `|w|`-periodic
`IsCollatzStep` Collatz trajectory. -/
-- [Manuscript: Section 4, Theorem 4.2(3) (thm:baker-rhin-tower)]
theorem baker_rhin_upper_stern_brocot_tower_no_cycle
    (U V : List Bool)
    (hsb : IsUpperSternBrocotPair U V)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hU_two : 2 ^ U.length ≤ 2 * 3 ^ shortcutOnes U)
    (hV_sup : 2 ^ V.length ≤ 3 ^ shortcutOnes V)
    (hnd_U : ¬ ((2 ^ U.length - 3 ^ shortcutOnes U) ∣ shortcutWordDrift U))
    (hsuf_U : SuffixBounded6 U) (hsuf_V : SuffixBounded6 V)
    (s : List Bool) (hs_ne : s ≠ [])
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord U V s) < 2 ^ (asyncBlocksWord U V s).length)
    (hS_cap : 2 ^ 189 * (asyncBlocksWord U V s).length ^ 15 * 3 ^ shortcutOnes U ≤
      2 ^ (U.length - 1) * 3 ^ (shortcutOnes V - 1)) :
    ∀ x : ℕ → ℕ,
      (∀ k, x (k + (asyncBlocksWord U V s).length) = x k) →
      (∀ k, IsCollatzStep (wordAt (asyncBlocksWord U V s)
        (k % (asyncBlocksWord U V s).length)) (x k) (x (k + 1))) →
      False := by
  have hU_len_pos : 1 ≤ U.length := by
    have h2 : 1 < 2 ^ U.length := by
      have h3 : 1 ≤ 3 ^ shortcutOnes U := Nat.one_le_pow _ _ (by decide)
      omega
    by_contra h0
    have hlen0 : U.length = 0 := by omega
    rw [hlen0] at h2
    simp at h2
  have hV_len_pos : 1 ≤ V.length := by
    have hle := shortcutOnes_le_length V
    omega
  intro x hx_per hstep
  have hlt := baker_rhin_async_smooth_det_lt U V (U.length - 1) (shortcutOnes V - 1)
    hU_len_pos hV_len_pos hU_ones hV_ones hU_sub hU_two hV_sup
    (upperSternBrocotPair_stammerDet hsb) hnd_U hsuf_U hsuf_V s hs_ne hratio x hx_per hstep
  exact absurd hlt (not_lt_of_ge hS_cap)

/-- Stern–Brocot Level 4 upper partner `c1054List := mechList 1054 665` (`2^1054 < 3^665 ≤ 2^1055`),
paired with `c485List` (`(1539, 971)`? No: `|U| = 485, |V| = 1054`, `(c485List, c1054List)` is 2 right steps
past `(c485List, c84List)`). -/
def c1054List : List Bool := mechList 1054 665

private theorem c485List_eq_mechList : c485List = mechList 485 306 := by
  rfl

private theorem c1054List_eq_append : c485List ++ (c485List ++ c84List) = c1054List := by
  set_option maxRecDepth 8192 in decide

private theorem c485_c1054_specs :
    c485List.length = 485 ∧ (fastOnesDrift c485List).1 = 306 ∧
    c1054List.length = 1054 ∧ (fastOnesDrift c1054List).1 = 665 ∧
    3 ^ 306 < 2 ^ 485 ∧ 2 ^ 485 ≤ 2 * 3 ^ 306 ∧
    2 ^ 1054 < 3 ^ 665 ∧ 3 ^ 665 ≤ 2 ^ 1055 := by
  set_option maxRecDepth 8192 in
  set_option exponentiation.threshold 2048 in decide

/-- **Corollary (Explicit Level-4 Stern–Brocot Closure `{c485, c1054}^*` up to `S ≤ 2^57`):**
combining `baker_rhin_stern_brocot_tower_no_cycle` with `(c485List, c1054List)` unconditionally
excludes **every** asynchronous word `w = asyncBlocksWord c485List c1054List s` (`s ≠ []`) with
`3 ^ |w|₁ < 2 ^ |w|` and total length `|w| ≤ 2 ^ 57 ≈ 1.44 × 10^17` (across arbitrary block counts
and slopes accumulating near `log₃ 2`, where `x₀` exceeds `2^92`). -/
-- [Manuscript: Section 4, Corollary 4.3 (cor:c485-c1054)]
theorem c485_c1054_sub_two_pow_57_no_cycle
    (s : List Bool) (hs_ne : s ≠ [])
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord c485List c1054List s) <
      2 ^ (asyncBlocksWord c485List c1054List s).length)
    (hS_le : (asyncBlocksWord c485List c1054List s).length ≤ 2 ^ 57) :
    ∀ x : ℕ → ℕ,
      (∀ k, x (k + (asyncBlocksWord c485List c1054List s).length) = x k) →
      (∀ k, IsCollatzStep (wordAt (asyncBlocksWord c485List c1054List s)
        (k % (asyncBlocksWord c485List c1054List s).length)) (x k) (x (k + 1))) →
      False := by
  set_option exponentiation.threshold 2048 in
  have hsp := c485_c1054_specs
  have hs485 := c485_c84_fast_specs
  have h485_ones : shortcutOnes c485List = 306 := by
    rw [← fastOnesDrift_fst c485List]; exact hsp.2.1
  have h1054_ones : shortcutOnes c1054List = 665 := by
    rw [← fastOnesDrift_fst c1054List]; exact hsp.2.2.2.1
  have hnd_485 : ¬ ((2 ^ c485List.length - 3 ^ shortcutOnes c485List) ∣ shortcutWordDrift c485List) := by
    rw [hsp.1, h485_ones, ← fastOnesDrift_snd c485List]
    exact hs485.2.2.2.2.2.2.2.1
  have hsb : IsLowerSternBrocotPair c485List c1054List := by
    rw [← c1054List_eq_append]
    exact .right (.right cf_tower_levels_sternBrocot_witnesses.2.2)
  have hsuf_485 : SuffixBounded6 c485List := by
    rw [c485List_eq_mechList]
    exact mechList_suffixBounded6 (by decide) (by decide)
      (le_trans hsp.2.2.2.2.1.le (by set_option exponentiation.threshold 2048 in decide))
  have hsuf_1054 : SuffixBounded6 c1054List := by
    exact mechList_suffixBounded6 (by decide) (by decide) hsp.2.2.2.2.2.2.2
  have hS_cap : 2 ^ 189 * (asyncBlocksWord c485List c1054List s).length ^ 15 ≤
      2 ^ (c1054List.length - 1) := by
    rw [hsp.2.2.1]
    have hpow15 : (asyncBlocksWord c485List c1054List s).length ^ 15 ≤ (2 ^ 57) ^ 15 :=
      Nat.pow_le_pow_left hS_le 15
    calc 2 ^ 189 * (asyncBlocksWord c485List c1054List s).length ^ 15
        ≤ 2 ^ 189 * (2 ^ 57) ^ 15 := Nat.mul_le_mul_left _ hpow15
      _ = 2 ^ 1044 := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ (1054 - 1) := Nat.pow_le_pow_right (by decide) (by decide)
  exact baker_rhin_stern_brocot_tower_no_cycle c485List c1054List hsb
    (by rw [h485_ones]; decide) (by rw [h1054_ones]; decide)
    (by rw [hsp.1, h485_ones]; exact hsp.2.2.2.2.1)
    (by rw [hsp.1, h485_ones]; exact hsp.2.2.2.2.2.1)
    (by rw [hsp.2.2.1, h1054_ones]; exact hsp.2.2.2.2.2.2.1.le)
    hnd_485 hsuf_485 hsuf_1054 s hs_ne hratio hS_cap

end CollatzAnalytic.DiophantineCycleBounds

#print axioms CollatzAnalytic.DiophantineCycleBounds.periodic_collatz_exists_min_pow_bound
#print axioms CollatzAnalytic.DiophantineCycleBounds.no_nontrivial_cycle_of_slope_le_17_27
#print axioms CollatzAnalytic.DiophantineCycleBounds.baker_rhin_cycle_min_poly_bound
#print axioms CollatzAnalytic.DiophantineCycleBounds.mechList_suffixBounded6
#print axioms CollatzAnalytic.DiophantineCycleBounds.baker_rhin_stern_brocot_tower_no_cycle
#print axioms CollatzAnalytic.DiophantineCycleBounds.baker_rhin_upper_stern_brocot_tower_no_cycle
#print axioms CollatzAnalytic.DiophantineCycleBounds.c485_c1054_sub_two_pow_57_no_cycle
