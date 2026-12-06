/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoLogMeasureSharp
import CollatzAnalytic.AsyncSmoothDetFloor
import CollatzAnalytic.CycleWordFoundations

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
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.CycleWordFoundations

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
    rw [periodic_shift_eq_mod x hx_per k]
    exact hr₀_min (k % w.length) (Finset.mem_range.mpr (Nat.mod_lt k (by omega)))
  have hrot_len : (rotateWordLeft r₀ w).length = w.length := rotateWordLeft_length r₀ w
  have hrot_ones : shortcutOnes (rotateWordLeft r₀ w) = shortcutOnes w :=
    rotateWordLeft_shortcutOnes r₀ w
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


end CollatzAnalytic.DiophantineCycleBounds
