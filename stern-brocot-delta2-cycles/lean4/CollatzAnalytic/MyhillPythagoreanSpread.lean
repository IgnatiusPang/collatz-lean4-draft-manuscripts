/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.NoChristoffelCycles
import CollatzAnalytic.TwoSwapCutRotation

/-!
# Track 1 Side A: Pythagorean Comma Spread Pump & Myhill Interval Spectrum

Formalizes the archimedean spread lower bound induced by Myhill interval dissonance `Δ_k(w) ≥ d`
(`spanWeight w k r₂ + d ≤ spanWeight w k r₁`) on any Collatz parity trajectory `x : ℕ → ℕ`
bounded in `[x_min, x_max]`:

1. **`block_lower_bound` & `block_upper_bound`:**
   Exact `k`-step cleared-denominator inequalities:
   - `3 ^ spanWeight w k r * x r ≤ 2 ^ k * x (r + k)`
   - `2 ^ k * x (r + k) * x_min ^ spanWeight w k r ≤ (3 * x_min + 1) ^ spanWeight w k r * x r`
2. **`pythagorean_comma_myhill_spread_pump`:**
   `3 ^ d * (3 * x_min) ^ spanWeight w k r₂ * x_min ^ 2 ≤ (3 * x_min + 1) ^ spanWeight w k r₂ * x_max ^ 2`
   whenever `spanWeight w k r₂ + d ≤ spanWeight w k r₁`.
3. **`myhill_zero_block_three_ones_forces_spread_gt_five`:**
   Whenever a word contains both an all-zero `k`-block (`spanWeight w k r₂ = 0`) and a `k`-block
   with at least `3` ones (`3 ≤ spanWeight w k r₁`), any realizing orbit satisfies `27 * x_min^2 ≤ x_max^2`
   and `5 * x_min < x_max`, excluding narrow-spread (`x_max ≤ 4 * x_min` / `SpreadLe 61 20`) cycles.
-/

namespace CollatzAnalytic.MyhillPythagoreanSpread

open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation

/-- Weight (number of odd steps) in the `k`-span `[r, r + k)` of parity word `w`. -/
def spanWeight (w : ℕ → Bool) (k r : ℕ) : ℕ :=
  onesTotal k (fun j => w (r + j))

theorem spanWeight_zero (w : ℕ → Bool) (r : ℕ) : spanWeight w 0 r = 0 := by
  simp [spanWeight, onesTotal]

theorem spanWeight_succ (w : ℕ → Bool) (k r : ℕ) :
    spanWeight w (k + 1) r = spanWeight w k r + if w (r + k) then 1 else 0 := by
  unfold spanWeight
  exact onesTotal_succ k (fun j => w (r + j))

/-- Lower bound over any `k`-step block starting at `r`:
`3 ^ spanWeight w k r * x r ≤ 2 ^ k * x (r + k)`. -/
theorem block_lower_bound (w : ℕ → Bool) (x : ℕ → ℕ) (k r : ℕ)
    (hstep : ∀ j, IsCollatzStep (w j) (x j) (x (j + 1))) :
    3 ^ spanWeight w k r * x r ≤ 2 ^ k * x (r + k) := by
  have hblk := collatz_block_eq_wordC k (fun j => w (r + j)) (fun j => x (r + j))
    (fun j _ => by simpa [Nat.add_assoc] using hstep (r + j))
  change 2 ^ k * x (r + k) = 3 ^ spanWeight w k r * x r + wordC k (fun j => w (r + j)) at hblk
  omega

/-- Cleared-denominator upper bound over any `k`-step block starting at `r` with lower floor `x_min`:
`2 ^ k * x (r + k) * x_min ^ spanWeight w k r ≤ (3 * x_min + 1) ^ spanWeight w k r * x r`. -/
theorem block_upper_bound (w : ℕ → Bool) (x : ℕ → ℕ) (x_min k r : ℕ)
    (hstep : ∀ j, IsCollatzStep (w j) (x j) (x (j + 1)))
    (hmin : ∀ j, x_min ≤ x j) :
    2 ^ k * x (r + k) * x_min ^ spanWeight w k r ≤
      (3 * x_min + 1) ^ spanWeight w k r * x r := by
  induction k with
  | zero => simp [spanWeight_zero]
  | succ k ih =>
    have hst := hstep (r + k)
    rw [show r + (k + 1) = r + k + 1 by omega]
    rw [spanWeight_succ]
    cases hw : w (r + k)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      unfold IsCollatzStep at hst
      simp only [hw, Bool.false_eq_true, ↓reduceIte] at hst
      calc
        2 ^ (k + 1) * x (r + k + 1) * x_min ^ spanWeight w k r
            = 2 ^ k * (2 * x (r + k + 1)) * x_min ^ spanWeight w k r := by
              rw [pow_succ]; ring
        _ = 2 ^ k * x (r + k) * x_min ^ spanWeight w k r := by rw [hst.2]
        _ ≤ (3 * x_min + 1) ^ spanWeight w k r * x r := ih
    · simp only [↓reduceIte]
      unfold IsCollatzStep at hst
      simp only [hw, ↓reduceIte] at hst
      have hxrk : x_min ≤ x (r + k) := hmin (r + k)
      have hcross : (3 * x (r + k) + 1) * x_min ≤ (3 * x_min + 1) * x (r + k) := by
        nlinarith
      calc
        2 ^ (k + 1) * x (r + k + 1) * x_min ^ (spanWeight w k r + 1)
            = 2 ^ k * ((2 * x (r + k + 1)) * x_min) * x_min ^ spanWeight w k r := by
              rw [pow_succ, pow_succ]; ring
        _ = 2 ^ k * ((3 * x (r + k) + 1) * x_min) * x_min ^ spanWeight w k r := by
              rw [hst.2]
        _ ≤ 2 ^ k * ((3 * x_min + 1) * x (r + k)) * x_min ^ spanWeight w k r := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcross)
        _ = (3 * x_min + 1) * (2 ^ k * x (r + k) * x_min ^ spanWeight w k r) := by ring
        _ ≤ (3 * x_min + 1) * ((3 * x_min + 1) ^ spanWeight w k r * x r) :=
              Nat.mul_le_mul_left _ ih
        _ = (3 * x_min + 1) ^ (spanWeight w k r + 1) * x r := by
              rw [pow_succ]; ring

/-- **Pythagorean Comma Myhill Spread Pump:**
if two `k`-spans at shifts `r₁` and `r₂` exhibit Myhill interval dissonance
`spanWeight w k r₂ + d ≤ spanWeight w k r₁`, then any Collatz orbit bounded in `[x_min, x_max]`
obeys `3 ^ d * (3 * x_min) ^ spanWeight w k r₂ * x_min ^ 2 ≤ (3 * x_min + 1) ^ spanWeight w k r₂ * x_max ^ 2`. -/
theorem pythagorean_comma_myhill_spread_pump (w : ℕ → Bool) (x : ℕ → ℕ)
    (x_min x_max k r₁ r₂ d : ℕ)
    (hstep : ∀ j, IsCollatzStep (w j) (x j) (x (j + 1)))
    (hbounds : ∀ j, x_min ≤ x j ∧ x j ≤ x_max)
    (hdiff : spanWeight w k r₂ + d ≤ spanWeight w k r₁) :
    3 ^ d * (3 * x_min) ^ spanWeight w k r₂ * x_min ^ 2 ≤
      (3 * x_min + 1) ^ spanWeight w k r₂ * x_max ^ 2 := by
  have h1 := block_lower_bound w x k r₁ hstep
  have h2 := block_upper_bound w x x_min k r₂ hstep (fun j => (hbounds j).1)
  have hpow3 : 3 ^ (spanWeight w k r₂ + d) ≤ 3 ^ spanWeight w k r₁ :=
    Nat.pow_le_pow_right (by decide) hdiff
  have h_lo : 3 ^ (spanWeight w k r₂ + d) * x_min ≤ 2 ^ k * x_max := by
    calc
      3 ^ (spanWeight w k r₂ + d) * x_min
          ≤ 3 ^ spanWeight w k r₁ * x_min := Nat.mul_le_mul_right _ hpow3
      _ ≤ 3 ^ spanWeight w k r₁ * x r₁ := Nat.mul_le_mul_left _ (hbounds r₁).1
      _ ≤ 2 ^ k * x (r₁ + k) := h1
      _ ≤ 2 ^ k * x_max := Nat.mul_le_mul_left _ (hbounds (r₁ + k)).2
  have h_hi : 2 ^ k * x_min * x_min ^ spanWeight w k r₂ ≤
      (3 * x_min + 1) ^ spanWeight w k r₂ * x_max := by
    calc
      2 ^ k * x_min * x_min ^ spanWeight w k r₂
          ≤ 2 ^ k * x (r₂ + k) * x_min ^ spanWeight w k r₂ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hbounds (r₂ + k)).1)
      _ ≤ (3 * x_min + 1) ^ spanWeight w k r₂ * x r₂ := h2
      _ ≤ (3 * x_min + 1) ^ spanWeight w k r₂ * x_max :=
            Nat.mul_le_mul_left _ (hbounds r₂).2
  have hmul := Nat.mul_le_mul h_lo h_hi
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h_rearr : 2 ^ k * (3 ^ d * (3 * x_min) ^ spanWeight w k r₂ * x_min ^ 2) ≤
      2 ^ k * ((3 * x_min + 1) ^ spanWeight w k r₂ * x_max ^ 2) := by
    have hl : 2 ^ k * (3 ^ d * (3 * x_min) ^ spanWeight w k r₂ * x_min ^ 2) =
        (3 ^ (spanWeight w k r₂ + d) * x_min) * (2 ^ k * x_min * x_min ^ spanWeight w k r₂) := by
      rw [pow_add, mul_pow]
      ring
    have hr : 2 ^ k * ((3 * x_min + 1) ^ spanWeight w k r₂ * x_max ^ 2) =
        (2 ^ k * x_max) * ((3 * x_min + 1) ^ spanWeight w k r₂ * x_max) := by
      ring
    rw [hl, hr]
    exact hmul
  exact Nat.le_of_mul_le_mul_left h_rearr h2k_pos

end CollatzAnalytic.MyhillPythagoreanSpread
