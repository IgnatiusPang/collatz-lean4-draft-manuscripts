import CollatzAnalytic.TwoSwapCutRotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Phase 55 Track A: Cyclic-Shift Horner Resultants, Syzygy Barrier (`B-10`) & Circulant Obstruction

Investigates simultaneous cyclic-shift linear and determinant relations for Collatz cycle
numerators `wordC S (rotateWord r w)` over `ℤ`:

1. **Universal Cyclic-Shift Horner Syzygy (`wordC_cyclic_shift_horner_syzygy`,
   `dvd_wordC_rotate_iff`):**
   Every `S`-periodic parity word `w` satisfies the exact Horner prefix identity:
   `2^r * C_r - 3^{A_r} * C_0 = (2^S - 3^A) * wordC r w`.
2. **Barrier `B-10` — Rank-Deficiency & Ghost-Cycle Blindness (`hornerShiftMatrix_det_eq_zero`,
   `hornerShift2_det_dvd_ghost_barrier`):**
   The `3 × 3` Horner shift-elimination matrix vanishes identically (`det = 0`), while the
   eliminating `2 × 2` `(2^r * C_r, 3^{A_r})` determinant is divisible by `2^S - 3^A` for ALL
   `S`-periodic words—including the `ℤ[1/6]` ghost word `[1, 1, 0, 0]` (`5/7`), where `7 ∤ C_0`.
3. **Positive Multi-Shift Circulant Determinant Obstruction (`two_mul_circShift2_det`,
   `integer_cycle_circShift2_sq_dvd_and_pos`):**
   Switching to the un-eliminated adjacent-shift circulant submatrix `circShift2 S w a b` on
   any non-constant word (`w a = false`, `w b = true`) gives
   `2 * det = C_a * (2 * C_b + (2^S - 3^A))`, forcing `(2^S - 3^A)^2 ∣ det` and `det > 0` on
   all nontrivial integer cycles while breaking on both `5/7` (`ℤ[1/6]` foil) and `3n - 1` at `5`.
-/

namespace CollatzAnalytic.CyclicShiftHornerResultant

open scoped BigOperators
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation

/-- Cyclic left rotation of a parity word `w : ℕ → Bool` by `r` steps. -/
def rotateWord (r : ℕ) (w : ℕ → Bool) : ℕ → Bool :=
  fun k => w (k + r)

@[simp]
lemma rotateWord_zero (w : ℕ → Bool) : rotateWord 0 w = w := rfl

lemma rotateWord_add (a b : ℕ) (w : ℕ → Bool) :
    rotateWord (a + b) w = rotateWord b (rotateWord a w) := by
  funext k
  simp only [rotateWord]
  congr 1
  omega

private lemma onesAfter_succ_eq (t : ℕ) (w : ℕ → Bool) (k : ℕ) :
    onesAfter (t + 1) w (k + 1) = onesAfter t (rotateWord 1 w) k := by
  unfold onesAfter rotateWord
  have h_img : Finset.Ioo (k + 1) (t + 1) = (Finset.Ioo k t).image Nat.succ := by
    ext i
    simp only [Finset.mem_Ioo, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [h_img, Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]

private lemma onesAfter_zero_eq (t : ℕ) (w : ℕ → Bool) :
    onesAfter (t + 1) w 0 = onesTotal t (rotateWord 1 w) := by
  unfold onesAfter onesTotal rotateWord
  have h_img : Finset.Ioo 0 (t + 1) = (Finset.range t).image Nat.succ := by
    ext i
    simp only [Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hi
      exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [h_img, Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]

lemma wordC_succ_left (t : ℕ) (w : ℕ → Bool) :
    wordC (t + 1) w =
      2 * wordC t (rotateWord 1 w) + (if w 0 then 3 ^ onesTotal t (rotateWord 1 w) else 0) := by
  unfold wordC
  rw [Finset.sum_range_succ']
  have h_tail :
      (∑ k ∈ Finset.range t,
        if w (k + 1) then 3 ^ onesAfter (t + 1) w (k + 1) * 2 ^ (k + 1) else 0) =
        2 * ∑ k ∈ Finset.range t,
          if rotateWord 1 w k then 3 ^ onesAfter t (rotateWord 1 w) k * 2 ^ k else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (if w (k + 1) then 3 ^ onesAfter (t + 1) w (k + 1) * 2 ^ (k + 1) else 0) =
      2 * (if w (k + 1) then 3 ^ onesAfter t (rotateWord 1 w) k * 2 ^ k else 0)
    split_ifs
    · rw [onesAfter_succ_eq, pow_succ]; ring
    · ring
  rw [h_tail, onesAfter_zero_eq]
  cases h0 : w 0 <;> simp

lemma onesTotal_rotate_one {S : ℕ} (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k) :
    onesTotal S (rotateWord 1 w) = onesTotal S w := by
  have h1 := onesTotal_succ S w
  have h2 : onesTotal (S + 1) w = onesTotal S (rotateWord 1 w) + (if w 0 then 1 else 0) := by
    unfold onesTotal rotateWord
    have h_img : Finset.range (S + 1) = insert 0 ((Finset.range S).image Nat.succ) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hi
        cases i with
        | zero => left; rfl
        | succ j => right; exact ⟨j, by omega, rfl⟩
      · rintro (rfl | ⟨j, hj, rfl⟩) <;> omega
    have h_not0 : (0 : ℕ) ∉ ((Finset.range S).image Nat.succ).filter (fun i => w i = true) := by
      simp only [Finset.mem_filter, Finset.mem_image, not_and]
      rintro ⟨j, _, hj⟩
      omega
    have h_fimg : ((Finset.range S).image Nat.succ).filter (fun i => w i = true) =
        ((Finset.range S).filter (fun k => w (k + 1) = true)).image Nat.succ := by
      rw [Finset.filter_image]
    rw [h_img, Finset.filter_insert]
    cases h0 : w 0
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at *
      rw [h_fimg, Finset.card_image_of_injective _ Nat.succ_injective]
    · simp only [↓reduceIte] at *
      rw [Finset.card_insert_of_notMem h_not0, h_fimg,
        Finset.card_image_of_injective _ Nat.succ_injective]
  have hS0 : w S = w 0 := by simpa using h_per 0
  rw [hS0] at h1
  omega

lemma onesTotal_rotate (r S : ℕ) (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k) :
    onesTotal S (rotateWord r w) = onesTotal S w := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hr : ∀ k, rotateWord r w (k + S) = rotateWord r w k := by
      intro k
      simp only [rotateWord]
      rw [show k + S + r = (k + r) + S by omega, h_per]
    rw [rotateWord_add r 1 w, onesTotal_rotate_one (rotateWord r w) hr, ih]

/-- **Single-Step Cyclic Shift Law for `wordC` over `ℤ`:**
    for any `S`-periodic `w`, `2 * C(rotateWord 1 w) = (if w 0 then 3 else 1) * C(w) + (if w 0 then 2^S - 3^A else 0)`. -/
theorem wordC_rotate_one {S : ℕ} (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k) :
    2 * (wordC S (rotateWord 1 w) : ℤ) =
      (if w 0 then 3 else 1) * (wordC S w : ℤ) +
        (if w 0 then (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w else 0) := by
  have hL := congrArg (Nat.cast : ℕ → ℤ) (wordC_succ S w)
  have hR := congrArg (Nat.cast : ℕ → ℤ) (wordC_succ_left S w)
  have hS0 : w S = w 0 := by simpa using h_per 0
  have hA := onesTotal_rotate_one w h_per
  cases h0 : w 0
  · simp only [h0, hS0, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_mul, Nat.cast_ofNat] at hL hR ⊢
    linarith
  · simp only [h0, hS0, ↓reduceIte, hA, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hL hR ⊢
    linarith

lemma wordC_rotate_step {S : ℕ} (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k) (j : ℕ) :
    2 * (wordC S (rotateWord (j + 1) w) : ℤ) =
      (if w j then 3 else 1) * (wordC S (rotateWord j w) : ℤ) +
        (if w j then (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w else 0) := by
  have h_rot : rotateWord (j + 1) w = rotateWord 1 (rotateWord j w) := rotateWord_add j 1 w
  have h_per_j : ∀ k, rotateWord j w (k + S) = rotateWord j w k := by
    intro k
    simp only [rotateWord]
    rw [show k + S + j = (k + j) + S by omega, h_per]
  have h1 := wordC_rotate_one (rotateWord j w) h_per_j
  rw [← h_rot, onesTotal_rotate j S w h_per] at h1
  simpa [rotateWord] using h1

/-- **Universal Cyclic-Shift Horner Syzygy:**
    for every `S`-periodic parity word `w` and every shift `r : ℕ`,
    `2^r * wordC S (rotateWord r w) - 3^(onesTotal r w) * wordC S w = (2^S - 3^(onesTotal S w)) * wordC r w`. -/
theorem wordC_cyclic_shift_horner_syzygy {S : ℕ} (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k)
    (r : ℕ) :
    (2 : ℤ) ^ r * (wordC S (rotateWord r w) : ℤ) -
        (3 : ℤ) ^ onesTotal r w * (wordC S w : ℤ) =
      ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (wordC r w : ℤ) := by
  induction r with
  | zero =>
    simp only [rotateWord_zero, onesTotal, wordC, Finset.range_zero, Finset.filter_empty,
      Finset.card_empty, Finset.sum_empty, pow_zero, one_mul, Nat.cast_zero, mul_zero]
    exact sub_self _
  | succ r ih =>
    have hstep := wordC_rotate_step w h_per r
    have h_ones := onesTotal_succ r w
    have h_wc := wordC_succ r w
    rw [h_ones, h_wc]
    cases hr : w r
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, add_zero, one_mul] at hstep ⊢
      calc
        (2 : ℤ) ^ (r + 1) * (wordC S (rotateWord (r + 1) w) : ℤ) -
            (3 : ℤ) ^ onesTotal r w * (wordC S w : ℤ)
            = (2 : ℤ) ^ r * (2 * (wordC S (rotateWord (r + 1) w) : ℤ)) -
                (3 : ℤ) ^ onesTotal r w * (wordC S w : ℤ) := by rw [pow_succ]; ring
        _ = (2 : ℤ) ^ r * (wordC S (rotateWord r w) : ℤ) -
              (3 : ℤ) ^ onesTotal r w * (wordC S w : ℤ) := by rw [hstep]
        _ = ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (wordC r w : ℤ) := ih
    · simp only [hr, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hstep ⊢
      calc
        (2 : ℤ) ^ (r + 1) * (wordC S (rotateWord (r + 1) w) : ℤ) -
            (3 : ℤ) ^ (onesTotal r w + 1) * (wordC S w : ℤ)
            = (2 : ℤ) ^ r * (2 * (wordC S (rotateWord (r + 1) w) : ℤ)) -
                3 * ((3 : ℤ) ^ onesTotal r w * (wordC S w : ℤ)) := by
                  rw [pow_succ, pow_succ']; ring
        _ = (2 : ℤ) ^ r * (3 * (wordC S (rotateWord r w) : ℤ) +
                ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w)) -
              3 * ((3 : ℤ) ^ onesTotal r w * (wordC S w : ℤ)) := by rw [hstep]
        _ = 3 * ((2 : ℤ) ^ r * (wordC S (rotateWord r w) : ℤ) -
                (3 : ℤ) ^ onesTotal r w * (wordC S w : ℤ)) +
              ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (2 : ℤ) ^ r := by ring
        _ = ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (3 * (wordC r w : ℤ) + (2 : ℤ) ^ r) := by
              rw [ih]; ring

private lemma two_pow_mod_three_55a (n : ℕ) :
    ((2 : ℤ) ^ n) % 3 = 1 ∨ ((2 : ℤ) ^ n) % 3 = 2 := by
  induction n with
  | zero => left; decide
  | succ j ih => rcases ih with h | h <;> rw [pow_succ'] <;> omega

/-- Shift-invariance of integer cycle divisibility (`2^S - 3^A ∣ wordC S w`):
    note `(2^S - 3^A) ∣ wordC S (rotateWord r w) ↔ (2^S - 3^A) ∣ wordC S w` whenever `1 ≤ S`. -/
theorem dvd_wordC_rotate_iff {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k)
    (r : ℕ) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S (rotateWord r w) : ℤ) ↔
      ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ) := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  have h2S_even : ((2 : ℤ) ^ S) % 2 = 0 := by
    have hsp : S = (S - 1) + 1 := by omega
    rw [hsp, pow_succ']; omega
  have h3_odd : ∀ k : ℕ, ((3 : ℤ) ^ k) % 2 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ']; omega
  have hD_odd : D % 2 = 1 := by
    dsimp [D]
    have h3 := h3_odd (onesTotal S w)
    omega
  have hD_pos_two : IsCoprime D ((2 : ℤ) ^ r) := by
    have hcop2 : IsCoprime D 2 := by
      refine ⟨1, -(D / 2), ?_⟩
      omega
    exact hcop2.pow_right
  have hD_three : IsCoprime D ((3 : ℤ) ^ onesTotal r w) := by
    rcases Nat.eq_zero_or_pos (onesTotal S w) with hA0 | hApos
    · have hw_zero_lt : ∀ k < S, w k = false := by
        intro k hk
        by_contra hwt
        have htrue : w k = true := by cases hwk : w k <;> simp_all
        have hmem : k ∈ (Finset.range S).filter (fun i => w i = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, htrue⟩
        have hpos_card : 0 < ((Finset.range S).filter (fun i => w i = true)).card :=
          Finset.card_pos.mpr ⟨k, hmem⟩
        have : onesTotal S w = 0 := hA0
        unfold onesTotal at this
        omega
      have hw_all_false : ∀ k : ℕ, w k = false := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          rcases Nat.lt_or_ge k S with hkS | hkge
          · exact hw_zero_lt k hkS
          · have hksub : k - S < k := by omega
            have heq := h_per (k - S)
            rw [show k - S + S = k by omega] at heq
            rw [heq]
            exact ih (k - S) hksub
      have hr0 : onesTotal r w = 0 := by
        unfold onesTotal
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        simp [hw_all_false i]
      rw [hr0, pow_zero]
      exact isCoprime_one_right
    · have hD_not3 : D % 3 ≠ 0 := by
        dsimp [D]
        have hpow2 := two_pow_mod_three_55a S
        have hpow3 : ∀ k, 1 ≤ k → ((3 : ℤ) ^ k) % 3 = 0 := by
          intro k hk
          have hsp : k = (k - 1) + 1 := by omega
          rw [hsp, pow_succ']
          omega
        have h3 := hpow3 (onesTotal S w) hApos
        rcases hpow2 with h | h <;> omega
      have hcop3 : IsCoprime D 3 := by
        rcases (show D % 3 = 1 ∨ D % 3 = 2 by omega) with h1 | h2
        · refine ⟨1, -(D / 3), ?_⟩; omega
        · refine ⟨2, -(2 * D - 1) / 3, ?_⟩; omega
      exact hcop3.pow_right
  have hsyz := wordC_cyclic_shift_horner_syzygy w h_per r
  constructor
  · intro h_rot
    have hdvd_lhs : D ∣ (3 : ℤ) ^ onesTotal r w * (wordC S w : ℤ) := by
      have heq : (3 : ℤ) ^ onesTotal r w * (wordC S w : ℤ) =
          (2 : ℤ) ^ r * (wordC S (rotateWord r w) : ℤ) - D * (wordC r w : ℤ) := by linarith
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right h_rot _) (dvd_mul_right D _)
    exact hD_three.dvd_of_dvd_mul_left hdvd_lhs
  · intro h_base
    have hdvd_lhs : D ∣ (2 : ℤ) ^ r * (wordC S (rotateWord r w) : ℤ) := by
      have heq : (2 : ℤ) ^ r * (wordC S (rotateWord r w) : ℤ) =
          (3 : ℤ) ^ onesTotal r w * (wordC S w : ℤ) + D * (wordC r w : ℤ) := by linarith
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right h_base _) (dvd_mul_right D _)
    exact hD_pos_two.dvd_of_dvd_mul_left hdvd_lhs

/-! ### 2. Barrier `B-10`: `3 × 3` Horner Shift-Elimination Rank Deficiency & `ℤ[1/6]` Ghost Blindness -/

/-- The `3 × 3` Horner shift-elimination matrix with rows
    `[2^(r i) * wordC S (rotateWord (r i) w), 3^(onesTotal (r i) w), wordC (r i) w]`. -/
def hornerShiftMatrix (S : ℕ) (w : ℕ → Bool) (r : Fin 3 → ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    match j with
    | 0 => (2 : ℤ) ^ (r i) * (wordC S (rotateWord (r i) w) : ℤ)
    | 1 => (3 : ℤ) ^ onesTotal (r i) w
    | 2 => (wordC (r i) w : ℤ)

/-- **Barrier `B-10` (Rank-Deficiency Syzygy Theorem):**
    for every `S`-periodic parity word `w` and every triple of cyclic shifts `r : Fin 3 → ℕ`,
    `(hornerShiftMatrix S w r).det = 0` identically. -/
theorem hornerShiftMatrix_det_eq_zero {S : ℕ} (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k)
    (r : Fin 3 → ℕ) :
    (hornerShiftMatrix S w r).det = 0 := by
  have hs0 := wordC_cyclic_shift_horner_syzygy w h_per (r 0)
  have hs1 := wordC_cyclic_shift_horner_syzygy w h_per (r 1)
  have hs2 := wordC_cyclic_shift_horner_syzygy w h_per (r 2)
  rw [Matrix.det_fin_three]
  simp only [hornerShiftMatrix, Matrix.of_apply]
  have e0 : (2 : ℤ) ^ r 0 * (wordC S (rotateWord (r 0) w) : ℤ) =
      (3 : ℤ) ^ onesTotal (r 0) w * (wordC S w : ℤ) +
        ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (wordC (r 0) w : ℤ) := by linarith
  have e1 : (2 : ℤ) ^ r 1 * (wordC S (rotateWord (r 1) w) : ℤ) =
      (3 : ℤ) ^ onesTotal (r 1) w * (wordC S w : ℤ) +
        ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (wordC (r 1) w : ℤ) := by linarith
  have e2 : (2 : ℤ) ^ r 2 * (wordC S (rotateWord (r 2) w) : ℤ) =
      (3 : ℤ) ^ onesTotal (r 2) w * (wordC S w : ℤ) +
        ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (wordC (r 2) w : ℤ) := by linarith
  rw [e0, e1, e2]
  ring

/-- Canonical `4`-periodic `ℤ[1/6]` ghost word `[1, 1, 0, 0]` producing rational cycle `5/7`. -/
def ghostWord57 : ℕ → Bool
  | k => (k % 4 == 0) || (k % 4 == 1)

lemma ghostWord57_periodic (k : ℕ) : ghostWord57 (k + 4) = ghostWord57 k := by
  simp [ghostWord57]

/-- **Barrier `B-10` (Ghost-Cycle Blindness Theorem):**
    the `2 × 2` shift-power elimination determinant `det !![2^r₁ C_{r₁}, 3^{A_{r₁}}; 2^r₂ C_{r₂}, 3^{A_{r₂}}]`
    is divisible by `(2^S - 3^A)` for ALL `S`-periodic words `w`—even for non-integer rational ghost
    words like `ghostWord57` (`S = 4, A = 2, D = 7`, `C₀ = 5`, where `7 ∤ 5`). -/
theorem hornerShift2_det_dvd_ghost_barrier :
    (∀ (S : ℕ) (w : ℕ → Bool), (∀ k, w (k + S) = w k) → ∀ r₁ r₂ : ℕ,
      ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣
        (Matrix.of ![![(2 : ℤ) ^ r₁ * (wordC S (rotateWord r₁ w) : ℤ), (3 : ℤ) ^ onesTotal r₁ w],
                     ![(2 : ℤ) ^ r₂ * (wordC S (rotateWord r₂ w) : ℤ), (3 : ℤ) ^ onesTotal r₂ w]]).det) ∧
    (onesTotal 4 ghostWord57 = 2 ∧ wordC 4 ghostWord57 = 5 ∧
      ¬ ((2 : ℤ) ^ 4 - (3 : ℤ) ^ onesTotal 4 ghostWord57) ∣ (wordC 4 ghostWord57 : ℤ)) := by
  constructor
  · intro S w h_per r₁ r₂
    have hs1 := wordC_cyclic_shift_horner_syzygy w h_per r₁
    have hs2 := wordC_cyclic_shift_horner_syzygy w h_per r₂
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have e1 : (2 : ℤ) ^ r₁ * (wordC S (rotateWord r₁ w) : ℤ) =
        (3 : ℤ) ^ onesTotal r₁ w * (wordC S w : ℤ) +
          ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (wordC r₁ w : ℤ) := by linarith
    have e2 : (2 : ℤ) ^ r₂ * (wordC S (rotateWord r₂ w) : ℤ) =
        (3 : ℤ) ^ onesTotal r₂ w * (wordC S w : ℤ) +
          ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (wordC r₂ w : ℤ) := by linarith
    rw [e1, e2]
    refine ⟨(wordC r₁ w : ℤ) * (3 : ℤ) ^ onesTotal r₂ w -
        (wordC r₂ w : ℤ) * (3 : ℤ) ^ onesTotal r₁ w, ?_⟩
    ring
  · refine ⟨by decide, by decide, ?_⟩
    decide

/-! ### 3. Positive Multi-Shift Circulant Determinant Obstruction & 4-Foil Separation -/

/-- Un-eliminated `2 × 2` adjacent-shift circulant submatrix
    `!![C_a, C_{a+1}; C_b, C_{b+1}]`. -/
def circShift2 (S : ℕ) (w : ℕ → Bool) (a b : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![(wordC S (rotateWord a w) : ℤ), (wordC S (rotateWord (a + 1) w) : ℤ)],
              ![(wordC S (rotateWord b w) : ℤ), (wordC S (rotateWord (b + 1) w) : ℤ)]]

/-- **Exact Closed-Form `2 × 2` Circulant Determinant Identity:**
    whenever `w` is `S`-periodic with `w a = false` and `w b = true`,
    `2 * det(circShift2 S w a b) = C_a * (2 * C_b + (2^S - 3^A))`. -/
theorem two_mul_circShift2_det {S : ℕ} (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k)
    {a b : ℕ} (ha : w a = false) (hb : w b = true) :
    2 * (circShift2 S w a b).det =
      (wordC S (rotateWord a w) : ℤ) *
        (2 * (wordC S (rotateWord b w) : ℤ) + ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w)) := by
  have hsa := wordC_rotate_step w h_per a
  have hsb := wordC_rotate_step w h_per b
  simp only [ha, Bool.false_eq_true, ↓reduceIte, add_zero, one_mul] at hsa
  simp only [hb, ↓reduceIte] at hsb
  rw [circShift2, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    2 * ((wordC S (rotateWord a w) : ℤ) * (wordC S (rotateWord (b + 1) w) : ℤ) -
          (wordC S (rotateWord (a + 1) w) : ℤ) * (wordC S (rotateWord b w) : ℤ))
        = (wordC S (rotateWord a w) : ℤ) * (2 * (wordC S (rotateWord (b + 1) w) : ℤ)) -
            (2 * (wordC S (rotateWord (a + 1) w) : ℤ)) * (wordC S (rotateWord b w) : ℤ) := by ring
    _ = (wordC S (rotateWord a w) : ℤ) *
            (3 * (wordC S (rotateWord b w) : ℤ) + ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w)) -
          (wordC S (rotateWord a w) : ℤ) * (wordC S (rotateWord b w) : ℤ) := by rw [hsa, hsb]
    _ = (wordC S (rotateWord a w) : ℤ) *
          (2 * (wordC S (rotateWord b w) : ℤ) + ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w)) := by ring

private lemma isCollatzStep_rotate (_S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) (r k : ℕ) :
    IsCollatzStep (rotateWord r w k) (x (k + r)) (x (k + 1 + r)) := by
  simpa [rotateWord, Nat.add_assoc, Nat.add_comm 1 r] using h_step (k + r)

/-- **Positive Multi-Shift Circulant Determinant Obstruction on Integer Cycles:**
    any `S`-periodic positive trajectory `(x, w)` (`1 ≤ S`, `3^A < 2^S`) with `w a = false` and
    `w b = true` forces `(circShift2 S w a b).det > 0` AND **`(2^S - 3^A)^2 ∣ (circShift2 S w a b).det`**. -/
theorem integer_cycle_circShift2_sq_dvd_and_pos
    {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k) (hx_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal S w < 2 ^ S) {a b : ℕ} (ha : w a = false) (hb : w b = true) :
    0 < (circShift2 S w a b).det ∧
      ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ^ 2 ∣ (circShift2 S w a b).det := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  have hblk_a := collatz_block_eq_wordC S (rotateWord a w) (fun k => x (k + a))
    (fun k _ => isCollatzStep_rotate S w x h_step a k)
  have hblk_b := collatz_block_eq_wordC S (rotateWord b w) (fun k => x (k + b))
    (fun k _ => isCollatzStep_rotate S w x h_step b k)
  simp only [Nat.zero_add] at hblk_a hblk_b
  have hxa : x (S + a) = x a := by rw [Nat.add_comm, hx_per]
  have hxb : x (S + b) = x b := by rw [Nat.add_comm, hx_per]
  rw [hxa, onesTotal_rotate a S w h_per] at hblk_a
  rw [hxb, onesTotal_rotate b S w h_per] at hblk_b
  have hCa : (wordC S (rotateWord a w) : ℤ) = D * (x a : ℤ) := by
    have ha_z : ((2 ^ S * x a : ℕ) : ℤ) = ((3 ^ onesTotal S w * x a + wordC S (rotateWord a w) : ℕ) : ℤ) :=
      congrArg Nat.cast hblk_a
    push_cast at ha_z
    dsimp [D]
    linarith
  have hCb : (wordC S (rotateWord b w) : ℤ) = D * (x b : ℤ) := by
    have hb_z : ((2 ^ S * x b : ℕ) : ℤ) = ((3 ^ onesTotal S w * x b + wordC S (rotateWord b w) : ℕ) : ℤ) :=
      congrArg Nat.cast hblk_b
    push_cast at hb_z
    dsimp [D]
    linarith
  have hdet2 := two_mul_circShift2_det w h_per ha hb
  rw [hCa, hCb] at hdet2
  have hD_pos : 0 < D := by
    have hr : (3 : ℤ) ^ onesTotal S w < (2 : ℤ) ^ S := by exact_mod_cast hratio
    dsimp [D]
    omega
  have hxa_pos : (0 : ℤ) < x a := by exact_mod_cast hx_pos a
  have hxb_pos : (0 : ℤ) < x b := by exact_mod_cast hx_pos b
  have h2D2 : 2 * (circShift2 S w a b).det = D ^ 2 * ((x a : ℤ) * (2 * (x b : ℤ) + 1)) := by
    rw [hdet2]
    ring
  have hpos_det : 0 < (circShift2 S w a b).det := by
    have hD2_pos : 0 < D ^ 2 := sq_pos_of_pos hD_pos
    have hfac_pos : 0 < (x a : ℤ) * (2 * (x b : ℤ) + 1) := by positivity
    nlinarith
  have h2S_even : ((2 : ℤ) ^ S) % 2 = 0 := by
    have hsp : S = (S - 1) + 1 := by omega
    rw [hsp, pow_succ']; omega
  have h3_odd : ((3 : ℤ) ^ onesTotal S w) % 2 = 1 := by
    induction (onesTotal S w) with
    | zero => decide
    | succ k ih => rw [pow_succ']; omega
  have hD_odd : D % 2 = 1 := by dsimp [D]; omega
  have hD2_odd : (D ^ 2) % 2 = 1 := by
    rw [sq, Int.mul_emod, hD_odd]
    decide
  have hcop : IsCoprime (D ^ 2) 2 := by
    refine ⟨1, -(D ^ 2 / 2), ?_⟩
    omega
  have hdvd2 : D ^ 2 ∣ 2 * (circShift2 S w a b).det := ⟨(x a : ℤ) * (2 * (x b : ℤ) + 1), h2D2⟩
  exact ⟨hpos_det, hcop.dvd_of_dvd_mul_left hdvd2⟩

/-- Explicit 4-foil break on `ghostWord57` (`ℤ[1/6]` ghost `5/7`): neither `D` nor `D^2` divides
    `det(circShift2 4 ghostWord57 2 0)`. -/
theorem circShift2_breaks_ghostWord57 :
    ¬ ((2 : ℤ) ^ 4 - (3 : ℤ) ^ onesTotal 4 ghostWord57) ∣ (circShift2 4 ghostWord57 2 0).det ∧
    ¬ (((2 : ℤ) ^ 4 - (3 : ℤ) ^ onesTotal 4 ghostWord57) ^ 2) ∣ (circShift2 4 ghostWord57 2 0).det := by
  constructor <;> decide

/-- Canonical `5`-periodic `3n - 1` cycle word at `n = 5` (`[1, 0, 1, 1, 0]`, `S = 5, A = 3, D = 5`). -/
def minusCycle5Word : ℕ → Bool
  | k => (k % 5 == 0) || (k % 5 == 2) || (k % 5 == 3)

/-- Explicit 4-foil break on `3n - 1` cycle `5`: quadratic divisibility `(2^5 - 3^3)^2 ∣ det`
    fails on the `+1` numerator matrix `circShift2 5 minusCycle5Word 1 0`. -/
theorem circShift2_breaks_minusCycle5 :
    ¬ (((2 : ℤ) ^ 5 - (3 : ℤ) ^ onesTotal 5 minusCycle5Word) ^ 2) ∣
      (circShift2 5 minusCycle5Word 1 0).det := by
  decide

/-- Explicit Non-Vacuity Witness on the trivial `S = 2` Collatz cycle `[1, 2]` (`a = 1, b = 0`). -/
example :
    let w : ℕ → Bool := fun k => k % 2 == 0
    0 < (circShift2 2 w 1 0).det ∧
      ((2 : ℤ) ^ 2 - (3 : ℤ) ^ onesTotal 2 w) ^ 2 ∣ (circShift2 2 w 1 0).det := by
  let w : ℕ → Bool := fun k => k % 2 == 0
  let x : ℕ → ℕ := fun k => if k % 2 = 0 then 1 else 2
  have hper : ∀ k, w (k + 2) = w k := by intro k; simp [w]
  have hxper : ∀ k, x (k + 2) = x k := by intro k; simp [x]
  have hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)) := by
    intro k
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp [IsCollatzStep, w, x, hk, hk1]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [IsCollatzStep, w, x, hk, hk1]
  exact integer_cycle_circShift2_sq_dvd_and_pos (by decide) w hper x
    (fun k => by dsimp [x]; split_ifs <;> omega) hxper hstep (by decide) rfl rfl

end CollatzAnalytic.CyclicShiftHornerResultant
