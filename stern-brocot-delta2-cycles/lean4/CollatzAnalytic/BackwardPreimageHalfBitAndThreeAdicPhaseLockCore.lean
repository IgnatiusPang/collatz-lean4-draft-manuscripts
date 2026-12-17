/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Fib.Basic
import CollatzAnalytic.ShiftedEvenDefectValuationAndSubcriticalShellGapCore

/-!
# Backward-Preimage Half-Bit Rigidity & Three-Adic Phase Lock (`#576`)

Establishes an unconditional (`0`-premise) algebraic classification of both forward `{2, 3}`
trajectory phase locks and the global backward `iterShortcut` preimage tree:

1. **Exact `{2, 3}` Valuation & Opposite-Sign Mod-`3` Phase Locks:**
   Defining `firstOneIdx L w := firstZeroIdx L (fun k => !w k)`, `trailingZeros`, and
   `trailingOnes`:
   - `wordC` obeys `firstOneIdx L w = L ↔ wordC L w = 0` and
     `firstOneIdx L w < L → ∃ q, q % 2 = 1 ∧ wordC L w = 2 ^ firstOneIdx L w * q`.
   - Whenever `1 ≤ onesTotal L w`, `(2 ^ (trailingZeros L w + 1) * wordC L w) % 3 = 2 ^ L % 3`
     and `wordC L w % 3 ≠ 0`, locking `iterShortcut L x₀ % 3 = 2 - trailingZeros L w % 2` (`≠ 0`)
     strictly against `3x - 1`'s `iterMinusShortcut L x₀ % 3 = 1 + trailingZeros L w_- % 2` (`1 ≤ x₀`).
   - Simultaneously, `3 ^ trailingOnes L w ∣ zeroWordC L w`, locking `3 ^ trailingOnes L w` into
     `iterShortcut L x₀ + 1` (and `(iterMinusShortcut L x₀ : ℤ) - 1`), while every Wall-1 linear
     witness `x₀ ∈ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)` (`1 ≤ B`) obeys
     `2 ^ B < iterShortcut (21 * B) x₀` and `iterShortcut (21 * B) x₀ % 3 ≠ 0`.
2. **Exact Backward Preimages & `0 mod 3` Unbranched Ray Theorem:**
   Defining `shortcutPreimages L y := (Finset.range (2 ^ L * y + 1)).filter (fun x₀ => iterShortcut L x₀ = y)`
   recovers every preimage (`x₀ ∈ shortcutPreimages L y ↔ iterShortcut L x₀ = y`), obeys the
   branching law `y % 3 = 2` vs `y % 3 ≠ 2`, and forces `y % 3 = 0 → shortcutPreimages L y = {2 ^ L * y}`.
3. **Sub-Fibonacci Drop (`L ≥ 4`) & Universal Half-Bit Preimage Cap (`card ^ 2 < 2 ^ (L + 2)`):**
   Every `L ≤ 3` saturates `Nat.fib (L + 2)` at `y = 26` (`1, 2, 3, 5`), whereas an exact `mod 9`
   dyadic transfer invariant for `L ≥ 4` proves `(shortcutPreimages L y).card < Nat.fib (L + 2)`
   for all `4 ≤ L` (`(shortcutPreimages 4 80).card = 7 < 8`) and the universal half-bit bound
   `(shortcutPreimages L y).card ^ 2 < 2 ^ (L + 2)` for all `L, y : ℕ`.
-/

namespace CollatzAnalytic.BackwardPreimageHalfBitAndThreeAdicPhaseLockCore

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.CarryActiveDensityBallotBridge
open CollatzAnalytic.PuncturedShellLagariasUnificationCore
open CollatzAnalytic.GarnerTerrasStoppingTimeCore
open CollatzAnalytic.RationalGhostTopologicalDensityCore
open CollatzAnalytic.ShiftedEvenDefectValuationAndSubcriticalShellGapCore

/-! ## 1. `{2, 3}` Valuation & Opposite-Sign Mod-`3` Trajectory Phase Locks -/

/-- First odd-step index in `[0, L)` (`≤ L`, equal to `L` iff `w` has no `true` below `L`),
defined via `firstZeroIdx` on the Boolean complement. -/
def firstOneIdx (L : ℕ) (w : ℕ → Bool) : ℕ :=
  firstZeroIdx L (fun k => !w k)

/-- Count of consecutive trailing `false` entries at the end of `[0, L)`. -/
def trailingZeros : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | L + 1, w => if w L then 0 else 1 + trailingZeros L w

/-- Count of consecutive trailing `true` entries at the end of `[0, L)`. -/
def trailingOnes : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | L + 1, w => if w L then 1 + trailingOnes L w else 0

private lemma wordC_eq_zero_iff_all_false (L : ℕ) (w : ℕ → Bool) :
    wordC L w = 0 ↔ ∀ j : ℕ, j < L → w j = false := by
  induction L with
  | zero => simp [wordC]
  | succ L ih =>
      rw [wordC_succ]
      cases hwl : w L
      · simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hz j hj
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj_lt
          · exact hwl
          · exact (ih.mp hz) j hj_lt
        · intro hall
          exact ih.mpr fun j hj => hall j (by omega)
      · simp only [↓reduceIte]
        have hpos : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
        constructor
        · intro hz; omega
        · intro hall; have hL := hall L (Nat.lt_succ_self L); rw [hwl] at hL; cases hL

private lemma complement_scan_step_of_lt (rem : ℕ) :
    ∀ (k : ℕ) (w : ℕ → Bool),
      firstZeroFrom rem k (fun j => !w j) < rem →
        firstZeroFrom (rem + 1) k (fun j => !w j) = firstZeroFrom rem k (fun j => !w j) := by
  induction rem with
  | zero => intro k w hlt; simp [firstZeroFrom] at hlt
  | succ rem ih =>
      intro k w hlt
      dsimp only [firstZeroFrom] at hlt
      change (if (!w k) then 1 + firstZeroFrom (rem + 1) (k + 1) (fun j => !w j) else 0) =
          (if (!w k) then 1 + firstZeroFrom rem (k + 1) (fun j => !w j) else 0)
      cases hwk : w k
      · simp only [hwk, Bool.not_false, ↓reduceIte] at hlt ⊢
        rw [ih (k + 1) w (by omega)]
      · simp

private lemma complement_scan_eq_last (rem : ℕ) :
    ∀ (k : ℕ) (w : ℕ → Bool),
      (∀ j : ℕ, j < rem → w (k + j) = false) → w (k + rem) = true →
        firstZeroFrom (rem + 1) k (fun j => !w j) = rem := by
  induction rem with
  | zero =>
      intro k w _hall htrue
      simp only [add_zero] at htrue
      simp [firstZeroFrom, htrue]
  | succ rem ih =>
      intro k w hall htrue
      have hk0 : w k = false := by simpa using hall 0 (Nat.succ_pos rem)
      rw [firstZeroFrom]
      simp only [hk0, Bool.not_false, ↓reduceIte]
      have hsub : ∀ j : ℕ, j < rem → w ((k + 1) + j) = false := fun j hj => by
        rw [show (k + 1) + j = k + (j + 1) by omega]
        exact hall (j + 1) (by omega)
      have ht' : w ((k + 1) + rem) = true := by
        rw [show (k + 1) + rem = k + (rem + 1) by omega]
        exact htrue
      rw [ih (k + 1) w hsub ht']
      omega

/-- Exact `2`-adic valuation lock on `wordC`:
- `firstOneIdx L w = L ↔ wordC L w = 0`
- Whenever `firstOneIdx L w < L`, `wordC L w = 2 ^ firstOneIdx L w * q` for some odd `q`. -/
theorem wordC_two_adic_valuation_lock :
    (∀ (L : ℕ) (w : ℕ → Bool), firstOneIdx L w = L ↔ wordC L w = 0) ∧
      (∀ (L : ℕ) (w : ℕ → Bool), firstOneIdx L w < L →
        ∃ q : ℕ, q % 2 = 1 ∧ wordC L w = 2 ^ firstOneIdx L w * q) := by
  have hiff : ∀ (L : ℕ) (w : ℕ → Bool), firstOneIdx L w = L ↔ wordC L w = 0 := by
    intro L w
    unfold firstOneIdx
    rw [firstZeroIdx_eq_L_iff, wordC_eq_zero_iff_all_false]
    constructor
    · intro h j hj; simpa using h j hj
    · intro h j hj; simpa using h j hj
  refine ⟨hiff, ?_⟩
  intro L
  induction L with
  | zero =>
      intro w hlt
      have hle : firstOneIdx 0 w ≤ 0 := firstZeroIdx_le 0 _
      omega
  | succ L ih =>
      intro w hlt
      have hle : firstOneIdx L w ≤ L := firstZeroIdx_le L _
      rcases eq_or_lt_of_le hle with heq | hprev_lt
      · have hw0 : wordC L w = 0 := (hiff L w).mp heq
        have hall : ∀ j : ℕ, j < L → w j = false := (wordC_eq_zero_iff_all_false L w).mp hw0
        have hwl : w L = true := by
          by_contra hnot
          have hwf : w L = false := Bool.eq_false_of_not_eq_true hnot
          have hall_succ : ∀ j : ℕ, j < L + 1 → w j = false := fun j hj => by
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj_lt
            · exact hwf
            · exact hall j hj_lt
          have h1 : firstOneIdx (L + 1) w = L + 1 :=
            (hiff (L + 1) w).mpr ((wordC_eq_zero_iff_all_false (L + 1) w).mpr hall_succ)
          omega
        have hfoi : firstOneIdx (L + 1) w = L := by
          unfold firstOneIdx firstZeroIdx
          exact complement_scan_eq_last L 0 w (fun j hj => by simpa using hall j hj)
            (by simpa using hwl)
        rw [hfoi, wordC_succ, hwl, hw0]
        exact ⟨1, by decide, by simp⟩
      · have hfoi : firstOneIdx (L + 1) w = firstOneIdx L w := by
          unfold firstOneIdx firstZeroIdx
          exact complement_scan_step_of_lt L 0 w hprev_lt
        obtain ⟨q, hq_odd, hq_eq⟩ := ih w hprev_lt
        rw [hfoi, wordC_succ]
        cases hwl : w L
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨q, hq_odd, hq_eq⟩
        · simp only [↓reduceIte]
          have hd : 1 ≤ L - firstOneIdx L w := by omega
          have hpow_split : 2 ^ L = 2 ^ firstOneIdx L w * 2 ^ (L - firstOneIdx L w) := by
            rw [← pow_add, Nat.add_sub_cancel' hprev_lt.le]
          have hev_pow : 2 ^ (L - firstOneIdx L w) % 2 = 0 :=
            Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
          refine ⟨3 * q + 2 ^ (L - firstOneIdx L w), by omega, ?_⟩
          rw [hq_eq, hpow_split]; ring

private lemma mul_two_pow_cancel_mod_three {L a b : ℕ}
    (h : (2 ^ L * a) % 3 = (2 ^ L * b) % 3) : a % 3 = b % 3 := by
  have h2L := pow_two_mod_three_ite L
  rw [Nat.mul_mod (2 ^ L) a, Nat.mul_mod (2 ^ L) b, h2L] at h
  rcases Nat.mod_two_eq_zero_or_one L with hL | hL <;> simp [hL] at h <;> omega

/-- Exact `3`-adic phase identity for `wordC`: whenever `1 ≤ onesTotal L w`,
`(2 ^ (trailingZeros L w + 1) * wordC L w) % 3 = 2 ^ L % 3` and `wordC L w % 3 ≠ 0`. -/
theorem wordC_trailingZeros_mod_three :
    ∀ (L : ℕ) (w : ℕ → Bool), 1 ≤ onesTotal L w →
      (2 ^ (trailingZeros L w + 1) * wordC L w) % 3 = 2 ^ L % 3 ∧ wordC L w % 3 ≠ 0
  | 0, w, h1 => by simp [onesTotal] at h1
  | L + 1, w, h1 => by
      rw [onesTotal_succ] at h1
      rw [trailingZeros, wordC_succ]
      cases hwl : w L
      · simp only [hwl, Bool.false_eq_true, ↓reduceIte, add_zero] at h1 ⊢
        obtain ⟨ih_eq, ih_ne⟩ := wordC_trailingZeros_mod_three L w h1
        refine ⟨?_, ih_ne⟩
        have hpow_step : 2 ^ (1 + trailingZeros L w + 1) * wordC L w =
            2 * (2 ^ (trailingZeros L w + 1) * wordC L w) := by
          rw [show 1 + trailingZeros L w + 1 = (trailingZeros L w + 1) + 1 by ring, pow_succ']
          ring
        rw [hpow_step, Nat.mul_mod 2, ih_eq, ← Nat.mul_mod, pow_succ']
      · simp only [↓reduceIte]
        have h2L := pow_two_mod_three_ite L
        refine ⟨?_, ?_⟩
        · have halg : 2 ^ (0 + 1) * (3 * wordC L w + 2 ^ L) =
              2 ^ (L + 1) + 3 * (2 * wordC L w) := by
            rw [pow_succ']; ring
          rw [halg, Nat.add_mul_mod_self_left]
        · rw [Nat.mul_add_mod]
          rcases Nat.mod_two_eq_zero_or_one L with hL | hL <;> simp [h2L, hL]

/-- Opposite-sign non-zero mod-`3` trajectory phase locking when `1 ≤ onesTotal`:
- For `3x + 1`: `iterShortcut L x₀ % 3 = 2 - trailingZeros L w % 2` (`≠ 0`),
- For `3x - 1` (`1 ≤ x₀`): `iterMinusShortcut L x₀ % 3 = 1 + trailingZeros L w_- % 2` (`≠ 0`). -/
theorem opposite_sign_trajectory_mod_three_phase_lock :
    (∀ (L x₀ : ℕ),
        let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
        1 ≤ onesTotal L w →
          iterShortcut L x₀ % 3 = 2 - trailingZeros L w % 2 ∧ iterShortcut L x₀ % 3 ≠ 0) ∧
      (∀ (L x₀ : ℕ), 1 ≤ x₀ →
        let w : ℕ → Bool := fun k => (iterMinusShortcut k x₀ % 2 == 1)
        1 ≤ onesTotal L w →
          iterMinusShortcut L x₀ % 3 = 1 + trailingZeros L w % 2 ∧ iterMinusShortcut L x₀ % 3 ≠ 0) := by
  constructor
  · intro L x₀ w hm1
    have hphase := (wordC_trailingZeros_mod_three L w hm1).1
    have hblk := iterShortcut_block_eq L x₀
    let P := 2 ^ (trailingZeros L w + 1)
    have h3m_split : 3 ^ onesTotal L w = 3 * 3 ^ (onesTotal L w - 1) := by
      have hsucc : onesTotal L w = (onesTotal L w - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      conv_lhs => rw [hsucc, pow_succ']
    have hmod_lhs : (2 ^ L * (P * iterShortcut L x₀)) % 3 = (2 ^ L * 1) % 3 := by
      have hlhs : 2 ^ L * (P * iterShortcut L x₀) = P * (2 ^ L * iterShortcut L x₀) := by ring
      rw [hlhs, hblk, mul_add, h3m_split, show P * (3 * 3 ^ (onesTotal L w - 1) * x₀) =
          3 * (P * 3 ^ (onesTotal L w - 1) * x₀) by ring, Nat.mul_add_mod, hphase, mul_one]
    have hP_eq : (P * iterShortcut L x₀) % 3 = 1 :=
      (mul_two_pow_cancel_mod_three hmod_lhs).trans (by decide : 1 % 3 = 1)
    have hP_mod : P % 3 = if trailingZeros L w % 2 = 0 then 2 else 1 := by
      dsimp [P]; rw [pow_two_mod_three_ite]
      rcases Nat.mod_two_eq_zero_or_one (trailingZeros L w) with hz | hz <;> simp [hz, Nat.add_mod]
    rw [Nat.mul_mod, hP_mod] at hP_eq
    rcases Nat.mod_two_eq_zero_or_one (trailingZeros L w) with hz | hz <;>
      simp only [hz, one_ne_zero, ↓reduceIte] at hP_eq ⊢ <;> omega
  · intro L x₀ hx1 w hm1
    have hphase := (wordC_trailingZeros_mod_three L w hm1).1
    have hblk : 2 ^ L * iterMinusShortcut L x₀ + wordC L w = 3 ^ onesTotal L w * x₀ :=
      iterMinusShortcut_wordC_eq hx1 L
    let P := 2 ^ (trailingZeros L w + 1)
    have h3m_split : 3 ^ onesTotal L w = 3 * 3 ^ (onesTotal L w - 1) := by
      have hsucc : onesTotal L w = (onesTotal L w - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      conv_lhs => rw [hsucc, pow_succ']
    have hdiv3 : (P * 2 ^ L * iterMinusShortcut L x₀ + P * wordC L w) % 3 = 0 := by
      rw [show P * 2 ^ L * iterMinusShortcut L x₀ + P * wordC L w =
          P * (2 ^ L * iterMinusShortcut L x₀ + wordC L w) by ring, hblk, h3m_split,
        show P * (3 * 3 ^ (onesTotal L w - 1) * x₀) =
          3 * (P * 3 ^ (onesTotal L w - 1) * x₀) by ring, Nat.mul_mod_right]
    have hmod_zero : (2 ^ L * (P * iterMinusShortcut L x₀ + 1)) % 3 = 0 := by
      rw [show 2 ^ L * (P * iterMinusShortcut L x₀ + 1) =
          P * 2 ^ L * iterMinusShortcut L x₀ + 2 ^ L by ring, Nat.add_mod, ← hphase, ← Nat.add_mod, hdiv3]
    have hP_add1 : (P * iterMinusShortcut L x₀ + 1) % 3 = 0 :=
      (mul_two_pow_cancel_mod_three (by simpa [mul_zero] using hmod_zero)).trans (by decide : 0 % 3 = 0)
    have hP_eq : (P * iterMinusShortcut L x₀) % 3 = 2 := by omega
    have hP_mod : P % 3 = if trailingZeros L w % 2 = 0 then 2 else 1 := by
      dsimp [P]; rw [pow_two_mod_three_ite]
      rcases Nat.mod_two_eq_zero_or_one (trailingZeros L w) with hz | hz <;> simp [hz, Nat.add_mod]
    rw [Nat.mul_mod, hP_mod] at hP_eq
    rcases Nat.mod_two_eq_zero_or_one (trailingZeros L w) with hz | hz <;>
      simp only [hz, one_ne_zero, ↓reduceIte] at hP_eq ⊢ <;> omega

private lemma trailingOnes_le_onesTotal :
    ∀ (L : ℕ) (w : ℕ → Bool), trailingOnes L w ≤ onesTotal L w
  | 0, _ => by simp [trailingOnes, onesTotal]
  | L + 1, w => by
      rw [trailingOnes, onesTotal_succ]
      have ih := trailingOnes_le_onesTotal L w
      cases w L
      · simp
      · simp; omega

/-- Exact `3`-adic divisibility of `zeroWordC` and shifted trajectories by `3 ^ trailingOnes L w`. -/
theorem three_pow_trailingOnes_shifted_lock :
    (∀ (L : ℕ) (w : ℕ → Bool), 3 ^ trailingOnes L w ∣ zeroWordC L w) ∧
      (∀ (L x₀ : ℕ),
        3 ^ trailingOnes L (fun k => (iterShortcut k x₀ % 2 == 1)) ∣ (iterShortcut L x₀ + 1)) ∧
      (∀ {x₀ : ℕ} (L : ℕ), 1 ≤ x₀ →
        (3 : ℤ) ^ trailingOnes L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) ∣
          ((iterMinusShortcut L x₀ : ℤ) - 1)) := by
  have hzd : ∀ (L : ℕ) (w : ℕ → Bool), 3 ^ trailingOnes L w ∣ zeroWordC L w := by
    intro L
    induction L with
    | zero => intro w; simp [trailingOnes, zeroWordC]
    | succ L ih =>
        intro w
        rw [trailingOnes, zeroWordC]
        cases hwl : w L
        · simp
        · simp only [↓reduceIte]
          rw [show 1 + trailingOnes L w = trailingOnes L w + 1 by ring, pow_succ']
          exact mul_dvd_mul_left 3 (ih w)
  refine ⟨hzd, ?_, ?_⟩
  · intro L x₀
    let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
    let k₃ := trailingOnes L w
    have hk_le : k₃ ≤ onesTotal L w := trailingOnes_le_onesTotal L w
    have hd_3m : 3 ^ k₃ ∣ 3 ^ onesTotal L w := Nat.pow_dvd_pow 3 hk_le
    have hblk := iterShortcut_add_one_block_eq L x₀
    have hd_rhs : 3 ^ k₃ ∣ 2 ^ L * (iterShortcut L x₀ + 1) := by
      rw [hblk]
      exact dvd_add (dvd_mul_of_dvd_left hd_3m (x₀ + 1)) (hzd L w)
    have hcop : Nat.Coprime (3 ^ k₃) (2 ^ L) :=
      Nat.Coprime.pow k₃ L (by decide : Nat.Coprime 3 2)
    exact hcop.dvd_of_dvd_mul_left hd_rhs
  · intro x₀ L hx1
    let w : ℕ → Bool := fun k => (iterMinusShortcut k x₀ % 2 == 1)
    let k₃ := trailingOnes L w
    have hk_le : k₃ ≤ onesTotal L w := trailingOnes_le_onesTotal L w
    have hd_3m : (3 : ℤ) ^ k₃ ∣ (3 : ℤ) ^ onesTotal L w := pow_dvd_pow 3 hk_le
    have hd_zc : (3 : ℤ) ^ k₃ ∣ (zeroWordC L w : ℤ) := by exact_mod_cast hzd L w
    have hblk := iterMinusShortcut_sub_one_block_eq hx1 L
    change (2 : ℤ) ^ L * ((iterMinusShortcut L x₀ : ℤ) - 1) + (zeroWordC L w : ℤ) =
        (3 : ℤ) ^ onesTotal L w * ((x₀ : ℤ) - 1) at hblk
    have heq : (2 : ℤ) ^ L * ((iterMinusShortcut L x₀ : ℤ) - 1) =
        (3 : ℤ) ^ onesTotal L w * ((x₀ : ℤ) - 1) - (zeroWordC L w : ℤ) := by linarith
    have hd_rhs : (3 : ℤ) ^ k₃ ∣ (2 : ℤ) ^ L * ((iterMinusShortcut L x₀ : ℤ) - 1) := by
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_left hd_3m _) hd_zc
    have hcop : IsCoprime ((3 : ℤ) ^ k₃) ((2 : ℤ) ^ L) := by
      exact_mod_cast Nat.Coprime.pow k₃ L (by decide : Nat.Coprime 3 2)
    exact hcop.dvd_of_dvd_mul_left hd_rhs

/-- Every Wall-1 linear witness `x₀ ∈ ballotWitnessFinset (2^B) (2^(B+1)) (21*B)` (`1 ≤ B`)
exits strict-ballot horizon `21 * B` above `2^B` and avoids `0 mod 3`. -/
theorem wall1_ballotWitness_target_gt_and_not_dvd_three {B x₀ : ℕ} (hB : 1 ≤ B)
    (hx : x₀ ∈ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)) :
    2 ^ B < iterShortcut (21 * B) x₀ ∧ iterShortcut (21 * B) x₀ % 3 ≠ 0 := by
  rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hx
  rcases hx with ⟨⟨hx_lo, _hx_hi⟩, hw⟩
  have hstrict : IsStrictBallotWord (21 * B) (fun k => (iterShortcut k x₀ % 2 == 1)) :=
    (isBallotCongruenceWitness_iff_isStrictBallotWord (21 * B) x₀).mp hw
  have hL1 : 1 ≤ 21 * B := by omega
  have hball : 2 ^ (21 * B) < 3 ^ onesTotal (21 * B) (fun k => (iterShortcut k x₀ % 2 == 1)) :=
    hstrict (21 * B) hL1 le_rfl
  have hm1 : 1 ≤ onesTotal (21 * B) (fun k => (iterShortcut k x₀ % 2 == 1)) := by
    by_contra hm0
    have hmz : onesTotal (21 * B) (fun k => (iterShortcut k x₀ % 2 == 1)) = 0 := by omega
    rw [hmz] at hball
    have h2pos : 2 ≤ 2 ^ (21 * B) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hL1)
    omega
  have hblk := iterShortcut_block_eq (21 * B) x₀
  have hmul : 2 ^ (21 * B) * 2 ^ B < 2 ^ (21 * B) * iterShortcut (21 * B) x₀ := by
    have h2B_pos : 0 < 2 ^ B := pow_pos (by decide) B
    calc
      2 ^ (21 * B) * 2 ^ B < 3 ^ onesTotal (21 * B) (fun k => (iterShortcut k x₀ % 2 == 1)) * 2 ^ B :=
          Nat.mul_lt_mul_of_pos_right hball h2B_pos
      _ ≤ 3 ^ onesTotal (21 * B) (fun k => (iterShortcut k x₀ % 2 == 1)) * x₀ :=
          Nat.mul_le_mul_left _ hx_lo
      _ ≤ 3 ^ onesTotal (21 * B) (fun k => (iterShortcut k x₀ % 2 == 1)) * x₀ +
            wordC (21 * B) (fun k => (iterShortcut k x₀ % 2 == 1)) := Nat.le_add_right _ _
      _ = 2 ^ (21 * B) * iterShortcut (21 * B) x₀ := hblk.symm
  exact ⟨Nat.lt_of_mul_lt_mul_left hmul,
    (opposite_sign_trajectory_mod_three_phase_lock.1 (21 * B) x₀ hm1).2⟩

/-! ## 2. Exact Backward Preimages & `0 mod 3` Unbranched Ray Theorem -/

/-- Exact finite set of all `L`-step backward `iterShortcut` preimages of `y`. -/
def shortcutPreimages (L y : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ L * y + 1)).filter (fun x₀ => iterShortcut L x₀ = y)

private lemma le_two_mul_shortcutStep (n : ℕ) : n ≤ 2 * shortcutStep n := by
  unfold shortcutStep
  split_ifs <;> omega

private lemma le_two_pow_mul_iterShortcut (L x₀ : ℕ) : x₀ ≤ 2 ^ L * iterShortcut L x₀ := by
  induction L with
  | zero => simp [iterShortcut]
  | succ L ih =>
      rw [iterShortcut_succ_right, pow_succ]
      have hst := le_two_mul_shortcutStep (iterShortcut L x₀)
      calc
        x₀ ≤ 2 ^ L * iterShortcut L x₀ := ih
        _ ≤ 2 ^ L * (2 * shortcutStep (iterShortcut L x₀)) := Nat.mul_le_mul_left _ hst
        _ = 2 ^ L * 2 * shortcutStep (iterShortcut L x₀) := by ring

/-- Exact preimage completeness (`∀ L y x₀`): `x₀ ∈ shortcutPreimages L y ↔ iterShortcut L x₀ = y`. -/
theorem mem_shortcutPreimages_iff (L y x₀ : ℕ) :
    x₀ ∈ shortcutPreimages L y ↔ iterShortcut L x₀ = y := by
  rw [shortcutPreimages, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun heq => ⟨?_, heq⟩⟩
  have hle := le_two_pow_mul_iterShortcut L x₀
  rw [heq] at hle
  omega

private lemma shortcutStep_eq_iff (z y : ℕ) :
    shortcutStep z = y ↔ z = 2 * y ∨ (y % 3 = 2 ∧ z = (2 * y - 1) / 3) := by
  constructor
  · intro hst; unfold shortcutStep at hst
    by_cases hev : z % 2 = 0
    · simp only [hev, ↓reduceIte] at hst; exact Or.inl (by omega)
    · simp only [hev, ↓reduceIte] at hst; exact Or.inr ⟨by omega, by omega⟩
  · rintro (rfl | ⟨hy3, rfl⟩)
    · unfold shortcutStep; simp [show (2 * y) % 2 = 0 by omega]
    · unfold shortcutStep; simp only [show ((2 * y - 1) / 3) % 2 ≠ 0 by omega, ↓reduceIte]; omega

theorem shortcutPreimages_zero_eq (y : ℕ) : shortcutPreimages 0 y = {y} := by
  ext x₀; rw [mem_shortcutPreimages_iff, Finset.mem_singleton]; simp [iterShortcut]

theorem shortcutPreimages_succ_of_ne_two {L y : ℕ} (hy : y % 3 ≠ 2) :
    shortcutPreimages (L + 1) y = shortcutPreimages L (2 * y) := by
  ext x₀; rw [mem_shortcutPreimages_iff, mem_shortcutPreimages_iff, iterShortcut_succ_right, shortcutStep_eq_iff]; simp [hy]

theorem shortcutPreimages_succ_of_eq_two {L y : ℕ} (hy : y % 3 = 2) :
    shortcutPreimages (L + 1) y =
      shortcutPreimages L (2 * y) ∪ shortcutPreimages L ((2 * y - 1) / 3) := by
  ext x₀; rw [Finset.mem_union, mem_shortcutPreimages_iff, mem_shortcutPreimages_iff,
    mem_shortcutPreimages_iff, iterShortcut_succ_right, shortcutStep_eq_iff]; simp [hy]

theorem shortcutPreimages_succ_disjoint (L : ℕ) {y : ℕ} (hy : y % 3 = 2) :
    Disjoint (shortcutPreimages L (2 * y)) (shortcutPreimages L ((2 * y - 1) / 3)) := by
  rw [Finset.disjoint_left]; intro x₀ h1 h2; rw [mem_shortcutPreimages_iff] at h1 h2; rw [h1] at h2; omega

/-- Exact cardinality recurrence for `shortcutPreimages (L + 1) y`. -/
theorem shortcutPreimages_card_succ (L y : ℕ) :
    (shortcutPreimages (L + 1) y).card =
      if y % 3 = 2 then
        (shortcutPreimages L (2 * y)).card + (shortcutPreimages L ((2 * y - 1) / 3)).card
      else (shortcutPreimages L (2 * y)).card := by
  by_cases hy : y % 3 = 2
  · simp only [hy, ↓reduceIte, shortcutPreimages_succ_of_eq_two hy]
    exact Finset.card_union_of_disjoint (shortcutPreimages_succ_disjoint L hy)
  · simp only [hy, ↓reduceIte, shortcutPreimages_succ_of_ne_two hy]

/-- **`0 mod 3` Unbranched Ray Theorem:** Every multiple of `3` has a unique `L`-step shortcut
preimage `{2 ^ L * y}` (`card = 1`) for all `L : ℕ`. -/
theorem shortcutPreimages_mod_three_zero_eq_singleton :
    ∀ (L y : ℕ), y % 3 = 0 → shortcutPreimages L y = {2 ^ L * y}
  | 0, y, _hy => by
      simpa using shortcutPreimages_zero_eq y
  | L + 1, y, hy => by
      have hne2 : y % 3 ≠ 2 := by omega
      have h2y3 : (2 * y) % 3 = 0 := by omega
      rw [shortcutPreimages_succ_of_ne_two hne2,
        shortcutPreimages_mod_three_zero_eq_singleton L (2 * y) h2y3]
      congr 1
      rw [pow_succ']
      ring

/-! ## 3. `L ≤ 3` Fibonacci Saturation, `L ≥ 4` Sub-Fibonacci Drop, & Universal Half-Bit Cap -/

/-- Exact mod-`9` weight table `[1, 5, 7, 1, 5, 4, 1, 3, 7]` (`L = 2k ≥ 4`). -/
def evenW9 : Fin 9 → ℕ := ![1, 5, 7, 1, 5, 4, 1, 3, 7]

/-- Exact mod-`9` weight table `[1, 7, 10, 1, 7, 6, 1, 4, 10]` (`L = 2k + 1 ≥ 5`). -/
def oddW9 : Fin 9 → ℕ := ![1, 7, 10, 1, 7, 6, 1, 4, 10]

/-- Canonical `y % 9` index into `Fin 9`. -/
def mod9Idx (y : ℕ) : Fin 9 := ⟨y % 9, Nat.mod_lt y (by decide)⟩

/-- Exact mod-`9` weight `[1, 5, 7, 1, 5, 4, 1, 3, 7]` controlling even-length preimage counts (`L = 2k ≥ 4`). -/
def evenMod9Weight (y : ℕ) : ℕ := evenW9 (mod9Idx y)

/-- Exact mod-`9` weight `[1, 7, 10, 1, 7, 6, 1, 4, 10]` controlling odd-length preimage counts (`L = 2k + 1 ≥ 5`). -/
def oddMod9Weight (y : ℕ) : ℕ := oddW9 (mod9Idx y)

/-- One-step `Fin 9` DP upper-bound operator for `shortcutPreimages (L + 1) y` under invariant `≥ 1`. -/
def stepMod9Scaled (f : Fin 9 → ℕ) (r : Fin 9) : ℕ :=
  if r.1 % 3 = 0 then 1
  else if r.1 = 2 then f 4 + max (f 1) (max (f 4) (f 7))
  else if r.1 = 5 then f 1 + 1
  else if r.1 = 8 then f 7 + max (f 2) (max (f 5) (f 8))
  else f (mod9Idx (2 * r.1))

/-- Iterated `Fin 9` DP table for small horizons `L = 0..4`. -/
def dp9 : ℕ → Fin 9 → ℕ
  | 0, _ => 1
  | L + 1, r => stepMod9Scaled (dp9 L) r

private lemma dp9_small_le_fib :
    (∀ r : Fin 9, dp9 0 r ≤ Nat.fib 2) ∧ (∀ r : Fin 9, dp9 1 r ≤ Nat.fib 3) ∧
      (∀ r : Fin 9, dp9 2 r ≤ Nat.fib 4) ∧ (∀ r : Fin 9, dp9 3 r ≤ Nat.fib 5) ∧
      (∀ r : Fin 9, dp9 4 r ≤ evenW9 r) := by decide

private lemma mod9_table_bounds :
    (∀ r : Fin 9, evenW9 r ≤ 7) ∧ (∀ r : Fin 9, oddW9 r ≤ 10) ∧
      (∀ r : Fin 9, stepMod9Scaled evenW9 r ≤ oddW9 r) ∧
      (∀ r : Fin 9, stepMod9Scaled oddW9 r ≤ 2 * evenW9 r) := by decide

private lemma mod9Idx_tri_le (f : Fin 9 → ℕ) {a b c : Fin 9} {z : ℕ}
    (hz : z % 9 = a.1 ∨ z % 9 = b.1 ∨ z % 9 = c.1) :
    f (mod9Idx z) ≤ max (f a) (max (f b) (f c)) := by
  have hi : mod9Idx z = a ∨ mod9Idx z = b ∨ mod9Idx z = c := by
    rcases hz with h | h | h
    · exact Or.inl (Fin.ext (by simpa [mod9Idx] using h))
    · exact Or.inr (Or.inl (Fin.ext (by simpa [mod9Idx] using h)))
    · exact Or.inr (Or.inr (Fin.ext (by simpa [mod9Idx] using h)))
  rcases hi with h | h | h <;> rw [h]
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

private lemma stepMod9Scaled_sound {L c d : ℕ} (hc : c ≤ d) (f : Fin 9 → ℕ)
    (hf : ∀ z : ℕ, c * (shortcutPreimages L z).card ≤ f (mod9Idx z) * d) (y : ℕ) :
    c * (shortcutPreimages (L + 1) y).card ≤ stepMod9Scaled f (mod9Idx y) * d := by
  by_cases hy0 : y % 3 = 0
  · have hds : (shortcutPreimages (L + 1) y).card = 1 := by
      rw [shortcutPreimages_mod_three_zero_eq_singleton (L + 1) y hy0]; simp
    have hstep : stepMod9Scaled f (mod9Idx y) = 1 := by
      unfold stepMod9Scaled mod9Idx
      simp [show y % 9 % 3 = 0 by omega]
    rw [hds, hstep]; simpa using hc
  · by_cases hy2 : y % 9 = 2
    · have hcard := shortcutPreimages_card_succ L y
      simp only [show y % 3 = 2 by omega, ↓reduceIte] at hcard
      have hstep : stepMod9Scaled f (mod9Idx y) = f 4 + max (f 1) (max (f 4) (f 7)) := by
        unfold stepMod9Scaled mod9Idx; simp [hy2]
      have ha := hf (2 * y)
      rw [show mod9Idx (2 * y) = 4 from Fin.ext (by dsimp [mod9Idx]; omega)] at ha
      have hmax := mod9Idx_tri_le f (a := 1) (b := 4) (c := 7) (z := (2 * y - 1) / 3) (by omega)
      have hb_le := (hf ((2 * y - 1) / 3)).trans (Nat.mul_le_mul_right d hmax)
      rw [hcard, hstep, Nat.mul_add, Nat.add_mul]
      exact Nat.add_le_add ha hb_le
    · by_cases hy5 : y % 9 = 5
      · have hcard := shortcutPreimages_card_succ L y
        simp only [show y % 3 = 2 by omega, ↓reduceIte] at hcard
        have hstep : stepMod9Scaled f (mod9Idx y) = f 1 + 1 := by
          unfold stepMod9Scaled mod9Idx; simp [hy5]
        have ha := hf (2 * y)
        rw [show mod9Idx (2 * y) = 1 from Fin.ext (by dsimp [mod9Idx]; omega)] at ha
        have hds : (shortcutPreimages L ((2 * y - 1) / 3)).card = 1 := by
          rw [shortcutPreimages_mod_three_zero_eq_singleton L _ (by omega)]; simp
        rw [hcard, hds, hstep, Nat.mul_add, Nat.add_mul, mul_one, one_mul]
        exact Nat.add_le_add ha hc
      · by_cases hy8 : y % 9 = 8
        · have hcard := shortcutPreimages_card_succ L y
          simp only [show y % 3 = 2 by omega, ↓reduceIte] at hcard
          have hstep : stepMod9Scaled f (mod9Idx y) = f 7 + max (f 2) (max (f 5) (f 8)) := by
            unfold stepMod9Scaled mod9Idx; simp [hy8]
          have ha := hf (2 * y)
          rw [show mod9Idx (2 * y) = 7 from Fin.ext (by dsimp [mod9Idx]; omega)] at ha
          have hmax := mod9Idx_tri_le f (a := 2) (b := 5) (c := 8) (z := (2 * y - 1) / 3) (by omega)
          have hb_le := (hf ((2 * y - 1) / 3)).trans (Nat.mul_le_mul_right d hmax)
          rw [hcard, hstep, Nat.mul_add, Nat.add_mul]
          exact Nat.add_le_add ha hb_le
        · have hcard := shortcutPreimages_card_succ L y
          simp only [show y % 3 ≠ 2 by omega, ↓reduceIte] at hcard
          have hstep : stepMod9Scaled f (mod9Idx y) = f (mod9Idx (2 * (mod9Idx y).1)) := by
            unfold stepMod9Scaled
            have hne0 : (mod9Idx y).1 % 3 ≠ 0 := by dsimp [mod9Idx]; omega
            have hne2' : (mod9Idx y).1 ≠ 2 := by dsimp [mod9Idx]; omega
            have hne5' : (mod9Idx y).1 ≠ 5 := by dsimp [mod9Idx]; omega
            have hne8' : (mod9Idx y).1 ≠ 8 := by dsimp [mod9Idx]; omega
            simp [hne0, hne2', hne5', hne8']
          have hidx_eq : mod9Idx (2 * (mod9Idx y).1) = mod9Idx (2 * y) :=
            Fin.ext (by dsimp [mod9Idx]; omega)
          rw [hcard, hstep, hidx_eq]; exact hf (2 * y)

private lemma shortcutPreimages_le_dp9 (L y : ℕ) :
    (shortcutPreimages L y).card ≤ dp9 L (mod9Idx y) := by
  induction L generalizing y with
  | zero => rw [shortcutPreimages_zero_eq]; simp [dp9]
  | succ L ih =>
      have h := stepMod9Scaled_sound (L := L) (c := 1) (d := 1) le_rfl (dp9 L)
        (fun z => by simpa using ih z) y
      simpa [dp9] using h

/-- Exact `mod 9` dyadic preimage invariants (`∀ k ≥ 2, ∀ y : ℕ`):
`4 * card(2 * k, y) ≤ evenMod9Weight y * 2 ^ k` (giving `≤ 7 * 2 ^ k`) and
`4 * card(2 * k + 1, y) ≤ oddMod9Weight y * 2 ^ k` (giving `2 * card ≤ 5 * 2 ^ k`). -/
theorem shortcutPreimages_mod9_dyadic_invariant :
    ∀ k : ℕ, 2 ≤ k →
      (∀ y : ℕ, 4 * (shortcutPreimages (2 * k) y).card ≤ evenMod9Weight y * 2 ^ k ∧
        4 * (shortcutPreimages (2 * k) y).card ≤ 7 * 2 ^ k) ∧
      (∀ y : ℕ, 4 * (shortcutPreimages (2 * k + 1) y).card ≤ oddMod9Weight y * 2 ^ k ∧
        2 * (shortcutPreimages (2 * k + 1) y).card ≤ 5 * 2 ^ k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      have heven2 : ∀ y : ℕ, 4 * (shortcutPreimages (2 * 2) y).card ≤ evenMod9Weight y * 2 ^ 2 := fun y => by
        have h4 := (shortcutPreimages_le_dp9 4 y).trans (dp9_small_le_fib.2.2.2.2 (mod9Idx y))
        rw [show 2 * 2 = 4 by decide, show (2 : ℕ) ^ 2 = 4 by decide]
        calc
          4 * (shortcutPreimages 4 y).card ≤ 4 * evenW9 (mod9Idx y) := Nat.mul_le_mul_left 4 h4
          _ = evenMod9Weight y * 4 := by rw [Nat.mul_comm]; rfl
      have hodd2 : ∀ y : ℕ, 4 * (shortcutPreimages (2 * 2 + 1) y).card ≤ oddMod9Weight y * 2 ^ 2 := fun y => by
        have hs := stepMod9Scaled_sound (L := 4) (c := 4) (d := 2 ^ 2) (by decide) evenW9
          (fun z => heven2 z) y
        have hstep := hs.trans (Nat.mul_le_mul_right _ (mod9_table_bounds.2.2.1 (mod9Idx y)))
        simpa [oddMod9Weight] using hstep
      refine ⟨fun y => ⟨heven2 y, ?_⟩, fun y => ⟨hodd2 y, ?_⟩⟩
      · exact (heven2 y).trans (Nat.mul_le_mul_right _ (mod9_table_bounds.1 (mod9Idx y)))
      · have h10 := (hodd2 y).trans (Nat.mul_le_mul_right _ (mod9_table_bounds.2.1 (mod9Idx y))); omega
  | succ k hk ih =>
      have hpow4 : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
      have heven_next : ∀ y : ℕ, 4 * (shortcutPreimages (2 * (k + 1)) y).card ≤ evenMod9Weight y * 2 ^ (k + 1) := by
        intro y
        have hs := stepMod9Scaled_sound (L := 2 * k + 1) (c := 4) (d := 2 ^ k) hpow4 oddW9
          (fun z => (ih.2 z).1) y
        have hstep := hs.trans (Nat.mul_le_mul_right _ (mod9_table_bounds.2.2.2 (mod9Idx y)))
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ']
        simpa [evenMod9Weight, mul_assoc, mul_left_comm, mul_comm] using hstep
      have hpow4_succ : 4 ≤ 2 ^ (k + 1) := le_trans hpow4 (by rw [pow_succ']; omega)
      have hodd_next : ∀ y : ℕ, 4 * (shortcutPreimages (2 * (k + 1) + 1) y).card ≤
          oddMod9Weight y * 2 ^ (k + 1) := by
        intro y
        have hs := stepMod9Scaled_sound (L := 2 * (k + 1)) (c := 4) (d := 2 ^ (k + 1)) hpow4_succ evenW9
          (fun z => heven_next z) y
        exact hs.trans (Nat.mul_le_mul_right _ (mod9_table_bounds.2.2.1 (mod9Idx y)))
      refine ⟨fun y => ⟨heven_next y, ?_⟩, fun y => ⟨hodd_next y, ?_⟩⟩
      · exact (heven_next y).trans (Nat.mul_le_mul_right _ (mod9_table_bounds.1 (mod9Idx y)))
      · have h10 := (hodd_next y).trans (Nat.mul_le_mul_right _ (mod9_table_bounds.2.1 (mod9Idx y))); omega

private lemma fib_two_mul_le_add_two (n : ℕ) :
    2 * Nat.fib n ≤ Nat.fib (n + 2) := by
  rw [Nat.fib_add_two]
  have hmono : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (by omega)
  omega

private lemma seven_mul_two_pow_lt_four_fib (k : ℕ) (hk : 2 ≤ k) :
    7 * 2 ^ k < 4 * Nat.fib (2 * k + 2) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hfib := fib_two_mul_le_add_two (2 * k + 2)
      rw [pow_succ', show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by ring]; omega

private lemma ten_mul_two_pow_lt_four_fib (k : ℕ) (hk : 2 ≤ k) :
    10 * 2 ^ k < 4 * Nat.fib (2 * k + 3) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hfib := fib_two_mul_le_add_two (2 * k + 3)
      rw [pow_succ', show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by ring]; omega

/-- **Fibonacci Saturation (`L ≤ 3` at `y = 26`), Sub-Fibonacci Drop (`L ≥ 4`, `(4, 80) -> 7`),
and Universal Half-Bit Preimage Cap (`∀ L y, card^2 < 2^(L + 2)`):** -/
theorem shortcutPreimages_fibonacci_and_half_bit_cap :
    ((∀ L y : ℕ, (shortcutPreimages L y).card ≤ Nat.fib (L + 2)) ∧
      ((shortcutPreimages 0 26).card = Nat.fib 2 ∧
        (shortcutPreimages 1 26).card = Nat.fib 3 ∧
        (shortcutPreimages 2 26).card = Nat.fib 4 ∧
        (shortcutPreimages 3 26).card = Nat.fib 5) ∧
      ((shortcutPreimages 4 80).card = 7 ∧
        ∀ L y : ℕ, 4 ≤ L → (shortcutPreimages L y).card < Nat.fib (L + 2))) ∧
      (∀ L y : ℕ, (shortcutPreimages L y).card ^ 2 < 2 ^ (L + 2)) := by
  have hlt4 : ∀ L y : ℕ, 4 ≤ L → (shortcutPreimages L y).card < Nat.fib (L + 2) := by
    intro L y hL4
    rcases Nat.even_or_odd L with ⟨k, hk_eq⟩ | ⟨k, hk_eq⟩
    · have hk_eq2 : L = 2 * k := by omega
      subst hk_eq2
      have hk2 : 2 ≤ k := by omega
      have hmod := ((shortcutPreimages_mod9_dyadic_invariant k hk2).1 y).2
      have hfib := seven_mul_two_pow_lt_four_fib k hk2
      omega
    · subst hk_eq
      have hk2 : 2 ≤ k := by omega
      have hmod := ((shortcutPreimages_mod9_dyadic_invariant k hk2).2 y).2
      have hfib := ten_mul_two_pow_lt_four_fib k hk2
      rw [show 2 * k + 1 + 2 = 2 * k + 3 by ring]
      omega
  have hle_all : ∀ L y : ℕ, (shortcutPreimages L y).card ≤ Nat.fib (L + 2) := by
    intro L y
    rcases Nat.lt_or_ge L 4 with hlt | hge
    · have hcases : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact (shortcutPreimages_le_dp9 0 y).trans (dp9_small_le_fib.1 (mod9Idx y))
      · exact (shortcutPreimages_le_dp9 1 y).trans (dp9_small_le_fib.2.1 (mod9Idx y))
      · exact (shortcutPreimages_le_dp9 2 y).trans (dp9_small_le_fib.2.2.1 (mod9Idx y))
      · exact (shortcutPreimages_le_dp9 3 y).trans (dp9_small_le_fib.2.2.2.1 (mod9Idx y))
    · exact (hlt4 L y hge).le
  have hhalf : ∀ L y : ℕ, (shortcutPreimages L y).card ^ 2 < 2 ^ (L + 2) := by
    intro L y
    rcases Nat.lt_or_ge L 4 with hlt | hge
    · have hsq := Nat.pow_le_pow_left (hle_all L y) 2
      rcases (by omega : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3) with rfl | rfl | rfl | rfl
      · exact lt_of_le_of_lt hsq (by decide : Nat.fib 2 ^ 2 < 2 ^ 2)
      · exact lt_of_le_of_lt hsq (by decide : Nat.fib 3 ^ 2 < 2 ^ 3)
      · exact lt_of_le_of_lt hsq (by decide : Nat.fib 4 ^ 2 < 2 ^ 4)
      · exact lt_of_le_of_lt hsq (by decide : Nat.fib 5 ^ 2 < 2 ^ 5)
    · rcases Nat.even_or_odd L with ⟨k, hk_eq⟩ | ⟨k, hk_eq⟩
      · have hk_eq2 : L = 2 * k := by omega
        subst hk_eq2; have hk2 : 2 ≤ k := by omega
        have h4c := ((shortcutPreimages_mod9_dyadic_invariant k hk2).1 y).2
        have h16 : 16 * (shortcutPreimages (2 * k) y).card ^ 2 ≤ 49 * 2 ^ (2 * k) := by
          calc 16 * (shortcutPreimages (2 * k) y).card ^ 2
                = (4 * (shortcutPreimages (2 * k) y).card) ^ 2 := by ring
            _ ≤ (7 * 2 ^ k) ^ 2 := Nat.pow_le_pow_left h4c 2
            _ = 49 * 2 ^ (2 * k) := by rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]; ring
        have hpos2k : 0 < 2 ^ (2 * k) := pow_pos (by decide) _
        have h64 : 49 * 2 ^ (2 * k) < 16 * 2 ^ (2 * k + 2) := by
          rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
          have hm := Nat.mul_lt_mul_of_pos_right (by decide : 49 < 64) hpos2k; linarith
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h16 h64)
      · subst hk_eq; have hk2 : 2 ≤ k := by omega
        have h2c := ((shortcutPreimages_mod9_dyadic_invariant k hk2).2 y).2
        have h4 : 4 * (shortcutPreimages (2 * k + 1) y).card ^ 2 ≤ 25 * 2 ^ (2 * k) := by
          calc 4 * (shortcutPreimages (2 * k + 1) y).card ^ 2
                = (2 * (shortcutPreimages (2 * k + 1) y).card) ^ 2 := by ring
            _ ≤ (5 * 2 ^ k) ^ 2 := Nat.pow_le_pow_left h2c 2
            _ = 25 * 2 ^ (2 * k) := by rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]; ring
        have hpos2k : 0 < 2 ^ (2 * k) := pow_pos (by decide) _
        have h32 : 25 * 2 ^ (2 * k) < 4 * 2 ^ (2 * k + 1 + 2) := by
          rw [show 2 * k + 1 + 2 = 2 * k + 3 by ring, pow_add, show (2 : ℕ) ^ 3 = 8 by decide]
          have hm := Nat.mul_lt_mul_of_pos_right (by decide : 25 < 32) hpos2k; linarith
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h4 h32)
  have hsat :
      (shortcutPreimages 0 26).card = Nat.fib 2 ∧
        (shortcutPreimages 1 26).card = Nat.fib 3 ∧
        (shortcutPreimages 2 26).card = Nat.fib 4 ∧
        (shortcutPreimages 3 26).card = Nat.fib 5 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [shortcutPreimages_card_succ, shortcutPreimages_zero_eq, Nat.fib]
  have h80 : (shortcutPreimages 4 80).card = 7 := by
    simp [shortcutPreimages_card_succ, shortcutPreimages_zero_eq]
  exact ⟨⟨hle_all, hsat, h80, hlt4⟩, hhalf⟩

/-- **Principal Declaration `#576` (`BackwardPreimageHalfBitAndThreeAdicPhaseLockCore`):**
Zero-premise unconditional theorem unifying:
1. `wordC` exact `firstOneIdx` `2`-adic valuation lock and mod-`3` non-vanishing (`1 ≤ onesTotal L w`).
2. Opposite-sign trajectory mod-`3` phase lock (`3x + 1` vs `3x - 1`), `3 ^ trailingOnes L w` shifted
   `+1` / `-1` divisibility lock, and Wall-1 witness target separation (`2 ^ B < T^(21*B)(x₀)` and `% 3 ≠ 0`).
3. Exact backward preimage completeness, recursive branching law, and unbranched `0 mod 3` ray (`card = 1`).
4. `L ≤ 3` Fibonacci saturation (`y = 26`), strict `4 ≤ L` sub-Fibonacci drop (`(4, 80) -> 7`),
   exact `mod 9` dyadic bounds, and universal strict half-bit cap `card ^ 2 < 2 ^ (L + 2)`. -/
theorem backward_preimage_half_bit_cap_and_three_adic_phase_lock :
    ((∀ (L : ℕ) (w : ℕ → Bool), firstOneIdx L w = L ↔ wordC L w = 0) ∧
      (∀ (L : ℕ) (w : ℕ → Bool), firstOneIdx L w < L →
        ∃ q : ℕ, q % 2 = 1 ∧ wordC L w = 2 ^ firstOneIdx L w * q) ∧
      (∀ (L : ℕ) (w : ℕ → Bool), 1 ≤ onesTotal L w →
        (2 ^ (trailingZeros L w + 1) * wordC L w) % 3 = 2 ^ L % 3 ∧ wordC L w % 3 ≠ 0)) ∧
    ((∀ (L x₀ : ℕ),
        let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
        1 ≤ onesTotal L w →
          iterShortcut L x₀ % 3 = 2 - trailingZeros L w % 2 ∧ iterShortcut L x₀ % 3 ≠ 0) ∧
      (∀ (L x₀ : ℕ), 1 ≤ x₀ →
        let w : ℕ → Bool := fun k => (iterMinusShortcut k x₀ % 2 == 1)
        1 ≤ onesTotal L w →
          iterMinusShortcut L x₀ % 3 = 1 + trailingZeros L w % 2 ∧ iterMinusShortcut L x₀ % 3 ≠ 0) ∧
      (∀ (L : ℕ) (w : ℕ → Bool), 3 ^ trailingOnes L w ∣ zeroWordC L w) ∧
      (∀ (L x₀ : ℕ), 3 ^ trailingOnes L (fun k => (iterShortcut k x₀ % 2 == 1)) ∣ (iterShortcut L x₀ + 1)) ∧
      (∀ {x₀ : ℕ} (L : ℕ), 1 ≤ x₀ →
        (3 : ℤ) ^ trailingOnes L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) ∣
          ((iterMinusShortcut L x₀ : ℤ) - 1)) ∧
      (∀ {B x₀ : ℕ}, 1 ≤ B → x₀ ∈ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B) →
        2 ^ B < iterShortcut (21 * B) x₀ ∧ iterShortcut (21 * B) x₀ % 3 ≠ 0)) ∧
    ((∀ L y x₀ : ℕ, x₀ ∈ shortcutPreimages L y ↔ iterShortcut L x₀ = y) ∧
      (∀ L y : ℕ, (shortcutPreimages (L + 1) y).card =
        if y % 3 = 2 then
          (shortcutPreimages L (2 * y)).card + (shortcutPreimages L ((2 * y - 1) / 3)).card
        else (shortcutPreimages L (2 * y)).card) ∧
      (∀ L y : ℕ, y % 3 = 0 → shortcutPreimages L y = {2 ^ L * y})) ∧
    (((∀ L y : ℕ, (shortcutPreimages L y).card ≤ Nat.fib (L + 2)) ∧
        ((shortcutPreimages 0 26).card = Nat.fib 2 ∧
          (shortcutPreimages 1 26).card = Nat.fib 3 ∧
          (shortcutPreimages 2 26).card = Nat.fib 4 ∧
          (shortcutPreimages 3 26).card = Nat.fib 5) ∧
        ((shortcutPreimages 4 80).card = 7 ∧
          ∀ L y : ℕ, 4 ≤ L → (shortcutPreimages L y).card < Nat.fib (L + 2))) ∧
      (∀ k : ℕ, 2 ≤ k →
        (∀ y : ℕ, 4 * (shortcutPreimages (2 * k) y).card ≤ evenMod9Weight y * 2 ^ k ∧
          4 * (shortcutPreimages (2 * k) y).card ≤ 7 * 2 ^ k) ∧
        (∀ y : ℕ, 4 * (shortcutPreimages (2 * k + 1) y).card ≤ oddMod9Weight y * 2 ^ k ∧
          2 * (shortcutPreimages (2 * k + 1) y).card ≤ 5 * 2 ^ k)) ∧
      (∀ L y : ℕ, (shortcutPreimages L y).card ^ 2 < 2 ^ (L + 2))) :=
  ⟨⟨wordC_two_adic_valuation_lock.1, wordC_two_adic_valuation_lock.2, wordC_trailingZeros_mod_three⟩,
   ⟨opposite_sign_trajectory_mod_three_phase_lock.1, opposite_sign_trajectory_mod_three_phase_lock.2,
    three_pow_trailingOnes_shifted_lock.1, three_pow_trailingOnes_shifted_lock.2.1,
    three_pow_trailingOnes_shifted_lock.2.2,
    fun hB hx => wall1_ballotWitness_target_gt_and_not_dvd_three hB hx⟩,
   ⟨mem_shortcutPreimages_iff, shortcutPreimages_card_succ,
    shortcutPreimages_mod_three_zero_eq_singleton⟩,
   ⟨shortcutPreimages_fibonacci_and_half_bit_cap.1,
    shortcutPreimages_mod9_dyadic_invariant,
    shortcutPreimages_fibonacci_and_half_bit_cap.2⟩⟩

end CollatzAnalytic.BackwardPreimageHalfBitAndThreeAdicPhaseLockCore

-- APAF Bioinformatics | BackwardPreimageHalfBitAndThreeAdicPhaseLockCore.lean | Approved | 2026-12-18
