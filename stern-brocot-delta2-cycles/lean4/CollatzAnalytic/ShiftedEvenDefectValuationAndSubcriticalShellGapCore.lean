/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.RationalGhostTopologicalDensityCore

/-!
# Shifted `+1` Even-Defect `2`-Adic Valuation Lock & Sub-Critical Shell Gap (`#574`)

Establishes an unconditional (`0`-premise) subtraction-free `+1` / `-1` shifted framework
for `zeroWordC` (`#572`), its exact `2`-adic valuation factorisation, universal high-`u` shell
evacuation, Mersenne top-slot pinning, exponentially tight `3`-adic / `2`-adic trajectory ratio
locking, and sub-critical contiguous initial-shell empty-gap expansion:

1. **Shifted `+1` / `-1` Even-Step Telescoping & Strict-Ballot `zeroWordC` Bounds:**
   For every `L x₀ : ℕ`, `2^L * (T^L(x₀) + 1) = 3^m * (x₀ + 1) + zeroWordC L w`, and for
   `3x - 1` (`1 ≤ x₀`), `(2 : ℤ)^L * (T_-^L(x₀) - 1) + zeroWordC L w_- = 3^m_- * (x₀ - 1)`.
   On strict ballot words (`1 ≤ L`), `zeroWordC L w + m * 3^m ≤ L * 3^m` and
   `3 * zeroWordC L w < m * 3^m`.
2. **Exact `2`-Adic Valuation Lock, Universal High-`u` Evacuation, & Mersenne Pinning:**
   Defining the recursive first-zero index `firstZeroIdx L w ≤ L` gives
   `firstZeroIdx L w = L ↔ zeroWordC L w = 0` and
   `firstZeroIdx L w < L → ∃ q, q % 2 = 1 ∧ zeroWordC L w = 2^(firstZeroIdx L w) * q`.
   Consequently, `B + 2 ≤ firstZeroIdx (21 * B) w` (`B ≥ 1`, arbitrary word `w` and weight `m`)
   unconditionally forces `2^(B + 1) ≤ z` on every `2^(21*B) ∣ 3^m * z + wordC (21*B) w`,
   while `[2^B, 2^(B+1))` obeys `firstZeroIdx (21*B) w ≤ B + 1` with equality iff
   `x₀ + 1 = 2^(B + 1)` (`T^(B+1)(x₀) + 1 = 3^(B + 1)`).
3. **Exponentially Tight `3`-Adic / `2`-Adic Trajectory Ratio Lock:**
   Every witness `x₀ < 2^L` (`1 ≤ L`) obeys `0 < T^L(x₀)/3^m - x₀/2^L ≤ L / (3 * 2^L)`.
4. **Sub-Critical Linear-Horizon Contiguous Initial-Shell Gap Expansion:**
   Every sub-critical linear horizon `LinearHorizonBallotDisjoint (fun b => c₀ * b) 5`
   (`1 ≤ c₀`, `c₀ * (B + r) ≤ 21 * B`, `5 ≤ B`) forces the entire contiguous initial block
   `k < 2 ^ (r + 1)` into `emptyTranslatedShells B`, contrasting sharply with `3x - 1`'s `≥ 3`
   witnesses `{1, 5, 17}` permanently anchored inside `k = 0`.
-/

namespace CollatzAnalytic.ShiftedEvenDefectValuationAndSubcriticalShellGapCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.CarryActiveDensityBallotBridge
open CollatzAnalytic.MirrorShellReciprocityAndTopObstructionCore
open CollatzAnalytic.UnifiedBallotConeCollatzReductionCore
open CollatzAnalytic.GarnerTerrasStoppingTimeCore
open CollatzAnalytic.PuncturedShellLagariasUnificationCore
open CollatzAnalytic.RationalGhostTopologicalDensityCore

/-! ## 1. Shifted `+1` / `-1` Even-Step Telescoping & Strict-Ballot `zeroWordC` Bounds -/

/-- Shifted `+1` even-step telescoping identity (`∀ L x₀ : ℕ`):
`2^L * (iterShortcut L x₀ + 1) = 3^m * (x₀ + 1) + zeroWordC L w`. -/
theorem iterShortcut_add_one_block_eq (L x₀ : ℕ) :
    let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
    2 ^ L * (iterShortcut L x₀ + 1) = 3 ^ onesTotal L w * (x₀ + 1) + zeroWordC L w := by
  intro w
  have hblk := iterShortcut_block_eq L x₀
  have hdef := wordC_add_two_pow_eq_three_pow_add_zeroWordC L w
  calc
    2 ^ L * (iterShortcut L x₀ + 1) = 2 ^ L * iterShortcut L x₀ + 2 ^ L := by ring
    _ = 3 ^ onesTotal L w * x₀ + (wordC L w + 2 ^ L) := by linarith
    _ = 3 ^ onesTotal L w * x₀ + (3 ^ onesTotal L w + zeroWordC L w) := by rw [hdef]
    _ = 3 ^ onesTotal L w * (x₀ + 1) + zeroWordC L w := by ring

/-- Shifted `-1` even-step telescoping identity for `3x - 1` (`1 ≤ x₀`):
`(2 : ℤ)^L * (iterMinusShortcut L x₀ - 1) + zeroWordC L w_- = 3^m_- * (x₀ - 1)`. -/
theorem iterMinusShortcut_sub_one_block_eq {x₀ : ℕ} (hx : 1 ≤ x₀) (L : ℕ) :
    let w : ℕ → Bool := fun k => (iterMinusShortcut k x₀ % 2 == 1)
    (2 : ℤ) ^ L * ((iterMinusShortcut L x₀ : ℤ) - 1) + (zeroWordC L w : ℤ) =
      (3 : ℤ) ^ onesTotal L w * ((x₀ : ℤ) - 1) := by
  intro w
  have hblk : (2 : ℤ) ^ L * (iterMinusShortcut L x₀ : ℤ) + (wordC L w : ℤ) =
      (3 : ℤ) ^ onesTotal L w * (x₀ : ℤ) := by
    exact_mod_cast iterMinusShortcut_wordC_eq hx L
  have hdef : (wordC L w : ℤ) + (2 : ℤ) ^ L = (3 : ℤ) ^ onesTotal L w + (zeroWordC L w : ℤ) := by
    exact_mod_cast wordC_add_two_pow_eq_three_pow_add_zeroWordC L w
  linarith

/-- Subtraction-free `zeroWordC` additive defect bound on strict ballot words (`1 ≤ L`):
`zeroWordC L w + onesTotal L w * 3 ^ onesTotal L w ≤ L * 3 ^ onesTotal L w`. -/
theorem strictBallotWord_zeroWordC_add_ones_mul_le :
    ∀ {L : ℕ} {w : ℕ → Bool}, 1 ≤ L → IsStrictBallotWord L w →
      zeroWordC L w + onesTotal L w * 3 ^ onesTotal L w ≤ L * 3 ^ onesTotal L w
  | 0, _, hL, _ => absurd hL (by omega)
  | 1, w, _, hw => by
      have h2_lt := hw 1 le_rfl le_rfl
      have hw0 : w 0 = true := by
        rw [onesTotal_succ] at h2_lt
        cases h0 : w 0
        · simp [onesTotal, h0] at h2_lt
        · rfl
      rw [onesTotal_succ]
      simp [onesTotal, zeroWordC, hw0]
  | L + 2, w, _, hw => by
      have hL1 : 1 ≤ L + 1 := by omega
      have hw_prev : IsStrictBallotWord (L + 1) w := fun t ht1 htt => hw t ht1 (by omega)
      have ih := strictBallotWord_zeroWordC_add_ones_mul_le hL1 hw_prev
      rw [onesTotal_succ, zeroWordC]
      cases hwl : w (L + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have htop := hw (L + 2) (by omega) le_rfl
        rw [onesTotal_succ, hwl] at htop
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at htop
        have h2_le_3 : 2 ^ (L + 1) ≤ 3 ^ onesTotal (L + 1) w := by
          rw [pow_succ'] at htop
          have hpos : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by decide)
          omega
        calc
          zeroWordC (L + 1) w + 2 ^ (L + 1) + onesTotal (L + 1) w * 3 ^ onesTotal (L + 1) w
              ≤ (L + 1) * 3 ^ onesTotal (L + 1) w + 3 ^ onesTotal (L + 1) w := by linarith
          _ = (L + 2) * 3 ^ onesTotal (L + 1) w := by ring
      · simp only [↓reduceIte]
        have ih3 : 3 * zeroWordC (L + 1) w + onesTotal (L + 1) w * 3 ^ (onesTotal (L + 1) w + 1) ≤
            (L + 1) * 3 ^ (onesTotal (L + 1) w + 1) := by
          have hpow : 3 ^ (onesTotal (L + 1) w + 1) = 3 * 3 ^ onesTotal (L + 1) w := by rw [pow_succ']
          rw [hpow]
          linarith
        calc
          3 * zeroWordC (L + 1) w + (onesTotal (L + 1) w + 1) * 3 ^ (onesTotal (L + 1) w + 1)
              = (3 * zeroWordC (L + 1) w + onesTotal (L + 1) w * 3 ^ (onesTotal (L + 1) w + 1)) +
                  3 ^ (onesTotal (L + 1) w + 1) := by ring
          _ ≤ (L + 1) * 3 ^ (onesTotal (L + 1) w + 1) + 3 ^ (onesTotal (L + 1) w + 1) := by linarith
          _ = (L + 2) * 3 ^ (onesTotal (L + 1) w + 1) := by ring

/-- Strict `3 * zeroWordC L w < onesTotal L w * 3 ^ onesTotal L w` bound for every `IsStrictBallotWord L w`
(`1 ≤ L`), deduced directly from `zeroWordC L w < wordC L w` and `#564`. -/
theorem strictBallotWord_three_mul_zeroWordC_lt {L : ℕ} {w : ℕ → Bool}
    (hL : 1 ≤ L) (hw : IsStrictBallotWord L w) :
    3 * zeroWordC L w < onesTotal L w * 3 ^ onesTotal L w := by
  have hdef := wordC_add_two_pow_eq_three_pow_add_zeroWordC L w
  have hlt := hw L hL le_rfl
  have hzero_lt : zeroWordC L w < wordC L w := by omega
  have h3C := strictBallotWord_three_mul_wordC_le hw
  omega

/-! ## 2. Exact `2`-Adic Valuation Lock, Universal High-`u` Evacuation, & Mersenne Pinning -/

/-- Recursive scan starting at `k` across `rem` steps returning the offset of the first `false`
entry (`≤ rem`, equal to `rem` iff all `j < rem` are `true`). -/
def firstZeroFrom : ℕ → ℕ → (ℕ → Bool) → ℕ
  | 0, _, _ => 0
  | rem + 1, k, w => if w k then 1 + firstZeroFrom rem (k + 1) w else 0

/-- First even-step index in `[0, L)` (`≤ L`, equal to `L` iff `w` has no `false` below `L`). -/
def firstZeroIdx (L : ℕ) (w : ℕ → Bool) : ℕ :=
  firstZeroFrom L 0 w

private lemma firstZeroFrom_le (rem k : ℕ) (w : ℕ → Bool) :
    firstZeroFrom rem k w ≤ rem := by
  induction rem generalizing k with
  | zero => simp [firstZeroFrom]
  | succ rem ih =>
      rw [firstZeroFrom]
      split_ifs
      · have hle_k := ih (k + 1)
        omega
      · exact Nat.zero_le _

lemma firstZeroIdx_le (L : ℕ) (w : ℕ → Bool) : firstZeroIdx L w ≤ L :=
  firstZeroFrom_le L 0 w

private lemma firstZeroFrom_eq_iff (rem k : ℕ) (w : ℕ → Bool) :
    firstZeroFrom rem k w = rem ↔ ∀ j : ℕ, j < rem → w (k + j) = true := by
  induction rem generalizing k with
  | zero =>
      simp [firstZeroFrom]
  | succ rem ih =>
      rw [firstZeroFrom]
      cases hwk : w k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h0; omega
        · intro htrue; have h0 := htrue 0 (Nat.succ_pos rem); rw [add_zero, hwk] at h0; cases h0
      · simp only [↓reduceIte]
        constructor
        · intro heq j hj
          have ih' := (ih (k + 1)).mp (by omega)
          rcases Nat.eq_zero_or_pos j with rfl | hj1
          · simpa using hwk
          · rw [show k + j = (k + 1) + (j - 1) by omega]
            exact ih' (j - 1) (by omega)
        · intro htrue
          have hsub : ∀ j : ℕ, j < rem → w ((k + 1) + j) = true := fun j hj => by
            rw [show (k + 1) + j = k + (j + 1) by omega]
            exact htrue (j + 1) (by omega)
          rw [(ih (k + 1)).mpr hsub]
          omega

lemma firstZeroIdx_eq_L_iff (L : ℕ) (w : ℕ → Bool) :
    firstZeroIdx L w = L ↔ ∀ j : ℕ, j < L → w j = true := by
  simpa [firstZeroIdx] using firstZeroFrom_eq_iff L 0 w

private lemma firstZeroFrom_step_of_lt (rem k : ℕ) (w : ℕ → Bool)
    (hlt : firstZeroFrom rem k w < rem) :
    firstZeroFrom (rem + 1) k w = firstZeroFrom rem k w := by
  induction rem generalizing k with
  | zero => simp [firstZeroFrom] at hlt
  | succ rem ih =>
      dsimp only [firstZeroFrom] at hlt
      change (if w k then 1 + firstZeroFrom (rem + 1) (k + 1) w else 0) =
          (if w k then 1 + firstZeroFrom rem (k + 1) w else 0)
      cases hwk : w k
      · simp
      · simp only [hwk, ↓reduceIte] at hlt
        simp only [↓reduceIte]
        rw [ih (k + 1) (by omega)]

private lemma firstZeroFrom_eq_last_of_all_true (rem k : ℕ) (w : ℕ → Bool)
    (hall : ∀ j : ℕ, j < rem → w (k + j) = true) (hfalse : w (k + rem) = false) :
    firstZeroFrom (rem + 1) k w = rem := by
  induction rem generalizing k with
  | zero =>
      simp only [add_zero] at hfalse
      simp [firstZeroFrom, hfalse]
  | succ rem ih =>
      have hk0 : w k = true := by simpa using hall 0 (Nat.succ_pos rem)
      rw [firstZeroFrom, hk0]
      simp only [↓reduceIte]
      have hsub : ∀ j : ℕ, j < rem → w ((k + 1) + j) = true := fun j hj => by
        rw [show (k + 1) + j = k + (j + 1) by omega]
        exact hall (j + 1) (by omega)
      have hf' : w ((k + 1) + rem) = false := by
        rw [show (k + 1) + rem = k + (rem + 1) by omega]
        exact hfalse
      rw [ih (k + 1) hsub hf']
      omega

private lemma zeroWordC_eq_zero_iff (L : ℕ) (w : ℕ → Bool) :
    zeroWordC L w = 0 ↔ ∀ j : ℕ, j < L → w j = true := by
  induction L with
  | zero => simp [zeroWordC]
  | succ L ih =>
      rw [zeroWordC]
      cases hwl : w L
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hpos : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
        constructor
        · intro hz; omega
        · intro htrue; have hL := htrue L (Nat.lt_succ_self L); rw [hwl] at hL; cases hL
      · simp only [↓reduceIte]
        constructor
        · intro hmul j hj
          have hz : zeroWordC L w = 0 := by omega
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj_lt
          · exact hwl
          · exact (ih.mp hz) j hj_lt
        · intro htrue
          have hz : zeroWordC L w = 0 := ih.mpr fun j hj => htrue j (by omega)
          simp [hz]

/-- Exact `2`-adic valuation lock on `zeroWordC`:
- `firstZeroIdx L w = L ↔ zeroWordC L w = 0`
- Whenever `firstZeroIdx L w < L`, `zeroWordC L w = 2 ^ firstZeroIdx L w * q` for some odd `q`. -/
theorem zeroWordC_two_adic_valuation_lock :
    (∀ (L : ℕ) (w : ℕ → Bool), firstZeroIdx L w = L ↔ zeroWordC L w = 0) ∧
      (∀ (L : ℕ) (w : ℕ → Bool), firstZeroIdx L w < L →
        ∃ q : ℕ, q % 2 = 1 ∧ zeroWordC L w = 2 ^ firstZeroIdx L w * q) := by
  refine ⟨fun L w => (firstZeroIdx_eq_L_iff L w).trans (zeroWordC_eq_zero_iff L w).symm, ?_⟩
  intro L
  induction L with
  | zero => intro w hlt; omega
  | succ L ih =>
      intro w hlt
      rcases eq_or_lt_of_le (firstZeroIdx_le L w) with heq | hprev_lt
      · have hall : ∀ j : ℕ, j < L → w j = true := (firstZeroIdx_eq_L_iff L w).mp heq
        have hz0 : zeroWordC L w = 0 := (zeroWordC_eq_zero_iff L w).mpr hall
        have hwl : w L = false := by
          by_contra hnot
          have hwt : w L = true := Bool.eq_true_of_not_eq_false hnot
          have hall_succ : ∀ j : ℕ, j < L + 1 → w j = true := fun j hj => by
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj_lt
            · exact hwt
            · exact hall j hj_lt
          have heq_succ : firstZeroIdx (L + 1) w = L + 1 :=
            (firstZeroIdx_eq_L_iff (L + 1) w).mpr hall_succ
          omega
        have hfzi_eq : firstZeroIdx (L + 1) w = L := by
          simpa [firstZeroIdx] using
            firstZeroFrom_eq_last_of_all_true L 0 w (fun j hj => by simpa using hall j hj)
              (by simpa using hwl)
        rw [hfzi_eq, zeroWordC, hwl, hz0]
        exact ⟨1, by decide, by simp⟩
      · have hfzi_eq : firstZeroIdx (L + 1) w = firstZeroIdx L w := by
          simpa [firstZeroIdx] using firstZeroFrom_step_of_lt L 0 w hprev_lt
        obtain ⟨q, hq_odd, hq_eq⟩ := ih w hprev_lt
        rw [hfzi_eq, zeroWordC]
        cases hwl : w L
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hd : 1 ≤ L - firstZeroIdx L w := by omega
          have hpow_split : 2 ^ L = 2 ^ firstZeroIdx L w * 2 ^ (L - firstZeroIdx L w) := by
            rw [← pow_add, Nat.add_sub_cancel' hprev_lt.le]
          have hev_pow : 2 ^ (L - firstZeroIdx L w) % 2 = 0 :=
            Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
          refine ⟨q + 2 ^ (L - firstZeroIdx L w), by omega, ?_⟩
          rw [hq_eq, hpow_split]; ring
        · simp only [↓reduceIte]
          refine ⟨3 * q, by omega, ?_⟩
          rw [hq_eq]; ring

lemma two_pow_firstZeroIdx_dvd_zeroWordC (L : ℕ) (w : ℕ → Bool) :
    2 ^ firstZeroIdx L w ∣ zeroWordC L w := by
  rcases eq_or_lt_of_le (firstZeroIdx_le L w) with heq | hlt
  · rw [((zeroWordC_two_adic_valuation_lock.1 L w).mp heq)]
    exact dvd_zero _
  · obtain ⟨q, _, hq_eq⟩ := zeroWordC_two_adic_valuation_lock.2 L w hlt
    exact ⟨q, hq_eq⟩

/-- **Uniform High-`u` Shell Evacuation Theorem (`0` weight cap required):**
For every `B ≥ 1`, any congruence `2^(21*B) ∣ 3^m * z + wordC (21*B) w` whose word has
`B + 2 ≤ firstZeroIdx (21*B) w` forces `2^(B + 1) ≤ z`, evacuating shells `k = 0` and `k = 1`
uniformly across arbitrary periodic or aperiodic words. -/
theorem high_firstZeroIdx_shell_evacuation {B z : ℕ} {w : ℕ → Bool} (hB : 1 ≤ B)
    (hu : B + 2 ≤ firstZeroIdx (21 * B) w)
    (hdvd : 2 ^ (21 * B) ∣ 3 ^ onesTotal (21 * B) w * z + wordC (21 * B) w) :
    2 ^ (B + 1) ≤ z := by
  let L := 21 * B
  let m := onesTotal L w
  have hB2_le_L : B + 2 ≤ L := by dsimp [L]; omega
  have h2_dvd_L : 2 ^ (B + 2) ∣ 2 ^ L := Nat.pow_dvd_pow 2 hB2_le_L
  have h2_dvd_u : 2 ^ (B + 2) ∣ 2 ^ firstZeroIdx L w := Nat.pow_dvd_pow 2 hu
  have h2_dvd_zc : 2 ^ (B + 2) ∣ zeroWordC L w :=
    dvd_trans h2_dvd_u (two_pow_firstZeroIdx_dvd_zeroWordC L w)
  have hdef := wordC_add_two_pow_eq_three_pow_add_zeroWordC L w
  have hsum : 3 ^ m * (z + 1) + zeroWordC L w = (3 ^ m * z + wordC L w) + 2 ^ L := by
    change 3 ^ onesTotal L w * (z + 1) + zeroWordC L w = (3 ^ onesTotal L w * z + wordC L w) + 2 ^ L
    linarith
  have hdvd_rhs : 2 ^ (B + 2) ∣ (3 ^ m * z + wordC L w) + 2 ^ L :=
    dvd_add (dvd_trans h2_dvd_L hdvd) h2_dvd_L
  rw [← hsum] at hdvd_rhs
  have hdvd_mul : 2 ^ (B + 2) ∣ 3 ^ m * (z + 1) :=
    (Nat.dvd_add_left h2_dvd_zc).mp hdvd_rhs
  have hcop : Nat.Coprime (2 ^ (B + 2)) (3 ^ m) := by
    simpa using (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow (B + 2) m
  have hdvd_z1 : 2 ^ (B + 2) ∣ z + 1 := hcop.dvd_of_dvd_mul_left hdvd_mul
  have hle_z1 : 2 ^ (B + 2) ≤ z + 1 := Nat.le_of_dvd (Nat.succ_pos z) hdvd_z1
  have hpow_ge1 : 1 ≤ 2 ^ (B + 1) := Nat.one_le_pow _ _ (by decide)
  rw [pow_succ'] at hle_z1
  omega

private lemma mersenne_exact_prefix_iter {B x₀ : ℕ} (hx : x₀ + 1 = 2 ^ (B + 1)) :
    ∀ k : ℕ, k ≤ B + 1 → iterShortcut k x₀ + 1 = 3 ^ k * 2 ^ ((B + 1) - k)
  | 0, _ => by simpa [iterShortcut] using hx
  | k + 1, hk => by
      have ih := mersenne_exact_prefix_iter hx k (by omega)
      have hsub_pos : 1 ≤ (B + 1) - k := by omega
      have hev_pow : 2 ^ ((B + 1) - k) % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
      have hy_odd : iterShortcut k x₀ % 2 = 1 := by
        have hmul_even : (3 ^ k * 2 ^ ((B + 1) - k)) % 2 = 0 := by
          rw [Nat.mul_mod, hev_pow]; norm_num
        omega
      rw [iterShortcut_succ_right]
      have hstep : shortcutStep (iterShortcut k x₀) = (3 * iterShortcut k x₀ + 1) / 2 := by
        unfold shortcutStep; simp [hy_odd]
      rw [hstep]
      have h2_mul : 2 * ((3 * iterShortcut k x₀ + 1) / 2 + 1) = 3 * (iterShortcut k x₀ + 1) := by
        omega
      have hpow_sub : 2 ^ ((B + 1) - k) = 2 * 2 ^ ((B + 1) - (k + 1)) := by
        rw [show (B + 1) - k = ((B + 1) - (k + 1)) + 1 by omega, pow_succ']
      have hrhs : 3 * (3 ^ k * 2 ^ ((B + 1) - k)) = 2 * (3 ^ (k + 1) * 2 ^ ((B + 1) - (k + 1))) := by
        rw [hpow_sub, pow_succ']; ring
      omega

/-- **Mersenne Top-Slot Pinning on `[2^B, 2^(B+1))` (`∀ B ≥ 1`):**
Every `x₀ ∈ [2^B, 2^(B+1))` satisfies `firstZeroIdx (21*B) w ≤ B + 1`, with equality iff
`x₀ = 2^(B+1) - 1`, in which case `T^(B+1)(x₀) + 1 = 3^(B+1)`. -/
theorem shell_firstZeroIdx_le_and_mersenne_pinning {B x₀ : ℕ} (hB : 1 ≤ B)
    (_hx_lo : 2 ^ B ≤ x₀) (hx_hi : x₀ < 2 ^ (B + 1)) :
    let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
    firstZeroIdx (21 * B) w ≤ B + 1 ∧
      (firstZeroIdx (21 * B) w = B + 1 ↔ x₀ + 1 = 2 ^ (B + 1)) ∧
      (x₀ + 1 = 2 ^ (B + 1) → iterShortcut (B + 1) x₀ + 1 = 3 ^ (B + 1)) := by
  intro w
  have hle : firstZeroIdx (21 * B) w ≤ B + 1 := by
    by_contra hnot
    have hu : B + 2 ≤ firstZeroIdx (21 * B) w := by omega
    have hge := high_firstZeroIdx_shell_evacuation hB hu (iterShortcut_wordC_two_pow_dvd (21 * B) x₀)
    omega
  refine ⟨hle, ⟨?_, ?_⟩, fun hx_mer => ?_⟩
  · intro heq
    have hB1_le_L : B + 1 ≤ 21 * B := by omega
    have h2_dvd_L : 2 ^ (B + 1) ∣ 2 ^ (21 * B) := Nat.pow_dvd_pow 2 hB1_le_L
    have h2_dvd_zc : 2 ^ (B + 1) ∣ zeroWordC (21 * B) w := by
      rw [← heq]
      exact two_pow_firstZeroIdx_dvd_zeroWordC (21 * B) w
    have hdef := wordC_add_two_pow_eq_three_pow_add_zeroWordC (21 * B) w
    have hsum : 3 ^ onesTotal (21 * B) w * (x₀ + 1) + zeroWordC (21 * B) w =
        (3 ^ onesTotal (21 * B) w * x₀ + wordC (21 * B) w) + 2 ^ (21 * B) := by linarith
    have hdvd_rhs : 2 ^ (B + 1) ∣ (3 ^ onesTotal (21 * B) w * x₀ + wordC (21 * B) w) + 2 ^ (21 * B) :=
      dvd_add (dvd_trans h2_dvd_L (iterShortcut_wordC_two_pow_dvd (21 * B) x₀)) h2_dvd_L
    rw [← hsum] at hdvd_rhs
    have hdvd_mul : 2 ^ (B + 1) ∣ 3 ^ onesTotal (21 * B) w * (x₀ + 1) :=
      (Nat.dvd_add_left h2_dvd_zc).mp hdvd_rhs
    have hcop : Nat.Coprime (2 ^ (B + 1)) (3 ^ onesTotal (21 * B) w) := by
      simpa using (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow (B + 1) _
    have hdvd_x1 : 2 ^ (B + 1) ∣ x₀ + 1 := hcop.dvd_of_dvd_mul_left hdvd_mul
    have hge_x1 : 2 ^ (B + 1) ≤ x₀ + 1 := Nat.le_of_dvd (Nat.succ_pos x₀) hdvd_x1
    omega
  · intro hx_mer
    have hall : ∀ j : ℕ, j < B + 1 → w j = true := by
      intro j hj
      have hjk := mersenne_exact_prefix_iter hx_mer j hj.le
      have hsub_pos : 1 ≤ (B + 1) - j := by omega
      have hev_pow : 2 ^ ((B + 1) - j) % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
      have hmod_ev : (3 ^ j * 2 ^ ((B + 1) - j)) % 2 = 0 := by
        rw [Nat.mul_mod, hev_pow]; norm_num
      have hy_odd : iterShortcut j x₀ % 2 = 1 := by omega
      simp [w, hy_odd]
    have htop_eq := mersenne_exact_prefix_iter hx_mer (B + 1) le_rfl
    have h3_odd : 3 ^ (B + 1) % 2 = 1 := three_pow_mod_two (B + 1)
    have hfalse : w (B + 1) = false := by
      have hy_ev : iterShortcut (B + 1) x₀ % 2 = 0 := by
        rw [Nat.sub_self, pow_zero, mul_one] at htop_eq
        omega
      simp [w, hy_ev]
    have hfirst_sub : firstZeroFrom ((B + 1) + 1) 0 w = B + 1 :=
      firstZeroFrom_eq_last_of_all_true (B + 1) 0 w (fun j hj => by simpa using hall j hj)
        (by simpa using hfalse)
    have hlt_sub : firstZeroFrom ((B + 1) + 1) 0 w < (B + 1) + 1 := by omega
    have hstep_lift : ∀ d : ℕ, firstZeroFrom ((B + 1) + 1 + d) 0 w = B + 1 := by
      intro d
      induction d with
      | zero => simpa using hfirst_sub
      | succ d ih =>
          rw [show (B + 1) + 1 + (d + 1) = ((B + 1) + 1 + d) + 1 by ring]
          rw [firstZeroFrom_step_of_lt _ 0 w (by rw [ih]; omega), ih]
    have hL_eq : 21 * B = (B + 1) + 1 + (20 * B - 2) := by omega
    rw [firstZeroIdx, hL_eq]
    exact hstep_lift (20 * B - 2)
  · have htop := mersenne_exact_prefix_iter hx_mer (B + 1) le_rfl
    simpa using htop

/-! ## 3. Exponentially Tight `3`-Adic / `2`-Adic Trajectory Ratio Lock -/

/-- For every `1 ≤ L` and witness `x₀ < 2^L` (`IsBallotCongruenceWitness L x₀`),
`0 < iterShortcut L x₀ / 3^m - x₀ / 2^L ≤ L / (3 * 2^L)`. -/
theorem witness_trajectory_three_adic_two_adic_ratio_lock {L x₀ : ℕ}
    (hL : 1 ≤ L) (hx : x₀ < 2 ^ L) (hw : IsBallotCongruenceWitness L x₀) :
    let m := onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1))
    0 < (iterShortcut L x₀ : ℝ) / (3 : ℝ) ^ m - (x₀ : ℝ) / (2 : ℝ) ^ L ∧
      (iterShortcut L x₀ : ℝ) / (3 : ℝ) ^ m - (x₀ : ℝ) / (2 : ℝ) ^ L ≤
        (L : ℝ) / (3 * (2 : ℝ) ^ L) := by
  intro m
  let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
  have hstrict : IsStrictBallotWord L w :=
    (isBallotCongruenceWitness_iff_isStrictBallotWord L x₀).mp hw
  have hblk := iterShortcut_block_eq L x₀
  have hdiff_eq :
      (iterShortcut L x₀ : ℝ) / (3 : ℝ) ^ m - (x₀ : ℝ) / (2 : ℝ) ^ L =
        (wordC L w : ℝ) / ((2 : ℝ) ^ L * (3 : ℝ) ^ m) := by
    have hblk_r : (2 : ℝ) ^ L * (iterShortcut L x₀ : ℝ) =
        (3 : ℝ) ^ m * (x₀ : ℝ) + (wordC L w : ℝ) := by
      exact_mod_cast hblk
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    field_simp [h2pos.ne', h3pos.ne']
    linarith
  have hw0 : w 0 = true := by
    have h2_lt := hstrict 1 le_rfl hL
    rw [onesTotal_succ] at h2_lt
    cases h0 : w 0
    · simp [onesTotal, h0] at h2_lt
    · rfl
  have hC_pos : 1 ≤ wordC L w := by
    have hdvd_0 := iterShortcut_wordC_two_pow_dvd L x₀
    dsimp only at hdvd_0
    by_contra h0
    have hCz : wordC L w = 0 := by omega
    change 2 ^ L ∣ 3 ^ onesTotal L w * x₀ + wordC L w at hdvd_0
    rw [hCz, add_zero] at hdvd_0
    have hcop : Nat.Coprime (2 ^ L) (3 ^ m) := by
      simpa using (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow L m
    have hdvd_x : 2 ^ L ∣ x₀ := hcop.dvd_of_dvd_mul_left hdvd_0
    have hx0 : x₀ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_x hx
    simp [w, hx0, iterShortcut] at hw0
  have h3C : 3 * wordC L w ≤ m * 3 ^ m := strictBallotWord_three_mul_wordC_le hstrict
  have hm_le : m ≤ L := onesTotal_parity_le x₀ L
  have h3C_L : 3 * (wordC L w : ℝ) ≤ (L : ℝ) * (3 : ℝ) ^ m := by
    have h1 : (3 * wordC L w : ℕ) ≤ L * 3 ^ m := h3C.trans (Nat.mul_le_mul_right _ hm_le)
    exact_mod_cast h1
  rw [hdiff_eq]
  refine ⟨div_pos (by exact_mod_cast hC_pos) (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ L), (by positivity : (0 : ℝ) < (3 : ℝ) ^ m)]

/-! ## 4. Sub-Critical Linear-Horizon Contiguous Initial-Shell Gap Expansion -/

private lemma not_linearHorizonBallotDisjoint_one :
    ¬ LinearHorizonBallotDisjoint (fun b => 1 * b) 5 := by
  intro hdisj
  have h31 : 2 ^ 5 ≤ 63 := by decide
  have h64 : 63 < 2 ^ (5 + 1) := by decide
  let w : ℕ → Bool := fun k => (iterShortcut k 63 % 2 == 1)
  have hstrict : IsStrictBallotWord 5 w := by
    intro t ht1 htt
    have h63_word : ∀ k < 5, w k = true := by
      decide
    have hones : onesTotal t w = t := by
      have hsub : ∀ k < t, w k = true := fun k hk => h63_word k (lt_of_lt_of_le hk htt)
      clear h63_word hdisj
      induction t with
      | zero => omega
      | succ k ih =>
          rw [onesTotal_succ, hsub k (Nat.lt_succ_self k)]
          simp only [↓reduceIte]
          rcases Nat.eq_zero_or_pos k with rfl | hk1
          · simp [onesTotal]
          · rw [ih hk1 (by omega) (fun j hj => hsub j (by omega))]
    rw [hones]
    exact Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
  exact hdisj 5 le_rfl 63 h31 h64 w hstrict (iterShortcut_wordC_two_pow_dvd 5 63)

/-- **Sub-Critical Linear-Horizon Contiguous Initial-Shell Gap Expansion (`0` premises):**
For every `c₀ ≥ 1`, `B ≥ 5`, and `r` satisfying `c₀ * (B + r) ≤ 21 * B`, assuming
`LinearHorizonBallotDisjoint (fun b => c₀ * b) 5` forces the entire contiguous initial block
`0, 1, ..., 2^(r+1) - 1` into `emptyTranslatedShells B`. -/
theorem subcritical_linear_horizon_contiguous_initial_empty_gap
    {c₀ B r : ℕ} (hc₀ : 1 ≤ c₀) (hB : 5 ≤ B) (hc_le : c₀ * (B + r) ≤ 21 * B)
    (hdisj : LinearHorizonBallotDisjoint (fun b => c₀ * b) 5) :
    ∀ k : ℕ, k < 2 ^ (r + 1) → k ∈ emptyTranslatedShells B := by
  intro k hk_lt
  rcases eq_or_lt_of_le hc₀ with rfl | hc2
  · exact False.elim (not_linearHorizonBallotDisjoint_one hdisj)
  · have hr20 : r + 1 ≤ 20 * B := by
      have h2mul : 2 * (B + r) ≤ c₀ * (B + r) := Nat.mul_le_mul_right _ hc2
      omega
    have hk_rng : k < 2 ^ (20 * B) :=
      lt_of_lt_of_le hk_lt (Nat.pow_le_pow_right (by decide) hr20)
    rw [emptyTranslatedShells, Finset.mem_filter, Finset.mem_range]
    refine ⟨hk_rng, ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x₀ hx₀
    rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hx₀
    rcases hx₀ with ⟨⟨_hx_lo, hx_hi⟩, hw21⟩
    have hx_lt_pow : x₀ < 2 ^ (B + r + 1) := by
      have hk1 : k + 1 ≤ 2 ^ (r + 1) := hk_lt
      calc
        x₀ < (k + 1) * 2 ^ B := hx_hi
        _ ≤ 2 ^ (r + 1) * 2 ^ B := Nat.mul_le_mul_right _ hk1
        _ = 2 ^ (B + r + 1) := by rw [← pow_add]; congr 1; ring
    by_cases hx32 : x₀ < 32
    · have hemp := low_shell_thirtytwo_sign_asymmetry_separation.1 B (by omega)
      have hmem : x₀ ∈ ballotWitnessFinset 0 32 (21 * B) := by
        rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨Nat.zero_le _, hx32⟩, hw21⟩
      rw [hemp] at hmem
      simp at hmem
    · have hx_ge32 : 32 ≤ x₀ := not_lt.mp hx32
      let b := Nat.log 2 x₀
      have hb5 : 5 ≤ b := Nat.le_log_of_pow_le (by decide) (by simpa using hx_ge32)
      have hb_le : b ≤ B + r := by
        have hlt_b : b < B + r + 1 := Nat.log_lt_of_lt_pow (by omega) hx_lt_pow
        omega
      have hcb_le : c₀ * b ≤ 21 * B := le_trans (Nat.mul_le_mul_left c₀ hb_le) hc_le
      have hw_cb := isBallotCongruenceWitness_mono_len hcb_le hw21
      rcases hw_cb with ⟨w, hstrict, hdvd⟩
      have hx_b_lo : 2 ^ b ≤ x₀ := Nat.pow_log_le_self 2 (by omega)
      have hx_b_hi : x₀ < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) x₀
      exact hdisj b hb5 x₀ hx_b_lo hx_b_hi w hstrict hdvd

/-- **Principal Declaration `#574` (`ShiftedEvenDefectValuationAndSubcriticalShellGapCore`):**
Zero-premise unconditional theorem unifying:
1. Shifted `+1` / `-1` even-step telescoping identities and subtraction-free strict-ballot
   `zeroWordC` defect bounds (`zeroWordC + m * 3^m ≤ L * 3^m` and `3 * zeroWordC < m * 3^m`).
2. Exact `2`-adic valuation lock on `zeroWordC` via `firstZeroIdx`, universal high-`u` shell
   evacuation (`B + 2 ≤ firstZeroIdx (21*B) w → 2^(B+1) ≤ z`), and Mersenne top-slot pinning
   (`firstZeroIdx (21*B) w = B + 1 ↔ x₀ + 1 = 2^(B + 1)`).
3. Exponentially tight `3`-adic / `2`-adic trajectory ratio lock (`0 < T^L(x₀)/3^m - x₀/2^L ≤ L/(3*2^L)`).
4. Sub-critical linear-horizon contiguous initial-shell empty-gap expansion `[0, 2^(r+1))`
   versus `3x - 1`'s `≥ 3` bottom-shell witnesses `{1, 5, 17}`. -/
theorem shifted_even_defect_valuation_lock_and_subcritical_shell_gap :
    ((∀ (L x₀ : ℕ), 2 ^ L * (iterShortcut L x₀ + 1) =
        3 ^ onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1)) * (x₀ + 1) +
          zeroWordC L (fun k => (iterShortcut k x₀ % 2 == 1))) ∧
      (∀ {x₀ : ℕ} (L : ℕ), 1 ≤ x₀ →
        (2 : ℤ) ^ L * ((iterMinusShortcut L x₀ : ℤ) - 1) +
          (zeroWordC L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) : ℤ) =
          (3 : ℤ) ^ onesTotal L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) * ((x₀ : ℤ) - 1)) ∧
      (∀ {L : ℕ} {w : ℕ → Bool}, 1 ≤ L → IsStrictBallotWord L w →
        zeroWordC L w + onesTotal L w * 3 ^ onesTotal L w ≤ L * 3 ^ onesTotal L w ∧
          3 * zeroWordC L w < onesTotal L w * 3 ^ onesTotal L w)) ∧
    ((∀ (L : ℕ) (w : ℕ → Bool), firstZeroIdx L w = L ↔ zeroWordC L w = 0) ∧
      (∀ (L : ℕ) (w : ℕ → Bool), firstZeroIdx L w < L →
        ∃ q : ℕ, q % 2 = 1 ∧ zeroWordC L w = 2 ^ firstZeroIdx L w * q) ∧
      (∀ {B z : ℕ} {w : ℕ → Bool}, 1 ≤ B → B + 2 ≤ firstZeroIdx (21 * B) w →
        2 ^ (21 * B) ∣ 3 ^ onesTotal (21 * B) w * z + wordC (21 * B) w → 2 ^ (B + 1) ≤ z) ∧
      (∀ {B x₀ : ℕ}, 1 ≤ B → 2 ^ B ≤ x₀ → x₀ < 2 ^ (B + 1) →
        let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
        firstZeroIdx (21 * B) w ≤ B + 1 ∧
          (firstZeroIdx (21 * B) w = B + 1 ↔ x₀ + 1 = 2 ^ (B + 1)) ∧
          (x₀ + 1 = 2 ^ (B + 1) → iterShortcut (B + 1) x₀ + 1 = 3 ^ (B + 1)))) ∧
    (∀ {L x₀ : ℕ}, 1 ≤ L → x₀ < 2 ^ L → IsBallotCongruenceWitness L x₀ →
      let m := onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1))
      0 < (iterShortcut L x₀ : ℝ) / (3 : ℝ) ^ m - (x₀ : ℝ) / (2 : ℝ) ^ L ∧
        (iterShortcut L x₀ : ℝ) / (3 : ℝ) ^ m - (x₀ : ℝ) / (2 : ℝ) ^ L ≤
          (L : ℝ) / (3 * (2 : ℝ) ^ L)) ∧
    ((∀ {c₀ B r : ℕ}, 1 ≤ c₀ → 5 ≤ B → c₀ * (B + r) ≤ 21 * B →
        LinearHorizonBallotDisjoint (fun b => c₀ * b) 5 →
        ∀ k : ℕ, k < 2 ^ (r + 1) → k ∈ emptyTranslatedShells B) ∧
      (∀ B : ℕ, 5 ≤ B → 3 ≤ (minusBallotWitnessFinset 0 (2 ^ B) (21 * B)).card)) :=
  ⟨⟨iterShortcut_add_one_block_eq,
    fun L hx => iterMinusShortcut_sub_one_block_eq hx L,
    fun hL hw => ⟨strictBallotWord_zeroWordC_add_ones_mul_le hL hw,
      strictBallotWord_three_mul_zeroWordC_lt hL hw⟩⟩,
   ⟨zeroWordC_two_adic_valuation_lock.1,
    zeroWordC_two_adic_valuation_lock.2,
    fun hB hu hdvd => high_firstZeroIdx_shell_evacuation hB hu hdvd,
    fun hB hx_lo hx_hi => shell_firstZeroIdx_le_and_mersenne_pinning hB hx_lo hx_hi⟩,
   fun hL hx hw => witness_trajectory_three_adic_two_adic_ratio_lock hL hx hw,
   ⟨fun hc0 hB hc_le hdisj k hk => subcritical_linear_horizon_contiguous_initial_empty_gap hc0 hB hc_le hdisj k hk,
    fun B hB => (bottom_shell_zero_one_cascade_and_minus_separation.2 B hB)⟩⟩

end CollatzAnalytic.ShiftedEvenDefectValuationAndSubcriticalShellGapCore

-- APAF Bioinformatics | ShiftedEvenDefectValuationAndSubcriticalShellGapCore.lean | Approved | 2026-12-18
