/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.MirrorShellReciprocityAndTopObstructionCore

/-!
# Garner-Terras-Lagarias Power-Saving Stopping Time & Sign-Reversed Duality (`#569`)

Connects linear-horizon strict ballot-cone extinction (`#562`, `#566`), the strict-ballot carry
sandwich (`#564`), Wu's `κ = 9` linear form in two logarithms (`#550`), and complementary `3x - 1`
reciprocity (`#565`, `#568`) to the classical Garner (1981) / Terras (1976) / Lagarias (1985)
Stopping-Time Equality (`σ(x₀) = χ(x₀)`):

1. **Directional Sign Duality (`3x + 1` vs. `3x - 1`):**
   For `3x + 1`, the coefficient stopping time `χ₊(x₀)` always lower-bounds the true stopping
   time (`χ₊(x₀) ≤ σ₊(x₀)` with strict ascent `x₀ < iterShortcut k x₀` for `1 ≤ k < χ₊(x₀)`),
   whereas for `3x - 1`, finite coefficient exit `χ₋(x₀)` unconditionally forces a true drop
   (`σ₋(x₀) ≤ χ₋(x₀)`) with zero Diophantine bound.
2. **Exit-Step Parity & Carry-Sandwich Discrepancy Gap:**
   Every coefficient exit step `t₀` is preceded by an even step and satisfies the exact carry
   bound `3 * 2^t₀ * iterShortcut t₀ x₀ ≤ 3 * 3^m * x₀ + m * 3^m` (`(2^t₀ - 3^m) * 3 x₀ ≤ m * 3^m`
   whenever `x₀ ≤ iterShortcut t₀ x₀`).
3. **Unconditional Wu `κ = 9` Equality (`C₉ * t₀^10 < 3 * x₀`):**
   Using a finite-prefix generalisation of the logarithmic defect bound, any coefficient exit
   inside Wu's `κ = 9` horizon forces an immediate true stopping-time drop `HasStoppingTimeAt t₀ x₀`.
4. **Low-Height `[0, 32)` Shell `k = 0` Separation & `O(N^(19/20))` Power-Saving Closure:**
   At linear horizon `21 * B`, `[0, 32)` is completely empty of `3x + 1` ballot witnesses for all
   `B ≥ 3`, whereas `3 ≤ (minusBallotWitnessFinset 0 32 (21 * B)).card` for all `B ≥ 1`; above
   `2^B_lin`, Garner-Terras equality `σ(x₀) = χ(x₀) ≤ 21 * B` holds outside `ballotWitnessFinset`,
   capping global exceptions in `[2, N)` at `O(N^(19/20))` (natural density `0`).
-/

namespace CollatzAnalytic.GarnerTerrasStoppingTimeCore

open scoped BigOperators Classical
open Filter Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.UnifiedBallotConeCollatzReductionCore
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.PuncturedShellLagariasUnificationCore
open CollatzAnalytic.CarryActiveDensityBallotBridge
open CollatzAnalytic.MirrorShellReciprocityAndTopObstructionCore

/-! ## 1. True Stopping Time, Coefficient Stopping Time, & Exception Finset -/

/-- `t₀ ≥ 1` is the exact true stopping time `σ₊(x₀)` of `x₀` under `iterShortcut`: first index
where `iterShortcut t₀ x₀ < x₀`. -/
def HasStoppingTimeAt (t₀ x₀ : ℕ) : Prop :=
  1 ≤ t₀ ∧ iterShortcut t₀ x₀ < x₀ ∧ ∀ k : ℕ, 1 ≤ k → k < t₀ → x₀ ≤ iterShortcut k x₀

/-- `t₀ ≥ 1` is the exact coefficient stopping time `χ₊(x₀)` of `x₀` under `iterShortcut`: first
index where `3 ^ onesTotal t₀ w < 2 ^ t₀`. -/
def HasCoeffStoppingTimeAt (t₀ x₀ : ℕ) : Prop :=
  1 ≤ t₀ ∧
    3 ^ onesTotal t₀ (fun k => (iterShortcut k x₀ % 2 == 1)) < 2 ^ t₀ ∧
    ∀ t : ℕ, 1 ≤ t → t < t₀ → 2 ^ t < 3 ^ onesTotal t (fun k => (iterShortcut k x₀ % 2 == 1))

/-- Exact true stopping time `σ₋(x₀)` under `3x - 1` (`iterMinusShortcut`). -/
def HasMinusStoppingTimeAt (t₀ x₀ : ℕ) : Prop :=
  1 ≤ t₀ ∧ iterMinusShortcut t₀ x₀ < x₀ ∧ ∀ k : ℕ, 1 ≤ k → k < t₀ → x₀ ≤ iterMinusShortcut k x₀

/-- Exact coefficient stopping time `χ₋(x₀)` under `3x - 1` (`iterMinusShortcut`). -/
def HasMinusCoeffStoppingTimeAt (t₀ x₀ : ℕ) : Prop :=
  1 ≤ t₀ ∧
    3 ^ onesTotal t₀ (fun k => (iterMinusShortcut k x₀ % 2 == 1)) < 2 ^ t₀ ∧
    ∀ t : ℕ, 1 ≤ t → t < t₀ → 2 ^ t < 3 ^ onesTotal t (fun k => (iterMinusShortcut k x₀ % 2 == 1))

/-- Integers `x₀ ∈ [2, N)` failing simultaneous linear-horizon true stopping time and exact
Garner-Terras-Lagarias equality `σ(x₀) = χ(x₀) ≤ 21 * Nat.log 2 x₀`. -/
noncomputable def garnerTerrasLinearExceptions (N : ℕ) : Finset ℕ :=
  (Finset.Ico 2 N).filter
    (fun x₀ => ¬ ∃ t₀ : ℕ, t₀ ≤ 21 * Nat.log 2 x₀ ∧ HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀)

lemma iterShortcut_block_eq (L x₀ : ℕ) :
    2 ^ L * iterShortcut L x₀ =
      3 ^ onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1)) * x₀ +
        wordC L (fun k => (iterShortcut k x₀ % 2 == 1)) := by
  have hblock := collatz_block_eq_wordC L (fun k => (iterShortcut k x₀ % 2 == 1))
    (fun k => iterShortcut k x₀) fun k _hk => by
      simpa [iterShortcut_succ_right] using isCollatzStep_shortcutStep (iterShortcut k x₀)
  dsimp [iterShortcut] at hblock
  exact hblock

lemma pow_three_strict_lt_two_of_le {t m : ℕ} (ht : 1 ≤ t) (hle : 3 ^ m ≤ 2 ^ t) :
    3 ^ m < 2 ^ t := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hodd : 3 ^ m % 2 = 1 := three_pow_mod_two m
    have hev : 2 ^ t % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    omega
  · exact hlt

/-! ## 2. Directional Stopping-Time Duality & Carry-Sandwich Discrepancy -/

/-- Every integer failing `IsBallotCongruenceWitness L x₀` admits a coefficient stopping time
`t₀ ≤ L`. -/
theorem hasCoeffStoppingTimeAt_of_not_isBallotCongruenceWitness {L x₀ : ℕ}
    (hnot : ¬ IsBallotCongruenceWitness L x₀) :
    ∃ t₀ : ℕ, t₀ ≤ L ∧ HasCoeffStoppingTimeAt t₀ x₀ := by
  rw [isBallotCongruenceWitness_iff_isStrictBallotWord] at hnot
  have hex : ∃ t : ℕ, 1 ≤ t ∧ t ≤ L ∧
      ¬ (2 ^ t < 3 ^ onesTotal t (fun k => (iterShortcut k x₀ % 2 == 1))) := by
    by_contra hnone
    push Not at hnone
    exact hnot (fun t ht1 htL => hnone t ht1 htL)
  let t₀ := Nat.find hex
  obtain ⟨ht1, htL, hfail⟩ := Nat.find_spec hex
  have hmin : ∀ t : ℕ, 1 ≤ t → t < t₀ →
      2 ^ t < 3 ^ onesTotal t (fun k => (iterShortcut k x₀ % 2 == 1)) := by
    intro t ht1_t htt
    by_contra hno
    exact Nat.find_min hex htt ⟨ht1_t, le_trans (le_of_lt htt) htL, hno⟩
  exact ⟨t₀, htL, ht1, pow_three_strict_lt_two_of_le ht1 (not_lt.mp hfail), hmin⟩

/-- Every coefficient exit step `t₀` is immediately preceded by an even shortcut iterate. -/
theorem coeffStoppingTime_exit_even {t₀ x₀ : ℕ} (hcoeff : HasCoeffStoppingTimeAt t₀ x₀) :
    ∃ t' : ℕ, t' + 1 = t₀ ∧ iterShortcut t' x₀ % 2 = 0 := by
  rcases hcoeff with ⟨ht1, hlt, hprev⟩
  let t' := t₀ - 1
  have ht'_eq : t' + 1 = t₀ := by omega
  let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
  have hnot_odd : w t' = false := by
    by_contra hodd_raw
    have hwt : w t' = true := Bool.eq_true_of_not_eq_false hodd_raw
    have hones_succ : onesTotal t₀ w = onesTotal t' w + 1 := by
      rw [← ht'_eq, onesTotal_succ]
      simp [hwt]
    have hpow_prev : 2 ^ t' ≤ 3 ^ onesTotal t' w := by
      rcases Nat.eq_zero_or_pos t' with h0 | ht'_pos
      · rw [h0]; simp [onesTotal]
      · exact le_of_lt (hprev t' ht'_pos (by omega))
    have h2_eq : 2 ^ t₀ = 2 * 2 ^ t' := by rw [← ht'_eq, pow_succ']
    have h3_eq : 3 ^ onesTotal t₀ w = 3 * 3 ^ onesTotal t' w := by rw [hones_succ, pow_succ']
    have h1 : 2 ^ t₀ < 3 ^ onesTotal t₀ w := by
      have hpos3 : 1 ≤ 3 ^ onesTotal t' w := Nat.one_le_pow _ _ (by decide)
      omega
    exact absurd h1 (not_lt.mpr (le_of_lt hlt))
  refine ⟨t', ht'_eq, ?_⟩
  have hmod : iterShortcut t' x₀ % 2 ≠ 1 := by
    intro h1
    have ht_true : w t' = true := by simp [w, h1]
    rw [ht_true] at hnot_odd
    cases hnot_odd
  omega

/-- For `3x + 1` (`1 ≤ x₀`), no premature drop can occur before `χ₊(x₀)`: every `1 ≤ k < t₀` obeys
strict ascent `x₀ < iterShortcut k x₀`, so `HasStoppingTimeAt t₁ x₀` forces `t₀ ≤ t₁`. -/
theorem coeffStoppingTime_no_premature_drop {t₀ x₀ : ℕ} (hx : 1 ≤ x₀)
    (hcoeff : HasCoeffStoppingTimeAt t₀ x₀) :
    (∀ k : ℕ, 1 ≤ k → k < t₀ → x₀ < iterShortcut k x₀) ∧
      (∀ t₁ : ℕ, HasStoppingTimeAt t₁ x₀ → t₀ ≤ t₁) := by
  have hstrict : ∀ k : ℕ, 1 ≤ k → k < t₀ → x₀ < iterShortcut k x₀ := by
    intro k hk1 hkt
    have hpow : 2 ^ k < 3 ^ onesTotal k (fun j => (iterShortcut j x₀ % 2 == 1)) :=
      hcoeff.2.2 k hk1 hkt
    have hblock := iterShortcut_block_eq k x₀
    have hmul : 2 ^ k * x₀ < 2 ^ k * iterShortcut k x₀ := by
      have hmul_x : 2 ^ k * x₀ < 3 ^ onesTotal k (fun j => (iterShortcut j x₀ % 2 == 1)) * x₀ :=
        Nat.mul_lt_mul_of_pos_right hpow hx
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  refine ⟨hstrict, fun t₁ hstop => ?_⟩
  by_contra hlt
  have hlt1 : t₁ < t₀ := lt_of_not_ge hlt
  have hgt := hstrict t₁ hstop.1 hlt1
  have hdrop := hstop.2.1
  omega

/-- For `3x - 1` (`2 ≤ x₀`), finite coefficient stopping time `χ₋(x₀)` unconditionally forces a
true iterate drop `iterMinusShortcut t₀ x₀ < x₀` (`σ₋(x₀) ≤ χ₋(x₀)`). -/
theorem minusCoeffStoppingTime_forces_drop {t₀ x₀ : ℕ} (hx : 2 ≤ x₀)
    (hcoeff : HasMinusCoeffStoppingTimeAt t₀ x₀) :
    iterMinusShortcut t₀ x₀ < x₀ ∧ ∃ t₁ : ℕ, t₁ ≤ t₀ ∧ HasMinusStoppingTimeAt t₁ x₀ := by
  have hx1 : 1 ≤ x₀ := le_trans (by decide : 1 ≤ 2) hx
  have hblock := iterMinusShortcut_wordC_eq hx1 t₀
  have hlt_pow : 3 ^ onesTotal t₀ (fun k => (iterMinusShortcut k x₀ % 2 == 1)) < 2 ^ t₀ := hcoeff.2.1
  have hmul : 2 ^ t₀ * iterMinusShortcut t₀ x₀ < 2 ^ t₀ * x₀ := by
    have hmul_x :
        3 ^ onesTotal t₀ (fun k => (iterMinusShortcut k x₀ % 2 == 1)) * x₀ < 2 ^ t₀ * x₀ :=
      Nat.mul_lt_mul_of_pos_right hlt_pow hx1
    omega
  have hdrop : iterMinusShortcut t₀ x₀ < x₀ := Nat.lt_of_mul_lt_mul_left hmul
  have hex : ∃ t : ℕ, 1 ≤ t ∧ iterMinusShortcut t x₀ < x₀ := ⟨t₀, hcoeff.1, hdrop⟩
  let t₁ := Nat.find hex
  have ht₁_spec := Nat.find_spec hex
  have ht₁_le : t₁ ≤ t₀ := Nat.find_min' hex ⟨hcoeff.1, hdrop⟩
  refine ⟨hdrop, t₁, ht₁_le, ht₁_spec.1, ht₁_spec.2, fun k hk1 hkt => ?_⟩
  by_contra hlt_k
  exact Nat.find_min hex hkt ⟨hk1, lt_of_not_ge hlt_k⟩

/-- Exact carry-sandwich bound at any coefficient stopping time `t₀`:
`3 * 2^t₀ * iterShortcut t₀ x₀ ≤ 3 * 3^m * x₀ + m * 3^m`. -/
theorem coeffStoppingTime_discrepancy_carry_sandwich {t₀ x₀ : ℕ}
    (hcoeff : HasCoeffStoppingTimeAt t₀ x₀) :
    let m := onesTotal t₀ (fun k => (iterShortcut k x₀ % 2 == 1))
    3 * 2 ^ t₀ * iterShortcut t₀ x₀ ≤ 3 * 3 ^ m * x₀ + m * 3 ^ m ∧
      (x₀ ≤ iterShortcut t₀ x₀ →
        ((2 : ℝ) ^ t₀ - (3 : ℝ) ^ m) * (3 * (x₀ : ℝ)) ≤ (m : ℝ) * (3 : ℝ) ^ m) := by
  intro m
  let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
  obtain ⟨t', ht'_eq, ht'_even⟩ := coeffStoppingTime_exit_even hcoeff
  have hwt'_false : w t' = false := by simp [w, ht'_even]
  have hm_eq : m = onesTotal t' w := by
    change onesTotal t₀ w = onesTotal t' w
    rw [← ht'_eq, onesTotal_succ, hwt'_false]
    simp
  have hC_eq : wordC t₀ w = wordC t' w := by
    rw [← ht'_eq, wordC_succ, hwt'_false]
    simp
  have h3C : 3 * wordC t₀ w ≤ m * 3 ^ m := by
    rw [hC_eq, hm_eq]
    rcases Nat.eq_zero_or_pos t' with h0 | ht'_pos
    · rw [h0]
      simp [wordC, onesTotal]
    · have hstrict' : IsStrictBallotWord t' w := fun t ht1 htt =>
        hcoeff.2.2 t ht1 (lt_of_le_of_lt htt (by omega))
      exact strictBallotWord_three_mul_wordC_le hstrict'
  have hblock := iterShortcut_block_eq t₀ x₀
  have hmain_nat : 3 * 2 ^ t₀ * iterShortcut t₀ x₀ ≤ 3 * 3 ^ m * x₀ + m * 3 ^ m := by
    change 3 * 2 ^ t₀ * iterShortcut t₀ x₀ ≤ 3 * 3 ^ onesTotal t₀ w * x₀ + onesTotal t₀ w * 3 ^ onesTotal t₀ w
    have hmul3 : 3 * (2 ^ t₀ * iterShortcut t₀ x₀) = 3 * (3 ^ onesTotal t₀ w * x₀ + wordC t₀ w) := by
      rw [hblock]
    have h3C' : 3 * wordC t₀ w ≤ onesTotal t₀ w * 3 ^ onesTotal t₀ w := h3C
    calc
      3 * 2 ^ t₀ * iterShortcut t₀ x₀ = 3 * (2 ^ t₀ * iterShortcut t₀ x₀) := by ring
      _ = 3 * 3 ^ onesTotal t₀ w * x₀ + 3 * wordC t₀ w := by rw [hmul3]; ring
      _ ≤ 3 * 3 ^ onesTotal t₀ w * x₀ + onesTotal t₀ w * 3 ^ onesTotal t₀ w := by omega
  refine ⟨hmain_nat, fun hno_drop => ?_⟩
  have hle_lhs : 3 * 2 ^ t₀ * x₀ ≤ 3 * 2 ^ t₀ * iterShortcut t₀ x₀ :=
    Nat.mul_le_mul_left (3 * 2 ^ t₀) hno_drop
  have hnat_x0 : 3 * 2 ^ t₀ * x₀ ≤ 3 * 3 ^ m * x₀ + m * 3 ^ m := hle_lhs.trans hmain_nat
  have hreal_x0 : ((3 * 2 ^ t₀ * x₀ : ℕ) : ℝ) ≤ ((3 * 3 ^ m * x₀ + m * 3 ^ m : ℕ) : ℝ) := by
    exact_mod_cast hnat_x0
  push_cast at hreal_x0
  linarith

/-! ## 3. Unconditional Wu `κ = 9` Stopping-Time Equality -/

/-- Unconditional Wu `κ = 9` Garner-Terras-Lagarias equality: whenever `3 ≤ x₀` has a
coefficient stopping time `t₀` inside Wu's `κ = 9` horizon `C₉ * t₀^10 < 3 * x₀`, `t₀` is
automatically the exact true stopping time `σ₊(x₀) = χ₊(x₀)`. -/
theorem wu_kappa9_coeffStoppingTime_equality :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ {t₀ x₀ : ℕ}, 3 ≤ x₀ → HasCoeffStoppingTimeAt t₀ x₀ →
        C₉ * (t₀ : ℝ) ^ (10 : ℕ) < 3 * (x₀ : ℝ) →
        HasStoppingTimeAt t₀ x₀ := by
  obtain ⟨C₉, hmeas9⟩ := linear_form_two_log_kappa9_unconditional
  refine ⟨C₉, hmeas9.2.1, fun {t₀ x₀} hx hcoeff hwu => ?_⟩
  have hx1 : 1 ≤ x₀ := by omega
  have hprem := (coeffStoppingTime_no_premature_drop hx1 hcoeff).1
  refine ⟨hcoeff.1, ?_, fun k hk1 hkt => (hprem k hk1 hkt).le⟩
  by_contra hnot
  have hle_top : x₀ ≤ iterShortcut t₀ x₀ := not_lt.mp hnot
  have hmin_prefix : ∀ t : ℕ, t ≤ t₀ → x₀ ≤ iterShortcut t x₀ := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp [iterShortcut]
    · rcases eq_or_lt_of_le ht with rfl | hlt
      · exact hle_top
      · exact (hprem t ht_pos hlt).le
  set m := onesTotal t₀ (fun k => (iterShortcut k x₀ % 2 == 1))
  have hm_le : m ≤ t₀ := onesTotal_parity_le x₀ t₀
  have hlf := hmeas9.2.2 t₀ m hcoeff.1 hm_le
  have hgap := finite_prefix_min_log_cap hx hmin_prefix
  have h3_lt_2 : (3 : ℝ) ^ m < (2 : ℝ) ^ t₀ := by exact_mod_cast hcoeff.2.1
  have hlin_pos : 0 < (t₀ : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
    have hl := Real.log_lt_log (by positivity) h3_lt_2
    rw [Real.log_pow, Real.log_pow] at hl
    linarith
  rw [abs_of_pos hlin_pos] at hlf
  have hmul : 1 ≤ ((t₀ : ℝ) / (3 * (x₀ : ℝ))) * (C₉ * (t₀ : ℝ) ^ (9 : ℝ)) :=
    hlf.trans (mul_le_mul_of_nonneg_right hgap
      (mul_nonneg hmeas9.2.1.le (Real.rpow_nonneg (Nat.cast_nonneg t₀) _)))
  have hrew : ((t₀ : ℝ) / (3 * (x₀ : ℝ))) * (C₉ * (t₀ : ℝ) ^ (9 : ℝ)) =
      (C₉ * (t₀ : ℝ) ^ (10 : ℕ)) / (3 * (x₀ : ℝ)) := by
    have ht_pow : (t₀ : ℝ) * (t₀ : ℝ) ^ (9 : ℝ) = (t₀ : ℝ) ^ (10 : ℕ) := by
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    calc
      ((t₀ : ℝ) / (3 * (x₀ : ℝ))) * (C₉ * (t₀ : ℝ) ^ (9 : ℝ))
          = C₉ * ((t₀ : ℝ) * (t₀ : ℝ) ^ (9 : ℝ)) / (3 * (x₀ : ℝ)) := by ring
      _ = (C₉ * (t₀ : ℝ) ^ (10 : ℕ)) / (3 * (x₀ : ℝ)) := by rw [ht_pow]
  have hx_pos : (0 : ℝ) < 3 * (x₀ : ℝ) := by positivity
  rw [hrew, one_le_div hx_pos] at hmul
  linarith

/-! ## 4. Low-Height `[0, 32)` Shell `k = 0` Separation & `O(N^(19/20))` Power-Saving Closure -/

private def strictBallotScanGo : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, t, cur, ones =>
      let ones' := if cur % 2 = 1 then ones + 1 else ones
      if 2 ^ t < 3 ^ ones' then
        strictBallotScanGo rem (t + 1) (shortcutStep cur) ones'
      else
        false

private lemma strictBallotScanGo_eq_true_of_isStrictBallotWord :
    ∀ (rem k x₀ : ℕ),
      (∀ t : ℕ, 1 ≤ t → t ≤ k + rem →
        2 ^ t < 3 ^ onesTotal t (fun j => (iterShortcut j x₀ % 2 == 1))) →
      strictBallotScanGo rem (k + 1) (iterShortcut k x₀)
        (onesTotal k (fun j => (iterShortcut j x₀ % 2 == 1))) = true
  | 0, _, _, _ => rfl
  | rem + 1, k, x₀, hstrict => by
      dsimp only [strictBallotScanGo]
      set cur := iterShortcut k x₀
      set ones := onesTotal k (fun j => (iterShortcut j x₀ % 2 == 1))
      have hones_succ :
          onesTotal (k + 1) (fun j => (iterShortcut j x₀ % 2 == 1)) =
            if cur % 2 = 1 then ones + 1 else ones := by
        rw [onesTotal_succ]
        by_cases hodd : cur % 2 = 1
        · have hb : (iterShortcut k x₀ % 2 == 1) = true := by simp [cur, hodd]
          simp [ones, hb, hodd]
        · have hb : (iterShortcut k x₀ % 2 == 1) = false := by
            simp [cur, Nat.mod_two_ne_one.mp hodd]
          simp [ones, hb, hodd]
      have hlt : 2 ^ (k + 1) < 3 ^ (if cur % 2 = 1 then ones + 1 else ones) := by
        rw [← hones_succ]
        exact hstrict (k + 1) (by omega) (by omega)
      simp only [hlt, ↓reduceIte]
      have ih := strictBallotScanGo_eq_true_of_isStrictBallotWord rem (k + 1) x₀
        (fun t ht1 htt => hstrict t ht1 (by omega))
      have hstep_eq : shortcutStep cur = iterShortcut (k + 1) x₀ := by
        rw [iterShortcut_succ_right]
      rwa [hstep_eq, ← hones_succ]

private lemma strictBallotScanGo_sixtythree_lt_thirtytwo_false :
    ∀ x₀ ∈ Finset.range 32,
      strictBallotScanGo 63 1 x₀ 0 = false := by
  decide

lemma isBallotCongruenceWitness_mono_len {L₁ L₂ x₀ : ℕ} (hL : L₁ ≤ L₂)
    (hw : IsBallotCongruenceWitness L₂ x₀) :
    IsBallotCongruenceWitness L₁ x₀ := by
  rw [isBallotCongruenceWitness_iff_isStrictBallotWord] at hw ⊢
  intro t ht1 htL1
  exact hw t ht1 (le_trans htL1 hL)

private lemma iterMinusShortcut_one (t : ℕ) : iterMinusShortcut t 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [iterMinusShortcut_succ_right, ih]
      decide

private lemma isStrictBallotWord_minus_one (L : ℕ) :
    IsStrictBallotWord L (fun k => (iterMinusShortcut k 1 % 2 == 1)) := by
  have hones : ∀ t : ℕ, onesTotal t (fun k => (iterMinusShortcut k 1 % 2 == 1)) = t := by
    intro t
    induction t with
    | zero => simp [onesTotal]
    | succ k ih =>
        rw [onesTotal_succ, iterMinusShortcut_one]
        simp [ih]
  intro t ht1 _htL
  rw [hones t]
  exact Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)

/-- Low-height `[0, 32)` shell `k = 0` separation: for all `B ≥ 3`, `[0, 32)` contains zero
`3x + 1` strict-ballot congruence witnesses at `L = 21 * B`, whereas for all `B ≥ 1`, `[0, 32)`
contains at least three `3x - 1` witnesses (`{1, 5, 17}`). -/
theorem low_shell_thirtytwo_sign_asymmetry_separation :
    (∀ B : ℕ, 3 ≤ B → ballotWitnessFinset 0 32 (21 * B) = ∅) ∧
      (∀ B : ℕ, 1 ≤ B → 3 ≤ (minusBallotWitnessFinset 0 32 (21 * B)).card) := by
  refine ⟨fun B hB => ?_, fun B _hB => ?_⟩
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro x₀ hx₀
    rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hx₀
    have hw63 := isBallotCongruenceWitness_mono_len (by omega : 63 ≤ 21 * B) hx₀.2
    rw [isBallotCongruenceWitness_iff_isStrictBallotWord] at hw63
    have htrue : strictBallotScanGo 63 1 x₀ 0 = true := by
      simpa [iterShortcut, onesTotal] using
        strictBallotScanGo_eq_true_of_isStrictBallotWord 63 0 x₀ (fun t ht1 htt => hw63 t ht1 htt)
    have hfalse : strictBallotScanGo 63 1 x₀ 0 = false :=
      strictBallotScanGo_sixtythree_lt_thirtytwo_false x₀ (Finset.mem_range.mpr hx₀.1.2)
    rw [htrue] at hfalse
    cases hfalse
  · have hsub : ({1, 5, 17} : Finset ℕ) ⊆ minusBallotWitnessFinset 0 32 (21 * B) := by
      intro x₀ hx₀
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀
      rw [minusBallotWitnessFinset, Finset.mem_filter, Finset.mem_Ico,
        isMinusBallotCongruenceWitness_iff_isStrictBallotWord]
      rcases hx₀ with rfl | rfl | rfl
      · exact ⟨⟨by decide, by decide⟩, by decide, isStrictBallotWord_minus_one (21 * B)⟩
      · exact ⟨⟨by decide, by decide⟩, by decide,
          forward_min_minus_isStrictBallotWord (by decide) five_le_iterMinusShortcut_five (21 * B)⟩
      · exact ⟨⟨by decide, by decide⟩, by decide,
          forward_min_minus_isStrictBallotWord (by decide) seventeen_le_iterMinusShortcut_seventeen (21 * B)⟩
    have h3 : ({1, 5, 17} : Finset ℕ).card = 3 := by decide
    have hle := Finset.card_le_card hsub
    rw [h3] at hle
    exact hle

/-- Unconditional `O(N^(19/20))` power-saving Garner-Terras-Lagarias linear-horizon stopping-time
equality (`σ(x₀) = χ(x₀) ≤ 21 * B`): holds for every `B ≥ B_GT` outside `ballotWitnessFinset`,
and cumulative exceptions across `[2, N)` satisfy `≤ C_GT * N^(19/20)` (natural density `0`). -/
theorem garner_terras_linear_horizon_power_saving_and_density_zero :
    (∃ B_GT : ℕ, ∀ B x₀ : ℕ, B_GT ≤ B → 2 ^ B ≤ x₀ → x₀ < 2 ^ (B + 1) →
      x₀ ∉ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B) →
      ∃ t₀ : ℕ, t₀ ≤ 21 * B ∧ HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀) ∧
    (∃ C_GT : ℝ, 0 < C_GT ∧
      (∀ N : ℕ, 2 ≤ N → ((garnerTerrasLinearExceptions N).card : ℝ) ≤ C_GT * (N : ℝ) ^ (19 / 20 : ℝ)) ∧
      Filter.Tendsto (fun N : ℕ => ((garnerTerrasLinearExceptions N).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0)) := by
  obtain ⟨C₉, hC9_pos, hwu_eq⟩ := wu_kappa9_coeffStoppingTime_equality
  obtain ⟨B_lin, hlin⟩ := exists_linear_horizon_below_wu_threshold hC9_pos
  have hshell_gt : ∀ B x₀ : ℕ, max 2 B_lin ≤ B → 2 ^ B ≤ x₀ → x₀ < 2 ^ (B + 1) →
      ¬ IsBallotCongruenceWitness (21 * B) x₀ →
      ∃ t₀ : ℕ, t₀ ≤ 21 * B ∧ HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀ := by
    intro B x₀ hB hxlo _hxhi hnot
    obtain ⟨t₀, ht₀_le, hcoeff⟩ := hasCoeffStoppingTimeAt_of_not_isBallotCongruenceWitness hnot
    have h4 : 4 ≤ 2 ^ B := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (le_trans (le_max_left _ _) hB)
    have hx3 : 3 ≤ x₀ := by omega
    have hlin_B := (hlin B (le_trans (le_max_right _ _) hB)).2
    have ht_pow_le : (t₀ : ℝ) ^ (10 : ℕ) ≤ ((21 * B : ℕ) : ℝ) ^ (10 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht₀_le) 10
    have h2B_le : (2 ^ B : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast hxlo
    have hwu_t0 : C₉ * (t₀ : ℝ) ^ (10 : ℕ) < 3 * (x₀ : ℝ) := by
      calc
        C₉ * (t₀ : ℝ) ^ (10 : ℕ) ≤ C₉ * ((21 * B : ℕ) : ℝ) ^ (10 : ℕ) :=
          mul_le_mul_of_nonneg_left ht_pow_le hC9_pos.le
        _ < 3 * (2 ^ B : ℝ) := hlin_B
        _ ≤ 3 * (x₀ : ℝ) := by linarith
    exact ⟨t₀, ht₀_le, hwu_eq hx3 hcoeff hwu_t0, hcoeff⟩
  refine ⟨⟨max 2 B_lin, fun B x₀ hB hxlo hxhi hnot_mem => ?_⟩, ?_⟩
  · apply hshell_gt B x₀ hB hxlo hxhi
    intro hw
    apply hnot_mem
    rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hxlo, hxhi⟩, hw⟩
  · obtain ⟨hw_bd, hw_tend⟩ := wall1_linear_horizon_power_saving_and_density_zero
    let X_box := max 4 (2 ^ max 2 B_lin)
    let C₀ : ℝ := (2 : ℝ) ^ (19 / 20 : ℝ) / ((2 : ℝ) ^ (19 / 20 : ℝ) - 1)
    let C_GT : ℝ := (X_box : ℝ) + C₀
    have hq_gt1 : (1 : ℝ) < (2 : ℝ) ^ (19 / 20 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    have hC0_pos : 0 < C₀ := div_pos (by positivity) (by linarith)
    have hX_pos : (0 : ℝ) < (X_box : ℝ) := by exact_mod_cast (by omega : 0 < X_box)
    have hCGT_pos : 0 < C_GT := by linarith
    have hsub : ∀ N : ℕ, garnerTerrasLinearExceptions N ⊆
        Finset.Ico 2 X_box ∪ wall1LinearHorizonSurvivors N := by
      intro N x₀ hx₀
      rw [garnerTerrasLinearExceptions, Finset.mem_filter, Finset.mem_Ico] at hx₀
      rcases hx₀ with ⟨⟨hx2, hxN⟩, hno_gt⟩
      by_cases hsmall : x₀ < X_box
      · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hx2, hsmall⟩)
      · have hx_ge : X_box ≤ x₀ := not_lt.mp hsmall
        have hx_pos : 0 < x₀ := by omega
        let b := Nat.log 2 x₀
        have hb_ge : max 2 B_lin ≤ b :=
          Nat.le_log_of_pow_le (by decide) (le_trans (le_max_right _ _) hx_ge)
        have hlo : 2 ^ b ≤ x₀ := Nat.pow_log_le_self 2 (by omega)
        have hhi : x₀ < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) x₀
        have hw : IsBallotCongruenceWitness (21 * b) x₀ := by
          by_contra hnot_w
          exact hno_gt (hshell_gt b x₀ hb_ge hlo hhi hnot_w)
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hx2, hxN⟩, hw⟩)
    have hcard_le : ∀ N : ℕ, 2 ≤ N →
        ((garnerTerrasLinearExceptions N).card : ℝ) ≤ C_GT * (N : ℝ) ^ (19 / 20 : ℝ) := by
      intro N hN
      have hcard_nat : (garnerTerrasLinearExceptions N).card ≤
          X_box + (wall1LinearHorizonSurvivors N).card := by
        have h1 := Finset.card_le_card (hsub N)
        have h2 := Finset.card_union_le (Finset.Ico 2 X_box) (wall1LinearHorizonSurvivors N)
        have hico : (Finset.Ico 2 X_box).card ≤ X_box := by
          rw [Nat.card_Ico]; omega
        omega
      have hcard_real : ((garnerTerrasLinearExceptions N).card : ℝ) ≤
          (X_box : ℝ) + ((wall1LinearHorizonSurvivors N).card : ℝ) := by
        exact_mod_cast hcard_nat
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hN_rpow : (1 : ℝ) ≤ (N : ℝ) ^ (19 / 20 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      have hX_mul : (X_box : ℝ) ≤ (X_box : ℝ) * (N : ℝ) ^ (19 / 20 : ℝ) := by nlinarith
      have hwN := hw_bd N hN
      calc
        ((garnerTerrasLinearExceptions N).card : ℝ)
            ≤ (X_box : ℝ) + ((wall1LinearHorizonSurvivors N).card : ℝ) := hcard_real
        _ ≤ (X_box : ℝ) * (N : ℝ) ^ (19 / 20 : ℝ) + C₀ * (N : ℝ) ^ (19 / 20 : ℝ) := by linarith
        _ = C_GT * (N : ℝ) ^ (19 / 20 : ℝ) := by dsimp [C_GT]; ring
    refine ⟨C_GT, hCGT_pos, hcard_le, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (C_GT / ε)
    refine ⟨max 2 (M ^ 20), fun N hN => ?_⟩
    have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
    have hNM : M ^ 20 ≤ N := le_trans (le_max_right _ _) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hM_pos : 0 < M := by
      by_contra h0
      have hM0 : (M : ℝ) = 0 := by exact_mod_cast (by omega : M = 0)
      rw [hM0] at hM
      have hpos : 0 < C_GT / ε := by positivity
      linarith
    have hM_rpow : (M : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
      have hM20 : ((M : ℝ) ^ (20 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hNM
      have h1 := Real.rpow_le_rpow (by positivity) hM20 (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_natCast (M : ℝ) 20, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have hinv_le : (N : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / (M : ℝ) := by
      rw [Real.rpow_neg hN_pos.le]
      exact (inv_anti₀ (by exact_mod_cast hM_pos) hM_rpow).trans_eq (one_div (M : ℝ)).symm
    have hbd := hcard_le N hN2
    have hratio_le : ((garnerTerrasLinearExceptions N).card : ℝ) / (N : ℝ) ≤ C_GT / (M : ℝ) := by
      calc
        ((garnerTerrasLinearExceptions N).card : ℝ) / (N : ℝ)
            ≤ (C_GT * (N : ℝ) ^ (19 / 20 : ℝ)) / (N : ℝ) :=
              div_le_div_of_nonneg_right hbd hN_pos.le
        _ = C_GT * ((N : ℝ) ^ (19 / 20 : ℝ) * (N : ℝ) ^ (-1 : ℝ)) := by
              rw [div_eq_mul_inv, Real.rpow_neg hN_pos.le, Real.rpow_one]; ring
        _ = C_GT * (N : ℝ) ^ (-(1 / 20 : ℝ)) := by
              rw [← Real.rpow_add hN_pos]; congr 2; ring
        _ ≤ C_GT * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left hinv_le hCGT_pos.le
        _ = C_GT / (M : ℝ) := by ring
    have hlt_eps : C_GT / (M : ℝ) < ε := by
      rw [div_lt_iff₀ (by exact_mod_cast hM_pos)]
      have h1 := mul_lt_mul_of_pos_right hM hε
      rwa [div_mul_cancel₀ _ hε.ne', mul_comm] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt hratio_le hlt_eps

/-- **Principal Declaration `#569` (Garner-Terras-Lagarias Power-Saving Stopping Time & Sign Duality):**
Zero-premise unconditional proof establishing:
1. Directional stopping-time duality: `3x + 1` obeys `χ₊(x₀) ≤ σ₊(x₀)` with strict ascent before
   `χ₊(x₀)`, whereas finite `3x - 1` coefficient exit `χ₋(x₀)` unconditionally forces a true drop
   `σ₋(x₀) ≤ χ₋(x₀)`.
2. Exact carry-sandwich exit-step gap and unconditional Wu `κ = 9` stopping-time equality
   (`C₉ * t₀^10 < 3 * x₀ → HasStoppingTimeAt t₀ x₀`).
3. Low-height `[0, 32)` shell `k = 0` separation (`ballotWitnessFinset 0 32 (21 * B) = ∅` for `B ≥ 3`
   versus `3 ≤ (minusBallotWitnessFinset 0 32 (21 * B)).card` for `B ≥ 1`).
4. Shell-wise `σ(x₀) = χ(x₀) ≤ 21 * B` outside `ballotWitnessFinset` (`B ≥ B_GT`) and unconditional
   `O(N^(19/20))` power-saving bound on `garnerTerrasLinearExceptions N` (natural density `0`). -/
theorem garner_terras_stopping_time_power_saving_and_sign_duality :
    (∀ t₀ x₀ : ℕ, 1 ≤ x₀ → HasCoeffStoppingTimeAt t₀ x₀ →
      (∀ k : ℕ, 1 ≤ k → k < t₀ → x₀ < iterShortcut k x₀) ∧
        (∀ t₁ : ℕ, HasStoppingTimeAt t₁ x₀ → t₀ ≤ t₁)) ∧
    (∀ t₀ x₀ : ℕ, 2 ≤ x₀ → HasMinusCoeffStoppingTimeAt t₀ x₀ →
      iterMinusShortcut t₀ x₀ < x₀ ∧ ∃ t₁ : ℕ, t₁ ≤ t₀ ∧ HasMinusStoppingTimeAt t₁ x₀) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ {t₀ x₀ : ℕ}, 3 ≤ x₀ → HasCoeffStoppingTimeAt t₀ x₀ →
        C₉ * (t₀ : ℝ) ^ (10 : ℕ) < 3 * (x₀ : ℝ) →
        HasStoppingTimeAt t₀ x₀) ∧
    ((∀ B : ℕ, 3 ≤ B → ballotWitnessFinset 0 32 (21 * B) = ∅) ∧
      (∀ B : ℕ, 1 ≤ B → 3 ≤ (minusBallotWitnessFinset 0 32 (21 * B)).card)) ∧
    ((∃ B_GT : ℕ, ∀ B x₀ : ℕ, B_GT ≤ B → 2 ^ B ≤ x₀ → x₀ < 2 ^ (B + 1) →
        x₀ ∉ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B) →
        ∃ t₀ : ℕ, t₀ ≤ 21 * B ∧ HasStoppingTimeAt t₀ x₀ ∧ HasCoeffStoppingTimeAt t₀ x₀) ∧
      (∃ C_GT : ℝ, 0 < C_GT ∧
        (∀ N : ℕ, 2 ≤ N → ((garnerTerrasLinearExceptions N).card : ℝ) ≤ C_GT * (N : ℝ) ^ (19 / 20 : ℝ)) ∧
        Filter.Tendsto (fun N : ℕ => ((garnerTerrasLinearExceptions N).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds 0))) :=
  ⟨fun _t₀ _x₀ => coeffStoppingTime_no_premature_drop,
   fun _t₀ _x₀ => minusCoeffStoppingTime_forces_drop,
   wu_kappa9_coeffStoppingTime_equality,
   low_shell_thirtytwo_sign_asymmetry_separation,
   garner_terras_linear_horizon_power_saving_and_density_zero⟩

end CollatzAnalytic.GarnerTerrasStoppingTimeCore

-- APAF Bioinformatics | GarnerTerrasStoppingTimeCore.lean | Approved | 2026-12-18
