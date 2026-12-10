/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoLogWuPadeKappa9
import CollatzAnalytic.UnboundedValleySurplusAndExpLock

/-!
# Universal Tier-3A (`O(S^10)`) & Tier-3C (`2^(K/11)`) Upgrades via Unconditional `κ = 9`

Directly applies `linear_form_two_log_kappa9_unconditional` (`HasTwoLogMeasure 9 C₉`) from
`CollatzAnalytic.TwoLogWuPadeKappa9` to sharpen both universal frontiers without sub-entropy
subclass carving (`Patterns #11-#13`):

1. **`shortcut_cycle_kappa9_unconditional_min_cap`:**
   For every minimum-shifted positive `iterShortcut` cycle `(S, x_min)`,
   `(x_min : ℝ) ≤ (C₉ / 3) * (S : ℝ) ^ (10 : ℝ)` (tightening `O(S^14)` to `O(S^10)`), paired with
   an explicit `> 2^27` scale sanity witness (`S = 2^28`).
2. **`exponential_horizon_strict_valley_ballot_lock_kappa9`:**
   Extends Campaign 19's exponential-horizon strict forever-valley ballot lock from
   `1 ≤ t ≤ 2 ^ (K / 15)` to `1 ≤ t ≤ 2 ^ (K / 11)`:
   `2 ^ t < 3 ^ onesTotal t (fun k => iterShortcut k y₀ % 2 == 1)` for all `K ≥ K₀ ≥ 11` and all
   strict forever-valley seeds `y₀ ∈ [2^K, 2^(K+1))`.
-/

namespace CollatzAnalytic.Kappa9CycleAndValleyUpgrades

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.SubExponentialSqrtValleySparsity

/-- **Principal Declaration 3 (`shortcut_cycle_kappa9_unconditional_min_cap`):**
Unconditional `κ = 9` (`O(S^10)`) ceiling on the minimum element `x_min` of any positive
periodic `iterShortcut` Collatz cycle of period `S`, paired with an explicit `> 2^27` scale
witness. -/
theorem shortcut_cycle_kappa9_unconditional_min_cap :
    (∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ S x_min : ℕ, 1 ≤ S → 1 ≤ x_min →
        iterShortcut S x_min = x_min →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        (x_min : ℝ) ≤ (C₉ / 3) * (S : ℝ) ^ (10 : ℝ)) ∧
    (∃ S : ℕ, 2 ^ 27 < S ∧ (S : ℝ) ^ (10 : ℝ) < (S : ℝ) ^ (14 : ℝ)) := by
  rcases linear_form_two_log_kappa9_unconditional with ⟨C₉, h9⟩
  refine ⟨⟨C₉, h9.2.1, fun S x_min hS hx1 hcyc hmin => ?_⟩, 2 ^ 28, by decide, ?_⟩
  · simpa [show (9 : ℝ) + 1 = 10 by norm_num] using
      shortcut_cycle_kappa13_and_parametric_min_cap.1 9 C₉ h9 S x_min hS hx1 hcyc hmin
  · have hS1 : (1 : ℝ) < ((2 ^ 28 : ℕ) : ℝ) := by norm_num
    exact Real.rpow_lt_rpow_of_exponent_lt hS1 (by norm_num : (10 : ℝ) < 14)

/-- **Principal Declaration 4 (`exponential_horizon_strict_valley_ballot_lock_kappa9`):**
Upgrades the exponential-horizon strict forever-valley ballot lock from `t ≤ 2 ^ (K / 15)` to
`1 ≤ t ≤ 2 ^ (K / 11)` for every shell `K ≥ K₀ ≥ 11` via unconditional `κ = 9`. -/
theorem exponential_horizon_strict_valley_ballot_lock_kappa9 :
    ∃ K₀ : ℕ, 11 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      ∀ y₀ : ℕ, 2 ^ K ≤ y₀ → y₀ < 2 ^ (K + 1) → IsStrictForeverValley y₀ →
        ∀ t : ℕ, 1 ≤ t → t ≤ 2 ^ (K / 11) →
          2 ^ t < 3 ^ onesTotal t (fun k => iterShortcut k y₀ % 2 == 1) := by
  rcases linear_form_two_log_kappa9_unconditional with ⟨C₉, h9⟩
  have hC9_pos : 0 < C₉ := h9.2.1
  have h9_meas := h9.2.2
  let K₀ : ℕ := 11 * (Nat.log 2 (Nat.ceil C₉ + 2) + 1)
  have hK₀11 : 11 ≤ K₀ := by dsimp [K₀]; omega
  refine ⟨K₀, hK₀11, fun K hK y₀ hlo _hhi hval t ht1 ht_exp => ?_⟩
  have hy_ge1 : 1 ≤ y₀ := le_trans (Nat.one_le_pow K 2 (by decide)) hlo
  rcases lt_or_ge t 3 with ht_lt3 | ht3
  · have hmod4 := (unbounded_orbit_tends_to_atTop_and_valley_mod4.2 y₀ hy_ge1 hval).2.1
    have h0 : iterShortcut 0 y₀ % 2 = 1 := by simp [iterShortcut]; omega
    have h1 : iterShortcut 1 y₀ = (3 * y₀ + 1) / 2 := by
      simp [iterShortcut, shortcutStep, show y₀ % 2 ≠ 0 by omega]
    have h1mod : iterShortcut 1 y₀ % 2 = 1 := by omega
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · have ho1 : onesTotal 1 (fun k => iterShortcut k y₀ % 2 == 1) = 1 := by
        rw [onesTotal, Finset.range_one, Finset.filter_singleton]; simp [h0]
      rw [ho1]; decide
    · have ho2 : onesTotal 2 (fun k => iterShortcut k y₀ % 2 == 1) = 2 := by
        rw [onesTotal, show Finset.range 2 = {0, 1} by rfl, Finset.filter_insert, Finset.filter_singleton]
        simp [h0, h1mod]
      rw [ho2]; decide
  · by_contra hnot
    have hle32 : 3 ^ onesTotal t (fun k => iterShortcut k y₀ % 2 == 1) ≤ 2 ^ t := Nat.not_lt.mp hnot
    let w : ℕ → Bool := fun k => iterShortcut k y₀ % 2 == 1
    let A : ℕ := onesTotal t w
    have hA_le_t : A ≤ t := by
      unfold A onesTotal; exact le_trans (Finset.card_filter_le _ _) (by simp)
    have hnondrop : ∀ s ≤ t, 2 ^ K ≤ iterShortcut s y₀ := fun s _ => by
      cases s with
      | zero => exact hlo
      | succ m => exact le_trans hlo (Nat.le_of_lt (hval (m + 1) (by omega)))
    have hprod := valley_growth_floor_bound (2 ^ K) t y₀ (Nat.one_le_pow K 2 (by decide)) hnondrop
    push_cast at hprod
    have hy_pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast hy_ge1
    set u : ℝ := 1 / (3 * (2 : ℝ) ^ K)
    have hu_nonneg : 0 ≤ u := by positivity
    have h2t_lt : (2 : ℝ) ^ t < (3 : ℝ) ^ A * (1 + u) ^ A := by
      have hlt_mul := mul_lt_mul_of_pos_left
        (by exact_mod_cast hval t (by omega) : (y₀ : ℝ) < (iterShortcut t y₀ : ℝ))
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)
      have hlt_rew : (2 : ℝ) ^ t * (y₀ : ℝ) < ((3 : ℝ) ^ A * (1 + u) ^ A) * (y₀ : ℝ) := by
        have := lt_of_lt_of_le hlt_mul hprod; dsimp [u]; linarith
      exact lt_of_mul_lt_mul_right hlt_rew hy_pos.le
    have hpow_exp : (1 + u) ^ A ≤ Real.exp ((A : ℝ) * u) := by
      calc (1 + u) ^ A ≤ (Real.exp u) ^ A := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp u]) A
        _ = Real.exp ((A : ℝ) * u) := (Real.exp_nat_mul u A).symm
    have h3A_pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
    have hdiv_lt : (2 : ℝ) ^ t / (3 : ℝ) ^ A < Real.exp ((A : ℝ) * u) := by
      rw [div_lt_iff₀ h3A_pos, mul_comm (Real.exp _) ((3 : ℝ) ^ A)]
      exact lt_of_lt_of_le h2t_lt (mul_le_mul_of_nonneg_left hpow_exp h3A_pos.le)
    have hne32 : 3 ^ A ≠ 2 ^ t := by
      intro heq
      have h2 : 2 ^ t % 2 = 0 := by
        rcases t with _ | t'
        · omega
        · rw [pow_succ]; simp
      have h3 : 3 ^ A % 2 = 1 := by
        clear heq h2t_lt hdiv_lt hprod hnot hle32
        induction A with
        | zero => simp
        | succ n ih => rw [pow_succ]; omega
      have hm := congrArg (· % 2) heq; omega
    have hlt32 : (3 : ℝ) ^ A < (2 : ℝ) ^ t := by exact_mod_cast lt_of_le_of_ne hle32 hne32
    have hdiff_pos : 0 < (t : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
      have hl := Real.log_lt_log h3A_pos hlt32; rw [Real.log_pow, Real.log_pow] at hl; linarith
    have hdiff_lt_Au : (t : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 < (A : ℝ) * u := by
      have hl := Real.log_lt_log (div_pos (by positivity) h3A_pos) hdiv_lt
      rwa [Real.log_div (by positivity) h3A_pos.ne', Real.log_pow, Real.log_pow, Real.log_exp] at hl
    have hm := h9_meas t A (by omega) hA_le_t
    rw [abs_of_pos hdiff_pos] at hm
    have hq_exp : t ^ 10 * 2 ^ (K / 11) ≤ 2 ^ K := by
      calc t ^ 10 * 2 ^ (K / 11) ≤ (2 ^ (K / 11)) ^ 10 * 2 ^ (K / 11) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht_exp 10)
        _ = 2 ^ (11 * (K / 11)) := by rw [← pow_mul, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 * (K / 11) ≤ K)
    have hC9_lt : C₉ + 1 < (2 : ℝ) ^ (K / 11) := by
      have hlog_le : Nat.log 2 (Nat.ceil C₉ + 2) + 1 ≤ K / 11 := by dsimp [K₀] at hK; omega
      have h1 : (Nat.ceil C₉ + 2 : ℝ) ≤ (2 : ℝ) ^ (K / 11) := by
        exact_mod_cast le_trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.ceil C₉ + 2)).le
          (Nat.pow_le_pow_right (by decide : 0 < 2) hlog_le)
      linarith [Nat.le_ceil C₉]
    have ht10_r : (t : ℝ) ^ 10 * (2 : ℝ) ^ (K / 11) ≤ (2 : ℝ) ^ K := by exact_mod_cast hq_exp
    have hAt : (A : ℝ) ≤ (t : ℝ) := by exact_mod_cast hA_le_t
    have hcontr1 : 1 < C₉ * ((t : ℝ) ^ 10 / (3 * (2 : ℝ) ^ K)) := by
      have hAu : (A : ℝ) * u ≤ (t : ℝ) / (3 * (2 : ℝ) ^ K) := by
        dsimp [u]; calc (A : ℝ) * (1 / (3 * (2 : ℝ) ^ K)) ≤ (t : ℝ) * (1 / (3 * (2 : ℝ) ^ K)) :=
            mul_le_mul_of_nonneg_right hAt (by positivity)
          _ = (t : ℝ) / (3 * (2 : ℝ) ^ K) := by ring
      have hmul := mul_lt_mul_of_pos_right (lt_of_lt_of_le hdiff_lt_Au hAu)
        (mul_pos hC9_pos (by positivity : (0 : ℝ) < (t : ℝ) ^ 9))
      have hrew : ((t : ℝ) / (3 * (2 : ℝ) ^ K)) * (C₉ * (t : ℝ) ^ 9) =
          C₉ * ((t : ℝ) ^ 10 / (3 * (2 : ℝ) ^ K)) := by ring
      rw [hrew] at hmul; exact lt_of_le_of_lt (by simpa using hm) hmul
    have hcontr2 : C₉ * ((t : ℝ) ^ 10 / (3 * (2 : ℝ) ^ K)) < 1 := by
      have hdiv_le : (t : ℝ) ^ 10 / (3 * (2 : ℝ) ^ K) ≤ 1 / (2 : ℝ) ^ (K / 11) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ K by positivity]
      calc C₉ * ((t : ℝ) ^ 10 / (3 * (2 : ℝ) ^ K))
          ≤ C₉ * (1 / (2 : ℝ) ^ (K / 11)) := mul_le_mul_of_nonneg_left hdiv_le hC9_pos.le
        _ < C₉ * (1 / (C₉ + 1)) :=
            mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt (by positivity) hC9_lt) hC9_pos
        _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith

end CollatzAnalytic.Kappa9CycleAndValleyUpgrades

/- APAF Bioinformatics | Kappa9CycleAndValleyUpgrades.lean | Approved | 2026-12-10 -/
