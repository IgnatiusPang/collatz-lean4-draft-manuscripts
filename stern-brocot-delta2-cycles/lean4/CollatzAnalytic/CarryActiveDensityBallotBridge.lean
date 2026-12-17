/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CarryFuelDissipationCore
import CollatzAnalytic.UnifiedBallotConeCollatzReductionCore

/-!
# Carry-Active Linear Density Floor & Extinction Reduction (`#560`–`#561`, `#563`)

Proves the unconditional `1 / 3` carry-active step density lower bound along every forward-minimum
Collatz trajectory (`#560`), packages its asymptotic density-drop extinction reduction (`#561`), and
certifies exact sharpness on the `3x - 1` foil (`#563`):

1. **Even-Step vs. Carry-Active Bit-Length Accounting (`forward_min_bitLength_even_carryActive_bound`):**
   Every even shortcut step drops `Nat.log 2` by exactly `1`, whereas odd fibbinary steps never
   increase `Nat.log 2` (`forward_min_bitLength_step_le_of_not_carryActive`) and odd carry-active
   steps increase `Nat.log 2` by at most `1`. Consequently along any forward-minimum orbit `x₀ ≥ 2`,
   the count of even steps is bounded by the count of carry-active steps.
2. **Odd Fibbinary Successor Congruence (`odd_fibbinary_shortcutStep_even`):**
   Every odd fibbinary integer satisfies `y % 4 = 1`, so `shortcutStep y` is always even.
   Hence `oddFibbinaryCard ≤ evenCard + 1`.
3. **Unconditional `1/3` Carry-Active Density Floor (`#560`):**
   For every forward minimum `x₀ ≥ 2` and every horizon `L : ℕ`,
   `L ≤ 3 * carryActiveCard x₀ L + 1`.
4. **Unconditional Carry-Active Density Extinction Reduction (`#561`):**
   If above some threshold `X₀ : ℕ` every orbit `x₀ ≥ X₀` violates the `1/3` carry-active floor at
   some horizon `L`, then no `iterShortcut` orbit diverges, no nontrivial cycle has `max 2 X₀ ≤ x_min`,
   and (paired with a finite box check `< X₀`) every positive integer reaches `1`.
5. **Foil `3x - 1` `1/3` Density Floor & `x₀ = 5` Cycle Sharpness (`#563`):**
   Along every `3x - 1` forward minimum `x₀ ≥ 2`, the identical `1/3` carry-active density floor holds
   because odd fibbinary `y ≥ 5` maps directly to a carry-active `shortcutMinusStep y ∈ [3·2^k, 4·2^k)`
   instead of an even step, and the positive cycle `5 → 7 → 10 → 5` saturates exact `1/3` density
   forever (`∀ k, carryActiveCard 5 (3 * k) = k`).
-/

namespace CollatzAnalytic.CarryActiveDensityBallotBridge

open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.CarryRippleFiltrationCore
open CollatzAnalytic.CarryFuelDissipationCore
open CollatzAnalytic.UnifiedBallotConeCollatzReductionCore

/-- Odd fibbinary predicate (`y` odd with zero adjacent `11` pairs). -/
def IsOddFibbinary (y : ℕ) : Prop :=
  y % 2 = 1 ∧ (y &&& (y / 2)) = 0

instance : DecidablePred IsOddFibbinary := fun y =>
  inferInstanceAs (Decidable (y % 2 = 1 ∧ (y &&& (y / 2)) = 0))

lemma nat_log2_div_two_add_one {y : ℕ} (hy : 2 ≤ y) :
    Nat.log 2 (y / 2) + 1 = Nat.log 2 y := by
  have hy0 : y ≠ 0 := by omega
  have hdiv0 : y / 2 ≠ 0 := by omega
  have h1 : Nat.log 2 (y / 2) + 1 ≤ Nat.log 2 y := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    have hp : 2 ^ Nat.log 2 (y / 2) ≤ y / 2 := Nat.pow_log_le_self 2 hdiv0
    rw [pow_succ']
    omega
  have h2 : Nat.log 2 y < Nat.log 2 (y / 2) + 2 := by
    apply Nat.log_lt_of_lt_pow hy0
    have hlt : y / 2 < 2 ^ (Nat.log 2 (y / 2) + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (y / 2)
    have hpow : 2 ^ (Nat.log 2 (y / 2) + 2) = 2 * 2 ^ (Nat.log 2 (y / 2) + 1) := by
      rw [pow_succ']
    omega
  omega

/-- Every odd fibbinary number (`y` odd and `(y &&& (y / 2)) = 0`) satisfies `y % 4 = 1`. -/
theorem odd_fibbinary_mod_four_eq_one {y : ℕ} (hodd : y % 2 = 1)
    (hfib : (y &&& (y / 2)) = 0) : y % 4 = 1 := by
  by_contra hne
  have h3 : y % 4 = 3 := by omega
  have hb0 : y.testBit 0 = true := by
    simp [Nat.testBit_zero, hodd]
  have hb1 : (y / 2).testBit 0 = true := by
    simp [Nat.testBit_zero]
    omega
  have hand_bit : (y &&& (y / 2)).testBit 0 = true := by
    rw [Nat.testBit_and, hb0, hb1]
    rfl
  rw [hfib] at hand_bit
  simp at hand_bit

/-- Every odd fibbinary number steps to an even integer in one shortcut step. -/
theorem odd_fibbinary_shortcutStep_even {y : ℕ} (hodd : y % 2 = 1)
    (hfib : (y &&& (y / 2)) = 0) : shortcutStep y % 2 = 0 := by
  have hmod4 : y % 4 = 1 := odd_fibbinary_mod_four_eq_one hodd hfib
  unfold shortcutStep
  split_ifs <;> omega

/-- Bit-length + even-step accounting along a forward minimum orbit `x₀ ≥ 2`. -/
theorem forward_min_bitLength_even_carryActive_bound {x₀ : ℕ} (hx₀ : 2 ≤ x₀)
    (hmin : ∀ t : ℕ, x₀ ≤ iterShortcut t x₀) (L : ℕ) :
    Nat.log 2 (iterShortcut L x₀) +
        ((Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 0)).card ≤
      Nat.log 2 x₀ +
        ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card := by
  induction L with
  | zero => simp [iterShortcut]
  | succ L ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    set y := iterShortcut L x₀
    have hy2 : 2 ≤ y := le_trans hx₀ (hmin L)
    by_cases heven : y % 2 = 0
    · have hnot_act : ¬ IsCarryActive y := fun h => by
        have h1 : y % 2 = 1 := h.1
        omega
      have hstep_div : iterShortcut (L + 1) x₀ = y / 2 := by
        rw [iterShortcut_succ_right]
        unfold shortcutStep
        simp [y, heven]
      have hlog : Nat.log 2 (iterShortcut (L + 1) x₀) + 1 = Nat.log 2 y := by
        rw [hstep_div]
        exact nat_log2_div_two_add_one hy2
      have hnot_mem_ev : L ∉ (Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 0) := by
        simp
      simp only [y, heven, hnot_act, ↓reduceIte, Finset.card_insert_of_notMem hnot_mem_ev]
      omega
    · by_cases hact : IsCarryActive y
      · have hstep_le : Nat.log 2 (iterShortcut (L + 1) x₀) ≤ Nat.log 2 y + 1 := by
          rw [iterShortcut_succ_right]
          exact shortcutStep_bitLength_le_succ hy2
        have hnot_mem_act : L ∉ (Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀)) := by
          simp
        simp only [y, heven, hact, ↓reduceIte, Finset.card_insert_of_notMem hnot_mem_act]
        omega
      · have hstep_le : Nat.log 2 (iterShortcut (L + 1) x₀) ≤ Nat.log 2 y :=
          forward_min_bitLength_step_le_of_not_carryActive hx₀ hmin L hact
        simp only [y, heven, hact, ↓reduceIte]
        omega

/-- Along any forward minimum `x₀ ≥ 2`, even steps cannot outnumber carry-active steps. -/
theorem forward_min_even_card_le_carryActive_card {x₀ : ℕ} (hx₀ : 2 ≤ x₀)
    (hmin : ∀ t : ℕ, x₀ ≤ iterShortcut t x₀) (L : ℕ) :
    ((Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 0)).card ≤
      ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card := by
  have hlog_ge : Nat.log 2 x₀ ≤ Nat.log 2 (iterShortcut L x₀) := Nat.log_mono_right (hmin L)
  have hbound := forward_min_bitLength_even_carryActive_bound hx₀ hmin L
  omega

private lemma odd_fibbinary_card_le_even_card_add_one (x₀ L : ℕ) :
    ((Finset.range L).filter (fun t => IsOddFibbinary (iterShortcut t x₀))).card ≤
      ((Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 0)).card + 1 := by
  have hinj :
      ((Finset.range (L - 1)).filter (fun t => IsOddFibbinary (iterShortcut t x₀))).card ≤
        ((Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 0)).card := by
    refine Finset.card_le_card_of_injOn (fun t => t + 1) ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht ⊢
      refine ⟨by omega, ?_⟩
      rw [iterShortcut_succ_right]
      exact odd_fibbinary_shortcutStep_even ht.2.1 ht.2.2
    · intro a _ b _ hab
      dsimp only at hab
      omega
  cases L with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one] at hinj
    conv_lhs => rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · have hnm : n ∉ (Finset.range n).filter (fun t => IsOddFibbinary (iterShortcut t x₀)) := by
        simp
      rw [Finset.card_insert_of_notMem hnm]
      omega
    · omega

private lemma step_partition_card (x₀ L : ℕ) :
    L =
      ((Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 0)).card +
        ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card +
        ((Finset.range L).filter (fun t => IsOddFibbinary (iterShortcut t x₀))).card := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert, Finset.filter_insert]
    set y := iterShortcut L x₀
    by_cases heven : y % 2 = 0
    · have hna : ¬ IsCarryActive y := fun h => by have := h.1; omega
      have hnf : ¬ IsOddFibbinary y := fun h => by have := h.1; omega
      have hnm : L ∉ (Finset.range L).filter (fun t => iterShortcut t x₀ % 2 = 0) := by simp
      simp only [y, heven, hna, hnf, ↓reduceIte, Finset.card_insert_of_notMem hnm]
      omega
    · have hodd : y % 2 = 1 := by omega
      by_cases hact : IsCarryActive y
      · have hnf : ¬ IsOddFibbinary y := fun h => hact.2 h.2
        have hnm : L ∉ (Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀)) := by simp
        simp only [y, heven, hact, hnf, ↓reduceIte, Finset.card_insert_of_notMem hnm]
        omega
      · have hfib : IsOddFibbinary y := by
          refine ⟨hodd, ?_⟩
          by_contra hne
          exact hact ⟨hodd, hne⟩
        have hnm : L ∉ (Finset.range L).filter (fun t => IsOddFibbinary (iterShortcut t x₀)) := by simp
        simp only [y, heven, hact, hfib, ↓reduceIte, Finset.card_insert_of_notMem hnm]
        omega

/-- **Principal Declaration `#560`:** Along every forward-minimum `iterShortcut` trajectory `x₀ ≥ 2`
and every horizon `L : ℕ`, at least `(L - 1) / 3` steps are carry-active (`IsCarryActive`):
`L ≤ 3 * #{t < L | IsCarryActive (iterShortcut t x₀)} + 1`. -/
theorem forward_min_linear_third_carryActive_density {x₀ : ℕ} (hx₀ : 2 ≤ x₀)
    (hmin : ∀ t : ℕ, x₀ ≤ iterShortcut t x₀) (L : ℕ) :
    L ≤ 3 * ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card + 1 := by
  have hev := forward_min_even_card_le_carryActive_card hx₀ hmin L
  have hfib := odd_fibbinary_card_le_even_card_add_one x₀ L
  have hpart := step_partition_card x₀ L
  omega

/-- Any `x₀ ≥ max 2 X₀` whose orbit eventually drops below `1/3` carry-active density drops strictly
below `x₀` in finitely many shortcut steps. -/
theorem carryActive_density_drop_implies_finite_stopping_time_above {X₀ : ℕ}
    (hext : ∀ x₀ : ℕ, X₀ ≤ x₀ →
      ∃ L : ℕ, 3 * ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card + 1 < L)
    {x₀ : ℕ} (hx : max 2 X₀ ≤ x₀) :
    ∃ t : ℕ, iterShortcut t x₀ < x₀ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨L, hL⟩ := hext x₀ (le_trans (le_max_right 2 X₀) hx)
  have hfloor := forward_min_linear_third_carryActive_density (le_trans (le_max_left 2 X₀) hx) hnot L
  omega

/-- **Principal Declaration `#561`:** Unconditional carry-active density extinction reduction:
if above `X₀ : ℕ` every orbit `x₀ ≥ X₀` eventually falls below the `1/3` carry-active density floor
(`∃ L, 3 * carryActiveCard x₀ L + 1 < L`), then no `iterShortcut` orbit diverges, no nontrivial
cycle has `max 2 X₀ ≤ x_min`, and (with finite verification `< X₀`) every positive integer reaches `1`. -/
theorem unconditional_carryActive_density_extinction_collatz_reduction :
    ∀ X₀ : ℕ,
      (∀ x₀ : ℕ, X₀ ≤ x₀ →
        ∃ L : ℕ,
          3 * ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card + 1 < L) →
      (∀ n : ℕ, 1 ≤ n → ¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop) ∧
      (∀ S x_min : ℕ, 1 ≤ S → max 2 X₀ ≤ x_min →
        iterShortcut S x_min = x_min → (∀ t : ℕ, x_min ≤ iterShortcut t x_min) → False) ∧
      ((∀ x : ℕ, 2 ≤ x → x < X₀ → ∃ t : ℕ, iterShortcut t x < x) →
        ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, iterShortcut t n = 1) := by
  intro X₀ hext
  refine ⟨?_, ?_, ?_⟩
  · intro n _hn hdiv
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hdiv (max 2 X₀))
    classical
    let P : ℕ → Prop := fun y => ∃ t : ℕ, N ≤ t ∧ iterShortcut t n = y
    have hne : ∃ y : ℕ, P y := ⟨iterShortcut N n, N, le_rfl, rfl⟩
    let x₀ := Nat.find hne
    obtain ⟨t₀, ht₀, hx₀_eq⟩ := Nat.find_spec hne
    have hx₀_ge : max 2 X₀ ≤ x₀ := by
      dsimp only [x₀]
      rw [← hx₀_eq]
      exact hN t₀ ht₀
    have hx₀_min : ∀ t : ℕ, x₀ ≤ iterShortcut t x₀ := by
      intro t
      apply Nat.find_min' hne
      refine ⟨t₀ + t, by omega, ?_⟩
      dsimp only [x₀]
      rw [iterShortcut_add, hx₀_eq]
    obtain ⟨t₁, ht₁⟩ := carryActive_density_drop_implies_finite_stopping_time_above hext hx₀_ge
    exact absurd (hx₀_min t₁) (not_le_of_gt ht₁)
  · intro S x_min _hS hx _hcyc hmin
    obtain ⟨t, ht⟩ := carryActive_density_drop_implies_finite_stopping_time_above hext hx
    exact absurd (hmin t) (not_le_of_gt ht)
  · intro hbox n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_lt_of_le hn with rfl | hn_gt1
      · exact ⟨0, rfl⟩
      · have hdrop : ∃ t₁ : ℕ, iterShortcut t₁ n < n := by
          by_cases hlt : n < X₀
          · exact hbox n hn_gt1 hlt
          · exact carryActive_density_drop_implies_finite_stopping_time_above hext (by omega)
        obtain ⟨t₁, ht₁⟩ := hdrop
        have hm1 : 1 ≤ iterShortcut t₁ n := iterShortcut_pos hn t₁
        obtain ⟨t₂, ht₂⟩ := ih (iterShortcut t₁ n) ht₁ hm1
        refine ⟨t₁ + t₂, ?_⟩
        rw [iterShortcut_add, ht₂]

/-! ## 5. Foil `3x - 1` `1/3` Carry-Active Floor & `x₀ = 5` Cycle Sharpness (`#563`) -/

/-- Foil `3x - 1` shortcut step (`(3x - 1)/2` on odd `x`, `x/2` on even `x`). -/
def shortcutMinusStep (x : ℕ) : ℕ :=
  if x % 2 = 1 then (3 * x - 1) / 2 else x / 2

/-- `t`-fold iterate of `shortcutMinusStep`. -/
def iterMinusShortcut : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => iterMinusShortcut t (shortcutMinusStep x)

theorem iterMinusShortcut_succ_right (t x : ℕ) :
    iterMinusShortcut (t + 1) x = shortcutMinusStep (iterMinusShortcut t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => exact ih (shortcutMinusStep x)

theorem iterMinusShortcut_add (a b x : ℕ) :
    iterMinusShortcut (a + b) x = iterMinusShortcut b (iterMinusShortcut a x) := by
  induction a generalizing x with
  | zero => simp [iterMinusShortcut]
  | succ a ih =>
    rw [Nat.succ_add, iterMinusShortcut, iterMinusShortcut, ih]

private lemma three_band_and_div_two_ne_zero {z k : ℕ} (hlo : 3 * 2 ^ k ≤ z)
    (hhi : z < 4 * 2 ^ k) : (z &&& (z / 2)) ≠ 0 := by
  have hdiv1 : z / 2 ^ k = 3 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · simpa [Nat.succ_mul] using hhi
  have hdiv2 : (z / 2) / 2 ^ k = 1 := by
    rw [Nat.div_div_eq_div_mul]
    apply Nat.div_eq_of_lt_le <;> omega
  have hb1 : z.testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv1]
    decide
  have hb2 : (z / 2).testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv2]
    decide
  intro hzero
  have hand : (z &&& (z / 2)).testBit k = true := by
    rw [Nat.testBit_and, hb1, hb2]
    rfl
  rw [hzero] at hand
  simp at hand

private lemma odd_fibbinary_ge_five {y : ℕ} (hy : 2 ≤ y) (hodd : y % 2 = 1)
    (hfib : (y &&& (y / 2)) = 0) : 5 ≤ y := by
  by_contra hlt
  have hge2 : 2 ≤ y := hy
  rcases (by omega : y = 2 ∨ y = 3 ∨ y = 4) with rfl | rfl | rfl
  · omega
  · revert hfib; decide
  · omega

theorem odd_fibbinary_shortcutMinusStep_lt_two_pow_succ_log {y : ℕ} (hodd : y % 2 = 1)
    (hfib : (y &&& (y / 2)) = 0) :
    shortcutMinusStep y < 2 ^ (Nat.log 2 y + 1) := by
  have hlt : y < 2 ^ (Nat.log 2 y + 1) := Nat.lt_pow_succ_log_self (by decide) y
  have hle : shortcutStep y ≤ 2 ^ (Nat.log 2 y + 1) := fibbinary_odd_shortcutStep_le_two_pow hlt hodd hfib
  have hrel : shortcutMinusStep y + 1 = shortcutStep y := by
    unfold shortcutMinusStep shortcutStep
    split_ifs <;> omega
  omega

/-- Every odd fibbinary integer `y ≥ 2` maps under `shortcutMinusStep` into a carry-active
number in the `[3 * 2^k, 4 * 2^k)` band (where `k = Nat.log 2 y - 1`). -/
theorem odd_fibbinary_shortcutMinusStep_isCarryActive {y : ℕ} (hy : 2 ≤ y) (hodd : y % 2 = 1)
    (hfib : (y &&& (y / 2)) = 0) : IsCarryActive (shortcutMinusStep y) := by
  have hmod4 : y % 4 = 1 := odd_fibbinary_mod_four_eq_one hodd hfib
  have hsodd : shortcutMinusStep y % 2 = 1 := by
    simp only [shortcutMinusStep, hodd, ↓reduceIte]
    omega
  have hy5 : 5 ≤ y := odd_fibbinary_ge_five hy hodd hfib
  set B := Nat.log 2 y
  have hB2 : 2 ≤ B := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 2 ≤ y)
  set k := B - 1
  have hBk : B = k + 1 := by omega
  have hpowB : 2 ^ B ≤ y := Nat.pow_log_le_self 2 (by omega)
  have h2k_eq : 2 ^ B = 2 * 2 ^ k := by rw [hBk, pow_succ']
  have hy_ge : 2 * 2 ^ k + 1 ≤ y := by omega
  have hlo : 3 * 2 ^ k ≤ shortcutMinusStep y := by
    unfold shortcutMinusStep
    simp only [hodd, ↓reduceIte]
    omega
  have hlt : shortcutMinusStep y < 2 ^ (B + 1) :=
    odd_fibbinary_shortcutMinusStep_lt_two_pow_succ_log hodd hfib
  have h4k : 2 ^ (B + 1) = 4 * 2 ^ k := by
    rw [show B + 1 = k + 2 by omega, pow_add]
    ring
  have hhi : shortcutMinusStep y < 4 * 2 ^ k := by omega
  exact ⟨hsodd, three_band_and_div_two_ne_zero hlo hhi⟩

private lemma shortcutMinusStep_bitLength_le_succ {x : ℕ} (hx : 2 ≤ x) :
    Nat.log 2 (shortcutMinusStep x) ≤ Nat.log 2 x + 1 := by
  have hlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by decide) x
  have hstep_lt : shortcutMinusStep x < 2 * x := by
    unfold shortcutMinusStep
    split_ifs <;> omega
  have hpow_lt : shortcutMinusStep x < 2 ^ (Nat.log 2 x + 2) := by
    have h2 : 2 * x < 2 ^ (Nat.log 2 x + 2) := by
      calc
        2 * x < 2 * 2 ^ (Nat.log 2 x + 1) := by omega
        _ = 2 ^ (Nat.log 2 x + 2) := by rw [pow_succ']; ring
    exact lt_trans hstep_lt h2
  have hstep_ne : shortcutMinusStep x ≠ 0 := by
    unfold shortcutMinusStep
    split_ifs <;> omega
  have hlog : Nat.log 2 (shortcutMinusStep x) < Nat.log 2 x + 2 :=
    Nat.log_lt_of_lt_pow hstep_ne hpow_lt
  omega

private lemma forward_min_minus_bitLength_step_le_of_oddFibbinary {y : ℕ}
    (hodd : y % 2 = 1) (hfib : (y &&& (y / 2)) = 0) :
    Nat.log 2 (shortcutMinusStep y) ≤ Nat.log 2 y := by
  have hlt := odd_fibbinary_shortcutMinusStep_lt_two_pow_succ_log hodd hfib
  have hne : shortcutMinusStep y ≠ 0 := by
    unfold shortcutMinusStep
    simp only [hodd, ↓reduceIte]
    omega
  have hlog : Nat.log 2 (shortcutMinusStep y) < Nat.log 2 y + 1 :=
    Nat.log_lt_of_lt_pow hne hlt
  omega

private theorem forward_min_minus_bitLength_even_carryActive_bound {x₀ : ℕ} (hx₀ : 2 ≤ x₀)
    (hmin : ∀ t : ℕ, x₀ ≤ iterMinusShortcut t x₀) (L : ℕ) :
    Nat.log 2 (iterMinusShortcut L x₀) +
        ((Finset.range L).filter (fun t => iterMinusShortcut t x₀ % 2 = 0)).card ≤
      Nat.log 2 x₀ +
        ((Finset.range L).filter (fun t => IsCarryActive (iterMinusShortcut t x₀))).card := by
  induction L with
  | zero => simp [iterMinusShortcut]
  | succ L ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    set y := iterMinusShortcut L x₀
    have hy2 : 2 ≤ y := le_trans hx₀ (hmin L)
    by_cases heven : y % 2 = 0
    · have hnot_act : ¬ IsCarryActive y := fun h => by
        have h1 : y % 2 = 1 := h.1
        omega
      have hstep_div : iterMinusShortcut (L + 1) x₀ = y / 2 := by
        rw [iterMinusShortcut_succ_right]
        unfold shortcutMinusStep
        simp [y, heven]
      have hlog : Nat.log 2 (iterMinusShortcut (L + 1) x₀) + 1 = Nat.log 2 y := by
        rw [hstep_div]
        exact nat_log2_div_two_add_one hy2
      have hnot_mem_ev :
          L ∉ (Finset.range L).filter (fun t => iterMinusShortcut t x₀ % 2 = 0) := by
        simp
      simp only [y, heven, hnot_act, ↓reduceIte, Finset.card_insert_of_notMem hnot_mem_ev]
      omega
    · have hodd : y % 2 = 1 := by omega
      by_cases hact : IsCarryActive y
      · have hstep_le : Nat.log 2 (iterMinusShortcut (L + 1) x₀) ≤ Nat.log 2 y + 1 := by
          rw [iterMinusShortcut_succ_right]
          exact shortcutMinusStep_bitLength_le_succ hy2
        have hnot_mem_act :
            L ∉ (Finset.range L).filter (fun t => IsCarryActive (iterMinusShortcut t x₀)) := by
          simp
        simp only [y, heven, hact, ↓reduceIte, Finset.card_insert_of_notMem hnot_mem_act]
        omega
      · have hfib : (y &&& (y / 2)) = 0 := by
          by_contra hne
          exact hact ⟨hodd, hne⟩
        have hstep_le : Nat.log 2 (iterMinusShortcut (L + 1) x₀) ≤ Nat.log 2 y := by
          rw [iterMinusShortcut_succ_right]
          exact forward_min_minus_bitLength_step_le_of_oddFibbinary hodd hfib
        simp only [y, heven, hact, ↓reduceIte]
        omega

private lemma odd_fibbinary_minus_card_le_carryActive_card_add_one {x₀ : ℕ} (hx₀ : 2 ≤ x₀)
    (hmin : ∀ t : ℕ, x₀ ≤ iterMinusShortcut t x₀) (L : ℕ) :
    ((Finset.range L).filter (fun t => IsOddFibbinary (iterMinusShortcut t x₀))).card ≤
      ((Finset.range L).filter (fun t => IsCarryActive (iterMinusShortcut t x₀))).card + 1 := by
  have hinj :
      ((Finset.range (L - 1)).filter (fun t => IsOddFibbinary (iterMinusShortcut t x₀))).card ≤
        ((Finset.range L).filter (fun t => IsCarryActive (iterMinusShortcut t x₀))).card := by
    refine Finset.card_le_card_of_injOn (fun t => t + 1) ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht ⊢
      refine ⟨by omega, ?_⟩
      rw [iterMinusShortcut_succ_right]
      exact odd_fibbinary_shortcutMinusStep_isCarryActive
        (le_trans hx₀ (hmin t)) ht.2.1 ht.2.2
    · intro a _ b _ hab
      dsimp only at hab
      omega
  cases L with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one] at hinj
    conv_lhs => rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · have hnm :
          n ∉ (Finset.range n).filter (fun t => IsOddFibbinary (iterMinusShortcut t x₀)) := by
        simp
      rw [Finset.card_insert_of_notMem hnm]
      omega
    · omega

private lemma step_minus_partition_card (x₀ L : ℕ) :
    L =
      ((Finset.range L).filter (fun t => iterMinusShortcut t x₀ % 2 = 0)).card +
        ((Finset.range L).filter (fun t => IsCarryActive (iterMinusShortcut t x₀))).card +
        ((Finset.range L).filter (fun t => IsOddFibbinary (iterMinusShortcut t x₀))).card := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert, Finset.filter_insert]
    set y := iterMinusShortcut L x₀
    by_cases heven : y % 2 = 0
    · have hna : ¬ IsCarryActive y := fun h => by have := h.1; omega
      have hnf : ¬ IsOddFibbinary y := fun h => by have := h.1; omega
      have hnm : L ∉ (Finset.range L).filter (fun t => iterMinusShortcut t x₀ % 2 = 0) := by simp
      simp only [y, heven, hna, hnf, ↓reduceIte, Finset.card_insert_of_notMem hnm]
      omega
    · have hodd : y % 2 = 1 := by omega
      by_cases hact : IsCarryActive y
      · have hnf : ¬ IsOddFibbinary y := fun h => hact.2 h.2
        have hnm : L ∉ (Finset.range L).filter (fun t => IsCarryActive (iterMinusShortcut t x₀)) := by simp
        simp only [y, heven, hact, hnf, ↓reduceIte, Finset.card_insert_of_notMem hnm]
        omega
      · have hfib : IsOddFibbinary y := by
          refine ⟨hodd, ?_⟩
          by_contra hne
          exact hact ⟨hodd, hne⟩
        have hnm : L ∉ (Finset.range L).filter (fun t => IsOddFibbinary (iterMinusShortcut t x₀)) := by simp
        simp only [y, heven, hact, hfib, ↓reduceIte, Finset.card_insert_of_notMem hnm]
        omega

private theorem iterMinusShortcut_three_five (k : ℕ) : iterMinusShortcut (3 * k) 5 = 5 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, iterMinusShortcut_add, ih]
    rfl

theorem five_le_iterMinusShortcut_five (t : ℕ) : 5 ≤ iterMinusShortcut t 5 := by
  have ht : t = 3 * (t / 3) + t % 3 := (Nat.div_add_mod t 3).symm
  rw [ht, iterMinusShortcut_add, iterMinusShortcut_three_five]
  rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h | h | h <;> rw [h] <;> decide

theorem carryActive_card_three_mul_five (k : ℕ) :
    ((Finset.range (3 * k)).filter (fun t => IsCarryActive (iterMinusShortcut t 5))).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : ¬ IsCarryActive (iterMinusShortcut (3 * k) 5) := by
      rw [iterMinusShortcut_three_five]
      decide
    have h1 : IsCarryActive (iterMinusShortcut (3 * k + 1) 5) := by
      rw [iterMinusShortcut_add, iterMinusShortcut_three_five]
      decide
    have h2 : ¬ IsCarryActive (iterMinusShortcut (3 * k + 2) 5) := by
      rw [iterMinusShortcut_add, iterMinusShortcut_three_five]
      decide
    rw [Nat.mul_succ]
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [h2, ↓reduceIte]
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [h1, ↓reduceIte]
    have hnm1 :
        3 * k + 1 ∉
          (Finset.range (3 * k + 1)).filter (fun t => IsCarryActive (iterMinusShortcut t 5)) := by
      simp
    rw [Finset.card_insert_of_notMem hnm1]
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [h0, ↓reduceIte]
    omega

/-- **Principal Declaration `#563`:** The `1 / 3` carry-active density floor (`#560`) holds
identically along every forward-minimum orbit `x₀ ≥ 2` of the `3x - 1` foil (`iterMinusShortcut`),
and is saturated forever at exact density `1 / 3` by the positive `3x - 1` cycle `5 → 7 → 10 → 5`. -/
theorem foil_minus_linear_third_carryActive_density_and_five_cycle_sharpness :
    (∀ x₀ : ℕ, 2 ≤ x₀ → (∀ t : ℕ, x₀ ≤ iterMinusShortcut t x₀) →
      ∀ L : ℕ,
        L ≤ 3 * ((Finset.range L).filter (fun t => IsCarryActive (iterMinusShortcut t x₀))).card + 1) ∧
    (∀ t : ℕ, 5 ≤ iterMinusShortcut t 5) ∧
    (∀ k : ℕ, iterMinusShortcut (3 * k) 5 = 5 ∧
      ((Finset.range (3 * k)).filter (fun t => IsCarryActive (iterMinusShortcut t 5))).card = k) := by
  refine ⟨?_, five_le_iterMinusShortcut_five, fun k =>
    ⟨iterMinusShortcut_three_five k, carryActive_card_three_mul_five k⟩⟩
  intro x₀ hx₀ hmin L
  have hlog_ge : Nat.log 2 x₀ ≤ Nat.log 2 (iterMinusShortcut L x₀) := Nat.log_mono_right (hmin L)
  have hbound := forward_min_minus_bitLength_even_carryActive_bound hx₀ hmin L
  have hev :
      ((Finset.range L).filter (fun t => iterMinusShortcut t x₀ % 2 = 0)).card ≤
        ((Finset.range L).filter (fun t => IsCarryActive (iterMinusShortcut t x₀))).card := by
    omega
  have hfib := odd_fibbinary_minus_card_le_carryActive_card_add_one hx₀ hmin L
  have hpart := step_minus_partition_card x₀ L
  omega

end CollatzAnalytic.CarryActiveDensityBallotBridge

/- APAF Bioinformatics | CarryActiveDensityBallotBridge.lean | Approved | 2026-12-18 -/
