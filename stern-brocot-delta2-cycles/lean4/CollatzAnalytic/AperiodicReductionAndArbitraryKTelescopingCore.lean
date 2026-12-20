/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.PositiveOffsetCycleExitAndResidueDictionaryCore
import CollatzAnalytic.OddQuotientRunPairAndExponentialHorizonUpwardExitCore
import CollatzAnalytic.UnifiedBallotConeCollatzReductionCore

/-!
# Aperiodic Strict-Ballot Collatz Reduction & Arbitrary-`k` Multiplicative Telescoping (`#596`)

Establishes four unconditional (`0`-premise, `∀`) `Side A` structural framing theorems and exact
arbitrary-arity algebraic identities after `#594` and `#595`:

1. **Wu-Horizon Aperiodic Strict-Ballot Collatz Reduction (`wu_horizon_aperiodic_strict_ballot_collatz_reduction`):**
   Eliminating periodic cycles via `#594` (`offset_cycle_wordC_pos_and_slope_dichotomy`) and `#550`
   (`forward_min_obeys_strict_ballot_cone_of_wu_kappa9`), proving the full Collatz conjecture above
   `X₀` reduces strictly to ruling out **aperiodic** (distinct-state on `0..L`) strict-ballot
   orbits obeying `3 * x₀ ≤ C₉ * (L + 1)^10`, dissolving the `Foil 1a` (`3x - 1` cycle) trap.
2. **Arbitrary-`k` Multiplicative Run-Pair Telescoping (`arbitrary_k_run_pair_multiplicative_telescoping`):**
   For any `k : ℕ`, multiplying `#583`'s run-pair equation across `[0, k)` cancels every
   intermediate odd quotient `q_j` and `2^{r_j}` into a **fixed 3-logarithm linear form**
   `Λ = R * log 2 - U * log 3 + log (q_k / q_0)`, with exact sign separation (`Λ > 0` for `c > 0`,
   `Λ < 0` for `c < 0`) and strict `< ∑ 2c / (2^{u_{j+1}} * q_{j+1})` bound when `2c ≤ 2^{u_{j+1}} q_{j+1}`.
3. **Reciprocal Even-State Sum Bound (`positive_offset_strict_ballot_reciprocal_state_sum_lt_log`):**
   Along any positive odd-offset strict-ballot prefix with `x₀ + c ≤ B`, telescoping shifted states
   inside `#594`'s polynomial tube gives `∑_{w_t = false} c / (y_t + 2c) < log (B*(L+3)/(3*(x₀+c)))`.
4. **Arbitrary-`k` High-Plateau `3`-Log Height Ceiling (`arbitrary_k_high_plateau_three_log_height_ceiling`):**
   Any positive-offset chain staying on a plateau `2^H ≤ 2^{u_{j+1}} * q_{j+1}` (`2c ≤ 2^H`) under
   a 3-logarithm lower bound `exp (-E) ≤ |Λ|` satisfies `H * log 2 < E + log (2 * c * k)`.

Scientific scope: `Side A` unconditional structural framing and arbitrary-`k` algebraic identities;
explicitly **NOT** a closure of the open Regime-B aperiodic bulk (`DE-0247`--`DE-0252`).

Principal Declaration (`#596`):
- `aperiodic_ballot_reduction_and_arbitrary_k_telescoping_core`
-/

namespace CollatzAnalytic.AperiodicReductionAndArbitraryKTelescopingCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.UnifiedBallotConeCollatzReductionCore
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore
open CollatzAnalytic.PositiveOffsetCycleExitAndFoil1dBase
open CollatzAnalytic.PositiveOffsetCycleExitAndResidueDictionaryCore

/-! ## 0. Local Cast Bridges (`c = 1` Shortcut Compatibility) -/

private lemma iterOffsetShortcut_one_nat (k x₀ : ℕ) :
    iterOffsetShortcut (1 : ℤ) k (x₀ : ℤ) = (iterShortcut k x₀ : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [iterOffsetShortcut, iterShortcut_succ_right, ih, offsetShortcutStep, shortcutStep]
      by_cases h : iterShortcut k x₀ % 2 = 1
      · have hz : (iterShortcut k x₀ : ℤ) % 2 = 1 := by omega
        simp [h, hz]
      · have hev : iterShortcut k x₀ % 2 = 0 := by omega
        have hzn : (iterShortcut k x₀ : ℤ) % 2 ≠ 1 := by omega
        simp [hev, hzn]

private lemma offsetWord_one_nat (x₀ : ℕ) :
    offsetWord (1 : ℤ) (x₀ : ℤ) = (fun k => (iterShortcut k x₀ % 2 == 1)) := by
  funext k
  simp only [offsetWord, iterOffsetShortcut_one_nat]
  by_cases h : iterShortcut k x₀ % 2 = 1
  · have hz : (iterShortcut k x₀ : ℤ) % 2 = 1 := by omega
    simp [h, hz]
  · have hz : (iterShortcut k x₀ : ℤ) % 2 ≠ 1 := by omega
    simp [h, hz]

private lemma iterShortcut_mul_period {S y : ℕ} (hcyc : iterShortcut S y = y) :
    ∀ q : ℕ, iterShortcut (q * S) y = y := by
  intro q
  induction q with
  | zero => simp [iterShortcut]
  | succ q ih =>
      rw [Nat.succ_mul, iterShortcut_add, ih, hcyc]

/-! ## 1. Wu-Horizon Aperiodic Strict-Ballot Collatz Reduction -/

/-- **Pillar 1:** Above a threshold `X₀`, eliminating divergence, large positive cycles, and
reducing Collatz to a finite check `< X₀` requires ruling out only **aperiodic** (distinct-state)
strict-ballot orbits obeying `3 * x₀ ≤ C₉ * (L + 1)^10` (`L ≥ L₀`). -/
theorem wu_horizon_aperiodic_strict_ballot_collatz_reduction :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ L₀ : ℕ,
        (∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
          3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
          IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1)) →
          (∀ s t : ℕ, s < t → t ≤ L → iterShortcut s x₀ ≠ iterShortcut t x₀) →
          False) →
        ∃ X₀ : ℕ,
          (∀ n : ℕ, 1 ≤ n →
            ¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop) ∧
          (∀ S x_min : ℕ, 1 ≤ S → max 3 X₀ ≤ x_min →
            iterShortcut S x_min = x_min → (∀ t : ℕ, x_min ≤ iterShortcut t x_min) → False) ∧
          ((∀ x : ℕ, 2 ≤ x → x < X₀ → ∃ t : ℕ, iterShortcut t x < x) →
            ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, iterShortcut t n = 1) := by
  obtain ⟨C₉, hC9_pos, hwu⟩ := forward_min_obeys_strict_ballot_cone_of_wu_kappa9
  refine ⟨C₉, hC9_pos, fun L₀ haper => ?_⟩
  obtain ⟨X₀_nat, hX₀_gt⟩ := exists_nat_gt (C₉ * ((L₀ + 1 : ℕ) : ℝ) ^ (10 : ℕ) / 3)
  let X₀ : ℕ := max X₀_nat (2 ^ L₀)
  have hdrop : ∀ x₀ : ℕ, max 3 X₀ ≤ x₀ → ∃ t : ℕ, iterShortcut t x₀ < x₀ := by
    intro x₀ hx₀_max
    by_contra hnot
    push Not at hnot
    have hx₀_ge3 : 3 ≤ x₀ := le_trans (le_max_left 3 X₀) hx₀_max
    have hx₀_geX : X₀ ≤ x₀ := le_trans (le_max_right 3 X₀) hx₀_max
    have hX₀_wu : C₉ * ((L₀ + 1 : ℕ) : ℝ) ^ (10 : ℕ) < 3 * (x₀ : ℝ) := by
      have hx_ge : (X₀_nat : ℝ) ≤ (x₀ : ℝ) := by
        exact_mod_cast (le_trans (le_max_left _ _) hx₀_geX)
      linarith
    have hwu_max : ∃ L : ℕ, L₀ ≤ L ∧ C₉ * (L : ℝ) ^ (10 : ℕ) < 3 * (x₀ : ℝ) ∧
        3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
      have hex_big : ∃ K : ℕ, 3 * (x₀ : ℝ) ≤ C₉ * ((K + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
        obtain ⟨K, hK⟩ := exists_nat_gt (3 * (x₀ : ℝ) / C₉)
        refine ⟨K, ?_⟩
        have hK1 : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
          have h1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
          calc (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ K + 1)
            _ = ((K + 1 : ℕ) : ℝ) ^ 1 := by ring
            _ ≤ ((K + 1 : ℕ) : ℝ) ^ (10 : ℕ) := pow_le_pow_right₀ h1 (by decide)
        have hmul := mul_le_mul_of_nonneg_left hK1 (le_of_lt hC9_pos)
        have hgt : 3 * (x₀ : ℝ) < C₉ * (K : ℝ) := by
          rw [div_lt_iff₀ hC9_pos] at hK; linarith
        linarith
      let L := Nat.find hex_big
      have hL_spec := Nat.find_spec hex_big
      have hL_ge : L₀ ≤ L := by
        by_contra hlt
        have hpow : ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) ≤ ((L₀ + 1 : ℕ) : ℝ) ^ (10 : ℕ) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : L + 1 ≤ L₀ + 1)) 10
        have hmul := mul_le_mul_of_nonneg_left hpow (le_of_lt hC9_pos)
        linarith
      have hL_lt : C₉ * (L : ℝ) ^ (10 : ℕ) < 3 * (x₀ : ℝ) := by
        by_cases hL_eq : L = 0
        · rw [hL_eq]
          simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero]
          exact_mod_cast (by omega : 0 < 3 * x₀)
        · have hmin_f := Nat.find_min hex_big (by omega : L - 1 < L)
          push Not at hmin_f
          have hEq : L - 1 + 1 = L := Nat.sub_add_cancel (by omega)
          rwa [hEq] at hmin_f
      exact ⟨L, hL_ge, hL_lt, hL_spec⟩
    obtain ⟨L, hL_ge, hL_wu, hL_top⟩ := hwu_max
    have hcone := hwu x₀ hx₀_ge3 hnot
    have hstrict : IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1)) :=
      fun t ht1 htL => by
        have ht_wu : C₉ * (t : ℝ) ^ (10 : ℕ) < 3 * (x₀ : ℝ) := by
          have hp : (t : ℝ) ^ (10 : ℕ) ≤ (L : ℝ) ^ (10 : ℕ) :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast htL) 10
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp (le_of_lt hC9_pos)) hL_wu
        exact hcone t ht1 ht_wu
    by_cases hap : ∀ s t : ℕ, s < t → t ≤ L → iterShortcut s x₀ ≠ iterShortcut t x₀
    · exact haper L hL_ge x₀ hL_top hstrict hap
    · push Not at hap
      obtain ⟨s, t, hst, htL, heq_st⟩ := hap
      let S : ℕ := t - s
      have hS_pos : 1 ≤ S := by omega
      have hS_le_L : S ≤ L := by omega
      let y : ℕ := iterShortcut s x₀
      have hcyc_y : iterShortcut S y = y := by
        dsimp only [S, y]
        rw [← iterShortcut_add, Nat.add_sub_cancel' (le_of_lt hst), heq_st]
      have hne_r : (Finset.range S).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      obtain ⟨k₀, _hk₀, hmin_k₀⟩ := Finset.exists_min_image (Finset.range S) (fun k => iterShortcut k y) hne_r
      let x_min : ℕ := iterShortcut k₀ y
      have hx_min_ge_x₀ : x₀ ≤ x_min := by
        dsimp only [x_min, y]
        rw [← iterShortcut_add]
        exact hnot (s + k₀)
      have hx_min_ge3 : 3 ≤ x_min := le_trans hx₀_ge3 hx_min_ge_x₀
      have hcyc_min : iterShortcut S x_min = x_min := by
        dsimp only [x_min]
        rw [← iterShortcut_add, add_comm, iterShortcut_add, hcyc_y]
      have hmin_all : ∀ m : ℕ, x_min ≤ iterShortcut m x_min := by
        intro m
        have hrem_lt : (k₀ + m) % S < S := Nat.mod_lt _ (by omega)
        have hdm : k₀ + m = (k₀ + m) / S * S + (k₀ + m) % S := by
          have h1 := Nat.div_add_mod (k₀ + m) S
          nlinarith
        have hiter_eq : iterShortcut m x_min = iterShortcut ((k₀ + m) % S) y := by
          dsimp only [x_min]
          rw [← iterShortcut_add]
          conv_lhs => rw [hdm]
          rw [iterShortcut_add, iterShortcut_mul_period hcyc_y]
        rw [hiter_eq]
        exact hmin_k₀ ((k₀ + m) % S) (Finset.mem_range.mpr hrem_lt)
      have hS_wu : C₉ * (S : ℝ) ^ (10 : ℕ) < 3 * (x_min : ℝ) := by
        have hp : (S : ℝ) ^ (10 : ℕ) ≤ (L : ℝ) ^ (10 : ℕ) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hS_le_L) 10
        have hmul : C₉ * (S : ℝ) ^ (10 : ℕ) ≤ C₉ * (L : ℝ) ^ (10 : ℕ) :=
          mul_le_mul_of_nonneg_left hp (le_of_lt hC9_pos)
        have hle_x : 3 * (x₀ : ℝ) ≤ 3 * (x_min : ℝ) := by
          gcongr
        linarith
      have hbal_gt : 2 ^ S < 3 ^ onesTotal S (fun k => (iterShortcut k x_min % 2 == 1)) :=
        hwu x_min hx_min_ge3 hmin_all S hS_pos hS_wu
      have hcyc_z : iterOffsetShortcut (1 : ℤ) S (x_min : ℤ) = (x_min : ℤ) := by
        rw [iterOffsetShortcut_one_nat, hcyc_min]
      have hsub := (offset_cycle_wordC_pos_and_slope_dichotomy (by norm_num : (1 : ℤ) % 2 = 1)
        hS_pos (by omega : (1 : ℤ) ≤ (x_min : ℤ)) hcyc_z).2.2.1 (by norm_num)
      rw [offsetWord_one_nat] at hsub
      omega
  refine ⟨X₀, ?_, ?_, ?_⟩
  · intro n _hn hdiv
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hdiv (max 3 X₀))
    let P : ℕ → Prop := fun y => ∃ t : ℕ, N ≤ t ∧ iterShortcut t n = y
    have hne : ∃ y : ℕ, P y := ⟨iterShortcut N n, N, le_rfl, rfl⟩
    let x₀ := Nat.find hne
    obtain ⟨t₀, ht₀, hx₀_eq⟩ := Nat.find_spec hne
    have hx₀_ge : max 3 X₀ ≤ x₀ := by dsimp only [x₀]; rw [← hx₀_eq]; exact hN t₀ ht₀
    have hx₀_min : ∀ t : ℕ, x₀ ≤ iterShortcut t x₀ := fun t =>
      Nat.find_min' hne ⟨t₀ + t, by omega, by dsimp only [x₀]; rw [iterShortcut_add, hx₀_eq]⟩
    obtain ⟨t₁, ht₁⟩ := hdrop x₀ hx₀_ge
    exact absurd (hx₀_min t₁) (not_le_of_gt ht₁)
  · intro S x_min _hS hx _hcyc hmin
    obtain ⟨t, ht⟩ := hdrop x_min hx
    exact absurd (hmin t) (not_le_of_gt ht)
  · intro hbox n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        rcases eq_or_lt_of_le hn with rfl | hn_gt1
        · exact ⟨0, rfl⟩
        · rcases eq_or_lt_of_le (show 2 ≤ n from hn_gt1) with rfl | hn_gt2
          · exact ⟨1, by simp [iterShortcut, shortcutStep]⟩
          · have hd : ∃ t₁ : ℕ, iterShortcut t₁ n < n :=
              if hlt : n < X₀ then hbox n (by omega) hlt else hdrop n (by omega)
            obtain ⟨t₁, ht₁⟩ := hd
            obtain ⟨t₂, ht₂⟩ := ih (iterShortcut t₁ n) ht₁ (iterShortcut_pos hn t₁)
            exact ⟨t₁ + t₂, by rw [iterShortcut_add, ht₂]⟩

/-! ## 2. Arbitrary-`k` Multiplicative Run-Pair Telescoping -/

/-- **Pillar 2:** Multiplying `#583`'s run-pair equation over any `k : ℕ` consecutive pairs
cancels all intermediate odd quotients `q_j` and `2^{r_j}` into a fixed 3-logarithm linear form
`Λ = R * log 2 - U * log 3 + log (q_k / q_0)`, preserving exact sign (`c > 0` vs `c < 0`) and
satisfying strict `< ∑ 2c / (2^{u_{j+1}} * q_{j+1})` once `2c ≤ 2^{u_{j+1}} * q_{j+1}`. -/
theorem arbitrary_k_run_pair_multiplicative_telescoping
    {k : ℕ} {c : ℤ} {u r : ℕ → ℕ} {q : ℕ → ℤ}
    (hq_pos : ∀ j : ℕ, j ≤ k → 1 ≤ q j)
    (hr_pos : ∀ j : ℕ, j < k → 1 ≤ r j)
    (hrec : ∀ j : ℕ, j < k →
      (2 : ℤ) ^ (r j + u (j + 1)) * q (j + 1) - (3 : ℤ) ^ (u j) * q j =
        c * ((2 : ℤ) ^ (r j) - 1)) :
    let R := ∑ j ∈ Finset.range k, (r j + u (j + 1))
    let U := ∑ j ∈ Finset.range k, u j
    let Λ := (R : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3 + Real.log ((q k : ℝ) / (q 0 : ℝ))
    ((2 : ℝ) ^ R * (q k : ℝ)) / ((3 : ℝ) ^ U * (q 0 : ℝ)) =
        ∏ j ∈ Finset.range k,
          (1 + (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) / ((3 : ℝ) ^ (u j) * (q j : ℝ))) ∧
      (1 ≤ k → 0 < c →
        0 < Λ ∧
          Λ ≤ ∑ j ∈ Finset.range k,
            (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) / ((3 : ℝ) ^ (u j) * (q j : ℝ)) ∧
          ((∀ j : ℕ, j < k → 2 * c ≤ (2 : ℤ) ^ (u (j + 1)) * q (j + 1)) →
            Λ < ∑ j ∈ Finset.range k,
              (2 * (c : ℝ)) / ((2 : ℝ) ^ (u (j + 1)) * (q (j + 1) : ℝ)))) ∧
      (1 ≤ k → c < 0 → Λ < 0) := by
  intro R U Λ
  have hstep_fac : ∀ j : ℕ, j < k →
      ((2 : ℝ) ^ (r j + u (j + 1)) * (q (j + 1) : ℝ)) / ((3 : ℝ) ^ (u j) * (q j : ℝ)) =
        1 + (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) / ((3 : ℝ) ^ (u j) * (q j : ℝ)) := by
    intro j hj
    have hq_j_pos : (0 : ℝ) < (q j : ℝ) := by exact_mod_cast hq_pos j (le_of_lt hj)
    have hden_pos : (0 : ℝ) < (3 : ℝ) ^ (u j) * (q j : ℝ) := by positivity
    have hrec_r : (2 : ℝ) ^ (r j + u (j + 1)) * (q (j + 1) : ℝ) =
        (3 : ℝ) ^ (u j) * (q j : ℝ) + (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) := by
      have hz : (2 : ℤ) ^ (r j + u (j + 1)) * q (j + 1) =
          (3 : ℤ) ^ (u j) * q j + c * ((2 : ℤ) ^ (r j) - 1) := by linarith [hrec j hj]
      exact_mod_cast hz
    rw [hrec_r, add_div, div_self hden_pos.ne']
  have hprod_eq : ∀ n : ℕ, n ≤ k →
      ((2 : ℝ) ^ (∑ j ∈ Finset.range n, (r j + u (j + 1))) * (q n : ℝ)) /
          ((3 : ℝ) ^ (∑ j ∈ Finset.range n, u j) * (q 0 : ℝ)) =
        ∏ j ∈ Finset.range n,
          (1 + (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) / ((3 : ℝ) ^ (u j) * (q j : ℝ))) := by
    intro n hn
    induction n with
    | zero =>
        have hq0 : (0 : ℝ) < (q 0 : ℝ) := by exact_mod_cast hq_pos 0 (Nat.zero_le k)
        simp only [Finset.range_zero, Finset.sum_empty, Finset.prod_empty, pow_zero, one_mul,
          div_self hq0.ne']
    | succ n ih =>
        have hn_lt : n < k := by omega
        have hq0 : (0 : ℝ) < (q 0 : ℝ) := by exact_mod_cast hq_pos 0 (Nat.zero_le k)
        have hqn : (0 : ℝ) < (q n : ℝ) := by exact_mod_cast hq_pos n (le_of_lt hn_lt)
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.prod_range_succ,
          ← ih (le_of_lt hn_lt), ← hstep_fac n hn_lt]
        field_simp [hq0.ne', hqn.ne']
        rw [pow_add, pow_add]
        ring
  have hmain_prod := hprod_eq k le_rfl
  have hq0_pos : (0 : ℝ) < (q 0 : ℝ) := by exact_mod_cast hq_pos 0 (Nat.zero_le k)
  have hqk_pos : (0 : ℝ) < (q k : ℝ) := by exact_mod_cast hq_pos k le_rfl
  have hlog_eq : Λ = Real.log (((2 : ℝ) ^ R * (q k : ℝ)) / ((3 : ℝ) ^ U * (q 0 : ℝ))) := by
    have hrewrite : ((2 : ℝ) ^ R * (q k : ℝ)) / ((3 : ℝ) ^ U * (q 0 : ℝ)) =
        ((2 : ℝ) ^ R / (3 : ℝ) ^ U) * ((q k : ℝ) / (q 0 : ℝ)) := by ring
    rw [hrewrite, Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hfac_pos : ∀ j : ℕ, j < k →
      0 < 1 + (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) / ((3 : ℝ) ^ (u j) * (q j : ℝ)) := by
    intro j hj
    rw [← hstep_fac j hj]
    have hq_j : (0 : ℝ) < (q j : ℝ) := by exact_mod_cast hq_pos j (le_of_lt hj)
    have hq_j1 : (0 : ℝ) < (q (j + 1) : ℝ) := by exact_mod_cast hq_pos (j + 1) (by omega)
    positivity
  have h2r_gt1 : ∀ j : ℕ, j < k → (0 : ℝ) < (2 : ℝ) ^ (r j) - 1 := by
    intro j hj
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (r j) := pow_le_pow_right₀ (by norm_num) (hr_pos j hj)
    linarith
  have hlog_sum : Λ = ∑ j ∈ Finset.range k,
      Real.log (1 + (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) / ((3 : ℝ) ^ (u j) * (q j : ℝ))) := by
    rw [hlog_eq, hmain_prod, Real.log_prod]
    intro j hj
    exact (hfac_pos j (Finset.mem_range.mp hj)).ne'
  refine ⟨hmain_prod, fun hk hcp => ?_, fun hk hcn => ?_⟩
  · have hc_rpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcp
    have hne_k : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hΛ_pos : 0 < Λ := by
      rw [hlog_sum]
      exact Finset.sum_pos (fun j hj => by
        have hlt := Finset.mem_range.mp hj
        have hq_j : (0 : ℝ) < (q j : ℝ) := by exact_mod_cast hq_pos j (le_of_lt hlt)
        have ht : 0 < (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) / ((3 : ℝ) ^ (u j) * (q j : ℝ)) := by
          exact div_pos (mul_pos hc_rpos (h2r_gt1 j hlt)) (by positivity)
        exact Real.log_pos (by linarith)) hne_k
    have hΛ_le : Λ ≤ ∑ j ∈ Finset.range k,
        (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) / ((3 : ℝ) ^ (u j) * (q j : ℝ)) := by
      rw [hlog_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hb := Real.log_le_sub_one_of_pos (hfac_pos j (Finset.mem_range.mp hj))
      linarith
    refine ⟨hΛ_pos, hΛ_le, fun hplat => ?_⟩
    rw [hlog_sum]
    refine Finset.sum_lt_sum_of_nonempty hne_k fun j hj => ?_
    have hlt := Finset.mem_range.mp hj
    have hq_j : (0 : ℝ) < (q j : ℝ) := by exact_mod_cast hq_pos j (le_of_lt hlt)
    have hq_j1 : (0 : ℝ) < (q (j + 1) : ℝ) := by exact_mod_cast hq_pos (j + 1) (by omega)
    let A : ℝ := (2 : ℝ) ^ (r j + u (j + 1)) * (q (j + 1) : ℝ)
    let Y : ℝ := (2 : ℝ) ^ (u (j + 1)) * (q (j + 1) : ℝ)
    let δ : ℝ := (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) / A
    have hA_eq : A = (2 : ℝ) ^ (r j) * Y := by dsimp only [A, Y]; rw [pow_add]; ring
    have hY_pos : 0 < Y := by positivity
    have hA_pos : 0 < A := by positivity
    have h2c_le_Y : 2 * (c : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hplat j hlt
    have hδ_pos : 0 < δ := div_pos (mul_pos hc_rpos (h2r_gt1 j hlt)) hA_pos
    have hδ_lt_cY : δ < (c : ℝ) / Y := by
      dsimp only [δ]
      rw [hA_eq]
      have hnum : (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) < (c : ℝ) * (2 : ℝ) ^ (r j) := by linarith
      calc (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) / ((2 : ℝ) ^ (r j) * Y)
          < (c : ℝ) * (2 : ℝ) ^ (r j) / ((2 : ℝ) ^ (r j) * Y) :=
            div_lt_div_of_pos_right hnum (by positivity)
        _ = (c : ℝ) / Y := by field_simp
    have hδ_le_half : δ ≤ 1 / 2 := by
      have hcY : (c : ℝ) / Y ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hY_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    have h1mδ_pos : 0 < 1 - δ := by linarith
    have hrec_r : A - (3 : ℝ) ^ (u j) * (q j : ℝ) = (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) := by
      dsimp only [A]; exact_mod_cast hrec j hlt
    have hfac_inv : 1 + (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) / ((3 : ℝ) ^ (u j) * (q j : ℝ)) =
        (1 - δ)⁻¹ := by
      rw [← hstep_fac j hlt]
      change A / ((3 : ℝ) ^ (u j) * (q j : ℝ)) = (1 - δ)⁻¹
      have hden_eq : (3 : ℝ) ^ (u j) * (q j : ℝ) = A * (1 - δ) := by
        dsimp only [δ]
        field_simp [hA_pos.ne']
        linarith
      rw [hden_eq]
      field_simp [hA_pos.ne', h1mδ_pos.ne']
    rw [hfac_inv]
    have hlog_le : Real.log ((1 - δ)⁻¹) ≤ δ / (1 - δ) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mδ_pos)
      have h2 : (1 - δ)⁻¹ - 1 = δ / (1 - δ) := by field_simp [h1mδ_pos.ne']; ring
      linarith
    have hfrac_le : δ / (1 - δ) ≤ 2 * δ := by
      rw [div_le_iff₀ h1mδ_pos]
      nlinarith
    calc Real.log ((1 - δ)⁻¹) ≤ δ / (1 - δ) := hlog_le
      _ ≤ 2 * δ := hfrac_le
      _ < 2 * ((c : ℝ) / Y) := by linarith
      _ = 2 * (c : ℝ) / Y := by ring
  · have hc_rneg : (c : ℝ) < 0 := by exact_mod_cast hcn
    have hne_k : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    rw [hlog_sum]
    exact Finset.sum_neg (fun j hj => by
      have hlt := Finset.mem_range.mp hj
      have hq_j : (0 : ℝ) < (q j : ℝ) := by exact_mod_cast hq_pos j (le_of_lt hlt)
      have ht : (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) / ((3 : ℝ) ^ (u j) * (q j : ℝ)) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc_rneg (h2r_gt1 j hlt)) (by positivity)
      exact Real.log_neg (hfac_pos j hlt) (by linarith)) hne_k

/-! ## 3. Reciprocal Even-State Sum Bound Inside `#594`'s Polynomial Tube -/

/-- **Pillar 3:** Along any positive odd-offset strict-ballot prefix of length `L ≥ 1` with
coupled scale `x₀ + c ≤ B`, telescoping shifted states inside `#594`'s tube proves
`∑_{w_t = false} c / (y_t + 2c) < log (B * (L + 3) / (3 * (x₀ + c)))`. -/
theorem positive_offset_strict_ballot_reciprocal_state_sum_lt_log
    {c x₀ B L : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hx₀ : 1 ≤ x₀)
    (hscale : x₀ + c ≤ B) (hL : 1 ≤ L)
    (hstrict : IsStrictBallotWord L (offsetWord (c : ℤ) (x₀ : ℤ))) :
    let w := offsetWord (c : ℤ) (x₀ : ℤ)
    ∑ t ∈ (Finset.range L).filter (fun t => w t = false),
        (c : ℝ) / ((iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) : ℝ) + 2 * (c : ℝ)) <
      Real.log (((B : ℝ) * ((L : ℝ) + 3)) / (3 * ((x₀ : ℝ) + (c : ℝ)))) := by
  intro w
  have hc_zodd : (c : ℤ) % 2 = 1 := by exact_mod_cast hc_odd
  have hy_pos : ∀ t : ℕ, (1 : ℤ) ≤ iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) :=
    iterOffsetShortcut_pos_of_pos (by exact_mod_cast (by omega : 0 < c)) hc_zodd (by exact_mod_cast hx₀)
  have hstep_log : ∀ t : ℕ,
      (if w t = false then
        (c : ℝ) / ((iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) : ℝ) + 2 * (c : ℝ))
       else 0) ≤
        Real.log ((iterOffsetShortcut (c : ℤ) (t + 1) (x₀ : ℤ) : ℝ) + (c : ℝ)) -
          Real.log ((iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) : ℝ) + (c : ℝ)) +
          Real.log 2 - (if w t = true then Real.log 3 else 0) := by
    intro t
    set y : ℤ := iterOffsetShortcut (c : ℤ) t (x₀ : ℤ)
    have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_pos t
    have hc_r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
    have hys_pos : (0 : ℝ) < (y : ℝ) + (c : ℝ) := by linarith
    have hy2c_pos : (0 : ℝ) < (y : ℝ) + 2 * (c : ℝ) := by linarith
    by_cases hodd : y % 2 = 1
    · have hwt : w t = true := by simp [w, offsetWord, y, hodd]
      have hnxt : (2 : ℝ) * ((iterOffsetShortcut (c : ℤ) (t + 1) (x₀ : ℤ) : ℝ) + (c : ℝ)) =
          3 * ((y : ℝ) + (c : ℝ)) := by
        have hz : 2 * (iterOffsetShortcut (c : ℤ) (t + 1) (x₀ : ℤ) + (c : ℤ)) =
            3 * (y + (c : ℤ)) := by
          rw [iterOffsetShortcut, offsetShortcutStep]
          simp only [y, hodd, ↓reduceIte]
          omega
        exact_mod_cast hz
      have hnxt_pos : (0 : ℝ) < (iterOffsetShortcut (c : ℤ) (t + 1) (x₀ : ℤ) : ℝ) + (c : ℝ) := by
        linarith
      have hlg := congrArg Real.log hnxt
      rw [Real.log_mul (by norm_num) hnxt_pos.ne', Real.log_mul (by norm_num) hys_pos.ne'] at hlg
      simp only [hwt, Bool.true_eq_false, ↓reduceIte]
      linarith
    · have hev : y % 2 = 0 := by omega
      have hwf : w t = false := by simp [w, offsetWord, y, hev]
      have hnxt : (2 : ℝ) * ((iterOffsetShortcut (c : ℤ) (t + 1) (x₀ : ℤ) : ℝ) + (c : ℝ)) =
          (y : ℝ) + 2 * (c : ℝ) := by
        have hz : 2 * (iterOffsetShortcut (c : ℤ) (t + 1) (x₀ : ℤ) + (c : ℤ)) =
            y + 2 * (c : ℤ) := by
          rw [iterOffsetShortcut, offsetShortcutStep]
          simp only [y, show y % 2 ≠ 1 by omega, ↓reduceIte]
          omega
        exact_mod_cast hz
      have hnxt_pos : (0 : ℝ) < (iterOffsetShortcut (c : ℤ) (t + 1) (x₀ : ℤ) : ℝ) + (c : ℝ) := by
        linarith
      have hlg := congrArg Real.log hnxt
      rw [Real.log_mul (by norm_num) hnxt_pos.ne'] at hlg
      have hlow := Real.one_sub_inv_le_log_of_pos (div_pos hy2c_pos hys_pos)
      rw [Real.log_div hy2c_pos.ne' hys_pos.ne'] at hlow
      simp only [hwf, ↓reduceIte, Bool.false_eq_true]
      have hlhs : 1 - (((y : ℝ) + 2 * (c : ℝ)) / ((y : ℝ) + (c : ℝ)))⁻¹ =
          (c : ℝ) / ((y : ℝ) + 2 * (c : ℝ)) := by
        field_simp [hys_pos.ne', hy2c_pos.ne']; ring
      linarith
  have hsum_le := Finset.sum_le_sum fun t (_ht : t ∈ Finset.range L) => hstep_log t
  have htel : ∑ t ∈ Finset.range L,
      (Real.log ((iterOffsetShortcut (c : ℤ) (t + 1) (x₀ : ℤ) : ℝ) + (c : ℝ)) -
        Real.log ((iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) : ℝ) + (c : ℝ))) =
      Real.log ((iterOffsetShortcut (c : ℤ) L (x₀ : ℤ) : ℝ) + (c : ℝ)) -
        Real.log ((x₀ : ℝ) + (c : ℝ)) := by
    rw [Finset.sum_range_sub (fun t =>
      Real.log ((iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) : ℝ) + (c : ℝ)))]
    rfl
  have hm_eq : ∑ t ∈ Finset.range L, (if w t = true then Real.log 3 else 0) =
      (onesTotal L w : ℝ) * Real.log 3 := by
    have hc_eq : onesTotal L w = ((Finset.range L).filter (fun t => w t = true)).card := by
      clear hsum_le htel hstep_log hL hstrict
      induction L with
      | zero => simp [onesTotal]
      | succ L ih =>
          rw [onesTotal_succ, Finset.range_add_one, Finset.filter_insert]
          split_ifs with hb
          · rw [Finset.card_insert_of_notMem (by simp), ih]
          · simp [ih]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc_eq]
  have htube := (positive_offset_shifted_state_tube_bound hc_pos hc_odd hscale hstrict hL le_rfl).2
  have htube_r : 3 * (2 : ℝ) ^ L * ((iterOffsetShortcut (c : ℤ) L (x₀ : ℤ) : ℝ) + (c : ℝ)) <
      (3 : ℝ) ^ onesTotal L w * ((B : ℝ) * ((L : ℝ) + 3)) := by exact_mod_cast htube
  have hxc_pos : (0 : ℝ) < (x₀ : ℝ) + (c : ℝ) := by positivity
  have hyL_pos : (0 : ℝ) < (iterOffsetShortcut (c : ℤ) L (x₀ : ℤ) : ℝ) + (c : ℝ) := by
    have h1 : (1 : ℝ) ≤ (iterOffsetShortcut (c : ℤ) L (x₀ : ℤ) : ℝ) := by
      exact_mod_cast hy_pos L
    linarith
  have hratio_lt :
      ((2 : ℝ) ^ L * ((iterOffsetShortcut (c : ℤ) L (x₀ : ℤ) : ℝ) + (c : ℝ))) /
        ((3 : ℝ) ^ onesTotal L w * ((x₀ : ℝ) + (c : ℝ))) <
      ((B : ℝ) * ((L : ℝ) + 3)) / (3 * ((x₀ : ℝ) + (c : ℝ))) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlog_lt := Real.log_lt_log (by positivity) hratio_lt
  have hlog_lhs :
      Real.log (((2 : ℝ) ^ L * ((iterOffsetShortcut (c : ℤ) L (x₀ : ℤ) : ℝ) + (c : ℝ))) /
        ((3 : ℝ) ^ onesTotal L w * ((x₀ : ℝ) + (c : ℝ)))) =
      Real.log ((iterOffsetShortcut (c : ℤ) L (x₀ : ℤ) : ℝ) + (c : ℝ)) -
        Real.log ((x₀ : ℝ) + (c : ℝ)) + (L : ℝ) * Real.log 2 -
        (onesTotal L w : ℝ) * Real.log 3 := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) hyL_pos.ne',
      Real.log_mul (by positivity) hxc_pos.ne',
      Real.log_pow, Real.log_pow]
    ring
  rw [Finset.sum_filter]
  have hrhs_eq : ∑ t ∈ Finset.range L,
      (Real.log ((iterOffsetShortcut (c : ℤ) (t + 1) (x₀ : ℤ) : ℝ) + (c : ℝ)) -
        Real.log ((iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) : ℝ) + (c : ℝ)) +
        Real.log 2 - (if w t = true then Real.log 3 else 0)) =
      Real.log ((iterOffsetShortcut (c : ℤ) L (x₀ : ℤ) : ℝ) + (c : ℝ)) -
        Real.log ((x₀ : ℝ) + (c : ℝ)) + (L : ℝ) * Real.log 2 -
        (onesTotal L w : ℝ) * Real.log 3 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, htel, hm_eq]
  linarith

/-! ## 4. Arbitrary-`k` High-Plateau `3`-Log Height Ceiling -/

/-- **Pillar 4:** Under Pillar 2's hypotheses with `1 ≤ k`, `0 < c`, plateau floor
`2^H ≤ 2^{u_{j+1}} * q_{j+1}` (`2c ≤ 2^H`), and any 3-logarithm lower bound
`exp (-E) ≤ |R * log 2 - U * log 3 + log (q_k / q_0)|`, we have `H * log 2 < E + log (2 * c * k)`. -/
theorem arbitrary_k_high_plateau_three_log_height_ceiling
    {k H : ℕ} {c : ℤ} {u r : ℕ → ℕ} {q : ℕ → ℤ} {E : ℝ}
    (hk : 1 ≤ k) (hcp : 0 < c)
    (hq_pos : ∀ j : ℕ, j ≤ k → 1 ≤ q j)
    (hr_pos : ∀ j : ℕ, j < k → 1 ≤ r j)
    (hrec : ∀ j : ℕ, j < k →
      (2 : ℤ) ^ (r j + u (j + 1)) * q (j + 1) - (3 : ℤ) ^ (u j) * q j =
        c * ((2 : ℤ) ^ (r j) - 1))
    (hplat : ∀ j : ℕ, j < k → (2 : ℝ) ^ H ≤ (2 : ℝ) ^ (u (j + 1)) * (q (j + 1) : ℝ))
    (h2c_le : 2 * (c : ℝ) ≤ (2 : ℝ) ^ H)
    (h3log : Real.exp (-E) ≤
      |((∑ j ∈ Finset.range k, (r j + u (j + 1)) : ℕ) : ℝ) * Real.log 2 -
        ((∑ j ∈ Finset.range k, u j : ℕ) : ℝ) * Real.log 3 +
        Real.log ((q k : ℝ) / (q 0 : ℝ))|) :
    (H : ℝ) * Real.log 2 < E + Real.log (2 * (c : ℝ) * (k : ℝ)) := by
  have hplat_z : ∀ j : ℕ, j < k → 2 * c ≤ (2 : ℤ) ^ (u (j + 1)) * q (j + 1) := by
    intro j hj
    have hr : (2 * (c : ℝ)) ≤ (2 : ℝ) ^ (u (j + 1)) * (q (j + 1) : ℝ) :=
      le_trans h2c_le (hplat j hj)
    exact_mod_cast hr
  have htel := (arbitrary_k_run_pair_multiplicative_telescoping hq_pos hr_pos hrec).2.1 hk hcp
  have hΛ_pos := htel.1
  have hΛ_lt := htel.2.2 hplat_z
  rw [abs_of_pos hΛ_pos] at h3log
  have hsum_le : ∑ j ∈ Finset.range k, (2 * (c : ℝ)) / ((2 : ℝ) ^ (u (j + 1)) * (q (j + 1) : ℝ)) ≤
      (2 * (c : ℝ) * (k : ℝ)) / (2 : ℝ) ^ H := by
    calc ∑ j ∈ Finset.range k, (2 * (c : ℝ)) / ((2 : ℝ) ^ (u (j + 1)) * (q (j + 1) : ℝ))
        ≤ ∑ _j ∈ Finset.range k, (2 * (c : ℝ)) / (2 : ℝ) ^ H :=
          Finset.sum_le_sum fun j hj =>
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (hplat j (Finset.mem_range.mp hj))
      _ = (2 * (c : ℝ) * (k : ℝ)) / (2 : ℝ) ^ H := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hcmp : Real.exp (-E) < (2 * (c : ℝ) * (k : ℝ)) / (2 : ℝ) ^ H :=
    lt_of_le_of_lt h3log (lt_of_lt_of_le hΛ_lt hsum_le)
  have hlg := Real.log_lt_log (Real.exp_pos (-E)) hcmp
  have h2ck_pos : (0 : ℝ) < 2 * (c : ℝ) * (k : ℝ) := by positivity
  rw [Real.log_exp, Real.log_div h2ck_pos.ne' (by positivity), Real.log_pow] at hlg
  linarith

/-! ## 5. Principal Declaration `#596` -/

/-- **Principal Declaration `#596` (`Side A` Structural Framing & Arbitrary-`k` Identities):**
Synthesises the unconditional Wu-horizon aperiodic strict-ballot Collatz reduction (dissolving
`Foil 1a` periodic cycles), arbitrary-`k` multiplicative run-pair telescoping (`Λ > 0` for
`c > 0`, `Λ < 0` for `c < 0`, `< ∑ 2c / (2^{u_{j+1}} q_{j+1})`), `#594`'s reciprocal even-state
sum `< log (B * (L + 3) / (3 * (x₀ + c)))`, and the arbitrary-`k` high-plateau 3-log height
ceiling `H * log 2 < E + log (2 * c * k)`. -/
theorem aperiodic_ballot_reduction_and_arbitrary_k_telescoping_core :
    (∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ L₀ : ℕ,
        (∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
          3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
          IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1)) →
          (∀ s t : ℕ, s < t → t ≤ L → iterShortcut s x₀ ≠ iterShortcut t x₀) →
          False) →
        ∃ X₀ : ℕ,
          (∀ n : ℕ, 1 ≤ n →
            ¬ Filter.Tendsto (fun t : ℕ => iterShortcut t n) Filter.atTop Filter.atTop) ∧
          (∀ S x_min : ℕ, 1 ≤ S → max 3 X₀ ≤ x_min →
            iterShortcut S x_min = x_min → (∀ t : ℕ, x_min ≤ iterShortcut t x_min) → False) ∧
          ((∀ x : ℕ, 2 ≤ x → x < X₀ → ∃ t : ℕ, iterShortcut t x < x) →
            ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, iterShortcut t n = 1)) ∧
    (∀ {k : ℕ} {c : ℤ} {u r : ℕ → ℕ} {q : ℕ → ℤ},
      (∀ j : ℕ, j ≤ k → 1 ≤ q j) →
      (∀ j : ℕ, j < k → 1 ≤ r j) →
      (∀ j : ℕ, j < k →
        (2 : ℤ) ^ (r j + u (j + 1)) * q (j + 1) - (3 : ℤ) ^ (u j) * q j =
          c * ((2 : ℤ) ^ (r j) - 1)) →
      let R := ∑ j ∈ Finset.range k, (r j + u (j + 1))
      let U := ∑ j ∈ Finset.range k, u j
      let Λ := (R : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3 + Real.log ((q k : ℝ) / (q 0 : ℝ))
      ((2 : ℝ) ^ R * (q k : ℝ)) / ((3 : ℝ) ^ U * (q 0 : ℝ)) =
          ∏ j ∈ Finset.range k,
            (1 + (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) / ((3 : ℝ) ^ (u j) * (q j : ℝ))) ∧
        (1 ≤ k → 0 < c →
          0 < Λ ∧
            Λ ≤ ∑ j ∈ Finset.range k,
              (c : ℝ) * ((2 : ℝ) ^ (r j) - 1) / ((3 : ℝ) ^ (u j) * (q j : ℝ)) ∧
            ((∀ j : ℕ, j < k → 2 * c ≤ (2 : ℤ) ^ (u (j + 1)) * q (j + 1)) →
              Λ < ∑ j ∈ Finset.range k,
                (2 * (c : ℝ)) / ((2 : ℝ) ^ (u (j + 1)) * (q (j + 1) : ℝ)))) ∧
        (1 ≤ k → c < 0 → Λ < 0)) ∧
    (∀ {c x₀ B L : ℕ}, 1 ≤ c → c % 2 = 1 → 1 ≤ x₀ → x₀ + c ≤ B → 1 ≤ L →
      IsStrictBallotWord L (offsetWord (c : ℤ) (x₀ : ℤ)) →
      ∑ t ∈ (Finset.range L).filter (fun t => offsetWord (c : ℤ) (x₀ : ℤ) t = false),
          (c : ℝ) / ((iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) : ℝ) + 2 * (c : ℝ)) <
        Real.log (((B : ℝ) * ((L : ℝ) + 3)) / (3 * ((x₀ : ℝ) + (c : ℝ))))) ∧
    (∀ {k H : ℕ} {c : ℤ} {u r : ℕ → ℕ} {q : ℕ → ℤ} {E : ℝ},
      1 ≤ k → 0 < c →
      (∀ j : ℕ, j ≤ k → 1 ≤ q j) →
      (∀ j : ℕ, j < k → 1 ≤ r j) →
      (∀ j : ℕ, j < k →
        (2 : ℤ) ^ (r j + u (j + 1)) * q (j + 1) - (3 : ℤ) ^ (u j) * q j =
          c * ((2 : ℤ) ^ (r j) - 1)) →
      (∀ j : ℕ, j < k → (2 : ℝ) ^ H ≤ (2 : ℝ) ^ (u (j + 1)) * (q (j + 1) : ℝ)) →
      2 * (c : ℝ) ≤ (2 : ℝ) ^ H →
      Real.exp (-E) ≤
        |((∑ j ∈ Finset.range k, (r j + u (j + 1)) : ℕ) : ℝ) * Real.log 2 -
          ((∑ j ∈ Finset.range k, u j : ℕ) : ℝ) * Real.log 3 +
          Real.log ((q k : ℝ) / (q 0 : ℝ))| →
      (H : ℝ) * Real.log 2 < E + Real.log (2 * (c : ℝ) * (k : ℝ))) :=
  ⟨wu_horizon_aperiodic_strict_ballot_collatz_reduction,
   fun hq hr hrec => arbitrary_k_run_pair_multiplicative_telescoping hq hr hrec,
   fun hc hco hx hs hL hst =>
     positive_offset_strict_ballot_reciprocal_state_sum_lt_log hc hco hx hs hL hst,
   fun hk hcp hq hr hrec hplat h2c h3l =>
     arbitrary_k_high_plateau_three_log_height_ceiling hk hcp hq hr hrec hplat h2c h3l⟩

end

end CollatzAnalytic.AperiodicReductionAndArbitraryKTelescopingCore

-- APAF Bioinformatics | AperiodicReductionAndArbitraryKTelescopingCore.lean | Approved | 2026-12-19
