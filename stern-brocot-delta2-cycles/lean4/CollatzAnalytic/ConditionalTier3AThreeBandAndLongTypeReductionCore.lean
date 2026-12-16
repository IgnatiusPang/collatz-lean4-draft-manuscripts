/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.R545ThreeBandSublinearResidenceAndBranch2UnconditionalCore
import CollatzAnalytic.Branch3ShortExcursionL4CollapseAndBaseShellPinchCore
import CollatzAnalytic.DE0166SingleExcursionABCBarrierAndPairDifferenceCore
import CollatzAnalytic.EffectiveABCCompositeParsevalAndTier3ASynthesisCore

/-!
# Conditional Tier 3A Three-Band Closure & Log-Scale Branch-3 Reduction (`Track 79D`, `#528`)

Unifies Tracks 79A–79C (`#525`–`#527`) with `#426`'s `EffectiveABC` radical growth to sharpen the
remaining `[X₀, 2 * X₀)` Branch-3 gap:

1. **Log-Scale Unique-Fibre Dichotomy (`0` Premises):**
   Instantiates `#524` at `L₀ = Nat.log 2 X₀ + 1`: since `X₀ < 2 ^ L₀`, `1 + X₀ / 2 ^ L₀ = 1`,
   forcing either `E_shell ≤ 2 * |E_mid_short|` (`L_e ≤ Nat.log 2 X₀`) or `E_shell ≤ 2 * |T_very_long|`
   (`L_e > Nat.log 2 X₀`, at most ONE excursion per type).
2. **Intermediate Return Carry-Ratio Lock (`0` Premises):**
   Every return excursion `x, x_next ∈ [X₀, 2 * X₀)` of length `1 ≤ L ≤ Nat.log 2 X₀` (with
   `C + 2 ^ L ≤ 2 ^ (L - K) * 3 ^ K`) satisfies both `3 ^ K < 2 ^ (L + 1)` and `2 ^ L < 3 ^ (K + 1)`,
   pinning `3 ^ K / 2 ^ L ∈ (1 / 3, 2)`.
3. **Campaign 79 Synthesis (`#528`):**
   Packages `#525` (unconditional `R = 5.45` three-band `[1, 35]` Branch-2 closure), `#526`
   (`L₀ = 4` short-excursion collapse), `#527` (`DE-0166` + pair-difference carry cancellation),
   and `#426`'s `EffectiveABC` composite radical surplus for Campaign 80's master theorem in `Part3.lean`.
-/

namespace CollatzAnalytic.ConditionalTier3AThreeBandAndLongTypeReductionCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.CompositeModulusSkewProductAndCRTBase
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.LowShellBranch3NonMonochromaticSwitchingAndShortExcursionDichotomyCore
open CollatzAnalytic.R545ThreeBandSublinearResidenceAndBranch2UnconditionalCore
open CollatzAnalytic.Branch3ShortExcursionL4CollapseAndBaseShellPinchCore
open CollatzAnalytic.DE0166SingleExcursionABCBarrierAndPairDifferenceCore
open CollatzAnalytic.EffectiveABCCompositeParsevalAndTier3ASynthesisCore

/-! ## 1. Log-Scale Unique-Fibre Dichotomy (`0` Premises) -/

/-- Instantiating `#524` at `L₀ = Nat.log 2 X₀ + 1` makes `X₀ / 2 ^ L₀ = 0` (`X₀ < 2 ^ L₀`),
yielding `E_shell ≤ 2 * E_mid_short.card ∨ E_shell ≤ 2 * T_very_long.card`. -/
theorem long_return_log_threshold_unique_fibre {E_shell X₀ : ℕ} (hX₀ : 1 ≤ X₀)
    (L K C x_start : Fin E_shell → ℕ)
    (hx_bd : ∀ e, X₀ ≤ x_start e ∧ x_start e < 2 * X₀)
    (hfib : ∀ t : ℕ × ℕ × ℕ,
      let S_t := (Finset.univ : Finset (Fin E_shell)).filter (fun e => (L e, K e, C e) = t)
      Set.InjOn x_start (S_t : Set (Fin E_shell)) ∧
      ∃ f : ℕ → ℕ, (∀ e ∈ S_t, X₀ ≤ f (x_start e) ∧ f (x_start e) < 2 * X₀) ∧
        (∀ e ∈ S_t, 2 ^ t.1 * f (x_start e) = 3 ^ t.2.1 * x_start e + t.2.2)) :
    let L₀ := Nat.log 2 X₀ + 1
    let E_mid_short := (Finset.univ : Finset (Fin E_shell)).filter (fun e => L e < L₀)
    let E_very_long := (Finset.univ : Finset (Fin E_shell)).filter (fun e => L₀ ≤ L e)
    let T_very_long := E_very_long.image (fun e => (L e, K e, C e))
    E_shell ≤ 2 * E_mid_short.card ∨ E_shell ≤ 2 * T_very_long.card := by
  intro L₀ E_mid_short E_very_long T_very_long
  have hd := branch3_short_excursion_band_or_distinct_type_dichotomy.2.2
    (X₀ := X₀) (L₀ := L₀) hX₀ (by dsimp [L₀]; omega) L K C x_start hx_bd hfib
  rcases hd with ⟨hsh, _⟩ | hlg
  · exact Or.inl hsh
  · right
    have hX_lt : X₀ < 2 ^ L₀ := Nat.lt_pow_succ_log_self (by decide) X₀
    have hdiv0 : X₀ / 2 ^ L₀ = 0 := Nat.div_eq_of_lt hX_lt
    rw [hdiv0, add_zero, mul_one] at hlg
    exact hlg

/-! ## 2. Intermediate Return Carry-Ratio Lock (`0` Premises) -/

/-- Every return excursion (`1 ≤ L ≤ Nat.log 2 X₀`, `x, x_next ∈ [X₀, 2 * X₀)`) satisfying
`2 ^ L * x_next = 3 ^ K * x + C` and `C + 2 ^ L ≤ 2 ^ (L - K) * 3 ^ K` (`K ≤ L`) pins the power ratio
into `(1 / 3, 2)`: `3 ^ K < 2 ^ (L + 1)` and `2 ^ L < 3 ^ (K + 1)`. -/
theorem intermediate_return_carry_ratio_lock {X₀ L K C x x_next : ℕ}
    (hX₀ : 1 ≤ X₀) (hL_log : L ≤ Nat.log 2 X₀) (_hKL : K ≤ L)
    (hx_lo : X₀ ≤ x) (hx_hi : x < 2 * X₀)
    (hxn_lo : X₀ ≤ x_next) (hxn_hi : x_next < 2 * X₀)
    (heq : 2 ^ L * x_next = 3 ^ K * x + C)
    (hC_ub : C + 2 ^ L ≤ 2 ^ (L - K) * 3 ^ K) :
    3 ^ K < 2 ^ (L + 1) ∧ 2 ^ L < 3 ^ (K + 1) := by
  have hup : 3 ^ K < 2 ^ (L + 1) := by
    have hmul : 3 ^ K * X₀ < 2 ^ (L + 1) * X₀ := calc
      3 ^ K * X₀ ≤ 3 ^ K * x := Nat.mul_le_mul_left _ hx_lo
      _ ≤ 3 ^ K * x + C := Nat.le_add_right _ _
      _ = 2 ^ L * x_next := heq.symm
      _ < 2 ^ L * (2 * X₀) := Nat.mul_lt_mul_of_pos_left hxn_hi (pow_pos (by decide) L)
      _ = 2 ^ (L + 1) * X₀ := by rw [pow_succ']; ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h2L_le_X0 : 2 ^ L ≤ X₀ :=
    (Nat.pow_le_pow_right (by decide) hL_log).trans (Nat.pow_log_le_self 2 (by omega))
  have h2LK_lt : 2 ^ (L - K) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (Nat.sub_le L K)
  have hC_strict : C < 2 ^ (L - K) * 3 ^ K := by
    have h2pos : 0 < 2 ^ L := pow_pos (by decide) L
    omega
  have hlo : 2 ^ L < 3 ^ (K + 1) := by
    have hmul : 2 ^ L * X₀ < 3 ^ (K + 1) * X₀ := calc
      2 ^ L * X₀ ≤ 2 ^ L * x_next := Nat.mul_le_mul_left _ hxn_lo
      _ = 3 ^ K * x + C := heq
      _ < 3 ^ K * (2 * X₀) + 2 ^ (L - K) * 3 ^ K := by
          have h1 : 3 ^ K * x < 3 ^ K * (2 * X₀) := Nat.mul_lt_mul_of_pos_left hx_hi (pow_pos (by decide) K)
          omega
      _ ≤ 3 ^ K * (2 * X₀) + X₀ * 3 ^ K := by
          have h2 : 2 ^ (L - K) * 3 ^ K ≤ X₀ * 3 ^ K := Nat.mul_le_mul_right _ (h2LK_lt.trans h2L_le_X0)
          omega
      _ = 3 ^ (K + 1) * X₀ := by rw [pow_succ']; ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  exact ⟨hup, hlo⟩

/-! ## 3. Principal Declaration `#528`: Campaign 79 Synthesis Suite -/

/-- **Principal Declaration `#528` (`Track 79D`: Conditional Tier 3A Three-Band & Branch-3 Suite):**
Unifies all Campaign 79 reductions ready for Campaign 80's top-level `Part3.lean` theorem:
1. Unconditional `R = 5.45` three-band Branch-2 closure (`#525`) from `TwoThreeLogIrrationalityExponentTwo`.
2. `L₀ = 4` short-excursion `< 32 X₀ ≤ 35 X₀` base-shell collapse (`#526`).
3. `DE-0166` barrier & same-type pair-difference carry cancellation (`#527`).
4. `L₀ = Nat.log 2 X₀ + 1` unique-fibre dichotomy & `(1 / 3, 2)` carry-ratio lock (`#528`).
5. `EffectiveABCHypothesis` composite radical power-of-`2` lower bound (`#426`). -/
theorem conditional_tier3a_r545_three_band_and_branch3_reduction_suite
    (hmu : TwoThreeLogIrrationalityExponentTwo) (habc : EffectiveABCHypothesis) :
    (∃ C_band : ℝ, 0 < C_band ∧
      ∀ {S x_min : ℕ}, 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        let W := hoverBoxScale x_min 35 + 128
        let I_deep_orbit := (Finset.range S).filter (fun t =>
          ∀ j < W, (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
            (iterShortcut (t + j) x_min : ℝ) ≤ 35 * (x_min : ℝ))
        ∀ {c_deep : ℝ}, 0 < c_deep → c_deep * (S : ℝ) ≤ (I_deep_orbit.card : ℝ) →
          ∃ (M_cross : ℕ) (w : Fin M_cross → ℕ),
            (∀ i, w i ∈ I_deep_orbit ∧ w i + W ≤ S) ∧
            (∀ i j : Fin M_cross, i < j → w i + W ≤ w j) ∧
            (∀ i, ∃ u < W, ∃ v < W, u ≠ v ∧
              2 * iterShortcut (w i + v) x_min < iterShortcut (w i + u) x_min) ∧
            c_deep * (S : ℝ) - 3 * C_band * (S : ℝ) ^ (993 / 1000 : ℝ) ≤
              2 * (W : ℝ) * (M_cross : ℝ) + (W : ℝ)) ∧
    (∀ {E_shell X₀ : ℕ}, 1 ≤ X₀ →
      ∀ (L K C x_start : Fin E_shell → ℕ),
      (∀ e, X₀ ≤ x_start e ∧ x_start e < 2 * X₀) →
      (∀ t : ℕ × ℕ × ℕ,
        let S_t := (Finset.univ : Finset (Fin E_shell)).filter (fun e => (L e, K e, C e) = t)
        Set.InjOn x_start (S_t : Set (Fin E_shell)) ∧
        ∃ f : ℕ → ℕ, (∀ e ∈ S_t, X₀ ≤ f (x_start e) ∧ f (x_start e) < 2 * X₀) ∧
          (∀ e ∈ S_t, 2 ^ t.1 * f (x_start e) = 3 ^ t.2.1 * x_start e + t.2.2)) →
      let L₀ := Nat.log 2 X₀ + 1
      let E_mid_short := (Finset.univ : Finset (Fin E_shell)).filter (fun e => L e < L₀)
      let E_very_long := (Finset.univ : Finset (Fin E_shell)).filter (fun e => L₀ ≤ L e)
      let T_very_long := E_very_long.image (fun e => (L e, K e, C e))
      E_shell ≤ 2 * E_mid_short.card ∨ E_shell ≤ 2 * T_very_long.card) ∧
    (∀ {X₀ L K C x x_next : ℕ}, 1 ≤ X₀ → L ≤ Nat.log 2 X₀ → K ≤ L →
      X₀ ≤ x → x < 2 * X₀ → X₀ ≤ x_next → x_next < 2 * X₀ →
      2 ^ L * x_next = 3 ^ K * x + C → C + 2 ^ L ≤ 2 ^ (L - K) * 3 ^ K →
      3 ^ K < 2 ^ (L + 1) ∧ 2 ^ L < 3 ^ (K + 1)) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ c_ε : ℝ, 0 < c_ε ∧ ∀ P m : ℕ, 1 ≤ P → 1 ≤ m →
      c_ε * ((2 : ℝ) ^ P) ^ (1 / (1 + ε)) ≤ (radNat (absTwoThreeDiff P m) : ℝ)) :=
  ⟨(branch3_l4_short_excursion_collapse_and_long_type_dichotomy hmu).2.2,
   fun hX₀ L K C x_start hx_bd hfib => long_return_log_threshold_unique_fibre hX₀ L K C x_start hx_bd hfib,
   fun hX₀ hL hKL hx1 hx2 hn1 hn2 heq hCub =>
     intermediate_return_carry_ratio_lock hX₀ hL hKL hx1 hx2 hn1 hn2 heq hCub,
   fun hε => effective_abc_composite_radical_pow_two_lower_bound habc hε⟩

end CollatzAnalytic.ConditionalTier3AThreeBandAndLongTypeReductionCore

-- APAF Bioinformatics | ConditionalTier3AThreeBandAndLongTypeReductionCore.lean | Approved | 2026-12-17
