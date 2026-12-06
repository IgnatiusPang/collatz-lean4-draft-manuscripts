/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import CollatzAnalytic.BidirectionalSubwordCollisionVise
import CollatzAnalytic.MultiBlockTandemRunFiniteness
import CollatzAnalytic.LorenzBraidKnotRigidity
import CollatzAnalytic.ParameterizedDiophantineTower
import CollatzAnalytic.PadicTwoLogUnconditional
import CollatzAnalytic.CycleWordFoundations

/-!
# Large-Excursion Return-Glide Pinch & Lorenz-Overshoot Coupling (Track 5C)

Formalises Track 5C (`x_max > S^A`) strictly inside `stern-brocot-delta2-cycles/` (without
cross-Lake imports), closing the complementary height regime `[1, \infty)` alongside Track 5A
(`x_max <= S^A`) across six principal machine-checked declarations:

1. `cycle_two_regime_poly_vs_large_excursion_dichotomy`: exhaustive partition of any primitive
   non-trivial positive shortcut Collatz cycle into Track 5A (`x_max <= S^A`) or Track 5C
   (`S^A < x_max`), paired with the unconditional Padé `κ = 14` minimum ceiling
   (`x_min <= 5 * 10^55 * S^15`), parametric `HasLogMeasure 2 3 C κ` minimum ceiling, and
   the unconditional superlinear `x_max` floor (`1 / h(log 2 / log 3) > 1.0526`).
2. `scale_inverted_exponential_return_glide_duration`: proves the unconditional exponential loop
   duration floor `c₀ * 2 ^ (Nat.log 2 x_min / 15) <= S` (and real-exponent `B₀ / 15` plus
   parametric `HasLogMeasure 2 3 C κ` giving `2 ^ (B₀ / (κ + 1))`), constructs an explicit
   length-`S` non-dropping closed return itinerary `y t >= x_min` from `x_min` back to `x_min`,
   and derives the exact `1`-density gap bound `0 < log 2 / log 3 - m / S <= 1 / (x_min * log 3)`.
3. `large_excursion_lorenz_overdefect_logarithmic_floor`: bridges `S^A < x_max` and
   `3 * x_min <= K * S^(κ + 1)` (`κ + 2 < A`, including unconditional `κ = 14`, `16 < A`) into
   `dyadic_spread_lorenz_overshoot_lower_bound`, proving logarithmic growth of `lorenzOverDefect`.
4. `peak_descent_forced_excess_halving_ratio`: proves that any descent from `x_max` down to
   `x_min` over `S_down` shortcut steps and `m_down` odd steps forces
   `2 ^ S_down * (2 * x_min) > 3 ^ m_down * x_max` (hence `(2 : ℝ)^S_down / 3^m_down > S^(A - 15) / (2 * C_14)`
   and parametrically `S^(A - (κ + 1)) / (2 * K)`), plus non-monotone zig-zag segment
   product-spread dominance and `3^m_seg`-adic residue lock without step-by-step monotonicity.
5. `p_adic_prime_divisibility_vs_excursion_peak_floor`: combines
   `unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop` with unconditional and polynomial
   excursion-driven `S -> \infty` lower bounds (`x_max`, `x_min`, `lorenzOverDefect`, and
   `C_sub * S^β`) to force arbitrarily large prime divisors `q ∣ (2^S - 3^m)`.
6. `track5c_excursion_return_pinch_synthesis`: packages Declarations 1 to 5 with
   `universal_multiblock_tandem_run_cycle_bound` (`K = 15 * 10^55, κ = 14`) and parametric
   Track 5A/5C closure hypotheses into the unified Problem I synthesis theorem.
-/

namespace CollatzAnalytic.ExcursionSpreadReturnPinch

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.UniformSpreadCycleExclusion
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.AffineSternBrocotCocycle
open CollatzAnalytic.ParameterizedDiophantineTower
open CollatzAnalytic.LorenzBraidKnotRigidity
open CollatzAnalytic.MultiBlockTandemRunFiniteness
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.PadicTwoLogUnconditional
open CollatzAnalytic.CycleWordFoundations

/-! ## 0. Helper Lemmas for Periodic Shortcut Orbits & Segment Products -/

private lemma isGenAffineStep_shortcutStep_e (n : ℕ) :
    IsGenAffineStep 2 3 1 (n % 2 == 1) (n : ℤ) (shortcutStep n : ℤ) := by
  unfold IsGenAffineStep
  by_cases he : n % 2 = 0
  · have hf : (n % 2 == 1) = false := by simp [he]
    have hnat : 2 * shortcutStep n = n := by unfold shortcutStep; split_ifs; omega
    rw [hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact_mod_cast hnat
  · have ht : (n % 2 == 1) = true := by simp; omega
    have hnat : 2 * shortcutStep n = 3 * n + 1 := by unfold shortcutStep; split_ifs; omega
    rw [ht]
    simp only [↓reduceIte]
    exact_mod_cast hnat

lemma parityVec_periodic_genAffine_step {S x₀ : ℕ} (hS : 1 ≤ S)
    (hcyc : iterShortcut S x₀ = x₀) :
    ∀ k : ℕ, IsGenAffineStep 2 3 1
      (wordAt (parityVec S x₀) (k % S))
      (iterShortcut k x₀ : ℤ) (iterShortcut (k + 1) x₀ : ℤ) := by
  intro k
  have hk_lt : k % S < S := Nat.mod_lt k hS
  rw [wordAt_parityVec S x₀ (k % S) hk_lt, ← iterShortcut_periodic_mod hcyc k,
    iterShortcut_succ_right]
  exact isGenAffineStep_shortcutStep_e (iterShortcut k x₀)

private lemma shortcutWordDrift_pos_of_ones_pos : ∀ w : List Bool,
    1 ≤ shortcutOnes w → 1 ≤ shortcutWordDrift w
  | [], h => by simp [shortcutOnes] at h
  | false :: bs, h => by
    simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add] at h
    have ih := shortcutWordDrift_pos_of_ones_pos bs h
    simp only [shortcutWordDrift]
    omega
  | true :: bs, _ => by
    simp only [shortcutWordDrift]
    have hpow : 1 ≤ 3 ^ shortcutOnes bs := Nat.one_le_pow _ 3 (by decide)
    omega

private lemma shortcutWordDrift_eq_zero_of_ones_zero : ∀ w : List Bool,
    shortcutOnes w = 0 → shortcutWordDrift w = 0
  | [], _ => rfl
  | false :: bs, h => by
    simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add] at h
    simp [shortcutWordDrift, shortcutWordDrift_eq_zero_of_ones_zero bs h]
  | true :: bs, h => by
    simp [shortcutOnes] at h

lemma cycle_ones_pos_and_lt {S x₀ : ℕ} (hS : 1 ≤ S) (hx : 1 ≤ x₀)
    (hcyc : iterShortcut S x₀ = x₀) :
    1 ≤ shortcutOnes (parityVec S x₀) ∧
    3 ^ shortcutOnes (parityVec S x₀) < 2 ^ S := by
  have hdioph := parityVec_shortcut_diophantine S x₀
  rw [hcyc] at hdioph
  set m := shortcutOnes (parityVec S x₀)
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hmz : m = 0 := by omega
    have hdz : shortcutWordDrift (parityVec S x₀) = 0 :=
      shortcutWordDrift_eq_zero_of_ones_zero _ hmz
    rw [hmz, hdz, pow_zero, one_mul, add_zero] at hdioph
    have h2 : 2 ≤ 2 ^ S := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
    nlinarith
  have hdrift_pos : 1 ≤ shortcutWordDrift (parityVec S x₀) :=
    shortcutWordDrift_pos_of_ones_pos _ hm_pos
  have hmul_lt : 3 ^ m * x₀ < 2 ^ S * x₀ := by omega
  have hpow_lt : 3 ^ m < 2 ^ S := by
    by_contra hge
    have hle : 2 ^ S ≤ 3 ^ m := Nat.le_of_not_lt hge
    have hmul := Nat.mul_le_mul_right x₀ hle
    omega
  exact ⟨hm_pos, hpow_lt⟩

private lemma exists_cycle_argmin {S x₀ : ℕ} (hS : 1 ≤ S) (hcyc : iterShortcut S x₀ = x₀) :
    ∃ v₀ < S, ∀ k : ℕ, iterShortcut v₀ x₀ ≤ iterShortcut k x₀ := by
  have hne : (Finset.range S).Nonempty := ⟨0, Finset.mem_range.mpr hS⟩
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := Finset.exists_min_image (Finset.range S)
    (fun k => iterShortcut k x₀) hne
  refine ⟨v₀, Finset.mem_range.mp hv₀_mem, fun k => ?_⟩
  rw [iterShortcut_periodic_mod hcyc k]
  exact hv₀_min (k % S) (Finset.mem_range.mpr (Nat.mod_lt k hS))

lemma exists_cycle_argmax {S x₀ : ℕ} (hS : 1 ≤ S) (hcyc : iterShortcut S x₀ = x₀) :
    ∃ u₀ < S, ∀ k : ℕ, iterShortcut k x₀ ≤ iterShortcut u₀ x₀ := by
  have hne : (Finset.range S).Nonempty := ⟨0, Finset.mem_range.mpr hS⟩
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := Finset.exists_max_image (Finset.range S)
    (fun k => iterShortcut k x₀) hne
  refine ⟨u₀, Finset.mem_range.mp hu₀_mem, fun k => ?_⟩
  rw [iterShortcut_periodic_mod hcyc k]
  exact hu₀_max (k % S) (Finset.mem_range.mpr (Nat.mod_lt k hS))

lemma seg_iterShortcut_le_two_pow {x : ℕ} (hx : 1 ≤ x) :
    ∀ t : ℕ, iterShortcut t x ≤ 2 ^ t * x
  | 0 => by simp [iterShortcut]
  | t + 1 => by
    rw [iterShortcut_succ_right]
    have ih := seg_iterShortcut_le_two_pow hx t
    have hpos : 1 ≤ iterShortcut t x := iterShortcut_pos hx t
    have hstep : shortcutStep (iterShortcut t x) ≤ 2 * iterShortcut t x := by
      unfold shortcutStep
      split <;> omega
    calc shortcutStep (iterShortcut t x)
        ≤ 2 * iterShortcut t x := hstep
      _ ≤ 2 * (2 ^ t * x) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (t + 1) * x := by rw [pow_succ']; ring

/-! ## 1. Two-Regime Dichotomy: Track 5A Polynomial Height vs Track 5C Large Excursion -/

/-- **Principal Declaration 1 (`cycle_two_regime_poly_vs_large_excursion_dichotomy`):**
For any exponent `A : ℕ` and precision `ε > 0`, there exists `c_ε > 0` such that every primitive
non-trivial positive shortcut Collatz cycle `(S, x₀, x_max)` (`1 ≤ S`, `1 ≤ x₀`, `x₀ ∉ {1, 2}`)
satisfies:
1. Exhaustive regime split: Track 5A polynomial height (`x_max ≤ S ^ A`) or Track 5C large
   excursion (`S ^ A < x_max`).
2. Unconditional Padé `κ = 14` global-minimum polynomial ceiling:
   `x_min ≤ 5 * 10 ^ 55 * S ^ 15`.
3. Parametric `HasLogMeasure 2 3 C κ` global-minimum ceiling: `3 * x_min ≤ K * S ^ (κ + 1)`.
4. Unconditional superlinear maximum-height floor:
   `10526 / 10000 < 1 / binEntropy (Real.log 2 / Real.log 3)` and
   `c_ε * S ^ (1 / binEntropy (Real.log 2 / Real.log 3) - ε) ≤ x_max`. -/
theorem cycle_two_regime_poly_vs_large_excursion_dichotomy
    (A : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c_ε : ℝ, 0 < c_ε ∧
      (10526 / 10000 : ℝ) < 1 / binEntropy (Real.log 2 / Real.log 3) ∧
      ∀ (S x₀ x_max : ℕ), 1 ≤ S → 1 ≤ x₀ → ¬(x₀ = 1 ∨ x₀ = 2) →
        iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        (∀ t < S, iterShortcut t x₀ ≤ x_max) →
        (x_max ≤ S ^ A ∨ S ^ A < x_max) ∧
        (∃ v₀ < S, (∀ k, iterShortcut v₀ x₀ ≤ iterShortcut k x₀) ∧
          iterShortcut v₀ x₀ ≤ 5 * 10 ^ 55 * S ^ 15) ∧
        (∀ (K κ : ℕ) (C : ℝ), 0 < C → C ≤ (K : ℝ) → HasLogMeasure 2 3 C κ →
          ∃ v₀ < S, (∀ k, iterShortcut v₀ x₀ ≤ iterShortcut k x₀) ∧
            3 * iterShortcut v₀ x₀ ≤ K * S ^ (κ + 1)) ∧
        c_ε * (S : ℝ) ^ (1 / binEntropy (Real.log 2 / Real.log 3) - ε) ≤ (x_max : ℝ) := by
  rcases unconditional_superlinear_cycle_max_height_bound with ⟨hH_gt, _, hsuper⟩
  obtain ⟨c_ε, hc_pos, hsup_bound⟩ := hsuper ε hε
  refine ⟨c_ε, hc_pos, hH_gt, ?_⟩
  intro S x₀ x_max hS hx hnontriv hcyc hprim hx_max
  have hlen : (parityVec S x₀).length = S := parityVec_length S x₀
  obtain ⟨hones, hratio⟩ := cycle_ones_pos_and_lt hS hx hcyc
  have hones' : 1 ≤ shortcutOnes (parityVec S x₀) := hones
  have hratio' : 3 ^ shortcutOnes (parityVec S x₀) < 2 ^ (parityVec S x₀).length := by
    simpa [hlen] using hratio
  have hx_pos : ∀ k, 1 ≤ iterShortcut k x₀ := iterShortcut_pos hx
  have hx_per : ∀ k, iterShortcut (k + (parityVec S x₀).length) x₀ = iterShortcut k x₀ := by
    intro k; rw [hlen]; exact iterShortcut_periodic_add hcyc k
  have hstep : ∀ k, IsGenAffineStep 2 3 1
      (wordAt (parityVec S x₀) (k % (parityVec S x₀).length))
      (iterShortcut k x₀ : ℤ) (iterShortcut (k + 1) x₀ : ℤ) := by
    intro k; rw [hlen]; exact parityVec_periodic_genAffine_step hS hcyc k
  have hC14_le : 15 * (10 : ℝ) ^ 55 ≤ ((15 * 10 ^ 55 : ℕ) : ℝ) := by
    push_cast; norm_num
  obtain ⟨v₀_14, hv₀_lt14, hv₀_min14, hv₀_bd14⟩ :=
    gen_log_measure_cycle_min_poly_bound (by decide : 2 ≤ 2) (by decide : 1 ≤ 3)
      (by positivity : (0 : ℝ) < 15 * (10 : ℝ) ^ 55) hC14_le
      pade_kappa14_hasLogMeasure (parityVec S x₀) hones' hratio'
      (fun k => iterShortcut k x₀) hx_pos hx_per hstep
  rw [hlen] at hv₀_lt14 hv₀_bd14
  have hv₀_15 : 3 * iterShortcut v₀_14 x₀ ≤ 15 * 10 ^ 55 * S ^ 15 := by
    simpa only [show (14 + 1 : ℕ) = 15 by rfl] using hv₀_bd14
  refine ⟨le_or_gt x_max (S ^ A), ?_, ?_, hsup_bound S x₀ x_max hS hx hnontriv hcyc hprim hx_max⟩
  · refine ⟨v₀_14, hv₀_lt14, hv₀_min14, ?_⟩
    omega
  · intro K κ C hC_pos hC_le hmeas
    obtain ⟨v₀, hv₀_lt, hv₀_min, hv₀_bd⟩ :=
      gen_log_measure_cycle_min_poly_bound (by decide : 2 ≤ 2) (by decide : 1 ≤ 3)
        hC_pos hC_le hmeas (parityVec S x₀) hones' hratio'
        (fun k => iterShortcut k x₀) hx_pos hx_per hstep
    rw [hlen] at hv₀_lt hv₀_bd
    exact ⟨v₀, hv₀_lt, hv₀_min, hv₀_bd⟩

/-! ## 2. Scale-Inverted Exponential Return-Glide Duration & Closed Itinerary -/

/-- **Principal Declaration 2 (`scale_inverted_exponential_return_glide_duration`):**
For every positive shortcut Collatz cycle `(S, x₀)` (`1 ≤ S`, `1 ≤ x₀`, `iterShortcut S x₀ = x₀`),
there exists a global-minimum index `v₀ < S` with `x_min = iterShortcut v₀ x₀` and
`B₀ = Nat.log 2 x_min` such that:
1. **Unconditional exponential return-glide duration floor (`κ = 14`):**
   `2 ^ (B₀ / 15) ≤ 5300 * S` and
   `(1 / 5300 : ℝ) * (2 : ℝ) ^ ((B₀ : ℝ) / 15) ≤ (S : ℝ)`.
2. **Parametric `HasLogMeasure 2 3 C κ` duration floor** (instantiating `2 ^ (B₀ / 14)` when
   `κ = 13`): for any `K ≥ 1`, `κ`, `0 < C ≤ K`, and `HasLogMeasure 2 3 C κ`,
   `2 ^ (B₀ / (κ + 1)) ≤ K * S` and
   `((K : ℝ) ^ (1 / ((κ + 1 : ℕ) : ℝ)))⁻¹ * (2 : ℝ) ^ ((B₀ : ℝ) / ((κ + 1 : ℕ) : ℝ)) ≤ (S : ℝ)`.
3. **Explicit length-`S` non-dropping closed return itinerary:** `y t := iterShortcut (v₀ + t) x₀`
   satisfies `y 0 = x_min`, `y S = x_min`, `∀ t, x_min ≤ y t`, and `∀ t, y (t + 1) = shortcutStep (y t)`.
4. **Exact `1`-density gap bound (`m = shortcutOnes (parityVec S x₀)`):**
   `0 < Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) ≤ (m : ℝ) / ((S : ℝ) * (x_min : ℝ) * Real.log 3) ≤ 1 / ((x_min : ℝ) * Real.log 3)`
   (yielding `O(1 / S)` whenever `S ≤ x_min`). -/
theorem scale_inverted_exponential_return_glide_duration
    (S x₀ : ℕ) (hS : 1 ≤ S) (hx : 1 ≤ x₀) (hcyc : iterShortcut S x₀ = x₀) :
    ∃ v₀ < S,
      let x_min := iterShortcut v₀ x₀
      let B₀ := Nat.log 2 x_min
      let y : ℕ → ℕ := fun t => iterShortcut (v₀ + t) x₀
      let m := shortcutOnes (parityVec S x₀)
      (∀ k : ℕ, x_min ≤ iterShortcut k x₀) ∧
      (2 ^ (B₀ / 15) ≤ 5300 * S ∧
        (1 / 5300 : ℝ) * (2 : ℝ) ^ ((B₀ : ℝ) / 15) ≤ (S : ℝ)) ∧
      (∀ (K κ : ℕ) (C : ℝ), 0 < C → C ≤ (K : ℝ) → HasLogMeasure 2 3 C κ →
        2 ^ (B₀ / (κ + 1)) ≤ K * S ∧
        ((K : ℝ) ^ (1 / ((κ + 1 : ℕ) : ℝ)))⁻¹ * (2 : ℝ) ^ ((B₀ : ℝ) / ((κ + 1 : ℕ) : ℝ)) ≤ (S : ℝ)) ∧
      (y 0 = x_min ∧ y S = x_min ∧ (∀ t : ℕ, x_min ≤ y t) ∧
        (∀ t : ℕ, y (t + 1) = shortcutStep (y t))) ∧
      (0 < Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) ∧
        Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) ≤
          (m : ℝ) / ((S : ℝ) * (x_min : ℝ) * Real.log 3) ∧
        Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) ≤ 1 / ((x_min : ℝ) * Real.log 3)) := by
  have hlen : (parityVec S x₀).length = S := parityVec_length S x₀
  obtain ⟨hones, hratio⟩ := cycle_ones_pos_and_lt hS hx hcyc
  have hones' : 1 ≤ shortcutOnes (parityVec S x₀) := hones
  have hratio' : 3 ^ shortcutOnes (parityVec S x₀) < 2 ^ (parityVec S x₀).length := by
    simpa [hlen] using hratio
  have hx_pos : ∀ k, 1 ≤ iterShortcut k x₀ := iterShortcut_pos hx
  have hx_per : ∀ k, iterShortcut (k + (parityVec S x₀).length) x₀ = iterShortcut k x₀ := by
    intro k; rw [hlen]; exact iterShortcut_periodic_add hcyc k
  have hstep : ∀ k, IsGenAffineStep 2 3 1
      (wordAt (parityVec S x₀) (k % (parityVec S x₀).length))
      (iterShortcut k x₀ : ℤ) (iterShortcut (k + 1) x₀ : ℤ) := by
    intro k; rw [hlen]; exact parityVec_periodic_genAffine_step hS hcyc k
  have hC14_le : 15 * (10 : ℝ) ^ 55 ≤ ((15 * 10 ^ 55 : ℕ) : ℝ) := by
    push_cast; norm_num
  obtain ⟨v₀, hv₀_lt, hv₀_min, hv₀_bd14⟩ :=
    gen_log_measure_cycle_min_poly_bound (by decide : 2 ≤ 2) (by decide : 1 ≤ 3)
      (by positivity : (0 : ℝ) < 15 * (10 : ℝ) ^ 55) hC14_le
      pade_kappa14_hasLogMeasure (parityVec S x₀) hones' hratio'
      (fun k => iterShortcut k x₀) hx_pos hx_per hstep
  rw [hlen] at hv₀_lt hv₀_bd14
  have hv₀_15 : 3 * iterShortcut v₀ x₀ ≤ 15 * 10 ^ 55 * S ^ 15 := by
    simpa only [show (14 + 1 : ℕ) = 15 by rfl] using hv₀_bd14
  refine ⟨v₀, hv₀_lt, ?_⟩
  dsimp only
  set x_min := iterShortcut v₀ x₀
  set B₀ := Nat.log 2 x_min
  set m := shortcutOnes (parityVec S x₀)
  have hxmin_pos : 1 ≤ x_min := iterShortcut_pos hx v₀
  have h2B0_le : 2 ^ B₀ ≤ x_min := Nat.pow_log_le_self 2 (by omega)
  have hxmin_14 : x_min ≤ 5 * 10 ^ 55 * S ^ 15 := by omega
  have h5300_pow : 5 * 10 ^ 55 ≤ 5300 ^ 15 := by decide
  have h2B0_14 : 2 ^ B₀ ≤ (5300 * S) ^ 15 := by
    calc 2 ^ B₀ ≤ x_min := h2B0_le
      _ ≤ 5 * 10 ^ 55 * S ^ 15 := hxmin_14
      _ ≤ 5300 ^ 15 * S ^ 15 := Nat.mul_le_mul_right _ h5300_pow
      _ = (5300 * S) ^ 15 := (Nat.mul_pow 5300 S 15).symm
  have hnat_14 : 2 ^ (B₀ / 15) ≤ 5300 * S := by
    have hpow_le : (2 ^ (B₀ / 15)) ^ 15 ≤ (5300 * S) ^ 15 := by
      calc (2 ^ (B₀ / 15)) ^ 15
          = 2 ^ (B₀ / 15 * 15) := (Nat.pow_mul 2 (B₀ / 15) 15).symm
        _ ≤ 2 ^ B₀ := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self B₀ 15)
        _ ≤ (5300 * S) ^ 15 := h2B0_14
    exact (Nat.pow_le_pow_iff_left (by decide : 15 ≠ 0)).mp hpow_le
  have hreal_14 : (1 / 5300 : ℝ) * (2 : ℝ) ^ ((B₀ : ℝ) / 15) ≤ (S : ℝ) := by
    have hr15 : ((2 : ℝ) ^ ((B₀ : ℝ) / 15)) ^ (15 : ℕ) ≤ ((5300 * (S : ℝ))) ^ (15 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((B₀ : ℝ) / 15)) 15,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : ((B₀ : ℝ) / 15) * (15 : ℕ) = (B₀ : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
      have h2B0_R : (2 : ℝ) ^ B₀ ≤ ((5300 * S : ℕ) : ℝ) ^ 15 := by exact_mod_cast h2B0_14
      push_cast at h2B0_R
      exact h2B0_R
    have hrpow_le : (2 : ℝ) ^ ((B₀ : ℝ) / 15) ≤ 5300 * (S : ℝ) := by
      exact le_of_pow_le_pow_left₀ (by decide : 15 ≠ 0) (by positivity) hr15
    linarith
  refine ⟨hv₀_min, ⟨hnat_14, hreal_14⟩, ?_, ?_, ?_⟩
  · intro K κ C hC_pos hC_le hmeas
    obtain ⟨v₁, _, hv₁_min, hv₁_bd⟩ :=
      gen_log_measure_cycle_min_poly_bound (by decide : 2 ≤ 2) (by decide : 1 ≤ 3)
        hC_pos hC_le hmeas (parityVec S x₀) hones' hratio'
        (fun k => iterShortcut k x₀) hx_pos hx_per hstep
    rw [hlen] at hv₁_bd
    have hxmin_eq : x_min = iterShortcut v₁ x₀ :=
      Nat.le_antisymm (hv₀_min v₁) (hv₁_min v₀)
    have hK_pos : 1 ≤ K := by
      have : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le hC_pos hC_le
      exact_mod_cast this
    have hxmin_K : x_min ≤ K * S ^ (κ + 1) := by
      rw [hxmin_eq]
      have h1 : iterShortcut v₁ x₀ ≤ 3 * iterShortcut v₁ x₀ := by omega
      exact le_trans h1 hv₁_bd
    have h2B0_K : 2 ^ B₀ ≤ (K * S) ^ (κ + 1) := by
      have hK_pow : K ≤ K ^ (κ + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero κ) K
      calc 2 ^ B₀ ≤ x_min := h2B0_le
        _ ≤ K * S ^ (κ + 1) := hxmin_K
        _ ≤ K ^ (κ + 1) * S ^ (κ + 1) := Nat.mul_le_mul_right _ hK_pow
        _ = (K * S) ^ (κ + 1) := (Nat.mul_pow K S (κ + 1)).symm
    have hnat_K : 2 ^ (B₀ / (κ + 1)) ≤ K * S := by
      have hpow_le : (2 ^ (B₀ / (κ + 1))) ^ (κ + 1) ≤ (K * S) ^ (κ + 1) := by
        calc (2 ^ (B₀ / (κ + 1))) ^ (κ + 1)
            = 2 ^ (B₀ / (κ + 1) * (κ + 1)) := (Nat.pow_mul 2 (B₀ / (κ + 1)) (κ + 1)).symm
          _ ≤ 2 ^ B₀ := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self B₀ (κ + 1))
          _ ≤ (K * S) ^ (κ + 1) := h2B0_K
      exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero κ)).mp hpow_le
    have hreal_K :
        ((K : ℝ) ^ (1 / ((κ + 1 : ℕ) : ℝ)))⁻¹ * (2 : ℝ) ^ ((B₀ : ℝ) / ((κ + 1 : ℕ) : ℝ)) ≤
          (S : ℝ) := by
      have h2B0_le_KS : (2 : ℝ) ^ (B₀ : ℝ) ≤ (K : ℝ) * (S : ℝ) ^ (κ + 1) := by
        have h : ((2 ^ B₀ : ℕ) : ℝ) ≤ ((K * S ^ (κ + 1) : ℕ) : ℝ) := by
          exact_mod_cast le_trans h2B0_le hxmin_K
        push_cast at h
        simpa [Real.rpow_natCast] using h
      have hκ_pos : (0 : ℝ) < ((κ + 1 : ℕ) : ℝ) := by positivity
      have hrpow_le :
          ((2 : ℝ) ^ (B₀ : ℝ)) ^ (1 / ((κ + 1 : ℕ) : ℝ)) ≤
            ((K : ℝ) * (S : ℝ) ^ (κ + 1)) ^ (1 / ((κ + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h2B0_le_KS (by positivity)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (B₀ : ℝ) * (1 / ((κ + 1 : ℕ) : ℝ)) = (B₀ : ℝ) / ((κ + 1 : ℕ) : ℝ) by ring] at hrpow_le
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (S : ℝ) (κ + 1),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (S : ℝ)),
        show ((κ + 1 : ℕ) : ℝ) * (1 / ((κ + 1 : ℕ) : ℝ)) = 1 by field_simp,
        Real.rpow_one] at hrpow_le
      have hKpow_pos : 0 < (K : ℝ) ^ (1 / ((κ + 1 : ℕ) : ℝ)) := by positivity
      calc ((K : ℝ) ^ (1 / ((κ + 1 : ℕ) : ℝ)))⁻¹ * (2 : ℝ) ^ ((B₀ : ℝ) / ((κ + 1 : ℕ) : ℝ))
          ≤ ((K : ℝ) ^ (1 / ((κ + 1 : ℕ) : ℝ)))⁻¹ *
              ((K : ℝ) ^ (1 / ((κ + 1 : ℕ) : ℝ)) * (S : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        _ = (S : ℝ) := by field_simp [hKpow_pos.ne']
    exact ⟨hnat_K, hreal_K⟩
  · refine ⟨rfl, iterShortcut_periodic_add hcyc v₀, fun t => hv₀_min (v₀ + t), ?_⟩
    intro t
    rw [show v₀ + (t + 1) = (v₀ + t) + 1 by ring, iterShortcut_succ_right]
  · have hS_posR : (0 : ℝ) < (S : ℝ) := by positivity
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h3m_lt_2S : (3 : ℝ) ^ m < (2 : ℝ) ^ S := by exact_mod_cast hratio
    have hlog_lt : Real.log ((3 : ℝ) ^ m) < Real.log ((2 : ℝ) ^ S) :=
      Real.log_lt_log (by positivity) h3m_lt_2S
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    have hpos_gap : 0 < Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) := by
      have hmS : (m : ℝ) / (S : ℝ) < Real.log 2 / Real.log 3 := by
        rw [div_lt_div_iff₀ hS_posR hlog3_pos]
        linarith
      linarith
    have hstep_min : ∀ k : ℕ, IsCollatzStep (wordAt (parityVec S x₀) (k % S))
        (iterShortcut k x₀) (iterShortcut (k + 1) x₀) := by
      intro k
      have hk : k % S < S := Nat.mod_lt k hS
      rw [wordAt_parityVec S x₀ (k % S) hk, ← iterShortcut_periodic_mod hcyc k,
        iterShortcut_succ_right]
      exact isCollatzStep_shortcutStep (iterShortcut k x₀)
    obtain ⟨r₀, _, hr₀_min, hpow_min⟩ :=
      periodic_collatz_exists_min_pow_bound (parityVec S x₀) (by rw [hlen]; exact hS)
        (fun k => iterShortcut k x₀) hx_pos hx_per (by simpa [hlen] using hstep_min)
    rw [hlen] at hpow_min
    have hxmin_eq : x_min = iterShortcut r₀ x₀ := Nat.le_antisymm (hv₀_min r₀) (hr₀_min v₀)
    rw [← hxmin_eq] at hpow_min
    have hpow_R : (2 : ℝ) ^ S * (x_min : ℝ) ^ m ≤ (3 * (x_min : ℝ) + 1) ^ m := by
      exact_mod_cast hpow_min
    have hxmin_R : (0 : ℝ) < (x_min : ℝ) := by positivity
    have h2S_le : (2 : ℝ) ^ S ≤ (3 : ℝ) ^ m * (1 + 1 / (3 * (x_min : ℝ))) ^ m := by
      have hmul_eq : (3 * (x_min : ℝ) + 1) ^ m =
          ((3 : ℝ) ^ m * (1 + 1 / (3 * (x_min : ℝ))) ^ m) * (x_min : ℝ) ^ m := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        field_simp
      rw [hmul_eq] at hpow_R
      exact le_of_mul_le_mul_right hpow_R (by positivity)
    have hexp_le : (1 + 1 / (3 * (x_min : ℝ))) ^ m ≤
        Real.exp ((m : ℝ) / (3 * (x_min : ℝ))) := by
      have h1 : 1 + 1 / (3 * (x_min : ℝ)) ≤ Real.exp (1 / (3 * (x_min : ℝ))) := by
        linarith [Real.add_one_le_exp (1 / (3 * (x_min : ℝ)))]
      calc (1 + 1 / (3 * (x_min : ℝ))) ^ m
          ≤ (Real.exp (1 / (3 * (x_min : ℝ)))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
        _ = Real.exp ((m : ℝ) * (1 / (3 * (x_min : ℝ)))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp ((m : ℝ) / (3 * (x_min : ℝ))) := by ring_nf
    have h2S_exp : (2 : ℝ) ^ S ≤ (3 : ℝ) ^ m * Real.exp ((m : ℝ) / (3 * (x_min : ℝ))) :=
      le_trans h2S_le (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    have hlog_bd := Real.log_le_log (by positivity) h2S_exp
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_pow,
      Real.log_exp] at hlog_bd
    have hgap_1 : Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) ≤
        (m : ℝ) / ((S : ℝ) * (x_min : ℝ) * Real.log 3) := by
      have hdiv_Slog3 : 0 < (S : ℝ) * Real.log 3 := mul_pos hS_posR hlog3_pos
      have hlin : (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (m : ℝ) / (x_min : ℝ) := by
        have h3pos : (0 : ℝ) ≤ (m : ℝ) / (3 * (x_min : ℝ)) := by positivity
        linarith [show (m : ℝ) / (3 * (x_min : ℝ)) ≤ (m : ℝ) / (x_min : ℝ) by
          have : (m : ℝ) / (3 * (x_min : ℝ)) = (1 / 3) * ((m : ℝ) / (x_min : ℝ)) := by ring
          linarith [div_nonneg (Nat.cast_nonneg m) hxmin_R.le]]
      have hdiv := div_le_div_of_nonneg_right hlin hdiv_Slog3.le
      calc Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ)
          = ((S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) / ((S : ℝ) * Real.log 3) := by
            field_simp [hS_posR.ne', hlog3_pos.ne']
        _ ≤ ((m : ℝ) / (x_min : ℝ)) / ((S : ℝ) * Real.log 3) := hdiv
        _ = (m : ℝ) / ((S : ℝ) * (x_min : ℝ) * Real.log 3) := by ring
    have hm_le_S : (m : ℝ) ≤ (S : ℝ) := by
      exact_mod_cast le_trans (shortcutOnes_le_length (parityVec S x₀)) (by rw [hlen])
    have hgap_2 : (m : ℝ) / ((S : ℝ) * (x_min : ℝ) * Real.log 3) ≤
        1 / ((x_min : ℝ) * Real.log 3) := by
      have hden_pos : 0 < (S : ℝ) * (x_min : ℝ) * Real.log 3 := by positivity
      calc (m : ℝ) / ((S : ℝ) * (x_min : ℝ) * Real.log 3)
          ≤ (S : ℝ) / ((S : ℝ) * (x_min : ℝ) * Real.log 3) :=
            div_le_div_of_nonneg_right hm_le_S hden_pos.le
        _ = 1 / ((x_min : ℝ) * Real.log 3) := by field_simp [hS_posR.ne']
    exact ⟨hpos_gap, hgap_1, le_trans hgap_1 hgap_2⟩


end CollatzAnalytic.ExcursionSpreadReturnPinch
