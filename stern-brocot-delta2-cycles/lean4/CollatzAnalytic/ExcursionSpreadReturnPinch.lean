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

/-! ## 0. Helper Lemmas for Periodic Shortcut Orbits & Segment Products -/

private lemma iterShortcut_pos_e {x₀ : ℕ} (hx : 1 ≤ x₀) : ∀ t : ℕ, 1 ≤ iterShortcut t x₀
  | 0 => hx
  | t + 1 => iterShortcut_pos_e (by unfold shortcutStep; split <;> omega) t

private lemma iterShortcut_periodic_add_e {S x₀ : ℕ} (hcyc : iterShortcut S x₀ = x₀) :
    ∀ t : ℕ, iterShortcut (t + S) x₀ = iterShortcut t x₀ := by
  intro t
  rw [Nat.add_comm, iterShortcut_add, hcyc]

private lemma iterShortcut_periodic_mod_e {S x₀ : ℕ} (_hS : 1 ≤ S)
    (hcyc : iterShortcut S x₀ = x₀) (k : ℕ) :
    iterShortcut k x₀ = iterShortcut (k % S) x₀ := by
  have hmul : ∀ q r : ℕ, iterShortcut (r + q * S) x₀ = iterShortcut r x₀ := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + (q + 1) * S = (r + q * S) + S by ring,
        iterShortcut_periodic_add_e hcyc, ih]
  conv_lhs => rw [← Nat.mod_add_div k S, Nat.mul_comm S (k / S)]
  exact hmul (k / S) (k % S)

private lemma isCollatzStep_shortcutStep_e (n : ℕ) :
    IsCollatzStep (n % 2 == 1) n (shortcutStep n) := by
  unfold IsCollatzStep shortcutStep
  by_cases he : n % 2 = 0
  · have hf : (n % 2 == 1) = false := by simp [he]
    rw [hf]
    simp only [Bool.false_eq_true, ↓reduceIte, he]
    exact ⟨⟨n / 2, by omega⟩, by omega⟩
  · have ht : (n % 2 == 1) = true := by simp; omega
    rw [ht]
    simp only [↓reduceIte, he]
    exact ⟨⟨n / 2, by omega⟩, by omega⟩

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

private lemma wordAt_parityVec_e (t x : ℕ) :
    ∀ k < t, wordAt (parityVec t x) k = (iterShortcut k x % 2 == 1) := by
  induction t generalizing x with
  | zero => intro k hk; omega
  | succ t ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k < t := by omega
      simpa [parityVec, wordAt, iterShortcut] using ih (shortcutStep x) k hk'

private lemma parityVec_periodic_genAffine_step {S x₀ : ℕ} (hS : 1 ≤ S)
    (hcyc : iterShortcut S x₀ = x₀) :
    ∀ k : ℕ, IsGenAffineStep 2 3 1
      (wordAt (parityVec S x₀) (k % S))
      (iterShortcut k x₀ : ℤ) (iterShortcut (k + 1) x₀ : ℤ) := by
  intro k
  have hk_lt : k % S < S := Nat.mod_lt k hS
  rw [wordAt_parityVec_e S x₀ (k % S) hk_lt, ← iterShortcut_periodic_mod_e hS hcyc k,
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

private lemma cycle_ones_pos_and_lt {S x₀ : ℕ} (hS : 1 ≤ S) (hx : 1 ≤ x₀)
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
  rw [iterShortcut_periodic_mod_e hS hcyc k]
  exact hv₀_min (k % S) (Finset.mem_range.mpr (Nat.mod_lt k hS))

private lemma exists_cycle_argmax {S x₀ : ℕ} (hS : 1 ≤ S) (hcyc : iterShortcut S x₀ = x₀) :
    ∃ u₀ < S, ∀ k : ℕ, iterShortcut k x₀ ≤ iterShortcut u₀ x₀ := by
  have hne : (Finset.range S).Nonempty := ⟨0, Finset.mem_range.mpr hS⟩
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := Finset.exists_max_image (Finset.range S)
    (fun k => iterShortcut k x₀) hne
  refine ⟨u₀, Finset.mem_range.mp hu₀_mem, fun k => ?_⟩
  rw [iterShortcut_periodic_mod_e hS hcyc k]
  exact hu₀_max (k % S) (Finset.mem_range.mpr (Nat.mod_lt k hS))

private lemma seg_pow_min_le_max {w : List Bool} {y : ℕ → ℕ}
    (hstep : ∀ k < w.length, IsCollatzStep (wordAt w k) (y k) (y (k + 1))) :
    3 ^ shortcutOnes w * y 0 ≤ 2 ^ w.length * y w.length := by
  induction w generalizing y with
  | nil => simp [shortcutOnes]
  | cons hd tl ih =>
    have hstep_tl : ∀ k < tl.length, IsCollatzStep (wordAt tl k) (y (k + 1)) (y (k + 1 + 1)) := by
      intro k hk
      simpa [wordAt] using hstep (k + 1) (by simp only [List.length_cons]; omega)
    have ih_tl := ih hstep_tl
    have h0 := hstep 0 (by simp)
    cases hd
    · simp only [wordAt, IsCollatzStep, Bool.false_eq_true, ↓reduceIte] at h0
      have h0eq : 2 * y 1 = y 0 := h0.2
      simp only [List.length_cons, shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add,
        pow_succ]
      calc 3 ^ shortcutOnes tl * y 0
          = 3 ^ shortcutOnes tl * (2 * y 1) := by rw [h0eq]
        _ = 2 * (3 ^ shortcutOnes tl * y 1) := by ring
        _ ≤ 2 * (2 ^ tl.length * y (tl.length + 1)) := Nat.mul_le_mul_left 2 ih_tl
        _ = 2 ^ tl.length * 2 * y (tl.length + 1) := by ring
    · simp only [wordAt, IsCollatzStep, ↓reduceIte] at h0
      have h0eq : 2 * y 1 = 3 * y 0 + 1 := h0.2
      simp only [List.length_cons, shortcutOnes, ↓reduceIte, Nat.add_comm 1 (shortcutOnes tl),
        pow_succ]
      have hmul3 : 3 * y 0 ≤ 2 * y 1 := by omega
      calc (3 ^ shortcutOnes tl * 3) * y 0
          = 3 ^ shortcutOnes tl * (3 * y 0) := by ring
        _ ≤ 3 ^ shortcutOnes tl * (2 * y 1) := Nat.mul_le_mul_left _ hmul3
        _ = 2 * (3 ^ shortcutOnes tl * y 1) := by ring
        _ ≤ 2 * (2 ^ tl.length * y (tl.length + 1)) := Nat.mul_le_mul_left 2 ih_tl
        _ = 2 ^ tl.length * 2 * y (tl.length + 1) := by ring

private lemma seg_iterShortcut_le_two_pow {x : ℕ} (hx : 1 ≤ x) :
    ∀ t : ℕ, iterShortcut t x ≤ 2 ^ t * x
  | 0 => by simp [iterShortcut]
  | t + 1 => by
    rw [iterShortcut_succ_right]
    have ih := seg_iterShortcut_le_two_pow hx t
    have hpos : 1 ≤ iterShortcut t x := iterShortcut_pos_e hx t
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
  have hx_pos : ∀ k, 1 ≤ iterShortcut k x₀ := iterShortcut_pos_e hx
  have hx_per : ∀ k, iterShortcut (k + (parityVec S x₀).length) x₀ = iterShortcut k x₀ := by
    intro k; rw [hlen]; exact iterShortcut_periodic_add_e hcyc k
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
  have hx_pos : ∀ k, 1 ≤ iterShortcut k x₀ := iterShortcut_pos_e hx
  have hx_per : ∀ k, iterShortcut (k + (parityVec S x₀).length) x₀ = iterShortcut k x₀ := by
    intro k; rw [hlen]; exact iterShortcut_periodic_add_e hcyc k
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
  have hxmin_pos : 1 ≤ x_min := iterShortcut_pos_e hx v₀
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
  · refine ⟨rfl, iterShortcut_periodic_add_e hcyc v₀, fun t => hv₀_min (v₀ + t), ?_⟩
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
      rw [wordAt_parityVec_e S x₀ (k % S) hk, ← iterShortcut_periodic_mod_e hS hcyc k,
        iterShortcut_succ_right]
      exact isCollatzStep_shortcutStep_e (iterShortcut k x₀)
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

/-! ## 3. Large-Excursion Lorenz Over-Defect Logarithmic Floor -/

/-- **Principal Declaration 3 (`large_excursion_lorenz_overdefect_logarithmic_floor`):**
Bridges large excursion `S ^ A < x_max` (`A > κ + 2`) and global-minimum bound
`3 * x_min ≤ K * S ^ (κ + 1)` into `dyadic_spread_lorenz_overshoot_lower_bound`:
1. Parametric logarithmic `lorenzOverDefect` floor (valid for all `S ≥ 1`):
   `((A - (κ + 1) : ℕ) : ℝ) * (Real.log S / Real.log 2) - Real.log (4 * K : ℝ) / Real.log 2 ≤ (lorenzOverDefect S orb : ℝ)`,
   and whenever `2 * K ≤ S ^ (A - (κ + 1))`, explicit dyadic witness `d = Nat.log 2 (S ^ (A - (κ + 1)) / (2 * K))`
   with `d + 1 ≤ lorenzOverDefect S orb` and `lorenzBraidWrithe S orb + (d + 1) ≤ lorenzZeroCount S orb * lorenzOneCount S orb`.
2. Unconditional `κ = 14` (`K = 15 * 10 ^ 55`, `16 < A`) instantiation via `pade_kappa14_hasLogMeasure`. -/
theorem large_excursion_lorenz_overdefect_logarithmic_floor :
    (∀ (S x₀ A K κ : ℕ) (C : ℝ), 1 ≤ S → 1 ≤ x₀ → ¬(x₀ = 1 ∨ x₀ = 2) →
      iterShortcut S x₀ = x₀ →
      0 < C → C ≤ (K : ℝ) → HasLogMeasure 2 3 C κ →
      κ + 2 < A →
      (∃ u₀ < S, S ^ A < iterShortcut u₀ x₀) →
      let orb := fun t => iterShortcut t x₀
      (((A - (κ + 1) : ℕ) : ℝ) * (Real.log (S : ℝ) / Real.log 2) -
          Real.log (4 * (K : ℝ)) / Real.log 2 ≤ (lorenzOverDefect S orb : ℝ)) ∧
        (2 * K ≤ S ^ (A - (κ + 1)) →
          let d := Nat.log 2 (S ^ (A - (κ + 1)) / (2 * K))
          d + 1 ≤ lorenzOverDefect S orb ∧
          lorenzBraidWrithe S orb + (d + 1) ≤
            lorenzZeroCount S orb * lorenzOneCount S orb)) ∧
    (∀ (S x₀ A : ℕ), 1 ≤ S → 1 ≤ x₀ → ¬(x₀ = 1 ∨ x₀ = 2) →
      iterShortcut S x₀ = x₀ →
      16 < A →
      (∃ u₀ < S, S ^ A < iterShortcut u₀ x₀) →
      let orb := fun t => iterShortcut t x₀
      (((A - 15 : ℕ) : ℝ) * (Real.log (S : ℝ) / Real.log 2) -
          Real.log (6 * (10 : ℝ) ^ 56) / Real.log 2 ≤ (lorenzOverDefect S orb : ℝ)) ∧
        (3 * 10 ^ 56 ≤ S ^ (A - 15) →
          let d := Nat.log 2 (S ^ (A - 15) / (3 * 10 ^ 56))
          d + 1 ≤ lorenzOverDefect S orb ∧
          lorenzBraidWrithe S orb + (d + 1) ≤
            lorenzZeroCount S orb * lorenzOneCount S orb)) := by
  have hparam :
      ∀ (S x₀ A K κ : ℕ) (C : ℝ), 1 ≤ S → 1 ≤ x₀ → ¬(x₀ = 1 ∨ x₀ = 2) →
        iterShortcut S x₀ = x₀ →
        0 < C → C ≤ (K : ℝ) → HasLogMeasure 2 3 C κ →
        κ + 2 < A →
        (∃ u₀ < S, S ^ A < iterShortcut u₀ x₀) →
        let orb := fun t => iterShortcut t x₀
        (((A - (κ + 1) : ℕ) : ℝ) * (Real.log (S : ℝ) / Real.log 2) -
            Real.log (4 * (K : ℝ)) / Real.log 2 ≤ (lorenzOverDefect S orb : ℝ)) ∧
          (2 * K ≤ S ^ (A - (κ + 1)) →
            let d := Nat.log 2 (S ^ (A - (κ + 1)) / (2 * K))
            d + 1 ≤ lorenzOverDefect S orb ∧
            lorenzBraidWrithe S orb + (d + 1) ≤
              lorenzZeroCount S orb * lorenzOneCount S orb) := by
    intro S x₀ A K κ C hS hx _ hcyc hC_pos hC_le hmeas hA_gt ⟨u₀, hu₀, hu₀_max⟩
    dsimp only
    set orb := fun t => iterShortcut t x₀
    have hK_pos : 1 ≤ K := by
      have : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le hC_pos hC_le
      exact_mod_cast this
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hS_posR : (0 : ℝ) < (S : ℝ) := by positivity
    have hK_posR : (0 : ℝ) < (K : ℝ) := by positivity
    have hlen : (parityVec S x₀).length = S := parityVec_length S x₀
    obtain ⟨hones, hratio⟩ := cycle_ones_pos_and_lt hS hx hcyc
    have hones' : 1 ≤ shortcutOnes (parityVec S x₀) := hones
    have hratio' : 3 ^ shortcutOnes (parityVec S x₀) < 2 ^ (parityVec S x₀).length := by
      simpa [hlen] using hratio
    have hx_pos : ∀ k, 1 ≤ iterShortcut k x₀ := iterShortcut_pos_e hx
    have hx_per : ∀ k, iterShortcut (k + (parityVec S x₀).length) x₀ = iterShortcut k x₀ := by
      intro k; rw [hlen]; exact iterShortcut_periodic_add_e hcyc k
    have hstep : ∀ k, IsGenAffineStep 2 3 1
        (wordAt (parityVec S x₀) (k % (parityVec S x₀).length))
        (iterShortcut k x₀ : ℤ) (iterShortcut (k + 1) x₀ : ℤ) := by
      intro k; rw [hlen]; exact parityVec_periodic_genAffine_step hS hcyc k
    obtain ⟨v₀, hv₀, hv₀_min, hv₀_bd⟩ :=
      gen_log_measure_cycle_min_poly_bound (by decide : 2 ≤ 2) (by decide : 1 ≤ 3)
        hC_pos hC_le hmeas (parityVec S x₀) hones' hratio'
        (fun k => iterShortcut k x₀) hx_pos hx_per hstep
    rw [hlen] at hv₀ hv₀_bd
    have hv_range : ∀ k < S, iterShortcut v₀ x₀ ≤ iterShortcut k x₀ := fun k _ => hv₀_min k
    have h3min1 : 3 * iterShortcut v₀ x₀ + 1 ≤ 2 * K * S ^ (κ + 1) := by
      have hKS_pos : 1 ≤ K * S ^ (κ + 1) := Nat.mul_pos hK_pos (Nat.pow_pos hS)
      calc 3 * iterShortcut v₀ x₀ + 1
          ≤ K * S ^ (κ + 1) + 1 := Nat.add_le_add_right hv₀_bd 1
        _ ≤ K * S ^ (κ + 1) + K * S ^ (κ + 1) := Nat.add_le_add_left hKS_pos _
        _ = 2 * K * S ^ (κ + 1) := by ring
    have hpow_split : S ^ A = S ^ (A - (κ + 1)) * S ^ (κ + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hregime : 2 * K ≤ S ^ (A - (κ + 1)) →
        let d := Nat.log 2 (S ^ (A - (κ + 1)) / (2 * K))
        d + 1 ≤ lorenzOverDefect S orb ∧
        lorenzBraidWrithe S orb + (d + 1) ≤ lorenzZeroCount S orb * lorenzOneCount S orb := by
      intro hKS_big
      dsimp only
      set d := Nat.log 2 (S ^ (A - (κ + 1)) / (2 * K))
      have hd_pow : 2 ^ d ≤ S ^ (A - (κ + 1)) / (2 * K) :=
        Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.div_pos hKS_big (by omega)))
      have h2dK : 2 ^ d * (2 * K) ≤ S ^ (A - (κ + 1)) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < 2 * K)).mp hd_pow
      have hspread : 2 ^ d * (3 * iterShortcut v₀ x₀ + 1) < iterShortcut u₀ x₀ := by
        calc 2 ^ d * (3 * iterShortcut v₀ x₀ + 1)
            ≤ 2 ^ d * (2 * K * S ^ (κ + 1)) := Nat.mul_le_mul_left _ h3min1
          _ = (2 ^ d * (2 * K)) * S ^ (κ + 1) := by ring
          _ ≤ S ^ (A - (κ + 1)) * S ^ (κ + 1) := Nat.mul_le_mul_right _ h2dK
          _ = S ^ A := hpow_split.symm
          _ < iterShortcut u₀ x₀ := hu₀_max
      exact dyadic_spread_lorenz_overshoot_lower_bound S x₀ d hS hx hcyc hu₀ hv₀ hv_range hspread
    refine ⟨?_, hregime⟩
    by_cases hKS_big : 2 * K ≤ S ^ (A - (κ + 1))
    · have hlov := (hregime hKS_big).1
      set d := Nat.log 2 (S ^ (A - (κ + 1)) / (2 * K))
      have hq_pos : 0 < S ^ (A - (κ + 1)) / (2 * K) :=
        Nat.div_pos hKS_big (by omega)
      have hq_lt : S ^ (A - (κ + 1)) / (2 * K) < 2 ^ (d + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
      have hSA_lt : S ^ (A - (κ + 1)) < 2 ^ (d + 1) * (2 * K) :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * K)).mp hq_lt
      have hSA_lt4 : S ^ (A - (κ + 1)) < 2 ^ (d + 1) * (4 * K) := by
        have hp : 0 < 2 ^ (d + 1) := Nat.pow_pos (by decide)
        nlinarith
      have hSA_R : (S : ℝ) ^ (A - (κ + 1)) < (2 : ℝ) ^ (d + 1) * (4 * (K : ℝ)) := by
        exact_mod_cast hSA_lt4
      have hlog_lt := Real.log_lt_log (by positivity) hSA_R
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog_lt
      have hd_R : ((A - (κ + 1) : ℕ) : ℝ) * (Real.log (S : ℝ) / Real.log 2) -
          Real.log (4 * (K : ℝ)) / Real.log 2 < ((d + 1 : ℕ) : ℝ) := by
        have h1 : ((A - (κ + 1) : ℕ) : ℝ) * Real.log (S : ℝ) - Real.log (4 * (K : ℝ)) <
            ((d + 1 : ℕ) : ℝ) * Real.log 2 := by
          push_cast at hlog_lt ⊢
          linarith
        have hdiv := div_lt_div_of_pos_right h1 hlog2_pos
        calc ((A - (κ + 1) : ℕ) : ℝ) * (Real.log (S : ℝ) / Real.log 2) -
              Real.log (4 * (K : ℝ)) / Real.log 2
            = (((A - (κ + 1) : ℕ) : ℝ) * Real.log (S : ℝ) - Real.log (4 * (K : ℝ))) / Real.log 2 := by
              ring
          _ < (((d + 1 : ℕ) : ℝ) * Real.log 2) / Real.log 2 := hdiv
          _ = ((d + 1 : ℕ) : ℝ) := by field_simp [hlog2_pos.ne']
      have hlov_R : ((d + 1 : ℕ) : ℝ) ≤ (lorenzOverDefect S orb : ℝ) := by
        exact_mod_cast hlov
      exact le_trans hd_R.le hlov_R
    · have hlt_4K : S ^ (A - (κ + 1)) < 4 * K := by omega
      have hlt_4KR : (S : ℝ) ^ (A - (κ + 1)) < 4 * (K : ℝ) := by exact_mod_cast hlt_4K
      have hlog_lt := Real.log_lt_log (by positivity) hlt_4KR
      rw [Real.log_pow] at hlog_lt
      have hlhs_neg : ((A - (κ + 1) : ℕ) : ℝ) * (Real.log (S : ℝ) / Real.log 2) -
          Real.log (4 * (K : ℝ)) / Real.log 2 < 0 := by
        have h1 : ((A - (κ + 1) : ℕ) : ℝ) * Real.log (S : ℝ) - Real.log (4 * (K : ℝ)) < 0 := by
          linarith
        have hdiv := div_neg_of_neg_of_pos h1 hlog2_pos
        calc ((A - (κ + 1) : ℕ) : ℝ) * (Real.log (S : ℝ) / Real.log 2) -
              Real.log (4 * (K : ℝ)) / Real.log 2
            = (((A - (κ + 1) : ℕ) : ℝ) * Real.log (S : ℝ) - Real.log (4 * (K : ℝ))) / Real.log 2 := by
              ring
          _ < 0 := hdiv
      exact le_trans hlhs_neg.le (Nat.cast_nonneg _)
  refine ⟨hparam, ?_⟩
  intro S x₀ A hS hx hnontriv hcyc hA16 hex
  have hC14_le : 15 * (10 : ℝ) ^ 55 ≤ ((15 * 10 ^ 55 : ℕ) : ℝ) := by push_cast; norm_num
  have hp := hparam S x₀ A (15 * 10 ^ 55) 14 (15 * (10 : ℝ) ^ 55)
    hS hx hnontriv hcyc (by positivity) hC14_le pade_kappa14_hasLogMeasure hA16 hex
  have h6 : 4 * ((15 * 10 ^ 55 : ℕ) : ℝ) = 6 * (10 : ℝ) ^ 56 := by push_cast; norm_num
  have h3 : 2 * (15 * 10 ^ 55) = 3 * 10 ^ 56 := by decide
  simpa only [show 14 + 1 = 15 by rfl, h6, h3] using hp

/-! ## 4. Peak-Descent Forced Excess Halving Ratio & Zig-Zag Product-Spread Dominance -/

/-- **Principal Declaration 4 (`peak_descent_forced_excess_halving_ratio`):**
1. **Arbitrary zig-zag segment product-spread dominance without monotonicity:** along any valid
   `IsCollatzStep` segment `w` (`y (k+1) = T(y k)`) with global segment lower bound
   `∀ k < w.length, y_min ≤ y k` and `1 ≤ y w.length`, without assuming `y (k+1) ≤ y k` or
   `y k ≤ y (k+1)`:
   - Descent product floor: `3 ^ shortcutOnes w * y 0 ≤ 2 ^ w.length * y w.length` and
     `3 ^ shortcutOnes w * y 0 < 2 ^ w.length * (2 * y w.length)`.
   - Climb Crandall-Eliahou product-spread dominance:
     `2 ^ w.length * y_min ^ shortcutOnes w * y w.length ≤ (3 * y_min + 1) ^ shortcutOnes w * y 0`.
   - Exact `3^|w|₁`-adic residue lock (`Cantor` box lift):
     `(2 : ℤ) ^ w.length * (y w.length : ℤ) = (3 : ℤ) ^ shortcutOnes w * (y 0 : ℤ) + (shortcutWordDrift w : ℤ)`.
2. **Cycle peak-to-minimum forced excess halving ratio:** along any non-trivial positive cycle
   `(S, x₀)` (`x_max = iterShortcut u₀ x₀`, `x_min = iterShortcut v₀ x₀`), letting
   `S_down = if u₀ < v₀ then v₀ - u₀ else S + v₀ - u₀` and `m_down = shortcutOnes (parityVec S_down x_max)`:
   - `1 ≤ S_down`, `S_down < S`, `iterShortcut S_down x_max = x_min`, and
     `2 ^ S_down * (2 * x_min) > 3 ^ m_down * x_max`, hence
     `(x_max : ℝ) / (2 * (x_min : ℝ)) < (2 : ℝ) ^ S_down / (3 : ℝ) ^ m_down`.
   - Under Track 5C (`S ^ A < x_max`) and `3 * x_min ≤ K * S ^ (κ + 1)` (`κ + 1 ≤ A`),
     `(3 / (2 * (K : ℝ))) * (S : ℝ) ^ (A - (κ + 1)) < (2 : ℝ) ^ S_down / (3 : ℝ) ^ m_down`
     (and unconditionally with `κ = 14`, `15 ≤ A`,
     `(S : ℝ) ^ (A - 15) / (2 * (5 * (10 : ℝ) ^ 55)) < (2 : ℝ) ^ S_down / (3 : ℝ) ^ m_down`). -/
theorem peak_descent_forced_excess_halving_ratio :
    (∀ (w : List Bool) (y : ℕ → ℕ) (y_min : ℕ),
      1 ≤ y w.length →
      (∀ k < w.length, y_min ≤ y k) →
      (∀ k < w.length, IsCollatzStep (wordAt w k) (y k) (y (k + 1))) →
      3 ^ shortcutOnes w * y 0 ≤ 2 ^ w.length * y w.length ∧
      3 ^ shortcutOnes w * y 0 < 2 ^ w.length * (2 * y w.length) ∧
      2 ^ w.length * y_min ^ shortcutOnes w * y w.length ≤
        (3 * y_min + 1) ^ shortcutOnes w * y 0 ∧
      (2 : ℤ) ^ w.length * (y w.length : ℤ) =
        (3 : ℤ) ^ shortcutOnes w * (y 0 : ℤ) + (shortcutWordDrift w : ℤ)) ∧
    (∀ (S x₀ u₀ v₀ : ℕ), 1 ≤ S → 1 ≤ x₀ → ¬(x₀ = 1 ∨ x₀ = 2) →
      iterShortcut S x₀ = x₀ → u₀ < S → v₀ < S →
      (∀ k, iterShortcut k x₀ ≤ iterShortcut u₀ x₀) →
      (∀ k, iterShortcut v₀ x₀ ≤ iterShortcut k x₀) →
      let x_max := iterShortcut u₀ x₀
      let x_min := iterShortcut v₀ x₀
      let S_down := if u₀ < v₀ then v₀ - u₀ else S + v₀ - u₀
      let m_down := shortcutOnes (parityVec S_down x_max)
      1 ≤ S_down ∧ S_down < S ∧ iterShortcut S_down x_max = x_min ∧
      3 ^ m_down * x_max < 2 ^ S_down * (2 * x_min) ∧
      (x_max : ℝ) / (2 * (x_min : ℝ)) < (2 : ℝ) ^ S_down / (3 : ℝ) ^ m_down ∧
      (∀ (A K κ : ℕ), κ + 1 ≤ A → S ^ A < x_max → 3 * x_min ≤ K * S ^ (κ + 1) → 1 ≤ K →
        (3 / (2 * (K : ℝ))) * (S : ℝ) ^ (A - (κ + 1)) < (2 : ℝ) ^ S_down / (3 : ℝ) ^ m_down) ∧
      (∀ A : ℕ, 15 ≤ A → S ^ A < x_max →
        (S : ℝ) ^ (A - 15) / (2 * (5 * (10 : ℝ) ^ 55)) <
          (2 : ℝ) ^ S_down / (3 : ℝ) ^ m_down)) := by
  refine ⟨?_, ?_⟩
  · intro w y y_min hy_pos hy_min hstep
    have hlow := seg_pow_min_le_max hstep
    have h2pos : 0 < 2 ^ w.length := Nat.pow_pos (by decide)
    have hstrict : 3 ^ shortcutOnes w * y 0 < 2 ^ w.length * (2 * y w.length) := by
      have hlt : 2 ^ w.length * y w.length < 2 ^ w.length * (2 * y w.length) := by
        nlinarith
      exact lt_of_le_of_lt hlow hlt
    have hce := collatz_list_pow_le_succ_mul w y_min y hy_min hstep
    have hblk := collatz_block_eq_wordC w.length (wordAt w) y hstep
    rw [onesTotal_eq_shortcutOnes w, wordC_eq_shortcutWordDrift w] at hblk
    have hblk_z : (2 : ℤ) ^ w.length * (y w.length : ℤ) =
        (3 : ℤ) ^ shortcutOnes w * (y 0 : ℤ) + (shortcutWordDrift w : ℤ) := by
      exact_mod_cast hblk
    exact ⟨hlow, hstrict, hce, hblk_z⟩
  · intro S x₀ u₀ v₀ hS hx hnontriv hcyc hu₀ hv₀ hu_max hv_min
    dsimp only
    set x_max := iterShortcut u₀ x₀
    set x_min := iterShortcut v₀ x₀
    set S_down := if u₀ < v₀ then v₀ - u₀ else S + v₀ - u₀
    set m_down := shortcutOnes (parityVec S_down x_max)
    have hspread_3 : 3 * x_min < x_max := by
      obtain ⟨i, j, hij⟩ := nontrivial_cycle_spread_gt_three S x₀ hS hx hcyc hnontriv
      have hi := hu_max i
      have hj := hv_min j
      omega
    have hxmin_pos : 1 ≤ x_min := iterShortcut_pos_e hx v₀
    have huv_ne : u₀ ≠ v₀ := by
      intro heq
      have : x_max = x_min := by dsimp [x_max, x_min]; rw [heq]
      omega
    have hSdown_bds : 1 ≤ S_down ∧ S_down < S := by
      dsimp [S_down]
      split_ifs <;> omega
    have hSdown_ret : iterShortcut S_down x_max = x_min := by
      dsimp [S_down, x_max, x_min]
      rw [← iterShortcut_add]
      split_ifs with hlt
      · rw [show u₀ + (v₀ - u₀) = v₀ by omega]
      · rw [show u₀ + (S + v₀ - u₀) = v₀ + S by omega, iterShortcut_periodic_add_e hcyc v₀]
    have hseg_step : ∀ k < (parityVec S_down x_max).length,
        IsCollatzStep (wordAt (parityVec S_down x_max) k)
          (iterShortcut k x_max) (iterShortcut (k + 1) x_max) := by
      intro k hk
      rw [parityVec_length] at hk
      rw [wordAt_parityVec_e S_down x_max k hk, iterShortcut_succ_right]
      exact isCollatzStep_shortcutStep_e (iterShortcut k x_max)
    have hlow := seg_pow_min_le_max hseg_step
    rw [parityVec_length, hSdown_ret] at hlow
    have h2pos : 0 < 2 ^ S_down := Nat.pow_pos (by decide)
    have hstrict_nat : 3 ^ m_down * x_max < 2 ^ S_down * (2 * x_min) := by
      have : 2 ^ S_down * x_min < 2 ^ S_down * (2 * x_min) := by nlinarith
      exact lt_of_le_of_lt hlow this
    have hratio_R : (x_max : ℝ) / (2 * (x_min : ℝ)) < (2 : ℝ) ^ S_down / (3 : ℝ) ^ m_down := by
      have hstrict_R : (3 : ℝ) ^ m_down * (x_max : ℝ) < (2 : ℝ) ^ S_down * (2 * (x_min : ℝ)) := by
        exact_mod_cast hstrict_nat
      have hm_pos : (0 : ℝ) < (3 : ℝ) ^ m_down := by positivity
      have h2xm_pos : (0 : ℝ) < 2 * (x_min : ℝ) := by positivity
      rw [div_lt_div_iff₀ h2xm_pos hm_pos]
      linarith
    refine ⟨hSdown_bds.1, hSdown_bds.2, hSdown_ret, hstrict_nat, hratio_R, ?_, ?_⟩
    · intro A K κ hκA hSA hmin_K hK_pos
      have hS_posR : (0 : ℝ) < (S : ℝ) := by positivity
      have hK_posR : (0 : ℝ) < (K : ℝ) := by positivity
      have hxmax_R : (S : ℝ) ^ A < (x_max : ℝ) := by exact_mod_cast hSA
      have hxmin_R : 3 * (x_min : ℝ) ≤ (K : ℝ) * (S : ℝ) ^ (κ + 1) := by exact_mod_cast hmin_K
      have hS_pow_eq : (S : ℝ) ^ A = (S : ℝ) ^ (A - (κ + 1)) * (S : ℝ) ^ (κ + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hκA]
      have hbound_lhs : (3 / (2 * (K : ℝ))) * (S : ℝ) ^ (A - (κ + 1)) <
          (x_max : ℝ) / (2 * (x_min : ℝ)) := by
        have hden_pos : 0 < 2 * (K : ℝ) * (S : ℝ) ^ (κ + 1) := by positivity
        have hxmin_posR : 0 < 2 * (x_min : ℝ) := by positivity
        have h1 : (3 / (2 * (K : ℝ))) * (S : ℝ) ^ (A - (κ + 1)) =
            (3 * (S : ℝ) ^ A) / (2 * (K : ℝ) * (S : ℝ) ^ (κ + 1)) := by
          rw [hS_pow_eq]
          field_simp [hK_posR.ne', hS_posR.ne']
        rw [h1, div_lt_div_iff₀ hden_pos hxmin_posR]
        have hmul1 : 3 * (S : ℝ) ^ A * (2 * (x_min : ℝ)) <
            (x_max : ℝ) * (2 * (3 * (x_min : ℝ))) := by
          nlinarith
        have hmul2 : (x_max : ℝ) * (2 * (3 * (x_min : ℝ))) ≤
            (x_max : ℝ) * (2 * ((K : ℝ) * (S : ℝ) ^ (κ + 1))) := by
          gcongr
        linarith
      exact lt_trans hbound_lhs hratio_R
    · intro A hA15 hSA
      have hlen : (parityVec S x₀).length = S := parityVec_length S x₀
      obtain ⟨hones, hratio⟩ := cycle_ones_pos_and_lt hS hx hcyc
      have hC14_le : 15 * (10 : ℝ) ^ 55 ≤ ((15 * 10 ^ 55 : ℕ) : ℝ) := by push_cast; norm_num
      have hx_per : ∀ k, iterShortcut (k + (parityVec S x₀).length) x₀ = iterShortcut k x₀ := by
        intro k; rw [hlen]; exact iterShortcut_periodic_add_e hcyc k
      have hstep : ∀ k, IsGenAffineStep 2 3 1
          (wordAt (parityVec S x₀) (k % (parityVec S x₀).length))
          (iterShortcut k x₀ : ℤ) (iterShortcut (k + 1) x₀ : ℤ) := by
        intro k; rw [hlen]; exact parityVec_periodic_genAffine_step hS hcyc k
      obtain ⟨v₁, _, hv₁_min, hv₁_bd⟩ :=
        gen_log_measure_cycle_min_poly_bound (by decide : 2 ≤ 2) (by decide : 1 ≤ 3)
          (by positivity : (0 : ℝ) < 15 * (10 : ℝ) ^ 55) hC14_le
          pade_kappa14_hasLogMeasure (parityVec S x₀) hones (by simpa [hlen] using hratio)
          (fun k => iterShortcut k x₀) (iterShortcut_pos_e hx) hx_per hstep
      rw [hlen] at hv₁_bd
      have hv₁_15 : 3 * iterShortcut v₁ x₀ ≤ 15 * 10 ^ 55 * S ^ 15 := by
        simpa only [show (14 + 1 : ℕ) = 15 by rfl] using hv₁_bd
      have hxmin_eq : x_min = iterShortcut v₁ x₀ :=
        Nat.le_antisymm (hv_min v₁) (hv₁_min v₀)
      have hxmin_14 : x_min ≤ 5 * 10 ^ 55 * S ^ 15 := by rw [hxmin_eq]; omega
      have hxmin_14R : (x_min : ℝ) ≤ 5 * (10 : ℝ) ^ 55 * (S : ℝ) ^ 15 := by
        exact_mod_cast hxmin_14
      have hS_posR : (0 : ℝ) < (S : ℝ) := by positivity
      have hS_pow_eq : (S : ℝ) ^ A = (S : ℝ) ^ (A - 15) * (S : ℝ) ^ 15 := by
        rw [← pow_add, Nat.sub_add_cancel hA15]
      have hxmax_R : (S : ℝ) ^ A < (x_max : ℝ) := by exact_mod_cast hSA
      have hbound_14 : (S : ℝ) ^ (A - 15) / (2 * (5 * (10 : ℝ) ^ 55)) <
          (x_max : ℝ) / (2 * (x_min : ℝ)) := by
        have hden_pos : 0 < 2 * (5 * (10 : ℝ) ^ 55) * (S : ℝ) ^ 15 := by positivity
        have hxmin_posR : 0 < 2 * (x_min : ℝ) := by positivity
        have h1 : (S : ℝ) ^ (A - 15) / (2 * (5 * (10 : ℝ) ^ 55)) =
            (S : ℝ) ^ A / (2 * (5 * (10 : ℝ) ^ 55) * (S : ℝ) ^ 15) := by
          rw [hS_pow_eq]; field_simp [hS_posR.ne']
        rw [h1, div_lt_div_iff₀ hden_pos hxmin_posR]
        have hmul1 : (S : ℝ) ^ A * (2 * (x_min : ℝ)) < (x_max : ℝ) * (2 * (x_min : ℝ)) := by
          nlinarith
        have hmul2 : (x_max : ℝ) * (2 * (x_min : ℝ)) ≤
            (x_max : ℝ) * (2 * (5 * (10 : ℝ) ^ 55 * (S : ℝ) ^ 15)) := by
          gcongr
        linarith
      exact lt_trans hbound_14 hratio_R

/-! ## 5. Unconditional `p`-Adic Prime Divisibility vs Excursion Peak & Return Floors -/

/-- **Principal Declaration 5 (`p_adic_prime_divisibility_vs_excursion_peak_floor`):**
Combines Campaign 3's `unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop` with
excursion-driven `S → ∞` lower bounds to force arbitrarily large prime divisors
`q ∣ (2 ^ S - 3 ^ m)` (`B < q`) along any positive shortcut Collatz cycle `(S, x₀)` once any
of the following holds:
1. **Unconditional `x_max` floor (`∃ X₀`):** `X₀ ≤ x_max` (since `x_max ≤ 2 ^ S * 5 * 10 ^ 55 * S ^ 15`).
2. **Unconditional `x_min` / `B₀` floor (`∃ B_min`):** `B_min ≤ Nat.log 2 x_min` (via Decl 2).
3. **Unconditional `lorenzOverDefect` floor (`S₀ ^ 2 ≤ lorenzOverDefect`):** since
   `lorenzOverDefect S orb ≤ S ^ 2`.
4. **Polynomial/sub-exponential ceiling (`(x_max : ℝ) ≤ C_sub * S ^ β`):** `C_sub * S₀ ^ β ≤ x_max`. -/
theorem p_adic_prime_divisibility_vs_excursion_peak_floor (B : ℕ) :
    ∃ S₀ X₀ B_min : ℕ, 1 ≤ S₀ ∧
      (∀ (S x₀ x_max : ℕ), 1 ≤ S → 1 ≤ x₀ → iterShortcut S x₀ = x₀ →
        (∃ t < S, iterShortcut t x₀ = x_max) →
        X₀ ≤ x_max →
        ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (2 ^ S - 3 ^ shortcutOnes (parityVec S x₀))) ∧
      (∀ (S x₀ : ℕ), 1 ≤ S → 1 ≤ x₀ → iterShortcut S x₀ = x₀ →
        (∀ v₀ < S, (∀ k, iterShortcut v₀ x₀ ≤ iterShortcut k x₀) →
          B_min ≤ Nat.log 2 (iterShortcut v₀ x₀)) →
        ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (2 ^ S - 3 ^ shortcutOnes (parityVec S x₀))) ∧
      (∀ (S x₀ : ℕ), 1 ≤ S → 1 ≤ x₀ → iterShortcut S x₀ = x₀ →
        S₀ ^ 2 ≤ lorenzOverDefect S (fun t => iterShortcut t x₀) →
        ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (2 ^ S - 3 ^ shortcutOnes (parityVec S x₀))) ∧
      (∀ (C_sub β : ℝ), 0 < C_sub → 0 < β →
        ∀ (S x₀ x_max : ℕ), 1 ≤ S → 1 ≤ x₀ → iterShortcut S x₀ = x₀ →
        (x_max : ℝ) ≤ C_sub * (S : ℝ) ^ β →
        C_sub * (S₀ : ℝ) ^ β ≤ (x_max : ℝ) →
        ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (2 ^ S - 3 ^ shortcutOnes (parityVec S x₀))) := by
  obtain ⟨S₀_raw, hS₀_raw⟩ := unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop B
  set S₀ := max 1 S₀_raw
  have hS₀_ge1 : 1 ≤ S₀ := le_max_left 1 S₀_raw
  have hS₀ : ∀ S A : ℕ, S₀ ≤ S → 1 ≤ A → 3 ^ A < 2 ^ S →
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (2 ^ S - 3 ^ A) :=
    fun S A hS hA hlt => hS₀_raw S A (le_trans (le_max_right 1 S₀_raw) hS) hA hlt
  set X₀ := 2 ^ S₀ * (5 * 10 ^ 55 * S₀ ^ 15) + 1
  set B_min := 15 * (Nat.log 2 (5300 * S₀) + 1)
  refine ⟨S₀, X₀, B_min, hS₀_ge1, ?_, ?_, ?_, ?_⟩
  · intro S x₀ x_max hS hx hcyc ⟨u₀, hu₀_lt, hu₀_eq⟩ hX0
    obtain ⟨v₀, hv₀_lt, hv₀_min, _, _, _, _⟩ :=
      scale_inverted_exponential_return_glide_duration S x₀ hS hx hcyc
    have hS_ge : S₀ ≤ S := by
      by_contra hlt
      have hS_lt : S < S₀ := Nat.lt_of_not_ge hlt
      have hlen : (parityVec S x₀).length = S := parityVec_length S x₀
      obtain ⟨hones, hratio⟩ := cycle_ones_pos_and_lt hS hx hcyc
      have hC14_le : 15 * (10 : ℝ) ^ 55 ≤ ((15 * 10 ^ 55 : ℕ) : ℝ) := by push_cast; norm_num
      have hx_per : ∀ k, iterShortcut (k + (parityVec S x₀).length) x₀ = iterShortcut k x₀ := by
        intro k; rw [hlen]; exact iterShortcut_periodic_add_e hcyc k
      have hstep : ∀ k, IsGenAffineStep 2 3 1
          (wordAt (parityVec S x₀) (k % (parityVec S x₀).length))
          (iterShortcut k x₀ : ℤ) (iterShortcut (k + 1) x₀ : ℤ) := by
        intro k; rw [hlen]; exact parityVec_periodic_genAffine_step hS hcyc k
      obtain ⟨v₁, _, hv₁_min, hv₁_bd⟩ :=
        gen_log_measure_cycle_min_poly_bound (by decide : 2 ≤ 2) (by decide : 1 ≤ 3)
          (by positivity : (0 : ℝ) < 15 * (10 : ℝ) ^ 55) hC14_le
          pade_kappa14_hasLogMeasure (parityVec S x₀) hones (by simpa [hlen] using hratio)
          (fun k => iterShortcut k x₀) (iterShortcut_pos_e hx) hx_per hstep
      rw [hlen] at hv₁_bd
      have hv₁_15 : 3 * iterShortcut v₁ x₀ ≤ 15 * 10 ^ 55 * S ^ 15 := by
        simpa only [show (14 + 1 : ℕ) = 15 by rfl] using hv₁_bd
      have hxmin_14 : iterShortcut v₀ x₀ ≤ 5 * 10 ^ 55 * S ^ 15 := by
        have hle := hv₀_min v₁
        omega
      set t := if v₀ ≤ u₀ then u₀ - v₀ else S + u₀ - v₀
      have ht_le : t ≤ S := by dsimp [t]; split_ifs <;> omega
      have hret_u : iterShortcut t (iterShortcut v₀ x₀) = iterShortcut u₀ x₀ := by
        dsimp [t]
        rw [← iterShortcut_add]
        split_ifs with hle
        · rw [show v₀ + (u₀ - v₀) = u₀ by omega]
        · rw [show v₀ + (S + u₀ - v₀) = u₀ + S by omega, iterShortcut_periodic_add_e hcyc u₀]
      have hmax_le_t : x_max ≤ iterShortcut t (iterShortcut v₀ x₀) := by
        rw [hret_u, hu₀_eq]
      have hstep_t := seg_iterShortcut_le_two_pow (iterShortcut_pos_e hx v₀) t
      have h2t : 2 ^ t ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) ht_le
      have h2S : 2 ^ S ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by decide) hS_lt.le
      have hS15 : S ^ 15 ≤ S₀ ^ 15 := Nat.pow_le_pow_left hS_lt.le 15
      have hle_X0 : x_max ≤ 2 ^ S₀ * (5 * 10 ^ 55 * S₀ ^ 15) := by
        calc x_max ≤ iterShortcut t (iterShortcut v₀ x₀) := hmax_le_t
          _ ≤ 2 ^ t * iterShortcut v₀ x₀ := hstep_t
          _ ≤ 2 ^ S * (5 * 10 ^ 55 * S ^ 15) := Nat.mul_le_mul h2t hxmin_14
          _ ≤ 2 ^ S₀ * (5 * 10 ^ 55 * S₀ ^ 15) := Nat.mul_le_mul h2S (Nat.mul_le_mul_left _ hS15)
      omega
    obtain ⟨hones, hratio⟩ := cycle_ones_pos_and_lt hS hx hcyc
    exact hS₀ S (shortcutOnes (parityVec S x₀)) hS_ge hones hratio
  · intro S x₀ hS hx hcyc hB_all
    obtain ⟨v₀, hv₀_lt, hv₀_min, hdur, _, _, _⟩ :=
      scale_inverted_exponential_return_glide_duration S x₀ hS hx hcyc
    have hB0 : B_min ≤ Nat.log 2 (iterShortcut v₀ x₀) := hB_all v₀ hv₀_lt hv₀_min
    have hdiv_ge : Nat.log 2 (5300 * S₀) + 1 ≤ Nat.log 2 (iterShortcut v₀ x₀) / 15 := by
      dsimp [B_min] at hB0
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 15)).mpr (by omega)
    have h5300_lt : 5300 * S₀ < 2 ^ (Nat.log 2 (5300 * S₀) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have hpow_le : 2 ^ (Nat.log 2 (5300 * S₀) + 1) ≤ 2 ^ (Nat.log 2 (iterShortcut v₀ x₀) / 15) :=
      Nat.pow_le_pow_right (by decide) hdiv_ge
    have hS_ge : S₀ ≤ S := by
      have h5300_le : 5300 * S₀ ≤ 5300 * S :=
        le_trans h5300_lt.le (le_trans hpow_le hdur.1)
      omega
    obtain ⟨hones, hratio⟩ := cycle_ones_pos_and_lt hS hx hcyc
    exact hS₀ S (shortcutOnes (parityVec S x₀)) hS_ge hones hratio
  · intro S x₀ hS hx hcyc hlov
    have hlov_le : lorenzOverDefect S (fun t => iterShortcut t x₀) ≤ S ^ 2 := by
      unfold lorenzOverDefect
      calc ((Finset.range S ×ˢ Finset.range S).filter _).card
          ≤ (Finset.range S ×ˢ Finset.range S).card := Finset.card_filter_le _ _
        _ = S * S := by rw [Finset.card_product, Finset.card_range]
        _ = S ^ 2 := (sq S).symm
    have hS_ge : S₀ ≤ S :=
      (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (le_trans hlov hlov_le)
    obtain ⟨hones, hratio⟩ := cycle_ones_pos_and_lt hS hx hcyc
    exact hS₀ S (shortcutOnes (parityVec S x₀)) hS_ge hones hratio
  · intro C_sub β hC_pos hβ_pos S x₀ x_max hS hx hcyc hceil hfloor
    have hS_ge : S₀ ≤ S := by
      by_contra hlt
      have hS_lt : (S : ℝ) < (S₀ : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hlt
      have hrpow_lt : (S : ℝ) ^ β < (S₀ : ℝ) ^ β :=
        Real.rpow_lt_rpow (Nat.cast_nonneg S) hS_lt hβ_pos
      have hmul_lt : C_sub * (S : ℝ) ^ β < C_sub * (S₀ : ℝ) ^ β :=
        mul_lt_mul_of_pos_left hrpow_lt hC_pos
      linarith
    obtain ⟨hones, hratio⟩ := cycle_ones_pos_and_lt hS hx hcyc
    exact hS₀ S (shortcutOnes (parityVec S x₀)) hS_ge hones hratio

/-! ## 6. Unified Track 5C & Multi-Block Tandem-Run Synthesis (Problem I) -/

/-- **Principal Declaration 6 (`track5c_excursion_return_pinch_synthesis`):**
Packages Declarations 1 to 5 with `universal_multiblock_tandem_run_cycle_bound` (`3A-0`) and
parametric Track 5A/5C closure hypotheses into the unified Problem I synthesis theorem:
1. **Unconditional Multi-Block + Track 5C Structural Package:** instantiates
   `universal_multiblock_tandem_run_cycle_bound` with `K = 15 * 10 ^ 55, κ = 14`
   (`pade_kappa14_hasLogMeasure`), ruling out all cycles of low block complexity
   `r ≤ 1.046 * log_2(S / L)` for large `S / L`, AND pairs every primitive non-trivial positive
   cycle `(S, x₀, x_max)` with the complete Track 5A/5C dichotomy, `x_min ≤ 5 * 10 ^ 55 * S ^ 15`,
   return duration floor `2 ^ (B₀ / 15) ≤ 5300 * S`, Lorenz overshoot logarithmic floor
   (`16 < A ∧ S ^ A < x_max`), forced descent halving ratio
   `3 ^ m_down * x_max < 2 ^ S_down * (2 * x_min)`, and `p_adic_prime_divisibility_vs_excursion_peak_floor`.
2. **Parametric Problem I Master Closure:** for any `A > 16`, if Track 5A closes all primitive
   non-trivial positive cycles with `x_max ≤ S ^ A` AND Track 5C closes all primitive non-trivial
   positive cycles satisfying `S ^ A < x_max` together with the Track 5C return-pinch invariants
   (return duration floor + Lorenz overshoot logarithmic floor + descent excess halving ratio +
   `P^+(2^S - 3^m) → ∞`), then **no primitive non-trivial positive Collatz cycle exists**. -/
theorem track5c_excursion_return_pinch_synthesis (A : ℕ) (hA16 : 16 < A) :
    ((∃ C_run : ℝ, 0 < C_run ∧
        ∀ (S x₀ : ℕ) (runs : List (List Bool × ℕ)),
          2 < S → 1 ≤ x₀ → iterShortcut S x₀ = x₀ →
          (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
          1 ≤ runs.length →
          (∀ p ∈ runs, 1 ≤ p.1.length ∧ p.1.length < S ∧ 1 ≤ p.2) →
          (runsWord runs).length = S →
          (∀ k < S, IsCollatzStep (wordAt (runsWord runs) k) (iterShortcut k x₀) (iterShortcut (k + 1) x₀)) →
          (S : ℝ) ≤ C_run * (runs.length : ℝ) * (Real.log 3 / Real.log 2) ^ runs.length *
            (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ))) ∧
      (∃ M₀ : ℝ, 1 ≤ M₀ ∧
        ∀ (S x₀ : ℕ) (runs : List (List Bool × ℕ)),
          2 < S → 1 ≤ x₀ → iterShortcut S x₀ = x₀ →
          (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
          1 ≤ runs.length →
          (∀ p ∈ runs, 1 ≤ p.1.length ∧ p.1.length < S ∧ 1 ≤ p.2) →
          (runsWord runs).length = S →
          (∀ k < S, IsCollatzStep (wordAt (runsWord runs) k) (iterShortcut k x₀) (iterShortcut (k + 1) x₀)) →
          (runs.length : ℝ) ≤ (1046 / 1000 : ℝ) * (Real.log ((S : ℝ) / (maxBlockLen runs : ℝ)) / Real.log 2) →
          M₀ ≤ (S : ℝ) / (maxBlockLen runs : ℝ) → False)) ∧
    ((∀ (S x₀ x_max : ℕ), 1 ≤ S → 1 ≤ x₀ → ¬(x₀ = 1 ∨ x₀ = 2) →
        iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        (∀ t < S, iterShortcut t x₀ ≤ x_max) →
        (∃ t < S, iterShortcut t x₀ = x_max) →
        x_max ≤ S ^ A → False) →
      (∀ (S x₀ x_max : ℕ), 1 ≤ S → 1 ≤ x₀ → ¬(x₀ = 1 ∨ x₀ = 2) →
        iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        (∀ t < S, iterShortcut t x₀ ≤ x_max) →
        (∃ t < S, iterShortcut t x₀ = x_max) →
        S ^ A < x_max →
        (∃ u₀ < S, ∃ v₀ < S,
          (∀ k, iterShortcut k x₀ ≤ iterShortcut u₀ x₀) ∧
          (∀ k, iterShortcut v₀ x₀ ≤ iterShortcut k x₀) ∧
          2 ^ (Nat.log 2 (iterShortcut v₀ x₀) / 15) ≤ 5300 * S ∧
          (((A - 15 : ℕ) : ℝ) * (Real.log (S : ℝ) / Real.log 2) -
              Real.log (6 * (10 : ℝ) ^ 56) / Real.log 2 ≤
            (lorenzOverDefect S (fun t => iterShortcut t x₀) : ℝ)) ∧
          let S_down := if u₀ < v₀ then v₀ - u₀ else S + v₀ - u₀
          let m_down := shortcutOnes (parityVec S_down (iterShortcut u₀ x₀))
          3 ^ m_down * iterShortcut u₀ x₀ < 2 ^ S_down * (2 * iterShortcut v₀ x₀) ∧
          (S : ℝ) ^ (A - 15) / (2 * (5 * (10 : ℝ) ^ 55)) <
            (2 : ℝ) ^ S_down / (3 : ℝ) ^ m_down) →
        (∀ B : ℕ, ∃ X₀ : ℕ, X₀ ≤ x_max →
          ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (2 ^ S - 3 ^ shortcutOnes (parityVec S x₀))) →
        False) →
      ∀ (S x₀ x_max : ℕ), 1 ≤ S → 1 ≤ x₀ → ¬(x₀ = 1 ∨ x₀ = 2) →
        iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        (∀ t < S, iterShortcut t x₀ ≤ x_max) →
        (∃ t < S, iterShortcut t x₀ = x_max) →
        False) := by
  have hC14_le : 15 * (10 : ℝ) ^ 55 ≤ ((15 * 10 ^ 55 : ℕ) : ℝ) := by push_cast; norm_num
  have h3A0 := universal_multiblock_tandem_run_cycle_bound (15 * 10 ^ 55) 14
    (15 * (10 : ℝ) ^ 55) (by positivity) hC14_le pade_kappa14_hasLogMeasure
  refine ⟨h3A0, ?_⟩
  intro hTrack5A hTrack5C S x₀ x_max hS hx hnontriv hcyc hprim hx_max hx_hit
  obtain ⟨_, _, _, hdich⟩ :=
    cycle_two_regime_poly_vs_large_excursion_dichotomy A (1 / 100 : ℝ) (by norm_num)
  rcases (hdich S x₀ x_max hS hx hnontriv hcyc hprim hx_max).1 with h5A | h5C
  · exact hTrack5A S x₀ x_max hS hx hnontriv hcyc hprim hx_max hx_hit h5A
  · obtain ⟨u₀, hu₀, hu_max⟩ := exists_cycle_argmax hS hcyc
    obtain ⟨v₀, hv₀, hv_min, hdur, _, _, _⟩ :=
      scale_inverted_exponential_return_glide_duration S x₀ hS hx hcyc
    have ⟨t_hit, _, ht_eq⟩ := hx_hit
    have hxmax_le_u : x_max ≤ iterShortcut u₀ x₀ := by rw [← ht_eq]; exact hu_max t_hit
    have hu_SA : S ^ A < iterShortcut u₀ x₀ := lt_of_lt_of_le h5C hxmax_le_u
    have hlor := (large_excursion_lorenz_overdefect_logarithmic_floor.2
      S x₀ A hS hx hnontriv hcyc hA16 ⟨u₀, hu₀, hu_SA⟩).1
    have hdesc := peak_descent_forced_excess_halving_ratio.2
      S x₀ u₀ v₀ hS hx hnontriv hcyc hu₀ hv₀ hu_max hv_min
    have hdesc_nat := hdesc.2.2.2.1
    have hdesc_14 := hdesc.2.2.2.2.2.2 A (by omega) hu_SA
    have hpinch_pack :
        ∃ u₀' < S, ∃ v₀' < S,
          (∀ k, iterShortcut k x₀ ≤ iterShortcut u₀' x₀) ∧
          (∀ k, iterShortcut v₀' x₀ ≤ iterShortcut k x₀) ∧
          2 ^ (Nat.log 2 (iterShortcut v₀' x₀) / 15) ≤ 5300 * S ∧
          (((A - 15 : ℕ) : ℝ) * (Real.log (S : ℝ) / Real.log 2) -
              Real.log (6 * (10 : ℝ) ^ 56) / Real.log 2 ≤
            (lorenzOverDefect S (fun t => iterShortcut t x₀) : ℝ)) ∧
          let S_down := if u₀' < v₀' then v₀' - u₀' else S + v₀' - u₀'
          let m_down := shortcutOnes (parityVec S_down (iterShortcut u₀' x₀))
          3 ^ m_down * iterShortcut u₀' x₀ < 2 ^ S_down * (2 * iterShortcut v₀' x₀) ∧
          (S : ℝ) ^ (A - 15) / (2 * (5 * (10 : ℝ) ^ 55)) <
            (2 : ℝ) ^ S_down / (3 : ℝ) ^ m_down := by
      refine ⟨u₀, hu₀, v₀, hv₀, hu_max, hv_min, hdur.1, hlor, ?_⟩
      dsimp only
      exact ⟨hdesc_nat, hdesc_14⟩
    have hgpf : ∀ B : ℕ, ∃ X₀ : ℕ, X₀ ≤ x_max →
        ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (2 ^ S - 3 ^ shortcutOnes (parityVec S x₀)) := by
      intro B
      obtain ⟨_, X₀, _, _, hX0_fn, _⟩ := p_adic_prime_divisibility_vs_excursion_peak_floor B
      exact ⟨X₀, fun hle => hX0_fn S x₀ x_max hS hx hcyc hx_hit hle⟩
    exact hTrack5C S x₀ x_max hS hx hnontriv hcyc hprim hx_max hx_hit h5C hpinch_pack hgpf

end CollatzAnalytic.ExcursionSpreadReturnPinch
