/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.IterativeLargeSieveBootstrapAndBilinearGramDualityCore

/-!
# Möbius Cubic Large-Sieve Amplification & Gram Contraction (`#480`)

Resolves Track 68F (`OAI/NumberTheory/CubicGram/SieveImprovement` clean-room non-linear Möbius
cubic large-sieve amplification `cgSieveImprove ξ = (6ξ - 4) / (3ξ - 1)` paired with strict
dominance over `#474`'s linear-geometric `sieveExponent n = 4/3 + (2/3)^(n+1)` and discrete
bilinear Gram duality):
1. **Clean-Room `OAI/NumberTheory/CubicGram/SieveImprovement` (`0` Premises):**
   Defines `cgSieveImprove`, `cgSieveAmplify`, and `cgSieveRecurrenceShape`, proving all 8
   algebraic & monotone invariants (`cg_sieveImprove_properties`), two-scale amplification
   `cg_sieve_amplification_numerical`, and polynomial scale control `cg_sieve_amplification_size`.
2. **Strict Dominance Over `#474`'s Linear-Geometric Bootstrap (`0` Premises):**
   Proves `4 / 3 < cgSieveImprove^[n] 2 ≤ 2` for all `n`, strict inequality
   `cgSieveImprove^[n] 2 < sieveExponent n` for **every** `n ≥ 1` (since `cgSieveImprove ξ <
   sieveStep ξ` whenever `4/3 < ξ`), and convergence `Tendsto (fun n => cgSieveImprove^[n] 2)
   atTop (nhds (4 / 3))`.
3. **Bilinear Gram Duality Coupling (`#474`):**
   Pairs the accelerated Möbius exponent ladder with `#474`'s exact `ZMod N` Schur `L¹` Gram bound.
-/

namespace CollatzAnalytic.MobiusCubicLargeSieveAmplificationAndGramContractionCore

open scoped BigOperators Classical Topology
open Filter
open CollatzAnalytic
open CollatzAnalytic.TwoThreeFejerEquidistributionAndVanDerCorputCore
open CollatzAnalytic.IterativeLargeSieveBootstrapAndBilinearGramDualityCore

/-! ## 1. Clean-Room `OAI/NumberTheory/CubicGram/SieveImprovement` -/

/-- Möbius large-sieve exponent map `(6ξ - 4) / (3ξ - 1)` (`OAI` `sieveImprove`). -/
noncomputable def cgSieveImprove (ξ : ℝ) : ℝ :=
  (6 * ξ - 4) / (3 * ξ - 1)

/-- Möbius scale-balancing exponent `(6ξ - 5) / (3ξ - 1)` (`OAI` `sieveAmplify`). -/
noncomputable def cgSieveAmplify (ξ : ℝ) : ℝ :=
  (6 * ξ - 5) / (3 * ξ - 1)

/-- Two-parameter cubic large-sieve recurrence envelope (`OAI` `sieveRecurrenceShape`). -/
noncomputable def cgSieveRecurrenceShape (ξ P N : ℝ) : ℝ :=
  P + (P * N) ^ (2 / 3 : ℝ) + P ^ (1 - ξ) * N ^ (2 * ξ - 1) + N

lemma cg_sieveRecurrenceShape_nonneg {ξ P N : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) :
    0 ≤ cgSieveRecurrenceShape ξ P N := by
  unfold cgSieveRecurrenceShape
  positivity

private lemma cg_max_le_add_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max a b ≤ a + b :=
  max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)

/-- **Eight Möbius Amplification Invariants (`OAI/NumberTheory/CubicGram/SieveImprovement`, `0` Premises):**
On `[4/3, 2]`, `cgSieveAmplify ξ ∈ [1, 2]`, `cgSieveImprove ξ ∈ [4/3, ξ]`, exact scale matching
`(2/3)(α + 1) = f(ξ)` and `α(1 - ξ) + 2ξ - 1 = f(ξ)`, and linear-geometric domination
`f(ξ) ≤ 4/3 + (2/3)(ξ - 4/3) = sieveStep ξ`. -/
theorem cg_sieveImprove_properties {ξ : ℝ} (hξ : 4 / 3 ≤ ξ) (_hξ2 : ξ ≤ 2) :
    1 ≤ cgSieveAmplify ξ ∧ cgSieveAmplify ξ ≤ 2 ∧
    4 / 3 ≤ cgSieveImprove ξ ∧ cgSieveImprove ξ ≤ ξ ∧
    cgSieveAmplify ξ ≤ cgSieveImprove ξ ∧
    (2 / 3 : ℝ) * (cgSieveAmplify ξ + 1) = cgSieveImprove ξ ∧
    cgSieveAmplify ξ * (1 - ξ) + 2 * ξ - 1 = cgSieveImprove ξ ∧
    cgSieveImprove ξ ≤ sieveStep ξ := by
  have hd : 0 < 3 * ξ - 1 := by linarith
  unfold cgSieveAmplify cgSieveImprove sieveStep
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ hd).mpr (by linarith)
  · exact (div_le_iff₀ hd).mpr (by linarith)
  · exact (le_div_iff₀ hd).mpr (by linarith)
  · exact (div_le_iff₀ hd).mpr (by nlinarith [sq_nonneg (3 * ξ - 4)])
  · exact div_le_div_of_nonneg_right (by linarith) hd.le
  · field_simp [ne_of_gt hd]; ring
  · apply (eq_div_iff hd.ne').mpr
    have he := div_mul_cancel₀ (6 * ξ - 5) hd.ne'
    nlinarith [congrArg (fun x : ℝ => x * (ξ - 1)) he]
  · exact (div_le_iff₀ hd).mpr (by nlinarith [sq_nonneg (3 * ξ - 4)])

/-- **Two-Scale Amplification Envelope (`OAI` `sieve_amplification_numerical`, `0` Premises):**
Balancing `P = max M (N ^ cgSieveAmplify ξ)` compresses the cubic recurrence below
`4 * (M + (M * N)^(2/3) + N ^ cgSieveImprove ξ)`. -/
theorem cg_sieve_amplification_numerical {ξ M N : ℝ} (hξ : 4 / 3 ≤ ξ) (hξ2 : ξ ≤ 2)
    (hN : 1 ≤ N) (hNM : N ≤ M) :
    cgSieveRecurrenceShape ξ (max M (N ^ cgSieveAmplify ξ)) N ≤
      4 * (M + (M * N) ^ (2 / 3 : ℝ) + N ^ cgSieveImprove ξ) := by
  obtain ⟨_ha, _ha2, hf, _hfξ, haf, hafid, herrid, _hcon⟩ := cg_sieveImprove_properties hξ hξ2
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hM0 : 0 < M := hN0.trans_le hNM
  have hfirst : max M (N ^ cgSieveAmplify ξ) ≤ M + N ^ cgSieveImprove ξ := by
    apply max_le
    · exact le_add_of_nonneg_right (by positivity)
    · exact (Real.rpow_le_rpow_of_exponent_le hN haf).trans (le_add_of_nonneg_left hM0.le)
  have hmixed : (max M (N ^ cgSieveAmplify ξ) * N) ^ (2 / 3 : ℝ) ≤
      (M * N) ^ (2 / 3 : ℝ) + N ^ cgSieveImprove ξ := by
    rw [max_mul_of_nonneg _ _ hN0.le, Real.rpow_max (by positivity) (by positivity) (by norm_num)]
    have he : (N ^ cgSieveAmplify ξ * N) ^ (2 / 3 : ℝ) = N ^ cgSieveImprove ξ := by
      rw [← Real.rpow_add_one hN0.ne', ← Real.rpow_mul hN0.le]
      congr 1
      nlinarith [hafid]
    rw [he]
    exact cg_max_le_add_of_nonneg (by positivity) (by positivity)
  have herr : (max M (N ^ cgSieveAmplify ξ)) ^ (1 - ξ) * N ^ (2 * ξ - 1) ≤
      N ^ cgSieveImprove ξ := by
    calc (max M (N ^ cgSieveAmplify ξ)) ^ (1 - ξ) * N ^ (2 * ξ - 1)
        ≤ (N ^ cgSieveAmplify ξ) ^ (1 - ξ) * N ^ (2 * ξ - 1) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _) (by linarith))
              (by positivity)
      _ = N ^ cgSieveImprove ξ := by
            rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
            congr 1
            linarith [herrid]
  have hNf : N ≤ N ^ cgSieveImprove ξ := by
    calc N = N ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ N ^ cgSieveImprove ξ := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hmix0 : 0 ≤ (M * N) ^ (2 / 3 : ℝ) := by positivity
  unfold cgSieveRecurrenceShape
  linarith

/-- **Polynomial Parameter Control (`OAI` `sieve_amplification_size`, `0` Premises):**
`max M (N ^ cgSieveAmplify ξ) * N ≤ (M * N)^2` whenever `1 ≤ N ≤ M`. -/
theorem cg_sieve_amplification_size {ξ M N : ℝ} (hξ : 4 / 3 ≤ ξ) (hξ2 : ξ ≤ 2)
    (hN : 1 ≤ N) (hNM : N ≤ M) :
    max M (N ^ cgSieveAmplify ξ) * N ≤ (M * N) ^ 2 := by
  have hM1 : 1 ≤ M := hN.trans hNM
  have hN0 : 0 ≤ N := (zero_lt_one.trans_le hN).le
  have ha2 := (cg_sieveImprove_properties hξ hξ2).2.1
  have hp : max M (N ^ cgSieveAmplify ξ) ≤ M ^ 2 := by
    apply max_le
    · nlinarith
    · calc N ^ cgSieveAmplify ξ ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN ha2
        _ = N ^ 2 := Real.rpow_two _
        _ ≤ M ^ 2 := by gcongr
  calc max M (N ^ cgSieveAmplify ξ) * N ≤ M ^ 2 * N := mul_le_mul_of_nonneg_right hp hN0
    _ ≤ (M * N) ^ 2 := by nlinarith [mul_nonneg (sq_nonneg M) (show 0 ≤ N ^ 2 - N by nlinarith)]

/-! ## 2. Strict Dominance Over `#474`'s Linear-Geometric Bootstrap -/

lemma cg_sieveImprove_strict_lt_step {ξ : ℝ} (hξ : 4 / 3 < ξ) :
    cgSieveImprove ξ < sieveStep ξ := by
  have hd : 0 < 3 * ξ - 1 := by linarith
  unfold cgSieveImprove sieveStep
  rw [div_lt_iff₀ hd]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hξ)]

lemma cg_sieveImprove_strict_bounds (n : ℕ) :
    (4 / 3 : ℝ) < (cgSieveImprove^[n] 2) ∧ (cgSieveImprove^[n] 2) ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hhd : 0 < 3 * (cgSieveImprove^[k] 2) - 1 := by linarith [ih.1]
      have hgt : (4 / 3 : ℝ) < cgSieveImprove (cgSieveImprove^[k] 2) := by
        have hk1 := ih.1
        rw [cgSieveImprove, lt_div_iff₀ hhd]
        linarith
      have hle : cgSieveImprove (cgSieveImprove^[k] 2) ≤ 2 :=
        ((cg_sieveImprove_properties ih.1.le ih.2).2.2.2.1).trans ih.2
      exact ⟨hgt, hle⟩

/-- **Strict Dominance Over `#474` Linear-Geometric Exponents (`0` Premises):**
For every iteration `n ≥ 1`, `cgSieveImprove^[n] 2` lies strictly below `#474`'s
`sieveExponent n = 4/3 + (2/3)^(n+1)` while converging monotonically to `4/3`. -/
theorem cg_mobius_strictly_beats_geometric_bootstrap :
    (∀ {n : ℕ}, 1 ≤ n → cgSieveImprove^[n] 2 < sieveExponent n) ∧
    Tendsto (fun n : ℕ => cgSieveImprove^[n] 2) atTop (𝓝 (4 / 3 : ℝ)) := by
  have hle_or_lt : ∀ n : ℕ, cgSieveImprove^[n] 2 ≤ sieveExponent n ∧
      (1 ≤ n → cgSieveImprove^[n] 2 < sieveExponent n) := by
    intro n
    induction n with
    | zero =>
        rw [Function.iterate_zero_apply, ils_sieveExponent_zero]
        exact ⟨le_rfl, fun h => by omega⟩
    | succ k ih =>
        rw [Function.iterate_succ_apply', ← ils_sieveExponent_succ k]
        have hk := cg_sieveImprove_strict_bounds k
        have h1 : cgSieveImprove (cgSieveImprove^[k] 2) < sieveStep (cgSieveImprove^[k] 2) :=
          cg_sieveImprove_strict_lt_step hk.1
        have h2 : sieveStep (cgSieveImprove^[k] 2) ≤ sieveStep (sieveExponent k) := by
          unfold sieveStep
          linarith [ih.1]
        have hlt := lt_of_lt_of_le h1 h2
        exact ⟨hlt.le, fun _ => hlt⟩
  have htend : Tendsto (fun n : ℕ => cgSieveImprove^[n] 2) atTop (𝓝 (4 / 3 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ils_sieveExponent_tendsto
      (fun n => (cg_sieveImprove_strict_bounds n).1.le) (fun n => (hle_or_lt n).1)
  exact ⟨fun hn => (hle_or_lt _).2 hn, htend⟩

/-- **Unified Track 68F Principal Theorem (`#480`):**
Combines (1) clean-room `OAI/NumberTheory/CubicGram/SieveImprovement` 8 Möbius algebraic
invariants & two-scale numerical amplification envelope, (2) polynomial parameter bound
`max M (N ^ α) * N ≤ (M * N)^2`, (3) strict dominance `cgSieveImprove^[n] 2 < sieveExponent n`
for all `n ≥ 1` with limit `4 / 3`, and (4) `#474`'s exact `ZMod N` bilinear Gram Schur `L¹` bound. -/
theorem mobius_cubic_large_sieve_amplification_and_gram_contraction :
    (∀ {ξ : ℝ}, 4 / 3 ≤ ξ → ξ ≤ 2 →
      1 ≤ cgSieveAmplify ξ ∧ cgSieveAmplify ξ ≤ 2 ∧
      4 / 3 ≤ cgSieveImprove ξ ∧ cgSieveImprove ξ ≤ ξ ∧
      cgSieveImprove ξ ≤ sieveStep ξ) ∧
    (∀ {ξ M N : ℝ}, 4 / 3 ≤ ξ → ξ ≤ 2 → 1 ≤ N → N ≤ M →
      cgSieveRecurrenceShape ξ (max M (N ^ cgSieveAmplify ξ)) N ≤
        4 * (M + (M * N) ^ (2 / 3 : ℝ) + N ^ cgSieveImprove ξ) ∧
      max M (N ^ cgSieveAmplify ξ) * N ≤ (M * N) ^ 2) ∧
    ((∀ {n : ℕ}, 1 ≤ n → cgSieveImprove^[n] 2 < sieveExponent n) ∧
      Tendsto (fun n : ℕ => cgSieveImprove^[n] 2) atTop (𝓝 (4 / 3 : ℝ))) ∧
    (∀ (N : ℕ) [NeZero N], 1 ≤ N → ∀ (Ξ : Finset (ZMod N)) (a : ZMod N → ℂ),
      ∑ ξ ∈ Ξ, ‖∑ x : ZMod N, a x * stdChar N (ξ * x)‖ ^ 2 ≤
        (∑ d : ZMod N, ‖gramKernel N Ξ d‖) * ∑ x : ZMod N, ‖a x‖ ^ 2) := by
  refine ⟨?_, ?_, cg_mobius_strictly_beats_geometric_bootstrap, ?_⟩
  · intro ξ h1 h2
    have h := cg_sieveImprove_properties h1 h2
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · intro ξ M N h1 h2 hN hNM
    exact ⟨cg_sieve_amplification_numerical h1 h2 hN hNM,
      cg_sieve_amplification_size h1 h2 hN hNM⟩
  · intro N _ hN Ξ a
    exact (iterative_large_sieve_bootstrap_and_bilinear_gram_duality.2.2.1 N hN Ξ a).2

end CollatzAnalytic.MobiusCubicLargeSieveAmplificationAndGramContractionCore
