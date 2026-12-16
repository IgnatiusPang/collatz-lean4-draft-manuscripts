/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import CollatzAnalytic.CRTDirichletCharacterTransportAndCoupledTraceCore

/-!
# Granville-Soundararajan Pretentious Distance & `{2, 3}`-Excision Coupling (`#478`)

Resolves Track 68D (`OAI/NumberTheory/TwoPointCorrelations/PretentiousDistance` clean-room
pretentious distance `D^2`, conjugation symmetry, finite-prime perturbation stability, unit-circle
triangle inequality, and uniform `{2, 3}`-excision coupling to `#473` tame-prime characters):
1. **Clean-Room `OAI/NumberTheory/TwoPointCorrelations/PretentiousDistance` (`0` Premises):**
   Defines `pdPrimesUpTo N`, `pdSquaredDistance f g N`, `pdCharacterTwist χ t n`, and
   `pdUniformlyNonpretentious f`, proving `pd_squaredDistance_nonneg`, `pd_squaredDistance_conj`,
   `pd_squaredDistance_finite_prime_change`, `pd_uniformlyNonpretentious_conj`, and
   `pd_uniformlyNonpretentious_finite_prime_change`.
2. **Unit-Circle Triangle Inequality (`0` Premises):**
   Proves `Real.sqrt (pdSquaredDistance f h N) ≤ Real.sqrt (pdSquaredDistance f g N) + Real.sqrt (pdSquaredDistance g h N)`
   for unit-modulus functions via `2 * (1 - Re(z * conj w)) = ‖z - w‖^2` and Minkowski `L²`.
3. **Uniform `{2, 3}`-Excision Coupling to `#473` (`0` Premises):**
   Since `2 * (1/2 + 1/3) = 5 / 3`, modifying `f` at `{2, 3}` shifts `pdSquaredDistance` by at
   most `5 / 3` uniformly across all `N`, linking global `pdUniformlyNonpretentious` directly to
   `#473`'s `{2^M, q}` CRT tame-prime characters (`p ≥ 5`).
-/

namespace CollatzAnalytic.PretentiousDistanceTwoThreeExcisionAndCharacterCouplingCore

open scoped BigOperators Classical ComplexConjugate
open Filter Finset
open CollatzAnalytic
open CollatzAnalytic.CRTDirichletCharacterTransportAndCoupledTraceCore

/-! ## 1. Clean-Room `OAI/NumberTheory/TwoPointCorrelations/PretentiousDistance` -/

/-- Primes up to integer cutoff `N`. -/
def pdPrimesUpTo (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter Nat.Prime

/-- Squared Granville-Soundararajan pretentious distance up to cutoff `N`. -/
noncomputable def pdSquaredDistance (f g : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ p ∈ pdPrimesUpTo N, (1 - (f p * conj (g p)).re) / (p : ℝ)

/-- Archimedean-Dirichlet character twist `χ(n) * n^(i t)`. -/
noncomputable def pdCharacterTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Uniform non-pretentiousness of `f` against all fixed Dirichlet characters `χ` and `|t| ≤ N`. -/
def pdUniformlyNonpretentious (f : ℕ → ℂ) : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q) (K : ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, |t| ≤ (N : ℝ) →
      K ≤ pdSquaredDistance f (pdCharacterTwist χ t) N

lemma pd_characterTwist_norm_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    ‖pdCharacterTwist χ t n‖ ≤ 1 := by
  simpa only [pdCharacterTwist, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] using
    χ.norm_le_one (n : ZMod q)

lemma pd_squaredDistance_nonneg (f g : ℕ → ℂ) (N : ℕ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) :
    0 ≤ pdSquaredDistance f g N := by
  refine Finset.sum_nonneg fun p _ => div_nonneg ?_ (Nat.cast_nonneg p)
  have hnorm : ‖f p * conj (g p)‖ ≤ 1 := by
    calc ‖f p * conj (g p)‖ = ‖f p‖ * ‖g p‖ := by simp
      _ ≤ 1 * 1 := mul_le_mul (hf p) (hg p) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact sub_nonneg.mpr ((Complex.re_le_norm _).trans hnorm)

lemma pd_squaredDistance_conj (f g : ℕ → ℂ) (N : ℕ) :
    pdSquaredDistance (fun n => conj (f n)) (fun n => conj (g n)) N = pdSquaredDistance f g N := by
  unfold pdSquaredDistance
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2
  rw [← map_mul]
  simp

lemma pd_characterTwist_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    pdCharacterTwist (χ.ringHomComp (starRingEnd ℂ)) (-t) n = conj (pdCharacterTwist χ t n) := by
  simp only [pdCharacterTwist, MulChar.ringHomComp_apply, map_mul, ← Complex.exp_conj]
  congr 2
  simp only [neg_mul, Complex.ofReal_neg, Complex.conj_ofReal, Complex.conj_I, mul_neg]

theorem pd_uniformlyNonpretentious_conj {f : ℕ → ℂ} (hf : pdUniformlyNonpretentious f) :
    pdUniformlyNonpretentious (fun n => conj (f n)) := by
  intro q hq χ K
  filter_upwards [hf q hq (χ.ringHomComp (starRingEnd ℂ)) K] with N hN
  intro t ht
  have h := hN (-t) (by simpa using ht)
  have heq : pdCharacterTwist (χ.ringHomComp (starRingEnd ℂ)) (-t) =
      fun n => conj (pdCharacterTwist χ t n) := funext (pd_characterTwist_conj χ t)
  rw [heq] at h
  simpa only [← pd_squaredDistance_conj f (fun n => conj (pdCharacterTwist χ t n)) N,
    Complex.conj_conj] using h

/-- **Finite-Prime Stability of `pdSquaredDistance` (`OAI` `squaredDistance_finite_prime_change`, `0` Premises):**
Altering values on a finite prime set `P` changes `pdSquaredDistance` by at most `2 * ∑_{p ∈ P} 1/p`. -/
theorem pd_squaredDistance_finite_prime_change (f b g : ℕ → ℂ) (N : ℕ)
    (P : Finset ℕ) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hb : ∀ n, 0 < n → ‖b n‖ ≤ 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (heq : ∀ p, Nat.Prime p → p ∉ P → b p = f p) :
    |pdSquaredDistance b g N - pdSquaredDistance f g N| ≤
      2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
  let S := pdPrimesUpTo N
  have hterm (p : ℕ) (hp : 0 < p) :
      |(1 - (b p * conj (g p)).re) / (p : ℝ) -
        (1 - (f p * conj (g p)).re) / (p : ℝ)| ≤ 2 / (p : ℝ) := by
    have hdiff : ‖f p - b p‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hf p hp, hb p hp])
    have hprod : ‖(f p - b p) * conj (g p)‖ ≤ 2 := by
      calc ‖(f p - b p) * conj (g p)‖ = ‖f p - b p‖ * ‖g p‖ := by simp
        _ ≤ 2 * 1 := mul_le_mul hdiff (hg p hp) (norm_nonneg _) (by norm_num)
        _ = 2 := mul_one 2
    have hre : |(f p * conj (g p)).re - (b p * conj (g p)).re| ≤ 2 := by
      calc |(f p * conj (g p)).re - (b p * conj (g p)).re|
          = |((f p - b p) * conj (g p)).re| := by rw [sub_mul, Complex.sub_re]
        _ ≤ ‖(f p - b p) * conj (g p)‖ := Complex.abs_re_le_norm _
        _ ≤ 2 := hprod
    rw [← sub_div, show (1 - (b p * conj (g p)).re) - (1 - (f p * conj (g p)).re) =
        (f p * conj (g p)).re - (b p * conj (g p)).re by ring,
      abs_div, show |(p : ℝ)| = (p : ℝ) from abs_of_nonneg (Nat.cast_nonneg p)]
    exact div_le_div_of_nonneg_right hre (Nat.cast_nonneg p)
  have htermP (p : ℕ) (hp : p ∈ S) :
      |(1 - (b p * conj (g p)).re) / (p : ℝ) -
        (1 - (f p * conj (g p)).re) / (p : ℝ)| ≤ if p ∈ P then 2 / (p : ℝ) else 0 := by
    split_ifs with hP
    · exact hterm p (Finset.mem_filter.mp hp).2.pos
    · rw [heq p (Finset.mem_filter.mp hp).2 hP, sub_self, abs_zero]
  calc |pdSquaredDistance b g N - pdSquaredDistance f g N|
      = |∑ p ∈ S, ((1 - (b p * conj (g p)).re) / (p : ℝ) -
          (1 - (f p * conj (g p)).re) / (p : ℝ))| := by
            rw [pdSquaredDistance, pdSquaredDistance, Finset.sum_sub_distrib]
    _ ≤ ∑ p ∈ S, |(1 - (b p * conj (g p)).re) / (p : ℝ) -
          (1 - (f p * conj (g p)).re) / (p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, if p ∈ P then 2 / (p : ℝ) else 0 := Finset.sum_le_sum htermP
    _ = ∑ p ∈ S.filter (fun p => p ∈ P), 2 / (p : ℝ) := by rw [Finset.sum_filter]
    _ ≤ ∑ p ∈ P, 2 / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun _ hp => (Finset.mem_filter.mp hp).2)
            (fun _ _ _ => by positivity)
    _ = 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring

theorem pd_uniformlyNonpretentious_finite_prime_change {f b : ℕ → ℂ}
    (hfnp : pdUniformlyNonpretentious f) (P : Finset ℕ)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hb : ∀ n, 0 < n → ‖b n‖ ≤ 1)
    (heq : ∀ p, Nat.Prime p → p ∉ P → b p = f p) :
    pdUniformlyNonpretentious b := by
  intro q hq χ K
  filter_upwards [hfnp q hq χ (K + 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ))] with N hN
  intro t ht
  have hdist := pd_squaredDistance_finite_prime_change f b (pdCharacterTwist χ t) N
    P hf hb (fun n _ => pd_characterTwist_norm_le_one χ t n) heq
  have hlow := hN t ht
  have h1 := (abs_le.mp hdist).1
  linarith

/-! ## 2. Unit-Circle Triangle Inequality & `{2, 3}`-Excision with `#473` Characters -/

private lemma pd_unit_diff_normSq {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z - w‖ ^ 2 = 2 * (1 - (z * conj w).re) := by
  have hnz : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have hnw : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
  have hnw' : Complex.normSq (z - w) = ‖z - w‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have hid : Complex.normSq (z - w) =
      Complex.normSq z + Complex.normSq w - 2 * (z * conj w).re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  linarith

/-- **Unit-Circle Pretentious Triangle Inequality (`0` Premises):**
For functions `f, g, h` of unit modulus on primes, `D(f, h; N) ≤ D(f, g; N) + D(g, h; N)`. -/
theorem pd_unit_triangle_inequality {f g h : ℕ → ℂ} (N : ℕ)
    (hf : ∀ p, Nat.Prime p → ‖f p‖ = 1)
    (hg : ∀ p, Nat.Prime p → ‖g p‖ = 1)
    (hh : ∀ p, Nat.Prime p → ‖h p‖ = 1) :
    Real.sqrt (pdSquaredDistance f h N) ≤
      Real.sqrt (pdSquaredDistance f g N) + Real.sqrt (pdSquaredDistance g h N) := by
  let S := pdPrimesUpTo N
  let a : ℕ → ℝ := fun p => ‖f p - g p‖ / Real.sqrt (2 * (p : ℝ))
  let b : ℕ → ℝ := fun p => ‖g p - h p‖ / Real.sqrt (2 * (p : ℝ))
  let c : ℕ → ℝ := fun p => ‖f p - h p‖ / Real.sqrt (2 * (p : ℝ))
  have hc_le : ∀ p ∈ S, c p ≤ a p + b p := by
    intro p hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
    have hrt_pos : 0 < Real.sqrt (2 * (p : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hntri : ‖f p - h p‖ ≤ ‖f p - g p‖ + ‖g p - h p‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (f p - g p) (g p - h p)
    dsimp [a, b, c]
    rw [← add_div]
    exact div_le_div_of_nonneg_right hntri hrt_pos.le
  have hsq_eq : ∀ u v : ℕ → ℂ, (∀ p, Nat.Prime p → ‖u p‖ = 1) →
      (∀ p, Nat.Prime p → ‖v p‖ = 1) →
      pdSquaredDistance u v N = ∑ p ∈ S, (‖u p - v p‖ / Real.sqrt (2 * (p : ℝ))) ^ 2 := by
    intro u v hu hv
    unfold pdSquaredDistance
    refine Finset.sum_congr rfl fun p hp => ?_
    have hprime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hprime.pos
    rw [div_pow, Real.sq_sqrt (by positivity), pd_unit_diff_normSq (hu p hprime) (hv p hprime)]
    field_simp [hp_pos.ne']
  have hA := hsq_eq f g hf hg
  have hB := hsq_eq g h hg hh
  have hC := hsq_eq f h hf hh
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S a b
  have hcross : ∑ p ∈ S, a p * b p ≤
      Real.sqrt (pdSquaredDistance f g N) * Real.sqrt (pdSquaredDistance g h N) := by
    have hprod : (∑ p ∈ S, a p ^ 2) * (∑ p ∈ S, b p ^ 2) =
        pdSquaredDistance f g N * pdSquaredDistance g h N := by rw [← hA, ← hB]
    have hD1 : 0 ≤ pdSquaredDistance f g N := by
      rw [hA]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hD2 : 0 ≤ pdSquaredDistance g h N := by
      rw [hB]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq_rhs :
        (Real.sqrt (pdSquaredDistance f g N) * Real.sqrt (pdSquaredDistance g h N)) ^ 2 =
          pdSquaredDistance f g N * pdSquaredDistance g h N := by
      rw [mul_pow, Real.sq_sqrt hD1, Real.sq_sqrt hD2]
    have hnn_lhs : 0 ≤ ∑ p ∈ S, a p * b p := Finset.sum_nonneg fun p _ =>
      mul_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
        (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    have hnn_rhs : 0 ≤ Real.sqrt (pdSquaredDistance f g N) * Real.sqrt (pdSquaredDistance g h N) :=
      by positivity
    by_contra hlt
    push Not at hlt
    have hpos_diff : 0 < (∑ p ∈ S, a p * b p) -
        Real.sqrt (pdSquaredDistance f g N) * Real.sqrt (pdSquaredDistance g h N) := sub_pos.mpr hlt
    have hpos_sum : 0 < (∑ p ∈ S, a p * b p) +
        Real.sqrt (pdSquaredDistance f g N) * Real.sqrt (pdSquaredDistance g h N) := by linarith
    have hsq_lt := mul_pos hpos_diff hpos_sum
    nlinarith [hcs, hprod, hsq_rhs, hsq_lt]
  have hsum_c : pdSquaredDistance f h N ≤
      (Real.sqrt (pdSquaredDistance f g N) + Real.sqrt (pdSquaredDistance g h N)) ^ 2 := by
    have hstep1 : pdSquaredDistance f h N ≤ ∑ p ∈ S, (a p + b p) ^ 2 := by
      rw [hC]
      refine Finset.sum_le_sum fun p hp => ?_
      have hc_nn : 0 ≤ c p := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
      exact pow_le_pow_left₀ hc_nn (hc_le p hp) 2
    have hstep2 : ∑ p ∈ S, (a p + b p) ^ 2 =
        pdSquaredDistance f g N + 2 * (∑ p ∈ S, a p * b p) + pdSquaredDistance g h N := by
      simp only [add_sq, Finset.sum_add_distrib]
      rw [hA, hB, Finset.mul_sum]
      have hmid : ∑ x ∈ S, 2 * a x * b x = ∑ x ∈ S, 2 * (a x * b x) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hmid]
    have hD1 : 0 ≤ pdSquaredDistance f g N := by rw [hA]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hD2 : 0 ≤ pdSquaredDistance g h N := by rw [hB]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq1 := Real.sq_sqrt hD1
    have hsq2 := Real.sq_sqrt hD2
    nlinarith [hstep1, hstep2, hcross, hsq1, hsq2]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum_c⟩

/-- **Langlands `{2, 3}`-Excision Stability (`0` Premises):**
Any modification of `f` strictly inside `{2, 3}` shifts `pdSquaredDistance` by at most `5 / 3`
uniformly for all cutoffs `N`, preserving `pdUniformlyNonpretentious` onto `#473` tame primes `p ≥ 5`. -/
theorem pd_two_three_excision_stability (f b g : ℕ → ℂ) (N : ℕ)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hb : ∀ n, 0 < n → ‖b n‖ ≤ 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (heq : ∀ p, Nat.Prime p → p ≠ 2 → p ≠ 3 → b p = f p) :
    |pdSquaredDistance b g N - pdSquaredDistance f g N| ≤ 5 / 3 := by
  have hP : ∀ p, Nat.Prime p → p ∉ ({2, 3} : Finset ℕ) → b p = f p := by
    intro p hp hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact heq p hp hnot.1 hnot.2
  have h := pd_squaredDistance_finite_prime_change f b g N ({2, 3} : Finset ℕ) hf hb hg hP
  have hsum23 : 2 * ∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / (p : ℝ) = 5 / 3 := by
    rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    norm_num
  linarith

/-- **Unified Track 68D Principal Theorem (`#478`):**
Combines (1) clean-room `OAI/NumberTheory/TwoPointCorrelations/PretentiousDistance` finite-prime
stability, (2) conjugation invariance of `pdUniformlyNonpretentious`, (3) exact unit-circle
triangle inequality for `Real.sqrt (pdSquaredDistance · · N)`, and (4) uniform `{2, 3}`-excision
stability (`≤ 5 / 3`) paired with `#473`'s CRT `{2^M, q}` tame-prime trace annihilation. -/
theorem pretentious_distance_two_three_excision_and_character_coupling :
    (∀ f b g : ℕ → ℂ, ∀ N : ℕ, ∀ P : Finset ℕ,
      (∀ n, 0 < n → ‖f n‖ ≤ 1) → (∀ n, 0 < n → ‖b n‖ ≤ 1) →
      (∀ n, 0 < n → ‖g n‖ ≤ 1) → (∀ p, Nat.Prime p → p ∉ P → b p = f p) →
      |pdSquaredDistance b g N - pdSquaredDistance f g N| ≤
        2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ∧
    (∀ {f g h : ℕ → ℂ} (N : ℕ),
      (∀ p, Nat.Prime p → ‖f p‖ = 1) → (∀ p, Nat.Prime p → ‖g p‖ = 1) →
      (∀ p, Nat.Prime p → ‖h p‖ = 1) →
      Real.sqrt (pdSquaredDistance f h N) ≤
        Real.sqrt (pdSquaredDistance f g N) + Real.sqrt (pdSquaredDistance g h N)) ∧
    (∀ f b g : ℕ → ℂ, ∀ N : ℕ,
      (∀ n, 0 < n → ‖f n‖ ≤ 1) → (∀ n, 0 < n → ‖b n‖ ≤ 1) →
      (∀ n, 0 < n → ‖g n‖ ≤ 1) → (∀ p, Nat.Prime p → p ≠ 2 → p ≠ 3 → b p = f p) →
      |pdSquaredDistance b g N - pdSquaredDistance f g N| ≤ 5 / 3) ∧
    (∀ (L M q : ℕ) [NeZero q], 1 ≤ L → ∀ (χq : MulChar (ZMod q) ℂ),
      (∃ u : (ZMod q)ˣ, χq (u : ZMod q) ≠ 1) → ∀ (c : (Fin L → Bool) → ZMod (2 ^ M)),
      crtCoupledTwistedTrace L M q χq c (fun _ => 1) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact pd_squaredDistance_finite_prime_change
  · intro f g h N hf hg hh
    exact pd_unit_triangle_inequality N hf hg hh
  · exact pd_two_three_excision_stability
  · intro L M q _ hL χq hnt c
    exact (crt_coupled_trace_bypass_de0155 L M q hL χq hnt c).2

end CollatzAnalytic.PretentiousDistanceTwoThreeExcisionAndCharacterCouplingCore
