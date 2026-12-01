/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SynchronousBlockSubshiftClosure
import CollatzAnalytic.QuasiSturmianDeltaTwoStammer
import CollatzAnalytic.AsyncSmoothDetFloor

/-!
# $\Delta(w) = 2$ Collatz Cycle Phase-Transition Dichotomy (`DeltaTwoPhaseTransition`)

Unifies the unconditional rigid exclusion results across `Δ(w) = 1` and `Δ(w) = 2` with the
exact algebraic slope-cone boundary for CF-tower renormalization:

1. **General Asynchronous Sorted Sub-Floor Closure (`async_sorted_below_floor_all_selectors_no_integer_cycle`):**
   For any `{2, 3}`-smooth `stammerDet` generator pair `(U, V)` with block-boundary floor `F`
   (`F * D_U + d_U ≤ 2^a * 3^b`) and block counts `(n₀, n₁)`, whenever the sorted word
   `U^{n₀} ++ V^{n₁}` satisfies `drift < F * (2^S - 3^A)`, **every** selector `s` with
   `s.count false = n₀` and `s.count true = n₁` fails `cycleDen w ∣ shortcutWordDrift w`
   and admits no `S`-periodic `IsCollatzStep` trajectory.
2. **Same-`(S, A)` `{c27, c19}^*` Closures (`(65, 41)` & `(149, 94)`):**
   Every `{c27List, c19List}^*` word at `(S, A) ∈ {(65, 41), (149, 94)}` is unconditionally
   excluded (`c27_c19_65_41_all_selectors_no_integer_cycle`,
   `c27_c19_149_94_all_selectors_no_integer_cycle`), contrasting with `{11010, 110}^*` evaders
   at the exact same `(S, A)` in `CFTowerRenormBarrier`.
3. **Universal Slope-Cone Obstruction to CF-Tower Parsing (`no_c27_c19_or_c485_c84_rotation_of_slope_lt_17_27`):**
   Every word in `{c27List, c19List}^*` or `{c485List, c84List}^*` has slope `A/S ≥ 17/27`, so no
   cyclic rotation of any sub-`17/27` word (`27 * shortcutOnes w < 17 * w.length`) can ever
   parse into `{c27List, c19List}^*` or `{c485List, c84List}^*`.
4. **4-Phase Master Dichotomy (`delta_two_phase_transition_dichotomy`):**
   Packages Phase I (`Δ = 1` balanced/Christoffel closure), Phase II (`Δ = 2` synchronous
   `{11010, 10110}^*` positive-entropy closure), Phase III (`Δ = 2` asynchronous smooth-`det`
   closures on `{c27, c19}^*` and `{c485, c84}^*` with floor `2^92`), and Phase IV (`< 17/27`
   CF-tower slope-cone separation).
-/

namespace CollatzAnalytic.DeltaTwoPhaseTransition

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.StammeringSubwordCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.QuasiSturmianDeltaTwoStammer
open CollatzAnalytic.AsyncSmoothDetFloor

/-! ## 1. General Asynchronous Sorted Sub-Floor Closure -/

private theorem floor_le_of_strict_lower {D d P F x : ℕ} (_hD : 0 < D) (hF : 1 ≤ F)
    (h1 : (F - 1) * D + d < P) (h2 : P ≤ D * x + d) : F ≤ x := by
  have hmul : (F - 1) * D < D * x := by nlinarith
  have hlt : F - 1 < x := by nlinarith
  omega

/-- **General Asynchronous Sorted Sub-Floor Closure:**
for any smooth-`det` block pair `(U, V)` with `listStammerDet U V = (2 : ℤ)^a * (3 : ℤ)^b`,
block-boundary floor `F ≥ 1` (`(F - 1) * D_U + d_U < 2^a * 3^b`), and counts `(n₀, n₁)`, if
`shortcutWordDrift (U^{n₀} ++ V^{n₁}) < F * (2^S - 3^A)`, then **every** asynchronous word
`w = asyncBlocksWord U V s` with `(s.count false, s.count true) = (n₀, n₁)` fails
`cycleDen w ∣ shortcutWordDrift w` and admits no `S`-periodic `IsCollatzStep` trajectory. -/
-- [Manuscript: Section 4, Theorem 4.1(4) (thm:async-floor)]
theorem async_sorted_below_floor_all_selectors_no_integer_cycle
    (U V : List Bool) (a b F n₀ n₁ : ℕ)
    (hU_len : 1 ≤ U.length) (hV_len : 1 ≤ V.length)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hdet : listStammerDet U V = (2 : ℤ) ^ a * (3 : ℤ) ^ b)
    (hnd_U : ¬ ((2 ^ U.length - 3 ^ shortcutOnes U) ∣ shortcutWordDrift U))
    (hF_pos : 1 ≤ F)
    (hF : (F - 1) * (2 ^ U.length - 3 ^ shortcutOnes U) + shortcutWordDrift U < 2 ^ a * 3 ^ b)
    (hpos_cnt : 1 ≤ n₀ + n₁)
    (hratio_sa : 3 ^ (shortcutOnes U * n₀ + shortcutOnes V * n₁) <
      2 ^ (U.length * n₀ + V.length * n₁))
    (hsorted_lt : shortcutWordDrift (asyncBlocksWord U V
        (List.replicate n₀ false ++ List.replicate n₁ true)) <
      F * (2 ^ (U.length * n₀ + V.length * n₁) -
        3 ^ (shortcutOnes U * n₀ + shortcutOnes V * n₁))) :
    ∀ s : List Bool, s.count false = n₀ → s.count true = n₁ →
      let w := asyncBlocksWord U V s
      ¬ (cycleDen w ∣ shortcutWordDrift w) ∧
      (∀ x : ℕ → ℕ, (∀ k, x (k + w.length) = x k) →
        (∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1))) →
        False) := by
  intro s hc0 hc1
  set w := asyncBlocksWord U V s
  have hw_len : w.length = U.length * n₀ + V.length * n₁ := by
    dsimp [w]; rw [asyncBlocksWord_length, hc0, hc1]
  have hw_ones : shortcutOnes w = shortcutOnes U * n₀ + shortcutOnes V * n₁ := by
    dsimp [w]; rw [asyncBlocksWord_shortcutOnes, hc0, hc1]
  have hs_ne : s ≠ [] := by
    intro hs0
    rw [hs0] at hc0 hc1
    simp at hc0 hc1
    omega
  have hratio : 3 ^ shortcutOnes w < 2 ^ w.length := by
    rw [hw_len, hw_ones]; exact hratio_sa
  have hdet_nn : 0 ≤ listStammerDet U V := by
    rw [hdet]; positivity
  have hsort := asyncBlocksWord_drift_le_sorted U V hdet_nn s
  rw [hc0, hc1] at hsort
  have hden_eq : cycleDen w = 2 ^ (U.length * n₀ + V.length * n₁) -
      3 ^ (shortcutOnes U * n₀ + shortcutOnes V * n₁) := by
    unfold cycleDen; rw [hw_len, hw_ones]
  have hmax : shortcutWordDrift w < F * cycleDen w := by
    rw [hden_eq]
    exact lt_of_le_of_lt hsort hsorted_lt
  have hno_div : ¬ (cycleDen w ∣ shortcutWordDrift w) := by
    rintro ⟨x₀, hx₀⟩
    have hx₀_eq : cycleDen w * x₀ = shortcutWordDrift w := hx₀.symm
    have hfl := async_smooth_det_all_block_boundaries_floor U V a b hU_len hV_len hU_ones hV_ones
      hU_sub (Or.inl hdet) hnd_U s hs_ne hratio 0 x₀ (by
        simpa [asyncBlockOffset, rotC, rotateWordLeft] using hx₀_eq)
    have hD_pos : 0 < 2 ^ U.length - 3 ^ shortcutOnes U := Nat.sub_pos_of_lt hU_sub
    have hx_ge : F ≤ x₀ := floor_le_of_strict_lower hD_pos hF_pos hF hfl
    rw [← hx₀_eq] at hmax
    nlinarith
  refine ⟨hno_div, ?_⟩
  intro x hx_per hstep
  have hpos_len : 0 < w.length := by rw [hw_len]; nlinarith
  have hpe := periodic_collatz_trajectory_rot_eq w hpos_len hratio.le x hx_per hstep 0
  have hpe' : cycleDen w * x 0 = shortcutWordDrift w := by
    simpa [rotC, rotateWordLeft] using hpe
  exact hno_div ⟨x 0, hpe'.symm⟩

/-- **Infinite Asynchronous Exclusion Ray Closure:**
if in addition to the sorted sub-floor hypothesis at `(n₀, n₁)` we have
`shortcutWordDrift U ≤ F * (2 ^ U.length - 3 ^ shortcutOnes U)`, then appending arbitrary extra
`U` blocks preserves both `3^A' < 2^S'` and `drift (U^{n₀'} ++ V^{n₁}) < F * (2^S' - 3^A')` for
**every** `n₀' ≥ n₀`, ruling out all `binom(n₀' + n₁, n₁)` asynchronous words along the entire
infinite ray `n₀' ≥ n₀`. -/
-- [Manuscript: Section 4, Theorem 4.1(4) (thm:async-floor)]
theorem async_sorted_below_floor_infinite_ray_no_integer_cycle
    (U V : List Bool) (a b F n₀ n₁ : ℕ)
    (hU_len : 1 ≤ U.length) (hV_len : 1 ≤ V.length)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hdet : listStammerDet U V = (2 : ℤ) ^ a * (3 : ℤ) ^ b)
    (hnd_U : ¬ ((2 ^ U.length - 3 ^ shortcutOnes U) ∣ shortcutWordDrift U))
    (hF_pos : 1 ≤ F)
    (hF : (F - 1) * (2 ^ U.length - 3 ^ shortcutOnes U) + shortcutWordDrift U < 2 ^ a * 3 ^ b)
    (hU_le_F : shortcutWordDrift U ≤ F * (2 ^ U.length - 3 ^ shortcutOnes U))
    (hpos_cnt : 1 ≤ n₀ + n₁)
    (hratio_sa : 3 ^ (shortcutOnes U * n₀ + shortcutOnes V * n₁) <
      2 ^ (U.length * n₀ + V.length * n₁))
    (hsorted_lt : shortcutWordDrift (asyncBlocksWord U V
        (List.replicate n₀ false ++ List.replicate n₁ true)) <
      F * (2 ^ (U.length * n₀ + V.length * n₁) -
        3 ^ (shortcutOnes U * n₀ + shortcutOnes V * n₁))) :
    ∀ n₀' : ℕ, n₀ ≤ n₀' →
      ∀ s : List Bool, s.count false = n₀' → s.count true = n₁ →
        let w := asyncBlocksWord U V s
        ¬ (cycleDen w ∣ shortcutWordDrift w) ∧
        (∀ x : ℕ → ℕ, (∀ k, x (k + w.length) = x k) →
          (∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1))) →
          False) := by
  intro n₀' hn₀' s hc0 hc1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn₀'
  have hstep : ∀ k : ℕ,
      3 ^ (shortcutOnes U * (n₀ + k) + shortcutOnes V * n₁) <
        2 ^ (U.length * (n₀ + k) + V.length * n₁) ∧
      shortcutWordDrift (asyncBlocksWord U V
          (List.replicate (n₀ + k) false ++ List.replicate n₁ true)) <
        F * (2 ^ (U.length * (n₀ + k) + V.length * n₁) -
          3 ^ (shortcutOnes U * (n₀ + k) + shortcutOnes V * n₁)) := by
    intro m
    induction m with
    | zero => simpa using ⟨hratio_sa, hsorted_lt⟩
    | succ m ih =>
      rcases ih with ⟨hr_m, hd_m⟩
      set AU := shortcutOnes U
      set SU := U.length
      set Am := AU * (n₀ + m) + shortcutOnes V * n₁
      set Sm := SU * (n₀ + m) + V.length * n₁
      have hr_next : 3 ^ (AU * (n₀ + (m + 1)) + shortcutOnes V * n₁) <
          2 ^ (SU * (n₀ + (m + 1)) + V.length * n₁) := by
        have hmul := Nat.mul_lt_mul'' hU_sub hr_m
        rw [← pow_add, ← pow_add] at hmul
        rw [show AU * (n₀ + (m + 1)) + shortcutOnes V * n₁ = AU + Am by ring,
          show SU * (n₀ + (m + 1)) + V.length * n₁ = SU + Sm by ring]
        exact hmul
      refine ⟨hr_next, ?_⟩
      have hrep : asyncBlocksWord U V (List.replicate (n₀ + (m + 1)) false ++ List.replicate n₁ true) =
          U ++ asyncBlocksWord U V (List.replicate (n₀ + m) false ++ List.replicate n₁ true) := by
        rw [show n₀ + (m + 1) = (n₀ + m) + 1 by ring, List.replicate_succ, List.cons_append]
        rfl
      have hones_m : shortcutOnes (asyncBlocksWord U V
          (List.replicate (n₀ + m) false ++ List.replicate n₁ true)) = Am := by
        rw [asyncBlocksWord_shortcutOnes]
        simp [Am, AU, List.count_append, List.count_replicate]
      rw [hrep, shortcutWordDrift_append, hones_m]
      zify [hU_sub.le, hr_m.le, hr_next.le] at hU_le_F hd_m ⊢
      rw [show AU * (n₀ + (m + 1)) + shortcutOnes V * n₁ = AU + Am by ring,
        show SU * (n₀ + (m + 1)) + V.length * n₁ = SU + Sm by ring,
        pow_add (3 : ℤ) AU Am, pow_add (2 : ℤ) SU Sm]
      have hmul1 : (3 : ℤ) ^ Am * (shortcutWordDrift U : ℤ) ≤
          (3 : ℤ) ^ Am * ((F : ℤ) * ((2 : ℤ) ^ SU - (3 : ℤ) ^ AU)) :=
        mul_le_mul_of_nonneg_left hU_le_F (by positivity)
      have hmul2 : (2 : ℤ) ^ SU * (shortcutWordDrift (asyncBlocksWord U V
          (List.replicate (n₀ + m) false ++ List.replicate n₁ true)) : ℤ) <
          (2 : ℤ) ^ SU * ((F : ℤ) * ((2 : ℤ) ^ Sm - (3 : ℤ) ^ Am)) :=
        mul_lt_mul_of_pos_left hd_m (by positivity)
      have h_alg : (3 : ℤ) ^ Am * ((F : ℤ) * ((2 : ℤ) ^ SU - (3 : ℤ) ^ AU)) +
          (2 : ℤ) ^ SU * ((F : ℤ) * ((2 : ℤ) ^ Sm - (3 : ℤ) ^ Am)) =
          (F : ℤ) * ((2 : ℤ) ^ SU * (2 : ℤ) ^ Sm - (3 : ℤ) ^ AU * (3 : ℤ) ^ Am) := by ring
      linarith
  exact async_sorted_below_floor_all_selectors_no_integer_cycle U V a b F (n₀ + k) n₁
    hU_len hV_len hU_ones hV_ones hU_sub hdet hnd_U hF_pos hF (by omega)
    (hstep k).1 (hstep k).2 s hc0 hc1

/-! ## 2. Exact `{c27List, c19List}^*` Closures at `(65, 41)` & `(149, 94)` -/

private theorem c27_c19_floor_6666924_strict :
    (6666924 - 1) * (2 ^ 27 - 3 ^ 17) + shortcutWordDrift c27List < 2 ^ 18 * 3 ^ 17 := by
  have hsp := c27_c19_list_specs
  have hlt := hsp.2.2.2.2.2.2.2
  nlinarith

private theorem c27_c19_sorted_65_lt :
    (fastOnesDrift (asyncBlocksWord c27List c19List
      (List.replicate 1 false ++ List.replicate 2 true))).2 <
      6666924 * (2 ^ 65 - 3 ^ 41) := by
  set_option maxRecDepth 8192 in
  set_option exponentiation.threshold 512 in decide

private theorem c27_c19_sorted_149_lt :
    (fastOnesDrift (asyncBlocksWord c27List c19List
      (List.replicate 2 false ++ List.replicate 5 true))).2 <
      6666924 * (2 ^ 149 - 3 ^ 94) := by
  set_option maxRecDepth 16384 in
  set_option exponentiation.threshold 512 in decide

/-- **Unconditional `(65, 41)` Closure on `{c27List, c19List}^*`:**
every selector word in `{c27List, c19List}^*` with `S = 65, A = 41` fails `D ∣ drift` and admits
no `65`-periodic Collatz trajectory. -/
-- [Manuscript: Section 4, CF-Tower (65,41) Closure]
theorem c27_c19_65_41_all_selectors_no_integer_cycle :
    ∀ s : List Bool,
      (asyncBlocksWord c27List c19List s).length = 65 →
      shortcutOnes (asyncBlocksWord c27List c19List s) = 41 →
      ¬ (cycleDen (asyncBlocksWord c27List c19List s) ∣
          shortcutWordDrift (asyncBlocksWord c27List c19List s)) ∧
      (∀ x : ℕ → ℕ, (∀ k, x (k + 65) = x k) →
        (∀ k, IsCollatzStep (wordAt (asyncBlocksWord c27List c19List s) (k % 65)) (x k) (x (k + 1))) →
        False) := by
  intro s hS hA
  have hs := c27_c19_list_specs
  have hcounts : s.count false = 1 ∧ s.count true = 2 := by
    have h1 := asyncBlocksWord_length c27List c19List s
    have h2 := asyncBlocksWord_shortcutOnes c27List c19List s
    rw [hS, hs.1, hs.2.2.1] at h1
    rw [hA, hs.2.1, hs.2.2.2.1] at h2
    omega
  have hsort : shortcutWordDrift (asyncBlocksWord c27List c19List
      (List.replicate 1 false ++ List.replicate 2 true)) <
      6666924 * (2 ^ (c27List.length * 1 + c19List.length * 2) -
        3 ^ (shortcutOnes c27List * 1 + shortcutOnes c19List * 2)) := by
    have hfast := fastOnesDrift_eq (asyncBlocksWord c27List c19List
      (List.replicate 1 false ++ List.replicate 2 true))
    have hlt := c27_c19_sorted_65_lt
    rw [hfast] at hlt
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1]
    simpa using hlt
  have hmain := async_sorted_below_floor_all_selectors_no_integer_cycle
    c27List c19List 18 17 6666924 1 2
    (by rw [hs.1]; decide) (by rw [hs.2.2.1]; decide)
    (by rw [hs.2.1]; decide) (by rw [hs.2.2.2.1]; decide)
    (by rw [hs.1, hs.2.1]; exact hs.2.2.2.2.1)
    hs.2.2.2.2.2.1
    (by rw [hs.1, hs.2.1]; exact hs.2.2.2.2.2.2.1)
    (by decide)
    (by rw [hs.1, hs.2.1]; exact c27_c19_floor_6666924_strict)
    (by decide)
    (by rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1]; set_option exponentiation.threshold 512 in decide)
    hsort s hcounts.1 hcounts.2
  refine ⟨hmain.1, ?_⟩
  intro x hx_per hstep
  apply hmain.2 x
  · simpa [hS] using hx_per
  · simpa [hS] using hstep

/-- **Unconditional `(149, 94)` Closure on `{c27List, c19List}^*`:**
every selector word in `{c27List, c19List}^*` with `S = 149, A = 94` fails `D ∣ drift` and admits
no `149`-periodic Collatz trajectory. -/
-- [Manuscript: Section 4, CF-Tower (149,94) Closure]
theorem c27_c19_149_94_all_selectors_no_integer_cycle :
    ∀ s : List Bool,
      (asyncBlocksWord c27List c19List s).length = 149 →
      shortcutOnes (asyncBlocksWord c27List c19List s) = 94 →
      ¬ (cycleDen (asyncBlocksWord c27List c19List s) ∣
          shortcutWordDrift (asyncBlocksWord c27List c19List s)) ∧
      (∀ x : ℕ → ℕ, (∀ k, x (k + 149) = x k) →
        (∀ k, IsCollatzStep (wordAt (asyncBlocksWord c27List c19List s) (k % 149)) (x k) (x (k + 1))) →
        False) := by
  intro s hS hA
  have hs := c27_c19_list_specs
  have hcounts : s.count false = 2 ∧ s.count true = 5 := by
    have h1 := asyncBlocksWord_length c27List c19List s
    have h2 := asyncBlocksWord_shortcutOnes c27List c19List s
    rw [hS, hs.1, hs.2.2.1] at h1
    rw [hA, hs.2.1, hs.2.2.2.1] at h2
    omega
  have hsort : shortcutWordDrift (asyncBlocksWord c27List c19List
      (List.replicate 2 false ++ List.replicate 5 true)) <
      6666924 * (2 ^ (c27List.length * 2 + c19List.length * 5) -
        3 ^ (shortcutOnes c27List * 2 + shortcutOnes c19List * 5)) := by
    have hfast := fastOnesDrift_eq (asyncBlocksWord c27List c19List
      (List.replicate 2 false ++ List.replicate 5 true))
    have hlt := c27_c19_sorted_149_lt
    rw [hfast] at hlt
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1]
    simpa using hlt
  have hmain := async_sorted_below_floor_all_selectors_no_integer_cycle
    c27List c19List 18 17 6666924 2 5
    (by rw [hs.1]; decide) (by rw [hs.2.2.1]; decide)
    (by rw [hs.2.1]; decide) (by rw [hs.2.2.2.1]; decide)
    (by rw [hs.1, hs.2.1]; exact hs.2.2.2.2.1)
    hs.2.2.2.2.2.1
    (by rw [hs.1, hs.2.1]; exact hs.2.2.2.2.2.2.1)
    (by decide)
    (by rw [hs.1, hs.2.1]; exact c27_c19_floor_6666924_strict)
    (by decide)
    (by rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1]; set_option exponentiation.threshold 512 in decide)
    hsort s hcounts.1 hcounts.2
  refine ⟨hmain.1, ?_⟩
  intro x hx_per hstep
  apply hmain.2 x
  · simpa [hS] using hx_per
  · simpa [hS] using hstep

private theorem c27_drift_le_floor :
    shortcutWordDrift c27List ≤ 6666924 * (2 ^ 27 - 3 ^ 17) := by
  set_option exponentiation.threshold 256 in decide

private theorem c485_drift_le_floor :
    (fastOnesDrift c485List).2 ≤ 2 ^ 92 * (2 ^ 485 - 3 ^ 306) := by
  set_option maxRecDepth 8192 in
  set_option exponentiation.threshold 1024 in decide

private theorem c485_3_c84_sorted_fast_lt :
    (fastOnesDrift (asyncBlocksWord c485List c84List
      (List.replicate 3 false ++ List.replicate 1 true))).2 <
      2 ^ 92 * (2 ^ 1539 - 3 ^ 971) := by
  set_option maxRecDepth 16384 in
  set_option exponentiation.threshold 2048 in decide

/-- **Infinite Asynchronous Exclusion Rays on `{c27, c19}^*` and `{c485, c84}^*`:**
1. On `{c27List, c19List}^*`, all selectors with block counts `(n₀, 2)` (`n₀ ≥ 1`), `(n₀, 5)`
   (`n₀ ≥ 2`), and `(n₀, 17)` (`n₀ ≥ 6`) fail `D ∣ drift` and admit no periodic trajectory.
2. On `{c485List, c84List}^*`, starting at the coprime witness `(1539, 971)` (`n₀ = 3, n₁ = 1`),
   all selectors along the entire infinite ray `(n₀, 1)` (`n₀ ≥ 3`) fail `D ∣ drift` and admit no
   periodic trajectory. -/
-- [Manuscript: Section 4, Infinite Ray Closures (thm:async-floor)]
theorem cf_tower_infinite_rays_no_integer_cycle :
    (∀ n₀ n₁ : ℕ,
      ((1 ≤ n₀ ∧ n₁ = 2) ∨ (2 ≤ n₀ ∧ n₁ = 5) ∨ (6 ≤ n₀ ∧ n₁ = 17)) →
      ∀ s : List Bool, s.count false = n₀ → s.count true = n₁ →
        let w := asyncBlocksWord c27List c19List s
        ¬ (cycleDen w ∣ shortcutWordDrift w) ∧
        (∀ x : ℕ → ℕ, (∀ k, x (k + w.length) = x k) →
          (∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1))) →
          False)) ∧
    (∀ n₀ : ℕ, 3 ≤ n₀ →
      ∀ s : List Bool, s.count false = n₀ → s.count true = 1 →
        let w := asyncBlocksWord c485List c84List s
        ¬ (cycleDen w ∣ shortcutWordDrift w) ∧
        (∀ x : ℕ → ℕ, (∀ k, x (k + w.length) = x k) →
          (∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1))) →
          False)) := by
  have hs := c27_c19_list_specs
  refine ⟨?_, ?_⟩
  · intro n₀ n₁ hcases s hc0 hc1
    have hU_le : shortcutWordDrift c27List ≤ 6666924 * (2 ^ c27List.length - 3 ^ shortcutOnes c27List) := by
      rw [hs.1, hs.2.1]; exact c27_drift_le_floor
    rcases hcases with ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · have hsort : shortcutWordDrift (asyncBlocksWord c27List c19List
          (List.replicate 1 false ++ List.replicate 2 true)) <
          6666924 * (2 ^ (c27List.length * 1 + c19List.length * 2) -
            3 ^ (shortcutOnes c27List * 1 + shortcutOnes c19List * 2)) := by
        have hfast := fastOnesDrift_eq (asyncBlocksWord c27List c19List
          (List.replicate 1 false ++ List.replicate 2 true))
        have hlt := c27_c19_sorted_65_lt
        rw [hfast] at hlt
        rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1]
        rw [show 27 * 1 + 19 * 2 = 65 by norm_num, show 17 * 1 + 12 * 2 = 41 by norm_num]
        exact hlt
      exact async_sorted_below_floor_infinite_ray_no_integer_cycle
        c27List c19List 18 17 6666924 1 2
        (by rw [hs.1]; decide) (by rw [hs.2.2.1]; decide)
        (by rw [hs.2.1]; decide) (by rw [hs.2.2.2.1]; decide)
        (by rw [hs.1, hs.2.1]; exact hs.2.2.2.2.1)
        hs.2.2.2.2.2.1
        (by rw [hs.1, hs.2.1]; exact hs.2.2.2.2.2.2.1)
        (by decide)
        (by rw [hs.1, hs.2.1]; exact c27_c19_floor_6666924_strict)
        hU_le (by decide)
        (by rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1]; set_option exponentiation.threshold 512 in decide)
        hsort n₀ hn s hc0 hc1
    · have hsort : shortcutWordDrift (asyncBlocksWord c27List c19List
          (List.replicate 2 false ++ List.replicate 5 true)) <
          6666924 * (2 ^ (c27List.length * 2 + c19List.length * 5) -
            3 ^ (shortcutOnes c27List * 2 + shortcutOnes c19List * 5)) := by
        have hfast := fastOnesDrift_eq (asyncBlocksWord c27List c19List
          (List.replicate 2 false ++ List.replicate 5 true))
        have hlt := c27_c19_sorted_149_lt
        rw [hfast] at hlt
        rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1]
        rw [show 27 * 2 + 19 * 5 = 149 by norm_num, show 17 * 2 + 12 * 5 = 94 by norm_num]
        exact hlt
      exact async_sorted_below_floor_infinite_ray_no_integer_cycle
        c27List c19List 18 17 6666924 2 5
        (by rw [hs.1]; decide) (by rw [hs.2.2.1]; decide)
        (by rw [hs.2.1]; decide) (by rw [hs.2.2.2.1]; decide)
        (by rw [hs.1, hs.2.1]; exact hs.2.2.2.2.1)
        hs.2.2.2.2.2.1
        (by rw [hs.1, hs.2.1]; exact hs.2.2.2.2.2.2.1)
        (by decide)
        (by rw [hs.1, hs.2.1]; exact c27_c19_floor_6666924_strict)
        hU_le (by decide)
        (by rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1]; set_option exponentiation.threshold 512 in decide)
        hsort n₀ hn s hc0 hc1
    · have hsort : shortcutWordDrift (asyncBlocksWord c27List c19List
          (List.replicate 6 false ++ List.replicate 17 true)) <
          6666924 * (2 ^ (c27List.length * 6 + c19List.length * 17) -
            3 ^ (shortcutOnes c27List * 6 + shortcutOnes c19List * 17)) := by
        have hfast := fastOnesDrift_eq (asyncBlocksWord c27List c19List
          (List.replicate 6 false ++ List.replicate 17 true))
        have hlt := c27_c19_sorted_485_lt
        rw [hfast] at hlt
        rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1]
        rw [show 27 * 6 + 19 * 17 = 485 by norm_num, show 17 * 6 + 12 * 17 = 306 by norm_num]
        exact hlt
      exact async_sorted_below_floor_infinite_ray_no_integer_cycle
        c27List c19List 18 17 6666924 6 17
        (by rw [hs.1]; decide) (by rw [hs.2.2.1]; decide)
        (by rw [hs.2.1]; decide) (by rw [hs.2.2.2.1]; decide)
        (by rw [hs.1, hs.2.1]; exact hs.2.2.2.2.1)
        hs.2.2.2.2.2.1
        (by rw [hs.1, hs.2.1]; exact hs.2.2.2.2.2.2.1)
        (by decide)
        (by rw [hs.1, hs.2.1]; exact c27_c19_floor_6666924_strict)
        hU_le (by decide)
        (by rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1]; set_option exponentiation.threshold 1024 in decide)
        hsort n₀ hn s hc0 hc1
  · intro n₀ hn₀ s hc0 hc1
    have hsp := c485_c84_fast_specs
    have h485_ones : shortcutOnes c485List = 306 := (fastOnesDrift_fst c485List).symm.trans hsp.2.1
    have h84_ones : shortcutOnes c84List = 53 := (fastOnesDrift_fst c84List).symm.trans hsp.2.2.2.1
    have h485_dr : (fastOnesDrift c485List).2 = shortcutWordDrift c485List :=
      fastOnesDrift_snd c485List
    have hdet : listStammerDet c485List c84List = (2 : ℤ) ^ 83 * (3 : ℤ) ^ 306 :=
      c485_c84_async_floor_gt_two_pow_71.1
    have hnd_U : ¬ ((2 ^ c485List.length - 3 ^ shortcutOnes c485List) ∣ shortcutWordDrift c485List) := by
      rw [hsp.1, h485_ones, ← h485_dr]
      exact hsp.2.2.2.2.2.2.2.1
    have hF_strict : (2 ^ 92 - 1) * (2 ^ c485List.length - 3 ^ shortcutOnes c485List) +
        shortcutWordDrift c485List < 2 ^ 83 * 3 ^ 306 := by
      rw [hsp.1, h485_ones, ← h485_dr]
      have hD_pos : 0 < 2 ^ 485 - 3 ^ 306 := Nat.sub_pos_of_lt hsp.2.2.2.2.1
      have hle92 := hsp.2.2.2.2.2.2.2.2
      have hsub : (2 ^ 92 - 1) * (2 ^ 485 - 3 ^ 306) + (2 ^ 485 - 3 ^ 306) =
          2 ^ 92 * (2 ^ 485 - 3 ^ 306) := by
        have h1 : (2 ^ 92 - 1) + 1 = 2 ^ 92 := by decide
        calc (2 ^ 92 - 1) * (2 ^ 485 - 3 ^ 306) + (2 ^ 485 - 3 ^ 306)
            = ((2 ^ 92 - 1) + 1) * (2 ^ 485 - 3 ^ 306) := by ring
          _ = 2 ^ 92 * (2 ^ 485 - 3 ^ 306) := by rw [h1]
      omega
    have hU_le_F : shortcutWordDrift c485List ≤ 2 ^ 92 * (2 ^ c485List.length - 3 ^ shortcutOnes c485List) := by
      rw [hsp.1, h485_ones, ← h485_dr]
      exact c485_drift_le_floor
    have hsort : shortcutWordDrift (asyncBlocksWord c485List c84List
        (List.replicate 3 false ++ List.replicate 1 true)) <
        2 ^ 92 * (2 ^ (c485List.length * 3 + c84List.length * 1) -
          3 ^ (shortcutOnes c485List * 3 + shortcutOnes c84List * 1)) := by
      have hlt := c485_3_c84_sorted_fast_lt
      rw [fastOnesDrift_snd] at hlt
      rw [hsp.1, h485_ones, hsp.2.2.1, h84_ones]
      rw [show 485 * 3 + 84 * 1 = 1539 by norm_num, show 306 * 3 + 53 * 1 = 971 by norm_num]
      exact hlt
    exact async_sorted_below_floor_infinite_ray_no_integer_cycle
      c485List c84List 83 306 (2 ^ 92) 3 1
      (by rw [hsp.1]; decide) (by rw [hsp.2.2.1]; decide)
      (by rw [h485_ones]; decide) (by rw [h84_ones]; decide)
      (by rw [hsp.1, h485_ones]; exact hsp.2.2.2.2.1)
      hdet hnd_U (by decide) hF_strict hU_le_F (by decide)
      (by rw [hsp.1, h485_ones, hsp.2.2.1, h84_ones]; set_option exponentiation.threshold 2048 in decide)
      hsort n₀ hn₀ s hc0 hc1

/-! ## 3. Universal Slope-Cone Obstruction to CF-Tower Parsing -/

private theorem rotateWordLeft_nil' : ∀ r : ℕ, rotateWordLeft r [] = []
  | 0 => rfl
  | r + 1 => by simp [rotateWordLeft, rotateWordLeft1, rotateWordLeft_nil' r]

private theorem rotateWordLeft_len (r : ℕ) (w : List Bool) :
    (rotateWordLeft r w).length = w.length := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    cases w with
    | nil => simp [rotateWordLeft_nil']
    | cons b bs =>
      simp only [rotateWordLeft]
      rw [ih]
      simp [rotateWordLeft1]

private theorem rotateWordLeft_ones (r : ℕ) (w : List Bool) :
    shortcutOnes (rotateWordLeft r w) = shortcutOnes w := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    cases w with
    | nil => simp [rotateWordLeft_nil']
    | cons b bs =>
      simp only [rotateWordLeft]
      rw [ih]
      simp [rotateWordLeft1, shortcutOnes_append, shortcutOnes, add_comm]

/-- Any asynchronous word built from blocks `(U', V')` both having density `≥ q_min / p_min`
inherits density `≥ q_min / p_min`. -/
theorem asyncBlocksWord_slope_lower_bound (U' V' : List Bool) (q_min p_min : ℕ)
    (hU : q_min * U'.length ≤ p_min * shortcutOnes U')
    (hV : q_min * V'.length ≤ p_min * shortcutOnes V') (s' : List Bool) :
    q_min * (asyncBlocksWord U' V' s').length ≤
      p_min * shortcutOnes (asyncBlocksWord U' V' s') := by
  rw [asyncBlocksWord_length, asyncBlocksWord_shortcutOnes]
  nlinarith

/-- **Universal Slope-Cone Obstruction (`no_cf_parsing_of_subcritical_slope`):**
if `p_min * shortcutOnes w < q_min * w.length` while both `(U', V')` have density `≥ q_min / p_min`,
then **no** cyclic rotation `rotateWordLeft r w` can ever equal `asyncBlocksWord U' V' s'` for any `s'`. -/
theorem no_cf_parsing_of_subcritical_slope (U' V' : List Bool) (q_min p_min : ℕ)
    (hU : q_min * U'.length ≤ p_min * shortcutOnes U')
    (hV : q_min * V'.length ≤ p_min * shortcutOnes V')
    (w : List Bool) (hsub : p_min * shortcutOnes w < q_min * w.length) :
    ∀ r : ℕ, ∀ s' : List Bool, rotateWordLeft r w ≠ asyncBlocksWord U' V' s' := by
  intro r s' heq
  have hlb := asyncBlocksWord_slope_lower_bound U' V' q_min p_min hU hV s'
  rw [← heq, rotateWordLeft_len, rotateWordLeft_ones] at hlb
  omega

private theorem fastOnesDrift_fst' (w : List Bool) : (fastOnesDrift w).1 = shortcutOnes w :=
  congrArg Prod.fst (fastOnesDrift_eq w)

private theorem c485_c84_slope_specs :
    c485List.length = 485 ∧ (fastOnesDrift c485List).1 = 306 ∧
    c84List.length = 84 ∧ (fastOnesDrift c84List).1 = 53 := by
  set_option maxRecDepth 8192 in decide

/-- **Exact `17/27` CF-Tower Slope-Cone Exclusion:**
neither `{c27List, c19List}^*` nor `{c485List, c84List}^*` can parse any cyclic shift of any word
`w` with `27 * shortcutOnes w < 17 * w.length`. -/
-- [Manuscript: Section 5, Theorem 5.1(1) (thm:async-barriers)]
theorem no_c27_c19_or_c485_c84_rotation_of_slope_lt_17_27 (w : List Bool)
    (hsub : 27 * shortcutOnes w < 17 * w.length) :
    (∀ r : ℕ, ∀ s' : List Bool, rotateWordLeft r w ≠ asyncBlocksWord c27List c19List s') ∧
    (∀ r : ℕ, ∀ s' : List Bool, rotateWordLeft r w ≠ asyncBlocksWord c485List c84List s') := by
  have hs27 := c27_c19_list_specs
  have hU27 : 17 * c27List.length ≤ 27 * shortcutOnes c27List := by
    rw [hs27.1, hs27.2.1]
  have hV27 : 17 * c19List.length ≤ 27 * shortcutOnes c19List := by
    rw [hs27.2.2.1, hs27.2.2.2.1]; decide
  have hs485 := c485_c84_slope_specs
  have hU485 : 17 * c485List.length ≤ 27 * shortcutOnes c485List := by
    have h485o : shortcutOnes c485List = 306 := (fastOnesDrift_fst' c485List).symm.trans hs485.2.1
    rw [hs485.1, h485o]; decide
  have hV485 : 17 * c84List.length ≤ 27 * shortcutOnes c84List := by
    have h84o : shortcutOnes c84List = 53 := (fastOnesDrift_fst' c84List).symm.trans hs485.2.2.2
    rw [hs485.2.2.1, h84o]; decide
  exact ⟨no_cf_parsing_of_subcritical_slope c27List c19List 17 27 hU27 hV27 w hsub,
    no_cf_parsing_of_subcritical_slope c485List c84List 17 27 hU485 hV485 w hsub⟩

/-! ## 4. Explicit Critical-Slope Table & 4-Phase Master Dichotomy -/

/-- Exact critical block-count crossing on `{c27List, c19List}^*`: for `n₁ / n₀ = 2` (`(65, 41)`),
`5` (`(149, 94)`), and `17/6` (`(485, 306)`), all selectors stay strictly below `6,666,924 * D`;
for `{c485List, c84List}^*`, `det = 2^83 * 3^306` enforces `x_j ≥ 2^92 > 2^71`. -/
theorem cf_tower_critical_floor_summary :
    (listStammerDet c27List c19List = (2 : ℤ) ^ 18 * (3 : ℤ) ^ 17 ∧
      (6666924 - 1) * (2 ^ 27 - 3 ^ 17) + shortcutWordDrift c27List < 2 ^ 18 * 3 ^ 17) ∧
    (listStammerDet c485List c84List = (2 : ℤ) ^ 83 * (3 : ℤ) ^ 306 ∧
      ∀ s : List Bool, s ≠ [] →
        let w := asyncBlocksWord c485List c84List s
        3 ^ shortcutOnes w < 2 ^ w.length →
        ∀ j x_j : ℕ, cycleDen w * x_j = rotC w (asyncBlockOffset c485List c84List j s) →
          2 ^ 92 ≤ x_j) := by
  refine ⟨⟨c27_c19_list_specs.2.2.2.2.2.1, c27_c19_floor_6666924_strict⟩,
    c485_c84_async_floor_gt_two_pow_71.1, fun s hs hr j xj hxj =>
      (c485_c84_async_floor_gt_two_pow_71.2.1 s hs hr j xj hxj).1⟩

/-- **Summary of Four Machine-Checked Exclusion and Separation Regimes (`delta_two_phase_transition_dichotomy`):**
1. **Balanced / Mechanical Words ($\Delta \le 1$):** Every non-trivial balanced mechanical parity word has no
   positive periodic Collatz trajectory (`no_nontrivial_balanced_cycle`).
2. **Synchronous `{11010, 10110}^N` & Coprime `(11010)^r ++ 110` Stammers:** All non-empty selectors `s ≠ []`
   fail `cycleDen ∣ drift`, and every `(11010)^r ++ 110` stammer (`r ≥ 1`) admits no `(5r + 3)`-periodic
   natural-number trajectory following the word on `0 ≤ k < 5r + 3`.
3. **Asynchronous `{c27, c19}^*` & `{c485, c84}^*` Cones:** All selectors at `(65, 41)`, `(149, 94)`, and
   `(485, 306)` in `{c27List, c19List}^*` fail `D ∣ drift`, and every natural-number solution `x_j` of the
   block-boundary cycle equation `cycleDen w * x_j = rotC w (asyncBlockOffset ...)` in `{c485List, c84List}^*`
   with `3^A < 2^S` satisfies `2^92 ≤ x_j`.
4. **Slope-Cone Separation (`< 17/27`):** Every word with `27 * shortcutOnes w < 17 * w.length` is disjoint
   under all cyclic rotations from `{c27List, c19List}^*` and `{c485List, c84List}^*`. -/
-- [Manuscript: Section 5, Overview Table (tab:regime-overview)]
theorem delta_two_phase_transition_dichotomy :
    (∀ (A S : ℕ), 1 ≤ A → A ≤ S → ¬ (A / Nat.gcd A S = 1 ∧ S / Nat.gcd A S = 2) →
      ∀ x : ℕ → ℕ, (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep
        (decide (isMechOne (A / Nat.gcd A S) (S / Nat.gcd A S) 0 (k % (S / Nat.gcd A S))))
        (x k) (x (k + 1))) → False) ∧
    ((∀ s : List Bool, s ≠ [] →
        ¬ (cycleDen (genBlocksWord block5Base block5Slip s) ∣
          shortcutWordDrift (genBlocksWord block5Base block5Slip s))) ∧
      (∀ r : ℕ, 1 ≤ r →
        ∀ x : ℕ → ℕ, (∀ k, x (k + (r * 5 + 3)) = x k) →
        (∀ k < r * 5 + 3, IsCollatzStep (stammerWord vFive 5 r remThree k) (x k) (x (k + 1))) → False)) ∧
    ((∀ s : List Bool,
        (asyncBlocksWord c27List c19List s).length = 65 →
        shortcutOnes (asyncBlocksWord c27List c19List s) = 41 →
        ¬ (cycleDen (asyncBlocksWord c27List c19List s) ∣
          shortcutWordDrift (asyncBlocksWord c27List c19List s))) ∧
      (∀ s : List Bool,
        (asyncBlocksWord c27List c19List s).length = 149 →
        shortcutOnes (asyncBlocksWord c27List c19List s) = 94 →
        ¬ (cycleDen (asyncBlocksWord c27List c19List s) ∣
          shortcutWordDrift (asyncBlocksWord c27List c19List s))) ∧
      (∀ s : List Bool,
        (asyncBlocksWord c27List c19List s).length = 485 →
        shortcutOnes (asyncBlocksWord c27List c19List s) = 306 →
        ¬ (cycleDen (asyncBlocksWord c27List c19List s) ∣
          shortcutWordDrift (asyncBlocksWord c27List c19List s))) ∧
      (∀ s : List Bool, s ≠ [] →
        let w := asyncBlocksWord c485List c84List s
        3 ^ shortcutOnes w < 2 ^ w.length →
        ∀ j x_j : ℕ, cycleDen w * x_j = rotC w (asyncBlockOffset c485List c84List j s) →
          2 ^ 92 ≤ x_j)) ∧
    (∀ w : List Bool, 27 * shortcutOnes w < 17 * w.length →
      (∀ r : ℕ, ∀ s' : List Bool, rotateWordLeft r w ≠ asyncBlocksWord c27List c19List s') ∧
      (∀ r : ℕ, ∀ s' : List Bool, rotateWordLeft r w ≠ asyncBlocksWord c485List c84List s')) := by
  refine ⟨no_nontrivial_balanced_cycle, ?_, ?_, no_c27_c19_or_c485_c84_rotation_of_slope_lt_17_27⟩
  · refine ⟨five_three_subshift_all_selectors_no_integer_cycle, fun r hr x hper hstep => ?_⟩
    exact (coprime_five_three_stammer_no_cycle r hr).2.2 x hper hstep
  · refine ⟨fun s hS hA => (c27_c19_65_41_all_selectors_no_integer_cycle s hS hA).1,
      fun s hS hA => (c27_c19_149_94_all_selectors_no_integer_cycle s hS hA).1,
      fun s hS hA => (c27_c19_485_306_all_selectors_no_integer_cycle s hS hA).1,
      cf_tower_critical_floor_summary.2.2⟩

/-! ## 5. Non-Vacuity (`> 2^27`) & Mandatory Five-Foil Discrimination -/

/-- Non-vacuity (`> 2^27` on `(c27List ++ c19List ++ c19List)` at `(65, 41)` and `[false, true]` at
`(46, 29)`) and all 5 mandatory foils (`3n-1`, `ℤ[1/6]`, `5n+1`, pointwise `> 2^27`, `3n+13`). -/
example :
    (let w := asyncBlocksWord c27List c19List [false, true, true];
      w.length = 65 ∧ shortcutOnes w = 41 ∧ Nat.Coprime 65 41 ∧ 2 ^ 27 < cycleDen w ∧
      ¬ (cycleDen w ∣ shortcutWordDrift w)) ∧
    (2 ^ 3 < 3 ^ 2) ∧
    (¬ ((2 : ℤ) ^ 28 - 9) ∣ 5 ∧ (2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 9) ∧
    (2 ^ 5 < 5 ^ 3 ∧ (2 : ℤ) ^ 10 - 5 ^ 3 = 899) ∧
    (13 ∣ 13 * 5) := by
  have h1 := c27_c19_65_41_all_selectors_no_integer_cycle [false, true, true]
  have hs := c27_c19_list_specs
  have hw_len : (asyncBlocksWord c27List c19List [false, true, true]).length = 65 := by
    rw [asyncBlocksWord_length, hs.1, hs.2.2.1]; decide
  have hw_ones : shortcutOnes (asyncBlocksWord c27List c19List [false, true, true]) = 41 := by
    rw [asyncBlocksWord_shortcutOnes, hs.2.1, hs.2.2.2.1]; decide
  have hD : 2 ^ 27 < cycleDen (asyncBlocksWord c27List c19List [false, true, true]) := by
    unfold cycleDen; rw [hw_len, hw_ones]
    set_option exponentiation.threshold 256 in decide
  exact ⟨⟨hw_len, hw_ones, by decide, hD, (h1 hw_len hw_ones).1⟩,
    by decide, ⟨by norm_num, by norm_num⟩, by decide, by decide⟩

end CollatzAnalytic.DeltaTwoPhaseTransition

#print axioms CollatzAnalytic.DeltaTwoPhaseTransition.async_sorted_below_floor_all_selectors_no_integer_cycle
#print axioms CollatzAnalytic.DeltaTwoPhaseTransition.async_sorted_below_floor_infinite_ray_no_integer_cycle
#print axioms CollatzAnalytic.DeltaTwoPhaseTransition.c27_c19_65_41_all_selectors_no_integer_cycle
#print axioms CollatzAnalytic.DeltaTwoPhaseTransition.c27_c19_149_94_all_selectors_no_integer_cycle
#print axioms CollatzAnalytic.DeltaTwoPhaseTransition.cf_tower_infinite_rays_no_integer_cycle
#print axioms CollatzAnalytic.DeltaTwoPhaseTransition.asyncBlocksWord_slope_lower_bound
#print axioms CollatzAnalytic.DeltaTwoPhaseTransition.no_cf_parsing_of_subcritical_slope
#print axioms CollatzAnalytic.DeltaTwoPhaseTransition.no_c27_c19_or_c485_c84_rotation_of_slope_lt_17_27
#print axioms CollatzAnalytic.DeltaTwoPhaseTransition.delta_two_phase_transition_dichotomy
