/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AsyncSmoothDetCore

namespace CollatzAnalytic.AsyncSmoothDetFloor

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.StammeringSubwordCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.CycleWordFoundations

/-! ## 5. Instantiation 1: `(11010, 110)` — Modulo `48` & Block-Boundary Floor `5` -/

theorem five_three_async_det_eq : listStammerDet block5Base tail3 = 48 := by
  decide

/-- On `{block5Base, tail3}^*` (`{11010, 110}^*`), every word obeys `48 ∣ (5 * drift - 23 * D)`,
and every block-boundary integer element `x_j` of any integer cycle satisfies `5 ≤ x_j`. -/
theorem five_three_async_mod_48_and_floor :
    listStammerDet block5Base tail3 = (2 : ℤ) ^ 4 * (3 : ℤ) ^ 1 ∧
    (∀ s : List Bool, (48 : ℤ) ∣
      (5 * (shortcutWordDrift (asyncBlocksWord block5Base tail3 s) : ℤ) -
        23 * ((2 : ℤ) ^ (asyncBlocksWord block5Base tail3 s).length -
          (3 : ℤ) ^ shortcutOnes (asyncBlocksWord block5Base tail3 s)))) ∧
    (∀ s : List Bool, s ≠ [] →
      let w := asyncBlocksWord block5Base tail3 s
      3 ^ shortcutOnes w < 2 ^ w.length →
      ∀ j x_j : ℕ, cycleDen w * x_j = rotC w (asyncBlockOffset block5Base tail3 j s) →
        5 ≤ x_j) := by
  have hspec : block5Base.length = 5 ∧ shortcutOnes block5Base = 3 ∧
      shortcutWordDrift block5Base = 23 ∧ tail3.length = 3 ∧ shortcutOnes tail3 = 2 ∧
      3 ^ 3 < 2 ^ 5 ∧ ¬ ((2 ^ 5 - 3 ^ 3) ∣ 23) := by decide
  refine ⟨by rw [five_three_async_det_eq]; norm_num, ?_, ?_⟩
  · intro s
    have hd := asyncBlocksWord_smooth_det_dvd block5Base tail3 4 1
      (Or.inl (by rw [five_three_async_det_eq]; norm_num)) s
    rw [hspec.1, hspec.2.1, hspec.2.2.1] at hd
    norm_num at hd ⊢
    exact hd
  · intro s hs_ne w hratio j x_j hxj
    have hfl := async_smooth_det_all_block_boundaries_floor block5Base tail3 4 1
      (by omega) (by rw [hspec.2.2.2.1]; decide) (by omega) (by rw [hspec.2.2.2.2.1]; decide)
      (by rw [hspec.1, hspec.2.1]; exact hspec.2.2.2.2.2.1)
      (Or.inl (by rw [five_three_async_det_eq]; norm_num))
      (by rw [hspec.1, hspec.2.1, hspec.2.2.1]; exact hspec.2.2.2.2.2.2)
      s hs_ne hratio j x_j hxj
    rw [hspec.1, hspec.2.1, hspec.2.2.1] at hfl
    omega

/-! ## 6. Instantiation 2: `(c27, c19)` — Floor `6,666,924` & Full `(485, 306)` Exclusion -/

/-- Lower Christoffel `(27, 17)` block as `List Bool`. -/
def c27List : List Bool := (List.range 27).map fun k => decide (((k + 1) * 17) / 27 ≠ (k * 17) / 27)

/-- Consecutive lower Christoffel `(19, 12)` block as `List Bool`. -/
def c19List : List Bool := (List.range 19).map fun k => decide (((k + 1) * 12) / 19 ≠ (k * 12) / 19)

theorem c27_c19_list_specs :
    c27List.length = 27 ∧ shortcutOnes c27List = 17 ∧
    c19List.length = 19 ∧ shortcutOnes c19List = 12 ∧
    3 ^ 17 < 2 ^ 27 ∧
    listStammerDet c27List c19List = (2 : ℤ) ^ 18 * (3 : ℤ) ^ 17 ∧
    ¬ ((2 ^ 27 - 3 ^ 17) ∣ shortcutWordDrift c27List) ∧
    (2 ^ 27 - 3 ^ 17) * 6666923 + shortcutWordDrift c27List < 2 ^ 18 * 3 ^ 17 := by
  set_option exponentiation.threshold 256 in decide

/-- Every block-boundary element `x_j` of any integer cycle in `{c27List, c19List}^*` satisfies `6,666,924 ≤ x_j`. -/
theorem c27_c19_async_floor_6666924 :
    ∀ s : List Bool, s ≠ [] →
      let w := asyncBlocksWord c27List c19List s
      3 ^ shortcutOnes w < 2 ^ w.length →
      ∀ j x_j : ℕ, cycleDen w * x_j = rotC w (asyncBlockOffset c27List c19List j s) →
        6666924 ≤ x_j := by
  intro s hs_ne w hratio j x_j hxj
  have hs := c27_c19_list_specs
  have hfl := async_smooth_det_all_block_boundaries_floor c27List c19List 18 17
    (by rw [hs.1]; decide) (by rw [hs.2.2.1]; decide)
    (by rw [hs.2.1]; decide) (by rw [hs.2.2.2.1]; decide)
    (by rw [hs.1, hs.2.1]; exact hs.2.2.2.2.1)
    (Or.inl hs.2.2.2.2.2.1)
    (by rw [hs.1, hs.2.1]; exact hs.2.2.2.2.2.2.1)
    s hs_ne hratio j x_j hxj
  rw [hs.1, hs.2.1] at hfl
  have hlt := hs.2.2.2.2.2.2.2
  have hD_pos : 0 < 2 ^ 27 - 3 ^ 17 := by decide
  nlinarith

theorem c27_c19_sorted_485_lt :
    (fastOnesDrift (asyncBlocksWord c27List c19List (List.replicate 6 false ++ List.replicate 17 true))).2 <
      6666924 * (2 ^ 485 - 3 ^ 306) := by
  set_option maxRecDepth 8192 in
  set_option exponentiation.threshold 1024 in decide

/-- **Exhaustive Asynchronous `(485, 306)` Closure in `{c27List, c19List}^*`:**
since `c27List^6 ++ c19List^17` already has `drift < 6,666,924 * (2^485 - 3^306)`, **every**
asynchronous selector `s` producing `(S = 485, A = 306)` fails `cycleDen w ∣ shortcutWordDrift w`,
and no `485`-periodic `IsCollatzStep` cycle realizes `wordAt w`. -/
theorem c27_c19_485_306_all_selectors_no_integer_cycle :
    ∀ s : List Bool,
      (asyncBlocksWord c27List c19List s).length = 485 →
      shortcutOnes (asyncBlocksWord c27List c19List s) = 306 →
      ¬ (cycleDen (asyncBlocksWord c27List c19List s) ∣
          shortcutWordDrift (asyncBlocksWord c27List c19List s)) ∧
      (∀ x : ℕ → ℕ, (∀ k, x (k + 485) = x k) →
        (∀ k, IsCollatzStep (wordAt (asyncBlocksWord c27List c19List s) (k % 485)) (x k) (x (k + 1))) →
        False) := by
  intro s hS hA
  set w := asyncBlocksWord c27List c19List s
  have hs := c27_c19_list_specs
  have hcounts : s.count false = 6 ∧ s.count true = 17 := by
    have h1 := asyncBlocksWord_length c27List c19List s
    have h2 := asyncBlocksWord_shortcutOnes c27List c19List s
    rw [hS, hs.1, hs.2.2.1] at h1
    rw [hA, hs.2.1, hs.2.2.2.1] at h2
    omega
  have hs_ne : s ≠ [] := by
    intro hs0
    have hf := hcounts.1
    rw [hs0] at hf
    simp at hf
  have hratio : 3 ^ shortcutOnes w < 2 ^ w.length := by
    change 3 ^ shortcutOnes (asyncBlocksWord c27List c19List s) <
      2 ^ (asyncBlocksWord c27List c19List s).length
    rw [hS, hA]
    set_option exponentiation.threshold 1024 in decide
  have hdet_nn : 0 ≤ listStammerDet c27List c19List := by
    rw [hs.2.2.2.2.2.1]; positivity
  have hsort := asyncBlocksWord_drift_le_sorted c27List c19List hdet_nn s
  rw [hcounts.1, hcounts.2] at hsort
  have hmax : shortcutWordDrift w < 6666924 * cycleDen w := by
    have hfast := fastOnesDrift_eq (asyncBlocksWord c27List c19List
      (List.replicate 6 false ++ List.replicate 17 true))
    have hlt := c27_c19_sorted_485_lt
    rw [hfast] at hlt
    have hden_eq : cycleDen w = 2 ^ 485 - 3 ^ 306 := by
      unfold cycleDen; rw [hS, hA]
    rw [hden_eq]
    exact lt_of_le_of_lt hsort hlt
  have hno_div : ¬ (cycleDen w ∣ shortcutWordDrift w) := by
    rintro ⟨x₀, hx₀⟩
    have hx₀_eq : cycleDen w * x₀ = shortcutWordDrift w := hx₀.symm
    have hfl := c27_c19_async_floor_6666924 s hs_ne hratio 0 x₀ (by
      simpa [asyncBlockOffset, rotC, rotateWordLeft] using hx₀_eq)
    rw [← hx₀_eq] at hmax
    nlinarith
  refine ⟨hno_div, ?_⟩
  intro x hx_per hstep
  have hpos : 0 < w.length := by rw [show w.length = 485 from hS]; decide
  have hpe := periodic_collatz_trajectory_rot_eq w hpos hratio.le x
    (by simpa [hS] using hx_per) (by simpa [hS] using hstep) 0
  have hpe' : cycleDen w * x 0 = shortcutWordDrift w := by
    simpa [rotC, rotateWordLeft] using hpe
  exact hno_div ⟨x 0, hpe'.symm⟩

/-! ## 7. Instantiation 3: `(c485, c84)` — Floor `> 2^92 > 2^71` & Coprime Non-Vacuity -/

/-- Lower Christoffel `(485, 306)` block (`2^485 > 3^306`). -/
def c485List : List Bool := (List.range 485).map fun k => decide (((k + 1) * 306) / 485 ≠ (k * 306) / 485)

/-- Upper Christoffel `(84, 53)` block (`2^84 < 3^53`). -/
def c84List : List Bool := (List.range 84).map fun k => decide (((k + 1) * 53) / 84 ≠ (k * 53) / 84)

theorem c485_c84_fast_specs :
    c485List.length = 485 ∧ (fastOnesDrift c485List).1 = 306 ∧
    c84List.length = 84 ∧ (fastOnesDrift c84List).1 = 53 ∧
    3 ^ 306 < 2 ^ 485 ∧ 2 ^ 84 < 3 ^ 53 ∧
    fastListStammerDet c485List c84List = (2 : ℤ) ^ 83 * (3 : ℤ) ^ 306 ∧
    ¬ ((2 ^ 485 - 3 ^ 306) ∣ (fastOnesDrift c485List).2) ∧
    (2 ^ 92) * (2 ^ 485 - 3 ^ 306) + (fastOnesDrift c485List).2 ≤ 2 ^ 83 * 3 ^ 306 := by
  set_option maxRecDepth 8192 in
  set_option exponentiation.threshold 1024 in decide

private theorem floor_le_of_mul_add {D d P F x : ℕ} (hD : 0 < D)
    (h1 : F * D + d ≤ P) (h2 : P ≤ D * x + d) : F ≤ x := by
  have hmul : D * F ≤ D * x := by nlinarith
  exact Nat.le_of_mul_le_mul_left hmul hD

/-- **Sub-`2^71` (and Sub-`2^92`) Exclusion Floor for `{c485List, c84List}^*`:**
`listStammerDet c485List c84List = 2^83 * 3^306`, forcing `2^92 ≤ x_j` (hence `2^71 < x_j`) at
every block boundary `x_j` of any integer cycle in `{c485List, c84List}^*`, with explicit
coprime non-vacuity witness `s = [false, false, false, true]` (`S = 1539, A = 971`). -/
theorem c485_c84_async_floor_gt_two_pow_71 :
    listStammerDet c485List c84List = (2 : ℤ) ^ 83 * (3 : ℤ) ^ 306 ∧
    (∀ s : List Bool, s ≠ [] →
      let w := asyncBlocksWord c485List c84List s
      3 ^ shortcutOnes w < 2 ^ w.length →
      ∀ j x_j : ℕ, cycleDen w * x_j = rotC w (asyncBlockOffset c485List c84List j s) →
        2 ^ 92 ≤ x_j ∧ 2 ^ 71 < x_j) ∧
    (let w := asyncBlocksWord c485List c84List [false, false, false, true];
      w.length = 1539 ∧ shortcutOnes w = 971 ∧ Nat.Coprime 1539 971 ∧
      3 ^ 971 < 2 ^ 1539 ∧ 2 ^ 27 < cycleDen w) := by
  have hs := c485_c84_fast_specs
  have h485_ones : shortcutOnes c485List = 306 := (fastOnesDrift_fst c485List).symm.trans hs.2.1
  have h84_ones : shortcutOnes c84List = 53 := (fastOnesDrift_fst c84List).symm.trans hs.2.2.2.1
  have hdet_eq : listStammerDet c485List c84List = (2 : ℤ) ^ 83 * (3 : ℤ) ^ 306 := by
    rw [← fastListStammerDet_eq]; exact hs.2.2.2.2.2.2.1
  have h485_dr : (fastOnesDrift c485List).2 = shortcutWordDrift c485List := fastOnesDrift_snd c485List
  have hnd : ¬ ((2 ^ 485 - 3 ^ 306) ∣ shortcutWordDrift c485List) := by
    intro hd
    apply hs.2.2.2.2.2.2.2.1
    rwa [h485_dr]
  have hineq : (2 ^ 92) * (2 ^ 485 - 3 ^ 306) + shortcutWordDrift c485List ≤ 2 ^ 83 * 3 ^ 306 := by
    have hh := hs.2.2.2.2.2.2.2.2
    rwa [h485_dr] at hh
  refine ⟨hdet_eq, ?_, ?_⟩
  · intro s hs_ne w hratio j x_j hxj
    have hfl := async_smooth_det_all_block_boundaries_floor c485List c84List 83 306
      (by rw [hs.1]; decide) (by rw [hs.2.2.1]; decide)
      (by rw [h485_ones]; decide) (by rw [h84_ones]; decide)
      (by rw [hs.1, h485_ones]; exact hs.2.2.2.2.1)
      (Or.inl hdet_eq)
      (by rw [hs.1, h485_ones]; exact hnd)
      s hs_ne hratio j x_j hxj
    rw [hs.1, h485_ones] at hfl
    have hD_pos : 0 < 2 ^ 485 - 3 ^ 306 := Nat.sub_pos_of_lt hs.2.2.2.2.1
    have hx92 : 2 ^ 92 ≤ x_j := floor_le_of_mul_add hD_pos hineq hfl
    have hx71 : 2 ^ 71 < x_j := lt_of_lt_of_le (by decide : 2 ^ 71 < 2 ^ 92) hx92
    exact ⟨hx92, hx71⟩
  · have hw_len : (asyncBlocksWord c485List c84List [false, false, false, true]).length = 1539 := by
      rw [asyncBlocksWord_length, hs.1, hs.2.2.1]; decide
    have hw_ones : shortcutOnes (asyncBlocksWord c485List c84List [false, false, false, true]) = 971 := by
      rw [asyncBlocksWord_shortcutOnes, h485_ones, h84_ones]; decide
    have hpow : 3 ^ 971 < 2 ^ 1539 ∧ 2 ^ 27 < 2 ^ 1539 - 3 ^ 971 := by
      set_option exponentiation.threshold 2048 in decide
    refine ⟨hw_len, hw_ones, by decide, hpow.1, ?_⟩
    unfold cycleDen
    rw [hw_len, hw_ones]
    exact hpow.2

/-! ## 8. Universal Stern–Brocot `{2, 3}`-Smoothness & Closed-Form Determinant -/

/-- Lower Stern–Brocot / Christoffel pairs generated from `([false], [true])` via
`(U, V) ↦ (U ++ V, V)` and `(U, V) ↦ (U, U ++ V)`. -/
inductive IsLowerSternBrocotPair : List Bool → List Bool → Prop
  | base : IsLowerSternBrocotPair [false] [true]
  | left {U V} : IsLowerSternBrocotPair U V → IsLowerSternBrocotPair (U ++ V) V
  | right {U V} : IsLowerSternBrocotPair U V → IsLowerSternBrocotPair U (U ++ V)

/-- Upper Stern–Brocot / Christoffel pairs generated from `([false], [true])` via
`(U, V) ↦ (V ++ U, V)` and `(U, V) ↦ (U, V ++ U)`. -/
inductive IsUpperSternBrocotPair : List Bool → List Bool → Prop
  | base : IsUpperSternBrocotPair [false] [true]
  | left {U V} : IsUpperSternBrocotPair U V → IsUpperSternBrocotPair (V ++ U) V
  | right {U V} : IsUpperSternBrocotPair U V → IsUpperSternBrocotPair U (V ++ U)

theorem listStammerDet_append_right_self (U V : List Bool) :
    listStammerDet U (U ++ V) = (2 : ℤ) ^ U.length * listStammerDet U V := by
  unfold listStammerDet
  rw [List.length_append, shortcutOnes_append, shortcutWordDrift_append]
  push_cast
  rw [pow_add, pow_add]
  ring

theorem listStammerDet_append_left_self (U V : List Bool) :
    listStammerDet (U ++ V) V = (3 : ℤ) ^ shortcutOnes V * listStammerDet U V := by
  unfold listStammerDet
  rw [List.length_append, shortcutOnes_append, shortcutWordDrift_append]
  push_cast
  rw [pow_add, pow_add]
  ring

theorem listStammerDet_append_right_swap (U V : List Bool) :
    listStammerDet U (V ++ U) = (3 : ℤ) ^ shortcutOnes U * listStammerDet U V := by
  unfold listStammerDet
  rw [List.length_append, shortcutOnes_append, shortcutWordDrift_append]
  push_cast
  rw [pow_add, pow_add]
  ring

theorem listStammerDet_append_left_swap (U V : List Bool) :
    listStammerDet (V ++ U) V = (2 : ℤ) ^ V.length * listStammerDet U V := by
  unfold listStammerDet
  rw [List.length_append, shortcutOnes_append, shortcutWordDrift_append]
  push_cast
  rw [pow_add, pow_add]
  ring

/-- **Four Universal Stern–Brocot Concatenation Recurrences:**
for arbitrary blocks `U, V : List Bool`, concatenating `U` and `V` multiplies `listStammerDet U V`
purely by a power of `2` or `3`. -/
theorem listStammerDet_sternBrocot_recurrences (U V : List Bool) :
    listStammerDet U (U ++ V) = (2 : ℤ) ^ U.length * listStammerDet U V ∧
    listStammerDet (U ++ V) V = (3 : ℤ) ^ shortcutOnes V * listStammerDet U V ∧
    listStammerDet U (V ++ U) = (3 : ℤ) ^ shortcutOnes U * listStammerDet U V ∧
    listStammerDet (V ++ U) V = (2 : ℤ) ^ V.length * listStammerDet U V :=
  ⟨listStammerDet_append_right_self U V,
   listStammerDet_append_left_self U V,
   listStammerDet_append_right_swap U V,
   listStammerDet_append_left_swap U V⟩

private theorem lowerSternBrocotPair_len_pos {U V : List Bool} (h : IsLowerSternBrocotPair U V) :
    1 ≤ U.length ∧ 1 ≤ V.length := by
  induction h with
  | base => simp
  | left _ ih =>
    simp only [List.length_append]
    omega
  | right _ ih =>
    simp only [List.length_append]
    omega

private theorem upperSternBrocotPair_pos {U V : List Bool} (h : IsUpperSternBrocotPair U V) :
    1 ≤ U.length ∧ 1 ≤ shortcutOnes V := by
  induction h with
  | base => decide
  | left _ ih =>
    simp only [List.length_append]
    omega
  | right _ ih =>
    simp only [shortcutOnes_append]
    omega

/-- **Universal Lower Stern–Brocot `{2, 3}`-Smoothness:**
every consecutive lower Christoffel / Stern–Brocot pair `(U, V)` satisfies
`listStammerDet U V = 2^(|V| - 1) * 3^ones(U)`. -/
theorem lowerSternBrocotPair_stammerDet {U V : List Bool} (h : IsLowerSternBrocotPair U V) :
    listStammerDet U V = (2 : ℤ) ^ (V.length - 1) * (3 : ℤ) ^ shortcutOnes U := by
  induction h with
  | base => decide
  | @left U V h' ih =>
    rw [listStammerDet_append_left_self, ih, shortcutOnes_append, pow_add]
    ring
  | @right U V h' ih =>
    rw [listStammerDet_append_right_self, ih, List.length_append]
    have hpos := (lowerSternBrocotPair_len_pos h').2
    have hsub : U.length + V.length - 1 = U.length + (V.length - 1) := by omega
    rw [hsub, pow_add]
    ring

/-- **Universal Upper Stern–Brocot `{2, 3}`-Smoothness:**
every consecutive upper Christoffel / Stern–Brocot pair `(U, V)` satisfies
`listStammerDet U V = 2^(|U| - 1) * 3^(ones(V) - 1)`. -/
theorem upperSternBrocotPair_stammerDet {U V : List Bool} (h : IsUpperSternBrocotPair U V) :
    listStammerDet U V = (2 : ℤ) ^ (U.length - 1) * (3 : ℤ) ^ (shortcutOnes V - 1) := by
  induction h with
  | base => decide
  | @left U V h' ih =>
    rw [listStammerDet_append_left_swap, ih, List.length_append]
    have hpos := (upperSternBrocotPair_pos h').1
    have hsub : V.length + U.length - 1 = V.length + (U.length - 1) := by omega
    rw [hsub, pow_add]
    ring
  | @right U V h' ih =>
    rw [listStammerDet_append_right_swap, ih, shortcutOnes_append]
    have hpos := (upperSternBrocotPair_pos h').2
    have hsub : shortcutOnes V + shortcutOnes U - 1 = shortcutOnes U + (shortcutOnes V - 1) := by omega
    rw [hsub, pow_add]
    ring

def sbLowerFold (acc : List Bool × List Bool) : List Bool → List Bool × List Bool
  | [] => acc
  | false :: ds => sbLowerFold (acc.1 ++ acc.2, acc.2) ds
  | true :: ds => sbLowerFold (acc.1, acc.1 ++ acc.2) ds

def sbUpperFold (acc : List Bool × List Bool) : List Bool → List Bool × List Bool
  | [] => acc
  | false :: ds => sbUpperFold (acc.2 ++ acc.1, acc.2) ds
  | true :: ds => sbUpperFold (acc.1, acc.2 ++ acc.1) ds

private theorem sbLowerFold_isLowerSternBrocotPair (ds : List Bool) (U V : List Bool)
    (h : IsLowerSternBrocotPair U V) :
    IsLowerSternBrocotPair (sbLowerFold (U, V) ds).1 (sbLowerFold (U, V) ds).2 := by
  induction ds generalizing U V with
  | nil => exact h
  | cons d ds ih =>
    cases d
    · exact ih (U ++ V) V (.left h)
    · exact ih U (U ++ V) (.right h)

private theorem sbUpperFold_isUpperSternBrocotPair (ds : List Bool) (U V : List Bool)
    (h : IsUpperSternBrocotPair U V) :
    IsUpperSternBrocotPair (sbUpperFold (U, V) ds).1 (sbUpperFold (U, V) ds).2 := by
  induction ds generalizing U V with
  | nil => exact h
  | cons d ds ih =>
    cases d
    · exact ih (V ++ U) V (.left h)
    · exact ih U (V ++ U) (.right h)

/-- Explicit Stern–Brocot tree membership witnesses for Levels 1–3 of Table 1:
`(11010, 110)` in the upper tree (`LRL`), and `(c27List, c19List)` (`LRLLRRL`) and
`(c485List, c84List)` (`LRLLRRLLLRLLLLL`) in the lower tree. -/
theorem cf_tower_levels_sternBrocot_witnesses :
    IsUpperSternBrocotPair block5Base tail3 ∧
    IsLowerSternBrocotPair c27List c19List ∧
    IsLowerSternBrocotPair c485List c84List := by
  have h1 : sbUpperFold ([false], [true]) [false, true, false] = (block5Base, tail3) := by
    decide
  have h2 : sbLowerFold ([false], [true])
      [false, true, false, false, true, true, false] = (c27List, c19List) := by
    decide
  have h3 : sbLowerFold ([false], [true])
      [false, true, false, false, true, true, false, false, false, true, false, false, false, false, false] =
      (c485List, c84List) := by
    set_option maxRecDepth 8192 in decide
  refine ⟨?_, ?_, ?_⟩
  · have hw := sbUpperFold_isUpperSternBrocotPair [false, true, false] [false] [true] .base
    rwa [h1] at hw
  · have hw := sbLowerFold_isLowerSternBrocotPair
      [false, true, false, false, true, true, false] [false] [true] .base
    rwa [h2] at hw
  · have hw := sbLowerFold_isLowerSternBrocotPair
      [false, true, false, false, true, true, false, false, false, true, false, false, false, false, false]
      [false] [true] .base
    rwa [h3] at hw

end CollatzAnalytic.AsyncSmoothDetFloor
