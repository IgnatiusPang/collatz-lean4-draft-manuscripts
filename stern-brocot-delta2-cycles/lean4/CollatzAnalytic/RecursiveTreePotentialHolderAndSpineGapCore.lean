/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TreePotentialQuadraticLeakageAndGoursatSpineGapCore

/-!
# Recursive Tree-Potential Hölder Gaps & Multi-Depth Goursat Spine Inversion (`#475`)

Resolves Track 68A (`OAI/Analysis/RecursivePotentials/TreeGeometry` clean-room mixed
`L^{3/2}/L^3` Hölder potential sub-additivity, multi-depth recursive tree induction, and exact
Goursat-triangle positive spine forcing coupled to `#463` and `#469`):
1. **Clean-Room `OAI/Analysis/RecursivePotentials/TreeGeometry` Primitives (`0` Premises):**
   Defines `rphEnergy p q d := (d * (2 * p + d) * (2 * q + d)) ^ (2 / 3 : ℝ)`, proving
   non-negativity, symmetry, the mixed `(3/2, 3)` Hölder inequality `rph_holder_two_thirds`,
   the finite-sum `L²` Minkowski triangle bound `rph_sum_add_sq_le`, and single-step tree
   energy sub-additivity `rph_energy_step`.
2. **Arbitrary-Depth Recursive Tree Potential Induction (`0` Premises):**
   Iterates `rph_energy_step` across arbitrary depth `K : ℕ` (`rph_multi_depth_energy_bound`) for
   any hierarchy of sub-additive `L²` budgets without capping `K`.
3. **Exact Goursat Spine Positivity Dichotomy (`#463`, `#469`, `DE-0154`):**
   For `dK = a + e` (`a, e, q ≥ 0`, `dK > 0`), proves `0 < a ↔ rphEnergy a q e < (dK ^ 2) ^ (2 / 3 : ℝ) * ((2 * q + dK) ^ 2) ^ (1 / 3 : ℝ)`,
   and combines this strict energy-gap trigger with `#469`'s quadratic leakage floor.
-/

namespace CollatzAnalytic.RecursiveTreePotentialHolderAndSpineGapCore

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.SupercriticalConeExitTelescopingAndWuPeriodHorizonCore
open CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore
open CollatzAnalytic.ForwardSpineTowerAmplificationAndDiagonalFloorCore
open CollatzAnalytic.BackwardIntertwinerGoursatTriangleAndDE0154Core
open CollatzAnalytic.TreePotentialQuadraticLeakageAndGoursatSpineGapCore

/-! ## 1. Clean-Room `OAI/Analysis/RecursivePotentials/TreeGeometry` Primitives -/

/-- Recursive tree-potential energy functional `(d * (2 * p + d) * (2 * q + d)) ^ (2 / 3)`. -/
noncomputable def rphEnergy (p q d : ℝ) : ℝ :=
  (d * (2 * p + d) * (2 * q + d)) ^ (2 / 3 : ℝ)

lemma rph_energy_nonneg {p q d : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 ≤ d) :
    0 ≤ rphEnergy p q d := by
  unfold rphEnergy
  exact Real.rpow_nonneg (by positivity) _

lemma rph_energy_symm (p q d : ℝ) : rphEnergy p q d = rphEnergy q p d := by
  unfold rphEnergy
  congr 1
  ring

lemma rph_energy_factor {p q d : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 ≤ d) :
    rphEnergy p q d = (d * (2 * p + d)) ^ (2 / 3 : ℝ) * ((2 * q + d) ^ 2) ^ (1 / 3 : ℝ) := by
  have h1 : 0 ≤ d * (2 * p + d) := by positivity
  have h2 : 0 ≤ 2 * q + d := by positivity
  unfold rphEnergy
  rw [Real.mul_rpow h1 h2, ← Real.rpow_natCast (2 * q + d) 2, ← Real.rpow_mul h2]
  norm_num

/-- **Mixed `(3/2, 3)` Hölder Inequality on `Finset` (`0` Premises):**
`∑ i ∈ s, u i ^ (2/3) * v i ^ (1/3) ≤ (∑ i ∈ s, u i) ^ (2/3) * (∑ i ∈ s, v i) ^ (1/3)`. -/
theorem rph_holder_two_thirds {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    ∑ i ∈ s, (u i) ^ (2 / 3 : ℝ) * (v i) ^ (1 / 3 : ℝ) ≤
      (∑ i ∈ s, u i) ^ (2 / 3 : ℝ) * (∑ i ∈ s, v i) ^ (1 / 3 : ℝ) := by
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq
    (fun i hi => Real.rpow_nonneg (hu i hi) (2 / 3))
    (fun i hi => Real.rpow_nonneg (hv i hi) (1 / 3))
  have hleft : (∑ i ∈ s, (u i ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) = ∑ i ∈ s, u i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Real.rpow_mul (hu i hi)]
    norm_num
  have hright : (∑ i ∈ s, (v i ^ (1 / 3 : ℝ)) ^ (3 : ℝ)) = ∑ i ∈ s, v i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Real.rpow_mul (hv i hi)]
    norm_num
  rw [hleft, hright] at h
  norm_num at h ⊢
  exact h

/-- Finite-sum `L²` Minkowski triangle bound via Cauchy-Schwarz (`0` Premises). -/
theorem rph_sum_add_sq_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i ∈ s, f i ^ 2 ≤ a ^ 2) (hg : ∑ i ∈ s, g i ^ 2 ≤ b ^ 2) :
    ∑ i ∈ s, (f i + g i) ^ 2 ≤ (a + b) ^ 2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hprod : (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) ≤ a ^ 2 * b ^ 2 :=
    mul_le_mul hf hg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hcross : ∑ i ∈ s, f i * g i ≤ a * b := by nlinarith [hc.trans hprod]
  calc ∑ i ∈ s, (f i + g i) ^ 2
      = (∑ i ∈ s, f i ^ 2) + 2 * (∑ i ∈ s, f i * g i) + ∑ i ∈ s, g i ^ 2 := by
          simp only [add_sq, Finset.sum_add_distrib]
          congr 1; congr 1
          simp_rw [mul_assoc, Finset.mul_sum]
    _ ≤ (a + b) ^ 2 := by nlinarith

lemma rph_energy_step_first {ι : Type*} (s : Finset ι) (p q d : ι → ℝ)
    {P Q D : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hD : 0 ≤ D)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hPtight : ∑ i ∈ s, p i ^ 2 = P ^ 2)
    (hQupper : ∑ i ∈ s, q i ^ 2 ≤ Q ^ 2)
    (hPupper' : ∑ i ∈ s, (p i + d i) ^ 2 ≤ (P + D) ^ 2)
    (hQupper' : ∑ i ∈ s, (q i + d i) ^ 2 ≤ (Q + D) ^ 2) :
    ∑ i ∈ s, rphEnergy (p i) (q i) (d i) ≤ rphEnergy P Q D := by
  have hu : ∀ i ∈ s, 0 ≤ d i * (2 * p i + d i) := fun i hi =>
    mul_nonneg (hd i hi) (by linarith [hp i hi, hd i hi])
  have hU : ∑ i ∈ s, d i * (2 * p i + d i) ≤ D * (2 * P + D) := by
    have heq : ∑ i ∈ s, (p i + d i) ^ 2 =
        (∑ i ∈ s, p i ^ 2) + ∑ i ∈ s, d i * (2 * p i + d i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq, hPtight] at hPupper'
    nlinarith
  have hV : ∑ i ∈ s, (2 * q i + d i) ^ 2 ≤ (2 * Q + D) ^ 2 := by
    convert rph_sum_add_sq_le s q (fun i => q i + d i) hQ (add_nonneg hQ hD) hQupper hQupper'
      using 1 <;> congr 1
    · ext i; ring
    · ring
  calc ∑ i ∈ s, rphEnergy (p i) (q i) (d i)
      = ∑ i ∈ s, (d i * (2 * p i + d i)) ^ (2 / 3 : ℝ) * ((2 * q i + d i) ^ 2) ^ (1 / 3 : ℝ) :=
          Finset.sum_congr rfl fun i hi => rph_energy_factor (hp i hi) (hq i hi) (hd i hi)
    _ ≤ (∑ i ∈ s, d i * (2 * p i + d i)) ^ (2 / 3 : ℝ) *
          (∑ i ∈ s, (2 * q i + d i) ^ 2) ^ (1 / 3 : ℝ) :=
          rph_holder_two_thirds s _ _ hu (fun _ _ => sq_nonneg _)
    _ ≤ (D * (2 * P + D)) ^ (2 / 3 : ℝ) * ((2 * Q + D) ^ 2) ^ (1 / 3 : ℝ) := by
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · exact Real.rpow_le_rpow (Finset.sum_nonneg hu) hU (by norm_num)
          · exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) hV (by norm_num)
    _ = rphEnergy P Q D := (rph_energy_factor hP hQ hD).symm

/-- **Single-Step Recursive Tree Potential Sub-Additivity (`0` Premises):**
Matches `OAI/Analysis/RecursivePotentials/TreeGeometry.energy_step`. -/
theorem rph_energy_step {ι : Type*} (s : Finset ι) (p q d : ι → ℝ)
    {P Q D : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hD : 0 ≤ D)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hPupper : ∑ i ∈ s, p i ^ 2 ≤ P ^ 2)
    (hQupper : ∑ i ∈ s, q i ^ 2 ≤ Q ^ 2)
    (hPupper' : ∑ i ∈ s, (p i + d i) ^ 2 ≤ (P + D) ^ 2)
    (hQupper' : ∑ i ∈ s, (q i + d i) ^ 2 ≤ (Q + D) ^ 2)
    (htight : (∑ i ∈ s, p i ^ 2 = P ^ 2) ∨ (∑ i ∈ s, q i ^ 2 = Q ^ 2)) :
    ∑ i ∈ s, rphEnergy (p i) (q i) (d i) ≤ rphEnergy P Q D := by
  rcases htight with h | h
  · exact rph_energy_step_first s p q d hP hQ hD hp hq hd h hQupper hPupper' hQupper'
  · simpa only [rph_energy_symm P Q D, rph_energy_symm (p _) (q _)] using
      rph_energy_step_first s q p d hQ hP hD hq hp hd h hPupper hQupper' hPupper'

/-! ## 2. Arbitrary-Depth Recursive Tree Potential Induction (`∀ K : ℕ`) -/

/-- **Multi-Depth Tree Potential Energy Inheritance (`0` Premises):**
For any hierarchy of level sets `lvl : ℕ → Finset ι` branching cleanly (`lvl (k + 1) = lvl k`
disjoint union along `ch k`), if every internal node obeys `rph_energy_step` budgets, then the
total potential energy at arbitrary depth `K : ℕ` is bounded by the root energy `rphEnergy P0 Q0 D0`. -/
theorem rph_multi_depth_energy_bound {ι : Type*} [DecidableEq ι]
    (lvl : ℕ → Finset ι) (ch : ℕ → ι → Finset ι) (p q d : ℕ → ι → ℝ)
    (root : ι) (hlvl0 : lvl 0 = {root})
    (hpart : ∀ k : ℕ, ∀ x ∈ lvl k, ∀ y ∈ lvl k, x ≠ y → Disjoint (ch k x) (ch k y))
    (hlvl_step : ∀ k : ℕ, lvl (k + 1) = (lvl k).biUnion (ch k))
    (hp : ∀ k i, i ∈ lvl k → 0 ≤ p k i) (hq : ∀ k i, i ∈ lvl k → 0 ≤ q k i)
    (hd : ∀ k i, i ∈ lvl k → 0 ≤ d k i)
    (hstepP : ∀ k, ∀ i ∈ lvl k, ∑ j ∈ ch k i, p (k + 1) j ^ 2 ≤ p k i ^ 2)
    (hstepQ : ∀ k, ∀ i ∈ lvl k, ∑ j ∈ ch k i, q (k + 1) j ^ 2 ≤ q k i ^ 2)
    (hstepP' : ∀ k, ∀ i ∈ lvl k, ∑ j ∈ ch k i, (p (k + 1) j + d (k + 1) j) ^ 2 ≤ (p k i + d k i) ^ 2)
    (hstepQ' : ∀ k, ∀ i ∈ lvl k, ∑ j ∈ ch k i, (q (k + 1) j + d (k + 1) j) ^ 2 ≤ (q k i + d k i) ^ 2)
    (htight : ∀ k, ∀ i ∈ lvl k,
      (∑ j ∈ ch k i, p (k + 1) j ^ 2 = p k i ^ 2) ∨ (∑ j ∈ ch k i, q (k + 1) j ^ 2 = q k i ^ 2)) :
    ∀ K : ℕ,
      ∑ x ∈ lvl K, rphEnergy (p K x) (q K x) (d K x) ≤ rphEnergy (p 0 root) (q 0 root) (d 0 root) := by
  intro K
  induction K with
  | zero =>
      rw [hlvl0, Finset.sum_singleton]
  | succ k ih =>
      have hsub : ∀ i ∈ lvl k, ∀ j ∈ ch k i, j ∈ lvl (k + 1) := fun i hi j hj => by
        rw [hlvl_step k]
        exact Finset.mem_biUnion.mpr ⟨i, hi, hj⟩
      have hbi :
          ∑ x ∈ lvl (k + 1), rphEnergy (p (k + 1) x) (q (k + 1) x) (d (k + 1) x) =
            ∑ i ∈ lvl k, ∑ j ∈ ch k i, rphEnergy (p (k + 1) j) (q (k + 1) j) (d (k + 1) j) := by
        rw [hlvl_step k]
        exact Finset.sum_biUnion (fun x hx y hy hxy => hpart k x hx y hy hxy)
      have hdec :
          ∑ i ∈ lvl k, ∑ j ∈ ch k i, rphEnergy (p (k + 1) j) (q (k + 1) j) (d (k + 1) j) ≤
            ∑ i ∈ lvl k, rphEnergy (p k i) (q k i) (d k i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact rph_energy_step (ch k i) (p (k + 1)) (q (k + 1)) (d (k + 1))
          (hp k i hi) (hq k i hi) (hd k i hi)
          (fun j hj => hp (k + 1) j (hsub i hi j hj))
          (fun j hj => hq (k + 1) j (hsub i hi j hj))
          (fun j hj => hd (k + 1) j (hsub i hi j hj))
          (hstepP k i hi) (hstepQ k i hi) (hstepP' k i hi) (hstepQ' k i hi) (htight k i hi)
      exact (hbi.symm ▸ hdec).trans ih

/-! ## 3. Exact Goursat Spine Positivity Dichotomy & `#463`/`#469` Coupling -/

/-- **Exact Goursat Spine Energy-Deficit Equivalence (`0` Premises):**
For `dK = a + e` (`a, e, q ≥ 0`, `0 < dK`), strict fixed-node positivity `0 < a` holds if and
only if the off-spine energy `rphEnergy a q e` drops strictly below the pure off-spine benchmark
`(dK ^ 2) ^ (2 / 3 : ℝ) * ((2 * q + dK) ^ 2) ^ (1 / 3 : ℝ)`. -/
theorem rph_goursat_spine_pos_iff {a e dK q : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hq : 0 ≤ q)
    (hdK : 0 < dK) (hsum : dK = a + e) :
    0 < a ↔
      rphEnergy a q e < (dK ^ 2) ^ (2 / 3 : ℝ) * ((2 * q + dK) ^ 2) ^ (1 / 3 : ℝ) := by
  have hfac0 : (dK ^ 2) ^ (2 / 3 : ℝ) * ((2 * q + dK) ^ 2) ^ (1 / 3 : ℝ) = rphEnergy 0 q dK := by
    have h := rph_energy_factor (le_refl 0) hq hdK.le
    rw [show dK * (2 * 0 + dK) = dK ^ 2 by ring] at h
    exact h.symm
  rw [hfac0]
  constructor
  · intro ha_pos
    have hq_d : 0 < 2 * q + dK := by linarith
    have he_lt_d : e < dK := by linarith
    have h1 : e * (2 * a + e) < dK * (2 * 0 + dK) := by
      have hid : e * (2 * a + e) = dK ^ 2 - a ^ 2 := by rw [hsum]; ring
      nlinarith [sq_pos_of_pos ha_pos]
    have h2 : 2 * q + e < 2 * q + dK := by linarith
    have hprod_lt : e * (2 * a + e) * (2 * q + e) < dK * (2 * 0 + dK) * (2 * q + dK) := by
      have h2e_nn : 0 ≤ 2 * q + e := by linarith
      have hd1_pos : 0 < dK * (2 * 0 + dK) := by positivity
      calc e * (2 * a + e) * (2 * q + e)
          ≤ dK * (2 * 0 + dK) * (2 * q + e) := mul_le_mul_of_nonneg_right h1.le h2e_nn
        _ < dK * (2 * 0 + dK) * (2 * q + dK) := mul_lt_mul_of_pos_left h2 hd1_pos
    unfold rphEnergy
    exact Real.rpow_lt_rpow (by positivity) hprod_lt (by norm_num)
  · intro hlt
    by_contra hnot
    have ha0 : a = 0 := le_antisymm (not_lt.mp hnot) ha
    have he_eq : e = dK := by linarith
    rw [ha0, he_eq] at hlt
    exact (lt_irrefl _) hlt

/-- **Unified Track 68A Principal Theorem (`#475`):**
Combines (1) clean-room `OAI/Analysis/RecursivePotentials/TreeGeometry` mixed `(3/2, 3)` Hölder
bound & single-step `rph_energy_step`, (2) arbitrary-depth recursive induction across `∀ K : ℕ`,
(3) exact Goursat spine positivity equivalence `0 < a ↔ rphEnergy a q e < rphEnergy 0 q dK`, and
(4) `#469` supercritical quadratic leakage-energy floor transfer. -/
theorem recursive_tree_potential_holder_and_spine_gap :
    (∀ {ι : Type*} (s : Finset ι) (u v : ι → ℝ),
      (∀ i ∈ s, 0 ≤ u i) → (∀ i ∈ s, 0 ≤ v i) →
      ∑ i ∈ s, (u i) ^ (2 / 3 : ℝ) * (v i) ^ (1 / 3 : ℝ) ≤
        (∑ i ∈ s, u i) ^ (2 / 3 : ℝ) * (∑ i ∈ s, v i) ^ (1 / 3 : ℝ)) ∧
    (∀ {ι : Type*} (s : Finset ι) (p q d : ι → ℝ) {P Q D : ℝ},
      0 ≤ P → 0 ≤ Q → 0 ≤ D →
      (∀ i ∈ s, 0 ≤ p i) → (∀ i ∈ s, 0 ≤ q i) → (∀ i ∈ s, 0 ≤ d i) →
      ∑ i ∈ s, p i ^ 2 ≤ P ^ 2 → ∑ i ∈ s, q i ^ 2 ≤ Q ^ 2 →
      ∑ i ∈ s, (p i + d i) ^ 2 ≤ (P + D) ^ 2 → ∑ i ∈ s, (q i + d i) ^ 2 ≤ (Q + D) ^ 2 →
      ((∑ i ∈ s, p i ^ 2 = P ^ 2) ∨ (∑ i ∈ s, q i ^ 2 = Q ^ 2)) →
      ∑ i ∈ s, rphEnergy (p i) (q i) (d i) ≤ rphEnergy P Q D) ∧
    (∀ {a e dK q : ℝ}, 0 ≤ a → 0 ≤ e → 0 ≤ q → 0 < dK → dK = a + e →
      (0 < a ↔ rphEnergy a q e < (dK ^ 2) ^ (2 / 3 : ℝ) * ((2 * q + dK) ^ 2) ^ (1 / 3 : ℝ))) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ∀ {N K : ℕ}, 1 ≤ N → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (syrCumOffSpineFlux u hu N 1 K / (u (N + K) : ℝ)) ^ 2 ≤
        ((1 - δ) * (towerEigVec (1 + K) (u (N + K)) / (u (N + K) : ℝ))) ^ 2 →
      δ * (7 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N))) ≤
        (((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K) * towerEigVec 1 (u N)) / (u (N + K) : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι s u v hu hv
    exact rph_holder_two_thirds s u v hu hv
  · intro ι s p q d P Q D hP hQ hD hp hq hd h1 h2 h3 h4 ht
    exact rph_energy_step s p q d hP hQ hD hp hq hd h1 h2 h3 h4 ht
  · intro a e dK q ha he hq hdK hsum
    exact rph_goursat_spine_pos_iff ha he hq hdK hsum
  · exact tree_potential_quadratic_leakage_and_goursat_spine_gap.2.2.2

end CollatzAnalytic.RecursiveTreePotentialHolderAndSpineGapCore
