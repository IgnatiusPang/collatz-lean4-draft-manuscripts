/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.RecursiveTreePotentialHolderAndSpineGapCore

/-!
# `p`-Adic Hodge Weak Admissibility, Projector Splitting, & Kirchhoff Spine Rigidity (`Track 69C`, `#483`)

Clean-room adaptation of `OAI/NumberTheory/PadicHodge/ExtremeSlopes` (`WeaklyAdmissible01`,
`filtered_projector_finrank`) coupled to `#475` / `#469`'s recursive tree-potential spine gap:

1. **`WeaklyAdmissible01` & `ph_filtered_projector_finrank` (`0` Premises):**
   Defines weight-one filtered-Frobenius numerical weak admissibility `t_H(S) ≤ t_N(S)` on
   every `φ`-stable subspace with global equality `t_H(⊤) = t_N(⊤)`, and proves exact projector
   dimension additivity `finrank(range P ⊓ F) + finrank(ker P ⊓ F) = finrank F`.
2. **Weak-Admissibility Rigidity Dichotomy (`0` Premises):**
   Proves that under global equality `t_H(⊤) = t_N(⊤)` and additive Newton weights
   `N(range P) + N(ker P) = N(⊤)`, both `range P` and `ker P` are forced onto exact
   Hodge-Newton equality; conversely, any strict sub-admissible defect forces global surplus
   `t_H(⊤) < t_N(⊤)`.
3. **Kirchhoff Spine-Gap Coupling (`#475`, `#469`, `DE-0154`):**
   Characterises exact Goursat triangle spine conservation (`a = 0`) as the weak-admissibility
   equality locus `rphEnergy a q e = rphEnergy 0 q dK`, separated strictly from positive spine
   positivity `0 < a ↔ rphEnergy a q e < rphEnergy 0 q dK`, and packages `#469`'s supercritical
   quadratic leakage floor.
-/

namespace CollatzAnalytic.PadicHodgeWeakAdmissibilityAndKirchhoffSpineRigidityCore

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.BackwardIntertwinerGoursatTriangleAndDE0154Core
open CollatzAnalytic.AdaptiveModThreePowKirchhoffTaoCascadeCore
open CollatzAnalytic.TreePotentialQuadraticLeakageAndGoursatSpineGapCore
open CollatzAnalytic.RecursiveTreePotentialHolderAndSpineGapCore

/-! ## 1. Clean-Room `OAI/NumberTheory/PadicHodge/ExtremeSlopes` Definitions & Projector Split -/

/-- Numerical weak admissibility for a weight-one filtration `Fil⁰ = D, Fil¹ = F1, Fil² = 0`
with Newton-number functional `N` and endomorphism `φ`. -/
def WeaklyAdmissible01
    {K D : Type} [Field K] [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (F1 : Submodule K D) (φ : Module.End K D) (N : Submodule K D → ℚ) : Prop :=
  (Module.finrank K F1 : ℚ) = N ⊤ ∧
  ∀ S : Submodule K D,
    (∀ x ∈ S, φ x ∈ S) →
      (Module.finrank K ↥(S ⊓ F1) : ℚ) ≤ N S

/-- A filtration-preserving idempotent projector splits `Module.finrank K F` across
`LinearMap.range P ⊓ F` and `LinearMap.ker P ⊓ F`. -/
theorem ph_filtered_projector_finrank
    {K D : Type} [Field K] [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (F : Submodule K D) (P : Module.End K D)
    (hP : P.comp P = P) (hF : ∀ x ∈ F, P x ∈ F) :
    Module.finrank K ↥(LinearMap.range P ⊓ F) +
      Module.finrank K ↥(LinearMap.ker P ⊓ F) = Module.finrank K F := by
  have hc : IsCompl (LinearMap.range P) (LinearMap.ker P) :=
    LinearMap.IsIdempotentElem.isCompl (show IsIdempotentElem P from hP)
  have hs : (LinearMap.range P ⊓ F) ⊔ (LinearMap.ker P ⊓ F) = F := by
    apply le_antisymm (sup_le inf_le_right inf_le_right)
    intro x hx
    apply Submodule.mem_sup.mpr
    refine ⟨P x, ⟨⟨x, rfl⟩, hF x hx⟩, x - P x, ⟨?_, F.sub_mem hx (hF x hx)⟩, ?_⟩
    · change P (x - P x) = 0
      have hid : P (P x) = P x := LinearMap.congr_fun hP x
      rw [map_sub, hid, sub_self]
    · simp
  have hi : (LinearMap.range P ⊓ F) ⊓ (LinearMap.ker P ⊓ F) = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_inf, Submodule.mem_inf, Submodule.mem_inf] at hx
    have hdisj : LinearMap.range P ⊓ LinearMap.ker P = ⊥ := hc.inf_eq_bot
    have hmem : x ∈ (LinearMap.range P ⊓ LinearMap.ker P) :=
      Submodule.mem_inf.mpr ⟨hx.1.1, hx.2.1⟩
    rw [hdisj] at hmem
    exact hmem
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range P ⊓ F) (LinearMap.ker P ⊓ F)
  rw [hs, hi, finrank_bot, add_zero] at hmod
  exact hmod.symm

/-! ## 2. Weak-Admissibility Rigidity & Strict Surplus Dichotomy -/

/-- **Weak-Admissibility Rigidity (`0` Premises):**
If `(F1, φ, N)` is weakly admissible, projector `P` stabilizes both `F1` and `range P`/`ker P`
under `φ`, and `N(range P) + N(ker P) = N(⊤)`, then exact Hodge-Newton equality holds on both
`range P` and `ker P`. -/
theorem ph_weaklyAdmissible_projector_equality
    {K D : Type} [Field K] [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    {F1 : Submodule K D} {φ : Module.End K D} {N : Submodule K D → ℚ}
    (hwa : WeaklyAdmissible01 F1 φ N) (P : Module.End K D)
    (hP : P.comp P = P) (hF : ∀ x ∈ F1, P x ∈ F1)
    (hstabR : ∀ x ∈ LinearMap.range P, φ x ∈ LinearMap.range P)
    (hstabK : ∀ x ∈ LinearMap.ker P, φ x ∈ LinearMap.ker P)
    (hNadd : N (LinearMap.range P) + N (LinearMap.ker P) = N ⊤) :
    (Module.finrank K ↥(LinearMap.range P ⊓ F1) : ℚ) = N (LinearMap.range P) ∧
    (Module.finrank K ↥(LinearMap.ker P ⊓ F1) : ℚ) = N (LinearMap.ker P) := by
  have hsplit := ph_filtered_projector_finrank F1 P hP hF
  have hsplitQ : (Module.finrank K ↥(LinearMap.range P ⊓ F1) : ℚ) +
      (Module.finrank K ↥(LinearMap.ker P ⊓ F1) : ℚ) = (Module.finrank K F1 : ℚ) := by
    exact_mod_cast hsplit
  have hR_le : (Module.finrank K ↥(LinearMap.range P ⊓ F1) : ℚ) ≤ N (LinearMap.range P) :=
    hwa.2 (LinearMap.range P) hstabR
  have hK_le : (Module.finrank K ↥(LinearMap.ker P ⊓ F1) : ℚ) ≤ N (LinearMap.ker P) :=
    hwa.2 (LinearMap.ker P) hstabK
  have htop := hwa.1
  constructor <;> linarith

/-- **Strict Sub-Admissible Defect Forces Global Surplus (`0` Premises):**
Whenever `range P` exhibits a strict slope defect `t_H(range P) < N(range P)` while `ker P`
satisfies `t_H(ker P) ≤ N(ker P)` and `N(range P) + N(ker P) ≤ N(⊤)`, global weak-admissibility
equality fails strictly: `t_H(⊤) < N(⊤)`. -/
theorem ph_strict_defect_forces_global_surplus
    {K D : Type} [Field K] [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    {F1 : Submodule K D} {N : Submodule K D → ℚ} (P : Module.End K D)
    (hP : P.comp P = P) (hF : ∀ x ∈ F1, P x ∈ F1)
    (hdef : (Module.finrank K ↥(LinearMap.range P ⊓ F1) : ℚ) < N (LinearMap.range P))
    (hK_le : (Module.finrank K ↥(LinearMap.ker P ⊓ F1) : ℚ) ≤ N (LinearMap.ker P))
    (hNle : N (LinearMap.range P) + N (LinearMap.ker P) ≤ N ⊤) :
    (Module.finrank K F1 : ℚ) < N ⊤ := by
  have hsplit := ph_filtered_projector_finrank F1 P hP hF
  have hsplitQ : (Module.finrank K ↥(LinearMap.range P ⊓ F1) : ℚ) +
      (Module.finrank K ↥(LinearMap.ker P ⊓ F1) : ℚ) = (Module.finrank K F1 : ℚ) := by
    exact_mod_cast hsplit
  linarith

/-! ## 3. Goursat Spine Weak-Admissibility Boundary & `#469` / `#475` Coupling -/

/-- Exact Goursat spine conservation (`a = 0`, `DE-0154`) occurs iff `rphEnergy a q e` meets
the pure off-spine ceiling `(dK^2)^(2/3) * ((2 * q + dK)^2)^(1/3)`. -/
theorem ph_goursat_spine_conservation_iff_equality {a e dK q : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hq : 0 ≤ q) (hdK : 0 < dK) (hsum : dK = a + e) :
    a = 0 ↔ rphEnergy a q e = (dK ^ 2) ^ (2 / 3 : ℝ) * ((2 * q + dK) ^ 2) ^ (1 / 3 : ℝ) := by
  have hdich := rph_goursat_spine_pos_iff ha he hq hdK hsum
  have hfac0 : rphEnergy 0 q dK = (dK ^ 2) ^ (2 / 3 : ℝ) * ((2 * q + dK) ^ 2) ^ (1 / 3 : ℝ) := by
    have hfac := rph_energy_factor (le_refl 0) hq hdK.le
    rw [show dK * (2 * 0 + dK) = dK ^ 2 by ring] at hfac
    exact hfac
  constructor
  · intro ha0
    have he_eq : e = dK := by linarith
    rw [ha0, he_eq]
    exact hfac0
  · intro heq
    by_contra hane
    have hlt := hdich.mp (lt_of_le_of_ne ha (Ne.symm hane))
    linarith

/-- **Principal Declaration `#483` (`Track 69C`: `OAI/NumberTheory/PadicHodge/ExtremeSlopes`
Weak Admissibility, Strict Surplus Dichotomy, & `#475`/`#469` Kirchhoff Spine Rigidity):** -/
theorem padic_hodge_weak_admissibility_and_kirchhoff_spine_rigidity :
    (∀ {K D : Type} [Field K] [AddCommGroup D] [Module K D] [FiniteDimensional K D]
      (F : Submodule K D) (P : Module.End K D),
      P.comp P = P → (∀ x ∈ F, P x ∈ F) →
      Module.finrank K ↥(LinearMap.range P ⊓ F) +
        Module.finrank K ↥(LinearMap.ker P ⊓ F) = Module.finrank K F) ∧
    (∀ {K D : Type} [Field K] [AddCommGroup D] [Module K D] [FiniteDimensional K D]
      {F1 : Submodule K D} {φ : Module.End K D} {N : Submodule K D → ℚ},
      WeaklyAdmissible01 F1 φ N → ∀ P : Module.End K D,
      P.comp P = P → (∀ x ∈ F1, P x ∈ F1) →
      (∀ x ∈ LinearMap.range P, φ x ∈ LinearMap.range P) →
      (∀ x ∈ LinearMap.ker P, φ x ∈ LinearMap.ker P) →
      N (LinearMap.range P) + N (LinearMap.ker P) = N ⊤ →
      (Module.finrank K ↥(LinearMap.range P ⊓ F1) : ℚ) = N (LinearMap.range P) ∧
      (Module.finrank K ↥(LinearMap.ker P ⊓ F1) : ℚ) = N (LinearMap.ker P)) ∧
    (∀ {a e dK q : ℝ}, 0 ≤ a → 0 ≤ e → 0 ≤ q → 0 < dK → dK = a + e →
      (a = 0 ↔ rphEnergy a q e = (dK ^ 2) ^ (2 / 3 : ℝ) * ((2 * q + dK) ^ 2) ^ (1 / 3 : ℝ)) ∧
      (0 < a ↔ rphEnergy a q e < (dK ^ 2) ^ (2 / 3 : ℝ) * ((2 * q + dK) ^ 2) ^ (1 / 3 : ℝ))) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ∀ {N K : ℕ}, 1 ≤ N → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (syrCumOffSpineFlux u hu N 1 K / (u (N + K) : ℝ)) ^ 2 ≤
        ((1 - δ) * (towerEigVec (1 + K) (u (N + K)) / (u (N + K) : ℝ))) ^ 2 →
      δ * (7 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N))) ≤
        (((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K) * towerEigVec 1 (u N)) / (u (N + K) : ℝ)) := by
  refine ⟨fun {_ _ _ _ _ _} F P hP hF => ph_filtered_projector_finrank F P hP hF,
    fun {_ _ _ _ _ _ F1 φ N} hwa P hP hF hR hK hNa =>
      ph_weaklyAdmissible_projector_equality hwa P hP hF hR hK hNa,
    fun {_ _ _ _} ha he hq hdK hsum =>
      ⟨ph_goursat_spine_conservation_iff_equality ha he hq hdK hsum,
       rph_goursat_spine_pos_iff ha he hq hdK hsum⟩,
    recursive_tree_potential_holder_and_spine_gap.{0, 0}.2.2.2⟩

end CollatzAnalytic.PadicHodgeWeakAdmissibilityAndKirchhoffSpineRigidityCore

-- APAF Bioinformatics | PadicHodgeWeakAdmissibilityAndKirchhoffSpineRigidityCore.lean | Approved | 2026-12-16
