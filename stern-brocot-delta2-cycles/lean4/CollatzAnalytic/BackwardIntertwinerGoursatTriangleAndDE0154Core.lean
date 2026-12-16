/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ForwardSpineTowerAmplificationAndDiagonalFloorCore

/-!
# Backward-Intertwiner Weighted Shifts, Goursat-Triangle Spine Identity, & `DE-0154` (`#463`)

Resolves Track 66A (`DE-0154` raw backward flux-inversion barrier & exact spine intertwiner):
1. **Clean-Room `OAI/Analysis/BackwardIntertwiners` Primitives:**
   Weighted bilateral shifts `oaiWeightedShift` (`w_j / w_{j - 1}`), exact `n`-step cocycle
   composition `oaiWeightedShiftPow`, and orthogonal support-separation ordering
   `oaiSupportSeparationOrder`.
2. **Exact `0`-Premise `1`-Step & `K`-Step Goursat-Triangle Spine Identity:**
   Splits `towerEigVec (k + 1) (u (t + 1))` exactly into the forward spine transport term
   `(3 / 2^{a_t}) * towerEigVec k (u t)` plus the non-negative off-spine side-branch flux
   `syrOffSpineFlux u hu t k`, telescoping to the exact `K`-step Goursat triangle:
   `towerEigVec (k + K) (u (N + K)) = (3^K / 2^{ΔS_K(N)}) * towerEigVec k (u N) + syrCumOffSpineFlux u hu N k K`.
3. **Sharp `DE-0154` Off-Spine Flux Inversion Barrier & Positive `δ`-Gap Criterion:**
   Proves universally (`∀ d0 > 0`) that `d_k = a_k + e_k` with `d_k ≥ d0` and `e_k ≥ 0` cannot
   bound `a_k` away from `0` (witnessed cleanly by `a_k = 0, e_k = d0`), while an off-spine
   flux ceiling `e_k ≤ (1 - δ) * d_k` (`δ > 0`) yields `δ * d0 ≤ a_k`.
-/

namespace CollatzAnalytic.BackwardIntertwinerGoursatTriangleAndDE0154Core

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore
open CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.SupercriticalConeExitTelescopingAndWuPeriodHorizonCore
open CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore
open CollatzAnalytic.CanonicalOffSpineLowRayLinearHarmonicStarvationCore
open CollatzAnalytic.ForwardSpineTowerAmplificationAndDiagonalFloorCore

/-! ## 1. Clean-Room `OAI/Analysis/BackwardIntertwiners` Primitives -/

/-- One-step weighted bilateral backward shift `(w j / w (j - 1)) * v (j - 1)` on `ℤ`. -/
noncomputable def oaiWeightedShift (w v : ℤ → ℝ) (j : ℤ) : ℝ :=
  (w j / w (j - 1)) * v (j - 1)

/-- `n`-step weighted bilateral backward shift `(w j / w (j - n)) * v (j - n)` on `ℤ`. -/
noncomputable def oaiWeightedShiftPow (w : ℤ → ℝ) (n : ℕ) (v : ℤ → ℝ) (j : ℤ) : ℝ :=
  (w j / w (j - (n : ℤ))) * v (j - (n : ℤ))

/-- Orthogonal support-separation order between finite index sets `F, G ⊆ ℕ`. -/
def oaiSupportSeparationOrder (F G : Finset ℕ) : Prop :=
  ∀ x ∈ F, ∀ y ∈ G, x < y

/-- Iterating `oaiWeightedShift w` `n` times satisfies the exact cocycle identity
`oaiWeightedShiftPow w n v j` whenever `w` never vanishes on `ℤ`. -/
theorem bigt_oaiWeightedShift_iterate_eq_pow {w : ℤ → ℝ} (hw : ∀ z : ℤ, w z ≠ 0) :
    ∀ (n : ℕ) (v : ℤ → ℝ) (j : ℤ),
      (oaiWeightedShift w)^[n] v j = oaiWeightedShiftPow w n v j := by
  intro n
  induction n with
  | zero =>
      intro v j
      have hwj : w j ≠ 0 := hw j
      simp [oaiWeightedShiftPow, hwj]
  | succ n ih =>
      intro v j
      rw [Function.iterate_succ_apply']
      simp only [oaiWeightedShift]
      rw [ih v (j - 1)]
      simp only [oaiWeightedShiftPow]
      have hwj1 : w (j - 1) ≠ 0 := hw (j - 1)
      have hsub : j - 1 - (n : ℤ) = j - ((n + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hsub]
      field_simp [hwj1]

/-- Strict support separation forces disjointness of finite sets. -/
theorem bigt_oaiSupportSeparation_disjoint {F G : Finset ℕ}
    (hsep : oaiSupportSeparationOrder F G) : Disjoint F G := by
  rw [Finset.disjoint_left]
  intro x hxF hxG
  exact Nat.lt_irrefl x (hsep x hxF x hxG)

/-! ## 2. Exact `0`-Premise Goursat-Triangle Spine Intertwiner Conservation -/

/-- Exact cumulative `3`-adic off-spine flux emitted along non-spine valid preimages `b ≠ syrExp u hu t`
at orbit step `t + 1`. -/
noncomputable def syrOffSpineFlux (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u)
    (t k : ℕ) : ℝ :=
  ∑' b : ℕ, if b = syrExp u hu t then 0 else stepRayTerm k (u (t + 1)) b

/-- Weighted `K`-step cumulative off-spine flux entering `towerEigVec (k + K) (u (N + K))` along
a non-periodic Syracuse orbit segment `[N, N + K)`. -/
noncomputable def syrCumOffSpineFlux (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u)
    (N k K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K,
    ((3 : ℝ) ^ (K - 1 - j) / (2 : ℝ) ^ (syrDeltaS hu N K - syrDeltaS hu N (j + 1))) *
      syrOffSpineFlux u hu (N + j) (k + j)

private lemma bigt_syrDeltaS_succ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N K : ℕ) :
    syrDeltaS hu N (K + 1) = syrDeltaS hu N K + syrExp u hu (N + K) := by
  unfold syrDeltaS
  rw [Finset.sum_range_succ]

private lemma bigt_syrDeltaS_mono {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {N a b : ℕ} (hab : a ≤ b) :
    syrDeltaS hu N a ≤ syrDeltaS hu N b := by
  unfold syrDeltaS
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun _ _ _ => Nat.zero_le _)

lemma bigt_syrOffSpineFlux_nonneg {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {t k : ℕ} (hk : 1 ≤ k) :
    0 ≤ syrOffSpineFlux u hu t k := by
  unfold syrOffSpineFlux
  refine tsum_nonneg fun b => ?_
  split_ifs
  · exact le_rfl
  · exact stepRayTerm_nonneg hk (u (t + 1)) b

lemma bigt_syrCumOffSpineFlux_nonneg {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {N k K : ℕ} (hk : 1 ≤ k) :
    0 ≤ syrCumOffSpineFlux u hu N k K := by
  unfold syrCumOffSpineFlux
  refine Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (by positivity) (bigt_syrOffSpineFlux_nonneg hu (by omega))

/-- **Exact `0`-Premise `1`-Step Goursat-Triangle Spine Conservation:**
At every step `t ≥ 1` and tower depth `k ≥ 1`, `towerEigVec (k + 1) (u (t + 1))` equals
the spine transport `(3 / 2^{a_t}) * towerEigVec k (u t)` plus `syrOffSpineFlux u hu t k ≥ 0`. -/
theorem bigt_one_step_goursat_conservation {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    towerEigVec (k + 1) (u (t + 1)) =
      ((3 : ℝ) / (2 : ℝ) ^ syrExp u hu t) * towerEigVec k (u t) +
        syrOffSpineFlux u hu t k ∧
      0 ≤ syrOffSpineFlux u hu t k := by
  let a := syrExp u hu t
  have ha_spec := (hu.2.2 t).choose_spec
  have ha1 : 1 ≤ a := ha_spec.1
  have hstep : 2 ^ a * u (t + 1) = 3 * u t + 1 := ha_spec.2
  have hut3 : u t % 3 ≠ 0 := ssb_orbit_coprime_three hu ht
  have hchild : syrPreimageChild (u (t + 1)) a = u t := by
    unfold syrPreimageChild
    omega
  have hval : isValidSyrPreimageExp (u (t + 1)) a := by
    refine ⟨ha1, ?_, ?_⟩
    · have hm := congrArg (· % 3) hstep
      omega
    · change syrPreimageChild (u (t + 1)) a % 3 ≠ 0
      rwa [hchild]
  obtain ⟨hsum, _, hsum_eq⟩ := towerEigVec_eq_tsum_stepRayTerm hk (u (t + 1))
  let spinePart : ℕ → ℝ := fun b => if b = a then stepRayTerm k (u (t + 1)) b else 0
  let offPart : ℕ → ℝ := fun b => if b = a then 0 else stepRayTerm k (u (t + 1)) b
  have hsum_spine : Summable spinePart := by
    refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_) hsum
    · dsimp [spinePart]
      split_ifs
      · exact stepRayTerm_nonneg hk (u (t + 1)) b
      · exact le_rfl
    · dsimp [spinePart]
      split_ifs
      · exact le_rfl
      · exact stepRayTerm_nonneg hk (u (t + 1)) b
  have hsum_off : Summable offPart := by
    refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_) hsum
    · dsimp [offPart]
      split_ifs
      · exact le_rfl
      · exact stepRayTerm_nonneg hk (u (t + 1)) b
    · dsimp [offPart]
      split_ifs
      · exact stepRayTerm_nonneg hk (u (t + 1)) b
      · exact le_rfl
  have hpt : ∀ b : ℕ, stepRayTerm k (u (t + 1)) b = spinePart b + offPart b := by
    intro b
    dsimp [spinePart, offPart]
    split_ifs <;> ring
  have htsum_split : ∑' b : ℕ, stepRayTerm k (u (t + 1)) b =
      (∑' b : ℕ, spinePart b) + (∑' b : ℕ, offPart b) := by
    rw [show stepRayTerm k (u (t + 1)) = fun b => spinePart b + offPart b from funext hpt]
    exact hsum_spine.tsum_add hsum_off
  have htsum_spine : ∑' b : ℕ, spinePart b = stepRayTerm k (u (t + 1)) a := by
    dsimp [spinePart]
    exact tsum_ite_eq a (fun b => stepRayTerm k (u (t + 1)) b)
  have hterm : stepRayTerm k (u (t + 1)) a =
      ((3 : ℝ) / (2 : ℝ) ^ a) * towerEigVec k (u t) := by
    unfold stepRayTerm
    simp [hval, hchild]
  refine ⟨?_, bigt_syrOffSpineFlux_nonneg hu hk⟩
  calc towerEigVec (k + 1) (u (t + 1))
      = ∑' b : ℕ, stepRayTerm k (u (t + 1)) b := hsum_eq
    _ = (∑' b : ℕ, spinePart b) + (∑' b : ℕ, offPart b) := htsum_split
    _ = ((3 : ℝ) / (2 : ℝ) ^ a) * towerEigVec k (u t) + syrOffSpineFlux u hu t k := by
          rw [htsum_spine, hterm]
          rfl

/-- **Exact `0`-Premise `K`-Step Goursat-Triangle Forward-Backward Spine Identity:**
For every non-periodic Syracuse orbit `u`, starting step `N ≥ 1`, initial depth `k ≥ 1`,
and horizon `K : ℕ`,
`towerEigVec (k + K) (u (N + K)) = (3^K / 2^{ΔS_K(N)}) * towerEigVec k (u N) + syrCumOffSpineFlux u hu N k K`. -/
theorem bigt_k_step_goursat_triangle_identity {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (K : ℕ) :
    towerEigVec (k + K) (u (N + K)) =
      ((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K) * towerEigVec k (u N) +
        syrCumOffSpineFlux u hu N k K ∧
      0 ≤ syrCumOffSpineFlux u hu N k K := by
  refine ⟨?_, bigt_syrCumOffSpineFlux_nonneg hu hk⟩
  induction K with
  | zero =>
      simp [syrDeltaS, syrCumOffSpineFlux]
  | succ K ih =>
      have h1 := (bigt_one_step_goursat_conservation hu
        (show 1 ≤ N + K by omega) (show 1 ≤ k + K by omega)).1
      rw [show k + (K + 1) = (k + K) + 1 by omega,
          show N + (K + 1) = (N + K) + 1 by omega, h1, ih]
      have hΔ : syrDeltaS hu N (K + 1) = syrDeltaS hu N K + syrExp u hu (N + K) :=
        bigt_syrDeltaS_succ hu N K
      have hmain : ((3 : ℝ) / (2 : ℝ) ^ syrExp u hu (N + K)) *
            (((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K) * towerEigVec k (u N)) =
          ((3 : ℝ) ^ (K + 1) / (2 : ℝ) ^ syrDeltaS hu N (K + 1)) * towerEigVec k (u N) := by
        rw [hΔ, pow_succ', pow_add]
        have h2a : (2 : ℝ) ^ syrExp u hu (N + K) ≠ 0 := by positivity
        have h2d : (2 : ℝ) ^ syrDeltaS hu N K ≠ 0 := by positivity
        field_simp [h2a, h2d]
      have hflux_succ : syrCumOffSpineFlux u hu N k (K + 1) =
          ((3 : ℝ) / (2 : ℝ) ^ syrExp u hu (N + K)) * syrCumOffSpineFlux u hu N k K +
            syrOffSpineFlux u hu (N + K) (k + K) := by
        unfold syrCumOffSpineFlux
        rw [Finset.sum_range_succ, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hj_lt : j < K := Finset.mem_range.mp hj
          have hsub_le : syrDeltaS hu N (j + 1) ≤ syrDeltaS hu N K :=
            bigt_syrDeltaS_mono hu (by omega)
          have hk_exp : (K + 1) - 1 - j = (K - 1 - j) + 1 := by omega
          have hd_exp : syrDeltaS hu N (K + 1) - syrDeltaS hu N (j + 1) =
              syrExp u hu (N + K) + (syrDeltaS hu N K - syrDeltaS hu N (j + 1)) := by
            rw [hΔ]
            omega
          rw [hk_exp, hd_exp, pow_succ', pow_add]
          have h2a : (2 : ℝ) ^ syrExp u hu (N + K) ≠ 0 := by positivity
          have h2d : (2 : ℝ) ^ (syrDeltaS hu N K - syrDeltaS hu N (j + 1)) ≠ 0 := by positivity
          field_simp [h2a, h2d]
        · simp
      rw [mul_add, hmain, add_assoc]
      congr 1
      rw [hflux_succ]

/-- **Normalised Supercritical Goursat-Triangle Identity Coupled with `#452` Diagonal Floor:**
Along any harmonic-convergent supercritical orbit (`∑ 1 / u(t) ≤ C`), the diagonal density
splits identically into fixed-node transport plus cumulative off-spine flux, with total
diagonal density strictly floored below by `#452`. -/
theorem bigt_supercritical_normalised_goursat_coupling {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C)
    {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    towerEigVec (1 + K) (u (N + K)) / (u (N + K) : ℝ) =
      (((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K) * towerEigVec 1 (u N)) / (u (N + K) : ℝ) +
        syrCumOffSpineFlux u hu N 1 K / (u (N + K) : ℝ) ∧
    7 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N)) ≤
      towerEigVec (1 + K) (u (N + K)) / (u (N + K) : ℝ) := by
  obtain ⟨hg, _⟩ := bigt_k_step_goursat_triangle_identity hu hN (le_rfl : 1 ≤ 1) K
  have hfloor := (supercritical_diagonal_spine_tower_density_floor hu hC hser hN K).2.1
  refine ⟨?_, ?_⟩
  · rw [hg, add_div]
  · simpa [Nat.add_comm 1 K] using hfloor

/-! ## 3. Sharp `DE-0154` Off-Spine Flux Inversion Barrier & `δ`-Gap Closure -/

/-- **Sharp `DE-0154` Off-Spine Flux Inversion Barrier (Counterexample Witness):**
For every diagonal density floor `d0 > 0`, the Goursat additive decomposition `d_k = a_k + e_k`
with `d0 ≤ d_k`, `0 ≤ a_k`, and `0 ≤ e_k` admits exact sequences (`a_k = 0`, `e_k = d0`,
`d_k = d0`) whose fixed-node transport `a_k` vanishes identically. Thus `#452`'s diagonal
lower bound cannot be inverted into a fixed-node Riesz `(C, 2)` positivity floor without
upper-bounding the relative off-spine flux ratio `e_k / d_k`. -/
theorem bigt_de0154_flux_inversion_barrier :
    ∀ d0 : ℝ, 0 < d0 →
      ∃ a e d : ℕ → ℝ,
        (∀ k : ℕ, 0 ≤ a k ∧ 0 ≤ e k ∧ d k = a k + e k ∧ d0 ≤ d k) ∧
        (∀ k : ℕ, a k = 0) := by
  intro d0 _hd0
  refine ⟨fun _ => 0, fun _ => d0, fun _ => d0, ?_, fun _ => rfl⟩
  intro k
  exact ⟨le_rfl, _hd0.le, by ring, le_rfl⟩

/-- **Sharp `δ`-Gap Flux-Inversion Criterion (`DE-0154` Threshold):**
(a) If the relative off-spine flux ratio satisfies `e_k ≤ (1 - δ) * d_k` (`δ > 0`) together with
    `d0 ≤ d_k`, then fixed-node transport satisfies the uniform positivity floor `δ * d0 ≤ a_k`.
(b) Conversely, if `(1 - ε) * d_k ≤ e_k` (`ε > 0`), then `a_k ≤ ε * d_k`. -/
theorem bigt_de0154_flux_ratio_inversion_threshold {a e d : ℕ → ℝ}
    (hdecomp : ∀ k : ℕ, d k = a k + e k) :
    (∀ {δ d0 : ℝ}, 0 < δ → (∀ k : ℕ, d0 ≤ d k) → (∀ k : ℕ, e k ≤ (1 - δ) * d k) →
      ∀ k : ℕ, δ * d0 ≤ a k) ∧
    (∀ {ε : ℝ}, (∀ k : ℕ, (1 - ε) * d k ≤ e k) → ∀ k : ℕ, a k ≤ ε * d k) := by
  refine ⟨?_, ?_⟩
  · intro δ d0 hδ hd0 he k
    have hdk := hdecomp k
    have hek := he k
    have hmul : δ * d0 ≤ δ * d k := mul_le_mul_of_nonneg_left (hd0 k) hδ.le
    linarith
  · intro ε he k
    have hdk := hdecomp k
    have hek := he k
    linarith

/-- **Unified Track 66A Principal Theorem (`#463`):**
Combines (1) clean-room `OAI/Analysis/BackwardIntertwiners` weighted-shift cocycle &
orthogonal support separation, (2) exact `0`-premise `K`-step Goursat-triangle forward-backward
spine conservation, (3) supercritical `#452` diagonal coupling, and (4) the sharp `DE-0154`
off-spine flux inversion barrier and `δ`-gap criterion. -/
theorem backward_intertwiner_goursat_triangle_and_de0154_flux_barrier :
    (∀ (w : ℤ → ℝ), (∀ z : ℤ, w z ≠ 0) →
      ∀ (n : ℕ) (v : ℤ → ℝ) (j : ℤ),
        (oaiWeightedShift w)^[n] v j = oaiWeightedShiftPow w n v j) ∧
    (∀ F G : Finset ℕ, oaiSupportSeparationOrder F G → Disjoint F G) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {N k : ℕ},
      1 ≤ N → 1 ≤ k → ∀ K : ℕ,
        towerEigVec (k + K) (u (N + K)) =
          ((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K) * towerEigVec k (u N) +
            syrCumOffSpineFlux u hu N k K ∧
        0 ≤ syrCumOffSpineFlux u hu N k K) ∧
    (∀ d0 : ℝ, 0 < d0 →
      ∃ a e d : ℕ → ℝ,
        (∀ k : ℕ, 0 ≤ a k ∧ 0 ≤ e k ∧ d k = a k + e k ∧ d0 ≤ d k) ∧
        (∀ k : ℕ, a k = 0)) ∧
    (∀ {a e d : ℕ → ℝ}, (∀ k : ℕ, d k = a k + e k) →
      ∀ {δ d0 : ℝ}, 0 < δ → (∀ k : ℕ, d0 ≤ d k) → (∀ k : ℕ, e k ≤ (1 - δ) * d k) →
        ∀ k : ℕ, δ * d0 ≤ a k) := by
  refine ⟨fun w hw => bigt_oaiWeightedShift_iterate_eq_pow hw, ?_, ?_, ?_, ?_⟩
  · intro F G hsep
    exact bigt_oaiSupportSeparation_disjoint hsep
  · intro u hu N k hN hk K
    exact bigt_k_step_goursat_triangle_identity hu hN hk K
  · exact bigt_de0154_flux_inversion_barrier
  · intro a e d hdecomp δ d0 hδ hd0 he k
    exact (bigt_de0154_flux_ratio_inversion_threshold hdecomp).1 hδ hd0 he k

end CollatzAnalytic.BackwardIntertwinerGoursatTriangleAndDE0154Core
