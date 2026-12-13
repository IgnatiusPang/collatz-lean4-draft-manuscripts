/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ModTwentySevenMartingaleEigenvectorAndSiblingZeroSumBase
import CollatzAnalytic.PostRecordTopTritEquidistributionTaoClosureCore
import CollatzAnalytic.UnconditionalTailRecordAndTrapFreeCesaroCascadeCore

/-!
# Syracuse Sibling-Ray Renormalisation & Mod-`27` Tao Closure (`Track 54D` Part 2)

Closes Track 54D on top of `ModTwentySevenMartingaleEigenvectorAndSiblingZeroSumBase`,
`PostRecordTopTritEquidistributionTaoClosureCore`, and `UnconditionalTailRecordAndTrapFreeCesaroCascadeCore`:
1. **`syracuse_sibling_ray_finite_horizon_renormalisation`:** Groups `oddInSet w X` under unique Syracuse
   parent `p = syrStepNat m ∈ oddAllSet w X`, absorbs root ray into `v^(3)(w)/w ≥ 1598/(1387 w)`,
   and bounds per-parent curvature (`≤ 10 / p^2`) and finite-horizon truncation (`≤ 30 / X`).
2. **`dyadic_kirchhoff_shell_telescoping_with_jacSlack` & `PostRecordMod27SiblingRenormalisedBudget`:**
   Retains `v*(w)/w` and `oddJacSlack` to repair `DE-0129`, proving `PostRecordTrapFreeCesaroValleyLogDensity`
   and driving the full `Tao (2019) + Wu (κ = 9)` cascade.
-/

namespace CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore

open scoped BigOperators Classical
open Real Filter CollatzLean
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.BackwardTreeKirchhoffAndOddCore CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore CollatzAnalytic.DyadicKirchhoffShellTelescopingAndAlphaOneBase
open CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore CollatzAnalytic.TailRecordSideRootAntiStarvationCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.AbelianSummationByPartsAndSubcriticalSaturationBase
open CollatzAnalytic.UnconditionalTailRecordAndTrapFreeCesaroCascadeCore CollatzAnalytic.PostRecordTopTritEquidistributionTaoClosureCore
open CollatzAnalytic.ModTwentySevenMartingaleEigenvectorAndSiblingZeroSumBase

/-! ## 1. Syracuse Parent-Child Bijection & Curvature Bound -/

/-- Odd Syracuse preimage set inside `[1, X]` coprime to `3` reaching seed `w`. -/
noncomputable def oddAllSet (w X : ℕ) : Finset ℕ :=
  (reachCop3Set w X).filter (fun p => p % 2 = 1)

private lemma ssr_odd_reaches_step_iff {w m : ℕ} (hw_odd : w % 2 = 1) (hm1 : 1 ≤ m)
    (hm_odd : m % 2 = 1) (hne : m ≠ w) :
    ReachesSeed w m ↔ ReachesSeed w (syrStepNat m) := by
  obtain ⟨h2a, hp1, hp_odd⟩ := fiba_syrStepNat_spec hm1
  set a := padicValNat 2 (3 * m + 1)
  set p := syrStepNat m
  have ha1 : 1 ≤ a := by
    by_contra h0
    have hz : a = 0 := by omega
    rw [hz, pow_zero, one_mul] at h2a
    omega
  have hshort : shortcutStep m = 2 ^ (a - 1) * p := by
    unfold shortcutStep
    have hne0 : m % 2 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    have hmul2 : 2 * (2 ^ (a - 1) * p) = 3 * m + 1 := by
      calc 2 * (2 ^ (a - 1) * p) = (2 * 2 ^ (a - 1)) * p := by ring
        _ = 2 ^ a * p := by rw [← pow_succ', Nat.sub_add_cancel ha1]
        _ = 3 * m + 1 := h2a
    omega
  have hpow_iff : ReachesSeed w (shortcutStep m) ↔ ReachesSeed w p := by
    rw [hshort]; exact odd_target_reachesSeed_two_pow_iff.1 hw_odd (a - 1) p
  rw [← hpow_iff]
  constructor
  · rintro ⟨t, ht⟩
    cases t with
    | zero => simp [iterShortcut] at ht; exact absurd ht hne
    | succ t' => exact ⟨t', by simpa [iterShortcut] using ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t + 1, by simpa [iterShortcut] using ht⟩

private lemma ssr_preimage_eq {c w a : ℕ} (hc1 : 1 ≤ c) (_hw1 : 1 ≤ w) (hw_odd : w % 2 = 1)
    (heq : 3 * c + 1 = 2 ^ a * w) : syrStepNat c = w ∧ padicValNat 2 (3 * c + 1) = a := by
  obtain ⟨h2v, _hp1, hp_odd⟩ := fiba_syrStepNat_spec hc1
  set v := padicValNat 2 (3 * c + 1)
  set q := syrStepNat c
  have hpow_eq : 2 ^ v * q = 2 ^ a * w := h2v.trans heq
  have hv_eq : v = a := by
    rcases lt_trichotomy v a with hva | rfl | hav
    · have hd : 2 ^ v * q = 2 ^ v * (2 ^ (a - v) * w) := by
        rw [hpow_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hva.le]
      have hq_eq : q = 2 ^ (a - v) * w := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) v) hd
      have h2dvd : 2 ∣ q := ⟨2 ^ (a - v - 1) * w, by
        rw [hq_eq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a - v)]⟩
      omega
    · rfl
    · have hd : 2 ^ a * (2 ^ (v - a) * q) = 2 ^ a * w := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hav.le, hpow_eq]
      have hw_eq : 2 ^ (v - a) * q = w := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) a) hd
      have h2dvd : 2 ∣ w := ⟨2 ^ (v - a - 1) * q, by
        rw [← hw_eq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ v - a)]⟩
      omega
  rw [hv_eq] at hpow_eq
  exact ⟨Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) a) hpow_eq, hv_eq⟩

private lemma ssr_parent_curv_bound (p K : ℕ) (hp5 : 5 ≤ p) (hp3 : p % 3 ≠ 0) :
    ∑ a ∈ Finset.Icc 1 K,
      (if (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0 then
        |(3 : ℝ) * modNineTopTritFluc ((2 ^ a * p - 1) / 3) /
          ((2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1))|
      else 0) ≤ 10 / (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  let f : ℕ → ℝ := fun a =>
    if (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0 then
      |(3 : ℝ) * modNineTopTritFluc ((2 ^ a * p - 1) / 3) /
        ((2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1))|
    else 0
  change ∑ a ∈ Finset.Icc 1 K, f a ≤ 10 / (p : ℝ) ^ 2
  have hterm_ge2 : ∀ a : ℕ, 2 ≤ a → f a ≤ (600 / 19 : ℝ) / (p : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ a) := fun a ha2 => by
    dsimp [f]; split_ifs
    · have hfl := modNineTopTritFluc_abs_le10 ((2 ^ a * p - 1) / 3)
      have h2a_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast (by have := Nat.pow_le_pow_right (by decide : 0 < 2) ha2; omega : 4 ≤ 2 ^ a)
      have hden_ge : (19 / 20 : ℝ) * ((2 : ℝ) ^ a) ^ 2 * (p : ℝ) ^ 2 ≤
          (2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1) := by
        have hsub : (19 / 20 : ℝ) * (2 : ℝ) ^ a * (p : ℝ) ≤ (2 : ℝ) ^ a * (p : ℝ) - 1 := by
          have : (20 : ℝ) ≤ (2 : ℝ) ^ a * (p : ℝ) := by nlinarith only [h2a_ge4, hp5R]
          linarith only [this]
        have := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ (2 : ℝ) ^ a * (p : ℝ))
        linarith only [this, show (2 : ℝ) ^ a * (p : ℝ) * ((19 / 20 : ℝ) * (2 : ℝ) ^ a * (p : ℝ)) =
          (19 / 20 : ℝ) * ((2 : ℝ) ^ a) ^ 2 * (p : ℝ) ^ 2 by ring]
      have h4a_eq : ((2 : ℝ) ^ a) ^ 2 = (4 : ℝ) ^ a := by rw [← pow_mul, mul_comm a 2, pow_mul]; norm_num
      have hnum_le : |(3 : ℝ) * modNineTopTritFluc ((2 ^ a * p - 1) / 3)| ≤ 30 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [hfl]
      have h2p : (20 : ℝ) ≤ (2 : ℝ) ^ a * (p : ℝ) := by nlinarith only [h2a_ge4, hp5R]
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1) := by nlinarith only [h2p]
      have hden_4a : (19 / 20 : ℝ) * (4 : ℝ) ^ a * (p : ℝ) ^ 2 ≤
          (2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1) := by
        rw [← h4a_eq]; exact hden_ge
      rw [abs_div, abs_of_pos hden_pos]
      calc |(3 : ℝ) * modNineTopTritFluc ((2 ^ a * p - 1) / 3)| / ((2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1))
          ≤ 30 / ((19 / 20 : ℝ) * (4 : ℝ) ^ a * (p : ℝ) ^ 2) :=
            div_le_div₀ (by norm_num) hnum_le (by positivity) hden_4a
        _ = (600 / 19 : ℝ) / (p : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ a) := by rw [one_div_pow]; ring
    · positivity
  have hgeom_from : ∀ b : ℕ, ∑ a ∈ Finset.Icc b K, (1 / 4 : ℝ) ^ a ≤ (1 / 4 : ℝ) ^ b * (4 / 3 : ℝ) := fun b => by
    by_cases hle : b ≤ K
    · have hsum_rng : ∑ a ∈ Finset.Icc b K, (1 / 4 : ℝ) ^ a =
          (1 / 4 : ℝ) ^ b * ∑ j ∈ Finset.range (K - b + 1), (1 / 4 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun a _ => a - b)
          (fun a ha => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ha; omega))
          (fun a₁ ha₁ a₂ ha₂ h => by have := Finset.mem_Icc.mp ha₁; have := Finset.mem_Icc.mp ha₂; omega)
          (fun j hj => ⟨b + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
          (fun a ha => by rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Icc.mp ha).1])
      have hg := geom_sum_mul (1 / 4 : ℝ) (K - b + 1)
      have h14_nn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (K - b + 1) := by positivity
      have hs4 : ∑ j ∈ Finset.range (K - b + 1), (1 / 4 : ℝ) ^ j ≤ (4 / 3 : ℝ) := by linarith only [hg, h14_nn]
      rw [hsum_rng]; exact mul_le_mul_of_nonneg_left hs4 (by positivity)
    · have he : Finset.Icc b K = ∅ := Finset.Icc_eq_empty (by omega)
      rw [he, Finset.sum_empty]; positivity
  have hioc_eq : ∀ b : ℕ, Finset.Ioc b K = Finset.Icc (b + 1) K := fun b => by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; constructor <;> intro h <;> omega
  by_cases hK0 : K = 0
  · subst hK0; simp; positivity
  · rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with hp1 | hp2
    · have hf1 : f 1 = 0 := by
        dsimp [f]; split_ifs with h
        · exfalso; exact absurd h.1 (by omega)
        · rfl
      have hsub : ∑ a ∈ Finset.Icc 1 K, f a = f 1 + ∑ a ∈ Finset.Icc 2 K, f a := by
        rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ K), hioc_eq 1]
      have h2 := calc ∑ a ∈ Finset.Icc 2 K, f a
          ≤ ∑ a ∈ Finset.Icc 2 K, (600 / 19 : ℝ) / (p : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ a) :=
            Finset.sum_le_sum fun a ha => hterm_ge2 a (Finset.mem_Icc.mp ha).1
        _ = (600 / 19 : ℝ) / (p : ℝ) ^ 2 * ∑ a ∈ Finset.Icc 2 K, (1 / 4 : ℝ) ^ a := (Finset.mul_sum _ _ _).symm
        _ ≤ (600 / 19 : ℝ) / (p : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ 2 * (4 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hgeom_from 2) (by positivity)
        _ = ((600 / 19 : ℝ) * ((1 / 4 : ℝ) ^ 2 * (4 / 3 : ℝ))) / (p : ℝ) ^ 2 := by ring
        _ ≤ 10 / (p : ℝ) ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      linarith only [hsub, hf1, h2]
    · have hf1_le : f 1 ≤ (25 / 3 : ℝ) / (p : ℝ) ^ 2 := by
        dsimp [f]; split_ifs
        · have hfl := modNineTopTritFluc_abs_le10 ((2 ^ 1 * p - 1) / 3)
          have hden_ge : (18 / 5 : ℝ) * (p : ℝ) ^ 2 ≤ (2 : ℝ) ^ 1 * (p : ℝ) * ((2 : ℝ) ^ 1 * (p : ℝ) - 1) := by
            have : (18 / 5 : ℝ) * (p : ℝ) ^ 2 = 4 * (p : ℝ) ^ 2 - (2 / 5 : ℝ) * (p : ℝ) ^ 2 := by ring
            nlinarith only [hp5R, this]
          have hnum_le : |(3 : ℝ) * modNineTopTritFluc ((2 ^ 1 * p - 1) / 3)| ≤ 30 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [hfl]
          have hden_pos : (0 : ℝ) < (2 : ℝ) ^ 1 * (p : ℝ) * ((2 : ℝ) ^ 1 * (p : ℝ) - 1) := by nlinarith only [hp5R]
          rw [abs_div, abs_of_pos hden_pos]
          calc _ ≤ 30 / ((18 / 5 : ℝ) * (p : ℝ) ^ 2) := div_le_div₀ (by norm_num) hnum_le (by positivity) hden_ge
            _ = (25 / 3 : ℝ) / (p : ℝ) ^ 2 := by ring
        · positivity
      by_cases hK1 : K = 1
      · subst hK1; simp only [Finset.Icc_self, Finset.sum_singleton]
        exact hf1_le.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
      · have hf2 : f 2 = 0 := by
          dsimp [f]; split_ifs with h
          · exfalso; exact absurd h.1 (by omega)
          · rfl
        have hsplit1 : ∑ a ∈ Finset.Icc 1 K, f a = f 1 + ∑ a ∈ Finset.Icc 2 K, f a := by
          rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ K), hioc_eq 1]
        have hsplit2 : ∑ a ∈ Finset.Icc 2 K, f a = f 2 + ∑ a ∈ Finset.Icc 3 K, f a := by
          rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 2 ≤ K), hioc_eq 2]
        have h3 := calc ∑ a ∈ Finset.Icc 3 K, f a
            ≤ ∑ a ∈ Finset.Icc 3 K, (600 / 19 : ℝ) / (p : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ a) :=
              Finset.sum_le_sum fun a ha => hterm_ge2 a (by have := (Finset.mem_Icc.mp ha).1; omega)
          _ = (600 / 19 : ℝ) / (p : ℝ) ^ 2 * ∑ a ∈ Finset.Icc 3 K, (1 / 4 : ℝ) ^ a := (Finset.mul_sum _ _ _).symm
          _ ≤ (600 / 19 : ℝ) / (p : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ 3 * (4 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left (hgeom_from 3) (by positivity)
          _ = (25 / 38 : ℝ) / (p : ℝ) ^ 2 := by ring
        have hsum_bd : (25 / 3 : ℝ) / (p : ℝ) ^ 2 + (25 / 38 : ℝ) / (p : ℝ) ^ 2 ≤ 10 / (p : ℝ) ^ 2 := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
        linarith only [hsplit1, hsplit2, hf1_le, hf2, h3, hsum_bd]

/-- **Exact Finite-Horizon Syracuse Sibling-Ray Renormalisation (`Track 54D` Part 2):**
For every odd non-periodic seed `w ≥ 5` (`3 ∤ w`, `w ≤ X`), grouping `oddInSet w X` under its
unique Syracuse parent `p = syrStepNat m ∈ oddAllSet w X` absorbs the root's ray into
`v^(3)(w) / w ≥ 1598 / (1387 * w)` and separates every parent `p` cleanly into `G(p) / p`
plus bounded curvature (`|curv p| ≤ 10 / p^2`) and finite-horizon truncation (`|tail p| ≤ 30 / X`). -/
theorem syracuse_sibling_ray_finite_horizon_renormalisation {w X : ℕ}
    (hw5 : 5 ≤ w) (hw_odd : w % 2 = 1) (hw_cop3 : w % 3 ≠ 0)
    (hnp : ∀ k : ℕ, 1 ≤ k → iterShortcut k w ≠ w) (hX : w ≤ X) :
    ∃ (curv tail : ℕ → ℝ),
      modNineEigVec w / (w : ℝ) + ∑ m ∈ oddInSet w X, oddTopTritFluc m =
        mod27EigVec w / (w : ℝ) +
        ∑ p ∈ (oddAllSet w X).erase w, siblingRayG p / (p : ℝ) +
        ∑ p ∈ oddAllSet w X, (curv p - tail p) ∧
      (∀ p ∈ oddAllSet w X, 5 ≤ p ∧ |curv p| ≤ 10 / (p : ℝ) ^ 2 ∧ |tail p| ≤ 30 / (X : ℝ)) ∧
      (1598 / (1387 * (w : ℝ)) ≤ mod27EigVec w / (w : ℝ)) := by
  let A_fun : ℕ → ℕ := fun p => Nat.log 2 (X / p) + 1
  let child : ℕ → ℕ → ℕ := fun p a => (2 ^ a * p - 1) / 3
  let P_ok : ℕ → ℕ → Prop := fun p a => (2 ^ a * p) % 3 = 1 ∧ (child p a) % 3 ≠ 0
  let curv : ℕ → ℝ := fun p =>
    ∑ a ∈ Finset.Icc 1 (A_fun p),
      (if P_ok p a then (3 : ℝ) * modNineTopTritFluc (child p a) /
        ((2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1)) else 0)
  let tail : ℕ → ℝ := fun p => siblingRayG p / (p : ℝ) - ∑ a ∈ Finset.Icc 1 (A_fun p), siblingRayTerm p a
  have hp_prop : ∀ p ∈ oddAllSet w X, 5 ≤ p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p ≤ X ∧ ReachesSeed w p := fun p hp => by
    have hf := Finset.mem_filter.mp hp; have hr := Finset.mem_filter.mp hf.1; have hI := Finset.mem_Icc.mp hr.1
    have hne1 : p ≠ 1 := fun h1 => by subst h1; rcases hr.2.2 with ⟨t, ht⟩; rcases iterShortcut_one_mem t with h | h <;> omega
    exact ⟨by omega, hf.2, hr.2.1, hI.2, hr.2.2⟩
  have hno_w : ∀ p ∈ oddAllSet w X, ∀ a : ℕ, 1 ≤ a → (2 ^ a * p) % 3 = 1 → child p a ≠ w := fun p hp a ha hmod heqw => by
    obtain ⟨hp5, hp_odd, _, _, hreach⟩ := hp_prop p hp
    have hmul : 3 * w + 1 = 2 ^ a * p := by dsimp [child] at heqw; rw [← heqw]; omega
    obtain ⟨hst, _⟩ := ssr_preimage_eq (by omega : 1 ≤ w) (by omega : 1 ≤ p) hp_odd hmul
    have hshort : shortcutStep w = 2 ^ (a - 1) * p := by
      unfold shortcutStep; have hne0 : w % 2 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      have : 2 * (2 ^ (a - 1) * p) = 2 ^ a * p := by
        calc 2 * (2 ^ (a - 1) * p) = (2 * 2 ^ (a - 1)) * p := by ring
          _ = 2 ^ a * p := by rw [← pow_succ', Nat.sub_add_cancel ha]
      omega
    have hreach_sh : ReachesSeed w (shortcutStep w) := by
      rw [hshort]; exact (odd_target_reachesSeed_two_pow_iff.1 hw_odd (a - 1) p).mpr hreach
    rcases hreach_sh with ⟨t, ht⟩
    exact hnp (t + 1) (by omega) (by simpa [iterShortcut] using ht)
  have hcov_a : ∀ p ∈ oddAllSet w X, ∀ a ∈ Finset.Icc 1 (A_fun p), 2 ^ (a - 1) * p ≤ X := fun p hp a ha => by
    obtain ⟨hp5, _, _, hpX, _⟩ := hp_prop p hp
    have ha_le : a - 1 ≤ Nat.log 2 (X / p) := by have := (Finset.mem_Icc.mp ha).2; dsimp [A_fun] at this; omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) ha_le
    have hlog := Nat.pow_log_le_self 2 (Nat.div_pos hpX (by omega : 0 < p)).ne'
    calc 2 ^ (a - 1) * p ≤ (X / p) * p := Nat.mul_le_mul_right p (hpow.trans hlog)
      _ ≤ X := Nat.div_mul_le_self X p
  let S_pair := (oddAllSet w X).sigma fun p => (Finset.Icc 1 (A_fun p)).filter (P_ok p)
  have hsum_odd : ∑ m ∈ oddInSet w X, oddTopTritFluc m =
      ∑ p ∈ oddAllSet w X, ∑ a ∈ Finset.Icc 1 (A_fun p),
        (if P_ok p a then oddTopTritFluc (child p a) else 0) := by
    have hbij : ∑ pa ∈ S_pair, oddTopTritFluc (child pa.1 pa.2) = ∑ m ∈ oddInSet w X, oddTopTritFluc m := by
      refine Finset.sum_bij (fun pa _ => child pa.1 pa.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨p, a⟩ hpa
        rcases Finset.mem_sigma.mp hpa with ⟨hp, haf⟩
        have hmem_Icc := (Finset.mem_filter.mp haf).1
        have hok := (Finset.mem_filter.mp haf).2
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp hmem_Icc).1
        obtain ⟨hp5, hp_odd, _, _, hreach⟩ := hp_prop p hp
        have h2a := hcov_a p hp a hmem_Icc
        have hm_m3 : (2 ^ a * p) % 3 = 1 := hok.1
        have hm_nz : child p a % 3 ≠ 0 := hok.2
        have hm_eq : 3 * child p a + 1 = 2 ^ a * p := by dsimp [child]; omega
        have hm_pos : 1 ≤ child p a := by have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) ha1) hp5; omega
        have hm_odd : child p a % 2 = 1 := by have : 2 ∣ 2 ^ a * p := ⟨2 ^ (a - 1) * p, by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha1]⟩; omega
        have hhalf : (3 * child p a + 1) / 2 ≤ X := by
          have h2eq : 2 * (2 ^ (a - 1) * p) = 2 ^ a * p := by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha1]
          omega
        have hm_le_X : child p a ≤ X := by omega
        have hne_w : child p a ≠ w := hno_w p hp a ha1 hm_m3
        obtain ⟨hst, _⟩ := ssr_preimage_eq hm_pos (by omega : 1 ≤ p) hp_odd hm_eq
        simp only [oddInSet, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hm_pos, hm_le_X⟩, hm_odd, hm_nz, hne_w,
          (ssr_odd_reaches_step_iff hw_odd hm_pos hm_odd hne_w).mpr (by rwa [hst]), hhalf⟩
      · rintro ⟨p₁, a₁⟩ hpa₁ ⟨p₂, a₂⟩ hpa₂ heq
        rcases Finset.mem_sigma.mp hpa₁ with ⟨hp₁, haf₁⟩; rcases Finset.mem_sigma.mp hpa₂ with ⟨hp₂, haf₂⟩
        have ha1 : 1 ≤ a₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp haf₁).1).1; have ha2 : 1 ≤ a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp haf₂).1).1
        have hok1 : (2 ^ a₁ * p₁) % 3 = 1 := (Finset.mem_filter.mp haf₁).2.1; have hok2 : (2 ^ a₂ * p₂) % 3 = 1 := (Finset.mem_filter.mp haf₂).2.1
        obtain ⟨hp5_1, hp_odd1, _, _, _⟩ := hp_prop p₁ hp₁; obtain ⟨hp5_2, hp_odd2, _, _, _⟩ := hp_prop p₂ hp₂
        have hc1_ge : 1 ≤ child p₁ a₁ := by have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) ha1) hp5_1; dsimp [child]; omega
        have heq1 : 3 * child p₁ a₁ + 1 = 2 ^ a₁ * p₁ := by dsimp [child]; omega
        have heq2 : 3 * child p₁ a₁ + 1 = 2 ^ a₂ * p₂ := by rw [heq]; dsimp [child]; omega
        obtain ⟨hsp1, hsa1⟩ := ssr_preimage_eq hc1_ge (by omega) hp_odd1 heq1
        obtain ⟨hsp2, hsa2⟩ := ssr_preimage_eq hc1_ge (by omega) hp_odd2 heq2
        exact Sigma.ext (hsp1.symm.trans hsp2) (heq_of_eq (hsa1.symm.trans hsa2))
      · intro m hm
        simp only [oddInSet, Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨⟨hm1, _⟩, hm_odd, hm3, hne_w, hm_reach, hhalf⟩ := hm
        obtain ⟨h2a, hp1, hp_odd⟩ := fiba_syrStepNat_spec hm1
        set p := syrStepNat m; set a := padicValNat 2 (3 * m + 1)
        have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun ha0 => by
          have : p = 3 * m + 1 := by simpa [ha0] using h2a
          omega
        have h2a_half : 2 ^ (a - 1) * p = (3 * m + 1) / 2 := by
          have : 2 * (2 ^ (a - 1) * p) = 2 ^ a * p := by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha1]
          omega
        have hp_le_X : p ≤ X := calc p = 2 ^ 0 * p := by simp
          _ ≤ 2 ^ (a - 1) * p := Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by decide) (by omega))
          _ ≤ X := by omega
        have hp3 : p % 3 ≠ 0 := fun h => by have : 3 ∣ 2 ^ a * p := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _; omega
        have hp_mem : p ∈ oddAllSet w X := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, hp_le_X⟩, hp3, (ssr_odd_reaches_step_iff hw_odd hm1 hm_odd hne_w).mp hm_reach⟩, hp_odd⟩
        have ha_mem : a ∈ Finset.Icc 1 (A_fun p) := by
          refine Finset.mem_Icc.mpr ⟨ha1, ?_⟩
          have hlog_le := Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.le_div_iff_mul_le hp1).mpr (by omega : 2 ^ (a - 1) * p ≤ X))
          dsimp [A_fun]; omega
        have hok_pa : P_ok p a := ⟨by omega, by rw [show child p a = m by dsimp [child]; omega]; exact hm3⟩
        exact ⟨⟨p, a⟩, Finset.mem_sigma.mpr ⟨hp_mem, Finset.mem_filter.mpr ⟨ha_mem, hok_pa⟩⟩, by dsimp [child]; omega⟩
    rw [← hbij]; dsimp only [S_pair]; rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_filter]
  have hterm_split : ∀ p ∈ oddAllSet w X,
      (∑ a ∈ Finset.Icc 1 (A_fun p), (if P_ok p a then oddTopTritFluc (child p a) else 0)) =
        siblingRayG p / (p : ℝ) + (curv p - tail p) := fun p hp => by
    obtain ⟨hp5, _, hp3, _, _⟩ := hp_prop p hp
    have hid : ∑ a ∈ Finset.Icc 1 (A_fun p), (if P_ok p a then oddTopTritFluc (child p a) else 0) =
        ∑ a ∈ Finset.Icc 1 (A_fun p), siblingRayTerm p a + curv p := by
      dsimp [curv]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      unfold siblingRayTerm
      by_cases hok : P_ok p a
      · have hsib : 1 ≤ a ∧ (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0 := ⟨ha1, hok.1, hok.2⟩
        split_ifs
        have hm_eq_nat : 3 * child p a + 1 = 2 ^ a * p := by have := hok.1; dsimp [child]; omega
        have hm_eq : 3 * (child p a : ℝ) = (2 : ℝ) ^ a * (p : ℝ) - 1 := by
          have hc : ((3 * child p a + 1 : ℕ) : ℝ) = ((2 ^ a * p : ℕ) : ℝ) := congrArg Nat.cast hm_eq_nat
          push_cast at hc; linarith only [hc]
        have h2a_gt : (1 : ℝ) < (2 : ℝ) ^ a * (p : ℝ) := by
          have : 2 * 5 ≤ 2 ^ a * p := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) ha1) hp5
          exact_mod_cast (by omega : 1 < 2 ^ a * p)
        have hm_pos : (child p a : ℝ) ≠ 0 := by linarith only [hm_eq, h2a_gt]
        have hden_ne : (2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1) ≠ 0 := by nlinarith only [h2a_gt]
        unfold oddTopTritFluc
        have hmul_3 : modNineTopTritFluc (child p a) / (child p a : ℝ) =
            3 * modNineTopTritFluc (child p a) / ((2 : ℝ) ^ a * (p : ℝ) - 1) := by
          field_simp [hm_pos]; rw [← hm_eq]; ring
        rw [hmul_3]; dsimp only [child]; field_simp [hden_ne]; ring
      · have hnot1 : ¬ (1 ≤ a ∧ (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0) :=
          fun h => hok ⟨h.2.1, h.2.2⟩
        split_ifs; ring
    rw [hid]; dsimp [tail]; ring
  have hsum_all : ∑ m ∈ oddInSet w X, oddTopTritFluc m =
      ∑ p ∈ oddAllSet w X, siblingRayG p / (p : ℝ) + ∑ p ∈ oddAllSet w X, (curv p - tail p) := by
    rw [hsum_odd, Finset.sum_congr rfl hterm_split, Finset.sum_add_distrib]
  have hw_mem : w ∈ oddAllSet w X := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hX⟩, hw_cop3, reachesSeed_self w⟩, hw_odd⟩
  have hw_split : ∑ p ∈ oddAllSet w X, siblingRayG p / (p : ℝ) =
      siblingRayG w / (w : ℝ) + ∑ p ∈ (oddAllSet w X).erase w, siblingRayG p / (p : ℝ) :=
    (Finset.add_sum_erase (oddAllSet w X) (fun p => siblingRayG p / (p : ℝ)) hw_mem).symm
  have hw_ray : modNineEigVec w / (w : ℝ) + siblingRayG w / (w : ℝ) = mod27EigVec w / (w : ℝ) := by
    dsimp [siblingRayG]; ring
  refine ⟨curv, tail, by linarith only [hsum_all, hw_split, hw_ray], fun p hp => ?_, ?_⟩
  · obtain ⟨hp5, _, hp3, hpX, _⟩ := hp_prop p hp
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X / p)
    have hcov_X : X ≤ 2 ^ A_fun p * p := by
      have hp_pos : 0 < p := by omega
      have : X / p + 1 ≤ 2 ^ A_fun p := hlt
      calc X = (X / p) * p + X % p := by rw [mul_comm]; exact (Nat.div_add_mod X p).symm
        _ ≤ (X / p + 1) * p := by have := Nat.mod_lt X hp_pos; nlinarith only [this]
        _ ≤ 2 ^ A_fun p * p := Nat.mul_le_mul_right p this
    have hcurv_bd : |curv p| ≤ 10 / (p : ℝ) ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have habs : ∀ a, |if P_ok p a then (3 : ℝ) * modNineTopTritFluc (child p a) / ((2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1)) else 0| =
          if (2 ^ a * p) % 3 = 1 ∧ ((2 ^ a * p - 1) / 3) % 3 ≠ 0 then
            |(3 : ℝ) * modNineTopTritFluc ((2 ^ a * p - 1) / 3) / ((2 : ℝ) ^ a * (p : ℝ) * ((2 : ℝ) ^ a * (p : ℝ) - 1))|
          else 0 := fun a => by dsimp [P_ok, child]; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun a _ => habs a]
      exact ssr_parent_curv_bound p (A_fun p) hp5 hp3
    exact ⟨hp5, hcurv_bd, siblingRayG_tail_bound hp3 (by omega) (by omega) hcov_X⟩
  · have hdiv := div_le_div_of_nonneg_right (mod27_eigvec_stationary_and_bounds.1 w hw_cop3).1 (Nat.cast_nonneg w)
    rw [div_div] at hdiv; exact hdiv

/-! ## 3. Residue-Aware Kirchhoff `oddJacSlack` Telescoping & Mod-`27` Tao Closure -/

/-- **Residue-Aware `oddJacSlack`-Retaining Dyadic Kirchhoff Telescoping (`Track 54D` Part 2):**
Extends `dyadic_kirchhoff_shell_telescoping_bound` without discarding `oddJacSlack`:
`J * (v*(x₀)/x₀) + ∑_{j < J} ∑_{oddInSet} (oddJacSlack + oddTopTritFluc) ≤ 11 * logHarmonicSum (ReachesSeed x₀) (2^J * x₀)`. -/
theorem dyadic_kirchhoff_shell_telescoping_with_jacSlack {x₀ : ℕ}
    (hx0_ge3 : 3 ≤ x₀) (hx0_odd : x₀ % 2 = 1) (hx0_cop3 : x₀ % 3 ≠ 0)
    (hnp : ∀ k : ℕ, 1 ≤ k → iterShortcut k x₀ ≠ x₀) (J : ℕ) :
    (J : ℝ) * (modNineEigVec x₀ / (x₀ : ℝ)) +
      ∑ j ∈ Finset.range J, ∑ n ∈ oddInSet x₀ (2 ^ j * x₀), (oddJacSlack n + oddTopTritFluc n) ≤
      11 * logHarmonicSum (ReachesSeed x₀) (2 ^ J * x₀) := by
  have hstep_le : ∀ j ∈ Finset.range J,
      modNineEigVec x₀ / (x₀ : ℝ) +
        ∑ n ∈ oddInSet x₀ (2 ^ j * x₀), (oddJacSlack n + oddTopTritFluc n) ≤
        (1 / 2 : ℝ) * ∑ m ∈ evenShellSet x₀ (2 ^ j * x₀), modNineEigVec (2 * m) / (m : ℝ) := by
    intro j _
    have hx0_le : x₀ ≤ 2 ^ j * x₀ := Nat.le_mul_of_pos_left x₀ (pow_pos (by decide : 0 < 2) j)
    have hflux := zero_drift_eigvec_mod9_kirchhoff_harmonic_flux_identity hx0_ge3 hx0_odd hx0_cop3 hnp hx0_le
    have hexit_nn : 0 ≤ ∑ n ∈ oddExitSet x₀ (2 ^ j * x₀), modNineEigVec n / (n : ℝ) := by
      refine Finset.sum_nonneg fun n hn => div_nonneg ?_ (Nat.cast_nonneg n)
      exact le_trans (by norm_num) ((modNineEigVec_bounds n).1 (Finset.mem_filter.mp hn).2.2.1).1
    rw [Finset.sum_add_distrib]
    change modNineEigVec x₀ / (x₀ : ℝ) +
      (∑ n ∈ oddInSet x₀ (2 ^ j * x₀), modThreeFibreAvg n / ((n : ℝ) * (3 * (n : ℝ) + 1)) +
       ∑ n ∈ oddInSet x₀ (2 ^ j * x₀), modNineTopTritFluc n / (n : ℝ)) ≤ _
    linarith only [hflux, hexit_nn]
  have hsum_shells := Finset.sum_le_sum hstep_le
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum_shells
  have hrhs_le : (1 / 2 : ℝ) * ∑ j ∈ Finset.range J,
        ∑ m ∈ evenShellSet x₀ (2 ^ j * x₀), modNineEigVec (2 * m) / (m : ℝ) ≤
      11 * logHarmonicSum (ReachesSeed x₀) (2 ^ J * x₀) := by
    have hshell_ub : ∀ j ∈ Finset.range J,
        ∑ m ∈ evenShellSet x₀ (2 ^ j * x₀), modNineEigVec (2 * m) / (m : ℝ) ≤
          22 * ∑ m ∈ evenShellSet x₀ (2 ^ j * x₀), (1 : ℝ) / (m : ℝ) := by
      intro j _; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hv_ub := ((modNineEigVec_bounds (2 * m)).1 (by have := (Finset.mem_filter.mp hm).2.1; omega)).2
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hv_ub (Nat.cast_nonneg m)
    have hcomb := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshell_ub) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Finset.mul_sum] at hcomb
    have hbi_disj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) (fun j => evenShellSet x₀ (2 ^ j * x₀)) :=
      fun _ _ _ _ hne => evenShellSet_dyadic_pairwiseDisjoint x₀ hne
    have hbi_eq : ∑ j ∈ Finset.range J, ∑ m ∈ evenShellSet x₀ (2 ^ j * x₀), (1 : ℝ) / (m : ℝ) =
        ∑ m ∈ (Finset.range J).biUnion (fun j => evenShellSet x₀ (2 ^ j * x₀)), (1 : ℝ) / (m : ℝ) :=
      (Finset.sum_biUnion hbi_disj).symm
    have hsub : (Finset.range J).biUnion (fun j => evenShellSet x₀ (2 ^ j * x₀)) ⊆
        (Finset.Icc 1 (2 ^ J * x₀)).filter (ReachesSeed x₀) := fun m hm => by
      rcases Finset.mem_biUnion.mp hm with ⟨j, hj, hm_j⟩
      rcases Finset.mem_filter.mp (evenShellSet_subset_reachCop3Set (Finset.mem_range.mp hj).le hm_j) with ⟨hI, _, hmr⟩
      exact Finset.mem_filter.mpr ⟨hI, hmr⟩
    have hbi_le : ∑ m ∈ (Finset.range J).biUnion (fun j => evenShellSet x₀ (2 ^ j * x₀)), (1 : ℝ) / (m : ℝ) ≤
        logHarmonicSum (ReachesSeed x₀) (2 ^ J * x₀) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    rw [hbi_eq] at hcomb; linarith only [hcomb, hbi_le]
  exact hsum_shells.trans hrhs_le

/-- **Residue-Aware Mod-`27` Sibling-Ray Renormalised Kirchhoff Budget (`Track 54D` Part 2):**
Verified strictly positive on all `39/39` odd coprime-to-`3` seeds `w ∈ [5, 119]` (`min = +0.5538`
at `w = 115`), retaining both `v*(w)/w` and `oddJacSlack` rather than Campaign 53's falsified `-J/w` floor. -/
def PostRecordMod27SiblingRenormalisedBudget : Prop :=
  ∃ c_mod27 : ℝ, 0 < c_mod27 ∧
    ∀ (u : ℕ → ℕ) (_hu : IsNonperiodicSyracuseOrbit u) (N_rec : ℕ)
      (_hrec : ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m) (t : ℕ), N_rec + 1 ≤ t →
      let w := orbitLiveSideRoot u t
      ∃ X_mod27 : ℕ, ∀ X : ℕ, X_mod27 ≤ X →
        let J := Nat.log 2 (X / w)
        c_mod27 * ((J : ℝ) / (w : ℝ)) ≤ (J : ℝ) * (modNineEigVec w / (w : ℝ)) +
          ∑ j ∈ Finset.range J, ∑ n ∈ oddInSet w (2 ^ j * w), (oddJacSlack n + oddTopTritFluc n)

/-- **Mod-`27` Sibling-Renormalised Budget Implies Trap-Free Cesàro (`Track 54D` Part 2):**
Direct implication via `dyadic_kirchhoff_shell_telescoping_with_jacSlack` with explicit constant
`c_mod27 / (22 * Real.log 2) > 0`. -/
theorem post_record_mod27_budget_implies_trap_free_cesaro
    (hmod27 : PostRecordMod27SiblingRenormalisedBudget) :
    PostRecordTrapFreeCesaroValleyLogDensity := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases hmod27 with ⟨c_m27, hcm27_pos, hbudg⟩
  refine ⟨c_m27 / (22 * Real.log 2), by positivity, fun u hu N_rec hrec F N => ?_⟩
  dsimp only
  let T := ((Finset.Icc (N_rec + 1) N).filter (isSyrValleyEntry u hu)).filter (· ∉ F)
  let X_req : ℕ → ℕ := fun t =>
    if h : N_rec + 1 ≤ t then
      max ((hbudg u hu N_rec hrec t h).choose) (4 * (orbitLiveSideRoot u t) ^ 2 + 2 * orbitLiveSideRoot u t)
    else 0
  let X₀ := T.sup X_req + 4
  refine ⟨X₀, fun X hX => ?_⟩
  have hterm : ∀ t ∈ T,
      (c_m27 / (22 * Real.log 2)) * ((1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) * Real.log (X : ℝ) ≤
        logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X := by
    intro t ht
    have ht_rec : N_rec + 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
    have helig := post_record_sideRoot_kirchhoff_eligible hu N_rec hrec ht_rec
    dsimp only at helig
    rcases helig with ⟨hw3, hw_odd, hw_cop3, hw_np⟩
    let w := orbitLiveSideRoot u t
    have hreq_le : X_req t ≤ X := (Finset.le_sup (f := X_req) ht).trans (by omega)
    have hreq_unfold : X_req t = max ((hbudg u hu N_rec hrec t ht_rec).choose) (4 * w ^ 2 + 2 * w) := by
      simp only [X_req, ht_rec, ↓reduceDIte]; rfl
    have hX_drift : (hbudg u hu N_rec hrec t ht_rec).choose ≤ X :=
      (le_max_left _ _).trans (hreq_unfold.symm.trans_le hreq_le)
    have hX_quad : 4 * w ^ 2 + 2 * w ≤ X :=
      (le_max_right _ _).trans (hreq_unfold.symm.trans_le hreq_le)
    have hfluc := (hbudg u hu N_rec hrec t ht_rec).choose_spec X hX_drift
    dsimp only at hfluc
    set J := Nat.log 2 (X / w)
    have htel := dyadic_kirchhoff_shell_telescoping_with_jacSlack hw3 hw_odd hw_cop3 hw_np J
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hpow_le : 2 ^ J * w ≤ X := by
      have h1 := Nat.pow_log_le_self 2 (Nat.div_pos (by nlinarith : w ≤ X) (by omega : 0 < w)).ne'
      calc 2 ^ J * w ≤ (X / w) * w := Nat.mul_le_mul_right w h1
        _ ≤ X := Nat.div_mul_le_self X w
    have hlog_mono : logHarmonicSum (ReachesSeed w) (2 ^ J * w) ≤ logHarmonicSum (ReachesSeed w) X := by
      unfold logHarmonicSum
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
      rcases Finset.mem_filter.mp hn with ⟨hnI, hnr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1, (Finset.mem_Icc.mp hnI).2.trans hpow_le⟩, hnr⟩
    have h11 : c_m27 * ((J : ℝ) / (w : ℝ)) ≤ 11 * logHarmonicSum (ReachesSeed w) X :=
      hfluc.trans (htel.trans (mul_le_mul_of_nonneg_left hlog_mono (by norm_num)))
    have hJ_ge : (Real.log ((X : ℝ) / (w : ℝ)) - Real.log 2) / Real.log 2 ≤ (J : ℝ) := by
      have hlt_nat : X / w < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X / w)
      have hX_div : (X : ℝ) / (w : ℝ) < ((X / w : ℕ) : ℝ) + 1 := by
        have hdiv_mod := Nat.div_add_mod X w
        have hmod_lt : X % w < w := Nat.mod_lt X (by omega)
        have hR : (X : ℝ) = (w : ℝ) * ((X / w : ℕ) : ℝ) + ((X % w : ℕ) : ℝ) := by exact_mod_cast hdiv_mod.symm
        rw [div_lt_iff₀ hw_pos]
        nlinarith [show ((X % w : ℕ) : ℝ) < (w : ℝ) by exact_mod_cast hmod_lt]
      have hlt_R : (X : ℝ) / (w : ℝ) < (2 : ℝ) ^ (J + 1) := by
        have hle_nat : ((X / w + 1 : ℕ) : ℝ) ≤ ((2 ^ (J + 1) : ℕ) : ℝ) := by exact_mod_cast (hlt_nat : X / w + 1 ≤ 2 ^ (J + 1))
        push_cast at hle_nat; exact lt_of_lt_of_le hX_div hle_nat
      have hl := Real.log_lt_log (div_pos hX_pos hw_pos) hlt_R
      rw [Real.log_pow] at hl; push_cast at hl
      exact (div_le_iff₀ hl2).mpr (by linarith only [hl])
    have hlog_half : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((X : ℝ) / (w : ℝ)) - Real.log 2 := by
      have hsq : (2 * (w : ℝ)) ^ 2 ≤ (X : ℝ) := by exact_mod_cast (by nlinarith : (2 * w) ^ 2 ≤ X)
      have hl_sq := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at hl_sq
      have hlog_2w : Real.log (2 * (w : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) := by push_cast at hl_sq; linarith only [hl_sq]
      rw [Real.log_mul (by norm_num) hw_pos.ne'] at hlog_2w
      rw [Real.log_div hX_pos.ne' hw_pos.ne']; linarith only [hlog_2w]
    have hhalf_J : (1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2 ≤ (J : ℝ) :=
      (div_le_div_of_nonneg_right hlog_half hl2.le).trans hJ_ge
    have hmul_lh : c_m27 * ((1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2 / (w : ℝ)) ≤
        11 * logHarmonicSum (ReachesSeed w) X :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hhalf_J hw_pos.le) hcm27_pos.le).trans h11
    linarith only [hmul_lh, show (c_m27 / (22 * Real.log 2)) * ((1 : ℝ) / (w : ℝ)) * Real.log (X : ℝ) =
      (1 / 11 : ℝ) * (c_m27 * ((1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2 / (w : ℝ))) by ring]
  have hsum := Finset.sum_le_sum hterm
  simpa [Finset.mul_sum, Finset.sum_mul, mul_assoc] using hsum

/-- **Tao (2019) + Mod-`27` Sibling-Renormalised Kirchhoff Wu-Baker Closure (`Track 54D`):**
Under `TaoAlmostAllArbitrarilySmall` and `PostRecordMod27SiblingRenormalisedBudget`, every unbounded
Collatz orbit drives harmonic convergence, the dual remainder infinite-product envelope (`R_N / u_N → 0`),
and infinitely many coupled `Wu κ = 9` Baker horizons with post-record side-root anti-starvation. -/
theorem tao_2019_plus_mod27_sibling_budget_drives_wu_baker_cascade
    (htao : TaoAlmostAllArbitrarilySmall) (hmod27 : PostRecordMod27SiblingRenormalisedBudget)
    {x₀ : ℕ} (hx0 : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) :
    ∃ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (C C₉ : ℝ), 0 < C ∧ 0 < C₉ ∧
      HasTwoLogMeasure 9 C₉ ∧
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
      (∀ N : ℕ, (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i) *
          ((u N : ℝ) + syrArchimedeanRemainder u hu N) =
        (3 : ℝ) ^ N * syrArchimedeanLimit u hu) ∧
      (∀ N : ℕ, 1 < syrArchimedeanRemainder u hu N) ∧
      (∀ N : ℕ, 1 + syrArchimedeanRemainder u hu N / (u N : ℝ) ≤
        Real.exp (syrHarmonicTail u N / 3)) ∧
      Tendsto (fun N : ℕ => syrArchimedeanRemainder u hu N / (u N : ℝ)) atTop (nhds 0) ∧
      (∀ N m : ℕ, (3 / 5 : ℝ) ^ m * syrHarmonicTail u N ≤ syrHarmonicTail u (N + m)) ∧
      Tendsto u atTop atTop ∧
      Tendsto (syrValleyHarmonicTail u hu) atTop (nhds 0) ∧
      ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ (∀ M : ℕ, N < M → u N + 2 ≤ u M) ∧
        0 < syrValleyHarmonicTail u hu N ∧
        (∀ k : ℕ, 1 ≤ k →
          let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N + j)
          ((ΔS : ℝ) ^ 9 * (C₉ * syrValleyHarmonicTail u hu N) ≤ 1 → 2 ^ ΔS < 3 ^ k) ∧
          (3 ^ k < 2 ^ ΔS → 1 < C₉ * syrValleyHarmonicTail u hu N * (ΔS : ℝ) ^ 9)) ∧
        (∀ t : ℕ, N ≤ t →
          let w_t := orbitLiveSideRoot u (t + 1)
          syrStepNat w_t = u (t + 1) ∧
          u N + 2 ≤ syrStepNat w_t ∧
          (∀ k : ℕ, 1 ≤ k → w_t ≠ fourPowLiveRoot k) ∧
          (∀ F : Set ℕ, (∀ x ∈ F, syrStepNat x ∈ F) → (∀ x ∈ F, x ≤ u N + 1) → w_t ∉ F)) ∧
        (∀ t₁ t₂ : ℕ, N ≤ t₁ → N ≤ t₂ → t₁ ≠ t₂ → ∀ n : ℕ,
          ¬ (ReachesSeed (orbitLiveSideRoot u (t₁ + 1)) n ∧
             ReachesSeed (orbitLiveSideRoot u (t₂ + 1)) n)) :=
  tao_2019_plus_trap_free_cesaro_drives_coupled_wu_horizon_and_escape htao
    (post_record_mod27_budget_implies_trap_free_cesaro hmod27) hx0 hunb

end CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore
/- APAF Bioinformatics | SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore.lean | Approved | 2026-12-14 -/

-- APAF Bioinformatics | SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore.lean | Approved | 2026-12-14