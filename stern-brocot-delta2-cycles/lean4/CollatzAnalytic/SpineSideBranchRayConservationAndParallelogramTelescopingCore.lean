/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdaptiveFloorDischargeOfDE0141AndHarmonicCascadeCore

/-!
# Spine-Side-Branch Ray Conservation, Full-Fan Disjointness, & Parallelogram Telescoping (`Track 61A`, `#433`)

Establishes the exact arithmetic conservation law and infinite-fan disjointness coupling the
`mod 3^k` resolvent eigenvector tower `towerEigVec k` along any non-periodic Syracuse orbit `u`:

1. **`isValidSideRay` & `full_fan_side_ray_disjoint_trees` (`0` premises):**
   Every off-spine preimage `(t, a)` (`1 ≤ t`, `a ≠ syrExp u hu (t - 1)`, `isValidSyrPreimageExp (u t) a`)
   yields an odd `3`-coprime non-periodic seed `w_{t,a} = (2^a u(t) - 1) / 3` whose backward trees
   `ReachesSeed w_{t,a}` are pairwise disjoint across **all** distinct pairs `(t, a) ≠ (t', a')`.
2. **`full_fan_exception_free_collatzMinBound_horizon` (`0` premises):**
   Past any strict tail record `2 * M + 2 < u N_rec`, at most `M` pairs `(t, a)` in `[N_rec + 1, ∞)`
   meet `{1, ..., M}`, giving a finite horizon `N_star ≥ N_rec` above which **every** full-fan side
   tree lies unconditionally inside `CollatzMinBound M`.
3. **`spine_side_branch_one_step_ray_conservation` & `spine_side_branch_parallelogram_telescoping` (`#433`):**
   Proves the exact 1-step flux identity
   `∑' a, sideRayFluxTerm u hu k t a = (v^(k+1)(u t)/u t - v^k(u(t-1))/u(t-1)) + v^k(u(t-1))/(u(t-1)(3 u(t-1)+1))`
   and telescopes interior nodes diagonally over `[N₁ + 1, N₂] × [1, D]` to the 4-edge parallelogram formula.
-/

namespace CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.UnconditionalTao2019DischargeAndTier3CCascadeCore
open CollatzAnalytic.AdaptiveFloorDischargeOfDE0141AndHarmonicCascadeCore

/-! ## 1. Full-Fan Side-Ray Arithmetic & Pairwise Tree Disjointness -/

/-- Off-spine valid `3`-coprime Syracuse preimage ray `(t, a)` above `u t`. -/
def isValidSideRay (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (t a : ℕ) : Prop :=
  isValidSyrPreimageExp (u t) a ∧ a ≠ syrExp u hu (t - 1)

/-- Normalised `k`-level side-branch ray flux term `3 / (3 w_{t,a} + 1) * v^k(w_{t,a})`. -/
noncomputable def sideRayFluxTerm (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u)
    (k t a : ℕ) : ℝ :=
  if isValidSideRay u hu t a then
    (3 / (3 * (syrPreimageChild (u t) a : ℝ) + 1)) *
      towerEigVec k (syrPreimageChild (u t) a)
  else 0

private lemma ssb_two_pow_mul_odd_eq {a b x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (heq : 2 ^ a * x = 2 ^ b * y) : x = y ∧ a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exfalso
    rw [show 2 ^ b = 2 ^ a * 2 ^ (b - a) by rw [← pow_add, Nat.add_sub_cancel' hab.le], mul_assoc] at heq
    have hmul := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) a) heq
    rcases (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ (b - a)) with ⟨m, hm⟩
    rw [hm, mul_assoc] at hmul; omega
  · exact ⟨Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) a) heq, rfl⟩
  · exfalso
    rw [show 2 ^ a = 2 ^ b * 2 ^ (a - b) by rw [← pow_add, Nat.add_sub_cancel' hba.le], mul_assoc] at heq
    have hmul := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) b) heq
    rcases (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ (a - b)) with ⟨m, hm⟩
    rw [hm, mul_assoc] at hmul; omega

private lemma ssb_iter_pow2_mul (y k : ℕ) :
    ∀ j : ℕ, j ≤ k → iterShortcut j (2 ^ k * y) = 2 ^ (k - j) * y
  | 0, _ => by simp [iterShortcut]
  | j + 1, hj => by
      rw [iterShortcut_succ_right, ssb_iter_pow2_mul y k j (by omega)]
      have hpos : 0 < k - j := by omega
      have hev : (2 ^ (k - j) * y) % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) y)
      unfold shortcutStep; simp only [hev, ↓reduceIte]
      rw [show 2 ^ (k - j) = 2 ^ (k - (j + 1)) * 2 by
        rw [← pow_succ, show k - (j + 1) + 1 = k - j by omega], mul_right_comm,
        Nat.mul_div_cancel _ (by decide)]

private lemma ssb_orbit_step_iter {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) :
    ∃ a : ℕ, 1 ≤ a ∧ shortcutStep (u t) = 2 ^ (a - 1) * u (t + 1) ∧ iterShortcut a (u t) = u (t + 1) := by
  rcases hu.2.2 t with ⟨a, ha1, ha_eq⟩
  have hodd := (hu.1 t).2
  have hsc : shortcutStep (u t) = 2 ^ (a - 1) * u (t + 1) := by
    unfold shortcutStep; simp only [show u t % 2 ≠ 0 by omega, ↓reduceIte]
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha1]
    rw [← ha_eq, hpow, mul_assoc, Nat.mul_div_right _ (by decide)]
  have hiter : iterShortcut a (u t) = u (t + 1) := by
    rw [show a = 1 + (a - 1) by omega, iterShortcut_add]
    change iterShortcut (a - 1) (shortcutStep (u t)) = u (t + 1)
    rw [hsc]
    simpa [Nat.sub_self, pow_zero, one_mul] using ssb_iter_pow2_mul (u (t + 1)) (a - 1) (a - 1) le_rfl
  exact ⟨a, ha1, hsc, hiter⟩

lemma ssb_orbit_forward_form {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ∀ s t : ℕ, ∃ e k : ℕ, iterShortcut s (u t) = 2 ^ e * u (t + k)
  | 0, t => ⟨0, 0, by simp [iterShortcut]⟩
  | s + 1, t => by
      rcases ssb_orbit_forward_form hu s t with ⟨e, k, hform⟩
      rw [iterShortcut_succ_right, hform]
      rcases e with _ | e
      · rw [pow_zero, one_mul]
        rcases ssb_orbit_step_iter hu (t + k) with ⟨a, _, hsc, _⟩
        exact ⟨a - 1, k + 1, by rw [hsc, show t + (k + 1) = (t + k) + 1 by omega]⟩
      · refine ⟨e, k, ?_⟩
        unfold shortcutStep
        have hev : (2 ^ (e + 1) * u (t + k)) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
        simp only [hev, ↓reduceIte]; rw [pow_succ', mul_assoc]; omega

lemma ssb_orbit_forward_pos {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ∀ s t : ℕ, 1 ≤ s → ∃ e k : ℕ, 1 ≤ k ∧ iterShortcut s (u t) = 2 ^ e * u (t + k)
  | 0, _, h => by omega
  | 1, t, _ => by
      rcases ssb_orbit_step_iter hu t with ⟨a, _, hsc, _⟩
      exact ⟨a - 1, 1, le_rfl, by simpa [iterShortcut] using hsc⟩
  | s + 2, t, _ => by
      rcases ssb_orbit_forward_pos hu (s + 1) t (by omega) with ⟨e, k, hk1, hform⟩
      rw [iterShortcut_succ_right, hform]
      rcases e with _ | e
      · rw [pow_zero, one_mul]
        rcases ssb_orbit_step_iter hu (t + k) with ⟨a, _, hsc, _⟩
        exact ⟨a - 1, k + 1, by omega, by rw [hsc, show t + (k + 1) = (t + k) + 1 by omega]⟩
      · refine ⟨e, k, hk1, ?_⟩
        unfold shortcutStep
        have hev : (2 ^ (e + 1) * u (t + k)) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
        simp only [hev, ↓reduceIte]; rw [pow_succ', mul_assoc]; omega

lemma ssb_orbit_coprime_three {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {t : ℕ} (ht : 1 ≤ t) : u t % 3 ≠ 0 := by
  obtain ⟨_, hstep⟩ := syrExp_spec hu (t - 1)
  rw [show t - 1 + 1 = t by omega] at hstep
  intro h3
  have hm : (2 ^ syrExp u hu (t - 1) * u t) % 3 = 0 := by rw [Nat.mul_mod, h3, mul_zero, Nat.zero_mod]
  rw [hstep] at hm; omega

private lemma ssb_preimage_props {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {t a : ℕ} (ht : 1 ≤ t) (hval : isValidSyrPreimageExp (u t) a) :
    let w := syrPreimageChild (u t) a
    1 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧ 3 * w + 1 = 2 ^ a * u t ∧
    shortcutStep w = 2 ^ (a - 1) * u t ∧ iterShortcut a w = u t ∧
    (∀ d : ℕ, d ≤ a → iterShortcut d w = if d = 0 then w else 2 ^ (a - d) * u t) ∧
    (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) ∧
    (5 ≤ u t → 5 ≤ w) := by
  intro w
  rcases hval with ⟨ha1, hm3, hc3⟩
  have hu3 := ssb_orbit_coprime_three hu ht
  have hut_ge3 : 3 ≤ u t := nonperiodic_syracuse_ge_three hu t
  have hu_odd := (hu.1 t).2
  have h2a_ge2 : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
  have h2a_ev : 2 ^ a % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
  have hdiv3 : 3 ∣ 2 ^ a * u t - 1 := by omega
  have hw_eq : 3 * w + 1 = 2 ^ a * u t := by
    dsimp [w, syrPreimageChild]
    have hmul3 := Nat.mul_div_cancel' hdiv3
    have hpos : 1 ≤ 2 ^ a * u t := Nat.mul_pos (by positivity) (by omega)
    omega
  have hw1 : 1 ≤ w := by
    have hge6 : 6 ≤ 2 ^ a * u t := by nlinarith only [h2a_ge2, hut_ge3]
    omega
  have h2au_ev : (2 ^ a * u t) % 2 = 0 := by rw [Nat.mul_mod, h2a_ev, zero_mul, Nat.zero_mod]
  have hw_odd : w % 2 = 1 := by omega
  have hw3 : w % 3 ≠ 0 := by dsimp [w, syrPreimageChild] at hc3 ⊢; exact hc3
  have hsc : shortcutStep w = 2 ^ (a - 1) * u t := by
    unfold shortcutStep; simp only [show w % 2 ≠ 0 by omega, ↓reduceIte]
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha1]
    rw [hpow, mul_assoc] at hw_eq; omega
  have hd_le : ∀ d : ℕ, d ≤ a → iterShortcut d w = if d = 0 then w else 2 ^ (a - d) * u t := by
    intro d hd
    cases d with
    | zero => simp [iterShortcut]
    | succ d' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [show d' + 1 = 1 + d' by omega, iterShortcut_add]
        have h1w : iterShortcut 1 w = shortcutStep w := rfl
        rw [h1w, hsc, ssb_iter_pow2_mul (u t) (a - 1) d' (by omega), show a - 1 - d' = a - (1 + d') by omega]
  have ha_iter : iterShortcut a w = u t := by
    have h := hd_le a le_rfl
    rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 (by omega)), Nat.sub_self, pow_zero, one_mul] at h
    exact h
  have hnonper : ∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w := by
    intro j hj heq
    by_cases hja : j ≤ a
    · rw [hd_le j hja, ite_eq_right_iff.mpr (fun h0 => absurd h0 (by omega))] at heq
      by_cases hj_eq : j = a
      · rw [hj_eq, Nat.sub_self, pow_zero, one_mul] at heq
        rw [← heq] at hw_eq
        by_cases h23 : 2 ^ a ≤ 3
        · nlinarith only [hw_eq, hut_ge3, h23]
        · have h24 : 4 ≤ 2 ^ a := by omega
          nlinarith only [hw_eq, hut_ge3, h24]
      · have hpos : 0 < a - j := by omega
        have hev : (2 ^ (a - j) * u t) % 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self 2 hpos.ne') _)
        omega
    · have hsplit : iterShortcut j w = iterShortcut (j - a) (u t) := by
        calc iterShortcut j w
            = iterShortcut (a + (j - a)) w := by rw [Nat.add_sub_cancel' (by omega)]
          _ = iterShortcut (j - a) (iterShortcut a w) := iterShortcut_add a (j - a) w
          _ = iterShortcut (j - a) (u t) := by rw [ha_iter]
      rw [hsplit] at heq
      rcases ssb_orbit_forward_form hu (j - a) t with ⟨e, k, hform⟩
      rw [hform] at heq
      have he0 : e = 0 := by
        by_contra hne
        have hev : (2 ^ e * u (t + k)) % 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self 2 hne) _)
        omega
      subst he0; rw [pow_zero, one_mul] at heq
      have hstep_k := (syrExp_spec hu (t + k)).2
      rw [heq] at hstep_k
      have heq_u := ssb_two_pow_mul_odd_eq (hu.1 t).2 (hu.1 (t + k + 1)).2 (hw_eq.symm.trans hstep_k.symm)
      have ht_eq := hu.2.1 heq_u.1
      omega
  have hw5 : 5 ≤ u t → 5 ≤ w := fun h5 => by
    have hmul : 2 * u t ≤ 2 ^ a * u t := Nat.mul_le_mul_right (u t) h2a_ge2
    omega
  exact ⟨hw1, hw_odd, hw3, hw_eq, hsc, ha_iter, hd_le, hnonper, hw5⟩

private lemma ssb_no_cross_reach {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {t₁ a₁ t₂ a₂ d : ℕ} (ht1 : 1 ≤ t₁) (ht2 : 1 ≤ t₂)
    (h1 : isValidSideRay u hu t₁ a₁) (h2 : isValidSideRay u hu t₂ a₂)
    (hne : (t₁, a₁) ≠ (t₂, a₂))
    (hreach : iterShortcut d (syrPreimageChild (u t₁) a₁) = syrPreimageChild (u t₂) a₂) : False := by
  have hp1 := ssb_preimage_props hu ht1 h1.1
  have hp2 := ssb_preimage_props hu ht2 h2.1
  rcases hp1 with ⟨_, hw1_odd, _, hw1_eq, _, ha1_iter, hd1, _, _⟩
  rcases hp2 with ⟨_, hw2_odd, _, hw2_eq, _, _, _, _, _⟩
  by_cases hd0 : d = 0
  · subst hd0; simp only [iterShortcut] at hreach
    rw [hreach] at hw1_eq
    have heq2 : 2 ^ a₁ * u t₁ = 2 ^ a₂ * u t₂ := hw1_eq.symm.trans hw2_eq
    have hpair := ssb_two_pow_mul_odd_eq (hu.1 t₁).2 (hu.1 t₂).2 heq2
    have ht_eq := hu.2.1 hpair.1
    exact hne (Prod.ext ht_eq hpair.2)
  · by_cases hda : d ≤ a₁
    · rw [hd1 d hda, ite_eq_right_iff.mpr (fun h0 => absurd h0 hd0)] at hreach
      by_cases hdeq : d = a₁
      · subst hdeq; rw [Nat.sub_self, pow_zero, one_mul] at hreach
        have hstep := (syrExp_spec hu t₁).2
        rw [hreach] at hstep
        have hpair := ssb_two_pow_mul_odd_eq (hu.1 t₂).2 (hu.1 (t₁ + 1)).2 (hw2_eq.symm.trans hstep.symm)
        have ht_eq := hu.2.1 hpair.1
        have hbad : a₂ = syrExp u hu (t₂ - 1) := by rw [ht_eq, Nat.add_sub_cancel]; exact hpair.2
        exact h2.2 hbad
      · have hpos : 0 < a₁ - d := by omega
        have hev : (2 ^ (a₁ - d) * u t₁) % 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self 2 hpos.ne') _)
        omega
    · have hsplit : iterShortcut d (syrPreimageChild (u t₁) a₁) = iterShortcut (d - a₁) (u t₁) := by
        calc iterShortcut d (syrPreimageChild (u t₁) a₁)
            = iterShortcut (a₁ + (d - a₁)) (syrPreimageChild (u t₁) a₁) := by rw [Nat.add_sub_cancel' (by omega)]
          _ = iterShortcut (d - a₁) (iterShortcut a₁ (syrPreimageChild (u t₁) a₁)) := iterShortcut_add a₁ (d - a₁) _
          _ = iterShortcut (d - a₁) (u t₁) := by rw [ha1_iter]
      rw [hsplit] at hreach
      rcases ssb_orbit_forward_form hu (d - a₁) t₁ with ⟨e, k, hform⟩
      rw [hform] at hreach
      have he0 : e = 0 := by
        by_contra hne_e
        have hev : (2 ^ e * u (t₁ + k)) % 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self 2 hne_e) _)
        omega
      subst he0; rw [pow_zero, one_mul] at hreach
      have hstep := (syrExp_spec hu (t₁ + k)).2
      rw [hreach] at hstep
      have hpair := ssb_two_pow_mul_odd_eq (hu.1 t₂).2 (hu.1 (t₁ + k + 1)).2 (hw2_eq.symm.trans hstep.symm)
      have ht_eq := hu.2.1 hpair.1
      have hbad : a₂ = syrExp u hu (t₂ - 1) := by rw [ht_eq, Nat.add_sub_cancel]; exact hpair.2
      exact h2.2 hbad

/-- **Full-Fan Side-Ray Tree Disjointness (`0` Premises, `Track 61A`, `#433`):**
For every off-spine valid ray `(t, a)` (`1 ≤ t`, `isValidSideRay u hu t a`), `w_{t,a} = syrPreimageChild (u t) a`
is an odd `3`-coprime non-periodic seed (`5 ≤ w_{t,a}` when `5 ≤ u t`), and all distinct rays
`(t₁, a₁) ≠ (t₂, a₂)` generate pairwise disjoint `ReachesSeed` trees. -/
theorem full_fan_side_ray_disjoint_trees {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    (∀ t a : ℕ, 1 ≤ t → isValidSideRay u hu t a →
      let w := syrPreimageChild (u t) a
      u t % 3 ≠ 0 ∧ 1 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧
      3 * w + 1 = 2 ^ a * u t ∧ iterShortcut a w = u t ∧
      (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) ∧ (5 ≤ u t → 5 ≤ w)) ∧
    (∀ t₁ a₁ t₂ a₂ : ℕ, 1 ≤ t₁ → 1 ≤ t₂ →
      isValidSideRay u hu t₁ a₁ → isValidSideRay u hu t₂ a₂ →
      (t₁, a₁) ≠ (t₂, a₂) → ∀ n : ℕ,
        ReachesSeed (syrPreimageChild (u t₁) a₁) n →
        ¬ ReachesSeed (syrPreimageChild (u t₂) a₂) n) := by
  refine ⟨fun t a ht hval => ?_, fun t₁ a₁ t₂ a₂ ht1 ht2 h1 h2 hne n hr1 hr2 => ?_⟩
  · have hp := ssb_preimage_props hu ht hval.1
    exact ⟨ssb_orbit_coprime_three hu ht, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
      hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩
  · rcases hr1 with ⟨k₁, hk1⟩
    rcases hr2 with ⟨k₂, hk2⟩
    by_cases hle : k₁ ≤ k₂
    · have hid : iterShortcut (k₂ - k₁) (syrPreimageChild (u t₁) a₁) = syrPreimageChild (u t₂) a₂ := by
        rw [← hk1, ← iterShortcut_add, Nat.add_sub_cancel' hle, hk2]
      exact ssb_no_cross_reach hu ht1 ht2 h1 h2 hne hid
    · have hid : iterShortcut (k₁ - k₂) (syrPreimageChild (u t₂) a₂) = syrPreimageChild (u t₁) a₁ := by
        rw [← hk2, ← iterShortcut_add, Nat.add_sub_cancel' (by omega), hk1]
      exact ssb_no_cross_reach hu ht2 ht1 h2 h1 (fun h => hne h.symm) hid

/-! ## 2. Infinite-Fan Exception-Free `CollatzMinBound M` Horizon -/

private lemma ssb_post_record_side_child_minBound {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {M N_rec t a : ℕ} (hM_lo : 2 * M + 2 < u N_rec)
    (hrec : ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m)
    (ht : N_rec + 1 ≤ t) (hval : isValidSideRay u hu t a) :
    ∀ d : ℕ, M < iterShortcut d (syrPreimageChild (u t) a) := by
  have hp := ssb_preimage_props hu (by omega : 1 ≤ t) hval.1
  rcases hp with ⟨_, _, _, hw_eq, _, ha_iter, hd_le, _, _⟩
  have ha1 : 1 ≤ a := hval.1.1
  have h2a_ge2 : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
  have hut_ge : u N_rec + 2 ≤ u t := hrec t (by omega)
  have hw_gt_M : M < syrPreimageChild (u t) a := by
    have hmul : 2 * u t ≤ 2 ^ a * u t := Nat.mul_le_mul_right (u t) h2a_ge2
    omega
  intro d
  by_cases hda : d ≤ a
  · rw [hd_le d hda]
    split_ifs with hd0
    · exact hw_gt_M
    · have hp1 : 1 ≤ 2 ^ (a - d) := Nat.one_le_pow _ 2 (by decide)
      have hmul : u t ≤ 2 ^ (a - d) * u t := Nat.le_mul_of_pos_left (u t) hp1
      omega
  · have hadd : iterShortcut d (syrPreimageChild (u t) a) = iterShortcut (d - a) (u t) := by
      calc iterShortcut d (syrPreimageChild (u t) a)
          = iterShortcut (a + (d - a)) (syrPreimageChild (u t) a) := by rw [Nat.add_sub_cancel' (by omega)]
        _ = iterShortcut (d - a) (iterShortcut a (syrPreimageChild (u t) a)) := iterShortcut_add a (d - a) _
        _ = iterShortcut (d - a) (u t) := by rw [ha_iter]
    rw [hadd]
    rcases ssb_orbit_forward_form hu (d - a) t with ⟨e, k, hform⟩
    rw [hform]
    have hp1 : 1 ≤ 2 ^ e := Nat.one_le_pow _ 2 (by decide)
    have huk_ge : u N_rec + 2 ≤ u (t + k) := hrec (t + k) (by omega)
    have hmul : u (t + k) ≤ 2 ^ e * u (t + k) := Nat.le_mul_of_pos_left (u (t + k)) hp1
    omega

/-- **Unconditional Infinite-Fan `CollatzMinBound M` Horizon (`0` Premises, `Track 61A`, `#433`):**
Past any strict tail record `2 * M + 2 < u N_rec`, there exists an explicit finite horizon
`N_star ≥ N_rec` (controlled by at most `M` exceptional pairs) such that **every** full-fan side
tree `ReachesSeed (syrPreimageChild (u t) a) n` (`N_star + 1 ≤ t`, `isValidSideRay u hu t a`)
satisfies `CollatzMinBound M n`. -/
theorem full_fan_exception_free_collatzMinBound_horizon {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) (M N_rec : ℕ)
    (hM_lo : 2 * M + 2 < u N_rec) (hrec : ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m) :
    ∃ N_star : ℕ, N_rec ≤ N_star ∧
      ∀ t a : ℕ, N_star + 1 ≤ t → isValidSideRay u hu t a →
        ∀ n : ℕ, ReachesSeed (syrPreimageChild (u t) a) n → CollatzMinBound M n := by
  have hdisj := (full_fan_side_ray_disjoint_trees hu).2
  let F_M : Finset (ℕ × ℕ) := (Finset.Icc 1 M).biUnion fun y =>
    if h : ∃ p : ℕ × ℕ, N_rec + 1 ≤ p.1 ∧ isValidSideRay u hu p.1 p.2 ∧
        ReachesSeed (syrPreimageChild (u p.1) p.2) y then {h.choose} else ∅
  let N_star : ℕ := max N_rec (F_M.sup Prod.fst)
  refine ⟨N_star, le_max_left _ _, fun t a ht hval n ⟨k₀, hk0⟩ k => ?_⟩
  have ht_rec : N_rec + 1 ≤ t := (Nat.add_le_add_right (le_max_left _ _) 1).trans ht
  by_cases hk : k₀ ≤ k
  · have heq : iterShortcut k n = iterShortcut (k - k₀) (syrPreimageChild (u t) a) := by
      rw [← hk0, ← iterShortcut_add, Nat.add_sub_cancel' hk]
    rw [heq]
    exact ssb_post_record_side_child_minBound hu hM_lo hrec ht_rec hval (k - k₀)
  · by_contra hle
    let y := iterShortcut k n
    have hyM : y ≤ M := by dsimp [y]; omega
    have hy_reach : ReachesSeed (syrPreimageChild (u t) a) y :=
      ⟨k₀ - k, by dsimp [y]; rw [← hk0, ← iterShortcut_add, Nat.add_sub_cancel' (by omega)]⟩
    have hy1 : 1 ≤ y := by
      rcases eq_or_lt_of_le (Nat.zero_le y) with hy0 | hpos
      · exfalso
        rcases hy_reach with ⟨s, hs⟩
        have hzs : ∀ d : ℕ, iterShortcut d 0 = 0 := fun d => by
          induction d with
          | zero => rfl
          | succ d' ih => simp [iterShortcut, shortcutStep, ih]
        rw [← hy0, hzs s] at hs
        have hw1 := (full_fan_side_ray_disjoint_trees hu).1 t a (by omega) hval |>.2.1
        omega
      · exact hpos
    have hex : ∃ p : ℕ × ℕ, N_rec + 1 ≤ p.1 ∧ isValidSideRay u hu p.1 p.2 ∧
        ReachesSeed (syrPreimageChild (u p.1) p.2) y := ⟨(t, a), ht_rec, hval, hy_reach⟩
    have hch := hex.choose_spec
    have heq_p : hex.choose = (t, a) := by
      by_contra hne
      exact hdisj hex.choose.1 hex.choose.2 t a (by omega) (by omega)
        hch.2.1 hval hne y hch.2.2 hy_reach
    have hmem_FM : (t, a) ∈ F_M := by
      refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_Icc.mpr ⟨hy1, hyM⟩, ?_⟩
      simp only [hex, ↓reduceDIte, Finset.mem_singleton, heq_p]
    have ht_le_Nstar : t ≤ N_star :=
      (Finset.le_sup (f := Prod.fst) hmem_FM).trans (le_max_right _ _)
    omega

/-! ## 3. Exact 1-Step Ray Conservation & 4-Edge Parallelogram Telescoping (`#433`) -/

/-- **Exact 1-Step Spine-Side-Branch Ray Conservation (`0` Premises, `Track 61A`, `#433`):**
For every `2 ≤ t` and `k ≥ 1`, subtracting the single spine parent `u (t - 1)` from `#417` gives
`Summable (sideRayFluxTerm u hu k t)` and exact conservation:
`∑' a, sideRayFluxTerm u hu k t a = (v^(k+1)(u t) / u t - v^k(u(t-1)) / u(t-1)) + v^k(u(t-1)) / (u(t-1) * (3 * u(t-1) + 1))`. -/
theorem spine_side_branch_one_step_ray_conservation {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) {k t : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t) :
    Summable (sideRayFluxTerm u hu k t) ∧
    (∑' a : ℕ, sideRayFluxTerm u hu k t a) =
      (towerEigVec (k + 1) (u t) / (u t : ℝ) -
        towerEigVec k (u (t - 1)) / (u (t - 1) : ℝ)) +
        towerEigVec k (u (t - 1)) /
          ((u (t - 1) : ℝ) * (3 * (u (t - 1) : ℝ) + 1)) := by
  let a_t : ℕ := syrExp u hu (t - 1)
  have ha_spec := syrExp_spec hu (t - 1)
  have ha1 : 1 ≤ a_t := ha_spec.1
  have hstep : 2 ^ a_t * u t = 3 * u (t - 1) + 1 := by
    have := ha_spec.2; rwa [show t - 1 + 1 = t by omega] at this
  have hutm1_3 : u (t - 1) % 3 ≠ 0 := ssb_orbit_coprime_three hu (by omega)
  have hchild_eq : syrPreimageChild (u t) a_t = u (t - 1) := by
    unfold syrPreimageChild; omega
  have hval_at : isValidSyrPreimageExp (u t) a_t := by
    refine ⟨ha1, ?_, ?_⟩
    · have hm := congrArg (· % 3) hstep; omega
    · change syrPreimageChild (u t) a_t % 3 ≠ 0
      rwa [hchild_eq]
  have hut_pos : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hu.1 t).1
  have hutm1_pos : (0 : ℝ) < (u (t - 1) : ℝ) := by exact_mod_cast (hu.1 (t - 1)).1
  have htm1_3_pos : (0 : ℝ) < 3 * (u (t - 1) : ℝ) + 1 := by positivity
  have hterm_eq : ∀ a : ℕ, sideRayFluxTerm u hu k t a =
      if a = a_t then 0 else stepRayTerm k (u t) a / (u t : ℝ) := fun a => by
    unfold sideRayFluxTerm isValidSideRay stepRayTerm
    by_cases ha_eq : a = a_t
    · simp only [ha_eq, a_t, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    · simp only [ha_eq, a_t, ↓reduceIte]
      by_cases hv : isValidSyrPreimageExp (u t) a
      · have hne_exp : a ≠ syrExp u hu (t - 1) := ha_eq
        simp only [hv, hne_exp, and_self, ne_eq, not_false_eq_true, ↓reduceIte]
        have hp := ssb_preimage_props hu (by omega : 1 ≤ t) hv
        have hw_rel : (2 : ℝ) ^ a * (u t : ℝ) = 3 * (syrPreimageChild (u t) a : ℝ) + 1 := by
          exact_mod_cast hp.2.2.2.1.symm
        have hw_pos : (0 : ℝ) < 3 * (syrPreimageChild (u t) a : ℝ) + 1 := by positivity
        have h2a_ne : (2 : ℝ) ^ a ≠ 0 := by positivity
        calc (3 / (3 * (syrPreimageChild (u t) a : ℝ) + 1)) *
              towerEigVec k (syrPreimageChild (u t) a)
            = (3 / ((2 : ℝ) ^ a * (u t : ℝ))) * towerEigVec k (syrPreimageChild (u t) a) := by
                rw [hw_rel]
          _ = (((3 : ℝ) / (2 : ℝ) ^ a) * towerEigVec k (syrPreimageChild (u t) a)) / (u t : ℝ) := by
                field_simp [h2a_ne, hut_pos.ne']
      · simp [hv]
  have htsum := towerEigVec_eq_tsum_stepRayTerm hk (u t)
  have hdiv_sum : Summable (fun a : ℕ => stepRayTerm k (u t) a / (u t : ℝ)) :=
    htsum.1.div_const (u t : ℝ)
  have hsum_flux : Summable (sideRayFluxTerm u hu k t) := by
    change Summable (fun a : ℕ => sideRayFluxTerm u hu k t a)
    have hsplit_eq : (fun a : ℕ => sideRayFluxTerm u hu k t a) =
        fun a : ℕ => if a = a_t then 0 else stepRayTerm k (u t) a / (u t : ℝ) :=
      funext hterm_eq
    rw [hsplit_eq]
    exact hdiv_sum.of_norm_bounded (fun a => by
      rw [Real.norm_eq_abs]; split_ifs
      · simpa only [abs_zero] using div_nonneg (stepRayTerm_nonneg hk (u t) a) hut_pos.le
      · rw [abs_of_nonneg (div_nonneg (stepRayTerm_nonneg hk (u t) a) hut_pos.le)])
  have hsplit_tsum := hdiv_sum.tsum_eq_add_tsum_ite a_t
  have hflux_eq : ∑' a : ℕ, sideRayFluxTerm u hu k t a =
      (∑' a : ℕ, stepRayTerm k (u t) a / (u t : ℝ)) - stepRayTerm k (u t) a_t / (u t : ℝ) := by
    rw [funext hterm_eq]
    linarith only [hsplit_tsum]
  have htotal_div : (∑' a : ℕ, stepRayTerm k (u t) a / (u t : ℝ)) =
      towerEigVec (k + 1) (u t) / (u t : ℝ) := by
    rw [tsum_div_const, ← htsum.2.2]
  have hspine_div : stepRayTerm k (u t) a_t / (u t : ℝ) =
      towerEigVec k (u (t - 1)) / (u (t - 1) : ℝ) -
        towerEigVec k (u (t - 1)) / ((u (t - 1) : ℝ) * (3 * (u (t - 1) : ℝ) + 1)) := by
    unfold stepRayTerm
    simp only [hval_at, ↓reduceIte, hchild_eq]
    have hstep_R : (2 : ℝ) ^ a_t * (u t : ℝ) = 3 * (u (t - 1) : ℝ) + 1 := by exact_mod_cast hstep
    have h2a_ne : (2 : ℝ) ^ a_t ≠ 0 := by positivity
    calc (((3 : ℝ) / (2 : ℝ) ^ a_t) * towerEigVec k (u (t - 1))) / (u t : ℝ)
        = (3 / ((2 : ℝ) ^ a_t * (u t : ℝ))) * towerEigVec k (u (t - 1)) := by
            field_simp [h2a_ne, hut_pos.ne']
      _ = (3 / (3 * (u (t - 1) : ℝ) + 1)) * towerEigVec k (u (t - 1)) := by rw [hstep_R]
      _ = towerEigVec k (u (t - 1)) / (u (t - 1) : ℝ) -
            towerEigVec k (u (t - 1)) / ((u (t - 1) : ℝ) * (3 * (u (t - 1) : ℝ) + 1)) := by
            field_simp [hutm1_pos.ne', htm1_3_pos.ne']; ring
  refine ⟨hsum_flux, ?_⟩
  linarith only [hflux_eq, htotal_div, hspine_div]

private lemma ssb_Icc_succ_diag_sum (f : ℕ → ℕ → ℝ) (N₁ N₂ D : ℕ) (hN : N₁ < N₂) (hD : 1 ≤ D) :
    ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D, (f t (k + 1) - f (t - 1) k) =
      (∑ t ∈ Finset.Icc (N₁ + 1) N₂, f t (D + 1)) +
      (∑ k ∈ Finset.Icc 2 D, f N₂ k) -
      (∑ t ∈ Finset.Ico N₁ N₂, f t 1) -
      (∑ k ∈ Finset.Icc 2 D, f N₁ k) := by
  have hinner : ∀ t ∈ Finset.Icc (N₁ + 1) N₂,
      ∑ k ∈ Finset.Icc 1 D, (f t (k + 1) - f (t - 1) k) =
        f t (D + 1) - f (t - 1) 1 + ∑ k ∈ Finset.Icc 2 D, (f t k - f (t - 1) k) := fun t _ => by
    have hIcc1 : ∑ k ∈ Finset.Icc 1 D, f t (k + 1) = ∑ k ∈ Finset.Icc 2 (D + 1), f t k := by
      refine Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => by rw [Finset.mem_Icc] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun j hj => by rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ => rfl)
    have hIcc_top : ∑ k ∈ Finset.Icc 2 (D + 1), f t k =
        ∑ k ∈ Finset.Icc 2 D, f t k + f t (D + 1) :=
      Finset.sum_Icc_succ_top (by omega : 2 ≤ D + 1) (fun k => f t k)
    have hsum1 : ∑ k ∈ Finset.Icc 1 D, f t (k + 1) =
        f t (D + 1) + ∑ k ∈ Finset.Icc 2 D, f t k := by
      linarith only [hIcc1, hIcc_top]
    have hsum2 : ∑ k ∈ Finset.Icc 1 D, f (t - 1) k =
        f (t - 1) 1 + ∑ k ∈ Finset.Icc 2 D, f (t - 1) k := by
      have hsplit : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
    rw [Finset.sum_sub_distrib, hsum1, hsum2, Finset.sum_sub_distrib]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hdiag : ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 2 D, (f t k - f (t - 1) k) =
      (∑ k ∈ Finset.Icc 2 D, f N₂ k) - ∑ k ∈ Finset.Icc 2 D, f N₁ k := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have htel : ∀ m : ℕ, N₁ ≤ m →
        ∑ t ∈ Finset.Icc (N₁ + 1) m, (f t k - f (t - 1) k) = f m k - f N₁ k := by
      intro m hm
      induction m with
      | zero =>
          have h0 : N₁ = 0 := by omega
          subst h0; simp
      | succ m' ih =>
          rcases Nat.eq_or_lt_of_le hm with rfl | hlt
          · simp
          · rw [Finset.sum_Icc_succ_top (by omega : N₁ + 1 ≤ m' + 1), ih (by omega), Nat.add_sub_cancel]
            ring
    exact htel N₂ hN.le
  have hbot : ∑ t ∈ Finset.Icc (N₁ + 1) N₂, f (t - 1) 1 = ∑ t ∈ Finset.Ico N₁ N₂, f t 1 := by
    refine Finset.sum_bij (fun t _ => t - 1)
      (fun t ht => by rw [Finset.mem_Icc] at ht; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun t₁ ht1 t₂ ht2 h => by rw [Finset.mem_Icc] at ht1 ht2; omega)
      (fun s hs => by rw [Finset.mem_Ico] at hs; exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ => rfl)
  rw [hdiag, hbot]
  ring

/-- **Exact 4-Edge Parallelogram Side-Ray Conservation Identity (`0` Premises, `Track 61A`, `#433`):** -/
theorem spine_side_branch_parallelogram_telescoping {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) {N₁ N₂ D : ℕ}
    (hN1 : 1 ≤ N₁) (hN : N₁ < N₂) (hD : 1 ≤ D) :
    ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D, (∑' a : ℕ, sideRayFluxTerm u hu k t a) =
      (∑ t ∈ Finset.Icc (N₁ + 1) N₂, towerEigVec (D + 1) (u t) / (u t : ℝ)) +
      (∑ k ∈ Finset.Icc 2 D, towerEigVec k (u N₂) / (u N₂ : ℝ)) -
      (∑ t ∈ Finset.Ico N₁ N₂, towerEigVec 1 (u t) / (u t : ℝ)) -
      (∑ k ∈ Finset.Icc 2 D, towerEigVec k (u N₁) / (u N₁ : ℝ)) +
      ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
        towerEigVec k (u (t - 1)) / ((u (t - 1) : ℝ) * (3 * (u (t - 1) : ℝ) + 1)) := by
  have hpt : ∀ t ∈ Finset.Icc (N₁ + 1) N₂, ∀ k ∈ Finset.Icc 1 D,
      (∑' a : ℕ, sideRayFluxTerm u hu k t a) =
        (towerEigVec (k + 1) (u t) / (u t : ℝ) -
          towerEigVec k (u (t - 1)) / (u (t - 1) : ℝ)) +
          towerEigVec k (u (t - 1)) /
            ((u (t - 1) : ℝ) * (3 * (u (t - 1) : ℝ) + 1)) := fun t ht k hk =>
    (spine_side_branch_one_step_ray_conservation hu (Finset.mem_Icc.mp hk).1
      (by have := (Finset.mem_Icc.mp ht).1; omega)).2
  have hcongr : ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
        (∑' a : ℕ, sideRayFluxTerm u hu k t a) =
      ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
        (towerEigVec (k + 1) (u t) / (u t : ℝ) -
          towerEigVec k (u (t - 1)) / (u (t - 1) : ℝ)) +
      ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
        towerEigVec k (u (t - 1)) / ((u (t - 1) : ℝ) * (3 * (u (t - 1) : ℝ) + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => hpt t ht k hk
  rw [hcongr, ssb_Icc_succ_diag_sum (fun t k => towerEigVec k (u t) / (u t : ℝ)) N₁ N₂ D hN hD]

/-- **Principal Declaration `#433` (`Track 61A`: Full-Fan Side-Ray Tree Disjointness, Exception-Free
`CollatzMinBound M` Horizon, 1-Step Ray Conservation, & 4-Edge Parallelogram Telescoping):** -/
theorem spine_side_branch_ray_conservation_and_parallelogram_telescoping :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (t₁ a₁ t₂ a₂ : ℕ),
      1 ≤ t₁ → 1 ≤ t₂ → isValidSideRay u hu t₁ a₁ → isValidSideRay u hu t₂ a₂ →
      (t₁, a₁) ≠ (t₂, a₂) → ∀ n : ℕ,
        ReachesSeed (syrPreimageChild (u t₁) a₁) n →
        ¬ ReachesSeed (syrPreimageChild (u t₂) a₂) n) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (M N_rec : ℕ),
      2 * M + 2 < u N_rec → (∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m) →
      ∃ N_star : ℕ, N_rec ≤ N_star ∧
        ∀ t a : ℕ, N_star + 1 ≤ t → isValidSideRay u hu t a →
          ∀ n : ℕ, ReachesSeed (syrPreimageChild (u t) a) n → CollatzMinBound M n) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {k t : ℕ}, 1 ≤ k → 2 ≤ t →
      Summable (sideRayFluxTerm u hu k t) ∧
      (∑' a : ℕ, sideRayFluxTerm u hu k t a) =
        (towerEigVec (k + 1) (u t) / (u t : ℝ) -
          towerEigVec k (u (t - 1)) / (u (t - 1) : ℝ)) +
          towerEigVec k (u (t - 1)) /
            ((u (t - 1) : ℝ) * (3 * (u (t - 1) : ℝ) + 1))) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {N₁ N₂ D : ℕ},
      1 ≤ N₁ → N₁ < N₂ → 1 ≤ D →
      ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D, (∑' a : ℕ, sideRayFluxTerm u hu k t a) =
        (∑ t ∈ Finset.Icc (N₁ + 1) N₂, towerEigVec (D + 1) (u t) / (u t : ℝ)) +
        (∑ k ∈ Finset.Icc 2 D, towerEigVec k (u N₂) / (u N₂ : ℝ)) -
        (∑ t ∈ Finset.Ico N₁ N₂, towerEigVec 1 (u t) / (u t : ℝ)) -
        (∑ k ∈ Finset.Icc 2 D, towerEigVec k (u N₁) / (u N₁ : ℝ)) +
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
          towerEigVec k (u (t - 1)) / ((u (t - 1) : ℝ) * (3 * (u (t - 1) : ℝ) + 1))) :=
  ⟨fun {_u} hu => (full_fan_side_ray_disjoint_trees hu).2,
   fun {_u} hu => full_fan_exception_free_collatzMinBound_horizon hu,
   fun {_u} hu {_k _t} hk ht => spine_side_branch_one_step_ray_conservation hu hk ht,
   fun {_u} hu {_N₁ _N₂ _D} hN1 hN hD => spine_side_branch_parallelogram_telescoping hu hN1 hN hD⟩

end CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore

-- APAF Bioinformatics | SpineSideBranchRayConservationAndParallelogramTelescopingCore.lean | Approved | 2026-12-16
