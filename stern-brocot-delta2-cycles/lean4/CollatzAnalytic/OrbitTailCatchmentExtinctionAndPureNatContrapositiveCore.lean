/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OffSpineRieszC2ExtinctionAndDE0150KakutaniCore

/-!
# Unconditional Orbit-Tail Catchment Extinction & Pure Natural-Density Contrapositive (`#457`)

Resolves Tier 3C Open Question 1 Part 1 left open by Campaign 64 (`#451..#452`):
1. **Exact `3`-Way Spine Increment Partition (`0` Premises):**
   For any non-periodic Syracuse orbit `u` and indices `1 ≤ N ≤ s`, every `n ≥ 1` in
   `ReachesSeed (u s) \ ReachesSeed (u N)` falls into one of three disjoint classes anchored
   at some `t ∈ [N + 1, s]`: (a) pure spine dyadic halvings `2^j * u t`, (b) dead
   `3`-divisible off-spine dyadic rays `2^j * syrPreimageChild (u t) a`, or (c) live
   `3`-coprime off-spine trees `ReachesSeed (syrPreimageChild (u t) a)` with `isValidSideRay`.
2. **Uniform Infinite Orbit-Tail `CollatzMinBound` Containment & `#420` Extinction (`0` Premises):**
   Past `#433`'s finite fan horizon `N_M`, the **entire infinite tail catchment**
   `ReachesOrbit u \ ReachesSeed (u N_M)` lies inside `CollatzMinBound M`, so `#420` (`Tao (2019)`
   Remark 1.16) unconditionally extinguishes both its upper natural density and upper
   logarithmic density below any `δ > 0`.
3. **Pure Upper-Natural-Density Contrapositive of `#451` (`0` Premises):**
   Eliminates `#445`'s logarithmic-density disjunction cleanly: positive Cesàro or Riesz `(C, 2)`
   `limsup > ε` at any odd `3`-coprime non-periodic seed `w ≥ 5` unconditionally forces strictly
   positive upper natural density of `ReachesSeed w`, so `AlmostAllBoundedOrbits` forces every
   spine potential to vanish.
-/

namespace CollatzAnalytic.OrbitTailCatchmentExtinctionAndPureNatContrapositiveCore

open scoped BigOperators Classical
open CollatzLean CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.UnconditionalTailRecordAndTrapFreeCesaroCascadeCore
open CollatzAnalytic.UnconditionalTao2019DischargeAndTier3CCascadeCore
open CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore
open CollatzAnalytic.TauberianWinWinCollapseAndJointSideBranchCore
open CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore
open CollatzAnalytic.RieszC2ZeroDensityOptionalStoppingBase
open CollatzAnalytic.RieszC2IntegratingFactorDampingAndSubsequenceTriggerCore
open CollatzAnalytic.OffSpineRieszC2ExtinctionAndDE0150KakutaniCore

/-! ## 1. Orbit Catchment & Exact `3`-Way Spine Increment Partition (`0` Premises) -/

/-- Full backward catchment `⋃ s, ReachesSeed (u s)` of a Syracuse orbit `u`. -/
def ReachesOrbit (u : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ s : ℕ, ReachesSeed (u s) n

private lemma otce_iterShortcut_ge_one {m k : ℕ} (hm : 1 ≤ m) :
    1 ≤ iterShortcut k m := by
  induction k generalizing m with
  | zero => simpa [iterShortcut] using hm
  | succ k ih =>
      have hsc : 1 ≤ shortcutStep m := by
        unfold shortcutStep
        by_cases he : m % 2 = 0
        · simp only [he, ↓reduceIte]; omega
        · simp only [he, ↓reduceIte]; omega
      simpa [iterShortcut] using ih hsc

private lemma otce_iter_pow2_mul (y k : ℕ) :
    ∀ j : ℕ, j ≤ k → iterShortcut j (2 ^ k * y) = 2 ^ (k - j) * y
  | 0, _ => by simp [iterShortcut]
  | j + 1, hj => by
      rw [iterShortcut_succ_right, otce_iter_pow2_mul y k j (by omega)]
      have hev : (2 ^ (k - j) * y) % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) y)
      unfold shortcutStep; simp only [hev, ↓reduceIte]
      rw [show 2 ^ (k - j) = 2 ^ (k - (j + 1)) * 2 by
        rw [← pow_succ, show k - (j + 1) + 1 = k - j by omega], mul_right_comm,
        Nat.mul_div_cancel _ (by decide)]

private lemma otce_orbit_step_iter {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) :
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
    simpa [Nat.sub_self, pow_zero, one_mul] using otce_iter_pow2_mul (u (t + 1)) (a - 1) (a - 1) le_rfl
  exact ⟨a, ha1, hsc, hiter⟩

private lemma otce_orbit_step_reach {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N₁ : ℕ) :
    ∀ d : ℕ, ∃ Δ : ℕ, iterShortcut Δ (u N₁) = u (N₁ + d)
  | 0 => ⟨0, by simp [iterShortcut]⟩
  | m + 1 => by
      obtain ⟨Δ₁, hΔ1⟩ := otce_orbit_step_reach hu N₁ m
      obtain ⟨a, _, _, hiter_a⟩ := otce_orbit_step_iter hu (N₁ + m)
      exact ⟨Δ₁ + a, by rw [iterShortcut_add, hΔ1, hiter_a, Nat.add_assoc]⟩

private lemma otce_orbit_ge_five {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {t : ℕ} (ht : 1 ≤ t) : 5 ≤ u t := by
  have hge1 := (hu.1 t).1
  have hodd := (hu.1 t).2
  have hc3 := ssb_orbit_coprime_three hu ht
  have hne1 : u t ≠ 1 := by
    intro h1
    rcases hu.2.2 t with ⟨a, _, ha_eq⟩
    rw [h1] at ha_eq
    have hpow : 2 ^ a * u (t + 1) = 4 := by omega
    have hu1_le : u (t + 1) ≤ 4 := by
      have hp : 1 ≤ 2 ^ a := Nat.one_le_pow _ 2 (by decide)
      nlinarith
    have hu1_odd := (hu.1 (t + 1)).2
    have hu1_1 : u (t + 1) = 1 ∨ u (t + 1) = 3 := by omega
    rcases hu1_1 with h1' | h3'
    · exact absurd (hu.2.1 (h1.trans h1'.symm)) (by omega)
    · rw [h3'] at hpow
      have h3dvd : 3 ∣ 4 := ⟨2 ^ a, by omega⟩
      omega
  omega

private lemma otce_dead_three_mul_reaches_dyadic {m : ℕ} (hm1 : 1 ≤ m) (hm_odd : m % 2 = 1)
    (hm3 : m % 3 = 0) : ∀ {k n : ℕ}, 1 ≤ n → iterShortcut k n = m → ∃ j : ℕ, n = 2 ^ j * m
  | 0, n, _, hk => ⟨0, by simpa [iterShortcut] using hk⟩
  | k + 1, n, hn1, hk => by
      have hnext1 : 1 ≤ shortcutStep n := by
        unfold shortcutStep
        by_cases he : n % 2 = 0 <;> simp only [he, ↓reduceIte] <;> omega
      have hstep : iterShortcut k (shortcutStep n) = m := hk
      obtain ⟨j, hj⟩ := otce_dead_three_mul_reaches_dyadic hm1 hm_odd hm3 hnext1 hstep
      by_cases he : n % 2 = 0
      · have hsc : shortcutStep n = n / 2 := by unfold shortcutStep; simp only [he, ↓reduceIte]
        rw [hsc] at hj
        exact ⟨j + 1, by rw [pow_succ', mul_assoc]; omega⟩
      · exfalso
        have hsc : shortcutStep n = (3 * n + 1) / 2 := by
          unfold shortcutStep; simp only [he, ↓reduceIte]
        rw [hsc] at hj
        have h3n1 : 3 * n + 1 = 2 ^ (j + 1) * m := by
          rw [pow_succ', mul_assoc]; omega
        have hmod : (3 * n + 1) % 3 = (2 ^ (j + 1) * m) % 3 := congrArg (· % 3) h3n1
        rw [Nat.mul_mod, hm3, mul_zero, Nat.zero_mod] at hmod
        omega

private lemma otce_one_step_seed_backward_split {v : ℕ} (hv5 : 5 ≤ v) (hv_odd : v % 2 = 1)
    (hv3 : v % 3 ≠ 0) :
    ∀ {k n : ℕ}, 1 ≤ n → iterShortcut k n = v →
      (∃ j : ℕ, n = 2 ^ j * v) ∨
      (∃ a : ℕ, 1 ≤ a ∧ (2 ^ a * v) % 3 = 1 ∧ 3 * syrPreimageChild v a + 1 = 2 ^ a * v ∧
        1 ≤ syrPreimageChild v a ∧ syrPreimageChild v a % 2 = 1 ∧
        ReachesSeed (syrPreimageChild v a) n)
  | 0, n, _, hk => Or.inl ⟨0, by simpa [iterShortcut] using hk⟩
  | k + 1, n, hn1, hk => by
      have hnext1 : 1 ≤ shortcutStep n := by
        unfold shortcutStep
        by_cases he : n % 2 = 0 <;> simp only [he, ↓reduceIte] <;> omega
      have ih := otce_one_step_seed_backward_split hv5 hv_odd hv3 hnext1 hk
      rcases ih with ⟨j, hj⟩ | ⟨a, ha1, hmod, heq, hw1, hw_odd, hreach⟩
      · by_cases he : n % 2 = 0
        · have hsc : shortcutStep n = n / 2 := by unfold shortcutStep; simp only [he, ↓reduceIte]
          rw [hsc] at hj
          exact Or.inl ⟨j + 1, by rw [pow_succ', mul_assoc]; omega⟩
        · have hsc : shortcutStep n = (3 * n + 1) / 2 := by
            unfold shortcutStep; simp only [he, ↓reduceIte]
          rw [hsc] at hj
          have h3n1 : 3 * n + 1 = 2 ^ (j + 1) * v := by rw [pow_succ', mul_assoc]; omega
          have hmod : (2 ^ (j + 1) * v) % 3 = 1 := by rw [← h3n1]; omega
          have hch : syrPreimageChild v (j + 1) = n := by unfold syrPreimageChild; omega
          refine Or.inr ⟨j + 1, by omega, hmod, ?_, ?_, ?_, ?_⟩
          · rw [hch, h3n1]
          · rw [hch]; exact hn1
          · rw [hch]; omega
          · rw [hch]; exact reachesSeed_self n
      · refine Or.inr ⟨a, ha1, hmod, heq, hw1, hw_odd, ?_⟩
        rcases hreach with ⟨r, hr⟩
        exact ⟨r + 1, by simpa [iterShortcut_succ_right, iterShortcut] using hr⟩

/-- **Exact `3`-Way Spine Preimage Increment Partition (`0` Premises):**
For any non-periodic Syracuse orbit `u`, `1 ≤ N ≤ s`, and `1 ≤ n` in `ReachesSeed (u s) \ ReachesSeed (u N)`,
there exists `t ∈ Finset.Icc (N + 1) s` such that `n` lies in one of:
1. Pure spine dyadic halvings `2^j * u t`,
2. Dead `3`-divisible off-spine dyadic rays `2^j * syrPreimageChild (u t) a`, or
3. Live `3`-coprime off-spine trees `ReachesSeed (syrPreimageChild (u t) a)` with `isValidSideRay u hu t a`. -/
theorem spine_increment_three_way_partition {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ∀ {d N s n : ℕ}, 1 ≤ N → s = N + d → 1 ≤ n →
      ReachesSeed (u s) n → ¬ ReachesSeed (u N) n →
      ∃ t ∈ Finset.Icc (N + 1) s,
        (∃ j : ℕ, n = 2 ^ j * u t) ∨
        (∃ a j : ℕ, 1 ≤ a ∧ (2 ^ a * u t) % 3 = 1 ∧ syrPreimageChild (u t) a % 3 = 0 ∧
          3 * syrPreimageChild (u t) a + 1 = 2 ^ a * u t ∧
          n = 2 ^ j * syrPreimageChild (u t) a) ∨
        (∃ a : ℕ, isValidSideRay u hu t a ∧ ReachesSeed (syrPreimageChild (u t) a) n)
  | 0, N, s, n, _, hs, _, hreach, hnreach => by
      subst hs; exact absurd hreach hnreach
  | d + 1, N, s, n, hN1, hs, hn1, ⟨k, hk⟩, hnreach => by
      subst hs
      by_cases hrN : ReachesSeed (u (N + d)) n
      · obtain ⟨t, ht, hcls⟩ :=
          spine_increment_three_way_partition hu hN1 rfl hn1 hrN hnreach
        exact ⟨t, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by
          have := (Finset.mem_Icc.mp ht).2; omega⟩, hcls⟩
      · have hs1 : 1 ≤ N + d + 1 := by omega
        have hv5 := otce_orbit_ge_five hu hs1
        have hv_odd := (hu.1 (N + d + 1)).2
        have hv3 := ssb_orbit_coprime_three hu hs1
        rcases otce_one_step_seed_backward_split hv5 hv_odd hv3 hn1 hk with
          ⟨j, hj⟩ | ⟨a, ha1, hmod, heq, hw1, hw_odd, hreach_w⟩
        · exact ⟨N + d + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, Or.inl ⟨j, hj⟩⟩
        · by_cases hw3 : syrPreimageChild (u (N + d + 1)) a % 3 = 0
          · rcases hreach_w with ⟨r, hr⟩
            obtain ⟨j, hj⟩ :=
              otce_dead_three_mul_reaches_dyadic hw1 hw_odd hw3 hn1 hr
            exact ⟨N + d + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
              Or.inr (Or.inl ⟨a, j, ha1, hmod, hw3, heq, hj⟩)⟩
          · have hane : a ≠ syrExp u hu (N + d) := by
              intro ha_eq
              have hstep := (syrExp_spec hu (N + d)).2
              have hceq : syrPreimageChild (u (N + d + 1)) a = u (N + d) := by
                have heq' : 3 * syrPreimageChild (u (N + d + 1)) a + 1 = 3 * u (N + d) + 1 := by
                  rw [heq, ha_eq, hstep]
                omega
              rw [hceq] at hreach_w
              exact hrN hreach_w
            have hval_side : isValidSideRay u hu (N + d + 1) a :=
              ⟨⟨ha1, hmod, hw3⟩, by simpa [Nat.add_sub_cancel] using hane⟩
            exact ⟨N + d + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
              Or.inr (Or.inr ⟨a, hval_side, hreach_w⟩)⟩

/-! ## 2. Uniform Infinite Orbit-Tail `CollatzMinBound` Containment & `#420` Extinction (`0` Premises) -/

private lemma otce_post_record_dyadic_minBound {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {M N_rec t j : ℕ} (hM_lo : 2 * M + 2 < u N_rec)
    (hrec : ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m) (ht : N_rec + 1 ≤ t) :
    CollatzMinBound M (2 ^ j * u t) := by
  intro d
  by_cases hdj : d ≤ j
  · have hit := otce_iter_pow2_mul (u t) j d hdj
    rw [hit]
    have hp1 : 1 ≤ 2 ^ (j - d) := Nat.one_le_pow _ 2 (by decide)
    have hmul : u t ≤ 2 ^ (j - d) * u t := Nat.le_mul_of_pos_left (u t) hp1
    have hut := hrec t (by omega)
    omega
  · have hadd : iterShortcut d (2 ^ j * u t) = iterShortcut (d - j) (u t) := by
      calc iterShortcut d (2 ^ j * u t)
          = iterShortcut (j + (d - j)) (2 ^ j * u t) := by rw [Nat.add_sub_cancel' (by omega)]
        _ = iterShortcut (d - j) (iterShortcut j (2 ^ j * u t)) := iterShortcut_add j (d - j) _
        _ = iterShortcut (d - j) (u t) := by
            rw [otce_iter_pow2_mul (u t) j j le_rfl, Nat.sub_self, pow_zero, one_mul]
    rw [hadd]
    rcases ssb_orbit_forward_form hu (d - j) t with ⟨e, k, hform⟩
    rw [hform]
    have hp1 : 1 ≤ 2 ^ e := Nat.one_le_pow _ 2 (by decide)
    have hmul : u (t + k) ≤ 2 ^ e * u (t + k) := Nat.le_mul_of_pos_left (u (t + k)) hp1
    have huk := hrec (t + k) (by omega)
    omega

private lemma otce_post_record_dead_ray_minBound {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {M N_rec t a j : ℕ} (hM_lo : 2 * M + 2 < u N_rec)
    (hrec : ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m) (ht : N_rec + 1 ≤ t)
    (ha1 : 1 ≤ a) (heq : 3 * syrPreimageChild (u t) a + 1 = 2 ^ a * u t) :
    CollatzMinBound M (2 ^ j * syrPreimageChild (u t) a) := by
  let w := syrPreimageChild (u t) a
  have h2a_ge2 : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
  have hut := hrec t (by omega)
  have hw_gt_M : M < w := by
    have hmul : 2 * u t ≤ 2 ^ a * u t := Nat.mul_le_mul_right (u t) h2a_ge2
    dsimp [w] at heq ⊢
    omega
  have hw_odd : w % 2 = 1 := by
    have h2a_ev : 2 ^ a % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    have h2au_ev : (2 ^ a * u t) % 2 = 0 := by rw [Nat.mul_mod, h2a_ev, zero_mul, Nat.zero_mod]
    dsimp [w] at heq ⊢
    omega
  have hsc : shortcutStep w = 2 ^ (a - 1) * u t := by
    unfold shortcutStep
    simp only [show w % 2 ≠ 0 by omega, ↓reduceIte]
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha1]
    dsimp [w] at heq ⊢
    rw [hpow, mul_assoc] at heq
    omega
  intro d
  by_cases hdj : d ≤ j
  · rw [otce_iter_pow2_mul w j d hdj]
    have hp1 : 1 ≤ 2 ^ (j - d) := Nat.one_le_pow _ 2 (by decide)
    have hmul : w ≤ 2 ^ (j - d) * w := Nat.le_mul_of_pos_left w hp1
    omega
  · have hadd : iterShortcut d (2 ^ j * w) = iterShortcut (d - (j + 1)) (shortcutStep w) := by
      calc iterShortcut d (2 ^ j * w)
          = iterShortcut (j + (1 + (d - (j + 1)))) (2 ^ j * w) := by
            rw [show j + (1 + (d - (j + 1))) = d by omega]
        _ = iterShortcut (1 + (d - (j + 1))) (iterShortcut j (2 ^ j * w)) := iterShortcut_add _ _ _
        _ = iterShortcut (1 + (d - (j + 1))) w := by
            rw [otce_iter_pow2_mul w j j le_rfl, Nat.sub_self, pow_zero, one_mul]
        _ = iterShortcut (d - (j + 1)) (shortcutStep w) := by
            rw [iterShortcut_add]; rfl
    rw [hadd, hsc]
    exact otce_post_record_dyadic_minBound hu hM_lo hrec ht (d - (j + 1))

/-- **Unconditional Infinite Orbit-Tail `CollatzMinBound` & `#420` Extinction (`0` Premises):**
For every non-periodic Syracuse orbit `u`:
1. For every `M : ℕ`, there exists `N_M ≥ 1` such that **all** `n ≥ 1` in
   `ReachesOrbit u \ ReachesSeed (u N_M)` satisfy `CollatzMinBound M n`.
2. Consequently, via `#420`, for every `δ > 0`, there exist `N_δ ≥ 1` and `X₀ ≥ 1` such that
   for all `X ≥ X₀`, both the natural counting ratio and normalised logarithmic harmonic sum
   of `ReachesOrbit u \ ReachesSeed (u N_δ)` are `≤ δ`. -/
theorem unconditional_orbit_tail_catchment_collatzMinBound_and_density_extinction
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    (∀ M : ℕ, ∃ N_M : ℕ, 1 ≤ N_M ∧ ∀ n : ℕ, 1 ≤ n →
      ReachesOrbit u n → ¬ ReachesSeed (u N_M) n → CollatzMinBound M n) ∧
    (∀ {δ : ℝ}, 0 < δ → ∃ N_δ X₀ : ℕ, 1 ≤ N_δ ∧ 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (seedReachCount (fun n => ReachesOrbit u n ∧ ¬ ReachesSeed (u N_δ) n) X : ℝ) ≤ δ * (X : ℝ) ∧
      logHarmonicSum (fun n => ReachesOrbit u n ∧ ¬ ReachesSeed (u N_δ) n) X ≤ δ * Real.log (X : ℝ)) := by
  have hmin : ∀ M : ℕ, ∃ N_M : ℕ, 1 ≤ N_M ∧ ∀ n : ℕ, 1 ≤ n →
      ReachesOrbit u n → ¬ ReachesSeed (u N_M) n → CollatzMinBound M n := by
    intro M
    obtain ⟨N_rec, hNrec1, hB, hrec⟩ :=
      unconditional_arbitrarily_high_strict_tail_record hu 1 (max (2 * M + 2) 5)
    have hM_lo : 2 * M + 2 < u N_rec := lt_of_le_of_lt (le_max_left _ _) hB
    obtain ⟨N_star, hN_rec_star, hfan⟩ :=
      full_fan_exception_free_collatzMinBound_horizon hu M N_rec hM_lo hrec
    refine ⟨max N_star 1, le_max_right _ _, fun n hn1 ⟨s, hs⟩ hnot => ?_⟩
    let N_M := max N_star 1
    by_cases hle : s ≤ N_M
    · exfalso
      rcases hs with ⟨k, hk⟩
      have hreach_M : ReachesSeed (u N_M) n := by
        obtain ⟨Δ, hΔ⟩ := otce_orbit_step_reach hu s (N_M - s)
        rw [Nat.add_sub_cancel' hle] at hΔ
        exact ⟨k + Δ, by rw [iterShortcut_add, hk, hΔ]⟩
      exact hnot hreach_M
    · have hNM_le_s : N_M ≤ s := by omega
      have hpart := spine_increment_three_way_partition hu (le_max_right N_star 1)
        (Nat.add_sub_cancel' hNM_le_s).symm hn1 hs hnot
      rcases hpart with ⟨t, ht, hcls⟩
      have ht_mem := Finset.mem_Icc.mp ht
      have ht_rec : N_rec + 1 ≤ t := by omega
      have ht_star : N_star + 1 ≤ t := by omega
      rcases hcls with ⟨j, rfl⟩ | ⟨a, j, ha1, _, _, heq, rfl⟩ | ⟨a, hval, hreach_w⟩
      · exact otce_post_record_dyadic_minBound hu hM_lo hrec ht_rec
      · exact otce_post_record_dead_ray_minBound hu hM_lo hrec ht_rec ha1 heq
      · exact hfan t a ht_star hval n hreach_w
  refine ⟨hmin, fun {δ} hδ => ?_⟩
  obtain ⟨M₁, X₁, hX1⟩ := unconditional_tao_remark116_nat_density_zero_above_floor δ hδ
  obtain ⟨M₂, X₂, hX2⟩ := unconditional_tao_log_density_zero_above_floor δ hδ
  obtain ⟨N_δ, hN_ge1, htail_min⟩ := hmin (max M₁ M₂)
  refine ⟨N_δ, max (max X₁ X₂) 1, hN_ge1, le_max_right _ _, fun X hX => ?_⟩
  have hsub_nat :
      seedReachCount (fun n => ReachesOrbit u n ∧ ¬ ReachesSeed (u N_δ) n) X ≤
        seedReachCount (CollatzMinBound M₁) X := by
    unfold seedReachCount
    refine Finset.card_le_card fun n hn => ?_
    simp only [Finset.mem_filter] at hn ⊢
    rcases hn with ⟨hnIcc, horb, hnot⟩
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hcm := htail_min n hn1 horb hnot
    exact ⟨hnIcc, fun k => lt_of_le_of_lt (le_max_left M₁ M₂) (hcm k)⟩
  have hsub_log :
      logHarmonicSum (fun n => ReachesOrbit u n ∧ ¬ ReachesSeed (u N_δ) n) X ≤
        logHarmonicSum (CollatzMinBound M₂) X := by
    unfold logHarmonicSum
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
    simp only [Finset.mem_filter] at hn ⊢
    rcases hn with ⟨hnIcc, horb, hnot⟩
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hcm := htail_min n hn1 horb hnot
    exact ⟨hnIcc, fun k => lt_of_le_of_lt (le_max_right M₁ M₂) (hcm k)⟩
  have h1 := hX1 X ((le_max_left X₁ X₂).trans ((le_max_left _ _).trans hX))
  have h2 := hX2 X ((le_max_right X₁ X₂).trans ((le_max_left _ _).trans hX))
  exact ⟨le_trans (by exact_mod_cast hsub_nat) h1, le_trans hsub_log h2⟩

/-! ## 3. Pure Upper-Natural-Density Contrapositive of `#451` (`0` Premises) -/

/-- **Pure Upper-Natural-Density Contrapositive of `#451` (`0` Log-Density Clauses):**
For every odd `3`-coprime non-periodic seed `w ≥ 5`, if either `spineFullCesaroPot w H > ε`
or `spineFullRieszC2Pot w H > ε` infinitely often, then `ReachesSeed w` unconditionally has
strictly positive upper natural density `> δ(ε) > 0` (`C_joint` explicit from `#445`/`#451`). -/
theorem positive_riesz_or_cesaro_limsup_forces_positive_upper_nat_density
    {w : ℕ} (hw5 : 5 ≤ w) (hw_odd : w % 2 = 1) (hw3 : w % 3 ≠ 0)
    (hnp : ∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w)
    {ε : ℝ} (hε : 0 < ε)
    (hinf : ∀ H₀ : ℕ, 2 ≤ H₀ → ∃ H : ℕ, H₀ ≤ H ∧
      (ε < spineFullCesaroPot w H ∨ ε < spineFullRieszC2Pot w H)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      δ * (X : ℝ) < (seedReachCount (ReachesSeed w) X : ℝ) := by
  obtain ⟨C_joint, hCj_pos, hCj⟩ := joint_roots_wt_cancelled_optStopTerm2_bound
  let δ : ℝ := min (ε / 336) ((ε / 6) ^ 3 / C_joint)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, fun X₀ => ?_⟩
  by_contra hnone
  push Not at hnone
  obtain ⟨H₀, hH0_2, hH0_bd⟩ :=
    quantitative_upper_density_seed_riesz_c2_and_cesaro_bound w hw5 hw_odd hw3 hnp hCj_pos
      (fun R X D hX9 hD1 hDlog hsing hdisj => by
        simpa [Finset.sum_div] using (hCj R X D hX9 hD1 hDlog hsing hdisj).1)
      hε (le_max_right X₀ 1) (fun X hX => by
        have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
        have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
        exact (div_le_iff₀ hX_pos).mpr (hnone X (le_trans (le_max_left _ _) hX)))
  obtain ⟨H, hHH0, hbig⟩ := hinf H₀ hH0_2
  have hbd := hH0_bd H hHH0
  rcases hbig with hc | hr <;> linarith [hbd.1, hbd.2]

/-- **Unconditional `AlmostAllBoundedOrbits` Spine Extinction (`0` Log-Density Premises):**
Assuming solely `AlmostAllBoundedOrbits`, both `spineFullCesaroPot (u s) H → 0` and
`spineFullRieszC2Pot (u s) H → 0` along every spine node `s ≥ 1` of every non-periodic Syracuse
orbit `u`. -/
theorem almostAllBoundedOrbits_forces_every_spine_riesz_and_cesaro_zero
    (haa : AlmostAllBoundedOrbits) {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {s : ℕ} (hs : 1 ≤ s) :
    ∀ {ε : ℝ}, 0 < ε → ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      spineFullCesaroPot (u s) H ≤ ε ∧ spineFullRieszC2Pot (u s) H ≤ ε := by
  intro ε hε
  by_contra hfail
  push Not at hfail
  have hinf : ∀ H₀ : ℕ, 2 ≤ H₀ → ∃ H : ℕ, H₀ ≤ H ∧
      (ε < spineFullCesaroPot (u s) H ∨ ε < spineFullRieszC2Pot (u s) H) := by
    intro H₀ hH0
    obtain ⟨H, hHH0, hnot⟩ := hfail H₀ hH0
    exact ⟨H, hHH0, by
      by_cases hc : ε < spineFullCesaroPot (u s) H
      · exact Or.inl hc
      · exact Or.inr (hnot (not_lt.mp hc))⟩
  have hw5 := otce_orbit_ge_five hu hs
  have hw_odd := (hu.1 s).2
  have hw3 := ssb_orbit_coprime_three hu hs
  have hnp : ∀ j : ℕ, 1 ≤ j → iterShortcut j (u s) ≠ u s := fun j hj heq => by
    rcases ssb_orbit_forward_pos hu j s hj with ⟨e, k, hk1, hform⟩
    rw [hform] at heq
    have he0 : e = 0 := by
      by_contra hne
      have hev : (2 ^ e * u (s + k)) % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self 2 hne) _)
      omega
    subst he0; rw [pow_zero, one_mul] at heq
    have hk_eq := hu.2.1 heq
    omega
  obtain ⟨δ, hδ, hdens⟩ :=
    positive_riesz_or_cesaro_limsup_forces_positive_upper_nat_density hw5 hw_odd hw3 hnp hε hinf
  obtain ⟨X₀, hX0⟩ := haa (δ / 2) (by positivity)
  obtain ⟨X, hX_ge, hX_gt⟩ := hdens (max X₀ 1)
  have hX0_le : X₀ ≤ X := le_trans (le_max_left _ _) hX_ge
  have hunb_us : UnboundedOrbit (u s) := by
    intro B
    obtain ⟨N_rec, hN_ge, hB, _⟩ := unconditional_arbitrarily_high_strict_tail_record hu s B
    obtain ⟨Δ, hΔ⟩ := otce_orbit_step_reach hu s (N_rec - s)
    rw [Nat.add_sub_cancel' hN_ge] at hΔ
    exact ⟨Δ, by rw [hΔ]; exact hB⟩
  have hsub : seedReachCount (ReachesSeed (u s)) X ≤ seedReachCount UnboundedOrbit X := by
    unfold seedReachCount
    refine Finset.card_le_card fun n hn => ?_
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hreach⟩
    exact Finset.mem_filter.mpr ⟨hnIcc, unboundedOrbit_of_reachesSeed hreach hunb_us⟩
  have hle1 : (seedReachCount (ReachesSeed (u s)) X : ℝ) ≤ (seedReachCount UnboundedOrbit X : ℝ) := by
    exact_mod_cast hsub
  have hle2 : (seedReachCount UnboundedOrbit X : ℝ) ≤ (δ / 2) * (X : ℝ) := hX0 X hX0_le
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (le_max_right X₀ 1 |>.trans hX_ge)
  linarith

/-- **Principal Declaration `#457`:**
Exact `3`-way spine increment partition (`0` premises), unconditional `#420` natural and logarithmic
density extinction of the entire infinite tail catchment `ReachesOrbit u \ ReachesSeed (u N_δ)`,
pure upper-natural-density contrapositive of `#451` (eliminating `#445`'s log-density disjunction),
and `AlmostAllBoundedOrbits` spine Riesz `(C, 2)` and Cesàro extinction across every `s ≥ 1`. -/
theorem unconditional_orbit_tail_catchment_extinction_and_pure_nat_riesz_contrapositive :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {d N s n : ℕ},
      1 ≤ N → s = N + d → 1 ≤ n → ReachesSeed (u s) n → ¬ ReachesSeed (u N) n →
      ∃ t ∈ Finset.Icc (N + 1) s,
        (∃ j : ℕ, n = 2 ^ j * u t) ∨
        (∃ a j : ℕ, 1 ≤ a ∧ (2 ^ a * u t) % 3 = 1 ∧ syrPreimageChild (u t) a % 3 = 0 ∧
          3 * syrPreimageChild (u t) a + 1 = 2 ^ a * u t ∧
          n = 2 ^ j * syrPreimageChild (u t) a) ∨
        (∃ a : ℕ, isValidSideRay u hu t a ∧ ReachesSeed (syrPreimageChild (u t) a) n)) ∧
    (∀ {u : ℕ → ℕ}, IsNonperiodicSyracuseOrbit u → ∀ {δ : ℝ}, 0 < δ →
      ∃ N_δ X₀ : ℕ, 1 ≤ N_δ ∧ 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        (seedReachCount (fun n => ReachesOrbit u n ∧ ¬ ReachesSeed (u N_δ) n) X : ℝ) ≤ δ * (X : ℝ) ∧
        logHarmonicSum (fun n => ReachesOrbit u n ∧ ¬ ReachesSeed (u N_δ) n) X ≤ δ * Real.log (X : ℝ)) ∧
    (∀ {w : ℕ}, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 → (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) →
      ∀ {ε : ℝ}, 0 < ε →
      (∀ H₀ : ℕ, 2 ≤ H₀ → ∃ H : ℕ, H₀ ≤ H ∧
        (ε < spineFullCesaroPot w H ∨ ε < spineFullRieszC2Pot w H)) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
        δ * (X : ℝ) < (seedReachCount (ReachesSeed w) X : ℝ)) ∧
    (AlmostAllBoundedOrbits → ∀ {u : ℕ → ℕ}, IsNonperiodicSyracuseOrbit u →
      ∀ {s : ℕ}, 1 ≤ s → ∀ {ε : ℝ}, 0 < ε → ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
        spineFullCesaroPot (u s) H ≤ ε ∧ spineFullRieszC2Pot (u s) H ≤ ε) :=
  ⟨fun {_u} hu => spine_increment_three_way_partition hu,
   fun {_u} hu {_δ} hδ => (unconditional_orbit_tail_catchment_collatzMinBound_and_density_extinction hu).2 hδ,
   fun {_w} hw5 hwo hw3 hnp {_ε} hε hinf =>
     positive_riesz_or_cesaro_limsup_forces_positive_upper_nat_density hw5 hwo hw3 hnp hε hinf,
   fun haa {_u} hu {_s} hs {_ε} hε =>
     almostAllBoundedOrbits_forces_every_spine_riesz_and_cesaro_zero haa hu hs hε⟩

end CollatzAnalytic.OrbitTailCatchmentExtinctionAndPureNatContrapositiveCore

-- APAF Bioinformatics | OrbitTailCatchmentExtinctionAndPureNatContrapositiveCore.lean | Approved | 2026-12-16