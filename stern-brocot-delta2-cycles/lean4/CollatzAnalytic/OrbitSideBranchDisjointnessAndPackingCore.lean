/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OddSliceDyadicInversionAndMultigenKrasikovCore

/-!
# Orbit Side-Branch Disjointness & Global `o(X^(81/100))` Krasikov Packing (`Track 38B`)

Formalises Track 38B on top of `OddSliceDyadicInversionAndMultigenKrasikovCore`:

1. **`orbitLiveSideRoot` & `nonperiodic_orbit_live_sideBranch_disjoint_trees`:**
   Along every non-periodic odd Syracuse orbit `u : ℕ → ℕ`, every step `t ≥ 1` has `3 ∤ u t` and
   admits an explicit live side-branch root `w_t := orbitLiveSideRoot u t < 22 * u t` (`w_t ≠ u (t - 1)`,
   `w_t % 2 = 1`, `w_t % 3 ≠ 0`) whose backward trees `ReachesSeed w_t` (`t ≥ 1`) are pairwise
   disjoint and disjoint from `ReachesSeed 1` when `¬ ReachesSeed 1 (u 0)`.
2. **`nonperiodic_orbit_krasikov_exceptional_packing_and_sub81_closure`:**
   Sums `seed_invariant_count_k9_lower_bound` over `{t ∈ [1, N] | 22 * u t ≤ X}` to pack
   `∑ C_KL * X^(81/100) / (22 * u t)^(81/100) ≤ exceptionalNonOneCount X`, derives an
   unconditional low-orbit visit ceiling, and proves that `o(X^(81/100))` non-`1`-reaching
   density eliminates all non-trivial cycles and all unbounded orbits (`∀ n ≥ 1, ReachesSeed 1 n`).
-/

namespace CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.BackwardTreeKirchhoffAndOddCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.TriadicSyracuseSpineAndMultigenTreeCore
open CollatzAnalytic.OddSliceDyadicInversionAndMultigenKrasikovCore

/-! ## 1. Non-Periodic Syracuse Orbits & Explicit Live Side-Branch Roots -/

/-- A non-periodic odd Syracuse orbit `u : ℕ → ℕ` under compressed `3x + 1` steps. -/
def IsNonperiodicSyracuseOrbit (u : ℕ → ℕ) : Prop :=
  (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) ∧
  Function.Injective u ∧
  (∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + 1)

/-- Selects a live (`3 ∤ w`) odd parent of `u t` distinct from the orbit predecessor `u (t - 1)`. -/
def orbitLiveSideRoot (u : ℕ → ℕ) (t : ℕ) : ℕ :=
  if triadicLiveChild false (u t) ≠ u (t - 1)
  then triadicLiveChild false (u t)
  else triadicLiveChild true (u t)

/-- Count of positive integers `1 ≤ n ≤ X` not reaching `1` under `iterShortcut`. -/
noncomputable def exceptionalNonOneCount (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun n => ¬ ReachesSeed 1 n)).card

private lemma osbp_two_pow_mul_eq_odd {a b x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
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

private lemma osbp_iter_pow2_mul (y k : ℕ) :
    ∀ j : ℕ, j ≤ k → iterShortcut j (2 ^ k * y) = 2 ^ (k - j) * y
  | 0, _ => by simp [iterShortcut]
  | j + 1, hj => by
      rw [iterShortcut_succ_right, osbp_iter_pow2_mul y k j (by omega)]
      have hpos : 0 < k - j := by omega
      have hdiv2 : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
      have hev : (2 ^ (k - j) * y) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hdiv2 y)
      unfold shortcutStep; simp only [hev, ↓reduceIte]
      rw [show 2 ^ (k - j) = 2 ^ (k - (j + 1)) * 2 by rw [← pow_succ, show k - (j + 1) + 1 = k - j by omega]]
      rw [mul_right_comm, Nat.mul_div_cancel _ (by decide)]

private lemma osbp_orbit_step_iter {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) :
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
    simpa [Nat.sub_self, pow_zero, one_mul] using osbp_iter_pow2_mul (u (t + 1)) (a - 1) (a - 1) le_rfl
  exact ⟨a, ha1, hsc, hiter⟩

private lemma osbp_orbit_reaches_forward {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ∀ k t : ℕ, ReachesSeed (u (t + k)) (u t) := by
  intro k
  induction k with
  | zero => intro t; exact reachesSeed_self (u t)
  | succ k ih =>
      intro t
      rcases osbp_orbit_step_iter hu (t + k) with ⟨a, _, _, ha⟩
      exact reachesSeed_trans (ih t) ⟨a, by rwa [show t + (k + 1) = (t + k) + 1 by omega]⟩

private lemma osbp_orbit_forward_form {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ∀ s t : ℕ, ∃ e k : ℕ, (1 ≤ s → 1 ≤ k) ∧ iterShortcut s (u t) = 2 ^ e * u (t + k) := by
  intro s
  induction s with
  | zero => intro t; exact ⟨0, 0, fun h => by omega, by simp [iterShortcut]⟩
  | succ s ih =>
      intro t
      rcases ih t with ⟨e, k, hk_pos, hform⟩
      rw [iterShortcut_succ_right, hform]
      rcases e with _ | e
      · rw [pow_zero, one_mul]
        rcases osbp_orbit_step_iter hu (t + k) with ⟨a, _, hsc, _⟩
        exact ⟨a - 1, k + 1, fun _ => by omega, by rw [hsc, show t + (k + 1) = (t + k) + 1 by omega]⟩
      · have hsc : shortcutStep (2 ^ (e + 1) * u (t + k)) = 2 ^ e * u (t + k) := by
          unfold shortcutStep
          have hev : (2 ^ (e + 1) * u (t + k)) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
          simp only [hev, ↓reduceIte]; rw [pow_succ', mul_assoc]; omega
        by_cases hs0 : s = 0
        · subst hs0; simp [iterShortcut] at hform
          have hodd := (hu.1 t).2
          rcases (dvd_pow_self 2 (Nat.succ_ne_zero e)) with ⟨m, hm⟩
          rw [hm, mul_assoc] at hform
          have hmod := congrArg (· % 2) hform
          rw [Nat.mul_mod_right] at hmod; omega
        · exact ⟨e, k, fun _ => hk_pos (by omega), hsc⟩

private lemma osbp_orbit_nonperiodic_from {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (t : ℕ) : ∀ s : ℕ, 1 ≤ s → iterShortcut s (u t) ≠ u t := by
  intro s hs heq
  rcases osbp_orbit_forward_form hu s t with ⟨e, k, hk1, hform⟩
  have hk_ge : 1 ≤ k := hk1 hs
  rw [hform] at heq
  have ho := osbp_two_pow_mul_eq_odd (a := e) (b := 0) (hu.1 (t + k)).2 (hu.1 t).2 (by simpa [pow_zero, one_mul] using heq)
  have heq_t := hu.2.1 ho.1
  omega

private lemma osbp_root_step_reaches {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {t : ℕ} (ht : 1 ≤ t) :
    let w := orbitLiveSideRoot u t
    u t % 3 ≠ 0 ∧ (∀ s ≥ 1, iterShortcut s (u t) ≠ u t) ∧
    1 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧ w ≠ u (t - 1) ∧ w < 22 * u t ∧
    (∃ k : ℕ, shortcutStep w = 2 ^ k * u t) ∧ ReachesSeed (u t) w := by
  have hut1 : 1 ≤ u t := (hu.1 t).1
  have hut_odd : u t % 2 = 1 := (hu.1 t).2
  have hut3 : u t % 3 ≠ 0 := by
    rcases hu.2.2 (t - 1) with ⟨a, _, ha_eq⟩
    rw [show t - 1 + 1 = t by omega] at ha_eq
    intro h3
    have hmod : (2 ^ a * u t) % 3 = 0 := by rw [Nat.mul_mod, h3, mul_zero, Nat.zero_mod]
    rw [ha_eq] at hmod; omega
  have hnp := osbp_orbit_nonperiodic_from hu t
  have htr := live_syracuseSpineBranch_nonperiodic_and_multigen_tree 1 (u t) hut1 hut_odd hut3 hnp
  have hm := multigenSyracuseNode_growth_and_disjoint_k9_lower_bounds hut1 hut_odd hut3 hnp
  let f0 : Fin 1 → Bool := fun _ => false
  let f1 : Fin 1 → Bool := fun _ => true
  have hf01 : f0 ≠ f1 := fun h => by have := congrFun h 0; simp [f0, f1] at this
  have hnd0 : multigenSyracuseNode (u t) (List.ofFn f0) = triadicLiveChild false (u t) := by
    simp [List.ofFn_succ, multigenSyracuseNode, f0]
  have hnd1 : multigenSyracuseNode (u t) (List.ofFn f1) = triadicLiveChild true (u t) := by
    simp [List.ofFn_succ, multigenSyracuseNode, f1]
  have hne_children : triadicLiveChild false (u t) ≠ triadicLiveChild true (u t) := by
    rw [← hnd0, ← hnd1]; exact fun h => hf01 (htr.2.2.2.1 h)
  have hsp := (odd_coprime3_syracuse_spine_kirchhoff_split hut1 hut_odd hut3 hnp 3).1
  have hchild_prop : ∀ b : Bool,
      let y := triadicLiveChild b (u t)
      1 ≤ y ∧ y % 2 = 1 ∧ y % 3 ≠ 0 ∧ y < 22 * u t ∧
      (∃ k : ℕ, shortcutStep y = 2 ^ k * u t) ∧ ReachesSeed (u t) y := fun b => by
    cases b
    · have hp := htr.2.1 f0; rw [hnd0] at hp
      have hsc_e : ∃ k : ℕ, shortcutStep (triadicLiveChild false (u t)) = 2 ^ k * u t := by
        rcases hsp (triadicLiveIdx false (u t)).1 with ⟨_, _, hsc⟩
        by_cases h1 : u t % 3 = 1
        · exact ⟨2 * (triadicLiveIdx false (u t)).1 + 1, by simpa [triadicLiveChild, h1] using hsc⟩
        · exact ⟨2 * (triadicLiveIdx false (u t)).1, by simpa [triadicLiveChild, h1] using hsc⟩
      exact ⟨hp.1, hp.2.1, hp.2.2.1, (hm.1 false).2, hsc_e, hp.2.2.2.2 _ (reachesSeed_self _)⟩
    · have hp := htr.2.1 f1; rw [hnd1] at hp
      have hsc_e : ∃ k : ℕ, shortcutStep (triadicLiveChild true (u t)) = 2 ^ k * u t := by
        rcases hsp (triadicLiveIdx true (u t)).1 with ⟨_, _, hsc⟩
        by_cases h1 : u t % 3 = 1
        · exact ⟨2 * (triadicLiveIdx true (u t)).1 + 1, by simpa [triadicLiveChild, h1] using hsc⟩
        · exact ⟨2 * (triadicLiveIdx true (u t)).1, by simpa [triadicLiveChild, h1] using hsc⟩
      exact ⟨hp.1, hp.2.1, hp.2.2.1, (hm.1 true).2, hsc_e, hp.2.2.2.2 _ (reachesSeed_self _)⟩
  intro w
  by_cases h : triadicLiveChild false (u t) ≠ u (t - 1)
  · have hc := hchild_prop false
    have hw_eq : w = triadicLiveChild false (u t) := by dsimp [w, orbitLiveSideRoot]; rw [ite_eq_left]; intro hn; exact absurd hn h
    rw [hw_eq]; exact ⟨hut3, hnp, hc.1, hc.2.1, hc.2.2.1, h, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩
  · have hc := hchild_prop true
    have hw_eq : w = triadicLiveChild true (u t) := by dsimp [w, orbitLiveSideRoot]; rw [ite_eq_right]; exact fun hp => absurd hp h
    have hne' : triadicLiveChild true (u t) ≠ u (t - 1) := fun heq => hne_children (by rw [not_ne_iff.mp h, heq])
    rw [hw_eq]; exact ⟨hut3, hnp, hc.1, hc.2.1, hc.2.2.1, hne', hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩

private lemma osbp_root_forward_form {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {t : ℕ} (ht : 1 ≤ t) :
    ∀ d : ℕ, 1 ≤ d → ∃ e s : ℕ, iterShortcut d (orbitLiveSideRoot u t) = 2 ^ e * u s := by
  have hpr := osbp_root_step_reaches hu ht
  rcases hpr.2.2.2.2.2.2.2.1 with ⟨k₀, hsc⟩
  intro d hd
  have hgen : ∀ m : ℕ, iterShortcut (m + 1) (orbitLiveSideRoot u t) = iterShortcut m (2 ^ k₀ * u t) := fun m => by
    rw [show m + 1 = 1 + m by omega, iterShortcut_add]; change iterShortcut m (shortcutStep _) = _; rw [hsc]
  rw [show d = (d - 1) + 1 by omega, hgen]
  by_cases hle : d - 1 ≤ k₀
  · exact ⟨k₀ - (d - 1), t, osbp_iter_pow2_mul (u t) k₀ (d - 1) hle⟩
  · have hadd : iterShortcut (d - 1) (2 ^ k₀ * u t) = iterShortcut ((d - 1) - k₀) (u t) := calc
      iterShortcut (d - 1) (2 ^ k₀ * u t)
          = iterShortcut (k₀ + ((d - 1) - k₀)) (2 ^ k₀ * u t) := by rw [Nat.add_sub_cancel' (Nat.lt_of_not_ge hle).le]
      _ = iterShortcut ((d - 1) - k₀) (iterShortcut k₀ (2 ^ k₀ * u t)) := by rw [iterShortcut_add]
      _ = iterShortcut ((d - 1) - k₀) (u t) := by
            rw [osbp_iter_pow2_mul (u t) k₀ k₀ le_rfl, Nat.sub_self, pow_zero, one_mul]
    rcases osbp_orbit_forward_form hu ((d - 1) - k₀) t with ⟨e, k, _, hform⟩
    exact ⟨e, t + k, hadd.trans hform⟩

private lemma osbp_no_cross_reach_roots {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {t₁ t₂ d : ℕ} (ht1 : 1 ≤ t₁) (ht2 : 1 ≤ t₂) (hd : 1 ≤ d)
    (heq : iterShortcut d (orbitLiveSideRoot u t₁) = orbitLiveSideRoot u t₂) : False := by
  rcases osbp_root_forward_form hu ht1 d hd with ⟨e, s, hform⟩
  rw [hform] at heq
  rcases osbp_root_step_reaches hu ht2 with ⟨_, _, _, _, _, hne2, _, ⟨k₂, hsc2⟩, _⟩
  have he0 : e = 0 := by
    by_contra hne
    rcases (dvd_pow_self 2 hne : 2 ∣ 2 ^ e) with ⟨m, hm⟩
    have := congrArg (fun x => x % 2) heq
    rw [hm, mul_assoc] at this; omega
  subst he0; rw [pow_zero, one_mul] at heq
  rcases osbp_orbit_step_iter hu s with ⟨a, _, hscs, _⟩
  rw [← heq] at hsc2
  have hodd_eq := osbp_two_pow_mul_eq_odd (hu.1 t₂).2 (hu.1 (s + 1)).2 (hsc2.symm.trans hscs)
  have ht2_eq : t₂ = s + 1 := hu.2.1 hodd_eq.1
  have hs_eq : s = t₂ - 1 := by omega
  rw [hs_eq] at heq
  exact hne2 heq.symm

/-- **Pairwise Disjointness of Live Orbit Side-Branch Trees (`Track 38B`):**
Along any non-periodic odd Syracuse orbit `u`, `orbitLiveSideRoot u t` (`t ≥ 1`) are valid odd
coprime-to-`3` nodes `< 22 * u t` with pairwise disjoint `ReachesSeed` trees, all disjoint from
`ReachesSeed 1` whenever `¬ ReachesSeed 1 (u 0)`. -/
theorem nonperiodic_orbit_live_sideBranch_disjoint_trees {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) :
    (∀ t : ℕ, 1 ≤ t →
      u t % 3 ≠ 0 ∧ (∀ s : ℕ, 1 ≤ s → iterShortcut s (u t) ≠ u t) ∧
      1 ≤ orbitLiveSideRoot u t ∧ orbitLiveSideRoot u t % 2 = 1 ∧
      orbitLiveSideRoot u t % 3 ≠ 0 ∧ orbitLiveSideRoot u t ≠ u (t - 1) ∧
      orbitLiveSideRoot u t < 22 * u t) ∧
    (∀ t₁ t₂ : ℕ, 1 ≤ t₁ → 1 ≤ t₂ → t₁ ≠ t₂ → ∀ n : ℕ,
      ¬ (ReachesSeed (orbitLiveSideRoot u t₁) n ∧ ReachesSeed (orbitLiveSideRoot u t₂) n)) ∧
    ((¬ ReachesSeed 1 (u 0)) → ∀ t : ℕ, 1 ≤ t → ∀ n : ℕ,
      ReachesSeed (orbitLiveSideRoot u t) n → ¬ ReachesSeed 1 n) := by
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have h := osbp_root_step_reaches hu ht
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  · intro t₁ t₂ ht1 ht2 hne n ⟨⟨m₁, hm1⟩, ⟨m₂, hm2⟩⟩
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have hcross : iterShortcut (m₂ - m₁) (orbitLiveSideRoot u t₁) = orbitLiveSideRoot u t₂ := by
        rw [← hm1, ← iterShortcut_add, Nat.add_sub_cancel' hlt.le, hm2]
      exact osbp_no_cross_reach_roots hu ht1 ht2 (by omega) hcross
    · have heq : orbitLiveSideRoot u t₁ = orbitLiveSideRoot u t₂ := hm1.symm.trans hm2
      rcases (osbp_root_step_reaches hu ht1).2.2.2.2.2.2.2.1 with ⟨k₁, hk1⟩
      rcases (osbp_root_step_reaches hu ht2).2.2.2.2.2.2.2.1 with ⟨k₂, hk2⟩
      rw [heq, hk2] at hk1
      exact hne (hu.2.1 (osbp_two_pow_mul_eq_odd (hu.1 t₂).2 (hu.1 t₁).2 hk1).1.symm)
    · have hcross : iterShortcut (m₁ - m₂) (orbitLiveSideRoot u t₂) = orbitLiveSideRoot u t₁ := by
        rw [← hm2, ← iterShortcut_add, Nat.add_sub_cancel' hgt.le, hm1]
      exact osbp_no_cross_reach_roots hu ht2 ht1 (by omega) hcross
  · intro hn0 t ht n hnw ⟨m₁, hm1⟩
    have hreach_ut : ReachesSeed (u t) n := reachesSeed_trans hnw (osbp_root_step_reaches hu ht).2.2.2.2.2.2.2.2
    rcases hreach_ut with ⟨m₂, hm2⟩
    have hut_reach1 : ReachesSeed 1 (u t) := by
      rcases le_or_gt m₂ m₁ with hle | hlt
      · exact ⟨m₁ - m₂, by rw [← hm2, ← iterShortcut_add, Nat.add_sub_cancel' hle, hm1]⟩
      · have hut_mem := iterShortcut_one_mem (m₂ - m₁)
        rw [show iterShortcut (m₂ - m₁) 1 = u t by rw [← hm1, ← iterShortcut_add, Nat.add_sub_cancel' hlt.le, hm2]] at hut_mem
        have hodd := (hu.1 t).2
        rcases hut_mem with h1 | h2 <;> [exact ⟨0, by simp [iterShortcut, h1]⟩; omega]
    exact hn0 (reachesSeed_trans (by simpa using osbp_orbit_reaches_forward hu t 0) hut_reach1)

/-! ## 2. Global Exceptional-Set Krasikov Packing & `o(X^(81/100))` Collatz Closure -/

private lemma osbp_factor_two_pow_odd :
    ∀ n : ℕ, 1 ≤ n → ∃ v m : ℕ, 1 ≤ m ∧ m % 2 = 1 ∧ 2 ^ v * m = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro hn
      by_cases hev : n % 2 = 0
      · have hn2_pos : 1 ≤ n / 2 := by omega
        rcases ih (n / 2) (by omega) hn2_pos with ⟨v, m, hm1, hm_odd, hmul⟩
        refine ⟨v + 1, m, hm1, hm_odd, ?_⟩
        calc 2 ^ (v + 1) * m = 2 * (2 ^ v * m) := by rw [pow_succ']; ring
          _ = 2 * (n / 2) := by rw [hmul]
          _ = n := by omega
      · exact ⟨0, n, hn, by omega, by simp⟩

private lemma osbp_reachesOne_step_reduction {n : ℕ} (hn : 1 ≤ n) (hn1 : ¬ ReachesSeed 1 n) :
    ∃ u : ℕ, 1 ≤ u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ ¬ ReachesSeed 1 u := by
  rcases osbp_factor_two_pow_odd n hn with ⟨v2n, m, hm1, hm_odd, hm_mul⟩
  have hm_reach : ¬ ReachesSeed 1 m := fun hm1r =>
    hn1 (reachesSeed_trans ⟨v2n, by simpa [← hm_mul] using osbp_iter_pow2_mul m v2n v2n le_rfl⟩ hm1r)
  let x := 3 * m + 1
  have hx1 : 1 ≤ x := by dsimp [x]; omega
  rcases osbp_factor_two_pow_odd x hx1 with ⟨k, u, hu1, hu_odd, hu_mul⟩
  have hk1 : 1 ≤ k := by
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hpos
    · have : u = x := by simpa using hu_mul
      dsimp [x] at this; omega
    · exact hpos
  have hu3 : u % 3 ≠ 0 := by
    intro h3
    have hmul3 : (2 ^ k * u) % 3 = 0 := by rw [Nat.mul_mod, h3, mul_zero, Nat.zero_mod]
    rw [hu_mul] at hmul3; omega
  have hu_reach_m : iterShortcut k m = u := by
    rw [show k = 1 + (k - 1) by omega, iterShortcut_add]
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
    have hsc : shortcutStep m = 2 ^ (k - 1) * u := by
      unfold shortcutStep; simp only [show m % 2 ≠ 0 by omega, ↓reduceIte]
      rw [show 3 * m + 1 = x from rfl, ← hu_mul, hpow, mul_assoc, Nat.mul_div_right _ (by decide)]
    change iterShortcut (k - 1) (shortcutStep m) = u
    rw [hsc]
    simpa [Nat.sub_self, pow_zero, one_mul] using osbp_iter_pow2_mul u (k - 1) (k - 1) le_rfl
  exact ⟨u, hu1, hu_odd, hu3, fun hur => hm_reach (reachesSeed_trans ⟨k, hu_reach_m⟩ hur)⟩

private lemma osbp_packing_aux {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (hn0 : ¬ ReachesSeed 1 (u 0)) (N X : ℕ) :
    ∑ t ∈ (Finset.Icc 1 N).filter (fun t => 22 * u t ≤ X),
      ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) *
        (X : ℝ) ^ ((81 : ℝ) / 100) ≤
      (exceptionalNonOneCount X : ℝ) := by
    have hsb := nonperiodic_orbit_live_sideBranch_disjoint_trees hu
    let S := (Finset.Icc 1 N).filter (fun t => 22 * u t ≤ X)
    let A : ℕ → Finset ℕ := fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))
    have hdisj : (S : Set ℕ).PairwiseDisjoint A := fun t₁ ht1 t₂ ht2 hne =>
      Finset.disjoint_left.mpr fun n hn1 hn2 => by
        rw [Finset.mem_filter] at hn1 hn2
        exact hsb.2.1 t₁ t₂ (Finset.mem_Icc.mp (Finset.mem_filter.mp ht1).1).1
          (Finset.mem_Icc.mp (Finset.mem_filter.mp ht2).1).1 hne n ⟨hn1.2, hn2.2⟩
    have hsub : S.biUnion A ⊆ (Finset.Icc 1 X).filter (fun n => ¬ ReachesSeed 1 n) := fun n hn => by
      rcases Finset.mem_biUnion.mp hn with ⟨t, ht, hnt⟩
      rw [Finset.mem_filter] at hnt ⊢
      exact ⟨hnt.1, hsb.2.2 hn0 t (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1 n hnt.2⟩
    have hcard_pack : ∑ t ∈ S, seedReachCount (ReachesSeed (orbitLiveSideRoot u t)) X ≤ exceptionalNonOneCount X := by
      unfold seedReachCount exceptionalNonOneCount
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have hterm_le : ∀ t ∈ S,
        ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) *
            (X : ℝ) ^ ((81 : ℝ) / 100) ≤
          (seedReachCount (ReachesSeed (orbitLiveSideRoot u t)) X : ℝ) := fun t ht => by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
      have h22 : 22 * u t ≤ X := (Finset.mem_filter.mp ht).2
      have hp := hsb.1 t ht1
      have hk9 := seed_invariant_count_k9_lower_bound (reachesSeed_isBackwardClosed (orbitLiveSideRoot u t))
        hp.2.2.1 hp.2.2.2.2.1 (reachesSeed_self _) (le_trans hp.2.2.2.2.2.2.le h22)
      have hwR : ((orbitLiveSideRoot u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100) ≤ ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hp.2.2.2.2.2.2.le) (by norm_num)
      have hw_pos : 0 < ((orbitLiveSideRoot u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hp.2.2.1) _
      have hfrac := one_div_le_one_div_of_le (by positivity : 0 < (1000000 : ℝ) * 63673 * ((orbitLiveSideRoot u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))
        (mul_le_mul_of_nonneg_left hwR (by positivity))
      exact le_trans (mul_le_mul_of_nonneg_right hfrac (by positivity)) hk9
    calc ∑ t ∈ S, ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) * (X : ℝ) ^ ((81 : ℝ) / 100)
        ≤ ∑ t ∈ S, (seedReachCount (ReachesSeed (orbitLiveSideRoot u t)) X : ℝ) := Finset.sum_le_sum hterm_le
      _ ≤ (exceptionalNonOneCount X : ℝ) := by exact_mod_cast hcard_pack

/-- **Global Exceptional-Set Krasikov Packing, Low-Orbit Visit Ceiling, & `o(X^(81/100))` Closure (`Track 38B`):**
1. Packs `∑_{t ≤ N, 22*u_t ≤ X} C_KL * X^(81/100) / (22 * u_t)^(81/100) ≤ exceptionalNonOneCount X`.
2. Bounds visits `#{t ∈ [1, N] | u_t ≤ U} * M^(81/100) ≤ 10^6 * 63673 * exceptionalNonOneCount (22 * M * U)`.
3. Proves `exceptionalNonOneCount X = o(X^(81/100))` forces `∀ n ≥ 1, ReachesSeed 1 n`. -/
theorem nonperiodic_orbit_krasikov_exceptional_packing_and_sub81_closure :
    (∀ {u : ℕ → ℕ}, IsNonperiodicSyracuseOrbit u → ¬ ReachesSeed 1 (u 0) → ∀ N X : ℕ,
      ∑ t ∈ (Finset.Icc 1 N).filter (fun t => 22 * u t ≤ X),
        ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) *
          (X : ℝ) ^ ((81 : ℝ) / 100) ≤
        (exceptionalNonOneCount X : ℝ)) ∧
    (∀ {u : ℕ → ℕ}, IsNonperiodicSyracuseOrbit u → ¬ ReachesSeed 1 (u 0) → ∀ N U M : ℕ, 1 ≤ U → 1 ≤ M →
      ((((Finset.Icc 1 N).filter (fun t => u t ≤ U)).card : ℝ)) * (M : ℝ) ^ ((81 : ℝ) / 100) ≤
        (1000000 : ℝ) * (63673 : ℝ) * (exceptionalNonOneCount (22 * M * U) : ℝ)) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (exceptionalNonOneCount X : ℝ) ≤ ε * (X : ℝ) ^ ((81 : ℝ) / 100)) →
      ∀ n : ℕ, 1 ≤ n → ReachesSeed 1 n) := by
  refine ⟨fun hu hn0 N X => osbp_packing_aux hu hn0 N X, ?_, ?_⟩
  · intro u hu hn0 N U M hU1 hM1
    let X := 22 * M * U
    have hpack := osbp_packing_aux hu hn0 N X
    have hsub : (Finset.Icc 1 N).filter (fun t => u t ≤ U) ⊆ (Finset.Icc 1 N).filter (fun t => 22 * u t ≤ X) := by
      intro t ht; rw [Finset.mem_filter] at ht ⊢
      refine ⟨ht.1, ?_⟩
      calc 22 * u t ≤ 22 * U := Nat.mul_le_mul_left 22 ht.2
        _ ≤ 22 * U * M := Nat.le_mul_of_pos_right _ hM1
        _ = 22 * M * U := by ring
    have hterm_ge : ∀ t ∈ (Finset.Icc 1 N).filter (fun t => u t ≤ U),
        (M : ℝ) ^ ((81 : ℝ) / 100) / ((1000000 : ℝ) * (63673 : ℝ)) ≤
          ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) * (X : ℝ) ^ ((81 : ℝ) / 100) := by
      intro t ht
      have hut_le : u t ≤ U := (Finset.mem_filter.mp ht).2
      have hut_pos : 1 ≤ u t := (hu.1 t).1
      have hmul_le : ((22 * u t : ℕ) : ℝ) * (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by
        calc 22 * u t * M ≤ 22 * U * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 22 hut_le)
          _ = X := by dsimp [X]; ring)
      have hpow : ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100) * (M : ℝ) ^ ((81 : ℝ) / 100) ≤ (X : ℝ) ^ ((81 : ℝ) / 100) := by
        rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow (by positivity) hmul_le (by norm_num)
      have hden_pos : 0 < (1000000 : ℝ) * (63673 : ℝ) * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100) := by positivity
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hden_pos]
      calc (M : ℝ) ^ ((81 : ℝ) / 100) * ((1000000 : ℝ) * 63673 * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))
          = ((1000000 : ℝ) * 63673) * (((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100) * (M : ℝ) ^ ((81 : ℝ) / 100)) := by ring
        _ ≤ ((1000000 : ℝ) * 63673) * (X : ℝ) ^ ((81 : ℝ) / 100) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (X : ℝ) ^ ((81 : ℝ) / 100) * ((1000000 : ℝ) * 63673) := by ring
    have hsum_low : (((Finset.Icc 1 N).filter (fun t => u t ≤ U)).card : ℝ) * (M : ℝ) ^ ((81 : ℝ) / 100) / ((1000000 : ℝ) * (63673 : ℝ)) ≤
        (exceptionalNonOneCount X : ℝ) := by
      calc _ = ∑ _t ∈ (Finset.Icc 1 N).filter (fun t => u t ≤ U), ((M : ℝ) ^ ((81 : ℝ) / 100) / ((1000000 : ℝ) * (63673 : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
        _ ≤ ∑ t ∈ (Finset.Icc 1 N).filter (fun t => u t ≤ U),
              ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) * (X : ℝ) ^ ((81 : ℝ) / 100) :=
            Finset.sum_le_sum hterm_ge
        _ ≤ ∑ t ∈ (Finset.Icc 1 N).filter (fun t => 22 * u t ≤ X),
              ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) * (X : ℝ) ^ ((81 : ℝ) / 100) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ (exceptionalNonOneCount X : ℝ) := hpack
    rw [mul_comm ((1000000 : ℝ) * (63673 : ℝ))]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (1000000 : ℝ) * (63673 : ℝ))).mp hsum_low
  · intro ho n hn
    by_contra hn1
    rcases osbp_reachesOne_step_reduction hn hn1 with ⟨u, hu1, hu_odd, hu3, hu_no1⟩
    let c_u : ℝ := (1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * (u : ℝ) ^ ((81 : ℝ) / 100))
    have hcu_pos : 0 < c_u := by positivity
    rcases ho (c_u / 2) (by positivity) with ⟨X₀, hX0⟩
    let X := max X₀ u
    have hX_pos : 0 < (X : ℝ) ^ ((81 : ℝ) / 100) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 1 ≤ X)) _
    have hk9 : c_u * (X : ℝ) ^ ((81 : ℝ) / 100) ≤ (seedReachCount (ReachesSeed u) X : ℝ) :=
      seed_invariant_count_k9_lower_bound (reachesSeed_isBackwardClosed u) hu1 hu3 (reachesSeed_self u) (le_max_right X₀ u)
    have hsub : (Finset.Icc 1 X).filter (ReachesSeed u) ⊆ (Finset.Icc 1 X).filter (fun m => ¬ ReachesSeed 1 m) := by
      intro m hm; rw [Finset.mem_filter] at hm ⊢
      refine ⟨hm.1, fun hm1 => ?_⟩
      rcases hm.2 with ⟨t₁, ht1⟩; rcases hm1 with ⟨t₂, ht2⟩
      by_cases hle : t₁ ≤ t₂
      · exact hu_no1 ⟨t₂ - t₁, by rw [← ht1, ← iterShortcut_add, Nat.add_sub_cancel' hle, ht2]⟩
      · have hum := iterShortcut_one_mem (t₁ - t₂)
        rw [show iterShortcut (t₁ - t₂) 1 = u by rw [← ht2, ← iterShortcut_add, Nat.add_sub_cancel' (by omega), ht1]] at hum
        rcases hum with h1 | h2 <;> [exact hu_no1 ⟨0, by simp [iterShortcut, h1]⟩; omega]
    have hle_ex : (seedReachCount (ReachesSeed u) X : ℝ) ≤ (exceptionalNonOneCount X : ℝ) := by
      unfold seedReachCount exceptionalNonOneCount; exact_mod_cast Finset.card_le_card hsub
    have hup : (exceptionalNonOneCount X : ℝ) ≤ (c_u / 2) * (X : ℝ) ^ ((81 : ℝ) / 100) := hX0 X (le_max_left X₀ u)
    have hstrict : (c_u / 2) * (X : ℝ) ^ ((81 : ℝ) / 100) < c_u * (X : ℝ) ^ ((81 : ℝ) / 100) :=
      mul_lt_mul_of_pos_right (by linarith) hX_pos
    linarith

end CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore

-- APAF Bioinformatics | OrbitSideBranchDisjointnessAndPackingCore.lean | Approved | 2026-12-13
