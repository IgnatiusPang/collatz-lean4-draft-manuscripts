/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
import CollatzAnalytic.Tier3CNoSkippingValleyLadder

/-!
# High-Floor Unbounded Orbit Pigeonhole Packing & `X^(81/100)` Lower Bound (`Track 39B`)

Formalises Track 39B, bypassing the `DE-0107` boundary-leak obstruction of `AboveValleyReach w`:

1. **`unboundedOrbitCount` & `highFloorUnboundedCount`:**
   Global counts of positive integers `1 ≤ n ≤ X` with `UnboundedOrbit n`, and those whose
   entire forward trajectory stays everywhere above an arbitrary threshold `F`
   (`∀ s : ℕ, F ≤ iterShortcut s n`).
2. **`unbounded_orbit_pure_divergence_sideBranch_packing`:**
   Any single `UnboundedOrbit x₀` (`x₀ ≥ 1`) enters an odd Syracuse tail `u : ℕ → ℕ` staying
   strictly above `F` everywhere, with live side-branch roots `w t := orbitLiveSideRoot u t`
   (`t ≥ 1`) having pairwise-disjoint `ReachesSeed (w t)` backward trees, `w t % 3 ≠ 0`,
   `ReachesSeed (u t) (w t)`, and every strict forward step `iterShortcut d (w t)` (`1 ≤ d`)
   strictly above `F`.
3. **`unbounded_orbit_high_floor_pigeonhole_tree_exists`:**
   Among `t ∈ [1, F + K]` (`K ≥ 1`), at most `F - 1` trees `ReachesSeed (w t)` can intersect
   `[1, F)` (by injection into `Finset.Ico 1 F` via pairwise tree disjointness). Every
   surviving tree is 100% `IsBackwardCollatzClosed` (zero boundary leak!) and lies wholly inside
   `{n | UnboundedOrbit n ∧ ∀ s : ℕ, F ≤ iterShortcut s n}`.
4. **`high_floor_unbounded_pow81_lower_bound_and_tier3c_closure`:**
   Applies `seed_invariant_count_k9_lower_bound` to obtain explicit `c_F * X^(81/100)` lower
   bounds on `highFloorUnboundedCount F X` and `unboundedOrbitCount X` for every `F`, closing
   `Tier3C_NoUnboundedOrbits` from pure `o(X^(81/100))` high-floor or global unbounded density.
-/

namespace CollatzAnalytic.HighFloorUnboundedPigeonholePackingCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.BackwardTreeKirchhoffAndOddCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.TriadicSyracuseSpineAndMultigenTreeCore
open CollatzAnalytic.OddSliceDyadicInversionAndMultigenKrasikovCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore

/-! ## 1. High-Floor & Unbounded Orbit Counting Functions -/

/-- Number of integers `1 ≤ n ≤ X` with unbounded forward shortcut orbit. -/
noncomputable def unboundedOrbitCount (X : ℕ) : ℕ :=
  seedReachCount UnboundedOrbit X

/-- Number of integers `1 ≤ n ≤ X` whose unbounded orbit never drops below `F`. -/
noncomputable def highFloorUnboundedCount (F X : ℕ) : ℕ :=
  seedReachCount (fun n => UnboundedOrbit n ∧ ∀ s : ℕ, F ≤ iterShortcut s n) X

/-! ## 2. Pure-Divergence Odd Tail & Live Side-Branch Packing -/

private lemma hfp_iterShortcut_zero_eq_zero : ∀ t : ℕ, iterShortcut t 0 = 0
  | 0 => rfl
  | t + 1 => by
      have h0 : shortcutStep 0 = 0 := by unfold shortcutStep; simp
      rw [iterShortcut, h0]
      exact hfp_iterShortcut_zero_eq_zero t

private lemma hfp_shortcutStep_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ shortcutStep x := by
  unfold shortcutStep
  split_ifs with he
  · omega
  · omega

private lemma hfp_iterShortcut_pos {x : ℕ} (hx : 1 ≤ x) : ∀ t : ℕ, 1 ≤ iterShortcut t x
  | 0 => hx
  | t + 1 => by
      rw [iterShortcut_succ_right]
      exact hfp_shortcutStep_pos (hfp_iterShortcut_pos hx t)

private lemma hfp_iter_pow2_mul (y k : ℕ) :
    ∀ j : ℕ, j ≤ k → iterShortcut j (2 ^ k * y) = 2 ^ (k - j) * y
  | 0, _ => by simp [iterShortcut]
  | j + 1, hj => by
      rw [iterShortcut_succ_right, hfp_iter_pow2_mul y k j (by omega)]
      have hdiv2 : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
      have hev : (2 ^ (k - j) * y) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hdiv2 y)
      unfold shortcutStep
      simp only [hev, ↓reduceIte]
      rw [show 2 ^ (k - j) = 2 ^ (k - (j + 1)) * 2 by
        rw [← pow_succ, show k - (j + 1) + 1 = k - j by omega]]
      rw [mul_right_comm, Nat.mul_div_cancel _ (by decide)]

private lemma hfp_two_adic_split : ∀ n : ℕ, 1 ≤ n →
    ∃ e z : ℕ, 1 ≤ z ∧ z % 2 = 1 ∧ 2 ^ e * z = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n, hn, hodd, by simp⟩
    · have hhalf1 : 1 ≤ n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      rcases ih (n / 2) hhalf_lt hhalf1 with ⟨e, z, hz1, hzodd, heq⟩
      refine ⟨e + 1, z, hz1, hzodd, ?_⟩
      rw [pow_succ', mul_assoc, heq]
      omega

private lemma hfp_odd_next_step {y : ℕ} (hy1 : 1 ≤ y) (hyodd : y % 2 = 1) :
    ∃ e z : ℕ, 1 ≤ z ∧ z % 2 = 1 ∧ 2 ^ (e + 1) * z = 3 * y + 1 ∧ iterShortcut (1 + e) y = z := by
  have hv_pos : 1 ≤ (3 * y + 1) / 2 := by omega
  rcases hfp_two_adic_split ((3 * y + 1) / 2) hv_pos with ⟨e, z, hz1, hzodd, hzeq⟩
  have hmul : 2 ^ (e + 1) * z = 3 * y + 1 := by
    rw [pow_succ', mul_assoc, hzeq]
    omega
  have hiter : iterShortcut (1 + e) y = z := by
    rw [iterShortcut_add]
    have hs1 : iterShortcut 1 y = (3 * y + 1) / 2 := by
      rw [iterShortcut, iterShortcut]
      unfold shortcutStep
      have hne0 : y % 2 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
    rw [hs1, ← hzeq]
    simpa [Nat.sub_self, pow_zero, one_mul] using hfp_iter_pow2_mul z e e le_rfl
  exact ⟨e, z, hz1, hzodd, hmul, hiter⟩

private noncomputable def hfpNextOdd (y : ℕ) : ℕ :=
  if h : 1 ≤ y ∧ y % 2 = 1 then (hfp_odd_next_step h.1 h.2).choose_spec.choose else 1

private noncomputable def hfpStepDelay (y : ℕ) : ℕ :=
  if h : 1 ≤ y ∧ y % 2 = 1 then 1 + (hfp_odd_next_step h.1 h.2).choose else 1

private lemma hfp_nextOdd_spec {y : ℕ} (hy1 : 1 ≤ y) (hyodd : y % 2 = 1) :
    let z := hfpNextOdd y
    1 ≤ z ∧ z % 2 = 1 ∧ 2 ^ hfpStepDelay y * z = 3 * y + 1 ∧ iterShortcut (hfpStepDelay y) y = z := by
  dsimp only
  have h : 1 ≤ y ∧ y % 2 = 1 := ⟨hy1, hyodd⟩
  let e := (hfp_odd_next_step hy1 hyodd).choose
  let z := (hfp_odd_next_step hy1 hyodd).choose_spec.choose
  have hs := (hfp_odd_next_step hy1 hyodd).choose_spec.choose_spec
  have hde : hfpStepDelay y = 1 + e := by
    dsimp [hfpStepDelay]
    split_ifs
    rfl
  have hne : hfpNextOdd y = z := by
    dsimp [hfpNextOdd]
    split_ifs
    rfl
  rw [hde, hne]
  exact ⟨hs.1, hs.2.1, by rw [add_comm 1 e]; exact hs.2.2.1, hs.2.2.2⟩

private lemma hfp_odd_start_of_pos {z : ℕ} (hz : 1 ≤ z) :
    ∃ k u₀ : ℕ, 1 ≤ u₀ ∧ u₀ % 2 = 1 ∧ iterShortcut k z = u₀ := by
  rcases hfp_two_adic_split z hz with ⟨e, u₀, hu0_1, hu0_odd, hu0_eq⟩
  refine ⟨e, u₀, hu0_1, hu0_odd, ?_⟩
  conv_lhs => rw [← hu0_eq]
  simpa [Nat.sub_self, pow_zero, one_mul] using hfp_iter_pow2_mul u₀ e e le_rfl

private lemma hfp_unbounded_shift {x : ℕ} (hunb : UnboundedOrbit x) (k : ℕ) :
    UnboundedOrbit (iterShortcut k x) := by
  intro B
  let M := B + (Finset.range (k + 1)).sup (fun j => iterShortcut j x)
  rcases hunb M with ⟨t, ht⟩
  have hkt : k < t := by
    by_contra hle
    have hmem : t ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hsup := Finset.le_sup (f := fun j => iterShortcut j x) hmem
    omega
  refine ⟨t - k, ?_⟩
  rw [← iterShortcut_add, Nat.add_sub_cancel' hkt.le]
  omega

private lemma hfp_root_shortcutStep_eq {u : ℕ} (hu1 : 1 ≤ u) (huodd : u % 2 = 1) (hu3 : u % 3 ≠ 0)
    (hnp : ∀ s : ℕ, 1 ≤ s → iterShortcut s u ≠ u) (b : Bool) :
    ∃ k : ℕ, shortcutStep (triadicLiveChild b u) = 2 ^ k * u := by
  have hsp := (odd_coprime3_syracuse_spine_kirchhoff_split hu1 huodd hu3 hnp 3).1
  rcases hsp (triadicLiveIdx b u).1 with ⟨_, _, hsc⟩
  by_cases h1 : u % 3 = 1
  · exact ⟨2 * (triadicLiveIdx b u).1 + 1, by simpa [triadicLiveChild, h1] using hsc⟩
  · exact ⟨2 * (triadicLiveIdx b u).1, by simpa [triadicLiveChild, h1] using hsc⟩

/-- **Pure-Divergence Live Side-Branch Packing (`Track 39B`):**
Any unbounded orbit `x₀ ≥ 1` enters a non-periodic odd Syracuse tail `u` staying strictly above
`F` everywhere, with live side-branch roots `w t := orbitLiveSideRoot u t` (`t ≥ 1`) having
pairwise-disjoint `ReachesSeed` trees, `w t % 3 ≠ 0`, `ReachesSeed (u t) (w t)`, unbounded
descendants, and strict `> F` forward trajectories. -/
theorem unbounded_orbit_pure_divergence_sideBranch_packing
    {x₀ : ℕ} (hx0 : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) (F : ℕ) :
    ∃ u : ℕ → ℕ,
      IsNonperiodicSyracuseOrbit u ∧
      (∀ t s : ℕ, F < iterShortcut s (u t)) ∧
      let w := orbitLiveSideRoot u
      (∀ t : ℕ, 1 ≤ t →
        1 ≤ w t ∧ w t % 2 = 1 ∧ w t % 3 ≠ 0 ∧ w t < 22 * u t ∧
        ReachesSeed (u t) (w t) ∧ UnboundedOrbit (w t) ∧
        (∀ d : ℕ, 1 ≤ d → F < iterShortcut d (w t)) ∧
        (∀ n : ℕ, ReachesSeed (w t) n → UnboundedOrbit n)) ∧
      (∀ t₁ t₂ : ℕ, 1 ≤ t₁ → 1 ≤ t₂ → t₁ ≠ t₂ →
        ∀ n : ℕ, ¬ (ReachesSeed (w t₁) n ∧ ReachesSeed (w t₂) n)) := by
  rcases unbounded_orbit_tends_to_atTop_and_valley_mod4.1 x₀ hunb F with ⟨T₀, hT0⟩
  let z := iterShortcut T₀ x₀
  have hz1 : 1 ≤ z := hfp_iterShortcut_pos hx0 T₀
  rcases hfp_odd_start_of_pos hz1 with ⟨k₀, u₀, hu0_1, hu0_odd, hu0_eq⟩
  let u : ℕ → ℕ := Nat.rec u₀ (fun _ y => hfpNextOdd y)
  have hdelay_pos : ∀ y, 1 ≤ y → y % 2 = 1 → 1 ≤ hfpStepDelay y := fun y hy1 hyo => by
    dsimp [hfpStepDelay]; split_ifs <;> omega
  have hprops : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1 ∧ ∃ k : ℕ, iterShortcut (k₀ + k) z = u t := by
    intro t
    induction t with
    | zero => exact ⟨hu0_1, hu0_odd, 0, by simpa [u] using hu0_eq⟩
    | succ t ih =>
        rcases ih with ⟨hut1, hutodd, kt, hkt⟩
        have hs := hfp_nextOdd_spec hut1 hutodd
        have hnext : u (t + 1) = hfpNextOdd (u t) := rfl
        rw [hnext]
        refine ⟨hs.1, hs.2.1, kt + hfpStepDelay (u t), ?_⟩
        rw [← Nat.add_assoc, iterShortcut_add, hkt]
        exact hs.2.2.2
  have hshift : ∀ t : ℕ, ∃ k : ℕ, (1 ≤ t → 1 ≤ k) ∧ iterShortcut k (u 0) = u t := by
    intro t
    induction t with
    | zero => exact ⟨0, fun h => by omega, by simp [iterShortcut]⟩
    | succ t ih =>
        rcases ih with ⟨kt, _, hkt⟩
        have hut := hprops t
        have hs := hfp_nextOdd_spec hut.1 hut.2.1
        have hd1 := hdelay_pos (u t) hut.1 hut.2.1
        refine ⟨kt + hfpStepDelay (u t), fun _ => by omega, ?_⟩
        rw [iterShortcut_add, hkt]
        exact hs.2.2.2
  have hunb_u0 : UnboundedOrbit (u 0) := by
    rw [show u 0 = iterShortcut (T₀ + k₀) x₀ by rw [iterShortcut_add]; exact hu0_eq.symm]
    exact hfp_unbounded_shift hunb (T₀ + k₀)
  have hunb_u : ∀ t : ℕ, UnboundedOrbit (u t) := fun t => by
    rcases hshift t with ⟨k, _, hk⟩
    rw [← hk]
    exact hfp_unbounded_shift hunb_u0 k
  have hinj_u : Function.Injective u := by
    intro t₁ t₂ heq
    by_contra hne
    wlog hlt : t₁ < t₂ generalizing t₁ t₂ with H
    · exact H heq.symm (Ne.symm hne) (by omega)
    have hstep_from : ∀ s : ℕ, ∃ d : ℕ, 1 ≤ d ∧ iterShortcut d (u t₁) = u (t₁ + 1 + s) := by
      intro s
      induction s with
      | zero =>
          have hut := hprops t₁
          have hs := hfp_nextOdd_spec hut.1 hut.2.1
          exact ⟨hfpStepDelay (u t₁), hdelay_pos _ hut.1 hut.2.1, hs.2.2.2⟩
      | succ s ih =>
          rcases ih with ⟨d, hd, hdeq⟩
          have hut := hprops (t₁ + 1 + s)
          have hs := hfp_nextOdd_spec hut.1 hut.2.1
          exact ⟨d + hfpStepDelay (u (t₁ + 1 + s)), by omega, by
            rw [iterShortcut_add, hdeq, show t₁ + 1 + (s + 1) = (t₁ + 1 + s) + 1 by omega]
            exact hs.2.2.2⟩
    rcases hstep_from (t₂ - t₁ - 1) with ⟨S, hS1, hSeq⟩
    rw [show t₁ + 1 + (t₂ - t₁ - 1) = t₂ by omega, ← heq] at hSeq
    have hmul_cyc : ∀ q : ℕ, iterShortcut (q * S) (u t₁) = u t₁ := fun q => by
      induction q with
      | zero => simp [iterShortcut]
      | succ q ihq => rw [Nat.succ_mul, iterShortcut_add, ihq, hSeq]
    let B := (Finset.range S).sup (fun r => iterShortcut r (u t₁))
    rcases hunb_u t₁ B with ⟨m, hm⟩
    have hm_lt : iterShortcut m (u t₁) ≤ B := by
      have hdiv := Nat.div_add_mod m S
      have hmod : m % S < S := Nat.mod_lt m (by omega)
      have heqm : iterShortcut m (u t₁) = iterShortcut (m % S) (u t₁) := by
        conv_lhs => rw [← hdiv, mul_comm S (m / S), iterShortcut_add, hmul_cyc (m / S)]
      rw [heqm]
      exact Finset.le_sup (f := fun r => iterShortcut r (u t₁)) (Finset.mem_range.mpr hmod)
    omega
  have hu_step : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + 1 := fun t => by
    have hut := hprops t
    have hs := hfp_nextOdd_spec hut.1 hut.2.1
    exact ⟨hfpStepDelay (u t), hdelay_pos _ hut.1 hut.2.1, hs.2.2.1⟩
  have hu_syr : IsNonperiodicSyracuseOrbit u :=
    ⟨fun t => ⟨(hprops t).1, (hprops t).2.1⟩, hinj_u, hu_step⟩
  have hu_gt : ∀ t s : ℕ, F < iterShortcut s (u t) := fun t s => by
    rcases (hprops t).2.2 with ⟨kt, hkt⟩
    rw [← hkt, ← iterShortcut_add]
    dsimp [z]
    rw [← iterShortcut_add]
    exact hT0 (T₀ + (k₀ + kt + s)) (by omega)
  have htrees := nonperiodic_orbit_live_sideBranch_disjoint_trees hu_syr
  refine ⟨u, hu_syr, hu_gt, ?_, ?_⟩
  · intro t ht
    have ht1 := htrees.1 t ht
    have hsc : ∃ k : ℕ, shortcutStep (orbitLiveSideRoot u t) = 2 ^ k * u t := by
      rcases Classical.em (triadicLiveChild false (u t) ≠ u (t - 1)) with hb | hb
      · have htrue : orbitLiveSideRoot u t = triadicLiveChild false (u t) := by
          unfold orbitLiveSideRoot; simp [hb]
        rw [htrue]
        exact hfp_root_shortcutStep_eq (hprops t).1 (hprops t).2.1 ht1.1 ht1.2.1 false
      · have hfalse : orbitLiveSideRoot u t = triadicLiveChild true (u t) := by
          unfold orbitLiveSideRoot; simp [hb]
        rw [hfalse]
        exact hfp_root_shortcutStep_eq (hprops t).1 (hprops t).2.1 ht1.1 ht1.2.1 true
    rcases hsc with ⟨k, hk⟩
    have hreach_ut : ReachesSeed (u t) (orbitLiveSideRoot u t) := by
      refine ⟨1 + k, ?_⟩
      rw [iterShortcut_add]
      change iterShortcut k (shortcutStep (orbitLiveSideRoot u t)) = u t
      rw [hk]
      simpa [Nat.sub_self, pow_zero, one_mul] using hfp_iter_pow2_mul (u t) k k le_rfl
    have hunb_w : UnboundedOrbit (orbitLiveSideRoot u t) := by
      intro B
      rcases hunb_u t B with ⟨s, hs⟩
      refine ⟨(1 + k) + s, ?_⟩
      rw [iterShortcut_add]
      rcases hreach_ut with ⟨m, hm⟩
      have h1k : iterShortcut (1 + k) (orbitLiveSideRoot u t) = u t := by
        rw [iterShortcut_add]; change iterShortcut k (shortcutStep _) = _; rw [hk]
        simpa [Nat.sub_self, pow_zero, one_mul] using hfp_iter_pow2_mul (u t) k k le_rfl
      rw [h1k]
      exact hs
    have hfwd_gt : ∀ d : ℕ, 1 ≤ d → F < iterShortcut d (orbitLiveSideRoot u t) := fun d hd => by
      have h1_eq : iterShortcut d (orbitLiveSideRoot u t) =
          iterShortcut (d - 1) (2 ^ k * u t) := by
        conv_lhs =>
          rw [show d = 1 + (d - 1) by omega, iterShortcut_add]
          change iterShortcut (d - 1) (shortcutStep (orbitLiveSideRoot u t))
          rw [hk]
      rw [h1_eq]
      by_cases hdk : d - 1 ≤ k
      · rw [hfp_iter_pow2_mul (u t) k (d - 1) hdk]
        have h2pos : 1 ≤ 2 ^ (k - (d - 1)) := Nat.one_le_pow _ _ (by decide)
        have huF : F < u t := by simpa [iterShortcut] using hu_gt t 0
        have hm := Nat.le_mul_of_pos_left (u t) h2pos
        omega
      · have hsplit : iterShortcut (d - 1) (2 ^ k * u t) = iterShortcut (d - 1 - k) (u t) := by
          conv_lhs =>
            rw [show d - 1 = k + (d - 1 - k) by omega, iterShortcut_add,
              hfp_iter_pow2_mul (u t) k k le_rfl, Nat.sub_self, pow_zero, one_mul]
        rw [hsplit]
        exact hu_gt t (d - 1 - k)
    exact ⟨ht1.2.2.1, ht1.2.2.2.1, ht1.2.2.2.2.1, ht1.2.2.2.2.2.2, hreach_ut, hunb_w, hfwd_gt,
      fun n hn => unboundedOrbit_of_reachesSeed hn hunb_w⟩
  · exact htrees.2.1

/-! ## 3. Pigeonhole High-Floor Tree Existence (Zero Boundary Leak) -/

/-- **Pigeonhole High-Floor Backward-Tree Theorem (`Track 39B`):**
From any unbounded orbit `x₀ ≥ 1`, any floor `F : ℕ`, and any multiplicity `K ≥ 1`, among
the first `F + K` live side-branch trees at most `F - 1` intersect `[1, F)`. Hence at least
`K` pairwise-disjoint backward-closed (`IsBackwardCollatzClosed`) trees `ReachesSeed w` exist
with `w % 3 ≠ 0`, `w ≥ 1`, and `∀ n s, ReachesSeed w n → UnboundedOrbit n ∧ F ≤ iterShortcut s n`. -/
theorem unbounded_orbit_high_floor_pigeonhole_tree_exists
    {x₀ : ℕ} (hx0 : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) (F K : ℕ) (_hK : 1 ≤ K) :
    ∃ roots : Finset ℕ,
      K ≤ roots.card ∧
      (∀ w ∈ roots, 1 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧
        (∀ n : ℕ, ReachesSeed w n → UnboundedOrbit n ∧ ∀ s : ℕ, F ≤ iterShortcut s n)) ∧
      (∀ w₁ ∈ roots, ∀ w₂ ∈ roots, w₁ ≠ w₂ → ∀ n : ℕ, ¬ (ReachesSeed w₁ n ∧ ReachesSeed w₂ n)) := by
  rcases unbounded_orbit_pure_divergence_sideBranch_packing hx0 hunb F with
    ⟨u, _, _, hw_props, hw_disj⟩
  let w := orbitLiveSideRoot u
  let allT := Finset.Icc 1 (F + K)
  let p : ℕ → Prop := fun t => ∃ z ∈ Finset.Ico 1 F, ReachesSeed (w t) z
  let badT := allT.filter p
  let goodT := allT.filter (fun t => ¬ p t)
  let pickBad : ℕ → ℕ := fun t => if h : p t then h.choose else 0
  have hpick : ∀ t ∈ badT, pickBad t ∈ Finset.Ico 1 F ∧ ReachesSeed (w t) (pickBad t) :=
    fun t ht => by
      have hmem : p t := (Finset.mem_filter.mp ht).2
      dsimp [pickBad]
      simp only [hmem, ↓reduceDIte]
      exact hmem.choose_spec
  have hbad_le : badT.card ≤ (Finset.Ico 1 F).card := by
    refine Finset.card_le_card_of_injOn pickBad (fun t ht => (hpick t ht).1)
      (fun t₁ ht1 t₂ ht2 heq => ?_)
    have ha1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ht1).1
    have ha2 := Finset.mem_Icc.mp (Finset.mem_filter.mp ht2).1
    by_contra hne
    have hz1 : ReachesSeed (w t₁) (pickBad t₁) := (hpick t₁ ht1).2
    have hz2 : ReachesSeed (w t₂) (pickBad t₂) := (hpick t₂ ht2).2
    rw [← heq] at hz2
    exact hw_disj t₁ t₂ ha1.1 ha2.1 hne (pickBad t₁) ⟨hz1, hz2⟩
  have hIco_card : (Finset.Ico 1 F).card = F - 1 := Nat.card_Ico 1 F
  have hall_card : allT.card = F + K := by simp [allT, Nat.card_Icc]
  have hpart : badT.card + goodT.card = allT.card :=
    Finset.card_filter_add_card_filter_not (p := p)
  have hgood_ge : K ≤ goodT.card := by omega
  have hw_inj : ∀ t₁ ∈ goodT, ∀ t₂ ∈ goodT, w t₁ = w t₂ → t₁ = t₂ := by
    intro t₁ ht1 t₂ ht2 heq
    have ha1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ht1).1
    have ha2 := Finset.mem_Icc.mp (Finset.mem_filter.mp ht2).1
    by_contra hne
    have hself := reachesSeed_self (w t₁)
    have hself2 : ReachesSeed (w t₂) (w t₁) := heq ▸ reachesSeed_self (w t₂)
    exact hw_disj t₁ t₂ ha1.1 ha2.1 hne (w t₁) ⟨hself, hself2⟩
  refine ⟨goodT.image w, ?_, ?_, ?_⟩
  · rwa [Finset.card_image_of_injOn hw_inj]
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    have hm := Finset.mem_filter.mp ht
    have ha := Finset.mem_Icc.mp hm.1
    have hp := hw_props t ha.1
    refine ⟨hp.1, hp.2.1, hp.2.2.1, fun n hn => ⟨hp.2.2.2.2.2.2.2 n hn, fun s => ?_⟩⟩
    rcases hn with ⟨m, hm_eq⟩
    have hn1 : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0, hfp_iterShortcut_zero_eq_zero] at hm_eq
      linarith only [hp.1, hm_eq]
    by_cases hsm : s ≤ m
    · have hreach_s : ReachesSeed (w t) (iterShortcut s n) := by
        refine ⟨m - s, ?_⟩
        rw [← iterShortcut_add, Nat.add_sub_cancel' hsm, hm_eq]
      have hs_pos : 1 ≤ iterShortcut s n := hfp_iterShortcut_pos hn1 s
      by_contra hltF
      exact hm.2 ⟨iterShortcut s n, Finset.mem_Ico.mpr ⟨hs_pos, by omega⟩, hreach_s⟩
    · have hgt : 1 ≤ s - m := by omega
      have hstep : iterShortcut s n = iterShortcut (s - m) (w t) := by
        rw [← hm_eq, ← iterShortcut_add, Nat.add_sub_cancel' (by omega)]
      rw [hstep]
      exact (hp.2.2.2.2.2.2.1 (s - m) hgt).le
  · intro y₁ hy1 y₂ hy2 hne n hboth
    rcases Finset.mem_image.mp hy1 with ⟨t₁, ht1, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨t₂, ht2, rfl⟩
    have ha1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ht1).1
    have ha2 := Finset.mem_Icc.mp (Finset.mem_filter.mp ht2).1
    have hnet : t₁ ≠ t₂ := fun he => hne (congrArg w he)
    exact hw_disj t₁ t₂ ha1.1 ha2.1 hnet n hboth

/-! ## 4. High-Floor `X^(81/100)` Lower Bound & `Tier3C` Reduction -/

private lemma hfp_seedReachCount_mono {S₁ S₂ : ℕ → Prop} (hsub : ∀ n, S₁ n → S₂ n) (X : ℕ) :
    seedReachCount S₁ X ≤ seedReachCount S₂ X := by
  unfold seedReachCount
  exact Finset.card_le_card_of_injOn id
    (fun n hn => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, hsub n (Finset.mem_filter.mp hn).2⟩)
    (fun _ _ _ _ h => h)

/-- **High-Floor `X^(81/100)` Lower Bound & Pure `Tier 3C` Closures (`Track 39B`):**
1. Every `UnboundedOrbit x₀` (`x₀ ≥ 1`) forces `highFloorUnboundedCount F X ≥ c_F * X^(81/100)`
   (and `unboundedOrbitCount X ≥ c_F * X^(81/100)`) for all `F : ℕ` and all `X ≥ w_F`.
2. Any `o(X^(81/100))` bound on `highFloorUnboundedCount F X` for any single threshold `F`
   closes `Tier3C_NoUnboundedOrbits`.
3. Any `o(X^(81/100))` bound on `unboundedOrbitCount X` closes `Tier3C_NoUnboundedOrbits`. -/
theorem high_floor_unbounded_pow81_lower_bound_and_tier3c_closure :
    (∀ x₀ F : ℕ, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ w : ℕ, ∃ c : ℝ, 1 ≤ w ∧ 0 < c ∧
        ∀ X : ℕ, w ≤ X →
          c * (X : ℝ) ^ ((81 : ℝ) / 100) ≤ (highFloorUnboundedCount F X : ℝ) ∧
          (highFloorUnboundedCount F X : ℝ) ≤ (unboundedOrbitCount X : ℝ)) ∧
    ((∃ F : ℕ, ∀ c : ℝ, 0 < c → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (highFloorUnboundedCount F X : ℝ) < c * (X : ℝ) ^ ((81 : ℝ) / 100)) →
      Tier3C_NoUnboundedOrbits) ∧
    ((∀ c : ℝ, 0 < c → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (unboundedOrbitCount X : ℝ) < c * (X : ℝ) ^ ((81 : ℝ) / 100)) →
      Tier3C_NoUnboundedOrbits) := by
  have hlb : ∀ x₀ F : ℕ, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ w : ℕ, ∃ c : ℝ, 1 ≤ w ∧ 0 < c ∧
        ∀ X : ℕ, w ≤ X →
          c * (X : ℝ) ^ ((81 : ℝ) / 100) ≤ (highFloorUnboundedCount F X : ℝ) ∧
          (highFloorUnboundedCount F X : ℝ) ≤ (unboundedOrbitCount X : ℝ) := by
    intro x₀ F hx0 hunb
    rcases unbounded_orbit_high_floor_pigeonhole_tree_exists hx0 hunb F 1 le_rfl with
      ⟨roots, hcard1, hroots, _⟩
    have hne : roots.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨w, hw_mem⟩
    have hwp := hroots w hw_mem
    let c : ℝ := 1 / ((1000000 : ℝ) * (63673 : ℝ) * (w : ℝ) ^ ((81 : ℝ) / 100))
    have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hwp.1
    have hc_pos : 0 < c := by dsimp [c]; positivity
    refine ⟨w, c, hwp.1, hc_pos, fun X hX => ?_⟩
    have htree_lb := seed_invariant_count_k9_lower_bound
      (reachesSeed_isBackwardClosed w) hwp.1 hwp.2.2.1 (reachesSeed_self w) hX
    have h1 : (seedReachCount (ReachesSeed w) X : ℝ) ≤ (highFloorUnboundedCount F X : ℝ) :=
      Nat.cast_le.mpr (hfp_seedReachCount_mono (fun n hn => hwp.2.2.2 n hn) X)
    have h2 : (highFloorUnboundedCount F X : ℝ) ≤ (unboundedOrbitCount X : ℝ) :=
      Nat.cast_le.mpr (hfp_seedReachCount_mono (fun _ h => h.1) X)
    exact ⟨htree_lb.trans h1, h2⟩
  refine ⟨hlb, ?_, ?_⟩
  · rintro ⟨F, ho⟩ x₀ hx0
    by_contra hunb
    push Not at hunb
    rcases hlb x₀ F hx0 hunb with ⟨w, c, _, hc_pos, hX_bd⟩
    rcases ho c hc_pos with ⟨X₀, hX0⟩
    let X := max w X₀
    have hlow := (hX_bd X (le_max_left w X₀)).1
    have hupp := hX0 X (le_max_right w X₀)
    linarith
  · intro ho x₀ hx0
    by_contra hunb
    push Not at hunb
    rcases hlb x₀ 1 hx0 hunb with ⟨w, c, _, hc_pos, hX_bd⟩
    rcases ho c hc_pos with ⟨X₀, hX0⟩
    let X := max w X₀
    have hlow := (hX_bd X (le_max_left w X₀)).1.trans (hX_bd X (le_max_left w X₀)).2
    have hupp := hX0 X (le_max_right w X₀)
    linarith

end CollatzAnalytic.HighFloorUnboundedPigeonholePackingCore

-- APAF Bioinformatics | HighFloorUnboundedPigeonholePackingCore.lean | Approved | 2026-12-13
