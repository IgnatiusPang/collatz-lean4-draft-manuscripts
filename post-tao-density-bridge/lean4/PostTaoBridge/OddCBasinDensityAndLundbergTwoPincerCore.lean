/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
import PostTaoBridge.OddCCeilingAndEscapeBridgeBase
import PostTaoBridge.OddCAboveMinBackwardTreeBase
import PostTaoBridge.OddCEntryAtomPowAndDirichletCeilingCore

/-!
# Odd-`c` Basin-Density Closure Bridge & Two-Pincer Lundberg Threshold (`PT #323`, Track `W1C-T1`)

Standalone Lean `v4.36.0` structural bridge and threshold module translating two external 2026
contract interfaces into the arbitrary odd-`c` (`c ≥ 1`, `3 ∤ c`) `PostTaoBridge` framework:

1. **Naoufal El Jaouhari** (`doi:10.5281/zenodo.24143728`, `conditioned-residue-laws/`):
   the `UniformPositivePredecessorFloor` contract bounding the natural basin density of any
   `3 ∤ b` Syracuse forward minimum `b` from below by `c₀ / b`.
2. **Hiroyuki Nashida** (`doi:10.5281/zenodo.22986670`, `c = 1` fixed-barrier upper bound):
   the `UniformFixedBarrierUpperBound` contract bounding the natural density of trajectories
   avoiding a fixed barrier `M ≥ 1` from above by `K * M ^ (-c')`.

Category: **`conditional_reduction`** (NOT an unconditional theorem and NOT novel mathematics
where covered by prior work). This module is strictly a conditional bridge and threshold reduction:
it does **not** prove `UniformPositivePredecessorFloor` or `UniformFixedBarrierUpperBound` with
`c' > 1`, does **not** close the Collatz conjecture (`collatz_conjecture_closed = false`), and
does **not** close Wall 3 `Q1` (`wall3_q1_closed_ours = false`).

External attribution: **Naoufal El Jaouhari** (`doi:10.5281/zenodo.23377671`,
`doi:10.5281/zenodo.24143728`, `conditioned-residue-laws/`), **Hiroyuki Nashida**
(`doi:10.5281/zenodo.22986670`, `doi:10.5281/zenodo.22986677`), **Idris Ali Shaik**
(`SSRN 7290240`, `doi:10.2139/ssrn.7290240`, `aiXiv:2610.02411`), **Lech Mazur**
(`aiXiv:2609.01706`, ProofAtlas / `Erdos1135`), **Jaan Allikvere** (`doi:10.5281/zenodo.21499244`),
**Hexagon** (`2612.09277`), **`rStation` (`collatz_10`)**, and **Gonçalves, Greenfeld, & Madrid**
(`arXiv:2111.06170`).

Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero `PT #298`
imports, zero legacy hub imports, and zero `MeasureTheory` imports.
-/

namespace PostTaoBridge.OddCBasinDensityAndLundbergTwoPincerCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
open PostTaoBridge.OddCCeilingAndEscapeBridgeBase
open PostTaoBridge.OddCAboveMinBackwardTreeBase
open PostTaoBridge.OddCEntryAtomPowAndDirichletCeilingCore

/-! ## 1. External Contract Interfaces & Core Definitions -/

/-- El Jaouhari-style uniform positive predecessor floor (`doi:10.5281/zenodo.24143728`)
    for odd `c ≥ 1`, `3 ∤ c`, restricted to `3 ∤ b` Syracuse bottoms to exclude the
    `PT #307`/`PT #308` `3 ∣ b` singleton-basin degeneracy. -/
def UniformPositivePredecessorFloor (c : ℕ) (c₀ : ℝ) : Prop :=
  0 < c₀ ∧
  ∀ b : ℕ, IsSyrBottomC c b → b % 3 ≠ 0 →
    ∀ N : ℕ, b ≤ N →
      c₀ / (b : ℝ) ≤
        (((Finset.Ico 1 (N + 1)).filter
          (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)).card : ℝ) / (N : ℝ)

/-- Nashida-style uniform fixed-barrier tail upper bound (`doi:10.5281/zenodo.22986670`)
    generalised to odd `c ≥ 1`. Positivity `1 ≤ M` guards negative `Real.rpow`. -/
def UniformFixedBarrierUpperBound (c : ℕ) (K c' : ℝ) : Prop :=
  0 < K ∧ 0 < c' ∧
  ∀ M : ℕ, 1 ≤ M →
    ∀ N : ℕ, M ≤ N →
      natDensity {y : ℕ | ¬ LandsBelowC c M y} N ≤ K * (M : ℝ) ^ (-c')

/-- Odd Syracuse positive cycle with minimum element `m_C`. -/
def IsOddSyrCycleC (c m_C : ℕ) : Prop :=
  IsSyrBottomC c m_C ∧ ∃ p : ℕ, 1 ≤ p ∧ Nat.iterate (syrOddStepC c) p m_C = m_C

/-- Basin of attraction of a Syracuse bottom `b` under `collatzShortcutC c`. -/
def ShortcutBasinC (c b : ℕ) : Set ℕ :=
  {y : ℕ | 1 ≤ y ∧ ∃ t : ℕ, Nat.iterate (collatzShortcutC c) t y = b}

/-- Divergent odd-`c` trajectories (unbounded under `collatzShortcutC c`). -/
def DivergentSetC (c : ℕ) : Set ℕ :=
  {y : ℕ | 1 ≤ y ∧ ∀ B : ℕ, ∃ t : ℕ, B < Nat.iterate (collatzShortcutC c) t y}

/-! ## 2. Basic Orbit, Cycle, & Density Helpers -/

lemma natDensity_bounds (S : Set ℕ) (N : ℕ) : 0 ≤ natDensity S N ∧ natDensity S N ≤ 1 := by
  rw [← dirichletDensityAt_zero_eq_natDensity]
  exact dirichletDensityAt_bounds S 0 N

lemma natDensity_isBoundedUnder_ge (S : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (natDensity S) :=
  ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun N => (natDensity_bounds S N).1)⟩

lemma natDensity_isBoundedUnder_le (S : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (natDensity S) :=
  ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun N => (natDensity_bounds S N).2)⟩

lemma natDensity_isCoboundedUnder_ge (S : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (natDensity S) :=
  Filter.isCoboundedUnder_ge_of_le atTop fun N => (natDensity_bounds S N).2

lemma natDensity_isCoboundedUnder_le (S : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (natDensity S) :=
  Filter.isCoboundedUnder_le_of_le atTop fun N => (natDensity_bounds S N).1

/-- Every positive cycle minimum satisfies `m_C % 3 ≠ 0` automatically when `3 ∤ c`. -/
lemma isOddSyrCycleC_not_dvd_three {c m_C : ℕ} (hc3 : c % 3 ≠ 0)
    (hcyc : IsOddSyrCycleC c m_C) : m_C % 3 ≠ 0 := by
  obtain ⟨hbot, p, hp, hiter⟩ := hcyc
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [Function.iterate_succ_apply'] at hiter
  rw [← hiter]
  exact syrOddStepC_not_dvd_three hc3 (syrOddStepC_iterate_pos hbot.2.1 p')

private lemma exists_future_bottom_coprime3_shortcut {c x : ℕ} (hc_odd : c % 2 = 1)
    (hc3 : c % 3 ≠ 0) (hx : 1 ≤ x) :
    ∃ b : ℕ, IsSyrBottomC c b ∧ b % 3 ≠ 0 ∧
      ∃ t : ℕ, Nat.iterate (collatzShortcutC c) t x = b := by
  let xodd := oddPartC x
  have hxodd_pos : 1 ≤ xodd :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (two_pow_v2_dvd (by omega))) (Nat.two_pow_pos _)
  have hxodd_odd : xodd % 2 = 1 := div_two_pow_v2_odd (by omega)
  have hreach_xodd : Nat.iterate (collatzShortcutC c) (v2 x) x = xodd := by
    have hmul : 2 ^ v2 x * xodd = x := Nat.mul_div_cancel' (two_pow_v2_dvd (by omega))
    simpa [hmul] using iterate_collatzShortcutC_pow2_mul c (v2 x) xodd
  have hreach_x₁ : Nat.iterate (collatzShortcutC c) (v2 (3 * xodd + c) + v2 x) x =
      syrOddStepC c xodd := by
    rw [Function.iterate_add_apply, hreach_xodd]
    exact syrOddStepC_eq_shortcut_iter hc_odd hxodd_odd hxodd_pos
  obtain ⟨b, hb_bot, hb3, ⟨⟨j₀, hj₀⟩, _⟩⟩ :=
    exists_future_bottom_coprime3_of_odd hc3 hxodd_odd hxodd_pos
  obtain ⟨t₂, ht₂⟩ := syr_iterate_in_shortcut_orbit hc_odd
    (syrOddStepC_odd hxodd_pos) (syrOddStepC_pos hxodd_pos) j₀
  exact ⟨b, hb_bot, hb3, t₂ + (v2 (3 * xodd + c) + v2 x),
    by rw [Function.iterate_add_apply, hreach_x₁, ht₂, hj₀]⟩

private lemma syr_min_card_div_le_natDensity {c b N : ℕ} {T : Set ℕ}
    (himp : ∀ y : ℕ, 1 ≤ y → y % 2 = 1 → SyrReachesAsMinC c b y → y ∈ T) :
    (((Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)).card : ℝ) /
        (N : ℝ) ≤ natDensity T N := by
  unfold natDensity natCount
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun y hy => by
    obtain ⟨hyI, hy_odd, hmin⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyI, himp y (Finset.mem_Ico.mp hyI).1 hy_odd hmin⟩

private lemma mem_divergentSetC_of_reaches {c x y : ℕ}
    (hx : x ∈ DivergentSetC c) (hy : 1 ≤ y)
    (hreach : ∃ t : ℕ, Nat.iterate (collatzShortcutC c) t x = y) :
    y ∈ DivergentSetC c := by
  obtain ⟨t₀, ht₀⟩ := hreach
  refine ⟨hy, fun B => ?_⟩
  let B' := max B ((Finset.range t₀).sup (fun s => Nat.iterate (collatzShortcutC c) s x))
  obtain ⟨t, ht⟩ := hx.2 B'
  have ht_ge : t₀ ≤ t := by
    by_contra hlt
    have hle : Nat.iterate (collatzShortcutC c) t x ≤ B' :=
      (Finset.le_sup (f := fun s => Nat.iterate (collatzShortcutC c) s x)
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    omega
  refine ⟨t - t₀, ?_⟩
  have hstep : Nat.iterate (collatzShortcutC c) (t - t₀) y =
      Nat.iterate (collatzShortcutC c) t x := by
    rw [← ht₀, ← Function.iterate_add_apply, Nat.sub_add_cancel ht_ge]
  rw [hstep]
  exact lt_of_le_of_lt (le_max_left _ _) ht

private lemma mem_divergentSetC_of_reaches_target {c x y : ℕ}
    (hx : 1 ≤ x) (hy : y ∈ DivergentSetC c)
    (hreach : ∃ t : ℕ, Nat.iterate (collatzShortcutC c) t x = y) :
    x ∈ DivergentSetC c := by
  obtain ⟨t₀, ht₀⟩ := hreach
  refine ⟨hx, fun B => ?_⟩
  obtain ⟨t, ht⟩ := hy.2 B
  exact ⟨t + t₀, by rwa [Function.iterate_add_apply, ht₀]⟩

private lemma syrOddStepC_eq_of_pow2 {c x a u : ℕ} (hx : 1 ≤ x) (hu_odd : u % 2 = 1)
    (h : 3 * x + c = 2 ^ a * u) : syrOddStepC c x = u := by
  have hv_zero : v2 u = 0 := by
    by_contra hne
    have h2u : 2 ∣ u := dvd_trans (dvd_pow_self 2 hne) (two_pow_v2_dvd (by omega))
    omega
  have hv_eq : ∀ k, v2 (2 ^ k * u) = k := fun k => by
    induction k with
    | zero => simpa using hv_zero
    | succ k ih =>
      rw [pow_succ', mul_assoc, v2_two_mul (Nat.mul_pos (Nat.two_pow_pos k) (by omega)), ih]; omega
  unfold syrOddStepC
  simp only [show x ≠ 0 by omega, ↓reduceIte, h, hv_eq a,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)]

private lemma isOddSyrCycleC_of_three_cycle {c m x₁ x₂ : ℕ}
    (hm_odd : m % 2 = 1) (hm_pos : 1 ≤ m) (hmx₁ : m ≤ x₁) (hmx₂ : m ≤ x₂)
    (hs1 : syrOddStepC c m = x₁) (hs2 : syrOddStepC c x₁ = x₂) (hs3 : syrOddStepC c x₂ = m) :
    IsOddSyrCycleC c m := by
  have hmod : ∀ j : ℕ,
      (j % 3 = 0 ∧ Nat.iterate (syrOddStepC c) j m = m) ∨
      (j % 3 = 1 ∧ Nat.iterate (syrOddStepC c) j m = x₁) ∨
      (j % 3 = 2 ∧ Nat.iterate (syrOddStepC c) j m = x₂) := fun j => by
    induction j with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ⟨hm, hv⟩ | ⟨hm, hv⟩ | ⟨hm, hv⟩ <;> rw [hv]
      · exact Or.inr (Or.inl ⟨by omega, hs1⟩)
      · exact Or.inr (Or.inr ⟨by omega, hs2⟩)
      · exact Or.inl ⟨by omega, hs3⟩
  refine ⟨⟨hm_odd, hm_pos, fun j => ?_⟩, 3, by decide, ?_⟩
  · rcases hmod j with ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩
    · rw [hv]
    · rw [hv]; exact hmx₁
    · rw [hv]; exact hmx₂
  · simp [Function.iterate_succ_apply, hs1, hs2, hs3]

/-! ## 3. Theorem 1A: Basin-Density Lower Bounds & Full Closure Bridge -/

/-- **Theorem 1A.1 (`cycle_basin_lower_natDensity_ge`):**
    Under `UniformPositivePredecessorFloor c c₀`, every odd Syracuse cycle minimum `m_C`
    automatically satisfies `m_C % 3 ≠ 0`, has explicitly bounded `natDensity`, and satisfies
    `c₀ / m_C ≤ Filter.liminf (natDensity (ShortcutBasinC c m_C)) Filter.atTop`. -/
theorem cycle_basin_lower_natDensity_ge {c m_C : ℕ} {c₀ : ℝ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hfloor : UniformPositivePredecessorFloor c c₀)
    (hcyc : IsOddSyrCycleC c m_C) :
    m_C % 3 ≠ 0 ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (natDensity (ShortcutBasinC c m_C)) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (natDensity (ShortcutBasinC c m_C)) ∧
      c₀ / (m_C : ℝ) ≤ Filter.liminf (natDensity (ShortcutBasinC c m_C)) Filter.atTop := by
  have hm3 : m_C % 3 ≠ 0 := isOddSyrCycleC_not_dvd_three hc3 hcyc
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      c₀ / (m_C : ℝ) ≤ natDensity (ShortcutBasinC c m_C) N := by
    filter_upwards [Filter.eventually_ge_atTop m_C] with N hN
    exact (hfloor.2 m_C hcyc.1 hm3 N hN).trans <| syr_min_card_div_le_natDensity
      fun y hy1 hy_odd ⟨⟨j, hj⟩, _⟩ => by
        obtain ⟨t, ht⟩ := syr_iterate_in_shortcut_orbit hc_odd hy_odd hy1 j
        exact ⟨hy1, t, ht.trans hj⟩
  exact ⟨hm3, natDensity_isBoundedUnder_ge _, natDensity_isCoboundedUnder_ge _,
    Filter.le_liminf_of_le (natDensity_isCoboundedUnder_ge _) hev⟩

/-- **Theorem 1A.2 (`finite_disjoint_cycles_reciprocal_sum_le`):**
    Under `UniformPositivePredecessorFloor c c₀`, any finite set `S` of distinct odd Syracuse
    cycle minimums satisfies `∑ m ∈ S, 1 / m ≤ 1 / c₀`. -/
theorem finite_disjoint_cycles_reciprocal_sum_le {c : ℕ} {c₀ : ℝ}
    (hc3 : c % 3 ≠ 0)
    (hfloor : UniformPositivePredecessorFloor c c₀)
    (S : Finset ℕ) (hS : ∀ m ∈ S, IsOddSyrCycleC c m) :
    ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ≤ 1 / c₀ := by
  let N := max 1 (S.sup id)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let basin : ℕ → Finset ℕ := fun m =>
    (Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c m y)
  have hdisj : (S : Set ℕ).PairwiseDisjoint basin := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne (syrReachesAsMinC_unique (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2)
  have hsub : S.biUnion basin ⊆ Finset.Ico 1 (N + 1) := fun _ hy => by
    obtain ⟨_, _, hmy⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_filter.mp hmy).1
  have hcard_le : ∑ m ∈ S, ((basin m).card : ℝ) ≤ (N : ℝ) := by
    have hc : ∑ m ∈ S, (basin m).card ≤ N :=
      calc ∑ m ∈ S, (basin m).card = (S.biUnion basin).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.Ico 1 (N + 1)).card := Finset.card_le_card hsub
        _ = N := by simp
    exact_mod_cast hc
  have hsum_le : ∑ m ∈ S, c₀ / (m : ℝ) ≤ 1 :=
    calc ∑ m ∈ S, c₀ / (m : ℝ)
        ≤ ∑ m ∈ S, ((basin m).card : ℝ) / (N : ℝ) :=
          Finset.sum_le_sum fun m hm =>
            hfloor.2 m (hS m hm).1 (isOddSyrCycleC_not_dvd_three hc3 (hS m hm)) N
              ((Finset.le_sup (f := id) hm).trans (le_max_right _ _))
      _ = (∑ m ∈ S, ((basin m).card : ℝ)) / (N : ℝ) := (Finset.sum_div ..).symm
      _ ≤ (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hcard_le hN_pos.le
      _ = 1 := div_self hN_pos.ne'
  have hfact : c₀ * ∑ m ∈ S, (1 : ℝ) / (m : ℝ) = ∑ m ∈ S, c₀ / (m : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [le_div_iff₀ hfloor.1]
  linarith [hfact.trans_le hsum_le]

/-- **Theorem 1A.3 (`upper_density_basin_one_implies_full_collatz`):**
    For `c = 1`, `UniformPositivePredecessorFloor 1 c₀` plus upper natural density `1` of
    `ShortcutBasinC 1 1` forces zero non-trivial positive cycles (`m = 1`),
    `DivergentSetC 1 = ∅`, and `∀ x ≥ 1, x ∈ ShortcutBasinC 1 1`. -/
theorem upper_density_basin_one_implies_full_collatz {c₀ : ℝ}
    (hfloor : UniformPositivePredecessorFloor 1 c₀)
    (hbd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (natDensity (ShortcutBasinC 1 1)))
    (hsup : Filter.limsup (natDensity (ShortcutBasinC 1 1)) Filter.atTop = 1) :
    (∀ m : ℕ, IsOddSyrCycleC 1 m → m = 1) ∧
      DivergentSetC 1 = ∅ ∧
      (∀ x : ℕ, 1 ≤ x → x ∈ ShortcutBasinC 1 1) := by
  have _ := hbd
  have hfull : ∀ x : ℕ, 1 ≤ x → x ∈ ShortcutBasinC 1 1 := by
    intro x hx
    by_contra hnot
    obtain ⟨b, hb_bot, hb3, t, ht⟩ :=
      exists_future_bottom_coprime3_shortcut (c := 1) (by decide) (by decide) hx
    have hb_ge2 : 2 ≤ b := by
      by_contra hlt
      exact hnot ⟨hx, t, by have := hb_bot.2.1; omega⟩
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        natDensity (ShortcutBasinC 1 1) N ≤ 1 - c₀ / (b : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop b] with N hN
      have hcompl : natDensity (ShortcutBasinC 1 1)ᶜ N = 1 - natDensity (ShortcutBasinC 1 1) N := by
        rw [← dirichletDensityAt_zero_eq_natDensity, ← dirichletDensityAt_zero_eq_natDensity]
        exact dirichletDensityAt_complement (ShortcutBasinC 1 1) 0 (by have := hb_bot.2.1; omega)
      have hlb : c₀ / (b : ℝ) ≤ natDensity (ShortcutBasinC 1 1)ᶜ N :=
        (hfloor.2 b hb_bot hb3 N hN).trans <| syr_min_card_div_le_natDensity
          fun y hy1 hy_odd hmin ⟨_, s, hs⟩ => by
            have hge := (stays_above_of_syr_min (c := 1) (by decide) hy_odd hy1 hmin le_rfl).1 s
            rw [hs] at hge; omega
      linarith
    have hle := Filter.limsup_le_of_le (natDensity_isCoboundedUnder_le _) hev
    have hpos : 0 < c₀ / (b : ℝ) := div_pos hfloor.1 (by exact_mod_cast hb_bot.2.1)
    linarith
  have hno_cyc : ∀ m : ℕ, IsOddSyrCycleC 1 m → m = 1 := fun m hcyc => by
    obtain ⟨_, t, ht⟩ := hfull m hcyc.1.2.1
    have hge := (stays_above_of_syr_min (c := 1) (by decide) hcyc.1.1 hcyc.1.2.1
      ⟨⟨0, rfl⟩, hcyc.1.2.2⟩ le_rfl).1 t
    rw [ht] at hge
    exact le_antisymm hge hcyc.1.2.1
  have hno_div : DivergentSetC 1 = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hdiv
    obtain ⟨_, t₀, ht₀⟩ := hfull x hdiv.1
    have h12 : ∀ s : ℕ, Nat.iterate (collatzShortcutC 1) s 1 ≤ 2 := fun s => by
      have hpair : ∀ k : ℕ, Nat.iterate (collatzShortcutC 1) k 1 = 1 ∨
          Nat.iterate (collatzShortcutC 1) k 1 = 2 := fun k => by
        induction k with
        | zero => exact Or.inl rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with h | h <;> rw [h]
          · exact Or.inr (by decide)
          · exact Or.inl (by decide)
      rcases hpair s with h | h <;> omega
    let B := max 2 ((Finset.range t₀).sup (fun s => Nat.iterate (collatzShortcutC 1) s x))
    obtain ⟨t, ht⟩ := hdiv.2 B
    by_cases hlt : t < t₀
    · have hle : Nat.iterate (collatzShortcutC 1) t x ≤ B :=
        (Finset.le_sup (f := fun s => Nat.iterate (collatzShortcutC 1) s x)
          (Finset.mem_range.mpr hlt)).trans (le_max_right _ _)
      omega
    · have hsub : Nat.iterate (collatzShortcutC 1) t x =
          Nat.iterate (collatzShortcutC 1) (t - t₀) 1 := by
        have hstep := (Function.iterate_add_apply (collatzShortcutC 1) (t - t₀) t₀ x).symm
        rw [Nat.sub_add_cancel (by omega), ht₀] at hstep
        exact hstep.symm
      have hle : Nat.iterate (collatzShortcutC 1) t x ≤ 2 := hsub ▸ h12 (t - t₀)
      have h2B : 2 ≤ B := le_max_left _ _
      omega
  exact ⟨hno_cyc, hno_div, hfull⟩

/-- **Theorem 1A.4 (`lower_density_divergent_zero_implies_no_divergent_orbits`):**
    Under `UniformPositivePredecessorFloor c c₀`, lower natural density `0` of `DivergentSetC c`
    forces `DivergentSetC c = ∅`. -/
theorem lower_density_divergent_zero_implies_no_divergent_orbits {c : ℕ} {c₀ : ℝ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hfloor : UniformPositivePredecessorFloor c c₀)
    (hbd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (natDensity (DivergentSetC c)))
    (hinf : Filter.liminf (natDensity (DivergentSetC c)) Filter.atTop = 0) :
    DivergentSetC c = ∅ := by
  have _ := hbd
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hdiv
  obtain ⟨b, hb_bot, hb3, hreach⟩ := exists_future_bottom_coprime3_shortcut hc_odd hc3 hdiv.1
  have hb_div : b ∈ DivergentSetC c := mem_divergentSetC_of_reaches hdiv hb_bot.2.1 hreach
  have hev : ∀ᶠ N : ℕ in Filter.atTop, c₀ / (b : ℝ) ≤ natDensity (DivergentSetC c) N := by
    filter_upwards [Filter.eventually_ge_atTop b] with N hN
    exact (hfloor.2 b hb_bot hb3 N hN).trans <| syr_min_card_div_le_natDensity
      fun y hy1 hy_odd ⟨⟨j, hj⟩, _⟩ => by
        obtain ⟨t, ht⟩ := syr_iterate_in_shortcut_orbit hc_odd hy_odd hy1 j
        exact mem_divergentSetC_of_reaches_target hy1 hb_div ⟨t, ht.trans hj⟩
  have hle := Filter.le_liminf_of_le (natDensity_isCoboundedUnder_ge _) hev
  have hpos : 0 < c₀ / (b : ℝ) := div_pos hfloor.1 (by exact_mod_cast hb_bot.2.1)
  linarith

/-! ## 4. Theorem 1B: Two-Pincer Lundberg Threshold Theorem (`c' = 1`) -/

/-- **Theorem 1B (`two_pincer_lundberg_ineq_and_ceiling`):**
    Combining `UniformPositivePredecessorFloor c c₀` (El Jaouhari interface) with
    `UniformFixedBarrierUpperBound c K c'` (Nashida interface) on any non-trivial positive cycle
    minimum `N₀ ≥ 2` yields:
    1. `c₀ / (2 * N₀) ≤ K * (N₀ - 1) ^ (-c')` for all `c' > 0`, AND
    2. `N₀ ≤ 1 + (2 * K / c₀) ^ (1 / (c' - 1))` whenever `1 < c'`. -/
theorem two_pincer_lundberg_ineq_and_ceiling {c N₀ : ℕ} {c₀ K c' : ℝ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hfloor : UniformPositivePredecessorFloor c c₀)
    (hupper : UniformFixedBarrierUpperBound c K c')
    (hcyc : IsOddSyrCycleC c N₀) (hN₀ : 2 ≤ N₀) :
    c₀ / (2 * (N₀ : ℝ)) ≤ K * ((N₀ - 1 : ℕ) : ℝ) ^ (-c') ∧
      (1 < c' → (N₀ : ℝ) ≤ 1 + (2 * K / c₀) ^ (1 / (c' - 1))) := by
  have hm3 : N₀ % 3 ≠ 0 := isOddSyrCycleC_not_dvd_three hc3 hcyc
  have hstrong : c₀ / (N₀ : ℝ) ≤ K * ((N₀ - 1 : ℕ) : ℝ) ^ (-c') :=
    (hfloor.2 N₀ hcyc.1 hm3 N₀ le_rfl).trans <|
      (syr_min_card_div_le_natDensity fun _ hy1 hy_odd hmin =>
        (stays_above_of_syr_min hc_odd hy_odd hy1 hmin (Nat.sub_le N₀ 1)).2).trans
        (hupper.2.2 (N₀ - 1) (by omega) N₀ (Nat.sub_le N₀ 1))
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
  have hfirst : c₀ / (2 * (N₀ : ℝ)) ≤ K * ((N₀ - 1 : ℕ) : ℝ) ^ (-c') :=
    ((div_le_div_iff₀ (by positivity) hN₀_pos).mpr (by nlinarith [hfloor.1])).trans hstrong
  refine ⟨hfirst, fun hc'1 => ?_⟩
  set m : ℝ := ((N₀ - 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := by
    dsimp only [m]; exact_mod_cast (show 0 < N₀ - 1 by omega)
  have hN₀_eq : (N₀ : ℝ) = 1 + m := by
    dsimp only [m]; rw [Nat.cast_sub (by omega : 1 ≤ N₀), Nat.cast_one]; ring
  have hN₀_le_2m : (N₀ : ℝ) ≤ 2 * m := by
    dsimp only [m]; exact_mod_cast (show N₀ ≤ 2 * (N₀ - 1) by omega)
  have hc0_le : c₀ / (2 * m) ≤ K * m ^ (-c') :=
    ((div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * m) hN₀_pos).mpr (by nlinarith [hfloor.1])).trans hstrong
  have hmul : (c₀ / (2 * m)) * m ^ c' ≤ (K * m ^ (-c')) * m ^ c' :=
    mul_le_mul_of_nonneg_right hc0_le (Real.rpow_pos_of_pos hm_pos c').le
  have hpow_comb : m ^ (-c') * m ^ c' = 1 := by
    rw [← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero]
  have hpow_sub : m ^ c' / m = m ^ (c' - 1) := by
    rw [Real.rpow_sub hm_pos, Real.rpow_one]
  have hratio_le : m ^ (c' - 1) ≤ 2 * K / c₀ := by
    have h1 : (c₀ / 2) * m ^ (c' - 1) ≤ K := by
      have hl : (c₀ / (2 * m)) * m ^ c' = (c₀ / 2) * (m ^ c' / m) := by ring
      rw [hl, hpow_sub, mul_assoc, hpow_comb, mul_one] at hmul; exact hmul
    rw [le_div_iff₀ hfloor.1]; linarith
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hm_pos.le _) hratio_le
    (div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ c' - 1))
  have hlhs : (m ^ (c' - 1)) ^ (1 / (c' - 1)) = m := by
    rw [← Real.rpow_mul hm_pos.le, mul_one_div_cancel (by linarith : c' - 1 ≠ 0), Real.rpow_one]
  rw [hlhs] at hroot
  linarith [hN₀_eq]

/-! ## 5. Certified `3x + 5` Non-Vacuity & `c' = 1` Sharpness Witness -/

/-- Exact `3x + 5` period-`3` cycle `19 -> 31 -> 49 -> 19` with minimum `19`. -/
lemma three_x_plus_5_cycle_19 : IsOddSyrCycleC 5 19 :=
  isOddSyrCycleC_of_three_cycle (x₁ := 31) (x₂ := 49)
    (by decide) (by decide) (by decide) (by decide)
    (syrOddStepC_eq_of_pow2 (a := 1) (by decide) (by decide) (by norm_num))
    (syrOddStepC_eq_of_pow2 (a := 1) (by decide) (by decide) (by norm_num))
    (syrOddStepC_eq_of_pow2 (a := 3) (by decide) (by decide) (by norm_num))

/-- Exact `3x + 5` period-`3` cycle `23 -> 37 -> 29 -> 23` with minimum `23`. -/
lemma three_x_plus_5_cycle_23 : IsOddSyrCycleC 5 23 :=
  isOddSyrCycleC_of_three_cycle (x₁ := 37) (x₂ := 29)
    (by decide) (by decide) (by decide) (by decide)
    (syrOddStepC_eq_of_pow2 (a := 1) (by decide) (by decide) (by norm_num))
    (syrOddStepC_eq_of_pow2 (a := 2) (by decide) (by decide) (by norm_num))
    (syrOddStepC_eq_of_pow2 (a := 2) (by decide) (by decide) (by norm_num))

/-- **Sharpness & Non-Vacuity Witness (`three_x_plus_5_c1_sharpness_and_nonvacuity_witness`):**
    Disjoint `3x + 5` cycles `19` (`19 -> 31 -> 49 -> 19`) and `23` (`23 -> 37 -> 29 -> 23`),
    `19 % 3 ≠ 0 ∧ 23 % 3 ≠ 0`, basin disjointness, reused `three_x_plus_5_scaling_and_nonvacuity`,
    and universal `c' = 1` consistency (`c₀ / (2 * N₀) ≤ K * (N₀ - 1)^(-1)` for `c₀ ≤ 2 * K`). -/
theorem three_x_plus_5_c1_sharpness_and_nonvacuity_witness :
    (5 % 2 = 1 ∧ 5 % 3 ≠ 0) ∧
    IsOddSyrCycleC 5 19 ∧ IsOddSyrCycleC 5 23 ∧
    (19 % 3 ≠ 0 ∧ 23 % 3 ≠ 0) ∧
    (∀ y : ℕ, ¬ (SyrReachesAsMinC 5 19 y ∧ SyrReachesAsMinC 5 23 y)) ∧
    Disjoint (ShortcutBasinC 5 19) (ShortcutBasinC 5 23) ∧
    (IsSyrBottomC 5 5 ∧ SyrReachesAsMinC 5 5 25) ∧
    (∀ {c₀ K : ℝ} {N₀ : ℕ}, 0 < c₀ → c₀ ≤ 2 * K → 2 ≤ N₀ →
      c₀ / (2 * (N₀ : ℝ)) ≤ K * ((N₀ - 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) ∧
    ((1 / 10 : ℝ) / (2 * (19 : ℝ)) ≤ (1 : ℝ) * ((19 - 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) ∧
      (1 / 10 : ℝ) / (2 * (23 : ℝ)) ≤ (1 : ℝ) * ((23 - 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) := by
  have h19 := three_x_plus_5_cycle_19
  have h23 := three_x_plus_5_cycle_23
  have hdisj_syr : ∀ y : ℕ, ¬ (SyrReachesAsMinC 5 19 y ∧ SyrReachesAsMinC 5 23 y) :=
    fun _ ⟨h1, h2⟩ => by have := syrReachesAsMinC_unique h1 h2; omega
  have hinv_orbit : ∀ (m : ℕ) (O : Finset ℕ), m ∈ O → (∀ x ∈ O, collatzShortcutC 5 x ∈ O) →
      ∀ s : ℕ, Nat.iterate (collatzShortcutC 5) s m ∈ O := fun _ _ hm hs s => by
    induction s with
    | zero => exact hm
    | succ s ih => rw [Function.iterate_succ_apply']; exact hs _ ih
  have h19_orb := hinv_orbit 19 {19, 31, 49, 38, 76, 152} (by decide) (by decide)
  have h23_orb := hinv_orbit 23 {23, 37, 29, 58, 46, 92} (by decide) (by decide)
  have hdisj_basin : Disjoint (ShortcutBasinC 5 19) (ShortcutBasinC 5 23) :=
    Set.disjoint_left.mpr fun y ⟨_, t₁, ht₁⟩ ⟨_, t₂, ht₂⟩ => by
      rcases le_total t₁ t₂ with hle | hle
      · have hreach : Nat.iterate (collatzShortcutC 5) (t₂ - t₁) 19 = 23 := by
          have hs := (Function.iterate_add_apply (collatzShortcutC 5) (t₂ - t₁) t₁ y).symm
          rw [Nat.sub_add_cancel hle, ht₁, ht₂] at hs; exact hs
        have hm := h19_orb (t₂ - t₁)
        rw [hreach] at hm
        exact (by decide : (23 : ℕ) ∉ ({19, 31, 49, 38, 76, 152} : Finset ℕ)) hm
      · have hreach : Nat.iterate (collatzShortcutC 5) (t₁ - t₂) 23 = 19 := by
          have hs := (Function.iterate_add_apply (collatzShortcutC 5) (t₁ - t₂) t₂ y).symm
          rw [Nat.sub_add_cancel hle, ht₂, ht₁] at hs; exact hs
        have hm := h23_orb (t₁ - t₂)
        rw [hreach] at hm
        exact (by decide : (19 : ℕ) ∉ ({23, 37, 29, 58, 46, 92} : Finset ℕ)) hm
  have hc1_sharp : ∀ {c₀ K : ℝ} {N₀ : ℕ}, 0 < c₀ → c₀ ≤ 2 * K → 2 ≤ N₀ →
      c₀ / (2 * (N₀ : ℝ)) ≤ K * ((N₀ - 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
    intro c₀ K N₀ hc₀ hK hN₀
    have hm_pos : (0 : ℝ) < ((N₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N₀ - 1 by omega)
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
    have hm_le : ((N₀ - 1 : ℕ) : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast Nat.sub_le N₀ 1
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hm_pos]
    nlinarith
  have hsc := three_x_plus_5_scaling_and_nonvacuity
  exact ⟨⟨by decide, by decide⟩, h19, h23,
    ⟨isOddSyrCycleC_not_dvd_three (by decide) h19, isOddSyrCycleC_not_dvd_three (by decide) h23⟩,
    hdisj_syr, hdisj_basin, ⟨hsc.2.1, hsc.2.2.2⟩, hc1_sharp,
    ⟨hc1_sharp (by norm_num) (by norm_num) (by decide),
      hc1_sharp (by norm_num) (by norm_num) (by decide)⟩⟩

/-! ## 6. Principal Bundled Declaration (`PT #323`, `collatz_conjecture_closed = false`) -/

/-- **Principal Declaration `#323` (`odd_c_basin_density_and_lundberg_two_pincer_core`):**
    Conditional structural bridge and threshold theorem bundling El Jaouhari's
    `UniformPositivePredecessorFloor` (`doi:10.5281/zenodo.24143728`) and Nashida's
    `UniformFixedBarrierUpperBound` (`doi:10.5281/zenodo.22986670`) into the arbitrary
    odd-`c` (`3 ∤ c`) `PostTaoBridge` framework (`collatz_conjecture_closed = false`). -/
theorem odd_c_basin_density_and_lundberg_two_pincer_core :
    (∀ {c m_C : ℕ} {c₀ : ℝ}, c % 2 = 1 → c % 3 ≠ 0 →
      UniformPositivePredecessorFloor c c₀ → IsOddSyrCycleC c m_C →
      m_C % 3 ≠ 0 ∧
        Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (natDensity (ShortcutBasinC c m_C)) ∧
        Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (natDensity (ShortcutBasinC c m_C)) ∧
        c₀ / (m_C : ℝ) ≤ Filter.liminf (natDensity (ShortcutBasinC c m_C)) Filter.atTop) ∧
    (∀ {c : ℕ} {c₀ : ℝ}, c % 3 ≠ 0 → UniformPositivePredecessorFloor c c₀ →
      ∀ S : Finset ℕ, (∀ m ∈ S, IsOddSyrCycleC c m) →
        ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ≤ 1 / c₀) ∧
    (∀ {c₀ : ℝ}, UniformPositivePredecessorFloor 1 c₀ →
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (natDensity (ShortcutBasinC 1 1)) →
      Filter.limsup (natDensity (ShortcutBasinC 1 1)) Filter.atTop = 1 →
      (∀ m : ℕ, IsOddSyrCycleC 1 m → m = 1) ∧
        DivergentSetC 1 = ∅ ∧ (∀ x : ℕ, 1 ≤ x → x ∈ ShortcutBasinC 1 1)) ∧
    (∀ {c : ℕ} {c₀ : ℝ}, c % 2 = 1 → c % 3 ≠ 0 →
      UniformPositivePredecessorFloor c c₀ →
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (natDensity (DivergentSetC c)) →
      Filter.liminf (natDensity (DivergentSetC c)) Filter.atTop = 0 →
      DivergentSetC c = ∅) ∧
    (∀ {c N₀ : ℕ} {c₀ K c' : ℝ}, c % 2 = 1 → c % 3 ≠ 0 →
      UniformPositivePredecessorFloor c c₀ → UniformFixedBarrierUpperBound c K c' →
      IsOddSyrCycleC c N₀ → 2 ≤ N₀ →
      c₀ / (2 * (N₀ : ℝ)) ≤ K * ((N₀ - 1 : ℕ) : ℝ) ^ (-c') ∧
        (1 < c' → (N₀ : ℝ) ≤ 1 + (2 * K / c₀) ^ (1 / (c' - 1)))) ∧
    (IsOddSyrCycleC 5 19 ∧ IsOddSyrCycleC 5 23 ∧
      Disjoint (ShortcutBasinC 5 19) (ShortcutBasinC 5 23)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun hc hc3 hf hcyc => cycle_basin_lower_natDensity_ge hc hc3 hf hcyc,
   fun hc3 hf S hS => finite_disjoint_cycles_reciprocal_sum_le hc3 hf S hS,
   fun hf hbd hsup => upper_density_basin_one_implies_full_collatz hf hbd hsup,
   fun hc hc3 hf hbd hinf => lower_density_divergent_zero_implies_no_divergent_orbits hc hc3 hf hbd hinf,
   fun hc hc3 hf hu hcyc hN₀ => two_pincer_lundberg_ineq_and_ceiling hc hc3 hf hu hcyc hN₀,
   ⟨three_x_plus_5_c1_sharpness_and_nonvacuity_witness.2.1,
     three_x_plus_5_c1_sharpness_and_nonvacuity_witness.2.2.1,
     three_x_plus_5_c1_sharpness_and_nonvacuity_witness.2.2.2.2.2.1⟩,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCBasinDensityAndLundbergTwoPincerCore

/- APAF Bioinformatics | OddCBasinDensityAndLundbergTwoPincerCore.lean | Approved | 2026-12-29 -/
