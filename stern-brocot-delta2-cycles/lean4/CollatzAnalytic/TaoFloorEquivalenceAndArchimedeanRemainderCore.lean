/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LogDensityTreePackingAndCarryLockCore

/-!
# Tao (2019) Floor Equivalence, Cofinite Disjoint Trees, & Real `3x - 1` Remainder (`Track 42B`)

Advances Track 41B unconditionally across two structural bridges toward `Tier 3C`:

1. **`tao_almost_all_iff_floor_log_density_vanishes`:**
   Proves the exact unconditional equivalence `TaoAlmostAllArbitrarilySmall ↔ TaoLogDensityZeroAboveFloor`:
   logarithmic-density vanishing along arbitrary slowly growing functions `f(n) → ∞` (Tao 2019,
   Theorem 1.1) is equivalent to vanishing logarithmic density above every constant floor `M`.
2. **`unbounded_orbit_forces_cofinite_disjoint_trees_above_every_floor` &
   `tao_2019_plus_uniform_live_tree_log_density_closes_tier3c`:**
   Every unbounded orbit places all but at most `M` of its pairwise-disjoint live side-branch trees
   `ReachesSeed (orbitLiveSideRoot u t)` strictly inside `CollatzMinBound M`, closing `Tier 3C`
   directly from `TaoAlmostAllArbitrarilySmall` + `UniformLowerLogDensityEveryLiveTree`.
3. **`harmonic_convergence_forces_archimedean_limit_and_real_3x_minus_1_remainder`:**
   Every harmonic-convergent Syracuse orbit (`∑ 1/u_t ≤ C`) defines a converging Mahler-type series
   `α(u) = u₀ + (1/3) ∑ 2^(S_t)/3^t ∈ (u₀, K_carry u₀]` whose scaled remainder
   `R_N = α(u) · 3^N / 2^(S_N) - u_N > 1/3` satisfies the exact real `3x - 1` recurrence
   `2^(a_N) R_(N+1) = 3 R_N - 1`, exponential step cap `2^(a_N) < 9 R_N - 3`, floor identity
   `R_N < 1 → ⌊α · 3^N / 2^(S_N)⌋ = u_N ∧ a_N ≤ 2`, and `∑ 1 / R_t = +∞`.
-/

namespace CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.HighFloorUnboundedPigeonholePackingCore
open CollatzAnalytic.MultiTreeHighFloorSeriesAndHarmonicBarrierCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore

/-! ## 1. Tao (2019) Logarithmic-Density Floor Equivalence -/

/-- All Collatz shortcut iterates of `n` remain strictly above `M`. -/
def CollatzMinBound (M n : ℕ) : Prop :=
  ∀ k : ℕ, M < iterShortcut k n

/-- Vanishing logarithmic density above every fixed Collatz floor `M`. -/
def TaoLogDensityZeroAboveFloor : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    logHarmonicSum (CollatzMinBound M) X ≤ ε * Real.log (X : ℝ)

/-- **Tao (2019) Theorem 1.1 Log-Density Formulation:**
For every divergent function `f(n) → ∞`, the set `{n : ∀ k, f n < iterShortcut k n}`
has logarithmic density `0`. -/
def TaoAlmostAllArbitrarilySmall : Prop :=
  ∀ f : ℕ → ℕ, (∀ M : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → M ≤ f n) →
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      logHarmonicSum (fun n => CollatzMinBound (f n) n) X ≤ ε * Real.log (X : ℝ)

/-- Uniform positive lower logarithmic density across all live (`3 ∤ w`) odd seed backward trees. -/
def UniformLowerLogDensityEveryLiveTree : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w : ℕ, 1 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → c₀ * Real.log (X : ℝ) ≤ logHarmonicSum (ReachesSeed w) X

private lemma tfea_logHarmonicSum_split {P Q : ℕ → Prop} (N₀ X : ℕ)
    (himpl : ∀ n ∈ Finset.Icc 1 X, P n → n ≤ N₀ ∨ Q n) :
    logHarmonicSum P X ≤ (N₀ : ℝ) + logHarmonicSum Q X := by
  unfold logHarmonicSum
  have hsub : (Finset.Icc 1 X).filter P ⊆ Finset.Icc 1 N₀ ∪ (Finset.Icc 1 X).filter Q := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rcases himpl n hn.1 hn.2 with hle | hq
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn.1).1, hle⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn.1, hq⟩)
  have h1 : ∑ n ∈ (Finset.Icc 1 X).filter P, (1 : ℝ) / (n : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N₀ ∪ (Finset.Icc 1 X).filter Q, (1 : ℝ) / (n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hui := Finset.sum_union_inter (s₁ := Finset.Icc 1 N₀) (s₂ := (Finset.Icc 1 X).filter Q)
    (f := fun n => (1 : ℝ) / (n : ℝ))
  have hinter_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N₀ ∩ (Finset.Icc 1 X).filter Q, (1 : ℝ) / (n : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h3 : ∑ n ∈ Finset.Icc 1 N₀, (1 : ℝ) / (n : ℝ) ≤ (N₀ : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 N₀, (1 : ℝ) / (n : ℝ)
        ≤ ∑ _n ∈ Finset.Icc 1 N₀, (1 : ℝ) := Finset.sum_le_sum fun n hn => by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            exact (div_le_one (by positivity)).mpr hn1
      _ = (N₀ : ℝ) := by simp [Nat.card_Icc]
  linarith only [h1, hui, hinter_nn, h3]

private noncomputable def tfeaStep (ε : ℝ)
    (hbad : ∀ M X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧ ε * Real.log (X : ℝ) < logHarmonicSum (CollatzMinBound M) X)
    (m prev : ℕ) : ℕ :=
  (hbad (m + 1) (max (prev + 1) (Nat.ceil (Real.exp (4 * (prev : ℝ) / ε)) + 3))).choose

private noncomputable def tfeaSeqX (ε : ℝ)
    (hbad : ∀ M X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧ ε * Real.log (X : ℝ) < logHarmonicSum (CollatzMinBound M) X) :
    ℕ → ℕ
  | 0 => 3
  | m + 1 => tfeaStep ε hbad m (tfeaSeqX ε hbad m)

private lemma tfeaSeqX_spec (ε : ℝ)
    (hbad : ∀ M X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧ ε * Real.log (X : ℝ) < logHarmonicSum (CollatzMinBound M) X)
    (m : ℕ) :
    max (tfeaSeqX ε hbad m + 1) (Nat.ceil (Real.exp (4 * (tfeaSeqX ε hbad m : ℝ) / ε)) + 3) ≤
      tfeaSeqX ε hbad (m + 1) ∧
    ε * Real.log (tfeaSeqX ε hbad (m + 1) : ℝ) <
      logHarmonicSum (CollatzMinBound (m + 1)) (tfeaSeqX ε hbad (m + 1)) := by
  change max (tfeaSeqX ε hbad m + 1) (Nat.ceil (Real.exp (4 * (tfeaSeqX ε hbad m : ℝ) / ε)) + 3) ≤
      tfeaStep ε hbad m (tfeaSeqX ε hbad m) ∧
    ε * Real.log (tfeaStep ε hbad m (tfeaSeqX ε hbad m) : ℝ) <
      logHarmonicSum (CollatzMinBound (m + 1)) (tfeaStep ε hbad m (tfeaSeqX ε hbad m))
  unfold tfeaStep
  exact (hbad (m + 1) (max (tfeaSeqX ε hbad m + 1)
    (Nat.ceil (Real.exp (4 * (tfeaSeqX ε hbad m : ℝ) / ε)) + 3))).choose_spec

/-- **Unconditional Tao (2019) Floor Equivalence (`Track 42B`):**
`TaoAlmostAllArbitrarilySmall` is equivalent to `TaoLogDensityZeroAboveFloor`. -/
theorem tao_almost_all_iff_floor_log_density_vanishes :
    TaoAlmostAllArbitrarilySmall ↔ TaoLogDensityZeroAboveFloor := by
  constructor
  · intro htao
    by_contra hnot
    unfold TaoLogDensityZeroAboveFloor at hnot
    push Not at hnot
    rcases hnot with ⟨ε, hε_pos, hbad⟩
    let seqX := tfeaSeqX ε hbad
    have hseq_lt : ∀ m : ℕ, seqX m < seqX (m + 1) := fun m =>
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans (tfeaSeqX_spec ε hbad m).1)
    have hseq_mono : Monotone seqX := monotone_nat_of_le_succ fun m => (hseq_lt m).le
    have hseq_gt : ∀ n : ℕ, n < seqX n := by
      intro n
      induction n with
      | zero => change 0 < tfeaSeqX ε hbad 0; unfold tfeaSeqX; omega
      | succ k ih => exact lt_of_le_of_lt ih (hseq_lt k)
    let f : ℕ → ℕ := fun n => Nat.find (p := fun m => n ≤ seqX m) ⟨n, (hseq_gt n).le⟩
    have hf_lim : ∀ M : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → M ≤ f n := by
      intro M
      refine ⟨seqX M + 1, fun n hn => ?_⟩
      by_contra hlt
      have hfm : f n ≤ M := by omega
      have hn_le : n ≤ seqX (f n) := Nat.find_spec (p := fun m => n ≤ seqX m) ⟨n, (hseq_gt n).le⟩
      have hxm : seqX (f n) ≤ seqX M := hseq_mono hfm
      omega
    have hf_eq : ∀ m n : ℕ, seqX m < n → n ≤ seqX (m + 1) → f n = m + 1 := by
      intro m n hlo hhi
      have hle : f n ≤ m + 1 := Nat.find_min' (p := fun k => n ≤ seqX k) ⟨n, (hseq_gt n).le⟩ hhi
      have hgt : m < f n := by
        by_contra hm
        have hfm : f n ≤ m := by omega
        have hn_le : n ≤ seqX (f n) := Nat.find_spec (p := fun k => n ≤ seqX k) ⟨n, (hseq_gt n).le⟩
        have hxm : seqX (f n) ≤ seqX m := hseq_mono hfm
        omega
      omega
    obtain ⟨X₀, hX0⟩ := htao f hf_lim (ε / 2) (by linarith)
    let m := X₀ + 1
    let X := seqX (m + 1)
    have hX_ge : X₀ ≤ X := by
      have := hseq_gt (m + 1)
      dsimp [X, m] at *; omega
    have h_ub := hX0 X hX_ge
    have h_lb := (tfeaSeqX_spec ε hbad m).2
    have hsplit := tfea_logHarmonicSum_split (P := CollatzMinBound (m + 1))
      (Q := fun n => CollatzMinBound (f n) n) (seqX m) X fun n hn hp => by
      by_cases hn_le : n ≤ seqX m
      · exact Or.inl hn_le
      · right
        have hfeq : f n = m + 1 := hf_eq m n (by omega) (Finset.mem_Icc.mp hn).2
        rwa [hfeq]
    have hprev_le : (seqX m : ℝ) ≤ (ε / 4) * Real.log (X : ℝ) := by
      have hce : Real.exp (4 * (seqX m : ℝ) / ε) ≤ (X : ℝ) :=
        (Nat.le_ceil _).trans (by
          dsimp [seqX, X]
          exact_mod_cast le_trans (Nat.le_add_right _ 3) ((le_max_right _ _).trans (tfeaSeqX_spec ε hbad m).1))
      have hlg := Real.log_le_log (Real.exp_pos _) hce
      rw [Real.log_exp] at hlg
      have h1 : (seqX m : ℝ) = (ε / 4) * (4 * (seqX m : ℝ) / ε) := by field_simp [hε_pos.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left hlg (by positivity)
    linarith only [h_ub, h_lb, hsplit, hprev_le]
  · intro hfloor f hf_lim ε hε_pos
    obtain ⟨M, X₁, hX1⟩ := hfloor (ε / 2) (by linarith)
    obtain ⟨N₀, hN0⟩ := hf_lim M
    let X_exp := Nat.ceil (Real.exp (2 * (N₀ : ℝ) / ε)) + 3
    refine ⟨max X₁ X_exp, fun X hX => ?_⟩
    have hX_1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
    have hX_exp : X_exp ≤ X := le_trans (le_max_right _ _) hX
    have h1 := hX1 X hX_1
    have hsplit := tfea_logHarmonicSum_split (P := fun n => CollatzMinBound (f n) n)
      (Q := CollatzMinBound M) N₀ X fun n _ hp => by
      by_cases hlt : n < N₀
      · exact Or.inl hlt.le
      · right
        have hMn := hN0 n (by omega)
        exact fun k => lt_of_le_of_lt hMn (hp k)
    have hN0_le : (N₀ : ℝ) ≤ (ε / 2) * Real.log (X : ℝ) := by
      have hce_nat : Nat.ceil (Real.exp (2 * (N₀ : ℝ) / ε)) ≤ X := by dsimp [X_exp] at hX_exp; omega
      have hce : Real.exp (2 * (N₀ : ℝ) / ε) ≤ (X : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hce_nat)
      have hlg := Real.log_le_log (Real.exp_pos _) hce
      rw [Real.log_exp] at hlg
      have h_eq : (N₀ : ℝ) = (ε / 2) * (2 * (N₀ : ℝ) / ε) := by field_simp [hε_pos.ne']
      rw [h_eq]
      exact mul_le_mul_of_nonneg_left hlg (by positivity)
    linarith only [h1, hsplit, hN0_le]

/-! ## 2. Cofinite Disjoint Floor-Free Trees & Tao (2019) `Tier 3C` Closure -/

private lemma tfea_iterShortcut_zero : ∀ k : ℕ, iterShortcut k 0 = 0
  | 0 => rfl
  | k + 1 => by
      rw [iterShortcut_succ_right, tfea_iterShortcut_zero k]
      simp [shortcutStep]

/-- **Cofinite Floor-Free Disjoint Side-Branch Packing (`Track 42B`):**
For every `UnboundedOrbit x₀` (`x₀ ≥ 1`) and EVERY floor `M : ℕ`, there exists a pure-divergence
Syracuse orbit `u` (`iterShortcut s (u t) > 2 * M + 2`) and a finite exceptional index set `F_M`
(`F_M.card ≤ M`) such that for every `t ≥ 1, t ∉ F_M`, the live root `w_t := orbitLiveSideRoot u t`
has `w_t % 2 = 1`, `w_t % 3 ≠ 0`, and its entire backward tree `ReachesSeed w_t` is contained in
`CollatzMinBound M`. -/
theorem unbounded_orbit_forces_cofinite_disjoint_trees_above_every_floor
    {x₀ : ℕ} (hx0 : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) (M : ℕ) :
    ∃ u : ℕ → ℕ,
      IsNonperiodicSyracuseOrbit u ∧
      (∀ t s : ℕ, 2 * M + 2 < iterShortcut s (u t)) ∧
      ∃ F_M : Finset ℕ, F_M.card ≤ M ∧
        ∀ t : ℕ, 1 ≤ t → t ∉ F_M →
          let w := orbitLiveSideRoot u t
          1 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧
          ∀ n : ℕ, ReachesSeed w n → CollatzMinBound M n := by
  rcases unbounded_orbit_pure_divergence_sideBranch_packing hx0 hunb (2 * M + 2) with
    ⟨u, hu_np, hgt_u, hroots, hdisj⟩
  let F_M : Finset ℕ := (Finset.Icc 1 M).biUnion fun y =>
    if h : ∃ t : ℕ, 1 ≤ t ∧ ReachesSeed (orbitLiveSideRoot u t) y then {h.choose} else ∅
  have hcard : F_M.card ≤ M := by
    calc F_M.card ≤ ∑ _y ∈ Finset.Icc 1 M, 1 := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun y _ => by
            split_ifs <;> simp)
      _ = M := by simp [Nat.card_Icc]
  refine ⟨u, hu_np, hgt_u, F_M, hcard, fun t ht htnot => ?_⟩
  have hr := hroots t ht
  have hw_floor : ∀ d : ℕ, M < iterShortcut d (orbitLiveSideRoot u t) := fun d => by
    cases d with
    | zero =>
        have h1 := hr.2.2.2.2.2.2.1 1 le_rfl
        have hsc : iterShortcut 1 (orbitLiveSideRoot u t) = shortcutStep (orbitLiveSideRoot u t) := rfl
        rw [hsc] at h1
        have hodd : orbitLiveSideRoot u t % 2 ≠ 0 := by omega
        unfold shortcutStep at h1
        simp only [hodd, ↓reduceIte] at h1
        have hw0 : iterShortcut 0 (orbitLiveSideRoot u t) = orbitLiveSideRoot u t := rfl
        rw [hw0]
        omega
    | succ d' =>
        exact lt_trans (by omega : M < 2 * M + 2) (hr.2.2.2.2.2.2.1 (d' + 1) (Nat.succ_pos d'))
  refine ⟨hr.1, hr.2.1, hr.2.2.1, fun n ⟨k₀, hk0⟩ k => ?_⟩
  by_cases hk : k₀ ≤ k
  · have heq : iterShortcut k n = iterShortcut (k - k₀) (orbitLiveSideRoot u t) := by
      rw [← hk0, ← iterShortcut_add, Nat.add_sub_cancel' hk]
    rw [heq]
    exact hw_floor (k - k₀)
  · by_contra hle
    let y := iterShortcut k n
    have hyM : y ≤ M := by dsimp [y]; omega
    have hy_reach : ReachesSeed (orbitLiveSideRoot u t) y :=
      ⟨k₀ - k, by dsimp [y]; rw [← hk0, ← iterShortcut_add, Nat.add_sub_cancel' (by omega)]⟩
    have hy1 : 1 ≤ y := by
      rcases eq_or_lt_of_le (Nat.zero_le y) with hy0 | hpos
      · exfalso
        rcases hy_reach with ⟨s, hs⟩
        rw [← hy0, tfea_iterShortcut_zero s] at hs
        have := hr.1
        omega
      · exact hpos
    have hex : ∃ t' : ℕ, 1 ≤ t' ∧ ReachesSeed (orbitLiveSideRoot u t') y := ⟨t, ht, hy_reach⟩
    have hch := hex.choose_spec
    have heq_t : hex.choose = t := by
      by_contra hne
      exact hdisj hex.choose t hch.1 ht hne y ⟨hch.2, hy_reach⟩
    apply htnot
    refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_Icc.mpr ⟨hy1, hyM⟩, ?_⟩
    simp only [hex, ↓reduceDIte, Finset.mem_singleton, heq_t]

/-- **Tao (2019) + Uniform Live-Tree Lower Log-Density Closes `Tier 3C` (`Track 42B`):** -/
theorem tao_2019_plus_uniform_live_tree_log_density_closes_tier3c
    (htao : TaoAlmostAllArbitrarilySmall) (hunif : UniformLowerLogDensityEveryLiveTree)
    {x₀ : ℕ} (hx0 : 1 ≤ x₀) : ¬ UnboundedOrbit x₀ := by
  intro hunb
  obtain ⟨c₀, hc0_pos, hc0_tree⟩ := hunif
  obtain ⟨M, X₁, hX1⟩ := (tao_almost_all_iff_floor_log_density_vanishes.mp htao) (c₀ / 2) (by linarith)
  rcases unbounded_orbit_forces_cofinite_disjoint_trees_above_every_floor hx0 hunb M with
    ⟨u, _, _, F_M, hcard, htrees⟩
  have hnon : (Finset.Icc 1 (M + 1) \ F_M).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hc := (Finset.card_le_card hemp).trans hcard
    rw [Nat.card_Icc] at hc
    omega
  rcases hnon with ⟨t, ht⟩
  rw [Finset.mem_sdiff, Finset.mem_Icc] at ht
  rcases htrees t ht.1.1 ht.2 with ⟨hw1, hw2, hw3, hsub⟩
  let w := orbitLiveSideRoot u t
  obtain ⟨X₂, hX2⟩ := hc0_tree w hw1 hw2 hw3
  let X := max (max X₁ X₂) 3
  have hlo := hX2 X (le_trans (le_max_right _ _) (le_max_left _ _))
  have hhi := hX1 X (le_trans (le_max_left _ _) (le_max_left _ _))
  have hle : logHarmonicSum (ReachesSeed w) X ≤ logHarmonicSum (CollatzMinBound M) X := by
    unfold logHarmonicSum
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hsub n hn.2⟩
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  linarith only [hlo, hhi, hle, mul_lt_mul_of_pos_right (by linarith : c₀ / 2 < c₀) hlogX]

/-! ## 3. Exact Syracuse Archimedean Limit `α(u)` & Real `3x - 1` Remainder `R_N` -/

/-- Exact scaled Syracuse affine recurrence identity. -/
theorem syracuse_affine_sum_identity {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ∀ N : ℕ,
      (2 : ℝ) ^ (∑ t ∈ Finset.range N, syrExp u hu t) * (u N : ℝ) / (3 : ℝ) ^ N =
        (u 0 : ℝ) + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N,
          (2 : ℝ) ^ (∑ i ∈ Finset.range t, syrExp u hu i) / (3 : ℝ) ^ t
  | 0 => by simp
  | N + 1 => by
      have ih := syracuse_affine_sum_identity hu N
      obtain ⟨_, hstep⟩ := syrExp_spec hu N
      have hstR : (2 : ℝ) ^ syrExp u hu N * (u (N + 1) : ℝ) = 3 * (u N : ℝ) + 1 := by exact_mod_cast hstep
      let S_N := ∑ t ∈ Finset.range N, syrExp u hu t
      rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_add]
      have hpow_split : (2 : ℝ) ^ S_N * (2 : ℝ) ^ syrExp u hu N * (u (N + 1) : ℝ) / (3 : ℝ) ^ (N + 1) =
          (2 : ℝ) ^ S_N * (u N : ℝ) / (3 : ℝ) ^ N + (1 / 3 : ℝ) * ((2 : ℝ) ^ S_N / (3 : ℝ) ^ N) := by
        rw [mul_assoc, hstR, pow_succ]
        field_simp [(by positivity : (3 : ℝ) ^ N ≠ 0)]
      rw [hpow_split, ih]
      ring

/-- Mahler-type Archimedean limit `α(u) = u₀ + (1/3) ∑_{t=0}^∞ 2^(S_t) / 3^t`. -/
noncomputable def syrArchimedeanLimit (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) : ℝ :=
  (u 0 : ℝ) + (1 / 3 : ℝ) * ∑' t : ℕ,
    (2 : ℝ) ^ (∑ i ∈ Finset.range t, syrExp u hu i) / (3 : ℝ) ^ t

/-- Exact scaled remainder `R_N = α(u) · 3^N / 2^(S_N) - u_N`. -/
noncomputable def syrArchimedeanRemainder (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) : ℝ :=
  syrArchimedeanLimit u hu * ((3 : ℝ) ^ N / (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i)) - (u N : ℝ)

private noncomputable def syrRatioTerm (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) : ℝ :=
  (2 : ℝ) ^ (∑ i ∈ Finset.range t, syrExp u hu i) / (3 : ℝ) ^ t

private lemma tfea_tail_tsum_split {a : ℕ → ℝ} (ha : Summable a) :
    ∀ N : ℕ, ∑ t ∈ Finset.range N, a t + ∑' k : ℕ, a (N + k) = ∑' t : ℕ, a t
  | 0 => by simp
  | N + 1 => by
      have ih := tfea_tail_tsum_split ha N
      have hsumN : Summable (fun k => a (N + k)) := ha.comp_injective (fun _ _ h => by omega)
      have hts := hsumN.tsum_eq_zero_add
      have hcon : (fun k => a (N + (k + 1))) = fun k => a (N + 1 + k) :=
        funext fun k => congrArg a (by omega)
      rw [hcon] at hts
      simp only [Nat.add_zero] at hts
      rw [Finset.sum_range_succ]
      linarith only [ih, hts]

private lemma tfea_tail_gt_head {a : ℕ → ℝ} (ha : Summable a) (hpos : ∀ t : ℕ, 0 < a t) (N : ℕ) :
    a N < ∑' k : ℕ, a (N + k) := by
  have hsumN : Summable (fun k => a (N + k)) := ha.comp_injective (fun _ _ h => by omega)
  have hts := hsumN.tsum_eq_zero_add
  have hcon : (fun k => a (N + (k + 1))) = fun k => a (N + 1 + k) :=
    funext fun k => congrArg a (by omega)
  rw [hcon] at hts
  simp only [Nat.add_zero] at hts
  have hsum1 : Summable (fun k => a (N + 1 + k)) := ha.comp_injective (fun _ _ h => by omega)
  have h01 : a (N + 1) = ∑ k ∈ Finset.range 1, a (N + 1 + k) := by simp
  have hle := hsum1.sum_le_tsum (Finset.range 1) (fun k _ => (hpos _).le)
  have hp0 := hpos (N + 1)
  linarith only [hts, h01, hle, hp0]

private lemma tfea_weierstrass_prod_ge (y : ℕ → ℝ) (hy : ∀ i : ℕ, 0 ≤ y i ∧ y i ≤ 1) :
    ∀ n : ℕ, 1 - ∑ i ∈ Finset.range n, y i ≤ ∏ i ∈ Finset.range n, (1 - y i)
  | 0 => by simp
  | n + 1 => by
      have ih := tfea_weierstrass_prod_ge y hy n
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hy0 := (hy n).1
      have hy1 := (hy n).2
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range n, y i := Finset.sum_nonneg fun i _ => (hy i).1
      have h1 : (1 - ∑ i ∈ Finset.range n, y i) * (1 - y n) ≤
          (∏ i ∈ Finset.range n, (1 - y i)) * (1 - y n) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have h2 : 1 - (∑ i ∈ Finset.range n, y i + y n) ≤ (1 - ∑ i ∈ Finset.range n, y i) * (1 - y n) := by
        nlinarith only [hy0, hsum_nn]
      exact h2.trans h1

private lemma tfea_remainder_tail_formula {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (hsum : Summable (syrRatioTerm u hu)) (N : ℕ) :
    syrArchimedeanRemainder u hu N =
      (1 / 3 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i)) *
        ∑' k : ℕ, syrRatioTerm u hu (N + k) := by
  have hts : ∑' t : ℕ, syrRatioTerm u hu t =
      ∑ t ∈ Finset.range N, syrRatioTerm u hu t + ∑' k : ℕ, syrRatioTerm u hu (N + k) :=
    (tfea_tail_tsum_split hsum N).symm
  have hid := syracuse_affine_sum_identity hu N
  have hlim : syrArchimedeanLimit u hu =
      (u 0 : ℝ) + (1 / 3 : ℝ) * ∑' t : ℕ, syrRatioTerm u hu t := rfl
  unfold syrArchimedeanRemainder
  rw [hlim, hts]
  have hid' : (u 0 : ℝ) + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, syrRatioTerm u hu t =
      (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i) * (u N : ℝ) / (3 : ℝ) ^ N := hid.symm
  have h1 : (u 0 : ℝ) + (1 / 3 : ℝ) *
        (∑ t ∈ Finset.range N, syrRatioTerm u hu t + ∑' k : ℕ, syrRatioTerm u hu (N + k)) =
      (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i) * (u N : ℝ) / (3 : ℝ) ^ N +
        (1 / 3 : ℝ) * ∑' k : ℕ, syrRatioTerm u hu (N + k) := by
    linarith only [hid']
  rw [h1]
  field_simp [(by positivity : (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i) ≠ 0),
    (by positivity : (3 : ℝ) ^ N ≠ 0)]
  ring

private lemma tfea_remainder_step {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) :
    (2 : ℝ) ^ syrExp u hu N * syrArchimedeanRemainder u hu (N + 1) =
      3 * syrArchimedeanRemainder u hu N - 1 := by
  obtain ⟨_, hstep⟩ := syrExp_spec hu N
  have hstR : (2 : ℝ) ^ syrExp u hu N * (u (N + 1) : ℝ) = 3 * (u N : ℝ) + 1 := by exact_mod_cast hstep
  unfold syrArchimedeanRemainder
  rw [Finset.sum_range_succ, pow_add, pow_add, pow_one]
  have h2a_ne : (2 : ℝ) ^ syrExp u hu N ≠ 0 := by positivity
  have h2S_ne : (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i) ≠ 0 := by positivity
  calc (2 : ℝ) ^ syrExp u hu N *
        (syrArchimedeanLimit u hu *
            ((3 : ℝ) ^ N * 3 / ((2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i) * (2 : ℝ) ^ syrExp u hu N)) -
          (u (N + 1) : ℝ))
      = 3 * (syrArchimedeanLimit u hu * ((3 : ℝ) ^ N / (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i))) -
          (2 : ℝ) ^ syrExp u hu N * (u (N + 1) : ℝ) := by
        field_simp [h2a_ne, h2S_ne]
    _ = 3 * (syrArchimedeanLimit u hu * ((3 : ℝ) ^ N / (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i)) - (u N : ℝ)) - 1 := by
        linarith only [hstR]

private lemma tfea_harm_div {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (hsum : Summable (syrRatioTerm u hu)) (B : ℝ) :
    ∃ N : ℕ, B ≤ ∑ t ∈ Finset.range N, (1 : ℝ) / syrArchimedeanRemainder u hu t := by
  let S : ℕ → ℕ := fun N => ∑ i ∈ Finset.range N, syrExp u hu i
  let T : ℕ → ℝ := fun N => ∑' k : ℕ, syrRatioTerm u hu (N + k)
  let R := syrArchimedeanRemainder u hu
  have ha_pos : ∀ t : ℕ, 0 < syrRatioTerm u hu t := fun t => by unfold syrRatioTerm; positivity
  have hT_gt : ∀ N : ℕ, syrRatioTerm u hu N < T N := tfea_tail_gt_head hsum ha_pos
  have hR_gt : ∀ N : ℕ, (1 / 3 : ℝ) < R N := fun N => by
    dsimp [R]; rw [tfea_remainder_tail_formula hu hsum N]
    have hmul := mul_lt_mul_of_pos_left (hT_gt N)
      (by positivity : 0 < (1 / 3 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N))
    have hid : (1 / 3 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) * syrRatioTerm u hu N = 1 / 3 := by
      unfold syrRatioTerm
      dsimp [S]
      field_simp [(by positivity : (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i) ≠ 0),
        (by positivity : (3 : ℝ) ^ N ≠ 0)]
    change 1 / 3 < (1 / 3 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) * T N
    linarith only [hmul, hid]
  let y : ℕ → ℝ := fun t => 1 / (3 * R t)
  have hy_bounds : ∀ t : ℕ, 0 ≤ y t ∧ y t ≤ 1 := fun t => by
    have hgt := hR_gt t
    exact ⟨by dsimp [y]; positivity, by dsimp [y]; rw [div_le_one (by linarith)]; linarith⟩
  have hT_step : ∀ N : ℕ, T (N + 1) = (1 - y N) * T N := fun N => by
    have hsumN : Summable (fun k => syrRatioTerm u hu (N + k)) := hsum.comp_injective (fun _ _ h => by omega)
    have hsplit : T N = syrRatioTerm u hu N + T (N + 1) := by
      have hts := hsumN.tsum_eq_zero_add
      have hcon : (fun k => syrRatioTerm u hu (N + (k + 1))) = fun k => syrRatioTerm u hu (N + 1 + k) :=
        funext fun k => congrArg (syrRatioTerm u hu) (by omega)
      rw [hcon] at hts
      simp only [Nat.add_zero] at hts
      exact hts
    have hTN_pos : 0 < T N := (ha_pos N).trans (hT_gt N)
    have hRe := tfea_remainder_tail_formula hu hsum N
    have h3RN : 3 * R N = ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) * T N := by linarith only [hRe]
    have hyT : y N * T N = syrRatioTerm u hu N := by
      dsimp [y]; rw [h3RN]; unfold syrRatioTerm; dsimp [S]
      field_simp [(by positivity : (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i) ≠ 0),
        (by positivity : (3 : ℝ) ^ N ≠ 0), hTN_pos.ne']
    linarith only [hsplit, hyT]
  have hT_prod : ∀ M n : ℕ, T (M + n) = (∏ i ∈ Finset.range n, (1 - y (M + i))) * T M := by
    intro M n
    induction n with
    | zero => simp
    | succ n ih => rw [← add_assoc, hT_step (M + n), ih, Finset.prod_range_succ]; ring
  have hT_tend0 : Tendsto T atTop (nhds 0) := by
    have hsub : ∀ N : ℕ, T N = (∑' t : ℕ, syrRatioTerm u hu t) - ∑ t ∈ Finset.range N, syrRatioTerm u hu t :=
      fun N => by linarith only [tfea_tail_tsum_split hsum N]
    have htc : Tendsto (fun _ : ℕ => ∑' t : ℕ, syrRatioTerm u hu t) atTop (nhds (∑' t : ℕ, syrRatioTerm u hu t)) :=
      tendsto_const_nhds
    have ht := htc.sub hsum.hasSum.tendsto_sum_nat
    rw [sub_self] at ht
    exact ht.congr (fun N => (hsub N).symm)
  have hblock : ∀ M : ℕ, ∃ n : ℕ, 1 / 2 ≤ ∑ i ∈ Finset.range n, y (M + i) := fun M => by
    have hTM_pos : 0 < T M := (ha_pos M).trans (hT_gt M)
    obtain ⟨N₁, hN1⟩ := Metric.tendsto_atTop.mp hT_tend0 (T M / 2) (by linarith)
    have hdist := hN1 (M + N₁) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_pos ((ha_pos (M + N₁)).trans (hT_gt (M + N₁)))] at hdist
    have hprod_le : ∏ i ∈ Finset.range N₁, (1 - y (M + i)) ≤ 1 / 2 := by
      have hmul : (∏ i ∈ Finset.range N₁, (1 - y (M + i))) * T M ≤ (1 / 2 : ℝ) * T M := by
        rw [← hT_prod M N₁]; linarith only [hdist]
      exact le_of_mul_le_mul_right hmul hTM_pos
    have hw := tfea_weierstrass_prod_ge (fun i => y (M + i)) (fun i => hy_bounds (M + i)) N₁
    exact ⟨N₁, by linarith only [hw, hprod_le]⟩
  have hstep_k : ∀ k : ℕ, ∃ N : ℕ, (k : ℝ) / 2 ≤ ∑ t ∈ Finset.range N, y t := fun k => by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
        obtain ⟨M, hM⟩ := ih
        obtain ⟨n, hn⟩ := hblock M
        refine ⟨M + n, ?_⟩
        rw [Finset.sum_range_add]
        push_cast; linarith only [hM, hn]
  obtain ⟨N, hN⟩ := hstep_k (Nat.ceil (2 * max B 0))
  have hk_le : B ≤ (Nat.ceil (2 * max B 0) : ℝ) / 2 := by
    have h1 : 2 * max B 0 ≤ (Nat.ceil (2 * max B 0) : ℝ) := Nat.le_ceil _
    linarith only [h1, le_max_left B 0]
  have hy_le : ∑ t ∈ Finset.range N, y t ≤ ∑ t ∈ Finset.range N, (1 : ℝ) / R t :=
    Finset.sum_le_sum fun t _ => div_le_div_of_nonneg_left zero_le_one (by linarith only [hR_gt t])
      (by linarith only [hR_gt t])
  exact ⟨N, hk_le.trans (hN.trans hy_le)⟩

/-- **Archimedean Limit & Real `3x - 1` Remainder Theorem (`Track 42B`):**
From ANY `∑_{t=1}^N 1/u_t ≤ C` along a non-periodic Syracuse orbit `u`:
1. `α(u) ∈ (u₀, K_carry u₀]` converges absolutely;
2. `R_N = (1/3) · (3^N / 2^S_N) · ∑_{k ≥ 0} 2^(S_(N+k)) / 3^(N+k) > 1/3`;
3. `2^(a_N) · R_(N+1) = 3 · R_N - 1` (exact real `3x - 1` orbit!) and `2^(a_N) < 9 · R_N - 3`;
4. `R_N < 1 → ⌊α · 3^N / 2^(S_N)⌋ = u_N ∧ a_N ≤ 2`;
5. `∑_{t < N} 1 / R_t → +∞` (`∀ B, ∃ N, B ≤ ∑ t ∈ range N, 1 / R t`). -/
theorem harmonic_convergence_forces_archimedean_limit_and_real_3x_minus_1_remainder
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
    let K_carry : ℝ := Real.exp ((1 / (u 0 : ℝ) + C) / 3)
    let α := syrArchimedeanLimit u hu
    let R := syrArchimedeanRemainder u hu
    (u 0 : ℝ) < α ∧ α ≤ K_carry * (u 0 : ℝ) ∧
    (∀ N : ℕ, R N = (1 / 3 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) *
        ∑' k : ℕ, (2 : ℝ) ^ S (N + k) / (3 : ℝ) ^ (N + k)) ∧
    (∀ N : ℕ, (1 / 3 : ℝ) < R N) ∧
    (∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N * R (N + 1) = 3 * R N - 1) ∧
    (∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N < 9 * R N - 3) ∧
    (∀ N : ℕ, R N < 1 →
      Int.floor (α * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N)) = (u N : ℤ) ∧ syrExp u hu N ≤ 2) ∧
    (∀ B : ℝ, ∃ N : ℕ, B ≤ ∑ t ∈ Finset.range N, (1 : ℝ) / R t) := by
  intro S K_carry α R
  have hlock := harmonic_convergence_forces_syracuse_carry_lock_and_homogeneous_limit hu hC hser
  have ha_pos : ∀ t : ℕ, 0 < syrRatioTerm u hu t := fun t => by unfold syrRatioTerm; positivity
  have hsum_range_ub : ∀ N : ℕ, ∑ t ∈ Finset.range N, syrRatioTerm u hu t ≤ 1 + K_carry * (u 0 : ℝ) * C := fun N => by
    cases N with
    | zero => simp; positivity
    | succ N' =>
        have hsplit : Finset.range (N' + 1) = insert 0 (Finset.Icc 1 N') := by
          ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have ha0 : syrRatioTerm u hu 0 = 1 := by simp [syrRatioTerm]
        have hrest : ∑ t ∈ Finset.Icc 1 N', syrRatioTerm u hu t ≤ K_carry * (u 0 : ℝ) * C :=
          hlock.2.2.2.2.1 N'
        rw [ha0]
        linarith only [hrest]
  have hsum_a : Summable (syrRatioTerm u hu) := summable_of_sum_range_le (fun t => (ha_pos t).le) hsum_range_ub
  have htsum_gt0 : 0 < ∑' t : ℕ, syrRatioTerm u hu t := by
    have h01 : syrRatioTerm u hu 0 = ∑ t ∈ Finset.range 1, syrRatioTerm u hu t := by simp
    have hle := hsum_a.sum_le_tsum (Finset.range 1) (fun t _ => (ha_pos t).le)
    linarith only [ha_pos 0, h01, hle]
  have hα_gt : (u 0 : ℝ) < α := by
    change (u 0 : ℝ) < (u 0 : ℝ) + (1 / 3 : ℝ) * ∑' t : ℕ, syrRatioTerm u hu t
    linarith only [htsum_gt0]
  have hpart_ub : ∀ N : ℕ, (u 0 : ℝ) + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, syrRatioTerm u hu t ≤ K_carry * (u 0 : ℝ) := by
    intro N
    have hid := syracuse_affine_sum_identity hu N
    have hsand := (hlock.2.2.1 N).2
    have hmul : (2 : ℝ) ^ S N * (u N : ℝ) ≤ K_carry * (u 0 : ℝ) * (3 : ℝ) ^ N := by
      have h1 := mul_le_mul_of_nonneg_left hsand (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S N)
      have heq : (2 : ℝ) ^ S N * (K_carry * (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N)) =
          K_carry * (u 0 : ℝ) * (3 : ℝ) ^ N := by
        field_simp [(by positivity : (2 : ℝ) ^ S N ≠ 0)]
      linarith only [h1, heq]
    have hid' : (2 : ℝ) ^ S N * (u N : ℝ) / (3 : ℝ) ^ N =
        (u 0 : ℝ) + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, syrRatioTerm u hu t := hid
    rw [← hid', div_le_iff₀ (by positivity)]
    exact hmul
  have hα_le : α ≤ K_carry * (u 0 : ℝ) := by
    have htend : Tendsto (fun N : ℕ => (u 0 : ℝ) + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, syrRatioTerm u hu t) atTop
        (nhds ((u 0 : ℝ) + (1 / 3 : ℝ) * ∑' t : ℕ, syrRatioTerm u hu t)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hsum_a.hasSum.tendsto_sum_nat)
    exact le_of_tendsto htend (Eventually.of_forall hpart_ub)
  have hR_tail : ∀ N : ℕ, R N = (1 / 3 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) *
      ∑' k : ℕ, (2 : ℝ) ^ S (N + k) / (3 : ℝ) ^ (N + k) :=
    fun N => tfea_remainder_tail_formula hu hsum_a N
  have hR_gt : ∀ N : ℕ, (1 / 3 : ℝ) < R N := fun N => by
    rw [hR_tail N]
    have htg := tfea_tail_gt_head hsum_a ha_pos N
    have hmul := mul_lt_mul_of_pos_left htg (by positivity : 0 < (1 / 3 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N))
    have hid : (1 / 3 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) * syrRatioTerm u hu N = 1 / 3 := by
      unfold syrRatioTerm
      dsimp [S]
      field_simp [(by positivity : (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i) ≠ 0),
        (by positivity : (3 : ℝ) ^ N ≠ 0)]
    change 1 / 3 < (1 / 3 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) * ∑' k : ℕ, syrRatioTerm u hu (N + k)
    linarith only [hmul, hid]
  have hR_rec : ∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N * R (N + 1) = 3 * R N - 1 :=
    fun N => tfea_remainder_step hu N
  have hR_cap : ∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N < 9 * R N - 3 := fun N => by
    have hmul := mul_lt_mul_of_pos_left (hR_gt (N + 1)) (by positivity : (0 : ℝ) < (2 : ℝ) ^ syrExp u hu N)
    rw [hR_rec N] at hmul
    linarith only [hmul]
  have hfloor_and_exp : ∀ N : ℕ, R N < 1 →
      Int.floor (α * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N)) = (u N : ℤ) ∧ syrExp u hu N ≤ 2 := fun N hlt1 => by
    have hr13 := hR_gt N
    have hlo : ((u N : ℤ) : ℝ) ≤ α * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) := by
      have : 0 ≤ R N := by linarith only [hr13]
      dsimp [R, syrArchimedeanRemainder] at this
      exact_mod_cast (by linarith only [this] : (u N : ℝ) ≤ α * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N))
    have hhi : α * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) < ((u N : ℤ) : ℝ) + 1 := by
      dsimp [R, syrArchimedeanRemainder] at hlt1
      push_cast; linarith only [hlt1]
    have h2lt : (2 : ℝ) ^ syrExp u hu N < (2 : ℝ) ^ 3 := by linarith only [hR_cap N, hlt1]
    have h2nat : 2 ^ syrExp u hu N < 2 ^ 3 := by exact_mod_cast h2lt
    have hexp : syrExp u hu N < 3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2nat
    exact ⟨Int.floor_eq_iff.mpr ⟨hlo, hhi⟩, by omega⟩
  exact ⟨hα_gt, hα_le, hR_tail, hR_gt, hR_rec, hR_cap, hfloor_and_exp, tfea_harm_div hu hsum_a⟩

end CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore

-- APAF Bioinformatics | TaoFloorEquivalenceAndArchimedeanRemainderCore.lean | Approved | 2026-12-13
