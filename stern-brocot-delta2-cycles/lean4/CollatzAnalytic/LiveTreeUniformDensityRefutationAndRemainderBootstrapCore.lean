/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore

/-!
# `DE-0109` Live-Tree Density Refutation, Tao Cofinite Replacement, & `R_N > 1` Bootstrap (`Track 43B`)

Advances Track 42B (`TaoFloorEquivalenceAndArchimedeanRemainderCore.lean`) across three theorems:

1. **`not_uniform_lower_log_density_every_live_tree` (`DE-0109`):**
   Formalises the infinite family `fourPowLiveRoot k := (4 ^ k - 1) / 3` (`k ≥ 2`, `3 ∤ k`),
   proves pairwise disjointness of their backward trees `ReachesSeed (fourPowLiveRoot k)`, and
   unconditionally refutes `UniformLowerLogDensityEveryLiveTree` via the harmonic ceiling
   `∑_{n=1}^X 1 / n ≤ 1 + Real.log X`.
2. **`tao_2019_forces_cofinite_sideBranch_union_log_density_vanishing`:**
   Non-vacuous replacement showing Tao (2019) forces vanishing upper logarithmic density on the
   cofinite union of live side-branch trees above any `UnboundedOrbit`.
3. **`harmonic_convergent_remainder_bootstrap_and_peak_series`:**
   Proves `1 + (2/3)^(v₂(u_N + 1)) ≤ R_N` and `1 < R_N` everywhere on harmonic-convergent `3x + 1`
   orbits (contrasted with `5x + 1`), sharpens `2^(a_N) < 9 R_N - 3` **3x** to `2^(a_N) < 3 R_N - 1`,
   derives the monotone peak-only approximation `B_N ↑ α(u)`, and proves exact Weierstrass
   peak-excess divergence `∑ (2^(a_t) - 2) / (R_t - 1) = +∞`.
-/

namespace CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore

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
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore

/-! ## 1. Unconditional Refutation of `UniformLowerLogDensityEveryLiveTree` (`DE-0109`) -/

/-- Infinite live-tree family `w_k = (4^k - 1) / 3` (`k ≥ 2`, `3 ∤ k`). -/
def fourPowLiveRoot (k : ℕ) : ℕ :=
  (4 ^ k - 1) / 3

private lemma fourPowLiveRoot_geom_sum : ∀ k : ℕ, 4 ^ k - 1 = 3 * ∑ i ∈ Finset.range k, 4 ^ i
  | 0 => by simp
  | k + 1 => by
      have ih := fourPowLiveRoot_geom_sum k
      have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      rw [Finset.sum_range_succ, pow_succ']
      omega

private lemma fourPowLiveRoot_pow4_mod3 : ∀ m : ℕ, 4 ^ m % 3 = 1
  | 0 => by simp
  | m + 1 => by rw [pow_succ, Nat.mul_mod, fourPowLiveRoot_pow4_mod3 m]

private lemma fourPowLiveRoot_sum_mod3 : ∀ k : ℕ, (∑ i ∈ Finset.range k, 4 ^ i) % 3 = k % 3
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, Nat.add_mod, fourPowLiveRoot_sum_mod3 m, fourPowLiveRoot_pow4_mod3 m]
      omega

private lemma fourPowLiveRoot_spec {k : ℕ} (hk2 : 2 ≤ k) (hk3 : k % 3 ≠ 0) :
    3 * fourPowLiveRoot k + 1 = 4 ^ k ∧
    5 ≤ fourPowLiveRoot k ∧
    fourPowLiveRoot k % 2 = 1 ∧
    fourPowLiveRoot k % 3 ≠ 0 := by
  have h1k : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  have hmul : fourPowLiveRoot k = ∑ i ∈ Finset.range k, 4 ^ i := by
    unfold fourPowLiveRoot
    rw [fourPowLiveRoot_geom_sum k, Nat.mul_div_cancel_left _ (by decide)]
  have h3w : 3 * fourPowLiveRoot k + 1 = 4 ^ k := by
    rw [hmul, ← fourPowLiveRoot_geom_sum k]; omega
  have hmod2 : fourPowLiveRoot k % 2 = 1 := by
    have h4mod2 : 4 ^ k % 2 = 0 := by
      have hsub : k - 1 + 1 = k := Nat.sub_add_cancel (by omega : 1 ≤ k)
      have : 4 ^ k = 2 * (2 * 4 ^ (k - 1)) := by
        calc 4 ^ k = 4 ^ (k - 1 + 1) := by rw [hsub]
          _ = 4 ^ (k - 1) * 4 := pow_succ 4 (k - 1)
          _ = 2 * (2 * 4 ^ (k - 1)) := by ring
      omega
    omega
  have hmod3 : fourPowLiveRoot k % 3 = k % 3 := by
    rw [hmul]; exact fourPowLiveRoot_sum_mod3 k
  have h4k_ge : 16 ≤ 4 ^ k :=
    le_trans (by decide : 16 ≤ 4 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)
  exact ⟨h3w, by omega, hmod2, by omega⟩

private lemma fourPowLiveRoot_strictMono : StrictMono fourPowLiveRoot := by
  intro a b hab
  unfold fourPowLiveRoot
  have ha1 : 1 ≤ 4 ^ a := Nat.one_le_pow a 4 (by decide)
  have h4b : 4 ^ a * 4 ≤ 4 ^ b := by
    calc 4 ^ a * 4 = 4 ^ (a + 1) := (pow_succ 4 a).symm
      _ ≤ 4 ^ b := Nat.pow_le_pow_right (by decide) hab
  rw [fourPowLiveRoot_geom_sum a, fourPowLiveRoot_geom_sum b,
    Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  have h3a : 3 * ∑ i ∈ Finset.range a, 4 ^ i = 4 ^ a - 1 := (fourPowLiveRoot_geom_sum a).symm
  have h3b : 3 * ∑ i ∈ Finset.range b, 4 ^ i = 4 ^ b - 1 := (fourPowLiveRoot_geom_sum b).symm
  omega

private lemma iterShortcut_pow2 : ∀ (s e : ℕ), ∃ e' : ℕ, iterShortcut s (2 ^ e) = 2 ^ e'
  | 0, e => ⟨e, rfl⟩
  | s + 1, 0 => by
      have hsc : shortcutStep (2 ^ 0) = 2 ^ 1 := by decide
      rw [iterShortcut, hsc]
      exact iterShortcut_pow2 s 1
  | s + 1, e + 1 => by
      have hsc : shortcutStep (2 ^ (e + 1)) = 2 ^ e := by
        unfold shortcutStep
        have hev : (2 ^ (e + 1)) % 2 = 0 := by rw [pow_succ]; omega
        simp [pow_succ]
      rw [iterShortcut, hsc]
      exact iterShortcut_pow2 s e

private lemma fourPowLiveRoot_orbit_pow2 {k : ℕ} (hk2 : 2 ≤ k) (hk3 : k % 3 ≠ 0) :
    ∀ s : ℕ, 1 ≤ s → ∃ e : ℕ, iterShortcut s (fourPowLiveRoot k) = 2 ^ e := by
  intro s hs
  obtain ⟨h3w, _, hodd, _⟩ := fourPowLiveRoot_spec hk2 hk3
  have hsc1 : shortcutStep (fourPowLiveRoot k) = 2 ^ (2 * k - 1) := by
    unfold shortcutStep
    have hne0 : fourPowLiveRoot k % 2 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    have h4eq : 4 ^ k = 2 * 2 ^ (2 * k - 1) := by
      have h1 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
      rw [h1, show 2 * k = 1 + (2 * k - 1) by omega, pow_add]; simp
    omega
  rw [show s = 1 + (s - 1) by omega, iterShortcut_add]
  have hi1 : iterShortcut 1 (fourPowLiveRoot k) = 2 ^ (2 * k - 1) := by
    simpa [iterShortcut] using hsc1
  rw [hi1]
  exact iterShortcut_pow2 (s - 1) (2 * k - 1)

private lemma fourPowLiveRoot_trees_disjoint_le {k₁ k₂ t₁ t₂ n : ℕ}
    (hk1 : 2 ≤ k₁) (hk1_3 : k₁ % 3 ≠ 0) (hk2 : 2 ≤ k₂) (hk2_3 : k₂ % 3 ≠ 0) (hne : k₁ ≠ k₂)
    (ht1 : iterShortcut t₁ n = fourPowLiveRoot k₁) (ht2 : iterShortcut t₂ n = fourPowLiveRoot k₂)
    (hle : t₁ ≤ t₂) : False := by
  have hstep : iterShortcut (t₂ - t₁) (fourPowLiveRoot k₁) = fourPowLiveRoot k₂ := by
    rw [← ht1, ← iterShortcut_add, Nat.add_sub_cancel' hle, ht2]
  rcases eq_or_lt_of_le (Nat.zero_le (t₂ - t₁)) with hz | hpos
  · rw [← hz] at hstep
    exact hne (fourPowLiveRoot_strictMono.injective hstep)
  · obtain ⟨e, he⟩ := fourPowLiveRoot_orbit_pow2 hk1 hk1_3 (t₂ - t₁) hpos
    rw [he] at hstep
    obtain ⟨_, h5, hodd, _⟩ := fourPowLiveRoot_spec hk2 hk2_3
    cases e with
    | zero => omega
    | succ e' =>
        have hev : (2 ^ (e' + 1)) % 2 = 0 := by rw [pow_succ]; omega
        omega

private lemma fourPowLiveRoot_trees_disjoint {k₁ k₂ : ℕ}
    (hk1 : 2 ≤ k₁) (hk1_3 : k₁ % 3 ≠ 0) (hk2 : 2 ≤ k₂) (hk2_3 : k₂ % 3 ≠ 0) (hne : k₁ ≠ k₂) :
    ∀ n : ℕ, ¬ (ReachesSeed (fourPowLiveRoot k₁) n ∧ ReachesSeed (fourPowLiveRoot k₂) n) := by
  intro n ⟨⟨t₁, ht1⟩, ⟨t₂, ht2⟩⟩
  rcases le_total t₁ t₂ with hle | hle
  · exact fourPowLiveRoot_trees_disjoint_le hk1 hk1_3 hk2 hk2_3 hne ht1 ht2 hle
  · exact fourPowLiveRoot_trees_disjoint_le hk2 hk2_3 hk1 hk1_3 hne.symm ht2 ht1 hle

private lemma ltud_harmonic_le_one_add_log : ∀ X : ℕ, 1 ≤ X →
    ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (X : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | X + 2, _ => by
      have ih := ltud_harmonic_le_one_add_log (X + 1) (by omega)
      have hIcc : Finset.Icc 1 (X + 2) = insert (X + 2) (Finset.Icc 1 (X + 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hX1_pos : (0 : ℝ) < ((X + 1 : ℕ) : ℝ) := by positivity
      have hX2_pos : (0 : ℝ) < ((X + 2 : ℕ) : ℝ) := by positivity
      have hratio_pos : 0 < ((X + 1 : ℕ) : ℝ) / ((X + 2 : ℕ) : ℝ) := div_pos hX1_pos hX2_pos
      have hlog_sub := Real.log_le_sub_one_of_pos hratio_pos
      rw [Real.log_div hX1_pos.ne' hX2_pos.ne'] at hlog_sub
      have hone_sub : 1 - ((X + 1 : ℕ) : ℝ) / ((X + 2 : ℕ) : ℝ) = (1 : ℝ) / ((X + 2 : ℕ) : ℝ) := by
        push_cast; field_simp [hX2_pos.ne']; ring
      have hdiff : (1 : ℝ) / ((X + 2 : ℕ) : ℝ) ≤ Real.log ((X + 2 : ℕ) : ℝ) - Real.log ((X + 1 : ℕ) : ℝ) := by
        linarith only [hlog_sub, hone_sub]
      linarith only [ih, hdiff]

/-- **Unconditional Refutation of `UniformLowerLogDensityEveryLiveTree` (`DE-0109`, `Track 43B`):**
The infinite family `w_k = (4^k - 1)/3` (`k ≥ 2`, `3 ∤ k`) generates pairwise-disjoint live
backward trees whose harmonic sums cannot all exceed a fixed `c₀ * log X`. -/
theorem not_uniform_lower_log_density_every_live_tree :
    ¬ UniformLowerLogDensityEveryLiveTree := by
  rintro ⟨c₀, hc0_pos, htree⟩
  let N : ℕ := Nat.ceil (2 / c₀) + 1
  let root : ℕ → ℕ := fun j => fourPowLiveRoot (3 * j + 2)
  have hroot_live : ∀ j : ℕ, 1 ≤ root j ∧ root j % 2 = 1 ∧ root j % 3 ≠ 0 := fun j => by
    have hsp := fourPowLiveRoot_spec (k := 3 * j + 2) (by omega) (by omega)
    exact ⟨le_trans (by decide) hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩
  choose X0 hX0 using fun j => htree (root j) (hroot_live j).1 (hroot_live j).2.1 (hroot_live j).2.2
  let X : ℕ := max 4 ((Finset.range N).sup X0)
  have hX4 : 4 ≤ X := le_max_left _ _
  have hX_ge : ∀ j ∈ Finset.range N, X0 j ≤ X := fun j hj =>
    le_trans (Finset.le_sup hj) (le_max_right _ _)
  have hsum_lb : (N : ℝ) * c₀ * Real.log (X : ℝ) ≤
      ∑ j ∈ Finset.range N, logHarmonicSum (ReachesSeed (root j)) X := by
    calc (N : ℝ) * c₀ * Real.log (X : ℝ)
        = ∑ _j ∈ Finset.range N, c₀ * Real.log (X : ℝ) := by simp [mul_assoc]
      _ ≤ ∑ j ∈ Finset.range N, logHarmonicSum (ReachesSeed (root j)) X :=
          Finset.sum_le_sum fun j hj => hX0 j X (hX_ge j hj)
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint fun j =>
      (Finset.Icc 1 X).filter (ReachesSeed (root j)) := by
    intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hni hnj
    rw [Finset.mem_filter] at hni hnj
    exact fourPowLiveRoot_trees_disjoint (k₁ := 3 * i + 2) (k₂ := 3 * j + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) n ⟨hni.2, hnj.2⟩
  have hbi_sub : (Finset.range N).biUnion (fun j => (Finset.Icc 1 X).filter (ReachesSeed (root j))) ⊆
      Finset.Icc 1 X := Finset.biUnion_subset.mpr fun j _ => Finset.filter_subset _ _
  have hsum_ub : ∑ j ∈ Finset.range N, logHarmonicSum (ReachesSeed (root j)) X ≤
      ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
    unfold logHarmonicSum
    rw [← Finset.sum_biUnion (fun i hi j hj hij => hdisj hi hj hij)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hbi_sub (fun _ _ _ => by positivity)
  have hharm := ltud_harmonic_le_one_add_log X (by omega)
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have hexp_lt : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
    have h1lt : 1 < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt
    exact h1lt.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hX4))
  have hNc0 : 2 ≤ (N : ℝ) * c₀ := by
    have h1 : 2 / c₀ ≤ (N : ℝ) := by
      have := Nat.le_ceil (2 / c₀); dsimp [N]; push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_right h1 hc0_pos.le
    rwa [div_mul_cancel₀ _ hc0_pos.ne'] at hmul
  have h2log : 2 * Real.log (X : ℝ) ≤ (N : ℝ) * c₀ * Real.log (X : ℝ) :=
    mul_le_mul_of_nonneg_right hNc0 (by linarith only [hlogX_gt1])
  linarith only [h2log, hsum_lb, hsum_ub, hharm, hlogX_gt1]

/-! ## 2. Non-Vacuous Tao (2019) Cofinite Live Side-Branch Vanishing -/

/-- **Non-Vacuous Tao (2019) Cofinite Side-Branch Replacement (`Track 43B`):**
Under `TaoAlmostAllArbitrarilySmall`, every unbounded `3x + 1` orbit forces a pure-divergence
Syracuse orbit `u` and finite exceptional set `F` whose cofinite disjoint tree union has
vanishing upper logarithmic density. -/
theorem tao_2019_forces_cofinite_sideBranch_union_log_density_vanishing
    (htao : TaoAlmostAllArbitrarilySmall) {x₀ : ℕ} (hx0 : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) :
    ∀ ε : ℝ, 0 < ε → ∃ u : ℕ → ℕ, IsNonperiodicSyracuseOrbit u ∧ ∃ F : Finset ℕ, ∃ X₀ : ℕ,
      ∀ X : ℕ, X₀ ≤ X →
        logHarmonicSum (fun n => ∃ t : ℕ, 1 ≤ t ∧ t ∉ F ∧ ReachesSeed (orbitLiveSideRoot u t) n) X ≤
          ε * Real.log (X : ℝ) := by
  intro ε hε_pos
  obtain ⟨M, X₀, hX0⟩ := (tao_almost_all_iff_floor_log_density_vanishes.mp htao) ε hε_pos
  rcases unbounded_orbit_forces_cofinite_disjoint_trees_above_every_floor hx0 hunb M with
    ⟨u, hu_np, _, F_M, _, htrees⟩
  refine ⟨u, hu_np, F_M, X₀, fun X hX => ?_⟩
  refine le_trans ?_ (hX0 X hX)
  unfold logHarmonicSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
  rw [Finset.mem_filter] at hn ⊢
  rcases hn.2 with ⟨t, ht1, htnot, hreach⟩
  exact ⟨hn.1, (htrees t ht1 htnot).2.2.2 n hreach⟩

/-! ## 3. Quantitative `R_N > 1` Bootstrap, Peak-Only Series `B_N ↑ α`, & Excess `E_N` Divergence -/

private lemma ltud_r_ge_one_sub_two_thirds_pow {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (hstep : ∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N * syrArchimedeanRemainder u hu (N + 1) =
      3 * syrArchimedeanRemainder u hu N - 1)
    (h13 : ∀ N : ℕ, (1 / 3 : ℝ) < syrArchimedeanRemainder u hu N) :
    ∀ (k N : ℕ), 1 - (2 / 3 : ℝ) ^ k * (2 / 3 : ℝ) < syrArchimedeanRemainder u hu N
  | 0, N => by have h := h13 N; linarith only [h]
  | k + 1, N => by
      have ih := ltud_r_ge_one_sub_two_thirds_pow hu hstep h13 k (N + 1)
      have h2a : (2 : ℝ) ≤ (2 : ℝ) ^ syrExp u hu N := by
        exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (syrExp_spec hu N).1)
      have hpos : (0 : ℝ) < 1 - (2 / 3 : ℝ) ^ k * (2 / 3 : ℝ) := by
        have hp : (2 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith only [hp]
      have hmul : 2 * (1 - (2 / 3 : ℝ) ^ k * (2 / 3 : ℝ)) <
          (2 : ℝ) ^ syrExp u hu N * syrArchimedeanRemainder u hu (N + 1) := calc
        2 * (1 - (2 / 3 : ℝ) ^ k * (2 / 3 : ℝ))
            ≤ (2 : ℝ) ^ syrExp u hu N * (1 - (2 / 3 : ℝ) ^ k * (2 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_right h2a hpos.le
        _ < (2 : ℝ) ^ syrExp u hu N * syrArchimedeanRemainder u hu (N + 1) :=
              mul_lt_mul_of_pos_left ih (by positivity)
      rw [hstep N] at hmul
      have hrw : 1 - (2 / 3 : ℝ) ^ (k + 1) * (2 / 3 : ℝ) =
          (2 * (1 - (2 / 3 : ℝ) ^ k * (2 / 3 : ℝ)) + 1) / 3 := by rw [pow_succ]; ring
      linarith only [hmul, hrw]

private lemma ltud_r_ge_one {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (hstep : ∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N * syrArchimedeanRemainder u hu (N + 1) =
      3 * syrArchimedeanRemainder u hu N - 1)
    (h13 : ∀ N : ℕ, (1 / 3 : ℝ) < syrArchimedeanRemainder u hu N) (N : ℕ) :
    1 ≤ syrArchimedeanRemainder u hu N := by
  have ht : Tendsto (fun k : ℕ => 1 - (2 / 3 : ℝ) ^ k * (2 / 3 : ℝ)) atTop (nhds (1 - 0 * (2 / 3 : ℝ))) :=
    tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _)
  have hge := le_of_tendsto ht (Eventually.of_forall fun k => (ltud_r_ge_one_sub_two_thirds_pow hu hstep h13 k N).le)
  linarith only [hge]

private lemma ltud_add_one_chain {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) :
    ∀ (j h q : ℕ), 1 ≤ h → q % 2 = 1 → u N + 1 = 2 ^ h * q → j < h →
      u (N + j) + 1 = 2 ^ (h - j) * (3 ^ j * q) ∧
      (j + 1 < h → syrExp u hu (N + j) = 1) ∧
      (j + 1 = h → 2 ≤ syrExp u hu (N + j))
  | 0, h, q, hh1, hq_odd, heq, hjh => by
      refine ⟨by simpa using heq, fun hj1 => ?_, fun hj1 => ?_⟩
      · have h2e : 4 ∣ 2 ^ h := ⟨2 ^ (h - 2), by rw [show h = 2 + (h - 2) by omega, pow_add]; norm_num⟩
        rcases h2e with ⟨m4, hm4⟩
        have hmod4 : (u N + 1) % 4 = 0 := by rw [heq, hm4, mul_assoc]; omega
        have h3u1 : (3 * u N + 1) % 4 = 2 := by omega
        obtain ⟨ha1, hstep⟩ := syrExp_spec hu N
        by_contra hne1
        rw [Nat.add_zero] at hne1
        have ha2 : 2 ≤ syrExp u hu N := by omega
        have h4d : 4 ∣ 3 * u N + 1 := ⟨2 ^ (syrExp u hu N - 2) * u (N + 1), by
          have hex : 2 + (syrExp u hu N - 2) = syrExp u hu N := by omega
          calc 3 * u N + 1 = 2 ^ syrExp u hu N * u (N + 1) := hstep.symm
            _ = 2 ^ (2 + (syrExp u hu N - 2)) * u (N + 1) := by rw [hex]
            _ = 4 * (2 ^ (syrExp u hu N - 2) * u (N + 1)) := by rw [pow_add]; ring⟩
        omega
      · have hh_eq : h = 1 := by omega
        have hmod4 : (u N + 1) % 4 = 2 := by rw [heq, hh_eq, pow_one]; omega
        obtain ⟨_, hstep⟩ := syrExp_spec hu N
        have h3u4 : (3 * u N + 1) % 4 = 0 := by omega
        by_contra hlt2
        rw [Nat.add_zero] at hlt2
        have ha1 : syrExp u hu N = 1 := by have := (syrExp_spec hu N).1; omega
        rw [ha1, pow_one] at hstep
        have hu1_odd := (hu.1 (N + 1)).2
        omega
  | j + 1, h, q, hh1, hq_odd, heq, hjh => by
      have ih := ltud_add_one_chain hu N j h q hh1 hq_odd heq (by omega)
      have hj1 : j + 1 < h := by omega
      have hexp1 : syrExp u hu (N + j) = 1 := ih.2.1 hj1
      obtain ⟨_, hstep⟩ := syrExp_spec hu (N + j)
      rw [hexp1, pow_one] at hstep
      have hcur : u (N + (j + 1)) + 1 = 2 ^ (h - (j + 1)) * (3 ^ (j + 1) * q) := by
        have ih_eq := ih.1
        have h2pow : 2 ^ (h - j) = 2 * 2 ^ (h - (j + 1)) := by
          rw [show h - j = 1 + (h - (j + 1)) by omega, pow_add]; simp
        have hlin : 2 * (u (N + j + 1) + 1) = 3 * (u (N + j) + 1) := by omega
        rw [ih_eq, h2pow] at hlin
        have heq_mul : 2 * (u (N + j + 1) + 1) = 2 * (2 ^ (h - (j + 1)) * (3 ^ (j + 1) * q)) := by
          calc 2 * (u (N + j + 1) + 1) = 3 * (2 * 2 ^ (h - (j + 1)) * (3 ^ j * q)) := hlin
            _ = 2 * (2 ^ (h - (j + 1)) * (3 ^ (j + 1) * q)) := by rw [pow_succ']; ring
        have hres : u (N + j + 1) + 1 = 2 ^ (h - (j + 1)) * (3 ^ (j + 1) * q) := by omega
        rwa [Nat.add_assoc] at hres
      refine ⟨hcur, fun hj2 => ?_, fun hj2 => ?_⟩
      · have h2pow : 4 ∣ 2 ^ (h - (j + 1)) := ⟨2 ^ (h - (j + 1) - 2), by
          rw [show h - (j + 1) = 2 + (h - (j + 1) - 2) by omega, pow_add]; norm_num⟩
        rcases h2pow with ⟨m4, hm4⟩
        have hmod4 : (u (N + (j + 1)) + 1) % 4 = 0 := by rw [hcur, hm4, mul_assoc]; omega
        have h3u1 : (3 * u (N + (j + 1)) + 1) % 4 = 2 := by omega
        obtain ⟨ha1, hstep'⟩ := syrExp_spec hu (N + (j + 1))
        by_contra hne1
        have ha2 : 2 ≤ syrExp u hu (N + (j + 1)) := by omega
        have h4d : 4 ∣ 3 * u (N + (j + 1)) + 1 := ⟨2 ^ (syrExp u hu (N + (j + 1)) - 2) * u (N + (j + 1) + 1), by
          have hex : 2 + (syrExp u hu (N + (j + 1)) - 2) = syrExp u hu (N + (j + 1)) := by omega
          calc 3 * u (N + (j + 1)) + 1 = 2 ^ syrExp u hu (N + (j + 1)) * u (N + (j + 1) + 1) := hstep'.symm
            _ = 2 ^ (2 + (syrExp u hu (N + (j + 1)) - 2)) * u (N + (j + 1) + 1) := by rw [hex]
            _ = 4 * (2 ^ (syrExp u hu (N + (j + 1)) - 2) * u (N + (j + 1) + 1)) := by rw [pow_add]; ring⟩
        omega
      · have hh_eq : h - (j + 1) = 1 := by omega
        have h3q_odd : (3 ^ (j + 1) * q) % 2 = 1 := by
          have h3p : 3 ^ (j + 1) % 2 = 1 := by
            clear hcur ih; induction j + 1 with | zero => simp | succ t iht => rw [pow_succ, Nat.mul_mod, iht]
          rw [Nat.mul_mod, h3p, hq_odd]
        have hmod4 : (u (N + (j + 1)) + 1) % 4 = 2 := by rw [hcur, hh_eq, pow_one]; omega
        obtain ⟨_, hstep'⟩ := syrExp_spec hu (N + (j + 1))
        have h3u4 : (3 * u (N + (j + 1)) + 1) % 4 = 0 := by omega
        by_contra hlt2
        have ha1 : syrExp u hu (N + (j + 1)) = 1 := by have := (syrExp_spec hu (N + (j + 1))).1; omega
        rw [ha1, pow_one] at hstep'
        have hu1_odd := (hu.1 (N + (j + 1) + 1)).2
        omega

private lemma ltud_two_thirds_chain {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (hstep : ∀ t : ℕ, (2 : ℝ) ^ syrExp u hu t * syrArchimedeanRemainder u hu (t + 1) =
      3 * syrArchimedeanRemainder u hu t - 1)
    (N : ℕ) : ∀ j : ℕ,
      (∀ i < j, syrExp u hu (N + i) = 1) →
      1 + (2 / 3 : ℝ) ^ j * (syrArchimedeanRemainder u hu (N + j) - 1) = syrArchimedeanRemainder u hu N
  | 0, _ => by simp
  | j + 1, hexp => by
      have ih := ltud_two_thirds_chain hu hstep N j (fun i hi => hexp i (Nat.lt_succ_of_lt hi))
      have hj := hexp j (Nat.lt_succ_self j)
      have hs := hstep (N + j)
      rw [hj, pow_one] at hs
      have hprev : 1 + (2 / 3 : ℝ) * (syrArchimedeanRemainder u hu (N + (j + 1)) - 1) =
          syrArchimedeanRemainder u hu (N + j) := by
        rw [← Nat.add_assoc]; linarith only [hs]
      calc 1 + (2 / 3 : ℝ) ^ (j + 1) * (syrArchimedeanRemainder u hu (N + (j + 1)) - 1)
          = 1 + (2 / 3 : ℝ) ^ j * ((2 / 3 : ℝ) * (syrArchimedeanRemainder u hu (N + (j + 1)) - 1)) := by
              rw [pow_succ]; ring
        _ = 1 + (2 / 3 : ℝ) ^ j * (syrArchimedeanRemainder u hu (N + j) - 1) := by rw [← hprev]; ring
        _ = syrArchimedeanRemainder u hu N := ih

private lemma ltud_excess_prod {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (hstep : ∀ t : ℕ, (2 : ℝ) ^ syrExp u hu t * syrArchimedeanRemainder u hu (t + 1) =
      3 * syrArchimedeanRemainder u hu t - 1)
    (hR1 : ∀ t : ℕ, 1 < syrArchimedeanRemainder u hu t) (M : ℕ) :
    ∀ n : ℕ,
      ((2 : ℝ) ^ (∑ i ∈ Finset.range (M + n), syrExp u hu i) * (syrArchimedeanRemainder u hu (M + n) - 1) /
        (3 : ℝ) ^ (M + n)) =
      (∏ i ∈ Finset.range n, (1 - ((2 : ℝ) ^ syrExp u hu (M + i) - 2) /
          (3 * (syrArchimedeanRemainder u hu (M + i) - 1)))) *
        ((2 : ℝ) ^ (∑ i ∈ Finset.range M, syrExp u hu i) * (syrArchimedeanRemainder u hu M - 1) / (3 : ℝ) ^ M)
  | 0 => by simp
  | n + 1 => by
      have ih := ltud_excess_prod hu hstep hR1 M n
      let t := M + n
      have hE_pos : 0 < syrArchimedeanRemainder u hu t - 1 := by linarith only [hR1 t]
      have hs := hstep t
      have hrec : (2 : ℝ) ^ syrExp u hu t * (syrArchimedeanRemainder u hu (t + 1) - 1) =
          (1 - ((2 : ℝ) ^ syrExp u hu t - 2) / (3 * (syrArchimedeanRemainder u hu t - 1))) *
            (3 * (syrArchimedeanRemainder u hu t - 1)) := by
        field_simp [hE_pos.ne']; linarith only [hs]
      rw [show M + (n + 1) = t + 1 by dsimp [t]; omega, Finset.sum_range_succ, pow_add, pow_succ (3 : ℝ) t,
        Finset.prod_range_succ]
      have hscale : (2 : ℝ) ^ (∑ i ∈ Finset.range t, syrExp u hu i) * (2 : ℝ) ^ syrExp u hu t *
            (syrArchimedeanRemainder u hu (t + 1) - 1) / ((3 : ℝ) ^ t * 3) =
          (1 - ((2 : ℝ) ^ syrExp u hu t - 2) / (3 * (syrArchimedeanRemainder u hu t - 1))) *
            ((2 : ℝ) ^ (∑ i ∈ Finset.range t, syrExp u hu i) * (syrArchimedeanRemainder u hu t - 1) / (3 : ℝ) ^ t) := by
        calc (2 : ℝ) ^ (∑ i ∈ Finset.range t, syrExp u hu i) * (2 : ℝ) ^ syrExp u hu t *
              (syrArchimedeanRemainder u hu (t + 1) - 1) / ((3 : ℝ) ^ t * 3)
            = ((2 : ℝ) ^ (∑ i ∈ Finset.range t, syrExp u hu i) / ((3 : ℝ) ^ t * 3)) *
                ((2 : ℝ) ^ syrExp u hu t * (syrArchimedeanRemainder u hu (t + 1) - 1)) := by ring
          _ = ((2 : ℝ) ^ (∑ i ∈ Finset.range t, syrExp u hu i) / ((3 : ℝ) ^ t * 3)) *
                ((1 - ((2 : ℝ) ^ syrExp u hu t - 2) / (3 * (syrArchimedeanRemainder u hu t - 1))) *
                  (3 * (syrArchimedeanRemainder u hu t - 1))) := by rw [hrec]
          _ = (1 - ((2 : ℝ) ^ syrExp u hu t - 2) / (3 * (syrArchimedeanRemainder u hu t - 1))) *
                ((2 : ℝ) ^ (∑ i ∈ Finset.range t, syrExp u hu i) * (syrArchimedeanRemainder u hu t - 1) / (3 : ℝ) ^ t) := by
              field_simp [(by positivity : (3 : ℝ) ^ t ≠ 0)]
      dsimp [t] at hscale
      rw [hscale, ih]; ring

/-- **Quantitative `R_N > 1` Bootstrap, `3x` Sharper Step Cap, Peak-Only Series `B_N ↑ α`, & Excess `E_N` Divergence (`Track 43B`):** -/
theorem harmonic_convergent_remainder_bootstrap_and_peak_series
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
    let α := syrArchimedeanLimit u hu
    let R := syrArchimedeanRemainder u hu
    let E : ℕ → ℝ := fun N => R N - 1
    let B : ℕ → ℝ := fun N => (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N
    (∀ N : ℕ, 1 + (2 / 3 : ℝ) ^ (padicValNat 2 (u N + 1)) ≤ R N) ∧
    (∀ N : ℕ, 1 < R N) ∧
    (∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N < 3 * R N - 1) ∧
    (∀ N : ℕ, B (N + 1) - B N = (2 : ℝ) ^ S N * ((2 : ℝ) ^ syrExp u hu N - 2) / (3 : ℝ) ^ (N + 1)) ∧
    (∀ N : ℕ, B N ≤ B (N + 1) ∧ B N < α) ∧
    (α = (u 0 : ℝ) + 1 + (1 / 3 : ℝ) * ∑' t : ℕ, (2 : ℝ) ^ S t * ((2 : ℝ) ^ syrExp u hu t - 2) / (3 : ℝ) ^ t) ∧
    (∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N * E (N + 1) = 3 * E N - ((2 : ℝ) ^ syrExp u hu N - 2)) ∧
    (∀ M : ℝ, ∃ N : ℕ, M ≤ ∑ t ∈ Finset.range N, ((2 : ℝ) ^ syrExp u hu t - 2) / E t) := by
  intro S α R E B
  have hmain := harmonic_convergence_forces_archimedean_limit_and_real_3x_minus_1_remainder hu hC hser
  rcases hmain with ⟨_, _, _, hR13, hR_rec, _, _, _⟩
  have hR1_ge : ∀ N : ℕ, 1 ≤ R N := fun N => ltud_r_ge_one hu hR_rec hR13 N
  have hR_boot : ∀ N : ℕ, 1 + (2 / 3 : ℝ) ^ (padicValNat 2 (u N + 1)) ≤ R N := fun N => by
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    let h := padicValNat 2 (u N + 1)
    let q := (u N + 1) / 2 ^ h
    have hpos : u N + 1 ≠ 0 := by omega
    have hdvd : 2 ^ h ∣ u N + 1 := by
      change 2 ^ padicValNat 2 (u N + 1) ∣ u N + 1
      rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 (u N + 1)
    have hmul : 2 ^ h * q = u N + 1 := Nat.mul_div_cancel' hdvd
    have hh1 : 1 ≤ h := by
      by_contra h0
      have hh0 : h = 0 := by omega
      have hd2 : 2 ∣ u N + 1 := by have := (hu.1 N).2; omega
      have hle : 1 ≤ h := by
        change 1 ≤ padicValNat 2 (u N + 1)
        rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le hpos).mp hd2
      omega
    have hq_odd : q % 2 = 1 := by
      by_contra hqev
      have hq2 : 2 ∣ q := by omega
      rcases hq2 with ⟨m, hm⟩
      have hd1 : 2 ^ (h + 1) ∣ u N + 1 := ⟨m, by rw [← hmul, hm, pow_succ]; ring⟩
      have hle : h + 1 ≤ h := by
        change padicValNat 2 (u N + 1) + 1 ≤ padicValNat 2 (u N + 1)
        change 2 ^ (padicValNat 2 (u N + 1) + 1) ∣ u N + 1 at hd1
        rw [Nat.padicValNat_def] at hd1 ⊢
        exact (multiplicity_dvd_iff_le hpos).mp hd1
      omega
    have hch := fun j (hj : j < h) => ltud_add_one_chain hu N j h q hh1 hq_odd hmul.symm hj
    have hexp_h1 : ∀ i < h - 1, syrExp u hu (N + i) = 1 := fun i hi => (hch i (by omega)).2.1 (by omega)
    have hexp_last : 2 ≤ syrExp u hu (N + (h - 1)) := (hch (h - 1) (by omega)).2.2 (by omega)
    have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ syrExp u hu (N + (h - 1)) := by
      exact_mod_cast le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hexp_last)
    have hR_last : 1 + (2 / 3 : ℝ) ≤ R (N + (h - 1)) := by
      have hs := hR_rec (N + (h - 1))
      have hr1 := hR1_ge (N + (h - 1) + 1)
      have hmul2 : 4 * 1 ≤ (2 : ℝ) ^ syrExp u hu (N + (h - 1)) * R (N + (h - 1) + 1) :=
        mul_le_mul h4_le hr1 (by norm_num) (by positivity)
      linarith only [hs, hmul2]
    have htw := ltud_two_thirds_chain hu hR_rec N (h - 1) hexp_h1
    have hmul_pow : (2 / 3 : ℝ) ^ (h - 1) * (2 / 3 : ℝ) ≤
        (2 / 3 : ℝ) ^ (h - 1) * (R (N + (h - 1)) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hR_last]) (by positivity)
    have hpow_eq : (2 / 3 : ℝ) ^ (h - 1) * (2 / 3 : ℝ) = (2 / 3 : ℝ) ^ h := by
      rw [← pow_succ, Nat.sub_add_cancel hh1]
    linarith only [htw, hmul_pow, hpow_eq]
  have hR_gt1 : ∀ N : ℕ, 1 < R N := fun N => by
    have hp : (0 : ℝ) < (2 / 3 : ℝ) ^ padicValNat 2 (u N + 1) := by positivity
    linarith only [hR_boot N, hp]
  have h3_cap : ∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N < 3 * R N - 1 := fun N => by
    have hmul := mul_lt_mul_of_pos_left (hR_gt1 (N + 1)) (by positivity : (0 : ℝ) < (2 : ℝ) ^ syrExp u hu N)
    rw [hR_rec N] at hmul
    linarith only [hmul]
  have hB_diff : ∀ N : ℕ, B (N + 1) - B N = (2 : ℝ) ^ S N * ((2 : ℝ) ^ syrExp u hu N - 2) / (3 : ℝ) ^ (N + 1) :=
    fun N => by
      obtain ⟨_, hstep⟩ := syrExp_spec hu N
      have hstR : (2 : ℝ) ^ syrExp u hu N * ((u (N + 1) : ℝ) + 1) =
          3 * ((u N : ℝ) + 1) + ((2 : ℝ) ^ syrExp u hu N - 2) := by
        have hnat : (2 : ℝ) ^ syrExp u hu N * (u (N + 1) : ℝ) = 3 * (u N : ℝ) + 1 := by exact_mod_cast hstep
        linarith only [hnat]
      dsimp [B, S]
      rw [Finset.sum_range_succ, pow_add, pow_succ (3 : ℝ) N]
      have h2S_ne : (2 : ℝ) ^ (∑ t ∈ Finset.range N, syrExp u hu t) ≠ 0 := by positivity
      have h3N_ne : (3 : ℝ) ^ N ≠ 0 := by positivity
      calc (2 : ℝ) ^ (∑ t ∈ Finset.range N, syrExp u hu t) * (2 : ℝ) ^ syrExp u hu N * ((u (N + 1) : ℝ) + 1) /
              ((3 : ℝ) ^ N * 3) -
            (2 : ℝ) ^ (∑ t ∈ Finset.range N, syrExp u hu t) * ((u N : ℝ) + 1) / (3 : ℝ) ^ N
          = (2 : ℝ) ^ (∑ t ∈ Finset.range N, syrExp u hu t) *
              ((2 : ℝ) ^ syrExp u hu N * ((u (N + 1) : ℝ) + 1) - 3 * ((u N : ℝ) + 1)) / ((3 : ℝ) ^ N * 3) := by
              field_simp [h2S_ne, h3N_ne]
        _ = (2 : ℝ) ^ (∑ t ∈ Finset.range N, syrExp u hu t) * ((2 : ℝ) ^ syrExp u hu N - 2) /
              ((3 : ℝ) ^ N * 3) := by rw [hstR]; ring
  have h2a_ge2 : ∀ t : ℕ, (2 : ℝ) ≤ (2 : ℝ) ^ syrExp u hu t := fun t => by
    exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (syrExp_spec hu t).1)
  have hB_lt_alpha : ∀ N : ℕ, B N < α := fun N => by
    have hE_pos : 0 < E N := by dsimp [E]; linarith only [hR_gt1 N]
    have heq : B N + (2 : ℝ) ^ S N * E N / (3 : ℝ) ^ N = α := by
      dsimp [B, E, R, syrArchimedeanRemainder]
      field_simp [(by positivity : (2 : ℝ) ^ S N ≠ 0), (by positivity : (3 : ℝ) ^ N ≠ 0)]
      ring
    have hpos : 0 < (2 : ℝ) ^ S N * E N / (3 : ℝ) ^ N := by positivity
    linarith only [heq, hpos]
  have hB_mono : ∀ N : ℕ, B N ≤ B (N + 1) ∧ B N < α := fun N => by
    have hdiff_nn : 0 ≤ B (N + 1) - B N := by
      rw [hB_diff N]
      exact div_nonneg (mul_nonneg (by positivity) (by linarith only [h2a_ge2 N])) (by positivity)
    exact ⟨by linarith only [hdiff_nn], hB_lt_alpha N⟩
  let g : ℕ → ℝ := fun t => (2 : ℝ) ^ S t * ((2 : ℝ) ^ syrExp u hu t - 2) / (3 : ℝ) ^ t
  have hg_nn : ∀ t : ℕ, 0 ≤ g t := fun t => by
    dsimp [g]; exact div_nonneg (mul_nonneg (by positivity) (by linarith only [h2a_ge2 t])) (by positivity)
  have hB_sum : ∀ N : ℕ, B N = (u 0 : ℝ) + 1 + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, g t := by
    intro N
    induction N with
    | zero => simp [B, S]
    | succ N ih =>
        rw [Finset.sum_range_succ]
        have hd := hB_diff N
        have hg_eq : (1 / 3 : ℝ) * g N = (2 : ℝ) ^ S N * ((2 : ℝ) ^ syrExp u hu N - 2) / (3 : ℝ) ^ (N + 1) := by
          dsimp [g]; rw [pow_succ]; ring
        linarith only [ih, hd, hg_eq]
  have hsum_g : Summable g := by
    refine summable_of_sum_range_le (c := 3 * α) hg_nn fun N => ?_
    have hle := (hB_lt_alpha N).le
    rw [hB_sum N] at hle
    have hu0_nn : (0 : ℝ) ≤ (u 0 : ℝ) := Nat.cast_nonneg _
    linarith only [hle, hu0_nn]
  have hR_tail_zero : Tendsto (fun N : ℕ => (2 : ℝ) ^ S N * R N / (3 : ℝ) ^ N) atTop (nhds 0) := by
    have hlock := harmonic_convergence_forces_syracuse_carry_lock_and_homogeneous_limit hu hC hser
    let K_carry := Real.exp ((1 / (u 0 : ℝ) + C) / 3)
    let r_ratio : ℕ → ℝ := fun t => (2 : ℝ) ^ S t / (3 : ℝ) ^ t
    have hr_nn : ∀ t : ℕ, 0 ≤ r_ratio t := fun t => by dsimp [r_ratio]; positivity
    have hsum_ub : ∀ N : ℕ, ∑ t ∈ Finset.range N, r_ratio t ≤ 1 + K_carry * (u 0 : ℝ) * C := fun N => by
      cases N with
      | zero => simp; positivity
      | succ N' =>
          have hsp : Finset.range (N' + 1) = insert 0 (Finset.Icc 1 N') := by
            ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          have h0 : r_ratio 0 = 1 := by simp [r_ratio, S]
          have h1 := hlock.2.2.2.2.1 N'
          linarith only [h0, h1]
    have hsum_r : Summable r_ratio := summable_of_sum_range_le hr_nn hsum_ub
    have hid_B : ∀ N : ℕ, (2 : ℝ) ^ S N * R N / (3 : ℝ) ^ N =
        α - ((u 0 : ℝ) + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, r_ratio t) := fun N => by
      have hid := (syracuse_affine_sum_identity hu N).symm
      dsimp [R, syrArchimedeanRemainder]
      have hid' : (2 : ℝ) ^ S N * (u N : ℝ) / (3 : ℝ) ^ N =
          (u 0 : ℝ) + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, r_ratio t := hid.symm
      rw [← hid']
      field_simp [(by positivity : (2 : ℝ) ^ S N ≠ 0), (by positivity : (3 : ℝ) ^ N ≠ 0)]
      ring
    have hlim : Tendsto (fun N : ℕ => (u 0 : ℝ) + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, r_ratio t)
        atTop (nhds α) := tendsto_const_nhds.add (tendsto_const_nhds.mul hsum_r.hasSum.tendsto_sum_nat)
    have hsub : Tendsto (fun N : ℕ => α - ((u 0 : ℝ) + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, r_ratio t))
        atTop (nhds (α - α)) := tendsto_const_nhds.sub hlim
    rw [sub_self] at hsub
    exact hsub.congr fun N => (hid_B N).symm
  have halpha_eq : α = (u 0 : ℝ) + 1 + (1 / 3 : ℝ) * ∑' t : ℕ, g t := by
    have hE_eq : ∀ N : ℕ, B N = α - (2 : ℝ) ^ S N * E N / (3 : ℝ) ^ N := fun N => by
      dsimp [B, E, R, syrArchimedeanRemainder]
      field_simp [(by positivity : (2 : ℝ) ^ S N ≠ 0), (by positivity : (3 : ℝ) ^ N ≠ 0)]
      ring
    have hTE_tend : Tendsto (fun N : ℕ => (2 : ℝ) ^ S N * E N / (3 : ℝ) ^ N) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR_tail_zero
        (fun N => div_nonneg (mul_nonneg (by positivity) (by dsimp [E]; linarith only [hR_gt1 N])) (by positivity))
        (fun N => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp [E]; linarith only [hR_gt1 N])
          (by positivity)) (by positivity))
    have ht1 : Tendsto B atTop (nhds α) := by
      have ht := (tendsto_const_nhds (x := α)).sub hTE_tend
      rw [sub_zero] at ht
      exact ht.congr fun N => (hE_eq N).symm
    have ht2 : Tendsto B atTop (nhds ((u 0 : ℝ) + 1 + (1 / 3 : ℝ) * ∑' t : ℕ, g t)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hsum_g.hasSum.tendsto_sum_nat)).congr
        fun N => (hB_sum N).symm
    exact tendsto_nhds_unique ht1 ht2
  have hE_rec : ∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N * E (N + 1) = 3 * E N - ((2 : ℝ) ^ syrExp u hu N - 2) :=
    fun N => by dsimp [E]; have := hR_rec N; linarith only [this]
  have hE_div : ∀ M : ℝ, ∃ N : ℕ, M ≤ ∑ t ∈ Finset.range N, ((2 : ℝ) ^ syrExp u hu t - 2) / E t := by
    intro M
    let y : ℕ → ℝ := fun t => ((2 : ℝ) ^ syrExp u hu t - 2) / (3 * E t)
    have hy_bounds : ∀ t : ℕ, 0 ≤ y t ∧ y t ≤ 1 := fun t => by
      have hE_pos : 0 < E t := by dsimp [E]; linarith only [hR_gt1 t]
      have h2a := h2a_ge2 t
      have hlt : (2 : ℝ) ^ syrExp u hu t - 2 < 3 * E t := by
        have hmul := mul_lt_mul_of_pos_left (hR_gt1 (t + 1)) (by positivity : (0 : ℝ) < (2 : ℝ) ^ syrExp u hu t)
        have heq := hE_rec t
        have hE1 : 0 < (2 : ℝ) ^ syrExp u hu t * E (t + 1) := by
          dsimp [E]; exact mul_pos (by positivity) (by linarith only [hR_gt1 (t + 1)])
        linarith only [heq, hE1]
      exact ⟨by dsimp [y]; positivity, by dsimp [y]; rw [div_le_one (by linarith only [hE_pos])]; exact hlt.le⟩
    have hTE_tend : Tendsto (fun N : ℕ => (2 : ℝ) ^ S N * E N / (3 : ℝ) ^ N) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR_tail_zero
        (fun N => div_nonneg (mul_nonneg (by positivity) (by dsimp [E]; linarith only [hR_gt1 N])) (by positivity))
        (fun N => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp [E]; linarith only [hR_gt1 N])
          (by positivity)) (by positivity))
    have hprod_le : ∀ (f : ℕ → ℝ), (∀ i : ℕ, 0 ≤ f i ∧ f i ≤ 1) →
        ∀ n : ℕ, 1 - ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 - f i) := fun f hf n => by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, Finset.prod_range_succ]
          have hy0 := (hf n).1
          have hy1 := (hf n).2
          have hsnn : 0 ≤ ∑ i ∈ Finset.range n, f i := Finset.sum_nonneg fun i _ => (hf i).1
          have h1 : (1 - ∑ i ∈ Finset.range n, f i) * (1 - f n) ≤ (∏ i ∈ Finset.range n, (1 - f i)) * (1 - f n) :=
            mul_le_mul_of_nonneg_right ih (by linarith only [hy1])
          have h2 : 1 - (∑ i ∈ Finset.range n, f i + f n) ≤ (1 - ∑ i ∈ Finset.range n, f i) * (1 - f n) := by
            nlinarith only [hy0, hsnn]
          exact h2.trans h1
    have hblock : ∀ K : ℕ, ∃ n : ℕ, 1 / 2 ≤ ∑ i ∈ Finset.range n, y (K + i) := fun K => by
      let TK : ℝ := (2 : ℝ) ^ S K * E K / (3 : ℝ) ^ K
      have hTK_pos : 0 < TK := by dsimp [TK, E]; exact div_pos (mul_pos (by positivity) (by linarith only [hR_gt1 K])) (by positivity)
      obtain ⟨N₁, hN1⟩ := Metric.tendsto_atTop.mp hTE_tend (TK / 2) (by linarith only [hTK_pos])
      have hdist := hN1 (K + N₁) (by omega)
      have hpos_KN : 0 < (2 : ℝ) ^ S (K + N₁) * E (K + N₁) / (3 : ℝ) ^ (K + N₁) := by
        dsimp [E]; exact div_pos (mul_pos (by positivity) (by linarith only [hR_gt1 (K + N₁)])) (by positivity)
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos_KN] at hdist
      have hprod_eq := ltud_excess_prod hu hR_rec hR_gt1 K N₁
      change (2 : ℝ) ^ S (K + N₁) * E (K + N₁) / (3 : ℝ) ^ (K + N₁) =
        (∏ i ∈ Finset.range N₁, (1 - y (K + i))) * TK at hprod_eq
      have hmul : (∏ i ∈ Finset.range N₁, (1 - y (K + i))) * TK ≤ (1 / 2 : ℝ) * TK := by
        rw [← hprod_eq]
        linarith only [hdist]
      have h12 : ∏ i ∈ Finset.range N₁, (1 - y (K + i)) ≤ 1 / 2 := le_of_mul_le_mul_right hmul hTK_pos
      have hw := hprod_le (fun i => y (K + i)) (fun i => hy_bounds (K + i)) N₁
      exact ⟨N₁, by linarith only [hw, h12]⟩
    have hstep_k : ∀ k : ℕ, ∃ N : ℕ, (k : ℝ) / 2 ≤ ∑ t ∈ Finset.range N, y t := fun k => by
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
          obtain ⟨K, hK⟩ := ih
          obtain ⟨n, hn⟩ := hblock K
          refine ⟨K + n, ?_⟩
          rw [Finset.sum_range_add]; push_cast; linarith only [hK, hn]
    obtain ⟨N, hN⟩ := hstep_k (Nat.ceil (2 * max M 0))
    have hk_le : M ≤ (Nat.ceil (2 * max M 0) : ℝ) / 2 := by
      have h1 : 2 * max M 0 ≤ (Nat.ceil (2 * max M 0) : ℝ) := Nat.le_ceil _
      linarith only [h1, le_max_left M 0]
    have hy_le : ∑ t ∈ Finset.range N, y t ≤ ∑ t ∈ Finset.range N, ((2 : ℝ) ^ syrExp u hu t - 2) / E t :=
      Finset.sum_le_sum fun t _ => by
        have hE_pos : 0 < E t := by dsimp [E]; linarith only [hR_gt1 t]
        have h2a := h2a_ge2 t
        dsimp [y]
        exact div_le_div_of_nonneg_left (by linarith only [h2a]) hE_pos (by linarith only [hE_pos])
    exact ⟨N, hk_le.trans (hN.trans hy_le)⟩
  exact ⟨hR_boot, hR_gt1, h3_cap, hB_diff, hB_mono, halpha_eq, hE_rec, hE_div⟩

end CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore

-- APAF Bioinformatics | LiveTreeUniformDensityRefutationAndRemainderBootstrapCore.lean | Approved | 2026-12-13