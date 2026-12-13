/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.HighFloorUnboundedPigeonholePackingCore

/-!
# Multi-Tree High-Floor Disjoint Series Packing & `H-B1` Harmonic Barrier (`Track 40B`)

Upgrades `HighFloorUnboundedPigeonholePackingCore` from single-tree (`K = 1`) existence to
simultaneous multi-tree series packing across all pure-divergence live side-branch steps:

1. **`high_floor_unbounded_multi_tree_series_packing` (Unconditional):**
   Excludes at most `F - 1` steps hitting `[1, F)` via pigeonhole (`goodHighFloorSet u F N`),
   retains pure high-floor backward-closed invariance (`≥ F`), and packs `k = 9` Krasikov
   lower bounds simultaneously into `highFloorUnboundedCount F X`.
2. **`bigO_high_floor_pow81_forces_series_convergence_and_kills_slow_divergence`:**
   Weakens `o(X^(81/100))` to **Big-O** `O(X^(81/100))` to force uniform convergence of
   `∑_{t ∈ goodHighFloorSet} u_t^(-81/100)` and unconditionally rule out slow divergence
   `u_t ≤ B * (t + 1)^(100/81)`.
3. **`inverse_linear_tree_density_forces_unbounded_harmonic_convergence`:**
   Shows unconditionally (with zero `H-B2` or `unboundedOrbitCount` upper assumption) that
   `InverseLinearTreeDensity` (`c₀ / w` lower density for `ReachesSeed w`) forces
   `∑_{t ≤ N} 1 / u_t ≤ 22 / c₀`, ruling out `u_t = O(t)` and bounding dyadic shell visits.
-/

namespace CollatzAnalytic.MultiTreeHighFloorSeriesAndHarmonicBarrierCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.HighFloorUnboundedPigeonholePackingCore

/-! ## 1. Unconditional Multi-Tree High-Floor Disjoint Series Packing -/

private def HitsBelowFloor (u : ℕ → ℕ) (F t : ℕ) : Prop :=
  ∃ z ∈ Finset.Ico 1 F, ReachesSeed (orbitLiveSideRoot u t) z

/-- Indices `t ∈ [1, N]` along `u` whose live side-branch tree `ReachesSeed (orbitLiveSideRoot u t)`
stays completely disjoint from `[1, F)`. -/
noncomputable def goodHighFloorSet (u : ℕ → ℕ) (F N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun t => ¬ HitsBelowFloor u F t)

/-- **Unconditional Multi-Tree High-Floor Disjoint Series Packing (`Track 40B`):**
Along any pure-divergence `≥ F` tail `u` (`x₀ ≥ 1`, `UnboundedOrbit x₀`):
1. At most `F - 1` indices in `[1, N]` escape `goodHighFloorSet u F N` (`N ≤ card + (F - 1)`).
2. Every `n` inside any surviving tree `ReachesSeed (orbitLiveSideRoot u t)` (`t ∈ good`) is
   unbounded and stays `≥ F` under every `iterShortcut s n`.
3. Summing Krasikov `k = 9` across `{t ∈ goodHighFloorSet u F N | 22 * u t ≤ X}` packs cleanly
   below `highFloorUnboundedCount F X`. -/
theorem high_floor_unbounded_multi_tree_series_packing {x₀ : ℕ}
    (hx0 : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) (F : ℕ) :
    ∃ u : ℕ → ℕ,
      IsNonperiodicSyracuseOrbit u ∧
      ¬ ReachesSeed 1 (u 0) ∧
      (∀ t : ℕ, 1 ≤ t → F ≤ u t) ∧
      (∀ N : ℕ, N ≤ (goodHighFloorSet u F N).card + (F - 1)) ∧
      (∀ N t : ℕ, t ∈ goodHighFloorSet u F N → ∀ n : ℕ, ReachesSeed (orbitLiveSideRoot u t) n →
        UnboundedOrbit n ∧ ∀ s : ℕ, F ≤ iterShortcut s n) ∧
      (∀ N X : ℕ,
        ∑ t ∈ (goodHighFloorSet u F N).filter (fun t => 22 * u t ≤ X),
          ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) *
            (X : ℝ) ^ ((81 : ℝ) / 100) ≤
          (highFloorUnboundedCount F X : ℝ)) := by
  rcases unbounded_orbit_pure_divergence_sideBranch_packing hx0 hunb (max F 1) with
    ⟨u, hu_np, hgtF, hroots, hdisj⟩
  have hn1 : ¬ ReachesSeed 1 (u 0) := by
    rintro ⟨k, hk⟩
    have hlt := hgtF 0 k
    rw [hk] at hlt
    omega
  have huF : ∀ t : ℕ, 1 ≤ t → F ≤ u t := fun t _ => by
    have hlt := hgtF t 0
    simp only [iterShortcut] at hlt
    omega
  refine ⟨u, hu_np, hn1, huF, ?_, ?_, ?_⟩
  · intro N
    let allT := Finset.Icc 1 N
    let badT := allT.filter (HitsBelowFloor u F)
    let pickBad : ℕ → ℕ := fun t => if h : HitsBelowFloor u F t then h.choose else 0
    have hpick : ∀ t ∈ badT, pickBad t ∈ Finset.Ico 1 F ∧ ReachesSeed (orbitLiveSideRoot u t) (pickBad t) :=
      fun t ht => by
        have hm : HitsBelowFloor u F t := (Finset.mem_filter.mp ht).2
        dsimp [pickBad]; simp only [hm, ↓reduceDIte]; exact hm.choose_spec
    have hbad_le : badT.card ≤ (Finset.Ico 1 F).card := by
      refine Finset.card_le_card_of_injOn pickBad (fun t ht => (hpick t ht).1) fun t₁ ht1 t₂ ht2 heq => ?_
      have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht1).1).1
      have ha2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht2).1).1
      by_contra hne
      have hz1 := (hpick t₁ ht1).2
      have hz2 := heq ▸ (hpick t₂ ht2).2
      exact hdisj t₁ t₂ ha1 ha2 hne (pickBad t₁) ⟨hz1, hz2⟩
    have hpart : badT.card + (goodHighFloorSet u F N).card = allT.card := by
      unfold goodHighFloorSet badT
      exact Finset.card_filter_add_card_filter_not (s := allT) (p := HitsBelowFloor u F)
    have hIco : (Finset.Ico 1 F).card = F - 1 := Nat.card_Ico 1 F
    have hIcc : allT.card = N := by simp [allT]
    omega
  · intro N t ht n hn
    have hm := Finset.mem_filter.mp ht
    have ha := (Finset.mem_Icc.mp hm.1).1
    have hp := hroots t ha
    refine ⟨hp.2.2.2.2.2.2.2 n hn, fun s => ?_⟩
    rcases hn with ⟨m, hm_eq⟩
    have hn1_pos : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      have hsc0 : ∀ k : ℕ, iterShortcut k 0 = 0 := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [iterShortcut_succ_right, ih]; rfl
      rw [hn0, hsc0] at hm_eq
      linarith only [hp.1, hm_eq]
    have hpos_it : ∀ k : ℕ, 1 ≤ n → 1 ≤ iterShortcut k n := fun k hn1' => by
      induction k with
      | zero => exact hn1'
      | succ k ih =>
          rw [iterShortcut_succ_right]; unfold shortcutStep
          split_ifs <;> omega
    by_cases hsm : s ≤ m
    · have hreach_s : ReachesSeed (orbitLiveSideRoot u t) (iterShortcut s n) :=
        ⟨m - s, by rw [← iterShortcut_add, Nat.add_sub_cancel' hsm, hm_eq]⟩
      by_contra hltF
      exact hm.2 ⟨iterShortcut s n, Finset.mem_Ico.mpr ⟨hpos_it s hn1_pos, by omega⟩, hreach_s⟩
    · have hgt : 1 ≤ s - m := by omega
      have hstep : iterShortcut s n = iterShortcut (s - m) (orbitLiveSideRoot u t) := by
        rw [← hm_eq, ← iterShortcut_add, Nat.add_sub_cancel' (by omega)]
      rw [hstep]
      have hlt_max := hp.2.2.2.2.2.2.1 (s - m) hgt
      exact le_trans (le_max_left F 1) hlt_max.le
  · intro N X
    let S := (goodHighFloorSet u F N).filter (fun t => 22 * u t ≤ X)
    let A : ℕ → Finset ℕ := fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))
    have hdisj_S : (S : Set ℕ).PairwiseDisjoint A := fun t₁ ht1 t₂ ht2 hne =>
      Finset.disjoint_left.mpr fun n hn1 hn2 => by
        rw [Finset.mem_filter] at hn1 hn2
        have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht1).1).1).1
        have ha2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht2).1).1).1
        exact hdisj t₁ t₂ ha1 ha2 hne n ⟨hn1.2, hn2.2⟩
    have hsub : S.biUnion A ⊆ (Finset.Icc 1 X).filter (fun n => UnboundedOrbit n ∧ ∀ s : ℕ, F ≤ iterShortcut s n) := by
      intro n hn
      rcases Finset.mem_biUnion.mp hn with ⟨t, ht, hnt⟩
      rw [Finset.mem_filter] at hnt ⊢
      have ht_good := (Finset.mem_filter.mp ht).1
      have hm := Finset.mem_filter.mp ht_good
      have ha := (Finset.mem_Icc.mp hm.1).1
      have hp := hroots t ha
      have hinv : UnboundedOrbit n ∧ ∀ s : ℕ, F ≤ iterShortcut s n := by
        refine ⟨hp.2.2.2.2.2.2.2 n hnt.2, fun s => ?_⟩
        rcases hnt.2 with ⟨m, hm_eq⟩
        have hn1_pos : 1 ≤ n := (Finset.mem_Icc.mp hnt.1).1
        have hpos_it : ∀ k : ℕ, 1 ≤ iterShortcut k n := fun k => by
          induction k with
          | zero => exact hn1_pos
          | succ k ih => rw [iterShortcut_succ_right]; unfold shortcutStep; split_ifs <;> omega
        by_cases hsm : s ≤ m
        · have hreach_s : ReachesSeed (orbitLiveSideRoot u t) (iterShortcut s n) :=
            ⟨m - s, by rw [← iterShortcut_add, Nat.add_sub_cancel' hsm, hm_eq]⟩
          by_contra hltF
          exact hm.2 ⟨iterShortcut s n, Finset.mem_Ico.mpr ⟨hpos_it s, by omega⟩, hreach_s⟩
        · have hstep : iterShortcut s n = iterShortcut (s - m) (orbitLiveSideRoot u t) := by
            rw [← hm_eq, ← iterShortcut_add, Nat.add_sub_cancel' (by omega)]
          rw [hstep]
          exact (le_trans (le_max_left F 1) (hp.2.2.2.2.2.2.1 (s - m) (by omega)).le)
      exact ⟨hnt.1, hinv⟩
    have hcard_pack : ∑ t ∈ S, seedReachCount (ReachesSeed (orbitLiveSideRoot u t)) X ≤
        highFloorUnboundedCount F X := by
      unfold seedReachCount highFloorUnboundedCount
      rw [← Finset.card_biUnion hdisj_S]
      refine Finset.card_le_card fun n hn => ?_
      have hmem := hsub hn
      simp only [Finset.mem_filter] at hmem ⊢
      exact hmem
    have hterm_le : ∀ t ∈ S,
        ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) *
            (X : ℝ) ^ ((81 : ℝ) / 100) ≤
          (seedReachCount (ReachesSeed (orbitLiveSideRoot u t)) X : ℝ) := fun t ht => by
      have ht_good := (Finset.mem_filter.mp ht).1
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht_good).1).1
      have h22 : 22 * u t ≤ X := (Finset.mem_filter.mp ht).2
      have hp := hroots t ht1
      have hk9 := seed_invariant_count_k9_lower_bound (reachesSeed_isBackwardClosed (orbitLiveSideRoot u t))
        hp.1 hp.2.2.1 (reachesSeed_self _) (le_trans hp.2.2.2.1.le h22)
      have hwR : ((orbitLiveSideRoot u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100) ≤ ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hp.2.2.2.1.le) (by norm_num)
      have hw_pos : 0 < ((orbitLiveSideRoot u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hp.1) _
      have hfrac := one_div_le_one_div_of_le (by positivity : 0 < (1000000 : ℝ) * 63673 *
          ((orbitLiveSideRoot u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100)) (mul_le_mul_of_nonneg_left hwR (by positivity))
      exact le_trans (mul_le_mul_of_nonneg_right hfrac (by positivity)) hk9
    calc ∑ t ∈ S, ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) *
            (X : ℝ) ^ ((81 : ℝ) / 100)
        ≤ ∑ t ∈ S, (seedReachCount (ReachesSeed (orbitLiveSideRoot u t)) X : ℝ) := Finset.sum_le_sum hterm_le
      _ ≤ (highFloorUnboundedCount F X : ℝ) := by exact_mod_cast hcard_pack

/-! ## 2. Big-O `O(X^(81/100))` High-Floor Series Convergence & Slow-Divergence Barrier -/

private lemma mth_harmonic_two_pow_lower_bound :
    ∀ m : ℕ, (1 : ℝ) + (m : ℝ) / 2 ≤ ∑ t ∈ (Finset.Icc 1 (2 ^ m) : Finset ℕ), (1 : ℝ) / (t : ℝ)
  | 0 => by simp
  | m + 1 => by
      have ih := mth_harmonic_two_pow_lower_bound m
      have hpow_le : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
      have hsplit : (Finset.Icc 1 (2 ^ (m + 1)) : Finset ℕ) =
          (Finset.Icc 1 (2 ^ m) : Finset ℕ) ∪ (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) : Finset ℕ) := by
        ext t; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 (2 ^ m) : Finset ℕ)
          (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) : Finset ℕ) :=
        Finset.disjoint_left.mpr fun t h1 h2 => by
          rw [Finset.mem_Icc] at h1 h2; omega
      have htail : (1 / 2 : ℝ) ≤
          ∑ t ∈ (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) : Finset ℕ), (1 : ℝ) / (t : ℝ) := by
        have hterm : ∀ t ∈ (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) : Finset ℕ),
            (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (t : ℝ) := fun t ht => by
          have ht_mem := Finset.mem_Icc.mp ht
          exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (by omega : 0 < t)) (by exact_mod_cast ht_mem.2)
        have hcard : (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) : Finset ℕ).card = 2 ^ m := by
          rw [Nat.card_Icc, pow_succ']; omega
        calc (1 / 2 : ℝ) = ((2 ^ m : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
              push_cast; rw [pow_succ']; field_simp
          _ = ∑ _t ∈ (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) : Finset ℕ),
                (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
          _ ≤ ∑ t ∈ (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) : Finset ℕ), (1 : ℝ) / (t : ℝ) :=
              Finset.sum_le_sum hterm
      rw [hsplit, Finset.sum_union hdisj]
      push_cast; linarith only [ih, htail]

/-- **`O(X^(81/100))` High-Floor Series Convergence & Slow-Divergence Extinction (`Track 40B`):**
Weakens `o(X^(81/100))` to Big-O `highFloorUnboundedCount F X ≤ C * X^(81/100)`:
1. Forces uniform convergence `∑_{t ∈ goodHighFloorSet u F N} u_t^(-81/100) ≤ C_KL * 22^(81/100) * C`.
2. Unconditionally eliminates every slowly diverging orbit (`u_t ≤ B * t^(100/81)`). -/
theorem bigO_high_floor_pow81_forces_series_convergence_and_kills_slow_divergence
    (hbigO : ∃ F : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (highFloorUnboundedCount F X : ℝ) ≤ C * (X : ℝ) ^ ((81 : ℝ) / 100)) :
    ∃ F : ℕ, ∃ C_ser : ℝ, 0 < C_ser ∧ ∀ x₀ : ℕ, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ u : ℕ → ℕ,
        IsNonperiodicSyracuseOrbit u ∧ ¬ ReachesSeed 1 (u 0) ∧ (∀ t : ℕ, 1 ≤ t → F ≤ u t) ∧
        (∀ N : ℕ, ∑ t ∈ goodHighFloorSet u F N, ((u t : ℝ) ^ (-((81 : ℝ) / 100))) ≤ C_ser) ∧
        ¬ ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, 1 ≤ t → (u t : ℝ) ≤ B * (t : ℝ) ^ ((100 : ℝ) / 81) := by
  rcases hbigO with ⟨F, C, hC_pos, X₀, hX0⟩
  let C_ser : ℝ := (1000000 : ℝ) * 63673 * (22 : ℝ) ^ ((81 : ℝ) / 100) * C
  have hCser_pos : 0 < C_ser := by dsimp [C_ser]; positivity
  refine ⟨F, C_ser, hCser_pos, fun x₀ hx0 hunb => ?_⟩
  rcases high_floor_unbounded_multi_tree_series_packing hx0 hunb F with
    ⟨u, hu_np, hn1, huF, hmiss, _, hpack⟩
  have hser : ∀ N : ℕ, ∑ t ∈ goodHighFloorSet u F N, ((u t : ℝ) ^ (-((81 : ℝ) / 100))) ≤ C_ser := by
    intro N
    let X := max (max X₀ 1) ((Finset.Icc 1 N).sup (fun t => 22 * u t))
    have hX_X0 : X₀ ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
    have hX_1 : 1 ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
    have hX_pos : 0 < (X : ℝ) ^ ((81 : ℝ) / 100) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hX_1) _
    have hfilt : (goodHighFloorSet u F N).filter (fun t => 22 * u t ≤ X) = goodHighFloorSet u F N := by
      rw [Finset.filter_eq_self]
      intro t ht
      have ht_icc := (Finset.mem_filter.mp ht).1
      exact le_trans (Finset.le_sup (f := fun t => 22 * u t) ht_icc) (le_max_right _ _)
    have hp := (hpack N X).trans (hX0 X hX_X0)
    rw [hfilt, ← Finset.sum_mul] at hp
    have hsum_le : ∑ t ∈ goodHighFloorSet u F N,
          ((1 : ℝ) / ((1000000 : ℝ) * 63673 * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) ≤ C :=
      le_of_mul_le_mul_right hp hX_pos
    have hterm_eq : ∀ t ∈ goodHighFloorSet u F N,
        (u t : ℝ) ^ (-((81 : ℝ) / 100)) =
          ((1000000 : ℝ) * 63673 * (22 : ℝ) ^ ((81 : ℝ) / 100)) *
            ((1 : ℝ) / ((1000000 : ℝ) * 63673 * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) := fun t ht => by
      have hut1 : 1 ≤ u t := (hu_np.1 t).1
      have hut_pos : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast hut1
      have hr22 : ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100) =
          (22 : ℝ) ^ ((81 : ℝ) / 100) * (u t : ℝ) ^ ((81 : ℝ) / 100) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hut_pos.le]
      rw [Real.rpow_neg hut_pos.le, hr22]
      have h1 : 0 < (22 : ℝ) ^ ((81 : ℝ) / 100) := by positivity
      have h2 : 0 < (u t : ℝ) ^ ((81 : ℝ) / 100) := by positivity
      field_simp [h1.ne', h2.ne']
    calc ∑ t ∈ goodHighFloorSet u F N, ((u t : ℝ) ^ (-((81 : ℝ) / 100)))
        = ∑ t ∈ goodHighFloorSet u F N,
            ((1000000 : ℝ) * 63673 * (22 : ℝ) ^ ((81 : ℝ) / 100)) *
              ((1 : ℝ) / ((1000000 : ℝ) * 63673 * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) :=
          Finset.sum_congr rfl hterm_eq
      _ = ((1000000 : ℝ) * 63673 * (22 : ℝ) ^ ((81 : ℝ) / 100)) *
            ∑ t ∈ goodHighFloorSet u F N,
              ((1 : ℝ) / ((1000000 : ℝ) * 63673 * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((1000000 : ℝ) * 63673 * (22 : ℝ) ^ ((81 : ℝ) / 100)) * C :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = C_ser := rfl
  refine ⟨u, hu_np, hn1, huF, hser, ?_⟩
  rintro ⟨B, hB_pos, hBu⟩
  let m : ℕ := Nat.ceil (2 * (B ^ ((81 : ℝ) / 100) * C_ser + (F : ℝ))) + 1
  let N := 2 ^ m
  have hharm := mth_harmonic_two_pow_lower_bound m
  have hgood_lb : ∑ t ∈ goodHighFloorSet u F N, (1 : ℝ) / (t : ℝ) ≤ B ^ ((81 : ℝ) / 100) * C_ser := by
    have hterm : ∀ t ∈ goodHighFloorSet u F N,
        (1 : ℝ) / (t : ℝ) ≤ B ^ ((81 : ℝ) / 100) * (u t : ℝ) ^ (-((81 : ℝ) / 100)) := fun t ht => by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
      have hut_pos : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hu_np.1 t).1
      have hpow : (u t : ℝ) ^ ((81 : ℝ) / 100) ≤ (B * (t : ℝ) ^ ((100 : ℝ) / 81)) ^ ((81 : ℝ) / 100) :=
        Real.rpow_le_rpow hut_pos.le (hBu t ht1) (by norm_num)
      rw [Real.mul_rpow hB_pos.le (by positivity), ← Real.rpow_mul ht_pos.le] at hpow
      have hexp : ((100 : ℝ) / 81) * ((81 : ℝ) / 100) = 1 := by norm_num
      rw [hexp, Real.rpow_one] at hpow
      rw [Real.rpow_neg hut_pos.le, one_div]
      have hBpow : 0 < B ^ ((81 : ℝ) / 100) := by positivity
      have hupow : 0 < (u t : ℝ) ^ ((81 : ℝ) / 100) := by positivity
      calc (t : ℝ)⁻¹ = (B ^ ((81 : ℝ) / 100) * (t : ℝ))⁻¹ * B ^ ((81 : ℝ) / 100) := by
            field_simp [ht_pos.ne', hBpow.ne']
        _ ≤ ((u t : ℝ) ^ ((81 : ℝ) / 100))⁻¹ * B ^ ((81 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hupow hpow) hBpow.le
        _ = B ^ ((81 : ℝ) / 100) * ((u t : ℝ) ^ ((81 : ℝ) / 100))⁻¹ := by ring
    calc ∑ t ∈ goodHighFloorSet u F N, (1 : ℝ) / (t : ℝ)
        ≤ ∑ t ∈ goodHighFloorSet u F N, B ^ ((81 : ℝ) / 100) * (u t : ℝ) ^ (-((81 : ℝ) / 100)) :=
          Finset.sum_le_sum hterm
      _ = B ^ ((81 : ℝ) / 100) * ∑ t ∈ goodHighFloorSet u F N, (u t : ℝ) ^ (-((81 : ℝ) / 100)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ B ^ ((81 : ℝ) / 100) * C_ser := mul_le_mul_of_nonneg_left (hser N) (by positivity)
  have hdiff_sum : ∑ t ∈ (Finset.Icc 1 N : Finset ℕ), (1 : ℝ) / (t : ℝ) ≤
      (∑ t ∈ goodHighFloorSet u F N, (1 : ℝ) / (t : ℝ)) + ((F - 1 : ℕ) : ℝ) := by
    let bad := (Finset.Icc 1 N).filter (fun t => ¬ ¬ HitsBelowFloor u F t)
    have hsplit : ∑ t ∈ (Finset.Icc 1 N : Finset ℕ), (1 : ℝ) / (t : ℝ) =
        ∑ t ∈ goodHighFloorSet u F N, (1 : ℝ) / (t : ℝ) + ∑ t ∈ bad, (1 : ℝ) / (t : ℝ) := by
      unfold goodHighFloorSet
      symm
      exact Finset.sum_filter_add_sum_filter_not (s := (Finset.Icc 1 N : Finset ℕ))
        (p := fun t => ¬ HitsBelowFloor u F t) (f := fun t : ℕ => (1 : ℝ) / (t : ℝ))
    have hbad_card : bad.card ≤ F - 1 := by
      have hm := hmiss N
      have hp : (goodHighFloorSet u F N).card + bad.card = (Finset.Icc 1 N).card := by
        unfold goodHighFloorSet bad
        exact Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N)
          (p := fun t => ¬ HitsBelowFloor u F t)
      have hIcc : (Finset.Icc 1 N).card = N := by simp
      omega
    have hbad_sum : ∑ t ∈ bad, (1 : ℝ) / (t : ℝ) ≤ ((F - 1 : ℕ) : ℝ) := by
      calc ∑ t ∈ bad, (1 : ℝ) / (t : ℝ)
          ≤ ∑ _t ∈ bad, (1 : ℝ) := Finset.sum_le_sum fun t ht => by
            have ht1 : 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
            exact div_le_one_of_le₀ (by exact_mod_cast ht1) (Nat.cast_nonneg _)
        _ = (bad.card : ℝ) := by simp
        _ ≤ ((F - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hbad_card
    linarith
  have hm_big : 2 * (B ^ ((81 : ℝ) / 100) * C_ser + (F : ℝ)) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hF_le : ((F - 1 : ℕ) : ℝ) ≤ (F : ℝ) := Nat.cast_le.mpr (Nat.sub_le F 1)
  linarith only [hharm, hgood_lb, hdiff_sum, hm_big, hF_le]

/-! ## 3. Inverse-Linear `H-B1` Harmonic Convergence & Shell-Visit Barrier (`Zero H-B2`) -/

/-- **Inverse-Linear Backward-Tree Density (`H-B1_inv`):**
Every live (`3 ∤ w`) odd seed `w ≥ 1` has lower asymptotic density `≥ c₀ / w`. -/
def InverseLinearTreeDensity : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w : ℕ, 1 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
    ∃ X_w : ℕ, ∀ X : ℕ, X_w ≤ X → (c₀ / (w : ℝ)) * (X : ℝ) ≤ (seedReachCount (ReachesSeed w) X : ℝ)

/-- **`InverseLinearTreeDensity` Forces Harmonic Convergence `∑ 1 / u_t ≤ 22 / c₀` (`Track 40B`):**
With zero `H-B2` or `unboundedOrbitCount` hypothesis, any hypothetical `UnboundedOrbit` under
`InverseLinearTreeDensity` must obey `∑_{t=1}^N 1 / u_t ≤ 22 / c₀`, ruling out `u_t = O(t)`
and bounding every dyadic-shell visit count by `(22 / c₀) * 2^(K + 1)`. -/
theorem inverse_linear_tree_density_forces_unbounded_harmonic_convergence
    (hdens : InverseLinearTreeDensity) {x₀ : ℕ} (hx0 : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ u : ℕ → ℕ,
      IsNonperiodicSyracuseOrbit u ∧
      ¬ ReachesSeed 1 (u 0) ∧
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ 22 / c₀) ∧
      (¬ ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, 1 ≤ t → (u t : ℝ) ≤ B * (t : ℝ)) ∧
      (∀ N K : ℕ, (((Finset.Icc 1 N).filter (fun t => u t < 2 ^ (K + 1))).card : ℝ) ≤
        (22 / c₀) * (2 : ℝ) ^ (K + 1)) := by
  rcases hdens with ⟨c₀, hc₀_pos, hcd⟩
  rcases unbounded_orbit_pure_divergence_sideBranch_packing hx0 hunb 1 with
    ⟨u, hu_np, hgt1, hroots, hdisj⟩
  have hn1 : ¬ ReachesSeed 1 (u 0) := by
    rintro ⟨k, hk⟩
    have hlt := hgt1 0 k
    rw [hk] at hlt
    omega
  have hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ 22 / c₀ := by
    intro N
    by_cases hN0 : N = 0
    · subst hN0; simp; positivity
    · let X_fn : ℕ → ℕ := fun t =>
        if ht : 1 ≤ t then (hcd (orbitLiveSideRoot u t) (hroots t ht).1 (hroots t ht).2.1
          (hroots t ht).2.2.1).choose else 1
      let X := max 1 ((Finset.Icc 1 N).sup X_fn)
      have hX1 : 1 ≤ X := le_max_left _ _
      have hXr_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
      let S := Finset.Icc 1 N
      let A : ℕ → Finset ℕ := fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))
      have hdisj_S : (S : Set ℕ).PairwiseDisjoint A := fun t₁ ht1 t₂ ht2 hne =>
        Finset.disjoint_left.mpr fun n hn1' hn2' => by
          rw [Finset.mem_filter] at hn1' hn2'
          exact hdisj t₁ t₂ (Finset.mem_Icc.mp ht1).1 (Finset.mem_Icc.mp ht2).1 hne n ⟨hn1'.2, hn2'.2⟩
      have hsub : S.biUnion A ⊆ Finset.Icc 1 X := fun n hn => by
        rcases Finset.mem_biUnion.mp hn with ⟨_, _, hnt⟩
        exact (Finset.mem_filter.mp hnt).1
      have hcard_pack : ∑ t ∈ S, (seedReachCount (ReachesSeed (orbitLiveSideRoot u t)) X : ℝ) ≤ (X : ℝ) := by
        have hnat : ∑ t ∈ S, seedReachCount (ReachesSeed (orbitLiveSideRoot u t)) X ≤ X := by
          unfold seedReachCount
          rw [← Finset.card_biUnion hdisj_S]
          exact (Finset.card_le_card hsub).trans (by simp)
        exact_mod_cast hnat
      have hterm_lb : ∀ t ∈ S, (c₀ / (22 * (u t : ℝ))) * (X : ℝ) ≤
          (seedReachCount (ReachesSeed (orbitLiveSideRoot u t)) X : ℝ) := fun t ht => by
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have hp := hroots t ht1
        have hXw : X_fn t ≤ X := le_trans (Finset.le_sup ht) (le_max_right _ _)
        have hspec := (hcd (orbitLiveSideRoot u t) hp.1 hp.2.1 hp.2.2.1).choose_spec
        have hX_ge : (hcd (orbitLiveSideRoot u t) hp.1 hp.2.1 hp.2.2.1).choose ≤ X := by
          simpa [X_fn, ht1] using hXw
        have hdlb := hspec X hX_ge
        have hw_pos : (0 : ℝ) < (orbitLiveSideRoot u t : ℝ) := by exact_mod_cast hp.1
        have h22_ge : (orbitLiveSideRoot u t : ℝ) ≤ 22 * (u t : ℝ) := by exact_mod_cast hp.2.2.2.1.le
        have hfrac : c₀ / (22 * (u t : ℝ)) ≤ c₀ / (orbitLiveSideRoot u t : ℝ) :=
          div_le_div_of_nonneg_left hc₀_pos.le hw_pos h22_ge
        exact (mul_le_mul_of_nonneg_right hfrac hXr_pos.le).trans hdlb
      have hsum_X : (∑ t ∈ S, (c₀ / 22) * ((1 : ℝ) / (u t : ℝ))) * (X : ℝ) ≤ (X : ℝ) := by
        calc (∑ t ∈ S, (c₀ / 22) * ((1 : ℝ) / (u t : ℝ))) * (X : ℝ)
            = ∑ t ∈ S, (c₀ / (22 * (u t : ℝ))) * (X : ℝ) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by ring
          _ ≤ ∑ t ∈ S, (seedReachCount (ReachesSeed (orbitLiveSideRoot u t)) X : ℝ) := Finset.sum_le_sum hterm_lb
          _ ≤ (X : ℝ) := hcard_pack
      have hc22 : (c₀ / 22) * ∑ t ∈ S, ((1 : ℝ) / (u t : ℝ)) ≤ 1 := by
        rw [Finset.mul_sum]
        exact le_of_mul_le_mul_right (by simpa [one_mul] using hsum_X) hXr_pos
      calc ∑ t ∈ S, (1 : ℝ) / (u t : ℝ)
          = (22 / c₀) * ((c₀ / 22) * ∑ t ∈ S, (1 : ℝ) / (u t : ℝ)) := by field_simp [hc₀_pos.ne']
        _ ≤ (22 / c₀) * 1 := mul_le_mul_of_nonneg_left hc22 (by positivity)
        _ = 22 / c₀ := mul_one _
  refine ⟨c₀, hc₀_pos, u, hu_np, hn1, hser, ?_, ?_⟩
  · rintro ⟨B, hB_pos, hBu⟩
    let m : ℕ := Nat.ceil (2 * (B * (22 / c₀))) + 1
    have hharm := mth_harmonic_two_pow_lower_bound m
    have hle_sum : ∑ t ∈ (Finset.Icc 1 (2 ^ m) : Finset ℕ), (1 : ℝ) / (t : ℝ) ≤ B * (22 / c₀) := by
      calc ∑ t ∈ (Finset.Icc 1 (2 ^ m) : Finset ℕ), (1 : ℝ) / (t : ℝ)
          ≤ ∑ t ∈ (Finset.Icc 1 (2 ^ m) : Finset ℕ), B * ((1 : ℝ) / (u t : ℝ)) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
            have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
            have hut_pos : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hu_np.1 t).1
            rw [mul_one_div, le_div_iff₀ hut_pos, div_mul_eq_mul_div, one_mul, div_le_iff₀ ht_pos]
            linarith [hBu t ht1]
        _ = B * ∑ t ∈ (Finset.Icc 1 (2 ^ m) : Finset ℕ), (1 : ℝ) / (u t : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ B * (22 / c₀) := mul_le_mul_of_nonneg_left (hser (2 ^ m)) hB_pos.le
    have hm_big : 2 * (B * (22 / c₀)) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    linarith only [hharm, hle_sum, hm_big]
  · intro N K
    let F_K := (Finset.Icc 1 N).filter (fun t => u t < 2 ^ (K + 1))
    have hterm : ∀ t ∈ F_K, (1 : ℝ) / (2 : ℝ) ^ (K + 1) ≤ (1 : ℝ) / (u t : ℝ) := fun t ht => by
      have hut : u t < 2 ^ (K + 1) := (Finset.mem_filter.mp ht).2
      have hut1 : 1 ≤ u t := (hu_np.1 t).1
      exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hut1) (by exact_mod_cast hut.le)
    have hcard_le : ((F_K.card : ℝ) / (2 : ℝ) ^ (K + 1)) ≤ 22 / c₀ := calc
      (F_K.card : ℝ) / (2 : ℝ) ^ (K + 1) = ∑ _t ∈ F_K, (1 : ℝ) / (2 : ℝ) ^ (K + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ t ∈ F_K, (1 : ℝ) / (u t : ℝ) := Finset.sum_le_sum hterm
      _ ≤ ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ 22 / c₀ := hser N
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (K + 1) := by positivity
    exact (div_le_iff₀ h2pos).mp hcard_le

end CollatzAnalytic.MultiTreeHighFloorSeriesAndHarmonicBarrierCore

-- APAF Bioinformatics | MultiTreeHighFloorSeriesAndHarmonicBarrierCore.lean | Approved | 2026-12-13
