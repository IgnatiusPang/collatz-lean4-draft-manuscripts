/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AbelianSummationByPartsAndSubcriticalSaturationBase
import CollatzAnalytic.TailRecordSideRootAntiStarvationCore
import CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore

/-!
# Unconditional Strict Tail Records & Trap-Free Cesàro Cascade (`Track 52C` Part 2)

Closes `Tier 3C` tail-record bootstrapping prior to harmonic convergence:

1. **`unconditional_arbitrarily_high_strict_tail_record`:** Every `IsNonperiodicSyracuseOrbit u`
   unconditionally admits arbitrarily late strict tail-record valleys `N_rec ≥ N₀` (`u N_rec > B`,
   `∀ m > N_rec, u N_rec + 2 ≤ u m`) purely from injectivity and oddness.
2. **`unconditional_pre_harmonic_side_root_anti_starvation`:** Pairs `unconditional_arbitrarily_high_strict_tail_record`
   with `tail_record_side_root_anti_starvation`, unconditionally escaping every `DE-0109`
   `(4^k - 1)/3` root and `DE-0111` bounded trap prior to any harmonic assumption.
3. **`PostRecordTrapFreeCesaroValleyLogDensity` & `cesaro_valley_implies_post_record_trap_free_cesaro`:**
   Restricts `CesaroValleySideRootLinearLogDensity` to post-record trap-free valley windows
   `t ∈ [N_rec + 1, N] \ F`.
4. **`tao_2019_plus_trap_free_cesaro_drives_coupled_wu_horizon_and_escape`:** Drives both the
   `DualRemainderInfiniteProductAndCesaroValleyCore` envelope and the `TailRecordSideRootAntiStarvationCore`
   coupled `Wu κ = 9` Baker horizon under `TaoAlmostAllArbitrarilySmall` + `PostRecordTrapFreeCesaroValleyLogDensity`.
-/

namespace CollatzAnalytic.UnconditionalTailRecordAndTrapFreeCesaroCascadeCore

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore
open CollatzAnalytic.TailRecordSideRootAntiStarvationCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore

/-! ## 1. Unconditional Tail Records & Pre-Harmonic Side-Root Escape -/

private lemma nonperiodic_orbit_eventually_gt {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ∀ K : ℕ, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → K < u m
  | 0 => ⟨0, fun m _ => (hu.1 m).1⟩
  | K + 1 => by
      obtain ⟨M₁, hM1⟩ := nonperiodic_orbit_eventually_gt hu K
      by_cases hex : ∃ j : ℕ, M₁ ≤ j ∧ u j = K + 1
      · rcases hex with ⟨j, hj_ge, hj_eq⟩
        refine ⟨j + 1, fun m hm => ?_⟩
        have hm1 : M₁ ≤ m := le_trans hj_ge (by omega)
        have hlt : K < u m := hM1 m hm1
        have hne : u m ≠ u j := fun heq => absurd (hu.2.1 heq) (by omega)
        rw [hj_eq] at hne
        omega
      · refine ⟨M₁, fun m hm => ?_⟩
        have hlt : K < u m := hM1 m hm
        have hne : u m ≠ K + 1 := fun heq => hex ⟨m, hm, heq⟩
        omega

/-- **Unconditional Arbitrarily High Strict Tail Record (`Track 52C`):**
Every non-periodic Syracuse orbit `u` (without assuming harmonic summability) unconditionally
hits arbitrarily large strict lower records `N_rec ≥ N₀` with `B < u N_rec` and
`u N_rec + 2 ≤ u m` for all `m > N_rec`. -/
theorem unconditional_arbitrarily_high_strict_tail_record
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N₀ B : ℕ) :
    ∃ N_rec : ℕ, N₀ ≤ N_rec ∧ B < u N_rec ∧ ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m := by
  obtain ⟨M_B, hMB⟩ := nonperiodic_orbit_eventually_gt hu B
  let N₁ := max N₀ M_B
  obtain ⟨M_hi, hMhi⟩ := nonperiodic_orbit_eventually_gt hu (u N₁ + 1)
  let M_end := max N₁ M_hi
  have hne : (Finset.Icc N₁ M_end).Nonempty := ⟨N₁, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  obtain ⟨N_rec, hN_mem, hN_min⟩ := Finset.exists_min_image (Finset.Icc N₁ M_end) u hne
  have hN_icc := Finset.mem_Icc.mp hN_mem
  have hN_le_N1 : u N_rec ≤ u N₁ := hN_min N₁ (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
  refine ⟨N_rec, le_trans (le_max_left _ _) hN_icc.1, hMB N_rec (le_trans (le_max_right _ _) hN_icc.1), ?_⟩
  intro m hm
  have hodd_rec : u N_rec % 2 = 1 := (hu.1 N_rec).2
  have hodd_m : u m % 2 = 1 := (hu.1 m).2
  have hlt : u N_rec < u m := by
    by_cases hm_end : m ≤ M_end
    · have hm_mem : m ∈ Finset.Icc N₁ M_end := Finset.mem_Icc.mpr ⟨le_trans hN_icc.1 hm.le, hm_end⟩
      have hle : u N_rec ≤ u m := hN_min m hm_mem
      have hne_u : u m ≠ u N_rec := fun heq => absurd (hu.2.1 heq) (by omega)
      omega
    · have hm_gt : u N₁ + 1 < u m := hMhi m (le_trans (le_max_right N₁ M_hi) (by omega))
      omega
  omega

/-- **Unconditional Pre-Harmonic Side-Root Anti-Starvation (`Track 52C`):**
Prior to any harmonic convergence assumption, every non-periodic Syracuse orbit `u` unconditionally
attains arbitrarily high strict tail records `N_rec ≥ N₀` (`B < u N_rec`) whose post-record
side-branch roots `orbitLiveSideRoot u (t + 1)` (`t ≥ N_rec`) simultaneously satisfy
`syrStepNat w_t = u (t + 1) ≥ u N_rec + 2`, escape all `(4^k - 1)/3` (`DE-0109`) roots, escape
all bounded `syrStepNat`-invariant traps `⊆ [1, u N_rec + 1]` (`DE-0111`), and span disjoint subtrees. -/
theorem unconditional_pre_harmonic_side_root_anti_starvation
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N₀ B : ℕ) :
    ∃ N_rec : ℕ, N₀ ≤ N_rec ∧ B < u N_rec ∧
      (∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m) ∧
      (∀ t : ℕ, N_rec ≤ t →
        let w_t := orbitLiveSideRoot u (t + 1)
        syrStepNat w_t = u (t + 1) ∧
        u N_rec + 2 ≤ syrStepNat w_t ∧
        (∀ k : ℕ, 1 ≤ k → w_t ≠ fourPowLiveRoot k) ∧
        (∀ F : Set ℕ, (∀ x ∈ F, syrStepNat x ∈ F) → (∀ x ∈ F, x ≤ u N_rec + 1) → w_t ∉ F)) ∧
      (∀ t₁ t₂ : ℕ, N_rec ≤ t₁ → N_rec ≤ t₂ → t₁ ≠ t₂ → ∀ n : ℕ,
        ¬ (ReachesSeed (orbitLiveSideRoot u (t₁ + 1)) n ∧
           ReachesSeed (orbitLiveSideRoot u (t₂ + 1)) n)) := by
  obtain ⟨N_rec, hN0, hB, hrec⟩ := unconditional_arbitrarily_high_strict_tail_record hu N₀ B
  have hanti := tail_record_side_root_anti_starvation hu N_rec hrec
  exact ⟨N_rec, hN0, hB, hrec, hanti.1, hanti.2⟩

/-! ## 2. Trap-Free Post-Record Cesàro Valley Log-Density & Full Cascade -/

/-- Weakened Cesàro valley log-density floor restricted strictly to post-record trap-free valley
windows `((Finset.Icc (N_rec + 1) N).filter (isSyrValleyEntry u hu)).filter (· ∉ F)` past any strict
tail record `N_rec` (escaping `DE-0109` and `DE-0111` traps). -/
def PostRecordTrapFreeCesaroValleyLogDensity : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u)
    (N_rec : ℕ) (_hrec : ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m)
    (F : Finset ℕ) (N : ℕ),
    let T := ((Finset.Icc (N_rec + 1) N).filter (isSyrValleyEntry u hu)).filter (· ∉ F)
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c₀ * (∑ t ∈ T, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) * Real.log (X : ℝ) ≤
        ∑ t ∈ T, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X

/-- Pointwise-window `CesaroValleySideRootLinearLogDensity` automatically implies the weakened
post-record trap-free formulation `PostRecordTrapFreeCesaroValleyLogDensity`. -/
theorem cesaro_valley_implies_post_record_trap_free_cesaro :
    CesaroValleySideRootLinearLogDensity → PostRecordTrapFreeCesaroValleyLogDensity := by
  rintro ⟨c₀, hc0, hces⟩
  refine ⟨c₀, hc0, fun u hu N_rec _hrec F N => ?_⟩
  have hT_eq : ((Finset.Icc (N_rec + 1) N).filter (isSyrValleyEntry u hu)).filter (· ∉ F) =
      ((Finset.Icc 1 N).filter (isSyrValleyEntry u hu)).filter (· ∉ (F ∪ Finset.Icc 1 N_rec)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, not_or]
    constructor
    · rintro ⟨⟨⟨ht_lo, ht_hi⟩, hval⟩, htF⟩
      exact ⟨⟨⟨by omega, ht_hi⟩, hval⟩, htF, fun h => by omega⟩
    · rintro ⟨⟨⟨ht_lo, ht_hi⟩, hval⟩, htF, htR⟩
      exact ⟨⟨⟨by by_contra hlt; exact htR ⟨ht_lo, by omega⟩, ht_hi⟩, hval⟩, htF⟩
  dsimp only; rw [hT_eq]
  exact hces u hu (F ∪ Finset.Icc 1 N_rec) N

/-- **Tao (2019) + Post-Record Trap-Free Cesàro Cascade (`Track 52C`):**
Under `TaoAlmostAllArbitrarilySmall` and `PostRecordTrapFreeCesaroValleyLogDensity`, every
`UnboundedOrbit x₀` (`1 ≤ x₀`) drives a harmonic-convergent non-periodic Syracuse orbit `u`
with the full dual remainder infinite-product envelope (`R_N / u_N → 0`, `(3 / 5)^m` persistence)
AND infinitely many strict tail records coupling the `Wu κ = 9` Baker horizon with post-record
side-root anti-starvation. -/
theorem tao_2019_plus_trap_free_cesaro_drives_coupled_wu_horizon_and_escape
    (htao : TaoAlmostAllArbitrarilySmall) (hpost : PostRecordTrapFreeCesaroValleyLogDensity)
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
             ReachesSeed (orbitLiveSideRoot u (t₂ + 1)) n)) := by
  rcases hpost with ⟨c₀, hc0, hsum_post⟩
  rcases tao_2019_forces_cofinite_sideBranch_union_log_density_vanishing htao hx0 hunb (1 : ℝ) zero_lt_one with
    ⟨u, hu, F, X₁, hX1⟩
  obtain ⟨N_rec, _, _, hrec⟩ := unconditional_arbitrarily_high_strict_tail_record hu 0 0
  have hdisj := nonperiodic_orbit_live_sideBranch_disjoint_trees hu
  let C_F : ℝ := ∑ t ∈ F, (1 : ℝ) / ((max (u t) 1 : ℕ) : ℝ)
  let C_rec : ℝ := ∑ t ∈ Finset.Icc 1 N_rec, (1 : ℝ) / (u t : ℝ)
  have hCF_nn : 0 ≤ C_F := Finset.sum_nonneg fun _ _ => by positivity
  have hCrec_nn : 0 ≤ C_rec := Finset.sum_nonneg fun _ _ => by positivity
  have hCV_bd : ∀ N : ℕ,
      ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), (1 : ℝ) / (u t : ℝ) ≤ 22 / c₀ + C_F + C_rec := by
    intro N
    let V_all := (Finset.Icc 1 N).filter (isSyrValleyEntry u hu)
    let V_hi := (Finset.Icc (N_rec + 1) N).filter (isSyrValleyEntry u hu)
    let V_lo := V_all.filter (· ≤ N_rec)
    have hV_split : V_all ⊆ V_lo ∪ V_hi := fun t ht => by
      simp only [V_all, V_lo, V_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
      by_cases htle : t ≤ N_rec
      · exact Or.inl ⟨ht, htle⟩
      · exact Or.inr ⟨⟨by omega, ht.1.2⟩, ht.2⟩
    have hVlo_le : ∑ t ∈ V_lo, (1 : ℝ) / (u t : ℝ) ≤ C_rec := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => by positivity)
      have h1 := Finset.mem_filter.mp ht
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h1.1).1
      exact Finset.mem_Icc.mpr ⟨h2.1, h1.2⟩
    let T_in := V_hi.filter (· ∉ F)
    let T_F := V_hi.filter (· ∈ F)
    have hhi_split : ∑ t ∈ V_hi, (1 : ℝ) / (u t : ℝ) =
        ∑ t ∈ T_in, (1 : ℝ) / (u t : ℝ) + ∑ t ∈ T_F, (1 : ℝ) / (u t : ℝ) := by
      simpa [T_in, T_F, add_comm] using
        (Finset.sum_filter_add_sum_filter_not V_hi (· ∈ F) (fun t => (1 : ℝ) / (u t : ℝ))).symm
    have hTF_le : ∑ t ∈ T_F, (1 : ℝ) / (u t : ℝ) ≤ C_F := by
      have heq : ∑ t ∈ T_F, (1 : ℝ) / (u t : ℝ) = ∑ t ∈ T_F, (1 : ℝ) / ((max (u t) 1 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun t _ => by rw [max_eq_left (hu.1 t).1]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => (Finset.mem_filter.mp ht).2)
        (fun _ _ _ => by positivity)
    obtain ⟨X₀, hX0⟩ := hsum_post u hu N_rec hrec F N
    let X : ℕ := max (max X₁ X₀) 3
    have hlog_pos : 0 < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 3) (le_max_right _ _))
    have hTin_prop : ∀ t ∈ T_in, 1 ≤ t := fun t ht => by
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      omega
    have hdisj_T : (T_in : Set ℕ).PairwiseDisjoint
        (fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))) := fun t₁ ht₁ t₂ ht₂ hne => by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro n hn1 hn2
      rw [Finset.mem_filter] at hn1 hn2
      exact hdisj.2.1 t₁ t₂ (hTin_prop t₁ ht₁) (hTin_prop t₂ ht₂) hne n ⟨hn1.2, hn2.2⟩
    have hbi : ∑ t ∈ T_in, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X =
        ∑ n ∈ T_in.biUnion (fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))),
          (1 : ℝ) / (n : ℝ) := (Finset.sum_biUnion hdisj_T).symm
    have hsub_u : T_in.biUnion (fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))) ⊆
        (Finset.Icc 1 X).filter (fun n => ∃ t ≥ 1, t ∉ F ∧ ReachesSeed (orbitLiveSideRoot u t) n) := by
      intro n hn
      rcases Finset.mem_biUnion.mp hn with ⟨t, ht, hnt⟩
      rw [Finset.mem_filter] at hnt ⊢
      exact ⟨hnt.1, t, hTin_prop t ht, (Finset.mem_filter.mp ht).2, hnt.2⟩
    have hsum_in : c₀ * (∑ t ∈ T_in, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) * Real.log (X : ℝ) ≤
        Real.log (X : ℝ) := by
      have h1 := hX0 X ((le_max_right _ _).trans (le_max_left _ _))
      have h2 : ∑ t ∈ T_in, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X ≤
          logHarmonicSum (fun n => ∃ t ≥ 1, t ∉ F ∧ ReachesSeed (orbitLiveSideRoot u t) n) X := by
        rw [hbi]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ => by positivity
      have h3 := hX1 X ((le_max_left _ _).trans (le_max_left _ _))
      exact h1.trans (h2.trans (by simpa only [one_mul] using h3))
    have hsum_roots : ∑ t ∈ T_in, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) ≤ 1 / c₀ := by
      have h1 : c₀ * (∑ t ∈ T_in, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) ≤ 1 :=
        le_of_mul_le_mul_right (by linarith only [hsum_in]) hlog_pos
      exact (le_div_iff₀ hc0).mpr (by linarith only [h1])
    have hTin_le : ∑ t ∈ T_in, (1 : ℝ) / (u t : ℝ) ≤ 22 / c₀ := calc
      ∑ t ∈ T_in, (1 : ℝ) / (u t : ℝ)
          ≤ ∑ t ∈ T_in, 22 * ((1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) := by
              refine Finset.sum_le_sum fun t ht => ?_
              rcases hdisj.1 t (hTin_prop t ht) with ⟨_, _, hw1, _, _, _, hw22⟩
              have hw_pos : (0 : ℝ) < (orbitLiveSideRoot u t : ℝ) := by exact_mod_cast hw1
              have hu_pos : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hu.1 t).1
              have h22r : (orbitLiveSideRoot u t : ℝ) ≤ 22 * (u t : ℝ) := by exact_mod_cast hw22.le
              rw [div_le_iff₀ hu_pos]
              have hmul_eq : 22 * ((1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) * (u t : ℝ) =
                  (22 * (u t : ℝ)) / (orbitLiveSideRoot u t : ℝ) := by ring
              rw [hmul_eq, le_div_iff₀ hw_pos]; linarith only [h22r]
      _ = 22 * ∑ t ∈ T_in, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 22 * (1 / c₀) := mul_le_mul_of_nonneg_left hsum_roots (by norm_num)
      _ = 22 / c₀ := by ring
    have hVall_le : ∑ t ∈ V_all, (1 : ℝ) / (u t : ℝ) ≤
        ∑ t ∈ V_lo, (1 : ℝ) / (u t : ℝ) + ∑ t ∈ V_hi, (1 : ℝ) / (u t : ℝ) := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hV_split (fun _ _ _ => by positivity : ∀ t ∈ V_lo ∪ V_hi, t ∉ V_all → (0 : ℝ) ≤ 1 / (u t : ℝ))
      have hui := Finset.sum_union_inter (s₁ := V_lo) (s₂ := V_hi) (f := fun t => (1 : ℝ) / (u t : ℝ))
      have hinter : (0 : ℝ) ≤ ∑ t ∈ V_lo ∩ V_hi, (1 : ℝ) / (u t : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith only [hsub, hui, hinter]
    linarith only [hVall_le, hVlo_le, hhi_split, hTin_le, hTF_le]
  obtain ⟨C, hC, hser⟩ := (syr_archimedean_bounded_four_way_equivalence hu).2.1.mpr
    ⟨22 / c₀ + C_F + C_rec + 1, by positivity, fun N => (hCV_bd N).trans (by linarith)⟩
  have henv := syr_dual_remainder_infinite_product_envelope hu hC hser
  have hpers := syr_harmonic_tail_anti_superexponential_persistence hu hC hser
  obtain ⟨C₉, hC9_pos, hC9_meas, hu_top, hV_tend, hrec_coupled⟩ :=
    tail_record_wu_horizon_and_side_root_anti_starvation_coupled hu hC hser
  exact ⟨u, hu, C, C₉, hC, hC9_pos, hC9_meas, hser, henv.1, fun N => (henv.2.1 N).1,
    henv.2.2.1, henv.2.2.2.1, fun N m => (hpers N m).1, hu_top, hV_tend, hrec_coupled⟩

end CollatzAnalytic.UnconditionalTailRecordAndTrapFreeCesaroCascadeCore

-- APAF Bioinformatics | UnconditionalTailRecordAndTrapFreeCesaroCascadeCore.lean | Approved | 2026-12-14
