/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore

/-!
# Kirchhoff Critical `β = 1` Convergence Force & Valley Remainder Cascade (`Track 44B`)

Pairs `SyracuseAntichainPowerDecayRefutationCore` (`DE-0110` for `β ≤ 3/5`) with the exact
Kirchhoff critical exponent `β = 1` (`f(1) = 3^(1 - 1) / (2^1 - 1) = 1`):

1. **`LinearInverseLowerLogDensityEveryLiveTree` (`β = 1`):**
   `PowerDecayLowerLogDensity 1`.
2. **`tao_2019_plus_beta_one_forces_harmonic_convergence`:**
   Shows `TaoAlmostAllArbitrarilySmall` + `LinearInverseLowerLogDensityEveryLiveTree`
   unconditionally force harmonic convergence `∑_{t=1}^N 1/u_t ≤ C` along the pure-divergence
   Syracuse orbit `u` of any `UnboundedOrbit`, automatically unlocking Campaign 43's full
   `3x - 1` remainder bootstrap (`1 < R_N`, `2^(a_N) < 3 R_N - 1`, `B_N ↑ α`).
3. **Unconditional Harmonic-Convergent Remainder Upgrades:**
   * `syr_three_pow_div_two_pow_tendsto_top`: `3^N / 2^(S_N) → +∞`.
   * `syr_peak_excess_and_alpha_gap_lower_bound`: at every peak (`2 ≤ a_N`),
     `(2^(a_N) - 2) / 3 < E_N`, `2 / 3 < E_N`, `5 / 3 < R_N`, and `(2 / 3) · 2^(S_N) / 3^N < α - B_N`.
   * `syr_valley_to_valley_excess_recurrence`: across the full `h := v₂(u_N + 1)`-step climb to
     peak exponent `d := a_(N + h - 1) ≥ 2`, exact valley identity
     `2^(h - 1 + d) E_(N + h) = 3^h E_N - 2^(h - 1) (2^d - 2)` and peak-drop ceiling
     `(2 / 3)^h (2^(d - 1) - 1) < E_N`.
-/

namespace CollatzAnalytic.KirchhoffCriticalBetaOneAndValleyRemainderCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.HighFloorUnboundedPigeonholePackingCore
open CollatzAnalytic.MultiTreeHighFloorSeriesAndHarmonicBarrierCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore

/-! ## 1. Kirchhoff Critical Exponent `β = 1` & Tao (2019) Harmonic Convergence Force -/

/-- Critical Kirchhoff `β = 1` lower logarithmic-density hypothesis across live trees. -/
def LinearInverseLowerLogDensityEveryLiveTree : Prop :=
  PowerDecayLowerLogDensity 1

/-- **Tao (2019) + Critical `β = 1` Forces Harmonic Convergence (`Track 44B`):**
Under `TaoAlmostAllArbitrarilySmall` and `LinearInverseLowerLogDensityEveryLiveTree`, every
unbounded `3x + 1` orbit forces a non-periodic odd Syracuse orbit `u` satisfying
`∀ N, ∑ t ∈ Finset.Icc 1 N, 1 / (u t : ℝ) ≤ C`. -/
theorem tao_2019_plus_beta_one_forces_harmonic_convergence
    (htao : TaoAlmostAllArbitrarilySmall) (hlin : LinearInverseLowerLogDensityEveryLiveTree)
    {x₀ : ℕ} (hx0 : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) :
    ∃ u : ℕ → ℕ, IsNonperiodicSyracuseOrbit u ∧ ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C := by
  obtain ⟨u, hu_np, F, X₁, hX1⟩ :=
    tao_2019_forces_cofinite_sideBranch_union_log_density_vanishing htao hx0 hunb 1 zero_lt_one
  rcases hlin with ⟨c₀, hc0_pos, hc0_tree⟩
  let C : ℝ := 22 / c₀ + (F.card : ℝ) + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨u, hu_np, C, hC_pos, fun N => ?_⟩
  let A : Finset ℕ := Finset.Icc 1 N \ F
  let B : Finset ℕ := Finset.Icc 1 N ∩ F
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro t htA htB
    rw [Finset.mem_sdiff] at htA
    rw [Finset.mem_inter] at htB
    exact htA.2 htB.2
  have hIcc_eq : Finset.Icc 1 N = A ∪ B := by
    ext t
    simp only [A, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hsum_split : ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) =
      (∑ t ∈ A, (1 : ℝ) / (u t : ℝ)) + (∑ t ∈ B, (1 : ℝ) / (u t : ℝ)) := by
    rw [hIcc_eq, Finset.sum_union hAB]
  have hB_le : ∑ t ∈ B, (1 : ℝ) / (u t : ℝ) ≤ (F.card : ℝ) := by
    calc ∑ t ∈ B, (1 : ℝ) / (u t : ℝ)
        ≤ ∑ _t ∈ B, (1 : ℝ) := Finset.sum_le_sum fun t ht => by
            have hu1 : (1 : ℝ) ≤ (u t : ℝ) := by exact_mod_cast (hu_np.1 t).1
            exact (div_le_one (by positivity)).mpr hu1
      _ = (B.card : ℝ) := by simp
      _ ≤ (F.card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hdisj_all := nonperiodic_orbit_live_sideBranch_disjoint_trees hu_np
  have hA_roots : ∀ t ∈ A, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (c₀ / (22 * (u t : ℝ))) * Real.log (X : ℝ) ≤ logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X :=
    fun t ht => by
      rw [Finset.mem_sdiff, Finset.mem_Icc] at ht
      obtain ⟨_, _, hw1, hw_odd, hw3, _, hw22⟩ := hdisj_all.1 t ht.1.1
      obtain ⟨X₀, hX0⟩ := hc0_tree (orbitLiveSideRoot u t) hw1 hw_odd hw3
      refine ⟨max X₀ 1, fun X hX => ?_⟩
      have hX_ge1 : 1 ≤ X := le_trans (le_max_right _ _) hX
      have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX_ge1)
      have hw_le22 : ((orbitLiveSideRoot u t : ℕ) : ℝ) ^ (1 : ℝ) ≤ 22 * (u t : ℝ) := by
        rw [Real.rpow_one]
        exact_mod_cast hw22.le
      have hw_pos : 0 < ((orbitLiveSideRoot u t : ℕ) : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]; exact_mod_cast hw1
      have hdiv_le : c₀ / (22 * (u t : ℝ)) ≤ c₀ / ((orbitLiveSideRoot u t : ℕ) : ℝ) ^ (1 : ℝ) :=
        div_le_div_of_nonneg_left hc0_pos.le hw_pos hw_le22
      exact (mul_le_mul_of_nonneg_right hdiv_le hlog_nn).trans (hX0 X (le_trans (le_max_left _ _) hX))
  choose X_t hX_t using fun t : {x // x ∈ A} => hA_roots t.1 t.2
  let X : ℕ := max (max X₁ 2) (A.attach.sup X_t)
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsum_A_lb : (c₀ / 22) * (∑ t ∈ A, (1 : ℝ) / (u t : ℝ)) * Real.log (X : ℝ) ≤
      ∑ t ∈ A, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X := by
    calc (c₀ / 22) * (∑ t ∈ A, (1 : ℝ) / (u t : ℝ)) * Real.log (X : ℝ)
        = ∑ t ∈ A, (c₀ / (22 * (u t : ℝ))) * Real.log (X : ℝ) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ ∑ t ∈ A, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X :=
            Finset.sum_le_sum fun t ht => by
              have hX_ge : X_t ⟨t, ht⟩ ≤ X := le_trans (Finset.le_sup (Finset.mem_attach _ ⟨t, ht⟩)) (le_max_right _ _)
              exact hX_t ⟨t, ht⟩ X hX_ge
  have hdisj_A : (A : Set ℕ).PairwiseDisjoint fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t)) := by
    intro t₁ ht1 t₂ ht2 hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    have h1 := (Finset.mem_sdiff.mp ht1).1
    have h2 := (Finset.mem_sdiff.mp ht2).1
    exact hdisj_all.2.1 t₁ t₂ (Finset.mem_Icc.mp h1).1 (Finset.mem_Icc.mp h2).1 hne n ⟨hn1.2, hn2.2⟩
  have hbi_sub : A.biUnion (fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))) ⊆
      (Finset.Icc 1 X).filter (fun n => ∃ t : ℕ, 1 ≤ t ∧ t ∉ F ∧ ReachesSeed (orbitLiveSideRoot u t) n) := by
    intro n hn
    rw [Finset.mem_biUnion] at hn
    rcases hn with ⟨t, htA, hn_f⟩
    rw [Finset.mem_filter] at hn_f ⊢
    have ht_sdiff := Finset.mem_sdiff.mp htA
    exact ⟨hn_f.1, t, (Finset.mem_Icc.mp ht_sdiff.1).1, ht_sdiff.2, hn_f.2⟩
  have hsum_A_ub : ∑ t ∈ A, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X ≤
      Real.log (X : ℝ) := by
    have h1 : ∑ t ∈ A, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X ≤
        logHarmonicSum (fun n => ∃ t : ℕ, 1 ≤ t ∧ t ∉ F ∧ ReachesSeed (orbitLiveSideRoot u t) n) X := by
      unfold logHarmonicSum
      rw [← Finset.sum_biUnion (fun t₁ ht1 t₂ ht2 hne => hdisj_A ht1 ht2 hne)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hbi_sub (fun _ _ _ => by positivity)
    have h2 := hX1 X (le_trans (le_max_left _ _) (le_max_left _ _))
    linarith only [h1, h2]
  have hA_le : ∑ t ∈ A, (1 : ℝ) / (u t : ℝ) ≤ 22 / c₀ := by
    have hc_prod : (c₀ / 22) * (∑ t ∈ A, (1 : ℝ) / (u t : ℝ)) ≤ 1 := by
      have hmul : (c₀ / 22) * (∑ t ∈ A, (1 : ℝ) / (u t : ℝ)) * Real.log (X : ℝ) ≤ 1 * Real.log (X : ℝ) := by
        linarith only [hsum_A_lb, hsum_A_ub]
      exact le_of_mul_le_mul_right hmul hlog_pos
    have hmul22 := mul_le_mul_of_nonneg_left hc_prod (by positivity : 0 ≤ 22 / c₀)
    have hid : (22 / c₀) * ((c₀ / 22) * ∑ t ∈ A, (1 : ℝ) / (u t : ℝ)) = ∑ t ∈ A, (1 : ℝ) / (u t : ℝ) := by
      field_simp [hc0_pos.ne']
    linarith only [hmul22, hid]
  dsimp [C]
  linarith only [hsum_split, hA_le, hB_le]

/-! ## 2. Unconditional Harmonic-Convergent Quotient & Valley Remainder Cascade -/

private lemma kcvr_two_thirds_chain {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (hE_rec : ∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N * (syrArchimedeanRemainder u hu (N + 1) - 1) =
      3 * (syrArchimedeanRemainder u hu N - 1) - ((2 : ℝ) ^ syrExp u hu N - 2))
    (N : ℕ) : ∀ j : ℕ,
      (∀ i < j, syrExp u hu (N + i) = 1) →
      (2 : ℝ) ^ j * (syrArchimedeanRemainder u hu (N + j) - 1) =
        (3 : ℝ) ^ j * (syrArchimedeanRemainder u hu N - 1)
  | 0, _ => by simp
  | j + 1, hexp => by
      have ih := kcvr_two_thirds_chain hu hE_rec N j (fun i hi => hexp i (Nat.lt_succ_of_lt hi))
      have hj := hexp j (Nat.lt_succ_self j)
      have hs := hE_rec (N + j)
      rw [hj, pow_one] at hs
      have hlin : (2 : ℝ) * (syrArchimedeanRemainder u hu (N + (j + 1)) - 1) =
          3 * (syrArchimedeanRemainder u hu (N + j) - 1) := by
        rw [← Nat.add_assoc]; linarith only [hs]
      calc (2 : ℝ) ^ (j + 1) * (syrArchimedeanRemainder u hu (N + (j + 1)) - 1)
          = (2 : ℝ) ^ j * ((2 : ℝ) * (syrArchimedeanRemainder u hu (N + (j + 1)) - 1)) := by
              rw [pow_succ]; ring
        _ = (2 : ℝ) ^ j * (3 * (syrArchimedeanRemainder u hu (N + j) - 1)) := by rw [hlin]
        _ = 3 * ((2 : ℝ) ^ j * (syrArchimedeanRemainder u hu (N + j) - 1)) := by ring
        _ = 3 * ((3 : ℝ) ^ j * (syrArchimedeanRemainder u hu N - 1)) := by rw [ih]
        _ = (3 : ℝ) ^ (j + 1) * (syrArchimedeanRemainder u hu N - 1) := by rw [pow_succ]; ring

private lemma kcvr_add_one_chain {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) :
    ∀ (j h q : ℕ), 1 ≤ h → q % 2 = 1 → u N + 1 = 2 ^ h * q → j < h →
      u (N + j) + 1 = 2 ^ (h - j) * (3 ^ j * q) ∧
      (j + 1 < h → syrExp u hu (N + j) = 1) ∧
      (j + 1 = h → 2 ≤ syrExp u hu (N + j))
  | 0, h, q, hh1, hq_odd, heq, _ => by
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
  | j + 1, h, q, hh1, hq_odd, heq, _ => by
      have ih := kcvr_add_one_chain hu N j h q hh1 hq_odd heq (by omega)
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
        obtain ⟨_, hstep'⟩ := syrExp_spec hu (N + (j + 1))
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

/-- **Exact Divergence `3^N / 2^(S_N) → +∞` (`Track 44B`):** -/
theorem syr_three_pow_div_two_pow_tendsto_top
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
    ∀ M : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ (3 : ℝ) ^ N / (2 : ℝ) ^ S N := by
  intro S M
  have hboot := harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser
  have harc := harmonic_convergence_forces_archimedean_limit_and_real_3x_minus_1_remainder hu hC hser
  let α := syrArchimedeanLimit u hu
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg _) harc.1
  let U : ℕ := Nat.ceil (max M 1 * α)
  let F : Finset ℕ := (Finset.Icc 0 U).preimage u (hu.2.1.injOn)
  refine ⟨F.sup (fun n : ℕ => n) + 1, fun N hN => ?_⟩
  have hN_not : N ∉ F := fun hm => by
    have := Finset.le_sup (f := fun n : ℕ => n) hm
    omega
  have huN_not : u N ∉ Finset.Icc 0 U := fun hm => hN_not (Finset.mem_preimage.mpr hm)
  have huN_gt : U < u N := by
    by_contra hle
    exact huN_not (Finset.mem_Icc.mpr ⟨Nat.zero_le _, not_lt.mp hle⟩)
  have hB_lt := (hboot.2.2.2.2.1 N).2
  have hU_le : max M 1 * α ≤ (u N : ℝ) + 1 := by
    have h1 : max M 1 * α ≤ (U : ℝ) := Nat.le_ceil _
    have h2 : (U : ℝ) ≤ (u N : ℝ) := by exact_mod_cast huN_gt.le
    linarith only [h1, h2]
  have hmul_B : (2 : ℝ) ^ S N * ((u N : ℝ) + 1) < α * (3 : ℝ) ^ N := by
    have hdiv : (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N < α := hB_lt
    exact (div_lt_iff₀ (by positivity)).mp hdiv
  have hM_mul : M * (2 : ℝ) ^ S N ≤ (3 : ℝ) ^ N := by
    have hMα : M * α ≤ (u N : ℝ) + 1 := le_trans (mul_le_mul_of_nonneg_right (le_max_left M 1) hα_pos.le) hU_le
    have h1 : (2 : ℝ) ^ S N * (M * α) < α * (3 : ℝ) ^ N :=
      (mul_le_mul_of_nonneg_left hMα (by positivity)).trans_lt hmul_B
    have h2 : α * (M * (2 : ℝ) ^ S N) < α * (3 : ℝ) ^ N := by linarith only [h1]
    exact (le_of_lt (lt_of_mul_lt_mul_left h2 hα_pos.le))
  exact (le_div_iff₀ (by positivity)).mpr hM_mul

/-- **Peak Excess Lower Bound (`> 2 / 3`) & Valley-to-Valley Excess Recurrence (`Track 44B`):** -/
theorem tao_2019_plus_beta_one_closes_harmonic_and_valley_remainder_cascade
    (htao : TaoAlmostAllArbitrarilySmall) (hlin : LinearInverseLowerLogDensityEveryLiveTree)
    {x₀ : ℕ} (hx0 : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) :
    ∃ u : ℕ → ℕ, ∃ hu : IsNonperiodicSyracuseOrbit u, ∃ C : ℝ, 0 < C ∧
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
      let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
      let α := syrArchimedeanLimit u hu
      let R := syrArchimedeanRemainder u hu
      let E : ℕ → ℝ := fun N => R N - 1
      let B : ℕ → ℝ := fun N => (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N
      (∀ N : ℕ, 1 + (2 / 3 : ℝ) ^ (padicValNat 2 (u N + 1)) ≤ R N) ∧
      (∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N < 3 * R N - 1) ∧
      (∀ N : ℕ, B N ≤ B (N + 1) ∧ B N < α) ∧
      (∀ M : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ (3 : ℝ) ^ N / (2 : ℝ) ^ S N) ∧
      (∀ N : ℕ, 2 ≤ syrExp u hu N →
        ((2 : ℝ) ^ syrExp u hu N - 2) / 3 < E N ∧
        (2 / 3 : ℝ) < E N ∧ (5 / 3 : ℝ) < R N ∧
        (2 / 3 : ℝ) * ((2 : ℝ) ^ S N / (3 : ℝ) ^ N) < α - B N) ∧
      (∀ N : ℕ,
        let h := padicValNat 2 (u N + 1)
        let d := syrExp u hu (N + (h - 1))
        1 ≤ h ∧ (∀ j < h - 1, syrExp u hu (N + j) = 1) ∧ 2 ≤ d ∧
        (2 : ℝ) ^ (h - 1 + d) * E (N + h) = (3 : ℝ) ^ h * E N - (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) ∧
        (2 / 3 : ℝ) ^ h * ((2 : ℝ) ^ (d - 1) - 1) < E N) := by
  obtain ⟨u, hu, C, hC, hser⟩ := tao_2019_plus_beta_one_forces_harmonic_convergence htao hlin hx0 hunb
  refine ⟨u, hu, C, hC, hser, ?_⟩
  intro S α R E B
  have hboot := harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser
  have htend := syr_three_pow_div_two_pow_tendsto_top hu hC hser
  have hR_gt1 := hboot.2.1
  have hE_rec := hboot.2.2.2.2.2.2.1
  have hpeak : ∀ N : ℕ, 2 ≤ syrExp u hu N →
      ((2 : ℝ) ^ syrExp u hu N - 2) / 3 < E N ∧
      (2 / 3 : ℝ) < E N ∧ (5 / 3 : ℝ) < R N ∧
      (2 / 3 : ℝ) * ((2 : ℝ) ^ S N / (3 : ℝ) ^ N) < α - B N := fun N ha2 => by
    have hE1_pos : 0 < (2 : ℝ) ^ syrExp u hu N * E (N + 1) := by
      dsimp [E]; exact mul_pos (by positivity) (by linarith only [hR_gt1 (N + 1)])
    have heq := hE_rec N
    have hlo : ((2 : ℝ) ^ syrExp u hu N - 2) / 3 < E N := by linarith only [heq, hE1_pos]
    have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ syrExp u hu N := by
      exact_mod_cast le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha2)
    have h23 : (2 / 3 : ℝ) < E N := by linarith only [hlo, h4_le]
    have h53 : (5 / 3 : ℝ) < R N := by dsimp [E] at h23; linarith only [h23]
    have hgap_eq : α - B N = E N * ((2 : ℝ) ^ S N / (3 : ℝ) ^ N) := by
      dsimp [E, B, R, syrArchimedeanRemainder]
      field_simp [(by positivity : (2 : ℝ) ^ S N ≠ 0), (by positivity : (3 : ℝ) ^ N ≠ 0)]
      ring
    have hgap_lt : (2 / 3 : ℝ) * ((2 : ℝ) ^ S N / (3 : ℝ) ^ N) < α - B N := by
      rw [hgap_eq]
      exact mul_lt_mul_of_pos_right h23 (by positivity)
    exact ⟨hlo, h23, h53, hgap_lt⟩
  have hval : ∀ N : ℕ,
      let h := padicValNat 2 (u N + 1)
      let d := syrExp u hu (N + (h - 1))
      1 ≤ h ∧ (∀ j < h - 1, syrExp u hu (N + j) = 1) ∧ 2 ≤ d ∧
      (2 : ℝ) ^ (h - 1 + d) * E (N + h) = (3 : ℝ) ^ h * E N - (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) ∧
      (2 / 3 : ℝ) ^ h * ((2 : ℝ) ^ (d - 1) - 1) < E N := fun N => by
    intro h d
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    have hu_odd := (hu.1 N).2
    have hne0 : u N + 1 ≠ 0 := by omega
    have hh1 : 1 ≤ h := by
      have hdvd2 : 2 ∣ u N + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      dsimp [h]; rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le hne0).mp (by simpa using hdvd2)
    have hdvd_h : 2 ^ h ∣ u N + 1 := by
      dsimp [h]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 _
    rcases hdvd_h with ⟨q, hq_mul⟩
    have hq_odd : q % 2 = 1 := by
      by_contra hq_ev
      have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      rcases h2q with ⟨m, hm⟩
      have hsucc : 2 ^ (h + 1) ∣ u N + 1 := ⟨m, by rw [hq_mul, hm, pow_succ']; ring⟩
      have hsucc' : 2 ^ (multiplicity 2 (u N + 1) + 1) ∣ u N + 1 := by
        simpa [h, Nat.padicValNat_def] using hsucc
      have hle : multiplicity 2 (u N + 1) + 1 ≤ multiplicity 2 (u N + 1) :=
        (multiplicity_dvd_iff_le hne0).mp hsucc'
      omega
    have hchain : ∀ j < h, syrExp u hu (N + j) = 1 ∨ j + 1 = h := fun j hj => by
      have ch := kcvr_add_one_chain hu N j h q hh1 hq_odd hq_mul hj
      by_cases hj1 : j + 1 < h
      · exact Or.inl (ch.2.1 hj1)
      · exact Or.inr (by omega)
    have hpre1 : ∀ j < h - 1, syrExp u hu (N + j) = 1 := fun j hj => by
      have ch := kcvr_add_one_chain hu N j h q hh1 hq_odd hq_mul (by omega)
      exact ch.2.1 (by omega)
    have hd2 : 2 ≤ d := by
      have ch := kcvr_add_one_chain hu N (h - 1) h q hh1 hq_odd hq_mul (by omega)
      exact ch.2.2 (by omega)
    have htc := kcvr_two_thirds_chain hu hE_rec N (h - 1) hpre1
    have hed := hE_rec (N + (h - 1))
    have hN_eq : N + (h - 1) + 1 = N + h := by omega
    rw [hN_eq] at hed
    have hrec_vv : (2 : ℝ) ^ (h - 1 + d) * E (N + h) =
        (3 : ℝ) ^ h * E N - (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) := by
      have hmul := congrArg (fun z => (2 : ℝ) ^ (h - 1) * z) hed
      have hlhs : (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d * E (N + h)) = (2 : ℝ) ^ (h - 1 + d) * E (N + h) := by
        rw [pow_add]; ring
      have h3h : (3 : ℝ) ^ h = 3 * (3 : ℝ) ^ (h - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hh1]
      calc (2 : ℝ) ^ (h - 1 + d) * E (N + h)
          = (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d * E (N + h)) := hlhs.symm
        _ = (2 : ℝ) ^ (h - 1) * (3 * E (N + (h - 1)) - ((2 : ℝ) ^ d - 2)) := hmul
        _ = 3 * ((2 : ℝ) ^ (h - 1) * E (N + (h - 1))) - (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) := by ring
        _ = 3 * ((3 : ℝ) ^ (h - 1) * E N) - (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) := by rw [htc]
        _ = (3 : ℝ) ^ h * E N - (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) := by
          rw [← mul_assoc, ← h3h]
    have hpos_L : 0 < (2 : ℝ) ^ (h - 1 + d) * E (N + h) := by
      dsimp [E]; exact mul_pos (by positivity) (by linarith only [hR_gt1 (N + h)])
    have hbound : (2 / 3 : ℝ) ^ h * ((2 : ℝ) ^ (d - 1) - 1) < E N := by
      have hlt_num : (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) < (3 : ℝ) ^ h * E N := by linarith only [hrec_vv, hpos_L]
      have hdiv := (div_lt_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ h)).mpr (by linarith only [hlt_num] :
        (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) < E N * (3 : ℝ) ^ h)
      have hid_lhs : (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) / (3 : ℝ) ^ h =
          (2 / 3 : ℝ) ^ h * ((2 : ℝ) ^ (d - 1) - 1) := by
        have h2h : (2 : ℝ) ^ h = (2 : ℝ) ^ (h - 1) * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel hh1]
        have h2d : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1) * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
        rw [div_pow, h2h, h2d]
        ring
      linarith only [hdiv, hid_lhs]
    exact ⟨hh1, hpre1, hd2, hrec_vv, hbound⟩
  exact ⟨hboot.1, hboot.2.2.1, hboot.2.2.2.2.1, htend, hpeak, hval⟩

end CollatzAnalytic.KirchhoffCriticalBetaOneAndValleyRemainderCore

-- APAF Bioinformatics | KirchhoffCriticalBetaOneAndValleyRemainderCore.lean | Approved | 2026-12-13
