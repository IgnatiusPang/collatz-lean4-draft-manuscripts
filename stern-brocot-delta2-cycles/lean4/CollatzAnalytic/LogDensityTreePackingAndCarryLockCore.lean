/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.MultiTreeHighFloorSeriesAndHarmonicBarrierCore

/-!
# Logarithmic-Density Packing, `LogDensityZero` Closure, & Homogeneous Carry-Product Lock (`Track 41B`)

Upgrades Track 40B from natural density to logarithmic density (matching Tao 2019) and links
backward-tree harmonic convergence unconditionally to global homogeneous Syracuse dynamics:

1. **`positive_log_density_and_zero_unbounded_log_density_closes_tier3c`:**
   Weaker logarithmic-density hypotheses (`PositiveLogDensityEveryLiveTree` +
   `LogDensityZeroUnbounded`) eliminate ALL unbounded orbits (`∀ x₀ ≥ 1, ¬ UnboundedOrbit x₀`).
2. **`inverse_linear_log_density_forces_harmonic_convergence`:**
   Weakens `InverseLinearTreeDensity` (`H-B1_inv`) to `InverseLinearLogDensity`
   (`logHarmonicSum (ReachesSeed w) X ≥ (c₀ / w) * log X`), still forcing `∑ 1 / u_t ≤ 22 / c₀`.
3. **`syracuse_exact_carry_product_identity` & `harmonic_convergence_forces_syracuse_carry_lock_and_homogeneous_limit`:**
   Proves from ANY harmonic bound `∑ 1 / u_t ≤ C` (hence from BOTH `InverseLinearLogDensity` and
   Big-O `O(X^(81/100))` high-floor counts) that:
   * `∏ (1 + 1 / (3 * u_t)) ≤ exp((1 / u₀ + C) / 3)`, locking `u_N` between `u₀ * 3^N / 2^(S_N)`
     and `K_carry * u₀ * 3^N / 2^(S_N)`;
   * `lim_{N → ∞} 3^N / 2^(S_N) = +∞` (upgrading `limsup` to true limit divergence);
   * `∑_{t=1}^N 2^(S_t) / 3^t ≤ K_carry * u₀ * C`;
   * `(1 / N) * ∑_{t=1}^N (t * log₂ 3 - S_t) ≥ log₂(N / (K_carry * u₀ * C))`.
-/

namespace CollatzAnalytic.LogDensityTreePackingAndCarryLockCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.HighFloorUnboundedPigeonholePackingCore
open CollatzAnalytic.MultiTreeHighFloorSeriesAndHarmonicBarrierCore

/-! ## 1. Logarithmic-Density Packing & `Tier 3C` Closure -/

/-- Harmonic logarithmic weight `∑_{1 ≤ n ≤ X, P n} 1 / n`. -/
noncomputable def logHarmonicSum (P : ℕ → Prop) (X : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 X).filter P, (1 : ℝ) / (n : ℝ)

/-- Every live (`3 ∤ w`) odd seed backward tree has positive lower logarithmic density. -/
def PositiveLogDensityEveryLiveTree : Prop :=
  ∀ w : ℕ, 1 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → c * Real.log (X : ℝ) ≤ logHarmonicSum (ReachesSeed w) X

/-- The set of unbounded orbits has logarithmic density `0`. -/
def LogDensityZeroUnbounded : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → logHarmonicSum UnboundedOrbit X ≤ ε * Real.log (X : ℝ)

/-- **Inverse-Linear Logarithmic Backward-Tree Density (`H-B1_log`):**
Weakens `InverseLinearTreeDensity` from natural density to logarithmic density `≥ (c₀ / w) * log X`. -/
def InverseLinearLogDensity : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w : ℕ, 1 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (c₀ / (w : ℝ)) * Real.log (X : ℝ) ≤ logHarmonicSum (ReachesSeed w) X

/-- **Logarithmic-Density `Tier 3C` Closure (`Track 41B`):**
`PositiveLogDensityEveryLiveTree` + `LogDensityZeroUnbounded` closes `∀ x₀ ≥ 1, ¬ UnboundedOrbit x₀`. -/
theorem positive_log_density_and_zero_unbounded_log_density_closes_tier3c
    (hpos : PositiveLogDensityEveryLiveTree) (hzero : LogDensityZeroUnbounded)
    {x₀ : ℕ} (hx0 : 1 ≤ x₀) : ¬ UnboundedOrbit x₀ := by
  intro hunb
  rcases unbounded_orbit_pure_divergence_sideBranch_packing hx0 hunb 1 with
    ⟨u, _, _, hroots, _⟩
  have h1 := hroots 1 le_rfl
  let w := orbitLiveSideRoot u 1
  obtain ⟨c, hc_pos, X₁, hX1⟩ := hpos w h1.1 h1.2.1 h1.2.2.1
  obtain ⟨X₂, hX2⟩ := hzero (c / 2) (by linarith)
  let X := max (max X₁ X₂) 3
  have hc1 := hX1 X (le_trans (le_max_left _ _) (le_max_left _ _))
  have hc2 := hX2 X (le_trans (le_max_right _ _) (le_max_left _ _))
  have hsub : logHarmonicSum (ReachesSeed w) X ≤ logHarmonicSum UnboundedOrbit X := by
    unfold logHarmonicSum
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
    rw [Finset.mem_filter] at hn ⊢
    rcases (hroots 1 le_rfl).2.2.2.2.2.2 with ⟨_, hunb_tree⟩
    exact ⟨hn.1, hunb_tree n hn.2⟩
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  linarith only [hc1, hc2, hsub, mul_lt_mul_of_pos_right (by linarith : c / 2 < c) hlogX]

/-! ## 2. Weakening `H-B1` to Logarithmic Density (`∑ 1 / u_t ≤ 22 / c₀`) -/

private lemma harmonic_step_le_log_diff (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hexp : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    have h1 := Real.add_one_le_exp (-(1 : ℝ) / ((k + 1 : ℕ) : ℝ))
    have heq : -(1 : ℝ) / ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hk1_pos.ne']; ring
    linarith only [h1, heq]
  have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) hexp
  rw [Real.log_div hk_pos.ne' hk1_pos.ne', Real.log_exp, neg_div] at hlog
  linarith

private lemma harmonic_sum_le_log_add_one :
    ∀ X : ℕ, 1 ≤ X → ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) ≤ Real.log (X : ℝ) + 1
  | 0, h => by omega
  | 1, _ => by simp
  | X + 2, _ => by
      have ih := harmonic_sum_le_log_add_one (X + 1) (by omega)
      have hsplit : Finset.Icc 1 (X + 2) = insert (X + 2) (Finset.Icc 1 (X + 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : X + 2 ∉ Finset.Icc 1 (X + 1) := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hstep := harmonic_step_le_log_diff (X + 1) (by omega)
      have hcast : ((X + 1 + 1 : ℕ) : ℝ) = ((X + 2 : ℕ) : ℝ) := by norm_cast
      rw [hcast] at hstep
      linarith only [ih, hstep]

/-- **`InverseLinearLogDensity` Forces Harmonic Convergence (`Track 41B`):**
Weakens `InverseLinearTreeDensity` (`H-B1_inv`) to `InverseLinearLogDensity` (`H-B1_log`), still
forcing `∑_{t=1}^N 1 / u_t ≤ 22 / c₀` for every unbounded orbit's pure-divergence tail `u`. -/
theorem inverse_linear_log_density_forces_harmonic_convergence
    (hdens : InverseLinearLogDensity) {x₀ : ℕ} (hx0 : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ u : ℕ → ℕ,
      IsNonperiodicSyracuseOrbit u ∧
      ¬ ReachesSeed 1 (u 0) ∧
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ 22 / c₀) := by
  rcases hdens with ⟨c₀, hc₀_pos, hcd⟩
  rcases unbounded_orbit_pure_divergence_sideBranch_packing hx0 hunb 1 with
    ⟨u, hu_np, hgt1, hroots, hdisj⟩
  have hn1 : ¬ ReachesSeed 1 (u 0) := by
    rintro ⟨k, hk⟩; have hlt := hgt1 0 k; rw [hk] at hlt; omega
  refine ⟨c₀, hc₀_pos, u, hu_np, hn1, fun N => ?_⟩
  by_cases hN0 : N = 0
  · subst hN0; simp; positivity
  · let S := Finset.Icc 1 N
    let sum_u := ∑ t ∈ S, (1 : ℝ) / (u t : ℝ)
    by_contra hgt
    have hdelta_pos : 0 < (c₀ / 22) * sum_u - 1 := by
      have hlt : 22 / c₀ < sum_u := lt_of_not_ge hgt
      have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < c₀ / 22)
      have hsimp : (c₀ / 22) * (22 / c₀) = 1 := by field_simp [hc₀_pos.ne']
      linarith only [hmul, hsimp]
    let X_fn : ℕ → ℕ := fun t =>
      if ht : 1 ≤ t then (hcd (orbitLiveSideRoot u t) (hroots t ht).1 (hroots t ht).2.1
        (hroots t ht).2.2.1).choose else 1
    let X_exp := Nat.ceil (Real.exp (2 / ((c₀ / 22) * sum_u - 1))) + 3
    let X := max X_exp ((Finset.Icc 1 N).sup X_fn)
    have hX3 : 3 ≤ X := le_trans (by dsimp [X_exp]; omega) (le_max_left _ _)
    have hX1 : 1 ≤ X := by omega
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hA : ℕ → Finset ℕ := fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))
    have hdisj_S : (S : Set ℕ).PairwiseDisjoint (fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))) :=
      fun t₁ ht1 t₂ ht2 hne => Finset.disjoint_left.mpr fun n hn1' hn2' => by
        rw [Finset.mem_filter] at hn1' hn2'
        exact hdisj t₁ t₂ (Finset.mem_Icc.mp ht1).1 (Finset.mem_Icc.mp ht2).1 hne n ⟨hn1'.2, hn2'.2⟩
    have hpack : ∑ t ∈ S, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X ≤ Real.log (X : ℝ) + 1 := by
      have hsum_bi : ∑ t ∈ S, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X =
          ∑ n ∈ S.biUnion (fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))),
            (1 : ℝ) / (n : ℝ) := (Finset.sum_biUnion hdisj_S).symm
      have hsub : S.biUnion (fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))) ⊆ Finset.Icc 1 X :=
        fun n hn => by rcases Finset.mem_biUnion.mp hn with ⟨_, _, hnt⟩; exact (Finset.mem_filter.mp hnt).1
      rw [hsum_bi]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (harmonic_sum_le_log_add_one X hX1)
    have hterm_lb : ∀ t ∈ S, (c₀ / (22 * (u t : ℝ))) * Real.log (X : ℝ) ≤
        logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X := fun t ht => by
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
      exact (mul_le_mul_of_nonneg_right hfrac hlog_pos.le).trans hdlb
    have hsum_lb : (c₀ / 22) * sum_u * Real.log (X : ℝ) ≤ Real.log (X : ℝ) + 1 := by
      have h1 : (c₀ / 22) * sum_u * Real.log (X : ℝ) = ∑ t ∈ S, (c₀ / (22 * (u t : ℝ))) * Real.log (X : ℝ) := by
        dsimp [sum_u]; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [h1]
      exact (Finset.sum_le_sum hterm_lb).trans hpack
    have hlog_ge : 2 / ((c₀ / 22) * sum_u - 1) ≤ Real.log (X : ℝ) := by
      have hce : Real.exp (2 / ((c₀ / 22) * sum_u - 1)) ≤ (X : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (by omega : Nat.ceil _ ≤ X_exp) (le_max_left _ _)))
      have hlg := Real.log_le_log (Real.exp_pos _) hce
      rwa [Real.log_exp] at hlg
    have hmul_1 : 2 ≤ ((c₀ / 22) * sum_u - 1) * Real.log (X : ℝ) := by
      have hdiv : ((c₀ / 22) * sum_u - 1) * (2 / ((c₀ / 22) * sum_u - 1)) = 2 :=
        mul_div_cancel₀ 2 hdelta_pos.ne'
      linarith only [mul_le_mul_of_nonneg_left hlog_ge hdelta_pos.le, hdiv]
    linarith only [hsum_lb, hmul_1]

/-! ## 3. Exact Syracuse Carry-Product Lock & Homogeneous Divergence Limit -/

/-- Exact `2`-adic halving count at step `t` along a non-periodic Syracuse orbit `u`. -/
noncomputable def syrExp (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) : ℕ :=
  (hu.2.2 t).choose

lemma syrExp_spec {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) :
    1 ≤ syrExp u hu t ∧ 2 ^ syrExp u hu t * u (t + 1) = 3 * u t + 1 :=
  (hu.2.2 t).choose_spec

/-- **Exact Syracuse Carry-Product Identity (`Track 41B`):**
`(u N : ℝ) = (u 0 : ℝ) * (3^N / 2^(S_N)) * ∏_{t < N} (1 + 1 / (3 * u t))`. -/
theorem syracuse_exact_carry_product_identity {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ∀ N : ℕ, (u N : ℝ) =
      (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ (∑ t ∈ Finset.range N, syrExp u hu t)) *
        ∏ t ∈ Finset.range N, (1 + 1 / (3 * (u t : ℝ)))
  | 0 => by simp
  | N + 1 => by
      have ih := syracuse_exact_carry_product_identity hu N
      obtain ⟨_, hstep⟩ := syrExp_spec hu N
      have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hu.1 N).1
      have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ syrExp u hu N := by positivity
      have hstR : (2 : ℝ) ^ syrExp u hu N * (u (N + 1) : ℝ) = 3 * (u N : ℝ) + 1 := by
        exact_mod_cast hstep
      have hu_next : (u (N + 1) : ℝ) = (u N : ℝ) * (3 / (2 : ℝ) ^ syrExp u hu N) * (1 + 1 / (3 * (u N : ℝ))) := by
        have h3u : 3 * (u N : ℝ) + 1 = (u N : ℝ) * 3 * (1 + 1 / (3 * (u N : ℝ))) := by
          field_simp [huN_pos.ne']
        rw [h3u] at hstR
        have hdiv : (u (N + 1) : ℝ) = ((u N : ℝ) * 3 * (1 + 1 / (3 * (u N : ℝ)))) / (2 : ℝ) ^ syrExp u hu N :=
          (eq_div_iff h2a_pos.ne').mpr (by rw [mul_comm] at hstR; exact hstR)
        rw [hdiv]; ring
      calc (u (N + 1) : ℝ)
          = (u N : ℝ) * (3 / (2 : ℝ) ^ syrExp u hu N) * (1 + 1 / (3 * (u N : ℝ))) := hu_next
        _ = ((u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ (∑ t ∈ Finset.range N, syrExp u hu t)) *
              ∏ t ∈ Finset.range N, (1 + 1 / (3 * (u t : ℝ)))) *
              (3 / (2 : ℝ) ^ syrExp u hu N) * (1 + 1 / (3 * (u N : ℝ))) := by rw [ih]
        _ = (u 0 : ℝ) * ((3 : ℝ) ^ (N + 1) / (2 : ℝ) ^ (∑ t ∈ Finset.range (N + 1), syrExp u hu t)) *
              ∏ t ∈ Finset.range (N + 1), (1 + 1 / (3 * (u t : ℝ))) := by
            rw [Finset.sum_range_succ, Finset.prod_range_succ, pow_add, pow_succ']; ring

private lemma injective_nat_tendsto_atTop {u : ℕ → ℕ} (hinj : Function.Injective u) :
    ∀ M : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ u N := by
  intro M
  let S : Finset ℕ := (Finset.range M).biUnion fun y =>
    if h : ∃ t : ℕ, u t = y then {h.choose} else ∅
  refine ⟨S.sup id + 1, fun N hN => ?_⟩
  by_contra hlt
  have hltM : u N < M := Nat.lt_of_not_ge hlt
  have hex : ∃ t : ℕ, u t = u N := ⟨N, rfl⟩
  have ht_mem : hex.choose ∈ S := by
    refine Finset.mem_biUnion.mpr ⟨u N, Finset.mem_range.mpr hltM, ?_⟩
    simp only [hex, ↓reduceDIte, Finset.mem_singleton]
  have ht_le : hex.choose ≤ S.sup id := Finset.le_sup (f := id) ht_mem
  have hneq : hex.choose ≠ N := by omega
  exact hneq (hinj hex.choose_spec)

private lemma log_average_ge_sum_log {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ) (ha : ∀ t ∈ Finset.Icc 1 N, 0 < a t)
    {B : ℝ} (hsum : ∑ t ∈ Finset.Icc 1 N, a t ≤ B) (hB : 0 < B) :
    Real.log (N : ℝ) - Real.log B ≤ (1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N, (-(Real.log (a t))) := by
  let S := ∑ t ∈ Finset.Icc 1 N, a t
  have hS_pos : 0 < S := Finset.sum_pos ha ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let avg := S / (N : ℝ)
  have havg_pos : 0 < avg := div_pos hS_pos hNr_pos
  have hpt : ∀ t ∈ Finset.Icc 1 N, Real.log (a t) - Real.log avg ≤ a t / avg - 1 := fun t ht => by
    have hat := ha t ht
    have h1 := Real.add_one_le_exp (a t / avg - 1)
    have h2 : Real.log (a t / avg) ≤ a t / avg - 1 := by
      have hl := Real.log_le_log (div_pos hat havg_pos) (by linarith : a t / avg ≤ Real.exp (a t / avg - 1))
      rwa [Real.log_exp] at hl
    rwa [Real.log_div hat.ne' havg_pos.ne'] at h2
  have hsum_le : ∑ t ∈ Finset.Icc 1 N, (Real.log (a t) - Real.log avg) ≤ 0 := by
    calc ∑ t ∈ Finset.Icc 1 N, (Real.log (a t) - Real.log avg)
        ≤ ∑ t ∈ Finset.Icc 1 N, (a t / avg - 1) := Finset.sum_le_sum hpt
      _ = (∑ t ∈ Finset.Icc 1 N, a t) / avg - (Finset.Icc 1 N).card := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = S / (S / (N : ℝ)) - (N : ℝ) := by simp [avg, S]
      _ = 0 := by field_simp [hS_pos.ne', hNr_pos.ne']; ring
  have havg_le : Real.log avg ≤ Real.log B - Real.log (N : ℝ) := by
    have hBN : avg ≤ B / (N : ℝ) := div_le_div_of_nonneg_right hsum hNr_pos.le
    rw [← Real.log_div hB.ne' hNr_pos.ne']
    exact Real.log_le_log havg_pos hBN
  have hsum_split : (∑ t ∈ Finset.Icc 1 N, Real.log (a t)) - (N : ℝ) * Real.log avg ≤ 0 := by
    have h1 : ∑ t ∈ Finset.Icc 1 N, (Real.log (a t) - Real.log avg) =
        (∑ t ∈ Finset.Icc 1 N, Real.log (a t)) - (N : ℝ) * Real.log avg := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    linarith only [h1, hsum_le]
  have hneg : (N : ℝ) * (-Real.log avg) ≤ ∑ t ∈ Finset.Icc 1 N, (-Real.log (a t)) := by
    rw [Finset.sum_neg_distrib]; linarith only [hsum_split]
  have hdiv : -Real.log avg ≤ (1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N, (-Real.log (a t)) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hNr_pos, mul_comm]; exact hneg
  linarith only [havg_le, hdiv]

/-- **Harmonic Convergence Forces Carry-Product Lock & Homogeneous Limit (`Track 41B`):**
From ANY `∑_{t=1}^N 1 / u_t ≤ C` along a non-periodic Syracuse orbit `u`, proves unconditionally:
1. Carry-product lock `K_carry ≤ exp((1/u₀ + C)/3)` and sandwich `u₀ * 3^N / 2^S_N ≤ u_N ≤ K_carry * u₀ * 3^N / 2^S_N`;
2. True homogeneous divergence limit `lim_{N → ∞} 3^N / 2^(S_N) = +∞`;
3. Convergent inverse ratio `∑_{t=1}^N 2^(S_t) / 3^t ≤ K_carry * u₀ * C`;
4. Average log-surplus `(1 / N) * ∑_{t=1}^N (t * log₂ 3 - S_t) ≥ log₂(N / (K_carry * u₀ * C))`. -/
theorem harmonic_convergence_forces_syracuse_carry_lock_and_homogeneous_limit
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
    let K_carry : ℝ := Real.exp ((1 / (u 0 : ℝ) + C) / 3)
    1 ≤ K_carry ∧
    (∀ N : ℕ, ∏ t ∈ Finset.range N, (1 + 1 / (3 * (u t : ℝ))) ≤ K_carry) ∧
    (∀ N : ℕ, (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) ≤ (u N : ℝ) ∧
      (u N : ℝ) ≤ K_carry * (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N)) ∧
    (∀ M : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ (3 : ℝ) ^ N / (2 : ℝ) ^ S N) ∧
    (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (2 : ℝ) ^ S t / (3 : ℝ) ^ t ≤ K_carry * (u 0 : ℝ) * C) ∧
    (∀ N : ℕ, 1 ≤ N →
      Real.logb 2 ((N : ℝ) / (K_carry * (u 0 : ℝ) * C)) ≤
        (1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N, ((t : ℝ) * Real.logb 2 3 - (S t : ℝ))) := by
  intro S K_carry
  have hu0_pos : (0 : ℝ) < (u 0 : ℝ) := by exact_mod_cast (hu.1 0).1
  have hK_ge1 : 1 ≤ K_carry := by
    dsimp [K_carry]; exact Real.one_le_exp (by positivity)
  have hprod_ge1 : ∀ N : ℕ, 1 ≤ ∏ t ∈ Finset.range N, (1 + 1 / (3 * (u t : ℝ))) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
        rw [Finset.prod_range_succ]
        have hut_pos : (0 : ℝ) < (u k : ℝ) := by exact_mod_cast (hu.1 k).1
        have h1 : (1 : ℝ) ≤ 1 + 1 / (3 * (u k : ℝ)) := by
          linarith [show (0 : ℝ) ≤ 1 / (3 * (u k : ℝ)) by positivity]
        nlinarith only [ih, h1]
  have hprod_ub : ∀ N : ℕ, ∏ t ∈ Finset.range N, (1 + 1 / (3 * (u t : ℝ))) ≤ K_carry := fun N => by
    have hprod_exp : ∀ M : ℕ, ∏ t ∈ Finset.range M, (1 + 1 / (3 * (u t : ℝ))) ≤
        Real.exp (∑ t ∈ Finset.range M, (1 / (3 * (u t : ℝ)))) := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
          rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
          have hstep : 1 + 1 / (3 * (u k : ℝ)) ≤ Real.exp (1 / (3 * (u k : ℝ))) := by
            linarith [Real.add_one_le_exp (1 / (3 * (u k : ℝ)))]
          have hnn1 : (0 : ℝ) ≤ ∏ t ∈ Finset.range k, (1 + 1 / (3 * (u t : ℝ))) :=
            Finset.prod_nonneg fun t _ => by positivity
          exact mul_le_mul ih hstep (by positivity) (Real.exp_pos _).le
    have hsum_inv : ∑ t ∈ Finset.range N, (1 / (3 * (u t : ℝ))) ≤ (1 / (u 0 : ℝ) + C) / 3 := by
      cases N with
      | zero => simp; positivity
      | succ N' =>
          have hsplit : Finset.range (N' + 1) = insert 0 ((Finset.Icc 1 N')) := by
            ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          have h0_not : (0 : ℕ) ∉ Finset.Icc 1 N' := by simp
          rw [hsplit, Finset.sum_insert h0_not]
          have hrest : ∑ t ∈ Finset.Icc 1 N', 1 / (3 * (u t : ℝ)) =
              (1 / 3) * ∑ t ∈ Finset.Icc 1 N', (1 : ℝ) / (u t : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
          rw [hrest]
          have hs := hser N'
          have hadd : 1 / (3 * (u 0 : ℝ)) + (1 / 3) * C = (1 / (u 0 : ℝ) + C) / 3 := by ring
          linarith only [hs, hadd]
    exact (hprod_exp N).trans (Real.exp_le_exp.mpr hsum_inv)
  have hsand : ∀ N : ℕ, (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) ≤ (u N : ℝ) ∧
      (u N : ℝ) ≤ K_carry * (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) := fun N => by
    have hid := syracuse_exact_carry_product_identity hu N
    change (u N : ℝ) = (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) *
      ∏ t ∈ Finset.range N, (1 + 1 / (3 * (u t : ℝ))) at hid
    have hrat_nn : 0 ≤ (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) := by positivity
    constructor
    · calc (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N)
          = (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) * 1 := (mul_one _).symm
        _ ≤ (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) * ∏ t ∈ Finset.range N, (1 + 1 / (3 * (u t : ℝ))) :=
            mul_le_mul_of_nonneg_left (hprod_ge1 N) hrat_nn
        _ = (u N : ℝ) := hid.symm
    · calc (u N : ℝ) = (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) *
            ∏ t ∈ Finset.range N, (1 + 1 / (3 * (u t : ℝ))) := hid
        _ ≤ (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) * K_carry :=
            mul_le_mul_of_nonneg_left (hprod_ub N) hrat_nn
        _ = K_carry * (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) := by ring
  have hlim : ∀ M : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ (3 : ℝ) ^ N / (2 : ℝ) ^ S N := by
    intro M
    let M_nat := Nat.ceil (max M 0 * (K_carry * (u 0 : ℝ))) + 1
    obtain ⟨N₀, hN0⟩ := injective_nat_tendsto_atTop hu.2.1 M_nat
    refine ⟨N₀, fun N hN => ?_⟩
    have hu_big : (max M 0 * (K_carry * (u 0 : ℝ))) ≤ (u N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) (hN0 N hN))
    have hku_pos : 0 < K_carry * (u 0 : ℝ) := by positivity
    have h2 : (u N : ℝ) ≤ ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) * (K_carry * (u 0 : ℝ)) := by
      linarith only [(hsand N).2]
    have h1 : max M 0 * (K_carry * (u 0 : ℝ)) ≤ ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) * (K_carry * (u 0 : ℝ)) :=
      hu_big.trans h2
    have hdiv := le_of_mul_le_mul_right h1 hku_pos
    exact (le_max_left M 0).trans hdiv
  have hinv_sum : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (2 : ℝ) ^ S t / (3 : ℝ) ^ t ≤ K_carry * (u 0 : ℝ) * C := by
    intro N
    have hpt : ∀ t ∈ Finset.Icc 1 N, (2 : ℝ) ^ S t / (3 : ℝ) ^ t ≤ K_carry * (u 0 : ℝ) * ((1 : ℝ) / (u t : ℝ)) := by
      intro t _
      have hut_pos : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hu.1 t).1
      have hhi := (hsand t).2
      have hmul : (2 : ℝ) ^ S t * (u t : ℝ) ≤ K_carry * (u 0 : ℝ) * (3 : ℝ) ^ t := by
        have h1 := mul_le_mul_of_nonneg_left hhi (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S t)
        have h2eq : (2 : ℝ) ^ S t * (K_carry * (u 0 : ℝ) * ((3 : ℝ) ^ t / (2 : ℝ) ^ S t)) =
            K_carry * (u 0 : ℝ) * (3 : ℝ) ^ t := by
          field_simp [(by positivity : (2 : ℝ) ^ S t ≠ 0)]
        linarith only [h1, h2eq]
      rw [show K_carry * (u 0 : ℝ) * ((1 : ℝ) / (u t : ℝ)) = (K_carry * (u 0 : ℝ)) / (u t : ℝ) by ring]
      rw [div_le_div_iff₀ (by positivity) hut_pos]
      exact hmul
    calc ∑ t ∈ Finset.Icc 1 N, (2 : ℝ) ^ S t / (3 : ℝ) ^ t
        ≤ ∑ t ∈ Finset.Icc 1 N, K_carry * (u 0 : ℝ) * ((1 : ℝ) / (u t : ℝ)) := Finset.sum_le_sum hpt
      _ = K_carry * (u 0 : ℝ) * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ K_carry * (u 0 : ℝ) * C := mul_le_mul_of_nonneg_left (hser N) (by positivity)
  have hlog_avg : ∀ N : ℕ, 1 ≤ N →
      Real.logb 2 ((N : ℝ) / (K_carry * (u 0 : ℝ) * C)) ≤
        (1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N, ((t : ℝ) * Real.logb 2 3 - (S t : ℝ)) := by
    intro N hN
    let B := K_carry * (u 0 : ℝ) * C
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    let a : ℕ → ℝ := fun t => (2 : ℝ) ^ S t / (3 : ℝ) ^ t
    have ha_pos : ∀ t ∈ Finset.Icc 1 N, 0 < a t := fun t _ => by dsimp [a]; positivity
    have hjens := log_average_ge_sum_log hN a ha_pos (hinv_sum N) hB_pos
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv_log : Real.logb 2 ((N : ℝ) / B) = (Real.log (N : ℝ) - Real.log B) / Real.log 2 := by
      rw [Real.logb, Real.log_div hNr_pos.ne' hB_pos.ne']
    have hterm_eq : ∀ t : ℕ, -Real.log (a t) / Real.log 2 = (t : ℝ) * Real.logb 2 3 - (S t : ℝ) := fun t => by
      dsimp [a]
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.logb]
      field_simp [hlog2_pos.ne']; ring
    have hsum_eq : ((1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N, (-Real.log (a t))) / Real.log 2 =
        (1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N, ((t : ℝ) * Real.logb 2 3 - (S t : ℝ)) := by
      rw [div_eq_mul_inv, mul_comm _ (Real.log 2)⁻¹, ← mul_assoc, mul_comm (Real.log 2)⁻¹ (1 / (N : ℝ)),
        mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun t _ => ?_; rw [mul_comm, ← div_eq_mul_inv, hterm_eq t]
    rw [hdiv_log, ← hsum_eq]
    exact div_le_div_of_nonneg_right hjens hlog2_pos.le
  exact ⟨hK_ge1, hprod_ub, hsand, hlim, hinv_sum, hlog_avg⟩

/-- **`InverseLinearLogDensity` Carry-Lock Corollary (`Track 41B`):** -/
theorem inverse_linear_log_density_implies_carry_lock
    (hdens : InverseLinearLogDensity) {x₀ : ℕ} (hx0 : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) :
    ∃ u : ℕ → ℕ, ∃ hu : IsNonperiodicSyracuseOrbit u, ¬ ReachesSeed 1 (u 0) ∧
      ∃ K_carry C : ℝ, 1 ≤ K_carry ∧ 0 < C ∧
        (∀ N : ℕ, (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ (∑ t ∈ Finset.range N, syrExp u hu t)) ≤ (u N : ℝ) ∧
          (u N : ℝ) ≤ K_carry * (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ (∑ t ∈ Finset.range N, syrExp u hu t))) ∧
        (∀ M : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ (3 : ℝ) ^ N / (2 : ℝ) ^ (∑ t ∈ Finset.range N, syrExp u hu t)) ∧
        (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (2 : ℝ) ^ (∑ i ∈ Finset.range t, syrExp u hu i) / (3 : ℝ) ^ t ≤
          K_carry * (u 0 : ℝ) * C) := by
  obtain ⟨c₀, hc₀_pos, u, hu_np, hn1, hser⟩ :=
    inverse_linear_log_density_forces_harmonic_convergence hdens hx0 hunb
  have hcl := harmonic_convergence_forces_syracuse_carry_lock_and_homogeneous_limit
    hu_np (by positivity : 0 < 22 / c₀) hser
  exact ⟨u, hu_np, hn1, _, 22 / c₀, hcl.1, by positivity, hcl.2.2.1, hcl.2.2.2.1, hcl.2.2.2.2.1⟩

end CollatzAnalytic.LogDensityTreePackingAndCarryLockCore

-- APAF Bioinformatics | LogDensityTreePackingAndCarryLockCore.lean | Approved | 2026-12-13
