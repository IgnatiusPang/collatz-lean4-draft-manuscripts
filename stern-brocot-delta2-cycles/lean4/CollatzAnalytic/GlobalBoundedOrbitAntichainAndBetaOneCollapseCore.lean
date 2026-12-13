/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
import CollatzAnalytic.KirchhoffCriticalBetaOneAndValleyRemainderCore

/-!
# Global Bounded-Orbit Antichain, `β = 1` Relative Excess Collapse, & Kirchhoff Spectral Law (`Track 46B`)

Advances Track 44B (`KirchhoffCriticalBetaOneAndValleyRemainderCore.lean`) and Track 45B
(`ForwardInvariantBoundaryAntichainCore.lean`) across three theorems:

1. **Global Bounded-Orbit Antichain (`global_bounded_orbit_exponent_refutes_power_decay`):**
   Replaces `BoundedStayReachOne M` with the pure Syracuse forward-bounded predicate
   `GlobalBoundedOddOrbit M x` (`∀ k, syrStepNat^[k] x ≤ M`, removing `ReachOne`), proves
   `globalBoundedOddSet M` is `syrStepNat`-forward-invariant and contains the `B_M` live set,
   transfers any exponent `α` on `|(globalBoundedOddSet M)|` to `¬ PowerDecayLowerLogDensity β`
   for `0 ≤ β < α`, and shows positive bounded-excursion density (`∀ α < 1`) closes `[81/100, 1)`.
2. **Exact `β = 1` Relative Excess Collapse (`syr_relative_excess_and_peak_drop_tendsto_zero` &
   `syr_weighted_peak_drop_series_summable`):**
   On any harmonic-convergent nonperiodic Syracuse orbit `u`, proves the exact identity
   `(R_N - 1) / (u_N + 1) = (α - B_N) / B_N → 0`, forces peak-step dominance `2^(a_N) / u_N → 0`,
   and proves summability of the weighted peak-drop series `∑ (2^(a_t) - 2) / (u_t + 1) ≤ 3 α / (u₀ + 1)`.
3. **2-State Kirchhoff Mean-Operator Spectral Law (`kirchhoff_mean_eig_eq_one_and_gt_one_sublinear`):**
   Expresses `kirchhoffMeanEig β := 3^(β - 1) / (2^β - 1)` as the `1/2`-average of the two live
   residue-class backward row sums `kirchhoffMeanRow1 β` and `kirchhoffMeanRow2 β`, proving via
   strict convexity of `(3/2)^β + 3 (1/2)^β` that `kirchhoffMeanEig = 1` at `β ∈ {1, 2}`,
   `> 1` on `(0, 1) ∪ (2, ∞)`, and `< 1` on `(1, 2)`.
-/

namespace CollatzAnalytic.GlobalBoundedOrbitAntichainAndBetaOneCollapseCore

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.ForwardInvariantBoundaryAntichainCore

/-! ## 1. Global Bounded-Orbit Forward-Invariant Antichain -/

/-- Pure Syracuse forward-bounded odd predicate (no `ReachOne` requirement):
`x` is odd, `1 ≤ x`, and its entire Syracuse orbit remains below `M`. -/
def GlobalBoundedOddOrbit (M x : ℕ) : Prop :=
  1 ≤ x ∧ x % 2 = 1 ∧ ∀ k : ℕ, syrStepNat^[k] x ≤ M

/-- Finite set of live odd integers in `[1, M]` whose Syracuse orbits remain bounded by `M`. -/
noncomputable def globalBoundedOddSet (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun x => x % 2 = 1 ∧ x % 3 ≠ 0 ∧ ∀ k : ℕ, syrStepNat^[k] x ≤ M)

/-- `globalBoundedOddSet M` is unconditionally `syrStepNat`-forward-invariant. -/
theorem globalBoundedOddSet_forward_invariant {M x : ℕ} (hx : x ∈ globalBoundedOddSet M) :
    syrStepNat x ∈ globalBoundedOddSet M := by
  rw [globalBoundedOddSet, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
  have hs := fiba_syrStepNat_spec hx.1.1
  have hmod3 : syrStepNat x % 3 ≠ 0 := fun hd => by
    have h3dvd : 3 ∣ syrStepNat x := Nat.dvd_of_mod_eq_zero hd
    have h3rhs : 3 ∣ 3 * x + 1 := hs.1 ▸ dvd_mul_of_dvd_right h3dvd _
    omega
  have hle_M : syrStepNat x ≤ M := by
    simpa [Function.iterate_one] using hx.2.2.2 1
  have horb : ∀ k : ℕ, syrStepNat^[k] (syrStepNat x) ≤ M := fun k => by
    simpa [Function.iterate_succ_apply] using hx.2.2.2 (k + 1)
  exact ⟨⟨hs.2.1, hle_M⟩, hs.2.2, hmod3, horb⟩

private lemma boundedStayReachOne_iter_syr_bounded {M x : ℕ} (hx1 : 1 ≤ x) (hx_odd : x % 2 = 1)
    (hxB : BoundedStayReachOne M x) :
    ∀ k : ℕ, 1 ≤ syrStepNat^[k] x ∧ (syrStepNat^[k] x) % 2 = 1 ∧
      BoundedStayReachOne M (syrStepNat^[k] x)
  | 0 => by simpa [Function.iterate_zero] using ⟨hx1, hx_odd, hxB⟩
  | k + 1 => by
      have ih := boundedStayReachOne_iter_syr_bounded hx1 hx_odd hxB k
      have hs := fiba_syrStepNat_spec ih.1
      have hb := boundedStayReachOne_syrStep_invariant ih.1 ih.2.1 ih.2.2
      simpa [Function.iterate_succ_apply'] using ⟨hs.2.1, hs.2.2, hb⟩

/-- Every `BoundedStayReachOne M` live odd seed lies inside `globalBoundedOddSet M`. -/
theorem boundedStayReachOne_subset_globalBoundedOddSet (M : ℕ) :
    (Finset.Icc 1 M).filter (fun n => n % 2 = 1 ∧ n % 3 ≠ 0 ∧ BoundedStayReachOne M n) ⊆
      globalBoundedOddSet M := by
  intro x hx
  rw [Finset.mem_filter, Finset.mem_Icc] at hx
  rw [globalBoundedOddSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨hx.1, hx.2.1, hx.2.2.1, fun k => ?_⟩
  rcases (boundedStayReachOne_iter_syr_bounded hx.1.1 hx.2.1 hx.2.2.2 k).2.2 with ⟨t, _, htM⟩
  exact htM 0 (Nat.zero_le t)

/-- **Global Bounded-Orbit Exponent Transfer (`Track 46B`):**
Any lower bound `c * M^α / (Nat.log 2 M + 1) ≤ (globalBoundedOddSet M).card` (`0 < α`)
unconditionally refutes `PowerDecayLowerLogDensity β` for every `0 ≤ β < α`. -/
theorem global_bounded_orbit_exponent_refutes_power_decay {α : ℝ} (hα0 : 0 < α)
    (hgb : ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 5 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      c * (M : ℝ) ^ α / ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ ((globalBoundedOddSet M).card : ℝ)) :
    ∀ β : ℝ, 0 ≤ β → β < α → ¬ PowerDecayLowerLogDensity β := by
  rcases hgb with ⟨c, hc_pos, M₀, hM5, hM_lb⟩
  refine forward_invariant_live_family_refutes_power_decay hα0 globalBoundedOddSet M₀ hM5 ?_ ?_
    ⟨c, hc_pos, hM_lb⟩
  · intro M _ x hx
    rw [globalBoundedOddSet, Finset.mem_filter, Finset.mem_Icc] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2.1⟩
  · intro M _ x hx
    exact globalBoundedOddSet_forward_invariant hx

/-- **Positive Bounded-Excursion Density Closure (`Track 46B`):**
If for every `α < 1`, `(globalBoundedOddSet M).card` grows at least like `c * M^α / (log₂ M + 1)`,
then `PowerDecayLowerLogDensity β` fails for every sublinear exponent `0 ≤ β < 1`
(closing `[81/100, 1)` unconditionally under that hypothesis). -/
theorem positive_bounded_excursion_density_refutes_all_sublinear_power_decay
    (hdens : ∀ α : ℝ, α < 1 → ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 5 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      c * (M : ℝ) ^ α / ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ ((globalBoundedOddSet M).card : ℝ)) :
    ∀ β : ℝ, 0 ≤ β → β < 1 → ¬ PowerDecayLowerLogDensity β := by
  intro β hβ0 hβ1
  let α : ℝ := (β + 1) / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith only [hβ0]
  have hβα : β < α := by dsimp [α]; linarith only [hβ1]
  have hα1 : α < 1 := by dsimp [α]; linarith only [hβ1]
  exact global_bounded_orbit_exponent_refutes_power_decay hα_pos (hdens α hα1) β hβ0 hβα

/-! ## 2. Exact `β = 1` Relative Excess Collapse & Weighted Peak-Drop Series -/

private lemma gbo_B_mono_le {B : ℕ → ℝ} (hstep : ∀ N : ℕ, B N ≤ B (N + 1)) :
    ∀ N : ℕ, B 0 ≤ B N
  | 0 => le_rfl
  | N + 1 => (gbo_B_mono_le hstep N).trans (hstep N)

private lemma gbo_B_teles_aux {B f : ℕ → ℝ} (u0 : ℝ) (hB0 : B 0 = u0 + 1)
    (hstep : ∀ N : ℕ, B (N + 1) - B N = (1 / 3 : ℝ) * f N) :
    ∀ N : ℕ, B N = u0 + 1 + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, f t
  | 0 => by simpa using hB0
  | N + 1 => by
      have ih := gbo_B_teles_aux u0 hB0 hstep N
      have hd := hstep N
      rw [Finset.sum_range_succ, mul_add]
      linarith only [ih, hd]

private lemma gbo_two_pow_syrExp_ge_two {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {C : ℝ} (hC : 0 < C) (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    ∀ t : ℕ, (2 : ℝ) ≤ (2 : ℝ) ^ syrExp u hu t := fun t => by
  have hboot := harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser
  rcases hboot with ⟨_, _, _, hB_diff, hB_mono, _, _, _⟩
  let S := fun N => ∑ i ∈ Finset.range N, syrExp u hu i
  have hd := hB_diff t
  have hmono : 0 ≤ ((2 : ℝ) ^ S t * ((2 : ℝ) ^ syrExp u hu t - 2) / (3 : ℝ) ^ (t + 1)) := by
    rw [← hd]; exact sub_nonneg.mpr (hB_mono t).1
  have hmul : 0 ≤ (2 : ℝ) ^ S t * ((2 : ℝ) ^ syrExp u hu t - 2) :=
    (div_nonneg_iff.mp hmono).elim (fun h => h.1) (fun h => by
      have : (0 : ℝ) < (3 : ℝ) ^ (t + 1) := by positivity
      linarith only [this, h.2])
  have hsub_nn : 0 ≤ (2 : ℝ) ^ syrExp u hu t - 2 :=
    (mul_nonneg_iff.mp hmul).elim (fun h => h.2) (fun h => by
      have : (0 : ℝ) < (2 : ℝ) ^ S t := by positivity
      linarith only [this, h.1])
  linarith only [hsub_nn]

private lemma gbo_inv_sum_range_le_Icc (u : ℕ → ℕ) :
    ∀ N : ℕ, ∑ t ∈ Finset.range N, (1 : ℝ) / (u (t + 1) : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (u k : ℝ)
  | 0 => by simp
  | N + 1 => by
      have ih := gbo_inv_sum_range_le_Icc u N
      have hins : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp [Finset.mem_Icc]
      rw [Finset.sum_range_succ, hins, Finset.sum_insert hnot]
      linarith only [ih]

/-- Exact identity and `→ 0` collapse of `(R_N - 1) / (u_N + 1)` and `2^(a_N) / u_N`
along any harmonic-convergent nonperiodic Syracuse orbit (`Track 46B`). -/
theorem syr_relative_excess_and_peak_drop_tendsto_zero
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
    let α := syrArchimedeanLimit u hu
    let R := syrArchimedeanRemainder u hu
    let E : ℕ → ℝ := fun N => R N - 1
    let B : ℕ → ℝ := fun N => (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N
    (∀ N : ℕ, 0 < B N ∧ E N / ((u N : ℝ) + 1) = (α - B N) / B N ∧
      E N / ((u N : ℝ) + 1) ≤ (α - B N) / ((u 0 : ℝ) + 1)) ∧
    Filter.Tendsto (fun N : ℕ => E N / ((u N : ℝ) + 1)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun N : ℕ => (2 : ℝ) ^ syrExp u hu N / (u N : ℝ)) Filter.atTop (nhds 0) := by
  intro S α R E B
  have hboot := harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser
  rcases hboot with ⟨_, hR1, hcap, hB_diff, hB_mono, hα_eq, _, _⟩
  let f : ℕ → ℝ := fun t => (2 : ℝ) ^ S t * ((2 : ℝ) ^ syrExp u hu t - 2) / (3 : ℝ) ^ t
  have hf_nn : ∀ t : ℕ, 0 ≤ f t := fun t => by
    have h2ge2 := gbo_two_pow_syrExp_ge_two hu hC hser t
    dsimp [f]; exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h2ge2)) (by positivity)
  have hB0_eq : B 0 = (u 0 : ℝ) + 1 := by simp [B, S]
  have hB_teles : ∀ N : ℕ, B N = (u 0 : ℝ) + 1 + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, f t :=
    gbo_B_teles_aux (u 0 : ℝ) hB0_eq fun N => by
      have hd := hB_diff N
      have hstep_eq : (2 : ℝ) ^ S N * ((2 : ℝ) ^ syrExp u hu N - 2) / (3 : ℝ) ^ (N + 1) = (1 / 3 : ℝ) * f N := by
        dsimp [f]; rw [pow_succ]; ring
      linarith only [hd, hstep_eq]
  have hf_sum_ub : ∀ N : ℕ, ∑ t ∈ Finset.range N, f t ≤ 3 * (α - ((u 0 : ℝ) + 1)) := fun N => by
    have hlt : B N < α := (hB_mono N).2
    have hbt := hB_teles N
    linarith only [hlt, hbt]
  have hf_summable : Summable f := summable_of_sum_range_le hf_nn hf_sum_ub
  have hf_tend : Filter.Tendsto (fun N : ℕ => ∑ t ∈ Finset.range N, f t) Filter.atTop (nhds (∑' t : ℕ, f t)) :=
    hf_summable.hasSum.tendsto_sum_nat
  have hB_tend : Filter.Tendsto B Filter.atTop (nhds α) := by
    have ht1 : Filter.Tendsto (fun N : ℕ => (u 0 : ℝ) + 1 + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, f t)
        Filter.atTop (nhds ((u 0 : ℝ) + 1 + (1 / 3 : ℝ) * ∑' t : ℕ, f t)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hf_tend)
    rw [← hα_eq] at ht1
    exact ht1.congr (fun N => (hB_teles N).symm)
  have hB_ge_u0 : ∀ N : ℕ, (u 0 : ℝ) + 1 ≤ B N := fun N => by
    rw [← hB0_eq]; exact gbo_B_mono_le (fun t => (hB_mono t).1) N
  have hu0_pos : (0 : ℝ) < (u 0 : ℝ) + 1 := by positivity
  have hpt : ∀ N : ℕ, 0 < B N ∧ E N / ((u N : ℝ) + 1) = (α - B N) / B N ∧
      E N / ((u N : ℝ) + 1) ≤ (α - B N) / ((u 0 : ℝ) + 1) := fun N => by
    have hBN_pos : 0 < B N := lt_of_lt_of_le hu0_pos (hB_ge_u0 N)
    have huN1_ne : (u N : ℝ) + 1 ≠ 0 := by positivity
    have h3N_ne : (3 : ℝ) ^ N ≠ 0 := by positivity
    have h2S_ne : (2 : ℝ) ^ S N ≠ 0 := by positivity
    have hE_rel : B N * (E N / ((u N : ℝ) + 1)) = α - B N := by
      have hR_def : R N = α * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) - (u N : ℝ) := rfl
      dsimp [E, B]; rw [hR_def]
      field_simp [huN1_ne, h3N_ne, h2S_ne]
      ring
    have heq : E N / ((u N : ℝ) + 1) = (α - B N) / B N := (eq_div_iff hBN_pos.ne').mpr (by linarith only [hE_rel])
    have hα_sub_nn : 0 ≤ α - B N := sub_nonneg.mpr (hB_mono N).2.le
    have hle : (α - B N) / B N ≤ (α - B N) / ((u 0 : ℝ) + 1) :=
      div_le_div_of_nonneg_left hα_sub_nn hu0_pos (hB_ge_u0 N)
    exact ⟨hBN_pos, heq, heq ▸ hle⟩
  have hrel_tend : Filter.Tendsto (fun N : ℕ => E N / ((u N : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have hlim_ub : Filter.Tendsto (fun N : ℕ => (α - B N) / ((u 0 : ℝ) + 1)) Filter.atTop (nhds 0) := by
      have ht : Filter.Tendsto (fun N : ℕ => (α - B N) / ((u 0 : ℝ) + 1)) Filter.atTop
          (nhds ((α - α) / ((u 0 : ℝ) + 1))) :=
        (tendsto_const_nhds.sub hB_tend).div_const ((u 0 : ℝ) + 1)
      simpa using ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_ub ?_ ?_
    · intro N
      have hE_nn : 0 ≤ E N := by dsimp [E]; linarith only [hR1 N]
      exact div_nonneg hE_nn (by positivity)
    · intro N; exact (hpt N).2.2
  have hinv_summable : Summable (fun t : ℕ => (1 : ℝ) / (u (t + 1) : ℝ)) :=
    summable_of_sum_range_le (c := C) (fun t => by positivity)
      (fun N => (gbo_inv_sum_range_le_Icc u N).trans (hser N))
  have hinv_tend : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (u N : ℝ)) Filter.atTop (nhds 0) := by
    have hsh := hinv_summable.tendsto_atTop_zero
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    exact hsh
  have hpeak_tend : Filter.Tendsto (fun N : ℕ => (2 : ℝ) ^ syrExp u hu N / (u N : ℝ)) Filter.atTop (nhds 0) := by
    have hlim_ub : Filter.Tendsto (fun N : ℕ => 6 * (E N / ((u N : ℝ) + 1)) + 2 * ((1 : ℝ) / (u N : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hrel_tend).add (tendsto_const_nhds.mul hinv_tend)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_ub ?_ ?_
    · intro N; positivity
    · intro N
      have huN1 : 1 ≤ u N := (hu.1 N).1
      have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast huN1
      have hcapN : (2 : ℝ) ^ syrExp u hu N < 3 * E N + 2 := by dsimp [E]; linarith only [hcap N]
      have h1 : (2 : ℝ) ^ syrExp u hu N / (u N : ℝ) ≤ (3 * E N + 2) / (u N : ℝ) :=
        div_le_div_of_nonneg_right hcapN.le huN_pos.le
      have hE_nn : 0 ≤ E N := by dsimp [E]; linarith only [hR1 N]
      have h2 : (u N : ℝ) + 1 ≤ 2 * (u N : ℝ) := by linarith only [show (1 : ℝ) ≤ (u N : ℝ) by exact_mod_cast huN1]
      have h3 : 3 * E N / (u N : ℝ) ≤ 6 * (E N / ((u N : ℝ) + 1)) := by
        rw [show 6 * (E N / ((u N : ℝ) + 1)) = (6 * E N) / ((u N : ℝ) + 1) by ring,
          div_le_div_iff₀ huN_pos (by positivity)]
        nlinarith only [h2, hE_nn]
      have h4 : (3 * E N + 2) / (u N : ℝ) = 3 * E N / (u N : ℝ) + 2 * ((1 : ℝ) / (u N : ℝ)) := by ring
      linarith only [h1, h3, h4]
  exact ⟨hpt, hrel_tend, hpeak_tend⟩

/-- Exact weighted peak-drop series summability along any harmonic-convergent Syracuse orbit:
`Summable (fun t => (2^(a_t) - 2) / (u_t + 1))` with total sum `≤ 3 α / (u₀ + 1)`. -/
theorem syr_weighted_peak_drop_series_summable
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    let α := syrArchimedeanLimit u hu
    let w : ℕ → ℝ := fun t => ((2 : ℝ) ^ syrExp u hu t - 2) / ((u t : ℝ) + 1)
    Summable w ∧ ∑' t : ℕ, w t ≤ 3 * α / ((u 0 : ℝ) + 1) := by
  intro α w
  have hboot := harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser
  rcases hboot with ⟨_, _, _, hB_diff, hB_mono, hα_eq, _, _⟩
  let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
  let B : ℕ → ℝ := fun N => (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N
  have hB0_eq : B 0 = (u 0 : ℝ) + 1 := by simp [B, S]
  have hB_ge_u0 : ∀ t : ℕ, (u 0 : ℝ) + 1 ≤ B t := fun t => by
    rw [← hB0_eq]; exact gbo_B_mono_le (fun n => (hB_mono n).1) t
  let f : ℕ → ℝ := fun t => (2 : ℝ) ^ S t * ((2 : ℝ) ^ syrExp u hu t - 2) / (3 : ℝ) ^ t
  have hw_nn : ∀ t : ℕ, 0 ≤ w t := fun t => by
    have h2ge2 := gbo_two_pow_syrExp_ge_two hu hC hser t
    dsimp [w]; exact div_nonneg (sub_nonneg.mpr h2ge2) (by positivity)
  have hB_teles : ∀ N : ℕ, B N = (u 0 : ℝ) + 1 + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, f t :=
    gbo_B_teles_aux (u 0 : ℝ) hB0_eq fun N => by
      have hd := hB_diff N
      have hstep_eq : (2 : ℝ) ^ S N * ((2 : ℝ) ^ syrExp u hu N - 2) / (3 : ℝ) ^ (N + 1) = (1 / 3 : ℝ) * f N := by
        dsimp [f]; rw [pow_succ]; ring
      linarith only [hd, hstep_eq]
  have hpt_le : ∀ t : ℕ, w t ≤ f t / ((u 0 : ℝ) + 1) := fun t => by
    have hu0_pos : (0 : ℝ) < (u 0 : ℝ) + 1 := by positivity
    have hut1_pos : (0 : ℝ) < (u t : ℝ) + 1 := by positivity
    have h3t_pos : (0 : ℝ) < (3 : ℝ) ^ t := by positivity
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S t := by positivity
    have hf_eq : f t = B t * w t := by
      dsimp [f, B, w]; field_simp [hut1_pos.ne', h3t_pos.ne']
    rw [le_div_iff₀ hu0_pos, hf_eq, mul_comm (w t)]
    exact mul_le_mul_of_nonneg_right (hB_ge_u0 t) (hw_nn t)
  have hw_part : ∀ N : ℕ, ∑ t ∈ Finset.range N, w t ≤ 3 * α / ((u 0 : ℝ) + 1) := fun N => by
    have hsum_ft : ∑ t ∈ Finset.range N, f t ≤ 3 * α := by
      have hlt : B N < α := (hB_mono N).2
      have hbt := hB_teles N
      have hu0_nn : (0 : ℝ) ≤ (u 0 : ℝ) + 1 := by positivity
      linarith only [hlt, hbt, hu0_nn]
    calc ∑ t ∈ Finset.range N, w t
        ≤ ∑ t ∈ Finset.range N, f t / ((u 0 : ℝ) + 1) := Finset.sum_le_sum fun t _ => hpt_le t
      _ = (∑ t ∈ Finset.range N, f t) / ((u 0 : ℝ) + 1) := (Finset.sum_div _ _ _).symm
      _ ≤ (3 * α) / ((u 0 : ℝ) + 1) := div_le_div_of_nonneg_right hsum_ft (by positivity)
  have hsum : Summable w := summable_of_sum_range_le hw_nn hw_part
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hw_part⟩

/-! ## 3. Exact 2-State Kirchhoff Mean-Operator Spectral Law -/

/-- State-1 (`u ≡ 2 mod 3`) expected live backward-child `w^{-β}` row sum:
`(2 / 3) * (3^β * 2^β / (4^β - 1))`. -/
noncomputable def kirchhoffMeanRow1 (β : ℝ) : ℝ :=
  (2 : ℝ) / 3 * ((3 : ℝ) ^ β * (2 : ℝ) ^ β / ((4 : ℝ) ^ β - 1))

/-- State-2 (`u ≡ 1 mod 3`) expected live backward-child `w^{-β}` row sum:
`(2 / 3) * (3^β / (4^β - 1))`. -/
noncomputable def kirchhoffMeanRow2 (β : ℝ) : ℝ :=
  (2 : ℝ) / 3 * ((3 : ℝ) ^ β / ((4 : ℝ) ^ β - 1))

/-- Critical Kirchhoff mean eigenvalue `3^(β - 1) / (2^β - 1)`. -/
noncomputable def kirchhoffMeanEig (β : ℝ) : ℝ :=
  (3 : ℝ) ^ (β - 1) / ((2 : ℝ) ^ β - 1)

private lemma gbo_exp_rpow_strict_lt {c x y s t : ℝ} (hc : 0 < c) (hc1 : c ≠ 1)
    (hxy : x ≠ y) (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) :
    c ^ (s * x + t * y) < s * c ^ x + t * c ^ y := by
  have hlog_ne : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc hc1
  have hne : x * Real.log c ≠ y * Real.log c := fun h => hxy (mul_right_cancel₀ hlog_ne h)
  have hsc := strictConvexOn_exp.2 (Set.mem_univ (x * Real.log c)) (Set.mem_univ (y * Real.log c)) hne hs ht hst
  simp only [smul_eq_mul] at hsc
  rw [Real.rpow_def_of_pos hc, Real.rpow_def_of_pos hc, Real.rpow_def_of_pos hc]
  have harg : Real.log c * (s * x + t * y) = s * (x * Real.log c) + t * (y * Real.log c) := by ring
  rw [harg, mul_comm (Real.log c) x, mul_comm (Real.log c) y]
  exact hsc

private noncomputable def gbo_h_func (β : ℝ) : ℝ :=
  (3 / 2 : ℝ) ^ β + 3 * (1 / 2 : ℝ) ^ β

private lemma gbo_h_strict_lt {x y s t : ℝ} (hxy : x ≠ y) (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) :
    gbo_h_func (s * x + t * y) < s * gbo_h_func x + t * gbo_h_func y := by
  have h1 := gbo_exp_rpow_strict_lt (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) ≠ 1)
    hxy hs ht hst
  have h2 := gbo_exp_rpow_strict_lt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≠ 1)
    hxy hs ht hst
  dsimp [gbo_h_func]
  nlinarith only [h1, h2]

private lemma gbo_h_one : gbo_h_func 1 = 3 := by
  dsimp [gbo_h_func]; norm_num

private lemma gbo_h_two : gbo_h_func 2 = 3 := by
  dsimp [gbo_h_func]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  norm_num

private lemma gbo_h_mul_two_pow (β : ℝ) :
    gbo_h_func β * (2 : ℝ) ^ β = (3 : ℝ) ^ β + 3 := by
  have h2_pos : (0 : ℝ) ≤ 2 := by norm_num
  have h32 : (3 / 2 : ℝ) ^ β * (2 : ℝ) ^ β = (3 : ℝ) ^ β := by
    rw [← Real.mul_rpow (by norm_num) h2_pos]; norm_num
  have h12 : (1 / 2 : ℝ) ^ β * (2 : ℝ) ^ β = 1 := by
    rw [← Real.mul_rpow (by norm_num) h2_pos]; norm_num
  dsimp [gbo_h_func]
  calc ((3 / 2 : ℝ) ^ β + 3 * (1 / 2 : ℝ) ^ β) * (2 : ℝ) ^ β
      = (3 / 2 : ℝ) ^ β * (2 : ℝ) ^ β + 3 * ((1 / 2 : ℝ) ^ β * (2 : ℝ) ^ β) := by ring
    _ = (3 : ℝ) ^ β + 3 := by rw [h32, h12]; ring

/-- **Exact 2-State Kirchhoff Mean-Operator Spectral Law (`Track 46B`):**
`kirchhoffMeanEig β = (kirchhoffMeanRow1 β + kirchhoffMeanRow2 β) / 2` for all `β ≠ 0`,
with `kirchhoffMeanEig 1 = 1`, `kirchhoffMeanEig 2 = 1`, `> 1` on `(0, 1) ∪ (2, ∞)`,
and `< 1` on `(1, 2)`. -/
theorem kirchhoff_mean_eig_eq_one_and_gt_one_sublinear :
    (∀ β : ℝ, β ≠ 0 → kirchhoffMeanEig β = (kirchhoffMeanRow1 β + kirchhoffMeanRow2 β) / 2) ∧
    kirchhoffMeanEig 1 = 1 ∧
    kirchhoffMeanEig 2 = 1 ∧
    (∀ β : ℝ, 0 < β → β < 1 → 1 < kirchhoffMeanEig β) ∧
    (∀ β : ℝ, 1 < β → β < 2 → kirchhoffMeanEig β < 1) ∧
    (∀ β : ℝ, 2 < β → 1 < kirchhoffMeanEig β) := by
  have havg : ∀ β : ℝ, β ≠ 0 → kirchhoffMeanEig β = (kirchhoffMeanRow1 β + kirchhoffMeanRow2 β) / 2 := by
    intro β hβ_ne
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
    have h2ne1 : (2 : ℝ) ^ β ≠ 1 := fun h => hβ_ne (by
      have := congrArg Real.log h
      rw [Real.log_rpow (by norm_num), Real.log_one] at this
      exact (mul_eq_zero.mp this).resolve_right (Real.log_pos (by norm_num)).ne')
    have h4eq : (4 : ℝ) ^ β = ((2 : ℝ) ^ β) ^ 2 := by
      have h42 : (4 : ℝ) = (2 : ℝ) ^ ((2 : ℕ) : ℝ) := by norm_num
      rw [h42, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have h2p1_ne : (2 : ℝ) ^ β + 1 ≠ 0 := by linarith only [h2pos]
    have h2m1_ne : (2 : ℝ) ^ β - 1 ≠ 0 := sub_ne_zero.mpr h2ne1
    have h4m1_ne : (4 : ℝ) ^ β - 1 ≠ 0 := by
      rw [h4eq, show ((2 : ℝ) ^ β) ^ 2 - 1 = ((2 : ℝ) ^ β - 1) * ((2 : ℝ) ^ β + 1) by ring]
      exact mul_ne_zero h2m1_ne h2p1_ne
    have h2sq_ne : ((2 : ℝ) ^ β) ^ 2 - 1 ≠ 0 := by rwa [← h4eq]
    have h3sub : (3 : ℝ) ^ (β - 1) = (3 : ℝ) ^ β / 3 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    dsimp [kirchhoffMeanEig, kirchhoffMeanRow1, kirchhoffMeanRow2]
    rw [h3sub, h4eq]
    field_simp [h2m1_ne, h2p1_ne, h2sq_ne]
    ring
  have he1 : kirchhoffMeanEig 1 = 1 := by
    dsimp [kirchhoffMeanEig]; norm_num
  have he2 : kirchhoffMeanEig 2 = 1 := by
    dsimp [kirchhoffMeanEig]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hgt_sub : ∀ β : ℝ, 0 < β → β < 1 → 1 < kirchhoffMeanEig β := by
    intro β hβ0 hβ1
    let s : ℝ := 1 / (2 - β)
    let t : ℝ := (1 - β) / (2 - β)
    have hs : 0 < s := by dsimp [s]; exact div_pos (by norm_num) (by linarith only [hβ1])
    have ht : 0 < t := by dsimp [t]; exact div_pos (by linarith only [hβ1]) (by linarith only [hβ1])
    have hst : s + t = 1 := by dsimp [s, t]; field_simp [show 2 - β ≠ 0 by linarith only [hβ1]]; ring
    have hsec : s * β + t * 2 = 1 := by dsimp [s, t]; field_simp [show 2 - β ≠ 0 by linarith only [hβ1]]; ring
    have hconv := gbo_h_strict_lt (ne_of_lt (by linarith only [hβ1] : β < 2)) hs ht hst
    rw [hsec, gbo_h_one, gbo_h_two] at hconv
    have hgt3 : 3 < gbo_h_func β := by
      have : s * 3 < s * gbo_h_func β := by linarith only [hconv, hst]
      exact lt_of_mul_lt_mul_left this hs.le
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
    have h2gt1 : 1 < (2 : ℝ) ^ β := by
      rw [← Real.rpow_zero (2 : ℝ)]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hβ0
    have hmul : 3 * (2 : ℝ) ^ β < (3 : ℝ) ^ β + 3 := by
      calc 3 * (2 : ℝ) ^ β < gbo_h_func β * (2 : ℝ) ^ β := mul_lt_mul_of_pos_right hgt3 h2pos
        _ = (3 : ℝ) ^ β + 3 := gbo_h_mul_two_pow β
    have h3sub : (3 : ℝ) ^ (β - 1) = (3 : ℝ) ^ β / 3 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    dsimp [kirchhoffMeanEig]
    rw [lt_div_iff₀ (by linarith only [h2gt1]), h3sub]
    linarith only [hmul]
  have hlt_mid : ∀ β : ℝ, 1 < β → β < 2 → kirchhoffMeanEig β < 1 := by
    intro β hβ1 hβ2
    let s : ℝ := 2 - β
    let t : ℝ := β - 1
    have hs : 0 < s := by dsimp [s]; linarith only [hβ2]
    have ht : 0 < t := by dsimp [t]; linarith only [hβ1]
    have hst : s + t = 1 := by dsimp [s, t]; ring
    have hsec : s * 1 + t * 2 = β := by dsimp [s, t]; ring
    have hconv := gbo_h_strict_lt (by norm_num : (1 : ℝ) ≠ 2) hs ht hst
    rw [hsec, gbo_h_one, gbo_h_two] at hconv
    have hlt3 : gbo_h_func β < 3 := by linarith only [hconv, hst]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
    have h2gt1 : 1 < (2 : ℝ) ^ β := by
      rw [← Real.rpow_zero (2 : ℝ)]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [hβ1])
    have hmul : (3 : ℝ) ^ β + 3 < 3 * (2 : ℝ) ^ β := by
      calc (3 : ℝ) ^ β + 3 = gbo_h_func β * (2 : ℝ) ^ β := (gbo_h_mul_two_pow β).symm
        _ < 3 * (2 : ℝ) ^ β := mul_lt_mul_of_pos_right hlt3 h2pos
    have h3sub : (3 : ℝ) ^ (β - 1) = (3 : ℝ) ^ β / 3 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    dsimp [kirchhoffMeanEig]
    rw [div_lt_iff₀ (by linarith only [h2gt1]), h3sub]
    linarith only [hmul]
  have hgt_top : ∀ β : ℝ, 2 < β → 1 < kirchhoffMeanEig β := by
    intro β hβ2
    let s : ℝ := (β - 2) / (β - 1)
    let t : ℝ := 1 / (β - 1)
    have hs : 0 < s := by dsimp [s]; exact div_pos (by linarith only [hβ2]) (by linarith only [hβ2])
    have ht : 0 < t := by dsimp [t]; exact div_pos (by norm_num) (by linarith only [hβ2])
    have hst : s + t = 1 := by dsimp [s, t]; field_simp [show β - 1 ≠ 0 by linarith only [hβ2]]; ring
    have hsec : s * 1 + t * β = 2 := by dsimp [s, t]; field_simp [show β - 1 ≠ 0 by linarith only [hβ2]]; ring
    have hconv := gbo_h_strict_lt (ne_of_lt (by linarith only [hβ2] : 1 < β)) hs ht hst
    rw [hsec, gbo_h_one, gbo_h_two] at hconv
    have hgt3 : 3 < gbo_h_func β := by
      have : t * 3 < t * gbo_h_func β := by linarith only [hconv, hst]
      exact lt_of_mul_lt_mul_left this ht.le
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
    have h2gt1 : 1 < (2 : ℝ) ^ β := by
      rw [← Real.rpow_zero (2 : ℝ)]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [hβ2])
    have hmul : 3 * (2 : ℝ) ^ β < (3 : ℝ) ^ β + 3 := by
      calc 3 * (2 : ℝ) ^ β < gbo_h_func β * (2 : ℝ) ^ β := mul_lt_mul_of_pos_right hgt3 h2pos
        _ = (3 : ℝ) ^ β + 3 := gbo_h_mul_two_pow β
    have h3sub : (3 : ℝ) ^ (β - 1) = (3 : ℝ) ^ β / 3 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    dsimp [kirchhoffMeanEig]
    rw [lt_div_iff₀ (by linarith only [h2gt1]), h3sub]
    linarith only [hmul]
  exact ⟨havg, he1, he2, hgt_sub, hlt_mid, hgt_top⟩

end CollatzAnalytic.GlobalBoundedOrbitAntichainAndBetaOneCollapseCore

-- APAF Bioinformatics | GlobalBoundedOrbitAntichainAndBetaOneCollapseCore.lean | Approved | 2026-12-13
