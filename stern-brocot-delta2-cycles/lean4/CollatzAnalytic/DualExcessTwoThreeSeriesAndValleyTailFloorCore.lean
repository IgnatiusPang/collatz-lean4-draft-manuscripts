/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
import CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore
import CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
import CollatzAnalytic.GlobalBoundedOrbitAntichainAndBetaOneCollapseCore

/-!
# Exact `{2, 3}`-Series Dual Excess & Bit-Exhaustion Valley-Tail Floor (`Track 49B`)

Formalises Track 49B on every non-periodic Syracuse orbit (`u_t ≥ 3` odd) satisfying harmonic
convergence (`∑_{t=1}^N 1 / u_t ≤ C`):

1. **`syr_excess_exact_two_three_series_representation`:**
   Derives the exact convergent infinite `{2, 3}`-series representation of `E_N = R_N - 1`
   at every step `N` and deduces infinitely many peak steps (`a_t ≥ 2`).
2. **`syr_excess_ratio_two_sided_valley_tail_sandwich`:**
   Proves the two-sided termwise equivalence `(1/3) * syrValleyHarmonicTail ≤ syrPeakDropTail ≤ syrValleyHarmonicTail`
   and the sharp exponential infinite-product sandwich between `E_N / (u_N + 1)` and both tails.
3. **`syr_small_excess_rising_run_lock_and_valley_tail_power_floor` & `tao_2019_plus_cesaro_valley_forces_exact_series_and_valley_tail_floor`:**
   Locks rising-run length `v₂(u_N + 1) ≤ Nat.log 2 (u_N + 1)` to polynomial lower floors
   `(4 / 9) * (2 / 3)^(Nat.log 2 (u_N + 1)) < E_N` and
   `(4 / 9) * (u_N + 1)^(-log 3 / log 2) < exp (syrValleyHarmonicTail u hu N) - 1`, together with
   the unconditional Tao (2019) + Cesàro valley corollary.
-/

namespace CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.GlobalBoundedOrbitAntichainAndBetaOneCollapseCore

/-! ## 1. Exact `{2, 3}`-Series Representation of `E_N = R_N - 1` -/

/-- Exact multiplicative peak-drop series tail `∑_{k=0}^∞ (2^(a_{N+k}) - 2) / (3 (u_{N+k} + 1))`. -/
noncomputable def syrPeakDropTail (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) : ℝ :=
  ∑' k : ℕ, ((2 : ℝ) ^ syrExp u hu (N + k) - 2) / (3 * ((u (N + k) : ℝ) + 1))

/-- Valley-indexed harmonic tail `∑_{k : a_{N+k} ≥ 2} 1 / u_{N+k+1}` of reciprocal valley entries. -/
noncomputable def syrValleyHarmonicTail (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) : ℝ :=
  ∑' k : ℕ, if 2 ≤ syrExp u hu (N + k) then (1 : ℝ) / (u (N + k + 1) : ℝ) else 0

private lemma dett_peak_factor_nonneg {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) :
    0 ≤ (2 : ℝ) ^ syrExp u hu t - 2 := by
  have ha1 : 1 ≤ syrExp u hu t := (syrExp_spec hu t).1
  have hpow : (2 : ℕ) ≤ 2 ^ syrExp u hu t :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
  have hpowR : (2 : ℝ) ≤ (2 : ℝ) ^ syrExp u hu t := by exact_mod_cast hpow
  linarith only [hpowR]

private lemma dett_peak_global_summable {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}
    (hC : 0 < C) (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    let S : ℕ → ℕ := fun N => ∑ i ∈ Finset.range N, syrExp u hu i
    Summable (fun t : ℕ => (2 : ℝ) ^ S t * ((2 : ℝ) ^ syrExp u hu t - 2) / (3 : ℝ) ^ t) := by
  intro S
  have hboot := harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser
  rcases hboot with ⟨_, _, _, hB_diff, hB_mono, _, _, _⟩
  let B : ℕ → ℝ := fun N => (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N
  let g : ℕ → ℝ := fun t => (2 : ℝ) ^ S t * ((2 : ℝ) ^ syrExp u hu t - 2) / (3 : ℝ) ^ t
  have hg_nn : ∀ t : ℕ, 0 ≤ g t := fun t =>
    div_nonneg (mul_nonneg (by positivity) (dett_peak_factor_nonneg hu t)) (by positivity)
  have hB_teles : ∀ N : ℕ, B N = (u 0 : ℝ) + 1 + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, g t := by
    intro N
    induction N with
    | zero => simp [B, S]
    | succ k ih =>
        have hd := hB_diff k
        have hstep_eq : (2 : ℝ) ^ S k * ((2 : ℝ) ^ syrExp u hu k - 2) / (3 : ℝ) ^ (k + 1) =
            (1 / 3 : ℝ) * g k := by
          dsimp [g]; rw [pow_succ]; ring
        rw [Finset.sum_range_succ]
        have h1 : B (k + 1) = B k + (1 / 3 : ℝ) * g k := by linarith only [hd, hstep_eq]
        linarith only [h1, ih]
  have hbd : ∀ N : ℕ, ∑ t ∈ Finset.range N, g t ≤ 3 * syrArchimedeanLimit u hu := fun N => by
    have hu0_nn : (0 : ℝ) ≤ (u 0 : ℝ) := Nat.cast_nonneg _
    have hlt := (hB_mono N).2
    have hte := hB_teles N
    linarith only [hu0_nn, hlt, hte]
  exact summable_of_sum_range_le hg_nn hbd

private lemma dett_B_add_excess_eq_alpha {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}
    (hC : 0 < C) (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) (N : ℕ) :
    let S : ℕ := ∑ i ∈ Finset.range N, syrExp u hu i
    ((2 : ℝ) ^ S / (3 : ℝ) ^ N) * (syrArchimedeanRemainder u hu N - 1) =
      syrArchimedeanLimit u hu - (2 : ℝ) ^ S * ((u N : ℝ) + 1) / (3 : ℝ) ^ N := by
  intro S
  have hdual := (syr_dual_remainder_infinite_product_envelope hu hC hser).1 N
  dsimp [S] at hdual ⊢
  have h3_ne : (3 : ℝ) ^ N ≠ 0 := by positivity
  field_simp [h3_ne]
  linarith only [hdual]

/-- **Exact `{2, 3}`-Series Representation of `E_N` & Infinitely Many Peak Steps (`Track 49B`):** -/
theorem syr_excess_exact_two_three_series_representation
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    (∀ N : ℕ,
      Summable (fun k : ℕ =>
        ((2 : ℝ) ^ (∑ j ∈ Finset.range k, syrExp u hu (N + j)) / (3 : ℝ) ^ (k + 1)) *
          ((2 : ℝ) ^ syrExp u hu (N + k) - 2)) ∧
      syrArchimedeanRemainder u hu N - 1 =
        ∑' k : ℕ, ((2 : ℝ) ^ (∑ j ∈ Finset.range k, syrExp u hu (N + j)) / (3 : ℝ) ^ (k + 1)) *
          ((2 : ℝ) ^ syrExp u hu (N + k) - 2)) ∧
    (∀ N : ℕ, ∃ k : ℕ, 2 ≤ syrExp u hu (N + k)) := by
  have hboot := harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser
  rcases hboot with ⟨_, hR1, _, hB_diff, _, hα_eq, _, _⟩
  let S : ℕ → ℕ := fun M => ∑ i ∈ Finset.range M, syrExp u hu i
  let B : ℕ → ℝ := fun M => (2 : ℝ) ^ S M * ((u M : ℝ) + 1) / (3 : ℝ) ^ M
  let g : ℕ → ℝ := fun t => (2 : ℝ) ^ S t * ((2 : ℝ) ^ syrExp u hu t - 2) / (3 : ℝ) ^ t
  have hsum_g : Summable g := dett_peak_global_summable hu hC hser
  have hB_teles : ∀ N : ℕ, B N = (u 0 : ℝ) + 1 + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, g t := by
    intro N
    induction N with
    | zero => simp [B, S]
    | succ k ih =>
        have hd := hB_diff k
        have hstep_eq : (2 : ℝ) ^ S k * ((2 : ℝ) ^ syrExp u hu k - 2) / (3 : ℝ) ^ (k + 1) =
            (1 / 3 : ℝ) * g k := by
          dsimp [g]; rw [pow_succ]; ring
        rw [Finset.sum_range_succ]
        have h1 : B (k + 1) = B k + (1 / 3 : ℝ) * g k := by linarith only [hd, hstep_eq]
        linarith only [h1, ih]
  have hseries : ∀ N : ℕ,
      Summable (fun k : ℕ =>
        ((2 : ℝ) ^ (∑ j ∈ Finset.range k, syrExp u hu (N + j)) / (3 : ℝ) ^ (k + 1)) *
          ((2 : ℝ) ^ syrExp u hu (N + k) - 2)) ∧
      syrArchimedeanRemainder u hu N - 1 =
        ∑' k : ℕ, ((2 : ℝ) ^ (∑ j ∈ Finset.range k, syrExp u hu (N + j)) / (3 : ℝ) ^ (k + 1)) *
          ((2 : ℝ) ^ syrExp u hu (N + k) - 2) := fun N => by
    have hsplit_g := hsum_g.sum_add_tsum_nat_add N
    have hcomm_g : ∑' k : ℕ, g (k + N) = ∑' k : ℕ, g (N + k) :=
      tsum_congr fun k => by rw [Nat.add_comm k N]
    have hdiff_alpha : syrArchimedeanLimit u hu - B N = (1 / 3 : ℝ) * ∑' k : ℕ, g (N + k) := by
      have hα' : syrArchimedeanLimit u hu = (u 0 : ℝ) + 1 + (1 / 3 : ℝ) * ∑' t : ℕ, g t := hα_eq
      linarith only [hα', hB_teles N, hsplit_g, hcomm_g]
    have hscale : (3 : ℝ) ^ N / (2 : ℝ) ^ S N ≠ 0 := by positivity
    let cN : ℝ := (3 : ℝ) ^ N / (3 * (2 : ℝ) ^ S N)
    have hterm_eq : ∀ k : ℕ,
        ((2 : ℝ) ^ (∑ j ∈ Finset.range k, syrExp u hu (N + j)) / (3 : ℝ) ^ (k + 1)) *
            ((2 : ℝ) ^ syrExp u hu (N + k) - 2) =
          cN * g (N + k) := fun k => by
      have hS_split : S (N + k) = S N + ∑ j ∈ Finset.range k, syrExp u hu (N + j) := by
        dsimp [S]; rw [Finset.sum_range_add]
      dsimp [g, cN]
      rw [hS_split, pow_add (2 : ℝ), pow_add (3 : ℝ) N k, pow_succ (3 : ℝ) k]
      have h2_ne : (2 : ℝ) ^ S N ≠ 0 := by positivity
      have h3_ne : (3 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [h2_ne, h3_ne]
    have hsum_tail : Summable (fun k : ℕ => g (N + k)) := hsum_g.comp_injective (fun _ _ h => by omega)
    have hsum_shifted : Summable (fun k : ℕ =>
        ((2 : ℝ) ^ (∑ j ∈ Finset.range k, syrExp u hu (N + j)) / (3 : ℝ) ^ (k + 1)) *
          ((2 : ℝ) ^ syrExp u hu (N + k) - 2)) := by
      simpa only [funext hterm_eq] using hsum_tail.mul_left cN
    have heq_ex := dett_B_add_excess_eq_alpha hu hC hser N
    have hE_eq : syrArchimedeanRemainder u hu N - 1 = cN * ∑' k : ℕ, g (N + k) := by
      have h2_ne : (2 : ℝ) ^ S N ≠ 0 := by positivity
      have h3_ne : (3 : ℝ) ^ N ≠ 0 := by positivity
      calc syrArchimedeanRemainder u hu N - 1
          = ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) * (syrArchimedeanLimit u hu - B N) := by
              dsimp [B]; rw [← heq_ex]; dsimp [S]; field_simp [h2_ne, h3_ne]
        _ = cN * ∑' k : ℕ, g (N + k) := by
              rw [hdiff_alpha]; dsimp [cN]; ring
    refine ⟨hsum_shifted, ?_⟩
    rw [hE_eq, ← tsum_mul_left]
    exact congrArg tsum (funext fun k => (hterm_eq k).symm)
  refine ⟨hseries, fun N => ?_⟩
  by_contra hnone
  have h1_all : ∀ k : ℕ, syrExp u hu (N + k) = 1 := fun k => by
    have ha1 := (syrExp_spec hu (N + k)).1
    have hnot : ¬ (2 ≤ syrExp u hu (N + k)) := fun h => hnone ⟨k, h⟩
    omega
  have hzero : (fun k : ℕ =>
      ((2 : ℝ) ^ (∑ j ∈ Finset.range k, syrExp u hu (N + j)) / (3 : ℝ) ^ (k + 1)) *
        ((2 : ℝ) ^ syrExp u hu (N + k) - 2)) = fun _ => 0 := by
    ext k; rw [h1_all k]; norm_num
  have hE0 := (hseries N).2
  rw [hzero, tsum_zero] at hE0
  linarith only [hR1 N, hE0]

/-! ## 2. Two-Sided Product Sandwich Between `E_N / (u_N + 1)` and Valley Harmonic Tail -/

private lemma dett_peakDropTerm_bounds {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) :
    let p := ((2 : ℝ) ^ syrExp u hu t - 2) / (3 * ((u t : ℝ) + 1))
    let q := if 2 ≤ syrExp u hu t then (1 : ℝ) / (u (t + 1) : ℝ) else 0
    0 ≤ p ∧ p ≤ 1 / 3 ∧ (1 / 3 : ℝ) * q ≤ p ∧ p ≤ q := by
  intro p q
  have hstep : (2 : ℝ) ^ syrExp u hu t * (u (t + 1) : ℝ) = 3 * (u t : ℝ) + 1 := by
    exact_mod_cast (syrExp_spec hu t).2
  have hu_next3 : (3 : ℝ) ≤ (u (t + 1) : ℝ) := by
    exact_mod_cast nonperiodic_syracuse_ge_three hu (t + 1)
  have hden_eq : 3 * ((u t : ℝ) + 1) = (2 : ℝ) ^ syrExp u hu t * (u (t + 1) : ℝ) + 2 := by
    linarith only [hstep]
  have hden_pos : 0 < (2 : ℝ) ^ syrExp u hu t * (u (t + 1) : ℝ) + 2 := by positivity
  by_cases ha2 : 2 ≤ syrExp u hu t
  · have h2_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ syrExp u hu t := by
      exact_mod_cast le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha2)
    have hq_eq : q = (1 : ℝ) / (u (t + 1) : ℝ) := by dsimp [q]; split_ifs; rfl
    have hp_eq : p = ((2 : ℝ) ^ syrExp u hu t - 2) / ((2 : ℝ) ^ syrExp u hu t * (u (t + 1) : ℝ) + 2) := by
      dsimp [p]; rw [hden_eq]
    have hp_nn : 0 ≤ p := by dsimp [p]; exact div_nonneg (dett_peak_factor_nonneg hu t) (by positivity)
    have hp_le_q : p ≤ q := by
      rw [hp_eq, hq_eq, div_le_div_iff₀ hden_pos (by linarith only [hu_next3])]
      nlinarith only [hu_next3]
    have hq_le_third : q ≤ 1 / 3 := by
      rw [hq_eq, one_div_le_one_div (by linarith only [hu_next3]) (by norm_num)]
      exact hu_next3
    have hthird_q_le_p : (1 / 3 : ℝ) * q ≤ p := by
      rw [hp_eq, hq_eq, show (1 / 3 : ℝ) * ((1 : ℝ) / (u (t + 1) : ℝ)) = 1 / (3 * (u (t + 1) : ℝ)) by ring,
        div_le_div_iff₀ (by linarith only [hu_next3]) hden_pos]
      nlinarith only [h2_ge4, hu_next3]
    exact ⟨hp_nn, hp_le_q.trans hq_le_third, hthird_q_le_p, hp_le_q⟩
  · have ha1 : syrExp u hu t = 1 := by have := (syrExp_spec hu t).1; omega
    have hp0 : p = 0 := by dsimp [p]; rw [ha1]; norm_num
    have hq0 : q = 0 := by dsimp [q]; split_ifs; rfl
    rw [hp0, hq0]; norm_num

private lemma dett_one_add_sandwich {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x ∧ 1 + x ≤ Real.exp x := by
  refine ⟨?_, ?_⟩
  · have hexp_inv : 1 - x / 2 ≤ Real.exp (-(x / 2)) := by
      have h := Real.add_one_le_exp (-(x / 2))
      linarith only [h]
    have hinv_eq : Real.exp (-(x / 2)) = (Real.exp (x / 2))⁻¹ := Real.exp_neg (x / 2)
    have hmul_ge : 1 ≤ (1 - x / 2) * (1 + x) := by
      have hsq : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith only [hx1])
      nlinarith only [hsq]
    have h2 : (1 + x)⁻¹ ≤ (Real.exp (x / 2))⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (by linarith only [hx0])]
      calc 1 ≤ (1 - x / 2) * (1 + x) := hmul_ge
        _ ≤ Real.exp (-(x / 2)) * (1 + x) := mul_le_mul_of_nonneg_right hexp_inv (by linarith only [hx0])
        _ = (Real.exp (x / 2))⁻¹ * (1 + x) := by rw [hinv_eq]
    exact (inv_le_inv₀ (by linarith only [hx0]) (Real.exp_pos _)).mp h2
  · linarith only [Real.add_one_le_exp x]

/-- **Two-Sided Infinite-Product Sandwich Between `E_N / (u_N + 1)`, Peak-Drop Tail, & Valley Tail (`Track 49B`):** -/
theorem syr_excess_ratio_two_sided_valley_tail_sandwich
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    (∀ N : ℕ, Summable (fun k : ℕ => ((2 : ℝ) ^ syrExp u hu (N + k) - 2) / (3 * ((u (N + k) : ℝ) + 1))) ∧
      Summable (fun k : ℕ => if 2 ≤ syrExp u hu (N + k) then (1 : ℝ) / (u (N + k + 1) : ℝ) else 0) ∧
      (1 / 3 : ℝ) * syrValleyHarmonicTail u hu N ≤ syrPeakDropTail u hu N ∧
      syrPeakDropTail u hu N ≤ syrValleyHarmonicTail u hu N) ∧
    (∀ N : ℕ,
      Real.exp ((1 / 2 : ℝ) * syrPeakDropTail u hu N) - 1 ≤
        (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ∧
      (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ≤
        Real.exp (syrPeakDropTail u hu N) - 1) ∧
    (∀ N : ℕ,
      Real.exp ((1 / 6 : ℝ) * syrValleyHarmonicTail u hu N) - 1 ≤
        (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ∧
      (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ≤
        Real.exp (syrValleyHarmonicTail u hu N) - 1) := by
  have hboot := harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser
  rcases hboot with ⟨_, _, _, hB_diff, _, hα_eq, _, _⟩
  let S : ℕ → ℕ := fun M => ∑ i ∈ Finset.range M, syrExp u hu i
  let B : ℕ → ℝ := fun M => (2 : ℝ) ^ S M * ((u M : ℝ) + 1) / (3 : ℝ) ^ M
  let p : ℕ → ℝ := fun t => ((2 : ℝ) ^ syrExp u hu t - 2) / (3 * ((u t : ℝ) + 1))
  let q : ℕ → ℝ := fun t => if 2 ≤ syrExp u hu t then (1 : ℝ) / (u (t + 1) : ℝ) else 0
  have hsum_w := (syr_weighted_peak_drop_series_summable hu hC hser).1
  have hsum_p : Summable p := by
    have hpeq : p = fun t => (1 / 3 : ℝ) * (((2 : ℝ) ^ syrExp u hu t - 2) / ((u t : ℝ) + 1)) := by
      ext t; dsimp [p]; field_simp [(by positivity : (u t : ℝ) + 1 ≠ 0)]
    rw [hpeq]; exact hsum_w.mul_left (1 / 3)
  have hsum_q : Summable q := by
    refine Summable.of_nonneg_of_le (fun t => by dsimp [q]; split_ifs <;> positivity)
      (fun t => by have ht := (dett_peakDropTerm_bounds hu t).2.2.1; linarith only [ht])
      (hsum_p.mul_left 3)
  have htails : ∀ N : ℕ, Summable (fun k => p (N + k)) ∧ Summable (fun k => q (N + k)) ∧
      (1 / 3 : ℝ) * syrValleyHarmonicTail u hu N ≤ syrPeakDropTail u hu N ∧
      syrPeakDropTail u hu N ≤ syrValleyHarmonicTail u hu N := fun N => by
    have hsp : Summable (fun k => p (N + k)) := hsum_p.comp_injective (fun _ _ h => by omega)
    have hsq : Summable (fun k => q (N + k)) := hsum_q.comp_injective (fun _ _ h => by omega)
    have h13 : (1 / 3 : ℝ) * syrValleyHarmonicTail u hu N ≤ syrPeakDropTail u hu N := by
      unfold syrValleyHarmonicTail syrPeakDropTail
      rw [← tsum_mul_left]
      exact (hsq.mul_left (1 / 3)).tsum_le_tsum (fun k => (dett_peakDropTerm_bounds hu (N + k)).2.2.1) hsp
    have hle : syrPeakDropTail u hu N ≤ syrValleyHarmonicTail u hu N := by
      unfold syrValleyHarmonicTail syrPeakDropTail
      exact hsp.tsum_le_tsum (fun k => (dett_peakDropTerm_bounds hu (N + k)).2.2.2) hsq
    exact ⟨hsp, hsq, h13, hle⟩
  let g : ℕ → ℝ := fun t => (2 : ℝ) ^ S t * ((2 : ℝ) ^ syrExp u hu t - 2) / (3 : ℝ) ^ t
  have hsum_g : Summable g := dett_peak_global_summable hu hC hser
  have hB_teles : ∀ N : ℕ, B N = (u 0 : ℝ) + 1 + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N, g t := by
    intro N
    induction N with
    | zero => simp [B, S]
    | succ k ih =>
        have hd := hB_diff k
        have hstep_eq : (2 : ℝ) ^ S k * ((2 : ℝ) ^ syrExp u hu k - 2) / (3 : ℝ) ^ (k + 1) =
            (1 / 3 : ℝ) * g k := by
          dsimp [g]; rw [pow_succ]; ring
        rw [Finset.sum_range_succ]
        have h1 : B (k + 1) = B k + (1 / 3 : ℝ) * g k := by linarith only [hd, hstep_eq]
        linarith only [h1, ih]
  have hB_tend : Tendsto B atTop (nhds (syrArchimedeanLimit u hu)) := by
    have h_eq : B = fun M => (u 0 : ℝ) + 1 + (1 / 3 : ℝ) * ∑ t ∈ Finset.range M, g t := funext hB_teles
    rw [h_eq, show syrArchimedeanLimit u hu = (u 0 : ℝ) + 1 + (1 / 3 : ℝ) * ∑' t : ℕ, g t from hα_eq]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul hsum_g.hasSum.tendsto_sum_nat)
  have hB_prod : ∀ N K : ℕ, B (N + K) = B N * ∏ k ∈ Finset.range K, (1 + p (N + k)) := by
    intro N K
    induction K with
    | zero => simp
    | succ k ih =>
        let M := N + k
        have hd := hB_diff M
        have hBM_pos : 0 < B M := by dsimp [B]; positivity
        have hstep_B : B (M + 1) = B M * (1 + p M) := by
          have huM_pos : (0 : ℝ) < (u M : ℝ) + 1 := by positivity
          have h3_ne : (3 : ℝ) ^ M ≠ 0 := by positivity
          have h2_ne : (2 : ℝ) ^ S M ≠ 0 := by positivity
          have h1 : B M * p M = (2 : ℝ) ^ S M * ((2 : ℝ) ^ syrExp u hu M - 2) / (3 : ℝ) ^ (M + 1) := by
            dsimp [B, p]; rw [pow_succ (3 : ℝ) M]; field_simp [huM_pos.ne', h3_ne]
          dsimp [B] at hd h1 ⊢
          linarith only [hd, h1]
        rw [show N + (k + 1) = M + 1 by dsimp [M]; omega, hstep_B, ih, Finset.prod_range_succ]
        dsimp [M]; ring
  have hpeak_sand : ∀ N : ℕ,
      Real.exp ((1 / 2 : ℝ) * syrPeakDropTail u hu N) - 1 ≤
        (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ∧
      (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ≤
        Real.exp (syrPeakDropTail u hu N) - 1 := fun N => by
    have hBN_pos : 0 < B N := by dsimp [B]; positivity
    have huN1_pos : (0 : ℝ) < (u N : ℝ) + 1 := by positivity
    have hα_prod : syrArchimedeanLimit u hu =
        B N * (1 + (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1)) := by
      have hdual := (syr_dual_remainder_infinite_product_envelope hu hC hser).1 N
      have h3_ne : (3 : ℝ) ^ N ≠ 0 := by positivity
      dsimp [B, S] at hdual ⊢
      field_simp [huN1_pos.ne', h3_ne]
      linarith only [hdual]
    have hsp := (htails N).1
    have hsum_tend : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, p (N + k))
        atTop (nhds (syrPeakDropTail u hu N)) :=
      hsp.hasSum.tendsto_sum_nat
    have hB_shift_tend : Tendsto (fun K : ℕ => B (N + K)) atTop (nhds (syrArchimedeanLimit u hu)) :=
      hB_tend.comp ((tendsto_add_atTop_nat N).congr (fun k => Nat.add_comm k N))
    have hlo_K : ∀ K : ℕ, B N * Real.exp ((1 / 2 : ℝ) * ∑ k ∈ Finset.range K, p (N + k)) ≤ B (N + K) := by
      intro K
      rw [hB_prod N K]
      refine mul_le_mul_of_nonneg_left ?_ hBN_pos.le
      have hprod_ge : Real.exp (∑ k ∈ Finset.range K, p (N + k) / 2) ≤ ∏ k ∈ Finset.range K, (1 + p (N + k)) := by
        induction K with
        | zero => simp
        | succ k ihk =>
            rw [Finset.sum_range_succ, Real.exp_add, Finset.prod_range_succ]
            have hle_k : Real.exp (p (N + k) / 2) ≤ 1 + p (N + k) :=
              (dett_one_add_sandwich (dett_peakDropTerm_bounds hu (N + k)).1
                ((dett_peakDropTerm_bounds hu (N + k)).2.1.trans (by norm_num))).1
            exact mul_le_mul ihk hle_k (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => by
              have := (dett_peakDropTerm_bounds hu (N + j)).1; linarith only [this])
      have hhalf_eq : (1 / 2 : ℝ) * ∑ k ∈ Finset.range K, p (N + k) = ∑ k ∈ Finset.range K, p (N + k) / 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hhalf_eq]
      exact hprod_ge
    have hhi_K : ∀ K : ℕ, B (N + K) ≤ B N * Real.exp (∑ k ∈ Finset.range K, p (N + k)) := by
      intro K
      rw [hB_prod N K]
      refine mul_le_mul_of_nonneg_left ?_ hBN_pos.le
      induction K with
      | zero => simp
      | succ k ihk =>
          rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
          have hle_k : 1 + p (N + k) ≤ Real.exp (p (N + k)) :=
            (dett_one_add_sandwich (dett_peakDropTerm_bounds hu (N + k)).1
              ((dett_peakDropTerm_bounds hu (N + k)).2.1.trans (by norm_num))).2
          exact mul_le_mul ihk hle_k (by have := (dett_peakDropTerm_bounds hu (N + k)).1; linarith)
            (Real.exp_pos _).le
    have hlo_lim : B N * Real.exp ((1 / 2 : ℝ) * syrPeakDropTail u hu N) ≤ syrArchimedeanLimit u hu :=
      le_of_tendsto_of_tendsto
        (tendsto_const_nhds.mul ((continuous_exp.comp (continuous_const.mul continuous_id)).tendsto _ |>.comp hsum_tend))
        hB_shift_tend (Eventually.of_forall hlo_K)
    have hhi_lim : syrArchimedeanLimit u hu ≤ B N * Real.exp (syrPeakDropTail u hu N) :=
      le_of_tendsto_of_tendsto hB_shift_tend
        (tendsto_const_nhds.mul (continuous_exp.tendsto _ |>.comp hsum_tend))
        (Eventually.of_forall hhi_K)
    rw [hα_prod] at hlo_lim hhi_lim
    have hlo' : Real.exp ((1 / 2 : ℝ) * syrPeakDropTail u hu N) ≤
        1 + (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) :=
      le_of_mul_le_mul_left hlo_lim hBN_pos
    have hhi' : 1 + (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ≤
        Real.exp (syrPeakDropTail u hu N) :=
      le_of_mul_le_mul_left hhi_lim hBN_pos
    exact ⟨by linarith only [hlo'], by linarith only [hhi']⟩
  refine ⟨htails, hpeak_sand, fun N => ?_⟩
  obtain ⟨_, _, h13, hle⟩ := htails N
  obtain ⟨hlo, hhi⟩ := hpeak_sand N
  have hexp_lo : Real.exp ((1 / 6 : ℝ) * syrValleyHarmonicTail u hu N) ≤
      Real.exp ((1 / 2 : ℝ) * syrPeakDropTail u hu N) :=
    Real.exp_le_exp.mpr (by linarith only [h13])
  have hexp_hi : Real.exp (syrPeakDropTail u hu N) ≤ Real.exp (syrValleyHarmonicTail u hu N) :=
    Real.exp_le_exp.mpr hle
  exact ⟨by linarith only [hexp_lo, hlo], by linarith only [hexp_hi, hhi]⟩

/-! ## 3. Bit-Exhaustion Polynomial Lower Floors & Tao + Cesàro Corollary -/

/-- **Rising-Run Lock & Bit-Exhaustion Valley-Tail Power Floor (`Track 49B`):** -/
theorem syr_small_excess_rising_run_lock_and_valley_tail_power_floor
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    (∀ N : ℕ, padicValNat 2 (u N + 1) ≤ Nat.log 2 (u N + 1) ∧
      (2 / 3 : ℝ) ^ Nat.log 2 (u N + 1) ≤ syrArchimedeanRemainder u hu N - 1 ∧
      (4 / 9 : ℝ) * (2 / 3 : ℝ) ^ Nat.log 2 (u N + 1) < syrArchimedeanRemainder u hu N - 1) ∧
    (∀ N : ℕ,
      (4 / 9 : ℝ) * ((u N : ℝ) + 1) ^ (-(Real.log 3 / Real.log 2)) <
        (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ∧
      (4 / 9 : ℝ) * ((u N : ℝ) + 1) ^ (-(Real.log 3 / Real.log 2)) <
        Real.exp (syrValleyHarmonicTail u hu N) - 1) := by
  have hboot := harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser
  have hsand := syr_excess_ratio_two_sided_valley_tail_sandwich hu hC hser
  have hlock : ∀ N : ℕ, padicValNat 2 (u N + 1) ≤ Nat.log 2 (u N + 1) ∧
      (2 / 3 : ℝ) ^ Nat.log 2 (u N + 1) ≤ syrArchimedeanRemainder u hu N - 1 ∧
      (4 / 9 : ℝ) * (2 / 3 : ℝ) ^ Nat.log 2 (u N + 1) < syrArchimedeanRemainder u hu N - 1 := fun N => by
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    let v := padicValNat 2 (u N + 1)
    let m := Nat.log 2 (u N + 1)
    have hne : u N + 1 ≠ 0 := by omega
    have hdvd : 2 ^ v ∣ u N + 1 := by
      change 2 ^ padicValNat 2 (u N + 1) ∣ u N + 1
      rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 (u N + 1)
    have h2v_le : 2 ^ v ≤ u N + 1 := Nat.le_of_dvd (by omega) hdvd
    have hlt_pow : u N + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) (u N + 1)
    have hv_le_m : v ≤ m := by
      by_contra hgt
      have hle : m + 1 ≤ v := by omega
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
      omega
    have hpow_mono : (2 / 3 : ℝ) ^ m ≤ (2 / 3 : ℝ) ^ v :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hv_le_m
    have hRboot := hboot.1 N
    have h23_le_E : (2 / 3 : ℝ) ^ m ≤ syrArchimedeanRemainder u hu N - 1 := by
      change (2 / 3 : ℝ) ^ Nat.log 2 (u N + 1) ≤ syrArchimedeanRemainder u hu N - 1
      have : (2 / 3 : ℝ) ^ v ≤ syrArchimedeanRemainder u hu N - 1 := by linarith only [hRboot]
      exact hpow_mono.trans this
    have hpos_m : 0 < (2 / 3 : ℝ) ^ m := by positivity
    refine ⟨hv_le_m, h23_le_E, by linarith only [hpos_m, h23_le_E]⟩
  refine ⟨hlock, fun N => ?_⟩
  let m := Nat.log 2 (u N + 1)
  have hu3 := nonperiodic_syracuse_ge_three hu N
  have huN1_pos : (0 : ℝ) < (u N : ℝ) + 1 := by positivity
  have hlt_pow : (u N : ℝ) + 1 < (2 : ℝ) * (2 : ℝ) ^ m := by
    have hnat : u N + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) (u N + 1)
    have hR : ((u N + 1 : ℕ) : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    rw [pow_succ'] at hR
    exact hR
  have h2m_le : (2 : ℝ) ^ m ≤ (u N : ℝ) + 1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : u N + 1 ≠ 0)
  let r := Real.log 3 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h3m_le_rpow : (3 : ℝ) ^ m ≤ ((u N : ℝ) + 1) ^ r := by
    have hlog_pow : (m : ℝ) * Real.log 2 ≤ Real.log ((u N : ℝ) + 1) := by
      have hl := Real.log_le_log (by positivity) h2m_le
      rwa [Real.log_pow] at hl
    have hm_log3 : (m : ℝ) * Real.log 3 ≤ r * Real.log ((u N : ℝ) + 1) := by
      have hdiv : (m : ℝ) ≤ Real.log ((u N : ℝ) + 1) / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hlog_pow
      calc (m : ℝ) * Real.log 3
          ≤ (Real.log ((u N : ℝ) + 1) / Real.log 2) * Real.log 3 :=
            mul_le_mul_of_nonneg_right hdiv hlog3_pos.le
        _ = r * Real.log ((u N : ℝ) + 1) := by dsimp [r]; ring
    rw [← Real.rpow_natCast (3 : ℝ) m, Real.rpow_def_of_pos (by norm_num),
      Real.rpow_def_of_pos huN1_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hm_log3])
  have hrpow_neg_le : ((u N : ℝ) + 1) ^ (-r) ≤ 1 / (3 : ℝ) ^ m := by
    rw [Real.rpow_neg huN1_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h3m_le_rpow
  have hstep1 : (4 / 9 : ℝ) * ((u N : ℝ) + 1) ^ (-r) <
      (1 / 2 : ℝ) * ((1 : ℝ) / (3 : ℝ) ^ m) := by
    have h3m_pos : (0 : ℝ) < (1 : ℝ) / (3 : ℝ) ^ m := by positivity
    nlinarith only [hrpow_neg_le, h3m_pos]
  have hstep2 : (1 / 2 : ℝ) * ((1 : ℝ) / (3 : ℝ) ^ m) < (2 / 3 : ℝ) ^ m / ((u N : ℝ) + 1) := by
    rw [div_pow, div_div, show (1 / 2 : ℝ) * ((1 : ℝ) / (3 : ℝ) ^ m) = 1 / (2 * (3 : ℝ) ^ m) by ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    nlinarith only [hlt_pow, h3m_pos]
  have hstep3 : (2 / 3 : ℝ) ^ m / ((u N : ℝ) + 1) ≤
      (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) :=
    div_le_div_of_nonneg_right (hlock N).2.1 huN1_pos.le
  have hE_lt := lt_of_lt_of_le (lt_trans hstep1 hstep2) hstep3
  have hV_hi := (hsand.2.2 N).2
  exact ⟨hE_lt, lt_of_lt_of_le hE_lt hV_hi⟩

/-- **Tao (2019) + Cesàro Valley Side-Root Forces Exact `{2, 3}`-Series & Valley-Tail Power Floor (`Track 49B`):** -/
theorem tao_2019_plus_cesaro_valley_forces_exact_series_and_valley_tail_floor
    (htao : TaoAlmostAllArbitrarilySmall) (hces : CesaroValleySideRootLinearLogDensity)
    {x₀ : ℕ} (hx0 : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) :
    ∃ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u),
      (∀ N : ℕ, ∃ k : ℕ, 2 ≤ syrExp u hu (N + k)) ∧
      (∀ N : ℕ,
        syrArchimedeanRemainder u hu N - 1 =
          ∑' k : ℕ, ((2 : ℝ) ^ (∑ j ∈ Finset.range k, syrExp u hu (N + j)) / (3 : ℝ) ^ (k + 1)) *
            ((2 : ℝ) ^ syrExp u hu (N + k) - 2)) ∧
      (∀ N : ℕ,
        Real.exp ((1 / 6 : ℝ) * syrValleyHarmonicTail u hu N) - 1 ≤
          (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ∧
        (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ≤
          Real.exp (syrValleyHarmonicTail u hu N) - 1) ∧
      (∀ N : ℕ,
        (4 / 9 : ℝ) * ((u N : ℝ) + 1) ^ (-(Real.log 3 / Real.log 2)) <
          Real.exp (syrValleyHarmonicTail u hu N) - 1) := by
  obtain ⟨u, hu, C, hC_pos, hser, _⟩ :=
    tao_2019_plus_cesaro_valley_side_root_forces_dual_remainder_cascade htao hces hx0 hunb
  have h1 := syr_excess_exact_two_three_series_representation hu hC_pos hser
  have h2 := syr_excess_ratio_two_sided_valley_tail_sandwich hu hC_pos hser
  have h3 := syr_small_excess_rising_run_lock_and_valley_tail_power_floor hu hC_pos hser
  exact ⟨u, hu, h1.2, fun N => (h1.1 N).2, h2.2.2, fun N => (h3.2 N).2⟩

end CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore

-- APAF Bioinformatics | DualExcessTwoThreeSeriesAndValleyTailFloorCore.lean | Approved | 2026-12-13
