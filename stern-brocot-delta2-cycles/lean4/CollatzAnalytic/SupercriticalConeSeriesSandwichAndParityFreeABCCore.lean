/-
Supercritical {2, 3}-Cone Series Two-Sided [3/4, exp(V_N)] Sandwich,
Disjoint Multi-Slice Cone-Exit Wu / OpenAI Summability, Eternal-Cone Automatic
Tail-Record Wu Gap, and Parity-Free Unshifted EffectiveABC (#447)
-/

import CollatzAnalytic.SupercriticalConeExitTelescopingAndWuPeriodHorizonCore
import CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
import CollatzAnalytic.TwoLogWuPadeKappa9
import CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore
import CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore

namespace CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore

open CollatzAnalytic
open CollatzAnalytic.SupercriticalConeExitTelescopingAndWuPeriodHorizonCore
open CollatzAnalytic.SupercriticalEternalConeDifferenceCapAndSubspaceCore
open CollatzAnalytic.SupercriticalBallotConeDichotomyAndEffectiveABCCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore
open CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore
open CollatzAnalytic.TwoLogWuPadeKappa9

/-- Full tail harmonic sum `H_N(u) := ∑'_{k = 0}^∞ 1 / u(N + k + 1)`. -/
noncomputable def syrFullHarmonicTail (u : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑' k : ℕ, 1 / (u (N + k + 1) : ℝ)

/-- Partial exponent sum `ΔS_K(N) = ∑_{j=0}^{K-1} syrExp u hu (N + j)`. -/
noncomputable def syrDeltaS {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, syrExp u hu (N + j)

private lemma syrValleyHarmonicTail_nonneg {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (N : ℕ) : 0 ≤ syrValleyHarmonicTail u hu N := by
  unfold syrValleyHarmonicTail
  apply tsum_nonneg
  intro k
  split_ifs <;> positivity

private lemma syrValleyHarmonicTail_antitone {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {C : ℝ} (hC : 0 < C) (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, 1 / (u t : ℝ) ≤ C)
    {N M : ℕ} (hNM : N ≤ M) :
    syrValleyHarmonicTail u hu M ≤ syrValleyHarmonicTail u hu N := by
  have hs := ((syr_excess_ratio_two_sided_valley_tail_sandwich hu hC hser).1 N).2.1
  have hsplit : syrValleyHarmonicTail u hu N =
      (∑ k ∈ Finset.range (M - N),
        if 2 ≤ syrExp u hu (N + k) then 1 / (u (N + k + 1) : ℝ) else 0) +
        syrValleyHarmonicTail u hu M := by
    unfold syrValleyHarmonicTail
    rw [← hs.sum_add_tsum_nat_add (M - N)]
    congr 1
    apply tsum_congr
    intro k
    have hidx : N + (k + (M - N)) = M + k := by omega
    rw [hidx]
  have hfin_nn : 0 ≤ ∑ k ∈ Finset.range (M - N),
      if 2 ≤ syrExp u hu (N + k) then 1 / (u (N + k + 1) : ℝ) else 0 :=
    Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  linarith

private lemma syrExp_spec {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) :
    1 ≤ syrExp u hu t ∧ 2 ^ syrExp u hu t * u (t + 1) = 3 * u t + 1 :=
  (hu.2.2 t).choose_spec

private lemma three_pow_succ_le_two_pow_deltaS_succ
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N K : ℕ) :
    3 ^ K * (u N + 1) ≤ 2 ^ syrDeltaS hu N K * (u (N + K) + 1) := by
  induction K with
  | zero => simp [syrDeltaS]
  | succ K ih =>
      obtain ⟨ha1, haeq⟩ := syrExp_spec hu (N + K)
      have h2a : 2 ≤ 2 ^ syrExp u hu (N + K) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ syrExp u hu (N + K) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha1
      have hstep : 3 * (u (N + K) + 1) ≤ 2 ^ syrExp u hu (N + K) * (u (N + K + 1) + 1) := by
        calc 3 * (u (N + K) + 1) = (3 * u (N + K) + 1) + 2 := by ring
          _ ≤ 2 ^ syrExp u hu (N + K) * u (N + K + 1) + 2 ^ syrExp u hu (N + K) := by omega
          _ = 2 ^ syrExp u hu (N + K) * (u (N + K + 1) + 1) := by ring
      have hΔS : syrDeltaS hu N (K + 1) = syrDeltaS hu N K + syrExp u hu (N + K) := by
        unfold syrDeltaS; rw [Finset.sum_range_succ]
      rw [hΔS, pow_add, pow_succ, show N + (K + 1) = N + K + 1 by omega]
      calc 3 ^ K * 3 * (u N + 1) = 3 * (3 ^ K * (u N + 1)) := by ring
        _ ≤ 3 * (2 ^ syrDeltaS hu N K * (u (N + K) + 1)) := Nat.mul_le_mul_left 3 ih
        _ = 2 ^ syrDeltaS hu N K * (3 * (u (N + K) + 1)) := by ring
        _ ≤ 2 ^ syrDeltaS hu N K * (2 ^ syrExp u hu (N + K) * (u (N + K + 1) + 1)) :=
            Nat.mul_le_mul_left _ hstep
        _ = 2 ^ (syrDeltaS hu N K + syrExp u hu (N + K)) * (u (N + K + 1) + 1) := by
            rw [pow_add, mul_assoc]

private lemma syrFullHarmonicTail_summable {u : ℕ → ℕ} (_hu : IsNonperiodicSyracuseOrbit u)
    {C : ℝ} (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, 1 / (u t : ℝ) ≤ C) (N : ℕ) :
    Summable (fun k : ℕ => 1 / (u (N + k + 1) : ℝ)) := by
  refine summable_of_sum_range_le (c := C) (fun k => by positivity) (fun m => ?_)
  have hinj :
      ∑ k ∈ Finset.range m, 1 / (u (N + k + 1) : ℝ) =
        ∑ t ∈ Finset.Icc (N + 1) (N + m), 1 / (u t : ℝ) := by
    refine Finset.sum_bij (fun k _ => N + k + 1)
      (fun k hk => by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ _ k₂ _ h => by omega)
      (fun t ht => ⟨t - (N + 1), by simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢; omega, by
        simp only [Finset.mem_Icc] at ht; omega⟩)
      (fun _ _ => rfl)
  rw [hinj]
  have hsub : Finset.Icc (N + 1) (N + m) ⊆ Finset.Icc 1 (N + m) := by
    intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (hser (N + m))

private lemma point_cone_ratio_bounds {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {C : ℝ} (hC : 0 < C) (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, 1 / (u t : ℝ) ≤ C)
    (N k : ℕ) :
    (3 / 4 : ℝ) * (((u N : ℝ) + 1) / (u (N + k + 1) : ℝ)) ≤
        (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) ∧
      (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) ≤
        Real.exp (syrValleyHarmonicTail u hu N) * (((u N : ℝ) + 1) / (u (N + k + 1) : ℝ)) := by
  have hu5 : 5 ≤ u (N + k + 1) := orbit_ge_five_of_one_le hu (by omega : 1 ≤ N + k + 1)
  have hu1_pos : (0 : ℝ) < (u (N + k + 1) : ℝ) := by exact_mod_cast (by omega : 0 < u (N + k + 1))
  have hnat_lb := three_pow_succ_le_two_pow_deltaS_succ hu N (k + 1)
  have hr_lb : (3 : ℝ) ^ (k + 1) * ((u N : ℝ) + 1) ≤
      (2 : ℝ) ^ syrDeltaS hu N (k + 1) * ((u (N + k + 1) : ℝ) + 1) := by
    exact_mod_cast hnat_lb
  have h43 : (u (N + k + 1) : ℝ) + 1 ≤ (4 / 3 : ℝ) * (u (N + k + 1) : ℝ) := by
    have h5r : (5 : ℝ) ≤ (u (N + k + 1) : ℝ) := by exact_mod_cast hu5
    linarith
  have hlb : (3 / 4 : ℝ) * (((u N : ℝ) + 1) / (u (N + k + 1) : ℝ)) ≤
      (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) := by
    have hdiv1 : ((u N : ℝ) + 1) / ((u (N + k + 1) : ℝ) + 1) ≤
        (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hdiv2 : (3 / 4 : ℝ) * (((u N : ℝ) + 1) / (u (N + k + 1) : ℝ)) ≤
        ((u N : ℝ) + 1) / ((u (N + k + 1) : ℝ) + 1) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have : (3 / 4 : ℝ) * ((u N : ℝ) + 1) * ((u (N + k + 1) : ℝ) + 1) ≤
          ((u N : ℝ) + 1) * (u (N + k + 1) : ℝ) := by
        nlinarith [h43, (show (0 : ℝ) ≤ (u N : ℝ) + 1 by positivity)]
      linarith
    exact hdiv2.trans hdiv1
  have htel := supercritical_finite_slice_valley_tail_telescoping hu hC hser N (k + 1)
  have hV_nn : 0 ≤ syrValleyHarmonicTail u hu (N + k + 1) :=
    syrValleyHarmonicTail_nonneg hu (N + k + 1)
  have hlog_bd :
      Real.log (((2 : ℝ) ^ syrDeltaS hu N (k + 1) * ((u (N + k + 1) : ℝ) + 1)) /
          ((3 : ℝ) ^ (k + 1) * ((u N : ℝ) + 1))) ≤ syrValleyHarmonicTail u hu N := by
    have harg_eq :
        ((2 : ℝ) ^ syrDeltaS hu N (k + 1) * ((u (N + k + 1) : ℝ) + 1)) /
            ((3 : ℝ) ^ (k + 1) * ((u N : ℝ) + 1)) =
          ((2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1)) *
            (((u (N + k + 1) : ℝ) + 1) / ((u N : ℝ) + 1)) := by
      have hden_ne : (3 : ℝ) ^ (k + 1) * ((u N : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hden_ne]
    rw [harg_eq, Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [show N + (k + 1) = N + k + 1 by omega] at htel
    dsimp only [syrDeltaS]
    linarith [htel, hV_nn]
  have hexp_bd :
      ((2 : ℝ) ^ syrDeltaS hu N (k + 1) * ((u (N + k + 1) : ℝ) + 1)) /
          ((3 : ℝ) ^ (k + 1) * ((u N : ℝ) + 1)) ≤ Real.exp (syrValleyHarmonicTail u hu N) := by
    calc ((2 : ℝ) ^ syrDeltaS hu N (k + 1) * ((u (N + k + 1) : ℝ) + 1)) /
            ((3 : ℝ) ^ (k + 1) * ((u N : ℝ) + 1))
        = Real.exp (Real.log (((2 : ℝ) ^ syrDeltaS hu N (k + 1) * ((u (N + k + 1) : ℝ) + 1)) /
            ((3 : ℝ) ^ (k + 1) * ((u N : ℝ) + 1)))) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (syrValleyHarmonicTail u hu N) := Real.exp_le_exp.mpr hlog_bd
  have hub : (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) ≤
      Real.exp (syrValleyHarmonicTail u hu N) * (((u N : ℝ) + 1) / (u (N + k + 1) : ℝ)) := by
    have hmul : (2 : ℝ) ^ syrDeltaS hu N (k + 1) * ((u (N + k + 1) : ℝ) + 1) ≤
        Real.exp (syrValleyHarmonicTail u hu N) * ((3 : ℝ) ^ (k + 1) * ((u N : ℝ) + 1)) :=
      (div_le_iff₀ (by positivity)).mp hexp_bd
    have hlt_u : (2 : ℝ) ^ syrDeltaS hu N (k + 1) * (u (N + k + 1) : ℝ) ≤
        Real.exp (syrValleyHarmonicTail u hu N) * ((3 : ℝ) ^ (k + 1) * ((u N : ℝ) + 1)) := by
      have : (2 : ℝ) ^ syrDeltaS hu N (k + 1) * (u (N + k + 1) : ℝ) ≤
          (2 : ℝ) ^ syrDeltaS hu N (k + 1) * ((u (N + k + 1) : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact this.trans hmul
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hu1_pos]
    linarith
  exact ⟨hlb, hub⟩

/-- **Two-Sided `[3/4, exp(V_N)]` Supercritical Cone Series Sandwich & Finite Cone-Exit Cap:**
Inside `∑ 1 / u(t) ≤ C`, `∑'_{k=0}^∞ 2^{ΔS_{k+1}(N)} / 3^{k+1}` is summable and sandwiched
between `(3/4) (u N + 1) H_N(u)` and `exp(V_N) (u N + 1) H_N(u)`, capping the total number
of cone-exit horizons `3^K ≤ 2^{ΔS_K(N)}` and forcing an eternal cone whenever the upper
cap falls below `1`. -/
theorem supercritical_cone_ratio_series_two_sided_sandwich
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, 1 / (u t : ℝ) ≤ C) (N : ℕ) :
    Summable (fun k : ℕ => (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1)) ∧
    ((3 / 4 : ℝ) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N ≤
      ∑' k : ℕ, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1)) ∧
    (∑' k : ℕ, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) ≤
      Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N) ∧
    (∀ S : Finset ℕ, (∀ k ∈ S, 3 ^ (k + 1) ≤ 2 ^ syrDeltaS hu N (k + 1)) →
      (S.card : ℝ) ≤
        Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N) ∧
    (Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N < 1 →
      ∀ K : ℕ, 1 ≤ K → 2 ^ syrDeltaS hu N K < 3 ^ K) := by
  have hsH := syrFullHarmonicTail_summable hu hser N
  have hsum_ratio :
      Summable (fun k : ℕ => (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (hsH.mul_left (Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1)))
    have hpt := (point_cone_ratio_bounds hu hC hser N k).2
    have heq : Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * (1 / (u (N + k + 1) : ℝ)) =
        Real.exp (syrValleyHarmonicTail u hu N) * (((u N : ℝ) + 1) / (u (N + k + 1) : ℝ)) := by ring
    rw [heq]; exact hpt
  have hs_lb : (3 / 4 : ℝ) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N ≤
      ∑' k : ℕ, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) := by
    rw [show (3 / 4 : ℝ) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N =
        ∑' k : ℕ, ((3 / 4 : ℝ) * ((u N : ℝ) + 1)) * (1 / (u (N + k + 1) : ℝ)) by
      unfold syrFullHarmonicTail; rw [tsum_mul_left]]
    exact Summable.tsum_le_tsum (fun k => by
        calc (3 / 4 : ℝ) * ((u N : ℝ) + 1) * (1 / (u (N + k + 1) : ℝ))
            = (3 / 4 : ℝ) * (((u N : ℝ) + 1) / (u (N + k + 1) : ℝ)) := by ring
          _ ≤ (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) :=
              (point_cone_ratio_bounds hu hC hser N k).1)
        (hsH.mul_left _) hsum_ratio
  have hs_ub : ∑' k : ℕ, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) ≤
      Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N := by
    rw [show Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N =
        ∑' k : ℕ, (Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1)) *
          (1 / (u (N + k + 1) : ℝ)) by
      unfold syrFullHarmonicTail; rw [tsum_mul_left]]
    exact hsum_ratio.tsum_le_tsum (fun k => by
      calc (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1)
          ≤ Real.exp (syrValleyHarmonicTail u hu N) * (((u N : ℝ) + 1) / (u (N + k + 1) : ℝ)) :=
            (point_cone_ratio_bounds hu hC hser N k).2
        _ = (Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1)) *
              (1 / (u (N + k + 1) : ℝ)) := by ring)
      (hsH.mul_left _)
  have hcap : ∀ S : Finset ℕ, (∀ k ∈ S, 3 ^ (k + 1) ≤ 2 ^ syrDeltaS hu N (k + 1)) →
      (S.card : ℝ) ≤
        Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N := by
    intro S hS
    have h1 : (S.card : ℝ) ≤ ∑ k ∈ S, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) := by
      calc (S.card : ℝ) = ∑ _k ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ S, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            rw [one_le_div (by positivity)]
            exact_mod_cast hS k hk
    have h2 : ∑ k ∈ S, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) ≤
        ∑' k : ℕ, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) :=
      hsum_ratio.sum_le_tsum S (fun k _ => by positivity)
    exact h1.trans (h2.trans hs_ub)
  have het : Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N < 1 →
      ∀ K : ℕ, 1 ≤ K → 2 ^ syrDeltaS hu N K < 3 ^ K := by
    intro hlt1 K hK1
    by_contra hnot
    have hle : 3 ^ ((K - 1) + 1) ≤ 2 ^ syrDeltaS hu N ((K - 1) + 1) := by
      rw [Nat.sub_add_cancel hK1]; omega
    have hcard := hcap {K - 1} (fun k hk => by
      simp only [Finset.mem_singleton] at hk; subst hk; exact hle)
    simp only [Finset.card_singleton, Nat.cast_one] at hcard
    linarith
  exact ⟨hsum_ratio, hs_lb, hs_ub, hcap, het⟩

/-- **Disjoint Multi-Slice Cone-Exit Wu `κ = 9` & OpenAI Family 382 Summability:**
Across any finite non-overlapping chain of tail-record cone-exit slices
`[M i, M i + K i]` (`M (i + 1) ≥ M i + K i`), both `∑_i (ΔS_{K_i})^{-9} ≤ C₉ V_{M 0}`
(`0` extra premises) and `∑_i (ΔS_{K_i})^{-(1 + ε)} ≤ C_ε V_{M 0}` (under OpenAI Family 382)
hold. -/
theorem supercritical_disjoint_cone_exit_wu_and_openai_summability :
    (∃ C₉ : ℝ, 0 < C₉ ∧ ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, 1 / (u t : ℝ) ≤ C) →
      ∀ (m : ℕ) (M K : Fin (m + 1) → ℕ),
        (∀ i : Fin m, M i.castSucc + K i.castSucc ≤ M i.succ) →
        (∀ i : Fin m, 1 ≤ K i.castSucc ∧
          (∀ R : ℕ, M i.castSucc < R → u (M i.castSucc) + 2 ≤ u R) ∧
          3 ^ K i.castSucc < 2 ^ syrDeltaS hu (M i.castSucc) (K i.castSucc)) →
        ∑ i : Fin m, ((syrDeltaS hu (M i.castSucc) (K i.castSucc) : ℝ)) ^ (-(9 : ℝ)) ≤
          C₉ * syrValleyHarmonicTail u hu (M 0)) ∧
    (OpenAILogTwoDivLogThreeExponentTwo → ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
        (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, 1 / (u t : ℝ) ≤ C) →
        ∀ (m : ℕ) (M K : Fin (m + 1) → ℕ),
          (∀ i : Fin m, M i.castSucc + K i.castSucc ≤ M i.succ) →
          (∀ i : Fin m, 1 ≤ K i.castSucc ∧
            (∀ R : ℕ, M i.castSucc < R → u (M i.castSucc) + 2 ≤ u R) ∧
            3 ^ K i.castSucc < 2 ^ syrDeltaS hu (M i.castSucc) (K i.castSucc)) →
          ∑ i : Fin m, ((syrDeltaS hu (M i.castSucc) (K i.castSucc) : ℝ)) ^ (-(1 + ε)) ≤
            C_ε * syrValleyHarmonicTail u hu (M 0)) := by
  have htel_chain : ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
      (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, 1 / (u t : ℝ) ≤ C)
      (m : ℕ) (M K : Fin (m + 1) → ℕ),
      (∀ i : Fin m, M i.castSucc + K i.castSucc ≤ M i.succ) →
      ∑ i : Fin m,
        (syrValleyHarmonicTail u hu (M i.castSucc) -
          syrValleyHarmonicTail u hu (M i.castSucc + K i.castSucc)) ≤
        syrValleyHarmonicTail u hu (M 0) := by
    intro u hu C hC hser m M K hchain
    calc ∑ i : Fin m,
          (syrValleyHarmonicTail u hu (M i.castSucc) -
            syrValleyHarmonicTail u hu (M i.castSucc + K i.castSucc))
        ≤ ∑ i : Fin m,
            (syrValleyHarmonicTail u hu (M i.castSucc) - syrValleyHarmonicTail u hu (M i.succ)) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          linarith [syrValleyHarmonicTail_antitone hu hC hser (hchain i)]
      _ = syrValleyHarmonicTail u hu (M 0) - syrValleyHarmonicTail u hu (M (Fin.last m)) := by
          have hfin_tel :
              ∑ i : Fin m,
                (syrValleyHarmonicTail u hu (M i.castSucc) - syrValleyHarmonicTail u hu (M i.succ)) =
                syrValleyHarmonicTail u hu (M 0) - syrValleyHarmonicTail u hu (M (Fin.last m)) := by
            let g : ℕ → ℝ := fun k =>
              if hk : k ≤ m then syrValleyHarmonicTail u hu (M ⟨k, Nat.lt_succ_of_le hk⟩) else 0
            calc ∑ i : Fin m,
                  (syrValleyHarmonicTail u hu (M i.castSucc) - syrValleyHarmonicTail u hu (M i.succ))
                = ∑ i : Fin m, (g i.val - g (i.val + 1)) := by
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  simp only [g, show i.val ≤ m by omega, ↓reduceDIte,
                    show i.val + 1 ≤ m by omega]
                  rfl
              _ = ∑ k ∈ Finset.range m, (g k - g (k + 1)) :=
                  Fin.sum_univ_eq_sum_range (fun k => g k - g (k + 1)) m
              _ = g 0 - g m := Finset.sum_range_sub' g m
              _ = syrValleyHarmonicTail u hu (M 0) - syrValleyHarmonicTail u hu (M (Fin.last m)) := by
                  simp only [g, Nat.zero_le, ↓reduceDIte, le_rfl]; rfl
          exact hfin_tel
      _ ≤ syrValleyHarmonicTail u hu (M 0) := by
          linarith [syrValleyHarmonicTail_nonneg hu (M (Fin.last m))]
  refine ⟨?_, ?_⟩
  · obtain ⟨C₉, hC₉, hwu⟩ := supercritical_cone_exit_wu_kappa9_and_openai_period_horizons.1
    refine ⟨C₉, hC₉, fun {u} hu {C} hC hser m M K hchain hslices => ?_⟩
    have hterm : ∀ i : Fin m,
        ((syrDeltaS hu (M i.castSucc) (K i.castSucc) : ℝ)) ^ (-(9 : ℝ)) ≤
          C₉ * (syrValleyHarmonicTail u hu (M i.castSucc) -
            syrValleyHarmonicTail u hu (M i.castSucc + K i.castSucc)) := by
      intro i
      obtain ⟨hK1, hrec, hexit⟩ := hslices i
      have hbd := hwu hu hC hser hK1 hrec hexit
      have hΔpos : (0 : ℝ) < (syrDeltaS hu (M i.castSucc) (K i.castSucc) : ℝ) := by
        have : 1 ≤ syrDeltaS hu (M i.castSucc) (K i.castSucc) := by
          have h2 : 2 ^ K i.castSucc < 3 ^ K i.castSucc :=
            Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
          have h2b : 2 ^ K i.castSucc < 2 ^ syrDeltaS hu (M i.castSucc) (K i.castSucc) :=
            h2.trans hexit
          have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2b
          omega
        exact_mod_cast (by omega : 0 < syrDeltaS hu (M i.castSucc) (K i.castSucc))
      rw [Real.rpow_neg hΔpos.le]
      rw [show ((syrDeltaS hu (M i.castSucc) (K i.castSucc) : ℝ) ^ (9 : ℝ)) =
          (syrDeltaS hu (M i.castSucc) (K i.castSucc) : ℝ) ^ (9 : ℕ) by norm_cast]
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      dsimp only [syrDeltaS] at *
      exact hbd
    calc ∑ i : Fin m, ((syrDeltaS hu (M i.castSucc) (K i.castSucc) : ℝ)) ^ (-(9 : ℝ))
        ≤ ∑ i : Fin m, C₉ * (syrValleyHarmonicTail u hu (M i.castSucc) -
            syrValleyHarmonicTail u hu (M i.castSucc + K i.castSucc)) :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ = C₉ * ∑ i : Fin m, (syrValleyHarmonicTail u hu (M i.castSucc) -
            syrValleyHarmonicTail u hu (M i.castSucc + K i.castSucc)) := by
          rw [← Finset.mul_sum]
      _ ≤ C₉ * syrValleyHarmonicTail u hu (M 0) :=
          mul_le_mul_of_nonneg_left (htel_chain hu hC hser m M K hchain) hC₉.le
  · intro hoai ε hε
    obtain ⟨C_ε, hCε, hper⟩ := supercritical_cone_exit_wu_kappa9_and_openai_period_horizons.2 hoai ε hε
    refine ⟨C_ε, hCε, fun {u} hu {C} hC hser m M K hchain hslices => ?_⟩
    have hterm : ∀ i : Fin m,
        ((syrDeltaS hu (M i.castSucc) (K i.castSucc) : ℝ)) ^ (-(1 + ε)) ≤
          C_ε * (syrValleyHarmonicTail u hu (M i.castSucc) -
            syrValleyHarmonicTail u hu (M i.castSucc + K i.castSucc)) := by
      intro i
      obtain ⟨hK1, hrec, hexit⟩ := hslices i
      have hbd := hper hu hC hser hK1 hrec hexit
      have hΔpos : (0 : ℝ) < (syrDeltaS hu (M i.castSucc) (K i.castSucc) : ℝ) := by
        have h2 : 2 ^ K i.castSucc < 3 ^ K i.castSucc :=
          Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
        have h2b : 2 ^ K i.castSucc < 2 ^ syrDeltaS hu (M i.castSucc) (K i.castSucc) := h2.trans hexit
        have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2b
        exact_mod_cast (by omega : 0 < syrDeltaS hu (M i.castSucc) (K i.castSucc))
      rw [Real.rpow_neg hΔpos.le, inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hΔpos _)]
      dsimp only [syrDeltaS] at *
      exact hbd
    calc ∑ i : Fin m, ((syrDeltaS hu (M i.castSucc) (K i.castSucc) : ℝ)) ^ (-(1 + ε))
        ≤ ∑ i : Fin m, C_ε * (syrValleyHarmonicTail u hu (M i.castSucc) -
            syrValleyHarmonicTail u hu (M i.castSucc + K i.castSucc)) :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ = C_ε * ∑ i : Fin m, (syrValleyHarmonicTail u hu (M i.castSucc) -
            syrValleyHarmonicTail u hu (M i.castSucc + K i.castSucc)) := by
          rw [← Finset.mul_sum]
      _ ≤ C_ε * syrValleyHarmonicTail u hu (M 0) :=
          mul_le_mul_of_nonneg_left (htel_chain hu hC hser m M K hchain) hCε.le

/-- **Eternal Supercritical Cone Automatic Tail-Record & Every-Step Wu Gap (`0` Premises):**
If `∀ K ≥ 1, 2^{ΔS_K(N)} < 3^K`, then `N` is automatically a strict tail record
`u N + 2 ≤ u (N + K)` and satisfies the unconditional every-step Wu gap
`exp(1 / (512 C₉ K^9)) ≤ (u(N + K) + 1) / (u N + 1)`. -/
theorem eternal_cone_automatic_tail_record_and_wu_gap :
    ∃ C₉ : ℝ, 0 < C₉ ∧ ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ),
      (∀ K : ℕ, 1 ≤ K → 2 ^ syrDeltaS hu N K < 3 ^ K) →
      ∀ K : ℕ, 1 ≤ K →
        u N + 2 ≤ u (N + K) ∧
        Real.exp (1 / (512 * C₉ * (K : ℝ) ^ 9)) ≤ ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1) := by
  obtain ⟨C₉, _, hC₉, hwu⟩ := linear_form_two_log_kappa9_unconditional
  refine ⟨C₉, hC₉, fun {u} hu N hcone K hK1 => ?_⟩
  have hraw := syr_raw_telescoping hu N K
  have hdrift1 : 1 ≤ syrRawDrift u hu N K := by
    unfold syrRawDrift
    have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr hK1
    have hsingle : 3 ^ (K - 1 - 0) * 2 ^ (∑ i ∈ Finset.range 0, syrExp u hu (N + i)) ≤
        ∑ j ∈ Finset.range K, 3 ^ (K - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)) :=
      Finset.single_le_sum (fun j _ =>
        Nat.zero_le (3 ^ (K - 1 - j) * 2 ^ ∑ i ∈ Finset.range j, syrExp u hu (N + i))) h0
    have hge1 : 1 ≤ 3 ^ (K - 1 - 0) * 2 ^ (∑ i ∈ Finset.range 0, syrExp u hu (N + i)) := by
      simp [Nat.one_le_pow]
    exact hge1.trans hsingle
  have h2lt : 2 ^ syrDeltaS hu N K < 3 ^ K := hcone K hK1
  have hlt_u : u N < u (N + K) := by
    have hmul : 2 ^ syrDeltaS hu N K * u (N + K) > 2 ^ syrDeltaS hu N K * u N := by
      calc 2 ^ syrDeltaS hu N K * u (N + K) = 3 ^ K * u N + syrRawDrift u hu N K := by
              simpa [syrDeltaS] using hraw
        _ ≥ 3 ^ K * u N + 1 := Nat.add_le_add_left hdrift1 _
        _ > 2 ^ syrDeltaS hu N K * u N := by
            have := Nat.mul_lt_mul_of_pos_right h2lt (hu.1 N).1
            omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hodd1 : u N % 2 = 1 := (hu.1 N).2
  have hodd2 : u (N + K) % 2 = 1 := (hu.1 (N + K)).2
  have hrec : u N + 2 ≤ u (N + K) := by omega
  have hΔle : syrDeltaS hu N K ≤ 2 * K := by
    have hlt2K : 2 ^ syrDeltaS hu N K < 2 ^ (2 * K) := by
      calc 2 ^ syrDeltaS hu N K < 3 ^ K := h2lt
        _ < 4 ^ K := Nat.pow_lt_pow_left (by decide : 3 < 4) (by omega)
        _ = 2 ^ (2 * K) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2K).le
  have hΔ1 : 1 ≤ syrDeltaS hu N K := by
    have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr hK1
    have hle : syrExp u hu (N + 0) ≤ syrDeltaS hu N K := by
      unfold syrDeltaS
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (syrExp u hu (N + j))) h0
    exact (syrExp_spec hu (N + 0)).1.trans hle
  have hexp_gap : Real.exp (1 / (512 * C₉ * (K : ℝ) ^ 9)) ≤
      ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1) := by
    have h3K_ge : ((u N : ℝ) + 1) * (3 : ℝ) ^ K ≤
        ((u (N + K) : ℝ) + 1) * (2 : ℝ) ^ syrDeltaS hu N K := by
      have hn : (u N + 1) * 3 ^ K ≤ (u (N + K) + 1) * 2 ^ syrDeltaS hu N K := by
        simpa [Nat.mul_comm] using three_pow_succ_le_two_pow_deltaS_succ hu N K
      exact_mod_cast hn
    have hlog_rat : (K : ℝ) * Real.log 3 - (syrDeltaS hu N K : ℝ) * Real.log 2 ≤
        Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) := by
      have hdiv : (3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K ≤
          ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hl := Real.log_le_log (by positivity) hdiv
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
      exact hl
    have hgap_log : 1 / (512 * C₉ * (K : ℝ) ^ 9) ≤
        (K : ℝ) * Real.log 3 - (syrDeltaS hu N K : ℝ) * Real.log 2 := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
      by_cases hSK : syrDeltaS hu N K ≤ K
      · have hwu11 := hwu 1 1 le_rfl le_rfl
        have hlt23 : Real.log 2 - Real.log 3 < 0 := by
          have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
          linarith
        simp only [Nat.cast_one, one_mul, abs_of_neg hlt23] at hwu11
        have hC9_inv : 1 / C₉ ≤ Real.log 3 - Real.log 2 := by
          rw [div_le_iff₀ hC₉]; linarith
        have hΔleK : (syrDeltaS hu N K : ℝ) ≤ (K : ℝ) := by exact_mod_cast hSK
        have hK1_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        have hlog_nn : 0 ≤ Real.log 3 - Real.log 2 := by
          have : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
          linarith
        have hpow_ge1 : (1 : ℝ) ≤ 512 * (K : ℝ) ^ 9 := by
          have : (1 : ℝ) ≤ (K : ℝ) ^ 9 := one_le_pow₀ hK1_r
          linarith
        have hinv_le : 1 / (512 * C₉ * (K : ℝ) ^ 9) ≤ 1 / C₉ := by
          rw [div_le_div_iff₀ (by positivity) hC₉]
          nlinarith [hC₉, hpow_ge1]
        have hstep1 : 1 / C₉ ≤ (K : ℝ) * (Real.log 3 - Real.log 2) :=
          hC9_inv.trans (le_mul_of_one_le_left hlog_nn hK1_r)
        have hstep2 : (K : ℝ) * (Real.log 3 - Real.log 2) ≤
            (K : ℝ) * Real.log 3 - (syrDeltaS hu N K : ℝ) * Real.log 2 := by
          have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          nlinarith
        exact hinv_le.trans (hstep1.trans hstep2)
      · have hK_le : K ≤ syrDeltaS hu N K := by omega
        have hwu_s := hwu (syrDeltaS hu N K) K hΔ1 hK_le
        have hpos_diff : 0 < (K : ℝ) * Real.log 3 - (syrDeltaS hu N K : ℝ) * Real.log 2 := by
          have hl := Real.log_lt_log (by positivity) (by exact_mod_cast h2lt : (2 : ℝ) ^ syrDeltaS hu N K < (3 : ℝ) ^ K)
          rw [Real.log_pow, Real.log_pow] at hl
          linarith
        have habs_eq : |(syrDeltaS hu N K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| =
            (K : ℝ) * Real.log 3 - (syrDeltaS hu N K : ℝ) * Real.log 2 := by
          rw [abs_of_neg (by linarith)]
          ring
        rw [habs_eq, show ((syrDeltaS hu N K : ℝ) ^ (9 : ℝ)) =
            (syrDeltaS hu N K : ℝ) ^ (9 : ℕ) by norm_cast] at hwu_s
        have hΔle_r : (syrDeltaS hu N K : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hΔle
        have hΔ_nn : 0 ≤ (syrDeltaS hu N K : ℝ) := by positivity
        have hpow9 : (syrDeltaS hu N K : ℝ) ^ 9 ≤ 512 * (K : ℝ) ^ 9 := by
          calc (syrDeltaS hu N K : ℝ) ^ 9 ≤ (2 * (K : ℝ)) ^ 9 := pow_le_pow_left₀ hΔ_nn hΔle_r 9
            _ = 512 * (K : ℝ) ^ 9 := by ring
        have hmul_le : C₉ * (syrDeltaS hu N K : ℝ) ^ 9 ≤ 512 * C₉ * (K : ℝ) ^ 9 := by
          nlinarith [hC₉, hpow9]
        have hden_pos : 0 < C₉ * (syrDeltaS hu N K : ℝ) ^ 9 := by
          have : (0 : ℝ) < (syrDeltaS hu N K : ℝ) := by exact_mod_cast hΔ1
          positivity
        have h1 : 1 / (C₉ * (syrDeltaS hu N K : ℝ) ^ 9) ≤
            (K : ℝ) * Real.log 3 - (syrDeltaS hu N K : ℝ) * Real.log 2 := by
          rw [div_le_iff₀ hden_pos]; exact hwu_s
        have h2 : 1 / (512 * C₉ * (K : ℝ) ^ 9) ≤ 1 / (C₉ * (syrDeltaS hu N K : ℝ) ^ 9) :=
          one_div_le_one_div_of_le hden_pos hmul_le
        exact h2.trans h1
    calc Real.exp (1 / (512 * C₉ * (K : ℝ) ^ 9))
        ≤ Real.exp (Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1))) :=
          Real.exp_le_exp.mpr (hgap_log.trans hlog_rat)
      _ = ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1) := by
          rw [Real.exp_log (by positivity)]
  exact ⟨hrec, hexp_gap⟩

lemma radNat_le_self_local {n : ℕ} (hn : 1 ≤ n) : radNat n ≤ n := by
  unfold radNat
  exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma radNat_mono_of_dvd_local {a b : ℕ} (hb : b ≠ 0) (hdvd : a ∣ b) :
    radNat a ≤ radNat b := by
  unfold radNat
  apply Finset.prod_le_prod_of_subset_of_one_le
  · exact Nat.primeFactors_mono hdvd hb
  · intro p hp _
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.le

lemma radNat_mul_le_local (a b : ℕ) : radNat (a * b) ≤ radNat a * radNat b := by
  by_cases ha : a = 0
  · subst ha; simp only [zero_mul, radNat, Nat.primeFactors_zero, Finset.prod_empty, one_mul]
    exact Finset.one_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  by_cases hb : b = 0
  · subst hb; simp only [mul_zero, radNat, Nat.primeFactors_zero, Finset.prod_empty, mul_one]
    exact Finset.one_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  unfold radNat
  rw [Nat.primeFactors_mul ha hb]
  have hinter_ge1 : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
    Finset.one_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_lt.le)
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, p
      ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) * ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
        Nat.le_mul_of_pos_right _ hinter_ge1
    _ = (∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p) :=
        Finset.prod_union_inter

lemma radNat_two_three_pow_le (A B : ℕ) : radNat (3 ^ A * 2 ^ B) ≤ 6 := by
  unfold radNat
  have hsub : (3 ^ A * 2 ^ B).primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ 3 ^ A * 2 ^ B := Nat.dvd_of_mem_primeFactors hp
    rcases hprime.dvd_mul.mp hdvd with hp3 | hp2
    · have := hprime.dvd_of_dvd_pow hp3
      have : p = 3 := (Nat.dvd_prime Nat.prime_three).mp this |>.resolve_left hprime.ne_one
      subst this; decide
    · have := hprime.dvd_of_dvd_pow hp2
      have : p = 2 := (Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left hprime.ne_one
      subst this; decide
  calc ∏ p ∈ (3 ^ A * 2 ^ B).primeFactors, p
      ≤ ∏ p ∈ ({2, 3} : Finset ℕ), p := by
        refine Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ => ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> omega
    _ = 6 := by decide

/-- **Parity-Free Unshifted `EffectiveABC` Radical Growth (`DE-0146` Bypass):**
On the unshifted Syracuse telescoping equation `3^K u(N) + syrRawDrift u hu N K = 2^{ΔS_K} u(N+K)`,
`g = gcd(3^K u(N), 2^{ΔS_K} u(N+K))` always divides `u(N)` for **all** `N ≥ 1, K ≥ 1`
(bypassing `#429`'s even-exponent `syrExp % 2 = 0` and `K ≥ v₂(u(N) + 1)` constraints). -/
theorem parity_free_unshifted_effective_abc_radical_growth
    (habc : EffectiveABCHypothesis) {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {N K : ℕ} (hN1 : 1 ≤ N) (hK1 : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ K_ε : ℝ, 0 < K_ε ∧
      (3 : ℝ) ^ K ≤
        K_ε * ((6 * (u N : ℝ)) ^ (1 + ε)) *
          ((radNat (u (N + K) * syrRawDrift u hu N K) : ℝ)) ^ (1 + ε) := by
  obtain ⟨K_ε, hKε, hbound⟩ := habc ε hε
  refine ⟨K_ε, hKε, ?_⟩
  let ΔS := syrDeltaS hu N K
  let a := 3 ^ K * u N
  let b := syrRawDrift u hu N K
  let c := 2 ^ ΔS * u (N + K)
  have hraw : c = a + b := by simpa [c, a, b, ΔS, syrDeltaS] using syr_raw_telescoping hu N K
  have hdrift1 : 1 ≤ b := by
    dsimp [b]; unfold syrRawDrift
    have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr hK1
    have hle : 3 ^ (K - 1 - 0) * 2 ^ (∑ i ∈ Finset.range 0, syrExp u hu (N + i)) ≤
        ∑ j ∈ Finset.range K, 3 ^ (K - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)) :=
      Finset.single_le_sum (fun j _ =>
        Nat.zero_le (3 ^ (K - 1 - j) * 2 ^ ∑ i ∈ Finset.range j, syrExp u hu (N + i))) h0
    have h1 : 1 ≤ 3 ^ (K - 1 - 0) * 2 ^ (∑ i ∈ Finset.range 0, syrExp u hu (N + i)) := by
      simp [Nat.one_le_pow]
    exact h1.trans hle
  have huN1 : 1 ≤ u N := (hu.1 N).1
  have ha1 : 1 ≤ a := Nat.mul_pos (Nat.pow_pos (by decide)) huN1
  have huNK3 : u (N + K) % 3 ≠ 0 := ssb_orbit_coprime_three hu (by omega)
  let g := Nat.gcd a b
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left b ha1
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hgc : g ∣ c := hraw ▸ dvd_add hga hgb
  have hnot3c : ¬ (3 ∣ c) := by
    dsimp [c]
    intro h3
    rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp h3 with h3p | h3u
    · have : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3p
      omega
    · omega
  have hnot3g : ¬ (3 ∣ g) := fun h3 => hnot3c (h3.trans hgc)
  have hgcop3 : Nat.Coprime g (3 ^ K) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnot3g |>.symm.pow_right K
  have hg_dvd_uN : g ∣ u N := hgcop3.dvd_of_dvd_mul_left hga
  have hg_le_uN : g ≤ u N := Nat.le_of_dvd huN1 hg_dvd_uN
  let a' := a / g
  let b' := b / g
  let c' := c / g
  have ha'_eq : g * a' = a := Nat.mul_div_cancel' hga
  have hb'_eq : g * b' = b := Nat.mul_div_cancel' hgb
  have hc'_eq : g * c' = c := Nat.mul_div_cancel' hgc
  have ha'1 : 1 ≤ a' := Nat.div_pos (Nat.gcd_le_left b ha1) hg1
  have hb'1 : 1 ≤ b' := Nat.div_pos (Nat.gcd_le_right a hdrift1) hg1
  have hsum' : a' + b' = c' := by
    have : g * (a' + b') = g * c' := by rw [mul_add, ha'_eq, hb'_eq, hc'_eq, hraw]
    exact Nat.eq_of_mul_eq_mul_left hg1 this
  have hcop' : a'.Coprime b' := Nat.coprime_div_gcd_div_gcd hg1
  have habc_bd := hbound a' b' c' ha'1 hb'1 hsum' hcop'
  have hc'_ge : 3 ^ K ≤ c' := by
    have hmul : 3 ^ K * u N ≤ u N * c' := by
      calc 3 ^ K * u N = a := rfl
        _ ≤ a + b := Nat.le_add_right a b
        _ = c := hraw.symm
        _ = g * c' := hc'_eq.symm
        _ ≤ u N * c' := Nat.mul_le_mul_right c' hg_le_uN
    rw [Nat.mul_comm (3 ^ K) (u N)] at hmul
    exact Nat.le_of_mul_le_mul_left hmul huN1
  have hrad_le : radNat (a' * b' * c') ≤ 6 * u N * radNat (u (N + K) * b) := by
    have hdvd_all : a' * b' * c' ∣ (3 ^ K * 2 ^ ΔS) * u N * (u (N + K) * b) := by
      have ha'd : a' ∣ a := ⟨g, by rw [mul_comm]; exact ha'_eq.symm⟩
      have hb'd : b' ∣ b := ⟨g, by rw [mul_comm]; exact hb'_eq.symm⟩
      have hc'd : c' ∣ c := ⟨g, by rw [mul_comm]; exact hc'_eq.symm⟩
      have hprod : a' * b' * c' ∣ a * b * c :=
        mul_dvd_mul (mul_dvd_mul ha'd hb'd) hc'd
      have hre : a * b * c = (3 ^ K * 2 ^ ΔS) * u N * (u (N + K) * b) := by
        dsimp [a, c]; ring
      rw [hre] at hprod
      exact hprod
    have hnz : (3 ^ K * 2 ^ ΔS) * u N * (u (N + K) * b) ≠ 0 := by
      have huNK1 : 1 ≤ u (N + K) := (hu.1 (N + K)).1
      positivity
    calc radNat (a' * b' * c')
        ≤ radNat ((3 ^ K * 2 ^ ΔS) * u N * (u (N + K) * b)) :=
          radNat_mono_of_dvd_local hnz hdvd_all
      _ ≤ radNat ((3 ^ K * 2 ^ ΔS) * u N) * radNat (u (N + K) * b) :=
          radNat_mul_le_local _ _
      _ ≤ (radNat (3 ^ K * 2 ^ ΔS) * radNat (u N)) * radNat (u (N + K) * b) :=
          Nat.mul_le_mul_right _ (radNat_mul_le_local _ _)
      _ ≤ (6 * u N) * radNat (u (N + K) * b) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (radNat_two_three_pow_le K ΔS)
            (radNat_le_self_local huN1))
  have h3K_r : (3 : ℝ) ^ K ≤ (c' : ℝ) := by exact_mod_cast hc'_ge
  have hrad_r : (radNat (a' * b' * c') : ℝ) ≤
      (6 * (u N : ℝ)) * (radNat (u (N + K) * syrRawDrift u hu N K) : ℝ) := by
    exact_mod_cast hrad_le
  have hexp_pos : (0 : ℝ) ≤ 1 + ε := by linarith
  have hrad_pow : (radNat (a' * b' * c') : ℝ) ^ (1 + ε) ≤
      ((6 * (u N : ℝ)) ^ (1 + ε)) * ((radNat (u (N + K) * syrRawDrift u hu N K) : ℝ)) ^ (1 + ε) := by
    calc (radNat (a' * b' * c') : ℝ) ^ (1 + ε)
        ≤ ((6 * (u N : ℝ)) * (radNat (u (N + K) * syrRawDrift u hu N K) : ℝ)) ^ (1 + ε) :=
          Real.rpow_le_rpow (by positivity) hrad_r hexp_pos
      _ = ((6 * (u N : ℝ)) ^ (1 + ε)) *
            ((radNat (u (N + K) * syrRawDrift u hu N K) : ℝ)) ^ (1 + ε) :=
          Real.mul_rpow (by positivity) (by positivity)
  calc (3 : ℝ) ^ K ≤ (c' : ℝ) := h3K_r
    _ ≤ K_ε * (radNat (a' * b' * c') : ℝ) ^ (1 + ε) := habc_bd
    _ ≤ K_ε * (((6 * (u N : ℝ)) ^ (1 + ε)) *
          ((radNat (u (N + K) * syrRawDrift u hu N K) : ℝ)) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left hrad_pow hKε.le
    _ = K_ε * ((6 * (u N : ℝ)) ^ (1 + ε)) *
          ((radNat (u (N + K) * syrRawDrift u hu N K) : ℝ)) ^ (1 + ε) := by ring

/-- **Principal Declaration `#447`:**
Unified two-sided `[3/4, exp(V_N)]` supercritical cone series sandwich & finite exit cap,
disjoint multi-slice cone-exit Wu / OpenAI summability, eternal-cone automatic tail-record Wu gap,
and parity-free unshifted `EffectiveABC` radical growth. -/
theorem supercritical_cone_series_sandwich_exit_summability_and_parity_free_abc :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, 1 / (u t : ℝ) ≤ C) → ∀ N : ℕ,
        Summable (fun k : ℕ => (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1)) ∧
        ((3 / 4 : ℝ) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N ≤
          ∑' k : ℕ, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1)) ∧
        (∑' k : ℕ, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) ≤
          Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N) ∧
        (∀ S : Finset ℕ, (∀ k ∈ S, 3 ^ (k + 1) ≤ 2 ^ syrDeltaS hu N (k + 1)) →
          (S.card : ℝ) ≤
            Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N)) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧ ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, 1 / (u t : ℝ) ≤ C) →
      ∀ (m : ℕ) (M K : Fin (m + 1) → ℕ),
        (∀ i : Fin m, M i.castSucc + K i.castSucc ≤ M i.succ) →
        (∀ i : Fin m, 1 ≤ K i.castSucc ∧
          (∀ R : ℕ, M i.castSucc < R → u (M i.castSucc) + 2 ≤ u R) ∧
          3 ^ K i.castSucc < 2 ^ syrDeltaS hu (M i.castSucc) (K i.castSucc)) →
        ∑ i : Fin m, ((syrDeltaS hu (M i.castSucc) (K i.castSucc) : ℝ)) ^ (-(9 : ℝ)) ≤
          C₉ * syrValleyHarmonicTail u hu (M 0)) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧ ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ),
      (∀ K : ℕ, 1 ≤ K → 2 ^ syrDeltaS hu N K < 3 ^ K) →
      ∀ K : ℕ, 1 ≤ K →
        u N + 2 ≤ u (N + K) ∧
        Real.exp (1 / (512 * C₉ * (K : ℝ) ^ 9)) ≤ ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) ∧
    (EffectiveABCHypothesis → ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
      {N K : ℕ}, 1 ≤ N → 1 ≤ K → ∀ {ε : ℝ}, 0 < ε → ∃ K_ε : ℝ, 0 < K_ε ∧
        (3 : ℝ) ^ K ≤
          K_ε * ((6 * (u N : ℝ)) ^ (1 + ε)) *
            ((radNat (u (N + K) * syrRawDrift u hu N K) : ℝ)) ^ (1 + ε)) :=
  ⟨fun {_} hu {_} hC hser N =>
      let h := supercritical_cone_ratio_series_two_sided_sandwich hu hC hser N
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
   supercritical_disjoint_cone_exit_wu_and_openai_summability.1,
   eternal_cone_automatic_tail_record_and_wu_gap,
   fun habc {_} hu {_ _} hN1 hK1 {_} hε =>
     parity_free_unshifted_effective_abc_radical_growth habc hu hN1 hK1 hε⟩

end CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore

-- APAF Bioinformatics | SupercriticalConeSeriesSandwichAndParityFreeABCCore.lean | Approved | 2026-12-16

