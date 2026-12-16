/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore
import CollatzAnalytic.CanonicalOffSpineLowRayLinearHarmonicStarvationCore

/-!
# Forward Spine `3`-Adic Tower Amplification & Non-Vanishing Diagonal Supercritical Floor (`#452`)

Resolves the `DE-0148` horizon distinction along forward spine orbits (`u(t)` non-periodic):
1. **Forward `1`-Step & `K`-Step Tower Amplification (`0` Premises):**
   Reversing `#433`'s ray conservation along `u(t) = syrPreimageChild (u(t+1)) (syrExp u hu t)`
   proves `v^{(k+1)}(u(t+1)) ≥ (3 / 2^{a_t}) v^{(k)}(u(t))` (`1 ≤ t, 1 ≤ k`), telescoping from
   the base `v^{(1)}(u(N)) ≥ 7` to:
   `v^{(K + 1)}(u(N + K)) ≥ 7 * 3^K / 2^{ΔS_K(N)}` (`∀ N ≥ 1, K ≥ 0`),
   and cumulative weighted diagonal floor `∑_{K < M} (2^{ΔS_K(N)} / 3^K) v^{(K+1)}(u(N+K)) ≥ 7 M`.
2. **Non-Vanishing Diagonal Supercritical Density Floor:**
   Inside any harmonic-convergent supercritical orbit (`∑ 1 / u(t) ≤ C`), coupling forward
   amplification with `#441`'s valley-tail telescoping proves the uniform diagonal floor:
   `v^{(K + 1)}(u(N + K)) / u(N + K) ≥ 7 / ((u(N) + 1) * exp(V_N)) > 0` (`∀ K ≥ 0`),
   and `spineFullCesaroPot (u(N + K)) D ≥ 7 / (D * (u(N) + 1) * exp(V_N))` (`∀ D ≥ K + 1`).
-/

namespace CollatzAnalytic.ForwardSpineTowerAmplificationAndDiagonalFloorCore

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore
open CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.SupercriticalConeExitTelescopingAndWuPeriodHorizonCore
open CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore
open CollatzAnalytic.CanonicalOffSpineLowRayLinearHarmonicStarvationCore

/-! ## 1. Base `v^{(1)} ≥ 7` & Forward `K`-Step Tower Amplification (`0` Premises) -/

private lemma towerEigVec_one_ge_seven {r : ℕ} (hr3 : r % 3 ≠ 0) :
    (7 : ℝ) ≤ towerEigVec 1 r := by
  have hmod : r % 3 = 1 ∨ r % 3 = 2 := by omega
  unfold towerEigVec towerBaseV1 modThreeFibreAvg
  rcases hmod with h1 | h2
  · simp [h1]
  · simp [h2]; norm_num

private lemma forward_syrValleyHarmonicTail_nonneg {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (N : ℕ) : 0 ≤ syrValleyHarmonicTail u hu N := by
  unfold syrValleyHarmonicTail
  refine tsum_nonneg fun k => ?_
  split_ifs <;> positivity

/-- **`0`-Premise `1`-Step Forward Spine Tower Amplification:**
Along every non-periodic Syracuse orbit (`t ≥ 1`, `k ≥ 1`),
`((3 : ℝ) / 2^{syrExp u hu t}) * towerEigVec k (u t) ≤ towerEigVec (k + 1) (u (t + 1))`. -/
theorem forward_spine_one_step_amplification {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    ((3 : ℝ) / (2 : ℝ) ^ syrExp u hu t) * towerEigVec k (u t) ≤
      towerEigVec (k + 1) (u (t + 1)) := by
  let a := syrExp u hu t
  have ha_spec := (hu.2.2 t).choose_spec
  have ha1 : 1 ≤ a := ha_spec.1
  have hstep : 2 ^ a * u (t + 1) = 3 * u t + 1 := ha_spec.2
  have hut3 : u t % 3 ≠ 0 := ssb_orbit_coprime_three hu ht
  have hchild : syrPreimageChild (u (t + 1)) a = u t := by
    unfold syrPreimageChild; omega
  have hval : isValidSyrPreimageExp (u (t + 1)) a := by
    refine ⟨ha1, ?_, ?_⟩
    · have hm := congrArg (· % 3) hstep; omega
    · change syrPreimageChild (u (t + 1)) a % 3 ≠ 0
      rwa [hchild]
  obtain ⟨hsum, _, hsum_eq⟩ := towerEigVec_eq_tsum_stepRayTerm hk (u (t + 1))
  have hle := Summable.le_tsum hsum a (fun b _ => stepRayTerm_nonneg hk (u (t + 1)) b)
  rw [← hsum_eq] at hle
  have hterm : stepRayTerm k (u (t + 1)) a =
      ((3 : ℝ) / (2 : ℝ) ^ a) * towerEigVec k (u t) := by
    unfold stepRayTerm
    simp [hval, hchild]
  linarith

/-- **`0`-Premise `K`-Step Forward Spine Tower Amplification & Diagonal Base-`7` Bound:**
For all `N ≥ 1`, `k ≥ 1`, `K ≥ 0`,
`((3 : ℝ)^K / 2^{ΔS_K(N)}) * towerEigVec k (u N) ≤ towerEigVec (k + K) (u (N + K))`,
specialising at `k = 1` to `7 * (3^K / 2^{ΔS_K(N)}) ≤ towerEigVec (K + 1) (u (N + K))`. -/
theorem forward_spine_k_step_amplification {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    (∀ N k K : ℕ, 1 ≤ N → 1 ≤ k →
      ((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K) * towerEigVec k (u N) ≤
        towerEigVec (k + K) (u (N + K))) ∧
    (∀ N K : ℕ, 1 ≤ N →
      7 * ((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K) ≤
        towerEigVec (K + 1) (u (N + K))) ∧
    (∀ N M : ℕ, 1 ≤ N →
      7 * (M : ℝ) ≤
        ∑ K ∈ Finset.range M,
          ((2 : ℝ) ^ syrDeltaS hu N K / (3 : ℝ) ^ K) * towerEigVec (K + 1) (u (N + K))) := by
  have hgeneral : ∀ N k K : ℕ, 1 ≤ N → 1 ≤ k →
      ((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K) * towerEigVec k (u N) ≤
        towerEigVec (k + K) (u (N + K)) := by
    intro N k K hN hk
    induction K with
    | zero => simp [syrDeltaS]
    | succ K ih =>
        have hstep := forward_spine_one_step_amplification hu
          (show 1 ≤ N + K by omega) (show 1 ≤ k + K by omega)
        have hΔS : syrDeltaS hu N (K + 1) = syrDeltaS hu N K + syrExp u hu (N + K) := by
          unfold syrDeltaS; rw [Finset.sum_range_succ]
        have h3_nn : (0 : ℝ) ≤ (3 : ℝ) / (2 : ℝ) ^ syrExp u hu (N + K) := by positivity
        have hmul := mul_le_mul_of_nonneg_left ih h3_nn
        have hcomb := le_trans hmul hstep
        have hpow_eq :
            ((3 : ℝ) / (2 : ℝ) ^ syrExp u hu (N + K)) *
                (((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K) * towerEigVec k (u N)) =
              ((3 : ℝ) ^ (K + 1) / (2 : ℝ) ^ syrDeltaS hu N (K + 1)) * towerEigVec k (u N) := by
          rw [hΔS, pow_succ', pow_add]
          have h2a : (2 : ℝ) ^ syrExp u hu (N + K) ≠ 0 := by positivity
          have h2S : (2 : ℝ) ^ syrDeltaS hu N K ≠ 0 := by positivity
          field_simp [h2a, h2S]
        rw [hpow_eq] at hcomb
        simpa only [show k + (K + 1) = k + K + 1 by omega,
          show N + (K + 1) = N + K + 1 by omega] using hcomb
  have hdiag : ∀ N K : ℕ, 1 ≤ N →
      7 * ((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K) ≤ towerEigVec (K + 1) (u (N + K)) := by
    intro N K hN
    have huN3 : u N % 3 ≠ 0 := ssb_orbit_coprime_three hu hN
    have h7 : (7 : ℝ) ≤ towerEigVec 1 (u N) := towerEigVec_one_ge_seven huN3
    have hamp := hgeneral N 1 K hN le_rfl
    rw [show 1 + K = K + 1 by omega] at hamp
    have hmul : ((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K) * 7 ≤
        ((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K) * towerEigVec 1 (u N) :=
      mul_le_mul_of_nonneg_left h7 (by positivity)
    linarith
  refine ⟨hgeneral, hdiag, fun N M hN => ?_⟩
  calc 7 * (M : ℝ) = ∑ _K ∈ Finset.range M, (7 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ K ∈ Finset.range M,
          ((2 : ℝ) ^ syrDeltaS hu N K / (3 : ℝ) ^ K) * towerEigVec (K + 1) (u (N + K)) := by
        refine Finset.sum_le_sum fun K _ => ?_
        have hd := hdiag N K hN
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ syrDeltaS hu N K / (3 : ℝ) ^ K := by positivity
        have hm := mul_le_mul_of_nonneg_left hd hpos
        have hcancel :
            ((2 : ℝ) ^ syrDeltaS hu N K / (3 : ℝ) ^ K) *
                (7 * ((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K)) = 7 := by
          have h3 : (3 : ℝ) ^ K ≠ 0 := by positivity
          have h2 : (2 : ℝ) ^ syrDeltaS hu N K ≠ 0 := by positivity
          field_simp [h3, h2]
        linarith

/-! ## 2. Non-Vanishing Diagonal Supercritical Density Floor (`DE-0148` Resolution) -/

/-- **Non-Vanishing Diagonal Supercritical Spine Density Floor:**
Inside any harmonic-convergent supercritical orbit (`∑ 1 / u(t) ≤ C`), for every `N ≥ 1` and
every horizon `K : ℕ`:
1. `(2 : ℝ) ^ ΔS_K(N) * ((u (N + K) : ℝ) + 1) ≤ exp(V_N) * 3^K * ((u N : ℝ) + 1)`,
2. `7 / (((u N : ℝ) + 1) * exp(V_N)) ≤ towerEigVec (K + 1) (u (N + K)) / (u (N + K) : ℝ)`,
3. For every `D ≥ K + 1`, `7 / ((D : ℝ) * ((u N : ℝ) + 1) * exp(V_N)) ≤ spineFullCesaroPot (u (N + K)) D`. -/
theorem supercritical_diagonal_spine_tower_density_floor
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C)
    {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    ((2 : ℝ) ^ syrDeltaS hu N K * ((u (N + K) : ℝ) + 1) ≤
      Real.exp (syrValleyHarmonicTail u hu N) * (3 : ℝ) ^ K * ((u N : ℝ) + 1)) ∧
    (7 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N)) ≤
      towerEigVec (K + 1) (u (N + K)) / (u (N + K) : ℝ)) ∧
    (∀ D : ℕ, K + 1 ≤ D →
      7 / ((D : ℝ) * ((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N)) ≤
        spineFullCesaroPot (u (N + K)) D) := by
  have huN_pos : (0 : ℝ) < (u N : ℝ) + 1 := by positivity
  have huNK_pos : (0 : ℝ) < (u (N + K) : ℝ) := by exact_mod_cast (hu.1 (N + K)).1
  have htel := supercritical_finite_slice_valley_tail_telescoping hu hC hser N K
  have hV_nn : 0 ≤ syrValleyHarmonicTail u hu (N + K) :=
    forward_syrValleyHarmonicTail_nonneg hu (N + K)
  have hlog_bd :
      Real.log (((2 : ℝ) ^ syrDeltaS hu N K * ((u (N + K) : ℝ) + 1)) /
          ((3 : ℝ) ^ K * ((u N : ℝ) + 1))) ≤ syrValleyHarmonicTail u hu N := by
    have harg_eq :
        ((2 : ℝ) ^ syrDeltaS hu N K * ((u (N + K) : ℝ) + 1)) /
            ((3 : ℝ) ^ K * ((u N : ℝ) + 1)) =
          ((2 : ℝ) ^ syrDeltaS hu N K / (3 : ℝ) ^ K) *
            (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) := by
      have hden_ne : (3 : ℝ) ^ K * ((u N : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hden_ne]
    rw [harg_eq, Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    dsimp only [syrDeltaS] at htel ⊢
    linarith [htel, hV_nn]
  have hexp_bd :
      ((2 : ℝ) ^ syrDeltaS hu N K * ((u (N + K) : ℝ) + 1)) /
          ((3 : ℝ) ^ K * ((u N : ℝ) + 1)) ≤ Real.exp (syrValleyHarmonicTail u hu N) := by
    calc ((2 : ℝ) ^ syrDeltaS hu N K * ((u (N + K) : ℝ) + 1)) /
            ((3 : ℝ) ^ K * ((u N : ℝ) + 1))
        = Real.exp (Real.log (((2 : ℝ) ^ syrDeltaS hu N K * ((u (N + K) : ℝ) + 1)) /
            ((3 : ℝ) ^ K * ((u N : ℝ) + 1)))) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (syrValleyHarmonicTail u hu N) := Real.exp_le_exp.mpr hlog_bd
  have hmul_exp :
      (2 : ℝ) ^ syrDeltaS hu N K * ((u (N + K) : ℝ) + 1) ≤
        Real.exp (syrValleyHarmonicTail u hu N) * (3 : ℝ) ^ K * ((u N : ℝ) + 1) := by
    have h1 := (div_le_iff₀ (by positivity)).mp hexp_bd
    linarith
  have hmul_u :
      (2 : ℝ) ^ syrDeltaS hu N K * (u (N + K) : ℝ) ≤
        Real.exp (syrValleyHarmonicTail u hu N) * (3 : ℝ) ^ K * ((u N : ℝ) + 1) := by
    have hle : (2 : ℝ) ^ syrDeltaS hu N K * (u (N + K) : ℝ) ≤
        (2 : ℝ) ^ syrDeltaS hu N K * ((u (N + K) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact hle.trans hmul_exp
  have hfloor :
      7 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N)) ≤
        towerEigVec (K + 1) (u (N + K)) / (u (N + K) : ℝ) := by
    have hamp := (forward_spine_k_step_amplification hu).2.1 N K hN
    have hexp_pos : 0 < Real.exp (syrValleyHarmonicTail u hu N) := Real.exp_pos _
    have hratio :
        (3 : ℝ) ^ K / ((2 : ℝ) ^ syrDeltaS hu N K * (u (N + K) : ℝ)) ≥
          1 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N)) := by
      rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc 7 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N))
        = 7 * (1 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N))) := by ring
      _ ≤ 7 * ((3 : ℝ) ^ K / ((2 : ℝ) ^ syrDeltaS hu N K * (u (N + K) : ℝ))) :=
          mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ = (7 * ((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K)) / (u (N + K) : ℝ) := by
          have h2 : (2 : ℝ) ^ syrDeltaS hu N K ≠ 0 := by positivity
          field_simp [h2, huNK_pos.ne']
      _ ≤ towerEigVec (K + 1) (u (N + K)) / (u (N + K) : ℝ) :=
          div_le_div_of_nonneg_right hamp huNK_pos.le
  refine ⟨hmul_exp, hfloor, fun D hKD => ?_⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hmem : K + 1 ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨by omega, hKD⟩
  have hterm_le :
      towerEigVec (K + 1) (u (N + K)) / (u (N + K) : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 D, towerEigVec k (u (N + K)) / (u (N + K) : ℝ) :=
    Finset.single_le_sum (fun k _ => div_nonneg (towerEigVec_nonneg_all k _) huNK_pos.le) hmem
  have hdiv_assoc : 7 / ((D : ℝ) * ((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N)) =
      (1 / (D : ℝ)) * (7 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N))) := by
    have hexp_ne : Real.exp (syrValleyHarmonicTail u hu N) ≠ 0 := Real.exp_ne_zero _
    field_simp [hD_pos.ne', huN_pos.ne', hexp_ne]
  calc 7 / ((D : ℝ) * ((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N))
      = (1 / (D : ℝ)) * (7 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N))) :=
        hdiv_assoc
    _ ≤ (1 / (D : ℝ)) * (towerEigVec (K + 1) (u (N + K)) / (u (N + K) : ℝ)) :=
        mul_le_mul_of_nonneg_left hfloor (by positivity)
    _ ≤ (1 / (D : ℝ)) * ∑ k ∈ Finset.Icc 1 D, towerEigVec k (u (N + K)) / (u (N + K) : ℝ) :=
        mul_le_mul_of_nonneg_left hterm_le (by positivity)
    _ = spineFullCesaroPot (u (N + K)) D := rfl

/-- **Principal Declaration `#452`:**
Forward `1`-step and `K`-step spine `3`-adic tower amplification (`0` premises), cumulative
weighted diagonal bound, and non-vanishing diagonal supercritical density floor
`v^{(K+1)}(u(N+K)) / u(N+K) ≥ 7 / ((u(N)+1) exp(V_N))`. -/
theorem forward_spine_tower_amplification_and_diagonal_supercritical_floor :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N K : ℕ), 1 ≤ N →
      7 * ((3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K) ≤ towerEigVec (K + 1) (u (N + K))) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N M : ℕ), 1 ≤ N →
      7 * (M : ℝ) ≤
        ∑ K ∈ Finset.range M,
          ((2 : ℝ) ^ syrDeltaS hu N K / (3 : ℝ) ^ K) * towerEigVec (K + 1) (u (N + K))) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ∀ N K : ℕ, 1 ≤ N →
        7 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N)) ≤
          towerEigVec (K + 1) (u (N + K)) / (u (N + K) : ℝ) ∧
        (∀ D : ℕ, K + 1 ≤ D →
          7 / ((D : ℝ) * ((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N)) ≤
            spineFullCesaroPot (u (N + K)) D)) :=
  ⟨fun {_u} hu N K hN => (forward_spine_k_step_amplification hu).2.1 N K hN,
   fun {_u} hu N M hN => (forward_spine_k_step_amplification hu).2.2 N M hN,
   fun {_u} hu {_C} hC hser N K hN =>
     let h := supercritical_diagonal_spine_tower_density_floor hu hC hser hN K
     ⟨h.2.1, h.2.2⟩⟩

end CollatzAnalytic.ForwardSpineTowerAmplificationAndDiagonalFloorCore

-- APAF Bioinformatics | ForwardSpineTowerAmplificationAndDiagonalFloorCore.lean | Approved | 2026-12-16
