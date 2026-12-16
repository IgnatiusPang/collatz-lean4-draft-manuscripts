/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.MultiScaleWeightedPinskerAndDE0127MiddleCorridorSynthesisCore
import CollatzAnalytic.MiddleCorridorPFactorSeamAndDE0127PinskerPinchCore
import CollatzAnalytic.W113AsymmetricCutAdditiveEnergyL4DischargeAndShellSharpeningCore

/-!
# Log-Free Multi-Shell Pinsker Pinch & Global Steiner `O(log P)` Box Scale (`Track 72C`, `#499`)

Advances Step 2 (`DE-0127`/`DE-0131` middle-corridor seam) in two direct ways:

1. **Log-Free Multi-Shell Weighted Pinsker Collapse (`0` Premises):**
   Removes `#496`'s `1 / J` pigeonhole loss by summing `j_* * 2^{j_*} * ∑_{j ≥ j_*} v_j / 2^j ≤ ∑_{j ≥ j_*} j * v_j`
   directly and applying heterogeneous Cauchy-Schwarz Pinsker over total excursion skew `∑ (L_e p₀ - K_e)`,
   shaving a full `log₂ P` factor off the linear-in-`P` KL threshold (`c₀ P^{1 + κ - θ} ≤ j_* 2^{j_*}`).
2. **Global Steiner `x_min` Ceiling & `O(log P)` Box-Scale Coupling (`0` Premises):**
   Instantiates `#495` (`dyadic_layer_cake_valley_harmonic_steiner_bound`) at `J = 0` to prove
   unconditionally `x_min ≤ c * C_κ * P^{1 + κ}`, bounds `hoverBoxScale x_min 35 + 128 ≤ C_log * log₂ P`,
   and wires Track 72B (`tube_output_l2_implies_1_35_combined_expulsion`) to force `Ω(S / log S)`
   boundary crossings inside `[x_min, 35 x_min]` with zero `log x_min` ambiguity.
-/

namespace CollatzAnalytic.MultiShellLogFreePinskerPinchAndGlobalSteinerLogScaleCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.DualArcTallExcursionPinskerCollapseCore
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.MultiExcursionCauchyPinskerAndMiddleCorridorSynthesisCore
open CollatzAnalytic.MultiScaleValleyKakeyaShellPinchAndDE0127ThresholdCore
open CollatzAnalytic.MiddleCorridorPFactorSeamAndDE0127PinskerPinchCore
open CollatzAnalytic.MultiScaleDyadicLayerCakeSteinerAndShiftedShellPinchCore
open CollatzAnalytic.MultiScaleWeightedPinskerAndDE0127MiddleCorridorSynthesisCore
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.W113AsymmetricCutAdditiveEnergyL4DischargeAndShellSharpeningCore

/-! ## 1. Heterogeneous Total-Skew Pinsker & Log-Free Multi-Shell Collapse (`0` Premises) -/

/-- **Heterogeneous Total-Skew Cauchy-Schwarz Pinsker Bound (`0` Premises, `#499`):**
Any collection of `E` disjoint excursions (`1 ≤ L_e`, `∑ L_e ≤ P`, `K_e ≤ L_e`) whose total
skew satisfies `0 ≤ S_sk ≤ ∑_e (L_e p₀ - K_e)` incurs total KL divergence at least
`(2 / log 2) * S_sk^2 / P`, with no uniform-per-excursion skew requirement. -/
theorem heterogeneous_pinsker_total_skew_kl_lower_bound {E P : ℕ} (_hE : 1 ≤ E) (hP : 1 ≤ P)
    (L K : Fin E → ℕ) (hL : ∀ e, 1 ≤ L e) (hL_sum : ∑ e : Fin E, L e ≤ P)
    (hK : ∀ e, K e ≤ L e) {S_sk : ℝ} (hS_nn : 0 ≤ S_sk)
    (hS_le : S_sk ≤ ∑ e : Fin E, ((L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ))) :
    let p₀ := Real.log 2 / Real.log 3
    (2 / Real.log 2) * S_sk ^ 2 / (P : ℝ) ≤
      ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
        ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀) := by
  intro p₀
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hterm : ∀ e : Fin E,
      (2 / Real.log 2) * ((L e : ℝ) * p₀ - (K e : ℝ)) ^ 2 / (L e : ℝ) ≤
      (L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
        ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀ := fun e => by
    have hLe_pos : (0 : ℝ) < (L e : ℝ) := Nat.cast_pos.mpr (hL e)
    have hp_mem : ((K e : ℝ) / (L e : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hLe_pos.le,
        (div_le_one hLe_pos).mpr (by exact_mod_cast hK e)⟩
    have hkl := quadratic_kl_divergence_lower_bound_on_skewed_segments p₀ ((K e : ℝ) / (L e : ℝ))
      ⟨by linarith [p0_between_half_and_one.1], p0_between_half_and_one.2⟩ hp_mem
    have hmul := mul_le_mul_of_nonneg_left hkl hLe_pos.le
    have hlhs : (L e : ℝ) * ((2 / Real.log 2) * ((K e : ℝ) / (L e : ℝ) - p₀) ^ 2) =
        (2 / Real.log 2) * ((L e : ℝ) * p₀ - (K e : ℝ)) ^ 2 / (L e : ℝ) := by
      field_simp [hLe_pos.ne']; ring
    have hrhs : (L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ)) +
          ((K e : ℝ) / (L e : ℝ) - p₀) * binEntropyDeriv p₀) =
        (L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
          ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀ := by
      field_simp [hLe_pos.ne']
    linarith [hmul, hlhs, hrhs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin E))
    (fun e => ((L e : ℝ) * p₀ - (K e : ℝ)) / Real.sqrt (L e : ℝ))
    (fun e => Real.sqrt (L e : ℝ))
  have hid : ∑ e : Fin E, (((L e : ℝ) * p₀ - (K e : ℝ)) / Real.sqrt (L e : ℝ)) *
      Real.sqrt (L e : ℝ) = ∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ)) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    have hsq_pos : 0 < Real.sqrt (L e : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hL e))
    field_simp [hsq_pos.ne']
  have hsq1 : ∑ e : Fin E, (((L e : ℝ) * p₀ - (K e : ℝ)) / Real.sqrt (L e : ℝ)) ^ 2 =
      ∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ)) ^ 2 / (L e : ℝ) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsq2 : ∑ e : Fin E, (Real.sqrt (L e : ℝ)) ^ 2 = ∑ e : Fin E, (L e : ℝ) :=
    Finset.sum_congr rfl fun e _ => Real.sq_sqrt (Nat.cast_nonneg _)
  rw [hid, hsq1, hsq2] at hcs
  have hsumL_le : ∑ e : Fin E, (L e : ℝ) ≤ (P : ℝ) := by exact_mod_cast hL_sum
  have hS_sq : S_sk ^ 2 ≤ (∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ))) ^ 2 :=
    pow_le_pow_left₀ hS_nn hS_le 2
  have hdiv_le : S_sk ^ 2 / (P : ℝ) ≤ ∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ)) ^ 2 / (L e : ℝ) := by
    rw [div_le_iff₀ hP_pos]
    have hsum_nn : 0 ≤ ∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ)) ^ 2 / (L e : ℝ) :=
      Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    calc S_sk ^ 2
        ≤ (∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ))) ^ 2 := hS_sq
      _ ≤ (∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ)) ^ 2 / (L e : ℝ)) * (∑ e : Fin E, (L e : ℝ)) := hcs
      _ ≤ (∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ)) ^ 2 / (L e : ℝ)) * (P : ℝ) :=
            mul_le_mul_of_nonneg_left hsumL_le hsum_nn
  have hmul_kl : (2 / Real.log 2) * S_sk ^ 2 / (P : ℝ) ≤
      ∑ e : Fin E, (2 / Real.log 2) * ((L e : ℝ) * p₀ - (K e : ℝ)) ^ 2 / (L e : ℝ) := by
    calc (2 / Real.log 2) * S_sk ^ 2 / (P : ℝ)
        = (2 / Real.log 2) * (S_sk ^ 2 / (P : ℝ)) := by ring
      _ ≤ (2 / Real.log 2) * ∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ)) ^ 2 / (L e : ℝ) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = ∑ e : Fin E, (2 / Real.log 2) * ((L e : ℝ) * p₀ - (K e : ℝ)) ^ 2 / (L e : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring
  exact hmul_kl.trans (Finset.sum_le_sum fun e _ => hterm e)

/-- **Log-Free Multi-Shell Weighted Pinsker Collapse (`0` Premises, `#499`):**
1. Weight domination across top shells `j ∈ [j_*, J)`: `j_* 2^{j_*} ∑ v_j / 2^j ≤ ∑ j v_j`.
2. When top-shell mass obeys `c_top P^{θ - κ} ≤ ∑_{j_* ≤ j < J} v_j / 2^j` and cutoff obeys
   `c₀ P^{1 + κ - θ} ≤ j_* 2^{j_*}`, heterogeneous Pinsker delivers linear `c_lin * P ≤ ∑ D_KL`
   with zero `1 / J` pigeonhole loss. -/
theorem multi_shell_log_free_weighted_pinsker_collapse (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j)
    (j_star J : ℕ) :
    ((j_star : ℝ) * (2 : ℝ) ^ j_star) * ∑ j ∈ Finset.Ico j_star J, v j / (2 : ℝ) ^ j ≤
      ∑ j ∈ Finset.Ico j_star J, (j : ℝ) * v j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj_ge : j_star ≤ j := (Finset.mem_Ico.mp hj).1
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2_le : (2 : ℝ) ^ j_star ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.pow_le_pow_right (by decide) hj_ge
  have hj_le : (j_star : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj_ge
  have hratio : (2 : ℝ) ^ j_star / (2 : ℝ) ^ j ≤ 1 := (div_le_one h2j_pos).mpr h2_le
  have hrew : ((j_star : ℝ) * (2 : ℝ) ^ j_star) * (v j / (2 : ℝ) ^ j) =
      ((j_star : ℝ) * ((2 : ℝ) ^ j_star / (2 : ℝ) ^ j)) * v j := by ring
  rw [hrew]
  have hcoef : (j_star : ℝ) * ((2 : ℝ) ^ j_star / (2 : ℝ) ^ j) ≤ (j : ℝ) := by
    calc (j_star : ℝ) * ((2 : ℝ) ^ j_star / (2 : ℝ) ^ j)
        ≤ (j_star : ℝ) * 1 := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
      _ = (j_star : ℝ) := mul_one _
      _ ≤ (j : ℝ) := hj_le
  exact mul_le_mul_of_nonneg_right hcoef (hv j)

theorem multi_shell_log_free_pinsker_linear_kl {E P j_star J : ℕ} (hE : 1 ≤ E) (hP : 1 ≤ P)
    (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j)
    (L K : Fin E → ℕ) (hL : ∀ e, 1 ≤ L e) (hL_sum : ∑ e : Fin E, L e ≤ P) (hK : ∀ e, K e ≤ L e)
    {c_top c₀ κ θ : ℝ} (hct : 0 ≤ c_top) (hc0 : 0 ≤ c₀)
    (htop_mass : c_top * (P : ℝ) ^ (θ - κ) ≤ ∑ j ∈ Finset.Ico j_star J, v j / (2 : ℝ) ^ j)
    (hcut : c₀ * (P : ℝ) ^ (1 + κ - θ) ≤ (j_star : ℝ) * (2 : ℝ) ^ j_star)
    (hskew_sum : (Real.log 2 / Real.log 3) * ∑ j ∈ Finset.Ico j_star J, (j : ℝ) * v j ≤
      ∑ e : Fin E, ((L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ))) :
    let p₀ := Real.log 2 / Real.log 3
    ((2 / Real.log 2) * (c_top * c₀ * p₀) ^ 2) * (P : ℝ) ≤
      ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
        ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀) := by
  intro p₀
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp0_pos : 0 < p₀ := div_pos hl2_pos hl3_pos
  have hpow_P : (P : ℝ) ^ (1 + κ - θ) * (P : ℝ) ^ (θ - κ) = (P : ℝ) := by
    rw [← Real.rpow_add hP_pos]; norm_num
  have hmass_nn : 0 ≤ c_top * (P : ℝ) ^ (θ - κ) := mul_nonneg hct (Real.rpow_nonneg hP_pos.le _)
  have hcut_nn : 0 ≤ (j_star : ℝ) * (2 : ℝ) ^ j_star := by positivity
  have hprod_lb : (c_top * c₀) * (P : ℝ) ≤
      ((j_star : ℝ) * (2 : ℝ) ^ j_star) * ∑ j ∈ Finset.Ico j_star J, v j / (2 : ℝ) ^ j := by
    have h1 := mul_le_mul hcut htop_mass hmass_nn hcut_nn
    have hrew : (c₀ * (P : ℝ) ^ (1 + κ - θ)) * (c_top * (P : ℝ) ^ (θ - κ)) = (c_top * c₀) * (P : ℝ) := by
      calc (c₀ * (P : ℝ) ^ (1 + κ - θ)) * (c_top * (P : ℝ) ^ (θ - κ))
          = (c_top * c₀) * ((P : ℝ) ^ (1 + κ - θ) * (P : ℝ) ^ (θ - κ)) := by ring
        _ = (c_top * c₀) * (P : ℝ) := by rw [hpow_P]
    linarith
  have hdom := multi_shell_log_free_weighted_pinsker_collapse v hv j_star J
  have hS_lb : (c_top * c₀ * p₀) * (P : ℝ) ≤
      ∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ)) := by
    have h1 : p₀ * ((c_top * c₀) * (P : ℝ)) ≤
        p₀ * ∑ j ∈ Finset.Ico j_star J, (j : ℝ) * v j :=
      mul_le_mul_of_nonneg_left (hprod_lb.trans hdom) hp0_pos.le
    linarith
  have hkl := heterogeneous_pinsker_total_skew_kl_lower_bound hE hP L K hL hL_sum hK
    (by positivity : 0 ≤ (c_top * c₀ * p₀) * (P : ℝ)) hS_lb
  have hlhs_eq : (2 / Real.log 2) * ((c_top * c₀ * p₀) * (P : ℝ)) ^ 2 / (P : ℝ) =
      ((2 / Real.log 2) * (c_top * c₀ * p₀) ^ 2) * (P : ℝ) := by
    field_simp [hP_pos.ne']
  exact hlhs_eq.symm.trans_le hkl

/-! ## 2. Global Steiner `x_min` Ceiling & `O(log P)` Box-Scale Coupling (`0` Premises) -/

/-- **Unconditional Global Steiner `x_min ≤ c * C_κ * P^{1 + κ}` Ceiling (`0` Premises, `#499`):**
Instantiates `#495` at shell depth `J = 0` (`Finset.range 0 = ∅`). -/
theorem global_steiner_xmin_ceiling {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {κ C_κ : ℝ} (hmeas : CollatzAnalytic.HasTwoLogMeasure κ C_κ)
    (v_min : Fin m) (hv_min_le : ∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v) :
    let P := ∑ t : Fin m, a t
    (x v_min : ℝ) ≤ (c : ℝ) * C_κ * (P : ℝ) ^ (1 + κ) := by
  intro P
  have hP1 : 1 ≤ P := (hp.2.2.2.1).trans (calc
    m = ∑ _t : Fin m, 1 := by simp
    _ ≤ ∑ t : Fin m, a t := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP1
  have hst := dyadic_layer_cake_valley_harmonic_steiner_bound x a hp hgt hmeas 0 v_min hv_min_le
  dsimp only at hst
  simp only [Finset.range_zero, Finset.sum_empty, pow_zero, div_one, zero_add] at hst
  have hpow : (P : ℝ) * (P : ℝ) ^ κ = (P : ℝ) ^ (1 + κ) := by
    calc (P : ℝ) * (P : ℝ) ^ κ = (P : ℝ) ^ (1 : ℝ) * (P : ℝ) ^ κ := by rw [Real.rpow_one]
      _ = (P : ℝ) ^ (1 + κ) := (Real.rpow_add hP_pos 1 κ).symm
  calc (x v_min : ℝ)
      ≤ (c : ℝ) * C_κ * (P : ℝ) * (P : ℝ) ^ κ := hst
    _ = (c : ℝ) * C_κ * ((P : ℝ) * (P : ℝ) ^ κ) := by ring
    _ = (c : ℝ) * C_κ * (P : ℝ) ^ (1 + κ) := by rw [hpow]

/-- Explicit `O(log P)` bound for `hoverBoxScale x_min 35 + 128` whenever `x_min ≤ C_box * P^{1 + κ}`. -/
theorem hoverBoxScale_le_log_of_poly_xmin {x_min P : ℕ} {C_box κ : ℝ}
    (hx : 1 ≤ x_min) (hP : 2 ≤ P) (hC : 1 ≤ C_box) (_hκ : 0 ≤ κ)
    (hx_bd : (x_min : ℝ) ≤ C_box * (P : ℝ) ^ (1 + κ)) :
    ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) ≤
      ((Real.log (36 * C_box) / Real.log 2 + 130) + (1 + κ)) * (Real.log (P : ℝ) / Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil35 : Nat.ceil (35 : ℝ) + 1 ≤ 36 := by
    have : Nat.ceil (35 : ℝ) ≤ 35 := Nat.ceil_le.mpr (by norm_num)
    omega
  have harg_pos : 0 < (Nat.ceil (35 : ℝ) + 1) * x_min := by positivity
  have hpow_le : (2 : ℝ) ^ Nat.log 2 ((Nat.ceil (35 : ℝ) + 1) * x_min) ≤
      (36 * C_box) * (P : ℝ) ^ (1 + κ) := by
    have hnat : 2 ^ Nat.log 2 ((Nat.ceil (35 : ℝ) + 1) * x_min) ≤ (Nat.ceil (35 : ℝ) + 1) * x_min :=
      Nat.pow_log_le_self 2 harg_pos.ne'
    have hnat' : (2 : ℝ) ^ Nat.log 2 ((Nat.ceil (35 : ℝ) + 1) * x_min) ≤ (36 : ℝ) * (x_min : ℝ) := by
      have h36 : (Nat.ceil (35 : ℝ) + 1) * x_min ≤ 36 * x_min := Nat.mul_le_mul_right x_min hceil35
      exact_mod_cast hnat.trans h36
    calc (2 : ℝ) ^ Nat.log 2 ((Nat.ceil (35 : ℝ) + 1) * x_min)
        ≤ 36 * (x_min : ℝ) := hnat'
      _ ≤ 36 * (C_box * (P : ℝ) ^ (1 + κ)) := mul_le_mul_of_nonneg_left hx_bd (by norm_num)
      _ = (36 * C_box) * (P : ℝ) ^ (1 + κ) := by ring
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hlog_le := Real.log_le_log (by positivity) hpow_le
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hP_pos _).ne',
    Real.log_rpow hP_pos] at hlog_le
  have hk_le : (Nat.log 2 ((Nat.ceil (35 : ℝ) + 1) * x_min) : ℝ) ≤
      Real.log (36 * C_box) / Real.log 2 + (1 + κ) * (Real.log (P : ℝ) / Real.log 2) := by
    have hdiv : (Nat.log 2 ((Nat.ceil (35 : ℝ) + 1) * x_min) : ℝ) * Real.log 2 / Real.log 2 ≤
        (Real.log (36 * C_box) + (1 + κ) * Real.log (P : ℝ)) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_le hl2.le
    calc (Nat.log 2 ((Nat.ceil (35 : ℝ) + 1) * x_min) : ℝ)
        = (Nat.log 2 ((Nat.ceil (35 : ℝ) + 1) * x_min) : ℝ) * Real.log 2 / Real.log 2 := by
            field_simp [hl2.ne']
      _ ≤ (Real.log (36 * C_box) + (1 + κ) * Real.log (P : ℝ)) / Real.log 2 := hdiv
      _ = Real.log (36 * C_box) / Real.log 2 + (1 + κ) * (Real.log (P : ℝ) / Real.log 2) := by ring
  have hlogP_ge : 1 ≤ Real.log (P : ℝ) / Real.log 2 := by
    rw [one_le_div hl2]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hP)
  have h130_nn : 0 ≤ Real.log (36 * C_box) / Real.log 2 + 130 := by
    have : 0 ≤ Real.log (36 * C_box) := Real.log_nonneg (by linarith)
    positivity
  have hrew : ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) =
      (Nat.log 2 ((Nat.ceil (35 : ℝ) + 1) * x_min) : ℝ) + 130 := by
    unfold hoverBoxScale; push_cast; ring
  rw [hrew]
  have hmul_130 : Real.log (36 * C_box) / Real.log 2 + 130 ≤
      (Real.log (36 * C_box) / Real.log 2 + 130) * (Real.log (P : ℝ) / Real.log 2) :=
    le_mul_of_one_le_right h130_nn hlogP_ge
  linarith [hk_le, hmul_130]

/-- **Steiner Box-Scale `[1, 35]` Exit Lower Bound (`0` Premises Beyond `L²` & `μ = 2`):**
Combining Track 72B (`tube_output_l2_implies_1_35_combined_expulsion`) with `x_min ≤ C_box * S^{1+κ}`
forces `Ω(S / log S)` boundary crossings inside `[x_min, 35 * x_min]` with zero `log x_min` ambiguity. -/
theorem tube_output_l2_global_steiner_forcing_log_exits
    (hl2 : TubeOutputModTwoPowL2Bound) (hmu : TwoThreeLogIrrationalityExponentTwo)
    {C_box κ : ℝ} (hC : 1 ≤ C_box) (hκ : 0 ≤ κ) :
    let C_log := (Real.log (36 * C_box) / Real.log 2 + 130) + (1 + κ)
    ∃ S₁ : ℕ, 3 ≤ S₁ ∧ ∀ (S x_min : ℕ), S₁ ≤ S → 3 ≤ x_min →
      iterShortcut S x_min = x_min →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
      (∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
        (iterShortcut t x_min : ℝ) ≤ 35 * (x_min : ℝ)) →
      (x_min : ℝ) ≤ C_box * (S : ℝ) ^ (1 + κ) →
      let E_low := (Finset.range S).filter (fun t =>
        10 * iterShortcut t x_min ≤ 53 * x_min ∧ 53 * x_min < 10 * iterShortcut ((t + 1) % S) x_min)
      let E_hov := hoverExitSet S x_min (53 / 10) 35
      (Real.log 2 / (2 * C_log)) * (S : ℝ) / Real.log (S : ℝ) ≤
        (E_low.card : ℝ) + 2 * (E_hov.card : ℝ) := by
  intro C_log
  obtain ⟨C_135, S₀, hC135_pos, _, h135⟩ := tube_output_l2_implies_1_35_combined_expulsion hl2 hmu
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * C_135) ^ ((10000 : ℝ) / 206))
  refine ⟨max 3 (max S₀ N₀), le_max_left 3 _, fun S x_min hS hx3 hcyc hprim hband hx_bd => ?_⟩
  intro E_low E_hov
  have hS1 : 1 ≤ S := by omega
  have hS2 : 2 ≤ S := by omega
  have h135_S := (h135 S x_min hS1 hx3 hcyc hprim hband).1
  have hN0_le : N₀ ≤ S := (le_max_right S₀ N₀).trans ((le_max_right 3 _).trans hS)
  have hS_gt_pow : (2 * C_135) ^ ((10000 : ℝ) / 206) < (S : ℝ) := hN₀.trans_le (by exact_mod_cast hN0_le)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS1
  have hrp : 2 * C_135 < (S : ℝ) ^ (206 / 10000 : ℝ) := by
    have hp := Real.rpow_lt_rpow (by positivity) hS_gt_pow (by norm_num : (0 : ℝ) < 206 / 10000)
    rw [← Real.rpow_mul (by positivity),
      show ((10000 : ℝ) / 206) * (206 / 10000) = 1 by norm_num, Real.rpow_one] at hp
    exact hp
  have hC135_le_half : C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) ≤ (S : ℝ) / 2 := by
    have hmul : 2 * C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) ≤ (S : ℝ) := calc
      2 * C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ)
          ≤ (S : ℝ) ^ (206 / 10000 : ℝ) * (S : ℝ) ^ (9794 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_right hrp.le (Real.rpow_nonneg hS_pos.le _)
      _ = (S : ℝ) ^ ((206 / 10000 : ℝ) + 9794 / 10000) := (Real.rpow_add hS_pos _ _).symm
      _ = (S : ℝ) := by norm_num
    linarith
  have hhalf_le : (S : ℝ) / 2 ≤ ((E_low.card : ℝ) + 2 * (E_hov.card : ℝ)) *
      ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) := by
    dsimp [E_low, E_hov] at h135_S ⊢
    linarith
  have hbox := hoverBoxScale_le_log_of_poly_xmin (by omega : 1 ≤ x_min) hS2 hC hκ hx_bd
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogS_pos : 0 < Real.log (S : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < S))
  have hClog_pos : 0 < C_log := by
    have : 0 ≤ Real.log (36 * C_box) := Real.log_nonneg (by linarith)
    dsimp [C_log]
    positivity
  have hE_nn : 0 ≤ (E_low.card : ℝ) + 2 * (E_hov.card : ℝ) := by positivity
  have hcomb : (S : ℝ) / 2 ≤ ((E_low.card : ℝ) + 2 * (E_hov.card : ℝ)) *
      (C_log * (Real.log (S : ℝ) / Real.log 2)) :=
    hhalf_le.trans (mul_le_mul_of_nonneg_left hbox hE_nn)
  have hden_pos : 0 < C_log * (Real.log (S : ℝ) / Real.log 2) := by positivity
  have hdiv : ((S : ℝ) / 2) / (C_log * (Real.log (S : ℝ) / Real.log 2)) ≤
      (E_low.card : ℝ) + 2 * (E_hov.card : ℝ) :=
    (div_le_iff₀ hden_pos).mpr hcomb
  have hlhs_eq : (Real.log 2 / (2 * C_log)) * (S : ℝ) / Real.log (S : ℝ) =
      ((S : ℝ) / 2) / (C_log * (Real.log (S : ℝ) / Real.log 2)) := by
    field_simp [hl2_pos.ne', hClog_pos.ne', hlogS_pos.ne']
  exact hlhs_eq.symm ▸ hdiv

/-- **Principal Declaration `#499` (`Track 72C`: Heterogeneous Total-Skew Pinsker, Log-Free
Multi-Shell Linear KL Collapse, Global Steiner `x_min` Ceiling, & `O(log S)` Box-Scale Exits):** -/
theorem multi_shell_log_free_pinsker_pinch_and_global_steiner_log_scale :
    (∀ {E P j_star J : ℕ}, 1 ≤ E → 1 ≤ P → ∀ (v : ℕ → ℝ), (∀ j, 0 ≤ v j) →
      ∀ (L K : Fin E → ℕ), (∀ e, 1 ≤ L e) → (∑ e : Fin E, L e ≤ P) → (∀ e, K e ≤ L e) →
      ∀ {c_top c₀ κ θ : ℝ}, 0 ≤ c_top → 0 ≤ c₀ →
      c_top * (P : ℝ) ^ (θ - κ) ≤ ∑ j ∈ Finset.Ico j_star J, v j / (2 : ℝ) ^ j →
      c₀ * (P : ℝ) ^ (1 + κ - θ) ≤ (j_star : ℝ) * (2 : ℝ) ^ j_star →
      (Real.log 2 / Real.log 3) * ∑ j ∈ Finset.Ico j_star J, (j : ℝ) * v j ≤
        ∑ e : Fin E, ((L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ)) →
      let p₀ := Real.log 2 / Real.log 3
      ((2 / Real.log 2) * (c_top * c₀ * p₀) ^ 2) * (P : ℝ) ≤
        ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
          ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) ∧
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) → ∀ {κ C_κ : ℝ},
      CollatzAnalytic.HasTwoLogMeasure κ C_κ →
      ∀ (v_min : Fin m), (∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v) →
      (x v_min : ℝ) ≤ (c : ℝ) * C_κ * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ (1 + κ)) ∧
    (TubeOutputModTwoPowL2Bound → TwoThreeLogIrrationalityExponentTwo →
      ∀ {C_box κ : ℝ}, 1 ≤ C_box → 0 ≤ κ →
      let C_log := (Real.log (36 * C_box) / Real.log 2 + 130) + (1 + κ)
      ∃ S₁ : ℕ, 3 ≤ S₁ ∧ ∀ (S x_min : ℕ), S₁ ≤ S → 3 ≤ x_min →
        iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
          (iterShortcut t x_min : ℝ) ≤ 35 * (x_min : ℝ)) →
        (x_min : ℝ) ≤ C_box * (S : ℝ) ^ (1 + κ) →
        let E_low := (Finset.range S).filter (fun t =>
          10 * iterShortcut t x_min ≤ 53 * x_min ∧ 53 * x_min < 10 * iterShortcut ((t + 1) % S) x_min)
        let E_hov := hoverExitSet S x_min (53 / 10) 35
        (Real.log 2 / (2 * C_log)) * (S : ℝ) / Real.log (S : ℝ) ≤
          (E_low.card : ℝ) + 2 * (E_hov.card : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E P j_star J hE hP v hv L K hL hLs hK c_top c₀ κ θ hct hc0 htop hcut hsk
    exact multi_shell_log_free_pinsker_linear_kl hE hP v hv L K hL hLs hK hct hc0 htop hcut hsk
  · intro c m x a hp hgt κ C_κ hmeas v_min hvm
    exact global_steiner_xmin_ceiling x a hp hgt hmeas v_min hvm
  · intro hl2 hmu C_box κ hC hκ
    exact tube_output_l2_global_steiner_forcing_log_exits hl2 hmu hC hκ

end CollatzAnalytic.MultiShellLogFreePinskerPinchAndGlobalSteinerLogScaleCore

-- APAF Bioinformatics | MultiShellLogFreePinskerPinchAndGlobalSteinerLogScaleCore.lean | Approved | 2026-12-16
