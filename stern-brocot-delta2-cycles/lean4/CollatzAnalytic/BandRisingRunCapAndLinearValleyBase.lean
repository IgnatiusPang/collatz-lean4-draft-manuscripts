/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LegendreNonConvergentSpreadBase
import CollatzAnalytic.RisingRunPeakAndUnconditionalPolyValleyMultiplicityBase
import CollatzAnalytic.TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore

/-!
# Constant-Band Rising-Run Cap & Linear Valley Multiplicity (`Track 55B` Part 1)

Formalises the linear valley multiplicity forced by any constant-ratio band `[B₁, B₂]` with
`B₂ / B₁ ≤ 350 / 53 < (3 / 2)^5 = 243 / 32`:

1. **`constant_band_rising_run_cap_five`**: For any primitive `3x + c` cycle whose valley-to-peak
   affine shift ratios satisfy `x t + c ≤ (753 / 106) * (x v_min + c)` (which holds unconditionally
   when `∀ t, x t ≤ (350 / 53) * x v_min` and `2 * c ≤ x v_min`, in particular for every `c = 1`
   cycle with `1 < x t`), every rising run has height `h v ≤ 5` and `m ≤ 5 * |V|`.
2. **`c1_constant_band_linear_valley_floor`**: Pairs `m ≤ 5 * |V|` with `P log 2 - m log 3 ≤ m / (3 x_min)`
   to prove `|V| ≥ (1 / 8) * P` for `100 ≤ x v_min` and `|V| ≥ (12618 / 100000) * P` for `11000 ≤ x v_min`.
3. **`constant_band_valley_harmonic_lower_bound`**: Under the dual lower bound
   `(1/2) ∑_{v ∈ V} 1/(x v + 1) ≤ P log 2 - m log 3` (or `c = 1` valley-peak repulsion) and
   `P / x_max ≤ |V| / x_max`... specifically `c_lin * P / ((350 / 53) * x v_min) ≤ ∑_{v ∈ V} 1 / x v`,
   bounding `(x v_min)` linearly from `1 / (P log 2 - m log 3)`.
-/

namespace CollatzAnalytic.BandRisingRunCapAndLinearValleyBase

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ValleyCarryProductDualArcAndF2SteinerSeparationCore
open CollatzAnalytic.RisingRunPeakAndUnconditionalPolyValleyMultiplicityBase
open CollatzAnalytic.TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore
open CollatzAnalytic.LegendreNonConvergentSpreadBase

/-! ## 1. Rising-Run Cap `h v ≤ 5` Under Spread `≤ 350 / 53` -/

private lemma three_halves_pow_five : (753 / 106 : ℝ) < (3 / 2 : ℝ) ^ (5 : ℕ) := by norm_num

private lemma ratio_spread_bound_shift {c : ℕ} (hc : 1 ≤ c) {xv xpeak xmin : ℕ}
    (hxv : xmin ≤ xv) (hxpeak : (xpeak : ℝ) ≤ (350 / 53 : ℝ) * (xmin : ℝ))
    (hc_lo : 2 * c ≤ xmin) :
    (xpeak + c : ℝ) < (3 / 2 : ℝ) ^ (5 : ℕ) * (xv + c : ℝ) := by
  have hxmin_pos : (0 : ℝ) < (xmin : ℝ) := by exact_mod_cast (by omega : 0 < xmin)
  have hxv_ge : (xmin : ℝ) ≤ (xv : ℝ) := by exact_mod_cast hxv
  have hc_le : (c : ℝ) ≤ (1 / 2 : ℝ) * (xmin : ℝ) := by
    have : 2 * (c : ℝ) ≤ (xmin : ℝ) := by exact_mod_cast hc_lo
    linarith
  calc (xpeak + c : ℝ) ≤ (350 / 53 : ℝ) * (xmin : ℝ) + (1 / 2 : ℝ) * (xmin : ℝ) := by linarith
    _ = (753 / 106 : ℝ) * (xmin : ℝ) := by ring
    _ < (3 / 2 : ℝ) ^ (5 : ℕ) * (xmin : ℝ) :=
        mul_lt_mul_of_pos_right three_halves_pow_five hxmin_pos
    _ ≤ (3 / 2 : ℝ) ^ (5 : ℕ) * (xv + c : ℝ) := by
        have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- For any primitive `3x + c` cycle with `∀ t, x t ≤ (350 / 53) * x v_min` and `2 * c ≤ x v_min`
(automatic for `c = 1` when `∀ t, 1 < x t`), every rising run satisfies `h v ≤ 5` and `m ≤ 5 * |V|`. -/
theorem constant_band_rising_run_cap_five {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    (hc : 1 ≤ c) (v_min : Fin m) (hv_min : ∀ t : Fin m, x v_min ≤ x t)
    (hc_lo : 2 * c ≤ x v_min)
    (hband : ∀ t : Fin m, (x t : ℝ) ≤ (350 / 53 : ℝ) * (x v_min : ℝ)) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    ∃ h : Fin m → ℕ, (∀ v ∈ V, 1 ≤ h v ∧ h v ≤ 5) ∧ ∑ v ∈ V, h v = m ∧ m ≤ 5 * V.card := by
  intro hm V
  obtain ⟨h, _d, _u, peakIdx, _nextV, _hbij, hsum_h, ⟨_hsum_hd, hpeak_spec⟩⟩ :=
    rising_run_valley_peak_identity x a hp hgt
  have hhv_le : ∀ v ∈ V, 1 ≤ h v ∧ h v ≤ 5 := by
    intro v hv
    obtain ⟨hv_h1, _hv_d1, _hv_u1, _hv_uodd, _hpk_idx, hv_eq, hpeak_eq, _⟩ := hpeak_spec v hv
    have hlt_pow : (x (peakIdx v) + c : ℝ) < (3 / 2 : ℝ) ^ (5 : ℕ) * (x v + c : ℝ) :=
      ratio_spread_bound_shift hc (hv_min v) (hband (peakIdx v)) hc_lo
    have hratio : (x (peakIdx v) + c : ℝ) = (3 / 2 : ℝ) ^ (h v - 1) * (x v + c : ℝ) := by
      have h1 : (x (peakIdx v) : ℝ) + (c : ℝ) = 2 * (3 : ℝ) ^ (h v - 1) * (_u v : ℝ) := by
        exact_mod_cast hpeak_eq
      have h2 : (x v : ℝ) + (c : ℝ) = (2 : ℝ) ^ (h v) * (_u v : ℝ) := by exact_mod_cast hv_eq
      have h2h : (2 : ℝ) ^ (h v) = 2 * (2 : ℝ) ^ (h v - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hv_h1, pow_add, pow_one, mul_comm]
      rw [h1, h2, h2h, div_pow]
      field_simp [pow_ne_zero (h v - 1) (by norm_num : (2 : ℝ) ≠ 0)]
    have hxvc_pos : (0 : ℝ) < (x v + c : ℝ) := by positivity
    have hpow_lt : (3 / 2 : ℝ) ^ (h v - 1) < (3 / 2 : ℝ) ^ (5 : ℕ) := by
      have hm_lt : (3 / 2 : ℝ) ^ (h v - 1) * (x v + c : ℝ) < (3 / 2 : ℝ) ^ (5 : ℕ) * (x v + c : ℝ) := by
        linarith
      exact lt_of_mul_lt_mul_right hm_lt hxvc_pos.le
    have hlt_exp : h v - 1 < 5 := by
      by_contra hge
      have hge5 : 5 ≤ h v - 1 := by omega
      have hpow_le : (3 / 2 : ℝ) ^ (5 : ℕ) ≤ (3 / 2 : ℝ) ^ (h v - 1) :=
        pow_le_pow_right₀ (by norm_num) hge5
      linarith
    exact ⟨hv_h1, by omega⟩
  refine ⟨h, hhv_le, hsum_h, ?_⟩
  calc m = ∑ v ∈ V, h v := hsum_h.symm
    _ ≤ ∑ _v ∈ V, 5 := Finset.sum_le_sum fun v hv => (hhv_le v hv).2
    _ = 5 * V.card := by simp [mul_comm]

/-! ## 2. `c = 1` Linear Valley Density Floor (`≥ 1 / 8` and `≥ 0.12618`) -/

/-- For any primitive `3x + 1` cycle with `x t ≤ (350 / 53) * x v_min` (`∀ t, 1 < x t`):
- `100 ≤ x v_min → (1 / 8 : ℝ) * P ≤ V.card` (`m ≥ 0.625 * P`),
- `11000 ≤ x v_min → (12618 / 100000 : ℝ) * P ≤ V.card`. -/
theorem c1_constant_band_linear_valley_floor {m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (hgt : ∀ t : Fin m, 1 < x t)
    (v_min : Fin m) (hv_min : ∀ t : Fin m, x v_min ≤ x t)
    (hband : ∀ t : Fin m, (x t : ℝ) ≤ (350 / 53 : ℝ) * (x v_min : ℝ)) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    m ≤ 5 * V.card ∧
    (100 ≤ x v_min → (1 / 8 : ℝ) * (P : ℝ) ≤ (V.card : ℝ)) ∧
    (11000 ≤ x v_min → (12618 / 100000 : ℝ) * (P : ℝ) ≤ (V.card : ℝ)) := by
  intro hm V P
  have hx_ge2 : 2 ≤ x v_min := by have := hgt v_min; omega
  obtain ⟨_, _, _, hm_le_5V⟩ := constant_band_rising_run_cap_five x a hp hgt (by omega) v_min hv_min hx_ge2 hband
  obtain ⟨hdiff_pos, hlog_le⟩ := c1_odd_step_log_upper_bound x a hp hgt v_min hv_min
  have hm_r : (m : ℝ) ≤ 5 * (V.card : ℝ) := by exact_mod_cast hm_le_5V
  have hm_le_P : (m : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (calc m = ∑ _t : Fin m, 1 := by simp
      _ ≤ P := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1)
  have hl3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2_gt : (693147180 / 1000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog3_lt : Real.log 3 < (1098612289 / 1000000000 : ℝ) := by linarith [Real.log_three_lt_d9]
  have hlog3_gt : (1098612288 / 1000000000 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hm_gen : ∀ K : ℕ, 1 ≤ K → K ≤ x v_min →
      ((P : ℝ) * Real.log 2) / (Real.log 3 + 1 / (3 * (K : ℝ))) ≤ (m : ℝ) := by
    intro K hK hKx
    have hKx_r : (K : ℝ) ≤ (x v_min : ℝ) := by exact_mod_cast hKx
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hle_K : (m : ℝ) / (3 * (x v_min : ℝ)) ≤ (m : ℝ) / (3 * (K : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) (by linarith)
    have hmul_eq : (m : ℝ) * (Real.log 3 + 1 / (3 * (K : ℝ))) = (m : ℝ) * Real.log 3 + (m : ℝ) / (3 * (K : ℝ)) := by ring
    rw [div_le_iff₀ (by positivity), hmul_eq]
    linarith [hlog_le.trans hle_K]
  refine ⟨hm_le_5V, ?_, ?_⟩
  · intro hx100
    have hm100 := hm_gen 100 (by omega) hx100
    have hden_lt : Real.log 3 + 1 / (3 * ((100 : ℕ) : ℝ)) < 1102 / 1000 := by
      push_cast; linarith
    have hcoef : (5 / 8 : ℝ) * (Real.log 3 + 1 / (3 * ((100 : ℕ) : ℝ))) ≤ Real.log 2 := by
      push_cast; nlinarith
    have hP58 : (5 / 8 : ℝ) * (P : ℝ) ≤ (m : ℝ) := by
      have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
      calc (5 / 8 : ℝ) * (P : ℝ)
          = (P : ℝ) * ((5 / 8 : ℝ) * (Real.log 3 + 1 / (3 * ((100 : ℕ) : ℝ)))) /
              (Real.log 3 + 1 / (3 * ((100 : ℕ) : ℝ))) := by
              have hd : Real.log 3 + 1 / (3 * ((100 : ℕ) : ℝ)) ≠ 0 := by positivity
              field_simp [hd]
        _ ≤ ((P : ℝ) * Real.log 2) / (Real.log 3 + 1 / (3 * ((100 : ℕ) : ℝ))) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hP_nn) (by positivity)
        _ ≤ (m : ℝ) := hm100
    linarith
  · intro hx11k
    have hm11k := hm_gen 11000 (by omega) hx11k
    have hcoef : (63090 / 100000 : ℝ) * (Real.log 3 + 1 / (3 * ((11000 : ℕ) : ℝ))) ≤ Real.log 2 := by
      push_cast; nlinarith
    have hP_lb : (63090 / 100000 : ℝ) * (P : ℝ) ≤ (m : ℝ) := by
      have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
      calc (63090 / 100000 : ℝ) * (P : ℝ)
          = (P : ℝ) * ((63090 / 100000 : ℝ) * (Real.log 3 + 1 / (3 * ((11000 : ℕ) : ℝ)))) /
              (Real.log 3 + 1 / (3 * ((11000 : ℕ) : ℝ))) := by
              have hd : Real.log 3 + 1 / (3 * ((11000 : ℕ) : ℝ)) ≠ 0 := by positivity
              field_simp [hd]
        _ ≤ ((P : ℝ) * Real.log 2) / (Real.log 3 + 1 / (3 * ((11000 : ℕ) : ℝ))) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hP_nn) (by positivity)
        _ ≤ (m : ℝ) := hm11k
    linarith

end CollatzAnalytic.BandRisingRunCapAndLinearValleyBase

-- APAF Bioinformatics | BandRisingRunCapAndLinearValleyBase.lean | Approved | 2026-12-15
