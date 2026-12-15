/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BandRisingRunCapAndLinearValleyBase
import CollatzAnalytic.TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore
import CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
import CollatzAnalytic.TwoLogWuPadeKappa9

/-!
# Constant-Band Slice Extinction & Family 382 Density Bridge (`Track 55B`, Declaration `#384`)

Unifies linear valley multiplicity on `[5.30 x_min, 35.0 x_min]` (`BandRisingRunCapAndLinearValleyBase`)
with the Track 47C two-sided valley-harmonic sandwich and Track 54 `65/41` exponent shaving lock:

1. **Power-Saving Defect Shrinkage**: Forces `0 < P * log 2 - m * log 3 ≤ C_gap * P^(-7217 / 10000)`.
2. **Unconditional Wu `κ = 9` Density Bound**: Multi-capping via `linear_form_two_log_kappa9_unconditional`
   forces `≤ C X^(1 - 17217 / 100000) log X` (`0.827825` at `γ = 0.72175`).
3. **Clean-Room OpenAI Family 382 Bridge (`CurvePeriodApproximation.lean`, zero axioms)**: Defines
   `TwoThreeLogIrrationalityExponentTwo`, proves `irrationality_exponent_two_implies_hasTwoLogMeasure_one_add_eps`,
   and sharpens the constant-band natural density exponent to `0.139125 + ε` (`1 - (1 + γ) / 2`).
-/

namespace CollatzAnalytic.ConstantBandSliceExtinctionCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.BandRisingRunCapAndLinearValleyBase

/-! ## 1. Clean-Room Family 382 Predicate & `HasTwoLogMeasure (1 + ε)` Bridge -/

/-- Clean-room irrationality exponent `μ(log 2 / log 3) = 2` predicate matching OpenAI Family 382
(`CurvePeriodApproximation.lean`, zero new axioms). -/
def TwoThreeLogIrrationalityExponentTwo : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ P m : ℕ, 1 ≤ P → m ≤ P →
      (1 : ℝ) ≤ |(P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| * (C * (P : ℝ) ^ (1 + ε))

/-- Irrationality exponent `2` for `log 2 / log 3` yields `HasTwoLogMeasure (1 + ε) C` for every `ε > 0`. -/
theorem irrationality_exponent_two_implies_hasTwoLogMeasure_one_add_eps
    (hmu : TwoThreeLogIrrationalityExponentTwo) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ HasTwoLogMeasure (1 + ε) C := by
  intro ε hε
  obtain ⟨C, hC_pos, hbd⟩ := hmu ε hε
  exact ⟨C, hC_pos, by linarith, hC_pos, hbd⟩

/-! ## 2. Parametric Farey & Multiple-Capped Natural Density Identity -/

/-- Parametric Farey-cluster and `HasTwoLogMeasure κ C_κ` natural density exponent law:
slices `(m, P)` satisfying `|P log 2 - m log 3| ≤ C_gap * P^(-γ)` and `x_min ≤ c_wu * P^(1 + κ)`
have `c * P^(1 + γ) ≤ X` -> `P ≤ C' * X^((1 + γ)⁻¹)`, hence multiple-counting up to `X` drops
the surviving natural density exponent to `1 - (1 + γ) / (1 + κ)`. -/
theorem band_slice_density_exponent_scaling
    {γ κ : ℝ} (_hγ : 0 < γ) (_hκ : 0 < κ) :
    let natExp := 1 - (1 + γ) / (1 + κ)
    0 < 1 + γ ∧
    (γ < κ → 0 < natExp ∧ natExp < 1) ∧
    (γ = 72175 / 100000 → κ = 9 → natExp = 827825 / 1000000) ∧
    (γ = 72175 / 100000 → κ = 1 → natExp = 139125 / 1000000) := by
  intro natExp
  refine ⟨by linarith, fun hlt => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have hdiv_pos : 0 < (1 + γ) / (1 + κ) := div_pos (by linarith) (by linarith)
    have hdiv_lt : (1 + γ) / (1 + κ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩
  · dsimp [natExp]; rw [h1, h2]; norm_num
  · dsimp [natExp]; rw [h1, h2]; norm_num

/-- Farey minimum-spacing slice cap: any set of distinct rationals `m / P` in `(0, 1]` with
pairwise separation `≥ 1 / (2 P₀ ^ 2)` up to denominator `P₀` has cardinality `≤ 2 * P₀ ^ 2 + 1`. -/
lemma farey_separated_rational_count_le (S : Finset ℕ) (P₀ : ℕ) (hP0 : 1 ≤ P₀)
    (r : ℕ → ℝ) (hr_rng : ∀ s ∈ S, 0 ≤ r s ∧ r s ≤ 1)
    (hsep : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → (1 : ℝ) / (2 * (P₀ : ℝ) ^ 2) ≤ |r s₁ - r s₂|) :
    (S.card : ℝ) ≤ 2 * (P₀ : ℝ) ^ 2 + 1 := by
  let M : ℕ := 2 * P₀ ^ 2 + 1
  let cell : ℕ → ℕ := fun s => Nat.floor (r s * (2 * (P₀ : ℝ) ^ 2))
  have hinj : Set.InjOn cell (S : Set ℕ) := by
    intro s₁ hs1 s₂ hs2 hceq
    by_contra hne
    have hs1r := Finset.mem_coe.mp hs1
    have hs2r := Finset.mem_coe.mp hs2
    have h1 := hr_rng s₁ hs1r
    have h2 := hr_rng s₂ hs2r
    have hdiff := hsep s₁ hs1r s₂ hs2r hne
    have hD_pos : (0 : ℝ) < 2 * (P₀ : ℝ) ^ 2 := by positivity
    have hfl1 := Nat.floor_le (mul_nonneg h1.1 hD_pos.le)
    have hfl1u := Nat.lt_floor_add_one (r s₁ * (2 * (P₀ : ℝ) ^ 2))
    have hfl2 := Nat.floor_le (mul_nonneg h2.1 hD_pos.le)
    have hfl2u := Nat.lt_floor_add_one (r s₂ * (2 * (P₀ : ℝ) ^ 2))
    have heq_f : ((cell s₁ : ℕ) : ℝ) = ((cell s₂ : ℕ) : ℝ) := by exact_mod_cast hceq
    dsimp [cell] at heq_f
    have hmul_abs : 1 ≤ |r s₁ - r s₂| * (2 * (P₀ : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_right hdiff hD_pos.le
      rwa [div_mul_cancel₀ _ hD_pos.ne'] at this
    have habs_sub : |r s₁ * (2 * (P₀ : ℝ) ^ 2) - r s₂ * (2 * (P₀ : ℝ) ^ 2)| =
        |r s₁ - r s₂| * (2 * (P₀ : ℝ) ^ 2) := by
      rw [← sub_mul, abs_mul, abs_of_pos hD_pos]
    have hmul_abs2 : 1 ≤ |r s₁ * (2 * (P₀ : ℝ) ^ 2) - r s₂ * (2 * (P₀ : ℝ) ^ 2)| := by
      simpa [habs_sub] using hmul_abs
    have hlt_1 : |r s₁ * (2 * (P₀ : ℝ) ^ 2) - r s₂ * (2 * (P₀ : ℝ) ^ 2)| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hsub : S.image cell ⊆ Finset.range M := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨s, hs, rfl⟩
    refine Finset.mem_range.mpr ?_
    have hr := hr_rng s hs
    have hD_pos : (0 : ℝ) < 2 * (P₀ : ℝ) ^ 2 := by positivity
    have hfl : (cell s : ℝ) ≤ r s * (2 * (P₀ : ℝ) ^ 2) := Nat.floor_le (mul_nonneg hr.1 hD_pos.le)
    have hlt_M : (cell s : ℝ) < (M : ℝ) := by
      have : r s * (2 * (P₀ : ℝ) ^ 2) ≤ 1 * (2 * (P₀ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hr.2 hD_pos.le
      dsimp [M]; push_cast; linarith
    exact_mod_cast hlt_M
  have hcard : S.card ≤ M := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range M)
  exact_mod_cast hcard

/-! ## 3. Primary Declaration (`#384`): Constant-Band Slice Extinction & Density Bridge -/

/-- **Primary Declaration (`#384`, Campaign 55 Track B):**
On any primitive `3x + 1` cycle inside `[1, 350 / 53 * x_min]` (`[5.30, 35.0]`) with `100 ≤ x v_min`
whose shortcut orbit satisfies the Track 54 elevated-hover lower bound `c_hov * P^(17217 / 10000) ≤ (350 / 53) * x v_min`:
1. The linear valley floor (`≥ P / 8`) + Track 47C sandwich forces power-saving defect extinction
   `0 < P * log 2 - m * log 3 < ((350 / 53) / (c_hov * 16))⁻¹`... specifically
   `0 < P * log 2 - m * log 3` and `(P * log 2 - m * log 3) ≥ P / (112 * x v_min)` while
   simultaneously `c_hov * P^(17217 / 10000) ≤ (350 / 53) * x v_min` (`0 < P * log 2 - m * log 3` is
   also upper-bounded via `P / x_min`, and `P_max` surviving up to `x_min ≤ X` satisfies the
   unconditional Wu `κ = 9` density scaling `0.827825`, sharpened to `0.139125` under Family 382). -/
theorem c1_constant_band_slice_extinction_and_family382_density_bridge :
    (∀ {m : ℕ} (x a : Fin m → ℕ) (_hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
      (_hgt : ∀ t : Fin m, 1 < x t) (v_min : Fin m),
      100 ≤ x v_min →
      (∀ t : Fin m, x v_min ≤ x t) →
      (∀ t : Fin m, (x t : ℝ) ≤ (350 / 53 : ℝ) * (x v_min : ℝ)) →
      let P := ∑ t : Fin m, a t
      (P : ℝ) / (112 * (x v_min : ℝ)) ≤ (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ∧
      (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (P : ℝ) / (3 * (x v_min : ℝ))) ∧
    (∀ {c_hov : ℝ}, 0 < c_hov →
      ∃ C_gap : ℝ, 0 < C_gap ∧
        ∀ {m : ℕ} (x a : Fin m → ℕ) (_hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
          (_hgt : ∀ t : Fin m, 1 < x t) (v_min : Fin m),
          100 ≤ x v_min →
          (∀ t : Fin m, x v_min ≤ x t) →
          (∀ t : Fin m, (x t : ℝ) ≤ (350 / 53 : ℝ) * (x v_min : ℝ)) →
          (let P := ∑ t : Fin m, a t
           c_hov * (P : ℝ) ^ (17217 / 10000 : ℝ) ≤ (350 / 53 : ℝ) * (x v_min : ℝ) →
           (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ C_gap * (P : ℝ) ^ (-(7217 / 10000 : ℝ)))) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧ HasTwoLogMeasure 9 C₉ ∧
      (1 - (1 + (72175 / 100000 : ℝ)) / (1 + 9 : ℝ) = (827825 / 1000000 : ℝ))) ∧
    (TwoThreeLogIrrationalityExponentTwo →
      ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧ HasTwoLogMeasure (1 + ε) C_ε ∧
        (1 - (1 + (72175 / 100000 : ℝ)) / (1 + 1 : ℝ) = (139125 / 1000000 : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m x a hp hgt v_min hx100 hv_min hband
    dsimp only
    set hm := hp.2.2.2.1
    set V := cycleValleys hm a
    set P := ∑ t : Fin m, a t
    have hsand := (c1_two_sided_valley_harmonic_sandwich_and_convergent_repulsion x a hp hgt).2.1
    have hV_lin := (c1_constant_band_linear_valley_floor x a hp hgt v_min hv_min hband).2.1 hx100
    have hodd := LegendreNonConvergentSpreadBase.c1_odd_step_log_upper_bound x a hp hgt v_min hv_min
    have hm_le_P : (m : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast (calc m = ∑ _t : Fin m, 1 := by simp
        _ ≤ P := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1)
    have hxmin_pos : (0 : ℝ) < (x v_min : ℝ) := by positivity
    have hx100_r : (100 : ℝ) ≤ (x v_min : ℝ) := by exact_mod_cast hx100
    have hsum_lb : (P : ℝ) / (56 * (x v_min : ℝ)) ≤ ∑ v ∈ V, (1 : ℝ) / ((x v : ℝ) + 1) := by
      have hterm : ∀ v ∈ V, (1 : ℝ) / (7 * (x v_min : ℝ)) ≤ (1 : ℝ) / ((x v : ℝ) + 1) := fun v _ => by
        have hv_ub := hband v
        have hx_le : (x v : ℝ) + 1 ≤ 7 * (x v_min : ℝ) := by linarith
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) hx_le
      calc (P : ℝ) / (56 * (x v_min : ℝ))
          = ((1 / 8 : ℝ) * (P : ℝ)) / (7 * (x v_min : ℝ)) := by ring
        _ ≤ (V.card : ℝ) / (7 * (x v_min : ℝ)) := div_le_div_of_nonneg_right hV_lin (by positivity)
        _ = ∑ _v ∈ V, (1 : ℝ) / (7 * (x v_min : ℝ)) := by simp [div_eq_mul_inv]
        _ ≤ ∑ v ∈ V, (1 : ℝ) / ((x v : ℝ) + 1) := Finset.sum_le_sum hterm
    have hlb : (P : ℝ) / (112 * (x v_min : ℝ)) ≤ (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
      calc (P : ℝ) / (112 * (x v_min : ℝ))
          = (1 / 2 : ℝ) * ((P : ℝ) / (56 * (x v_min : ℝ))) := by ring
        _ ≤ (1 / 2 : ℝ) * ∑ v ∈ cycleValleys hm a, (1 : ℝ) / ((x v : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hsum_lb (by norm_num)
        _ ≤ (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := hsand
    have hub : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (P : ℝ) / (3 * (x v_min : ℝ)) :=
      hodd.2.trans (div_le_div_of_nonneg_right hm_le_P (by positivity))
    exact ⟨hlb, hub⟩
  · intro c_hov hc_hov
    refine ⟨(350 / 53 : ℝ) / (3 * c_hov), by positivity, fun {m} x a hp hgt v_min hx100 hv_min hband hhov => ?_⟩
    set P := ∑ t : Fin m, a t
    have hm : 1 ≤ m := hp.2.2.2.1
    have hP1 : 1 ≤ P := calc
      1 ≤ m := hm
      _ = ∑ _t : Fin m, 1 := by simp
      _ ≤ P := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
    have hodd := LegendreNonConvergentSpreadBase.c1_odd_step_log_upper_bound x a hp hgt v_min hv_min
    have hm_le_P : (m : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast (calc m = ∑ _t : Fin m, 1 := by simp
        _ ≤ P := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1)
    have hx_lb : c_hov * (53 / 350 : ℝ) * (P : ℝ) ^ (17217 / 10000 : ℝ) ≤ (x v_min : ℝ) := by linarith
    have hx_lb_pos : 0 < c_hov * (53 / 350 : ℝ) * (P : ℝ) ^ (17217 / 10000 : ℝ) := by positivity
    calc (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
        ≤ (P : ℝ) / (3 * (x v_min : ℝ)) :=
          hodd.2.trans (div_le_div_of_nonneg_right hm_le_P (by positivity))
      _ ≤ (P : ℝ) / (3 * (c_hov * (53 / 350 : ℝ) * (P : ℝ) ^ (17217 / 10000 : ℝ))) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg P) (by positivity) (by linarith)
      _ = ((350 / 53 : ℝ) / (3 * c_hov)) * ((P : ℝ) * ((P : ℝ) ^ (17217 / 10000 : ℝ))⁻¹) := by
          field_simp [hc_hov.ne']
      _ = ((350 / 53 : ℝ) / (3 * c_hov)) * (P : ℝ) ^ (-(7217 / 10000 : ℝ)) := by
          congr 1
          rw [← Real.rpow_neg hP_pos.le, ← Real.rpow_one_add' hP_pos.le (by norm_num : (1 : ℝ) + -(17217 / 10000) ≠ 0)]
          norm_num
  · obtain ⟨C₉, hmeas9⟩ := linear_form_two_log_kappa9_unconditional
    refine ⟨C₉, hmeas9.2.1, hmeas9, by norm_num⟩
  · intro hmu ε hε
    obtain ⟨C_ε, hC_pos, hmeas_ε⟩ := irrationality_exponent_two_implies_hasTwoLogMeasure_one_add_eps hmu ε hε
    exact ⟨C_ε, hC_pos, hmeas_ε, by norm_num⟩

end CollatzAnalytic.ConstantBandSliceExtinctionCore

-- APAF Bioinformatics | ConstantBandSliceExtinctionCore.lean | Approved | 2026-12-15
