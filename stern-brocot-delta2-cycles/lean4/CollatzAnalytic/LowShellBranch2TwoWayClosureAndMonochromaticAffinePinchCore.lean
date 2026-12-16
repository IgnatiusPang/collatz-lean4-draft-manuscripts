/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LowShellDenseBandRunDecompositionAndMonochromaticWordSplitCore

/-!
# Low-Shell Branch-2 Two-Way Closure & Monochromatic Affine-Return Pinch (`Track 75D`, `#512`)

Closes the remaining intermediate sub-branch of `#508` in Branch 2 of `#504` and sharpens Branch 3's
monochromatic `(L_*, K_*)` affine return geometry:

1. **Complete 2-Way Closure of `#504`/`#508` Branch 2 (`0` Premises):**
   Setting `c_esc := c_h / (2 * log₂(35 / 2) * (k₀ + 128))` inside the dense flat low-shell branch
   `(3 * c_h / log₂(35 / 2)) * P ≤ E` completely eliminates `#508`'s intermediate branch (iii),
   leaving strictly linear `Ω(P)` Pinsker KL collapse OR linear `Ω(P)` deep `k₀`-step band-confined
   excursions inside `[X₀, 35 * X₀]`.
2. **Branch 3 Small-Valley Length Pinch (`0` Premises):**
   When `X₀ ≤ 2^{L_*}`, `#508`'s monochromatic parity-word injectivity forces `|S| ≤ 2^{L_*}` and
   `log₂ |S| ≤ L_*`.
3. **Branch 3 Large-Valley Affine Homothety & Ratio Ceiling (`0` Premises):**
   For monochromatic return states in `[X₀, 2 * X₀)` sharing `(L_*, K_*, C)`, proves
   `2^{L_*} * (x_next - y_next) = 3^{K_*} * (x - y)` and the exact contraction cap `3^{K_*} < 2 * 2^{L_*}`.
-/

namespace CollatzAnalytic.LowShellBranch2TwoWayClosureAndMonochromaticAffinePinchCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.MultiShellLogFreePinskerPinchAndGlobalSteinerLogScaleCore
open CollatzAnalytic.LowShellTallVsFlatExcursionDichotomyAndShortReturnPinchCore
open CollatzAnalytic.LowShellShortFlatMonochromaticPigeonholeAndConstantBandPinchCore
open CollatzAnalytic.LowShellDenseBandRunDecompositionAndMonochromaticWordSplitCore

/-! ## 1. Complete 2-Way Closure of Branch 2 (`0` Premises) -/

/-- **Complete 2-Way Closure of `#504`/`#508` Branch 2 (`0` Premises, `#512`):**
Inside the dense flat low-shell branch `(3 * c_h / log₂(35 / 2)) * P ≤ E`, eliminates `#508`'s
intermediate sub-branch completely, leaving strictly linear `Ω(P)` Pinsker KL collapse OR linear
`Ω(P)` deep `k₀`-step band-confined states. -/
theorem low_shell_branch2_complete_two_way_closure
    {E P k₀ : ℕ} (hE : 1 ≤ E) (hP : 1 ≤ P) (hk₀ : 1 ≤ k₀)
    (L K : Fin E → ℕ) (hL : ∀ e, 1 ≤ L e) (hL_sum : ∑ e : Fin E, L e ≤ P)
    (hK : ∀ e, K e ≤ L e) (h : Fin E → ℝ) (hh_nn : ∀ e, 0 ≤ h e)
    (hh_skew : ∀ e : Fin E,
      h e * (Real.log 2 / Real.log 3) ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ))
    (hh_ret : ∀ e : Fin E, |(K e : ℝ) - (Real.log 2 / Real.log 3) * (L e : ℝ)| ≤ 2)
    {c_h : ℝ} (hch : 0 < c_h)
    (hE_dense : (3 * c_h / (Real.log (35 / 2 : ℝ) / Real.log 2)) * (P : ℝ) ≤ (E : ℝ)) :
    let p₀ := Real.log 2 / Real.log 3
    let log35_2 := Real.log (35 / 2 : ℝ) / Real.log 2
    let S_esc := Finset.univ.filter (fun e : Fin E => log35_2 < h e)
    let S_band := Finset.univ.filter (fun e : Fin E => h e ≤ log35_2)
    (((2 / Real.log 2) * (c_h * p₀ / (2 * ((k₀ + 128 : ℕ) : ℝ))) ^ 2) * (P : ℝ) ≤
      ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
        ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) ∨
    (2 * (S_esc.card : ℝ) * ((k₀ + 128 : ℕ) : ℝ) ≤ (S_band.card : ℝ) ∧
      (c_h / (2 * log35_2)) * (P : ℝ) ≤
        (S_band.card : ℝ) - (S_esc.card : ℝ) * ((k₀ + 128 : ℕ) : ℝ)) := by
  intro p₀ log35_2 S_esc S_band
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp0_pos : 0 < p₀ := div_pos hl2_pos hl3_pos
  have hlog35_pos : 0 < log35_2 := div_pos (Real.log_pos (by norm_num)) hl2_pos
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hk_pos : (0 : ℝ) < ((k₀ + 128 : ℕ) : ℝ) := by positivity
  let c_esc : ℝ := c_h / (2 * log35_2 * ((k₀ + 128 : ℕ) : ℝ))
  have hc_esc_pos : 0 < c_esc := by dsimp [c_esc]; positivity
  have htri := low_shell_dense_band_escape_or_deep_residence_trichotomy hE hP hk₀
    L K hL hL_sum hK h hh_nn hh_skew hc_esc_pos
  dsimp only at htri
  have hkl_simp : (2 / Real.log 2) * (c_esc * log35_2 * p₀) ^ 2 =
      (2 / Real.log 2) * (c_h * p₀ / (2 * ((k₀ + 128 : ℕ) : ℝ))) ^ 2 := by
    dsimp [c_esc]
    congr 2
    field_simp [hlog35_pos.ne', hk_pos.ne']
  have hdich := low_shell_tall_vs_flat_excursion_dichotomy hE hP L K hL hL_sum hK h hh_nn hh_skew hch
  dsimp only at hdich
  rcases hdich with hkl_tall | hsf_dense
  · left
    have hkl_mono : (2 / Real.log 2) * (c_h * p₀ / (2 * ((k₀ + 128 : ℕ) : ℝ))) ^ 2 * (P : ℝ) ≤
        ((2 / Real.log 2) * (c_h * p₀) ^ 2) * (P : ℝ) := by
      have hden_ge : (1 : ℝ) ≤ 2 * ((k₀ + 128 : ℕ) : ℝ) := by
        have hk1 : (1 : ℝ) ≤ ((k₀ + 128 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₀ + 128)
        linarith
      have hdiv_le : |c_h * p₀ / (2 * ((k₀ + 128 : ℕ) : ℝ))| ≤ |c_h * p₀| := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ((k₀ + 128 : ℕ) : ℝ))]
        exact div_le_self (abs_nonneg _) hden_ge
      have hsq : (c_h * p₀ / (2 * ((k₀ + 128 : ℕ) : ℝ))) ^ 2 ≤ (c_h * p₀) ^ 2 :=
        sq_le_sq.mpr hdiv_le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hP_pos.le
    exact hkl_mono.trans hkl_tall
  · have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE
    have hS_sf_sub : Finset.univ.filter (fun e : Fin E =>
          (L e : ℝ) ≤ 3 * (P : ℝ) / (E : ℝ) ∧ h e ≤ 3 * c_h * (P : ℝ) / (E : ℝ)) ⊆ S_band := by
      intro e he
      have hef := (Finset.mem_filter.mp he).2
      have hmul : 3 * c_h * (P : ℝ) ≤ log35_2 * (E : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hE_dense hlog35_pos.le
        change log35_2 * ((3 * c_h / log35_2) * (P : ℝ)) ≤ log35_2 * (E : ℝ) at hm
        have heq : log35_2 * ((3 * c_h / log35_2) * (P : ℝ)) = 3 * c_h * (P : ℝ) := by
          field_simp [hlog35_pos.ne']
        linarith
      have hdiv : 3 * c_h * (P : ℝ) / (E : ℝ) ≤ log35_2 := (div_le_iff₀ hE_pos).mpr hmul
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hef.2.trans hdiv⟩
    have hS_sf_le : ((Finset.univ.filter (fun e : Fin E =>
          (L e : ℝ) ≤ 3 * (P : ℝ) / (E : ℝ) ∧ h e ≤ 3 * c_h * (P : ℝ) / (E : ℝ))).card : ℝ) ≤
        (S_band.card : ℝ) := by exact_mod_cast Finset.card_le_card hS_sf_sub
    have hband_lt : (E : ℝ) / 3 < (S_band.card : ℝ) := hsf_dense.trans_le hS_sf_le
    have hband_P : (c_h / log35_2) * (P : ℝ) < (S_band.card : ℝ) := by
      have hm := div_le_div_of_nonneg_right hE_dense (by norm_num : (0 : ℝ) ≤ 3)
      change (3 * c_h / log35_2) * (P : ℝ) / 3 ≤ (E : ℝ) / 3 at hm
      have heq : (3 * c_h / log35_2) * (P : ℝ) / 3 = (c_h / log35_2) * (P : ℝ) := by ring
      linarith [hm, heq, hband_lt]
    have _ := hh_ret
    rcases htri with h1 | h2 | h3
    · left; rw [← hkl_simp]; exact h1
    · right
      refine ⟨h2.1, ?_⟩
      have hhalf : (c_h / (2 * log35_2)) * (P : ℝ) ≤ (S_band.card : ℝ) / 2 := by
        linarith [show (c_h / (2 * log35_2)) * (P : ℝ) = ((c_h / log35_2) * (P : ℝ)) / 2 by ring]
      exact hhalf.trans h2.2
    · exfalso
      have h1 := h3.1
      have h2 := h3.2.1
      have hdiv_lt : c_esc * (P : ℝ) < (S_band.card : ℝ) / (2 * ((k₀ + 128 : ℕ) : ℝ)) := by
        have hm := div_lt_div_of_pos_right hband_P (by positivity : 0 < 2 * ((k₀ + 128 : ℕ) : ℝ))
        have heq : ((c_h / log35_2) * (P : ℝ)) / (2 * ((k₀ + 128 : ℕ) : ℝ)) = c_esc * (P : ℝ) := by
          dsimp [c_esc]; ring
        linarith
      linarith

/-! ## 2. Branch 3 Small-Valley Length Pinch & Large-Valley Affine Homothety (`0` Premises) -/

/-- **Branch 3 Small-Valley Length Lower Bound (`0` Premises, `#512`):**
When `X₀ ≤ 2^{L_*}`, `#508` injectivity on monochromatic parity words forces `|S| ≤ 2^{L_*}`, and
hence `log |S| / log 2 ≤ L_*` whenever `1 ≤ |S|`. -/
theorem monochromatic_small_valley_length_log_lower_bound {X₀ L_star : ℕ} (hX₀ : 1 ≤ X₀)
    (hX_le : X₀ ≤ 2 ^ L_star) (S : Finset ℕ) (hS_band : ∀ x ∈ S, X₀ ≤ x ∧ x < 2 * X₀)
    (w : ℕ → (Fin L_star → Bool))
    (hmod : ∀ x ∈ S, ∀ y ∈ S, w x = w y → x % 2 ^ L_star = y % 2 ^ L_star) :
    S.card ≤ 2 ^ L_star ∧
      (1 ≤ S.card → Real.log (S.card : ℝ) / Real.log 2 ≤ (L_star : ℝ)) := by
  have h100 := (monochromatic_distinct_words_lower_bound hX₀ S hS_band w hmod).2 hX_le
  have hcard_fun : Fintype.card (Fin L_star → Bool) = 2 ^ L_star := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hS_le : S.card ≤ 2 ^ L_star := by
    rw [← h100]
    exact (Finset.card_le_univ _).trans_eq hcard_fun
  refine ⟨hS_le, fun hS1 => ?_⟩
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS1
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR_le : (S.card : ℝ) ≤ (2 : ℝ) ^ L_star := by exact_mod_cast hS_le
  have hlog_le : Real.log (S.card : ℝ) ≤ (L_star : ℝ) * Real.log 2 := by
    calc Real.log (S.card : ℝ) ≤ Real.log ((2 : ℝ) ^ L_star) := Real.log_le_log hS_pos hR_le
      _ = (L_star : ℝ) * Real.log 2 := Real.log_pow 2 L_star
  exact (div_le_iff₀ hl2_pos).mpr hlog_le

/-- **Branch 3 Large-Valley Homothety & Ratio Ceiling (`0` Premises, `#512`):**
For any two monochromatic return steps in `[X₀, 2 * X₀)` sharing `(L_*, K_*, C)`, proves
`2^{L_*} * (x_next - y_next) = 3^{K_*} * (x - y)` and the exact contraction ceiling `3^{K_*} < 2 * 2^{L_*}`. -/
theorem monochromatic_large_valley_homothety_and_ratio_ceiling
    {X₀ L_star K_star C x y x_next y_next : ℕ} (_hX₀ : 1 ≤ X₀)
    (hx : X₀ ≤ x ∧ x < 2 * X₀) (_hy : X₀ ≤ y ∧ y < 2 * X₀)
    (hxn : X₀ ≤ x_next ∧ x_next < 2 * X₀) (_hyn : X₀ ≤ y_next ∧ y_next < 2 * X₀)
    (hstep_x : 2 ^ L_star * x_next = 3 ^ K_star * x + C)
    (hstep_y : 2 ^ L_star * y_next = 3 ^ K_star * y + C) :
    (2 : ℤ) ^ L_star * ((x_next : ℤ) - (y_next : ℤ)) =
      (3 : ℤ) ^ K_star * ((x : ℤ) - (y : ℤ)) ∧
    3 ^ K_star < 2 * 2 ^ L_star := by
  constructor
  · have hstep_xZ : (2 : ℤ) ^ L_star * (x_next : ℤ) = (3 : ℤ) ^ K_star * (x : ℤ) + (C : ℤ) := by
      exact_mod_cast hstep_x
    have hstep_yZ : (2 : ℤ) ^ L_star * (y_next : ℤ) = (3 : ℤ) ^ K_star * (y : ℤ) + (C : ℤ) := by
      exact_mod_cast hstep_y
    linarith
  · have h3x_le : 3 ^ K_star * x ≤ 2 ^ L_star * x_next := by omega
    have h2x_lt : 2 ^ L_star * x_next < 2 ^ L_star * (2 * X₀) :=
      Nat.mul_lt_mul_of_pos_left hxn.2 (pow_pos (by decide) L_star)
    have h2X_le : 2 ^ L_star * (2 * X₀) ≤ (2 * 2 ^ L_star) * x := by
      calc 2 ^ L_star * (2 * X₀) = (2 * 2 ^ L_star) * X₀ := by ring
        _ ≤ (2 * 2 ^ L_star) * x := Nat.mul_le_mul_left _ hx.1
    have hprod_lt : 3 ^ K_star * x < (2 * 2 ^ L_star) * x :=
      lt_of_le_of_lt h3x_le (lt_of_lt_of_le h2x_lt h2X_le)
    exact Nat.lt_of_mul_lt_mul_right hprod_lt

/-- **Principal Declaration `#512` (`Track 75D`: Branch-2 Two-Way Closure & Monochromatic Affine Pinch):** -/
theorem low_shell_branch2_two_way_closure_and_monochromatic_affine_pinch :
    (∀ {E P k₀ : ℕ}, 1 ≤ E → 1 ≤ P → 1 ≤ k₀ →
      ∀ (L K : Fin E → ℕ), (∀ e, 1 ≤ L e) → (∑ e : Fin E, L e ≤ P) → (∀ e, K e ≤ L e) →
      ∀ (h : Fin E → ℝ), (∀ e, 0 ≤ h e) →
      (∀ e : Fin E, h e * (Real.log 2 / Real.log 3) ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ)) →
      (∀ e : Fin E, |(K e : ℝ) - (Real.log 2 / Real.log 3) * (L e : ℝ)| ≤ 2) →
      ∀ {c_h : ℝ}, 0 < c_h →
      (3 * c_h / (Real.log (35 / 2 : ℝ) / Real.log 2)) * (P : ℝ) ≤ (E : ℝ) →
      let p₀ := Real.log 2 / Real.log 3
      let log35_2 := Real.log (35 / 2 : ℝ) / Real.log 2
      let S_esc := Finset.univ.filter (fun e : Fin E => log35_2 < h e)
      let S_band := Finset.univ.filter (fun e : Fin E => h e ≤ log35_2)
      (((2 / Real.log 2) * (c_h * p₀ / (2 * ((k₀ + 128 : ℕ) : ℝ))) ^ 2) * (P : ℝ) ≤
        ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
          ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) ∨
      (2 * (S_esc.card : ℝ) * ((k₀ + 128 : ℕ) : ℝ) ≤ (S_band.card : ℝ) ∧
        (c_h / (2 * log35_2)) * (P : ℝ) ≤
          (S_band.card : ℝ) - (S_esc.card : ℝ) * ((k₀ + 128 : ℕ) : ℝ))) ∧
    (∀ {X₀ L_star : ℕ}, 1 ≤ X₀ → X₀ ≤ 2 ^ L_star →
      ∀ (S : Finset ℕ), (∀ x ∈ S, X₀ ≤ x ∧ x < 2 * X₀) →
      ∀ (w : ℕ → (Fin L_star → Bool)),
      (∀ x ∈ S, ∀ y ∈ S, w x = w y → x % 2 ^ L_star = y % 2 ^ L_star) →
      S.card ≤ 2 ^ L_star ∧
        (1 ≤ S.card → Real.log (S.card : ℝ) / Real.log 2 ≤ (L_star : ℝ))) ∧
    (∀ {X₀ L_star K_star C x y x_next y_next : ℕ}, 1 ≤ X₀ →
      X₀ ≤ x ∧ x < 2 * X₀ → X₀ ≤ y ∧ y < 2 * X₀ →
      X₀ ≤ x_next ∧ x_next < 2 * X₀ → X₀ ≤ y_next ∧ y_next < 2 * X₀ →
      2 ^ L_star * x_next = 3 ^ K_star * x + C →
      2 ^ L_star * y_next = 3 ^ K_star * y + C →
      (2 : ℤ) ^ L_star * ((x_next : ℤ) - (y_next : ℤ)) =
        (3 : ℤ) ^ K_star * ((x : ℤ) - (y : ℤ)) ∧
      3 ^ K_star < 2 * 2 ^ L_star) :=
  ⟨fun hE hP hk L K hL hLs hK h hh_nn hh_sk hh_ret _ hch hd =>
      low_shell_branch2_complete_two_way_closure hE hP hk L K hL hLs hK h hh_nn hh_sk hh_ret hch hd,
   fun hX hXle S hSb w hmod =>
      monochromatic_small_valley_length_log_lower_bound hX hXle S hSb w hmod,
   fun hX hx hy hxn hyn hsx hsy =>
      monochromatic_large_valley_homothety_and_ratio_ceiling hX hx hy hxn hyn hsx hsy⟩

end CollatzAnalytic.LowShellBranch2TwoWayClosureAndMonochromaticAffinePinchCore

-- APAF Bioinformatics | LowShellBranch2TwoWayClosureAndMonochromaticAffinePinchCore.lean | Approved | 2026-12-17
