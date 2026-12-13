/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AscendingValleyModFourAndCarryInversionExtinctionCore
import CollatzAnalytic.TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore

/-!
# Valley Monotonicity–Slope Equivalence & Infinite `F2` Carry-Inversion Family (`Track 49C`)

Advances Track 48C across two unconditional theorems:

1. **`c1_valley_monotonicity_iff_two_three_slope_and_wu_jump`:**
   Above `X_inv` on every scale-matched primitive `c = 1` cycle (`IsPrimitiveAffineSyracuseCycle 1 m x a`):
   - Valley transition direction is **strictly equivalent** to the `{2, 3}`-slope sign:
     `x v < x (nextV v) ↔ 2^(h v + d v) < 3^(h v)` and
     `x (nextV v) < x v ↔ 3^(h v) < 2^(h v + d v)`, with `x v ≠ x (nextV v)`.
   - Both ascending (`V_asc`) and descending (`V_desc`) valley sets are non-empty, and every
     ascending valley obeys `2 ≤ h v` (`2 * V_asc.card + V_desc.card ≤ m`).
   - Every ascending valley obeys the Wu–Baker (`κ = 9`) jump lower floor
     `x (nextV v) - x v > x v / (C₉ * (h v + d v)^9)`.
2. **`f2_infinite_scale_matched_carry_inversion_separation`:**
   Constructs the minimal `c = 47, m = 4` (`[89, 157, 259, 103]`) scale-matched carry-inverted
   witness AND an infinite unbounded-`x_min` dyadic-centring family of scale-matched primitive `F2`
   (`3x + c`) cycles exhibiting genuine ascending-valley carry inversion (`x 0 < x k` with `3^k < 2^(k + d)`).
-/

namespace CollatzAnalytic.ValleyMonotonicitySlopeEquivalenceAndF2InversionCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore
open CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore
open CollatzAnalytic.AscendingValleyModFourAndCarryInversionExtinctionCore
open CollatzAnalytic.TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore

/-! ## 1. `c = 1` Valley Monotonicity–Slope Equivalence & Wu–Baker Jump Floor -/

private lemma vmse_pow3_mod2 (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => simp
  | succ t iht => rw [pow_succ, Nat.mul_mod, iht]

private lemma vmse_two_pow_ne_three_pow {p q : ℕ} (hq : 1 ≤ q) : 2 ^ p ≠ 3 ^ q := by
  intro heq
  have h2dvd : 2 ∣ 2 ^ p := dvd_pow_self 2 (by
    intro hp0; rw [hp0, pow_zero] at heq
    have h3 : 3 ≤ 3 ^ q := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hq)
    omega)
  have h3odd := vmse_pow3_mod2 q
  omega

/-- **Exact `c = 1` Valley Monotonicity–Slope Equivalence & Wu–Baker Jump Floor (`Track 49C`):** -/
theorem c1_valley_monotonicity_iff_two_three_slope_and_wu_jump :
    ∃ (X_inv : ℕ) (C₉ : ℝ), 1 ≤ X_inv ∧ 0 < C₉ ∧ HasTwoLogMeasure 9 C₉ ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
        (∀ t : Fin m, X_inv ≤ x t) →
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
          Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
          V.Nonempty ∧
          (∑ v ∈ V, h v = m) ∧
          (∀ v ∈ V,
            1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
            x v + 1 = 2 ^ h v * u v ∧
            3 ^ h v * (x v + 1) = 2 ^ (h v + d v) * x (nextV v) + 2 ^ h v ∧
            x v ≠ x (nextV v) ∧
            (x v < x (nextV v) ↔ 2 ^ (h v + d v) < 3 ^ h v) ∧
            (x (nextV v) < x v ↔ 3 ^ h v < 2 ^ (h v + d v))) ∧
          (V.filter (fun v => x v < x (nextV v))).Nonempty ∧
          (V.filter (fun v => x (nextV v) < x v)).Nonempty ∧
          (2 * (V.filter (fun v => x v < x (nextV v))).card +
            (V.filter (fun v => x (nextV v) < x v)).card ≤ m) ∧
          (∀ v ∈ V, x v < x (nextV v) →
            (x v : ℝ) / (C₉ * ((h v + d v : ℕ) : ℝ) ^ 9) < (x (nextV v) : ℝ) - (x v : ℝ)) := by
  obtain ⟨X_inv, hX1, h_ci⟩ := c1_ascending_valley_carry_inversion_extinction
  obtain ⟨C₉, _, hC9_pos, hwu⟩ := linear_form_two_log_kappa9_unconditional
  have hC9_meas : HasTwoLogMeasure 9 C₉ := ⟨by norm_num, hC9_pos, hwu⟩
  refine ⟨max X_inv 2, C₉, le_trans hX1 (le_max_left _ _), hC9_pos, hC9_meas, fun {m} x a hp hX => ?_⟩
  intro hm V
  have hgt : ∀ t : Fin m, 1 < x t := fun t => by have := le_trans (le_max_right _ _) (hX t); omega
  rcases h_ci x a hp hgt with ⟨h, d, u, nextV, hbij, hne, hv_law, hasc, hnoinv⟩
  rcases scale_matched_odd_core_eliminated_valley_law_and_single_step_drop x a hp hgt with
    ⟨h₁, _, u₁, _, _, _, hsum_h₁, _, hv₁_law⟩
  have h_sum_eq : ∑ v ∈ V, h v = m := by
    have heq : ∀ v ∈ V, h v = h₁ v := fun v hv => by
      rcases hv_law v hv with ⟨_, _, hu1, hu_odd, hx_eq, _⟩
      rcases hv₁_law v hv with ⟨_, _, hu₁1, hu₁_odd, hx₁_eq, _⟩
      have hpad : padicValNat 2 (x v + 1) = h v := by
        rw [hx_eq]; exact edrv_padicValNat_two_pow_mul hu1 hu_odd (h v)
      have hpad₁ : padicValNat 2 (x v + 1) = h₁ v := by
        rw [hx₁_eq]; exact edrv_padicValNat_two_pow_mul hu₁1 hu₁_odd (h₁ v)
      omega
    calc ∑ v ∈ V, h v = ∑ v ∈ V, h₁ v := Finset.sum_congr rfl heq
      _ = m := hsum_h₁
  have hv_ne : ∀ v ∈ V, x v ≠ x (nextV v) := fun v hv heq => by
    rcases hv_law v hv with ⟨hh1, hd1, _, _, _, hlaw⟩
    have hX_inv : X_inv ≤ x v := le_trans (le_max_left _ _) (hX v)
    have hinv := hnoinv v hv (le_of_eq heq) hX_inv
    have h2pow_lt : 2 ^ h v < 3 ^ h v := Nat.pow_lt_pow_left (by decide) (by omega)
    have hmul : 2 ^ (h v + d v) * x v < 3 ^ h v * x v :=
      Nat.mul_lt_mul_of_pos_right hinv (by have := hgt v; omega)
    have hlaw_eq : 3 ^ h v * (x v + 1) = 2 ^ (h v + d v) * x v + 2 ^ h v := by
      have htmp := hlaw; rw [← heq] at htmp; exact htmp
    rw [mul_add, mul_one] at hlaw_eq
    omega
  have hv_equiv : ∀ v ∈ V,
      (x v < x (nextV v) ↔ 2 ^ (h v + d v) < 3 ^ h v) ∧
      (x (nextV v) < x v ↔ 3 ^ h v < 2 ^ (h v + d v)) := fun v hv => by
    rcases hv_law v hv with ⟨hh1, _, _, _, _, hlaw⟩
    have hne_x := hv_ne v hv
    have hX_inv : X_inv ≤ x v := le_trans (le_max_left _ _) (hX v)
    have hfwd : x v < x (nextV v) → 2 ^ (h v + d v) < 3 ^ h v := fun hlt =>
      hnoinv v hv hlt.le hX_inv
    have hbwd : 2 ^ (h v + d v) < 3 ^ h v → x v < x (nextV v) := fun hslope => by
      by_contra hnot
      have hle : x (nextV v) ≤ x v := Nat.le_of_not_lt hnot
      have h2pow_lt : 2 ^ h v < 3 ^ h v := Nat.pow_lt_pow_left (by decide) (by omega)
      have hmul1 : 2 ^ (h v + d v) * x (nextV v) ≤ 2 ^ (h v + d v) * x v :=
        Nat.mul_le_mul_left _ hle
      have hmul2 : 2 ^ (h v + d v) * x v < 3 ^ h v * x v :=
        Nat.mul_lt_mul_of_pos_right hslope (by have := hgt v; omega)
      rw [mul_add, mul_one] at hlaw
      omega
    have hpow_ne : 2 ^ (h v + d v) ≠ 3 ^ h v := vmse_two_pow_ne_three_pow hh1
    have hdesc : x (nextV v) < x v ↔ 3 ^ h v < 2 ^ (h v + d v) := by
      constructor
      · intro hlt
        rcases lt_trichotomy (2 ^ (h v + d v)) (3 ^ h v) with hlt' | heq' | hgt'
        · exact absurd (hbwd hlt') (not_lt.mpr hlt.le)
        · exact absurd heq' hpow_ne
        · exact hgt'
      · intro hslope
        rcases lt_trichotomy (x v) (x (nextV v)) with hlt' | heq' | hgt'
        · exact absurd (hfwd hlt') (not_lt.mpr hslope.le)
        · exact absurd heq' hne_x
        · exact hgt'
    exact ⟨⟨hfwd, hbwd⟩, hdesc⟩
  have hasc_ne : (V.filter (fun v => x v < x (nextV v))).Nonempty := by
    rcases Finset.exists_min_image V x hne with ⟨v_min, hv_mem, hv_min⟩
    have hle := hv_min (nextV v_min) (hbij.mapsTo hv_mem)
    have hne' := hv_ne v_min hv_mem
    exact ⟨v_min, Finset.mem_filter.mpr ⟨hv_mem, lt_of_le_of_ne hle hne'⟩⟩
  have hdesc_ne : (V.filter (fun v => x (nextV v) < x v)).Nonempty := by
    rcases Finset.exists_max_image V x hne with ⟨v_max, hv_mem, hv_max⟩
    have hle := hv_max (nextV v_max) (hbij.mapsTo hv_mem)
    have hne' := hv_ne v_max hv_mem
    exact ⟨v_max, Finset.mem_filter.mpr ⟨hv_mem, lt_of_le_of_ne hle hne'.symm⟩⟩
  have hcard_bd : 2 * (V.filter (fun v => x v < x (nextV v))).card +
      (V.filter (fun v => x (nextV v) < x v)).card ≤ m := by
    let V_asc := V.filter (fun v => x v < x (nextV v))
    let V_desc := V.filter (fun v => x (nextV v) < x v)
    have hdisj : Disjoint V_asc V_desc := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      have h1 := (Finset.mem_filter.mp hv1).2
      have h2 := (Finset.mem_filter.mp hv2).2
      omega
    have hunion : V_asc ∪ V_desc ⊆ V :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_union : ∑ v ∈ V_asc ∪ V_desc, h v ≤ ∑ v ∈ V, h v :=
      Finset.sum_le_sum_of_subset hunion
    have h_asc_sum : 2 * V_asc.card ≤ ∑ v ∈ V_asc, h v := by
      have h2 : ∑ _v ∈ V_asc, (2 : ℕ) ≤ ∑ v ∈ V_asc, h v := Finset.sum_le_sum fun v hv => by
        have hm' := Finset.mem_filter.mp hv
        exact (hasc v hm'.1 hm'.2.le).1
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h2
    have h_desc_sum : V_desc.card ≤ ∑ v ∈ V_desc, h v := by
      have h1 : ∑ _v ∈ V_desc, (1 : ℕ) ≤ ∑ v ∈ V_desc, h v := Finset.sum_le_sum fun v hv => by
        have hm' := Finset.mem_filter.mp hv
        exact (hv_law v hm'.1).1
      simpa [Finset.sum_const, smul_eq_mul] using h1
    rw [Finset.sum_union hdisj] at hsum_union
    change 2 * V_asc.card + V_desc.card ≤ m
    omega
  have hjump : ∀ v ∈ V, x v < x (nextV v) →
      (x v : ℝ) / (C₉ * ((h v + d v : ℕ) : ℝ) ^ 9) < (x (nextV v) : ℝ) - (x v : ℝ) := fun v hv hlt => by
    rcases hv_law v hv with ⟨hh1, hd1, _, _, _, hlaw⟩
    have hslope : 2 ^ (h v + d v) < 3 ^ h v := (hv_equiv v hv).1.mp hlt
    have h2_lt_3 : 2 ^ h v < 3 ^ h v := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ (h v + d v) := by positivity
    have h3R_pos : (0 : ℝ) < (3 : ℝ) ^ h v := by positivity
    have hx_pos : (0 : ℝ) < (x v : ℝ) := by exact_mod_cast (by have := hgt v; omega : 0 < x v)
    have hlaw_R : (3 : ℝ) ^ h v * ((x v : ℝ) + 1) = (2 : ℝ) ^ (h v + d v) * (x (nextV v) : ℝ) + (2 : ℝ) ^ h v := by
      exact_mod_cast hlaw
    have hdiff_gt : ((3 : ℝ) ^ h v - (2 : ℝ) ^ (h v + d v)) * (x v : ℝ) <
        (2 : ℝ) ^ (h v + d v) * ((x (nextV v) : ℝ) - (x v : ℝ)) := by
      have h23_R : (2 : ℝ) ^ h v < (3 : ℝ) ^ h v := by exact_mod_cast h2_lt_3
      linarith only [hlaw_R, h23_R]
    have hratio_gt1 : 1 < (3 : ℝ) ^ h v / (2 : ℝ) ^ (h v + d v) :=
      (one_lt_div h2R_pos).mpr (by exact_mod_cast hslope)
    let Δ : ℝ := (h v : ℝ) * Real.log 3 - ((h v + d v : ℕ) : ℝ) * Real.log 2
    have hΔ_pos : 0 < Δ := by
      have hln := Real.log_pos hratio_gt1
      rw [Real.log_div h3R_pos.ne' h2R_pos.ne', Real.log_pow, Real.log_pow] at hln
      exact hln
    have hexp_Δ : (3 : ℝ) ^ h v / (2 : ℝ) ^ (h v + d v) = Real.exp Δ := by
      have hln : Real.log ((3 : ℝ) ^ h v / (2 : ℝ) ^ (h v + d v)) = Δ := by
        rw [Real.log_div h3R_pos.ne' h2R_pos.ne', Real.log_pow, Real.log_pow]
      rw [← hln, Real.exp_log (div_pos h3R_pos h2R_pos)]
    have hΔ_le_sub : Δ ≤ (3 : ℝ) ^ h v / (2 : ℝ) ^ (h v + d v) - 1 := by
      rw [hexp_Δ]; linarith only [Real.add_one_le_exp Δ]
    have hmeas := hwu (h v + d v) (h v) (by omega) (by omega)
    have habs : |((h v + d v : ℕ) : ℝ) * Real.log 2 - (h v : ℝ) * Real.log 3| = Δ := by
      have hneg : ((h v + d v : ℕ) : ℝ) * Real.log 2 - (h v : ℝ) * Real.log 3 = -Δ := by dsimp [Δ]; ring
      rw [hneg, abs_neg, abs_of_pos hΔ_pos]
    have hrpow_eq : ((h v + d v : ℕ) : ℝ) ^ (9 : ℝ) = ((h v + d v : ℕ) : ℝ) ^ (9 : ℕ) :=
      Real.rpow_natCast _ 9
    rw [habs, hrpow_eq] at hmeas
    have hden_pos : 0 < C₉ * ((h v + d v : ℕ) : ℝ) ^ (9 : ℕ) := by
      have hh_pos : (0 : ℝ) < ((h v + d v : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h v + d v)
      positivity
    have h1_den : 1 / (C₉ * ((h v + d v : ℕ) : ℝ) ^ 9) ≤ Δ := by
      rw [div_le_iff₀ hden_pos]; linarith only [hmeas]
    have hdiv_step : ((3 : ℝ) ^ h v / (2 : ℝ) ^ (h v + d v) - 1) * (x v : ℝ) <
        (x (nextV v) : ℝ) - (x v : ℝ) := by
      rw [sub_mul, one_mul, div_mul_eq_mul_div, div_sub' h2R_pos.ne', div_lt_iff₀ h2R_pos]
      linarith only [hdiff_gt]
    have hmul_step : (x v : ℝ) / (C₉ * ((h v + d v : ℕ) : ℝ) ^ 9) ≤
        ((3 : ℝ) ^ h v / (2 : ℝ) ^ (h v + d v) - 1) * (x v : ℝ) := by
      rw [div_eq_mul_inv, mul_comm (x v : ℝ) _, ← one_div]
      exact mul_le_mul_of_nonneg_right (h1_den.trans hΔ_le_sub) hx_pos.le
    exact lt_of_le_of_lt hmul_step hdiv_step
  refine ⟨h, d, u, nextV, hbij, hne, h_sum_eq, fun v hv => ?_, hasc_ne, hdesc_ne, hcard_bd, hjump⟩
  rcases hv_law v hv with ⟨hh1, hd1, hu1, hu_odd, hx_eq, hlaw⟩
  exact ⟨hh1, hd1, hu1, hu_odd, hx_eq, hlaw, hv_ne v hv, hv_equiv v hv⟩

/-! ## 2. Minimal `c = 47` & Infinite Scale-Matched `F2` Carry-Inversion Family -/

private lemma vmse_c47_cycle :
    IsPrimitiveAffineSyracuseCycle 47 4 ![89, 157, 259, 103] ![1, 1, 3, 2] ∧
    (∀ t : Fin 4, 47 < ![89, 157, 259, 103] t) ∧
    ((0 : Fin 4) ∈ cycleValleys (by decide : 1 ≤ 4) ![1, 1, 3, 2]) ∧
    ((3 : Fin 4) ∈ cycleValleys (by decide : 1 ≤ 4) ![1, 1, 3, 2]) ∧
    ![89, 157, 259, 103] 0 < ![89, 157, 259, 103] 3 ∧
    3 ^ 3 < 2 ^ (3 + 2) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩, ?_, ?_, ?_, by decide, by decide⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro t; fin_cases t <;> decide
  · intro t; fin_cases t <;> decide
  · intro t; fin_cases t <;> decide
  · unfold cycleValleys; simp
  · unfold cycleValleys; simp

private lemma vmse_two_pow_add_two_lt_three_pow : ∀ k : ℕ, 4 ≤ k → 2 ^ (k + 2) < 3 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
      rw [show (t + 1) + 2 = (t + 2) + 1 by omega, pow_succ 2 (t + 2), pow_succ 3 t]
      omega

private lemma vmse_dyadic_centring {h : ℕ} (hh4 : 4 ≤ h) :
    ∃ k d : ℕ, h ≤ k ∧ 2 ≤ d ∧
      3 ^ k < 2 ^ (k + d) ∧ 2 ^ (k + d) < 2 * 3 ^ k ∧ 2 ^ (k + d) + 2 ^ k < 2 * 3 ^ k := by
  let Nh := Nat.log 2 (3 ^ h) + 1
  have h3h_lt : 3 ^ h < 2 ^ Nh := Nat.lt_pow_succ_log_self (by decide) (3 ^ h)
  have hNh_le : 2 ^ Nh ≤ 2 * 3 ^ h := by
    have hlog := Nat.pow_log_le_self 2 (pow_ne_zero h (by decide : 3 ≠ 0))
    dsimp [Nh]; rw [pow_succ']; omega
  have hNh_ne : 2 ^ Nh < 2 * 3 ^ h := by
    rcases lt_or_eq_of_le hNh_le with hlt | heq
    · exact hlt
    · exfalso
      have hNh_pos : 1 ≤ Nh := by dsimp [Nh]; omega
      have h3_odd := vmse_two_pow_ne_three_pow (p := Nh - 1) (by omega : 1 ≤ h)
      have h2eq : 2 ^ Nh = 2 * 2 ^ (Nh - 1) := by
        rw [← pow_succ' 2 (Nh - 1), show Nh - 1 + 1 = Nh by omega]
      omega
  have h2lt3_h := vmse_two_pow_add_two_lt_three_pow h hh4
  have h4_2h : 4 * 2 ^ h < 3 ^ h := by rw [pow_add] at h2lt3_h; linarith
  by_cases hgood : 2 ^ Nh + 2 ^ h < 2 * 3 ^ h
  · have hhd : h + 2 ≤ Nh := by
      by_contra hlt
      have hle : Nh ≤ h + 1 := by omega
      have hp : 2 ^ Nh ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) hle
      have h21 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ']
      omega
    exact ⟨h, Nh - h, le_rfl, by omega, by rw [show h + (Nh - h) = Nh by omega]; exact h3h_lt,
      by rw [show h + (Nh - h) = Nh by omega]; omega,
      by rw [show h + (Nh - h) = Nh by omega]; exact hgood⟩
  · have hbad : 2 * 3 ^ h ≤ 2 ^ Nh + 2 ^ h := Nat.le_of_not_lt hgood
    have h7_3h : 7 * 3 ^ h < 4 * 2 ^ Nh := by omega
    have h3succ_lt : 3 ^ (h + 1) < 2 ^ (Nh + 1) := by
      rw [pow_succ' 3 h, pow_succ' 2 Nh]; omega
    have hNh_lt_succ : 2 ^ Nh < 3 ^ (h + 1) := by
      rw [pow_succ' 3 h]; omega
    have hgood_succ : 2 ^ (Nh + 1) + 2 ^ (h + 1) < 2 * 3 ^ (h + 1) := by
      rw [pow_succ' 2 Nh, pow_succ' 2 h, pow_succ' 3 h]; omega
    have hhd : (h + 1) + 2 ≤ Nh + 1 := by
      have h2lt3_s := vmse_two_pow_add_two_lt_three_pow (h + 1) (by omega)
      by_contra hlt
      have hle : Nh + 1 ≤ (h + 1) + 1 := by omega
      have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
      have h2e : 2 ^ ((h + 1) + 1) = 2 * 2 ^ (h + 1) := by rw [pow_succ']
      omega
    exact ⟨h + 1, (Nh + 1) - (h + 1), by omega, by omega,
      by rw [show (h + 1) + ((Nh + 1) - (h + 1)) = Nh + 1 by omega]; exact h3succ_lt,
      by rw [show (h + 1) + ((Nh + 1) - (h + 1)) = Nh + 1 by omega]; rw [pow_succ' 2 Nh, pow_succ' 3 h]; omega,
      by rw [show (h + 1) + ((Nh + 1) - (h + 1)) = Nh + 1 by omega]; exact hgood_succ⟩

private lemma vmse_two_pow_mod3_ne (n : ℕ) : 2 ^ n % 3 ≠ 0 := by
  intro h
  have h1 : 3 ∣ 2 ^ n := Nat.dvd_of_mod_eq_zero h
  have h3p : Nat.Prime 3 := by decide
  have h2 : 3 ∣ 2 := h3p.dvd_of_dvd_pow h1
  omega

/-- **Minimal `c = 47` Witness & Infinite Unbounded-`x_min` Scale-Matched `F2` Carry-Inversion Family (`Track 49C`):** -/
theorem f2_infinite_scale_matched_carry_inversion_separation :
    (IsPrimitiveAffineSyracuseCycle 47 4 ![89, 157, 259, 103] ![1, 1, 3, 2] ∧
      (∀ t : Fin 4, 47 < ![89, 157, 259, 103] t) ∧
      ((0 : Fin 4) ∈ cycleValleys (by decide : 1 ≤ 4) ![1, 1, 3, 2]) ∧
      ((3 : Fin 4) ∈ cycleValleys (by decide : 1 ≤ 4) ![1, 1, 3, 2]) ∧
      ![89, 157, 259, 103] 0 < ![89, 157, 259, 103] 3 ∧
      3 ^ 3 < 2 ^ (3 + 2)) ∧
    (∀ M : ℕ, ∃ (c m : ℕ) (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      2 ≤ c ∧ (∀ t : Fin m, c < x t) ∧ (∀ t : Fin m, M < x t) ∧
      ∃ v₁ v₂ : Fin m, v₁ ∈ cycleValleys hp.2.2.2.1 a ∧ v₂ ∈ cycleValleys hp.2.2.2.1 a ∧
        x v₁ < x v₂ ∧ ∃ h d : ℕ, 2 ≤ h ∧ 2 ≤ d ∧
          3 ^ h < 2 ^ (h + d) ∧
          (∃ u : ℕ, u % 2 = 1 ∧ x v₁ + c = 2 ^ h * u ∧
            3 ^ h * (x v₁ + c) = 2 ^ (h + d) * x v₂ + c * 2 ^ h)) := by
  refine ⟨vmse_c47_cycle, fun M => ?_⟩
  let h0 := max 4 (Nat.log 2 M + 2)
  obtain ⟨k, d, hk_ge, hd2, h3k_lt, hkd_lt2, hsum_lt⟩ := vmse_dyadic_centring (le_max_left 4 (Nat.log 2 M + 2))
  let k0 := k
  have hk4 : 4 ≤ k := le_trans (le_max_left _ _) hk_ge
  have h42k : 4 * 2 ^ k < 3 ^ k := by
    have h1 := vmse_two_pow_add_two_lt_three_pow k hk4
    rw [pow_add] at h1; linarith
  let C_raw := 4 * 2 ^ (k + d) - 3 ^ (k + 1)
  have hC_raw_def : C_raw + 3 * 3 ^ k = 4 * 2 ^ (k + d) := by
    have h3k1 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    dsimp [C_raw]; rw [h3k1]; omega
  have hC_pos : 1 ≤ C_raw := by omega
  have h3k_lt_C : 3 ^ k < C_raw := by omega
  have hC_odd : C_raw % 2 = 1 := by
    have h2ev : (4 * 2 ^ (k + d)) % 2 = 0 := by omega
    have h3odd := vmse_pow3_mod2 (k + 1)
    have h3k1 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    omega
  have hC_mod3 : C_raw % 3 ≠ 0 := by
    intro hc3
    have h4_2 : 3 ∣ 4 * 2 ^ (k + d) := by omega
    have h3p : Nat.Prime 3 := by decide
    rcases h3p.dvd_mul.mp h4_2 with h34 | h32
    · omega
    · exact vmse_two_pow_mod3_ne (k + d) (Nat.mod_eq_zero_of_dvd h32)
  let A := 5 * 2 ^ d - 3
  have hA_def : A + 3 = 5 * 2 ^ d := by
    have h2d : 4 ≤ 2 ^ d := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hd2)
    dsimp [A]; omega
  have h2k_A : 2 ^ k * A + 3 * 2 ^ k = 5 * 2 ^ (k + d) := by
    calc 2 ^ k * A + 3 * 2 ^ k = 2 ^ k * (A + 3) := by ring
      _ = 2 ^ k * (5 * 2 ^ d) := by rw [hA_def]
      _ = 5 * 2 ^ (k + d) := by rw [pow_add]; ring
  have hC_le_2kA : C_raw ≤ 2 ^ k * A := by omega
  let X_seq : ℕ → ℕ := fun t =>
    if t < k then 3 ^ t * 2 ^ (k - t) * A - C_raw else 5 * 3 ^ k - 4 * 2 ^ k
  have hX0_eq : X_seq 0 = 2 ^ k * A - C_raw := by simp [X_seq, show 0 < k by omega]
  have hX0_val : X_seq 0 + 3 * 2 ^ k = 2 ^ (k + d) + 3 * 3 ^ k := by omega
  have hC_lt_X0 : C_raw < X_seq 0 := by omega
  have hXk_def : X_seq k + 4 * 2 ^ k = 5 * 3 ^ k := by
    dsimp [X_seq]; simp only [lt_self_iff_false, ↓reduceIte]; omega
  have hX0_lt_Xk : X_seq 0 < X_seq k := by omega
  have hX_step_lt : ∀ t : ℕ, t + 1 < k → 2 * X_seq (t + 1) = 3 * X_seq t + C_raw := fun t ht => by
    have ht_lt : t < k := by omega
    have hs_lt : t + 1 < k := ht
    have hC_le_t : C_raw ≤ 3 ^ t * 2 ^ (k - t) * A := by
      have hkt : t + (k - t) = k := by omega
      have hmul : 2 ^ k ≤ 3 ^ t * 2 ^ (k - t) := by
        calc 2 ^ k = 2 ^ t * 2 ^ (k - t) := by rw [← pow_add, hkt]
          _ ≤ 3 ^ t * 2 ^ (k - t) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) t)
      exact hC_le_2kA.trans (Nat.mul_le_mul_right A hmul)
    have hC_le_s : C_raw ≤ 3 ^ (t + 1) * 2 ^ (k - (t + 1)) * A := by
      have hkt : (t + 1) + (k - (t + 1)) = k := by omega
      have h2 : 2 ^ k ≤ 3 ^ (t + 1) * 2 ^ (k - (t + 1)) := by
        calc 2 ^ k = 2 ^ (t + 1) * 2 ^ (k - (t + 1)) := by rw [← pow_add, hkt]
          _ ≤ 3 ^ (t + 1) * 2 ^ (k - (t + 1)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) (t + 1))
      exact hC_le_2kA.trans (Nat.mul_le_mul_right A h2)
    have hX1 : X_seq t = 3 ^ t * 2 ^ (k - t) * A - C_raw := by simp [X_seq, ht_lt]
    have hX2 : X_seq (t + 1) = 3 ^ (t + 1) * 2 ^ (k - (t + 1)) * A - C_raw := by simp [X_seq, hs_lt]
    have hpow2 : 2 * 2 ^ (k - (t + 1)) = 2 ^ (k - t) := by
      rw [show k - t = (k - (t + 1)) + 1 by omega, pow_succ']
    have halg : 2 * (3 ^ (t + 1) * 2 ^ (k - (t + 1)) * A) = 3 * (3 ^ t * 2 ^ (k - t) * A) := by
      calc 2 * (3 ^ (t + 1) * 2 ^ (k - (t + 1)) * A)
          = 3 ^ (t + 1) * (2 * 2 ^ (k - (t + 1))) * A := by ring
        _ = (3 * 3 ^ t) * 2 ^ (k - t) * A := by rw [pow_succ', hpow2]
        _ = 3 * (3 ^ t * 2 ^ (k - t) * A) := by ring
    omega
  have hX_mono : ∀ t : ℕ, t < k → X_seq 0 ≤ X_seq t ∧ (t + 1 < k → X_seq t < X_seq (t + 1)) := by
    intro t
    induction t with
    | zero =>
        intro _
        refine ⟨le_rfl, fun h1 => ?_⟩
        have hs := hX_step_lt 0 h1
        omega
    | succ s ih =>
        intro hs_lt
        have hs_le := (ih (by omega)).1
        have hstep := (ih (by omega)).2 hs_lt
        refine ⟨hs_le.trans hstep.le, fun hs1 => ?_⟩
        have hst := hX_step_lt (s + 1) hs1
        omega
  have hX_step_last : 2 ^ (d + 1) * X_seq k = 3 * X_seq (k - 1) + C_raw := by
    have hC_le : C_raw ≤ 3 ^ (k - 1) * 2 * A := by
      have hkt : (k - 1) + 1 = k := by omega
      have h2 : 2 ^ k ≤ 3 ^ (k - 1) * 2 := by
        calc 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ 2 (k - 1), hkt]
          _ ≤ 3 ^ (k - 1) * 2 := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left (by decide) _)
      exact hC_le_2kA.trans (Nat.mul_le_mul_right A h2)
    have hXm : X_seq (k - 1) = 3 ^ (k - 1) * 2 * A - C_raw := by
      have hkm : k - (k - 1) = 1 := by omega
      simp [X_seq, show k - 1 < k by omega, hkm]
    have halg : 3 * (3 ^ (k - 1) * 2 * A) + 6 * 3 ^ k + 8 * 2 ^ (k + d) =
        2 ^ (d + 1) * (5 * 3 ^ k) + 8 * 2 ^ (k + d) := by
      have hk1 : (k - 1) + 1 = k := by omega
      calc 3 * (3 ^ (k - 1) * 2 * A) + 6 * 3 ^ k + 8 * 2 ^ (k + d)
          = 2 * (3 * 3 ^ (k - 1)) * A + 6 * 3 ^ k + 8 * 2 ^ (k + d) := by ring
        _ = 2 * 3 ^ k * (A + 3) + 8 * 2 ^ (k + d) := by rw [← pow_succ' 3 (k - 1), hk1]; ring
        _ = 2 * 3 ^ k * (5 * 2 ^ d) + 8 * 2 ^ (k + d) := by rw [hA_def]
        _ = 2 ^ (d + 1) * (5 * 3 ^ k) + 8 * 2 ^ (k + d) := by rw [pow_succ']; ring
    have h4pow : 2 ^ (d + 1) * (4 * 2 ^ k) = 8 * 2 ^ (k + d) := by
      rw [pow_succ', pow_add]; ring
    have hmul_lhs : 2 ^ (d + 1) * X_seq k + 8 * 2 ^ (k + d) = 2 ^ (d + 1) * (5 * 3 ^ k) := by
      rw [← h4pow, ← mul_add, hXk_def]
    omega
  have hX_step_ret : 4 * X_seq 0 = 3 * X_seq k + C_raw := by omega
  have hX_odd : ∀ t : ℕ, t ≤ k → X_seq t % 2 = 1 := fun t htk => by
    by_cases hlt : t < k
    · have h1 : X_seq t = 3 ^ t * 2 ^ (k - t) * A - C_raw := by simp [X_seq, hlt]
      have hdvd2 : 2 ∣ 2 ^ (k - t) := dvd_pow_self 2 (by omega)
      have h2ev : (3 ^ t * 2 ^ (k - t) * A) % 2 = 0 := by
        rcases hdvd2 with ⟨q, hq⟩
        have hfac : 3 ^ t * 2 ^ (k - t) * A = 2 * (3 ^ t * q * A) := by rw [hq]; ring
        omega
      have hC_le : C_raw ≤ 3 ^ t * 2 ^ (k - t) * A := by
        have hlt0 := (hX_mono t hlt).1; omega
      omega
    · have heq : t = k := by omega
      rw [heq]
      have h3odd := vmse_pow3_mod2 k
      omega
  let m := k + 1
  have hm1 : 1 ≤ m := by omega
  let a : Fin m → ℕ := fun t => if t.1 < k - 1 then 1 else if t.1 = k - 1 then d + 1 else 2
  have ha_step_raw : ∀ t : Fin m,
      2 ^ a t * X_seq ((t.1 + 1) % m) = 3 * X_seq t.1 + C_raw := fun t => by
    by_cases h1 : t.1 < k - 1
    · have ha_eq : a t = 1 := by dsimp [a]; split_ifs; rfl
      have hmod : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [ha_eq, pow_one, hmod]
      exact hX_step_lt t.1 (by omega)
    · by_cases h2 : t.1 = k - 1
      · have ha_eq : a t = d + 1 := by dsimp [a]; split_ifs; omega
        have hmod : (t.1 + 1) % m = k := by rw [h2, show k - 1 + 1 = k by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [ha_eq, hmod, h2]
        exact hX_step_last
      · have htk : t.1 = k := by omega
        have ha_eq : a t = 2 := by dsimp [a]; split_ifs; omega
        have hmod : (t.1 + 1) % m = 0 := by rw [htk]; exact Nat.mod_self m
        rw [ha_eq, hmod, htk]
        exact hX_step_ret
  have hX_inj : ∀ i j : Fin m, X_seq i.1 = X_seq j.1 → i = j := by
    have hlt_pairs : ∀ i j : ℕ, i < j → j < k → X_seq i < X_seq j := by
      intro i j hij hjk
      induction j with
      | zero => omega
      | succ s ih =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hij with his | rfl
          · exact (ih his (by omega)).trans ((hX_mono s (by omega)).2 hjk)
          · exact (hX_mono i (by omega)).2 hjk
    have hk_ne : ∀ i : ℕ, i < k → X_seq i ≠ X_seq k := fun i hik heq => by
      by_cases hi0 : i = 0
      · subst hi0; omega
      · by_cases hik1 : i < k - 1
        · have hs := hX_step_lt i (by omega)
          have h2x : 2 * X_seq (i + 1) = 4 * X_seq 0 := by rw [hs, heq, hX_step_ret]
          have hodd1 := hX_odd (i + 1) (by omega)
          have hmod4 := congrArg (· % 4) h2x
          have h2eq : X_seq (i + 1) = 2 * (X_seq (i + 1) / 2) + 1 := by omega
          rw [h2eq] at hmod4
          omega
        · have hik_eq : i = k - 1 := by omega
          subst hik_eq
          have h2d8 : 8 ≤ 2 ^ (d + 1) := le_trans (by decide : 8 ≤ 2 ^ (2 + 1)) (Nat.pow_le_pow_right (by decide) (by omega))
          have hCx : C_raw < X_seq (k - 1) := lt_of_lt_of_le hC_lt_X0 (hX_mono (k - 1) (by omega)).1
          have hm1 : 4 * X_seq (k - 1) < 2 ^ (d + 1) * X_seq (k - 1) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (lt_trans hC_pos hCx)
          rw [← heq] at hX_step_last
          omega
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exfalso
      by_cases hj : j.1 < k
      · exact (hlt_pairs i.1 j.1 hlt hj).ne hij
      · have hjk : j.1 = k := by omega
        rw [hjk] at hij
        exact hk_ne i.1 (by omega) hij
    · exact Fin.ext heq
    · exfalso
      by_cases hi : i.1 < k
      · exact (hlt_pairs j.1 i.1 hgt hi).ne hij.symm
      · have hik : i.1 = k := by omega
        rw [hik] at hij
        exact hk_ne j.1 (by omega) hij.symm
  let g := Nat.gcd (X_seq 0) C_raw
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_right (X_seq 0) hC_pos
  have hg_odd : g % 2 = 1 := by
    have hd := Nat.gcd_dvd_right (X_seq 0) C_raw
    rcases hd with ⟨q, hq⟩
    have h2 := congrArg (· % 2) hq
    rw [Nat.mul_mod, hC_odd] at h2
    rcases Nat.mod_two_eq_zero_or_one g with hg0 | hg1'
    · rw [hg0, zero_mul, Nat.zero_mod] at h2; omega
    · exact hg1'
  have hg_dvd : ∀ t : ℕ, t ≤ k → g ∣ X_seq t := fun t htk => by
    induction t with
    | zero => exact Nat.gcd_dvd_left (X_seq 0) C_raw
    | succ s ih =>
        have hstep := ha_step_raw ⟨s, by omega⟩
        have hmod : (s + 1) % m = s + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hstep
        have hd_rhs : g ∣ 3 * X_seq s + C_raw :=
          dvd_add (dvd_mul_of_dvd_right (ih (by omega)) 3) (Nat.gcd_dvd_right (X_seq 0) C_raw)
        rw [← hstep] at hd_rhs
        have hcop : Nat.Coprime g (2 ^ a ⟨s, by omega⟩) :=
          Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hg_odd))
        exact hcop.dvd_of_dvd_mul_left hd_rhs
  have hg_dvd_sum : g ∣ 2 ^ k * A := by
    have heq_sum : X_seq 0 + C_raw = 2 ^ k * A := by omega
    rw [← heq_sum]
    exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hg_dvd_A : g ∣ A :=
    (Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hg_odd))).dvd_of_dvd_mul_left hg_dvd_sum
  have hg_le_A : g ≤ A := Nat.le_of_dvd (by omega) hg_dvd_A
  have hA_lt_C : A < C_raw := by
    have h2k_16 : 16 ≤ 2 ^ k := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hk4)
    have h3p : 0 < 3 ^ k := by positivity
    have h16_3k : 2 ^ k * A < 2 ^ k * C_raw := by
      calc 2 ^ k * A < 5 * 2 ^ (k + d) := by omega
        _ < 10 * 3 ^ k := by omega
        _ < 16 * 3 ^ k := by linarith only [h3p]
        _ ≤ 2 ^ k * 3 ^ k := Nat.mul_le_mul_right _ h2k_16
        _ < 2 ^ k * C_raw := Nat.mul_lt_mul_of_pos_left h3k_lt_C (by positivity)
    exact Nat.lt_of_mul_lt_mul_left h16_3k
  let c := C_raw / g
  let x : Fin m → ℕ := fun t => X_seq t.1 / g
  have hgx_eq : ∀ t : Fin m, g * x t = X_seq t.1 := fun t =>
    Nat.mul_div_cancel' (hg_dvd t.1 (by omega))
  have hgc_eq : g * c = C_raw := Nat.mul_div_cancel' (Nat.gcd_dvd_right (X_seq 0) C_raw)
  have hc_odd : c % 2 = 1 := by
    have h2 := congrArg (· % 2) hgc_eq
    rw [Nat.mul_mod, hg_odd] at h2
    omega
  have hc_mod3 : c % 3 ≠ 0 := fun hc3 => hC_mod3 (by rw [← hgc_eq, Nat.mul_mod, hc3]; simp)
  have hc_pos : 1 ≤ c := Nat.div_pos (Nat.le_of_dvd hC_pos (Nat.gcd_dvd_right _ _)) hg1
  have hc_ge2 : 2 ≤ c := by
    have hc_ne1 : c ≠ 1 := fun h1 => by rw [h1, mul_one] at hgc_eq; omega
    omega
  have hstep_div : ∀ t : Fin m, 2 ^ a t * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm1⟩ = 3 * x t + c := fun t => by
    have hraw := ha_step_raw t
    have hmul : g * (2 ^ a t * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm1⟩) = g * (3 * x t + c) := by
      calc g * (2 ^ a t * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm1⟩)
          = 2 ^ a t * (g * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm1⟩) := by ring
        _ = 2 ^ a t * X_seq ((t.1 + 1) % m) := by rw [hgx_eq]
        _ = 3 * X_seq t.1 + C_raw := hraw
        _ = g * (3 * x t + c) := by rw [← hgx_eq t, ← hgc_eq]; ring
    exact Nat.eq_of_mul_eq_mul_left hg1 hmul
  have hx_inj : Function.Injective x := fun i j hij =>
    hX_inj i j (by rw [← hgx_eq i, ← hgx_eq j, hij])
  have hc_lt_x : ∀ t : Fin m, c < x t := fun t => by
    have hc_lt_x0 : c < x ⟨0, hm1⟩ := by
      have : g * c < g * x ⟨0, hm1⟩ := by rw [hgc_eq, hgx_eq]; exact hC_lt_X0
      exact Nat.lt_of_mul_lt_mul_left this
    have hx0_le : x ⟨0, hm1⟩ ≤ x t := by
      by_cases hlt : t.1 < k
      · have := (hX_mono t.1 hlt).1
        have hgm : g * x ⟨0, hm1⟩ ≤ g * x t := by rw [hgx_eq, hgx_eq]; exact this
        exact Nat.le_of_mul_le_mul_left hgm hg1
      · have htk : t.1 = k := by omega
        have hgm : g * x ⟨0, hm1⟩ < g * x t := by rw [hgx_eq, hgx_eq]; simp [htk, hX0_lt_Xk]
        exact (Nat.lt_of_mul_lt_mul_left hgm).le
    exact lt_of_lt_of_le hc_lt_x0 hx0_le
  have hx_odd : ∀ t : Fin m, x t % 2 = 1 := fun t => by
    have := hX_odd t.1 (by omega)
    rw [← hgx_eq t, Nat.mul_mod, hg_odd] at this
    omega
  have hx_mod3 : ∀ t : Fin m, x t % 3 ≠ 0 := fun ⟨t, ht⟩ => by
    intro ht3
    have hprev : ∃ s : Fin m, (s.1 + 1) % m = t := by
      by_cases ht0 : t = 0
      · exact ⟨⟨k, by omega⟩, by dsimp; rw [ht0]; exact Nat.mod_self m⟩
      · exact ⟨⟨t - 1, by omega⟩, by dsimp; rw [show t - 1 + 1 = t by omega]; exact Nat.mod_eq_of_lt ht⟩
    rcases hprev with ⟨s, hs⟩
    have hst := hstep_div s
    have hxeq : (⟨(s.1 + 1) % m, Nat.mod_lt _ hm1⟩ : Fin m) = ⟨t, ht⟩ := Fin.ext hs
    rw [hxeq] at hst
    have hc3 : (3 * x s + c) % 3 = c % 3 := by omega
    have hlhs : (2 ^ a s * x ⟨t, ht⟩) % 3 = 0 := by rw [Nat.mul_mod, ht3]; simp
    omega
  have hcop_x0 : Nat.Coprime (x ⟨0, hm1⟩) c := by
    dsimp [x, c]
    exact Nat.coprime_div_gcd_div_gcd hg1
  have hcop_x : ∀ t : Fin m, Nat.Coprime (x t) c := fun t => by
    by_contra hnc
    obtain ⟨p, hp_pr, hpx, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp2 : p ≠ 2 := fun hp2 => by subst hp2; have := hc_odd; omega
    have hcop2 : Nat.Coprime p 2 := hp_pr.coprime_iff_not_dvd.mpr fun hd2 =>
      hp2 (((Nat.dvd_prime Nat.prime_two).mp hd2).resolve_left hp_pr.ne_one)
    have hdvd_up : ∀ i : ℕ, ∀ (_hi : t.1 + i ≤ k), p ∣ x ⟨t.1 + i, by omega⟩ := by
      intro i
      induction i with
      | zero => intro _hi; simpa using hpx
      | succ r ihr =>
          intro _hi
          have hst := hstep_div ⟨t.1 + r, by omega⟩
          have hmod : (t.1 + r + 1) % m = t.1 + (r + 1) := Nat.mod_eq_of_lt (by omega)
          have hr_eq : (⟨(t.1 + r + 1) % m, Nat.mod_lt _ hm1⟩ : Fin m) = ⟨t.1 + (r + 1), by omega⟩ :=
            Fin.ext hmod
          rw [hr_eq] at hst
          have hd_rhs : p ∣ 2 ^ a ⟨t.1 + r, by omega⟩ * x ⟨t.1 + (r + 1), by omega⟩ := by
            rw [hst]; exact dvd_add (dvd_mul_of_dvd_right (ihr (by omega)) 3) hpc
          exact (hcop2.pow_right _).dvd_of_dvd_mul_left hd_rhs
    have hpk := hdvd_up (k - t.1) (by omega)
    have hpk' : p ∣ x ⟨k, by omega⟩ := by
      have : (⟨t.1 + (k - t.1), by omega⟩ : Fin m) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [← this]
    have hstepk := hstep_div ⟨k, by omega⟩
    have hmodk : (⟨(k + 1) % m, Nat.mod_lt _ hm1⟩ : Fin m) = ⟨0, hm1⟩ := Fin.ext (Nat.mod_self m)
    rw [hmodk] at hstepk
    have hd_rhs0 : p ∣ 2 ^ a ⟨k, by omega⟩ * x ⟨0, hm1⟩ := by
      rw [hstepk]; exact dvd_add (dvd_mul_of_dvd_right hpk' 3) hpc
    have hpx0 : p ∣ x ⟨0, hm1⟩ := (hcop2.pow_right _).dvd_of_dvd_mul_left hd_rhs0
    have h1 := Nat.dvd_gcd hpx0 hpc
    rw [hcop_x0] at h1
    exact Nat.not_le.mpr hp_pr.two_le (Nat.le_of_dvd Nat.zero_lt_one h1)
  have ha_ge1 : ∀ t : Fin m, 1 ≤ a t := fun t => by dsimp [a]; split_ifs <;> omega
  have hp : IsPrimitiveAffineSyracuseCycle c m x a :=
    ⟨hc_pos, hc_odd, hc_mod3, hm1, hx_inj,
      fun t => ⟨ha_ge1 t, hx_odd t, hx_mod3 t, hcop_x t⟩, hstep_div⟩
  have hX0_sum : X_seq 0 + C_raw = 2 ^ k * A := by omega
  have hM_lt_x : ∀ t : Fin m, M < x t := fun t => by
    have h2gx0 : 2 ^ k * g < 2 * (g * x ⟨0, hm1⟩) := by
      calc 2 ^ k * g ≤ 2 ^ k * A := Nat.mul_le_mul_left _ hg_le_A
        _ = X_seq 0 + C_raw := hX0_sum.symm
        _ < 2 * X_seq 0 := by omega
        _ = 2 * (g * x ⟨0, hm1⟩) := by rw [hgx_eq]
    have h2k_lt : 2 ^ (k - 1) < x ⟨0, hm1⟩ := by
      have h2k_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ' 2 (k - 1), show k - 1 + 1 = k by omega]
      rw [h2k_eq] at h2gx0
      have hmul : 2 * g * 2 ^ (k - 1) < 2 * g * x ⟨0, hm1⟩ := by linarith only [h2gx0]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hM_lt_pow : M < 2 ^ (k - 1) := by
      have hlog_lt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
      have hle_k1 : Nat.log 2 M + 1 ≤ k - 1 := by
        have := le_trans (le_max_right 4 (Nat.log 2 M + 2)) hk_ge
        omega
      exact lt_of_lt_of_le hlog_lt (Nat.pow_le_pow_right (by decide) hle_k1)
    have hx0_le : x ⟨0, hm1⟩ ≤ x t := by
      by_cases hlt : t.1 < k
      · exact Nat.le_of_mul_le_mul_left (by rw [hgx_eq, hgx_eq]; exact (hX_mono t.1 hlt).1) hg1
      · have htk : t.1 = k := by omega
        exact (Nat.lt_of_mul_lt_mul_left (by rw [hgx_eq, hgx_eq]; simp [htk, hX0_lt_Xk])).le
    exact lt_of_lt_of_le (lt_trans hM_lt_pow h2k_lt) hx0_le
  have hv0_mem : (⟨0, hm1⟩ : Fin m) ∈ cycleValleys hm1 a := by
    rw [cycleValleys, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hmod : (0 + m - 1) % m = k := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have ha_k : a ⟨(0 + m - 1) % m, Nat.mod_lt _ hm1⟩ = 2 := by
      dsimp [a]; split_ifs <;> omega
    exact ha_k ▸ (by decide : 2 ≤ 2)
  have hvk_mem : (⟨k, by omega⟩ : Fin m) ∈ cycleValleys hm1 a := by
    rw [cycleValleys, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hmod : (k + m - 1) % m = k - 1 := by
      rw [show k + m - 1 = k - 1 + m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have ha_k1 : a ⟨(k + m - 1) % m, Nat.mod_lt _ hm1⟩ = d + 1 := by
      dsimp [a]; split_ifs <;> omega
    exact ha_k1 ▸ (by omega : 2 ≤ d + 1)
  have hx0_lt_xk : x ⟨0, hm1⟩ < x ⟨k, by omega⟩ := by
    have : g * x ⟨0, hm1⟩ < g * x ⟨k, by omega⟩ := by rw [hgx_eq, hgx_eq]; exact hX0_lt_Xk
    exact Nat.lt_of_mul_lt_mul_left this
  let u_raw := A / g
  have hgu_eq : g * u_raw = A := Nat.mul_div_cancel' hg_dvd_A
  have hu_odd : u_raw % 2 = 1 := by
    have h2d_dvd : 2 ∣ 5 * 2 ^ d := ⟨5 * 2 ^ (d - 1), by
      calc 5 * 2 ^ d = 5 * 2 ^ ((d - 1) + 1) := by rw [show (d - 1) + 1 = d by omega]
        _ = 2 * (5 * 2 ^ (d - 1)) := by rw [pow_succ']; ring⟩
    have h2ev : (5 * 2 ^ d) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2d_dvd
    have h2d4 : 4 ≤ 2 ^ d := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hd2)
    have hA_odd : A % 2 = 1 := by dsimp [A]; omega
    have h2u := congrArg (· % 2) hgu_eq
    rw [Nat.mul_mod, hg_odd, hA_odd] at h2u
    omega
  have hx0_fac : x ⟨0, hm1⟩ + c = 2 ^ k * u_raw := by
    have hmul : g * (x ⟨0, hm1⟩ + c) = g * (2 ^ k * u_raw) := by
      calc g * (x ⟨0, hm1⟩ + c) = g * x ⟨0, hm1⟩ + g * c := by ring
        _ = X_seq 0 + C_raw := by rw [hgx_eq, hgc_eq]
        _ = 2 ^ k * A := hX0_sum
        _ = 2 ^ k * (g * u_raw) := by rw [hgu_eq]
        _ = g * (2 ^ k * u_raw) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg1 hmul
  have hrel_vk : 3 ^ k * (x ⟨0, hm1⟩ + c) = 2 ^ (k + d) * x ⟨k, by omega⟩ + c * 2 ^ k := by
    have hrel_raw : 3 ^ k * A = 2 ^ d * X_seq k + C_raw := by
      have h1 : 3 ^ (k + 1) + C_raw = 4 * 2 ^ (k + d) := by
        rw [pow_succ' 3 k, add_comm]; exact hC_raw_def
      have h2 : 2 ^ d * X_seq k + 4 * 2 ^ (k + d) = 5 * 2 ^ d * 3 ^ k := by
        calc 2 ^ d * X_seq k + 4 * 2 ^ (k + d)
            = 2 ^ d * X_seq k + 2 ^ d * (4 * 2 ^ k) := by rw [pow_add]; ring
          _ = 2 ^ d * (X_seq k + 4 * 2 ^ k) := by ring
          _ = 2 ^ d * (5 * 3 ^ k) := by rw [hXk_def]
          _ = 5 * 2 ^ d * 3 ^ k := by ring
      have h3 : 3 ^ k * A + 3 ^ (k + 1) = 5 * 2 ^ d * 3 ^ k := by
        calc 3 ^ k * A + 3 ^ (k + 1) = 3 ^ k * A + 3 ^ k * 3 := by rw [pow_succ 3 k]
          _ = 3 ^ k * (A + 3) := by ring
          _ = 3 ^ k * (5 * 2 ^ d) := by rw [hA_def]
          _ = 5 * 2 ^ d * 3 ^ k := by ring
      omega
    have hmul : g * (3 ^ k * (x ⟨0, hm1⟩ + c)) = g * (2 ^ (k + d) * x ⟨k, by omega⟩ + c * 2 ^ k) := by
      calc g * (3 ^ k * (x ⟨0, hm1⟩ + c))
          = 3 ^ k * (g * x ⟨0, hm1⟩ + g * c) := by ring
        _ = 3 ^ k * (X_seq 0 + C_raw) := by rw [hgx_eq, hgc_eq]
        _ = 2 ^ k * (3 ^ k * A) := by rw [hX0_sum]; ring
        _ = 2 ^ k * (2 ^ d * X_seq k + C_raw) := by rw [hrel_raw]
        _ = 2 ^ (k + d) * X_seq k + C_raw * 2 ^ k := by rw [pow_add]; ring
        _ = g * (2 ^ (k + d) * x ⟨k, by omega⟩ + c * 2 ^ k) := by
            rw [← hgx_eq ⟨k, by omega⟩, ← hgc_eq]; ring
    exact Nat.eq_of_mul_eq_mul_left hg1 hmul
  exact ⟨c, m, x, a, hp, hc_ge2, hc_lt_x, hM_lt_x, ⟨0, hm1⟩, ⟨k, by omega⟩,
    hv0_mem, hvk_mem, hx0_lt_xk, k, d, by omega, hd2, h3k_lt, u_raw, hu_odd, hx0_fac, hrel_vk⟩

end CollatzAnalytic.ValleyMonotonicitySlopeEquivalenceAndF2InversionCore

-- APAF Bioinformatics | ValleyMonotonicitySlopeEquivalenceAndF2InversionCore.lean | Approved | 2026-12-13
