/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import InvariantFilterSoundness.NewmanQuotientCycleRigidity
import InvariantFilterSoundness.SzegoMahlerPolyCore
import InvariantFilterSoundness.SzegoMahlerParsevalBounds


/-!
# Szegő–Mahler Characteristic Sparsity & Dual-Arc Coupling (`SzegoMahlerSparsity`)

Formalises Pillar 1 and Track A (`J. Number Theory` / `Mathematika` standalone Mahler-measure track)
for the family `P_{S,m}(X) = X^S - (X + 1)^m`:

1. `szego_vieta_mahler_inner_outer_balance`: exact complex root count/squarefreeness, Vieta-Mahler
   moduli products `∏ |α_j| = 1`, `∏ |α_j + 1| = 1`, `∏ (2 - α_j) = 2^S - 3^m`, non-emptiness of
   outer (`> 1`) and inner (`< 1`) roots when `3^m < 2^S`, and exact Jensen-Mahler inner/outer log balance.
2. `szego_lsb_msb_dual_arc_coupling`: exponential `2`-adic LSB series truncation inside `‖z‖ < 1`
   coupled with Archimedean MSB localisation at any Perron root `ρ > 1`.
3. `szego_multiroot_resultant_norm_identity`: global `S`-root resultant product linking `(2^S - 3^m)`
   to the characteristic roots of `Q_Ω` and `B_Ω`.
4. `smyth_mahler_measure_and_littlewood_sparsity_bound`: Landau `ℓ²` root-product lower bound +
   uniform `S`-independent Smyth-Clausen exponential sparsity law `M(P_{S,m}) ≥ c₀^(1/2) * exp(μ_Smyth * m)`
   with `8 / 5 < exp(2 * μ_Smyth)` forcing exponential support size on every height-`1` Littlewood multiple.
5. `littlewood_multiple_perron_degree_floor`: Perron-Frobenius degree lower bound
   `(2 - ρ) * ρ^(deg + 2) > 1` blocking bounded-degree Littlewood quotients near `ρ ≥ φ`.
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial Real Complex MeasureTheory

private lemma mon_riemann_sum_err {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ}
    (hmono : MonotoneOn g (Set.Icc 0 Real.pi))
    (hsym : ∀ φ, g (2 * Real.pi - φ) = g φ)
    (hbd : ∀ φ, 0 ≤ g φ ∧ g φ ≤ Real.log 3)
    (hint : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    |(∑ r ∈ Finset.range m, g (2 * Real.pi * (r : ℝ) / (m : ℝ))) -
        (m : ℝ) * ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ)| ≤
      3 * Real.log 3 := by
  let h : ℝ := 2 * Real.pi / (m : ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := by positivity
  have hmh : (m : ℝ) * h = 2 * Real.pi := by dsimp [h]; field_simp [hm_pos.ne']
  have hr_eq : ∀ r : ℕ, 2 * Real.pi * (r : ℝ) / (m : ℝ) = (r : ℝ) * h := by
    intro r; dsimp [h]; ring
  simp_rw [hr_eq]
  have hsplit_int : ∫ φ in (0 : ℝ)..2 * Real.pi, g φ =
      ∑ r ∈ Finset.range m, ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ := by
    have hsum : ∑ r ∈ Finset.range m, ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ =
        ∫ φ in (0 : ℝ) * h..(m : ℝ) * h, g φ := by
      exact intervalIntegral.sum_integral_adjacent_intervals (fun k hk =>
        hint.mono_set (by
          have hk_le : (k + 1 : ℝ) ≤ m := by exact_mod_cast hk
          have hkr : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
          have hmr : (0 : ℝ) ≤ 2 * Real.pi := by positivity
          rw [Set.uIcc_of_le hkr, Set.uIcc_of_le hmr]
          refine Set.Icc_subset_Icc (by positivity) ?_
          calc ((k + 1 : ℕ) : ℝ) * h = (k + 1 : ℝ) * h := by push_cast; rfl
            _ ≤ (m : ℝ) * h := mul_le_mul_of_nonneg_right hk_le hh_pos.le
            _ = 2 * Real.pi := hmh))
    simpa [hmh] using hsum.symm
  have hant : AntitoneOn g (Set.Icc Real.pi (2 * Real.pi)) := by
    intro a ha b hb hab
    have ha' : 2 * Real.pi - a ∈ Set.Icc 0 Real.pi := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hb' : 2 * Real.pi - b ∈ Set.Icc 0 Real.pi := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    rw [← hsym a, ← hsym b]
    exact hmono hb' ha' (by linarith)
  have hpt : ∀ r ∈ Finset.range m,
      |h * g ((r : ℝ) * h) - ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ| ≤
        if 2 * (r + 1) ≤ m then
          h * (g (((r + 1 : ℕ) : ℝ) * h) - g ((r : ℝ) * h))
        else if m ≤ 2 * r then
          h * (g ((r : ℝ) * h) - g (((r + 1 : ℕ) : ℝ) * h))
        else h * Real.log 3 := by
    intro r hr
    have hr_lt : r < m := Finset.mem_range.mp hr
    have hle_ab : (r : ℝ) * h ≤ ((r + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have hint_r : IntervalIntegrable g volume ((r : ℝ) * h) (((r + 1 : ℕ) : ℝ) * h) :=
      hint.mono_set (by
        rw [Set.uIcc_of_le hle_ab, Set.uIcc_of_le (by positivity)]
        refine Set.Icc_subset_Icc (by positivity) ?_
        have hk_le : (r + 1 : ℝ) ≤ m := by exact_mod_cast hr_lt
        calc ((r + 1 : ℕ) : ℝ) * h = (r + 1 : ℝ) * h := by push_cast; rfl
          _ ≤ (m : ℝ) * h := mul_le_mul_of_nonneg_right hk_le hh_pos.le
          _ = 2 * Real.pi := hmh)
    have hlen : ((r + 1 : ℕ) : ℝ) * h - (r : ℝ) * h = h := by push_cast; ring
    by_cases h1 : 2 * (r + 1) ≤ m
    · simp only [h1, ↓reduceIte]
      have hb_pi : ((r + 1 : ℕ) : ℝ) * h ≤ Real.pi := by
        have hk2 : (2 * (r + 1) : ℝ) ≤ m := by exact_mod_cast h1
        have : ((r + 1 : ℕ) : ℝ) * h = ((2 * (r + 1) : ℝ) / m) * Real.pi := by
          dsimp [h]; push_cast; ring
        rw [this]
        exact mul_le_of_le_one_left Real.pi_pos.le ((div_le_one hm_pos).mpr hk2)
      have ha_nn : 0 ≤ (r : ℝ) * h := by positivity
      have hlo : h * g ((r : ℝ) * h) ≤ ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ := by
        have hconst : h * g ((r : ℝ) * h) = ∫ _φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g ((r : ℝ) * h) := by
          rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
        rw [hconst]
        apply intervalIntegral.integral_mono_on hle_ab intervalIntegrable_const hint_r
        intro φ hφ
        exact hmono ⟨ha_nn, le_trans hle_ab hb_pi⟩ ⟨le_trans ha_nn hφ.1, le_trans hφ.2 hb_pi⟩ hφ.1
      have hhi : ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ ≤ h * g (((r + 1 : ℕ) : ℝ) * h) := by
        have hconst : h * g (((r + 1 : ℕ) : ℝ) * h) =
            ∫ _φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g (((r + 1 : ℕ) : ℝ) * h) := by
          rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
        rw [hconst]
        apply intervalIntegral.integral_mono_on hle_ab hint_r intervalIntegrable_const
        intro φ hφ
        exact hmono ⟨le_trans ha_nn hφ.1, le_trans hφ.2 hb_pi⟩ ⟨le_trans ha_nn hle_ab, hb_pi⟩ hφ.2
      rw [abs_of_nonpos (by linarith), neg_sub]
      linarith
    · simp only [h1, ↓reduceIte]
      by_cases h2 : m ≤ 2 * r
      · simp only [h2, ↓reduceIte]
        have ha_pi : Real.pi ≤ (r : ℝ) * h := by
          have hk2 : (m : ℝ) ≤ 2 * r := by exact_mod_cast h2
          have : (r : ℝ) * h = ((2 * (r : ℝ)) / m) * Real.pi := by dsimp [h]; ring
          rw [this]
          exact le_mul_of_one_le_left Real.pi_pos.le ((one_le_div hm_pos).mpr hk2)
        have hb_2pi : ((r + 1 : ℕ) : ℝ) * h ≤ 2 * Real.pi := by
          have hk_le : (r + 1 : ℝ) ≤ m := by exact_mod_cast hr_lt
          calc ((r + 1 : ℕ) : ℝ) * h = (r + 1 : ℝ) * h := by push_cast; rfl
            _ ≤ (m : ℝ) * h := mul_le_mul_of_nonneg_right hk_le hh_pos.le
            _ = 2 * Real.pi := hmh
        have hlo : h * g (((r + 1 : ℕ) : ℝ) * h) ≤ ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ := by
          have hconst : h * g (((r + 1 : ℕ) : ℝ) * h) =
              ∫ _φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g (((r + 1 : ℕ) : ℝ) * h) := by
            rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
          rw [hconst]
          apply intervalIntegral.integral_mono_on hle_ab intervalIntegrable_const hint_r
          intro φ hφ
          exact hant ⟨le_trans ha_pi hφ.1, le_trans hφ.2 hb_2pi⟩ ⟨le_trans ha_pi hle_ab, hb_2pi⟩ hφ.2
        have hhi : ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ ≤ h * g ((r : ℝ) * h) := by
          have hconst : h * g ((r : ℝ) * h) =
              ∫ _φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g ((r : ℝ) * h) := by
            rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
          rw [hconst]
          apply intervalIntegral.integral_mono_on hle_ab hint_r intervalIntegrable_const
          intro φ hφ
          exact hant ⟨ha_pi, le_trans hle_ab hb_2pi⟩ ⟨le_trans ha_pi hφ.1, le_trans hφ.2 hb_2pi⟩ hφ.1
        rw [abs_of_nonneg (by linarith)]
        linarith
      · simp only [h2, ↓reduceIte]
        have h0g : 0 ≤ h * g ((r : ℝ) * h) := mul_nonneg hh_pos.le (hbd _).1
        have hgb : h * g ((r : ℝ) * h) ≤ h * Real.log 3 := mul_le_mul_of_nonneg_left (hbd _).2 hh_pos.le
        have hint_lo : 0 ≤ ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ :=
          intervalIntegral.integral_nonneg hle_ab (fun φ _ => (hbd φ).1)
        have hint_hi : ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ ≤ h * Real.log 3 := by
          have hconst : h * Real.log 3 = ∫ _φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, Real.log 3 := by
            rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
          rw [hconst]
          exact intervalIntegral.integral_mono_on hle_ab hint_r intervalIntegrable_const (fun φ _ => (hbd φ).2)
        rw [abs_le]
        constructor <;> linarith
  have hsum_err :
      h * |(∑ r ∈ Finset.range m, g ((r : ℝ) * h)) -
          (m : ℝ) * ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ)| ≤
        3 * (h * Real.log 3) := by
    have hrew_diff :
        h * ((∑ r ∈ Finset.range m, g ((r : ℝ) * h)) -
            (m : ℝ) * ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ)) =
          ∑ r ∈ Finset.range m, (h * g ((r : ℝ) * h) -
            ∫ φ in (r : ℝ) * h..((r + 1 : ℕ) : ℝ) * h, g φ) := by
      rw [hsplit_int, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1
      dsimp [h]
      field_simp [hm_pos.ne', Real.pi_ne_zero]
    have h_abs_eq :
        h * |(∑ r ∈ Finset.range m, g ((r : ℝ) * h)) -
            (m : ℝ) * ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ)| =
          |h * ((∑ r ∈ Finset.range m, g ((r : ℝ) * h)) -
            (m : ℝ) * ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ))| := by
      rw [abs_mul, abs_of_pos hh_pos]
    rw [h_abs_eq, hrew_diff]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hpt) ?_
    let k1 : ℕ := m / 2
    let k2 : ℕ := (m + 1) / 2
    have h_le1 : ∑ r ∈ Finset.range k1, h * (g (((r + 1 : ℕ) : ℝ) * h) - g ((r : ℝ) * h)) =
        h * (g ((k1 : ℝ) * h) - g 0) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun r => g ((r : ℝ) * h))]
      simp
    have hk2_le : k2 ≤ m := by omega
    have h_le2 : ∑ r ∈ Finset.Ico k2 m, h * (g ((r : ℝ) * h) - g (((r + 1 : ℕ) : ℝ) * h)) =
        h * (g ((k2 : ℝ) * h) - g ((m : ℝ) * h)) := by
      rw [← Finset.mul_sum, Finset.sum_Ico_eq_sub _ hk2_le,
        Finset.sum_range_sub' (fun r => g ((r : ℝ) * h)) m,
        Finset.sum_range_sub' (fun r => g ((r : ℝ) * h)) k2]
      ring
    have hsum_A : ∑ r ∈ Finset.range m,
        (if 2 * (r + 1) ≤ m then h * (g (((r + 1 : ℕ) : ℝ) * h) - g ((r : ℝ) * h)) else 0) ≤
        h * Real.log 3 := by
      have hrew : ∑ r ∈ Finset.range m,
          (if 2 * (r + 1) ≤ m then h * (g (((r + 1 : ℕ) : ℝ) * h) - g ((r : ℝ) * h)) else 0) =
          ∑ r ∈ Finset.range k1, h * (g (((r + 1 : ℕ) : ℝ) * h) - g ((r : ℝ) * h)) := by
        rw [← Finset.sum_filter]
        congr 1
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, k1]
        omega
      rw [hrew, h_le1]
      nlinarith [(hbd ((k1 : ℝ) * h)).2, (hbd 0).1]
    have hsum_B : ∑ r ∈ Finset.range m,
        (if ¬ (2 * (r + 1) ≤ m) ∧ m ≤ 2 * r then
          h * (g ((r : ℝ) * h) - g (((r + 1 : ℕ) : ℝ) * h)) else 0) ≤
        h * Real.log 3 := by
      have hrew : ∑ r ∈ Finset.range m,
          (if ¬ (2 * (r + 1) ≤ m) ∧ m ≤ 2 * r then
            h * (g ((r : ℝ) * h) - g (((r + 1 : ℕ) : ℝ) * h)) else 0) =
          ∑ r ∈ Finset.Ico k2 m, h * (g ((r : ℝ) * h) - g (((r + 1 : ℕ) : ℝ) * h)) := by
        rw [← Finset.sum_filter]
        congr 1
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, k2]
        omega
      rw [hrew, h_le2]
      nlinarith [(hbd ((k2 : ℝ) * h)).2, (hbd ((m : ℝ) * h)).1]
    have hsum_C : ∑ r ∈ Finset.range m,
        (if ¬ (2 * (r + 1) ≤ m) ∧ ¬ (m ≤ 2 * r) then h * Real.log 3 else 0) ≤
        h * Real.log 3 := by
      have hfilt : (Finset.range m).filter (fun r => ¬ (2 * (r + 1) ≤ m) ∧ ¬ (m ≤ 2 * r)) ⊆
          { (m - 1) / 2 } := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hr ⊢
        omega
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.range m).filter (fun r => ¬ (2 * (r + 1) ≤ m) ∧ ¬ (m ≤ 2 * r))).card ≤ 1 :=
        le_trans (Finset.card_le_card hfilt) (by simp)
      have hcardR : (((Finset.range m).filter
          (fun r => ¬ (2 * (r + 1) ≤ m) ∧ ¬ (m ≤ 2 * r))).card : ℝ) ≤ 1 := by exact_mod_cast hcard
      have hlog3 : 0 ≤ h * Real.log 3 := mul_nonneg hh_pos.le (Real.log_nonneg (by norm_num))
      nlinarith
    have hsum_pt :
        ∑ r ∈ Finset.range m,
          (if 2 * (r + 1) ≤ m then h * (g (((r + 1 : ℕ) : ℝ) * h) - g ((r : ℝ) * h))
          else if m ≤ 2 * r then h * (g ((r : ℝ) * h) - g (((r + 1 : ℕ) : ℝ) * h))
          else h * Real.log 3) =
        (∑ r ∈ Finset.range m,
          if 2 * (r + 1) ≤ m then h * (g (((r + 1 : ℕ) : ℝ) * h) - g ((r : ℝ) * h)) else 0) +
        (∑ r ∈ Finset.range m,
          if ¬ (2 * (r + 1) ≤ m) ∧ m ≤ 2 * r then
            h * (g ((r : ℝ) * h) - g (((r + 1 : ℕ) : ℝ) * h)) else 0) +
        (∑ r ∈ Finset.range m,
          if ¬ (2 * (r + 1) ≤ m) ∧ ¬ (m ≤ 2 * r) then h * Real.log 3 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro r _
      by_cases ha : 2 * (r + 1) ≤ m <;> by_cases hb : m ≤ 2 * r <;> simp [ha, hb]
    rw [hsum_pt]
    linarith
  have hmul_c : h * |(∑ r ∈ Finset.range m, g ((r : ℝ) * h)) -
      (m : ℝ) * ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ)| ≤ h * (3 * Real.log 3) := by
    linarith
  exact (mul_le_mul_iff_of_pos_left hh_pos).mp hmul_c

private lemma smythConstant_lower_bound :
    Real.log (8 / 5) < 2 * smythConstant := by
  have hint : CircleIntegrable (fun z : ℂ => Real.posLog ‖z + 1‖) 0 1 :=
    circleIntegrable_posLog_norm_add_one
  have hint_fn : IntervalIntegrable (fun θ : ℝ => Real.posLog ‖circleMap 0 1 θ + 1‖) volume 0 (2 * Real.pi) :=
    hint
  have hnonneg : ∀ θ : ℝ, 0 ≤ Real.posLog ‖circleMap 0 1 θ + 1‖ := fun _ => Real.posLog_nonneg
  have hnorm_sq : ∀ θ : ℝ, ‖circleMap 0 1 θ + 1‖ ^ 2 = 2 + 2 * Real.cos θ := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [circleMap, zero_add, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      add_zero, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, one_mul, zero_mul, sub_zero]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hpi3_pos : (0 : ℝ) ≤ Real.pi / 3 := by positivity
  have hpi3_pi2 : Real.pi / 3 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi2_3pi2 : Real.pi / 2 ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  have h3pi2_5pi3 : 3 * Real.pi / 2 ≤ 5 * Real.pi / 3 := by linarith [Real.pi_pos]
  have h5pi3_2pi : 5 * Real.pi / 3 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hsub_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi →
      IntervalIntegrable (fun θ : ℝ => Real.posLog ‖circleMap 0 1 θ + 1‖) volume a b := by
    intro a b ha hab hb
    exact hint_fn.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc ha hb)
  have hsym_pt : ∀ θ : ℝ, Real.posLog ‖circleMap 0 1 (2 * Real.pi - θ) + 1‖ =
      Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    intro θ
    have hnorm_sym : ‖circleMap 0 1 (2 * Real.pi - θ) + 1‖ = ‖circleMap 0 1 θ + 1‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_sq, hnorm_sq, Real.cos_two_pi_sub]
    rw [hnorm_sym]
  have hlb_pi3 : (Real.pi / 3) * (Real.log 3 / 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi / 3, Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    have hconst : (Real.pi / 3) * (Real.log 3 / 2) =
        ∫ _θ in (0 : ℝ)..Real.pi / 3, (Real.log 3 / 2) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hconst]
    apply intervalIntegral.integral_mono_on hpi3_pos intervalIntegrable_const
      (hsub_int 0 (Real.pi / 3) le_rfl hpi3_pos (by linarith [Real.pi_pos]))
    intro θ hθ
    have hcos_ge : 1 / 2 ≤ Real.cos θ := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hθ.1, by linarith [hθ.2]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ.2
    have hns_ge : 3 ≤ ‖circleMap 0 1 θ + 1‖ ^ 2 := by rw [hnorm_sq]; linarith
    have hlog_ge : Real.log 3 ≤ 2 * Real.posLog ‖circleMap 0 1 θ + 1‖ := by
      have hp : Real.posLog (‖circleMap 0 1 θ + 1‖ ^ 2) = 2 * Real.posLog ‖circleMap 0 1 θ + 1‖ := by
        simp [Real.posLog_pow]
      rw [← hp, Real.posLog_eq_log_max_one (sq_nonneg _)]
      exact Real.log_le_log (by norm_num) (le_trans hns_ge (le_max_right 1 _))
    linarith
  have hlb_pi2 : (Real.pi / 6) * (Real.log 2 / 2) ≤
      ∫ θ in (Real.pi / 3)..Real.pi / 2, Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    have hlen : Real.pi / 2 - Real.pi / 3 = Real.pi / 6 := by ring
    have hconst : (Real.pi / 6) * (Real.log 2 / 2) =
        ∫ _θ in (Real.pi / 3)..Real.pi / 2, (Real.log 2 / 2) := by
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
    rw [hconst]
    apply intervalIntegral.integral_mono_on hpi3_pi2 intervalIntegrable_const
      (hsub_int (Real.pi / 3) (Real.pi / 2) hpi3_pos hpi3_pi2 (by linarith [Real.pi_pos]))
    intro θ hθ
    have hcos_ge : 0 ≤ Real.cos θ := by
      rw [← Real.cos_pi_div_two]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ.2
    have hns_ge : 2 ≤ ‖circleMap 0 1 θ + 1‖ ^ 2 := by rw [hnorm_sq]; linarith
    have hlog_ge : Real.log 2 ≤ 2 * Real.posLog ‖circleMap 0 1 θ + 1‖ := by
      have hp : Real.posLog (‖circleMap 0 1 θ + 1‖ ^ 2) = 2 * Real.posLog ‖circleMap 0 1 θ + 1‖ := by
        simp [Real.posLog_pow]
      rw [← hp, Real.posLog_eq_log_max_one (sq_nonneg _)]
      exact Real.log_le_log (by norm_num) (le_trans hns_ge (le_max_right 1 _))
    linarith
  have hsym_int1 : ∫ θ in (5 * Real.pi / 3)..2 * Real.pi, Real.posLog ‖circleMap 0 1 θ + 1‖ =
      ∫ θ in (0 : ℝ)..Real.pi / 3, Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u => Real.posLog ‖circleMap 0 1 u + 1‖) (2 * Real.pi) (a := 0) (b := Real.pi / 3)
    simp_rw [hsym_pt] at hcomp
    convert hcomp.symm using 1
    ring_nf
  have hsym_int2 : ∫ θ in (3 * Real.pi / 2)..5 * Real.pi / 3, Real.posLog ‖circleMap 0 1 θ + 1‖ =
      ∫ θ in (Real.pi / 3)..Real.pi / 2, Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u => Real.posLog ‖circleMap 0 1 u + 1‖) (2 * Real.pi) (a := Real.pi / 3) (b := Real.pi / 2)
    simp_rw [hsym_pt] at hcomp
    convert hcomp.symm using 1
    ring_nf
  have hmid_nn : 0 ≤ ∫ θ in (Real.pi / 2)..3 * Real.pi / 2, Real.posLog ‖circleMap 0 1 θ + 1‖ :=
    intervalIntegral.integral_nonneg hpi2_3pi2 (fun θ _ => hnonneg θ)
  have hfull :
      (∫ θ in (0 : ℝ)..Real.pi / 3, Real.posLog ‖circleMap 0 1 θ + 1‖) +
      (∫ θ in (Real.pi / 3)..Real.pi / 2, Real.posLog ‖circleMap 0 1 θ + 1‖) +
      (∫ θ in (Real.pi / 2)..3 * Real.pi / 2, Real.posLog ‖circleMap 0 1 θ + 1‖) +
      (∫ θ in (3 * Real.pi / 2)..5 * Real.pi / 3, Real.posLog ‖circleMap 0 1 θ + 1‖) +
      (∫ θ in (5 * Real.pi / 3)..2 * Real.pi, Real.posLog ‖circleMap 0 1 θ + 1‖) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    have hi1 := hsub_int 0 (Real.pi / 3) le_rfl hpi3_pos (by linarith [Real.pi_pos])
    have hi2 := hsub_int (Real.pi / 3) (Real.pi / 2) hpi3_pos hpi3_pi2 (by linarith [Real.pi_pos])
    have hi3 := hsub_int (Real.pi / 2) (3 * Real.pi / 2) (by positivity) hpi2_3pi2 (by linarith [Real.pi_pos])
    have hi4 := hsub_int (3 * Real.pi / 2) (5 * Real.pi / 3) (by positivity) h3pi2_5pi3 h5pi3_2pi
    have hi5 := hsub_int (5 * Real.pi / 3) (2 * Real.pi) (by positivity) h5pi3_2pi le_rfl
    have ha1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    have ha3 := intervalIntegral.integral_add_adjacent_intervals ((hi1.trans hi2).trans hi3) hi4
    have ha4 := intervalIntegral.integral_add_adjacent_intervals (((hi1.trans hi2).trans hi3).trans hi4) hi5
    linarith
  have htotal_lb : Real.pi * (Real.log 3 / 3 + Real.log 2 / 6) ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi, Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    linarith
  have h2smyth : (Real.log 3 / 3 + Real.log 2 / 6) ≤ 2 * smythConstant := by
    unfold smythConstant
    rw [Real.circleAverage_def, smul_eq_mul]
    calc Real.log 3 / 3 + Real.log 2 / 6
        = 2 * ((2 * Real.pi)⁻¹ * (Real.pi * (Real.log 3 / 3 + Real.log 2 / 6))) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ 2 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, Real.posLog ‖circleMap 0 1 θ + 1‖) := by
          gcongr
  have hpow6 : 6 * Real.log (8 / 5) < Real.log 18 := by
    rw [show (6 : ℝ) * Real.log (8 / 5) = ((6 : ℕ) : ℝ) * Real.log (8 / 5) by norm_num, ← Real.log_pow]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlog18 : Real.log 18 = 2 * Real.log 3 + Real.log 2 := by
    rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  linarith

/-- **Theorem 4 (Smyth–Clausen Uniform Exponential Mahler Sparsity of `X^S - (X + 1)^m`):**
Establishes both stages uniformly across all `1 ≤ m < S`:
1. Uniform `S`-independent Smyth-Clausen logarithmic Mahler deviation
   `|log M(X^S - (X + 1)^m) - m * smythConstant| ≤ C₀` (`C₀ = Real.log 2 + 3 * Real.log 3`) and
   strictly exponential base `8 / 5 < exp(2 * smythConstant)`.
2. For every non-zero multiple `H ∈ ℤ[X]` with `(X^S - (X + 1)^m) ∣ H`:
   `c₀ * exp(2 * smythConstant * m) ≤ E₂(H)`, and whenever `H ∈ {-1, 0, 1}[X]` has height `≤ 1`,
   exponential support sparsity `c₀ * exp(2 * smythConstant * m) ≤ H.support.card`. -/
private lemma prod_mahlerMeasure (s : Finset ℕ) (f : ℕ → Polynomial ℂ) :
    (∏ r ∈ s, f r).mahlerMeasure = ∏ r ∈ s, (f r).mahlerMeasure := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mahlerMeasure_mul, ih]

private lemma quadFactor_eq_circleMap (φ : ℝ) :
    quadFactor φ = (Polynomial.X + 1 : Polynomial ℂ) ^ 2 -
      Polynomial.C (circleMap 0 1 φ) * Polynomial.X := by
  unfold quadFactor
  simp [circleMap, mul_comm Complex.I (φ : ℂ)]

private lemma quadFactor_logMahler_intervalIntegrable :
    IntervalIntegrable (fun φ => (quadFactor φ).logMahlerMeasure) volume 0 (2 * Real.pi) := by
  have hcont_m : Continuous (fun φ : ℝ => (quadFactor φ).mahlerMeasure) := by
    have hform : ∀ φ, (quadFactor φ).mahlerMeasure =
        ((1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2 +
          Real.sqrt (((1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2) ^ 2 - 4)) / 2 := by
      intro φ
      set R := (quadFactor φ).mahlerMeasure
      set K := (1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2
      have hR1 : 1 ≤ R := (quadFactor φ).one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
        rw [(quadFactor_monic φ).leadingCoeff, norm_one])
      have hf := quadFactor_mahlerMeasure_formula φ
      have hR_quad : (2 * R - K) ^ 2 = K ^ 2 - 4 := by
        have hR0 : R ≠ 0 := by linarith
        have hmul : R ^ 2 - K * R + 1 = 0 := by
          calc R ^ 2 - K * R + 1 = R * (R + R⁻¹ - K) := by field_simp [hR0]; ring
            _ = 0 := by rw [hf, sub_self, mul_zero]
        linarith
      have hpos_diff : 0 ≤ 2 * R - K := by
        dsimp [R, K] at hf ⊢
        have hinv_le1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
        dsimp [R] at hinv_le1
        linarith
      have hsq_rt : 2 * R - K = Real.sqrt (K ^ 2 - 4) := by
        rw [← hR_quad, Real.sqrt_sq hpos_diff]
      linarith
    have hfun : (fun φ => (quadFactor φ).mahlerMeasure) =
        (fun φ => ((1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2 +
          Real.sqrt (((1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2) ^ 2 - 4)) / 2) :=
      funext hform
    rw [hfun]
    fun_prop
  have hcont_log : Continuous (fun φ : ℝ => (quadFactor φ).logMahlerMeasure) := by
    have hfn : (fun φ => (quadFactor φ).logMahlerMeasure) =
        (fun φ => Real.log ((quadFactor φ).mahlerMeasure)) :=
      funext (fun _ => Polynomial.logMahlerMeasure_eq_log_MahlerMeasure)
    rw [hfn]
    exact Continuous.log hcont_m (fun φ =>
      (Polynomial.mahlerMeasure_pos_of_ne_zero (quadFactor_ne_zero φ)).ne')
  exact hcont_log.intervalIntegrable 0 (2 * Real.pi)

private lemma charPolyC_logMahler_dev {S m : ℕ} (hm : 1 ≤ m) (hmS : m < S) :
    |(charPolyC S m).logMahlerMeasure - (m : ℝ) * smythConstant| ≤
      Real.log 2 + 3 * Real.log 3 := by
  let C₀ : ℝ := Real.log 2 + 3 * Real.log 3
  have hupper := charPolyC_logMahler_upper hmS
  have hlower_sym := logMahler_char_lower_via_sym hm hmS
  have hprod_Q := roots_of_unity_prod_sym_X hm
  let Q : Polynomial ℂ := (Polynomial.X + 1) ^ (2 * m) - Polynomial.X ^ m
  have hprod_mahler : Q.logMahlerMeasure =
      ∑ r ∈ Finset.range m, (quadFactor (2 * Real.pi * (r : ℝ) / (m : ℝ))).logMahlerMeasure := by
    have hpr : Q = ∏ r ∈ Finset.range m, quadFactor (2 * Real.pi * (r : ℝ) / (m : ℝ)) := by
      rw [show Q = (Polynomial.X + 1 : Polynomial ℂ) ^ (2 * m) - Polynomial.X ^ m from rfl,
        hprod_Q]
      refine Finset.prod_congr rfl ?_
      intro r _
      unfold quadFactor
      congr 2
      congr 1
      have harg : (2 * Real.pi * (r : ℝ) / (m : ℝ) : ℂ) * Complex.I =
          Complex.I * ↑(2 * Real.pi * (r : ℝ) / (m : ℝ)) := by
        push_cast; ring
      have harg2 : (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) =
          Complex.I * ↑(2 * Real.pi * (r : ℝ) / (m : ℝ)) := by
        push_cast; ring
      exact congrArg Complex.exp harg2
    have hm_eq : Q.mahlerMeasure =
        ∏ r ∈ Finset.range m, (quadFactor (2 * Real.pi * (r : ℝ) / (m : ℝ))).mahlerMeasure := by
      rw [hpr]
      exact prod_mahlerMeasure (Finset.range m) (fun r => quadFactor (2 * Real.pi * (r : ℝ) / (m : ℝ)))
    have hl := congrArg Real.log hm_eq
    rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure] at hl
    rw [hl, Real.log_prod]
    · refine Finset.sum_congr rfl ?_
      intro r _
      exact (Polynomial.logMahlerMeasure_eq_log_MahlerMeasure).symm
    · intro r _
      exact (Polynomial.mahlerMeasure_pos_of_ne_zero (quadFactor_ne_zero _)).ne'
  have havg_eq : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, (quadFactor φ).logMahlerMeasure =
      2 * smythConstant := by
    have hca := quadFactor_circleAverage_eq_two_smyth
    rw [Real.circleAverage_def, smul_eq_mul] at hca
    have hfun : (fun φ => (quadFactor φ).logMahlerMeasure) =
        (fun φ => ((Polynomial.X + 1 : Polynomial ℂ) ^ 2 -
          Polynomial.C (circleMap 0 1 φ) * Polynomial.X).logMahlerMeasure) :=
      funext (fun φ => congrArg Polynomial.logMahlerMeasure (quadFactor_eq_circleMap φ))
    rw [hfun]
    exact hca
  have hriem := havg_eq ▸ mon_riemann_sum_err hm quadFactor_logMahler_sym_props.1
    quadFactor_logMahler_sym_props.2.1 quadFactor_logMahler_bounds quadFactor_logMahler_intervalIntegrable
  rw [← hprod_mahler] at hriem
  have hlo_P : (m : ℝ) * smythConstant - C₀ ≤ (charPolyC S m).logMahlerMeasure := by
    dsimp [C₀]; linarith [hlower_sym, (abs_le.mp hriem).1]
  rw [abs_le]
  constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
    Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]

/-- **Theorem 4 (Szegő–Smyth Mahler Measure & Exponential Littlewood Support Sparsity):**
Let `smythConstant` be the radial Mahler measure of `X + 1`:
1. Asymptotic Mahler growth: `|log M(X^S - (X + 1)^m) - m * smythConstant| ≤ C₀` uniformly in
   `1 ≤ m < S`, with `exp(2 * smythConstant) > 8 / 5` (`≈ 1.908145 > 1`).
2. For every non-zero multiple `H ∈ ℤ[X]` with `(X^S - (X + 1)^m) ∣ H`:
   `c₀ * exp(2 * smythConstant * m) ≤ E₂(H)`, and whenever `H ∈ {-1, 0, 1}[X]` has height `≤ 1`,
   exponential support sparsity `c₀ * exp(2 * smythConstant * m) ≤ H.support.card`. -/
theorem smyth_mahler_measure_and_littlewood_sparsity_bound :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧
      (∀ S m : ℕ, 1 ≤ m → m < S →
        |(charPolyC S m).logMahlerMeasure - (m : ℝ) * smythConstant| ≤ C₀) ∧
      ((8 / 5 : ℝ) < Real.exp (2 * smythConstant)) ∧
      (∀ S m : ℕ, ∀ H : Polynomial ℤ, 1 ≤ m → m < S → H ≠ 0 → charPolyZ S m ∣ H →
        c₀ * Real.exp (2 * smythConstant * (m : ℝ)) ≤ (polyEnergy2 H : ℝ) ∧
        ((∀ i : ℕ, |H.coeff i| ≤ 1) →
          c₀ * Real.exp (2 * smythConstant * (m : ℝ)) ≤ (H.support.card : ℝ))) := by
  let C₀ : ℝ := Real.log 2 + 3 * Real.log 3
  let c₀ : ℝ := Real.exp (-2 * C₀)
  refine ⟨c₀, C₀, Real.exp_pos _, (fun S m hm hmS => charPolyC_logMahler_dev hm hmS), ?_, ?_⟩
  · rw [← Real.exp_log (by norm_num : (0 : ℝ) < 8 / 5)]
    exact Real.exp_lt_exp.mpr smythConstant_lower_bound
  · intro S m H hm hmS hH_ne hdvd
    rcases hdvd with ⟨G, hHG⟩
    have hG_ne : G ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hHG
      exact hH_ne hHG
    let HC := H.map (Int.castRingHom ℂ)
    let GC := G.map (Int.castRingHom ℂ)
    have hHC_eq : HC = charPolyC S m * GC := by
      simp [HC, GC, charPolyC, hHG]
    have hG_m1 : 1 ≤ GC.mahlerMeasure :=
      Polynomial.one_le_mahlerMeasure_of_ne_zero hG_ne
    have hm_le_H : (charPolyC S m).mahlerMeasure ≤ HC.mahlerMeasure := by
      rw [hHC_eq, Polynomial.mahlerMeasure_mul]
      calc (charPolyC S m).mahlerMeasure
          = (charPolyC S m).mahlerMeasure * 1 := (mul_one _).symm
        _ ≤ (charPolyC S m).mahlerMeasure * GC.mahlerMeasure :=
            mul_le_mul_of_nonneg_left hG_m1 (Polynomial.mahlerMeasure_nonneg _)
    have hlandau : HC.mahlerMeasure ^ 2 ≤ (polyEnergy2 H : ℝ) := by
      have hls := Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff HC
      have hsq : HC.mahlerMeasure ^ 2 ≤ ∑ i ∈ HC.support, ‖HC.coeff i‖ ^ 2 := by
        calc HC.mahlerMeasure ^ 2
            ≤ (Real.sqrt (∑ i ∈ HC.support, ‖HC.coeff i‖ ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (Polynomial.mahlerMeasure_nonneg _) hls 2
          _ = ∑ i ∈ HC.support, ‖HC.coeff i‖ ^ 2 :=
              Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have hcast_eq : (∑ i ∈ HC.support, ‖HC.coeff i‖ ^ 2) = (polyEnergy2 H : ℝ) := by
        have hsup : HC.support = H.support := by
          ext i
          simp [HC, Polynomial.mem_support_iff, Polynomial.coeff_map]
        rw [hsup, polyEnergy2]
        push_cast
        refine Finset.sum_congr rfl ?_
        intro i _
        dsimp [HC]
        rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
        norm_cast
        rw [sq_abs]
      exact hsq.trans_eq hcast_eq
    have hdev := charPolyC_logMahler_dev hm hmS
    have hP_sq_lb : c₀ * Real.exp (2 * smythConstant * (m : ℝ)) ≤
        (charPolyC S m).mahlerMeasure ^ 2 := by
      have hm_eq_exp : (charPolyC S m).mahlerMeasure ^ 2 =
          Real.exp (2 * (charPolyC S m).logMahlerMeasure) := by
        rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, mul_comm 2 _, Real.exp_mul,
          Real.exp_log (Polynomial.mahlerMeasure_pos_of_ne_zero (charPolyC_ne_zero hmS))]
        rw [Real.rpow_two]
      have hexp_c0 : c₀ * Real.exp (2 * smythConstant * (m : ℝ)) =
          Real.exp (2 * ((m : ℝ) * smythConstant - C₀)) := by
        dsimp [c₀]
        rw [← Real.exp_add]
        congr 1; ring
      rw [hm_eq_exp, hexp_c0]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hdev).1])
    have hP_le_E : c₀ * Real.exp (2 * smythConstant * (m : ℝ)) ≤ (polyEnergy2 H : ℝ) := by
      have hsq_mono : (charPolyC S m).mahlerMeasure ^ 2 ≤ HC.mahlerMeasure ^ 2 :=
        pow_le_pow_left₀ (Polynomial.mahlerMeasure_nonneg _) hm_le_H 2
      linarith
    refine ⟨hP_le_E, ?_⟩
    intro hheight
    have hcard_eq : polyEnergy2 H = (H.support.card : ℤ) := by
      rw [polyEnergy2, Finset.card_eq_sum_ones]
      push_cast
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hne0 : H.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
      have hle1 : |H.coeff i| ≤ 1 := hheight i
      have hbounds := abs_le.mp hle1
      have hor : H.coeff i = 1 ∨ H.coeff i = -1 := by omega
      rcases hor with h1 | h1 <;> simp [h1]
    rw [hcard_eq] at hP_le_E
    exact_mod_cast hP_le_E

/-- **Theorem 5 (Perron–Frobenius Degree Floor for Bounded-Height Quotient Multiples):**
Along any positive-determinant characteristic equation (`1 ≤ m`, `3^m < 2^S`, `ρ ∈ (1, 2)` solving
`ρ^S = (ρ + 1)^m`), evaluating `B_poly - charPolyZ S m * H = (2 - X) * Q` at `X = ρ` forces:
1. If `∀ i, Q.coeff i ≤ 1`, then `(ρ - 1) ≤ (2 - ρ) * (ρ ^ (Q.natDegree + 1) - 1)` (hence
   `(2 - ρ) * ρ ^ (Q.natDegree + 2) ≥ 1` whenever `φ ≤ ρ`, i.e. `1 ≤ ρ^2 - ρ`).
2. For any height-`1` polynomial `H` (`∀ i, H.coeff i ≤ 1`) satisfying `1 ≤ (2 - ρ) * aeval ρ H`,
   whenever `1 ≤ ρ^2 - ρ`, we have `1 < (2 - ρ) * ρ ^ (H.natDegree + 2)`. -/
theorem littlewood_multiple_perron_degree_floor {S m : ℕ} (hm : 1 ≤ m) (hgt : 3 ^ m < 2 ^ S)
    {ρ : ℝ} (hρ1 : 1 < ρ) (hρ2 : ρ < 2) (hρ : ρ ^ S = (ρ + 1) ^ m) :
    (∀ (k : ℕ → ℕ) (H Q : Polynomial ℤ),
      (∀ t < m, 1 ≤ k t) → S = ∑ j ∈ Finset.range m, k j →
      (∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) *
        Polynomial.X ^ (∑ j ∈ Finset.range t, k j)) - charPolyZ S m * H = (2 - Polynomial.X) * Q →
      (∀ i : ℕ, Q.coeff i ≤ 1) →
      (ρ - 1) ≤ (2 - ρ) * (ρ ^ (Q.natDegree + 1) - 1) ∧
      ((1 : ℝ) ≤ ρ ^ 2 - ρ → 1 ≤ (2 - ρ) * ρ ^ (Q.natDegree + 2))) ∧
    (∀ H : Polynomial ℤ, (∀ i : ℕ, H.coeff i ≤ 1) →
      (1 : ℝ) ≤ ρ ^ 2 - ρ → (1 : ℝ) ≤ (2 - ρ) * Polynomial.aeval ρ H →
      1 < (2 - ρ) * ρ ^ (H.natDegree + 2)) := by
  have hmS : m < S := by
    by_contra hle
    have hSm : S ≤ m := by omega
    have h2S : 2 ^ S ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hSm
    have h23 : 2 ^ m < 3 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have hgeom_le : ∀ P : Polynomial ℤ, (∀ i : ℕ, P.coeff i ≤ 1) →
      Polynomial.aeval ρ P ≤ (ρ ^ (P.natDegree + 1) - 1) / (ρ - 1) := by
    intro P hP1
    have hsum : Polynomial.aeval ρ P =
        ∑ i ∈ Finset.range (P.natDegree + 1), ((P.coeff i : ℤ) : ℝ) * ρ ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      have hsu : P.support ⊆ Finset.range (P.natDegree + 1) := by
        intro i hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
      rw [← Finset.sum_subset hsu (fun i _ hi => by
        rw [Polynomial.notMem_support_iff.mp hi]
        simp)]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp
    rw [hsum]
    have hle_sum : ∑ i ∈ Finset.range (P.natDegree + 1), ((P.coeff i : ℤ) : ℝ) * ρ ^ i ≤
        ∑ i ∈ Finset.range (P.natDegree + 1), ρ ^ i := by
      refine Finset.sum_le_sum ?_
      intro i _
      have hi1 : ((P.coeff i : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hP1 i
      calc ((P.coeff i : ℤ) : ℝ) * ρ ^ i ≤ 1 * ρ ^ i :=
            mul_le_mul_of_nonneg_right hi1 (pow_nonneg (by linarith) i)
        _ = ρ ^ i := one_mul _
    have hgeom : ∑ i ∈ Finset.range (P.natDegree + 1), ρ ^ i =
        (ρ ^ (P.natDegree + 1) - 1) / (ρ - 1) := by
      have hsub : ρ - 1 ≠ 0 := by linarith
      have hmul : (∑ i ∈ Finset.range (P.natDegree + 1), ρ ^ i) * (ρ - 1) =
          ρ ^ (P.natDegree + 1) - 1 := by
        induction (P.natDegree + 1) with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
      exact (eq_div_iff hsub).mpr hmul
    linarith
  constructor
  · intro k H Q _ _ hid hQ1
    let B : Polynomial ℤ :=
      ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) *
        Polynomial.X ^ (∑ j ∈ Finset.range t, k j)
    have hchar0 : Polynomial.aeval ρ (charPolyZ S m) = 0 := by
      rw [charPolyZ]
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_add, map_one]
      linarith
    have hev := congrArg (Polynomial.aeval ρ) hid
    simp only [map_sub, map_mul, Polynomial.aeval_X, map_ofNat] at hev
    change Polynomial.aeval ρ B - Polynomial.aeval ρ (charPolyZ S m) * Polynomial.aeval ρ H =
      (2 - ρ) * Polynomial.aeval ρ Q at hev
    rw [hchar0, zero_mul, sub_zero] at hev
    have hB_ge1 : 1 ≤ Polynomial.aeval ρ B := by
      have hsum : Polynomial.aeval ρ B =
          ∑ t ∈ Finset.range m, (ρ + 1) ^ (m - 1 - t) * ρ ^ (∑ j ∈ Finset.range t, k j) := by
        dsimp [B]
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro t _
        simp only [map_mul, map_pow, map_add, Polynomial.aeval_X, map_one]
      rw [hsum]
      have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hρ_pos : 0 ≤ ρ := by linarith
      have hρ1_pos : 0 ≤ ρ + 1 := by linarith
      have hterm := Finset.single_le_sum
        (f := fun t => (ρ + 1) ^ (m - 1 - t) * ρ ^ (∑ j ∈ Finset.range t, k j))
        (fun t _ => mul_nonneg (pow_nonneg hρ1_pos _) (pow_nonneg hρ_pos _)) h0_mem
      have ht0 : (ρ + 1) ^ (m - 1 - 0) * ρ ^ (∑ j ∈ Finset.range 0, k j) = (ρ + 1) ^ (m - 1) := by
        simp
      have hp1 : 1 ≤ (ρ + 1) ^ (m - 1) := one_le_pow₀ (by linarith)
      rw [ht0] at hterm
      exact le_trans hp1 hterm
    have hQ_le := hgeom_le Q hQ1
    have h2r_pos : 0 < 2 - ρ := by linarith
    have hr1_pos : 0 < ρ - 1 := by linarith
    have hmul_le : 1 ≤ (2 - ρ) * ((ρ ^ (Q.natDegree + 1) - 1) / (ρ - 1)) := by
      calc 1 ≤ Polynomial.aeval ρ B := hB_ge1
        _ = (2 - ρ) * Polynomial.aeval ρ Q := hev
        _ ≤ (2 - ρ) * ((ρ ^ (Q.natDegree + 1) - 1) / (ρ - 1)) :=
            mul_le_mul_of_nonneg_left hQ_le h2r_pos.le
    have hfin1 : ρ - 1 ≤ (2 - ρ) * (ρ ^ (Q.natDegree + 1) - 1) := by
      have hm1 := mul_le_mul_of_nonneg_right hmul_le hr1_pos.le
      have hsub : ρ - 1 ≠ 0 := hr1_pos.ne'
      calc ρ - 1 = 1 * (ρ - 1) := (one_mul _).symm
        _ ≤ ((2 - ρ) * ((ρ ^ (Q.natDegree + 1) - 1) / (ρ - 1))) * (ρ - 1) := hm1
        _ = (2 - ρ) * (ρ ^ (Q.natDegree + 1) - 1) := by field_simp [hsub]
    refine ⟨hfin1, ?_⟩
    intro hphi
    have hpow_ge : 1 ≤ (ρ - 1) * ρ := by nlinarith
    have hmul_r := mul_le_mul_of_nonneg_right hfin1 (by linarith : 0 ≤ ρ)
    have hle : ρ ^ (Q.natDegree + 1) - 1 ≤ ρ ^ (Q.natDegree + 1) := by linarith
    set d := Q.natDegree + 1
    calc 1 ≤ (ρ - 1) * ρ := hpow_ge
      _ ≤ ((2 - ρ) * (ρ ^ d - 1)) * ρ := hmul_r
      _ = (2 - ρ) * ((ρ ^ d - 1) * ρ) := by ring
      _ ≤ (2 - ρ) * (ρ ^ d * ρ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (by linarith)) h2r_pos.le
      _ = (2 - ρ) * ρ ^ (Q.natDegree + 2) := by
          rw [← pow_succ]
  · intro H hH1 hphi hge1
    have h2r_pos : 0 < 2 - ρ := by linarith
    have hr1_pos : 0 < ρ - 1 := by linarith
    have hH_le := hgeom_le H hH1
    have hmul_le : 1 ≤ (2 - ρ) * ((ρ ^ (H.natDegree + 1) - 1) / (ρ - 1)) :=
      le_trans hge1 (mul_le_mul_of_nonneg_left hH_le h2r_pos.le)
    have hfin1 : ρ - 1 ≤ (2 - ρ) * (ρ ^ (H.natDegree + 1) - 1) := by
      have hm1 := mul_le_mul_of_nonneg_right hmul_le hr1_pos.le
      have hsub : ρ - 1 ≠ 0 := hr1_pos.ne'
      calc ρ - 1 = 1 * (ρ - 1) := (one_mul _).symm
        _ ≤ ((2 - ρ) * ((ρ ^ (H.natDegree + 1) - 1) / (ρ - 1))) * (ρ - 1) := hm1
        _ = (2 - ρ) * (ρ ^ (H.natDegree + 1) - 1) := by field_simp [hsub]
    have hpow_ge : 1 ≤ (ρ - 1) * ρ := by nlinarith
    have hmul_r := mul_le_mul_of_nonneg_right hfin1 (by linarith : 0 ≤ ρ)
    have hstrict : (2 - ρ) * (ρ ^ (H.natDegree + 1) - 1) * ρ < (2 - ρ) * ρ ^ (H.natDegree + 2) := by
      set d := H.natDegree + 1
      have hlt : (ρ ^ d - 1) * ρ < ρ ^ d * ρ :=
        mul_lt_mul_of_pos_right (by linarith) (by linarith)
      calc (2 - ρ) * (ρ ^ d - 1) * ρ
          = (2 - ρ) * ((ρ ^ d - 1) * ρ) := by ring
        _ < (2 - ρ) * (ρ ^ d * ρ) := mul_lt_mul_of_pos_left hlt h2r_pos
        _ = (2 - ρ) * ρ ^ (H.natDegree + 2) := by
            rw [← pow_succ]
    linarith

end InvariantFilterSoundness
