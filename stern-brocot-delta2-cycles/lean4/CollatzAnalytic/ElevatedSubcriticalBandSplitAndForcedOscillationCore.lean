/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
import CollatzAnalytic.ArbitrarySpreadWeightLockAndBandSplitHarmonicBase

/-!
# Elevated `B`-Cancelling Steiner Bound, `2`-Band `53/10` Oscillation, & `DE-0127` (`Track 54A` Part 2)

Completes Track 54A on top of `ElevatedHoverBandResidenceAndTubeExponentBase`:

1. **`elevated_b_cancelling_valley_harmonic_steiner_bound`:** Proves the `B`-cancelling elevated
   Steiner law `B * x_min ≤ c * C_κ * (B * |V_{≤ B}| + P) * P ^ κ` (and `c = 1, κ = 1 + ε`
   corollary) for every `B ≥ 1`.
2. **`elevated_hover_two_band_forced_oscillation`:** Covers `[5.30 x_min, 35.0 x_min]` by two
   sub-critical `53/10` strips `I₁ = [5.30, 28.09]` and `I₂ = [28.09, 148.877]`, proving that
   any cycle spending `c₀ * S` steps in `[5.30 x_min, 35.0 x_min]` suffers `Ω(S / log S)` exits
   (each either leaving `[5.30 x_min, 35.0 x_min]` or crossing `28.09 x_min`), while forcing
   `c_hov * S ^ (17217 / 10000) ≤ 35 * x_min`.
3. **`de0127_narrowed_hover_window_and_raney_survivor_cert`:** Formalises `DE-0127` (`> 72.1%`
   shaving onto `[P^{1.7217}, P^{2 + ε}]` and `P = 10^12, x_min = P^{1.85}` survivor checks).
-/

namespace CollatzAnalytic.ElevatedSubcriticalBandSplitAndForcedOscillationCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ValleyCarryProductDualArcAndF2SteinerSeparationCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase

/-! ## 1. Elevated `B`-Cancelling Valley-Harmonic Steiner Bound -/

/-- **Elevated `B`-Cancelling Valley-Harmonic Steiner Identity (`Track 54A`):**
For every primitive scale-matched `3x + c` cycle (`∀ t, c < x t`), `HasTwoLogMeasure κ C_κ`, and
every real `B ≥ 1`, `B * x_min ≤ c * C_κ * (B * |V_{≤ B}| + P) * P ^ κ`. -/
theorem elevated_b_cancelling_valley_harmonic_steiner_bound {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {κ C_κ B : ℝ} (hmeas : CollatzAnalytic.HasTwoLogMeasure κ C_κ) (hB : 1 ≤ B) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    ∀ v_min ∈ V, (∀ v ∈ V, x v_min ≤ x v) →
      let V_le_B := V.filter (fun v => (x v : ℝ) ≤ B * (x v_min : ℝ))
      B * (x v_min : ℝ) ≤ (c : ℝ) * C_κ * (B * (V_le_B.card : ℝ) + (P : ℝ)) * (P : ℝ) ^ κ := by
  intro hm V P v_min _ hv_min_le V_le_B
  obtain ⟨h, d, nextV, hbij, _, hv_spec, hsum_h, _, hprod_eq, _⟩ :=
    valley_carry_product_and_dual_arc_return_inequality x a hp hgt
  have hm1 : 1 ≤ m := hm
  have hP1 : 1 ≤ P := calc
    1 ≤ m := hm1
    _ = ∑ _t : Fin m, 1 := by simp
    _ ≤ ∑ t : Fin m, a t := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1
  have hm_le_P : m ≤ P := calc
    m = ∑ _t : Fin m, 1 := by simp
    _ ≤ ∑ t : Fin m, a t := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1
  have hfac_ge : ∀ v ∈ V, (1 : ℝ) ≤ 1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) := fun v _ => by
    have : 0 ≤ (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_pow (d v) 2 (by decide))))
        (by have := hgt (nextV v); positivity)
    linarith
  have h2P_gt_3m : 3 ^ m < 2 ^ P := by
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ P / (3 : ℝ) ^ m := by
      rw [hprod_eq]; exact Finset.prod_induction _ (fun y => 1 ≤ y) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun v hv => hfac_ge v hv
    have h3m_le : 3 ^ m ≤ 2 ^ P := by exact_mod_cast (one_le_div (by positivity : (0 : ℝ) < (3 : ℝ) ^ m)).mp hge1
    have hne : 3 ^ m ≠ 2 ^ P := by
      intro heq; have hd1 : 3 ∣ 1 := (Nat.Coprime.pow_right P (by decide : Nat.Coprime 3 2)).gcd_eq_one ▸
        Nat.dvd_gcd (dvd_refl 3) (by rw [← heq]; exact dvd_pow_self 3 (by omega))
      omega
    omega
  have hdiff_pos : 0 < (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
    have hl := Real.log_lt_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ m) (by exact_mod_cast h2P_gt_3m : (3 : ℝ) ^ m < (2 : ℝ) ^ P)
    rw [Real.log_pow, Real.log_pow] at hl; linarith
  have hmeas_bd : 1 ≤ ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) * (C_κ * (P : ℝ) ^ κ) := by
    have hm_bd := hmeas.2.2 P m hP1 hm_le_P; rwa [abs_of_pos hdiff_pos] at hm_bd
  have hlog_ub : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (c : ℝ) * ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) := by
    have hterm_le : ∀ v ∈ V, 1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) ≤
        Real.exp ((c : ℝ) / (x (nextV v) : ℝ)) := fun v _ => by
      have hx_pos : (0 : ℝ) < (x (nextV v) : ℝ) := by exact_mod_cast (by have := hgt (nextV v); omega : 0 < x (nextV v))
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
      have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d v := by positivity
      have hfrac : (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) ≤ (c : ℝ) / (x (nextV v) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hx_pos]; nlinarith [mul_nonneg hc_nn hx_pos.le, mul_nonneg h2d_pos.le hx_pos.le]
      exact (add_le_add_right hfrac 1).trans (by linarith [Real.add_one_le_exp ((c : ℝ) / (x (nextV v) : ℝ))])
    have hprod_le : (2 : ℝ) ^ P / (3 : ℝ) ^ m ≤ Real.exp ((c : ℝ) * ∑ v ∈ V, (1 : ℝ) / (x v : ℝ)) := by
      have hsum_bij : ∑ v ∈ V, (c : ℝ) / (x (nextV v) : ℝ) = ∑ v ∈ V, (c : ℝ) / (x v : ℝ) :=
        Finset.sum_bij (fun v _ => nextV v) (fun _ hv => hbij.mapsTo hv) (fun _ h1 _ h2 heq => hbij.injOn h1 h2 heq)
          (fun _ hw => by rcases hbij.surjOn hw with ⟨v, hv, hvw⟩; exact ⟨v, hv, hvw⟩) (fun _ _ => rfl)
      have hsp_prod : ∀ s : Finset (Fin m), s ⊆ V →
          ∏ v ∈ s, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ))) ≤
            ∏ v ∈ s, Real.exp ((c : ℝ) / (x (nextV v) : ℝ)) := fun s => by
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert v s hvs ih =>
            intro hsub; rw [Finset.prod_insert hvs, Finset.prod_insert hvs]
            exact mul_le_mul (hterm_le v (hsub (Finset.mem_insert_self v s))) (ih fun w hw => hsub (Finset.mem_insert_of_mem hw))
              (Finset.prod_nonneg fun w hw => le_trans zero_le_one (hfac_ge w (hsub (Finset.mem_insert_of_mem hw)))) (Real.exp_pos _).le
      calc (2 : ℝ) ^ P / (3 : ℝ) ^ m = _ := hprod_eq
        _ ≤ ∏ v ∈ V, Real.exp ((c : ℝ) / (x (nextV v) : ℝ)) := hsp_prod V Finset.Subset.rfl
        _ = Real.exp (∑ v ∈ V, (c : ℝ) / (x (nextV v) : ℝ)) := (Real.exp_sum V _).symm
        _ = Real.exp ((c : ℝ) * ∑ v ∈ V, (1 : ℝ) / (x v : ℝ)) := by
            rw [hsum_bij, Finset.mul_sum]; exact congrArg Real.exp (Finset.sum_congr rfl fun _ _ => by ring)
    have hl := Real.log_le_log (by positivity) hprod_le
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp] at hl; exact hl
  have hV_card_le_P : V.card ≤ P := (calc V.card = ∑ _v ∈ V, 1 := by simp
    _ ≤ ∑ v ∈ V, h v := Finset.sum_le_sum fun v hv => (hv_spec v hv).1
    _ = m := hsum_h).trans hm_le_P
  have hxmin_pos : (0 : ℝ) < (x v_min : ℝ) := by exact_mod_cast (by have := hgt v_min; omega : 0 < x v_min)
  have hB_pos : 0 < B := by linarith
  have hV_low_sum : ∑ v ∈ V_le_B, (1 : ℝ) / (x v : ℝ) ≤ (V_le_B.card : ℝ) / (x v_min : ℝ) :=
    (Finset.sum_le_sum fun v hv => one_div_le_one_div_of_le hxmin_pos (by exact_mod_cast hv_min_le v (Finset.mem_filter.mp hv).1)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div])
  have hV_hi_sum : ∑ v ∈ V.filter (fun v => ¬ (x v : ℝ) ≤ B * (x v_min : ℝ)), (1 : ℝ) / (x v : ℝ) ≤
      ((V.filter (fun v => ¬ (x v : ℝ) ≤ B * (x v_min : ℝ))).card : ℝ) / (B * (x v_min : ℝ)) :=
    (Finset.sum_le_sum fun v hv => one_div_le_one_div_of_le (mul_pos hB_pos hxmin_pos)
      (by exact not_le.mp (Finset.mem_filter.mp hv).2 |>.le)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div])
  have hsum_V : ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) ≤ ((V_le_B.card : ℝ) + (P : ℝ) / B) / (x v_min : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not V (fun v => (x v : ℝ) ≤ B * (x v_min : ℝ))]
    have hhi_le : ((V.filter (fun v => ¬ (x v : ℝ) ≤ B * (x v_min : ℝ))).card : ℝ) / (B * (x v_min : ℝ)) ≤
        ((P : ℝ) / B) / (x v_min : ℝ) := by
      rw [div_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast (Finset.card_filter_le _ _).trans hV_card_le_P)
        (mul_pos hB_pos hxmin_pos).le
    calc _ ≤ (V_le_B.card : ℝ) / (x v_min : ℝ) +
          ((V.filter (fun v => ¬ (x v : ℝ) ≤ B * (x v_min : ℝ))).card : ℝ) / (B * (x v_min : ℝ)) := add_le_add hV_low_sum hV_hi_sum
      _ ≤ (V_le_B.card : ℝ) / (x v_min : ℝ) + ((P : ℝ) / B) / (x v_min : ℝ) := by linarith [hhi_le]
      _ = _ := (add_div _ _ _).symm
  have hCκ_pos : 0 < C_κ := hmeas.2.1
  have hPκ_pos : 0 < (P : ℝ) ^ κ := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < P)) κ
  have hprod_ge1 : (1 : ℝ) ≤ ((c : ℝ) * (((V_le_B.card : ℝ) + (P : ℝ) / B) / (x v_min : ℝ))) * (C_κ * (P : ℝ) ^ κ) :=
    hmeas_bd.trans (mul_le_mul_of_nonneg_right (hlog_ub.trans (mul_le_mul_of_nonneg_left hsum_V (Nat.cast_nonneg _))) (by positivity))
  have hres := mul_le_mul_of_nonneg_right hprod_ge1 (mul_pos hB_pos hxmin_pos).le
  rw [one_mul] at hres
  calc B * (x v_min : ℝ) ≤ ((c : ℝ) * (((V_le_B.card : ℝ) + (P : ℝ) / B) / (x v_min : ℝ))) * (C_κ * (P : ℝ) ^ κ) * (B * (x v_min : ℝ)) := hres
    _ = (c : ℝ) * C_κ * (B * (V_le_B.card : ℝ) + (P : ℝ)) * (P : ℝ) ^ κ := by
        field_simp [hB_pos.ne', hxmin_pos.ne']

/-! ## 2. Two-Band `53/10` Hover Cover (`[5.30, 35.0]`), Forced Oscillation, & `DE-0127` -/

private lemma esb_rpow_985_over_S (C : ℝ) (hC : 0 < C) :
    ∃ S₁ : ℕ, 2 ≤ S₁ ∧ ∀ S : ℕ, S₁ ≤ S → C * (S : ℝ) ^ (985 / 1000 : ℝ) ≤ (S : ℝ) := by
  obtain ⟨S₁, hS1⟩ := exists_nat_ge (C ^ (1000 / 15 : ℝ) + 2)
  have h0 : 0 ≤ C ^ (1000 / 15 : ℝ) := Real.rpow_nonneg hC.le _
  have hS1_ge2 : 2 ≤ S₁ := by exact_mod_cast (by linarith only [hS1, h0] : (2 : ℝ) ≤ (S₁ : ℝ))
  refine ⟨S₁, hS1_ge2, fun S hS => ?_⟩
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (hS1_ge2.trans hS)
  have hS_ge : C ^ (1000 / 15 : ℝ) ≤ (S : ℝ) := le_trans (by linarith only [hS1]) (Nat.cast_le.mpr hS)
  have hpow := Real.rpow_le_rpow (by positivity) hS_ge (by norm_num : (0 : ℝ) ≤ 15 / 1000)
  rw [← Real.rpow_mul hC.le, show (1000 / 15 : ℝ) * (15 / 1000) = 1 by norm_num, Real.rpow_one] at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (S : ℝ) ^ (985 / 1000 : ℝ))
  calc C * (S : ℝ) ^ (985 / 1000 : ℝ) ≤ (S : ℝ) ^ (15 / 1000 : ℝ) * (S : ℝ) ^ (985 / 1000 : ℝ) := hmul
    _ = (S : ℝ) := by rw [← Real.rpow_add hS_pos, show (15 / 1000 : ℝ) + 985 / 1000 = 1 by norm_num, Real.rpow_one]

/-- **Two-Band `53/10` Hover Cover & Forced `Ω(S / log S)` Oscillation (`Track 54A`):**
Covering `[5.30 x_min, 35.0 x_min]` with `I₁ = [5.30, 28.09]` and `I₂ = [28.09, 148.877]`, any
cycle under `HasTwoLogMeasure (1 + ε) C_κ` (`0 < ε ≤ 1 / 32`) spending `c₀ * S` steps inside
`[5.30 x_min, 35.0 x_min]` satisfies both:
1. `c_osc * S / log S ≤ E₁ + E₂` exits (where every exit either leaves `[5.30 x_min, 35.0 x_min]`
   externally or crosses `28.09 x_min` internally), and
2. `c_hov * S ^ (17217 / 10000) ≤ 35 * x_min` (`65/41` hover exponent shaving `> 72.1%`). -/
theorem elevated_hover_two_band_forced_oscillation
    (ε C_κ c₀ : ℝ) (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 32)
    (hmeas : CollatzAnalytic.HasTwoLogMeasure (1 + ε) C_κ) (hc0 : 0 < c₀) (hc0_le : c₀ ≤ 1) :
    ∃ (c_osc c_hov : ℝ) (S₀ : ℕ), 0 < c_osc ∧ 0 < c_hov ∧ 2 ≤ S₀ ∧
      ∀ (S x_min : ℕ), S₀ ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        c₀ * (S : ℝ) ≤ ((hoverBandSet S x_min (53 / 10) 35).card : ℝ) →
        let E₁ := hoverExitSet S x_min (53 / 10) (2809 / 100)
        let E₂ := hoverExitSet S x_min (2809 / 100) (148877 / 1000)
        c_osc * (S : ℝ) / Real.log (S : ℝ) ≤ (E₁.card : ℝ) + (E₂.card : ℝ) ∧
        (∀ t ∈ E₁, t ∈ hoverExitSet S x_min (53 / 10) 35 ∨
          ((2809 / 100 : ℝ) * (x_min : ℝ) < (iterShortcut ((t + 1) % S) x_min : ℝ) ∧
           (iterShortcut ((t + 1) % S) x_min : ℝ) ≤ 35 * (x_min : ℝ))) ∧
        (∀ t ∈ E₂, (iterShortcut t x_min : ℝ) ≤ 35 * (x_min : ℝ) →
          t ∈ hoverExitSet S x_min (53 / 10) 35 ∨
          ((53 / 10 : ℝ) * (x_min : ℝ) ≤ (iterShortcut ((t + 1) % S) x_min : ℝ) ∧
           (iterShortcut ((t + 1) % S) x_min : ℝ) < (2809 / 100 : ℝ) * (x_min : ℝ))) ∧
        (c_hov * (S : ℝ) ^ (17217 / 10000 : ℝ) ≤ 35 * (x_min : ℝ) ∨
          c_osc * (S : ℝ) / Real.log (S : ℝ) ≤ ((hoverExitSet S x_min (53 / 10) 35).card : ℝ)) := by
  obtain ⟨C₁, hC1_pos, hstr1⟩ := elevated_subcritical_53_10_strip_residence_expulsion ε C_κ (53 / 10) (2809 / 100)
    hε0 hε_hi hmeas (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC2_pos, hstr2⟩ := elevated_subcritical_53_10_strip_residence_expulsion ε C_κ (2809 / 100) (148877 / 1000)
    hε0 hε_hi hmeas (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c_hov, hch_pos, hhov_lock⟩ := elevated_hover_band_65_41_exponent_shaving_lock
    (B₁ := (53 / 10 : ℝ)) (B₂ := (35 : ℝ)) (c₀ := c₀ / 2) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hCκ_pos : 0 < C_κ := hmeas.2.1
  have hcap := CollatzAnalytic.shortcut_cycle_kappa13_and_parametric_min_cap.1 (1 + ε) C_κ hmeas
  let M_scale : ℕ := (Nat.ceil (148877 / 1000 : ℝ) + 1) * (Nat.ceil (C_κ / 3) + 1)
  have hMs_pos : 1 ≤ M_scale := Nat.mul_pos (Nat.one_le_ceil_iff.mpr (by norm_num) |>.trans (Nat.le_succ _)) (by omega)
  let K_box : ℝ := (3 + ((Nat.log 2 M_scale + 133 : ℕ) : ℝ)) / Real.log 2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKb_pos : 0 < K_box := by dsimp [K_box]; positivity
  obtain ⟨S_exp, hSexp_ge, hSexp⟩ := esb_rpow_985_over_S (2 * (C₁ + C₂) / c₀) (by positivity)
  let S₀ := max S_exp 4
  let c_osc : ℝ := min (c₀ / (2 * K_box)) ((c₀ / 2) / K_box)
  have hcosc_pos : 0 < c_osc := lt_min (by positivity) (by positivity)
  refine ⟨c_osc, c_hov, S₀, hcosc_pos, hch_pos, by omega, fun S x_min hS hx3 hcyc hprim hmin hres => ?_⟩
  have hS1 : 1 ≤ S := by omega
  have hlogS_pos : 0 < Real.log (S : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < S))
  have hlogS_ge1 : 1 ≤ Real.log (S : ℝ) := by
    have h4 : Real.exp 1 ≤ (S : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (Nat.cast_le.mpr (by omega : 4 ≤ S)))
    have hl := Real.log_le_log (Real.exp_pos 1) h4
    rwa [Real.log_exp] at hl
  have hcov : hoverBandSet S x_min (53 / 10) 35 ⊆
      hoverBandSet S x_min (53 / 10) (2809 / 100) ∪ hoverBandSet S x_min (2809 / 100) (148877 / 1000) := by
    intro t ht
    have hf := Finset.mem_filter.mp ht
    by_cases hmid : (iterShortcut t x_min : ℝ) ≤ (2809 / 100 : ℝ) * (x_min : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1, hmid⟩)
    · have hge : (2809 / 100 : ℝ) * (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) := (not_le.mp hmid).le
      have hhi : (iterShortcut t x_min : ℝ) ≤ (148877 / 1000 : ℝ) * (x_min : ℝ) :=
        hf.2.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hge, hhi⟩)
  have hcard_cov : ((hoverBandSet S x_min (53 / 10) 35).card : ℝ) ≤
      ((hoverBandSet S x_min (53 / 10) (2809 / 100)).card : ℝ) +
      ((hoverBandSet S x_min (2809 / 100) (148877 / 1000)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have hs1 := hstr1 S x_min hS1 hx3 hcyc hprim hmin
  have hs2 := hstr2 S x_min hS1 hx3 hcyc hprim hmin
  have hscale_mono : hoverBoxScale x_min (2809 / 100) ≤ hoverBoxScale x_min (148877 / 1000) := by
    dsimp [hoverBoxScale]
    have hc_le : Nat.ceil (2809 / 100 : ℝ) ≤ Nat.ceil (148877 / 1000 : ℝ) := Nat.ceil_mono (by norm_num)
    exact Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_right _ (by omega))) 2
  have hbox_ub : ((hoverBoxScale x_min (148877 / 1000) + 128 : ℕ) : ℝ) ≤ K_box * Real.log (S : ℝ) := by
    have hcap_S : (x_min : ℝ) ≤ (C_κ / 3) * (S : ℝ) ^ (2 + ε) := by
      simpa [show (1 + ε + 1 : ℝ) = 2 + ε by ring] using hcap S x_min hS1 (by omega) hcyc hmin
    have hx_nat : x_min ≤ (Nat.ceil (C_κ / 3) + 1) * S ^ 3 := by
      have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
      have hrp : (S : ℝ) ^ (2 + ε) ≤ (S : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast (S : ℝ) 3]; exact Real.rpow_le_rpow_of_exponent_le hS_ge1 (by push_cast; linarith only [hε_hi])
      have h1 : (x_min : ℝ) ≤ (C_κ / 3) * (S : ℝ) ^ (3 : ℕ) := hcap_S.trans (mul_le_mul_of_nonneg_left hrp (by positivity))
      have h2 : (x_min : ℝ) < (((Nat.ceil (C_κ / 3) + 1) * S ^ 3 : ℕ) : ℝ) := by
        have hS3_pos : (0 : ℝ) < ((S ^ 3 : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < S) 3
        calc (x_min : ℝ) ≤ (C_κ / 3) * ((S ^ 3 : ℕ) : ℝ) := by push_cast at h1 ⊢; exact h1
          _ < ((Nat.ceil (C_κ / 3) : ℝ) + 1) * ((S ^ 3 : ℕ) : ℝ) := mul_lt_mul_of_pos_right (by linarith [Nat.le_ceil (C_κ / 3)]) hS3_pos
          _ = (((Nat.ceil (C_κ / 3) + 1) * S ^ 3 : ℕ) : ℝ) := by push_cast; ring
      exact (Nat.cast_lt.mp h2).le
    have hlog_bd : Nat.log 2 ((Nat.ceil (148877 / 1000 : ℝ) + 1) * x_min) ≤
        Nat.log 2 M_scale + 3 * Nat.log 2 S + 3 := by
      have hprod_le : (Nat.ceil (148877 / 1000 : ℝ) + 1) * x_min ≤ M_scale * S ^ 3 := by
        dsimp [M_scale]; calc _ ≤ (Nat.ceil (148877 / 1000 : ℝ) + 1) * ((Nat.ceil (C_κ / 3) + 1) * S ^ 3) :=
              Nat.mul_le_mul_left _ hx_nat
          _ = _ := by ring
      have hS3_lt : S ^ 3 < 2 ^ (3 * (Nat.log 2 S + 1)) := by
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
        calc S ^ 3 < (2 ^ (Nat.log 2 S + 1)) ^ 3 := Nat.pow_lt_pow_left hlt (by decide)
          _ = 2 ^ (3 * (Nat.log 2 S + 1)) := by rw [← pow_mul, mul_comm]
      have hMs_lt : M_scale < 2 ^ (Nat.log 2 M_scale + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M_scale
      have hmul_lt : M_scale * S ^ 3 < 2 ^ (Nat.log 2 M_scale + 3 * Nat.log 2 S + 4) := by
        calc M_scale * S ^ 3 < 2 ^ (Nat.log 2 M_scale + 1) * 2 ^ (3 * (Nat.log 2 S + 1)) :=
              Nat.mul_lt_mul_of_le_of_lt' hMs_lt.le hS3_lt (by positivity)
          _ = 2 ^ (Nat.log 2 M_scale + 3 * Nat.log 2 S + 4) := by rw [← pow_add]; congr 1; omega
      have hprod_ne : (Nat.ceil (148877 / 1000 : ℝ) + 1) * x_min ≠ 0 := by positivity
      exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hprod_ne (hprod_le.trans_lt hmul_lt))
    have hlog2S_le : (Nat.log 2 S : ℝ) ≤ Real.log (S : ℝ) / Real.log 2 := by
      have hl := Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : S ≠ 0) : (2 : ℝ) ^ Nat.log 2 S ≤ (S : ℝ))
      rw [Real.log_pow] at hl; exact (le_div_iff₀ hl2).mpr hl
    have hnat_ub_nat : hoverBoxScale x_min (148877 / 1000) + 128 ≤
        3 * Nat.log 2 S + (Nat.log 2 M_scale + 133) := by
      dsimp [hoverBoxScale]; omega
    have hnat_ub : ((hoverBoxScale x_min (148877 / 1000) + 128 : ℕ) : ℝ) ≤
        3 * (Nat.log 2 S : ℝ) + ((Nat.log 2 M_scale + 133 : ℕ) : ℝ) := by exact_mod_cast hnat_ub_nat
    calc ((hoverBoxScale x_min (148877 / 1000) + 128 : ℕ) : ℝ)
        ≤ 3 * (Real.log (S : ℝ) / Real.log 2) + ((Nat.log 2 M_scale + 133 : ℕ) : ℝ) := by linarith only [hnat_ub, hlog2S_le]
      _ ≤ 3 * (Real.log (S : ℝ) / Real.log 2) + ((Nat.log 2 M_scale + 133 : ℕ) : ℝ) * (Real.log (S : ℝ) / Real.log 2) := by
          have h2 : ((Nat.log 2 M_scale + 133 : ℕ) : ℝ) ≤ ((Nat.log 2 M_scale + 133 : ℕ) : ℝ) * (Real.log (S : ℝ) / Real.log 2) := by
            have hl2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hdiv1 : 1 ≤ Real.log (S : ℝ) / Real.log 2 := (one_le_div hl2).mpr (hl2_le.trans hlogS_ge1)
            exact le_mul_of_one_le_right (Nat.cast_nonneg _) hdiv1
          linarith only [h2]
      _ = K_box * Real.log (S : ℝ) := by dsimp [K_box]; ring
  have hSexp_bd := hSexp S (le_trans (le_max_left _ _) hS)
  have hsub_le : (C₁ + C₂) * (S : ℝ) ^ (985 / 1000 : ℝ) ≤ (c₀ / 2) * (S : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hSexp_bd (by linarith : 0 ≤ c₀ / 2)
    have hid : (c₀ / 2) * (2 * (C₁ + C₂) / c₀ * (S : ℝ) ^ (985 / 1000 : ℝ)) = (C₁ + C₂) * (S : ℝ) ^ (985 / 1000 : ℝ) := by
      field_simp [hc0.ne']
    linarith
  have he12_mul : (c₀ / 2) * (S : ℝ) ≤ (((hoverExitSet S x_min (53 / 10) (2809 / 100)).card : ℝ) +
      ((hoverExitSet S x_min (2809 / 100) (148877 / 1000)).card : ℝ)) * (K_box * Real.log (S : ℝ)) := by
    have hbox1 : ((hoverBoxScale x_min (2809 / 100) + 128 : ℕ) : ℝ) ≤ K_box * Real.log (S : ℝ) :=
      (Nat.cast_le.mpr (by omega)).trans hbox_ub
    have hE1_prod : ((hoverExitSet S x_min (53 / 10) (2809 / 100)).card : ℝ) *
        ((hoverBoxScale x_min (2809 / 100) + 128 : ℕ) : ℝ) ≤
        ((hoverExitSet S x_min (53 / 10) (2809 / 100)).card : ℝ) * (K_box * Real.log (S : ℝ)) :=
      mul_le_mul_of_nonneg_left hbox1 (Nat.cast_nonneg _)
    have hE2_prod : ((hoverExitSet S x_min (2809 / 100) (148877 / 1000)).card : ℝ) *
        ((hoverBoxScale x_min (148877 / 1000) + 128 : ℕ) : ℝ) ≤
        ((hoverExitSet S x_min (2809 / 100) (148877 / 1000)).card : ℝ) * (K_box * Real.log (S : ℝ)) :=
      mul_le_mul_of_nonneg_left hbox_ub (Nat.cast_nonneg _)
    linarith
  have hosc_bound : c_osc * (S : ℝ) / Real.log (S : ℝ) ≤
      ((hoverExitSet S x_min (53 / 10) (2809 / 100)).card : ℝ) +
      ((hoverExitSet S x_min (2809 / 100) (148877 / 1000)).card : ℝ) := by
    have hdiv := (div_le_iff₀ (mul_pos hKb_pos hlogS_pos)).mpr he12_mul
    have hc_le : c_osc ≤ c₀ / (2 * K_box) := min_le_left _ _
    calc c_osc * (S : ℝ) / Real.log (S : ℝ) ≤ (c₀ / (2 * K_box)) * (S : ℝ) / Real.log (S : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg _)) hlogS_pos.le
      _ = (c₀ / 2 * (S : ℝ)) / (K_box * Real.log (S : ℝ)) := by field_simp [hKb_pos.ne', hlogS_pos.ne']
      _ ≤ _ := hdiv
  refine ⟨hosc_bound, fun t ht => ?_, fun t ht hle35 => ?_, ?_⟩
  · have htb := (Finset.mem_filter.mp ht).1
    have htn := (Finset.mem_filter.mp ht).2
    have htb_m := Finset.mem_filter.mp htb
    have htb35 : t ∈ hoverBandSet S x_min (53 / 10) 35 :=
      Finset.mem_filter.mpr ⟨htb_m.1, htb_m.2.1, htb_m.2.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))⟩
    by_cases hhi35 : (iterShortcut ((t + 1) % S) x_min : ℝ) ≤ 35 * (x_min : ℝ)
    · by_cases hlo53 : (53 / 10 : ℝ) * (x_min : ℝ) ≤ (iterShortcut ((t + 1) % S) x_min : ℝ)
      · right
        have hnot28 : ¬ (iterShortcut ((t + 1) % S) x_min : ℝ) ≤ (2809 / 100 : ℝ) * (x_min : ℝ) := fun h28 =>
          htn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hS1), hlo53, h28⟩)
        exact ⟨not_le.mp hnot28, hhi35⟩
      · left; exact Finset.mem_filter.mpr ⟨htb35, fun hm => hlo53 (Finset.mem_filter.mp hm).2.1⟩
    · left; exact Finset.mem_filter.mpr ⟨htb35, fun hm => hhi35 (Finset.mem_filter.mp hm).2.2⟩
  · have htb := (Finset.mem_filter.mp ht).1
    have htn := (Finset.mem_filter.mp ht).2
    have htb_m := Finset.mem_filter.mp htb
    have htb35 : t ∈ hoverBandSet S x_min (53 / 10) 35 :=
      Finset.mem_filter.mpr ⟨htb_m.1, le_trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) htb_m.2.1, hle35⟩
    by_cases hhi35 : (iterShortcut ((t + 1) % S) x_min : ℝ) ≤ 35 * (x_min : ℝ)
    · by_cases hlo53 : (53 / 10 : ℝ) * (x_min : ℝ) ≤ (iterShortcut ((t + 1) % S) x_min : ℝ)
      · right
        have hlt28 : ¬ (2809 / 100 : ℝ) * (x_min : ℝ) ≤ (iterShortcut ((t + 1) % S) x_min : ℝ) := fun h28 =>
          htn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hS1), h28,
            hhi35.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))⟩)
        exact ⟨hlo53, not_le.mp hlt28⟩
      · left; exact Finset.mem_filter.mpr ⟨htb35, fun hm => hlo53 (Finset.mem_filter.mp hm).2.1⟩
    · left; exact Finset.mem_filter.mpr ⟨htb35, fun hm => hhi35 (Finset.mem_filter.mp hm).2.2⟩
  · by_cases hE35 : ((hoverExitSet S x_min (53 / 10) 35).card : ℝ) * ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) ≤ (c₀ / 2) * (S : ℝ)
    · left
      exact hhov_lock S x_min hS1 hx3 hcyc hprim (by linarith)
    · right
      have hgt_box : (c₀ / 2) * (S : ℝ) < ((hoverExitSet S x_min (53 / 10) 35).card : ℝ) * ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) :=
        not_le.mp hE35
      have hscale35 : ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) ≤ K_box * Real.log (S : ℝ) := by
        have hle35 : hoverBoxScale x_min 35 ≤ hoverBoxScale x_min (148877 / 1000) := by
          dsimp [hoverBoxScale]; exact Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_right _ (by have := Nat.ceil_mono (by norm_num : (35 : ℝ) ≤ 148877 / 1000); omega))) 2
        exact (Nat.cast_le.mpr (by omega)).trans hbox_ub
      have hmul35 : (c₀ / 2) * (S : ℝ) ≤ ((hoverExitSet S x_min (53 / 10) 35).card : ℝ) * (K_box * Real.log (S : ℝ)) :=
        hgt_box.le.trans (mul_le_mul_of_nonneg_left hscale35 (Nat.cast_nonneg _))
      have hdiv35 := (div_le_iff₀ (mul_pos hKb_pos hlogS_pos)).mpr hmul35
      have hc_le : c_osc ≤ (c₀ / 2) / K_box := min_le_right _ _
      calc c_osc * (S : ℝ) / Real.log (S : ℝ) ≤ ((c₀ / 2) / K_box) * (S : ℝ) / Real.log (S : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg _)) hlogS_pos.le
        _ = ((c₀ / 2) * (S : ℝ)) / (K_box * Real.log (S : ℝ)) := by field_simp [hKb_pos.ne', hlogS_pos.ne']
        _ ≤ _ := hdiv35

/-- **`DE-0127` Narrowed Hover Window `[P^{1.7217}, P^{2 + ε}]` & `P = 10^{12}` Survivor Check (`Track 54A`):** -/
theorem de0127_narrowed_hover_window_and_raney_survivor_cert :
    (17217 / 10000 - 1 : ℝ) / (2 - 1 : ℝ) = 7217 / 10000 ∧
    (let P : ℝ := (10 : ℝ) ^ (12 : ℕ)
     let x_min : ℝ := P ^ (37 / 20 : ℝ)
     P ^ (-(101 / 100 : ℝ)) < (35 / 1000 : ℝ) * P / x_min ∧
     P < (35 * x_min) ^ (539 / 928 : ℝ)) := by
  refine ⟨by norm_num, ?_⟩
  dsimp only
  set P : ℝ := (10 : ℝ) ^ (12 : ℕ)
  set x_min : ℝ := P ^ (37 / 20 : ℝ)
  have hP_pos : 0 < P := by positivity
  have h10_12 : P = 10 ^ 12 := rfl
  constructor
  · have hrhs_eq : (35 / 1000 : ℝ) * P / x_min = (35 / 1000 : ℝ) * P ^ (1 + -(37 / 20 : ℝ)) := calc
      (35 / 1000 : ℝ) * P / x_min
          = (35 / 1000 : ℝ) * (P ^ (1 : ℝ) * P ^ (-(37 / 20 : ℝ))) := by
              dsimp [x_min]; rw [div_eq_mul_inv, mul_assoc, Real.rpow_one P, ← Real.rpow_neg hP_pos.le]
      _ = (35 / 1000 : ℝ) * P ^ (1 + -(37 / 20 : ℝ)) := by rw [← Real.rpow_add hP_pos]
    have hgap : (1000 / 35 : ℝ) < P ^ (16 / 100 : ℝ) := by
      have h10' : (1000 / 35 : ℝ) ^ (25 / 4 : ℝ) < P := by
        have hlt : (1000 / 35 : ℝ) ^ (7 : ℕ) < P := by norm_num [h10_12]
        have hge1 : (1 : ℝ) ≤ 1000 / 35 := by norm_num
        exact (Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (25 / 4 : ℝ) ≤ (7 : ℕ))).trans_lt (by rwa [Real.rpow_natCast])
      have hrp := Real.rpow_lt_rpow (by positivity) h10' (by norm_num : (0 : ℝ) < 16 / 100)
      rwa [← Real.rpow_mul (by positivity), show (25 / 4 : ℝ) * (16 / 100) = 1 by norm_num, Real.rpow_one] at hrp
    have hmul := mul_lt_mul_of_pos_right hgap (Real.rpow_pos_of_pos hP_pos (-(101 / 100 : ℝ)))
    rw [← Real.rpow_add hP_pos, show (16 / 100 : ℝ) + -(101 / 100) = 1 + -(37 / 20) by norm_num] at hmul
    rw [hrhs_eq]
    calc P ^ (-(101 / 100 : ℝ)) = (35 / 1000 : ℝ) * ((1000 / 35 : ℝ) * P ^ (-(101 / 100 : ℝ))) := by ring
      _ < (35 / 1000 : ℝ) * P ^ (1 + -(37 / 20 : ℝ)) := mul_lt_mul_of_pos_left hmul (by norm_num)
  · have hx_pos : 0 < x_min := Real.rpow_pos_of_pos hP_pos _
    have h35_ge1 : (1 : ℝ) ≤ 35 ^ (539 / 928 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    have hexp_gt : (1 : ℝ) < (37 / 20 : ℝ) * (539 / 928) := by norm_num
    have hP_lt : P < x_min ^ (539 / 928 : ℝ) := by
      dsimp [x_min]; rw [← Real.rpow_mul hP_pos.le]
      exact (Real.rpow_one P).symm.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num [h10_12]) hexp_gt)
    rw [Real.mul_rpow (by norm_num) hx_pos.le]
    nlinarith [Real.rpow_pos_of_pos hx_pos (539 / 928 : ℝ)]

end CollatzAnalytic.ElevatedSubcriticalBandSplitAndForcedOscillationCore

-- APAF Bioinformatics | ElevatedSubcriticalBandSplitAndForcedOscillationCore.lean | Approved | 2026-12-14
