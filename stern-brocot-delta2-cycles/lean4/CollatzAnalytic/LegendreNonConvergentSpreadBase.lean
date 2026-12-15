/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore
import CollatzAnalytic.GrowingPolySpreadWeightLockAndLowValleyCollapseCore

/-!
# Legendre Non-Convergent Collapse & Quadratic `x_min` Cap (`Track 55A` Part 1)

Formalises the foundational estimates for Campaign 55 Track A (`DE-0127` Legendre non-convergent
slice collapse):

1. **`legendre_nonconvergent_log_linear_form_lower_bound`**: When `|log 2 / log 3 - m / P| ≥ 1 / (2 P^2)`,
   the linear form in logarithms satisfies `log 3 / (2 P) ≤ |P log 2 - m log 3|`.
2. **`shortcut_cycle_quadratic_xmin_cap`**: For any `3x + 1` shortcut cycle with minimum `x_min ≥ 1`
   on a non-convergent slice `(m, S)`, `x_min < (2 * log 2 / (3 * (log 3)^2)) * S^2 < 0.671884 * S^2`.
3. **`c1_syracuse_odd_cycle_quadratic_xmin_cap`**: Corresponding quadratic ceiling on primitive
   `3x + 1` odd-step Syracuse cycles.
4. **`parityVec_eq_imp_modEq` & `shortcut_orbit_bucket_inFixedStrip`**: Binary injectivity mod `2^k`
   and multiplicative bucket strip inclusion for `R`-spread shortcut orbits.
-/

namespace CollatzAnalytic.LegendreNonConvergentSpreadBase

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore
open CollatzAnalytic.GrowingPolySpreadWeightLockAndLowValleyCollapseCore
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase

/-! ## 1. Legendre Non-Convergent Lower Bound & Quadratic `x_min` Ceiling -/

/-- If `|log 2 / log 3 - m / P| ≥ 1 / (2 P^2)` with `1 ≤ P`, then `log 3 / (2 P) ≤ |P log 2 - m log 3|`. -/
theorem legendre_nonconvergent_log_linear_form_lower_bound {P m : ℕ} (hP : 1 ≤ P)
    (hnonconv : (1 : ℝ) / (2 * (P : ℝ) ^ 2) ≤ |Real.log 2 / Real.log 3 - (m : ℝ) / (P : ℝ)|) :
    Real.log 3 / (2 * (P : ℝ)) ≤ |(P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hl3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hPl3_pos : 0 < (P : ℝ) * Real.log 3 := mul_pos hP_pos hl3_pos
  have hfac : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 =
      ((P : ℝ) * Real.log 3) * (Real.log 2 / Real.log 3 - (m : ℝ) / (P : ℝ)) := by
    field_simp [hP_pos.ne', hl3_pos.ne']
  rw [hfac, abs_mul, abs_of_pos hPl3_pos]
  calc Real.log 3 / (2 * (P : ℝ))
      = ((P : ℝ) * Real.log 3) * (1 / (2 * (P : ℝ) ^ 2)) := by field_simp [hP_pos.ne', hl3_pos.ne']
    _ ≤ ((P : ℝ) * Real.log 3) * |Real.log 2 / Real.log 3 - (m : ℝ) / (P : ℝ)| :=
        mul_le_mul_of_nonneg_left hnonconv hPl3_pos.le

private lemma log_two_div_three_sq_lt :
    (2 : ℝ) * Real.log 2 / (3 * (Real.log 3) ^ 2) < (671884 / 1000000 : ℝ) := by
  have hl2_lt : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
  have hl3_gt : 109 / 100 < Real.log 3 := by
    have h := Real.log_three_gt_d9
    linarith
  have hnum : (2 : ℝ) * Real.log 2 < 14 / 10 := by linarith
  have hden : 3 * (109 / 100 : ℝ) ^ 2 < 3 * (Real.log 3) ^ 2 := by nlinarith
  calc (2 : ℝ) * Real.log 2 / (3 * (Real.log 3) ^ 2)
      < (14 / 10 : ℝ) / (3 * (109 / 100 : ℝ) ^ 2) :=
        div_lt_div₀ hnum hden.le (by positivity) (by positivity)
    _ < (671884 / 1000000 : ℝ) := by norm_num

private lemma quadratic_xmin_cap_of_log_sandwich {P m xmin : ℕ} (hP : 1 ≤ P) (hx : 1 ≤ xmin)
    (hdiff_pos : 0 < (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)
    (hlb : Real.log 3 / (2 * (P : ℝ)) ≤ (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)
    (hub : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (m : ℝ) / (3 * (xmin : ℝ))) :
    (xmin : ℝ) < (2 * Real.log 2 / (3 * (Real.log 3) ^ 2)) * (P : ℝ) ^ 2 ∧
    (xmin : ℝ) < (671884 / 1000000 : ℝ) * (P : ℝ) ^ 2 := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hx_pos : (0 : ℝ) < (xmin : ℝ) := by exact_mod_cast hx
  have hl3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hm_lt : (m : ℝ) < (Real.log 2 / Real.log 3) * (P : ℝ) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hl3_pos]
    linarith
  have hcomb : Real.log 3 / (2 * (P : ℝ)) ≤ (m : ℝ) / (3 * (xmin : ℝ)) := hlb.trans hub
  have hmul_step : 3 * (xmin : ℝ) * Real.log 3 ≤ 2 * (m : ℝ) * (P : ℝ) := by
    have := (div_le_div_iff₀ (by positivity : 0 < 2 * (P : ℝ))
      (by positivity : 0 < 3 * (xmin : ℝ))).mp hcomb
    linarith
  have h3x_lt : 3 * (xmin : ℝ) * Real.log 3 < 2 * (Real.log 2 / Real.log 3) * (P : ℝ) ^ 2 := by
    have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hm_lt (by norm_num : (0 : ℝ) < 2)) hP_pos
    nlinarith
  have h1 : (xmin : ℝ) < (2 * Real.log 2 / (3 * (Real.log 3) ^ 2)) * (P : ℝ) ^ 2 := by
    have hdiv := div_lt_div_of_pos_right h3x_lt (by positivity : 0 < 3 * Real.log 3)
    calc (xmin : ℝ) = (3 * (xmin : ℝ) * Real.log 3) / (3 * Real.log 3) := by
          field_simp [hl3_pos.ne']
      _ < (2 * (Real.log 2 / Real.log 3) * (P : ℝ) ^ 2) / (3 * Real.log 3) := hdiv
      _ = (2 * Real.log 2 / (3 * (Real.log 3) ^ 2)) * (P : ℝ) ^ 2 := by
          field_simp [hl3_pos.ne']
  have h2 : (xmin : ℝ) < (671884 / 1000000 : ℝ) * (P : ℝ) ^ 2 :=
    h1.trans (mul_lt_mul_of_pos_right log_two_div_three_sq_lt (sq_pos_of_pos hP_pos))
  exact ⟨h1, h2⟩

/-- Non-convergent quadratic minimum ceiling for any `3x + 1` shortcut cycle (`1 ≤ x_min`). -/
theorem shortcut_cycle_quadratic_xmin_cap {S x_min : ℕ} (hS : 1 ≤ S) (hx : 1 ≤ x_min)
    (hcyc : iterShortcut S x_min = x_min)
    (hmin : ∀ j : ℕ, x_min ≤ iterShortcut j x_min)
    (hnonconv : (1 : ℝ) / (2 * (S : ℝ) ^ 2) ≤
      |Real.log 2 / Real.log 3 - (shortcutOnes (parityVec S x_min) : ℝ) / (S : ℝ)|) :
    let m := shortcutOnes (parityVec S x_min)
    0 < (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ∧
    (x_min : ℝ) < (2 * Real.log 2 / (3 * (Real.log 3) ^ 2)) * (S : ℝ) ^ 2 ∧
    (x_min : ℝ) < (671884 / 1000000 : ℝ) * (S : ℝ) ^ 2 := by
  dsimp only
  set m := shortcutOnes (parityVec S x_min)
  have hx_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx
  have hdioph := parityVec_shortcut_diophantine S x_min
  rw [hcyc] at hdioph
  have h2S_gt_3m : 3 ^ m < 2 ^ S := by
    have h3mx_le : 3 ^ m * x_min ≤ 2 ^ S * x_min := by linarith
    have h3m_le : 3 ^ m ≤ 2 ^ S := Nat.le_of_mul_le_mul_right h3mx_le (by omega)
    have hne : 3 ^ m ≠ 2 ^ S := by
      intro heq
      have hd1 : 3 ∣ 1 := by
        have hcop : Nat.Coprime 3 (2 ^ S) := Nat.Coprime.pow_right S (by decide)
        rw [← hcop.gcd_eq_one]
        refine Nat.dvd_gcd (dvd_refl 3) ?_
        rw [← heq]
        by_cases hm0 : m = 0
        · rw [hm0, pow_zero] at heq
          have h2S_ge : 2 ≤ 2 ^ S := calc
            2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
          omega
        · exact dvd_pow_self 3 hm0
      omega
    omega
  have hdiff_pos : 0 < (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
    have hl := Real.log_lt_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ m)
      (by exact_mod_cast h2S_gt_3m : (3 : ℝ) ^ m < (2 : ℝ) ^ S)
    rw [Real.log_pow, Real.log_pow] at hl
    linarith
  have hprod := pow_two_iterShortcut_le_prod x_min hx S x_min (fun j _ => hmin j)
  rw [hcyc] at hprod
  have hratio_le : (2 : ℝ) ^ S / (3 : ℝ) ^ m ≤ (1 + 1 / (3 * (x_min : ℝ))) ^ m := by
    rw [div_le_iff₀ (by positivity)]
    have hprod2 : (2 : ℝ) ^ S * (x_min : ℝ) ≤
        ((3 : ℝ) ^ m * (1 + 1 / (3 * (x_min : ℝ))) ^ m) * (x_min : ℝ) := by
      simpa [m] using hprod
    exact le_of_mul_le_mul_right (by linarith [hprod2]) hx_pos
  have hlog_le : (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (m : ℝ) / (3 * (x_min : ℝ)) := by
    have hl := Real.log_le_log (by positivity) hratio_le
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hl
    have hlog1p : Real.log (1 + 1 / (3 * (x_min : ℝ))) ≤ 1 / (3 * (x_min : ℝ)) := by
      simpa [add_sub_cancel_left] using
        Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * (x_min : ℝ)))
    calc (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
        ≤ (m : ℝ) * Real.log (1 + 1 / (3 * (x_min : ℝ))) := by linarith
      _ ≤ (m : ℝ) * (1 / (3 * (x_min : ℝ))) := mul_le_mul_of_nonneg_left hlog1p (Nat.cast_nonneg m)
      _ = (m : ℝ) / (3 * (x_min : ℝ)) := by ring
  have hlb := legendre_nonconvergent_log_linear_form_lower_bound hS hnonconv
  rw [abs_of_pos hdiff_pos] at hlb
  have hcap := quadratic_xmin_cap_of_log_sandwich hS hx hdiff_pos hlb hlog_le
  exact ⟨hdiff_pos, hcap.1, hcap.2⟩

/-- Sharp two-log defect upper bound `P * log 2 - m * log 3 ≤ m / (3 * x_min)` for primitive
`3x + 1` odd-step Syracuse cycles. -/
theorem c1_odd_step_log_upper_bound {m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (hgt : ∀ t : Fin m, 1 < x t)
    (v_min : Fin m) (hv_min : ∀ t : Fin m, x v_min ≤ x t) :
    let P := ∑ t : Fin m, a t
    0 < (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ∧
    (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (m : ℝ) / (3 * (x v_min : ℝ)) := by
  dsimp only
  set P := ∑ t : Fin m, a t
  have hm : 1 ≤ m := hp.2.2.2.1
  have hstep_pos : ∀ t : Fin m, (0 : ℝ) < (x t : ℝ) := fun t => by
    have := hgt t
    positivity
  have hprod_step : ∏ t : Fin m, (2 : ℝ) ^ (a t) * (x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩ : ℝ) =
      ∏ t : Fin m, (3 * (x t : ℝ) + 1) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    exact_mod_cast hp.2.2.2.2.2.2 t
  have hshift : ∏ t : Fin m, (x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩ : ℝ) = ∏ t : Fin m, (x t : ℝ) := by
    refine Finset.prod_bij (fun t _ => ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro u _ v _ huv
      have hu := u.2; have hv := v.2
      have hval : (u.1 + 1) % m = (v.1 + 1) % m := congrArg Fin.val huv
      exact Fin.ext (by
        by_cases hu1 : u.1 + 1 < m <;> by_cases hv1 : v.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt hv1] at hval; omega
        · have : v.1 + 1 = m := by omega
          rw [Nat.mod_eq_of_lt hu1, this, Nat.mod_self] at hval; omega
        · have : u.1 + 1 = m := by omega
          rw [this, Nat.mod_self, Nat.mod_eq_of_lt hv1] at hval; omega
        · omega)
    · intro w _
      refine ⟨⟨(w.1 + m - 1) % m, Nat.mod_lt _ hm⟩, Finset.mem_univ _, Fin.ext ?_⟩
      have hw := w.2
      change ((w.1 + m - 1) % m + 1) % m = w.1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show w.1 + m - 1 + 1 = w.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hw]
  have hpx_pos : 0 < ∏ t : Fin m, (x t : ℝ) := Finset.prod_pos fun t _ => hstep_pos t
  have hrhs : ∏ t : Fin m, (3 * (x t : ℝ) + 1) =
      (3 : ℝ) ^ m * (∏ t : Fin m, (x t : ℝ)) * (∏ t : Fin m, (1 + 1 / (3 * (x t : ℝ)))) := by
    have hrew : ∀ t : Fin m, 3 * (x t : ℝ) + 1 = ((3 : ℝ) * (x t : ℝ)) * (1 + 1 / (3 * (x t : ℝ))) := by
      intro t
      have hxne := (hstep_pos t).ne'
      field_simp [hxne]
    rw [Finset.prod_congr rfl fun t _ => hrew t, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_fin]
  have hratio_eq : (2 : ℝ) ^ P / (3 : ℝ) ^ m = ∏ t : Fin m, (1 + 1 / (3 * (x t : ℝ))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hshift] at hprod_step
    change (2 : ℝ) ^ P * ∏ t : Fin m, (x t : ℝ) = _ at hprod_step
    rw [hrhs] at hprod_step
    have hcancel : (2 : ℝ) ^ P = (3 : ℝ) ^ m * ∏ t : Fin m, (1 + 1 / (3 * (x t : ℝ))) := by
      have hm_mul : (2 : ℝ) ^ P * (∏ t : Fin m, (x t : ℝ)) =
          ((3 : ℝ) ^ m * ∏ t : Fin m, (1 + 1 / (3 * (x t : ℝ)))) * (∏ t : Fin m, (x t : ℝ)) := by
        linarith [hprod_step]
      exact mul_right_cancel₀ hpx_pos.ne' hm_mul
    rw [div_eq_iff (by positivity), mul_comm]
    exact hcancel
  have hlog_eq : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 =
      ∑ t : Fin m, Real.log (1 + 1 / (3 * (x t : ℝ))) := by
    have hl := congrArg Real.log hratio_eq
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_prod fun t _ => ne_of_gt (by have := hstep_pos t; positivity)] at hl
    exact hl
  have hdiff_pos : 0 < (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
    rw [hlog_eq]
    refine Finset.sum_pos (fun t _ => Real.log_pos ?_) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have := hstep_pos t
    linarith [div_pos zero_lt_one (by positivity : 0 < 3 * (x t : ℝ))]
  have hlog_le : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (m : ℝ) / (3 * (x v_min : ℝ)) := by
    rw [hlog_eq]
    calc ∑ t : Fin m, Real.log (1 + 1 / (3 * (x t : ℝ)))
        ≤ ∑ t : Fin m, 1 / (3 * (x t : ℝ)) := by
            refine Finset.sum_le_sum fun t _ => ?_
            simpa [add_sub_cancel_left] using
              Real.log_le_sub_one_of_pos (by have := hstep_pos t; positivity : 0 < 1 + 1 / (3 * (x t : ℝ)))
      _ ≤ ∑ _t : Fin m, 1 / (3 * (x v_min : ℝ)) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hle : (x v_min : ℝ) ≤ (x t : ℝ) := by exact_mod_cast hv_min t
            exact div_le_div_of_nonneg_left zero_le_one (mul_pos (by norm_num) (hstep_pos v_min)) (by linarith)
      _ = (m : ℝ) / (3 * (x v_min : ℝ)) := by simp [div_eq_mul_inv]
  exact ⟨hdiff_pos, hlog_le⟩

/-- Non-convergent quadratic minimum ceiling for primitive odd-step `3x + 1` Syracuse cycles. -/
theorem c1_syracuse_odd_cycle_quadratic_xmin_cap {m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (hgt : ∀ t : Fin m, 1 < x t)
    (v_min : Fin m) (hv_min : ∀ t : Fin m, x v_min ≤ x t)
    (hnonconv : (1 : ℝ) / (2 * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ 2) ≤
      |Real.log 2 / Real.log 3 - (m : ℝ) / ((∑ t : Fin m, a t : ℕ) : ℝ)|) :
    let P := ∑ t : Fin m, a t
    0 < (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ∧
    (x v_min : ℝ) < (2 * Real.log 2 / (3 * (Real.log 3) ^ 2)) * (P : ℝ) ^ 2 ∧
    (x v_min : ℝ) < (671884 / 1000000 : ℝ) * (P : ℝ) ^ 2 := by
  dsimp only
  set P := ∑ t : Fin m, a t
  have hm : 1 ≤ m := hp.2.2.2.1
  have hm_le_P : m ≤ P := calc
    m = ∑ _t : Fin m, 1 := by simp
    _ ≤ P := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1
  have hP : 1 ≤ P := le_trans hm hm_le_P
  have hxmin_pos : 1 ≤ x v_min := by have := hgt v_min; omega
  obtain ⟨hdiff_pos, hlog_le⟩ := c1_odd_step_log_upper_bound x a hp hgt v_min hv_min
  have hlb := legendre_nonconvergent_log_linear_form_lower_bound hP hnonconv
  rw [abs_of_pos hdiff_pos] at hlb
  have hcap := quadratic_xmin_cap_of_log_sandwich hP hxmin_pos hdiff_pos hlb hlog_le
  exact ⟨hdiff_pos, hcap.1, hcap.2⟩

/-! ## 2. Parity-Word `2^k`-Congruence & Bucketed Strip Inclusion -/

/-- Equal length-`k` `parityVec` prefixes force congruence modulo `2 ^ k`. -/
theorem parityVec_eq_imp_modEq : ∀ (k a b : ℕ), parityVec k a = parityVec k b → a ≡ b [MOD 2 ^ k] := by
  intro k
  induction k with
  | zero => intro a b _; rw [pow_zero]; exact Nat.modEq_one
  | succ k ih =>
    intro a b heq
    have hcons : (a % 2 == 1) :: parityVec k (shortcutStep a) =
        (b % 2 == 1) :: parityVec k (shortcutStep b) := heq
    have hhead : (a % 2 == 1) = (b % 2 == 1) := (List.cons.inj hcons).1
    have htail : parityVec k (shortcutStep a) = parityVec k (shortcutStep b) := (List.cons.inj hcons).2
    have hmod_step : shortcutStep a ≡ shortcutStep b [MOD 2 ^ k] := ih _ _ htail
    have hmod2 : a % 2 = b % 2 := by
      by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp_all
    have h2_step : 2 * shortcutStep a ≡ 2 * shortcutStep b [MOD 2 ^ (k + 1)] := by
      rw [Nat.ModEq, pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod_step]
    by_cases ha0 : a % 2 = 0
    · have hb0 : b % 2 = 0 := by omega
      have h1 : 2 * shortcutStep a = a := by unfold shortcutStep; simp only [ha0, ↓reduceIte]; omega
      have h2 : 2 * shortcutStep b = b := by unfold shortcutStep; simp only [hb0, ↓reduceIte]; omega
      simpa [h1, h2] using h2_step
    · have hb0 : b % 2 ≠ 0 := by omega
      have h1 : 2 * shortcutStep a = 3 * a + 1 := by unfold shortcutStep; simp only [ha0, ↓reduceIte]; omega
      have h2 : 2 * shortcutStep b = 3 * b + 1 := by unfold shortcutStep; simp only [hb0, ↓reduceIte]; omega
      rw [h1, h2] at h2_step
      have hcop : Nat.Coprime (2 ^ (k + 1)) 3 := Nat.Coprime.pow_left (k + 1) (by decide)
      rcases Nat.le_total a b with hab | hba
      · have hd1 : 2 ^ (k + 1) ∣ (3 * b + 1) - (3 * a + 1) :=
          (Nat.modEq_iff_dvd' (by omega)).mp h2_step
        have hd3 : 2 ^ (k + 1) ∣ 3 * (b - a) := by convert hd1 using 1; omega
        exact (Nat.modEq_iff_dvd' hab).mpr (hcop.dvd_of_dvd_mul_left hd3)
      · have hd1 : 2 ^ (k + 1) ∣ (3 * a + 1) - (3 * b + 1) :=
          (Nat.modEq_iff_dvd' (by omega)).mp h2_step.symm
        have hd3 : 2 ^ (k + 1) ∣ 3 * (a - b) := by convert hd1 using 1; omega
        exact ((Nat.modEq_iff_dvd' hba).mpr (hcop.dvd_of_dvd_mul_left hd3)).symm

/-- Prefix ones count of `fin k => wordAt (parityVec k y₀) i.1` matches `shortcutOnes (parityVec t y₀)`. -/
lemma finOnesPrefix_wordAt_parityVec_eq_shortcutOnes :
    ∀ (k t y₀ : ℕ), t ≤ k →
      finOnesPrefix t (fun i : Fin k => wordAt (parityVec k y₀) i.1) = shortcutOnes (parityVec t y₀) := by
  intro k
  induction k with
  | zero =>
    intro t y₀ ht
    have ht0 : t = 0 := by omega
    subst ht0
    unfold finOnesPrefix
    simp [parityVec, shortcutOnes]
  | succ k ih =>
    intro t y₀ ht
    cases t with
    | zero =>
      unfold finOnesPrefix
      simp [parityVec, shortcutOnes]
    | succ t =>
      rw [finOnesPrefix_succ_tail]
      have h0 : wordAt (parityVec (k + 1) y₀) 0 = (y₀ % 2 == 1) := by
        simpa [iterShortcut] using wordAt_parityVec (k + 1) y₀ 0 (Nat.succ_pos k)
      have htail_fun : (fun i : Fin k => wordAt (parityVec (k + 1) y₀) i.succ.1) =
          (fun i : Fin k => wordAt (parityVec k (shortcutStep y₀)) i.1) := by
        funext i
        rw [wordAt_parityVec (k + 1) y₀ i.succ.1 (Nat.succ_lt_succ i.2),
          wordAt_parityVec k (shortcutStep y₀) i.1 i.2]
        rfl
      rw [show (0 : Fin (k + 1)).1 = 0 from rfl, h0, htail_fun, ih t (shortcutStep y₀) (by omega)]
      by_cases hy : y₀ % 2 = 1
      · simp [parityVec, shortcutOnes, hy]
      · simp [parityVec, shortcutOnes, show (y₀ % 2 == 1) = false by simp; omega]

/-- Multiplicative bucket strip inclusion for any `y₀` whose shortcut orbit stays in `[x_min, R * x_min]`. -/
theorem shortcut_orbit_bucket_inFixedStrip {x_min y₀ k b : ℕ} {R : ℝ}
    (hx : 1 ≤ x_min) (hR : 1 ≤ R)
    (horbit : ∀ j ≤ k, (x_min : ℝ) ≤ (iterShortcut j y₀ : ℝ) ∧ (iterShortcut j y₀ : ℝ) ≤ R * (x_min : ℝ))
    (hb_lo : (1001 / 1000 : ℝ) ^ b * (x_min : ℝ) ≤ (y₀ : ℝ))
    (hb_hi : (y₀ : ℝ) ≤ (1001 / 1000 : ℝ) ^ (b + 1) * (x_min : ℝ)) :
    let a_base : ℝ := -(((b + 1 : ℕ) : ℝ) * Real.log (1001 / 1000) +
      (k : ℝ) / (3 * (x_min : ℝ))) / Real.log 3
    let W_strip : ℝ := (Real.log R + Real.log (1001 / 1000) +
      (k : ℝ) / (3 * (x_min : ℝ))) / Real.log 3
    inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip k
      (fun i : Fin k => wordAt (parityVec k y₀) i.1) := by
  intro a_base W_strip t ht
  rw [finOnesPrefix_wordAt_parityVec_eq_shortcutOnes k t y₀ ht]
  set a := shortcutOnes (parityVec t y₀)
  have hx_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx
  have hl3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have h1001_pos : (0 : ℝ) < (1001 / 1000 : ℝ) := by norm_num
  have h1001_gt1 : (1 : ℝ) ≤ (1001 / 1000 : ℝ) := by norm_num
  have hy₀_pos : (0 : ℝ) < (y₀ : ℝ) := by
    have := (horbit 0 (Nat.zero_le k)).1
    simpa [iterShortcut] using hx_pos.trans_le this
  have hdioph := parityVec_shortcut_diophantine t y₀
  have hupper_nat : (3 : ℝ) ^ a * (y₀ : ℝ) ≤ (2 : ℝ) ^ t * (iterShortcut t y₀ : ℝ) := by
    exact_mod_cast (by linarith [hdioph] : 3 ^ a * y₀ ≤ 2 ^ t * iterShortcut t y₀)
  have hupper_band : (3 : ℝ) ^ a * ((1001 / 1000 : ℝ) ^ b * (x_min : ℝ)) ≤
      (2 : ℝ) ^ t * (R * (x_min : ℝ)) := by
    calc (3 : ℝ) ^ a * ((1001 / 1000 : ℝ) ^ b * (x_min : ℝ))
        ≤ (3 : ℝ) ^ a * (y₀ : ℝ) := mul_le_mul_of_nonneg_left hb_lo (by positivity)
      _ ≤ (2 : ℝ) ^ t * (iterShortcut t y₀ : ℝ) := hupper_nat
      _ ≤ (2 : ℝ) ^ t * (R * (x_min : ℝ)) := mul_le_mul_of_nonneg_left (horbit t ht).2 (by positivity)
  have hratio_up : (3 : ℝ) ^ a / (2 : ℝ) ^ t ≤ R / (1001 / 1000 : ℝ) ^ b := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : ((3 : ℝ) ^ a * (1001 / 1000 : ℝ) ^ b) * (x_min : ℝ) ≤ (R * (2 : ℝ) ^ t) * (x_min : ℝ) := by
      linarith [hupper_band]
    exact le_of_mul_le_mul_right hmul hx_pos
  have ha_ub : (a : ℝ) - (t : ℝ) * (Real.log 2 / Real.log 3) ≤
      (Real.log R - (b : ℝ) * Real.log (1001 / 1000)) / Real.log 3 := by
    have hl := Real.log_le_log (by positivity) hratio_up
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by linarith) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hl
    rw [le_div_iff₀ hl3_pos]
    calc ((a : ℝ) - (t : ℝ) * (Real.log 2 / Real.log 3)) * Real.log 3
        = (a : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2 := by field_simp [hl3_pos.ne']
      _ ≤ Real.log R - (b : ℝ) * Real.log (1001 / 1000) := hl
  have hlower_prod := pow_two_iterShortcut_le_prod x_min hx t y₀ (fun j hj => by
    exact_mod_cast (horbit j (by omega)).1)
  have hlower_band : (2 : ℝ) ^ t * (x_min : ℝ) ≤
      (3 : ℝ) ^ a * (1 + 1 / (3 * (x_min : ℝ))) ^ a * ((1001 / 1000 : ℝ) ^ (b + 1) * (x_min : ℝ)) := by
    calc (2 : ℝ) ^ t * (x_min : ℝ)
        ≤ (2 : ℝ) ^ t * (iterShortcut t y₀ : ℝ) := mul_le_mul_of_nonneg_left (horbit t ht).1 (by positivity)
      _ ≤ (3 : ℝ) ^ a * (1 + 1 / (3 * (x_min : ℝ))) ^ a * (y₀ : ℝ) := hlower_prod
      _ ≤ (3 : ℝ) ^ a * (1 + 1 / (3 * (x_min : ℝ))) ^ a * ((1001 / 1000 : ℝ) ^ (b + 1) * (x_min : ℝ)) :=
          mul_le_mul_of_nonneg_left hb_hi (by positivity)
  have hratio_lo : (2 : ℝ) ^ t / (3 : ℝ) ^ a ≤
      (1 + 1 / (3 * (x_min : ℝ))) ^ a * (1001 / 1000 : ℝ) ^ (b + 1) := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : (2 : ℝ) ^ t * (x_min : ℝ) ≤
        ((1 + 1 / (3 * (x_min : ℝ))) ^ a * (1001 / 1000 : ℝ) ^ (b + 1) * (3 : ℝ) ^ a) * (x_min : ℝ) := by
      linarith [hlower_band]
    exact le_of_mul_le_mul_right hmul hx_pos
  have ha_le_t : a ≤ t := by
    change shortcutOnes (parityVec t y₀) ≤ t
    simpa [parityVec_length] using shortcutOnes_le_length (parityVec t y₀)
  have ha_le_k : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans ha_le_t ht)
  have ha_lb : -(((b + 1 : ℕ) : ℝ) * Real.log (1001 / 1000) +
      (k : ℝ) / (3 * (x_min : ℝ))) / Real.log 3 ≤
      (a : ℝ) - (t : ℝ) * (Real.log 2 / Real.log 3) := by
    have hl := Real.log_le_log (by positivity) hratio_lo
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl
    have hlog1p : Real.log (1 + 1 / (3 * (x_min : ℝ))) ≤ 1 / (3 * (x_min : ℝ)) := by
      simpa [add_sub_cancel_left] using
        Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * (x_min : ℝ)))
    have ha_err : (a : ℝ) * Real.log (1 + 1 / (3 * (x_min : ℝ))) ≤ (k : ℝ) / (3 * (x_min : ℝ)) := by
      calc (a : ℝ) * Real.log (1 + 1 / (3 * (x_min : ℝ)))
          ≤ (a : ℝ) * (1 / (3 * (x_min : ℝ))) := mul_le_mul_of_nonneg_left hlog1p (Nat.cast_nonneg a)
        _ ≤ (k : ℝ) * (1 / (3 * (x_min : ℝ))) := mul_le_mul_of_nonneg_right ha_le_k (by positivity)
        _ = (k : ℝ) / (3 * (x_min : ℝ)) := by ring
    rw [div_le_iff₀ hl3_pos]
    have hl_neg : -(((b + 1 : ℕ) : ℝ) * Real.log (1001 / 1000) + (k : ℝ) / (3 * (x_min : ℝ))) ≤
        (a : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2 := by
      linarith
    calc -(((b + 1 : ℕ) : ℝ) * Real.log (1001 / 1000) + (k : ℝ) / (3 * (x_min : ℝ)))
        ≤ (a : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2 := hl_neg
      _ = ((a : ℝ) - (t : ℝ) * (Real.log 2 / Real.log 3)) * Real.log 3 := by
          field_simp [hl3_pos.ne']
  have hab_nn : a_base + W_strip ≥ (Real.log R - (b : ℝ) * Real.log (1001 / 1000)) / Real.log 3 := by
    have hsum : -(((b + 1 : ℕ) : ℝ) * Real.log (1001 / 1000) + (k : ℝ) / (3 * (x_min : ℝ))) +
        (Real.log R + Real.log (1001 / 1000) + (k : ℝ) / (3 * (x_min : ℝ))) =
        Real.log R - (b : ℝ) * Real.log (1001 / 1000) := by
      push_cast; ring
    dsimp [a_base, W_strip]
    rw [← add_div, hsum]
  exact ⟨ha_lb, ha_ub.trans hab_nn⟩

end CollatzAnalytic.LegendreNonConvergentSpreadBase

-- APAF Bioinformatics | LegendreNonConvergentSpreadBase.lean | Approved | 2026-12-15
