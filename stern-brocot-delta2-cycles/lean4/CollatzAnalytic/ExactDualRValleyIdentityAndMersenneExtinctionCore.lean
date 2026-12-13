/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.UniversalRCircuitCascadeAndLogValleyGrowthCore

/-!
# Exact Dual Simons–de Weger `r`-Valley Identity, Two-Sided Pinch, & All-`r` Mersenne Extinction (`Track 41C`)

Formalises Track 41C on top of `UniversalRCircuitCascadeAndLogValleyGrowthCore`:

1. **`exact_valley_two_adic_factorisation_and_peak_coupling`:**
   On every scale-matched primitive affine `3x + c` cycle (`∀ t, c < x t`), every local valley
   `v ∈ cycleValleys hm a` satisfies exact `2`-adic valuation `padicValNat 2 (x v + c) = h v`,
   `∏_{v ∈ V} (x v + c) = 2^m * ∏_{v ∈ V} u v ≥ 2^m`, `m ≤ r * log₂(x_max_val + c)`, and exact
   peak-valley coupling `2^(d v) * x (nextV v) + c = 3^(h v) * u v`.
2. **`exact_dual_r_valley_product_and_two_sided_pinch`:**
   Proves BOTH the primal and dual Simons–de Weger master product identities
   `2^P / 3^m = ∏ (1 + c*(1 - (2/3)^(h v)) / x v) = ∏ (1 + c*(2^(d v) - 1) / (3^(h v) * u v))`,
   the universal two-sided harmonic pinch `(c/4) * ∑ 1 / x v < δ < c * ∑ 1 / x v`, and the
   two-sided global minimum bracket `c / (4 * δ) < x v_min < c * r / δ`.
3. **`collatz_all_r_pure_mersenne_valley_extinction_and_f1_contrast`:**
   Uses exact `mod 4` + `2`-adic LTE (`padicValNat 2 (3^h - 1)`) to prove unconditionally for
   EVERY `r ≥ 1` (zero Baker/Wu needed) that no scale-matched primitive Collatz (`c = 1`) cycle
   has `u v = 1` at all valleys (`∃ v ∈ V, 3 ≤ u v`), contrasted with `Foil F1` (`3x - 1`, `[5, 7]`).
-/

namespace CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.ModSixHarmonicLogSteinerAndRisingExcursionCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore
open CollatzAnalytic.UniversalRCircuitCascadeAndLogValleyGrowthCore

/-! ## 1. Exact `2`-Adic Valley Factorisation & Peak Coupling -/

lemma edrv_padicValNat_two_pow_mul {u : ℕ} (_hu : 1 ≤ u) (huodd : u % 2 = 1) (h : ℕ) :
    padicValNat 2 (2 ^ h * u) = h := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hne : 2 ^ h * u ≠ 0 := Nat.mul_ne_zero (pow_ne_zero h (by decide)) (by omega)
  have hge : h ≤ padicValNat 2 (2 ^ h * u) := by
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le hne).mp ⟨u, rfl⟩
  have hlt : ¬ (h + 1 ≤ padicValNat 2 (2 ^ h * u)) := by
    intro hle
    rw [Nat.padicValNat_def] at hle
    rcases (multiplicity_dvd_iff_le hne).mpr hle with ⟨k, hk⟩
    rw [pow_succ, mul_assoc] at hk
    have hmul := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) h) hk
    omega
  omega

/-- **Exact `2`-Adic Valley Factorisation, `2^m` Product, & Peak Coupling (`Track 41C`):** -/
theorem exact_valley_two_adic_factorisation_and_peak_coupling {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let r := V.card
    let P := ∑ t : Fin m, a t
    ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
      Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
      V.Nonempty ∧
      (∑ v ∈ V, h v = m) ∧
      (∑ v ∈ V, (h v + d v) = P) ∧
      (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
        padicValNat 2 (x v + c) = h v ∧
        x v + c = 2 ^ h v * u v ∧
        2 ^ d v * x (nextV v) + c = 3 ^ h v * u v ∧
        2 ^ (h v + d v) * x (nextV v) + c * 2 ^ h v = 3 ^ h v * (x v + c)) ∧
      (∏ v ∈ V, (x v + c) = 2 ^ m * ∏ v ∈ V, u v) ∧
      (2 ^ m ≤ ∏ v ∈ V, (x v + c)) ∧
      (∃ v_max ∈ V, (∀ v ∈ V, x v ≤ x v_max) ∧
        (m : ℝ) ≤ (r : ℝ) * Real.logb 2 ((x v_max + c : ℕ) : ℝ)) := by
  intro hm V r P
  rcases primitive_r_valley_exact_product_identity_and_two_pow_m_floor x a hp hgt with
    ⟨h, d, u, nextV, hbij, hsum_h, hsum_hd, hv_spec, h2m_floor, _, _, _⟩
  rcases Finset.exists_min_image Finset.univ x ⟨⟨0, hm⟩, Finset.mem_univ _⟩ with ⟨v_min, _, hvmin⟩
  have hneV : V.Nonempty := ⟨v_min, min_elem_mem_cycleValleys x a hp hgt v_min (fun t => hvmin t (Finset.mem_univ _))⟩
  have hv_all : ∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      padicValNat 2 (x v + c) = h v ∧
      x v + c = 2 ^ h v * u v ∧
      2 ^ d v * x (nextV v) + c = 3 ^ h v * u v ∧
      2 ^ (h v + d v) * x (nextV v) + c * 2 ^ h v = 3 ^ h v * (x v + c) := by
    intro v hv
    have hs := hv_spec v hv
    have hv2 : padicValNat 2 (x v + c) = h v := by
      rw [hs.2.2.2.2.1]; exact edrv_padicValNat_two_pow_mul hs.2.2.1 hs.2.2.2.1 (h v)
    have hlin : 2 ^ (h v + d v) * x (nextV v) + c * 2 ^ h v = 3 ^ h v * (x v + c) := calc
      2 ^ (h v + d v) * x (nextV v) + c * 2 ^ h v
          = 2 ^ h v * (2 ^ d v * x (nextV v) + c) := by rw [pow_add]; ring
      _ = 2 ^ h v * (3 ^ h v * u v) := by rw [hs.2.2.2.2.2.1]
      _ = 3 ^ h v * (2 ^ h v * u v) := by ring
      _ = 3 ^ h v * (x v + c) := by rw [← hs.2.2.2.2.1]
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hv2, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hlin⟩
  have hprod_eq : ∏ v ∈ V, (x v + c) = 2 ^ m * ∏ v ∈ V, u v := calc
    ∏ v ∈ V, (x v + c) = ∏ v ∈ V, (2 ^ h v * u v) := Finset.prod_congr rfl fun v hv => (hv_all v hv).2.2.2.2.2.1
    _ = (∏ v ∈ V, 2 ^ h v) * ∏ v ∈ V, u v := Finset.prod_mul_distrib
    _ = 2 ^ (∑ v ∈ V, h v) * ∏ v ∈ V, u v := by rw [Finset.prod_pow_eq_pow_sum]
    _ = 2 ^ m * ∏ v ∈ V, u v := by rw [hsum_h]
  rcases Finset.exists_max_image V x hneV with ⟨v_max, hvmax_mem, hvmax⟩
  have hprod_le : ∏ v ∈ V, (x v + c) ≤ (x v_max + c) ^ r := calc
    ∏ v ∈ V, (x v + c) ≤ ∏ _v ∈ V, (x v_max + c) :=
        Finset.prod_le_prod fun v hv => Nat.add_le_add_right (hvmax v hv) c
    _ = (x v_max + c) ^ r := by rw [Finset.prod_const]
  have hm_le_pow : 2 ^ m ≤ (x v_max + c) ^ r := h2m_floor.trans hprod_le
  have hm_logb : (m : ℝ) ≤ (r : ℝ) * Real.logb 2 ((x v_max + c : ℕ) : ℝ) := by
    have hm_le_R : (2 : ℝ) ^ m ≤ ((x v_max + c : ℕ) : ℝ) ^ r := by exact_mod_cast hm_le_pow
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m) hm_le_R
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, mul_div_assoc', le_div_iff₀ hlog2_pos]
    linarith only [hlog]
  exact ⟨h, d, u, nextV, hbij, hneV, hsum_h, hsum_hd, hv_all, hprod_eq, h2m_floor,
    ⟨v_max, hvmax_mem, hvmax, hm_logb⟩⟩

/-! ## 2. Dual Simons–de Weger Product Identity & Universal Two-Sided Pinch -/

lemma edrv_log_one_add_ge_div {y : ℝ} (hy : 0 ≤ y) :
    y / (1 + y) ≤ Real.log (1 + y) := by
  have h1y : 0 < 1 + y := by linarith
  have hexp : 1 / (1 + y) ≤ Real.exp (-(y / (1 + y))) := by
    have h1 := Real.add_one_le_exp (-(y / (1 + y)))
    have heq : -(y / (1 + y)) + 1 = 1 / (1 + y) := by field_simp [h1y.ne']; ring
    linarith only [h1, heq]
  have hrec : Real.exp (y / (1 + y)) ≤ 1 + y := by
    rw [Real.exp_neg] at hexp
    have hexp2 : Real.exp (y / (1 + y)) ≤ (1 / (1 + y))⁻¹ := by
      have h := inv_anti₀ (div_pos one_pos h1y) hexp
      simpa only [inv_inv] using h
    calc Real.exp (y / (1 + y)) ≤ (1 / (1 + y))⁻¹ := hexp2
      _ = 1 + y := by rw [one_div, inv_inv]
  exact (Real.le_log_iff_exp_le h1y).mpr hrec

/-- **Dual Simons–de Weger Product Identity, Two-Sided Pinch, & `x_min` Bracket (`Track 41C`):** -/
theorem exact_dual_r_valley_product_and_two_sided_pinch {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let r := V.card
    let P := ∑ t : Fin m, a t
    let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
    ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
      Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
      ((2 : ℝ) ^ P / (3 : ℝ) ^ m =
        ∏ v ∈ V, (1 + (c : ℝ) * (1 - (2 / 3 : ℝ) ^ h v) / (x v : ℝ))) ∧
      ((2 : ℝ) ^ P / (3 : ℝ) ^ m =
        ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)))) ∧
      ((c : ℝ) / 4 * ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) < δ) ∧
      (δ < (c : ℝ) * ∑ v ∈ V, (1 : ℝ) / (x v : ℝ)) ∧
      (∃ v_min : Fin m, v_min ∈ V ∧ (∀ t : Fin m, x v_min ≤ x t) ∧
        (c : ℝ) / (4 * δ) < (x v_min : ℝ) ∧ (x v_min : ℝ) < (c : ℝ) * (r : ℝ) / δ) := by
  intro hm V r P δ
  have hc1 := hp.1
  rcases exact_valley_two_adic_factorisation_and_peak_coupling x a hp hgt with
    ⟨h, d, u, nextV, hbij, hneV, hsum_h, hsum_hd, hv_all, _, _, _⟩
  have hfac_primal : ∀ v ∈ V, (2 : ℝ) ^ (h v + d v) * (x (nextV v) : ℝ) =
      (3 : ℝ) ^ h v * (x v : ℝ) * (1 + (c : ℝ) * (1 - (2 / 3 : ℝ) ^ h v) / (x v : ℝ)) := fun v hv => by
    have hs := hv_all v hv
    have hx_pos : (0 : ℝ) < (x v : ℝ) := by exact_mod_cast (by have := hgt v; omega : 0 < x v)
    have h3_ne : (3 : ℝ) ^ h v ≠ 0 := by positivity
    have hlinR : (2 : ℝ) ^ (h v + d v) * (x (nextV v) : ℝ) + (c : ℝ) * (2 : ℝ) ^ h v =
        (3 : ℝ) ^ h v * ((x v : ℝ) + (c : ℝ)) := by exact_mod_cast hs.2.2.2.2.2.2.2
    have h23 : (2 / 3 : ℝ) ^ h v = (2 : ℝ) ^ h v / (3 : ℝ) ^ h v := div_pow 2 3 (h v)
    rw [h23]
    calc (2 : ℝ) ^ (h v + d v) * (x (nextV v) : ℝ)
        = (3 : ℝ) ^ h v * ((x v : ℝ) + (c : ℝ)) - (c : ℝ) * (2 : ℝ) ^ h v := by linarith only [hlinR]
      _ = (3 : ℝ) ^ h v * (x v : ℝ) * (1 + (c : ℝ) * (1 - (2 : ℝ) ^ h v / (3 : ℝ) ^ h v) / (x v : ℝ)) := by
          field_simp [hx_pos.ne', h3_ne]; ring
  have hprod_x_pos : 0 < ∏ v ∈ V, (x v : ℝ) :=
    Finset.prod_pos fun v _ => by exact_mod_cast (by have := hgt v; omega : 0 < x v)
  have hprod_x_eq : ∏ v ∈ V, (x (nextV v) : ℝ) = ∏ v ∈ V, (x v : ℝ) :=
    Finset.prod_bij (fun v _ => nextV v) (fun _ hv => hbij.1 hv)
      (fun _ hv1 _ hv2 heq => hbij.2.1 hv1 hv2 heq)
      (fun y hy => by rcases hbij.2.2 hy with ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩)
      (fun _ _ => rfl)
  have hprimal_prod : (2 : ℝ) ^ P / (3 : ℝ) ^ m =
      ∏ v ∈ V, (1 + (c : ℝ) * (1 - (2 / 3 : ℝ) ^ h v) / (x v : ℝ)) := by
    have hmul_eq : (2 : ℝ) ^ P * ∏ v ∈ V, (x v : ℝ) =
        ((3 : ℝ) ^ m * ∏ v ∈ V, (x v : ℝ)) *
          ∏ v ∈ V, (1 + (c : ℝ) * (1 - (2 / 3 : ℝ) ^ h v) / (x v : ℝ)) := calc
      (2 : ℝ) ^ P * ∏ v ∈ V, (x v : ℝ)
          = (2 : ℝ) ^ (∑ v ∈ V, (h v + d v)) * ∏ v ∈ V, (x (nextV v) : ℝ) := by rw [hsum_hd, hprod_x_eq]
      _ = (∏ v ∈ V, (2 : ℝ) ^ (h v + d v)) * ∏ v ∈ V, (x (nextV v) : ℝ) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = ∏ v ∈ V, ((2 : ℝ) ^ (h v + d v) * (x (nextV v) : ℝ)) := by rw [Finset.prod_mul_distrib]
      _ = ∏ v ∈ V, ((3 : ℝ) ^ h v * (x v : ℝ) *
            (1 + (c : ℝ) * (1 - (2 / 3 : ℝ) ^ h v) / (x v : ℝ))) := Finset.prod_congr rfl hfac_primal
      _ = (∏ v ∈ V, ((3 : ℝ) ^ h v * (x v : ℝ))) *
            ∏ v ∈ V, (1 + (c : ℝ) * (1 - (2 / 3 : ℝ) ^ h v) / (x v : ℝ)) := Finset.prod_mul_distrib
      _ = ((3 : ℝ) ^ m * ∏ v ∈ V, (x v : ℝ)) *
            ∏ v ∈ V, (1 + (c : ℝ) * (1 - (2 / 3 : ℝ) ^ h v) / (x v : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_h]
    rw [div_eq_iff (pow_ne_zero m (by norm_num))]
    exact mul_right_cancel₀ hprod_x_pos.ne' (by linarith only [hmul_eq])
  have hdual_prod : (2 : ℝ) ^ P / (3 : ℝ) ^ m =
      ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := by
    have hfac_dual : ∀ v ∈ V, (2 : ℝ) ^ (h v + d v) * ((x (nextV v) + c : ℕ) : ℝ) =
        (3 : ℝ) ^ h v * ((x v + c : ℕ) : ℝ) *
          (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := fun v hv => by
      have hs := hv_all v hv
      have hu_pos : (0 : ℝ) < (u v : ℝ) := by exact_mod_cast hs.2.2.1
      have h3_ne : (3 : ℝ) ^ h v ≠ 0 := by positivity
      have hxvc : ((x v + c : ℕ) : ℝ) = (2 : ℝ) ^ h v * (u v : ℝ) := by exact_mod_cast hs.2.2.2.2.2.1
      have hlin : 2 ^ (h v + d v) * (x (nextV v) + c) =
          3 ^ h v * (x v + c) + 2 ^ h v * c * (2 ^ d v - 1) := by
        have hstep := hs.2.2.2.2.2.2.2
        have h2d1 : 1 ≤ 2 ^ d v := Nat.one_le_pow _ 2 (by decide)
        zify [h2d1]
        have hstepZ : ((2 ^ (h v + d v) * x (nextV v) + c * 2 ^ h v : ℕ) : ℤ) =
            ((3 ^ h v * (x v + c) : ℕ) : ℤ) := by exact_mod_cast hstep
        push_cast at hstepZ ⊢
        rw [pow_add] at hstepZ ⊢
        linarith only [hstepZ]
      have hlinR : (2 : ℝ) ^ (h v + d v) * ((x (nextV v) + c : ℕ) : ℝ) =
          (3 : ℝ) ^ h v * ((x v + c : ℕ) : ℝ) + (2 : ℝ) ^ h v * (c : ℝ) * ((2 : ℝ) ^ d v - 1) := by
        have h1d : 1 ≤ 2 ^ d v := Nat.one_le_pow _ 2 (by decide)
        have hc := congrArg (Nat.cast (R := ℝ)) hlin
        push_cast [Nat.cast_sub h1d] at hc
        simpa only [Nat.cast_add] using hc
      rw [hlinR, hxvc]
      field_simp [hu_pos.ne', h3_ne]
    have hprod_xc_pos : 0 < ∏ v ∈ V, ((x v + c : ℕ) : ℝ) :=
      Finset.prod_pos fun v _ => by exact_mod_cast (by omega : 1 ≤ x v + c)
    have hprod_xc_eq : ∏ v ∈ V, ((x (nextV v) + c : ℕ) : ℝ) = ∏ v ∈ V, ((x v + c : ℕ) : ℝ) :=
      Finset.prod_bij (fun v _ => nextV v) (fun _ hv => hbij.1 hv)
        (fun _ hv1 _ hv2 heq => hbij.2.1 hv1 hv2 heq)
        (fun y hy => by rcases hbij.2.2 hy with ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩)
        (fun _ _ => rfl)
    have hmul_eq : (2 : ℝ) ^ P * ∏ v ∈ V, ((x v + c : ℕ) : ℝ) =
        ((3 : ℝ) ^ m * ∏ v ∈ V, ((x v + c : ℕ) : ℝ)) *
          ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := calc
      (2 : ℝ) ^ P * ∏ v ∈ V, ((x v + c : ℕ) : ℝ)
          = (2 : ℝ) ^ (∑ v ∈ V, (h v + d v)) * ∏ v ∈ V, ((x (nextV v) + c : ℕ) : ℝ) := by
              rw [hsum_hd, hprod_xc_eq]
      _ = (∏ v ∈ V, (2 : ℝ) ^ (h v + d v)) * ∏ v ∈ V, ((x (nextV v) + c : ℕ) : ℝ) := by
            rw [Finset.prod_pow_eq_pow_sum]
      _ = ∏ v ∈ V, ((2 : ℝ) ^ (h v + d v) * ((x (nextV v) + c : ℕ) : ℝ)) := by
            rw [Finset.prod_mul_distrib]
      _ = ∏ v ∈ V, ((3 : ℝ) ^ h v * ((x v + c : ℕ) : ℝ) *
            (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)))) :=
            Finset.prod_congr rfl hfac_dual
      _ = (∏ v ∈ V, ((3 : ℝ) ^ h v * ((x v + c : ℕ) : ℝ))) *
            ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) :=
            Finset.prod_mul_distrib
      _ = ((3 : ℝ) ^ m * ∏ v ∈ V, ((x v + c : ℕ) : ℝ)) *
            ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_h]
    rw [div_eq_iff (pow_ne_zero m (by norm_num))]
    exact mul_right_cancel₀ hprod_xc_pos.ne' (by linarith only [hmul_eq])
  have hy_bounds : ∀ v ∈ V,
      let y := (c : ℝ) * (1 - (2 / 3 : ℝ) ^ h v) / (x v : ℝ)
      0 < y ∧ (c : ℝ) / (4 * (x v : ℝ)) < Real.log (1 + y) ∧ Real.log (1 + y) < (c : ℝ) / (x v : ℝ) := by
    intro v hv
    have hs := hv_all v hv
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
    have hcx_lt : (c : ℝ) < (x v : ℝ) := by exact_mod_cast hgt v
    have hx_pos : (0 : ℝ) < (x v : ℝ) := hc_pos.trans hcx_lt
    have h23_lt1 : (2 / 3 : ℝ) ^ h v < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega : h v ≠ 0)
    have h23_pos : 0 < (2 / 3 : ℝ) ^ h v := by positivity
    let y := (c : ℝ) * (1 - (2 / 3 : ℝ) ^ h v) / (x v : ℝ)
    have hy_pos : 0 < y := by dsimp [y]; positivity
    have hy_lt1 : y < 1 := by
      dsimp [y]
      have h1 : (c : ℝ) * (1 - (2 / 3 : ℝ) ^ h v) ≤ (c : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      rw [div_lt_one hx_pos]; linarith
    have hlog_ub : Real.log (1 + y) < (c : ℝ) / (x v : ℝ) := by
      have hlog_y : Real.log (1 + y) < y := (Real.log_lt_iff_lt_exp (by linarith)).mpr (by linarith [Real.add_one_lt_exp hy_pos.ne'])
      have hy_cx : y < (c : ℝ) / (x v : ℝ) := by
        dsimp [y]
        have hlt1 : 1 - (2 / 3 : ℝ) ^ h v < 1 := by linarith only [h23_pos]
        exact div_lt_div_of_pos_right ((mul_lt_mul_of_pos_left hlt1 hc_pos).trans_eq (mul_one _)) hx_pos
      exact hlog_y.trans hy_cx
    have hlog_lb : (c : ℝ) / (4 * (x v : ℝ)) < Real.log (1 + y) := by
      have hge := edrv_log_one_add_ge_div hy_pos.le
      rcases eq_or_lt_of_le hs.1 with h1 | h2
      · have hy_eq : y = (c : ℝ) / (3 * (x v : ℝ)) := by
          dsimp [y]; rw [← h1, pow_one]; ring
        have hy_lt_third : y < 1 / 3 := by
          have h3x : (0 : ℝ) < 3 * (x v : ℝ) := by positivity
          rw [hy_eq, div_lt_div_iff₀ h3x (by norm_num)]; linarith
        have hstep : (c : ℝ) / (4 * (x v : ℝ)) < y / (1 + y) := by
          have h1y_pos : 0 < 1 + y := by linarith
          rw [lt_div_iff₀ h1y_pos]
          have hmul : (c : ℝ) / (4 * (x v : ℝ)) * (1 + y) < (c : ℝ) / (4 * (x v : ℝ)) * (4 / 3 : ℝ) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hc_pos (by linarith))
          have h_eq : (c : ℝ) / (4 * (x v : ℝ)) * (4 / 3 : ℝ) = (c : ℝ) / (3 * (x v : ℝ)) := by ring
          linarith only [hmul, h_eq, hy_eq]
        exact hstep.trans_le hge
      · have h23_le : (2 / 3 : ℝ) ^ h v ≤ (2 / 3 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
        have hy_ge59 : (5 / 9 : ℝ) * ((c : ℝ) / (x v : ℝ)) ≤ y := by
          dsimp [y]; rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (by nlinarith only [h23_le, hc_pos]) hx_pos.le
        have hstep : (c : ℝ) / (4 * (x v : ℝ)) < y / (1 + y) := by
          have h1y_pos : 0 < 1 + y := by linarith
          rw [lt_div_iff₀ h1y_pos]
          have hmul1 : (c : ℝ) / (4 * (x v : ℝ)) * (1 + y) < (c : ℝ) / (4 * (x v : ℝ)) * 2 :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hc_pos (by linarith))
          have h2eq : (c : ℝ) / (4 * (x v : ℝ)) * 2 = (1 / 2 : ℝ) * ((c : ℝ) / (x v : ℝ)) := by ring
          have h518 : (1 / 2 : ℝ) * ((c : ℝ) / (x v : ℝ)) < (5 / 9 : ℝ) * ((c : ℝ) / (x v : ℝ)) := by
            have : 0 < (c : ℝ) / (x v : ℝ) := div_pos hc_pos hx_pos
            linarith only [this]
          linarith only [hmul1, h2eq, h518, hy_ge59]
        exact hstep.trans_le hge
    exact ⟨hy_pos, hlog_lb, hlog_ub⟩
  have hδ_eq : δ = ∑ v ∈ V, Real.log (1 + (c : ℝ) * (1 - (2 / 3 : ℝ) ^ h v) / (x v : ℝ)) := by
    have hlog := congrArg Real.log hprimal_prod
    have hfac_pos : ∀ v ∈ V, (1 + (c : ℝ) * (1 - (2 / 3 : ℝ) ^ h v) / (x v : ℝ)) ≠ 0 := fun v hv =>
      by linarith [(hy_bounds v hv).1]
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_prod hfac_pos] at hlog
    exact hlog
  have hlo_pinch : (c : ℝ) / 4 * ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) < δ := by
    rw [hδ_eq, Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty hneV fun v hv => ?_
    have h1 := (hy_bounds v hv).2.1
    rwa [show (c : ℝ) / 4 * ((1 : ℝ) / (x v : ℝ)) = (c : ℝ) / (4 * (x v : ℝ)) by ring]
  have hhi_pinch : δ < (c : ℝ) * ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) := by
    rw [hδ_eq, Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty hneV fun v hv => ?_
    have h1 := (hy_bounds v hv).2.2
    rwa [show (c : ℝ) * ((1 : ℝ) / (x v : ℝ)) = (c : ℝ) / (x v : ℝ) by ring]
  rcases Finset.exists_min_image Finset.univ x ⟨⟨0, hm⟩, Finset.mem_univ _⟩ with ⟨v_min, _, hvmin⟩
  have hvmin_le : ∀ t : Fin m, x v_min ≤ x t := fun t => hvmin t (Finset.mem_univ t)
  have hvmin_mem : v_min ∈ V := min_elem_mem_cycleValleys x a hp hgt v_min hvmin_le
  have hδ_pos : 0 < δ := by
    have hs_pos : 0 < (c : ℝ) / 4 * ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) := by
      refine mul_pos (by positivity : 0 < (c : ℝ) / 4) (Finset.sum_pos (fun v _ =>
        div_pos one_pos (by exact_mod_cast (by have := hgt v; omega : 0 < x v))) hneV)
    linarith only [hs_pos, hlo_pinch]
  have hxmin_pos : (0 : ℝ) < (x v_min : ℝ) := by exact_mod_cast (by have := hgt v_min; omega : 0 < x v_min)
  have hsum_ge : (1 : ℝ) / (x v_min : ℝ) ≤ ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) :=
    Finset.single_le_sum (f := fun v => (1 : ℝ) / (x v : ℝ)) (fun v _ => by positivity) hvmin_mem
  have hsum_le : ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) ≤ (r : ℝ) / (x v_min : ℝ) := by
    calc ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) ≤ ∑ _v ∈ V, (1 : ℝ) / (x v_min : ℝ) :=
          Finset.sum_le_sum fun v _ => div_le_div_of_nonneg_left (by norm_num) hxmin_pos
            (by exact_mod_cast hvmin_le v)
      _ = (r : ℝ) / (x v_min : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hxmin_lb : (c : ℝ) / (4 * δ) < (x v_min : ℝ) := by
    have h1 : (c : ℝ) / (4 * (x v_min : ℝ)) < δ := by
      have h2 := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ (c : ℝ) / 4)
      have h_eq : (c : ℝ) / (4 * (x v_min : ℝ)) = (c : ℝ) / 4 * ((1 : ℝ) / (x v_min : ℝ)) := by ring
      linarith only [h2, hlo_pinch, h_eq]
    rw [div_lt_iff₀ (by positivity)] at h1 ⊢
    linarith only [h1]
  have hxmin_ub : (x v_min : ℝ) < (c : ℝ) * (r : ℝ) / δ := by
    have h1 : δ < (c : ℝ) * ((r : ℝ) / (x v_min : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (c : ℝ))
      linarith only [h2, hhi_pinch]
    rw [lt_div_iff₀ hδ_pos]
    have h2 : δ * (x v_min : ℝ) < (c : ℝ) * (r : ℝ) := by
      have hmul : (c : ℝ) * ((r : ℝ) / (x v_min : ℝ)) = ((c : ℝ) * (r : ℝ)) / (x v_min : ℝ) := by ring
      rw [hmul] at h1
      exact (lt_div_iff₀ hxmin_pos).mp h1
    linarith only [h2]
  exact ⟨h, d, u, nextV, hbij, hprimal_prod, hdual_prod, hlo_pinch, hhi_pinch,
    ⟨v_min, hvmin_mem, hvmin_le, hxmin_lb, hxmin_ub⟩⟩

/-! ## 3. All-`r` Pure-Mersenne-Valley (`u_v = 1`) Extinction via `2`-Adic LTE (`c = 1`) -/

private lemma edrv_three_pow_odd_mod8 : ∀ k : ℕ, 3 ^ (2 * k + 1) % 8 = 3
  | 0 => by decide
  | k + 1 => by
      have ih := edrv_three_pow_odd_mod8 k
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      omega

private lemma edrv_three_pow_even_mod8 : ∀ k : ℕ, 3 ^ (2 * k) % 8 = 1
  | 0 => by decide
  | k + 1 => by
      have ih := edrv_three_pow_even_mod8 k
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      omega

private lemma edrv_odd_sum_three_pow_mod4 (X : ℕ) (hX : X % 4 = 1) :
    ∀ k : ℕ, k % 2 = 1 → (∑ i ∈ Finset.range k, X ^ i) % 2 = 1 := by
  intro k hk
  have hmod : ∀ i : ℕ, X ^ i % 2 = 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Nat.mul_mod, ih]; omega
  have hcong : ∀ n : ℕ, (∑ i ∈ Finset.range n, X ^ i) % 2 = n % 2 := fun n => by
    induction n with
    | zero => simp
    | succ k' ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih, hmod k']
        omega
  have hc := hcong k
  omega

private lemma edrv_two_pow_mersenne_mod4 :
    ∀ a : ℕ, 1 ≤ a →
      2 ^ (a + 2) ∣ 3 ^ (2 ^ a) - 1 ∧
      ¬ (2 ^ (a + 3) ∣ 3 ^ (2 ^ a) - 1) ∧
      ((3 ^ (2 ^ a) - 1) / 2 ^ (a + 2)) % 4 = 1
  | 0, h => by omega
  | 1, _ => by decide
  | a + 2, _ => by
      have ih := edrv_two_pow_mersenne_mod4 (a + 1) (by omega)
      let X := 3 ^ (2 ^ (a + 1))
      have hX_ge1 : 1 ≤ X := Nat.one_le_pow _ 3 (by decide)
      have hX_mod8 : X % 8 = 1 := by
        dsimp [X]
        rw [show 2 ^ (a + 1) = 2 * 2 ^ a by rw [pow_succ']]
        exact edrv_three_pow_even_mod8 (2 ^ a)
      have hsplit : 3 ^ (2 ^ (a + 2)) - 1 = (X - 1) * (X + 1) := by
        have hpow : 3 ^ (2 ^ (a + 2)) = X ^ 2 := by
          dsimp [X]; rw [show 2 ^ (a + 2) = 2 ^ (a + 1) * 2 by rw [pow_succ], pow_mul]
        have hX2_ge1 : 1 ≤ X ^ 2 := Nat.one_le_pow 2 X (by omega)
        rw [hpow]
        zify [hX_ge1, hX2_ge1]
        ring
      have hx1_eq : X - 1 = 2 ^ (a + 3) * ((X - 1) / 2 ^ (a + 3)) :=
        (Nat.mul_div_cancel' ih.1).symm
      have hx2_eq : X + 1 = 2 * ((X + 1) / 2) := by omega
      have hfac : 3 ^ (2 ^ (a + 2)) - 1 = 2 ^ (a + 4) * (((X - 1) / 2 ^ (a + 3)) * ((X + 1) / 2)) := by
        calc 3 ^ (2 ^ (a + 2)) - 1 = (X - 1) * (X + 1) := hsplit
          _ = (2 ^ (a + 3) * ((X - 1) / 2 ^ (a + 3))) * ((X + 1)) := by nth_rw 1 [hx1_eq]
          _ = (2 ^ (a + 3) * ((X - 1) / 2 ^ (a + 3))) * (2 * ((X + 1) / 2)) := by nth_rw 1 [hx2_eq]
          _ = 2 ^ (a + 4) * (((X - 1) / 2 ^ (a + 3)) * ((X + 1) / 2)) := by
              rw [show a + 4 = (a + 3) + 1 by omega, pow_succ]; ring
      have hdvd : 2 ^ (a + 4) ∣ 3 ^ (2 ^ (a + 2)) - 1 := ⟨_, hfac⟩
      have hdiv_eq : (3 ^ (2 ^ (a + 2)) - 1) / 2 ^ (a + 4) =
          ((X - 1) / 2 ^ (a + 3)) * ((X + 1) / 2) := by
        rw [hfac, Nat.mul_div_right _ (pow_pos (by decide) _)]
      have hmod1 : ((X - 1) / 2 ^ (a + 3)) % 4 = 1 := ih.2.2
      have hmod2 : ((X + 1) / 2) % 4 = 1 := by omega
      have hprod_mod4 : ((3 ^ (2 ^ (a + 2)) - 1) / 2 ^ (a + 4)) % 4 = 1 := by
        rw [hdiv_eq, Nat.mul_mod, hmod1, hmod2]
      have hndvd : ¬ (2 ^ (a + 5) ∣ 3 ^ (2 ^ (a + 2)) - 1) := by
        intro h5
        rcases h5 with ⟨q, hq⟩
        have h2a5 : 2 ^ (a + 5) = 2 ^ (a + 4) * 2 := by
          rw [show a + 5 = (a + 4) + 1 by omega, pow_succ]
        rw [hfac, h2a5, mul_assoc] at hq
        have hmul := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) (a + 4)) hq
        omega
      exact ⟨hdvd, hndvd, hprod_mod4⟩

private lemma edrv_four_mul_h_two_pow_lt : ∀ h : ℕ, 6 ≤ h → 4 * h * 2 ^ h < 3 * 3 ^ h
  | 0, h => by omega
  | h + 1, hh => by
      rcases eq_or_lt_of_le hh with h6 | hgt
      · obtain rfl : h = 5 := by omega
        decide
      · have ih := edrv_four_mul_h_two_pow_lt h (by omega)
        have h21 : 2 * (h + 1) ≤ 3 * h := by omega
        calc 4 * (h + 1) * 2 ^ (h + 1)
            = 4 * (2 * (h + 1)) * 2 ^ h := by rw [pow_succ']; ring
          _ ≤ 4 * (3 * h) * 2 ^ h := by nlinarith only [h21, show 0 < 2 ^ h by positivity]
          _ = 3 * (4 * h * 2 ^ h) := by ring
          _ < 3 * (3 * 3 ^ h) := (Nat.mul_lt_mul_left (by decide : 0 < 3)).mpr ih
          _ = 3 * 3 ^ (h + 1) := by rw [pow_succ']

private lemma edrv_two_adic_split_nat : ∀ h : ℕ, 1 ≤ h →
    ∃ a k : ℕ, 1 ≤ k ∧ k % 2 = 1 ∧ h = 2 ^ a * k := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro hh
    by_cases hodd : h % 2 = 1
    · exact ⟨0, h, hh, hodd, by simp⟩
    · have hm : 1 ≤ h / 2 := by omega
      rcases ih (h / 2) (by omega) hm with ⟨a, k, hk1, hkodd, heq⟩
      refine ⟨a + 1, k, hk1, hkodd, ?_⟩
      rw [pow_succ', mul_assoc, ← heq]
      exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega))).symm

private lemma edrv_lte_odd_part_growth {h d x_next : ℕ} (hh2 : 2 ≤ h) (hd1 : 1 ≤ d)
    (hxmod4 : x_next % 4 = 3) (heq : 2 ^ d * x_next = 3 ^ h - 1) :
    2 ^ h - 1 < x_next := by
  have h3h1 : 1 ≤ 3 ^ h := Nat.one_le_pow h 3 (by decide)
  by_cases hodd : h % 2 = 1
  · exfalso
    have hm8 : 3 ^ h % 8 = 3 := by
      rw [show h = 2 * (h / 2) + 1 by omega]; exact edrv_three_pow_odd_mod8 (h / 2)
    have hd1_eq : d = 1 := by
      by_contra hd2
      have h4d : 4 ∣ 2 ^ d := ⟨2 ^ (d - 2), by rw [show d = (d - 2) + 2 by omega, pow_add]; norm_num; ring⟩
      rcases h4d with ⟨q, hq⟩
      rw [hq, mul_assoc] at heq
      omega
    subst hd1_eq
    omega
  · rcases edrv_two_adic_split_nat h (by omega) with ⟨a, k, hk1, hkodd, hak⟩
    have ha1 : 1 ≤ a := by
      rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | hpos
      · simp at hak; omega
      · exact hpos
    by_cases hk_eq1 : k = 1
    · exfalso
      rw [hk_eq1, mul_one] at hak
      subst hak
      obtain ⟨hdvd, hndvd, hmod1⟩ := edrv_two_pow_mersenne_mod4 a ha1
      have h_eq : d = a + 2 := by
        rcases lt_trichotomy d (a + 2) with hlt | rfl | hgt
        · exfalso
          rcases hdvd with ⟨q, hq⟩
          have h2a2 : 2 ^ (a + 2) = 2 ^ d * 2 ^ (a + 2 - d) := by
            rw [← pow_add, Nat.add_sub_cancel' hlt.le]
          rw [h2a2, mul_assoc] at hq
          have hcanc := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) d) (heq.trans hq)
          have h2div : 2 ∣ 2 ^ (a + 2 - d) := dvd_pow_self 2 (by omega)
          rcases h2div with ⟨t, ht⟩
          rw [ht, mul_assoc] at hcanc
          omega
        · rfl
        · exfalso
          apply hndvd
          refine ⟨2 ^ (d - (a + 3)) * x_next, ?_⟩
          calc 3 ^ (2 ^ a) - 1 = 2 ^ d * x_next := heq.symm
            _ = 2 ^ ((a + 3) + (d - (a + 3))) * x_next := by
                nth_rw 1 [show d = (a + 3) + (d - (a + 3)) by omega]
            _ = 2 ^ (a + 3) * (2 ^ (d - (a + 3)) * x_next) := by rw [pow_add]; ring
      subst h_eq
      have hx_eq : x_next = (3 ^ (2 ^ a) - 1) / 2 ^ (a + 2) :=
        Nat.eq_div_of_mul_eq_right (pow_ne_zero _ (by decide)) heq
      omega
    · have hk3 : 3 ≤ k := by omega
      have hh6 : 6 ≤ h := by
        have h2a : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
        nlinarith only [h2a, hk3, hak]
      obtain ⟨hdvd_base, hndvd_base, _⟩ := edrv_two_pow_mersenne_mod4 a ha1
      let X := 3 ^ (2 ^ a)
      have hX_ge1 : 1 ≤ X := Nat.one_le_pow _ 3 (by decide)
      have hgeom : 3 ^ h - 1 = (X - 1) * ∑ i ∈ Finset.range k, X ^ i := by
        have hpow : 3 ^ h = X ^ k := by rw [hak, pow_mul]
        rw [hpow]
        zify [hX_ge1, Nat.one_le_pow k X (by positivity : 0 < X)]
        simpa [mul_comm] using (geom_sum_mul (X : ℤ) k).symm
      have hX4 : X % 4 = 1 := by
        dsimp [X]; rw [show 2 ^ a = 2 * 2 ^ (a - 1) by rw [← pow_succ', Nat.sub_add_cancel ha1]]
        have := edrv_three_pow_even_mod8 (2 ^ (a - 1)); omega
      have hsum_odd : (∑ i ∈ Finset.range k, X ^ i) % 2 = 1 := edrv_odd_sum_three_pow_mod4 X hX4 k hkodd
      have hd_eq : d = a + 2 := by
        have hdvd_h : 2 ^ (a + 2) ∣ 3 ^ h - 1 := by
          rw [hgeom]; exact dvd_mul_of_dvd_left hdvd_base _
        have hndvd_h : ¬ (2 ^ (a + 3) ∣ 3 ^ h - 1) := by
          intro hcon
          rw [hgeom] at hcon
          have hcop : Nat.Coprime (2 ^ (a + 3)) (∑ i ∈ Finset.range k, X ^ i) :=
            Nat.Coprime.pow_left (a + 3) (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hsum_odd))
          exact hndvd_base (hcop.dvd_of_dvd_mul_right hcon)
        rcases lt_trichotomy d (a + 2) with hlt | rfl | hgt
        · exfalso
          rcases hdvd_h with ⟨q, hq⟩
          rw [show a + 2 = d + (a + 2 - d) by omega, pow_add, mul_assoc] at hq
          have hcanc := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) d) (heq.trans hq)
          have h2div : 2 ∣ 2 ^ (a + 2 - d) := dvd_pow_self 2 (by omega)
          rcases h2div with ⟨t, ht⟩
          rw [ht, mul_assoc] at hcanc; omega
        · rfl
        · exfalso
          apply hndvd_h
          refine ⟨2 ^ (d - (a + 3)) * x_next, ?_⟩
          calc 3 ^ h - 1 = 2 ^ d * x_next := heq.symm
            _ = 2 ^ ((a + 3) + (d - (a + 3))) * x_next := by
                nth_rw 1 [show d = (a + 3) + (d - (a + 3)) by omega]
            _ = 2 ^ (a + 3) * (2 ^ (d - (a + 3)) * x_next) := by rw [pow_add]; ring
      subst hd_eq
      have h3_2a : 3 * 2 ^ (a + 2) ≤ 4 * h := by
        rw [hak, show a + 2 = 2 + a by omega, pow_add]; norm_num
        nlinarith only [hk3, Nat.one_le_pow a 2 (by decide)]
      have h2d_2h_lt : 2 ^ (a + 2) * 2 ^ h < 3 ^ h := by
        have h4h := edrv_four_mul_h_two_pow_lt h hh6
        have h1 : 3 * (2 ^ (a + 2) * 2 ^ h) ≤ 4 * h * 2 ^ h := by
          calc 3 * (2 ^ (a + 2) * 2 ^ h) = (3 * 2 ^ (a + 2)) * 2 ^ h := by ring
            _ ≤ (4 * h) * 2 ^ h := Nat.mul_le_mul_right _ h3_2a
        omega
      have hmul_lt : 2 ^ (a + 2) * (2 ^ h - 1) < 2 ^ (a + 2) * x_next := by
        have h2h1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
        have h2a1 : 1 ≤ 2 ^ (a + 2) := Nat.one_le_pow _ 2 (by decide)
        rw [heq]
        zify [h2h1, h3h1]
        have hz : (2 : ℤ) ^ (a + 2) * (2 : ℤ) ^ h ≤ (3 : ℤ) ^ h - 1 := by
          have : ((2 ^ (a + 2) * 2 ^ h : ℕ) : ℤ) < ((3 ^ h : ℕ) : ℤ) := by exact_mod_cast h2d_2h_lt
          push_cast at this; omega
        nlinarith only [hz, show (1 : ℤ) ≤ (2 : ℤ) ^ (a + 2) by exact_mod_cast h2a1]
      exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-- **Unconditional All-`r` Pure-Mersenne-Valley (`u_v = 1`) Extinction & `Foil F1` Contrast (`Track 41C`):**
For EVERY scale-matched primitive Collatz (`c = 1`, `∀ t, 1 < x t`) cycle of ANY valley count
`r ≥ 1` (zero Baker/Wu needed), NOT all valleys can satisfy `u v = 1` (`∃ v ∈ V, 3 ≤ u v`),
contrasted with `Foil F1` (`3x - 1`, `[5, 7]`, `a = [1, 2]`, `q₀ = (5 - 1)/4 = 1`). -/
theorem collatz_all_r_pure_mersenne_valley_extinction_and_f1_contrast :
    (∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
      (_hgt : ∀ t : Fin m, 1 < x t),
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
        (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v) ∧
        ∃ v ∈ V, 3 ≤ u v) ∧
    (∃ x a : Fin 2 → ℕ, x = ![5, 7] ∧ a = ![1, 2] ∧
      (∀ t : Fin 2, 1 < x t ∧ x t % 2 = 1 ∧ 1 ≤ a t ∧ 2 ^ (a t) * x ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ = 3 * x t - 1) ∧
      x 0 - 1 = 2 ^ 2 * 1) := by
  refine ⟨?_, ⟨![5, 7], ![1, 2], rfl, rfl, ?_, by decide⟩⟩
  · intro m x a hp hgt hm V
    rcases exact_valley_two_adic_factorisation_and_peak_coupling x a hp hgt with
      ⟨h, d, u, nextV, hbij, hneV, _, _, hv_all, _, _, _⟩
    refine ⟨h, d, u, nextV, fun v hv => by
      have hs := hv_all v hv
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩, ?_⟩
    by_contra hnone
    push Not at hnone
    have hall1 : ∀ v ∈ V, u v = 1 := fun v hv => by
      have hs := hv_all v hv
      have hu3 : u v < 3 := hnone v hv
      omega
    have hh2 : ∀ v ∈ V, 2 ≤ h v := fun v hv => by
      have hs := hv_all v hv
      have hxv : x v + 1 = 2 ^ h v := by simpa [hall1 v hv] using hs.2.2.2.2.2.1
      have hxgt := hgt v
      by_contra hlt2
      have hh1 : h v = 1 := by omega
      rw [hh1] at hxv; omega
    have hstrict : ∀ v ∈ V, h v < h (nextV v) := fun v hv => by
      have hnv : nextV v ∈ V := hbij.1 hv
      have hs := hv_all v hv
      have hsn := hv_all (nextV v) hnv
      have hx_v : x v + 1 = 2 ^ h v := by simpa [hall1 v hv] using hs.2.2.2.2.2.1
      have hx_nv : x (nextV v) + 1 = 2 ^ h (nextV v) := by simpa [hall1 (nextV v) hnv] using hsn.2.2.2.2.2.1
      have heq_sub : 2 ^ d v * x (nextV v) = 3 ^ h v - 1 := by
        have := hs.2.2.2.2.2.2.1
        rw [hall1 v hv, mul_one] at this
        omega
      have hxmod4 : x (nextV v) % 4 = 3 := by
        have h4 : 4 ∣ 2 ^ h (nextV v) := by
          have hn2 := hh2 (nextV v) hnv
          exact ⟨2 ^ (h (nextV v) - 2), by rw [show h (nextV v) = (h (nextV v) - 2) + 2 by omega, pow_add]; norm_num; ring⟩
        omega
      have hlt_x := edrv_lte_odd_part_growth (hh2 v hv) hs.2.1 hxmod4 heq_sub
      have hpow_lt : 2 ^ h v < 2 ^ h (nextV v) := by omega
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    rcases Finset.exists_max_image V h hneV with ⟨v_max, hvmax_mem, hvmax⟩
    have h1 := hstrict v_max hvmax_mem
    have h2 := hvmax (nextV v_max) (hbij.1 hvmax_mem)
    omega
  · intro t; fin_cases t <;> decide

end CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore

-- APAF Bioinformatics | ExactDualRValleyIdentityAndMersenneExtinctionCore.lean | Approved | 2026-12-13
