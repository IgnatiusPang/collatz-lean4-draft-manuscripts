/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ValleyLTEResonanceAndCompressedProductCore

/-!
# Universal `c = 1` Valley-Harmonic Low Core `V_low`, Global `3`-Adic Resonance Forcing, & Modular Coupling (`Track 46C`)

Builds unconditionally on `ValleyLTEResonanceAndCompressedProductCore` (valid in full generality,
without `Regime I` polynomial `x_max` assumptions):

1. **`c1_valley_harmonic_defect_and_low_core_dominance`:**
   Every primitive `c = 1` cycle with `∀ t, 1 < x t` obeys
   `1 / (C₉ * P^9) ≤ P * log 2 - m * log 3 < ∑ v ∈ V, (1 - 2^(-d_v)) / x_{next(v)} ≤ ∑ v ∈ V, 1 / (2^(h v) u v - 1)`,
   and its polynomial-height low-valley core `V_low = {w ∈ V | x w < 2 * C₉ * |V| * P^9}`
   is non-empty, carries strictly more than half the Wu-Baker defect (`1 / (2 * C₉ * P^9)`),
   satisfies `x_min < 2 * C₉ * |V_low| * P^9`, and caps climb heights `2^(h w) ≤ 2 * C₉ * |V| * P^9 + 1`.
2. **`f2_violates_sharp_c1_valley_harmonic_bound`:**
   Certifies that `F2` (`3x + 5`, `m = 3`; `3x + 13`, `m = 15`) violates the `c = 1` sharp harmonic
   inequality `P * log 2 - m * log 3 < ∑ v ∈ V, (1 - 2^(-d_v)) / x_{next(v)}`.
3. **`resonance_free_cycle_forces_exponential_peak_drop`:**
   Defines `IsThreeAdicValleyResonance h d u v` (`Even (d v) ∧ h v + v₃(u v) = 1 + v₃(d v / 2)`)
   and proves unconditionally for all `c, m, |V|` that in any resonance-free primitive cycle,
   `R_max := max_{w ∈ V} v₃(u w) ≥ 1` forces `∃ v_* ∈ V, 2 * 3^(R_max - 1) ∣ d v_* ∧ 2 * 3^(R_max - 1) ≤ d v_* ≤ P - m`.
4. **`valley_transition_three_pow_div_coupling`:**
   Proves the exact `3`-adic modular valley coupling `3^(h v) ∣ 2^(d v) * x_{next(v)} + c` for
   all `v ∈ V` (eliminating `u v`).
-/

namespace CollatzAnalytic.ValleyHarmonicLowCoreAndThreeAdicResonanceCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore
open CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore
open CollatzAnalytic.MultiValleyCoreDiversityFinitenessAndThreeAdicLTECore
open CollatzAnalytic.GlobalValleyTransitivityAndBudgetCore
open CollatzAnalytic.GlobalValleyBudgetCrashAndRegimeTwoCoreInjectivityCore
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.ValleyLTEResonanceAndCompressedProductCore

/-! ## 1. Universal `c = 1` Sharpened Valley-Harmonic Defect & Low-Valley Core `V_low` -/

private lemma vhl_prod_gt_one {m : ℕ} {V : Finset (Fin m)} (hne : V.Nonempty) (f : Fin m → ℝ)
    (hf : ∀ v ∈ V, 1 < f v) : 1 < ∏ v ∈ V, f v := by
  rcases hne with ⟨v₀, hv₀⟩
  have h1 : ∀ s : Finset (Fin m), s ⊆ V → 1 ≤ ∏ v ∈ s, f v := fun s hs => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have haV := hs (Finset.mem_insert_self a s)
        have hsV : s ⊆ V := fun z hz => hs (Finset.mem_insert_of_mem hz)
        nlinarith only [le_of_lt (hf a haV), ih hsV]
  rw [← Finset.mul_prod_erase V f hv₀]
  nlinarith only [hf v₀ hv₀, h1 (V.erase v₀) (Finset.erase_subset _ _)]

/-- **Universal `c = 1` Valley-Harmonic Law & Low-Valley Core Dominance (`Track 46C`):**
Unconditional even in `Regime II` (no `x_max` bound assumed). -/
theorem c1_valley_harmonic_defect_and_low_core_dominance {m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (hgt : ∀ t : Fin m, 1 < x t)
    (x_min : ℕ) (hxmin1 : 1 ≤ x_min) (hxmin : ∀ t : Fin m, x_min ≤ x t) :
    let hm := hp.2.2.2.1
    let V : Finset (Fin m) := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m, ∃ C₉ : ℝ,
      Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
      V.Nonempty ∧ 0 < C₉ ∧ HasTwoLogMeasure 9 C₉ ∧
      (1 : ℝ) / (C₉ * (P : ℝ) ^ 9) ≤ (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ∧
      (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 <
        ∑ v ∈ V, (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) ∧
      ∑ v ∈ V, (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) ≤
        ∑ v ∈ V, (1 : ℝ) / ((2 ^ h v * u v - 1 : ℕ) : ℝ) ∧
      let V_low := V.filter (fun w => (x w : ℝ) < 2 * C₉ * (V.card : ℝ) * (P : ℝ) ^ 9)
      let V_pre := V.filter (fun v => nextV v ∈ V_low)
      V_low.Nonempty ∧ V_pre.card = V_low.card ∧
      (1 : ℝ) / (2 * C₉ * (P : ℝ) ^ 9) <
        ∑ v ∈ V_pre, (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) ∧
      (x_min : ℝ) < 2 * C₉ * (V_low.card : ℝ) * (P : ℝ) ^ 9 ∧
      (∀ w ∈ V_low, (2 ^ h w : ℝ) ≤ 2 * C₉ * (V.card : ℝ) * (P : ℝ) ^ 9 + 1) := by
  intro hm V P
  rcases exact_valley_two_adic_factorisation_and_peak_coupling x a hp hgt with
    ⟨h, d, u, nextV, hbij, hneV, hsum_h, hsum_hd, hv_all, _, _, _⟩
  obtain ⟨C₉, hκ9, hC9_pos, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  let fac : Fin m → ℝ := fun v =>
    1 + ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))
  have hfac_eq : ∀ v ∈ V,
      fac v = ((2 : ℝ) ^ (d v + h (nextV v)) * (u (nextV v) : ℝ)) / ((3 : ℝ) ^ h v * (u v : ℝ)) := by
    intro v hv
    have hsv := hv_all v hv
    have hnext := hv_all (nextV v) (hbij.1 hv)
    have h2d1 : 1 ≤ 2 ^ d v := Nat.one_le_pow (d v) 2 (by decide)
    have htrans_nat : 2 ^ (d v + h (nextV v)) * u (nextV v) = 3 ^ h v * u v + (2 ^ d v - 1) := by
      calc 2 ^ (d v + h (nextV v)) * u (nextV v)
          = 2 ^ d v * (2 ^ h (nextV v) * u (nextV v)) := by rw [pow_add, mul_assoc]
        _ = 2 ^ d v * (x (nextV v) + 1) := by rw [hnext.2.2.2.2.2.1]
        _ = (2 ^ d v * x (nextV v) + 1) + (2 ^ d v - 1) := by zify [h2d1]; ring
        _ = 3 ^ h v * u v + (2 ^ d v - 1) := by rw [hsv.2.2.2.2.2.2.1]
    have htrans_R : (2 : ℝ) ^ (d v + h (nextV v)) * (u (nextV v) : ℝ) =
        (3 : ℝ) ^ h v * (u v : ℝ) + ((2 : ℝ) ^ d v - 1) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) htrans_nat
      push_cast [h2d1] at hcast
      exact hcast
    have hu_pos : (0 : ℝ) < (3 : ℝ) ^ h v * (u v : ℝ) := by
      have : (1 : ℝ) ≤ (u v : ℝ) := by exact_mod_cast hsv.2.2.1
      positivity
    have hu_ne : (u v : ℝ) ≠ 0 := by exact_mod_cast (by have := hsv.2.2.1; omega : u v ≠ 0)
    dsimp [fac]; rw [htrans_R]; field_simp [hu_pos.ne', hu_ne]
  have hprod_id : ∏ v ∈ V, fac v = (2 : ℝ) ^ P / (3 : ℝ) ^ m := by
    rw [Finset.prod_congr rfl hfac_eq, Finset.prod_div_distrib]
    have hnum : (∏ v ∈ V, ((2 : ℝ) ^ (d v + h (nextV v)) * (u (nextV v) : ℝ))) =
        (2 : ℝ) ^ P * ∏ v ∈ V, (u v : ℝ) := by
      rw [Finset.prod_mul_distrib]
      have hpow_add : (∏ v ∈ V, (2 : ℝ) ^ (d v + h (nextV v))) =
          (∏ v ∈ V, (2 : ℝ) ^ d v) * ∏ v ∈ V, (2 : ℝ) ^ h (nextV v) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun v _ => pow_add (2 : ℝ) (d v) (h (nextV v))
      have hperm2 : ∏ v ∈ V, (2 : ℝ) ^ h (nextV v) = ∏ v ∈ V, (2 : ℝ) ^ h v :=
        Finset.prod_bij (fun v _ => nextV v) (fun v hv => hbij.1 hv)
          (fun _ hv1 _ hv2 heq => hbij.2.1 hv1 hv2 heq)
          (fun w hw => let ⟨a, ha, he⟩ := hbij.2.2 hw; ⟨a, ha, he⟩) (fun _ _ => rfl)
      have hpermu : ∏ v ∈ V, (u (nextV v) : ℝ) = ∏ v ∈ V, (u v : ℝ) :=
        Finset.prod_bij (fun v _ => nextV v) (fun v hv => hbij.1 hv)
          (fun _ hv1 _ hv2 heq => hbij.2.1 hv1 hv2 heq)
          (fun w hw => let ⟨a, ha, he⟩ := hbij.2.2 hw; ⟨a, ha, he⟩) (fun _ _ => rfl)
      have h2sum : (∏ v ∈ V, (2 : ℝ) ^ d v) * ∏ v ∈ V, (2 : ℝ) ^ h v = (2 : ℝ) ^ P := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add,
          ← Finset.sum_add_distrib]
        have hhd : ∑ v ∈ V, (d v + h v) = P := by simpa [add_comm] using hsum_hd
        rw [hhd]
      rw [hpow_add, hperm2, hpermu, h2sum]
    have hden : (∏ v ∈ V, ((3 : ℝ) ^ h v * (u v : ℝ))) = (3 : ℝ) ^ m * ∏ v ∈ V, (u v : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_h]
    have hu_prod_pos : (0 : ℝ) < ∏ v ∈ V, (u v : ℝ) :=
      Finset.prod_pos fun v hv => by exact_mod_cast (hv_all v hv).2.2.1
    rw [hnum, hden]
    field_simp [hu_prod_pos.ne']
  have hfac_gt1 : ∀ v ∈ V, 1 < fac v := fun v hv => by
    have hsv := hv_all v hv
    have h2d_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ d v := by
      exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hsv.2.1)
    have hnum_pos : 0 < (2 : ℝ) ^ d v - 1 := by linarith only [h2d_ge2]
    have hden_pos : (0 : ℝ) < (3 : ℝ) ^ h v * (u v : ℝ) := by
      have : (1 : ℝ) ≤ (u v : ℝ) := by exact_mod_cast hsv.2.2.1
      positivity
    dsimp [fac]; linarith only [div_pos hnum_pos hden_pos]
  have hprod_gt1 : 1 < (2 : ℝ) ^ P / (3 : ℝ) ^ m := by
    rw [← hprod_id]; exact vhl_prod_gt_one hneV fac hfac_gt1
  have hm1 : 1 ≤ m := hm
  have hmP : m ≤ P := by
    have ha1 : ∀ t : Fin m, 1 ≤ a t := fun t => (hp.2.2.2.2.2.1 t).1
    calc m = ∑ _t ∈ (Finset.univ : Finset (Fin m)), 1 := by simp
      _ ≤ ∑ t ∈ (Finset.univ : Finset (Fin m)), a t := Finset.sum_le_sum fun t _ => ha1 t
  have hP1 : 1 ≤ P := le_trans hm1 hmP
  have hdiff_eq : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 = Real.log ((2 : ℝ) ^ P / (3 : ℝ) ^ m) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hdiff_pos : 0 < (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
    rw [hdiff_eq]; exact Real.log_pos hprod_gt1
  have hwu := hmeas P m hP1 hmP
  rw [abs_of_pos hdiff_pos] at hwu
  have hCP_pos : 0 < C₉ * (P : ℝ) ^ 9 := by positivity
  have hbaker_lb : (1 : ℝ) / (C₉ * (P : ℝ) ^ 9) ≤ (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
    rw [div_le_iff₀ hCP_pos]
    have h9 : (P : ℝ) ^ (9 : ℝ) = (P : ℝ) ^ (9 : ℕ) := by norm_cast
    rw [h9] at hwu
    linarith only [hwu, show ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) * (C₉ * (P : ℝ) ^ 9) =
      C₉ * (P : ℝ) ^ 9 * ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) by ring]
  have hterm_lt : ∀ v ∈ V,
      Real.log (fac v) < (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) := fun v hv => by
    have hsv := hv_all v hv
    have hx_pos : (0 : ℝ) < (x (nextV v) : ℝ) := by exact_mod_cast (by have := hgt (nextV v); omega : 0 < x (nextV v))
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d v := by positivity
    have h2d_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ d v :=
      by exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hsv.2.1)
    have h3u_eq : (3 : ℝ) ^ h v * (u v : ℝ) = (2 : ℝ) ^ d v * (x (nextV v) : ℝ) + 1 := by
      exact_mod_cast hsv.2.2.2.2.2.2.1.symm
    have hfac_lt : fac v < 1 + (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) := by
      have hnum_pos : 0 < (2 : ℝ) ^ d v - 1 := by linarith only [h2d_ge2]
      have hden_lt : (2 : ℝ) ^ d v * (x (nextV v) : ℝ) < (2 : ℝ) ^ d v * (x (nextV v) : ℝ) + 1 := by linarith
      have hdiv_lt : ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + 1) <
          ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ)) :=
        div_lt_div_of_pos_left hnum_pos (mul_pos h2d_pos hx_pos) hden_lt
      have hrhs_eq : ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ)) =
          (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) := by
        rw [zpow_neg, zpow_natCast]
        field_simp [h2d_pos.ne', hx_pos.ne']
      dsimp [fac]; rw [h3u_eq]; linarith only [hdiv_lt, hrhs_eq]
    have hlog_le := Real.log_le_sub_one_of_pos (lt_trans (by norm_num) (hfac_gt1 v hv))
    linarith only [hlog_le, hfac_lt]
  have hlog_prod : Real.log (∏ v ∈ V, fac v) = ∑ v ∈ V, Real.log (fac v) := by
    refine Real.log_prod fun v hv => (lt_trans (by norm_num) (hfac_gt1 v hv)).ne'
  have hharm_lt : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 <
      ∑ v ∈ V, (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) := by
    rw [hdiff_eq, ← hprod_id, hlog_prod]
    exact Finset.sum_lt_sum (fun v hv => (hterm_lt v hv).le)
      (let ⟨v₀, hv₀⟩ := hneV; ⟨v₀, hv₀, hterm_lt v₀ hv₀⟩)
  have hharm_le_u : ∑ v ∈ V, (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) ≤
      ∑ v ∈ V, (1 : ℝ) / ((2 ^ h v * u v - 1 : ℕ) : ℝ) := by
    have h1 : ∀ v ∈ V, (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) ≤
        (1 : ℝ) / (x (nextV v) : ℝ) := fun v hv => by
      have hx_pos : (0 : ℝ) < (x (nextV v) : ℝ) := by
        exact_mod_cast (by have := hgt (nextV v); omega : 0 < x (nextV v))
      have h2n_nn : 0 ≤ (2 : ℝ) ^ (-(d v : ℤ)) := by positivity
      exact div_le_div_of_nonneg_right (by linarith only [h2n_nn]) hx_pos.le
    have h2 : ∑ v ∈ V, (1 : ℝ) / (x (nextV v) : ℝ) = ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) :=
      Finset.sum_bij (fun v _ => nextV v) (fun v hv => hbij.1 hv)
        (fun _ hv1 _ hv2 heq => hbij.2.1 hv1 hv2 heq)
        (fun w hw => let ⟨a, ha, he⟩ := hbij.2.2 hw; ⟨a, ha, he⟩) (fun _ _ => rfl)
    have h3 : ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) = ∑ v ∈ V, (1 : ℝ) / ((2 ^ h v * u v - 1 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hx_eq : x v = 2 ^ h v * u v - 1 := by have := (hv_all v hv).2.2.2.2.2.1; omega
      rw [hx_eq]
    exact (Finset.sum_le_sum h1).trans (h2 ▸ h3.le)
  let V_low := V.filter (fun w => (x w : ℝ) < 2 * C₉ * (V.card : ℝ) * (P : ℝ) ^ 9)
  let V_pre := V.filter (fun v => nextV v ∈ V_low)
  have hpre_card : V_pre.card = V_low.card := by
    refine Finset.card_bij (fun v _ => nextV v)
      (fun v hv => (Finset.mem_filter.mp hv).2)
      (fun v₁ hv1 v₂ hv2 heq => hbij.2.1 (Finset.mem_filter.mp hv1).1 (Finset.mem_filter.mp hv2).1 heq)
      (fun w hw => by
        have hwV := (Finset.mem_filter.mp hw).1
        rcases hbij.2.2 hwV with ⟨v, hvV, hnv⟩
        refine ⟨v, Finset.mem_filter.mpr ⟨hvV, by simpa [hnv] using hw⟩, hnv⟩)
  have hhi_sum : ∑ v ∈ V \ V_pre, (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) ≤
      (1 : ℝ) / (2 * C₉ * (P : ℝ) ^ 9) := by
    have hV_pos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hneV.card_pos
    have hden_pos : (0 : ℝ) < 2 * C₉ * (V.card : ℝ) * (P : ℝ) ^ 9 := by positivity
    have hterm_hi : ∀ v ∈ V \ V_pre,
        (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) ≤
          (1 : ℝ) / (2 * C₉ * (V.card : ℝ) * (P : ℝ) ^ 9) := fun v hv => by
      rw [Finset.mem_sdiff] at hv
      have hnot : ¬ (nextV v ∈ V_low) := fun hm => hv.2 (Finset.mem_filter.mpr ⟨hv.1, hm⟩)
      have hge : 2 * C₉ * (V.card : ℝ) * (P : ℝ) ^ 9 ≤ (x (nextV v) : ℝ) := by
        by_contra hlt
        exact hnot (Finset.mem_filter.mpr ⟨hbij.1 hv.1, not_le.mp hlt⟩)
      have hx_pos : (0 : ℝ) < (x (nextV v) : ℝ) := by
        exact_mod_cast (by have := hgt (nextV v); omega : 0 < x (nextV v))
      have h2n_nn : 0 ≤ (2 : ℝ) ^ (-(d v : ℤ)) := by positivity
      calc (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) ≤ (1 : ℝ) / (x (nextV v) : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [h2n_nn]) hx_pos.le
        _ ≤ (1 : ℝ) / (2 * C₉ * (V.card : ℝ) * (P : ℝ) ^ 9) :=
            one_div_le_one_div_of_le hden_pos hge
    calc ∑ v ∈ V \ V_pre, (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ)
        ≤ ∑ _v ∈ V \ V_pre, (1 : ℝ) / (2 * C₉ * (V.card : ℝ) * (P : ℝ) ^ 9) :=
            Finset.sum_le_sum hterm_hi
      _ = ((V \ V_pre).card : ℝ) * ((1 : ℝ) / (2 * C₉ * (V.card : ℝ) * (P : ℝ) ^ 9)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (V.card : ℝ) * ((1 : ℝ) / (2 * C₉ * (V.card : ℝ) * (P : ℝ) ^ 9)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) (by positivity)
      _ = (1 : ℝ) / (2 * C₉ * (P : ℝ) ^ 9) := by field_simp [hV_pos.ne']
  have hsplit := Finset.sum_sdiff (f := fun v => (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ))
    (Finset.filter_subset (fun v => nextV v ∈ V_low) V)
  change (∑ v ∈ V \ V_pre, _) + (∑ v ∈ V_pre, _) = ∑ v ∈ V, _ at hsplit
  have hlow_sum : (1 : ℝ) / (2 * C₉ * (P : ℝ) ^ 9) <
      ∑ v ∈ V_pre, (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) := by
    have hhalf_eq : (1 : ℝ) / (C₉ * (P : ℝ) ^ 9) - (1 : ℝ) / (2 * C₉ * (P : ℝ) ^ 9) =
        (1 : ℝ) / (2 * C₉ * (P : ℝ) ^ 9) := by field_simp; ring
    linarith only [hbaker_lb, hharm_lt, hsplit, hhi_sum, hhalf_eq]
  have hne_pre : V_pre.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hlow_sum
    have : (0 : ℝ) < (1 : ℝ) / (2 * C₉ * (P : ℝ) ^ 9) := by positivity
    linarith only [this, hlow_sum]
  have hne_low : V_low.Nonempty := by
    rcases hne_pre with ⟨v₀, hv₀⟩
    exact ⟨nextV v₀, (Finset.mem_filter.mp hv₀).2⟩
  have hxm_lt : (x_min : ℝ) < 2 * C₉ * (V_low.card : ℝ) * (P : ℝ) ^ 9 := by
    have hpre_ub : ∑ v ∈ V_pre, (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) ≤
        (V_low.card : ℝ) / (x_min : ℝ) := by
      have hxm_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hxmin1
      calc ∑ v ∈ V_pre, (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ)
          ≤ ∑ _v ∈ V_pre, (1 : ℝ) / (x_min : ℝ) := Finset.sum_le_sum fun v hv => by
            have hx_pos : (0 : ℝ) < (x (nextV v) : ℝ) := by
              exact_mod_cast (by have := hgt (nextV v); omega : 0 < x (nextV v))
            have h2n_nn : 0 ≤ (2 : ℝ) ^ (-(d v : ℤ)) := by positivity
            have h1 : (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) ≤ (1 : ℝ) / (x (nextV v) : ℝ) :=
              div_le_div_of_nonneg_right (by linarith only [h2n_nn]) hx_pos.le
            have h2 : (1 : ℝ) / (x (nextV v) : ℝ) ≤ (1 : ℝ) / (x_min : ℝ) :=
              one_div_le_one_div_of_le hxm_pos (by exact_mod_cast hxmin (nextV v))
            exact h1.trans h2
        _ = (V_pre.card : ℝ) * ((1 : ℝ) / (x_min : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (V_low.card : ℝ) / (x_min : ℝ) := by rw [hpre_card, mul_one_div]
    have hlt_frac : (1 : ℝ) / (2 * C₉ * (P : ℝ) ^ 9) < (V_low.card : ℝ) / (x_min : ℝ) :=
      lt_of_lt_of_le hlow_sum hpre_ub
    have hxm_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hxmin1
    rw [div_lt_div_iff₀ (by positivity) hxm_pos] at hlt_frac
    linarith only [hlt_frac]
  have hclimb : ∀ w ∈ V_low, (2 ^ h w : ℝ) ≤ 2 * C₉ * (V.card : ℝ) * (P : ℝ) ^ 9 + 1 := fun w hw => by
    have hw_mem := Finset.mem_filter.mp hw
    have hsv := hv_all w hw_mem.1
    have h2h_le : 2 ^ h w ≤ x w + 1 := by
      have hx_eq : x w + 1 = 2 ^ h w * u w := hsv.2.2.2.2.2.1
      have h1 : 2 ^ h w ≤ 2 ^ h w * u w := Nat.le_mul_of_pos_right _ hsv.2.2.1
      omega
    have h2h_r : (2 ^ h w : ℝ) ≤ (x w : ℝ) + 1 := by exact_mod_cast h2h_le
    linarith only [h2h_r, hw_mem.2]
  exact ⟨h, d, u, nextV, C₉, hbij, hneV, hC9_pos, ⟨hκ9, hC9_pos, hmeas⟩,
    hbaker_lb, hharm_lt, hharm_le_u, hne_low, hpre_card, hlow_sum, hxm_lt, hclimb⟩

/-! ## 2. Certified `F2` Violations of the Sharp `c = 1` Harmonic Inequality -/

private def vhl_f2_5_x : Fin 3 → ℕ := ![19, 31, 49]
private def vhl_f2_5_a : Fin 3 → ℕ := ![1, 1, 3]

private def vhl_f2_13_x : Fin 15 → ℕ :=
  ![131, 203, 311, 473, 179, 275, 419, 635, 959, 1445, 1087, 1637, 1231, 1853, 1393]

private def vhl_f2_13_a : Fin 15 → ℕ :=
  ![1, 1, 1, 3, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 5]

private lemma vhl_log_ge_one_sub_inv {x : ℝ} (hx : 1 ≤ x) : 1 - x⁻¹ ≤ Real.log x := by
  have hx_pos : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
  rw [Real.log_inv] at h1
  linarith

/-- **Certified `F2` Separation from Sharp `c = 1` Harmonic Bound (`Track 46C`):** -/
theorem f2_violates_sharp_c1_valley_harmonic_bound :
    (∃ (x5 a5 : Fin 3 → ℕ) (hp5 : IsPrimitiveAffineSyracuseCycle 5 3 x5 a5),
      (∀ t : Fin 3, 5 < x5 t) ∧ (∀ t : Fin 3, 19 ≤ x5 t) ∧
      (cycleValleys hp5.2.2.2.1 a5).card = 1 ∧
      (((cycleValleys hp5.2.2.2.1 a5).card : ℝ) / (19 : ℝ)) <
        ((∑ t : Fin 3, a5 t : ℕ) : ℝ) * Real.log 2 - (3 : ℝ) * Real.log 3) ∧
    (∃ (x13 a13 : Fin 15 → ℕ) (hp13 : IsPrimitiveAffineSyracuseCycle 13 15 x13 a13),
      (∀ t : Fin 15, 13 < x13 t) ∧ (∀ t : Fin 15, 131 ≤ x13 t) ∧
      (cycleValleys hp13.2.2.2.1 a13).card = 5 ∧
      (((cycleValleys hp13.2.2.2.1 a13).card : ℝ) / (131 : ℝ)) <
        ((∑ t : Fin 15, a13 t : ℕ) : ℝ) * Real.log 2 - (15 : ℝ) * Real.log 3) := by
  have hp5 : IsPrimitiveAffineSyracuseCycle 5 3 vhl_f2_5_x vhl_f2_5_a :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hV5 : (cycleValleys hp5.2.2.2.1 vhl_f2_5_a).card = 1 := by
    change (cycleValleys (by decide : 1 ≤ 3) vhl_f2_5_a).card = 1; decide
  have hP5 : ∑ t : Fin 3, vhl_f2_5_a t = 5 := by decide
  have h5_viol : (((cycleValleys hp5.2.2.2.1 vhl_f2_5_a).card : ℝ) / (19 : ℝ)) <
      ((∑ t : Fin 3, vhl_f2_5_a t : ℕ) : ℝ) * Real.log 2 - (3 : ℝ) * Real.log 3 := by
    rw [hV5, hP5]
    push_cast
    have hlog_eq : (5 : ℝ) * Real.log 2 - (3 : ℝ) * Real.log 3 = Real.log ((32 : ℝ) / 27) := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      have h27 : (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h32, h27, Real.log_pow, Real.log_pow]; norm_num
    rw [hlog_eq]
    have h1 := vhl_log_ge_one_sub_inv (by norm_num : (1 : ℝ) ≤ 32 / 27)
    linarith only [h1]
  have hp13 : IsPrimitiveAffineSyracuseCycle 13 15 vhl_f2_13_x vhl_f2_13_a :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hV13 : (cycleValleys hp13.2.2.2.1 vhl_f2_13_a).card = 5 := by
    change (cycleValleys (by decide : 1 ≤ 15) vhl_f2_13_a).card = 5; decide
  have hP13 : ∑ t : Fin 15, vhl_f2_13_a t = 24 := by decide
  have h13_viol : (((cycleValleys hp13.2.2.2.1 vhl_f2_13_a).card : ℝ) / (131 : ℝ)) <
      ((∑ t : Fin 15, vhl_f2_13_a t : ℕ) : ℝ) * Real.log 2 - (15 : ℝ) * Real.log 3 := by
    rw [hV13, hP13]
    push_cast
    have hlog_eq : (24 : ℝ) * Real.log 2 - (15 : ℝ) * Real.log 3 = Real.log ((2 : ℝ) ^ (24 : ℕ) / (3 : ℝ) ^ (15 : ℕ)) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
    rw [hlog_eq]
    have h1 := vhl_log_ge_one_sub_inv (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ) / (3 : ℝ) ^ (15 : ℕ))
    linarith only [h1]
  exact ⟨⟨vhl_f2_5_x, vhl_f2_5_a, hp5, by decide, by decide, hV5, h5_viol⟩,
    ⟨vhl_f2_13_x, vhl_f2_13_a, hp13, by decide, by decide, hV13, h13_viol⟩⟩

/-! ## 3. Global `3`-Adic Resonance Forcing & Modular Valley Coupling (`∀ c, ∀ m, ∀ |V|`) -/

/-- Exact `3`-adic valley-transition resonance predicate:
`Even (d v) ∧ h v + v₃(u v) = 1 + v₃(d v / 2)`. -/
def IsThreeAdicValleyResonance {m : ℕ} (h d u : Fin m → ℕ) (v : Fin m) : Prop :=
  Even (d v) ∧ h v + padicValNat 3 (u v) = 1 + padicValNat 3 (d v / 2)

/-- **Global `3`-Adic Resonance-Free Peak-Drop Forcing (`Track 46C`):**
In any primitive odd affine Syracuse cycle outside `x ≤ c`, if no valley hits exact `3`-adic
resonance, then any `R_max := max_{w ∈ V} v₃(u w) ≥ 1` forces an exponential peak drop
`2 * 3^(R_max - 1) ∣ d v_*` and `2 * 3^(R_max - 1) ≤ d v_* ≤ P - m`. -/
theorem resonance_free_cycle_forces_exponential_peak_drop {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
      Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
      V.Nonempty ∧
      ((∀ v ∈ V, ¬ IsThreeAdicValleyResonance h d u v) →
        ∀ w ∈ V, 1 ≤ padicValNat 3 (u w) →
          ∃ v_star ∈ V, 2 * 3 ^ (padicValNat 3 (u w) - 1) ∣ d v_star ∧
            2 * 3 ^ (padicValNat 3 (u w) - 1) ≤ d v_star ∧
            d v_star ≤ P - m) := by
  intro hm V P
  rcases exact_valley_two_adic_factorisation_and_peak_coupling x a hp hgt with
    ⟨h, d, u, nextV, hbij, hneV, hsum_h, hsum_hd, hv_all, _, _, _⟩
  refine ⟨h, d, u, nextV, hbij, hneV, fun hnores w hw hvw => ?_⟩
  rcases hbij.2.2 hw with ⟨v_star, hv_star, hnext_eq⟩
  have hsv := hv_all v_star hv_star
  have hnext := hv_all w hw
  have h2d1 : 1 ≤ 2 ^ d v_star := Nat.one_le_pow _ 2 (by decide)
  have htrans_nat : 2 ^ (d v_star + h w) * u w = 3 ^ h v_star * u v_star + c * (2 ^ d v_star - 1) := by
    have hnext_eq2 : 2 ^ h w * u w = x w + c := by
      simpa [hnext_eq] using hnext.2.2.2.2.2.1.symm
    have hsv_eq : 2 ^ d v_star * x w + c = 3 ^ h v_star * u v_star := by
      simpa [hnext_eq] using hsv.2.2.2.2.2.2.1
    calc 2 ^ (d v_star + h w) * u w
        = 2 ^ d v_star * (2 ^ h w * u w) := by rw [pow_add, mul_assoc]
      _ = 2 ^ d v_star * (x w + c) := by rw [hnext_eq2]
      _ = (2 ^ d v_star * x w + c) + c * (2 ^ d v_star - 1) := by zify [h2d1]; ring
      _ = 3 ^ h v_star * u v_star + c * (2 ^ d v_star - 1) := by rw [hsv_eq]
  have hp3 : Nat.Prime 3 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp3⟩
  have hnd2_pow : ¬ 3 ∣ 2 ^ (d v_star + h w) := fun h3 => by
    have hdv : 3 ∣ 2 := hp3.dvd_of_dvd_pow h3
    omega
  have huw_ne : u w ≠ 0 := by have := hnext.2.2.1; omega
  have hpow_ne : 2 ^ (d v_star + h w) ≠ 0 := by positivity
  have hlhs_val : padicValNat 3 (2 ^ (d v_star + h w) * u w) = padicValNat 3 (u w) := by
    rw [vlte_padicValNat3_mul hpow_ne huw_ne, vlte_padicValNat3_zero_of_not_dvd hnd2_pow, zero_add]
  let A : ℕ := 3 ^ h v_star * u v_star
  let B : ℕ := c * (2 ^ d v_star - 1)
  have hA_ne : A ≠ 0 := by dsimp [A]; have := hsv.2.2.1; positivity
  have h2d_ge2 : 2 ≤ 2 ^ d v_star := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hsv.2.1)
  have hsub_ne : 2 ^ d v_star - 1 ≠ 0 := by omega
  have hc_ne : c ≠ 0 := by have := hp.1; omega
  have hB_ne : B ≠ 0 := Nat.mul_ne_zero hc_ne hsub_ne
  have hvA : padicValNat 3 A = h v_star + padicValNat 3 (u v_star) :=
    vlte_padicValNat_three_pow_mul hsv.2.2.1
  have hnd_c : ¬ 3 ∣ c := fun h3 => hp.2.2.1 (Nat.mod_eq_zero_of_dvd h3)
  have hev : Even (d v_star) := by
    by_contra hodd
    have hnd_sub : ¬ 3 ∣ (2 ^ d v_star - 1) := fun h3 =>
      hodd ((padicValNat_three_two_pow_sub_one hsv.2.1).1.mp h3)
    have hnd_B : ¬ 3 ∣ B := fun h3 => by
      rcases hp3.dvd_mul.mp h3 with h3c | h3s
      · exact hnd_c h3c
      · exact hnd_sub h3s
    have hvB0 : padicValNat 3 B = 0 := vlte_padicValNat3_zero_of_not_dvd hnd_B
    have hlt_BA : padicValNat 3 B < padicValNat 3 A := by rw [hvB0, hvA]; have := hsv.1; omega
    have hsum0 : padicValNat 3 (B + A) = 0 := by
      rw [vlte_padicValNat_add_eq_left hB_ne hA_ne hlt_BA, hvB0]
    have hAB_eq : B + A = 2 ^ (d v_star + h w) * u w := by dsimp [A, B]; linarith only [htrans_nat]
    rw [hAB_eq, hlhs_val] at hsum0
    omega
  let k := d v_star / 2
  have hdk : d v_star = 2 * k := by
    rcases hev with ⟨r, hr⟩
    dsimp [k]; omega
  have hk1 : 1 ≤ k := by have := hsv.2.1; omega
  have hv_sub : padicValNat 3 (2 ^ d v_star - 1) = 1 + padicValNat 3 k :=
    (padicValNat_three_two_pow_sub_one hsv.2.1).2 k hk1 hdk
  have hvB : padicValNat 3 B = 1 + padicValNat 3 k := by
    dsimp [B]
    rw [vlte_padicValNat3_mul hc_ne hsub_ne, vlte_padicValNat3_zero_of_not_dvd hnd_c, zero_add, hv_sub]
  have hneq_AB : padicValNat 3 A ≠ padicValNat 3 B := fun heq => by
    apply hnores v_star hv_star
    refine ⟨hev, ?_⟩
    change h v_star + padicValNat 3 (u v_star) = 1 + padicValNat 3 k
    rw [← hvA, ← hvB, heq]
  have hsum_AB : padicValNat 3 (A + B) = padicValNat 3 (u w) := by
    have hAB_eq : A + B = 2 ^ (d v_star + h w) * u w := by dsimp [A, B]; exact htrans_nat.symm
    rw [hAB_eq, hlhs_val]
  have hle_B : padicValNat 3 (u w) ≤ 1 + padicValNat 3 k := by
    rcases lt_or_gt_of_ne hneq_AB with hlt | hgt_v
    · have h1 := vlte_padicValNat_add_eq_left hA_ne hB_ne hlt
      rw [hsum_AB] at h1
      rw [h1, ← hvB]
      exact hlt.le
    · have h1 := vlte_padicValNat_add_eq_left hB_ne hA_ne hgt_v
      rw [Nat.add_comm B A, hsum_AB] at h1
      rw [h1, hvB]
  have hle_k : padicValNat 3 (u w) - 1 ≤ padicValNat 3 k := by omega
  have hdvd_k : 3 ^ (padicValNat 3 (u w) - 1) ∣ k :=
    (Nat.pow_dvd_pow 3 hle_k).trans (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 k)
  have hdvd_d : 2 * 3 ^ (padicValNat 3 (u w) - 1) ∣ d v_star := by
    rw [hdk]; exact mul_dvd_mul_left 2 hdvd_k
  have hle_d : 2 * 3 ^ (padicValNat 3 (u w) - 1) ≤ d v_star := Nat.le_of_dvd hsv.2.1 hdvd_d
  have hsum_d_eq : ∑ z ∈ V, d z = P - m := by
    have hadd : ∑ z ∈ V, (h z + d z) = ∑ z ∈ V, h z + ∑ z ∈ V, d z := Finset.sum_add_distrib
    rw [hsum_hd, hsum_h] at hadd
    omega
  have hd_le_Pm : d v_star ≤ P - m := by
    rw [← hsum_d_eq]
    exact Finset.single_le_sum (fun z _ => Nat.zero_le (d z)) hv_star
  exact ⟨v_star, hv_star, hdvd_d, hle_d, hd_le_Pm⟩

/-- **Exact `3`-Adic Modular Valley Coupling (`Track 46C`):**
For every `v ∈ V`, `3^(h v) ∣ 2^(d v) * x (nextV v) + c` (eliminating `u v`). -/
theorem valley_transition_three_pow_div_coupling {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    ∃ h d : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
      Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
      (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 3 ^ h v ∣ 2 ^ d v * x (nextV v) + c) := by
  intro hm V
  rcases exact_valley_two_adic_factorisation_and_peak_coupling x a hp hgt with
    ⟨h, d, u, nextV, hbij, _, _, _, hv_all, _, _, _⟩
  exact ⟨h, d, nextV, hbij, fun v hv =>
    let hsv := hv_all v hv
    ⟨hsv.1, hsv.2.1, u v, hsv.2.2.2.2.2.2.1⟩⟩

end CollatzAnalytic.ValleyHarmonicLowCoreAndThreeAdicResonanceCore

-- APAF Bioinformatics | ValleyHarmonicLowCoreAndThreeAdicResonanceCore.lean | Approved | 2026-12-13

