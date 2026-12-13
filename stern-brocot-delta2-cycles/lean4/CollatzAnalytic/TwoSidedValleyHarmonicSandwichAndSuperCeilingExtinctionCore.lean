/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ValleyHarmonicLowCoreAndThreeAdicResonanceCore

/-!
# Two-Sided Valley-Harmonic Sandwich & One-Step Super-Ceiling Extinction (`Track 47C`)

Advances Track 46C (`ValleyHarmonicLowCoreAndThreeAdicResonanceCore.lean`) on primitive `c = 1`
affine Syracuse cycles (`∀ t, 1 < x t`) across three unconditional theorems:
1. **Two-Sided Valley-Harmonic Sandwich (`c1_two_sided_valley_harmonic_sandwich_and_convergent_repulsion`):**
   `(1 / 2) ∑_{v ∈ V} 1 / (x v + 1) ≤ P log 2 - m log 3 < ∑_{v ∈ V} 1 / x v`, and since every
   minimal cycle value lies in `V`, `(1 / (2 * (P log 2 - m log 3))) ≤ x t + 1` at EVERY index `t`.
2. **One-Step Super-Ceiling Extinction (`unconditional_super_ceiling_one_step_extinction`):**
   Every step obeys `2^(a k) < x k`, ruling out super-ceiling transitions `x k ≤ 2^(a k)` and
   enforcing `(a k : ℝ) < Real.logb 2 (x k : ℝ)` at every step.
3. **Low-Core `3`-Adic Valuation Cap (`c1_low_core_unconditional_three_adic_valuation_cap`):**
   Pairs the two-sided valley-harmonic convergent repulsion with the `κ = 9` Wu-Baker two-log
   measure to produce a low-core valley `w ∈ V` with `x w < C₉ * |V| * P^9`, `2^(h w) < C₉ * |V| * P^9 + 1`,
   `1 / (2 * (P log 2 - m log 3)) ≤ x w + 1`, and `3^(h v) ≤ 2^(d v) * x (nextV v) + 1`.
-/

namespace CollatzAnalytic.TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore
open CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore
open CollatzAnalytic.MultiValleyCoreDiversityFinitenessAndThreeAdicLTECore
open CollatzAnalytic.GlobalValleyTransitivityAndBudgetCore
open CollatzAnalytic.GlobalValleyBudgetCrashAndRegimeTwoCoreInjectivityCore
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.ValleyLTEResonanceAndCompressedProductCore
open CollatzAnalytic.ValleyHarmonicLowCoreAndThreeAdicResonanceCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore

/-! ## 1. Cycle Minimum Membership in `cycleValleys` & Two-Sided Valley Sandwich -/

private lemma tsh_cycle_min_mem_valleys {m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (hgt : ∀ t : Fin m, 1 < x t)
    (t_min : Fin m) (htmin : ∀ t : Fin m, x t_min ≤ x t) :
    t_min ∈ cycleValleys hp.2.2.2.1 a := by
  have hm : 1 ≤ m := hp.2.2.2.1
  unfold cycleValleys; rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  let prev : Fin m := ⟨(t_min.1 + m - 1) % m, Nat.mod_lt _ hm⟩
  by_contra hlt2
  have ha1 : a prev = 1 := by
    have hge1 := (hp.2.2.2.2.2.1 prev).1
    have hlt2' : ¬ 2 ≤ a prev := hlt2
    omega
  have hnext_eq : (⟨(prev.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = t_min := by
    ext
    dsimp [prev]
    have hmod_add : (t_min.1 + m - 1) % m + 1 ≡ t_min.1 + m - 1 + 1 [MOD m] :=
      (Nat.mod_modEq (t_min.1 + m - 1) m).add_right 1
    rw [Nat.ModEq] at hmod_add
    rw [hmod_add, show t_min.1 + m - 1 + 1 = t_min.1 + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt t_min.isLt]
  have hstep := hp.2.2.2.2.2.2 prev
  rw [hnext_eq, ha1, pow_one] at hstep
  have hle_prev := htmin prev
  have hgt_min := hgt t_min
  omega

/-- **Two-Sided `c = 1` Valley-Harmonic Sandwich & Uniform Convergent Repulsion (`Track 47C`):** -/
theorem c1_two_sided_valley_harmonic_sandwich_and_convergent_repulsion {m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (hgt : ∀ t : Fin m, 1 < x t) :
    let hm := hp.2.2.2.1
    let V : Finset (Fin m) := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    0 < (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ∧
    (1 / 2 : ℝ) * ∑ v ∈ V, (1 : ℝ) / ((x v : ℝ) + 1) ≤ (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ∧
    (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 < ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) ∧
    ∀ t : Fin m, (1 : ℝ) / (2 * ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)) ≤ (x t : ℝ) + 1 := by
  intro hm V P
  rcases exact_valley_two_adic_factorisation_and_peak_coupling x a hp hgt with
    ⟨h, d, u, nextV, hbij, hneV, hsum_h, hsum_hd, hv_all, _, _, _⟩
  let y : Fin m → ℝ := fun v => ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))
  let fac : Fin m → ℝ := fun v => 1 + y v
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
    dsimp [fac, y]; rw [htrans_R]; field_simp [hu_pos.ne', hu_ne]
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
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add, ← Finset.sum_add_distrib]
        have hhd : ∑ v ∈ V, (d v + h v) = P := by simpa [add_comm] using hsum_hd
        rw [hhd]
      rw [hpow_add, hperm2, hpermu, h2sum]
    have hden : (∏ v ∈ V, ((3 : ℝ) ^ h v * (u v : ℝ))) = (3 : ℝ) ^ m * ∏ v ∈ V, (u v : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_h]
    have hu_prod_pos : (0 : ℝ) < ∏ v ∈ V, (u v : ℝ) :=
      Finset.prod_pos fun v hv => by exact_mod_cast (hv_all v hv).2.2.1
    rw [hnum, hden]; field_simp [hu_prod_pos.ne']
  have hy_pos : ∀ v ∈ V, 0 < y v := fun v hv => by
    have hsv := hv_all v hv
    have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d v := by
      exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hsv.2.1)
    have hu_pos : (0 : ℝ) < (u v : ℝ) := by exact_mod_cast hsv.2.2.1
    dsimp [y]; exact div_pos (by linarith only [h2d]) (by positivity)
  have hlog_id : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 = ∑ v ∈ V, Real.log (fac v) := by
    have hprod_ne : ∀ v ∈ V, fac v ≠ 0 := fun v hv => (by linarith only [hy_pos v hv] : 1 + y v ≠ 0)
    have hlogp := Real.log_prod hprod_ne
    rw [hprod_id, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlogp
    linarith only [hlogp]
  have hdefect_pos : 0 < (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
    rw [hlog_id]
    exact Finset.sum_pos (fun v hv => Real.log_pos (by linarith only [hy_pos v hv])) hneV
  have hlow_pt : ∀ v ∈ V, (1 / 2 : ℝ) / ((x (nextV v) : ℝ) + 1) ≤ Real.log (fac v) := by
    intro v hv
    have hsv := hv_all v hv
    have hnext := hv_all (nextV v) (hbij.1 hv)
    have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d v := by
      exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hsv.2.1)
    have hu_pos : (0 : ℝ) < (3 : ℝ) ^ h v * (u v : ℝ) := by
      have : (1 : ℝ) ≤ (u v : ℝ) := by exact_mod_cast hsv.2.2.1
      positivity
    have hden_eq : (3 : ℝ) ^ h v * (u v : ℝ) + ((2 : ℝ) ^ d v - 1) =
        (2 : ℝ) ^ d v * ((x (nextV v) : ℝ) + 1) := by
      have h2d1 : 1 ≤ 2 ^ d v := Nat.one_le_pow (d v) 2 (by decide)
      have hnat : 3 ^ h v * u v + (2 ^ d v - 1) = 2 ^ d v * (x (nextV v) + 1) := by
        calc 3 ^ h v * u v + (2 ^ d v - 1)
            = (2 ^ d v * x (nextV v) + 1) + (2 ^ d v - 1) := by rw [← hsv.2.2.2.2.2.2.1]
          _ = 2 ^ d v * (x (nextV v) + 1) := by zify [h2d1]; ring
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast [h2d1] at hcast
      exact hcast
    have hu_ne : (u v : ℝ) ≠ 0 := by exact_mod_cast (by have := hsv.2.2.1; omega : u v ≠ 0)
    have hy1_eq : 1 + y v = ((2 : ℝ) ^ d v * ((x (nextV v) : ℝ) + 1)) / ((3 : ℝ) ^ h v * (u v : ℝ)) := by
      dsimp [y]; rw [← hden_eq]; field_simp [hu_pos.ne', hu_ne]
    have hlog_ge : 1 - (1 + y v)⁻¹ ≤ Real.log (1 + y v) :=
      Real.one_sub_inv_le_log_of_pos (by linarith only [hy_pos v hv])
    have hxnext_pos : (0 : ℝ) < (x (nextV v) : ℝ) + 1 := by positivity
    have hsub_eq : 1 - (1 + y v)⁻¹ = ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * ((x (nextV v) : ℝ) + 1)) := by
      rw [hy1_eq, inv_div]
      have h2d_ne : (2 : ℝ) ^ d v ≠ 0 := by positivity
      field_simp [h2d_ne, hxnext_pos.ne']
      linarith only [hden_eq]
    have hhalf_le : (1 / 2 : ℝ) / ((x (nextV v) : ℝ) + 1) ≤
        ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * ((x (nextV v) : ℝ) + 1)) := by
      rw [div_le_div_iff₀ hxnext_pos (by positivity)]
      have h21 : (2 : ℝ) ^ d v ≤ 2 * ((2 : ℝ) ^ d v - 1) := by linarith only [h2d]
      nlinarith only [h21, hxnext_pos]
    dsimp [fac]; linarith only [hhalf_le, hsub_eq, hlog_ge]
  have hlow_sum : (1 / 2 : ℝ) * ∑ v ∈ V, (1 : ℝ) / ((x v : ℝ) + 1) ≤
      (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
    have hperm : ∑ v ∈ V, (1 / 2 : ℝ) / ((x (nextV v) : ℝ) + 1) =
        ∑ v ∈ V, (1 / 2 : ℝ) / ((x v : ℝ) + 1) :=
      Finset.sum_bij (fun v _ => nextV v) (fun v hv => hbij.1 hv)
        (fun _ hv1 _ hv2 heq => hbij.2.1 hv1 hv2 heq)
        (fun w hw => let ⟨a, ha, he⟩ := hbij.2.2 hw; ⟨a, ha, he⟩) (fun _ _ => rfl)
    have hdiv_eq : ∑ v ∈ V, (1 / 2 : ℝ) / ((x v : ℝ) + 1) =
        (1 / 2 : ℝ) * ∑ v ∈ V, (1 : ℝ) / ((x v : ℝ) + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
    rw [hlog_id, ← hdiv_eq, ← hperm]
    exact Finset.sum_le_sum hlow_pt
  have hup_pt : ∀ v ∈ V, Real.log (fac v) < (1 : ℝ) / (x (nextV v) : ℝ) := by
    intro v hv
    have hsv := hv_all v hv
    have h1 : Real.log (fac v) ≤ y v := by
      have hlog := Real.log_le_sub_one_of_pos (by linarith only [hy_pos v hv] : 0 < 1 + y v)
      dsimp [fac]; linarith only [hlog]
    have hx_pos : (0 : ℝ) < (x (nextV v) : ℝ) := by
      exact_mod_cast lt_trans zero_lt_one (hgt (nextV v))
    have hu_pos : (0 : ℝ) < (3 : ℝ) ^ h v * (u v : ℝ) := by
      have : (1 : ℝ) ≤ (u v : ℝ) := by exact_mod_cast hsv.2.2.1
      positivity
    have hden_gt : (2 : ℝ) ^ d v * (x (nextV v) : ℝ) < (3 : ℝ) ^ h v * (u v : ℝ) := by
      have hcast : (2 : ℝ) ^ d v * (x (nextV v) : ℝ) + 1 = (3 : ℝ) ^ h v * (u v : ℝ) := by
        exact_mod_cast hsv.2.2.2.2.2.2.1
      linarith only [hcast]
    have hy_lt : y v < (1 : ℝ) / (x (nextV v) : ℝ) := by
      dsimp [y]
      rw [div_lt_div_iff₀ hu_pos hx_pos, one_mul]
      have hmul : ((2 : ℝ) ^ d v - 1) * (x (nextV v) : ℝ) < (2 : ℝ) ^ d v * (x (nextV v) : ℝ) := by
        nlinarith only [hx_pos]
      exact hmul.trans hden_gt
    exact h1.trans_lt hy_lt
  have hup_sum : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 < ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) := by
    have hperm : ∑ v ∈ V, (1 : ℝ) / (x (nextV v) : ℝ) = ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) :=
      Finset.sum_bij (fun v _ => nextV v) (fun v hv => hbij.1 hv)
        (fun _ hv1 _ hv2 heq => hbij.2.1 hv1 hv2 heq)
        (fun w hw => let ⟨a, ha, he⟩ := hbij.2.2 hw; ⟨a, ha, he⟩) (fun _ _ => rfl)
    rw [hlog_id, ← hperm]
    exact Finset.sum_lt_sum_of_nonempty hneV hup_pt
  have hrep : ∀ t : Fin m, (1 : ℝ) / (2 * ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)) ≤ (x t : ℝ) + 1 := by
    rcases Finset.exists_min_image Finset.univ x ⟨⟨0, hm⟩, Finset.mem_univ _⟩ with ⟨t_min, _, htmin⟩
    have ht_V : t_min ∈ V := tsh_cycle_min_mem_valleys x a hp hgt t_min fun t => htmin t (Finset.mem_univ t)
    have hsingle : (1 : ℝ) / ((x t_min : ℝ) + 1) ≤ ∑ v ∈ V, (1 : ℝ) / ((x v : ℝ) + 1) :=
      Finset.single_le_sum (f := fun v : Fin m => (1 : ℝ) / ((x v : ℝ) + 1)) (fun v _ => by positivity) ht_V
    have hmin_bd : (1 : ℝ) / (2 * ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)) ≤ (x t_min : ℝ) + 1 := by
      have hle : (1 : ℝ) / ((x t_min : ℝ) + 1) ≤ 2 * ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) := by
        linarith only [hsingle, hlow_sum]
      have hx1_pos : (0 : ℝ) < (x t_min : ℝ) + 1 := by positivity
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hx1_pos] at hle
      linarith only [hle]
    intro t
    have hxt : (x t_min : ℝ) + 1 ≤ (x t : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (htmin t (Finset.mem_univ t)) 1
    exact hmin_bd.trans hxt
  exact ⟨hdefect_pos, hlow_sum, hup_sum, hrep⟩

/-! ## 2. Unconditional One-Step Super-Ceiling Extinction -/

/-- **Unconditional One-Step Super-Ceiling Extinction (`Track 47C`):** -/
theorem unconditional_super_ceiling_one_step_extinction {m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (hgt : ∀ t : Fin m, 1 < x t) :
    ∀ k : Fin m,
      2 ^ (a k) < x k ∧
      ¬ (x k ≤ 2 ^ (a k)) ∧
      (a k : ℝ) < Real.logb 2 (x k : ℝ) := by
  have hm : 1 ≤ m := hp.2.2.2.1
  intro k
  let nxt : Fin m := ⟨(k.1 + 1) % m, Nat.mod_lt _ hm⟩
  have hstep : 2 ^ (a k) * x nxt = 3 * x k + 1 := hp.2.2.2.2.2.2 k
  have hnxt_gt : 1 < x nxt := hgt nxt
  have hnxt_odd : x nxt % 2 = 1 := (hp.2.2.2.2.2.1 nxt).2.1
  have hnxt_ge3 : 3 ≤ x nxt := by omega
  have h3mul : 3 * 2 ^ (a k) ≤ 3 * x k + 1 := by nlinarith only [hnxt_ge3, hstep]
  have hle_pow : 2 ^ (a k) ≤ x k := by omega
  have ha1 : 1 ≤ a k := (hp.2.2.2.2.2.1 k).1
  have h2pow_even : 2 ^ (a k) % 2 = 0 := by
    have : 2 ∣ 2 ^ (a k) := dvd_pow_self 2 (by omega)
    omega
  have hxk_odd : x k % 2 = 1 := (hp.2.2.2.2.2.1 k).2.1
  have hlt : 2 ^ (a k) < x k := by omega
  have hlog : (a k : ℝ) < Real.logb 2 (x k : ℝ) := by
    have hxk_pos : (0 : ℝ) < (x k : ℝ) := by exact_mod_cast lt_trans zero_lt_one (hgt k)
    refine (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hxk_pos).mpr ?_
    rw [show (2 : ℝ) ^ (a k : ℝ) = ((2 ^ (a k) : ℕ) : ℝ) by norm_num]
    exact_mod_cast hlt
  exact ⟨hlt, fun hle => by omega, hlog⟩

/-! ## 3. Unconditional Low-Core `3`-Adic Valuation Cap -/

/-- **Low-Core `3`-Adic Valuation Cap (`Track 47C`):** -/
theorem c1_low_core_unconditional_three_adic_valuation_cap {m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (hgt : ∀ t : Fin m, 1 < x t) :
    let hm := hp.2.2.2.1
    let V : Finset (Fin m) := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m, ∃ C₉ : ℝ,
      0 < C₉ ∧ HasTwoLogMeasure 9 C₉ ∧
      (1 : ℝ) / (C₉ * (P : ℝ) ^ 9) ≤ (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ∧
      (∀ v ∈ V, 3 ^ (h v) ≤ 2 ^ (d v) * x (nextV v) + 1 ∧ 2 ^ (h v) ≤ x v + 1) ∧
      ∃ w ∈ V,
        (x w : ℝ) < C₉ * (V.card : ℝ) * (P : ℝ) ^ 9 ∧
        (1 : ℝ) / (2 * ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)) ≤ (x w : ℝ) + 1 ∧
        (2 ^ (h w) : ℝ) < C₉ * (V.card : ℝ) * (P : ℝ) ^ 9 + 1 := by
  intro hm V P
  rcases Finset.exists_min_image Finset.univ x ⟨⟨0, hm⟩, Finset.mem_univ _⟩ with ⟨t_min, _, htmin⟩
  have hxmin1 : 1 ≤ x t_min := le_of_lt (hgt t_min)
  have hxmin_all : ∀ t : Fin m, x t_min ≤ x t := fun t => htmin t (Finset.mem_univ t)
  rcases exact_valley_two_adic_factorisation_and_peak_coupling x a hp hgt with
    ⟨h, d, u, nextV, hbij, hneV, _, _, hv_all, _, _, _⟩
  rcases c1_valley_harmonic_defect_and_low_core_dominance x a hp hgt (x t_min) hxmin1 hxmin_all with
    ⟨_, _, _, _, C₉, _, _, hC9_pos, hmeas, hwu, _, _, _⟩
  rcases c1_two_sided_valley_harmonic_sandwich_and_convergent_repulsion x a hp hgt with
    ⟨hdef_pos, _, hup_sand, hrep⟩
  have hP_pos : (0 : ℝ) < (P : ℝ) := by
    rcases hneV with ⟨v₀, _⟩
    have : 1 ≤ P := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v₀) |>.trans'
      (hp.2.2.2.2.2.1 v₀).1
    exact_mod_cast this
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hneV
  have hlow_exists : ∃ w ∈ V, (x w : ℝ) < C₉ * (V.card : ℝ) * (P : ℝ) ^ 9 := by
    by_contra hnot
    push_neg at hnot
    have hsum_le : ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) ≤
        ∑ _v ∈ V, (1 : ℝ) / (C₉ * (V.card : ℝ) * (P : ℝ) ^ 9) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have _hv_pos : (0 : ℝ) < (x v : ℝ) := by exact_mod_cast lt_trans zero_lt_one (hgt v)
      exact one_div_le_one_div_of_le (by positivity) (hnot v hv)
    have hconst : ∑ _v ∈ V, (1 : ℝ) / (C₉ * (V.card : ℝ) * (P : ℝ) ^ 9) =
        (1 : ℝ) / (C₉ * (P : ℝ) ^ 9) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp [hC9_pos.ne', hV_pos.ne', hP_pos.ne']
    linarith only [hwu, hup_sand, hsum_le, hconst]
  rcases hlow_exists with ⟨w, hwV, hxw_lt⟩
  have hv_caps : ∀ v ∈ V, 3 ^ (h v) ≤ 2 ^ (d v) * x (nextV v) + 1 ∧ 2 ^ (h v) ≤ x v + 1 := by
    intro v hv
    have hsv := hv_all v hv
    have hu1 : 1 ≤ u v := hsv.2.2.1
    have h1 : 3 ^ h v ≤ 2 ^ d v * x (nextV v) + 1 := by
      calc 3 ^ h v ≤ 3 ^ h v * u v := Nat.le_mul_of_pos_right _ hu1
        _ = 2 ^ d v * x (nextV v) + 1 := hsv.2.2.2.2.2.2.1.symm
    have h2 : 2 ^ h v ≤ x v + 1 := by
      calc 2 ^ h v ≤ 2 ^ h v * u v := Nat.le_mul_of_pos_right _ hu1
        _ = x v + 1 := hsv.2.2.2.2.2.1.symm
    exact ⟨h1, h2⟩
  refine ⟨h, d, u, nextV, C₉, hC9_pos, hmeas, hwu, hv_caps, w, hwV, hxw_lt, hrep w, ?_⟩
  have h2hw : (2 ^ (h w) : ℝ) ≤ (x w : ℝ) + 1 := by exact_mod_cast (hv_caps w hwV).2
  linarith only [h2hw, hxw_lt]

end CollatzAnalytic.TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore

-- APAF Bioinformatics | TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore.lean | Approved | 2026-12-13
