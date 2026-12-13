/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ArbitrarySpreadWeightLockAndBandSplitHarmonicBase

/-!
# Dual-Arc Tall-Excursion Quadratic Pinsker Collapse (`Track 52B` Part 2)

Closes the second half of `DE-0120` by handling tall-excursion primitive cycles outside the
bounded-spread envelope of `ArbitrarySpreadWeightLockAndBandSplitHarmonicBase`:

1. **`dual_arc_balanced_quadratic_pinsker_deficit`:** Using `binEntropyDeriv (log 2 / log 3) < 0`
   and `quadratic_kl_divergence_lower_bound_on_skewed_segments`, every partition `(S₁ + S₂, H₁ + H₂)`
   with `H₁ ≥ p₀ * S₁ + Δ` (`p₀ * S ≤ H`, `Δ ≥ 0`) suffers at least `(2 / log 2) * Δ ^ 2 / S`
   quadratic Pinsker entropy deficit below `S * H₂(p₀)`.
2. **`scale_matched_cycle_dual_arc_tall_excursion_pinsker_collapse`:** For any primitive scale-matched
   affine Syracuse cycle with `2 ≤ |V|`, the `valley_carry_product_and_dual_arc_return_inequality`
   descent arc `P_down` has skew `p₀ * S_down - H_down > log_3((x_max + c) / (x_min + c))`, forcing
   the quadratic Pinsker entropy deficit `(2 / log 2) * (log_3((x_max + c)/(x_min + c)))^2 / P`.
3. **`scale_matched_spread_pinsker_dichotomy`:** Couples `all_slice_arbitrary_spread_superlinear_weight_lock`
   (when `∀ t, x t ≤ 2 * M_sp ^ 2 * x v_min`) with the universal `(2 / log 2) * Δ_M ^ 2 / P` two-arc
   Pinsker entropy deficit whenever any iterate exceeds `2 * M_sp ^ 2 * x v_min` (either via valley
   excursion `(P_up, P_down)` or via an `a = 1` climb segment `(B_climb, B_rem)`).
-/

namespace CollatzAnalytic.DualArcTallExcursionPinskerCollapseCore

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.SharpEntropyValleyAndCarryModes
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ValleyCarryProductDualArcAndF2SteinerSeparationCore
open CollatzAnalytic.ArbitrarySpreadWeightLockAndBandSplitHarmonicBase

/-! ## 1. Dual-Arc Quadratic Pinsker Deficit (`binEntropyDeriv (log 2 / log 3) < 0`) -/

lemma p0_between_half_and_one :
    (1 / 2 : ℝ) < Real.log 2 / Real.log 3 ∧ Real.log 2 / Real.log 3 < 1 := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨?_, (div_lt_one hl3).mpr (Real.log_lt_log (by norm_num) (by norm_num))⟩
  have hlog3_lt : Real.log 3 < 2 * Real.log 2 := by
    have hlt : Real.log (3 : ℝ) < Real.log ((2 : ℝ) ^ 2) := Real.log_lt_log (by norm_num) (by norm_num)
    rwa [Real.log_pow, Nat.cast_ofNat] at hlt
  rw [lt_div_iff₀ hl3]; linarith

lemma binEntropyDeriv_p0_neg :
    binEntropyDeriv (Real.log 2 / Real.log 3) < 0 := by
  have hp := p0_between_half_and_one
  have h1p : 0 < 1 - Real.log 2 / Real.log 3 := by linarith
  have hlt : Real.log (1 - Real.log 2 / Real.log 3) < Real.log (Real.log 2 / Real.log 3) :=
    Real.log_lt_log h1p (by linarith)
  unfold binEntropyDeriv
  exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (Real.log_pos (by norm_num))

private lemma single_arc_kl_mul_le (p₀ : ℝ) (hp0 : p₀ ∈ Set.Ioo (0 : ℝ) 1)
    {S H : ℕ} (hS : 1 ≤ S) (hHS : H ≤ S) :
    (S : ℝ) * binEntropy ((H : ℝ) / (S : ℝ)) ≤
      (S : ℝ) * binEntropy p₀ + ((H : ℝ) - p₀ * (S : ℝ)) * binEntropyDeriv p₀ -
        (2 / Real.log 2) * ((H : ℝ) - p₀ * (S : ℝ)) ^ 2 / (S : ℝ) := by
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hmem : (H : ℝ) / (S : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hSr.le, (div_le_one hSr).mpr (by exact_mod_cast hHS)⟩
  have hkl := quadratic_kl_divergence_lower_bound_on_skewed_segments p₀ ((H : ℝ) / (S : ℝ)) hp0 hmem
  have hmul := mul_le_mul_of_nonneg_left hkl hSr.le
  have heq1 : (S : ℝ) * ((2 / Real.log 2) * ((H : ℝ) / (S : ℝ) - p₀) ^ 2) =
      (2 / Real.log 2) * ((H : ℝ) - p₀ * (S : ℝ)) ^ 2 / (S : ℝ) := by field_simp [hSr.ne']
  have heq2 : (S : ℝ) * (binEntropy p₀ - binEntropy ((H : ℝ) / (S : ℝ)) +
      ((H : ℝ) / (S : ℝ) - p₀) * binEntropyDeriv p₀) =
      (S : ℝ) * binEntropy p₀ - (S : ℝ) * binEntropy ((H : ℝ) / (S : ℝ)) +
        ((H : ℝ) - p₀ * (S : ℝ)) * binEntropyDeriv p₀ := by field_simp [hSr.ne']
  linarith

private lemma two_arc_kl_deficit_from_skew
    {S S₁ S₂ H H₁ H₂ : ℕ} (hS_eq : S = S₁ + S₂) (hH_eq : H = H₁ + H₂)
    (hS1 : 1 ≤ S₁) (hS2 : 1 ≤ S₂) (hH1S1 : H₁ ≤ S₁) (hH2S2 : H₂ ≤ S₂)
    {Δ : ℝ} (hΔ_sq : Δ ^ 2 ≤ ((H₁ : ℝ) - (Real.log 2 / Real.log 3) * (S₁ : ℝ)) ^ 2) :
    let p₀ := Real.log 2 / Real.log 3
    (S₁ : ℝ) * binEntropy ((H₁ : ℝ) / (S₁ : ℝ)) + (S₂ : ℝ) * binEntropy ((H₂ : ℝ) / (S₂ : ℝ)) ≤
      (S : ℝ) * binEntropy p₀ + ((H : ℝ) - p₀ * (S : ℝ)) * binEntropyDeriv p₀ -
        (2 / Real.log 2) * (Δ ^ 2 / (S : ℝ)) := by
  intro p₀
  have hp0_mem : p₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [p0_between_half_and_one.1], p0_between_half_and_one.2⟩
  have hk1 := single_arc_kl_mul_le p₀ hp0_mem hS1 hH1S1
  have hk2 := single_arc_kl_mul_le p₀ hp0_mem hS2 hH2S2
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS1_pos : (0 : ℝ) < (S₁ : ℝ) := by exact_mod_cast (by omega : 0 < S₁)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hS1_le_S : (S₁ : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : S₁ ≤ S)
  have hpen1 : (2 / Real.log 2) * (Δ ^ 2 / (S : ℝ)) ≤
      (2 / Real.log 2) * ((H₁ : ℝ) - p₀ * (S₁ : ℝ)) ^ 2 / (S₁ : ℝ) := by
    have hdiv_le : Δ ^ 2 / (S : ℝ) ≤ ((H₁ : ℝ) - p₀ * (S₁ : ℝ)) ^ 2 / (S₁ : ℝ) :=
      (div_le_div_of_nonneg_right hΔ_sq hS_pos.le).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hS1_pos hS1_le_S)
    have hmul := mul_le_mul_of_nonneg_left hdiv_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl2_pos.le)
    exact hmul.trans_eq (by ring)
  have hpen2 : 0 ≤ (2 / Real.log 2) * ((H₂ : ℝ) - p₀ * (S₂ : ℝ)) ^ 2 / (S₂ : ℝ) := by positivity
  have hS_r : (S : ℝ) = (S₁ : ℝ) + (S₂ : ℝ) := by exact_mod_cast hS_eq
  have hH_r : (H : ℝ) = (H₁ : ℝ) + (H₂ : ℝ) := by exact_mod_cast hH_eq
  have hcent : (S₁ : ℝ) * binEntropy p₀ + (S₂ : ℝ) * binEntropy p₀ = (S : ℝ) * binEntropy p₀ := by rw [hS_r]; ring
  have hcomb : ((H₁ : ℝ) - p₀ * (S₁ : ℝ)) * binEntropyDeriv p₀ +
      ((H₂ : ℝ) - p₀ * (S₂ : ℝ)) * binEntropyDeriv p₀ =
      ((H : ℝ) - p₀ * (S : ℝ)) * binEntropyDeriv p₀ := by rw [hH_r, hS_r]; ring
  linarith

/-- **Dual-Arc Quadratic Pinsker Deficit (`Track 52B`):**
Whenever `(S, H) = (S₁ + S₂, H₁ + H₂)` satisfies `p₀ * S ≤ H` (`p₀ = log 2 / log 3`) and one arc
`S₁` has positive slope skew `p₀ * S₁ + Δ ≤ H₁` (`Δ ≥ 0`), the total two-arc binary entropy drops
by at least `(2 / log 2) * Δ ^ 2 / S` below `S * H₂(p₀)`. -/
theorem dual_arc_balanced_quadratic_pinsker_deficit
    {S S₁ S₂ H H₁ H₂ : ℕ} (hS_eq : S = S₁ + S₂) (hH_eq : H = H₁ + H₂)
    (hS1 : 1 ≤ S₁) (hS2 : 1 ≤ S₂) (hH1S1 : H₁ ≤ S₁) (hH2S2 : H₂ ≤ S₂)
    {δ Δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ (H : ℝ) - (Real.log 2 / Real.log 3) * (S : ℝ))
    (hΔ0 : 0 ≤ Δ) (hΔ_skew : (Real.log 2 / Real.log 3) * (S₁ : ℝ) + Δ ≤ (H₁ : ℝ)) :
    let p₀ := Real.log 2 / Real.log 3
    (S₁ : ℝ) * binEntropy ((H₁ : ℝ) / (S₁ : ℝ)) + (S₂ : ℝ) * binEntropy ((H₂ : ℝ) / (S₂ : ℝ)) ≤
      (S : ℝ) * binEntropy p₀ - (2 / Real.log 2) * (Δ ^ 2 / (S : ℝ)) := by
  intro p₀
  have hsq : Δ ^ 2 ≤ ((H₁ : ℝ) - p₀ * (S₁ : ℝ)) ^ 2 := by
    have h1 : Δ ≤ (H₁ : ℝ) - p₀ * (S₁ : ℝ) := by linarith
    nlinarith
  have hbase := two_arc_kl_deficit_from_skew hS_eq hH_eq hS1 hS2 hH1S1 hH2S2 hsq
  have hslope_le : ((H : ℝ) - p₀ * (S : ℝ)) * binEntropyDeriv p₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hδ0.trans hδ_le) binEntropyDeriv_p0_neg.le
  linarith

/-! ## 2. Tall-Excursion Dual-Arc Collapse & Unified Spread-Pinsker Dichotomy -/

/-- **Scale-Matched Dual-Arc Tall-Excursion Pinsker Collapse (`Track 52B`):**
For every primitive scale-matched affine cycle `IsPrimitiveAffineSyracuseCycle c m x a`
(`∀ t, c < x t`) with at least `2` valleys (`2 ≤ |V|`), the descent arc `P_down` has skew
`p₀ * S_down - H_down > Δ_arc = log_3((x_max + c) / (x_min + c)) > 0`, forcing the exact two-arc
Pinsker entropy deficit `(2 / log 2) * Δ_arc ^ 2 / P` below `P * H₂(p₀) + (m - p₀ * P) * H₂'(p₀)`. -/
theorem scale_matched_cycle_dual_arc_tall_excursion_pinsker_collapse
    {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a)
    (hgt : ∀ t : Fin m, c < x t) (hV2 : 2 ≤ (cycleValleys hp.2.2.2.1 a).card) :
    let hm := hp.2.2.2.1; let V := cycleValleys hm a; let P := ∑ t : Fin m, a t
    let p₀ := Real.log 2 / Real.log 3
    ∃ P_up P_down : Finset (Fin m), ∃ v_min ∈ V, ∃ v_max ∈ V,
      Disjoint P_up P_down ∧ P_up ∪ P_down = V ∧ P_up.Nonempty ∧ P_down.Nonempty ∧
      (∀ v ∈ V, x v_min ≤ x v ∧ x v ≤ x v_max) ∧ x v_min < x v_max ∧
      let H_up := ∑ v ∈ P_up, (valley_carry_product_and_dual_arc_return_inequality x a hp hgt).choose v
      let S_up := ∑ v ∈ P_up, ((valley_carry_product_and_dual_arc_return_inequality x a hp hgt).choose v +
        (valley_carry_product_and_dual_arc_return_inequality x a hp hgt).choose_spec.choose v)
      let H_down := ∑ v ∈ P_down, (valley_carry_product_and_dual_arc_return_inequality x a hp hgt).choose v
      let S_down := ∑ v ∈ P_down, ((valley_carry_product_and_dual_arc_return_inequality x a hp hgt).choose v +
        (valley_carry_product_and_dual_arc_return_inequality x a hp hgt).choose_spec.choose v)
      let Δ_arc := Real.log (((x v_max : ℝ) + (c : ℝ)) / ((x v_min : ℝ) + (c : ℝ))) / Real.log 3
      0 < Δ_arc ∧ Δ_arc < p₀ * (S_down : ℝ) - (H_down : ℝ) ∧
      (S_up : ℝ) * binEntropy ((H_up : ℝ) / (S_up : ℝ)) +
        (S_down : ℝ) * binEntropy ((H_down : ℝ) / (S_down : ℝ)) ≤
        (P : ℝ) * binEntropy p₀ + ((m : ℝ) - p₀ * (P : ℝ)) * binEntropyDeriv p₀ -
          (2 / Real.log 2) * (Δ_arc ^ 2 / (P : ℝ)) := by
  intro hm V P p₀
  set hex := valley_carry_product_and_dual_arc_return_inequality x a hp hgt
  set h := hex.choose; set d := hex.choose_spec.choose
  obtain ⟨_, _, _, hv_spec, hsum_h, hsum_hd, _, hsplit⟩ := hex.choose_spec.choose_spec
  rcases hsplit hV2 with ⟨P_up, P_down, v_min, hv_min, v_max, hv_max, hdisj, hunion, hne_up, hne_dn,
    hminmax, hv_lt, _, hlog_lt⟩
  refine ⟨P_up, P_down, v_min, hv_min, v_max, hv_max, hdisj, hunion, hne_up, hne_dn, hminmax, hv_lt, ?_⟩
  intro H_up S_up H_down S_down Δ_arc
  have hH_sum : H_down + H_up = m := by
    calc H_down + H_up = ∑ v ∈ P_down ∪ P_up, h v := (Finset.sum_union hdisj.symm).symm
      _ = ∑ v ∈ cycleValleys hm a, h v := by rw [Finset.union_comm, hunion]
      _ = m := hsum_h
  have hS_sum : S_down + S_up = P := by
    calc S_down + S_up = ∑ v ∈ P_down ∪ P_up, (h v + d v) := (Finset.sum_union hdisj.symm).symm
      _ = ∑ v ∈ cycleValleys hm a, (h v + d v) := by rw [Finset.union_comm, hunion]
      _ = P := hsum_hd
  have hSub_up : P_up ⊆ V := fun v hv => by change v ∈ cycleValleys hm a; rw [← hunion]; exact Finset.mem_union_left _ hv
  have hSub_dn : P_down ⊆ V := fun v hv => by change v ∈ cycleValleys hm a; rw [← hunion]; exact Finset.mem_union_right _ hv
  have hHup_le : H_up ≤ S_up := Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _
  have hHdn_le : H_down ≤ S_down := Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _
  have hSup1 : 1 ≤ S_up := by
    rcases hne_up with ⟨v₀, hv₀⟩
    exact le_trans (hv_spec v₀ (hSub_up hv₀)).1 ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv₀).trans hHup_le)
  have hSdn1 : 1 ≤ S_down := by
    rcases hne_dn with ⟨v₀, hv₀⟩
    exact le_trans (hv_spec v₀ (hSub_dn hv₀)).1 ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv₀).trans hHdn_le)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hden_pos : (0 : ℝ) < (x v_min : ℝ) + (c : ℝ) := by exact_mod_cast (by have := hgt v_min; omega : 0 < x v_min + c)
  have hratio_gt1 : 1 < ((x v_max : ℝ) + (c : ℝ)) / ((x v_min : ℝ) + (c : ℝ)) :=
    (one_lt_div hden_pos).mpr (by exact_mod_cast (by omega : x v_min + c < x v_max + c))
  have hΔ_pos : 0 < Δ_arc := div_pos (Real.log_pos hratio_gt1) hlog3_pos
  have hΔ_lt : Δ_arc < p₀ * (S_down : ℝ) - (H_down : ℝ) := by
    dsimp only [Δ_arc, p₀]; rw [div_lt_iff₀ hlog3_pos]
    have hlog' : Real.log (((x v_max : ℝ) + (c : ℝ)) / ((x v_min : ℝ) + (c : ℝ))) <
        (S_down : ℝ) * Real.log 2 - (H_down : ℝ) * Real.log 3 := hlog_lt
    have heq : (Real.log 2 / Real.log 3 * (S_down : ℝ) - (H_down : ℝ)) * Real.log 3 =
        (S_down : ℝ) * Real.log 2 - (H_down : ℝ) * Real.log 3 := by
      field_simp [hlog3_pos.ne']
    linarith [hlog', heq]
  have hsq_dn : Δ_arc ^ 2 ≤ ((H_down : ℝ) - p₀ * (S_down : ℝ)) ^ 2 := by
    have : Δ_arc ≤ p₀ * (S_down : ℝ) - (H_down : ℝ) := hΔ_lt.le
    have h1 : Δ_arc ^ 2 ≤ (p₀ * (S_down : ℝ) - (H_down : ℝ)) ^ 2 := by nlinarith
    linarith [show (p₀ * (S_down : ℝ) - (H_down : ℝ)) ^ 2 = ((H_down : ℝ) - p₀ * (S_down : ℝ)) ^ 2 by ring]
  have hbase := two_arc_kl_deficit_from_skew hS_sum.symm hH_sum.symm hSdn1 hSup1 hHdn_le hHup_le hsq_dn
  exact ⟨hΔ_pos, hΔ_lt, by rw [add_comm]; exact hbase⟩

private lemma global_min_from_valley_min {m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (_hgt : ∀ t : Fin m, 1 < x t)
    {v_min : Fin m} (hmin_V : ∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v) :
    ∀ t : Fin m, x v_min ≤ x t := by
  have hm := hp.2.2.2.1
  obtain ⟨t₀, _, ht0_min⟩ := Finset.exists_min_image Finset.univ x ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have ht0_V : t₀ ∈ cycleValleys hm a := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    set prev : Fin m := ⟨(t₀.1 + m - 1) % m, Nat.mod_lt _ hm⟩
    have hstep := hp.2.2.2.2.2.2 prev
    have hnext : (⟨(prev.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = t₀ := by
      ext; dsimp [prev]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [show t₀.1 + m - 1 + 1 = t₀.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt t₀.isLt]
    rw [hnext] at hstep
    have hge := ht0_min prev (Finset.mem_univ _)
    by_contra hlt2
    have ha1 : a prev = 1 := by have := (hp.2.2.2.2.2.1 prev).1; omega
    rw [ha1, pow_one] at hstep; omega
  intro t; exact (hmin_V t₀ ht0_V).trans (ht0_min t (Finset.mem_univ _))

private lemma bounded_spread_case_pinsker {M_sp : ℕ} (hM : 2 ≤ M_sp) {c₁ : ℝ}
    (hlock : ∀ (S x₀ x_low x_max : ℕ), 1 ≤ S → 3 ≤ x_low → iterShortcut S x₀ = x₀ →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
      (∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) →
      x_max ≤ 4 * M_sp ^ 2 * x_low →
      c₁ * (S : ℝ) ^ (1 / binEntropy (Real.log 2 / Real.log 3)) ≤ (x_low : ℝ) ∧
      c₁ * (S : ℝ) ^ (10526 / 10000 : ℝ) ≤ (x_low : ℝ))
    {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (hgt : ∀ t, 1 < x t)
    {v_min : Fin m} (hmin_all : ∀ t, x v_min ≤ x t) (hsp : ∀ t, x t ≤ 2 * M_sp ^ 2 * x v_min) :
    c₁ * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ (1 / binEntropy (Real.log 2 / Real.log 3)) ≤ (x v_min : ℝ) := by
  have hm := hp.2.2.2.1; let P := ∑ t : Fin m, a t
  let seq_a : ℕ → ℕ := fun i => a ⟨i % m, Nat.mod_lt _ hm⟩
  let seq_x : ℕ → ℕ := fun i => x ⟨i % m, Nat.mod_lt _ hm⟩
  let pref : ℕ → ℕ := fun k => ∑ i ∈ Finset.range k, seq_a i
  have hpref_m : pref m = P := by
    dsimp [pref, P, seq_a]; rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ => by simp [Nat.mod_eq_of_lt t.isLt]
  have hiter_pref : ∀ k, iterShortcut (pref k) (x ⟨0, hm⟩) = seq_x k := fun k => by
    induction k with
    | zero => simp [pref, iterShortcut, seq_x]
    | succ k ih =>
        dsimp [pref] at ih ⊢; rw [Finset.sum_range_succ, iterShortcut_add, ih]
        set idx : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
        have hstep := hp.2.2.2.2.2.2 idx
        have hnext : (⟨(idx.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ := by
          ext; dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hnext] at hstep
        simpa using (iterShortcut_affine_block (seq_a k) (seq_x k) (seq_x (k + 1)) (hp.2.2.2.2.2.1 idx).1
          (hp.2.2.2.2.2.1 idx).2.1 hstep).1 (seq_a k) (hp.2.2.2.2.2.1 idx).1 le_rfl
  have hcyc : iterShortcut P (x ⟨0, hm⟩) = x ⟨0, hm⟩ := by
    rw [← hpref_m, hiter_pref]; dsimp [seq_x]; simp [Nat.mod_self]
  have hprim : ∀ p, 1 ≤ p → p < P → iterShortcut p (x ⟨0, hm⟩) ≠ x ⟨0, hm⟩ := by
    intro p _ hpP; rw [← hpref_m] at hpP
    rcases exists_interval_lt_sum seq_a (fun i => (hp.2.2.2.2.2.1 _).1) m p hpP with ⟨k, hkm, hlo, hhi⟩
    have hj_lt : p - pref k < seq_a k := by dsimp [pref] at hlo hhi ⊢; rw [Finset.sum_range_succ] at hhi; omega
    rw [(Nat.add_sub_cancel' hlo).symm, iterShortcut_add, hiter_pref]
    set idx0 : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
    by_cases hj0 : p - pref k = 0
    · rw [hj0]; change seq_x k ≠ x ⟨0, hm⟩; intro heq
      have hk_val : k = 0 := by have := congrArg Fin.val (hp.2.2.2.2.1 heq); simpa [idx0, Nat.mod_eq_of_lt hkm] using this
      subst hk_val; have hp0 : pref 0 = 0 := by simp [pref]
      rw [hp0] at hj0; omega
    · have hstep := hp.2.2.2.2.2.2 idx0
      have hnext : (⟨(idx0.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ := by
        ext; dsimp [idx0]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hnext] at hstep
      have heven := (iterShortcut_affine_block (seq_a k) (seq_x k) (seq_x (k + 1)) (hp.2.2.2.2.2.1 idx0).1
        (hp.2.2.2.2.2.1 idx0).2.1 hstep).2 (p - pref k) (by omega) hj_lt
      intro heq; have hodd0 := (hp.2.2.2.2.2.1 ⟨0, hm⟩).2.1; rw [heq] at heven; omega
  have hbox : ∀ p < P, x v_min ≤ iterShortcut p (x ⟨0, hm⟩) ∧ iterShortcut p (x ⟨0, hm⟩) ≤ 4 * M_sp ^ 2 * x v_min := by
    intro p hpP; rw [← hpref_m] at hpP
    rcases exists_interval_lt_sum seq_a (fun i => (hp.2.2.2.2.2.1 _).1) m p hpP with ⟨k, _, hlo, hhi⟩
    have hj_lt : p - pref k < seq_a k := by dsimp [pref] at hlo hhi ⊢; rw [Finset.sum_range_succ] at hhi; omega
    rw [(Nat.add_sub_cancel' hlo).symm, iterShortcut_add, hiter_pref]
    set idx0 : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
    by_cases hj0 : p - pref k = 0
    · rw [hj0]; change x v_min ≤ seq_x k ∧ seq_x k ≤ 4 * M_sp ^ 2 * x v_min
      exact ⟨hmin_all _, (hsp _).trans (by nlinarith)⟩
    · have hstep := hp.2.2.2.2.2.2 idx0
      have hnext : (⟨(idx0.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ := by
        ext; dsimp [idx0]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hnext] at hstep
      have hval := (iterShortcut_affine_block (seq_a k) (seq_x k) (seq_x (k + 1)) (hp.2.2.2.2.2.1 idx0).1
        (hp.2.2.2.2.2.1 idx0).2.1 hstep).1 (p - pref k) (by omega) hj_lt.le
      rw [hval]
      refine ⟨le_trans (hmin_all _) (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 2) _)), ?_⟩
      have hpow_le : 2 ^ (seq_a k - (p - pref k)) * seq_x (k + 1) ≤ 2 ^ (seq_a k - 1) * seq_x (k + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      have h2_mul : 2 * (2 ^ (seq_a k - 1) * seq_x (k + 1)) = 3 * seq_x k + 1 := by
        have ha1 := (hp.2.2.2.2.2.1 idx0).1; change 1 ≤ seq_a k at ha1
        have h2a : 2 ^ seq_a k = 2 * 2 ^ (seq_a k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_add, pow_one, mul_comm]
        calc 2 * (2 ^ (seq_a k - 1) * seq_x (k + 1)) = 2 ^ seq_a k * seq_x (k + 1) := by rw [← mul_assoc, ← h2a]
          _ = 3 * seq_x k + 1 := hstep
      have hsp_k : seq_x k ≤ 2 * M_sp ^ 2 * x v_min := hsp idx0
      have hbd_4 : 3 * seq_x k + 1 ≤ 2 * (4 * M_sp ^ 2 * x v_min) := by
        have hm1 : 1 ≤ M_sp ^ 2 * x v_min := by nlinarith [hM, hgt v_min]
        nlinarith
      omega
  have hP1 : 1 ≤ P := calc 1 ≤ m := hm
    _ = ∑ _t : Fin m, 1 := by simp
    _ ≤ P := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1
  have hv_odd := (hp.2.2.2.2.2.1 v_min).2.1; have hv_gt := hgt v_min
  exact (hlock P (x ⟨0, hm⟩) (x v_min) (4 * M_sp ^ 2 * x v_min) hP1 (by omega) hcyc hprim hbox le_rfl).1

private lemma tall_valley_case_pinsker {M_sp m : ℕ} (hM : 2 ≤ M_sp)
    (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (hgt : ∀ t, 1 < x t)
    {v_min : Fin m} (hv_min : v_min ∈ cycleValleys hp.2.2.2.1 a)
    (hmin_V : ∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v)
    (hV2 : 2 ≤ (cycleValleys hp.2.2.2.1 a).card)
    {v_hi : Fin m} (hv_hi_V : v_hi ∈ cycleValleys hp.2.2.2.1 a) (hv_hi_gt : 2 * M_sp * x v_min < x v_hi) :
    let P := ∑ t : Fin m, a t; let p₀ := Real.log 2 / Real.log 3
    let Δ_M := min (Real.log (M_sp : ℝ) / Real.log 3) ((1 - p₀) * (Real.log (M_sp : ℝ) / Real.log 2))
    ∃ S₁ S₂ H₁ H₂ : ℕ, S₁ + S₂ = P ∧ H₁ + H₂ = m ∧ 1 ≤ S₁ ∧ 1 ≤ S₂ ∧ H₁ ≤ S₁ ∧ H₂ ≤ S₂ ∧
      (S₁ : ℝ) * binEntropy ((H₁ : ℝ) / (S₁ : ℝ)) + (S₂ : ℝ) * binEntropy ((H₂ : ℝ) / (S₂ : ℝ)) ≤
        (P : ℝ) * binEntropy p₀ + ((m : ℝ) - p₀ * (P : ℝ)) * binEntropyDeriv p₀ - (2 / Real.log 2) * (Δ_M ^ 2 / (P : ℝ)) := by
  intro P p₀ Δ_M
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num); have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hM_ge2_r : (2 : ℝ) ≤ (M_sp : ℝ) := by exact_mod_cast hM
  have hΔM_nn : 0 ≤ Δ_M := le_min (div_nonneg (Real.log_nonneg (by linarith)) hl3.le)
    (mul_nonneg (by linarith [p0_between_half_and_one.2]) (div_nonneg (Real.log_nonneg (by linarith)) hl2.le))
  obtain ⟨P_up, P_down, w_min, hw_min, w_max, hw_max, hdisj, hunion, hne_up, hne_dn, hminmax_w, _, hΔ0, _, hpin⟩ :=
    scale_matched_cycle_dual_arc_tall_excursion_pinsker_collapse x a hp hgt hV2
  set hex := valley_carry_product_and_dual_arc_return_inequality x a hp hgt
  set h := hex.choose; set d := hex.choose_spec.choose
  set H_up := ∑ v ∈ P_up, h v; set S_up := ∑ v ∈ P_up, (h v + d v)
  set H_down := ∑ v ∈ P_down, h v; set S_down := ∑ v ∈ P_down, (h v + d v)
  obtain ⟨_, _, _, hv_spec, hsum_h, hsum_hd, _, _⟩ := hex.choose_spec.choose_spec
  have hH_sum : H_up + H_down = m := by
    calc H_up + H_down = ∑ v ∈ P_up ∪ P_down, h v := (Finset.sum_union hdisj).symm
      _ = ∑ v ∈ cycleValleys hp.2.2.2.1 a, h v := by rw [hunion]
      _ = m := hsum_h
  have hS_sum : S_up + S_down = P := by
    calc S_up + S_down = ∑ v ∈ P_up ∪ P_down, (h v + d v) := (Finset.sum_union hdisj).symm
      _ = ∑ v ∈ cycleValleys hp.2.2.2.1 a, (h v + d v) := by rw [hunion]
      _ = P := hsum_hd
  have hHup_le : H_up ≤ S_up := Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _
  have hHdn_le : H_down ≤ S_down := Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _
  have hSub_up : P_up ⊆ cycleValleys hp.2.2.2.1 a := fun v hv => by rw [← hunion]; exact Finset.mem_union_left _ hv
  have hSub_dn : P_down ⊆ cycleValleys hp.2.2.2.1 a := fun v hv => by rw [← hunion]; exact Finset.mem_union_right _ hv
  have hSup1 : 1 ≤ S_up := by rcases hne_up with ⟨v₀, hv₀⟩; exact le_trans (hv_spec v₀ (hSub_up hv₀)).1 ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv₀).trans hHup_le)
  have hSdn1 : 1 ≤ S_down := by rcases hne_dn with ⟨v₀, hv₀⟩; exact le_trans (hv_spec v₀ (hSub_dn hv₀)).1 ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv₀).trans hHdn_le)
  have hw_min_eq : x w_min = x v_min := le_antisymm ((hminmax_w v_min hv_min).1) (hmin_V w_min hw_min)
  have hw_max_gt : 2 * M_sp * x w_min < x w_max := by rw [hw_min_eq]; exact hv_hi_gt.trans_le (hminmax_w v_hi hv_hi_V).2
  have hratio_gt : (M_sp : ℝ) < ((x w_max : ℝ) + 1) / ((x w_min : ℝ) + 1) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (x w_min : ℝ) + 1)]
    have hxmin1 : 1 ≤ x w_min := (hgt w_min).le
    exact_mod_cast (by nlinarith : M_sp * (x w_min + 1) < x w_max + 1)
  have hΔ_ge : Δ_M ≤ Real.log (((x w_max : ℝ) + 1) / ((x w_min : ℝ) + 1)) / Real.log 3 :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hratio_gt.le) hl3.le)
  have hsq_le : Δ_M ^ 2 ≤ (Real.log (((x w_max : ℝ) + 1) / ((x w_min : ℝ) + 1)) / Real.log 3) ^ 2 := by nlinarith [hΔM_nn, hΔ0]
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hpen_le : (2 / Real.log 2) * (Δ_M ^ 2 / (P : ℝ)) ≤
      (2 / Real.log 2) * ((Real.log (((x w_max : ℝ) + 1) / ((x w_min : ℝ) + 1)) / Real.log 3) ^ 2 / (P : ℝ)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq_le hP_pos.le) (div_nonneg (by norm_num) hl2.le)
  exact ⟨S_up, S_down, H_up, H_down, hS_sum, hH_sum, hSup1, hSdn1, hHup_le, hHdn_le, hpin.trans (by linarith [hpen_le])⟩

private lemma tall_climb_case_pinsker {M_sp m : ℕ} (hM : 2 ≤ M_sp)
    (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (hgt : ∀ t, 1 < x t)
    {v_min : Fin m} (hv_min : v_min ∈ cycleValleys hp.2.2.2.1 a)
    (hV_hi : ∀ v ∈ cycleValleys hp.2.2.2.1 a, x v ≤ 2 * M_sp * x v_min)
    {t_max : Fin m} (ht_max : 2 * M_sp ^ 2 * x v_min < x t_max) :
    let P := ∑ t : Fin m, a t; let p₀ := Real.log 2 / Real.log 3
    let Δ_M := min (Real.log (M_sp : ℝ) / Real.log 3) ((1 - p₀) * (Real.log (M_sp : ℝ) / Real.log 2))
    ∃ S₁ S₂ H₁ H₂ : ℕ, S₁ + S₂ = P ∧ H₁ + H₂ = m ∧ 1 ≤ S₁ ∧ 1 ≤ S₂ ∧ H₁ ≤ S₁ ∧ H₂ ≤ S₂ ∧
      (S₁ : ℝ) * binEntropy ((H₁ : ℝ) / (S₁ : ℝ)) + (S₂ : ℝ) * binEntropy ((H₂ : ℝ) / (S₂ : ℝ)) ≤
        (P : ℝ) * binEntropy p₀ + ((m : ℝ) - p₀ * (P : ℝ)) * binEntropyDeriv p₀ - (2 / Real.log 2) * (Δ_M ^ 2 / (P : ℝ)) := by
  intro P p₀ Δ_M
  have hm := hp.2.2.2.1; let V := cycleValleys hm a
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num); have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hM_ge2_r : (2 : ℝ) ≤ (M_sp : ℝ) := by exact_mod_cast hM
  have hΔM_nn : 0 ≤ Δ_M := le_min (div_nonneg (Real.log_nonneg (by linarith)) hl3.le)
    (mul_nonneg (by linarith [p0_between_half_and_one.2]) (div_nonneg (Real.log_nonneg (by linarith)) hl2.le))
  let d : ℕ := (t_max.1 + m - v_min.1) % m
  have hd_lt : d < m := Nat.mod_lt _ hm
  have hvd_eq : (⟨(v_min.1 + d) % m, Nat.mod_lt _ hm⟩ : Fin m) = t_max := by
    ext; dsimp [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show v_min.1 + (t_max.1 + m - v_min.1) = m + t_max.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt t_max.isLt]
  let K_set := (Finset.range (d + 1)).filter fun r => (⟨(v_min.1 + r) % m, Nat.mod_lt _ hm⟩ : Fin m) ∈ V
  have h0_mem : 0 ∈ K_set := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [Nat.mod_eq_of_lt v_min.isLt] using hv_min⟩
  set r_last := K_set.max' ⟨0, h0_mem⟩
  have hr_mem : r_last ∈ K_set := Finset.max'_mem K_set ⟨0, h0_mem⟩
  have hr_le_d : r_last ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
  have hr_lt_d : r_last < d := by
    by_contra hge; have hreq : r_last = d := le_antisymm hr_le_d (not_lt.mp hge)
    have ht_V : t_max ∈ V := by rw [← hvd_eq, ← hreq]; exact (Finset.mem_filter.mp hr_mem).2
    have := hV_hi t_max ht_V; have := (hgt v_min).le; nlinarith [show M_sp ≤ M_sp ^ 2 by nlinarith]
  let k := d - r_last
  have hk1 : 1 ≤ k := by omega
  have hkm : k < m := by omega
  have ha1_chain : ∀ j, j < k → a ⟨(v_min.1 + r_last + j) % m, Nat.mod_lt _ hm⟩ = 1 := fun j hjk => by
    set idx : Fin m := ⟨(v_min.1 + r_last + j) % m, Nat.mod_lt _ hm⟩
    set nxt : Fin m := ⟨(v_min.1 + r_last + (j + 1)) % m, Nat.mod_lt _ hm⟩
    have hnV : nxt ∉ V := fun hmem => by
      have heq_idx : (⟨(v_min.1 + (r_last + (j + 1))) % m, Nat.mod_lt _ hm⟩ : Fin m) = nxt := by
        ext; simp [nxt, Nat.add_assoc]
      have hmem' : (⟨(v_min.1 + (r_last + (j + 1))) % m, Nat.mod_lt _ hm⟩ : Fin m) ∈ V := by
        rw [heq_idx]; exact hmem
      have hle : r_last + (j + 1) ≤ r_last := Finset.le_max' K_set _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem'⟩)
      omega
    have ha_ge := (hp.2.2.2.2.2.1 idx).1
    by_contra hne1
    have hprev_eq : (⟨(nxt.1 + m - 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = idx := by
      ext; dsimp [nxt, idx]; rw [Nat.add_sub_assoc hm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_sub_assoc hm, show v_min.1 + r_last + (j + 1) + m - 1 = v_min.1 + r_last + j + m by omega, Nat.add_mod_right]
    exact hnV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hprev_eq]; omega⟩)
  have hx_climb : ∀ j, j ≤ k → x ⟨(v_min.1 + r_last + j) % m, Nat.mod_lt _ hm⟩ ≤ 2 ^ j * x ⟨(v_min.1 + r_last) % m, Nat.mod_lt _ hm⟩ := fun j => by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj; set s : Fin m := ⟨(v_min.1 + r_last + j) % m, Nat.mod_lt _ hm⟩; set s1 : Fin m := ⟨(v_min.1 + r_last + (j + 1)) % m, Nat.mod_lt _ hm⟩
        have hstep := hp.2.2.2.2.2.2 s
        have hs_next : (⟨(s.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = s1 := by ext; dsimp [s, s1]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        rw [hs_next, ha1_chain j (by omega), pow_one] at hstep; have := (hgt s).le
        exact (by omega : x s1 ≤ 2 * x s).trans ((Nat.mul_le_mul_left 2 (ih (by omega))).trans_eq (by rw [pow_succ', mul_assoc]))
  have ht_bd := hx_climb k le_rfl; rw [Nat.add_assoc, show r_last + k = d by omega, hvd_eq] at ht_bd
  have hv0_bd : x ⟨(v_min.1 + r_last) % m, Nat.mod_lt _ hm⟩ ≤ 2 * M_sp * x v_min := hV_hi _ (Finset.mem_filter.mp hr_mem).2
  have hM_lt_2k : M_sp < 2 ^ k := by
    have hmul : 2 * M_sp * x v_min * M_sp < 2 ^ k * (2 * M_sp * x v_min) := calc
      2 * M_sp * x v_min * M_sp = 2 * M_sp ^ 2 * x v_min := by ring
      _ < x t_max := ht_max
      _ ≤ 2 ^ k * (2 * M_sp * x v_min) := ht_bd.trans (Nat.mul_le_mul_left _ hv0_bd)
    exact Nat.lt_of_mul_lt_mul_right (by nlinarith : M_sp * (2 * M_sp * x v_min) < 2 ^ k * (2 * M_sp * x v_min))
  let B_climb : Finset (Fin m) := (Finset.range k).image fun j => ⟨(v_min.1 + r_last + j) % m, Nat.mod_lt _ hm⟩
  let B_rem : Finset (Fin m) := Finset.univ \ B_climb
  have hB_inj : Set.InjOn (fun j => (⟨(v_min.1 + r_last + j) % m, Nat.mod_lt _ hm⟩ : Fin m)) (Finset.range k : Set ℕ) := fun j₁ hj1 j₂ hj2 heq => by
    have hj1' := Finset.mem_range.mp hj1; have hj2' := Finset.mem_range.mp hj2
    have h0 : ((v_min.1 + r_last : ℕ) : ℤ) + j₁ ≡ ((v_min.1 + r_last : ℕ) : ℤ) + j₂ [ZMOD m] := by rw [Int.ModEq]; exact_mod_cast congrArg Fin.val heq
    have hdiff : (j₁ : ℤ) ≡ (j₂ : ℤ) [ZMOD m] := by simpa using Int.ModEq.sub_left ((v_min.1 + r_last : ℕ) : ℤ) h0
    rw [Int.ModEq, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hj1'.trans hkm),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hj2'.trans hkm)] at hdiff
    exact_mod_cast hdiff
  have hB_card : B_climb.card = k := by rw [Finset.card_image_of_injOn hB_inj, Finset.card_range]
  have hB_sum : ∑ s ∈ B_climb, a s = k := by
    calc ∑ s ∈ B_climb, a s = ∑ _s ∈ B_climb, 1 := Finset.sum_congr rfl fun s hs => by rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩; exact ha1_chain j (Finset.mem_range.mp hj)
      _ = k := by simp [hB_card]
  have hdisj_B : Disjoint B_climb B_rem := Finset.disjoint_left.mpr fun _ hx hs => (Finset.mem_sdiff.mp hs).2 hx
  have hunion_B : B_climb ∪ B_rem = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hS_split : k + ∑ s ∈ B_rem, a s = P := by rw [← hB_sum, ← Finset.sum_union hdisj_B, hunion_B]
  have hH_split : k + B_rem.card = m := by rw [← hB_card, ← Finset.card_union_of_disjoint hdisj_B, hunion_B, Finset.card_univ, Fintype.card_fin]
  have hRem_le : B_rem.card ≤ ∑ s ∈ B_rem, a s := calc
    B_rem.card = ∑ _s ∈ B_rem, 1 := by simp
    _ ≤ ∑ s ∈ B_rem, a s := Finset.sum_le_sum fun s _ => (hp.2.2.2.2.2.1 s).1
  have hS_sum : k + (P - k) = P := by omega
  have hH_sum : k + (m - k) = m := by omega
  have hS2_ge : 1 ≤ P - k := by omega
  have hH2_le : m - k ≤ P - k := by omega
  have hk_gt_log : Real.log (M_sp : ℝ) / Real.log 2 < (k : ℝ) := by
    have hrl := Real.log_lt_log (by positivity : (0 : ℝ) < (M_sp : ℝ)) (by exact_mod_cast hM_lt_2k : (M_sp : ℝ) < (2 : ℝ) ^ k)
    rw [Real.log_pow] at hrl; exact (div_lt_iff₀ hl2).mpr hrl
  have hΔ_sq : Δ_M ^ 2 ≤ ((k : ℝ) - p₀ * (k : ℝ)) ^ 2 := by
    have hΔ_le : Δ_M ≤ (k : ℝ) - p₀ * (k : ℝ) := by
      rw [show (k : ℝ) - p₀ * (k : ℝ) = (1 - p₀) * (k : ℝ) by ring]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hk_gt_log.le (by linarith [p0_between_half_and_one.2]))
    nlinarith [hΔM_nn]
  exact ⟨k, P - k, k, m - k, hS_sum, hH_sum, hk1, hS2_ge, le_rfl, hH2_le,
    two_arc_kl_deficit_from_skew hS_sum.symm hH_sum.symm hk1 hS2_ge le_rfl hH2_le hΔ_sq⟩

/-- **Unified Arbitrary-Spread / Tall-Excursion Pinsker Dichotomy (`Track 52B`):**
For any spread threshold `M_sp ≥ 2`, every primitive `c = 1` Syracuse cycle with `2 ≤ |V|`
satisfies **at least one** of:
1. *(Bounded spread `≤ 2 M_sp²`)* `c₁ * P ^ (1 / H₂(log₃ 2)) ≤ x v_min`, or
2. *(Tall excursion `> 2 M_sp²`)* a non-trivial two-arc partition `(S₁ + S₂ = P, H₁ + H₂ = m)`
   suffers at least `(2 / log 2) * Δ_M ^ 2 / P` quadratic Pinsker entropy deficit. -/
theorem scale_matched_spread_pinsker_dichotomy {M_sp : ℕ} (hM : 2 ≤ M_sp) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
        (∀ t : Fin m, 1 < x t) →
        let hm := hp.2.2.2.1; let V := cycleValleys hm a; let P := ∑ t : Fin m, a t
        let p₀ := Real.log 2 / Real.log 3
        let Δ_M := min (Real.log (M_sp : ℝ) / Real.log 3) ((1 - p₀) * (Real.log (M_sp : ℝ) / Real.log 2))
        ∀ v_min ∈ V, (∀ v ∈ V, x v_min ≤ x v) → 2 ≤ V.card →
        (c₁ * (P : ℝ) ^ (1 / binEntropy p₀) ≤ (x v_min : ℝ)) ∨
        (∃ S₁ S₂ H₁ H₂ : ℕ, S₁ + S₂ = P ∧ H₁ + H₂ = m ∧ 1 ≤ S₁ ∧ 1 ≤ S₂ ∧ H₁ ≤ S₁ ∧ H₂ ≤ S₂ ∧
          (S₁ : ℝ) * binEntropy ((H₁ : ℝ) / (S₁ : ℝ)) + (S₂ : ℝ) * binEntropy ((H₂ : ℝ) / (S₂ : ℝ)) ≤
            (P : ℝ) * binEntropy p₀ + ((m : ℝ) - p₀ * (P : ℝ)) * binEntropyDeriv p₀ -
              (2 / Real.log 2) * (Δ_M ^ 2 / (P : ℝ))) := by
  obtain ⟨c₁, hc1_pos, hlock⟩ := all_slice_arbitrary_spread_superlinear_weight_lock (M_sp := 4 * M_sp ^ 2) (by nlinarith)
  refine ⟨c₁, hc1_pos, fun {m} x a hp hgt => ?_⟩
  dsimp only; intro v_min hv_min hmin_V hV2
  have hmin_all := global_min_from_valley_min x a hp hgt hmin_V
  by_cases hsp : ∀ t : Fin m, x t ≤ 2 * M_sp ^ 2 * x v_min
  · exact Or.inl (bounded_spread_case_pinsker hM hlock x a hp hgt hmin_all hsp)
  · right; push Not at hsp; rcases hsp with ⟨t_max, ht_max⟩
    by_cases hV_hi : ∃ v ∈ cycleValleys hp.2.2.2.1 a, 2 * M_sp * x v_min < x v
    · rcases hV_hi with ⟨v_hi, hv_hi_V, hv_hi_gt⟩
      exact tall_valley_case_pinsker hM x a hp hgt hv_min hmin_V hV2 hv_hi_V hv_hi_gt
    · push Not at hV_hi
      exact tall_climb_case_pinsker hM x a hp hgt hv_min hV_hi ht_max

end CollatzAnalytic.DualArcTallExcursionPinskerCollapseCore

-- APAF Bioinformatics | DualArcTallExcursionPinskerCollapseCore.lean | Approved | 2026-12-14
