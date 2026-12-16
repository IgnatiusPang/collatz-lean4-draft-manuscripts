/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.MultiShellLogFreePinskerPinchAndGlobalSteinerLogScaleCore

/-!
# Low-Shell Tall-vs-Flat Dichotomy & Three-Way Middle-Corridor Pinch (`Track 72D`, `#500`)

Attacks the post-`DE-0160` low-shell regime isolated in `#496`:

1. **Low-Shell Tall-vs-Flat Excursion Dichotomy (`0` Premises):**
   For any `E ≥ 1` disjoint return excursions (`∑ L_e ≤ P`, peak log-heights `h_e ≥ 0`
   satisfying `h_e * p₀ ≤ L_e * p₀ - K_e`) and any `c_h > 0`:
   - **Tall branch (`c_h * P ≤ ∑ h_e`):** Heterogeneous Pinsker (`#499`) yields linear
     `((2 / log 2) * (c_h * p₀)^2) * P ≤ ∑ D_KL(e)` even inside low dyadic shells (bypassing `DE-0160`).
   - **Short-and-flat branch (`∑ h_e < c_h * P`):** Simultaneous Markov bounds force strictly
     more than `E / 3` excursions to be simultaneously short (`L_e ≤ 3 P / E`) and flat
     (`h_e ≤ 3 c_h P / E`).
2. **Middle-Corridor Three-Way Pinch Synthesis (`0` Premises):**
   Splits `#495`'s dyadic layer-cake Steiner sum at `j_*` (`c₀ P^{1 + κ - θ} ≤ j_* 2^{j_*}`):
   either top shells `j ∈ [j_*, J)` carry `≥ (c_coeff / 4) P^{θ - κ}` Steiner mass (closing via
   Track 72C's log-free linear Pinsker collapse) or a low shell `j₀ < j_*` carries
   `≥ (c_coeff / (4 j_*)) 2^{j₀} P^{θ - κ}` valleys.
-/

namespace CollatzAnalytic.LowShellTallVsFlatExcursionDichotomyAndShortReturnPinchCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.MultiScaleDyadicLayerCakeSteinerAndShiftedShellPinchCore
open CollatzAnalytic.MultiShellLogFreePinskerPinchAndGlobalSteinerLogScaleCore

/-! ## 1. Low-Shell Tall-vs-Flat Simultaneous Markov Dichotomy (`0` Premises) -/

/-- **Low-Shell Tall-vs-Flat Excursion Dichotomy (`0` Premises, `#500`):**
Given `E ≥ 1` disjoint return excursions (`∑ L_e ≤ P`, peak log-heights `h_e ≥ 0` with
`h_e * p₀ ≤ L_e * p₀ - K_e`) and `c_h > 0`, either cumulative height forces linear `Ω(P)`
Pinsker KL collapse (`#499`), or strictly more than `E / 3` excursions are simultaneously short
(`L_e ≤ 3 P / E`) and flat (`h_e ≤ 3 c_h P / E`). -/
theorem low_shell_tall_vs_flat_excursion_dichotomy {E P : ℕ} (hE : 1 ≤ E) (hP : 1 ≤ P)
    (L K : Fin E → ℕ) (hL : ∀ e, 1 ≤ L e) (hL_sum : ∑ e : Fin E, L e ≤ P)
    (hK : ∀ e, K e ≤ L e) (h : Fin E → ℝ) (hh_nn : ∀ e, 0 ≤ h e)
    (hh_skew : ∀ e : Fin E,
      h e * (Real.log 2 / Real.log 3) ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ))
    {c_h : ℝ} (hch : 0 < c_h) :
    let p₀ := Real.log 2 / Real.log 3
    (((2 / Real.log 2) * (c_h * p₀) ^ 2) * (P : ℝ) ≤
      ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
        ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) ∨
    ((E : ℝ) / 3 <
      ((Finset.univ.filter (fun e : Fin E =>
        (L e : ℝ) ≤ 3 * (P : ℝ) / (E : ℝ) ∧ h e ≤ 3 * c_h * (P : ℝ) / (E : ℝ))).card : ℝ)) := by
  intro p₀
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp0_pos : 0 < p₀ := div_pos hl2_pos hl3_pos
  by_cases hsum : c_h * (P : ℝ) ≤ ∑ e : Fin E, h e
  · left
    have hS_le : (c_h * p₀) * (P : ℝ) ≤ ∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ)) := by
      calc (c_h * p₀) * (P : ℝ)
          = (c_h * (P : ℝ)) * p₀ := by ring
        _ ≤ (∑ e : Fin E, h e) * p₀ := mul_le_mul_of_nonneg_right hsum hp0_pos.le
        _ = ∑ e : Fin E, h e * p₀ := Finset.sum_mul _ _ _
        _ ≤ ∑ e : Fin E, ((L e : ℝ) * p₀ - (K e : ℝ)) := Finset.sum_le_sum fun e _ => hh_skew e
    have hkl := heterogeneous_pinsker_total_skew_kl_lower_bound hE hP L K hL hL_sum hK
      (by positivity : 0 ≤ (c_h * p₀) * (P : ℝ)) hS_le
    have hlhs_eq : (2 / Real.log 2) * ((c_h * p₀) * (P : ℝ)) ^ 2 / (P : ℝ) =
        ((2 / Real.log 2) * (c_h * p₀) ^ 2) * (P : ℝ) := by
      field_simp [hP_pos.ne']
    exact hlhs_eq.symm.trans_le hkl
  · right
    have hsum_lt : ∑ e : Fin E, h e < c_h * (P : ℝ) := lt_of_not_ge hsum
    let B_long : Finset (Fin E) := Finset.univ.filter (fun e => 3 * (P : ℝ) / (E : ℝ) < (L e : ℝ))
    let B_tall : Finset (Fin E) := Finset.univ.filter (fun e => 3 * c_h * (P : ℝ) / (E : ℝ) < h e)
    let G : Finset (Fin E) := Finset.univ.filter (fun e =>
      (L e : ℝ) ≤ 3 * (P : ℝ) / (E : ℝ) ∧ h e ≤ 3 * c_h * (P : ℝ) / (E : ℝ))
    have hlong_lt : (B_long.card : ℝ) < (E : ℝ) / 3 := by
      by_contra hge
      have hge' : (E : ℝ) / 3 ≤ (B_long.card : ℝ) := le_of_not_gt hge
      have hne : B_long.Nonempty := by
        rw [← Finset.card_pos]
        by_contra hc0
        have hc0' : (B_long.card : ℝ) = 0 := by exact_mod_cast (by omega : B_long.card = 0)
        linarith
      have hlt_sum : ∑ _e ∈ B_long, (3 * (P : ℝ) / (E : ℝ)) < ∑ e ∈ B_long, (L e : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hne fun e he => (Finset.mem_filter.mp he).2
      have hsum_le_P : ∑ e ∈ B_long, (L e : ℝ) ≤ (P : ℝ) := by
        have h1 : ∑ e ∈ B_long, (L e : ℝ) ≤ ∑ e : Fin E, (L e : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun e => Nat.cast_nonneg _
        have h2 : ∑ e : Fin E, (L e : ℝ) ≤ (P : ℝ) := by exact_mod_cast hL_sum
        exact h1.trans h2
      have hconst : (P : ℝ) ≤ ∑ _e ∈ B_long, (3 * (P : ℝ) / (E : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hm := mul_le_mul_of_nonneg_right hge' (by positivity : 0 ≤ 3 * (P : ℝ) / (E : ℝ))
        have heq : ((E : ℝ) / 3) * (3 * (P : ℝ) / (E : ℝ)) = (P : ℝ) := by field_simp [hE_pos.ne']
        linarith
      linarith
    have htall_lt : (B_tall.card : ℝ) < (E : ℝ) / 3 := by
      by_contra hge
      have hge' : (E : ℝ) / 3 ≤ (B_tall.card : ℝ) := le_of_not_gt hge
      have hconst : c_h * (P : ℝ) ≤ ∑ _e ∈ B_tall, (3 * c_h * (P : ℝ) / (E : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hm := mul_le_mul_of_nonneg_right hge' (by positivity : 0 ≤ 3 * c_h * (P : ℝ) / (E : ℝ))
        have heq : ((E : ℝ) / 3) * (3 * c_h * (P : ℝ) / (E : ℝ)) = c_h * (P : ℝ) := by
          field_simp [hE_pos.ne']
        linarith
      have hle_sum : ∑ _e ∈ B_tall, (3 * c_h * (P : ℝ) / (E : ℝ)) ≤ ∑ e ∈ B_tall, h e :=
        Finset.sum_le_sum fun e he => (Finset.mem_filter.mp he).2.le
      have hsub_le : ∑ e ∈ B_tall, h e ≤ ∑ e : Fin E, h e :=
        Finset.sum_le_univ_sum_of_nonneg hh_nn
      linarith
    have hcov : (Finset.univ : Finset (Fin E)) ⊆ G ∪ (B_long ∪ B_tall) := fun e _ => by
      simp only [Finset.mem_union, G, B_long, B_tall, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : (L e : ℝ) ≤ 3 * (P : ℝ) / (E : ℝ)
      · by_cases h2 : h e ≤ 3 * c_h * (P : ℝ) / (E : ℝ)
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inr (lt_of_not_ge h2))
      · exact Or.inr (Or.inl (lt_of_not_ge h1))
    have hcard_E : E ≤ G.card + (B_long.card + B_tall.card) := by
      calc E = (Finset.univ : Finset (Fin E)).card := by simp
        _ ≤ (G ∪ (B_long ∪ B_tall)).card := Finset.card_le_card hcov
        _ ≤ G.card + (B_long ∪ B_tall).card := Finset.card_union_le _ _
        _ ≤ G.card + (B_long.card + B_tall.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    have hcard_E_R : (E : ℝ) ≤ (G.card : ℝ) + ((B_long.card : ℝ) + (B_tall.card : ℝ)) := by
      exact_mod_cast hcard_E
    linarith

/-! ## 2. Middle-Corridor Three-Way Pinch Synthesis (`0` Premises) -/

/-- **Middle-Corridor Top-vs-Low Shell Dyadic Layer-Cake Split (`0` Premises, `#500`):**
Above cutoff `(2 / c_coeff) * P^{1 + κ - θ} ≤ 2^J` with split `1 ≤ j_star ≤ J`:
- **Either** top shells `[j_star, J)` carry at least `(c_coeff / 4) * P^{θ - κ}` Steiner mass
  (which fires Track 72C's log-free linear Pinsker collapse with zero `1 / J` loss),
- **Or** some low shell `j₀ < j_star` carries `(c_coeff / (4 * j_star)) * 2^{j₀} * P^{θ - κ} ≤ |V_{j₀}|`
  valleys, feeding Track 72D's tall-vs-flat dichotomy. -/
theorem middle_corridor_top_vs_low_shell_split {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {κ θ C_κ c_hov : ℝ} (hmeas : CollatzAnalytic.HasTwoLogMeasure κ C_κ)
    (hch : 0 < c_hov) (hc1 : 1 ≤ c)
    (v_min : Fin m) (hv_min_le : ∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v)
    (htube : c_hov * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ θ ≤ 35 * (x v_min : ℝ))
    (j_star J : ℕ) (hj1 : 1 ≤ j_star) (hjJ : j_star ≤ J) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    let c_coeff := c_hov / (35 * (c : ℝ) * C_κ)
    (2 / c_coeff) * (P : ℝ) ^ (1 + κ - θ) ≤ (2 : ℝ) ^ J →
      ((c_coeff / 4) * (P : ℝ) ^ (θ - κ) ≤
        ∑ j ∈ Finset.Ico j_star J,
          ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j) ∨
      (∃ j₀ ∈ Finset.range j_star,
        (c_coeff / (4 * (j_star : ℝ))) * (2 : ℝ) ^ j₀ * (P : ℝ) ^ (θ - κ) ≤
          ((dyadicValleyShell x V (x v_min) j₀).card : ℝ)) := by
  intro hm V P c_coeff hJ_pow
  have hP1 : 1 ≤ P := (hp.2.2.2.1).trans (calc
    m = ∑ _t : Fin m, 1 := by simp
    _ ≤ ∑ t : Fin m, a t := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP1
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have hCκ_pos : 0 < C_κ := hmeas.2.1
  have hcc_pos : 0 < c_coeff := by dsimp [c_coeff]; positivity
  have hstein := dyadic_layer_cake_valley_harmonic_steiner_bound x a hp hgt hmeas J v_min hv_min_le
  dsimp only at hstein
  have hx_lb : (c_hov / 35) * (P : ℝ) ^ θ ≤ (x v_min : ℝ) := by linarith
  have hcomb : (c_hov / 35) * (P : ℝ) ^ θ ≤ (c : ℝ) * C_κ *
      (∑ j ∈ Finset.range J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j +
        (P : ℝ) / (2 : ℝ) ^ J) * (P : ℝ) ^ κ := hx_lb.trans hstein
  have hPκ_pos : 0 < (P : ℝ) ^ κ := Real.rpow_pos_of_pos hP_pos κ
  have hdiv : c_coeff * (P : ℝ) ^ (θ - κ) ≤
      ∑ j ∈ Finset.range J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j +
        (P : ℝ) / (2 : ℝ) ^ J := by
    have h1 : ((c_hov / 35) * (P : ℝ) ^ θ) / ((c : ℝ) * C_κ * (P : ℝ) ^ κ) ≤
        ∑ j ∈ Finset.range J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j +
          (P : ℝ) / (2 : ℝ) ^ J := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hlhs : ((c_hov / 35) * (P : ℝ) ^ θ) / ((c : ℝ) * C_κ * (P : ℝ) ^ κ) =
        c_coeff * (P : ℝ) ^ (θ - κ) := by
      have hpow : (P : ℝ) ^ θ / (P : ℝ) ^ κ = (P : ℝ) ^ (θ - κ) := (Real.rpow_sub hP_pos θ κ).symm
      dsimp [c_coeff]
      calc ((c_hov / 35) * (P : ℝ) ^ θ) / ((c : ℝ) * C_κ * (P : ℝ) ^ κ)
          = (c_hov / (35 * (c : ℝ) * C_κ)) * ((P : ℝ) ^ θ / (P : ℝ) ^ κ) := by
              field_simp [hc_pos.ne', hCκ_pos.ne', hPκ_pos.ne']
        _ = (c_hov / (35 * (c : ℝ) * C_κ)) * (P : ℝ) ^ (θ - κ) := by rw [hpow]
    rwa [hlhs] at h1
  have htail : (P : ℝ) / (2 : ℝ) ^ J ≤ (c_coeff / 2) * (P : ℝ) ^ (θ - κ) := by
    have h2J_pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    rw [div_le_iff₀ h2J_pos]
    have hm := mul_le_mul_of_nonneg_left hJ_pow (by positivity : 0 ≤ (c_coeff / 2) * (P : ℝ) ^ (θ - κ))
    have hlhs_eq : (c_coeff / 2) * (P : ℝ) ^ (θ - κ) * ((2 / c_coeff) * (P : ℝ) ^ (1 + κ - θ)) = (P : ℝ) := by
      have hpow : (P : ℝ) ^ (θ - κ) * (P : ℝ) ^ (1 + κ - θ) = (P : ℝ) := by
        rw [← Real.rpow_add hP_pos]; norm_num
      calc (c_coeff / 2) * (P : ℝ) ^ (θ - κ) * ((2 / c_coeff) * (P : ℝ) ^ (1 + κ - θ))
          = ((c_coeff / 2) * (2 / c_coeff)) * ((P : ℝ) ^ (θ - κ) * (P : ℝ) ^ (1 + κ - θ)) := by ring
        _ = 1 * (P : ℝ) := by rw [show (c_coeff / 2) * (2 / c_coeff) = 1 by field_simp [hcc_pos.ne'], hpow]
        _ = (P : ℝ) := one_mul _
    linarith
  have hsum_split : ∑ j ∈ Finset.range J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j =
      ∑ j ∈ Finset.range j_star, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j +
      ∑ j ∈ Finset.Ico j_star J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j :=
    (Finset.sum_range_add_sum_Ico _ hjJ).symm
  have htot : (c_coeff / 2) * (P : ℝ) ^ (θ - κ) ≤
      ∑ j ∈ Finset.range j_star, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j +
      ∑ j ∈ Finset.Ico j_star J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j := by
    linarith
  by_cases htop : (c_coeff / 4) * (P : ℝ) ^ (θ - κ) ≤
      ∑ j ∈ Finset.Ico j_star J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j
  · exact Or.inl htop
  · right
    have hlow_sum : (c_coeff / 4) * (P : ℝ) ^ (θ - κ) ≤
        ∑ j ∈ Finset.range j_star, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j := by
      linarith [lt_of_not_ge htop]
    have hj_pos : (0 : ℝ) < (j_star : ℝ) := Nat.cast_pos.mpr hj1
    by_contra hnone
    push Not at hnone
    have hlt_term : ∀ j ∈ Finset.range j_star,
        ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j <
          ((c_coeff / 4) * (P : ℝ) ^ (θ - κ)) / (j_star : ℝ) := fun j hj => by
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      rw [div_lt_iff₀ h2j_pos]
      have h1 := hnone j hj
      have hrew : ((c_coeff / 4) * (P : ℝ) ^ (θ - κ)) / (j_star : ℝ) * (2 : ℝ) ^ j =
          (c_coeff / (4 * (j_star : ℝ))) * (2 : ℝ) ^ j * (P : ℝ) ^ (θ - κ) := by ring
      linarith
    have hlt_sum : ∑ j ∈ Finset.range j_star,
          ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j <
        ∑ _j ∈ Finset.range j_star, ((c_coeff / 4) * (P : ℝ) ^ (θ - κ)) / (j_star : ℝ) :=
      Finset.sum_lt_sum (fun j hj => (hlt_term j hj).le)
        ⟨0, Finset.mem_range.mpr hj1, hlt_term 0 (Finset.mem_range.mpr hj1)⟩
    have hconst : ∑ _j ∈ Finset.range j_star, ((c_coeff / 4) * (P : ℝ) ^ (θ - κ)) / (j_star : ℝ) =
        (c_coeff / 4) * (P : ℝ) ^ (θ - κ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hj_pos.ne']
    linarith

/-- **Principal Declaration `#500` (`Track 72D`: Low-Shell Tall-vs-Flat Excursion Dichotomy
& Three-Way Middle-Corridor Pinch Synthesis):** -/
theorem low_shell_tall_vs_flat_excursion_dichotomy_and_short_return_pinch :
    (∀ {E P : ℕ}, 1 ≤ E → 1 ≤ P → ∀ (L K : Fin E → ℕ),
      (∀ e, 1 ≤ L e) → (∑ e : Fin E, L e ≤ P) → (∀ e, K e ≤ L e) →
      ∀ (h : Fin E → ℝ), (∀ e, 0 ≤ h e) →
      (∀ e : Fin E,
        h e * (Real.log 2 / Real.log 3) ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ)) →
      ∀ {c_h : ℝ}, 0 < c_h →
      let p₀ := Real.log 2 / Real.log 3
      (((2 / Real.log 2) * (c_h * p₀) ^ 2) * (P : ℝ) ≤
        ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
          ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) ∨
      ((E : ℝ) / 3 <
        ((Finset.univ.filter (fun e : Fin E =>
          (L e : ℝ) ≤ 3 * (P : ℝ) / (E : ℝ) ∧ h e ≤ 3 * c_h * (P : ℝ) / (E : ℝ))).card : ℝ))) ∧
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) → ∀ {κ θ C_κ c_hov : ℝ},
      CollatzAnalytic.HasTwoLogMeasure κ C_κ → 0 < c_hov → 1 ≤ c →
      ∀ (v_min : Fin m), (∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v) →
      c_hov * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ θ ≤ 35 * (x v_min : ℝ) →
      ∀ (j_star J : ℕ), 1 ≤ j_star → j_star ≤ J →
      let V := cycleValleys hp.2.2.2.1 a
      let P := ∑ t : Fin m, a t
      let c_coeff := c_hov / (35 * (c : ℝ) * C_κ)
      (2 / c_coeff) * (P : ℝ) ^ (1 + κ - θ) ≤ (2 : ℝ) ^ J →
      ((c_coeff / 4) * (P : ℝ) ^ (θ - κ) ≤
        ∑ j ∈ Finset.Ico j_star J,
          ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j) ∨
      (∃ j₀ ∈ Finset.range j_star,
        (c_coeff / (4 * (j_star : ℝ))) * (2 : ℝ) ^ j₀ * (P : ℝ) ^ (θ - κ) ≤
          ((dyadicValleyShell x V (x v_min) j₀).card : ℝ))) := by
  refine ⟨?_, ?_⟩
  · intro E P hE hP L K hL hLs hK h hh_nn hh_sk c_h hch
    exact low_shell_tall_vs_flat_excursion_dichotomy hE hP L K hL hLs hK h hh_nn hh_sk hch
  · intro c m x a hp hgt κ θ C_κ c_hov hmeas hch hc1 v_min hv_min htube j_star J hj1 hjJ
    exact middle_corridor_top_vs_low_shell_split x a hp hgt hmeas hch hc1 v_min hv_min htube j_star J hj1 hjJ

end CollatzAnalytic.LowShellTallVsFlatExcursionDichotomyAndShortReturnPinchCore

-- APAF Bioinformatics | LowShellTallVsFlatExcursionDichotomyAndShortReturnPinchCore.lean | Approved | 2026-12-16
