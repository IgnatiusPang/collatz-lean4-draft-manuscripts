/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.MultiScaleDyadicLayerCakeSteinerAndShiftedShellPinchCore

/-!
# Multi-Scale Weighted Pinsker Collapse & Sharp `DE-0160` Seam (`Track 71D`, `#496`)

Couples Track 71C's dyadic layer-cake shell extraction (`#495`) into `#381`/`#482`'s quadratic
Cauchy-Schwarz Pinsker collapse and certifies the sharp sublinear TV barrier (`DE-0160`):

1. **Weighted Multi-Excursion Pinsker Collapse from Shell Valleys (`0` Premises):**
   Across `E ≥ (c_coeff / (2 J)) * 2^{j₀} * P^(θ - κ)` disjoint excursions of height ratio `≥ 2^{j₀}`
   (skew `Δ ≥ j₀ log 2 / log 3`), `#381` gives a quadratic KL divergence lower bound proportional
   to `(j₀ * 2^{j₀} / J)^2 * P^(2*(θ - κ) - 1)`. On top shells (`2^{j₀} ≥ c₀ P^(1 + κ - θ)` and
   `j₀ ≥ c_j J`), both `J` and `1 + κ - θ` cancel identically to yield linear `c_lin * P ≤ ∑ D_KL`.
2. **Sharp `DE-0160` Low-Shell Sublinear TV Barrier (`0` Premises):**
   Whenever total skew satisfies `∑ Δ_e = o(P)` (the low-shell regime `E = ⌈c P^(α + θ - κ)⌉` with
   `α < 1 + κ - θ` and `Δ = β log P`), total TV mass `E * Δ` falls strictly below `c_lin * P` for
   all sufficiently large `P`, isolating the remaining `DE-0127`/`DE-0131` seam cleanly to low shells.
-/

namespace CollatzAnalytic.MultiScaleWeightedPinskerAndDE0127MiddleCorridorSynthesisCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.MultiExcursionCauchyPinskerAndMiddleCorridorSynthesisCore
open CollatzAnalytic.MultiScaleValleyKakeyaShellPinchAndDE0127ThresholdCore
open CollatzAnalytic.MultiScaleDyadicLayerCakeSteinerAndShiftedShellPinchCore

/-! ## 1. Weighted Multi-Excursion Pinsker Collapse from Shell Valleys (`0` Premises) -/

/-- **Weighted Multi-Excursion Pinsker Collapse from Dyadic Shell Valleys (`#381` → `#496`):**
1. General shell `(j₀, J)` bound: `E ≥ (c_coeff / (2 J)) * 2^{j₀} * P^(θ - κ)` excursions of
   skew `≥ j₀ (log 2 / log 3)` force at least
   `((2 / log 2) * (c_coeff / (2 J))^2 * (2^{j₀})^2 * (j₀ * (log 2 / log 3))^2) * P^(2*(θ - κ) - 1)`
   total KL divergence.
2. Top-shell corollary (`c₀ P^(1 + κ - θ) ≤ 2^{j₀}` and `c_j J ≤ j₀`): both `J` and `1 + κ - θ`
   cancel identically to yield the linear-in-`P` KL divergence lower bound `c_lin * P`. -/
theorem weighted_multi_excursion_pinsker_from_shell_valleys {E P J j₀ : ℕ}
    (hE : 1 ≤ E) (hP : 1 ≤ P) (hJ : 1 ≤ J)
    (L K : Fin E → ℕ) (hL : ∀ e, 1 ≤ L e) (hL_sum : ∑ e : Fin E, L e ≤ P)
    (hK : ∀ e, K e ≤ L e) {c_coeff κ θ : ℝ} (hcc : 0 < c_coeff)
    (hE_lb : (c_coeff / (2 * (J : ℝ))) * (2 : ℝ) ^ j₀ * (P : ℝ) ^ (θ - κ) ≤ (E : ℝ))
    (hskew : ∀ e : Fin E,
      ((j₀ : ℝ) * (Real.log 2 / Real.log 3)) ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ)) :
    let p₀ := Real.log 2 / Real.log 3
    (((2 / Real.log 2) * (c_coeff / (2 * (J : ℝ))) ^ 2 * (2 : ℝ) ^ (2 * j₀) *
        ((j₀ : ℝ) * p₀) ^ 2) * (P : ℝ) ^ (2 * (θ - κ) - 1) ≤
      ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
        ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) ∧
    (∀ {c₀ c_j : ℝ}, 0 ≤ c₀ → 0 ≤ c_j →
      c₀ * (P : ℝ) ^ (1 + κ - θ) ≤ (2 : ℝ) ^ j₀ →
      c_j * (J : ℝ) ≤ (j₀ : ℝ) →
      ((2 / Real.log 2) * ((c_coeff * c₀ * c_j * p₀) / 2) ^ 2) * (P : ℝ) ≤
        ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
          ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) := by
  intro p₀
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp0_pos : 0 < p₀ := div_pos hl2_pos hl3_pos
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hΔ_nn : 0 ≤ (j₀ : ℝ) * p₀ := mul_nonneg (Nat.cast_nonneg j₀) hp0_pos.le
  have hpin := (multi_excursion_cauchy_schwarz_pinsker_deficit hE hP L K hL hL_sum hK hΔ_nn hskew).1
  have hE2_lb : ((c_coeff / (2 * (J : ℝ))) * (2 : ℝ) ^ j₀ * (P : ℝ) ^ (θ - κ)) ^ 2 ≤ (E : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hE_lb 2
  have hlhs_eq :
      ((2 / Real.log 2) * ((c_coeff / (2 * (J : ℝ))) * (2 : ℝ) ^ j₀ * (P : ℝ) ^ (θ - κ)) ^ 2 *
        ((j₀ : ℝ) * p₀) ^ 2) / (P : ℝ) =
      ((2 / Real.log 2) * (c_coeff / (2 * (J : ℝ))) ^ 2 * (2 : ℝ) ^ (2 * j₀) *
        ((j₀ : ℝ) * p₀) ^ 2) * (P : ℝ) ^ (2 * (θ - κ) - 1) := by
    have h2pow : ((2 : ℝ) ^ j₀) ^ 2 = (2 : ℝ) ^ (2 * j₀) := by
      rw [← pow_mul, mul_comm j₀ 2]
    have hPrpow : ((P : ℝ) ^ (θ - κ)) ^ 2 / (P : ℝ) = (P : ℝ) ^ (2 * (θ - κ) - 1) := by
      rw [← Real.rpow_two ((P : ℝ) ^ (θ - κ)), ← Real.rpow_mul hP_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg_one (P : ℝ), ← Real.rpow_add hP_pos]
      congr 1; ring
    calc ((2 / Real.log 2) * ((c_coeff / (2 * (J : ℝ))) * (2 : ℝ) ^ j₀ * (P : ℝ) ^ (θ - κ)) ^ 2 *
          ((j₀ : ℝ) * p₀) ^ 2) / (P : ℝ)
        = (2 / Real.log 2) * (c_coeff / (2 * (J : ℝ))) ^ 2 * ((2 : ℝ) ^ j₀) ^ 2 *
            ((j₀ : ℝ) * p₀) ^ 2 * (((P : ℝ) ^ (θ - κ)) ^ 2 / (P : ℝ)) := by ring
      _ = ((2 / Real.log 2) * (c_coeff / (2 * (J : ℝ))) ^ 2 * (2 : ℝ) ^ (2 * j₀) *
            ((j₀ : ℝ) * p₀) ^ 2) * (P : ℝ) ^ (2 * (θ - κ) - 1) := by
          rw [h2pow, hPrpow]
  have hgen_le : ((2 / Real.log 2) * ((c_coeff / (2 * (J : ℝ))) * (2 : ℝ) ^ j₀ * (P : ℝ) ^ (θ - κ)) ^ 2 *
      ((j₀ : ℝ) * p₀) ^ 2) / (P : ℝ) ≤
      ((2 / Real.log 2) * (E : ℝ) ^ 2 * ((j₀ : ℝ) * p₀) ^ 2) / (P : ℝ) := by
    gcongr
  have hgen : (((2 / Real.log 2) * (c_coeff / (2 * (J : ℝ))) ^ 2 * (2 : ℝ) ^ (2 * j₀) *
      ((j₀ : ℝ) * p₀) ^ 2) * (P : ℝ) ^ (2 * (θ - κ) - 1)) ≤
      ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
        ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀) :=
    hlhs_eq.symm.trans_le (hgen_le.trans hpin)
  refine ⟨hgen, fun {c₀ c_j} hc0 hcj htop hj_lb => ?_⟩
  have hE_top : (c_coeff * c₀ / 2 / (J : ℝ)) * (P : ℝ) ≤ (E : ℝ) := by
    have h1 : c₀ * (P : ℝ) = (c₀ * (P : ℝ) ^ (1 + κ - θ)) * (P : ℝ) ^ (θ - κ) := by
      have hpow : (P : ℝ) = (P : ℝ) ^ (1 + κ - θ) * (P : ℝ) ^ (θ - κ) := by
        rw [← Real.rpow_add hP_pos]; norm_num
      calc c₀ * (P : ℝ) = c₀ * ((P : ℝ) ^ (1 + κ - θ) * (P : ℝ) ^ (θ - κ)) := by conv_lhs => rw [hpow]
        _ = (c₀ * (P : ℝ) ^ (1 + κ - θ)) * (P : ℝ) ^ (θ - κ) := by ring
    have h2 : (c_coeff / (2 * (J : ℝ))) * (c₀ * (P : ℝ)) ≤
        (c_coeff / (2 * (J : ℝ))) * ((2 : ℝ) ^ j₀ * (P : ℝ) ^ (θ - κ)) := by
      rw [h1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htop (Real.rpow_nonneg hP_pos.le _)) (by positivity)
    have hrew_E : (c_coeff * c₀ / 2 / (J : ℝ)) * (P : ℝ) =
        (c_coeff / (2 * (J : ℝ))) * (c₀ * (P : ℝ)) := by ring
    linarith [h2, hE_lb, hrew_E]
  have hj_ratio : c_j * (J : ℝ) * p₀ ≤ (j₀ : ℝ) * p₀ :=
    mul_le_mul_of_nonneg_right hj_lb hp0_pos.le
  have hprod_le : ((c_coeff * c₀ * c_j * p₀) / 2) * (P : ℝ) ≤ (E : ℝ) * ((j₀ : ℝ) * p₀) := by
    have h1 := mul_le_mul hE_top hj_ratio (by positivity) (by positivity)
    have hrew : ((c_coeff * c₀ / 2 / (J : ℝ)) * (P : ℝ)) * (c_j * (J : ℝ) * p₀) =
        ((c_coeff * c₀ * c_j * p₀) / 2) * (P : ℝ) := by
      field_simp [hJ_pos.ne']
    linarith
  have hsq : (((c_coeff * c₀ * c_j * p₀) / 2) * (P : ℝ)) ^ 2 ≤ (E : ℝ) ^ 2 * ((j₀ : ℝ) * p₀) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hprod_le 2
    simpa [mul_pow] using h1
  have hdiv_le : ((2 / Real.log 2) * ((((c_coeff * c₀ * c_j * p₀) / 2) * (P : ℝ)) ^ 2)) / (P : ℝ) ≤
      ((2 / Real.log 2) * (E : ℝ) ^ 2 * ((j₀ : ℝ) * p₀) ^ 2) / (P : ℝ) := by
    have h1 : (2 / Real.log 2) * (((c_coeff * c₀ * c_j * p₀) / 2) * (P : ℝ)) ^ 2 ≤
        (2 / Real.log 2) * (E : ℝ) ^ 2 * ((j₀ : ℝ) * p₀) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 / Real.log 2)
      linarith [hm]
    exact div_le_div_of_nonneg_right h1 hP_pos.le
  have hlhs_lin : ((2 / Real.log 2) * ((((c_coeff * c₀ * c_j * p₀) / 2) * (P : ℝ)) ^ 2)) / (P : ℝ) =
      ((2 / Real.log 2) * ((c_coeff * c₀ * c_j * p₀) / 2) ^ 2) * (P : ℝ) := by
    field_simp [hP_pos.ne']
  rw [hlhs_lin] at hdiv_le
  exact hdiv_le.trans hpin

/-! ## 2. Sharp `DE-0160` Low-Shell Sublinear Total-Variation Barrier (`0` Premises) -/

/-- **Sharp `DE-0160` Low-Shell Sublinear Total-Variation Barrier (`0` Premises, `#496`):**
Whenever `δ := α + θ - κ < 1` (covering low dyadic shells `2^{j₀} ≍ P^α` with `α < 1 + κ - θ`),
for every `c, β, c_lin > 0`, the shell excursion skew sum `E(P) * (β * log P)` with
`E(P) = ⌈c P^δ⌉` satisfies `E(P) * (β * log P) < c_lin * P` for all sufficiently large `P`. -/
theorem de0160_pinsker_total_variation_sublinear_barrier {c β c_lin α κ θ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hclin : 0 < c_lin) (hsub : α + θ - κ < 1) :
    ∃ P₀ : ℕ, 2 ≤ P₀ ∧ ∀ P : ℕ, P₀ ≤ P →
      ((Nat.ceil (c * (P : ℝ) ^ (α + θ - κ)) : ℕ) : ℝ) * (β * Real.log (P : ℝ)) <
        c_lin * (P : ℝ) := by
  obtain ⟨P₀, hP0, hbd⟩ := (de0158_single_scale_b_cancellation_barrier hc hsub (div_pos hclin hβ)).2
  refine ⟨P₀, hP0, fun P hP => ?_⟩
  have hP2 : 2 ≤ P := hP0.trans hP
  have hlog_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hb := hbd P hP
  have hm := mul_lt_mul_of_pos_right hb (mul_pos hβ hlog_pos)
  have hrhs : (c_lin / β * (P : ℝ) / Real.log (P : ℝ)) * (β * Real.log (P : ℝ)) =
      c_lin * (P : ℝ) := by
    field_simp [hβ.ne', hlog_pos.ne']
  linarith

/-- **Principal Declaration `#496` (`Track 71D`: Weighted Multi-Excursion Pinsker Collapse
with Top-Shell Linear Cancellation, & Sharp `DE-0160` Low-Shell Sublinear TV Barrier):** -/
theorem multi_scale_weighted_pinsker_and_de0127_middle_corridor_synthesis :
    (∀ {E P J j₀ : ℕ}, 1 ≤ E → 1 ≤ P → 1 ≤ J → ∀ (L K : Fin E → ℕ),
      (∀ e, 1 ≤ L e) → (∑ e : Fin E, L e ≤ P) → (∀ e, K e ≤ L e) →
      ∀ {c_coeff κ θ : ℝ}, 0 < c_coeff →
      (c_coeff / (2 * (J : ℝ))) * (2 : ℝ) ^ j₀ * (P : ℝ) ^ (θ - κ) ≤ (E : ℝ) →
      (∀ e : Fin E,
        ((j₀ : ℝ) * (Real.log 2 / Real.log 3)) ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ)) →
      let p₀ := Real.log 2 / Real.log 3
      ∀ {c₀ c_j : ℝ}, 0 ≤ c₀ → 0 ≤ c_j →
      c₀ * (P : ℝ) ^ (1 + κ - θ) ≤ (2 : ℝ) ^ j₀ →
      c_j * (J : ℝ) ≤ (j₀ : ℝ) →
      ((2 / Real.log 2) * ((c_coeff * c₀ * c_j * p₀) / 2) ^ 2) * (P : ℝ) ≤
        ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
          ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀)) ∧
    (∀ {c β c_lin α κ θ : ℝ}, 0 < c → 0 < β → 0 < c_lin → α + θ - κ < 1 →
      ∃ P₀ : ℕ, 2 ≤ P₀ ∧ ∀ P : ℕ, P₀ ≤ P →
        ((Nat.ceil (c * (P : ℝ) ^ (α + θ - κ)) : ℕ) : ℝ) * (β * Real.log (P : ℝ)) <
          c_lin * (P : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro E P J j₀ hE hP hJ L K hL hLs hK c_coeff κ θ hcc hElb hsk
    exact (weighted_multi_excursion_pinsker_from_shell_valleys hE hP hJ L K hL hLs hK hcc hElb hsk).2
  · intro c β c_lin α κ θ hc hβ hclin hsub
    exact de0160_pinsker_total_variation_sublinear_barrier hc hβ hclin hsub

end CollatzAnalytic.MultiScaleWeightedPinskerAndDE0127MiddleCorridorSynthesisCore

-- APAF Bioinformatics | MultiScaleWeightedPinskerAndDE0127MiddleCorridorSynthesisCore.lean | Approved | 2026-12-16
