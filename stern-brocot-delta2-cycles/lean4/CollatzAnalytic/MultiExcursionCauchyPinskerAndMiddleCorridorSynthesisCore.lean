/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DualArcTallExcursionPinskerCollapseCore
import CollatzAnalytic.SubExponentialCloudSteinerFactorPShavingBase

/-!
# Multi-Excursion Cauchy-Schwarz Pinsker & `DE-0128` Cutoff (`Track 54C` Part 2)

Completes Track 54C on top of `DualArcTallExcursionPinskerCollapseCore` and
`SubExponentialCloudSteinerFactorPShavingBase`:

1. **`multi_excursion_cauchy_schwarz_pinsker_deficit`:** Proves the `E`-excursion Cauchy-Schwarz
   quadratic Pinsker KL deficit `((2 / log 2) * E^2 * Δ^2) / P ≤ ∑ D_KL` across unequal lengths
   `∑ L_e ≤ P` (plus the pure-entropy balanced-complement corollary eliminating `binEntropyDeriv p₀`).
2. **`de0128_sharp_global_concavity_cutoff_cert`:** Formalises `DE-0128`, certifying rigorously
   that `(1 + 36 / 1000) * binEntropy (max (1/2) (p₀ - p₀ * (36 / 1000) / (1 + 36 / 1000))) > 1`.
3. **`middle_corridor_subexponential_cloud_synthesis`:** Pairs Factor-of-`P` Steiner shaving,
   dyadic-shell concentration (`|V_j| ≥ |V_{≤ P}| / (log₂ P + 1)`), and multi-excursion Pinsker.
-/

namespace CollatzAnalytic.MultiExcursionCauchyPinskerAndMiddleCorridorSynthesisCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.DualArcTallExcursionPinskerCollapseCore
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.SubExponentialCloudSteinerFactorPShavingBase

/-! ## 1. Multi-Excursion Cauchy-Schwarz Quadratic Pinsker Deficit -/

private lemma mec_single_kl_mul_le (L K : ℕ) (hL : 1 ≤ L) (hK : K ≤ L) :
    let p₀ := Real.log 2 / Real.log 3
    (2 / Real.log 2) * ((K : ℝ) - (L : ℝ) * p₀) ^ 2 / (L : ℝ) ≤
      (L : ℝ) * (binEntropy p₀ - binEntropy ((K : ℝ) / (L : ℝ))) +
      ((K : ℝ) - (L : ℝ) * p₀) * binEntropyDeriv p₀ := by
  intro p₀
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hp_mem : ((K : ℝ) / (L : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hL_pos.le,
      (div_le_one hL_pos).mpr (by exact_mod_cast hK)⟩
  have hkl := quadratic_kl_divergence_lower_bound_on_skewed_segments p₀ ((K : ℝ) / (L : ℝ))
    ⟨by linarith [p0_between_half_and_one.1], p0_between_half_and_one.2⟩ hp_mem
  have hmul := mul_le_mul_of_nonneg_left hkl hL_pos.le
  have h_lhs : (L : ℝ) * ((2 / Real.log 2) * ((K : ℝ) / (L : ℝ) - p₀) ^ 2) =
      (2 / Real.log 2) * ((K : ℝ) - (L : ℝ) * p₀) ^ 2 / (L : ℝ) := by
    field_simp [hL_pos.ne']
  have h_rhs : (L : ℝ) * (binEntropy p₀ - binEntropy ((K : ℝ) / (L : ℝ)) +
        ((K : ℝ) / (L : ℝ) - p₀) * binEntropyDeriv p₀) =
      (L : ℝ) * (binEntropy p₀ - binEntropy ((K : ℝ) / (L : ℝ))) +
        ((K : ℝ) - (L : ℝ) * p₀) * binEntropyDeriv p₀ := by
    field_simp [hL_pos.ne']
  linarith only [hmul, h_lhs, h_rhs]

/-- **Multi-Excursion Cauchy-Schwarz Quadratic Pinsker Deficit (`Track 54C` Part 2):**
Across `E ≥ 1` disjoint excursion arcs (`1 ≤ L e`, `∑ e, L e ≤ P`, `K e ≤ L e`) each spanning
skew `Δ ≤ L e * p₀ - K e` (`0 ≤ Δ`), total KL divergence satisfies `≥ (2 / log 2) * E^2 * Δ^2 / P`,
and vanishes derivative terms on any complementary block balancing total `1`-counts. -/
theorem multi_excursion_cauchy_schwarz_pinsker_deficit {E P : ℕ} (hE : 1 ≤ E) (hP : 1 ≤ P)
    (L K : Fin E → ℕ) (hL : ∀ e, 1 ≤ L e) (hL_sum : ∑ e : Fin E, L e ≤ P)
    (hK : ∀ e, K e ≤ L e) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hskew : ∀ e : Fin E, Δ ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ)) :
    let p₀ := Real.log 2 / Real.log 3
    ((2 / Real.log 2) * (E : ℝ) ^ 2 * Δ ^ 2) / (P : ℝ) ≤
      ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
        ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀) ∧
    (∀ L_c K_c : ℕ, 1 ≤ L_c → K_c ≤ L_c →
      ∑ e : Fin E, ((K e : ℝ) - (L e : ℝ) * p₀) + ((K_c : ℝ) - (L_c : ℝ) * p₀) = 0 →
      ((2 / Real.log 2) * (E : ℝ) ^ 2 * Δ ^ 2) / (P : ℝ) ≤
        ∑ e : Fin E, (L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
        (L_c : ℝ) * (binEntropy p₀ - binEntropy ((K_c : ℝ) / (L_c : ℝ)))) := by
  intro p₀
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hsumL_pos : 0 < ∑ e : Fin E, (L e : ℝ) :=
    Finset.sum_pos (fun e _ => by exact_mod_cast hL e) ⟨⟨0, hE⟩, Finset.mem_univ _⟩
  have hcs : (E : ℝ) ^ 2 ≤ (∑ e : Fin E, (1 : ℝ) / (L e : ℝ)) * (∑ e : Fin E, (L e : ℝ)) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin E))
      (fun e => 1 / Real.sqrt (L e : ℝ)) (fun e => Real.sqrt (L e : ℝ))
    have hid : ∑ e : Fin E, (1 / Real.sqrt (L e : ℝ)) * Real.sqrt (L e : ℝ) = (E : ℝ) := by
      calc ∑ e : Fin E, (1 / Real.sqrt (L e : ℝ)) * Real.sqrt (L e : ℝ)
          = ∑ _e : Fin E, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun e _ => ?_
              have hsq_pos : 0 < Real.sqrt (L e : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hL e)
              field_simp [hsq_pos.ne']
        _ = (E : ℝ) := by simp
    have h1 : ∑ e : Fin E, (1 / Real.sqrt (L e : ℝ)) ^ 2 = ∑ e : Fin E, (1 : ℝ) / (L e : ℝ) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have h2 : ∑ e : Fin E, (Real.sqrt (L e : ℝ)) ^ 2 = ∑ e : Fin E, (L e : ℝ) :=
      Finset.sum_congr rfl fun e _ => Real.sq_sqrt (Nat.cast_nonneg _)
    rwa [hid, h1, h2] at hsq
  have hinv_sum : (E : ℝ) ^ 2 / (P : ℝ) ≤ ∑ e : Fin E, (1 : ℝ) / (L e : ℝ) := by
    have hsumL_le : ∑ e : Fin E, (L e : ℝ) ≤ (P : ℝ) := by exact_mod_cast hL_sum
    have h1 : (E : ℝ) ^ 2 ≤ (∑ e : Fin E, (1 : ℝ) / (L e : ℝ)) * (P : ℝ) :=
      hcs.trans (mul_le_mul_of_nonneg_left hsumL_le (Finset.sum_nonneg fun _ _ => by positivity))
    exact (div_le_iff₀ hP_pos).mpr h1
  have hterm_ge : ∀ e : Fin E,
      ((2 / Real.log 2) * Δ ^ 2) * ((1 : ℝ) / (L e : ℝ)) ≤
      (L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
        ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀ := fun e => by
    have hΔ_le : Δ ≤ -((K e : ℝ) - (L e : ℝ) * p₀) := by linarith only [hskew e]
    have hsq_le : Δ ^ 2 ≤ ((K e : ℝ) - (L e : ℝ) * p₀) ^ 2 := by nlinarith only [hΔ, hΔ_le]
    have hle1 : ((2 / Real.log 2) * Δ ^ 2) * ((1 : ℝ) / (L e : ℝ)) ≤
        (2 / Real.log 2) * ((K e : ℝ) - (L e : ℝ) * p₀) ^ 2 / (L e : ℝ) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by positivity)) (Nat.cast_nonneg _)
    exact hle1.trans (mec_single_kl_mul_le (L e) (K e) (hL e) (hK e))
  have hkl_sum : ((2 / Real.log 2) * (E : ℝ) ^ 2 * Δ ^ 2) / (P : ℝ) ≤
      ∑ e : Fin E, ((L e : ℝ) * (binEntropy p₀ - binEntropy ((K e : ℝ) / (L e : ℝ))) +
        ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀) := calc
    ((2 / Real.log 2) * (E : ℝ) ^ 2 * Δ ^ 2) / (P : ℝ)
        = ((2 / Real.log 2) * Δ ^ 2) * ((E : ℝ) ^ 2 / (P : ℝ)) := by ring
    _ ≤ ((2 / Real.log 2) * Δ ^ 2) * ∑ e : Fin E, (1 : ℝ) / (L e : ℝ) :=
          mul_le_mul_of_nonneg_left hinv_sum (by positivity)
    _ = ∑ e : Fin E, ((2 / Real.log 2) * Δ ^ 2) * ((1 : ℝ) / (L e : ℝ)) := Finset.mul_sum _ _ _
    _ ≤ ∑ e : Fin E, _ := Finset.sum_le_sum fun e _ => hterm_ge e
  refine ⟨hkl_sum, fun L_c K_c hLc hKc hbal => ?_⟩
  have hc_nn : 0 ≤ (L_c : ℝ) * (binEntropy p₀ - binEntropy ((K_c : ℝ) / (L_c : ℝ))) +
      ((K_c : ℝ) - (L_c : ℝ) * p₀) * binEntropyDeriv p₀ :=
    le_trans (by positivity) (mec_single_kl_mul_le L_c K_c hLc hKc)
  have hcomb := add_le_add_right hkl_sum
    ((L_c : ℝ) * (binEntropy p₀ - binEntropy ((K_c : ℝ) / (L_c : ℝ))) +
      ((K_c : ℝ) - (L_c : ℝ) * p₀) * binEntropyDeriv p₀)
  have hzero : (∑ e : Fin E, ((K e : ℝ) - (L e : ℝ) * p₀) * binEntropyDeriv p₀) +
      ((K_c : ℝ) - (L_c : ℝ) * p₀) * binEntropyDeriv p₀ = 0 := by
    rw [← Finset.sum_mul, ← add_mul, hbal, zero_mul]
  rw [Finset.sum_add_distrib] at hcomb
  linarith only [hcomb, hc_nn, hzero]

/-! ## 2. Sharp `DE-0128` Global Concavity Cutoff Certificate (`β = 36 / 1000 > β_*`) -/

private lemma mec_log_ratio_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 * u + (2 / 3 : ℝ) * u ^ 3 + (2 / 5 : ℝ) * u ^ 5 ≤ Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      2 * u + (2 / 3 : ℝ) * u ^ 3 + (2 / 5 : ℝ) * u ^ 5 + (2 / 7 : ℝ) * u ^ 7 / (1 - u ^ 2) := by
  let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t))
  let f_lo : ℝ → ℝ := fun t => 2 * t + (2 / 3 : ℝ) * t ^ 3 + (2 / 5 : ℝ) * t ^ 5
  let f_hi : ℝ → ℝ := fun t => f_lo t + (2 / 7 : ℝ) * t ^ 7 / (1 - u ^ 2)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt g (2 / (1 - t ^ 2)) t := fun t ht => by
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2, hu1]
    have hlog1 := Real.hasDerivAt_log ht1.ne'
    have hlin1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
      convert (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t) using 1
      norm_num
    have hcomp1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      convert HasDerivAt.comp t hlog1 hlin1 using 1
      · funext x; rfl
      · rw [one_div, mul_one]
    have hlog2 := Real.hasDerivAt_log ht2.ne'
    have hlin2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1
      norm_num
    have hcomp2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
      convert HasDerivAt.comp t hlog2 hlin2 using 1
      · funext x; rfl
      · rw [neg_div, one_div, mul_neg_one]
    have heq : g =ᶠ[nhds t] (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) := by
      filter_upwards [eventually_gt_nhds (by linarith [ht.1] : -1 < t),
        eventually_lt_nhds (by linarith [ht.2, hu1] : t < 1)] with x hx1 hx2
      exact Real.log_div (by linarith) (by linarith)
    refine (heq.hasDerivAt_iff).mpr ?_
    have hfrac : (1 / (1 + t)) - (-1 / (1 - t)) = 2 / (1 - t ^ 2) := by
      rw [show (1 : ℝ) - t ^ 2 = (1 + t) * (1 - t) by ring]
      field_simp [ht1.ne', ht2.ne']; ring
    rw [← hfrac]
    exact hcomp1.sub hcomp2
  have hflo_deriv : ∀ t : ℝ, HasDerivAt f_lo (2 + 2 * t ^ 2 + 2 * t ^ 4) t := fun t => by
    have hd1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      convert (hasDerivAt_id' t).const_mul (2 : ℝ) using 1
      ring
    have hd3 : HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * x ^ 3) (2 * t ^ 2) t := by
      convert ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)) using 1; ring
    have hd5 : HasDerivAt (fun x : ℝ => (2 / 5 : ℝ) * x ^ 5) (2 * t ^ 4) t := by
      convert ((hasDerivAt_pow 5 t).const_mul (2 / 5 : ℝ)) using 1; ring
    convert (hd1.add hd3).add hd5 using 1
  have hfhi_deriv : ∀ t : ℝ, HasDerivAt f_hi (2 + 2 * t ^ 2 + 2 * t ^ 4 + 2 * t ^ 6 / (1 - u ^ 2)) t := fun t => by
    have hd7 : HasDerivAt (fun x : ℝ => (2 / 7 : ℝ) * x ^ 7 / (1 - u ^ 2)) (2 * t ^ 6 / (1 - u ^ 2)) t := by
      convert (((hasDerivAt_pow 7 t).const_mul (2 / 7 : ℝ)).div_const (1 - u ^ 2)) using 1; ring
    exact (hflo_deriv t).add hd7
  have hlo_mono : MonotoneOn (fun t => g t - f_lo t) (Set.Icc (0 : ℝ) u) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
    · exact ContinuousOn.sub (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t _ => (hflo_deriv t).continuousAt.continuousWithinAt)
    · intro t ht
      have hmt : t ∈ Set.Icc (0 : ℝ) u := interior_subset ht
      exact ((hg_deriv t hmt).sub (hflo_deriv t)).hasDerivWithinAt
    · intro t ht
      have hmt : t ∈ Set.Icc (0 : ℝ) u := interior_subset ht
      have h1mt : 0 < 1 - t ^ 2 := by nlinarith only [hmt.1, hmt.2, hu1]
      rw [sub_nonneg, le_div_iff₀ h1mt]
      have hpow6 : 0 ≤ 2 * t ^ 6 := by positivity
      linarith only [show 2 * t ^ 6 + (2 + 2 * t ^ 2 + 2 * t ^ 4) * (1 - t ^ 2) = 2 by ring, hpow6]
  have hhi_mono : MonotoneOn (fun t => f_hi t - g t) (Set.Icc (0 : ℝ) u) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
    · exact ContinuousOn.sub (fun t _ => (hfhi_deriv t).continuousAt.continuousWithinAt)
        (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
    · intro t ht
      have hmt : t ∈ Set.Icc (0 : ℝ) u := interior_subset ht
      exact ((hfhi_deriv t).sub (hg_deriv t hmt)).hasDerivWithinAt
    · intro t ht
      have hmt : t ∈ Set.Icc (0 : ℝ) u := interior_subset ht
      have h1mt : 0 < 1 - t ^ 2 := by nlinarith only [hmt.1, hmt.2, hu1]
      have h1mu : 0 < 1 - u ^ 2 := by nlinarith only [hu0, hu1]
      have hle_den : 1 - u ^ 2 ≤ 1 - t ^ 2 := by nlinarith only [hmt.1, hmt.2]
      have hsub : 2 / (1 - t ^ 2) - (2 + 2 * t ^ 2 + 2 * t ^ 4) = 2 * t ^ 6 / (1 - t ^ 2) := by
        field_simp [h1mt.ne']; ring
      have hdiv_le : 2 * t ^ 6 / (1 - t ^ 2) ≤ 2 * t ^ 6 / (1 - u ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) h1mu hle_den
      linarith only [hsub, hdiv_le]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) u := ⟨le_rfl, hu0.le⟩
  have hu_mem : u ∈ Set.Icc (0 : ℝ) u := ⟨hu0.le, le_rfl⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hflo0 : f_lo 0 = 0 := by simp [f_lo]
  have hfhi0 : f_hi 0 = 0 := by simp [f_hi, hflo0]
  have h1 := hlo_mono h0_mem hu_mem hu0.le
  have h2 := hhi_mono h0_mem hu_mem hu0.le
  dsimp only at h1 h2
  rw [hg0, hflo0, sub_zero] at h1
  rw [hfhi0, hg0, sub_zero] at h2
  dsimp only [g, f_lo, f_hi] at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma mec_binEntropy_anti_on_top_half :
    AntitoneOn binEntropy (Set.Ico (1 / 2 : ℝ) 1) := by
  let h : ℝ → ℝ := fun x => x * Real.log x + (1 - x) * Real.log (1 - x)
  have hh_deriv : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, 0 < x → x < 1 →
      HasDerivAt h (Real.log x - Real.log (1 - x)) x := fun x _ hx0 hx1 => by
    have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
      convert (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx0.ne') using 1; field_simp [hx0.ne']
    have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-Real.log (1 - x) - 1) x := by
      have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x) using 1
        norm_num
      convert hlin.mul (HasDerivAt.comp x (Real.hasDerivAt_log (by linarith : 1 - x ≠ 0)) hlin) using 1
      · funext t; rfl
      · dsimp only [Function.comp_def]; field_simp [(by linarith : 1 - x ≠ 0)]; ring
    convert hd1.add hd2 using 1; ring
  have hh_mono : MonotoneOn h (Set.Ico (1 / 2 : ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico (1 / 2 : ℝ) 1)
    · have hc1 : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
      have hc2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
        Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
      exact (hc1.add hc2).continuousOn
    · intro x hx
      have hmem := interior_subset hx
      exact (hh_deriv x ⟨hmem.1, hmem.2.le⟩ (by linarith [hmem.1]) hmem.2).hasDerivWithinAt
    · intro x hx
      have hmem := interior_subset hx
      exact sub_nonneg.mpr (Real.log_le_log (by linarith [hmem.2]) (by linarith [hmem.1]))
  intro a ha b hb hab
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbin_eq : ∀ x, binEntropy x = -h x / Real.log 2 := fun x => by unfold binEntropy; dsimp [h]; ring
  rw [hbin_eq a, hbin_eq b]
  exact div_le_div_of_nonneg_right (neg_le_neg (hh_mono ha hb hab)) hl2.le

/-- **`DE-0128` Sharp Global Single-Scale Concavity Cutoff (`β = 36 / 1000 > β_* ≈ 0.035857`):**
Certifies mathematically in Lean 4 that single-scale binomial exponent `(1 + β) * H₂(max (1/2) (p₀ - p₀ β / (1 + β)))`
already exceeds `1` at `β = 36 / 1000` (with total headroom over the `DE-0128` tangent `0.034801` `< 0.0012`). -/
theorem de0128_sharp_global_concavity_cutoff_cert :
    let p₀ := Real.log 2 / Real.log 3
    let β : ℝ := 36 / 1000
    (1 : ℝ) < (1 + β) * binEntropy (max (1 / 2 : ℝ) (p₀ - p₀ * β / (1 + β))) := by
  intro p₀ β
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp0_lo : (3 / 5 : ℝ) < p₀ := by
    have hlt := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 3 < (2 : ℝ) ^ 5)
    rw [Real.log_pow, Real.log_pow] at hlt
    dsimp [p₀]; rw [lt_div_iff₀ hl3]; push_cast at hlt; linarith
  have hp0_hi : p₀ < 53 / 84 := by
    have hlt := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 84 < (3 : ℝ) ^ 53)
    rw [Real.log_pow, Real.log_pow] at hlt
    dsimp [p₀]; rw [div_lt_iff₀ hl3]; push_cast at hlt; linarith
  have hq_eq : p₀ - p₀ * β / (1 + β) = p₀ * (250 / 259 : ℝ) := by dsimp [β]; ring
  have hq_lo : (1 / 2 : ℝ) ≤ p₀ * (250 / 259 : ℝ) := by nlinarith only [hp0_lo]
  have hq_hi : p₀ * (250 / 259 : ℝ) ≤ 6625 / 10878 := by nlinarith only [hp0_hi]
  have hmax_eq : max (1 / 2 : ℝ) (p₀ - p₀ * β / (1 + β)) = p₀ * (250 / 259 : ℝ) := by
    rw [hq_eq]; exact max_eq_right hq_lo
  have hbin_mono : binEntropy (6625 / 10878 : ℝ) ≤ binEntropy (p₀ * (250 / 259 : ℝ)) :=
    mec_binEntropy_anti_on_top_half ⟨hq_lo, by linarith⟩ ⟨by norm_num, by norm_num⟩ hq_hi
  have h43 := mec_log_ratio_bounds (u := (1 / 7 : ℝ)) (by norm_num) (by norm_num)
  have h98 := mec_log_ratio_bounds (u := (1 / 17 : ℝ)) (by norm_num) (by norm_num)
  have hlp := mec_log_ratio_bounds (u := (627 / 13877 : ℝ)) (by norm_num) (by norm_num)
  have hlq := mec_log_ratio_bounds (u := (695 / 33329 : ℝ)) (by norm_num) (by norm_num)
  have hlq_inv : Real.log (17012 / 16317 : ℝ) ≤ 2 * (695 / 33329 : ℝ) +
      (2 / 3 : ℝ) * (695 / 33329) ^ 3 + (2 / 5 : ℝ) * (695 / 33329) ^ 5 +
      (2 / 7 : ℝ) * (695 / 33329) ^ 7 / (1 - (695 / 33329) ^ 2) := by
    have hrw : ((17012 / 16317 : ℝ)) = (1 + (695 / 33329 : ℝ)) / (1 - (695 / 33329 : ℝ)) := by norm_num
    rw [hrw]; exact hlq.2
  have h43_r : Real.log (4 / 3 : ℝ) = Real.log ((1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ))) := by congr 1; norm_num
  have h98_r : Real.log (9 / 8 : ℝ) = Real.log ((1 + (1 / 17 : ℝ)) / (1 - (1 / 17 : ℝ))) := by congr 1; norm_num
  have hlp_r : Real.log (7252 / 6625 : ℝ) = Real.log ((1 + (627 / 13877 : ℝ)) / (1 - (627 / 13877 : ℝ))) := by congr 1; norm_num
  have h2_eq : Real.log 2 = 2 * Real.log (4 / 3 : ℝ) + Real.log (9 / 8 : ℝ) := by
    have hl := congrArg Real.log (by norm_num : (2 : ℝ) = (4 / 3 : ℝ) ^ 2 * (9 / 8 : ℝ))
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at hl
  have hp_eq : Real.log (10878 / 6625 : ℝ) = Real.log (4 / 3 : ℝ) + Real.log (9 / 8 : ℝ) + Real.log (7252 / 6625 : ℝ) := by
    have hl := congrArg Real.log (by norm_num : (10878 / 6625 : ℝ) = (4 / 3 : ℝ) * (9 / 8 : ℝ) * (7252 / 6625 : ℝ))
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at hl
  have hq_inv_eq : Real.log (10878 / 4253 : ℝ) =
      3 * Real.log (4 / 3 : ℝ) + Real.log (9 / 8 : ℝ) - Real.log (17012 / 16317 : ℝ) := by
    have hl : Real.log (10878 / 4253 : ℝ) = Real.log (((4 / 3 : ℝ) ^ 3 * (9 / 8 : ℝ)) / (17012 / 16317 : ℝ)) := by
      congr 1; norm_num
    rw [hl, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Nat.cast_ofNat]
  have hlog2_ub : Real.log 2 ≤
      2 * (2 * (1 / 7 : ℝ) + (2 / 3) * (1 / 7) ^ 3 + (2 / 5) * (1 / 7) ^ 5 + (2 / 7) * (1 / 7) ^ 7 / (1 - (1 / 7) ^ 2)) +
      (2 * (1 / 17 : ℝ) + (2 / 3) * (1 / 17) ^ 3 + (2 / 5) * (1 / 17) ^ 5 + (2 / 7) * (1 / 17) ^ 7 / (1 - (1 / 17) ^ 2)) := by
    linarith only [h2_eq, h43.2, h98.2, h43_r, h98_r]
  have hlogp_lb : (2 * (1 / 7 : ℝ) + (2 / 3) * (1 / 7) ^ 3 + (2 / 5) * (1 / 7) ^ 5) +
      (2 * (1 / 17 : ℝ) + (2 / 3) * (1 / 17) ^ 3 + (2 / 5) * (1 / 17) ^ 5) +
      (2 * (627 / 13877 : ℝ) + (2 / 3) * (627 / 13877) ^ 3 + (2 / 5) * (627 / 13877) ^ 5) ≤
      Real.log (10878 / 6625 : ℝ) := by linarith only [hp_eq, h43.1, h98.1, hlp.1, h43_r, h98_r, hlp_r]
  have hlogq_lb : 3 * (2 * (1 / 7 : ℝ) + (2 / 3) * (1 / 7) ^ 3 + (2 / 5) * (1 / 7) ^ 5) +
      (2 * (1 / 17 : ℝ) + (2 / 3) * (1 / 17) ^ 3 + (2 / 5) * (1 / 17) ^ 5) -
      (2 * (695 / 33329 : ℝ) + (2 / 3) * (695 / 33329) ^ 3 + (2 / 5) * (695 / 33329) ^ 5 +
        (2 / 7) * (695 / 33329) ^ 7 / (1 - (695 / 33329) ^ 2)) ≤
      Real.log (10878 / 4253 : ℝ) := by linarith only [hq_inv_eq, h43.1, h98.1, hlq_inv, h43_r, h98_r]
  have hbin_6625 : (1 : ℝ) < (259 / 250 : ℝ) * binEntropy (6625 / 10878 : ℝ) := by
    have hp_neg : -Real.log (6625 / 10878 : ℝ) = Real.log (10878 / 6625 : ℝ) := by
      rw [← Real.log_inv]; congr 1; norm_num
    have hq_neg : -Real.log (1 - (6625 / 10878 : ℝ)) = Real.log (10878 / 4253 : ℝ) := by
      rw [← Real.log_inv]; congr 1; norm_num
    have hbin_rew : binEntropy (6625 / 10878 : ℝ) =
        ((6625 / 10878 : ℝ) * Real.log (10878 / 6625 : ℝ) +
          (4253 / 10878 : ℝ) * Real.log (10878 / 4253 : ℝ)) / Real.log 2 := by
      calc binEntropy (6625 / 10878 : ℝ)
          = ((6625 / 10878 : ℝ) * (-Real.log (6625 / 10878 : ℝ)) +
              (4253 / 10878 : ℝ) * (-Real.log (1 - (6625 / 10878 : ℝ)))) / Real.log 2 := by
            unfold binEntropy; ring
        _ = ((6625 / 10878 : ℝ) * Real.log (10878 / 6625 : ℝ) +
              (4253 / 10878 : ℝ) * Real.log (10878 / 4253 : ℝ)) / Real.log 2 := by
            rw [hp_neg, hq_neg]
    rw [hbin_rew, ← mul_div_assoc, one_lt_div hl2]
    linarith only [hlog2_ub, hlogp_lb, hlogq_lb]
  have h1β : (1 + β) = (259 / 250 : ℝ) := by dsimp [β]; norm_num
  rw [hmax_eq, h1β]
  exact hbin_6625.trans_le (mul_le_mul_of_nonneg_left hbin_mono (by norm_num))

/-! ## 3. Middle-Corridor Sub-Exponential Cloud Synthesis -/

/-- **Middle-Corridor Sub-Exponential Cloud Synthesis (`Track 54C`):**
Pairs Factor-of-`P` Steiner shaving, low-cloud dyadic-shell concentration (`≥ |V_{≤ P}| / (log₂ P + 1)`),
and multi-excursion Cauchy-Schwarz Pinsker KL collapse. -/
theorem middle_corridor_subexponential_cloud_synthesis {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {ε C_κ : ℝ} (hε : 0 < ε) (hmeas : CollatzAnalytic.HasTwoLogMeasure (1 + ε) C_κ)
    (v_min : Fin m) (hv_min : v_min ∈ cycleValleys hp.2.2.2.1 a)
    (hv_min_le : ∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v)
    (hP2 : 2 ≤ ∑ t : Fin m, a t) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    let V_le_P := V.filter (fun v => (x v : ℝ) ≤ (P : ℝ) * (x v_min : ℝ))
    (x v_min : ℝ) ≤ (c : ℝ) * C_κ * ((V_le_P.card : ℝ) + 1) * (P : ℝ) ^ (1 + ε) ∧
    (∃ j < Nat.log 2 P + 1, (V_le_P.card : ℝ) / ((Nat.log 2 P + 1 : ℕ) : ℝ) ≤
      ((V_le_P.filter (fun v => 2 ^ j * x v_min ≤ x v ∧ x v < 2 ^ (j + 1) * x v_min)).card : ℝ)) ∧
    (∀ {E : ℕ}, 1 ≤ E → ∀ (L K : Fin E → ℕ), (∀ e, 1 ≤ L e) → (∑ e : Fin E, L e ≤ P) →
      (∀ e, K e ≤ L e) → ∀ {Δ : ℝ}, 0 ≤ Δ →
      (∀ e : Fin E, Δ ≤ (L e : ℝ) * (Real.log 2 / Real.log 3) - (K e : ℝ)) →
      ((2 / Real.log 2) * (E : ℝ) ^ 2 * Δ ^ 2) / (P : ℝ) ≤
        ∑ e : Fin E, ((L e : ℝ) * (binEntropy (Real.log 2 / Real.log 3) - binEntropy ((K e : ℝ) / (L e : ℝ))) +
          ((K e : ℝ) - (L e : ℝ) * (Real.log 2 / Real.log 3)) * binEntropyDeriv (Real.log 2 / Real.log 3))) := by
  intro hm V P V_le_P
  have hshave := factor_of_p_steiner_shaving_dichotomy x a hp hgt hε hmeas v_min hv_min hv_min_le
  have hP1 : 1 ≤ P := by omega
  have hxmin_pos : 1 ≤ x v_min := by have := hgt v_min; omega
  have hV_bds : ∀ v ∈ V_le_P, x v_min ≤ x v ∧ x v ≤ P * x v_min := fun v hv => by
    have hf := Finset.mem_filter.mp hv
    exact ⟨hv_min_le v hf.1,
      Nat.cast_le.mp (show ((x v : ℕ) : ℝ) ≤ ((P * x v_min : ℕ) : ℝ) from by rw [Nat.cast_mul]; exact hf.2)⟩
  have hconc := low_cloud_dyadic_shell_pigeonhole_concentration x V_le_P hxmin_pos hP2 hV_bds
  exact ⟨hshave.1, hconc, fun {_} hE L K hL hLs hK {_} hΔ hsk =>
    (multi_excursion_cauchy_schwarz_pinsker_deficit hE hP1 L K hL hLs hK hΔ hsk).1⟩

end CollatzAnalytic.MultiExcursionCauchyPinskerAndMiddleCorridorSynthesisCore
/- APAF Bioinformatics | MultiExcursionCauchyPinskerAndMiddleCorridorSynthesisCore.lean | Approved | 2026-12-14 -/

-- APAF Bioinformatics | MultiExcursionCauchyPinskerAndMiddleCorridorSynthesisCore.lean | Approved | 2026-12-14