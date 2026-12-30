/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Prod
import PostTaoBridge.OddCTwoLogWuKappa9Adapter
import PostTaoBridge.OddCBSplineCharFuncBase
import PostTaoBridge.OddCBSplineFourierFejerBase
import PostTaoBridge.OddCBSplineRenewalInversionBase
import PostTaoBridge.OddCBSplineAbelRemainderBase

/-!
# Unconditional Arbitrary-`A` B-Spline Abel Renewal Core (`OddCBSplineAbelRenewalCore`)

Split companion to `OddCBSplineAbelRemainderBase` (Part 2 of 2, zero `MeasureTheory` tokens in
exported theorem statements, zero `maxHeartbeats`, zero `sorry`, zero `native_decide`).
Proves `bspline_finite_renewal_sum_approx` for every `A ≥ 1` with `k = A + 35`, `Q = ⌈L^4⌉₊`,
`ε = L^(-(3A + 80))`, `r = 1 - ε`, consuming `OddCTwoLogWuKappa9Adapter` (`μ = 9`),
`OddCBSplineCharFuncBase`, `OddCBSplineFourierFejerBase`, `OddCBSplineRenewalInversionBase`,
and `OddCBSplineAbelRemainderBase`.

Attribution: Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`), Idris Ali
Shaik (`SSRN 7290240`, `aiXiv:2610.02411`), Lech Mazur (`aiXiv:2609.01706`), Jaan Allikvere
(`doi:10.5281/zenodo.21499244`), Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`,
`24665380`), `rStation collatz_10` (`fourier_wren`), Maxwell Siegel & Rory O'Dwyer
(`arXiv:2609.33018`), Terence Tao (`arXiv:1909.03562`). Posture: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCBSplineAbelRenewalCore

open scoped BigOperators
open Real Complex
open PostTaoBridge.OddCBSplineCharFuncBase
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.OddCBSplineFourierFejerBase
open PostTaoBridge.OddCBSplineRenewalInversionBase
open PostTaoBridge.OddCBSplineAbelRemainderBase

noncomputable section

/-! ## 2. Harmonic Bands & Abel-Sum to Fourier-Integral Bridge -/

private lemma intervalIntegral_split_harmonics {f : ℝ → ℂ} (hf : Continuous f) (Q : ℕ) :
    ∫ ξ in (-(2 * (Q : ℝ) + 1) * Real.pi)..((2 * (Q : ℝ) + 1) * Real.pi), f ξ =
      (∫ ξ in (-Real.pi)..Real.pi, f ξ) +
      ∑ q ∈ Finset.Icc 1 Q,
        ((∫ s in (-Real.pi)..Real.pi, f (2 * Real.pi * (q : ℝ) + s)) +
         (∫ s in (-Real.pi)..Real.pi, f (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s))) := by
  induction Q with
  | zero => simp
  | succ m ih =>
    have hshift : ∀ a : ℝ, ∫ s in (-Real.pi)..Real.pi, f (a + s) = ∫ ξ in (a - Real.pi)..(a + Real.pi), f ξ := fun a => by
      simp [sub_eq_add_neg]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ← add_assoc, ← ih, hshift, hshift]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (-(2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.pi) (-(2 * (m : ℝ) + 1) * Real.pi))
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (-(2 * (m : ℝ) + 1) * Real.pi) ((2 * (m : ℝ) + 1) * Real.pi))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (-(2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.pi) ((2 * (m : ℝ) + 1) * Real.pi))
      (hf.intervalIntegrable (μ := MeasureTheory.volume) ((2 * (m : ℝ) + 1) * Real.pi) ((2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.pi))
    push_cast at h1 h2 ⊢
    rw [show 2 * Real.pi * ((m : ℝ) + 1) - Real.pi = (2 * (m : ℝ) + 1) * Real.pi by ring,
      show 2 * Real.pi * ((m : ℝ) + 1) + Real.pi = (2 * ((m : ℝ) + 1) + 1) * Real.pi by ring,
      show 2 * Real.pi * -((m : ℝ) + 1) - Real.pi = -(2 * ((m : ℝ) + 1) + 1) * Real.pi by ring,
      show 2 * Real.pi * -((m : ℝ) + 1) + Real.pi = -(2 * (m : ℝ) + 1) * Real.pi by ring]
    linear_combination -h1 - h2

private lemma harmonic_band_sum_le (A : ℕ) :
    ∃ (c_den C_harm : ℝ), 0 < c_den ∧ 0 < C_harm ∧
      ∀ (Q : ℕ) {Δ A_u r : ℝ}, 0 < Δ → 0 < r → r < 1 →
        2 * (1 - r) ≤ c_den * (max 1 (Q : ℝ)) ^ (-(18 : ℝ)) →
        ‖(1 / (2 * Real.pi : ℂ)) * ∑ q ∈ Finset.Icc 1 Q,
          ((∫ s in (-Real.pi)..Real.pi, trapezoidBSplineHat (A + 35) Δ (2 * Real.pi * (q : ℝ) + s) *
              Complex.exp (-Complex.I * ((2 * Real.pi * (q : ℝ) + s : ℝ) : ℂ) * (A_u : ℂ)) /
              ((1 : ℂ) - (r : ℂ) * geomStepCharFun (2 * Real.pi * (q : ℝ) + s))) +
           (∫ s in (-Real.pi)..Real.pi, trapezoidBSplineHat (A + 35) Δ (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s) *
              Complex.exp (-Complex.I * ((2 * Real.pi * ((-(q : ℤ)) : ℝ) + s : ℝ) : ℂ) * (A_u : ℂ)) /
              ((1 : ℂ) - (r : ℂ) * geomStepCharFun (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s))))‖ ≤
        2 * C_harm * Δ ^ (-((A + 35 : ℕ) : ℝ)) := by
  obtain ⟨c_irr, hc_irr, hmeas⟩ := OddCTwoLogWuKappa9Adapter.log2_3_dist_int_ge_kappa9
  obtain ⟨c_den, hc_den, hden⟩ := norm_one_sub_geomStepCharFun_ge_of_irrationality_measure (μ := 9) (by norm_num) hc_irr hmeas
  obtain ⟨C_harm, hC_harm, hharm⟩ := harmonic_tail_sum_uniform_le (μ := 9) (A := (A : ℝ)) (k := A + 35)
    (by norm_num) hc_irr (Nat.cast_nonneg A) (by push_cast; linarith) hmeas
  refine ⟨c_den, C_harm, hc_den, hC_harm, fun Q {Δ A_u r} hΔ hr hrt hε => ?_⟩
  have hpi := Real.pi_pos; have hε_pos : 0 < 1 - r := by linarith
  have hcont_f : Continuous (fun ξ : ℝ => trapezoidBSplineHat (A + 35) Δ ξ *
      Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) / ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)) :=
    continuous_fBase_div (A + 35) Δ A_u r hr hrt
  have hcont_g : ∀ qz : ℤ, qz ≠ 0 → ContinuousOn (fun s : ℝ => ‖trapezoidBSplineHat (A + 35) Δ (2 * Real.pi * (qz : ℝ) + s)‖ /
      ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (qz : ℝ) + s)‖) (Set.Icc (-Real.pi) Real.pi) := fun qz hqz =>
    ((continuous_trapezoidBSplineHat (A + 35) Δ).comp (continuous_const.add continuous_id)).norm.continuousOn.div
      ((continuous_const.sub (continuous_geomStepCharFun.comp (continuous_const.add continuous_id))).norm.continuousOn)
      fun s hs hz => by
        have h := hden qz hqz s hs.1 hs.2; rw [hz] at h
        have hqpos : (0 : ℝ) < |(qz : ℝ)| := abs_pos.mpr (by exact_mod_cast hqz)
        exact absurd h (not_le_of_gt (mul_pos hc_den (Real.rpow_pos_of_pos hqpos _)))
  have hpert : ∀ (qz : ℤ) (q : ℕ), q ∈ Finset.Icc 1 Q → |qz| = (q : ℤ) → ∀ s ∈ Set.Icc (-Real.pi) Real.pi,
      ‖trapezoidBSplineHat (A + 35) Δ (2 * Real.pi * (qz : ℝ) + s) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (qz : ℝ) + s : ℝ) : ℂ) * (A_u : ℂ)) /
          ((1 : ℂ) - (r : ℂ) * geomStepCharFun (2 * Real.pi * (qz : ℝ) + s))‖ ≤
        2 * (‖trapezoidBSplineHat (A + 35) Δ (2 * Real.pi * (qz : ℝ) + s)‖ /
          ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (qz : ℝ) + s)‖) := fun qz q hq hqa s hs => by
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1; have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    have hqz_ne : qz ≠ 0 := by intro h; rw [h, abs_zero] at hqa; omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hqa_r : |(qz : ℝ)| = (q : ℝ) := by exact_mod_cast hqa
    have hlow : c_den * (q : ℝ) ^ (-(18 : ℝ)) ≤ ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (qz : ℝ) + s)‖ := by
      have h := hden qz hqz_ne s hs.1 hs.2; rw [hqa_r, show -(2 * (9 : ℝ)) = -(18 : ℝ) by norm_num] at h; exact h
    have hε_le : 2 * (1 - r) ≤ ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (qz : ℝ) + s)‖ :=
      hε.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hq_pos
        (le_trans (by exact_mod_cast hqQ) (le_max_right _ _)) (by norm_num)) hc_den.le).trans hlow)
    have hden_r : (1 / 2 : ℝ) * ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (qz : ℝ) + s)‖ ≤
        ‖(1 : ℂ) - (r : ℂ) * geomStepCharFun (2 * Real.pi * (qz : ℝ) + s)‖ := by
      have htri := norm_sub_norm_le ((1 : ℂ) - geomStepCharFun (2 * Real.pi * (qz : ℝ) + s))
        (-(((1 - r : ℝ) : ℂ) * geomStepCharFun (2 * Real.pi * (qz : ℝ) + s)))
      rw [show (1 : ℂ) - geomStepCharFun (2 * Real.pi * (qz : ℝ) + s) -
          (-(((1 - r : ℝ) : ℂ) * geomStepCharFun (2 * Real.pi * (qz : ℝ) + s))) =
          (1 : ℂ) - (r : ℂ) * geomStepCharFun (2 * Real.pi * (qz : ℝ) + s) by push_cast; ring,
        norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos] at htri
      nlinarith [norm_geomStepCharFun_le_one (2 * Real.pi * (qz : ℝ) + s), hε_le]
    have hpos_d : 0 < ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (qz : ℝ) + s)‖ := lt_of_lt_of_le (by linarith) hε_le
    rw [norm_div, norm_mul, norm_exp_neg_I_mul, mul_one]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden_r).trans_eq (by ring)
  have hsum_le : ‖∑ q ∈ Finset.Icc 1 Q,
      ((∫ s in (-Real.pi)..Real.pi, trapezoidBSplineHat (A + 35) Δ (2 * Real.pi * (q : ℝ) + s) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (q : ℝ) + s : ℝ) : ℂ) * (A_u : ℂ)) /
          ((1 : ℂ) - (r : ℂ) * geomStepCharFun (2 * Real.pi * (q : ℝ) + s))) +
       (∫ s in (-Real.pi)..Real.pi, trapezoidBSplineHat (A + 35) Δ (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s) *
          Complex.exp (-Complex.I * ((2 * Real.pi * ((-(q : ℤ)) : ℝ) + s : ℝ) : ℂ) * (A_u : ℂ)) /
          ((1 : ℂ) - (r : ℂ) * geomStepCharFun (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s))))‖ ≤
      2 * (2 * Real.pi) * C_harm * Δ ^ (-((A + 35 : ℕ) : ℝ)) := by
    have hgi : ∀ qz : ℤ, qz ≠ 0 → IntervalIntegrable (fun s : ℝ =>
        ‖trapezoidBSplineHat (A + 35) Δ (2 * Real.pi * (qz : ℝ) + s)‖ /
        ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (qz : ℝ) + s)‖) MeasureTheory.volume (-Real.pi) Real.pi :=
      fun qz hqz => ((hcont_g qz hqz).mono (Set.uIcc_of_le (by linarith)).le).intervalIntegrable
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun (q : ℕ) =>
      ∫ s in (-Real.pi)..Real.pi, 2 * (‖trapezoidBSplineHat (A + 35) Δ (2 * Real.pi * (q : ℝ) + s)‖ /
          ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (q : ℝ) + s)‖ +
        ‖trapezoidBSplineHat (A + 35) Δ (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s)‖ /
          ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s)‖)) fun q hq => ?_).trans ?_)
    · have hq1 := (Finset.mem_Icc.mp hq).1
      have hqp : (q : ℤ) ≠ 0 := by omega
      have hqn : (-(q : ℤ)) ≠ 0 := by omega
      have hc_add : ∀ a : ℝ, IntervalIntegrable (fun s : ℝ =>
          ‖trapezoidBSplineHat (A + 35) Δ (a + s) * Complex.exp (-Complex.I * ((a + s : ℝ) : ℂ) * (A_u : ℂ)) /
            ((1 : ℂ) - (r : ℂ) * geomStepCharFun (a + s))‖) MeasureTheory.volume (-Real.pi) Real.pi :=
        fun a => ((hcont_f.comp (continuous_const.add continuous_id)).norm).intervalIntegrable _ _
      have hp := (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
        (intervalIntegral.integral_mono_on (by linarith) (hc_add (2 * Real.pi * (q : ℝ)))
          ((hgi (q : ℤ) hqp).const_mul 2) fun s hs => by
            have hh := hpert (q : ℤ) q hq (abs_of_nonneg (by omega)) s hs; push_cast at hh ⊢; exact hh)
      have hn := (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
        (intervalIntegral.integral_mono_on (by linarith) (hc_add (2 * Real.pi * ((-(q : ℤ)) : ℝ)))
          ((hgi (-(q : ℤ)) hqn).const_mul 2) fun s hs => hpert (-(q : ℤ)) q hq (by rw [abs_neg, abs_of_nonneg (by omega)]) s hs)
      exact (norm_add_le _ _).trans ((add_le_add hp hn).trans_eq (by
        rw [← intervalIntegral.integral_add ((hgi (q : ℤ) hqp).const_mul 2) ((hgi (-(q : ℤ)) hqn).const_mul 2)]
        exact intervalIntegral.integral_congr fun s _ => by push_cast; ring))
    · rw [← intervalIntegral_sum_finset (Finset.Icc 1 Q) fun q hq => by
        have hq1 := (Finset.mem_Icc.mp hq).1; exact ((hgi (q : ℤ) (by omega)).add (hgi (-(q : ℤ)) (by omega))).const_mul 2]
      refine (intervalIntegral.integral_mono_on (g := fun _ => 2 * C_harm * Δ ^ (-((A + 35 : ℕ) : ℝ))) (by linarith)
        (intervalIntegrable_sum_finset (Finset.Icc 1 Q) fun q hq => by
          have hq1 := (Finset.mem_Icc.mp hq).1; exact ((hgi (q : ℤ) (by omega)).add (hgi (-(q : ℤ)) (by omega))).const_mul 2)
        intervalIntegrable_const fun s hs => by
          have hmul : ∑ q ∈ Finset.Icc 1 Q, 2 * (‖trapezoidBSplineHat (A + 35) Δ (2 * Real.pi * (q : ℝ) + s)‖ /
              ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (q : ℝ) + s)‖ +
            ‖trapezoidBSplineHat (A + 35) Δ (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s)‖ /
              ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s)‖) =
            2 * ∑ q ∈ Finset.Icc 1 Q, (‖trapezoidBSplineHat (A + 35) Δ (2 * Real.pi * (q : ℝ) + s)‖ /
              ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (q : ℝ) + s)‖ +
            ‖trapezoidBSplineHat (A + 35) Δ (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s)‖ /
              ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s)‖) := (Finset.mul_sum _ _ _).symm
          rw [hmul]; exact (mul_le_mul_of_nonneg_left (hharm Q Δ hΔ s hs.1 hs.2) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  rw [norm_mul, show (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [hpi.ne'])

private lemma abel_sum_fourier_approx {k : ℕ} (hk : 2 ≤ k) {Δ R A_u r : ℝ}
    (hΔ : 0 < Δ) (hR : 0 < R) (hr0 : 0 < r) (hr1 : r < 1) :
    ‖((∑' m : ℕ, r ^ m * geomRealTupleExpect m (fun l =>
          trapezoidBSpline k Δ ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u)) : ℝ) : ℂ) -
        (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-R)..R,
          trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) /
            ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)‖ ≤
      (1 / (1 - r)) * (2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / (R * Δ)) ^ k := by
  have hpi := Real.pi_pos; have hε : 0 < 1 - r := by linarith
  let E : ℕ → ℝ := fun m => geomRealTupleExpect m (fun l =>
    trapezoidBSpline k Δ ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u))
  have hE_bd : ∀ m, 0 ≤ E m ∧ E m ≤ 1 := fun m =>
    ⟨geomRealTupleExpect_nonneg fun _ _ _ => (trapezoidBSpline_mem_Icc (by omega) hΔ _).1,
     geomRealTupleExpect_le_const m 1 zero_le_one _ fun _ _ _ => trapezoidBSpline_mem_Icc (by omega) hΔ _⟩
  have hsumm : Summable (fun m : ℕ => r ^ m * E m) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (pow_nonneg hr0.le m) (hE_bd m).1)
      (fun m => by nlinarith [hE_bd m, pow_nonneg hr0.le m]) (summable_geometric_of_lt_one hr0.le hr1)
  have hsum_lim : Filter.Tendsto (fun N : ℕ => ((∑ m ∈ Finset.range N, r ^ m * E m : ℝ) : ℂ))
      Filter.atTop (nhds ((∑' m : ℕ, r ^ m * E m : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hsumm.hasSum.tendsto_sum_nat
  let gξ : ℝ → ℂ := fun ξ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ))
  have hcg : Continuous gξ := continuous_fBase k Δ A_u
  have hint_lim : Filter.Tendsto (fun N : ℕ =>
      (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-R)..R, gξ ξ * ∑ m ∈ Finset.range N, ((r : ℂ) * geomStepCharFun ξ) ^ m)
      Filter.atTop (nhds ((1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-R)..R, gξ ξ / ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ))) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    have hpow0 : Filter.Tendsto (fun N : ℕ => (R * Δ / (2 * Real.pi * (1 - r))) * r ^ N) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (R * Δ / (2 * Real.pi * (1 - r)))
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hpow0) δ hδ
    refine ⟨N₀, fun N hN => ?_⟩
    have hc1 : Continuous (fun ξ : ℝ => gξ ξ * ∑ m ∈ Finset.range N, ((r : ℂ) * geomStepCharFun ξ) ^ m) :=
      hcg.mul (continuous_sum_finset (Finset.range N) fun m _ => (continuous_const.mul continuous_geomStepCharFun).pow m)
    have hc2 : Continuous (fun ξ : ℝ => gξ ξ / ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)) :=
      continuous_fBase_div k Δ A_u r hr0 hr1
    rw [dist_eq_norm, ← mul_sub, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hpt : ∀ ξ : ℝ, ‖gξ ξ * (∑ m ∈ Finset.range N, ((r : ℂ) * geomStepCharFun ξ) ^ m) -
        gξ ξ / ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)‖ ≤ (Δ / 2) * (r ^ N / (1 - r)) := fun ξ => by
      have hd_lb := norm_one_sub_r_charFun_lb hr0 ξ
      have hz_ne : (1 : ℂ) - (r : ℂ) * geomStepCharFun ξ ≠ 0 := by intro h0; rw [h0, norm_zero] at hd_lb; linarith
      have hgeom : ∑ m ∈ Finset.range N, ((r : ℂ) * geomStepCharFun ξ) ^ m - ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)⁻¹ =
          -((r : ℂ) * geomStepCharFun ξ) ^ N / ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ) := by
        have h1 : (r : ℂ) * geomStepCharFun ξ - 1 ≠ 0 := fun h => hz_ne (by linear_combination -h)
        rw [geom_sum_eq (fun h => hz_ne (by linear_combination -h))]; field_simp [hz_ne, h1]; ring
      rw [show gξ ξ * ∑ m ∈ Finset.range N, ((r : ℂ) * geomStepCharFun ξ) ^ m - gξ ξ / ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ) =
        gξ ξ * (∑ m ∈ Finset.range N, ((r : ℂ) * geomStepCharFun ξ) ^ m - ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)⁻¹) by
          simp only [div_eq_mul_inv]; ring, hgeom, norm_mul (gξ ξ), norm_div, norm_neg, norm_pow, norm_mul (r : ℂ),
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      have hgb : ‖gξ ξ‖ ≤ Δ / 2 := by
        dsimp [gξ]; rw [norm_mul, norm_exp_neg_I_mul, mul_one]; exact norm_trapezoidBSplineHat_le_half_delta hΔ ξ
      exact mul_le_mul hgb (div_le_div₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_geomStepCharFun_le_one ξ]) N) hε hd_lb) (by positivity) (by positivity)
    have hbd : ‖(1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-R)..R,
        (gξ ξ * ∑ m ∈ Finset.range N, ((r : ℂ) * geomStepCharFun ξ) ^ m - gξ ξ / ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ))‖ ≤
        (R * Δ / (2 * Real.pi * (1 - r))) * r ^ N := by
      rw [norm_mul, show (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hint_le : ‖∫ ξ in (-R)..R,
          (gξ ξ * ∑ m ∈ Finset.range N, ((r : ℂ) * geomStepCharFun ξ) ^ m - gξ ξ / ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ))‖ ≤
          (R - -R) * ((Δ / 2) * (r ^ N / (1 - r))) :=
        (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
          ((intervalIntegral.integral_mono_on (g := fun _ => (Δ / 2) * (r ^ N / (1 - r))) (by linarith)
            ((hc1.sub hc2).norm.intervalIntegrable _ _) intervalIntegrable_const fun ξ _ => hpt ξ).trans_eq
            (by rw [intervalIntegral.integral_const, smul_eq_mul]))
      exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
        (by field_simp [hpi.ne', hε.ne']; ring)
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt
    exact lt_of_le_of_lt hbd hlt
  refine le_of_tendsto ((continuous_norm.tendsto _).comp (hsum_lim.sub hint_lim)) (Filter.Eventually.of_forall fun N => ?_)
  dsimp only [Function.comp_apply]
  have hsum_int : (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-R)..R, gξ ξ * ∑ m ∈ Finset.range N, ((r : ℂ) * geomStepCharFun ξ) ^ m =
      ∑ m ∈ Finset.range N, (r ^ m : ℂ) * ((1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-R)..R, gξ ξ * (geomStepCharFun ξ) ^ m) := by
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral_sum_finset (Finset.range N) (f := fun m ξ => gξ ξ * ((r : ℂ) * geomStepCharFun ξ) ^ m)
      (fun m _ => (hcg.mul ((continuous_const.mul continuous_geomStepCharFun).pow m)).intervalIntegrable _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show ∫ ξ in (-R)..R, gξ ξ * ((r : ℂ) * geomStepCharFun ξ) ^ m = (r : ℂ) ^ m * ∫ ξ in (-R)..R, gξ ξ * (geomStepCharFun ξ) ^ m by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun _ _ => by rw [mul_pow]; ring]; ring
  rw [hsum_int, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
  have hstep : ∑ m ∈ Finset.range N, ‖((r ^ m * E m : ℝ) : ℂ) - (r ^ m : ℂ) * ((1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-R)..R, gξ ξ * (geomStepCharFun ξ) ^ m)‖ ≤
      (∑ m ∈ Finset.range N, r ^ m) * ((2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / (R * Δ)) ^ k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact mul_le_mul_of_nonneg_left (geomRealTupleExpect_trapezoidBSpline_fourier_approx hk hΔ hR A_u m) (pow_nonneg hr0.le m)
  have hgs : ∑ m ∈ Finset.range N, r ^ m ≤ 1 / (1 - r) :=
    ((Summable.sum_le_tsum (Finset.range N) (fun _ _ => pow_nonneg hr0.le _) (summable_geometric_of_lt_one hr0.le hr1)).trans_eq
      (tsum_geometric_of_lt_one hr0.le hr1)).trans_eq (one_div _).symm
  exact (norm_sum_le _ _).trans (hstep.trans ((mul_le_mul_of_nonneg_right hgs (by positivity)).trans_eq (by ring)))

/-! ## 3. Unconditional Arbitrary-`A` B-Spline Finite Renewal Theorem -/

private lemma bernoulli_one_sub_pow_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (m : ℕ) :
    1 - (1 - ε) ^ m ≤ (m : ℝ) * ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : (1 - ε) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ, Nat.cast_succ]; nlinarith

private lemma exp_neg_le_factorial_div_pow {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (A : ℕ) :
    Real.exp (-c * x) ≤ ((A.factorial : ℝ) / c ^ A) * x ^ (-(A : ℝ)) := by
  rw [show Real.exp (-c * x) = (Real.exp (c * x))⁻¹ by rw [← Real.exp_neg]; ring_nf, Real.rpow_neg hx.le, Real.rpow_natCast]
  exact (inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp (c * x) (by positivity) A)).trans_eq
    (by rw [inv_div, mul_pow]; field_simp [pow_ne_zero A hc.ne', pow_ne_zero A hx.ne'])

private lemma finite_to_abel_renewal_err {A L M : ℕ} {A_u Δ r : ℝ}
    (hL4 : (4 : ℝ) ≤ (L : ℝ)) (hAu_lo : (L : ℝ) / 200 ≤ A_u) (hΔ_lo : (L : ℝ) / 200 ≤ Δ)
    (hmargin : (L : ℝ) / 40 ≤ (M : ℝ) * (2 - Real.log 3 / Real.log 2) - (A_u + Δ)) (hM_le : (M : ℝ) ≤ (L : ℝ))
    (hr_pos : 0 < r) (hr_lt : r < 1) (h1r : 1 - r = (L : ℝ) ^ (-((3 * A + 80 : ℕ) : ℝ))) (hA : 1 ≤ A) :
    |∑ m ∈ Finset.Icc 1 M, geomRealTupleExpect m (fun l =>
          trapezoidBSpline (A + 35) Δ ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u)) -
      ∑' m : ℕ, r ^ m * geomRealTupleExpect m (fun l =>
          trapezoidBSpline (A + 35) Δ ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u))| ≤
    (1 + (A.factorial : ℝ) / (1 / 256000 : ℝ) ^ A / (1 - Real.exp (-(1 / 12800 : ℝ)))) * (L : ℝ) ^ (-(A : ℝ)) := by
  set k : ℕ := A + 35
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
  have hAu_pos : 0 < A_u := by linarith
  have hΔ_pos : 0 < Δ := by linarith
  have hε_pos : 0 < 1 - r := by linarith
  let E : ℕ → ℝ := fun m => geomRealTupleExpect m (fun l =>
    trapezoidBSpline k Δ ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u))
  have hE_bd : ∀ m, 0 ≤ E m ∧ E m ≤ 1 := fun m =>
    ⟨geomRealTupleExpect_nonneg fun _ _ _ => (trapezoidBSpline_mem_Icc (by omega) hΔ_pos _).1,
     geomRealTupleExpect_le_const m 1 zero_le_one _ fun _ _ _ => trapezoidBSpline_mem_Icc (by omega) hΔ_pos _⟩
  have hsumm : Summable (fun m : ℕ => r ^ m * E m) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (pow_nonneg hr_pos.le m) (hE_bd m).1)
      (fun m => by nlinarith [hE_bd m, pow_nonneg hr_pos.le m]) (summable_geometric_of_lt_one hr_pos.le hr_lt)
  have hE0 : E 0 = 0 := by
    change trapezoidBSpline k Δ ((0 : ℝ) - (0 : ℝ) * (Real.log 3 / Real.log 2) - A_u) = 0
    exact trapezoidBSpline_eq_zero_of_outside (by omega) hΔ_pos (Or.inl (by linarith))
  have hsplit_t := (hsumm.sum_add_tsum_nat_add (M + 1)).symm
  have hrange_eq : ∑ m ∈ Finset.range (M + 1), r ^ m * E m = ∑ m ∈ Finset.Icc 1 M, r ^ m * E m := by
    have : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by ext m; simp; omega
    rw [this, Finset.sum_insert (by simp), hE0, mul_zero, zero_add]
  have hmid : ∑ m ∈ Finset.Icc 1 M, E m - ∑ m ∈ Finset.Icc 1 M, r ^ m * E m ≤ (L : ℝ) ^ (-(A : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ m ∈ Finset.Icc 1 M, (E m - r ^ m * E m)
        ≤ ∑ _m ∈ Finset.Icc 1 M, ((M : ℝ) * (1 - r)) := Finset.sum_le_sum fun m hm => by
          have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
          have hber : 1 - r ^ m ≤ (M : ℝ) * (1 - r) := by
            have := bernoulli_one_sub_pow_le hε_pos.le (by linarith) m; rw [show 1 - (1 - r) = r by ring] at this
            exact this.trans (mul_le_mul_of_nonneg_right hmM hε_pos.le)
          have he0 := (hE_bd m).1; have he1 := (hE_bd m).2
          calc E m - r ^ m * E m = (1 - r ^ m) * E m := by ring
            _ ≤ ((M : ℝ) * (1 - r)) * 1 := mul_le_mul hber he1 he0 (mul_nonneg (Nat.cast_nonneg M) hε_pos.le)
            _ = (M : ℝ) * (1 - r) := mul_one _
      _ = (M : ℝ) ^ 2 * (1 - r) := by simp [Finset.sum_const, Nat.card_Icc]; ring
      _ ≤ (L : ℝ) ^ (2 : ℝ) * (1 - r) := by
          rw [show (L : ℝ) ^ (2 : ℝ) = (L : ℝ) ^ (2 : ℕ) by norm_cast]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2) hε_pos.le
      _ = (L : ℝ) ^ ((2 : ℝ) - ((3 * A + 80 : ℕ) : ℝ)) := by rw [h1r, ← Real.rpow_add hL_pos]; ring_nf
      _ ≤ (L : ℝ) ^ (-(A : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by push_cast; linarith)
  have hmid_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 M, E m - ∑ m ∈ Finset.Icc 1 M, r ^ m * E m := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun m _ => by nlinarith [(hE_bd m).1, pow_le_one₀ hr_pos.le hr_lt.le (n := m)]
  have hM_lo : (L : ℝ) / 20 ≤ (M : ℝ) := by
    have h1 : (7 : ℝ) / 200 * (L : ℝ) ≤ (M : ℝ) * muS := by unfold muS at *; linarith
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith [muS_lt_five_twelfths, hMnn]
  have hq_exp : Real.exp (-(1 / 12800 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsum_e : Summable (fun n : ℕ => Real.exp (-(M : ℝ) / 12800) * (Real.exp (-(1 / 12800 : ℝ))) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hq_exp).mul_left _
  have hle_t : ∑' n : ℕ, r ^ (n + (M + 1)) * E (n + (M + 1)) ≤
      Real.exp (-(M : ℝ) / 12800) * (1 - Real.exp (-(1 / 12800 : ℝ)))⁻¹ := by
    have h0 := Summable.tsum_le_tsum (fun n => by
      have hm : n + (M + 1) ≥ 1 := by omega
      have hgap : ((n + (M + 1) : ℕ) : ℝ) * (2 - Real.log 3 / Real.log 2) - (A_u + Δ) ≥ ((n + (M + 1) : ℕ) : ℝ) / 40 := by
        push_cast; have h2l : (2 / 5 : ℝ) < 2 - Real.log 3 / Real.log 2 := muS_gt_two_fifths
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [hnn, hM_le, hmargin]
      have hub := geomRealTupleExpect_trapezoidBSpline_upper_tail (k := k) (by omega) hΔ_pos (by positivity) hm hgap
      have hmp : (0 : ℝ) < ((n + (M + 1) : ℕ) : ℝ) := by exact_mod_cast hm
      rw [show (((n + (M + 1) : ℕ) : ℝ) / 40) ^ 2 / (8 * ((n + (M + 1) : ℕ) : ℝ)) =
        ((n + (M + 1) : ℕ) : ℝ) / 12800 by field_simp [hmp.ne']; ring, min_eq_left (by linarith)] at hub
      calc r ^ (n + (M + 1)) * E (n + (M + 1)) ≤ 1 * Real.exp (-(((n + (M + 1) : ℕ) : ℝ) / 12800)) :=
            mul_le_mul (pow_le_one₀ hr_pos.le hr_lt.le) hub (hE_bd _).1 zero_le_one
        _ ≤ Real.exp (-(M : ℝ) / 12800) * (Real.exp (-(1 / 12800 : ℝ))) ^ n := by
            rw [one_mul, ← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr; push_cast; linarith)
      (hsumm.comp_injective (add_left_injective (M + 1))) hsum_e
    rwa [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hq_exp] at h0
  have hexp_L := (Real.exp_le_exp.mpr (by linarith [hM_lo] : -(M : ℝ) / 12800 ≤ -(1 / 256000 : ℝ) * (L : ℝ))).trans
    (exp_neg_le_factorial_div_pow (by norm_num : (0 : ℝ) < 1 / 256000) hL_pos A)
  have htail : ∑' n : ℕ, r ^ (n + (M + 1)) * E (n + (M + 1)) ≤
      ((A.factorial : ℝ) / (1 / 256000 : ℝ) ^ A / (1 - Real.exp (-(1 / 12800 : ℝ)))) * (L : ℝ) ^ (-(A : ℝ)) :=
    hle_t.trans (by
      rw [div_eq_mul_inv (a := (A.factorial : ℝ) / _), mul_right_comm]
      exact mul_le_mul_of_nonneg_right hexp_L (inv_nonneg.mpr (by linarith)))
  have htail_nn : 0 ≤ ∑' n : ℕ, r ^ (n + (M + 1)) * E (n + (M + 1)) := tsum_nonneg fun _ => mul_nonneg (pow_nonneg hr_pos.le _) (hE_bd _).1
  change |∑ m ∈ Finset.Icc 1 M, E m - ∑' m : ℕ, r ^ m * E m| ≤ _
  rw [hsplit_t, hrange_eq, abs_le]; constructor <;> linarith

/-- **Unconditional arbitrary-`A` B-spline finite renewal sum approximation.**
For every `A : ℕ` (`A ≥ 1`), there exist `C_ren > 0` and `L_ren ≥ 4` such that for all `L, M : ℕ`
and `A_u, Δ : ℝ` in the renewal window (`M * (2 - log₂ 3) - (A_u + Δ) ≥ L / 40`, `M ≤ L`), the
finite renewal sum matches `(Δ / 2) / (2 - log₂ 3)` to within `C_ren * L^(-A)`. -/
theorem bspline_finite_renewal_sum_approx (A : ℕ) (hA : 1 ≤ A) :
    ∃ C_ren L_ren : ℝ, 0 < C_ren ∧ 4 ≤ L_ren ∧
      ∀ (L M : ℕ) (A_u Δ : ℝ), L_ren ≤ (L : ℝ) →
        (L : ℝ) / 200 ≤ A_u → A_u ≤ (L : ℝ) / 4 →
        (L : ℝ) / 200 ≤ Δ → Δ ≤ (L : ℝ) / 4 →
        (L : ℝ) / 40 ≤ (M : ℝ) * (2 - Real.log 3 / Real.log 2) - (A_u + Δ) →
        (M : ℝ) ≤ (L : ℝ) →
        |∑ m ∈ Finset.Icc 1 M,
            geomRealTupleExpect m (fun l =>
              trapezoidBSpline (A + 35) Δ ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u)) -
          (Δ / 2) / (2 - Real.log 3 / Real.log 2)| ≤
          C_ren * (L : ℝ) ^ (-(A : ℝ)) := by
  set k : ℕ := A + 35
  have hk2 : 2 ≤ k := by omega
  have hpi := Real.pi_pos
  obtain ⟨M_H1, hM_H1, hmain⟩ := main_band_approx (k := k) hk2
  obtain ⟨c_den, C_harm, hc_den, hC_harm, hharm⟩ := harmonic_band_sum_le A
  let C_tail : ℝ := (A.factorial : ℝ) / (1 / 256000 : ℝ) ^ A / (1 - Real.exp (-(1 / 12800 : ℝ)))
  let C_four : ℝ := (2 / (Real.pi * (k : ℝ))) * (800 * (k : ℝ) / Real.pi) ^ k
  let C_p1 : ℝ := (2 / (Real.pi ^ 2 * (1 / 5) * (k : ℝ))) * (1600 * (k : ℝ) / Real.pi) ^ k
  let C_h1a : ℝ := (1 / 4) * M_H1 * (200 : ℝ) ^ k
  let C_h1b : ℝ := 12000 * (3200 * (k : ℝ) / Real.pi) ^ k
  let C_hm : ℝ := 2 * C_harm * (200 : ℝ) ^ k
  have hC_tail : 0 < C_tail := by
    dsimp [C_tail]
    have hexp : Real.exp (-(1 / 12800 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact div_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos A)) (pow_pos (by norm_num) A)) (by linarith)
  have hC_pos : 0 < (1 + C_tail) + C_four + (2 + 3 + C_p1 + 750 + 6000 * Real.pi + C_h1a + C_h1b + C_hm) := by
    dsimp [C_four, C_p1, C_h1a, C_h1b, C_hm]; positivity
  refine ⟨(1 + C_tail) + C_four + (2 + 3 + C_p1 + 750 + 6000 * Real.pi + C_h1a + C_h1b + C_hm),
    max 4 (2 ^ 19 / c_den), hC_pos, le_max_left _ _, fun L M A_u Δ hL hAu_lo hAu_hi hΔ_lo hΔ_hi hmargin hM_le => ?_⟩
  have hL4 : (4 : ℝ) ≤ (L : ℝ) := (le_max_left _ _).trans hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
  have hAu_pos : 0 < A_u := by linarith
  have hΔ_pos : 0 < Δ := by linarith
  let Q : ℕ := ⌈(L : ℝ) ^ 4⌉₊
  have hQ_ge1 : 1 ≤ Q := Nat.ceil_pos.mpr (by positivity)
  have hQ_hi : (Q : ℝ) ≤ 2 * (L : ℝ) ^ 4 := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (L : ℝ) ^ 4), one_le_pow₀ hL_ge1 (n := 4)]
  let R : ℝ := (2 * (Q : ℝ) + 1) * Real.pi
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_lo : 2 * Real.pi * (L : ℝ) ^ 4 ≤ R := by dsimp [R]; nlinarith [Nat.le_ceil ((L : ℝ) ^ 4)]
  let ε : ℝ := (L : ℝ) ^ (-((3 * A + 80 : ℕ) : ℝ))
  let r : ℝ := 1 - ε
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hL_pos _
  have hε_half : ε ≤ 1 / 2 :=
    (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by push_cast; linarith : -((3 * A + 80 : ℕ) : ℝ) ≤ -1)).trans
      (by rw [Real.rpow_neg_one]; exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ (L : ℝ))).trans_eq (by norm_num))
  have hr_lo : 1 / 2 ≤ r := by dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have h1r : 1 - r = ε := by dsimp [r]; ring
  have hfin_abel := finite_to_abel_renewal_err (A := A) hL4 hAu_lo hΔ_lo hmargin hM_le hr_pos hr_lt h1r hA
  have habel_f := abel_sum_fourier_approx hk2 hΔ_pos hR_pos hr_pos hr_lt (A_u := A_u)
  rw [h1r] at habel_f
  have hfour_err : (1 / ε) * (2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / (R * Δ)) ^ k ≤ C_four * (L : ℝ) ^ (-(A : ℝ)) := by
    have hRΔ : (Real.pi / 100) * (L : ℝ) ^ 5 ≤ R * Δ := by
      have hm := mul_le_mul hR_lo hΔ_lo (by positivity) hR_pos.le
      rwa [show 2 * Real.pi * (L : ℝ) ^ 4 * ((L : ℝ) / 200) = (Real.pi / 100) * (L : ℝ) ^ 5 by ring] at hm
    have hquot : 8 * (k : ℝ) / (R * Δ) ≤ (800 * (k : ℝ) / Real.pi) * (L : ℝ) ^ (-(5 : ℝ)) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hRΔ).trans_eq
        (by rw [Real.rpow_neg hL_pos.le, show (L : ℝ) ^ (5 : ℝ) = (L : ℝ) ^ (5 : ℕ) by norm_cast]; field_simp [Real.pi_pos.ne', hL_pos.ne']; ring)
    have hpow : (8 * (k : ℝ) / (R * Δ)) ^ k ≤ (800 * (k : ℝ) / Real.pi) ^ k * (L : ℝ) ^ (-(5 * (k : ℝ))) :=
      (pow_le_pow_left₀ (by positivity) hquot k).trans_eq
        (by rw [mul_pow, ← Real.rpow_natCast ((L : ℝ) ^ (-(5 : ℝ))), ← Real.rpow_mul hL_pos.le]; congr 2; ring)
    calc (1 / ε) * (2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / (R * Δ)) ^ k
        ≤ (1 / ε) * (2 / (Real.pi * (k : ℝ))) * ((800 * (k : ℝ) / Real.pi) ^ k * (L : ℝ) ^ (-(5 * (k : ℝ)))) := by gcongr
      _ = C_four * ((L : ℝ) ^ (((3 * A + 80 : ℕ) : ℝ)) * (L : ℝ) ^ (-(5 * (k : ℝ)))) := by
          dsimp [C_four, ε]; rw [one_div, ← Real.rpow_neg hL_pos.le, neg_neg]; ring
      _ = C_four * (L : ℝ) ^ (((3 * A + 80 : ℕ) : ℝ) - 5 * (k : ℝ)) := by rw [← Real.rpow_add hL_pos]; ring_nf
      _ ≤ C_four * (L : ℝ) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by dsimp [k]; push_cast; linarith)) (by dsimp [C_four]; positivity)
  have hsplit_R : (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-R)..R,
        trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) / ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ) =
      (1 / (2 * Real.pi : ℂ)) * (∫ ξ in (-Real.pi)..Real.pi,
        trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) / ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)) +
      (1 / (2 * Real.pi : ℂ)) * ∑ q ∈ Finset.Icc 1 Q,
        ((∫ s in (-Real.pi)..Real.pi, trapezoidBSplineHat k Δ (2 * Real.pi * (q : ℝ) + s) *
            Complex.exp (-Complex.I * ((2 * Real.pi * (q : ℝ) + s : ℝ) : ℂ) * (A_u : ℂ)) /
            ((1 : ℂ) - (r : ℂ) * geomStepCharFun (2 * Real.pi * (q : ℝ) + s))) +
         (∫ s in (-Real.pi)..Real.pi, trapezoidBSplineHat k Δ (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s) *
            Complex.exp (-Complex.I * ((2 * Real.pi * ((-(q : ℤ)) : ℝ) + s : ℝ) : ℂ) * (A_u : ℂ)) /
            ((1 : ℂ) - (r : ℂ) * geomStepCharFun (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s)))) := by
    have hc_int : Continuous (fun ξ : ℝ => trapezoidBSplineHat k Δ ξ *
        Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) / ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)) :=
      continuous_fBase_div k Δ A_u r hr_pos hr_lt
    have hsp := intervalIntegral_split_harmonics hc_int Q
    have hRneg : -R = -(2 * (Q : ℝ) + 1) * Real.pi := by dsimp [R]; ring
    rw [hRneg, show R = (2 * (Q : ℝ) + 1) * Real.pi from rfl, hsp, mul_add]
  have hε_harm : 2 * (1 - r) ≤ c_den * (max 1 (Q : ℝ)) ^ (-(18 : ℝ)) := by
    rw [h1r, max_eq_right (by exact_mod_cast hQ_ge1)]
    have hL_cden : (2 ^ 19 / c_den : ℝ) ≤ (L : ℝ) := (le_max_right _ _).trans hL
    have h1 : 2 ≤ (c_den / 2 ^ 18) * (L : ℝ) ^ (11 : ℝ) := by
      have h2 : 2 ≤ (c_den / 2 ^ 18) * (L : ℝ) := by
        rw [show (c_den / 2 ^ 18) * (L : ℝ) = 2 * ((L : ℝ) / (2 ^ 19 / c_den)) by field_simp [hc_den.ne']]
        linarith [(one_le_div (by positivity : (0 : ℝ) < 2 ^ 19 / c_den)).mpr hL_cden]
      have h11 : (L : ℝ) ≤ (L : ℝ) ^ (11 : ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num : (1 : ℝ) ≤ 11)
      exact h2.trans (mul_le_mul_of_nonneg_left h11 (by positivity))
    have hLHS : 2 * ε ≤ (c_den / 2 ^ 18) * (L : ℝ) ^ (-(72 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL_pos.le (-(83 : ℝ)))
      rw [mul_assoc, ← Real.rpow_add hL_pos, show (11 : ℝ) + -(83 : ℝ) = -(72 : ℝ) by norm_num] at hmul
      have h_e83 : -((3 * A + 80 : ℕ) : ℝ) ≤ -(83 : ℝ) := by
        have : 83 ≤ 3 * A + 80 := by omega
        exact neg_le_neg (by exact_mod_cast this)
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 h_e83) (by norm_num)).trans hmul
    exact hLHS.trans (by
      rw [show (c_den / 2 ^ 18) * (L : ℝ) ^ (-(72 : ℝ)) = c_den * (2 * (L : ℝ) ^ 4) ^ (-(18 : ℝ)) by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 4),
          ← Real.rpow_natCast (L : ℝ) 4, ← Real.rpow_mul hL_pos.le,
          show ((4 : ℕ) : ℝ) * -(18 : ℝ) = -(72 : ℝ) by norm_num,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) ^ (18 : ℝ) = (2 : ℝ) ^ (18 : ℕ) by norm_cast]; ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hQ_ge1) hQ_hi (by norm_num)) hc_den.le)
  have hharm_bd := hharm Q hΔ_pos hr_pos hr_lt hε_harm (A_u := A_u)
  let δξ : ℝ := (L : ℝ) ^ (-((A + 2 : ℕ) : ℝ))
  have hδξ_pos : 0 < δξ := Real.rpow_pos_of_pos hL_pos _
  have hmain_bd := hmain hΔ_pos hAu_pos hr_lo hr_lt hδξ_pos
    ((Real.rpow_le_one_of_one_le_of_nonpos hL_ge1 (by push_cast; linarith)).trans (by linarith [Real.pi_gt_three]))
  rw [h1r] at hmain_bd
  have hΔ_pow : ∀ c : ℝ, 0 ≤ c → (c / Δ) ^ k ≤ (200 * c) ^ k * (L : ℝ) ^ (-(A : ℝ)) := fun c hc => by
    have hq : c / Δ ≤ (200 * c) * (L : ℝ)⁻¹ :=
      (div_le_div_of_nonneg_left hc (by positivity) hΔ_lo).trans_eq (by field_simp [hL_pos.ne'])
    have hp : (c / Δ) ^ k ≤ (200 * c) ^ k * (L : ℝ) ^ (-(k : ℝ)) :=
      (pow_le_pow_left₀ (by positivity) hq k).trans_eq (by rw [mul_pow, inv_pow, ← Real.rpow_natCast (L : ℝ) k, ← Real.rpow_neg hL_pos.le])
    have hkA : -(k : ℝ) ≤ -(A : ℝ) := neg_le_neg (by exact_mod_cast (by omega : A ≤ k))
    exact hp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 hkA) (by positivity))
  have hAu_pow : Δ * M_H1 / A_u ^ k ≤ C_h1a * (L : ℝ) ^ (-(A : ℝ)) := by
    have h1 : Δ * M_H1 / A_u ^ k ≤ ((L : ℝ) / 4) * M_H1 / ((L : ℝ) / 200) ^ k :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hΔ_hi hM_H1.le) (by positivity) (pow_le_pow_left₀ (by positivity) hAu_lo k)
    have h2 : ((L : ℝ) / 4) * M_H1 / ((L : ℝ) / 200) ^ k = C_h1a * (L : ℝ) ^ ((1 : ℝ) - (k : ℝ)) := by
      rw [Real.rpow_sub hL_pos, Real.rpow_one, Real.rpow_natCast, div_pow]; dsimp [C_h1a]; field_simp [hL_pos.ne']
    have h1kA : (1 : ℝ) - (k : ℝ) ≤ -(A : ℝ) := by
      have : A + 1 ≤ k := by omega
      have hr : (A : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 h1kA) (by dsimp [C_h1a]; positivity))
  have ht1 : ε * Δ * (A_u + Δ) / (2 * (r * muS) ^ 2) ≤ 2 * (L : ℝ) ^ (-(A : ℝ)) := by
    have hnum_ub : Δ * (A_u + Δ) ≤ (L : ℝ) ^ (2 : ℝ) / 8 := by
      have hsq : Δ * (A_u + Δ) ≤ (L : ℝ) * (L : ℝ) / 8 :=
        (mul_le_mul hΔ_hi (by linarith : A_u + Δ ≤ (L : ℝ) / 2) (by linarith) (by linarith)).trans_eq (by ring)
      rwa [show (L : ℝ) * (L : ℝ) = (L : ℝ) ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]] at hsq
    have hden_lb : (1 / 25 : ℝ) ≤ (r * muS) ^ 2 := by
      have hrmu : (1 / 5 : ℝ) ≤ r * muS := by
        calc (1 / 5 : ℝ) = (1 / 2) * (2 / 5) := by norm_num
          _ ≤ r * muS := mul_le_mul hr_lo muS_gt_two_fifths.le (by norm_num) hr_pos.le
      calc (1 / 25 : ℝ) = (1 / 5) ^ 2 := by norm_num
        _ ≤ (r * muS) ^ 2 := pow_le_pow_left₀ (by norm_num) hrmu 2
    have h_e : (2 : ℝ) - ((3 * A + 80 : ℕ) : ℝ) ≤ -(A : ℝ) := by
      have hcast : (A : ℝ) + 2 ≤ ((3 * A + 80 : ℕ) : ℝ) := by exact_mod_cast (by omega : A + 2 ≤ 3 * A + 80)
      linarith
    have h1 : ε * Δ * (A_u + Δ) / (2 * (r * muS) ^ 2) ≤ (25 / 16 : ℝ) * (L : ℝ) ^ ((2 : ℝ) - ((3 * A + 80 : ℕ) : ℝ)) := by
      rw [mul_assoc]
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_ub hε_pos.le) (by norm_num : (0 : ℝ) < 2 * (1 / 25)) (by linarith)).trans_eq ?_
      dsimp [ε]
      rw [show (L : ℝ) ^ (-((3 * A + 80 : ℕ) : ℝ)) * ((L : ℝ) ^ (2 : ℝ) / 8) / (2 * (1 / 25)) =
        (25 / 16 : ℝ) * ((L : ℝ) ^ (2 : ℝ) * (L : ℝ) ^ (-((3 * A + 80 : ℕ) : ℝ))) by ring, ← Real.rpow_add hL_pos]
      rfl
    exact h1.trans (by
      have hrp := Real.rpow_le_rpow_of_exponent_le hL_ge1 h_e
      have hpos : 0 ≤ (L : ℝ) ^ (-(A : ℝ)) := Real.rpow_nonneg hL_pos.le _
      linarith [mul_le_mul_of_nonneg_left hrp (by norm_num : (0 : ℝ) ≤ 25 / 16)])
  have ht2 : 3 * Δ * ε ≤ 3 * (L : ℝ) ^ (-(A : ℝ)) := by
    have h_e2 : -((3 * A + 80 : ℕ) : ℝ) ≤ -(A : ℝ) - 1 := by
      rw [Nat.cast_add, Nat.cast_mul]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) A]
    have hLε : (L : ℝ) * ε ≤ (L : ℝ) ^ (-(A : ℝ)) := by
      calc (L : ℝ) * ε ≤ (L : ℝ) * (L : ℝ) ^ (-(A : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 h_e2) hL_pos.le
        _ = (L : ℝ) ^ ((1 : ℝ) + (-(A : ℝ) - 1)) := by rw [Real.rpow_add hL_pos, Real.rpow_one]
        _ = (L : ℝ) ^ (-(A : ℝ)) := by congr 1; ring
    have hΔL : Δ ≤ (L : ℝ) := by linarith only [hΔ_hi, hL_pos]
    calc 3 * Δ * ε ≤ 3 * (L : ℝ) * ε := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔL (by norm_num)) hε_pos.le
      _ = 3 * ((L : ℝ) * ε) := by ring
      _ ≤ 3 * (L : ℝ) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_left hLε (by norm_num)
  have ht3 : (2 / (Real.pi ^ 2 * r * muS * (k : ℝ))) * (8 * (k : ℝ) / (Real.pi * Δ)) ^ k ≤ C_p1 * (L : ℝ) ^ (-(A : ℝ)) := by
    have hrmu : (1 / 5 : ℝ) ≤ r * muS := by
      calc (1 / 5 : ℝ) = (1 / 2) * (2 / 5) := by norm_num
        _ ≤ r * muS := mul_le_mul hr_lo muS_gt_two_fifths.le (by norm_num) hr_pos.le
    have hpre : 2 / (Real.pi ^ 2 * r * muS * (k : ℝ)) ≤ 2 / (Real.pi ^ 2 * (1 / 5) * (k : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrmu (sq_nonneg Real.pi)) (Nat.cast_nonneg k))
    have hdp : (8 * (k : ℝ) / (Real.pi * Δ)) ^ k ≤ (200 * (8 * (k : ℝ) / Real.pi)) ^ k * (L : ℝ) ^ (-(A : ℝ)) := by
      rw [show 8 * (k : ℝ) / (Real.pi * Δ) = (8 * (k : ℝ) / Real.pi) / Δ by field_simp [hpi.ne', hΔ_pos.ne']]
      exact hΔ_pow (8 * (k : ℝ) / Real.pi) (by positivity)
    exact (mul_le_mul hpre hdp (by positivity) (by positivity)).trans_eq (by dsimp [C_p1]; ring)
  have ht4 : 3000 * Δ * δξ ≤ 750 * (L : ℝ) ^ (-(A : ℝ)) := by
    have h_e4 : -((A + 2 : ℕ) : ℝ) ≤ -(A : ℝ) - 1 := by
      rw [Nat.cast_add]; push_cast; linarith only []
    have hLδ : (L : ℝ) * δξ ≤ (L : ℝ) ^ (-(A : ℝ)) := by
      calc (L : ℝ) * δξ ≤ (L : ℝ) * (L : ℝ) ^ (-(A : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 h_e4) hL_pos.le
        _ = (L : ℝ) ^ ((1 : ℝ) + (-(A : ℝ) - 1)) := by rw [Real.rpow_add hL_pos, Real.rpow_one]
        _ = (L : ℝ) ^ (-(A : ℝ)) := by congr 1; ring
    calc 3000 * Δ * δξ ≤ 750 * ((L : ℝ) * δξ) := by
          have hm := mul_le_mul_of_nonneg_right hΔ_hi hδξ_pos.le; linarith only [hm]
      _ ≤ 750 * (L : ℝ) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_left hLδ (by norm_num)
  have ht5 : 22540 * Real.pi * Δ * ε / δξ ^ 2 ≤ 6000 * Real.pi * (L : ℝ) ^ (-(A : ℝ)) := by
    have hnum5 : 22540 * Real.pi * Δ * ε ≤ 6000 * Real.pi * (L : ℝ) * ε := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_hi (by positivity : 0 ≤ 22540 * Real.pi)) hε_pos.le
      have hnonneg : 0 ≤ Real.pi * (L : ℝ) * ε := by positivity
      linarith only [hm, hnonneg]
    have h1 : 22540 * Real.pi * Δ * ε / δξ ^ 2 ≤ 6000 * Real.pi * (L : ℝ) * ε / δξ ^ 2 :=
      div_le_div_of_nonneg_right hnum5 (sq_nonneg δξ)
    have hinv : (δξ ^ 2)⁻¹ = (L : ℝ) ^ (2 * ((A + 2 : ℕ) : ℝ)) := by
      dsimp [δξ]
      rw [← Real.rpow_natCast ((L : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) 2,
        ← Real.rpow_mul hL_pos.le, ← Real.rpow_neg hL_pos.le]; congr 1; ring
    have h_e5 : (1 : ℝ) + (-((3 * A + 80 : ℕ) : ℝ) + 2 * ((A + 2 : ℕ) : ℝ)) ≤ -(A : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add]; push_cast; linarith only []
    have h2 : (L : ℝ) * ε / δξ ^ 2 ≤ (L : ℝ) ^ (-(A : ℝ)) := by
      rw [div_eq_mul_inv, mul_assoc, hinv]; dsimp [ε]
      calc (L : ℝ) * ((L : ℝ) ^ (-((3 * A + 80 : ℕ) : ℝ)) * (L : ℝ) ^ (2 * ((A + 2 : ℕ) : ℝ)))
          = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-((3 * A + 80 : ℕ) : ℝ) + 2 * ((A + 2 : ℕ) : ℝ)) := by
            rw [Real.rpow_one, ← Real.rpow_add hL_pos]
        _ = (L : ℝ) ^ ((1 : ℝ) + (-((3 * A + 80 : ℕ) : ℝ) + 2 * ((A + 2 : ℕ) : ℝ))) := (Real.rpow_add hL_pos _ _).symm
        _ ≤ (L : ℝ) ^ (-(A : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL_ge1 h_e5
    exact h1.trans (by rw [mul_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity))
  have ht6 : 12000 * (16 * (k : ℝ) / (Real.pi * Δ)) ^ k ≤ C_h1b * (L : ℝ) ^ (-(A : ℝ)) := by
    have hdp : (16 * (k : ℝ) / (Real.pi * Δ)) ^ k ≤ (200 * (16 * (k : ℝ) / Real.pi)) ^ k * (L : ℝ) ^ (-(A : ℝ)) := by
      rw [show 16 * (k : ℝ) / (Real.pi * Δ) = (16 * (k : ℝ) / Real.pi) / Δ by field_simp [hpi.ne', hΔ_pos.ne']]
      exact hΔ_pow (16 * (k : ℝ) / Real.pi) (by positivity)
    exact (mul_le_mul_of_nonneg_left hdp (by norm_num)).trans_eq (by dsimp [C_h1b]; ring)
  have hhm : 2 * C_harm * Δ ^ (-(k : ℝ)) ≤ C_hm * (L : ℝ) ^ (-(A : ℝ)) := by
    have := hΔ_pow 1 zero_le_one; rw [one_div, inv_pow, ← Real.rpow_natCast Δ k, ← Real.rpow_neg hΔ_pos.le, mul_one] at this
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by dsimp [C_hm]; ring)
  have h3 : ‖(1 / (2 * Real.pi : ℂ)) * (∫ ξ in (-R)..R,
        trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) / ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)) -
      ((Δ / (2 * muS) : ℝ) : ℂ)‖ ≤ (2 + 3 + C_p1 + 750 + 6000 * Real.pi + C_h1a + C_h1b + C_hm) * (L : ℝ) ^ (-(A : ℝ)) := by
    rw [hsplit_R, show ∀ a b c : ℂ, a + b - c = (a - c) + b by intro a b c; ring]
    exact (norm_add_le _ _).trans (by
      have hm := hmain_bd.trans (by
        linarith only [ht1, ht2, ht3, ht4, ht5, ht6, hAu_pow] :
          _ ≤ (2 + 3 + C_p1 + 750 + 6000 * Real.pi + C_h1a + C_h1b) * (L : ℝ) ^ (-(A : ℝ)))
      have hh := hharm_bd.trans hhm
      exact (add_le_add hm hh).trans_eq (by ring))
  have h1 : ‖((∑ m ∈ Finset.Icc 1 M, geomRealTupleExpect m (fun l =>
        trapezoidBSpline k Δ ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u)) : ℝ) : ℂ) -
      ((∑' m : ℕ, r ^ m * geomRealTupleExpect m (fun l =>
        trapezoidBSpline k Δ ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u)) : ℝ) : ℂ)‖ ≤
      (1 + C_tail) * (L : ℝ) ^ (-(A : ℝ)) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hfin_abel
  have h2 := habel_f.trans hfour_err
  rw [show 2 - Real.log 3 / Real.log 2 = muS from rfl,
    show |∑ m ∈ Finset.Icc 1 M, geomRealTupleExpect m (fun l =>
          trapezoidBSpline k Δ ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u)) - (Δ / 2) / muS| =
      ‖((∑ m ∈ Finset.Icc 1 M, geomRealTupleExpect m (fun l =>
          trapezoidBSpline k Δ ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u)) : ℝ) : ℂ) - ((Δ / (2 * muS) : ℝ) : ℂ)‖ by
      rw [show (Δ / 2) / muS = Δ / (2 * muS) by ring, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]]
  have htri4 : ∀ a b c d : ℂ, ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := fun a b c d => by
    rw [show a - d = (a - b) + (b - c) + (c - d) by ring]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  exact (htri4 _ _ _ _).trans ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))

/-- Non-vacuity witness at `A = 1` confirming parameter feasibility for all sufficiently large `L`. -/
theorem bspline_finite_renewal_sum_approx_nonvacuous :
    ∃ C_ren L_ren : ℝ, 0 < C_ren ∧ 4 ≤ L_ren ∧
      ∀ (L : ℕ), L_ren ≤ (L : ℝ) →
        ∃ (M : ℕ) (A_u Δ : ℝ),
          (L : ℝ) / 200 ≤ A_u ∧ A_u ≤ (L : ℝ) / 4 ∧ (L : ℝ) / 200 ≤ Δ ∧ Δ ≤ (L : ℝ) / 4 ∧
          (L : ℝ) / 40 ≤ (M : ℝ) * (2 - Real.log 3 / Real.log 2) - (A_u + Δ) ∧ (M : ℝ) ≤ (L : ℝ) ∧
          |∑ m ∈ Finset.Icc 1 M, geomRealTupleExpect m (fun l =>
                trapezoidBSpline 36 Δ ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u)) -
            (Δ / 2) / (2 - Real.log 3 / Real.log 2)| ≤ C_ren * (L : ℝ) ^ (-(1 : ℝ)) := by
  obtain ⟨C_ren, L_ren, hC, hL, hmain⟩ := bspline_finite_renewal_sum_approx 1 le_rfl
  refine ⟨C_ren, max L_ren 100, hC, le_trans hL (le_max_left _ _), fun L hLL => ?_⟩
  have hL100 : (100 : ℝ) ≤ (L : ℝ) := (le_max_right _ _).trans hLL
  have hmu : (2 / 5 : ℝ) < 2 - Real.log 3 / Real.log 2 := muS_gt_two_fifths
  refine ⟨L, (L : ℝ) / 10, (L : ℝ) / 10, by linarith, by linarith, by linarith, by linarith,
    by nlinarith, le_rfl,
    hmain L L ((L : ℝ) / 10) ((L : ℝ) / 10) ((le_max_left _ _).trans hLL)
      (by linarith) (by linarith) (by linarith) (by linarith) (by nlinarith) le_rfl⟩

end

end PostTaoBridge.OddCBSplineAbelRenewalCore

/- APAF Bioinformatics | OddCBSplineAbelRenewalCore.lean | Approved | 2026-12-30 -/
