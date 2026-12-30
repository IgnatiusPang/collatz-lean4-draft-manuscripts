/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Fourier.Inversion
import PostTaoBridge.OddCTwoLogWuKappa9Adapter
import PostTaoBridge.OddCBSplineCharFuncBase
import PostTaoBridge.OddCTwistedFixedSumDFTBase
import PostTaoBridge.OddCBSplineFourierFejerBase

/-!
# Compact-Interval B-Spline Renewal Inversion Base (`PT #337a`, Wave 106)

Modular split of Wave 105's `OddCBSplineRenewalInversionBase.lean` (Part 2 of 2).
Uses `OddCBSplineFourierFejerBase.trapezoidBSpline_fourier_inversion_full` (Mathlib Fourier
inversion) to prove:
1. `trapezoidBSpline_compact_fourier_inversion`: quantitative compact-window Fourier inversion.
2. `geomRealTupleExpect_trapezoidBSpline_fourier_approx`: `m`-step geometric walk Fourier formula.
3. `exp_pole_fourier_compact_integral`: compact-window Abel-regularised simple pole evaluation.
4. `geomRealTupleExpect_trapezoidBSpline_upper_tail`: exact exponential Chernoff upper-`m` tail.

Zero `MeasureTheory` tokens appear in any exported theorem statement.

Attribution: Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`),
Idris Ali Shaik (`SSRN 7290240`, `aiXiv:2610.02411`, `FirstPassageLinearTransport`),
Lech Mazur (`aiXiv:2609.01706`, ProofAtlas / `Erdos1135`),
Jaan Allikvere (`doi:10.5281/zenodo.21499244`),
Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`, `24665380`),
rStation `collatz_10` (`fourier_wren`),
Maxwell Siegel & Rory O'Dwyer (`arXiv:2609.33018`),
and Terence Tao (`arXiv:1909.03562`).
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCBSplineRenewalInversionBase

open scoped BigOperators
open Real Complex Filter
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCTwoLogWuKappa9Adapter
open PostTaoBridge.OddCBSplineCharFuncBase
open PostTaoBridge.OddCTwistedFixedSumDFTBase
open PostTaoBridge.OddCBSplineFourierFejerBase

noncomputable section

/-! ## 1. Hat Tail Bound & Quantitative Compact-Window Fourier Inversion -/

lemma renInv_hat_tail_integral_le {k : ℕ} (hk : 2 ≤ k) {Δ a b : ℝ}
    (hΔ : 0 < Δ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ ξ in a..b, ‖trapezoidBSplineHat k Δ ξ‖ ≤ (2 / (k : ℝ)) * (8 * (k : ℝ) / (a * Δ)) ^ k := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hc : ContinuousOn (fun ξ : ℝ => (2 * (8 * (k : ℝ) / Δ) ^ k) * (ξ ^ (-(k : ℤ) - 1))) (Set.uIcc a b) :=
    continuousOn_const.mul (continuousOn_id.zpow₀ _ fun ξ hξ =>
      Or.inl (by rw [Set.uIcc_of_le hab] at hξ; dsimp; linarith [hξ.1]))
  have hmono : ∫ ξ in a..b, ‖trapezoidBSplineHat k Δ ξ‖ ≤
      ∫ ξ in a..b, (2 * (8 * (k : ℝ) / Δ) ^ k) * (ξ ^ (-(k : ℤ) - 1)) :=
    intervalIntegral.integral_mono_on hab
      ((continuous_norm.comp (continuous_trapezoidBSplineHat k Δ)).intervalIntegrable a b) hc.intervalIntegrable
      fun ξ hξ => by
        have hξ_pos : 0 < ξ := lt_of_lt_of_le ha hξ.1
        have hbd := norm_trapezoidBSplineHat_le hk1 hΔ hξ_pos.ne'
        rw [abs_of_pos hξ_pos] at hbd
        calc ‖trapezoidBSplineHat k Δ ξ‖
            ≤ (2 / ξ) * (8 * (k : ℝ) / (ξ * Δ)) ^ k :=
              hbd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (min_le_right _ _) k) (by positivity))
          _ = (2 * (8 * (k : ℝ) / Δ) ^ k) * (ξ ^ (-(k : ℤ) - 1)) := by
              rw [show 8 * (k : ℝ) / (ξ * Δ) = (8 * (k : ℝ) / Δ) / ξ by field_simp [hξ_pos.ne', hΔ.ne'],
                div_pow, show (-(k : ℤ) - 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; omega,
                zpow_neg, zpow_natCast, pow_succ']
              field_simp [hξ_pos.ne', (pow_pos hξ_pos k).ne']
  let P : ℝ → ℝ := fun ξ => -(2 / (k : ℝ)) * (8 * (k : ℝ) / Δ) ^ k * ξ ^ (-(k : ℤ))
  have hd : ∀ ξ ∈ Set.uIcc a b, HasDerivAt P ((2 * (8 * (k : ℝ) / Δ) ^ k) * (ξ ^ (-(k : ℤ) - 1))) ξ := fun ξ hξ => by
    rw [Set.uIcc_of_le hab] at hξ; have hξ_pos : 0 < ξ := lt_of_lt_of_le ha hξ.1
    convert ((hasDerivAt_zpow (-(k : ℤ)) ξ (Or.inl hξ_pos.ne')).const_mul (-(2 / (k : ℝ)) * (8 * (k : ℝ) / Δ) ^ k)) using 1
    push_cast; field_simp [hk_pos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable] at hmono
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hPb : P b ≤ 0 := by
    dsimp [P]; rw [zpow_neg, zpow_natCast]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hk_pos]) (by positivity)) (by positivity)
  have hPa : -P a = (2 / (k : ℝ)) * (8 * (k : ℝ) / (a * Δ)) ^ k := by
    dsimp [P]; rw [zpow_neg, zpow_natCast, div_pow, div_pow, mul_pow, mul_pow a Δ k, mul_comm (a ^ k) (Δ ^ k)]
    have ha_k : a ^ k ≠ 0 := (pow_pos ha k).ne'
    have hΔ_k : Δ ^ k ≠ 0 := (pow_pos hΔ k).ne'
    field_simp [hk_pos.ne', hΔ.ne', ha.ne', ha_k, hΔ_k]
  linarith

private lemma renInv_tail_norm_le {k : ℕ} (hk : 2 ≤ k) {Δ R S C : ℝ} (hΔ : 0 < Δ) (hR : 0 < R) (hRS : R ≤ S)
    (hC : 0 ≤ C) {g : ℝ → ℂ} (hg_int : MeasureTheory.Integrable g)
    (hg_tail : ∀ ξ : ℝ, R ≤ |ξ| → ‖g ξ‖ ≤ C * ‖trapezoidBSplineHat k Δ ξ‖) :
    ‖(1 / (2 * Real.pi : ℂ)) * (∫ ξ in (-S)..S, g ξ) - (1 / (2 * Real.pi : ℂ)) * (∫ ξ in (-R)..R, g ξ)‖ ≤
      C * (2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / (R * Δ)) ^ k := by
  have hpi := Real.pi_pos; have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hg_int.intervalIntegrable (a := -S) (b := -R)) (hg_int.intervalIntegrable (a := -R) (b := S))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hg_int.intervalIntegrable (a := -R) (b := R)) (hg_int.intervalIntegrable (a := R) (b := S))
  have hsub : (∫ ξ in (-S)..S, g ξ) - (∫ ξ in (-R)..R, g ξ) = (∫ ξ in (-S)..(-R), g ξ) + (∫ ξ in R..S, g ξ) := by
    rw [← h1, ← h2]; abel
  have hch : Continuous (fun ξ : ℝ => C * ‖trapezoidBSplineHat k Δ ξ‖) :=
    continuous_const.mul (continuous_norm.comp (continuous_trapezoidBSplineHat k Δ))
  have hhat := renInv_hat_tail_integral_le hk hΔ hR hRS
  have hr : ‖∫ ξ in R..S, g ξ‖ ≤ C * ((2 / (k : ℝ)) * (8 * (k : ℝ) / (R * Δ)) ^ k) :=
    (intervalIntegral.norm_integral_le_integral_norm hRS).trans <|
      (intervalIntegral.integral_mono_on hRS (hg_int.norm.intervalIntegrable (a := R) (b := S))
        (hch.intervalIntegrable R S) fun ξ hξ => hg_tail ξ (by rw [abs_of_pos (lt_of_lt_of_le hR hξ.1)]; exact hξ.1)).trans <| by
          rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left hhat hC
  have hl : ‖∫ ξ in (-S)..(-R), g ξ‖ ≤ C * ((2 / (k : ℝ)) * (8 * (k : ℝ) / (R * Δ)) ^ k) :=
    (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans <|
      (intervalIntegral.integral_mono_on (by linarith) (hg_int.norm.intervalIntegrable (a := -S) (b := -R))
        (hch.intervalIntegrable (-S) (-R)) fun ξ hξ => hg_tail ξ (by rw [abs_of_neg (by linarith [hξ.2])]; linarith [hξ.2])).trans <| by
          rw [intervalIntegral.integral_const_mul]
          have hc := intervalIntegral.integral_comp_neg (fun ξ => ‖trapezoidBSplineHat k Δ ξ‖) (a := R) (b := S)
          simp only [norm_trapezoidBSplineHat_neg] at hc; rw [← hc]
          exact mul_le_mul_of_nonneg_left hhat hC
  rw [← mul_sub, hsub, norm_mul, show ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) by
    rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi, one_div]]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hl hr)) (by positivity)).trans_eq ?_
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'; have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  field_simp [hpi_ne, hk_ne]; ring

private lemma renInv_compact_tail_bound {k : ℕ} (hk : 2 ≤ k) {Δ R : ℝ} (hΔ : 0 < Δ) (hR : 0 < R)
    {g : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hg_int : MeasureTheory.Integrable g)
    (hg_tail : ∀ ξ : ℝ, R ≤ |ξ| → ‖g ξ‖ ≤ C * ‖trapezoidBSplineHat k Δ ξ‖) :
    ‖(1 / (2 * Real.pi : ℂ)) * (∫ ξ : ℝ, g ξ) - (1 / (2 * Real.pi : ℂ)) * (∫ ξ in (-R)..R, g ξ)‖ ≤
      C * (2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / (R * Δ)) ^ k := by
  have htrunc : Filter.Tendsto (fun m : ℕ => ∫ ξ in (-((m + 1 : ℕ) : ℝ))..((m + 1 : ℕ) : ℝ), g ξ)
      Filter.atTop (nhds (∫ ξ : ℝ, g ξ)) := by
    have hlim : Filter.Tendsto (fun m : ℕ => ∫ ξ : ℝ, Set.indicator (Set.Ioc (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ)) g ξ)
        Filter.atTop (nhds (∫ ξ : ℝ, g ξ)) :=
      MeasureTheory.tendsto_integral_of_dominated_convergence (fun ξ => ‖g ξ‖)
        (fun m => hg_int.aestronglyMeasurable.indicator measurableSet_Ioc) hg_int.norm
        (fun m => Filter.Eventually.of_forall fun ξ => by
          by_cases h : ξ ∈ Set.Ioc (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ)
          · rw [Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _)
        (Filter.Eventually.of_forall fun ξ => by
          obtain ⟨N, hN⟩ := exists_nat_gt |ξ|
          exact tendsto_atTop_of_eventually_const (i₀ := N) fun m hm =>
            Set.indicator_of_mem (show ξ ∈ Set.Ioc (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ) from
              ⟨by linarith [neg_abs_le ξ, hN.trans_le (by exact_mod_cast (by omega : N ≤ m + 1) : (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ))],
               by linarith [le_abs_self ξ, hN.trans_le (by exact_mod_cast (by omega : N ≤ m + 1) : (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ))]⟩) g)
    exact hlim.congr fun m => by
      rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        intervalIntegral.integral_of_le (by linarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity])]
  obtain ⟨m0, hm0⟩ := exists_nat_gt R
  exact le_of_tendsto ((continuous_norm.tendsto _).comp ((htrunc.const_mul (1 / (2 * Real.pi : ℂ))).sub_const _))
    (Filter.eventually_atTop.mpr ⟨m0, fun m hm =>
      renInv_tail_norm_le hk hΔ hR (hm0.le.trans (by exact_mod_cast (by omega : m0 ≤ m + 1))) hC hg_int hg_tail⟩)

/-- Quantitative compact-window Fourier inversion for `trapezoidBSpline k Δ` (`k ≥ 2`, `Δ > 0`, `R > 0`):
`‖g_{k, Δ}(y) - (1 / (2π)) * ∫ ξ in (-R)..R, ĝ_{k, Δ}(ξ) * exp(i ξ y)‖ ≤ (2 / (π k)) * (8k / (R Δ))^k`. -/
theorem trapezoidBSpline_compact_fourier_inversion {k : ℕ} (hk : 2 ≤ k) {Δ R : ℝ}
    (hΔ : 0 < Δ) (hR : 0 < R) (y : ℝ) :
    ‖((trapezoidBSpline k Δ y : ℝ) : ℂ) -
        (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-R)..R,
          trapezoidBSplineHat k Δ ξ * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))‖ ≤
      (2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / (R * Δ)) ^ k := by
  rw [← trapezoidBSpline_fourier_inversion_full hk hΔ y]
  have hnorm : ∀ ξ : ℝ, ‖trapezoidBSplineHat k Δ ξ * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))‖ =
      ‖trapezoidBSplineHat k Δ ξ‖ := fun ξ => by
    rw [norm_mul, show Complex.I * (ξ : ℂ) * (y : ℂ) = ((ξ * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hg_int : MeasureTheory.Integrable (fun ξ : ℝ =>
      trapezoidBSplineHat k Δ ξ * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) :=
    (integrable_trapezoidBSplineHat hk hΔ).norm.mono'
      ((continuous_trapezoidBSplineHat k Δ).mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => (hnorm ξ).le)
  simpa using renInv_compact_tail_bound hk hΔ hR zero_le_one hg_int fun ξ _ => by rw [one_mul, hnorm ξ]

/-! ## 2. `m`-Step Geometric Walk Fourier Expectation -/

private lemma geomStepCharFun_pow_eq (m : ℕ) (ξ : ℝ) :
    (geomStepCharFun ξ) ^ m =
      geomTupleExpect m (fun l => Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ))) := by
  have htw : geomStepCharFun ξ = Complex.exp (-Complex.I * (ξ : ℂ) * ((Real.log 3 / Real.log 2 : ℝ) : ℂ)) * twistedStepChar ξ := by
    unfold geomStepCharFun twistedStepChar
    have hden : (1 : ℂ) - (1 / 2 : ℂ) * Complex.exp ((ξ : ℂ) * Complex.I) ≠ 0 := fun h0 => by
      have : (2 : ℂ) - Complex.exp (Complex.I * (ξ : ℂ)) = 0 := by rw [mul_comm Complex.I]; linear_combination 2 * h0
      have hn := norm_two_sub_exp_I_ge_one ξ; rw [this, norm_zero] at hn; linarith
    have hden2 : (2 : ℂ) - Complex.exp (Complex.I * (ξ : ℂ)) ≠ 0 := fun h0 => by
      have hn := norm_two_sub_exp_I_ge_one ξ; rw [h0, norm_zero] at hn; linarith
    rw [mul_div_assoc', div_eq_div_iff hden2 hden, mul_comm (ξ : ℂ) Complex.I]
    have hlhs : Complex.exp (Complex.I * (ξ : ℂ) * ((1 - Real.log 3 / Real.log 2 : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (ξ : ℂ) * ((Real.log 3 / Real.log 2 : ℝ) : ℂ)) * Complex.exp (Complex.I * (ξ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hlhs]; ring
  have hexp_pow : ∀ r : ℕ, geomTupleExpect r (fun l => Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I)) = (twistedStepChar ξ) ^ r := fun r => by
    induction r with
    | zero => simp [geomTupleExpect]
    | succ r ih =>
      change (∑' j : ℕ, (1 / 2 : ℂ) ^ (j + 1) * geomTupleExpect r (fun l =>
        Complex.exp (((ξ * (((j + 1) :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I))) = (twistedStepChar ξ) ^ (r + 1)
      have hsp : ∀ j : ℕ, geomTupleExpect r (fun l => Complex.exp (((ξ * (((j + 1) :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (((ξ * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (twistedStepChar ξ) ^ r := fun j => by
        rw [show (fun l : List ℕ => Complex.exp (((ξ * (((j + 1) :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I)) =
            fun l => Complex.exp (((ξ * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) from
          funext fun _ => by rw [← Complex.exp_add]; congr 1; simp only [List.sum_cons]; push_cast; ring,
          geomTupleExpect_mul_left, ih]
      simp_rw [hsp, ← mul_assoc]; rw [tsum_mul_right, pow_succ']; congr 1
      rw [← (twisted_geometric_characteristic_modulus_and_gaussian_decay.1 ξ)]
      exact tsum_congr fun j => by rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  rw [htw, mul_pow, ← Complex.exp_nat_mul, ← hexp_pow m, ← geomTupleExpect_mul_left]
  exact geomTupleExpect_congr_len m _ _ fun l _ _ => by rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma intervalIntegral_finset_sum_cont {ι : Type*} (s : Finset ι) {a b : ℝ} {F : ι → ℝ → ℂ}
    (hF : ∀ i, Continuous (F i)) :
    ∫ ξ in a..b, (∑ i ∈ s, F i ξ) = ∑ i ∈ s, ∫ ξ in a..b, F i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    have hc_sum : Continuous (fun ξ : ℝ => ∑ i ∈ t, F i ξ) := by
      clear hx ih; induction t using Finset.induction_on with
      | empty => exact continuous_const
      | @insert y u hy ihu => simp_rw [Finset.sum_insert hy]; exact (hF y).add ihu
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add ((hF x).intervalIntegrable a b) (hc_sum.intervalIntegrable a b), ih]

private lemma norm_geomStepCharFun_pow_sub_boundedLists_le (m K : ℕ) (ξ : ℝ) :
    ‖(geomStepCharFun ξ) ^ m - ∑ l ∈ boundedLists m K, ((1 / 2 : ℝ) ^ l.sum : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ))‖ ≤
      6 * (m : ℝ) * (1 / 2 : ℝ) ^ K := by
  rw [geomStepCharFun_pow_eq m ξ]
  let θ : List ℕ → ℝ := fun l => ξ * ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2))
  let gc : List ℕ → ℝ := fun l => (1 + Real.cos (θ l)) / 2
  let gs : List ℕ → ℝ := fun l => (1 + Real.sin (θ l)) / 2
  have hgc_bd : ∀ l, 0 ≤ gc l ∧ gc l ≤ 1 := fun l =>
    ⟨by dsimp [gc]; linarith [Real.neg_one_le_cos (θ l)], by dsimp [gc]; linarith [Real.cos_le_one (θ l)]⟩
  have hgs_bd : ∀ l, 0 ≤ gs l ∧ gs l ≤ 1 := fun l =>
    ⟨by dsimp [gs]; linarith [Real.neg_one_le_sin (θ l)], by dsimp [gs]; linarith [Real.sin_le_one (θ l)]⟩
  have hexp_split : ∀ l : List ℕ, Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ)) =
      ((2 : ℂ) * (gc l : ℂ) + (-1 : ℂ) * (1 : ℂ)) + Complex.I * ((2 : ℂ) * (gs l : ℂ) + (-1 : ℂ) * (1 : ℂ)) := fun l => by
    rw [show Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ) =
        ((θ l : ℝ) : ℂ) * Complex.I by dsimp [θ]; push_cast; ring, Complex.exp_mul_I]
    dsimp [gc, gs]; push_cast; ring
  have hnorm_le : ∀ (g : List ℕ → ℝ), (∀ l, 0 ≤ g l ∧ g l ≤ 1) → ∀ l, ‖(g l : ℂ)‖ ≤ 1 := fun g hg l => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg l).1]; exact (hg l).2
  have hlin_e : geomTupleExpect m (fun l => Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ))) =
      ((2 * geomRealTupleExpect m gc - geomRealTupleExpect m (fun _ => 1) : ℝ) : ℂ) +
      Complex.I * ((2 * geomRealTupleExpect m gs - geomRealTupleExpect m (fun _ => 1) : ℝ) : ℂ) := by
    rw [geomTupleExpect_congr_len m _ _ (fun l _ _ => hexp_split l),
      geomTupleExpect_add_of_bd m 4 (by norm_num) _ _
        (fun l _ _ => (norm_add_le _ _).trans (by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_neg, norm_one, mul_one]; linarith [hnorm_le gc hgc_bd l]))
        (fun l _ _ => by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact (norm_add_le _ _).trans (by
            rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_neg, norm_one, mul_one]; linarith [hnorm_le gs hgs_bd l])),
      geomTupleExpect_mul_left m Complex.I,
      geomTupleExpect_add_of_bd m 2 (by norm_num) _ _
        (fun l _ _ => by rw [norm_mul, Complex.norm_ofNat]; linarith [hnorm_le gc hgc_bd l]) (fun _ _ _ => by simp),
      geomTupleExpect_add_of_bd m 2 (by norm_num) _ _
        (fun l _ _ => by rw [norm_mul, Complex.norm_ofNat]; linarith [hnorm_le gs hgs_bd l]) (fun _ _ _ => by simp),
      geomTupleExpect_mul_left m 2, geomTupleExpect_mul_left m (-1),
      geomTupleExpect_mul_left m 2,
      geomTupleExpect_ofReal m 1 (by norm_num) gc (fun l _ _ => hgc_bd l),
      geomTupleExpect_ofReal m 1 (by norm_num) gs (fun l _ _ => hgs_bd l),
      geomTupleExpect_const_one m, geomRealTupleExpect_const_one m]
    push_cast; ring
  have hlin_s : ∑ l ∈ boundedLists m K, ((1 / 2 : ℝ) ^ l.sum : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ)) =
      ((2 * (∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * gc l) - (∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * 1) : ℝ) : ℂ) +
      Complex.I * ((2 * (∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * gs l) - (∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * 1) : ℝ) : ℂ) := by
    simp_rw [hexp_split]; push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hlin_e, hlin_s]
  have hgc := abs_geomRealTupleExpect_sub_boundedLists m K gc fun l _ _ => hgc_bd l
  have hgs := abs_geomRealTupleExpect_sub_boundedLists m K gs fun l _ _ => hgs_bd l
  have hg1 := abs_geomRealTupleExpect_sub_boundedLists m K (fun _ => (1 : ℝ)) fun _ _ _ => by norm_num
  set dc := geomRealTupleExpect m gc - ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * gc l
  set ds := geomRealTupleExpect m gs - ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * gs l
  set d1 := geomRealTupleExpect m (fun _ => 1) - ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * 1
  have hrew : ((2 * geomRealTupleExpect m gc - geomRealTupleExpect m (fun _ => 1) : ℝ) : ℂ) +
        Complex.I * ((2 * geomRealTupleExpect m gs - geomRealTupleExpect m (fun _ => 1) : ℝ) : ℂ) -
      (((2 * (∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * gc l) - (∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * 1) : ℝ) : ℂ) +
        Complex.I * ((2 * (∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * gs l) - (∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * 1) : ℝ) : ℂ)) =
      ((2 * dc - d1 : ℝ) : ℂ) + Complex.I * ((2 * ds - d1 : ℝ) : ℂ) := by dsimp [dc, ds, d1]; push_cast; ring
  rw [hrew]
  calc ‖((2 * dc - d1 : ℝ) : ℂ) + Complex.I * ((2 * ds - d1 : ℝ) : ℂ)‖
      ≤ |2 * dc - d1| + |2 * ds - d1| := (norm_add_le _ _).trans (by
        rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs])
    _ ≤ (2 * |dc| + |d1|) + (2 * |ds| + |d1|) := add_le_add
        ((abs_sub _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]))
        ((abs_sub _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]))
    _ ≤ 6 * (m : ℝ) * (1 / 2 : ℝ) ^ K := by linarith [hgc, hgs, hg1]

/-- Exact compact-window Fourier approximation for the `m`-step geometric walk B-spline expectation. -/
theorem geomRealTupleExpect_trapezoidBSpline_fourier_approx {k : ℕ} (hk : 2 ≤ k) {Δ R : ℝ}
    (hΔ : 0 < Δ) (hR : 0 < R) (A_u : ℝ) (m : ℕ) :
    ‖((geomRealTupleExpect m (fun l =>
          trapezoidBSpline k Δ ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u)) : ℝ) : ℂ) -
        (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-R)..R,
          trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) *
            (geomStepCharFun ξ) ^ m‖ ≤
      (2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / (R * Δ)) ^ k := by
  have hk1 : 1 ≤ k := by omega
  have hpi := Real.pi_pos
  let g_sp : List ℕ → ℝ := fun l => trapezoidBSpline k Δ ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u)
  let S_sp : ℕ → ℂ := fun K => ((∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * g_sp l : ℝ) : ℂ)
  let S_fr : ℕ → ℂ := fun K => (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-R)..R,
    trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) *
      (∑ l ∈ boundedLists m K, ((1 / 2 : ℝ) ^ l.sum : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ)))
  have hK_bd : ∀ K : ℕ, ‖S_sp K - S_fr K‖ ≤ (2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / (R * Δ)) ^ k := fun K => by
    let F : List ℕ → ℝ → ℂ := fun l ξ =>
      trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) *
        (((1 / 2 : ℝ) ^ l.sum : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ)))
    have hF_cont : ∀ l : List ℕ, Continuous (F l) := fun l =>
      ((continuous_trapezoidBSplineHat k Δ).mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).mul
        (continuous_const.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))
    have hSfr_eq : S_fr K = ∑ l ∈ boundedLists m K, (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-R)..R, F l ξ := by
      dsimp only [S_fr]
      rw [show (fun ξ : ℝ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) *
            ∑ l ∈ boundedLists m K, ((1 / 2 : ℝ) ^ l.sum : ℂ) *
              Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ))) =
          fun ξ => ∑ l ∈ boundedLists m K, F l ξ from funext fun _ => Finset.mul_sum ..,
        intervalIntegral_finset_sum_cont (boundedLists m K) hF_cont, Finset.mul_sum]
    have hSsp_eq : S_sp K = ∑ l ∈ boundedLists m K, (((1 / 2 : ℝ) ^ l.sum * g_sp l : ℝ) : ℂ) := by
      dsimp only [S_sp]; exact Complex.ofReal_sum ..
    rw [hSsp_eq, hSfr_eq, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hsum_le : ∑ l ∈ boundedLists m K,
        ‖(((1 / 2 : ℝ) ^ l.sum * g_sp l : ℝ) : ℂ) - (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-R)..R, F l ξ‖ ≤
      ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * ((2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / (R * Δ)) ^ k) :=
      Finset.sum_le_sum fun l _ => by
        have hpull : ∫ ξ in (-R)..R, F l ξ = (((1 / 2 : ℝ) ^ l.sum : ℝ) : ℂ) *
            ∫ ξ in (-R)..R, trapezoidBSplineHat k Δ ξ *
              Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u : ℝ) : ℂ)) := by
          rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun ξ _ => ?_
          dsimp only [F]; rw [show (((1 / 2 : ℝ) ^ l.sum : ℂ)) = (((1 / 2 : ℝ) ^ l.sum : ℝ) : ℂ) by push_cast; rfl]
          calc trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) *
                ((((1 / 2 : ℝ) ^ l.sum : ℝ) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ)))
              = (((1 / 2 : ℝ) ^ l.sum : ℝ) : ℂ) * (trapezoidBSplineHat k Δ ξ *
                  (Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) * Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ)))) := by ring
            _ = _ := by rw [← Complex.exp_add]; congr 3; push_cast; ring
        rw [hpull, Complex.ofReal_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi : ℂ)), mul_assoc, ← mul_sub, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (trapezoidBSpline_compact_fourier_inversion hk hΔ hR _) (by positivity)
    refine hsum_le.trans ?_
    rw [← Finset.sum_mul]
    have hmass : ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum ≤ 1 := by
      have h1 := (sum_boundedLists_le_geomRealTupleExpect m K (fun _ => (1 : ℝ)) fun _ _ _ => by norm_num).trans_eq
        (geomRealTupleExpect_const_one m)
      simpa only [mul_one] using h1
    exact (mul_le_mul_of_nonneg_right hmass (by positivity)).trans_eq (one_mul _)
  have ht_half : Filter.Tendsto (fun K : ℕ => (m : ℝ) * (1 / 2 : ℝ) ^ K) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (m : ℝ)
  have hsp_lim : Filter.Tendsto S_sp Filter.atTop (nhds ((geomRealTupleExpect m g_sp : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp <| tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ => norm_nonneg _) (fun K => by
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact abs_geomRealTupleExpect_sub_boundedLists m K g_sp fun l _ _ =>
          ⟨(trapezoidBSpline_mem_Icc hk1 hΔ _).1, (trapezoidBSpline_mem_Icc hk1 hΔ _).2⟩) ht_half
  let I_fr : ℂ := (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-R)..R,
    trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) * (geomStepCharFun ξ) ^ m
  have hfr_lim : Filter.Tendsto S_fr Filter.atTop (nhds I_fr) := by
    have hcont_phi : Continuous geomStepCharFun := by
      change Continuous fun ξ : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * ((1 - Real.log 3 / Real.log 2 : ℝ) : ℂ)) /
        ((2 : ℂ) - Complex.exp (Complex.I * (ξ : ℂ)))
      have hc_num : Continuous fun ξ : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * ((1 - Real.log 3 / Real.log 2 : ℝ) : ℂ)) :=
        Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      have hc_den : Continuous fun ξ : ℝ => (2 : ℂ) - Complex.exp (Complex.I * (ξ : ℂ)) :=
        continuous_const.sub (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      exact hc_num.div hc_den fun ξ h0 => by
        have hn := norm_two_sub_exp_I_ge_one ξ; rw [h0, norm_zero] at hn; linarith
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_)
        (by simpa only [mul_zero] using ht_half.const_mul ((R * Δ / (2 * Real.pi)) * 6))
    have hc_sum : Continuous (fun ξ : ℝ => ∑ l ∈ boundedLists m K, ((1 / 2 : ℝ) ^ l.sum : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ))) := by
      induction (boundedLists m K) using Finset.induction_on with
      | empty => exact continuous_const
      | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).add ih
    dsimp only [S_fr, I_fr]
    have hc_base : Continuous (fun ξ : ℝ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ))) :=
      (continuous_trapezoidBSplineHat k Δ).mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    have h_ii1 : IntervalIntegrable (fun ξ : ℝ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) *
        ∑ l ∈ boundedLists m K, ((1 / 2 : ℝ) ^ l.sum : ℂ) *
          Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ))) MeasureTheory.volume (-R) R :=
      (hc_base.mul hc_sum).intervalIntegrable (-R) R
    have h_ii2 : IntervalIntegrable (fun ξ : ℝ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) *
        (geomStepCharFun ξ) ^ m) MeasureTheory.volume (-R) R :=
      (hc_base.mul (hcont_phi.pow m)).intervalIntegrable (-R) R
    rw [← mul_sub, ← intervalIntegral.integral_sub h_ii1 h_ii2,
      norm_mul, show ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) by
        rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi, one_div]]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
      (f := fun ξ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) *
          (∑ l ∈ boundedLists m K, ((1 / 2 : ℝ) ^ l.sum : ℂ) *
            Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ))) -
        trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) * (geomStepCharFun ξ) ^ m)
      (C := (Δ / 2) * (6 * (m : ℝ) * (1 / 2 : ℝ) ^ K)) fun ξ _ => by
        rw [← mul_sub, norm_mul, norm_mul,
          show -Complex.I * (ξ : ℂ) * (A_u : ℂ) = ((-(ξ * A_u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, norm_sub_rev]
        exact mul_le_mul (norm_trapezoidBSplineHat_le_half_delta hΔ ξ)
          (norm_geomStepCharFun_pow_sub_boundedLists_le m K ξ) (norm_nonneg _) (by positivity)
    rw [abs_of_nonneg (by linarith : 0 ≤ R - (-R))] at hbd
    refine (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq ?_
    ring
  exact le_of_tendsto ((continuous_norm.tendsto _).comp (hsp_lim.sub hfr_lim)) (Filter.Eventually.of_forall hK_bd)

/-! ## 3. Compact-Window Exponential Pole Integral & Upper-`m` Chernoff Tail -/

private lemma renInv_laplace_neg_ray {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) (ξ : ℝ) :
    ∫ t in Set.Iic (0 : ℝ), ((1 / μ * Real.exp (ε * t / μ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) =
      1 / ((ε : ℂ) - Complex.I * (μ : ℂ) * (ξ : ℂ)) := by
  have hc_pos : 0 < ε / μ := div_pos hε hμ
  have hμ_c : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hc_ne : (((ε / μ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) ≠ 0 := fun h0 => by
    have hre := congrArg Complex.re h0; simp at hre; rcases hre with h | h <;> linarith
  have hden_ne : (ε : ℂ) - Complex.I * (μ : ℂ) * (ξ : ℂ) ≠ 0 := fun h0 => by
    have hre := congrArg Complex.re h0; simp at hre; linarith
  have hden_eq : ((μ : ℂ) * (((ε / μ : ℝ) : ℂ) - Complex.I * (ξ : ℂ))) = (ε : ℂ) - Complex.I * (μ : ℂ) * (ξ : ℂ) := by
    push_cast; field_simp [hμ_c]
  have hint_t : MeasureTheory.IntegrableOn
      (fun t : ℝ => ((1 / μ * Real.exp (ε * t / μ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) (Set.Iic 0) :=
    ((integrableOn_exp_mul_Iic hc_pos 0).const_mul (1 / μ)).mono'
      ((Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).div_const μ)))).mul
        (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          show -Complex.I * (ξ : ℂ) * (t : ℂ) = ((-(ξ * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, show ε * t / μ = (ε / μ) * t by ring])
  have hlim : Filter.Tendsto (fun m : ℕ => ∫ t in (-((m + 1 : ℕ) : ℝ))..(0 : ℝ),
        ((1 / μ * Real.exp (ε * t / μ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)))
      Filter.atTop (nhds (∫ t in Set.Iic (0 : ℝ), ((1 / μ * Real.exp (ε * t / μ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)))) := by
    have hd := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := MeasureTheory.volume.restrict (Set.Iic 0))
      (fun t => 1 / μ * Real.exp ((ε / μ) * t))
      (fun m => hint_t.aestronglyMeasurable.indicator measurableSet_Ioc)
      ((integrableOn_exp_mul_Iic hc_pos 0).const_mul (1 / μ))
      (fun m => by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iic] with t _
        by_cases h : t ∈ Set.Ioc (-((m + 1 : ℕ) : ℝ)) 0
        · rw [Set.indicator_of_mem h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
            show -Complex.I * (ξ : ℂ) * (t : ℂ) = ((-(ξ * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, show ε * t / μ = (ε / μ) * t by ring]
        · rw [Set.indicator_of_notMem h, norm_zero]; positivity)
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iic] with t ht
        obtain ⟨N, hN⟩ := exists_nat_gt (-t)
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun m hm =>
          Set.indicator_of_mem (show t ∈ Set.Ioc (-((m + 1 : ℕ) : ℝ)) 0 from
            ⟨by linarith [hN.trans_le (by exact_mod_cast (by omega : N ≤ m + 1) : (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ))], ht⟩) _)
    exact hd.congr fun m => by
      rw [MeasureTheory.integral_indicator measurableSet_Ioc, MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (show Set.Ioc (-((m + 1 : ℕ) : ℝ)) 0 ⊆ Set.Iic 0 from fun _ ht => ht.2),
        ← intervalIntegral.integral_of_le (by linarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity])]
  have hval : ∀ m : ℕ, ∫ t in (-((m + 1 : ℕ) : ℝ))..(0 : ℝ),
        ((1 / μ * Real.exp (ε * t / μ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) =
      (1 - Complex.exp (((-(((m : ℝ) + 1) * (ε / μ)) : ℝ) : ℂ) + ((ξ * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) /
        ((ε : ℂ) - Complex.I * (μ : ℂ) * (ξ : ℂ)) := fun m => by
    set T : ℝ := ((m + 1 : ℕ) : ℝ)
    have hd : ∀ t ∈ Set.uIcc (-T) 0,
        HasDerivAt (fun u : ℝ => ((1 / μ : ℝ) : ℂ) * Complex.exp ((((ε / μ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) * (u : ℂ)) /
            (((ε / μ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)))
          (((1 / μ * Real.exp (ε * t / μ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) t := fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => (((ε / μ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) * (u : ℂ))
          (((ε / μ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (((ε / μ : ℝ) : ℂ) - Complex.I * (ξ : ℂ))
      refine ((h1.cexp.const_mul ((1 / μ : ℝ) : ℂ)).div_const _).congr_deriv ?_
      rw [mul_div_assoc, mul_assoc, mul_div_cancel_right₀ _ hc_ne, Complex.ofReal_mul, mul_assoc]; congr 1
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const μ)))).mul
        (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)) |>.intervalIntegrable (-T) 0)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_neg]
    rw [show (((ε / μ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) * (-(T : ℂ)) =
        ((-(((m : ℝ) + 1) * (ε / μ)) : ℝ) : ℂ) + ((ξ * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I by
      dsimp [T]; push_cast; field_simp [hμ_c]; ring]
    rw [← hden_eq, show (μ : ℂ) * (((ε / μ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) =
        (((ε / μ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) * (μ : ℂ) by ring]
    field_simp [hμ_c, hc_ne]; dsimp [T]; push_cast
    rw [one_div, mul_right_comm, inv_mul_cancel₀ hμ_c, one_mul]
  have h0 : Filter.Tendsto (fun m : ℕ =>
      Complex.exp (((-(((m : ℝ) + 1) * (ε / μ)) : ℝ) : ℂ) + ((ξ * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I))
      Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      (Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp
        ((Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hc_pos)).congr fun m => by
          dsimp only [Function.comp_apply]
          rw [Complex.exp_add, norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), Complex.norm_exp_ofReal_mul_I, mul_one]
  have hrhs := (tendsto_const_nhds (x := (1 : ℂ)).sub h0).div_const ((ε : ℂ) - Complex.I * (μ : ℂ) * (ξ : ℂ))
  rw [sub_zero] at hrhs
  exact tendsto_nhds_unique (hlim.congr hval) hrhs

/-- Compact-window evaluation of the Abel-regularised simple pole integrated against
`trapezoidBSplineHat k Δ ξ * exp(-i ξ A_u)`. Zero `MeasureTheory` tokens in the statement. -/
theorem exp_pole_fourier_compact_integral {k : ℕ} (hk : 2 ≤ k) {Δ R ε μ A_u : ℝ}
    (hΔ : 0 < Δ) (hR : 0 < R) (hε : 0 < ε) (hμ : 0 < μ) (hA : 0 ≤ A_u) :
    ‖(1 / (2 * Real.pi : ℂ)) * (∫ ξ in (-R)..R,
        trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) /
          ((ε : ℂ) - Complex.I * (μ : ℂ) * (ξ : ℂ))) -
      ((Δ / (2 * μ) : ℝ) : ℂ)‖ ≤
      ε * Δ * (A_u + Δ) / (2 * μ ^ 2) +
      (2 / (Real.pi * μ * R * (k : ℝ))) * (8 * (k : ℝ) / (R * Δ)) ^ k := by
  have hk1 : 1 ≤ k := by omega
  have hpi := Real.pi_pos; have hc_pos : 0 < ε / μ := div_pos hε hμ
  have hden_re : ∀ ξ : ℝ, ε ≤ ‖(ε : ℂ) - Complex.I * (μ : ℂ) * (ξ : ℂ)‖ := fun ξ => by
    have hre : ((ε : ℂ) - Complex.I * (μ : ℂ) * (ξ : ℂ)).re = ε := by simp
    exact (by rw [hre, abs_of_pos hε] : ε ≤ |((ε : ℂ) - Complex.I * (μ : ℂ) * (ξ : ℂ)).re|).trans (Complex.abs_re_le_norm _)
  have hden_im : ∀ ξ : ℝ, μ * |ξ| ≤ ‖(ε : ℂ) - Complex.I * (μ : ℂ) * (ξ : ℂ)‖ := fun ξ => by
    have him : ((ε : ℂ) - Complex.I * (μ : ℂ) * (ξ : ℂ)).im = -(μ * ξ) := by simp
    have h := Complex.abs_im_le_norm ((ε : ℂ) - Complex.I * (μ : ℂ) * (ξ : ℂ))
    rwa [him, abs_neg, abs_mul, abs_of_pos hμ] at h
  have hden_ne : ∀ ξ : ℝ, (ε : ℂ) - Complex.I * (μ : ℂ) * (ξ : ℂ) ≠ 0 := fun ξ h0 => by
    have := hden_re ξ; rw [h0, norm_zero] at this; linarith
  let f : ℝ → ℂ := fun ξ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) /
    ((ε : ℂ) - Complex.I * (μ : ℂ) * (ξ : ℂ))
  have hf_int : MeasureTheory.Integrable f :=
    ((integrable_trapezoidBSplineHat hk hΔ).norm.const_mul (1 / ε)).mono'
      (((continuous_trapezoidBSplineHat k Δ).mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).div
        (continuous_const.sub ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)) hden_ne).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => by
        dsimp [f]; rw [norm_div, norm_mul,
          show -Complex.I * (ξ : ℂ) * (A_u : ℂ) = ((-(ξ * A_u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, div_eq_mul_inv, mul_comm _ _⁻¹, ← one_div]
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hε (hden_re ξ)) (norm_nonneg _))
  let L_val : ℂ := (((1 / μ) * ∫ x in (0 : ℝ)..Δ, trapezoidBSpline k Δ x * Real.exp (-ε * (x + A_u) / μ) : ℝ) : ℂ)
  have hfull : (1 / (2 * Real.pi : ℂ)) * ∫ ξ : ℝ, f ξ = L_val := by
    let K : ℝ → ℝ → ℂ := fun ξ t =>
      trapezoidBSplineHat k Δ ξ * ((1 / μ * Real.exp (ε * t / μ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * ((-A_u - t : ℝ) : ℂ))
    have hK_int : MeasureTheory.Integrable (Function.uncurry K)
        (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.Iic 0))) :=
      ((integrable_trapezoidBSplineHat hk hΔ).norm.mul_prod ((integrableOn_exp_mul_Iic hc_pos 0).const_mul (1 / μ))).mono'
        ((((continuous_trapezoidBSplineHat k Δ).comp continuous_fst).mul
          (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_snd).div_const μ))))).mul
          (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
            (Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd))))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          dsimp [Function.uncurry, K]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
            show Complex.I * (p.1 : ℂ) * ((-A_u - p.2 : ℝ) : ℂ) = ((p.1 * (-A_u - p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, show ε * p.2 / μ = (ε / μ) * p.2 by ring])
    have hsw := congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) (MeasureTheory.integral_integral_swap hK_int)
    have hL : (1 / (2 * (Real.pi : ℂ))) * ∫ ξ : ℝ, ∫ t in Set.Iic (0 : ℝ), K ξ t = (1 / (2 * (Real.pi : ℂ))) * ∫ ξ : ℝ, f ξ := by
      congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      have hpull : ∫ t in Set.Iic (0 : ℝ), K ξ t =
          (trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ))) *
            ∫ t in Set.Iic (0 : ℝ), ((1 / μ * Real.exp (ε * t / μ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) := by
        rw [← MeasureTheory.integral_const_mul]; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp [K]; rw [show Complex.I * (ξ : ℂ) * ((-A_u - t : ℝ) : ℂ) =
          -Complex.I * (ξ : ℂ) * (A_u : ℂ) + -Complex.I * (ξ : ℂ) * (t : ℂ) by push_cast; ring, Complex.exp_add]; ring
      rw [hpull, renInv_laplace_neg_ray hε hμ ξ]; dsimp [f]; ring
    have hR_eq : (1 / (2 * (Real.pi : ℂ))) * ∫ t in Set.Iic (0 : ℝ), ∫ ξ : ℝ, K ξ t = L_val := by
      rw [← MeasureTheory.integral_const_mul]
      have hcon : ∫ t in Set.Iic (0 : ℝ), (1 / (2 * (Real.pi : ℂ))) * ∫ ξ : ℝ, K ξ t =
          ∫ t in Set.Iic (0 : ℝ), ((1 / μ * Real.exp (ε * t / μ) * trapezoidBSpline k Δ (-A_u - t) : ℝ) : ℂ) := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        have hpull : ∫ ξ : ℝ, K ξ t = ((1 / μ * Real.exp (ε * t / μ) : ℝ) : ℂ) *
            ∫ ξ : ℝ, trapezoidBSplineHat k Δ ξ * Complex.exp (Complex.I * (ξ : ℂ) * ((-A_u - t : ℝ) : ℂ)) := by
          rw [← MeasureTheory.integral_const_mul]; exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => by dsimp [K]; ring)
        rw [hpull, mul_assoc, mul_left_comm (1 / (2 * (Real.pi : ℂ))),
          trapezoidBSpline_fourier_inversion_full hk hΔ (-A_u - t)]; push_cast; ring
      have hri : MeasureTheory.IntegrableOn
          (fun t : ℝ => 1 / μ * Real.exp (ε * t / μ) * trapezoidBSpline k Δ (-A_u - t)) (Set.Iic 0) :=
        ((integrableOn_exp_mul_Iic hc_pos 0).const_mul (1 / μ)).mono'
          ((continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const μ))).mul
            ((continuous_trapezoidBSpline hk1 hΔ).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (trapezoidBSpline_mem_Icc hk1 hΔ _).1,
              show ε * t / μ = (ε / μ) * t by ring]
            exact mul_le_of_le_one_right (by positivity) (trapezoidBSpline_mem_Icc hk1 hΔ _).2)
      rw [hcon]; dsimp only [L_val]
      rw [show (∫ t in Set.Iic (0 : ℝ), ((1 / μ * Real.exp (ε * t / μ) * trapezoidBSpline k Δ (-A_u - t) : ℝ) : ℂ)) =
          ((∫ t in Set.Iic (0 : ℝ), 1 / μ * Real.exp (ε * t / μ) * trapezoidBSpline k Δ (-A_u - t) : ℝ) : ℂ) from
        ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hri]
      congr 1
      have hzero : ∫ t in Set.Iic (0 : ℝ), 1 / μ * Real.exp (ε * t / μ) * trapezoidBSpline k Δ (-A_u - t) =
          ∫ t in (-(A_u + Δ))..(-A_u), 1 / μ * Real.exp (ε * t / μ) * trapezoidBSpline k Δ (-A_u - t) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Iic.nullMeasurableSet
          (show Set.Ioc (-(A_u + Δ)) (-A_u) ⊆ Set.Iic (0 : ℝ) from fun _ ht => ht.2.trans (by linarith)) ?_
        refine Filter.Eventually.of_forall fun t ht => ?_
        have hnot : t ∉ Set.Ioc (-(A_u + Δ)) (-A_u) := ht.2
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
        rcases hnot with h | h
        · rw [trapezoidBSpline_eq_zero_of_outside hk1 hΔ (Or.inr (by linarith)), mul_zero]
        · rw [trapezoidBSpline_eq_zero_of_outside hk1 hΔ (Or.inl (by linarith)), mul_zero]
      rw [hzero]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun x => 1 / μ * Real.exp (-ε * (x + A_u) / μ) * trapezoidBSpline k Δ x) (-A_u) (a := -(A_u + Δ)) (b := -A_u)
      rw [show -A_u - -(A_u + Δ) = Δ by ring, show -A_u - -A_u = 0 by ring, intervalIntegral.integral_symm] at hsub
      rw [show (∫ t in (-(A_u + Δ))..(-A_u), 1 / μ * Real.exp (ε * t / μ) * trapezoidBSpline k Δ (-A_u - t)) =
          ∫ t in (-(A_u + Δ))..(-A_u), 1 / μ * Real.exp (-ε * ((-A_u - t) + A_u) / μ) * trapezoidBSpline k Δ (-A_u - t) from
        intervalIntegral.integral_congr fun t _ => by congr 1; congr 1; congr 1; ring,
        intervalIntegral.integral_symm, hsub, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by ring
    exact hL.symm.trans (hsw.trans hR_eq)
  have htail : ‖(1 / (2 * Real.pi : ℂ)) * (∫ ξ in (-R)..R, f ξ) - L_val‖ ≤
      (2 / (Real.pi * μ * R * (k : ℝ))) * (8 * (k : ℝ) / (R * Δ)) ^ k := by
    rw [norm_sub_rev, ← hfull]
    have hC_nn : 0 ≤ 1 / (μ * R) := by positivity
    refine (renInv_compact_tail_bound hk hΔ hR hC_nn hf_int fun ξ hξ => ?_).trans_eq (by
      have hpi_ne : Real.pi ≠ 0 := hpi.ne'; have hμ_ne : μ ≠ 0 := hμ.ne'; have hR_ne : R ≠ 0 := hR.ne'
      field_simp [hpi_ne, hμ_ne, hR_ne])
    dsimp [f]; rw [norm_div, norm_mul,
      show -Complex.I * (ξ : ℂ) * (A_u : ℂ) = ((-(ξ * A_u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, div_eq_mul_inv, mul_comm _ _⁻¹, ← one_div]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity) ((mul_le_mul_of_nonneg_left hξ hμ.le).trans (hden_im ξ))) (norm_nonneg _)
  have hmain : ‖L_val - ((Δ / (2 * μ) : ℝ) : ℂ)‖ ≤ ε * Δ * (A_u + Δ) / (2 * μ ^ 2) := by
    have hI : ∫ x in (0 : ℝ)..Δ, trapezoidBSpline k Δ x = Δ / 2 := trapezoidBSpline_integral_eq hk1 hΔ
    dsimp only [L_val]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h_ii1 : IntervalIntegrable (fun x : ℝ => trapezoidBSpline k Δ x * Real.exp (-ε * (x + A_u) / μ)) MeasureTheory.volume 0 Δ :=
      ((continuous_trapezoidBSpline hk1 hΔ).mul (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.add continuous_const)).div_const μ))).intervalIntegrable 0 Δ
    rw [show Δ / (2 * μ) = (1 / μ) * ∫ x in (0 : ℝ)..Δ, trapezoidBSpline k Δ x by rw [hI]; ring, ← mul_sub,
      ← intervalIntegral.integral_sub h_ii1 ((continuous_trapezoidBSpline hk1 hΔ).intervalIntegrable 0 Δ),
      abs_mul, abs_of_pos (by positivity : 0 < 1 / μ)]
    have hc_d : Continuous (fun x : ℝ => trapezoidBSpline k Δ x * Real.exp (-ε * (x + A_u) / μ) - trapezoidBSpline k Δ x) :=
      ((continuous_trapezoidBSpline hk1 hΔ).mul (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.add continuous_const)).div_const μ))).sub
        (continuous_trapezoidBSpline hk1 hΔ)
    have hb : |∫ x in (0 : ℝ)..Δ, (trapezoidBSpline k Δ x * Real.exp (-ε * (x + A_u) / μ) - trapezoidBSpline k Δ x)| ≤
        ∫ x in (0 : ℝ)..Δ, (ε * (A_u + Δ) / μ) * trapezoidBSpline k Δ x :=
      (intervalIntegral.norm_integral_le_integral_norm hΔ.le).trans <|
        intervalIntegral.integral_mono_on hΔ.le (hc_d.norm.intervalIntegrable 0 Δ)
          ((continuous_const.mul (continuous_trapezoidBSpline hk1 hΔ)).intervalIntegrable 0 Δ) fun x hx => by
            rw [show trapezoidBSpline k Δ x * Real.exp (-ε * (x + A_u) / μ) - trapezoidBSpline k Δ x =
                trapezoidBSpline k Δ x * (Real.exp (-ε * (x + A_u) / μ) - 1) by ring,
              Real.norm_eq_abs, abs_mul, abs_of_nonneg (trapezoidBSpline_mem_Icc hk1 hΔ x).1, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (trapezoidBSpline_mem_Icc hk1 hΔ x).1
            have hle1 : Real.exp (-ε * (x + A_u) / μ) ≤ 1 := Real.exp_le_one_iff.mpr <|
              div_nonpos_of_nonpos_of_nonneg (by nlinarith [hε, hA, hx.1]) hμ.le
            rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
            exact (by have h := Real.add_one_le_exp (-ε * (x + A_u) / μ); linarith [show -ε * (x + A_u) / μ = -(ε * (x + A_u) / μ) by ring] :
                1 - Real.exp (-ε * (x + A_u) / μ) ≤ ε * (x + A_u) / μ).trans
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show x + A_u ≤ A_u + Δ by linarith [hx.2]) hε.le) hμ.le)
    rw [intervalIntegral.integral_const_mul, hI] at hb
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp [hμ.ne'])
  exact (norm_sub_le_norm_sub_add_norm_sub ((1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-R)..R, f ξ) L_val _).trans
    ((add_le_add htail hmain).trans_eq (add_comm _ _))

private lemma geomRealTupleExpect_pow_sum {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∀ m : ℕ, geomRealTupleExpect m (fun l => t ^ l.sum) = (t / (2 - t)) ^ m
  | 0 => by simp [geomRealTupleExpect]
  | m + 1 => by
    change (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * geomRealTupleExpect m (fun l => t ^ ((j + 1) :: l).sum)) = (t / (2 - t)) ^ (m + 1)
    have hsp : ∀ j : ℕ, geomRealTupleExpect m (fun l => t ^ ((j + 1) :: l).sum) = t ^ (j + 1) * (t / (2 - t)) ^ m := fun j => by
      rw [show (fun l : List ℕ => t ^ ((j + 1) :: l).sum) = fun l => t ^ (j + 1) * t ^ l.sum from
        funext fun _ => by simp only [List.sum_cons, pow_add],
        geomRealTupleExpect_mul_left, geomRealTupleExpect_pow_sum ht0 ht1 m]
    simp_rw [hsp, ← mul_assoc]; rw [tsum_mul_right, pow_succ']; congr 1
    rw [show (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * t ^ (j + 1)) = fun j => (t / 2) * (t / 2) ^ j from
      funext fun j => by rw [← mul_pow, pow_succ']; ring,
      tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
    field_simp [show (2 - t : ℝ) ≠ 0 by linarith, show (1 - t / 2 : ℝ) ≠ 0 by linarith]

/-- Exponential Chernoff upper-`m` tail bound for `trapezoidBSpline` evaluated along the
centred `m`-step geometric walk. Zero `MeasureTheory` tokens. -/
theorem geomRealTupleExpect_trapezoidBSpline_upper_tail {k : ℕ} (hk : 1 ≤ k) {Δ A_u δ : ℝ}
    (hΔ : 0 < Δ) (hδ : 0 < δ) {m : ℕ} (hm : 1 ≤ m)
    (hgap : (m : ℝ) * (2 - Real.log 3 / Real.log 2) - (A_u + Δ) ≥ δ) :
    geomRealTupleExpect m (fun l =>
      trapezoidBSpline k Δ ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u)) ≤
      Real.exp (-(min (δ ^ 2 / (8 * (m : ℝ))) (δ / 4))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set u : ℝ := min (1 / 2) (δ / (4 * (m : ℝ)))
  have hu_pos : 0 < u := lt_min (by norm_num) (by positivity)
  have hu_le : u ≤ 1 / 2 := min_le_left _ _
  set t : ℝ := 1 - u
  have ht_pos : 0 < t := by linarith
  have ht_lt1 : t < 1 := by linarith
  set B : ℝ := t ^ (-(2 * (m : ℝ) - δ))
  have hB_nn : 0 ≤ B := Real.rpow_nonneg ht_pos.le _
  have hpt : ∀ l : List ℕ, l.length = m → (∀ v ∈ l, 1 ≤ v) →
      trapezoidBSpline k Δ ((l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u) ≤ B * t ^ l.sum := fun l _ _ => by
    set y : ℝ := (l.sum : ℝ) - (m : ℝ) * (Real.log 3 / Real.log 2) - A_u
    by_cases hy : y ≤ Δ
    · calc trapezoidBSpline k Δ y ≤ 1 := (trapezoidBSpline_mem_Icc hk hΔ y).2
        _ = B * t ^ (2 * (m : ℝ) - δ) := by dsimp [B]; rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
        _ ≤ B * t ^ l.sum := by
            rw [← Real.rpow_natCast t l.sum]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht_pos ht_lt1.le (by dsimp [y] at hy; linarith)) hB_nn
    · rw [trapezoidBSpline_eq_zero_of_outside hk hΔ (Or.inr (by linarith : 7 * Δ / 8 < y))]
      exact mul_nonneg hB_nn (pow_nonneg ht_pos.le _)
  have hmono := geomRealTupleExpect_mono_of_bd m (max 1 B) (le_trans zero_le_one (le_max_left _ _)) _ _
    (fun l _ _ => ⟨(trapezoidBSpline_mem_Icc hk hΔ _).1, (trapezoidBSpline_mem_Icc hk hΔ _).2.trans (le_max_left _ _)⟩)
    (fun l _ _ => ⟨mul_nonneg hB_nn (pow_nonneg ht_pos.le _),
      (mul_le_of_le_one_right hB_nn (pow_le_one₀ ht_pos.le ht_lt1.le)).trans (le_max_right _ _)⟩) hpt
  rw [geomRealTupleExpect_mul_left, geomRealTupleExpect_pow_sum ht_pos.le ht_lt1 m] at hmono
  refine hmono.trans ?_
  have hbase : B * (t / (2 - t)) ^ m = (1 / (1 - u ^ 2)) ^ m * t ^ δ := by
    dsimp [B]; rw [show -(2 * (m : ℝ) - δ) = -(2 * (m : ℝ)) + δ by ring, Real.rpow_add ht_pos,
      show -(2 * (m : ℝ)) = -((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg ht_pos.le, Real.rpow_natCast,
      div_pow, show (t ^ (2 * m))⁻¹ = (t ^ m)⁻¹ * (t ^ m)⁻¹ by rw [mul_comm 2 m, pow_mul, sq, mul_inv]]
    have htm : t ^ m ≠ 0 := (pow_pos ht_pos m).ne'
    have h1u2 : t * (2 - t) = 1 - u ^ 2 := by dsimp [t]; ring
    calc (t ^ m)⁻¹ * (t ^ m)⁻¹ * t ^ δ * (t ^ m / (2 - t) ^ m)
        = (t ^ m * (2 - t) ^ m)⁻¹ * t ^ δ := by field_simp [htm, (pow_pos (by linarith : 0 < 2 - t) m).ne']
      _ = (1 / (1 - u ^ 2)) ^ m * t ^ δ := by rw [← mul_pow, h1u2, one_div, inv_pow]
  rw [hbase]
  have h1 : (1 / (1 - u ^ 2)) ^ m ≤ Real.exp ((m : ℝ) * (2 * u ^ 2)) := by
    have hd_pos : 0 < 1 - u ^ 2 := by nlinarith [hu_pos, hu_le]
    have hstep : 1 / (1 - u ^ 2) ≤ Real.exp (2 * u ^ 2) := calc
      1 / (1 - u ^ 2) = 1 + u ^ 2 / (1 - u ^ 2) := by field_simp [hd_pos.ne']; ring
      _ ≤ 1 + 2 * u ^ 2 := by
          have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [hu_pos, hu_le]
          have : u ^ 2 / (1 - u ^ 2) ≤ 2 * u ^ 2 := (div_le_iff₀ hd_pos).mpr (by nlinarith [sq_nonneg u, hu2])
          linarith
      _ ≤ Real.exp (2 * u ^ 2) := by linarith [Real.add_one_le_exp (2 * u ^ 2)]
    exact (pow_le_pow_left₀ (by positivity) hstep m).trans_eq (by rw [← Real.exp_nat_mul])
  have h2 : t ^ δ ≤ Real.exp (-δ * u) := by
    rw [Real.rpow_def_of_pos ht_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog : Real.log t ≤ -u := by have := Real.log_le_sub_one_of_pos ht_pos; dsimp [t] at this; linarith
    nlinarith [hδ]
  refine (mul_le_mul h1 h2 (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  by_cases hcase : δ / (4 * (m : ℝ)) ≤ 1 / 2
  · rw [show u = δ / (4 * (m : ℝ)) from min_eq_right hcase,
      show (m : ℝ) * (2 * (δ / (4 * (m : ℝ))) ^ 2) + -δ * (δ / (4 * (m : ℝ))) = -(δ ^ 2 / (8 * (m : ℝ))) by
        field_simp [hm_pos.ne']; ring]
    exact neg_le_neg (min_le_left (δ ^ 2 / (8 * (m : ℝ))) (δ / 4))
  · have hgt : 2 * (m : ℝ) < δ := by
      have : 1 / 2 < δ / (4 * (m : ℝ)) := lt_of_not_ge hcase
      rw [lt_div_iff₀ (by positivity)] at this; linarith
    rw [show u = 1 / 2 from min_eq_left (le_of_not_ge hcase)]
    exact (by linarith : (m : ℝ) * (2 * (1 / 2 : ℝ) ^ 2) + -δ * (1 / 2 : ℝ) ≤ -(δ / 4)).trans
      (neg_le_neg (min_le_right (δ ^ 2 / (8 * (m : ℝ))) (δ / 4)))

end

end PostTaoBridge.OddCBSplineRenewalInversionBase

/- APAF Bioinformatics | OddCBSplineRenewalInversionBase.lean | Approved | 2026-12-30 -/
