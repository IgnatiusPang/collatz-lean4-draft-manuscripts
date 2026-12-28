/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCTrajectoryTubeAndTerrasBase

/-!
# Simultaneous Full-Path Trajectory-Tube Envelope (`PT #315` Tube)

Defines `STubeSet p c ε`, exports the general carry geometric-sum helper
`carry_geom_bound_general`, and proves `all_odd_p_simultaneous_trajectory_tube`:
simultaneous two-sided envelope `x^{1 - ε} (p/4)^t ≤ T_{p,c}^t(x) ≤ x^{1 + ε} (p/4)^t`
for ALL `0 ≤ t ≤ k_η(x)` and ALL odd `p ≥ 3`, odd `c ≥ 1`, with explicit dyadic-shell decay
`(4 + 16/η² + (8/η²) M) * 2^{-M η² / 24}`, convergent reciprocal sum
`≤ 192/η² + 768/η⁴ + 18432/η⁶`, `O_ε(1 / log(N + 1))` Tao logarithmic density, and
all-`σ ∈ [0, 1)` Dirichlet density-`1`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCTrajectoryTubeAndTerrasTube

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
open PostTaoBridge.OddCUniversalPAndLogDensityBase
open PostTaoBridge.OddCKorecOptimalScalingBase
open PostTaoBridge.OddCTrajectoryTubeAndTerrasBase

/-! ## 1. Definition & Carry / Exponential Helpers -/

/-- `N`-independent good set for the simultaneous two-sided trajectory-tube envelope across
all steps `0 ≤ t ≤ k_η(x)`. -/
def STubeSet (p c : ℕ) (ε : ℝ) : Set ℕ :=
  {x : ℕ | X0Korec p c ε ≤ x → x % 2 = 1 →
    ∀ t ≤ kEta (etaOfPEps p ε) x,
      (x : ℝ) ^ (1 - ε) * ((p : ℝ) / 4) ^ t ≤ ((syrOddStepP p c)^[t] x : ℝ) ∧
      ((syrOddStepP p c)^[t] x : ℝ) ≤ (x : ℝ) ^ (1 + ε) * ((p : ℝ) / 4) ^ t}

private lemma exp_neg_mul_le_inv {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    (2 : ℝ) ^ (-(c * u)) ≤ 1 / (c * Real.log 2 * u) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < c * Real.log 2 * u := by positivity
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    show Real.log 2 * -(c * u) = -(c * Real.log 2 * u) by ring, Real.exp_neg, one_div]
  exact inv_anti₀ hden (by linarith [Real.add_one_le_exp (c * Real.log 2 * u)])

private lemma geom_Icc_gt_five_fourths_le {k : ℕ} {q : ℝ} (hq : (5 : ℝ) / 4 < q) :
    ∑ r ∈ Finset.Icc 1 k, q ^ r ≤ 5 * q ^ k := by
  have hshift : ∑ r ∈ Finset.Icc 1 k, q ^ r = q * ∑ b ∈ Finset.range k, q ^ b := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => r - 1)
      (fun r hr => by simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega)
      (fun r1 h1 r2 h2 _ => by simp only [Finset.mem_Icc] at h1 h2; omega)
      (fun b hb => ⟨b + 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢; omega, by omega⟩)
      (fun r hr => by
        simp only [Finset.mem_Icc] at hr
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ'])
  rw [hshift, geom_sum_eq (by linarith : q ≠ 1)]
  have hsub : q * ((q ^ k - 1) / (q - 1)) ≤ (q / (q - 1)) * q ^ k := by
    calc q * ((q ^ k - 1) / (q - 1))
        ≤ q * (q ^ k / (q - 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by linarith)) (by linarith)
      _ = (q / (q - 1)) * q ^ k := by ring
  have hqq : q / (q - 1) ≤ 5 := by rw [div_le_iff₀ (by linarith)]; linarith
  exact le_trans hsub (mul_le_mul_of_nonneg_right hqq (by positivity))

/-- General carry geometric-sum bound over suffix valuation sums (no `NM ≤ 2 * x` restriction). -/
lemma carry_geom_bound_general {p c x t : ℕ} {δ β NM : ℝ}
    (hp : 1 ≤ p) (hNM : 0 < NM)
    (hsuf : ∀ r ∈ Finset.Icc 1 t,
      (2 - δ) * (r : ℝ) - β * (Real.log NM / Real.log 2) ≤
        ((syrValSumP p c x t - syrValSumP p c x (t - r) : ℕ) : ℝ)) :
    (syrTupleCP p c x t : ℝ) / (2 : ℝ) ^ syrValSumP p c x t ≤
      ((c : ℝ) / (p : ℝ)) * NM ^ β *
        ∑ r ∈ Finset.Icc 1 t, ((p : ℝ) * (2 : ℝ) ^ δ / 4) ^ r := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hNM_rpow : (2 : ℝ) ^ (β * (Real.log NM / Real.log 2)) = NM ^ β := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log hNM]
  rw [syrTupleCP_eq_sum]; push_cast
  rw [mul_div_assoc, Finset.sum_div]
  have hshift : ∑ i ∈ Finset.range t,
        (p : ℝ) ^ i * (2 : ℝ) ^ syrValSumP p c x (t - 1 - i) / (2 : ℝ) ^ syrValSumP p c x t =
      (1 / (p : ℝ)) * ∑ r ∈ Finset.Icc 1 t,
        (p : ℝ) ^ r / (2 : ℝ) ^ (syrValSumP p c x t - syrValSumP p c x (t - r)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => i + 1)
      (fun i hi => by simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ h => by omega)
      (fun r hr => ⟨r - 1, by simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢; omega, by
        simp only [Finset.mem_Icc] at hr; omega⟩) ?_
    intro i hi; simp only [Finset.mem_range] at hi
    have hsub_idx : t - 1 - i = t - (i + 1) := by omega
    have hmono := syrValSumP_mono (p := p) (c := c) (x := x) (Nat.sub_le t (i + 1))
    have h2eq : (2 : ℝ) ^ syrValSumP p c x t =
        (2 : ℝ) ^ syrValSumP p c x (t - (i + 1)) *
          (2 : ℝ) ^ (syrValSumP p c x t - syrValSumP p c x (t - (i + 1))) := by
      rw [← pow_add, Nat.add_sub_of_le hmono]
    rw [hsub_idx, h2eq, pow_succ']
    field_simp [hp_pos.ne', (show (2 : ℝ) ^ syrValSumP p c x (t - (i + 1)) ≠ 0 by positivity),
      (show (2 : ℝ) ^ (syrValSumP p c x t - syrValSumP p c x (t - (i + 1))) ≠ 0 by positivity)]
  rw [hshift]
  have hsum_le : ∑ r ∈ Finset.Icc 1 t,
        (p : ℝ) ^ r / (2 : ℝ) ^ (syrValSumP p c x t - syrValSumP p c x (t - r)) ≤
      NM ^ β * ∑ r ∈ Finset.Icc 1 t, ((p : ℝ) * (2 : ℝ) ^ δ / 4) ^ r := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr => ?_
    have hden_lb : (2 : ℝ) ^ ((2 - δ) * (r : ℝ) - β * (Real.log NM / Real.log 2)) ≤
        (2 : ℝ) ^ (syrValSumP p c x t - syrValSumP p c x (t - r)) := by
      rw [← Real.rpow_natCast (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hsuf r hr)
    refine le_trans (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r)
      (by positivity) hden_lb) (le_of_eq ?_)
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), hNM_rpow, div_mul_eq_div_div, div_inv_eq_mul,
      show (2 : ℝ) ^ ((2 - δ) * (r : ℝ)) = ((2 : ℝ) ^ (2 - δ)) ^ r by
        rw [← Real.rpow_natCast _ r, ← Real.rpow_mul (by norm_num)],
      show (p : ℝ) ^ r / ((2 : ℝ) ^ (2 - δ)) ^ r = ((p : ℝ) / (2 : ℝ) ^ (2 - δ)) ^ r by
        rw [← div_pow],
      show (p : ℝ) / (2 : ℝ) ^ (2 - δ) = (p : ℝ) * (2 : ℝ) ^ δ / 4 by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
        field_simp [(by positivity : (2 : ℝ) ^ δ ≠ 0)]]
    ring
  calc (c : ℝ) * ((1 / (p : ℝ)) * ∑ r ∈ Finset.Icc 1 t,
          (p : ℝ) ^ r / (2 : ℝ) ^ (syrValSumP p c x t - syrValSumP p c x (t - r)))
      ≤ (c : ℝ) * ((1 / (p : ℝ)) * (NM ^ β *
          ∑ r ∈ Finset.Icc 1 t, ((p : ℝ) * (2 : ℝ) ^ δ / 4) ^ r)) := by gcongr
    _ = ((c : ℝ) / (p : ℝ)) * NM ^ β *
          ∑ r ∈ Finset.Icc 1 t, ((p : ℝ) * (2 : ℝ) ^ δ / 4) ^ r := by ring

/-! ## 2. Factored Pointwise Tube Lower & Upper Sub-Lemmas -/

private lemma two_rpow_two_mul_eq_four_pow (t : ℕ) :
    (2 : ℝ) ^ ((2 : ℝ) * (t : ℝ)) = (4 : ℝ) ^ t := by
  rw [← Real.rpow_natCast (4 : ℝ) t, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num)]

private lemma tube_pointwise_lower {p c x t S : ℕ} {ε η NM : ℝ}
    (hx1 : 1 ≤ x) (_hε : 0 < ε) (_hη0 : 0 < η) (hη_le : 3 * η / 2 ≤ ε)
    (hNM_rpow : (2 : ℝ) ^ ((η / 2) * (Real.log NM / Real.log 2)) ≤ (x : ℝ) ^ η)
    (h2ηt : (2 : ℝ) ^ (η * (t : ℝ)) ≤ (x : ℝ) ^ (η / 2))
    (hS_ub : (S : ℝ) ≤ (2 + η) * (t : ℝ) + (η / 2) * (Real.log NM / Real.log 2))
    (hTk_eq : ((syrOddStepP p c)^[t] x : ℝ) =
      (x : ℝ) * ((p : ℝ) ^ t / (2 : ℝ) ^ S) + (syrTupleCP p c x t : ℝ) / (2 : ℝ) ^ S) :
    (x : ℝ) ^ (1 - ε) * ((p : ℝ) / 4) ^ t ≤ ((syrOddStepP p c)^[t] x : ℝ) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hS_ub
  rw [Real.rpow_natCast, Real.rpow_add (by norm_num), add_mul,
    Real.rpow_add (by norm_num), two_rpow_two_mul_eq_four_pow] at h1
  have hprod : (2 : ℝ) ^ (η * (t : ℝ)) * (2 : ℝ) ^ ((η / 2) * (Real.log NM / Real.log 2)) ≤
      (x : ℝ) ^ ε := by
    calc _ ≤ (x : ℝ) ^ (η / 2) * (x : ℝ) ^ η :=
            mul_le_mul h2ηt hNM_rpow (by positivity) (by positivity)
      _ = (x : ℝ) ^ (3 * η / 2) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
      _ ≤ (x : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1) hη_le
  have h2S_ub : (2 : ℝ) ^ S ≤ (4 : ℝ) ^ t * (x : ℝ) ^ ε := by
    have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ t := by positivity
    calc (2 : ℝ) ^ S ≤ (4 : ℝ) ^ t *
          ((2 : ℝ) ^ (η * (t : ℝ)) * (2 : ℝ) ^ ((η / 2) * (Real.log NM / Real.log 2))) := by
            linarith [h1]
      _ ≤ (4 : ℝ) ^ t * (x : ℝ) ^ ε := mul_le_mul_of_nonneg_left hprod h4
  have hxeq : (x : ℝ) ^ (1 - ε) = (x : ℝ) / (x : ℝ) ^ ε := by
    rw [Real.rpow_sub hx_pos, Real.rpow_one]
  have hmain : (x : ℝ) ^ (1 - ε) * ((p : ℝ) / 4) ^ t ≤ (x : ℝ) * ((p : ℝ) ^ t / (2 : ℝ) ^ S) := by
    rw [hxeq, div_pow]
    have hrew : (x : ℝ) / (x : ℝ) ^ ε * ((p : ℝ) ^ t / (4 : ℝ) ^ t) =
        (x : ℝ) * ((p : ℝ) ^ t / ((4 : ℝ) ^ t * (x : ℝ) ^ ε)) := by
      field_simp [(by positivity : (4 : ℝ) ^ t ≠ 0), (by positivity : (x : ℝ) ^ ε ≠ 0)]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) h2S_ub) hx_pos.le
  rw [hTk_eq]
  have hcn : (0 : ℝ) ≤ (syrTupleCP p c x t : ℝ) / (2 : ℝ) ^ S := by positivity
  linarith

private lemma tube_carry_upper {p c x t : ℕ} {ε η NM : ℝ}
    (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p) (hx1 : 1 ≤ x) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (_hε : 0 < ε)
    (hNM_pos : 0 < NM) (hNM_half : NM ^ (η / 2) ≤ (x : ℝ) ^ η)
    (h2ηt : (2 : ℝ) ^ (η * (t : ℝ)) ≤ (x : ℝ) ^ (η / 2))
    (h2t_le : (2 : ℝ) ^ (2 * t) ≤ (x : ℝ))
    (hη3_half : 3 * η / 2 ≤ ε / 2)
    (hsuf_t : ∀ r ∈ Finset.Icc 1 t,
      (2 - η) * (r : ℝ) - (η / 2) * (Real.log NM / Real.log 2) ≤
        ((syrValSumP p c x t - syrValSumP p c x (t - r) : ℕ) : ℝ)) :
    (syrTupleCP p c x t : ℝ) / (2 : ℝ) ^ syrValSumP p c x t ≤
      6 * (c : ℝ) * (x : ℝ) ^ (1 + ε / 2) * ((p : ℝ) / 4) ^ t := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hx1r : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hcarry := carry_geom_bound_general (p := p) (c := c) (x := x) (t := t)
    (δ := η) (β := η / 2) (NM := NM) (by omega) hNM_pos hsuf_t
  rcases eq_or_lt_of_le hp3 with rfl | hp4
  · have hq_le : (3 : ℝ) * (2 : ℝ) ^ η / 4 ≤ 9 / 10 := p3_q_le_nine_tenths hη1
    have hgs : ∑ r ∈ Finset.Icc 1 t, ((3 : ℝ) * (2 : ℝ) ^ η / 4) ^ r ≤ 9 := by
      calc _ ≤ ((3 : ℝ) * (2 : ℝ) ^ η / 4) / (1 - (3 : ℝ) * (2 : ℝ) ^ η / 4) :=
              geom_Icc_sum_le (by positivity) (by linarith)
        _ ≤ (9 / 10) / (1 - 9 / 10) := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        _ = 9 := by norm_num
    have h43_le : (4 / 3 : ℝ) ^ t ≤ (x : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (4 / 3 : ℝ) ^ t ≤ (2 : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
        _ = ((2 : ℝ) ^ (2 * t)) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_natCast (2 : ℝ) (2 * t), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast (2 : ℝ) t]; congr 1; push_cast; ring
        _ ≤ (x : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h2t_le (by norm_num)
    have h1 : (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t ≤
        3 * (c : ℝ) * (x : ℝ) ^ η := by
      have hc' : (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t ≤
          ((c : ℝ) / 3) * NM ^ (η / 2) * ∑ r ∈ Finset.Icc 1 t, ((3 : ℝ) * (2 : ℝ) ^ η / 4) ^ r := by
        simpa [Nat.cast_ofNat] using hcarry
      have hmul : ((c : ℝ) / 3) * NM ^ (η / 2) * ∑ r ∈ Finset.Icc 1 t, ((3 : ℝ) * (2 : ℝ) ^ η / 4) ^ r ≤
          ((c : ℝ) / 3) * (x : ℝ) ^ η * 9 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hNM_half (by positivity)) hgs
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      linarith
    have hx_pow_le : (x : ℝ) ^ η * (x : ℝ) ^ ((1 : ℝ) / 2) ≤ (x : ℝ) ^ (1 + ε / 2) := by
      rw [← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le hx1r (by linarith)
    have hcancel : (x : ℝ) ^ η ≤ (x : ℝ) ^ (1 + ε / 2) * ((3 : ℝ) / 4) ^ t := by
      have h1' : (x : ℝ) ^ η * (4 / 3 : ℝ) ^ t ≤ (x : ℝ) ^ (1 + ε / 2) :=
        le_trans (mul_le_mul_of_nonneg_left h43_le (by positivity)) hx_pow_le
      have hmul := mul_le_mul_of_nonneg_right h1' (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ t)
      have hid : (4 / 3 : ℝ) ^ t * (3 / 4 : ℝ) ^ t = 1 := by rw [← mul_pow]; norm_num
      linarith [show (x : ℝ) ^ η * (4 / 3 : ℝ) ^ t * (3 / 4 : ℝ) ^ t = (x : ℝ) ^ η by
        rw [mul_assoc, hid, mul_one]]
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hcr : (0 : ℝ) ≤ (x : ℝ) ^ (1 + ε / 2) * ((3 : ℝ) / 4) ^ t := by positivity
    simpa [Nat.cast_ofNat] using
      (by nlinarith : (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t ≤
        6 * (c : ℝ) * (x : ℝ) ^ (1 + ε / 2) * ((3 : ℝ) / 4) ^ t)
  · have hp5 : 5 ≤ p := by omega
    set q : ℝ := (p : ℝ) * (2 : ℝ) ^ η / 4
    have hq_gt : (5 : ℝ) / 4 < q := by
      have h2η : (1 : ℝ) < (2 : ℝ) ^ η := Real.one_lt_rpow (by norm_num) hη0
      have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      dsimp [q]; nlinarith
    have hqt : q ^ t ≤ (x : ℝ) ^ (η / 2) * ((p : ℝ) / 4) ^ t := by
      have heq : q ^ t = (2 : ℝ) ^ (η * (t : ℝ)) * ((p : ℝ) / 4) ^ t := by
        dsimp [q]; rw [show (p : ℝ) * (2 : ℝ) ^ η / 4 = (2 : ℝ) ^ η * ((p : ℝ) / 4) by ring,
          mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ η) t, ← Real.rpow_mul (by norm_num)]
      rw [heq]; exact mul_le_mul_of_nonneg_right h2ηt (by positivity)
    have h5p : 5 / (p : ℝ) ≤ 6 := by
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < p))]
      have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      linarith
    have hx3 : (x : ℝ) ^ η * (x : ℝ) ^ (η / 2) ≤ (x : ℝ) ^ (1 + ε / 2) := by
      rw [← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le hx1r (by linarith)
    calc _ ≤ ((c : ℝ) / (p : ℝ)) * (x : ℝ) ^ η * (5 * q ^ t) :=
            le_trans hcarry (mul_le_mul (by gcongr) (geom_Icc_gt_five_fourths_le hq_gt)
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
      _ ≤ ((c : ℝ) / (p : ℝ)) * (x : ℝ) ^ η * (5 * ((x : ℝ) ^ (η / 2) * ((p : ℝ) / 4) ^ t)) := by
            gcongr
      _ = (5 / (p : ℝ)) * (c : ℝ) * ((x : ℝ) ^ η * (x : ℝ) ^ (η / 2)) * ((p : ℝ) / 4) ^ t := by
            ring
      _ ≤ 6 * (c : ℝ) * (x : ℝ) ^ (1 + ε / 2) * ((p : ℝ) / 4) ^ t := by gcongr

private lemma tube_pointwise_bounds {p c M k x t : ℕ} {ε η : ℝ}
    (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p) (hc_odd : c % 2 = 1) (hc_pos : 1 ≤ c)
    (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hη_eps : η * (Real.log (p : ℝ) / Real.log 4 + 1) ≤ ε / 2)
    (hx_lo : 2 ^ M ≤ x) (hx_odd : x % 2 = 1) (hM4 : 4 ≤ M)
    (hx_8c : (8 * (c : ℝ)) ^ (2 / ε) ≤ (x : ℝ))
    (hk_ub : (k : ℝ) ≤ ((1 - η) / 2) * (M : ℝ)) (htk : t ≤ k)
    (hpref : ∀ j ∈ Finset.Icc 1 k,
      (syrValSumP p c x j : ℝ) <
        (2 + η) * (j : ℝ) + (η / 2) * (Real.log ((2 ^ (M + 1) - 1 : ℕ) : ℝ) / Real.log 2))
    (hsuf : ∀ j ∈ Finset.Icc 1 k, ∀ r ∈ Finset.Icc 1 j,
      (2 - η) * (r : ℝ) - (η / 2) * (Real.log ((2 ^ (M + 1) - 1 : ℕ) : ℝ) / Real.log 2) ≤
        ((syrValSumP p c x j - syrValSumP p c x (j - r) : ℕ) : ℝ)) :
    (x : ℝ) ^ (1 - ε) * ((p : ℝ) / 4) ^ t ≤ ((syrOddStepP p c)^[t] x : ℝ) ∧
    ((syrOddStepP p c)^[t] x : ℝ) ≤ (x : ℝ) ^ (1 + ε) * ((p : ℝ) / 4) ^ t := by
  have hx16 : 16 ≤ x := le_trans (Nat.pow_le_pow_right (by omega : 0 < 2) hM4) hx_lo
  have hx1 : 1 ≤ x := by omega
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hx1r : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  by_cases ht0 : t = 0
  · subst ht0; simp only [Function.iterate_zero_apply, pow_zero, mul_one]
    exact ⟨(Real.rpow_le_rpow_of_exponent_le hx1r (by linarith : 1 - ε ≤ 1)).trans_eq (Real.rpow_one _),
      (Real.rpow_one (x : ℝ)).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le hx1r (by linarith : 1 ≤ 1 + ε))⟩
  · have ht1 : 1 ≤ t := by omega
    have ht_mem : t ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨ht1, htk⟩
    set NM : ℝ := ((2 ^ (M + 1) - 1 : ℕ) : ℝ)
    have hNM_pos : 0 < NM := by
      have := Nat.one_le_pow M 2 (by decide)
      dsimp [NM]; exact_mod_cast (show 1 ≤ 2 ^ (M + 1) - 1 by rw [pow_succ']; omega)
    have hNM_le_sq : NM ≤ (x : ℝ) ^ 2 := by
      have h1 : 2 ^ (M + 1) - 1 ≤ 2 * 2 ^ M := by rw [pow_succ']; omega
      have h2 : 2 * 2 ^ M ≤ 2 * x := Nat.mul_le_mul_left 2 hx_lo
      have h3 : 2 * x ≤ x * x := Nat.mul_le_mul_right x (by omega)
      have h4 : 2 ^ (M + 1) - 1 ≤ x ^ 2 := by simpa [sq] using le_trans h1 (le_trans h2 h3)
      dsimp [NM]; exact_mod_cast h4
    have hNM_half : NM ^ (η / 2) ≤ (x : ℝ) ^ η := by
      calc NM ^ (η / 2) ≤ ((x : ℝ) ^ 2) ^ (η / 2) :=
              Real.rpow_le_rpow hNM_pos.le hNM_le_sq (by linarith)
        _ = (x : ℝ) ^ η := by
              rw [← Real.rpow_natCast (x : ℝ) 2, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
    have hNM_rpow : (2 : ℝ) ^ ((η / 2) * (Real.log NM / Real.log 2)) ≤ (x : ℝ) ^ η := by
      have heq : (2 : ℝ) ^ ((η / 2) * (Real.log NM / Real.log 2)) = NM ^ (η / 2) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', Real.exp_log hNM_pos]
      exact heq ▸ hNM_half
    have h2t_le : (2 : ℝ) ^ (2 * t) ≤ (x : ℝ) := by
      have h2t : 2 * t ≤ M := by
        have ht_r : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htk
        exact_mod_cast (by nlinarith : (2 * t : ℝ) ≤ (M : ℝ))
      exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega) h2t) hx_lo
    have h2ηt : (2 : ℝ) ^ (η * (t : ℝ)) ≤ (x : ℝ) ^ (η / 2) := by
      calc (2 : ℝ) ^ (η * (t : ℝ)) = ((2 : ℝ) ^ (2 * t)) ^ (η / 2) := by
              rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
        _ ≤ (x : ℝ) ^ (η / 2) := Real.rpow_le_rpow (by positivity) h2t_le (by linarith)
    have hη3_half : 3 * η / 2 ≤ ε / 2 := by
      have hlog3 : Real.log 3 ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hp3)
      have h1 : Real.log 3 / Real.log 4 ≤ Real.log (p : ℝ) / Real.log 4 :=
        div_le_div_of_nonneg_right hlog3 (Real.log_pos (by norm_num)).le
      nlinarith [p3_log2_bounds.2.2.2.1]
    have haff : (2 : ℝ) ^ syrValSumP p c x t * ((syrOddStepP p c)^[t] x : ℝ) =
        (p : ℝ) ^ t * (x : ℝ) + (syrTupleCP p c x t : ℝ) := by
      exact_mod_cast syr_affine_identity_general_p p c t x hp_odd hc_odd hx_odd
    have hTk_eq : ((syrOddStepP p c)^[t] x : ℝ) =
        (x : ℝ) * ((p : ℝ) ^ t / (2 : ℝ) ^ syrValSumP p c x t) +
        (syrTupleCP p c x t : ℝ) / (2 : ℝ) ^ syrValSumP p c x t := by
      field_simp [(by positivity : (2 : ℝ) ^ syrValSumP p c x t ≠ 0)]; linarith
    have hlb := tube_pointwise_lower hx1 hε hη0 (by linarith) hNM_rpow h2ηt (hpref t ht_mem).le hTk_eq
    have hsuf_t := hsuf t ht_mem
    have hS_lo : (2 - η) * (t : ℝ) - (η / 2) * (Real.log NM / Real.log 2) ≤
        (syrValSumP p c x t : ℝ) := by
      simpa [syrValSumP] using hsuf_t t (Finset.mem_Icc.mpr ⟨ht1, le_rfl⟩)
    have h2S_lb : (4 : ℝ) ^ t * (x : ℝ) ^ (-(3 * η / 2)) ≤ (2 : ℝ) ^ syrValSumP p c x t := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hS_lo
      rw [Real.rpow_natCast, sub_eq_add_neg, Real.rpow_add (by norm_num), sub_mul,
        sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
        two_rpow_two_mul_eq_four_pow, Real.rpow_neg (by norm_num)] at h1
      have h2 : (x : ℝ) ^ (-(3 * η / 2)) ≤
          ((2 : ℝ) ^ (η * (t : ℝ)))⁻¹ * ((2 : ℝ) ^ ((η / 2) * (Real.log NM / Real.log 2)))⁻¹ := by
        rw [Real.rpow_neg hx_pos.le, ← mul_inv]
        refine inv_anti₀ (by positivity) ?_
        calc _ ≤ (x : ℝ) ^ (η / 2) * (x : ℝ) ^ η :=
                mul_le_mul h2ηt hNM_rpow (by positivity) (by positivity)
          _ = (x : ℝ) ^ (3 * η / 2) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
      have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ t := by positivity
      calc (4 : ℝ) ^ t * (x : ℝ) ^ (-(3 * η / 2))
          ≤ (4 : ℝ) ^ t * (((2 : ℝ) ^ (η * (t : ℝ)))⁻¹ *
              ((2 : ℝ) ^ ((η / 2) * (Real.log NM / Real.log 2)))⁻¹) :=
            mul_le_mul_of_nonneg_left h2 h4
        _ ≤ (2 : ℝ) ^ syrValSumP p c x t := by linarith [h1]
    have hmt : (x : ℝ) * ((p : ℝ) ^ t / (2 : ℝ) ^ syrValSumP p c x t) ≤
        (x : ℝ) ^ (1 + ε / 2) * ((p : ℝ) / 4) ^ t := by
      have h1 : (x : ℝ) * ((p : ℝ) ^ t / (2 : ℝ) ^ syrValSumP p c x t) ≤
          (x : ℝ) * ((p : ℝ) ^ t / ((4 : ℝ) ^ t * (x : ℝ) ^ (-(3 * η / 2)))) := by gcongr
      have heq : (x : ℝ) * ((p : ℝ) ^ t / ((4 : ℝ) ^ t * (x : ℝ) ^ (-(3 * η / 2)))) =
          (x : ℝ) ^ (1 + 3 * η / 2) * ((p : ℝ) / 4) ^ t := by
        rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_neg hx_pos.le, div_pow]
        field_simp [(by positivity : (4 : ℝ) ^ t ≠ 0),
          (by positivity : (x : ℝ) ^ (3 * η / 2) ≠ 0)]
      exact le_trans h1 (heq ▸ mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hx1r (by linarith)) (by positivity))
    have hct := tube_carry_upper hp_odd hp3 hx1 hη0 hη1 hε hNM_pos hNM_half h2ηt h2t_le hη3_half hsuf_t
    have hx_8c_lin : 8 * (c : ℝ) ≤ (x : ℝ) ^ (ε / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hx_8c (by linarith : 0 ≤ ε / 2)
      rw [← Real.rpow_mul (by positivity),
        show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'], Real.rpow_one] at h1
      exact h1
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
    have htot : (1 + 6 * (c : ℝ)) * (x : ℝ) ^ (1 + ε / 2) ≤ (x : ℝ) ^ (1 + ε) := by
      calc _ ≤ (8 * (c : ℝ)) * (x : ℝ) ^ (1 + ε / 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (x : ℝ) ^ (ε / 2) * (x : ℝ) ^ (1 + ε / 2) := by gcongr
        _ = (x : ℝ) ^ (1 + ε) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hpt : (0 : ℝ) ≤ ((p : ℝ) / 4) ^ t := by positivity
    refine ⟨hlb, ?_⟩
    rw [hTk_eq]
    calc (x : ℝ) * ((p : ℝ) ^ t / (2 : ℝ) ^ syrValSumP p c x t) +
          (syrTupleCP p c x t : ℝ) / (2 : ℝ) ^ syrValSumP p c x t
        ≤ (1 + 6 * (c : ℝ)) * (x : ℝ) ^ (1 + ε / 2) * ((p : ℝ) / 4) ^ t := by linarith
      _ ≤ (x : ℝ) ^ (1 + ε) * ((p : ℝ) / 4) ^ t := mul_le_mul_of_nonneg_right htot hpt

/-! ## 3. Dyadic-Shell Union Bound & Main Tube Theorem -/

private lemma tube_shell_density_bound {p c M : ℕ} {ε η : ℝ}
    (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p) (hc_odd : c % 2 = 1) (hc_pos : 1 ≤ c)
    (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hη_eps : η * (Real.log (p : ℝ) / Real.log 4 + 1) ≤ ε / 2)
    (hη_def : η = etaOfPEps p ε) :
    dyadicShellDensity (STubeSet p c ε)ᶜ M ≤
      (4 + 16 / η ^ 2 + (8 / η ^ 2) * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24)) := by
  by_cases hM : M0OfEta η ≤ M
  · obtain ⟨hk1, h2k, hlo_hi, hhi_M, hrate, hconst⟩ := kEta_shell_bounds hη0 hη1 hM
    have hM4 : 4 ≤ M := le_trans (le_max_left _ _) hM
    set k := Nat.floor (((1 - η) / 2) * (M : ℝ))
    set NM := 2 ^ (M + 1) - 1
    set Shi := Nat.floor ((2 + η) * (k : ℝ))
    have hNM16 : 16 ≤ NM := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 5 ≤ M + 1)
      dsimp [NM]; omega
    have hlogNM : Nat.log 2 NM = M := by
      have h1 : 2 ^ M ≤ NM := by
        have := Nat.one_le_pow M 2 (by decide); dsimp [NM]; rw [pow_succ']; omega
      have h2 : NM < 2 ^ (M + 1) := by
        have := Nat.one_le_pow (M + 1) 2 (by decide); dsimp [NM]; omega
      exact Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨h1, h2⟩
    have hShi_pow : 2 ^ Shi ≤ NM := by
      have h1 : 2 ^ Shi ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hhi_M
      have h2 : 2 ^ M ≤ NM := by
        have := Nat.one_le_pow M 2 (by decide); dsimp [NM]; rw [pow_succ']; omega
      exact le_trans h1 h2
    let bad1 := (Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ Shi ≤ syrValSumP p c x k)
    let f3 : ℕ → Finset ℕ := fun t =>
      (Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x k < Shi ∧
        (2 + η) * (t : ℝ) + (η / 2) * (Real.log (NM : ℝ) / Real.log 2) ≤ (syrValSumP p c x t : ℝ))
    let f4 : ℕ → ℕ → Finset ℕ := fun t r =>
      (Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x t < Shi ∧
        ((syrValSumP p c x t - syrValSumP p c x (t - r) : ℕ) : ℝ) <
          (2 - η) * (r : ℝ) - (η / 2) * (Real.log (NM : ℝ) / Real.log 2))
    let bad3 := (Finset.Icc 1 k).biUnion f3
    let bad4 := (Finset.Icc 1 k).biUnion fun t => (Finset.Icc 1 t).biUnion (f4 t)
    let bad := bad1 ∪ bad3 ∪ bad4
    have hsub : dyadicShell (STubeSet p c ε)ᶜ M ⊆ bad := fun x hx => by
      obtain ⟨⟨hxlo, hxhi⟩, hxS⟩ := by simpa [dyadicShell] using hx
      have hxNM : x ∈ Finset.Icc 1 NM :=
        Finset.mem_Icc.mpr ⟨le_trans (Nat.one_le_pow M 2 (by decide)) hxlo, by dsimp [NM]; omega⟩
      simp only [STubeSet, Set.mem_ofPred_eq, not_forall] at hxS
      obtain ⟨hxX0, hxodd, t, htk, hfail⟩ := hxS
      rw [← hη_def, hconst x (Finset.mem_Ico.mpr ⟨hxlo, hxhi⟩)] at htk
      by_contra hnb
      simp only [bad, bad1, bad3, bad4, f3, f4, Finset.mem_union, Finset.mem_filter,
        Finset.mem_biUnion, not_or, not_and, not_exists, not_lt] at hnb
      have hlt_Shi : syrValSumP p c x k < Shi := by
        by_contra h; have := hnb.1.1 hxNM hxodd; omega
      have hpref : ∀ j ∈ Finset.Icc 1 k,
          (syrValSumP p c x j : ℝ) <
            (2 + η) * (j : ℝ) + (η / 2) * (Real.log (NM : ℝ) / Real.log 2) := fun j hj => by
        by_contra hge
        exact hnb.1.2 j hj hxNM hxodd hlt_Shi (not_lt.mp hge)
      have hsuf : ∀ j ∈ Finset.Icc 1 k, ∀ r ∈ Finset.Icc 1 j,
          (2 - η) * (r : ℝ) - (η / 2) * (Real.log (NM : ℝ) / Real.log 2) ≤
            ((syrValSumP p c x j - syrValSumP p c x (j - r) : ℕ) : ℝ) := fun j hj r hr =>
        hnb.2 j hj r hr hxNM hxodd (lt_of_le_of_lt (syrValSumP_mono (Finset.mem_Icc.mp hj).2) hlt_Shi)
      have hx8c : (8 * (c : ℝ)) ^ (2 / ε) ≤ (x : ℝ) :=
        le_trans (Nat.le_ceil _) (by
          exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxX0)
      have hk_ub : (k : ℝ) ≤ ((1 - η) / 2) * (M : ℝ) :=
        Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg M))
      exact hfail (tube_pointwise_bounds hp_odd hp3 hc_odd hc_pos hε hη0 hη1 hη_eps
        hxlo hxodd hM4 hx8c hk_ub htk hpref hsuf)
    have hNM_ge : (2 : ℝ) ^ M ≤ (NM : ℝ) := by
      have := Nat.one_le_pow M 2 (by decide)
      exact_mod_cast (show 2 ^ M ≤ 2 ^ (M + 1) - 1 by rw [pow_succ']; omega)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hu_pos : 0 < (M : ℝ) * η ^ 2 := by positivity
    have hk_le_half : (k : ℝ) ≤ (M : ℝ) / 2 := by
      have h1 : (k : ℝ) ≤ ((1 - η) / 2) * (M : ℝ) :=
        Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg M))
      nlinarith
    have hlog2_gt : (69 : ℝ) / 100 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1_le : (bad1.card : ℝ) ≤ (NM : ℝ) * (2 * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24))) := by
      have hch := (all_odd_p_two_sided_valsum_chernoff hp_odd hc_odd hk1 hη0 hη1 hNM16
        (hlogNM.symm ▸ le_trans hlo_hi hhi_M) (hlogNM.symm ▸ hhi_M)).1
      have h2 : (2 : ℝ) ^ (-(η ^ 2 * (k : ℝ) / 6)) ≤ 2 * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24)) := by
        rw [show (2 : ℝ) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24)) =
          (2 : ℝ) ^ (1 - (M : ℝ) * (η ^ 2 / 24)) by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]; congr 1; ring]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact le_trans hch (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    have h3_le : (bad3.card : ℝ) ≤
        (NM : ℝ) * ((8 / η ^ 2) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24))) := by
      have hbi : (bad3.card : ℝ) ≤ ∑ t ∈ Finset.Icc 1 k, ((f3 t).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hterm : ∀ t ∈ Finset.Icc 1 k,
          ((f3 t).card : ℝ) ≤ (NM : ℝ) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 5)) := fun t ht => by
        have h0 := all_odd_p_prefix_upper_tail_all_t hp_odd hc_odd (Finset.mem_Icc.mp ht).2 hη0 hη1
          (by linarith : 0 < η / 2) hNM16 (hlogNM.symm ▸ hhi_M)
        have hnp : (NM : ℝ) ^ (-(2 * η * (η / 2) / 5)) ≤ (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 5)) := by
          calc _ ≤ ((2 : ℝ) ^ M) ^ (-(2 * η * (η / 2) / 5)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hNM_ge (by nlinarith [sq_nonneg η])
            _ = (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 5)) := by
                  rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        exact le_trans h0 (mul_le_mul_of_nonneg_left hnp (Nat.cast_nonneg _))
      have hsum : (bad3.card : ℝ) ≤ (NM : ℝ) * ((k : ℝ) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 5))) := by
        calc _ ≤ ∑ _t ∈ Finset.Icc 1 k, (NM : ℝ) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 5)) :=
                le_trans hbi (Finset.sum_le_sum hterm)
          _ = (NM : ℝ) * ((k : ℝ) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 5))) := by
                rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]; ring
      have hsplit : (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 5)) =
          (2 : ℝ) ^ (-((19 : ℝ) / 120 * ((M : ℝ) * η ^ 2))) *
            (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have h16 : (2 : ℝ) ^ (-((19 : ℝ) / 120 * ((M : ℝ) * η ^ 2))) ≤ 16 / ((M : ℝ) * η ^ 2) :=
        le_trans (exp_neg_mul_le_inv (by norm_num) hu_pos)
          (by rw [div_le_div_iff₀ (by positivity) hu_pos]; nlinarith only [hu_pos, hlog2_gt])
      have hk16 : (k : ℝ) * (16 / ((M : ℝ) * η ^ 2)) ≤ 8 / η ^ 2 := by
        calc _ ≤ ((M : ℝ) / 2) * (16 / ((M : ℝ) * η ^ 2)) := by gcongr
          _ = 8 / η ^ 2 := by field_simp [hM_pos.ne', hη0.ne']; ring
      have hdec : (k : ℝ) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 5)) ≤
          (8 / η ^ 2) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24)) := by
        rw [hsplit, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (le_trans (mul_le_mul_of_nonneg_left h16 (Nat.cast_nonneg _)) hk16) (by positivity)
      exact le_trans hsum (mul_le_mul_of_nonneg_left hdec (Nat.cast_nonneg _))
    have h4_le : (bad4.card : ℝ) ≤
        (NM : ℝ) * (((4 / η ^ 2) * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24))) := by
      have hbi : (bad4.card : ℝ) ≤
          ∑ t ∈ Finset.Icc 1 k, ∑ r ∈ Finset.Icc 1 t, ((f4 t r).card : ℝ) := by
        have h1 := Finset.card_biUnion_le (s := Finset.Icc 1 k)
          (t := fun t => (Finset.Icc 1 t).biUnion (f4 t))
        have h2 : ∀ t ∈ Finset.Icc 1 k,
            ((Finset.Icc 1 t).biUnion (f4 t)).card ≤ ∑ r ∈ Finset.Icc 1 t, (f4 t r).card :=
          fun _ _ => Finset.card_biUnion_le
        exact_mod_cast le_trans h1 (Finset.sum_le_sum h2)
      have hterm : ∀ t ∈ Finset.Icc 1 k, ∀ r ∈ Finset.Icc 1 t,
          ((f4 t r).card : ℝ) ≤ (NM : ℝ) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 4)) := fun t _ r hr => by
        have h0 := all_odd_p_suffix_lower_tail_of_shi hp_odd hc_odd (Finset.mem_Icc.mp hr).2
          hη0 (by linarith) (by linarith : 0 < η / 2) (by omega) hShi_pow
        have hnp : (NM : ℝ) ^ (-(η * (η / 2) / 2)) ≤ (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 4)) := by
          calc _ ≤ ((2 : ℝ) ^ M) ^ (-(η * (η / 2) / 2)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hNM_ge (by nlinarith [sq_nonneg η])
            _ = (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 4)) := by
                  rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        exact le_trans h0 (mul_le_mul_of_nonneg_left hnp (Nat.cast_nonneg _))
      have hcnt : ∑ t ∈ Finset.Icc 1 k, ∑ _r ∈ Finset.Icc 1 t,
          (NM : ℝ) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 4)) ≤
          (NM : ℝ) * (((k : ℝ) * (k : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 4))) := by
        have h1 : ∀ t ∈ Finset.Icc 1 k,
            ∑ _r ∈ Finset.Icc 1 t, (NM : ℝ) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 4)) ≤
            (k : ℝ) * ((NM : ℝ) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 4))) := fun t ht => by
          rw [Finset.sum_const, Nat.card_Icc, show t + 1 - 1 = t by omega, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp ht).2) (by positivity)
        calc _ ≤ ∑ _t ∈ Finset.Icc 1 k,
                (k : ℝ) * ((NM : ℝ) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 4))) :=
                Finset.sum_le_sum h1
          _ = (NM : ℝ) * (((k : ℝ) * (k : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 4))) := by
                rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]; ring
      have hsplit : (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 4)) =
          (2 : ℝ) ^ (-((5 : ℝ) / 24 * ((M : ℝ) * η ^ 2))) *
            (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have h16 : (2 : ℝ) ^ (-((5 : ℝ) / 24 * ((M : ℝ) * η ^ 2))) ≤ 16 / ((M : ℝ) * η ^ 2) :=
        le_trans (exp_neg_mul_le_inv (by norm_num) hu_pos)
          (by rw [div_le_div_iff₀ (by positivity) hu_pos]; nlinarith only [hu_pos, hlog2_gt])
      have hkk : ((k : ℝ) * (k : ℝ)) * (16 / ((M : ℝ) * η ^ 2)) ≤ (4 / η ^ 2) * (M : ℝ) := by
        have hk2 : (k : ℝ) * (k : ℝ) ≤ (M : ℝ) ^ 2 / 4 := by
          nlinarith only [hk_le_half, Nat.cast_nonneg (α := ℝ) k]
        calc _ ≤ ((M : ℝ) ^ 2 / 4) * (16 / ((M : ℝ) * η ^ 2)) := by gcongr
          _ = (4 / η ^ 2) * (M : ℝ) := by field_simp [hM_pos.ne', hη0.ne']; ring
      have hdec : ((k : ℝ) * (k : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 4)) ≤
          ((4 / η ^ 2) * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24)) := by
        rw [hsplit, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (le_trans (mul_le_mul_of_nonneg_left h16 (by positivity)) hkk) (by positivity)
      exact le_trans (le_trans hbi (Finset.sum_le_sum fun t ht => Finset.sum_le_sum (hterm t ht)))
        (le_trans hcnt (mul_le_mul_of_nonneg_left hdec (Nat.cast_nonneg _)))
    have hbad : (bad.card : ℝ) ≤ (NM : ℝ) *
        ((2 + 8 / η ^ 2 + (4 / η ^ 2) * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24))) := by
      have hcu : (bad.card : ℝ) ≤ (bad1.card : ℝ) + (bad3.card : ℝ) + (bad4.card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have hadd := add_le_add (add_le_add h1_le h3_le) h4_le
      calc (bad.card : ℝ) ≤ (bad1.card : ℝ) + (bad3.card : ℝ) + (bad4.card : ℝ) := hcu
        _ ≤ _ := hadd
        _ = (NM : ℝ) * ((2 + 8 / η ^ 2 + (4 / η ^ 2) * (M : ℝ)) *
              (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24))) := by ring
    exact (dyadicShell_card_le_of_bad_count hsub hbad).trans_eq (by ring)
  · have hemp : dyadicShell (STubeSet p c ε)ᶜ M = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      obtain ⟨⟨_, hxhi⟩, hxS⟩ := by simpa [dyadicShell] using hx
      have hlt : x < 2 ^ M0OfEta η :=
        lt_of_lt_of_le hxhi (Nat.pow_le_pow_right (by omega) (by omega))
      have hX0 : 2 ^ M0OfEta η ≤ X0Korec p c ε := by rw [hη_def]; exact le_max_left _ _
      simp only [STubeSet, Set.mem_ofPred_eq, not_forall] at hxS
      obtain ⟨hx_ge, _⟩ := hxS; omega
    simp only [dyadicShellDensity, hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity

/-- Unconditional universal all-odd `p ≥ 3`, all-odd `c ≥ 1` simultaneous full-path
trajectory-tube envelope for ALL `0 ≤ t ≤ k_η(x)`, with explicit convergent reciprocal sum
`≤ 192/η² + 768/η⁴ + 18432/η⁶`, `O_ε(1 / log(N + 1))` Tao logarithmic density, and
all-`σ ∈ [0, 1)` Dirichlet density-`1`. -/
theorem all_odd_p_simultaneous_trajectory_tube {p c : ℕ} {ε : ℝ}
    (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p) (hc_odd : c % 2 = 1) (hc_pos : 1 ≤ c) (hε : 0 < ε) :
    let η := etaOfPEps p ε
    (∀ x ∈ STubeSet p c ε, X0Korec p c ε ≤ x → x % 2 = 1 →
      ∀ t ≤ kEta η x,
        (x : ℝ) ^ (1 - ε) * ((p : ℝ) / 4) ^ t ≤ ((syrOddStepP p c)^[t] x : ℝ) ∧
        ((syrOddStepP p c)^[t] x : ℝ) ≤ (x : ℝ) ^ (1 + ε) * ((p : ℝ) / 4) ^ t) ∧
    (∀ M : ℕ, dyadicShellDensity (STubeSet p c ε)ᶜ M ≤
      (4 + 16 / η ^ 2 + (8 / η ^ 2) * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24))) ∧
    Summable (fun x : ℕ => if x ∈ (STubeSet p c ε)ᶜ then (x : ℝ)⁻¹ else 0) ∧
    (∑' x : ℕ, if x ∈ (STubeSet p c ε)ᶜ then (x : ℝ)⁻¹ else 0) ≤
      192 / η ^ 2 + 768 / η ^ 4 + 18432 / η ^ 6 ∧
    (∀ N : ℕ, 2 ≤ N → logDensityAt (STubeSet p c ε)ᶜ N ≤
      (192 / η ^ 2 + 768 / η ^ 4 + 18432 / η ^ 6) / Real.log ((N + 1 : ℕ) : ℝ)) ∧
    (∀ σ : ℝ, 0 ≤ σ → σ < 1 →
      Tendsto (fun N : ℕ => dirichletDensityAt (STubeSet p c ε) σ N) atTop (nhds 1)) := by
  intro η
  obtain ⟨hη0, hη1, hη_eps⟩ := etaOfPEps_spec hp3 hε
  have hshell : ∀ M : ℕ, dyadicShellDensity (STubeSet p c ε)ᶜ M ≤
      (4 + 16 / η ^ 2 + (8 / η ^ 2) * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24)) :=
    fun M => tube_shell_density_bound hp_odd hp3 hc_odd hc_pos hε hη0 hη1 hη_eps rfl
  have htr := dirichlet_and_reciprocal_sum_of_dyadic_shell_decay
    (C0 := 4 + 16 / η ^ 2) (C1 := 8 / η ^ 2) (δ := η ^ 2 / 24)
    (by positivity) (by positivity) (by positivity) (by nlinarith) hshell
  have hCh : (4 + 16 / η ^ 2) * (2 / (η ^ 2 / 24)) + (8 / η ^ 2) * (2 / (η ^ 2 / 24)) ^ 2 =
      192 / η ^ 2 + 768 / η ^ 4 + 18432 / η ^ 6 := by
    have hne : η ≠ 0 := hη0.ne'
    field_simp [hne]; ring
  rw [hCh] at htr
  exact ⟨fun x hx hX hodd t ht => hx hX hodd t ht, hshell, by convert htr.1,
    by convert htr.2.1, htr.2.2.1,
    fun σ hσ0 hσ1 => by simpa [compl_compl] using htr.2.2.2 σ hσ0 hσ1⟩

end PostTaoBridge.OddCTrajectoryTubeAndTerrasTube

/- APAF Bioinformatics | OddCTrajectoryTubeAndTerrasTube.lean | Approved | 2026-12-28 -/
