/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PostTaoBridge.OddCBSplineFourierFejerBase
import PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore
import PostTaoBridge.OddCUnconditionalOneStepRecursionCore

/-!
# B-Spline Shell Weights, 4-Plateau Cover, & `A`-Scaled Chernoff Tails

Foundation for arbitrary-`A` B-spline-smoothed first-passage stabilisation (zero `MeasureTheory`
in exported statements, zero `maxHeartbeats`, zero `sorry`, zero `native_decide`):
1. `trapezoidBSpline_ge_half_of_mid` (`≥ 1/2` on `[Δ/4, 3Δ/4]` via `bsplineKernel` symmetry).
2. `bsplineShellWeight`, `bsplineShellPMF`, `pWinBSplineC`, Euler-Maclaurin normalisation
   `bsplineShellWeight_approx`, 4-plateau cover `pWinC_le_six_bspline`, and
   `pWinBSplineC_le_four_pWinC`.
3. `A`-scaled parameters (`tD_jump_A`, `tD0_A`, `tDelta_S_A`, `tDelta_1_A`, `L0_A`, `X0_stab_cA`),
   `CoarseTupleGoodA`, `FineTupleGoodA`, `TrajTupleGoodA`, and `O_A((log x)^(-A))` bounds:
   `fineTupleTail_sum_le_A`, `bsplineShell_bad_traj_le_A`, `passDistC_bspline_none_le_A`.

Attribution: Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`), Idris Ali
Shaik (`SSRN 7290240`, `aiXiv:2610.02411`), Lech Mazur (`aiXiv:2609.01706`), Jaan Allikvere
(`doi:10.5281/zenodo.21499244`), Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`),
Terence Tao (`arXiv:1909.03562`). Posture: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCBSplineScaledChernoffAndCoverBase

open scoped BigOperators
open Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCFirstPassageShellBadTailCore
open PostTaoBridge.OddCFirstPassageNoneTailCore
open PostTaoBridge.OddCFirstPassageCoarseCouplingCore
open PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore
open PostTaoBridge.OddCUnconditionalOneStepRecursionCore
open PostTaoBridge.OddCBSplineCharFuncBase
open PostTaoBridge.OddCBSplineFourierFejerBase

noncomputable section

/-! ## 1. B-Spline Symmetry & Mid-Plateau Lower Bound -/

private lemma bk_int (k : ℕ) (a b : ℝ) : IntervalIntegrable (bsplineKernel k) MeasureTheory.volume a b := by
  obtain ⟨hbd, _, hm⟩ := renInv_bsplineKernel_props k
  exact (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simp [abs_of_nonneg (hbd x).1]; exact (hbd x).2)

private lemma bk_symm : ∀ (k : ℕ) (x : ℝ), bsplineKernel k ((k : ℝ) - x) = bsplineKernel k x
  | 0, _ => rfl
  | 1, x => by
    unfold bsplineKernel; push_cast
    by_cases h : 0 ≤ x ∧ x ≤ 1
    · rw [ite_eq_left ⟨by linarith [h.2], by linarith [h.1]⟩, ite_eq_left h]
    · rw [ite_eq_right (fun ⟨h1, h2⟩ => h ⟨by linarith, by linarith⟩), ite_eq_right h]
  | k + 2, x => by
    change ∫ t in (0 : ℝ)..1, bsplineKernel (k + 1) (((k + 2 : ℕ) : ℝ) - x - t) = ∫ t in (0 : ℝ)..1, bsplineKernel (k + 1) (x - t)
    calc _ = ∫ t in (0 : ℝ)..1, bsplineKernel (k + 1) (x - (1 - t)) := intervalIntegral.integral_congr fun t _ => by
            have := bk_symm (k + 1) (x - (1 - t))
            rwa [show ((k + 1 : ℕ) : ℝ) - (x - (1 - t)) = ((k + 2 : ℕ) : ℝ) - x - t by push_cast; ring] at this
      _ = ∫ u in (0 : ℝ)..1, bsplineKernel (k + 1) (x - u) := by
          have h := intervalIntegral.integral_comp_sub_left (fun u => bsplineKernel (k + 1) (x - u)) (1 : ℝ) (a := 0) (b := 1)
          rw [sub_zero, sub_self] at h; rw [h, intervalIntegral.integral_symm]

theorem trapezoidBSpline_ge_half_of_mid {k : ℕ} (hk : 1 ≤ k) {Δ x : ℝ} (hΔ : 0 < Δ)
    (hlo : Δ / 4 ≤ x) (hhi : x ≤ 3 * Δ / 4) : (1 / 2 : ℝ) ≤ trapezoidBSpline k Δ x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hrep : trapezoidBSpline k Δ x =
      ∫ s in (4 * (k : ℝ) * (x - 3 * Δ / 4) / Δ + (k : ℝ) / 2)..(4 * (k : ℝ) * (x - Δ / 4) / Δ + (k : ℝ) / 2), bsplineKernel k s := by
    set c : ℝ := -(4 * (k : ℝ) / Δ); have hc_ne : c ≠ 0 := neg_ne_zero.mpr (by positivity)
    set d : ℝ := 4 * (k : ℝ) * x / Δ + (k : ℝ) / 2; unfold trapezoidBSpline
    simp_rw [show ∀ t : ℝ, bsplineMollifier k Δ (x - t) = (-c) * bsplineKernel k (c * t + d) from fun t => by
      unfold bsplineMollifier; rw [show -c = 4 * (k : ℝ) / Δ by dsimp [c]; ring]; congr 2; dsimp [c, d]; field_simp [hΔ.ne']; ring]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_add (bsplineKernel k) hc_ne d,
      smul_eq_mul, ← mul_assoc, show (-c) * c⁻¹ = -1 by field_simp [hc_ne], neg_one_mul, ← intervalIntegral.integral_symm]
    congr 1 <;> (dsimp [c, d]; field_simp [hΔ.ne']; ring)
  have hhalf : (∫ s in (0 : ℝ)..((k : ℝ) / 2), bsplineKernel k s) = 1 / 2 ∧ (∫ s in ((k : ℝ) / 2)..(k : ℝ), bsplineKernel k s) = 1 / 2 := by
    have hs := intervalIntegral.integral_comp_sub_left (bsplineKernel k) (k : ℝ) (a := 0) (b := (k : ℝ) / 2)
    rw [sub_zero, show (k : ℝ) - (k : ℝ) / 2 = (k : ℝ) / 2 by ring] at hs
    have heq : (∫ s in ((k : ℝ) / 2)..(k : ℝ), bsplineKernel k s) = ∫ s in (0 : ℝ)..((k : ℝ) / 2), bsplineKernel k s := by
      rw [← hs]; exact intervalIntegral.integral_congr fun s _ => bk_symm k s
    have hadd := intervalIntegral.integral_add_adjacent_intervals (bk_int k 0 ((k : ℝ) / 2)) (bk_int k ((k : ℝ) / 2) (k : ℝ))
    have hone := bsplineKernel_integral_eq_one hk
    exact ⟨by linarith, by linarith⟩
  rw [hrep]
  set a := 4 * (k : ℝ) * (x - 3 * Δ / 4) / Δ + (k : ℝ) / 2; set b := 4 * (k : ℝ) * (x - Δ / 4) / Δ + (k : ℝ) / 2
  have ha_le : a ≤ (k : ℝ) / 2 := by dsimp [a]; linarith [div_nonpos_of_nonpos_of_nonneg (show 4 * (k : ℝ) * (x - 3 * Δ / 4) ≤ 0 by nlinarith) hΔ.le]
  have hb_ge : (k : ℝ) / 2 ≤ b := by dsimp [b]; linarith [div_nonneg (show 0 ≤ 4 * (k : ℝ) * (x - Δ / 4) by nlinarith) hΔ.le]
  have hlen : b - a = 2 * (k : ℝ) := by dsimp [a, b]; field_simp [hΔ.ne']; ring
  have hmono : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → (∫ s in u..v, bsplineKernel k s) ≤ ∫ s in a..b, bsplineKernel k s := fun u v hau huv hvb => by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (bk_int k a u) (bk_int k u b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (bk_int k u v) (bk_int k v b)
    have h3 : 0 ≤ ∫ s in a..u, bsplineKernel k s := intervalIntegral.integral_nonneg hau fun s _ => ((renInv_bsplineKernel_props k).1 s).1
    have h4 : 0 ≤ ∫ s in v..b, bsplineKernel k s := intervalIntegral.integral_nonneg hvb fun s _ => ((renInv_bsplineKernel_props k).1 s).1
    linarith
  by_cases ha0 : a ≤ 0
  · linarith [hmono 0 ((k : ℝ) / 2) ha0 (by linarith) hb_ge, hhalf.1]
  · linarith [hmono ((k : ℝ) / 2) (k : ℝ) ha_le (by linarith) (by linarith), hhalf.2]

/-! ## 2. B-Spline Odd-Shell Weights, Normalisation, & 4-Plateau Cover -/

/-- Base-2 logarithm helper. -/
def log2R (x : ℝ) : ℝ := Real.log x / Real.log 2
/-- Unnormalised B-spline odd-shell weight on `oddShell Y α`. -/
def bsplineShellWeight (k : ℕ) (Y α : ℝ) : ℝ :=
  ∑ n ∈ oddShell Y α, trapezoidBSpline k ((α - 1) * log2R Y) (log2R ((n : ℝ) / Y)) / (n : ℝ)
/-- B-spline-weighted PMF on `oddShell Y α`. -/
def bsplineShellPMF (k : ℕ) (Y α : ℝ) (n : ℕ) : ℝ :=
  if n ∈ oddShell Y α then trapezoidBSpline k ((α - 1) * log2R Y) (log2R ((n : ℝ) / Y)) / (n : ℝ) / bsplineShellWeight k Y α else 0
open Classical in
/-- B-spline-weighted bad-orbit probability on `oddShell Y α_stab`. -/
def pWinBSplineC (k c N0 : ℕ) (Y : ℝ) : ℝ :=
  ∑ n ∈ (oddShell Y α_stab).filter (fun n => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n), bsplineShellPMF k Y α_stab n
/-- Four-plateau cover scale `y ^ ((199 + j) / 200)` (`j ∈ {0, 1, 2, 3}`). -/
def coverScale (y : ℝ) (j : ℕ) : ℝ := y ^ (((199 + j : ℕ) : ℝ) / 200)

private lemma shell_gap_of_2_100 {Y : ℝ} (hY : (2 : ℝ) ^ (100 : ℝ) ≤ Y) :
    16 ≤ Y ∧ 50 ≤ Real.log Y ∧ ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α_stab⌉₊ := by
  have hY16 : 16 ≤ Y := ((by norm_num : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ)).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))).trans hY
  have hYp : 0 < Y := by linarith
  have hlog : 50 ≤ Real.log Y := by have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) 100) hY; rw [Real.log_rpow (by norm_num)] at h1; linarith [Real.log_two_gt_d9]
  have hYa : 2 * Y ≤ Y ^ α_stab := by
    rw [show α_stab = 1 + 1 / 50 by norm_num [α_stab], Real.rpow_add hYp, Real.rpow_one]
    have h2 : (2 : ℝ) ≤ Y ^ ((1 : ℝ) / 50) :=
      ((by rw [← Real.rpow_mul (by norm_num)]; norm_num : (2 : ℝ) ^ (2 : ℝ) = ((2 : ℝ) ^ (100 : ℝ)) ^ ((1 : ℝ) / 50)).symm ▸
        (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ))).trans (Real.rpow_le_rpow (by positivity) hY (by norm_num))
    nlinarith
  exact ⟨hY16, hlog, by exact_mod_cast (by linarith [Nat.ceil_lt_add_one hYp.le, Nat.le_ceil (Y ^ α_stab)] : (⌈Y⌉₊ : ℝ) + 4 ≤ (⌈Y ^ α_stab⌉₊ : ℝ))⟩

private lemma bspline_delta_pos {Y α : ℝ} (hY : 1 < Y) (hα : 1 < α) : 0 < (α - 1) * log2R Y :=
  mul_pos (by linarith) (div_pos (Real.log_pos hY) (Real.log_pos (by norm_num)))

theorem bsplineShellWeight_le_oddShellWeight {k : ℕ} (hk : 1 ≤ k) {Y α : ℝ} (hY : 1 < Y) (hα : 1 < α) :
    bsplineShellWeight k Y α ≤ oddShellWeight Y α :=
  Finset.sum_le_sum fun _ _ => by
    rw [div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_right (trapezoidBSpline_mem_Icc hk (bspline_delta_pos hY hα) _).2 (by positivity)).trans_eq (one_mul _)

theorem bsplineShellWeight_nonneg {k : ℕ} (hk : 1 ≤ k) {Y α : ℝ} (hY : 1 < Y) (hα : 1 < α) : 0 ≤ bsplineShellWeight k Y α :=
  Finset.sum_nonneg fun _ _ => div_nonneg (trapezoidBSpline_mem_Icc hk (bspline_delta_pos hY hα) _).1 (by positivity)

theorem bsplineShellPMF_nonneg {k : ℕ} (hk : 1 ≤ k) {Y α : ℝ} (hY : 1 < Y) (hα : 1 < α) (n : ℕ) : 0 ≤ bsplineShellPMF k Y α n := by
  unfold bsplineShellPMF; split_ifs
  · exact div_nonneg (div_nonneg (trapezoidBSpline_mem_Icc hk (bspline_delta_pos hY hα) _).1 (by positivity)) (bsplineShellWeight_nonneg hk hY hα)
  · exact le_rfl

theorem pWinBSplineC_eq_passDistC_none (k c N0 : ℕ) (Y : ℝ) :
    pWinBSplineC k c N0 Y = passDistC c N0 (bsplineShellPMF k Y α_stab) (oddShell Y α_stab) none := by
  classical
  unfold pWinBSplineC passDistC; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => ?_
  have hiff : (∀ t : ℕ, N0 < (syrOddStepC c)^[t] n) ↔ passOptC c N0 n = none := by
    rw [passOptC_eq_none_iff]; exact ⟨fun h ⟨t, ht⟩ => (not_le_of_gt (h t)) ht, fun h t => by by_contra hle; exact h ⟨t, not_lt.mp hle⟩⟩
  by_cases hb : ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n <;> [simp [hb, hiff.mp hb]; simp [hb, show passOptC c N0 n ≠ none from fun hn => hb (hiff.mpr hn)]]

/-- Exact Euler-Maclaurin normalisation of `bsplineShellWeight k Y α_stab`. -/
theorem bsplineShellWeight_approx {k : ℕ} (hk : 1 ≤ k) {Y : ℝ} (hY : (2 : ℝ) ^ (200 : ℝ) ≤ Y) :
    |bsplineShellWeight k Y α_stab - ((α_stab - 1) * Real.log Y) / 4| ≤ (32 * (k : ℝ) + 4) / Y := by
  have hY100 : (2 : ℝ) ^ (100 : ℝ) ≤ Y := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans hY
  obtain ⟨hY16, _, hgap⟩ := shell_gap_of_2_100 hY100
  have hYp : 0 < Y := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num); have hl2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogY : 100 ≤ Real.log Y := by have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) 200) hY; rw [Real.log_rpow (by norm_num)] at h1; linarith [Real.log_two_gt_d9]
  set Δ := (α_stab - 1) * log2R Y; set g := trapezoidBSpline k Δ; set F : ℝ → ℝ := fun t => g (log2R (t / Y)) / t
  have hΔ1 : 1 ≤ Δ := by have : 100 ≤ Real.log Y / Real.log 2 := (le_div_iff₀ hl2).mpr (by nlinarith [Real.log_two_lt_d9]); dsimp [Δ, log2R]; norm_num [α_stab]; linarith
  have hΔp : 0 < Δ := by linarith
  have hYa : Y ≤ Y ^ α_stab := (Real.rpow_one Y).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab]))
  have hg_cont : Continuous g := continuous_trapezoidBSpline hk hΔp
  have hF_int : ∀ u v : ℝ, 0 < u → u ≤ v → IntervalIntegrable F MeasureTheory.volume u v := fun u v hu huv =>
    (ContinuousOn.div (hg_cont.comp_continuousOn ((ContinuousOn.log (continuousOn_id.div_const Y) fun t ht =>
        div_ne_zero (by change t ≠ 0; linarith [(Set.mem_Icc.mp ht).1]) hYp.ne').div_const (Real.log 2)))
      continuousOn_id fun t ht => by change t ≠ 0; linarith [(Set.mem_Icc.mp ht).1]).intervalIntegrable_of_Icc huv
  have hI_exact : (1 / 2 : ℝ) * (∫ t in Y..(Y ^ α_stab), F t) = ((α_stab - 1) * Real.log Y) / 4 := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (f := fun s => log2R (s / Y)) (f' := fun t => (t * Real.log 2)⁻¹)
      (g := g) (a := Y) (b := Y ^ α_stab)
      (fun t ht => by rw [Set.uIcc_of_le hYa] at ht; have htp : 0 < t := by linarith [ht.1]
                      exact (((hasDerivAt_id t).div_const Y).log (div_ne_zero htp.ne' hYp.ne')).div_const (Real.log 2)
                        |>.congr_deriv (by change (1 / Y / (t / Y)) / Real.log 2 = (t * Real.log 2)⁻¹; field_simp [htp.ne', hYp.ne', hl2.ne']))
      (ContinuousOn.inv₀ (continuousOn_id.mul continuousOn_const) fun t ht => by rw [Set.uIcc_of_le hYa] at ht; exact mul_ne_zero (by linarith [ht.1]) hl2.ne')
      hg_cont.continuousOn
    rw [show log2R (Y / Y) = 0 by simp [log2R, div_self hYp.ne'],
        show log2R (Y ^ α_stab / Y) = Δ by dsimp [Δ, log2R]; rw [Real.log_div (Real.rpow_pos_of_pos hYp _).ne' hYp.ne', Real.log_rpow hYp]; ring,
        trapezoidBSpline_integral_eq hk hΔp] at hcomp
    have heq : (1 / Real.log 2) * (∫ t in Y..(Y ^ α_stab), F t) = Δ / 2 := by
      rw [← intervalIntegral.integral_const_mul]; exact (intervalIntegral.integral_congr fun t _ => by dsimp [F]; field_simp [hl2.ne']).trans hcomp
    have h2 : ∫ t in Y..(Y ^ α_stab), F t = Real.log 2 * (Δ / 2) := by field_simp [hl2.ne'] at heq ⊢; linarith
    rw [h2]; dsimp [Δ, log2R]; field_simp [hl2.ne']; ring
  set a := ⌈Y⌉₊; set b := ⌈Y ^ α_stab⌉₊
  set n₀ : ℕ := if a % 2 = 1 then a else a + 1; set n₁ : ℕ := if b % 2 = 1 then b else b + 1
  set K : ℕ := (n₁ - n₀) / 2
  have hn₀_le_n₁ : n₀ ≤ n₁ := by dsimp [n₀, n₁]; split_ifs <;> omega
  have hlen : n₀ + 2 * K = n₁ := by dsimp [n₀, n₁, K]; split_ifs <;> omega
  have hn₀_ge : Y ≤ (n₀ : ℝ) := (Nat.le_ceil Y).trans (by exact_mod_cast (by dsimp [n₀]; split_ifs <;> omega : a ≤ n₀))
  have hn₀_lt : (n₀ : ℝ) ≤ Y + 2 := by linarith [Nat.ceil_lt_add_one hYp.le, (by exact_mod_cast (by dsimp [n₀]; split_ifs <;> omega : n₀ ≤ a + 1) : (n₀ : ℝ) ≤ (a : ℝ) + 1)]
  have hn₁_ge : Y ^ α_stab ≤ (n₁ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [n₁]; split_ifs <;> omega : b ≤ n₁))
  have hn₁_lt : (n₁ : ℝ) ≤ Y ^ α_stab + 2 := by linarith [Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hYp α_stab).le, (by exact_mod_cast (by dsimp [n₁]; split_ifs <;> omega : n₁ ≤ b + 1) : (n₁ : ℝ) ≤ (b : ℝ) + 1)]
  have hshell_eq : bsplineShellWeight k Y α_stab = ∑ j ∈ Finset.range K, F ((n₀ + 2 * j : ℕ) : ℝ) :=
    Finset.sum_bij (fun n _ => (n - n₀) / 2)
      (fun n hn => Finset.mem_range.mpr (by have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1; have ho := (Finset.mem_filter.mp hn).2; dsimp [n₀, n₁, K] at *; split_ifs at * <;> omega))
      (fun x hx y hy h => by have hxo := (Finset.mem_filter.mp hx).2; have hyo := (Finset.mem_filter.mp hy).2; have hxi := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1; have hyi := Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1; dsimp [n₀] at *; split_ifs at * <;> omega)
      (fun j hj => ⟨n₀ + 2 * j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp [n₀]; split_ifs <;> omega, by have := Finset.mem_range.mp hj; dsimp [n₀, n₁, K] at *; split_ifs at * <;> omega⟩, by dsimp [n₀]; split_ifs <;> omega⟩, by omega⟩)
      (fun n hn => by have ho := (Finset.mem_filter.mp hn).2; have hl := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1; rw [show n₀ + 2 * ((n - n₀) / 2) = n by dsimp [n₀] at *; split_ifs at * <;> omega])
  have hsplit : ∀ m : ℕ, (∫ t in (n₀ : ℝ)..((n₀ + 2 * m : ℕ) : ℝ), F t) = ∑ j ∈ Finset.range m, ∫ t in ((n₀ + 2 * j : ℕ) : ℝ)..((n₀ + 2 * j + 2 : ℕ) : ℝ), F t := fun m => by
    induction m with | zero => simp | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, show n₀ + 2 * (m + 1) = n₀ + 2 * m + 2 by omega]
      exact (intervalIntegral.integral_add_adjacent_intervals (hF_int _ _ (by linarith) (by push_cast; linarith)) (hF_int _ _ (by push_cast; linarith) (by push_cast; linarith))).symm
  have hcell : ∀ j ∈ Finset.range K, |F ((n₀ + 2 * j : ℕ) : ℝ) - (1 / 2 : ℝ) * (∫ t in ((n₀ + 2 * j : ℕ) : ℝ)..((n₀ + 2 * j + 2 : ℕ) : ℝ), F t)| ≤
      (32 * (k : ℝ) + 2) * ((1 : ℝ) / ((n₀ + 2 * j : ℕ) : ℝ) - 1 / ((n₀ + 2 * j + 2 : ℕ) : ℝ)) := fun j _ => by
    set u : ℝ := ((n₀ + 2 * j : ℕ) : ℝ); have hu_ge : Y ≤ u := by dsimp [u]; push_cast; linarith
    have hup : 0 < u := by linarith
    have hpt : ∀ t ∈ Set.Icc u (u + 2), |F u - F t| ≤ (32 * (k : ℝ) + 2) / u ^ 2 := fun t ht => by
      have htp : 0 < t := by linarith [ht.1]
      have hlb : |log2R (u / Y) - log2R (t / Y)| ≤ 4 / u := by
        rw [abs_sub_comm, show log2R (t / Y) - log2R (u / Y) = Real.log (t / u) / Real.log 2 by
            dsimp [log2R]; rw [← sub_div, ← Real.log_div (div_pos htp hYp).ne' (div_pos hup hYp).ne']; congr 2; field_simp [hYp.ne'],
          abs_of_nonneg (div_nonneg (Real.log_nonneg ((one_le_div hup).mpr ht.1)) hl2.le)]
        exact (div_le_div₀ (by linarith [(one_le_div hup).mpr ht.1]) (Real.log_le_sub_one_of_pos (div_pos htp hup)) (by norm_num) hl2_gt.le).trans
          (by rw [show (t / u - 1) / (1 / 2) = 2 * (t - u) / u by field_simp [hup.ne']]; exact div_le_div_of_nonneg_right (by linarith [ht.2]) hup.le)
      have hlip := (trapezoidBSpline_lipschitz hk hΔp _ _).trans (mul_le_mul_of_nonneg_left hlb (by positivity))
      have hgb := trapezoidBSpline_mem_Icc hk hΔp (log2R (t / Y))
      have ht1 : |(g (log2R (u / Y)) - g (log2R (t / Y))) / u| ≤ 32 * (k : ℝ) / u ^ 2 := by
        rw [abs_div, abs_of_pos hup]
        exact (div_le_div_of_nonneg_right hlip hup.le).trans (by rw [show 8 * (k : ℝ) / Δ * (4 / u) / u = 32 * (k : ℝ) / (Δ * u ^ 2) by ring]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
      have ht2 : |g (log2R (t / Y)) * (1 / u - 1 / t)| ≤ 2 / u ^ 2 := by
        rw [abs_mul, abs_of_nonneg hgb.1, show (1 / u - 1 / t : ℝ) = (t - u) / (u * t) by field_simp [hup.ne', htp.ne'],
          abs_of_nonneg (div_nonneg (by linarith [ht.1]) (by positivity))]
        have hfrac : (t - u) / (u * t) ≤ 2 / u ^ 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [ht.1, ht.2]
        exact (mul_le_mul hgb.2 hfrac (div_nonneg (by linarith [ht.1]) (mul_nonneg hup.le htp.le)) (by norm_num)).trans_eq (one_mul _)
      rw [show F u - F t = (g (log2R (u / Y)) - g (log2R (t / Y))) / u + g (log2R (t / Y)) * (1 / u - 1 / t) by dsimp [F]; field_simp [hup.ne', htp.ne']; ring]
      exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    have hi : |(∫ t in u..(u + 2), (F u - F t))| ≤ 2 * ((32 * (k : ℝ) + 2) / u ^ 2) :=
      ((intervalIntegral.abs_integral_le_integral_abs (by linarith : u ≤ u + 2)).trans
        (intervalIntegral.integral_mono_on (by linarith) ((intervalIntegrable_const.sub (hF_int _ _ hup (by linarith))).abs) intervalIntegrable_const hpt)).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
    have htele : 1 / u ^ 2 ≤ (1 : ℝ) / u - 1 / (u + 2) := by
      rw [div_sub_div _ _ hup.ne' (by linarith), show 1 * (u + 2) - u * 1 = 2 by ring, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    rw [show ((n₀ + 2 * j + 2 : ℕ) : ℝ) = u + 2 by dsimp [u]; push_cast; ring,
      show F u - (1 / 2 : ℝ) * (∫ t in u..(u + 2), F t) = (1 / 2 : ℝ) * (∫ t in u..(u + 2), (F u - F t)) by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hF_int _ _ hup (by linarith)), intervalIntegral.integral_const, smul_eq_mul]; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_mul_of_nonneg_left hi (by norm_num)).trans (by rw [show (1 / 2 : ℝ) * (2 * ((32 * (k : ℝ) + 2) / u ^ 2)) = (32 * (k : ℝ) + 2) * (1 / u ^ 2) by ring]; exact mul_le_mul_of_nonneg_left htele (by positivity))
  have hsum_err : |bsplineShellWeight k Y α_stab - (1 / 2 : ℝ) * (∫ t in (n₀ : ℝ)..(n₁ : ℝ), F t)| ≤ (32 * (k : ℝ) + 2) / Y := by
    have hn1_r : ((n₀ + 2 * K : ℕ) : ℝ) = (n₁ : ℝ) := by exact_mod_cast hlen
    have ht : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((1 : ℝ) / ((n₀ + 2 * j : ℕ) : ℝ) - 1 / ((n₀ + 2 * j + 2 : ℕ) : ℝ)) = 1 / (n₀ : ℝ) - 1 / ((n₀ + 2 * m : ℕ) : ℝ) :=
      fun m => by induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih, show n₀ + 2 * (m + 1) = n₀ + 2 * m + 2 by omega]; ring
    rw [hshell_eq, ← hn1_r, hsplit K, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)).trans ?_
    rw [← Finset.mul_sum, ht K, hn1_r]
    exact (mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans (one_div_le_one_div_of_le hYp hn₀_ge)) (by positivity)).trans_eq (by ring)
  have hend_err : |(1 / 2 : ℝ) * (∫ t in (n₀ : ℝ)..(n₁ : ℝ), F t) - (1 / 2 : ℝ) * (∫ t in Y..(Y ^ α_stab), F t)| ≤ 2 / Y := by
    have hbd_e : ∀ p q : ℝ, Y ≤ p → p ≤ q → q ≤ p + 2 → 0 ≤ (∫ t in p..q, F t) ∧ (∫ t in p..q, F t) ≤ 2 / Y := fun p q hYp' hpq hqp =>
      ⟨intervalIntegral.integral_nonneg hpq fun t ht => div_nonneg (trapezoidBSpline_mem_Icc hk hΔp _).1 (by linarith [ht.1]),
        (intervalIntegral.integral_mono_on hpq (hF_int p q (by linarith) hpq) intervalIntegrable_const fun t ht =>
          (div_le_div_of_nonneg_right (trapezoidBSpline_mem_Icc hk hΔp _).2 (by linarith [ht.1])).trans (one_div_le_one_div_of_le hYp (by linarith [ht.1]))).trans
          (by rw [intervalIntegral.integral_const, smul_eq_mul, one_div, show 2 / Y = 2 * Y⁻¹ by ring]
              exact mul_le_mul_of_nonneg_right (by linarith : q - p ≤ 2) (inv_nonneg.mpr hYp.le))⟩
    have hn0_Y1 : (n₀ : ℝ) ≤ Y ^ α_stab := by
      have h2Y : 2 * Y ≤ Y ^ α_stab := by
        rw [show α_stab = 1 + 1 / 50 by norm_num [α_stab], Real.rpow_add hYp, Real.rpow_one]
        have h2 : (2 : ℝ) ≤ Y ^ ((1 : ℝ) / 50) :=
          ((by rw [← Real.rpow_mul (by norm_num)]; norm_num : (2 : ℝ) ^ (2 : ℝ) = ((2 : ℝ) ^ (100 : ℝ)) ^ ((1 : ℝ) / 50)).symm ▸
            (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ))).trans (Real.rpow_le_rpow (by positivity) hY100 (by norm_num))
        nlinarith
      linarith [hn₀_lt, h2Y, (by linarith : (2 : ℝ) ≤ Y)]
    have hdiff : (∫ t in (n₀ : ℝ)..(n₁ : ℝ), F t) - (∫ t in Y..(Y ^ α_stab), F t) = (∫ t in (Y ^ α_stab)..(n₁ : ℝ), F t) - (∫ t in Y..(n₀ : ℝ), F t) := by
      linarith [intervalIntegral.integral_add_adjacent_intervals (hF_int Y (n₀ : ℝ) hYp hn₀_ge) (hF_int (n₀ : ℝ) (Y ^ α_stab) (by linarith) hn0_Y1),
        intervalIntegral.integral_add_adjacent_intervals (hF_int (n₀ : ℝ) (Y ^ α_stab) (by linarith) hn0_Y1) (hF_int (Y ^ α_stab) (n₁ : ℝ) (by linarith) hn₁_ge),
        intervalIntegral.integral_add_adjacent_intervals (hF_int Y (n₀ : ℝ) hYp hn₀_ge) (hF_int (n₀ : ℝ) (n₁ : ℝ) (by linarith) (by exact_mod_cast hn₀_le_n₁))]
    have hbl := hbd_e Y (n₀ : ℝ) le_rfl hn₀_ge hn₀_lt; have hbr := hbd_e (Y ^ α_stab) (n₁ : ℝ) hYa hn₁_ge hn₁_lt
    rw [← mul_sub, hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num)).trans (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hYp.le])
  rw [← hI_exact]
  exact (abs_sub_le _ ((1 / 2 : ℝ) * (∫ t in (n₀ : ℝ)..(n₁ : ℝ), F t)) _).trans ((add_le_add hsum_err hend_err).trans_eq (by ring))

theorem bsplineShellWeight_ge_quarter_oddShellWeight {k : ℕ} (hk : 1 ≤ k) {Y : ℝ} (hY : (2 : ℝ) ^ (200 : ℝ) ≤ Y) (hkY : (k : ℝ) ≤ Y / 1000) :
    (1 / 4 : ℝ) * oddShellWeight Y α_stab ≤ bsplineShellWeight k Y α_stab := by
  have ⟨hY16, _, hgap⟩ := shell_gap_of_2_100 ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans hY)
  have hlogY : 138 ≤ Real.log Y := by have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) 200) hY; rw [Real.log_rpow (by norm_num)] at h1; linarith [Real.log_two_gt_d9]
  have hb := (abs_le.mp (bsplineShellWeight_approx hk hY)).1
  have ho := (oddShellWeight_bounds (α := α_stab) (by linarith) (by norm_num [α_stab]) hgap).2
  have herr : (32 * (k : ℝ) + 4) / Y ≤ 1 / 16 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h4Y : 4 / Y ≤ 1 / 16 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [show α_stab - 1 = 1 / 50 by norm_num [α_stab]] at hb ho; linarith

private lemma cover_pick_j {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r < 51 / 50) :
    ∃ j ∈ Finset.range 4, (201 / 200 : ℝ) * (((199 + j : ℕ) : ℝ) / 200) ≤ r ∧ r ≤ (203 / 200 : ℝ) * (((199 + j : ℕ) : ℝ) / 200) := by
  by_cases h0 : r ≤ 40397 / 40000; · exact ⟨0, Finset.mem_range.mpr (by omega), by norm_num; linarith, by norm_num; linarith⟩
  · by_cases h1 : r ≤ 40600 / 40000; · exact ⟨1, Finset.mem_range.mpr (by omega), by norm_num; linarith, by norm_num; linarith⟩
    · exact ⟨2, Finset.mem_range.mpr (by omega), by norm_num; linarith, by norm_num; linarith⟩

private lemma oddShellPMF_le_six_bspline_sum {k : ℕ} (hk : 1 ≤ k) {y : ℝ}
    (hy_pos : 0 < y) (hlogy_pos : 0 < Real.log y) (hl2_pos : 0 < Real.log 2)
    (hcb : ∀ j ∈ Finset.range 4, (2 : ℝ) ^ (100 : ℝ) ≤ coverScale y j)
    (hw_ratio : ∀ j ∈ Finset.range 4, bsplineShellWeight k (coverScale y j) α_stab ≤ 3 * oddShellWeight y α_stab)
    {n : ℕ} (hns : n ∈ oddShell y α_stab) :
    oddShellPMF y α_stab n ≤ 6 * ∑ j ∈ Finset.range 4, bsplineShellPMF k (coverScale y j) α_stab n := by
  have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hns).1
  have hn_lo : y ≤ (n : ℝ) := (Nat.le_ceil y).trans (by exact_mod_cast hi.1)
  have hn_hi : (n : ℝ) < y ^ α_stab := by by_contra h; push Not at h; exact absurd (Nat.ceil_le.mpr h) (not_le_of_gt hi.2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hy_pos hn_lo
  set r : ℝ := Real.log (n : ℝ) / Real.log y
  have hr1 : 1 ≤ r := (le_div_iff₀ hlogy_pos).mpr (by linarith [Real.log_le_log hy_pos hn_lo])
  have hr2 : r < 51 / 50 := (div_lt_iff₀ hlogy_pos).mpr (by
    have hlt := Real.log_lt_log hn_pos hn_hi; rw [Real.log_rpow hy_pos] at hlt
    have ha : α_stab = 51 / 50 := by norm_num [α_stab]
    rw [ha] at hlt; linarith)
  obtain ⟨j, hj, hβ_lo, hβ_hi⟩ := cover_pick_j hr1 hr2
  set β : ℝ := ((199 + j : ℕ) : ℝ) / 200; set Yj := coverScale y j
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hYj_pos : 0 < Yj := Real.rpow_pos_of_pos hy_pos β
  have hlogYj : Real.log Yj = β * Real.log y := Real.log_rpow hy_pos β
  have hq_pos : 0 < Real.log y / Real.log 2 := div_pos hlogy_pos hl2_pos
  have hΔj : (α_stab - 1) * log2R Yj = (1 / 50 : ℝ) * β * (Real.log y / Real.log 2) := by
    have ha : α_stab - 1 = 1 / 50 := by norm_num [α_stab]
    dsimp [log2R]; rw [hlogYj, ha]; ring
  have hu_eq : log2R ((n : ℝ) / Yj) = (r - β) * (Real.log y / Real.log 2) := by
    dsimp [log2R, r]; rw [Real.log_div hn_pos.ne' hYj_pos.ne', hlogYj]; field_simp [hlogy_pos.ne', hl2_pos.ne']
  have hΔj_pos : 0 < (α_stab - 1) * log2R Yj := by rw [hΔj]; exact mul_pos (mul_pos (by norm_num) hβ_pos) hq_pos
  have hge_half : (1 / 2 : ℝ) ≤ trapezoidBSpline k ((α_stab - 1) * log2R Yj) (log2R ((n : ℝ) / Yj)) :=
    trapezoidBSpline_ge_half_of_mid hk hΔj_pos
      (by rw [hΔj, hu_eq]; have hm := mul_le_mul_of_nonneg_right (show (1 / 50 : ℝ) * β / 4 ≤ r - β by linarith) hq_pos.le; linarith)
      (by rw [hΔj, hu_eq]; have hm := mul_le_mul_of_nonneg_right (show r - β ≤ 3 * ((1 / 50 : ℝ) * β) / 4 by linarith) hq_pos.le; linarith)
  have hn_mem : n ∈ oddShell Yj α_stab := by
    have hlo_n : Yj ≤ (n : ℝ) := by
      rw [← Real.exp_log hYj_pos, ← Real.exp_log hn_pos]; apply Real.exp_le_exp.mpr; rw [hlogYj]
      have h1 : (201 / 200 : ℝ) * β * Real.log y ≤ Real.log (n : ℝ) := (le_div_iff₀ hlogy_pos).mp hβ_lo
      nlinarith [mul_pos hβ_pos hlogy_pos]
    have hhi_n : (n : ℝ) < Yj ^ α_stab := by
      rw [← Real.exp_log hn_pos, ← Real.exp_log (Real.rpow_pos_of_pos hYj_pos α_stab)]; apply Real.exp_lt_exp.mpr
      rw [Real.log_rpow hYj_pos, hlogYj]
      have h1 : Real.log (n : ℝ) ≤ (203 / 200 : ℝ) * β * Real.log y := (div_le_iff₀ hlogy_pos).mp hβ_hi
      have ha : α_stab = 51 / 50 := by norm_num [α_stab]
      rw [ha]; linarith [mul_pos hβ_pos hlogy_pos]
    have hlt_c : n < ⌈Yj ^ α_stab⌉₊ := by by_contra h; push Not at h; linarith [(by exact_mod_cast h : (⌈Yj ^ α_stab⌉₊ : ℝ) ≤ n), Nat.le_ceil (Yj ^ α_stab)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hlo_n, hlt_c⟩, (Finset.mem_filter.mp hns).2⟩
  have hterm_nn : ∀ m : ℕ, 0 ≤ trapezoidBSpline k ((α_stab - 1) * log2R Yj) (log2R ((m : ℝ) / Yj)) / (m : ℝ) :=
    fun m => div_nonneg (trapezoidBSpline_mem_Icc hk hΔj_pos _).1 (Nat.cast_nonneg m)
  have hwj_pos : 0 < bsplineShellWeight k Yj α_stab :=
    lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hn_pos)
      ((div_le_div_of_nonneg_right hge_half hn_pos.le).trans (Finset.single_le_sum (fun m _ => hterm_nn m) hn_mem))
  have hsingle : oddShellPMF y α_stab n ≤ 6 * bsplineShellPMF k Yj α_stab n := by
    have hnum_le : (1 / 2 : ℝ) / (n : ℝ) ≤ trapezoidBSpline k ((α_stab - 1) * log2R Yj) (log2R ((n : ℝ) / Yj)) / (n : ℝ) :=
      div_le_div_of_nonneg_right hge_half hn_pos.le
    have hden_le : bsplineShellWeight k Yj α_stab ≤ 3 * oddShellWeight y α_stab := hw_ratio j hj
    have hdiv := div_le_div₀ (hterm_nn n) hnum_le hwj_pos hden_le
    unfold oddShellPMF bsplineShellPMF; simp only [hns, hn_mem, ↓reduceIte]
    calc (n : ℝ)⁻¹ / oddShellWeight y α_stab = 6 * (((1 / 2 : ℝ) / (n : ℝ)) / (3 * oddShellWeight y α_stab)) := by ring
      _ ≤ 6 * (trapezoidBSpline k ((α_stab - 1) * log2R Yj) (log2R ((n : ℝ) / Yj)) / (n : ℝ) / bsplineShellWeight k Yj α_stab) :=
          mul_le_mul_of_nonneg_left hdiv (by norm_num)
  have hsum_ge := Finset.single_le_sum (f := fun m => bsplineShellPMF k (coverScale y m) α_stab n)
    (fun m hm => bsplineShellPMF_nonneg hk (by linarith [(shell_gap_of_2_100 (hcb m hm)).1]) (by norm_num [α_stab]) n) hj
  exact hsingle.trans (mul_le_mul_of_nonneg_left hsum_ge (by norm_num))

/-- **4-plateau B-spline covering domination** (`C_cov = 6 ≤ 32`, zero `v`-dependent loss). -/
theorem pWinC_le_six_bspline {k c N0 : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : (2 : ℝ) ^ (200 : ℝ) ≤ y) :
    (∀ j ∈ Finset.range 4, y ^ ((99 : ℝ) / 100) ≤ coverScale y j ∧ coverScale y j ≤ y ^ ((101 : ℝ) / 100)) ∧
    pWinC c N0 y ≤ 6 * ∑ j ∈ Finset.range 4, pWinBSplineC k c N0 (coverScale y j) := by
  classical
  have hy1 : 1 ≤ y := (Real.one_le_rpow (by norm_num) (by norm_num : (0 : ℝ) ≤ 200)).trans hy
  have hcb : ∀ j ∈ Finset.range 4, y ^ ((99 : ℝ) / 100) ≤ coverScale y j ∧ coverScale y j ≤ y ^ ((101 : ℝ) / 100) ∧ (2 : ℝ) ^ (100 : ℝ) ≤ coverScale y j := fun j hj => by
    have hjr : (j : ℝ) ≤ 3 := by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj) : j ≤ 3)
    have hlo : y ^ ((99 : ℝ) / 100) ≤ coverScale y j := Real.rpow_le_rpow_of_exponent_le hy1 (by change (99 : ℝ) / 100 ≤ ((199 + j : ℕ) : ℝ) / 200; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
    have hhi : coverScale y j ≤ y ^ ((101 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hy1 (by change ((199 + j : ℕ) : ℝ) / 200 ≤ (101 : ℝ) / 100; push_cast; linarith)
    have h100 : (2 : ℝ) ^ (100 : ℝ) ≤ y ^ ((99 : ℝ) / 100) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (100 : ℝ) ≤ 198)).trans
      ((by rw [← Real.rpow_mul (by norm_num)]; norm_num : (2 : ℝ) ^ (198 : ℝ) = ((2 : ℝ) ^ (200 : ℝ)) ^ ((99 : ℝ) / 100)).le.trans (Real.rpow_le_rpow (by positivity) hy (by norm_num)))
    exact ⟨hlo, hhi, h100.trans hlo⟩
  refine ⟨fun j hj => ⟨(hcb j hj).1, (hcb j hj).2.1⟩, ?_⟩
  obtain ⟨hy16, _, hgap_y⟩ := shell_gap_of_2_100 ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans hy)
  have hy_pos : 0 < y := by linarith
  have hlogy_ge : 100 ≤ Real.log y := by have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) 200) hy; rw [Real.log_rpow (by norm_num)] at h1; linarith [Real.log_two_gt_d9]
  have hlogy_pos : 0 < Real.log y := by linarith
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hwy_ge : Real.log y / 200 - 1 / 16 ≤ oddShellWeight y α_stab := by
    have hb := (oddShellWeight_bounds (α := α_stab) (by linarith) (by norm_num [α_stab]) hgap_y).1
    have h4y : 4 / y ≤ 1 / 16 := (div_le_iff₀ hy_pos).mpr (by linarith)
    rw [show α_stab - 1 = 1 / 50 by norm_num [α_stab]] at hb; linarith
  have hw_ratio : ∀ j ∈ Finset.range 4, bsplineShellWeight k (coverScale y j) α_stab ≤ 3 * oddShellWeight y α_stab := fun j hj => by
    obtain ⟨hYj16, _, hgapj⟩ := shell_gap_of_2_100 (hcb j hj).2.2
    have h1 := bsplineShellWeight_le_oddShellWeight hk (by linarith : 1 < coverScale y j) (by norm_num [α_stab] : 1 < α_stab)
    have h2 := (oddShellWeight_bounds (α := α_stab) (by linarith) (by norm_num [α_stab]) hgapj).2
    have hlogj : Real.log (coverScale y j) ≤ (101 / 100 : ℝ) * Real.log y := by have := Real.log_le_log (by linarith : 0 < coverScale y j) (hcb j hj).2.1; rwa [Real.log_rpow hy_pos] at this
    have h64 : (64 : ℝ) ≤ coverScale y j :=
      ((by norm_num : (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ)).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (6 : ℝ) ≤ 100))).trans (hcb j hj).2.2
    have h4j : 4 / coverScale y j ≤ 1 / 16 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    rw [show α_stab - 1 = 1 / 50 by norm_num [α_stab]] at h2; linarith
  let Bad := (oddShell y α_stab).filter (fun n => ∀ t : ℕ, N0 < (syrOddStepC c)^[t] n)
  calc pWinC c N0 y ≤ ∑ n ∈ Bad, 6 * ∑ j ∈ Finset.range 4, bsplineShellPMF k (coverScale y j) α_stab n :=
        Finset.sum_le_sum fun n hn => oddShellPMF_le_six_bspline_sum hk hy_pos hlogy_pos hl2_pos (fun j hj => (hcb j hj).2.2) hw_ratio (Finset.mem_filter.mp hn).1
    _ = 6 * ∑ j ∈ Finset.range 4, ∑ n ∈ Bad, bsplineShellPMF k (coverScale y j) α_stab n := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 6 * ∑ j ∈ Finset.range 4, pWinBSplineC k c N0 (coverScale y j) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => by
        have hrew : ∑ n ∈ Bad, bsplineShellPMF k (coverScale y j) α_stab n =
            ∑ n ∈ Bad.filter (fun n => n ∈ oddShell (coverScale y j) α_stab), bsplineShellPMF k (coverScale y j) α_stab n := by
          symm; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun n _ => by
            by_cases h : n ∈ oddShell (coverScale y j) α_stab <;> simp [bsplineShellPMF, h]
        rw [hrew]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2⟩)
          fun n _ _ => bsplineShellPMF_nonneg hk (by linarith [(shell_gap_of_2_100 (hcb j hj).2.2).1]) (by norm_num [α_stab]) n) (by norm_num)

theorem bsplineShellPMF_le_four_oddShellPMF {k : ℕ} (hk : 1 ≤ k) {Y : ℝ} (hY : (2 : ℝ) ^ (200 : ℝ) ≤ Y) (hkY : (k : ℝ) ≤ Y / 1000) (n : ℕ) :
    bsplineShellPMF k Y α_stab n ≤ 4 * oddShellPMF Y α_stab n := by
  obtain ⟨hY16, _, hgap⟩ := shell_gap_of_2_100 ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans hY)
  have hΔ := bspline_delta_pos (by linarith : 1 < Y) (by norm_num [α_stab] : 1 < α_stab)
  unfold bsplineShellPMF oddShellPMF; split_ifs with hn
  · have hw := bsplineShellWeight_ge_quarter_oddShellWeight hk hY hkY
    have ho_pos := oddShellWeight_pos (by linarith : 2 ≤ Y) (by omega : ⌈Y⌉₊ + 2 ≤ ⌈Y ^ α_stab⌉₊)
    calc _ ≤ (n : ℝ)⁻¹ / ((1 / 4 : ℝ) * oddShellWeight Y α_stab) := div_le_div₀ (by positivity)
            (by rw [div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_right (trapezoidBSpline_mem_Icc hk hΔ _).2 (by positivity)).trans_eq (one_mul _)) (by positivity) hw
      _ = 4 * ((n : ℝ)⁻¹ / oddShellWeight Y α_stab) := by ring
  · norm_num

theorem pWinBSplineC_le_four_pWinC {k c N0 : ℕ} (hk : 1 ≤ k) {Y : ℝ} (hY : (2 : ℝ) ^ (200 : ℝ) ≤ Y) (hkY : (k : ℝ) ≤ Y / 1000) :
    pWinBSplineC k c N0 Y ≤ 4 * pWinC c N0 Y := by
  unfold pWinBSplineC pWinC; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ => bsplineShellPMF_le_four_oddShellPMF hk hY hkY n

/-! ## 3. `A`-Scaled Parameters & `O_A((log x)^(-A))` Chernoff / Tail Bounds -/

def tD_jump_A (A L : ℕ) : ℕ := (A + 20) * tt_log L
def tD0_A (A L : ℕ) : ℕ := 5 * (2 * A + 26) * tt_log L
def tDelta_S_A (A L : ℕ) : ℕ := (A + 10) * tt_log L * tq_sqrt L
def tDelta_1_A (A L : ℕ) : ℕ := (A + 10) * tt_log L * tq_sqrt L
def CoarseTupleGoodA (A L : ℕ) (l : List ℕ) : Prop :=
  l.length = tk_coarse L ∧ (∀ a ∈ l, 1 ≤ a) ∧ l.sum ≤ tK_sum L ∧ PrefixGood (tD0_A A L) l ∧
  (2 * tk_coarse L ≤ l.sum + tDelta_1_A A L ∧ l.sum ≤ 2 * tk_coarse L + tDelta_1_A A L)
def FineTupleGoodA (A L m' : ℕ) (l : List ℕ) : Prop :=
  l.length = m' ∧ (∀ a ∈ l, 1 ≤ a) ∧ l.sum ≤ tK_sum L ∧ PrefixGood (tD0_A A L) l ∧
  (2 * m' ≤ l.sum + tDelta_S_A A L ∧ l.sum ≤ 2 * m' + tDelta_S_A A L)
def TrajTupleGoodA (A L : ℕ) (l : List ℕ) : Prop :=
  l.sum ≤ tK_sum L ∧ MaxJumpGood (tD_jump_A A L) l ∧
  (2 * tM_max L ≤ l.sum + tDelta_S_A A L ∧ l.sum ≤ 2 * tM_max L + tDelta_S_A A L) ∧
  (∀ t ∈ Finset.Icc 1 (2 * tk_coarse L), (l.take t).sum ≤ 2 * t + 2 * tDelta_1_A A L) ∧
  (∀ t ∈ Finset.Icc (2 * tk_coarse L + 1) (tM_max L),
    CoarseTupleGoodA A L ((l.drop (t - tk_coarse L)).take (tk_coarse L)).reverse ∧
    FineTupleGoodA A L (t - tk_coarse L) (l.take (t - tk_coarse L)).reverse)
def L0_A (A : ℕ) : ℕ := 2 ^ (4 * (1000 * (A + 25) + 5))
def X0_stab_cA (c A : ℕ) : ℝ := (2 : ℝ) ^ (((2 * L0_A A + 5000 * (Nat.log 2 c + 1) : ℕ) : ℝ))

theorem L0_A_ge_32 (A : ℕ) : 2 ^ 32 ≤ L0_A A :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ 4 * (1000 * (A + 25) + 5))

theorem X0_stab_c_le_X0_stab_cA (c A : ℕ) : X₀_stab_c c ≤ X0_stab_cA c A := by
  unfold X₀_stab_c X0_stab_cA; refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h1 : 2 ^ 33 ≤ 2 * L0_A A := by simpa [pow_succ'] using Nat.mul_le_mul_left 2 (L0_A_ge_32 A)
  have h2 : (2 : ℝ) ^ 33 ≤ ((2 * L0_A A : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2 ⊢; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 c)]

private lemma pow_add_3_ge (k : ℕ) : k + 3 ≤ 2 ^ (k / 4 + 3) := by
  induction k using Nat.strong_induction_on with | ind k ih =>
  rcases lt_or_ge k 8 with hk | hk
  · interval_cases k <;> norm_num
  · have h := ih (k - 4) (by omega)
    have hp : 2 ^ (k / 4 + 3) = 2 * 2 ^ ((k - 4) / 4 + 3) := by
      rw [show k / 4 + 3 = ((k - 4) / 4 + 3) + 1 by omega, pow_succ']
    omega

private lemma pow_div_five_bound {m t : ℕ} (hm : 5 * t ≤ m) :
    (27 / 32 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ t := by
  have h2732 : (27 / 32 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 5 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) (show ((27 / 32 : ℝ) ^ (5 : ℝ)) ≤ (1 / 2 : ℝ) ^ (1 : ℝ) by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by rfl, Real.rpow_natCast, Real.rpow_one]; norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rwa [← Real.rpow_mul (by norm_num), show (5 : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h1
  have hr : ((5 * t : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  calc (27 / 32 : ℝ) ^ m = (27 / 32 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ ((1 / 2 : ℝ) ^ (1 / 5 : ℝ)) ^ (m : ℝ) := Real.rpow_le_rpow (by positivity) h2732 (Nat.cast_nonneg _)
    _ = (1 / 2 : ℝ) ^ ((m : ℝ) / 5) := by rw [← Real.rpow_mul (by norm_num)]; ring_nf
    _ ≤ (1 / 2 : ℝ) ^ (t : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by push_cast at hr; linarith)
    _ = _ := Real.rpow_natCast _ _

lemma L_mul_half_pow_tt_log_le_one (L : ℕ) : (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 :=
  (mul_le_mul_of_nonneg_left (half_pow_tt_log_le L) (Nat.cast_nonneg _)).trans
    (by rw [mul_one_div, div_le_one (by positivity)]; linarith)

lemma two_pow_le_of_le_L {a b : ℕ} (ha : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) ha

theorem A_scale_param_facts {A L : ℕ} (hL : L0_A A ≤ L) :
    2 ^ 32 ≤ L ∧ 50 * tDelta_S_A A L ≤ L ∧ 800 * tDelta_1_A A L ≤ L ∧ 1000000 * tD_jump_A A L ≤ L ∧
    (L : ℝ) * (27 / 32 : ℝ) ^ tM_max L ≤ (1 / 2 : ℝ) ^ ((A + 20) * tt_log L) := by
  have hL32 : 2 ^ 32 ≤ L := (L0_A_ge_32 A).trans hL
  set r := Nat.log 2 L; set C := 1000 * (A + 25)
  have hr_ge : 4 * (C + 5) ≤ r := by
    have h1 := Nat.log_mono_right (b := 2) hL; change Nat.log 2 (2 ^ (4 * (C + 5))) ≤ r at h1
    rwa [Nat.log_pow Nat.one_lt_two] at h1
  have hr_pow : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by intro h0; rw [h0] at hL32; norm_num at hL32)
  have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two L
  have hlog2 : tt_log L ≤ r + 3 := by
    dsimp [tt_log]
    have h2 : L + 2 < 2 ^ (r + 2) := by
      have hp1 : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := pow_succ' 2 (r + 1)
      have hp2 : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (Nat.succ_ne_zero r) 2; omega
    have := (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega : L + 2 ≠ 0)).mpr h2; omega
  have hsqrt : tq_sqrt L ≤ 2 ^ (r / 2 + 1) := (Nat.sqrt_lt'.mpr (hL_lt.trans_le
    ((two_pow_le_of_le_L (by omega : r + 1 ≤ 2 * (r / 2 + 1))).trans_eq (by rw [← pow_mul]; ring_nf)))).le
  have hcore : C * (r + 3) ≤ 2 ^ (r - (r / 2 + 1)) := by
    have hCr : C ≤ r / 4 - 5 := Nat.le_sub_of_add_le ((Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mpr (by rw [mul_comm]; exact hr_ge))
    have hc1 : C ≤ 2 ^ (r / 4 - 5) := le_trans (le_of_lt Nat.lt_two_pow_self) (two_pow_le_of_le_L hCr)
    have hc2 : r + 3 ≤ 2 ^ (r / 4 + 3) := pow_add_3_ge r
    have hmul : C * (r + 3) ≤ 2 ^ (r / 4 - 5 + (r / 4 + 3)) := by rw [pow_add]; exact Nat.mul_le_mul hc1 hc2
    exact hmul.trans (two_pow_le_of_le_L (by omega))
  have hprod_L : C * (r + 3) * 2 ^ (r / 2 + 1) ≤ L := by
    have hadd : r - (r / 2 + 1) + (r / 2 + 1) = r := by omega
    have hmul : C * (r + 3) * 2 ^ (r / 2 + 1) ≤ 2 ^ r := by
      have := Nat.mul_le_mul_right (2 ^ (r / 2 + 1)) hcore
      rwa [← pow_add, hadd] at this
    exact hmul.trans hr_pow
  have h800 : 800 * tDelta_1_A A L ≤ L := by
    have hc_le : 800 * (A + 10) ≤ C := by dsimp [C]; linarith
    calc 800 * tDelta_1_A A L = (800 * (A + 10)) * tt_log L * tq_sqrt L := by dsimp [tDelta_1_A]; ring
      _ ≤ C * (r + 3) * 2 ^ (r / 2 + 1) := Nat.mul_le_mul (Nat.mul_le_mul hc_le hlog2) hsqrt
      _ ≤ L := hprod_L
  have h50 : 50 * tDelta_S_A A L ≤ L := by
    have heq : tDelta_S_A A L = tDelta_1_A A L := rfl
    rw [heq]; linarith
  have h1m : 1000000 * tD_jump_A A L ≤ L := by
    have h10 : 1000 ≤ 2 ^ (r / 2 + 1) := (by norm_num : 1000 ≤ 2 ^ 10).trans (two_pow_le_of_le_L (by omega))
    have hc_le : 1000 * (A + 20) ≤ C := by dsimp [C]; linarith
    calc 1000000 * tD_jump_A A L = (1000 * (A + 20)) * tt_log L * 1000 := by dsimp [tD_jump_A]; ring
      _ ≤ C * (r + 3) * 2 ^ (r / 2 + 1) := Nat.mul_le_mul (Nat.mul_le_mul hc_le hlog2) h10
      _ ≤ L := hprod_L
  have hM_ge : 5 * ((A + 21) * tt_log L) ≤ tM_max L := by
    have hdiv := Nat.lt_div_mul_add (by norm_num : 0 < 33) (a := L)
    have h3 : 10 * L ≤ 33 * tM_max L + 330 := by dsimp [tM_max]; omega
    have h1 : 1000000 * ((A + 20) * tt_log L) ≤ L := h1m
    have h2 : (A + 21) * tt_log L ≤ 2 * ((A + 20) * tt_log L) := by nlinarith
    have h4 : 1 ≤ (A + 20) * tt_log L := by have := tt_log_ge_34 hL32; nlinarith
    omega
  refine ⟨hL32, h50, h800, h1m, (mul_le_mul_of_nonneg_left (pow_div_five_bound hM_ge) (Nat.cast_nonneg _)).trans ?_⟩
  rw [show (A + 21) * tt_log L = tt_log L + (A + 20) * tt_log L by ring, pow_add, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (L_mul_half_pow_tt_log_le_one L) (by positivity)).trans_eq (one_mul _)

theorem L_ge_L0_A_of_x {c A : ℕ} {x : ℝ} (hx : X0_stab_cA c A ≤ x) :
    L0_A A ≤ Nat.log 2 ⌊x⌋₊ ∧ 5000 * (Nat.log 2 c + 1) ≤ Nat.log 2 ⌊x⌋₊ := by
  have h1 := Nat.lt_floor_add_one x
  have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊ + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two ⌊x⌋₊
  have hx_lt : x < (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊ + 1) := by linarith
  have he : ((2 * L0_A A + 5000 * (Nat.log 2 c + 1) : ℕ) : ℝ) < ((Nat.log 2 ⌊x⌋₊ + 1 : ℕ) : ℝ) := by
    have hr : (2 : ℝ) ^ ((Nat.log 2 ⌊x⌋₊ + 1 : ℕ) : ℝ) = (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊ + 1) := Real.rpow_natCast 2 _
    have hpow : (2 : ℝ) ^ ((2 * L0_A A + 5000 * (Nat.log 2 c + 1) : ℕ) : ℝ) < (2 : ℝ) ^ ((Nat.log 2 ⌊x⌋₊ + 1 : ℕ) : ℝ) :=
      lt_of_le_of_lt hx (by rw [hr]; exact hx_lt)
    exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow
  have hn : 2 * L0_A A + 5000 * (Nat.log 2 c + 1) < Nat.log 2 ⌊x⌋₊ + 1 := by exact_mod_cast he
  exact ⟨by omega, by omega⟩

theorem half_pow_A_le_log_pow_neg {c A : ℕ} {x : ℝ} (hx : X0_stab_cA c A ≤ x) :
    (1 / 2 : ℝ) ^ (A * tt_log (Nat.log 2 ⌊x⌋₊)) ≤ (Real.log x) ^ (-(A : ℝ)) := by
  set L := Nat.log 2 ⌊x⌋₊
  have hx4 : (4 : ℝ) ≤ x := ((by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)).trans_le (by dsimp [X₀_stab]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))).trans
    (((X₀_stab_le_X₀_stab_c c).trans (X0_stab_c_le_X0_stab_cA c A)).trans hx)
  have h1f := Nat.lt_floor_add_one x
  have h2f : (⌊x⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two ⌊x⌋₊
  have hx_lt : x < (2 : ℝ) ^ (L + 1) := by linarith
  have hlogx : Real.log x ≤ 2 * ((L : ℝ) + 2) := by
    have h1 := Real.log_lt_log (by linarith) hx_lt; rw [Real.log_pow] at h1; push_cast at h1
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), Nat.cast_nonneg (α := ℝ) L]
  have h1 : (1 / 2 : ℝ) ^ tt_log L ≤ (Real.log x)⁻¹ :=
    (half_pow_tt_log_le L).trans ((one_div_le_one_div_of_le (Real.log_pos (by linarith)) hlogx).trans_eq (one_div _))
  calc (1 / 2 : ℝ) ^ (A * tt_log L) = ((1 / 2 : ℝ) ^ tt_log L) ^ A := by rw [mul_comm, pow_mul]
    _ ≤ ((Real.log x)⁻¹) ^ A := pow_le_pow_left₀ (by positivity) h1 A
    _ = (Real.log x) ^ (-(A : ℝ)) := by rw [Real.rpow_neg (Real.log_pos (by linarith)).le, Real.rpow_natCast, inv_pow]


end
end PostTaoBridge.OddCBSplineScaledChernoffAndCoverBase
/- APAF Bioinformatics | OddCBSplineScaledChernoffAndCoverBase.lean | Approved | 2026-12-30 -/
