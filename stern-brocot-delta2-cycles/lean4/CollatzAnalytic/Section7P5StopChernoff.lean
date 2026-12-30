/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7P5PascalAndPairCore
import CollatzAnalytic.Section7P5HoldPMFAndStopBase
import CollatzAnalytic.Section7StopProcess

/-!
# `CollatzAnalytic.Section7P5StopChernoff`

Stage B (1 of 6) for `SB #729`: uniform `q₀ ∈ [163 / 256, 327 / 512]` parameter
bounds, `stopAtQ0` drift Chernoff martingale bound along `v 1 - (2 / (1 - q₀)) * v 0`,
and general-drift weighted `∑ m⁻¹ G_m(c |w₀ - μ m|)` bound for `μ ∈ [5, 7]`.

Exports: `mu2_bounds_p5`, `p3Q0_bounds_p5`, `one_sub_p3Q0_le_nine_tenths`,
`stopAtQ0_support_ge`, `stopPreQ0_succ_add_exitT`, `stopAtQ0_drift_chernoff`,
`hr_exp_le_rpow`, `sum_Ico_m_inv_taoG_mu_le`.

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`.
Pure discrete `tsum` and `Finset.sum` arguments; zero Bochner integrals authored,
zero `sorryAx`, zero `native_decide`/`Lean.ofReduceBool`, zero `maxHeartbeats`,
and zero legacy hub imports (`ChristoffelCycles`, `NoChristoffelCycles`, `TwoSwapCycles`).
-/

namespace CollatzAnalytic

open scoped BigOperators
open Filter Topology
noncomputable section
open Classical

/-! ## 1. Uniform Drift and Geometric Run Bounds on `[163 / 256, 327 / 512]` -/

theorem mu2_bounds_p5 {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    (11 / 2 : ℝ) ≤ 2 / (1 - q₀) ∧ 2 / (1 - q₀) ≤ (28 / 5 : ℝ) := by
  have h1 : (0 : ℝ) < 1 - q₀ := by linarith
  exact ⟨(le_div_iff₀ h1).mpr (by linarith), (div_le_iff₀ h1).mpr (by linarith)⟩

theorem p3Q0_bounds_p5 {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    (1 / 7 : ℝ) ≤ p3Q0 q₀ ∧ p3Q0 q₀ ≤ (1 / 5 : ℝ) := by
  unfold p3Q0
  have h1 : (2 : ℝ) * (1 - 327 / 512) ^ 2 * (327 / 512) ≤ 2 * (1 - q₀) ^ 2 * q₀ := by
    have heq : 2 * (1 - q₀) ^ 2 * q₀ - 2 * (1 - (327 / 512 : ℝ)) ^ 2 * (327 / 512) =
        2 * (327 / 512 - q₀) * (-q₀ ^ 2 + (2 - 327 / 512) * q₀ - (1 - 327 / 512) ^ 2) := by ring
    linarith [mul_nonneg (show 0 ≤ 2 * (327 / 512 - q₀) by linarith)
      (by nlinarith : 0 ≤ -q₀ ^ 2 + (2 - 327 / 512) * q₀ - (1 - 327 / 512) ^ 2)]
  have h2 : 2 * (1 - q₀) ^ 2 * q₀ ≤ 2 * (1 - (163 / 256 : ℝ)) ^ 2 * (163 / 256) := by
    have hdec : 0 ≤ (1 - (163 / 256 : ℝ)) ^ 2 * (163 / 256) - (1 - q₀) ^ 2 * q₀ := by
      have hfac : (1 - (163 / 256 : ℝ)) ^ 2 * (163 / 256) - (1 - q₀) ^ 2 * q₀ =
          (q₀ - 163 / 256) * (-(q₀ ^ 2) + (2 - 163 / 256) * q₀ - 1 + 2 * (163 / 256) - (163 / 256) ^ 2) := by ring
      rw [hfac]
      exact mul_nonneg (by linarith) (by nlinarith)
    linarith
  exact ⟨(by norm_num : (1 / 7 : ℝ) ≤ 2 * (1 - 327 / 512) ^ 2 * (327 / 512)).trans h1,
    h2.trans (by norm_num)⟩

theorem one_sub_p3Q0_le_nine_tenths {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    1 - p3Q0 q₀ ≤ (9 / 10 : ℝ) := by
  linarith [(p3Q0_bounds_p5 hlo hhi).1]

/-! ## 2. Support, Splitting, and Drift Chernoff Bound for `stopAtQ0` -/

theorem stopAtQ0_support_ge {q₀ : ℝ} {r : ℕ} {v : Fin 2 → ℤ} (h : stopAtQ0 q₀ r v ≠ 0) :
    (r : ℤ) ≤ v 0 := by
  cases r with
  | zero =>
    simp only [stopAtQ0] at h; split_ifs at h with hv
    · rw [hv]; simp
    · contradiction
  | succ r =>
    simp only [stopAtQ0] at h; split_ifs at h with hv
    · exact hv
    · contradiction

theorem stopPreQ0_succ_add_exitT {q₀ : ℝ} (m R : ℕ) (v : Fin 2 → ℤ) :
    stopPreQ0 q₀ (m + 1) R v +
        (if (R : ℤ) ≤ v 0 then ∑' w : Fin 2 → ℤ, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) else 0) =
      ∑' w : Fin 2 → ℤ, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) := by
  have honly : (∑' u : Fin 2 → ℤ, stopPreQ0 q₀ m R (v - u) * holdPMFQ0 q₀ u) =
      ∑' u : Fin 2 → ℤ, if 1 ≤ u 0 then stopPreQ0 q₀ m R (v - u) * holdPMFQ0 q₀ u else 0 :=
    tsum_congr fun u => by
      by_cases hu : 1 ≤ u 0
      · simp [hu]
      · by_cases hz : holdPMFQ0 q₀ u = 0
        · simp [hu, hz]
        · exact absurd (holdPMFQ0_support hz).1 hu
  have hflip : (∑' w : Fin 2 → ℤ, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w)) =
      ∑' u : Fin 2 → ℤ, stopPreQ0 q₀ m R (v - u) * holdPMFQ0 q₀ u := by
    let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) := ⟨fun w => v - w, fun u => v - u, fun _ => by simp, fun _ => by simp⟩
    exact (tsum_congr fun w => by simp [e, sub_sub_cancel]).symm.trans (e.tsum_eq _)
  rw [stopPreQ0]
  by_cases hv : v 0 < (R : ℤ)
  · rw [ite_eq_left hv, ite_eq_right (by omega), add_zero, ← honly, ← hflip]
  · rw [ite_eq_right hv, ite_eq_left (by omega), zero_add]

/-- Tilted exponential martingale / Chernoff bound for `stopAtQ0 q₀ r` along `v 1 - μ₂ * v 0`. -/
theorem stopAtQ0_drift_chernoff {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    ∃ c_mgf C_mgf : ℝ, 0 < c_mgf ∧ 0 < C_mgf ∧
      ∀ (r : ℕ) (t : ℝ), |t| ≤ c_mgf →
        Summable (fun v : Fin 2 → ℤ =>
          stopAtQ0 q₀ r v * Real.exp (t * ((v 1 : ℝ) - (2 / (1 - q₀)) * (v 0 : ℝ)))) ∧
        (∑' v : Fin 2 → ℤ,
          stopAtQ0 q₀ r v * Real.exp (t * ((v 1 : ℝ) - (2 / (1 - q₀)) * (v 0 : ℝ)))) ≤
          Real.exp (C_mgf * (r : ℝ) * t ^ 2) := by
  have hq0 : 0 < q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  set μ₂ : ℝ := 2 / (1 - q₀)
  obtain ⟨c_mgf, C_mgf, hc, hC, hmgf⟩ := holdPMFQ0_drift_mgf_bound hlo hhi
  refine ⟨c_mgf, C_mgf, hc, hC, fun r t ht => ?_⟩
  let ψ : (Fin 2 → ℤ) → ℝ := fun v => Real.exp (t * ((v 1 : ℝ) - μ₂ * (v 0 : ℝ)))
  have hψ_pos : ∀ v, 0 < ψ v := fun _ => Real.exp_pos _
  have hψ_add : ∀ w u, ψ (w + u) = ψ w * ψ u := fun w u => by
    dsimp [ψ]; rw [← Real.exp_add]; congr 1; simp; ring
  obtain ⟨hhold_sum, hhold_bd⟩ := hmgf t ht
  set Et : ℝ := Real.exp (C_mgf * t ^ 2)
  have hEt_ge1 : 1 ≤ Et := Real.one_le_exp (mul_nonneg hC.le (sq_nonneg t))
  cases r with
  | zero =>
    have hfn : (fun v : Fin 2 → ℤ => stopAtQ0 q₀ 0 v * ψ v) = fun v => if v = 0 then (1 : ℝ) else 0 := by
      ext v; simp only [stopAtQ0]; by_cases hv : v = 0 <;> simp [hv, ψ]
    rw [hfn]
    refine ⟨(hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).summable, ?_⟩
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero]
    exact (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).tsum_eq.le
  | succ r =>
    set R : ℕ := r + 1
    let exitT : ℕ → (Fin 2 → ℤ) → ℝ := fun m v =>
      if (R : ℤ) ≤ v 0 then ∑' w : Fin 2 → ℤ, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) else 0
    have hexit_nn : ∀ m v, 0 ≤ exitT m v := fun m v => by
      dsimp [exitT]; split_ifs
      · exact tsum_nonneg fun w => mul_nonneg (stopPreQ0_nonneg hq0 hq1 _ _ _) (holdPMFQ0_nonneg hq0 hq1 _)
      · exact le_rfl
    have hstep_gen : ∀ (m : ℕ) (_ : Summable (fun w : Fin 2 → ℤ => stopPreQ0 q₀ m R w * ψ w)),
        Summable (fun v : Fin 2 → ℤ => stopPreQ0 q₀ (m + 1) R v * ψ v) ∧
        Summable (fun v : Fin 2 → ℤ => exitT m v * ψ v) ∧
        (∑' v : Fin 2 → ℤ, stopPreQ0 q₀ (m + 1) R v * ψ v) +
            (∑' v : Fin 2 → ℤ, exitT m v * ψ v) ≤
          (∑' w : Fin 2 → ℤ, stopPreQ0 q₀ m R w * ψ w) * Et := by
      intro m hsum_m
      have hprod : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
          (stopPreQ0 q₀ m R p.1 * ψ p.1) * (holdPMFQ0 q₀ p.2 * ψ p.2)) :=
        (summable_prod_of_nonneg fun p => mul_nonneg
          (mul_nonneg (stopPreQ0_nonneg hq0 hq1 _ _ _) (hψ_pos _).le)
          (mul_nonneg (holdPMFQ0_nonneg hq0 hq1 _) (hψ_pos _).le)).mpr
          ⟨fun w => hhold_sum.mul_left (stopPreQ0 q₀ m R w * ψ w),
            by simp_rw [tsum_mul_left]; exact hsum_m.mul_right _⟩
      have hprod_add : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
          stopPreQ0 q₀ m R p.1 * holdPMFQ0 q₀ p.2 * ψ (p.1 + p.2)) :=
        hprod.congr fun p => by rw [hψ_add]; ring
      have hvw : Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
          ψ q.1 * (stopPreQ0 q₀ m R q.2 * holdPMFQ0 q₀ (q.1 - q.2))) :=
        summable_conv_swap3 (stopPreQ0 q₀ m R) (holdPMFQ0 q₀) ψ hprod_add
      have hvw_pair := (summable_prod_of_nonneg fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
          mul_nonneg (hψ_pos _).le (mul_nonneg (stopPreQ0_nonneg hq0 hq1 _ _ _) (holdPMFQ0_nonneg hq0 hq1 _))).mp hvw
      have hconv_sum : Summable (fun v : Fin 2 → ℤ =>
          ψ v * ∑' w : Fin 2 → ℤ, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w)) := by
        simpa [← tsum_mul_left] using hvw_pair.2
      have hsplit : ∀ v : Fin 2 → ℤ,
          stopPreQ0 q₀ (m + 1) R v * ψ v + exitT m v * ψ v =
            ψ v * ∑' w : Fin 2 → ℤ, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) := fun v => by
        rw [← add_mul, mul_comm _ (ψ v)]; congr 1; exact stopPreQ0_succ_add_exitT m R v
      have hs1 : Summable (fun v => stopPreQ0 q₀ (m + 1) R v * ψ v) :=
        Summable.of_nonneg_of_le (fun v => mul_nonneg (stopPreQ0_nonneg hq0 hq1 _ _ _) (hψ_pos _).le)
          (fun v => by rw [← hsplit v]; linarith only [mul_nonneg (hexit_nn m v) (hψ_pos v).le]) hconv_sum
      have hse : Summable (fun v => exitT m v * ψ v) :=
        Summable.of_nonneg_of_le (fun v => mul_nonneg (hexit_nn m v) (hψ_pos _).le)
          (fun v => by rw [← hsplit v]; linarith only [mul_nonneg (stopPreQ0_nonneg hq0 hq1 (m + 1) R v) (hψ_pos v).le]) hconv_sum
      refine ⟨hs1, hse, ?_⟩
      rw [← hs1.tsum_add hse]
      simp_rw [hsplit]
      have htot : (∑' v : Fin 2 → ℤ, ψ v * ∑' w : Fin 2 → ℤ, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w)) =
          (∑' w : Fin 2 → ℤ, stopPreQ0 q₀ m R w * ψ w) * (∑' u : Fin 2 → ℤ, holdPMFQ0 q₀ u * ψ u) := by
        have h1 : (∑' v : Fin 2 → ℤ, ψ v * ∑' w : Fin 2 → ℤ, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w)) =
            ∑' q : (Fin 2 → ℤ) × (Fin 2 → ℤ), ψ q.1 * (stopPreQ0 q₀ m R q.2 * holdPMFQ0 q₀ (q.1 - q.2)) := by
          simp_rw [← tsum_mul_left]; exact (hvw.tsum_prod' hvw_pair.1).symm
        rw [h1, tsum_conv_swap3 (stopPreQ0 q₀ m R) (holdPMFQ0 q₀) ψ]
        have hcp : (∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), stopPreQ0 q₀ m R p.1 * holdPMFQ0 q₀ p.2 * ψ (p.1 + p.2)) =
            ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), (stopPreQ0 q₀ m R p.1 * ψ p.1) * (holdPMFQ0 q₀ p.2 * ψ p.2) :=
          tsum_congr fun p => by rw [hψ_add]; ring
        rw [hcp, hprod.tsum_prod' fun w => hhold_sum.mul_left (stopPreQ0 q₀ m R w * ψ w)]
        simp_rw [tsum_mul_left]; exact tsum_mul_right
      rw [htot]
      exact mul_le_mul_of_nonneg_left hhold_bd
        (tsum_nonneg fun w => mul_nonneg (stopPreQ0_nonneg hq0 hq1 _ _ _) (hψ_pos _).le)
    have hsum_pre_all : ∀ m : ℕ, Summable (fun v : Fin 2 → ℤ => stopPreQ0 q₀ m R v * ψ v) := fun m => by
      induction m with
      | zero =>
        have h0_eq : (fun v : Fin 2 → ℤ => stopPreQ0 q₀ 0 R v * ψ v) = fun v => if v = 0 then (1 : ℝ) else 0 := by
          ext v; by_cases hv : v = 0 <;> simp [stopPreQ0, R, ψ, hv]
        rw [h0_eq]; exact (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).summable.congr fun v => by simp
      | succ m ih => exact (hstep_gen m ih).1
    have hsum_exit_all : ∀ m : ℕ, Summable (fun v : Fin 2 → ℤ => exitT m v * ψ v) :=
      fun m => (hstep_gen m (hsum_pre_all m)).2.1
    have htele : ∀ M : ℕ,
        (∑' v : Fin 2 → ℤ, stopPreQ0 q₀ M R v * ψ v) +
            ∑ m ∈ Finset.range M, (∑' v : Fin 2 → ℤ, exitT m v * ψ v) ≤ Et ^ M := fun M => by
      induction M with
      | zero =>
        have h0_eq : (fun v : Fin 2 → ℤ => stopPreQ0 q₀ 0 R v * ψ v) = fun v => if v = 0 then (1 : ℝ) else 0 := by
          ext v; by_cases hv : v = 0 <;> simp [stopPreQ0, R, ψ, hv]
        simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero]
        rw [h0_eq]; exact (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).tsum_eq.le
      | succ M ih =>
        have hst := (hstep_gen M (hsum_pre_all M)).2.2
        have hmul := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ Et)
        have hnn : 0 ≤ ∑ m ∈ Finset.range M, (∑' v : Fin 2 → ℤ, exitT m v * ψ v) :=
          Finset.sum_nonneg fun m _ => tsum_nonneg fun v => mul_nonneg (hexit_nn m v) (hψ_pos v).le
        have hle_mul := le_mul_of_one_le_right hnn hEt_ge1
        rw [Finset.sum_range_succ, pow_succ]; linarith
    have hstop_eq : (fun v : Fin 2 → ℤ => stopAtQ0 q₀ (r + 1) v * ψ v) =
        fun v => ∑ m ∈ Finset.range R, exitT m v * ψ v := by
      ext v; dsimp [exitT, R, stopAtQ0]; rw [ite_mul, zero_mul, Finset.sum_mul]; split_ifs <;> simp
    have hs_tot : Summable (fun v : Fin 2 → ℤ => stopAtQ0 q₀ (r + 1) v * ψ v) := by
      rw [hstop_eq]; exact summable_sum fun m _ => hsum_exit_all m
    refine ⟨hs_tot, ?_⟩
    have htot := htele R
    have hR0 : ∑' v : Fin 2 → ℤ, stopPreQ0 q₀ R R v * ψ v = 0 := by
      have h0 : (fun v : Fin 2 → ℤ => stopPreQ0 q₀ R R v * ψ v) = fun _ => 0 := by
        ext v; rw [stopPreQ0_eq_zero_of_le q₀ (le_refl R) v, zero_mul]
      rw [h0, tsum_zero]
    rw [hR0, zero_add] at htot
    rw [hstop_eq, tsum_finset_sum' (Finset.range R) fun m _ => hsum_exit_all m]
    exact htot.trans_eq (by dsimp [Et, R]; rw [← Real.exp_nat_mul]; congr 1; ring)

/-! ## 3. Elementary Exponential Decay and General-Drift `∑ m⁻¹ G_m` Bound -/

theorem hr_exp_le_rpow {a : ℝ} (ha : 0 < a) :
    ∃ C_a : ℝ, 0 < C_a ∧
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) * Real.exp (-a * (r : ℝ)) ≤ C_a * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  refine ⟨(2 / a) ^ 2, by positivity, fun r hr1 => ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hpoly : (a * (r : ℝ)) ^ 2 / 2 ≤ Real.exp (a * (r : ℝ)) := by
    have h2 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a * (r : ℝ)) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, div_one] at h2
    nlinarith only [h2, ha, hr_pos]
  have hinv : Real.exp (-a * (r : ℝ)) ≤ 2 / (a ^ 2 * (r : ℝ) ^ 2) := by
    rw [show -a * (r : ℝ) = -(a * (r : ℝ)) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
    have h2 : a ^ 2 * (r : ℝ) ^ 2 ≤ 2 * Real.exp (a * (r : ℝ)) := by nlinarith [hpoly]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq
      (by field_simp [(Real.exp_pos _).ne'])
  have hinv2 : (r : ℝ)⁻¹ ≤ (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hr_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hr_pos _)
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr1) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  rw [max_eq_left (by exact_mod_cast hr1)]
  calc (r : ℝ) * Real.exp (-a * (r : ℝ))
      ≤ (r : ℝ) * (2 / (a ^ 2 * (r : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hinv hr_pos.le
    _ = (2 / a ^ 2) * (r : ℝ)⁻¹ := by field_simp [hr_pos.ne']
    _ ≤ (2 / a) ^ 2 * (r : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul (by rw [div_pow]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg a)) hinv2
          (by positivity) (by positivity)

theorem sum_Ico_m_inv_taoG_mu_le {c μ : ℝ} (hc : 0 < c) (hμ_lo : 5 ≤ μ) (hμ_hi : μ ≤ 7) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (w₀ : ℝ), 1 ≤ r → (r : ℝ) / 2 ≤ w₀ →
      ∑ m ∈ Finset.Ico 1 r, (m : ℝ)⁻¹ * taoG m (c * |w₀ - μ * (m : ℝ)|) ≤
        C * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  set a : ℝ := min (c ^ 2 / 16) (c / 4)
  have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
  obtain ⟨C_e, hCe_pos, hCe⟩ := hr_exp_le_rpow ha_pos
  set α : ℝ := min (c ^ 2) c
  have hα_pos : 0 < α := lt_min (by positivity) hc
  have hq0 : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
  have hq1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set S_geo : ℝ := 1 / (1 - Real.exp (-α))
  refine ⟨2 * C_e + 224 * (2 + S_geo), by positivity, fun r w₀ hr1 hw₀ => ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hmax_r : max (r : ℝ) 1 = (r : ℝ) := max_eq_left (by exact_mod_cast hr1)
  have hsplit : ∑ m ∈ Finset.Ico 1 r, (m : ℝ)⁻¹ * taoG m (c * |w₀ - μ * (m : ℝ)|) =
      (∑ m ∈ (Finset.Ico 1 r).filter (fun m => 28 * m ≤ r), (m : ℝ)⁻¹ * taoG m (c * |w₀ - μ * (m : ℝ)|)) +
      (∑ m ∈ (Finset.Ico 1 r).filter (fun m => r < 28 * m), (m : ℝ)⁻¹ * taoG m (c * |w₀ - μ * (m : ℝ)|)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 r) (fun m => 28 * m ≤ r)]
    congr 1; exact Finset.sum_congr (by ext m; simp [not_le]) fun _ _ => rfl
  rw [hsplit]
  have hlow : ∑ m ∈ (Finset.Ico 1 r).filter (fun m => 28 * m ≤ r), (m : ℝ)⁻¹ * taoG m (c * |w₀ - μ * (m : ℝ)|) ≤
      2 * C_e * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hpt : ∀ m ∈ (Finset.Ico 1 r).filter (fun m => 28 * m ≤ r),
        (m : ℝ)⁻¹ * taoG m (c * |w₀ - μ * (m : ℝ)|) ≤ 2 * Real.exp (-a * (r : ℝ)) := fun m hm => by
      have hm1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
      have hmr := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
      have h28 : (28 : ℝ) * (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hm).2
      have hdist : (r : ℝ) / 4 ≤ |w₀ - μ * (m : ℝ)| :=
        (by nlinarith : (r : ℝ) / 4 ≤ w₀ - μ * (m : ℝ)).trans (le_abs_self _)
      have htg := taoG_mono_abs (n := m) (y := c * ((r : ℝ) / 4)) (x := c * |w₀ - μ * (m : ℝ)|)
        (by
          rw [abs_of_nonneg (mul_nonneg hc.le (abs_nonneg _)),
            abs_of_nonneg (mul_nonneg hc.le (by positivity : 0 ≤ (r : ℝ) / 4))]
          exact mul_le_mul_of_nonneg_left hdist hc.le)
      have htg2 : taoG m (c * ((r : ℝ) / 4)) ≤ 2 * Real.exp (-a * (r : ℝ)) := by
        unfold taoG; rw [ite_eq_right (by omega : m ≠ 0)]
        have hmr_r : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr.le
        have h1 : -((c * ((r : ℝ) / 4)) ^ 2 / (m : ℝ)) ≤ -a * (r : ℝ) := by
          have ha1 : a ≤ c ^ 2 / 16 := min_le_left _ _
          have hmul_r : (c ^ 2 / 16) * (r : ℝ) * (m : ℝ) ≤ (c ^ 2 / 16) * (r : ℝ) ^ 2 := by
            have h0 : 0 ≤ (c ^ 2 / 16) * (r : ℝ) := by positivity
            calc (c ^ 2 / 16) * (r : ℝ) * (m : ℝ) ≤ (c ^ 2 / 16) * (r : ℝ) * (r : ℝ) :=
                  mul_le_mul_of_nonneg_left hmr_r h0
              _ = (c ^ 2 / 16) * (r : ℝ) ^ 2 := by ring
          have hdiv : (c ^ 2 / 16) * (r : ℝ) ≤ (c ^ 2 / 16) * (r : ℝ) ^ 2 / (m : ℝ) :=
            (le_div_iff₀ (by exact_mod_cast (by omega : 0 < m))).mpr hmul_r
          rw [show (c * ((r : ℝ) / 4)) ^ 2 = (c ^ 2 / 16) * (r : ℝ) ^ 2 by ring]; nlinarith
        have h2 : -|c * ((r : ℝ) / 4)| ≤ -a * (r : ℝ) := by
          rw [abs_of_nonneg (by positivity)]; nlinarith [min_le_right (c ^ 2 / 16) (c / 4)]
        linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
      exact (mul_le_of_le_one_left (taoG_nonneg _ _) (inv_le_one_of_one_le₀ (by exact_mod_cast hm1))).trans (htg.trans htg2)
    refine (Finset.sum_le_card_nsmul _ _ _ hpt).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (((Finset.Ico 1 r).filter (fun m => 28 * m ≤ r)).card : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega))
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans
      ((by ring : (r : ℝ) * (2 * Real.exp (-a * (r : ℝ))) = 2 * ((r : ℝ) * Real.exp (-a * (r : ℝ)))) ▸
        (mul_le_mul_of_nonneg_left (hCe r hr1) (by norm_num)).trans_eq (by ring))
  have hhigh : ∑ m ∈ (Finset.Ico 1 r).filter (fun m => r < 28 * m), (m : ℝ)⁻¹ * taoG m (c * |w₀ - μ * (m : ℝ)|) ≤
      224 * (2 + S_geo) * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hminv : ∀ m ∈ (Finset.Ico 1 r).filter (fun m => r < 28 * m), (m : ℝ)⁻¹ ≤ 28 / (r : ℝ) := fun m hm => by
      have hm1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
      have h28 : (r : ℝ) < 28 * (m : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hm).2
      rw [inv_eq_one_div, div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < m)) hr_pos]; linarith
    have hstep1 : ∑ m ∈ (Finset.Ico 1 r).filter (fun m => r < 28 * m), (m : ℝ)⁻¹ * taoG m (c * |w₀ - μ * (m : ℝ)|) ≤
        (28 / (r : ℝ)) * ∑ m ∈ Finset.range r, taoG r (c * |w₀ - μ * (m : ℝ)|) := by
      calc _ ≤ ∑ m ∈ (Finset.Ico 1 r).filter (fun m => r < 28 * m), (28 / (r : ℝ)) * taoG r (c * |w₀ - μ * (m : ℝ)|) :=
              Finset.sum_le_sum fun m hm => mul_le_mul (hminv m hm)
                (taoG_mono_scale (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
                  (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2.le _) (taoG_nonneg _ _) (by positivity)
        _ = (28 / (r : ℝ)) * ∑ m ∈ (Finset.Ico 1 r).filter (fun m => r < 28 * m), taoG r (c * |w₀ - μ * (m : ℝ)|) := by
              rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (fun m hm => Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2)
              fun _ _ _ => taoG_nonneg _ _) (by positivity)
    set K : ℕ := Nat.ceil (Real.sqrt (r : ℝ))
    have hK_ge : Real.sqrt (r : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
    have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (Real.sqrt_pos.mpr hr_pos) hK_ge
    have hK_le : (K : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
      have h1 : 1 ≤ Real.sqrt (r : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hr1)
      linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (r : ℝ))]
    let b : ℕ → ℝ := fun k => if k = 0 then 2 else 2 * Real.exp (-α * ((k - 1 : ℕ) : ℝ))
    let fib : ℕ → Finset ℕ := fun k =>
      (Finset.range r).filter fun m =>
        (k : ℝ) * (K : ℝ) ≤ |w₀ - μ * (m : ℝ)| ∧ |w₀ - μ * (m : ℝ)| < ((k + 1 : ℕ) : ℝ) * (K : ℝ)
    have hcard_fib : ∀ k : ℕ, ((fib k).card : ℝ) ≤ 2 * (K : ℝ) := fun k => by
      let side : ℝ → Finset ℕ := fun sgn =>
        (Finset.range r).filter fun m =>
          (k : ℝ) * (K : ℝ) ≤ sgn * (w₀ - μ * (m : ℝ)) ∧ sgn * (w₀ - μ * (m : ℝ)) < ((k + 1 : ℕ) : ℝ) * (K : ℝ)
      have hside_card : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ((side sgn).card : ℝ) ≤ (K : ℝ) := fun sgn hs => by
        by_cases hne : (side sgn).Nonempty
        · set m0 := (side sgn).min' hne; set m1 := (side sgn).max' hne
          have h0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          have h1 := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
          have hm01 : m0 ≤ m1 := Finset.min'_le _ _ (Finset.max'_mem _ hne)
          have hsub_r : (m1 : ℝ) - (m0 : ℝ) = ((m1 - m0 : ℕ) : ℝ) := (Nat.cast_sub hm01).symm
          have hdiff : (m1 - m0 : ℝ) ≤ (K : ℝ) / 5 := by
            have hd : μ * ((m1 : ℝ) - (m0 : ℝ)) ≤ (K : ℝ) := by
              push_cast at h0 h1
              rcases hs with rfl | rfl <;> linarith [h0.1, h0.2, h1.1, h1.2]
            have hm_nn : (0 : ℝ) ≤ (m1 : ℝ) - (m0 : ℝ) := sub_nonneg.mpr (by exact_mod_cast hm01)
            nlinarith
          have hsub : side sgn ⊆ Finset.Icc m0 m1 := fun m hm =>
            Finset.mem_Icc.mpr ⟨Finset.min'_le _ m hm, Finset.le_max' _ m hm⟩
          have hc1 : (side sgn).card ≤ m1 - m0 + 1 := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
          have hK1 : (1 : ℝ) ≤ (K : ℝ) := (Real.one_le_sqrt.mpr (by exact_mod_cast hr1)).trans hK_ge
          have hcr : ((side sgn).card : ℝ) ≤ (m1 - m0 : ℝ) + 1 := by exact_mod_cast hc1
          by_cases hK5 : (5 : ℝ) / 4 ≤ (K : ℝ)
          · linarith
          · have hKe1 : K = 1 := by
              have hlt : (K : ℝ) < 2 := by linarith
              have hK_lt2 : K < 2 := by exact_mod_cast hlt
              have hK_pos_n : 0 < K := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hr_pos)
              omega
            have hm_eq : m1 - m0 = 0 := by
              have hlt_r : ((m1 - m0 : ℕ) : ℝ) < 1 := by linarith
              have hlt_n : m1 - m0 < 1 := by exact_mod_cast hlt_r
              omega
            have hm_eq_r : (m1 : ℝ) - (m0 : ℝ) = 0 := by rw [hsub_r, hm_eq]; simp
            rw [hKe1] at *; push_cast at hcr ⊢; linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; exact hK_pos.le
      have hsub : fib k ⊆ side 1 ∪ side (-1) := fun m hm => by
        rcases Finset.mem_filter.mp hm with ⟨hmr, hlo, hhi⟩
        rcases le_total 0 (w₀ - μ * (m : ℝ)) with hp | hn
        · rw [abs_of_nonneg hp] at hlo hhi
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmr, by linarith, by linarith⟩)
        · rw [abs_of_nonpos hn] at hlo hhi
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmr, by linarith, by linarith⟩)
      exact ((by exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _) :
        ((fib k).card : ℝ) ≤ ((side 1).card : ℝ) + ((side (-1)).card : ℝ))).trans
        (by linarith [hside_card 1 (Or.inl rfl), hside_card (-1) (Or.inr rfl)])
    have hterm_b : ∀ k : ℕ, ∀ m ∈ fib k, taoG r (c * |w₀ - μ * (m : ℝ)|) ≤ b k := fun k m hm => by
      dsimp [b]; by_cases hk0 : k = 0
      · rw [ite_eq_left hk0]; unfold taoG; rw [ite_eq_right (by omega : r ≠ 0)]
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ (c * |w₀ - μ * (m : ℝ)|) ^ 2 / (r : ℝ))),
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (c * |w₀ - μ * (m : ℝ)|)))]
      · rw [ite_eq_right hk0]
        have hlo := (Finset.mem_filter.mp hm).2.1
        have hkm : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.sub_le k 1)
        have hsq_ge : ((k - 1 : ℕ) : ℝ) * (r : ℝ) ≤ |w₀ - μ * (m : ℝ)| ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hlo 2
          have hK2 : (r : ℝ) ≤ (K : ℝ) ^ 2 := (Real.sq_sqrt hr_pos.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hK_ge 2)
          have hkm2 : ((k - 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) ^ 2 := by
            by_cases h0 : k - 1 = 0
            · simp [h0]
            · have : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
              nlinarith
          calc ((k - 1 : ℕ) : ℝ) * (r : ℝ)
              ≤ ((k - 1 : ℕ) : ℝ) ^ 2 * (K : ℝ) ^ 2 := mul_le_mul hkm2 hK2 (by positivity) (by positivity)
            _ ≤ (k : ℝ) ^ 2 * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkm 2) (by positivity)
            _ = ((k : ℝ) * (K : ℝ)) ^ 2 := by ring
            _ ≤ |w₀ - μ * (m : ℝ)| ^ 2 := h1
        have hlin_ge : ((k - 1 : ℕ) : ℝ) ≤ |w₀ - μ * (m : ℝ)| := by
          have hK1 : (1 : ℝ) ≤ (K : ℝ) := (Real.one_le_sqrt.mpr (by exact_mod_cast hr1)).trans hK_ge
          nlinarith
        unfold taoG; rw [ite_eq_right (by omega : r ≠ 0)]
        have h1 : -((c * |w₀ - μ * (m : ℝ)|) ^ 2 / (r : ℝ)) ≤ -α * ((k - 1 : ℕ) : ℝ) := by
          rw [neg_mul, neg_le_neg_iff, mul_pow, show c ^ 2 * |w₀ - μ * (m : ℝ)| ^ 2 / (r : ℝ) = c ^ 2 * (|w₀ - μ * (m : ℝ)| ^ 2 / (r : ℝ)) by ring]
          exact mul_le_mul (min_le_left _ _) ((le_div_iff₀ hr_pos).mpr hsq_ge) (by positivity) (by positivity)
        have h2 : -abs (c * |w₀ - μ * (m : ℝ)|) ≤ -α * ((k - 1 : ℕ) : ℝ) := by
          rw [abs_of_nonneg (mul_nonneg hc.le (abs_nonneg _)), neg_mul, neg_le_neg_iff]
          exact mul_le_mul (min_le_right _ _) hlin_ge (by positivity) hc.le
        linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
    set K_top : ℕ := Nat.ceil (w₀ + μ * (r : ℝ)) + 1
    have hcov : Finset.range r ⊆ (Finset.range K_top).biUnion fib := fun m hm => by
      let k := Nat.floor (|w₀ - μ * (m : ℝ)| / (K : ℝ))
      have hk_lt : k < K_top := by
        have hw_bd : |w₀ - μ * (m : ℝ)| ≤ w₀ + μ * (r : ℝ) := by
          have hmr : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_range.mp hm).le
          have htri := abs_sub w₀ (μ * (m : ℝ))
          rw [abs_of_nonneg (by linarith : 0 ≤ w₀), abs_of_nonneg (by positivity : 0 ≤ μ * (m : ℝ))] at htri
          nlinarith
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := (Real.one_le_sqrt.mpr (by exact_mod_cast hr1)).trans hK_ge
        exact Nat.lt_succ_of_le (Nat.floor_le_of_le (((div_le_self (abs_nonneg _) hK1).trans hw_bd).trans (Nat.le_ceil _)))
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr
        ⟨hm, (le_div_iff₀ hK_pos).mp (Nat.floor_le (by positivity)),
         (div_lt_iff₀ hK_pos).mp (by push_cast; exact Nat.lt_floor_add_one _)⟩⟩
    have hsum_fib : ∑ m ∈ Finset.range r, taoG r (c * |w₀ - μ * (m : ℝ)|) ≤
        2 * (K : ℝ) * ∑ k ∈ Finset.range K_top, b k := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ m ∈ (Finset.range K_top).biUnion fib, taoG r (c * |w₀ - μ * (m : ℝ)|) :=
              Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => taoG_nonneg _ _
        _ ≤ ∑ k ∈ Finset.range K_top, ∑ m ∈ fib k, taoG r (c * |w₀ - μ * (m : ℝ)|) := by
              have haux : ∀ S : Finset ℕ, ∑ m ∈ S.biUnion fib, taoG r (c * |w₀ - μ * (m : ℝ)|) ≤
                  ∑ k ∈ S, ∑ m ∈ fib k, taoG r (c * |w₀ - μ * (m : ℝ)|) := fun S => by
                induction S using Finset.induction_on with
                | empty => simp
                | @insert a s ha ih =>
                  rw [Finset.biUnion_insert, Finset.sum_insert ha]
                  have hsd := Finset.sum_sdiff (s₁ := fib a) (s₂ := fib a ∪ s.biUnion fib) Finset.subset_union_left
                    (f := fun m => taoG r (c * |w₀ - μ * (m : ℝ)|))
                  have hsle : ∑ m ∈ (fib a ∪ s.biUnion fib) \ fib a, taoG r (c * |w₀ - μ * (m : ℝ)|) ≤
                      ∑ m ∈ s.biUnion fib, taoG r (c * |w₀ - μ * (m : ℝ)|) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left (Finset.mem_sdiff.mp hx).2)
                      fun _ _ _ => taoG_nonneg _ _
                  linarith
              exact haux (Finset.range K_top)
        _ ≤ ∑ k ∈ Finset.range K_top, 2 * (K : ℝ) * b k := Finset.sum_le_sum fun k _ => by
              refine (Finset.sum_le_card_nsmul _ _ (b k) (hterm_b k)).trans ?_
              rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hcard_fib k) (by dsimp [b]; split_ifs <;> positivity)
    have hsum_b : ∑ k ∈ Finset.range K_top, b k ≤ 2 * (1 + S_geo) := by
      cases K_top with
      | zero => simp; positivity
      | succ M =>
        rw [Finset.sum_range_succ']
        have htail : ∑ i ∈ Finset.range M, b (i + 1) = 2 * ∑ i ∈ Finset.range M, (Real.exp (-α)) ^ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by
            simp only [b, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← Real.exp_nat_mul]
            congr 2; ring
        rw [show b 0 = 2 from rfl, htail]
        have hgeo := ((hasSum_geometric_of_lt_one hq0 hq1).summable.sum_le_tsum (Finset.range M) fun j _ => pow_nonneg hq0 _).trans_eq
          ((hasSum_geometric_of_lt_one hq0 hq1).tsum_eq.trans (one_div _).symm)
        linarith
    have hsum_range : ∑ m ∈ Finset.range r, taoG r (c * |w₀ - μ * (m : ℝ)|) ≤
        8 * (2 + S_geo) * Real.sqrt (r : ℝ) := by
      calc _ ≤ 2 * (K : ℝ) * (2 * (1 + S_geo)) := hsum_fib.trans (mul_le_mul_of_nonneg_left hsum_b (by positivity))
        _ ≤ 2 * (2 * Real.sqrt (r : ℝ)) * (2 * (2 + S_geo)) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ = 8 * (2 + S_geo) * Real.sqrt (r : ℝ) := by ring
    have hrp_eq : (max (r : ℝ) 1) ^ (-(1 / 2 : ℝ)) = Real.sqrt (r : ℝ) / (r : ℝ) := by
      rw [hmax_r, Real.rpow_neg hr_pos.le, ← Real.sqrt_eq_rpow]
      rw [eq_div_iff hr_pos.ne']
      have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
      have hsne : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
      field_simp [hsne]
      linarith
    rw [hrp_eq]
    exact (hstep1.trans (mul_le_mul_of_nonneg_left hsum_range (by positivity))).trans_eq (by ring)
  linarith

theorem tao_lemma_7_7_p5_hold_diag_le {q₀ μ₂ c_h C_h : ℝ}
    (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512)
    (hμ₂_eq : μ₂ = 2 / (1 - q₀)) (hch_pos : 0 < c_h) (hCh_pos : 0 < C_h)
    (hhold_pt : ∀ (m : ℕ) (L : Fin 2 → ℤ),
      pmfConv (holdPMFQ0 q₀) m L ≤ C_h * (max m 1 : ℝ) ^ (-(1 : ℝ)) *
        taoG m (c_h * vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 1 / p3Q0 q₀ else 2 / ((1 - q₀) * p3Q0 q₀)))))
    {m R : ℕ} (hm1 : 1 ≤ m) (hmR : m < R) (w : Fin 2 → ℤ) :
    pmfConv (holdPMFQ0 q₀) m w ≤
      C_h * (m : ℝ)⁻¹ *
        taoG m ((c_h / 2) * |(w 0 : ℝ) - (1 / p3Q0 q₀) * (m : ℝ)|) *
        taoG R ((c_h / 14) * |(w 1 : ℝ) - μ₂ * (w 0 : ℝ)|) := by
  have hq0 : 0 < q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  have ⟨hμ_lo, hμ_hi⟩ := mu2_bounds_p5 hlo hhi
  rw [← hμ₂_eq] at hμ_lo hμ_hi
  have hμ1_eq : 2 / ((1 - q₀) * p3Q0 q₀) = μ₂ * (1 / p3Q0 q₀) := by
    rw [hμ₂_eq]; field_simp [(p3Q0_pos_lt_one hq0 hq1).1.ne', sub_ne_zero.mpr hq1.ne']
  refine (hhold_pt m w).trans ?_
  rw [max_eq_left (by exact_mod_cast hm1), Real.rpow_neg_one]
  let dv : Fin 2 → ℝ := fun i => (w i : ℝ) - (m : ℝ) * (if i = 0 then 1 / p3Q0 q₀ else 2 / ((1 - q₀) * p3Q0 q₀))
  have hn0 : |(w 0 : ℝ) - (1 / p3Q0 q₀) * (m : ℝ)| ≤ vecL2Norm dv := by
    have h0 := abs_coord_le_vecL2Norm dv 0
    have heq : dv 0 = (w 0 : ℝ) - (1 / p3Q0 q₀) * (m : ℝ) := by dsimp only [dv]; rw [ite_eq_left rfl]; ring
    rwa [heq] at h0
  have hn1 : |(w 1 : ℝ) - μ₂ * (w 0 : ℝ)| ≤ 7 * vecL2Norm dv := by
    have hA : |(w 1 : ℝ) - (μ₂ * (1 / p3Q0 q₀)) * (m : ℝ)| ≤ vecL2Norm dv := by
      have h1 := abs_coord_le_vecL2Norm dv 1
      have heq : dv 1 = (w 1 : ℝ) - (μ₂ * (1 / p3Q0 q₀)) * (m : ℝ) := by
        change (w 1 : ℝ) - (m : ℝ) * (if (1 : Fin 2) = 0 then 1 / p3Q0 q₀ else 2 / ((1 - q₀) * p3Q0 q₀)) = _
        rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hμ1_eq]; ring
      rwa [heq] at h1
    rw [show (w 1 : ℝ) - μ₂ * (w 0 : ℝ) = ((w 1 : ℝ) - (μ₂ * (1 / p3Q0 q₀)) * (m : ℝ)) -
      μ₂ * ((w 0 : ℝ) - (1 / p3Q0 q₀) * (m : ℝ)) by ring]
    have hsub := abs_sub ((w 1 : ℝ) - (μ₂ * (1 / p3Q0 q₀)) * (m : ℝ)) (μ₂ * ((w 0 : ℝ) - (1 / p3Q0 q₀) * (m : ℝ)))
    rw [abs_mul, abs_of_nonneg (by linarith only [hμ_lo] : 0 ≤ μ₂)] at hsub
    have hμn := mul_le_mul (by linarith only [hμ_hi] : μ₂ ≤ 6) hn0 (abs_nonneg _) (by norm_num)
    linarith only [hA, hsub, hμn]
  have htg_p := taoG_le_mul_of_max_le m ((c_h / 2) * |(w 0 : ℝ) - (1 / p3Q0 q₀) * (m : ℝ)|)
    ((c_h / 14) * |(w 1 : ℝ) - μ₂ * (w 0 : ℝ)|) ((c_h / 2) * vecL2Norm dv)
    (by rw [abs_of_nonneg (mul_nonneg (by linarith only [hch_pos]) (abs_nonneg _))]; exact mul_le_mul_of_nonneg_left hn0 (by linarith only [hch_pos]))
    (by rw [abs_of_nonneg (mul_nonneg (by linarith only [hch_pos]) (abs_nonneg _))]; exact (mul_le_mul_of_nonneg_left hn1 (by linarith only [hch_pos])).trans_eq (by ring))
  have hma : taoG m (c_h * vecL2Norm dv) ≤ taoG m (2 * ((c_h / 2) * vecL2Norm dv)) :=
    le_of_eq (congrArg (taoG m) (by ring))
  have hmy := taoG_mono_scale hm1 hmR.le ((c_h / 14) * |(w 1 : ℝ) - μ₂ * (w 0 : ℝ)|)
  have hfac_nn : 0 ≤ C_h * (m : ℝ)⁻¹ := mul_nonneg hCh_pos.le (inv_nonneg.mpr (Nat.cast_nonneg m))
  exact (mul_le_mul_of_nonneg_left (hma.trans (htg_p.trans (mul_le_mul_of_nonneg_left hmy (taoG_nonneg _ _)))) hfac_nn).trans_eq (by ring)

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7P5StopChernoff.lean | Approved | 2026-12-28 -/
