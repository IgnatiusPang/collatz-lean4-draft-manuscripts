/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeodesicMatrixScalingAndSupercriticalTraceRigidityCore

/-!
# Brown-Measure Log-Determinant Derivative & Supercritical Fisher Variance (`Track 69D`, `#484`)

Clean-room adaptation of `OAI/Analysis/BrownMeasure/LogDerivative` (`trace_log_hasDerivAt`)
coupled to `#476`'s geodesic matrix scaling curve and `#464`'s `exp(C / 3)` supercritical drift:

1. **Diagonal-Geodesic Tracial Log-Determinant Derivative (`0` Premises):**
   Defines `brownDiagLogDet w h u := ∑ j, log (w j * exp (h j * u))` and proves
   `HasDerivAt (brownDiagLogDet w h) (∑ j, h j) u`, as well as
   `HasDerivAt (fun u => Real.log (gmsSpectralCurve L h u).det.re) (∑ j, h j) u` along any
   invertible factor `L`.
2. **Exact Fisher-Variance Second Derivative & Strict Convexity (`0` Premises):**
   For `brownLogPartition w h u := Real.log (∑ j, w j * exp (h j * u))`, proves:
   - First derivative `HasDerivAt (brownLogPartition w h) (brownMeanSlope w h u) u`,
   - Second derivative `HasDerivAt (brownMeanSlope w h) (brownFisherVar w h u) u`,
   - Strict positivity `0 < brownFisherVar w h u` whenever `∃ j₁ j₂, h j₁ ≠ h j₂`.
3. **Trace-Esscher & `#464` Supercritical Coupling (`0` Premises):**
   Identifies `brownLogPartition w h u = Real.log (gmsSpectralCurve (gmsEsscherRoot w) h u).trace.re`
   and exports `#464`'s `exp(C / 3)` supercritical tail-sum bound.
-/

namespace CollatzAnalytic.BrownMeasureLogDetDerivativeAndSupercriticalVarianceCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.AdaptiveModThreePowKirchhoffTaoCascadeCore
open CollatzAnalytic.EsscherTiltedRenewalAndSupercriticalAdelicDecayCore
open CollatzAnalytic.GeodesicMatrixScalingAndSupercriticalTraceRigidityCore

/-! ## 1. Diagonal-Geodesic Log-Determinant & Gibbs Cumulant Derivatives -/

/-- Finite-dimensional diagonal tracial log-determinant `∑ j, log (w j * exp (h j * u))`. -/
noncomputable def brownDiagLogDet {d : ℕ} (w h : Fin d → ℝ) (u : ℝ) : ℝ :=
  ∑ j : Fin d, Real.log (w j * Real.exp (h j * u))

/-- Exponential log-partition function `log (∑ j, w j * exp (h j * u))`. -/
noncomputable def brownLogPartition {d : ℕ} (w h : Fin d → ℝ) (u : ℝ) : ℝ :=
  Real.log (∑ j : Fin d, w j * Real.exp (h j * u))

/-- Tilted Gibbs probability weights `w j * exp (h j * u) / ∑ i, w i * exp (h i * u)`. -/
noncomputable def brownGibbsProb {d : ℕ} (w h : Fin d → ℝ) (u : ℝ) (j : Fin d) : ℝ :=
  (w j * Real.exp (h j * u)) / (∑ i : Fin d, w i * Real.exp (h i * u))

/-- Tilted first-moment slope `E_u[h] = ∑ j, p_u(j) * h j`. -/
noncomputable def brownMeanSlope {d : ℕ} (w h : Fin d → ℝ) (u : ℝ) : ℝ :=
  ∑ j : Fin d, brownGibbsProb w h u j * h j

/-- Tilted Fisher information variance `Var_u(h) = ∑ j, p_u(j) * (h j - E_u[h])^2`. -/
noncomputable def brownFisherVar {d : ℕ} (w h : Fin d → ℝ) (u : ℝ) : ℝ :=
  ∑ j : Fin d, brownGibbsProb w h u j * (h j - brownMeanSlope w h u) ^ 2

private lemma bm_term_hasDerivAt {w_j h_j u : ℝ} :
    HasDerivAt (fun t : ℝ => w_j * Real.exp (h_j * t)) (h_j * (w_j * Real.exp (h_j * u))) u := by
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (h_j * t)) (Real.exp (h_j * u) * h_j) u := by
    have hm : HasDerivAt (fun t : ℝ => h_j * t) h_j u := by
      simpa using (hasDerivAt_id u).const_mul h_j
    exact hm.exp
  convert hexp.const_mul w_j using 1
  ring

/-- Exact derivative `d/du brownDiagLogDet w h u = ∑ j, h j` (`0` premises). -/
theorem bm_diagLogDet_hasDerivAt {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 < w j)
    (h : Fin d → ℝ) (u : ℝ) :
    HasDerivAt (brownDiagLogDet w h) (∑ j : Fin d, h j) u := by
  have hconst : ∀ t : ℝ, brownDiagLogDet w h t = (∑ j : Fin d, Real.log (w j)) + (∑ j : Fin d, h j) * t := by
    intro t
    unfold brownDiagLogDet
    calc ∑ j : Fin d, Real.log (w j * Real.exp (h j * t))
        = ∑ j : Fin d, (Real.log (w j) + h j * t) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Real.log_mul (hw j).ne' (Real.exp_pos _).ne', Real.log_exp]
      _ = (∑ j : Fin d, Real.log (w j)) + (∑ j : Fin d, h j * t) := Finset.sum_add_distrib
      _ = (∑ j : Fin d, Real.log (w j)) + (∑ j : Fin d, h j) * t := by
            rw [Finset.sum_mul]
  have hd : HasDerivAt (fun t : ℝ => (∑ j : Fin d, Real.log (w j)) + (∑ j : Fin d, h j) * t)
      (∑ j : Fin d, h j) u := by
    simpa using ((hasDerivAt_id u).const_mul (∑ j : Fin d, h j)).const_add (∑ j : Fin d, Real.log (w j))
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hconst)

/-- Exact geodesic matrix curve log-determinant derivative along `gmsSpectralCurve L h u` (`#476`). -/
theorem bm_spectralCurve_log_det_hasDerivAt {d : ℕ} (L : Matrix (Fin d) (Fin d) ℂ) (hL : IsUnit L)
    (h : Fin d → ℝ) (u : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (gmsSpectralCurve L h t).det.re) (∑ j : Fin d, h j) u := by
  have hconst : ∀ t : ℝ,
      Real.log (gmsSpectralCurve L h t).det.re = Real.log (Complex.normSq L.det) + (∑ j, h j) * t :=
    fun t => gms_spectralCurve_log_det L hL h t
  have hd : HasDerivAt (fun t : ℝ => Real.log (Complex.normSq L.det) + (∑ j, h j) * t)
      (∑ j : Fin d, h j) u := by
    simpa using ((hasDerivAt_id u).const_mul (∑ j, h j)).const_add (Real.log (Complex.normSq L.det))
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hconst)

/-! ## 2. Exact Fisher-Variance Second Derivative & Strict Convexity -/

lemma bm_gibbsProb_pos {d : ℕ} (hd : 0 < d) {w : Fin d → ℝ} (hw : ∀ j, 0 < w j)
    (h : Fin d → ℝ) (u : ℝ) (j : Fin d) :
    0 < brownGibbsProb w h u j := by
  have hZ : 0 < ∑ i : Fin d, w i * Real.exp (h i * u) :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _)) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  exact div_pos (mul_pos (hw j) (Real.exp_pos _)) hZ

lemma bm_gibbsProb_sum_one {d : ℕ} (hd : 0 < d) {w : Fin d → ℝ} (hw : ∀ j, 0 < w j)
    (h : Fin d → ℝ) (u : ℝ) :
    ∑ j : Fin d, brownGibbsProb w h u j = 1 := by
  have hZ : (∑ i : Fin d, w i * Real.exp (h i * u)) ≠ 0 :=
    (Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _)) ⟨⟨0, hd⟩, Finset.mem_univ _⟩).ne'
  unfold brownGibbsProb
  rw [← Finset.sum_div, div_self hZ]

/-- Exact first derivative `d/du brownLogPartition w h u = brownMeanSlope w h u` (`0` premises). -/
theorem bm_logPartition_hasDerivAt {d : ℕ} (hd : 0 < d) {w : Fin d → ℝ} (hw : ∀ j, 0 < w j)
    (h : Fin d → ℝ) (u : ℝ) :
    HasDerivAt (brownLogPartition w h) (brownMeanSlope w h u) u := by
  let Z : ℝ → ℝ := fun t => ∑ j : Fin d, w j * Real.exp (h j * t)
  have hZ_pos : 0 < Z u :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _)) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hZ_deriv : HasDerivAt Z (∑ j : Fin d, h j * (w j * Real.exp (h j * u))) u := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d)))
      fun j _ => bm_term_hasDerivAt (w_j := w j) (h_j := h j) (u := u)
    exact hsum
  have hlog := hZ_deriv.log hZ_pos.ne'
  have hrew : (∑ j : Fin d, h j * (w j * Real.exp (h j * u))) / Z u = brownMeanSlope w h u := by
    unfold brownMeanSlope brownGibbsProb
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    change h j * (w j * Real.exp (h j * u)) / Z u = (w j * Real.exp (h j * u) / Z u) * h j
    ring
  rw [hrew] at hlog
  exact hlog

private lemma bm_fisherVar_eq_secondMoment {d : ℕ} (hd : 0 < d) {w : Fin d → ℝ} (hw : ∀ j, 0 < w j)
    (h : Fin d → ℝ) (u : ℝ) :
    brownFisherVar w h u = (∑ j : Fin d, brownGibbsProb w h u j * h j ^ 2) - (brownMeanSlope w h u) ^ 2 := by
  unfold brownFisherVar
  calc ∑ j : Fin d, brownGibbsProb w h u j * (h j - brownMeanSlope w h u) ^ 2
      = ∑ j : Fin d, (brownGibbsProb w h u j * h j ^ 2 -
          2 * brownMeanSlope w h u * (brownGibbsProb w h u j * h j) +
          (brownMeanSlope w h u) ^ 2 * brownGibbsProb w h u j) := by
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ j : Fin d, brownGibbsProb w h u j * h j ^ 2) -
          2 * brownMeanSlope w h u * (∑ j : Fin d, brownGibbsProb w h u j * h j) +
          (brownMeanSlope w h u) ^ 2 * (∑ j : Fin d, brownGibbsProb w h u j) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ j : Fin d, brownGibbsProb w h u j * h j ^ 2) - (brownMeanSlope w h u) ^ 2 := by
          rw [bm_gibbsProb_sum_one hd hw h u]
          change _ - 2 * brownMeanSlope w h u * brownMeanSlope w h u + (brownMeanSlope w h u) ^ 2 * 1 = _
          ring

/-- Exact second derivative `d/du brownMeanSlope w h u = brownFisherVar w h u` (`0` premises). -/
theorem bm_meanSlope_hasDerivAt_fisherVar {d : ℕ} (hd : 0 < d) {w : Fin d → ℝ} (hw : ∀ j, 0 < w j)
    (h : Fin d → ℝ) (u : ℝ) :
    HasDerivAt (brownMeanSlope w h) (brownFisherVar w h u) u := by
  let Z : ℝ → ℝ := fun t => ∑ i : Fin d, w i * Real.exp (h i * t)
  let N1 : ℝ → ℝ := fun t => ∑ j : Fin d, h j * (w j * Real.exp (h j * t))
  have hZ_pos : 0 < Z u :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _)) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hZ_deriv : HasDerivAt Z (N1 u) u :=
    HasDerivAt.fun_sum fun j _ => bm_term_hasDerivAt (w_j := w j) (h_j := h j) (u := u)
  have hN1_deriv : HasDerivAt N1 (∑ j : Fin d, h j ^ 2 * (w j * Real.exp (h j * u))) u := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d))) fun j _ =>
      (bm_term_hasDerivAt (w_j := w j) (h_j := h j) (u := u)).const_mul (h j)
    refine hsum.congr_deriv ?_
    refine Finset.sum_congr rfl fun j _ => by ring
  have hdiv := hN1_deriv.div hZ_deriv hZ_pos.ne'
  have hmean_eq : ∀ t : ℝ, N1 t / Z t = brownMeanSlope w h t := fun t => by
    unfold brownMeanSlope brownGibbsProb
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    change h j * (w j * Real.exp (h j * t)) / Z t = (w j * Real.exp (h j * t) / Z t) * h j
    ring
  have hderiv_eq :
      ((∑ j : Fin d, h j ^ 2 * (w j * Real.exp (h j * u))) * Z u - N1 u * N1 u) / Z u ^ 2 =
      brownFisherVar w h u := by
    rw [bm_fisherVar_eq_secondMoment hd hw h u]
    have h1 : (∑ j : Fin d, h j ^ 2 * (w j * Real.exp (h j * u))) / Z u =
        ∑ j : Fin d, brownGibbsProb w h u j * h j ^ 2 := by
      unfold brownGibbsProb
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      change h j ^ 2 * (w j * Real.exp (h j * u)) / Z u = (w j * Real.exp (h j * u) / Z u) * h j ^ 2
      ring
    have h2 : N1 u / Z u = brownMeanSlope w h u := hmean_eq u
    have hZ_ne : Z u ≠ 0 := hZ_pos.ne'
    have hpow : (∑ j : Fin d, h j ^ 2 * (w j * Real.exp (h j * u))) / Z u - (N1 u / Z u) ^ 2 =
        ((∑ j : Fin d, h j ^ 2 * (w j * Real.exp (h j * u))) * Z u - N1 u * N1 u) / Z u ^ 2 := by
      have hcomm : ∑ x : Fin d, h x ^ 2 * w x * Real.exp (h x * u) =
          ∑ x : Fin d, h x ^ 2 * w x * Real.exp (u * h x) :=
        Finset.sum_congr rfl fun x _ => by rw [mul_comm (h x) u]
      field_simp [hZ_ne]
      rw [hcomm]
      ring
    rw [← hpow, h1, h2]
  rw [hderiv_eq] at hdiv
  exact hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hmean_eq t).symm)

/-- Fisher variance is always non-negative and strictly positive whenever `h` takes two distinct values. -/
theorem bm_fisherVar_nonneg_and_strict {d : ℕ} (hd : 0 < d) {w : Fin d → ℝ} (hw : ∀ j, 0 < w j)
    (h : Fin d → ℝ) (u : ℝ) :
    0 ≤ brownFisherVar w h u ∧
    ((∃ j₁ j₂ : Fin d, h j₁ ≠ h j₂) → 0 < brownFisherVar w h u) := by
  have hnn : ∀ j : Fin d, 0 ≤ brownGibbsProb w h u j * (h j - brownMeanSlope w h u) ^ 2 := fun j =>
    mul_nonneg (bm_gibbsProb_pos hd hw h u j).le (sq_nonneg _)
  refine ⟨Finset.sum_nonneg fun j _ => hnn j, ?_⟩
  rintro ⟨j₁, j₂, hne⟩
  have hnot : (h j₁ - brownMeanSlope w h u) ≠ 0 ∨ (h j₂ - brownMeanSlope w h u) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hne (by linarith)
  rcases hnot with h1 | h2
  · have ht : 0 < brownGibbsProb w h u j₁ * (h j₁ - brownMeanSlope w h u) ^ 2 :=
      mul_pos (bm_gibbsProb_pos hd hw h u j₁) (sq_pos_of_ne_zero h1)
    exact lt_of_lt_of_le ht (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j₁))
  · have ht : 0 < brownGibbsProb w h u j₂ * (h j₂ - brownMeanSlope w h u) ^ 2 :=
      mul_pos (bm_gibbsProb_pos hd hw h u j₂) (sq_pos_of_ne_zero h2)
    exact lt_of_lt_of_le ht (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j₂))

/-! ## 3. Identification with `#476` Trace Geodesic & `#464` Supercritical Drift -/

/-- Exact trace-partition identification with `#476`'s `gmsSpectralCurve (gmsEsscherRoot w) h u`. -/
theorem bm_logPartition_eq_log_trace {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 < w j)
    (h : Fin d → ℝ) (u : ℝ) :
    brownLogPartition w h u = Real.log ((gmsSpectralCurve (gmsEsscherRoot w) h u).trace.re) := by
  unfold brownLogPartition
  rw [gms_diagonal_curve_trace (fun j => (hw j).le) h u]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Principal Declaration `#484` (`Track 69D`: `OAI/Analysis/BrownMeasure/LogDerivative`
Geodesic Log-Det Derivative, Exact Fisher-Variance Convexity, & `#476`/`#464` Supercritical Drift):** -/
theorem brown_measure_log_det_derivative_and_supercritical_variance :
    (∀ {d : ℕ} (L : Matrix (Fin d) (Fin d) ℂ), IsUnit L → ∀ (h : Fin d → ℝ) (u : ℝ),
      HasDerivAt (fun t : ℝ => Real.log (gmsSpectralCurve L h t).det.re) (∑ j : Fin d, h j) u) ∧
    (∀ {d : ℕ}, 0 < d → ∀ {w : Fin d → ℝ}, (∀ j, 0 < w j) → ∀ (h : Fin d → ℝ) (u : ℝ),
      HasDerivAt (brownLogPartition w h) (brownMeanSlope w h u) u ∧
      HasDerivAt (brownMeanSlope w h) (brownFisherVar w h u) u ∧
      0 ≤ brownFisherVar w h u ∧
      ((∃ j₁ j₂ : Fin d, h j₁ ≠ h j₂) → 0 < brownFisherVar w h u) ∧
      brownLogPartition w h u = Real.log ((gmsSpectralCurve (gmsEsscherRoot w) h u).trace.re)) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ∀ {N : ℕ}, 1 ≤ N → ∀ K : ℕ,
        (2 : ℝ) ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) * (u (N + K) : ℝ) ≤
          Real.exp ((1 / 3 : ℝ) * C) * (3 : ℝ) ^ K * (u N : ℝ)) := by
  refine ⟨bm_spectralCurve_log_det_hasDerivAt, ?_,
    geodesic_matrix_scaling_and_supercritical_trace_rigidity.2.2.2⟩
  intro d hd w hw h u
  refine ⟨bm_logPartition_hasDerivAt hd hw h u, bm_meanSlope_hasDerivAt_fisherVar hd hw h u,
    (bm_fisherVar_nonneg_and_strict hd hw h u).1,
    (bm_fisherVar_nonneg_and_strict hd hw h u).2,
    bm_logPartition_eq_log_trace hw h u⟩

end CollatzAnalytic.BrownMeasureLogDetDerivativeAndSupercriticalVarianceCore

-- APAF Bioinformatics | BrownMeasureLogDetDerivativeAndSupercriticalVarianceCore.lean | Approved | 2026-12-16
