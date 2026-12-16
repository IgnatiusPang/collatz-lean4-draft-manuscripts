/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.MeanInequalitiesPow
import CollatzAnalytic.EsscherTiltedRenewalAndSupercriticalAdelicDecayCore

/-!
# Geodesic Matrix Scaling & Supercritical Adelic Trace Rigidity (`#476`)

Resolves Track 68B (`OAI/Analysis/MatrixScaling/Geodesic` & `Bounds` clean-room positive-definite
geodesic scaling curves `gamma(u) = L * diagonal(exp(h j * u)) * L*`, exact linear `log det`,
geodesic trace convexity, trace-determinant AM-GM lower bound, and diagonal Esscher coupling to
`#470` and `#464`):
1. **Clean-Room `OAI/Analysis/MatrixScaling/Geodesic` (`0` Premises):**
   Defines `gmsSpectralCurve L h u`, proves `gms_spectralCurve_posDef`, `gms_spectralCurve_det`,
   and exact linear `gms_spectralCurve_log_det`.
2. **Geodesic Trace Convexity & Trace-Determinant AM-GM (`0` Premises):**
   For diagonal Esscher generators `w j > 0`, proves that the real trace along `gmsSpectralCurve`
   equals a convex exponential sum whose normalized value exceeds the geometric mean
   `(∏ j, w j)^(1/d) * exp((∑ j, h j) * u / d)`.
3. **Matrix-Valued Supercritical Renewal & Adelic Rigidity (`#470`, `#464`):**
   Identifies `#470`'s scalar Laplace partition function `esscherZ (Finset.range d) w u` with
   `(gmsSpectralCurve (diagonal sqrt w) (fun j => -(j : ℝ)) u).trace.re`, coupling matrix scaling
   directly to `#464`'s unconditional `exp(C / 3)` adelic height ceiling.
-/

namespace CollatzAnalytic.GeodesicMatrixScalingAndSupercriticalTraceRigidityCore

open scoped BigOperators Classical ComplexOrder
open Matrix
open CollatzAnalytic
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.AdelicProductFormulaAndMultiEpisodeHeightRigidityCore
open CollatzAnalytic.EsscherTiltedRenewalAndSupercriticalAdelicDecayCore

/-! ## 1. Clean-Room `OAI/Analysis/MatrixScaling/Geodesic` -/

/-- Positive-definite geodesic spectral curve `L * diag(exp(h_j u)) * L^*`. -/
noncomputable def gmsSpectralCurve {d : ℕ} (L : Matrix (Fin d) (Fin d) ℂ)
    (h : Fin d → ℝ) (u : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  L * Matrix.diagonal (fun j => (Real.exp (h j * u) : ℂ)) * L.conjTranspose

/-- Every invertible `L` defines a positive-definite curve `gmsSpectralCurve L h u` for all `u`. -/
theorem gms_spectralCurve_posDef {d : ℕ} (L : Matrix (Fin d) (Fin d) ℂ)
    (hL : IsUnit L) (h : Fin d → ℝ) (u : ℝ) :
    (gmsSpectralCurve L h u).PosDef := by
  have hd : (Matrix.diagonal (fun j => (Real.exp (h j * u) : ℂ))).PosDef :=
    Matrix.PosDef.diagonal fun j => by exact_mod_cast Real.exp_pos (h j * u)
  exact hL.posDef_star_right_conjugate_iff.mpr hd

/-- Exact real determinant formula `(gmsSpectralCurve L h u).det.re = normSq(det L) * exp((∑ h) * u)`. -/
theorem gms_spectralCurve_det {d : ℕ} (L : Matrix (Fin d) (Fin d) ℂ)
    (h : Fin d → ℝ) (u : ℝ) :
    (gmsSpectralCurve L h u).det.re =
      Complex.normSq L.det * Real.exp ((∑ j, h j) * u) := by
  unfold gmsSpectralCurve
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_conjTranspose]
  have hp : (∏ j : Fin d, (Real.exp (h j * u) : ℂ)) =
      (Real.exp ((∑ j : Fin d, h j) * u) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.sum_mul]
  rw [hp]
  have he : L.det * (Real.exp ((∑ j, h j) * u) : ℂ) * star L.det =
      (Complex.normSq L.det : ℂ) * (Real.exp ((∑ j, h j) * u) : ℂ) := by
    rw [Complex.star_def, ← Complex.mul_conj]
    ring
  rw [he, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Exact linear log-determinant along a scaling geodesic. -/
theorem gms_spectralCurve_log_det {d : ℕ} (L : Matrix (Fin d) (Fin d) ℂ)
    (hL : IsUnit L) (h : Fin d → ℝ) (u : ℝ) :
    Real.log (gmsSpectralCurve L h u).det.re =
      Real.log (Complex.normSq L.det) + (∑ j, h j) * u := by
  rw [gms_spectralCurve_det, Real.log_mul _ (ne_of_gt (Real.exp_pos _)), Real.log_exp]
  exact ne_of_gt (Complex.normSq_pos.mpr (hL.map Matrix.detMonoidHom).ne_zero)

/-! ## 2. Diagonal Esscher Trace, Geodesic Convexity, & AM-GM Rigidity -/

/-- Real-diagonal generator `L = diag(sqrt(w_j))`. -/
noncomputable def gmsEsscherRoot {d : ℕ} (w : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun j => (Real.sqrt (w j) : ℂ))

lemma gms_esscherRoot_isUnit {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 < w j) :
    IsUnit (gmsEsscherRoot w) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [gmsEsscherRoot, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hw j)))

lemma gms_diagonal_curve_trace {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 ≤ w j)
    (h : Fin d → ℝ) (u : ℝ) :
    (gmsSpectralCurve (gmsEsscherRoot w) h u).trace.re =
      ∑ j : Fin d, Real.exp (h j * u) * w j := by
  unfold gmsSpectralCurve gmsEsscherRoot
  have hct : (Matrix.diagonal (fun j : Fin d => (Real.sqrt (w j) : ℂ))).conjTranspose =
      Matrix.diagonal (fun j : Fin d => (Real.sqrt (w j) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  rw [hct, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hre : ((Real.sqrt (w j) : ℂ) * (Real.exp (h j * u) : ℂ) * (Real.sqrt (w j) : ℂ)).re =
      Real.exp (h j * u) * (Real.sqrt (w j) * Real.sqrt (w j)) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [hre, Real.mul_self_sqrt (hw j)]

/-- Geodesic convexity of weighted exponential trace sums along `[0, 1]`. -/
theorem gms_exponential_trace_convex {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 ≤ w j)
    (h : Fin d → ℝ) {u₁ u₂ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ j : Fin d, Real.exp (h j * ((1 - t) * u₁ + t * u₂)) * w j ≤
      (1 - t) * (∑ j : Fin d, Real.exp (h j * u₁) * w j) +
        t * (∑ j : Fin d, Real.exp (h j * u₂) * w j) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hexp_conv := convexOn_exp.2 (Set.mem_univ (h j * u₁)) (Set.mem_univ (h j * u₂))
    (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul] at hexp_conv
  have harg : (1 - t) * (h j * u₁) + t * (h j * u₂) = h j * ((1 - t) * u₁ + t * u₂) := by ring
  rw [harg] at hexp_conv
  have hscaled := mul_le_mul_of_nonneg_right hexp_conv (hw j)
  simpa [add_mul, mul_assoc] using hscaled

/-- **Trace-Determinant Geodesic AM-GM Lower Bound (`0` Premises):**
For `d ≥ 1` and `w_j > 0`, the average eigenvalue `trace(gamma(u)) / d` bounds the `d`-th root of
`det(gamma(u)) = (∏ w_j) * exp((∑ h_j) u)` from below. -/
theorem gms_trace_det_amgm_lower_bound {d : ℕ} (hd : 0 < d) {w : Fin d → ℝ}
    (hw : ∀ j, 0 < w j) (h : Fin d → ℝ) (u : ℝ) :
    ((∏ j : Fin d, w j) * Real.exp ((∑ j : Fin d, h j) * u)) ^ ((1 : ℝ) / (d : ℝ)) ≤
      (gmsSpectralCurve (gmsEsscherRoot w) h u).trace.re / (d : ℝ) := by
  rw [gms_diagonal_curve_trace (fun j => (hw j).le) h u]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let wt : Fin d → ℝ := fun _ => (1 : ℝ) / (d : ℝ)
  have hwt_nn : ∀ j ∈ (Finset.univ : Finset (Fin d)), 0 ≤ wt j := fun _ _ => by positivity
  have hwt_sum : ∑ j : Fin d, wt j = 1 := by
    simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']
  have hz_nn : ∀ j ∈ (Finset.univ : Finset (Fin d)), 0 ≤ Real.exp (h j * u) * w j :=
    fun j _ => mul_nonneg (Real.exp_pos _).le (hw j).le
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ wt
    (fun j => Real.exp (h j * u) * w j) hwt_nn hwt_sum hz_nn
  have hprod_rpow : ∀ (s : Finset (Fin d)) (f : Fin d → ℝ), (∀ j ∈ s, 0 ≤ f j) →
      (∏ j ∈ s, f j) ^ ((1 : ℝ) / (d : ℝ)) = ∏ j ∈ s, (f j) ^ ((1 : ℝ) / (d : ℝ)) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)),
          ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
  have hlhs : ∏ j : Fin d, (Real.exp (h j * u) * w j) ^ wt j =
      ((∏ j : Fin d, w j) * Real.exp ((∑ j : Fin d, h j) * u)) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hprod_nn : ∏ j : Fin d, Real.exp (h j * u) * w j =
        (∏ j : Fin d, w j) * Real.exp ((∑ j : Fin d, h j) * u) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_mul, mul_comm]
    rw [← hprod_nn, hprod_rpow Finset.univ _ (fun j _ => mul_nonneg (Real.exp_pos _).le (hw j).le)]
  have hrhs : ∑ j : Fin d, wt j * (Real.exp (h j * u) * w j) =
      (∑ j : Fin d, Real.exp (h j * u) * w j) / (d : ℝ) := by
    simp only [wt]
    rw [← Finset.mul_sum]
    ring
  rw [hlhs, hrhs] at hamgm
  exact hamgm

/-! ## 3. Identification with `#470` Esscher Tilt & `#464` Supercritical Drift -/

/-- Exact trace identification with `#470`'s scalar Esscher partition function `esscherZ`. -/
theorem gms_esscher_trace_eq_esscherZ (d : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (u : ℝ) :
    (gmsSpectralCurve (gmsEsscherRoot fun j : Fin d => w j) (fun j : Fin d => -(j : ℝ)) u).trace.re =
      esscherZ (Finset.range d) w u := by
  rw [gms_diagonal_curve_trace (fun j => hw j)]
  unfold esscherZ
  rw [← Fin.sum_univ_eq_sum_range (fun j => Real.exp (-u * (j : ℝ)) * w j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show -(j : ℝ) * u = -u * (j : ℝ) by ring]

/-- **Unified Track 68B Principal Theorem (`#476`):**
Combines (1) clean-room `OAI/Analysis/MatrixScaling/Geodesic` positive-definite curves,
determinants, and linear log-determinant (`gms_spectralCurve_posDef`, `gms_spectralCurve_log_det`),
(2) diagonal Esscher trace convexity and `trace(gamma(u)) / d ≥ det(gamma(u))^(1/d)` AM-GM
rigidity, (3) exact trace identification with `#470`'s `esscherZ`, and (4) `#464`'s unconditional
`exp(C / 3)` supercritical multi-valley drift ceiling. -/
theorem geodesic_matrix_scaling_and_supercritical_trace_rigidity :
    (∀ {d : ℕ} (L : Matrix (Fin d) (Fin d) ℂ), IsUnit L → ∀ (h : Fin d → ℝ) (u : ℝ),
      (gmsSpectralCurve L h u).PosDef ∧
      Real.log (gmsSpectralCurve L h u).det.re =
        Real.log (Complex.normSq L.det) + (∑ j, h j) * u) ∧
    (∀ {d : ℕ}, 0 < d → ∀ {w : Fin d → ℝ}, (∀ j, 0 < w j) → ∀ (h : Fin d → ℝ) (u : ℝ),
      ((∏ j : Fin d, w j) * Real.exp ((∑ j : Fin d, h j) * u)) ^ ((1 : ℝ) / (d : ℝ)) ≤
        (gmsSpectralCurve (gmsEsscherRoot w) h u).trace.re / (d : ℝ)) ∧
    (∀ (d : ℕ) (w : ℕ → ℝ), (∀ j, 0 ≤ w j) → ∀ u : ℝ,
      (gmsSpectralCurve (gmsEsscherRoot fun j : Fin d => w j) (fun j : Fin d => -(j : ℝ)) u).trace.re =
        esscherZ (Finset.range d) w u) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ∀ {N : ℕ}, 1 ≤ N → ∀ K : ℕ,
        (2 : ℝ) ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) * (u (N + K) : ℝ) ≤
          Real.exp ((1 / 3 : ℝ) * C) * (3 : ℝ) ^ K * (u N : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d L hL h u
    exact ⟨gms_spectralCurve_posDef L hL h u, gms_spectralCurve_log_det L hL h u⟩
  · intro d hd w hw h u
    exact gms_trace_det_amgm_lower_bound hd hw h u
  · exact gms_esscher_trace_eq_esscherZ
  · exact esscher_tilted_renewal_and_supercritical_adelic_decay.2.2.2.2

end CollatzAnalytic.GeodesicMatrixScalingAndSupercriticalTraceRigidityCore
