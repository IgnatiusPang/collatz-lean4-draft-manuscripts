/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import InvariantFilterSoundness.NewmanQuotientCycleRigidity
import InvariantFilterSoundness.SzegoMahlerPolyCore

/-!
# Szegő–Smyth Circle-Average & Quadratic Factor Bounds (`SzegoMahlerParsevalBounds`)

Circle-average upper/lower bounds, roots-of-unity symmetric factorisation, and quadratic factor
log-Mahler integration bounds (`quadFactor_circleAverage_eq_two_smyth`).
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial Real Complex MeasureTheory

lemma circleIntegrable_posLog_norm_add_one :
    CircleIntegrable (fun z : ℂ => Real.posLog ‖z + 1‖) 0 1 := by
  rw [CircleIntegrable]
  have hcont : Continuous (fun θ : ℝ => Real.posLog ‖circleMap 0 1 θ + 1‖) := by
    fun_prop
  exact hcont.intervalIntegrable 0 (2 * Real.pi)

lemma charPolyC_logMahler_upper {S m : ℕ} (_hmS : m < S) :
    (charPolyC S m).logMahlerMeasure ≤ Real.log 2 + (m : ℝ) * smythConstant := by
  rw [Polynomial.logMahlerMeasure_def]
  have hle_pt : ∀ z ∈ Metric.sphere (0 : ℂ) |1|,
      Real.log ‖(charPolyC S m).eval z‖ ≤ Real.log 2 + (m : ℝ) * Real.posLog ‖z + 1‖ := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right, abs_one] at hz
    have hbd : ‖(charPolyC S m).eval z‖ ≤ 2 * (max 1 ‖z + 1‖) ^ m := by
      rw [charPolyC_eq]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_one]
      calc ‖z ^ S - (z + 1) ^ m‖ ≤ ‖z ^ S‖ + ‖(z + 1) ^ m‖ := norm_sub_le _ _
        _ = 1 + ‖z + 1‖ ^ m := by rw [norm_pow, hz, one_pow, norm_pow]
        _ ≤ (max 1 ‖z + 1‖) ^ m + (max 1 ‖z + 1‖) ^ m := by
          gcongr
          · exact one_le_pow₀ (le_max_left 1 _)
          · exact le_max_right 1 _
        _ = 2 * (max 1 ‖z + 1‖) ^ m := by ring
    by_cases h0 : (charPolyC S m).eval z = 0
    · rw [h0, norm_zero, Real.log_zero]
      exact add_nonneg (Real.log_nonneg (by norm_num))
        (mul_nonneg (Nat.cast_nonneg m) (Real.posLog_nonneg))
    · have hpos : 0 < ‖(charPolyC S m).eval z‖ := norm_pos_iff.mpr h0
      have hmax_pos : 0 < max 1 ‖z + 1‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      calc Real.log ‖(charPolyC S m).eval z‖
          ≤ Real.log (2 * (max 1 ‖z + 1‖) ^ m) := Real.log_le_log hpos hbd
        _ = Real.log 2 + (m : ℝ) * Real.log (max 1 ‖z + 1‖) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        _ = Real.log 2 + (m : ℝ) * Real.posLog ‖z + 1‖ := by
          rw [Real.posLog_eq_log_max_one (norm_nonneg _)]
  have hint_l : CircleIntegrable (fun z : ℂ => Real.log ‖(charPolyC S m).eval z‖) 0 1 := by
    unfold CircleIntegrable
    exact (charPolyC S m).intervalIntegrable_mahlerMeasure
  have hint_sm : CircleIntegrable (fun z : ℂ => (m : ℝ) * Real.posLog ‖z + 1‖) 0 1 := by
    unfold CircleIntegrable
    have hci : IntervalIntegrable (fun θ => Real.posLog ‖circleMap 0 1 θ + 1‖) volume 0 (2 * Real.pi) :=
      circleIntegrable_posLog_norm_add_one
    exact hci.const_mul (m : ℝ)
  have hint_r : CircleIntegrable (fun z : ℂ => Real.log 2 + (m : ℝ) * Real.posLog ‖z + 1‖) 0 1 :=
    (circleIntegrable_const (Real.log 2) 0 1).add hint_sm
  have hmono := Real.circleAverage_mono hint_l hint_r hle_pt
  refine hmono.trans_eq ?_
  have hadd := Real.circleAverage_fun_add (circleIntegrable_const (Real.log 2) 0 1) hint_sm
  have hsm : Real.circleAverage (fun z : ℂ => (m : ℝ) * Real.posLog ‖z + 1‖) 0 1 =
      (m : ℝ) * smythConstant := by
    unfold smythConstant
    rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    ring
  calc Real.circleAverage (fun z : ℂ => Real.log 2 + (m : ℝ) * Real.posLog ‖z + 1‖) 0 1
      = Real.circleAverage (fun _ : ℂ => Real.log 2) 0 1 +
          Real.circleAverage (fun z : ℂ => (m : ℝ) * Real.posLog ‖z + 1‖) 0 1 := hadd
    _ = Real.log 2 + (m : ℝ) * smythConstant := by
        rw [Real.circleAverage_const, hsm]

private lemma unit_circle_norm_add_one_sq {z : ℂ} (hz : ‖z‖ = 1) :
    ((‖z + 1‖ ^ 2 : ℝ) : ℂ) = z⁻¹ * (z + 1) ^ 2 := by
  have hz_ne0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hstar : star z = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    have hm : z * star z = ↑(Complex.normSq z) := Complex.mul_conj z
    rw [hm, Complex.normSq_eq_norm_sq, hz, one_pow]
    simp
  have hns : ((‖z + 1‖ ^ 2 : ℝ) : ℂ) = (z + 1) * star (z + 1) := by
    have hm := Complex.mul_conj (z + 1)
    rw [Complex.normSq_eq_norm_sq] at hm
    exact hm.symm
  rw [hns, star_add, star_one, hstar]
  field_simp [hz_ne0]
  ring

private lemma unit_circle_sub_char_bound {S m : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖((Polynomial.X + 1 : Polynomial ℂ) ^ (2 * m) - Polynomial.X ^ m).eval z‖ ≤
      ‖(charPolyC S m).eval z‖ * (2 * (max 1 ‖z + 1‖) ^ m) := by
  have hz_ne0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hnorm_sq : ((‖z + 1‖ ^ 2 : ℝ) : ℂ) = z⁻¹ * (z + 1) ^ 2 := unit_circle_norm_add_one_sq hz
  have hpow2m : ((‖z + 1‖ ^ (2 * m) : ℝ) : ℂ) = (z⁻¹) ^ m * (z + 1) ^ (2 * m) := by
    calc ((‖z + 1‖ ^ (2 * m) : ℝ) : ℂ)
        = (((‖z + 1‖ ^ 2 : ℝ) ^ m : ℝ) : ℂ) := by rw [← pow_mul, mul_comm 2 m]
      _ = ((‖z + 1‖ ^ 2 : ℝ) : ℂ) ^ m := by push_cast; rfl
      _ = (z⁻¹ * (z + 1) ^ 2) ^ m := by rw [hnorm_sq]
      _ = (z⁻¹) ^ m * (z + 1) ^ (2 * m) := by rw [mul_pow, ← pow_mul, mul_comm 2 m]
  have hid_eq : (z + 1) ^ (2 * m) - z ^ m = z ^ m * (((‖z + 1‖ ^ (2 * m) : ℝ) : ℂ) - 1) := by
    rw [hpow2m]
    have hinv : z ^ m * (z⁻¹) ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz_ne0, one_pow]
    calc (z + 1) ^ (2 * m) - z ^ m
        = (z ^ m * (z⁻¹) ^ m) * (z + 1) ^ (2 * m) - z ^ m := by rw [hinv, one_mul]
      _ = z ^ m * ((z⁻¹) ^ m * (z + 1) ^ (2 * m) - 1) := by ring
  have hnorm_exact : ‖(z + 1) ^ (2 * m) - z ^ m‖ = |‖z + 1‖ ^ (2 * m) - 1| := by
    rw [hid_eq, norm_mul, norm_pow, hz, one_pow, one_mul]
    exact_mod_cast Complex.norm_real (‖z + 1‖ ^ (2 * m) - 1)
  have hdiff_sq : |‖z + 1‖ ^ (2 * m) - 1| = |‖z + 1‖ ^ m - 1| * (‖z + 1‖ ^ m + 1) := by
    have hp : 0 ≤ ‖z + 1‖ ^ m + 1 := by positivity
    rw [show ‖z + 1‖ ^ (2 * m) - 1 = (‖z + 1‖ ^ m - 1) * (‖z + 1‖ ^ m + 1) by
      rw [mul_comm 2 m, pow_mul]; ring, abs_mul, abs_of_nonneg hp]
  have htri : |‖z + 1‖ ^ m - 1| ≤ ‖z ^ S - (z + 1) ^ m‖ := by
    have habs : |‖(z + 1) ^ m‖ - ‖z ^ S‖| ≤ ‖(z + 1) ^ m - z ^ S‖ :=
      abs_norm_sub_norm_le ((z + 1) ^ m) (z ^ S)
    rw [norm_pow, norm_pow, hz, one_pow, norm_sub_rev] at habs
    exact habs
  have hfac2 : ‖z + 1‖ ^ m + 1 ≤ 2 * (max 1 ‖z + 1‖) ^ m := by
    calc ‖z + 1‖ ^ m + 1 ≤ (max 1 ‖z + 1‖) ^ m + (max 1 ‖z + 1‖) ^ m := by
          gcongr
          · exact le_max_right 1 _
          · exact one_le_pow₀ (le_max_left 1 _)
      _ = 2 * (max 1 ‖z + 1‖) ^ m := by ring
  rw [charPolyC_eq]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  rw [hnorm_exact, hdiff_sq]
  exact mul_le_mul htri hfac2 (by positivity) (norm_nonneg _)

lemma logMahler_char_lower_via_sym {S m : ℕ} (hm : 1 ≤ m) (hmS : m < S) :
    ((Polynomial.X + 1 : Polynomial ℂ) ^ (2 * m) - Polynomial.X ^ m).logMahlerMeasure ≤
      (charPolyC S m).logMahlerMeasure + Real.log 2 + (m : ℝ) * smythConstant := by
  let Q : Polynomial ℂ := (Polynomial.X + 1) ^ (2 * m) - Polynomial.X ^ m
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (-1 : ℂ)) h0
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_zero, neg_add_cancel] at hev
    rw [zero_pow (by omega : 2 * m ≠ 0), zero_sub, neg_eq_zero] at hev
    exact pow_ne_zero m (by norm_num) hev
  rw [Polynomial.logMahlerMeasure_def, Polynomial.logMahlerMeasure_def]
  have hf_sum_int : IntervalIntegrable
      (fun θ : ℝ => Real.log ‖(charPolyC S m).eval (circleMap 0 1 θ)‖ + Real.log 2 +
        (m : ℝ) * Real.posLog ‖circleMap 0 1 θ + 1‖) volume 0 (2 * Real.pi) := by
    have h1 : IntervalIntegrable (fun θ => Real.log ‖(charPolyC S m).eval (circleMap 0 1 θ)‖)
        volume 0 (2 * Real.pi) := (charPolyC S m).intervalIntegrable_mahlerMeasure
    have h2 : IntervalIntegrable (fun _ : ℝ => Real.log 2) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have h3 : IntervalIntegrable (fun θ => (m : ℝ) * Real.posLog ‖circleMap 0 1 θ + 1‖)
        volume 0 (2 * Real.pi) := by
      have hci : IntervalIntegrable (fun θ => Real.posLog ‖circleMap 0 1 θ + 1‖)
          volume 0 (2 * Real.pi) := circleIntegrable_posLog_norm_add_one
      exact hci.const_mul (m : ℝ)
    exact (h1.add h2).add h3
  have hae : ∀ᵐ θ : ℝ ∂volume.restrict (Set.uIoc 0 (2 * Real.pi)),
      Real.log ‖Q.eval (circleMap 0 1 θ)‖ ≤
        Real.log ‖(charPolyC S m).eval (circleMap 0 1 θ)‖ + Real.log 2 +
          (m : ℝ) * Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    have hnz_P : ∀ᵐ θ : ℝ ∂volume.restrict (Set.uIoc 0 (2 * Real.pi)),
        0 < ‖(charPolyC S m).eval (circleMap 0 1 θ)‖ := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      refine Set.Finite.measure_zero ?_ _
      simp only [norm_pos_iff, ne_eq, Set.compl_ofPred, Classical.not_imp, Decidable.not_not]
      refine Set.Finite.of_finite_image (f := circleMap 0 1)
        ((charPolyC S m).roots.finite_toSet.subset ?_) ?_
      · rintro z ⟨θ, ⟨_, hev⟩, rfl⟩
        exact (Polynomial.mem_roots (charPolyC_ne_zero hmS)).mpr hev
      · rw [Set.ofPred_and]
        exact (injOn_circleMap_of_abs_sub_le one_ne_zero (by simp)).mono Set.inter_subset_left
    have hnz_Q : ∀ᵐ θ : ℝ ∂volume.restrict (Set.uIoc 0 (2 * Real.pi)),
        0 < ‖Q.eval (circleMap 0 1 θ)‖ := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      refine Set.Finite.measure_zero ?_ _
      simp only [norm_pos_iff, ne_eq, Set.compl_ofPred, Classical.not_imp, Decidable.not_not]
      refine Set.Finite.of_finite_image (f := circleMap 0 1)
        (Q.roots.finite_toSet.subset ?_) ?_
      · rintro z ⟨θ, ⟨_, hev⟩, rfl⟩
        exact (Polynomial.mem_roots hQ_ne).mpr hev
      · rw [Set.ofPred_and]
        exact (injOn_circleMap_of_abs_sub_le one_ne_zero (by simp)).mono Set.inter_subset_left
    filter_upwards [hnz_P, hnz_Q] with θ hθ_P hθ_Q
    have hnorm1 : ‖circleMap 0 1 θ‖ = 1 := by simp
    have hbd := unit_circle_sub_char_bound (S := S) (m := m) hnorm1
    have hmax_pos : 0 < max 1 ‖circleMap 0 1 θ + 1‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    calc Real.log ‖Q.eval (circleMap 0 1 θ)‖
        ≤ Real.log (‖(charPolyC S m).eval (circleMap 0 1 θ)‖ *
            (2 * (max 1 ‖circleMap 0 1 θ + 1‖) ^ m)) :=
          Real.log_le_log hθ_Q hbd
      _ = Real.log ‖(charPolyC S m).eval (circleMap 0 1 θ)‖ + Real.log 2 +
            (m : ℝ) * Real.posLog ‖circleMap 0 1 θ + 1‖ := by
          rw [Real.log_mul hθ_P.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.posLog_eq_log_max_one (norm_nonneg _)]
          ring
  have hae_icc : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Icc 0 (2 * Real.pi)),
      Real.log ‖Q.eval (circleMap 0 1 θ)‖ ≤
        Real.log ‖(charPolyC S m).eval (circleMap 0 1 θ)‖ + Real.log 2 +
          (m : ℝ) * Real.posLog ‖circleMap 0 1 θ + 1‖ := by
    rw [ae_restrict_iff' measurableSet_uIoc] at hae
    rw [ae_restrict_iff' measurableSet_Icc]
    have hzero : volume ({(0 : ℝ)} : Set ℝ) = 0 := volume_singleton
    have hnz0 : ∀ᵐ θ : ℝ ∂volume, θ ≠ 0 := ae_iff.mpr (by simp [hzero])
    filter_upwards [hae, hnz0] with θ hθ hθ0 hmem
    apply hθ
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hθ0), hmem.2⟩
  rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
  have hpi_inv : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_ae_restrict (by positivity) Q.intervalIntegrable_mahlerMeasure hf_sum_int hae_icc)
    hpi_inv) (le_of_eq ?_)
  have hrew_int : ∫ θ in (0 : ℝ)..2 * Real.pi,
      (Real.log ‖(charPolyC S m).eval (circleMap 0 1 θ)‖ + Real.log 2 +
        (m : ℝ) * Real.posLog ‖circleMap 0 1 θ + 1‖) =
      (∫ θ in (0 : ℝ)..2 * Real.pi, Real.log ‖(charPolyC S m).eval (circleMap 0 1 θ)‖) +
        ((∫ _θ in (0 : ℝ)..2 * Real.pi, Real.log 2) +
          (m : ℝ) * ∫ θ in (0 : ℝ)..2 * Real.pi, Real.posLog ‖circleMap 0 1 θ + 1‖) := by
    have hadd1 : IntervalIntegrable (fun θ => Real.log ‖(charPolyC S m).eval (circleMap 0 1 θ)‖)
        volume 0 (2 * Real.pi) := (charPolyC S m).intervalIntegrable_mahlerMeasure
    have hadd2 : IntervalIntegrable (fun _ : ℝ => Real.log 2) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hadd3 : IntervalIntegrable (fun θ => (m : ℝ) * Real.posLog ‖circleMap 0 1 θ + 1‖)
        volume 0 (2 * Real.pi) := by
      have hci : IntervalIntegrable (fun θ => Real.posLog ‖circleMap 0 1 θ + 1‖)
          volume 0 (2 * Real.pi) := circleIntegrable_posLog_norm_add_one
      exact hci.const_mul (m : ℝ)
    simp_rw [add_assoc]
    rw [intervalIntegral.integral_add hadd1 (hadd2.add hadd3),
      intervalIntegral.integral_add hadd2 hadd3,
      intervalIntegral.integral_const_mul]
  rw [hrew_int, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h2pi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  unfold smythConstant
  rw [Real.circleAverage_def, smul_eq_mul]
  field_simp [h2pi_ne]
  ring

lemma roots_of_unity_prod_sym_X {m : ℕ} (hm : 1 ≤ m) :
    ((Polynomial.X + 1 : Polynomial ℂ) ^ (2 * m) - Polynomial.X ^ m) =
      ∏ r ∈ Finset.range m,
        ((Polynomial.X + 1 : Polynomial ℂ) ^ 2 -
          Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))) * Polynomial.X) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ_pow : ζ ^ m = 1 := by
    rw [← Complex.exp_nat_mul]
    have hmul : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hm_ne]
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hζ_prim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega : m ≠ 0)
  have hsplit_X : (Polynomial.X : Polynomial ℂ) ^ m - 1 =
      ∏ r ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ r)) := by
    have hroots : ((Polynomial.X : Polynomial ℂ) ^ m - 1).roots =
        (Finset.range m).val.map (fun r => ζ ^ r) := by
      have hne : (Polynomial.X : Polynomial ℂ) ^ m - 1 ≠ 0 := by
        intro h0
        have hev := congrArg (Polynomial.eval 0) h0
        simp [zero_pow (by omega : m ≠ 0)] at hev
      have hsub : ((Finset.range m).val.map (fun r => ζ ^ r)) ≤
          ((Polynomial.X : Polynomial ℂ) ^ m - 1).roots := by
        rw [Multiset.le_iff_subset]
        · intro w hw
          rw [Multiset.mem_map] at hw
          rcases hw with ⟨r, _, rfl⟩
          rw [Polynomial.mem_roots hne, Polynomial.IsRoot]
          simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
          rw [← pow_mul, mul_comm r m, pow_mul, hζ_pow, one_pow, sub_self]
        · rw [Multiset.nodup_map_iff_inj_on (Finset.range m).nodup]
          intro a ha b hb hab
          have ha' : a < m := Finset.mem_range.mp (Finset.mem_val.mp ha)
          have hb' : b < m := Finset.mem_range.mp (Finset.mem_val.mp hb)
          exact hζ_prim.pow_inj ha' hb' hab
      have hcard_le : ((Polynomial.X : Polynomial ℂ) ^ m - 1).roots.card ≤ m := by
        have hd : ((Polynomial.X : Polynomial ℂ) ^ m - 1).natDegree ≤ m := by
          simpa using Polynomial.natDegree_sub_le (Polynomial.X ^ m : Polynomial ℂ) 1
        exact le_trans (Polynomial.card_roots' _) hd
      exact (Multiset.eq_of_le_of_card_le hsub (by simpa using hcard_le)).symm
    have hmon : ((Polynomial.X : Polynomial ℂ) ^ m - 1).Monic :=
      Polynomial.monic_X_pow_sub_C 1 (by omega)
    have hsp := (IsAlgClosed.splits ((Polynomial.X : Polynomial ℂ) ^ m - 1)).eq_prod_roots
    rw [hmon.leadingCoeff, Polynomial.C_1, one_mul, hroots, Multiset.map_map] at hsp
    simpa [Finset.prod_eq_multiset_prod, Function.comp_def] using hsp
  apply Polynomial.funext
  intro z
  have hpow_m : ∀ r : ℕ, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) = ζ ^ r := by
    intro r
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, hpow_m]
  by_cases hz0 : z = 0
  · subst hz0
    simp [zero_pow (by omega : m ≠ 0)]
  · have hev := congrArg (Polynomial.eval ((z + 1) ^ 2 / z)) hsplit_X
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at hev
    calc (z + 1) ^ (2 * m) - z ^ m
        = z ^ m * (((z + 1) ^ 2 / z) ^ m - 1) := by
          rw [div_pow, ← pow_mul, mul_comm 2 m, mul_sub, mul_one,
            mul_div_cancel₀ _ (pow_ne_zero m hz0)]
      _ = z ^ m * ∏ r ∈ Finset.range m, ((z + 1) ^ 2 / z - ζ ^ r) := by rw [hev]
      _ = (∏ _r ∈ Finset.range m, z) * ∏ r ∈ Finset.range m, ((z + 1) ^ 2 / z - ζ ^ r) := by
          rw [Finset.prod_const, Finset.card_range]
      _ = ∏ r ∈ Finset.range m, (z * ((z + 1) ^ 2 / z - ζ ^ r)) := by
          rw [← Finset.prod_mul_distrib]
      _ = ∏ r ∈ Finset.range m, ((z + 1) ^ 2 - ζ ^ r * z) := by
          refine Finset.prod_congr rfl ?_
          intro r _
          rw [mul_sub, mul_div_cancel₀ _ hz0]
          ring

noncomputable def quadFactor (φ : ℝ) : Polynomial ℂ :=
  (Polynomial.X + 1) ^ 2 - Polynomial.C (Complex.exp (Complex.I * φ)) * Polynomial.X

lemma quadFactor_ne_zero (φ : ℝ) : quadFactor φ ≠ 0 := by
  intro h0
  have hev := congrArg (Polynomial.eval 0) h0
  simp [quadFactor] at hev

lemma quadFactor_monic (φ : ℝ) : (quadFactor φ).Monic := by
  unfold quadFactor
  have h1 : ((Polynomial.X + 1 : Polynomial ℂ) ^ 2 -
      Polynomial.C (Complex.exp (Complex.I * φ)) * Polynomial.X) =
      Polynomial.X ^ 2 +
        (Polynomial.C (2 - Complex.exp (Complex.I * φ)) * Polynomial.X + 1) := by
    simp only [Polynomial.C_sub, Polynomial.C_ofNat]
    ring
  rw [h1]
  apply Polynomial.monic_X_pow_add
  have hdeg : (Polynomial.C (2 - Complex.exp (Complex.I * φ)) * Polynomial.X + 1 : Polynomial ℂ).degree < 2 := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (by norm_num))
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    exact lt_of_le_of_lt (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) (by norm_num)
  simpa using hdeg

lemma quadFactor_mahlerMeasure_formula (φ : ℝ) :
    (quadFactor φ).mahlerMeasure + ((quadFactor φ).mahlerMeasure)⁻¹ =
      (1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2 := by
  have hdeg2 : (quadFactor φ).roots.card = 2 := by
    have hd : (quadFactor φ).natDegree = 2 := by
      have h1 : quadFactor φ = Polynomial.X ^ 2 +
          (Polynomial.C (2 - Complex.exp (Complex.I * φ)) * Polynomial.X + 1) := by
        unfold quadFactor; simp only [Polynomial.C_sub, Polynomial.C_ofNat]; ring
      rw [h1]
      have hdeg : (Polynomial.C (2 - Complex.exp (Complex.I * φ)) * Polynomial.X + 1 : Polynomial ℂ).degree <
          (Polynomial.X ^ 2 : Polynomial ℂ).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (by norm_num))
        exact lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
          (lt_of_le_of_lt (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) (by norm_num))
      exact Polynomial.natDegree_eq_of_degree_eq_some
        (by rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg, Polynomial.degree_X_pow])
    rw [← hd]
    exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (quadFactor φ))
  obtain ⟨r1, r2, hr⟩ := Multiset.card_eq_two.mp hdeg2
  have hfac := (IsAlgClosed.splits (quadFactor φ)).eq_prod_roots
  rw [(quadFactor_monic φ).leadingCoeff, Polynomial.C_1, one_mul, hr] at hfac
  have hcoeff_id : quadFactor φ =
      Polynomial.X ^ 2 + Polynomial.C (2 - Complex.exp (Complex.I * φ)) * Polynomial.X + 1 := by
    unfold quadFactor; simp only [Polynomial.C_sub, Polynomial.C_ofNat]; ring
  have hprod_fac : (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) =
      Polynomial.X ^ 2 + Polynomial.C (-(r1 + r2)) * Polynomial.X + Polynomial.C (r1 * r2) := by
    simp only [Polynomial.C_neg, Polynomial.C_add, Polynomial.C_mul]
    ring
  have hfac2 : quadFactor φ = (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) := by
    rw [hfac]
    simp [Multiset.insert_eq_cons]
  have hev0 := congrArg (Polynomial.eval (0 : ℂ)) hfac2
  have hevm1 := congrArg (Polynomial.eval (-1 : ℂ)) hfac2
  have hprod_r : r1 * r2 = 1 := by
    have hq0 : (quadFactor φ).eval 0 = 1 := by simp [quadFactor]
    rw [hq0] at hev0
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub, neg_mul_neg] at hev0
    exact hev0.symm
  have hsum_r : r1 + r2 = -(2 - Complex.exp (Complex.I * φ)) := by
    have hqm1 : (quadFactor φ).eval (-1) = Complex.exp (Complex.I * φ) := by
      simp [quadFactor]
    rw [hqm1] at hevm1
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hevm1
    have hexp : (-1 - r1) * (-1 - r2) = 1 + (r1 + r2) + r1 * r2 := by ring
    rw [hexp, hprod_r] at hevm1
    linear_combination -hevm1
  have hnorm_prod : ‖r1‖ * ‖r2‖ = 1 := by
    rw [← norm_mul, hprod_r, norm_one]
  have hR_eq : (quadFactor φ).mahlerMeasure = max ‖r1‖ ‖r2‖ := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (quadFactor_monic φ).leadingCoeff,
      norm_one, one_mul, hr]
    have hmap_prod :
        (({r1, r2} : Multiset ℂ).map (fun r => max 1 ‖r‖)).prod = max 1 ‖r1‖ * max 1 ‖r2‖ := by
      simp [Multiset.insert_eq_cons]
    rw [hmap_prod]
    have hr1_ne : ‖r1‖ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hnorm_prod; norm_num at hnorm_prod
    have hr2_ne : ‖r2‖ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hnorm_prod; norm_num at hnorm_prod
    rcases le_total ‖r1‖ 1 with hr1_le | hr1_ge
    · have hr2_ge : 1 ≤ ‖r2‖ := by
        calc (1 : ℝ) = ‖r1‖ * ‖r2‖ := hnorm_prod.symm
          _ ≤ 1 * ‖r2‖ := mul_le_mul_of_nonneg_right hr1_le (norm_nonneg _)
          _ = ‖r2‖ := one_mul _
      rw [max_eq_left hr1_le, max_eq_right hr2_ge, one_mul, max_eq_right (le_trans hr1_le hr2_ge)]
    · have hr2_le : ‖r2‖ ≤ 1 := by
        by_contra hlt
        have h12 : 1 < ‖r2‖ := lt_of_not_ge hlt
        have : 1 < ‖r1‖ * ‖r2‖ := lt_of_lt_of_le h12 (by
          simpa using mul_le_mul_of_nonneg_right hr1_ge (norm_nonneg r2))
        linarith [hnorm_prod]
      rw [max_eq_right hr1_ge, max_eq_left hr2_le, mul_one, max_eq_left (le_trans hr2_le hr1_ge)]
  set R := (quadFactor φ).mahlerMeasure
  have hR_ge1 : 1 ≤ R := (quadFactor φ).one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
    rw [(quadFactor_monic φ).leadingCoeff, norm_one])
  have hR_inv_eq : R * R⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hsq_sum : R ^ 2 + R⁻¹ ^ 2 = ‖r1‖ ^ 2 + ‖r2‖ ^ 2 := by
    rw [hR_eq]
    rcases le_total ‖r1‖ ‖r2‖ with h12 | h21
    · rw [max_eq_right h12]
      have h1_inv : ‖r1‖ = ‖r2‖⁻¹ := eq_inv_of_mul_eq_one_left hnorm_prod
      rw [h1_inv]; ring
    · rw [max_eq_left h21]
      have h2_inv : ‖r2‖ = ‖r1‖⁻¹ := eq_inv_of_mul_eq_one_right hnorm_prod
      rw [h2_inv]
  have hpar : 2 * (‖r1‖ ^ 2 + ‖r2‖ ^ 2) = ‖r1 + r2‖ ^ 2 + ‖r1 - r2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  have hns_sum : ‖r1 + r2‖ ^ 2 = 5 - 4 * Real.cos φ := by
    rw [hsum_r, norm_neg, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
    have hre : (Complex.exp (Complex.I * φ)).re = Real.cos φ := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp (Complex.I * φ)).im = Real.sin φ := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have hcs := Real.cos_sq_add_sin_sq φ
    nlinarith
  have hns_diff : ‖r1 - r2‖ ^ 2 = Real.sqrt (17 - 8 * Real.cos φ) := by
    have hsq_d : (r1 - r2) ^ 2 = Complex.exp (Complex.I * φ) * (Complex.exp (Complex.I * φ) - 4) := by
      calc (r1 - r2) ^ 2 = (r1 + r2) ^ 2 - 4 * (r1 * r2) := by ring
        _ = (-(2 - Complex.exp (Complex.I * φ))) ^ 2 - 4 * 1 := by rw [hsum_r, hprod_r]
        _ = Complex.exp (Complex.I * φ) * (Complex.exp (Complex.I * φ) - 4) := by ring
    have hnd : ‖r1 - r2‖ ^ 2 = ‖Complex.exp (Complex.I * φ) - 4‖ := by
      rw [← norm_pow, hsq_d, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hnorm_e4 : ‖Complex.exp (Complex.I * φ) - 4‖ ^ 2 = 17 - 8 * Real.cos φ := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
      have hre : (Complex.exp (Complex.I * φ)).re = Real.cos φ := by
        rw [mul_comm, Complex.exp_ofReal_mul_I_re]
      have him : (Complex.exp (Complex.I * φ)).im = Real.sin φ := by
        rw [mul_comm, Complex.exp_ofReal_mul_I_im]
      rw [hre, him]
      have hcs := Real.cos_sq_add_sin_sq φ
      nlinarith
    rw [hnd, ← Real.sqrt_sq (norm_nonneg _), hnorm_e4]
  have hsq_lhs : (R + R⁻¹) ^ 2 = ((1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2) ^ 2 := by
    have h17 : 0 ≤ 17 - 8 * Real.cos φ := by linarith [Real.cos_le_one φ]
    have hsq_rt : Real.sqrt (17 - 8 * Real.cos φ) ^ 2 = 17 - 8 * Real.cos φ := Real.sq_sqrt h17
    calc (R + R⁻¹) ^ 2 = (R ^ 2 + R⁻¹ ^ 2) + 2 * (R * R⁻¹) := by ring
      _ = (‖r1‖ ^ 2 + ‖r2‖ ^ 2) + 2 * 1 := by rw [hsq_sum, hR_inv_eq]
      _ = (5 - 4 * Real.cos φ + Real.sqrt (17 - 8 * Real.cos φ)) / 2 + 2 := by
          linarith [hpar, hns_sum, hns_diff]
      _ = (1 + 2 * Real.sqrt (17 - 8 * Real.cos φ) + Real.sqrt (17 - 8 * Real.cos φ) ^ 2) / 4 := by
          rw [hsq_rt]; ring
      _ = ((1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2) ^ 2 := by ring
  have hpos1 : 0 ≤ R + R⁻¹ := by positivity
  have hpos2 : 0 ≤ (1 + Real.sqrt (17 - 8 * Real.cos φ)) / 2 := by positivity
  nlinarith

lemma quadFactor_logMahler_bounds (φ : ℝ) :
    0 ≤ (quadFactor φ).logMahlerMeasure ∧
    (quadFactor φ).logMahlerMeasure ≤ Real.log 3 := by
  have hge1 : 1 ≤ (quadFactor φ).mahlerMeasure :=
    (quadFactor φ).one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
      rw [(quadFactor_monic φ).leadingCoeff, norm_one])
  have hform := quadFactor_mahlerMeasure_formula φ
  have hcos : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
  have hsqrt : Real.sqrt (17 - 8 * Real.cos φ) ≤ 5 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · linarith
  have hle3 : (quadFactor φ).mahlerMeasure ≤ 3 := by
    have hsum_le : (quadFactor φ).mahlerMeasure + ((quadFactor φ).mahlerMeasure)⁻¹ ≤ 3 := by
      linarith
    have hinv_pos : 0 < ((quadFactor φ).mahlerMeasure)⁻¹ := by positivity
    linarith
  rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
  exact ⟨Real.log_nonneg hge1, Real.log_le_log (by linarith) hle3⟩

lemma quadFactor_logMahler_sym_props :
    MonotoneOn (fun φ => (quadFactor φ).logMahlerMeasure) (Set.Icc 0 Real.pi) ∧
    (∀ φ : ℝ, (quadFactor (2 * Real.pi - φ)).logMahlerMeasure = (quadFactor φ).logMahlerMeasure) ∧
    (∀ φ : ℝ, (quadFactor (φ + 2 * Real.pi)).logMahlerMeasure = (quadFactor φ).logMahlerMeasure) := by
  have heq_of_cos : ∀ a b : ℝ, Real.cos a = Real.cos b →
      (quadFactor a).logMahlerMeasure = (quadFactor b).logMahlerMeasure := by
    intro a b hcab
    have fa := quadFactor_mahlerMeasure_formula a
    have fb := quadFactor_mahlerMeasure_formula b
    set R1 := (quadFactor a).mahlerMeasure
    set R2 := (quadFactor b).mahlerMeasure
    have hR1 : 1 ≤ R1 := (quadFactor a).one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
      rw [(quadFactor_monic a).leadingCoeff, norm_one])
    have hR2 : 1 ≤ R2 := (quadFactor b).one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
      rw [(quadFactor_monic b).leadingCoeff, norm_one])
    have hsum_eq : R1 + R1⁻¹ = R2 + R2⁻¹ := by rw [fa, fb, hcab]
    have hdiff : (R1 - R2) * (R1 * R2 - 1) = 0 := by
      have hmul := congrArg (· * (R1 * R2)) hsum_eq
      have h1ne : R1 ≠ 0 := by linarith
      have h2ne : R2 ≠ 0 := by linarith
      calc (R1 - R2) * (R1 * R2 - 1)
          = (R1 + R1⁻¹) * (R1 * R2) - (R2 + R2⁻¹) * (R1 * R2) := by
            field_simp [h1ne, h2ne]; ring
        _ = 0 := sub_eq_zero.mpr hmul
    have hR_eq : R1 = R2 := by
      rcases mul_eq_zero.mp hdiff with h0 | h1
      · exact sub_eq_zero.mp h0
      · have : R1 * R2 = 1 := sub_eq_zero.mp h1
        nlinarith
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
      Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    exact congrArg Real.log hR_eq
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab
    have fa := quadFactor_mahlerMeasure_formula a
    have fb := quadFactor_mahlerMeasure_formula b
    set R1 := (quadFactor a).mahlerMeasure
    set R2 := (quadFactor b).mahlerMeasure
    have hR1 : 1 ≤ R1 := (quadFactor a).one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
      rw [(quadFactor_monic a).leadingCoeff, norm_one])
    have hR2 : 1 ≤ R2 := (quadFactor b).one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
      rw [(quadFactor_monic b).leadingCoeff, norm_one])
    have hcos_le : Real.cos b ≤ Real.cos a := Real.strictAntiOn_cos.antitoneOn ha hb hab
    have hsum_le : R1 + R1⁻¹ ≤ R2 + R2⁻¹ := by
      rw [fa, fb]
      gcongr
    have hR_le : R1 ≤ R2 := by
      by_contra hlt
      have h21 : R2 < R1 := lt_of_not_ge hlt
      have hdiff_pos : 0 < R1 - R2 := sub_pos.mpr h21
      have hprod_pos : 0 < R1 * R2 - 1 := by nlinarith
      have hdiff_mul : 0 < (R1 - R2) * (R1 * R2 - 1) := mul_pos hdiff_pos hprod_pos
      have h1ne : R1 ≠ 0 := by linarith
      have h2ne : R2 ≠ 0 := by linarith
      have hid : (R1 - R2) * (R1 * R2 - 1) = ((R1 + R1⁻¹) - (R2 + R2⁻¹)) * (R1 * R2) := by
        field_simp [h1ne, h2ne]; ring
      rw [hid] at hdiff_mul
      have : 0 < (R1 + R1⁻¹) - (R2 + R2⁻¹) := (mul_pos_iff_of_pos_right (by positivity)).mp hdiff_mul
      linarith
    dsimp only
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
      Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    exact Real.log_le_log (by linarith) hR_le
  · intro φ
    apply heq_of_cos
    rw [Real.cos_two_pi_sub]
  · intro φ
    apply heq_of_cos
    rw [Real.cos_add_two_pi]

private lemma log_sin_abs_intervalIntegrable_two_pi :
    IntervalIntegrable (fun φ : ℝ => |Real.log (|Real.sin φ|)|) volume 0 (2 * Real.pi) := by
  have h0_pi : IntervalIntegrable (fun φ : ℝ => |Real.log (|Real.sin φ|)|) volume 0 Real.pi := by
    refine (intervalIntegrable_log_sin.congr_ae ?_).abs
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with φ hφ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hφ
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1.le hφ.2)]
    rfl
  have hpi_2pi : IntervalIntegrable (fun φ : ℝ => |Real.log (|Real.sin φ|)|) volume Real.pi (2 * Real.pi) := by
    have hsh := h0_pi.comp_add_right (-Real.pi)
    have hsin_eq : ∀ x : ℝ, |Real.sin (x + -Real.pi)| = |Real.sin x| := by
      intro x
      rw [← sub_eq_add_neg, Real.sin_sub_pi, abs_neg]
    have hfun_eq : (fun x : ℝ => |Real.log (|Real.sin (x + -Real.pi)|)|) =
        (fun x : ℝ => |Real.log (|Real.sin x|)|) := by
      ext x; rw [hsin_eq x]
    rw [hfun_eq] at hsh
    convert hsh using 1 <;> ring
  exact h0_pi.trans hpi_2pi

lemma quadFactor_circleAverage_eq_two_smyth :
    Real.circleAverage (fun w : ℂ => ((Polynomial.X + 1 : Polynomial ℂ) ^ 2 -
      Polynomial.C w * Polynomial.X).logMahlerMeasure) 0 1 = 2 * smythConstant := by
  let F : ℝ × ℝ → ℝ := fun p =>
    Real.log ‖(circleMap 0 1 p.2 + 1) ^ 2 - circleMap 0 1 p.1 * circleMap 0 1 p.2‖
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        ‖(circleMap 0 1 p.2 + 1) ^ 2 - circleMap 0 1 p.1 * circleMap 0 1 p.2‖) := by
      fun_prop
    exact (Real.measurable_log.comp hcont.measurable).aestronglyMeasurable
  have hF_bound : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ),
      ‖F p‖ ≤ Real.log 5 + |Real.log (|Real.sin p.1|)| := by
    have hsin_nz : ∀ᵐ φ : ℝ ∂μ, Real.sin φ ≠ 0 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hfin : Set.Finite {φ ∈ Set.Ioc 0 (2 * Real.pi) | Real.sin φ = 0} := by
        refine (Set.Finite.union (Set.finite_singleton Real.pi) (Set.finite_singleton (2 * Real.pi))).subset ?_
        intro φ ⟨hφ, hsin⟩
        rw [Real.sin_eq_zero_iff] at hsin
        rcases hsin with ⟨k, hk⟩
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk_le : k ≤ 0 := by omega
          have hkr : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk_le
          have : (k : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hkr Real.pi_pos.le
          linarith [hφ.1]
        have hk_le2 : k ≤ 2 := by
          by_contra hk3
          have hk_ge : 3 ≤ k := by omega
          have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk_ge
          have : 3 * Real.pi ≤ (k : ℝ) * Real.pi := mul_le_mul_of_nonneg_right hkr Real.pi_pos.le
          linarith [hφ.2, Real.pi_pos]
        interval_cases k
        · left; push_cast at hk; exact Set.mem_singleton_iff.mpr (by linarith)
        · right; push_cast at hk; exact Set.mem_singleton_iff.mpr (by linarith)
      refine Filter.mem_of_superset (measure_eq_zero_iff_ae_notMem.mp (hfin.measure_zero volume)) ?_
      intro φ hnot hmem
      exact fun hs => hnot ⟨hmem, hs⟩
    have hprod_nz := (MeasureTheory.Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hsin_nz
    filter_upwards [hprod_nz] with p hp
    rcases p with ⟨φ, θ⟩
    dsimp only at hp
    have hsin_pos : 0 < |Real.sin φ| := abs_pos.mpr hp
    set z : ℂ := circleMap 0 1 θ
    set w : ℂ := circleMap 0 1 φ
    have hz1 : ‖z‖ = 1 := by simp [z]
    have hzw_ne0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hA_eq : z⁻¹ * (z + 1) ^ 2 = ((‖z + 1‖ ^ 2 : ℝ) : ℂ) :=
      (unit_circle_norm_add_one_sq hz1).symm
    have hnorm_rw : ‖(z + 1) ^ 2 - w * z‖ = ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := by
      calc ‖(z + 1) ^ 2 - w * z‖ = ‖(-z) * (w - z⁻¹ * (z + 1) ^ 2)‖ := by
            congr 1; field_simp [hzw_ne0]; ring
        _ = ‖-z‖ * ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := by rw [norm_mul, hA_eq]
        _ = ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := by rw [norm_neg, hz1, one_mul]
    have hlo : |Real.sin φ| ≤ ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := by
      have him : (w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)).im = Real.sin φ := by
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
        simp [w, circleMap]
      rw [← him]
      exact Complex.abs_im_le_norm _
    have hhi : ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ ≤ 5 := by
      have hz1_le : ‖z + 1‖ ≤ 2 := by
        calc ‖z + 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_add_le z 1
          _ = 2 := by rw [hz1, norm_one]; norm_num
      calc ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖
          ≤ ‖w‖ + ‖((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = 1 + ‖z + 1‖ ^ 2 := by
          rw [show ‖w‖ = 1 by simp [w], Complex.norm_of_nonneg (sq_nonneg _)]
        _ ≤ 1 + 2 ^ 2 := by gcongr
        _ = 5 := by norm_num
    rw [show F (φ, θ) = Real.log ‖(z + 1) ^ 2 - w * z‖ from rfl, hnorm_rw, Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · have hlog_lo : Real.log |Real.sin φ| ≤ Real.log ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ :=
        Real.log_le_log hsin_pos hlo
      have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      linarith [neg_abs_le (Real.log (|Real.sin φ|))]
    · have hlog_hi : Real.log ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ ≤ Real.log 5 :=
        Real.log_le_log (lt_of_lt_of_le hsin_pos hlo) hhi
      linarith [abs_nonneg (Real.log (|Real.sin φ|))]
  have hg_dom : Integrable (fun p : ℝ × ℝ => Real.log 5 + |Real.log (|Real.sin p.1|)|) (μ.prod μ) := by
    have h1d : Integrable (fun φ : ℝ => Real.log 5 + |Real.log (|Real.sin φ|)|) μ := by
      have hadd := (intervalIntegrable_const (c := Real.log 5) (μ := volume) (a := 0) (b := 2 * Real.pi)).add
        log_sin_abs_intervalIntegrable_two_pi
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at hadd
      exact hadd
    have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) μ := by
      have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (2 * Real.pi) :=
        intervalIntegrable_const
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at hc
    simpa [mul_one] using h1d.mul_prod hconst
  have hF_int : Integrable F (μ.prod μ) := hg_dom.mono' hF_meas hF_bound
  have hswap := MeasureTheory.integral_integral_swap (μ := μ) (ν := μ) (f := fun φ θ => F (φ, θ)) hF_int
  have houter_l :
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi,
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, F (φ, θ)) =
      Real.circleAverage (fun w : ℂ => ((Polynomial.X + 1 : Polynomial ℂ) ^ 2 -
        Polynomial.C w * Polynomial.X).logMahlerMeasure) 0 1 := by
    rw [Real.circleAverage_def, smul_eq_mul]
    refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr ?_)
    intro φ _
    dsimp only
    rw [Polynomial.logMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul]
    refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr ?_)
    intro θ _
    simp [F]
  have houter_r :
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, F (φ, θ)) =
      2 * smythConstant := by
    have hinner : ∀ θ : ℝ,
        (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, F (φ, θ) =
          2 * Real.posLog ‖circleMap 0 1 θ + 1‖ := by
      intro θ
      set z : ℂ := circleMap 0 1 θ
      have hz1 : ‖z‖ = 1 := by simp [z]
      have hz_ne0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hA_eq : z⁻¹ * (z + 1) ^ 2 = ((‖z + 1‖ ^ 2 : ℝ) : ℂ) :=
        (unit_circle_norm_add_one_sq hz1).symm
      have hcongr : ∫ φ in (0 : ℝ)..2 * Real.pi, F (φ, θ) =
          ∫ φ in (0 : ℝ)..2 * Real.pi, Real.log ‖circleMap 0 1 φ - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := by
        refine intervalIntegral.integral_congr ?_
        intro φ _
        set w := circleMap 0 1 φ
        have hnorm_rw : ‖(z + 1) ^ 2 - w * z‖ = ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := by
          calc ‖(z + 1) ^ 2 - w * z‖ = ‖(-z) * (w - z⁻¹ * (z + 1) ^ 2)‖ := by
                congr 1; field_simp [hz_ne0]; ring
            _ = ‖-z‖ * ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := by rw [norm_mul, hA_eq]
            _ = ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ := by rw [norm_neg, hz1, one_mul]
        exact congrArg Real.log hnorm_rw
      rw [hcongr]
      have hca : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi,
          Real.log ‖circleMap 0 1 φ - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖ =
          Real.circleAverage (fun w => Real.log ‖w - ((‖z + 1‖ ^ 2 : ℝ) : ℂ)‖) 0 1 := by
        rw [Real.circleAverage_def, smul_eq_mul]
      rw [hca, circleAverage_log_norm_sub_const_eq_posLog,
        Complex.norm_of_nonneg (sq_nonneg _), Real.posLog_pow]
      simp [z]
    simp_rw [hinner]
    unfold smythConstant
    rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_const_mul]
    ring
  rw [← houter_l, ← houter_r]
  have h2pi_sq :
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi,
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, F (φ, θ)) =
      (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ *
        ∫ φ in Set.Ioc 0 (2 * Real.pi), ∫ θ in Set.Ioc 0 (2 * Real.pi), F (φ, θ) := by
    simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    ring
  have h2pi_sq_r :
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, F (φ, θ)) =
      (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ *
        ∫ θ in Set.Ioc 0 (2 * Real.pi), ∫ φ in Set.Ioc 0 (2 * Real.pi), F (φ, θ) := by
    simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    ring
  rw [h2pi_sq, h2pi_sq_r]
  exact congrArg (((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹) * ·) hswap

end InvariantFilterSoundness
