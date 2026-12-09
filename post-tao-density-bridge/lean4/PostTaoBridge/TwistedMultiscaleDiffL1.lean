/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib
import PostTaoBridge.UnconditionalPolynomialNaturalDensity
import PostTaoBridge.Track31WeightedDFTCore
import PostTaoBridge.SliceLpRatioCancellation
import PostTaoBridge.SuperOrliczStepDecay

/-!
# Track A4: Finite DFT Inversion & Multiscale `L¹` Twisted-Difference Bound

Establishes:
1. `syrSliceDiffEnvelope s w` and `syrSliceDiff_le_envelope`.
2. `sliceDFT_diff_pointwise_le`: `‖diff r w‖ ≤ 2 * π_s(w)`.
3. `twisted_diff_multiscale_l1_bound`: telescoping `twisted_liftDiffC_l1_inv_pow_decay hdec_all A`
   from `j₀ = max 1 (Nat.sqrt (Nat.sqrt s))` to `s`.
4. `sliceDFT_q_sub_stepChar_pow_le`: `‖sliceDFT M q_F r - τ(θ_r)^s‖ ≤ 3 * (18 / 19)^(s / 4)`.
-/

namespace PostTaoBridge.TwistedMultiscaleDiffL1

open scoped BigOperators Classical
open Complex Real
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.SliceLpRatioCancellation
open PostTaoBridge.SuperOrliczStepDecay
open PostTaoBridge.SuperOrliczStationaryBound
open PostTaoBridge.UnconditionalPolynomialNaturalDensity
open PostTaoBridge.UnifiedSyracuseFrontierBridge

noncomputable section

private lemma l1_norm_twistedStepChar_le_one (θ : ℝ) : ‖twistedStepChar θ‖ ≤ 1 := by
  have hsq : ‖twistedStepChar θ‖ ^ 2 ≤ 1 ^ 2 := by
    rw [twisted_geometric_characteristic_modulus_and_gaussian_decay.2.1 θ, one_pow]
    exact div_le_one_of_le₀ (by linarith [Real.cos_le_one θ]) (by linarith [Real.cos_le_one θ])
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp hsq

/-- Finite-`M` DFT inversion difference envelope dominating
    `|p_s(a, w) - q_s(a) * π_s(w)|` uniformly over `a ∈ canonicalDriftSlice s`. -/
noncomputable def syrSliceDiffEnvelope (s : ℕ) (w : ZMod (3 ^ s)) : ℝ :=
  (1 / ((3 * s + 1 : ℕ) : ℝ)) *
    ∑ r ∈ Finset.range (3 * s + 1),
      ‖sliceDFT (3 * s + 1)
          (fun a => if a ∈ canonicalDriftSlice s then syrTupleJointLaw s (3 * s + 1) a w else 0) r -
        sliceDFT (3 * s + 1)
          (fun a => if a ∈ canonicalDriftSlice s
            then syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a else 0) r *
          (stationarySyracuseMeasure s w : ℂ)‖

/-! ## 1. Finite DFT Inversion & Pointwise Frequency Domination -/

private lemma sliceDFT_orthog_sub (M a b : ℕ) (hM : 1 ≤ M) (ha : a < M) (hb : b < M) :
    (∑ r ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (((b : ℤ) - (a : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ))) =
      if b = a then (M : ℂ) else 0 := by
  by_cases hba : b = a
  · subst hba; simp [Finset.sum_const, nsmul_eq_mul]
  · simp only [hba, ↓reduceIte]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((b : ℤ) - (a : ℤ)) : ℂ) / (M : ℂ))
    have hrew : ∀ r : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (((b : ℤ) - (a : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ)) =
          ζ ^ r := fun r => by dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hrew]
    have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1; dsimp [ζ] at h1; rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hk_eq : (((b : ℤ) - (a : ℤ)) : ℂ) = (k : ℂ) * (M : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc (2 * Real.pi * Complex.I) * (((b : ℤ) - (a : ℤ)) : ℂ)
            = (2 * Real.pi * Complex.I * (((b : ℤ) - (a : ℤ)) : ℂ) / (M : ℂ)) * (M : ℂ) := by
              field_simp [hM_ne]
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) * (M : ℂ) := congrArg (· * (M : ℂ)) hk
          _ = (2 * Real.pi * Complex.I) * ((k : ℂ) * (M : ℂ)) := by ring
      have hkZ : (b : ℤ) - (a : ℤ) = k * (M : ℤ) := by exact_mod_cast hk_eq
      rcases lt_or_gt_of_ne (show k ≠ 0 by intro hk0; subst hk0; omega) with hk_neg | hk_pos
      · have : k * (M : ℤ) ≤ -(M : ℤ) := by nlinarith
        omega
      · have : (M : ℤ) ≤ k * (M : ℤ) := by nlinarith
        omega
    rw [geom_sum_eq hζ_ne1]
    have hζM : ζ ^ M = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]
      have heq : (M : ℂ) * (2 * Real.pi * Complex.I * (((b : ℤ) - (a : ℤ)) : ℂ) / (M : ℂ)) =
          (((b : ℤ) - (a : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hM_ne]
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    rw [hζM, sub_self, zero_div]

theorem syrSliceDiff_le_envelope (s a : ℕ) (haF : a ∈ canonicalDriftSlice s) (w : ZMod (3 ^ s)) :
    |syrTupleJointLaw s (3 * s + 1) a w -
      syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a *
        stationarySyracuseMeasure s w| ≤ syrSliceDiffEnvelope s w := by
  let M : ℕ := 3 * s + 1
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have haM : a < M := Finset.mem_range.mp (Finset.mem_filter.mp haF).1
  let c₁ : ℕ → ℝ := fun b => if b ∈ canonicalDriftSlice s then syrTupleJointLaw s M b w else 0
  let c₂ : ℕ → ℝ := fun b =>
    if b ∈ canonicalDriftSlice s then syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s M) b else 0
  let c : ℕ → ℝ := fun b => c₁ b - c₂ b * stationarySyracuseMeasure s w
  have hdft_sub : ∀ r : ℕ, sliceDFT M c r =
      sliceDFT M c₁ r - sliceDFT M c₂ r * (stationarySyracuseMeasure s w : ℂ) := fun r => by
    unfold sliceDFT
    have hpt : ∀ b ∈ Finset.range M,
        (c b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ)) =
          (c₁ b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ)) -
            (c₂ b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ)) *
              (stationarySyracuseMeasure s w : ℂ) := fun b _ => by dsimp [c]; push_cast; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_mul]
  have hinv : ∑ r ∈ Finset.range M,
      sliceDFT M c r * Complex.exp (-(2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ))) =
      (M : ℂ) * (c a : ℂ) := by
    unfold sliceDFT; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have hinner : ∀ b ∈ Finset.range M,
        (∑ r ∈ Finset.range M,
          (c b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ)))) =
          if b = a then (M : ℂ) * (c a : ℂ) else 0 := fun b hb => by
      have hterm : ∀ r ∈ Finset.range M,
          (c b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ))) =
            (c b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((b : ℤ) - (a : ℤ)) : ℂ) *
              (r : ℂ) / (M : ℂ)) := fun r _ => by
        rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sliceDFT_orthog_sub M a b hM haM (Finset.mem_range.mp hb)]
      split_ifs with hba
      · subst hba; ring
      · simp
    rw [Finset.sum_congr rfl hinner]; simp [Finset.mem_range.mpr haM]
  have hnorm_inv : (M : ℝ) * |c a| ≤ ∑ r ∈ Finset.range M, ‖sliceDFT M c r‖ := by
    rw [show (M : ℝ) * |c a| = ‖(M : ℂ) * (c a : ℂ)‖ by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs], ← hinv]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    have hunit : ‖Complex.exp (-(2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ)))‖ = 1 := by
      rw [show -(2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ)) =
          ((-(2 * Real.pi * ((a * r : ℕ) : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hunit, mul_one]
  have hca_eq : c a = syrTupleJointLaw s M a w -
      syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s M) a *
        stationarySyracuseMeasure s w := by simp [c, c₁, c₂, haF]
  rw [← hca_eq]
  have hM_le : |c a| ≤ (1 / (M : ℝ)) * ∑ r ∈ Finset.range M, ‖sliceDFT M c r‖ := by
    rw [one_div_mul_eq_div, le_div_iff₀ hM_pos, mul_comm]; exact hnorm_inv
  exact hM_le.trans_eq (by unfold syrSliceDiffEnvelope; congr 1; exact Finset.sum_congr rfl fun r _ => by rw [hdft_sub r])

private lemma sliceDFT_norm_le_sum (M : ℕ) (c : ℕ → ℝ) (hc : ∀ a, 0 ≤ c a) (r : ℕ) :
    ‖sliceDFT M c r‖ ≤ ∑ a ∈ Finset.range M, c a := by
  unfold sliceDFT
  have hterm : ∀ a ∈ Finset.range M,
      ‖(c a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ))‖ ≤ c a :=
    fun a _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc a),
        show 2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ) =
          ((2 * Real.pi * ((a * r : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)

theorem sliceDFT_diff_pointwise_le (s r : ℕ) (hs : 1 ≤ s) (w : ZMod (3 ^ s)) :
    ‖sliceDFT (3 * s + 1)
        (fun a => if a ∈ canonicalDriftSlice s then syrTupleJointLaw s (3 * s + 1) a w else 0) r -
      sliceDFT (3 * s + 1)
        (fun a => if a ∈ canonicalDriftSlice s
          then syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a else 0) r *
        (stationarySyracuseMeasure s w : ℂ)‖ ≤
      2 * stationarySyracuseMeasure s w := by
  let M : ℕ := 3 * s + 1
  let F := canonicalDriftSlice s
  let law := syrTupleJointLaw s M
  have hF_sub : F ⊆ Finset.range (M + 1) := (Finset.filter_subset _ _).trans (Finset.range_mono (Nat.le_succ M))
  have hF_range : F ⊆ Finset.range M := Finset.filter_subset _ _
  have h1_sum : (∑ a ∈ Finset.range M, if a ∈ F then law a w else 0) = syrSlicePi s F law w := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hF_range]; rfl
  have h2_sum : (∑ a ∈ Finset.range M, if a ∈ F then syrSliceQ s F law a else 0) ≤ 1 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hF_range,
      trk31_slice_mass_eq_geomReal s M F hF_sub]
    exact geomRealTupleExpect_le_const s 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num
  have hn1 : ‖sliceDFT M (fun a => if a ∈ F then law a w else 0) r‖ ≤ stationarySyracuseMeasure s w :=
    (sliceDFT_norm_le_sum M _ (fun a => by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => by positivity
      · exact le_rfl) r).trans
      (h1_sum ▸ sliceLp_syrSlicePi_le_stationary s hs w)
  have hn2 : ‖sliceDFT M (fun a => if a ∈ F then syrSliceQ s F law a else 0) r‖ ≤ 1 :=
    (sliceDFT_norm_le_sum M _ (fun a => by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      · exact le_rfl) r).trans h2_sum
  have hpi_nn : 0 ≤ stationarySyracuseMeasure s w := (stationarySyracuseMeasure_prob s).1 w
  calc ‖sliceDFT M (fun a => if a ∈ F then law a w else 0) r -
          sliceDFT M (fun a => if a ∈ F then syrSliceQ s F law a else 0) r *
            (stationarySyracuseMeasure s w : ℂ)‖
      ≤ ‖sliceDFT M (fun a => if a ∈ F then law a w else 0) r‖ +
          ‖sliceDFT M (fun a => if a ∈ F then syrSliceQ s F law a else 0) r‖ *
            stationarySyracuseMeasure s w := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpi_nn]
    _ ≤ stationarySyracuseMeasure s w + 1 * stationarySyracuseMeasure s w :=
        add_le_add hn1 (mul_le_mul_of_nonneg_right hn2 hpi_nn)
    _ = 2 * stationarySyracuseMeasure s w := by ring

/-! ## 2. Multiscale `L¹` Twisted-Difference Bound -/

private lemma norm_exp_real_mul_I_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  have hns : Complex.normSq (Complex.exp ((x : ℂ) * Complex.I) - 1) ≤ |x| ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have htrig : (Real.cos x - 1) * (Real.cos x - 1) + Real.sin x * Real.sin x =
        4 * (Real.sin (x / 2)) ^ 2 := by
      have hc : Real.cos x = 1 - 2 * (Real.sin (x / 2)) ^ 2 := by
        have h := Real.cos_two_mul (x / 2)
        have hc2 := Real.cos_sq_add_sin_sq (x / 2)
        rw [show 2 * (x / 2) = x by ring] at h; linarith
      have hs2 := Real.cos_sq_add_sin_sq x
      linarith [sq (Real.sin (x / 2)), sq (Real.cos x), sq (Real.sin x)]
    rw [htrig]
    have ha : |Real.sin (x / 2)| ≤ |x| / 2 := by simpa [abs_div] using Real.abs_sin_le_abs (x := x / 2)
    have hsq : (Real.sin (x / 2)) ^ 2 ≤ (|x| / 2) ^ 2 := by
      calc (Real.sin (x / 2)) ^ 2 = |Real.sin (x / 2)| ^ 2 := (sq_abs _).symm
        _ ≤ (|x| / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
    nlinarith [sq_abs x]
  have hn_sq : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |x| ^ 2 := by
    simpa [Complex.normSq_eq_norm_sq] using hns
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg x) (by decide : 2 ≠ 0)).mp hn_sq

private lemma geomRealTupleExpect_sub_char_le (m : ℕ) (θ : ℝ) :
    geomRealTupleExpect m
      (fun l => ‖Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) - 1‖) ≤
      2 * (m : ℝ) * |θ| := by
  let ψ : ℕ → ℝ := fun n => ‖Complex.exp (((θ * (n : ℝ) : ℝ) : ℂ) * Complex.I) - 1‖
  have hψ_bd : ∀ n : ℕ, 0 ≤ ψ n ∧ ψ n ≤ 2 := fun n => ⟨norm_nonneg _,
    (norm_sub_le _ _).trans_eq (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)⟩
  have hψ_add : ∀ a b : ℕ, ψ (a + b) ≤ ψ a + ψ b := fun a b => by
    dsimp [ψ]
    have hid : Complex.exp (((θ * ((a + b : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) - 1 =
        Complex.exp (((θ * (a : ℝ) : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((θ * (b : ℝ) : ℝ) : ℂ) * Complex.I) - 1) +
        (Complex.exp (((θ * (a : ℝ) : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [show Complex.exp (((θ * ((a + b : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((θ * (a : ℝ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((θ * (b : ℝ) : ℝ) : ℂ) * Complex.I) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
    rw [hid]
    calc _ ≤ ‖Complex.exp (((θ * (a : ℝ) : ℝ) : ℂ) * Complex.I) *
              (Complex.exp (((θ * (b : ℝ) : ℝ) : ℂ) * Complex.I) - 1)‖ + ψ a := norm_add_le _ _
      _ = ψ a + ψ b := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, add_comm]
  have h1d : geomRealExpect ψ ≤ 2 * |θ| := by
    have hs : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * ψ (k + 1)) :=
      summable_geomRealExpect_of_bounded 2 fun a _ => (abs_of_nonneg (hψ_bd a).1).trans_le (hψ_bd a).2
    refine le_of_tendsto hs.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun B => ?_)
    have hgeom : ∑ k ∈ Finset.range B, (1 / 2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ≤ 2 := by
      have hid : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) =
          2 - ((N : ℝ) + 2) * (1 / 2 : ℝ) ^ N := fun N => by
        induction N with
        | zero => simp
        | succ n ihn => rw [Finset.sum_range_succ, ihn, pow_succ' (1 / 2 : ℝ) n]; push_cast; ring
      rw [hid B]; linarith [show 0 ≤ ((B : ℝ) + 2) * (1 / 2 : ℝ) ^ B by positivity]
    calc ∑ k ∈ Finset.range B, (1 / 2 : ℝ) ^ (k + 1) * ψ (k + 1)
        ≤ ∑ k ∈ Finset.range B, |θ| * ((1 / 2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ => by
            have hψk : ψ (k + 1) ≤ |θ| * ((k + 1 : ℕ) : ℝ) :=
              (norm_exp_real_mul_I_sub_one_le _).trans_eq
                (by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))])
            linarith [mul_le_mul_of_nonneg_left hψk (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1))]
      _ = |θ| * ∑ k ∈ Finset.range B, (1 / 2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * |θ| := by nlinarith [abs_nonneg θ]
  induction m with
  | zero => simp [geomRealTupleExpect]
  | succ m ih =>
    have hm_nn : 0 ≤ geomRealTupleExpect m (fun l => ψ l.sum) :=
      geomRealTupleExpect_nonneg fun l _ _ => (hψ_bd l.sum).1
    have hm_bd : geomRealTupleExpect m (fun l => ψ l.sum) ≤ 2 :=
      geomRealTupleExpect_le_const m 2 (by norm_num) _ fun l _ _ => hψ_bd l.sum
    have hstep_le : ∀ k : ℕ, geomRealTupleExpect m (fun l => ψ (((k + 1) :: l).sum)) ≤
        ψ (k + 1) + geomRealTupleExpect m (fun l => ψ l.sum) := fun k => by
      have hconst : geomRealTupleExpect m (fun _ : List ℕ => ψ (k + 1)) = ψ (k + 1) := by
        simpa only [mul_one, geomRealTupleExpect_const_one] using
          geomRealTupleExpect_mul_left m (ψ (k + 1)) (fun _ => 1)
      have hadd := geomRealTupleExpect_add_of_bd m 2 (by norm_num)
        (fun _ => ψ (k + 1)) (fun l => ψ l.sum) (fun _ _ _ => hψ_bd _) (fun l _ _ => hψ_bd _)
      have hmono := geomRealTupleExpect_mono_of_bd m 4 (by norm_num)
        (fun l => ψ (((k + 1) :: l).sum))
        (fun l => ψ (k + 1) + ψ l.sum)
        (fun l _ _ => ⟨(hψ_bd _).1, (hψ_bd _).2.trans (by norm_num)⟩)
        (fun l _ _ => ⟨add_nonneg (hψ_bd _).1 (hψ_bd _).1,
          (add_le_add (hψ_bd _).2 (hψ_bd _).2).trans_eq (by norm_num)⟩)
        (fun l _ _ => by rw [List.sum_cons]; exact hψ_add (k + 1) l.sum)
      exact hmono.trans_eq (by rw [hadd, hconst])
    have hs_lhs : Summable (fun k : ℕ =>
        (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => ψ (((k + 1) :: l).sum))) :=
      summable_geomRealExpect_of_bounded (g := fun a =>
        geomRealTupleExpect m (fun l => ψ ((a :: l).sum))) 2 fun a _ => by
        rw [abs_of_nonneg (geomRealTupleExpect_nonneg fun _ _ _ => (hψ_bd _).1)]
        exact geomRealTupleExpect_le_const m 2 (by norm_num) _ fun _ _ _ => hψ_bd _
    have hs_ψ : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * ψ (k + 1)) :=
      summable_geomRealExpect_of_bounded (g := ψ) 2 fun a _ =>
        (abs_of_nonneg (hψ_bd a).1).trans_le (hψ_bd a).2
    have hs_c : Summable (fun k : ℕ =>
        (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => ψ l.sum)) :=
      summable_geomRealExpect_of_bounded (g := fun _ => geomRealTupleExpect m (fun l => ψ l.sum))
        2 fun _ _ => (abs_of_nonneg hm_nn).trans_le hm_bd
    have hrhs_c : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => ψ l.sum)) =
        geomRealTupleExpect m (fun l => ψ l.sum) := by
      have h1 := geomRealExpect_mul_left (geomRealTupleExpect m (fun l => ψ l.sum)) (fun _ => 1)
      rw [geomRealExpect_const_one] at h1; simpa only [geomRealExpect, mul_one] using h1
    change geomRealTupleExpect (m + 1) (fun l => ψ l.sum) ≤ 2 * ((m + 1 : ℕ) : ℝ) * |θ|
    calc geomRealTupleExpect (m + 1) (fun l => ψ l.sum)
        ≤ ∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + 1) * ψ (k + 1) +
            (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => ψ l.sum)) :=
          hs_lhs.tsum_le_tsum (fun k => by
            have := mul_le_mul_of_nonneg_left (hstep_le k) (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1))
            linarith) (hs_ψ.add hs_c)
      _ = geomRealExpect ψ + geomRealTupleExpect m (fun l => ψ l.sum) := by
          rw [hs_ψ.tsum_add hs_c, hrhs_c]; rfl
      _ ≤ 2 * ((m + 1 : ℕ) : ℝ) * |θ| := by push_cast; linarith

private lemma twisted_base_l1_bound (j₀ : ℕ) (hj0 : 1 ≤ j₀) (θ : ℝ) :
    ∑ w : ZMod (3 ^ j₀),
      ‖syrTwistedDist j₀ θ w - (twistedStepChar θ) ^ j₀ * (stationarySyracuseMeasure j₀ w : ℂ)‖ ≤
      4 * (j₀ : ℝ) * |θ| := by
  have := neZero_three_pow j₀
  have h1 : ∑ w : ZMod (3 ^ j₀), ‖syrTwistedDist j₀ θ w - syrTwistedDist j₀ 0 w‖ ≤
      2 * (j₀ : ℝ) * |θ| := by
    have hpt : ∀ w : ZMod (3 ^ j₀), ‖syrTwistedDist j₀ θ w - syrTwistedDist j₀ 0 w‖ ≤
        geomRealTupleExpect j₀ (fun l => if syracIterOffset (halfMod3Pow j₀) l = w then
          ‖Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) - 1‖ else 0) := fun w => by
      have hneg : syrTwistedDist j₀ θ w - syrTwistedDist j₀ 0 w =
          geomTupleExpect j₀ (fun l => if syracIterOffset (halfMod3Pow j₀) l = w then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) - 1 else 0) := by
        unfold syrTwistedDist
        rw [geomTupleExpect_congr_len j₀ (fun l => if syracIterOffset (halfMod3Pow j₀) l = w then
            Complex.exp (((0 * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
            (fun l => if syracIterOffset (halfMod3Pow j₀) l = w then (1 : ℂ) else 0)
            (fun l _ _ => by simp),
          sub_eq_add_neg,
          show -(geomTupleExpect j₀ fun l => if syracIterOffset (halfMod3Pow j₀) l = w then (1 : ℂ) else 0) =
            (-1 : ℂ) * geomTupleExpect j₀ (fun l =>
              if syracIterOffset (halfMod3Pow j₀) l = w then (1 : ℂ) else 0) by ring,
          ← geomTupleExpect_mul_left,
          ← geomTupleExpect_add_of_bd j₀ 1 (by norm_num) _ _
            (fun _ _ _ => by
              split_ifs
              · exact (Complex.norm_exp_ofReal_mul_I _).le
              · show ‖(0 : ℂ)‖ ≤ 1; norm_num)
            (fun _ _ _ => by
              split_ifs
              · show ‖(-1 : ℂ) * 1‖ ≤ 1; norm_num
              · show ‖(-1 : ℂ) * 0‖ ≤ 1; norm_num)]
        exact geomTupleExpect_congr_len j₀ _ _ fun l _ _ => by
          by_cases h : syracIterOffset (halfMod3Pow j₀) l = w <;> simp [h, sub_eq_add_neg]
      rw [hneg]
      refine (norm_geomTupleExpect_le_real j₀ 2 (by norm_num) _ fun _ _ _ => by
        split_ifs
        · exact (norm_sub_le _ _).trans_eq (by rw [norm_exp_twist, norm_one]; norm_num)
        · exact norm_zero.trans_le (by norm_num)).trans_eq ?_
      exact geomRealTupleExpect_congr_len j₀ _ _ fun _ _ _ => by split_ifs <;> simp
    refine (Finset.sum_le_sum fun w _ => hpt w).trans ?_
    rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ j₀ 2 (by norm_num) _ fun _ _ _ _ _ => by
      split_ifs
      · exact ⟨norm_nonneg _, (norm_sub_le _ _).trans_eq (by rw [norm_exp_twist, norm_one]; norm_num)⟩
      · exact ⟨le_rfl, by norm_num⟩]
    rw [show (fun l => ∑ w : ZMod (3 ^ j₀), if syracIterOffset (halfMod3Pow j₀) l = w then
        ‖Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) - 1‖ else 0) =
      fun l => ‖Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) - 1‖ from funext fun l => by
        rw [Finset.sum_congr rfl fun w _ => by rw [eq_comm],
          Finset.sum_ite_eq Finset.univ (syracIterOffset (halfMod3Pow j₀) l)]; simp]
    exact geomRealTupleExpect_sub_char_le j₀ θ
  have hchar1 : ‖twistedStepChar θ - 1‖ ≤ 2 * |θ| := by
    set e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hden_ge : (1 / 2 : ℝ) ≤ ‖1 - (1 / 2 : ℂ) * e‖ := by
      have h := norm_sub_norm_le (1 : ℂ) ((1 / 2 : ℂ) * e)
      rw [norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at h; linarith
    have hden_ne : (1 - (1 / 2 : ℂ) * e) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hden_ge; norm_num at hden_ge
    have hid : twistedStepChar θ - 1 = (e - 1) / (1 - (1 / 2 : ℂ) * e) := by
      unfold twistedStepChar
      change ((1 / 2 : ℂ) * e) / (1 - (1 / 2 : ℂ) * e) - 1 = (e - 1) / (1 - (1 / 2 : ℂ) * e)
      rw [sub_eq_iff_eq_add, div_add_one hden_ne]; congr 1; ring
    rw [hid, norm_div]
    calc ‖e - 1‖ / ‖1 - (1 / 2 : ℂ) * e‖
        ≤ ‖e - 1‖ / (1 / 2 : ℝ) := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden_ge
      _ ≤ 2 * |θ| := by linarith [norm_exp_real_mul_I_sub_one_le θ]
  have hpow_sub : ‖1 - (twistedStepChar θ) ^ j₀‖ ≤ 2 * (j₀ : ℝ) * |θ| := by
    have hind : ∀ m : ℕ, ‖1 - (twistedStepChar θ) ^ m‖ ≤ (m : ℝ) * ‖twistedStepChar θ - 1‖ := fun m => by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show 1 - (twistedStepChar θ) ^ (m + 1) =
            twistedStepChar θ * (1 - (twistedStepChar θ) ^ m) + (1 - twistedStepChar θ) by ring]
        calc _ ≤ ‖twistedStepChar θ‖ * ‖1 - (twistedStepChar θ) ^ m‖ + ‖1 - twistedStepChar θ‖ :=
              (norm_add_le _ _).trans_eq (by rw [norm_mul])
          _ ≤ 1 * ((m : ℝ) * ‖twistedStepChar θ - 1‖) + ‖twistedStepChar θ - 1‖ := by
              rw [norm_sub_rev 1 (twistedStepChar θ)]
              exact add_le_add (mul_le_mul (l1_norm_twistedStepChar_le_one θ) ihm
                (norm_nonneg _) (by positivity)) le_rfl
          _ = ((m + 1 : ℕ) : ℝ) * ‖twistedStepChar θ - 1‖ := by push_cast; ring
    exact (hind j₀).trans (by nlinarith [show (0 : ℝ) ≤ (j₀ : ℝ) by positivity])
  calc ∑ w : ZMod (3 ^ j₀),
        ‖syrTwistedDist j₀ θ w - (twistedStepChar θ) ^ j₀ * (stationarySyracuseMeasure j₀ w : ℂ)‖
      ≤ ∑ w : ZMod (3 ^ j₀), (‖syrTwistedDist j₀ θ w - syrTwistedDist j₀ 0 w‖ +
          ‖1 - (twistedStepChar θ) ^ j₀‖ * stationarySyracuseMeasure j₀ w) :=
        Finset.sum_le_sum fun w _ => by
          rw [show syrTwistedDist j₀ θ w - (twistedStepChar θ) ^ j₀ * (stationarySyracuseMeasure j₀ w : ℂ) =
              (syrTwistedDist j₀ θ w - syrTwistedDist j₀ 0 w) +
                (1 - (twistedStepChar θ) ^ j₀) * (stationarySyracuseMeasure j₀ w : ℂ) by
              rw [syrTwistedDist_zero_eq_stationarySyracuseMeasure j₀ hj0 w]; ring]
          exact (norm_add_le _ _).trans_eq (by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ((stationarySyracuseMeasure_prob j₀).1 w)])
    _ = (∑ w : ZMod (3 ^ j₀), ‖syrTwistedDist j₀ θ w - syrTwistedDist j₀ 0 w‖) +
          ‖1 - (twistedStepChar θ) ^ j₀‖ * ∑ w : ZMod (3 ^ j₀), stationarySyracuseMeasure j₀ w := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 4 * (j₀ : ℝ) * |θ| := by
        rw [(stationarySyracuseMeasure_prob j₀).2, mul_one]; linarith

theorem twisted_diff_multiscale_l1_of_step_bound
    (A : ℕ) (hA2 : 2 ≤ A) (C_A : ℝ) (hCA_pos : 0 < C_A)
    (hstep : ∀ (θ : ℝ) (j : ℕ),
      ∑ w : ZMod (3 ^ (j + 1)),
        ‖syrTwistedDist (j + 1) θ w -
          (1 / 3 : ℂ) * twistedStepChar θ *
            syrTwistedDist j θ (projMod3Pow (j + 1) j (Nat.le_succ j) w)‖ ≤
        C_A / (((j + 1 : ℕ) : ℝ) ^ A)) :
    ∀ (s : ℕ), 16 ≤ s → ∀ (θ : ℝ), |θ| ≤ Real.pi →
      let j₀ : ℕ := max 1 (Nat.sqrt (Nat.sqrt s))
      ∑ w : ZMod (3 ^ s),
        ‖syrTwistedDist s θ w - (twistedStepChar θ) ^ s * (stationarySyracuseMeasure s w : ℂ)‖ ≤
        4 * (j₀ : ℝ) * |θ| * Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2)) +
          4 * C_A / ((j₀ : ℝ) ^ (A - 2)) := by
  intro s hs θ hθ j₀
  have hj0_ge1 : 1 ≤ j₀ := le_max_left 1 _
  let L : ℕ → ℝ := fun k =>
    letI := neZero_three_pow k
    ∑ w : ZMod (3 ^ k),
      ‖syrTwistedDist k θ w - (twistedStepChar θ) ^ k * (stationarySyracuseMeasure k w : ℂ)‖
  have hsucc : ∀ k : ℕ, 1 ≤ k → L (k + 1) ≤
      ‖twistedStepChar θ‖ * L k + 2 * C_A / (((k + 1 : ℕ) : ℝ) ^ A) := fun k hk => by
    have := neZero_three_pow k
    have := neZero_three_pow (k + 1)
    let proj := projMod3Pow (k + 1) k (Nat.le_succ k)
    have hsum_proj : (∑ w : ZMod (3 ^ (k + 1)),
        ‖(1 / 3 : ℂ) * twistedStepChar θ *
          (syrTwistedDist k θ (proj w) -
            (twistedStepChar θ) ^ k * (stationarySyracuseMeasure k (proj w) : ℂ))‖) =
        ‖twistedStepChar θ‖ * L k := by
      have hf : ∀ w : ZMod (3 ^ (k + 1)),
          ‖(1 / 3 : ℂ) * twistedStepChar θ * (syrTwistedDist k θ (proj w) -
            (twistedStepChar θ) ^ k * (stationarySyracuseMeasure k (proj w) : ℂ))‖ =
          ‖twistedStepChar θ‖ * ((1 / 3 : ℝ) * ‖syrTwistedDist k θ (proj w) -
            (twistedStepChar θ) ^ k * (stationarySyracuseMeasure k (proj w) : ℂ)‖) := fun w => by
        rw [norm_mul, norm_mul, show ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num]; ring
      rw [Finset.sum_congr rfl fun w _ => hf w, ← Finset.mul_sum]
      congr 1
      have havg := projMod3Pow_succ_avg k (fun u =>
        ‖syrTwistedDist k θ u - (twistedStepChar θ) ^ k * (stationarySyracuseMeasure k u : ℂ)‖)
      have heq_avg : (1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)),
            ‖syrTwistedDist k θ (proj w) - (twistedStepChar θ) ^ k * (stationarySyracuseMeasure k (proj w) : ℂ)‖ =
          (1 / (3 : ℝ) ^ k) * ∑ w : ZMod (3 ^ (k + 1)), (1 / 3 : ℝ) *
            ‖syrTwistedDist k θ (proj w) - (twistedStepChar θ) ^ k * (stationarySyracuseMeasure k (proj w) : ℂ)‖ := by
        rw [← Finset.mul_sum, pow_succ']; ring
      change (1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)),
          ‖syrTwistedDist k θ (proj w) - (twistedStepChar θ) ^ k * (stationarySyracuseMeasure k (proj w) : ℂ)‖ =
        (1 / (3 : ℝ) ^ k) * L k at havg
      rw [heq_avg] at havg
      exact mul_left_cancel₀ (one_div_ne_zero (by positivity : (3 : ℝ) ^ k ≠ 0)) havg
    have hτ0 : twistedStepChar 0 = 1 := by unfold twistedStepChar; simp; norm_num
    have hpi_step : ∑ w : ZMod (3 ^ (k + 1)),
        ‖(twistedStepChar θ) ^ (k + 1) * ((stationarySyracuseMeasure (k + 1) w : ℂ) -
          (1 / 3 : ℂ) * (stationarySyracuseMeasure k (proj w) : ℂ))‖ ≤
        C_A / (((k + 1 : ℕ) : ℝ) ^ A) := by
      have hτ_le1 : ‖(twistedStepChar θ) ^ (k + 1)‖ ≤ 1 :=
        (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) (l1_norm_twistedStepChar_le_one θ))
      have hrew : ∀ w : ZMod (3 ^ (k + 1)),
          (stationarySyracuseMeasure (k + 1) w : ℂ) -
            (1 / 3 : ℂ) * (stationarySyracuseMeasure k (proj w) : ℂ) =
            syrTwistedDist (k + 1) 0 w -
              (1 / 3 : ℂ) * twistedStepChar 0 * syrTwistedDist k 0 (proj w) := fun w => by
        rw [syrTwistedDist_zero_eq_stationarySyracuseMeasure (k + 1) (by omega) w,
          syrTwistedDist_zero_eq_stationarySyracuseMeasure k hk (proj w), hτ0, mul_one]
      calc _ ≤ ∑ w : ZMod (3 ^ (k + 1)),
            ‖(stationarySyracuseMeasure (k + 1) w : ℂ) -
              (1 / 3 : ℂ) * (stationarySyracuseMeasure k (proj w) : ℂ)‖ :=
            Finset.sum_le_sum fun w _ => by
              rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hτ_le1
        _ ≤ C_A / (((k + 1 : ℕ) : ℝ) ^ A) := by
            simp_rw [hrew]; exact hstep 0 k
    have hpt : ∀ w : ZMod (3 ^ (k + 1)),
        ‖syrTwistedDist (k + 1) θ w -
            (twistedStepChar θ) ^ (k + 1) * (stationarySyracuseMeasure (k + 1) w : ℂ)‖ ≤
          ‖syrTwistedDist (k + 1) θ w - (1 / 3 : ℂ) * twistedStepChar θ * syrTwistedDist k θ (proj w)‖ +
            ‖(1 / 3 : ℂ) * twistedStepChar θ * (syrTwistedDist k θ (proj w) -
              (twistedStepChar θ) ^ k * (stationarySyracuseMeasure k (proj w) : ℂ))‖ +
            ‖(twistedStepChar θ) ^ (k + 1) * ((stationarySyracuseMeasure (k + 1) w : ℂ) -
              (1 / 3 : ℂ) * (stationarySyracuseMeasure k (proj w) : ℂ))‖ := fun w => by
      rw [show syrTwistedDist (k + 1) θ w -
          (twistedStepChar θ) ^ (k + 1) * (stationarySyracuseMeasure (k + 1) w : ℂ) =
        (syrTwistedDist (k + 1) θ w - (1 / 3 : ℂ) * twistedStepChar θ * syrTwistedDist k θ (proj w)) +
          (1 / 3 : ℂ) * twistedStepChar θ * (syrTwistedDist k θ (proj w) -
            (twistedStepChar θ) ^ k * (stationarySyracuseMeasure k (proj w) : ℂ)) -
          (twistedStepChar θ) ^ (k + 1) * ((stationarySyracuseMeasure (k + 1) w : ℂ) -
            (1 / 3 : ℂ) * (stationarySyracuseMeasure k (proj w) : ℂ)) by rw [pow_succ']; ring]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    calc L (k + 1)
        ≤ ∑ w : ZMod (3 ^ (k + 1)), (‖syrTwistedDist (k + 1) θ w -
              (1 / 3 : ℂ) * twistedStepChar θ * syrTwistedDist k θ (proj w)‖ +
            ‖(1 / 3 : ℂ) * twistedStepChar θ * (syrTwistedDist k θ (proj w) -
              (twistedStepChar θ) ^ k * (stationarySyracuseMeasure k (proj w) : ℂ))‖ +
            ‖(twistedStepChar θ) ^ (k + 1) * ((stationarySyracuseMeasure (k + 1) w : ℂ) -
              (1 / 3 : ℂ) * (stationarySyracuseMeasure k (proj w) : ℂ))‖) :=
          Finset.sum_le_sum fun w _ => hpt w
      _ ≤ ‖twistedStepChar θ‖ * L k + 2 * C_A / (((k + 1 : ℕ) : ℝ) ^ A) := by
          simp_rw [Finset.sum_add_distrib, hsum_proj]
          have hs := hstep θ k
          dsimp [proj] at *; rw [show 2 * C_A / (((k + 1 : ℕ) : ℝ) ^ A) =
            C_A / (((k + 1 : ℕ) : ℝ) ^ A) + C_A / (((k + 1 : ℕ) : ℝ) ^ A) by ring]
          linarith [hs, hpi_step]
  have htel : ∀ d : ℕ, L (j₀ + d) ≤ ‖twistedStepChar θ‖ ^ d * L j₀ +
      ∑ i ∈ Finset.range d, 2 * C_A / (((j₀ + i + 1 : ℕ) : ℝ) ^ A) := fun d => by
    induction d with
    | zero => simp
    | succ d ih =>
      have hc := hsucc (j₀ + d) (by omega)
      have hmul := mul_le_mul_of_nonneg_left ih (norm_nonneg (twistedStepChar θ))
      have hpow_rew : ‖twistedStepChar θ‖ * (‖twistedStepChar θ‖ ^ d * L j₀ +
          ∑ i ∈ Finset.range d, 2 * C_A / (((j₀ + i + 1 : ℕ) : ℝ) ^ A)) =
          ‖twistedStepChar θ‖ ^ (d + 1) * L j₀ +
          ‖twistedStepChar θ‖ * ∑ i ∈ Finset.range d, 2 * C_A / (((j₀ + i + 1 : ℕ) : ℝ) ^ A) := by
        rw [pow_succ']; ring
      rw [hpow_rew] at hmul
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range d, 2 * C_A / (((j₀ + i + 1 : ℕ) : ℝ) ^ A) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hτ1 := mul_le_of_le_one_left hsum_nn (l1_norm_twistedStepChar_le_one θ)
      rw [Nat.add_succ, Finset.sum_range_succ]; linarith
  have hj0_2_le : 2 * j₀ ≤ s := by
    dsimp [j₀]
    have ht : Nat.sqrt (Nat.sqrt s) ≤ s / 2 := by
      set t := Nat.sqrt (Nat.sqrt s)
      have ht2 : t * t ≤ Nat.sqrt s := Nat.sqrt_le (Nat.sqrt s)
      have hs2 : Nat.sqrt s * Nat.sqrt s ≤ s := Nat.sqrt_le s
      by_cases ht1 : t ≤ 1
      · omega
      · have h2t : 2 * t ≤ t * t := by nlinarith
        have hself : Nat.sqrt s ≤ Nat.sqrt s * Nat.sqrt s := Nat.le_mul_self (Nat.sqrt s)
        omega
    omega
  set d : ℕ := s - j₀
  have hkd : j₀ + d = s := by omega
  have h2d : s ≤ 2 * d := by omega
  have hmain := htel d; rw [hkd] at hmain
  have hτd : ‖twistedStepChar θ‖ ^ d ≤
      Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2)) := by
    have hτ_sq : ‖twistedStepChar θ‖ ^ 2 ≤ Real.exp (-((8 / (9 * Real.pi ^ 2)) * θ ^ 2)) :=
      (twisted_geometric_characteristic_modulus_and_gaussian_decay.2.2 θ hθ).1.trans
        (twisted_geometric_characteristic_modulus_and_gaussian_decay.2.2 θ hθ).2
    have hsq_le : (‖twistedStepChar θ‖ ^ d) ^ 2 ≤
        (Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2))) ^ 2 := by
      rw [show (‖twistedStepChar θ‖ ^ d) ^ 2 = (‖twistedStepChar θ‖ ^ 2) ^ d by
        rw [← pow_mul, mul_comm, pow_mul]]
      calc (‖twistedStepChar θ‖ ^ 2) ^ d
          ≤ (Real.exp (-((8 / (9 * Real.pi ^ 2)) * θ ^ 2))) ^ d := pow_le_pow_left₀ (by positivity) hτ_sq d
        _ = Real.exp (-((8 * (d : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-((4 * (s : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2)) := by
            apply Real.exp_le_exp.mpr
            have hsd : (s : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast h2d
            have hc := mul_le_mul_of_nonneg_right (by linarith : 4 * (s : ℝ) ≤ 8 * (d : ℝ))
              (by positivity : 0 ≤ θ ^ 2 / (9 * Real.pi ^ 2))
            linarith [show (4 * (s : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2 = (4 * (s : ℝ)) * (θ ^ 2 / (9 * Real.pi ^ 2)) by ring,
              show (8 * (d : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2 = (8 * (d : ℝ)) * (θ ^ 2 / (9 * Real.pi ^ 2)) by ring]
        _ = (Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2))) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hsq_le
  have hterm1 : ‖twistedStepChar θ‖ ^ d * L j₀ ≤
      4 * (j₀ : ℝ) * |θ| * Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2)) :=
    (mul_le_mul hτd (twisted_base_l1_bound j₀ hj0_ge1 θ) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hterm2 : ∑ i ∈ Finset.range d, 2 * C_A / (((j₀ + i + 1 : ℕ) : ℝ) ^ A) ≤
      4 * C_A / ((j₀ : ℝ) ^ (A - 2)) := by
    have hpt : ∀ i ∈ Finset.range d,
        2 * C_A / (((j₀ + i + 1 : ℕ) : ℝ) ^ A) ≤
          (2 * C_A / ((j₀ : ℝ) ^ (A - 2))) * (1 / (((j₀ + i + 1 : ℕ) : ℝ) ^ 2)) := fun i _ => by
      have hpow_sp : ((j₀ + i + 1 : ℕ) : ℝ) ^ A =
          ((j₀ + i + 1 : ℕ) : ℝ) ^ (A - 2) * ((j₀ + i + 1 : ℕ) : ℝ) ^ 2 := by
        conv_lhs => rw [show A = (A - 2) + 2 by omega, pow_add]
      have hpow_le : (j₀ : ℝ) ^ (A - 2) ≤ ((j₀ + i + 1 : ℕ) : ℝ) ^ (A - 2) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : j₀ ≤ j₀ + i + 1)) (A - 2)
      rw [hpow_sp]
      calc 2 * C_A / (((j₀ + i + 1 : ℕ) : ℝ) ^ (A - 2) * ((j₀ + i + 1 : ℕ) : ℝ) ^ 2)
          = (2 * C_A / ((j₀ + i + 1 : ℕ) : ℝ) ^ (A - 2)) * (1 / ((j₀ + i + 1 : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ (2 * C_A / (j₀ : ℝ) ^ (A - 2)) * (1 / ((j₀ + i + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le)
              (by positivity)
    have hsum_ico : ∑ i ∈ Finset.range d, (1 / (((j₀ + i + 1 : ℕ) : ℝ) ^ 2)) ≤ 2 := by
      have hinj : Set.InjOn (fun i => j₀ + i + 1) (Finset.range d : Set ℕ) :=
        fun _ _ _ _ h => by dsimp at h; omega
      have hsub_set : (Finset.range d).image (fun i => j₀ + i + 1) ⊆ Finset.Ico 1 (s + 1) := by
        intro k hk; rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        exact Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hsub_set
        (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2)) (fun _ _ _ => by positivity)
      rw [Finset.sum_image hinj] at hsub
      exact hsub.trans (stepPow_sum_inv_sq_ico_le_two (s + 1))
    calc ∑ i ∈ Finset.range d, 2 * C_A / (((j₀ + i + 1 : ℕ) : ℝ) ^ A)
        ≤ ∑ i ∈ Finset.range d, (2 * C_A / ((j₀ : ℝ) ^ (A - 2))) * (1 / (((j₀ + i + 1 : ℕ) : ℝ) ^ 2)) :=
          Finset.sum_le_sum hpt
      _ = (2 * C_A / ((j₀ : ℝ) ^ (A - 2))) * ∑ i ∈ Finset.range d, (1 / (((j₀ + i + 1 : ℕ) : ℝ) ^ 2)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * C_A / ((j₀ : ℝ) ^ (A - 2))) * 2 :=
          mul_le_mul_of_nonneg_left hsum_ico (by positivity)
      _ = 4 * C_A / ((j₀ : ℝ) ^ (A - 2)) := by ring
  exact hmain.trans (add_le_add hterm1 hterm2)

theorem twisted_diff_multiscale_l1_bound
    (hdec_all : AllLevelTwistedFourierDecay) (A : ℕ) (hA2 : 2 ≤ A) :
    ∃ C_A : ℝ, 0 < C_A ∧ ∀ (s : ℕ), 16 ≤ s → ∀ (θ : ℝ), |θ| ≤ Real.pi →
      let j₀ : ℕ := max 1 (Nat.sqrt (Nat.sqrt s))
      ∑ w : ZMod (3 ^ s),
        ‖syrTwistedDist s θ w - (twistedStepChar θ) ^ s * (stationarySyracuseMeasure s w : ℂ)‖ ≤
        4 * (j₀ : ℝ) * |θ| * Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * θ ^ 2)) +
          4 * C_A / ((j₀ : ℝ) ^ (A - 2)) := by
  obtain ⟨C_A, hCA_pos, hstep⟩ := twisted_liftDiffC_l1_inv_pow_decay hdec_all A
  exact ⟨C_A, hCA_pos, twisted_diff_multiscale_l1_of_step_bound A hA2 C_A hCA_pos hstep⟩

/-! ## 3. Slice Mean DFT Error & General Gaussian Frequency Sum -/

private lemma sum_syrTwistedDist_eq_pow (j : ℕ) (θ : ℝ) :
    letI := neZero_three_pow j
    ∑ w : ZMod (3 ^ j), syrTwistedDist j θ w = (twistedStepChar θ) ^ j := by
  induction j with
  | zero =>
    have h0 : ∀ w : ZMod (3 ^ 0), syrTwistedDist 0 θ w = 1 := fun w => by
      have h_eq : ∀ u v : ZMod (3 ^ 0), u = v := fun u v => by
        have hu : u.val = 0 := by have := u.val_lt; omega
        have hv : v.val = 0 := by have := v.val_lt; omega
        rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val v, hu, hv]
      have hw : syracIterOffset (halfMod3Pow 0) ([] : List ℕ) = w := h_eq _ w
      unfold syrTwistedDist; simp [geomTupleExpect, hw]
    have hcard1 : (Finset.univ : Finset (ZMod (3 ^ 0))).card = 1 := by
      rw [Finset.card_univ, ZMod.card]; norm_num
    rw [Finset.sum_congr rfl fun w _ => h0 w, Finset.sum_const, hcard1, one_smul, pow_zero]
  | succ j ih =>
    have := neZero_three_pow j; have := neZero_three_pow (j + 1)
    have hsplit : ∑ w : ZMod (3 ^ (j + 1)), syrTwistedDist (j + 1) θ w =
        ∑ u : ZMod (3 ^ j), marginal3C (j + 1) j (Nat.le_succ j) (syrTwistedDist (j + 1) θ) u := by
      unfold marginal3C; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => by
        rw [Finset.sum_congr rfl fun u _ => by rw [eq_comm],
          Finset.sum_ite_eq Finset.univ (projMod3Pow (j + 1) j (Nat.le_succ j) w)]
        simp
    rw [hsplit]
    simp_rw [marginal3C_syrTwistedDist j θ, ← Finset.mul_sum, ih, pow_succ']

theorem sliceDFT_q_sub_stepChar_pow_le (s r : ℕ) (hs : 1 ≤ s) (hr : r < 3 * s + 1) :
    let M := 3 * s + 1
    let F := canonicalDriftSlice s
    let law := syrTupleJointLaw s M
    ‖sliceDFT M (fun a => if a ∈ F then syrSliceQ s F law a else 0) r -
        (twistedStepChar (centeredDFTAngle M r)) ^ s‖ ≤
      3 * (18 / 19 : ℝ) ^ (s / 4) := by
  intro M F law
  have := neZero_three_pow s
  have hsum_dft : sliceDFT M (fun a => if a ∈ F then syrSliceQ s F law a else 0) r =
      ∑ w : ZMod (3 ^ s), sliceDFT M (fun a => if a ∈ F then law a w else 0) r := by
    unfold sliceDFT syrSliceQ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ F
    · simp only [ha, ↓reduceIte, Complex.ofReal_sum, Finset.sum_mul]
    · simp [ha]
  rw [hsum_dft, ← sum_syrTwistedDist_eq_pow s (centeredDFTAngle M r), ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((trk31_sliceDFT_sub_syrTwistedDist_sum_norm_le s r hs hr).trans
    (trk31_slice_tail_decay s))

end
end PostTaoBridge.TwistedMultiscaleDiffL1

/- APAF Bioinformatics | TwistedMultiscaleDiffL1.lean | Approved | 2026-12-09 -/
