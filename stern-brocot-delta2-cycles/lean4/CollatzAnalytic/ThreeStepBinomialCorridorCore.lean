/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import CollatzAnalytic.Swap3MeanderTransferOperatorCore

/-!
# Large-Angle Contraction, Exact `3`-Adic Down-Step Propagation, & Sloped `m_C = 1` Corridor (`Track 31A`)

Supports `MultiStepMeanderConeContractionCore` by proving:
1. **`large_srem_single_step_row_le_399_div_400`:** For every cushioned interior row `(r, a)` with
   `2 ^ (L - 3 * r) < 20 * |srem (L - 3 * r) (proj3Residue L ξ r a)|`, Jordan/Taylor lower-angle
   separation forces the normalised 1D step row sum below `399 / 400`.
2. **`small_srem_div3_proj3Residue_step` & `small_srem_div9_proj3Residue_two_step`:** Inside the
   `1 / 20` small-`srem` box, exact divisibility `3 ∣ s₀` (`9 ∣ s₀`) propagates directly to
   `srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + 1)) = s₀ / 3` (and `s₀ / 9` at step `r + 2`)
   without modular wrap-around, accompanied by lower bounds `3 * ‖stateFactor1C‖ ≥ 1` and
   `3 * ‖stateFactor2C‖ ≥ 3 / 2`.
3. **`noncontracting_three_step_corridor_isolation`:** Any cushioned non-contracting state where
   `27 ∣ srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)` inside the bulk constant-`Z` regime cannot yield
   `m_C = 1` for even or `{2, 3}`-smooth `k` (`u < a₀ + 1`), and for general `k` locks `(r₀, a₀)`
   into the unique sloped corridor `a₀ + 4 ≤ v` and `20 * 3 ^ (v - a₀ - 1) ≤ 2 ^ (L - 3 * r₀)`.
-/

namespace CollatzAnalytic.ThreeStepBinomialCorridorCore

open scoped BigOperators
open Real
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.GeneralKConstantZBulkUniquenessCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore

private instance instNeZeroTwoPowTSBC (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Projection Residue Character & Norm Identities (Public Helpers) -/

lemma threeStep_castHom_inv3 {L M : ℕ} (hML : M ≤ L) :
    ZMod.castHom (pow_dvd_pow 2 hML) (ZMod (2 ^ M)) (inv3ZMod L) = inv3ZMod M := by
  let f := ZMod.castHom (pow_dvd_pow 2 hML) (ZMod (2 ^ M))
  have h1 : (3 : ZMod (2 ^ M)) * f (inv3ZMod L) = 1 := by
    have hz : f (3 : ZMod (2 ^ L)) = (3 : ZMod (2 ^ M)) := by
      change f ((3 : ℕ) : ZMod (2 ^ L)) = ((3 : ℕ) : ZMod (2 ^ M))
      exact map_natCast f 3
    calc (3 : ZMod (2 ^ M)) * f (inv3ZMod L)
        = f (3 : ZMod (2 ^ L)) * f (inv3ZMod L) := by rw [hz]
      _ = f ((3 : ZMod (2 ^ L)) * inv3ZMod L) := (map_mul f _ _).symm
      _ = f 1 := by rw [three_inv3_cancel L]
      _ = 1 := map_one f
  calc f (inv3ZMod L) = (inv3ZMod M * (3 : ZMod (2 ^ M))) * f (inv3ZMod L) := by
        rw [mul_comm (inv3ZMod M) 3, three_inv3_cancel M, one_mul]
    _ = inv3ZMod M * ((3 : ZMod (2 ^ M)) * f (inv3ZMod L)) := by ring
    _ = inv3ZMod M := by rw [h1, mul_one]

lemma threeStep_eZMod_two_pow_mul {L r : ℕ} (hr : 3 * r ≤ L) (y : ZMod (2 ^ L)) :
    let M := L - 3 * r
    let yM := ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * r))) (ZMod (2 ^ M)) y
    eZMod L ((2 : ZMod (2 ^ L)) ^ (3 * r) * y) = eZMod M yM := by
  intro M yM
  have hLM : 3 * r + M = L := by dsimp [M]; omega
  have hy_eq : (y.val : ZMod (2 ^ L)) = y := ZMod.natCast_zmod_val y
  have hyM_val : yM.val = y.val % 2 ^ M := by
    let g := ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le L (3 * r))) (ZMod (2 ^ M))
    have hc : yM = ((y.val : ℕ) : ZMod (2 ^ M)) := by
      change g y = ((y.val : ℕ) : ZMod (2 ^ M))
      conv_lhs => rw [← hy_eq]
      exact map_natCast g y.val
    rw [hc, ZMod.val_natCast]
  have hdiv : y.val = 2 ^ M * (y.val / 2 ^ M) + yM.val := by
    rw [hyM_val]; exact (Nat.div_add_mod y.val (2 ^ M)).symm
  have hmod_eq : ((2 : ZMod (2 ^ L)) ^ (3 * r) * y) = ((2 ^ (3 * r) * yM.val : ℕ) : ZMod (2 ^ L)) := by
    conv_lhs => rw [← hy_eq, hdiv]
    push_cast
    have hpowL : ((2 ^ L : ℕ) : ZMod (2 ^ L)) = 0 := ZMod.natCast_self _
    have hpow_mul : (2 : ZMod (2 ^ L)) ^ (3 * r) * (2 : ZMod (2 ^ L)) ^ M = 0 := by
      rw [← pow_add, hLM]; exact_mod_cast hpowL
    calc (2 : ZMod (2 ^ L)) ^ (3 * r) * ((2 : ZMod (2 ^ L)) ^ M * ((y.val / 2 ^ M : ℕ) : ZMod (2 ^ L)) + (yM.val : ZMod (2 ^ L)))
        = ((2 : ZMod (2 ^ L)) ^ (3 * r) * (2 : ZMod (2 ^ L)) ^ M) * ((y.val / 2 ^ M : ℕ) : ZMod (2 ^ L)) +
            (2 : ZMod (2 ^ L)) ^ (3 * r) * (yM.val : ZMod (2 ^ L)) := by ring
      _ = (2 : ZMod (2 ^ L)) ^ (3 * r) * (yM.val : ZMod (2 ^ L)) := by rw [hpow_mul, zero_mul, zero_add]
  rw [hmod_eq, eZMod_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val yM, eZMod_natCast]
  congr 1
  have h2r_ne : ((2 ^ (3 * r) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero (3 * r) (by decide : 2 ≠ 0))
  have h2M_ne : ((2 ^ M : ℕ) : ℂ) ≠ 0 := two_pow_complex_ne_zero M
  have h2L_eq : ((2 ^ L : ℕ) : ℂ) = ((2 ^ (3 * r) : ℕ) : ℂ) * ((2 ^ M : ℕ) : ℂ) := by
    rw [← Nat.cast_mul, ← pow_add, hLM]
  rw [h2L_eq]
  push_cast
  field_simp [h2r_ne, h2M_ne]

lemma threeStep_eZMod_nat_mul_neg (M m : ℕ) (u : ZMod (2 ^ M)) :
    eZMod M (-((m : ℕ) * u)) = (eZMod M (-u)) ^ m := by
  induction m with
  | zero => simp [eZMod_zero]
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, neg_add, eZMod_add, ih, pow_succ]

lemma threeStep_eZMod_neg_eq_exp_srem (M : ℕ) (u : ZMod (2 ^ M)) :
    eZMod M (-u) = Complex.exp (((2 * Real.pi * (srem M u : ℝ) / (2 ^ M : ℝ) : ℝ) : ℂ) * Complex.I) := by
  let s : ℤ := srem M u
  have h2M_neC : ((2 ^ M : ℕ) : ℂ) ≠ 0 := two_pow_complex_ne_zero M
  have he : eZMod M u = Complex.exp (-((2 * Real.pi * (s : ℝ) / (2 ^ M : ℝ) : ℝ) : ℂ) * Complex.I) := by
    unfold s srem
    split_ifs with hle
    · unfold eZMod; congr 1; push_cast; ring
    · unfold eZMod
      have hdiff : -(2 * (Real.pi : ℂ) * Complex.I * (u.val : ℂ) / ((2 ^ M : ℕ) : ℂ)) =
          -((2 * (Real.pi : ℝ) * (((u.val : ℤ) - (2 ^ M : ℤ) : ℤ) : ℝ) / (2 ^ M : ℝ) : ℝ) : ℂ) * Complex.I +
            ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; field_simp [h2M_neC]; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [eZMod_neg, he, ← Complex.exp_neg]
  congr 1; simp [s]

lemma threeStep_eZMod_factor_shift_eq {L r a m : ℕ} (hrL : 3 * r < L) (ξ : ZMod (2 ^ L)) :
    let u := proj3Residue L ξ r a
    let θ : ℝ := 2 * Real.pi * (srem (L - 3 * r) u : ℝ) / (2 ^ (L - 3 * r) : ℝ)
    eZMod L (-((m : ℕ) * (ξ * ((2 : ZMod (2 ^ L)) ^ (3 * r) * (inv3ZMod L) ^ (a + 1))))) =
      Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I) := by
  intro u θ
  have ha : -((m : ℕ) * (ξ * ((2 : ZMod (2 ^ L)) ^ (3 * r) * (inv3ZMod L) ^ (a + 1)))) =
      (2 : ZMod (2 ^ L)) ^ (3 * r) * (-((m : ℕ) * (ξ * (inv3ZMod L) ^ (a + 1)))) := by
    ring
  rw [ha, threeStep_eZMod_two_pow_mul (by omega : 3 * r ≤ L), map_neg, map_mul, map_natCast]
  change eZMod (L - 3 * r) (-((m : ℕ) * u)) = _
  rw [threeStep_eZMod_nat_mul_neg (L - 3 * r) m u, threeStep_eZMod_neg_eq_exp_srem (L - 3 * r) u,
    ← Complex.exp_nat_mul]
  congr 1
  dsimp [θ]
  push_cast
  ring

lemma swap3StepMat_row_sum_le_trig (L r a : ℕ) (hcush : IsMeanderCushionedInterior r a) (ξ : ZMod (2 ^ L)) :
    (∑ a' ∈ Finset.range (L + 1), swap3StepMat L ξ r a a') ≤
      2 + 3 * ‖stateFactor1C L ξ r a‖ + 3 * ‖stateFactor2C L ξ r a‖ := by
  unfold IsMeanderCushionedInterior at hcush
  have hblockWeight_nn : ∀ t : Bool × Bool × Bool, 0 ≤ blockWeight L ξ r a t.1 t.2.1 t.2.2 := by
    intro t; unfold blockWeight; split_ifs <;> positivity
  have hsum_le_all : (∑ a' ∈ Finset.range (L + 1), swap3StepMat L ξ r a a') ≤
      ∑ t : Bool × Bool × Bool, blockWeight L ξ r a t.1 t.2.1 t.2.2 := by
    unfold swap3StepMat
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    let target := a + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0)
    have hsplit : ∀ a' : ℕ, (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ target = a'
        then blockWeight L ξ r a t.1 t.2.1 t.2.2 else 0) ≤
        if target = a' then blockWeight L ξ r a t.1 t.2.1 t.2.2 else 0 := by
      intro a'; split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.2 h2
      · exact hblockWeight_nn t
      · exact le_rfl
    calc ∑ a' ∈ Finset.range (L + 1),
            (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ target = a'
              then blockWeight L ξ r a t.1 t.2.1 t.2.2 else 0)
        ≤ ∑ a' ∈ Finset.range (L + 1),
            (if target = a' then blockWeight L ξ r a t.1 t.2.1 t.2.2 else 0) :=
            Finset.sum_le_sum fun a' _ => hsplit a'
      _ ≤ blockWeight L ξ r a t.1 t.2.1 t.2.2 := by
            by_cases hm : target ∈ Finset.range (L + 1)
            · rw [Finset.sum_eq_single target]
              · simp
              · intro x _ hx; simp [hx.symm]
              · intro h; exact absurd hm h
            · simp only [Finset.sum_ite_eq, hm, ↓reduceIte, hblockWeight_nn t]
  have hall_eq : (∑ t : Bool × Bool × Bool, blockWeight L ξ r a t.1 t.2.1 t.2.2) =
      2 + 3 * ‖stateFactor1C L ξ r a‖ + 3 * ‖stateFactor2C L ξ r a‖ := by
    have hc1 : 2 ^ (3 * r + 1) < 3 ^ a :=
      lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) hcush
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, blockWeight]
    simp [hcush, hc1]; ring
  linarith

lemma threeStep_norm_stateFactor1_le_one (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) :
    ‖stateFactor1C L ξ r a‖ ≤ 1 := by
  unfold stateFactor1C
  have htri : ‖1 + eZMod L (-(ξ * ((2 : ZMod (2 ^ L)) ^ (3 * r) * (inv3ZMod L) ^ (a + 1)))) +
      eZMod L (-(3 * (ξ * ((2 : ZMod (2 ^ L)) ^ (3 * r) * (inv3ZMod L) ^ (a + 1)))))‖ ≤ 3 := by
    calc _ ≤ ‖(1 : ℂ) + eZMod L _‖ + ‖eZMod L _‖ := norm_add_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖eZMod L _‖) + ‖eZMod L _‖ := by gcongr; exact norm_add_le _ _
      _ = 3 := by simp [norm_eZMod]; norm_num
  rw [norm_div, Complex.norm_ofNat]
  linarith

lemma norm_stateFactor2_le_one (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) :
    ‖stateFactor2C L ξ r a‖ ≤ 1 := by
  unfold stateFactor2C
  have htri : ‖1 + eZMod L (-(2 * (ξ * ((2 : ZMod (2 ^ L)) ^ (3 * r) * (inv3ZMod L) ^ (a + 2))))) +
      eZMod L (-(5 * (ξ * ((2 : ZMod (2 ^ L)) ^ (3 * r) * (inv3ZMod L) ^ (a + 2)))))‖ ≤ 3 := by
    calc _ ≤ ‖(1 : ℂ) + eZMod L _‖ + ‖eZMod L _‖ := norm_add_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖eZMod L _‖) + ‖eZMod L _‖ := by gcongr; exact norm_add_le _ _
      _ = 3 := by simp [norm_eZMod]; norm_num
  rw [norm_div, Complex.norm_ofNat]
  linarith

/-! ## 2. Large-Angle Contraction Outside the `1 / 20` Small-`srem` Box (`399 / 400`) -/

/-- **Large-Angle Single-Step Contraction (`Track 31A`):**
if `(r, a)` is meander-cushioned (`2 ^ (3 * r + 2) < 3 ^ a`, `3 * r < L`) and lies outside the
`1 / 20` small-`srem` box (`2 ^ (L - 3 * r) < 20 * |srem (L - 3 * r) (proj3Residue L ξ r a)|`),
the normalised 1D step row sum contracts strictly below `399 / 400`. -/
theorem large_srem_trig_row_le_399_div_400 {L r a : ℕ} (hrL : 3 * r < L)
    (ξ : ZMod (2 ^ L))
    (hlarge : (2 : ℤ) ^ (L - 3 * r) < 20 * |srem (L - 3 * r) (proj3Residue L ξ r a)|) :
    (2 + 3 * ‖stateFactor1C L ξ r a‖ + 3 * ‖stateFactor2C L ξ r a‖) / 8 ≤ (399 / 400 : ℝ) := by
  let u₁ := proj3Residue L ξ r a
  let M := L - 3 * r
  let s₁ := srem M u₁
  let θ₁ : ℝ := 2 * Real.pi * (s₁ : ℝ) / (2 ^ M : ℝ)
  have h2M_pos : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
  have h1_eq : 3 * ‖stateFactor1C L ξ r a‖ =
      ‖(1 : ℂ) + Complex.exp ((θ₁ : ℂ) * Complex.I) +
        Complex.exp (((3 * θ₁ : ℝ) : ℂ) * Complex.I)‖ := by
    unfold stateFactor1C
    rw [norm_div, Complex.norm_ofNat, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    have h1 := threeStep_eZMod_factor_shift_eq (r := r) (a := a) (m := 1) hrL ξ
    have h3 := threeStep_eZMod_factor_shift_eq (r := r) (a := a) (m := 3) hrL ξ
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h3
    rw [h1, h3]
  have htri : 3 * ‖stateFactor1C L ξ r a‖ ≤ ‖(1 : ℂ) + Complex.exp ((θ₁ : ℂ) * Complex.I)‖ + 1 := by
    rw [h1_eq]
    calc ‖(1 : ℂ) + Complex.exp ((θ₁ : ℂ) * Complex.I) +
            Complex.exp (((3 * θ₁ : ℝ) : ℂ) * Complex.I)‖
        ≤ ‖(1 : ℂ) + Complex.exp ((θ₁ : ℂ) * Complex.I)‖ +
            ‖Complex.exp (((3 * θ₁ : ℝ) : ℂ) * Complex.I)‖ := norm_add_le _ _
      _ = ‖(1 : ℂ) + Complex.exp ((θ₁ : ℂ) * Complex.I)‖ + 1 := by
            rw [Complex.norm_exp_ofReal_mul_I]
  have hsq2 : ‖(1 : ℂ) + Complex.exp ((θ₁ : ℂ) * Complex.I)‖ ^ 2 = 2 + 2 * Real.cos θ₁ := by
    let z : ℂ := 1 + Complex.exp ((θ₁ : ℂ) * Complex.I)
    have hre : z.re = 1 + Real.cos θ₁ := by simp [z, Complex.exp_mul_I, Complex.cos_ofReal_re]
    have him : z.im = Real.sin θ₁ := by simp [z, Complex.exp_mul_I, Complex.sin_ofReal_re]
    rw [← Complex.normSq_eq_norm_sq]
    change Complex.normSq z = _
    rw [Complex.normSq_apply, hre, him]
    nlinarith [Real.sin_sq_add_cos_sq θ₁]
  have hs1_loR : (2 ^ M : ℝ) < 20 * |(s₁ : ℝ)| := by exact_mod_cast hlarge
  have hs1_hiR : 2 * |(s₁ : ℝ)| ≤ (2 ^ M : ℝ) := by
    exact_mod_cast abs_two_mul_srem_le M u₁
  have habs_theta_lo : 3 / 10 < |θ₁| := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have htheta_eq : |θ₁| = 2 * Real.pi * |(s₁ : ℝ)| / (2 ^ M : ℝ) := by
      dsimp [θ₁]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos h2M_pos]
    rw [htheta_eq, lt_div_iff₀ h2M_pos]
    nlinarith [Real.pi_pos]
  have habs_theta_hi : |θ₁| ≤ Real.pi := by
    have htheta_eq : |θ₁| = 2 * Real.pi * |(s₁ : ℝ)| / (2 ^ M : ℝ) := by
      dsimp [θ₁]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos h2M_pos]
    rw [htheta_eq, div_le_iff₀ h2M_pos]
    nlinarith [Real.pi_pos]
  have hcos_le : Real.cos θ₁ ≤ 956 / 1000 := by
    have hsin_gt : 149 / 1000 < Real.sin (3 / 20) := by
      have hs := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 3 / 20)
      linarith
    have hsin_sq : (149 / 1000 : ℝ) ^ 2 < Real.sin (3 / 20) ^ 2 := by
      nlinarith
    have hcos_3_10 : Real.cos (3 / 10) ≤ 956 / 1000 := by
      have hid := Real.sin_sq_eq_half_sub (3 / 20 : ℝ)
      have h2x : (2 : ℝ) * (3 / 20) = 3 / 10 := by norm_num
      rw [h2x] at hid
      linarith
    have hmono : Real.cos |θ₁| ≤ Real.cos (3 / 10) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) habs_theta_hi habs_theta_lo.le
    rw [Real.cos_abs] at hmono
    exact le_trans hmono hcos_3_10
  have hpair_le : ‖(1 : ℂ) + Complex.exp ((θ₁ : ℂ) * Complex.I)‖ ≤ 198 / 100 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hsq2]; linarith
  have hf2 := norm_stateFactor2_le_one L ξ r a
  linarith

/-- **Large-Angle Single-Step Contraction (`Track 31A`):**
if `(r, a)` is meander-cushioned (`2 ^ (3 * r + 2) < 3 ^ a`, `3 * r < L`) and lies outside the
`1 / 20` small-`srem` box (`2 ^ (L - 3 * r) < 20 * |srem (L - 3 * r) (proj3Residue L ξ r a)|`),
the normalised 1D step row sum contracts strictly below `399 / 400`. -/
theorem large_srem_single_step_row_le_399_div_400 {L r a : ℕ} (hrL : 3 * r < L)
    (hcush : IsMeanderCushionedInterior r a) (ξ : ZMod (2 ^ L))
    (hlarge : (2 : ℤ) ^ (L - 3 * r) < 20 * |srem (L - 3 * r) (proj3Residue L ξ r a)|) :
    (∑ a' ∈ Finset.range (L + 1), swap3StepMat L ξ r a a') / 8 ≤ (399 / 400 : ℝ) := by
  have hrow := swap3StepMat_row_sum_le_trig L r a hcush ξ
  have htrig := large_srem_trig_row_le_399_div_400 hrL ξ hlarge
  linarith

/-! ## 3. Exact `3`-Adic Down-Step Propagation & Lower-Bound Bounds Inside `1 / 20` Box -/

/-- When `3 * (r + 1) < L`, `s₀ = 3 * t`, and `2 * |t| < 2 ^ (L - 3 * (r + 1))`, the signed residue
at `(r + 1, a + 1)` equals `t` with zero modular wrap-around. -/
theorem small_srem_div3_proj3Residue_step_of_lt {L r a : ℕ} (hrL1 : 3 * (r + 1) < L)
    (ξ : ZMod (2 ^ L)) {t : ℤ}
    (ht_lt : 2 * |t| < (2 : ℤ) ^ (L - 3 * (r + 1)))
    (hs0 : srem (L - 3 * r) (proj3Residue L ξ r a) = 3 * t) :
    srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + 1)) = t := by
  let M₀ := L - 3 * r
  let M₁ := L - 3 * (r + 1)
  have hM1_le : M₁ ≤ M₀ := by dsimp [M₀, M₁]; omega
  let u₀ := proj3Residue L ξ r a
  let u₁ := proj3Residue L ξ (r + 1) (a + 1)
  let f : ZMod (2 ^ M₀) →+* ZMod (2 ^ M₁) := ZMod.castHom (pow_dvd_pow 2 hM1_le) (ZMod (2 ^ M₁))
  have hu1_cast : u₁ = f (u₀ * inv3ZMod M₀) := by
    unfold u₁ u₀ proj3Residue
    have hML0 : M₀ ≤ L := Nat.sub_le L (3 * r)
    have hML1 : M₁ ≤ L := Nat.sub_le L (3 * (r + 1))
    let g₀ := ZMod.castHom (pow_dvd_pow 2 hML0) (ZMod (2 ^ M₀))
    let g₁ := ZMod.castHom (pow_dvd_pow 2 hML1) (ZMod (2 ^ M₁))
    have hcomp : g₁ = f.comp g₀ :=
      (ZMod.castHom_comp (pow_dvd_pow 2 hM1_le) (pow_dvd_pow 2 hML0)).symm
    have heq_a : ξ * (inv3ZMod L) ^ ((a + 1) + 1) = (ξ * (inv3ZMod L) ^ (a + 1)) * inv3ZMod L := by
      rw [pow_succ, ← mul_assoc]
    change g₁ (ξ * (inv3ZMod L) ^ ((a + 1) + 1)) = f (g₀ (ξ * (inv3ZMod L) ^ (a + 1)) * inv3ZMod M₀)
    rw [heq_a, hcomp, RingHom.comp_apply, map_mul, threeStep_castHom_inv3 hML0]
  have hcast_t : ((t : ℤ) : ZMod (2 ^ M₁)) = u₁ := by
    rw [hu1_cast]
    have h3u : ((3 * t : ℤ) : ZMod (2 ^ M₀)) = u₀ := by
      rw [← hs0]; exact srem_cast_zmod M₀ u₀
    have h3m : (3 : ZMod (2 ^ M₀)) * ((t : ℤ) : ZMod (2 ^ M₀)) = u₀ := by
      simpa [Int.cast_mul, Int.cast_ofNat] using h3u
    have ht_eq : ((t : ℤ) : ZMod (2 ^ M₀)) = u₀ * inv3ZMod M₀ := by
      calc ((t : ℤ) : ZMod (2 ^ M₀))
          = (inv3ZMod M₀ * (3 : ZMod (2 ^ M₀))) * ((t : ℤ) : ZMod (2 ^ M₀)) := by
              rw [mul_comm (inv3ZMod M₀) 3, three_inv3_cancel M₀, one_mul]
        _ = ((3 : ZMod (2 ^ M₀)) * ((t : ℤ) : ZMod (2 ^ M₀))) * inv3ZMod M₀ := by ring
        _ = u₀ * inv3ZMod M₀ := by rw [h3m]
    rw [← ht_eq]
    exact (map_intCast f t).symm
  have hdvd : (2 : ℤ) ^ M₁ ∣ srem M₁ u₁ - t := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ M₁)).mp ?_
    rw [Int.cast_sub, srem_cast_zmod, hcast_t, sub_self]
  have hs1_le : 2 * |srem M₁ u₁| ≤ (2 : ℤ) ^ M₁ := abs_two_mul_srem_le M₁ u₁
  have hdiff_lt : |srem M₁ u₁ - t| < (2 : ℤ) ^ M₁ := by
    have htri : |srem M₁ u₁ - t| ≤ |srem M₁ u₁| + |t| := abs_sub _ _
    linarith
  rcases hdvd with ⟨m, hm⟩
  have hq_pos : (0 : ℤ) < (2 : ℤ) ^ M₁ := by positivity
  rw [hm, abs_mul, abs_of_pos hq_pos] at hdiff_lt
  have hm0 : m = 0 := by
    have habs_lt1 : |m| < 1 := by nlinarith [abs_nonneg m]
    rcases abs_cases m with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  subst hm0; simp at hm; exact eq_of_sub_eq_zero hm

/-- When `3 * (r + 1) < L`, `20 * |s₀| ≤ 2 ^ (L - 3 * r)`, and `s₀ = 3 * t`, the signed residue
at `(r + 1, a + 1)` equals `t` with zero modular wrap-around. -/
theorem small_srem_div3_proj3Residue_step {L r a : ℕ} (hrL1 : 3 * (r + 1) < L)
    (ξ : ZMod (2 ^ L)) {t : ℤ}
    (hsmall : 20 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r))
    (hs0 : srem (L - 3 * r) (proj3Residue L ξ r a) = 3 * t) :
    srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + 1)) = t := by
  have h2pow : (2 : ℤ) ^ (L - 3 * r) = 8 * (2 : ℤ) ^ (L - 3 * (r + 1)) := by
    rw [show L - 3 * r = (L - 3 * (r + 1)) + 3 by omega, pow_add]; ring
  have h3t : |3 * t| = 3 * |t| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)]
  have hb : 20 * |3 * t| ≤ (2 : ℤ) ^ (L - 3 * r) := by simpa [hs0] using hsmall
  have hq_pos : (0 : ℤ) < (2 : ℤ) ^ (L - 3 * (r + 1)) := by positivity
  exact small_srem_div3_proj3Residue_step_of_lt hrL1 ξ (by linarith) hs0

/-- Two-step `9 ∣ s₀` propagation from `(r, a)` to `(r + 2, a + 2)`. -/
theorem small_srem_div9_proj3Residue_two_step {L r a : ℕ} (hrL2 : 3 * (r + 2) < L)
    (ξ : ZMod (2 ^ L)) {t : ℤ}
    (hsmall : 20 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r))
    (hs0 : srem (L - 3 * r) (proj3Residue L ξ r a) = 9 * t) :
    srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + 1)) = 3 * t ∧
    srem (L - 3 * (r + 2)) (proj3Residue L ξ (r + 2) (a + 2)) = t := by
  have hrL1 : 3 * (r + 1) < L := by omega
  have h1 := small_srem_div3_proj3Residue_step hrL1 ξ hsmall (t := 3 * t) (by rw [hs0]; ring)
  have h2pow2 : (2 : ℤ) ^ (L - 3 * r) = 64 * (2 : ℤ) ^ (L - 3 * (r + 2)) := by
    rw [show L - 3 * r = (L - 3 * (r + 2)) + 6 by omega, pow_add]; ring
  have h9t : |9 * t| = 9 * |t| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 9)]
  have h0 : 20 * |9 * t| ≤ (2 : ℤ) ^ (L - 3 * r) := by simpa [hs0] using hsmall
  have hq2_pos : (0 : ℤ) < (2 : ℤ) ^ (L - 3 * (r + 2)) := by positivity
  exact ⟨h1, small_srem_div3_proj3Residue_step_of_lt hrL2 ξ (by linarith) h1⟩

private lemma re_one_add_exp_add_exp (a b : ℝ) :
    ((1 : ℂ) + Complex.exp ((a : ℂ) * Complex.I) + Complex.exp ((b : ℂ) * Complex.I)).re =
      1 + Real.cos a + Real.cos b := by
  rw [Complex.add_re, Complex.add_re, Complex.one_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]

private lemma im_one_add_exp_add_exp (a b : ℝ) :
    ((1 : ℂ) + Complex.exp ((a : ℂ) * Complex.I) + Complex.exp ((b : ℂ) * Complex.I)).im =
      Real.sin a + Real.sin b := by
  rw [Complex.add_im, Complex.add_im, Complex.one_im, zero_add,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]

/-- Lower bound `2 ≤ 3 * ‖stateFactor1C L ξ r a‖` inside the `1 / 20` small-`srem` box. -/
lemma three_mul_norm_stateFactor1_ge_two_of_small {L r a : ℕ} (hrL : 3 * r < L)
    (ξ : ZMod (2 ^ L))
    (hsmall : 20 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r)) :
    (2 : ℝ) ≤ 3 * ‖stateFactor1C L ξ r a‖ := by
  let M := L - 3 * r
  let s := srem M (proj3Residue L ξ r a)
  let θ₁ : ℝ := 2 * Real.pi * (s : ℝ) / (2 ^ M : ℝ)
  have h2M_pos : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
  let z : ℂ := (1 : ℂ) + Complex.exp ((θ₁ : ℂ) * Complex.I) +
    Complex.exp (((3 * θ₁ : ℝ) : ℂ) * Complex.I)
  have hz_eq : 3 * ‖stateFactor1C L ξ r a‖ = ‖z‖ := by
    unfold stateFactor1C
    rw [norm_div, Complex.norm_ofNat, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    have h1 := threeStep_eZMod_factor_shift_eq (r := r) (a := a) (m := 1) hrL ξ
    have h3 := threeStep_eZMod_factor_shift_eq (r := r) (a := a) (m := 3) hrL ξ
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h3
    rw [h1, h3]
  have hre : z.re = 1 + Real.cos θ₁ + Real.cos (3 * θ₁) :=
    re_one_add_exp_add_exp θ₁ (3 * θ₁)
  have hs_leR : 20 * |(s : ℝ)| ≤ (2 ^ M : ℝ) := by exact_mod_cast hsmall
  have hθ_abs : |θ₁| ≤ Real.pi / 10 := by
    have htheta_eq : |θ₁| = 2 * Real.pi * |(s : ℝ)| / (2 ^ M : ℝ) := by
      dsimp [θ₁]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos h2M_pos]
    rw [htheta_eq, div_le_div_iff₀ h2M_pos (by norm_num)]
    nlinarith [Real.pi_pos]
  have hcos1 : 1 / 2 ≤ Real.cos θ₁ := by
    have hle3 : |θ₁| ≤ Real.pi / 3 := le_trans hθ_abs (by nlinarith [Real.pi_pos])
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hle3
    rw [Real.cos_pi_div_three, Real.cos_abs] at hc
    exact hc
  have hcos3 : 1 / 2 ≤ Real.cos (3 * θ₁) := by
    have hle3 : |3 * θ₁| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      nlinarith [Real.pi_pos]
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hle3
    rw [Real.cos_pi_div_three, Real.cos_abs] at hc
    exact hc
  have hre_ge : 2 ≤ z.re := by linarith
  exact hz_eq ▸ le_trans hre_ge (Complex.re_le_norm z)

/-- Lower bound `1 ≤ 3 * ‖stateFactor1C L ξ r a‖` across the wider band
`15 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ 2 * 2 ^ (L - 3 * r)` (`|θ₁| ≤ 4 π / 15`). -/
lemma three_mul_norm_stateFactor1_ge_one_of_four_fifteenths {L r a : ℕ} (hrL : 3 * r < L)
    (ξ : ZMod (2 ^ L))
    (hband : 15 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ 2 * (2 : ℤ) ^ (L - 3 * r)) :
    (1 : ℝ) ≤ 3 * ‖stateFactor1C L ξ r a‖ := by
  let M := L - 3 * r
  let s := srem M (proj3Residue L ξ r a)
  let θ₁ : ℝ := 2 * Real.pi * (s : ℝ) / (2 ^ M : ℝ)
  have h2M_pos : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
  let z : ℂ := (1 : ℂ) + Complex.exp ((θ₁ : ℂ) * Complex.I) +
    Complex.exp (((3 * θ₁ : ℝ) : ℂ) * Complex.I)
  have hz_eq : 3 * ‖stateFactor1C L ξ r a‖ = ‖z‖ := by
    unfold stateFactor1C
    rw [norm_div, Complex.norm_ofNat, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    have h1 := threeStep_eZMod_factor_shift_eq (r := r) (a := a) (m := 1) hrL ξ
    have h3 := threeStep_eZMod_factor_shift_eq (r := r) (a := a) (m := 3) hrL ξ
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h3
    rw [h1, h3]
  have hs_leR : 15 * |(s : ℝ)| ≤ 2 * (2 ^ M : ℝ) := by exact_mod_cast hband
  have hθ_abs : |θ₁| ≤ 4 * Real.pi / 15 := by
    have htheta_eq : |θ₁| = 2 * Real.pi * |(s : ℝ)| / (2 ^ M : ℝ) := by
      dsimp [θ₁]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos h2M_pos]
    rw [htheta_eq, div_le_div_iff₀ h2M_pos (by norm_num)]
    nlinarith [Real.pi_pos]
  by_cases hsixth : |θ₁| ≤ Real.pi / 6
  · have hre : z.re = 1 + Real.cos θ₁ + Real.cos (3 * θ₁) :=
      re_one_add_exp_add_exp θ₁ (3 * θ₁)
    have hcos1 : 1 / 2 ≤ Real.cos θ₁ := by
      have hle3 : |θ₁| ≤ Real.pi / 3 := le_trans hsixth (by nlinarith [Real.pi_pos])
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hle3
      rw [Real.cos_pi_div_three, Real.cos_abs] at hc
      exact hc
    have hcos3 : 0 ≤ Real.cos (3 * θ₁) := by
      rw [← Real.cos_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, abs_nonneg θ₁], by linarith⟩
    have hre_ge : 1 ≤ z.re := by linarith
    exact hz_eq ▸ le_trans hre_ge (Complex.re_le_norm z)
  · have hgt : Real.pi / 6 ≤ |θ₁| := le_of_not_ge hsixth
    have hsin_le_half_one : 1 / 2 ≤ Real.sin |θ₁| := by
      have hpi2 : |θ₁| ≤ Real.pi / 2 := le_trans hθ_abs (by nlinarith [Real.pi_pos])
      have hs := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos, abs_nonneg θ₁], hpi2⟩ hgt
      simpa [Real.sin_pi_div_six] using hs
    have hsin_le_half_three : 1 / 2 ≤ Real.sin (3 * |θ₁|) := by
      have hpi5 : Real.pi / 6 ≤ Real.pi - 3 * |θ₁| := by linarith
      have hpi2 : Real.pi - 3 * |θ₁| ≤ Real.pi / 2 := by linarith
      have hs := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hpi2⟩ hpi5
      rw [Real.sin_pi_sub, Real.sin_pi_div_six] at hs
      exact hs
    have him : z.im = Real.sin θ₁ + Real.sin (3 * θ₁) :=
      im_one_add_exp_add_exp θ₁ (3 * θ₁)
    have habs_im : 1 ≤ |z.im| := by
      rcases le_or_gt 0 θ₁ with hnn | hneg
      · have h1 : Real.sin θ₁ = Real.sin |θ₁| := by rw [abs_of_nonneg hnn]
        have h3 : Real.sin (3 * θ₁) = Real.sin (3 * |θ₁|) := by rw [abs_of_nonneg hnn]
        rw [him, h1, h3]
        exact le_trans (by linarith) (le_abs_self _)
      · have h1 : Real.sin (-θ₁) = Real.sin |θ₁| := by rw [abs_of_neg hneg]
        have h3 : Real.sin (-(3 * θ₁)) = Real.sin (3 * |θ₁|) := by
          rw [abs_of_neg hneg]; ring_nf
        have hneg_im : -z.im = Real.sin |θ₁| + Real.sin (3 * |θ₁|) := by
          rw [him, neg_add, ← Real.sin_neg θ₁, ← Real.sin_neg (3 * θ₁), h1, h3]
        rw [← abs_neg z.im, hneg_im]
        exact le_trans (by linarith) (le_abs_self _)
    exact hz_eq ▸ le_trans habs_im (Complex.abs_im_le_norm z)

/-! ## 4. Sloped Unique `m_C = 1` Corridor Isolation (`27 ∣ srem`) -/

/-- **Sloped Unique `m_C = 1` Corridor Isolation (`Track 31A`):**
at any non-contracting `3`-step state `27 ∣ srem (L - 3 * r₀) (proj3Residue L (-k) r₀ a₀)` inside
the bulk constant-`Z` regime `4 * (L + r₀ + 2) < 2 ^ (L - 3 * r₀)` (`a₀ ≤ 3 * r₀`, `3 * r₀ < L`):
1. Every even `k` and every `{2, 3}`-smooth `k = 2^w * 3^u` (`u < a₀ + 1`) has zero `m_C = 1` lifts;
2. Across all general `k`, any `|zGrid (L + r₀ + 2) k (2 * r₀ + 1) (a₀ + 1)| = 3 ^ v` has globally
   unique exponent `v` and forces the sloped corridor inequalities `a₀ + 4 ≤ v` and
   `20 * 3 ^ (v - a₀ - 1) ≤ 2 ^ (L - 3 * r₀)`. -/
theorem noncontracting_three_step_corridor_isolation {L k r₀ a₀ : ℕ}
    (hrL : 3 * r₀ < L) (ha_le : a₀ ≤ 3 * r₀)
    (hbulk : 4 * (L + r₀ + 2) < 2 ^ (L - 3 * r₀))
    (hsmall : 20 * |srem (L - 3 * r₀) (proj3Residue L (-((k : ℕ) : ZMod (2 ^ L))) r₀ a₀)| ≤
      (2 : ℤ) ^ (L - 3 * r₀))
    (hdvd27 : (27 : ℤ) ∣ srem (L - 3 * r₀) (proj3Residue L (-((k : ℕ) : ZMod (2 ^ L))) r₀ a₀)) :
    let L' := L + r₀ + 2
    let r' := 2 * r₀ + 1
    let a' := a₀ + 1
    (k % 2 = 0 → ∀ v : ℕ, |zGrid L' k r' a'| ≠ (3 : ℤ) ^ v) ∧
    (∀ {w u : ℕ}, k = 2 ^ w * 3 ^ u → u < a' → ∀ v : ℕ, |zGrid L' k r' a'| ≠ (3 : ℤ) ^ v) ∧
    (∀ {v : ℕ}, |zGrid L' k r' a'| = (3 : ℤ) ^ v →
      (∀ {r₂ a₂ v₂ : ℕ}, IsBadGridPoint L' k r₂ a₂ → a₂ ≤ 2 * r₂ → 4 * L' < 2 ^ (L' - 2 * r₂) →
        |zGrid L' k r₂ a₂| = (3 : ℤ) ^ v₂ → v = v₂ ∧ zGrid L' k r' a' = zGrid L' k r₂ a₂) ∧
      (a₀ + 4 ≤ v ∧ 20 * (3 : ℤ) ^ (v - a₀ - 1) ≤ (2 : ℤ) ^ (L - 3 * r₀))) := by
  intro L' r' a'
  have hcoup := noncontracting_bulk_row_constant_z_coupling hrL ha_le hbulk hsmall
  have hs_eq : srem (L - 3 * r₀) (proj3Residue L (-((k : ℕ) : ZMod (2 ^ L))) r₀ a₀) =
      srem (L' - 2 * r') (gridResidue L' k r' a') := hcoup.2.1
  refine ⟨hcoup.2.2.2.2.1, hcoup.2.2.2.2.2.1, fun {v} hz => ?_⟩
  refine ⟨fun hb2 ha2 hbulk2 hz2 => hcoup.2.2.2.2.2.2 hb2 ha2 hbulk2 hz hz2, ?_⟩
  rcases hdvd27 with ⟨q, hq⟩
  have h27 : (27 : ℤ) = (3 : ℤ) ^ 3 := by norm_num
  have hq_ne0 : q ≠ 0 := by
    intro hq0; subst hq0
    have hs0 : srem (L' - 2 * r') (gridResidue L' k r' a') = 0 := by linarith
    have hz0 : zGrid L' k r' a' = 0 := by unfold zGrid; rw [hs0, mul_zero]
    rw [hz0, abs_zero] at hz
    have h3pos : (0 : ℤ) < (3 : ℤ) ^ v := by positivity
    omega
  have hz_abs : (3 : ℤ) ^ a' * |srem (L' - 2 * r') (gridResidue L' k r' a')| = (3 : ℤ) ^ v := by
    have hzdef : |zGrid L' k r' a'| = (3 : ℤ) ^ a' * |srem (L' - 2 * r') (gridResidue L' k r' a')| := by
      unfold zGrid
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ a')]
    linarith
  have hs_abs : |srem (L' - 2 * r') (gridResidue L' k r' a')| = (27 : ℤ) * |q| := by
    rw [← hs_eq, hq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 27)]
  have h3a3_dvd : (3 : ℤ) ^ (a₀ + 4) ∣ (3 : ℤ) ^ v := by
    refine ⟨|q|, ?_⟩
    have h_idx : a₀ + 4 = a' + 3 := rfl
    have h_eq : (3 : ℤ) ^ (a₀ + 4) * |q| = (3 : ℤ) ^ v := by
      calc (3 : ℤ) ^ (a₀ + 4) * |q|
          = (3 : ℤ) ^ a' * (27 * |q|) := by
              rw [h_idx, pow_add, ← h27]
              ring
        _ = (3 : ℤ) ^ v := by rw [← hs_abs, hz_abs]
    exact h_eq.symm
  have ha4_le_v : a₀ + 4 ≤ v := by
    have hN : 3 ^ (a₀ + 4) ∣ 3 ^ v := by exact_mod_cast h3a3_dvd
    have hle := Nat.le_of_dvd (by positivity : 0 < 3 ^ v) hN
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hle
  have hs_pow : |srem (L' - 2 * r') (gridResidue L' k r' a')| = (3 : ℤ) ^ (v - a₀ - 1) := by
    have hpow_v : (3 : ℤ) ^ v = (3 : ℤ) ^ a' * (3 : ℤ) ^ (v - a₀ - 1) := by
      rw [← pow_add]; congr 1; dsimp [a']; omega
    have h3pos : (0 : ℤ) < (3 : ℤ) ^ a' := by positivity
    nlinarith
  refine ⟨ha4_le_v, ?_⟩
  rw [← hs_pow, ← hs_eq]
  exact hsmall

end CollatzAnalytic.ThreeStepBinomialCorridorCore

-- APAF Bioinformatics | ThreeStepBinomialCorridorCore.lean | Approved | 2026-12-11
