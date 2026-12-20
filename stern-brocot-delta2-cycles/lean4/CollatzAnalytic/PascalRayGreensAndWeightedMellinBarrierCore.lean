/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.PascalRayGreensFunctionBase
import CollatzAnalytic.ZeroWrapWeightedMellinParsevalBase

/-!
# Pascal-Triangle Ray Green's Function, Mod-3 Sibling Diff, & Weighted Mellin Barrier (`#600`)

Synthesises the Round-6 `Side A` and `Side B` structural theorems:
1. **`Side A` Exact 1D Pascal-Triangle Ray Green's Function:**
   Unrolls `#592`'s exact transfer operator along every composite ray `r_v = a * 3^v` for both
   `muTwoAdic` (`muTwoAdic_ray_greens_eq`) and `hammingSliceMu` (`hammingSliceMu_ray_greens_exact`),
   with explicit phase-defect bounds (`norm_rayKernel_sub_negBin_le`), finite conservation
   (`negBin_add_binomTail_eq_one`), and exact Jensen bound (`negBin_jensen_rho_inv_bound`).
2. **`Side A` Signed Sibling-Difference Cross-Correlation & Mod-3 Trichotomy:**
   `muTwoAdic_sibling_diff_eq_cross` and `sibling_diff_mod3_phase_trichotomy`.
3. **`Side B` Zero-Wrap Weighted Mellin Parseval Law & Polynomial-Only Eigenvalue Barrier:**
   `zero_wrap_dlog_shift_eq_three_pow`, `weighted_mellin_shortCharSum_parseval_zero_wrap`,
   `binomDiffCoeff_zero_ge_inv_succ` (`c_D(0) ≥ (D + 1)^{-1}`), and
   `weighted_mellin_polynomial_saving_sandwich`.

Scientific scope: `Side A` exact ray Green's / mod-`3` sibling-difference identities and `Side B`
polynomial-only eigenvalue barrier; explicitly **NOT** a closure of the open post-`#599` cliff face
(`DE-0247`--`DE-0256`).

Principal Declaration (`#600`):
- `pascal_ray_greens_function_and_weighted_mellin_barrier_core`
-/

namespace CollatzAnalytic.PascalRayGreensAndWeightedMellinBarrierCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase
open CollatzAnalytic.DiscreteLogAndShortCharSumBase
open CollatzAnalytic.PascalRayGreensFunctionBase
open CollatzAnalytic.ZeroWrapWeightedMellinParsevalBase

/-! ## 1. Exact Signed Sibling-Difference Cross-Correlation & Mod-3 Trichotomy -/

/-- **Exact Signed Sibling-Difference Identity:**
For every `p`, `B`, and `r : ZMod (2 ^ (B + 1))`, `|μ_{B+1}(r)|^2 - |μ_{B+1}(r + 2^B)|^2`
equals `4 p (1 - p) Re(e_{B+1}(3⁻¹ r) μ_B(r) conj(μ_B(3⁻¹ r)))`. -/
theorem muTwoAdic_sibling_diff_eq_cross (p : ℝ) (B : ℕ) (r : ZMod (2 ^ (B + 1))) :
    ‖muTwoAdic p (B + 1) r‖ ^ 2 -
        ‖muTwoAdic p (B + 1) (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))))‖ ^ 2 =
      4 * p * (1 - p) *
        (addCharB (B + 1) ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) *
          muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r) *
          starRingEnd ℂ (muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
            ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)))).re := by
  set h := ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1)))
  set A : ℂ := ((1 - p : ℝ) : ℂ) *
    muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r)
  set E : ℂ := ((p : ℝ) : ℂ) * addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) *
    muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
      ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r))
  have h1 : muTwoAdic p (B + 1) r = A + E := muTwoAdic_succ p B r
  have h2 : muTwoAdic p (B + 1) (r + h) = A - E := by
    rw [muTwoAdic_succ p B (r + h)]
    have hch : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) (r + h) =
        ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r := by
      rw [map_add, castHom_two_pow_self, add_zero]
    have hci : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
        ((3 : ZMod (2 ^ (B + 1)))⁻¹ * (r + h)) =
        ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) := by
      rw [mul_add, map_add, map_mul (ZMod.castHom _ _) _ h, castHom_two_pow_self, mul_zero, add_zero]
    have hh_mul : -((3 : ZMod (2 ^ (B + 1)))⁻¹ * (r + h)) =
        h + -((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) := by
      have hm : (3 : ZMod (2 ^ (B + 1)))⁻¹ * h = h := by
        rw [mul_comm]; exact odd_mul_half_zmod B _ (inv_three_isUnit_two_pow (B + 1))
      calc -((3 : ZMod (2 ^ (B + 1)))⁻¹ * (r + h))
          = -h + -((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) := by rw [mul_add, hm, neg_add]; ring
        _ = h + -((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) := by rw [neg_half_zmod_eq]
    have hph : addCharB (B + 1) h = -1 := by
      change addCharB (B + 1) ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))) = -1
      rw [addCharB_natCast]; unfold e2Pow
      have hp : ((2 ^ (B + 1) : ℕ) : ℂ) = 2 * ((2 ^ B : ℕ) : ℂ) := by rw [pow_succ']; push_cast; ring
      have hnz : ((2 ^ B : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      rw [hp, show 2 * Real.pi * Complex.I * (((2 ^ B : ℕ) : ℂ) / (2 * ((2 ^ B : ℕ) : ℂ))) =
          Real.pi * Complex.I by field_simp [hnz]]
      exact Complex.exp_pi_mul_I
    rw [hch, hci, hh_mul, addCharB_add, hph]; dsimp only [A, E]; ring
  rw [h1, h2]
  have hdiff : ‖A + E‖ ^ 2 - ‖A - E‖ ^ 2 = 4 * (A * starRingEnd ℂ E).re := by
    have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hsq (A + E), hsq (A - E), map_add, map_sub, ← Complex.sub_re]
    have hsimp : (A + E) * (starRingEnd ℂ A + starRingEnd ℂ E) -
        (A - E) * (starRingEnd ℂ A - starRingEnd ℂ E) =
        ((2 : ℝ) : ℂ) * (A * starRingEnd ℂ E + starRingEnd ℂ (A * starRingEnd ℂ E)) := by
      rw [map_mul (starRingEnd ℂ) A (starRingEnd ℂ E), starRingEnd_self_apply]; push_cast; ring
    rw [hsimp, Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re]; ring
  rw [hdiff]
  have hAE : A * starRingEnd ℂ E = ((p * (1 - p) : ℝ) : ℂ) *
      (addCharB (B + 1) ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) *
        muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r) *
        starRingEnd ℂ (muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)))) := by
    dsimp only [A, E]
    rw [map_mul, map_mul, Complex.conj_ofReal,
      ← addCharB_neg_eq_star, neg_neg]
    push_cast; ring
  rw [hAE, Complex.re_ofReal_mul]; ring

/-- **Exact Mod-3 Cube-Root-of-Unity Phase Trichotomy:**
Splits the sibling-difference phase `e_{B+1}(3⁻¹ r)` by `r mod 3`: constructive `e_{B+1}(m)` for
`r = 3m` versus fixed `±2^(B+1)/3` shifts for `r = 3m + 1, 3m + 2`. -/
theorem sibling_diff_mod3_phase_trichotomy (B m : ℕ) :
    addCharB (B + 1) ((3 : ZMod (2 ^ (B + 1)))⁻¹ * ((3 * m : ℕ) : ZMod (2 ^ (B + 1)))) =
        e2Pow (B + 1) m ∧
    addCharB (B + 1) ((3 : ZMod (2 ^ (B + 1)))⁻¹ * ((3 * m + 1 : ℕ) : ZMod (2 ^ (B + 1)))) =
        addCharB (B + 1) (3 : ZMod (2 ^ (B + 1)))⁻¹ * e2Pow (B + 1) m ∧
    addCharB (B + 1) ((3 : ZMod (2 ^ (B + 1)))⁻¹ * ((3 * m + 2 : ℕ) : ZMod (2 ^ (B + 1)))) =
        addCharB (B + 1) (2 * (3 : ZMod (2 ^ (B + 1)))⁻¹) * e2Pow (B + 1) m := by
  have hm_eq : (3 : ZMod (2 ^ (B + 1)))⁻¹ * ((3 * m : ℕ) : ZMod (2 ^ (B + 1))) =
      (m : ZMod (2 ^ (B + 1))) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_comm (3 : ZMod (2 ^ (B + 1)))⁻¹,
      three_mul_inv_zmod, one_mul]
  refine ⟨by rw [hm_eq, addCharB_natCast], ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, addCharB_add, hm_eq, addCharB_natCast, mul_comm]
  · have h2 : (3 : ZMod (2 ^ (B + 1)))⁻¹ * (2 : ZMod (2 ^ (B + 1))) =
        2 * (3 : ZMod (2 ^ (B + 1)))⁻¹ := mul_comm _ _
    rw [Nat.cast_add, Nat.cast_ofNat, mul_add, h2, addCharB_add, hm_eq, addCharB_natCast, mul_comm]

/-! ## 2. Principal Declaration (`#600`) -/

/-- **Principal Declaration (`#600`):** Exact 1D Pascal-triangle Negative-Binomial `a * 3^v` ray
Green's function for `muTwoAdic` and `hammingSliceMu` (with explicit phase-defect bounds,
finite conservation, and Jensen `(2p - 1)^{-v}` bound), exact signed sibling-difference
cross-correlation and mod-`3` phase trichotomy (`Side A`), and exact zero-wrap weighted Mellin
Parseval law with unconditional `(D + 1)^{-1}` polynomial-only eigenvalue barrier (`Side B`). -/
theorem pascal_ray_greens_function_and_weighted_mellin_barrier_core :
    (∀ (p : ℝ) (a B v : ℕ), 1 ≤ v →
      muTwoAdic p B ((a * 3 ^ v : ℕ) : ZMod (2 ^ B)) =
        (∑ t ∈ Finset.Icc v B,
            rayKernel p a B v t * muTwoAdic p (B - t) ((a : ℕ) : ZMod (2 ^ (B - t)))) +
          rayTail p a B v) ∧
    (∀ (a B m v : ℕ), 1 ≤ v → v ≤ m →
      hammingSliceMu B m ((a * 3 ^ v : ℕ) : ZMod (2 ^ B)) =
        ∑ t ∈ Finset.Icc v B,
          sliceRayKernel a B v t *
            hammingSliceMu (B - t) (m - v) ((a : ℕ) : ZMod (2 ^ (B - t)))) ∧
    (∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ (a B v t : ℕ), 1 ≤ v → v ≤ t → t ≤ B →
      ‖rayKernel p a B v t‖ ≤ negBinWt p v t ∧
      ‖rayKernel p a B v t - (negBinWt p v t : ℂ)‖ ≤
        negBinWt p v t * (Real.pi * (a : ℝ) * ((3 ^ v - 1 : ℕ) : ℝ) / (2 ^ (B - t + 1) : ℝ))) ∧
    (∀ (p : ℝ) (B v : ℕ), 1 ≤ v →
      (∑ t ∈ Finset.Icc v B, negBinWt p v t) + binomTailWt p B v = 1) ∧
    (∀ (p : ℝ), (1 / 2 : ℝ) < p → p ≤ 1 → ∀ (B v : ℕ), 1 ≤ v →
      let ρ := p ^ 2 + (1 - p) ^ 2
      (∑ t ∈ Finset.Icc v B, negBinWt p v t * ρ⁻¹ ^ t) ≤ (2 * p - 1)⁻¹ ^ v) ∧
    (∀ (p : ℝ) (B : ℕ) (r : ZMod (2 ^ (B + 1))),
      ‖muTwoAdic p (B + 1) r‖ ^ 2 -
          ‖muTwoAdic p (B + 1) (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))))‖ ^ 2 =
        4 * p * (1 - p) *
          (addCharB (B + 1) ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) *
            muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r) *
            starRingEnd ℂ (muTwoAdic p B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
              ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)))).re) ∧
    (∀ (B m : ℕ),
      addCharB (B + 1) ((3 : ZMod (2 ^ (B + 1)))⁻¹ * ((3 * m : ℕ) : ZMod (2 ^ (B + 1)))) =
          e2Pow (B + 1) m ∧
      addCharB (B + 1) ((3 : ZMod (2 ^ (B + 1)))⁻¹ * ((3 * m + 1 : ℕ) : ZMod (2 ^ (B + 1)))) =
          addCharB (B + 1) (3 : ZMod (2 ^ (B + 1)))⁻¹ * e2Pow (B + 1) m ∧
      addCharB (B + 1) ((3 : ZMod (2 ^ (B + 1)))⁻¹ * ((3 * m + 2 : ℕ) : ZMod (2 ^ (B + 1)))) =
          addCharB (B + 1) (2 * (3 : ZMod (2 ^ (B + 1)))⁻¹) * e2Pow (B + 1) m) ∧
    (∀ (p : ℝ) (l k D : ℕ), 1 ≤ l → 2 ≤ k → 3 ^ D * 2 ^ k < 2 ^ (l + 1) →
      let ρ := p ^ 2 + (1 - p) ^ 2
      (1 / (2 ^ l : ℝ)) *
          (∑ u ∈ Finset.range (2 ^ l),
            ‖mellinLambda p l u / ((2 * ρ : ℝ) : ℂ)‖ ^ (2 * D) * ‖shortCharSum k l u‖ ^ 2) =
        (2 ^ (k - 1) : ℝ) * binomDiffCoeff p D 0 +
          2 * ∑ h ∈ Finset.Icc 1 D,
            binomDiffCoeff p D h *
              (((Finset.range (2 ^ (k - 1))).filter
                (fun j => 3 ^ h * (2 * j + 1) < 2 ^ k)).card : ℝ)) ∧
    (∀ (p : ℝ) (D : ℕ), (1 : ℝ) / ((D + 1 : ℕ) : ℝ) ≤ binomDiffCoeff p D 0) ∧
    (∀ (p : ℝ) (l k D : ℕ), 1 ≤ l → 2 ≤ k → 3 ^ D * 2 ^ k < 2 ^ (l + 1) →
      let ρ := p ^ 2 + (1 - p) ^ 2
      (2 ^ (k - 1) : ℝ) / ((D + 1 : ℕ) : ℝ) ≤
        (1 / (2 ^ l : ℝ)) *
          (∑ u ∈ Finset.range (2 ^ l),
            ‖mellinLambda p l u / ((2 * ρ : ℝ) : ℂ)‖ ^ (2 * D) * ‖shortCharSum k l u‖ ^ 2)) :=
  ⟨muTwoAdic_ray_greens_eq,
   hammingSliceMu_ray_greens_exact,
   fun p hp0 hp1 a B v t hv hvt htB =>
     ⟨norm_rayKernel_le hp0 hp1 a B v t hv hvt htB,
      norm_rayKernel_sub_negBin_le hp0 hp1 a B v t hv hvt htB⟩,
   negBin_add_binomTail_eq_one,
   fun p hph hp1 B v hv => negBin_jensen_rho_inv_bound hph hp1 B v hv,
   muTwoAdic_sibling_diff_eq_cross,
   sibling_diff_mod3_phase_trichotomy,
   fun p _l _k _D hl hk hzw => weighted_mellin_shortCharSum_parseval_zero_wrap p hl hk hzw,
   binomDiffCoeff_zero_ge_inv_succ,
   fun p _l _k _D hl hk hzw => (weighted_mellin_polynomial_saving_sandwich p hl hk hzw).1⟩

end

end CollatzAnalytic.PascalRayGreensAndWeightedMellinBarrierCore

/- APAF Bioinformatics | PascalRayGreensAndWeightedMellinBarrierCore.lean | Approved | 2026-12-20 -/
