/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
import CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase
import CollatzAnalytic.HammingSliceOddShellAndVConservationBase
import CollatzAnalytic.LowConductorAnnihilationAndCosetWindowBase

/-!
# Phase-Twisted `L^4` Twin-Parallelogram & Discrete-DFT Single-Slice Moment Bound (`#595` Base 1)

Proves unconditionally (zero integrals, zero `sorryAx`, zero `native_decide`):
1. Phase-twisted 2-adic Fourier generating transform `muTwisted p B θ r`, its exact expansion
   over Hamming slices (`muTwisted_eq_sum_hammingSliceMu`), and its 1-step transfer / twin-shift
   identities (`muTwisted_succ`, `muTwisted_add_half`).
2. Universal complex `L^4` twin-parallelogram inequality
   `‖a + b‖^4 + ‖a - b‖^4 ≤ 2‖a‖^4 + 2‖b‖^4 + 12‖a‖^2‖b‖^2`,
   yielding `sum_odd_shell_muTwisted_pow4_le` (`≤ (1 + (2p - 1)^4)^(B - 1) * ‖μ_1(θ, 1)‖^4`)
   and `sum_odd_shell_muTwoAdic_pow4_le` (`≤ (2p - 1)^4 * (1 + (2p - 1)^4)^(B - 1)`).
3. Sharpened odd-shell fourth-moment difference bound (`s4DiffOdd_le_l4_parallelogram`):
   `s4DiffOdd p B ≤ 8 * p^2 * (1 - p)^2 * (2p - 1)^4 * (1 + (2p - 1)^4)^(B - 2)` (`B ≥ 4`).
4. Finite discrete `(B + 1)`-point root-of-unity extraction (`hammingSliceMu_eq_avg_muTwisted`)
   and exact single-Hamming-slice `L^4` bound (`sum_odd_shell_hammingSliceMu_pow4_le`).
-/

namespace CollatzAnalytic.TwistedL4ParallelogramAndSliceMomentBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BlockWordCInjectivityAndComplexDiamondBase
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase
open CollatzAnalytic.HammingSliceOddShellAndVConservationBase
open CollatzAnalytic.LowConductorAnnihilationAndCosetWindowBase

/-! ## 1. Phase-Twisted 2-Adic Fourier Transform & Twin-Shift Transfer -/

/-- Phase-twisted Cramér-tilted 2-adic preimage Fourier transform `μ_B^{(p, θ)}(r)`. -/
def muTwisted (p : ℝ) (B : ℕ) (θ : ℝ) (r : ZMod (2 ^ B)) : ℂ :=
  ∑ w : Fin B → Bool,
    ((p ^ finOnes B w * (1 - p) ^ (B - finOnes B w) : ℝ) : ℂ) *
      Complex.exp (((finOnes B w : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) *
      addCharB B (r * zPreimage B w)

@[simp] theorem muTwisted_zero_angle (p : ℝ) (B : ℕ) (r : ZMod (2 ^ B)) :
    muTwisted p B 0 r = muTwoAdic p B r := by
  unfold muTwisted muTwoAdic
  refine Finset.sum_congr rfl fun w _ => by simp

@[simp] theorem muTwisted_zero (p θ : ℝ) (r : ZMod (2 ^ 0)) :
    muTwisted p 0 θ r = 1 := by
  unfold muTwisted
  have h0 : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i => i.elim0} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i
    exact i.elim0
  rw [h0, Finset.sum_singleton]
  have ho : finOnes 0 (fun i => i.elim0) = 0 := by simp [finOnes, onesTotal]
  have hw : finWordC 0 (fun i => i.elim0) = 0 := by simp [finWordC, wordC]
  have hz : zPreimage 0 (fun i => i.elim0) = 0 := by simp [zPreimage, hw]
  rw [ho, hz, mul_zero, addCharB_zero]
  simp

theorem muTwisted_eq_sum_hammingSliceMu (p : ℝ) (B : ℕ) (θ : ℝ) (r : ZMod (2 ^ B)) :
    muTwisted p B θ r =
      ∑ m ∈ Finset.range (B + 1),
        ((p ^ m * (1 - p) ^ (B - m) : ℝ) : ℂ) *
          Complex.exp (((m : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) *
          hammingSliceMu B m r := by
  unfold muTwisted hammingSliceMu
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hmem : finOnes B w ∈ Finset.range (B + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (finOnes_le B w))
  rw [Finset.sum_eq_single (finOnes B w)]
  · simp
  · intro m _ hm
    simp [hm.symm]
  · intro hnot
    exact absurd hmem hnot

/-- Exact 1-step transfer recursion for `muTwisted`. -/
theorem muTwisted_succ (p : ℝ) (B : ℕ) (θ : ℝ) (r : ZMod (2 ^ (B + 1))) :
    muTwisted p (B + 1) θ r =
      ((1 - p : ℝ) : ℂ) *
          muTwisted p B θ (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r) +
        ((p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) *
          muTwisted p B θ (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
            ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) := by
  unfold muTwisted
  rw [← Equiv.sum_comp (equivCons B), Fintype.sum_prod_type, Fintype.sum_bool]
  dsimp [equivCons]
  rw [add_comm]
  have hfalse : (∑ x : Fin B → Bool,
      ((p ^ finOnes (B + 1) (consWord false x) *
          (1 - p) ^ (B + 1 - finOnes (B + 1) (consWord false x)) : ℝ) : ℂ) *
        Complex.exp (((finOnes (B + 1) (consWord false x) : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) *
        addCharB (B + 1) (r * zPreimage (B + 1) (consWord false x))) =
      ((1 - p : ℝ) : ℂ) *
        ∑ x : Fin B → Bool,
          ((p ^ finOnes B x * (1 - p) ^ (B - finOnes B x) : ℝ) : ℂ) *
            Complex.exp (((finOnes B x : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) *
            addCharB B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r *
              zPreimage B x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hle := finOnes_le B x
    have hones : finOnes (B + 1) (consWord false x) = finOnes B x := by simp [finOnes_cons]
    have hsub : B + 1 - finOnes B x = (B - finOnes B x) + 1 := by omega
    rw [hones, hsub, pow_succ, zPreimage_cons_false]
    have hmul : r * ((2 : ZMod (2 ^ (B + 1))) * ((zPreimage B x).val : ZMod (2 ^ (B + 1)))) =
        (2 : ZMod (2 ^ (B + 1))) * r * ((zPreimage B x).val : ZMod (2 ^ (B + 1))) := by ring
    rw [hmul, addCharB_cast_two_mul]
    push_cast
    ring
  have htrue : (∑ x : Fin B → Bool,
      ((p ^ finOnes (B + 1) (consWord true x) *
          (1 - p) ^ (B + 1 - finOnes (B + 1) (consWord true x)) : ℝ) : ℂ) *
        Complex.exp (((finOnes (B + 1) (consWord true x) : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) *
        addCharB (B + 1) (r * zPreimage (B + 1) (consWord true x))) =
      ((p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
        addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) *
        ∑ x : Fin B → Bool,
          ((p ^ finOnes B x * (1 - p) ^ (B - finOnes B x) : ℝ) : ℂ) *
            Complex.exp (((finOnes B x : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) *
            addCharB B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
              ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) * zPreimage B x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hones : finOnes (B + 1) (consWord true x) = 1 + finOnes B x := by simp [finOnes_cons]
    have hsub : B + 1 - (1 + finOnes B x) = B - finOnes B x := by omega
    rw [hones, hsub, pow_add, pow_one, zPreimage_cons_true]
    have hexp : Complex.exp (((1 + finOnes B x : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) =
        Complex.exp ((θ : ℂ) * Complex.I) *
          Complex.exp (((finOnes B x : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have harg : r * ((3 : ZMod (2 ^ (B + 1)))⁻¹ *
          ((2 : ZMod (2 ^ (B + 1))) * ((zPreimage B x).val : ZMod (2 ^ (B + 1))) - 1)) =
        -((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) +
          (2 : ZMod (2 ^ (B + 1))) * ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) *
            ((zPreimage B x).val : ZMod (2 ^ (B + 1))) := by ring
    rw [hexp, harg, addCharB_add, addCharB_cast_two_mul]
    push_cast
    ring
  rw [hfalse, htrue]
  rfl

theorem muTwisted_add_half (p : ℝ) (B : ℕ) (θ : ℝ) (r : ZMod (2 ^ (B + 1))) :
    muTwisted p (B + 1) θ (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1)))) =
      ((1 - p : ℝ) : ℂ) *
          muTwisted p B θ (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r) -
        ((p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) *
          muTwisted p B θ (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
            ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) := by
  rw [muTwisted_succ]
  have hhalf := castHom_two_pow_self B
  have hc1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
      (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1)))) =
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r := by
    rw [map_add, hhalf, add_zero]
  have hc2 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
      ((3 : ZMod (2 ^ (B + 1)))⁻¹ * (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))))) =
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
        ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) := by
    rw [mul_add, map_add, map_mul (ZMod.castHom _ _) _ ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))),
      hhalf, mul_zero, add_zero]
  have hph : addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ *
      (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1)))))) =
      -addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) := by
    have harg : -((3 : ZMod (2 ^ (B + 1)))⁻¹ * (r + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))))) =
        -((3 : ZMod (2 ^ (B + 1)))⁻¹ * r) +
          (-(((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))) * (3 : ZMod (2 ^ (B + 1)))⁻¹)) := by ring
    rw [harg, odd_mul_half_zmod B _ (inv_three_isUnit_two_pow (B + 1)), neg_half_zmod_eq,
      addCharB_add_half]
  rw [hc1, hc2, hph]; ring

lemma norm_muTwisted_one_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : ℝ)
    (r : ZMod (2 ^ 1)) : ‖muTwisted p 1 θ r‖ ≤ 1 := by
  rw [muTwisted_succ]
  simp only [muTwisted_zero, mul_one]
  have h1 : ‖((1 - p : ℝ) : ℂ)‖ ≤ 1 - p := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hp1)]
  have h2 : ‖((p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
      addCharB 1 (-((3 : ZMod (2 ^ 1))⁻¹ * r))‖ ≤ p := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0,
      Complex.norm_exp_ofReal_mul_I, norm_addCharB, mul_one, mul_one]
  exact (norm_add_le _ _).trans (by linarith)

lemma norm_muTwoAdic_one_odd (p : ℝ) : ‖muTwoAdic p 1 (1 : ZMod (2 ^ 1))‖ = |2 * p - 1| := by
  rw [muTwoAdic_succ]
  simp only [muTwoAdic_zero, mul_one]
  have hinv : (3 : ZMod (2 ^ 1))⁻¹ = (1 : ZMod (2 ^ 1)) := by
    have h3 : (3 : ZMod (2 ^ 1)) = 1 := by decide
    have hm := three_mul_inv_zmod 1
    rwa [h3, one_mul] at hm
  have hchar : addCharB (0 + 1) (-(3 : ZMod (2 ^ (0 + 1)))⁻¹) = -1 := by
    change addCharB 1 (-(3 : ZMod (2 ^ 1))⁻¹) = -1
    rw [hinv, show -(1 : ZMod (2 ^ 1)) = (1 : ZMod (2 ^ 1)) by decide]
    have h := addCharB_add_half 0 0
    simp only [zero_add, pow_zero, Nat.cast_one, addCharB_zero] at h
    exact h
  rw [hchar, mul_neg_one, show ((1 - p : ℝ) : ℂ) + -((p : ℝ) : ℂ) = ((1 - 2 * p : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

/-! ## 2. Universal Complex `L^4` Twin-Parallelogram Inequality -/

/-- Exact complex `L^4` twin-parallelogram upper bound:
`‖a + b‖^4 + ‖a - b‖^4 ≤ 2‖a‖^4 + 2‖b‖^4 + 12‖a‖^2‖b‖^2`. -/
theorem norm_add_pow4_add_norm_sub_pow4_le (a b : ℂ) :
    ‖a + b‖ ^ 4 + ‖a - b‖ ^ 4 ≤
      2 * ‖a‖ ^ 4 + 2 * ‖b‖ ^ 4 + 12 * ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h4 : ∀ z : ℂ, ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := fun z => by ring
  rw [h4 (a + b), h4 (a - b), h4 a, h4 b, hn (a + b), hn (a - b), hn a, hn b]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  have hcs : (a.re * b.re + a.im * b.im) ^ 2 ≤
      (a.re ^ 2 + a.im ^ 2) * (b.re ^ 2 + b.im ^ 2) := by
    nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
  nlinarith

private lemma odd_shell_inv_three_sum_eq (B : ℕ) (f : ZMod (2 ^ B) → ℝ) :
    (∑ u ∈ Finset.range (2 ^ (B - 1)),
        f ((3 : ZMod (2 ^ B))⁻¹ * ((2 * u + 1 : ℕ) : ZMod (2 ^ B)))) =
      ∑ u ∈ Finset.range (2 ^ (B - 1)), f ((2 * u + 1 : ℕ) : ZMod (2 ^ B)) := by
  by_cases hB : B = 0
  · subst hB; simp
  have h2B : 2 ^ B = 2 * 2 ^ (B - 1) := by
    have : B = (B - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  let S_odd : Finset (ZMod (2 ^ B)) :=
    (Finset.range (2 ^ (B - 1))).image (fun u : ℕ => ((2 * u + 1 : ℕ) : ZMod (2 ^ B)))
  have hinj : Set.InjOn (fun u : ℕ => ((2 * u + 1 : ℕ) : ZMod (2 ^ B)))
      (Finset.range (2 ^ (B - 1))) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.coe_range, Set.mem_Iio] at hu₁ hu₂
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hodd_val : ∀ x : ZMod (2 ^ B), x ∈ S_odd ↔ x.val % 2 = 1 := fun x => by
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rw [Finset.mem_range] at hu
      have hlt : 2 * u + 1 < 2 ^ B := by rw [h2B]; omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
    · intro hx
      refine Finset.mem_image.mpr ⟨x.val / 2, Finset.mem_range.mpr
        (by have := ZMod.val_lt x; omega), ?_⟩
      rw [show 2 * (x.val / 2) + 1 = x.val by omega, ZMod.natCast_zmod_val]
  have hmul_mem : ∀ x ∈ S_odd, (3 : ZMod (2 ^ B))⁻¹ * x ∈ S_odd := fun x hx => by
    rw [hodd_val] at hx ⊢
    have hmul3 : (3 : ZMod (2 ^ B)) * ((3 : ZMod (2 ^ B))⁻¹ * x) = x := by
      rw [← mul_assoc, three_mul_inv_zmod, one_mul]
    have hmod2 : ((3 * ((3 : ZMod (2 ^ B))⁻¹ * x).val) % 2 ^ B) % 2 = x.val % 2 := by
      have hv := congrArg ZMod.val hmul3
      have hcast : (3 : ZMod (2 ^ B)) * ((3 : ZMod (2 ^ B))⁻¹ * x) =
          ((3 * ((3 : ZMod (2 ^ B))⁻¹ * x).val : ℕ) : ZMod (2 ^ B)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast] at hv
      rw [hv]
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 hB)] at hmod2
    omega
  have hbij_inj : Set.InjOn (fun x : ZMod (2 ^ B) => (3 : ZMod (2 ^ B))⁻¹ * x) S_odd :=
    fun x₁ _ x₂ _ heq => by
      have hm := congrArg ((3 : ZMod (2 ^ B)) * ·) heq
      have h1 : (3 : ZMod (2 ^ B)) * ((3 : ZMod (2 ^ B))⁻¹ * x₁) = x₁ := by
        rw [← mul_assoc, three_mul_inv_zmod, one_mul]
      have h2 : (3 : ZMod (2 ^ B)) * ((3 : ZMod (2 ^ B))⁻¹ * x₂) = x₂ := by
        rw [← mul_assoc, three_mul_inv_zmod, one_mul]
      rwa [h1, h2] at hm
  have himg_eq : S_odd.image (fun x => (3 : ZMod (2 ^ B))⁻¹ * x) = S_odd :=
    Finset.eq_of_subset_of_card_le
      (fun y hy => by rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact hmul_mem x hx)
      (by rw [Finset.card_image_of_injOn hbij_inj])
  have hsum_s : (∑ x ∈ S_odd, f ((3 : ZMod (2 ^ B))⁻¹ * x)) = ∑ x ∈ S_odd, f x := by
    conv_rhs => rw [← himg_eq]
    exact (Finset.sum_image (fun x₁ hx₁ x₂ hx₂ h => hbij_inj hx₁ hx₂ h)).symm
  have hL : (∑ u ∈ Finset.range (2 ^ (B - 1)),
      f ((3 : ZMod (2 ^ B))⁻¹ * ((2 * u + 1 : ℕ) : ZMod (2 ^ B)))) =
      ∑ x ∈ S_odd, f ((3 : ZMod (2 ^ B))⁻¹ * x) := by
    change _ = ∑ x ∈ (Finset.range (2 ^ (B - 1))).image _, _
    exact (Finset.sum_image (f := fun x => f ((3 : ZMod (2 ^ B))⁻¹ * x))
      (fun u₁ hu₁ u₂ hu₂ h => hinj hu₁ hu₂ h)).symm
  have hR : (∑ u ∈ Finset.range (2 ^ (B - 1)), f ((2 * u + 1 : ℕ) : ZMod (2 ^ B))) =
      ∑ x ∈ S_odd, f x := by
    change _ = ∑ x ∈ (Finset.range (2 ^ (B - 1))).image _, _
    exact (Finset.sum_image (f := f) (fun u₁ hu₁ u₂ hu₂ h => hinj hu₁ hu₂ h)).symm
  rw [hL, hsum_s, hR]

private lemma sum_odd_shell_pow4_step {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {B : ℕ} (hB : 1 ≤ B) (θ : ℝ) :
    (∑ u ∈ Finset.range (2 ^ B),
        ‖muTwisted p (B + 1) θ ((2 * u + 1 : ℕ) : ZMod (2 ^ (B + 1)))‖ ^ 4) ≤
      (1 + (2 * p - 1) ^ 4) *
        ∑ u ∈ Finset.range (2 ^ (B - 1)),
          ‖muTwisted p B θ ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4 := by
  have h2B : 2 ^ B = 2 * 2 ^ (B - 1) := by
    have : B = (B - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hsplit : (∑ u ∈ Finset.range (2 ^ B),
      ‖muTwisted p (B + 1) θ ((2 * u + 1 : ℕ) : ZMod (2 ^ (B + 1)))‖ ^ 4) =
      ∑ u ∈ Finset.range (2 ^ (B - 1)),
        (‖muTwisted p (B + 1) θ ((2 * u + 1 : ℕ) : ZMod (2 ^ (B + 1)))‖ ^ 4 +
          ‖muTwisted p (B + 1) θ (((2 * u + 1 : ℕ) : ZMod (2 ^ (B + 1))) +
            ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))))‖ ^ 4) := by
    rw [h2B, two_mul, Finset.sum_range_add, Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun u _ => by
      have hnat : 2 * (2 ^ (B - 1) + u) + 1 = (2 * u + 1) + 2 ^ B := by omega
      rw [hnat, Nat.cast_add, ← two_mul, ← h2B])
  let g : ZMod (2 ^ B) → ℝ := fun r => ‖muTwisted p B θ r‖ ^ 2
  have hpair : ∀ u : ℕ,
      ‖muTwisted p (B + 1) θ ((2 * u + 1 : ℕ) : ZMod (2 ^ (B + 1)))‖ ^ 4 +
        ‖muTwisted p (B + 1) θ (((2 * u + 1 : ℕ) : ZMod (2 ^ (B + 1))) +
          ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))))‖ ^ 4 ≤
      2 * (1 - p) ^ 4 * g ((2 * u + 1 : ℕ) : ZMod (2 ^ B)) ^ 2 +
        2 * p ^ 4 * g ((3 : ZMod (2 ^ B))⁻¹ * ((2 * u + 1 : ℕ) : ZMod (2 ^ B))) ^ 2 +
        12 * p ^ 2 * (1 - p) ^ 2 *
          (g ((2 * u + 1 : ℕ) : ZMod (2 ^ B)) *
            g ((3 : ZMod (2 ^ B))⁻¹ * ((2 * u + 1 : ℕ) : ZMod (2 ^ B)))) := fun u => by
    rw [muTwisted_succ, muTwisted_add_half]
    set a := ((1 - p : ℝ) : ℂ) *
      muTwisted p B θ (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
        ((2 * u + 1 : ℕ) : ZMod (2 ^ (B + 1))))
    set b := ((p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
      addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * ((2 * u + 1 : ℕ) : ZMod (2 ^ (B + 1))))) *
      muTwisted p B θ (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
        ((3 : ZMod (2 ^ (B + 1)))⁻¹ * ((2 * u + 1 : ℕ) : ZMod (2 ^ (B + 1)))))
    have hna : ‖a‖ = (1 - p) * ‖muTwisted p B θ ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ := by
      dsimp [a]
      have hcast_a : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          ((2 * u + 1 : ℕ) : ZMod (2 ^ (B + 1))) = ((2 * u + 1 : ℕ) : ZMod (2 ^ B)) :=
        map_natCast _ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hp1),
        show ((2 * u + 1 : ℕ) : ZMod (2 ^ (B + 1))).cast =
          ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
            ((2 * u + 1 : ℕ) : ZMod (2 ^ (B + 1))) from rfl,
        hcast_a]
    have hnb : ‖b‖ = p * ‖muTwisted p B θ ((3 : ZMod (2 ^ B))⁻¹ *
        ((2 * u + 1 : ℕ) : ZMod (2 ^ B)))‖ := by
      dsimp [b]
      have hcast_b : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          ((3 : ZMod (2 ^ (B + 1)))⁻¹ * ((2 * u + 1 : ℕ) : ZMod (2 ^ (B + 1)))) =
          (3 : ZMod (2 ^ B))⁻¹ * ((2 * u + 1 : ℕ) : ZMod (2 ^ B)) := by
        rw [map_mul, castHom_three_inv, map_natCast]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0,
        Complex.norm_exp_ofReal_mul_I, norm_addCharB, mul_one, mul_one,
        show ((3 : ZMod (2 ^ (B + 1)))⁻¹ * ((2 * u + 1 : ℕ) : ZMod (2 ^ (B + 1)))).cast =
          ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
            ((3 : ZMod (2 ^ (B + 1)))⁻¹ * ((2 * u + 1 : ℕ) : ZMod (2 ^ (B + 1)))) from rfl,
        hcast_b]
    calc ‖a + b‖ ^ 4 + ‖a - b‖ ^ 4
        ≤ 2 * ‖a‖ ^ 4 + 2 * ‖b‖ ^ 4 + 12 * ‖a‖ ^ 2 * ‖b‖ ^ 2 :=
          norm_add_pow4_add_norm_sub_pow4_le a b
      _ = _ := by rw [hna, hnb]; dsimp [g]; ring
  set S := ∑ u ∈ Finset.range (2 ^ (B - 1)), g ((2 * u + 1 : ℕ) : ZMod (2 ^ B)) ^ 2
  have hS_inv : (∑ u ∈ Finset.range (2 ^ (B - 1)),
      g ((3 : ZMod (2 ^ B))⁻¹ * ((2 * u + 1 : ℕ) : ZMod (2 ^ B))) ^ 2) = S :=
    odd_shell_inv_three_sum_eq B (fun r => g r ^ 2)
  have hcross : (∑ u ∈ Finset.range (2 ^ (B - 1)),
      g ((2 * u + 1 : ℕ) : ZMod (2 ^ B)) *
        g ((3 : ZMod (2 ^ B))⁻¹ * ((2 * u + 1 : ℕ) : ZMod (2 ^ B)))) ≤ S := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 ^ (B - 1)))
      (fun u => g ((2 * u + 1 : ℕ) : ZMod (2 ^ B)))
      (fun u => g ((3 : ZMod (2 ^ B))⁻¹ * ((2 * u + 1 : ℕ) : ZMod (2 ^ B))))
    rw [hS_inv] at hcs
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_nonneg S]
  have hsum_eq : S = ∑ u ∈ Finset.range (2 ^ (B - 1)),
      ‖muTwisted p B θ ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4 :=
    Finset.sum_congr rfl fun u _ => by dsimp [g]; ring
  rw [hsplit]
  calc _ ≤ ∑ u ∈ Finset.range (2 ^ (B - 1)),
          (2 * (1 - p) ^ 4 * g ((2 * u + 1 : ℕ) : ZMod (2 ^ B)) ^ 2 +
            2 * p ^ 4 * g ((3 : ZMod (2 ^ B))⁻¹ * ((2 * u + 1 : ℕ) : ZMod (2 ^ B))) ^ 2 +
            12 * p ^ 2 * (1 - p) ^ 2 *
              (g ((2 * u + 1 : ℕ) : ZMod (2 ^ B)) *
                g ((3 : ZMod (2 ^ B))⁻¹ * ((2 * u + 1 : ℕ) : ZMod (2 ^ B))))) :=
        Finset.sum_le_sum fun u _ => hpair u
    _ = 2 * (1 - p) ^ 4 * S + 2 * p ^ 4 * S +
          12 * p ^ 2 * (1 - p) ^ 2 *
            ∑ u ∈ Finset.range (2 ^ (B - 1)),
              g ((2 * u + 1 : ℕ) : ZMod (2 ^ B)) *
                g ((3 : ZMod (2 ^ B))⁻¹ * ((2 * u + 1 : ℕ) : ZMod (2 ^ B))) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hS_inv]
    _ ≤ (2 * (1 - p) ^ 4 + 2 * p ^ 4 + 12 * p ^ 2 * (1 - p) ^ 2) * S := by
        nlinarith [show 0 ≤ 12 * p ^ 2 * (1 - p) ^ 2 by positivity]
    _ = (1 + (2 * p - 1) ^ 4) *
          ∑ u ∈ Finset.range (2 ^ (B - 1)),
            ‖muTwisted p B θ ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4 := by
        rw [hsum_eq]; ring

/-- **Universal Phase-Twisted `L^4` Odd-Shell Bound (`#595`):**
For every `p ∈ [0, 1]`, `θ ∈ ℝ`, and `B ≥ 1`. -/
theorem sum_odd_shell_muTwisted_pow4_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : ℝ)
    {B : ℕ} (hB : 1 ≤ B) :
    (∑ u ∈ Finset.range (2 ^ (B - 1)),
        ‖muTwisted p B θ ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4) ≤
      (1 + (2 * p - 1) ^ 4) ^ (B - 1) * ‖muTwisted p 1 θ 1‖ ^ 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, B = k + 1 := ⟨B - 1, by omega⟩
  clear hB
  induction k with
  | zero => simp
  | succ k' ih =>
      have hstep := sum_odd_shell_pow4_step hp0 hp1 (by omega : 1 ≤ k' + 1) θ
      have hpos : 0 ≤ 1 + (2 * p - 1) ^ 4 := by positivity
      calc (∑ u ∈ Finset.range (2 ^ (k' + 1 + 1 - 1)),
              ‖muTwisted p (k' + 1 + 1) θ ((2 * u + 1 : ℕ) : ZMod (2 ^ (k' + 1 + 1)))‖ ^ 4)
          = ∑ u ∈ Finset.range (2 ^ (k' + 1)),
              ‖muTwisted p ((k' + 1) + 1) θ ((2 * u + 1 : ℕ) : ZMod (2 ^ ((k' + 1) + 1)))‖ ^ 4 := rfl
        _ ≤ (1 + (2 * p - 1) ^ 4) *
              ∑ u ∈ Finset.range (2 ^ (k' + 1 - 1)),
                ‖muTwisted p (k' + 1) θ ((2 * u + 1 : ℕ) : ZMod (2 ^ (k' + 1)))‖ ^ 4 := hstep
        _ ≤ (1 + (2 * p - 1) ^ 4) * ((1 + (2 * p - 1) ^ 4) ^ k' * ‖muTwisted p 1 θ 1‖ ^ 4) :=
            mul_le_mul_of_nonneg_left ih hpos
        _ = (1 + (2 * p - 1) ^ 4) ^ (k' + 1) * ‖muTwisted p 1 θ 1‖ ^ 4 := by
            rw [pow_succ']; ring

/-- **Universal `μ_B` `L^4` Odd-Shell Bound (`#595`):**
`∑_{u < 2^(B-1)} ‖μ_B(2u + 1)‖^4 ≤ (2p - 1)^4 * (1 + (2p - 1)^4)^(B - 1)`. -/
theorem sum_odd_shell_muTwoAdic_pow4_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {B : ℕ} (hB : 1 ≤ B) :
    (∑ u ∈ Finset.range (2 ^ (B - 1)),
        ‖muTwoAdic p B ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4) ≤
      (2 * p - 1) ^ 4 * (1 + (2 * p - 1) ^ 4) ^ (B - 1) := by
  have h := sum_odd_shell_muTwisted_pow4_le hp0 hp1 0 hB
  simp only [muTwisted_zero_angle] at h
  rw [norm_muTwoAdic_one_odd, show |2 * p - 1| ^ 4 = (2 * p - 1) ^ 4 by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at h
  linarith

/-! ## 3. Sharpened `S_4^{diff}` Bound (`42.6x` Tighter Than `#593` at `B = 16`) -/

/-- **Sharpened Odd-Shell Fourth-Moment Difference Bound (`#595`):**
For every `p ∈ [0, 1]` and `B ≥ 4`,
`s4DiffOdd p B ≤ 8 * p^2 * (1 - p)^2 * (2p - 1)^4 * (1 + (2p - 1)^4)^(B - 2)`. -/
theorem s4DiffOdd_le_l4_parallelogram {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {B : ℕ} (hB : 4 ≤ B) :
    s4DiffOdd p B ≤
      8 * p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) ^ 4 * (1 + (2 * p - 1) ^ 4) ^ (B - 2) := by
  obtain ⟨B1, rfl⟩ : ∃ B1, B = B1 + 1 := ⟨B - 1, by omega⟩
  have hB1 : 3 ≤ B1 := by omega
  unfold s4DiffOdd
  rw [show B1 + 1 - 3 = B1 - 2 by omega]
  have hterm : ∀ m : ℕ,
      (‖muTwoAdic p (B1 + 1) ((3 : ZMod (2 ^ (B1 + 1))) ^ m)‖ ^ 2 -
        ‖muTwoAdic p (B1 + 1) ((3 : ZMod (2 ^ (B1 + 1))) ^ (m + 2 ^ (B1 - 2)))‖ ^ 2) ^ 2 ≤
      16 * p ^ 2 * (1 - p) ^ 2 *
        (‖muTwoAdic p B1 ((3 : ZMod (2 ^ B1)) ^ m)‖ ^ 2 *
          ‖muTwoAdic p B1 ((3 : ZMod (2 ^ B1))⁻¹ * (3 : ZMod (2 ^ B1)) ^ m)‖ ^ 2) := fun m => by
    rw [twin_three_pow_half B1 m hB1, muTwoAdic_succ]
    have hhalf := castHom_two_pow_self B1
    have hadd_succ := muTwoAdic_succ p B1
      ((3 : ZMod (2 ^ (B1 + 1))) ^ m + ((2 ^ B1 : ℕ) : ZMod (2 ^ (B1 + 1))))
    have hc1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B1)) (ZMod (2 ^ B1))
        ((3 : ZMod (2 ^ (B1 + 1))) ^ m + ((2 ^ B1 : ℕ) : ZMod (2 ^ (B1 + 1)))) =
        (3 : ZMod (2 ^ B1)) ^ m := by
      rw [map_add, hhalf, add_zero, castHom_three_pow]
    have hc2 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B1)) (ZMod (2 ^ B1))
        ((3 : ZMod (2 ^ (B1 + 1)))⁻¹ *
          ((3 : ZMod (2 ^ (B1 + 1))) ^ m + ((2 ^ B1 : ℕ) : ZMod (2 ^ (B1 + 1))))) =
        (3 : ZMod (2 ^ B1))⁻¹ * (3 : ZMod (2 ^ B1)) ^ m := by
      rw [mul_add, map_add, map_mul (ZMod.castHom _ _) _ ((2 ^ B1 : ℕ) : ZMod (2 ^ (B1 + 1))),
        hhalf, mul_zero, add_zero, map_mul, castHom_three_inv, castHom_three_pow]
    have hph : addCharB (B1 + 1) (-((3 : ZMod (2 ^ (B1 + 1)))⁻¹ *
        ((3 : ZMod (2 ^ (B1 + 1))) ^ m + ((2 ^ B1 : ℕ) : ZMod (2 ^ (B1 + 1)))))) =
        -addCharB (B1 + 1) (-((3 : ZMod (2 ^ (B1 + 1)))⁻¹ * (3 : ZMod (2 ^ (B1 + 1))) ^ m)) := by
      have harg : -((3 : ZMod (2 ^ (B1 + 1)))⁻¹ *
          ((3 : ZMod (2 ^ (B1 + 1))) ^ m + ((2 ^ B1 : ℕ) : ZMod (2 ^ (B1 + 1))))) =
          -((3 : ZMod (2 ^ (B1 + 1)))⁻¹ * (3 : ZMod (2 ^ (B1 + 1))) ^ m) +
            (-(((2 ^ B1 : ℕ) : ZMod (2 ^ (B1 + 1))) * (3 : ZMod (2 ^ (B1 + 1)))⁻¹)) := by ring
      rw [harg, odd_mul_half_zmod B1 _ (inv_three_isUnit_two_pow (B1 + 1)), neg_half_zmod_eq,
        addCharB_add_half]
    rw [hc1, hc2, hph] at hadd_succ
    rw [hadd_succ, castHom_three_pow, map_mul, castHom_three_inv, castHom_three_pow]
    set A := ((1 - p : ℝ) : ℂ) * muTwoAdic p B1 ((3 : ZMod (2 ^ B1)) ^ m)
    set C := ((p : ℝ) : ℂ) *
      addCharB (B1 + 1) (-((3 : ZMod (2 ^ (B1 + 1)))⁻¹ * (3 : ZMod (2 ^ (B1 + 1))) ^ m)) *
      muTwoAdic p B1 ((3 : ZMod (2 ^ B1))⁻¹ * (3 : ZMod (2 ^ B1)) ^ m)
    have hrew : ((1 - p : ℝ) : ℂ) * muTwoAdic p B1 ((3 : ZMod (2 ^ B1)) ^ m) +
        ((p : ℝ) : ℂ) * -addCharB (B1 + 1) (-((3 : ZMod (2 ^ (B1 + 1)))⁻¹ *
          (3 : ZMod (2 ^ (B1 + 1))) ^ m)) *
          muTwoAdic p B1 ((3 : ZMod (2 ^ B1))⁻¹ * (3 : ZMod (2 ^ B1)) ^ m) = A - C := by
      dsimp [A, C]; ring
    rw [hrew]
    have hdiff : ‖A + C‖ ^ 2 - ‖A - C‖ ^ 2 = 4 * (A.re * C.re + A.im * C.im) := by
      have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hn (A + C), hn (A - C)]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring
    have hcs : (A.re * C.re + A.im * C.im) ^ 2 ≤ ‖A‖ ^ 2 * ‖C‖ ^ 2 := by
      have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hn A, hn C]; nlinarith [sq_nonneg (A.re * C.im - A.im * C.re)]
    have hna : ‖A‖ ^ 2 = (1 - p) ^ 2 * ‖muTwoAdic p B1 ((3 : ZMod (2 ^ B1)) ^ m)‖ ^ 2 := by
      dsimp [A]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hp1), mul_pow]
    have hnc : ‖C‖ ^ 2 = p ^ 2 *
        ‖muTwoAdic p B1 ((3 : ZMod (2 ^ B1))⁻¹ * (3 : ZMod (2 ^ B1)) ^ m)‖ ^ 2 := by
      dsimp [C]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0,
        norm_addCharB, mul_one, mul_pow]
    rw [hdiff]
    nlinarith [hna, hnc]
  let h : ℕ → ℝ := fun m => ‖muTwoAdic p B1 ((3 : ZMod (2 ^ B1)) ^ m)‖ ^ 2
  have hshift : (∑ m ∈ Finset.range (2 ^ (B1 - 2)),
      ‖muTwoAdic p B1 ((3 : ZMod (2 ^ B1))⁻¹ * (3 : ZMod (2 ^ B1)) ^ m)‖ ^ 4) =
      ∑ m ∈ Finset.range (2 ^ (B1 - 2)), h m ^ 2 := by
    have hord : (3 : ZMod (2 ^ B1)) ^ 2 ^ (B1 - 2) = 1 := three_pow_two_pow_eq_one_zmod B1 hB1
    have heq_f : ∀ m, (3 : ZMod (2 ^ B1))⁻¹ * (3 : ZMod (2 ^ B1)) ^ (m + 1) =
        (3 : ZMod (2 ^ B1)) ^ m := fun m => inv_three_mul_three_pow_succ B1 m
    have hbij : (∑ m ∈ Finset.range (2 ^ (B1 - 2)), h m ^ 2) =
        ∑ m ∈ Finset.range (2 ^ (B1 - 2)),
          ‖muTwoAdic p B1 ((3 : ZMod (2 ^ B1))⁻¹ * (3 : ZMod (2 ^ B1)) ^ m)‖ ^ 4 := by
      have hpos : 0 < 2 ^ (B1 - 2) := by positivity
      obtain ⟨N, hN⟩ : ∃ N, 2 ^ (B1 - 2) = N + 1 := ⟨2 ^ (B1 - 2) - 1, by omega⟩
      rw [hN, Finset.sum_range_succ, Finset.sum_range_succ']
      have h0 : (3 : ZMod (2 ^ B1))⁻¹ * (3 : ZMod (2 ^ B1)) ^ 0 =
          (3 : ZMod (2 ^ B1)) ^ N := by
        rw [pow_zero, mul_one]
        have hm : (3 : ZMod (2 ^ B1)) * (3 : ZMod (2 ^ B1)) ^ N = 1 := by
          rw [← pow_succ', ← hN, hord]
        exact zmod_inv_three_mul_left_cancel (by rw [three_mul_inv_zmod, hm])
      rw [h0]
      simp_rw [heq_f]
      dsimp [h]
      simp_rw [show ∀ z : ℂ, (‖z‖ ^ 2) ^ 2 = ‖z‖ ^ 4 from fun _ => by ring]
    exact hbij.symm
  have hsum_h2 : (∑ m ∈ Finset.range (2 ^ (B1 - 2)), h m ^ 2) =
      (1 / 2 : ℝ) * ∑ u ∈ Finset.range (2 ^ (B1 - 1)),
        ‖muTwoAdic p B1 ((2 * u + 1 : ℕ) : ZMod (2 ^ B1))‖ ^ 4 := by
    have hbij := odd_shell_pm_three_pow_bij B1 hB1 (fun r => ‖muTwoAdic p B1 r‖ ^ 4)
    rw [hbij]
    have hev : (∑ m ∈ Finset.range (2 ^ (B1 - 2)),
        (‖muTwoAdic p B1 ((3 : ZMod (2 ^ B1)) ^ m)‖ ^ 4 +
          ‖muTwoAdic p B1 (-((3 : ZMod (2 ^ B1)) ^ m))‖ ^ 4)) =
        2 * ∑ m ∈ Finset.range (2 ^ (B1 - 2)), h m ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by
        rw [muTwoAdic_neg_norm]; dsimp [h]; ring
    rw [hev]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 ^ (B1 - 2)))
    (fun m => h m)
    (fun m => ‖muTwoAdic p B1 ((3 : ZMod (2 ^ B1))⁻¹ * (3 : ZMod (2 ^ B1)) ^ m)‖ ^ 2)
  have hshift' : (∑ m ∈ Finset.range (2 ^ (B1 - 2)),
      (‖muTwoAdic p B1 ((3 : ZMod (2 ^ B1))⁻¹ * (3 : ZMod (2 ^ B1)) ^ m)‖ ^ 2) ^ 2) =
      ∑ m ∈ Finset.range (2 ^ (B1 - 2)), h m ^ 2 := by
    rw [← hshift]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hshift'] at hcs
  have hS0 : 0 ≤ ∑ m ∈ Finset.range (2 ^ (B1 - 2)), h m ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hprod_le : (∑ m ∈ Finset.range (2 ^ (B1 - 2)),
      h m * ‖muTwoAdic p B1 ((3 : ZMod (2 ^ B1))⁻¹ * (3 : ZMod (2 ^ B1)) ^ m)‖ ^ 2) ≤
      ∑ m ∈ Finset.range (2 ^ (B1 - 2)), h m ^ 2 := by nlinarith
  have hl4 := sum_odd_shell_muTwoAdic_pow4_le hp0 hp1 (by omega : 1 ≤ B1)
  rw [show B1 + 1 - 2 = B1 - 1 by omega]
  calc _ ≤ ∑ m ∈ Finset.range (2 ^ (B1 - 2)),
          16 * p ^ 2 * (1 - p) ^ 2 *
            (h m * ‖muTwoAdic p B1 ((3 : ZMod (2 ^ B1))⁻¹ * (3 : ZMod (2 ^ B1)) ^ m)‖ ^ 2) :=
        Finset.sum_le_sum fun m _ => hterm m
    _ = 16 * p ^ 2 * (1 - p) ^ 2 *
          ∑ m ∈ Finset.range (2 ^ (B1 - 2)),
            h m * ‖muTwoAdic p B1 ((3 : ZMod (2 ^ B1))⁻¹ * (3 : ZMod (2 ^ B1)) ^ m)‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 16 * p ^ 2 * (1 - p) ^ 2 * ∑ m ∈ Finset.range (2 ^ (B1 - 2)), h m ^ 2 :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = 8 * p ^ 2 * (1 - p) ^ 2 * ∑ u ∈ Finset.range (2 ^ (B1 - 1)),
          ‖muTwoAdic p B1 ((2 * u + 1 : ℕ) : ZMod (2 ^ B1))‖ ^ 4 := by
        rw [hsum_h2]; ring
    _ ≤ 8 * p ^ 2 * (1 - p) ^ 2 * ((2 * p - 1) ^ 4 * (1 + (2 * p - 1) ^ 4) ^ (B1 - 1)) :=
        mul_le_mul_of_nonneg_left hl4 (by positivity)
    _ = 8 * p ^ 2 * (1 - p) ^ 2 * (2 * p - 1) ^ 4 * (1 + (2 * p - 1) ^ 4) ^ (B1 - 1) := by ring

/-! ## 4. Finite Discrete `(B + 1)`-Point DFT Single-Slice Extraction & `L^4` Bound -/

private lemma geom_sum_root_of_unity (N j m : ℕ) (hN : 0 < N) (hj : j < N) (hm : m < N) :
    (∑ a ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I *
          ((((j : ℤ) - (m : ℤ)) * (a : ℤ) : ℤ) : ℂ) / (N : ℂ))) =
      if j = m then (N : ℂ) else 0 := by
  by_cases hjm : j = m
  · subst hjm; simp
  · simp only [hjm, ↓reduceIte]
    set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (m : ℤ) : ℤ) : ℂ) / (N : ℂ))
    have hsum : (∑ a ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I *
          ((((j : ℤ) - (m : ℤ)) * (a : ℤ) : ℤ) : ℂ) / (N : ℂ))) =
        ∑ a ∈ Finset.range N, z ^ a :=
      Finset.sum_congr rfl fun a _ => by
        dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hne1 : z ≠ 1 := by
      intro hz1
      dsimp [z] at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨k, hk⟩
      have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hdiv : (((j : ℤ) - (m : ℤ) : ℤ) : ℂ) / (N : ℂ) = (k : ℂ) :=
        mul_left_cancel₀ h2pi (by
          calc (2 * Real.pi * Complex.I) * ((((j : ℤ) - (m : ℤ) : ℤ) : ℂ) / (N : ℂ))
              = 2 * Real.pi * Complex.I * (((j : ℤ) - (m : ℤ) : ℤ) : ℂ) / (N : ℂ) := by ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
            _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring)
      have heq_c : (((j : ℤ) - (m : ℤ) : ℤ) : ℂ) = (k : ℂ) * (N : ℂ) := by
        have := congrArg (· * (N : ℂ)) hdiv; simpa [div_mul_cancel₀ _ hNc] using this
      have hre := congrArg Complex.re heq_c
      simp only [Complex.intCast_re, Complex.mul_re, Complex.natCast_re, Complex.intCast_im,
        Complex.natCast_im, mul_zero, sub_zero] at hre
      have hZ : (j : ℤ) - (m : ℤ) = k * (N : ℤ) := by exact_mod_cast hre
      have hd : (N : ℤ) ∣ (j : ℤ) - (m : ℤ) := ⟨k, by linarith⟩
      have hd_nat : N ∣ ((j : ℤ) - (m : ℤ)).natAbs := by
        simpa [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
      have hne0 : ((j : ℤ) - (m : ℤ)).natAbs ≠ 0 := by omega
      have hle : N ≤ ((j : ℤ) - (m : ℤ)).natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hd_nat
      omega
    have hpow : z ^ N = 1 := by
      dsimp [z]; rw [← Complex.exp_nat_mul]
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (((j : ℤ) - (m : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
          (((j : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hNc]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hsum]
    have hmul : (z - 1) * ∑ a ∈ Finset.range N, z ^ a = z ^ N - 1 := by
      simpa [mul_comm] using geom_sum_mul z N
    rw [hpow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)

/-- **Zero-Integral Discrete `(B + 1)`-Point DFT Single-Slice Extraction (`#595`):**
Recovers `p^m (1 - p)^(B - m) H_{B, m}(r)` identically from `B + 1` evaluations of `muTwisted`. -/
theorem hammingSliceMu_eq_avg_muTwisted (p : ℝ) (B m : ℕ) (hm : m ≤ B) (r : ZMod (2 ^ B)) :
    ((p ^ m * (1 - p) ^ (B - m) : ℝ) : ℂ) * hammingSliceMu B m r =
      (1 / ((B + 1 : ℕ) : ℂ)) *
        ∑ a ∈ Finset.range (B + 1),
          Complex.exp (-(2 * Real.pi * Complex.I * ((m * a : ℕ) : ℂ) / ((B + 1 : ℕ) : ℂ))) *
            muTwisted p B (2 * Real.pi * (a : ℝ) / ((B + 1 : ℕ) : ℝ)) r := by
  simp_rw [muTwisted_eq_sum_hammingSliceMu, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range (B + 1),
      (∑ a ∈ Finset.range (B + 1),
        (1 / ((B + 1 : ℕ) : ℂ)) *
          (Complex.exp (-(2 * Real.pi * Complex.I * ((m * a : ℕ) : ℂ) / ((B + 1 : ℕ) : ℂ))) *
            (((p ^ j * (1 - p) ^ (B - j) : ℝ) : ℂ) *
              Complex.exp (((j : ℕ) : ℂ) *
                (((2 * Real.pi * (a : ℝ) / ((B + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) *
              hammingSliceMu B j r))) =
      if j = m then
        (((p ^ m * (1 - p) ^ (B - m) : ℝ) : ℂ) * hammingSliceMu B m r)
      else 0 := by
    intro j hj
    rw [← Finset.mul_sum]
    have hfac : ∀ a ∈ Finset.range (B + 1),
        Complex.exp (-(2 * Real.pi * Complex.I * ((m * a : ℕ) : ℂ) / ((B + 1 : ℕ) : ℂ))) *
          (((p ^ j * (1 - p) ^ (B - j) : ℝ) : ℂ) *
            Complex.exp (((j : ℕ) : ℂ) *
              (((2 * Real.pi * (a : ℝ) / ((B + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) *
            hammingSliceMu B j r) =
        (((p ^ j * (1 - p) ^ (B - j) : ℝ) : ℂ) * hammingSliceMu B j r) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((j : ℤ) - (m : ℤ)) * (a : ℤ) : ℤ) : ℂ) / ((B + 1 : ℕ) : ℂ)) := fun a _ => by
      have hexp :
          Complex.exp (-(2 * Real.pi * Complex.I * ((m * a : ℕ) : ℂ) / ((B + 1 : ℕ) : ℂ))) *
            Complex.exp (((j : ℕ) : ℂ) *
              (((2 * Real.pi * (a : ℝ) / ((B + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (2 * Real.pi * Complex.I *
            ((((j : ℤ) - (m : ℤ)) * (a : ℤ) : ℤ) : ℂ) / ((B + 1 : ℕ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc _ = (((p ^ j * (1 - p) ^ (B - j) : ℝ) : ℂ) * hammingSliceMu B j r) *
            (Complex.exp (-(2 * Real.pi * Complex.I * ((m * a : ℕ) : ℂ) / ((B + 1 : ℕ) : ℂ))) *
              Complex.exp (((j : ℕ) : ℂ) *
                (((2 * Real.pi * (a : ℝ) / ((B + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I))) := by ring
        _ = _ := by rw [hexp]
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum,
      geom_sum_root_of_unity (B + 1) j m (by omega) (Finset.mem_range.mp hj) (by omega)]
    split_ifs with hjm
    · subst hjm
      have hnz : ((B + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hnz]
    · simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (B + 1)) m]
  simp only [Finset.mem_range.mpr (Nat.lt_succ_of_le hm), ↓reduceIte]

private lemma norm_sum_pow4_le_card_cube_mul_sum_pow4 {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, ‖f i‖ ^ 4 := by
  have h1 : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
  have h2 : (∑ i ∈ s, ‖f i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
    simpa [mul_comm] using hcs
  have h3 : (∑ i ∈ s, ‖f i‖ ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 4 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖ ^ 2)
    have h4eq : (∑ i ∈ s, (‖f i‖ ^ 2) ^ 2) = ∑ i ∈ s, ‖f i‖ ^ 4 :=
      Finset.sum_congr rfl fun _ _ => by ring
    simpa [h4eq, mul_comm] using hcs
  have hstep1 : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  calc ‖∑ i ∈ s, f i‖ ^ 4
      = (‖∑ i ∈ s, f i‖ ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hstep1 2
    _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, ‖f i‖ ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 4) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = (s.card : ℝ) ^ 3 * ∑ i ∈ s, ‖f i‖ ^ 4 := by ring

/-- **Zero-Integral Exact Single-Hamming-Slice `L^4` Odd-Shell Bound (`#595`):**
For every `p ∈ [0, 1]`, `B ≥ 1`, and `m ≤ B`. -/
theorem sum_odd_shell_hammingSliceMu_pow4_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {B m : ℕ} (hB : 1 ≤ B) (hm : m ≤ B) :
    (p ^ m * (1 - p) ^ (B - m)) ^ 4 *
        (∑ u ∈ Finset.range (2 ^ (B - 1)),
          ‖hammingSliceMu B m ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4) ≤
      (1 + (2 * p - 1) ^ 4) ^ (B - 1) := by
  have hpt : ∀ u : ℕ,
      (p ^ m * (1 - p) ^ (B - m)) ^ 4 *
          ‖hammingSliceMu B m ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4 ≤
        (1 / ((B + 1 : ℕ) : ℝ)) *
          ∑ a ∈ Finset.range (B + 1),
            ‖muTwisted p B (2 * Real.pi * (a : ℝ) / ((B + 1 : ℕ) : ℝ))
              ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4 := fun u => by
    have hwt_nn : 0 ≤ p ^ m * (1 - p) ^ (B - m) :=
      mul_nonneg (pow_nonneg hp0 m) (pow_nonneg (sub_nonneg.mpr hp1) _)
    have hlhs : (p ^ m * (1 - p) ^ (B - m)) ^ 4 *
        ‖hammingSliceMu B m ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4 =
        ‖((p ^ m * (1 - p) ^ (B - m) : ℝ) : ℂ) *
          hammingSliceMu B m ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwt_nn]; ring
    rw [hlhs, hammingSliceMu_eq_avg_muTwisted p B m hm]
    rw [norm_mul, mul_pow, show ‖(1 : ℂ) / ((B + 1 : ℕ) : ℂ)‖ = 1 / ((B + 1 : ℕ) : ℝ) by
      rw [one_div, norm_inv, Complex.norm_natCast, one_div]]
    have hj := norm_sum_pow4_le_card_cube_mul_sum_pow4 (Finset.range (B + 1))
      (fun a => Complex.exp (-(2 * Real.pi * Complex.I * ((m * a : ℕ) : ℂ) / ((B + 1 : ℕ) : ℂ))) *
        muTwisted p B (2 * Real.pi * (a : ℝ) / ((B + 1 : ℕ) : ℝ))
          ((2 * u + 1 : ℕ) : ZMod (2 ^ B)))
    rw [Finset.card_range] at hj
    have hnorm_eq : ∀ a ∈ Finset.range (B + 1),
        ‖Complex.exp (-(2 * Real.pi * Complex.I * ((m * a : ℕ) : ℂ) / ((B + 1 : ℕ) : ℂ))) *
          muTwisted p B (2 * Real.pi * (a : ℝ) / ((B + 1 : ℕ) : ℝ))
            ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4 =
        ‖muTwisted p B (2 * Real.pi * (a : ℝ) / ((B + 1 : ℕ) : ℝ))
          ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4 := fun a _ => by
      have hexp_n : ‖Complex.exp (-(2 * Real.pi * Complex.I *
          ((m * a : ℕ) : ℂ) / ((B + 1 : ℕ) : ℂ)))‖ = 1 := by
        have harg : -(2 * Real.pi * Complex.I * ((m * a : ℕ) : ℂ) / ((B + 1 : ℕ) : ℂ)) =
            ((-(2 * Real.pi * ((m * a : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp_n, one_mul]
    rw [Finset.sum_congr rfl hnorm_eq] at hj
    have hNpos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
    calc (1 / ((B + 1 : ℕ) : ℝ)) ^ 4 * _
        ≤ (1 / ((B + 1 : ℕ) : ℝ)) ^ 4 * (((B + 1 : ℕ) : ℝ) ^ 3 * _) :=
          mul_le_mul_of_nonneg_left hj (by positivity)
      _ = (1 / ((B + 1 : ℕ) : ℝ)) * _ := by field_simp [hNpos.ne']
  rw [Finset.mul_sum]
  calc _ ≤ ∑ u ∈ Finset.range (2 ^ (B - 1)),
          (1 / ((B + 1 : ℕ) : ℝ)) *
            ∑ a ∈ Finset.range (B + 1),
              ‖muTwisted p B (2 * Real.pi * (a : ℝ) / ((B + 1 : ℕ) : ℝ))
                ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4 :=
        Finset.sum_le_sum fun u _ => hpt u
    _ = (1 / ((B + 1 : ℕ) : ℝ)) *
          ∑ a ∈ Finset.range (B + 1),
            ∑ u ∈ Finset.range (2 ^ (B - 1)),
              ‖muTwisted p B (2 * Real.pi * (a : ℝ) / ((B + 1 : ℕ) : ℝ))
                ((2 * u + 1 : ℕ) : ZMod (2 ^ B))‖ ^ 4 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1 / ((B + 1 : ℕ) : ℝ)) *
          ∑ _a ∈ Finset.range (B + 1), (1 + (2 * p - 1) ^ 4) ^ (B - 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
        have hm1 := norm_muTwisted_one_le_one hp0 hp1
          (2 * Real.pi * (a : ℝ) / ((B + 1 : ℕ) : ℝ)) 1
        have hm1_4 : ‖muTwisted p 1 (2 * Real.pi * (a : ℝ) / ((B + 1 : ℕ) : ℝ)) 1‖ ^ 4 ≤ 1 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hm1 4; simpa using this
        calc _ ≤ (1 + (2 * p - 1) ^ 4) ^ (B - 1) *
                ‖muTwisted p 1 (2 * Real.pi * (a : ℝ) / ((B + 1 : ℕ) : ℝ)) 1‖ ^ 4 :=
              sum_odd_shell_muTwisted_pow4_le hp0 hp1 _ hB
          _ ≤ (1 + (2 * p - 1) ^ 4) ^ (B - 1) * 1 :=
              mul_le_mul_of_nonneg_left hm1_4 (by positivity)
          _ = _ := mul_one _
    _ = (1 + (2 * p - 1) ^ 4) ^ (B - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hNne : ((B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hNne]

end

end CollatzAnalytic.TwistedL4ParallelogramAndSliceMomentBase

/- APAF Bioinformatics | TwistedL4ParallelogramAndSliceMomentBase.lean | Approved | 2026-12-19 -/
