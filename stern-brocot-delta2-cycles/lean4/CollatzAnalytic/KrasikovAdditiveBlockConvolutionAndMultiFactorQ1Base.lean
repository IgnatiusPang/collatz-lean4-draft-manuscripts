/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import CollatzAnalytic.KrasikovConductorFourierCocycleBase

/-!
# Additive-Block Convolution & Fourier Factorisation Base (`SB #678` Base)

Unconditional, non-closing Side-A foundations (`collatz_conjecture_closed = false`; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy
`#613`/`#614`/`#689` hubs; pure Mathlib + `#674` `KrasikovConductorFourierCocycleBase`):

1. **Probability-normalised additive Fourier transform (`probAddFT`)** on `ZMod N`, linked
   directly to `#674`'s `addDFT` via `probAddFT_eq_mul_addDFT`, with additive character laws
   (`addCharNeg_zero`, `addCharNeg_add`, `addCharNeg_neg`, `addCharNeg_norm`,
   `addCharNeg_natCast_eq`).
2. **Exact orthogonality, Parseval identity, and Fourier inversion** on `ZMod N`, including
   both the full minor-arc `ℓ¹` lower bound and the major-arc/minor-arc split lower bound for
   real probability measures.
3. **Exact Way 1 additive-block convolution factorisation:** binary (`addConv`), list
   (`listAddConv`), and `Fin r`-indexed shifted independent convolution (`finAddConv`), yielding
   the multiplicative Fourier product identity for arbitrary tuples of block laws and shifts,
   the equal-block-sum Syracuse specialisation on `ZMod (p ^ (r * L))` with shift base
   `p ^ L * invTwoMod p (r * L) ^ Δ₁`, and the block-sum conditioned mixture formula.

Scope note: this module establishes exact algebraic and Fourier identities on `ZMod N`. It does
not prove any open minor-arc spectral gap, and `collatz_conjecture_closed = false`.
-/

namespace CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Base

noncomputable section

open scoped BigOperators
open CollatzAnalytic.KrasikovConductorFourierCocycleBase

/-! ## 1. Additive Characters & Probability-Normalised Fourier Transform -/

/-- Probability-normalised additive Fourier transform `μ̂(ξ) = ∑_x μ(x) e(-ξ x / N)`. -/
def probAddFT (N : ℕ) [NeZero N] (μ : ZMod N → ℂ) (ξ : ZMod N) : ℂ :=
  ∑ x : ZMod N, μ x * addCharNeg N (ξ * x)

/-- Exact scaling bridge linking `probAddFT` to `#674`'s `addDFT`. -/
theorem probAddFT_eq_mul_addDFT {N : ℕ} [NeZero N] (μ : ZMod N → ℂ) (ξ : ZMod N) :
    probAddFT N μ ξ = (N : ℂ) * addDFT N μ ξ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold probAddFT addDFT
  rw [← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
  refine (Finset.sum_nbij (fun r : ℕ => (r : ZMod N)) (fun _ _ => Finset.mem_univ _)
    (fun _ ha _ hb heq => by
      have hv := congr_arg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
           ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at hv)
    (fun x _ => ⟨x.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt x)),
      ZMod.natCast_zmod_val x⟩)
    (fun _ _ => rfl)).symm

/-- Periodicity of `exp(-2πi a / N)` modulo `N`. -/
lemma addCharNeg_exp_modEq {N a b : ℕ} (hN : 0 < N) (h : a ≡ b [MOD N]) :
    Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) / (N : ℂ))) =
      Complex.exp (-2 * Real.pi * Complex.I * ((b : ℂ) / (N : ℂ))) := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h).symm
  have htc : (a : ℂ) = (b : ℂ) + (N : ℂ) * (t : ℂ) := by
    have h' := congr_arg (Int.cast (R := ℂ)) ht
    push_cast at h'
    linear_combination h'
  rw [show -2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (N : ℂ)) =
        -2 * Real.pi * Complex.I * ((b : ℂ) / (N : ℂ)) +
        ((-t : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      rw [htc]; push_cast; field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact formula for `addCharNeg N (a : ZMod N)`. -/
lemma addCharNeg_natCast_eq {N : ℕ} [NeZero N] (a : ℕ) :
    addCharNeg N (a : ZMod N) =
      Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) / (N : ℂ))) := by
  unfold addCharNeg
  rw [ZMod.val_natCast]
  exact addCharNeg_exp_modEq (NeZero.pos N) (Nat.mod_modEq a N)

/-- The additive character vanishes to `1` at `0`. -/
@[simp] lemma addCharNeg_zero (N : ℕ) : addCharNeg N 0 = 1 := by
  unfold addCharNeg
  simp

/-- Multiplicativity of the additive character on `ZMod N`. -/
lemma addCharNeg_add {N : ℕ} [NeZero N] (x y : ZMod N) :
    addCharNeg N (x + y) = addCharNeg N x * addCharNeg N y := by
  have h1 : addCharNeg N (x + y) =
      Complex.exp (-2 * Real.pi * Complex.I * (((x.val + y.val : ℕ) : ℂ) / (N : ℂ))) := by
    rw [← addCharNeg_natCast_eq (N := N) (x.val + y.val), Nat.cast_add,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h1, addCharNeg, addCharNeg, ← Complex.exp_add, ← mul_add]
  congr 2
  push_cast
  ring

/-- Negation corresponds to complex conjugation for `addCharNeg`. -/
lemma addCharNeg_neg {N : ℕ} [NeZero N] (x : ZMod N) :
    addCharNeg N (-x) = star (addCharNeg N x) := by
  unfold addCharNeg
  rw [Complex.star_def, ← Complex.exp_conj]
  have hconj : (starRingEnd ℂ) (-2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℂ) / (N : ℂ))) =
      2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℂ) / (N : ℂ)) := by
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_div₀,
               map_natCast]
    ring
  rw [hconj]
  by_cases hx : x = 0
  · subst hx; simp
  · have hv_lt : x.val < N := ZMod.val_lt x
    have hval_neg : (-x).val = N - x.val := by
      rw [ZMod.neg_val, ite_eq_right hx]
    rw [hval_neg, Nat.cast_sub hv_lt.le]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (((N : ℂ) - (x.val : ℂ)) / (N : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℂ) / (N : ℂ)) +
          ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        field_simp [hN0]; push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every additive character value has unit complex modulus. -/
lemma addCharNeg_norm (N : ℕ) (x : ZMod N) : ‖addCharNeg N x‖ = 1 := by
  unfold addCharNeg
  have heq : -2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℂ) / (N : ℂ)) =
      ((-2 * Real.pi * ((x.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

/-- Value of `probAddFT` at frequency `0` is the total mass of `μ`. -/
lemma probAddFT_zero {N : ℕ} [NeZero N] (μ : ZMod N → ℂ) :
    probAddFT N μ 0 = ∑ x : ZMod N, μ x := by
  simp [probAddFT]

/-- Linearity of `probAddFT` over finite weighted mixtures. -/
lemma probAddFT_mixture {N : ℕ} [NeZero N] {ι : Type*} (I : Finset ι)
    (w : ι → ℂ) (μ : ι → ZMod N → ℂ) (ξ : ZMod N) :
    probAddFT N (fun x => ∑ i ∈ I, w i * μ i x) ξ =
      ∑ i ∈ I, w i * probAddFT N (μ i) ξ := by
  unfold probAddFT
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- Uniform modulus upper bound `‖μ̂(ξ)‖ ≤ 1` for real probability measures. -/
lemma norm_probAddFT_le_one {N : ℕ} [NeZero N] (μ : ZMod N → ℝ)
    (hnn : ∀ x, 0 ≤ μ x) (hsum : ∑ x : ZMod N, μ x = 1) (ξ : ZMod N) :
    ‖probAddFT N (fun x => (μ x : ℂ)) ξ‖ ≤ 1 := by
  unfold probAddFT
  calc ‖∑ x : ZMod N, (μ x : ℂ) * addCharNeg N (ξ * x)‖
      ≤ ∑ x : ZMod N, ‖(μ x : ℂ) * addCharNeg N (ξ * x)‖ := norm_sum_le _ _
    _ = ∑ x : ZMod N, μ x := Finset.sum_congr rfl fun x _ => by
        rw [norm_mul, addCharNeg_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (hnn x)]
    _ = 1 := hsum

/-! ## 2. Orthogonality, Parseval Identity, & Fourier Inversion -/

/-- Exact character orthogonality on `ZMod N`. -/
theorem sum_addCharNeg_eq {N : ℕ} [NeZero N] (x : ZMod N) :
    ∑ ξ : ZMod N, addCharNeg N (ξ * x) = if x = 0 then (N : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [ZMod.card]
  · rw [ite_eq_right hx]
    set ω := addCharNeg N x
    have hω_ne : ω ≠ 1 := by
      intro h1
      have hv_pos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx ((ZMod.val_eq_zero x).mp h)
      have hv_lt : x.val < N := ZMod.val_lt x
      have hexp := h1
      unfold ω addCharNeg at hexp
      rw [Complex.exp_eq_one_iff] at hexp
      obtain ⟨k, hk⟩ := hexp
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : -((x.val : ℂ) / (N : ℂ)) = (k : ℂ) := by
        apply mul_right_cancel₀ h2pi_ne
        linear_combination hk
      have hreal : -(x.val : ℝ) = (k : ℝ) * (N : ℝ) := by
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        have hcast : -((x.val : ℂ) / (N : ℂ)) = ((-((x.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
        have hr := congr_arg Complex.re (hcast.symm.trans hrat)
        rw [Complex.ofReal_re, Complex.intCast_re] at hr
        field_simp [hN_ne] at hr
        linarith
      have hk_int : -(x.val : ℤ) = k * (N : ℤ) := by exact_mod_cast hreal
      have hlt_z : (0 : ℤ) < (x.val : ℤ) := by exact_mod_cast hv_pos
      have hup_z : (x.val : ℤ) < (N : ℤ) := by exact_mod_cast hv_lt
      have hk_neg : k ≤ -1 := by nlinarith
      nlinarith
    have hshift : ω * ∑ ξ : ZMod N, addCharNeg N (ξ * x) =
        ∑ ξ : ZMod N, addCharNeg N (ξ * x) := by
      rw [Finset.mul_sum]
      calc ∑ ξ : ZMod N, ω * addCharNeg N (ξ * x)
          = ∑ ξ : ZMod N, addCharNeg N ((ξ + 1) * x) := Finset.sum_congr rfl fun ξ _ => by
              rw [add_mul, one_mul, addCharNeg_add, mul_comm]
        _ = ∑ ξ : ZMod N, addCharNeg N (ξ * x) :=
              Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun η => addCharNeg N (η * x))
    have hsub : (ω - 1) * ∑ ξ : ZMod N, addCharNeg N (ξ * x) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hω_ne)

/-- Exact Parseval identity for `probAddFT` on `ZMod N`. -/
theorem parseval_probAddFT {N : ℕ} [NeZero N] (μ : ZMod N → ℂ) :
    ∑ ξ : ZMod N, ‖probAddFT N μ ξ‖ ^ 2 = (N : ℝ) * ∑ x : ZMod N, ‖μ x‖ ^ 2 := by
  have hcomplex : ∑ ξ : ZMod N, probAddFT N μ ξ * star (probAddFT N μ ξ) =
      (N : ℂ) * ∑ x : ZMod N, μ x * star (μ x) := by
    calc ∑ ξ : ZMod N, probAddFT N μ ξ * star (probAddFT N μ ξ)
        = ∑ ξ : ZMod N, (∑ x : ZMod N, μ x * addCharNeg N (ξ * x)) *
            (∑ y : ZMod N, star (μ y) * addCharNeg N (-(ξ * y))) :=
          Finset.sum_congr rfl fun ξ _ => by
            unfold probAddFT
            rw [star_sum]
            refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
            rw [star_mul', ← addCharNeg_neg, mul_comm]
      _ = ∑ ξ : ZMod N, ∑ x : ZMod N, ∑ y : ZMod N,
            (μ x * star (μ y)) * addCharNeg N (ξ * (x - y)) :=
          Finset.sum_congr rfl fun ξ _ => by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [show ξ * (x - y) = ξ * x + -(ξ * y) by ring, addCharNeg_add]
            ring
      _ = ∑ x : ZMod N, ∑ y : ZMod N,
            (μ x * star (μ y)) * ∑ ξ : ZMod N, addCharNeg N (ξ * (x - y)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ x : ZMod N, ∑ y : ZMod N,
            (μ x * star (μ y)) * (if x - y = 0 then (N : ℂ) else 0) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            rw [sum_addCharNeg_eq]
      _ = ∑ x : ZMod N, (μ x * star (μ x)) * (N : ℂ) :=
          Finset.sum_congr rfl fun x _ => by
            rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hy
              have hne : x - y ≠ 0 := sub_ne_zero.mpr hy.symm
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ x) h
      _ = (N : ℂ) * ∑ x : ZMod N, μ x * star (μ x) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hnorm_sq : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_sq] at hcomplex
  exact_mod_cast hcomplex

/-- Exact discrete Fourier inversion identity for `probAddFT` on `ZMod N`. -/
theorem fourier_inversion_probAddFT {N : ℕ} [NeZero N] (μ : ZMod N → ℂ) (x : ZMod N) :
    μ x = (N : ℂ)⁻¹ * ∑ ξ : ZMod N, probAddFT N μ ξ * addCharNeg N (-(ξ * x)) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum : ∑ ξ : ZMod N, probAddFT N μ ξ * addCharNeg N (-(ξ * x)) = (N : ℂ) * μ x := by
    calc ∑ ξ : ZMod N, probAddFT N μ ξ * addCharNeg N (-(ξ * x))
        = ∑ ξ : ZMod N, ∑ y : ZMod N, μ y * addCharNeg N (ξ * (y - x)) :=
          Finset.sum_congr rfl fun ξ _ => by
            unfold probAddFT
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [show ξ * (y - x) = ξ * y + -(ξ * x) by ring, addCharNeg_add]
            ring
      _ = ∑ y : ZMod N, μ y * ∑ ξ : ZMod N, addCharNeg N (ξ * (y - x)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ y : ZMod N, μ y * (if y - x = 0 then (N : ℂ) else 0) :=
          Finset.sum_congr rfl fun y _ => by rw [sum_addCharNeg_eq]
      _ = (N : ℂ) * μ x := by
          rw [Finset.sum_eq_single x]
          · simp [mul_comm]
          · intro y _ hy
            simp [sub_ne_zero.mpr hy]
          · intro h; exact absurd (Finset.mem_univ x) h
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

/-- Exact real-valued Fourier inversion lower bound with minor-arc `ℓ¹` sum:
for every real function `μ` with `∑ x, μ x = 1`,
`μ x ≥ N⁻¹ * (1 - ∑_{ξ ≠ 0} ‖μ̂(ξ)‖)`. -/
theorem fourier_inversion_real_lower_bound {N : ℕ} [NeZero N] (μ : ZMod N → ℝ)
    (hsum : ∑ x : ZMod N, μ x = 1) (x : ZMod N) :
    ((N : ℝ)⁻¹) *
        (1 - ∑ ξ ∈ Finset.univ.erase (0 : ZMod N), ‖probAddFT N (fun y => (μ y : ℂ)) ξ‖) ≤
      μ x := by
  let μc : ZMod N → ℂ := fun y => (μ y : ℂ)
  have hinv := congr_arg Complex.re (fourier_inversion_probAddFT μc x)
  have hre_lhs : (μc x).re = μ x := Complex.ofReal_re _
  have hre_rhs : ((N : ℂ)⁻¹ * ∑ ξ : ZMod N, probAddFT N μc ξ * addCharNeg N (-(ξ * x))).re =
      (N : ℝ)⁻¹ * ∑ ξ : ZMod N, (probAddFT N μc ξ * addCharNeg N (-(ξ * x))).re := by
    have hinv_eq : (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [hinv_eq, Complex.re_ofReal_mul, Complex.re_sum]
  rw [hre_lhs, hre_rhs] at hinv
  rw [hinv]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod N))]
  have h0 : (probAddFT N μc 0 * addCharNeg N (-((0 : ZMod N) * x))).re = 1 := by
    rw [zero_mul, neg_zero, addCharNeg_zero, mul_one, probAddFT_zero]
    have hs : (∑ y : ZMod N, (μ y : ℂ)) = ((∑ y : ZMod N, μ y : ℝ) : ℂ) := by push_cast; rfl
    rw [hs, hsum, Complex.ofReal_one, Complex.one_re]
  rw [h0]
  have htail : -(∑ ξ ∈ Finset.univ.erase (0 : ZMod N), ‖probAddFT N μc ξ‖) ≤
      ∑ ξ ∈ Finset.univ.erase (0 : ZMod N),
        (probAddFT N μc ξ * addCharNeg N (-(ξ * x))).re := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun ξ _ => ?_
    have hnorm : ‖probAddFT N μc ξ * addCharNeg N (-(ξ * x))‖ = ‖probAddFT N μc ξ‖ := by
      rw [norm_mul, addCharNeg_norm, mul_one]
    have hle := Complex.abs_re_le_norm (probAddFT N μc ξ * addCharNeg N (-(ξ * x)))
    rw [hnorm] at hle
    exact neg_le_of_abs_le hle
  linarith

/-- Major-arc / minor-arc split of the real Fourier inversion lower bound:
for any `major : Finset (ZMod N)` with `0 ∈ major`,
`μ x ≥ N⁻¹ * (1 - ∑_{ξ ∈ major \ {0}} ‖μ̂(ξ)‖ - ∑_{ξ ∉ major} ‖μ̂(ξ)‖)`. -/
theorem fourier_inversion_major_minor_lower_bound {N : ℕ} [NeZero N] (μ : ZMod N → ℝ)
    (hsum : ∑ x : ZMod N, μ x = 1) (major : Finset (ZMod N)) (h0 : (0 : ZMod N) ∈ major)
    (x : ZMod N) :
    ((N : ℝ)⁻¹) *
        (1 - ∑ ξ ∈ major.erase 0, ‖probAddFT N (fun y => (μ y : ℂ)) ξ‖ -
          ∑ ξ ∈ Finset.univ \ major, ‖probAddFT N (fun y => (μ y : ℂ)) ξ‖) ≤
      μ x := by
  have hsplit : ∑ ξ ∈ Finset.univ.erase (0 : ZMod N), ‖probAddFT N (fun y => (μ y : ℂ)) ξ‖ =
      ∑ ξ ∈ major.erase 0, ‖probAddFT N (fun y => (μ y : ℂ)) ξ‖ +
        ∑ ξ ∈ Finset.univ \ major, ‖probAddFT N (fun y => (μ y : ℂ)) ξ‖ := by
    have hunion : Finset.univ.erase (0 : ZMod N) = major.erase 0 ∪ (Finset.univ \ major) := by
      ext ξ
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff,
                 true_and]
      by_cases hξm : ξ ∈ major
      · simp [hξm]
      · refine ⟨fun _ => Or.inr hξm, fun _ hξ0 => hξm (hξ0 ▸ h0)⟩
    have hdisj : Disjoint (major.erase 0) (Finset.univ \ major) :=
      Finset.disjoint_left.mpr fun ξ h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_erase.mp h1).2
    rw [hunion, Finset.sum_union hdisj]
  have hbase := fourier_inversion_real_lower_bound μ hsum x
  rw [hsplit] at hbase
  linarith

/-! ## 3. Exact Way 1 Additive-Block Convolution & Fourier Product Factorisation -/

/-- Dirac point mass `δ_0` on `ZMod N`. -/
def diracZero (N : ℕ) (x : ZMod N) : ℂ := if x = 0 then 1 else 0

/-- Pushforward of `μ` along multiplication by `s : ZMod N`: `(s_* μ)(x) = ∑_{s·y = x} μ(y)`. -/
def pushMul (N : ℕ) [NeZero N] (s : ZMod N) (μ : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  ∑ y : ZMod N, if s * y = x then μ y else 0

/-- Exact additive convolution `(μ * ν)(x) = ∑_y μ(y) ν(x - y)` on `ZMod N`. -/
def addConv (N : ℕ) [NeZero N] (μ ν : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  ∑ y : ZMod N, μ y * ν (x - y)

/-- Iterated additive convolution of a list of measures on `ZMod N`. -/
def listAddConv (N : ℕ) [NeZero N] : List (ZMod N → ℂ) → (ZMod N → ℂ)
  | [] => diracZero N
  | μ :: rest => addConv N μ (listAddConv N rest)

/-- Iterated additive convolution of a `Fin r`-indexed tuple of measures on `ZMod N`. -/
def finAddConv (N : ℕ) [NeZero N] {r : ℕ} (μ : Fin r → ZMod N → ℂ) : ZMod N → ℂ :=
  listAddConv N (List.ofFn μ)

/-- Canonical Syracuse equal-block shift base `p ^ L * 2^{-Δ₁}` in `ZMod (p ^ (r * L))`. -/
def syracuseShiftBase (p L r Δ₁ : ℕ) : ZMod (p ^ (r * L)) :=
  ((p ^ L : ℕ) : ZMod (p ^ (r * L))) * (invTwoMod p (r * L)) ^ Δ₁

/-- Equal-block-sum `r`-block additive convolution on `ZMod (p ^ (r * L))`. -/
def syracuseBlockConv (p L r Δ₁ : ℕ) [NeZero p] (μ_blk : ZMod (p ^ (r * L)) → ℂ) :
    ZMod (p ^ (r * L)) → ℂ :=
  finAddConv (p ^ (r * L))
    (fun i : Fin r => pushMul (p ^ (r * L)) ((syracuseShiftBase p L r Δ₁) ^ i.val) μ_blk)

/-- Exact compatibility identity: `2^{i · Δ₁} * syracuseShiftBase^i = (p^L)^i` in `ZMod (p^{rL})`. -/
theorem two_pow_mul_syracuseShiftBase_pow {p L r Δ₁ i : ℕ} (hp_odd : p % 2 = 1) :
    (2 : ZMod (p ^ (r * L))) ^ (i * Δ₁) * (syracuseShiftBase p L r Δ₁) ^ i =
      (((p ^ L : ℕ) : ZMod (p ^ (r * L)))) ^ i := by
  unfold syracuseShiftBase
  rw [mul_pow, show (i * Δ₁ : ℕ) = Δ₁ * i by ring, pow_mul (2 : ZMod (p ^ (r * L))) Δ₁ i,
      mul_left_comm, ← mul_pow,
      show (2 : ZMod (p ^ (r * L))) ^ Δ₁ * (invTwoMod p (r * L)) ^ Δ₁ = 1 by
        rw [← mul_pow, two_mul_invTwoMod hp_odd, one_pow],
      one_pow, mul_one]

/-- `probAddFT` of the Dirac point mass at `0` is identically `1`. -/
@[simp] lemma probAddFT_diracZero {N : ℕ} [NeZero N] (ξ : ZMod N) :
    probAddFT N (diracZero N) ξ = 1 := by
  unfold probAddFT diracZero
  rw [Finset.sum_eq_single (0 : ZMod N)]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- Exact pushforward frequency-scaling identity: `widehat(s_* μ)(ξ) = μ̂(s · ξ)`. -/
theorem probAddFT_pushMul {N : ℕ} [NeZero N] (s : ZMod N) (μ : ZMod N → ℂ) (ξ : ZMod N) :
    probAddFT N (pushMul N s μ) ξ = probAddFT N μ (s * ξ) := by
  unfold probAddFT pushMul
  calc ∑ x : ZMod N, (∑ y : ZMod N, if s * y = x then μ y else 0) * addCharNeg N (ξ * x)
      = ∑ x : ZMod N, ∑ y : ZMod N, (if s * y = x then μ y else 0) * addCharNeg N (ξ * x) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
    _ = ∑ y : ZMod N, ∑ x : ZMod N, (if s * y = x then μ y else 0) * addCharNeg N (ξ * x) :=
        Finset.sum_comm
    _ = ∑ y : ZMod N, μ y * addCharNeg N (ξ * (s * y)) :=
        Finset.sum_congr rfl fun y _ => by
          rw [Finset.sum_eq_single (s * y)]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ y : ZMod N, μ y * addCharNeg N ((s * ξ) * y) :=
        Finset.sum_congr rfl fun y _ => by congr 2; ring

/-- Exact binary convolution theorem on `ZMod N`: `widehat(μ * ν)(ξ) = μ̂(ξ) · ν̂(ξ)`. -/
theorem probAddFT_addConv {N : ℕ} [NeZero N] (μ ν : ZMod N → ℂ) (ξ : ZMod N) :
    probAddFT N (addConv N μ ν) ξ = probAddFT N μ ξ * probAddFT N ν ξ := by
  unfold probAddFT addConv
  have h1 : ∑ x : ZMod N, (∑ y : ZMod N, μ y * ν (x - y)) * addCharNeg N (ξ * x) =
      ∑ x : ZMod N, ∑ y : ZMod N, (μ y * addCharNeg N (ξ * y)) *
        (ν (x - y) * addCharNeg N (ξ * (x - y))) :=
    Finset.sum_congr rfl fun x _ => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      have harg : ξ * x = ξ * y + ξ * (x - y) := by ring
      rw [harg, addCharNeg_add]
      ring
  rw [h1, Finset.sum_comm]
  have h2 : ∑ y : ZMod N, ∑ x : ZMod N, (μ y * addCharNeg N (ξ * y)) *
        (ν (x - y) * addCharNeg N (ξ * (x - y))) =
      ∑ y : ZMod N, (μ y * addCharNeg N (ξ * y)) *
        ∑ z : ZMod N, ν z * addCharNeg N (ξ * z) :=
    Finset.sum_congr rfl fun y _ => by
      rw [← Finset.mul_sum]
      exact congrArg ((μ y * addCharNeg N (ξ * y)) * ·)
        (Equiv.sum_comp (Equiv.subRight y) (fun z => ν z * addCharNeg N (ξ * z)))
  rw [h2, ← Finset.sum_mul]

/-- Exact multiplicative Fourier product identity for a list of convolutions on `ZMod N`. -/
theorem probAddFT_listAddConv {N : ℕ} [NeZero N] (L : List (ZMod N → ℂ)) (ξ : ZMod N) :
    probAddFT N (listAddConv N L) ξ = (L.map (fun μ => probAddFT N μ ξ)).prod := by
  induction L with
  | nil => simp [listAddConv]
  | cons μ rest ih =>
      simp only [listAddConv, List.map_cons, List.prod_cons, probAddFT_addConv, ih]

/-- **Exact Way 1 General Shifted Tuple Factorisation:**
For any `r : ℕ`, arbitrary shifts `s : Fin r → ZMod N`, and arbitrary independent block laws
`μ : Fin r → ZMod N → ℂ`,
`widehat(finAddConv (s_i)_* μ_i)(ξ) = ∏_{i : Fin r} μ̂_i(s_i · ξ)`. -/
theorem probAddFT_finAddConv_shifted {N r : ℕ} [NeZero N]
    (s : Fin r → ZMod N) (μ : Fin r → ZMod N → ℂ) (ξ : ZMod N) :
    probAddFT N (finAddConv N (fun i => pushMul N (s i) (μ i))) ξ =
      ∏ i : Fin r, probAddFT N (μ i) (s i * ξ) := by
  unfold finAddConv
  rw [probAddFT_listAddConv, List.map_ofFn, List.prod_ofFn]
  exact Finset.prod_congr rfl fun i _ => probAddFT_pushMul (s i) (μ i) ξ

/-- **Exact Way 1 Equal-Block-Sum Syracuse Specialisation:**
On `ZMod (p ^ (r * L))`, with common block law `μ_blk` and shift base
`s = p ^ L * invTwoMod p (r * L) ^ Δ₁`,
`widehat(syracuseBlockConv p L r Δ₁ μ_blk)(ξ) = ∏_{i < r} μ̂_blk(s^i · ξ)`. -/
theorem probAddFT_syracuse_block_equal_sum {p L r Δ₁ : ℕ} [NeZero p]
    (μ_blk : ZMod (p ^ (r * L)) → ℂ) (ξ : ZMod (p ^ (r * L))) :
    probAddFT (p ^ (r * L)) (syracuseBlockConv p L r Δ₁ μ_blk) ξ =
      ∏ i ∈ Finset.range r,
        probAddFT (p ^ (r * L)) μ_blk ((syracuseShiftBase p L r Δ₁) ^ i * ξ) := by
  unfold syracuseBlockConv
  rw [probAddFT_finAddConv_shifted]
  exact Fin.prod_univ_eq_prod_range
    (fun i => probAddFT (p ^ (r * L)) μ_blk ((syracuseShiftBase p L r Δ₁) ^ i * ξ)) r

/-- **Exact Block-Sum Conditioned Mixture Fourier Identity:**
Conditioning on a finite index set `I` of block-sum tuples `Δ` with weights `w Δ`, shifts
`s Δ i`, and block laws `μ Δ i` preserves exact multiplicative factorisation inside the sum. -/
theorem probAddFT_blockSum_mixture {N r : ℕ} [NeZero N] {ι : Type*} (I : Finset ι)
    (w : ι → ℂ) (s : ι → Fin r → ZMod N) (μ : ι → Fin r → ZMod N → ℂ) (ξ : ZMod N) :
    probAddFT N
        (fun x => ∑ Δ ∈ I, w Δ * finAddConv N (fun i => pushMul N (s Δ i) (μ Δ i)) x) ξ =
      ∑ Δ ∈ I, w Δ * ∏ i : Fin r, probAddFT N (μ Δ i) (s Δ i * ξ) := by
  rw [probAddFT_mixture]
  exact Finset.sum_congr rfl fun Δ _ => by rw [probAddFT_finAddConv_shifted]

/-- Real-valued probability-mass preservation under `pushMul`, `addConv`, and `finAddConv`. -/
lemma pushMul_sum_eq {N : ℕ} [NeZero N] (s : ZMod N) (μ : ZMod N → ℂ) :
    ∑ x : ZMod N, pushMul N s μ x = ∑ y : ZMod N, μ y := by
  simpa [probAddFT_zero] using probAddFT_pushMul s μ 0

lemma addConv_sum_eq {N : ℕ} [NeZero N] (μ ν : ZMod N → ℂ) :
    ∑ x : ZMod N, addConv N μ ν x = (∑ x : ZMod N, μ x) * (∑ y : ZMod N, ν y) := by
  simpa [probAddFT_zero] using probAddFT_addConv μ ν 0

lemma finAddConv_shifted_sum_eq_one {N r : ℕ} [NeZero N]
    (s : Fin r → ZMod N) (μ : Fin r → ZMod N → ℂ)
    (hsum : ∀ i : Fin r, ∑ x : ZMod N, μ i x = 1) :
    ∑ x : ZMod N, finAddConv N (fun i => pushMul N (s i) (μ i)) x = 1 := by
  have h := probAddFT_finAddConv_shifted s μ 0
  simp only [mul_zero, probAddFT_zero, hsum, Finset.prod_const_one] at h
  exact h

/-- Lifting a real block law `μ_L : ZMod (p ^ L) → ℂ` into `ZMod (p ^ (r * L))` on `{0, ..., p^L - 1}`. -/
def liftBlockLaw (p L r : ℕ) (μ_L : ZMod (p ^ L) → ℂ) (x : ZMod (p ^ (r * L))) : ℂ :=
  if x.val < p ^ L then μ_L (x.val : ZMod (p ^ L)) else 0

/-- Opaque-parameter character reduction under modulus scaling `N₂ = d * N₁`. -/
lemma addCharNeg_mul_modulus_eq {d N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hd : 0 < d) (hprod : d * N₁ = N₂) (η : ZMod N₁) (x : ZMod N₂) :
    addCharNeg N₂ (((d * η.val : ℕ) : ZMod N₂) * x) =
      addCharNeg N₁ (η * (x.val : ZMod N₁)) := by
  have hlhs_arg : ((d * η.val : ℕ) : ZMod N₂) * x = ((d * (η.val * x.val) : ℕ) : ZMod N₂) := by
    have hx : x = (x.val : ZMod N₂) := (ZMod.natCast_zmod_val x).symm
    conv_lhs => rw [hx]
    rw [← Nat.cast_mul, mul_assoc]
  have hrhs_arg : η * (x.val : ZMod N₁) = ((η.val * x.val : ℕ) : ZMod N₁) := by
    have hη : η = (η.val : ZMod N₁) := (ZMod.natCast_zmod_val η).symm
    conv_lhs => rw [hη]
    rw [← Nat.cast_mul]
  rw [hlhs_arg, addCharNeg_natCast_eq, hrhs_arg, addCharNeg_natCast_eq]
  have hdiv : ((d * (η.val * x.val) : ℕ) : ℂ) / (N₂ : ℂ) =
      ((η.val * x.val : ℕ) : ℂ) / (N₁ : ℂ) := by
    have hN2 : (N₂ : ℂ) = (d : ℂ) * (N₁ : ℂ) := by rw [← hprod, Nat.cast_mul]
    rw [hN2, Nat.cast_mul]
    exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hd.ne')
  rw [hdiv]

/-- Exact Fourier lift identity when frequency `ξ` is divisible by `p ^ ((r - 1) * L)`:
`probAddFT (p^(r*L)) (liftBlockLaw p L r μ_L) (p^((r-1)*L) * η) = probAddFT (p^L) μ_L η`. -/
theorem probAddFT_liftBlockLaw_div_eq {p L r : ℕ} [NeZero p] (hr : 1 ≤ r)
    (μ_L : ZMod (p ^ L) → ℂ) (η : ZMod (p ^ L)) :
    probAddFT (p ^ (r * L)) (liftBlockLaw p L r μ_L)
        (((p ^ ((r - 1) * L) * η.val : ℕ) : ZMod (p ^ (r * L)))) =
      probAddFT (p ^ L) μ_L η := by
  have hd_pos : 0 < p ^ ((r - 1) * L) := pow_pos (NeZero.pos p) _
  have hpow : p ^ ((r - 1) * L) * p ^ L = p ^ (r * L) := by
    rw [← pow_add, show (r - 1) * L + L = r * L by
      calc (r - 1) * L + L = (r - 1 + 1) * L := by ring
        _ = r * L := by rw [Nat.sub_add_cancel hr]]
  have hle : p ^ L ≤ p ^ (r * L) := Nat.pow_le_pow_right (NeZero.pos p) (Nat.le_mul_of_pos_left L hr)
  have hfilt : ∑ x : ZMod (p ^ (r * L)), liftBlockLaw p L r μ_L x *
        addCharNeg (p ^ (r * L)) (((p ^ ((r - 1) * L) * η.val : ℕ) : ZMod (p ^ (r * L))) * x) =
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (p ^ (r * L)) => x.val < p ^ L),
        μ_L (x.val : ZMod (p ^ L)) *
        addCharNeg (p ^ (r * L)) (((p ^ ((r - 1) * L) * η.val : ℕ) : ZMod (p ^ (r * L))) * x) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by unfold liftBlockLaw; split_ifs <;> simp
  unfold probAddFT
  rw [hfilt]
  refine Finset.sum_nbij' (fun x : ZMod (p ^ (r * L)) => (x.val : ZMod (p ^ L)))
    (fun u : ZMod (p ^ L) => (u.val : ZMod (p ^ (r * L))))
    (fun _ _ => Finset.mem_univ _)
    (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hu_lt : u.val < p ^ (r * L) := lt_of_lt_of_le (ZMod.val_lt u) hle
      rw [ZMod.val_natCast_of_lt hu_lt]; exact ZMod.val_lt u⟩)
    (fun x hx => by
      have hlt : x.val < p ^ L := (Finset.mem_filter.mp hx).2
      rw [ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val])
    (fun u _ => by
      have hu_lt : u.val < p ^ (r * L) := lt_of_lt_of_le (ZMod.val_lt u) hle
      rw [ZMod.val_natCast_of_lt hu_lt, ZMod.natCast_zmod_val])
    (fun x _ => congrArg (μ_L (x.val : ZMod (p ^ L)) * ·)
      (addCharNeg_mul_modulus_eq hd_pos hpow η x))

end

end CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Base

-- APAF Bioinformatics | KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Base.lean | Approved | 2026-12-26
