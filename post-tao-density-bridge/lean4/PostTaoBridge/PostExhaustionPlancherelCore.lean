/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.DyadicShellNaturalDensity
import PostTaoBridge.TaoSyracuseRenewalCore
import PostTaoBridge.TwoThreeAdicResonanceDecoupling
import PostTaoBridge.SmoothBiRadixCrtTailPinch
import PostTaoBridge.ThreeAdicClimbingCantorPinch

/-!
# Track 5B Core: Plancherel `L²` Decomposition & Bilinear Fourier Contractivity
-/

namespace PostTaoBridge.PostExhaustionCarryTransferMixing

open scoped BigOperators Classical
open Real Complex
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.DirichletOrbitMultiPrimeProbe
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.ShortIntervalBranchReturnSieve
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SmoothBiRadixCrtTailPinch
open PostTaoBridge.ThreeAdicClimbingCantorPinch

/-! ## 2. Plancherel Identity, Active `L²` Decomposition & Zig-Zag Upgrade -/

/-- `L²` inner product on `ZMod (3^N) → ℝ`. -/
noncomputable def inner3 (N : ℕ) (g f : ZMod (3 ^ N) → ℝ) : ℝ :=
  ∑ x : ZMod (3 ^ N), g x * f x

/-- Squared `L²` norm on `ZMod (3^N) → ℝ`. -/
noncomputable def l2NormSq3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) : ℝ :=
  ∑ x : ZMod (3 ^ N), (f x) ^ 2

/-- Mean-zero (`0^⊥`) subspace predicate on `ZMod (3^N) → ℝ`. -/
def IsMeanZero3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) : Prop :=
  ∑ x : ZMod (3 ^ N), f x = 0

/-- Deterministic `t`-step Syracuse `3`-adic residue distribution for weighted ensemble `(Ω, w)`. -/
noncomputable def detSyrDist (t N : ℕ) (Ω : Finset ℕ) (w : ℕ → ℝ) (y : ZMod (3 ^ N)) : ℝ :=
  ∑ x ∈ Ω, if ((Nat.iterate syrOddStep t x : ℕ) : ZMod (3 ^ N)) = y then w x else 0

private lemma zmodChar3_eq_zmodCharQ (N : ℕ) (ξ x : ZMod (3 ^ N)) :
    zmodChar3 N ξ x = zmodCharQ (3 ^ N) ξ x := rfl

private lemma zmodChar3_conj (N : ℕ) (ξ x : ZMod (3 ^ N)) :
    starRingEnd ℂ (zmodChar3 N ξ x) = zmodChar3 N ξ (-x) := by
  have hnorm : ‖zmodChar3 N ξ x‖ = 1 := by
    unfold zmodChar3
    rw [show 2 * Real.pi * Complex.I * ((ξ.val * x.val : ℕ) : ℂ) / ((3 ^ N : ℕ) : ℂ) =
      (((2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hmul_conj : zmodChar3 N ξ x * starRingEnd ℂ (zmodChar3 N ξ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hmul_neg : zmodChar3 N ξ x * zmodChar3 N ξ (-x) = 1 := by
    rw [← zmodChar3_add_right N ξ x (-x), add_neg_cancel]
    unfold zmodChar3; simp
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hmul_conj.trans hmul_neg.symm)

private lemma zmodChar3_sum_orthog (N : ℕ) (d : ZMod (3 ^ N)) :
    ∑ ξ : ZMod (3 ^ N), zmodChar3 N ξ d = if d = 0 then ((3 ^ N : ℕ) : ℂ) else 0 := by
  have hM : 1 ≤ 3 ^ N := Nat.one_le_pow N 3 (by decide)
  have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  by_cases hd : d = 0
  · subst hd
    simp only [zmodChar3, ZMod.val_zero, mul_zero, Nat.cast_zero, zero_div, Complex.exp_zero,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte]
  · simp only [hd, ↓reduceIte]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d.val : ℂ) / ((3 ^ N : ℕ) : ℂ))
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hM_ne : ((3 ^ N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 3 ^ N ≠ 0)
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hk_eq : (d.val : ℂ) = (k : ℂ) * ((3 ^ N : ℕ) : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc (2 * Real.pi * Complex.I) * (d.val : ℂ)
            = (2 * Real.pi * Complex.I * (d.val : ℂ) / ((3 ^ N : ℕ) : ℂ)) * ((3 ^ N : ℕ) : ℂ) := by
                field_simp [hM_ne]
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) * ((3 ^ N : ℕ) : ℂ) := congrArg (· * ((3 ^ N : ℕ) : ℂ)) hk
          _ = (2 * Real.pi * Complex.I) * ((k : ℂ) * ((3 ^ N : ℕ) : ℂ)) := by ring
      have hkZ : (d.val : ℤ) = k * (3 ^ N : ℤ) := by exact_mod_cast hk_eq
      have hd_pos : 0 < d.val := by
        by_contra h0
        exact hd ((ZMod.val_eq_zero d).mp (by omega))
      have hd_lt : d.val < 3 ^ N := ZMod.val_lt d
      have hpow1 : (3 ^ N : ℤ) ≤ k * (3 ^ N : ℤ) := by
        have hpos1 : (0 : ℤ) < k * (3 ^ N : ℤ) := by
          rw [← hkZ]
          exact_mod_cast hd_pos
        have h3N_pos : (0 : ℤ) < (3 ^ N : ℤ) := by positivity
        have hk_pos : (1 : ℤ) ≤ k := pos_of_mul_pos_left hpos1 h3N_pos.le
        simpa using mul_le_mul_of_nonneg_right hk_pos h3N_pos.le
      have hlt1 : k * (3 ^ N : ℤ) < (3 ^ N : ℤ) := by
        rw [← hkZ]
        exact_mod_cast hd_lt
      linarith
    have hsum_eq : ∑ ξ : ZMod (3 ^ N), zmodChar3 N ξ d = ∑ k ∈ Finset.range (3 ^ N), ζ ^ k := by
      let f : Fin (3 ^ N) → ZMod (3 ^ N) := fun k => (k.1 : ZMod (3 ^ N))
      have hbij : Function.Bijective f := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun k₁ k₂ heq => ?_, by simp [ZMod.card]⟩
        have hz := congrArg ZMod.val heq
        dsimp only [f] at hz
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt k₁.isLt,
          Nat.mod_eq_of_lt k₂.isLt] at hz
        exact Fin.ext hz
      let e : Fin (3 ^ N) ≃ ZMod (3 ^ N) := Equiv.ofBijective f hbij
      rw [← Fintype.sum_equiv e (fun k => ζ ^ k.1) (fun ξ => zmodChar3 N ξ d) ?_]
      · exact Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) (3 ^ N)
      · intro k
        have hek : e k = (k.1 : ZMod (3 ^ N)) := rfl
        rw [hek]
        dsimp only [zmodChar3, ζ]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
    rw [hsum_eq, geom_sum_eq hζ_ne1]
    have hζQ : ζ ^ (3 ^ N) = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hM_ne : ((3 ^ N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 3 ^ N ≠ 0)
      have heq : ((3 ^ N : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (d.val : ℂ) / ((3 ^ N : ℕ) : ℂ)) =
          (d.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hM_ne]
      rw [heq, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [hζQ, sub_self, zero_div]

private lemma plancherel_zmod3_inner (N : ℕ) (g f : ZMod (3 ^ N) → ℝ) :
    ((3 ^ N : ℕ) : ℂ) * ((inner3 N g f : ℝ) : ℂ) =
      ∑ ξ : ZMod (3 ^ N), starRingEnd ℂ (fourierCoeff3 N g ξ) * fourierCoeff3 N f ξ := by
  have hprod : ∀ ξ : ZMod (3 ^ N),
      starRingEnd ℂ (fourierCoeff3 N g ξ) * fourierCoeff3 N f ξ =
        ∑ x : ZMod (3 ^ N), ∑ y : ZMod (3 ^ N), (g x : ℂ) * (f y : ℂ) * zmodChar3 N ξ (y - x) := by
    intro ξ
    unfold fourierCoeff3
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, Complex.conj_ofReal, zmodChar3_conj N]
    have hmul_char : zmodChar3 N ξ (-x) * zmodChar3 N ξ y = zmodChar3 N ξ (y - x) := by
      rw [← zmodChar3_add_right N ξ (-x) y, add_comm, sub_eq_add_neg]
    rw [← hmul_char]
    ring
  simp_rw [hprod]
  rw [Finset.sum_comm]
  have hcomm : (∑ x : ZMod (3 ^ N), ∑ ξ : ZMod (3 ^ N), ∑ y : ZMod (3 ^ N),
      (g x : ℂ) * (f y : ℂ) * zmodChar3 N ξ (y - x)) =
      ∑ x : ZMod (3 ^ N), ∑ y : ZMod (3 ^ N), ∑ ξ : ZMod (3 ^ N),
      (g x : ℂ) * (f y : ℂ) * zmodChar3 N ξ (y - x) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hcomm]
  have hinner : ∀ x : ZMod (3 ^ N),
      (∑ y : ZMod (3 ^ N), ∑ ξ : ZMod (3 ^ N), (g x : ℂ) * (f y : ℂ) * zmodChar3 N ξ (y - x)) =
        ((3 ^ N : ℕ) : ℂ) * ((g x : ℂ) * (f x : ℂ)) := by
    intro x
    have hy : ∀ y : ZMod (3 ^ N),
        (∑ ξ : ZMod (3 ^ N), (g x : ℂ) * (f y : ℂ) * zmodChar3 N ξ (y - x)) =
          if y = x then ((3 ^ N : ℕ) : ℂ) * ((g x : ℂ) * (f x : ℂ)) else 0 := by
      intro y
      rw [← Finset.mul_sum, zmodChar3_sum_orthog N (y - x)]
      by_cases hyx : y = x
      · subst hyx; simp; ring
      · have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
        simp [hyx, hne]
    simp_rw [hy]
    simp
  simp_rw [hinner, ← Finset.mul_sum]
  unfold inner3
  push_cast
  rfl

lemma fourierCoeff3_sub (N : ℕ) (p q : ZMod (3 ^ N) → ℝ) (ξ : ZMod (3 ^ N)) :
    fourierCoeff3 N (fun x => p x - q x) ξ = fourierCoeff3 N p ξ - fourierCoeff3 N q ξ := by
  unfold fourierCoeff3
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

private lemma fourierCoeff3_zero_eq_sum (N : ℕ) (f : ZMod (3 ^ N) → ℝ) :
    fourierCoeff3 N f 0 = ((∑ x : ZMod (3 ^ N), f x : ℝ) : ℂ) := by
  unfold fourierCoeff3
  simp only [zmodChar3_zero_left, mul_one, Complex.ofReal_sum]

lemma plancherel_mean_zero_inner (N : ℕ) (g f : ZMod (3 ^ N) → ℝ)
    (hf : IsMeanZero3 N f) :
    inner3 N g f = (1 / (3 : ℝ) ^ N) *
      ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ N))).erase 0,
        (starRingEnd ℂ (fourierCoeff3 N g ξ) * fourierCoeff3 N f ξ).re := by
  have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  have hpl := plancherel_zmod3_inner N g f
  have hf0 : fourierCoeff3 N f 0 = 0 := by
    rw [fourierCoeff3_zero_eq_sum, hf, Complex.ofReal_zero]
  have hsplit : ∑ ξ : ZMod (3 ^ N), starRingEnd ℂ (fourierCoeff3 N g ξ) * fourierCoeff3 N f ξ =
      ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ N))).erase 0,
        starRingEnd ℂ (fourierCoeff3 N g ξ) * fourierCoeff3 N f ξ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (3 ^ N))), hf0, mul_zero, zero_add]
  rw [hsplit] at hpl
  have hre := congrArg Complex.re hpl
  have hlhs_re : (((3 ^ N : ℕ) : ℂ) * ((inner3 N g f : ℝ) : ℂ)).re =
      (3 : ℝ) ^ N * inner3 N g f := by
    have hc : (((3 ^ N : ℕ) : ℂ) * ((inner3 N g f : ℝ) : ℂ)) =
        ((((3 : ℝ) ^ N * inner3 N g f : ℝ) : ℂ)) := by
      push_cast
      rfl
    rw [hc, Complex.ofReal_re]
  rw [hlhs_re, Complex.re_sum] at hre
  have h3N : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
  rw [← hre]
  field_simp [h3N.ne']

lemma parseval_l2_mean_zero (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (hf : IsMeanZero3 N f) :
    l2NormSq3 N f = (1 / (3 : ℝ) ^ N) *
      ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ N))).erase 0, ‖fourierCoeff3 N f ξ‖ ^ 2 := by
  have hpl := plancherel_mean_zero_inner N f f hf
  have hnorm : ∀ ξ : ZMod (3 ^ N),
      (starRingEnd ℂ (fourierCoeff3 N f ξ) * fourierCoeff3 N f ξ).re =
        ‖fourierCoeff3 N f ξ‖ ^ 2 := by
    intro ξ
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hinner : inner3 N f f = l2NormSq3 N f := by
    unfold inner3 l2NormSq3
    refine Finset.sum_congr rfl fun x _ => (sq (f x)).symm
  rw [hinner] at hpl
  rw [hpl]
  congr 1
  exact Finset.sum_congr rfl fun ξ _ => hnorm ξ

lemma l2NormSq3_sub_stationary_eq_resonance (N : ℕ) (p : ZMod (3 ^ N) → ℝ) :
    l2NormSq3 N (fun x => p x - stationarySyracuseMeasure N x) = resonanceDiscrepancyL2 N p := rfl

private lemma syrOddStep_iter_eq_cantorTupleState (t x N : ℕ)
    (hx : 1 ≤ x) (hodd : x % 2 = 1) (hNt : N ≤ t) :
    ((Nat.iterate syrOddStep t x : ℕ) : ZMod (3 ^ N)) =
      cantorTupleState N (syrHalvingTuple t x) := by
  have hlock := syracuse_halving_tuple_locks_three_adic_state t x N hx hodd hNt
  exact hlock.2.2.2

private lemma syrOddStep_eq_of_step {x k y : ℕ} (hx : 1 ≤ x) (hodd : y % 2 = 1)
    (hmul : 2 ^ k * y = 3 * x + 1) : syrOddStep x = y := by
  have hv : v2 (3 * x + 1) = k := by
    rw [← hmul]
    exact v2_pow_two_mul_odd k y hodd
  have hdiv : (3 * x + 1) / 2 ^ v2 (3 * x + 1) = y := by
    rw [hv, ← hmul, Nat.mul_div_cancel_left _ (by positivity)]
  unfold syrOddStep
  simp only [show x ≠ 0 by omega, ↓reduceIte, hdiv]

private def orb31List : List ℕ := [31, 47, 71, 107, 161, 121, 91, 137, 103, 155]

private theorem orb31_inj_cert :
    ((List.range 10).all fun a => (List.range 10).all fun b =>
      decide (a = b ∨ orb31List[a]?.getD 0 ≠ orb31List[b]?.getD 0)) = true := by
  decide

lemma nonmonotone_zigzag_31_cert :
    let y : ℕ → ℕ := fun r => Nat.iterate syrOddStep r 31;
    31 % 2 = 1 ∧ 1 ≤ 31 ∧
      y 0 = 31 ∧ y 4 = 161 ∧ y 5 = 121 ∧ y 6 = 91 ∧ y 10 = 233 ∧
      y 5 < y 4 ∧
      Set.InjOn y (Finset.range 10) ∧
      31 * (∏ r ∈ Finset.range 10, (3 * y r + 1)) <
        3 ^ 10 * 233 * (∏ r ∈ Finset.range 10, y r) ∧
      (233 : ZMod (3 ^ 10)) ∈ strictClimbingCantorSet 10 := by
  have hs1 : syrOddStep 31 = 47 := syrOddStep_eq_of_step (k := 1) (by decide) (by decide) (by decide)
  have hs2 : syrOddStep 47 = 71 := syrOddStep_eq_of_step (k := 1) (by decide) (by decide) (by decide)
  have hs3 : syrOddStep 71 = 107 := syrOddStep_eq_of_step (k := 1) (by decide) (by decide) (by decide)
  have hs4 : syrOddStep 107 = 161 := syrOddStep_eq_of_step (k := 1) (by decide) (by decide) (by decide)
  have hs5 : syrOddStep 161 = 121 := syrOddStep_eq_of_step (k := 2) (by decide) (by decide) (by decide)
  have hs6 : syrOddStep 121 = 91 := syrOddStep_eq_of_step (k := 2) (by decide) (by decide) (by decide)
  have hs7 : syrOddStep 91 = 137 := syrOddStep_eq_of_step (k := 1) (by decide) (by decide) (by decide)
  have hs8 : syrOddStep 137 = 103 := syrOddStep_eq_of_step (k := 2) (by decide) (by decide) (by decide)
  have hs9 : syrOddStep 103 = 155 := syrOddStep_eq_of_step (k := 1) (by decide) (by decide) (by decide)
  have hs10 : syrOddStep 155 = 233 := syrOddStep_eq_of_step (k := 1) (by decide) (by decide) (by decide)
  have h0 : Nat.iterate syrOddStep 0 31 = 31 := rfl
  have h1 : Nat.iterate syrOddStep 1 31 = 47 := hs1
  have h2 : Nat.iterate syrOddStep 2 31 = 71 := by rw [Function.iterate_succ_apply', h1, hs2]
  have h3 : Nat.iterate syrOddStep 3 31 = 107 := by rw [Function.iterate_succ_apply', h2, hs3]
  have h4 : Nat.iterate syrOddStep 4 31 = 161 := by rw [Function.iterate_succ_apply', h3, hs4]
  have h5 : Nat.iterate syrOddStep 5 31 = 121 := by rw [Function.iterate_succ_apply', h4, hs5]
  have h6 : Nat.iterate syrOddStep 6 31 = 91 := by rw [Function.iterate_succ_apply', h5, hs6]
  have h7 : Nat.iterate syrOddStep 7 31 = 137 := by rw [Function.iterate_succ_apply', h6, hs7]
  have h8 : Nat.iterate syrOddStep 8 31 = 103 := by rw [Function.iterate_succ_apply', h7, hs8]
  have h9 : Nat.iterate syrOddStep 9 31 = 155 := by rw [Function.iterate_succ_apply', h8, hs9]
  have h10 : Nat.iterate syrOddStep 10 31 = 233 := by rw [Function.iterate_succ_apply', h9, hs10]
  have heq : ∀ r ∈ Finset.range 10,
      Nat.iterate syrOddStep r 31 = orb31List[r]?.getD 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 by
      omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
  have hinj : Set.InjOn (fun r => Nat.iterate syrOddStep r 31) (Finset.range 10) := by
    intro a ha b hb hab
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp orb31_inj_cert a (List.mem_range.mpr ha))
      b (List.mem_range.mpr hb)
    simp only [decide_eq_true_eq] at hchk
    rcases hchk with rfl | hne
    · rfl
    · exfalso
      apply hne
      rw [← heq a (Finset.mem_range.mpr ha), ← heq b (Finset.mem_range.mpr hb)]
      exact hab
  have hspread :
      31 * (∏ r ∈ Finset.range 10, (3 * Nat.iterate syrOddStep r 31 + 1)) <
        3 ^ 10 * 233 * (∏ r ∈ Finset.range 10, Nat.iterate syrOddStep r 31) := by
    have hp1 : (∏ r ∈ Finset.range 10, (3 * Nat.iterate syrOddStep r 31 + 1)) =
        (3 * 31 + 1) * (3 * 47 + 1) * (3 * 71 + 1) * (3 * 107 + 1) * (3 * 161 + 1) *
          (3 * 121 + 1) * (3 * 91 + 1) * (3 * 137 + 1) * (3 * 103 + 1) * (3 * 155 + 1) := by
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
        h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    have hp2 : (∏ r ∈ Finset.range 10, Nat.iterate syrOddStep r 31) =
        31 * 47 * 71 * 107 * 161 * 121 * 91 * 137 * 103 * 155 := by
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
        h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rw [hp1, hp2]
    norm_num
  have hmem := (cycle_min_to_max_segment_strict_cantor_membership.2 10 31 233 (by decide)
    (by decide) (by decide) h10 hspread).2.2
  have hdrop : Nat.iterate syrOddStep 5 31 < Nat.iterate syrOddStep 4 31 := by
    rw [h5, h4]; decide
  exact ⟨by decide, by decide, h0, h4, h5, h6, h10, hdrop, hinj, hspread, hmem⟩

/-- **Declaration 2 (`post_exhaustion_active_l2_variance_decomposition`):**
1. Exact Plancherel `L²` decomposition of `resonanceDiscrepancyL2 N p` over off-DC Fourier modes
   `ξ ≠ 0` in `ZMod (3^N)`;
2. Active-orbit `3`-adic variance & Fourier decomposition at any depth `t ≥ N` (including
   post-exhaustion `t > k/2`): `fourierCoeff3 N (detSyrDist t N Ω w) ξ` locks to
   `cantorTupleState N (syrHalvingTuple t x)`, `resonanceDiscrepancyL2` splits via
   `stoppedCoupledDist N Ω w t` with exact agreement on active orbits (`1 < x_t`) and `ℓ₁`
   deviation bounded by twice the absorbed mass `∑_{x ∈ Ω, x_t = 1} w x`;
3. Non-monotone distinct-state zig-zag upgrade of `Campaign4ThreeGateSoundnessHyp`:
   retires the step-by-step monotonicity hypothesis `∀ r < N_star, y r < y (r + 1)` in favour of
   any arbitrary zig-zag segment satisfying the product-spread condition (and gives the explicit
   sufficient lower-envelope condition `(3 * x_min + 1)^N_star * x_min < x_max * (3 * x_min)^N_star`,
   plus the concrete `x_min = 31 → x_max = 233` non-monotone distinct-state witness). -/
theorem post_exhaustion_active_l2_variance_decomposition :
    (∀ (N : ℕ) (p : ZMod (3 ^ N) → ℝ), ∑ x, p x = 1 →
      resonanceDiscrepancyL2 N p = (1 / (3 : ℝ) ^ N) *
        ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ N))).erase 0,
          ‖fourierCoeff3 N p ξ - fourierCoeff3 N (stationarySyracuseMeasure N) ξ‖ ^ 2) ∧
    (∀ (t N : ℕ) (_hN : 1 ≤ N) (_hNt : N ≤ t) (Ω : Finset ℕ)
      (_hΩ : ∀ x ∈ Ω, 1 ≤ x ∧ x % 2 = 1)
      (w : ℕ → ℝ) (_hw_nn : ∀ x ∈ Ω, 0 ≤ w x) (_hw_sum : ∑ x ∈ Ω, w x = 1),
      (∀ ξ : ZMod (3 ^ N),
        fourierCoeff3 N (detSyrDist t N Ω w) ξ =
          ∑ x ∈ Ω, (w x : ℂ) * zmodChar3 N ξ (cantorTupleState N (syrHalvingTuple t x))) ∧
      resonanceDiscrepancyL2 N (detSyrDist t N Ω w) ≤
        2 * resonanceDiscrepancyL2 N (stoppedCoupledDist N Ω w t) +
          2 * l2NormSq3 N (fun y => detSyrDist t N Ω w y - stoppedCoupledDist N Ω w t y) ∧
      ((∀ x ∈ Ω, 1 < Nat.iterate syrOddStep t x) →
        detSyrDist t N Ω w = stoppedCoupledDist N Ω w t ∧
        resonanceDiscrepancyL2 N (detSyrDist t N Ω w) =
          resonanceDiscrepancyL2 N (stoppedCoupledDist N Ω w t)) ∧
      (∑ y : ZMod (3 ^ N), |detSyrDist t N Ω w y - stoppedCoupledDist N Ω w t y| ≤
        2 * ∑ x ∈ Ω, if Nat.iterate syrOddStep t x = 1 then w x else 0)) ∧
    (∀ H : Campaign4ThreeGateSoundnessHyp,
      (∀ (N_star x_min x_max : ℕ), max 1 H.cantorMinFloor_N0 ≤ N_star →
        x_min % 2 = 1 → 1 ≤ x_min →
        Nat.iterate syrOddStep N_star x_min = x_max →
        x_min * (∏ r ∈ Finset.range N_star, (3 * Nat.iterate syrOddStep r x_min + 1)) <
          3 ^ N_star * x_max * (∏ r ∈ Finset.range N_star, Nat.iterate syrOddStep r x_min) →
        x_max < 3 ^ N_star →
        (x_max : ZMod (3 ^ N_star)) ∈ strictClimbingCantorSet N_star ∧
        ¬ ((x_max : ℝ) < H.cantorMinFloor_c * (3 : ℝ) ^ (H.cantorMinFloor_delta * (N_star : ℝ)))) ∧
      (∀ (N_star x_min x_max : ℕ), max 1 H.cantorMinFloor_N0 ≤ N_star →
        x_min % 2 = 1 → 1 ≤ x_min →
        Nat.iterate syrOddStep N_star x_min = x_max →
        (∀ r < N_star, x_min ≤ Nat.iterate syrOddStep r x_min) →
        (3 * x_min + 1) ^ N_star * x_min < x_max * (3 * x_min) ^ N_star →
        x_max < 3 ^ N_star →
        (x_max : ZMod (3 ^ N_star)) ∈ strictClimbingCantorSet N_star ∧
        ¬ ((x_max : ℝ) < H.cantorMinFloor_c * (3 : ℝ) ^ (H.cantorMinFloor_delta * (N_star : ℝ))))) ∧
    (let y : ℕ → ℕ := fun r => Nat.iterate syrOddStep r 31;
      y 5 < y 4 ∧ Set.InjOn y (Finset.range 10) ∧
        31 * (∏ r ∈ Finset.range 10, (3 * y r + 1)) <
          3 ^ 10 * 233 * (∏ r ∈ Finset.range 10, y r) ∧
        (233 : ZMod (3 ^ 10)) ∈ strictClimbingCantorSet 10) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N p hp
    have hpi := (stationarySyracuseMeasure_prob N).2
    have hmz : IsMeanZero3 N (fun x => p x - stationarySyracuseMeasure N x) := by
      unfold IsMeanZero3
      rw [Finset.sum_sub_distrib, hp, hpi, sub_self]
    rw [← l2NormSq3_sub_stationary_eq_resonance, parseval_l2_mean_zero N _ hmz]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [fourierCoeff3_sub]
  · intro t N hN hNt Ω hΩ w hw_nn hw_sum
    have hΩ1 : ∀ x ∈ Ω, 1 ≤ x := fun x hx => (hΩ x hx).1
    have hcoup := stopped_syracuse_carry_regeneration_coupling N hN Ω hΩ1 w hw_nn hw_sum
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ξ
      unfold fourierCoeff3 detSyrDist
      have hterm : ∀ y : ZMod (3 ^ N),
          ((∑ x ∈ Ω, if ((Nat.iterate syrOddStep t x : ℕ) : ZMod (3 ^ N)) = y then w x else 0 : ℝ) : ℂ) *
            zmodChar3 N ξ y =
          ∑ x ∈ Ω, if ((Nat.iterate syrOddStep t x : ℕ) : ZMod (3 ^ N)) = y then
            (w x : ℂ) * zmodChar3 N ξ y else 0 := by
        intro y
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hstate := syrOddStep_iter_eq_cantorTupleState t x N (hΩ x hx).1 (hΩ x hx).2 hNt
      rw [hstate]
      simp [eq_comm]
    · unfold resonanceDiscrepancyL2 l2NormSq3
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      set a := detSyrDist t N Ω w y - stoppedCoupledDist N Ω w t y
      set b := stoppedCoupledDist N Ω w t y - stationarySyracuseMeasure N y
      have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg _
      have heq : detSyrDist t N Ω w y - stationarySyracuseMeasure N y = a + b := by ring
      rw [heq]
      linarith
    · intro hact
      have hdet_eq : detSyrDist t N Ω w = stoppedCoupledDist N Ω w t := by
        funext y
        rw [hcoup.2.2.1 t hact y]
        rfl
      exact ⟨hdet_eq, by rw [hdet_eq]⟩
    · have hsum_det : ∑ y : ZMod (3 ^ N), detSyrDist t N Ω w y = 1 := by
        unfold detSyrDist
        rw [Finset.sum_comm]
        calc ∑ x ∈ Ω, ∑ y : ZMod (3 ^ N),
              (if ((Nat.iterate syrOddStep t x : ℕ) : ZMod (3 ^ N)) = y then w x else 0)
            = ∑ x ∈ Ω, w x := Finset.sum_congr rfl fun x _ => by simp [eq_comm]
          _ = 1 := hw_sum
      have hact_le : ∀ y : ZMod (3 ^ N),
          (∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep t x ∧
              ((Nat.iterate syrOddStep t x : ℕ) : ZMod (3 ^ N)) = y then w x else 0) ≤
            detSyrDist t N Ω w y := by
        intro y
        unfold detSyrDist
        refine Finset.sum_le_sum fun x hx => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.2 h2
        · exact hw_nn x hx
        · exact le_rfl
      have hact_le' : ∀ y : ZMod (3 ^ N),
          (∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep t x ∧
              ((Nat.iterate syrOddStep t x : ℕ) : ZMod (3 ^ N)) = y then w x else 0) ≤
            stoppedCoupledDist N Ω w t y := by
        intro y
        unfold stoppedCoupledDist
        have hnn_abs : 0 ≤ stoppedAbsorbedMass N Ω w t y := by
          have := hcoup.1 t y
          have h0 : 0 ≤ ∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep t x ∧
              ((Nat.iterate syrOddStep t x : ℕ) : ZMod (3 ^ N)) = y then w x else 0 :=
            Finset.sum_nonneg fun x hx => by split_ifs <;> [exact hw_nn x hx; exact le_rfl]
          by_contra hlt
          push Not at hlt
          have := stoppedCoupledDist
          -- direct nonnegativity from definition
          have h1 : ∀ s y, 0 ≤ stoppedAbsorbedMass N Ω w s y := by
            intro s
            induction s with
            | zero =>
              intro z; unfold stoppedAbsorbedMass
              exact Finset.sum_nonneg fun x hx => by split_ifs <;> [exact hw_nn x hx; exact le_rfl; exact le_rfl]
            | succ s ih =>
              intro z
              have hstep : stoppedAbsorbedMass N Ω w (s + 1) z =
                  syracuseRenewalOp N (stoppedAbsorbedMass N Ω w s) z +
                  ∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep s x ∧ Nat.iterate syrOddStep (s + 1) x = 1
                    then (if (1 : ZMod (3 ^ N)) = z then w x else 0) else 0 := rfl
              rw [hstep]
              exact add_nonneg (syracuseRenewalOp_nonneg N _ ih z)
                (Finset.sum_nonneg fun x hx => by split_ifs <;> [exact hw_nn x hx; exact le_rfl; exact le_rfl])
          exact absurd (h1 t y) (not_le_of_gt hlt)
        linarith
      let q : ZMod (3 ^ N) → ℝ := fun y =>
        ∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep t x ∧
          ((Nat.iterate syrOddStep t x : ℕ) : ZMod (3 ^ N)) = y then w x else 0
      have hq_sum : ∑ y : ZMod (3 ^ N), q y =
          ∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep t x then w x else 0 := by
        unfold q
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx1 : 1 < Nat.iterate syrOddStep t x
        · simp [hx1, eq_comm]
        · simp [hx1]
      have hpt : ∀ y : ZMod (3 ^ N),
          |detSyrDist t N Ω w y - stoppedCoupledDist N Ω w t y| ≤
            (detSyrDist t N Ω w y - q y) + (stoppedCoupledDist N Ω w t y - q y) := by
        intro y
        have h1 := hact_le y
        have h2 := hact_le' y
        rw [abs_le]
        constructor <;> linarith
      have htot_sum : (∑ x ∈ Ω, if 1 < Nat.iterate syrOddStep t x then w x else 0) +
          (∑ x ∈ Ω, if Nat.iterate syrOddStep t x = 1 then w x else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ x ∈ Ω, ((if 1 < Nat.iterate syrOddStep t x then w x else 0) +
                if Nat.iterate syrOddStep t x = 1 then w x else 0)
            = ∑ x ∈ Ω, w x := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hpos : 1 ≤ Nat.iterate syrOddStep t x := by
                have hpos_all : ∀ s : ℕ, 1 ≤ Nat.iterate syrOddStep s x := by
                  intro s
                  induction s with
                  | zero => exact hΩ1 x hx
                  | succ s ih => rw [Function.iterate_succ_apply']; exact syrOddStep_pos ih
                exact hpos_all t
              by_cases h1 : Nat.iterate syrOddStep t x = 1
              · simp [h1]
              · have hgt : 1 < Nat.iterate syrOddStep t x := by omega
                simp [h1, hgt]
          _ = 1 := hw_sum
      calc ∑ y : ZMod (3 ^ N), |detSyrDist t N Ω w y - stoppedCoupledDist N Ω w t y|
          ≤ ∑ y : ZMod (3 ^ N), ((detSyrDist t N Ω w y - q y) + (stoppedCoupledDist N Ω w t y - q y)) :=
            Finset.sum_le_sum fun y _ => hpt y
        _ = (∑ y, detSyrDist t N Ω w y - ∑ y, q y) +
              (∑ y, stoppedCoupledDist N Ω w t y - ∑ y, q y) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = 2 * ∑ x ∈ Ω, if Nat.iterate syrOddStep t x = 1 then w x else 0 := by
            rw [hsum_det, hcoup.2.1 t, hq_sum]
            linarith
  · intro H
    refine ⟨?_, ?_⟩
    · intro N_star x_min x_max hN hodd hx_pos hyN hspread hlt
      have hmem := (cycle_min_to_max_segment_strict_cantor_membership.2 N_star x_min x_max (by omega)
        hodd hx_pos hyN hspread).2.2
      have hnot := (cantor_exponential_min_floor_excludes_slow_climbing_cycles
        H.cantorMinFloor_c H.cantorMinFloor_delta H.hc_pos H.hdelta_pos H.hdelta_lt_one
        H.cantorMinFloor_N0 H.cantorMinFloor).2 N_star x_min x_max hN hodd hx_pos hyN hspread hlt
      exact ⟨hmem, hnot⟩
    · intro N_star x_min x_max hN hodd hx_pos hyN hmin_le hpow_lt hlt
      have hprod_num : (∏ r ∈ Finset.range N_star, (3 * Nat.iterate syrOddStep r x_min + 1)) *
          x_min ^ N_star ≤ (3 * x_min + 1) ^ N_star *
            (∏ r ∈ Finset.range N_star, Nat.iterate syrOddStep r x_min) := by
        have hterm : ∀ r ∈ Finset.range N_star,
            (3 * Nat.iterate syrOddStep r x_min + 1) * x_min ≤
              (3 * x_min + 1) * Nat.iterate syrOddStep r x_min := by
          intro r hr
          rw [Finset.mem_range] at hr
          have hge := hmin_le r hr
          nlinarith
        have hprod := Finset.prod_le_prod hterm
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_const, Finset.card_range] at hprod
        exact hprod
      have h3x_pos : 0 < (3 * x_min) ^ N_star := by positivity
      have hx_posN : 0 < x_min ^ N_star := by positivity
      have hspread_pow : (x_min * ∏ r ∈ Finset.range N_star, (3 * Nat.iterate syrOddStep r x_min + 1)) *
          ((3 * x_min) ^ N_star * x_min ^ N_star) <
          (3 ^ N_star * x_max * ∏ r ∈ Finset.range N_star, Nat.iterate syrOddStep r x_min) *
          ((3 * x_min) ^ N_star * x_min ^ N_star) := by
        have h3_eq : (3 * x_min) ^ N_star = 3 ^ N_star * x_min ^ N_star := by ring
        calc (x_min * ∏ r ∈ Finset.range N_star, (3 * Nat.iterate syrOddStep r x_min + 1)) *
              ((3 * x_min) ^ N_star * x_min ^ N_star)
            = (3 * x_min) ^ N_star * x_min *
                ((∏ r ∈ Finset.range N_star, (3 * Nat.iterate syrOddStep r x_min + 1)) * x_min ^ N_star) := by
                ring
          _ ≤ (3 * x_min) ^ N_star * x_min *
                ((3 * x_min + 1) ^ N_star * ∏ r ∈ Finset.range N_star, Nat.iterate syrOddStep r x_min) :=
                Nat.mul_le_mul_left _ hprod_num
          _ = ((3 * x_min + 1) ^ N_star * x_min) *
                ((3 * x_min) ^ N_star * ∏ r ∈ Finset.range N_star, Nat.iterate syrOddStep r x_min) := by
                ring
          _ < (x_max * (3 * x_min) ^ N_star) *
                ((3 * x_min) ^ N_star * ∏ r ∈ Finset.range N_star, Nat.iterate syrOddStep r x_min) := by
                refine Nat.mul_lt_mul_of_pos_right hpow_lt ?_
                refine Nat.mul_pos h3x_pos (Finset.prod_pos fun r _ => ?_)
                have hy_pos : ∀ s : ℕ, 1 ≤ Nat.iterate syrOddStep s x_min := by
                  intro s
                  induction s with
                  | zero => exact hx_pos
                  | succ s ih => rw [Function.iterate_succ_apply']; exact syrOddStep_pos ih
                exact hy_pos r
          _ = (3 ^ N_star * x_max * ∏ r ∈ Finset.range N_star, Nat.iterate syrOddStep r x_min) *
                ((3 * x_min) ^ N_star * x_min ^ N_star) := by
                rw [h3_eq]; ring
      have hspread : x_min * ∏ r ∈ Finset.range N_star, (3 * Nat.iterate syrOddStep r x_min + 1) <
          3 ^ N_star * x_max * ∏ r ∈ Finset.range N_star, Nat.iterate syrOddStep r x_min :=
        lt_of_mul_lt_mul_right hspread_pow (Nat.zero_le _)
      have hmem := (cycle_min_to_max_segment_strict_cantor_membership.2 N_star x_min x_max (by omega)
        hodd hx_pos hyN hspread).2.2
      have hnot := (cantor_exponential_min_floor_excludes_slow_climbing_cycles
        H.cantorMinFloor_c H.cantorMinFloor_delta H.hc_pos H.hdelta_pos H.hdelta_lt_one
        H.cantorMinFloor_N0 H.cantorMinFloor).2 N_star x_min x_max hN hodd hx_pos hyN hspread hlt
      exact ⟨hmem, hnot⟩
  · rcases nonmonotone_zigzag_31_cert with ⟨_, _, _, _, _, _, _, hdrop, hinj, hspread, hmem⟩
    exact ⟨hdrop, hinj, hspread, hmem⟩

/-! ## 3. Carry-Regeneration Bilinear Fourier Contractivity -/

/-- **Declaration 3 (`carry_regeneration_bilinear_fourier_contractivity_step`):**
If a linear carry-regeneration block operator `K` on `ZMod (3^N) → ℝ` preserves
`stationarySyracuseMeasure N`, preserves mean-zero observables (`IsMeanZero3 N`), and contracts
`l2NormSq3 N (K f) ≤ ρ_N ^ 2 * l2NormSq3 N f` (`0 ≤ ρ_N < 1`) on `0^⊥`, then for every
distribution `p` (`∑ x, p x = 1`) and every `r` carry-regeneration blocks:
(a) `K^[r] p - stationarySyracuseMeasure N` stays mean-zero and decays exponentially in `L²`:
    `resonanceDiscrepancyL2 N (K^[r] p) ≤ ρ_N ^ (2 * r) * resonanceDiscrepancyL2 N p`;
(b) off-DC Fourier energy `(1 / 3^N) ∑_{ξ ≠ 0} ‖...‖² ≤ ρ_N^(2 * r) * resonanceDiscrepancyL2 N p`;
(c) `ℓ₁` distance decays as `≤ √(3^N) * ρ_N^r * √(resonanceDiscrepancyL2 N p)`;
(d) for every mean-zero test observable `g`, the bilinear Fourier pairing
    `|inner3 N g (K^[r] p - π)| ≤ ρ_N^r * √(l2NormSq3 N g) * √(resonanceDiscrepancyL2 N p)`
    and `Filter.Tendsto (fun r => ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2 N p)) atTop (nhds 0)`. -/
theorem carry_regeneration_bilinear_fourier_contractivity_step
    (N : ℕ) (ρ_N : ℝ) (hρ_nn : 0 ≤ ρ_N) (hρ_lt : ρ_N < 1)
    (K : (ZMod (3 ^ N) → ℝ) →ₗ[ℝ] (ZMod (3 ^ N) → ℝ))
    (hstat : K (stationarySyracuseMeasure N) = stationarySyracuseMeasure N)
    (hgap : ∀ f : ZMod (3 ^ N) → ℝ, IsMeanZero3 N f →
      IsMeanZero3 N (K f) ∧ l2NormSq3 N (K f) ≤ ρ_N ^ 2 * l2NormSq3 N f)
    (p : ZMod (3 ^ N) → ℝ) (hp_sum : ∑ x, p x = 1) :
    (∀ r : ℕ,
      let diff := fun x => (K^[r] p) x - stationarySyracuseMeasure N x
      IsMeanZero3 N diff ∧
      resonanceDiscrepancyL2 N (K^[r] p) ≤ ρ_N ^ (2 * r) * resonanceDiscrepancyL2 N p ∧
      Real.sqrt (resonanceDiscrepancyL2 N (K^[r] p)) ≤
        ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2 N p) ∧
      (1 / (3 : ℝ) ^ N) *
        ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ N))).erase 0,
          ‖fourierCoeff3 N (K^[r] p) ξ - fourierCoeff3 N (stationarySyracuseMeasure N) ξ‖ ^ 2 ≤
        ρ_N ^ (2 * r) * resonanceDiscrepancyL2 N p ∧
      ∑ x : ZMod (3 ^ N), |diff x| ≤
        Real.sqrt ((3 : ℝ) ^ N) * ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2 N p) ∧
      (∀ g : ZMod (3 ^ N) → ℝ, IsMeanZero3 N g →
        inner3 N g diff = (1 / (3 : ℝ) ^ N) *
          ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ N))).erase 0,
            (starRingEnd ℂ (fourierCoeff3 N g ξ) *
              (fourierCoeff3 N (K^[r] p) ξ - fourierCoeff3 N (stationarySyracuseMeasure N) ξ)).re ∧
        |inner3 N g diff| ≤
          ρ_N ^ r * Real.sqrt (l2NormSq3 N g) * Real.sqrt (resonanceDiscrepancyL2 N p))) ∧
    Filter.Tendsto (fun r : ℕ => ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2 N p))
      Filter.atTop (nhds 0) := by
  have hpi_sum := (stationarySyracuseMeasure_prob N).2
  have hdiff0_mz : IsMeanZero3 N (fun x => p x - stationarySyracuseMeasure N x) := by
    unfold IsMeanZero3
    rw [Finset.sum_sub_distrib, hp_sum, hpi_sum, sub_self]
  have hK_iter_sub : ∀ r : ℕ,
      (fun x => (K^[r] p) x - stationarySyracuseMeasure N x) =
        K^[r] (fun x => p x - stationarySyracuseMeasure N x) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have heq_fn : (K^[r] p - stationarySyracuseMeasure N) =
          K^[r] (fun x => p x - stationarySyracuseMeasure N x) := ih
      have hlin : K (K^[r] p) - K (stationarySyracuseMeasure N) =
          K (K^[r] p - stationarySyracuseMeasure N) := (map_sub K _ _).symm
      calc (fun x => K (K^[r] p) x - stationarySyracuseMeasure N x)
          = K (K^[r] p) - stationarySyracuseMeasure N := rfl
        _ = K (K^[r] p) - K (stationarySyracuseMeasure N) := by rw [hstat]
        _ = K (K^[r] p - stationarySyracuseMeasure N) := hlin
        _ = K (K^[r] (fun x => p x - stationarySyracuseMeasure N x)) := by rw [heq_fn]
  have hiter_decay : ∀ r : ℕ,
      IsMeanZero3 N (K^[r] (fun x => p x - stationarySyracuseMeasure N x)) ∧
      l2NormSq3 N (K^[r] (fun x => p x - stationarySyracuseMeasure N x)) ≤
        ρ_N ^ (2 * r) * resonanceDiscrepancyL2 N p := by
    intro r
    induction r with
    | zero =>
      simp only [Function.iterate_zero, id_eq, mul_zero, pow_zero, one_mul]
      exact ⟨hdiff0_mz, le_rfl⟩
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hmz_r, hl2_r⟩ := ih
      obtain ⟨hmz_next, hl2_next⟩ := hgap _ hmz_r
      refine ⟨hmz_next, ?_⟩
      calc l2NormSq3 N (K (K^[r] (fun x => p x - stationarySyracuseMeasure N x)))
          ≤ ρ_N ^ 2 * l2NormSq3 N (K^[r] (fun x => p x - stationarySyracuseMeasure N x)) := hl2_next
        _ ≤ ρ_N ^ 2 * (ρ_N ^ (2 * r) * resonanceDiscrepancyL2 N p) :=
            mul_le_mul_of_nonneg_left hl2_r (sq_nonneg ρ_N)
        _ = ρ_N ^ (2 * (r + 1)) * resonanceDiscrepancyL2 N p := by
            rw [mul_add, mul_one, pow_add]; ring
  constructor
  · intro r
    obtain ⟨hmz_r, hl2_r⟩ := hiter_decay r
    rw [← hK_iter_sub r] at hmz_r hl2_r
    have hres_le : resonanceDiscrepancyL2 N (K^[r] p) ≤ ρ_N ^ (2 * r) * resonanceDiscrepancyL2 N p :=
      hl2_r
    have hsqrt_le : Real.sqrt (resonanceDiscrepancyL2 N (K^[r] p)) ≤
        ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2 N p) := by
      have hsq : Real.sqrt (resonanceDiscrepancyL2 N (K^[r] p)) ≤
          Real.sqrt (ρ_N ^ (2 * r) * resonanceDiscrepancyL2 N p) := Real.sqrt_le_sqrt hres_le
      have hrhs : Real.sqrt (ρ_N ^ (2 * r) * resonanceDiscrepancyL2 N p) =
          ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2 N p) := by
        rw [show ρ_N ^ (2 * r) = (ρ_N ^ r) ^ 2 by rw [← pow_mul, mul_comm],
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hρ_nn r)]
      exact hsq.trans_eq hrhs
    have hfour_eq : (1 / (3 : ℝ) ^ N) *
        ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ N))).erase 0,
          ‖fourierCoeff3 N (K^[r] p) ξ - fourierCoeff3 N (stationarySyracuseMeasure N) ξ‖ ^ 2 =
        resonanceDiscrepancyL2 N (K^[r] p) := by
      have hp := parseval_l2_mean_zero N (fun x => (K^[r] p) x - stationarySyracuseMeasure N x) hmz_r
      rw [l2NormSq3_sub_stationary_eq_resonance] at hp
      rw [hp]
      congr 1
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [fourierCoeff3_sub]
    have hl1_le : ∑ x : ZMod (3 ^ N), |(K^[r] p) x - stationarySyracuseMeasure N x| ≤
        Real.sqrt ((3 : ℝ) ^ N) * ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2 N p) := by
      have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (3 ^ N)))
        (fun _ => (1 : ℝ)) (fun x => |(K^[r] p) x - stationarySyracuseMeasure N x|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, sq_abs, Nat.cast_pow, Nat.cast_ofNat] at hcs
      have hcs_sq : (∑ x : ZMod (3 ^ N), |(K^[r] p) x - stationarySyracuseMeasure N x|) ^ 2 ≤
          (3 : ℝ) ^ N * resonanceDiscrepancyL2 N (K^[r] p) := hcs
      have hsqrt_l1 : ∑ x : ZMod (3 ^ N), |(K^[r] p) x - stationarySyracuseMeasure N x| ≤
          Real.sqrt ((3 : ℝ) ^ N * resonanceDiscrepancyL2 N (K^[r] p)) := by
        calc ∑ x : ZMod (3 ^ N), |(K^[r] p) x - stationarySyracuseMeasure N x|
            ≤ Real.sqrt ((∑ x : ZMod (3 ^ N), |(K^[r] p) x - stationarySyracuseMeasure N x|) ^ 2) := by
              rw [Real.sqrt_sq (Finset.sum_nonneg fun x _ => abs_nonneg _)]
          _ ≤ Real.sqrt ((3 : ℝ) ^ N * resonanceDiscrepancyL2 N (K^[r] p)) :=
              Real.sqrt_le_sqrt hcs_sq
      calc ∑ x : ZMod (3 ^ N), |(K^[r] p) x - stationarySyracuseMeasure N x|
          ≤ Real.sqrt ((3 : ℝ) ^ N) * Real.sqrt (resonanceDiscrepancyL2 N (K^[r] p)) := by
            rwa [Real.sqrt_mul (by positivity)] at hsqrt_l1
        _ ≤ Real.sqrt ((3 : ℝ) ^ N) * (ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2 N p)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
        _ = Real.sqrt ((3 : ℝ) ^ N) * ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2 N p) := by ring
    refine ⟨hmz_r, hres_le, hsqrt_le, hfour_eq ▸ hres_le, hl1_le, ?_⟩
    intro g _hg
    have hpl := plancherel_mean_zero_inner N g (fun x => (K^[r] p) x - stationarySyracuseMeasure N x) hmz_r
    have hpl' : inner3 N g (fun x => (K^[r] p) x - stationarySyracuseMeasure N x) =
        (1 / (3 : ℝ) ^ N) *
          ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ N))).erase 0,
            (starRingEnd ℂ (fourierCoeff3 N g ξ) *
              (fourierCoeff3 N (K^[r] p) ξ - fourierCoeff3 N (stationarySyracuseMeasure N) ξ)).re := by
      rw [hpl]
      congr 1
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [fourierCoeff3_sub]
    have hcs_gf := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (3 ^ N)))
      (fun x => |g x|) (fun x => |(K^[r] p) x - stationarySyracuseMeasure N x|)
    simp only [sq_abs] at hcs_gf
    have hinner_abs : |inner3 N g (fun x => (K^[r] p) x - stationarySyracuseMeasure N x)| ≤
        ∑ x : ZMod (3 ^ N), |g x| * |(K^[r] p) x - stationarySyracuseMeasure N x| := by
      unfold inner3
      calc |∑ x : ZMod (3 ^ N), g x * ((K^[r] p) x - stationarySyracuseMeasure N x)|
          ≤ ∑ x : ZMod (3 ^ N), |g x * ((K^[r] p) x - stationarySyracuseMeasure N x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : ZMod (3 ^ N), |g x| * |(K^[r] p) x - stationarySyracuseMeasure N x| := by
            refine Finset.sum_congr rfl fun x _ => abs_mul _ _
    have hcs_sqrt : ∑ x : ZMod (3 ^ N), |g x| * |(K^[r] p) x - stationarySyracuseMeasure N x| ≤
        Real.sqrt (l2NormSq3 N g) * Real.sqrt (resonanceDiscrepancyL2 N (K^[r] p)) := by
      calc ∑ x : ZMod (3 ^ N), |g x| * |(K^[r] p) x - stationarySyracuseMeasure N x|
          ≤ Real.sqrt ((∑ x : ZMod (3 ^ N), |g x| * |(K^[r] p) x - stationarySyracuseMeasure N x|) ^ 2) := by
            rw [Real.sqrt_sq (Finset.sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        _ ≤ Real.sqrt (l2NormSq3 N g * resonanceDiscrepancyL2 N (K^[r] p)) :=
            Real.sqrt_le_sqrt hcs_gf
        _ = Real.sqrt (l2NormSq3 N g) * Real.sqrt (resonanceDiscrepancyL2 N (K^[r] p)) := by
            have hg_nn : 0 ≤ l2NormSq3 N g := Finset.sum_nonneg fun _ _ => sq_nonneg _
            rw [Real.sqrt_mul hg_nn]
    have hbound : |inner3 N g (fun x => (K^[r] p) x - stationarySyracuseMeasure N x)| ≤
        ρ_N ^ r * Real.sqrt (l2NormSq3 N g) * Real.sqrt (resonanceDiscrepancyL2 N p) := by
      calc |inner3 N g (fun x => (K^[r] p) x - stationarySyracuseMeasure N x)|
          ≤ Real.sqrt (l2NormSq3 N g) * Real.sqrt (resonanceDiscrepancyL2 N (K^[r] p)) :=
            hinner_abs.trans hcs_sqrt
        _ ≤ Real.sqrt (l2NormSq3 N g) * (ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2 N p)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
        _ = ρ_N ^ r * Real.sqrt (l2NormSq3 N g) * Real.sqrt (resonanceDiscrepancyL2 N p) := by ring
    exact ⟨hpl', hbound⟩
  · have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt
    have hmul := hpow.mul_const (Real.sqrt (resonanceDiscrepancyL2 N p))
    simpa [zero_mul] using hmul


end PostTaoBridge.PostExhaustionCarryTransferMixing
