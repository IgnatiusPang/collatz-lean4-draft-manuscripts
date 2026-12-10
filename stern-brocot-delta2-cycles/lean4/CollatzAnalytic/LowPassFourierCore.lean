/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.BilinearCarryConvolutionEnergy
import CollatzAnalytic.ValuationShellCore

/-!
# Core Complex DFT & Height-Parameterised Prepending Helpers (`LowPassFourierCore`)

Supporting foundations for `CollatzAnalytic.LowPassBallotTeleportationAndMartingale`:
- Discrete Fourier transform `dftZMod L f ξ` on `ZMod (2 ^ L)`, character orthogonality,
  exact Parseval inner-product / Plancherel identities (`dftZMod_parseval_sq`,
  `dftZMod_parseval_fourth`), and autocorrelation spectrum `dftZMod_autoZMod`.
- Height-parameterised strict-ballot words `ballotValidH numH denH L`, `ballotLiftIndH`,
  exact prepending lifts `mulTwoLift` / `oddPrependLift`, and `eZMod` shift lemmas.
- Dyadic projection tower `projTower`, `oddFreqEnergy`, and low-pass band predicates
  `circDist`, `lowPassFreqs`, `IsLowPassFiltered`, and `lowPassL4Energy`.
-/

namespace CollatzAnalytic.LowPassFourierCore

open scoped BigOperators
open Real
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore

instance instNeZeroTwoPowLPF (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Characters, Orthogonality, & Parseval Identities on `ZMod (2 ^ L)` -/

/-- Additive Fourier character `k ↦ exp(-2πi · k.val / 2^L)` on `ZMod (2 ^ L)`. -/
noncomputable def eZMod (L : ℕ) (k : ZMod (2 ^ L)) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / ((2 ^ L : ℕ) : ℂ)))

lemma two_pow_complex_ne_zero (L : ℕ) : ((2 ^ L : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast (pow_ne_zero L (by decide : 2 ≠ 0))

lemma eZMod_zero (L : ℕ) : eZMod L 0 = 1 := by
  simp [eZMod]

lemma eZMod_natCast (L n : ℕ) :
    eZMod L (n : ZMod (2 ^ L)) =
      Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) / ((2 ^ L : ℕ) : ℂ))) := by
  unfold eZMod
  rw [ZMod.val_natCast]
  have hdiv : n = (n / 2 ^ L) * 2 ^ L + n % 2 ^ L := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod n (2 ^ L)).symm
  have h2L : ((2 ^ L : ℕ) : ℂ) ≠ 0 := two_pow_complex_ne_zero L
  have hsub : -(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / ((2 ^ L : ℕ) : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I * ((n % 2 ^ L : ℕ) : ℂ) / ((2 ^ L : ℕ) : ℂ)) +
        ((-(n / 2 ^ L : ℕ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    conv_lhs => rw [hdiv]
    rw [Nat.cast_add, Nat.cast_mul, Int.cast_neg, Int.cast_natCast]
    field_simp [h2L]
    ring
  rw [hsub, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma eZMod_add (L : ℕ) (a b : ZMod (2 ^ L)) :
    eZMod L (a + b) = eZMod L a * eZMod L b := by
  have ha : (a.val : ZMod (2 ^ L)) = a := ZMod.natCast_zmod_val a
  have hb : (b.val : ZMod (2 ^ L)) = b := ZMod.natCast_zmod_val b
  conv_lhs => rw [← ha, ← hb, ← Nat.cast_add, eZMod_natCast]
  conv_rhs => rw [← ha, ← hb, eZMod_natCast, eZMod_natCast]
  rw [← Complex.exp_add]
  congr 1
  rw [Nat.cast_add]
  ring

lemma eZMod_neg (L : ℕ) (a : ZMod (2 ^ L)) :
    eZMod L (-a) = (eZMod L a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← eZMod_add, neg_add_cancel, eZMod_zero]

lemma norm_eZMod (L : ℕ) (a : ZMod (2 ^ L)) : ‖eZMod L a‖ = 1 := by
  unfold eZMod
  have heq : -(2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / ((2 ^ L : ℕ) : ℂ)) =
      ((-(2 * Real.pi * (a.val : ℝ) / ((2 ^ L : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

lemma star_eZMod (L : ℕ) (a : ZMod (2 ^ L)) :
    star (eZMod L a) = eZMod L (-a) := by
  have hns : Complex.normSq (eZMod L a) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_eZMod, one_pow]
  have hmul : eZMod L a * star (eZMod L a) = 1 := by
    change eZMod L a * (starRingEnd ℂ) (eZMod L a) = 1
    rw [Complex.mul_conj, hns, Complex.ofReal_one]
  exact (eq_inv_of_mul_eq_one_right hmul).trans (eZMod_neg L a).symm

lemma eZMod_mul_inv (L : ℕ) (a : ZMod (2 ^ L)) :
    eZMod L a * star (eZMod L a) = 1 := by
  rw [star_eZMod, ← eZMod_add, add_neg_cancel, eZMod_zero]

lemma eZMod_ne_one_of_ne_zero {L : ℕ} {ξ : ZMod (2 ^ L)} (hξ : ξ ≠ 0) :
    eZMod L ξ ≠ 1 := by
  unfold eZMod
  rw [ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have hval_pos : 0 < ξ.val := Nat.pos_of_ne_zero fun hz => hξ (by apply ZMod.val_injective; simpa using hz)
  have hval_lt : ξ.val < 2 ^ L := ξ.val_lt
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  have h2L_c : ((2 ^ L : ℕ) : ℂ) ≠ 0 := two_pow_complex_ne_zero L
  have hmul : -((ξ.val : ℂ)) = (n : ℂ) * ((2 ^ L : ℕ) : ℂ) := by
    have h1 := congrArg (fun z : ℂ => z * ((2 ^ L : ℕ) : ℂ)) hn
    rw [neg_mul, div_mul_cancel₀ _ h2L_c] at h1
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) * (-(ξ.val : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * ((2 ^ L : ℕ) : ℂ)) := by
      calc (2 * (Real.pi : ℂ) * Complex.I) * (-(ξ.val : ℂ))
          = -(2 * (Real.pi : ℂ) * Complex.I * (ξ.val : ℂ)) := by ring
        _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * ((2 ^ L : ℕ) : ℂ) := h1
        _ = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * ((2 ^ L : ℕ) : ℂ)) := by ring
    exact mul_left_cancel₀ hpi h2
  have hreal : -(ξ.val : ℝ) = (n : ℝ) * (2 ^ L : ℕ) := by
    exact_mod_cast congrArg Complex.re hmul
  have h2L_pos : (0 : ℝ) < (2 ^ L : ℕ) := by exact_mod_cast pow_pos (by decide : 0 < 2) L
  have hlt_zero : -(ξ.val : ℝ) < 0 := by
    have : (0 : ℝ) < ξ.val := by exact_mod_cast hval_pos
    linarith
  have hgt_neg : -((2 ^ L : ℕ) : ℝ) < -(ξ.val : ℝ) := by
    have : (ξ.val : ℝ) < (2 ^ L : ℕ) := by exact_mod_cast hval_lt
    linarith
  have hdiv1 : -((2 ^ L : ℕ) : ℝ) < (n : ℝ) * (2 ^ L : ℕ) := hreal ▸ hgt_neg
  have hdiv2 : (n : ℝ) * (2 ^ L : ℕ) < 0 := hreal ▸ hlt_zero
  have hn_lt : n < 0 := by exact_mod_cast (show (n : ℝ) < 0 by nlinarith)
  have hn_gt : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by nlinarith)
  omega

lemma eZMod_sum_eq_ite (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∑ x : ZMod (2 ^ L), eZMod L (ξ * x) = if ξ = 0 then ((2 ^ L : ℕ) : ℂ) else 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [eZMod_zero, ZMod.card]
  · simp only [hξ, ↓reduceIte]
    have hshift : (∑ x : ZMod (2 ^ L), eZMod L (ξ * x)) * eZMod L ξ =
        ∑ x : ZMod (2 ^ L), eZMod L (ξ * x) := by
      rw [Finset.sum_mul]
      calc (∑ x : ZMod (2 ^ L), eZMod L (ξ * x) * eZMod L ξ)
          = ∑ x : ZMod (2 ^ L), eZMod L (ξ * (x + 1)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [mul_add, mul_one, eZMod_add]
        _ = ∑ x : ZMod (2 ^ L), eZMod L (ξ * x) := by
              exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod (2 ^ L))) _ _ fun _ => rfl
    have hmul : (eZMod L ξ - 1) * ∑ x : ZMod (2 ^ L), eZMod L (ξ * x) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (eZMod_ne_one_of_ne_zero hξ))

/-- Discrete Fourier transform `∑ x, (f x : ℂ) * eZMod L (ξ * x)` on `ZMod (2 ^ L)`. -/
noncomputable def dftZMod (L : ℕ) (f : ZMod (2 ^ L) → ℝ) (ξ : ZMod (2 ^ L)) : ℂ :=
  ∑ x : ZMod (2 ^ L), (f x : ℂ) * eZMod L (ξ * x)

lemma dftZMod_parseval_inner (L : ℕ) (K A : ZMod (2 ^ L) → ℝ) :
    ((2 ^ L : ℕ) : ℂ) * ∑ d : ZMod (2 ^ L), ((K d * A d : ℝ) : ℂ) =
      ∑ ξ : ZMod (2 ^ L), dftZMod L K ξ * star (dftZMod L A ξ) := by
  have hstar : ∀ ξ : ZMod (2 ^ L),
      star (dftZMod L A ξ) = ∑ y : ZMod (2 ^ L), (A y : ℂ) * eZMod L (-(ξ * y)) := by
    intro ξ; unfold dftZMod
    simp only [map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun y _ => by
      change (A y : ℂ) * star (eZMod L (ξ * y)) = (A y : ℂ) * eZMod L (-(ξ * y))
      rw [star_eZMod]
  simp_rw [hstar]
  unfold dftZMod
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : (∑ x : ZMod (2 ^ L), ∑ ξ : ZMod (2 ^ L), ∑ y : ZMod (2 ^ L),
      (K x : ℂ) * eZMod L (ξ * x) * ((A y : ℂ) * eZMod L (-(ξ * y)))) =
      ∑ x : ZMod (2 ^ L), ∑ y : ZMod (2 ^ L), ∑ ξ : ZMod (2 ^ L),
        (K x : ℂ) * (A y : ℂ) * eZMod L (ξ * (x - y)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun ξ _ => ?_
    rw [mul_sub, sub_eq_add_neg, eZMod_add]
    ring
  rw [hswap]
  have hinner : ∀ x y : ZMod (2 ^ L),
      (∑ ξ : ZMod (2 ^ L), (K x : ℂ) * (A y : ℂ) * eZMod L (ξ * (x - y))) =
        if x - y = 0 then ((2 ^ L : ℕ) : ℂ) * ((K x * A y : ℝ) : ℂ) else 0 := by
    intro x y
    rw [← Finset.mul_sum]
    have hsym : (∑ ξ : ZMod (2 ^ L), eZMod L (ξ * (x - y))) =
        ∑ ξ : ZMod (2 ^ L), eZMod L ((x - y) * ξ) :=
      Finset.sum_congr rfl fun ξ _ => by rw [mul_comm]
    rw [hsym, eZMod_sum_eq_ite]
    split_ifs <;> push_cast <;> ring
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
    simp [hne]
  · intro hx; exact absurd (Finset.mem_univ x) hx

lemma dftZMod_autoZMod (L : ℕ) (f : ZMod (2 ^ L) → ℝ) (ξ : ZMod (2 ^ L)) :
    dftZMod L (autoZMod L f) ξ = ((‖dftZMod L f ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hnormSq : ((‖dftZMod L f ξ‖ ^ 2 : ℝ) : ℂ) = dftZMod L f ξ * star (dftZMod L f ξ) := by
    rw [← Complex.normSq_eq_norm_sq]
    change (Complex.normSq (dftZMod L f ξ) : ℂ) = dftZMod L f ξ * (starRingEnd ℂ) (dftZMod L f ξ)
    exact (Complex.mul_conj (dftZMod L f ξ)).symm
  rw [hnormSq]
  have hstar : star (dftZMod L f ξ) = ∑ x : ZMod (2 ^ L), (f x : ℂ) * eZMod L (-(ξ * x)) := by
    unfold dftZMod
    simp only [map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun x _ => by
      change (f x : ℂ) * star (eZMod L (ξ * x)) = (f x : ℂ) * eZMod L (-(ξ * x))
      rw [star_eZMod]
  have hrhs : dftZMod L f ξ * star (dftZMod L f ξ) =
      ∑ x : ZMod (2 ^ L), ∑ y : ZMod (2 ^ L), (f x : ℂ) * (f y : ℂ) * eZMod L (ξ * (y - x)) := by
    rw [hstar]
    unfold dftZMod
    rw [Finset.sum_mul]
    calc (∑ y : ZMod (2 ^ L), (f y : ℂ) * eZMod L (ξ * y) *
            ∑ x : ZMod (2 ^ L), (f x : ℂ) * eZMod L (-(ξ * x)))
        = ∑ y : ZMod (2 ^ L), ∑ x : ZMod (2 ^ L),
            (f x : ℂ) * (f y : ℂ) * eZMod L (ξ * (y - x)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_sub, sub_eq_add_neg, eZMod_add]
            ring
      _ = _ := Finset.sum_comm
  rw [hrhs]
  unfold dftZMod autoZMod
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun d => ?_
  change (f x : ℂ) * (f (x + d) : ℂ) * eZMod L (ξ * d) =
    (f x : ℂ) * (f (x + d) : ℂ) * eZMod L (ξ * ((x + d) - x))
  rw [add_sub_cancel_left]

lemma dftZMod_parseval_sq (L : ℕ) (K : ZMod (2 ^ L) → ℝ) :
    ∑ ξ : ZMod (2 ^ L), ‖dftZMod L K ξ‖ ^ 2 = (2 ^ L : ℝ) * ∑ d : ZMod (2 ^ L), (K d) ^ 2 := by
  have hc := dftZMod_parseval_inner L K K
  have hre := congrArg Complex.re hc
  have h1 : ∀ ξ : ZMod (2 ^ L), (dftZMod L K ξ * star (dftZMod L K ξ)).re = ‖dftZMod L K ξ‖ ^ 2 := by
    intro ξ
    change (dftZMod L K ξ * (starRingEnd ℂ) (dftZMod L K ξ)).re = ‖dftZMod L K ξ‖ ^ 2
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h2 : (((2 ^ L : ℕ) : ℂ) * ∑ d : ZMod (2 ^ L), ((K d * K d : ℝ) : ℂ)).re =
      (2 ^ L : ℝ) * ∑ d : ZMod (2 ^ L), (K d) ^ 2 := by
    have hsum : (∑ d : ZMod (2 ^ L), ((K d * K d : ℝ) : ℂ)) =
        ((∑ d : ZMod (2 ^ L), (K d) ^ 2 : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun d _ => ?_; ring
    rw [hsum]
    norm_cast
  rw [Complex.re_sum] at hre
  simp_rw [h1] at hre
  rw [h2] at hre
  exact hre.symm

lemma dftZMod_parseval_fourth (L : ℕ) (f : ZMod (2 ^ L) → ℝ) :
    ∑ ξ : ZMod (2 ^ L), ‖dftZMod L f ξ‖ ^ 4 = (2 ^ L : ℝ) * addEnergy L f := by
  have hsq := dftZMod_parseval_sq L (autoZMod L f)
  have hnorm : ∀ ξ : ZMod (2 ^ L), ‖dftZMod L (autoZMod L f) ξ‖ ^ 2 = ‖dftZMod L f ξ‖ ^ 4 := by
    intro ξ
    rw [dftZMod_autoZMod, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← pow_mul]
  simp_rw [hnorm, autoZMod_sq_sum_eq_addEnergy] at hsq
  exact hsq

/-! ## 2. Height-Parameterised Strict Ballot & Prepending Fourier Algebra -/

/-- General height-parameterised strict-ballot predicate `2 ^ (t + 1) * denH < 3 ^ A_{t+1} * numH`. -/
def ballotValidH (numH denH L : ℕ) (w : Fin L → Bool) : Prop :=
  ∀ t : Fin L, 2 ^ (t.val + 1) * denH < 3 ^ onesTotal (t.val + 1) (extendWord L w) * numH

instance instDecidableBallotValidH (numH denH L : ℕ) (w : Fin L → Bool) :
    Decidable (ballotValidH numH denH L w) := by
  unfold ballotValidH; infer_instance

/-- Indicator of height-parameterised strict-ballot lifts in `ZMod (2 ^ L)`. -/
noncomputable def ballotLiftIndH (numH denH L : ℕ) (x : ZMod (2 ^ L)) : ℝ :=
  ∑ w ∈ Finset.univ.filter (ballotValidH numH denH L),
    if wordLift L (extendWord L w) = x then (1 : ℝ) else 0

lemma ballotLiftInd_eq_ballotLiftIndH (s₀ L : ℕ) :
    ballotLiftInd s₀ L = ballotLiftIndH (3 ^ s₀) 1 L := by
  ext x
  unfold ballotLiftInd ballotLiftIndH
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hv t; simpa [Nat.mul_one, ← pow_add] using hv t
  · intro hv t; simpa [Nat.mul_one, ← pow_add] using hv t

/-- Prepends boolean `b` in front of `w : Fin L → Bool`. -/
def prependWord (L : ℕ) (b : Bool) (w : Fin L → Bool) : Fin (L + 1) → Bool :=
  fun i => Fin.cases b w i

/-- Multiplication-by-2 lift from `ZMod (2 ^ L)` into `ZMod (2 ^ (L + 1))`. -/
def mulTwoLift (L : ℕ) (x : ZMod (2 ^ L)) : ZMod (2 ^ (L + 1)) :=
  ((2 * x.val : ℕ) : ZMod (2 ^ (L + 1)))

/-- Odd-branch lift `3⁻¹ * (2x - 1)` from `ZMod (2 ^ L)` into `ZMod (2 ^ (L + 1))`. -/
noncomputable def oddPrependLift (L : ℕ) (x : ZMod (2 ^ L)) : ZMod (2 ^ (L + 1)) :=
  inv3ZMod (L + 1) * (mulTwoLift L x - 1)

lemma mulTwoLift_val (L : ℕ) (x : ZMod (2 ^ L)) :
    (mulTwoLift L x).val = 2 * x.val := by
  unfold mulTwoLift
  have hlt : 2 * x.val < 2 ^ (L + 1) := by
    rw [pow_succ, mul_comm (2 ^ L) 2]
    exact Nat.mul_lt_mul_of_pos_left x.val_lt (by decide)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

lemma mulTwoLift_inj (L : ℕ) : Function.Injective (mulTwoLift L) := by
  intro x₁ x₂ heq
  have hv := congrArg ZMod.val heq
  rw [mulTwoLift_val, mulTwoLift_val] at hv
  apply ZMod.val_injective
  omega

lemma oddPrependLift_inj (L : ℕ) : Function.Injective (oddPrependLift L) := by
  intro x₁ x₂ heq
  have h3 : (3 : ZMod (2 ^ (L + 1))) * oddPrependLift L x₁ =
      (3 : ZMod (2 ^ (L + 1))) * oddPrependLift L x₂ := congrArg (3 * ·) heq
  dsimp [oddPrependLift] at h3
  rw [← mul_assoc, three_inv3_cancel, one_mul, ← mul_assoc, three_inv3_cancel, one_mul] at h3
  exact mulTwoLift_inj L (sub_left_inj.mp h3)

lemma mulTwoLift_mod_two (L : ℕ) (x : ZMod (2 ^ L)) :
    (mulTwoLift L x).val % 2 = 0 := by
  rw [mulTwoLift_val]; omega

lemma oddPrependLift_mod_two (L : ℕ) (x : ZMod (2 ^ L)) :
    (oddPrependLift L x).val % 2 = 1 := by
  have h3 : (3 : ZMod (2 ^ (L + 1))) * oddPrependLift L x = mulTwoLift L x - 1 := by
    unfold oddPrependLift; rw [← mul_assoc, three_inv3_cancel, one_mul]
  have hdvd : 2 ∣ 2 ^ (L + 1) := dvd_pow_self 2 (Nat.succ_ne_zero L)
  let proj := ZMod.castHom hdvd (ZMod 2)
  have hp3 : proj 3 = 1 := by
    have h3eq : (3 : ZMod (2 ^ (L + 1))) = 1 + 1 + 1 := by norm_num
    rw [h3eq, map_add, map_add, map_one]; decide
  have hpm : proj (mulTwoLift L x) = 0 := by
    apply ZMod.val_injective
    rw [zmod_castHom_val_eq hdvd, mulTwoLift_mod_two]; rfl
  have hpo : proj (oddPrependLift L x) = 1 := by
    have hmap := congrArg proj h3
    rw [map_mul, hp3, one_mul, map_sub, hpm, map_one] at hmap
    rw [hmap]; decide
  rw [← zmod_castHom_val_eq hdvd, hpo]; rfl

lemma mulTwoLift_ne_oddPrependLift (L : ℕ) (x₁ x₂ : ZMod (2 ^ L)) :
    mulTwoLift L x₁ ≠ oddPrependLift L x₂ := by
  intro heq
  have hm := congrArg (fun z : ZMod (2 ^ (L + 1)) => z.val % 2) heq
  rw [mulTwoLift_mod_two, oddPrependLift_mod_two] at hm
  omega

private lemma mulTwoLift_wordLift_scaled (L : ℕ) (w : Fin L → Bool) :
    (3 : ZMod (2 ^ (L + 1))) ^ onesTotal L (extendWord L w) *
        mulTwoLift L (wordLift L (extendWord L w)) =
      -(2 : ZMod (2 ^ (L + 1))) * (wordC L (extendWord L w) : ZMod (2 ^ (L + 1))) := by
  have hdvd := wordLift_linear_eq_zero L (extendWord L w)
  have hdvd_nat : 2 ^ L ∣ 3 ^ onesTotal L (extendWord L w) * (wordLift L (extendWord L w)).val +
      wordC L (extendWord L w) := (ZMod.natCast_eq_zero_iff _ (2 ^ L)).mp hdvd
  have hdvd2 : 2 ^ (L + 1) ∣ 2 * (3 ^ onesTotal L (extendWord L w) *
      (wordLift L (extendWord L w)).val + wordC L (extendWord L w)) := by
    rw [pow_succ, mul_comm (2 ^ L) 2]
    exact Nat.mul_dvd_mul_left 2 hdvd_nat
  have hz : ((2 * (3 ^ onesTotal L (extendWord L w) *
      (wordLift L (extendWord L w)).val + wordC L (extendWord L w)) : ℕ) : ZMod (2 ^ (L + 1))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ (2 ^ (L + 1))).mpr hdvd2
  push_cast at hz
  unfold mulTwoLift
  push_cast
  linear_combination hz

private lemma extendWord_prepend_shift (L : ℕ) (b : Bool) (w : Fin L → Bool) :
    ∀ k < L, extendWord (L + 1) (prependWord L b w) (k + 1) = extendWord L w k := by
  intro k hk
  dsimp [extendWord, prependWord]
  have hk1 : k + 1 < L + 1 := by omega
  split_ifs
  rfl

lemma wordLift_prepend_false (L : ℕ) (w : Fin L → Bool) :
    wordLift (L + 1) (extendWord (L + 1) (prependWord L false w)) =
      mulTwoLift L (wordLift L (extendWord L w)) := by
  let wext := extendWord (L + 1) (prependWord L false w)
  have h0 : wext 0 = false := rfl
  have hs := extendWord_prepend_shift L false w
  have hA1 : onesTotal 1 wext = 0 := by unfold onesTotal; rw [Finset.range_one]; simp [h0]
  have hC1 : wordC 1 wext = 0 := by
    have hsucc := wordC_succ 0 wext
    have hc0 : wordC 0 wext = 0 := by unfold wordC; simp
    rw [hc0, h0] at hsucc; simpa using hsucc
  have hA_tot : onesTotal (L + 1) wext = onesTotal L (extendWord L w) := by
    rw [Nat.add_comm L 1, onesTotal_append, hA1, zero_add, onesTotal_congr hs]
  have hC_tot : wordC (L + 1) wext = 2 * wordC L (extendWord L w) := by
    rw [Nat.add_comm L 1, wordC_append, hC1, pow_one, mul_zero, zero_add, wordC_congr hs]
  have hz := wordLift_linear_eq_zero (L + 1) wext
  push_cast at hz
  rw [ZMod.natCast_zmod_val, hA_tot, hC_tot] at hz
  push_cast at hz
  have hscaled := mulTwoLift_wordLift_scaled L w
  have hcancel : (3 : ZMod (2 ^ (L + 1))) ^ onesTotal L (extendWord L w) *
      (wordLift (L + 1) wext - mulTwoLift L (wordLift L (extendWord L w))) = 0 := by
    linear_combination hz - hscaled
  have hmul := congrArg ((inv3ZMod (L + 1)) ^ onesTotal L (extendWord L w) * ·) hcancel
  rw [mul_zero, ← mul_assoc, mul_comm ((inv3ZMod (L + 1)) ^ _), inv3_pow_cancel, one_mul,
    sub_eq_zero] at hmul
  exact hmul

lemma wordLift_prepend_true (L : ℕ) (w : Fin L → Bool) :
    wordLift (L + 1) (extendWord (L + 1) (prependWord L true w)) =
      oddPrependLift L (wordLift L (extendWord L w)) := by
  let wext := extendWord (L + 1) (prependWord L true w)
  have h0 : wext 0 = true := rfl
  have hs := extendWord_prepend_shift L true w
  have hA1 : onesTotal 1 wext = 1 := by
    unfold onesTotal; rw [Finset.range_one, Finset.filter_singleton]; simp [h0]
  have hC1 : wordC 1 wext = 1 := by
    have hsucc := wordC_succ 0 wext
    have hc0 : wordC 0 wext = 0 := by unfold wordC; simp
    rw [hc0, h0] at hsucc; simpa using hsucc
  have hA_tot : onesTotal (L + 1) wext = 1 + onesTotal L (extendWord L w) := by
    rw [Nat.add_comm L 1, onesTotal_append, hA1, onesTotal_congr hs]
  have hC_tot : wordC (L + 1) wext =
      3 ^ onesTotal L (extendWord L w) + 2 * wordC L (extendWord L w) := by
    rw [Nat.add_comm L 1, wordC_append, hC1, pow_one, mul_one, onesTotal_congr hs, wordC_congr hs]
  have hz := wordLift_linear_eq_zero (L + 1) wext
  push_cast at hz
  rw [ZMod.natCast_zmod_val, hA_tot, hC_tot, pow_add 3 1 (onesTotal L (extendWord L w)), pow_one] at hz
  push_cast at hz
  have hscaled := mulTwoLift_wordLift_scaled L w
  have hcancel : (3 : ZMod (2 ^ (L + 1))) ^ onesTotal L (extendWord L w) *
      (3 * wordLift (L + 1) wext - (mulTwoLift L (wordLift L (extendWord L w)) - 1)) = 0 := by
    linear_combination hz - hscaled
  have hmul3 : 3 * wordLift (L + 1) wext = mulTwoLift L (wordLift L (extendWord L w)) - 1 := by
    have hmul := congrArg ((inv3ZMod (L + 1)) ^ onesTotal L (extendWord L w) * ·) hcancel
    rw [mul_zero, ← mul_assoc, mul_comm ((inv3ZMod (L + 1)) ^ _), inv3_pow_cancel, one_mul,
      sub_eq_zero] at hmul
    exact hmul
  calc wordLift (L + 1) wext
      = inv3ZMod (L + 1) * (3 * wordLift (L + 1) wext) := by
          rw [← mul_assoc, mul_comm (inv3ZMod (L + 1)) 3, three_inv3_cancel, one_mul]
    _ = oddPrependLift L (wordLift L (extendWord L w)) := by
          rw [hmul3]; rfl

lemma eZMod_mulTwoLift (L : ℕ) (ξ : ZMod (2 ^ (L + 1))) (x : ZMod (2 ^ L)) :
    eZMod (L + 1) (ξ * mulTwoLift L x) =
      eZMod L (ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ L)) (ZMod (2 ^ L)) ξ * x) := by
  let proj := ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ L)) (ZMod (2 ^ L))
  have harg : ξ * mulTwoLift L x = ((2 * (ξ.val * x.val) : ℕ) : ZMod (2 ^ (L + 1))) := by
    unfold mulTwoLift
    conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
    push_cast; ring
  have hargL : proj ξ * x = ((ξ.val * x.val : ℕ) : ZMod (2 ^ L)) := by
    have hpx : proj ξ = (ξ.val : ZMod (2 ^ L)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
      rw [map_natCast]
    conv_lhs => rw [hpx, ← ZMod.natCast_zmod_val x]
    push_cast; ring
  rw [harg, eZMod_natCast, hargL, eZMod_natCast]
  congr 1
  have h2L : ((2 ^ L : ℕ) : ℂ) ≠ 0 := two_pow_complex_ne_zero L
  have hpow : ((2 ^ (L + 1) : ℕ) : ℂ) = 2 * ((2 ^ L : ℕ) : ℂ) := by
    rw [pow_succ, mul_comm (2 ^ L) 2]; push_cast; ring
  rw [hpow]
  push_cast
  field_simp [h2L]

lemma eZMod_oddPrependLift (L : ℕ) (ξ : ZMod (2 ^ (L + 1))) (x : ZMod (2 ^ L)) :
    eZMod (L + 1) (ξ * oddPrependLift L x) =
      eZMod (L + 1) (-(ξ * inv3ZMod (L + 1))) *
        eZMod L (ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ L)) (ZMod (2 ^ L))
          (ξ * inv3ZMod (L + 1)) * x) := by
  have harg : ξ * oddPrependLift L x =
      -(ξ * inv3ZMod (L + 1)) + (ξ * inv3ZMod (L + 1)) * mulTwoLift L x := by
    unfold oddPrependLift; ring
  rw [harg, eZMod_add, eZMod_mulTwoLift]

/-! ## 3. Dyadic Martingale Projections & Low-Pass Band Predicates -/

/-- Coarse `k`-step dyadic projection from `ZMod (2 ^ L)` onto `ZMod (2 ^ (L - k))`. -/
noncomputable def projTower (L k : ℕ) (f : ZMod (2 ^ L) → ℝ) : ZMod (2 ^ (L - k)) → ℝ :=
  fun q => ∑ x ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - k) = q.val), f x

/-- Odd-frequency fourth-moment Fourier energy on `ZMod (2 ^ (j + 1))`. -/
noncomputable def oddFreqEnergy (j : ℕ) (g : ZMod (2 ^ (j + 1)) → ℝ) : ℝ :=
  (1 / (2 ^ (j + 1) : ℝ)) *
    ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (2 ^ (j + 1)) => ξ.val % 2 = 1),
      ‖dftZMod (j + 1) g ξ‖ ^ 4

/-- Lee / cyclic distance `min(ξ.val, 2^L - ξ.val)` on `ZMod (2 ^ L)`. -/
def circDist (L : ℕ) (ξ : ZMod (2 ^ L)) : ℕ :=
  min ξ.val (2 ^ L - ξ.val)

/-- Low-pass `2^M`-filtered frequency band `{ξ | 1 ≤ circDist ξ ≤ R ∧ 2^M ∤ ξ.val}`. -/
def lowPassFreqs (L M R : ℕ) : Finset (ZMod (2 ^ L)) :=
  Finset.univ.filter (fun ξ : ZMod (2 ^ L) =>
    1 ≤ circDist L ξ ∧ circDist L ξ ≤ R ∧ ξ.val % 2 ^ M ≠ 0)

/-- Predicate asserting `K` has Fourier support contained in `lowPassFreqs L M R`. -/
def IsLowPassFiltered (L M R : ℕ) (K : ZMod (2 ^ L) → ℝ) : Prop :=
  ∀ ξ : ZMod (2 ^ L), ξ ∉ lowPassFreqs L M R → dftZMod L K ξ = 0

/-- Low-pass `L^4` Fourier energy `(1 / 2^L) ∑_{ξ ∈ lowPassFreqs L M R} |f̂(ξ)|^4`. -/
noncomputable def lowPassL4Energy (L M R : ℕ) (f : ZMod (2 ^ L) → ℝ) : ℝ :=
  (1 / (2 ^ L : ℝ)) * ∑ ξ ∈ lowPassFreqs L M R, ‖dftZMod L f ξ‖ ^ 4

lemma dftZMod_projTower_one (j : ℕ) (g : ZMod (2 ^ (j + 1)) → ℝ) (η : ZMod (2 ^ j)) :
    dftZMod j (projTower (j + 1) 1 g) η =
      dftZMod (j + 1) g (mulTwoLift j η) := by
  let proj := ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ j)) (ZMod (2 ^ j))
  have hpi_iff : ∀ (s : ZMod (2 ^ (j + 1))) (q : ZMod (2 ^ j)),
      proj s = q ↔ s.val % 2 ^ j = q.val := by
    intro s q
    constructor
    · intro h; rw [← zmod_castHom_val_eq (Nat.pow_dvd_pow 2 (Nat.le_succ j)) s, h]
    · intro h; apply ZMod.val_injective; rw [zmod_castHom_val_eq (Nat.pow_dvd_pow 2 (Nat.le_succ j))]; exact h
  have hchar : ∀ x : ZMod (2 ^ (j + 1)),
      eZMod (j + 1) (mulTwoLift j η * x) = eZMod j (η * proj x) := by
    intro x
    have hmul : mulTwoLift j η * x = ((2 * (x.val * η.val) : ℕ) : ZMod (2 ^ (j + 1))) := by
      unfold mulTwoLift
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      push_cast; ring
    have hmulL : η * proj x = ((x.val * η.val : ℕ) : ZMod (2 ^ j)) := by
      have hpx : proj x = (x.val : ZMod (2 ^ j)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        rw [map_natCast]
      conv_lhs => rw [hpx, ← ZMod.natCast_zmod_val η]
      push_cast; ring
    rw [hmul, eZMod_natCast, hmulL, eZMod_natCast]
    congr 1
    have h2j : ((2 ^ j : ℕ) : ℂ) ≠ 0 := two_pow_complex_ne_zero j
    have hpow : ((2 ^ (j + 1) : ℕ) : ℂ) = 2 * ((2 ^ j : ℕ) : ℂ) := by
      rw [pow_succ 2 j, mul_comm (2 ^ j) 2]; push_cast; ring
    rw [hpow]
    push_cast
    field_simp [h2j]
  unfold dftZMod
  simp_rw [hchar]
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (g := proj)]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold projTower
  rw [Complex.ofReal_sum, Finset.sum_mul]
  have hfilt : Finset.univ.filter (fun s : ZMod (2 ^ (j + 1)) => s.val % 2 ^ ((j + 1) - 1) = q.val) =
      Finset.univ.filter (fun s : ZMod (2 ^ (j + 1)) => proj s = q) := by
    ext s; simp [hpi_iff]
  rw [hfilt]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [(Finset.mem_filter.mp hs).2]

lemma projAddEnergy_eq_addEnergy_projTower (L M : ℕ)
    (f : ZMod (2 ^ L) → ℝ) :
    projAddEnergy L M f = addEnergy (L - M) (projTower L M f) := by
  have hdvd : 2 ^ (L - M) ∣ 2 ^ L := Nat.pow_dvd_pow 2 (Nat.sub_le L M)
  let proj := ZMod.castHom hdvd (ZMod (2 ^ (L - M)))
  have hpi_iff : ∀ (s : ZMod (2 ^ L)) (r : ZMod (2 ^ (L - M))),
      proj s = r ↔ s.val % 2 ^ (L - M) = r.val := by
    intro s r; constructor
    · intro h; rw [← zmod_castHom_val_eq hdvd s, h]
    · intro h; apply ZMod.val_injective; rw [zmod_castHom_val_eq hdvd]; exact h
  have hfilt_q : ∀ q : ZMod (2 ^ (L - M)),
      Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = q.val) =
        Finset.univ.filter (fun s : ZMod (2 ^ L) => proj s = q) := by
    intro q; ext s; simp [hpi_iff]
  have hrep : ∀ r : ZMod (2 ^ (L - M)), projSumRep L M f r = sumRep (L - M) (projTower L M f) r := by
    intro r
    unfold projSumRep sumRep projTower
    rw [hfilt_q r]
    calc (∑ s ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => proj s = r),
            ∑ x : ZMod (2 ^ L), f x * f (s - x))
        = ∑ x : ZMod (2 ^ L),
            ∑ s ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => proj s = r),
              f x * f (s - x) := Finset.sum_comm
      _ = ∑ x : ZMod (2 ^ L), f x *
            ∑ y ∈ Finset.univ.filter (fun y : ZMod (2 ^ L) => proj y = r - proj x), f y := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum]; congr 1
          refine Finset.sum_bij (fun s _ => s - x) ?_ ?_ ?_ ?_
          · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; rw [map_sub, hs]
          · intro s₁ _ s₂ _ h; exact sub_left_inj.mp h
          · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨y + x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right y x⟩
            rw [map_add, hy, sub_add_cancel]
          · intro _ _; rfl
      _ = ∑ q : ZMod (2 ^ (L - M)),
            ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => proj x = q),
              f x * ∑ y ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => proj s = r - q), f y := by
          rw [← Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (g := proj)]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2]
      _ = ∑ q : ZMod (2 ^ (L - M)),
            (∑ x ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = q.val), f x) *
              (∑ y ∈ Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - M) = (r - q).val), f y) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [hfilt_q q, hfilt_q (r - q), ← Finset.sum_mul]
  unfold projAddEnergy addEnergy
  exact Finset.sum_congr rfl fun r _ => by rw [hrep r]

lemma one_step_martingale_eq_oddFreqEnergy (j : ℕ) (g : ZMod (2 ^ (j + 1)) → ℝ) :
    addEnergy (j + 1) g - projAddEnergy (j + 1) 1 g / 2 = oddFreqEnergy j g := by
  have hfull : addEnergy (j + 1) g =
      (1 / (2 ^ (j + 1) : ℝ)) * ∑ ξ : ZMod (2 ^ (j + 1)), ‖dftZMod (j + 1) g ξ‖ ^ 4 := by
    have h4 := dftZMod_parseval_fourth (j + 1) g
    have hpos : (0 : ℝ) < (2 ^ (j + 1) : ℝ) := by positivity
    field_simp [hpos.ne']
    linarith
  have heven : projAddEnergy (j + 1) 1 g / 2 =
      (1 / (2 ^ (j + 1) : ℝ)) *
        ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (2 ^ (j + 1)) => ξ.val % 2 = 0),
          ‖dftZMod (j + 1) g ξ‖ ^ 4 := by
    rw [projAddEnergy_eq_addEnergy_projTower (j + 1) 1 g]
    change addEnergy j (projTower (j + 1) 1 g) / 2 = _
    have h4 := dftZMod_parseval_fourth j (projTower (j + 1) 1 g)
    have h2j_pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
    have hadd_eq : addEnergy j (projTower (j + 1) 1 g) =
        (1 / (2 ^ j : ℝ)) * ∑ η : ZMod (2 ^ j), ‖dftZMod (j + 1) g (mulTwoLift j η)‖ ^ 4 := by
      have hspec : ∀ η : ZMod (2 ^ j),
          ‖dftZMod j (projTower (j + 1) 1 g) η‖ ^ 4 = ‖dftZMod (j + 1) g (mulTwoLift j η)‖ ^ 4 :=
        fun η => by rw [dftZMod_projTower_one]
      simp_rw [← hspec]
      field_simp [h2j_pos.ne']
      linarith
    have himg : Finset.univ.filter (fun ξ : ZMod (2 ^ (j + 1)) => ξ.val % 2 = 0) =
        Finset.image (mulTwoLift j) Finset.univ := by
      ext ξ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hmod
        have hlt_xi : ξ.val < 2 ^ (j + 1) := ξ.val_lt
        have hpow2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
        have hlt : ξ.val / 2 < 2 ^ j := by omega
        refine ⟨((ξ.val / 2 : ℕ) : ZMod (2 ^ j)), ?_⟩
        apply ZMod.val_injective
        rw [mulTwoLift_val, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
          Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)]
      · rintro ⟨η, rfl⟩
        exact mulTwoLift_mod_two j η
    rw [himg, Finset.sum_image (fun η₁ _ η₂ _ h => mulTwoLift_inj j h), hadd_eq, pow_succ 2 j]
    ring
  have hpart : (∑ ξ : ZMod (2 ^ (j + 1)), ‖dftZMod (j + 1) g ξ‖ ^ 4) =
      (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (2 ^ (j + 1)) => ξ.val % 2 = 0),
        ‖dftZMod (j + 1) g ξ‖ ^ 4) +
      ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (2 ^ (j + 1)) => ξ.val % 2 = 1),
        ‖dftZMod (j + 1) g ξ‖ ^ 4 := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun ξ : ZMod (2 ^ (j + 1)) => ξ.val % 2 = 0))
        (Finset.univ.filter (fun ξ : ZMod (2 ^ (j + 1)) => ξ.val % 2 = 1)) :=
      Finset.disjoint_filter.mpr fun ξ _ h0 h1 => by omega
    have hunion : Finset.univ.filter (fun ξ : ZMod (2 ^ (j + 1)) => ξ.val % 2 = 0) ∪
        Finset.univ.filter (fun ξ : ZMod (2 ^ (j + 1)) => ξ.val % 2 = 1) = Finset.univ := by
      ext ξ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Nat.mod_two_eq_zero_or_one ξ.val with h | h <;> simp [h]
    rw [← Finset.sum_union hdisj, hunion]
  rw [hfull, heven, hpart, mul_add]
  unfold oddFreqEnergy
  ring

lemma projTower_zero (L : ℕ) (f : ZMod (2 ^ L) → ℝ) :
    projTower L 0 f = f := by
  ext q
  unfold projTower
  have hfilt : Finset.univ.filter (fun s : ZMod (2 ^ L) => s.val % 2 ^ (L - 0) = q.val) = {q} := by
    ext s
    simp only [Nat.sub_zero, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Nat.mod_eq_of_lt s.val_lt]
    exact ⟨fun h => by apply ZMod.val_injective; exact h, fun h => congrArg ZMod.val h⟩
  rw [hfilt, Finset.sum_singleton]

lemma projTower_succ {L k : ℕ} (hk : k + 1 ≤ L) (f : ZMod (2 ^ L) → ℝ) :
    projTower (L - k) 1 (projTower L k f) = projTower L (k + 1) f := by
  ext q
  unfold projTower
  let g_k : ZMod (2 ^ L) → ZMod (2 ^ (L - k)) :=
    fun s => ((s.val % 2 ^ (L - k) : ℕ) : ZMod (2 ^ (L - k)))
  have hg_k : ∀ (s : ZMod (2 ^ L)) (r : ZMod (2 ^ (L - k))),
      g_k s = r ↔ s.val % 2 ^ (L - k) = r.val := by
    intro s r
    have hlt : s.val % 2 ^ (L - k) < 2 ^ (L - k) := Nat.mod_lt _ (pow_pos (by decide : 0 < 2) _)
    constructor
    · intro h; have hv := congrArg ZMod.val h; dsimp [g_k] at hv
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hv
    · intro h; apply ZMod.val_injective; dsimp [g_k]
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hfilt_k : ∀ r : ZMod (2 ^ (L - k)),
      Finset.univ.filter (fun x : ZMod (2 ^ L) => x.val % 2 ^ (L - k) = r.val) =
        Finset.univ.filter (fun x : ZMod (2 ^ L) => g_k x = r) := by
    intro r; ext x; simp [hg_k]
  simp_rw [hfilt_k]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdiv : 2 ^ (L - k - 1) ∣ 2 ^ (L - k) := Nat.pow_dvd_pow 2 (by omega)
    constructor
    · rintro ⟨r, hr1, hrk⟩
      have hvr : r.val = x.val % 2 ^ (L - k) := (hg_k x r).mp hrk |>.symm
      rw [hvr, Nat.mod_mod_of_dvd _ hdiv] at hr1
      exact hr1
    · intro hx
      refine ⟨g_k x, ?_, rfl⟩
      have hgx : (g_k x).val = x.val % 2 ^ (L - k) := ((hg_k x (g_k x)).mp rfl).symm
      rw [hgx, Nat.mod_mod_of_dvd _ hdiv]
      exact hx
  · intro r₁ _ r₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [Finset.mem_filter] at hx1 hx2
      exact hne (hx1.2.symm.trans hx2.2)

end CollatzAnalytic.LowPassFourierCore

/- APAF Bioinformatics | LowPassFourierCore.lean | Approved | 2026-12-10 -/
