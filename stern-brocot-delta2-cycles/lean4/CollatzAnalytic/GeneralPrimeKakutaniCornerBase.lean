/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore
import CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffCore

/-!
# General Odd-Prime Kakutani Corner Fixed Point & Geometric Lower Bounds (`#628` Base)

For every odd prime `p ≥ 3`, every level `r ≥ 1`, every step cap `A ≥ 1`, every real `s > 0`,
and every `c : ℤ` with `p ∤ c`:

1. **`primeCornerFixedPoint p r`:** Canonical representative of `-(p - 2)⁻¹ (mod p^r)`, well-defined
   since `Nat.Coprime (p - 2) p`. Proves `2 * y_* ≡ 1 (mod p)` (live in `⟨2⟩` for every odd prime,
   including `p = 7` where `y_*(7, 1) = 4 ∈ {1, 2, 4}`) and exact `a = 1` step invariance
   `(2 * (y_*(p, r) + j * p^r) - 1) / p ≡ y_*(p, r - 1) (mod p^(r - 1))`.
2. **Single-step and geometric corner lower bounds** for both untruncated (`#625`) and truncated
   (`#627`) stationary eigenweights, plus odd-`c` (`p ∤ c`) transport via conjugacy.
3. **Exact `A = 1` Dirac collapse:** `primeTruncKirchhoffWeight p 1 s 1 r (y_*(p, r)) = (p - 1) * p^(r - 1)`.
-/

namespace CollatzAnalytic.GeneralPrimeKakutaniCornerBase

open scoped BigOperators
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore
open CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffBase
open CollatzAnalytic.GeneralPrimeTruncatedNilpotencyBase

/-! ## 1. Universal `a = 1` Live Fixed Point `y_*(p, r) = -(p - 2)⁻¹ (mod p^r)` -/

/-- Canonical representative in `{0, ..., p^r - 1}` of `-(p - 2)⁻¹ (mod p^r)`. -/
noncomputable def primeCornerFixedPoint (p r : ℕ) : ℕ :=
  (-(((p - 2 : ℕ) : ZMod (p ^ r))⁻¹)).val

/-- Untruncated corner step factor `α_p(s) = p * (1 - 2^(-s))`. -/
noncomputable def primeCornerFactor (p : ℕ) (s : ℝ) : ℝ :=
  (p : ℝ) * (1 - (2 : ℝ) ^ (-s))

/-- Truncated corner step factor `α_{p, A}(s) = p * (1 - 2^(-s)) / (1 - 2^(-s * A))`. -/
noncomputable def primeTruncCornerFactor (p A : ℕ) (s : ℝ) : ℝ :=
  (p : ℝ) * (1 - (2 : ℝ) ^ (-s)) / (1 - (2 : ℝ) ^ (-(s * (A : ℝ))))

lemma coprime_sub_two_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    Nat.Coprime (p - 2) p := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hd
  have hlt : p - 2 < p := by omega
  have hpos : 0 < p - 2 := by omega
  exact absurd (Nat.le_of_dvd hpos hd) (by omega)

lemma isUnit_sub_two_zmod_pow {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (r : ℕ) :
    IsUnit ((p - 2 : ℕ) : ZMod (p ^ r)) :=
  (ZMod.isUnit_iff_coprime (p - 2) (p ^ r)).mpr ((coprime_sub_two_prime hp hp2).pow_right r)

lemma primeCornerFixedPoint_lt {p : ℕ} (hp : Nat.Prime p) (r : ℕ) :
    primeCornerFixedPoint p r < p ^ r := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.pos.ne'⟩
  exact ZMod.val_lt _

lemma primeCornerFixedPoint_eq_zmod {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (r : ℕ) :
    ((p - 2 : ℕ) : ZMod (p ^ r)) * (primeCornerFixedPoint p r : ZMod (p ^ r)) = -1 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.pos.ne'⟩
  unfold primeCornerFixedPoint
  rw [ZMod.natCast_zmod_val, mul_neg, ZMod.mul_inv_of_unit _ (isUnit_sub_two_zmod_pow hp hp2 r)]

lemma primeCornerFixedPoint_fixed_int {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (r : ℕ) :
    ((p : ℤ) ^ r) ∣ (2 * (primeCornerFixedPoint p r : ℤ) - 1 - (p : ℤ) * (primeCornerFixedPoint p r : ℤ)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hz := primeCornerFixedPoint_eq_zmod hp hp2 r
  have hsub : (((p : ℤ) - 2) * (primeCornerFixedPoint p r : ℤ) + 1 : ℤ) =
      -(2 * (primeCornerFixedPoint p r : ℤ) - 1 - (p : ℤ) * (primeCornerFixedPoint p r : ℤ)) := by ring
  have hcast : ((((p - 2 : ℕ) : ZMod (p ^ r)) * (primeCornerFixedPoint p r : ZMod (p ^ r)) + 1) : ZMod (p ^ r)) = 0 := by
    rw [hz]; ring
  have hz_int : ((((p : ℤ) - 2) * (primeCornerFixedPoint p r : ℤ) + 1 : ℤ) : ZMod (p ^ r)) = 0 := by
    have hnat : ((p - 2 : ℕ) : ZMod (p ^ r)) = ((p : ℤ) - 2 : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 2 ≤ p)]; rfl
    simpa [hnat] using hcast
  have hdvd : ((p ^ r : ℕ) : ℤ) ∣ (((p : ℤ) - 2) * (primeCornerFixedPoint p r : ℤ) + 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ r)).mp hz_int
  rw [hsub, dvd_neg] at hdvd
  simpa using hdvd

lemma primeCornerFixedPoint_two_mul_one {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) {r : ℕ} (hr : 1 ≤ r) :
    (2 : ZMod p) * (primeCornerFixedPoint p r : ZMod p) = 1 := by
  have hdvd_r := primeCornerFixedPoint_fixed_int hp hp2 r
  have hdvd_p : (p : ℤ) ∣ (2 * (primeCornerFixedPoint p r : ℤ) - 1 - (p : ℤ) * (primeCornerFixedPoint p r : ℤ)) :=
    (dvd_pow_self (p : ℤ) (by omega : r ≠ 0)).trans hdvd_r
  have h0 : ((2 * (primeCornerFixedPoint p r : ℤ) - 1 - (p : ℤ) * (primeCornerFixedPoint p r : ℤ) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_p
  push_cast at h0
  rw [ZMod.natCast_self, zero_mul, sub_zero, sub_eq_zero] at h0
  exact h0

lemma primeCornerFixedPoint_mem_primeCoprimeClasses {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {r : ℕ} (hr : 1 ≤ r) :
    primeCornerFixedPoint p r ∈ primeCoprimeClasses p r := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  refine mem_primeCoprimeClasses_iff.mpr ⟨primeCornerFixedPoint_lt hp r, ?_⟩
  intro h0
  have hz0 : (primeCornerFixedPoint p r : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero h0)
  have h1 := primeCornerFixedPoint_two_mul_one hp hp2 hr
  rw [hz0, mul_zero] at h1
  exact zero_ne_one h1

lemma primeCornerFixedPoint_step_one {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {r : ℕ} (hr : 2 ≤ r) (j : ℕ) :
    let num : ℤ := (2 : ℤ) ^ 1 * ((primeCornerFixedPoint p r : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - 1
    num % (p : ℤ) = 0 ∧
      (intModPrimePow p r (num / (p : ℤ))) % p ≠ 0 ∧
      intModPrimePow p r (num / (p : ℤ)) % p ^ (r - 1) = primeCornerFixedPoint p (r - 1) := by
  intro num
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hdvd_r := primeCornerFixedPoint_fixed_int hp hp2 r
  obtain ⟨k, hk⟩ := hdvd_r
  have hQ_eq : (p : ℤ) ^ r = (p : ℤ) * (p : ℤ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hnum_eq : num = (p : ℤ) * ((primeCornerFixedPoint p r : ℤ) +
      (k + 2 * (j : ℤ)) * (p : ℤ) ^ (r - 1)) := by
    dsimp only [num]; rw [pow_one]
    have h2y : 2 * (primeCornerFixedPoint p r : ℤ) - 1 =
        (p : ℤ) * (primeCornerFixedPoint p r : ℤ) + (p : ℤ) ^ r * k := by linarith
    rw [hQ_eq] at h2y ⊢; linarith
  have hmod0 : num % (p : ℤ) = 0 := by rw [hnum_eq, Int.mul_emod_right]
  have hdiv : num / (p : ℤ) =
      (primeCornerFixedPoint p r : ℤ) + (k + 2 * (j : ℤ)) * (p : ℤ) ^ (r - 1) := by
    rw [hnum_eq, Int.mul_ediv_cancel_left _ hpZ_pos.ne']
  have hmod_prev : intModPrimePow p r (num / (p : ℤ)) % p ^ (r - 1) =
      primeCornerFixedPoint p (r - 1) := by
    rw [intModPrimePow_mod_eq hp.pos (by omega : r - 1 ≤ r), hdiv, intModPrimePow_add_mul]
    have hmod_fp : intModPrimePow p (r - 1) (primeCornerFixedPoint p r : ℤ) =
        primeCornerFixedPoint p (r - 1) := by
      have : NeZero (p ^ (r - 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      have hcast : ((primeCornerFixedPoint p r : ℤ) : ZMod (p ^ (r - 1))) =
          (primeCornerFixedPoint p (r - 1) : ZMod (p ^ (r - 1))) := by
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hmul : ((p - 2 : ℕ) : ZMod (p ^ (r - 1))) *
            ((primeCornerFixedPoint p r : ℤ) : ZMod (p ^ (r - 1))) =
            ((p - 2 : ℕ) : ZMod (p ^ (r - 1))) *
            (primeCornerFixedPoint p (r - 1) : ZMod (p ^ (r - 1))) := by
          rw [primeCornerFixedPoint_eq_zmod hp hp2 (r - 1)]
          have hd : ((p : ℤ) ^ (r - 1)) ∣
              (2 * (primeCornerFixedPoint p r : ℤ) - 1 - (p : ℤ) * (primeCornerFixedPoint p r : ℤ)) :=
            (pow_dvd_pow (p : ℤ) (by omega : r - 1 ≤ r)).trans ⟨k, hk⟩
          have hz0 : ((2 * (primeCornerFixedPoint p r : ℤ) - 1 -
              (p : ℤ) * (primeCornerFixedPoint p r : ℤ) : ℤ) : ZMod (p ^ (r - 1))) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (r - 1))).mpr (by simpa using hd)
          have hnat : ((p - 2 : ℕ) : ZMod (p ^ (r - 1))) = ((p : ℤ) - 2 : ℤ) := by
            push_cast [Nat.cast_sub (by omega : 2 ≤ p)]; rfl
          rw [hnat]; push_cast at hz0 ⊢; linear_combination -hz0
        exact (isUnit_sub_two_zmod_pow hp hp2 (r - 1)).mul_left_cancel hmul
      have hval := congrArg ZMod.val hcast
      have h2 : (primeCornerFixedPoint p r % p ^ (r - 1)) = primeCornerFixedPoint p (r - 1) := by
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (primeCornerFixedPoint_lt hp (r - 1))] using hval
      unfold intModPrimePow
      rw [← Int.natCast_pow, ← Int.natCast_emod, Int.toNat_natCast, h2]
    exact hmod_fp
  have hnd : intModPrimePow p r (num / (p : ℤ)) % p ≠ 0 := by
    have h1 : intModPrimePow p r (num / (p : ℤ)) % p =
        (intModPrimePow p r (num / (p : ℤ)) % p ^ (r - 1)) % p :=
      (Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : r - 1 ≠ 0))).symm
    rw [h1, hmod_prev]
    exact (mem_primeCoprimeClasses_iff.mp
      (primeCornerFixedPoint_mem_primeCoprimeClasses hp hp2 (by omega : 1 ≤ r - 1))).2
  exact ⟨hmod0, hnd, hmod_prev⟩

/-! ## 2. Base Positivity, Non-Negativity, & Corner Geometric Lower Bounds -/

lemma primeKirchhoffOp_nonneg {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ} {r : ℕ}
    (hs : 0 < s) {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (y : ℕ) :
    0 ≤ primeKirchhoffOp p c s r f y := by
  have hP : 1 ≤ (p - 1) * p ^ r :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos r)
  unfold primeKirchhoffOp; dsimp only
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun a _ => ?_)
  split_ifs
  · exact mul_nonneg (primeStepWeight_pos hp.pos hs hP).le (hf _)
  · exact le_rfl

lemma primeKirchhoffWeight_nonneg {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ} {r : ℕ}
    (hs : 0 < s) (y : ℕ) :
    0 ≤ primeKirchhoffWeight p c s r y := by
  unfold primeKirchhoffWeight
  refine mul_nonneg (pow_nonneg (inv_nonneg.mpr (primeKirchhoffEigenval_pos hp.pos hs).le) _) ?_
  have hiter : ∀ n : ℕ, ∀ f : ℕ → ℝ, (∀ x, 0 ≤ f x) →
      ∀ z, 0 ≤ ((primeKirchhoffOp p c s r)^[n] f) z := fun n => by
    induction n with
    | zero => intro f hf z; exact hf z
    | succ m ih =>
        intro f hf z; rw [Function.iterate_succ_apply']
        exact primeKirchhoffOp_nonneg hp hs (ih f hf) z
  exact hiter r (fun _ => 1) (fun _ => by norm_num) y

lemma primeTruncKirchhoffOp_nonneg {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ} {A r : ℕ}
    {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (y : ℕ) :
    0 ≤ primeTruncKirchhoffOp p c s A r f y := by
  unfold primeTruncKirchhoffOp; dsimp only
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun a _ => ?_)
  split_ifs
  · exact mul_nonneg (primeTruncStepWeight_pos hp.pos s a).le (hf _)
  · exact le_rfl

lemma primeTruncKirchhoffWeight_nonneg {p : ℕ} (hp : Nat.Prime p) {c : ℤ} {s : ℝ} {A r : ℕ}
    (hA : 1 ≤ A) (hs : 0 < s) (y : ℕ) :
    0 ≤ primeTruncKirchhoffWeight p c s A r y := by
  unfold primeTruncKirchhoffWeight
  refine mul_nonneg (pow_nonneg (inv_nonneg.mpr (primeTruncKirchhoffEigenval_pos hp.pos hA hs).le) _) ?_
  have hiter : ∀ n : ℕ, ∀ f : ℕ → ℝ, (∀ x, 0 ≤ f x) →
      ∀ z, 0 ≤ ((primeTruncKirchhoffOp p c s A r)^[n] f) z := fun n => by
    induction n with
    | zero => intro f hf z; exact hf z
    | succ m ih =>
        intro f hf z; rw [Function.iterate_succ_apply']
        exact primeTruncKirchhoffOp_nonneg hp (ih f hf) z
  exact hiter r (fun _ => 1) (fun _ => by norm_num) y

lemma primeKirchhoffWeight_corner_one_pos {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {s : ℝ} (hs : 0 < s) :
    0 < primeKirchhoffWeight p 1 s 1 (primeCornerFixedPoint p 1) := by
  rw [primeKirchhoffWeight_one_pos_one hp hp2 hs]
  have hp1 : (0 : ℝ) < (p - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have h2s : 0 < (2 : ℝ) ^ s - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs)
  refine mul_pos (mul_pos hp1 h2s) ?_
  unfold primeCosetWeight
  have hlive : primeCornerFixedPoint p 1 % p ≠ 0 ∧
      ∃ a₀ ∈ Finset.Icc 1 (twoPowOrder p hp hp2),
        (2 : ZMod p) ^ a₀ * (primeCornerFixedPoint p 1 : ZMod p) = 1 :=
    ⟨(mem_primeCoprimeClasses_iff.mp (primeCornerFixedPoint_mem_primeCoprimeClasses hp hp2 le_rfl)).2,
     1, Finset.mem_Icc.mpr ⟨le_rfl, (two_zmod_unit_order_pos_dvd hp hp2).1⟩,
     by simpa only [pow_one] using primeCornerFixedPoint_two_mul_one hp hp2 le_rfl⟩
  rw [dite_eq_left hlive]
  have hd_pos : 1 ≤ twoPowOrder p hp hp2 := (two_zmod_unit_order_pos_dvd hp hp2).1
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast hd_pos))))

lemma primeTruncKirchhoffWeight_corner_one_pos {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {A : ℕ} (hA : 1 ≤ A) {s : ℝ} (hs : 0 < s) :
    0 < primeTruncKirchhoffWeight p 1 s A 1 (primeCornerFixedPoint p 1) := by
  rw [primeTruncKirchhoffWeight_one_pos_one hp hp2 A hs]
  have hp1 : (0 : ℝ) < (p - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have h2s : 0 < (2 : ℝ) ^ s - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs)
  have h2A : 0 < 1 - (2 : ℝ) ^ (-(s * (A : ℝ))) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀
      (Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast hA))))
  refine mul_pos (div_pos (mul_pos hp1 h2s) h2A) ?_
  unfold primeTruncCosetWeight
  have hnd := (mem_primeCoprimeClasses_iff.mp
    (primeCornerFixedPoint_mem_primeCoprimeClasses hp hp2 le_rfl)).2
  rw [ite_eq_left hnd]
  have hhit : (2 : ZMod p) ^ 1 * (primeCornerFixedPoint p 1 : ZMod p) = 1 := by
    simpa only [pow_one] using primeCornerFixedPoint_two_mul_one hp hp2 le_rfl
  have hle := Finset.single_le_sum
    (f := fun a : ℕ => if (2 : ZMod p) ^ a * (primeCornerFixedPoint p 1 : ZMod p) = 1 then
        (2 : ℝ) ^ (-(s * (a : ℝ))) else 0)
    (fun a _ => by split_ifs <;> positivity)
    (Finset.mem_Icc.mpr ⟨le_rfl, hA⟩)
  simp only [hhit, ↓reduceIte] at hle
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hle

private lemma primeStepWeight_one_ge {p : ℕ} (hp : Nat.Prime p) {s : ℝ} (hs : 0 < s) {P : ℕ} (hP : 1 ≤ P) :
    (p : ℝ) ^ s * (2 : ℝ) ^ (-s) ≤ primeStepWeight p s P 1 := by
  set X : ℝ := (2 : ℝ) ^ (s * (P : ℝ))
  have hX_gt : (1 : ℝ) < X := Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast hP))
  have hnum_w : (2 : ℝ) ^ (s * ((P - 1 : ℕ) : ℝ)) = X * (2 : ℝ) ^ (-s) := by
    have : s * ((P - 1 : ℕ) : ℝ) = s * (P : ℝ) + (-s) := by
      rw [Nat.cast_sub hP, Nat.cast_one]; ring
    rw [this, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  unfold primeStepWeight
  rw [hnum_w]
  have hratio : (1 : ℝ) ≤ X / (X - 1) := (one_le_div (sub_pos.mpr hX_gt)).mpr (by linarith)
  calc (p : ℝ) ^ s * (2 : ℝ) ^ (-s)
      = (p : ℝ) ^ s * (2 : ℝ) ^ (-s) * 1 := by ring
    _ ≤ (p : ℝ) ^ s * (2 : ℝ) ^ (-s) * (X / (X - 1)) :=
        mul_le_mul_of_nonneg_left hratio (mul_nonneg (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _).le
          (Real.rpow_pos_of_pos (by norm_num) _).le)
    _ = (p : ℝ) ^ s * (X * (2 : ℝ) ^ (-s)) / (X - 1) := by ring

private lemma primeKirchhoffWeight_mod_eq_local (p : ℕ) (c : ℤ) (s : ℝ) {r : ℕ} (hr : 1 ≤ r)
    (y : ℕ) :
    primeKirchhoffWeight p c s r (y % p ^ r) = primeKirchhoffWeight p c s r y := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  unfold primeKirchhoffWeight; rw [Function.iterate_succ_apply', primeKirchhoffOp_mod_eq]

private lemma primeKirchhoffWeight_fixed_local {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (y : ℕ) :
    primeKirchhoffOp p c s r (primeKirchhoffWeight p c s r) y =
      primeKirchhoffEigenval p s * primeKirchhoffWeight p c s r y := by
  have hcomm : ((primeKirchhoffOp p c s r)^[r] (primeKirchhoffOp p c s r (fun _ => 1))) y =
      primeKirchhoffOp p c s r ((primeKirchhoffOp p c s r)^[r] (fun _ => 1)) y := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  have hrk := primeKirchhoffOp_iterate_r_eq_rank_one hp hp2 hs hc hr
    (primeKirchhoffOp p c s r (fun _ => 1)) y
  have hm1 : primeCoprimeMean p r (primeKirchhoffOp p c s r (fun _ => 1)) =
      primeKirchhoffEigenval p s := by
    rw [primeKirchhoffOp_preserves_mean_scaled hp hp2 hs hc hr]
    have hne : ((primeCoprimeClasses p r).card : ℝ) ≠ 0 := by
      rw [primeCoprimeClasses_card hp hr]
      exact_mod_cast (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)).ne'
    simp [primeCoprimeMean, Finset.sum_const, nsmul_eq_mul, hne]
  rw [hm1] at hrk
  have hne : (primeKirchhoffEigenval p s) ^ r ≠ 0 :=
    pow_ne_zero _ (primeKirchhoffEigenval_pos hp.pos hs).ne'
  have hw_def : primeKirchhoffWeight p c s r y =
      (primeKirchhoffEigenval p s ^ r)⁻¹ * ((primeKirchhoffOp p c s r)^[r] (fun _ => 1) y) := by
    unfold primeKirchhoffWeight; rw [inv_pow]
  unfold primeKirchhoffWeight; rw [primeKirchhoffOp_smul, ← hcomm, hrk, inv_pow, hw_def]
  field_simp [hne]

private lemma primeKirchhoffWeight_primeFibreAvg_local {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) (y : ℕ) :
    primeFibreAvg p (r + 1) (primeKirchhoffWeight p c s (r + 1)) y =
      primeKirchhoffWeight p c s r y := by
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have h1 : primeFibreAvg p (r + 1) (fun _ => (1 : ℝ)) = fun _ => 1 := by
    funext x; unfold primeFibreAvg; simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hp_ne]
  have hiter_comm : ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ x : ℕ,
      primeFibreAvg p (r + 1) ((primeKirchhoffOp p c s (r + 1))^[n] f) x =
        ((primeKirchhoffOp p c s r)^[n] (primeFibreAvg p (r + 1) f)) x := fun n => by
    induction n with
    | zero => intro f x; rfl
    | succ m ih =>
        intro f x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          primeFibreAvg_primeKirchhoffOp_eq hp hp2 hs (by omega : 2 ≤ r + 1)]
        exact (congr_fun (congr_arg (primeKirchhoffOp p c s r) (funext (ih f))) x)
  have hiter : ((primeKirchhoffOp p c s r)^[r + 1] (fun _ => 1)) y =
      primeKirchhoffEigenval p s * ((primeKirchhoffOp p c s r)^[r] (fun _ => 1)) y := by
    rw [Function.iterate_succ_apply']
    have hfix := primeKirchhoffWeight_fixed_local hp hp2 hs hr hc y
    unfold primeKirchhoffWeight at hfix; rw [primeKirchhoffOp_smul] at hfix
    have hmul := congr_arg ((primeKirchhoffEigenval p s) ^ r * ·) hfix
    have hne : (primeKirchhoffEigenval p s) ^ r ≠ 0 :=
      pow_ne_zero _ (primeKirchhoffEigenval_pos hp.pos hs).ne'
    simp only [inv_pow] at hmul; field_simp [hne] at hmul; linarith only [hmul]
  have hne : primeKirchhoffEigenval p s ≠ 0 := (primeKirchhoffEigenval_pos hp.pos hs).ne'
  unfold primeKirchhoffWeight
  rw [primeFibreAvg_smul, hiter_comm (r + 1) (fun _ => 1) y, h1, hiter, pow_succ]
  field_simp [hne]

/-- **Single-Step Untruncated Corner Lower Bound (`∀` odd prime `p`, `s > 0`, `r ≥ 2`).** -/
lemma primeKirchhoffWeight_corner_step_lower {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {s : ℝ} (hs : 0 < s) {r : ℕ} (hr : 2 ≤ r) :
    primeCornerFactor p s * primeKirchhoffWeight p 1 s (r - 1) (primeCornerFixedPoint p (r - 1)) ≤
      primeKirchhoffWeight p 1 s r (primeCornerFixedPoint p r) := by
  have hP : 1 ≤ (p - 1) * p ^ r :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos r)
  have hc1 : (1 : ℤ) % (p : ℤ) ≠ 0 := by
    rw [Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp.one_lt)]; norm_num
  have hfix := primeKirchhoffWeight_fixed_local hp hp2 hs (by omega : 1 ≤ r) hc1
    (primeCornerFixedPoint p r)
  have hproj : primeKirchhoffOp p 1 s r (primeKirchhoffWeight p 1 s r) (primeCornerFixedPoint p r) =
      primeKirchhoffOp p 1 s r (primeKirchhoffWeight p 1 s (r - 1)) (primeCornerFixedPoint p r) := by
    rw [primeKirchhoffOp_eq_of_primeFibreAvg hp hp2 hr]
    congr 1; funext x
    have hf := primeKirchhoffWeight_primeFibreAvg_local hp hp2 hs (r := r - 1) (by omega : 1 ≤ r - 1) hc1 x
    simpa only [show r - 1 + 1 = r by omega] using hf
  have hmod_y : primeCornerFixedPoint p r % p ^ r = primeCornerFixedPoint p r :=
    Nat.mod_eq_of_lt (primeCornerFixedPoint_lt hp r)
  have hsingle_j : ∀ j ∈ Finset.range p,
      primeStepWeight p s ((p - 1) * p ^ r) 1 *
        primeKirchhoffWeight p 1 s (r - 1) (primeCornerFixedPoint p (r - 1)) ≤
      ∑ a ∈ Finset.Icc 1 ((p - 1) * p ^ r),
        let num : ℤ := (2 : ℤ) ^ a * ((primeCornerFixedPoint p r : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - 1
        if num % (p : ℤ) = 0 ∧ (intModPrimePow p r (num / (p : ℤ))) % p ≠ 0 then
          primeStepWeight p s ((p - 1) * p ^ r) a *
            primeKirchhoffWeight p 1 s (r - 1) (intModPrimePow p r (num / (p : ℤ)))
        else 0 := by
    intro j _
    obtain ⟨h0, hnd, hmp⟩ := primeCornerFixedPoint_step_one hp hp2 hr j
    have hle := Finset.single_le_sum
      (f := fun a =>
        let num : ℤ := (2 : ℤ) ^ a * ((primeCornerFixedPoint p r : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - 1
        if num % (p : ℤ) = 0 ∧ (intModPrimePow p r (num / (p : ℤ))) % p ≠ 0 then
          primeStepWeight p s ((p - 1) * p ^ r) a *
            primeKirchhoffWeight p 1 s (r - 1) (intModPrimePow p r (num / (p : ℤ)))
        else 0)
      (fun a _ => by
        dsimp only
        split_ifs
        · exact mul_nonneg (primeStepWeight_pos hp.pos hs hP).le
            (primeKirchhoffWeight_nonneg hp hs _)
        · exact le_rfl)
      (Finset.mem_Icc.mpr ⟨le_rfl, hP⟩)
    dsimp only at hle
    have hstep : primeStepWeight p s ((p - 1) * p ^ r) 1 *
        primeKirchhoffWeight p 1 s (r - 1) (primeCornerFixedPoint p (r - 1)) =
      (if ((2 : ℤ) ^ 1 * ((primeCornerFixedPoint p r : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - 1) % (p : ℤ) = 0 ∧
          intModPrimePow p r (((2 : ℤ) ^ 1 * ((primeCornerFixedPoint p r : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - 1) / (p : ℤ)) % p ≠ 0 then
        primeStepWeight p s ((p - 1) * p ^ r) 1 *
          primeKirchhoffWeight p 1 s (r - 1)
            (intModPrimePow p r (((2 : ℤ) ^ 1 * ((primeCornerFixedPoint p r : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - 1) / (p : ℤ)))
      else 0) := by
      split_ifs with hc
      · rw [← primeKirchhoffWeight_mod_eq_local p 1 s (by omega : 1 ≤ r - 1) (intModPrimePow p r _), hmp]
      · exfalso; exact hc ⟨h0, hnd⟩
    exact hstep.trans_le hle
  have hsum_lb : primeStepWeight p s ((p - 1) * p ^ r) 1 *
        primeKirchhoffWeight p 1 s (r - 1) (primeCornerFixedPoint p (r - 1)) ≤
      primeKirchhoffOp p 1 s r (primeKirchhoffWeight p 1 s (r - 1)) (primeCornerFixedPoint p r) := by
    unfold primeKirchhoffOp; dsimp only; rw [hmod_y]
    have htot := Finset.sum_le_sum hsingle_j
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htot
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    calc primeStepWeight p s ((p - 1) * p ^ r) 1 *
            primeKirchhoffWeight p 1 s (r - 1) (primeCornerFixedPoint p (r - 1))
        = (1 / (p : ℝ)) * ((p : ℝ) * (primeStepWeight p s ((p - 1) * p ^ r) 1 *
            primeKirchhoffWeight p 1 s (r - 1) (primeCornerFixedPoint p (r - 1)))) := by
          field_simp [hp_ne]
      _ ≤ _ := mul_le_mul_of_nonneg_left htot (by positivity)
  have hfac : primeKirchhoffEigenval p s * primeCornerFactor p s = (p : ℝ) ^ s * (2 : ℝ) ^ (-s) := by
    unfold primeKirchhoffEigenval primeCornerFactor
    have h2s_pos : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
    have h2s_gt : (1 : ℝ) < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs
    have hps : (p : ℝ) ^ (s - 1) * (p : ℝ) = (p : ℝ) ^ s := by
      calc (p : ℝ) ^ (s - 1) * (p : ℝ)
          = (p : ℝ) ^ (s - 1) * (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (p : ℝ) ^ ((s - 1) + 1) := (Real.rpow_add (by exact_mod_cast hp.pos) _ _).symm
        _ = (p : ℝ) ^ s := by ring_nf
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [h2s_pos.ne', (sub_pos.mpr h2s_gt).ne']
    linarith [hps]
  have hw_nn := primeKirchhoffWeight_nonneg hp (c := 1) hs (r := r - 1)
    (primeCornerFixedPoint p (r - 1))
  have hchain : primeKirchhoffEigenval p s *
        (primeCornerFactor p s * primeKirchhoffWeight p 1 s (r - 1) (primeCornerFixedPoint p (r - 1))) ≤
      primeKirchhoffEigenval p s * primeKirchhoffWeight p 1 s r (primeCornerFixedPoint p r) := by
    calc primeKirchhoffEigenval p s *
            (primeCornerFactor p s * primeKirchhoffWeight p 1 s (r - 1) (primeCornerFixedPoint p (r - 1)))
        = (primeKirchhoffEigenval p s * primeCornerFactor p s) *
            primeKirchhoffWeight p 1 s (r - 1) (primeCornerFixedPoint p (r - 1)) := by ring
      _ = (p : ℝ) ^ s * (2 : ℝ) ^ (-s) *
            primeKirchhoffWeight p 1 s (r - 1) (primeCornerFixedPoint p (r - 1)) := by rw [hfac]
      _ ≤ primeStepWeight p s ((p - 1) * p ^ r) 1 *
            primeKirchhoffWeight p 1 s (r - 1) (primeCornerFixedPoint p (r - 1)) :=
          mul_le_mul_of_nonneg_right (primeStepWeight_one_ge hp hs hP) hw_nn
      _ ≤ primeKirchhoffOp p 1 s r (primeKirchhoffWeight p 1 s (r - 1)) (primeCornerFixedPoint p r) := hsum_lb
      _ = primeKirchhoffOp p 1 s r (primeKirchhoffWeight p 1 s r) (primeCornerFixedPoint p r) := hproj.symm
      _ = primeKirchhoffEigenval p s * primeKirchhoffWeight p 1 s r (primeCornerFixedPoint p r) := hfix
  exact le_of_mul_le_mul_left hchain (primeKirchhoffEigenval_pos hp.pos hs)

/-- **Single-Step Truncated Corner Lower Bound (`∀` odd prime `p`, `A ≥ 1`, `s > 0`, `r ≥ 2`).** -/
lemma primeTruncKirchhoffWeight_corner_step_lower {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {A : ℕ} (hA : 1 ≤ A) {s : ℝ} (hs : 0 < s) {r : ℕ} (hr : 2 ≤ r) :
    primeTruncCornerFactor p A s *
        primeTruncKirchhoffWeight p 1 s A (r - 1) (primeCornerFixedPoint p (r - 1)) ≤
      primeTruncKirchhoffWeight p 1 s A r (primeCornerFixedPoint p r) := by
  have hc1 : (1 : ℤ) % (p : ℤ) ≠ 0 := by
    rw [Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp.one_lt)]; norm_num
  have hfix := primeTruncKirchhoffWeight_fixed hp hp2 hA hs (by omega : 1 ≤ r) hc1
    (primeCornerFixedPoint p r)
  have hproj : primeTruncKirchhoffOp p 1 s A r (primeTruncKirchhoffWeight p 1 s A r) (primeCornerFixedPoint p r) =
      primeTruncKirchhoffOp p 1 s A r (primeTruncKirchhoffWeight p 1 s A (r - 1)) (primeCornerFixedPoint p r) := by
    rw [primeTruncKirchhoffOp_eq_of_primeFibreAvg hp hp2 hr]
    congr 1; funext x
    have hf := primeTruncKirchhoffWeight_primeFibreAvg hp hp2 hA hs (r := r - 1) (by omega : 1 ≤ r - 1) hc1 x
    simpa only [show r - 1 + 1 = r by omega] using hf
  have hmod_y : primeCornerFixedPoint p r % p ^ r = primeCornerFixedPoint p r :=
    Nat.mod_eq_of_lt (primeCornerFixedPoint_lt hp r)
  have hsingle_j : ∀ j ∈ Finset.range p,
      primeTruncStepWeight p s 1 *
        primeTruncKirchhoffWeight p 1 s A (r - 1) (primeCornerFixedPoint p (r - 1)) ≤
      ∑ a ∈ Finset.Icc 1 A,
        let num : ℤ := (2 : ℤ) ^ a * ((primeCornerFixedPoint p r : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - 1
        if num % (p : ℤ) = 0 ∧ (intModPrimePow p r (num / (p : ℤ))) % p ≠ 0 then
          primeTruncStepWeight p s a *
            primeTruncKirchhoffWeight p 1 s A (r - 1) (intModPrimePow p r (num / (p : ℤ)))
        else 0 := by
    intro j _
    obtain ⟨h0, hnd, hmp⟩ := primeCornerFixedPoint_step_one hp hp2 hr j
    have hle := Finset.single_le_sum
      (f := fun a =>
        let num : ℤ := (2 : ℤ) ^ a * ((primeCornerFixedPoint p r : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - 1
        if num % (p : ℤ) = 0 ∧ (intModPrimePow p r (num / (p : ℤ))) % p ≠ 0 then
          primeTruncStepWeight p s a *
            primeTruncKirchhoffWeight p 1 s A (r - 1) (intModPrimePow p r (num / (p : ℤ)))
        else 0)
      (fun a _ => by
        dsimp only
        split_ifs
        · exact mul_nonneg (primeTruncStepWeight_pos hp.pos s a).le
            (primeTruncKirchhoffWeight_nonneg hp hA hs _)
        · exact le_rfl)
      (Finset.mem_Icc.mpr ⟨le_rfl, hA⟩)
    dsimp only at hle
    have hstep : primeTruncStepWeight p s 1 *
        primeTruncKirchhoffWeight p 1 s A (r - 1) (primeCornerFixedPoint p (r - 1)) =
      (if ((2 : ℤ) ^ 1 * ((primeCornerFixedPoint p r : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - 1) % (p : ℤ) = 0 ∧
          intModPrimePow p r (((2 : ℤ) ^ 1 * ((primeCornerFixedPoint p r : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - 1) / (p : ℤ)) % p ≠ 0 then
        primeTruncStepWeight p s 1 *
          primeTruncKirchhoffWeight p 1 s A (r - 1)
            (intModPrimePow p r (((2 : ℤ) ^ 1 * ((primeCornerFixedPoint p r : ℤ) + (j : ℤ) * (p : ℤ) ^ r) - 1) / (p : ℤ)))
      else 0) := by
      split_ifs with hc
      · rw [← primeTruncKirchhoffWeight_mod_eq p 1 s A (by omega : 1 ≤ r - 1) (intModPrimePow p r _), hmp]
      · exfalso; exact hc ⟨h0, hnd⟩
    exact hstep.trans_le hle
  have hsum_lb : primeTruncStepWeight p s 1 *
        primeTruncKirchhoffWeight p 1 s A (r - 1) (primeCornerFixedPoint p (r - 1)) ≤
      primeTruncKirchhoffOp p 1 s A r (primeTruncKirchhoffWeight p 1 s A (r - 1)) (primeCornerFixedPoint p r) := by
    unfold primeTruncKirchhoffOp; dsimp only; rw [hmod_y]
    have htot := Finset.sum_le_sum hsingle_j
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htot
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    calc primeTruncStepWeight p s 1 *
            primeTruncKirchhoffWeight p 1 s A (r - 1) (primeCornerFixedPoint p (r - 1))
        = (1 / (p : ℝ)) * ((p : ℝ) * (primeTruncStepWeight p s 1 *
            primeTruncKirchhoffWeight p 1 s A (r - 1) (primeCornerFixedPoint p (r - 1)))) := by
          field_simp [hp_ne]
      _ ≤ _ := mul_le_mul_of_nonneg_left htot (by positivity)
  have hfac : primeTruncKirchhoffEigenval p A s * primeTruncCornerFactor p A s =
      primeTruncStepWeight p s 1 := by
    unfold primeTruncKirchhoffEigenval primeTruncCornerFactor primeTruncStepWeight
    have h2s_pos : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
    have h2s_gt : (1 : ℝ) < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs
    have h2A_lt : (2 : ℝ) ^ (-(s * (A : ℝ))) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast hA)))
    have hps : (p : ℝ) ^ (s - 1) * (p : ℝ) = (p : ℝ) ^ s := by
      calc (p : ℝ) ^ (s - 1) * (p : ℝ)
          = (p : ℝ) ^ (s - 1) * (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (p : ℝ) ^ ((s - 1) + 1) := (Real.rpow_add (by exact_mod_cast hp.pos) _ _).symm
        _ = (p : ℝ) ^ s := by ring_nf
    have h1mA_ne : 1 - (2 : ℝ) ^ (-(s * (A : ℝ))) ≠ 0 := (sub_pos.mpr h2A_lt).ne'
    have h1ms : 1 - (2 : ℝ) ^ (-s) = ((2 : ℝ) ^ s - 1) * (2 : ℝ) ^ (-s) := by
      rw [sub_mul, one_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
    rw [show -(s * ((1 : ℕ) : ℝ)) = -s by simp, h1ms]
    field_simp [(sub_pos.mpr h2s_gt).ne', h1mA_ne]
    rw [← hps]
  have hchain : primeTruncKirchhoffEigenval p A s *
        (primeTruncCornerFactor p A s *
          primeTruncKirchhoffWeight p 1 s A (r - 1) (primeCornerFixedPoint p (r - 1))) ≤
      primeTruncKirchhoffEigenval p A s *
        primeTruncKirchhoffWeight p 1 s A r (primeCornerFixedPoint p r) := by
    calc primeTruncKirchhoffEigenval p A s *
            (primeTruncCornerFactor p A s *
              primeTruncKirchhoffWeight p 1 s A (r - 1) (primeCornerFixedPoint p (r - 1)))
        = (primeTruncKirchhoffEigenval p A s * primeTruncCornerFactor p A s) *
            primeTruncKirchhoffWeight p 1 s A (r - 1) (primeCornerFixedPoint p (r - 1)) := by ring
      _ = primeTruncStepWeight p s 1 *
            primeTruncKirchhoffWeight p 1 s A (r - 1) (primeCornerFixedPoint p (r - 1)) := by rw [hfac]
      _ ≤ _ := hsum_lb
      _ = _ := hproj.symm
      _ = _ := hfix
  exact le_of_mul_le_mul_left hchain (primeTruncKirchhoffEigenval_pos hp.pos hA hs)

/-! ## 3. Geometric Induction (`∀ c, p ∤ c`) & Exact `A = 1` Dirac Collapse -/

theorem primeKirchhoffWeight_corner_geom_lower_all_c {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) :
    primeKirchhoffWeight p 1 s 1 (primeCornerFixedPoint p 1) * (primeCornerFactor p s) ^ (r - 1) ≤
      primeKirchhoffWeight p c s r (mulModPrimePow p c r (primeCornerFixedPoint p r)) := by
  rw [primeKirchhoffWeight_odd_c_conjugacy hp hr hc]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction m with
  | zero => simp
  | succ n ih =>
      have hα_nn : 0 ≤ primeCornerFactor p s := by
        unfold primeCornerFactor
        have hlt : (2 : ℝ) ^ (-s) < 1 := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hs)
        exact mul_nonneg (by exact_mod_cast hp.pos.le) (by linarith)
      have h1 : primeKirchhoffWeight p 1 s 1 (primeCornerFixedPoint p 1) *
            (primeCornerFactor p s) ^ (n + 1) =
          primeCornerFactor p s * (primeKirchhoffWeight p 1 s 1 (primeCornerFixedPoint p 1) *
            (primeCornerFactor p s) ^ n) := by rw [pow_succ]; ring
      exact h1.trans_le ((mul_le_mul_of_nonneg_left ih hα_nn).trans
        (by simpa [Nat.add_sub_cancel] using primeKirchhoffWeight_corner_step_lower hp hp2 hs (by omega : 2 ≤ n + 2)))

theorem primeTruncKirchhoffWeight_corner_geom_lower_all_c {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {c : ℤ} {s : ℝ} {A r : ℕ} (hA : 1 ≤ A) (hs : 0 < s) (hr : 1 ≤ r) (hc : c % (p : ℤ) ≠ 0) :
    primeTruncKirchhoffWeight p 1 s A 1 (primeCornerFixedPoint p 1) *
        (primeTruncCornerFactor p A s) ^ (r - 1) ≤
      primeTruncKirchhoffWeight p c s A r (mulModPrimePow p c r (primeCornerFixedPoint p r)) := by
  rw [primeTruncKirchhoffWeight_odd_c_conjugacy hp hr hc]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction m with
  | zero => simp
  | succ n ih =>
      have hα_nn : 0 ≤ primeTruncCornerFactor p A s := by
        unfold primeTruncCornerFactor
        have h1 : (2 : ℝ) ^ (-s) < 1 := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hs)
        have h2 : (2 : ℝ) ^ (-(s * (A : ℝ))) < 1 := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast hA)))
        exact div_nonneg (mul_nonneg (by exact_mod_cast hp.pos.le) (by linarith)) (by linarith)
      have h1 : primeTruncKirchhoffWeight p 1 s A 1 (primeCornerFixedPoint p 1) *
            (primeTruncCornerFactor p A s) ^ (n + 1) =
          primeTruncCornerFactor p A s *
            (primeTruncKirchhoffWeight p 1 s A 1 (primeCornerFixedPoint p 1) *
              (primeTruncCornerFactor p A s) ^ n) := by rw [pow_succ]; ring
      exact h1.trans_le ((mul_le_mul_of_nonneg_left ih hα_nn).trans
        (by simpa [Nat.add_sub_cancel] using
          primeTruncKirchhoffWeight_corner_step_lower hp hp2 hA hs (by omega : 2 ≤ n + 2)))

/-- **Exact `A = 1` Dirac Concentration:** `h_{p, r}^{(1, s, 1)}(y_*(p, r)) = (p - 1) * p^(r - 1)`. -/
theorem primeTruncKirchhoffWeight_one_cap_dirac_lower {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : 1 ≤ r) :
    ((p - 1 : ℝ) * (p : ℝ) ^ (r - 1)) ≤
      primeTruncKirchhoffWeight p 1 s 1 r (primeCornerFixedPoint p r) := by
  have hc1 : (1 : ℤ) % (p : ℤ) ≠ 0 := by
    rw [Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp.one_lt)]; norm_num
  have hgeom := primeTruncKirchhoffWeight_corner_geom_lower_all_c hp hp2 (A := 1) le_rfl hs hr hc1
  have hfac1 : primeTruncCornerFactor p 1 s = (p : ℝ) := by
    unfold primeTruncCornerFactor; simp only [Nat.cast_one, mul_one]
    have hlt : (2 : ℝ) ^ (-s) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hs)
    field_simp [(sub_pos.mpr hlt).ne']
  have hbase1 : primeTruncKirchhoffWeight p 1 s 1 1 (primeCornerFixedPoint p 1) = (p - 1 : ℝ) := by
    rw [primeTruncKirchhoffWeight_one_pos_one hp hp2 1 hs]
    have hnd := (mem_primeCoprimeClasses_iff.mp (primeCornerFixedPoint_mem_primeCoprimeClasses hp hp2 le_rfl)).2
    have hhit := primeCornerFixedPoint_two_mul_one hp hp2 le_rfl
    have h2s_gt : (1 : ℝ) < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs
    have h1m : 1 - (2 : ℝ) ^ (-s) = ((2 : ℝ) ^ s - 1) / (2 : ℝ) ^ s := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne']
    have hcw : primeTruncCosetWeight p 1 s (primeCornerFixedPoint p 1) = (2 : ℝ) ^ (-s) := by
      unfold primeTruncCosetWeight
      rw [ite_eq_left hnd, Finset.Icc_self, Finset.sum_singleton]
      exact (ite_eq_left (by simpa only [pow_one] using hhit)).trans (by simp)
    rw [hcw]
    simp only [Nat.cast_one, mul_one]
    rw [show (1 : ℝ) - (2 : ℝ) ^ (-s) = ((2 : ℝ) ^ s - 1) / (2 : ℝ) ^ s from h1m,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne', (sub_pos.mpr h2s_gt).ne']
  have hmul1 : mulModPrimePow p 1 r (primeCornerFixedPoint p r) = primeCornerFixedPoint p r := by
    unfold mulModPrimePow intModPrimePow; simp only [one_mul]
    rw [← Int.natCast_pow, ← Int.natCast_emod, Int.toNat_natCast,
      Nat.mod_eq_of_lt (primeCornerFixedPoint_lt hp r)]
  simpa only [hfac1, hbase1, hmul1] using hgeom

end CollatzAnalytic.GeneralPrimeKakutaniCornerBase

-- APAF Bioinformatics | GeneralPrimeKakutaniCornerBase.lean | Approved | 2026-12-24
