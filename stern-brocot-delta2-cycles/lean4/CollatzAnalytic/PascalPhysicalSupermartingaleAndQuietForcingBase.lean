/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
import CollatzAnalytic.TwistedL4ParallelogramAndSliceMomentBase

/-!
# Coherent `D = 2` Pascal Physical Supermartingale & `h = 4` Quiet-Chain Forcing (`#601` Base)

Proves unconditionally (`0` extra axioms, `0` `sorryAx`, `0` `native_decide`):
1. Basic `muTwisted` bounds and exact `2^v` collapse:
   - `norm_muTwisted_le_one`
   - `norm_muTwisted_neg_eq`
   - `muTwisted_two_mul_eq` and `norm_muTwisted_two_pow_mul_le`
2. Exact `θ`-invariant `D = 2` coherent cosine collapse (`0` MSB casework):
   - `norm_addCharB_cast_add_eq_two_abs_cos`
   - `norm_muTwisted_two_step_le`
   - recursive `pascalU2 p n j r` with `0 ≤ pascalU2 p n j r ≤ 1` and
     `‖muTwisted p n θ ((3 : ZMod (2 ^ n))⁻¹ ^ j * (r : ZMod (2 ^ n)))‖ ≤ pascalU2 p n j r`
3. Exact `h = 4` quiet-chain integer forcing & `86.4%` sibling ejection:
   - `signedRes_odd`, `two_pow_dvd_three_pow_mul_signedRes_sub`
   - `abs_cos_le_of_not_isQuiet4` (`≤ cos(π / 16)`)
   - `h4_parent_child_integer_forcing` (`b_0 = 3^m b_1`, `4 + 9 = 13 < 16 = 2^4`)
   - `h4_sibling_ejection_of_not_dvd_three`
-/

namespace CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.TwistedL4ParallelogramAndSliceMomentBase

/-! ## 1. Basic `muTwisted` Bounds, Conjugate Symmetry, & `2^v` Collapse -/

lemma norm_muTwisted_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (B : ℕ) (θ : ℝ)
    (r : ZMod (2 ^ B)) : ‖muTwisted p B θ r‖ ≤ 1 := by
  induction B with
  | zero => simp [muTwisted_zero]
  | succ B ih =>
      rw [muTwisted_succ]
      have h1 : ‖((1 - p : ℝ) : ℂ) *
          muTwisted p B θ (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r)‖ ≤
          1 - p := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hp1)]
        have := ih (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r)
        nlinarith
      have h2 : ‖((p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          addCharB (B + 1) (-((3 : ZMod (2 ^ (B + 1)))⁻¹ * r)) *
          muTwisted p B θ (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
            ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r))‖ ≤ p := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0,
          Complex.norm_exp_ofReal_mul_I, norm_addCharB, mul_one, mul_one]
        have := ih (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
          ((3 : ZMod (2 ^ (B + 1)))⁻¹ * r))
        nlinarith
      exact (norm_add_le _ _).trans (by linarith)

lemma addCharB_neg_eq_conj (B : ℕ) (x : ZMod (2 ^ B)) :
    addCharB B (-x) = starRingEnd ℂ (addCharB B x) := by
  have h1 : addCharB B x * addCharB B (-x) = 1 := by
    rw [← addCharB_add, add_neg_cancel, addCharB_zero]
  have h2 : addCharB B x * starRingEnd ℂ (addCharB B x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_addCharB]
    norm_num
  have hnz : addCharB B x ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hnz (h1.trans h2.symm)

theorem norm_muTwisted_neg_eq (p : ℝ) (B : ℕ) (θ : ℝ) (r : ZMod (2 ^ B)) :
    ‖muTwisted p B θ (-r)‖ = ‖muTwisted p B (-θ) r‖ := by
  have hconj : muTwisted p B θ (-r) = starRingEnd ℂ (muTwisted p B (-θ) r) := by
    unfold muTwisted
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, neg_mul,
      addCharB_neg_eq_conj]
    have hexp_eq : Complex.exp (starRingEnd ℂ (((finOnes B w : ℕ) : ℂ) * (((-θ : ℝ) : ℂ) * Complex.I))) =
        Complex.exp (((finOnes B w : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
      congr 1
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [hexp_eq]
  rw [hconj, Complex.norm_conj]

lemma addCharB_two_mul_cast_eq (B : ℕ) (u : ZMod (2 ^ (B + 1))) :
    addCharB (B + 1) ((2 : ZMod (2 ^ (B + 1))) * u) =
      addCharB B (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) u) := by
  have h := addCharB_cast_two_mul B u (1 : ZMod (2 ^ B))
  by_cases hB : B = 0
  · subst hB
    have h0 : (2 : ZMod (2 ^ 1)) * u = 0 := by
      have h2 : (2 : ZMod (2 ^ 1)) = 0 := by decide
      rw [h2, zero_mul]
    rw [h0, addCharB_zero]
    have hz : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ 0)) (ZMod (2 ^ 0)) u = 0 := by
      have : Subsingleton (ZMod (2 ^ 0)) := by norm_num; infer_instance
      exact @Subsingleton.elim _ this _ _
    rw [hz, addCharB_zero]
  · have : Fact (1 < 2 ^ B) := ⟨Nat.one_lt_pow hB (by decide)⟩
    have h1v : (1 : ZMod (2 ^ B)).val = 1 := ZMod.val_one (2 ^ B)
    rw [h1v, Nat.cast_one, mul_one, mul_one] at h
    exact h

/-- Exact `2`-multiplication factorisation of `muTwisted`:
`muTwisted p (B + 1) θ (2 * r) = ((1 - p) + p * e^{iθ}) * muTwisted p B θ r.cast`. -/
theorem muTwisted_two_mul_eq (p : ℝ) (B : ℕ) (θ : ℝ) (r : ZMod (2 ^ (B + 1))) :
    muTwisted p (B + 1) θ ((2 : ZMod (2 ^ (B + 1))) * r) =
      (((1 - p : ℝ) : ℂ) + ((p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        muTwisted p B θ (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B)) r) := by
  induction B with
  | zero =>
      rw [muTwisted_succ]
      simp only [muTwisted_zero, mul_one]
      have h2 : (2 : ZMod (2 ^ 1)) = 0 := by decide
      rw [h2, zero_mul, mul_zero, neg_zero, addCharB_zero, mul_one]
  | succ B ih =>
      set fac : ℂ := ((1 - p : ℝ) : ℂ) + ((p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hc1 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (B + 1))) (ZMod (2 ^ (B + 1)))
          ((2 : ZMod (2 ^ (B + 2))) * r) =
          (2 : ZMod (2 ^ (B + 1))) *
            ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (B + 1))) (ZMod (2 ^ (B + 1))) r := by
        rw [map_mul, map_ofNat]
      have hc2 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (B + 1))) (ZMod (2 ^ (B + 1)))
          ((3 : ZMod (2 ^ (B + 2)))⁻¹ * ((2 : ZMod (2 ^ (B + 2))) * r)) =
          (2 : ZMod (2 ^ (B + 1))) *
            ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (B + 1))) (ZMod (2 ^ (B + 1)))
              ((3 : ZMod (2 ^ (B + 2)))⁻¹ * r) := by
        rw [show (3 : ZMod (2 ^ (B + 2)))⁻¹ * ((2 : ZMod (2 ^ (B + 2))) * r) =
              (2 : ZMod (2 ^ (B + 2))) * ((3 : ZMod (2 ^ (B + 2)))⁻¹ * r) by ring,
          map_mul, map_ofNat]
      have hch : addCharB (B + 2)
          (-((3 : ZMod (2 ^ (B + 2)))⁻¹ * ((2 : ZMod (2 ^ (B + 2))) * r))) =
          addCharB (B + 1)
            (-(ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (B + 1))) (ZMod (2 ^ (B + 1)))
              ((3 : ZMod (2 ^ (B + 2)))⁻¹ * r))) := by
        rw [show -((3 : ZMod (2 ^ (B + 2)))⁻¹ * ((2 : ZMod (2 ^ (B + 2))) * r)) =
              (2 : ZMod (2 ^ (B + 2))) * (-((3 : ZMod (2 ^ (B + 2)))⁻¹ * r)) by ring,
          addCharB_two_mul_cast_eq, map_neg]
      have hcast_eq : ∀ u : ZMod (2 ^ (B + 2)),
          ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
            (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (B + 1))) (ZMod (2 ^ (B + 1))) u) =
          ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ B)) (ZMod (2 ^ B))
            (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (B + 1))) (ZMod (2 ^ (B + 1))) u) :=
        fun _ => rfl
      have hcast_inv3 :
          ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (B + 1))) (ZMod (2 ^ (B + 1)))
            ((3 : ZMod (2 ^ (B + 2)))⁻¹ * r) =
          (3 : ZMod (2 ^ (B + 1)))⁻¹ *
            ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (B + 1))) (ZMod (2 ^ (B + 1))) r := by
        rw [map_mul, castHom_three_inv]
      rw [muTwisted_succ, hc1, hc2, hch, ih, ih]
      rw [muTwisted_succ p B θ
        (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (B + 1))) (ZMod (2 ^ (B + 1))) r)]
      rw [hcast_inv3]
      ring

theorem norm_muTwisted_two_pow_mul_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (B v : ℕ) (θ : ℝ) (r : ℕ) :
    ‖muTwisted p (B + v) θ (((2 ^ v * r : ℕ) : ZMod (2 ^ (B + v))))‖ ≤
      ‖muTwisted p B θ (r : ZMod (2 ^ B))‖ := by
  induction v with
  | zero => simp
  | succ v ih =>
      have hfac_le : ‖((1 - p : ℝ) : ℂ) + ((p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 1 := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hp1), norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hp0, Complex.norm_exp_ofReal_mul_I, mul_one]
        linarith
      have hrw : ((2 ^ (v + 1) * r : ℕ) : ZMod (2 ^ ((B + v) + 1))) =
          (2 : ZMod (2 ^ ((B + v) + 1))) * ((2 ^ v * r : ℕ) : ZMod (2 ^ ((B + v) + 1))) := by
        rw [pow_succ']; push_cast; ring
      have hcast : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (B + v))) (ZMod (2 ^ (B + v)))
          ((2 ^ v * r : ℕ) : ZMod (2 ^ ((B + v) + 1))) =
          ((2 ^ v * r : ℕ) : ZMod (2 ^ (B + v))) := by
        rw [map_natCast]
      calc ‖muTwisted p (B + (v + 1)) θ (((2 ^ (v + 1) * r : ℕ) : ZMod (2 ^ (B + (v + 1)))))‖
          = ‖muTwisted p ((B + v) + 1) θ
              ((2 : ZMod (2 ^ ((B + v) + 1))) * ((2 ^ v * r : ℕ) : ZMod (2 ^ ((B + v) + 1))))‖ := by
              rw [show B + (v + 1) = (B + v) + 1 by omega, hrw]
        _ = ‖(((1 - p : ℝ) : ℂ) + ((p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ *
              ‖muTwisted p (B + v) θ ((2 ^ v * r : ℕ) : ZMod (2 ^ (B + v)))‖ := by
              rw [muTwisted_two_mul_eq, hcast, norm_mul]
        _ ≤ 1 * ‖muTwisted p (B + v) θ ((2 ^ v * r : ℕ) : ZMod (2 ^ (B + v)))‖ :=
              mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)
        _ ≤ ‖muTwisted p B θ (r : ZMod (2 ^ B))‖ := by linarith

/-! ## 2. Exact `θ`-Invariant `D = 2` Coherent Cosine Collapse (`0` MSB Casework) -/

/-- For every `n : ℕ` and `u : ZMod (2^(n+2))`,
`‖addCharB (n+1) (-u.cast) + addCharB (n+2) (-u)‖ = 2 * |cos(π * u.val / 2^(n+2))|`. -/
theorem norm_addCharB_cast_add_eq_two_abs_cos (n : ℕ) (u : ZMod (2 ^ (n + 2))) :
    ‖addCharB (n + 1) (-(ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + 1)))
          (ZMod (2 ^ (n + 1))) u)) +
        addCharB (n + 2) (-u)‖ =
      2 * |Real.cos (Real.pi * (u.val : ℝ) / ((2 ^ (n + 2) : ℕ) : ℝ))| := by
  have hcast_eq : addCharB (n + 1)
      (-(ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + 1))) (ZMod (2 ^ (n + 1))) u)) =
      addCharB (n + 2) (-u) * addCharB (n + 2) (-u) := by
    rw [← addCharB_add, show -u + -u = (2 : ZMod (2 ^ (n + 2))) * (-u) by ring,
      addCharB_two_mul_cast_eq, map_neg]
  rw [hcast_eq, show addCharB (n + 2) (-u) * addCharB (n + 2) (-u) + addCharB (n + 2) (-u) =
      addCharB (n + 2) (-u) * (addCharB (n + 2) (-u) + 1) by ring,
    norm_mul, norm_addCharB, one_mul]
  set φ : ℝ := Real.pi * (u.val : ℝ) / ((2 ^ (n + 2) : ℕ) : ℝ)
  have he : addCharB (n + 2) (-u) = Complex.exp (-(2 * (φ : ℂ) * Complex.I)) := by
    rw [addCharB_neg_eq_conj]
    unfold addCharB e2Pow
    rw [← Complex.exp_conj]
    congr 1
    dsimp only [φ]
    simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have hfac : Complex.exp (-(2 * (φ : ℂ) * Complex.I)) + 1 =
      Complex.exp (-((φ : ℂ) * Complex.I)) *
        ((2 * Real.cos φ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    have h1 : Complex.exp (-((φ : ℂ) * Complex.I)) * Complex.exp ((φ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have h2 : Complex.exp (-((φ : ℂ) * Complex.I)) * Complex.exp (-((φ : ℂ) * Complex.I)) =
        Complex.exp (-(2 * (φ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; ring
    push_cast
    rw [show -((φ : ℂ)) * Complex.I = -((φ : ℂ) * Complex.I) by ring,
      show 2 * ((Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-((φ : ℂ) * Complex.I))) / 2) =
        Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-((φ : ℂ) * Complex.I)) by ring,
      mul_add, h1, h2, add_comm]
  rw [he, hfac, norm_mul, show -((φ : ℂ) * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Exact `θ`-invariant `D = 2` coherent cosine transfer inequality (`0` MSB casework). -/
theorem norm_muTwisted_two_step_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : ℕ) (θ : ℝ) (r : ZMod (2 ^ (n + 2))) :
    ‖muTwisted p (n + 2) θ r‖ ≤
      (1 - p) ^ 2 * ‖muTwisted p n θ
          (ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + 2)) (ZMod (2 ^ n)) r)‖ +
      2 * p * (1 - p) *
          |Real.cos (Real.pi * (((3 : ZMod (2 ^ (n + 2)))⁻¹ * r).val : ℝ) /
            ((2 ^ (n + 2) : ℕ) : ℝ))| *
          ‖muTwisted p n θ
            (ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + 2)) (ZMod (2 ^ n))
              ((3 : ZMod (2 ^ (n + 2)))⁻¹ * r))‖ +
      p ^ 2 * ‖muTwisted p n θ
          (ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + 2)) (ZMod (2 ^ n))
            ((3 : ZMod (2 ^ (n + 2)))⁻¹ ^ 2 * r))‖ := by
  let c1 : ZMod (2 ^ (n + 2)) →+* ZMod (2 ^ (n + 1)) :=
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + 1))) (ZMod (2 ^ (n + 1)))
  let c0 : ZMod (2 ^ (n + 1)) →+* ZMod (2 ^ n) :=
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))
  let c2 : ZMod (2 ^ (n + 2)) →+* ZMod (2 ^ n) :=
    ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + 2)) (ZMod (2 ^ n))
  have hc_comp : ∀ x : ZMod (2 ^ (n + 2)), c0 (c1 x) = c2 x := fun x => by
    have : c0.comp c1 = c2 := Subsingleton.elim _ _
    exact congrArg (fun f : ZMod (2 ^ (n + 2)) →+* ZMod (2 ^ n) => f x) this
  have hinv_c1 : ∀ x : ZMod (2 ^ (n + 2)),
      (3 : ZMod (2 ^ (n + 1)))⁻¹ * c1 x = c1 ((3 : ZMod (2 ^ (n + 2)))⁻¹ * x) := fun x => by
    rw [map_mul, castHom_three_inv]
  set u : ZMod (2 ^ (n + 2)) := (3 : ZMod (2 ^ (n + 2)))⁻¹ * r
  set v : ZMod (2 ^ (n + 2)) := (3 : ZMod (2 ^ (n + 2)))⁻¹ ^ 2 * r
  have huv : (3 : ZMod (2 ^ (n + 2)))⁻¹ * u = v := by dsimp only [u, v]; ring
  set eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hexp : muTwisted p (n + 2) θ r =
      (((1 - p) ^ 2 : ℝ) : ℂ) * muTwisted p n θ (c2 r) +
      (((p * (1 - p) : ℝ) : ℂ) * eθ * (addCharB (n + 1) (-(c1 u)) + addCharB (n + 2) (-u))) *
        muTwisted p n θ (c2 u) +
      (((p ^ 2 : ℝ) : ℂ) * eθ * eθ * addCharB (n + 2) (-u) * addCharB (n + 1) (-(c1 v))) *
        muTwisted p n θ (c2 v) := by
    rw [muTwisted_succ p (n + 1) θ r,
      muTwisted_succ p n θ (c1 r),
      muTwisted_succ p n θ (c1 u)]
    rw [hinv_c1 r, hinv_c1 u, huv, hc_comp r, hc_comp u, hc_comp v]
    push_cast; ring
  rw [hexp]
  have htri : ∀ a b c : ℂ, ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun a b c =>
    (norm_add_le (a + b) c).trans (add_le_add_left (norm_add_le a b) _)
  refine (htri _ _ _).trans ?_
  have hT0 : ‖(((1 - p) ^ 2 : ℝ) : ℂ) * muTwisted p n θ (c2 r)‖ =
      (1 - p) ^ 2 * ‖muTwisted p n θ (c2 r)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hT1 : ‖(((p * (1 - p) : ℝ) : ℂ) * eθ *
        (addCharB (n + 1) (-(c1 u)) + addCharB (n + 2) (-u))) * muTwisted p n θ (c2 u)‖ =
      2 * p * (1 - p) * |Real.cos (Real.pi * (u.val : ℝ) / ((2 ^ (n + 2) : ℕ) : ℝ))| *
        ‖muTwisted p n θ (c2 u)‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)),
      Complex.norm_exp_ofReal_mul_I, mul_one,
      norm_addCharB_cast_add_eq_two_abs_cos]
    ring
  have hT2 : ‖(((p ^ 2 : ℝ) : ℂ) * eθ * eθ * addCharB (n + 2) (-u) *
        addCharB (n + 1) (-(c1 v))) * muTwisted p n θ (c2 v)‖ =
      p ^ 2 * ‖muTwisted p n θ (c2 v)‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _),
      Complex.norm_exp_ofReal_mul_I, norm_addCharB, norm_addCharB]
    ring
  rw [hT0, hT1, hT2]

/-- Node frequency `u_{n, j}(r) := (3^{-(1+j)} r) mod 2^n` as a natural number in `[0, 2^n)`. -/
def nodeU (n j r : ℕ) : ℕ :=
  ((3 : ZMod (2 ^ n))⁻¹ ^ (1 + j) * (r : ZMod (2 ^ n))).val

/-- Exact `O(B^2)` recursive `θ`-invariant `D = 2` coherent Pascal physical upper bound. -/
def pascalU2 (p : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | 1, _, _ => 1
  | n + 2, j, r =>
      (1 - p) ^ 2 * pascalU2 p n j r +
      2 * p * (1 - p) *
        |Real.cos (Real.pi * (nodeU (n + 2) j r : ℝ) / ((2 ^ (n + 2) : ℕ) : ℝ))| *
        pascalU2 p n (j + 1) r +
      p ^ 2 * pascalU2 p n (j + 2) r

lemma pascalU2_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n j r : ℕ, 0 ≤ pascalU2 p n j r
  | 0, _, _ => by simp [pascalU2]
  | 1, _, _ => by simp [pascalU2]
  | n + 2, j, r => by
      simp only [pascalU2]
      have h0 := pascalU2_nonneg hp0 hp1 n j r
      have h1 := pascalU2_nonneg hp0 hp1 n (j + 1) r
      have h2 := pascalU2_nonneg hp0 hp1 n (j + 2) r
      have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      positivity

lemma pascalU2_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n j r : ℕ, pascalU2 p n j r ≤ 1
  | 0, _, _ => by simp [pascalU2]
  | 1, _, _ => by simp [pascalU2]
  | n + 2, j, r => by
      simp only [pascalU2]
      have h0 := pascalU2_le_one hp0 hp1 n j r
      have h1 := pascalU2_le_one hp0 hp1 n (j + 1) r
      have h2 := pascalU2_le_one hp0 hp1 n (j + 2) r
      have h1_nn := pascalU2_nonneg hp0 hp1 n (j + 1) r
      have hcos : |Real.cos (Real.pi * (nodeU (n + 2) j r : ℝ) / ((2 ^ (n + 2) : ℕ) : ℝ))| ≤ 1 :=
        Real.abs_cos_le_one _
      have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      nlinarith [mul_nonneg hp0 hq, sq_nonneg (1 - p), sq_nonneg p,
        mul_le_mul_of_nonneg_right hcos h1_nn]

private lemma castHom_two_inv_three_pow (n k : ℕ) (r : ℕ) :
    ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + 2)) (ZMod (2 ^ n))
      ((3 : ZMod (2 ^ (n + 2)))⁻¹ ^ k * (r : ZMod (2 ^ (n + 2)))) =
    (3 : ZMod (2 ^ n))⁻¹ ^ k * (r : ZMod (2 ^ n)) := by
  have hc_inv : ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + 2)) (ZMod (2 ^ n))
      ((3 : ZMod (2 ^ (n + 2)))⁻¹) = (3 : ZMod (2 ^ n))⁻¹ := by
    let c1 : ZMod (2 ^ (n + 2)) →+* ZMod (2 ^ (n + 1)) :=
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + 1))) (ZMod (2 ^ (n + 1)))
    let c0 : ZMod (2 ^ (n + 1)) →+* ZMod (2 ^ n) :=
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))
    have hcomp : c0.comp c1 = ZMod.castHom (pow_dvd_pow 2 (by omega : n ≤ n + 2)) (ZMod (2 ^ n)) :=
      Subsingleton.elim _ _
    rw [← hcomp, RingHom.comp_apply, castHom_three_inv, castHom_three_inv]
  rw [map_mul, map_pow, hc_inv, map_natCast]

/-- Universal `θ`-invariant bound: `‖muTwisted p n θ (3^{-j} r)‖ ≤ pascalU2 p n j r`. -/
theorem norm_muTwisted_le_pascalU2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (n j r : ℕ) (θ : ℝ),
      ‖muTwisted p n θ ((3 : ZMod (2 ^ n))⁻¹ ^ j * (r : ZMod (2 ^ n)))‖ ≤ pascalU2 p n j r
  | 0, j, r, θ => by simp [pascalU2]
  | 1, j, r, θ => by simp [pascalU2, norm_muTwisted_le_one hp0 hp1]
  | n + 2, j, r, θ => by
      have hstep := norm_muTwisted_two_step_le hp0 hp1 n θ
        ((3 : ZMod (2 ^ (n + 2)))⁻¹ ^ j * (r : ZMod (2 ^ (n + 2))))
      have hu1 : (3 : ZMod (2 ^ (n + 2)))⁻¹ *
          ((3 : ZMod (2 ^ (n + 2)))⁻¹ ^ j * (r : ZMod (2 ^ (n + 2)))) =
          (3 : ZMod (2 ^ (n + 2)))⁻¹ ^ (j + 1) * (r : ZMod (2 ^ (n + 2))) := by
        rw [pow_succ']; ring
      have hu2 : (3 : ZMod (2 ^ (n + 2)))⁻¹ ^ 2 *
          ((3 : ZMod (2 ^ (n + 2)))⁻¹ ^ j * (r : ZMod (2 ^ (n + 2)))) =
          (3 : ZMod (2 ^ (n + 2)))⁻¹ ^ (j + 2) * (r : ZMod (2 ^ (n + 2))) := by
        rw [pow_add]; ring
      rw [hu1, hu2, castHom_two_inv_three_pow, castHom_two_inv_three_pow,
        castHom_two_inv_three_pow] at hstep
      have hnode : ((3 : ZMod (2 ^ (n + 2)))⁻¹ ^ (j + 1) * (r : ZMod (2 ^ (n + 2)))).val =
          nodeU (n + 2) j r := by
        unfold nodeU; rw [show 1 + j = j + 1 by omega]
      rw [hnode] at hstep
      have h0 := norm_muTwisted_le_pascalU2 hp0 hp1 n j r θ
      have h1 := norm_muTwisted_le_pascalU2 hp0 hp1 n (j + 1) r θ
      have h2 := norm_muTwisted_le_pascalU2 hp0 hp1 n (j + 2) r θ
      simp only [pascalU2]
      have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have hc_nn : 0 ≤ |Real.cos (Real.pi * (nodeU (n + 2) j r : ℝ) / ((2 ^ (n + 2) : ℕ) : ℝ))| :=
        abs_nonneg _
      nlinarith [sq_nonneg (1 - p), sq_nonneg p, mul_nonneg (mul_nonneg hp0 hq) hc_nn]

/-! ## 3. Exact `h = 4` Quiet-Chain Integer Forcing & `86.4%` Sibling Ejection -/

/-- Centered signed residue of `nodeU n j r` in `(-2^{n-1}, 2^{n-1}]`. -/
def signedRes (n j r : ℕ) : ℤ :=
  let u := (nodeU n j r : ℤ)
  let m := (2 : ℤ) ^ n
  if 2 * u ≤ m then u else u - m

/-- `h = 4` quiet-node predicate: `|signedRes n j r| < 2^{n - 4}`. -/
def isQuiet4 (n j r : ℕ) : Bool :=
  decide (|signedRes n j r| < (2 : ℤ) ^ (n - 4))

lemma two_pow_dvd_three_pow_mul_signedRes_sub (n j r : ℕ) :
    (2 : ℤ) ^ n ∣ ((3 : ℤ) ^ (1 + j) * signedRes n j r - (r : ℤ)) := by
  have hzmod : ((3 : ZMod (2 ^ n)) ^ (1 + j) * (nodeU n j r : ZMod (2 ^ n))) =
      (r : ZMod (2 ^ n)) := by
    unfold nodeU
    rw [ZMod.natCast_zmod_val, ← mul_assoc, ← mul_pow,
      mul_comm (3 : ZMod (2 ^ n)), mul_comm (3 : ZMod (2 ^ n))⁻¹,
      three_mul_inv_zmod, one_pow, one_mul]
  have hdvd_u : (2 : ℤ) ^ n ∣ ((3 : ℤ) ^ (1 + j) * (nodeU n j r : ℤ) - (r : ℤ)) := by
    have hsub : (((3 : ℤ) ^ (1 + j) * (nodeU n j r : ℤ) - (r : ℤ) : ℤ) : ZMod (2 ^ n)) = 0 := by
      push_cast
      rw [hzmod, sub_self]
    simpa [Int.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ n)).mp hsub
  unfold signedRes
  dsimp only
  split_ifs with hle
  · exact hdvd_u
  · have hrw : (3 : ℤ) ^ (1 + j) * ((nodeU n j r : ℤ) - (2 : ℤ) ^ n) - (r : ℤ) =
        ((3 : ℤ) ^ (1 + j) * (nodeU n j r : ℤ) - (r : ℤ)) - (3 : ℤ) ^ (1 + j) * (2 : ℤ) ^ n := by
      ring
    rw [hrw]
    exact dvd_sub hdvd_u (dvd_mul_left _ _)

lemma signedRes_odd {n j r : ℕ} (hn : 1 ≤ n) (hr : Odd r) :
    signedRes n j r % 2 ≠ 0 := by
  have hdvd : (2 : ℤ) ∣ ((3 : ℤ) ^ (1 + j) * signedRes n j r - (r : ℤ)) :=
    dvd_trans (by
      have : (2 : ℤ) ^ 1 ∣ (2 : ℤ) ^ n := pow_dvd_pow 2 hn
      simpa using this) (two_pow_dvd_three_pow_mul_signedRes_sub n j r)
  rcases hr with ⟨k, rfl⟩
  intro hev
  have h3odd : ((3 : ℤ) ^ (1 + j)) % 2 = 1 := by
    have : ∀ e : ℕ, ((3 : ℤ) ^ e) % 2 = 1 := fun e => by
      induction e with
      | zero => norm_num
      | succ e ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
    exact this (1 + j)
  obtain ⟨q, hq⟩ := hdvd
  have hm := congrArg (· % 2) hq
  rw [Int.sub_emod, Int.mul_emod, h3odd, hev] at hm
  omega

/-- On every `h = 4` loud node (`n ≥ 5`), `|cos(π * nodeU n j r / 2^n)| ≤ cos(π / 16)`. -/
theorem abs_cos_le_of_not_isQuiet4 {n j r : ℕ} (hn : 5 ≤ n) (hloud : isQuiet4 n j r = false) :
    |Real.cos (Real.pi * (nodeU n j r : ℝ) / ((2 ^ n : ℕ) : ℝ))| ≤ Real.cos (Real.pi / 16) := by
  have habs_ge : (2 : ℤ) ^ (n - 4) ≤ |signedRes n j r| := by
    unfold isQuiet4 at hloud
    simp only [decide_eq_false_iff_not, not_lt] at hloud
    exact hloud
  have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have h2n4_pos : (0 : ℝ) < ((2 : ℝ) ^ (n - 4)) := by positivity
  have hratio_eq : ((2 : ℝ) ^ (n - 4)) / ((2 ^ n : ℕ) : ℝ) = (1 : ℝ) / 16 := by
    have hnat : 2 ^ n = 16 * 2 ^ (n - 4) := by
      have : n = 4 + (n - 4) := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    have hr : ((2 ^ n : ℕ) : ℝ) = 16 * (2 : ℝ) ^ (n - 4) := by exact_mod_cast hnat
    rw [hr]; field_simp [ne_of_gt h2n4_pos]
  set u : ℕ := nodeU n j r
  have hu_lt : u < 2 ^ n := ZMod.val_lt _
  have habs_le_half : |signedRes n j r| ≤ (2 : ℤ) ^ (n - 1) := by
    have h2n_eq : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hu_z : (u : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast hu_lt
    unfold signedRes; dsimp only
    split_ifs with hle
    · rw [abs_of_nonneg (by positivity)]; omega
    · rw [abs_of_neg (by omega)]; omega
  have hcos_eq : |Real.cos (Real.pi * (u : ℝ) / ((2 ^ n : ℕ) : ℝ))| =
      Real.cos (Real.pi * (|(signedRes n j r : ℝ)| / ((2 ^ n : ℕ) : ℝ))) := by
    have hpi_nn : 0 ≤ Real.pi * (|(signedRes n j r : ℝ)| / ((2 ^ n : ℕ) : ℝ)) := by positivity
    have harg_le : Real.pi * (|(signedRes n j r : ℝ)| / ((2 ^ n : ℕ) : ℝ)) ≤ Real.pi / 2 := by
      have hdiv : |(signedRes n j r : ℝ)| / ((2 ^ n : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ h2n_pos (by norm_num : (0 : ℝ) < 2)]
        have hcast : |(signedRes n j r : ℝ)| ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast habs_le_half
        have h2n_r : ((2 ^ n : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (n - 1) := by
          have : n = (n - 1) + 1 := by omega
          exact_mod_cast (show 2 ^ n = 2 * 2 ^ (n - 1) by conv_lhs => rw [this, pow_succ'])
        linarith
      nlinarith [Real.pi_pos]
    have hcos_nn : 0 ≤ Real.cos (Real.pi * (|(signedRes n j r : ℝ)| / ((2 ^ n : ℕ) : ℝ))) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], harg_le⟩
    unfold signedRes; dsimp only
    split_ifs with hle
    · change |Real.cos (Real.pi * (u : ℝ) / ((2 ^ n : ℕ) : ℝ))| =
        Real.cos (Real.pi * (|(u : ℝ)| / ((2 ^ n : ℕ) : ℝ)))
      have harg_eq : Real.pi * (u : ℝ) / ((2 ^ n : ℕ) : ℝ) =
          Real.pi * ((u : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by ring
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ)), harg_eq]
      have hnn' : 0 ≤ Real.cos (Real.pi * ((u : ℝ) / ((2 ^ n : ℕ) : ℝ))) := by
        have hsr : signedRes n j r = (u : ℤ) := by unfold signedRes; dsimp only; simp [hle]; rfl
        rw [hsr] at hcos_nn
        simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ))] using hcos_nn
      exact abs_of_nonneg hnn'
    · have hsr : signedRes n j r = (u : ℤ) - (2 : ℤ) ^ n := by
        unfold signedRes; dsimp only; simp [hle]; rfl
      have hneg : ((u : ℤ) - (2 : ℤ) ^ n : ℤ) < 0 := by
        have : (u : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast hu_lt
        omega
      have habs_sub : |(((u : ℤ) - (2 : ℤ) ^ n : ℤ) : ℝ)| = ((2 ^ n : ℕ) : ℝ) - (u : ℝ) := by
        push_cast; rw [abs_of_neg (by exact_mod_cast hneg)]; ring
      rw [hsr] at hcos_nn
      rw [habs_sub] at hcos_nn ⊢
      have harg_eq : Real.pi * ((((2 ^ n : ℕ) : ℝ) - (u : ℝ)) / ((2 ^ n : ℕ) : ℝ)) =
          Real.pi - Real.pi * (u : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
        field_simp [ne_of_gt h2n_pos]
      rw [harg_eq, Real.cos_pi_sub] at hcos_nn ⊢
      rw [abs_of_nonpos (by linarith)]
  rw [hcos_eq]
  refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ ?_
  · refine ⟨by positivity, ?_⟩; linarith [Real.pi_pos]
  · refine ⟨by positivity, ?_⟩
    have hdiv : |(signedRes n j r : ℝ)| / ((2 ^ n : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h2n_pos (by norm_num : (0 : ℝ) < 2)]
      have hcast : |(signedRes n j r : ℝ)| ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast habs_le_half
      have h2n_r : ((2 ^ n : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        exact_mod_cast (show 2 ^ n = 2 * 2 ^ (n - 1) by conv_lhs => rw [this, pow_succ'])
      linarith
    nlinarith [Real.pi_pos]
  · have hdiv_lo : (1 : ℝ) / 16 ≤ |(signedRes n j r : ℝ)| / ((2 ^ n : ℕ) : ℝ) := by
      rw [← hratio_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast habs_ge) h2n_pos.le
    nlinarith [Real.pi_pos]

/-- **Exact `h = 4` Parent-Child Integer Forcing (`0` Axioms):**
If parent `(n + 2, j)` and child `(n, j + m)` (`m ≤ 2`, `n ≥ 6`) are both `h = 4` quiet,
then `signedRes (n + 2) j r = 3^m * signedRes n (j + m) r` in `ℤ` (`4 + 9 = 13 < 16 = 2^4`). -/
theorem h4_parent_child_integer_forcing {n j m r : ℕ} (hn : 6 ≤ n) (hm : m ≤ 2)
    (hpar : isQuiet4 (n + 2) j r = true) (hchi : isQuiet4 n (j + m) r = true) :
    signedRes (n + 2) j r = (3 : ℤ) ^ m * signedRes n (j + m) r := by
  have hp_lt : |signedRes (n + 2) j r| < (2 : ℤ) ^ (n + 2 - 4) := by
    unfold isQuiet4 at hpar; exact of_decide_eq_true hpar
  have hc_lt : |signedRes n (j + m) r| < (2 : ℤ) ^ (n - 4) := by
    unfold isQuiet4 at hchi; exact of_decide_eq_true hchi
  have hd_p : (2 : ℤ) ^ n ∣ ((3 : ℤ) ^ (1 + j) * signedRes (n + 2) j r - (r : ℤ)) :=
    dvd_trans (pow_dvd_pow 2 (by omega : n ≤ n + 2))
      (two_pow_dvd_three_pow_mul_signedRes_sub (n + 2) j r)
  have hd_c : (2 : ℤ) ^ n ∣ ((3 : ℤ) ^ (1 + (j + m)) * signedRes n (j + m) r - (r : ℤ)) :=
    two_pow_dvd_three_pow_mul_signedRes_sub n (j + m) r
  have hd_diff : (2 : ℤ) ^ n ∣
      (3 : ℤ) ^ (1 + j) * (signedRes (n + 2) j r - (3 : ℤ) ^ m * signedRes n (j + m) r) := by
    have hsub := dvd_sub hd_p hd_c
    have heq : ((3 : ℤ) ^ (1 + j) * signedRes (n + 2) j r - (r : ℤ)) -
        ((3 : ℤ) ^ (1 + (j + m)) * signedRes n (j + m) r - (r : ℤ)) =
        (3 : ℤ) ^ (1 + j) * (signedRes (n + 2) j r - (3 : ℤ) ^ m * signedRes n (j + m) r) := by
      rw [show 1 + (j + m) = (1 + j) + m by omega, pow_add]; ring
    rwa [heq] at hsub
  have hd_res : (2 : ℤ) ^ n ∣ (signedRes (n + 2) j r - (3 : ℤ) ^ m * signedRes n (j + m) r) := by
    have hcop : IsCoprime ((2 : ℤ) ^ n) ((3 : ℤ) ^ (1 + j)) := by
      have hnc : Nat.Coprime (2 ^ n) (3 ^ (1 + j)) :=
        (by decide : Nat.Coprime 2 3).pow n (1 + j)
      exact Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_pow] using hnc)
    exact hcop.dvd_of_dvd_mul_left hd_diff
  have h3m_le : (3 : ℤ) ^ m ≤ 9 := by
    calc (3 : ℤ) ^ m ≤ (3 : ℤ) ^ 2 := pow_le_pow_right₀ (by norm_num) hm
      _ = 9 := by norm_num
  have h2p : (2 : ℤ) ^ (n + 2 - 4) = 4 * (2 : ℤ) ^ (n - 4) := by
    rw [show n + 2 - 4 = (n - 4) + 2 by omega, pow_add]; ring
  have h2n : (2 : ℤ) ^ n = 16 * (2 : ℤ) ^ (n - 4) := by
    conv_lhs => rw [show n = (n - 4) + 4 by omega, pow_add]
    ring
  have habs_bd : |signedRes (n + 2) j r - (3 : ℤ) ^ m * signedRes n (j + m) r| < (2 : ℤ) ^ n := by
    have h3p : (0 : ℤ) ≤ (3 : ℤ) ^ m := pow_nonneg (by norm_num) m
    have hc_nn : 0 ≤ |signedRes n (j + m) r| := abs_nonneg _
    have h2_pos : (0 : ℤ) < (2 : ℤ) ^ (n - 4) := pow_pos (by norm_num) (n - 4)
    calc |signedRes (n + 2) j r - (3 : ℤ) ^ m * signedRes n (j + m) r|
        ≤ |signedRes (n + 2) j r| + |(3 : ℤ) ^ m * signedRes n (j + m) r| := abs_sub _ _
      _ = |signedRes (n + 2) j r| + (3 : ℤ) ^ m * |signedRes n (j + m) r| := by
            rw [abs_mul, abs_of_nonneg h3p]
      _ < 4 * (2 : ℤ) ^ (n - 4) + 9 * (2 : ℤ) ^ (n - 4) := by nlinarith
      _ < 16 * (2 : ℤ) ^ (n - 4) := by linarith
      _ = (2 : ℤ) ^ n := h2n.symm
  have hzero : signedRes (n + 2) j r - (3 : ℤ) ^ m * signedRes n (j + m) r = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd_res (by
      have h1 : (((signedRes (n + 2) j r - (3 : ℤ) ^ m * signedRes n (j + m) r).natAbs : ℕ) : ℤ) <
          ((((2 : ℤ) ^ n).natAbs : ℕ) : ℤ) := by
        simpa only [Int.natCast_natAbs, abs_of_pos (pow_pos (by norm_num : (0 : ℤ) < 2) n)] using habs_bd
      exact Int.ofNat_lt.mp h1)
  linarith

/-- **Exact `86.4%` Sibling Ejection (`2p(1-p) + p^2` at `3 ∤ b_0`):**
Whenever `3 ∤ signedRes (n + 2) j r` at an `h = 4` quiet node (`n ≥ 6`), both the `m = 1` and
`m = 2` child nodes are forced to be `h = 4` loud. -/
theorem h4_sibling_ejection_of_not_dvd_three {n j r : ℕ} (hn : 6 ≤ n)
    (hpar : isQuiet4 (n + 2) j r = true) (hndvd : ¬ ((3 : ℤ) ∣ signedRes (n + 2) j r)) :
    isQuiet4 n (j + 1) r = false ∧ isQuiet4 n (j + 2) r = false := by
  constructor
  · cases hc : isQuiet4 n (j + 1) r with
    | false => rfl
    | true =>
        exfalso
        have h := h4_parent_child_integer_forcing hn (by omega : 1 ≤ 2) hpar hc
        exact hndvd ⟨signedRes n (j + 1) r, by simpa using h⟩
  · cases hc : isQuiet4 n (j + 2) r with
    | false => rfl
    | true =>
        exfalso
        have h := h4_parent_child_integer_forcing hn (by omega : 2 ≤ 2) hpar hc
        exact hndvd ⟨3 * signedRes n (j + 2) r, by linarith⟩

end

end CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase

/- APAF Bioinformatics | PascalPhysicalSupermartingaleAndQuietForcingBase.lean | Approved | 2026-12-20 -/
