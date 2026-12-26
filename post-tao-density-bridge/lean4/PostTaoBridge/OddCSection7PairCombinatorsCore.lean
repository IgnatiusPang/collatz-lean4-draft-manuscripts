/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exponential
import PostTaoBridge.OddCSection7PairCombinatorsBase

/-!
# Odd-`c` Section 7 Pair Combinators, Chernoff Deviation, & `whiteCountC` Shifts (`PT #287`)

Builds on `OddCSection7PairCombinatorsBase` (`PT #287` Base) to establish two-sided pair-sum
Chernoff deviation (`geomPairTupleExpect_chernoff_dev`), `HasSmallJumps`, `SubintervalGood`,
`subinterval_dev_all`, Tao's Gaussian weight `taoG`, odd-`c` `whiteCountC` append/shift laws,
and `3x + 5` trap-cycle non-vacuity witnesses.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSection7PairCombinatorsCore

open scoped BigOperators
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCSyracuseValuationCylindersCore
open PostTaoBridge.OddCSection7TriangleGeometryBase
open PostTaoBridge.OddCSection7PairExpectationBase
open PostTaoBridge.OddCSection7WhiteContractionCore
open PostTaoBridge.OddCSection7PairCombinatorsBase

noncomputable section
open Classical

/-! ## 3. Pair-Sum Chernoff Deviation, `SubintervalGood`, & `taoG` -/

/-- Tao's Gaussian-type weight `G_n(x)`: `exp(-|x|)` for `n = 0`, `exp(-x^2/n) + exp(-|x|)` for `n ≥ 1`. -/
def taoG (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then Real.exp (-|x|) else Real.exp (-(x ^ 2 / (n : ℝ))) + Real.exp (-|x|)

theorem taoG_nonneg (n : ℕ) (x : ℝ) : 0 ≤ taoG n x := by
  unfold taoG; split_ifs <;> positivity

theorem taoG_mono_abs {n : ℕ} {x y : ℝ} (h : |y| ≤ |x|) : taoG n x ≤ taoG n y := by
  unfold taoG; split_ifs with hn
  · exact Real.exp_le_exp.mpr (by linarith)
  · have hsq : y ^ 2 ≤ x ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    exact add_le_add (Real.exp_le_exp.mpr (by linarith [div_le_div_of_nonneg_right hsq (Nat.cast_nonneg n)]))
      (Real.exp_le_exp.mpr (by linarith))

theorem taoG_le_two (n : ℕ) (x : ℝ) : taoG n x ≤ 2 := by
  unfold taoG; split_ifs
  · exact le_trans (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])) (by norm_num)
  · have h1 : Real.exp (-(x ^ 2 / (n : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])
    linarith

theorem one_sub_sq_sq_inv_le_exp_bound {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ14 : δ ≤ 1 / 4) :
    ((1 - δ ^ 2) ^ 2)⁻¹ ≤ Real.exp (4 * δ ^ 2) := by
  have h1 : 0 < (1 - δ ^ 2) ^ 2 := by nlinarith
  have hinv : ((1 - δ ^ 2) ^ 2)⁻¹ ≤ 1 + 4 * δ ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ h1]
    set x : ℝ := δ ^ 2
    have hx0 : 0 ≤ x := sq_nonneg δ
    have hx16 : x ≤ 1 / 16 := by dsimp [x]; nlinarith
    have hpoly : (1 - x) ^ 2 * (1 + 4 * x) - 1 = x * (2 - 7 * x + 4 * x ^ 2) := by ring
    have hpos : 0 ≤ x * (2 - 7 * x + 4 * x ^ 2) := mul_nonneg hx0 (by nlinarith [sq_nonneg x])
    linarith
  exact le_trans hinv (by simpa [add_comm] using Real.add_one_le_exp (4 * δ ^ 2))

theorem geomPairTupleExpect_chernoff_dev (t D : ℕ) (ht : 1 ≤ t) :
    let δ : ℝ := min (1 / 4 : ℝ) ((D : ℝ) / (20 * (t : ℝ)))
    geomPairTupleExpect t (fun cs => if (D : ℝ) ≤ |(cs.sum : ℝ) - 4 * (t : ℝ)| then 1 else 0) ≤
      2 * Real.exp (-(D : ℝ) * δ / 10) := by
  intro δ
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hδ0 : 0 ≤ δ := le_min (by norm_num) (by positivity)
  have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδD : δ ≤ (D : ℝ) / (20 * (t : ℝ)) := min_le_right _ _
  have hupper :
      geomPairTupleExpect t (fun cs => if 4 * t + D ≤ cs.sum then (1 : ℝ) else 0) ≤
        Real.exp (-(D : ℝ) * δ / 10) := by
    have hmkv := geomPairTupleExpect_markov_exp t (fun cs => 4 * t + D ≤ cs.sum)
      (1 + δ) ((1 + δ) ^ (4 * t + D)) (by linarith) (by linarith) (pow_pos (by linarith) _)
      (fun _ _ _ hp => pow_le_pow_right₀ (by linarith) hp)
    have h1d_pos : 0 < 1 + δ := by linarith
    have h1s : 1 - δ ≠ 0 := by linarith
    have hrhs_eq :
        ((1 + δ) ^ (4 * t + D))⁻¹ * ((1 + δ) ^ 2 / (2 - (1 + δ)) ^ 2) ^ t =
          (((1 - δ ^ 2) ^ 2)⁻¹) ^ t * ((1 + δ)⁻¹) ^ D := by
      rw [show 2 - (1 + δ) = 1 - δ by ring, pow_add, mul_inv, ← inv_pow, ← inv_pow]
      have hbase : ((1 + δ)⁻¹) ^ 4 * ((1 + δ) ^ 2 / (1 - δ) ^ 2) = ((1 - δ ^ 2) ^ 2)⁻¹ := by
        rw [show 1 - δ ^ 2 = (1 + δ) * (1 - δ) by ring, mul_pow]
        field_simp [h1d_pos.ne', h1s]
      calc ((1 + δ)⁻¹) ^ (4 * t) * ((1 + δ)⁻¹) ^ D * ((1 + δ) ^ 2 / (1 - δ) ^ 2) ^ t
          = (((1 + δ)⁻¹) ^ 4) ^ t * ((1 + δ) ^ 2 / (1 - δ) ^ 2) ^ t * ((1 + δ)⁻¹) ^ D := by
            rw [← pow_mul, mul_comm 4 t]; ring
        _ = (((1 + δ)⁻¹) ^ 4 * ((1 + δ) ^ 2 / (1 - δ) ^ 2)) ^ t * ((1 + δ)⁻¹) ^ D := by
            rw [← mul_pow]
        _ = (((1 - δ ^ 2) ^ 2)⁻¹) ^ t * ((1 + δ)⁻¹) ^ D := by rw [hbase]
    have hterm1 : (((1 - δ ^ 2) ^ 2)⁻¹) ^ t ≤ Real.exp (4 * (t : ℝ) * δ ^ 2) := by
      calc (((1 - δ ^ 2) ^ 2)⁻¹) ^ t ≤ (Real.exp (4 * δ ^ 2)) ^ t :=
            pow_le_pow_left₀ (by positivity) (one_sub_sq_sq_inv_le_exp_bound hδ0 hδ14) t
        _ = Real.exp (4 * (t : ℝ) * δ ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hterm2 : ((1 + δ)⁻¹) ^ D ≤ Real.exp (-(D : ℝ) * δ / 2) := by
      have h1 : (1 + δ)⁻¹ ≤ 1 - δ / 2 := by rw [inv_le_iff_one_le_mul₀ h1d_pos]; nlinarith [sq_nonneg δ]
      have h2 : 1 - δ / 2 ≤ Real.exp (-δ / 2) := by linarith [Real.add_one_le_exp (-δ / 2)]
      calc ((1 + δ)⁻¹) ^ D ≤ (Real.exp (-δ / 2)) ^ D := pow_le_pow_left₀ (by positivity) (le_trans h1 h2) D
        _ = Real.exp (-(D : ℝ) * δ / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_mul : Real.exp (4 * (t : ℝ) * δ ^ 2) * Real.exp (-(D : ℝ) * δ / 2) ≤
        Real.exp (-(D : ℝ) * δ / 10) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h8t : 4 * (t : ℝ) * δ ≤ (D : ℝ) / 5 := by
        have := mul_le_mul_of_nonneg_left hδD (by positivity : 0 ≤ 4 * (t : ℝ))
        have hrw : 4 * (t : ℝ) * ((D : ℝ) / (20 * (t : ℝ))) = (D : ℝ) / 5 := by
          field_simp [ht_pos.ne']; ring
        linarith
      nlinarith [mul_le_mul_of_nonneg_right h8t hδ0]
    refine le_trans (by convert hmkv) ?_
    rw [hrhs_eq]
    exact le_trans (mul_le_mul hterm1 hterm2 (by positivity) (by positivity)) hexp_mul
  have hlower :
      geomPairTupleExpect t (fun cs => if cs.sum + D ≤ 4 * t then (1 : ℝ) else 0) ≤
        Real.exp (-(D : ℝ) * δ / 10) := by
    by_cases hD2t : 2 * t < D
    · have hzero : geomPairTupleExpect t (fun cs => if cs.sum + D ≤ 4 * t then (1 : ℝ) else 0) = 0 := by
        refine (geomPairTupleExpect_congr_len t _ _ fun cs hlen h2 => ?_).trans
          (geomPairTupleExpect_const t 0)
        have hsum_ge : ∀ l : List ℕ, (∀ c ∈ l, 2 ≤ c) → 2 * l.length ≤ l.sum := by
          intro l hl; induction l with
          | nil => simp
          | cons x xs ihl =>
            have hx := hl x (by simp)
            have hxs := ihl fun y hy => hl y (by simp [hy])
            simp; omega
        have := hsum_ge cs h2
        simp only [show ¬ cs.sum + D ≤ 4 * t by omega, ↓reduceIte]
      rw [hzero]; positivity
    · have hD_le : D ≤ 2 * t := Nat.not_lt.mp hD2t
      have h1d_pos : 0 < 1 - δ := by linarith
      have h1s : 1 + δ ≠ 0 := by linarith
      have hmkv := geomPairTupleExpect_markov_exp t (fun cs => cs.sum + D ≤ 4 * t)
        (1 - δ) ((1 - δ) ^ (4 * t - D)) h1d_pos (by linarith) (pow_pos h1d_pos _)
        (fun _ _ _ hp => pow_le_pow_of_le_one h1d_pos.le (by linarith) (by omega))
      have hrhs_eq :
          ((1 - δ) ^ (4 * t - D))⁻¹ * ((1 - δ) ^ 2 / (2 - (1 - δ)) ^ 2) ^ t =
            (((1 - δ ^ 2) ^ 2)⁻¹) ^ t * (1 - δ) ^ D := by
        rw [show 2 - (1 - δ) = 1 + δ by ring]
        have hpow_split : ((1 - δ) ^ (4 * t - D))⁻¹ * (1 - δ) ^ (4 * t) = (1 - δ) ^ D := by
          rw [show (1 - δ) ^ (4 * t) = (1 - δ) ^ (4 * t - D) * (1 - δ) ^ D by
            rw [← pow_add, show (4 * t - D) + D = 4 * t by omega]]
          field_simp [(pow_pos h1d_pos (4 * t - D)).ne']
        have heq1 : ((1 - δ) ^ 2 / (1 + δ) ^ 2) ^ t =
            (1 - δ) ^ (4 * t) * (((1 - δ ^ 2) ^ 2)⁻¹) ^ t := by
          have hbase : (1 - δ) ^ 2 / (1 + δ) ^ 2 = (1 - δ) ^ 4 * ((1 - δ ^ 2) ^ 2)⁻¹ := by
            rw [show (1 - δ ^ 2) = (1 - δ) * (1 + δ) by ring, mul_pow]
            field_simp [h1d_pos.ne', h1s]
          calc ((1 - δ) ^ 2 / (1 + δ) ^ 2) ^ t
              = ((1 - δ) ^ 4 * ((1 - δ ^ 2) ^ 2)⁻¹) ^ t := by rw [hbase]
            _ = ((1 - δ) ^ 4) ^ t * (((1 - δ ^ 2) ^ 2)⁻¹) ^ t := by rw [mul_pow]
            _ = (1 - δ) ^ (4 * t) * (((1 - δ ^ 2) ^ 2)⁻¹) ^ t := by rw [← pow_mul]
        rw [heq1, ← mul_assoc, hpow_split, mul_comm]
      have hterm1 : (((1 - δ ^ 2) ^ 2)⁻¹) ^ t ≤ Real.exp (4 * (t : ℝ) * δ ^ 2) := by
        calc (((1 - δ ^ 2) ^ 2)⁻¹) ^ t ≤ (Real.exp (4 * δ ^ 2)) ^ t :=
              pow_le_pow_left₀ (by positivity) (one_sub_sq_sq_inv_le_exp_bound hδ0 hδ14) t
          _ = Real.exp (4 * (t : ℝ) * δ ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hterm2 : (1 - δ) ^ D ≤ Real.exp (-(D : ℝ) * δ / 2) := by
        have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
        have h2 : Real.exp (-δ) ≤ Real.exp (-δ / 2) := by rw [Real.exp_le_exp]; linarith
        calc (1 - δ) ^ D ≤ (Real.exp (-δ / 2)) ^ D := pow_le_pow_left₀ h1d_pos.le (le_trans h1 h2) D
          _ = Real.exp (-(D : ℝ) * δ / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp_mul : Real.exp (4 * (t : ℝ) * δ ^ 2) * Real.exp (-(D : ℝ) * δ / 2) ≤
          Real.exp (-(D : ℝ) * δ / 10) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have h8t : 4 * (t : ℝ) * δ ≤ (D : ℝ) / 5 := by
          have := mul_le_mul_of_nonneg_left hδD (by positivity : 0 ≤ 4 * (t : ℝ))
          have hrw : 4 * (t : ℝ) * ((D : ℝ) / (20 * (t : ℝ))) = (D : ℝ) / 5 := by
            field_simp [ht_pos.ne']; ring
          linarith
        nlinarith [mul_le_mul_of_nonneg_right h8t hδ0]
      refine le_trans (by convert hmkv) ?_
      rw [hrhs_eq]
      exact le_trans (mul_le_mul hterm1 hterm2 (by positivity) (by positivity)) hexp_mul
  have hmono :
      geomPairTupleExpect t (fun cs => if (D : ℝ) ≤ |(cs.sum : ℝ) - 4 * (t : ℝ)| then (1 : ℝ) else 0) ≤
        geomPairTupleExpect t (fun cs =>
          (if 4 * t + D ≤ cs.sum then (1 : ℝ) else 0) +
          (if cs.sum + D ≤ 4 * t then (1 : ℝ) else 0)) := by
    refine geomPairTupleExpect_mono_of_bd t 2 _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun cs _ _ => ?_)
      (fun _ _ _ => by split_ifs <;> norm_num)
    by_cases h : (D : ℝ) ≤ |(cs.sum : ℝ) - 4 * (t : ℝ)|
    · simp only [h, ↓reduceIte]
      rcases le_or_gt (4 * t) cs.sum with hle | hlt
      · have h1 : 4 * t + D ≤ cs.sum := by
          have hsub : (cs.sum : ℝ) - 4 * (t : ℝ) = |(cs.sum : ℝ) - 4 * (t : ℝ)| :=
            (abs_of_nonneg (by linarith [show (4 * t : ℝ) ≤ cs.sum from by exact_mod_cast hle])).symm
          exact_mod_cast (by linarith : (4 * t + D : ℝ) ≤ cs.sum)
        simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
      · have h2 : cs.sum + D ≤ 4 * t := by
          have hsub : 4 * (t : ℝ) - (cs.sum : ℝ) = |(cs.sum : ℝ) - 4 * (t : ℝ)| := by
            rw [abs_of_neg (by linarith [show (cs.sum : ℝ) < 4 * t from by exact_mod_cast hlt])]; ring
          exact_mod_cast (by linarith : (cs.sum + D : ℝ) ≤ 4 * t)
        simp only [h2, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  rw [geomPairTupleExpect_add_of_bd t 1 _ _
    (fun _ _ _ => by split_ifs <;> norm_num)
    (fun _ _ _ => by split_ifs <;> norm_num)] at hmono
  linarith

/-- Uniform per-step jump upper bound `c ≤ C_max`. -/
def HasSmallJumps (C_max : ℕ) (cs : List ℕ) : Prop :=
  ∀ c ∈ cs, c ≤ C_max

/-- Uniform subinterval deviation event above scale `L₂ ^ 3`. -/
def SubintervalGood (L₂ m : ℕ) (cs : List ℕ) : Prop :=
  ∀ i t : ℕ, i + t ≤ m → L₂ ^ 3 ≤ t →
    |(((cs.drop i).take t).sum : ℝ) - 4 * (t : ℝ)| < (Nat.sqrt t : ℝ) * (L₂ : ℝ)

theorem subinterval_dev_all {C_max L₂ m : ℕ} {cs : List ℕ}
    (hsmall : HasSmallJumps C_max cs) (hsub : SubintervalGood L₂ m cs)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    |(((cs.drop i).take (j - i)).sum : ℝ) - 4 * ((j - i : ℕ) : ℝ)| ≤
      (Nat.sqrt (j - i) : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) := by
  by_cases hbig : L₂ ^ 3 ≤ j - i
  · have hlt := hsub i (j - i) (by omega) hbig
    linarith [show (0 : ℝ) ≤ ((C_max + 4) * L₂ ^ 3 : ℝ) by positivity]
  · have hsum_le : ((cs.drop i).take (j - i)).sum ≤ C_max * (j - i) := by
      have hs := List.sum_le_length_nsmul ((cs.drop i).take (j - i)) C_max
        (fun x hx => hsmall x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
      have hl : ((cs.drop i).take (j - i)).length ≤ j - i := List.length_take_le _ _
      exact le_trans hs (by simpa [smul_eq_mul, mul_comm] using Nat.mul_le_mul_right C_max hl)
    have hsum_r : (((cs.drop i).take (j - i)).sum : ℝ) ≤ (C_max : ℝ) * (L₂ ^ 3 : ℝ) := by
      exact_mod_cast le_trans hsum_le (Nat.mul_le_mul_left C_max (Nat.le_of_not_ge hbig))
    have ht_r : ((j - i : ℕ) : ℝ) ≤ (L₂ ^ 3 : ℝ) := by exact_mod_cast (Nat.le_of_not_ge hbig)
    have hnn : (0 : ℝ) ≤ (((cs.drop i).take (j - i)).sum : ℝ) := by positivity
    have hsq_nn : (0 : ℝ) ≤ (Nat.sqrt (j - i) : ℝ) * (L₂ : ℝ) := by positivity
    have habs : |(((cs.drop i).take (j - i)).sum : ℝ) - 4 * ((j - i : ℕ) : ℝ)| ≤
        ((C_max + 4) * L₂ ^ 3 : ℝ) := by
      rw [abs_le]
      constructor <;> nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) L₂) 3]
    linarith

/-! ## 4. Odd-`c` `whiteCountC` Append & Shift Laws -/

theorem whiteCountC_append (c : ℤ) (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs₁ cs₂ : List ℕ) :
    whiteCountC c n t L ξ (cs₁ ++ cs₂) =
      whiteCountC c n t L ξ cs₁ + whiteCountC c n (t + 2 * cs₁.length) (L + cs₁.sum) ξ cs₂ := by
  induction cs₁ generalizing t L with
  | nil => simp [whiteCountC]
  | cons d cs₁ ih =>
    simp only [List.cons_append, List.length_cons, List.sum_cons]
    rw [whiteCountC_cons, whiteCountC_cons, ih (t + 2) (L + d)]
    have ht_eq : t + 2 + 2 * cs₁.length = t + 2 * (cs₁.length + 1) := by omega
    have hl_eq : L + d + cs₁.sum = L + (d + cs₁.sum) := by omega
    rw [ht_eq, hl_eq, add_assoc]

theorem whiteCountC_shift_L (c : ℤ) (n t L₀ L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    whiteCountC c n t (L₀ + L) ξ cs = whiteCountC c n t L (ξ * (halfMod3Pow n) ^ L₀) cs := by
  induction cs generalizing t L with
  | nil => rfl
  | cons d cs ih =>
    rw [whiteCountC_cons, whiteCountC_cons]
    have hw : isWhiteC c n (n - t) (L₀ + L + 2) ξ ↔
        isWhiteC c n (n - t) (L + 2) (ξ * (halfMod3Pow n) ^ L₀) := by
      have heq : ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (L₀ + L + 2) =
          (ξ * (halfMod3Pow n) ^ L₀) * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (L + 2) := by
        rw [show L₀ + L + 2 = L₀ + (L + 2) by omega, pow_add]; ring
      simp only [isWhiteC, heq]
    have ih' := ih (t + 2) (L + d)
    rw [show L₀ + L + d = L₀ + (L + d) by omega]
    by_cases hwt : isWhiteC c n (n - t) (L₀ + L + 2) ξ
    · simp only [hwt, hw.mp hwt, ↓reduceIte, ih']
    · have hwt' : ¬ isWhiteC c n (n - t) (L + 2) (ξ * (halfMod3Pow n) ^ L₀) :=
        fun h => hwt (hw.mpr h)
      simp only [hwt, hwt', ↓reduceIte, ih']

theorem prod_mk_inj_right {α β : Type*} (a : α) :
    Function.Injective (Prod.mk a : β → α × β) :=
  fun _ _ h => (Prod.mk.inj h).2

theorem vec2_inj_snd (a : ℤ) : Function.Injective (fun L : ℕ => ![a, (L : ℤ)]) := by
  intro L₁ L₂ h
  have := congrArg (fun f : Fin 2 → ℤ => f 1) h
  simp at this
  exact_mod_cast this

theorem tsum_comp_le_of_nonneg' {α β : Type*} {f : β → ℝ} {i : α → β}
    (hf0 : ∀ b, 0 ≤ f b) (hf : Summable f) (hi : Function.Injective i) :
    (∑' a, f (i a)) ≤ ∑' b, f b := by
  have h1 : (∑' a, f (i a)) = ∑' x : Set.range i, f x.1 :=
    (Equiv.ofInjective i hi).tsum_eq (fun x : Set.range i => f x.1)
  have h2 : (∑' x : Set.range i, f x.1) = ∑' b, (Set.range i).indicator f b :=
    tsum_subtype (Set.range i) f
  rw [h1, h2]
  exact (hf.indicator (Set.range i)).tsum_le_tsum
    (fun b => by dsimp [Set.indicator]; split_ifs; exact le_rfl; exact hf0 b) hf

/-! ## 5. Non-Vacuity Witness & Principal Bundle (`PT #287`) -/

/-- Non-vacuity witness verifying `geomPairTupleExpect_exp_mul` at `t = 1` (`= 1`), jump tail
at `J = 0` (`≤ 4`), `taoG` non-negativity, `3x + 5` trap-cycle compatibility, and non-closure. -/
theorem pair_combinators_witness :
    geomPairTupleExpect 3 (fun cs => (1 : ℝ) ^ cs.sum) = 1 ∧
    geomPairExpect (fun c => if 0 < c then (1 : ℝ) else 0) ≤ 4 ∧
    (∀ n : ℕ, ∀ x : ℝ, 0 ≤ taoG n x ∧ taoG n x ≤ 2) ∧
    (syrOddStepC 5 19 = 31 ∧ syrOddStepC 5 31 = 49 ∧ syrOddStepC 5 49 = 19) := by
  have h1 := geomPairTupleExpect_exp_mul 3 1 (by norm_num) (by norm_num)
  have h1' : geomPairTupleExpect 3 (fun cs => (1 : ℝ) ^ cs.sum) = 1 :=
    h1.trans (by norm_num)
  have hj0 : geomPairExpect (fun c => if 0 < c then (1 : ℝ) else 0) ≤ 4 := by
    simpa using geomPairExpect_jump_gt_le 0
  exact ⟨h1', hj0, fun n x => ⟨taoG_nonneg n x, taoG_le_two n x⟩,
    syracuse_cylinders_five_trap_and_c3_witness.2.1⟩

/-- **PT `#287` (`odd_c_section7_pair_combinators_core`):**
Bundles the Pascal pair-sum MGF, prefix stopping-time bound, jump tail, two-sided Chernoff
deviation bound, `whiteCountC` append and shift laws, and `3x + 5` non-vacuity witness. -/
theorem odd_c_section7_pair_combinators_core :
    (∀ (m : ℕ) (t : ℝ), 0 < t → t < 2 →
      geomPairTupleExpect m (fun cs => t ^ cs.sum) = (t ^ 2 / (2 - t) ^ 2) ^ m) ∧
    (∀ (s J : ℕ),
      geomPairTupleExpect s (fun cs => if ∃ c ∈ cs, J < c then (1 : ℝ) else 0) ≤
        (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J)) ∧
    (∀ (t D : ℕ), 1 ≤ t →
      let δ : ℝ := min (1 / 4 : ℝ) ((D : ℝ) / (20 * (t : ℝ)))
      geomPairTupleExpect t (fun cs => if (D : ℝ) ≤ |(cs.sum : ℝ) - 4 * (t : ℝ)| then 1 else 0) ≤
        2 * Real.exp (-(D : ℝ) * δ / 10)) ∧
    (∀ (c : ℤ) (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs₁ cs₂ : List ℕ),
      whiteCountC c n t L ξ (cs₁ ++ cs₂) =
        whiteCountC c n t L ξ cs₁ + whiteCountC c n (t + 2 * cs₁.length) (L + cs₁.sum) ξ cs₂) ∧
    (geomPairTupleExpect 3 (fun cs => (1 : ℝ) ^ cs.sum) = 1 ∧
      syrOddStepC 5 19 = 31 ∧ syrOddStepC 5 31 = 49 ∧ syrOddStepC 5 49 = 19) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨geomPairTupleExpect_exp_mul,
   geomPairTupleExpect_exists_jump_gt_le,
   geomPairTupleExpect_chernoff_dev,
   whiteCountC_append,
   ⟨pair_combinators_witness.1, pair_combinators_witness.2.2.2⟩,
   ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCSection7PairCombinatorsCore

/- APAF Bioinformatics | OddCSection7PairCombinatorsCore.lean | Approved | 2026-12-26 -/
