/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section7PairCombinators
import CollatzAnalytic.Section7RenewalStopEquivB
import CollatzAnalytic.Section7StripCovering
import CollatzAnalytic.Section7Lemma710LargeTriangles

/-!
# `CollatzAnalytic.Section7EpochSetup`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology CollatzLean
noncomputable section
open Classical

private theorem one_sub_sq_sq_inv_le_exp {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ14 : δ ≤ 1 / 4) :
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
      (fun cs _ _ hp => pow_le_pow_right₀ (by linarith) hp)
    have h1d_pos : 0 < 1 + δ := by linarith
    have h1s : 1 - δ ≠ 0 := by linarith
    have hrw1 : 2 - (1 + δ) = 1 - δ := by ring
    have hrhs_eq :
        ((1 + δ) ^ (4 * t + D))⁻¹ * ((1 + δ) ^ 2 / (2 - (1 + δ)) ^ 2) ^ t =
          (((1 - δ ^ 2) ^ 2)⁻¹) ^ t * ((1 + δ)⁻¹) ^ D := by
      rw [hrw1, pow_add, mul_inv, ← inv_pow, ← inv_pow]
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
            pow_le_pow_left₀ (by positivity) (one_sub_sq_sq_inv_le_exp hδ0 hδ14) t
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
        have h2cs : 2 * t ≤ cs.sum := by
          have hsum_ge : ∀ l : List ℕ, (∀ c ∈ l, 2 ≤ c) → 2 * l.length ≤ l.sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons x xs ihl =>
              have hx := hl x (by simp)
              have hxs := ihl fun y hy => hl y (by simp [hy])
              simp; omega
          have := hsum_ge cs h2
          omega
        simp only [show ¬ cs.sum + D ≤ 4 * t by omega, ↓reduceIte]
      rw [hzero]; positivity
    · have hD_le : D ≤ 2 * t := Nat.not_lt.mp hD2t
      have h1d_pos : 0 < 1 - δ := by linarith
      have h1s : 1 + δ ≠ 0 := by linarith
      have hmkv := geomPairTupleExpect_markov_exp t (fun cs => cs.sum + D ≤ 4 * t)
        (1 - δ) ((1 - δ) ^ (4 * t - D)) h1d_pos (by linarith) (pow_pos h1d_pos _)
        (fun cs _ _ hp => pow_le_pow_of_le_one h1d_pos.le (by linarith) (by omega : cs.sum ≤ 4 * t - D))
      have hrw1 : 2 - (1 - δ) = 1 + δ := by ring
      have h4t_eq : 4 * t = (4 * t - D) + D := by omega
      have hrhs_eq :
          ((1 - δ) ^ (4 * t - D))⁻¹ * ((1 - δ) ^ 2 / (2 - (1 - δ)) ^ 2) ^ t =
            (((1 - δ ^ 2) ^ 2)⁻¹) ^ t * (1 - δ) ^ D := by
        rw [hrw1]
        have hpow_split : ((1 - δ) ^ (4 * t - D))⁻¹ * (1 - δ) ^ (4 * t) = (1 - δ) ^ D := by
          rw [show (1 - δ) ^ (4 * t) = (1 - δ) ^ (4 * t - D) * (1 - δ) ^ D by
            rw [← pow_add, ← h4t_eq]]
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
        have heq2 : ((1 - δ) ^ (4 * t - D))⁻¹ * ((1 - δ) ^ 2 / (1 + δ) ^ 2) ^ t =
            (((1 - δ ^ 2) ^ 2)⁻¹) ^ t * (1 - δ) ^ D := by
          rw [heq1, ← mul_assoc, hpow_split, mul_comm]
        exact heq2
      have hterm1 : (((1 - δ ^ 2) ^ 2)⁻¹) ^ t ≤ Real.exp (4 * (t : ℝ) * δ ^ 2) := by
        calc (((1 - δ ^ 2) ^ 2)⁻¹) ^ t ≤ (Real.exp (4 * δ ^ 2)) ^ t :=
              pow_le_pow_left₀ (by positivity) (one_sub_sq_sq_inv_le_exp hδ0 hδ14) t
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
          have hr : (4 * t + D : ℝ) ≤ cs.sum := by linarith
          exact_mod_cast hr
        simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
      · have h2 : cs.sum + D ≤ 4 * t := by
          have hsub : 4 * (t : ℝ) - (cs.sum : ℝ) = |(cs.sum : ℝ) - 4 * (t : ℝ)| := by
            have hlt_r : (cs.sum : ℝ) - 4 * (t : ℝ) < 0 := by linarith [show (cs.sum : ℝ) < 4 * t from by exact_mod_cast hlt]
            rw [abs_of_neg hlt_r]; ring
          have hr : (cs.sum + D : ℝ) ≤ 4 * t := by linarith
          exact_mod_cast hr
        simp only [h2, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  rw [geomPairTupleExpect_add_of_bd t 1 _ _
    (fun _ _ _ => by split_ifs <;> norm_num)
    (fun _ _ _ => by split_ifs <;> norm_num)] at hmono
  linarith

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
    have hnn : (0 : ℝ) ≤ ((C_max + 4) * L₂ ^ 3 : ℝ) := by positivity
    linarith
  · have hlt : j - i < L₂ ^ 3 := Nat.lt_of_not_ge hbig
    have hsum_le : ((cs.drop i).take (j - i)).sum ≤ (j - i) * C_max := by
      have hmem : ∀ c ∈ (cs.drop i).take (j - i), c ≤ C_max := fun c hc =>
        hsmall c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
      have hlen_sub : ((cs.drop i).take (j - i)).length ≤ j - i := by
        simp [List.length_take, List.length_drop]
      calc ((cs.drop i).take (j - i)).sum ≤ ((cs.drop i).take (j - i)).length * C_max :=
            List.sum_le_length_nsmul _ _ hmem
        _ ≤ (j - i) * C_max := Nat.mul_le_mul_right C_max hlen_sub
    have hsum_r : (((cs.drop i).take (j - i)).sum : ℝ) ≤ (L₂ : ℝ) ^ 3 * (C_max : ℝ) := by
      have h1 : (((cs.drop i).take (j - i)).sum : ℝ) ≤ ((j - i : ℕ) : ℝ) * (C_max : ℝ) := by exact_mod_cast hsum_le
      have h2r : ((j - i : ℕ) : ℝ) ≤ (L₂ : ℝ) ^ 3 := by exact_mod_cast hlt.le
      nlinarith [show (0 : ℝ) ≤ C_max by positivity]
    have h4_r : 4 * ((j - i : ℕ) : ℝ) ≤ 4 * (L₂ : ℝ) ^ 3 := by
      have h2r : ((j - i : ℕ) : ℝ) ≤ (L₂ : ℝ) ^ 3 := by exact_mod_cast hlt.le
      linarith
    have hsum_nn : (0 : ℝ) ≤ (((cs.drop i).take (j - i)).sum : ℝ) := by positivity
    have h4_nn : (0 : ℝ) ≤ 4 * ((j - i : ℕ) : ℝ) := by positivity
    have hsqrt_nn : (0 : ℝ) ≤ (Nat.sqrt (j - i) : ℝ) * (L₂ : ℝ) := by positivity
    have hmul_eq : ((C_max + 4) * L₂ ^ 3 : ℝ) = (L₂ : ℝ) ^ 3 * (C_max : ℝ) + 4 * (L₂ : ℝ) ^ 3 := by
      push_cast; ring
    have habs : |(((cs.drop i).take (j - i)).sum : ℝ) - 4 * ((j - i : ℕ) : ℝ)| ≤
        ((C_max + 4) * L₂ ^ 3 : ℝ) := by
      rw [abs_le, hmul_eq]
      constructor <;> linarith
    linarith

private theorem geomPairTupleExpect_subinterval_single_bad (i t m L₂ : ℕ)
    (hit : i + t ≤ m) (hL : 2 ≤ L₂) (htL : L₂ ^ 3 ≤ t) :
    geomPairTupleExpect m
        (fun cs => if (Nat.sqrt t : ℝ) * (L₂ : ℝ) ≤
            |(((cs.drop i).take t).sum : ℝ) - 4 * (t : ℝ)| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by
  have ht4 : 4 ≤ t := by
    have h8 : 2 ^ 3 ≤ L₂ ^ 3 := Nat.pow_le_pow_left hL 3
    omega
  have ht1 : 1 ≤ t := by omega
  have hsub := geomPairTupleExpect_subslice i t m hit
    (fun ls => (Nat.sqrt t : ℝ) * (L₂ : ℝ) ≤ |(ls.sum : ℝ) - 4 * (t : ℝ)|)
  rw [hsub]
  set D : ℕ := Nat.sqrt t * L₂
  have hD_cast : (D : ℝ) = (Nat.sqrt t : ℝ) * (L₂ : ℝ) := by dsimp [D]; push_cast; rfl
  have hch := geomPairTupleExpect_chernoff_dev t D ht1
  dsimp only at hch
  rw [hD_cast] at hch
  have hle_exp : 2 * Real.exp (-(D : ℝ) * min (1 / 4 : ℝ) ((D : ℝ) / (20 * (t : ℝ))) / 10) ≤
      2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    have hsq_ge : (t : ℝ) / 4 ≤ (Nat.sqrt t : ℝ) ^ 2 := by
      have hs1 : 1 ≤ Nat.sqrt t := Nat.sqrt_pos.mpr (by omega)
      have hlt_sq : t < (Nat.sqrt t + 1) ^ 2 := by have h := Nat.lt_succ_sqrt t; nlinarith
      have h2s : Nat.sqrt t + 1 ≤ 2 * Nat.sqrt t := by omega
      have hlt4 : t < 4 * (Nat.sqrt t) ^ 2 := by
        calc t < (Nat.sqrt t + 1) ^ 2 := hlt_sq
          _ ≤ (2 * Nat.sqrt t) ^ 2 := Nat.pow_le_pow_left h2s 2
          _ = 4 * (Nat.sqrt t) ^ 2 := by ring
      have hlt4_r : (t : ℝ) < 4 * (Nat.sqrt t : ℝ) ^ 2 := by exact_mod_cast hlt4
      linarith
    by_cases hsmall : (D : ℝ) ≤ 5 * (t : ℝ)
    · have hmin : min (1 / 4 : ℝ) ((D : ℝ) / (20 * (t : ℝ))) = (D : ℝ) / (20 * (t : ℝ)) := by
        refine min_eq_right ?_; rw [div_le_iff₀ (by positivity)]; linarith
      rw [hmin]
      have hD2 : (t : ℝ) / 4 * (L₂ : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
        rw [hD_cast]
        calc (t : ℝ) / 4 * (L₂ : ℝ) ^ 2 ≤ (Nat.sqrt t : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hsq_ge (by positivity)
          _ = ((Nat.sqrt t : ℝ) * (L₂ : ℝ)) ^ 2 := by ring
      have hdiv : ((L₂ : ℝ) ^ 2) / 800 ≤ (D : ℝ) * ((D : ℝ) / (20 * (t : ℝ))) / 10 := by
        have hEq : (D : ℝ) * ((D : ℝ) / (20 * (t : ℝ))) / 10 = (D : ℝ) ^ 2 / (200 * (t : ℝ)) := by ring
        rw [hEq, le_div_iff₀ (by positivity)]
        calc (L₂ : ℝ) ^ 2 / 800 * (200 * (t : ℝ)) = (t : ℝ) / 4 * (L₂ : ℝ) ^ 2 := by ring
          _ ≤ (D : ℝ) ^ 2 := hD2
      linarith
    · have hbig : 5 * (t : ℝ) < (D : ℝ) := lt_of_not_ge hsmall
      have hmin : min (1 / 4 : ℝ) ((D : ℝ) / (20 * (t : ℝ))) = 1 / 4 := by
        refine min_eq_left ?_; rw [le_div_iff₀ (by positivity)]; linarith
      rw [hmin]
      have hL2_le_t : (L₂ : ℝ) ^ 2 ≤ (t : ℝ) := by
        have h1 : L₂ ^ 2 ≤ L₂ ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast le_trans h1 htL
      linarith
  rw [hD_cast] at hle_exp
  exact le_trans (le_trans (le_of_eq rfl) hch) hle_exp

theorem geomPairTupleExpect_subinterval_bad_le (m L₂ : ℕ) (hL : 2 ≤ L₂) :
    geomPairTupleExpect m (fun cs => if SubintervalGood L₂ m cs then (0 : ℝ) else 1) ≤
      2 * ((m : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by
  set S : Finset (ℕ × ℕ) :=
    (Finset.range m ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 ≤ m ∧ L₂ ^ 3 ≤ p.2)
  let Q : (ℕ × ℕ) → List ℕ → Prop := fun p cs =>
    (Nat.sqrt p.2 : ℝ) * (L₂ : ℝ) ≤ |(((cs.drop p.1).take p.2).sum : ℝ) - 4 * (p.2 : ℝ)|
  have himp : ∀ cs : List ℕ, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
      ¬ SubintervalGood L₂ m cs → ∃ p ∈ S, Q p cs := by
    intro cs _ _ hnot
    simp only [SubintervalGood, not_forall, not_lt] at hnot
    rcases hnot with ⟨i, t, hit, htL, hbad⟩
    have ht1 : 1 ≤ t := by
      have h1 : 1 ≤ L₂ ^ 3 := Nat.one_le_pow 3 L₂ (by omega)
      omega
    refine ⟨(i, t), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ⟨hit, htL⟩⟩, hbad⟩
  have hmono_u :
      geomPairTupleExpect m (fun cs => if ¬ SubintervalGood L₂ m cs then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m (fun cs => ∑ p ∈ S, if Q p cs then (1 : ℝ) else 0) := by
    refine geomPairTupleExpect_mono_of_bd m (S.card + 1 : ℝ) _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun cs hlen h2 => by
        by_cases hbad : ¬ SubintervalGood L₂ m cs
        · rcases himp cs hlen h2 hbad with ⟨p, hp, hq⟩
          simp only [hbad, ↓reduceIte]
          have h1s : (1 : ℝ) ≤ if Q p cs then 1 else 0 := by simp only [hq, ↓reduceIte, le_rfl]
          exact le_trans h1s (Finset.single_le_sum (f := fun p => if Q p cs then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hp)
        · simp only [hbad, ↓reduceIte]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      (fun cs _ _ => le_trans (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> norm_num)
        (by simp only [nsmul_eq_mul, mul_one]; linarith))
  have hunion :
      geomPairTupleExpect m (fun cs => if ¬ SubintervalGood L₂ m cs then (1 : ℝ) else 0) ≤
        ∑ p ∈ S, geomPairTupleExpect m (fun cs => if Q p cs then (1 : ℝ) else 0) :=
    le_trans hmono_u (geomPairTupleExpect_finset_sum_le S m (fun p cs => if Q p cs then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num))
  have hcongr : geomPairTupleExpect m (fun cs => if SubintervalGood L₂ m cs then (0 : ℝ) else 1) =
      geomPairTupleExpect m (fun cs => if ¬ SubintervalGood L₂ m cs then (1 : ℝ) else 0) :=
    geomPairTupleExpect_congr_len m _ _ fun cs _ _ => by by_cases h : SubintervalGood L₂ m cs <;> simp [h]
  rw [hcongr]
  have hterm : ∀ p ∈ S, geomPairTupleExpect m (fun cs => if Q p cs then (1 : ℝ) else 0) ≤
      2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := fun p hp => by
    rcases (Finset.mem_filter.mp hp).2 with ⟨hit, htL⟩
    exact geomPairTupleExpect_subinterval_single_bad p.1 p.2 m L₂ hit hL htL
  have hsum_bd : ∑ p ∈ S, geomPairTupleExpect m (fun cs => if Q p cs then (1 : ℝ) else 0) ≤
      (S.card : ℝ) * (2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800)) :=
    le_trans (Finset.sum_le_sum hterm) (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcard_le : S.card ≤ m ^ 2 := by
    let S' := (Finset.range m ×ˢ (Finset.Icc 1 m)).filter (fun p => p.1 + p.2 ≤ m ∧ L₂ ^ 3 ≤ p.2)
    have hsub : S ⊆ S' := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hm, hit, htL⟩
      rcases Finset.mem_product.mp hm with ⟨hp1, hp2⟩
      have hp2_1 : 1 ≤ p.2 := le_trans (Nat.one_le_pow 3 L₂ (by omega)) htL
      have hp2_m : p.2 ≤ m := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, Finset.mem_Icc.mpr ⟨hp2_1, hp2_m⟩⟩, hit, htL⟩
    have hc1 : S.card ≤ S'.card := Finset.card_le_card hsub
    have hc2 : S'.card ≤ (Finset.range m ×ˢ Finset.Icc 1 m).card := Finset.card_le_card (Finset.filter_subset _ _)
    have hc3 : (Finset.range m ×ˢ Finset.Icc 1 m).card = m ^ 2 := by
      rw [Finset.card_product, Finset.card_range, Nat.card_Icc]; simp [sq]
    omega
  have hcard_r : (S.card : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hcard_le
  calc geomPairTupleExpect m (fun cs => if ¬ SubintervalGood L₂ m cs then (1 : ℝ) else 0)
      ≤ ∑ p ∈ S, geomPairTupleExpect m (fun cs => if Q p cs then (1 : ℝ) else 0) := hunion
    _ ≤ (S.card : ℝ) * (2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800)) := hsum_bd
    _ ≤ ((m : ℝ) ^ 2) * (2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800)) :=
        mul_le_mul_of_nonneg_right hcard_r (by positivity)
    _ = 2 * ((m : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by ring

structure EpochTrk where
  curL : ℕ
  steps : ℕ
  curWall : Option ℕ
  epCount : ℕ

def initEpochTrk (L₀ : ℕ) : EpochTrk :=
  { curL := L₀ + 2, steps := 0, curWall := none, epCount := 0 }

def trkClear (st : EpochTrk) : Bool :=
  match st.curWall with
  | none => true
  | some w => decide (w < st.curL)

def stepEpochTrk (n t_s : ℕ) (ξ : ZMod (3 ^ n)) (st : EpochTrk) (c : ℕ) : EpochTrk :=
  let clear := trkClear st
  let enter := clear && decide (isBlack n (n - (t_s + 2 * st.steps)) st.curL ξ)
  let curWall' :=
    if clear then
      if enter then some (pointWall n (n - (t_s + 2 * st.steps)) st.curL ξ) else none
    else st.curWall
  let epCount' := if enter then st.epCount + 1 else st.epCount
  { curL := st.curL + c, steps := st.steps + 1, curWall := curWall', epCount := epCount' }

def runEpochTrk (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (pref : List ℕ) : EpochTrk :=
  pref.foldl (stepEpochTrk n t_s ξ) (initEpochTrk L₀)

def isEpochStartAt (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (z : ℕ) (pref : List ℕ) : Bool :=
  let st := runEpochTrk n t_s L₀ ξ pref
  trkClear st && decide (isBlack n (n - (t_s + 2 * st.steps)) st.curL ξ) && decide (st.epCount = z)

private theorem foldl_stepEpochTrk_steps_curL_mono (n t_s : ℕ) (ξ : ZMod (3 ^ n))
    (st : EpochTrk) (l : List ℕ) :
    (l.foldl (stepEpochTrk n t_s ξ) st).steps = st.steps + l.length ∧
      (l.foldl (stepEpochTrk n t_s ξ) st).curL = st.curL + l.sum ∧
      st.epCount ≤ (l.foldl (stepEpochTrk n t_s ξ) st).epCount := by
  induction l generalizing st with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons, List.length_cons, List.sum_cons]
    have h1 := ih (stepEpochTrk n t_s ξ st c)
    have hstep : (stepEpochTrk n t_s ξ st c).steps = st.steps + 1 := rfl
    have hcurL : (stepEpochTrk n t_s ξ st c).curL = st.curL + c := rfl
    have hep : st.epCount ≤ (stepEpochTrk n t_s ξ st c).epCount := by
      dsimp [stepEpochTrk]; split_ifs <;> omega
    omega

theorem runEpochTrk_steps (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (pref : List ℕ) :
    (runEpochTrk n t_s L₀ ξ pref).steps = pref.length := by
  simpa [runEpochTrk, initEpochTrk] using (foldl_stepEpochTrk_steps_curL_mono n t_s ξ (initEpochTrk L₀) pref).1

theorem runEpochTrk_curL (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (pref : List ℕ) :
    (runEpochTrk n t_s L₀ ξ pref).curL = L₀ + 2 + pref.sum := by
  simpa [runEpochTrk, initEpochTrk, add_assoc] using (foldl_stepEpochTrk_steps_curL_mono n t_s ξ (initEpochTrk L₀) pref).2.1

theorem runEpochTrk_append (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (a b : List ℕ) :
    runEpochTrk n t_s L₀ ξ (a ++ b) = b.foldl (stepEpochTrk n t_s ξ) (runEpochTrk n t_s L₀ ξ a) :=
  List.foldl_append

theorem isEpochStartAt_unique (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (z : ℕ) (a b : List ℕ)
    (ha : isEpochStartAt n t_s L₀ ξ z a = true) (hb : b ≠ []) :
    isEpochStartAt n t_s L₀ ξ z (a ++ b) = false := by
  cases b with
  | nil => exact absurd rfl hb
  | cons c b' =>
    unfold isEpochStartAt at ha ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    rcases ha with ⟨⟨hclr, hblk⟩, hep⟩
    have hstep_ep : (stepEpochTrk n t_s ξ (runEpochTrk n t_s L₀ ξ a) c).epCount = z + 1 := by
      dsimp [stepEpochTrk]
      have hent : (trkClear (runEpochTrk n t_s L₀ ξ a) &&
          decide (isBlack n (n - (t_s + 2 * (runEpochTrk n t_s L₀ ξ a).steps))
            (runEpochTrk n t_s L₀ ξ a).curL ξ)) = true := by simp [hclr, hblk]
      simp [hent, hep]
    have hmono := (foldl_stepEpochTrk_steps_curL_mono n t_s ξ
      (stepEpochTrk n t_s ξ (runEpochTrk n t_s L₀ ξ a) c) b').2.2
    rw [runEpochTrk_append, List.foldl_cons]
    have hgt : z < (b'.foldl (stepEpochTrk n t_s ξ)
        (stepEpochTrk n t_s ξ (runEpochTrk n t_s L₀ ξ a) c)).epCount := by omega
    simp [Nat.ne_of_gt hgt]

def epochCount (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) : ℕ :=
  (runEpochTrk n t_s L₀ ξ cs).epCount

theorem runEpochTrk_epCount_mono {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    {i j : ℕ} (hij : i ≤ j) :
    (runEpochTrk n t_s L₀ ξ (cs.take i)).epCount ≤
      (runEpochTrk n t_s L₀ ξ (cs.take j)).epCount := by
  have hsplit : cs.take j = cs.take i ++ (cs.take j).drop i := by
    have h := (List.take_append_drop i (cs.take j)).symm
    rwa [List.take_take, Nat.min_eq_left hij] at h
  rw [hsplit, runEpochTrk_append]
  exact (foldl_stepEpochTrk_steps_curL_mono n t_s ξ _ _).2.2

private theorem exists_epochStartStep {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} (cs : List ℕ)
    {z : ℕ} (hz : z < epochCount n t_s L₀ ξ cs) :
    ∃ j < cs.length, isEpochStartAt n t_s L₀ ξ z (cs.take j) = true := by
  have hP : ∃ k ≤ cs.length, z < (runEpochTrk n t_s L₀ ξ (cs.take k)).epCount :=
    ⟨cs.length, le_rfl, by simpa [epochCount] using hz⟩
  let S := (Finset.range (cs.length + 1)).filter
    fun k => z < (runEpochTrk n t_s L₀ ξ (cs.take k)).epCount
  have hne : S.Nonempty := ⟨cs.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    by simpa [epochCount] using hz⟩⟩
  let k := S.min' hne
  have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
  have hk_lt : k ≤ cs.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem.1)
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hzero : (runEpochTrk n t_s L₀ ξ (cs.take k)).epCount = 0 := by
      rw [hk0, List.take_zero]
      rfl
    have hlt := hk_mem.2
    rw [hzero] at hlt
    omega
  let j := k - 1
  have hj_lt : j < cs.length := by omega
  have hj_le : (runEpochTrk n t_s L₀ ξ (cs.take j)).epCount ≤ z := by
    by_contra hgt
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.not_le.mp hgt⟩
    have := Finset.min'_le S j hj_mem
    omega
  have htake_k : cs.take k = cs.take j ++ [cs[j]] := by
    have h := List.take_succ_eq_append_getElem (i := j) (l := cs) hj_lt
    simpa [j, show j + 1 = k by omega] using h
  have hstep_ep : (stepEpochTrk n t_s ξ (runEpochTrk n t_s L₀ ξ (cs.take j)) cs[j]).epCount =
      (runEpochTrk n t_s L₀ ξ (cs.take j)).epCount +
        (if trkClear (runEpochTrk n t_s L₀ ξ (cs.take j)) &&
            decide (isBlack n (n - (t_s + 2 * (runEpochTrk n t_s L₀ ξ (cs.take j)).steps))
              (runEpochTrk n t_s L₀ ξ (cs.take j)).curL ξ)
          then 1 else 0) := by
    dsimp [stepEpochTrk]; split_ifs <;> omega
  have hinc : (runEpochTrk n t_s L₀ ξ (cs.take k)).epCount =
      (stepEpochTrk n t_s ξ (runEpochTrk n t_s L₀ ξ (cs.take j)) cs[j]).epCount := by
    rw [htake_k, runEpochTrk_append]; rfl
  have h_eq : (runEpochTrk n t_s L₀ ξ (cs.take j)).epCount = z := by
    have := hk_mem.2
    rw [hinc, hstep_ep] at this
    split_ifs at this <;> omega
  have hent_true : (trkClear (runEpochTrk n t_s L₀ ξ (cs.take j)) &&
      decide (isBlack n (n - (t_s + 2 * (runEpochTrk n t_s L₀ ξ (cs.take j)).steps))
        (runEpochTrk n t_s L₀ ξ (cs.take j)).curL ξ)) = true := by
    have := hk_mem.2
    rw [hinc, hstep_ep] at this
    by_contra hnot
    simp only [Bool.not_eq_true] at hnot
    simp [hnot] at this
    omega
  refine ⟨j, hj_lt, ?_⟩
  unfold isEpochStartAt
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hent_true
  exact ⟨hent_true, h_eq⟩

noncomputable def epochStartStep (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (z : ℕ) : ℕ :=
  if h : z < epochCount n t_s L₀ ξ cs then Classical.choose (exists_epochStartStep cs h) else cs.length

theorem epochStartStep_spec {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ} {z : ℕ}
    (hz : z < epochCount n t_s L₀ ξ cs) :
    epochStartStep n t_s L₀ ξ cs z < cs.length ∧
      isEpochStartAt n t_s L₀ ξ z (cs.take (epochStartStep n t_s L₀ ξ cs z)) = true := by
  simp only [epochStartStep, hz, ↓reduceDIte]
  exact Classical.choose_spec (exists_epochStartStep cs hz)

def epochWidth (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (z : ℕ) : ℕ :=
  let s := epochStartStep n t_s L₀ ξ cs z
  pointVal2 n (n - (t_s + 2 * s)) (L₀ + 2 + (cs.take s).sum) ξ

def epochWall (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (z : ℕ) : ℕ :=
  let s := epochStartStep n t_s L₀ ξ cs z
  pointWall n (n - (t_s + 2 * s)) (L₀ + 2 + (cs.take s).sum) ξ

noncomputable def epochEndStep (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (z : ℕ) : ℕ :=
  let s := epochStartStep n t_s L₀ ξ cs z
  let w := epochWall n t_s L₀ ξ cs z
  let E := (Finset.range (cs.length + 1)).filter
    fun j => s < j ∧ (w < L₀ + 2 + (cs.take j).sum ∨ j = cs.length)
  if h : E.Nonempty then E.min' h else cs.length

theorem epochEndStep_bounds {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ} {z : ℕ}
    (hz : z < epochCount n t_s L₀ ξ cs) :
    epochStartStep n t_s L₀ ξ cs z < epochEndStep n t_s L₀ ξ cs z ∧
      epochEndStep n t_s L₀ ξ cs z ≤ cs.length ∧
      (∀ j, epochStartStep n t_s L₀ ξ cs z < j → j < epochEndStep n t_s L₀ ξ cs z →
        L₀ + 2 + (cs.take j).sum ≤ epochWall n t_s L₀ ξ cs z) ∧
      (epochEndStep n t_s L₀ ξ cs z < cs.length →
        epochWall n t_s L₀ ξ cs z < L₀ + 2 + (cs.take (epochEndStep n t_s L₀ ξ cs z)).sum) := by
  have hs_lt := (epochStartStep_spec hz).1
  unfold epochEndStep
  dsimp only
  set s := epochStartStep n t_s L₀ ξ cs z
  set w := epochWall n t_s L₀ ξ cs z
  set E := (Finset.range (cs.length + 1)).filter
    fun j => s < j ∧ (w < L₀ + 2 + (cs.take j).sum ∨ j = cs.length)
  have hlen_mem : cs.length ∈ E :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs_lt, Or.inr rfl⟩
  have hne : E.Nonempty := ⟨cs.length, hlen_mem⟩
  simp only [hne, ↓reduceDIte]
  have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem E hne)
  have hmin_lt : s < E.min' hne := hmin_mem.2.1
  have hmin_le : E.min' hne ≤ cs.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmin_mem.1)
  refine ⟨hmin_lt, hmin_le, ?_, ?_⟩
  · intro j hlj hjlt
    by_contra hnot
    have hj_mem : j ∈ E := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hlj, Or.inl (Nat.not_le.mp hnot)⟩
    have := Finset.min'_le E j hj_mem
    omega
  · intro hlt
    rcases hmin_mem.2.2 with hw | heq
    · exact hw
    · omega

private theorem runEpochTrk_during_epoch {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ} {z : ℕ}
    (hz : z < epochCount n t_s L₀ ξ cs) :
    ∀ j, epochStartStep n t_s L₀ ξ cs z < j → j ≤ epochEndStep n t_s L₀ ξ cs z →
      (runEpochTrk n t_s L₀ ξ (cs.take j)).curWall = some (epochWall n t_s L₀ ξ cs z) ∧
        (runEpochTrk n t_s L₀ ξ (cs.take j)).epCount = z + 1 := by
  have hspec := epochStartStep_spec hz
  have heb := epochEndStep_bounds hz
  set s := epochStartStep n t_s L₀ ξ cs z
  set w := epochWall n t_s L₀ ξ cs z
  intro j hlt hjle
  obtain ⟨d, rfl⟩ : ∃ d, j = s + 1 + d := ⟨j - (s + 1), by omega⟩
  induction d with
  | zero =>
    have htake : cs.take (s + 1) = cs.take s ++ [cs[s]] :=
      List.take_succ_eq_append_getElem hspec.1
    rw [htake, runEpochTrk_append, List.foldl_cons, List.foldl_nil]
    have hst := hspec.2
    unfold isEpochStartAt at hst
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
    dsimp [stepEpochTrk]
    simp only [hst.1.1, hst.1.2, decide_true, Bool.and_self, ↓reduceIte, hst.2]
    have hweq : pointWall n (n - (t_s + 2 * (runEpochTrk n t_s L₀ ξ (cs.take s)).steps))
        (runEpochTrk n t_s L₀ ξ (cs.take s)).curL ξ = w := by
      dsimp [w, epochWall]
      rw [runEpochTrk_steps, runEpochTrk_curL, List.length_take_of_le hspec.1.le]
    exact ⟨by simp only [hweq], trivial⟩
  | succ d ih =>
    have ih' := ih (by omega) (by omega)
    have hs1d_lt : s + 1 + d < cs.length := by omega
    have htake : cs.take (s + 1 + (d + 1)) = cs.take (s + 1 + d) ++ [cs[s + 1 + d]] :=
      List.take_succ_eq_append_getElem hs1d_lt
    rw [htake, runEpochTrk_append, List.foldl_cons, List.foldl_nil]
    have hw_le : L₀ + 2 + (cs.take (s + 1 + d)).sum ≤ w := heb.2.2.1 _ (by omega) (by omega)
    have hclr : trkClear (runEpochTrk n t_s L₀ ξ (cs.take (s + 1 + d))) = false := by
      dsimp [trkClear]
      rw [ih'.1, runEpochTrk_curL]
      simp [Nat.not_lt.mpr hw_le]
    dsimp [stepEpochTrk]
    simp [hclr, ih'.1, ih'.2]

theorem epoch_order {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ} {x y : ℕ}
    (hxy : x < y) (hy : y < epochCount n t_s L₀ ξ cs) :
    epochEndStep n t_s L₀ ξ cs x ≤ epochStartStep n t_s L₀ ξ cs y := by
  have hx := lt_trans hxy hy
  have hdur := runEpochTrk_during_epoch hx
  have hsy := epochStartStep_spec hy
  have hsy_ep : (runEpochTrk n t_s L₀ ξ (cs.take (epochStartStep n t_s L₀ ξ cs y))).epCount = y := by
    have h := hsy.2; unfold isEpochStartAt at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  by_contra hlt
  have h_le : epochStartStep n t_s L₀ ξ cs y < epochEndStep n t_s L₀ ξ cs x := Nat.lt_of_not_ge hlt
  have hsx_lt_sy : epochStartStep n t_s L₀ ξ cs x < epochStartStep n t_s L₀ ξ cs y := by
    by_contra hnot
    have h_le2 : epochStartStep n t_s L₀ ξ cs y ≤ epochStartStep n t_s L₀ ξ cs x := Nat.not_lt.mp hnot
    have hm := runEpochTrk_epCount_mono (n := n) (t_s := t_s) (L₀ := L₀) (ξ := ξ) (cs := cs) h_le2
    have hx_ep : (runEpochTrk n t_s L₀ ξ (cs.take (epochStartStep n t_s L₀ ξ cs x))).epCount = x := by
      have h := (epochStartStep_spec hx).2; unfold isEpochStartAt at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
    rw [hsy_ep, hx_ep] at hm
    omega
  have hst_sy := hsy.2
  unfold isEpochStartAt at hst_sy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_sy
  have hdur_w := (hdur _ hsx_lt_sy h_le.le).1
  have hw_le : L₀ + 2 + (cs.take (epochStartStep n t_s L₀ ξ cs y)).sum ≤ epochWall n t_s L₀ ξ cs x :=
    (epochEndStep_bounds hx).2.2.1 _ hsx_lt_sy h_le
  have hclr_f : trkClear (runEpochTrk n t_s L₀ ξ (cs.take (epochStartStep n t_s L₀ ξ cs y))) = false := by
    dsimp [trkClear]
    rw [hdur_w, runEpochTrk_curL]
    simp [Nat.not_lt.mpr hw_le]
  rw [hst_sy.1.1] at hclr_f
  cases hclr_f

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7EpochSetup.lean | Approved | 2026-12-07 -/
