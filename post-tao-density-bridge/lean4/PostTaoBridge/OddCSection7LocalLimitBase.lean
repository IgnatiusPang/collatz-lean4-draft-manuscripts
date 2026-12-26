/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCSection7NegBinPMFBase
import PostTaoBridge.OddCSection7LargeTrianglesCore

/-!
# Odd-`c` Section 7 Discrete 1D Local-Limit Theorem & Unconditional Lemma 7.10

Discharges `hpt` in `OddCSection7LargeTrianglesCore.tao_lemma_7_10_large_triangles_c` using
convolution (`j = j / 2 + (j - j / 2)`), `OddCSection7NegBinPMFBase.geomPairTupleExpect_sum_eq_sup_le`,
and `OddCSection7PairCombinatorsCore.geomPairTupleExpect_chernoff_dev` (zero Stirling, zero 2D
integrals), defining `kc710C`, `c1_710C`, `c1_710C_pos`, and unconditional
`tao_lemma_7_10_large_triangles_c_uncond`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSection7LocalLimitBase

open scoped BigOperators
open PostTaoBridge.OddCSection7TriangleGeometryBase
open PostTaoBridge.OddCSection7PairExpectationBase
open PostTaoBridge.OddCSection7PairCombinatorsBase
open PostTaoBridge.OddCSection7PairCombinatorsCore
open PostTaoBridge.OddCSection7WallCoordinatesBase
open PostTaoBridge.OddCSection7LargeTrianglesCore
open PostTaoBridge.OddCSection7NegBinPMFBase

noncomputable section
open Classical

theorem geomPairTupleExpect_sum_eq_conv (a b L₀ : ℕ) :
    geomPairTupleExpect (a + b) (fun l => if l.sum = L₀ then (1 : ℝ) else 0) =
      ∑ x ∈ Finset.range (L₀ + 1),
        geomPairTupleExpect a (fun l₁ => if l₁.sum = x then (1 : ℝ) else 0) *
          geomPairTupleExpect b (fun l₂ => if l₂.sum = L₀ - x then (1 : ℝ) else 0) := by
  induction a generalizing L₀ with
  | zero =>
    simp only [zero_add, geomPairTupleExpect, List.sum_nil]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  | succ a ih =>
    rw [Nat.succ_add]
    have hcon :
        geomPairExpect (fun d => geomPairTupleExpect (a + b)
          (fun l => if (d :: l).sum = L₀ then (1 : ℝ) else 0)) =
        geomPairExpect (fun d => if d ≤ L₀ then
          geomPairTupleExpect (a + b) (fun l => if l.sum = L₀ - d then (1 : ℝ) else 0) else 0) := by
      unfold geomPairExpect; congr 1; funext s; congr 1; dsimp only
      by_cases hd : s + 2 ≤ L₀
      · simp only [hd, ↓reduceIte]
        exact geomPairTupleExpect_congr_len (a + b) _ _ fun l _ _ => by
          by_cases h : l.sum = L₀ - (s + 2)
          · simp only [List.sum_cons, h, show s + 2 + (L₀ - (s + 2)) = L₀ by omega, ↓reduceIte]
          · simp only [List.sum_cons, show s + 2 + l.sum ≠ L₀ by omega, h, ↓reduceIte]
      · simp only [hd, ↓reduceIte]
        exact (geomPairTupleExpect_congr_len (a + b) _ (fun _ => 0) fun l _ _ => by
          simp [List.sum_cons, show s + 2 + l.sum ≠ L₀ by omega]).trans (geomPairTupleExpect_const _ 0)
    rw [show geomPairTupleExpect (a + b + 1) (fun l => if l.sum = L₀ then (1 : ℝ) else 0) =
          geomPairExpect (fun d => geomPairTupleExpect (a + b)
            (fun l => if (d :: l).sum = L₀ then (1 : ℝ) else 0)) from rfl,
      hcon, geomPairExpect_ind_eq_sum_range L₀ _ (fun d hd => by simp [show ¬ d ≤ L₀ by omega])]
    have hLhs :
        ∑ d ∈ Finset.range (L₀ + 1), pascalW d *
          (if d ≤ L₀ then geomPairTupleExpect (a + b)
            (fun l => if l.sum = L₀ - d then (1 : ℝ) else 0) else 0) =
        ∑ d ∈ Finset.range (L₀ + 1), ∑ y ∈ Finset.range (L₀ - d + 1),
          pascalW d * geomPairTupleExpect a (fun l₁ => if l₁.sum = y then (1 : ℝ) else 0) *
            geomPairTupleExpect b (fun l₂ => if l₂.sum = L₀ - d - y then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_le : d ≤ L₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      simp only [hd_le, ↓reduceIte, ih (L₀ - d), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hLhs]
    have hRhs :
        ∑ x ∈ Finset.range (L₀ + 1),
          geomPairTupleExpect (a + 1) (fun l₁ => if l₁.sum = x then (1 : ℝ) else 0) *
            geomPairTupleExpect b (fun l₂ => if l₂.sum = L₀ - x then (1 : ℝ) else 0) =
        ∑ x ∈ Finset.range (L₀ + 1), ∑ d ∈ Finset.range (x + 1),
          pascalW d * geomPairTupleExpect a (fun l₁ => if l₁.sum = x - d then (1 : ℝ) else 0) *
            geomPairTupleExpect b (fun l₂ => if l₂.sum = L₀ - x then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 :
          geomPairExpect (fun d => geomPairTupleExpect a
            (fun l₁ => if (d :: l₁).sum = x then (1 : ℝ) else 0)) =
          geomPairExpect (fun d => if d ≤ x then
            geomPairTupleExpect a (fun l₁ => if l₁.sum = x - d then (1 : ℝ) else 0) else 0) := by
        unfold geomPairExpect; congr 1; funext s; congr 1; dsimp only
        by_cases hd : s + 2 ≤ x
        · simp only [hd, ↓reduceIte]
          exact geomPairTupleExpect_congr_len a _ _ fun l _ _ => by
            by_cases h : l.sum = x - (s + 2)
            · simp only [List.sum_cons, h, show s + 2 + (x - (s + 2)) = x by omega, ↓reduceIte]
            · simp only [List.sum_cons, show s + 2 + l.sum ≠ x by omega, h, ↓reduceIte]
        · simp only [hd, ↓reduceIte]
          exact (geomPairTupleExpect_congr_len a _ (fun _ => 0) fun l _ _ => by
            simp [List.sum_cons, show s + 2 + l.sum ≠ x by omega]).trans (geomPairTupleExpect_const _ 0)
      rw [show geomPairTupleExpect (a + 1) (fun l₁ => if l₁.sum = x then (1 : ℝ) else 0) =
            geomPairExpect (fun d => geomPairTupleExpect a
              (fun l₁ => if (d :: l₁).sum = x then (1 : ℝ) else 0)) from rfl,
        h1, geomPairExpect_ind_eq_sum_range x _ (fun d hd => by simp [show ¬ d ≤ x by omega]),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => by
        simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)]
    rw [hRhs]
    let T := (Finset.range (L₀ + 1) ×ˢ Finset.range (L₀ + 1)).filter (fun p => p.1 + p.2 ≤ L₀)
    have hL_tri :
        ∑ d ∈ Finset.range (L₀ + 1), ∑ y ∈ Finset.range (L₀ - d + 1),
          pascalW d * geomPairTupleExpect a (fun l₁ => if l₁.sum = y then (1 : ℝ) else 0) *
            geomPairTupleExpect b (fun l₂ => if l₂.sum = L₀ - d - y then (1 : ℝ) else 0) =
        ∑ p ∈ T, pascalW p.1 * geomPairTupleExpect a (fun l₁ => if l₁.sum = p.2 then (1 : ℝ) else 0) *
          geomPairTupleExpect b (fun l₂ => if l₂.sum = L₀ - (p.1 + p.2) then (1 : ℝ) else 0) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
        have hd := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
        have hy := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
          Nat.le_of_lt_succ (by omega : p.1 + p.2 < L₀ + 1)⟩
      · intro p₁ _ p₂ _ h; cases p₁; cases p₂; simp at h; rcases h with ⟨rfl, rfl⟩; rfl
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hprod, hle⟩
        rcases Finset.mem_product.mp hprod with ⟨hq1, _⟩
        exact ⟨⟨q.1, q.2⟩, Finset.mem_sigma.mpr ⟨hq1, Finset.mem_range.mpr (by dsimp only; omega)⟩, rfl⟩
      · intro p _; simp [Nat.sub_sub]
    have hR_tri :
        ∑ x ∈ Finset.range (L₀ + 1), ∑ d ∈ Finset.range (x + 1),
          pascalW d * geomPairTupleExpect a (fun l₁ => if l₁.sum = x - d then (1 : ℝ) else 0) *
            geomPairTupleExpect b (fun l₂ => if l₂.sum = L₀ - x then (1 : ℝ) else 0) =
        ∑ p ∈ T, pascalW p.1 * geomPairTupleExpect a (fun l₁ => if l₁.sum = p.2 then (1 : ℝ) else 0) *
          geomPairTupleExpect b (fun l₂ => if l₂.sum = L₀ - (p.1 + p.2) then (1 : ℝ) else 0) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
        have hx := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
        have hd := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
        have hsum_le : p.2 + (p.1 - p.2) ≤ L₀ := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hsum_le⟩
      · intro p₁ hp₁ p₂ hp₂ h
        rcases Finset.mem_sigma.mp hp₁ with ⟨_, h1d⟩
        rcases Finset.mem_sigma.mp hp₂ with ⟨_, h2d⟩
        have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1d)
        have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2d)
        cases p₁ with | mk x₁ d₁ =>
        cases p₂ with | mk x₂ d₂ =>
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨hd, hy⟩; dsimp only at h1 h2; congr 1; omega
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨_, hle⟩
        exact ⟨⟨q.1 + q.2, q.1⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
            Finset.mem_range.mpr (by dsimp only; omega)⟩,
          by simp⟩
      · intro p hp
        have hd := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).2)
        simp [Nat.add_sub_cancel' hd]
    rw [hL_tri, hR_tri]

theorem geomPairTupleExpect_sum_dev_le (k L₀ D : ℕ) (hk : 1 ≤ k) :
    ∑ x ∈ (Finset.range (L₀ + 1)).filter (fun x : ℕ => (D : ℝ) ≤ |(x : ℝ) - 4 * (k : ℝ)|),
        geomPairTupleExpect k (fun l => if l.sum = x then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(D : ℝ) * min (1 / 4 : ℝ) ((D : ℝ) / (20 * (k : ℝ))) / 10) := by
  let S : Finset ℕ := (Finset.range (L₀ + 1)).filter (fun x : ℕ => (D : ℝ) ≤ |(x : ℝ) - 4 * (k : ℝ)|)
  have hsum_eq :
      ∑ x ∈ S, geomPairTupleExpect k (fun l => if l.sum = x then (1 : ℝ) else 0) =
        geomPairTupleExpect k (fun l => ∑ x ∈ S, if l.sum = x then (1 : ℝ) else 0) := by
    induction S using Finset.induction_on with
    | empty => simp [geomPairTupleExpect_const]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      symm
      calc geomPairTupleExpect k (fun l => ∑ x ∈ insert a s, if l.sum = x then (1 : ℝ) else 0)
          = geomPairTupleExpect k (fun l =>
              (if l.sum = a then (1 : ℝ) else 0) + ∑ x ∈ s, if l.sum = x then (1 : ℝ) else 0) :=
            geomPairTupleExpect_congr_len k _ _ fun l _ _ => Finset.sum_insert ha
        _ = geomPairTupleExpect k (fun l => if l.sum = a then (1 : ℝ) else 0) +
              geomPairTupleExpect k (fun l => ∑ x ∈ s, if l.sum = x then (1 : ℝ) else 0) :=
            geomPairTupleExpect_add_of_bd k ((s.card + 1 : ℕ) : ℝ) _ _
              (fun _ _ _ => ⟨by split_ifs <;> norm_num,
                by split_ifs <;> [push_cast; push_cast] <;> linarith [Nat.cast_nonneg (α := ℝ) s.card]⟩)
              (fun _ _ _ => ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num,
                le_trans (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> norm_num)
                  (by simp only [nsmul_eq_mul, mul_one]; push_cast; linarith)⟩)
  change ∑ x ∈ S, geomPairTupleExpect k (fun l => if l.sum = x then (1 : ℝ) else 0) ≤ _
  rw [hsum_eq]
  have hmono :
      geomPairTupleExpect k (fun l => ∑ x ∈ S, if l.sum = x then (1 : ℝ) else 0) ≤
        geomPairTupleExpect k (fun l => if (D : ℝ) ≤ |(l.sum : ℝ) - 4 * (k : ℝ)| then (1 : ℝ) else 0) := by
    refine geomPairTupleExpect_mono_of_bd k ((S.card + 1 : ℕ) : ℝ) _ _
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      (fun l _ _ => ?_)
      (fun _ _ _ => by split_ifs <;> [push_cast; push_cast] <;> linarith [Nat.cast_nonneg (α := ℝ) S.card])
    by_cases hm : l.sum ∈ S
    · have hdev : (D : ℝ) ≤ |(l.sum : ℝ) - 4 * (k : ℝ)| := (Finset.mem_filter.mp hm).2
      rw [ite_eq_left hdev, Finset.sum_eq_single l.sum]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro h; exact absurd hm h
    · have hzero : ∑ x ∈ S, (if l.sum = x then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [show l.sum ≠ x from fun h => hm (h ▸ hx)]
      rw [hzero]; split_ifs <;> norm_num
  exact hmono.trans (geomPairTupleExpect_chernoff_dev k D hk)

private lemma exp_neg_quarter_ge_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
  rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
  refine inv_anti₀ (Real.exp_pos _) ?_
  have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 < (2 : ℝ) ^ 4 := by linarith [Real.exp_one_lt_d9]
  exact le_of_lt ((pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : 4 ≠ 0)).mp
    (by linarith))

/-- **Unconditional 1D discrete local-limit theorem (`hpt`) for `geomPairTupleExpect`.** -/
theorem geomPairTupleExpect_sum_eq_local_limit :
    ∃ c_ll C_ll : ℝ, 0 < c_ll ∧ 0 < C_ll ∧
      ∀ j L₀ : ℕ, geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) ≤
        4 * C_ll * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
          taoG (j + 1) (c_ll * |(L₀ + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|) := by
  refine ⟨(1 / 160 : ℝ), 8, by norm_num, by norm_num, fun j L₀ => ?_⟩
  set raw : ℝ := |(L₀ + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|
  have hsqrt_inv : (j + 1 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (j + 1 : ℝ) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
  rw [hsqrt_inv]
  by_cases hsmall_raw : raw ≤ 16
  · have hsup := geomPairTupleExpect_sum_eq_sup_le j L₀
    have hG_lb : Real.exp (-(1 / 4 : ℝ)) ≤ taoG (j + 1) ((1 / 160 : ℝ) * raw) := by
      unfold taoG; rw [ite_eq_right (Nat.succ_ne_zero j)]
      have h1 : |(1 / 160 : ℝ) * raw| ≤ 1 / 4 := by
        rw [abs_of_nonneg (by positivity)]; linarith
      linarith [Real.exp_le_exp.mpr (by linarith : -(1 / 4 : ℝ) ≤ -|(1 / 160 : ℝ) * raw|),
        Real.exp_pos (-(((1 / 160 : ℝ) * raw) ^ 2 / ((j + 1 : ℕ) : ℝ)))]
    have hfactor : (1 : ℝ) ≤ 4 * 8 * taoG (j + 1) ((1 / 160 : ℝ) * raw) := by
      linarith [exp_neg_quarter_ge_half]
    calc geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0)
        ≤ 1 / Real.sqrt (j + 1 : ℝ) := hsup
      _ = 1 * (1 / Real.sqrt (j + 1 : ℝ)) := by ring
      _ ≤ (4 * 8 * taoG (j + 1) ((1 / 160 : ℝ) * raw)) * (1 / Real.sqrt (j + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ = 4 * 8 * (1 / Real.sqrt (j + 1 : ℝ)) * taoG (j + 1) ((1 / 160 : ℝ) * raw) := by ring
  · push Not at hsmall_raw
    by_cases hj2 : j < 2
    · by_cases hj0 : j = 0
      · subst hj0
        simp only [geomPairTupleExpect, List.sum_nil]
        have hL_ne : L₀ ≠ 0 := by
          intro h0; subst h0; dsimp [raw] at hsmall_raw; norm_num at hsmall_raw
        simp only [show (0 : ℕ) ≠ L₀ from Ne.symm hL_ne, ↓reduceIte]
        exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (taoG_nonneg _ _)
      · have hj1 : j = 1 := by omega
        subst hj1
        rw [geomPairTupleExpect_sum_eq_choose 1 L₀ le_rfl]
        by_cases hL : 2 ≤ L₀
        · rw [ite_eq_left (by omega : 2 * 1 ≤ L₀), show 2 * 1 - 1 = 1 by decide, Nat.choose_one_right]
          have hraw_eq : raw = (L₀ : ℝ) - 5 := by
            have h21 : (21 : ℝ) < (L₀ : ℝ) := by
              by_contra hn
              have : |(L₀ + 3 : ℝ) - 4 * ((1 + 1 : ℕ) : ℝ)| ≤ 16 := by
                rw [abs_le]; push_cast
                constructor <;> linarith [show (2 : ℝ) ≤ L₀ by exact_mod_cast hL]
              dsimp [raw] at hsmall_raw; push_cast at hsmall_raw this; linarith
            dsimp [raw]; rw [abs_of_nonneg (by push_cast; linarith)]; push_cast; ring
          have hL_r : (L₀ : ℝ) ≤ 8 * (3 / 2 : ℝ) ^ L₀ := by
            have h1 : ∀ n : ℕ, (n : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ n := fun n => by
              induction n with
              | zero => norm_num
              | succ n ih =>
                have hp : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
                rw [Nat.cast_succ, pow_succ']; linarith
            linarith [h1 L₀]
          have h34 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
            rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
            have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
            have he : Real.exp 1 < (4 / 3 : ℝ) ^ 4 := by linarith [Real.exp_one_lt_d9]
            exact le_of_lt ((pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num)
              (by decide : 4 ≠ 0)).mp (by linarith))
          have hlin : ((L₀ - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ L₀ ≤ 8 * Real.exp (-(L₀ : ℝ) / 4) := by
            have hlm : ((L₀ - 1 : ℕ) : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast Nat.sub_le L₀ 1
            calc ((L₀ - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ L₀
                ≤ (8 * (3 / 2 : ℝ) ^ L₀) * (1 / 2 : ℝ) ^ L₀ := by gcongr; exact hlm.trans hL_r
              _ = 8 * (3 / 4 : ℝ) ^ L₀ := by rw [mul_assoc, ← mul_pow]; norm_num
              _ ≤ 8 * (Real.exp (-(1 / 4 : ℝ))) ^ L₀ := by gcongr
              _ = 8 * Real.exp (-(L₀ : ℝ) / 4) := by rw [← Real.exp_nat_mul]; congr 2; ring
          have hG_lb : Real.exp (-(L₀ : ℝ) / 4) ≤ taoG 2 ((1 / 160 : ℝ) * raw) := by
            unfold taoG; rw [ite_eq_right (by decide : (2 : ℕ) ≠ 0)]
            have hraw_nn : 0 ≤ raw := abs_nonneg _
            have habs : |(1 / 160 : ℝ) * raw| ≤ (L₀ : ℝ) / 4 := by
              rw [abs_of_nonneg (by positivity), hraw_eq]; linarith
            linarith [Real.exp_le_exp.mpr (by linarith : -(L₀ : ℝ) / 4 ≤ -|(1 / 160 : ℝ) * raw|),
              Real.exp_pos (-(((1 / 160 : ℝ) * raw) ^ 2 / ((2 : ℕ) : ℝ)))]
          have hsq2 : (1 : ℝ) ≤ 4 * (1 / Real.sqrt (1 + 1 : ℝ)) := by
            rw [show (1 + 1 : ℝ) = 2 by norm_num, mul_one_div,
              one_le_div (Real.sqrt_pos.mpr (by norm_num))]
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
          calc ((L₀ - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ L₀
              ≤ 8 * Real.exp (-(L₀ : ℝ) / 4) := hlin
            _ ≤ 8 * taoG 2 ((1 / 160 : ℝ) * raw) := by gcongr
            _ ≤ 4 * 8 * (1 / Real.sqrt (1 + 1 : ℝ)) * taoG 2 ((1 / 160 : ℝ) * raw) := by
                have := mul_le_mul_of_nonneg_right hsq2
                  (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (taoG_nonneg 2 ((1 / 160 : ℝ) * raw)))
                linarith
        · rw [ite_eq_right (by omega : ¬ 2 * 1 ≤ L₀)]
          exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (taoG_nonneg _ _)
    · push Not at hj2
      set j₁ : ℕ := j / 2
      set j₂ : ℕ := j - j₁
      have hj₁_pos : 1 ≤ j₁ := by omega
      have hj₂_pos : 1 ≤ j₂ := by omega
      have hj_sum : j₁ + j₂ = j := by omega
      set D_half : ℕ := Nat.floor ((raw - 1) / 2)
      have hD_lb : raw / 3 ≤ (D_half : ℝ) := by
        linarith [Nat.lt_floor_add_one ((raw - 1) / 2)]
      have hconv := geomPairTupleExpect_sum_eq_conv j₁ j₂ L₀
      rw [hj_sum] at hconv
      let S₁ : Finset ℕ :=
        (Finset.range (L₀ + 1)).filter (fun x : ℕ => (D_half : ℝ) ≤ |(x : ℝ) - 4 * (j₁ : ℝ)|)
      let S₂ : Finset ℕ :=
        (Finset.range (L₀ + 1)).filter (fun x : ℕ => (D_half : ℝ) ≤ |((L₀ - x : ℕ) : ℝ) - 4 * (j₂ : ℝ)|)
      have hcov : Finset.range (L₀ + 1) ⊆ S₁ ∪ S₂ := by
        intro x hx
        have hx_le : x ≤ L₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        have htri : raw - 1 ≤ |(x : ℝ) - 4 * (j₁ : ℝ)| + |((L₀ - x : ℕ) : ℝ) - 4 * (j₂ : ℝ)| := by
          have hraw_le : raw - 1 ≤ |(L₀ : ℝ) - 4 * (j : ℝ)| := by
            have h1 : raw = |((L₀ : ℝ) - 4 * (j : ℝ)) - 1| := by dsimp [raw]; push_cast; ring_nf
            rw [h1]; linarith [abs_sub ((L₀ : ℝ) - 4 * (j : ℝ)) 1, show |(1 : ℝ)| = 1 by norm_num]
          have hsum_abs : (L₀ : ℝ) - 4 * (j : ℝ) =
              ((x : ℝ) - 4 * (j₁ : ℝ)) + (((L₀ - x : ℕ) : ℝ) - 4 * (j₂ : ℝ)) := by
            rw [Nat.cast_sub hx_le, show (j : ℝ) = (j₁ : ℝ) + (j₂ : ℝ) by exact_mod_cast hj_sum.symm]
            ring
          exact hraw_le.trans (hsum_abs ▸ abs_add_le _ _)
        have hdh : 2 * (D_half : ℝ) ≤ raw - 1 := by
          linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ (raw - 1) / 2)]
        by_cases h1 : (D_half : ℝ) ≤ |(x : ℝ) - 4 * (j₁ : ℝ)|
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by linarith⟩)
      have hterm_nn : ∀ x : ℕ, 0 ≤
          geomPairTupleExpect j₁ (fun l₁ => if l₁.sum = x then (1 : ℝ) else 0) *
            geomPairTupleExpect j₂ (fun l₂ => if l₂.sum = L₀ - x then (1 : ℝ) else 0) :=
        fun _ => mul_nonneg (geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
          (geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
      have hsplit : geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) ≤
          (∑ x ∈ S₁, geomPairTupleExpect j₁ (fun l₁ => if l₁.sum = x then (1 : ℝ) else 0) *
              geomPairTupleExpect j₂ (fun l₂ => if l₂.sum = L₀ - x then (1 : ℝ) else 0)) +
            ∑ x ∈ S₂, geomPairTupleExpect j₁ (fun l₁ => if l₁.sum = x then (1 : ℝ) else 0) *
              geomPairTupleExpect j₂ (fun l₂ => if l₂.sum = L₀ - x then (1 : ℝ) else 0) := by
        rw [hconv]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun x _ _ => hterm_nn x).trans ?_
        have hun := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := fun x =>
          geomPairTupleExpect j₁ (fun l₁ => if l₁.sum = x then (1 : ℝ) else 0) *
            geomPairTupleExpect j₂ (fun l₂ => if l₂.sum = L₀ - x then (1 : ℝ) else 0))
        linarith [Finset.sum_nonneg fun x (_ : x ∈ S₁ ∩ S₂) => hterm_nn x]
      have hsqrt_half : ∀ k : ℕ, j₁ ≤ k → 1 / Real.sqrt (k + 1 : ℝ) ≤ 2 / Real.sqrt (j + 1 : ℝ) := by
        intro k hk
        have hsq := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : j + 1 ≤ 4 * (k + 1)) :
          (j + 1 : ℝ) ≤ 4 * (k + 1 : ℝ))
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsq
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))]
        linarith
      have hexp_dom : ∀ k : ℕ, 1 ≤ k → k ≤ j →
          Real.exp (-(D_half : ℝ) * min (1 / 4 : ℝ) ((D_half : ℝ) / (20 * (k : ℝ))) / 10) ≤
            taoG (j + 1) ((1 / 160 : ℝ) * raw) := by
        intro k hk1 hkj
        have hmin_ge : min (1 / 4 : ℝ) ((D_half : ℝ) / (20 * (j : ℝ))) ≤
            min (1 / 4 : ℝ) ((D_half : ℝ) / (20 * (k : ℝ))) :=
          min_le_min_left _ (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hkj) (by norm_num)))
        have hexp_le : -(D_half : ℝ) * min (1 / 4 : ℝ) ((D_half : ℝ) / (20 * (k : ℝ))) / 10 ≤
            -(D_half : ℝ) * min (1 / 4 : ℝ) ((D_half : ℝ) / (20 * (j : ℝ))) / 10 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) D_half]
        refine (Real.exp_le_exp.mpr hexp_le).trans ?_
        unfold taoG; rw [ite_eq_right (Nat.succ_ne_zero j)]
        by_cases hbig : 5 * (j : ℝ) ≤ (D_half : ℝ)
        · rw [min_eq_left (by rw [le_div_iff₀ (by positivity)]; linarith)]
          have habs : |(1 / 160 : ℝ) * raw| = (1 / 160 : ℝ) * raw := abs_of_nonneg (by positivity)
          linarith [Real.exp_le_exp.mpr (by rw [habs]; linarith :
            -(D_half : ℝ) * (1 / 4) / 10 ≤ -|(1 / 160 : ℝ) * raw|),
            Real.exp_pos (-(((1 / 160 : ℝ) * raw) ^ 2 / ((j + 1 : ℕ) : ℝ)))]
        · push Not at hbig
          rw [min_eq_right (by rw [div_le_iff₀ (by positivity)]; linarith)]
          have hsq_ge : ((1 / 160 : ℝ) * raw) ^ 2 / ((j + 1 : ℕ) : ℝ) ≤
              (D_half : ℝ) * ((D_half : ℝ) / (20 * (j : ℝ))) / 10 := by
            rw [show (D_half : ℝ) * ((D_half : ℝ) / (20 * (j : ℝ))) / 10 =
                (D_half : ℝ) ^ 2 / (200 * (j : ℝ)) by ring,
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hd2 : (raw / 3) ^ 2 ≤ (D_half : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hD_lb 2
            have hjr : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
            calc ((1 / 160 : ℝ) * raw) ^ 2 * (200 * (j : ℝ))
                ≤ ((1 / 160 : ℝ) * raw) ^ 2 * (200 * ((j + 1 : ℕ) : ℝ)) := by gcongr
              _ = (1 / 128 : ℝ) * raw ^ 2 * ((j + 1 : ℕ) : ℝ) := by ring
              _ ≤ (raw / 3) ^ 2 * ((j + 1 : ℕ) : ℝ) := by
                  nlinarith [sq_nonneg raw, Nat.cast_nonneg (α := ℝ) (j + 1)]
              _ ≤ (D_half : ℝ) ^ 2 * ((j + 1 : ℕ) : ℝ) := by gcongr
          linarith [Real.exp_le_exp.mpr (by linarith :
            -(D_half : ℝ) * ((D_half : ℝ) / (20 * (j : ℝ))) / 10 ≤
              -(((1 / 160 : ℝ) * raw) ^ 2 / ((j + 1 : ℕ) : ℝ))),
            Real.exp_pos (-|(1 / 160 : ℝ) * raw|)]
      have hS1_bd : ∑ x ∈ S₁, geomPairTupleExpect j₁ (fun l₁ => if l₁.sum = x then (1 : ℝ) else 0) *
            geomPairTupleExpect j₂ (fun l₂ => if l₂.sum = L₀ - x then (1 : ℝ) else 0) ≤
          4 / Real.sqrt (j + 1 : ℝ) * taoG (j + 1) ((1 / 160 : ℝ) * raw) := by
        calc _ ≤ (∑ x ∈ S₁, geomPairTupleExpect j₁ (fun l₁ => if l₁.sum = x then (1 : ℝ) else 0)) *
                (1 / Real.sqrt (j₂ + 1 : ℝ)) := by
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                (geomPairTupleExpect_sum_eq_sup_le j₂ (L₀ - x))
                (geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
          _ ≤ (2 * Real.exp (-(D_half : ℝ) * min (1 / 4 : ℝ) ((D_half : ℝ) / (20 * (j₁ : ℝ))) / 10)) *
                (2 / Real.sqrt (j + 1 : ℝ)) :=
              mul_le_mul (geomPairTupleExpect_sum_dev_le j₁ L₀ D_half hj₁_pos)
                (hsqrt_half j₂ (by omega)) (by positivity) (by positivity)
          _ ≤ (2 * taoG (j + 1) ((1 / 160 : ℝ) * raw)) * (2 / Real.sqrt (j + 1 : ℝ)) := by
              gcongr; exact hexp_dom j₁ hj₁_pos (by omega)
          _ = 4 / Real.sqrt (j + 1 : ℝ) * taoG (j + 1) ((1 / 160 : ℝ) * raw) := by ring
      have hS2_eq : ∑ x ∈ S₂, geomPairTupleExpect j₁ (fun l₁ => if l₁.sum = x then (1 : ℝ) else 0) *
            geomPairTupleExpect j₂ (fun l₂ => if l₂.sum = L₀ - x then (1 : ℝ) else 0) =
          ∑ y ∈ (Finset.range (L₀ + 1)).filter (fun y : ℕ => (D_half : ℝ) ≤ |(y : ℝ) - 4 * (j₂ : ℝ)|),
            geomPairTupleExpect j₂ (fun l₂ => if l₂.sum = y then (1 : ℝ) else 0) *
              geomPairTupleExpect j₁ (fun l₁ => if l₁.sum = L₀ - y then (1 : ℝ) else 0) := by
        refine Finset.sum_bij (fun x _ => L₀ - x) ?_ ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hr, hd⟩
          have hx_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd⟩
        · intro a ha b hb h
          have ha_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
          have hb_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
          have h1 : L₀ - (L₀ - a) = L₀ - (L₀ - b) := congrArg (L₀ - ·) h
          rwa [Nat.sub_sub_self ha_le, Nat.sub_sub_self hb_le] at h1
        · intro y hy
          rcases Finset.mem_filter.mp hy with ⟨hr, hd⟩
          have hy_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          exact ⟨L₀ - y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by rwa [Nat.sub_sub_self hy_le]⟩, Nat.sub_sub_self hy_le⟩
        · intro x hx
          have hx_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
          rw [Nat.sub_sub_self hx_le, mul_comm]
      have hS2_bd : ∑ x ∈ S₂, geomPairTupleExpect j₁ (fun l₁ => if l₁.sum = x then (1 : ℝ) else 0) *
            geomPairTupleExpect j₂ (fun l₂ => if l₂.sum = L₀ - x then (1 : ℝ) else 0) ≤
          4 / Real.sqrt (j + 1 : ℝ) * taoG (j + 1) ((1 / 160 : ℝ) * raw) := by
        rw [hS2_eq]
        calc _ ≤ (∑ y ∈ (Finset.range (L₀ + 1)).filter (fun y : ℕ => (D_half : ℝ) ≤ |(y : ℝ) - 4 * (j₂ : ℝ)|),
                geomPairTupleExpect j₂ (fun l₂ => if l₂.sum = y then (1 : ℝ) else 0)) *
                (1 / Real.sqrt (j₁ + 1 : ℝ)) := by
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
                (geomPairTupleExpect_sum_eq_sup_le j₁ (L₀ - y))
                (geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
          _ ≤ (2 * Real.exp (-(D_half : ℝ) * min (1 / 4 : ℝ) ((D_half : ℝ) / (20 * (j₂ : ℝ))) / 10)) *
                (2 / Real.sqrt (j + 1 : ℝ)) :=
              mul_le_mul (geomPairTupleExpect_sum_dev_le j₂ L₀ D_half hj₂_pos)
                (hsqrt_half j₁ le_rfl) (by positivity) (by positivity)
          _ ≤ (2 * taoG (j + 1) ((1 / 160 : ℝ) * raw)) * (2 / Real.sqrt (j + 1 : ℝ)) := by
              gcongr; exact hexp_dom j₂ hj₂_pos (by omega)
          _ = 4 / Real.sqrt (j + 1 : ℝ) * taoG (j + 1) ((1 / 160 : ℝ) * raw) := by ring
      have htot := hsplit.trans (add_le_add hS1_bd hS2_bd)
      have hnn : 0 ≤ (1 / Real.sqrt (j + 1 : ℝ)) * taoG (j + 1) ((1 / 160 : ℝ) * raw) :=
        mul_nonneg (by positivity) (taoG_nonneg _ _)
      rw [show (4 / Real.sqrt (j + 1 : ℝ)) * taoG (j + 1) ((1 / 160 : ℝ) * raw) =
        4 * ((1 / Real.sqrt (j + 1 : ℝ)) * taoG (j + 1) ((1 / 160 : ℝ) * raw)) by ring] at htot
      linarith

/-- Explicit local-limit inverse scale `K_c = ⌈1 / c_ll⌉ + 1` for unconditional odd-`c` Lemma 7.10. -/
noncomputable def kc710C : ℕ :=
  Nat.ceil (1 / Classical.choose geomPairTupleExpect_sum_eq_local_limit) + 1

/-- Explicit leading constant `C₁ = 256 * K_c * C_ll` for unconditional odd-`c` Lemma 7.10. -/
noncomputable def c1_710C : ℝ :=
  256 * (kc710C : ℝ) *
    Classical.choose (Classical.choose_spec geomPairTupleExpect_sum_eq_local_limit)

theorem kc710C_pos : 1 ≤ kc710C := by unfold kc710C; omega

theorem c1_710C_pos : 0 < c1_710C := by
  unfold c1_710C
  have hC := (Classical.choose_spec (Classical.choose_spec geomPairTupleExpect_sum_eq_local_limit)).2.1
  have hK : 0 < (kc710C : ℝ) := by exact_mod_cast kc710C_pos
  positivity

/-- **Unconditional Odd-`c` Tao (2022) Lemma 7.10** (zero `hpt` premise). -/
theorem tao_lemma_7_10_large_triangles_c_uncond {c : ℤ} (hc : c % 3 ≠ 0)
    {n k_x l_x T C_max D_y L_cut m_rem : ℕ} {ξ : ZMod (3 ^ n)}
    (hk : k_x ≤ n) (hm15 : 2 * m_rem + 15 ≤ k_x) (hξ : ¬ 3 ∣ ξ.val)
    (hb : isBlackC c n k_x l_x ξ) (h2T : 2 * T ≤ D_y) (h8D : 8 ≤ D_y) (hL1 : 1 ≤ L_cut)
    (hdx_big : 4 * (kc710C * L_cut * (Nat.sqrt (pointVal2C c n k_x l_x ξ + 1) + 1)) + 4 * T ≤
      pointVal2C c n k_x l_x ξ) :
    geomPairTupleExpect m_rem (fun rem =>
        if HitLargeTriangleC c n k_x l_x T C_max D_y m_rem ξ rem then (1 : ℝ) else 0) ≤
      c1_710C * ((T * (C_max + 1) : ℕ) : ℝ) *
          (1 / Real.sqrt (pointVal2C c n k_x l_x ξ + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) +
        c1_710C * (((pointVal2C c n k_x l_x ξ + 1) * T : ℕ) : ℝ) *
          Real.exp (-((L_cut : ℝ) ^ 2)) := by
  have hspec := Classical.choose_spec (Classical.choose_spec geomPairTupleExpect_sum_eq_local_limit)
  exact (tao_lemma_7_10_large_triangles_c hc hspec.1 hspec.2.1 hspec.2.2).2.2
    hk hm15 hξ hb h2T h8D hL1 hdx_big

end
end PostTaoBridge.OddCSection7LocalLimitBase

/- APAF Bioinformatics | OddCSection7LocalLimitBase.lean | Approved | 2026-12-26 -/
