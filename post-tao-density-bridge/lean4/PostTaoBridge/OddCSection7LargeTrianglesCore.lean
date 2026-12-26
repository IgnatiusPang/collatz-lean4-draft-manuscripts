/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCSection7WallCoordinatesBase

/-!
# Odd-`c` Section 7 Large Triangles & Strip Covering (`PT #288`)

Ports `CollatzAnalytic.Section7Lemma710LargeTriangles` and the strip-covering estimates from
`Section7StripCovering` into `PostTaoBridge` atop `OddCSection7WallCoordinatesBase` (`PT #288` Base)
for arbitrary `c : ℤ` with `c % 3 ≠ 0`, parameterised explicitly over any discrete local-limit
constants `(c_ll, C_ll) : ℝ` satisfying `hpt`.

Honest scope: `tao_lemma_7_10_large_triangles_c` takes the discrete local-limit bound `hpt` as an
explicit hypothesis; `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSection7LargeTrianglesCore

open scoped BigOperators
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCSyracuseValuationCylindersCore
open PostTaoBridge.OddCSection7TriangleGeometryBase
open PostTaoBridge.OddCSection7PairExpectationBase
open PostTaoBridge.OddCSection7WhiteContractionCore
open PostTaoBridge.OddCSection7PairCombinatorsBase
open PostTaoBridge.OddCSection7PairCombinatorsCore
open PostTaoBridge.OddCSection7WallCoordinatesBase

noncomputable section
open Classical

/-! ## 2. Strip Covering & Window Algebra -/

/-- Indices `j ∈ [j_lo, j_hi]` where a large odd-`c` black triangle appears in `[l_wall + 1, l_wall + T]`. -/
def badStripSetC (c : ℤ) (n k_x l_x T D_y j_lo j_hi : ℕ) (ξ : ZMod (3 ^ n)) : Finset ℕ :=
  (Finset.Icc j_lo j_hi).filter fun j =>
    ∃ t ∈ Finset.Icc 1 T,
      isBlackC c n (k_x - 2 * j) (pointWallC c n k_x l_x ξ + t) ξ ∧
      D_y ≤ pointVal2C c n (k_x - 2 * j) (pointWallC c n k_x l_x ξ + t) ξ

/-- Event that a small-jump suffix hits a large black triangle inside strip `[j_lo, j_hi]`. -/
def stripHitEvC (c : ℤ) (n k_x l_x T C_max D_y j_lo j_hi : ℕ) (ξ : ZMod (3 ^ n))
    (rem : List ℕ) : Prop :=
  HasSmallJumps C_max rem ∧
    ∃ j ∈ badStripSetC c n k_x l_x T D_y j_lo j_hi ξ,
      ∃ t ∈ Finset.Icc 1 T, (rem.take j).sum = pointVal2C c n k_x l_x ξ + t


theorem badS_strip_diam_lt_T_c {c : ℤ} {n k_x l_x T D_y j_lo j_hi j₁ j₂ : ℕ}
    {ξ : ZMod (3 ^ n)} (hk : k_x ≤ n) (hc : c % 3 ≠ 0)
    (h2T : 2 * T ≤ D_y) (h8D : 8 ≤ D_y) (hstep : j_hi - j_lo ≤ D_y / 8)
    (hj15 : 15 ≤ k_x - 2 * j_hi) (hj_hi_dx : 16 * j_hi ≤ 5 * pointVal2C c n k_x l_x ξ)
    (hξ : ¬ 3 ∣ ξ.val) (hb : isBlackC c n k_x l_x ξ)
    (hj1 : j₁ ∈ badStripSetC c n k_x l_x T D_y j_lo j_hi ξ)
    (hj2 : j₂ ∈ badStripSetC c n k_x l_x T D_y j_lo j_hi ξ) (hle : j₁ ≤ j₂) :
    j₂ - j₁ < T := by
  have hb1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj1).1
  have hb2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj2).1
  obtain ⟨t₁, ht₁, hblk₁, hD₁⟩ := (Finset.mem_filter.mp hj1).2
  obtain ⟨t₂, ht₂, hblk₂, hD₂⟩ := (Finset.mem_filter.mp hj2).2
  have ht₁_bd := Finset.mem_Icc.mp ht₁
  have ht₂_bd := Finset.mem_Icc.mp ht₂
  set l_wall := pointWallC c n k_x l_x ξ
  have hw1 := wall_symRep_preserved_c (by omega : 15 ≤ k_x - 2 * j₂) hk hc hξ hb (by omega)
  have hw2 := wall_symRep_preserved_c (by omega : 15 ≤ k_x - 2 * j₁) hk hc hξ hb (by omega)
  have hvc := vertical_concentration_after_wall_c hc
    (k₁ := k_x - 2 * j₂) (k₂ := k_x - 2 * j₁) (l_wall := l_wall)
    (t₁ := t₂) (t₂ := t₁) (T := T) (S := D_y) (H := 2 * (D_y / 8))
    (by omega) (by omega) (by omega) (by omega)
    ht₂_bd.2 ht₁_bd.2 (by omega) hξ hblk₂ hblk₁ hD₂ hD₁
    ht₂_bd.1 hw1.2.1 (hw1.1.trans hw2.1.symm) hw1.2.2
  omega

theorem strip_hit_prob_le_c {c : ℤ} {n k_x l_x T C_max D_y m_rem j_lo j_hi : ℕ}
    {ξ : ZMod (3 ^ n)} (hk : k_x ≤ n) (hc : c % 3 ≠ 0)
    (h2T : 2 * T ≤ D_y) (h8D : 8 ≤ D_y) (hstep : j_hi - j_lo ≤ D_y / 8)
    (hjm : j_hi ≤ m_rem) (hm15 : 2 * m_rem + 15 ≤ k_x)
    (hj_lo_dx : pointVal2C c n k_x l_x ξ / 8 ≤ j_lo)
    (hj_hi_dx : 16 * j_hi ≤ 5 * pointVal2C c n k_x l_x ξ)
    (hξ : ¬ 3 ∣ ξ.val) (hb : isBlackC c n k_x l_x ξ)
    {c_ll C_ll : ℝ} (hc_ll : 0 < c_ll) (hC_ll : 0 < C_ll)
    (hpt : ∀ j L₀ : ℕ, geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) ≤
      4 * C_ll * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
        taoG (j + 1) (c_ll * |(L₀ + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|)) :
    geomPairTupleExpect m_rem (fun rem =>
      if stripHitEvC c n k_x l_x T C_max D_y j_lo j_hi ξ rem then (1 : ℝ) else 0) ≤
      8 * C_ll * ((T * (C_max + 1) : ℕ) : ℝ) *
        ((((pointVal2C c n k_x l_x ξ / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
  set d_x := pointVal2C c n k_x l_x ξ
  set Bset := badStripSetC c n k_x l_x T D_y j_lo j_hi ξ
  by_cases hne : Bset.Nonempty
  · set j₀ := Bset.min' hne
    have hj₀_mem : j₀ ∈ Bset := Finset.min'_mem Bset hne
    have hj₀_bounds : j_lo ≤ j₀ ∧ j₀ ≤ j_hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀_mem).1
    have hj₀_m : j₀ ≤ m_rem := le_trans hj₀_bounds.2 hjm
    let L_win : Finset ℕ := Finset.Icc (d_x + 1 - T * C_max) (d_x + T)
    have hL_card : L_win.card ≤ T * (C_max + 1) := by
      have hmul : T * (C_max + 1) = T * C_max + T := by ring
      rw [Nat.card_Icc]; omega
    have hmono :
        geomPairTupleExpect m_rem (fun rem =>
          if stripHitEvC c n k_x l_x T C_max D_y j_lo j_hi ξ rem then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m_rem (fun rem => ∑ L₀ ∈ L_win,
          if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0) := by
      refine geomPairTupleExpect_mono_of_bd m_rem ((L_win.card + 1 : ℕ) : ℝ) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun rem _ _ => ?_)
        (fun _ _ _ => le_trans (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> norm_num)
          (by simp only [nsmul_eq_mul, mul_one]; push_cast; linarith))
      by_cases hcond : stripHitEvC c n k_x l_x T C_max D_y j_lo j_hi ξ rem
      · simp only [hcond, ↓reduceIte]
        rcases hcond with ⟨hsmall, j, hj_mem, t, ht_mem, hsum_j⟩
        have ht_bd := Finset.mem_Icc.mp ht_mem
        have hj₀_le_j : j₀ ≤ j := Finset.min'_le Bset j hj_mem
        have hj_diff_lt : j - j₀ < T :=
          badS_strip_diam_lt_T_c hk hc h2T h8D hstep (by omega) hj_hi_dx hξ hb hj₀_mem hj_mem hj₀_le_j
        have hdrop_le : ((rem.drop j₀).take (j - j₀)).sum ≤ T * C_max := by
          have hs := List.sum_le_length_nsmul ((rem.drop j₀).take (j - j₀)) C_max
            (fun x hx => hsmall x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
          have hlen_d : ((rem.drop j₀).take (j - j₀)).length ≤ T := by
            have := List.length_take_le (j - j₀) (rem.drop j₀); omega
          exact le_trans hs (by simpa [smul_eq_mul] using Nat.mul_le_mul_right C_max hlen_d)
        have htake_eq : (rem.take j).sum = (rem.take j₀).sum + ((rem.drop j₀).take (j - j₀)).sum := by
          have h1 : rem.take (j₀ + (j - j₀)) = rem.take j₀ ++ (rem.drop j₀).take (j - j₀) := List.take_add
          rw [Nat.add_sub_cancel' hj₀_le_j] at h1
          rw [h1, List.sum_append]
        have hL₀_mem : (rem.take j₀).sum ∈ L_win := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h1_le : (1 : ℝ) ≤ if (rem.take j₀).sum = (rem.take j₀).sum then (1 : ℝ) else 0 := by simp
        exact le_trans h1_le (Finset.single_le_sum
          (f := fun L₀ => if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hL₀_mem)
      · simp only [hcond, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hsum_le :
        geomPairTupleExpect m_rem (fun rem => ∑ L₀ ∈ L_win,
          if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0) ≤
        ∑ L₀ ∈ L_win, geomPairTupleExpect m_rem (fun rem =>
          if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0) :=
      geomPairTupleExpect_finset_sum_le L_win m_rem _
        (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
    have hterm_le : ∀ L₀ ∈ L_win,
        geomPairTupleExpect m_rem (fun rem => if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0) ≤
          8 * C_ll * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
      intro L₀ _
      rw [geomPairTupleExpect_take j₀ m_rem hj₀_m (fun l => if l.sum = L₀ then (1 : ℝ) else 0)]
      have h1 := hpt j₀ L₀
      have hG2 := taoG_le_two (j₀ + 1) (c_ll * |(L₀ + 3 : ℝ) - 4 * ((j₀ + 1 : ℕ) : ℝ)|)
      have hj₀_ge : (((d_x / 8 : ℕ) : ℝ) + 1) ≤ (j₀ + 1 : ℝ) := by
        exact_mod_cast (by omega : d_x / 8 + 1 ≤ j₀ + 1)
      have hrpow_le : ((j₀ + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ≤ ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hj₀_ge (by norm_num)
      calc geomPairTupleExpect j₀ (fun l => if l.sum = L₀ then (1 : ℝ) else 0)
          ≤ 4 * C_ll * ((j₀ + 1 : ℝ) ^ (-(1 / 2 : ℝ))) * 2 :=
            le_trans h1 (mul_le_mul_of_nonneg_left hG2 (by positivity))
        _ = 8 * C_ll * ((j₀ + 1 : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ 8 * C_ll * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    have htot := le_trans (le_trans hmono hsum_le) (Finset.sum_le_card_nsmul _ _ _ hterm_le)
    simp only [nsmul_eq_mul] at htot
    refine le_trans htot ?_
    have hcard_r : (L_win.card : ℝ) ≤ ((T * (C_max + 1) : ℕ) : ℝ) := by exact_mod_cast hL_card
    calc (L_win.card : ℝ) * (8 * C_ll * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))))
        ≤ ((T * (C_max + 1) : ℕ) : ℝ) * (8 * C_ll * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ = 8 * C_ll * ((T * (C_max + 1) : ℕ) : ℝ) * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by ring
  · have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
    have hzero : geomPairTupleExpect m_rem (fun rem =>
        if stripHitEvC c n k_x l_x T C_max D_y j_lo j_hi ξ rem then (1 : ℝ) else 0) = 0 := by
      refine (geomPairTupleExpect_congr_len m_rem _ _ fun rem _ _ => ?_).trans
        (geomPairTupleExpect_const m_rem 0)
      have hnot : ¬ stripHitEvC c n k_x l_x T C_max D_y j_lo j_hi ξ rem :=
        fun ⟨_, j, hj, _⟩ => by
          rw [show badStripSetC c n k_x l_x T D_y j_lo j_hi ξ = ∅ from hemp] at hj
          exact Finset.notMem_empty j hj
      simp [hnot]
    rw [hzero]; positivity

theorem window_strip_algebra (d_x T D_y L_cut K_c N_strips TC : ℕ) {C : ℝ}
    (hC : 0 < C) (hKc1 : 1 ≤ K_c)
    (hN_bound : (N_strips : ℝ) ≤ 3 + 4 * ((K_c * L_cut * (Nat.sqrt (d_x + 1) + 1) : ℕ) : ℝ) / (D_y : ℝ)) :
    (N_strips : ℝ) * (8 * C * (TC : ℝ) * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) ≤
      256 * (K_c : ℝ) * C * (TC : ℝ) *
        (1 / Real.sqrt (d_x + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) := by
  have hrpow_dx : ((d_x / 8 : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 4 / Real.sqrt (d_x + 1 : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (d_x + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [le_div_iff₀ hsq_pos]
    have hsq16 : (d_x + 1 : ℝ) ≤ 16 * ((d_x / 8 : ℕ) + 1 : ℝ) := by
      exact_mod_cast (by omega : d_x + 1 ≤ 16 * (d_x / 8 + 1))
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_le : Real.sqrt (d_x + 1 : ℝ) ≤ 4 * Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ) := by
      calc Real.sqrt (d_x + 1 : ℝ) ≤ Real.sqrt (16 * ((d_x / 8 : ℕ) + 1 : ℝ)) := Real.sqrt_le_sqrt hsq16
        _ = 4 * Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ) := by rw [Real.sqrt_mul (by norm_num), h16]
    have hrp_eq : ((d_x / 8 : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]
    rw [hrp_eq]
    calc (Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ))⁻¹ * Real.sqrt (d_x + 1 : ℝ)
        ≤ (Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ))⁻¹ * (4 * Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = 4 := by
          rw [← mul_assoc, mul_comm _ 4, mul_assoc,
            inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), mul_one]
  have hsqrt_nat : ((Nat.sqrt (d_x + 1) : ℝ) + 1) ≤ 2 * Real.sqrt (d_x + 1 : ℝ) := by
    have h1 : 1 ≤ Real.sqrt (d_x + 1 : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d_x + 1))
    have h2 : (Nat.sqrt (d_x + 1) : ℝ) ≤ Real.sqrt (d_x + 1 : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le (d_x + 1))
    linarith
  have hΔ_div_sqrt : ((K_c * L_cut * (Nat.sqrt (d_x + 1) + 1) : ℕ) : ℝ) / Real.sqrt (d_x + 1 : ℝ) ≤
      2 * (K_c : ℝ) * (L_cut : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (d_x + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hsq_pos]; push_cast
    calc (K_c : ℝ) * (L_cut : ℝ) * ((Nat.sqrt (d_x + 1) : ℝ) + 1)
        ≤ (K_c : ℝ) * (L_cut : ℝ) * (2 * Real.sqrt (d_x + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_nat (by positivity)
      _ = 2 * (K_c : ℝ) * (L_cut : ℝ) * Real.sqrt (d_x + 1 : ℝ) := by ring
  have hmid : 8 * C * (TC : ℝ) * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ≤
      32 * C * (TC : ℝ) / Real.sqrt (d_x + 1 : ℝ) := by
    calc 8 * C * (TC : ℝ) * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
        ≤ 8 * C * (TC : ℝ) * (4 / Real.sqrt (d_x + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_dx (by positivity)
      _ = 32 * C * (TC : ℝ) / Real.sqrt (d_x + 1 : ℝ) := by ring
  refine le_trans (mul_le_mul hN_bound hmid (by positivity) (by positivity)) ?_
  have hKc_r : (1 : ℝ) ≤ (K_c : ℝ) := by exact_mod_cast hKc1
  calc (3 + 4 * ((K_c * L_cut * (Nat.sqrt (d_x + 1) + 1) : ℕ) : ℝ) / (D_y : ℝ)) *
          (32 * C * (TC : ℝ) / Real.sqrt (d_x + 1 : ℝ))
      = 96 * C * (TC : ℝ) * (1 / Real.sqrt (d_x + 1 : ℝ)) +
          128 * C * (TC : ℝ) *
            ((((K_c * L_cut * (Nat.sqrt (d_x + 1) + 1) : ℕ) : ℝ) / Real.sqrt (d_x + 1 : ℝ)) / (D_y : ℝ)) := by
        ring
    _ ≤ 256 * (K_c : ℝ) * C * (TC : ℝ) * (1 / Real.sqrt (d_x + 1 : ℝ)) +
          128 * C * (TC : ℝ) * ((2 * (K_c : ℝ) * (L_cut : ℝ)) / (D_y : ℝ)) := by
        refine add_le_add ?_
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hΔ_div_sqrt (by positivity)) (by positivity))
        have h96 : 96 * C ≤ 256 * (K_c : ℝ) * C := by nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h96 (by positivity)) (by positivity)
    _ = 256 * (K_c : ℝ) * C * (TC : ℝ) * (1 / Real.sqrt (d_x + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) := by
        ring

theorem n_strips_real_le (j_min j_max Δ T D_y : ℕ) (h2T : 2 * T ≤ D_y) (h8D : 8 ≤ D_y)
    (hj_diff : j_max - j_min ≤ (2 * Δ + T) / 4 + 1) :
    (((j_max - j_min) / (D_y / 8 + 1) + 1 : ℕ) : ℝ) ≤ 3 + 4 * (Δ : ℝ) / (D_y : ℝ) := by
  set stepW := D_y / 8 + 1
  have hstep_ge : D_y ≤ 8 * stepW := by dsimp [stepW]; omega
  have hdiv_r : (((j_max - j_min) / stepW + 1 : ℕ) : ℝ) ≤
      1 + ((j_max - j_min : ℕ) : ℝ) / (stepW : ℝ) := by
    have hdiv : (((j_max - j_min) / stepW : ℕ) : ℝ) ≤ ((j_max - j_min : ℕ) : ℝ) / (stepW : ℝ) :=
      Nat.cast_div_le
    push_cast; linarith
  have hstep_pos : (0 : ℝ) < (stepW : ℝ) := by positivity
  have hDy_pos : (0 : ℝ) < (D_y : ℝ) := by positivity
  have hj_r : ((j_max - j_min : ℕ) : ℝ) ≤ (2 * (Δ : ℝ) + (T : ℝ)) / 4 + 1 := by
    have h1 : ((j_max - j_min : ℕ) : ℝ) ≤ (((2 * Δ + T) / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast hj_diff
    have h2 : (((2 * Δ + T) / 4 : ℕ) : ℝ) ≤ (2 * (Δ : ℝ) + (T : ℝ)) / 4 := by
      have : (4 : ℝ) * (((2 * Δ + T) / 4 : ℕ) : ℝ) ≤ 2 * (Δ : ℝ) + (T : ℝ) := by
        exact_mod_cast Nat.mul_div_le (2 * Δ + T) 4
      linarith
    push_cast at h1; linarith
  have hinv : (stepW : ℝ)⁻¹ ≤ 8 / (D_y : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hstep_pos hDy_pos]
    have : (D_y : ℝ) ≤ 8 * (stepW : ℝ) := by exact_mod_cast hstep_ge
    linarith
  have hterm1 : ((j_max - j_min : ℕ) : ℝ) / (stepW : ℝ) ≤ (4 * (Δ : ℝ) + 2 * (T : ℝ) + 8) / (D_y : ℝ) := by
    calc ((j_max - j_min : ℕ) : ℝ) / (stepW : ℝ)
        = ((j_max - j_min : ℕ) : ℝ) * (stepW : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((2 * (Δ : ℝ) + (T : ℝ)) / 4 + 1) * (8 / (D_y : ℝ)) :=
        mul_le_mul hj_r hinv (by positivity) (by positivity)
      _ = (4 * (Δ : ℝ) + 2 * (T : ℝ) + 8) / (D_y : ℝ) := by ring
  have h2_bound : (2 * (T : ℝ) + 8) / (D_y : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hDy_pos]
    have h1 : (2 * T : ℝ) ≤ (D_y : ℝ) := by exact_mod_cast h2T
    have h2 : (8 : ℝ) ≤ (D_y : ℝ) := by exact_mod_cast h8D
    linarith
  have hsplit_div : (4 * (Δ : ℝ) + 2 * (T : ℝ) + 8) / (D_y : ℝ) =
      4 * (Δ : ℝ) / (D_y : ℝ) + (2 * (T : ℝ) + 8) / (D_y : ℝ) := by ring
  linarith

/-! ## 3. Tao (2022) Lemma 7.10 for Odd-`c` (Explicitly Parameterised by `hpt`) -/

/-- Event that a small-jump suffix after black point `(k_x, l_x)` hits a large odd-`c` black triangle. -/
def HitLargeTriangleC (c : ℤ) (n k_x l_x T C_max D_y m_rem : ℕ) (ξ : ZMod (3 ^ n))
    (rem : List ℕ) : Prop :=
  HasSmallJumps C_max rem ∧ ∃ j ≤ m_rem, ∃ t ∈ Finset.Icc 1 T,
    (rem.take j).sum = pointVal2C c n k_x l_x ξ + t ∧
      isBlackC c n (k_x - 2 * j) (pointWallC c n k_x l_x ξ + t) ξ ∧
      D_y ≤ pointVal2C c n (k_x - 2 * j) (pointWallC c n k_x l_x ξ + t) ξ

theorem window_q_strip_bound_c {c : ℤ} (n k_x l_x T C_max D_y m_rem j_min j_max H_step stepW q : ℕ)
    {ξ : ZMod (3 ^ n)} {c_ll C_ll : ℝ}
    (hk : k_x ≤ n) (hc : c % 3 ≠ 0) (h2T : 2 * T ≤ D_y) (h8D : 8 ≤ D_y) (hHstep : H_step ≤ D_y / 8)
    (hm15 : 2 * m_rem + 15 ≤ k_x) (hj_min_dx : pointVal2C c n k_x l_x ξ / 8 ≤ j_min)
    (hj_max_dx : 16 * j_max ≤ 5 * pointVal2C c n k_x l_x ξ)
    (hξ : ¬ 3 ∣ ξ.val) (hb : isBlackC c n k_x l_x ξ) (hc_ll : 0 < c_ll) (hC_ll : 0 < C_ll)
    (hpt : ∀ j L₀ : ℕ, geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) ≤
      4 * C_ll * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
        taoG (j + 1) (c_ll * |(L₀ + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|)) :
    geomPairTupleExpect m_rem (fun rem =>
      if stripHitEvC c n k_x l_x T C_max D_y (j_min + q * stepW)
          (min (min (j_min + q * stepW + H_step) j_max) m_rem) ξ rem then (1 : ℝ) else 0) ≤
      8 * C_ll * ((T * (C_max + 1) : ℕ) : ℝ) *
        ((((pointVal2C c n k_x l_x ξ / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
  by_cases hle : j_min + q * stepW ≤ min (min (j_min + q * stepW + H_step) j_max) m_rem
  · refine strip_hit_prob_le_c (j_lo := j_min + q * stepW)
      (j_hi := min (min (j_min + q * stepW + H_step) j_max) m_rem)
      hk hc h2T h8D ?_ (min_le_right _ _) hm15 (by omega) ?_ hξ hb hc_ll hC_ll hpt
    · have : min (min (j_min + q * stepW + H_step) j_max) m_rem ≤ j_min + q * stepW + H_step :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      omega
    · have : min (min (j_min + q * stepW + H_step) j_max) m_rem ≤ j_max :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      omega
  · have hemp : badStripSetC c n k_x l_x T D_y (j_min + q * stepW)
        (min (min (j_min + q * stepW + H_step) j_max) m_rem) ξ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hmem := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      omega
    have hzero : geomPairTupleExpect m_rem (fun rem =>
        if stripHitEvC c n k_x l_x T C_max D_y (j_min + q * stepW)
            (min (min (j_min + q * stepW + H_step) j_max) m_rem) ξ rem then (1 : ℝ) else 0) = 0 := by
      refine (geomPairTupleExpect_congr_len m_rem _ (fun _ => (0 : ℝ)) fun rem _ _ => ?_).trans
        (geomPairTupleExpect_const m_rem 0)
      have hnot : ¬ stripHitEvC c n k_x l_x T C_max D_y (j_min + q * stepW)
          (min (min (j_min + q * stepW + H_step) j_max) m_rem) ξ rem :=
        fun ⟨_, j, hj, _⟩ => by rw [hemp] at hj; exact Finset.notMem_empty j hj
      exact ite_eq_right hnot
    rw [hzero]; positivity

/-- **Odd-`c` Tao (2022) Lemma 7.10** (parameterised explicitly over the discrete local-limit
bound `hpt` with constants `c_ll, C_ll > 0`). -/
theorem tao_lemma_7_10_large_triangles_c {c : ℤ} (hc : c % 3 ≠ 0)
    {c_ll C_ll : ℝ} (hc_ll : 0 < c_ll) (hC_ll : 0 < C_ll)
    (hpt : ∀ j L₀ : ℕ, geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) ≤
      4 * C_ll * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
        taoG (j + 1) (c_ll * |(L₀ + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|)) :
    let K_c : ℕ := Nat.ceil (1 / c_ll) + 1
    let C₁ : ℝ := 256 * (K_c : ℝ) * C_ll
    1 ≤ K_c ∧ 0 < C₁ ∧
      ∀ {n k_x l_x T C_max D_y L_cut m_rem : ℕ} {ξ : ZMod (3 ^ n)},
        k_x ≤ n → 2 * m_rem + 15 ≤ k_x → ¬ 3 ∣ ξ.val → isBlackC c n k_x l_x ξ →
        2 * T ≤ D_y → 8 ≤ D_y → 1 ≤ L_cut →
        4 * (K_c * L_cut * (Nat.sqrt (pointVal2C c n k_x l_x ξ + 1) + 1)) + 4 * T ≤
          pointVal2C c n k_x l_x ξ →
        geomPairTupleExpect m_rem (fun rem =>
            if HitLargeTriangleC c n k_x l_x T C_max D_y m_rem ξ rem then (1 : ℝ) else 0) ≤
          C₁ * ((T * (C_max + 1) : ℕ) : ℝ) *
              (1 / Real.sqrt (pointVal2C c n k_x l_x ξ + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) +
            C₁ * (((pointVal2C c n k_x l_x ξ + 1) * T : ℕ) : ℝ) *
              Real.exp (-((L_cut : ℝ) ^ 2)) := by
  intro K_c C₁
  refine ⟨by omega, by positivity, ?_⟩
  intro n k_x l_x T C_max D_y L_cut m_rem ξ hk hm15 hξ hb h2T h8D hL1 hdx_big
  set d_x := pointVal2C c n k_x l_x ξ
  set Δ : ℕ := K_c * L_cut * (Nat.sqrt (d_x + 1) + 1)
  have hΔ_bd : 4 * Δ + 4 * T ≤ d_x := hdx_big
  set H_step : ℕ := D_y / 8
  set j_min : ℕ := (d_x - Δ) / 4
  set j_max : ℕ := (d_x + T + Δ) / 4
  have hj_min_dx : d_x / 8 ≤ j_min := by dsimp [j_min]; omega
  have hj_max_dx : 16 * j_max ≤ 5 * d_x := by dsimp [j_max]; omega
  set stepW : ℕ := H_step + 1
  set N_strips : ℕ := (j_max - j_min) / stepW + 1
  let stripEv : ℕ → List ℕ → Prop := fun q rem =>
    stripHitEvC c n k_x l_x T C_max D_y (j_min + q * stepW)
      (min (min (j_min + q * stepW + H_step) j_max) m_rem) ξ rem
  let P_win : List ℕ → Prop := fun rem => ∃ q ∈ Finset.range N_strips, stripEv q rem
  let tailEv : (ℕ × ℕ) → List ℕ → Prop := fun p rem =>
    p.1 ≤ m_rem ∧ (rem.take p.1).sum = d_x + p.2 ∧
      (Δ : ℝ) < |(d_x + p.2 + 3 : ℝ) - 4 * ((p.1 + 1 : ℕ) : ℝ)|
  let TailIdx := Finset.range (d_x + 1) ×ˢ Finset.Icc 1 T
  let P_tail : List ℕ → Prop := fun rem => ∃ p ∈ TailIdx, tailEv p rem
  have hsplit :
      geomPairTupleExpect m_rem (fun rem =>
          if HitLargeTriangleC c n k_x l_x T C_max D_y m_rem ξ rem then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m_rem (fun rem => if P_win rem then 1 else 0) +
          geomPairTupleExpect m_rem (fun rem => if P_tail rem then 1 else 0) := by
    rw [← geomPairTupleExpect_add_of_bd m_rem 1 _ _
      (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)]
    refine geomPairTupleExpect_mono_of_bd m_rem 2 _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun rem _ h2 => ?_)
      (fun _ _ _ => by split_ifs <;> norm_num)
    by_cases hhit : HitLargeTriangleC c n k_x l_x T C_max D_y m_rem ξ rem
    · simp only [hhit, ↓reduceIte]
      rcases hhit with ⟨hsmall, j, hjm, t, ht_mem, hsum_j, hblk_j, hDy_j⟩
      have ht_bd := Finset.mem_Icc.mp ht_mem
      have h2j_le_sum : 2 * j ≤ (rem.take j).sum := by
        have hlen_t : (rem.take j).length = j := List.length_take_of_le (by omega)
        have hs : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := by
          intro l hl; induction l with
          | nil => simp
          | cons a as ihl =>
            have ha := hl a List.mem_cons_self
            have has := ihl fun x hx => hl x (List.mem_cons_of_mem _ hx)
            simp only [List.length_cons, List.sum_cons]; omega
        have hle2 := hs (rem.take j) fun x hx => h2 x (List.mem_of_mem_take hx)
        rwa [hlen_t] at hle2
      by_cases hwin_case : |(d_x + t + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)| ≤ (Δ : ℝ)
      · have hwin_nat : j_min ≤ j ∧ j ≤ j_max := by
          have h1 := (abs_le.mp hwin_case).1
          have h2r := (abs_le.mp hwin_case).2
          dsimp [j_min, j_max]; constructor
          · have h2z : ((d_x : ℤ) - (Δ : ℤ)) ≤ 4 * (j : ℤ) := by
              have : (d_x : ℝ) + (t : ℝ) + 3 - 4 * ((j : ℝ) + 1) ≤ (Δ : ℝ) := by
                push_cast at h2r; exact h2r
              have h1t : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_bd.1
              exact_mod_cast (by linarith : (d_x : ℝ) - (Δ : ℝ) ≤ 4 * (j : ℝ))
            omega
          · have h1z : 4 * (j : ℤ) ≤ (d_x : ℤ) + (T : ℤ) + (Δ : ℤ) := by
              have : -(Δ : ℝ) ≤ (d_x : ℝ) + (t : ℝ) + 3 - 4 * ((j : ℝ) + 1) := by
                push_cast at h1; exact h1
              have hT_r : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht_bd.2
              exact_mod_cast (by linarith : 4 * (j : ℝ) ≤ (d_x : ℝ) + (T : ℝ) + (Δ : ℝ))
            omega
        set q : ℕ := (j - j_min) / stepW
        have hq_mem : q ∈ Finset.range N_strips := Finset.mem_range.mpr (by
          dsimp [q, N_strips]
          have := Nat.div_le_div_right (c := stepW) (show j - j_min ≤ j_max - j_min by omega)
          omega)
        have hj_in_strip : j ∈ Finset.Icc (j_min + q * stepW)
            (min (min (j_min + q * stepW + H_step) j_max) m_rem) := by
          have hdiv_rem := Nat.div_add_mod (j - j_min) stepW
          have hmod_lt : (j - j_min) % stepW < stepW := Nat.mod_lt _ (by dsimp [stepW]; omega)
          have hcomm : q * stepW = stepW * q := mul_comm q stepW
          refine Finset.mem_Icc.mpr ⟨by dsimp [q] at hdiv_rem hcomm ⊢; omega, ?_⟩
          refine le_min (le_min ?_ hwin_nat.2) hjm
          dsimp [q, stepW] at hdiv_rem hmod_lt hcomm ⊢; omega
        have hpwin : P_win rem :=
          ⟨q, hq_mem, hsmall, j, Finset.mem_filter.mpr ⟨hj_in_strip, t, ht_mem, hblk_j, hDy_j⟩,
            t, ht_mem, hsum_j⟩
        linarith [show (1 : ℝ) ≤ if P_win rem then 1 else 0 by simp [hpwin],
          show (0 : ℝ) ≤ if P_tail rem then 1 else 0 by split_ifs <;> norm_num]
      · push Not at hwin_case
        have hptail : P_tail rem :=
          ⟨(j, t), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), ht_mem⟩,
            hjm, hsum_j, hwin_case⟩
        linarith [show (1 : ℝ) ≤ if P_tail rem then 1 else 0 by simp [hptail],
          show (0 : ℝ) ≤ if P_win rem then 1 else 0 by split_ifs <;> norm_num]
    · simp only [hhit, ↓reduceIte]; split_ifs <;> norm_num
  have hwin_le : geomPairTupleExpect m_rem (fun rem => if P_win rem then (1 : ℝ) else 0) ≤
      C₁ * ((T * (C_max + 1) : ℕ) : ℝ) * (1 / Real.sqrt (d_x + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) := by
    have h1 : geomPairTupleExpect m_rem (fun rem => if P_win rem then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m_rem (fun rem => ∑ q ∈ Finset.range N_strips,
          if stripEv q rem then (1 : ℝ) else 0) := by
      refine geomPairTupleExpect_mono_of_bd m_rem ((N_strips + 1 : ℕ) : ℝ) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun rem _ _ => ?_)
        (fun _ _ _ => le_trans (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> norm_num)
          (by simp only [Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; linarith))
      by_cases hw : P_win rem
      · simp only [hw, ↓reduceIte]
        rcases hw with ⟨q, hq, hsev⟩
        exact le_trans (by simp [hsev] : (1 : ℝ) ≤ if stripEv q rem then 1 else 0)
          (Finset.single_le_sum (f := fun q => if stripEv q rem then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hq)
      · simp only [hw, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have h2 := geomPairTupleExpect_finset_sum_le (Finset.range N_strips) m_rem
      (fun q rem => if stripEv q rem then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
    have hsum_q := le_trans (le_trans h1 h2) (Finset.sum_le_card_nsmul _ _
      (8 * C_ll * ((T * (C_max + 1) : ℕ) : ℝ) * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))))
      fun q _ => window_q_strip_bound_c n k_x l_x T C_max D_y m_rem j_min j_max H_step stepW q
        hk hc h2T h8D (by dsimp [H_step]; omega) hm15 hj_min_dx hj_max_dx hξ hb hc_ll hC_ll hpt)
    simp only [Finset.card_range, nsmul_eq_mul] at hsum_q
    exact le_trans hsum_q (window_strip_algebra d_x T D_y L_cut K_c N_strips (T * (C_max + 1))
      hC_ll (by dsimp [K_c]; omega)
      (n_strips_real_le j_min j_max Δ T D_y h2T h8D (by dsimp [j_min, j_max]; omega)))
  have htail_le : geomPairTupleExpect m_rem (fun rem => if P_tail rem then (1 : ℝ) else 0) ≤
      C₁ * (((d_x + 1) * T : ℕ) : ℝ) * Real.exp (-((L_cut : ℝ) ^ 2)) := by
    have h1 : geomPairTupleExpect m_rem (fun rem => if P_tail rem then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m_rem (fun rem => ∑ p ∈ TailIdx, if tailEv p rem then (1 : ℝ) else 0) := by
      refine geomPairTupleExpect_mono_of_bd m_rem ((TailIdx.card + 1 : ℕ) : ℝ) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun rem _ _ => ?_)
        (fun _ _ _ => le_trans (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> norm_num)
          (by simp only [nsmul_eq_mul, mul_one]; push_cast; linarith))
      by_cases hpt_c : P_tail rem
      · simp only [hpt_c, ↓reduceIte]
        rcases hpt_c with ⟨p, hp, hpev⟩
        exact le_trans (by simp [hpev] : (1 : ℝ) ≤ if tailEv p rem then 1 else 0)
          (Finset.single_le_sum (f := fun p => if tailEv p rem then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hp)
      · simp only [hpt_c, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have h2 := geomPairTupleExpect_finset_sum_le TailIdx m_rem
      (fun p rem => if tailEv p rem then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
    have htao_bd : ∀ j ≤ d_x, taoG (j + 1) (c_ll * (Δ : ℝ)) ≤ 2 * Real.exp (-((L_cut : ℝ) ^ 2)) := by
      intro j hj
      have hcK : (1 : ℝ) ≤ c_ll * (K_c : ℝ) := by
        have h1c : 1 / c_ll ≤ (K_c : ℝ) := le_trans (Nat.le_ceil _)
          (by exact_mod_cast (by dsimp [K_c]; omega : Nat.ceil (1 / c_ll) ≤ K_c))
        exact (div_le_iff₀ hc_ll).mp h1c |>.trans_eq (mul_comm (K_c : ℝ) c_ll)
      set M : ℝ := (L_cut : ℝ) * ((Nat.sqrt (d_x + 1) : ℝ) + 1)
      have hcΔ_ge : M ≤ c_ll * (Δ : ℝ) := by
        rw [show (Δ : ℝ) = (K_c : ℝ) * M by dsimp [Δ, M]; push_cast; ring, ← mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hcK
      have hsqrt_gt : (d_x + 1 : ℝ) ≤ ((Nat.sqrt (d_x + 1) : ℝ) + 1) ^ 2 := by
        exact_mod_cast (by rw [sq]; exact (Nat.lt_succ_sqrt (d_x + 1)).le)
      have hsq_exp : (L_cut : ℝ) ^ 2 ≤ (c_ll * (Δ : ℝ)) ^ 2 / (j + 1 : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have hj_r : (j + 1 : ℝ) ≤ (d_x + 1 : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ d_x + 1)
        have hM2 : (L_cut : ℝ) ^ 2 * (j + 1 : ℝ) ≤ M ^ 2 := by
          calc (L_cut : ℝ) ^ 2 * (j + 1 : ℝ) ≤ (L_cut : ℝ) ^ 2 * (d_x + 1 : ℝ) :=
                mul_le_mul_of_nonneg_left hj_r (by positivity)
            _ ≤ (L_cut : ℝ) ^ 2 * ((Nat.sqrt (d_x + 1) : ℝ) + 1) ^ 2 :=
                mul_le_mul_of_nonneg_left hsqrt_gt (by positivity)
            _ = M ^ 2 := by dsimp [M]; ring
        linarith [pow_le_pow_left₀ (by positivity) hcΔ_ge 2]
      have h_lt_sqrt : (L_cut : ℝ) ≤ (Nat.sqrt (d_x + 1) : ℝ) + 1 := by
        have h3 : (L_cut : ℝ) * ((Nat.sqrt (d_x + 1) : ℝ) + 1) ≤ (d_x + 1 : ℝ) := by
          have hK1 : 1 ≤ K_c := by dsimp [K_c]; omega
          have h1 : L_cut * (Nat.sqrt (d_x + 1) + 1) ≤ Δ := by
            calc L_cut * (Nat.sqrt (d_x + 1) + 1) = 1 * L_cut * (Nat.sqrt (d_x + 1) + 1) := by ring
              _ ≤ K_c * L_cut * (Nat.sqrt (d_x + 1) + 1) := by gcongr
          exact_mod_cast (by omega : L_cut * (Nat.sqrt (d_x + 1) + 1) ≤ d_x + 1)
        have h5 : (L_cut : ℝ) * ((Nat.sqrt (d_x + 1) : ℝ) + 1) ≤
            ((Nat.sqrt (d_x + 1) : ℝ) + 1) * ((Nat.sqrt (d_x + 1) : ℝ) + 1) := by linarith
        exact le_of_mul_le_mul_right h5 (by positivity)
      have habs_exp : (L_cut : ℝ) ^ 2 ≤ |c_ll * (Δ : ℝ)| := by
        rw [abs_of_nonneg (by positivity)]
        exact le_trans (by dsimp [M]; rw [sq]; exact mul_le_mul_of_nonneg_left h_lt_sqrt (by positivity))
          hcΔ_ge
      unfold taoG
      rw [ite_eq_right (Nat.succ_ne_zero j)]; push_cast
      linarith [Real.exp_le_exp.mpr (neg_le_neg hsq_exp), Real.exp_le_exp.mpr (neg_le_neg habs_exp)]
    have hsum_p := le_trans (le_trans h1 h2) (Finset.sum_le_card_nsmul _ _
      (C₁ * Real.exp (-((L_cut : ℝ) ^ 2))) fun ⟨j, t⟩ hp_mem => by
      simp only [TailIdx, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp_mem
      by_cases hjm : j ≤ m_rem
      · have hmono_p :
            geomPairTupleExpect m_rem (fun rem => if tailEv (j, t) rem then (1 : ℝ) else 0) ≤
              geomPairTupleExpect m_rem (fun rem => if (rem.take j).sum = d_x + t then (1 : ℝ) else 0) :=
          geomPairTupleExpect_mono_of_bd m_rem 1 _ _
            (fun _ _ _ => by split_ifs <;> norm_num)
            (fun rem _ _ => by
              by_cases hev : tailEv (j, t) rem
              · simp [hev, hev.2.1]
              · simp [hev]; split_ifs <;> norm_num)
            (fun _ _ _ => by split_ifs <;> norm_num)
        rw [geomPairTupleExpect_take j m_rem hjm (fun l => if l.sum = d_x + t then (1 : ℝ) else 0)] at hmono_p
        by_cases hgap : (Δ : ℝ) < |(d_x + t + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|
        · have hpt_jt := hpt j (d_x + t)
          have hrpow1 : ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ j + 1)) (by norm_num)
          have hG_mono : taoG (j + 1) (c_ll * |(d_x + t + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|) ≤
              taoG (j + 1) (c_ll * (Δ : ℝ)) := by
            refine taoG_mono_abs ?_
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left hgap.le hc_ll.le
          have hKc1 : (1 : ℝ) ≤ (K_c : ℝ) := by exact_mod_cast (by omega : 1 ≤ K_c)
          calc geomPairTupleExpect m_rem (fun rem => if tailEv (j, t) rem then (1 : ℝ) else 0)
              ≤ geomPairTupleExpect j (fun l => if l.sum = d_x + t then (1 : ℝ) else 0) := hmono_p
            _ ≤ 4 * C_ll * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
                  taoG (j + 1) (c_ll * |(d_x + t + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|) := by
                push_cast at hpt_jt ⊢; exact hpt_jt
            _ ≤ 4 * C_ll * 1 * (2 * Real.exp (-((L_cut : ℝ) ^ 2))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hrpow1 (by positivity))
                  (le_trans hG_mono (htao_bd j (by omega))) (taoG_nonneg _ _) (by positivity)
            _ = (8 * C_ll) * Real.exp (-((L_cut : ℝ) ^ 2)) := by ring
            _ ≤ C₁ * Real.exp (-((L_cut : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right (by dsimp [C₁]; nlinarith) (Real.exp_pos _).le
        · have hzero : geomPairTupleExpect m_rem (fun rem => if tailEv (j, t) rem then (1 : ℝ) else 0) = 0 :=
            (geomPairTupleExpect_congr_len m_rem _ _ fun rem _ _ => by
              simp [show ¬ tailEv (j, t) rem from fun h => hgap h.2.2]).trans
              (geomPairTupleExpect_const m_rem 0)
          rw [hzero]; positivity
      · have hzero : geomPairTupleExpect m_rem (fun rem => if tailEv (j, t) rem then (1 : ℝ) else 0) = 0 :=
          (geomPairTupleExpect_congr_len m_rem _ _ fun rem _ _ => by
            simp [show ¬ tailEv (j, t) rem from fun h => hjm h.1]).trans
            (geomPairTupleExpect_const m_rem 0)
        rw [hzero]; positivity)
    simp only [TailIdx, Finset.card_product, Finset.card_range, Nat.card_Icc, nsmul_eq_mul] at hsum_p
    rw [show (d_x + 1) * (T + 1 - 1) = (d_x + 1) * T by simp] at hsum_p
    push_cast at hsum_p ⊢; linarith
  linarith [hsplit, hwin_le, htail_le]

/-! ## 4. Non-Vacuity Witnesses (`c = 5`, `c = -1`, `c = 3`) & Bundle (`PT #288`) -/

/-- Non-vacuity witness confirming `c = 5` and `c = -1` preserve non-zero `symRepAtC`,
`c = 3` collapses to `0` at `ξ = 3^12`, `oddPartNat 12 = 3`, `3x + 5` trap cycles, and non-closure. -/
theorem large_triangles_five_trap_and_c3_witness :
    (symRepAtC 5 13 13 0 1 ≠ 0 ∧ symRepAtC (-1) 13 13 0 1 ≠ 0) ∧
    symRepAtC 3 13 13 0 ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) = 0 ∧
    (v2 12 = 2 ∧ oddPartNat 12 = 3) ∧
    (syrOddStepC 5 19 = 31 ∧ syrOddStepC 5 31 = 49 ∧ syrOddStepC 5 49 = 19) := by
  have hv12 : v2 12 = 2 := by simpa using v2_pow_two_mul_odd 2 3 (by decide)
  have ho12 : oddPartNat 12 = 3 := by unfold oddPartNat; rw [hv12]; norm_num
  refine ⟨⟨?_, ?_⟩, ?_, ⟨hv12, ho12⟩, syracuse_cylinders_five_trap_and_c3_witness.2.1⟩
  · simpa [symRepAtC] using triangle_geometry_five_trap_and_c3_witness.2.1.1
  · simpa [symRepAtC] using triangle_geometry_five_trap_and_c3_witness.2.1.2
  · simpa [symRepAtC] using triangle_geometry_five_trap_and_c3_witness.2.2.1

/-- **PT `#288` (`odd_c_section7_large_triangles_core`):**
Bundles odd-`c` point coordinates, `black_pointVal2C_five_lt_eight_k`, `wall_symRep_preserved_c`,
parameterised `tao_lemma_7_10_large_triangles_c`, and `c = 5 / -1 / 3` witnesses. -/
theorem odd_c_section7_large_triangles_core :
    (∀ {c : ℤ} {n k l : ℕ}, 13 ≤ k → k ≤ n → c % 3 ≠ 0 →
      ∀ {ξ : ZMod (3 ^ n)}, ¬ 3 ∣ ξ.val → isBlackC c n k l ξ →
      5 * pointVal2C c n k l ξ < 8 * k) ∧
    (∀ {c : ℤ}, c % 3 ≠ 0 → ∀ {c_ll C_ll : ℝ}, 0 < c_ll → 0 < C_ll →
      (∀ j L₀ : ℕ, geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) ≤
        4 * C_ll * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
          taoG (j + 1) (c_ll * |(L₀ + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|)) →
      let K_c : ℕ := Nat.ceil (1 / c_ll) + 1
      let C₁ : ℝ := 256 * (K_c : ℝ) * C_ll
      1 ≤ K_c ∧ 0 < C₁ ∧
        ∀ {n k_x l_x T C_max D_y L_cut m_rem : ℕ} {ξ : ZMod (3 ^ n)},
          k_x ≤ n → 2 * m_rem + 15 ≤ k_x → ¬ 3 ∣ ξ.val → isBlackC c n k_x l_x ξ →
          2 * T ≤ D_y → 8 ≤ D_y → 1 ≤ L_cut →
          4 * (K_c * L_cut * (Nat.sqrt (pointVal2C c n k_x l_x ξ + 1) + 1)) + 4 * T ≤
            pointVal2C c n k_x l_x ξ →
          geomPairTupleExpect m_rem (fun rem =>
              if HitLargeTriangleC c n k_x l_x T C_max D_y m_rem ξ rem then (1 : ℝ) else 0) ≤
            C₁ * ((T * (C_max + 1) : ℕ) : ℝ) *
                (1 / Real.sqrt (pointVal2C c n k_x l_x ξ + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) +
              C₁ * (((pointVal2C c n k_x l_x ξ + 1) * T : ℕ) : ℝ) *
                Real.exp (-((L_cut : ℝ) ^ 2))) ∧
    (symRepAtC 5 13 13 0 1 ≠ 0 ∧ symRepAtC 3 13 13 0 ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) = 0) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun hk13 hk hc _ hξ hb => black_pointVal2C_five_lt_eight_k hk13 hk hc hξ hb,
   fun hc _ _ hc_ll hC_ll hpt => tao_lemma_7_10_large_triangles_c hc hc_ll hC_ll hpt,
   ⟨large_triangles_five_trap_and_c3_witness.1.1, large_triangles_five_trap_and_c3_witness.2.1⟩,
   ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCSection7LargeTrianglesCore

/- APAF Bioinformatics | OddCSection7LargeTrianglesCore.lean | Approved | 2026-12-26 -/
