/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.ChernoffDiscretePMF
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section7WhiteContraction
import CollatzAnalytic.Section7PairCombinators
import CollatzAnalytic.Section7RenewalStopEquivB
import CollatzAnalytic.Section7Lemma79Vertical
import CollatzAnalytic.Section7StripCovering

/-!
# `CollatzAnalytic.Section7Lemma710LargeTriangles`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology CollatzLean
noncomputable section
open Classical

/-- Event that a small-jump suffix `rem` after black point `(k_x, l_x)` hits a black large triangle
    (`pointVal2 ≥ D_y`) within `[l_wall + 1, l_wall + T]`. -/
def HitLargeTriangle (n k_x l_x T C_max D_y m_rem : ℕ) (ξ : ZMod (3 ^ n)) (rem : List ℕ) : Prop :=
  HasSmallJumps C_max rem ∧ ∃ j ≤ m_rem, ∃ t ∈ Finset.Icc 1 T,
    (rem.take j).sum = pointVal2 n k_x l_x ξ + t ∧
      isBlack n (k_x - 2 * j) (pointWall n k_x l_x ξ + t) ξ ∧
      D_y ≤ pointVal2 n (k_x - 2 * j) (pointWall n k_x l_x ξ + t) ξ

private theorem window_q_strip_bound (n k_x l_x T C_max D_y m_rem j_min j_max H_step stepW q : ℕ)
    {ξ : ZMod (3 ^ n)} {c C : ℝ}
    (hk : k_x ≤ n) (h2T : 2 * T ≤ D_y) (h8D : 8 ≤ D_y) (hHstep : H_step ≤ D_y / 8)
    (hm15 : 2 * m_rem + 15 ≤ k_x) (hj_min_dx : pointVal2 n k_x l_x ξ / 8 ≤ j_min)
    (hj_max_dx : 16 * j_max ≤ 5 * pointVal2 n k_x l_x ξ)
    (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k_x l_x ξ) (hc : 0 < c) (hC : 0 < C)
    (hpt : ∀ j L₀ : ℕ, geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) ≤
      4 * C * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
        taoG (j + 1) (c * |(L₀ + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|)) :
    geomPairTupleExpect m_rem (fun rem =>
      if stripHitEv n k_x l_x T C_max D_y (j_min + q * stepW)
          (min (min (j_min + q * stepW + H_step) j_max) m_rem) ξ rem then (1 : ℝ) else 0) ≤
      8 * C * ((T * (C_max + 1) : ℕ) : ℝ) *
        ((((pointVal2 n k_x l_x ξ / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
  by_cases hle : j_min + q * stepW ≤ min (min (j_min + q * stepW + H_step) j_max) m_rem
  · refine strip_hit_prob_le (j_lo := j_min + q * stepW)
      (j_hi := min (min (j_min + q * stepW + H_step) j_max) m_rem)
      hk h2T h8D ?_ (min_le_right _ _) hm15 (by omega) ?_ hξ hb hc hC hpt
    · have : min (min (j_min + q * stepW + H_step) j_max) m_rem ≤ j_min + q * stepW + H_step :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      omega
    · have : min (min (j_min + q * stepW + H_step) j_max) m_rem ≤ j_max :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      omega
  · have hemp : badStripSet n k_x l_x T D_y (j_min + q * stepW)
        (min (min (j_min + q * stepW + H_step) j_max) m_rem) ξ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hmem := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      omega
    have hzero : geomPairTupleExpect m_rem (fun rem =>
        if stripHitEv n k_x l_x T C_max D_y (j_min + q * stepW)
            (min (min (j_min + q * stepW + H_step) j_max) m_rem) ξ rem then (1 : ℝ) else 0) = 0 := by
      refine (geomPairTupleExpect_congr_len m_rem _ _ fun rem _ _ => ?_).trans
        (geomPairTupleExpect_const m_rem 0)
      have hnot : ¬ stripHitEv n k_x l_x T C_max D_y (j_min + q * stepW)
          (min (min (j_min + q * stepW + H_step) j_max) m_rem) ξ rem :=
        fun ⟨_, j, hj, _⟩ => by rw [hemp] at hj; exact Finset.notMem_empty j hj
      have hnot' : ¬ stripHitEv n k_x l_x T C_max D_y (j_min + q * stepW)
          (min (j_min + q * stepW + H_step) (min j_max m_rem)) ξ rem := by
        simpa [min_assoc] using hnot
      simp [hnot']
    rw [hzero]; positivity

/-- **Tao (2022), Lemma 7.10 (Large triangles are rare shortly after a wall crossing):**
    For a wide enough initial triangle `d_x = pointVal2 n k_x l_x ξ`, hitting a large black triangle
    `pointVal2 ≥ D_y` inside `[l_wall + 1, l_wall + T]` under `geomPairTupleExpect` has probability
    bounded by `C₁ * T * (C_max + 1) * (1 / √(d_x + 1) + L_cut / D_y) + C₁ * ((d_x + 1) * T) * exp (-L_cut^2)`. -/
theorem tao_lemma_7_10_large_triangles :
    ∃ K_c : ℕ, ∃ C₁ : ℝ, 1 ≤ K_c ∧ 0 < C₁ ∧
      ∀ {n k_x l_x T C_max D_y L_cut m_rem : ℕ} {ξ : ZMod (3 ^ n)},
        k_x ≤ n → 2 * m_rem + 15 ≤ k_x → ¬ 3 ∣ ξ.val → isBlack n k_x l_x ξ →
        1 ≤ T → 2 ≤ C_max → 2 * T ≤ D_y → 8 ≤ D_y → 1 ≤ L_cut →
        4 * (K_c * L_cut * (Nat.sqrt (pointVal2 n k_x l_x ξ + 1) + 1)) + 4 * T ≤
          pointVal2 n k_x l_x ξ →
        geomPairTupleExpect m_rem (fun rem =>
            if HitLargeTriangle n k_x l_x T C_max D_y m_rem ξ rem then (1 : ℝ) else 0) ≤
          C₁ * ((T * (C_max + 1) : ℕ) : ℝ) *
              (1 / Real.sqrt (pointVal2 n k_x l_x ξ + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) +
            C₁ * (((pointVal2 n k_x l_x ξ + 1) * T : ℕ) : ℝ) *
              Real.exp (-((L_cut : ℝ) ^ 2)) := by
  obtain ⟨c, C, hc, hC, hpt, _⟩ := geomPairTupleExpect_sum_eq_le
  refine ⟨Nat.ceil (1 / c) + 1, 256 * ((Nat.ceil (1 / c) + 1 : ℕ) : ℝ) * C, by omega, by positivity, ?_⟩
  intro n k_x l_x T C_max D_y L_cut m_rem ξ hk hm15 hξ hb hT1 hC2 h2T h8D hL1 hdx_big
  classical
  set d_x := pointVal2 n k_x l_x ξ
  set l_wall := pointWall n k_x l_x ξ
  set K_c : ℕ := Nat.ceil (1 / c) + 1
  set Δ : ℕ := K_c * L_cut * (Nat.sqrt (d_x + 1) + 1)
  have hΔ_bd : 4 * Δ + 4 * T ≤ d_x := hdx_big
  set H_step : ℕ := D_y / 8
  have hH1 : 1 ≤ H_step := by omega
  set j_min : ℕ := (d_x - Δ) / 4
  set j_max : ℕ := (d_x + T + Δ) / 4
  have hj_min_dx : d_x / 8 ≤ j_min := by dsimp [j_min]; omega
  have hj_max_dx : 16 * j_max ≤ 5 * d_x := by dsimp [j_max]; omega
  set stepW : ℕ := H_step + 1
  set N_strips : ℕ := (j_max - j_min) / stepW + 1
  let stripEv : ℕ → List ℕ → Prop := fun q rem =>
    stripHitEv n k_x l_x T C_max D_y (j_min + q * stepW)
      (min (min (j_min + q * stepW + H_step) j_max) m_rem) ξ rem
  let P_win : List ℕ → Prop := fun rem => ∃ q ∈ Finset.range N_strips, stripEv q rem
  let tailEv : (ℕ × ℕ) → List ℕ → Prop := fun p rem =>
    p.1 ≤ m_rem ∧ (rem.take p.1).sum = d_x + p.2 ∧ (Δ : ℝ) < |(d_x + p.2 + 3 : ℝ) - 4 * ((p.1 + 1 : ℕ) : ℝ)|
  let TailIdx := Finset.range (d_x + 1) ×ˢ Finset.Icc 1 T
  let P_tail : List ℕ → Prop := fun rem => ∃ p ∈ TailIdx, tailEv p rem
  have hsplit :
      geomPairTupleExpect m_rem (fun rem =>
          if HitLargeTriangle n k_x l_x T C_max D_y m_rem ξ rem then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m_rem (fun rem => if P_win rem then 1 else 0) +
          geomPairTupleExpect m_rem (fun rem => if P_tail rem then 1 else 0) := by
    rw [← geomPairTupleExpect_add_of_bd m_rem 1 _ _
      (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)]
    refine geomPairTupleExpect_mono_of_bd m_rem 2 _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun rem _ h2 => ?_)
      (fun _ _ _ => by split_ifs <;> norm_num)
    by_cases hhit : HitLargeTriangle n k_x l_x T C_max D_y m_rem ξ rem
    · simp only [hhit, ↓reduceIte]
      rcases hhit with ⟨hsmall, j, hjm, t, ht_mem, hsum_j, hblk_j, hDy_j⟩
      have ht_bd := Finset.mem_Icc.mp ht_mem
      have h2j_le_sum : 2 * j ≤ (rem.take j).sum := by
        have hlen_t : (rem.take j).length = j := List.length_take_of_le (by omega)
        have hs : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons a as ihl =>
            have ha := hl a List.mem_cons_self
            have has := ihl fun x hx => hl x (List.mem_cons_of_mem _ hx)
            simp only [List.length_cons, List.sum_cons]; omega
        have hle2 := hs (rem.take j) fun x hx => h2 x (List.mem_of_mem_take hx)
        rw [hlen_t] at hle2; exact hle2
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
          dsimp [q, N_strips]; have : (j - j_min) / stepW ≤ (j_max - j_min) / stepW :=
            Nat.div_le_div_right (by omega)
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
        have hle1 : (1 : ℝ) ≤ if P_win rem then 1 else 0 := by simp [hpwin]
        linarith [show (0 : ℝ) ≤ if P_tail rem then 1 else 0 by split_ifs <;> norm_num]
      · push Not at hwin_case
        have hj_bd : j < d_x + 1 := by omega
        have hp_mem : (j, t) ∈ TailIdx := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj_bd, ht_mem⟩
        have hptail : P_tail rem := ⟨(j, t), hp_mem, hjm, hsum_j, hwin_case⟩
        have hle1 : (1 : ℝ) ≤ if P_tail rem then 1 else 0 := by simp [hptail]
        linarith [show (0 : ℝ) ≤ if P_win rem then 1 else 0 by split_ifs <;> norm_num]
    · simp only [hhit, ↓reduceIte]; split_ifs <;> norm_num
  have hKc1 : (1 : ℝ) ≤ (K_c : ℝ) := by exact_mod_cast (by omega : 1 ≤ K_c)
  have hwin_le : geomPairTupleExpect m_rem (fun rem => if P_win rem then (1 : ℝ) else 0) ≤
      256 * (K_c : ℝ) * C * ((T * (C_max + 1) : ℕ) : ℝ) *
        (1 / Real.sqrt (d_x + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) := by
    have h1 : geomPairTupleExpect m_rem (fun rem => if P_win rem then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m_rem (fun rem => ∑ q ∈ Finset.range N_strips,
          if stripEv q rem then (1 : ℝ) else 0) := by
      refine geomPairTupleExpect_mono_of_bd m_rem ((N_strips + 1 : ℕ) : ℝ) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun rem _ _ => ?_)
        (fun rem _ _ => le_trans (Finset.sum_le_card_nsmul _ _ 1 fun q _ => by split_ifs <;> norm_num)
          (by simp only [Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; linarith))
      by_cases hw : P_win rem
      · simp only [hw, ↓reduceIte]
        rcases hw with ⟨q, hq, hsev⟩
        have h1 : (1 : ℝ) ≤ if stripEv q rem then 1 else 0 := by simp [hsev]
        exact le_trans h1 (Finset.single_le_sum
          (f := fun q => if stripEv q rem then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hq)
      · simp only [hw, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have h2 : geomPairTupleExpect m_rem (fun rem => ∑ q ∈ Finset.range N_strips,
          if stripEv q rem then (1 : ℝ) else 0) ≤
        ∑ q ∈ Finset.range N_strips, geomPairTupleExpect m_rem (fun rem => if stripEv q rem then 1 else 0) :=
      geomPairTupleExpect_finset_sum_le (Finset.range N_strips) m_rem _
        (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
    have hq_bd : ∀ q ∈ Finset.range N_strips,
        geomPairTupleExpect m_rem (fun rem => if stripEv q rem then (1 : ℝ) else 0) ≤
          8 * C * ((T * (C_max + 1) : ℕ) : ℝ) * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
      intro q _
      dsimp only [stripEv]
      exact window_q_strip_bound n k_x l_x T C_max D_y m_rem j_min j_max H_step stepW q
        hk h2T h8D (by dsimp [H_step]; omega) hm15 hj_min_dx hj_max_dx hξ hb hc hC hpt
    have hsum_q := le_trans (le_trans h1 h2) (Finset.sum_le_card_nsmul _ _ _ hq_bd)
    simp only [Finset.card_range, nsmul_eq_mul] at hsum_q
    refine le_trans hsum_q ?_
    have hdx_pos : 1 ≤ d_x := by dsimp [Δ] at hΔ_bd; omega
    have hN_bound := n_strips_real_le j_min j_max Δ T D_y h2T h8D (by dsimp [j_min, j_max]; omega)
    exact window_strip_algebra d_x T D_y L_cut K_c N_strips (T * (C_max + 1))
      hC hL1 (by dsimp [K_c]; omega) hdx_pos hN_bound
  -- Bound Tail part via union over `(j, t) ∈ TailIdx`
  have htail_le : geomPairTupleExpect m_rem (fun rem => if P_tail rem then (1 : ℝ) else 0) ≤
      256 * (K_c : ℝ) * C * (((d_x + 1) * T : ℕ) : ℝ) * Real.exp (-((L_cut : ℝ) ^ 2)) := by
    have h1 : geomPairTupleExpect m_rem (fun rem => if P_tail rem then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m_rem (fun rem => ∑ p ∈ TailIdx, if tailEv p rem then (1 : ℝ) else 0) := by
      refine geomPairTupleExpect_mono_of_bd m_rem ((TailIdx.card + 1 : ℕ) : ℝ) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun rem _ _ => ?_)
        (fun rem _ _ => le_trans (Finset.sum_le_card_nsmul _ _ 1 fun p _ => by split_ifs <;> norm_num)
          (by simp only [nsmul_eq_mul, mul_one]; push_cast; linarith))
      by_cases hpt_c : P_tail rem
      · simp only [hpt_c, ↓reduceIte]
        rcases hpt_c with ⟨p, hp, hpev⟩
        have h1 : (1 : ℝ) ≤ if tailEv p rem then 1 else 0 := by simp [hpev]
        exact le_trans h1 (Finset.single_le_sum
          (f := fun p => if tailEv p rem then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hp)
      · simp only [hpt_c, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have h2 : geomPairTupleExpect m_rem (fun rem => ∑ p ∈ TailIdx, if tailEv p rem then (1 : ℝ) else 0) ≤
        ∑ p ∈ TailIdx, geomPairTupleExpect m_rem (fun rem => if tailEv p rem then 1 else 0) :=
      geomPairTupleExpect_finset_sum_le TailIdx m_rem _
        (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
    have htao_bd : ∀ j ≤ d_x, taoG (j + 1) (c * (Δ : ℝ)) ≤ 2 * Real.exp (-((L_cut : ℝ) ^ 2)) := by
      intro j hj
      have hcK : (1 : ℝ) ≤ c * (K_c : ℝ) := by
        have hceil : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil _
        have h1c : 1 / c ≤ (K_c : ℝ) := le_trans hceil (by exact_mod_cast (by dsimp [K_c]; omega : Nat.ceil (1 / c) ≤ K_c))
        exact (div_le_iff₀ hc).mp h1c |>.trans_eq (mul_comm (K_c : ℝ) c)
      set M : ℝ := (L_cut : ℝ) * ((Nat.sqrt (d_x + 1) : ℝ) + 1)
      have hM_nn : 0 ≤ M := by positivity
      have hcΔ_ge : M ≤ c * (Δ : ℝ) := by
        have hΔ_r : (Δ : ℝ) = (K_c : ℝ) * M := by dsimp [Δ, M]; push_cast; ring
        rw [hΔ_r, ← mul_assoc]
        exact le_mul_of_one_le_left hM_nn hcK
      have hL_le_M : (L_cut : ℝ) ≤ M := by
        have hs1 : (1 : ℝ) ≤ (Nat.sqrt (d_x + 1) : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ Nat.sqrt (d_x + 1) by positivity]
        dsimp [M]; exact le_mul_of_one_le_right (by positivity) hs1
      have hM_sq : (L_cut : ℝ) ^ 2 * ((j + 1 : ℝ)) ≤ M ^ 2 := by
        have hsqrt_gt : (d_x + 1 : ℝ) ≤ ((Nat.sqrt (d_x + 1) : ℝ) + 1) ^ 2 := by
          have : d_x + 1 ≤ (Nat.sqrt (d_x + 1) + 1) ^ 2 := by
            rw [sq]; exact (Nat.lt_succ_sqrt (d_x + 1)).le
          exact_mod_cast this
        have hj_r : (j + 1 : ℝ) ≤ (d_x + 1 : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ d_x + 1)
        calc (L_cut : ℝ) ^ 2 * (j + 1 : ℝ)
            ≤ (L_cut : ℝ) ^ 2 * (d_x + 1 : ℝ) := mul_le_mul_of_nonneg_left hj_r (by positivity)
          _ ≤ (L_cut : ℝ) ^ 2 * ((Nat.sqrt (d_x + 1) : ℝ) + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left hsqrt_gt (by positivity)
          _ = M ^ 2 := by dsimp [M]; ring
      have hsq_exp : (L_cut : ℝ) ^ 2 ≤ (c * (Δ : ℝ)) ^ 2 / (j + 1 : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have hMM : M ^ 2 ≤ (c * (Δ : ℝ)) ^ 2 := pow_le_pow_left₀ hM_nn hcΔ_ge 2
        linarith
      have habs_exp : (L_cut : ℝ) ^ 2 ≤ |c * (Δ : ℝ)| := by
        have hL_le_sq : (L_cut : ℝ) ≤ (L_cut : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (L_cut : ℝ) := by exact_mod_cast hL1
          nlinarith
        -- wait we need L_cut^2 ≤ c * Δ! Let's use the M^2 bound directly only if L_cut ≤ √(d_x+1), OR wait:
        -- Wait! Is L_cut^2 ≤ M = L_cut * (√(d_x+1)+1) ALWAYS TRUE?
        -- Only if L_cut ≤ √(d_x + 1) + 1!
        -- Wait: we KNOW 4 * Δ ≤ d_x and K_c ≥ 1, so L_cut * (√(d_x + 1) + 1) ≤ d_x!
        -- Wait if d_x ≥ 4 * L_cut * √(d_x + 1), dividing by 4 * √(d_x + 1) gives L_cut ≤ d_x / √(d_x+1) ≤ √(d_x + 1)!!
        have h_lt_sqrt : (L_cut : ℝ) ≤ (Nat.sqrt (d_x + 1) : ℝ) + 1 := by
          have h1 : 4 * (L_cut * (Nat.sqrt (d_x + 1) + 1)) ≤ 4 * Δ := by
            have hK1 : 1 ≤ K_c := by dsimp [K_c]; omega
            calc 4 * (L_cut * (Nat.sqrt (d_x + 1) + 1)) = 4 * (1 * L_cut * (Nat.sqrt (d_x + 1) + 1)) := by ring
              _ ≤ 4 * (K_c * L_cut * (Nat.sqrt (d_x + 1) + 1)) := by gcongr
              _ = 4 * Δ := rfl
          have h2 : L_cut * (Nat.sqrt (d_x + 1) + 1) ≤ d_x := by omega
          have h3 : (L_cut : ℝ) * ((Nat.sqrt (d_x + 1) : ℝ) + 1) ≤ (d_x + 1 : ℝ) := by
            have : (L_cut * (Nat.sqrt (d_x + 1) + 1) : ℕ) ≤ d_x + 1 := by omega
            exact_mod_cast this
          have h4 : (d_x + 1 : ℝ) ≤ ((Nat.sqrt (d_x + 1) : ℝ) + 1) ^ 2 := by
            have : d_x + 1 ≤ (Nat.sqrt (d_x + 1) + 1) ^ 2 := by
              rw [sq]; exact (Nat.lt_succ_sqrt (d_x + 1)).le
            exact_mod_cast this
          have hs_pos : (0 : ℝ) < (Nat.sqrt (d_x + 1) : ℝ) + 1 := by positivity
          have h5 : (L_cut : ℝ) * ((Nat.sqrt (d_x + 1) : ℝ) + 1) ≤
              ((Nat.sqrt (d_x + 1) : ℝ) + 1) * ((Nat.sqrt (d_x + 1) : ℝ) + 1) := by linarith
          exact le_of_mul_le_mul_right h5 hs_pos
        have hM_sq2 : (L_cut : ℝ) ^ 2 ≤ M := by
          dsimp [M]; rw [sq]; exact mul_le_mul_of_nonneg_left h_lt_sqrt (by positivity)
        have hcΔ_nn : 0 ≤ c * (Δ : ℝ) := by positivity
        rw [abs_of_nonneg hcΔ_nn]
        exact le_trans hM_sq2 hcΔ_ge
      unfold taoG
      rw [ite_eq_right (fun h => Nat.succ_ne_zero j h)]
      push_cast
      have he1 := Real.exp_le_exp.mpr (neg_le_neg hsq_exp)
      have he2 : Real.exp (-|c * (Δ : ℝ)|) ≤ Real.exp (-((L_cut : ℝ) ^ 2)) :=
        Real.exp_le_exp.mpr (neg_le_neg habs_exp)
      linarith
    have hp_bd : ∀ p ∈ TailIdx,
        geomPairTupleExpect m_rem (fun rem => if tailEv p rem then (1 : ℝ) else 0) ≤
          256 * (K_c : ℝ) * C * Real.exp (-((L_cut : ℝ) ^ 2)) := by
      rintro ⟨j, t⟩ hp_mem
      simp only [TailIdx, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp_mem
      by_cases hjm : j ≤ m_rem
      · have hmono_p :
            geomPairTupleExpect m_rem (fun rem => if tailEv (j, t) rem then (1 : ℝ) else 0) ≤
              geomPairTupleExpect m_rem (fun rem => if (rem.take j).sum = d_x + t then (1 : ℝ) else 0) := by
          refine geomPairTupleExpect_mono_of_bd m_rem 1 _ _
            (fun _ _ _ => by split_ifs <;> norm_num)
            (fun rem _ _ => ?_)
            (fun _ _ _ => by split_ifs <;> norm_num)
          by_cases hev : tailEv (j, t) rem
          · simp [hev, hev.2.1]
          · simp [hev]; split_ifs <;> norm_num
        rw [geomPairTupleExpect_take j m_rem hjm (fun l => if l.sum = d_x + t then (1 : ℝ) else 0)] at hmono_p
        by_cases hgap : (Δ : ℝ) < |(d_x + t + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|
        · have hpt_jt := hpt j (d_x + t)
          have hrpow1 : ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ j + 1)) (by norm_num)
          have hG_mono : taoG (j + 1) (c * |(d_x + t + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|) ≤
              taoG (j + 1) (c * (Δ : ℝ)) := by
            refine taoG_mono_abs ?_
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left hgap.le hc.le
          have hG2 := htao_bd j (by omega)
          have hC_le : 8 * C ≤ 256 * (K_c : ℝ) * C := by nlinarith
          calc geomPairTupleExpect m_rem (fun rem => if tailEv (j, t) rem then (1 : ℝ) else 0)
              ≤ geomPairTupleExpect j (fun l => if l.sum = d_x + t then (1 : ℝ) else 0) := hmono_p
            _ ≤ 4 * C * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
                  taoG (j + 1) (c * |(d_x + t + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|) := by
                push_cast at hpt_jt ⊢; exact hpt_jt
            _ ≤ 4 * C * 1 * taoG (j + 1) (c * (Δ : ℝ)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow1 (by positivity)) hG_mono
                  (taoG_nonneg _ _) (by positivity)
            _ ≤ 4 * C * 1 * (2 * Real.exp (-((L_cut : ℝ) ^ 2))) :=
                mul_le_mul_of_nonneg_left hG2 (by positivity)
            _ = (8 * C) * Real.exp (-((L_cut : ℝ) ^ 2)) := by ring
            _ ≤ (256 * (K_c : ℝ) * C) * Real.exp (-((L_cut : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
        · have hzero : geomPairTupleExpect m_rem (fun rem => if tailEv (j, t) rem then (1 : ℝ) else 0) = 0 := by
            refine (geomPairTupleExpect_congr_len m_rem _ _ fun rem _ _ => ?_).trans
              (geomPairTupleExpect_const m_rem 0)
            have : ¬ tailEv (j, t) rem := fun h => hgap h.2.2
            simp [this]
          rw [hzero]; positivity
      · have hzero : geomPairTupleExpect m_rem (fun rem => if tailEv (j, t) rem then (1 : ℝ) else 0) = 0 := by
          refine (geomPairTupleExpect_congr_len m_rem _ _ fun rem _ _ => ?_).trans
            (geomPairTupleExpect_const m_rem 0)
          have : ¬ tailEv (j, t) rem := fun h => hjm h.1
          simp [this]
        rw [hzero]; positivity
    have hsum_p := le_trans (le_trans h1 h2) (Finset.sum_le_card_nsmul _ _ _ hp_bd)
    simp only [TailIdx, Finset.card_product, Finset.card_range, Nat.card_Icc, nsmul_eq_mul] at hsum_p
    have hcard_eq : (d_x + 1) * (T + 1 - 1) = (d_x + 1) * T := by simp
    rw [hcard_eq] at hsum_p
    push_cast at hsum_p ⊢
    linarith [hsum_p]
  linarith [hsplit, hwin_le, htail_le]

theorem whiteCount_append (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs₁ cs₂ : List ℕ) :
    whiteCount n t L ξ (cs₁ ++ cs₂) =
      whiteCount n t L ξ cs₁ + whiteCount n (t + 2 * cs₁.length) (L + cs₁.sum) ξ cs₂ := by
  induction cs₁ generalizing t L with
  | nil => simp [whiteCount]
  | cons c cs₁ ih =>
    simp only [List.cons_append, List.length_cons, List.sum_cons]
    rw [show whiteCount n t L ξ (c :: (cs₁ ++ cs₂)) =
        (if isWhite n (n - t) (L + 2) ξ then 1 else 0) +
          whiteCount n (t + 2) (L + c) ξ (cs₁ ++ cs₂) from rfl]
    rw [show whiteCount n t L ξ (c :: cs₁) =
        (if isWhite n (n - t) (L + 2) ξ then 1 else 0) +
          whiteCount n (t + 2) (L + c) ξ cs₁ from rfl]
    rw [ih (t + 2) (L + c)]
    have ht_eq : t + 2 + 2 * cs₁.length = t + 2 * (cs₁.length + 1) := by omega
    have hl_eq : L + c + cs₁.sum = L + (c + cs₁.sum) := by omega
    rw [ht_eq, hl_eq, add_assoc]

theorem whiteCount_shift_L (n t L₀ L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    whiteCount n t (L₀ + L) ξ cs = whiteCount n t L (ξ * (halfMod3Pow n) ^ L₀) cs := by
  induction cs generalizing t L with
  | nil => rfl
  | cons c cs ih =>
    rw [show whiteCount n t (L₀ + L) ξ (c :: cs) =
        (if isWhite n (n - t) (L₀ + L + 2) ξ then 1 else 0) +
          whiteCount n (t + 2) (L₀ + L + c) ξ cs from rfl]
    rw [show whiteCount n t L (ξ * (halfMod3Pow n) ^ L₀) (c :: cs) =
        (if isWhite n (n - t) (L + 2) (ξ * (halfMod3Pow n) ^ L₀) then 1 else 0) +
          whiteCount n (t + 2) (L + c) (ξ * (halfMod3Pow n) ^ L₀) cs from rfl]
    have hw : isWhite n (n - t) (L₀ + L + 2) ξ ↔
        isWhite n (n - t) (L + 2) (ξ * (halfMod3Pow n) ^ L₀) := by
      have heq : ξ * (halfMod3Pow n) ^ (L₀ + L + 2) =
          (ξ * (halfMod3Pow n) ^ L₀) * (halfMod3Pow n) ^ (L + 2) := by
        rw [show L₀ + L + 2 = L₀ + (L + 2) by omega, pow_add, mul_assoc]
      simp only [isWhite, heq]
    have hc_eq : L₀ + L + c = L₀ + (L + c) := by omega
    have ih' := ih (t + 2) (L + c)
    rw [hc_eq]
    by_cases hwt : isWhite n (n - t) (L₀ + L + 2) ξ
    · have hwt' : isWhite n (n - t) (L + 2) (ξ * (halfMod3Pow n) ^ L₀) := hw.mp hwt
      simp only [hwt, hwt', ↓reduceIte, ih']
    · have hwt' : ¬ isWhite n (n - t) (L + 2) (ξ * (halfMod3Pow n) ^ L₀) := fun h => hwt (hw.mpr h)
      simp only [hwt, hwt', ↓reduceIte, ih']

theorem not_three_dvd_mul_halfMod3Pow {n L₀ : ℕ} (hn : 1 ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    ¬ 3 ∣ (ξ * (halfMod3Pow n) ^ L₀).val := by
  intro hdvd
  let φ : ZMod (3 ^ n) →+* ZMod 3 := ZMod.castHom (dvd_pow_self 3 (by omega : n ≠ 0)) (ZMod 3)
  have hval : φ ξ = (ξ.val : ZMod 3) := by
    change ZMod.castHom (dvd_pow_self 3 (by omega : n ≠ 0)) (ZMod 3) ξ = _
    rw [← ZMod.natCast_zmod_val ξ]; simp [map_natCast]
  have h0 : φ ξ * (φ (halfMod3Pow n)) ^ L₀ = 0 := by
    rw [← map_pow, ← map_mul, ← ZMod.natCast_zmod_val (ξ * (halfMod3Pow n) ^ L₀), map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ 3).mpr hdvd
  have hhalf2 : (2 : ZMod 3) * φ (halfMod3Pow n) = 1 := by
    have h1 := congrArg φ (two_mul_halfMod3Pow n)
    rw [map_mul, map_ofNat, map_one] at h1
    exact h1
  have hkill : φ ξ = 0 := by
    calc φ ξ = φ ξ * ((2 : ZMod 3) * φ (halfMod3Pow n)) ^ L₀ := by rw [hhalf2, one_pow, mul_one]
      _ = (φ ξ * (φ (halfMod3Pow n)) ^ L₀) * (2 : ZMod 3) ^ L₀ := by ring
      _ = 0 := by rw [h0, zero_mul]
  rw [hval] at hkill
  exact hξ ((ZMod.natCast_eq_zero_iff _ 3).mp hkill)

private theorem three_pow_le_two_pow_of_eight_le {a b : ℕ} (hab : 8 * a ≤ 5 * b) :
    3 ^ a ≤ 2 ^ b := by
  have h : (3 ^ a) ^ 5 ≤ (2 ^ b) ^ 5 := by
    calc (3 ^ a) ^ 5 = (3 ^ 5) ^ a := by rw [← pow_mul, mul_comm a 5, pow_mul]
      _ ≤ (2 ^ 8) ^ a := Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) a
      _ = 2 ^ (8 * a) := by rw [← pow_mul]
      _ ≤ 2 ^ (5 * b) := Nat.pow_le_pow_right (by decide) hab
      _ = (2 ^ b) ^ 5 := by rw [← pow_mul, mul_comm b 5]
  exact (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp h

theorem black_pointVal2_five_lt_eight_k {n k l : ℕ} (hk13 : 13 ≤ k) (hk : k ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k l ξ) :
    5 * pointVal2 n k l ξ < 8 * k := by
  have hb_sym := (isBlack_iff_symRepAt.mp hb).2.2
  set r := symRepAt n k l ξ
  have hr_ne : r ≠ 0 := by
    dsimp [r, symRepAt]
    rw [dif_pos hk]
    exact symRep_unit_ne_zero (by omega) hk hξ
  have h2d_le : 2 ^ pointVal2 n k l ξ ≤ r.natAbs := by
    have hf := two_pow_val2_mul_oddPart r.natAbs (Int.natAbs_pos.mpr hr_ne)
    have hu_pos : 1 ≤ oddPart r.natAbs := Nat.pos_of_ne_zero fun h0 => by
      have : oddPart r.natAbs % 2 = 1 := oddPart_odd r.natAbs (Int.natAbs_pos.mpr hr_ne)
      omega
    change 2 ^ val2 r.natAbs ≤ r.natAbs
    calc 2 ^ val2 r.natAbs = 2 ^ val2 r.natAbs * 1 := (mul_one _).symm
      _ ≤ 2 ^ val2 r.natAbs * oddPart r.natAbs := Nat.mul_le_mul_left _ hu_pos
      _ = r.natAbs := hf
  have hlt3 : (2 : ℤ) ^ pointVal2 n k l ξ < (3 : ℤ) ^ k := by
    have h2z : (2 : ℤ) ^ pointVal2 n k l ξ ≤ |r| := by rw [Int.abs_eq_natAbs]; exact_mod_cast h2d_le
    exact lt_of_lt_of_le (lt_of_le_of_lt h2z hb_sym) (pow_le_pow_right₀ (by norm_num) (by omega))
  by_contra hnot
  have hge := three_pow_le_two_pow_of_eight_le (by omega : 8 * k ≤ 5 * pointVal2 n k l ξ)
  have hgez : (3 : ℤ) ^ k ≤ (2 : ℤ) ^ pointVal2 n k l ξ := by exact_mod_cast hge
  omega

theorem geomPairTupleExpect_append_nonneg_mul (a b : ℕ) (B_F B_G M : ℝ)
    (F : List ℕ → ℝ) (G : List ℕ → List ℕ → ℝ)
    (hF : ∀ cs₁, cs₁.length = a → (∀ c ∈ cs₁, 2 ≤ c) → 0 ≤ F cs₁ ∧ F cs₁ ≤ B_F)
    (hG : ∀ cs₁ cs₂, cs₁.length = a → cs₂.length = b →
      (∀ c ∈ cs₁, 2 ≤ c) → (∀ c ∈ cs₂, 2 ≤ c) → 0 ≤ G cs₁ cs₂ ∧ G cs₁ cs₂ ≤ B_G)
    (hmul : ∀ cs₁, cs₁.length = a → (∀ c ∈ cs₁, 2 ≤ c) →
      geomPairTupleExpect b (fun cs₂ => G cs₁ cs₂) ≤ M)
    (hM0 : 0 ≤ M) :
    geomPairTupleExpect (a + b) (fun cs => F (cs.take a) * G (cs.take a) (cs.drop a)) ≤
      M * geomPairTupleExpect a F := by
  induction a generalizing F G with
  | zero =>
    simp only [zero_add, List.take_zero, List.drop_zero, geomPairTupleExpect]
    have hF0 := hF [] rfl fun _ hc => by simp at hc
    rw [geomPairTupleExpect_mul_const b (F []) (fun cs₂ => G [] cs₂)]
    calc F [] * geomPairTupleExpect b (fun cs₂ => G [] cs₂)
        ≤ F [] * M := mul_le_mul_of_nonneg_left (hmul [] rfl fun _ hc => by simp at hc) hF0.1
      _ = M * F [] := mul_comm _ _
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [geomPairTupleExpect]
    have hB_F : 0 ≤ B_F := by
      have hh := hF (List.replicate (a + 1) 2) (List.length_replicate) fun x hx => by simp at hx; omega
      exact le_trans hh.1 hh.2
    have hB_G : 0 ≤ B_G := by
      have hh := hG (List.replicate (a + 1) 2) (List.replicate b 2)
        (List.length_replicate) (List.length_replicate)
        (fun x hx => by simp at hx; omega) (fun x hx => by simp at hx; omega)
      exact le_trans hh.1 hh.2
    have hpt : ∀ c, 2 ≤ c →
        geomPairTupleExpect (a + b) (fun cs =>
          F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1))) ≤
        M * geomPairTupleExpect a (fun cs₁ => F (c :: cs₁)) := by
      intro c hc
      have hcon :
          geomPairTupleExpect (a + b) (fun cs =>
            F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1))) =
          geomPairTupleExpect (a + b) (fun cs => F (c :: cs.take a) * G (c :: cs.take a) (cs.drop a)) := by
        refine geomPairTupleExpect_congr_len (a + b) _ _ fun cs _ _ => ?_
        simp [List.take_succ_cons, List.drop_succ_cons]
      rw [hcon]
      exact ih (fun cs₁ => F (c :: cs₁)) (fun cs₁ cs₂ => G (c :: cs₁) cs₂)
        (fun cs₁ hlen h2 => hF (c :: cs₁) (by simp [hlen])
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]))
        (fun cs₁ cs₂ h1 h2 hc1 hc2 => hG (c :: cs₁) cs₂ (by simp [h1]) h2
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact hc1 x hm]) hc2)
        (fun cs₁ hlen h2 => hmul (c :: cs₁) (by simp [hlen])
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]))
    let B : ℝ := max (B_F * B_G) (M * B_F)
    have hmono :
        geomPairExpect (fun c => geomPairTupleExpect (a + b) (fun cs =>
          F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)))) ≤
        geomPairExpect (fun c => M * geomPairTupleExpect a (fun cs₁ => F (c :: cs₁))) := by
      refine geomPairExpect_mono_of_bd B
        (fun c hc => geomPairTupleExpect_nonneg fun cs hlen h2 => ?_)
        hpt (fun c hc => ?_)
      · have htlen : ((c :: cs).take (a + 1)).length = a + 1 := by simp; omega
        have hdlen : ((c :: cs).drop (a + 1)).length = b := by simp; omega
        have hc2 : ∀ x ∈ c :: cs, 2 ≤ x := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]
        exact mul_nonneg (hF ((c :: cs).take (a + 1)) htlen fun x hx => hc2 x (List.mem_of_mem_take hx)).1
          (hG ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)) htlen hdlen
            (fun x hx => hc2 x (List.mem_of_mem_take hx))
            (fun x hx => hc2 x (List.mem_of_mem_drop hx))).1
      · have h0 : 0 ≤ geomPairTupleExpect a (fun cs₁ => F (c :: cs₁)) :=
          geomPairTupleExpect_nonneg fun cs₁ hlen h2 =>
            (hF (c :: cs₁) (by simp [hlen])
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm])).1
        have h1 : geomPairTupleExpect a (fun cs₁ => F (c :: cs₁)) ≤ B_F :=
          geomPairTupleExpect_le_const a B_F hB_F _ fun cs₁ hlen h2 =>
            hF (c :: cs₁) (by simp [hlen])
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm])
        exact le_trans (mul_le_mul_of_nonneg_left h1 hM0) (le_max_right _ _)
    exact le_trans hmono (le_of_eq (geomPairExpect_mul_left M _))

theorem geomPairTupleExpect_subslice (i t m : ℕ) (hit : i + t ≤ m) (Q : List ℕ → Prop) :
    geomPairTupleExpect m (fun cs => if Q ((cs.drop i).take t) then 1 else 0) =
      geomPairTupleExpect t (fun sub => if Q sub then 1 else 0) := by
  have htake : ∀ (a b : ℕ) (R : List ℕ → Prop),
      geomPairTupleExpect (a + b) (fun cs => if R (cs.take a) then 1 else 0) =
        geomPairTupleExpect a (fun cs => if R cs then 1 else 0) := by
    intro a b R
    induction a generalizing R with
    | zero =>
      simp only [zero_add, List.take_zero, geomPairTupleExpect]
      by_cases h : R []
      · simp only [h, ↓reduceIte]
        exact geomPairTupleExpect_const b 1
      · simp only [h, ↓reduceIte]
        exact geomPairTupleExpect_const b 0
    | succ a ih =>
      rw [Nat.succ_add]
      simp only [geomPairTupleExpect]
      have hcon : (fun c => geomPairTupleExpect (a + b) (fun cs => if R ((c :: cs).take (a + 1)) then (1 : ℝ) else 0)) =
          fun c => geomPairTupleExpect a (fun cs => if R (c :: cs) then (1 : ℝ) else 0) := by
        funext c
        have hcon1 : geomPairTupleExpect (a + b) (fun cs => if R ((c :: cs).take (a + 1)) then (1 : ℝ) else 0) =
            geomPairTupleExpect (a + b) (fun cs => if R (c :: cs.take a) then (1 : ℝ) else 0) :=
          geomPairTupleExpect_congr_len (a + b) _ _ fun _ _ _ => rfl
        rw [hcon1]
        exact ih (fun sub => R (c :: sub))
      rw [hcon]
  have hdrop : ∀ (j r : ℕ) (hjr : j ≤ r) (R : List ℕ → Prop),
      geomPairTupleExpect r (fun cs => if R (cs.drop j) then 1 else 0) =
        geomPairTupleExpect (r - j) (fun sub => if R sub then 1 else 0) := by
    intro j r hjr R
    induction j generalizing r R with
    | zero => simp
    | succ j ih =>
      cases r with
      | zero => omega
      | succ r =>
        simp only [geomPairTupleExpect]
        have hcon : (fun c => geomPairTupleExpect r (fun cs => if R ((c :: cs).drop (j + 1)) then (1 : ℝ) else 0)) =
            fun _ => geomPairTupleExpect (r - j) (fun sub => if R sub then (1 : ℝ) else 0) := by
          funext c
          have hcon1 : geomPairTupleExpect r (fun cs => if R ((c :: cs).drop (j + 1)) then (1 : ℝ) else 0) =
              geomPairTupleExpect r (fun cs => if R (cs.drop j) then (1 : ℝ) else 0) :=
            geomPairTupleExpect_congr_len r _ _ fun _ _ _ => rfl
          rw [hcon1]
          exact ih r (by omega) R
        rw [hcon, geomPairExpect_const']
        simp [Nat.succ_sub_succ]
  have hdrop_m : geomPairTupleExpect m (fun cs => if Q ((cs.drop i).take t) then 1 else 0) =
      geomPairTupleExpect (m - i) (fun sub => if Q (sub.take t) then 1 else 0) :=
    hdrop i m (by omega) (fun sub => Q (sub.take t))
  rw [hdrop_m, show m - i = t + (m - i - t) by omega]
  exact htake t (m - i - t) Q

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7Lemma710LargeTriangles.lean | Approved | 2026-12-07 -/
