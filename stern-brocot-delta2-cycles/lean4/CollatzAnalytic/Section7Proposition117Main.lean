/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section7WhiteContraction
import CollatzAnalytic.Section7PairCombinators
import CollatzAnalytic.Section7EpochPigeonhole
import CollatzAnalytic.Section7Proposition117

/-!
# `CollatzAnalytic.Section7Proposition117Main`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology CollatzLean
noncomputable section
open Classical

/-- **Tao (2022), Proposition 1.17 (`f-decay` - All-level Fourier decay):**
    For every `A : ℕ`, `‖syracIterCharAt N m ξ‖ ≤ C_out * N ^ (-A)` uniformly across all scales
    `1 ≤ N ≤ m` and all primitive frequencies `¬ 3 ∣ ξ.val`. -/
theorem tao_proposition_1_17 : AllLevelFourierDecay := by
  intro A
  obtain ⟨K_β, hK_β_le⟩ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one whiteBeta_pos_lt_one.1.le whiteBeta_pos_lt_one.2).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) |>.exists_forall_of_atTop
  set K1 : ℕ := max 1 K_β
  have hK1_le : whiteBeta ^ K1 ≤ 1 / 2 := hK_β_le K1 (le_max_right _ _)
  set R_stage : ℕ := 128 * K1 * (A + 1) + 1
  set P_exp : ℕ := 32 * A + 32
  set T_req : ℕ := max (100 + kc710) (2 ^ (P_exp + 24 + Nat.ceil c1_710) + 4 * R_stage + 40)
  set L_cut : ℕ := 2 * (T_req ^ 4 + 2)
  set N₀ : ℕ := 2 ^ (16 * L_cut + 64)
  let C_out : ℝ := max 1 ((N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) + 2)
  refine ⟨C_out, by positivity, ?_⟩
  intro N m hN1 hNm ξ hξ
  rw [syracIterCharAt_eq_of_le hNm ξ, ← syracIterShiftChar_zero_zero N ξ]
  by_cases hN_small : N < N₀
  · have h1 : ‖syracIterShiftChar N 0 0 N ξ‖ ≤ 1 := by
      have h0 := tao_proposition_7_1 N 0 0 0 N 0 (by omega) ξ
      rw [Nat.mul_zero, Nat.zero_add] at h0
      have hwc0 : ¬ whiteCount N 0 0 ξ [] < 0 := Nat.not_lt_zero _
      simp only [pow_zero, geomPairTupleExpect, hwc0, ↓reduceIte, add_zero] at h0
      exact h0
    have hN_r : (N : ℝ) ≤ N₀ := by exact_mod_cast hN_small.le
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hpowA : (N : ℝ) ^ (A : ℝ) ≤ (N₀ : ℝ) ^ A := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hN_pos.le hN_r A
    have hrpow : (1 : ℝ) ≤ (N₀ : ℝ) ^ A * (N : ℝ) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hN_pos _)]
      exact hpowA
    have hmax : (N₀ : ℝ) ^ A ≤ C_out :=
      le_trans (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (32 * A + 1) + 2 by positivity]) (le_max_right _ _)
    calc ‖syracIterShiftChar N 0 0 N ξ‖ ≤ 1 := h1
      _ ≤ (N₀ : ℝ) ^ A * (N : ℝ) ^ (-(A : ℝ)) := hrpow
      _ ≤ C_out * (N : ℝ) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg hN_pos.le _)
  · have hN_ge : N₀ ≤ N := Nat.not_lt.mp hN_small
    set q : ℕ := (Nat.log 2 N) / 16
    have hlog_ge : 16 * L_cut + 64 ≤ Nat.log 2 N := by
      by_contra hnot
      have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
      have h2 : 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ (16 * L_cut + 64) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hq_ge : 4 ≤ q := by dsimp [q]; omega
    have hLcut_le_q : L_cut ≤ q := by dsimp [q]; omega
    have hstage_req : ∀ s < q, T_req ≤ Nat.sqrt (Nat.sqrt (Nat.log 2 (stageK N s) + 2)) := by
      intro s hs
      have hN_k : 2 ^ (7 * q + L_cut) ≤ 2 ^ (7 * q) * stageK N s := by
        have h100 : 100 ^ s ≤ 2 ^ (7 * q) := by
          calc 100 ^ s ≤ (2 ^ 7) ^ s := Nat.pow_le_pow_left (by decide : 100 ≤ 2 ^ 7) s
            _ = 2 ^ (7 * s) := by rw [← pow_mul]
            _ ≤ 2 ^ (7 * q) := Nat.pow_le_pow_right (by decide) (by omega)
        have h7qL : 7 * q + L_cut ≤ Nat.log 2 N := by dsimp [q] at hLcut_le_q ⊢; omega
        calc 2 ^ (7 * q + L_cut) ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by decide) h7qL
          _ ≤ N := Nat.pow_log_le_self 2 (by omega)
          _ ≤ 100 ^ s * stageK N s := N_le_hundred_pow_mul_stageK N s
          _ ≤ 2 ^ (7 * q) * stageK N s := Nat.mul_le_mul_right _ h100
      rw [pow_add] at hN_k
      have h2L_k : 2 ^ L_cut ≤ stageK N s := Nat.le_of_mul_le_mul_left hN_k (pow_pos (by decide) (7 * q))
      have hLcut_log : L_cut ≤ Nat.log 2 (stageK N s) := by
        by_contra hnot
        have hlt : stageK N s < 2 ^ (Nat.log 2 (stageK N s) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) (stageK N s)
        have h2 : 2 ^ (Nat.log 2 (stageK N s) + 1) ≤ 2 ^ L_cut :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hT4 : T_req ^ 4 ≤ Nat.log 2 (stageK N s) + 2 := by dsimp [L_cut] at hLcut_log; omega
      have hT2 : T_req ^ 2 ≤ Nat.sqrt (Nat.log 2 (stageK N s) + 2) :=
        Nat.le_sqrt.mpr (by calc T_req ^ 2 * T_req ^ 2 = T_req ^ 4 := by ring
          _ ≤ Nat.log 2 (stageK N s) + 2 := hT4)
      exact Nat.le_sqrt.mpr (by calc T_req * T_req = T_req ^ 2 := by ring
        _ ≤ Nat.sqrt (Nat.log 2 (stageK N s) + 2) := hT2)
    let W : ℝ := (2 : ℝ) ^ P_exp
    have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
    let m_tot : ℕ := stageSumM N q
    let rem : ℕ := N - 2 * m_tot
    have hm_tot_le : 2 * m_tot ≤ N := by
      rw [← stageT_eq_two_mul_stageSumM N q]; have := stageT_add_stageK N q; omega
    have hN_split : 2 * m_tot + rem = N := by omega
    let R_total : ℕ := ((q + 1) / 4) * R_stage
    have htri := tao_proposition_7_1 N 0 0 m_tot rem R_total (by omega) ξ
    rw [hN_split] at htri
    have hexp_one : geomPairTupleExpect m_tot (stageProd N ξ R_stage W q) ≤ 1 :=
      stageProd_expect_le_one hN1 hξ (by omega) hstage_req
    let E_low : ℕ := A * (Nat.log 2 N + 1)
    have h_Elow_le : E_low ≤ 16 * A * (q + 1) := by
      have hlog_lt : Nat.log 2 N + 1 ≤ 16 * (q + 1) := by dsimp [q]; omega
      calc E_low = A * (Nat.log 2 N + 1) := rfl
        _ ≤ A * (16 * (q + 1)) := Nat.mul_le_mul_left A hlog_lt
        _ = 16 * A * (q + 1) := by ring
    have h_pt_markov : ∀ cs, cs.length = m_tot → (∀ c ∈ cs, 2 ≤ c) →
        (if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ E_low * stageProd N ξ R_stage W q cs := by
      intro cs hlen _
      by_cases hwc : whiteCount N 0 0 ξ cs < R_total
      · simp only [hwc, ↓reduceIte]
        have hgd : stageGoodCount N ξ R_stage q cs * R_stage ≤ whiteCount N 0 0 ξ cs :=
          stageGoodCount_mul_R_le_whiteCount N ξ R_stage q cs (le_of_eq hlen.symm)
        have hgd_lt : stageGoodCount N ξ R_stage q cs < (q + 1) / 4 := by
          by_contra hnot
          have h1 : ((q + 1) / 4) * R_stage ≤ stageGoodCount N ξ R_stage q cs * R_stage :=
            Nat.mul_le_mul_right R_stage (Nat.not_lt.mp hnot)
          omega
        set g := stageGoodCount N ξ R_stage q cs
        have h4g : 4 * g ≤ q := by omega
        have hexp_nat : E_low + g ≤ P_exp * (q - g) :=
          stage_nat_exponent_ineq rfl h_Elow_le h4g hq_ge
        have h2pow : (2 : ℝ) ^ (E_low + g) ≤ (2 : ℝ) ^ (P_exp * (q - g)) :=
          pow_le_pow_right₀ (by norm_num) hexp_nat
        rw [stageProd_eq_pow]
        change (1 : ℝ) ≤ (1 / 2 : ℝ) ^ E_low * (W ^ (q - g) * (1 / 2 : ℝ) ^ g)
        have hW_eq : W ^ (q - g) = (2 : ℝ) ^ (P_exp * (q - g)) := by dsimp [W]; rw [← pow_mul]
        rw [hW_eq, show (1 / 2 : ℝ) ^ E_low = ((2 : ℝ) ^ E_low)⁻¹ by simp [one_div],
          show (1 / 2 : ℝ) ^ g = ((2 : ℝ) ^ g)⁻¹ by simp [one_div]]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (E_low + g) := by positivity
        rw [show ((2 : ℝ) ^ E_low)⁻¹ * ((2 : ℝ) ^ (P_exp * (q - g)) * ((2 : ℝ) ^ g)⁻¹) =
            (2 : ℝ) ^ (P_exp * (q - g)) / (2 : ℝ) ^ (E_low + g) by rw [pow_add]; ring]
        exact (one_le_div hpos).mpr h2pow
      · simp only [hwc, ↓reduceIte]
        exact mul_nonneg (by positivity) (stageProd_bounds N ξ R_stage W hW1 q cs).1
    have hmarkov_mono :
        geomPairTupleExpect m_tot (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ E_low * geomPairTupleExpect m_tot (stageProd N ξ R_stage W q) := by
      have h1 :
          geomPairTupleExpect m_tot (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
            geomPairTupleExpect m_tot (fun cs => (1 / 2 : ℝ) ^ E_low * stageProd N ξ R_stage W q cs) :=
        geomPairTupleExpect_mono_of_bd m_tot (W ^ q) _ _
          (fun _ _ _ => by split_ifs <;> norm_num)
          h_pt_markov
          (fun cs _ _ => le_trans (mul_le_mul_of_nonneg_left (stageProd_bounds N ξ R_stage W hW1 q cs).2 (by positivity))
            (mul_le_of_le_one_left (pow_nonneg (by linarith) q) (pow_le_one₀ (by norm_num) (by norm_num))))
      rw [geomPairTupleExpect_mul_const] at h1; exact h1
    have hmarkov_le :
        geomPairTupleExpect m_tot (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ E_low := le_trans hmarkov_mono (mul_le_of_le_one_right (by positivity) hexp_one)
    have hKR_le : K1 * E_low ≤ R_total := stage_nat_kr_ineq rfl h_Elow_le hq_ge
    have hbeta_le : whiteBeta ^ R_total ≤ (1 / 2 : ℝ) ^ E_low := by
      calc whiteBeta ^ R_total ≤ whiteBeta ^ (K1 * E_low) :=
            pow_le_pow_of_le_one whiteBeta_pos_lt_one.1.le whiteBeta_pos_lt_one.2.le hKR_le
        _ = (whiteBeta ^ K1) ^ E_low := by rw [pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ E_low := pow_le_pow_left₀ (pow_nonneg whiteBeta_pos_lt_one.1.le K1) hK1_le E_low
    have hhalf_rpow : (1 / 2 : ℝ) ^ E_low ≤ (N : ℝ) ^ (-(A : ℝ)) := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hN_lt : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide) N
      have h_inv : (1 / 2 : ℝ) ^ (Nat.log 2 N + 1) ≤ (N : ℝ)⁻¹ := by
        rw [show (1 / 2 : ℝ) ^ (Nat.log 2 N + 1) = ((2 : ℝ) ^ (Nat.log 2 N + 1))⁻¹ by simp [one_div]]
        exact inv_anti₀ hN_pos hN_lt.le
      calc (1 / 2 : ℝ) ^ E_low = ((1 / 2 : ℝ) ^ (Nat.log 2 N + 1)) ^ A := by
            dsimp [E_low]; rw [mul_comm, pow_mul]
        _ ≤ ((N : ℝ)⁻¹) ^ A := pow_le_pow_left₀ (by positivity) h_inv A
        _ = (N : ℝ) ^ (-(A : ℝ)) := by rw [Real.rpow_neg hN_pos.le, Real.rpow_natCast, inv_pow]
    have h2_le_Cout : (2 : ℝ) ≤ C_out := by
      have h0 : (0 : ℝ) ≤ (N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) := by positivity
      exact le_trans (by linarith) (le_max_right _ _)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    calc ‖syracIterShiftChar N 0 0 N ξ‖
        ≤ whiteBeta ^ R_total +
            geomPairTupleExpect m_tot (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) := htri
      _ ≤ (1 / 2 : ℝ) ^ E_low + (1 / 2 : ℝ) ^ E_low := add_le_add hbeta_le hmarkov_le
      _ ≤ (N : ℝ) ^ (-(A : ℝ)) + (N : ℝ) ^ (-(A : ℝ)) := add_le_add hhalf_rpow hhalf_rpow
      _ = 2 * (N : ℝ) ^ (-(A : ℝ)) := by ring
      _ ≤ C_out * (N : ℝ) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_right h2_le_Cout (Real.rpow_nonneg hN_pos.le _)

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7Proposition117Main.lean | Approved | 2026-12-07 -/
