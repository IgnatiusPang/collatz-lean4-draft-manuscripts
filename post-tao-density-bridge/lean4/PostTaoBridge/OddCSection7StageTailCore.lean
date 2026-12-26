/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCSection7LocalLimitBase
import PostTaoBridge.OddCSection7StagePigeonholeBase
import PostTaoBridge.OddCSection7Proposition117Core

/-!
# Odd-`c` Section 7 Single-Stage White-Count Tail Bound (Proposition 7.3)

Discharges the single-stage tail hypothesis `hstage` inside
`OddCSection7Proposition117Core.stageProdC_expect_le_one` unconditionally for every `c : ℤ`
with `c % 3 ≠ 0`, reusing `OddCSection7LocalLimitBase` (unconditional Lemma 7.10),
`OddCSection7Lemma79Base` (unconditional Lemma 7.9), and `OddCSection7StagePigeonholeBase`:

1. `stage_pair_pref_strip_bound_c` & `stage_pair_strip_bound_c`.
2. `stage_whiteCount_prob_bound_c` (unconditional Proposition 7.3).
3. `stage_whiteCount_le_inv_two_pow_c`: `ℙ(whiteCountC < R_stage) ≤ (1 / 2) ^ (P_exp + 1)`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSection7StageTailCore

open scoped BigOperators
open PostTaoBridge.OddCSection7TriangleGeometryBase
open PostTaoBridge.OddCSection7PairExpectationBase
open PostTaoBridge.OddCSection7WhiteContractionCore
open PostTaoBridge.OddCSection7PairCombinatorsBase
open PostTaoBridge.OddCSection7PairCombinatorsCore
open PostTaoBridge.OddCSection7WallCoordinatesBase
open PostTaoBridge.OddCSection7LargeTrianglesCore
open PostTaoBridge.OddCSection7LocalLimitBase
open PostTaoBridge.OddCSection7Lemma79Base
open PostTaoBridge.OddCSection7EpochPigeonholeCore
open PostTaoBridge.OddCSection7EpochTrackerBase
open PostTaoBridge.OddCSection7StagePigeonholeBase
open PostTaoBridge.OddCSection7Proposition117Core

noncomputable section
open Classical

theorem stage_pair_pref_strip_bound_c {c : ℤ} (hc : c % 3 ≠ 0)
    {N t_s L₀ m_s k_s C_max S_log L₂ K_ep B : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s)
    (hL2 : max 1000 kc710C ≤ L₂) (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = L₂ ^ 14)
    (hKep_ge : 4 ≤ K_ep) (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hk_lt_log : k_s < 2 ^ (Nat.log 2 k_s + 1)) (hL2_log : L₂ = Nat.log 2 k_s + 2)
    {x y M_gap D_y : ℕ} {pref : List ℕ} (hpref_len : pref.length ≤ m_s)
    (hstop : isEpochStartAtC c N t_s L₀ ξ x pref = true) :
    geomPairTupleExpect (m_s - pref.length)
        (fun rem =>
          if (∀ d ∈ pref ++ rem, 2 ≤ d) ∧
              PairBadCondC c N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y (pref ++ rem)
          then (1 : ℝ) else 0) ≤
      4 * c1_710C * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
        c1_710C * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := by
  let Q_rem : List ℕ → Prop := fun rem =>
    (∀ d ∈ pref ++ rem, 2 ≤ d) ∧
      PairBadCondC c N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y (pref ++ rem)
  have hS1 : 1 ≤ S_log := by rw [hS_eq]; exact Nat.one_le_pow 14 L₂ (by omega)
  have hC2 : 2 ≤ C_max := by omega
  have hrhs_nn : 0 ≤ 4 * c1_710C * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
      c1_710C * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := by
    have := c1_710C_pos; positivity
  by_cases hex : ∃ rem : List ℕ, rem.length = m_s - pref.length ∧ (∀ d ∈ rem, 2 ≤ d) ∧ Q_rem rem
  swap
  · have hzero : geomPairTupleExpect (m_s - pref.length) (fun rem => if Q_rem rem then (1 : ℝ) else 0) = 0 :=
      (geomPairTupleExpect_congr_len (m_s - pref.length) _ (fun _ => 0) fun rem hrl hr2 =>
        ite_eq_right fun hq => hex ⟨rem, hrl, hr2, hq⟩).trans (geomPairTupleExpect_const _ 0)
    linarith
  rcases hex with ⟨rem₀, hrem0_len, _, ⟨_, hbad0⟩⟩
  rcases hbad0 with ⟨hxy, hy_ec0, _, _, _, hgood0, hM1, _, hM2, _, hDy_hi0⟩
  set cs₀ := pref ++ rem₀
  have hcs0_len : cs₀.length = m_s := by simp [cs₀, hrem0_len, hpref_len]
  have hkt_N : t_s + 2 * m_s + 15 ≤ N := by omega
  set s_x := pref.length
  have hrem0_ne : rem₀ ≠ [] := by
    intro hnil
    have hcs0_sx : cs₀.length = s_x := by simp [cs₀, hnil, s_x]
    have hx_lt := (epochStartStepC_spec (lt_trans hxy hy_ec0)).1
    have htake : cs₀.take s_x = cs₀ := by simp [cs₀, hnil, s_x]
    rcases lt_or_eq_of_le (show epochStartStepC c N t_s L₀ ξ cs₀ x ≤ s_x by omega) with hlt | heq
    · have htake_s : cs₀.take s_x =
          cs₀.take (epochStartStepC c N t_s L₀ ξ cs₀ x) ++
            (cs₀.take s_x).drop (epochStartStepC c N t_s L₀ ξ cs₀ x) := by
        have h := (List.take_append_drop (epochStartStepC c N t_s L₀ ξ cs₀ x) (cs₀.take s_x)).symm
        rwa [List.take_take, Nat.min_eq_left hlt.le] at h
      have hne : (cs₀.take s_x).drop (epochStartStepC c N t_s L₀ ξ cs₀ x) ≠ [] := by
        intro he; have hl := congrArg List.length he
        simp [List.length_drop, List.length_take] at hl; omega
      have hf := isEpochStartAtC_unique c N t_s L₀ ξ x _ _
        (epochStartStepC_spec (lt_trans hxy hy_ec0)).2 hne
      rw [← htake_s, htake] at hf
      have hst' : isEpochStartAtC c N t_s L₀ ξ x cs₀ = true := by simpa [cs₀, hnil] using hstop
      rw [hst'] at hf; cases hf
    · omega
  have hsx_eq0 : epochStartStepC c N t_s L₀ ξ cs₀ x = s_x :=
    epochStartStepC_append_eq x pref rem₀ hrem0_ne hstop
  set k_x := N - (t_s + 2 * s_x)
  set l_x := L₀ + 2 + pref.sum
  have hblk_x : isBlackC c N k_x l_x ξ := by
    have hst := hstop; unfold isEpochStartAtC at hst
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
    have hb := hst.1.2; rw [runEpochTrkC_steps, runEpochTrkC_curL] at hb; exact hb
  set d_x := pointVal2C c N k_x l_x ξ
  have hdx_eq0 : epochWidthC c N t_s L₀ ξ cs₀ x = d_x := by
    dsimp [epochWidthC]; rw [hsx_eq0]; simp [cs₀, s_x, k_x, l_x, d_x]
  have hB2_dx : B ^ 2 ≤ d_x := by rw [← hdx_eq0]; exact hgood0.2.1
  have hB_le_sq_dx : B ≤ Nat.sqrt d_x := Nat.le_sqrt.mpr (by simpa [sq] using hB2_dx)
  have hMgap_dx : 2 * C_max * S_log * M_gap ≤ Nat.sqrt d_x := by
    rw [← hdx_eq0]; have h4le := hgood0.2.2.1
    rcases hM2 with rfl | hlt
    · have h1 : 1 ≤ epochGapC c N t_s L₀ C_max ξ cs₀ x y := Nat.le_add_left 1 _
      exact (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_right S_log (by omega : 2 * C_max ≤ 4 * C_max))).trans
        ((Nat.mul_le_mul_left _ h1).trans h4le)
    · calc 2 * C_max * S_log * M_gap ≤ 2 * C_max * S_log * (2 * epochGapC c N t_s L₀ C_max ξ cs₀ x y) :=
            Nat.mul_le_mul_left _ hlt.le
        _ = 4 * C_max * S_log * epochGapC c N t_s L₀ C_max ξ cs₀ x y := by ring
        _ ≤ Nat.sqrt (epochWidthC c N t_s L₀ ξ cs₀ x) := h4le
  have hMgap_Dy : C_max * S_log * M_gap ≤ D_y := by
    have h4le := hgood0.2.2.2
    rcases hM2 with rfl | hlt
    · have h1 : 1 ≤ epochGapC c N t_s L₀ C_max ξ cs₀ x y := Nat.le_add_left 1 _
      have h2w : 4 * (C_max * S_log * 1) < 2 * D_y := by
        calc 4 * (C_max * S_log * 1) = 4 * C_max * S_log * 1 := by ring
          _ ≤ 4 * C_max * S_log * epochGapC c N t_s L₀ C_max ξ cs₀ x y := Nat.mul_le_mul_left _ h1
          _ ≤ epochWidthC c N t_s L₀ ξ cs₀ y := h4le
          _ < 2 * D_y := hDy_hi0
      omega
    · have h2w : 2 * (C_max * S_log * M_gap) < 2 * D_y := by
        calc 2 * (C_max * S_log * M_gap) ≤ 4 * C_max * S_log * epochGapC c N t_s L₀ C_max ξ cs₀ x y := by
              nlinarith [hlt.le]
          _ ≤ epochWidthC c N t_s L₀ ξ cs₀ y := h4le
          _ < 2 * D_y := hDy_hi0
      omega
  set T : ℕ := C_max * M_gap
  have hS2 : 2 ≤ S_log := by
    rw [hS_eq]; exact le_trans (by omega : 2 ≤ L₂) (Nat.le_self_pow (by decide : 14 ≠ 0) L₂)
  have h2T : 2 * T ≤ D_y :=
    calc 2 * T = M_gap * (C_max * 2) := by dsimp [T]; ring
      _ ≤ M_gap * (C_max * S_log) := Nat.mul_le_mul_left M_gap (Nat.mul_le_mul_left C_max hS2)
      _ = C_max * S_log * M_gap := by ring
      _ ≤ D_y := hMgap_Dy
  have h8T : 8 ≤ T := le_trans (by omega : 8 ≤ C_max) (Nat.le_mul_of_pos_right C_max hM1)
  have h8D : 8 ≤ D_y := le_trans (by omega : 8 ≤ 2 * T) h2T
  have hL_pos : 1 ≤ L₂ := by omega
  have hsq_dx_ge : 8 * kc710C * L₂ + 1 ≤ Nat.sqrt d_x := by
    have hkc : kc710C ≤ L₂ := by omega
    have hB_ge : 512 * L₂ ^ 15 ≤ B := by
      rw [hB_eq, hC_eq, hS_eq]
      calc 512 * L₂ ^ 15 = 64 * (8 * L₂ * L₂ ^ 14) := by ring
        _ ≤ (16 * K_ep) * (8 * L₂ * L₂ ^ 14) := Nat.mul_le_mul_right _ (by omega)
        _ = 16 * K_ep * (8 * L₂) * L₂ ^ 14 := by ring
    have h1 : 8 * kc710C * L₂ + 1 ≤ 8 * L₂ ^ 2 + 1 := by
      have hmul : kc710C * L₂ ≤ L₂ * L₂ := Nat.mul_le_mul_right L₂ hkc
      calc 8 * kc710C * L₂ + 1 = 8 * (kc710C * L₂) + 1 := by ring
        _ ≤ 8 * (L₂ * L₂) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 8 hmul) 1
        _ = 8 * L₂ ^ 2 + 1 := by ring
    have h2 : 8 * L₂ ^ 2 + 1 ≤ 512 * L₂ ^ 15 := by
      have h2_15 : L₂ ^ 2 ≤ L₂ ^ 15 := Nat.pow_le_pow_right hL_pos (by decide : 2 ≤ 15)
      have h1_15 : 1 ≤ L₂ ^ 15 := Nat.one_le_pow 15 L₂ hL_pos
      omega
    calc 8 * kc710C * L₂ + 1 ≤ 8 * L₂ ^ 2 + 1 := h1
      _ ≤ 512 * L₂ ^ 15 := h2
      _ ≤ B := hB_ge
      _ ≤ Nat.sqrt d_x := hB_le_sq_dx
  have hdx_big : 4 * (kc710C * L₂ * (Nat.sqrt (d_x + 1) + 1)) + 4 * T ≤ d_x := by
    have hsq1 : Nat.sqrt (d_x + 1) ≤ Nat.sqrt d_x + 1 := by
      have hlt : d_x < (Nat.sqrt d_x + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt d_x
      have hstrict : (Nat.sqrt d_x + 1) ^ 2 + 1 ≤ (Nat.sqrt d_x + 1 + 1) ^ 2 := by
        calc (Nat.sqrt d_x + 1) ^ 2 + 1 ≤ (Nat.sqrt d_x + 1) ^ 2 + (2 * (Nat.sqrt d_x + 1) + 1) := by omega
          _ = (Nat.sqrt d_x + 1 + 1) ^ 2 := by ring
      have hlt2 : d_x + 1 < (Nat.sqrt d_x + 1 + 1) ^ 2 := by omega
      have hle_sq : Nat.sqrt (d_x + 1) ^ 2 ≤ d_x + 1 := by simpa [sq] using Nat.sqrt_le (d_x + 1)
      exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (lt_of_le_of_lt hle_sq hlt2))
    have hdx_pos : 2 ≤ Nat.sqrt d_x := le_trans (hB_eq ▸
      by rw [mul_assoc (16 * K_ep) C_max S_log]
         exact le_trans (by omega : 2 ≤ 16 * K_ep)
           (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hS1))) hB_le_sq_dx
    have hterm1 : 4 * (kc710C * L₂ * (Nat.sqrt (d_x + 1) + 1)) ≤ 8 * kc710C * L₂ * Nat.sqrt d_x := by
      have := Nat.mul_le_mul_left (4 * (kc710C * L₂)) (show Nat.sqrt (d_x + 1) + 1 ≤ 2 * Nat.sqrt d_x by omega)
      linarith
    have hterm2 : 4 * T ≤ Nat.sqrt d_x :=
      calc 4 * T = 2 * C_max * 2 * M_gap := by dsimp [T]; ring
        _ ≤ 2 * C_max * S_log * M_gap :=
            Nat.mul_le_mul_right M_gap (Nat.mul_le_mul_left (2 * C_max) hS2)
        _ ≤ Nat.sqrt d_x := hMgap_dx
    calc 4 * (kc710C * L₂ * (Nat.sqrt (d_x + 1) + 1)) + 4 * T
        ≤ (8 * kc710C * L₂ + 1) * Nat.sqrt d_x := by
          linarith [show 8 * kc710C * L₂ * Nat.sqrt d_x + Nat.sqrt d_x =
            (8 * kc710C * L₂ + 1) * Nat.sqrt d_x by ring]
      _ ≤ Nat.sqrt d_x * Nat.sqrt d_x := Nat.mul_le_mul_right _ hsq_dx_ge
      _ ≤ d_x := Nat.sqrt_le d_x
  have hm15_x : 2 * (m_s - s_x) + 15 ≤ k_x := by
    have hkx_eq : k_x = N - (t_s + 2 * s_x) := rfl
    have h1 : t_s + 2 * m_s + 15 ≤ N := by omega
    have h2 : s_x ≤ m_s := hpref_len
    omega
  have h710 := tao_lemma_7_10_large_triangles_c_uncond (C_max := C_max) hc (Nat.sub_le N _) hm15_x hξ hblk_x
    h2T h8D hL_pos hdx_big
  have himp_hit : ∀ rem : List ℕ, rem.length = m_s - s_x → (∀ d ∈ rem, 2 ≤ d) → Q_rem rem →
      HitLargeTriangleC c N k_x l_x T C_max D_y (m_s - s_x) ξ rem := by
    intro rem hrl _ ⟨_, hbad⟩
    rcases hbad with ⟨hxy', hy_ec', _, hsm', _, _, _, hgap', _, hDy_lo', _⟩
    set cs := pref ++ rem
    have hcs_len : cs.length = m_s := by simp [cs, hrl, hpref_len, s_x]
    have hrem_ne : rem ≠ [] := by
      intro hnil
      have hcs_sx : cs.length = s_x := by simp [cs, hnil, s_x]
      have hx_lt := (epochStartStepC_spec (lt_trans hxy' hy_ec')).1
      have htake : cs.take s_x = cs := by simp [cs, hnil, s_x]
      rcases lt_or_eq_of_le (show epochStartStepC c N t_s L₀ ξ cs x ≤ s_x by omega) with hlt | heq
      · have htake_s : cs.take s_x =
            cs.take (epochStartStepC c N t_s L₀ ξ cs x) ++
              (cs.take s_x).drop (epochStartStepC c N t_s L₀ ξ cs x) := by
          have h := (List.take_append_drop (epochStartStepC c N t_s L₀ ξ cs x) (cs.take s_x)).symm
          rwa [List.take_take, Nat.min_eq_left hlt.le] at h
        have hne : (cs.take s_x).drop (epochStartStepC c N t_s L₀ ξ cs x) ≠ [] := by
          intro he; have hl := congrArg List.length he
          simp [List.length_drop, List.length_take] at hl; omega
        have hf := isEpochStartAtC_unique c N t_s L₀ ξ x _ _
          (epochStartStepC_spec (lt_trans hxy' hy_ec')).2 hne
        rw [← htake_s, htake] at hf
        have hst' : isEpochStartAtC c N t_s L₀ ξ x cs = true := by simpa [cs, hnil] using hstop
        rw [hst'] at hf; cases hf
      · omega
    have hsx_eq : epochStartStepC c N t_s L₀ ξ cs x = s_x :=
      epochStartStepC_append_eq x pref rem hrem_ne hstop
    set sy := epochStartStepC c N t_s L₀ ξ cs y
    have hsy_lt : sy < cs.length := (epochStartStepC_spec hy_ec').1
    have hord := epoch_order_c hxy' hy_ec'
    have hex := (epochEndStepC_bounds (lt_trans hxy' hy_ec')).1
    have htm : t_s + 2 * cs.length + 15 ≤ N := by rw [hcs_len]; exact hkt_N
    have hgb := epoch_gap_step_sum_bound_c htm hsm' hxy' hy_ec'
    have hgs := epochGapC_spec (by omega : 1 ≤ C_max) htm hsm' hxy' hy_ec'
    have hsmall_rem : HasSmallJumps C_max rem := fun d hd => hsm' d (List.mem_append_right pref hd)
    set j := sy - s_x
    set t := L₀ + 2 + (cs.take sy).sum - pointWallC c N k_x l_x ξ
    have hw_eq : epochWallC c N t_s L₀ ξ cs x = pointWallC c N k_x l_x ξ := by
      dsimp [epochWallC, epochWidthC, pointWallC, d_x]
      rw [hsx_eq]; simp [cs, s_x, k_x, l_x]
    have ht_lo : 1 ≤ t := by dsimp [t]; rw [← hw_eq]; exact Nat.sub_pos_of_lt hgb.1
    have ht_hi : t ≤ T := by
      dsimp [t]; rw [← hw_eq]
      exact hgs.1.trans (Nat.mul_le_mul_left C_max hgap')
    have htake_sy : cs.take sy = pref ++ rem.take j := by
      rw [show sy = pref.length + j by dsimp [j, s_x]; omega]; simp [cs, List.take_append]
    have hsum_j : (rem.take j).sum = d_x + t := by
      have hsum_sy : (cs.take sy).sum = pref.sum + (rem.take j).sum := by
        rw [htake_sy, List.sum_append]
      have hpw : pointWallC c N k_x l_x ξ = l_x + d_x := rfl
      have hlt_pw : pointWallC c N k_x l_x ξ < L₀ + 2 + (cs.take sy).sum := by
        rw [← hw_eq]; exact hgb.1
      dsimp [t, l_x] at *; omega
    have hst_y := (epochStartStepC_spec hy_ec').2
    have hblk_y : isBlackC c N (k_x - 2 * j) (pointWallC c N k_x l_x ξ + t) ξ := by
      unfold isEpochStartAtC at hst_y; simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_y
      have hb := hst_y.1.2
      rw [runEpochTrkC_steps, runEpochTrkC_curL, List.length_take_of_le hsy_lt.le] at hb
      have hk_eq : N - (t_s + 2 * sy) = k_x - 2 * j := by dsimp [k_x, j]; omega
      have hl_eq : L₀ + 2 + (cs.take sy).sum = pointWallC c N k_x l_x ξ + t := by
        have hlt_pw : pointWallC c N k_x l_x ξ < L₀ + 2 + (cs.take sy).sum := by
          rw [← hw_eq]; exact hgb.1
        dsimp [t]; omega
      rwa [hk_eq, hl_eq] at hb
    have hDy_j : D_y ≤ pointVal2C c N (k_x - 2 * j) (pointWallC c N k_x l_x ξ + t) ξ := by
      have hk_eq : N - (t_s + 2 * sy) = k_x - 2 * j := by dsimp [k_x, j]; omega
      have hl_eq : L₀ + 2 + (cs.take sy).sum = pointWallC c N k_x l_x ξ + t := by
        have hlt_pw : pointWallC c N k_x l_x ξ < L₀ + 2 + (cs.take sy).sum := by
          rw [← hw_eq]; exact hgb.1
        dsimp [t]; omega
      dsimp [epochWidthC] at hDy_lo'; rwa [hk_eq, hl_eq] at hDy_lo'
    exact ⟨hsmall_rem, j, by omega, t, Finset.mem_Icc.mpr ⟨ht_lo, ht_hi⟩, hsum_j, hblk_y, hDy_j⟩
  have hmono : geomPairTupleExpect (m_s - s_x) (fun rem => if Q_rem rem then (1 : ℝ) else 0) ≤
      geomPairTupleExpect (m_s - s_x) (fun rem =>
        if HitLargeTriangleC c N k_x l_x T C_max D_y (m_s - s_x) ξ rem then (1 : ℝ) else 0) :=
    geomPairTupleExpect_mono_of_bd (m_s - s_x) 1 _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun rem hrl hr2 => by
        by_cases hq : Q_rem rem
        · simp only [hq, himp_hit rem hrl hr2 hq, ↓reduceIte, le_rfl]
        · simp only [hq, ↓reduceIte]; split_ifs <;> norm_num)
      (fun _ _ _ => by split_ifs <;> norm_num)
  have hterm1 : c1_710C * ((T * (C_max + 1) : ℕ) : ℝ) *
        (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ)) ≤
      4 * c1_710C * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by
    have hden_pos : (0 : ℝ) < (C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0 < C_max) hS1) hM1
    have hsq_d : (Nat.sqrt d_x : ℝ) ≤ Real.sqrt (d_x + 1 : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by
        calc Nat.sqrt d_x ^ 2 ≤ d_x := by simpa [sq] using Nat.sqrt_le d_x
          _ ≤ d_x + 1 := Nat.le_succ d_x))
    have hinv1 : 1 / Real.sqrt (d_x + 1 : ℝ) ≤ 1 / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ)) := by
      have h2 := (show (2 * C_max * S_log * M_gap : ℝ) ≤ (Nat.sqrt d_x : ℝ) by
        exact_mod_cast hMgap_dx).trans hsq_d
      exact div_le_div_of_nonneg_left (by norm_num) hden_pos (by linarith)
    have hinv2 : (L₂ : ℝ) / (D_y : ℝ) ≤ (L₂ : ℝ) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos (by exact_mod_cast hMgap_Dy)
    have hC1_le : ((C_max + 1 : ℕ) : ℝ) ≤ 2 * (C_max : ℝ) := by exact_mod_cast (by omega : C_max + 1 ≤ 2 * C_max)
    have hL1_r : (1 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast hL_pos
    have hcancel : (T : ℝ) * (2 * (C_max : ℝ)) *
          ((1 + (L₂ : ℝ)) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ))) ≤
        4 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by
      rw [show (T : ℝ) = (C_max : ℝ) * (M_gap : ℝ) by dsimp [T]; push_cast; ring]
      have hC_ne : (C_max : ℝ) ≠ 0 := by exact_mod_cast (by omega : C_max ≠ 0)
      have hM_ne : (M_gap : ℝ) ≠ 0 := by exact_mod_cast (by omega : M_gap ≠ 0)
      have hS_ne : (S_log : ℝ) ≠ 0 := by exact_mod_cast (by omega : S_log ≠ 0)
      rw [show (C_max : ℝ) * (M_gap : ℝ) * (2 * (C_max : ℝ)) *
            ((1 + (L₂ : ℝ)) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ))) =
          2 * (1 + (L₂ : ℝ)) * (C_max : ℝ) / (S_log : ℝ) by field_simp [hC_ne, hM_ne, hS_ne]]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h1L : 1 + (L₂ : ℝ) ≤ 2 * (L₂ : ℝ) := by linarith
      calc 2 * (1 + (L₂ : ℝ)) * (C_max : ℝ)
          ≤ 2 * (2 * (L₂ : ℝ)) * (C_max : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1L (by norm_num)) (Nat.cast_nonneg _)
        _ = 4 * ((L₂ : ℝ) * (C_max : ℝ)) := by ring
    have hcomb : ((T * (C_max + 1) : ℕ) : ℝ) *
          (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ)) ≤
        (T : ℝ) * (2 * (C_max : ℝ)) *
          ((1 + (L₂ : ℝ)) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ))) :=
      mul_le_mul (by push_cast at hC1_le ⊢; exact mul_le_mul_of_nonneg_left hC1_le (Nat.cast_nonneg _))
        (by rw [add_div]; exact add_le_add hinv1 hinv2)
        (add_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
    calc c1_710C * ((T * (C_max + 1) : ℕ) : ℝ) *
          (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ))
        = c1_710C * (((T * (C_max + 1) : ℕ) : ℝ) *
            (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ))) := by ring
      _ ≤ c1_710C * (4 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) :=
          mul_le_mul_of_nonneg_left (hcomb.trans hcancel) c1_710C_pos.le
      _ = 4 * c1_710C * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by ring
  have hterm2 : c1_710C * (((d_x + 1) * T : ℕ) : ℝ) * Real.exp (-((L₂ : ℝ) ^ 2)) ≤
      c1_710C * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := by
    have h5dx := black_pointVal2C_five_lt_eight_k (by omega) (Nat.sub_le _ _) hc hξ hblk_x
    have h2ks : 2 * k_s < 2 ^ L₂ := by
      have h := Nat.mul_lt_mul_of_pos_left hk_lt_log (by decide : 0 < 2)
      rwa [← pow_succ', show Nat.log 2 k_s + 1 + 1 = L₂ by omega] at h
    have hdx_lt_2L2 : d_x + 1 ≤ 2 ^ L₂ := by
      have hd_eq : d_x = pointVal2C c N (N - (t_s + 2 * s_x)) l_x ξ := rfl
      rw [hd_eq]; omega
    have hT_le_2L2 : T ≤ 2 ^ L₂ := by
      rcases hM2 with rfl | hlt
      · have hC_le : 8 * L₂ ≤ 2 ^ L₂ := eight_mul_le_two_pow (by omega)
        dsimp [T]; rw [hC_eq]; omega
      · have hC_le : C_max ≤ 2 * C_max * S_log :=
          Nat.le_trans (Nat.le_mul_of_pos_left C_max (by decide : 0 < 2))
            (Nat.le_mul_of_pos_right (2 * C_max) hS1)
        have hT_dx : T ≤ d_x :=
          (Nat.mul_le_mul_right M_gap hC_le).trans (hMgap_dx.trans (Nat.sqrt_le_self d_x))
        omega
    have hprod_le : (d_x + 1) * T ≤ 2 ^ (2 * L₂) :=
      (Nat.mul_le_mul hdx_lt_2L2 hT_le_2L2).trans_eq (by rw [← pow_add, two_mul])
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hprod_le) c1_710C_pos.le) (Real.exp_pos _).le
  exact (hmono.trans h710).trans (add_le_add hterm1 hterm2)

theorem stage_pair_strip_bound_c {c : ℤ} (hc : c % 3 ≠ 0)
    {N t_s L₀ m_s k_s C_max S_log L₂ K_ep B : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s)
    (hL2 : max 1000 kc710C ≤ L₂) (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = L₂ ^ 14)
    (hKep_ge : 4 ≤ K_ep) (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hk_lt_log : k_s < 2 ^ (Nat.log 2 k_s + 1)) (hL2_log : L₂ = Nat.log 2 k_s + 2)
    (x y M_gap D_y : ℕ) :
    geomPairTupleExpect m_s
        (fun cs => if PairBadCondC c N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y cs then (1 : ℝ) else 0) ≤
      4 * c1_710C * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
        c1_710C * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := by
  let stop : List ℕ → Bool := isEpochStartAtC c N t_s L₀ ξ x
  let P : List ℕ → Prop := fun cs =>
    (∀ d ∈ cs, 2 ≤ d) ∧ PairBadCondC c N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y cs
  have hS1 : 1 ≤ S_log := by rw [hS_eq]; exact Nat.one_le_pow 14 L₂ (by omega)
  have hbound_nn : 0 ≤ 4 * c1_710C * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
      c1_710C * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := by
    have hc1 : 0 ≤ c1_710C := c1_710C_pos.le
    exact add_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc1) (by positivity)) (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg hc1 (by positivity)) (Real.exp_pos _).le)
  have hstop_le := geomPairTupleExpect_prefix_stopping_le m_s stop P
    (4 * c1_710C * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
      c1_710C * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)))
    hbound_nn
    fun pref hplen _ hst => by
      convert stage_pair_pref_strip_bound_c hc hξ hkt hms_eq hk_big hL2 hC_eq hS_eq
        hKep_ge hB_eq hk_lt_log hL2_log hplen hst
  have hcongr :
      geomPairTupleExpect m_s
          (fun cs => if PairBadCondC c N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y cs then (1 : ℝ) else 0) =
        geomPairTupleExpect m_s (fun cs => if P cs ∧ ∃ j ≤ m_s, stop (cs.take j) = true then 1 else 0) :=
    geomPairTupleExpect_congr_len m_s _ _ fun cs hlen h2 => by
      by_cases hbad : PairBadCondC c N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y cs
      · have hsp := epochStartStepC_spec (lt_trans hbad.1 hbad.2.1)
        have hj : ∃ j ≤ m_s, stop (cs.take j) = true := ⟨epochStartStepC c N t_s L₀ ξ cs x, by omega, hsp.2⟩
        rw [ite_eq_left hbad, ite_eq_left ⟨⟨h2, hbad⟩, hj⟩]
      · simp [P, hbad]
  rw [hcongr]; convert hstop_le

theorem geomPairTupleExpect_add_four_le_c {m : ℕ} (P₁ P₂ P₃ P₄ P : List ℕ → Prop)
    (himp : ∀ cs, cs.length = m → (∀ d ∈ cs, 2 ≤ d) → P cs → P₁ cs ∨ P₂ cs ∨ P₃ cs ∨ P₄ cs) :
    geomPairTupleExpect m (fun cs => if P cs then (1 : ℝ) else 0) ≤
      geomPairTupleExpect m (fun cs => if P₁ cs then (1 : ℝ) else 0) +
      geomPairTupleExpect m (fun cs => if P₂ cs then (1 : ℝ) else 0) +
      geomPairTupleExpect m (fun cs => if P₃ cs then (1 : ℝ) else 0) +
      geomPairTupleExpect m (fun cs => if P₄ cs then (1 : ℝ) else 0) := by
  have h01 : ∀ Q : List ℕ → Prop, ∀ cs, cs.length = m → (∀ d ∈ cs, 2 ≤ d) →
      (0 : ℝ) ≤ (if Q cs then 1 else 0) ∧ (if Q cs then (1 : ℝ) else 0) ≤ 1 := fun _ _ _ _ => by
    split_ifs <;> constructor <;> norm_num
  have hmono := geomPairTupleExpect_mono_of_bd m 4
    (fun cs => if P cs then (1 : ℝ) else 0)
    (fun cs => ((if P₁ cs then (1 : ℝ) else 0) + (if P₂ cs then 1 else 0)) +
      ((if P₃ cs then (1 : ℝ) else 0) + (if P₄ cs then 1 else 0)))
    (fun _ _ _ => by split_ifs <;> norm_num)
    (fun cs hlen h2 => by
      by_cases hp : P cs
      · rcases himp cs hlen h2 hp with h | h | h | h <;>
          simp only [hp, h, ↓reduceIte] <;> split_ifs <;> norm_num
      · simp only [hp, ↓reduceIte]; split_ifs <;> norm_num)
    (fun _ _ _ => by split_ifs <;> norm_num)
  have h12 := geomPairTupleExpect_add_of_bd m 1 _ _ (h01 P₁) (h01 P₂)
  have h34 := geomPairTupleExpect_add_of_bd m 1 _ _ (h01 P₃) (h01 P₄)
  have h1234 := geomPairTupleExpect_add_of_bd m 2
    (fun cs => (if P₁ cs then (1 : ℝ) else 0) + (if P₂ cs then 1 else 0))
    (fun cs => (if P₃ cs then (1 : ℝ) else 0) + (if P₄ cs then 1 else 0))
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
  linarith

/-- **Unconditional Odd-`c` Proposition 7.3:** single-stage white-count tail probability bound. -/
theorem stage_whiteCount_prob_bound_c {c : ℤ} (hc : c % 3 ≠ 0)
    {N t_s L₀ m_s k_s R_stage B_skip C_max S_log L₂ u_star K_ep B : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s)
    (hR1 : 1 ≤ R_stage) (hB1 : 1 ≤ B_skip)
    (hL2_eq : L₂ = Nat.log 2 k_s + 2) (hL2_big : max 1000 kc710C ≤ L₂)
    (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = L₂ ^ 14)
    (hKep_eq : K_ep = 4 + 4 * R_stage + B_skip)
    (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hu_gt : 32 * K_ep < u_star ^ 2)
    (hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200)
    (hdev_thresh : (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100) :
    geomPairTupleExpect m_s
        (fun cs => if whiteCountC c N t_s L₀ ξ cs < R_stage then (1 : ℝ) else 0) ≤
      (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) +
        2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) +
        (1 / 2 : ℝ) ^ B_skip +
        (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
          (4 * c1_710C * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
            c1_710C * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) := by
  have hk_lt_log : k_s < 2 ^ (Nat.log 2 k_s + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k_s
  have hkt_N : t_s + 2 * m_s + 15 ≤ N := by omega
  have hC1 : 1 ≤ C_max := by omega
  have hS1 : 1 ≤ S_log := by rw [hS_eq]; exact Nat.one_le_pow 14 L₂ (by omega)
  let Idx := (Finset.range K_ep ×ˢ Finset.range K_ep) ×ˢ (Finset.range L₂ ×ˢ Finset.range L₂)
  let P₁ : List ℕ → Prop := fun cs => ∃ d ∈ cs, C_max < d
  let P₂ : List ℕ → Prop := fun cs => ¬ SubintervalGood L₂ m_s cs
  let P₃ : List ℕ → Prop := fun cs =>
    whiteCountC c N t_s L₀ ξ cs < R_stage ∧ 2 + 2 * R_stage + B_skip ≤ triangleExitCountC c N t_s L₀ ξ cs
  let PairEv : (ℕ × ℕ) × (ℕ × ℕ) → List ℕ → Prop := fun idx cs =>
    PairBadCondC c N t_s L₀ m_s C_max S_log L₂ K_ep B ξ idx.1.1 idx.1.2 (2 ^ idx.2.1) (2 ^ idx.2.2) cs
  let P₄ : List ℕ → Prop := fun cs => ∃ idx ∈ Idx, PairEv idx cs
  have himp : ∀ cs, cs.length = m_s → (∀ d ∈ cs, 2 ≤ d) →
      whiteCountC c N t_s L₀ ξ cs < R_stage → P₁ cs ∨ P₂ cs ∨ P₃ cs ∨ P₄ cs := by
    intro cs hlen h2 hwc
    by_cases hsm : HasSmallJumps C_max cs
    swap
    · left; simp only [HasSmallJumps, not_forall, not_le] at hsm; rcases hsm with ⟨d, hd, hlt⟩; exact ⟨d, hd, hlt⟩
    by_cases hsg : SubintervalGood L₂ m_s cs
    swap
    · right; left; exact hsg
    by_cases htri : 2 + 2 * R_stage + B_skip ≤ triangleExitCountC c N t_s L₀ ξ cs
    · right; right; left; exact ⟨hwc, htri⟩
    right; right; right
    rcases stage_pigeonhole_good_pair_c hc hξ hlen h2 hkt hms_eq hk_big hC1 hS1
      hwc (Nat.lt_of_not_ge htri) hsm hsg K_ep B hKep_eq hB_eq hu_gt hm_thresh hdev_thresh with
      ⟨x, y, hxy, hy_ec, hec_K, hgood⟩
    set g := epochGapC c N t_s L₀ C_max ξ cs x y
    have hg_pos : 1 ≤ g := Nat.le_add_left 1 _
    have hg_ks : g ≤ k_s := by
      have hsy_sum : (cs.take (epochStartStepC c N t_s L₀ ξ cs y)).sum ≤ cs.sum := by
        conv_rhs => rw [← List.take_append_drop (epochStartStepC c N t_s L₀ ξ cs y) cs]
        rw [List.sum_append]; omega
      have hcs_sum : cs.sum ≤ 2 * k_s := by
        have hda := subinterval_dev_all hsm hsg (Nat.zero_le m_s) le_rfl
        simp only [List.drop_zero, Nat.sub_zero] at hda; rw [List.take_of_length_le hlen.le] at hda
        have h4m : (200 : ℝ) * (m_s : ℝ) ≤ 99 * (k_s : ℝ) := by exact_mod_cast (by omega : 200 * m_s ≤ 99 * k_s)
        have hsum_r : (cs.sum : ℝ) ≤ ((2 * k_s : ℕ) : ℝ) := by
          have hda_r : (cs.sum : ℝ) - 4 * (m_s : ℝ) ≤ (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) :=
            (abs_le.mp hda).2
          have h2k : ((2 * k_s : ℕ) : ℝ) = 2 * (k_s : ℝ) := by push_cast; rfl
          rw [h2k]; linarith [hda_r, hdev_thresh, h4m,
            show (20000 : ℝ) ≤ k_s by exact_mod_cast hk_big]
        exact_mod_cast hsum_r
      set num := L₀ + 2 + (cs.take (epochStartStepC c N t_s L₀ ξ cs y)).sum -
        epochWallC c N t_s L₀ ξ cs x
      have hnum_le : num ≤ 2 * k_s := (show num ≤ (cs.take (epochStartStepC c N t_s L₀ ξ cs y)).sum by
        dsimp [num, epochWallC]; omega).trans (hsy_sum.trans hcs_sum)
      have hnum_lt : num < k_s * C_max := by nlinarith
      have hdiv_lt : num / C_max < k_s := (Nat.div_lt_iff_lt_mul (by omega : 0 < C_max)).mpr hnum_lt
      change num / C_max + 1 ≤ k_s; omega
    set b_g := Nat.log 2 g
    have hb_g_le : b_g ≤ Nat.log 2 k_s := Nat.log_mono_right hg_ks
    set a_gap := if g ≤ 2 ^ b_g then b_g else b_g + 1
    have ha_gap_lt : a_gap < L₂ := by dsimp [a_gap]; split_ifs <;> omega
    have hg_le_M : g ≤ 2 ^ a_gap := by
      dsimp [a_gap]; split_ifs with hle <;> [exact hle; exact (Nat.lt_pow_succ_log_self (by decide) g).le]
    have hM_lt : 2 ^ a_gap = 1 ∨ 2 ^ a_gap < 2 * g := by
      have hpow_le : 2 ^ b_g ≤ g := Nat.pow_log_le_self 2 (by omega)
      dsimp [a_gap]; split_ifs with hle
      · rw [le_antisymm hpow_le hle]; by_cases hg1 : g = 1 <;> [exact Or.inl hg1; exact Or.inr (by omega)]
      · rw [pow_succ']; exact Or.inr (by omega)
    set sy := epochStartStepC c N t_s L₀ ξ cs y
    have hsy_lt : sy < m_s := by rw [← hlen]; exact (epochStartStepC_spec hy_ec).1
    have hblk_y : isBlackC c N (N - (t_s + 2 * sy)) (L₀ + 2 + (cs.take sy).sum) ξ := by
      have hst := (epochStartStepC_spec hy_ec).2; unfold isEpochStartAtC at hst
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
      have hb := hst.1.2
      rw [runEpochTrkC_steps, runEpochTrkC_curL, List.length_take_of_le (epochStartStepC_spec hy_ec).1.le] at hb
      exact hb
    have h5wy := black_pointVal2C_five_lt_eight_k (by omega) (Nat.sub_le _ _) hc hξ hblk_y
    have hwy_lt_2L2 : epochWidthC c N t_s L₀ ξ cs y < 2 ^ L₂ := by
      have hwy_eq : epochWidthC c N t_s L₀ ξ cs y =
          pointVal2C c N (N - (t_s + 2 * sy)) (L₀ + 2 + (cs.take sy).sum) ξ := rfl
      have hwy_2k : epochWidthC c N t_s L₀ ξ cs y < 2 * k_s := by rw [hwy_eq]; omega
      calc epochWidthC c N t_s L₀ ξ cs y < 2 * k_s := hwy_2k
        _ < 2 * 2 ^ (Nat.log 2 k_s + 1) := by omega
        _ = 2 ^ L₂ := by rw [← pow_succ', show Nat.log 2 k_s + 1 + 1 = L₂ by omega]
    have hwy_pos : 1 ≤ epochWidthC c N t_s L₀ ξ cs y :=
      le_trans (Nat.mul_pos (Nat.mul_pos (by omega) hS1) hg_pos) hgood.2.2.2
    set a_y := Nat.log 2 (epochWidthC c N t_s L₀ ξ cs y)
    have ha_y_lt : a_y < L₂ := by
      by_contra hnot
      have h1 : 2 ^ L₂ ≤ 2 ^ a_y := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : L₂ ≤ a_y)
      have h2 : 2 ^ a_y ≤ epochWidthC c N t_s L₀ ξ cs y :=
        Nat.pow_log_le_self 2 (by omega : epochWidthC c N t_s L₀ ξ cs y ≠ 0)
      omega
    exact ⟨((x, y), (a_gap, a_y)),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (lt_of_lt_of_le (lt_trans hxy hy_ec) hec_K),
         Finset.mem_range.mpr (lt_of_lt_of_le hy_ec hec_K)⟩,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha_gap_lt, Finset.mem_range.mpr ha_y_lt⟩⟩,
      hxy, hy_ec, hec_K, hsm, hsg, hgood, Nat.one_le_pow a_gap 2 (by decide), hg_le_M, hM_lt,
      Nat.pow_log_le_self 2 (by omega),
      by have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (epochWidthC c N t_s L₀ ξ cs y)
         rwa [pow_succ'] at h⟩
  have hsum4 := geomPairTupleExpect_add_four_le_c P₁ P₂ P₃ P₄
    (fun cs => whiteCountC c N t_s L₀ ξ cs < R_stage) himp
  have hb1 := geomPairTupleExpect_exists_jump_gt_le m_s C_max
  have hb2 : geomPairTupleExpect m_s (fun cs => if P₂ cs then (1 : ℝ) else 0) ≤
      2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by
    have hc2 : geomPairTupleExpect m_s (fun cs => if P₂ cs then (1 : ℝ) else 0) =
        geomPairTupleExpect m_s (fun cs => if SubintervalGood L₂ m_s cs then (0 : ℝ) else 1) :=
      geomPairTupleExpect_congr_len m_s _ _ fun cs _ _ => by by_cases h : SubintervalGood L₂ m_s cs <;> simp [P₂, h]
    rw [hc2]; exact geomPairTupleExpect_subinterval_bad_le_c m_s L₂ (by omega)
  have hb3 := tao_lemma_7_9_many_triangles_white_c hc N t_s L₀ m_s R_stage (2 + 2 * R_stage + B_skip)
    B_skip hkt_N le_rfl hξ
  have hb4 : geomPairTupleExpect m_s (fun cs => if P₄ cs then (1 : ℝ) else 0) ≤
      (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
        (4 * c1_710C * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
          c1_710C * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) := by
    have hmono_u := geomPairTupleExpect_mono_of_bd m_s (Idx.card + 1 : ℝ)
      (fun cs => if P₄ cs then (1 : ℝ) else 0)
      (fun cs => ∑ idx ∈ Idx, if PairEv idx cs then (1 : ℝ) else 0)
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun cs _ _ => by
        by_cases hp : P₄ cs
        · obtain ⟨idx, hmem, hev⟩ := hp
          rw [ite_eq_left ⟨idx, hmem, hev⟩]
          exact (by simp [hev] : (1 : ℝ) ≤ if PairEv idx cs then 1 else 0).trans
            (Finset.single_le_sum (f := fun i => if PairEv i cs then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hmem)
        · rw [ite_eq_right hp]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      (fun _ _ _ => le_trans (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> norm_num)
        (by simp only [nsmul_eq_mul, mul_one]; linarith))
    have hu := hmono_u.trans (geomPairTupleExpect_finset_sum_le Idx m_s
      (fun idx cs => if PairEv idx cs then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num))
    have hsum_le := (Finset.sum_le_sum fun idx (_ : idx ∈ Idx) =>
      stage_pair_strip_bound_c (L₀ := L₀) hc hξ hkt hms_eq hk_big hL2_big hC_eq hS_eq (by omega) hB_eq
        hk_lt_log hL2_eq idx.1.1 idx.1.2 (2 ^ idx.2.1) (2 ^ idx.2.2)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
    have hcard : (Idx.card : ℝ) = (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 := by
      dsimp [Idx]; simp only [Finset.card_product, Finset.card_range]; push_cast; ring
    exact hu.trans (hcard ▸ hsum_le)
  have hlhs : geomPairTupleExpect m_s (fun cs => if whiteCountC c N t_s L₀ ξ cs < R_stage then (1 : ℝ) else 0) =
      geomPairTupleExpect m_s (fun cs => @ite ℝ (whiteCountC c N t_s L₀ ξ cs < R_stage) (Classical.propDecidable _) 1 0) :=
    geomPairTupleExpect_congr_len m_s _ _ fun _ _ _ => by split_ifs <;> rfl
  rw [hlhs]
  exact hsum4.trans (add_le_add (add_le_add (add_le_add (by convert hb1) (by convert hb2)) (by convert hb3)) (by convert hb4))

/-- **Unconditional Single-Stage Tail Bound (`hstage` discharged for all `c % 3 ≠ 0`).** -/
theorem stage_whiteCount_le_inv_two_pow_c {c : ℤ} (hc : c % 3 ≠ 0)
    {N t_s L₀ m_s k_s R_stage P_exp : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hR1 : 1 ≤ R_stage)
    (ht_req : max (100 + kc710C) (2 ^ (P_exp + 24 + Nat.ceil c1_710C) + 4 * R_stage + 40) ≤
      Nat.sqrt (Nat.sqrt (Nat.log 2 k_s + 2))) :
    geomPairTupleExpect m_s
        (fun cs => if whiteCountC c N t_s L₀ ξ cs < R_stage then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ (P_exp + 1) := by
  let L₂ : ℕ := Nat.log 2 k_s + 2
  let t : ℕ := Nat.sqrt (Nat.sqrt L₂)
  let B_skip : ℕ := Nat.sqrt L₂
  let C_max : ℕ := 8 * L₂
  let S_log : ℕ := L₂ ^ 14
  let K_ep : ℕ := 4 + 4 * R_stage + B_skip
  let B : ℕ := 16 * K_ep * C_max * S_log
  let u_star : ℕ := 13 * t
  have ht100 : 100 + kc710C ≤ t := le_trans (le_max_left _ _) ht_req
  have htP : 2 ^ (P_exp + 24 + Nat.ceil c1_710C) + 4 * R_stage + 40 ≤ t := le_trans (le_max_right _ _) ht_req
  have ht2_le : t ^ 2 ≤ B_skip := by simpa [t, B_skip, sq] using Nat.sqrt_le (Nat.sqrt L₂)
  have hBskip_le : B_skip ^ 2 ≤ L₂ := by simpa [B_skip, sq] using Nat.sqrt_le L₂
  have ht4_le : t ^ 4 ≤ L₂ := by calc t ^ 4 = (t ^ 2) ^ 2 := by ring
    _ ≤ B_skip ^ 2 := Nat.pow_le_pow_left ht2_le 2
    _ ≤ L₂ := hBskip_le
  have hL2_100 : 100000000 ≤ L₂ := by have : 100 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
  have hL2_kc : max 1000 kc710C ≤ L₂ := by
    have : t ≤ L₂ := le_trans (Nat.le_self_pow (by decide) t) ht4_le; omega
  have hk_ne : k_s ≠ 0 := by intro hk0; subst hk0; simp [L₂] at hL2_100
  have h2pow_k : 2 ^ (L₂ - 2) ≤ k_s := Nat.pow_log_le_self 2 hk_ne
  have hpow8_k : L₂ ^ 8 ≤ k_s := le_trans (pow_eight_le_two_pow (by omega)) h2pow_k
  have hk_big : 20000 ≤ k_s := by have : 100 ^ 8 ≤ L₂ ^ 8 := Nat.pow_le_pow_left (by omega) 8; omega
  have hL2_hi : L₂ ≤ 16 * t ^ 4 := by
    have hlt1 : B_skip < (t + 1) ^ 2 := by simpa [t, B_skip, sq] using Nat.lt_succ_sqrt (Nat.sqrt L₂)
    have hlt2 : L₂ < (B_skip + 1) ^ 2 := by simpa [B_skip, sq] using Nat.lt_succ_sqrt L₂
    have hbt : B_skip + 1 ≤ (2 * t) ^ 2 := le_trans hlt1 (Nat.pow_le_pow_left (by omega) 2)
    have hL : L₂ ≤ ((2 * t) ^ 2) ^ 2 := le_trans hlt2.le (Nat.pow_le_pow_left hbt 2)
    linarith [show ((2 * t) ^ 2) ^ 2 = 16 * t ^ 4 by ring]
  have hL2_t8 : L₂ ≤ t ^ 8 :=
    calc L₂ ≤ 16 * t ^ 4 := hL2_hi
      _ ≤ t ^ 4 * t ^ 4 := Nat.mul_le_mul_right _ (by have : 2 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega)
      _ = t ^ 8 := by ring
  have hBskip_4t2 : B_skip ≤ 4 * t ^ 2 := by
    have hlt1 : B_skip < (t + 1) ^ 2 := by simpa [t, B_skip, sq] using Nat.lt_succ_sqrt (Nat.sqrt L₂)
    have hsq : (t + 1) ^ 2 ≤ (2 * t) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    linarith [show (2 * t) ^ 2 = 4 * t ^ 2 by ring]
  have hKep_5t2 : K_ep ≤ 5 * t ^ 2 := by
    have hpow24 : 4 ≤ 2 ^ (P_exp + 24 + Nat.ceil c1_710C) :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    have : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
    change 4 + 4 * R_stage + B_skip ≤ 5 * t ^ 2; omega
  have hu_gt : 32 * K_ep < u_star ^ 2 := by
    have : u_star ^ 2 = 169 * t ^ 2 := by dsimp [u_star]; ring
    nlinarith
  have hKep_L2 : K_ep ≤ L₂ := by nlinarith
  have hB_le : B ≤ t ^ 136 := by
    have hB1 : B ≤ 128 * L₂ ^ 16 := by
      dsimp [B, C_max, S_log]
      calc 16 * K_ep * (8 * L₂) * L₂ ^ 14 = 128 * K_ep * L₂ ^ 15 := by ring
        _ ≤ 128 * L₂ * L₂ ^ 15 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 128 hKep_L2)
        _ = 128 * L₂ ^ 16 := by ring
    have hB2 : 128 * L₂ ^ 16 ≤ L₂ ^ 17 :=
      calc 128 * L₂ ^ 16 ≤ L₂ * L₂ ^ 16 := Nat.mul_le_mul_right _ (by omega)
        _ = L₂ ^ 17 := by ring
    exact (hB1.trans hB2).trans (by calc L₂ ^ 17 ≤ (t ^ 8) ^ 17 := Nat.pow_le_pow_left hL2_t8 17
      _ = t ^ 136 := by ring)
  have hB1 : 1 ≤ B :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
      (Nat.one_le_pow 14 L₂ (by omega))
  have hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200 := by
    have htree : treeThresh B u_star ^ 2 ≤ t ^ (3808 * t) := by
      dsimp [treeThresh, u_star]
      calc (B ^ (13 * t + 1)) ^ 2 ≤ (B ^ (14 * t)) ^ 2 :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_right hB1 (by omega)) 2
        _ = B ^ (28 * t) := by ring
        _ ≤ (t ^ 136) ^ (28 * t) := Nat.pow_le_pow_left hB_le (28 * t)
        _ = t ^ (3808 * t) := by ring
    have hKep_t3 : K_ep ≤ t ^ 3 :=
      hKep_5t2.trans (by calc 5 * t ^ 2 ≤ t * t ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = t ^ 3 := by ring)
    have hprod_le : K_ep * (treeThresh B u_star ^ 2 + 1) ≤ t ^ (3816 * t) := by
      have h1 : 1 ≤ t ^ (3808 * t) := Nat.one_le_pow _ t (by omega)
      calc K_ep * (treeThresh B u_star ^ 2 + 1)
          ≤ t ^ 3 * (t * t ^ (3808 * t)) :=
            Nat.mul_le_mul hKep_t3 (by nlinarith)
        _ = t ^ (3808 * t + 4) := by ring
        _ ≤ t ^ (3816 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_2 : t ^ (3816 * t) ≤ 2 ^ (3816 * t ^ 2) :=
      calc t ^ (3816 * t) ≤ (2 ^ t) ^ (3816 * t) :=
            Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le (3816 * t)
        _ = 2 ^ (3816 * t ^ 2) := by ring
    have h2pow_mul : 2 ^ 20 * 2 ^ (3816 * t ^ 2) ≤ k_s := by
      rw [← pow_add, show 20 + 3816 * t ^ 2 = 3816 * t ^ 2 + 20 by omega]
      have hle_L2 : 3816 * t ^ 2 + 20 ≤ L₂ - 2 := by
        have ht2_ge : 10000 ≤ t ^ 2 := by
          calc 10000 = 100 ^ 2 := by decide
            _ ≤ t ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hmul : 10000 * t ^ 2 ≤ t ^ 4 := by
          calc 10000 * t ^ 2 ≤ t ^ 2 * t ^ 2 := Nat.mul_le_mul_right _ ht2_ge
            _ = t ^ 4 := by ring
        omega
      exact (Nat.pow_le_pow_right (by decide) hle_L2).trans h2pow_k
    have hmul_k := (Nat.mul_le_mul_left (2 ^ 20) (hprod_le.trans hpow_2)).trans h2pow_mul
    omega
  have hdev_thresh :
      (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100 := by
    have hsq_nat : 200 * (Nat.sqrt m_s * L₂) ≤ k_s := by
      have hms_sq : (Nat.sqrt m_s) ^ 2 ≤ k_s := le_trans (by simpa [sq] using Nat.sqrt_le m_s) (by omega)
      have h4L2 : 40000 * L₂ ^ 2 ≤ k_s :=
        (calc 40000 * L₂ ^ 2 ≤ L₂ ^ 6 * L₂ ^ 2 := Nat.mul_le_mul_right _
                (by have : 100 ^ 6 ≤ L₂ ^ 6 := Nat.pow_le_pow_left (by omega) 6; omega)
          _ = L₂ ^ 8 := by ring).trans hpow8_k
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        (calc (200 * (Nat.sqrt m_s * L₂)) ^ 2 = (Nat.sqrt m_s) ^ 2 * (40000 * L₂ ^ 2) := by ring
          _ ≤ k_s * k_s := Nat.mul_le_mul hms_sq h4L2
          _ = k_s ^ 2 := by ring)
    have hc_nat : 200 * ((C_max + 4) * L₂ ^ 3) ≤ k_s :=
      (calc 200 * ((C_max + 4) * L₂ ^ 3) ≤ 200 * ((12 * L₂) * L₂ ^ 3) :=
              Nat.mul_le_mul_left 200 (Nat.mul_le_mul_right _ (by dsimp [C_max]; omega))
        _ = 2400 * L₂ ^ 4 := by ring
        _ ≤ L₂ ^ 4 * L₂ ^ 4 := Nat.mul_le_mul_right _
              (by have : 100 ^ 4 ≤ L₂ ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega)
        _ = L₂ ^ 8 := by ring).trans hpow8_k
    have hsq_r : (200 : ℝ) * ((Nat.sqrt m_s : ℝ) * (L₂ : ℝ)) ≤ (k_s : ℝ) := by exact_mod_cast hsq_nat
    have hc_r : (200 : ℝ) * ((C_max + 4 : ℝ) * (L₂ : ℝ) ^ 3) ≤ (k_s : ℝ) := by exact_mod_cast hc_nat
    linarith
  have hmain := stage_whiteCount_prob_bound_c hc (L₀ := L₀) hξ hkt hms_eq hk_big hR1
    (Nat.sqrt_pos.mpr (by omega)) rfl hL2_kc rfl rfl rfl rfl hu_gt hm_thresh hdev_thresh
  have hrhs := stage_prob_rhs_le_inv_two_pow c1_710C_pos (m_s := m_s) (k_s := k_s) (L₂ := L₂)
    (R_stage := R_stage) (B_skip := B_skip) (C_max := C_max) (S_log := S_log)
    (K_ep := K_ep) (P_exp := P_exp) (t := t)
    (by omega) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k_s) rfl hL2_100 rfl rfl hKep_L2
    (le_trans (Nat.le_self_pow (by decide) t) ht2_le) ht4_le htP
  exact hmain.trans hrhs

end
end PostTaoBridge.OddCSection7StageTailCore

/- APAF Bioinformatics | OddCSection7StageTailCore.lean | Approved | 2026-12-26 -/
