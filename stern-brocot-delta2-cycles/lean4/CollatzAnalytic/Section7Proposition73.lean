/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section7WhiteContraction
import CollatzAnalytic.Section7PairCombinators
import CollatzAnalytic.Section7RenewalStopEquivB
import CollatzAnalytic.Section7Lemma79Vertical
import CollatzAnalytic.Section7StripCovering
import CollatzAnalytic.Section7Lemma710LargeTriangles
import CollatzAnalytic.Section7EpochSetup
import CollatzAnalytic.Section7EpochPigeonhole

/-!
# `CollatzAnalytic.Section7Proposition73`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology CollatzLean
noncomputable section
open Classical

private theorem stage_pair_pref_strip_bound
    {N t_s L₀ m_s k_s C_max S_log L₂ K_ep B : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s)
    (hL2 : max 1000 kc710 ≤ L₂) (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = L₂ ^ 14)
    (hKep_ge : 4 ≤ K_ep) (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hk_lt_log : k_s < 2 ^ (Nat.log 2 k_s + 1)) (hL2_log : L₂ = Nat.log 2 k_s + 2)
    {x y M_gap D_y : ℕ} {pref : List ℕ} (hpref_len : pref.length ≤ m_s)
    (hstop : isEpochStartAt N t_s L₀ ξ x pref = true) :
    geomPairTupleExpect (m_s - pref.length)
        (fun rem =>
          if (∀ c ∈ pref ++ rem, 2 ≤ c) ∧
              PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y (pref ++ rem)
          then (1 : ℝ) else 0) ≤
      4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
        c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := by
  let Q_rem : List ℕ → Prop := fun rem =>
    (∀ c ∈ pref ++ rem, 2 ≤ c) ∧
      PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y (pref ++ rem)
  have hS1 : 1 ≤ S_log := by rw [hS_eq]; exact Nat.one_le_pow 14 L₂ (by omega)
  have hC2 : 2 ≤ C_max := by omega
  have hrhs_nn : 0 ≤ 4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
      c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := by
    have := c1_710_pos; positivity
  by_cases hex : ∃ rem : List ℕ, rem.length = m_s - pref.length ∧ (∀ c ∈ rem, 2 ≤ c) ∧ Q_rem rem
  swap
  · have hzero : geomPairTupleExpect (m_s - pref.length) (fun rem => if Q_rem rem then (1 : ℝ) else 0) = 0 := by
      refine (geomPairTupleExpect_congr_len (m_s - pref.length) _ _ fun rem hrl hr2 => ?_).trans
        (geomPairTupleExpect_const _ 0)
      have hn : ¬ Q_rem rem := fun hq => hex ⟨rem, hrl, hr2, hq⟩
      simp only [hn, ↓reduceIte]
    linarith
  rcases hex with ⟨rem₀, hrem0_len, _, ⟨_, hbad0⟩⟩
  rcases hbad0 with ⟨hxy, hy_ec0, _, _, _, hgood0, hM1, hgap0, hM2, hDy_lo0, hDy_hi0⟩
  set cs₀ := pref ++ rem₀
  have hcs0_len : cs₀.length = m_s := by simp [cs₀, hrem0_len, hpref_len]
  have hkt_N : t_s + 2 * m_s + 15 ≤ N := by omega
  have htm0 : t_s + 2 * cs₀.length + 15 ≤ N := by rw [hcs0_len]; exact hkt_N
  set s_x := pref.length
  have hx_lt_cs0 : epochStartStep N t_s L₀ ξ cs₀ x < cs₀.length :=
    (epochStartStep_spec (lt_trans hxy hy_ec0)).1
  have hrem0_ne : rem₀ ≠ [] := by
    intro hnil
    have hcs0_sx : cs₀.length = s_x := by simp [cs₀, hnil, s_x]
    have htake : cs₀.take s_x = cs₀ := by simp [cs₀, hnil, s_x]
    rcases lt_or_eq_of_le (show epochStartStep N t_s L₀ ξ cs₀ x ≤ s_x by omega) with hlt | heq
    · have htake_s : cs₀.take s_x =
          cs₀.take (epochStartStep N t_s L₀ ξ cs₀ x) ++ (cs₀.take s_x).drop (epochStartStep N t_s L₀ ξ cs₀ x) := by
        have h := (List.take_append_drop (epochStartStep N t_s L₀ ξ cs₀ x) (cs₀.take s_x)).symm
        rwa [List.take_take, Nat.min_eq_left hlt.le] at h
      have hne : (cs₀.take s_x).drop (epochStartStep N t_s L₀ ξ cs₀ x) ≠ [] := by
        intro he; have hl := congrArg List.length he
        simp [List.length_drop, List.length_take] at hl; omega
      have hf := isEpochStartAt_unique N t_s L₀ ξ x _ _ (epochStartStep_spec (lt_trans hxy hy_ec0)).2 hne
      rw [← htake_s, htake] at hf
      have hst' : isEpochStartAt N t_s L₀ ξ x cs₀ = true := by simpa [cs₀, hnil] using hstop
      rw [hst'] at hf; cases hf
    · omega
  have hsx_eq0 : epochStartStep N t_s L₀ ξ cs₀ x = s_x :=
    epochStartStep_append_eq x pref rem₀ (lt_trans hxy hy_ec0) hrem0_ne hstop
  set k_x := N - (t_s + 2 * s_x)
  set l_x := L₀ + 2 + pref.sum
  have hst_x : isEpochStartAt N t_s L₀ ξ x pref = true := hstop
  have hblk_x : isBlack N k_x l_x ξ := by
    unfold isEpochStartAt at hst_x
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_x
    have hb := hst_x.1.2
    rw [runEpochTrk_steps, runEpochTrk_curL] at hb
    exact hb
  set d_x := pointVal2 N k_x l_x ξ
  have hdx_eq0 : epochWidth N t_s L₀ ξ cs₀ x = d_x := by
    dsimp [epochWidth]
    have htk : cs₀.take s_x = pref := by simp [cs₀, s_x]
    rw [hsx_eq0, htk]
  have hB2_dx : B ^ 2 ≤ d_x := by rw [← hdx_eq0]; exact hgood0.2.1
  have hB_le_sq_dx : B ≤ Nat.sqrt d_x := Nat.le_sqrt.mpr (by simpa [sq] using hB2_dx)
  have hMgap_dx : 2 * C_max * S_log * M_gap ≤ Nat.sqrt d_x := by
    rw [← hdx_eq0]
    have h4le : 4 * C_max * S_log * epochGap N t_s L₀ C_max ξ cs₀ x y ≤
        Nat.sqrt (epochWidth N t_s L₀ ξ cs₀ x) := hgood0.2.2.1
    rcases hM2 with rfl | hlt
    · have h1 : 1 ≤ epochGap N t_s L₀ C_max ξ cs₀ x y := Nat.le_add_left 1 _
      calc 2 * C_max * S_log * 1 ≤ 4 * C_max * S_log * 1 :=
            Nat.mul_le_mul_right 1 (Nat.mul_le_mul_right S_log (by omega : 2 * C_max ≤ 4 * C_max))
        _ ≤ 4 * C_max * S_log * epochGap N t_s L₀ C_max ξ cs₀ x y := Nat.mul_le_mul_left _ h1
        _ ≤ Nat.sqrt (epochWidth N t_s L₀ ξ cs₀ x) := h4le
    · calc 2 * C_max * S_log * M_gap ≤ 2 * C_max * S_log * (2 * epochGap N t_s L₀ C_max ξ cs₀ x y) :=
            Nat.mul_le_mul_left _ hlt.le
        _ = 4 * C_max * S_log * epochGap N t_s L₀ C_max ξ cs₀ x y := by ring
        _ ≤ Nat.sqrt (epochWidth N t_s L₀ ξ cs₀ x) := h4le
  have hMgap_Dy : C_max * S_log * M_gap ≤ D_y := by
    have h4le : 4 * C_max * S_log * epochGap N t_s L₀ C_max ξ cs₀ x y ≤ epochWidth N t_s L₀ ξ cs₀ y :=
      hgood0.2.2.2
    rcases hM2 with rfl | hlt
    · have h1 : 1 ≤ epochGap N t_s L₀ C_max ξ cs₀ x y := Nat.le_add_left 1 _
      have h2w : 4 * (C_max * S_log * 1) < 2 * D_y := by
        calc 4 * (C_max * S_log * 1) = 4 * C_max * S_log * 1 := by ring
          _ ≤ 4 * C_max * S_log * epochGap N t_s L₀ C_max ξ cs₀ x y := Nat.mul_le_mul_left _ h1
          _ ≤ epochWidth N t_s L₀ ξ cs₀ y := h4le
          _ < 2 * D_y := hDy_hi0
      omega
    · have h2w : 2 * (C_max * S_log * M_gap) < 2 * D_y := by
        calc 2 * (C_max * S_log * M_gap) ≤ 4 * C_max * S_log * epochGap N t_s L₀ C_max ξ cs₀ x y := by
              nlinarith [hlt.le]
          _ ≤ epochWidth N t_s L₀ ξ cs₀ y := h4le
          _ < 2 * D_y := hDy_hi0
      omega
  set T : ℕ := C_max * M_gap
  have hT1 : 1 ≤ T := Nat.mul_pos (by omega) hM1
  have hS2 : 2 ≤ S_log := by
    rw [hS_eq]; exact le_trans (by omega : 2 ≤ L₂) (Nat.le_self_pow (by decide : 14 ≠ 0) L₂)
  have h2T : 2 * T ≤ D_y := by
    calc 2 * T = M_gap * (C_max * 2) := by dsimp [T]; ring
      _ ≤ M_gap * (C_max * S_log) := Nat.mul_le_mul_left M_gap (Nat.mul_le_mul_left C_max hS2)
      _ = C_max * S_log * M_gap := by ring
      _ ≤ D_y := hMgap_Dy
  have h8T : 8 ≤ T := le_trans (by omega : 8 ≤ C_max) (Nat.le_mul_of_pos_right C_max hM1)
  have h8D : 8 ≤ D_y := le_trans (by omega : 8 ≤ 2 * T) h2T
  have hL_pos : 1 ≤ L₂ := by omega
  have hsq_dx_ge : 8 * kc710 * L₂ + 1 ≤ Nat.sqrt d_x := by
    have hkc : kc710 ≤ L₂ := by omega
    have hB_ge : 512 * L₂ ^ 15 ≤ B := by
      rw [hB_eq, hC_eq, hS_eq]
      have h64 : 64 ≤ 16 * K_ep := by omega
      calc 512 * L₂ ^ 15 = 64 * (8 * L₂ * L₂ ^ 14) := by ring
        _ ≤ (16 * K_ep) * (8 * L₂ * L₂ ^ 14) := Nat.mul_le_mul_right _ h64
        _ = 16 * K_ep * (8 * L₂) * L₂ ^ 14 := by ring
    have h1 : 8 * kc710 * L₂ + 1 ≤ 8 * L₂ ^ 2 + 1 := by
      have hmul : kc710 * L₂ ≤ L₂ * L₂ := Nat.mul_le_mul_right L₂ hkc
      calc 8 * kc710 * L₂ + 1 = 8 * (kc710 * L₂) + 1 := by ring
        _ ≤ 8 * (L₂ * L₂) + 1 := by omega
        _ = 8 * L₂ ^ 2 + 1 := by ring
    have hL2_pow : 8 * L₂ ^ 2 + 1 ≤ 512 * L₂ ^ 15 := by
      have h2_15 : L₂ ^ 2 ≤ L₂ ^ 15 := Nat.pow_le_pow_right hL_pos (by omega : 2 ≤ 15)
      have h1_15 : 1 ≤ L₂ ^ 15 := Nat.one_le_pow 15 L₂ hL_pos
      calc 8 * L₂ ^ 2 + 1 ≤ 8 * L₂ ^ 15 + L₂ ^ 15 :=
            Nat.add_le_add (Nat.mul_le_mul_left 8 h2_15) h1_15
        _ = 9 * L₂ ^ 15 := by ring
        _ ≤ 512 * L₂ ^ 15 := Nat.mul_le_mul_right _ (by decide)
    exact le_trans h1 (le_trans hL2_pow (le_trans hB_ge hB_le_sq_dx))
  have hdx_big : 4 * (kc710 * L₂ * (Nat.sqrt (d_x + 1) + 1)) + 4 * T ≤ d_x := by
    have hsq1 : Nat.sqrt (d_x + 1) ≤ Nat.sqrt d_x + 1 := by
      by_contra hnot
      have hge : Nat.sqrt d_x + 2 ≤ Nat.sqrt (d_x + 1) := by omega
      have hsq : (Nat.sqrt d_x + 2) ^ 2 ≤ Nat.sqrt (d_x + 1) ^ 2 := Nat.pow_le_pow_left hge 2
      have h1 : Nat.sqrt (d_x + 1) ^ 2 ≤ d_x + 1 := by simpa [sq] using Nat.sqrt_le (d_x + 1)
      have h2 : d_x < (Nat.sqrt d_x + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt d_x
      have hex : (Nat.sqrt d_x + 1) ^ 2 + 2 * Nat.sqrt d_x + 3 = (Nat.sqrt d_x + 2) ^ 2 := by ring
      omega
    have hdx_pos : 2 ≤ Nat.sqrt d_x := by
      have h16 : 2 ≤ 16 * K_ep * C_max * S_log := by
        rw [mul_assoc (16 * K_ep) C_max S_log]
        exact le_trans (by omega : 2 ≤ 16 * K_ep)
          (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega : 0 < C_max) hS1))
      exact le_trans (hB_eq ▸ h16) hB_le_sq_dx
    have hsq2 : Nat.sqrt (d_x + 1) + 1 ≤ 2 * Nat.sqrt d_x := by omega
    have hterm1 : 4 * (kc710 * L₂ * (Nat.sqrt (d_x + 1) + 1)) ≤ 8 * kc710 * L₂ * Nat.sqrt d_x := by
      have := Nat.mul_le_mul_left (4 * (kc710 * L₂)) hsq2
      linarith
    have hterm2 : 4 * T ≤ Nat.sqrt d_x := by
      calc 4 * T = 4 * C_max * M_gap := by dsimp [T]; ring
        _ ≤ (2 * C_max * S_log) * M_gap :=
            Nat.mul_le_mul_right M_gap
              (by calc 4 * C_max = 2 * C_max * 2 := by ring
                    _ ≤ 2 * C_max * S_log := Nat.mul_le_mul_left _ hS2)
        _ ≤ Nat.sqrt d_x := hMgap_dx
    have hsq_sq : Nat.sqrt d_x * Nat.sqrt d_x ≤ d_x := Nat.sqrt_le d_x
    calc 4 * (kc710 * L₂ * (Nat.sqrt (d_x + 1) + 1)) + 4 * T
        ≤ (8 * kc710 * L₂ + 1) * Nat.sqrt d_x := by linarith [show 8 * kc710 * L₂ * Nat.sqrt d_x + Nat.sqrt d_x = (8 * kc710 * L₂ + 1) * Nat.sqrt d_x by ring]
      _ ≤ Nat.sqrt d_x * Nat.sqrt d_x := Nat.mul_le_mul_right _ hsq_dx_ge
      _ ≤ d_x := hsq_sq
  have hk_x_le : k_x ≤ N := Nat.sub_le _ _
  have hm_rem_le : 2 * (m_s - s_x) + 15 ≤ k_x := by omega
  have h710 := h710_spec hk_x_le hm_rem_le hξ hblk_x hT1 hC2 h2T h8D hL_pos hdx_big
  have himp_hit : ∀ rem : List ℕ, rem.length = m_s - s_x → (∀ c ∈ rem, 2 ≤ c) → Q_rem rem →
      HitLargeTriangle N k_x l_x T C_max D_y (m_s - s_x) ξ rem := by
    intro rem hrl _ ⟨_, hbad⟩
    rcases hbad with ⟨hxy', hy_ec', _, hsm', _, _, _, hgap', _, hDy_lo', _⟩
    set cs := pref ++ rem
    have hcs_len : cs.length = m_s := by simp [cs, hrl, hpref_len, s_x]
    have hrem_ne : rem ≠ [] := by
      intro hnil
      have hcs_sx : cs.length = s_x := by simp [cs, hnil, s_x]
      have hx_lt := (epochStartStep_spec (lt_trans hxy' hy_ec')).1
      have htake : cs.take s_x = cs := by simp [cs, hnil, s_x]
      rcases lt_or_eq_of_le (show epochStartStep N t_s L₀ ξ cs x ≤ s_x by simp [cs, hnil, s_x] at hx_lt ⊢; omega) with hlt | heq
      · have htake_s : cs.take s_x =
            cs.take (epochStartStep N t_s L₀ ξ cs x) ++ (cs.take s_x).drop (epochStartStep N t_s L₀ ξ cs x) := by
          have h := (List.take_append_drop (epochStartStep N t_s L₀ ξ cs x) (cs.take s_x)).symm
          rwa [List.take_take, Nat.min_eq_left hlt.le] at h
        have hne : (cs.take s_x).drop (epochStartStep N t_s L₀ ξ cs x) ≠ [] := by
          intro he; have hl := congrArg List.length he
          simp [List.length_drop, List.length_take] at hl; omega
        have hf := isEpochStartAt_unique N t_s L₀ ξ x _ _ (epochStartStep_spec (lt_trans hxy' hy_ec')).2 hne
        rw [← htake_s, htake] at hf
        have hst' : isEpochStartAt N t_s L₀ ξ x cs = true := by simpa [cs, hnil] using hstop
        rw [hst'] at hf; cases hf
      · omega
    have hsx_eq : epochStartStep N t_s L₀ ξ cs x = s_x :=
      epochStartStep_append_eq x pref rem (lt_trans hxy' hy_ec') hrem_ne hstop
    set sy := epochStartStep N t_s L₀ ξ cs y
    have hsy_lt : sy < cs.length := (epochStartStep_spec hy_ec').1
    have hord := epoch_order hxy' hy_ec'
    have hex := (epochEndStep_bounds (lt_trans hxy' hy_ec')).1
    have hsx_lt_sy : s_x < sy := by omega
    have htm : t_s + 2 * cs.length + 15 ≤ N := by rw [hcs_len]; exact hkt_N
    have hgb := epoch_gap_step_sum_bound htm hsm' hxy' hy_ec'
    have hgs := epochGap_spec (by omega : 1 ≤ C_max) htm hsm' hxy' hy_ec'
    have hsmall_rem : HasSmallJumps C_max rem := fun c hc => hsm' c (List.mem_append_right pref hc)
    set j := sy - s_x
    set t := L₀ + 2 + (cs.take sy).sum - pointWall N k_x l_x ξ
    have hw_eq : epochWall N t_s L₀ ξ cs x = pointWall N k_x l_x ξ := by
      dsimp [epochWall]; rw [hsx_eq]; simp [cs, s_x, k_x, l_x]
    have ht_lo : 1 ≤ t := by
      dsimp [t]; rw [← hw_eq]; exact Nat.sub_pos_of_lt hgb.1
    have ht_hi : t ≤ T := by
      dsimp [t]; rw [← hw_eq]
      calc L₀ + 2 + (cs.take sy).sum - epochWall N t_s L₀ ξ cs x
          ≤ C_max * epochGap N t_s L₀ C_max ξ cs x y := hgs.1
        _ ≤ C_max * M_gap := Nat.mul_le_mul_left C_max hgap'
    have htake_sy : cs.take sy = pref ++ rem.take j := by
      have hsy_add : sy = pref.length + j := by dsimp [j, s_x]; omega
      rw [hsy_add]
      dsimp [cs]
      simp [List.take_append]
    have hsum_j : (rem.take j).sum = d_x + t := by
      have hsum_sy : (cs.take sy).sum = pref.sum + (rem.take j).sum := by
        rw [htake_sy, List.sum_append]
      have hpw : pointWall N k_x l_x ξ = l_x + d_x := rfl
      have hlt_pw : pointWall N k_x l_x ξ < L₀ + 2 + (cs.take sy).sum := by rw [← hw_eq]; exact hgb.1
      dsimp [t, l_x] at *; omega
    have hst_y := (epochStartStep_spec hy_ec').2
    have hblk_y : isBlack N (k_x - 2 * j) (pointWall N k_x l_x ξ + t) ξ := by
      unfold isEpochStartAt at hst_y
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_y
      have hb := hst_y.1.2
      rw [runEpochTrk_steps, runEpochTrk_curL, List.length_take_of_le hsy_lt.le] at hb
      have hk_eq : N - (t_s + 2 * sy) = k_x - 2 * j := by dsimp [k_x, j]; omega
      have hl_eq : L₀ + 2 + (cs.take sy).sum = pointWall N k_x l_x ξ + t := by
        have hlt_pw : pointWall N k_x l_x ξ < L₀ + 2 + (cs.take sy).sum := by rw [← hw_eq]; exact hgb.1
        dsimp [t]; omega
      rwa [hk_eq, hl_eq] at hb
    have hDy_j : D_y ≤ pointVal2 N (k_x - 2 * j) (pointWall N k_x l_x ξ + t) ξ := by
      have hk_eq : N - (t_s + 2 * sy) = k_x - 2 * j := by dsimp [k_x, j]; omega
      have hl_eq : L₀ + 2 + (cs.take sy).sum = pointWall N k_x l_x ξ + t := by
        have hlt_pw : pointWall N k_x l_x ξ < L₀ + 2 + (cs.take sy).sum := by rw [← hw_eq]; exact hgb.1
        dsimp [t]; omega
      dsimp [epochWidth] at hDy_lo'
      rwa [hk_eq, hl_eq] at hDy_lo'
    exact ⟨hsmall_rem, j, by omega, t, Finset.mem_Icc.mpr ⟨ht_lo, ht_hi⟩, hsum_j, hblk_y, hDy_j⟩
  have hmono : geomPairTupleExpect (m_s - s_x) (fun rem => if Q_rem rem then (1 : ℝ) else 0) ≤
      geomPairTupleExpect (m_s - s_x) (fun rem =>
        if HitLargeTriangle N k_x l_x T C_max D_y (m_s - s_x) ξ rem then (1 : ℝ) else 0) :=
    geomPairTupleExpect_mono_of_bd (m_s - s_x) 1 _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun rem hrl hr2 => by
        by_cases hq : Q_rem rem
        · have hh := himp_hit rem hrl hr2 hq
          simp only [hq, hh, ↓reduceIte, le_rfl]
        · simp only [hq, ↓reduceIte]; split_ifs <;> norm_num)
      (fun _ _ _ => by split_ifs <;> norm_num)
  have hterm1 : c1_710 * ((T * (C_max + 1) : ℕ) : ℝ) *
        (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ)) ≤
      4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (d_x + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hnat_sq_r : ((2 * C_max * S_log * M_gap : ℕ) : ℝ) ≤ Real.sqrt (d_x + 1 : ℝ) := by
      have hle_d : (2 * C_max * S_log * M_gap : ℝ) ≤ (Nat.sqrt d_x : ℝ) := by exact_mod_cast hMgap_dx
      have hsq_d : (Nat.sqrt d_x : ℝ) ≤ Real.sqrt (d_x + 1 : ℝ) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hnat : Nat.sqrt d_x ^ 2 ≤ d_x + 1 := by
          calc Nat.sqrt d_x ^ 2 ≤ d_x := by simpa [sq] using Nat.sqrt_le d_x
            _ ≤ d_x + 1 := Nat.le_succ d_x
        exact_mod_cast hnat
      exact le_trans (by push_cast at hle_d ⊢; exact hle_d) hsq_d
    have hinv1 : 1 / Real.sqrt (d_x + 1 : ℝ) ≤ 1 / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ)) := by
      have hden_pos : (0 : ℝ) < (C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0 < C_max) hS1) hM1
      have h2le : (C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ) ≤ Real.sqrt (d_x + 1 : ℝ) := by
        have h2 := hnat_sq_r
        push_cast at h2
        linarith
      exact div_le_div_of_nonneg_left (by norm_num) hden_pos h2le
    have hDy_pos : (0 : ℝ) < (D_y : ℝ) := by exact_mod_cast (by omega : 0 < D_y)
    have hden_pos : (0 : ℝ) < (C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0 < C_max) hS1) hM1
    have hinv2 : (L₂ : ℝ) / (D_y : ℝ) ≤ (L₂ : ℝ) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ)) := by
      have hMD : (C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ) ≤ (D_y : ℝ) := by exact_mod_cast hMgap_Dy
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hMD
    have hC1_le : ((C_max + 1 : ℕ) : ℝ) ≤ 2 * (C_max : ℝ) := by
      exact_mod_cast (by omega : C_max + 1 ≤ 2 * C_max)
    have hL1_r : (1 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast hL_pos
    have hcancel : (T : ℝ) * (2 * (C_max : ℝ)) *
          ((1 + (L₂ : ℝ)) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ))) ≤
        4 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by
      have hT_r : (T : ℝ) = (C_max : ℝ) * (M_gap : ℝ) := by dsimp [T]; push_cast; ring
      have hCne : (C_max : ℝ) ≠ 0 := by positivity
      have hMne : (M_gap : ℝ) ≠ 0 := by positivity
      have hSne : (S_log : ℝ) ≠ 0 := by positivity
      rw [hT_r]
      have halg : (C_max : ℝ) * (M_gap : ℝ) * (2 * (C_max : ℝ)) *
            ((1 + (L₂ : ℝ)) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ))) =
          2 * (1 + (L₂ : ℝ)) * (C_max : ℝ) / (S_log : ℝ) := by
        field_simp [hCne, hMne, hSne]
      rw [halg]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h2L : 2 * (1 + (L₂ : ℝ)) ≤ 4 * (L₂ : ℝ) := by linarith only [hL1_r]
      calc 2 * (1 + (L₂ : ℝ)) * (C_max : ℝ) ≤ (4 * (L₂ : ℝ)) * (C_max : ℝ) :=
            mul_le_mul_of_nonneg_right h2L (by positivity)
        _ = 4 * ((L₂ : ℝ) * (C_max : ℝ)) := by ring
    have hcomb : ((T * (C_max + 1) : ℕ) : ℝ) *
          (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ)) ≤
        (T : ℝ) * (2 * (C_max : ℝ)) *
          ((1 + (L₂ : ℝ)) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ))) := by
      have hp : ((T * (C_max + 1) : ℕ) : ℝ) ≤ (T : ℝ) * (2 * (C_max : ℝ)) := by
        calc ((T * (C_max + 1) : ℕ) : ℝ) = (T : ℝ) * ((C_max + 1 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (T : ℝ) * (2 * (C_max : ℝ)) := mul_le_mul_of_nonneg_left hC1_le (by positivity)
      have hs : 1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ) ≤
          (1 + (L₂ : ℝ)) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ)) := by
        rw [add_div]; exact add_le_add hinv1 hinv2
      exact mul_le_mul hp hs (by positivity) (by positivity)
    calc c1_710 * ((T * (C_max + 1) : ℕ) : ℝ) *
          (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ))
        = c1_710 * (((T * (C_max + 1) : ℕ) : ℝ) *
            (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ))) := by ring
      _ ≤ c1_710 * (4 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_trans hcomb hcancel) c1_710_pos.le
      _ = 4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by ring
  have hterm2 : c1_710 * (((d_x + 1) * T : ℕ) : ℝ) * Real.exp (-((L₂ : ℝ) ^ 2)) ≤
      c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := by
    have hk_x13 : 13 ≤ k_x := by omega
    have h5dx := black_pointVal2_five_lt_eight_k hk_x13 hk_x_le hξ hblk_x
    have h2ks : 2 * k_s < 2 ^ L₂ := by
      have h := Nat.mul_lt_mul_of_pos_left hk_lt_log (by decide : 0 < 2)
      rw [← pow_succ', show Nat.log 2 k_s + 1 + 1 = L₂ by omega] at h
      exact h
    have hdx_lt_2L2 : d_x + 1 ≤ 2 ^ L₂ := by
      have : 5 * d_x < 8 * k_s := by omega
      omega
    have hT_le_2L2 : T ≤ 2 ^ L₂ := by
      rcases hM2 with rfl | hlt
      · have hC_le : 8 * L₂ ≤ 2 ^ L₂ := eight_mul_le_two_pow (by omega)
        dsimp [T]; rw [hC_eq]; omega
      · have hT_dx : T ≤ d_x := by
          calc T = C_max * M_gap := rfl
            _ ≤ (2 * C_max * S_log) * M_gap :=
                Nat.mul_le_mul_right M_gap
                  (calc C_max ≤ 2 * C_max * 1 := by omega
                    _ ≤ 2 * C_max * S_log := Nat.mul_le_mul_left _ hS1)
            _ = 2 * C_max * S_log * M_gap := by ring
            _ ≤ Nat.sqrt d_x := hMgap_dx
            _ ≤ d_x := Nat.sqrt_le_self d_x
        omega
    have hprod_le : (d_x + 1) * T ≤ 2 ^ (2 * L₂) := by
      calc (d_x + 1) * T ≤ 2 ^ L₂ * 2 ^ L₂ := Nat.mul_le_mul hdx_lt_2L2 hT_le_2L2
        _ = 2 ^ (2 * L₂) := by rw [← pow_add, two_mul]
    have hprod_r : (((d_x + 1) * T : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * L₂) := by exact_mod_cast hprod_le
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_r c1_710_pos.le)
      (Real.exp_pos _).le
  have hcomb710 := le_trans (le_trans hmono h710) (add_le_add hterm1 hterm2)
  exact hcomb710

private theorem stage_pair_strip_bound
    {N t_s L₀ m_s k_s C_max S_log L₂ K_ep B : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s)
    (hL2 : max 1000 kc710 ≤ L₂) (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = L₂ ^ 14)
    (hKep_ge : 4 ≤ K_ep) (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hk_lt_log : k_s < 2 ^ (Nat.log 2 k_s + 1)) (hL2_log : L₂ = Nat.log 2 k_s + 2)
    (x y M_gap D_y : ℕ) :
    geomPairTupleExpect m_s
        (fun cs => if PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y cs then (1 : ℝ) else 0) ≤
      4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
        c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := by
  let stop : List ℕ → Bool := isEpochStartAt N t_s L₀ ξ x
  let P : List ℕ → Prop := fun cs =>
    (∀ c ∈ cs, 2 ≤ c) ∧ PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y cs
  have huniq : ∀ a b, stop a = true → b ≠ [] → stop (a ++ b) = false :=
    fun a b ha hb => isEpochStartAt_unique N t_s L₀ ξ x a b ha hb
  have hS1 : 1 ≤ S_log := by rw [hS_eq]; exact Nat.one_le_pow 14 L₂ (by omega)
  have hstop_le := geomPairTupleExpect_prefix_stopping_le m_s stop P huniq
    (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
      c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)))
    (by have := c1_710_pos; positivity)
    fun pref hplen _ hst => by
      convert stage_pair_pref_strip_bound hξ hkt hms_eq hk_big hL2 hC_eq hS_eq
        hKep_ge hB_eq hk_lt_log hL2_log hplen hst
  have hcongr :
      geomPairTupleExpect m_s
          (fun cs => if PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y cs then (1 : ℝ) else 0) =
        geomPairTupleExpect m_s (fun cs => if P cs ∧ ∃ j ≤ m_s, stop (cs.take j) = true then 1 else 0) := by
    refine geomPairTupleExpect_congr_len m_s _ _ fun cs hlen h2 => ?_
    by_cases hbad : PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y cs
    · have hx_ec : x < epochCount N t_s L₀ ξ cs := lt_trans hbad.1 hbad.2.1
      have hsp := epochStartStep_spec hx_ec
      have hj : ∃ j ≤ m_s, stop (cs.take j) = true := ⟨epochStartStep N t_s L₀ ξ cs x, by omega, hsp.2⟩
      have hPcs : P cs := ⟨h2, hbad⟩
      simp only [hbad, hPcs, hj, and_self, ↓reduceIte]
    · simp [P, hbad]
  rw [hcongr]
  convert hstop_le

private theorem geomPairTupleExpect_add_four_le {m : ℕ} (P₁ P₂ P₃ P₄ P : List ℕ → Prop)
    (himp : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → P cs → P₁ cs ∨ P₂ cs ∨ P₃ cs ∨ P₄ cs) :
    geomPairTupleExpect m (fun cs => if P cs then (1 : ℝ) else 0) ≤
      geomPairTupleExpect m (fun cs => if P₁ cs then (1 : ℝ) else 0) +
      geomPairTupleExpect m (fun cs => if P₂ cs then (1 : ℝ) else 0) +
      geomPairTupleExpect m (fun cs => if P₃ cs then (1 : ℝ) else 0) +
      geomPairTupleExpect m (fun cs => if P₄ cs then (1 : ℝ) else 0) := by
  have h01 : ∀ Q : List ℕ → Prop, ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
      (0 : ℝ) ≤ (if Q cs then 1 else 0) ∧ (if Q cs then (1 : ℝ) else 0) ≤ 1 := fun Q _ _ _ => by
    split_ifs <;> constructor <;> norm_num
  have hmono :
      geomPairTupleExpect m (fun cs => if P cs then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m (fun cs =>
          ((if P₁ cs then (1 : ℝ) else 0) + (if P₂ cs then 1 else 0)) +
          ((if P₃ cs then (1 : ℝ) else 0) + (if P₄ cs then 1 else 0))) := by
    refine geomPairTupleExpect_mono_of_bd m 4 _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun cs hlen h2 => by
        by_cases hp : P cs
        · rcases himp cs hlen h2 hp with h | h | h | h <;>
            simp only [hp, h, ↓reduceIte] <;> split_ifs <;> norm_num
        · simp only [hp, ↓reduceIte]; split_ifs <;> norm_num)
      (fun _ _ _ => by split_ifs <;> norm_num)
  have h12 := geomPairTupleExpect_add_of_bd m 1
    (fun cs => if P₁ cs then (1 : ℝ) else 0) (fun cs => if P₂ cs then (1 : ℝ) else 0)
    (h01 P₁) (h01 P₂)
  have h34 := geomPairTupleExpect_add_of_bd m 1
    (fun cs => if P₃ cs then (1 : ℝ) else 0) (fun cs => if P₄ cs then (1 : ℝ) else 0)
    (h01 P₃) (h01 P₄)
  have h1234 := geomPairTupleExpect_add_of_bd m 2
    (fun cs => (if P₁ cs then (1 : ℝ) else 0) + (if P₂ cs then 1 else 0))
    (fun cs => (if P₃ cs then (1 : ℝ) else 0) + (if P₄ cs then 1 else 0))
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
  linarith

theorem stage_whiteCount_prob_bound
    {N t_s L₀ m_s k_s R_stage B_skip C_max S_log L₂ u_star K_ep B : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s)
    (hR1 : 1 ≤ R_stage) (hB1 : 1 ≤ B_skip)
    (hL2_eq : L₂ = Nat.log 2 k_s + 2) (hL2_big : max 1000 kc710 ≤ L₂)
    (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = L₂ ^ 14)
    (hKep_eq : K_ep = 4 + 4 * R_stage + B_skip)
    (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hu_gt : 32 * K_ep < u_star ^ 2)
    (hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200)
    (hdev_thresh : (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100) :
    geomPairTupleExpect m_s
        (fun cs => if whiteCount N t_s L₀ ξ cs < R_stage then (1 : ℝ) else 0) ≤
      (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) +
        2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) +
        (1 / 2 : ℝ) ^ B_skip +
        (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
          (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
            c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) := by
  have hk_lt_log : k_s < 2 ^ (Nat.log 2 k_s + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k_s
  have hkt_N : t_s + 2 * m_s + 15 ≤ N := by omega
  have hC1 : 1 ≤ C_max := by omega
  have hS1 : 1 ≤ S_log := by rw [hS_eq]; exact Nat.one_le_pow 14 L₂ (by omega)
  have hKep_ge : 4 ≤ K_ep := by omega
  let Idx := (Finset.range K_ep ×ˢ Finset.range K_ep) ×ˢ (Finset.range L₂ ×ˢ Finset.range L₂)
  let P₁ : List ℕ → Prop := fun cs => ∃ c ∈ cs, C_max < c
  let P₂ : List ℕ → Prop := fun cs => ¬ SubintervalGood L₂ m_s cs
  let P₃ : List ℕ → Prop := fun cs =>
    whiteCount N t_s L₀ ξ cs < R_stage ∧ 2 + 2 * R_stage + B_skip ≤ triangleExitCount N t_s L₀ ξ cs
  let PairEv : (ℕ × ℕ) × (ℕ × ℕ) → List ℕ → Prop := fun idx cs =>
    PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ idx.1.1 idx.1.2 (2 ^ idx.2.1) (2 ^ idx.2.2) cs
  let P₄ : List ℕ → Prop := fun cs => ∃ idx ∈ Idx, PairEv idx cs
  have himp : ∀ cs, cs.length = m_s → (∀ c ∈ cs, 2 ≤ c) →
      whiteCount N t_s L₀ ξ cs < R_stage → P₁ cs ∨ P₂ cs ∨ P₃ cs ∨ P₄ cs := by
    intro cs hlen h2 hwc
    by_cases hsm : HasSmallJumps C_max cs
    swap
    · left; simp only [HasSmallJumps, not_forall, not_le] at hsm
      rcases hsm with ⟨c, hc, hgt⟩; exact ⟨c, hc, hgt⟩
    by_cases hsg : SubintervalGood L₂ m_s cs
    swap
    · right; left; exact hsg
    by_cases htri : 2 + 2 * R_stage + B_skip ≤ triangleExitCount N t_s L₀ ξ cs
    · right; right; left; exact ⟨hwc, htri⟩
    right; right; right
    have htri_lt : triangleExitCount N t_s L₀ ξ cs < 2 + 2 * R_stage + B_skip := Nat.lt_of_not_ge htri
    rcases stage_pigeonhole_good_pair hξ hlen h2 hkt hms_eq hk_big (by omega) hC1 hS1
      hwc htri_lt hsm hsg K_ep B hKep_eq hB_eq hu_gt hm_thresh hdev_thresh with
      ⟨x, y, hxy, hy_ec, hec_K, hgood⟩
    set g := epochGap N t_s L₀ C_max ξ cs x y
    have hg_pos : 1 ≤ g := Nat.le_add_left 1 _
    have hgb := epoch_gap_step_sum_bound (by rw [hlen]; exact hkt_N) hsm hxy hy_ec
    have hg_ks : g ≤ k_s := by
      have hsy_lt := (epochStartStep_spec hy_ec).1
      have hwx_eq : epochWall N t_s L₀ ξ cs x =
          L₀ + 2 + (cs.take (epochStartStep N t_s L₀ ξ cs x)).sum + epochWidth N t_s L₀ ξ cs x := rfl
      have hsy_sum : (cs.take (epochStartStep N t_s L₀ ξ cs y)).sum ≤ cs.sum := by
        conv_rhs => rw [← List.take_append_drop (epochStartStep N t_s L₀ ξ cs y) cs]
        rw [List.sum_append]; omega
      have hcs_sum : cs.sum ≤ 2 * k_s := by
        have hdev_all := subinterval_dev_all hsm hsg (Nat.zero_le m_s) le_rfl
        simp only [List.drop_zero, Nat.sub_zero] at hdev_all
        rw [List.take_of_length_le hlen.le] at hdev_all
        have h_up : (cs.sum : ℝ) ≤ 4 * (m_s : ℝ) + (k_s : ℝ) / 100 := by
          have hlo_hi := abs_le.mp hdev_all
          linarith [hlo_hi.2, hdev_thresh]
        have h4m : 4 * (m_s : ℝ) ≤ (198 : ℝ) / 100 * (k_s : ℝ) := by
          have hnat : 200 * m_s ≤ 99 * k_s := by omega
          have hr : (200 : ℝ) * (m_s : ℝ) ≤ 99 * (k_s : ℝ) := by exact_mod_cast hnat
          linarith
        have hk_r : (20000 : ℝ) ≤ (k_s : ℝ) := by exact_mod_cast hk_big
        have hk2_cast : ((2 * k_s : ℕ) : ℝ) = 2 * (k_s : ℝ) := by push_cast; ring
        have hsum_r : (cs.sum : ℝ) ≤ ((2 * k_s : ℕ) : ℝ) := by rw [hk2_cast]; linarith
        exact_mod_cast hsum_r
      set num := L₀ + 2 + (cs.take (epochStartStep N t_s L₀ ξ cs y)).sum - epochWall N t_s L₀ ξ cs x
      have hnum_le : num ≤ 2 * k_s := by
        have hsub : num ≤ (cs.take (epochStartStep N t_s L₀ ξ cs y)).sum := by dsimp [num]; omega
        exact le_trans hsub (le_trans hsy_sum hcs_sum)
      have hdiv_le : num / C_max ≤ k_s := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < C_max)]
        have hC2 : 2 ≤ C_max := by omega
        calc num ≤ 2 * k_s := hnum_le
          _ ≤ C_max * k_s := Nat.mul_le_mul_right k_s hC2
          _ ≤ C_max * k_s + (C_max - 1) := Nat.le_add_right _ _
      change num / C_max + 1 ≤ k_s
      by_cases hdiv_lt : num / C_max < k_s
      · omega
      · exfalso
        have h3k : 3 * k_s ≤ C_max * k_s := Nat.mul_le_mul_right k_s (by omega)
        have hnum_lt : num < C_max * k_s := by omega
        rw [mul_comm C_max k_s] at hnum_lt
        exact hdiv_lt ((Nat.div_lt_iff_lt_mul (by omega : 0 < C_max)).mpr hnum_lt)
    have hg_lt_2 : g < 2 ^ (Nat.log 2 k_s + 1) := lt_of_le_of_lt hg_ks hk_lt_log
    set b_g := Nat.log 2 g
    have hb_g_le : b_g ≤ Nat.log 2 k_s := Nat.log_mono_right hg_ks
    set a_gap := if g ≤ 2 ^ b_g then b_g else b_g + 1
    have ha_gap_lt : a_gap < L₂ := by dsimp [a_gap]; split_ifs <;> omega
    have hg_le_M : g ≤ 2 ^ a_gap := by
      dsimp [a_gap]; split_ifs with hle
      · exact hle
      · exact (Nat.lt_pow_succ_log_self (by decide) g).le
    have hM_lt : 2 ^ a_gap = 1 ∨ 2 ^ a_gap < 2 * g := by
      have hpow_le : 2 ^ b_g ≤ g := Nat.pow_log_le_self 2 (by omega)
      dsimp [a_gap]; split_ifs with hle
      · rw [le_antisymm hpow_le hle]
        by_cases hg1 : g = 1
        · left; exact hg1
        · right; omega
      · rw [pow_succ']; right; omega
    set sy := epochStartStep N t_s L₀ ξ cs y
    have hsy_lt : sy < m_s := by rw [← hlen]; exact (epochStartStep_spec hy_ec).1
    have hst_y := (epochStartStep_spec hy_ec).2
    have hblk_y : isBlack N (N - (t_s + 2 * sy)) (L₀ + 2 + (cs.take sy).sum) ξ := by
      unfold isEpochStartAt at hst_y; simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_y
      have hsteps : (runEpochTrk N t_s L₀ ξ (cs.take sy)).steps = sy :=
        (runEpochTrk_steps N t_s L₀ ξ (cs.take sy)).trans (List.length_take_of_le (epochStartStep_spec hy_ec).1.le)
      have hcurL : (runEpochTrk N t_s L₀ ξ (cs.take sy)).curL = L₀ + 2 + (cs.take sy).sum :=
        runEpochTrk_curL N t_s L₀ ξ (cs.take sy)
      have hb := hst_y.1.2; rw [hsteps, hcurL] at hb; exact hb
    have h5wy := black_pointVal2_five_lt_eight_k (by omega) (Nat.sub_le _ _) hξ hblk_y
    have hwy_lt_2k : epochWidth N t_s L₀ ξ cs y < 2 * k_s := by
      change pointVal2 N (N - (t_s + 2 * sy)) (L₀ + 2 + (cs.take sy).sum) ξ < 2 * k_s
      omega
    have hwy_lt_2L2 : epochWidth N t_s L₀ ξ cs y < 2 ^ L₂ := by
      calc epochWidth N t_s L₀ ξ cs y < 2 * k_s := hwy_lt_2k
        _ < 2 * 2 ^ (Nat.log 2 k_s + 1) := by omega
        _ = 2 ^ L₂ := by rw [← pow_succ', show Nat.log 2 k_s + 1 + 1 = L₂ by omega]
    have hwy_pos : 1 ≤ epochWidth N t_s L₀ ξ cs y := by
      have h1 : 4 * C_max * S_log * g ≤ epochWidth N t_s L₀ ξ cs y := hgood.2.2.2
      have h2 : 1 ≤ 4 * C_max * S_log * g := Nat.mul_pos (Nat.mul_pos (by omega) hS1) hg_pos
      omega
    set a_y := Nat.log 2 (epochWidth N t_s L₀ ξ cs y)
    have ha_y_lt : a_y < L₂ := by
      by_contra hnot
      have h2ge : 2 ^ L₂ ≤ 2 ^ a_y := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_le : 2 ^ a_y ≤ epochWidth N t_s L₀ ξ cs y := Nat.pow_log_le_self 2 (by omega)
      omega
    have hDy_lo : 2 ^ a_y ≤ epochWidth N t_s L₀ ξ cs y := Nat.pow_log_le_self 2 (by omega)
    have hDy_hi : epochWidth N t_s L₀ ξ cs y < 2 * 2 ^ a_y := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (epochWidth N t_s L₀ ξ cs y)
      rw [pow_succ'] at h; exact h
    have hx_K : x < K_ep := Nat.lt_of_lt_of_le (lt_trans hxy hy_ec) hec_K
    have hy_K : y < K_ep := Nat.lt_of_lt_of_le hy_ec hec_K
    exact ⟨((x, y), (a_gap, a_y)),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hx_K, Finset.mem_range.mpr hy_K⟩,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha_gap_lt, Finset.mem_range.mpr ha_y_lt⟩⟩,
      hxy, hy_ec, hec_K, hsm, hsg, hgood, Nat.one_le_pow a_gap 2 (by decide), hg_le_M, hM_lt, hDy_lo, hDy_hi⟩
  have hsum4 := geomPairTupleExpect_add_four_le P₁ P₂ P₃ P₄
    (fun cs => whiteCount N t_s L₀ ξ cs < R_stage) himp
  have hb1 : geomPairTupleExpect m_s (fun cs => if P₁ cs then (1 : ℝ) else 0) ≤
      (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) :=
    geomPairTupleExpect_exists_jump_gt_le m_s C_max
  have hb2 : geomPairTupleExpect m_s (fun cs => if P₂ cs then (1 : ℝ) else 0) ≤
      2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by
    have h0 := geomPairTupleExpect_subinterval_bad_le m_s L₂ (by omega)
    have hc : geomPairTupleExpect m_s (fun cs => if P₂ cs then (1 : ℝ) else 0) =
        geomPairTupleExpect m_s (fun cs => if SubintervalGood L₂ m_s cs then (0 : ℝ) else 1) :=
      geomPairTupleExpect_congr_len m_s _ _ fun cs _ _ => by by_cases h : SubintervalGood L₂ m_s cs <;> simp [P₂, h]
    rw [hc]; exact h0
  have hb3 : geomPairTupleExpect m_s (fun cs => if P₃ cs then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ B_skip :=
    tao_lemma_7_9_many_triangles_white N t_s L₀ m_s R_stage (2 + 2 * R_stage + B_skip) B_skip
      hkt_N le_rfl hξ
  have hb4 : geomPairTupleExpect m_s (fun cs => if P₄ cs then (1 : ℝ) else 0) ≤
      (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
        (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
          c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) := by
    have hmono_u :
        geomPairTupleExpect m_s (fun cs => if P₄ cs then (1 : ℝ) else 0) ≤
          geomPairTupleExpect m_s (fun cs => ∑ idx ∈ Idx, if PairEv idx cs then (1 : ℝ) else 0) :=
      geomPairTupleExpect_mono_of_bd m_s (Idx.card + 1 : ℝ) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun cs _ _ => by
          by_cases hp : P₄ cs
          · have hmem_ex : ∃ idx ∈ Idx, PairEv idx cs := hp
            obtain ⟨idx, hmem, hev⟩ := hmem_ex
            simp only [hp, ↓reduceIte]
            have h1s : (1 : ℝ) ≤ if PairEv idx cs then 1 else 0 := by simp only [hev, ↓reduceIte, le_rfl]
            exact le_trans h1s (Finset.single_le_sum (f := fun i => if PairEv i cs then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hmem)
          · simp only [hp, ↓reduceIte]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        (fun cs _ _ => le_trans (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> norm_num)
          (by simp only [nsmul_eq_mul, mul_one]; linarith))
    have hu := le_trans hmono_u (geomPairTupleExpect_finset_sum_le Idx m_s
      (fun idx cs => if PairEv idx cs then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num))
    have hpt : ∀ idx ∈ Idx, geomPairTupleExpect m_s (fun cs => if PairEv idx cs then (1 : ℝ) else 0) ≤
        4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
          c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := fun idx _ =>
      stage_pair_strip_bound hξ hkt hms_eq hk_big hL2_big hC_eq hS_eq hKep_ge hB_eq hk_lt_log hL2_eq
        idx.1.1 idx.1.2 (2 ^ idx.2.1) (2 ^ idx.2.2)
    have hsum_le : ∑ idx ∈ Idx, geomPairTupleExpect m_s (fun cs => if PairEv idx cs then (1 : ℝ) else 0) ≤
        (Idx.card : ℝ) * (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
          c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) :=
      le_trans (Finset.sum_le_sum hpt) (by rw [Finset.sum_const, nsmul_eq_mul])
    have hcard : (Idx.card : ℝ) = (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 := by
      dsimp [Idx]; simp only [Finset.card_product, Finset.card_range]; push_cast; ring
    rw [hcard] at hsum_le
    exact le_trans hu hsum_le
  have h1' : geomPairTupleExpect m_s (fun cs => @ite ℝ (P₁ cs) (Classical.propDecidable _) 1 0) ≤
      (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) := by convert hb1
  have h2' : geomPairTupleExpect m_s (fun cs => @ite ℝ (P₂ cs) (Classical.propDecidable _) 1 0) ≤
      2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by convert hb2
  have h3' : geomPairTupleExpect m_s (fun cs => @ite ℝ (P₃ cs) (Classical.propDecidable _) 1 0) ≤
      (1 / 2 : ℝ) ^ B_skip := by convert hb3
  have h4' : geomPairTupleExpect m_s (fun cs => @ite ℝ (P₄ cs) (Classical.propDecidable _) 1 0) ≤
      (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
        (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
          c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) := by convert hb4
  have hlhs : geomPairTupleExpect m_s (fun cs => if whiteCount N t_s L₀ ξ cs < R_stage then (1 : ℝ) else 0) =
      geomPairTupleExpect m_s (fun cs => @ite ℝ (whiteCount N t_s L₀ ξ cs < R_stage) (Classical.propDecidable _) 1 0) :=
    geomPairTupleExpect_congr_len m_s _ _ fun _ _ _ => by split_ifs <;> rfl
  rw [hlhs]
  exact le_trans hsum4 (add_le_add (add_le_add (add_le_add h1' h2') h3') h4')

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7Proposition73.lean | Approved | 2026-12-07 -/
