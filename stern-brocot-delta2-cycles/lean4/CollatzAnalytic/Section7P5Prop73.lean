/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7P5PascalAndPairCore
import CollatzAnalytic.Section7P5TriangleWhiteMoat
import CollatzAnalytic.Section7P5Vertical
import CollatzAnalytic.Section7P5RenewalAndStrip
import CollatzAnalytic.Section7P5LargeTriangles
import CollatzAnalytic.Section7P5Epoch

/-!
# `CollatzAnalytic.Section7P5Prop73`

Stage B (6 of 8) for `SB #729`: general-`q₀` `geomPairTupleExpectQ0_exists_jump_gt_le`
and decoupled `p = 5` Proposition 7.3 stage white-count probability bound
`stage_whiteCount_prob_bound_p5_gen` uniformly across `q₀ ∈ [163 / 256, 327 / 512]`.

Exports: `kc710P5`, `c1_710P5`, `c1_710P5_pos`, `h710_p5_spec`, `PairBadCondP5`,
`epochStartStepP5_append_eq`, `geomPairTupleExpectQ0_exists_jump_gt_le`, `stage_whiteCount_prob_bound_p5_gen`.

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`.
Zero Bochner integrals, zero `sorryAx`, zero `native_decide`, zero `maxHeartbeats`,
and zero legacy hub imports (`ChristoffelCycles`, `NoChristoffelCycles`, `TwoSwapCycles`).
-/

namespace CollatzAnalytic

open scoped BigOperators
open CollatzLean
noncomputable section
open Classical

/-! ## 3. Lemma 7.10 Witness Extraction and Pair-Bad Condition -/

def kc710P5 (q₀ : ℝ) (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) : ℕ :=
  Classical.choose (tao_lemma_7_10_p5_large_triangles hlo hhi)

def c1_710P5 (q₀ : ℝ) (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) : ℝ :=
  Classical.choose (Classical.choose_spec (tao_lemma_7_10_p5_large_triangles hlo hhi))

theorem c1_710P5_pos {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    0 < c1_710P5 q₀ hlo hhi :=
  (Classical.choose_spec (Classical.choose_spec (tao_lemma_7_10_p5_large_triangles hlo hhi))).2.1

theorem h710_p5_spec {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    ∀ {n k_x l_x T C_max D_y L_cut m_rem : ℕ} {ξ : ZMod (5 ^ n)},
      k_x ≤ n → 2 * m_rem + 11 ≤ k_x → ¬ 5 ∣ ξ.val → isBlackP5 n k_x l_x ξ →
      1 ≤ T → 2 ≤ C_max → 2 * T ≤ D_y → 12 ≤ D_y → 1 ≤ L_cut →
      10 * (kc710P5 q₀ hlo hhi * L_cut * (Nat.sqrt (pointVal2P5 n k_x l_x ξ + 1) + 1)) + 10 * T ≤
        pointVal2P5 n k_x l_x ξ →
      geomPairTupleExpectQ0 q₀ m_rem (fun rem =>
          if HitLargeTriangleP5 n k_x l_x T C_max D_y m_rem ξ rem then (1 : ℝ) else 0) ≤
        c1_710P5 q₀ hlo hhi * ((T * (C_max + 1) : ℕ) : ℝ) *
            (1 / Real.sqrt (pointVal2P5 n k_x l_x ξ + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) +
          c1_710P5 q₀ hlo hhi * (((pointVal2P5 n k_x l_x ξ + 1) * T : ℕ) : ℝ) *
            Real.exp (-((L_cut : ℝ) ^ 2)) :=
  (Classical.choose_spec (Classical.choose_spec (tao_lemma_7_10_p5_large_triangles hlo hhi))).2.2

def PairBadCondP5 (q₀ : ℝ) (N t_s L₀ m_s C_max S_log L₂ K_ep B : ℕ) (ξ : ZMod (5 ^ N))
    (x y M_gap D_y : ℕ) (cs : List ℕ) : Prop :=
  x < y ∧ y < epochCountP5 N t_s L₀ ξ cs ∧ epochCountP5 N t_s L₀ ξ cs ≤ K_ep ∧
    HasSmallJumps C_max cs ∧ SubintervalGoodQ0 q₀ L₂ m_s cs ∧
    AbstractLogGoodPair B C_max S_log (epochWidthP5 N t_s L₀ ξ cs) (epochGapP5 N t_s L₀ C_max ξ cs) x y ∧
    1 ≤ M_gap ∧ epochGapP5 N t_s L₀ C_max ξ cs x y ≤ M_gap ∧
    (M_gap = 1 ∨ M_gap < 2 * epochGapP5 N t_s L₀ C_max ξ cs x y) ∧
    D_y ≤ epochWidthP5 N t_s L₀ ξ cs y ∧ epochWidthP5 N t_s L₀ ξ cs y < 2 * D_y

theorem epochStartStepP5_append_eq {n t_s L₀ : ℕ} {ξ : ZMod (5 ^ n)} (z : ℕ)
    (pref rem : List ℕ) (hz : z < epochCountP5 n t_s L₀ ξ (pref ++ rem)) (hrem_ne : rem ≠ [])
    (hstop : isEpochStartAtP5 n t_s L₀ ξ z pref = true) :
    epochStartStepP5 n t_s L₀ ξ (pref ++ rem) z = pref.length := by
  have hlt : pref.length < (pref ++ rem).length := by cases rem with | nil => exact absurd rfl hrem_ne | cons _ _ => simp
  exact (epochStartStepP5_eq_of_isStart hlt (by simpa using hstop)).2


/-- Union bound for a jump exceeding `J` in an `m`-step `geomPairTupleExpectQ0` trajectory,
    uniform across `q₀ ∈ [163 / 256, 327 / 512]` via `t = 5 / 4`. -/
theorem geomPairTupleExpectQ0_exists_jump_gt_le {q₀ : ℝ}
    (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) (m J : ℕ) :
    geomPairTupleExpectQ0 q₀ m (fun cs => if ∃ c ∈ cs, J < c then (1 : ℝ) else 0) ≤
      (m : ℝ) * (7 * (4 / 5 : ℝ) ^ J) := by
  have hq0 : 0 ≤ q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  have hsingle : geomPairExpectQ0 q₀ (fun c => if J < c then (1 : ℝ) else 0) ≤ 7 * (4 / 5 : ℝ) ^ J := by
    have h := geomPairExpectQ0_jump_gt_le hq0 hq1 (t := 5 / 4) (by norm_num) (by linarith) J
    have hfrac : (1 - q₀) * (5 / 4) / (1 - q₀ * (5 / 4)) ≤ 5 / 2 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hsq : ((1 - q₀) * (5 / 4) / (1 - q₀ * (5 / 4))) ^ 2 ≤ 7 :=
      (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hfrac 2).trans (by norm_num)
    exact h.trans (by simpa [show ((5 : ℝ) / 4)⁻¹ = 4 / 5 by norm_num] using mul_le_mul_of_nonneg_right hsq (by positivity))
  induction m with
  | zero => simp [geomPairTupleExpectQ0]
  | succ m ih =>
    simp only [geomPairTupleExpectQ0]
    have hstep := geomPairExpectQ0_mono_of_bd hq0 hq1 (1 + (m : ℝ) * (7 * (4 / 5 : ℝ) ^ J))
      (f := fun c => geomPairTupleExpectQ0 q₀ m (fun cs => if ∃ x ∈ c :: cs, J < x then (1 : ℝ) else 0))
      (g := fun c => (if J < c then (1 : ℝ) else 0) + (m : ℝ) * (7 * (4 / 5 : ℝ) ^ J))
      (fun _ _ => geomPairTupleExpectQ0_nonneg hq0 fun _ _ _ => by split_ifs <;> norm_num)
      (fun c _ => by
        by_cases hJ : J < c
        · rw [geomPairTupleExpectQ0_congr_len q₀ m _ (fun _ => 1) fun cs _ _ => by simp [hJ],
            geomPairTupleExpectQ0_const hq0 hq1, ite_eq_left hJ]
          linarith [show (0 : ℝ) ≤ (m : ℝ) * (7 * (4 / 5 : ℝ) ^ J) by positivity]
        · rw [geomPairTupleExpectQ0_congr_len q₀ m _ (fun cs => if ∃ x ∈ cs, J < x then 1 else 0)
            fun cs _ _ => by simp [hJ], ite_eq_right hJ, zero_add]; exact ih)
      (fun _ _ => by split_ifs <;> linarith [show (0 : ℝ) ≤ (m : ℝ) * (7 * (4 / 5 : ℝ) ^ J) by positivity])
    rw [geomPairExpectQ0_add_of_bd hq0 hq1 (max 1 ((m : ℝ) * (7 * (4 / 5 : ℝ) ^ J)))
      (fun _ _ => ⟨by split_ifs <;> norm_num, (by split_ifs <;> norm_num : _ ≤ (1 : ℝ)).trans (le_max_left _ _)⟩)
      (fun _ _ => ⟨by positivity, le_max_right _ _⟩), geomPairExpectQ0_const hq0 hq1] at hstep
    push_cast; linarith

private theorem p5_rem_nonempty_of_isStart {N t_s L₀ x : ℕ} {ξ : ZMod (5 ^ N)}
    {pref rem : List ℕ} (hx : x < epochCountP5 N t_s L₀ ξ (pref ++ rem))
    (hstop : isEpochStartAtP5 N t_s L₀ ξ x pref = true) : rem ≠ [] := by
  intro hnil; subst hnil
  have hpref : pref ++ [] = pref := List.append_nil pref
  rw [hpref] at hx
  have hx_lt : epochStartStepP5 N t_s L₀ ξ pref x < pref.length := (epochStartStepP5_spec hx).1
  have hx_st : isEpochStartAtP5 N t_s L₀ ξ x (pref.take (epochStartStepP5 N t_s L₀ ξ pref x)) = true :=
    (epochStartStepP5_spec hx).2
  set s := epochStartStepP5 N t_s L₀ ξ pref x
  have hsplit : pref = pref.take s ++ pref.drop s := (List.take_append_drop s pref).symm
  have hd_ne : pref.drop s ≠ [] := fun he => by
    have hlen := congrArg List.length he; rw [List.length_drop, List.length_nil] at hlen; omega
  have hf := isEpochStartAtP5_unique N t_s L₀ ξ x (pref.take s) (pref.drop s) hx_st hd_ne
  rw [← hsplit, hstop] at hf; cases hf

private theorem p5_dx_big_aux {kc L₂ S_log C_max K_ep B d_x M_gap T : ℕ}
    (hL2 : max 1000 kc ≤ L₂) (hC_eq : C_max = 8 * L₂) (hS_ge : max 5 kc ≤ S_log)
    (hKep_ge : 4 ≤ K_ep) (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hB2_dx : B ^ 2 ≤ d_x) (hMgap_dx : 2 * C_max * S_log * M_gap ≤ Nat.sqrt d_x)
    (hT_eq : T = C_max * M_gap) :
    10 * (kc * L₂ * (Nat.sqrt (d_x + 1) + 1)) + 10 * T ≤ d_x := by
  have hS5 : 5 ≤ S_log := (le_max_left 5 kc).trans hS_ge
  have hkc_S : kc ≤ S_log := (le_max_right 5 kc).trans hS_ge
  have hB_sq : B ≤ Nat.sqrt d_x := Nat.le_sqrt.mpr (by simpa [sq] using hB2_dx)
  have hsq1 : Nat.sqrt (d_x + 1) ≤ Nat.sqrt d_x + 1 := by
    by_contra hnot
    have hsq := Nat.pow_le_pow_left (by omega : Nat.sqrt d_x + 2 ≤ Nat.sqrt (d_x + 1)) 2
    have := Nat.sqrt_le (d_x + 1); have := Nat.lt_succ_sqrt d_x; nlinarith
  have hB_ge : 512 * L₂ * S_log ≤ B := by
    rw [hB_eq, hC_eq]
    have h128 : 512 ≤ 128 * K_ep := by omega
    calc 512 * L₂ * S_log = 512 * (L₂ * S_log) := by ring
      _ ≤ (128 * K_ep) * (L₂ * S_log) := Nat.mul_le_mul_right _ h128
      _ = 16 * K_ep * (8 * L₂) * S_log := by ring
  have hL2_1 : 1 ≤ L₂ := by omega
  have hsq_ge : 20 * kc * L₂ + 1 ≤ Nat.sqrt d_x := by
    have h1 : 20 * kc * L₂ + 1 ≤ 512 * L₂ * S_log := by
      have hkc20 : 20 * kc + 1 ≤ 512 * S_log := by omega
      calc 20 * kc * L₂ + 1 ≤ (20 * kc + 1) * L₂ := by nlinarith
        _ ≤ (512 * S_log) * L₂ := Nat.mul_le_mul_right _ hkc20
        _ = 512 * L₂ * S_log := by ring
    exact h1.trans (hB_ge.trans hB_sq)
  have hsq_pos : 2 ≤ Nat.sqrt d_x :=
    (show 2 ≤ 512 * L₂ * S_log by
      have : 1 ≤ L₂ * S_log := Nat.mul_pos hL2_1 (by omega)
      nlinarith).trans (hB_ge.trans hB_sq)
  have hsq2 : Nat.sqrt (d_x + 1) + 1 ≤ 2 * Nat.sqrt d_x := by omega
  have ht1 : 10 * (kc * L₂ * (Nat.sqrt (d_x + 1) + 1)) ≤ 20 * kc * L₂ * Nat.sqrt d_x := by
    have := Nat.mul_le_mul_left (10 * (kc * L₂)) hsq2; linarith
  have ht2 : 10 * T ≤ Nat.sqrt d_x := by rw [hT_eq]; nlinarith [hS5, hMgap_dx]
  calc 10 * (kc * L₂ * (Nat.sqrt (d_x + 1) + 1)) + 10 * T
      ≤ (20 * kc * L₂ + 1) * Nat.sqrt d_x := by linarith
    _ ≤ Nat.sqrt d_x * Nat.sqrt d_x := Nat.mul_le_mul_right _ hsq_ge
    _ ≤ d_x := Nat.sqrt_le d_x

private lemma p5_pref_term1_alg {c1 : ℝ} (hc1 : 0 < c1) {T C_max M_gap S_log L₂ d_x D_y : ℕ}
    (hC1 : 1 ≤ C_max) (hS1 : 1 ≤ S_log) (hL2_1 : 1 ≤ L₂) (hM1 : 1 ≤ M_gap)
    (hT_eq : T = C_max * M_gap)
    (hMgap_dx : 2 * C_max * S_log * M_gap ≤ Nat.sqrt d_x)
    (hMgap_Dy : C_max * S_log * M_gap ≤ D_y) :
    c1 * ((T * (C_max + 1) : ℕ) : ℝ) * (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ)) ≤
      4 * c1 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by
  have hden_pos : (0 : ℝ) < (C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0 < C_max) (by omega : 0 < S_log)) hM1
  have hinv1 : 1 / Real.sqrt (d_x + 1 : ℝ) ≤ 1 / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ)) := by
    have hsq : ((2 * C_max * S_log * M_gap : ℕ) : ℝ) ≤ Real.sqrt (d_x + 1 : ℝ) := by
      have h1 : ((2 * C_max * S_log * M_gap : ℕ) : ℝ) ≤ (Nat.sqrt d_x : ℝ) := by exact_mod_cast hMgap_dx
      have h2 : (Nat.sqrt d_x : ℝ) ≤ Real.sqrt (d_x + 1 : ℝ) := Real.le_sqrt_of_sq_le
        (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le d_x : Nat.sqrt d_x ^ 2 ≤ d_x).trans (Nat.le_succ d_x))
      exact h1.trans h2
    push_cast at hsq; exact div_le_div_of_nonneg_left (by norm_num) hden_pos (by linarith)
  have hinv2 : (L₂ : ℝ) / (D_y : ℝ) ≤ (L₂ : ℝ) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos (by exact_mod_cast hMgap_Dy)
  have hT_bd : ((T * (C_max + 1) : ℕ) : ℝ) ≤ (C_max : ℝ) * (M_gap : ℝ) * (2 * (C_max : ℝ)) := by
    rw [hT_eq]; push_cast
    exact mul_le_mul_of_nonneg_left (by linarith [show (1 : ℝ) ≤ (C_max : ℝ) by exact_mod_cast hC1]) (by positivity)
  have hsum_inv : 1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ) ≤
      (1 + (L₂ : ℝ)) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ)) := by
    rw [add_div]; exact add_le_add hinv1 hinv2
  have halg : (C_max : ℝ) * (M_gap : ℝ) * (2 * (C_max : ℝ)) *
      ((1 + (L₂ : ℝ)) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ))) =
      2 * (1 + (L₂ : ℝ)) * (C_max : ℝ) / (S_log : ℝ) := by
    field_simp [show (C_max : ℝ) ≠ 0 by positivity, show (M_gap : ℝ) ≠ 0 by positivity, show (S_log : ℝ) ≠ 0 by positivity]
  have hcomb : ((T * (C_max + 1) : ℕ) : ℝ) * (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ)) ≤
      4 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) :=
    calc ((T * (C_max + 1) : ℕ) : ℝ) * (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ))
        ≤ ((C_max : ℝ) * (M_gap : ℝ) * (2 * (C_max : ℝ))) *
            ((1 + (L₂ : ℝ)) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ))) :=
          mul_le_mul hT_bd hsum_inv (by positivity) (by positivity)
      _ = 2 * (1 + (L₂ : ℝ)) * (C_max : ℝ) / (S_log : ℝ) := halg
      _ ≤ 4 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) :=
          div_le_div_of_nonneg_right
            (by nlinarith [show (1 : ℝ) ≤ L₂ by exact_mod_cast hL2_1]) (by positivity)
  calc c1 * ((T * (C_max + 1) : ℕ) : ℝ) * (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ))
      = c1 * (((T * (C_max + 1) : ℕ) : ℝ) * (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ))) := by ring
    _ ≤ c1 * (4 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) := mul_le_mul_of_nonneg_left hcomb hc1.le
    _ = 4 * c1 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by ring

private theorem p5_pair_pref_strip_bound {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512)
    {N t_s L₀ m_s k_s C_max S_log L₂ K_ep B : ℕ}
    {ξ : ZMod (5 ^ N)} (hξ : ¬ 5 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s)
    (hL2 : max 1000 (kc710P5 q₀ hlo hhi) ≤ L₂) (hC_eq : C_max = 8 * L₂)
    (hS_ge : max 5 (kc710P5 q₀ hlo hhi) ≤ S_log)
    (hKep_ge : 4 ≤ K_ep) (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hk_lt_log : k_s < 2 ^ (Nat.log 2 k_s + 1)) (hL2_log : L₂ = Nat.log 2 k_s + 3)
    {x y M_gap D_y : ℕ} {pref : List ℕ} (hpref_len : pref.length ≤ m_s)
    (hstop : isEpochStartAtP5 N t_s L₀ ξ x pref = true) :
    geomPairTupleExpectQ0 q₀ (m_s - pref.length)
        (fun rem =>
          if (∀ c ∈ pref ++ rem, 2 ≤ c) ∧
              PairBadCondP5 q₀ N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y (pref ++ rem)
          then (1 : ℝ) else 0) ≤
      4 * c1_710P5 q₀ hlo hhi * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
        c1_710P5 q₀ hlo hhi * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := by
  have hq0 : 0 ≤ q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  set kc := kc710P5 q₀ hlo hhi; set c1 := c1_710P5 q₀ hlo hhi; have hc1 := c1_710P5_pos hlo hhi
  let Q_rem : List ℕ → Prop := fun rem =>
    (∀ c ∈ pref ++ rem, 2 ≤ c) ∧
      PairBadCondP5 q₀ N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y (pref ++ rem)
  have hS5 : 5 ≤ S_log := (le_max_left 5 kc).trans hS_ge
  have hkc_S : kc ≤ S_log := (le_max_right 5 kc).trans hS_ge
  have hC2 : 2 ≤ C_max := by omega
  by_cases hex : ∃ rem : List ℕ, rem.length = m_s - pref.length ∧ (∀ c ∈ rem, 2 ≤ c) ∧ Q_rem rem
  swap
  · rw [(geomPairTupleExpectQ0_congr_len q₀ (m_s - pref.length) _ (fun _ => 0) fun rem hrl hr2 =>
      ite_eq_right fun hq => hex ⟨rem, hrl, hr2, hq⟩).trans (geomPairTupleExpectQ0_const hq0 hq1 (m_s - pref.length) 0)]
    positivity
  rcases hex with ⟨rem₀, hrem0_len, _, ⟨_, hbad0⟩⟩
  rcases hbad0 with ⟨hxy, hy_ec0, _, _, _, hgood0, hM1, hgap0, hM2, hDy_lo0, hDy_hi0⟩
  set cs₀ := pref ++ rem₀; set s_x := pref.length
  have hrem0_ne : rem₀ ≠ [] := p5_rem_nonempty_of_isStart (lt_trans hxy hy_ec0) hstop
  have hsx_eq0 : epochStartStepP5 N t_s L₀ ξ cs₀ x = s_x :=
    epochStartStepP5_append_eq x pref rem₀ (lt_trans hxy hy_ec0) hrem0_ne hstop
  set k_x := N - (t_s + 2 * s_x); set l_x := L₀ + 2 + pref.sum
  have hblk_x : isBlackP5 N k_x l_x ξ := by
    have hst := hstop; unfold isEpochStartAtP5 at hst; simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
    have hb := hst.1.2; rwa [runEpochTrkP5_steps, runEpochTrkP5_curL] at hb
  set d_x := pointVal2P5 N k_x l_x ξ
  have hdx_eq0 : epochWidthP5 N t_s L₀ ξ cs₀ x = d_x := by
    dsimp [epochWidthP5]; rw [hsx_eq0, show cs₀.take s_x = pref by simp [cs₀, s_x]]
  have hB2_dx : B ^ 2 ≤ d_x := hdx_eq0 ▸ hgood0.2.1
  have hB_sq : B ≤ Nat.sqrt d_x := Nat.le_sqrt.mpr (by simpa [sq] using hB2_dx)
  have hMgap_dx : 2 * C_max * S_log * M_gap ≤ Nat.sqrt d_x := by
    have h4 : 4 * C_max * S_log * epochGapP5 N t_s L₀ C_max ξ cs₀ x y ≤ Nat.sqrt (epochWidthP5 N t_s L₀ ξ cs₀ x) := hgood0.2.2.1
    rw [hdx_eq0] at h4
    rcases hM2 with rfl | hlt
    · have h1 : 1 ≤ epochGapP5 N t_s L₀ C_max ξ cs₀ x y := Nat.le_add_left 1 _
      exact (Nat.mul_le_mul (Nat.mul_le_mul_right S_log (by omega : 2 * C_max ≤ 4 * C_max)) h1).trans h4
    · calc 2 * C_max * S_log * M_gap
          ≤ 2 * C_max * S_log * (2 * epochGapP5 N t_s L₀ C_max ξ cs₀ x y) := Nat.mul_le_mul_left _ hlt.le
        _ = 4 * C_max * S_log * epochGapP5 N t_s L₀ C_max ξ cs₀ x y := by ring
        _ ≤ Nat.sqrt d_x := h4
  have hMgap_Dy : C_max * S_log * M_gap ≤ D_y := by
    have h4 : 4 * C_max * S_log * epochGapP5 N t_s L₀ C_max ξ cs₀ x y ≤ epochWidthP5 N t_s L₀ ξ cs₀ y := hgood0.2.2.2
    have h2 : 2 * (C_max * S_log * M_gap) ≤ 2 * D_y := by
      rcases hM2 with rfl | hlt
      · have h1 : 1 ≤ epochGapP5 N t_s L₀ C_max ξ cs₀ x y := Nat.le_add_left 1 _
        calc 2 * (C_max * S_log * 1) = 2 * (C_max * S_log) := by ring
          _ ≤ 4 * (C_max * S_log) := Nat.mul_le_mul_right _ (by decide)
          _ = 4 * C_max * S_log * 1 := by ring
          _ ≤ 4 * C_max * S_log * epochGapP5 N t_s L₀ C_max ξ cs₀ x y := Nat.mul_le_mul_left _ h1
          _ ≤ epochWidthP5 N t_s L₀ ξ cs₀ y := h4
          _ ≤ 2 * D_y := hDy_hi0.le
      · calc 2 * (C_max * S_log * M_gap)
            ≤ 2 * (C_max * S_log * (2 * epochGapP5 N t_s L₀ C_max ξ cs₀ x y)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hlt.le)
          _ = 4 * C_max * S_log * epochGapP5 N t_s L₀ C_max ξ cs₀ x y := by ring
          _ ≤ epochWidthP5 N t_s L₀ ξ cs₀ y := h4
          _ ≤ 2 * D_y := hDy_hi0.le
    omega
  set T : ℕ := C_max * M_gap
  have h2T : 2 * T ≤ D_y :=
    calc 2 * (C_max * M_gap) ≤ S_log * (C_max * M_gap) := Nat.mul_le_mul_right _ (by omega : 2 ≤ S_log)
      _ = C_max * S_log * M_gap := by ring
      _ ≤ D_y := hMgap_Dy
  have h12D : 12 ≤ D_y :=
    calc 12 ≤ 2 * (8 * 1) := by decide
      _ ≤ 2 * (C_max * M_gap) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega : 8 ≤ C_max) hM1)
      _ ≤ D_y := h2T
  have hdx_big : 10 * (kc * L₂ * (Nat.sqrt (d_x + 1) + 1)) + 10 * T ≤ d_x :=
    p5_dx_big_aux hL2 hC_eq hS_ge hKep_ge hB_eq hB2_dx hMgap_dx rfl
  have h710 := h710_p5_spec hlo hhi (Nat.sub_le _ _) (by omega : 2 * (m_s - s_x) + 11 ≤ k_x) hξ hblk_x
    (Nat.mul_pos (by omega) hM1) hC2 h2T h12D (by omega) hdx_big
  have hmono : geomPairTupleExpectQ0 q₀ (m_s - s_x) (fun rem => if Q_rem rem then (1 : ℝ) else 0) ≤
      geomPairTupleExpectQ0 q₀ (m_s - s_x) (fun rem =>
        if HitLargeTriangleP5 N k_x l_x T C_max D_y (m_s - s_x) ξ rem then (1 : ℝ) else 0) :=
    geomPairTupleExpectQ0_mono_of_bd hq0 hq1 (m_s - s_x) 1 _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun rem hrl _ => by
        by_cases hq : Q_rem rem
        · have hq_ev := hq
          rcases hq with ⟨_, ⟨hxy', hy_ec', _, hsm', _, _, _, hgap_le', _, hDy_lo', _⟩⟩
          set cs := pref ++ rem
          have hrem_ne : rem ≠ [] := p5_rem_nonempty_of_isStart (lt_trans hxy' hy_ec') hstop
          have hsx_eq := epochStartStepP5_append_eq x pref rem (lt_trans hxy' hy_ec') hrem_ne hstop
          set sy := epochStartStepP5 N t_s L₀ ξ cs y
          have hsy_lt := (epochStartStepP5_spec hy_ec').1
          have hord := epoch_order_p5 hxy' hy_ec'
          have hex := (epochEndStepP5_bounds (lt_trans hxy' hy_ec')).1
          have htm : t_s + 2 * cs.length + 11 ≤ N := by simp [cs, hrl, hpref_len, s_x]; omega
          have hgb := epoch_gap_step_sum_bound_p5 htm hsm' hxy' hy_ec'
          have hgs := epochGapP5_spec (by omega) htm hsm' hxy' hy_ec'
          set j := sy - s_x; set t := L₀ + 2 + (cs.take sy).sum - pointWallP5 N k_x l_x ξ
          have hw_eq : epochWallP5 N t_s L₀ ξ cs x = pointWallP5 N k_x l_x ξ := by
            dsimp [epochWallP5]; rw [hsx_eq]; simp [cs, s_x, k_x, l_x]
          have hlt_pw : pointWallP5 N k_x l_x ξ < L₀ + 2 + (cs.take sy).sum := hw_eq ▸ hgb.1
          have hsy_ge : s_x ≤ sy := by
            have : epochStartStepP5 N t_s L₀ ξ cs x ≤ sy := hord.trans' hex.le
            rwa [hsx_eq] at this
          have hsum_j : (rem.take j).sum = d_x + t := by
            have hj_add : sy = pref.length + j := by dsimp [j, s_x] at *; omega
            have ht_sy : cs.take sy = pref ++ rem.take j := by
              rw [hj_add]; simp [cs, List.take_append]
            have ht_sum : (cs.take sy).sum = pref.sum + (rem.take j).sum := by
              rw [ht_sy, List.sum_append]
            have hpw : pointWallP5 N k_x l_x ξ = l_x + d_x := rfl
            have ht_def : t = L₀ + 2 + (cs.take sy).sum - pointWallP5 N k_x l_x ξ := rfl
            rw [ht_sum] at hlt_pw ht_def; dsimp [l_x] at hpw hlt_pw ht_def; omega
          have hkx_eq : N - (t_s + 2 * sy) = k_x - 2 * j := by dsimp [k_x, j]; omega
          have hlx_eq : L₀ + 2 + (cs.take sy).sum = pointWallP5 N k_x l_x ξ + t := by dsimp [t]; omega
          have hblk_y : isBlackP5 N (k_x - 2 * j) (pointWallP5 N k_x l_x ξ + t) ξ := by
            have hst_y := (epochStartStepP5_spec hy_ec').2; unfold isEpochStartAtP5 at hst_y
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_y; have hb := hst_y.1.2
            rw [runEpochTrkP5_steps, runEpochTrkP5_curL, List.length_take_of_le hsy_lt.le] at hb
            rwa [hkx_eq, hlx_eq] at hb
          have hDy_j : D_y ≤ pointVal2P5 N (k_x - 2 * j) (pointWallP5 N k_x l_x ξ + t) ξ := by
            dsimp [epochWidthP5] at hDy_lo'
            rwa [hkx_eq, hlx_eq] at hDy_lo'
          have hhit : HitLargeTriangleP5 N k_x l_x T C_max D_y (m_s - s_x) ξ rem :=
            ⟨fun c hc => hsm' c (List.mem_append_right pref hc), j, by
              have hcl : cs.length = s_x + (m_s - s_x) := by simp [cs, hrl, s_x]
              dsimp [j]; omega,
              t, Finset.mem_Icc.mpr ⟨by omega, by
                have htb : L₀ + 2 + (cs.take sy).sum - epochWallP5 N t_s L₀ ξ cs x ≤ T :=
                  hgs.1.trans (Nat.mul_le_mul_left C_max hgap_le')
                dsimp [t]; rw [← hw_eq]; exact htb⟩,
              hsum_j, hblk_y, hDy_j⟩
          rw [ite_eq_left hq_ev, ite_eq_left hhit]
        · rw [ite_eq_right hq]; split_ifs <;> norm_num)
      (fun _ _ _ => by split_ifs <;> norm_num)
  have hterm1 : c1 * ((T * (C_max + 1) : ℕ) : ℝ) * (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ)) ≤
      4 * c1 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) :=
    p5_pref_term1_alg hc1 (by omega) (by omega) (by omega) hM1 rfl hMgap_dx hMgap_Dy
  have hterm2 : c1 * (((d_x + 1) * T : ℕ) : ℝ) * Real.exp (-((L₂ : ℝ) ^ 2)) ≤
      c1 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := by
    have h3dx := black_pointVal2P5_three_lt_seven_k (by omega : 1 ≤ k_x) (Nat.sub_le _ _) hξ (l := l_x)
    have h4ks : 4 * k_s < 2 ^ L₂ := by
      have h := Nat.mul_lt_mul_of_pos_left hk_lt_log (by decide : 0 < 4)
      rwa [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show 2 + (Nat.log 2 k_s + 1) = L₂ by omega] at h
    have hdx_le : d_x + 1 ≤ 2 ^ L₂ := by omega
    have hT_le : T ≤ 2 ^ L₂ := by
      rcases hM2 with rfl | _
      · dsimp [T]; rw [hC_eq]; have := eight_mul_le_two_pow (by omega : 10 ≤ L₂); omega
      · have hT_le_dx : T ≤ d_x := by
          calc C_max * M_gap = 1 * (C_max * M_gap) := (one_mul _).symm
            _ ≤ (2 * S_log) * (C_max * M_gap) := Nat.mul_le_mul_right _ (by omega)
            _ = 2 * C_max * S_log * M_gap := by ring
            _ ≤ Nat.sqrt d_x := hMgap_dx
            _ ≤ d_x := Nat.sqrt_le_self d_x
        omega
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mul_le_mul hdx_le hT_le).trans_eq (by rw [← pow_add, two_mul])) hc1.le) (Real.exp_pos _).le
  exact (hmono.trans h710).trans (add_le_add hterm1 hterm2)

private theorem p5_expect_union_four {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1) {m : ℕ}
    (P₁ P₂ P₃ P₄ P : List ℕ → Prop)
    (himp : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → P cs → P₁ cs ∨ P₂ cs ∨ P₃ cs ∨ P₄ cs) :
    geomPairTupleExpectQ0 q₀ m (fun cs => if P cs then (1 : ℝ) else 0) ≤
      geomPairTupleExpectQ0 q₀ m (fun cs => if P₁ cs then (1 : ℝ) else 0) +
      geomPairTupleExpectQ0 q₀ m (fun cs => if P₂ cs then (1 : ℝ) else 0) +
      geomPairTupleExpectQ0 q₀ m (fun cs => if P₃ cs then (1 : ℝ) else 0) +
      geomPairTupleExpectQ0 q₀ m (fun cs => if P₄ cs then (1 : ℝ) else 0) := by
  have h01 : ∀ Q : List ℕ → Prop, ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
      (0 : ℝ) ≤ (if Q cs then 1 else 0) ∧ (if Q cs then (1 : ℝ) else 0) ≤ 1 := fun _ _ _ _ => by split_ifs <;> constructor <;> norm_num
  have hmono := geomPairTupleExpectQ0_mono_of_bd hq0 hq1 m 4
    (G₁ := fun cs => if P cs then (1 : ℝ) else 0)
    (G₂ := fun cs => ((if P₁ cs then (1 : ℝ) else 0) + (if P₂ cs then 1 else 0)) +
      ((if P₃ cs then (1 : ℝ) else 0) + (if P₄ cs then 1 else 0)))
    (fun _ _ _ => by split_ifs <;> norm_num)
    (fun cs hl h2 => by
      by_cases hp : P cs
      · rw [ite_eq_left hp]
        rcases himp cs hl h2 hp with h | h | h | h
        · rw [ite_eq_left h]; split_ifs <;> norm_num
        · rw [ite_eq_left h]; split_ifs <;> norm_num
        · rw [ite_eq_left h]; split_ifs <;> norm_num
        · rw [ite_eq_left h]; split_ifs <;> norm_num
      · rw [ite_eq_right hp]; split_ifs <;> norm_num)
    (fun _ _ _ => by split_ifs <;> norm_num)
  have h12 := geomPairTupleExpectQ0_add_of_bd hq0 hq1 m 1 _ _ (h01 P₁) (h01 P₂)
  have h34 := geomPairTupleExpectQ0_add_of_bd hq0 hq1 m 1 _ _ (h01 P₃) (h01 P₄)
  have h1234 := geomPairTupleExpectQ0_add_of_bd hq0 hq1 m 2
    (fun cs => (if P₁ cs then (1 : ℝ) else 0) + (if P₂ cs then 1 else 0))
    (fun cs => (if P₃ cs then (1 : ℝ) else 0) + (if P₄ cs then 1 else 0))
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
  linarith

private lemma p5_stage_white_lt_imp_four {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512)
    {N t_s L₀ m_s k_s R_stage B_skip C_max S_log L₂ u_star K_ep B : ℕ}
    {ξ : ZMod (5 ^ N)} (hξ : ¬ 5 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s)
    (_hR1 : 1 ≤ R_stage) (_hB1 : 1 ≤ B_skip)
    (hL2_eq : L₂ = Nat.log 2 k_s + 3) (hL2_big : 1000 ≤ L₂)
    (hC_eq : C_max = 8 * L₂) (hS_ge : 5 ≤ S_log)
    (hKep_eq : K_ep = 4 + 4 * R_stage + B_skip) (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hu_gt : 32 * K_ep < u_star ^ 2)
    (hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200)
    (hdev_thresh : (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 6) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100)
    {cs : List ℕ} (hlen : cs.length = m_s) (h2 : ∀ c ∈ cs, 2 ≤ c)
    (hwc : whiteCountP5 N t_s L₀ ξ cs < R_stage) :
    (∃ c ∈ cs, C_max < c) ∨
      (¬ SubintervalGoodQ0 q₀ L₂ m_s cs) ∨
      (whiteCountP5 N t_s L₀ ξ cs < R_stage ∧ 2 + 2 * R_stage + B_skip ≤ triangleExitCountP5 N t_s L₀ ξ cs) ∨
      (∃ idx ∈ (Finset.range K_ep ×ˢ Finset.range K_ep) ×ˢ (Finset.range L₂ ×ˢ Finset.range L₂),
        PairBadCondP5 q₀ N t_s L₀ m_s C_max S_log L₂ K_ep B ξ idx.1.1 idx.1.2 (2 ^ idx.2.1) (2 ^ idx.2.2) cs) := by
  have hk_lt_log : k_s < 2 ^ (Nat.log 2 k_s + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k_s
  by_cases hsm : HasSmallJumps C_max cs
  swap
  · left; simp only [HasSmallJumps, not_forall, not_le] at hsm; rcases hsm with ⟨c, hc, hlt⟩; exact ⟨c, hc, hlt⟩
  by_cases hsg : SubintervalGoodQ0 q₀ L₂ m_s cs
  swap; · right; left; exact hsg
  by_cases htri : 2 + 2 * R_stage + B_skip ≤ triangleExitCountP5 N t_s L₀ ξ cs
  · right; right; left; exact ⟨hwc, htri⟩
  right; right; right
  rcases stage_pigeonhole_good_pair_p5 hlo hhi hξ hlen h2 hkt hms_eq hk_big (by omega) (by omega) (by omega)
    hwc (Nat.lt_of_not_ge htri) hsm hsg K_ep B hKep_eq hB_eq hu_gt hm_thresh hdev_thresh with
    ⟨x, y, hxy, hy_ec, hec_K, hgood⟩
  set g := epochGapP5 N t_s L₀ C_max ξ cs x y
  have hg_pos : 1 ≤ g := Nat.le_add_left 1 _
  have hg_ks : g ≤ k_s := by
    have hsy_sum : (cs.take (epochStartStepP5 N t_s L₀ ξ cs y)).sum ≤ cs.sum := by
      conv_rhs => rw [← List.take_append_drop (epochStartStepP5 N t_s L₀ ξ cs y) cs]
      rw [List.sum_append]; omega
    have hcs_sum : cs.sum ≤ 3 * k_s := by
      have hda := subinterval_dev_all_q0 hlo hhi hsm hsg (Nat.zero_le m_s) le_rfl
      simp only [List.drop_zero, Nat.sub_zero] at hda; rw [List.take_of_length_le hlen.le] at hda
      have hsum_r : (cs.sum : ℝ) ≤ ((3 * k_s : ℕ) : ℝ) := by
        have := (abs_le.mp hda).2; have hμ := (mu2_bounds_p5 hlo hhi).2
        have hm_r : (200 : ℝ) * (m_s : ℝ) ≤ 99 * (k_s : ℝ) := by exact_mod_cast (by omega : 200 * m_s ≤ 99 * k_s)
        have hk_r : (20000 : ℝ) ≤ (k_s : ℝ) := by exact_mod_cast hk_big
        have h3_eq : ((3 * k_s : ℕ) : ℝ) = 3 * (k_s : ℝ) := by push_cast; ring
        rw [h3_eq]; nlinarith
      exact_mod_cast hsum_r
    set num := L₀ + 2 + (cs.take (epochStartStepP5 N t_s L₀ ξ cs y)).sum - epochWallP5 N t_s L₀ ξ cs x
    have hnum_le : num ≤ 3 * k_s := by
      have hwx : epochWallP5 N t_s L₀ ξ cs x = L₀ + 2 + (cs.take (epochStartStepP5 N t_s L₀ ξ cs x)).sum + epochWidthP5 N t_s L₀ ξ cs x := rfl
      dsimp [num]; rw [hwx]; omega
    change num / C_max + 1 ≤ k_s
    have hdiv : num / C_max < k_s := (Nat.div_lt_iff_lt_mul (by omega : 0 < C_max)).mpr (by rw [mul_comm]; nlinarith [show 4 ≤ C_max by omega])
    exact Nat.succ_le_of_lt hdiv
  set b_g := Nat.log 2 g; set a_gap := if g ≤ 2 ^ b_g then b_g else b_g + 1
  have ha_gap_lt : a_gap < L₂ := by
    have hlog : b_g ≤ Nat.log 2 k_s := Nat.log_mono_right (b := 2) hg_ks
    dsimp [a_gap]; split_ifs <;> omega
  have hg_le_M : g ≤ 2 ^ a_gap := by dsimp [a_gap]; split_ifs with h <;> [exact h; exact (Nat.lt_pow_succ_log_self (by decide) g).le]
  have hM_lt : 2 ^ a_gap = 1 ∨ 2 ^ a_gap < 2 * g := by
    have hp := Nat.pow_log_le_self 2 (by omega : g ≠ 0)
    dsimp [a_gap]; split_ifs with h
    · rw [le_antisymm hp h]; by_cases hg1 : g = 1 <;> [exact Or.inl hg1; exact Or.inr (by omega)]
    · rw [pow_succ']; exact Or.inr (by omega)
  set sy := epochStartStepP5 N t_s L₀ ξ cs y
  have h3wy := black_pointVal2P5_three_lt_seven_k (by have := (epochStartStepP5_spec hy_ec).1; omega : 1 ≤ N - (t_s + 2 * sy))
    (Nat.sub_le _ _) hξ (l := L₀ + 2 + (cs.take sy).sum)
  have hwy_lt : epochWidthP5 N t_s L₀ ξ cs y < 2 ^ L₂ := by
    have h4k : 4 * k_s < 2 ^ L₂ := by
      have h := Nat.mul_lt_mul_of_pos_left hk_lt_log (by decide : 0 < 4)
      rwa [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show 2 + (Nat.log 2 k_s + 1) = L₂ by omega] at h
    change pointVal2P5 N (N - (t_s + 2 * sy)) (L₀ + 2 + (cs.take sy).sum) ξ < 2 ^ L₂; omega
  have hwy_pos : 1 ≤ epochWidthP5 N t_s L₀ ξ cs y :=
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) (by omega : 0 < C_max)) (by omega : 0 < S_log)) hg_pos).trans_le hgood.2.2.2
  set a_y := Nat.log 2 (epochWidthP5 N t_s L₀ ξ cs y)
  have ha_y_lt : a_y < L₂ := by
    by_contra hnot
    have h1 : 2 ^ L₂ ≤ 2 ^ a_y := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : L₂ ≤ a_y)
    have h2 : 2 ^ a_y ≤ epochWidthP5 N t_s L₀ ξ cs y := Nat.pow_log_le_self 2 (by omega : epochWidthP5 N t_s L₀ ξ cs y ≠ 0)
    omega
  exact ⟨((x, y), (a_gap, a_y)),
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (lt_trans hxy hy_ec) hec_K), Finset.mem_range.mpr (lt_of_lt_of_le hy_ec hec_K)⟩,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha_gap_lt, Finset.mem_range.mpr ha_y_lt⟩⟩,
    hxy, hy_ec, hec_K, hsm, hsg, hgood, Nat.one_le_pow a_gap 2 (by decide), hg_le_M, hM_lt,
    Nat.pow_log_le_self 2 (by omega), by simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩

/-- **Generalised `p = 5` Section 7 Proposition 7.3 stage white-count probability bound**
    uniformly across `q₀ ∈ [163 / 256, 327 / 512]` with decoupled `S_log`. -/
theorem stage_whiteCount_prob_bound_p5_gen {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512)
    {N t_s L₀ m_s k_s R_stage B_skip C_max S_log L₂ u_star K_ep B : ℕ}
    {ξ : ZMod (5 ^ N)} (hξ : ¬ 5 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s)
    (hR1 : 1 ≤ R_stage) (hB1 : 1 ≤ B_skip)
    (hL2_eq : L₂ = Nat.log 2 k_s + 3) (hL2_big : max 1000 (kc710P5 q₀ hlo hhi) ≤ L₂)
    (hC_eq : C_max = 8 * L₂) (hS_ge : max 5 (kc710P5 q₀ hlo hhi) ≤ S_log)
    (hKep_eq : K_ep = 4 + 4 * R_stage + B_skip) (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hu_gt : 32 * K_ep < u_star ^ 2)
    (hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200)
    (hdev_thresh : (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 6) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100) :
    geomPairTupleExpectQ0 q₀ m_s
        (fun cs => if whiteCountP5 N t_s L₀ ξ cs < R_stage then (1 : ℝ) else 0) ≤
      (m_s : ℝ) * (7 * (4 / 5 : ℝ) ^ C_max) +
        2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 1280) +
        (1 / 2 : ℝ) ^ B_skip +
        (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
          (4 * c1_710P5 q₀ hlo hhi * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
            c1_710P5 q₀ hlo hhi * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) := by
  have hq0 : 0 ≤ q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  have hk_lt_log : k_s < 2 ^ (Nat.log 2 k_s + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k_s
  have hkt_N : t_s + 2 * m_s + 11 ≤ N := by omega
  let Idx := (Finset.range K_ep ×ˢ Finset.range K_ep) ×ˢ (Finset.range L₂ ×ˢ Finset.range L₂)
  let P₁ : List ℕ → Prop := fun cs => ∃ c ∈ cs, C_max < c
  let P₂ : List ℕ → Prop := fun cs => ¬ SubintervalGoodQ0 q₀ L₂ m_s cs
  let P₃ : List ℕ → Prop := fun cs => whiteCountP5 N t_s L₀ ξ cs < R_stage ∧ 2 + 2 * R_stage + B_skip ≤ triangleExitCountP5 N t_s L₀ ξ cs
  let PairEv : (ℕ × ℕ) × (ℕ × ℕ) → List ℕ → Prop := fun idx cs =>
    PairBadCondP5 q₀ N t_s L₀ m_s C_max S_log L₂ K_ep B ξ idx.1.1 idx.1.2 (2 ^ idx.2.1) (2 ^ idx.2.2) cs
  let P₄ : List ℕ → Prop := fun cs => ∃ idx ∈ Idx, PairEv idx cs
  have himp : ∀ cs, cs.length = m_s → (∀ c ∈ cs, 2 ≤ c) → whiteCountP5 N t_s L₀ ξ cs < R_stage →
      P₁ cs ∨ P₂ cs ∨ P₃ cs ∨ P₄ cs := fun cs hlen h2 hwc =>
    p5_stage_white_lt_imp_four hlo hhi hξ hkt hms_eq hk_big hR1 hB1 hL2_eq
      ((le_max_left 1000 _).trans hL2_big) hC_eq ((le_max_left 5 _).trans hS_ge)
      hKep_eq hB_eq hu_gt hm_thresh hdev_thresh hlen h2 hwc
  have hsum4 := p5_expect_union_four hq0 hq1 P₁ P₂ P₃ P₄ (fun cs => whiteCountP5 N t_s L₀ ξ cs < R_stage) himp
  have hb1 := geomPairTupleExpectQ0_exists_jump_gt_le hlo hhi m_s C_max
  have hb2 : geomPairTupleExpectQ0 q₀ m_s (fun cs => if P₂ cs then (1 : ℝ) else 0) ≤
      2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 1280) := by
    rw [geomPairTupleExpectQ0_congr_len q₀ m_s _ (fun cs => if SubintervalGoodQ0 q₀ L₂ m_s cs then (0 : ℝ) else 1)
      fun cs _ _ => by by_cases h : SubintervalGoodQ0 q₀ L₂ m_s cs <;> simp [P₂, h]]
    exact geomPairTupleExpectQ0_subinterval_bad_le hlo hhi m_s L₂ (by omega)
  have hb3 := tao_lemma_7_9_p5_vertical hlo hhi N t_s L₀ m_s R_stage (2 + 2 * R_stage + B_skip) B_skip hkt_N le_rfl hξ
  have hb4 : geomPairTupleExpectQ0 q₀ m_s (fun cs => if P₄ cs then (1 : ℝ) else 0) ≤
      (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
        (4 * c1_710P5 q₀ hlo hhi * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
          c1_710P5 q₀ hlo hhi * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) := by
    have hmono := geomPairTupleExpectQ0_mono_of_bd hq0 hq1 m_s (Idx.card + 1 : ℝ)
      (G₁ := fun cs => if P₄ cs then (1 : ℝ) else 0)
      (G₂ := fun cs => ∑ idx ∈ Idx, if PairEv idx cs then (1 : ℝ) else 0)
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun cs _ _ => by
        by_cases hp : P₄ cs
        · rw [ite_eq_left hp]; rcases hp with ⟨idx, hmem, hev⟩
          exact (show (1 : ℝ) ≤ if PairEv idx cs then 1 else 0 by rw [ite_eq_left hev]).trans
            (Finset.single_le_sum (f := fun i => if PairEv i cs then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hmem)
        · rw [ite_eq_right hp]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      (fun _ _ _ => (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> norm_num).trans (by simp))
    have hu := hmono.trans (geomPairTupleExpectQ0_finset_sum_le hq0 hq1 Idx m_s _
      (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num))
    have hterm : ∀ idx ∈ Idx, geomPairTupleExpectQ0 q₀ m_s (fun cs => if PairEv idx cs then (1 : ℝ) else 0) ≤
        4 * c1_710P5 q₀ hlo hhi * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
          c1_710P5 q₀ hlo hhi * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := fun idx _ => by
      have hst := geomPairTupleExpectQ0_prefix_stopping_le hq0 hq1 m_s (isEpochStartAtP5 N t_s L₀ ξ idx.1.1)
        (fun cs => (∀ c ∈ cs, 2 ≤ c) ∧ PairEv idx cs)
        (fun a b ha hb => isEpochStartAtP5_unique N t_s L₀ ξ idx.1.1 a b ha hb)
        (4 * c1_710P5 q₀ hlo hhi * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
          c1_710P5 q₀ hlo hhi * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)))
        (by have := c1_710P5_pos hlo hhi; positivity)
        fun pref hplen _ hst =>
          (geomPairTupleExpectQ0_congr_len q₀ (m_s - pref.length) _ _ fun _ _ _ => by congr 1).trans_le
            (p5_pair_pref_strip_bound hlo hhi hξ hkt hms_eq hk_big hL2_big hC_eq hS_ge (by omega) hB_eq hk_lt_log hL2_eq
              (y := idx.1.2) (M_gap := 2 ^ idx.2.1) (D_y := 2 ^ idx.2.2) hplen hst)
      refine (geomPairTupleExpectQ0_congr_len q₀ m_s _ _ fun cs hl h2 => ?_).trans_le hst
      by_cases hbad : PairEv idx cs
      · have hsp := epochStartStepP5_spec (lt_trans hbad.1 hbad.2.1)
        have hex : ∃ j ≤ m_s, isEpochStartAtP5 N t_s L₀ ξ idx.1.1 (cs.take j) = true := ⟨_, by omega, hsp.2⟩
        rw [ite_eq_left hbad, ite_eq_left ⟨⟨h2, hbad⟩, hex⟩]
      · rw [ite_eq_right hbad, ite_eq_right fun h => hbad h.1.2]
    exact (hu.trans (Finset.sum_le_card_nsmul _ _ _ hterm)).trans_eq (by
      simp only [Idx, Finset.card_product, Finset.card_range, nsmul_eq_mul]; push_cast; ring)
  have hb1' : geomPairTupleExpectQ0 q₀ m_s (fun cs => @ite ℝ (P₁ cs) (Classical.propDecidable (P₁ cs)) 1 0) ≤
      (m_s : ℝ) * (7 * (4 / 5 : ℝ) ^ C_max) :=
    (geomPairTupleExpectQ0_congr_len q₀ m_s _ _ fun cs _ _ => by
      by_cases h : P₁ cs
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]).trans_le hb1
  have hb2' : geomPairTupleExpectQ0 q₀ m_s (fun cs => @ite ℝ (P₂ cs) (Classical.propDecidable (P₂ cs)) 1 0) ≤
      2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 1280) :=
    (geomPairTupleExpectQ0_congr_len q₀ m_s _ _ fun cs _ _ => by
      by_cases h : P₂ cs
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]).trans_le hb2
  have hb3' : geomPairTupleExpectQ0 q₀ m_s (fun cs => @ite ℝ (P₃ cs) (Classical.propDecidable (P₃ cs)) 1 0) ≤
      (1 / 2 : ℝ) ^ B_skip :=
    (geomPairTupleExpectQ0_congr_len q₀ m_s _ _ fun cs _ _ => by
      by_cases h : P₃ cs
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]).trans_le hb3
  have hb4' : geomPairTupleExpectQ0 q₀ m_s (fun cs => @ite ℝ (P₄ cs) (Classical.propDecidable (P₄ cs)) 1 0) ≤
      (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
        (4 * c1_710P5 q₀ hlo hhi * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
          c1_710P5 q₀ hlo hhi * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) :=
    (geomPairTupleExpectQ0_congr_len q₀ m_s _ _ fun cs _ _ => by
      by_cases h : P₄ cs
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]).trans_le hb4
  have hgoal' := hsum4.trans (add_le_add (add_le_add (add_le_add hb1' hb2') hb3') hb4')
  exact (geomPairTupleExpectQ0_congr_len q₀ m_s _ _ fun cs _ _ => by
    by_cases h : whiteCountP5 N t_s L₀ ξ cs < R_stage
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]).trans_le hgoal'

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7P5Prop73.lean | Approved | 2026-12-28 -/
