/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7P5PascalAndPairCore
import CollatzAnalytic.Section7P5TriangleWhiteMoat
import CollatzAnalytic.Section7P5LargeTriangles
import CollatzAnalytic.Section7P5Epoch
import CollatzAnalytic.Section7P5Prop73

/-!
# `CollatzAnalytic.Section7P5SubDoubleExpProp117`

Stage B (7 of 7, principal file) for `SB #729`: unconditional `p = 5` general-`q₀`
sub-doubly-exponential twisted Proposition 1.17 across `q₀ ∈ [163 / 256, 327 / 512]`
(enclosing the twin parameter `p5_twin`) for arbitrary stage divisor `M_div ≥ 16`.

Exports: `stageKDiv_mdiv_lower_bound`,
`tao_twisted_proposition_1_17_p5_subdouble_exp_subgap`,
`tao_twisted_proposition_1_17_p5_general_q0_core`.

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`.
Non-closing Side-A Category `L-A` theorem extending sublinear carry blocks for
`p = 5`, `q₀ ∈ [163 / 256, 327 / 512]`. Zero Bochner integrals authored,
zero `sorryAx`, zero `native_decide`/`Lean.ofReduceBool`, zero `set_option maxHeartbeats`,
and zero legacy hub imports (`ChristoffelCycles`, `NoChristoffelCycles`, `TwoSwapCycles`).
-/

namespace CollatzAnalytic

open scoped BigOperators
open Filter Topology CollatzLean
noncomputable section
open Classical

/-! ## 1. Elementary `M_div` Growth Helpers and `stageKDiv` Lower Bound -/

private theorem p5_pow_4m3_six_le_two_pow {m : ℕ} (hm : 64 ≤ m) : (4 * m + 3) ^ 6 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : 10 ^ 6 * (4 * (m + 1) + 3) ^ 6 ≤ 10 ^ 6 * 2 ^ (m + 1) := calc
      10 ^ 6 * (4 * (m + 1) + 3) ^ 6 = (10 * (4 * (m + 1) + 3)) ^ 6 := by ring
        _ ≤ (11 * (4 * m + 3)) ^ 6 := Nat.pow_le_pow_left (by omega) 6
        _ = 11 ^ 6 * (4 * m + 3) ^ 6 := by ring
        _ ≤ (2 * 10 ^ 6) * (4 * m + 3) ^ 6 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (2 * 10 ^ 6) * 2 ^ m := Nat.mul_le_mul_left _ ih
        _ = 10 ^ 6 * 2 ^ (m + 1) := by rw [pow_succ']; ring
    exact Nat.le_of_mul_le_mul_left hstep (by decide)

private theorem p5_pow_eight_le_two_pow_sub3 {L : ℕ} (hL : 64 ≤ L) : L ^ 8 ≤ 2 ^ (L - 3) := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ L hL ih =>
    have hstep : 12 ^ 8 * (L + 1) ^ 8 ≤ 12 ^ 8 * 2 ^ (L + 1 - 3) := calc
      12 ^ 8 * (L + 1) ^ 8 = (12 * (L + 1)) ^ 8 := by ring
        _ ≤ (13 * L) ^ 8 := Nat.pow_le_pow_left (by omega) 8
        _ = 13 ^ 8 * L ^ 8 := by ring
        _ ≤ (2 * 12 ^ 8) * L ^ 8 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (2 * 12 ^ 8) * 2 ^ (L - 3) := Nat.mul_le_mul_left _ ih
        _ = 12 ^ 8 * 2 ^ ((L - 3) + 1) := by rw [pow_succ']; ring
        _ = 12 ^ 8 * 2 ^ (L + 1 - 3) := by rw [show L + 1 - 3 = (L - 3) + 1 by omega]
    exact Nat.le_of_mul_le_mul_left hstep (by decide)

private theorem p5_cancel_two_pow {a b : ℕ} (hab : a ≤ b) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b = (1 / 2 : ℝ) ^ (b - a) := by
  have hc : (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a = 1 := by rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b
      = (2 : ℝ) ^ a * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (b - a)) := by
          conv_lhs => rw [show b = a + (b - a) by omega]
          rw [pow_add]
    _ = ((2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a) * (1 / 2 : ℝ) ^ (b - a) := by ring
    _ = (1 / 2 : ℝ) ^ (b - a) := by rw [hc, one_mul]

private theorem p5_exp_neg_le_half_pow {x : ℝ} {n : ℕ} (h : (n : ℝ) ≤ x) :
    Real.exp (-x) ≤ (1 / 2 : ℝ) ^ n := by
  have hm1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  calc Real.exp (-x) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-1)) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos (-1)).le hm1 n

/-- Pure-`Nat` and real lower bounds on `stageKDiv 99 200 N (⌊log₂ N / M_div⌋)` for `M_div ≥ 16`. -/
theorem stageKDiv_mdiv_lower_bound {M_div N : ℕ} (hM : 16 ≤ M_div) (hN1 : 1 ≤ N) :
    2 ^ ((M_div - 7) * ((Nat.log 2 N) / M_div)) ≤ stageKDiv 99 200 N ((Nat.log 2 N) / M_div) ∧
    (N : ℝ) ^ (1 - 7 / (M_div : ℝ)) / (2 : ℝ) ^ (M_div - 7) ≤
      (stageKDiv 99 200 N ((Nat.log 2 N) / M_div) : ℝ) := by
  set q : ℕ := (Nat.log 2 N) / M_div
  have hMq : M_div * q = 7 * q + (M_div - 7) * q := by
    rw [← add_mul, show 7 + (M_div - 7) = M_div by omega]
  have h1 : 2 ^ (7 * q) * 2 ^ ((M_div - 7) * q) ≤ 2 ^ (7 * q) * stageKDiv 99 200 N q := by
    rw [← pow_add, ← hMq]
    calc 2 ^ (M_div * q) ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)
      _ ≤ N := Nat.pow_log_le_self 2 (by omega)
      _ ≤ 100 ^ q * stageKDiv 99 200 N q := N_le_hundred_pow_mul_stageKDiv_99_200 N q
      _ ≤ (2 ^ 7) ^ q * stageKDiv 99 200 N q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 100 ≤ 2 ^ 7) q)
      _ = 2 ^ (7 * q) * stageKDiv 99 200 N q := by rw [← pow_mul]
  have hnat : 2 ^ ((M_div - 7) * q) ≤ stageKDiv 99 200 N q :=
    Nat.le_of_mul_le_mul_left h1 (pow_pos (by decide : 0 < 2) (7 * q))
  refine ⟨hnat, ?_⟩
  have hM_pos : (0 : ℝ) < (M_div : ℝ) := by exact_mod_cast (by omega : 0 < M_div)
  have hlog_lt : Nat.log 2 N + 1 ≤ M_div * (q + 1) := by
    have hlt := Nat.lt_div_mul_add (a := Nat.log 2 N) (by omega : 0 < M_div)
    have hq_eq : Nat.log 2 N / M_div * M_div = M_div * q := by dsimp [q]; ring
    have hmul_eq : M_div * (q + 1) = M_div * q + M_div := by ring
    omega
  have hN_lt : (N : ℝ) ≤ (2 : ℝ) ^ (M_div * (q + 1)) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
      (Nat.pow_le_pow_right (by decide) hlog_lt)
  have hexp_eq : 1 - 7 / (M_div : ℝ) = ((M_div - 7 : ℕ) : ℝ) / (M_div : ℝ) := by
    rw [Nat.cast_sub (by omega : 7 ≤ M_div)]; field_simp [hM_pos.ne']; push_cast; ring
  have hNrpow : (N : ℝ) ^ (1 - 7 / (M_div : ℝ)) ≤ (2 : ℝ) ^ ((M_div - 7) * (q + 1)) := calc
    (N : ℝ) ^ (1 - 7 / (M_div : ℝ)) ≤ ((2 : ℝ) ^ (M_div * (q + 1))) ^ (1 - 7 / (M_div : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) hN_lt (by rw [hexp_eq]; positivity)
    _ = (2 : ℝ) ^ (((M_div * (q + 1) : ℕ) : ℝ) * (1 - 7 / (M_div : ℝ))) := by
        rw [← Real.rpow_natCast (2 : ℝ) (M_div * (q + 1)), ← Real.rpow_mul (by norm_num)]
    _ = (2 : ℝ) ^ (((M_div - 7) * (q + 1) : ℕ) : ℝ) := by congr 1; rw [hexp_eq]; push_cast; field_simp [hM_pos.ne']
    _ = (2 : ℝ) ^ ((M_div - 7) * (q + 1)) := Real.rpow_natCast _ _
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (M_div - 7))]
  calc (N : ℝ) ^ (1 - 7 / (M_div : ℝ))
      ≤ (2 : ℝ) ^ (M_div - 7) * (2 : ℝ) ^ ((M_div - 7) * q) := hNrpow.trans_eq (by rw [← pow_add]; congr 1; ring)
    _ ≤ (stageKDiv 99 200 N q : ℝ) * (2 : ℝ) ^ (M_div - 7) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) (by positivity)

/-! ## 2. `p = 5` Stage Supermartingale Product Helpers -/

private theorem not_five_dvd_mul_halfMod5Pow {N s : ℕ} (hN1 : 1 ≤ N) {ξ : ZMod (5 ^ N)}
    (hξ : ¬ 5 ∣ ξ.val) : ¬ 5 ∣ (ξ * (halfMod5Pow N) ^ s).val := by
  have : NeZero (5 ^ N) := neZero_five_pow N
  let φ : ZMod (5 ^ N) →+* ZMod 5 := ZMod.castHom (pow_dvd_pow 5 hN1) (ZMod 5)
  intro h5
  have h0 : φ (ξ * (halfMod5Pow N) ^ s) = 0 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (ξ * (halfMod5Pow N) ^ s)]
    rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff _ 5).mpr h5
  rw [map_mul, map_pow, show φ (halfMod5Pow N) = (3 : ZMod 5) by
    simpa [φ, projMod5Pow, halfMod5Pow] using projMod5Pow_halfMod5Pow N 1 hN1] at h0
  have hinv : (3 : ZMod 5) ^ s * (2 : ZMod 5) ^ s = 1 := by
    rw [← mul_pow]
    have h32 : (3 : ZMod 5) * 2 = 1 := by decide
    rw [h32, one_pow]
  have hxi0 : φ ξ = 0 := calc
    φ ξ = (φ ξ * (3 : ZMod 5) ^ s) * (2 : ZMod 5) ^ s := by rw [mul_assoc, hinv, mul_one]
    _ = 0 := by rw [h0, zero_mul]
  have hval : φ ξ = (ξ.val : ZMod 5) := by conv_lhs => rw [← ZMod.natCast_zmod_val ξ]; exact map_natCast φ ξ.val
  rw [hval] at hxi0; exact hξ ((ZMod.natCast_eq_zero_iff ξ.val 5).mp hxi0)

private theorem whiteCountP5_append (n t L : ℕ) (ξ : ZMod (5 ^ n)) (a b : List ℕ) :
    whiteCountP5 n t L ξ (a ++ b) =
      whiteCountP5 n t L ξ a + whiteCountP5 n (t + 2 * a.length) (L + a.sum) ξ b := by
  induction a generalizing t L with
  | nil => simp [whiteCountP5]
  | cons c a ih =>
    simp only [List.cons_append, List.length_cons, List.sum_cons, whiteCountP5, ih]
    rw [show t + 2 + 2 * a.length = t + 2 * (a.length + 1) by omega,
      show L + c + a.sum = L + (c + a.sum) by omega]; omega

private theorem whiteCountP5_shift_L (n t d L : ℕ) (ξ : ZMod (5 ^ n)) (cs : List ℕ) :
    whiteCountP5 n t (L + d) ξ cs = whiteCountP5 n t L (ξ * (halfMod5Pow n) ^ d) cs := by
  induction cs generalizing t L with
  | nil => rfl
  | cons c cs ih =>
    simp only [whiteCountP5]
    have hpt : isWhiteP5 n (n - t) (L + d + 2) ξ ↔ isWhiteP5 n (n - t) (L + 2) (ξ * (halfMod5Pow n) ^ d) := by
      unfold isWhiteP5; simp only [show ξ * (halfMod5Pow n) ^ d * (halfMod5Pow n) ^ (L + 2) =
        ξ * (halfMod5Pow n) ^ (L + d + 2) by rw [mul_assoc, ← pow_add, show d + (L + 2) = L + d + 2 by omega]]
    rw [propext hpt, show L + d + c = L + c + d by omega, ih]

private def stageFactorP5 (N s L_off : ℕ) (ξ : ZMod (5 ^ N)) (R_stage : ℕ) (W : ℝ) (cs : List ℕ) : ℝ :=
  if whiteCountP5 N (stageTDiv 99 200 N s) L_off ξ cs < R_stage then W else 1 / 2

private def stageProdP5 (N : ℕ) (ξ : ZMod (5 ^ N)) (R_stage : ℕ) (W : ℝ) : ℕ → List ℕ → ℝ
  | 0, _ => 1
  | s + 1, cs =>
    stageProdP5 N ξ R_stage W s (cs.take (stageSumMDiv 99 200 N s)) *
      stageFactorP5 N s (cs.take (stageSumMDiv 99 200 N s)).sum ξ R_stage W (cs.drop (stageSumMDiv 99 200 N s))

private def stageGoodCountP5 (N : ℕ) (ξ : ZMod (5 ^ N)) (R_stage : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | s + 1, cs =>
    stageGoodCountP5 N ξ R_stage s (cs.take (stageSumMDiv 99 200 N s)) +
      if R_stage ≤ whiteCountP5 N (stageTDiv 99 200 N s) (cs.take (stageSumMDiv 99 200 N s)).sum ξ
        (cs.drop (stageSumMDiv 99 200 N s)) then 1 else 0

private theorem stageProdP5_bounds (N : ℕ) (ξ : ZMod (5 ^ N)) (R_stage : ℕ) (W : ℝ) (hW1 : 1 ≤ W)
    (q : ℕ) (cs : List ℕ) : 0 ≤ stageProdP5 N ξ R_stage W q cs ∧ stageProdP5 N ξ R_stage W q cs ≤ W ^ q := by
  induction q generalizing cs with
  | zero => simp [stageProdP5]
  | succ q ih =>
    have ⟨h0, h1⟩ := ih (cs.take (stageSumMDiv 99 200 N q))
    simp only [stageProdP5, stageFactorP5, pow_succ]
    split_ifs <;> exact ⟨mul_nonneg h0 (by linarith), mul_le_mul h1 (by linarith) (by linarith) (pow_nonneg (by linarith) q)⟩

private theorem stageProdP5_eq_pow (N : ℕ) (ξ : ZMod (5 ^ N)) (R_stage : ℕ) (W : ℝ) (q : ℕ) (cs : List ℕ) :
    stageProdP5 N ξ R_stage W q cs =
      W ^ (q - stageGoodCountP5 N ξ R_stage q cs) * (1 / 2 : ℝ) ^ (stageGoodCountP5 N ξ R_stage q cs) ∧
    stageGoodCountP5 N ξ R_stage q cs ≤ q := by
  induction q generalizing cs with
  | zero => simp [stageProdP5, stageGoodCountP5]
  | succ q ih =>
    rcases ih (cs.take (stageSumMDiv 99 200 N q)) with ⟨heq, hle⟩
    simp only [stageProdP5, stageGoodCountP5, stageFactorP5]
    by_cases hw : whiteCountP5 N (stageTDiv 99 200 N q) (cs.take (stageSumMDiv 99 200 N q)).sum ξ
        (cs.drop (stageSumMDiv 99 200 N q)) < R_stage
    · rw [ite_eq_left hw, ite_eq_right (by omega), add_zero, heq,
        show q + 1 - stageGoodCountP5 N ξ R_stage q (cs.take (stageSumMDiv 99 200 N q)) =
          (q - stageGoodCountP5 N ξ R_stage q (cs.take (stageSumMDiv 99 200 N q))) + 1 by omega, pow_succ]
      exact ⟨by ring, by omega⟩
    · rw [ite_eq_right hw, ite_eq_left (by omega), heq,
        show q + 1 - (stageGoodCountP5 N ξ R_stage q (cs.take (stageSumMDiv 99 200 N q)) + 1) =
          q - stageGoodCountP5 N ξ R_stage q (cs.take (stageSumMDiv 99 200 N q)) by omega, pow_succ]
      exact ⟨by ring, by omega⟩

private theorem stageGoodCountP5_mul_R_le_whiteCount (N : ℕ) (ξ : ZMod (5 ^ N)) (R_stage q : ℕ)
    (cs : List ℕ) (hlen : stageSumMDiv 99 200 N q ≤ cs.length) :
    stageGoodCountP5 N ξ R_stage q cs * R_stage ≤ whiteCountP5 N 0 0 ξ cs := by
  induction q generalizing cs with
  | zero => simp [stageGoodCountP5]
  | succ q ih =>
    have hsm : stageSumMDiv 99 200 N q ≤ stageSumMDiv 99 200 N (q + 1) := by simp [stageSumMDiv]
    have htlen : (cs.take (stageSumMDiv 99 200 N q)).length = stageSumMDiv 99 200 N q :=
      List.length_take_of_le (hsm.trans hlen)
    have hih := ih (cs.take (stageSumMDiv 99 200 N q)) (by omega)
    have hsplit : whiteCountP5 N 0 0 ξ cs =
        whiteCountP5 N 0 0 ξ (cs.take (stageSumMDiv 99 200 N q)) +
          whiteCountP5 N (stageTDiv 99 200 N q) (cs.take (stageSumMDiv 99 200 N q)).sum ξ
            (cs.drop (stageSumMDiv 99 200 N q)) := by
      have h := whiteCountP5_append N 0 0 ξ (cs.take (stageSumMDiv 99 200 N q)) (cs.drop (stageSumMDiv 99 200 N q))
      rw [List.take_append_drop, htlen, zero_add, zero_add, ← stageTDiv_eq_two_mul_stageSumMDiv] at h; exact h
    simp only [stageGoodCountP5, add_mul, hsplit]
    split_ifs with hw
    · rw [one_mul]; exact Nat.add_le_add hih hw
    · rw [zero_mul, add_zero]; omega

/-! ## 3. Decoupled `p = 5` Stage Tail Bound and Product Expectation -/

private def p5EMin (kc : ℕ) (c1 : ℝ) (P_exp r : ℕ) : ℕ :=
  max (max 256 (kc + 2)) (max (2 * (P_exp + 10 + Nat.ceil c1)) (24 * (Nat.log 2 r + 2)))

private def p5LCut (kc : ℕ) (c1 : ℝ) (K_ep P_exp r : ℕ) : ℕ :=
  max (max 5120 (max K_ep (Nat.ceil c1 + 2))) (r * p5EMin kc c1 P_exp r)

private theorem p5_stage_prob_rhs_le {m_s k_s L₂ B_skip C_max S_log K_ep P_exp E_S E_q : ℕ} {c1 : ℝ}
    (hc1_pos : 0 < c1) (hms_le : m_s ≤ k_s) (hk_lt : k_s < 2 ^ (Nat.log 2 k_s + 1))
    (hL2_eq : L₂ = Nat.log 2 k_s + 3) (hL2_big : 5120 ≤ L₂) (hC_eq : C_max = 8 * L₂)
    (hS_eq : S_log = 2 ^ E_S) (hEq_eq : E_q = E_S / 4) (hB_eq : B_skip = P_exp + 3)
    (hKep_L2 : K_ep ≤ L₂) (hc1_L2 : Nat.ceil c1 + 1 ≤ L₂) (hL2_6 : L₂ ^ 6 ≤ 2 ^ (2 * E_q))
    (hP_ES : P_exp + 9 + Nat.ceil c1 ≤ E_S / 2) (hP_L2 : P_exp + 6 ≤ L₂) :
    (m_s : ℝ) * (7 * (4 / 5 : ℝ) ^ C_max) + 2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 1280) +
        (1 / 2 : ℝ) ^ B_skip + (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
          (4 * c1 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
            c1 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) ≤ (1 / 2 : ℝ) ^ (P_exp + 1) := by
  have hk_lt_2L2 : k_s < 2 ^ (L₂ - 2) := by rwa [show L₂ - 2 = Nat.log 2 k_s + 1 by omega]
  have hms_lt : (m_s : ℝ) ≤ (2 : ℝ) ^ L₂ := by
    exact_mod_cast le_trans hms_le (le_trans hk_lt_2L2.le (Nat.pow_le_pow_right (by decide) (by omega)))
  have ht1 : (m_s : ℝ) * (7 * (4 / 5 : ℝ) ^ C_max) ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have h45 : (4 / 5 : ℝ) ^ C_max ≤ (1 / 2 : ℝ) ^ (2 * L₂) := by
      rw [hC_eq, show 8 * L₂ = 4 * (2 * L₂) by ring, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have hm7 : (m_s : ℝ) * 7 ≤ (2 : ℝ) ^ (L₂ + 3) :=
      ((mul_le_mul_of_nonneg_right hms_lt (by norm_num)).trans (mul_le_mul_of_nonneg_left (by norm_num : (7 : ℝ) ≤ 8) (by positivity))).trans_eq
        (by rw [pow_add]; norm_num)
    calc (m_s : ℝ) * (7 * (4 / 5 : ℝ) ^ C_max) = ((m_s : ℝ) * 7) * (4 / 5 : ℝ) ^ C_max := by ring
      _ ≤ (2 : ℝ) ^ (L₂ + 3) * (1 / 2 : ℝ) ^ (2 * L₂) := mul_le_mul hm7 h45 (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ (L₂ - 3) := by rw [p5_cancel_two_pow (by omega : L₂ + 3 ≤ 2 * L₂), show 2 * L₂ - (L₂ + 3) = L₂ - 3 by omega]
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have ht2 : 2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 1280) ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have hm2 : 2 * (m_s : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * L₂ + 1) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hms_lt 2) (by norm_num)).trans_eq
        (by rw [← pow_mul, mul_comm L₂ 2, pow_succ'])
    have hexp : Real.exp (-((L₂ : ℝ) ^ 2) / 1280) ≤ (1 / 2 : ℝ) ^ (4 * L₂) := by
      rw [show -((L₂ : ℝ) ^ 2) / 1280 = -((L₂ : ℝ) ^ 2 / 1280) by ring]
      exact p5_exp_neg_le_half_pow (by
        have hL5 : (5120 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast hL2_big
        rw [Nat.cast_mul, Nat.cast_ofNat]; nlinarith)
    calc _ ≤ (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (4 * L₂) := mul_le_mul hm2 hexp (Real.exp_pos _).le (by positivity)
      _ = (1 / 2 : ℝ) ^ (2 * L₂ - 1) := by rw [p5_cancel_two_pow (by omega : 2 * L₂ + 1 ≤ 4 * L₂), show 4 * L₂ - (2 * L₂ + 1) = 2 * L₂ - 1 by omega]
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have ht3 : (1 / 2 : ℝ) ^ B_skip ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by rw [hB_eq]
  have hc1_r : c1 ≤ ((Nat.ceil c1 + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil c1]
  have ht4a : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) ≤ (1 / 2 : ℝ) ^ (P_exp + 4) := by
    have hnum : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1 * ((L₂ : ℝ) * (C_max : ℝ))) ≤
        32 * ((Nat.ceil c1 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6 := by
      rw [hC_eq]; push_cast
      calc _ ≤ (L₂ : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * ((Nat.ceil c1 + 1 : ℕ) : ℝ) * ((L₂ : ℝ) * (8 * (L₂ : ℝ)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hKep_L2) 2) (by positivity))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1_r (by norm_num)) (by positivity)) (by positivity) (by positivity)
        _ = 32 * ((Nat.ceil c1 : ℝ) + 1) * (L₂ : ℝ) ^ 6 := by rw [Nat.cast_add, Nat.cast_one]; ring
    have hnat_bd : 32 * (Nat.ceil c1 + 1) * L₂ ^ 6 * 2 ^ (P_exp + 4) ≤ 2 ^ E_S := calc
      _ = (32 * (Nat.ceil c1 + 1) * 2 ^ (P_exp + 4)) * L₂ ^ 6 := by ring
      _ ≤ (2 ^ 5 * 2 ^ Nat.ceil c1 * 2 ^ (P_exp + 4)) * 2 ^ (2 * E_q) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 32 ≤ 2 ^ 5) (Nat.lt_two_pow_self (n := Nat.ceil c1)))) hL2_6
      _ = 2 ^ (P_exp + 9 + Nat.ceil c1 + 2 * E_q) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ E_S := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul_r : 32 * ((Nat.ceil c1 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6 ≤ (1 / 2 : ℝ) ^ (P_exp + 4) * (S_log : ℝ) := by
      have h1 : (32 * ((Nat.ceil c1 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6) * (2 : ℝ) ^ (P_exp + 4) ≤ (S_log : ℝ) := by rw [hS_eq]; exact_mod_cast hnat_bd
      have hc : (2 : ℝ) ^ (P_exp + 4) * (1 / 2 : ℝ) ^ (P_exp + 4) = 1 := by rw [← mul_pow]; norm_num
      calc _ = ((32 * ((Nat.ceil c1 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6) * (2 : ℝ) ^ (P_exp + 4)) * (1 / 2 : ℝ) ^ (P_exp + 4) := by
              rw [show (32 * ((Nat.ceil c1 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6) * (2 : ℝ) ^ (P_exp + 4) * (1 / 2 : ℝ) ^ (P_exp + 4) =
                (32 * ((Nat.ceil c1 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6) * ((2 : ℝ) ^ (P_exp + 4) * (1 / 2 : ℝ) ^ (P_exp + 4)) by ring, hc, mul_one]
        _ ≤ (S_log : ℝ) * (1 / 2 : ℝ) ^ (P_exp + 4) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (1 / 2 : ℝ) ^ (P_exp + 4) * (S_log : ℝ) := by ring
    rw [show (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) =
      ((K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1 * ((L₂ : ℝ) * (C_max : ℝ)))) / (S_log : ℝ) by ring,
      div_le_iff₀ (by rw [hS_eq]; positivity)]
    exact hnum.trans hmul_r
  have ht4b : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (c1 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) ≤ (1 / 2 : ℝ) ^ (P_exp + 4) := by
    have hKL_c1 : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * c1 ≤ (2 : ℝ) ^ L₂ := by
      have h1 : K_ep ^ 2 * L₂ ^ 2 * (Nat.ceil c1 + 1) ≤ L₂ ^ 8 :=
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hKep_L2 2)) hc1_L2).trans
          ((by ring : L₂ ^ 2 * L₂ ^ 2 * L₂ = L₂ ^ 5) ▸ Nat.pow_le_pow_right (by omega) (by decide))
      have h2 := h1.trans ((p5_pow_eight_le_two_pow_sub3 (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega : L₂ - 3 ≤ L₂)))
      exact (mul_le_mul_of_nonneg_left hc1_r (by positivity)).trans (by exact_mod_cast h2)
    have hexp : Real.exp (-((L₂ : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ (5 * L₂) :=
      p5_exp_neg_le_half_pow (by
        have hL5 : (5 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast (by omega : 5 ≤ L₂)
        rw [Nat.cast_mul, Nat.cast_ofNat]; nlinarith)
    calc _ = (((K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * c1) * (2 : ℝ) ^ (2 * L₂)) * Real.exp (-((L₂ : ℝ) ^ 2)) := by ring
      _ ≤ ((2 : ℝ) ^ L₂ * (2 : ℝ) ^ (2 * L₂)) * (1 / 2 : ℝ) ^ (5 * L₂) := mul_le_mul (mul_le_mul_of_nonneg_right hKL_c1 (by positivity)) hexp (Real.exp_pos _).le (by positivity)
      _ = (2 : ℝ) ^ (3 * L₂) * (1 / 2 : ℝ) ^ (5 * L₂) := by rw [← pow_add, show L₂ + 2 * L₂ = 3 * L₂ by omega]
      _ = (1 / 2 : ℝ) ^ (2 * L₂) := by rw [p5_cancel_two_pow (by omega : 3 * L₂ ≤ 5 * L₂), show 5 * L₂ - 3 * L₂ = 2 * L₂ by omega]
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 4) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have ht4 : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
      c1 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    rw [mul_add]; have hs : (1 / 2 : ℝ) ^ (P_exp + 4) + (1 / 2 : ℝ) ^ (P_exp + 4) = (1 / 2 : ℝ) ^ (P_exp + 3) := by
      rw [show P_exp + 4 = (P_exp + 3) + 1 by omega, pow_succ']; norm_num; ring
    linarith
  have hs4 : 4 * ((1 / 2 : ℝ) ^ (P_exp + 3)) = (1 / 2 : ℝ) ^ (P_exp + 1) := by
    rw [show P_exp + 3 = (P_exp + 1) + 2 by omega, pow_add]; norm_num; ring
  linarith

private theorem p5_stage_whiteCount_le_inv_two_pow {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512)
    {N t_s L₀ m_s k_s R_stage P_exp : ℕ} {ξ : ZMod (5 ^ N)} (hξ : ¬ 5 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hR1 : 1 ≤ R_stage)
    (hL_cut : let B_skip := P_exp + 3; let K_ep := 4 + 4 * R_stage + B_skip;
      let r := 4 * (Nat.sqrt (32 * K_ep) + 2);
      p5LCut (kc710P5 q₀ hlo hhi) (c1_710P5 q₀ hlo hhi) K_ep P_exp r ≤ Nat.log 2 k_s + 3) :
    geomPairTupleExpectQ0 q₀ m_s (fun cs => if whiteCountP5 N t_s L₀ ξ cs < R_stage then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ (P_exp + 1) := by
  set kc := kc710P5 q₀ hlo hhi; set c1 := c1_710P5 q₀ hlo hhi
  let L₂ : ℕ := Nat.log 2 k_s + 3; let B_skip : ℕ := P_exp + 3
  let K_ep : ℕ := 4 + 4 * R_stage + B_skip; let u_star : ℕ := Nat.sqrt (32 * K_ep) + 1
  let r : ℕ := 4 * (u_star + 1); let E_S : ℕ := L₂ / r; let E_q : ℕ := E_S / 4
  let C_max : ℕ := 8 * L₂; let S_log : ℕ := 2 ^ E_S; let B : ℕ := 16 * K_ep * C_max * S_log
  have hL_cut' : p5LCut kc c1 K_ep P_exp r ≤ L₂ := by dsimp only [L₂, B_skip, K_ep, r, u_star, kc, c1] at hL_cut ⊢; exact hL_cut
  have hcut1 : max 5120 (max K_ep (Nat.ceil c1 + 2)) ≤ L₂ := (le_max_left _ _).trans hL_cut'
  have hcut2 : r * p5EMin kc c1 P_exp r ≤ L₂ := (le_max_right _ _).trans hL_cut'
  have hL2_5120 : 5120 ≤ L₂ := (le_max_left _ _).trans hcut1
  have hKep_L2 : K_ep ≤ L₂ := (le_max_left _ _).trans ((le_max_right _ _).trans hcut1)
  have hc1_L2 : Nat.ceil c1 + 1 ≤ L₂ := by have := (le_max_right _ _).trans ((le_max_right _ _).trans hcut1); omega
  have hES_ge : p5EMin kc c1 P_exp r ≤ E_S := (Nat.le_div_iff_mul_le (by dsimp [r]; omega)).mpr (by rw [mul_comm]; exact hcut2)
  have hES_256 : 256 ≤ E_S := (le_max_left _ _).trans ((le_max_left _ _).trans hES_ge)
  have hES_kc : kc + 2 ≤ E_S := (le_max_right _ _).trans ((le_max_left _ _).trans hES_ge)
  have hES_P : 2 * (P_exp + 10 + Nat.ceil c1) ≤ E_S := (le_max_left _ _).trans ((le_max_right _ _).trans hES_ge)
  have hES_r : 24 * (Nat.log 2 r + 2) ≤ E_S := (le_max_right _ _).trans ((le_max_right _ _).trans hES_ge)
  have hES_le_4Eq : E_S ≤ 4 * E_q + 3 := by dsimp [E_q]; omega
  have hEq_ge_64 : 64 ≤ E_q := by dsimp [E_q]; omega
  have hEq_ge_6r : 6 * (Nat.log 2 r + 2) ≤ E_q := by dsimp [E_q]; omega
  have hS_ge : max 5 kc ≤ S_log := by have := Nat.lt_two_pow_self (n := E_S); omega
  have hL2_kc : max 1000 kc ≤ L₂ := by have := Nat.div_le_self L₂ r; omega
  have hk_ne : k_s ≠ 0 := by intro hk0; subst hk0; simp [L₂] at hL2_5120
  have h2pow_k : 2 ^ (L₂ - 3) ≤ k_s := by change 2 ^ Nat.log 2 k_s ≤ k_s; exact Nat.pow_log_le_self 2 hk_ne
  have hpow8_k : L₂ ^ 8 ≤ k_s := (p5_pow_eight_le_two_pow_sub3 (by omega)).trans h2pow_k
  have hk_big : 20000 ≤ k_s := (by decide : 20000 ≤ 5120 ^ 8).trans ((Nat.pow_le_pow_left hL2_5120 8).trans hpow8_k)
  have hL2_6 : L₂ ^ 6 ≤ 2 ^ (2 * E_q) := by
    have hES6 := (Nat.pow_le_pow_left hES_le_4Eq 6).trans (p5_pow_4m3_six_le_two_pow hEq_ge_64)
    have h2r_lt : 2 * r ≤ 2 ^ (Nat.log 2 r + 2) := by
      have h2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r) (by decide : 0 < 2)
      have h2' : 2 * r < 2 ^ (Nat.log 2 r + 2) := by rwa [← pow_succ'] at h2
      exact h2'.le
    have h2r6 : (2 * r) ^ 6 ≤ 2 ^ E_q :=
      ((Nat.pow_le_pow_left h2r_lt 6).trans_eq (by rw [← pow_mul, mul_comm])).trans (Nat.pow_le_pow_right (by decide) hEq_ge_6r)
    have hL2_lt : L₂ ≤ 2 * r * E_S := by
      have h1 := Nat.lt_div_mul_add (a := L₂) (by dsimp [r]; omega : 0 < r)
      exact (show L₂ ≤ r * (E_S + 1) by dsimp [E_S]; linarith).trans ((Nat.mul_le_mul_left r (by omega : E_S + 1 ≤ 2 * E_S)).trans_eq (by ring))
    exact ((Nat.pow_le_pow_left hL2_lt 6).trans_eq (by ring : (2 * r * E_S) ^ 6 = (2 * r) ^ 6 * E_S ^ 6)).trans
      ((Nat.mul_le_mul h2r6 hES6).trans_eq (by rw [← pow_add, two_mul]))
  have hL2_3 : L₂ ^ 3 ≤ 2 ^ E_q := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (((by ring : (L₂ ^ 3) ^ 2 = L₂ ^ 6) ▸ hL2_6).trans_eq (by rw [← pow_mul, mul_comm]))
  have hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200 := by
    have hB_bd : B ≤ 2 ^ (E_q + E_S) :=
      ((by dsimp [B, C_max, S_log]; ring : B = 128 * K_ep * L₂ * 2 ^ E_S) ▸
        Nat.mul_le_mul_right _ (((Nat.mul_le_mul_right L₂ (Nat.mul_le_mul (by omega : 128 ≤ L₂) hKep_L2)).trans_eq (by ring : L₂ * L₂ * L₂ = L₂ ^ 3)).trans hL2_3)).trans_eq (pow_add 2 E_q E_S).symm
    have h20K : 2 ^ 20 * K_ep ≤ 2 ^ E_q :=
      ((Nat.mul_le_mul ((by decide : 2 ^ 20 ≤ 5120 ^ 2).trans (Nat.pow_le_pow_left hL2_5120 2)) hKep_L2).trans_eq (by ring : L₂ ^ 2 * L₂ = L₂ ^ 3)).trans hL2_3
    have htree_sq : (treeThresh B u_star) ^ 2 + 1 ≤ 2 * 2 ^ (2 * (u_star + 1) * (E_q + E_S)) := by
      change (B ^ (u_star + 1)) ^ 2 + 1 ≤ _
      have hle : (B ^ (u_star + 1)) ^ 2 ≤ 2 ^ (2 * (u_star + 1) * (E_q + E_S)) :=
        ((by ring : (B ^ (u_star + 1)) ^ 2 = B ^ (2 * (u_star + 1))) ▸ Nat.pow_le_pow_left hB_bd _).trans_eq (by rw [← pow_mul, mul_comm])
      have := Nat.one_le_pow (2 * (u_star + 1) * (E_q + E_S)) 2 (by decide); omega
    have hexp_le : 1 + E_q + 2 * (u_star + 1) * (E_q + E_S) ≤ L₂ - 3 := by
      have hres : r * E_S ≤ L₂ := by simpa [mul_comm] using Nat.div_mul_le_self L₂ r
      have heq : 4 * E_q ≤ E_S := Nat.mul_div_le E_S 4
      have hr8 : 8 ≤ r := by dsimp [r, u_star]; omega
      have h2es : 2 * E_S ≤ r * E_S := Nat.mul_le_mul_right E_S (by omega)
      have hmul : 8 * (2 * (u_star + 1) * (E_q + E_S)) = r * (4 * E_q + 4 * E_S) := by dsimp [r]; ring
      have h5 : r * (4 * E_q + 4 * E_S) ≤ 5 * (r * E_S) := (Nat.mul_le_mul_left r (Nat.add_le_add_right heq _)).trans_eq (by ring)
      have h8 : 8 * (1 + E_q + 2 * (u_star + 1) * (E_q + E_S)) ≤ 8 * (L₂ - 3) := by
        calc _ = 8 + 2 * (4 * E_q) + 8 * (2 * (u_star + 1) * (E_q + E_S)) := by ring
          _ ≤ 8 + 2 * E_S + 5 * (r * E_S) := by omega
          _ ≤ 8 + r * E_S + 5 * (r * E_S) := by omega
          _ ≤ 8 + 6 * L₂ := by omega
          _ ≤ 8 * (L₂ - 3) := by omega
      omega
    have hmul_k : 2 ^ 20 * (K_ep * ((treeThresh B u_star) ^ 2 + 1)) ≤ k_s := calc
      _ = (2 ^ 20 * K_ep) * ((treeThresh B u_star) ^ 2 + 1) := by ring
      _ ≤ 2 ^ E_q * (2 * 2 ^ (2 * (u_star + 1) * (E_q + E_S))) := Nat.mul_le_mul h20K htree_sq
      _ = 2 ^ (1 + E_q + 2 * (u_star + 1) * (E_q + E_S)) := by rw [← mul_assoc, mul_comm (2 ^ E_q) 2, ← pow_succ', ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (L₂ - 3) := Nat.pow_le_pow_right (by decide) hexp_le
      _ ≤ k_s := h2pow_k
    omega
  have hdev_thresh : (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 6) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100 := by
    have hsq_nat : 200 * (Nat.sqrt m_s * L₂) ≤ k_s := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by
      have h4L2 : 40000 * L₂ ^ 2 ≤ k_s :=
        ((Nat.mul_le_mul_right (L₂ ^ 2) ((by decide : 40000 ≤ 5120 ^ 6).trans (Nat.pow_le_pow_left hL2_5120 6))).trans_eq
          (by ring : L₂ ^ 6 * L₂ ^ 2 = L₂ ^ 8)).trans hpow8_k
      have hms_sq : (Nat.sqrt m_s) ^ 2 ≤ k_s := by
        have h1 : (Nat.sqrt m_s) ^ 2 ≤ m_s := by simpa [sq] using Nat.sqrt_le m_s
        exact h1.trans (by omega)
      calc (200 * (Nat.sqrt m_s * L₂)) ^ 2 = (Nat.sqrt m_s) ^ 2 * (40000 * L₂ ^ 2) := by ring
        _ ≤ k_s * k_s := Nat.mul_le_mul hms_sq h4L2
        _ = k_s ^ 2 := by ring)
    have hc_nat : 200 * ((C_max + 6) * L₂ ^ 3) ≤ k_s :=
      (((Nat.mul_le_mul_left 200 (Nat.mul_le_mul_right _ (by dsimp [C_max]; omega : C_max + 6 ≤ 12 * L₂))).trans_eq (by ring : 200 * (12 * L₂ * L₂ ^ 3) = 2400 * L₂ ^ 4)).trans
        ((Nat.mul_le_mul_right _ ((by decide : 2400 ≤ 5120 ^ 4).trans (Nat.pow_le_pow_left hL2_5120 4))).trans_eq (by ring : L₂ ^ 4 * L₂ ^ 4 = L₂ ^ 8))).trans hpow8_k
    have hsq_r : (200 : ℝ) * ((Nat.sqrt m_s : ℝ) * (L₂ : ℝ)) ≤ (k_s : ℝ) := by exact_mod_cast hsq_nat
    have hc_r : (200 : ℝ) * ((C_max + 6 : ℝ) * (L₂ : ℝ) ^ 3) ≤ (k_s : ℝ) := by exact_mod_cast hc_nat
    linarith
  exact (stage_whiteCount_prob_bound_p5_gen hlo hhi (L₀ := L₀) hξ hkt hms_eq hk_big hR1 (by dsimp [B_skip]; omega)
      rfl hL2_kc rfl hS_ge rfl rfl (by simpa [u_star, sq] using Nat.lt_succ_sqrt (32 * K_ep)) hm_thresh hdev_thresh).trans
    (p5_stage_prob_rhs_le (c1_710P5_pos hlo hhi) (by omega) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k_s)
      rfl hL2_5120 rfl rfl rfl rfl hKep_L2 hc1_L2 hL2_6
      (by dsimp [c1] at hES_P; omega)
      (by
        have h1 : 4 * R_stage + P_exp + 7 ≤ L₂ := by dsimp [K_ep, B_skip] at hKep_L2; omega
        omega))

private theorem p5_stageProd_expect_le_one {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512)
    {N R_stage P_exp q : ℕ} {ξ : ZMod (5 ^ N)} (hN1 : 1 ≤ N) (hξ : ¬ 5 ∣ ξ.val) (hR1 : 1 ≤ R_stage)
    (hq : ∀ s < q, let B_skip := P_exp + 3; let K_ep := 4 + 4 * R_stage + B_skip;
      let r := 4 * (Nat.sqrt (32 * K_ep) + 2);
      p5LCut (kc710P5 q₀ hlo hhi) (c1_710P5 q₀ hlo hhi) K_ep P_exp r ≤ Nat.log 2 (stageKDiv 99 200 N s) + 3) :
    geomPairTupleExpectQ0 q₀ (stageSumMDiv 99 200 N q) (stageProdP5 N ξ R_stage ((2 : ℝ) ^ P_exp) q) ≤ 1 := by
  have hq0 : 0 ≤ q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  let W : ℝ := (2 : ℝ) ^ P_exp; have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
  induction q with
  | zero => simp only [stageSumMDiv, stageProdP5, geomPairTupleExpectQ0]; exact le_rfl
  | succ q ih =>
    have ih' := ih fun s hs => hq s (Nat.lt_succ_of_lt hs); have hlast := hq q (Nat.lt_succ_self q)
    simp only [stageSumMDiv]
    have happ := geomPairTupleExpectQ0_append_nonneg_mul hq0 hq1 (stageSumMDiv 99 200 N q) (stageMDiv 99 200 N q) (W ^ q) W 1
      (stageProdP5 N ξ R_stage W q) (fun cs₁ cs₂ => stageFactorP5 N q cs₁.sum ξ R_stage W cs₂)
      (fun cs₁ _ _ => stageProdP5_bounds N ξ R_stage W hW1 q cs₁)
      (fun _ _ _ _ _ _ => by dsimp only [stageFactorP5]; split_ifs <;> constructor <;> linarith)
      (fun cs₁ _ _ => by
        have hws : ∀ cs₂, whiteCountP5 N (stageTDiv 99 200 N q) cs₁.sum ξ cs₂ =
            whiteCountP5 N (stageTDiv 99 200 N q) 0 (ξ * (halfMod5Pow N) ^ cs₁.sum) cs₂ := fun cs₂ => by
          simpa using whiteCountP5_shift_L N (stageTDiv 99 200 N q) cs₁.sum 0 ξ cs₂
        have hst := p5_stage_whiteCount_le_inv_two_pow hlo hhi (L₀ := 0)
          (ξ := ξ * (halfMod5Pow N) ^ cs₁.sum) (not_five_dvd_mul_halfMod5Pow hN1 hξ)
          (stageTDiv_add_stageKDiv 99 200 N q (by decide)) rfl hR1 hlast
        have hrewrite : geomPairTupleExpectQ0 q₀ (stageMDiv 99 200 N q) (fun cs₂ => stageFactorP5 N q cs₁.sum ξ R_stage W cs₂) =
            1 / 2 + (W - 1 / 2) * geomPairTupleExpectQ0 q₀ (stageMDiv 99 200 N q) (fun cs₂ =>
              if whiteCountP5 N (stageTDiv 99 200 N q) 0 (ξ * (halfMod5Pow N) ^ cs₁.sum) cs₂ < R_stage then (1 : ℝ) else 0) := by
          rw [geomPairTupleExpectQ0_congr_len q₀ (stageMDiv 99 200 N q) _
            (fun cs₂ => 1 / 2 + (W - 1 / 2) * (if whiteCountP5 N (stageTDiv 99 200 N q) 0 (ξ * (halfMod5Pow N) ^ cs₁.sum) cs₂ < R_stage then (1 : ℝ) else 0))
            fun cs₂ _ _ => by dsimp only [stageFactorP5]; rw [hws cs₂]; split_ifs <;> ring,
            geomPairTupleExpectQ0_add_of_bd hq0 hq1 (stageMDiv 99 200 N q) W (fun _ => (1 / 2 : ℝ)) _
              (fun _ _ _ => ⟨by norm_num, by linarith⟩) (fun _ _ _ => by split_ifs <;> constructor <;> linarith),
            geomPairTupleExpectQ0_const hq0 hq1, geomPairTupleExpectQ0_mul_const]
        rw [hrewrite]
        have hW_eq : W * (1 / 2 : ℝ) ^ (P_exp + 1) = 1 / 2 := by dsimp [W]; rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
        change geomPairTupleExpectQ0 q₀ (stageMDiv 99 200 N q) _ ≤ (1 / 2 : ℝ) ^ (P_exp + 1) at hst
        nlinarith [mul_le_mul_of_nonneg_left hst (by linarith : 0 ≤ W - 1 / 2), show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (P_exp + 1) by positivity])
      (by norm_num)
    exact happ.trans (by linarith)

/-! ## 4. Main `p = 5` General-`q₀` Sub-Doubly-Exponential Twisted Proposition 1.17 -/

private lemma p5_lcut_bound (kc : ℕ) (c1 : ℝ) (M_div K1 A : ℕ) (hA1 : 1 ≤ A) :
    let c_K : ℕ := 64 * M_div * K1 + 4 * M_div + 12
    let c_r : ℝ := 4 * (Real.sqrt (32 * (c_K : ℝ)) + 2)
    let c_r_nat : ℕ := Nat.ceil c_r + 1
    let c_E : ℕ := max (max 256 (kc + 2)) (max (2 * (4 * M_div + 10 + Nat.ceil c1)) (24 * (Nat.log 2 c_r_nat + 4)))
    let c_L : ℝ := max (max 5120 (max (c_K : ℝ) ((Nat.ceil c1 + 2 : ℕ) : ℝ))) (c_r * (c_E : ℝ))
    let R_stage : ℕ := 8 * M_div * K1 * (A + 1) + 1; let P_exp : ℕ := 2 * M_div * (A + 1)
    let B_skip : ℕ := P_exp + 3; let K_ep : ℕ := 4 + 4 * R_stage + B_skip
    let r : ℕ := 4 * (Nat.sqrt (32 * K_ep) + 2)
    (p5LCut kc c1 K_ep P_exp r : ℝ) ≤ c_L * (A : ℝ) ^ ((3 : ℝ) / 2) := by
  intro c_K c_r c_r_nat c_E c_L R_stage P_exp B_skip K_ep r
  have hA_r1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
  have hA32_eq : (A : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt (A : ℝ) * (A : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one (by positivity : (A : ℝ) ≠ 0)]; congr 1; norm_num
  have hA_le_32 : (A : ℝ) ≤ (A : ℝ) ^ ((3 : ℝ) / 2) := by rw [hA32_eq]; exact le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr hA_r1)
  have h1_le_32 : (1 : ℝ) ≤ (A : ℝ) ^ ((3 : ℝ) / 2) := hA_r1.trans hA_le_32
  have hKep_le : K_ep ≤ c_K * A := by
    have hKeq : K_ep = 32 * M_div * K1 * (A + 1) + 2 * M_div * (A + 1) + 11 := by dsimp [K_ep, R_stage, B_skip, P_exp]; ring
    have hceq : c_K * A = 64 * M_div * K1 * A + 4 * M_div * A + 12 * A := by dsimp [c_K]; ring
    nlinarith
  have hr_le : (r : ℝ) ≤ c_r * Real.sqrt (A : ℝ) := by
    have hsq : (Nat.sqrt (32 * K_ep) : ℝ) ≤ Real.sqrt (32 * (c_K : ℝ) * (A : ℝ)) := by
      have hn : (Nat.sqrt (32 * K_ep)) ^ 2 ≤ 32 * c_K * A := by
        have h1 : (Nat.sqrt (32 * K_ep)) ^ 2 ≤ 32 * K_ep := by simpa [sq] using Nat.sqrt_le (32 * K_ep)
        have h2 : 32 * K_ep ≤ 32 * c_K * A :=
          calc 32 * K_ep ≤ 32 * (c_K * A) := Nat.mul_le_mul_left 32 hKep_le
            _ = 32 * c_K * A := by ring
        exact h1.trans h2
      have hn_r : (Nat.sqrt (32 * K_ep) : ℝ) ^ 2 ≤ 32 * (c_K : ℝ) * (A : ℝ) := by exact_mod_cast hn
      exact Real.le_sqrt_of_sq_le hn_r
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 32 * (c_K : ℝ))] at hsq
    have hr_cast : (r : ℝ) = 4 * ((Nat.sqrt (32 * K_ep) : ℝ) + 2) := by dsimp [r]; push_cast; ring
    rw [hr_cast]; dsimp [c_r]; nlinarith [Real.one_le_sqrt.mpr hA_r1]
  have hr_nat : r ≤ c_r_nat * A := by
    have h1 : (r : ℝ) ≤ c_r * (A : ℝ) := hr_le.trans (mul_le_mul_of_nonneg_left (by rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩) (by positivity))
    have h2 : c_r ≤ (c_r_nat : ℝ) := by dsimp [c_r_nat]; push_cast; linarith [Nat.le_ceil c_r]
    exact_mod_cast h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hE_le : p5EMin kc c1 P_exp r ≤ c_E * A := by
    have hlog_r : Nat.log 2 r ≤ Nat.log 2 c_r_nat + 1 + A := by
      have hlt : r < 2 ^ (Nat.log 2 c_r_nat + 1 + A) := by
        rw [pow_add]; exact lt_of_le_of_lt hr_nat (Nat.mul_lt_mul_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) c_r_nat) Nat.lt_two_pow_self.le (by positivity))
      by_contra hnot; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : Nat.log 2 c_r_nat + 1 + A ≤ Nat.log 2 r)
      have := Nat.pow_log_le_self 2 (by dsimp [r]; omega : r ≠ 0); omega
    exact max_le
      (max_le (((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_mul_of_pos_right _ hA1))
        (((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_mul_of_pos_right _ hA1)))
      (max_le ((by dsimp [P_exp]; nlinarith : _ ≤ 2 * (4 * M_div + 10 + Nat.ceil c1) * A).trans (Nat.mul_le_mul_right A ((le_max_left _ _).trans (le_max_right _ _))))
        ((by nlinarith : _ ≤ 24 * (Nat.log 2 c_r_nat + 4) * A).trans (Nat.mul_le_mul_right A ((le_max_right _ _).trans (le_max_right _ _)))))
  have hrE : (r * p5EMin kc c1 P_exp r : ℝ) ≤ c_L * (A : ℝ) ^ ((3 : ℝ) / 2) := calc
    _ ≤ (c_r * Real.sqrt (A : ℝ)) * ((c_E : ℝ) * (A : ℝ)) := mul_le_mul hr_le (by exact_mod_cast hE_le) (by positivity) (by positivity)
    _ = (c_r * (c_E : ℝ)) * (A : ℝ) ^ ((3 : ℝ) / 2) := by rw [hA32_eq]; ring
    _ ≤ c_L * (A : ℝ) ^ ((3 : ℝ) / 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  change ((max (max 5120 (max K_ep (Nat.ceil c1 + 2))) (r * p5EMin kc c1 P_exp r) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_max, Nat.cast_max, Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat]
  exact max_le (max_le
    ((le_mul_of_one_le_right (by norm_num) h1_le_32).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)))
    (max_le (((by exact_mod_cast hKep_le : (K_ep : ℝ) ≤ (c_K : ℝ) * (A : ℝ)).trans (mul_le_mul_of_nonneg_left hA_le_32 (by positivity))).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) (by positivity)))
      ((le_mul_of_one_le_right (by positivity) h1_le_32).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) (by positivity))))) hrE

/-- **Unconditional `p = 5` General-`q₀` Sub-Doubly-Exponential Twisted Proposition 1.17**
    for all `q₀ ∈ [163 / 256, 327 / 512]` (enclosing `p5_twin`) and all `M_div ≥ 16`. -/
theorem tao_twisted_proposition_1_17_p5_subdouble_exp_subgap
    {q₀ : ℝ} (hq_lo : 163 / 256 ≤ q₀) (hq_hi : q₀ ≤ 327 / 512) (M_div : ℕ) (hM : 16 ≤ M_div) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℕ, 1 ≤ A → ∀ N m : ℕ, 1 ≤ N →
      m ≤ N → N - m ≤ stageKDiv 99 200 N ((Nat.log 2 N) / M_div) →
      ∀ ξ : ZMod (5 ^ N), ¬ 5 ∣ ξ.val → ∀ θ : ℝ,
        ‖syracTwistedCharAtP5 q₀ θ N m ξ‖ ≤
          Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2)) * (N : ℝ) ^ (-(A : ℝ)) := by
  have hq0 : 0 < q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  have hβ := whiteBetaP5_pos_lt_one hq0 hq1
  obtain ⟨K_β, hK_β_le⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1.le hβ.2).eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) |>.exists_forall_of_atTop
  let K1 : ℕ := max 1 K_β; have hK1_le : whiteBetaP5 q₀ ^ K1 ≤ 1 / 2 := hK_β_le K1 (le_max_right _ _)
  set kc := kc710P5 q₀ hq_lo hq_hi; set c1 := c1_710P5 q₀ hq_lo hq_hi
  let c_K : ℕ := 64 * M_div * K1 + 4 * M_div + 12; let c_r : ℝ := 4 * (Real.sqrt (32 * (c_K : ℝ)) + 2)
  let c_r_nat : ℕ := Nat.ceil c_r + 1
  let c_E : ℕ := max (max 256 (kc + 2)) (max (2 * (4 * M_div + 10 + Nat.ceil c1)) (24 * (Nat.log 2 c_r_nat + 4)))
  let c_L : ℝ := max (max 5120 (max (c_K : ℝ) ((Nat.ceil c1 + 2 : ℕ) : ℝ))) (c_r * (c_E : ℝ))
  let c₀ : ℝ := (M_div : ℝ) * c_L + 4 * (M_div : ℝ) + 2
  have hcL_pos : 0 < c_L := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨c₀, by dsimp [c₀]; positivity, fun A hA1 N m hN1 _hm hNm ξ hξ θ => ?_⟩
  let R_stage : ℕ := 8 * M_div * K1 * (A + 1) + 1; let P_exp : ℕ := 2 * M_div * (A + 1)
  let B_skip : ℕ := P_exp + 3; let K_ep : ℕ := 4 + 4 * R_stage + B_skip
  let r : ℕ := 4 * (Nat.sqrt (32 * K_ep) + 2); let L_cut : ℕ := p5LCut kc c1 K_ep P_exp r
  let N₀ : ℕ := 2 ^ (M_div * L_cut + 4 * M_div)
  have hL_le_A32 : (L_cut : ℝ) ≤ c_L * (A : ℝ) ^ ((3 : ℝ) / 2) := p5_lcut_bound kc c1 M_div K1 A hA1
  have hCout_le_exp : (2 : ℝ) ^ ((M_div * L_cut + 4 * M_div) * A + 2) ≤ Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2)) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    refine ((pow_le_pow_left₀ (by norm_num) h2e _).trans_eq (by rw [← Real.exp_nat_mul, mul_one])).trans (Real.exp_le_exp.mpr ?_)
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
    have hA1_r : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
    have hA32_mul : (A : ℝ) ^ ((3 : ℝ) / 2) * (A : ℝ) = (A : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_add_one hA_pos.ne']; congr 1; norm_num
    have hA_le_52 : (A : ℝ) ≤ (A : ℝ) ^ ((5 : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hA1_r (by norm_num : (1 : ℝ) ≤ 5 / 2)
    have h1_le_52 : (1 : ℝ) ≤ (A : ℝ) ^ ((5 : ℝ) / 2) := hA1_r.trans hA_le_52
    push_cast
    calc ((M_div : ℝ) * (L_cut : ℝ) + 4 * (M_div : ℝ)) * (A : ℝ) + 2
        ≤ (M_div : ℝ) * (c_L * (A : ℝ) ^ ((3 : ℝ) / 2)) * (A : ℝ) + 4 * (M_div : ℝ) * (A : ℝ) + 2 := by rw [add_mul]; gcongr
      _ = (M_div : ℝ) * c_L * (A : ℝ) ^ ((5 : ℝ) / 2) + 4 * (M_div : ℝ) * (A : ℝ) + 2 := by
            rw [mul_assoc (M_div : ℝ) _ (A : ℝ), mul_assoc c_L _ (A : ℝ), hA32_mul]; ring
      _ ≤ (M_div : ℝ) * c_L * (A : ℝ) ^ ((5 : ℝ) / 2) + 4 * (M_div : ℝ) * (A : ℝ) ^ ((5 : ℝ) / 2) + 2 * (A : ℝ) ^ ((5 : ℝ) / 2) := by
            nlinarith [show (0 : ℝ) ≤ (M_div : ℝ) by positivity]
      _ = c₀ * (A : ℝ) ^ ((5 : ℝ) / 2) := by dsimp [c₀]; ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  by_cases hN_small : N < N₀
  · have hrpow : (1 : ℝ) ≤ (N₀ : ℝ) ^ A * (N : ℝ) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hN_pos _), Real.rpow_natCast]
      exact pow_le_pow_left₀ hN_pos.le (by exact_mod_cast hN_small.le) A
    have hN0_pow : ((N₀ : ℝ) ^ A) ≤ Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2)) := by
      have hN0_eq : (N₀ : ℝ) ^ A = (2 : ℝ) ^ ((M_div * L_cut + 4 * M_div) * A) := by
        dsimp [N₀]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      rw [hN0_eq]
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_right _ 2)).trans hCout_le_exp
    rw [syracTwistedCharAtP5_eq_shift]
    exact ((norm_syracTwistedShiftCharP5_le_one hq0.le hq1 θ N 0 0 m ξ).trans hrpow).trans
      (mul_le_mul_of_nonneg_right hN0_pow (Real.rpow_nonneg hN_pos.le _))
  · have hN_ge : N₀ ≤ N := Nat.not_lt.mp hN_small
    set q : ℕ := (Nat.log 2 N) / M_div
    have hlog_ge : M_div * L_cut + 4 * M_div ≤ Nat.log 2 N := by
      by_contra hnot; have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : Nat.log 2 N + 1 ≤ M_div * L_cut + 4 * M_div); omega
    have hq_ge : 4 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hLcut_le_q : L_cut ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
    have hstage_req : ∀ s < q, L_cut ≤ Nat.log 2 (stageKDiv 99 200 N s) + 3 := fun s hs => by
      have hN_k : 2 ^ (7 * q + L_cut) ≤ 2 ^ (7 * q) * stageKDiv 99 200 N s := by
        have h100 : 100 ^ s ≤ 2 ^ (7 * q) :=
          ((Nat.pow_le_pow_left (by decide : 100 ≤ 2 ^ 7) s).trans_eq (by rw [← pow_mul])).trans
            (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 7 hs.le))
        have h8q : 7 * q + L_cut ≤ Nat.log 2 N := calc
          7 * q + L_cut ≤ 8 * q := by omega
          _ ≤ M_div * q := Nat.mul_le_mul_right q (by omega : 8 ≤ M_div)
          _ ≤ Nat.log 2 N := Nat.mul_div_le (Nat.log 2 N) M_div
        exact (Nat.pow_le_pow_right (by decide) h8q).trans
          ((Nat.pow_log_le_self 2 (by omega)).trans ((N_le_hundred_pow_mul_stageKDiv_99_200 N s).trans (Nat.mul_le_mul_right _ h100)))
      rw [pow_add] at hN_k
      have h2L_k : 2 ^ L_cut ≤ stageKDiv 99 200 N s := Nat.le_of_mul_le_mul_left hN_k (pow_pos (by decide) (7 * q))
      by_contra hnot; have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (stageKDiv 99 200 N s)
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : Nat.log 2 (stageKDiv 99 200 N s) + 1 ≤ L_cut); omega
    let W : ℝ := (2 : ℝ) ^ P_exp; have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
    let m_tot : ℕ := stageSumMDiv 99 200 N q; let rem : ℕ := m - 2 * m_tot
    have hm_tot_le : 2 * m_tot ≤ N := by rw [← stageTDiv_eq_two_mul_stageSumMDiv]; have := stageTDiv_add_stageKDiv 99 200 N q (by decide); omega
    have hm_tot_le_m : 2 * m_tot ≤ m := by have := stageTDiv_add_stageKDiv 99 200 N q (by decide); rw [stageTDiv_eq_two_mul_stageSumMDiv] at this; omega
    let R_total : ℕ := ((q + 1) / 4) * R_stage
    have htri := norm_syracTwistedCharAtP5_shift_le_pair_expect hq0.le hq1 θ N 0 0 m_tot rem R_total (by omega) ξ
    rw [show 2 * m_tot + rem = m by omega] at htri
    have hexp_one := p5_stageProd_expect_le_one hq_lo hq_hi hN1 hξ (by omega) hstage_req
    let E_low : ℕ := A * (Nat.log 2 N + 1)
    have h_Elow_le : E_low ≤ M_div * A * (q + 1) := by
      have hlt := Nat.lt_div_mul_add (a := Nat.log 2 N) (by omega : 0 < M_div)
      have hq_eq : Nat.log 2 N / M_div * M_div = M_div * q := by dsimp [q]; ring
      have hmul_eq : M_div * (q + 1) = M_div * q + M_div := by ring
      exact (Nat.mul_le_mul_left A (by omega : Nat.log 2 N + 1 ≤ M_div * (q + 1))).trans_eq (by ring)
    have hmarkov_mono : geomPairTupleExpectQ0 q₀ m_tot (fun cs => if whiteCountP5 N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
        (1 / 2 : ℝ) ^ E_low * geomPairTupleExpectQ0 q₀ m_tot (stageProdP5 N ξ R_stage W q) := by
      have h1 := geomPairTupleExpectQ0_mono_of_bd hq0.le hq1 m_tot (W ^ q)
        (G₁ := fun cs => if whiteCountP5 N 0 0 ξ cs < R_total then (1 : ℝ) else 0)
        (G₂ := fun cs => (1 / 2 : ℝ) ^ E_low * stageProdP5 N ξ R_stage W q cs)
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun cs hlen _ => by
          by_cases hwc : whiteCountP5 N 0 0 ξ cs < R_total
          · simp only [hwc, ↓reduceIte]
            have hgd := stageGoodCountP5_mul_R_le_whiteCount N ξ R_stage q cs (le_of_eq hlen.symm)
            have hgd_lt : stageGoodCountP5 N ξ R_stage q cs < (q + 1) / 4 := by
              by_contra hnot; have := Nat.mul_le_mul_right R_stage (Nat.not_lt.mp hnot); omega
            set g := stageGoodCountP5 N ξ R_stage q cs
            have hexp_g : E_low + g ≤ P_exp * (q - g) :=
              ((Nat.add_le_add h_Elow_le (by omega : g ≤ q + 1)).trans_eq (by ring)).trans
                ((Nat.mul_le_mul_right _ (by rw [mul_add, mul_one]; omega : M_div * A + 1 ≤ M_div * (A + 1))).trans
                  ((Nat.mul_le_mul_left _ (by omega : q + 1 ≤ 2 * (q - g))).trans_eq (by dsimp [P_exp]; ring)))
            have h2pow : (2 : ℝ) ^ (E_low + g) ≤ (2 : ℝ) ^ (P_exp * (q - g)) := pow_le_pow_right₀ (by norm_num) hexp_g
            rw [(stageProdP5_eq_pow N ξ R_stage W q cs).1,
              show W ^ (q - g) = (2 : ℝ) ^ (P_exp * (q - g)) by dsimp [W]; rw [← pow_mul],
              show (1 / 2 : ℝ) ^ E_low = ((2 : ℝ) ^ E_low)⁻¹ by simp [one_div],
              show (1 / 2 : ℝ) ^ g = ((2 : ℝ) ^ g)⁻¹ by simp [one_div],
              show ((2 : ℝ) ^ E_low)⁻¹ * ((2 : ℝ) ^ (P_exp * (q - g)) * ((2 : ℝ) ^ g)⁻¹) =
                (2 : ℝ) ^ (P_exp * (q - g)) / (2 : ℝ) ^ (E_low + g) by rw [pow_add]; ring]
            exact (one_le_div (by positivity)).mpr h2pow
          · simp only [hwc, ↓reduceIte]; exact mul_nonneg (by positivity) (stageProdP5_bounds N ξ R_stage W hW1 q cs).1)
        (fun cs _ _ => (mul_le_mul_of_nonneg_left (stageProdP5_bounds N ξ R_stage W hW1 q cs).2 (by positivity)).trans
          (mul_le_of_le_one_left (pow_nonneg (by linarith) q) (pow_le_one₀ (by norm_num) (by norm_num))))
      rwa [geomPairTupleExpectQ0_mul_const] at h1
    have hmarkov_le := hmarkov_mono.trans (mul_le_of_le_one_right (by positivity) hexp_one)
    have hkr : K1 * E_low ≤ R_total := calc
      K1 * E_low ≤ K1 * (M_div * A * (8 * ((q + 1) / 4))) := Nat.mul_le_mul_left K1 (h_Elow_le.trans (Nat.mul_le_mul_left _ (by omega : q + 1 ≤ 8 * ((q + 1) / 4))))
      _ = ((q + 1) / 4) * (8 * M_div * K1 * A) := by ring
      _ ≤ R_total := Nat.mul_le_mul_left _ (by dsimp [R_stage]; nlinarith)
    have hbeta_le : whiteBetaP5 q₀ ^ R_total ≤ (1 / 2 : ℝ) ^ E_low :=
      ((pow_le_pow_of_le_one hβ.1.le hβ.2.le hkr).trans_eq (pow_mul _ _ _)).trans (pow_le_pow_left₀ (pow_nonneg hβ.1.le K1) hK1_le E_low)
    have hhalf_rpow : (1 / 2 : ℝ) ^ E_low ≤ (N : ℝ) ^ (-(A : ℝ)) := by
      have h_inv : (1 / 2 : ℝ) ^ (Nat.log 2 N + 1) ≤ (N : ℝ)⁻¹ := by
        rw [show (1 / 2 : ℝ) ^ (Nat.log 2 N + 1) = ((2 : ℝ) ^ (Nat.log 2 N + 1))⁻¹ by simp [one_div]]
        exact inv_anti₀ hN_pos (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) N).le)
      exact ((by dsimp [E_low]; rw [mul_comm, pow_mul] : (1 / 2 : ℝ) ^ E_low = ((1 / 2 : ℝ) ^ (Nat.log 2 N + 1)) ^ A) ▸
        pow_le_pow_left₀ (by positivity) h_inv A).trans_eq (by rw [Real.rpow_neg hN_pos.le, Real.rpow_natCast, inv_pow])
    have h2_le_exp : (2 : ℝ) ≤ Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2)) := by
      have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ ((M_div * L_cut + 4 * M_div) * A + 2) := by
        exact_mod_cast (Nat.le_self_pow (by omega : (M_div * L_cut + 4 * M_div) * A + 2 ≠ 0) 2)
      exact h2n.trans hCout_le_exp
    rw [syracTwistedCharAtP5_eq_shift]
    calc _ ≤ whiteBetaP5 q₀ ^ R_total + geomPairTupleExpectQ0 q₀ m_tot (fun cs => if whiteCountP5 N 0 0 ξ cs < R_total then (1 : ℝ) else 0) := htri
      _ ≤ (N : ℝ) ^ (-(A : ℝ)) + (N : ℝ) ^ (-(A : ℝ)) := add_le_add (hbeta_le.trans hhalf_rpow) (hmarkov_le.trans hhalf_rpow)
      _ = 2 * (N : ℝ) ^ (-(A : ℝ)) := by ring
      _ ≤ Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2)) * (N : ℝ) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_right h2_le_exp (Real.rpow_nonneg hN_pos.le _)

/-- Bundled core package for `SB #729`: unconditional `p = 5` general-`q₀` sub-doubly-exponential
    twisted Proposition 1.17, `stageKDiv_mdiv_lower_bound`, and the `p5_twin` non-vacuity witness
    inside `[163 / 256, 327 / 512]`. -/
theorem tao_twisted_proposition_1_17_p5_general_q0_core :
    (∀ {q₀ : ℝ}, 163 / 256 ≤ q₀ → q₀ ≤ 327 / 512 → ∀ M_div : ℕ, 16 ≤ M_div →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℕ, 1 ≤ A → ∀ N m : ℕ, 1 ≤ N →
        m ≤ N → N - m ≤ stageKDiv 99 200 N ((Nat.log 2 N) / M_div) →
        ∀ ξ : ZMod (5 ^ N), ¬ 5 ∣ ξ.val → ∀ θ : ℝ,
          ‖syracTwistedCharAtP5 q₀ θ N m ξ‖ ≤
            Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2)) * (N : ℝ) ^ (-(A : ℝ))) ∧
    (∀ {M_div N : ℕ}, 16 ≤ M_div → 1 ≤ N →
      2 ^ ((M_div - 7) * ((Nat.log 2 N) / M_div)) ≤ stageKDiv 99 200 N ((Nat.log 2 N) / M_div) ∧
      (N : ℝ) ^ (1 - 7 / (M_div : ℝ)) / (2 : ℝ) ^ (M_div - 7) ≤
        (stageKDiv 99 200 N ((Nat.log 2 N) / M_div) : ℝ)) ∧
    (∃ a_star : ℝ, 0 < a_star ∧ a_star < 1 ∧
      (2 : ℝ) ^ a_star - 1 = (5 : ℝ) ^ (a_star - 1) ∧
      163 / 256 ≤ (2 : ℝ) ^ (-a_star) ∧ (2 : ℝ) ^ (-a_star) ≤ 327 / 512) :=
  ⟨fun hlo hhi M_div hM => tao_twisted_proposition_1_17_p5_subdouble_exp_subgap hlo hhi M_div hM,
   fun hM hN1 => stageKDiv_mdiv_lower_bound hM hN1,
   tao_twisted_proposition_1_17_p5_twin_interval_nonvacuity_witness⟩

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7P5SubDoubleExpProp117.lean | Approved | 2026-12-28 -/
