/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.UnconditionalMinLoud3RatioBase

/-!
# Arbitrary-Node `minLoud3` Ratio Bound & Node Decay Bridge (`#608` Base 3, `0` Axioms)

Generalises `#607` Theorem 3 from the root `(0, 0)` to any alive interior strict-ballot node
`(t₀, m₀)` with `m₀ ≤ v + G` (`8 ≤ G`):
- **Theorem 3B (`unconditional_minLoud3_ratio_bound_from_node`):**
  With `Q := D_3 / (K_a + 2 * G + 37)`, proves
  `log Q ≤ (minLoud3 (L - u) v a t₀ m₀ + 2) * (log (6 * C_BL3) + 2 * log (log (max (8 * M_ratio * Q) 4)))`.
- **Node Decay Bridge (`norm_ballotFourierSum3_node_le_exp`):**
  Combines Theorem 3B with `#607`'s `norm_ballotFourierSum3_le_count_mul_adapt` and
  `ballotAdaptU3Stop_le_lamBal3_pow_minLoud3` to bound
  `‖ballotFourierSum3 (L - u) v a t₀ m₀ (L - t₀)‖ ≤ ballotCount t₀ m₀ (L - t₀) * exp(-(2 * cRatioBL3) * log Q / log log Q)`.
-/

namespace CollatzAnalytic.UnconditionalArbitraryNodeMinLoud3Base

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase
open CollatzAnalytic.ThreeAdicBallotTransferAndForcingBase
open CollatzAnalytic.ThreeAdicBallotSupermartingaleAndStreaksBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
open CollatzAnalytic.UnconditionalMinLoud3RatioBase

/-- **Theorem 3B (`0` Axioms, Arbitrary-Node Ratio-Dependent `minLoud3` Lower Bound):**
For any alive node `(t₀, m₀)` with `t₀ ≤ L - u`, `2 ^ t₀ ≤ 3 ^ m₀`, `8 ≤ G`, `m₀ ≤ v + G`,
`3 ^ (v + D_3 + 11) ≤ 2 ^ (L - u)`, and `(L - u) ≤ M_ratio * D_3`,
`log Q ≤ (minLoud3 (L - u) v a t₀ m₀ + 2) * (log (6 * C_BL3) + 2 * log (log (max (8 * M_ratio * Q) 4)))`
where `Q := D_3 / (K_a + 2 * G + 37)`. -/
theorem unconditional_minLoud3_ratio_bound_from_node
    (L u v a K_a G D_3 t₀ m₀ : ℕ) (M_ratio : ℝ)
    (_hu : u ≤ L) (ht₀_le : t₀ ≤ L - u) (hle₀ : 2 ^ t₀ ≤ 3 ^ m₀)
    (ha_odd : Odd a) (ha3 : ¬ (3 ∣ a)) (ha_lt : a < 3 ^ K_a)
    (hG8 : 8 ≤ G) (hm₀_hi : m₀ ≤ v + G)
    (hD1 : 1 ≤ D_3) (hdepth : 3 ^ (v + D_3 + 11) ≤ 2 ^ (L - u))
    (hMR_pos : 1 ≤ M_ratio) (htD : ((L - u : ℕ) : ℝ) ≤ M_ratio * (D_3 : ℝ)) :
    let Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 2 * (G : ℝ) + 37)
    Real.log Q ≤
      (((minLoud3 (L - u) v a t₀ m₀ : ℕ) : ℝ) + 2) *
        (Real.log (6 * (C_BL3 : ℝ)) + 2 * Real.log (Real.log (max (8 * M_ratio * Q) 4))) := by
  dsimp only
  set t_stop := L - u
  set K_eff : ℕ := K_a + 2 * G
  set Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 2 * (G : ℝ) + 37)
  have hQ_eq : Q = (D_3 : ℝ) / ((K_eff : ℝ) + 37) := by
    dsimp only [Q, K_eff]; push_cast; ring
  by_cases hD5 : 5 ≤ D_3
  swap
  · have hQ_lt1 : Q ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (K_a : ℝ) + 2 * (G : ℝ) + 37)]
      have : (D_3 : ℝ) ≤ 4 := by exact_mod_cast (show D_3 ≤ 4 by omega)
      linarith [Nat.cast_nonneg (α := ℝ) K_a, Nat.cast_nonneg (α := ℝ) G]
    have hlog_np : Real.log Q ≤ 0 := Real.log_nonpos (by positivity) hQ_lt1
    have hrhs_nn : 0 ≤ (((minLoud3 t_stop v a t₀ m₀ : ℕ) : ℝ) + 2) *
        (Real.log (6 * (C_BL3 : ℝ)) + 2 * Real.log (Real.log (max (8 * M_ratio * Q) 4))) := by
      have h1 := log_six_C_BL3_gt_two
      have h2 : 0 ≤ Real.log (Real.log (max (8 * M_ratio * Q) 4)) :=
        Real.log_nonneg (log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (le_max_right _ _)))
      exact mul_nonneg (by positivity) (by linarith)
    linarith
  have hdepth16 : 3 ^ (v + 16) ≤ 2 ^ t_stop :=
    (Nat.pow_le_pow_right (by decide) (by omega : v + 16 ≤ v + D_3 + 11)).trans hdepth
  have hentry : ∃ t₁ m₁ : ℕ, t₁ ≤ t_stop ∧ 2 ^ t₁ ≤ 3 ^ m₁ ∧ v + 5 ≤ m₁ ∧ m₁ ≤ v + G ∧
      minLoud3 t_stop v a t₁ m₁ ≤ minLoud3 t_stop v a t₀ m₀ := by
    by_cases hvm : v + 5 ≤ m₀
    · exact ⟨t₀, m₀, ht₀_le, hle₀, hvm, hm₀_hi, le_rfl⟩
    · have hm8 : m₀ ≤ v + 8 := by omega
      obtain ⟨t₁, m₁, ht₁, hle₁, hvm₁, hm₁8, hml₁⟩ :=
        exists_entry_ge_v5_of_minLoud3 t_stop v a hdepth16 t₀ m₀ ht₀_le hle₀ hm8
      exact ⟨t₁, m₁, ht₁, hle₁, hvm₁, by omega, hml₁⟩
  obtain ⟨t₁, m₁, ht₁_le, hle₁, hvm₁, hm₁_hi, hml₁_le⟩ := hentry
  obtain ⟨t_end, m_end, streaks, hte_le, hte16, hlea, hme, hval, hlen, hbots, hcov⟩ :=
    exists_quiet3_streak_decomp_of_minLoud3 t_stop v a ha3 t₁ m₁ ht₁_le hle₁ hvm₁
  have hD_le_kend : D_3 ≤ m_end + 1 - v := by
    have h2s : 2 ^ t_stop ≤ 2 ^ (t_end + 15) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2m : 2 ^ (t_end + 15) < 3 ^ (m_end + 10) := by
      rw [pow_add, pow_add]
      have h15_10 : 2 ^ 15 < 3 ^ 10 := by decide
      exact (Nat.mul_le_mul_right _ hlea).trans_lt (Nat.mul_lt_mul_of_pos_left h15_10 (by positivity))
    have h3lt : 3 ^ (v + D_3 + 11) < 3 ^ (m_end + 10) := lt_of_le_of_lt (hdepth.trans h2s) h2m
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h3lt
    omega
  set M := minLoud3 t_stop v a t₀ m₀
  have hK_le : K_a ≤ K_eff := by dsimp only [K_eff]; omega
  set F : ℝ := (C_BL3 : ℝ) * (Real.log (max (8 * M_ratio * Q) 4)) ^ 2
  -- Directly telescope with K_eff = K_a + 2 * G so Q uses K_eff + 37!
  have ha_lt_eff : a < 3 ^ K_eff :=
    lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by decide) hK_le)
  have htel_eff := telescope_streaks_BL3 ha_odd ha3 ha_lt_eff hMR_pos htD streaks hval
  dsimp only at htel_eff
  rw [← hQ_eq] at htel_eff
  have hF_ge1 : (1 : ℝ) ≤ F := by
    have hlog4 : (1 : ℝ) ≤ Real.log (max (8 * M_ratio * Q) 4) :=
      log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (le_max_right _ _))
    have hC1 : (1 : ℝ) ≤ (C_BL3 : ℝ) := by unfold C_BL3; norm_num
    dsimp only [F]; nlinarith
  have htop_le : topOfBL3 streaks ≤ m_end + 1 - v := by
    cases streaks with
    | nil => simp [topOfBL3]
    | cons s rs => exact hbots s (List.mem_cons_self ..)
  have hsp_le : spanSumK3 streaks ≤ topOfBL3 streaks := spanSumK3_le_topOfBL3 hval
  have hm1_sub : m₁ + 1 - v ≤ G + 1 := by omega
  have hgap_le : gapBelowBL3 streaks ≤ 8 * M + G + 21 := by
    dsimp only [gapBelowBL3]; omega
  have hlen_pow : (3 * F) ^ streaks.length ≤ (3 * F) ^ (M + 1) :=
    pow_le_pow_right₀ (by linarith) (hlen.trans (Nat.add_le_add_right hml₁_le 1))
  have hD_le_bd : (D_3 : ℝ) ≤ ((K_eff : ℝ) + 37) * (6 * F) ^ (M + 2) := by
    have hsum_bd : (D_3 : ℝ) ≤ (8 * (M : ℝ) + (G : ℝ) + 21) + (topOfBL3 streaks : ℝ) := by
      exact_mod_cast (show D_3 ≤ (8 * M + G + 21) + topOfBL3 streaks by omega)
    have hK_bd : (K_eff : ℝ) + (gapBelowBL3 streaks : ℝ) ≤ (K_eff : ℝ) + 37 + 8 * (M : ℝ) + (G : ℝ) := by
      have : (gapBelowBL3 streaks : ℝ) ≤ 8 * (M : ℝ) + (G : ℝ) + 21 := by exact_mod_cast hgap_le
      linarith
    have hG_le_Keff : (G : ℝ) ≤ (K_eff : ℝ) := by exact_mod_cast (show G ≤ K_eff by dsimp only [K_eff]; omega)
    have hK_bd2 : (K_eff : ℝ) + (gapBelowBL3 streaks : ℝ) ≤
        ((K_eff : ℝ) + 37) * (2 : ℝ) ^ (M + 1) := by
      have hM_le : (M : ℝ) + 1 ≤ (2 : ℝ) ^ (M + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := M + 1)).le
      have hG_r : (gapBelowBL3 streaks : ℝ) ≤ 8 * (M : ℝ) + (G : ℝ) + 21 := by exact_mod_cast hgap_le
      have hstep : 8 * (M : ℝ) + (G : ℝ) + 21 + (K_eff : ℝ) ≤
          2 * (K_eff : ℝ) + 21 + 8 * (M : ℝ) := by linarith
      -- Wait: 2^(M+1) = 2 for M = 0, and 8*M + 21 <= 37 * 2^(M+1) / 2? Check:
      -- For M=0: 2*K_eff + 21 <= 2*(K_eff + 37) = 2*K_eff + 74! YES!
      -- For M>=1: 8*M <= 37*(2^(M+1) - 2) since 37*(4-2)=74 >= 8!
      have hM_pow : 8 * (M : ℝ) ≤ 37 * ((2 : ℝ) ^ (M + 1) - 2) + 53 := by
        have h1 : (M : ℝ) ≤ (2 : ℝ) ^ M - 1 := by
          have : M + 1 ≤ 2 ^ M ∨ M ≤ 2 := by
            by_cases hM : M ≤ 2
            · exact Or.inr hM
            · left
              have : ∀ n : ℕ, 3 ≤ n → n + 1 ≤ 2 ^ n := fun n hn => by
                induction n, hn using Nat.le_induction with
                | base => decide
                | succ n hn ih =>
                    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
                    omega
              exact this M (by omega)
          rcases this with hl | hr
          · have : (M : ℝ) + 1 ≤ (2 : ℝ) ^ M := by exact_mod_cast hl
            linarith
          · interval_cases M <;> norm_num
        have h2M : (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ M := by rw [pow_succ']
        nlinarith only [h1, h2M]
      have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (M + 1) := by
        have : 2 ^ 1 ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast this
      nlinarith only [hG_r, hG_le_Keff, hM_pow, hpow2, show (0 : ℝ) ≤ (K_eff : ℝ) by positivity]
    have h1 : (K_eff : ℝ) + (topOfBL3 streaks : ℝ) ≤
        (3 * F) ^ (M + 1) * (((K_eff : ℝ) + 37) * (2 : ℝ) ^ (M + 1)) :=
      htel_eff.trans (mul_le_mul_of_nonneg_left hK_bd2 (by positivity) |>.trans'
        (by exact mul_le_mul_of_nonneg_right hlen_pow (by positivity)))
    have h2 : (8 * (M : ℝ) + (G : ℝ) + 21) ≤
        (3 * F) ^ (M + 1) * (((K_eff : ℝ) + 37) * (2 : ℝ) ^ (M + 1)) := by
      have hp1 : (1 : ℝ) ≤ (3 * F) ^ (M + 1) := one_le_pow₀ (by linarith)
      have hG_r : (gapBelowBL3 streaks : ℝ) ≤ 8 * (M : ℝ) + (G : ℝ) + 21 := by exact_mod_cast hgap_le
      have hK_bd3 : (8 * (M : ℝ) + (G : ℝ) + 21) ≤ ((K_eff : ℝ) + 37) * (2 : ℝ) ^ (M + 1) := by
        have hM_le : (M : ℝ) + 1 ≤ (2 : ℝ) ^ (M + 1) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := M + 1)).le
        have h2M : (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ M := by rw [pow_succ']
        have hM_sub : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
        have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
        nlinarith only [hG_le_Keff, h2M, hM_sub, hpow1, show (0 : ℝ) ≤ (K_eff : ℝ) by positivity]
      nlinarith only [hp1, hK_bd3]
    have h4 : 2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1) ≤ (6 * F) ^ (M + 2) := by
      have heq : 2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1) = 2 * (6 * F) ^ (M + 1) := by
        rw [mul_assoc, ← mul_pow, show (3 * F) * 2 = 6 * F by ring]
      rw [heq, pow_succ' (6 * F) (M + 1)]
      exact mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 6 * F) (by positivity)
    calc (D_3 : ℝ)
        ≤ (8 * (M : ℝ) + (G : ℝ) + 21) + ((K_eff : ℝ) + (topOfBL3 streaks : ℝ)) := by
            linarith [show (0 : ℝ) ≤ (K_eff : ℝ) by positivity]
      _ ≤ 2 * (3 * F) ^ (M + 1) * (((K_eff : ℝ) + 37) * (2 : ℝ) ^ (M + 1)) := by linarith
      _ = ((K_eff : ℝ) + 37) * (2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1)) := by ring
      _ ≤ ((K_eff : ℝ) + 37) * (6 * F) ^ (M + 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have hdiv_le : Q ≤ (6 * F) ^ (M + 2) := by
    rw [hQ_eq]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hdiv_pos : 0 < Q := div_pos (by exact_mod_cast (by omega : 0 < D_3)) (by positivity)
  have hlog := Real.log_le_log hdiv_pos hdiv_le
  rw [Real.log_pow] at hlog
  have hlog6F : Real.log (6 * F) =
      Real.log (6 * (C_BL3 : ℝ)) + 2 * Real.log (Real.log (max (8 * M_ratio * Q) 4)) := by
    rw [show 6 * F = (6 * (C_BL3 : ℝ)) * (Real.log (max (8 * M_ratio * Q) 4)) ^ 2 by dsimp only [F]; ring,
      Real.log_mul (by unfold C_BL3; norm_num)
        (pow_ne_zero 2 (Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))).ne'),
      Real.log_pow]
    push_cast; ring
  rw [hlog6F] at hlog
  simpa [Nat.cast_add] using hlog

/-- **Arbitrary-Node `3`-Adic Exponential Decay Bridge (`0` Axioms):**
Bounds `‖ballotFourierSum3 (L - u) v a t₀ m₀ (L - t₀)‖` uniformly at any alive node `(t₀, m₀)`
with `m₀ ≤ v + G` (`8 ≤ G`). -/
theorem norm_ballotFourierSum3_node_le_exp
    {L u v a K_a G D_3 t₀ m₀ : ℕ} {M_ratio : ℝ}
    (hu : u ≤ L) (ht₀_le : t₀ ≤ L - u) (hle₀ : 2 ^ t₀ ≤ 3 ^ m₀)
    (ha_odd : Odd a) (ha3 : ¬ (3 ∣ a)) (ha_lt : a < 3 ^ K_a)
    (hG8 : 8 ≤ G) (hm₀_hi : m₀ ≤ v + G)
    (hD5 : 5 ≤ D_3) (hdepth : 3 ^ (v + D_3 + 11) ≤ 2 ^ (L - u))
    (hMR_pos : 1 ≤ M_ratio) (htD : ((L - u : ℕ) : ℝ) ≤ M_ratio * (D_3 : ℝ))
    (hQ_ge : Real.exp (Real.exp 17) ≤ (D_3 : ℝ) / ((K_a : ℝ) + 2 * (G : ℝ) + 37))
    (hMR_le : 8 * M_ratio * ((D_3 : ℝ) / ((K_a : ℝ) + 2 * (G : ℝ) + 37)) ≤
      16 * ((D_3 : ℝ) / ((K_a : ℝ) + 2 * (G : ℝ) + 37)) ^ 2) :
    let Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 2 * (G : ℝ) + 37)
    ‖ballotFourierSum3 (L - u) v a t₀ m₀ (L - t₀)‖ ≤
      (ballotCount t₀ m₀ (L - t₀) : ℝ) *
        Real.exp (-(2 * cRatioBL3) * (Real.log Q / Real.log (Real.log Q))) := by
  dsimp only
  set Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 2 * (G : ℝ) + 37)
  have h1 := norm_ballotFourierSum3_le_count_mul_adapt L (L - u) v a t₀ m₀ hle₀
  have h2 := ballotAdaptU3Stop_le_lamBal3_pow_minLoud3 L (L - u) v a (Nat.sub_le L u) t₀ m₀ hle₀
  have hmb := unconditional_minLoud3_ratio_bound_from_node L u v a K_a G D_3 t₀ m₀ M_ratio
    hu ht₀_le hle₀ ha_odd ha3 ha_lt hG8 hm₀_hi (by omega) hdepth hMR_pos htD
  dsimp only at hmb
  have hden_pos : 0 < Real.log (6 * (C_BL3 : ℝ)) +
      2 * Real.log (Real.log (max (8 * M_ratio * Q) 4)) := by
    have ha1 := log_six_C_BL3_gt_two
    have ha2 : 0 ≤ Real.log (Real.log (max (8 * M_ratio * Q) 4)) :=
      Real.log_nonneg (log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (le_max_right _ _)))
    linarith
  have hm_ge : (1 / 4 : ℝ) * (Real.log Q / Real.log (Real.log Q)) ≤
      ((minLoud3 (L - u) v a t₀ m₀ : ℕ) : ℝ) := by
    have hq := ratio_fn_lower_3_of_sq hQ_ge hMR_pos hMR_le
    have hdiv := (div_le_iff₀ hden_pos).mpr hmb
    linarith
  have hlam_eq : lamBal3 ^ minLoud3 (L - u) v a t₀ m₀ =
      Real.exp (-(Real.log (1 / lamBal3)) * ((minLoud3 (L - u) v a t₀ m₀ : ℕ) : ℝ)) := by
    rw [show -(Real.log (1 / lamBal3)) = Real.log lamBal3 by rw [one_div, Real.log_inv, neg_neg],
      Real.exp_mul, Real.exp_log lamBal3_pos, Real.rpow_natCast]
  have hlog_lam_pos : 0 < Real.log (1 / lamBal3) :=
    Real.log_pos (one_lt_one_div lamBal3_pos lamBal3_lt_one)
  have hpow_le : lamBal3 ^ minLoud3 (L - u) v a t₀ m₀ ≤
      Real.exp (-(2 * cRatioBL3) * (Real.log Q / Real.log (Real.log Q))) := by
    rw [hlam_eq]
    apply Real.exp_le_exp.mpr
    unfold cRatioBL3
    nlinarith only [hlog_lam_pos, hm_ge]
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans hpow_le) (Nat.cast_nonneg _))

end

end CollatzAnalytic.UnconditionalArbitraryNodeMinLoud3Base

/- APAF Bioinformatics | UnconditionalArbitraryNodeMinLoud3Base.lean | Approved | 2026-12-20 -/
