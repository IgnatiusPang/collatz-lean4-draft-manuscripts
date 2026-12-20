/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
import CollatzAnalytic.AdaptiveBallotSupermartingaleBase

/-!
# Truncated Adaptive Strict-Ballot Supermartingale (`#603` Base 1)

Defines the `0`-axiom truncated adaptive `Δ ∈ {2, 3, 4}` supermartingale `ballotAdaptU2Stop`
stopping at depth `t_stop ≤ L_eff ≤ L` on the actual unweighted Collatz strict-ballot tree `C_L`,
together with `ballotAdaptU2Stop_nonneg`, `ballotAdaptU2Stop_le_one`,
`norm_ballotNu_le_ballotAdaptU2Stop`, and `ballotAdaptU2Stop_le_of_depth_bound`.
-/

namespace CollatzAnalytic.TruncatedBallotSupermartingaleBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase

/-! ## 2. Truncated Adaptive Supermartingale `ballotAdaptU2Stop` (`0` Axioms) -/

/-- Truncated adaptive `Δ ∈ {2, 3, 4}` supermartingale stopping at depth `t_stop ≤ L_eff ≤ L`. -/
def ballotAdaptU2Stop (L L_eff t_stop t m r : ℕ) : ℝ :=
  if h : t + 16 ≤ t_stop ∧ t_stop ≤ L_eff ∧ L_eff ≤ L then
    let b := forcedOnes t m
    let t₁ := t + b
    let m₁ := m + b
    let t₂ := t₁ + 2
    let cnt := ballotCount t₁ m₁ (L - t₁)
    let d00 := if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0
    let d01 := ballotCount t₂ (m₁ + 1) (L - t₂)
    let d11 := ballotCount t₂ (m₁ + 2) (L - t₂)
    let c_val := |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) /
      ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|
    ((d00 : ℝ) / (cnt : ℝ)) * ballotAdaptU2Stop L L_eff t_stop t₂ m₁ r +
      (2 * ((d01 : ℝ) / (cnt : ℝ)) * c_val) * ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r +
      ((d11 : ℝ) / (cnt : ℝ)) * ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 2) r
  else 1
termination_by t_stop - t
decreasing_by all_goals omega

lemma ballotAdaptU2Stop_nonneg (L L_eff t_stop t m r : ℕ) :
    0 ≤ ballotAdaptU2Stop L L_eff t_stop t m r := by
  unfold ballotAdaptU2Stop
  split_ifs with h
  · have h0 := ballotAdaptU2Stop_nonneg L L_eff t_stop (t + forcedOnes t m + 2) (m + forcedOnes t m) r
    have h1 := ballotAdaptU2Stop_nonneg L L_eff t_stop (t + forcedOnes t m + 2) (m + forcedOnes t m + 1) r
    have h2 := ballotAdaptU2Stop_nonneg L L_eff t_stop (t + forcedOnes t m + 2) (m + forcedOnes t m + 2) r
    positivity
  · norm_num
termination_by t_stop - t
decreasing_by all_goals omega

lemma ballotAdaptU2Stop_le_one (L L_eff t_stop r t m : ℕ) (hle : 2 ^ t ≤ 3 ^ m) :
    ballotAdaptU2Stop L L_eff t_stop t m r ≤ 1 := by
  unfold ballotAdaptU2Stop
  split_ifs with h
  · dsimp only
    set b := forcedOnes t m
    set t₁ := t + b
    set m₁ := m + b
    set t₂ := t₁ + 2
    have hb := forcedOnes_le_two t m
    have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
    have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
      have h1 : 2 ^ t₂ < 3 ^ (m₁ + 1) := by
        rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
      exact h1.le
    have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) := le_trans hle_m1 (Nat.pow_le_pow_right (by decide) (by omega))
    have ih1 := ballotAdaptU2Stop_le_one L L_eff t_stop r t₂ (m₁ + 1) hle_m1
    have ih2 := ballotAdaptU2Stop_le_one L L_eff t_stop r t₂ (m₁ + 2) hle_m2
    have hcnt_eq : ballotCount t₁ m₁ (L - t₁) =
        (if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0) +
        2 * ballotCount t₂ (m₁ + 1) (L - t₂) +
        ballotCount t₂ (m₁ + 2) (L - t₂) := by
      have hlen : L - t₁ = (L - t₂) + 2 := by omega
      rw [hlen]; exact ballotCount_two_step_interior hint
    have hcnt_pos : (0 : ℝ) < (ballotCount t₁ m₁ (L - t₁) : ℝ) := by
      exact_mod_cast ballotCount_pos_of_ge
        (le_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : t₁ < t₁ + 1)) hint.le))
    have hcos : |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))| ≤ 1 :=
      Real.abs_cos_le_one _
    set w0 : ℝ := ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
    set w1 : ℝ := (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
    set w2 : ℝ := (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
    have hsum_one : w0 + 2 * w1 + w2 = 1 := by
      have hcr : (ballotCount t₁ m₁ (L - t₁) : ℝ) =
          ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) +
          2 * (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) +
          (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) := by exact_mod_cast hcnt_eq
      dsimp only [w0, w1, w2]; field_simp [ne_of_gt hcnt_pos]; linarith
    have hd00_bd : w0 * ballotAdaptU2Stop L L_eff t_stop t₂ m₁ r ≤ w0 := by
      dsimp only [w0]
      split_ifs with ha
      · exact mul_le_of_le_one_right (by positivity)
          (ballotAdaptU2Stop_le_one L L_eff t_stop r t₂ m₁ ha.le)
      · simp
    have hd01_nn : 0 ≤ w1 := by dsimp only [w1]; positivity
    have hd11_nn : 0 ≤ w2 := by dsimp only [w2]; positivity
    have hu1_nn := ballotAdaptU2Stop_nonneg L L_eff t_stop t₂ (m₁ + 1) r
    calc w0 * ballotAdaptU2Stop L L_eff t_stop t₂ m₁ r +
          (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
            ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r +
          w2 * ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 2) r
        ≤ w0 + 2 * w1 * 1 + w2 * 1 := by
            have h1 : (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
                ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r ≤ 2 * w1 * 1 := by
              calc _ ≤ (2 * w1 * 1) * ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) hu1_nn
                _ ≤ 2 * w1 * 1 := mul_le_of_le_one_right (by positivity) ih1
            have h2 : w2 * ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 2) r ≤ w2 * 1 :=
              mul_le_mul_of_nonneg_left ih2 hd11_nn
            linarith
      _ = 1 := by linarith
  · norm_num
termination_by t_stop - t
decreasing_by all_goals omega

/-- **Unified Odd/Even Truncated Actual-Tree Supermartingale Bound (`0` Axioms):**
For `L = L_eff + v`, every alive `(t, m)` obeys
`‖ballotNu t m (L - t) (2^v * 3^{-m} * r)‖ ≤ ballotAdaptU2Stop L L_eff t_stop t m r`. -/
theorem norm_ballotNu_le_ballotAdaptU2Stop (L L_eff t_stop v r : ℕ) (hL : L = L_eff + v)
    (t m : ℕ) (hle : 2 ^ t ≤ 3 ^ m) :
    ‖ballotNu t m (L - t) (((2 ^ v : ℕ) : ZMod (2 ^ (L - t))) *
      ((3 : ZMod (2 ^ (L - t)))⁻¹ ^ m * (r : ZMod (2 ^ (L - t)))))‖ ≤
    ballotAdaptU2Stop L L_eff t_stop t m r := by
  unfold ballotAdaptU2Stop
  split_ifs with h
  · dsimp only
    set b := forcedOnes t m
    set t₁ := t + b
    set m₁ := m + b
    set t₂ := t₁ + 2
    have hb := forcedOnes_le_two t m
    have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
    have hnb : L - t - b = L - t₁ := by omega
    obtain ⟨_, hnu_f⟩ := norm_ballotNu_forced_step (v := v) hle r (n := L - t) (by omega)
    rw [hnb] at hnu_f
    rw [hnu_f]
    have hlen : L - t₁ = (L - t₂) + 2 := by omega
    set n0 : ℕ := L - t₂
    set r_cur : ZMod (2 ^ (n0 + 2)) :=
      ((2 ^ v : ℕ) : ZMod (2 ^ (n0 + 2))) *
        ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ ^ m₁ * (r : ZMod (2 ^ (n0 + 2))))
    let c2 : ZMod (2 ^ (n0 + 2)) →+* ZMod (2 ^ n0) :=
      ZMod.castHom (pow_dvd_pow 2 (by omega : n0 ≤ n0 + 2)) (ZMod (2 ^ n0))
    have hc2_r : ∀ a : ℕ, c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ ^ a * r_cur) =
        ((2 ^ v : ℕ) : ZMod (2 ^ n0)) *
          ((3 : ZMod (2 ^ n0))⁻¹ ^ (m₁ + a) * (r : ZMod (2 ^ n0))) := fun a => by
      have hc3 : ZMod.castHom (pow_dvd_pow 2 (by omega : n0 ≤ n0 + 2)) (ZMod (2 ^ n0))
          ((3 : ZMod (2 ^ (n0 + 2)))⁻¹) = (3 : ZMod (2 ^ n0))⁻¹ := by
        have hmul : (3 : ZMod (2 ^ n0)) *
            ZMod.castHom (pow_dvd_pow 2 (by omega : n0 ≤ n0 + 2)) (ZMod (2 ^ n0))
              ((3 : ZMod (2 ^ (n0 + 2)))⁻¹) = 1 := by
          have h3 : (3 : ZMod (2 ^ n0)) =
              ZMod.castHom (pow_dvd_pow 2 (by omega : n0 ≤ n0 + 2)) (ZMod (2 ^ n0)) 3 :=
            (map_ofNat _ 3).symm
          rw [h3, ← map_mul, three_mul_inv_zmod, map_one]
        exact zmod_inv_three_mul_left_cancel (by rw [hmul, three_mul_inv_zmod])
      dsimp only [r_cur, c2]
      rw [map_mul, map_pow, hc3, map_mul, map_natCast, map_mul, map_pow, hc3, map_natCast, pow_add]
      ring
    have hcos_eq : |Real.cos (Real.pi * (((3 : ZMod (2 ^ (n0 + 2)))⁻¹ * r_cur).val : ℝ) /
          ((2 ^ (n0 + 2) : ℕ) : ℝ))| =
        |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))| := by
      have heq_m : n0 + 2 = (L_eff - t₁) + v := by omega
      have hgen : ∀ (M : ℕ) (hM : M = (L_eff - t₁) + v),
          |Real.cos (Real.pi *
            (((3 : ZMod (2 ^ M))⁻¹ *
              (((2 ^ v : ℕ) : ZMod (2 ^ M)) *
                ((3 : ZMod (2 ^ M))⁻¹ ^ m₁ * (r : ZMod (2 ^ M))))).val : ℝ) /
            ((2 ^ M : ℕ) : ℝ))| =
          |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))| := by
        rintro M rfl; exact norm_cos_two_pow_mul_eq (L_eff - t₁) v m₁ r
      exact hgen (n0 + 2) heq_m
    have h2step := norm_ballotFourierSum_two_step_interior_le hint r_cur
    have hcnt_pos : (0 : ℝ) < (ballotCount t₁ m₁ (n0 + 2) : ℝ) := by
      exact_mod_cast ballotCount_pos_of_ge
        (le_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : t₁ < t₁ + 1)) hint.le))
    have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
      have h1 : 2 ^ t₂ < 3 ^ (m₁ + 1) := by
        rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
      exact h1.le
    have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) := le_trans hle_m1 (Nat.pow_le_pow_right (by decide) (by omega))
    have hstep_nu : ‖ballotNu t₁ m₁ (n0 + 2) r_cur‖ ≤
        ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ n0 else 0 : ℕ) : ℝ) /
          (ballotCount t₁ m₁ (n0 + 2) : ℝ) *
          (if 2 ^ t₂ < 3 ^ m₁ then ‖ballotNu t₂ m₁ n0 (c2 r_cur)‖ else 0) +
        (2 * ((ballotCount t₂ (m₁ + 1) n0 : ℝ) / (ballotCount t₁ m₁ (n0 + 2) : ℝ)) *
          |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
          ‖ballotNu t₂ (m₁ + 1) n0 (c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ * r_cur))‖ +
        (ballotCount t₂ (m₁ + 2) n0 : ℝ) / (ballotCount t₁ m₁ (n0 + 2) : ℝ) *
          ‖ballotNu t₂ (m₁ + 2) n0 (c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ ^ 2 * r_cur))‖ := by
      conv_lhs => unfold ballotNu
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _), div_le_iff₀ hcnt_pos]
      have hterm0 : (if 2 ^ t₂ < 3 ^ m₁ then ‖ballotFourierSum t₂ m₁ n0 (c2 r_cur)‖ else 0) =
          ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ n0 else 0 : ℕ) : ℝ) *
            (if 2 ^ t₂ < 3 ^ m₁ then ‖ballotNu t₂ m₁ n0 (c2 r_cur)‖ else 0) := by
        split_ifs with ha
        · have hp : (ballotCount t₂ m₁ n0 : ℝ) ≠ 0 := by exact_mod_cast (ballotCount_pos_of_ge ha.le).ne'
          unfold ballotNu; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
          field_simp [hp]
        · simp
      have hp1 : (ballotCount t₂ (m₁ + 1) n0 : ℝ) ≠ 0 := by exact_mod_cast (ballotCount_pos_of_ge hle_m1).ne'
      have hp2 : (ballotCount t₂ (m₁ + 2) n0 : ℝ) ≠ 0 := by exact_mod_cast (ballotCount_pos_of_ge hle_m2).ne'
      rw [hcos_eq] at h2step
      have hterm1 : ‖ballotFourierSum t₂ (m₁ + 1) n0 (c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ * r_cur))‖ =
          (ballotCount t₂ (m₁ + 1) n0 : ℝ) *
            ‖ballotNu t₂ (m₁ + 1) n0 (c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ * r_cur))‖ := by
        unfold ballotNu; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        field_simp [hp1]
      have hterm2 : ‖ballotFourierSum t₂ (m₁ + 2) n0 (c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ ^ 2 * r_cur))‖ =
          (ballotCount t₂ (m₁ + 2) n0 : ℝ) *
            ‖ballotNu t₂ (m₁ + 2) n0 (c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ ^ 2 * r_cur))‖ := by
        unfold ballotNu; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        field_simp [hp2]
      refine h2step.trans_eq ?_
      rw [hterm0, hterm1, hterm2]; field_simp [ne_of_gt hcnt_pos]
    have hih0 : (if 2 ^ t₂ < 3 ^ m₁ then ‖ballotNu t₂ m₁ n0 (c2 r_cur)‖ else 0) ≤
        ballotAdaptU2Stop L L_eff t_stop t₂ m₁ r := by
      split_ifs with ha
      · have h0 := norm_ballotNu_le_ballotAdaptU2Stop L L_eff t_stop v r hL t₂ m₁ ha.le
        have := hc2_r 0; simp only [pow_zero, one_mul, add_zero] at this
        rwa [← this] at h0
      · exact ballotAdaptU2Stop_nonneg L L_eff t_stop t₂ m₁ r
    have hih1 : ‖ballotNu t₂ (m₁ + 1) n0 (c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ * r_cur))‖ ≤
        ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r := by
      have h1 := norm_ballotNu_le_ballotAdaptU2Stop L L_eff t_stop v r hL t₂ (m₁ + 1) hle_m1
      have := hc2_r 1; simp only [pow_one] at this
      rwa [← this] at h1
    have hih2 : ‖ballotNu t₂ (m₁ + 2) n0 (c2 ((3 : ZMod (2 ^ (n0 + 2)))⁻¹ ^ 2 * r_cur))‖ ≤
        ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 2) r := by
      have h2 := norm_ballotNu_le_ballotAdaptU2Stop L L_eff t_stop v r hL t₂ (m₁ + 2) hle_m2
      rwa [← hc2_r 2] at h2
    have hrw_len : ‖ballotNu t₁ m₁ (L - t₁) (((2 ^ v : ℕ) : ZMod (2 ^ (L - t₁))) *
        ((3 : ZMod (2 ^ (L - t₁)))⁻¹ ^ m₁ * (r : ZMod (2 ^ (L - t₁)))))‖ =
        ‖ballotNu t₁ m₁ (n0 + 2) r_cur‖ := by
      have hgen : ∀ (M : ℕ) (hM : M = n0 + 2),
          ‖ballotNu t₁ m₁ M (((2 ^ v : ℕ) : ZMod (2 ^ M)) *
            ((3 : ZMod (2 ^ M))⁻¹ ^ m₁ * (r : ZMod (2 ^ M))))‖ =
          ‖ballotNu t₁ m₁ (n0 + 2) r_cur‖ := by rintro M rfl; rfl
      exact hgen (L - t₁) hlen
    rw [hrw_len]
    refine hstep_nu.trans ?_
    have hd00_nn : 0 ≤ ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ n0 else 0 : ℕ) : ℝ) /
        (ballotCount t₁ m₁ (n0 + 2) : ℝ) := by positivity
    have hd01_nn : 0 ≤ 2 * ((ballotCount t₂ (m₁ + 1) n0 : ℝ) / (ballotCount t₁ m₁ (n0 + 2) : ℝ)) *
        |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))| := by positivity
    have hd11_nn : 0 ≤ (ballotCount t₂ (m₁ + 2) n0 : ℝ) / (ballotCount t₁ m₁ (n0 + 2) : ℝ) := by positivity
    have hbc_eq : ballotCount t₁ m₁ (L - t₁) = ballotCount t₁ m₁ (n0 + 2) := congrArg (ballotCount t₁ m₁) hlen
    rw [hbc_eq]
    linarith [mul_le_mul_of_nonneg_left hih0 hd00_nn,
      mul_le_mul_of_nonneg_left hih1 hd01_nn,
      mul_le_mul_of_nonneg_left hih2 hd11_nn]
  · exact norm_ballotNu_le_one hle _
termination_by t_stop - t
decreasing_by all_goals omega

/-- Convexity propagation of an upper bound on `[T_lo, T_lo + 4]` back to any earlier node. -/
lemma ballotAdaptU2Stop_le_of_depth_bound (L L_eff t_stop r T_lo : ℕ) (M : ℝ)
    (htstop : t_stop ≤ L_eff) (hL : L_eff ≤ L) (hT : T_lo + 16 ≤ t_stop)
    (hdep : ∀ t m : ℕ, T_lo ≤ t → t ≤ T_lo + 4 → 2 ^ t ≤ 3 ^ m → m ≤ t →
      ballotAdaptU2Stop L L_eff t_stop t m r ≤ M) :
    ∀ (gap t m : ℕ), T_lo - t ≤ gap → t ≤ T_lo + 4 → 2 ^ t ≤ 3 ^ m → m ≤ t →
      ballotAdaptU2Stop L L_eff t_stop t m r ≤ M := by
  intro gap
  induction gap with
  | zero =>
      intro t m hgap ht_hi hle hmt
      exact hdep t m (by omega) ht_hi hle hmt
  | succ gap ih =>
      intro t m hgap ht_hi hle hmt
      by_cases ht_ge : T_lo ≤ t
      · exact hdep t m ht_ge ht_hi hle hmt
      · have hrange : t + 16 ≤ t_stop ∧ t_stop ≤ L_eff ∧ L_eff ≤ L := ⟨by omega, htstop, hL⟩
        unfold ballotAdaptU2Stop
        simp only [hrange]
        set b := forcedOnes t m
        set t₁ := t + b
        set m₁ := m + b
        set t₂ := t₁ + 2
        have hb := forcedOnes_le_two t m
        have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
        have ht2_hi : t₂ ≤ T_lo + 4 := by omega
        have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
          have h1 : 2 ^ t₂ < 3 ^ (m₁ + 1) := by
            rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
          exact h1.le
        have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) := le_trans hle_m1 (Nat.pow_le_pow_right (by decide) (by omega))
        have hih1 := ih t₂ (m₁ + 1) (by omega) ht2_hi hle_m1 (by omega)
        have hih2 := ih t₂ (m₁ + 2) (by omega) ht2_hi hle_m2 (by omega)
        have hcnt_eq : ballotCount t₁ m₁ (L - t₁) =
            (if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0) +
            2 * ballotCount t₂ (m₁ + 1) (L - t₂) +
            ballotCount t₂ (m₁ + 2) (L - t₂) := by
          have hlen : L - t₁ = (L - t₂) + 2 := by omega
          rw [hlen]; exact ballotCount_two_step_interior hint
        have hcnt_pos : (0 : ℝ) < (ballotCount t₁ m₁ (L - t₁) : ℝ) := by
          exact_mod_cast ballotCount_pos_of_ge
            (le_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : t₁ < t₁ + 1)) hint.le))
        set w0 : ℝ := ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
        set w1 : ℝ := (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
        set w2 : ℝ := (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
        have hsum_one : w0 + 2 * w1 + w2 = 1 := by
          have hcr : (ballotCount t₁ m₁ (L - t₁) : ℝ) =
              ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) +
              2 * (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) +
              (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) := by exact_mod_cast hcnt_eq
          dsimp only [w0, w1, w2]; field_simp [ne_of_gt hcnt_pos]; linarith
        have h0_bd : w0 * ballotAdaptU2Stop L L_eff t_stop t₂ m₁ r ≤ w0 * M := by
          dsimp only [w0]; split_ifs with ha
          · exact mul_le_mul_of_nonneg_left (ih t₂ m₁ (by omega) ht2_hi ha.le (by omega)) (by positivity)
          · simp
        have hcos : |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))| ≤ 1 :=
          Real.abs_cos_le_one _
        have hu1_nn := ballotAdaptU2Stop_nonneg L L_eff t_stop t₂ (m₁ + 1) r
        have hd11_nn : 0 ≤ w2 := by dsimp only [w2]; positivity
        calc w0 * ballotAdaptU2Stop L L_eff t_stop t₂ m₁ r +
              (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
                ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r +
              w2 * ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 2) r
            ≤ w0 * M + 2 * w1 * M + w2 * M := by
                have hm1 : (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
                    ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r ≤ 2 * w1 * M := by
                  calc _ ≤ (2 * w1 * 1) * ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) hu1_nn
                    _ ≤ 2 * w1 * M := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hih1 (by positivity)
                have hm2 : w2 * ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 2) r ≤ w2 * M :=
                  mul_le_mul_of_nonneg_left hih2 hd11_nn
                linarith
          _ = M := by linear_combination M * hsum_one

/-- Factor any nonzero natural number as `2 ^ v * r_odd` with `Odd r_odd`. -/
lemma nat_factor_two_pow_odd {n : ℕ} (hn : n ≠ 0) :
    ∃ (v r_odd : ℕ), Odd r_odd ∧ n = 2 ^ v * r_odd := by
  refine ⟨n.factorization 2, n / 2 ^ (n.factorization 2), ?_,
    (Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)).symm⟩
  have hnot2 : ¬ 2 ∣ (n / 2 ^ (n.factorization 2)) := by
    intro hd
    have h2v1 : 2 ^ (n.factorization 2 + 1) ∣ n := by
      have hfac := (Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)).symm
      conv_rhs => rw [hfac]
      rw [pow_succ]
      exact mul_dvd_mul_left _ hd
    have hle := (Nat.factorization_le_iff_dvd (by positivity) hn).mpr h2v1 2
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self (by decide : Nat.Prime 2), mul_one] at hle
    omega
  exact Nat.odd_iff.mpr (by omega)

/-- Sign-invariant bridge bounding `‖ballotNu 0 0 L (r : ZMod (2^L))‖` by `ballotAdaptU2Stop`. -/
lemma norm_ballotNu_le_adapt_stop_of_int
    (L L_eff t_stop : ℕ) (r : ℤ) (_hr : 1 ≤ r.natAbs)
    (v r_odd : ℕ) (hfac : r.natAbs = 2 ^ v * r_odd) (hL : L = L_eff + v) :
    ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤ ballotAdaptU2Stop L L_eff t_stop 0 0 r_odd := by
  have hsign : ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ = ‖ballotNu 0 0 L (r.natAbs : ZMod (2 ^ L))‖ := by
    rcases Int.natAbs_eq r with hpos | hneg
    · conv_lhs => rw [hpos]
      rw [Int.cast_natCast]
    · have : (r : ZMod (2 ^ L)) = -(r.natAbs : ZMod (2 ^ L)) := by
        conv_lhs => rw [hneg]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [this, norm_ballotNu_neg_eq]
  have hbd := norm_ballotNu_le_ballotAdaptU2Stop L L_eff t_stop v r_odd hL 0 0 (by decide)
  rw [Nat.sub_zero, pow_zero, one_mul] at hbd
  rw [hsign, hfac, Nat.cast_mul]; exact hbd

end

end CollatzAnalytic.TruncatedBallotSupermartingaleBase

/- APAF Bioinformatics | TruncatedBallotSupermartingaleBase.lean | Approved | 2026-12-20 -/
