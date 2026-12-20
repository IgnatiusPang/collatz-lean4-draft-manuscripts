/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LiftedTailSupermartingaleBase

/-!
# Lifted-Tail `minLoud` Decay & Vanishing (`#613` Base 3B-i-b)

Split from `LiftedTailSupermartingaleBase.lean` to keep both modules well below `750` lines.
Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) on the actual unweighted Collatz strict-ballot tree `C_L`:

- **`liftedBallotAdaptU2Stop_le_lamBal_pow_minLoud`:** Adaptive supermartingale bound by
  `lamBal ^ (minLoud L_eff t_stop r t m)`.
- **`minLoud_shift_stop_le`:** Shifting `t_stop₁ ≤ t_stop₂` increases `minLoud` by at most
  `t_stop₂ - t_stop₁ + 16`.
- **`liftedBallotAdaptU2Stop_le_of_depth_bound`:** Convexity propagation of depth bounds.
- **`liftedTailNu_tendsto_zero`:** For every fixed `k ≥ 1`, tail word `u : Fin k → Bool`,
  and nonzero frequency `r : ℤ`, `‖liftedTailNu L k u (r : ZMod (2^(L + k)))‖ → 0` as `L → ∞`.
-/

namespace CollatzAnalytic.LiftedTailVanishingBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.TruncatedBallotSupermartingaleBase
open CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase
open CollatzAnalytic.TwoAdicTwoLogTheoremBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.LiftedTailSupermartingaleAndFutureParityBase
open CollatzAnalytic.LiftedTailSupermartingaleBase

/-! ## 2. `minLoud` Decay & Stop-Depth Shift Lemma -/

theorem liftedBallotAdaptU2Stop_le_lamBal_pow_minLoud (L L_eff t_stop r : ℕ)
    (htstop_L : t_stop ≤ L) (htstop_Leff : t_stop ≤ L_eff)
    (t m : ℕ) (hle : 2 ^ t ≤ 3 ^ m) :
    liftedBallotAdaptU2Stop L L_eff t_stop t m r ≤ lamBal ^ (minLoud L_eff t_stop r t m) := by
  unfold liftedBallotAdaptU2Stop
  split_ifs with h
  · dsimp only
    set b := forcedOnes t m
    set t₁ := t + b
    set m₁ := m + b
    set t₂ := t₁ + 2
    have hb := forcedOnes_le_two t m
    have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
    have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
      have : 2 ^ t₂ < 3 ^ (m₁ + 1) := by rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
      exact this.le
    have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) := le_trans hle_m1 (Nat.pow_le_pow_right (by decide) (by omega))
    set best_sub : ℕ :=
      min (if 2 ^ t₂ < 3 ^ m₁ then minLoud L_eff t_stop r t₂ m₁ else minLoud L_eff t_stop r t₂ (m₁ + 1))
        (min (minLoud L_eff t_stop r t₂ (m₁ + 1)) (minLoud L_eff t_stop r t₂ (m₁ + 2)))
    have hcnt_eq : ballotCount t₁ m₁ (L - t₁) =
        (if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0) +
        2 * ballotCount t₂ (m₁ + 1) (L - t₂) + ballotCount t₂ (m₁ + 2) (L - t₂) := by
      rw [show L - t₁ = (L - t₂) + 2 by omega]; exact ballotCount_two_step_interior hint
    have hcnt_pos : (0 : ℝ) < (ballotCount t₁ m₁ (L - t₁) : ℝ) := by
      exact_mod_cast ballotCount_pos_of_ge
        (le_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : t₁ < t₁ + 1)) hint.le))
    set w0 : ℝ := ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
    set w1 : ℝ := (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
    set w2 : ℝ := (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
    have hsum_one : w0 + 2 * w1 + w2 = 1 := by
      have hcr : (ballotCount t₁ m₁ (L - t₁) : ℝ) =
          ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) +
          2 * (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) + (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) := by
        exact_mod_cast hcnt_eq
      dsimp only [w0, w1, w2]; field_simp [ne_of_gt hcnt_pos]; linarith
    have h0_bd : w0 * liftedBallotAdaptU2Stop L L_eff t_stop t₂ m₁ r ≤ w0 * lamBal ^ best_sub := by
      dsimp only [w0]; split_ifs with ha
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hih := liftedBallotAdaptU2Stop_le_lamBal_pow_minLoud L L_eff t_stop r htstop_L htstop_Leff t₂ m₁ ha.le
        exact hih.trans (pow_le_pow_of_le_one lamBal_pos.le lamBal_lt_one.le
          (by dsimp only [best_sub]; simp only [ha, ↓reduceIte]; exact min_le_left _ _))
      · simp
    have h1_bd : liftedBallotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r ≤ lamBal ^ best_sub :=
      (liftedBallotAdaptU2Stop_le_lamBal_pow_minLoud L L_eff t_stop r htstop_L htstop_Leff t₂ (m₁ + 1) hle_m1).trans
        (pow_le_pow_of_le_one lamBal_pos.le lamBal_lt_one.le
          (by dsimp only [best_sub]; exact (min_le_right _ _).trans (min_le_left _ _)))
    have h2_bd : liftedBallotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 2) r ≤ lamBal ^ best_sub :=
      (liftedBallotAdaptU2Stop_le_lamBal_pow_minLoud L L_eff t_stop r htstop_L htstop_Leff t₂ (m₁ + 2) hle_m2).trans
        (pow_le_pow_of_le_one lamBal_pos.le lamBal_lt_one.le
          (by dsimp only [best_sub]; exact (min_le_right _ _).trans (min_le_right _ _)))
    have hu1_nn := liftedBallotAdaptU2Stop_nonneg L L_eff t_stop t₂ (m₁ + 1) r
    have hml_eq : minLoud L_eff t_stop r t m =
        (if isQuiet7 (L_eff - t₁) m₁ r then 0 else 1) + best_sub := by
      rw [minLoud]; simp only [h.1, ↓reduceDIte]; rfl
    rw [hml_eq]
    cases hq : isQuiet7 (L_eff - t₁) m₁ r with
    | true =>
        simp only [↓reduceIte, zero_add]
        have hcos := Real.abs_cos_le_one (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))
        have hm1 : (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
            liftedBallotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r ≤ 2 * w1 * lamBal ^ best_sub := by
          calc _ ≤ (2 * w1 * 1) * liftedBallotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) hu1_nn
            _ ≤ 2 * w1 * lamBal ^ best_sub := by
                simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_bd (by positivity)
        calc _ ≤ w0 * lamBal ^ best_sub + 2 * w1 * lamBal ^ best_sub + w2 * lamBal ^ best_sub := by
                linarith [mul_le_mul_of_nonneg_left h2_bd (by dsimp only [w2]; positivity : 0 ≤ w2)]
          _ = lamBal ^ best_sub := by linear_combination lamBal ^ best_sub * hsum_one
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pow_add, pow_one]
        have hcos := abs_cos_le_of_not_isQuiet7 (n := L_eff - t₁) (j := m₁) (r := r) (by omega) hq
        have hp01_ge : (1 : ℝ) / 11 ≤ w1 := by
          have h11 : ballotCount t₁ m₁ (L - t₁) ≤ 11 * ballotCount t₂ (m₁ + 1) (L - t₂) := by
            rw [show L - t₁ = (L - t₂) + 2 by omega]; exact ballotCount_le_eleven_mul_mid hint
          dsimp only [w1]; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 11) hcnt_pos]
          have : (ballotCount t₁ m₁ (L - t₁) : ℝ) ≤ 11 * (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) := by
            exact_mod_cast h11
          linarith
        have hwt_le : w0 + 2 * w1 * Real.cos (Real.pi / 128) + w2 ≤ lamBal := by
          unfold lamBal
          have hd_pos : 0 < 1 - Real.cos (Real.pi / 128) := sub_pos.mpr cos_pi_div_128_lt_one
          nlinarith
        have hcos_nn : 0 ≤ Real.cos (Real.pi / 128) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hm1 : (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
            liftedBallotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r ≤
            2 * w1 * Real.cos (Real.pi / 128) * lamBal ^ best_sub := by
          calc _ ≤ (2 * w1 * Real.cos (Real.pi / 128)) *
                liftedBallotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) hu1_nn
            _ ≤ 2 * w1 * Real.cos (Real.pi / 128) * lamBal ^ best_sub :=
                mul_le_mul_of_nonneg_left h1_bd (by positivity)
        have hpow_nn : 0 ≤ lamBal ^ best_sub := pow_nonneg lamBal_pos.le _
        calc _ ≤ w0 * lamBal ^ best_sub + 2 * w1 * Real.cos (Real.pi / 128) * lamBal ^ best_sub +
              w2 * lamBal ^ best_sub := by
                linarith [mul_le_mul_of_nonneg_left h2_bd (by dsimp only [w2]; positivity : 0 ≤ w2)]
          _ = (w0 + 2 * w1 * Real.cos (Real.pi / 128) + w2) * lamBal ^ best_sub := by ring
          _ ≤ lamBal * lamBal ^ best_sub := mul_le_mul_of_nonneg_right hwt_le hpow_nn
  · have hml0 : minLoud L_eff t_stop r t m = 0 := by
      rw [minLoud]; simp [show ¬ (t + 16 ≤ t_stop) by omega]
    rw [hml0, pow_zero]
termination_by t_stop - t
decreasing_by all_goals omega

private lemma minLoud_le_sub (L_eff t_stop r t m : ℕ) :
    minLoud L_eff t_stop r t m ≤ t_stop - t := by
  unfold minLoud
  split_ifs with h
  · dsimp only
    set b := forcedOnes t m
    set t₁ := t + b
    set m₁ := m + b
    set t₂ := t₁ + 2
    have hsub : min (if 2 ^ t₂ < 3 ^ m₁ then minLoud L_eff t_stop r t₂ m₁ else minLoud L_eff t_stop r t₂ (m₁ + 1))
        (min (minLoud L_eff t_stop r t₂ (m₁ + 1)) (minLoud L_eff t_stop r t₂ (m₁ + 2))) ≤
        minLoud L_eff t_stop r t₂ (m₁ + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have hih := minLoud_le_sub L_eff t_stop r t₂ (m₁ + 1)
    have hq : (if isQuiet7 (L_eff - t₁) m₁ r then 0 else 1) ≤ 1 := by split_ifs <;> omega
    omega
  · omega
termination_by t_stop - t
decreasing_by omega

/-- **Stop-Depth Shift Lemma (`0` Axioms):** Shifting `t_stop₁ ≤ t_stop₂` raises `minLoud` by
at most `t_stop₂ - t_stop₁ + 16`. -/
lemma minLoud_shift_stop_le (L_eff t_stop₁ t_stop₂ r t m : ℕ) (hstop : t_stop₁ ≤ t_stop₂) :
    minLoud L_eff t_stop₂ r t m ≤ minLoud L_eff t_stop₁ r t m + (t_stop₂ - t_stop₁ + 16) := by
  by_cases h1 : t + 16 ≤ t_stop₁
  · have h2 : t + 16 ≤ t_stop₂ := by omega
    rw [minLoud, minLoud]
    simp only [h1, h2, ↓reduceDIte]
    set b := forcedOnes t m
    set t₁ := t + b
    set m₁ := m + b
    set t₂ := t₁ + 2
    have ih0 := minLoud_shift_stop_le L_eff t_stop₁ t_stop₂ r t₂ m₁ hstop
    have ih1 := minLoud_shift_stop_le L_eff t_stop₁ t_stop₂ r t₂ (m₁ + 1) hstop
    have ih2 := minLoud_shift_stop_le L_eff t_stop₁ t_stop₂ r t₂ (m₁ + 2) hstop
    split_ifs <;> omega
  · have hbd := minLoud_le_sub L_eff t_stop₂ r t m
    omega
termination_by t_stop₂ - t
decreasing_by all_goals omega

lemma liftedBallotAdaptU2Stop_le_of_depth_bound (L L_eff t_stop r T_lo : ℕ) (M : ℝ)
    (htstop_L : t_stop ≤ L) (htstop_Leff : t_stop ≤ L_eff) (hT : T_lo + 16 ≤ t_stop)
    (hdep : ∀ t m : ℕ, T_lo ≤ t → t ≤ T_lo + 4 → 2 ^ t ≤ 3 ^ m → m ≤ t →
      liftedBallotAdaptU2Stop L L_eff t_stop t m r ≤ M) :
    ∀ (gap t m : ℕ), T_lo - t ≤ gap → t ≤ T_lo + 4 → 2 ^ t ≤ 3 ^ m → m ≤ t →
      liftedBallotAdaptU2Stop L L_eff t_stop t m r ≤ M := by
  intro gap
  induction gap with
  | zero => intro t m hg ht hle hmt; exact hdep t m (by omega) ht hle hmt
  | succ gap ih =>
      intro t m hg ht hle hmt
      by_cases hge : T_lo ≤ t
      · exact hdep t m hge ht hle hmt
      · unfold liftedBallotAdaptU2Stop
        simp only [show t + 16 ≤ t_stop by omega, htstop_L, htstop_Leff, and_self, ↓reduceDIte]
        set b := forcedOnes t m; set t₁ := t + b; set m₁ := m + b; set t₂ := t₁ + 2
        have hb := forcedOnes_le_two t m
        have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
        have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
          have : 2 ^ t₂ < 3 ^ (m₁ + 1) := by rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
          exact this.le
        have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) := le_trans hle_m1 (Nat.pow_le_pow_right (by decide) (by omega))
        have hih1 := ih t₂ (m₁ + 1) (by omega) (by omega) hle_m1 (by omega)
        have hih2 := ih t₂ (m₁ + 2) (by omega) (by omega) hle_m2 (by omega)
        have hcnt_eq : ballotCount t₁ m₁ (L - t₁) =
            (if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0) +
            2 * ballotCount t₂ (m₁ + 1) (L - t₂) + ballotCount t₂ (m₁ + 2) (L - t₂) := by
          rw [show L - t₁ = (L - t₂) + 2 by omega]; exact ballotCount_two_step_interior hint
        have hcnt_pos : (0 : ℝ) < (ballotCount t₁ m₁ (L - t₁) : ℝ) := by
          exact_mod_cast ballotCount_pos_of_ge
            (le_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : t₁ < t₁ + 1)) hint.le))
        set w0 : ℝ := ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
        set w1 : ℝ := (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
        set w2 : ℝ := (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
        have hsum_one : w0 + 2 * w1 + w2 = 1 := by
          have hcr : (ballotCount t₁ m₁ (L - t₁) : ℝ) =
              ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) +
              2 * (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) + (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) := by
            exact_mod_cast hcnt_eq
          dsimp only [w0, w1, w2]; field_simp [ne_of_gt hcnt_pos]; linarith
        have h0_bd : w0 * liftedBallotAdaptU2Stop L L_eff t_stop t₂ m₁ r ≤ w0 * M := by
          dsimp only [w0]; split_ifs with ha
          · exact mul_le_mul_of_nonneg_left (ih t₂ m₁ (by omega) (by omega) ha.le (by omega)) (by positivity)
          · simp
        have hcos := Real.abs_cos_le_one (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))
        have hu1_nn := liftedBallotAdaptU2Stop_nonneg L L_eff t_stop t₂ (m₁ + 1) r
        have hm1 : (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
            liftedBallotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r ≤ 2 * w1 * M := by
          calc _ ≤ (2 * w1 * 1) * liftedBallotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) hu1_nn
            _ ≤ 2 * w1 * M := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hih1 (by positivity)
        calc _ ≤ w0 * M + 2 * w1 * M + w2 * M := by
                linarith [mul_le_mul_of_nonneg_left hih2 (by dsimp only [w2]; positivity : 0 ≤ w2)]
          _ = M := by linear_combination M * hsum_one

private lemma liftedTailNu_neg_eq (L k : ℕ) (u : Fin k → Bool) (r : ZMod (2 ^ (L + k))) :
    ‖liftedTailNu L k u (-r)‖ = ‖liftedTailNu L k u r‖ := by
  unfold liftedTailNu
  rw [norm_div, norm_div]
  refine congrArg (· / ‖((ballotCount 0 0 L : ℝ) : ℂ)‖) ?_
  have hconj : ∑ w ∈ ballotFinset 0 0 L,
      addCharB (L + k) ((-r) * zPreimage (L + k) (appendBits L k w u)) =
      starRingEnd ℂ (∑ w ∈ ballotFinset 0 0 L,
        addCharB (L + k) (r * zPreimage (L + k) (appendBits L k w u))) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun w _ => ?_
    rw [neg_mul, addCharB_eq_eReal, addCharB_eq_eReal]
    set x := r * zPreimage (L + k) (appendBits L k w u)
    have hneg_e : eReal (((-x).val : ℝ) / (2 : ℝ) ^ (L + k)) =
        eReal (-(x.val : ℝ) / (2 : ℝ) ^ (L + k)) := by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have : NeZero (2 ^ (L + k)) := ⟨by positivity⟩
        have hlt : x.val < 2 ^ (L + k) := ZMod.val_lt x
        have hx_pos : 0 < x.val :=
          Nat.pos_of_ne_zero fun h0 => hx0 ((ZMod.val_eq_zero x).mp h0)
        have hxr : ((-x).val : ℝ) = (2 : ℝ) ^ (L + k) - (x.val : ℝ) := by
          rw [ZMod.neg_val' x, Nat.mod_eq_of_lt (by omega : 2 ^ (L + k) - x.val < 2 ^ (L + k)),
            Nat.cast_sub hlt.le]; push_cast; rfl
        rw [hxr, show ((2 : ℝ) ^ (L + k) - (x.val : ℝ)) / (2 : ℝ) ^ (L + k) =
            -(x.val : ℝ) / (2 : ℝ) ^ (L + k) + ((1 : ℤ) : ℝ) by
          field_simp [(by positivity : (2 : ℝ) ^ (L + k) ≠ 0)]; ring, eReal_add_int]
    rw [hneg_e]; unfold eReal; rw [← Complex.exp_conj]; congr 1
    simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
  rw [hconj, Complex.norm_conj]

/-- **Theorem 3B (`0` Axioms):** Unconditional lifted-tail Fourier vanishing on actual `C_L`. -/
theorem liftedTailNu_tendsto_zero {k : ℕ} (hk : 1 ≤ k) (u : Fin k → Bool) {r : ℤ} (hr : r ≠ 0) :
    Filter.Tendsto (fun L : ℕ => ‖liftedTailNu L k u (r : ZMod (2 ^ (L + k)))‖)
      Filter.atTop (nhds 0) := by
  have hr1 : 1 ≤ r.natAbs := Int.natAbs_pos.mpr hr
  obtain ⟨v, r_odd, hr_odd, hfac⟩ := nat_factor_two_pow_odd (by omega : r.natAbs ≠ 0)
  let K : ℕ := r_odd + 1
  have hr_odd_lt : r_odd < 2 ^ K := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hlog_inv_pos : 0 < Real.log (1 / lamBal) :=
    Real.log_pos (one_lt_one_div lamBal_pos lamBal_lt_one)
  have hquot_top : Filter.Tendsto
      (fun L : ℕ =>
        Real.log (((L - v - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ))) -
        ((k + 18 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    have hlow : ∀ᶠ L : ℕ in Filter.atTop,
        (1 / 8 : ℝ) * (Real.log ((L + k : ℕ) : ℝ) / Real.log (Real.log ((L + k : ℕ) : ℝ))) -
          ((k + 18 : ℕ) : ℝ) ≤
        Real.log (((L - v - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ))) -
          ((k + 18 : ℕ) : ℝ) := by
      have hsh := Filter.tendsto_add_atTop_nat k
      have hll_ev : ∀ᶠ L : ℕ in Filter.atTop,
          Real.log (6 * (C_2log : ℝ)) ≤ 2 * Real.log (Real.log ((L + k : ℕ) : ℝ)) :=
        ((tendsto_log_log_atTop.comp hsh).eventually_ge_atTop (Real.log (6 * (C_2log : ℝ)) / 2)).mono
          fun L hL => by dsimp only [Function.comp_apply] at hL; linarith
      have hll_pos := (tendsto_log_log_atTop.comp hsh).eventually_gt_atTop 0
      have hsqrt_top := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hsh)
      filter_upwards [Filter.eventually_ge_atTop (2 * v + 2 * K + 2 * k + 100), hll_ev, hll_pos,
        hsqrt_top.eventually_ge_atTop (2 * ((K : ℝ) + 37))] with L hL hll hllp hsq
      have hLk_pos : (0 : ℝ) < ((L + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L + k)
      have hnum_ge : Real.sqrt ((L + k : ℕ) : ℝ) ≤ ((L - v - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37) := by
        rw [le_div_iff₀ (by positivity)]
        have hhalf : ((L + k : ℕ) : ℝ) / 2 ≤ ((L - v - K - 4 : ℕ) : ℝ) := by
          have : ((L + k : ℕ) : ℝ) ≤ 2 * ((L - v - K - 4 : ℕ) : ℝ) := by
            exact_mod_cast (show L + k ≤ 2 * (L - v - K - 4) by omega)
          linarith
        have hsq2 : Real.sqrt ((L + k : ℕ) : ℝ) * Real.sqrt ((L + k : ℕ) : ℝ) = ((L + k : ℕ) : ℝ) :=
          Real.mul_self_sqrt hLk_pos.le
        have hmul_le : Real.sqrt ((L + k : ℕ) : ℝ) * ((K : ℝ) + 37) ≤
            Real.sqrt ((L + k : ℕ) : ℝ) * (Real.sqrt ((L + k : ℕ) : ℝ) / 2) := by
          dsimp only [Function.comp_apply] at hsq
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        linarith [hsq2, hhalf, hmul_le]
      have hlog_num := Real.log_le_log (Real.sqrt_pos.mpr hLk_pos) hnum_ge
      rw [Real.log_sqrt hLk_pos.le] at hlog_num
      have hden_le : Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ)) ≤
          4 * Real.log (Real.log ((L + k : ℕ) : ℝ)) := by linarith
      have hden_pos : 0 < Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ)) := by
        linarith [Real.log_pos (by unfold C_2log; norm_num : (1 : ℝ) < 6 * (C_2log : ℝ))]
      have hdiv := div_le_div₀
        (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L + k) : (1 : ℝ) ≤ ((L + k : ℕ) : ℝ))])
        hlog_num hden_pos hden_le
      have heq : (Real.log ((L + k : ℕ) : ℝ) / 2) / (4 * Real.log (Real.log ((L + k : ℕ) : ℝ))) =
          (1 / 8 : ℝ) * (Real.log ((L + k : ℕ) : ℝ) / Real.log (Real.log ((L + k : ℕ) : ℝ))) := by ring
      linarith
    have hrhs := Filter.tendsto_atTop_add_const_right _ (-((k + 18 : ℕ) : ℝ))
      ((tendsto_log_div_log_log_atTop.comp (Filter.tendsto_add_atTop_nat k)).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8))
    exact Filter.tendsto_atTop_mono' Filter.atTop hlow hrhs
  have hexp_zero : Filter.Tendsto
      (fun L : ℕ =>
        Real.exp (-(Real.log (1 / lamBal)) *
          (Real.log (((L - v - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
            (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ))) -
          ((k + 18 : ℕ) : ℝ))))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (hquot_top.const_mul_atTop_of_neg (by linarith))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hexp_zero
  filter_upwards [Filter.eventually_ge_atTop (v + K + 64)] with L hL
  have hsign : ‖liftedTailNu L k u (r : ZMod (2 ^ (L + k)))‖ =
      ‖liftedTailNu L k u ((r.natAbs : ℕ) : ZMod (2 ^ (L + k)))‖ := by
    rcases Int.natAbs_eq r with hp | hn
    · conv_lhs => rw [hp]; rw [Int.cast_natCast]
    · conv_lhs => rw [hn]; rw [Int.cast_neg, Int.cast_natCast]
      exact liftedTailNu_neg_eq L k u _
  rw [hsign, hfac, Nat.cast_mul, liftedTailNu_eq_liftedBallotNu]
  set L_eff := L + k - v
  set t_stop := min L L_eff - 14
  have hstep1 : ‖liftedBallotNu 0 0 L k u (((2 ^ v : ℕ) : ZMod (2 ^ (L + k))) * (r_odd : ZMod (2 ^ (L + k))))‖ ≤
      liftedBallotAdaptU2Stop L L_eff t_stop 0 0 r_odd := by
    have h := norm_liftedBallotNu_le_liftedBallotAdaptU2Stop L k L_eff t_stop v r_odd
      (by dsimp only [L_eff]; omega) u 0 0 (by decide)
    simpa [pow_zero, one_mul, Nat.sub_zero] using h
  refine hstep1.trans ?_
  have hlogD_pos : 0 < Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ)) := by
    have hC1 : (1 : ℝ) < 6 * (C_2log : ℝ) := by unfold C_2log; norm_num
    have hlogL : (1 : ℝ) < Real.log ((L + k : ℕ) : ℝ) :=
      lt_of_lt_of_le log_four_gt_one_real
        (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ L + k)))
    linarith [Real.log_pos hC1, Real.log_pos hlogL]
  refine liftedBallotAdaptU2Stop_le_of_depth_bound L L_eff t_stop r_odd K _
    (by dsimp only [t_stop]; omega) (by dsimp only [t_stop]; omega)
    (by dsimp only [t_stop, L_eff]; omega) (fun t m ht_lo ht_hi hle hmt => ?_)
    K 0 0 (by omega) (by omega) (by decide) (by omega)
  have hsup := liftedBallotAdaptU2Stop_le_lamBal_pow_minLoud L L_eff t_stop r_odd
    (by dsimp only [t_stop]; omega) (by dsimp only [t_stop]; omega) t m hle
  have hshift := minLoud_shift_stop_le L_eff t_stop (L_eff - 14) r_odd t m (by dsimp only [t_stop]; omega)
  have hmb := unconditional_minLoud_log_bound L_eff K r_odd t m
    (by dsimp only [L_eff]; omega) hr_odd hr_odd_lt ht_lo
    (by dsimp only [L_eff]; omega) hle hmt
  have hD_mono : Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L_eff : ℝ)) ≤
      Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ)) := by
    have hlogLeff : (1 : ℝ) < Real.log (L_eff : ℝ) :=
      lt_of_lt_of_le log_four_gt_one_real
        (Real.log_le_log (by norm_num) (by exact_mod_cast (by dsimp only [L_eff]; omega : 4 ≤ L_eff)))
    have hll := Real.log_le_log (by linarith)
      (Real.log_le_log (Nat.cast_pos.mpr (by dsimp only [L_eff]; omega))
        (Nat.cast_le.mpr (by dsimp only [L_eff]; omega : L_eff ≤ L + k)))
    linarith
  have hratio_mono : ((L - v - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37) ≤
      ((L_eff - t : ℕ) : ℝ) / ((K : ℝ) + 37) :=
    div_le_div_of_nonneg_right
      (by exact_mod_cast (by dsimp only [L_eff]; omega : L - v - K - 4 ≤ L_eff - t))
      (by positivity)
  have hlog_mono := Real.log_le_log
    (div_pos (by exact_mod_cast (by omega : 0 < L - v - K - 4)) (by positivity)) hratio_mono
  have hgap_k : L_eff - 14 - t_stop ≤ k := by dsimp only [t_stop, L_eff]; omega
  have hm_ge : Real.log (((L - v - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
      (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ))) -
      ((k + 18 : ℕ) : ℝ) ≤
      ((minLoud L_eff t_stop r_odd t m : ℕ) : ℝ) := by
    have h1 : Real.log (((L - v - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) ≤
        (((minLoud L_eff (L_eff - 14) r_odd t m : ℕ) : ℝ) + 2) *
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ))) :=
      (hlog_mono.trans hmb).trans (mul_le_mul_of_nonneg_left hD_mono (by positivity))
    have h2 : ((minLoud L_eff (L_eff - 14) r_odd t m : ℕ) : ℝ) ≤
        ((minLoud L_eff t_stop r_odd t m : ℕ) : ℝ) + ((k + 16 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : minLoud L_eff (L_eff - 14) r_odd t m ≤ minLoud L_eff t_stop r_odd t m + (k + 16))
    have h3 := (div_le_iff₀ hlogD_pos).mpr h1
    have hLk : ((L + k : ℕ) : ℝ) = (L : ℝ) + (k : ℝ) := Nat.cast_add L k
    rw [hLk] at h3
    push_cast at h2 ⊢; linarith
  have hlam_eq : lamBal ^ minLoud L_eff t_stop r_odd t m =
      Real.exp (-(Real.log (1 / lamBal)) * ((minLoud L_eff t_stop r_odd t m : ℕ) : ℝ)) := by
    conv_lhs => rw [← Real.exp_log lamBal_pos]
    rw [← Real.exp_nat_mul]; congr 1; rw [one_div, Real.log_inv]; ring
  rw [hlam_eq] at hsup
  exact hsup.trans (Real.exp_le_exp.mpr (by nlinarith only [hlog_inv_pos, hm_ge]))


end

end CollatzAnalytic.LiftedTailVanishingBase

/- APAF Bioinformatics | LiftedTailVanishingBase.lean | Approved | 2026-12-20 -/
