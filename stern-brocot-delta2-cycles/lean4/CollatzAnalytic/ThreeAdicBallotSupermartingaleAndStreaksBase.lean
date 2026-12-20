/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ThreeAdicBallotTransferAndForcingBase

/-!
# Adaptive `h₃ = 5` `3`-Adic Ballot Supermartingale & Disjoint Quiet-Streak Decomposition (`#607` Base 3B)

Unconditional (`0`-axiom) adaptive `Δt ∈ {2, 3, 4}`, `Δm ∈ {0..4}` supermartingale and
maximal disjoint `h₃ = 5` quiet-streak decomposition directly on the actual unweighted
Collatz strict-ballot tree `C_L` stopped at `t_stop = L - u`:
1. `ballotAdaptU3Stop`: stopped adaptive supermartingale bounding `‖ballotFourierSum3‖ / ballotCount`.
2. `minLoud3`: minimum number of `h₃ = 5` loud interior steps along any path with `v + 5 ≤ m₁`
   and `t + 16 ≤ t_stop`.
3. `ballotAdaptU3Stop_le_lamBal3_pow_minLoud3`: exact `0`-axiom path contraction bound.
4. `QuietStreak3Rec`, `spanSumK3`, `IsValidDisjointStreaks3`, and
   `exists_quiet3_streak_decomp_of_minLoud3`: decomposes any `k`-monotone path into
   `s ≤ minLoud3 + 1` pairwise disjoint maximal `h₃ = 5` quiet streaks satisfying exact
   `3`-adic divisibility `3^{k_bot} ∣ 2^{e_top} * b_val - a` and `k`-span coverage.
-/

namespace CollatzAnalytic.ThreeAdicBallotSupermartingaleAndStreaksBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.ThreeAdicBallotTransferAndForcingBase

/-! ## 1. Stopped Adaptive `3`-Adic Supermartingale & `minLoud3` (`0` Axioms) -/

private lemma ballotCount_forced_3 {t m n : ℕ} (hle : 2 ^ t ≤ 3 ^ m) (hb : forcedOnes t m ≤ n) :
    ballotCount t m n = ballotCount (t + forcedOnes t m) (m + forcedOnes t m) (n - forcedOnes t m) := by
  have hstep1 : ∀ {t' m' n' : ℕ}, ¬ (2 ^ (t' + 1) < 3 ^ m') → 2 ^ (t' + 1) < 3 ^ (m' + 1) →
      1 ≤ n' → ballotCount t' m' n' = ballotCount (t' + 1) (m' + 1) (n' - 1) := by
    intro t' m' n' hdead halive hn'
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    rw [ballotCount_succ, ite_eq_right hdead, ite_eq_left halive, zero_add, Nat.add_sub_cancel]
  by_cases h0 : 2 ^ (t + 1) < 3 ^ m
  · simp only [forcedOnes, h0, ↓reduceIte, add_zero, Nat.sub_zero]
  · have ha1 : 2 ^ (t + 1) < 3 ^ (m + 1) := by
      have hp := pow_succ' 2 t
      have hq := pow_succ' 3 m
      have hpos : 0 < 3 ^ m := by positivity
      omega
    by_cases h1 : 2 ^ (t + 2) < 3 ^ (m + 1)
    · simp only [forcedOnes, h0, h1, ↓reduceIte] at hb ⊢
      exact hstep1 h0 ha1 hb
    · simp only [forcedOnes, h0, h1, ↓reduceIte] at hb ⊢
      have ha2 : 2 ^ (t + 1 + 1) < 3 ^ (m + 1 + 1) := by
        have hp := pow_succ' 2 (t + 1); have hq := pow_succ' 3 (m + 1); omega
      rw [hstep1 h0 ha1 (by omega), hstep1 (by rwa [show t + 1 + 1 = t + 2 by omega]) ha2 (by omega)]
      rw [show t + 1 + 1 = t + 2 by omega, show m + 1 + 1 = m + 2 by omega,
        show n - 1 - 1 = n - 2 by omega]

/-- Stopped adaptive `Δt ∈ {2, 3, 4}` `3`-adic supermartingale on `C_L` (stopping at `t_stop`). -/
def ballotAdaptU3Stop (L t_stop v a t m : ℕ) : ℝ :=
  if h : t + 16 ≤ t_stop ∧ t_stop ≤ L then
    let b := forcedOnes t m
    let t₁ := t + b
    let m₁ := m + b
    let t₂ := t₁ + 2
    let denom : ℝ := (ballotCount t₁ m₁ (L - t₁) : ℝ)
    let w0 : ℝ := ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) / denom
    let w1 : ℝ := (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) / denom
    let w2 : ℝ := (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) / denom
    let cfac : ℝ := if v ≤ m₁ then
        |Real.cos (Real.pi * (nodeU3 (t_stop - t₁) (m₁ + 1 - v) a : ℝ) /
          ((3 ^ (m₁ + 1 - v) : ℕ) : ℝ))|
      else 1
    w0 * ballotAdaptU3Stop L t_stop v a t₂ m₁ +
      (2 * w1 * cfac) * ballotAdaptU3Stop L t_stop v a t₂ (m₁ + 1) +
      w2 * ballotAdaptU3Stop L t_stop v a t₂ (m₁ + 2)
  else 1
termination_by t_stop - t
decreasing_by all_goals omega

lemma ballotAdaptU3Stop_nonneg (L t_stop v a t m : ℕ) :
    0 ≤ ballotAdaptU3Stop L t_stop v a t m := by
  unfold ballotAdaptU3Stop
  split_ifs with h
  · dsimp only
    have h0 := ballotAdaptU3Stop_nonneg L t_stop v a (t + forcedOnes t m + 2) (m + forcedOnes t m)
    have h1 := ballotAdaptU3Stop_nonneg L t_stop v a (t + forcedOnes t m + 2) (m + forcedOnes t m + 1)
    have h2 := ballotAdaptU3Stop_nonneg L t_stop v a (t + forcedOnes t m + 2) (m + forcedOnes t m + 2)
    have hc : 0 ≤ (if v ≤ m + forcedOnes t m then
        |Real.cos (Real.pi * (nodeU3 (t_stop - (t + forcedOnes t m))
          (m + forcedOnes t m + 1 - v) a : ℝ) / ((3 ^ (m + forcedOnes t m + 1 - v) : ℕ) : ℝ))|
        else 1) := by split_ifs <;> positivity
    positivity
  · norm_num
termination_by t_stop - t
decreasing_by all_goals omega

/-- **Exact `0`-Axiom Dominance:** For every alive node `(t, m)` (`2^t ≤ 3^m`),
`‖ballotFourierSum3 t_stop v a t m (L - t)‖ ≤ ballotCount t m (L - t) * ballotAdaptU3Stop ...`. -/
theorem norm_ballotFourierSum3_le_count_mul_adapt (L t_stop v a t m : ℕ)
    (hle : 2 ^ t ≤ 3 ^ m) :
    ‖ballotFourierSum3 t_stop v a t m (L - t)‖ ≤
      (ballotCount t m (L - t) : ℝ) * ballotAdaptU3Stop L t_stop v a t m := by
  unfold ballotAdaptU3Stop
  split_ifs with h
  · dsimp only
    set b := forcedOnes t m
    set t₁ := t + b
    set m₁ := m + b
    set t₂ := t₁ + 2
    have hb := forcedOnes_le_two t m
    have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
    have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
      have : 2 ^ t₂ < 3 ^ (m₁ + 1) := by
        rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
      exact this.le
    have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) :=
      hle_m1.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hcnt_f : ballotCount t m (L - t) = ballotCount t₁ m₁ (L - t₁) := by
      have h1 := ballotCount_forced_3 hle (n := L - t) (by omega)
      simpa [b, t₁, m₁, show L - t - b = L - t₁ by omega] using h1
    have hsum_f : ‖ballotFourierSum3 t_stop v a t m (L - t)‖ =
        ‖ballotFourierSum3 t_stop v a t₁ m₁ (L - t₁)‖ := by
      have h1 := norm_ballotFourierSum3_forced (t_stop := t_stop) (v := v) (a := a) hle (n := L - t) (by omega)
      simpa [b, t₁, m₁, show L - t - b = L - t₁ by omega] using h1
    have hcnt_pos : (0 : ℝ) < (ballotCount t₁ m₁ (L - t₁) : ℝ) := by
      exact_mod_cast ballotCount_pos_of_ge
        (le_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : t₁ < t₁ + 1)) hint.le))
    have hlen : L - t₁ = (L - t₂) + 2 := by omega
    have ih0 : (if 2 ^ t₂ < 3 ^ m₁ then ‖ballotFourierSum3 t_stop v a t₂ m₁ (L - t₂)‖ else 0) ≤
        ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) *
          ballotAdaptU3Stop L t_stop v a t₂ m₁ := by
      split_ifs with ha
      · exact norm_ballotFourierSum3_le_count_mul_adapt L t_stop v a t₂ m₁ ha.le
      · simp
    have ih1 := norm_ballotFourierSum3_le_count_mul_adapt L t_stop v a t₂ (m₁ + 1) hle_m1
    have ih2 := norm_ballotFourierSum3_le_count_mul_adapt L t_stop v a t₂ (m₁ + 2) hle_m2
    have hstep : ‖ballotFourierSum3 t_stop v a t₁ m₁ ((L - t₂) + 2)‖ ≤
        (if 2 ^ t₂ < 3 ^ m₁ then ‖ballotFourierSum3 t_stop v a t₂ m₁ (L - t₂)‖ else 0) +
        (2 * (if v ≤ m₁ then
            |Real.cos (Real.pi * (nodeU3 (t_stop - t₁) (m₁ + 1 - v) a : ℝ) /
              ((3 ^ (m₁ + 1 - v) : ℕ) : ℝ))|
          else 1)) * ‖ballotFourierSum3 t_stop v a t₂ (m₁ + 1) (L - t₂)‖ +
        ‖ballotFourierSum3 t_stop v a t₂ (m₁ + 2) (L - t₂)‖ := by
      by_cases hvm : v ≤ m₁
      · rw [ite_eq_left hvm]
        exact norm_ballotFourierSum3_two_step_interior_le hint (by omega) hvm
      · rw [ite_eq_right hvm, mul_one]
        have hm1_a : 2 ^ (t₁ + 1) < 3 ^ (m₁ + 1) :=
          hint.trans (Nat.pow_lt_pow_right (by decide) (by omega))
        have hm1_t2 : 2 ^ t₂ < 3 ^ (m₁ + 1) := by
          rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
        have hm2_t2 : 2 ^ t₂ < 3 ^ (m₁ + 2) :=
          hm1_t2.trans (Nat.pow_lt_pow_right (by decide) (by omega))
        rw [show (L - t₂) + 2 = ((L - t₂) + 1) + 1 by omega, ballotFourierSum3_succ,
          ite_eq_left hint, ite_eq_left hm1_a, ballotFourierSum3_succ, ballotFourierSum3_succ]
        simp only [show t₁ + 1 + 1 = t₂ by omega, hm1_t2, hm2_t2, ↓reduceIte]
        have htri : ∀ x y : ℂ, ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le
        calc _ ≤ (‖if 2 ^ t₂ < 3 ^ m₁ then ballotFourierSum3 t_stop v a t₂ m₁ (L - t₂) else 0‖ +
                  ‖eReal (stepPhase3 t_stop v a (t₁ + 1) m₁) *
                    ballotFourierSum3 t_stop v a t₂ (m₁ + 1) (L - t₂)‖) +
                ‖eReal (stepPhase3 t_stop v a t₁ m₁)‖ *
                  (‖ballotFourierSum3 t_stop v a t₂ (m₁ + 1) (L - t₂)‖ +
                    ‖eReal (stepPhase3 t_stop v a (t₁ + 1) (m₁ + 1)) *
                      ballotFourierSum3 t_stop v a t₂ (m₁ + 2) (L - t₂)‖) := by
                refine (htri _ _).trans (add_le_add (htri _ _) ?_)
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (htri _ _) (norm_nonneg _)
          _ = (if 2 ^ t₂ < 3 ^ m₁ then ‖ballotFourierSum3 t_stop v a t₂ m₁ (L - t₂)‖ else 0) +
                2 * ‖ballotFourierSum3 t_stop v a t₂ (m₁ + 1) (L - t₂)‖ +
                ‖ballotFourierSum3 t_stop v a t₂ (m₁ + 2) (L - t₂)‖ := by
                have hif : ‖if 2 ^ t₂ < 3 ^ m₁ then ballotFourierSum3 t_stop v a t₂ m₁ (L - t₂) else 0‖ =
                    if 2 ^ t₂ < 3 ^ m₁ then ‖ballotFourierSum3 t_stop v a t₂ m₁ (L - t₂)‖ else 0 := by
                  split_ifs <;> simp
                rw [hif, norm_mul, norm_mul, norm_eReal, norm_eReal, norm_eReal]; ring
    rw [hsum_f, hcnt_f, hlen]
    rw [hlen] at hcnt_pos
    have hcfac_nn : 0 ≤ (if v ≤ m₁ then
        |Real.cos (Real.pi * (nodeU3 (t_stop - t₁) (m₁ + 1 - v) a : ℝ) /
          ((3 ^ (m₁ + 1 - v) : ℕ) : ℝ))| else 1) := by split_ifs <;> positivity
    calc ‖ballotFourierSum3 t_stop v a t₁ m₁ ((L - t₂) + 2)‖
        ≤ ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) *
            ballotAdaptU3Stop L t_stop v a t₂ m₁ +
          (2 * (if v ≤ m₁ then
              |Real.cos (Real.pi * (nodeU3 (t_stop - t₁) (m₁ + 1 - v) a : ℝ) /
                ((3 ^ (m₁ + 1 - v) : ℕ) : ℝ))| else 1)) *
            ((ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) *
              ballotAdaptU3Stop L t_stop v a t₂ (m₁ + 1)) +
          (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) *
            ballotAdaptU3Stop L t_stop v a t₂ (m₁ + 2) := by
          linarith [mul_le_mul_of_nonneg_left ih1 (by positivity : 0 ≤ 2 * (if v ≤ m₁ then
              |Real.cos (Real.pi * (nodeU3 (t_stop - t₁) (m₁ + 1 - v) a : ℝ) /
                ((3 ^ (m₁ + 1 - v) : ℕ) : ℝ))| else 1))]
      _ = (ballotCount t₁ m₁ ((L - t₂) + 2) : ℝ) *
          ((((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) /
              (ballotCount t₁ m₁ ((L - t₂) + 2) : ℝ)) * ballotAdaptU3Stop L t_stop v a t₂ m₁ +
            (2 * ((ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) /
              (ballotCount t₁ m₁ ((L - t₂) + 2) : ℝ)) *
              (if v ≤ m₁ then
                |Real.cos (Real.pi * (nodeU3 (t_stop - t₁) (m₁ + 1 - v) a : ℝ) /
                  ((3 ^ (m₁ + 1 - v) : ℕ) : ℝ))| else 1)) *
              ballotAdaptU3Stop L t_stop v a t₂ (m₁ + 1) +
            ((ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) /
              (ballotCount t₁ m₁ ((L - t₂) + 2) : ℝ)) *
              ballotAdaptU3Stop L t_stop v a t₂ (m₁ + 2)) := by
          field_simp [hcnt_pos.ne']
  · simpa [mul_one] using norm_ballotFourierSum3_le_count t_stop v a t m (L - t)
termination_by t_stop - t
decreasing_by all_goals omega

/-- Exact `0`-axiom bound on `‖ballotNu3 L u v a‖`. -/
theorem norm_ballotNu3_le_ballotAdaptU3Stop {L u v a : ℕ} (_hL : 1 ≤ L) :
    ‖ballotNu3 L u v a‖ ≤ ballotAdaptU3Stop L (L - u) v a 0 0 := by
  unfold ballotNu3
  have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (by simp : 2 ^ 0 ≤ 3 ^ 0)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcnt_pos, div_le_iff₀ hcnt_pos]
  simpa [mul_comm] using norm_ballotFourierSum3_le_count_mul_adapt L (L - u) v a 0 0 (by simp)

/-- Minimum number of loud `h₃ = 5` steps (`v + 5 ≤ m₁` and `isQuiet3 = false`) along any
root-to-stop path in the adaptive `3`-adic strict-ballot tree. -/
def minLoud3 (t_stop v a t m : ℕ) : ℕ :=
  if h : t + 16 ≤ t_stop then
    let b := forcedOnes t m
    let t₁ := t + b
    let m₁ := m + b
    let t₂ := t₁ + 2
    let best_sub :=
      min (if 2 ^ t₂ < 3 ^ m₁ then minLoud3 t_stop v a t₂ m₁
           else minLoud3 t_stop v a t₂ (m₁ + 1))
        (min (minLoud3 t_stop v a t₂ (m₁ + 1)) (minLoud3 t_stop v a t₂ (m₁ + 2)))
    let cost := if v + 5 ≤ m₁ then
        (if isQuiet3 (t_stop - t₁) (m₁ + 1 - v) a then 0 else 1)
      else 0
    cost + best_sub
  else 0
termination_by t_stop - t
decreasing_by all_goals omega

/-- **Path-Level `3`-Adic Supermartingale Bound (`0` Axioms):**
`ballotAdaptU3Stop L t_stop v a t m ≤ lamBal3 ^ (minLoud3 t_stop v a t m)`. -/
theorem ballotAdaptU3Stop_le_lamBal3_pow_minLoud3 (L t_stop v a : ℕ)
    (htstop : t_stop ≤ L) (t m : ℕ) (hle : 2 ^ t ≤ 3 ^ m) :
    ballotAdaptU3Stop L t_stop v a t m ≤ lamBal3 ^ (minLoud3 t_stop v a t m) := by
  unfold ballotAdaptU3Stop
  split_ifs with h
  · dsimp only
    set b := forcedOnes t m
    set t₁ := t + b
    set m₁ := m + b
    set t₂ := t₁ + 2
    have hb := forcedOnes_le_two t m
    have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
    have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
      have : 2 ^ t₂ < 3 ^ (m₁ + 1) := by
        rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
      exact this.le
    have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) :=
      hle_m1.trans (Nat.pow_le_pow_right (by decide) (by omega))
    set best_sub : ℕ :=
      min (if 2 ^ t₂ < 3 ^ m₁ then minLoud3 t_stop v a t₂ m₁
           else minLoud3 t_stop v a t₂ (m₁ + 1))
        (min (minLoud3 t_stop v a t₂ (m₁ + 1)) (minLoud3 t_stop v a t₂ (m₁ + 2)))
    have hcnt_eq : ballotCount t₁ m₁ (L - t₁) =
        (if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0) +
        2 * ballotCount t₂ (m₁ + 1) (L - t₂) +
        ballotCount t₂ (m₁ + 2) (L - t₂) := by
      have hlen : L - t₁ = (L - t₂) + 2 := by omega
      rw [hlen]; exact ballotCount_two_step_interior hint
    have hcnt_pos : (0 : ℝ) < (ballotCount t₁ m₁ (L - t₁) : ℝ) := by
      exact_mod_cast ballotCount_pos_of_ge
        (le_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : t₁ < t₁ + 1)) hint.le))
    set w0 : ℝ := ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) /
      (ballotCount t₁ m₁ (L - t₁) : ℝ)
    set w1 : ℝ := (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
    set w2 : ℝ := (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
    have hsum_one : w0 + 2 * w1 + w2 = 1 := by
      have hcr : (ballotCount t₁ m₁ (L - t₁) : ℝ) =
          ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) +
          2 * (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) +
          (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) := by exact_mod_cast hcnt_eq
      dsimp only [w0, w1, w2]; field_simp [hcnt_pos.ne']; linarith
    have h0_bd : w0 * ballotAdaptU3Stop L t_stop v a t₂ m₁ ≤ w0 * lamBal3 ^ best_sub := by
      dsimp only [w0]; split_ifs with ha
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hih := ballotAdaptU3Stop_le_lamBal3_pow_minLoud3 L t_stop v a htstop t₂ m₁ ha.le
        have hle_b : best_sub ≤ minLoud3 t_stop v a t₂ m₁ := by
          dsimp only [best_sub]; simp only [ha, ↓reduceIte]; exact min_le_left _ _
        exact hih.trans (pow_le_pow_of_le_one lamBal3_pos.le lamBal3_lt_one.le hle_b)
      · simp
    have h1_bd : ballotAdaptU3Stop L t_stop v a t₂ (m₁ + 1) ≤ lamBal3 ^ best_sub := by
      have hih := ballotAdaptU3Stop_le_lamBal3_pow_minLoud3 L t_stop v a htstop t₂ (m₁ + 1) hle_m1
      have hle_b : best_sub ≤ minLoud3 t_stop v a t₂ (m₁ + 1) :=
        (min_le_right _ _).trans (min_le_left _ _)
      exact hih.trans (pow_le_pow_of_le_one lamBal3_pos.le lamBal3_lt_one.le hle_b)
    have h2_bd : ballotAdaptU3Stop L t_stop v a t₂ (m₁ + 2) ≤ lamBal3 ^ best_sub := by
      have hih := ballotAdaptU3Stop_le_lamBal3_pow_minLoud3 L t_stop v a htstop t₂ (m₁ + 2) hle_m2
      have hle_b : best_sub ≤ minLoud3 t_stop v a t₂ (m₁ + 2) :=
        (min_le_right _ _).trans (min_le_right _ _)
      exact hih.trans (pow_le_pow_of_le_one lamBal3_pos.le lamBal3_lt_one.le hle_b)
    have hu1_nn := ballotAdaptU3Stop_nonneg L t_stop v a t₂ (m₁ + 1)
    have hw2_nn : 0 ≤ w2 := by dsimp only [w2]; positivity
    have hml_eq : minLoud3 t_stop v a t m =
        (if v + 5 ≤ m₁ then (if isQuiet3 (t_stop - t₁) (m₁ + 1 - v) a then 0 else 1) else 0) +
          best_sub := by
      rw [minLoud3]; simp only [h.1, ↓reduceDIte]; rfl
    rw [hml_eq]
    by_cases hvm5 : v + 5 ≤ m₁
    · simp only [hvm5, ↓reduceIte, show v ≤ m₁ by omega]
      cases hq : isQuiet3 (t_stop - t₁) (m₁ + 1 - v) a with
      | true =>
          simp only [↓reduceIte, zero_add]
          have hcos := Real.abs_cos_le_one
            (Real.pi * (nodeU3 (t_stop - t₁) (m₁ + 1 - v) a : ℝ) / ((3 ^ (m₁ + 1 - v) : ℕ) : ℝ))
          calc _ ≤ w0 * lamBal3 ^ best_sub + (2 * w1 * 1) * lamBal3 ^ best_sub +
                  w2 * lamBal3 ^ best_sub := by
                have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2 * w1))
                  h1_bd hu1_nn (by positivity)
                linarith [mul_le_mul_of_nonneg_left h2_bd hw2_nn]
            _ = lamBal3 ^ best_sub := by linear_combination lamBal3 ^ best_sub * hsum_one
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, pow_add, pow_one]
          have hcos := abs_cos_le_of_not_isQuiet3 (e := t_stop - t₁) (k := m₁ + 1 - v) (a := a)
            (by omega) hq
          have hp01_ge : (1 : ℝ) / 11 ≤ w1 := by
            have h11 : ballotCount t₁ m₁ (L - t₁) ≤ 11 * ballotCount t₂ (m₁ + 1) (L - t₂) := by
              have hlen : L - t₁ = (L - t₂) + 2 := by omega
              rw [hlen]; exact ballotCount_le_eleven_mul_mid hint
            dsimp only [w1]
            rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 11) hcnt_pos]
            have h11_r : (ballotCount t₁ m₁ (L - t₁) : ℝ) ≤
                11 * (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) := by exact_mod_cast h11
            linarith
          have hwt_le : w0 + 2 * w1 * Real.cos (Real.pi / 243) + w2 ≤ lamBal3 := by
            unfold lamBal3
            have hd_pos : 0 < 1 - Real.cos (Real.pi / 243) := sub_pos.mpr cos_pi_div_243_lt_one
            nlinarith
          calc _ ≤ w0 * lamBal3 ^ best_sub +
                  (2 * w1 * Real.cos (Real.pi / 243)) * lamBal3 ^ best_sub +
                  w2 * lamBal3 ^ best_sub := by
                have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2 * w1))
                  h1_bd hu1_nn (mul_nonneg (by positivity : 0 ≤ 2 * w1) cos_pi_div_243_pos.le)
                linarith [mul_le_mul_of_nonneg_left h2_bd hw2_nn]
            _ = (w0 + 2 * w1 * Real.cos (Real.pi / 243) + w2) * lamBal3 ^ best_sub := by ring
            _ ≤ lamBal3 * lamBal3 ^ best_sub :=
                mul_le_mul_of_nonneg_right hwt_le (pow_nonneg lamBal3_pos.le _)
    · simp only [hvm5, ↓reduceIte, zero_add]
      have hcfac_le : (if v ≤ m₁ then
          |Real.cos (Real.pi * (nodeU3 (t_stop - t₁) (m₁ + 1 - v) a : ℝ) /
            ((3 ^ (m₁ + 1 - v) : ℕ) : ℝ))| else 1) ≤ 1 := by
        split_ifs
        · exact Real.abs_cos_le_one _
        · exact le_rfl
      calc _ ≤ w0 * lamBal3 ^ best_sub + (2 * w1 * 1) * lamBal3 ^ best_sub +
              w2 * lamBal3 ^ best_sub := by
            have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hcfac_le (by positivity : 0 ≤ 2 * w1))
              h1_bd hu1_nn (by positivity)
            linarith [mul_le_mul_of_nonneg_left h2_bd hw2_nn]
        _ = lamBal3 ^ best_sub := by linear_combination lamBal3 ^ best_sub * hsum_one
  · simp only [minLoud3, show ¬ (t + 16 ≤ t_stop) by
      by_cases ht : t_stop ≤ L
      · exact fun h1 => h ⟨h1, ht⟩
      · omega, ↓reduceDIte, pow_zero, le_rfl]
termination_by t_stop - t
decreasing_by all_goals omega

/-! ## 2. Disjoint `h₃ = 5` Quiet-Streak Decomposition in `k`-Depth (`0` Axioms) -/

/-- Record for one maximal `h₃ = 5` quiet streak along a `k`-monotone path. -/
structure QuietStreak3Rec where
  e_top : ℕ
  e_bot : ℕ
  k_top : ℕ
  k_bot : ℕ
  b_val : ℤ

/-- Total `k`-depth spanned by a list of `3`-adic quiet streaks. -/
def spanSumK3 (l : List QuietStreak3Rec) : ℕ :=
  (l.map (fun s => s.k_bot - s.k_top)).sum

/-- Validity predicate for a `k`-descending list of pairwise disjoint `h₃ = 5` quiet streaks. -/
def IsValidDisjointStreaks3 (t_stop a : ℕ) (l : List QuietStreak3Rec) : Prop :=
  (∀ s ∈ l,
    6 ≤ s.k_top ∧ s.k_top ≤ s.k_bot ∧
    1 ≤ s.e_bot ∧ s.e_bot ≤ s.e_top ∧ s.e_top ≤ t_stop ∧
    s.b_val ≠ 0 ∧ ¬ ((3 : ℤ) ∣ s.b_val) ∧
    |s.b_val| < (3 : ℤ) ^ (s.k_top - 5) ∧
    (3 : ℤ) ^ s.k_bot ∣ ((2 : ℤ) ^ s.e_top * s.b_val - (a : ℤ))) ∧
  l.Pairwise (fun s_hi s_lo => s_lo.k_bot ≤ s_hi.k_top)

/-- Exact quiet-streak extraction along a minimal-loudness path starting at `(t, m)` with
an optional active quiet streak `cur` (top-to-bottom recursion, returning `k`-descending list). -/
private lemma minLoud3_pick_child {t_stop v a t m : ℕ} (h : t + 16 ≤ t_stop)
    (hle : 2 ^ t ≤ 3 ^ m) (hvm : v + 5 ≤ m) :
    let t₁ := t + forcedOnes t m
    let m₁ := m + forcedOnes t m
    let t₂ := t₁ + 2
    ∃ m₂ : ℕ, m₁ ≤ m₂ ∧ m₂ ≤ m₁ + 2 ∧ 2 ^ t₂ ≤ 3 ^ m₂ ∧
      minLoud3 t_stop v a t m =
        (if isQuiet3 (t_stop - t₁) (m₁ + 1 - v) a then 0 else 1) +
          minLoud3 t_stop v a t₂ m₂ := by
  dsimp only
  set t₁ := t + forcedOnes t m
  set m₁ := m + forcedOnes t m
  set t₂ := t₁ + 2
  have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
  have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
    have : 2 ^ t₂ < 3 ^ (m₁ + 1) := by
      have hp := pow_succ' 2 (t₁ + 1); have hq := pow_succ' 3 m₁
      rw [show t₂ = (t₁ + 1) + 1 by omega]; omega
    exact this.le
  have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) :=
    hle_m1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hml_eq : minLoud3 t_stop v a t m =
      (if isQuiet3 (t_stop - t₁) (m₁ + 1 - v) a then 0 else 1) +
        min (if 2 ^ t₂ < 3 ^ m₁ then minLoud3 t_stop v a t₂ m₁
             else minLoud3 t_stop v a t₂ (m₁ + 1))
          (min (minLoud3 t_stop v a t₂ (m₁ + 1)) (minLoud3 t_stop v a t₂ (m₁ + 2))) := by
    rw [minLoud3]; simp only [h, ↓reduceDIte]
    rw [ite_eq_left (by omega : v + 5 ≤ m + forcedOnes t m)]
  set M0 := if 2 ^ t₂ < 3 ^ m₁ then minLoud3 t_stop v a t₂ m₁
            else minLoud3 t_stop v a t₂ (m₁ + 1)
  set M1 := minLoud3 t_stop v a t₂ (m₁ + 1)
  set M2 := minLoud3 t_stop v a t₂ (m₁ + 2)
  by_cases h0 : M0 ≤ min M1 M2
  · rw [min_eq_left h0] at hml_eq
    dsimp only [M0] at hml_eq
    by_cases ha : 2 ^ t₂ < 3 ^ m₁
    · rw [ite_eq_left ha] at hml_eq
      exact ⟨m₁, le_rfl, by omega, ha.le, hml_eq⟩
    · rw [ite_eq_right ha] at hml_eq
      exact ⟨m₁ + 1, by omega, by omega, hle_m1, hml_eq⟩
  · rw [min_eq_right (by omega : min M1 M2 ≤ M0)] at hml_eq
    by_cases h1 : M1 ≤ M2
    · rw [min_eq_left h1] at hml_eq; exact ⟨m₁ + 1, by omega, by omega, hle_m1, hml_eq⟩
    · rw [min_eq_right (by omega : M2 ≤ M1)] at hml_eq; exact ⟨m₁ + 2, by omega, le_rfl, hle_m2, hml_eq⟩

private theorem exists_quiet3_streak_decomp_go (t_stop v a : ℕ) (ha3 : ¬ (3 ∣ a))
    (t m : ℕ) (ht_le : t ≤ t_stop) (hle : 2 ^ t ≤ 3 ^ m) (hvm : v + 5 ≤ m)
    (cur : Option (ℕ × ℕ × ℕ × ℕ × ℤ))
    (hcur : match cur with
      | none => True
      | some (et, eb, kt, kb, bv) =>
          6 ≤ kt ∧ kt ≤ kb ∧ 1 ≤ eb ∧ eb ≤ et ∧ et ≤ t_stop ∧
          bv ≠ 0 ∧ ¬ ((3 : ℤ) ∣ bv) ∧ |bv| < (3 : ℤ) ^ (kt - 5) ∧
          (3 : ℤ) ^ kb ∣ ((2 : ℤ) ^ et * bv - (a : ℤ)) ∧
          eb = t_stop - (t + forcedOnes t m) ∧ kb = (m + forcedOnes t m) + 1 - v ∧
          (2 : ℤ) ^ (et - eb) * bv = signedRes3 eb kb a) :
    ∃ (t_end m_end : ℕ) (streaks : List QuietStreak3Rec),
      t_end ≤ t_stop ∧ t_stop < t_end + 16 ∧ 2 ^ t_end ≤ 3 ^ m_end ∧
      m ≤ m_end ∧
      IsValidDisjointStreaks3 t_stop a streaks ∧
      streaks.length ≤ minLoud3 t_stop v a t m + 1 ∧
      (∀ s ∈ streaks, s.k_bot ≤ m_end + 1 - v) ∧
      (∀ s ∈ streaks, match cur with
        | none => (m + forcedOnes t m) + 1 - v ≤ s.k_top
        | some (_, _, kt, _, _) => kt ≤ s.k_top) ∧
      (m_end + 1 - v) - (match cur with
        | none => (m + forcedOnes t m) + 1 - v
        | some (_, _, kt, _, _) => kt) ≤
        8 * minLoud3 t_stop v a t m + 18 + spanSumK3 streaks := by
  by_cases h : t + 16 ≤ t_stop
  · set b := forcedOnes t m
    set t₁ := t + b
    set m₁ := m + b
    set t₂ := t₁ + 2
    have hb := forcedOnes_le_two t m
    set e_p := t_stop - t₁
    set k_p := m₁ + 1 - v
    obtain ⟨m₂, hm₂_lo, hm₂_hi, hm₂_alive, hchild_ml⟩ := minLoud3_pick_child (v := v) (a := a) h hle hvm
    change minLoud3 t_stop v a t m =
      (if isQuiet3 e_p k_p a then 0 else 1) + minLoud3 t_stop v a t₂ m₂ at hchild_ml
    set b₂ := forcedOnes t₂ m₂
    have hb₂ := forcedOnes_le_two t₂ m₂
    set e_c := t_stop - (t₂ + b₂)
    set k_c := (m₂ + b₂) + 1 - v
    have hde_val : e_p = e_c + (2 + b₂) := by omega
    have hdk_val : k_c = k_p + ((m₂ - m₁) + b₂) := by omega
    have ht₂_le : t₂ ≤ t_stop := by omega
    have hstep_rec := fun (cur' : Option (ℕ × ℕ × ℕ × ℕ × ℤ)) hcur' =>
      exists_quiet3_streak_decomp_go t_stop v a ha3 t₂ m₂ ht₂_le hm₂_alive (by omega) cur' hcur'
    cases hq : isQuiet3 e_p k_p a with
    | true =>
        simp only [hq, ↓reduceIte, zero_add] at hchild_ml
        -- Build active streak covering (e_p, k_p)
        have hact : ∃ (et kt : ℕ) (bv : ℤ),
            6 ≤ kt ∧ kt ≤ k_p ∧ 1 ≤ e_p ∧ e_p ≤ et ∧ et ≤ t_stop ∧
            bv ≠ 0 ∧ ¬ ((3 : ℤ) ∣ bv) ∧ |bv| < (3 : ℤ) ^ (kt - 5) ∧
            (3 : ℤ) ^ k_p ∣ ((2 : ℤ) ^ et * bv - (a : ℤ)) ∧
            (2 : ℤ) ^ (et - e_p) * bv = signedRes3 e_p k_p a ∧
            (match cur with | none => k_p = kt | some (_, _, kt0, _, _) => kt0 = kt) := by
          cases cur with
          | none =>
              refine ⟨e_p, k_p, signedRes3 e_p k_p a, by omega, le_rfl, by omega, le_rfl, by omega,
                signedRes3_ne_zero (by omega) ha3, signedRes3_not_dvd_three (by omega) ha3,
                of_decide_eq_true hq, three_pow_dvd_two_pow_mul_signedRes3_sub e_p k_p a,
                by simp, rfl⟩
          | some c =>
              rcases c with ⟨et, eb, kt, kb, bv⟩
              rcases hcur with ⟨hkt6, hkb, heb1, heb_et, het, hbv0, hbv3, hbv_abs, hbv_dvd, heb_eq, hkb_eq, hbv_sr⟩
              refine ⟨et, kt, bv, hkt6, by omega, by omega, by omega, het, hbv0, hbv3, hbv_abs,
                by rwa [← hkb_eq], by rwa [← heb_eq, ← hkb_eq], rfl⟩
        obtain ⟨et, kt, bv, hkt6, hkt_kp, hep1, hep_et, het, hbv0, hbv3, hbv_abs, hbv_dvd, hbv_sr, hkt_eq⟩ := hact
        cases hqc : isQuiet3 e_c k_c a with
        | true =>
            -- Extend the active streak down to (e_c, k_c) using h5 forcing!
            have hforce := h5_three_adic_adaptive_parent_child_forcing
              (e_chi := e_c) (k_par := k_p) (de := 2 + b₂) (dk := (m₂ - m₁) + b₂) (a := a)
              (by omega) (by omega) (by omega) (by rwa [← hde_val]) (by rwa [← hdk_val])
            rw [← hde_val, ← hdk_val] at hforce
            have hsr_c : (2 : ℤ) ^ (et - e_c) * bv = signedRes3 e_c k_c a := by
              rw [show et - e_c = (2 + b₂) + (et - e_p) by omega, pow_add, mul_assoc, hbv_sr, hforce]
            have hdvd_c : (3 : ℤ) ^ k_c ∣ ((2 : ℤ) ^ et * bv - (a : ℤ)) := by
              have h0 := three_pow_dvd_two_pow_mul_signedRes3_sub e_c k_c a
              rw [← hsr_c] at h0
              have heq_p : (2 : ℤ) ^ e_c * ((2 : ℤ) ^ (et - e_c) * bv) = (2 : ℤ) ^ et * bv := by
                rw [← mul_assoc, ← pow_add, show e_c + (et - e_c) = et by omega]
              rwa [heq_p] at h0
            have hcur'_ok : match (some (et, e_c, kt, k_c, bv) : Option (ℕ × ℕ × ℕ × ℕ × ℤ)) with
              | none => True
              | some (et', eb', kt', kb', bv') =>
                  6 ≤ kt' ∧ kt' ≤ kb' ∧ 1 ≤ eb' ∧ eb' ≤ et' ∧ et' ≤ t_stop ∧
                  bv' ≠ 0 ∧ ¬ ((3 : ℤ) ∣ bv') ∧ |bv'| < (3 : ℤ) ^ (kt' - 5) ∧
                  (3 : ℤ) ^ kb' ∣ ((2 : ℤ) ^ et' * bv' - (a : ℤ)) ∧
                  eb' = t_stop - (t₂ + forcedOnes t₂ m₂) ∧ kb' = (m₂ + forcedOnes t₂ m₂) + 1 - v ∧
                  (2 : ℤ) ^ (et' - eb') * bv' = signedRes3 eb' kb' a := by
              exact ⟨hkt6, by omega, by omega, by omega, het, hbv0, hbv3, hbv_abs, hdvd_c, rfl, rfl, hsr_c⟩
            obtain ⟨t_end, m_end, streaks, hte, hte16, hlea, hme, hval, hlen, hbots, htops, hcov⟩ :=
              hstep_rec (some (et, e_c, kt, k_c, bv)) hcur'_ok
            refine ⟨t_end, m_end, streaks, hte, hte16, hlea, by omega, hval,
              by rw [hchild_ml]; exact hlen, hbots, ?_, ?_⟩
            · intro s hs
              have hts := htops s hs
              cases cur <;> dsimp only at hkt_eq ⊢ <;> omega
            · rw [hchild_ml]
              cases cur <;> dsimp only at hkt_eq hcov ⊢ <;> omega
        | false =>
            set s : QuietStreak3Rec := ⟨et, e_p, kt, k_p, bv⟩
            by_cases hc : t₂ + 16 ≤ t_stop
            · obtain ⟨m₃, hm₃_lo, hm₃_hi, hm₃_alive, hml_c⟩ :=
                minLoud3_pick_child (v := v) (a := a) hc hm₂_alive (by omega)
              change minLoud3 t_stop v a t₂ m₂ =
                (if isQuiet3 e_c k_c a then 0 else 1) +
                  minLoud3 t_stop v a (t₂ + b₂ + 2) m₃ at hml_c
              rw [hqc] at hml_c; simp only [Bool.false_eq_true, ↓reduceIte] at hml_c
              obtain ⟨t_end, m_end, streaks, hte, hte16, hlea, hme, hval, hlen, hbots, htops, hcov⟩ :=
                exists_quiet3_streak_decomp_go t_stop v a ha3 (t₂ + b₂ + 2) m₃
                  (by omega) hm₃_alive (by omega) none trivial
              have hval' : IsValidDisjointStreaks3 t_stop a (streaks ++ [s]) := by
                constructor
                · intro x hx
                  rw [List.mem_append, List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · exact hval.1 x hx
                  · exact ⟨hkt6, hkt_kp, hep1, hep_et, het, hbv0, hbv3, hbv_abs, hbv_dvd⟩
                · rw [List.pairwise_append]
                  refine ⟨hval.2, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
                  simp only [List.mem_singleton] at hy; subst hy
                  have htx := htops x hx
                  dsimp only [s] at htx ⊢; omega
              have hsp_eq : spanSumK3 (streaks ++ [s]) = spanSumK3 streaks + (k_p - kt) := by
                simp [spanSumK3, s]
              refine ⟨t_end, m_end, streaks ++ [s], hte, hte16, hlea, by omega, hval',
                by rw [List.length_append, List.length_singleton, hchild_ml, hml_c]; omega,
                by intro x hx; rw [List.mem_append, List.mem_singleton] at hx
                   rcases hx with hx | rfl
                   · exact hbots x hx
                   · dsimp only [s]; omega,
                by intro x hx; rw [List.mem_append, List.mem_singleton] at hx
                   rcases hx with hx | rfl
                   · have htx := htops x hx; cases cur <;> dsimp only at hkt_eq ⊢ <;> omega
                   · cases cur <;> dsimp only [s] at hkt_eq ⊢ <;> omega,
                by rw [hsp_eq, hchild_ml, hml_c]
                   have hb₃ := forcedOnes_le_two (t₂ + b₂ + 2) m₃
                   cases cur <;> dsimp only at hkt_eq hcov ⊢ <;> omega⟩
            · refine ⟨t₂, m₂, [s], ht₂_le, by omega, hm₂_alive, by omega,
                ⟨by intro x hx; simp only [List.mem_singleton] at hx; subst hx
                    exact ⟨hkt6, hkt_kp, hep1, hep_et, het, hbv0, hbv3, hbv_abs, hbv_dvd⟩,
                 List.pairwise_singleton _ _⟩,
                by simp,
                by intro x hx; simp only [List.mem_singleton] at hx; subst hx; dsimp only [s]; omega,
                by intro x hx; simp only [List.mem_singleton] at hx; subst hx
                   cases cur <;> dsimp only [s] at hkt_eq ⊢ <;> omega,
                by simp only [spanSumK3, List.map_singleton, List.sum_singleton, s]
                   cases cur <;> dsimp only at hkt_eq ⊢ <;> omega⟩
    | false =>
        -- Current node is loud: close cur (if any) and recurse with none
        simp only [hq, Bool.false_eq_true, ↓reduceIte] at hchild_ml
        obtain ⟨t_end, m_end, streaks, hte, hte16, hlea, hme, hval, hlen, hbots, htops, hcov⟩ :=
          hstep_rec none trivial
        cases cur with
        | none =>
            refine ⟨t_end, m_end, streaks, hte, hte16, hlea, by omega, hval,
              by rw [hchild_ml]; omega,
              hbots,
              by intro x hx; have := htops x hx; dsimp only at this ⊢; omega,
              by rw [hchild_ml]; dsimp only at hcov ⊢; omega⟩
        | some c =>
            rcases c with ⟨et, eb, kt, kb, bv⟩
            rcases hcur with ⟨hkt6, hkb, heb1, heb_et, het, hbv0, hbv3, hbv_abs, hbv_dvd, heb_eq, hkb_eq, _⟩
            set s : QuietStreak3Rec := ⟨et, eb, kt, kb, bv⟩
            have hval' : IsValidDisjointStreaks3 t_stop a (streaks ++ [s]) := by
              constructor
              · intro x hx
                rw [List.mem_append, List.mem_singleton] at hx
                rcases hx with hx | rfl
                · exact hval.1 x hx
                · exact ⟨hkt6, hkb, heb1, heb_et, het, hbv0, hbv3, hbv_abs, hbv_dvd⟩
              · rw [List.pairwise_append]
                refine ⟨hval.2, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
                simp only [List.mem_singleton] at hy; subst hy
                have htx := htops x hx
                dsimp only [s] at htx ⊢; omega
            have hsp_eq : spanSumK3 (streaks ++ [s]) = spanSumK3 streaks + (kb - kt) := by
              simp [spanSumK3, s]
            refine ⟨t_end, m_end, streaks ++ [s], hte, hte16, hlea, by omega, hval',
              by rw [List.length_append, List.length_singleton, hchild_ml]; omega,
              by intro x hx; rw [List.mem_append, List.mem_singleton] at hx
                 rcases hx with hx | rfl
                 · exact hbots x hx
                 · dsimp only [s]; omega,
              by intro x hx; rw [List.mem_append, List.mem_singleton] at hx
                 rcases hx with hx | rfl
                 · have := htops x hx; omega
                 · dsimp only [s]; exact le_rfl,
              by rw [hsp_eq, hchild_ml]; dsimp only at hcov ⊢; omega⟩
  · simp only [minLoud3, h, ↓reduceDIte]
    cases cur with
    | none =>
        exact ⟨t, m + forcedOnes t m, [], ht_le, by omega,
          hle.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)),
          Nat.le_add_right _ _,
          ⟨by simp, List.Pairwise.nil⟩, by simp, by simp, by simp,
          by simp [spanSumK3]⟩
    | some c =>
        rcases c with ⟨et, eb, kt, kb, bv⟩
        rcases hcur with ⟨hkt6, hkb, heb1, heb_et, het, hbv0, hbv3, hbv_abs, hbv_dvd, heb_eq, hkb_eq, _⟩
        set s : QuietStreak3Rec := ⟨et, eb, kt, kb, bv⟩
        have hb := forcedOnes_le_two t m
        refine ⟨t, m + forcedOnes t m, [s], ht_le, by omega,
          hle.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)),
          Nat.le_add_right _ _,
          ⟨by intro x hx; simp only [List.mem_singleton] at hx; subst hx
              exact ⟨hkt6, hkb, heb1, heb_et, het, hbv0, hbv3, hbv_abs, hbv_dvd⟩,
           List.pairwise_singleton _ _⟩,
          by simp,
          by intro x hx; simp only [List.mem_singleton] at hx; subst hx; dsimp only [s]; omega,
          by intro x hx; simp only [List.mem_singleton] at hx; subst hx; dsimp only [s]; exact le_rfl,
          by simp only [spanSumK3, List.map_singleton, List.sum_singleton, s]; omega⟩
termination_by t_stop - t
decreasing_by all_goals omega

/-- **Exact Quiet-Streak Extraction (`0` Axioms):**
Every alive node `(t, m)` with `v + 5 ≤ m` achieves an endpoint `(t_end, m_end)` near `t_stop`
whose `k`-depth above `m + 1 - v` is covered by at most `minLoud3 + 1` pairwise disjoint
maximal `h₃ = 5` quiet streaks. -/
theorem exists_quiet3_streak_decomp_of_minLoud3 (t_stop v a : ℕ) (ha3 : ¬ (3 ∣ a))
    (t m : ℕ) (ht_le : t ≤ t_stop) (hle : 2 ^ t ≤ 3 ^ m) (hvm : v + 5 ≤ m) :
    ∃ (t_end m_end : ℕ) (streaks : List QuietStreak3Rec),
      t_end ≤ t_stop ∧ t_stop < t_end + 16 ∧ 2 ^ t_end ≤ 3 ^ m_end ∧
      m ≤ m_end ∧
      IsValidDisjointStreaks3 t_stop a streaks ∧
      streaks.length ≤ minLoud3 t_stop v a t m + 1 ∧
      (∀ s ∈ streaks, s.k_bot ≤ m_end + 1 - v) ∧
      (m_end + 1 - v) - (m + 1 - v) ≤ 8 * minLoud3 t_stop v a t m + 20 + spanSumK3 streaks := by
  obtain ⟨t_end, m_end, streaks, hte, hte16, hlea, hme, hval, hlen, hbots, _, hcov⟩ :=
    exists_quiet3_streak_decomp_go t_stop v a ha3 t m ht_le hle hvm none trivial
  have hb := forcedOnes_le_two t m
  dsimp only at hcov
  exact ⟨t_end, m_end, streaks, hte, hte16, hlea, hme, hval, hlen, hbots, by omega⟩

/-- Descend from any alive node `(t, m)` with `m ≤ v + 8` along minimizing children until
entering the active `3`-adic depth regime `v + 5 ≤ m₀ ≤ v + 8` (guaranteed whenever
`3 ^ (v + 16) ≤ 2 ^ t_stop`, using `2 ^ 15 < 3 ^ 10`). -/
theorem exists_entry_ge_v5_of_minLoud3 (t_stop v a : ℕ)
    (hdepth : 3 ^ (v + 16) ≤ 2 ^ t_stop)
    (t m : ℕ) (ht_le : t ≤ t_stop) (hle : 2 ^ t ≤ 3 ^ m) (hm_hi : m ≤ v + 8) :
    ∃ t₀ m₀ : ℕ, t₀ ≤ t_stop ∧ 2 ^ t₀ ≤ 3 ^ m₀ ∧ v + 5 ≤ m₀ ∧ m₀ ≤ v + 8 ∧
      minLoud3 t_stop v a t₀ m₀ ≤ minLoud3 t_stop v a t m := by
  by_cases hvm : v + 5 ≤ m
  · exact ⟨t, m, ht_le, hle, hvm, hm_hi, le_rfl⟩
  · have h16 : t + 16 ≤ t_stop := by
      by_contra hlt; push Not at hlt
      have h2s : 2 ^ t_stop ≤ 2 ^ (t + 15) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2m : 2 ^ (t + 15) < 3 ^ (m + 10) := by
        rw [pow_add, pow_add]
        have h15_10 : 2 ^ 15 < 3 ^ 10 := by decide
        exact (Nat.mul_le_mul_right _ hle).trans_lt (Nat.mul_lt_mul_of_pos_left h15_10 (by positivity))
      have h3m : 3 ^ (m + 10) ≤ 3 ^ (v + 16) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    set b := forcedOnes t m
    set t₁ := t + b
    set m₁ := m + b
    set t₂ := t₁ + 2
    have hb := forcedOnes_le_two t m
    have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
    have hml_eq : minLoud3 t_stop v a t m =
        (if v + 5 ≤ m₁ then (if isQuiet3 (t_stop - t₁) (m₁ + 1 - v) a then 0 else 1) else 0) +
          min (if 2 ^ t₂ < 3 ^ m₁ then minLoud3 t_stop v a t₂ m₁
               else minLoud3 t_stop v a t₂ (m₁ + 1))
            (min (minLoud3 t_stop v a t₂ (m₁ + 1)) (minLoud3 t_stop v a t₂ (m₁ + 2))) := by
      rw [minLoud3]; simp only [h16, ↓reduceDIte]; rfl
    have hle_m1 : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
      have : 2 ^ t₂ < 3 ^ (m₁ + 1) := by
        rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
      exact this.le
    have hle_m2 : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) :=
      hle_m1.trans (Nat.pow_le_pow_right (by decide) (by omega))
    set M0 := if 2 ^ t₂ < 3 ^ m₁ then minLoud3 t_stop v a t₂ m₁
              else minLoud3 t_stop v a t₂ (m₁ + 1)
    set M1 := minLoud3 t_stop v a t₂ (m₁ + 1)
    set M2 := minLoud3 t_stop v a t₂ (m₁ + 2)
    have hpick : ∃ m₂ : ℕ, m₁ ≤ m₂ ∧ m₂ ≤ m₁ + 2 ∧ 2 ^ t₂ ≤ 3 ^ m₂ ∧
        minLoud3 t_stop v a t₂ m₂ ≤ minLoud3 t_stop v a t m := by
      have hge : min M0 (min M1 M2) ≤ minLoud3 t_stop v a t m := by rw [hml_eq]; omega
      by_cases h0 : M0 ≤ min M1 M2
      · rw [min_eq_left h0] at hge
        dsimp only [M0] at hge
        split_ifs at hge with ha
        · exact ⟨m₁, le_rfl, by omega, ha.le, hge⟩
        · exact ⟨m₁ + 1, by omega, by omega, hle_m1, hge⟩
      · rw [min_eq_right (by omega : min M1 M2 ≤ M0)] at hge
        by_cases h1 : M1 ≤ M2
        · rw [min_eq_left h1] at hge; exact ⟨m₁ + 1, by omega, by omega, hle_m1, hge⟩
        · rw [min_eq_right (by omega : M2 ≤ M1)] at hge
          exact ⟨m₁ + 2, by omega, le_rfl, hle_m2, hge⟩
    obtain ⟨m₂, hm₂_lo, hm₂_hi, hm₂_alive, hm₂_le⟩ := hpick
    have hm₂_v8 : m₂ ≤ v + 8 := by omega
    obtain ⟨t₀, m₀, ht₀, hle₀, hvm₀, hm₀_hi, hml₀⟩ :=
      exists_entry_ge_v5_of_minLoud3 t_stop v a hdepth t₂ m₂ (by omega) hm₂_alive hm₂_v8
    exact ⟨t₀, m₀, ht₀, hle₀, hvm₀, hm₀_hi, hml₀.trans hm₂_le⟩
termination_by t_stop - t
decreasing_by omega

end

end CollatzAnalytic.ThreeAdicBallotSupermartingaleAndStreaksBase

/- APAF Bioinformatics | ThreeAdicBallotSupermartingaleAndStreaksBase.lean | Approved | 2026-12-20 -/
