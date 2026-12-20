/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TruncatedBallotSupermartingaleBase
import CollatzAnalytic.AdaptiveQuietStreakAndRidoutH7Base

/-!
# `minLoud` Path Supermartingale, Disjoint Quiet-Streak Decomposition, & `2`-Adic Interval Peeling (`#604` Base)

Unconditional (`0`-axiom) foundations for `#604` directly on the actual unweighted Collatz
strict-ballot tree `C_L`:
1. `minLoud`: minimum loud-step count along any root-to-stop path in the adaptive `Δ ∈ {2, 3, 4}`
   supermartingale tree.
2. `ballotAdaptU2Stop_le_lamBal_pow_minLoud`: exact `0`-axiom bound
   `ballotAdaptU2Stop L L_eff t_stop t m r ≤ lamBal ^ (minLoud L_eff t_stop r t m)`.
3. `QuietStreakRec`, `spanSum`, `IsValidDisjointStreaks`, and
   `exists_quiet_streak_decomp_of_minLoud`: decomposes any path into `s ≤ minLoud + 1` pairwise
   disjoint maximal `h = 7` quiet streaks satisfying exact telescoping and
   `t_stop - t ≤ 8 * minLoud + 23 + spanSum streaks`.
4. `two_pow_dvd_of_mul_dvd_of_lt` and `peel_disjoint_streaks_step`: exact `2`-adic
   interval-merging peeling eliminating diagonal collisions while losing at most `C_tot` span.
-/

namespace CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.TruncatedBallotSupermartingaleBase

/-! ## 1. `minLoud` Path-Level Supermartingale (`0` Axioms) -/

/-- Minimum number of non-quiet (`isQuiet7 = false`) steps along any root-to-stop path in the
adaptive `Δ ∈ {2, 3, 4}` strict-ballot tree. -/
def minLoud (L_eff t_stop r t m : ℕ) : ℕ :=
  if h : t + 16 ≤ t_stop then
    let b := forcedOnes t m
    let t₁ := t + b
    let m₁ := m + b
    let t₂ := t₁ + 2
    let best_sub :=
      min (if 2 ^ t₂ < 3 ^ m₁ then minLoud L_eff t_stop r t₂ m₁
           else minLoud L_eff t_stop r t₂ (m₁ + 1))
        (min (minLoud L_eff t_stop r t₂ (m₁ + 1)) (minLoud L_eff t_stop r t₂ (m₁ + 2)))
    (if isQuiet7 (L_eff - t₁) m₁ r then 0 else 1) + best_sub
  else 0
termination_by t_stop - t
decreasing_by all_goals omega

/-- **Path-Level Supermartingale Bound (`0` Axioms):**
Every alive node obeys `ballotAdaptU2Stop L L_eff t_stop t m r ≤ lamBal ^ (minLoud L_eff t_stop r t m)`. -/
theorem ballotAdaptU2Stop_le_lamBal_pow_minLoud (L L_eff t_stop r : ℕ)
    (htstop : t_stop ≤ L_eff) (hL : L_eff ≤ L)
    (t m : ℕ) (hle : 2 ^ t ≤ 3 ^ m) :
    ballotAdaptU2Stop L L_eff t_stop t m r ≤ lamBal ^ (minLoud L_eff t_stop r t m) := by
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
    set best_sub : ℕ :=
      min (if 2 ^ t₂ < 3 ^ m₁ then minLoud L_eff t_stop r t₂ m₁
           else minLoud L_eff t_stop r t₂ (m₁ + 1))
        (min (minLoud L_eff t_stop r t₂ (m₁ + 1)) (minLoud L_eff t_stop r t₂ (m₁ + 2)))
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
      dsimp only [w0, w1, w2]; field_simp [ne_of_gt hcnt_pos]; linarith
    have h0_bd : w0 * ballotAdaptU2Stop L L_eff t_stop t₂ m₁ r ≤ w0 * lamBal ^ best_sub := by
      dsimp only [w0]; split_ifs with ha
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hih := ballotAdaptU2Stop_le_lamBal_pow_minLoud L L_eff t_stop r htstop hL t₂ m₁ ha.le
        have hle_b : best_sub ≤ minLoud L_eff t_stop r t₂ m₁ := by
          dsimp only [best_sub]; simp only [ha, ↓reduceIte]; exact min_le_left _ _
        exact hih.trans (pow_le_pow_of_le_one lamBal_pos.le lamBal_lt_one.le hle_b)
      · simp
    have h1_bd : ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r ≤ lamBal ^ best_sub := by
      have hih := ballotAdaptU2Stop_le_lamBal_pow_minLoud L L_eff t_stop r htstop hL t₂ (m₁ + 1) hle_m1
      have hle_b : best_sub ≤ minLoud L_eff t_stop r t₂ (m₁ + 1) := by
        dsimp only [best_sub]; exact (min_le_right _ _).trans (min_le_left _ _)
      exact hih.trans (pow_le_pow_of_le_one lamBal_pos.le lamBal_lt_one.le hle_b)
    have h2_bd : ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 2) r ≤ lamBal ^ best_sub := by
      have hih := ballotAdaptU2Stop_le_lamBal_pow_minLoud L L_eff t_stop r htstop hL t₂ (m₁ + 2) hle_m2
      have hle_b : best_sub ≤ minLoud L_eff t_stop r t₂ (m₁ + 2) := by
        dsimp only [best_sub]; exact (min_le_right _ _).trans (min_le_right _ _)
      exact hih.trans (pow_le_pow_of_le_one lamBal_pos.le lamBal_lt_one.le hle_b)
    have hu1_nn := ballotAdaptU2Stop_nonneg L L_eff t_stop t₂ (m₁ + 1) r
    have hw2_nn : 0 ≤ w2 := by dsimp only [w2]; positivity
    have hml_eq : minLoud L_eff t_stop r t m =
        (if isQuiet7 (L_eff - t₁) m₁ r then 0 else 1) + best_sub := by
      rw [minLoud]; simp only [h.1, ↓reduceDIte]; rfl
    rw [hml_eq]
    cases hq : isQuiet7 (L_eff - t₁) m₁ r with
    | true =>
        simp only [↓reduceIte, zero_add]
        have hcos := Real.abs_cos_le_one
          (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))
        have hm1 : (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) /
              ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
            ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r ≤ 2 * w1 * lamBal ^ best_sub := by
          calc _ ≤ (2 * w1 * 1) * ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) hu1_nn
            _ ≤ 2 * w1 * lamBal ^ best_sub := by
                simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_bd (by positivity)
        calc w0 * ballotAdaptU2Stop L L_eff t_stop t₂ m₁ r +
              (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) /
                ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
                ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r +
              w2 * ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 2) r
            ≤ w0 * lamBal ^ best_sub + 2 * w1 * lamBal ^ best_sub + w2 * lamBal ^ best_sub := by
                linarith [mul_le_mul_of_nonneg_left h2_bd hw2_nn]
          _ = lamBal ^ best_sub := by linear_combination lamBal ^ best_sub * hsum_one
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pow_add, pow_one]
        have hcos := abs_cos_le_of_not_isQuiet7 (n := L_eff - t₁) (j := m₁) (r := r) (by omega) hq
        have hp01_ge : (1 : ℝ) / 11 ≤ w1 := by
          have h11 : ballotCount t₁ m₁ (L - t₁) ≤ 11 * ballotCount t₂ (m₁ + 1) (L - t₂) := by
            have hlen : L - t₁ = (L - t₂) + 2 := by omega
            rw [hlen]; exact ballotCount_le_eleven_mul_mid hint
          dsimp only [w1]
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 11) hcnt_pos]
          have h11_r : (ballotCount t₁ m₁ (L - t₁) : ℝ) ≤
              11 * (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) := by exact_mod_cast h11
          linarith
        have hwt_le : w0 + 2 * w1 * Real.cos (Real.pi / 128) + w2 ≤ lamBal := by
          unfold lamBal
          have hd_pos : 0 < 1 - Real.cos (Real.pi / 128) := sub_pos.mpr cos_pi_div_128_lt_one
          nlinarith
        have hm1 : (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) /
              ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
            ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r ≤
            2 * w1 * Real.cos (Real.pi / 128) * lamBal ^ best_sub := by
          calc _ ≤ (2 * w1 * Real.cos (Real.pi / 128)) *
                ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) hu1_nn
            _ ≤ 2 * w1 * Real.cos (Real.pi / 128) * lamBal ^ best_sub :=
                mul_le_mul_of_nonneg_left h1_bd (mul_nonneg (by positivity) cos_pi_div_128_nonneg)
        calc w0 * ballotAdaptU2Stop L L_eff t_stop t₂ m₁ r +
              (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) /
                ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
                ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r +
              w2 * ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 2) r
            ≤ (w0 + 2 * w1 * Real.cos (Real.pi / 128) + w2) * lamBal ^ best_sub := by
                linarith [mul_le_mul_of_nonneg_left h2_bd hw2_nn]
          _ ≤ lamBal * lamBal ^ best_sub :=
                mul_le_mul_of_nonneg_right hwt_le (pow_nonneg lamBal_pos.le _)
  · have hml0 : minLoud L_eff t_stop r t m = 0 := by
      by_cases hr : t + 16 ≤ t_stop
      · exfalso; exact h ⟨hr, htstop, hL⟩
      · unfold minLoud; simp [hr]
    rw [hml0, pow_zero]
termination_by t_stop - t
decreasing_by all_goals omega

/-! ## 2. Maximal Disjoint Quiet-Streak Decomposition (`0` Axioms) -/

/-- One maximal `h = 7` quiet streak `[a_bot, b_top]` locked onto odd bottom residue `b_val`. -/
structure QuietStreakRec where
  a_bot : ℕ
  b_top : ℕ
  m_bot : ℕ
  b_val : ℤ

/-- Total bit span covered by a list of quiet streaks. -/
def spanSum (l : List QuietStreakRec) : ℕ :=
  (l.map (fun s => s.b_top - s.a_bot)).sum

/-- Validity invariant for pairwise disjoint, descending-ordered `h = 7` quiet streaks. -/
def IsValidDisjointStreaks (L_eff C_lo K_eff r : ℕ) (l : List QuietStreakRec) : Prop :=
  (∀ s ∈ l,
    10 ≤ s.a_bot ∧ s.a_bot ≤ s.b_top ∧ C_lo ≤ s.b_top ∧ s.b_top ≤ L_eff ∧
    1 + s.m_bot ≤ L_eff ∧ 2 ^ K_eff < 3 ^ (1 + s.m_bot) ∧
    s.b_val ≠ 0 ∧ |s.b_val| < (2 : ℤ) ^ (s.a_bot - 7) ∧
    (2 : ℤ) ^ s.b_top ∣ ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r : ℤ))) ∧
  l.Pairwise (fun s₁ s₂ => s₂.b_top ≤ s₁.a_bot)

/-- Exact anchored step depth `t₁ = t + forcedOnes t m` while inside the active band. -/
def tAnchor (t_stop t m : ℕ) : ℕ :=
  if t + 16 ≤ t_stop then t + forcedOnes t m else t

private lemma minLoud_pick_child (L_eff t_stop r t m : ℕ)
    (hrange : t + 16 ≤ t_stop) (hle : 2 ^ t ≤ 3 ^ m) :
    let b := forcedOnes t m
    let t₁ := t + b
    let m₁ := m + b
    let t₂ := t₁ + 2
    ∃ a : ℕ, a ≤ 2 ∧ 2 ^ t₂ ≤ 3 ^ (m₁ + a) ∧
      minLoud L_eff t_stop r t m =
        (if isQuiet7 (L_eff - t₁) m₁ r then 0 else 1) + minLoud L_eff t_stop r t₂ (m₁ + a) := by
  dsimp only
  set b := forcedOnes t m
  set t₁ := t + b
  set m₁ := m + b
  set t₂ := t₁ + 2
  have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
  have h1_le : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
    have h1 : 2 ^ t₂ < 3 ^ (m₁ + 1) := by
      rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
    exact h1.le
  have h2_le : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) := le_trans h1_le (Nat.pow_le_pow_right (by decide) (by omega))
  set m0_val := if 2 ^ t₂ < 3 ^ m₁ then minLoud L_eff t_stop r t₂ m₁
    else minLoud L_eff t_stop r t₂ (m₁ + 1)
  set m1_val := minLoud L_eff t_stop r t₂ (m₁ + 1)
  set m2_val := minLoud L_eff t_stop r t₂ (m₁ + 2)
  have hml : minLoud L_eff t_stop r t m =
      (if isQuiet7 (L_eff - t₁) m₁ r then 0 else 1) + min m0_val (min m1_val m2_val) := by
    rw [minLoud]; simp only [hrange, ↓reduceDIte]; rfl
  by_cases h0 : m0_val ≤ min m1_val m2_val
  · by_cases ha : 2 ^ t₂ < 3 ^ m₁
    · refine ⟨0, by omega, by simpa using ha.le, ?_⟩
      rw [hml, min_eq_left h0]
      simp only [m0_val, ha, ↓reduceIte, add_zero]
    · refine ⟨1, by omega, h1_le, ?_⟩
      rw [hml, min_eq_left h0]
      simp only [m0_val, ha, ↓reduceIte]
  · have h12 : min m1_val m2_val ≤ m0_val := le_of_not_ge h0
    by_cases h1 : m1_val ≤ m2_val
    · refine ⟨1, by omega, h1_le, ?_⟩
      rw [hml, min_eq_right h12, min_eq_left h1]
    · refine ⟨2, by omega, h2_le, ?_⟩
      rw [hml, min_eq_right h12, min_eq_right (le_of_not_ge h1)]

private lemma three_pow_gt_two_pow_K {K_eff t m b : ℕ}
    (hKt : K_eff ≤ t) (hle : 2 ^ t ≤ 3 ^ m) : 2 ^ K_eff < 3 ^ (1 + (m + b)) := by
  have h1 : 2 ^ K_eff ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) hKt
  have h2 : 3 ^ m < 3 ^ (1 + (m + b)) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-- Exact head-merging recursive path decomposition into pairwise disjoint maximal `h = 7`
quiet streaks anchored at `tAnchor t_stop t m`. -/
private theorem exists_quiet_streak_decomp_aux (L_eff t_stop C_lo K_eff r : ℕ)
    (hband : t_stop + C_lo ≤ L_eff) (hClo : 14 ≤ C_lo) (hr_odd : Odd r)
    (t m : ℕ) (hKt : K_eff ≤ t) (hle : 2 ^ t ≤ 3 ^ m) (hmt : m ≤ t) :
    ∃ streaks : List QuietStreakRec,
      IsValidDisjointStreaks L_eff C_lo K_eff r streaks ∧
      (∀ s ∈ streaks, s.b_top ≤ L_eff - tAnchor t_stop t m) ∧
      (if t + 16 ≤ t_stop ∧ isQuiet7 (L_eff - (t + forcedOnes t m)) (m + forcedOnes t m) r = true then
        ∃ hd tl, streaks = hd :: tl ∧
          hd.b_top = L_eff - (t + forcedOnes t m) ∧
          m + forcedOnes t m ≤ hd.m_bot ∧
          signedRes (L_eff - (t + forcedOnes t m)) (m + forcedOnes t m) r =
            (3 : ℤ) ^ (hd.m_bot - (m + forcedOnes t m)) * hd.b_val ∧
          streaks.length ≤ minLoud L_eff t_stop r t m + 1
      else
        streaks.length ≤ minLoud L_eff t_stop r t m) ∧
      t_stop - tAnchor t_stop t m ≤
        8 * minLoud L_eff t_stop r t m + 17 + spanSum streaks +
          (if t + 16 ≤ t_stop ∧ isQuiet7 (L_eff - (t + forcedOnes t m)) (m + forcedOnes t m) r = true
           then 4 else 0) := by
  by_cases hrange : t + 16 ≤ t_stop
  · set b := forcedOnes t m
    set t₁ := t + b
    set m₁ := m + b
    set t₂ := t₁ + 2
    have hb := forcedOnes_le_two t m
    have hta_eq : tAnchor t_stop t m = t₁ := by unfold tAnchor; simp [hrange, t₁, b]
    obtain ⟨a, ha, ha_alive, hml_step⟩ := minLoud_pick_child L_eff t_stop r t m hrange hle
    have hsub := exists_quiet_streak_decomp_aux L_eff t_stop C_lo K_eff r hband hClo hr_odd
      t₂ (m₁ + a) (by omega) ha_alive (by omega)
    obtain ⟨sub, ⟨hsub_mem, hsub_pw⟩, hsub_btop, hsub_case, hsub_cov⟩ := hsub
    set b' := forcedOnes t₂ (m₁ + a)
    have hb' := forcedOnes_le_two t₂ (m₁ + a)
    have hta_ch_lo : t₂ ≤ tAnchor t_stop t₂ (m₁ + a) := by
      unfold tAnchor; split_ifs <;> omega
    have hta_ch_hi : tAnchor t_stop t₂ (m₁ + a) ≤ t₁ + 4 := by
      unfold tAnchor; split_ifs <;> omega
    cases hq_cur : isQuiet7 (L_eff - t₁) m₁ r with
    | false =>
        have hml_eq : minLoud L_eff t_stop r t m = 1 + minLoud L_eff t_stop r t₂ (m₁ + a) := by
          simpa [hq_cur, t₁, m₁, t₂, b] using hml_step
        refine ⟨sub, ⟨hsub_mem, hsub_pw⟩, ?_, ?_, ?_⟩
        · intro s hs; rw [hta_eq]; exact (hsub_btop s hs).trans (by omega)
        · simp only [hrange, Bool.false_eq_true, and_false, ↓reduceIte]
          split_ifs at hsub_case <;> omega
        · simp only [hrange, Bool.false_eq_true, and_false, ↓reduceIte, add_zero]
          rw [hta_eq, hml_eq]
          split_ifs at hsub_cov <;> omega
    | true =>
        have hml_eq : minLoud L_eff t_stop r t m = minLoud L_eff t_stop r t₂ (m₁ + a) := by
          simpa [hq_cur, t₁, m₁, t₂, b] using hml_step
        by_cases hchq : t₂ + 16 ≤ t_stop ∧
            isQuiet7 (L_eff - (t₂ + b')) (m₁ + a + b') r = true
        · simp only [hchq] at hsub_case hsub_cov
          obtain ⟨hd, tl, hsub_eq, hhd_b, hhd_m, hhd_sr, hsub_len⟩ := hsub_case
          have hhd_mem : hd ∈ sub := by rw [hsub_eq]; simp
          obtain ⟨ha10, hab, hcb, hbl, hmL, h3K, hbnz, hbabs, _hbdvd⟩ := hsub_mem hd hhd_mem
          set hd' : QuietStreakRec := { hd with b_top := L_eff - t₁ }
          have hta_ch_eq : tAnchor t_stop t₂ (m₁ + a) = t₂ + b' := by
            unfold tAnchor; simp [hchq.1, b']
          have hforc : signedRes (L_eff - t₁) m₁ r =
              (3 : ℤ) ^ (a + b') * signedRes (L_eff - (t₂ + b')) (m₁ + a + b') r := by
            have h := h7_adaptive_parent_child_forcing
              (n_chi := L_eff - (t₂ + b')) (dn := 2 + b') (dj := a + b') (j := m₁) (r := r)
              (by omega) (by omega) (by omega)
              (by rw [show L_eff - (t₂ + b') + (2 + b') = L_eff - t₁ by omega]; exact hq_cur)
              (by rw [show m₁ + (a + b') = m₁ + a + b' by omega]; exact hchq.2)
            rw [show L_eff - (t₂ + b') + (2 + b') = L_eff - t₁ by omega,
              show m₁ + (a + b') = m₁ + a + b' by omega] at h
            exact h
          have hsr' : signedRes (L_eff - t₁) m₁ r = (3 : ℤ) ^ (hd.m_bot - m₁) * hd.b_val := by
            rw [hforc, hhd_sr, ← mul_assoc, ← pow_add,
              show a + b' + (hd.m_bot - (m₁ + a + b')) = hd.m_bot - m₁ by omega]
          have hdvd' : (2 : ℤ) ^ (L_eff - t₁) ∣
              ((3 : ℤ) ^ (1 + hd.m_bot) * hd.b_val - (r : ℤ)) := by
            have htop := two_pow_dvd_three_pow_mul_signedRes_sub (L_eff - t₁) m₁ r
            rw [hsr'] at htop
            have heq : (3 : ℤ) ^ (1 + m₁) * ((3 : ℤ) ^ (hd.m_bot - m₁) * hd.b_val) - (r : ℤ) =
                (3 : ℤ) ^ (1 + hd.m_bot) * hd.b_val - (r : ℤ) := by
              rw [← mul_assoc, ← pow_add, show 1 + m₁ + (hd.m_bot - m₁) = 1 + hd.m_bot by omega]
            rwa [heq] at htop
          have hspan_eq : spanSum (hd' :: tl) = spanSum sub + (2 + b') := by
            rw [hsub_eq]; simp only [spanSum, List.map_cons, List.sum_cons, hd']; omega
          refine ⟨hd' :: tl, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | htl
            · exact ⟨ha10, by dsimp only [hd']; omega, by dsimp only [hd']; omega,
                by dsimp only [hd']; omega, hmL, h3K, hbnz, hbabs, hdvd'⟩
            · exact hsub_mem s (by rw [hsub_eq]; exact List.mem_cons_of_mem _ htl)
          · rw [hsub_eq] at hsub_pw
            exact List.pairwise_cons.mpr ⟨(List.pairwise_cons.mp hsub_pw).1,
              (List.pairwise_cons.mp hsub_pw).2⟩
          · intro s hs; rw [hta_eq]
            rcases List.mem_cons.mp hs with rfl | htl
            · dsimp only [hd']; exact le_rfl
            · exact (hsub_btop s (by rw [hsub_eq]; exact List.mem_cons_of_mem _ htl)).trans
                (by omega)
          · simp only [hrange, and_self, ↓reduceIte]
            refine ⟨hd', tl, rfl, rfl, by dsimp only [hd']; omega, hsr', ?_⟩
            rw [hsub_eq] at hsub_len; simp only [List.length_cons] at hsub_len ⊢; omega
          · simp only [hrange, and_self, ↓reduceIte]
            rw [hta_eq, hml_eq, hspan_eq]; rw [hta_ch_eq] at hsub_cov
            simp only [if_true, and_self] at hsub_cov ⊢
            omega
        · simp only [hchq, ↓reduceIte] at hsub_case
          simp only [hchq, ↓reduceIte, add_zero] at hsub_cov
          set s_new : QuietStreakRec :=
            { a_bot := L_eff - t₁, b_top := L_eff - t₁, m_bot := m₁,
              b_val := signedRes (L_eff - t₁) m₁ r }
          have hs_odd : s_new.b_val % 2 ≠ 0 := signedRes_odd (by omega) hr_odd
          have hs_ne : s_new.b_val ≠ 0 := by omega
          have hs_abs : |s_new.b_val| < (2 : ℤ) ^ (s_new.a_bot - 7) := by
            unfold isQuiet7 at hq_cur; exact of_decide_eq_true hq_cur
          have hs_dvd : (2 : ℤ) ^ s_new.b_top ∣
              ((3 : ℤ) ^ (1 + s_new.m_bot) * s_new.b_val - (r : ℤ)) :=
            two_pow_dvd_three_pow_mul_signedRes_sub (L_eff - t₁) m₁ r
          have hspan_eq : spanSum (s_new :: sub) = spanSum sub := by
            simp only [spanSum, List.map_cons, List.sum_cons, s_new, Nat.sub_self, zero_add]
          refine ⟨s_new :: sub, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact ⟨by dsimp only [s_new]; omega, le_rfl,
                by dsimp only [s_new]; omega, by dsimp only [s_new]; omega,
                by dsimp only [s_new]; omega,
                three_pow_gt_two_pow_K hKt hle, hs_ne, hs_abs, hs_dvd⟩
            · exact hsub_mem s hs'
          · exact List.pairwise_cons.mpr ⟨fun s hs =>
              (hsub_btop s hs).trans (by dsimp only [s_new]; omega), hsub_pw⟩
          · intro s hs; rw [hta_eq]
            rcases List.mem_cons.mp hs with rfl | hs'
            · dsimp only [s_new]; exact le_rfl
            · exact (hsub_btop s hs').trans (by omega)
          · simp only [hrange, and_self, ↓reduceIte]
            refine ⟨s_new, sub, rfl, rfl, le_rfl, by rw [Nat.sub_self, pow_zero, one_mul], ?_⟩
            simp only [List.length_cons]; omega
          · simp only [hrange, and_self, ↓reduceIte]
            rw [hta_eq, hml_eq, hspan_eq]
            omega
  · have hta_eq : tAnchor t_stop t m = t := by unfold tAnchor; simp [hrange]
    have hcond : ¬ (t + 16 ≤ t_stop ∧
        isQuiet7 (L_eff - (t + forcedOnes t m)) (m + forcedOnes t m) r = true) := by simp [hrange]
    refine ⟨[], ⟨by simp, List.Pairwise.nil⟩, by simp, ?_, ?_⟩
    · simp [hcond]
    · simp only [hcond, ↓reduceIte, add_zero, hta_eq, spanSum, List.map_nil, List.sum_nil]; omega
termination_by t_stop - t
decreasing_by omega

/-- **Maximal Disjoint Quiet-Streak Decomposition (`0` Axioms):**
Every alive node `(t, m)` produces `streaks` with `IsValidDisjointStreaks`,
`streaks.length ≤ minLoud + 1`, and `t_stop - t ≤ 8 * minLoud + 23 + spanSum streaks`. -/
theorem exists_quiet_streak_decomp_of_minLoud (L_eff t_stop C_lo K_eff r : ℕ)
    (hband : t_stop + C_lo ≤ L_eff) (hClo : 14 ≤ C_lo) (hr_odd : Odd r)
    (t m : ℕ) (hKt : K_eff ≤ t) (hle : 2 ^ t ≤ 3 ^ m) (hmt : m ≤ t) :
    ∃ streaks : List QuietStreakRec,
      IsValidDisjointStreaks L_eff C_lo K_eff r streaks ∧
      streaks.length ≤ minLoud L_eff t_stop r t m + 1 ∧
      t_stop - t ≤ 8 * minLoud L_eff t_stop r t m + 23 + spanSum streaks := by
  obtain ⟨streaks, hval, _, hcase, hcov⟩ :=
    exists_quiet_streak_decomp_aux L_eff t_stop C_lo K_eff r hband hClo hr_odd t m hKt hle hmt
  have hlen : streaks.length ≤ minLoud L_eff t_stop r t m + 1 := by
    split_ifs at hcase
    · obtain ⟨_, _, _, _, _, _, hl⟩ := hcase; exact hl
    · omega
  have hta_le : tAnchor t_stop t m ≤ t + 2 := by
    have hb := forcedOnes_le_two t m
    unfold tAnchor; split_ifs <;> omega
  have hspan_cov : t_stop - t ≤ 8 * minLoud L_eff t_stop r t m + 23 + spanSum streaks := by
    split_ifs at hcov <;> omega
  exact ⟨streaks, hval, hlen, hspan_cov⟩

/-- **Maximal Disjoint Quiet-Streak Decomposition with Top Bound (`0` Axioms):**
Same as `exists_quiet_streak_decomp_of_minLoud`, additionally exposing `∀ s ∈ streaks, s.b_top ≤ L_eff - t`. -/
theorem exists_quiet_streak_decomp_with_top_bound (L_eff t_stop C_lo K_eff r : ℕ)
    (hband : t_stop + C_lo ≤ L_eff) (hClo : 14 ≤ C_lo) (hr_odd : Odd r)
    (t m : ℕ) (hKt : K_eff ≤ t) (hle : 2 ^ t ≤ 3 ^ m) (hmt : m ≤ t) :
    ∃ streaks : List QuietStreakRec,
      IsValidDisjointStreaks L_eff C_lo K_eff r streaks ∧
      (∀ s ∈ streaks, s.b_top ≤ L_eff - t) ∧
      streaks.length ≤ minLoud L_eff t_stop r t m + 1 ∧
      t_stop - t ≤ 8 * minLoud L_eff t_stop r t m + 23 + spanSum streaks := by
  obtain ⟨streaks, hval, htop, hcase, hcov⟩ :=
    exists_quiet_streak_decomp_aux L_eff t_stop C_lo K_eff r hband hClo hr_odd t m hKt hle hmt
  have hlen : streaks.length ≤ minLoud L_eff t_stop r t m + 1 := by
    split_ifs at hcase
    · obtain ⟨_, _, _, _, _, _, hl⟩ := hcase; exact hl
    · omega
  have hta_ge : t ≤ tAnchor t_stop t m := by
    unfold tAnchor; split_ifs <;> omega
  have hta_le : tAnchor t_stop t m ≤ t + 2 := by
    have hb := forcedOnes_le_two t m
    unfold tAnchor; split_ifs <;> omega
  have hspan_cov : t_stop - t ≤ 8 * minLoud L_eff t_stop r t m + 23 + spanSum streaks := by
    split_ifs at hcov <;> omega
  exact ⟨streaks, hval, fun s hs => (htop s hs).trans (by omega), hlen, hspan_cov⟩

/-! ## 3. `2`-Adic Interval-Merging Peeling Step (`0` Axioms) -/

/-- Cancelling a nonzero factor `|α| < 2 ^ C_tot` from `(2 : ℤ) ^ B ∣ α * x`. -/
lemma two_pow_dvd_of_mul_dvd_of_lt {B C_tot : ℕ} {α x : ℤ}
    (hα : α ≠ 0) (hα_lt : α.natAbs < 2 ^ C_tot) (hdvd : (2 : ℤ) ^ B ∣ α * x) :
    (2 : ℤ) ^ (B - C_tot) ∣ x := by
  by_cases hBC : C_tot ≤ B
  · obtain ⟨w, a_odd, ha_odd, hfac⟩ := nat_factor_two_pow_odd (Int.natAbs_ne_zero.mpr hα)
    have hw_lt : w < C_tot := by
      have ha_pos : 1 ≤ a_odd := by rcases ha_odd with ⟨k, rfl⟩; omega
      have h2w_lt : 2 ^ w < 2 ^ C_tot := by
        have : 2 ^ w ≤ α.natAbs := by rw [hfac]; exact Nat.le_mul_of_pos_right _ ha_pos
        omega
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2w_lt
    have hnat : 2 ^ B ∣ α.natAbs * x.natAbs := by
      have h1 : ((2 ^ B : ℕ) : ℤ) ∣ α * x := by simpa using hdvd
      have h2 : ((2 ^ B : ℕ) : ℤ).natAbs ∣ (α * x).natAbs := Int.natAbs_dvd_natAbs.mpr h1
      rwa [Int.natAbs_natCast, Int.natAbs_mul] at h2
    have hsub : 2 ^ w * 2 ^ (B - C_tot) ∣ 2 ^ B := by
      rw [← pow_add]; exact pow_dvd_pow 2 (by omega)
    have h1 : 2 ^ w * 2 ^ (B - C_tot) ∣ 2 ^ w * (a_odd * x.natAbs) := by
      rw [hfac, mul_assoc] at hnat; exact hsub.trans hnat
    have h2 : 2 ^ (B - C_tot) ∣ a_odd * x.natAbs :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ w)).mp h1
    have hcop : Nat.Coprime (2 ^ (B - C_tot)) a_odd := by
      refine Nat.Coprime.pow_left _ ?_
      exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by
        rcases ha_odd with ⟨k, rfl⟩; omega)
    have h3 : 2 ^ (B - C_tot) ∣ x.natAbs := hcop.dvd_of_dvd_mul_left h2
    have h4 : ((2 ^ (B - C_tot) : ℕ) : ℤ) ∣ ((x.natAbs : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h3
    rw [Nat.cast_pow, Nat.cast_ofNat] at h4
    exact (Int.dvd_natAbs).mp h4
  · rw [show B - C_tot = 0 by omega, pow_zero]; exact one_dvd x

private lemma spanSum_pairwise_le :
    ∀ (l : List QuietStreakRec) (hi lo : ℕ),
      (∀ s ∈ l, s.a_bot ≤ s.b_top ∧ lo ≤ s.a_bot ∧ s.b_top ≤ hi) →
      l.Pairwise (fun s₁ s₂ => s₂.b_top ≤ s₁.a_bot) →
      spanSum l ≤ hi - lo
  | [], _, _, _, _ => Nat.zero_le _
  | [s], hi, lo, hmem, _ => by
      have hs := hmem s (by simp)
      simp only [spanSum, List.map_singleton, List.sum_singleton]; omega
  | s₁ :: s₂ :: rest, hi, lo, hmem, hpw => by
      have hs1 := hmem s₁ (by simp)
      have hs2 := hmem s₂ (by simp)
      have hpw1 := List.pairwise_cons.mp hpw
      have h12 : s₂.b_top ≤ s₁.a_bot := hpw1.1 s₂ (by simp)
      have hrest : spanSum (s₂ :: rest) ≤ s₂.b_top - lo :=
        spanSum_pairwise_le (s₂ :: rest) s₂.b_top lo
          (fun s hs => by
            have hm := hmem s (List.mem_cons_of_mem _ hs)
            rcases List.mem_cons.mp hs with rfl | ht
            · exact ⟨hm.1, hm.2.1, le_rfl⟩
            · exact ⟨hm.1, hm.2.1, ((List.pairwise_cons.mp hpw1.2).1 s ht).trans hs2.1⟩)
          hpw1.2
      simp only [spanSum, List.map_cons, List.sum_cons] at hrest ⊢; omega

private lemma spanSum_slice_le (l : List QuietStreakRec)
    (hmem : ∀ s ∈ l, s.a_bot ≤ s.b_top)
    (hpw : l.Pairwise (fun s₁ s₂ => s₂.b_top ≤ s₁.a_bot))
    (i k : ℕ) (hik : i < k) (hk : k < l.length) :
    spanSum ((l.drop i).take (k + 1 - i)) ≤ l[i].b_top - l[k].a_bot := by
  have hpw_idx : ∀ a b : ℕ, (ha : a < l.length) → (hb : b < l.length) → a < b →
      l[b].b_top ≤ l[a].a_bot :=
    fun a b ha hb hab => (List.pairwise_iff_getElem.mp hpw) a b ha hb hab
  have hmid_pw : ((l.drop i).take (k + 1 - i)).Pairwise (fun s₁ s₂ => s₂.b_top ≤ s₁.a_bot) :=
    (hpw.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  refine spanSum_pairwise_le _ l[i].b_top l[k].a_bot ?_ hmid_pw
  intro s hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  rw [List.length_take, List.length_drop] at hj
  have hj_lt : j < k + 1 - i := by omega
  have hidx_lt : i + j < l.length := by omega
  rw [List.getElem_take, List.getElem_drop]
  refine ⟨hmem l[i + j] (List.getElem_mem hidx_lt), ?_, ?_⟩
  · by_cases heq : i + j = k
    · subst heq; exact le_rfl
    · exact (hmem l[k] (List.getElem_mem hk)).trans (hpw_idx (i + j) k hidx_lt hk (by omega))
  · by_cases hj0 : j = 0
    · subst hj0; simp
    · exact (hpw_idx i (i + j) (by omega) hidx_lt (by omega)).trans
        (hmem l[i] (List.getElem_mem (by omega)))

private lemma list_split_three {α : Type*} (l : List α) (i j : ℕ) (hij : i ≤ j) :
    l = l.take i ++ (l.drop i).take (j - i) ++ l.drop j := by
  have h1 : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
  have h2 : l.take j = (l.take j).take i ++ (l.take j).drop i := (List.take_append_drop i _).symm
  rw [List.take_take, Nat.min_eq_left hij, List.drop_take] at h2
  conv_lhs => rw [h1, h2]

private lemma peel_rebuild_valid_and_span {L_eff C_lo K_eff r C_tot : ℕ}
    (l : List QuietStreakRec) (i₀ k : ℕ) (hik : i₀ < k) (hk : k < l.length)
    (hval : IsValidDisjointStreaks L_eff C_lo K_eff r l)
    (hdvd_uk : (2 : ℤ) ^ (l[i₀].b_top - C_tot) ∣
      ((3 : ℤ) ^ (1 + l[k].m_bot) * l[k].b_val - (r : ℤ))) :
    let new_b := max l[k].b_top (l[i₀].b_top - C_tot)
    let l' := l.take i₀ ++ [{ l[k] with b_top := new_b }] ++ l.drop (k + 1)
    1 ≤ l'.length ∧ l'.length < l.length ∧
      IsValidDisjointStreaks L_eff C_lo K_eff r l' ∧
      spanSum l ≤ spanSum l' + C_tot := by
  dsimp only
  obtain ⟨hmem, hpw⟩ := hval
  have hpw_idx : ∀ a b : ℕ, (ha : a < l.length) → (hb : b < l.length) → a < b →
      l[b].b_top ≤ l[a].a_bot :=
    fun a b ha hb hab => (List.pairwise_iff_getElem.mp hpw) a b ha hb hab
  have hk_v := hmem l[k] (List.getElem_mem hk)
  have hi0_v := hmem l[i₀] (List.getElem_mem (by omega))
  set new_b : ℕ := max l[k].b_top (l[i₀].b_top - C_tot)
  set sk' : QuietStreakRec := { l[k] with b_top := new_b }
  set pref := l.take i₀
  set suff := l.drop (k + 1)
  set l' := pref ++ [sk'] ++ suff
  have hlen_l' : l'.length = i₀ + 1 + (l.length - (k + 1)) := by
    simp only [l', pref, suff, List.length_append, List.length_take, List.length_drop,
      List.length_singleton]
    omega
  have hnew_b_le : new_b ≤ l[i₀].b_top :=
    max_le ((hpw_idx i₀ k (by omega) hk hik).trans hi0_v.2.1) (Nat.sub_le _ _)
  have hsk'_dvd : (2 : ℤ) ^ sk'.b_top ∣
      ((3 : ℤ) ^ (1 + sk'.m_bot) * sk'.b_val - (r : ℤ)) := by
    dsimp only [sk', new_b]
    rcases max_choice l[k].b_top (l[i₀].b_top - C_tot) with heq | heq
    · rw [heq]; exact hk_v.2.2.2.2.2.2.2.2
    · rw [heq]; exact hdvd_uk
  have hval' : IsValidDisjointStreaks L_eff C_lo K_eff r l' := by
    refine ⟨?_, ?_⟩
    · intro s hs
      have hsplit : s ∈ pref ∨ s = sk' ∨ s ∈ suff := by
        simp only [l', List.mem_append, List.mem_singleton] at hs; tauto
      rcases hsplit with hp | rfl | hsuf
      · exact hmem s (List.mem_of_mem_take hp)
      · exact ⟨hk_v.1, hk_v.2.1.trans (le_max_left _ _), hk_v.2.2.1.trans (le_max_left _ _),
          hnew_b_le.trans hi0_v.2.2.2.1, hk_v.2.2.2.2.1, hk_v.2.2.2.2.2.1,
          hk_v.2.2.2.2.2.2.1, hk_v.2.2.2.2.2.2.2.1, hsk'_dvd⟩
      · exact hmem s (List.mem_of_mem_drop hsuf)
    · have hpw_pref : pref.Pairwise (fun s₁ s₂ => s₂.b_top ≤ s₁.a_bot) :=
        hpw.sublist (List.take_sublist _ _)
      have hpw_suff : suff.Pairwise (fun s₁ s₂ => s₂.b_top ≤ s₁.a_bot) :=
        hpw.sublist (List.drop_sublist _ _)
      have hpref_vs_sk : ∀ s ∈ pref, sk'.b_top ≤ s.a_bot := fun s hs => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
        have hj_lt : j < i₀ := by dsimp only [pref] at hj; rw [List.length_take] at hj; omega
        rw [List.getElem_take]
        exact hnew_b_le.trans (hpw_idx j i₀ (by omega) (by omega) hj_lt)
      have hsk_vs_suff : ∀ s ∈ suff, s.b_top ≤ sk'.a_bot := fun s hs => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
        dsimp only [suff] at hj ⊢
        rw [List.length_drop] at hj; rw [List.getElem_drop]
        exact hpw_idx k (k + 1 + j) hk (by omega) (by omega)
      have hpref_vs_suff : ∀ s₁ ∈ pref, ∀ s₂ ∈ suff, s₂.b_top ≤ s₁.a_bot := fun s₁ h1 s₂ h2 =>
        (hsk_vs_suff s₂ h2).trans ((hk_v.2.1.trans (le_max_left _ _)).trans (hpref_vs_sk s₁ h1))
      rw [show l' = pref ++ ([sk'] ++ suff) by simp [l', List.append_assoc]]
      refine List.pairwise_append.mpr ⟨hpw_pref, List.pairwise_cons.mpr ⟨hsk_vs_suff, hpw_suff⟩, ?_⟩
      intro s₁ h1 s₂ h2
      rcases List.mem_cons.mp h2 with rfl | h2'
      · exact hpref_vs_sk s₁ h1
      · exact hpref_vs_suff s₁ h1 s₂ h2'
  have hspan_le : spanSum l ≤ spanSum l' + C_tot := by
    have hsplit_l := list_split_three l i₀ (k + 1) (by omega)
    have hmid_span : spanSum ((l.drop i₀).take (k + 1 - i₀)) ≤ l[i₀].b_top - l[k].a_bot :=
      spanSum_slice_le l (fun s hs => (hmem s hs).2.1) hpw i₀ k hik hk
    have hsum_l : spanSum l =
        spanSum pref + spanSum ((l.drop i₀).take (k + 1 - i₀)) + spanSum suff := by
      conv_lhs => rw [hsplit_l]
      simp only [spanSum, List.map_append, List.sum_append]; rfl
    have hsum_l' : spanSum l' = spanSum pref + (new_b - l[k].a_bot) + spanSum suff := by
      simp only [l', sk', spanSum, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
    have hnew_gap : l[i₀].b_top - l[k].a_bot ≤ (new_b - l[k].a_bot) + C_tot := by
      have := le_max_right l[k].b_top (l[i₀].b_top - C_tot); omega
    omega
  exact ⟨by omega, by omega, hval', hspan_le⟩

/-- **`2`-Adic Interval-Merging Peeling Step (`0` Axioms):**
Given any non-trivial linear relation `∑ α_i (3^{1+m_i} b_i - r) = 0` with `|α_i| < 2^{C_tot}`
across valid disjoint quiet streaks `l` (and odd `1 ≤ r < 2^{K_eff}`), merges `[i₀, k]` into a
single valid streak losing at most `C_tot` total bit span and strictly reducing `l.length`. -/
theorem peel_disjoint_streaks_step {L_eff C_lo K_eff r C_tot : ℕ}
    {l : List QuietStreakRec}
    (hval : IsValidDisjointStreaks L_eff C_lo K_eff r l)
    (_hr_pos : 1 ≤ r) (hr_lt : r < 2 ^ K_eff)
    (α : Fin l.length → ℤ)
    (hsum : ∑ i : Fin l.length, α i * ((3 : ℤ) ^ (1 + l[i].m_bot) * l[i].b_val - (r : ℤ)) = 0)
    (hα_bd : ∀ i : Fin l.length, (α i).natAbs < 2 ^ C_tot)
    (hact : ∃ i : Fin l.length, α i ≠ 0) :
    ∃ l' : List QuietStreakRec,
      1 ≤ l'.length ∧ l'.length < l.length ∧
      IsValidDisjointStreaks L_eff C_lo K_eff r l' ∧
      spanSum l ≤ spanSum l' + C_tot := by
  have hmem := hval.1
  have hpw := hval.2
  have hpw_idx : ∀ i j : Fin l.length, i < j → l[j].b_top ≤ l[i].a_bot :=
    fun i j hij => (List.pairwise_iff_getElem.mp hpw) i.val j.val i.isLt j.isLt hij
  have hb_mono : ∀ i j : Fin l.length, i ≤ j → l[j].b_top ≤ l[i].b_top := fun i j hij => by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hpw_idx i j hlt).trans (hmem l[i] (List.getElem_mem i.isLt)).2.1
  let S_act : Finset (Fin l.length) := Finset.univ.filter (fun i => α i ≠ 0)
  have hS_ne : S_act.Nonempty := by
    obtain ⟨i, hi⟩ := hact; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let k : Fin l.length := S_act.max' hS_ne
  have hk_mem : k ∈ S_act := Finset.max'_mem S_act hS_ne
  have hαk_ne : α k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hsum_act : ∑ i ∈ S_act, α i * ((3 : ℤ) ^ (1 + l[i].m_bot) * l[i].b_val - (r : ℤ)) = 0 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have : α i = 0 := by
      by_contra hnz; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩)
    simp [this]
  let S_prev : Finset (Fin l.length) := S_act.erase k
  have hS2_ne : S_prev.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsingle : S_act = {k} := by
      ext i; simp only [Finset.mem_singleton]
      constructor
      · intro hi; by_contra hne
        have : i ∈ S_prev := Finset.mem_erase.mpr ⟨hne, hi⟩
        rw [hemp] at this; exact Finset.notMem_empty i this
      · rintro rfl; exact hk_mem
    rw [hsingle, Finset.sum_singleton] at hsum_act
    have heq_ur : (3 : ℤ) ^ (1 + l[k].m_bot) * l[k].b_val = (r : ℤ) := by
      have := (mul_eq_zero.mp hsum_act).resolve_left hαk_ne; linarith
    have hk_v := hmem l[k] (List.getElem_mem k.isLt)
    have h3_le_r : 3 ^ (1 + l[k].m_bot) ≤ r := by
      have hnat := congrArg Int.natAbs heq_ur
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hnat
      have hb1 : 1 ≤ l[k].b_val.natAbs := Int.natAbs_pos.mpr hk_v.2.2.2.2.2.2.1
      have h3eq : ((3 : ℤ).natAbs) = 3 := rfl
      rw [h3eq] at hnat; nlinarith
    omega
  let i₀ : Fin l.length := S_prev.max' hS2_ne
  have hi0_mem : i₀ ∈ S_prev := Finset.max'_mem S_prev hS2_ne
  have hi0_lt_k : i₀ < k :=
    lt_of_le_of_ne (Finset.le_max' S_act i₀ (Finset.mem_of_mem_erase hi0_mem))
      (Finset.ne_of_mem_erase hi0_mem)
  have hdvd_prev : (2 : ℤ) ^ l[i₀].b_top ∣
      ∑ i ∈ S_prev, α i * ((3 : ℤ) ^ (1 + l[i].m_bot) * l[i].b_val - (r : ℤ)) := by
    refine Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right ?_ _
    have hle_i : i ≤ i₀ := Finset.le_max' S_prev i hi
    have hpow_le : l[i₀].b_top ≤ l[i].b_top := hb_mono i i₀ hle_i
    exact (pow_dvd_pow (2 : ℤ) hpow_le).trans (hmem l[i] (List.getElem_mem i.isLt)).2.2.2.2.2.2.2.2
  have hsum_split : α k * ((3 : ℤ) ^ (1 + l[k].m_bot) * l[k].b_val - (r : ℤ)) =
      -(∑ i ∈ S_prev, α i * ((3 : ℤ) ^ (1 + l[i].m_bot) * l[i].b_val - (r : ℤ))) := by
    have h := Finset.add_sum_erase S_act
      (fun i => α i * ((3 : ℤ) ^ (1 + l[i].m_bot) * l[i].b_val - (r : ℤ))) hk_mem
    linarith
  have hdvd_uk : (2 : ℤ) ^ (l[i₀.val].b_top - C_tot) ∣
      ((3 : ℤ) ^ (1 + l[k.val].m_bot) * l[k.val].b_val - (r : ℤ)) :=
    two_pow_dvd_of_mul_dvd_of_lt hαk_ne (hα_bd k) (by
      show (2 : ℤ) ^ l[i₀].b_top ∣ α k * ((3 : ℤ) ^ (1 + l[k].m_bot) * l[k].b_val - (r : ℤ))
      rw [hsum_split]; exact dvd_neg.mpr hdvd_prev)
  exact ⟨_, peel_rebuild_valid_and_span l i₀.val k.val hi0_lt_k k.isLt hval hdvd_uk⟩

end

end CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase

/- APAF Bioinformatics | MultiStreakIntervalPeelingAndMinLoudBase.lean | Approved | 2026-12-20 -/
