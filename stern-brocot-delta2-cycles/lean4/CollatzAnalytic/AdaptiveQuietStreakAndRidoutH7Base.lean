/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdaptiveBallotSupermartingaleBase
import CollatzAnalytic.QuietStreakDriftAndRidoutCapBase

/-!
# Adaptive `h = 7` Quiet-Streak Lookahead, Bounded-Streak Decay, & Ridout Cap (`#602` Base 3)

Continuation of `AdaptiveBallotSupermartingaleBase`:
- `qAh7`, `exists_quiet7_chain_of_qAh7`, `ballotAdaptU2_bounded_streak_decay`
- `ridout_caps_qAh7_of_schlickewei`
-/

namespace CollatzAnalytic.AdaptiveQuietStreakAndRidoutH7Base

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.TwoAdicValuationPeelingBase
open CollatzAnalytic.SchlickeweiOrderedSlackBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
open CollatzAnalytic.QuietStreakDriftAndRidoutCapBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase

/-! ## 3. Adaptive Lookahead `qAh7`, Bounded-Streak Decay, & `n = 1` Ridout Cap -/

/-- Maximum contiguous `h = 7` adaptive quiet-chain length starting at `(t, m)`. -/
def qAh7 (L_eff r t m : ℕ) : ℕ :=
  if h : t + 16 ≤ L_eff then
    let b := forcedOnes t m
    let t₁ := t + b
    let m₁ := m + b
    let t₂ := t₁ + 2
    if isQuiet7 (L_eff - t₁) m₁ r then
      1 + max (if 2 ^ t₂ < 3 ^ m₁ then qAh7 L_eff r t₂ m₁ else 0)
        (max (qAh7 L_eff r t₂ (m₁ + 1)) (qAh7 L_eff r t₂ (m₁ + 2)))
    else 0
  else 0
termination_by L_eff - t
decreasing_by all_goals omega

/-- Exact chain extraction from `qAh7`: any `d = qAh7 L_eff r t m ≥ 1` locks the top signed
residue directly onto an `h = 7` quiet bottom residue `b_bot` via `b_top = 3^(j_bot - m₁) * b_bot`. -/
theorem exists_quiet7_chain_of_qAh7 (L_eff r t m : ℕ)
    (hle : 2 ^ t ≤ 3 ^ m) (hmt : m ≤ t) (hpos : 1 ≤ qAh7 L_eff r t m) :
    let b := forcedOnes t m
    let t₁ := t + b
    let m₁ := m + b
    let d := qAh7 L_eff r t m
    ∃ (n_bot_s j_bot : ℕ),
      10 ≤ n_bot_s ∧
      n_bot_s + 2 * (d - 1) ≤ L_eff - t₁ ∧
      m₁ ≤ j_bot ∧ j_bot ≤ L_eff ∧
      isQuiet7 n_bot_s j_bot r = true ∧
      signedRes (L_eff - t₁) m₁ r =
        (3 : ℤ) ^ (j_bot - m₁) * signedRes n_bot_s j_bot r := by
  have hpos' := hpos
  unfold qAh7 at hpos'
  by_cases hrange : t + 16 ≤ L_eff
  · simp only [hrange, ↓reduceDIte] at hpos'
    by_cases hq_cur : isQuiet7 (L_eff - (t + forcedOnes t m)) (m + forcedOnes t m) r = true
    · dsimp only
      set b := forcedOnes t m
      set t₁ := t + b
      set m₁ := m + b
      set t₂ := t₁ + 2
      set d := qAh7 L_eff r t m
      have hb := forcedOnes_le_two t m
      have hd_eq : d = 1 + max (if 2 ^ t₂ < 3 ^ m₁ then qAh7 L_eff r t₂ m₁ else 0)
          (max (qAh7 L_eff r t₂ (m₁ + 1)) (qAh7 L_eff r t₂ (m₁ + 2))) := by
        change qAh7 L_eff r t m = _
        rw [qAh7]; simp only [hrange, ↓reduceDIte]
        have : isQuiet7 (L_eff - t₁) m₁ r = true := hq_cur
        change (if isQuiet7 (L_eff - t₁) m₁ r then _ else 0) = _
        rw [this]; rfl
      by_cases hd1 : d = 1
      · refine ⟨L_eff - t₁, m₁, by omega, by omega, le_rfl, by omega, hq_cur, ?_⟩
        rw [Nat.sub_self, pow_zero, one_mul]
      · have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
        have h1_le : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
          have h1 : 2 ^ t₂ < 3 ^ (m₁ + 1) := by
            rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
          exact h1.le
        have h2_le : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) := le_trans h1_le (Nat.pow_le_pow_right (by decide) (by omega))
        have hstep : ∃ a : ℕ, a ≤ 2 ∧ 2 ^ t₂ ≤ 3 ^ (m₁ + a) ∧
            qAh7 L_eff r t₂ (m₁ + a) = d - 1 := by
          by_cases h0 : (if 2 ^ t₂ < 3 ^ m₁ then qAh7 L_eff r t₂ m₁ else 0) ≥
              max (qAh7 L_eff r t₂ (m₁ + 1)) (qAh7 L_eff r t₂ (m₁ + 2))
          · by_cases ha : 2 ^ t₂ < 3 ^ m₁
            · refine ⟨0, by omega, by simpa using ha.le, ?_⟩
              simp only [ha, ↓reduceIte] at h0 hd_eq; simp only [add_zero]; omega
            · simp only [ha, ↓reduceIte] at h0 hd_eq; omega
          · by_cases h1 : qAh7 L_eff r t₂ (m₁ + 1) ≥ qAh7 L_eff r t₂ (m₁ + 2)
            · exact ⟨1, by omega, h1_le, by omega⟩
            · exact ⟨2, by omega, h2_le, by omega⟩
        obtain ⟨a, ha, ha_alive, ha_q⟩ := hstep
        have ha_pos : 1 ≤ qAh7 L_eff r t₂ (m₁ + a) := by omega
        have hsub := exists_quiet7_chain_of_qAh7 L_eff r t₂ (m₁ + a) ha_alive (by omega) ha_pos
        dsimp only at hsub
        obtain ⟨n_bot_s, j_bot, hn_ge10, hn_ub, hj_lo, hj_hi, hqb, hch⟩ := hsub
        set b' := forcedOnes t₂ (m₁ + a)
        have hb' := forcedOnes_le_two t₂ (m₁ + a)
        have hchi_q : isQuiet7 (L_eff - (t₂ + b')) (m₁ + a + b') r = true := by
          have hap := ha_pos; unfold qAh7 at hap
          by_cases hr2 : t₂ + 16 ≤ L_eff
          · simp only [hr2, ↓reduceDIte] at hap
            cases hq2 : isQuiet7 (L_eff - (t₂ + b')) (m₁ + a + b') r
            · simp [b', hq2] at hap
            · rfl
          · simp [hr2] at hap
        have hdn_eq : L_eff - t₁ = (L_eff - (t₂ + b')) + (2 + b') := by omega
        have hn_chi_ge9 : 9 ≤ L_eff - (t₂ + b') := by omega
        have hforc : signedRes (L_eff - t₁) m₁ r =
            (3 : ℤ) ^ (a + b') * signedRes (L_eff - (t₂ + b')) (m₁ + a + b') r := by
          have h := h7_adaptive_parent_child_forcing
            (n_chi := L_eff - (t₂ + b')) (dn := 2 + b') (dj := a + b') (j := m₁) (r := r)
            hn_chi_ge9 (by omega) (by omega)
            (by rwa [← hdn_eq]) (by rwa [show m₁ + (a + b') = m₁ + a + b' by omega])
          rw [← hdn_eq, show m₁ + (a + b') = m₁ + a + b' by omega] at h
          exact h
        rw [ha_q] at hn_ub
        refine ⟨n_bot_s, j_bot, hn_ge10, by omega, by omega, hj_hi, hqb, ?_⟩
        rw [hforc, hch, ← mul_assoc, ← pow_add,
          show (a + b') + (j_bot - (m₁ + a + b')) = j_bot - m₁ by omega]
    · simp [hq_cur] at hpos'
  · simp [hrange] at hpos'
termination_by L_eff - t
decreasing_by omega

/-- **Bounded-Streak Decay Induction on the Actual Strict-Ballot Tree:**
If every reachable alive `(t', m')` from `(t, m)` has `qAh7 L_eff r t' m' ≤ d_max`, then with
`γ := lamBal ^ (1 / (d_max + 1))`,
`ballotAdaptU2 L L_eff t m r ≤ γ ^ ((L_eff - t) / 4 - 4 - qAh7 L_eff r t m)`. -/
theorem ballotAdaptU2_bounded_streak_decay (L L_eff r d_max : ℕ) (hL : L_eff ≤ L)
    (t m : ℕ) (hle : 2 ^ t ≤ 3 ^ m) (hmt : m ≤ t)
    (hcap : ∀ t' m' : ℕ, t ≤ t' → 2 ^ t' ≤ 3 ^ m' → m' ≤ t' → qAh7 L_eff r t' m' ≤ d_max) :
    ballotAdaptU2 L L_eff t m r ≤
      (lamBal ^ ((1 : ℝ) / ((d_max + 1 : ℕ) : ℝ))) ^
        (((L_eff - t : ℕ) : ℝ) / 4 - 4 - (qAh7 L_eff r t m : ℝ)) := by
  set γ : ℝ := lamBal ^ ((1 : ℝ) / ((d_max + 1 : ℕ) : ℝ))
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos lamBal_pos _
  have hγ_le1 : γ ≤ 1 := Real.rpow_le_one lamBal_pos.le lamBal_lt_one.le (by positivity)
  unfold ballotAdaptU2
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
    have hstep_ih : ∀ a : ℕ, a ≤ 2 → 2 ^ t₂ ≤ 3 ^ (m₁ + a) →
        ballotAdaptU2 L L_eff t₂ (m₁ + a) r ≤
          γ ^ (((L_eff - t₂ : ℕ) : ℝ) / 4 - 4 - (qAh7 L_eff r t₂ (m₁ + a) : ℝ)) :=
      fun a ha ha_le => ballotAdaptU2_bounded_streak_decay L L_eff r d_max hL t₂ (m₁ + a) ha_le
        (by omega) (fun t' m' ht' hm' hmt' => hcap t' m' (by omega) hm' hmt')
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
    have hdt_le4 : ((L_eff - t : ℕ) : ℝ) - ((L_eff - t₂ : ℕ) : ℝ) ≤ 4 := by
      have hsub : (L_eff - t) - (L_eff - t₂) ≤ 4 := by omega
      have h1 : (L_eff - t₂ : ℕ) ≤ L_eff - t := by omega
      have h2 : ((L_eff - t : ℕ) : ℝ) - ((L_eff - t₂ : ℕ) : ℝ) = (((L_eff - t) - (L_eff - t₂) : ℕ) : ℝ) :=
        (Nat.cast_sub h1).symm
      rw [h2]; exact_mod_cast hsub
    have hd01_nn : 0 ≤ w1 := by dsimp only [w1]; positivity
    have hd11_nn : 0 ≤ w2 := by dsimp only [w2]; positivity
    have hu1_nn := ballotAdaptU2_nonneg L L_eff t₂ (m₁ + 1) r
    cases hq_cur : isQuiet7 (L_eff - t₁) m₁ r with
    | true =>
        set q_top := qAh7 L_eff r t m
        have hqt_eq : q_top = 1 + max (if 2 ^ t₂ < 3 ^ m₁ then qAh7 L_eff r t₂ m₁ else 0)
            (max (qAh7 L_eff r t₂ (m₁ + 1)) (qAh7 L_eff r t₂ (m₁ + 2))) := by
          change qAh7 L_eff r t m = _
          rw [qAh7]; simp only [h.1, ↓reduceDIte]
          have : isQuiet7 (L_eff - t₁) m₁ r = true := hq_cur
          change (if isQuiet7 (L_eff - t₁) m₁ r then _ else 0) = _
          rw [this]; rfl
        have hbd_a : ∀ a : ℕ, a ≤ 2 → 2 ^ t₂ ≤ 3 ^ (m₁ + a) → (a = 0 → 2 ^ t₂ < 3 ^ m₁) →
            ballotAdaptU2 L L_eff t₂ (m₁ + a) r ≤
              γ ^ (((L_eff - t : ℕ) : ℝ) / 4 - 4 - (q_top : ℝ)) := fun a ha ha_le h0lt => by
          refine (hstep_ih a ha ha_le).trans ?_
          refine Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_le1 ?_
          have hqa : qAh7 L_eff r t₂ (m₁ + a) ≤ q_top - 1 := by
            interval_cases a
            · have hlt := h0lt rfl
              simp only [add_zero]
              rw [hqt_eq]; simp only [hlt, ↓reduceIte]; omega
            · omega
            · omega
          have hqa_r : (qAh7 L_eff r t₂ (m₁ + a) : ℝ) ≤ (q_top : ℝ) - 1 := by
            have h1 : 1 ≤ q_top := by omega
            have hc : (qAh7 L_eff r t₂ (m₁ + a) : ℝ) ≤ ((q_top - 1 : ℕ) : ℝ) := by exact_mod_cast hqa
            rwa [Nat.cast_sub h1, Nat.cast_one] at hc
          linarith
        have h0_bd : w0 * ballotAdaptU2 L L_eff t₂ m₁ r ≤
            w0 * γ ^ (((L_eff - t : ℕ) : ℝ) / 4 - 4 - (q_top : ℝ)) := by
          dsimp only [w0]; split_ifs with ha
          · exact mul_le_mul_of_nonneg_left
              (by simpa using hbd_a 0 (by omega) (by simpa using ha.le) (fun _ => ha)) (by positivity)
          · simp
        have h1_bd := hbd_a 1 (by omega) hle_m1 (by omega)
        have h2_bd := hbd_a 2 (by omega) hle_m2 (by omega)
        have hcos : |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))| ≤ 1 :=
          Real.abs_cos_le_one _
        set B_val : ℝ := γ ^ (((L_eff - t : ℕ) : ℝ) / 4 - 4 - (q_top : ℝ))
        have hB_nn : 0 ≤ B_val := Real.rpow_nonneg hγ_pos.le _
        calc w0 * ballotAdaptU2 L L_eff t₂ m₁ r +
              (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
                ballotAdaptU2 L L_eff t₂ (m₁ + 1) r +
              w2 * ballotAdaptU2 L L_eff t₂ (m₁ + 2) r
            ≤ w0 * B_val + 2 * w1 * B_val + w2 * B_val := by
                have hm1 : (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
                    ballotAdaptU2 L L_eff t₂ (m₁ + 1) r ≤ 2 * w1 * B_val := by
                  calc _ ≤ (2 * w1 * 1) * ballotAdaptU2 L L_eff t₂ (m₁ + 1) r :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) hu1_nn
                    _ ≤ 2 * w1 * B_val := by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_bd (by positivity)
                have hm2 : w2 * ballotAdaptU2 L L_eff t₂ (m₁ + 2) r ≤ w2 * B_val :=
                  mul_le_mul_of_nonneg_left h2_bd hd11_nn
                linarith
          _ = B_val := by linear_combination B_val * hsum_one
    | false =>
        have hq0 : qAh7 L_eff r t m = 0 := by unfold qAh7; simp [h.1, hq_cur, t₁, m₁, b]
        rw [hq0, Nat.cast_zero, sub_zero]
        have hbd_a : ∀ a : ℕ, a ≤ 2 → 2 ^ t₂ ≤ 3 ^ (m₁ + a) →
            ballotAdaptU2 L L_eff t₂ (m₁ + a) r ≤
              γ ^ (((L_eff - t₂ : ℕ) : ℝ) / 4 - 4 - (d_max : ℝ)) := fun a ha ha_le => by
          refine (hstep_ih a ha ha_le).trans ?_
          refine Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_le1 ?_
          have : (qAh7 L_eff r t₂ (m₁ + a) : ℝ) ≤ (d_max : ℝ) := by
            exact_mod_cast hcap t₂ (m₁ + a) (by omega) ha_le (by omega)
          linarith
        set B_val : ℝ := γ ^ (((L_eff - t₂ : ℕ) : ℝ) / 4 - 4 - (d_max : ℝ))
        have hB_nn : 0 ≤ B_val := Real.rpow_nonneg hγ_pos.le _
        have h0_bd : w0 * ballotAdaptU2 L L_eff t₂ m₁ r ≤ w0 * B_val := by
          dsimp only [w0]; split_ifs with ha
          · exact mul_le_mul_of_nonneg_left (by simpa using hbd_a 0 (by omega) (by simpa using ha.le)) (by positivity)
          · simp
        have h1_bd := hbd_a 1 (by omega) hle_m1
        have h2_bd := hbd_a 2 (by omega) hle_m2
        have hcos := abs_cos_le_of_not_isQuiet7 (n := L_eff - t₁) (j := m₁) (r := r) (by omega) hq_cur
        have hp01_ge : (1 : ℝ) / 11 ≤ w1 := by
          have h11 : ballotCount t₁ m₁ (L - t₁) ≤ 11 * ballotCount t₂ (m₁ + 1) (L - t₂) := by
            have hlen : L - t₁ = (L - t₂) + 2 := by omega
            rw [hlen]; exact ballotCount_le_eleven_mul_mid hint
          dsimp only [w1]
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 11) hcnt_pos]
          have h11_r : (ballotCount t₁ m₁ (L - t₁) : ℝ) ≤ 11 * (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) := by
            exact_mod_cast h11
          linarith
        have hwt_le : w0 + 2 * w1 * Real.cos (Real.pi / 128) + w2 ≤ lamBal := by
          unfold lamBal
          have hd_pos : 0 < 1 - Real.cos (Real.pi / 128) := sub_pos.mpr cos_pi_div_128_lt_one
          have hmul : (2 / 11 : ℝ) * (1 - Real.cos (Real.pi / 128)) ≤ 2 * w1 * (1 - Real.cos (Real.pi / 128)) := by
            nlinarith
          linarith
        have hstep1 :
            w0 * ballotAdaptU2 L L_eff t₂ m₁ r +
              (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
                ballotAdaptU2 L L_eff t₂ (m₁ + 1) r +
              w2 * ballotAdaptU2 L L_eff t₂ (m₁ + 2) r ≤
            lamBal * B_val := by
          have hm1 : (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
              ballotAdaptU2 L L_eff t₂ (m₁ + 1) r ≤ 2 * w1 * Real.cos (Real.pi / 128) * B_val := by
            calc _ ≤ (2 * w1 * Real.cos (Real.pi / 128)) * ballotAdaptU2 L L_eff t₂ (m₁ + 1) r :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) hu1_nn
              _ ≤ 2 * w1 * Real.cos (Real.pi / 128) * B_val :=
                  mul_le_mul_of_nonneg_left h1_bd (mul_nonneg (by positivity) cos_pi_div_128_nonneg)
          have hm2 : w2 * ballotAdaptU2 L L_eff t₂ (m₁ + 2) r ≤ w2 * B_val :=
            mul_le_mul_of_nonneg_left h2_bd hd11_nn
          have htot : w0 * ballotAdaptU2 L L_eff t₂ m₁ r +
              (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
                ballotAdaptU2 L L_eff t₂ (m₁ + 1) r +
              w2 * ballotAdaptU2 L L_eff t₂ (m₁ + 2) r ≤
              (w0 + 2 * w1 * Real.cos (Real.pi / 128) + w2) * B_val := by linarith
          exact htot.trans (mul_le_mul_of_nonneg_right hwt_le hB_nn)
        refine hstep1.trans ?_
        have hgam_pow : γ ^ ((d_max : ℝ) + 1) = lamBal := by
          dsimp only [γ]
          rw [← Real.rpow_mul lamBal_pos.le]
          have hne : ((d_max + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [show ((1 : ℝ) / ((d_max + 1 : ℕ) : ℝ)) * ((d_max : ℝ) + 1) = 1 by
            push_cast at hne ⊢; field_simp [hne], Real.rpow_one]
        rw [← hgam_pow, ← Real.rpow_add hγ_pos]
        refine Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_le1 ?_
        linarith
  · have hq0 : qAh7 L_eff r t m = 0 := by
      by_cases hr : t + 16 ≤ L_eff
      · exfalso; exact h ⟨hr, hL⟩
      · unfold qAh7; simp [hr]
    rw [hq0, Nat.cast_zero, sub_zero]
    have hlt16 : L_eff - t ≤ 15 := by omega
    have hneg : ((L_eff - t : ℕ) : ℝ) / 4 - 4 ≤ 0 := by
      have : ((L_eff - t : ℕ) : ℝ) ≤ 15 := by exact_mod_cast hlt16
      linarith
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ_pos hγ_le1 hneg
termination_by L_eff - t
decreasing_by all_goals omega

/-- **Ridout `n = 1` Adaptive `h = 7` Quiet-Streak Cap:**
Instantiating `#598`'s `SchlickeweiSAdicSubspaceProp` at `n = 1`, `cs = [-(r : ℤ)]` caps every
adaptive quiet streak `qAh7 L_eff r t m` starting with `J_max < m` at
`qAh7 ≤ (3 / 2) * ε * L_eff + C_rad` (reusing public `padicValNat_three_bound_of_dvd`). -/
theorem ridout_caps_qAh7_of_schlickewei
    (hSch : SchlickeweiSAdicSubspaceProp)
    {r : ℕ} (hr_odd : Odd r) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2) :
    ∃ (J_max : ℕ) (C_rad : ℝ), 0 ≤ C_rad ∧
      ∀ (L_eff t m : ℕ), 2 ^ t ≤ 3 ^ m → m ≤ t → J_max < m →
        (qAh7 L_eff r t m : ℝ) ≤ (3 / 2 : ℝ) * ε * (L_eff : ℝ) + C_rad := by
  have hr_pos : 1 ≤ r := by rcases hr_odd with ⟨k, rfl⟩; omega
  set B_ht : ℝ := max 1 (r : ℝ)
  have hBht_ge1 : 1 ≤ B_ht := le_max_left _ _
  have hBht_ger : (r : ℝ) ≤ B_ht := le_max_right _ _
  obtain ⟨H, hH_spec, hH_cover⟩ := hSch 1 (le_rfl) [-(r : ℤ)] rfl
    (by intro c hc; simp only [List.mem_singleton] at hc; subst hc; omega)
    B_ht 1 ε hBht_ge1 (by norm_num) hε
  let J_of : (ℤ × List ℤ) → ℕ := fun p =>
    match p.2 with
    | [b] => b.natAbs.factorization 3
    | _ => 0
  let J_max : ℕ := r.factorization 3 + H.sup J_of
  let C_rad : ℝ := 2 + Real.log (2 * B_ht) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_nn : 0 ≤ C_rad := by
    dsimp only [C_rad]
    have h2B : (1 : ℝ) ≤ 2 * B_ht := by linarith
    have := Real.log_nonneg h2B
    positivity
  refine ⟨J_max, C_rad, hC_nn, ?_⟩
  intro L_eff t m hle hmt hm_gt
  set d := qAh7 L_eff r t m
  by_cases hd0 : d = 0
  · rw [hd0, Nat.cast_zero]; positivity
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
  obtain ⟨n_bot_s, j_bot, hn_ge10, hn_ub, hj_lo, hj_hi, hqb, hch⟩ :=
    exists_quiet7_chain_of_qAh7 L_eff r t m hle hmt hd_pos
  set b := forcedOnes t m
  set t₁ := t + b
  set m₁ := m + b
  set n_top := L_eff - t₁
  set b_bot : ℤ := signedRes n_bot_s j_bot r
  have hb_odd : b_bot % 2 ≠ 0 := signedRes_odd (by omega) hr_odd
  have hb_abs_ge1 : (1 : ℤ) ≤ |b_bot| := Int.one_le_abs (by omega)
  have hb_lt : |b_bot| < (2 : ℤ) ^ (n_bot_s - 7) := by
    unfold isQuiet7 at hqb; exact of_decide_eq_true hqb
  set X₀ : ℤ := (3 : ℤ) ^ (1 + j_bot) * b_bot
  have hX0_odd : X₀ % 2 = 1 := by
    have h3odd : ∀ e : ℕ, ((3 : ℤ) ^ e) % 2 = 1 := fun e => by
      induction e with
      | zero => norm_num
      | succ e ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
    have hbo : b_bot % 2 = 1 := by omega
    rw [Int.mul_emod, h3odd (1 + j_bot), hbo]; norm_num
  have hdvd : (2 : ℤ) ^ n_top ∣ (X₀ + -(r : ℤ)) := by
    have htop := two_pow_dvd_three_pow_mul_signedRes_sub n_top m₁ r
    rw [hch] at htop
    have heq : (3 : ℤ) ^ (1 + m₁) * ((3 : ℤ) ^ (j_bot - m₁) * b_bot) - (r : ℤ) = X₀ + -(r : ℤ) := by
      dsimp only [X₀]; rw [← mul_assoc, ← pow_add, show 1 + m₁ + (j_bot - m₁) = 1 + j_bot by omega]
      ring
    rwa [heq] at htop
  obtain ⟨q_d, hqd_eq⟩ := hdvd
  have hqd_ne : q_d ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hqd_eq
    have heq_int : (3 : ℤ) ^ (1 + j_bot) * b_bot = (r : ℤ) := by linarith
    have hd_nat : 3 ^ (1 + j_bot) ∣ r := by
      refine ⟨b_bot.natAbs, ?_⟩
      have := congrArg Int.natAbs heq_int
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this.symm
    have hv := (Nat.factorization_le_iff_dvd (by positivity) (by omega)).mpr hd_nat 3
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self (by decide : Nat.Prime 3), mul_one] at hv
    omega
  have hqd_ge1 : (1 : ℤ) ≤ |q_d| := Int.one_le_abs hqd_ne
  have hnot_small : ¬ (|(b_bot : ℝ)| * 1 <
      (2 : ℝ) ^ n_top * (B_ht * (2 : ℝ) ^ n_top * |(q_d : ℝ)|) ^ (-ε)) := by
    intro hsmall
    let ts : List OrderedUnitTerm := [⟨-(r : ℤ), 0, 0⟩]
    have hht : ∀ tx ∈ ts, |(tx.eval : ℝ)| ≤ B_ht * (2 : ℝ) ^ n_top * |(q_d : ℝ)| := by
      intro tx hx; simp only [ts, List.mem_singleton] at hx; subst hx
      simp only [OrderedUnitTerm.eval, pow_zero, mul_one, Int.cast_neg, abs_neg, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg r)]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n_top := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ |(q_d : ℝ)| := by exact_mod_cast hqd_ge1
      have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ n_top * |(q_d : ℝ)| := by nlinarith
      nlinarith [show (0 : ℝ) ≤ B_ht by positivity]
    obtain ⟨p, hp_mem, hp_eq⟩ := hH_cover n_top X₀ q_d b_bot ts (by omega) hX0_odd hb_abs_ge1
      hqd_ge1 ⟨1 + j_bot, rfl⟩ rfl (by simpa [ts, unitSum, OrderedUnitTerm.eval] using hqd_eq) hht hsmall
    have hp_spec := hH_spec p hp_mem
    cases hb_list : p.2 with
    | nil => simp [hb_list] at hp_spec
    | cons bv rest =>
        have hrest : rest = [] := by
          have := hp_spec.1; rw [hb_list] at this; simpa using this
        subst hrest
        simp only [ts, hb_list, List.zipWith_cons_cons, List.zipWith_nil_left,
          List.sum_cons, List.sum_nil, add_zero, OrderedUnitTerm.eval, pow_zero, mul_one] at hp_eq
        by_cases hp1z : p.1 = 0
        · rw [hp1z, zero_mul, zero_add] at hp_eq
          have hbnz : bv ≠ 0 := by
            rcases hp_spec.2 with h1 | ⟨b', hb', hb'nz⟩
            · exact absurd hp1z h1
            · rw [hb_list] at hb'; simp at hb'; subst hb'; exact hb'nz
          have : bv * (r : ℤ) = 0 := by linarith
          rcases mul_eq_zero.mp this with hb0 | hr0
          · exact hbnz hb0
          · omega
        · have heq_b : p.1 * ((3 : ℤ) ^ (1 + j_bot) * b_bot) = bv * (r : ℤ) := by
            dsimp only [X₀] at hp_eq; linarith
          have hbnz : bv ≠ 0 := by
            intro hb0; rw [hb0, zero_mul] at heq_b
            rcases mul_eq_zero.mp heq_b with h1 | h2
            · exact hp1z h1
            · rcases mul_eq_zero.mp h2 with h3 | h4
              · exact absurd h3 (by positivity)
              · omega
          have hd_nat : 3 ^ (1 + j_bot) ∣ bv.natAbs * r := by
            have := congrArg Int.natAbs heq_b
            refine ⟨p.1.natAbs * b_bot.natAbs, ?_⟩
            simpa [Int.natAbs_mul, Int.natAbs_pow, mul_assoc, mul_left_comm, mul_comm] using this.symm
          have hv := padicValNat_three_bound_of_dvd (Int.natAbs_ne_zero.mpr hbnz) (by omega)
            (1 + j_bot) hd_nat
          have hj_sup : bv.natAbs.factorization 3 ≤ H.sup J_of := by
            have := Finset.le_sup (f := J_of) hp_mem
            simpa [J_of, hb_list] using this
          omega
  have hge : (2 : ℝ) ^ n_top * (B_ht * (2 : ℝ) ^ n_top * |(q_d : ℝ)|) ^ (-ε) ≤ |(b_bot : ℝ)| := by
    push Not at hnot_small; simpa using hnot_small
  have h2Tqd_le : (2 : ℝ) ^ n_top * |(q_d : ℝ)| ≤
      (2 * B_ht) * (3 : ℝ) ^ (1 + j_bot) * |(b_bot : ℝ)| := by
    have habs_eq : (2 : ℝ) ^ n_top * |(q_d : ℝ)| = |(X₀ : ℝ) - (r : ℝ)| := by
      have hr_eq : (2 : ℝ) ^ n_top * (q_d : ℝ) = (X₀ : ℝ) - (r : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hqd_eq; push_cast at this; linarith
      rw [← abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) n_top), ← abs_mul, hr_eq]
    rw [habs_eq]
    have hX0_abs : |(X₀ : ℝ)| = (3 : ℝ) ^ (1 + j_bot) * |(b_bot : ℝ)| := by
      dsimp only [X₀]; push_cast; rw [abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 3) _)]
    have hb1 : (1 : ℝ) ≤ |(b_bot : ℝ)| := by exact_mod_cast hb_abs_ge1
    have h31 : (1 : ℝ) ≤ (3 : ℝ) ^ (1 + j_bot) := one_le_pow₀ (by norm_num)
    have hr_abs : |(r : ℝ)| = (r : ℝ) := abs_of_nonneg (Nat.cast_nonneg r)
    refine (abs_sub _ _).trans ?_
    rw [hX0_abs, hr_abs]
    have hprod1 : (1 : ℝ) ≤ (3 : ℝ) ^ (1 + j_bot) * |(b_bot : ℝ)| := by nlinarith
    nlinarith
  have h3_le_4 : (3 : ℝ) ^ (1 + j_bot) ≤ (2 : ℝ) ^ (2 * (1 + L_eff)) := by
    calc (3 : ℝ) ^ (1 + j_bot) ≤ (3 : ℝ) ^ (1 + L_eff) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (4 : ℝ) ^ (1 + L_eff) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (2 : ℝ) ^ (2 * (1 + L_eff)) := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  have hrhs_lb : (2 : ℝ) ^ n_top *
      ((2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + L_eff)) * |(b_bot : ℝ)|) ^ (-ε) ≤ |(b_bot : ℝ)| := by
    refine le_trans ?_ hge
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    calc B_ht * (2 : ℝ) ^ n_top * |(q_d : ℝ)|
        = B_ht * ((2 : ℝ) ^ n_top * |(q_d : ℝ)|) := by ring
      _ ≤ B_ht * ((2 * B_ht) * (3 : ℝ) ^ (1 + j_bot) * |(b_bot : ℝ)|) :=
            mul_le_mul_of_nonneg_left h2Tqd_le (by positivity)
      _ ≤ B_ht * ((2 * B_ht) * (2 : ℝ) ^ (2 * (1 + L_eff)) * |(b_bot : ℝ)|) := by
            have h1 := mul_le_mul_of_nonneg_left h3_le_4 (by positivity : (0 : ℝ) ≤ 2 * B_ht)
            have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (b_bot : ℝ))
            exact mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ B_ht)
      _ = (2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + L_eff)) * |(b_bot : ℝ)| := by ring
  have hpow_gt : (2 : ℝ) ^ n_top <
      ((2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + L_eff))) ^ ε *
        ((2 : ℝ) ^ (n_bot_s - 7)) ^ (1 + ε) := by
    have hb_pos : 0 < |(b_bot : ℝ)| := by exact_mod_cast (by omega : (0 : ℤ) < |b_bot|)
    have hmul : (2 : ℝ) ^ n_top ≤
        ((2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + L_eff))) ^ ε * |(b_bot : ℝ)| ^ (1 + ε) := by
      have hposA : 0 < (2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + L_eff)) := by positivity
      rw [Real.mul_rpow hposA.le hb_pos.le, Real.rpow_neg hposA.le, Real.rpow_neg hb_pos.le] at hrhs_lb
      have h1 := mul_le_mul_of_nonneg_left hrhs_lb (Real.rpow_nonneg hposA.le ε)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hb_pos.le ε)
      have hcomb : |(b_bot : ℝ)| * |(b_bot : ℝ)| ^ ε = |(b_bot : ℝ)| ^ (1 + ε) := by
        rw [Real.rpow_add hb_pos, Real.rpow_one]
      calc (2 : ℝ) ^ n_top
          = ((2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + L_eff))) ^ ε *
              ((2 : ℝ) ^ n_top * (((2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + L_eff))) ^ ε)⁻¹ *
                (|(b_bot : ℝ)| ^ ε)⁻¹) * |(b_bot : ℝ)| ^ ε := by
                field_simp [ne_of_gt (Real.rpow_pos_of_pos hposA ε),
                  ne_of_gt (Real.rpow_pos_of_pos hb_pos ε)]
        _ ≤ ((2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + L_eff))) ^ ε * |(b_bot : ℝ)| * |(b_bot : ℝ)| ^ ε := by
              simpa [mul_assoc] using h2
        _ = ((2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + L_eff))) ^ ε * |(b_bot : ℝ)| ^ (1 + ε) := by
              rw [mul_assoc, hcomb]
    have hb_r_lt : |(b_bot : ℝ)| < (2 : ℝ) ^ (n_bot_s - 7) := by exact_mod_cast hb_lt
    have hrpow_lt := Real.rpow_lt_rpow hb_pos.le hb_r_lt (by linarith : (0 : ℝ) < 1 + ε)
    have hApos : 0 < ((2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + L_eff))) ^ ε :=
      Real.rpow_pos_of_pos (by positivity) ε
    nlinarith
  have hlog := Real.log_lt_log (by positivity) hpow_gt
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_rpow (by positivity), Real.log_pow] at hlog
  have hdiv : (n_top : ℝ) <
      ε * (Real.log (2 * B_ht ^ 2) / Real.log 2 + 2 * (1 + L_eff)) +
        (1 + ε) * ((n_bot_s - 7 : ℕ) : ℝ) := by
    have := div_lt_div_of_pos_right hlog hlog2_pos
    field_simp [ne_of_gt hlog2_pos] at this ⊢
    push_cast at this
    linarith
  have hlogB : Real.log (2 * B_ht ^ 2) / Real.log 2 ≤ 2 * (Real.log (2 * B_ht) / Real.log 2) := by
    have hle_sq : 2 * B_ht ^ 2 ≤ (2 * B_ht) ^ 2 := by nlinarith
    have := Real.log_le_log (by positivity) hle_sq
    rw [Real.log_pow] at this
    exact (div_le_div_of_nonneg_right this hlog2_pos.le).trans_eq (by ring)
  have hd_rel : 2 * (d - 1) + (n_bot_s - 7) + 7 ≤ n_top := by omega
  have hd_rel_r : 2 * ((d : ℝ) - 1) + ((n_bot_s - 7 : ℕ) : ℝ) + 7 ≤ (n_top : ℝ) := by
    have hc : ((2 * (d - 1) + (n_bot_s - 7) + 7 : ℕ) : ℝ) ≤ (n_top : ℝ) := by exact_mod_cast hd_rel
    push_cast [Nat.cast_sub hd_pos] at hc
    linarith
  have hnb_le_L : ((n_bot_s - 7 : ℕ) : ℝ) ≤ (L_eff : ℝ) := by exact_mod_cast (by omega : n_bot_s - 7 ≤ L_eff)
  have hC_ge : 2 * (Real.log (2 * B_ht) / Real.log 2) + 2 ≤ 2 * C_rad := by
    dsimp only [C_rad]; linarith
  have h2e_le1 : ε ≤ 1 / 2 := hε_lt.le
  have hrad_bd : ε * (2 * (Real.log (2 * B_ht) / Real.log 2) + 2) ≤ C_rad := by nlinarith
  nlinarith

end

end CollatzAnalytic.AdaptiveQuietStreakAndRidoutH7Base

/- APAF Bioinformatics | AdaptiveQuietStreakAndRidoutH7Base.lean | Approved | 2026-12-20 -/
