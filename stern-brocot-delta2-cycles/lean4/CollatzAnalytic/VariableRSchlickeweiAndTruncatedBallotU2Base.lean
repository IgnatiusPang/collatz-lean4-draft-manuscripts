/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TruncatedBallotSupermartingaleBase
import CollatzAnalytic.AdaptiveQuietStreakAndRidoutH7Base

/-!
# Variable-`r` `N = 2` Schlickewei Interface & Truncated Quiet-Streak Cap (`#603` Base 2)

Upgrades `#602`'s fixed-`r` (`n = 1` Ridout) framework to uniform-in-`r` bounds on the actual
unweighted Collatz strict-ballot tree `C_L`:
1. **`VariableRSchlickeweiProp`:** Textbook 2-variable (`N = 2`, `S = {∞, 2, 3}`) Schlickewei (1977)
   Subspace Theorem interface on `(u, v) = (3^e * b, r) ∈ ℤ^2` (primitive-vector invariant).
2. **Truncated `h = 7` Quiet-Streak Lookahead `qAh7Stop` & Uniform Variable-`r` Cap:**
   - `exists_quiet7_chain_of_qAh7Stop` (with lower bound `L_eff - t_stop + 14 ≤ L_eff - t₁`)
   - `ballotAdaptU2Stop_bounded_streak_decay` (`0` axioms)
   - `variableR_schlickewei_caps_qAh7Stop`: uniform cap `qAh7Stop ≤ K / 2 + (3 / 2) * ε * L_eff`
     across all odd `r < 2^K` simultaneously on `2 * K ≤ t` and `t_stop + K + C_line ≤ L_eff`.
-/

namespace CollatzAnalytic.VariableRSchlickeweiAndTruncatedBallotU2Base

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.TruncatedBallotSupermartingaleBase

/-! ## 1. Textbook 2-Variable (`N = 2`, `S = {∞, 2, 3}`) Schlickewei Interface -/

/-- Textbook 2-variable (`N = 2`, `S = {∞, 2, 3}`) Schlickewei (1977) Subspace Theorem interface
for pairs `(u, v) = (3^e * b, r) ∈ ℤ^2` with `b ≠ 0` and odd `r ≥ 1`. Passing to the primitive
point `(u / g, v / g)` (`g = gcd(|u|, r)`) is odd-invariant and preserves
`∏_{w ∈ {∞,2,3}} ‖L_w‖_w ≤ H(u', v')^{-ε}`. -/
def VariableRSchlickeweiProp : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ H : Finset (ℤ × ℤ),
      (∀ p ∈ H, p.1 ≠ 0 ∨ p.2 ≠ 0) ∧
      ∀ (T e : ℕ) (b r : ℤ),
        1 ≤ T → b ≠ 0 → 1 ≤ r → r % 2 = 1 →
        (2 : ℤ) ^ T ∣ ((3 : ℤ) ^ e * b - r) →
        (|(b : ℝ)| * (r : ℝ)) <
          (2 : ℝ) ^ T * (max ((3 : ℝ) ^ e * |(b : ℝ)|) (r : ℝ)) ^ (-ε) →
        ∃ p ∈ H, p.1 * ((3 : ℤ) ^ e * b) + p.2 * r = 0


/-! ## 3. Truncated `h = 7` Quiet-Streak Lookahead & Variable-`r` Schlickewei Cap -/

/-- Truncated adaptive `h = 7` quiet-streak lookahead stopping at `t_stop`. -/
def qAh7Stop (L_eff t_stop r t m : ℕ) : ℕ :=
  if h : t + 16 ≤ t_stop then
    let b := forcedOnes t m
    let t₁ := t + b
    let m₁ := m + b
    let t₂ := t₁ + 2
    if isQuiet7 (L_eff - t₁) m₁ r then
      1 + max (if 2 ^ t₂ < 3 ^ m₁ then qAh7Stop L_eff t_stop r t₂ m₁ else 0)
        (max (qAh7Stop L_eff t_stop r t₂ (m₁ + 1)) (qAh7Stop L_eff t_stop r t₂ (m₁ + 2)))
    else 0
  else 0
termination_by t_stop - t
decreasing_by all_goals omega

/-- Exact chain extraction from `qAh7Stop` with explicit `L_eff - t_stop + 14 ≤ L_eff - t₁`. -/
theorem exists_quiet7_chain_of_qAh7Stop (L_eff t_stop r t m : ℕ) (htstop : t_stop ≤ L_eff)
    (hle : 2 ^ t ≤ 3 ^ m) (hmt : m ≤ t) (hpos : 1 ≤ qAh7Stop L_eff t_stop r t m) :
    let b := forcedOnes t m
    let t₁ := t + b
    let m₁ := m + b
    let d := qAh7Stop L_eff t_stop r t m
    ∃ (n_bot_s j_bot : ℕ),
      10 ≤ n_bot_s ∧
      n_bot_s + 2 * (d - 1) ≤ L_eff - t₁ ∧
      L_eff - t_stop + 14 ≤ L_eff - t₁ ∧
      m₁ ≤ j_bot ∧ j_bot ≤ L_eff ∧
      isQuiet7 n_bot_s j_bot r = true ∧
      signedRes (L_eff - t₁) m₁ r =
        (3 : ℤ) ^ (j_bot - m₁) * signedRes n_bot_s j_bot r := by
  have hpos' := hpos
  unfold qAh7Stop at hpos'
  by_cases hrange : t + 16 ≤ t_stop
  · simp only [hrange, ↓reduceDIte] at hpos'
    by_cases hq_cur : isQuiet7 (L_eff - (t + forcedOnes t m)) (m + forcedOnes t m) r = true
    · dsimp only
      set b := forcedOnes t m
      set t₁ := t + b
      set m₁ := m + b
      set t₂ := t₁ + 2
      set d := qAh7Stop L_eff t_stop r t m
      have hb := forcedOnes_le_two t m
      have hd_eq : d = 1 + max (if 2 ^ t₂ < 3 ^ m₁ then qAh7Stop L_eff t_stop r t₂ m₁ else 0)
          (max (qAh7Stop L_eff t_stop r t₂ (m₁ + 1)) (qAh7Stop L_eff t_stop r t₂ (m₁ + 2))) := by
        change qAh7Stop L_eff t_stop r t m = _
        rw [qAh7Stop]; simp only [hrange, ↓reduceDIte]
        have : isQuiet7 (L_eff - t₁) m₁ r = true := hq_cur
        change (if isQuiet7 (L_eff - t₁) m₁ r then _ else 0) = _
        rw [this]; rfl
      by_cases hd1 : d = 1
      · refine ⟨L_eff - t₁, m₁, by omega, by omega, by omega, le_rfl, by omega, hq_cur, ?_⟩
        rw [Nat.sub_self, pow_zero, one_mul]
      · have hint : 2 ^ (t₁ + 1) < 3 ^ m₁ := forcedOnes_interior hle
        have h1_le : 2 ^ t₂ ≤ 3 ^ (m₁ + 1) := by
          have h1 : 2 ^ t₂ < 3 ^ (m₁ + 1) := by
            rw [show t₂ = (t₁ + 1) + 1 by omega, pow_succ, pow_succ]; omega
          exact h1.le
        have h2_le : 2 ^ t₂ ≤ 3 ^ (m₁ + 2) := le_trans h1_le (Nat.pow_le_pow_right (by decide) (by omega))
        have hstep : ∃ a : ℕ, a ≤ 2 ∧ 2 ^ t₂ ≤ 3 ^ (m₁ + a) ∧
            qAh7Stop L_eff t_stop r t₂ (m₁ + a) = d - 1 := by
          by_cases h0 : (if 2 ^ t₂ < 3 ^ m₁ then qAh7Stop L_eff t_stop r t₂ m₁ else 0) ≥
              max (qAh7Stop L_eff t_stop r t₂ (m₁ + 1)) (qAh7Stop L_eff t_stop r t₂ (m₁ + 2))
          · by_cases ha : 2 ^ t₂ < 3 ^ m₁
            · refine ⟨0, by omega, by simpa using ha.le, ?_⟩
              simp only [ha, ↓reduceIte] at h0 hd_eq; simp only [add_zero]; omega
            · simp only [ha, ↓reduceIte] at h0 hd_eq; omega
          · by_cases h1 : qAh7Stop L_eff t_stop r t₂ (m₁ + 1) ≥ qAh7Stop L_eff t_stop r t₂ (m₁ + 2)
            · exact ⟨1, by omega, h1_le, by omega⟩
            · exact ⟨2, by omega, h2_le, by omega⟩
        obtain ⟨a, ha, ha_alive, ha_q⟩ := hstep
        have ha_pos : 1 ≤ qAh7Stop L_eff t_stop r t₂ (m₁ + a) := by omega
        have hsub := exists_quiet7_chain_of_qAh7Stop L_eff t_stop r t₂ (m₁ + a) htstop ha_alive (by omega) ha_pos
        dsimp only at hsub
        obtain ⟨n_bot_s, j_bot, hn_ge10, hn_ub, _, hj_lo, hj_hi, hqb, hch⟩ := hsub
        set b' := forcedOnes t₂ (m₁ + a)
        have hb' := forcedOnes_le_two t₂ (m₁ + a)
        have hchi_q : isQuiet7 (L_eff - (t₂ + b')) (m₁ + a + b') r = true := by
          have hap := ha_pos; unfold qAh7Stop at hap
          by_cases hr2 : t₂ + 16 ≤ t_stop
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
        refine ⟨n_bot_s, j_bot, hn_ge10, by omega, by omega, by omega, hj_hi, hqb, ?_⟩
        rw [hforc, hch, ← mul_assoc, ← pow_add,
          show (a + b') + (j_bot - (m₁ + a + b')) = j_bot - m₁ by omega]
    · simp [hq_cur] at hpos'
  · simp [hrange] at hpos'
termination_by t_stop - t
decreasing_by omega

/-- **Bounded-Streak Decay Induction for `ballotAdaptU2Stop` (`0` Axioms).** -/
theorem ballotAdaptU2Stop_bounded_streak_decay (L L_eff t_stop r d_max : ℕ)
    (htstop : t_stop ≤ L_eff) (hL : L_eff ≤ L)
    (t m : ℕ) (hle : 2 ^ t ≤ 3 ^ m) (hmt : m ≤ t)
    (hcap : ∀ t' m' : ℕ, t ≤ t' → 2 ^ t' ≤ 3 ^ m' → m' ≤ t' →
      qAh7Stop L_eff t_stop r t' m' ≤ d_max) :
    ballotAdaptU2Stop L L_eff t_stop t m r ≤
      (lamBal ^ ((1 : ℝ) / ((d_max + 1 : ℕ) : ℝ))) ^
        (((t_stop - t : ℕ) : ℝ) / 4 - 4 - (qAh7Stop L_eff t_stop r t m : ℝ)) := by
  set γ : ℝ := lamBal ^ ((1 : ℝ) / ((d_max + 1 : ℕ) : ℝ))
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos lamBal_pos _
  have hγ_le1 : γ ≤ 1 := Real.rpow_le_one lamBal_pos.le lamBal_lt_one.le (by positivity)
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
    have hstep_ih : ∀ a : ℕ, a ≤ 2 → 2 ^ t₂ ≤ 3 ^ (m₁ + a) →
        ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + a) r ≤
          γ ^ (((t_stop - t₂ : ℕ) : ℝ) / 4 - 4 - (qAh7Stop L_eff t_stop r t₂ (m₁ + a) : ℝ)) :=
      fun a ha ha_le => ballotAdaptU2Stop_bounded_streak_decay L L_eff t_stop r d_max htstop hL
        t₂ (m₁ + a) ha_le (by omega) (fun t' m' ht' hm' hmt' => hcap t' m' (by omega) hm' hmt')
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
    have hdt_le4 : ((t_stop - t : ℕ) : ℝ) - ((t_stop - t₂ : ℕ) : ℝ) ≤ 4 := by
      have hsub : (t_stop - t) - (t_stop - t₂) ≤ 4 := by omega
      have h1 : (t_stop - t₂ : ℕ) ≤ t_stop - t := by omega
      have h2 : ((t_stop - t : ℕ) : ℝ) - ((t_stop - t₂ : ℕ) : ℝ) = (((t_stop - t) - (t_stop - t₂) : ℕ) : ℝ) :=
        (Nat.cast_sub h1).symm
      rw [h2]; exact_mod_cast hsub
    have hd11_nn : 0 ≤ w2 := by dsimp only [w2]; positivity
    have hu1_nn := ballotAdaptU2Stop_nonneg L L_eff t_stop t₂ (m₁ + 1) r
    cases hq_cur : isQuiet7 (L_eff - t₁) m₁ r with
    | true =>
        set q_top := qAh7Stop L_eff t_stop r t m
        have hqt_eq : q_top = 1 + max (if 2 ^ t₂ < 3 ^ m₁ then qAh7Stop L_eff t_stop r t₂ m₁ else 0)
            (max (qAh7Stop L_eff t_stop r t₂ (m₁ + 1)) (qAh7Stop L_eff t_stop r t₂ (m₁ + 2))) := by
          change qAh7Stop L_eff t_stop r t m = _
          rw [qAh7Stop]; simp only [h.1, ↓reduceDIte]
          have : isQuiet7 (L_eff - t₁) m₁ r = true := hq_cur
          change (if isQuiet7 (L_eff - t₁) m₁ r then _ else 0) = _
          rw [this]; rfl
        have hbd_a : ∀ a : ℕ, a ≤ 2 → 2 ^ t₂ ≤ 3 ^ (m₁ + a) → (a = 0 → 2 ^ t₂ < 3 ^ m₁) →
            ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + a) r ≤
              γ ^ (((t_stop - t : ℕ) : ℝ) / 4 - 4 - (q_top : ℝ)) := fun a ha ha_le h0lt => by
          refine (hstep_ih a ha ha_le).trans ?_
          refine Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_le1 ?_
          have hqa : qAh7Stop L_eff t_stop r t₂ (m₁ + a) ≤ q_top - 1 := by
            interval_cases a
            · have hlt := h0lt rfl
              simp only [add_zero]; rw [hqt_eq]; simp only [hlt, ↓reduceIte]; omega
            · omega
            · omega
          have hqa_r : (qAh7Stop L_eff t_stop r t₂ (m₁ + a) : ℝ) ≤ (q_top : ℝ) - 1 := by
            have h1 : 1 ≤ q_top := by omega
            have hc : (qAh7Stop L_eff t_stop r t₂ (m₁ + a) : ℝ) ≤ ((q_top - 1 : ℕ) : ℝ) := by exact_mod_cast hqa
            rwa [Nat.cast_sub h1, Nat.cast_one] at hc
          linarith
        set B_val : ℝ := γ ^ (((t_stop - t : ℕ) : ℝ) / 4 - 4 - (q_top : ℝ))
        have h0_bd : w0 * ballotAdaptU2Stop L L_eff t_stop t₂ m₁ r ≤ w0 * B_val := by
          dsimp only [w0]; split_ifs with ha
          · exact mul_le_mul_of_nonneg_left
              (by simpa using hbd_a 0 (by omega) (by simpa using ha.le) (fun _ => ha)) (by positivity)
          · simp
        have h1_bd := hbd_a 1 (by omega) hle_m1 (by omega)
        have h2_bd := hbd_a 2 (by omega) hle_m2 (by omega)
        have hcos : |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))| ≤ 1 :=
          Real.abs_cos_le_one _
        calc w0 * ballotAdaptU2Stop L L_eff t_stop t₂ m₁ r +
              (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
                ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r +
              w2 * ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 2) r
            ≤ w0 * B_val + 2 * w1 * B_val + w2 * B_val := by
                have hm1 : (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
                    ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r ≤ 2 * w1 * B_val := by
                  calc _ ≤ (2 * w1 * 1) * ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) hu1_nn
                    _ ≤ 2 * w1 * B_val := by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_bd (by positivity)
                linarith [mul_le_mul_of_nonneg_left h2_bd hd11_nn]
          _ = B_val := by linear_combination B_val * hsum_one
    | false =>
        have hq0 : qAh7Stop L_eff t_stop r t m = 0 := by unfold qAh7Stop; simp [h.1, hq_cur, t₁, m₁, b]
        rw [hq0, Nat.cast_zero, sub_zero]
        have hbd_a : ∀ a : ℕ, a ≤ 2 → 2 ^ t₂ ≤ 3 ^ (m₁ + a) →
            ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + a) r ≤
              γ ^ (((t_stop - t₂ : ℕ) : ℝ) / 4 - 4 - (d_max : ℝ)) := fun a ha ha_le => by
          refine (hstep_ih a ha ha_le).trans ?_
          refine Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_le1 ?_
          have : (qAh7Stop L_eff t_stop r t₂ (m₁ + a) : ℝ) ≤ (d_max : ℝ) := by
            exact_mod_cast hcap t₂ (m₁ + a) (by omega) ha_le (by omega)
          linarith
        set B_val : ℝ := γ ^ (((t_stop - t₂ : ℕ) : ℝ) / 4 - 4 - (d_max : ℝ))
        have hB_nn : 0 ≤ B_val := Real.rpow_nonneg hγ_pos.le _
        have h0_bd : w0 * ballotAdaptU2Stop L L_eff t_stop t₂ m₁ r ≤ w0 * B_val := by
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
          nlinarith
        have hstep1 :
            w0 * ballotAdaptU2Stop L L_eff t_stop t₂ m₁ r +
              (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
                ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r +
              w2 * ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 2) r ≤
            lamBal * B_val := by
          have hm1 : (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
              ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r ≤ 2 * w1 * Real.cos (Real.pi / 128) * B_val := by
            calc _ ≤ (2 * w1 * Real.cos (Real.pi / 128)) * ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) hu1_nn
              _ ≤ 2 * w1 * Real.cos (Real.pi / 128) * B_val :=
                  mul_le_mul_of_nonneg_left h1_bd (mul_nonneg (by positivity) cos_pi_div_128_nonneg)
          have htot : w0 * ballotAdaptU2Stop L L_eff t_stop t₂ m₁ r +
              (2 * w1 * |Real.cos (Real.pi * (nodeU (L_eff - t₁) m₁ r : ℝ) / ((2 ^ (L_eff - t₁) : ℕ) : ℝ))|) *
                ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 1) r +
              w2 * ballotAdaptU2Stop L L_eff t_stop t₂ (m₁ + 2) r ≤
              (w0 + 2 * w1 * Real.cos (Real.pi / 128) + w2) * B_val := by
            linarith [mul_le_mul_of_nonneg_left h2_bd hd11_nn]
          exact htot.trans (mul_le_mul_of_nonneg_right hwt_le hB_nn)
        refine hstep1.trans ?_
        have hgam_pow : γ ^ ((d_max : ℝ) + 1) = lamBal := by
          dsimp only [γ]
          rw [← Real.rpow_mul lamBal_pos.le]
          have hne : ((d_max + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [show ((1 : ℝ) / ((d_max + 1 : ℕ) : ℝ)) * ((d_max : ℝ) + 1) = 1 by
            push_cast at hne ⊢; field_simp [hne], Real.rpow_one]
        rw [← hgam_pow, ← Real.rpow_add hγ_pos]
        exact Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_le1 (by linarith)
  · have hq0 : qAh7Stop L_eff t_stop r t m = 0 := by
      by_cases hr : t + 16 ≤ t_stop
      · exfalso; exact h ⟨hr, htstop, hL⟩
      · unfold qAh7Stop; simp [hr]
    rw [hq0, Nat.cast_zero, sub_zero]
    have hlt16 : t_stop - t ≤ 15 := by omega
    have hneg : ((t_stop - t : ℕ) : ℝ) / 4 - 4 ≤ 0 := by
      have : ((t_stop - t : ℕ) : ℝ) ≤ 15 := by exact_mod_cast hlt16
      linarith
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ_pos hγ_le1 hneg
termination_by t_stop - t
decreasing_by omega

/-- **Uniform Variable-`r` Quiet-Streak Cap (`N = 2` Schlickewei):**
There exists `C_line : ℕ` (depending only on `ε`) such that for every `K`, `L_eff`, `t_stop`,
every odd `r < 2^K`, and every alive node `(t, m)` with `2 * K ≤ t` and
`t_stop + K + C_line ≤ L_eff`, `qAh7Stop L_eff t_stop r t m ≤ K / 2 + (3 / 2) * ε * L_eff`. -/
theorem variableR_schlickewei_caps_qAh7Stop
    (hVar : VariableRSchlickeweiProp) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2) :
    ∃ C_line : ℕ,
      ∀ (K L_eff t_stop t m r : ℕ),
        Odd r → r < 2 ^ K →
        t_stop + K + C_line ≤ L_eff →
        2 * K ≤ t → 2 ^ t ≤ 3 ^ m → m ≤ t →
        (qAh7Stop L_eff t_stop r t m : ℝ) ≤ (K : ℝ) / 2 + (3 / 2 : ℝ) * ε * (L_eff : ℝ) := by
  obtain ⟨H, hH_spec, hH_cover⟩ := hVar ε hε
  let M_line : ℕ := 1 + H.sup (fun p => (p.1 + p.2).natAbs)
  let C_line : ℕ := Nat.clog 2 (M_line + 1) + 1
  have hline_lt : ∀ p ∈ H, (p.1 + p.2).natAbs < 2 ^ C_line := fun p hp => by
    have hsup : (p.1 + p.2).natAbs ≤ H.sup (fun q => (q.1 + q.2).natAbs) :=
      Finset.le_sup (f := fun q : ℤ × ℤ => (q.1 + q.2).natAbs) hp
    have hpow : M_line + 1 ≤ 2 ^ Nat.clog 2 (M_line + 1) := Nat.le_pow_clog (by decide) _
    have hlt2 : 2 ^ Nat.clog 2 (M_line + 1) < 2 ^ C_line :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  refine ⟨C_line, ?_⟩
  intro K L_eff t_stop t m r hr_odd hr_lt hband h2K hle hmt
  have hr_pos : 1 ≤ r := by rcases hr_odd with ⟨k, rfl⟩; omega
  have hr_mod2 : (r : ℤ) % 2 = 1 := by rcases hr_odd with ⟨k, rfl⟩; push_cast; omega
  set d := qAh7Stop L_eff t_stop r t m
  by_cases hd0 : d = 0
  · rw [hd0, Nat.cast_zero]; positivity
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
  obtain ⟨n_bot_s, j_bot, hn_ge10, hn_ub, hntop_lb, hj_lo, hj_hi, hqb, hch⟩ :=
    exists_quiet7_chain_of_qAh7Stop L_eff t_stop r t m (by omega) hle hmt hd_pos
  set b := forcedOnes t m
  set t₁ := t + b
  set m₁ := m + b
  set n_top := L_eff - t₁
  set b_bot : ℤ := signedRes n_bot_s j_bot r
  have hb_odd : b_bot % 2 ≠ 0 := signedRes_odd (by omega) hr_odd
  have hb_ne : b_bot ≠ 0 := by omega
  have hb_abs_ge1 : (1 : ℤ) ≤ |b_bot| := Int.one_le_abs hb_ne
  have hb_lt : |b_bot| < (2 : ℤ) ^ (n_bot_s - 7) := by
    unfold isQuiet7 at hqb; exact of_decide_eq_true hqb
  have hdvd : (2 : ℤ) ^ n_top ∣ ((3 : ℤ) ^ (1 + j_bot) * b_bot - (r : ℤ)) := by
    have htop := two_pow_dvd_three_pow_mul_signedRes_sub n_top m₁ r
    rw [hch] at htop
    have heq : (3 : ℤ) ^ (1 + m₁) * ((3 : ℤ) ^ (j_bot - m₁) * b_bot) - (r : ℤ) =
        (3 : ℤ) ^ (1 + j_bot) * b_bot - (r : ℤ) := by
      rw [← mul_assoc, ← pow_add, show 1 + m₁ + (j_bot - m₁) = 1 + j_bot by omega]
    rwa [heq] at htop
  have hnot_small : ¬ (|(b_bot : ℝ)| * (r : ℝ) <
      (2 : ℝ) ^ n_top * (max ((3 : ℝ) ^ (1 + j_bot) * |(b_bot : ℝ)|) (r : ℝ)) ^ (-ε)) := by
    intro hsmall
    obtain ⟨p, hp_mem, hp_eq⟩ := hH_cover n_top (1 + j_bot) b_bot (r : ℤ)
      (by omega) hb_ne (by exact_mod_cast hr_pos) hr_mod2 hdvd hsmall
    have hp_nz := hH_spec p hp_mem
    by_cases hsum0 : p.1 + p.2 = 0
    · have hp1_ne : p.1 ≠ 0 := by rcases hp_nz with h1 | h2 <;> omega
      have hp2_eq : p.2 = -p.1 := by omega
      rw [hp2_eq] at hp_eq
      have hmul0 : p.1 * ((3 : ℤ) ^ (1 + j_bot) * b_bot - (r : ℤ)) = 0 := by linarith
      have heq_ur : (3 : ℤ) ^ (1 + j_bot) * b_bot = (r : ℤ) := by
        have := (mul_eq_zero.mp hmul0).resolve_left hp1_ne; linarith
      have h3_le_r : 3 ^ (1 + j_bot) ≤ r := by
        have hnat := congrArg Int.natAbs heq_ur
        simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hnat
        have hbn : 1 ≤ b_bot.natAbs := Int.natAbs_pos.mpr hb_ne
        have h3eq : ((3 : ℤ).natAbs) = 3 := rfl
        rw [h3eq] at hnat
        nlinarith
      have h2K_le : 2 ^ K ≤ 3 ^ m :=
        le_trans (Nat.pow_le_pow_right (by decide) (by omega : K ≤ t)) hle
      have h3m_lt : 3 ^ m < 3 ^ (1 + j_bot) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    · obtain ⟨q_d, hqd_eq⟩ := hdvd
      have hd_lin : (2 : ℤ) ^ n_top ∣ (p.1 + p.2) * (r : ℤ) := by
        refine ⟨-p.1 * q_d, ?_⟩
        have h1 : p.1 * ((3 : ℤ) ^ (1 + j_bot) * b_bot - (r : ℤ)) = -(p.1 + p.2) * (r : ℤ) := by
          linarith
        rw [hqd_eq] at h1; linarith
      have hd_nat : 2 ^ n_top ∣ (p.1 + p.2).natAbs * r := by
        have h1 : ((2 ^ n_top : ℕ) : ℤ) ∣ (p.1 + p.2) * (r : ℤ) := by simpa using hd_lin
        have h2 := Int.natAbs_dvd_natAbs.mpr h1
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using h2
      have hprod_pos : 0 < (p.1 + p.2).natAbs * r :=
        Nat.mul_pos (Int.natAbs_pos.mpr hsum0) hr_pos
      have hle_prod : 2 ^ n_top ≤ (p.1 + p.2).natAbs * r := Nat.le_of_dvd hprod_pos hd_nat
      have hlt_bd : (p.1 + p.2).natAbs * r < 2 ^ (K + C_line) := by
        rw [pow_add, mul_comm (2 ^ K)]
        exact Nat.mul_lt_mul'' (hline_lt p hp_mem) hr_lt
      have hge_bd : 2 ^ (K + C_line) ≤ 2 ^ n_top :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hge : (2 : ℝ) ^ n_top * (max ((3 : ℝ) ^ (1 + j_bot) * |(b_bot : ℝ)|) (r : ℝ)) ^ (-ε) ≤
      |(b_bot : ℝ)| * (r : ℝ) := by
    push Not at hnot_small; exact hnot_small
  have hmax_le : max ((3 : ℝ) ^ (1 + j_bot) * |(b_bot : ℝ)|) (r : ℝ) ≤ (2 : ℝ) ^ (3 * L_eff) := by
    refine max_le ?_ ?_
    · have h3_le : (3 : ℝ) ^ (1 + j_bot) ≤ (2 : ℝ) ^ (2 + 2 * j_bot) := by
        calc (3 : ℝ) ^ (1 + j_bot) ≤ (4 : ℝ) ^ (1 + j_bot) :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ = (2 : ℝ) ^ (2 + 2 * j_bot) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; congr 1; omega
      have hb_r : |(b_bot : ℝ)| ≤ (2 : ℝ) ^ (n_bot_s - 7) := by exact_mod_cast hb_lt.le
      calc (3 : ℝ) ^ (1 + j_bot) * |(b_bot : ℝ)|
          ≤ (2 : ℝ) ^ (2 + 2 * j_bot) * (2 : ℝ) ^ (n_bot_s - 7) :=
            mul_le_mul h3_le hb_r (abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ ((2 + 2 * j_bot) + (n_bot_s - 7)) := by rw [← pow_add]
        _ ≤ (2 : ℝ) ^ (3 * L_eff) := pow_le_pow_right₀ (by norm_num) (by omega)
    · have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hr_lt.le
      exact hr_le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hmax_pos : 0 < max ((3 : ℝ) ^ (1 + j_bot) * |(b_bot : ℝ)|) (r : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hr_pos : (0 : ℝ) < (r : ℝ)) (le_max_right _ _)
  have hlb : (2 : ℝ) ^ ((n_top : ℝ) - 3 * ε * (L_eff : ℝ)) ≤ |(b_bot : ℝ)| * (r : ℝ) := by
    have hrp : ((2 : ℝ) ^ (3 * L_eff)) ^ (-ε) ≤
        (max ((3 : ℝ) ^ (1 + j_bot) * |(b_bot : ℝ)|) (r : ℝ)) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos hmax_pos hmax_le (by linarith)
    calc (2 : ℝ) ^ ((n_top : ℝ) - 3 * ε * (L_eff : ℝ))
        = (2 : ℝ) ^ (n_top : ℝ) * (2 : ℝ) ^ (-(3 * ε * (L_eff : ℝ))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
      _ = (2 : ℝ) ^ n_top * ((2 : ℝ) ^ (3 * L_eff)) ^ (-ε) := by
            rw [Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) (3 * L_eff),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 2; push_cast; ring
      _ ≤ (2 : ℝ) ^ n_top * (max ((3 : ℝ) ^ (1 + j_bot) * |(b_bot : ℝ)|) (r : ℝ)) ^ (-ε) :=
            mul_le_mul_of_nonneg_left hrp (by positivity)
      _ ≤ |(b_bot : ℝ)| * (r : ℝ) := hge
  have hub : |(b_bot : ℝ)| * (r : ℝ) < (2 : ℝ) ^ (((n_bot_s - 7) + K : ℕ) : ℝ) := by
    have hb_r : |(b_bot : ℝ)| < (2 : ℝ) ^ (n_bot_s - 7) := by exact_mod_cast hb_lt
    have hr_r : (r : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast hr_lt
    rw [Real.rpow_natCast, pow_add]
    exact mul_lt_mul'' hb_r hr_r (abs_nonneg _) (by positivity)
  have hexp_lt : (n_top : ℝ) - 3 * ε * (L_eff : ℝ) < (((n_bot_s - 7) + K : ℕ) : ℝ) :=
    (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt hlb hub)
  have hd_rel : 2 * (d - 1) + (n_bot_s - 7) + 7 ≤ n_top := by omega
  have hd_rel_r : 2 * ((d : ℝ) - 1) + ((n_bot_s - 7 : ℕ) : ℝ) + 7 ≤ (n_top : ℝ) := by
    have hc : ((2 * (d - 1) + (n_bot_s - 7) + 7 : ℕ) : ℝ) ≤ (n_top : ℝ) := by exact_mod_cast hd_rel
    push_cast [Nat.cast_sub hd_pos] at hc; linarith
  push_cast at hexp_lt
  linarith

end

end CollatzAnalytic.VariableRSchlickeweiAndTruncatedBallotU2Base

/- APAF Bioinformatics | VariableRSchlickeweiAndTruncatedBallotU2Base.lean | Approved | 2026-12-20 -/
