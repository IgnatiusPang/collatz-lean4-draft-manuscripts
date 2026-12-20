/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase
import CollatzAnalytic.SchlickeweiOrderedSlackBase

/-!
# Quiet-Streak Drift Tail, Lookahead Potential, & Ridout `n = 1` Streak Cap (`#601` Base 2)

Provides the pure-`ℕ` inductions and `n = 1` Ridout instantiation powering
`RidoutWeylEquidistributionAndDeltaZeroClearanceCore`:
1. **Step A (`pascalU2_drift_tail_bound`):** Exponential drift tail bound on `pascalU2`.
2. **Step B (`lamLoud`, `qAh`, `exists_quiet4_chain_of_qAh`, `pascalU2_bounded_streak_decay`):**
   Lookahead quiet-chain length `qAh`, exact `h = 4` chain extraction, and bounded-streak
   potential decay `pascalU2 p (2 * rem + n_bot) j r ≤ γ ^ (rem - qAh rem j)`.
3. **Ridout `n = 1` Cap (`ridout_caps_quiet4_streaks_of_schlickewei`):** Instantiates `#598`'s
   existing `SchlickeweiSAdicSubspaceProp` at `n = 1`, `cs = [-(r : ℤ)]` to cap every contiguous
   `h = 4` quiet streak starting above `J_max(r, ε)` at `qAh ≤ (3/2) * ε * B + C(r, ε)`.
-/

namespace CollatzAnalytic.QuietStreakDriftAndRidoutCapBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.TwoAdicValuationPeelingBase
open CollatzAnalytic.SchlickeweiOrderedSlackBase
open CollatzAnalytic.PascalPhysicalSupermartingaleAndQuietForcingBase

/-! ## 1. Step A: Exponential Drift Tail Bound on `pascalU2` -/

/-- **Step A (Exponential Drift Tail Induction):**
For every `p ∈ [0, 1]`, `M ≥ 0`, and threshold `J_thr`, if `pascalU2 p n_rem j r ≤ M` for all
`j` in `(J_thr, j₀ + 2 * s]`, then `pascalU2 p (2 * s + n_rem) j₀ r` decays exponentially down to
`M` at base `1 - p + p * exp(-1)`. -/
theorem pascalU2_drift_tail_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n_rem r J_thr : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∀ (s j₀ : ℕ),
      (∀ j : ℕ, J_thr < j → j ≤ j₀ + 2 * s → pascalU2 p n_rem j r ≤ M) →
      pascalU2 p (2 * s + n_rem) j₀ r ≤
        M + Real.exp ((J_thr : ℝ) - (j₀ : ℝ)) * (1 - p + p * Real.exp (-1)) ^ (2 * s)
  | 0, j₀, hbase => by
      simp only [Nat.mul_zero, zero_add, pow_zero, mul_one]
      by_cases hj : J_thr < j₀
      · have := hbase j₀ hj (by omega)
        linarith [Real.exp_pos ((J_thr : ℝ) - (j₀ : ℝ))]
      · have hexp_ge : 1 ≤ Real.exp ((J_thr : ℝ) - (j₀ : ℝ)) := by
          rw [Real.one_le_exp_iff]
          have : (j₀ : ℝ) ≤ (J_thr : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hj)
          linarith
        have hle1 := pascalU2_le_one hp0 hp1 n_rem j₀ r
        linarith
  | s + 1, j₀, hbase => by
      have ih0 := pascalU2_drift_tail_bound hp0 hp1 n_rem r J_thr M hM s j₀
        (fun j hj1 hj2 => hbase j hj1 (by omega))
      have ih1 := pascalU2_drift_tail_bound hp0 hp1 n_rem r J_thr M hM s (j₀ + 1)
        (fun j hj1 hj2 => hbase j hj1 (by omega))
      have ih2 := pascalU2_drift_tail_bound hp0 hp1 n_rem r J_thr M hM s (j₀ + 2)
        (fun j hj1 hj2 => hbase j hj1 (by omega))
      have heq_n : 2 * (s + 1) + n_rem = (2 * s + n_rem) + 2 := by omega
      rw [heq_n]
      simp only [pascalU2]
      have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have hcos : |Real.cos (Real.pi * (nodeU ((2 * s + n_rem) + 2) j₀ r : ℝ) /
          ((2 ^ ((2 * s + n_rem) + 2) : ℕ) : ℝ))| ≤ 1 := Real.abs_cos_le_one _
      have hu1_nn := pascalU2_nonneg hp0 hp1 (2 * s + n_rem) (j₀ + 1) r
      have hstep :
          (1 - p) ^ 2 * pascalU2 p (2 * s + n_rem) j₀ r +
            2 * p * (1 - p) *
              |Real.cos (Real.pi * (nodeU ((2 * s + n_rem) + 2) j₀ r : ℝ) /
                ((2 ^ ((2 * s + n_rem) + 2) : ℕ) : ℝ))| *
              pascalU2 p (2 * s + n_rem) (j₀ + 1) r +
            p ^ 2 * pascalU2 p (2 * s + n_rem) (j₀ + 2) r ≤
          (1 - p) ^ 2 * (M + Real.exp ((J_thr : ℝ) - (j₀ : ℝ)) *
              (1 - p + p * Real.exp (-1)) ^ (2 * s)) +
            2 * p * (1 - p) * (M + Real.exp ((J_thr : ℝ) - ((j₀ + 1 : ℕ) : ℝ)) *
              (1 - p + p * Real.exp (-1)) ^ (2 * s)) +
            p ^ 2 * (M + Real.exp ((J_thr : ℝ) - ((j₀ + 2 : ℕ) : ℝ)) *
              (1 - p + p * Real.exp (-1)) ^ (2 * s)) := by
        have hmid : 2 * p * (1 - p) *
              |Real.cos (Real.pi * (nodeU ((2 * s + n_rem) + 2) j₀ r : ℝ) /
                ((2 ^ ((2 * s + n_rem) + 2) : ℕ) : ℝ))| *
              pascalU2 p (2 * s + n_rem) (j₀ + 1) r ≤
            2 * p * (1 - p) * pascalU2 p (2 * s + n_rem) (j₀ + 1) r := by
          have := mul_le_mul_of_nonneg_right hcos hu1_nn
          nlinarith [mul_nonneg hp0 hq]
        nlinarith [sq_nonneg (1 - p), sq_nonneg p, mul_nonneg hp0 hq]
      have hexp1 : Real.exp ((J_thr : ℝ) - ((j₀ + 1 : ℕ) : ℝ)) =
          Real.exp ((J_thr : ℝ) - (j₀ : ℝ)) * Real.exp (-1) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hexp2 : Real.exp ((J_thr : ℝ) - ((j₀ + 2 : ℕ) : ℝ)) =
          Real.exp ((J_thr : ℝ) - (j₀ : ℝ)) * Real.exp (-1) ^ 2 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      have hpow : (1 - p + p * Real.exp (-1)) ^ (2 * (s + 1)) =
          (1 - p + p * Real.exp (-1)) ^ (2 * s) * (1 - p + p * Real.exp (-1)) ^ 2 := by
        rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]
      refine hstep.trans_eq ?_
      rw [hexp1, hexp2, hpow]
      ring

/-! ## 2. Step B: Quiet-Streak Lookahead `qAh` & Bounded-Streak Potential Decay -/

/-- Loud-node weight-sum contraction factor `λ_loud(p) := 1 - 2 p (1 - p) (1 - cos(π / 16))`. -/
def lamLoud (p : ℝ) : ℝ :=
  1 - 2 * p * (1 - p) * (1 - Real.cos (Real.pi / 16))

lemma cos_pi_div_16_lt_one : Real.cos (Real.pi / 16) < 1 := by
  have h0 : (0 : ℝ) < Real.pi / 16 := by positivity
  have hpi : Real.pi / 16 ≤ Real.pi := by linarith [Real.pi_pos]
  have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi⟩ h0
  simpa [Real.cos_zero] using h

lemma lamLoud_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < lamLoud p := by
  unfold lamLoud
  have hcos_nn : 0 ≤ Real.cos (Real.pi / 16) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h1 : 2 * p * (1 - p) ≤ 1 / 2 := by nlinarith [sq_nonneg (2 * p - 1)]
  have hpq_nn : 0 ≤ 2 * p * (1 - p) := by positivity
  have hprod : 2 * p * (1 - p) * (1 - Real.cos (Real.pi / 16)) ≤ 1 / 2 * 1 :=
    mul_le_mul h1 (by linarith) (by linarith [cos_pi_div_16_lt_one]) (by norm_num)
  linarith

lemma lamLoud_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : lamLoud p < 1 := by
  unfold lamLoud
  have hdiff : 0 < 1 - Real.cos (Real.pi / 16) := sub_pos.mpr cos_pi_div_16_lt_one
  have hpq : 0 < 2 * p * (1 - p) := by positivity
  nlinarith

/-- Maximum contiguous `h = 4` quiet-chain length starting at `(2 * rem + n_bot, j)`. -/
def qAh (r n_bot : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | rem + 1, j =>
      if isQuiet4 (2 * (rem + 1) + n_bot) j r then
        1 + max (qAh r n_bot rem j)
          (max (qAh r n_bot rem (j + 1)) (qAh r n_bot rem (j + 2)))
      else 0

lemma qAh_le_rem (r n_bot : ℕ) : ∀ rem j : ℕ, qAh r n_bot rem j ≤ rem
  | 0, _ => by simp [qAh]
  | rem + 1, j => by
      simp only [qAh]
      split_ifs
      · have h0 := qAh_le_rem r n_bot rem j
        have h1 := qAh_le_rem r n_bot rem (j + 1)
        have h2 := qAh_le_rem r n_bot rem (j + 2)
        omega
      · omega

lemma isQuiet4_of_qAh_pos {r n_bot rem j : ℕ} (hpos : 1 ≤ qAh r n_bot rem j) :
    isQuiet4 (2 * rem + n_bot) j r = true := by
  cases rem with
  | zero => simp [qAh] at hpos
  | succ rem =>
      simp only [qAh] at hpos
      split_ifs at hpos with hq
      · exact hq
      · omega

/-- Exact chain extraction from `qAh`: any `d = qAh r n_bot rem j ≥ 1` (`n_bot ≥ 8`) locks the
top signed residue directly onto an `h = 4` quiet bottom residue `b_bot` via
`b_top = 3^(j_bot - j) * b_bot`. -/
theorem exists_quiet4_chain_of_qAh (r n_bot : ℕ) (hnb : 8 ≤ n_bot) :
    ∀ (rem j : ℕ), 1 ≤ qAh r n_bot rem j →
      let d := qAh r n_bot rem j
      ∃ j_bot : ℕ,
        j ≤ j_bot ∧ j_bot ≤ j + 2 * (d - 1) ∧
        isQuiet4 (2 * (rem + 1 - d) + n_bot) j_bot r = true ∧
        signedRes (2 * rem + n_bot) j r =
          (3 : ℤ) ^ (j_bot - j) * signedRes (2 * (rem + 1 - d) + n_bot) j_bot r
  | 0, _, hpos => by simp [qAh] at hpos
  | rem + 1, j, hpos => by
      intro d
      have hpar : isQuiet4 (2 * (rem + 1) + n_bot) j r = true := isQuiet4_of_qAh_pos hpos
      have hd_eq : d = 1 + max (qAh r n_bot rem j)
          (max (qAh r n_bot rem (j + 1)) (qAh r n_bot rem (j + 2))) := by
        dsimp only [d]; simp [qAh, hpar]
      by_cases hd1 : d = 1
      · refine ⟨j, le_rfl, by omega, ?_, ?_⟩
        · rwa [show (rem + 1) + 1 - d = rem + 1 by omega]
        · rw [show (rem + 1) + 1 - d = rem + 1 by omega, Nat.sub_self, pow_zero, one_mul]
      · have hd_ge2 : 2 ≤ d := by omega
        have hstep_m : ∃ m : ℕ, m ≤ 2 ∧ qAh r n_bot rem (j + m) = d - 1 := by
          by_cases h0 : qAh r n_bot rem j ≥ max (qAh r n_bot rem (j + 1)) (qAh r n_bot rem (j + 2))
          · exact ⟨0, by omega, by simp only [add_zero]; omega⟩
          · by_cases h1 : qAh r n_bot rem (j + 1) ≥ qAh r n_bot rem (j + 2)
            · exact ⟨1, by omega, by omega⟩
            · exact ⟨2, by omega, by omega⟩
        obtain ⟨m, hm, hqm⟩ := hstep_m
        have hchi_pos : 1 ≤ qAh r n_bot rem (j + m) := by omega
        have hchi : isQuiet4 (2 * rem + n_bot) (j + m) r = true := isQuiet4_of_qAh_pos hchi_pos
        have hforc : signedRes (2 * (rem + 1) + n_bot) j r =
            (3 : ℤ) ^ m * signedRes (2 * rem + n_bot) (j + m) r := by
          have := h4_parent_child_integer_forcing
            (n := 2 * rem + n_bot) (j := j) (m := m) (r := r) (by omega) hm
            (by rwa [show 2 * rem + n_bot + 2 = 2 * (rem + 1) + n_bot by omega]) hchi
          simpa [show 2 * rem + n_bot + 2 = 2 * (rem + 1) + n_bot by omega] using this
        obtain ⟨j_bot, hjl, hju, hqb, hch⟩ :=
          exists_quiet4_chain_of_qAh r n_bot hnb rem (j + m) hchi_pos
        rw [hqm] at hju hqb hch
        have hidx : (rem + 1) + 1 - d = rem + 1 - (d - 1) := by omega
        refine ⟨j_bot, by omega, by omega, ?_, ?_⟩
        · rwa [hidx]
        · rw [hidx, hforc, hch, ← mul_assoc, ← pow_add,
            show m + (j_bot - (j + m)) = j_bot - j by omega]

/-- **Step B (Bounded-Streak Decay Induction):**
If every reachable `qAh` below `(rem, j)` is capped by `d_max`, then with
`γ := (lamLoud p)^(1 / (d_max + 1))`, `pascalU2 p (2 * rem + n_bot) j r ≤ γ^(rem - qAh rem j)`. -/
theorem pascalU2_bounded_streak_decay {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (r n_bot d_max : ℕ) (hnb : 5 ≤ n_bot) :
    ∀ (rem j : ℕ),
      (∀ rem' ≤ rem, ∀ j' : ℕ, j ≤ j' → j' ≤ j + 2 * (rem - rem') →
        qAh r n_bot rem' j' ≤ d_max) →
      pascalU2 p (2 * rem + n_bot) j r ≤
        ((lamLoud p) ^ ((1 : ℝ) / ((d_max + 1 : ℕ) : ℝ))) ^ ((rem : ℝ) - (qAh r n_bot rem j : ℝ))
  | 0, j, _ => by
      simp only [qAh, Nat.cast_zero, sub_self, Real.rpow_zero]
      exact pascalU2_le_one hp0.le hp1.le _ _ _
  | rem + 1, j, hcap => by
      set γ : ℝ := (lamLoud p) ^ ((1 : ℝ) / ((d_max + 1 : ℕ) : ℝ))
      have hlam_pos : 0 < lamLoud p := lamLoud_pos hp0 hp1
      have hlam_lt : lamLoud p < 1 := lamLoud_lt_one hp0 hp1
      have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hlam_pos _
      have hγ_le1 : γ ≤ 1 :=
        Real.rpow_le_one hlam_pos.le hlam_lt.le (by positivity)
      have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
      have hstep_ih : ∀ m : ℕ, m ≤ 2 →
          pascalU2 p (2 * rem + n_bot) (j + m) r ≤
            γ ^ ((rem : ℝ) - (qAh r n_bot rem (j + m) : ℝ)) := fun m hm =>
        pascalU2_bounded_streak_decay hp0 hp1 r n_bot d_max hnb rem (j + m)
          (fun rem' hle j' hj1 hj2 => hcap rem' (by omega) j' (by omega) (by omega))
      have heq_n : 2 * (rem + 1) + n_bot = (2 * rem + n_bot) + 2 := by omega
      rw [heq_n]
      simp only [pascalU2]
      cases hq_cur : isQuiet4 ((2 * rem + n_bot) + 2) j r with
      | true =>
          set q_top := qAh r n_bot (rem + 1) j
          have hqt_eq : q_top = 1 + max (qAh r n_bot rem j)
              (max (qAh r n_bot rem (j + 1)) (qAh r n_bot rem (j + 2))) := by
            dsimp only [q_top]; simp only [qAh, heq_n, hq_cur, ↓reduceIte]
          have hbd_m : ∀ m : ℕ, m ≤ 2 →
              pascalU2 p (2 * rem + n_bot) (j + m) r ≤
                γ ^ (((rem + 1 : ℕ) : ℝ) - (q_top : ℝ)) := fun m hm => by
            refine (hstep_ih m hm).trans ?_
            refine Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_le1 ?_
            have hle_m : qAh r n_bot rem (j + m) ≤ q_top - 1 := by
              interval_cases m
              · simp only [add_zero]; omega
              · omega
              · omega
            have hcast : (qAh r n_bot rem (j + m) : ℝ) ≤ (q_top : ℝ) - 1 := by
              have : (qAh r n_bot rem (j + m) : ℝ) + 1 ≤ (q_top : ℝ) := by
                exact_mod_cast (by omega : qAh r n_bot rem (j + m) + 1 ≤ q_top)
              linarith
            push_cast; linarith
          have h0 := hbd_m 0 (by omega)
          have h1 := hbd_m 1 (by omega)
          have h2 := hbd_m 2 (by omega)
          simp only [add_zero] at h0
          have hcos : |Real.cos (Real.pi * (nodeU ((2 * rem + n_bot) + 2) j r : ℝ) /
              ((2 ^ ((2 * rem + n_bot) + 2) : ℕ) : ℝ))| ≤ 1 := Real.abs_cos_le_one _
          have hu1_nn := pascalU2_nonneg hp0.le hp1.le (2 * rem + n_bot) (j + 1) r
          have hmid : 2 * p * (1 - p) *
              |Real.cos (Real.pi * (nodeU ((2 * rem + n_bot) + 2) j r : ℝ) /
                ((2 ^ ((2 * rem + n_bot) + 2) : ℕ) : ℝ))| *
              pascalU2 p (2 * rem + n_bot) (j + 1) r ≤
            2 * p * (1 - p) * pascalU2 p (2 * rem + n_bot) (j + 1) r := by
            have := mul_le_mul_of_nonneg_right hcos hu1_nn
            nlinarith [mul_nonneg hp0.le hq]
          nlinarith [sq_nonneg (1 - p), sq_nonneg p, mul_nonneg hp0.le hq]
      | false =>
          have hqt_zero : qAh r n_bot (rem + 1) j = 0 := by
            simp only [qAh, heq_n, hq_cur, Bool.false_eq_true, ↓reduceIte]
          rw [hqt_zero, Nat.cast_zero, sub_zero]
          have hbd_m : ∀ m : ℕ, m ≤ 2 →
              pascalU2 p (2 * rem + n_bot) (j + m) r ≤
                γ ^ ((rem : ℝ) - (d_max : ℝ)) := fun m hm => by
            refine (hstep_ih m hm).trans ?_
            refine Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_le1 ?_
            have hle_d : qAh r n_bot rem (j + m) ≤ d_max :=
              hcap rem (by omega) (j + m) (by omega) (by omega)
            have : (qAh r n_bot rem (j + m) : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hle_d
            linarith
          have h0 := hbd_m 0 (by omega)
          have h1 := hbd_m 1 (by omega)
          have h2 := hbd_m 2 (by omega)
          simp only [add_zero] at h0
          have hcos := abs_cos_le_of_not_isQuiet4 (n := (2 * rem + n_bot) + 2) (by omega) hq_cur
          have hu1_nn := pascalU2_nonneg hp0.le hp1.le (2 * rem + n_bot) (j + 1) r
          have hmid : 2 * p * (1 - p) *
              |Real.cos (Real.pi * (nodeU ((2 * rem + n_bot) + 2) j r : ℝ) /
                ((2 ^ ((2 * rem + n_bot) + 2) : ℕ) : ℝ))| *
              pascalU2 p (2 * rem + n_bot) (j + 1) r ≤
            2 * p * (1 - p) * Real.cos (Real.pi / 16) *
              pascalU2 p (2 * rem + n_bot) (j + 1) r := by
            have := mul_le_mul_of_nonneg_right hcos hu1_nn
            nlinarith [mul_nonneg hp0.le hq]
          have hcos_nn : 0 ≤ Real.cos (Real.pi / 16) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          have hsum_le : (1 - p) ^ 2 * pascalU2 p (2 * rem + n_bot) j r +
              2 * p * (1 - p) *
                |Real.cos (Real.pi * (nodeU ((2 * rem + n_bot) + 2) j r : ℝ) /
                  ((2 ^ ((2 * rem + n_bot) + 2) : ℕ) : ℝ))| *
                pascalU2 p (2 * rem + n_bot) (j + 1) r +
              p ^ 2 * pascalU2 p (2 * rem + n_bot) (j + 2) r ≤
            lamLoud p * γ ^ ((rem : ℝ) - (d_max : ℝ)) := by
            unfold lamLoud
            nlinarith [sq_nonneg (1 - p), sq_nonneg p, mul_nonneg (mul_nonneg hp0.le hq) hcos_nn]
          refine hsum_le.trans_eq ?_
          have hgam_pow : γ ^ ((d_max : ℝ) + 1) = lamLoud p := by
            dsimp only [γ]
            rw [← Real.rpow_mul hlam_pos.le]
            have hne : ((d_max + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            rw [show ((1 : ℝ) / ((d_max + 1 : ℕ) : ℝ)) * ((d_max : ℝ) + 1) = 1 by
              push_cast at hne ⊢; field_simp [hne], Real.rpow_one]
          rw [← hgam_pow, ← Real.rpow_add hγ_pos]
          congr 1; push_cast; ring

/-! ## 3. Ridout `n = 1` Instantiation of `#598`'s `SchlickeweiSAdicSubspaceProp` -/

lemma padicValNat_three_bound_of_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (e : ℕ) (hdvd : 3 ^ e ∣ a * b) : e ≤ a.factorization 3 + b.factorization 3 := by
  have h1 :=
    (Nat.factorization_le_iff_dvd (by positivity : 3 ^ e ≠ 0) (Nat.mul_ne_zero ha hb)).mpr hdvd 3
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.Prime.factorization_self (by decide : Nat.Prime 3), mul_one,
    Nat.factorization_mul ha hb, Finsupp.add_apply] at h1
  exact h1

/-- **Ridout `n = 1` Quiet-Streak Cap:**
Instantiating `#598`'s `SchlickeweiSAdicSubspaceProp` at `n = 1`, `cs = [-(r : ℤ)]` caps every
contiguous `h = 4` quiet streak (`j_bot ≤ B`) starting above `J_max(r, ε)` at
`qAh ≤ (3/2) * ε * B + C(r, ε)` (using only `3 < 4` for `log_2 3 < 2`). -/
theorem ridout_caps_quiet4_streaks_of_schlickewei
    (hSch : SchlickeweiSAdicSubspaceProp)
    {r : ℕ} (hr_odd : Odd r) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2) :
    ∃ (J_max : ℕ) (C_rad : ℝ), 0 ≤ C_rad ∧
      ∀ (B n_bot rem j : ℕ), 8 ≤ n_bot → 2 * rem + n_bot ≤ B →
        J_max < j → j + 2 * rem ≤ B →
        (qAh r n_bot rem j : ℝ) ≤ (3 / 2 : ℝ) * ε * (B : ℝ) + C_rad := by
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
  intro B n_bot rem j hnb hlenB hj_gt hj_ub
  set d := qAh r n_bot rem j
  by_cases hd0 : d = 0
  · rw [hd0, Nat.cast_zero]; positivity
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hd_le_rem : d ≤ rem := qAh_le_rem r n_bot rem j
  obtain ⟨j_bot, hjl, hju, hqb, hch⟩ := exists_quiet4_chain_of_qAh r n_bot hnb rem j hd_pos
  set n_top : ℕ := 2 * rem + n_bot
  set n_bot_s : ℕ := 2 * (rem + 1 - d) + n_bot
  set b_bot : ℤ := signedRes n_bot_s j_bot r
  have hb_odd : b_bot % 2 ≠ 0 := signedRes_odd (by omega) hr_odd
  have hb_abs_ge1 : (1 : ℤ) ≤ |b_bot| := Int.one_le_abs (by omega)
  have hb_lt : |b_bot| < (2 : ℤ) ^ (n_bot_s - 4) := by
    unfold isQuiet4 at hqb; exact of_decide_eq_true hqb
  set X₀ : ℤ := (3 : ℤ) ^ (1 + j_bot) * b_bot
  have hX0_odd : X₀ % 2 = 1 := by
    have h3odd : ∀ e : ℕ, ((3 : ℤ) ^ e) % 2 = 1 := fun e => by
      induction e with
      | zero => norm_num
      | succ e ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
    have hbo : b_bot % 2 = 1 := by omega
    rw [Int.mul_emod, h3odd (1 + j_bot), hbo]; norm_num
  have hdvd : (2 : ℤ) ^ n_top ∣ (X₀ + -(r : ℤ)) := by
    have htop := two_pow_dvd_three_pow_mul_signedRes_sub n_top j r
    rw [hch] at htop
    have heq : (3 : ℤ) ^ (1 + j) * ((3 : ℤ) ^ (j_bot - j) * b_bot) - (r : ℤ) = X₀ + -(r : ℤ) := by
      dsimp only [X₀]; rw [← mul_assoc, ← pow_add, show 1 + j + (j_bot - j) = 1 + j_bot by omega]
      ring
    rwa [heq] at htop
  obtain ⟨q_d, hqd_eq⟩ := hdvd
  have hqd_ne : q_d ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hqd_eq
    have heq_int : (3 : ℤ) ^ (1 + j_bot) * b_bot = (r : ℤ) := by linarith
    have hd_nat : 3 ^ (1 + j_bot) ∣ r := by
      refine ⟨b_bot.natAbs, ?_⟩
      have := congrArg Int.natAbs heq_int
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this.symm
    have hle := (Nat.factorization_le_iff_dvd (by positivity) (by omega)).mpr hd_nat 3
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self (by decide : Nat.Prime 3), mul_one] at hle
    omega
  have hqd_ge1 : (1 : ℤ) ≤ |q_d| := Int.one_le_abs hqd_ne
  have hnot_small : ¬ (|(b_bot : ℝ)| * 1 <
      (2 : ℝ) ^ n_top * (B_ht * (2 : ℝ) ^ n_top * |(q_d : ℝ)|) ^ (-ε)) := by
    intro hsmall
    let ts : List OrderedUnitTerm := [⟨-(r : ℤ), 0, 0⟩]
    have hht : ∀ t ∈ ts, |(t.eval : ℝ)| ≤ B_ht * (2 : ℝ) ^ n_top * |(q_d : ℝ)| := by
      intro t ht; simp only [ts, List.mem_singleton] at ht; subst ht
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
    | cons b rest =>
        have hrest : rest = [] := by
          have := hp_spec.1; rw [hb_list] at this; simpa using this
        subst hrest
        simp only [ts, hb_list, List.zipWith_cons_cons, List.zipWith_nil_left,
          List.sum_cons, List.sum_nil, add_zero, OrderedUnitTerm.eval, pow_zero, mul_one] at hp_eq
        by_cases hp1z : p.1 = 0
        · rw [hp1z, zero_mul, zero_add] at hp_eq
          have hbnz : b ≠ 0 := by
            rcases hp_spec.2 with h1 | ⟨b', hb', hb'nz⟩
            · exact absurd hp1z h1
            · rw [hb_list] at hb'; simp at hb'; subst hb'; exact hb'nz
          have : b * (r : ℤ) = 0 := by linarith
          rcases mul_eq_zero.mp this with hb0 | hr0
          · exact hbnz hb0
          · omega
        · have heq_b : p.1 * ((3 : ℤ) ^ (1 + j_bot) * b_bot) = b * (r : ℤ) := by
            dsimp only [X₀] at hp_eq; linarith
          have hbnz : b ≠ 0 := by
            intro hb0
            rw [hb0, zero_mul] at heq_b
            rcases mul_eq_zero.mp heq_b with h1 | h2
            · exact hp1z h1
            · rcases mul_eq_zero.mp h2 with h3 | h4
              · exact absurd h3 (by positivity)
              · omega
          have hd_nat : 3 ^ (1 + j_bot) ∣ b.natAbs * r := by
            have := congrArg Int.natAbs heq_b
            refine ⟨p.1.natAbs * b_bot.natAbs, ?_⟩
            simpa [Int.natAbs_mul, Int.natAbs_pow, mul_assoc, mul_left_comm, mul_comm] using this.symm
          have hv := padicValNat_three_bound_of_dvd (Int.natAbs_ne_zero.mpr hbnz) (by omega)
            (1 + j_bot) hd_nat
          have hj_sup : b.natAbs.factorization 3 ≤ H.sup J_of := by
            have := Finset.le_sup (f := J_of) hp_mem
            simpa [J_of, hb_list] using this
          omega
  have hge : (2 : ℝ) ^ n_top * (B_ht * (2 : ℝ) ^ n_top * |(q_d : ℝ)|) ^ (-ε) ≤ |(b_bot : ℝ)| := by
    push Not at hnot_small; simpa using hnot_small
  have h2Tqd_le' : (2 : ℝ) ^ n_top * |(q_d : ℝ)| ≤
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
  have h3_le_4 : (3 : ℝ) ^ (1 + j_bot) ≤ (2 : ℝ) ^ (2 * (1 + B)) := by
    have hjB : 1 + j_bot ≤ 1 + B := by omega
    calc (3 : ℝ) ^ (1 + j_bot) ≤ (3 : ℝ) ^ (1 + B) := pow_le_pow_right₀ (by norm_num) hjB
      _ ≤ (4 : ℝ) ^ (1 + B) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (2 : ℝ) ^ (2 * (1 + B)) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  have hrhs_lb : (2 : ℝ) ^ n_top *
      ((2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + B)) * |(b_bot : ℝ)|) ^ (-ε) ≤ |(b_bot : ℝ)| := by
    refine le_trans ?_ hge
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    calc B_ht * (2 : ℝ) ^ n_top * |(q_d : ℝ)|
        = B_ht * ((2 : ℝ) ^ n_top * |(q_d : ℝ)|) := by ring
      _ ≤ B_ht * ((2 * B_ht) * (3 : ℝ) ^ (1 + j_bot) * |(b_bot : ℝ)|) :=
            mul_le_mul_of_nonneg_left h2Tqd_le' (by positivity)
      _ ≤ B_ht * ((2 * B_ht) * (2 : ℝ) ^ (2 * (1 + B)) * |(b_bot : ℝ)|) := by
            have h1 := mul_le_mul_of_nonneg_left h3_le_4 (by positivity : (0 : ℝ) ≤ 2 * B_ht)
            have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (b_bot : ℝ))
            exact mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ B_ht)
      _ = (2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + B)) * |(b_bot : ℝ)| := by ring
  have hpow_gt : (2 : ℝ) ^ n_top <
      ((2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + B))) ^ ε *
        ((2 : ℝ) ^ (n_bot_s - 4)) ^ (1 + ε) := by
    have hb_pos : 0 < |(b_bot : ℝ)| := by exact_mod_cast (by omega : (0 : ℤ) < |b_bot|)
    have hmul : (2 : ℝ) ^ n_top ≤
        ((2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + B))) ^ ε * |(b_bot : ℝ)| ^ (1 + ε) := by
      have hposA : 0 < (2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + B)) := by positivity
      rw [Real.mul_rpow hposA.le hb_pos.le, Real.rpow_neg hposA.le, Real.rpow_neg hb_pos.le] at hrhs_lb
      have h1 := mul_le_mul_of_nonneg_left hrhs_lb (Real.rpow_nonneg hposA.le ε)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hb_pos.le ε)
      have hcomb : |(b_bot : ℝ)| * |(b_bot : ℝ)| ^ ε = |(b_bot : ℝ)| ^ (1 + ε) := by
        rw [Real.rpow_add hb_pos, Real.rpow_one]
      calc (2 : ℝ) ^ n_top
          = ((2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + B))) ^ ε *
              ((2 : ℝ) ^ n_top * (((2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + B))) ^ ε)⁻¹ *
                (|(b_bot : ℝ)| ^ ε)⁻¹) * |(b_bot : ℝ)| ^ ε := by
                field_simp [ne_of_gt (Real.rpow_pos_of_pos hposA ε),
                  ne_of_gt (Real.rpow_pos_of_pos hb_pos ε)]
        _ ≤ ((2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + B))) ^ ε * |(b_bot : ℝ)| * |(b_bot : ℝ)| ^ ε := by
              simpa [mul_assoc] using h2
        _ = ((2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + B))) ^ ε * |(b_bot : ℝ)| ^ (1 + ε) := by
              rw [mul_assoc, hcomb]
    have hb_r_lt : |(b_bot : ℝ)| < (2 : ℝ) ^ (n_bot_s - 4) := by exact_mod_cast hb_lt
    have hrpow_lt := Real.rpow_lt_rpow hb_pos.le hb_r_lt (by linarith : (0 : ℝ) < 1 + ε)
    have hApos : 0 < ((2 * B_ht ^ 2) * (2 : ℝ) ^ (2 * (1 + B))) ^ ε :=
      Real.rpow_pos_of_pos (by positivity) ε
    nlinarith
  have hlog := Real.log_lt_log (by positivity) hpow_gt
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_rpow (by positivity), Real.log_pow] at hlog
  have hdiv : (n_top : ℝ) <
      ε * (Real.log (2 * B_ht ^ 2) / Real.log 2 + 2 * (1 + B)) +
        (1 + ε) * ((n_bot_s - 4 : ℕ) : ℝ) := by
    have := div_lt_div_of_pos_right hlog hlog2_pos
    field_simp [ne_of_gt hlog2_pos] at this ⊢
    push_cast at this
    linarith
  have hnb_rel : (n_bot_s - 4 : ℕ) + 2 * (d - 1) + 4 = n_top := by omega
  have hnb_cast : ((n_bot_s - 4 : ℕ) : ℝ) = (n_top : ℝ) - 2 * ((d : ℝ) - 1) - 4 := by
    have : ((n_bot_s - 4 : ℕ) : ℝ) + 2 * ((d : ℝ) - 1) + 4 = (n_top : ℝ) := by
      exact_mod_cast hnb_rel
    linarith
  rw [hnb_cast] at hdiv
  have hlogB : Real.log (2 * B_ht ^ 2) / Real.log 2 ≤ 2 * (Real.log (2 * B_ht) / Real.log 2) := by
    have hle : 2 * B_ht ^ 2 ≤ (2 * B_ht) ^ 2 := by nlinarith
    have := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at this
    exact (div_le_div_of_nonneg_right this hlog2_pos.le).trans_eq (by ring)
  have hnt_le_B : (n_top : ℝ) ≤ (B : ℝ) := by exact_mod_cast hlenB
  have h2e_le1 : 2 * ε ≤ 1 := by linarith
  have hpos_d : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    linarith
  nlinarith

end

end CollatzAnalytic.QuietStreakDriftAndRidoutCapBase

/- APAF Bioinformatics | QuietStreakDriftAndRidoutCapBase.lean | Approved | 2026-12-20 -/
