/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.UnconditionalMinLoudAndSubexpBase

/-!
# Unconditional `3`-Adic Rational-Frequency Ballot Vanishing (`#612` Base 3A)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) on the actual unweighted Collatz strict-ballot tree `C_L`:

- **Theorem 3A (`unconditional_three_adic_rational_freq_ballot_vanishing`):**
  For every fixed `k : ℕ` and every nonzero integer `b : ℤ`, uniformly over all `r : ZMod (2^L)`
  satisfying `(3 : ZMod (2^L)) ^ k * r = (b : ZMod (2^L))`,
  `‖ballotNu 0 0 L r‖ → 0` as `L → ∞` (at quantitative rate `exp(-c * log L / log log L)`).

Proof reuses `#605`'s `MultiStreakIntervalPeelingAndMinLoudBase` quiet-streak decomposition
directly: multiplying `2^{s.b_top} ∣ (3^{1+s.m_bot} s.b_val - r_odd)` by `3^k` cancels `r_odd`
against `b_odd`, feeding straight into `unconditional_two_adic_two_log_three_pow_mul_sub_bound`.
-/

namespace CollatzAnalytic.RationalThreeAdicFreqVanishingBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.TruncatedBallotSupermartingaleBase
open CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase
open CollatzAnalytic.TwoAdicTwoLogTheoremBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase

/-! ## 1. Shifted Quiet-Streak Bound When `3^k * r_odd ≡ ± b_odd (mod 2^{L_eff})` -/

def topOfQ : List QuietStreakRec → ℕ
  | [] => 0
  | s :: _ => s.b_top

def gapBelowQ (l : List QuietStreakRec) : ℕ :=
  topOfQ l - spanSum l

lemma spanSum_le_topOfQ_of_valid {L_eff C_lo K_eff r : ℕ} {l : List QuietStreakRec}
    (hval : IsValidDisjointStreaks L_eff C_lo K_eff r l) :
    spanSum l ≤ topOfQ l := by
  rcases hval with ⟨hmem, hpw⟩
  induction l with
  | nil => simp [spanSum, topOfQ]
  | cons s rest ih =>
      have hpw_c := List.pairwise_cons.mp hpw
      have hrest := ih (fun x hx => hmem x (List.mem_cons_of_mem s hx)) hpw_c.2
      have hs_ab := (hmem s (List.mem_cons_self ..)).2.1
      have htop_le : topOfQ rest ≤ s.a_bot := by
        cases rest with
        | nil => simp [topOfQ]
        | cons s' rs => exact hpw_c.1 s' (List.mem_cons_self ..)
      have hsp_eq : spanSum (s :: rest) = (s.b_top - s.a_bot) + spanSum rest := rfl
      have htop_eq : topOfQ (s :: rest) = s.b_top := rfl
      rw [hsp_eq, htop_eq]
      omega

lemma gapBelowQ_tail_le {L_eff C_lo K_eff r : ℕ} {s : QuietStreakRec}
    {rest : List QuietStreakRec}
    (hval : IsValidDisjointStreaks L_eff C_lo K_eff r (s :: rest)) :
    gapBelowQ rest ≤ gapBelowQ (s :: rest) := by
  have hs_ab := (hval.1 s (List.mem_cons_self ..)).2.1
  have hpw := (List.pairwise_cons.mp hval.2).1
  have htop_le : topOfQ rest ≤ s.a_bot := by
    cases rest with
    | nil => simp [topOfQ]
    | cons s' rs => exact hpw s' (List.mem_cons_self ..)
  have hsp_le : spanSum rest ≤ topOfQ rest :=
    spanSum_le_topOfQ_of_valid ⟨fun x hx => hval.1 x (List.mem_cons_of_mem s hx),
      (List.pairwise_cons.mp hval.2).2⟩
  have hgb1 : gapBelowQ rest = topOfQ rest - spanSum rest := rfl
  have hgb2 : gapBelowQ (s :: rest) = s.b_top - ((s.b_top - s.a_bot) + spanSum rest) := rfl
  rw [hgb1, hgb2]
  omega

lemma a_bot_le_gap_add_topQ {L_eff C_lo K_eff r : ℕ} {s : QuietStreakRec}
    {rest : List QuietStreakRec}
    (hval : IsValidDisjointStreaks L_eff C_lo K_eff r (s :: rest)) :
    s.a_bot ≤ gapBelowQ (s :: rest) + topOfQ rest := by
  have hs_ab := (hval.1 s (List.mem_cons_self ..)).2.1
  have hpw := (List.pairwise_cons.mp hval.2).1
  have htop_le : topOfQ rest ≤ s.a_bot := by
    cases rest with
    | nil => simp [topOfQ]
    | cons s' rs => exact hpw s' (List.mem_cons_self ..)
  have hsp_le : spanSum rest ≤ topOfQ rest :=
    spanSum_le_topOfQ_of_valid ⟨fun x hx => hval.1 x (List.mem_cons_of_mem s hx),
      (List.pairwise_cons.mp hval.2).2⟩
  have hgb2 : gapBelowQ (s :: rest) = s.b_top - ((s.b_top - s.a_bot) + spanSum rest) := rfl
  rw [hgb2]
  omega

private lemma streak_b_top_le_F_mul_shifted {L_eff K_eff r_odd k b_pos : ℕ} {sgn : ℤ}
    (hLeff : 4 ≤ L_eff) (hr_odd : Odd r_odd)
    (hb_odd : Odd b_pos) (hb_lt : b_pos < 2 ^ K_eff)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hcong : (2 : ℤ) ^ L_eff ∣ ((3 : ℤ) ^ k * (r_odd : ℤ) - sgn * (b_pos : ℤ)))
    {s : QuietStreakRec}
    (hs_a : 10 ≤ s.a_bot) (hs_b : 14 ≤ s.b_top) (hs_bL : s.b_top ≤ L_eff)
    (hs_m : 1 + s.m_bot ≤ L_eff) (hs_3 : 2 ^ K_eff < 3 ^ (1 + s.m_bot))
    (hs_nz : s.b_val ≠ 0) (hs_abs : |s.b_val| < (2 : ℤ) ^ (s.a_bot - 7))
    (hs_dvd : (2 : ℤ) ^ s.b_top ∣ ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r_odd : ℤ))) :
    (s.b_top : ℝ) ≤ ((C_2log : ℝ) * (Real.log ((L_eff + k : ℕ) : ℝ)) ^ 2) *
      ((K_eff : ℝ) + (s.a_bot : ℝ)) := by
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_abs : sgn.natAbs = 1 := by rcases hsgn with rfl | rfl <;> decide
  set e : ℕ := 1 + s.m_bot + k
  set b' : ℤ := sgn * s.b_val
  have hdvd_comb : (2 : ℤ) ^ s.b_top ∣ ((3 : ℤ) ^ e * b' - (b_pos : ℤ)) := by
    have h1 : (2 : ℤ) ^ s.b_top ∣ (3 : ℤ) ^ k * ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r_odd : ℤ)) :=
      dvd_mul_of_dvd_right hs_dvd _
    have h2 : (2 : ℤ) ^ s.b_top ∣ ((3 : ℤ) ^ k * (r_odd : ℤ) - sgn * (b_pos : ℤ)) :=
      (pow_dvd_pow (2 : ℤ) hs_bL).trans hcong
    have h3 : (2 : ℤ) ^ s.b_top ∣
        ((3 : ℤ) ^ k * ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r_odd : ℤ)) +
         ((3 : ℤ) ^ k * (r_odd : ℤ) - sgn * (b_pos : ℤ))) := dvd_add h1 h2
    have h4 : (2 : ℤ) ^ s.b_top ∣
        sgn * ((3 : ℤ) ^ k * ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r_odd : ℤ)) +
               ((3 : ℤ) ^ k * (r_odd : ℤ) - sgn * (b_pos : ℤ))) := dvd_mul_of_dvd_right h3 _
    have heq : sgn * ((3 : ℤ) ^ k * ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r_odd : ℤ)) +
        ((3 : ℤ) ^ k * (r_odd : ℤ) - sgn * (b_pos : ℤ))) = (3 : ℤ) ^ e * b' - (b_pos : ℤ) := by
      have hp : (3 : ℤ) ^ e = (3 : ℤ) ^ (1 + s.m_bot) * (3 : ℤ) ^ k := by
        dsimp only [e]; exact pow_add (3 : ℤ) (1 + s.m_bot) k
      rw [hp]; dsimp only [b']
      calc sgn * ((3 : ℤ) ^ k * ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r_odd : ℤ)) +
            ((3 : ℤ) ^ k * (r_odd : ℤ) - sgn * (b_pos : ℤ)))
          = (3 : ℤ) ^ (1 + s.m_bot) * (3 : ℤ) ^ k * (sgn * s.b_val) - (sgn * sgn) * (b_pos : ℤ) := by ring
        _ = (3 : ℤ) ^ (1 + s.m_bot) * (3 : ℤ) ^ k * (sgn * s.b_val) - (b_pos : ℤ) := by
            rw [hsgn_sq, one_mul]
    rwa [heq] at h4
  have hb'_odd : Odd b' := by
    have h2dvd : (2 : ℤ) ∣ ((3 : ℤ) ^ e * b' - (b_pos : ℤ)) :=
      (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ s.b_top)).trans hdvd_comb
    have hbp_z : Odd (b_pos : ℤ) := by exact_mod_cast hb_odd
    have h3_z : Odd ((3 : ℤ) ^ e) := Odd.pow (by decide : Odd (3 : ℤ))
    rcases h2dvd with ⟨q, hq⟩
    rcases hbp_z with ⟨u, hu⟩
    by_contra hnot
    rcases Int.not_odd_iff_even.mp hnot with ⟨w, hw⟩
    rcases h3_z with ⟨t, ht⟩
    have : 2 * q = 2 * ((2 * t + 1) * w - u) - 1 := by rw [ht, hw, hu] at hq; linarith
    omega
  have hne : (3 : ℤ) ^ e * b' ≠ (b_pos : ℤ) := by
    intro heq
    have hnat : 3 ^ e * b'.natAbs = b_pos := by
      have := congrArg Int.natAbs heq
      simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
    have hb1 : 1 ≤ b'.natAbs := by
      dsimp only [b']; rw [Int.natAbs_mul, hsgn_abs, one_mul]; exact Int.natAbs_pos.mpr hs_nz
    have h3_le : 3 ^ (1 + s.m_bot) ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) (by dsimp only [e]; omega)
    have hge : 3 ^ e ≤ b_pos := by rw [← hnat]; exact Nat.le_mul_of_pos_right _ hb1
    omega
  let H := max K_eff s.a_bot
  have hH1 : 1 ≤ H := by dsimp only [H]; omega
  have hb'_lt : b'.natAbs < 2 ^ H := by
    have hna : b'.natAbs = s.b_val.natAbs := by dsimp only [b']; rw [Int.natAbs_mul, hsgn_abs, one_mul]
    rw [hna]
    have h1 : (s.b_val.natAbs : ℤ) < (2 : ℤ) ^ (s.a_bot - 7) := by
      simpa [Int.natCast_natAbs] using hs_abs
    have h2 : s.b_val.natAbs < 2 ^ (s.a_bot - 7) := by exact_mod_cast h1
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by dsimp only [H]; omega))
  have hr_ltH : b_pos < 2 ^ H :=
    lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hval_ge : s.b_top ≤ padicValNat 2 ((3 : ℤ) ^ e * b' - (b_pos : ℤ)).natAbs := by
    have hd_nat : 2 ^ s.b_top ∣ ((3 : ℤ) ^ e * b' - (b_pos : ℤ)).natAbs :=
      Int.natCast_dvd_natCast.mp (by simpa [Int.dvd_natAbs] using hdvd_comb)
    have hne_abs : ((3 : ℤ) ^ e * b' - (b_pos : ℤ)).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
    rw [Nat.padicValNat_def]
    have hfac := (Nat.factorization_le_iff_dvd (by positivity) hne_abs).mpr hd_nat 2
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self (by decide : Nat.Prime 2), mul_one] at hfac
    simpa [Nat.factorization_def _ (by decide : Nat.Prime 2)] using hfac
  have h2log := unconditional_two_adic_two_log_three_pow_mul_sub_bound (e := e) (H := H)
    hb'_odd hb_odd hH1 hb'_lt hr_ltH hne
  have he_le : e ≤ L_eff + k := by dsimp only [e]; omega
  have hlog_mono : Real.log (max (e : ℝ) 4) ≤ Real.log ((L_eff + k : ℕ) : ℝ) :=
    Real.log_le_log (by positivity)
      (max_le (by exact_mod_cast he_le) (by exact_mod_cast (by omega : 4 ≤ L_eff + k)))
  have hlog_nn : 0 ≤ Real.log (max (e : ℝ) 4) :=
    Real.log_nonneg (by linarith [le_max_right (e : ℝ) 4])
  have hH_le : (H : ℝ) ≤ (K_eff : ℝ) + (s.a_bot : ℝ) := by
    exact_mod_cast (show max K_eff s.a_bot ≤ K_eff + s.a_bot by omega)
  have hval_r : (s.b_top : ℝ) ≤ (padicValNat 2 ((3 : ℤ) ^ e * b' - (b_pos : ℤ)).natAbs : ℝ) := by
    exact_mod_cast hval_ge
  have hsq_le : (Real.log (max (e : ℝ) 4)) ^ 2 ≤ (Real.log ((L_eff + k : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog_mono 2
  calc (s.b_top : ℝ)
      ≤ (C_2log : ℝ) * (H : ℝ) * (Real.log (max (e : ℝ) 4)) ^ 2 := hval_r.trans h2log
    _ ≤ (C_2log : ℝ) * ((K_eff : ℝ) + (s.a_bot : ℝ)) * (Real.log ((L_eff + k : ℕ) : ℝ)) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hH_le (by positivity)) hsq_le (sq_nonneg _) (by positivity)
    _ = ((C_2log : ℝ) * (Real.log ((L_eff + k : ℕ) : ℝ)) ^ 2) * ((K_eff : ℝ) + (s.a_bot : ℝ)) := by ring

private lemma telescope_streaks_shifted {L_eff K_eff r_odd k b_pos : ℕ} {sgn : ℤ}
    (hLeff : 4 ≤ L_eff) (hr_odd : Odd r_odd)
    (hb_odd : Odd b_pos) (hb_lt : b_pos < 2 ^ K_eff)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hcong : (2 : ℤ) ^ L_eff ∣ ((3 : ℤ) ^ k * (r_odd : ℤ) - sgn * (b_pos : ℤ)))
    (l : List QuietStreakRec)
    (hval : IsValidDisjointStreaks L_eff 14 K_eff r_odd l) :
    let F : ℝ := (C_2log : ℝ) * (Real.log ((L_eff + k : ℕ) : ℝ)) ^ 2
    (K_eff : ℝ) + (topOfQ l : ℝ) ≤ (3 * F) ^ l.length * ((K_eff : ℝ) + (gapBelowQ l : ℝ)) := by
  dsimp only
  set F : ℝ := (C_2log : ℝ) * (Real.log ((L_eff + k : ℕ) : ℝ)) ^ 2
  have hF_ge1 : (1 : ℝ) ≤ F := by
    have hlogL : (1 : ℝ) ≤ Real.log ((L_eff + k : ℕ) : ℝ) :=
      log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ L_eff + k)))
    have hC1 : (1 : ℝ) ≤ (C_2log : ℝ) := by unfold C_2log; norm_num
    dsimp only [F]; nlinarith
  induction l with
  | nil => simp [topOfQ, gapBelowQ, spanSum]
  | cons s rest ih =>
      have hval_r : IsValidDisjointStreaks L_eff 14 K_eff r_odd rest :=
        ⟨fun x hx => hval.1 x (List.mem_cons_of_mem s hx), (List.pairwise_cons.mp hval.2).2⟩
      have hih := ih hval_r
      have hs := hval.1 s (List.mem_cons_self ..)
      have hb_le : (s.b_top : ℝ) ≤ F * ((K_eff : ℝ) + (s.a_bot : ℝ)) :=
        streak_b_top_le_F_mul_shifted hLeff hr_odd hb_odd hb_lt hsgn hcong
          hs.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
          hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2
      have ha_le : (s.a_bot : ℝ) ≤ (gapBelowQ (s :: rest) : ℝ) + (topOfQ rest : ℝ) := by
        exact_mod_cast a_bot_le_gap_add_topQ hval
      have hg_le : (gapBelowQ rest : ℝ) ≤ (gapBelowQ (s :: rest) : ℝ) := by
        exact_mod_cast gapBelowQ_tail_le hval
      have hpow_ge1 : (1 : ℝ) ≤ (3 * F) ^ rest.length := one_le_pow₀ (by linarith)
      have hih' : (K_eff : ℝ) + (topOfQ rest : ℝ) ≤
          (3 * F) ^ rest.length * ((K_eff : ℝ) + (gapBelowQ (s :: rest) : ℝ)) :=
        hih.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      change (K_eff : ℝ) + (s.b_top : ℝ) ≤
        (3 * F) ^ (rest.length + 1) * ((K_eff : ℝ) + (gapBelowQ (s :: rest) : ℝ))
      rw [pow_succ']
      have hg_nn : (0 : ℝ) ≤ (gapBelowQ (s :: rest) : ℝ) := Nat.cast_nonneg _
      have hK_nn : (0 : ℝ) ≤ (K_eff : ℝ) := Nat.cast_nonneg _
      have ht_nn : (0 : ℝ) ≤ (topOfQ rest : ℝ) := Nat.cast_nonneg _
      have hp_pos : (0 : ℝ) ≤ (3 * F) ^ rest.length := by positivity
      calc (K_eff : ℝ) + (s.b_top : ℝ)
          ≤ (K_eff : ℝ) + F * ((K_eff : ℝ) + (gapBelowQ (s :: rest) : ℝ) + (topOfQ rest : ℝ)) := by
              nlinarith
        _ = (K_eff : ℝ) + F * (gapBelowQ (s :: rest) : ℝ) + F * ((K_eff : ℝ) + (topOfQ rest : ℝ)) := by ring
        _ ≤ (2 * F) * ((K_eff : ℝ) + (gapBelowQ (s :: rest) : ℝ)) +
            F * ((3 * F) ^ rest.length * ((K_eff : ℝ) + (gapBelowQ (s :: rest) : ℝ))) := by
              nlinarith
        _ ≤ (2 * F * (3 * F) ^ rest.length) * ((K_eff : ℝ) + (gapBelowQ (s :: rest) : ℝ)) +
            (F * (3 * F) ^ rest.length) * ((K_eff : ℝ) + (gapBelowQ (s :: rest) : ℝ)) := by
              have : 2 * F ≤ 2 * F * (3 * F) ^ rest.length := le_mul_of_one_le_right (by linarith) hpow_ge1
              nlinarith
        _ = 3 * F * (3 * F) ^ rest.length * ((K_eff : ℝ) + (gapBelowQ (s :: rest) : ℝ)) := by ring

/-- Shifted `minLoud` lower bound for `3^k * r_odd ≡ sgn * b_pos (mod 2^{L_eff})`. -/
theorem unconditional_minLoud_log_bound_shifted
    (L_eff K_eff r_odd k b_pos : ℕ) (sgn : ℤ) (t m : ℕ)
    (hLeff : 16 ≤ L_eff) (hr_odd : Odd r_odd)
    (hb_odd : Odd b_pos) (hb_lt : b_pos < 2 ^ K_eff) (hsgn : sgn = 1 ∨ sgn = -1)
    (hcong : (2 : ℤ) ^ L_eff ∣ ((3 : ℤ) ^ k * (r_odd : ℤ) - sgn * (b_pos : ℤ)))
    (hKt : K_eff ≤ t) (ht_lt : t < L_eff) (hle : 2 ^ t ≤ 3 ^ m) (hmt : m ≤ t) :
    Real.log (((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37)) ≤
      (((minLoud L_eff (L_eff - 14) r_odd t m : ℕ) : ℝ) + 2) *
        (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L_eff + k : ℕ) : ℝ))) := by
  set t_stop := L_eff - 14
  set M := minLoud L_eff t_stop r_odd t m
  have hband : t_stop + 14 ≤ L_eff := by dsimp only [t_stop]; omega
  obtain ⟨streaks, hval, htop, hlen, hcov⟩ :=
    exists_quiet_streak_decomp_with_top_bound L_eff t_stop 14 K_eff r_odd hband le_rfl hr_odd t m hKt hle hmt
  have htel := telescope_streaks_shifted (by omega : 4 ≤ L_eff) hr_odd hb_odd hb_lt hsgn hcong streaks hval
  set F : ℝ := (C_2log : ℝ) * (Real.log ((L_eff + k : ℕ) : ℝ)) ^ 2
  have hlogL : (1 : ℝ) < Real.log ((L_eff + k : ℕ) : ℝ) :=
    lt_of_lt_of_le log_four_gt_one_real
      (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ L_eff + k)))
  have hC1 : (1 : ℝ) ≤ (C_2log : ℝ) := by unfold C_2log; norm_num
  have hF_ge1 : (1 : ℝ) ≤ F := by dsimp only [F]; nlinarith
  have htop_le : topOfQ streaks ≤ L_eff - t := by
    cases streaks with
    | nil => simp [topOfQ]
    | cons s rs => exact htop s (List.mem_cons_self ..)
  have hsp_le : spanSum streaks ≤ topOfQ streaks := spanSum_le_topOfQ_of_valid hval
  have hgap_le : gapBelowQ streaks ≤ 8 * M + 37 := by dsimp only [gapBelowQ]; omega
  have hlen_pow : (3 * F) ^ streaks.length ≤ (3 * F) ^ (M + 1) :=
    pow_le_pow_right₀ (by linarith) hlen
  have hLt_le : ((L_eff - t : ℕ) : ℝ) ≤ ((K_eff : ℝ) + 37) * (6 * F) ^ (M + 2) := by
    have hsum_bd : ((L_eff - t : ℕ) : ℝ) ≤ (8 * (M : ℝ) + 37) + (topOfQ streaks : ℝ) := by
      exact_mod_cast (show L_eff - t ≤ (8 * M + 37) + topOfQ streaks by omega)
    have hK_bd : (K_eff : ℝ) + (gapBelowQ streaks : ℝ) ≤ (K_eff : ℝ) + 37 + 8 * (M : ℝ) := by
      have : (gapBelowQ streaks : ℝ) ≤ 8 * (M : ℝ) + 37 := by exact_mod_cast hgap_le
      linarith
    have h1 : (K_eff : ℝ) + (topOfQ streaks : ℝ) ≤
        (3 * F) ^ (M + 1) * ((K_eff : ℝ) + 37 + 8 * (M : ℝ)) :=
      htel.trans (mul_le_mul hlen_pow hK_bd (by positivity) (by positivity))
    have h2 : (8 * (M : ℝ) + 37) ≤ (3 * F) ^ (M + 1) * ((K_eff : ℝ) + 37 + 8 * (M : ℝ)) := by
      have hp1 : (1 : ℝ) ≤ (3 * F) ^ (M + 1) := one_le_pow₀ (by linarith)
      have hK_nn : (0 : ℝ) ≤ (K_eff : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h3 : (K_eff : ℝ) + 37 + 8 * (M : ℝ) ≤ ((K_eff : ℝ) + 37) * (2 : ℝ) ^ (M + 1) := by
      have hM_le : (M : ℝ) + 1 ≤ (2 : ℝ) ^ (M + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := M + 1)).le
      have hK_nn : (0 : ℝ) ≤ (K_eff : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h4 : 2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1) ≤ (6 * F) ^ (M + 2) := by
      have heq : 2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1) = 2 * (6 * F) ^ (M + 1) := by
        rw [mul_assoc, ← mul_pow, show (3 * F) * 2 = 6 * F by ring]
      rw [heq, pow_succ' (6 * F) (M + 1)]
      exact mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 6 * F)
        (pow_nonneg (by linarith : 0 ≤ 6 * F) (M + 1))
    calc ((L_eff - t : ℕ) : ℝ)
        ≤ (8 * (M : ℝ) + 37) + ((K_eff : ℝ) + (topOfQ streaks : ℝ)) := by
            linarith [Nat.cast_nonneg (α := ℝ) K_eff]
      _ ≤ 2 * (3 * F) ^ (M + 1) * ((K_eff : ℝ) + 37 + 8 * (M : ℝ)) := by linarith
      _ ≤ 2 * (3 * F) ^ (M + 1) * (((K_eff : ℝ) + 37) * (2 : ℝ) ^ (M + 1)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ((K_eff : ℝ) + 37) * (2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1)) := by ring
      _ ≤ ((K_eff : ℝ) + 37) * (6 * F) ^ (M + 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have hdiv_le : ((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37) ≤ (6 * F) ^ (M + 2) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hdiv_pos : (0 : ℝ) < ((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37) :=
    div_pos (by exact_mod_cast (by omega : 0 < L_eff - t)) (by positivity)
  have hlog := Real.log_le_log hdiv_pos hdiv_le
  rw [Real.log_pow] at hlog
  have hlog6F : Real.log (6 * F) =
      Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L_eff + k : ℕ) : ℝ)) := by
    rw [show 6 * F = (6 * (C_2log : ℝ)) * (Real.log ((L_eff + k : ℕ) : ℝ)) ^ 2 by dsimp only [F]; ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  rw [hlog6F] at hlog
  simpa [Nat.cast_add] using hlog

/-! ## 2. Theorem 3A: Unconditional Quantitative Rational-Frequency Vanishing -/

/-- **Explicit quantitative bound (`0` Axioms):** If `3^k * r = b` in `ZMod (2^L)` with
`1 ≤ |b| < 2^K` and `2 * K + 42 ≤ L`, then `‖ballotNu 0 0 L r‖` decays as
`exp(-c * log((L - K - 4) / (K + 37)) / log log (L + k))`. -/
theorem norm_ballotNu_three_adic_rational_le_exp
    {L k K : ℕ} {b : ℤ} {r : ZMod (2 ^ L)}
    (hK1 : 1 ≤ K) (h2K : 2 * K + 42 ≤ L) (hL_ge : 64 ≤ L)
    (hb1 : 1 ≤ b.natAbs) (hb_lt : b.natAbs < 2 ^ K)
    (hreq : (3 : ZMod (2 ^ L)) ^ k * r = (b : ZMod (2 ^ L))) :
    ‖ballotNu 0 0 L r‖ ≤
      Real.exp (-(Real.log (1 / lamBal)) *
        (Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ))) - 2)) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hb_dvd_not : ¬ ((2 ^ L : ℕ) ∣ b.natAbs) := by
    intro hdvd
    have hle : 2 ^ L ≤ b.natAbs := Nat.le_of_dvd (by omega) hdvd
    have hKL : 2 ^ K ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hr_ne0 : r.val ≠ 0 := by
    intro hz
    have hr0 : r = 0 := ZMod.val_injective _ (by simpa using hz)
    rw [hr0, mul_zero] at hreq
    have hd : ((2 ^ L : ℕ) : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b (2 ^ L)).mp hreq.symm
    exact hb_dvd_not (Int.natCast_dvd_natCast.mp (by simpa [Int.dvd_natAbs] using hd))
  obtain ⟨v, r_odd, hr_odd, hfac_r⟩ := nat_factor_two_pow_odd hr_ne0
  obtain ⟨vb, b_pos, hb_odd, hfac_b⟩ := nat_factor_two_pow_odd (by omega : b.natAbs ≠ 0)
  have hL_cong : (2 : ℤ) ^ L ∣ ((3 : ℤ) ^ k * (r.val : ℤ) - b) := by
    have hz : (((3 : ℤ) ^ k * (r.val : ℤ) - b : ℤ) : ZMod (2 ^ L)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, hreq, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hv_eq : v = vb := by
    have hvb_lt : vb < L := by
      by_contra hge; push Not at hge
      have h1 : 1 ≤ b_pos := by rcases hb_odd with ⟨u, rfl⟩; omega
      have h2 : 2 ^ L ≤ b.natAbs := by
        rw [hfac_b]; exact (Nat.pow_le_pow_right (by decide) hge).trans (Nat.le_mul_of_pos_right _ h1)
      have hKL : 2 ^ K ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h3odd : Odd (3 ^ k) := Odd.pow (by decide : Odd 3)
    have hprod_odd : Odd (3 ^ k * r_odd) := h3odd.mul hr_odd
    have hnat_dvd : 2 ^ L ∣ ((3 ^ k * (r.val : ℤ) - b).natAbs) :=
      Int.natCast_dvd_natCast.mp (by simpa [Int.dvd_natAbs] using hL_cong)
    have hval_r : (3 : ℤ) ^ k * (r.val : ℤ) = ((2 ^ v * (3 ^ k * r_odd) : ℕ) : ℤ) := by
      have : r.val = 2 ^ v * r_odd := hfac_r
      rw [this]; push_cast; ring
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2d : (2 : ℤ) ^ (v + 1) ∣ ((3 : ℤ) ^ k * (r.val : ℤ) - b) :=
        (pow_dvd_pow (2 : ℤ) (by omega : v + 1 ≤ L)).trans hL_cong
      have h2b : (2 : ℤ) ^ (v + 1) ∣ b := by
        have hd : 2 ^ (v + 1) ∣ b.natAbs := by
          rw [hfac_b]; exact (Nat.pow_dvd_pow 2 (by omega : v + 1 ≤ vb)).trans (dvd_mul_right _ _)
        exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
      have h2a : (2 : ℤ) ^ (v + 1) ∣ (3 : ℤ) ^ k * (r.val : ℤ) := by
        have := dvd_add h2d h2b; simpa using this
      rw [hval_r] at h2a
      have hna : 2 ^ (v + 1) ∣ 2 ^ v * (3 ^ k * r_odd) := Int.natCast_dvd_natCast.mp h2a
      rw [pow_succ] at hna
      have h2o : 2 ∣ 3 ^ k * r_odd := Nat.dvd_of_mul_dvd_mul_left (by positivity) hna
      rcases hprod_odd with ⟨u, hu⟩; omega
    · have h2d : (2 : ℤ) ^ (vb + 1) ∣ ((3 : ℤ) ^ k * (r.val : ℤ) - b) :=
        (pow_dvd_pow (2 : ℤ) (by omega : vb + 1 ≤ L)).trans hL_cong
      have h2a : (2 : ℤ) ^ (vb + 1) ∣ (3 : ℤ) ^ k * (r.val : ℤ) := by
        rw [hval_r]; exact Int.natCast_dvd_natCast.mpr
          ((Nat.pow_dvd_pow 2 (by omega : vb + 1 ≤ v)).trans (dvd_mul_right _ _))
      have h2b : (2 : ℤ) ^ (vb + 1) ∣ b := by
        have := dvd_sub h2a h2d; simpa using this
      have hnb : 2 ^ (vb + 1) ∣ b.natAbs :=
        Int.natCast_dvd_natCast.mp (by simpa [Int.dvd_natAbs] using h2b)
      rw [hfac_b, pow_succ] at hnb
      have h2o : 2 ∣ b_pos := Nat.dvd_of_mul_dvd_mul_left (by positivity) hnb
      rcases hb_odd with ⟨u, hu⟩; omega
  have hv_lt : v < K := by
    by_contra hge; push Not at hge
    have h1 : 1 ≤ b_pos := by rcases hb_odd with ⟨u, rfl⟩; omega
    have h2 : 2 ^ K ≤ b.natAbs := by
      rw [hfac_b, ← hv_eq]
      exact (Nat.pow_le_pow_right (by decide) hge).trans (Nat.le_mul_of_pos_right _ h1)
    omega
  let sgn : ℤ := if 0 ≤ b then 1 else -1
  have hsgn : sgn = 1 ∨ sgn = -1 := by unfold sgn; split_ifs <;> simp
  have hb_eq : b = (2 : ℤ) ^ v * (sgn * (b_pos : ℤ)) := by
    have hna : b = sgn * (b.natAbs : ℤ) := by
      unfold sgn; split_ifs with h0
      · simp [Int.natAbs_of_nonneg h0]
      · have := Int.ofNat_natAbs_of_nonpos (by omega : b ≤ 0); linarith
    rw [hna, hfac_b, ← hv_eq]; push_cast; ring
  let L_eff := L - v
  let K_eff := K - v
  let t_stop := L_eff - 14
  have hL_eq : L = L_eff + v := by dsimp only [L_eff]; omega
  have hb_pos_lt : b_pos < 2 ^ K_eff := by
    have : 2 ^ v * b_pos < 2 ^ v * 2 ^ K_eff := by
      rw [← pow_add, show v + K_eff = K by dsimp only [K_eff]; omega, hv_eq, ← hfac_b]
      exact hb_lt
    exact Nat.lt_of_mul_lt_mul_left this
  have hcong_eff : (2 : ℤ) ^ L_eff ∣ ((3 : ℤ) ^ k * (r_odd : ℤ) - sgn * (b_pos : ℤ)) := by
    have hmul : (2 : ℤ) ^ v * (2 : ℤ) ^ L_eff ∣
        (2 : ℤ) ^ v * ((3 : ℤ) ^ k * (r_odd : ℤ) - sgn * (b_pos : ℤ)) := by
      rw [← pow_add, show v + L_eff = L by dsimp only [L_eff]; omega]
      have hfac_eq : (2 : ℤ) ^ v * ((3 : ℤ) ^ k * (r_odd : ℤ) - sgn * (b_pos : ℤ)) =
          (3 : ℤ) ^ k * (r.val : ℤ) - b := by
        rw [hb_eq, hfac_r]; push_cast; ring
      rwa [hfac_eq]
    exact (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ v ≠ 0)).mp hmul
  have hr_cast : r = ((r.val : ℤ) : ZMod (2 ^ L)) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hstep1 : ‖ballotNu 0 0 L r‖ ≤ ballotAdaptU2Stop L L_eff t_stop 0 0 r_odd := by
    rw [hr_cast]
    have hpos_z : 1 ≤ (r.val : ℤ).natAbs := Nat.pos_of_ne_zero hr_ne0
    have hfac_z : (r.val : ℤ).natAbs = 2 ^ v * r_odd := hfac_r
    exact norm_ballotNu_le_adapt_stop_of_int L L_eff t_stop (r.val : ℤ) hpos_z v r_odd hfac_z hL_eq
  have hlogD_pos : 0 < Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ)) := by
    have hC1 : (1 : ℝ) < 6 * (C_2log : ℝ) := by unfold C_2log; norm_num
    have hlogL : (1 : ℝ) < Real.log ((L + k : ℕ) : ℝ) :=
      lt_of_lt_of_le log_four_gt_one_real
        (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ L + k)))
    linarith [Real.log_pos hC1, Real.log_pos hlogL]
  have hstep2 : ballotAdaptU2Stop L L_eff t_stop 0 0 r_odd ≤
      Real.exp (-(Real.log (1 / lamBal)) *
        (Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ))) - 2)) := by
    refine ballotAdaptU2Stop_le_of_depth_bound L L_eff t_stop r_odd K_eff _
      (by dsimp only [t_stop]; omega) (by dsimp only [L_eff]; omega)
      (by dsimp only [t_stop, L_eff, K_eff]; omega) (fun t m ht_lo ht_hi hle hmt => ?_)
      K_eff 0 0 (by omega) (by omega) (by decide) (by omega)
    have hsup := ballotAdaptU2Stop_le_lamBal_pow_minLoud L L_eff t_stop r_odd
      (by dsimp only [t_stop]; omega) (by dsimp only [L_eff]; omega) t m hle
    have hmb := unconditional_minLoud_log_bound_shifted L_eff K_eff r_odd k b_pos sgn t m
      (by dsimp only [L_eff]; omega) hr_odd hb_odd hb_pos_lt hsgn hcong_eff ht_lo
      (by dsimp only [L_eff, K_eff]; omega) hle hmt
    have hD_mono : Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L_eff + k : ℕ) : ℝ)) ≤
        Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ)) := by
      have hlogLeff : (1 : ℝ) < Real.log ((L_eff + k : ℕ) : ℝ) :=
        lt_of_lt_of_le log_four_gt_one_real
          (Real.log_le_log (by norm_num) (by exact_mod_cast (by dsimp only [L_eff]; omega : 4 ≤ L_eff + k)))
      have hll : Real.log (Real.log ((L_eff + k : ℕ) : ℝ)) ≤ Real.log (Real.log ((L + k : ℕ) : ℝ)) :=
        Real.log_le_log (by linarith)
          (Real.log_le_log (by exact_mod_cast (by dsimp only [L_eff]; omega : 0 < L_eff + k))
            (by exact_mod_cast (by dsimp only [L_eff]; omega : L_eff + k ≤ L + k)))
      linarith
    have hratio_mono : ((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37) ≤
        ((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37) :=
      div_le_div₀ (by positivity)
        (by exact_mod_cast (by dsimp only [L_eff, K_eff]; omega : L - K - 4 ≤ L_eff - t))
        (by positivity)
        (add_le_add_left (show (K_eff : ℝ) ≤ (K : ℝ) by exact_mod_cast (Nat.sub_le K v)) 37)
    have hlog_mono : Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) ≤
        Real.log (((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37)) :=
      Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < L - K - 4)) (by positivity)) hratio_mono
    have hm_ge : Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
        (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ))) - 2 ≤
        ((minLoud L_eff t_stop r_odd t m : ℕ) : ℝ) := by
      have h1 : Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) ≤
          (((minLoud L_eff t_stop r_odd t m : ℕ) : ℝ) + 2) *
            (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ))) :=
        (hlog_mono.trans hmb).trans (mul_le_mul_of_nonneg_left hD_mono (by positivity))
      linarith [(div_le_iff₀ hlogD_pos).mpr h1]
    have hlam_eq : lamBal ^ minLoud L_eff t_stop r_odd t m =
        Real.exp (-(Real.log (1 / lamBal)) * ((minLoud L_eff t_stop r_odd t m : ℕ) : ℝ)) := by
      have hlp : 0 < lamBal := lamBal_pos
      conv_lhs => rw [← Real.exp_log hlp]
      rw [← Real.exp_nat_mul]
      congr 1; rw [one_div, Real.log_inv]; ring
    rw [hlam_eq] at hsup
    have hlog_inv_pos : 0 < Real.log (1 / lamBal) :=
      Real.log_pos (one_lt_one_div lamBal_pos lamBal_lt_one)
    exact hsup.trans (Real.exp_le_exp.mpr (by nlinarith only [hlog_inv_pos, hm_ge]))
  exact hstep1.trans hstep2

/-- **Theorem 3A (`0` Axioms):** For every fixed `k : ℕ` and nonzero `b : ℤ`,
`‖ballotNu 0 0 L r‖ → 0` uniformly over all `r : ZMod (2^L)` satisfying `3^k * r = b`. -/
theorem unconditional_three_adic_rational_freq_ballot_vanishing
    (k : ℕ) (b : ℤ) (hb : b ≠ 0) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in Filter.atTop,
      ∀ r : ZMod (2 ^ L), (3 : ZMod (2 ^ L)) ^ k * r = (b : ZMod (2 ^ L)) →
        ‖ballotNu 0 0 L r‖ < ε := by
  intro ε hε
  let K : ℕ := b.natAbs + 1
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hb_lt : b.natAbs < 2 ^ K := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  have hb1 : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb
  have hlog_inv_pos : 0 < Real.log (1 / lamBal) :=
    Real.log_pos (one_lt_one_div lamBal_pos lamBal_lt_one)
  have hquot_top : Filter.Tendsto
      (fun L : ℕ =>
        Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ))) - 2)
      Filter.atTop Filter.atTop := by
    have hlow : ∀ᶠ L : ℕ in Filter.atTop,
        (1 / 8 : ℝ) * (Real.log ((L + k : ℕ) : ℝ) / Real.log (Real.log ((L + k : ℕ) : ℝ))) - 2 ≤
          Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
            (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ))) - 2 := by
      have hC_pos : 0 < Real.log (6 * (C_2log : ℝ)) :=
        Real.log_pos (by unfold C_2log; norm_num)
      have hshift_top : Filter.Tendsto (fun L : ℕ => L + k) Filter.atTop Filter.atTop :=
        Filter.tendsto_add_atTop_nat k
      have hll_ev : ∀ᶠ L : ℕ in Filter.atTop,
          Real.log (6 * (C_2log : ℝ)) ≤ 2 * Real.log (Real.log ((L + k : ℕ) : ℝ)) :=
        ((tendsto_log_log_atTop.comp hshift_top).eventually_ge_atTop (Real.log (6 * (C_2log : ℝ)) / 2)).mono
          fun L hL => by
            dsimp only [Function.comp_apply] at hL; linarith
      have hll_pos : ∀ᶠ L : ℕ in Filter.atTop, 0 < Real.log (Real.log ((L + k : ℕ) : ℝ)) :=
        (tendsto_log_log_atTop.comp hshift_top).eventually_gt_atTop 0
      have hnum_ev : ∀ᶠ L : ℕ in Filter.atTop,
          Real.log ((L + k : ℕ) : ℝ) / 2 ≤ Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) := by
        have hsqrt_top : Filter.Tendsto (fun L : ℕ => Real.sqrt ((L + k : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
          Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hshift_top)
        filter_upwards [Filter.eventually_ge_atTop (2 * K + 2 * k + 100),
          hsqrt_top.eventually_ge_atTop (2 * ((K : ℝ) + 37))] with L hL hsq
        have hLk_pos : (0 : ℝ) < ((L + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L + k)
        have hnum_ge : Real.sqrt ((L + k : ℕ) : ℝ) ≤
            ((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37) := by
          rw [le_div_iff₀ (by positivity)]
          have hhalf : ((L + k : ℕ) : ℝ) / 2 ≤ ((L - K - 4 : ℕ) : ℝ) := by
            have hnat : L + k ≤ 2 * (L - K - 4) := by omega
            have hr : ((L + k : ℕ) : ℝ) ≤ 2 * ((L - K - 4 : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          have hsq2 : Real.sqrt ((L + k : ℕ) : ℝ) * Real.sqrt ((L + k : ℕ) : ℝ) = ((L + k : ℕ) : ℝ) :=
            Real.mul_self_sqrt hLk_pos.le
          nlinarith only [hsq, hhalf, hsq2, Real.sqrt_nonneg ((L + k : ℕ) : ℝ)]
        have hl := Real.log_le_log (Real.sqrt_pos.mpr hLk_pos) hnum_ge
        rw [Real.log_sqrt hLk_pos.le] at hl
        exact hl
      filter_upwards [Filter.eventually_ge_atTop 1, hll_ev, hll_pos, hnum_ev] with L hL1 hll hllp hnum
      have hden_le : Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ)) ≤
          4 * Real.log (Real.log ((L + k : ℕ) : ℝ)) := by linarith
      have hden_pos : 0 < Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ)) := by
        linarith
      have hdiv : (Real.log ((L + k : ℕ) : ℝ) / 2) / (4 * Real.log (Real.log ((L + k : ℕ) : ℝ))) ≤
          Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
            (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ))) :=
        div_le_div₀ (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L + k) : (1 : ℝ) ≤ ((L + k : ℕ) : ℝ))])
          hnum hden_pos hden_le
      have heq : (Real.log ((L + k : ℕ) : ℝ) / 2) / (4 * Real.log (Real.log ((L + k : ℕ) : ℝ))) =
          (1 / 8 : ℝ) * (Real.log ((L + k : ℕ) : ℝ) / Real.log (Real.log ((L + k : ℕ) : ℝ))) := by ring
      linarith
    have hrhs : Filter.Tendsto
        (fun L : ℕ => (1 / 8 : ℝ) * (Real.log ((L + k : ℕ) : ℝ) / Real.log (Real.log ((L + k : ℕ) : ℝ))) - 2)
        Filter.atTop Filter.atTop := by
      have hcomp := tendsto_log_div_log_log_atTop.comp (Filter.tendsto_add_atTop_nat k)
      exact Filter.tendsto_atTop_add_const_right _ (-2) (hcomp.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8))
    exact Filter.tendsto_atTop_mono' Filter.atTop hlow hrhs
  have hexp_lt : ∀ᶠ L : ℕ in Filter.atTop,
      Real.exp (-(Real.log (1 / lamBal)) *
        (Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ))) - 2)) < ε := by
    have hbot : Filter.Tendsto
        (fun L : ℕ => -(Real.log (1 / lamBal)) *
          (Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
            (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + k : ℕ) : ℝ))) - 2))
        Filter.atTop Filter.atBot :=
      hquot_top.const_mul_atTop_of_neg (by linarith)
    exact (Real.tendsto_exp_atBot.comp hbot).eventually (gt_mem_nhds hε)
  filter_upwards [Filter.eventually_ge_atTop (max 64 (2 * K + 42)), hexp_lt] with L hL hlt r hreq
  exact (norm_ballotNu_three_adic_rational_le_exp hK1 (le_trans (le_max_right _ _) hL)
    (le_trans (le_max_left _ _) hL) hb1 hb_lt hreq).trans_lt hlt

end

end CollatzAnalytic.RationalThreeAdicFreqVanishingBase

/- APAF Bioinformatics | RationalThreeAdicFreqVanishingBase.lean | Approved | 2026-12-20 -/
