/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.TwistedModQStreakBase
import CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore

/-!
# Twisted `ZMod (q₀ * 2^L)` Ballot Fourier Vanishing (`#614` Base 2B-ii)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) on the actual unweighted Collatz strict-ballot tree `C_L`:

- **`twistedQNu_nat_tendsto_zero`:** For every fixed odd `q₀ ≥ 3` coprime to `3`, unit-modulus
  twist `‖ζ‖ = 1`, and fixed `Δ : ℕ` with `¬ (q₀ ∣ Δ)`, `‖twistedQNu q₀ ζ 0 0 L Δ‖ → 0`.
- **`twistedQNu_int_tendsto_zero`:** Extends to every fixed `Δ : ℤ` with `¬ ((q₀ : ℤ) ∣ Δ)`
  via exact complex conjugation (`Δ ↦ -Δ`, `ζ ↦ conj ζ`).
-/

namespace CollatzAnalytic.TwistedModQBallotVanishingBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.TruncatedBallotSupermartingaleBase
open CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase
open CollatzAnalytic.TwoAdicTwoLogTheoremBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
open CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore
open CollatzAnalytic.TwistedModQBallotSupermartingaleBase
open CollatzAnalytic.TwistedModQStreakBase

/-! ## 1. Stripping `2^{v_Δ}` & Applying Two-Logarithm Bound on Each Quiet Streak -/

private lemma streakQ_b_top_le_F {L q₀ K_q K_Δ v_Δ Δ_odd Δ : ℕ}
    (hL4 : 4 ≤ L) (hq : 1 ≤ q₀) (hq_lt : q₀ < 2 ^ K_q)
    (hΔ_odd : Odd Δ_odd) (hΔ_lt : Δ_odd < 2 ^ K_Δ) (hΔ_fac : Δ = 2 ^ v_Δ * Δ_odd)
    {s : QStreakRec}
    (hs_bL : s.b_top ≤ L) (hs_mL : s.m_bot + 1 ≤ L)
    (hs_3K : 2 ^ (max K_Δ (K_q + 1)) < 3 ^ (1 + s.m_bot))
    (hs_nz : s.s_val ≠ 0) (hs_abs : 128 * |s.s_val| < ((q₀ * 2 ^ s.a_bot : ℕ) : ℤ))
    (hs_dvd : (2 : ℤ) ^ s.b_top ∣ ((3 : ℤ) ^ (1 + s.m_bot) * s.s_val - (Δ : ℤ))) :
    (s.b_top : ℝ) ≤
      ((C_2log : ℝ) * (Real.log ((L + 4 : ℕ) : ℝ)) ^ 2) *
        (((max K_Δ (K_q + 1) + v_Δ : ℕ) : ℝ) + (s.a_bot : ℝ)) := by
  set K_eff := max K_Δ (K_q + 1)
  set e := 1 + s.m_bot
  have hlogL : (1 : ℝ) ≤ Real.log ((L + 4 : ℕ) : ℝ) :=
    log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ L + 4)))
  have hC1 : (1 : ℝ) ≤ (C_2log : ℝ) := by unfold C_2log; norm_num
  have hF1 : (1 : ℝ) ≤ (C_2log : ℝ) * (Real.log ((L + 4 : ℕ) : ℝ)) ^ 2 := by nlinarith
  by_cases hle_v : s.b_top ≤ v_Δ
  · have h1 : (s.b_top : ℝ) ≤ (v_Δ : ℝ) := by exact_mod_cast hle_v
    have h2 : (v_Δ : ℝ) ≤ ((K_eff + v_Δ : ℕ) : ℝ) + (s.a_bot : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) K_eff, Nat.cast_nonneg (α := ℝ) s.a_bot]
    nlinarith
  push Not at hle_v
  have h2v_dvd_Δ : (2 : ℤ) ^ v_Δ ∣ (Δ : ℤ) := by rw [hΔ_fac, Nat.cast_mul, Nat.cast_pow]; exact dvd_mul_right _ _
  have h2v_dvd_s3 : (2 : ℤ) ^ v_Δ ∣ (3 : ℤ) ^ e * s.s_val := by
    have h := (pow_dvd_pow (2 : ℤ) hle_v.le).trans hs_dvd
    have := dvd_add h h2v_dvd_Δ; simpa using this
  have h2v_dvd_s : (2 : ℤ) ^ v_Δ ∣ s.s_val := by
    have hcop : Nat.Coprime (2 ^ v_Δ) (3 ^ e) :=
      Nat.Coprime.pow v_Δ e (by decide : Nat.Coprime 2 3)
    have hnat : 2 ^ v_Δ ∣ 3 ^ e * s.s_val.natAbs := by
      have h := Int.natCast_dvd.mp h2v_dvd_s3
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h
    exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_left hnat)
  rcases h2v_dvd_s with ⟨b', hb'⟩
  have hdvd_red : (2 : ℤ) ^ (s.b_top - v_Δ) ∣ ((3 : ℤ) ^ e * b' - (Δ_odd : ℤ)) := by
    have hΔz : (Δ : ℤ) = (2 : ℤ) ^ v_Δ * (Δ_odd : ℤ) := by exact_mod_cast hΔ_fac
    have heq : (3 : ℤ) ^ e * s.s_val - (Δ : ℤ) = (2 : ℤ) ^ v_Δ * ((3 : ℤ) ^ e * b' - (Δ_odd : ℤ)) := by
      rw [hb', hΔz]; ring
    have hpow : (2 : ℤ) ^ s.b_top = (2 : ℤ) ^ v_Δ * (2 : ℤ) ^ (s.b_top - v_Δ) := by
      rw [← pow_add, show v_Δ + (s.b_top - v_Δ) = s.b_top by omega]
    rw [hpow, heq] at hs_dvd
    exact (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ v_Δ ≠ 0)).mp hs_dvd
  have hb'_odd : Odd b' := by
    have h2d : (2 : ℤ) ∣ ((3 : ℤ) ^ e * b' - (Δ_odd : ℤ)) :=
      (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ s.b_top - v_Δ)).trans hdvd_red
    have hΔz : Odd (Δ_odd : ℤ) := by exact_mod_cast hΔ_odd
    have h3z : Odd ((3 : ℤ) ^ e) := Odd.pow (by decide : Odd (3 : ℤ))
    rcases h2d with ⟨w1, hw1⟩; rcases hΔz with ⟨u, hu⟩; rcases h3z with ⟨t, ht⟩
    by_contra hnot
    rcases Int.not_odd_iff_even.mp hnot with ⟨w, hw⟩
    have : 2 * w1 = 2 * ((2 * t + 1) * w - u) - 1 := by rw [ht, hw, hu] at hw1; linarith
    omega
  have hb'_nz : b' ≠ 0 := fun h0 => hs_nz (by rw [hb', h0, mul_zero])
  have hne : (3 : ℤ) ^ e * b' ≠ (Δ_odd : ℤ) := by
    intro heq
    have hnat : 3 ^ e * b'.natAbs = Δ_odd := by
      have := congrArg Int.natAbs heq
      simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
    have hb1 : 1 ≤ b'.natAbs := Int.natAbs_pos.mpr hb'_nz
    have hge : 3 ^ e ≤ Δ_odd := by rw [← hnat]; exact Nat.le_mul_of_pos_right _ hb1
    have hΔK : Δ_odd < 2 ^ K_eff := hΔ_lt.trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    omega
  set H := K_eff + s.a_bot
  have hH1 : 1 ≤ H := by
    have : 1 ≤ K_q + 1 := by omega
    have : 1 ≤ K_eff := this.trans (le_max_right _ _); omega
  have hb'_lt : b'.natAbs < 2 ^ H := by
    have hs_le : b'.natAbs ≤ s.s_val.natAbs := by
      rw [hb', Int.natAbs_mul, Int.natAbs_pow]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have h1 : s.s_val.natAbs < q₀ * 2 ^ s.a_bot := by
      have : (s.s_val.natAbs : ℤ) ≤ 128 * |s.s_val| := by
        rw [← Int.natCast_natAbs]; nlinarith [Nat.cast_nonneg (α := ℤ) s.s_val.natAbs]
      exact_mod_cast (this.trans_lt hs_abs)
    have h2 : q₀ * 2 ^ s.a_bot < 2 ^ K_q * 2 ^ s.a_bot := Nat.mul_lt_mul_of_pos_right hq_lt (by positivity)
    rw [← pow_add] at h2
    exact (hs_le.trans_lt (h1.trans h2)).trans_le (Nat.pow_le_pow_right (by decide) (by
      have : K_q ≤ K_eff := (Nat.le_succ K_q).trans (le_max_right _ _); omega))
  have hΔ_ltH : Δ_odd < 2 ^ H :=
    hΔ_lt.trans_le (Nat.pow_le_pow_right (by decide) ((le_max_left K_Δ (K_q + 1)).trans (Nat.le_add_right _ _)))
  have hval_ge : s.b_top - v_Δ ≤ padicValNat 2 ((3 : ℤ) ^ e * b' - (Δ_odd : ℤ)).natAbs := by
    have hd_nat : 2 ^ (s.b_top - v_Δ) ∣ ((3 : ℤ) ^ e * b' - (Δ_odd : ℤ)).natAbs :=
      Int.natCast_dvd_natCast.mp (by simpa [Int.dvd_natAbs] using hdvd_red)
    have hne_abs := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
    rw [Nat.padicValNat_def]
    have hfac := (Nat.factorization_le_iff_dvd (by positivity) hne_abs).mpr hd_nat 2
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self (by decide : Nat.Prime 2), mul_one] at hfac
    simpa [Nat.factorization_def _ (by decide : Nat.Prime 2)] using hfac
  have h2log := unconditional_two_adic_two_log_three_pow_mul_sub_bound (e := e) (H := H)
    hb'_odd hΔ_odd hH1 hb'_lt hΔ_ltH hne
  have he_le : e ≤ L + 4 := by dsimp only [e]; omega
  have hlog_mono : Real.log (max (e : ℝ) 4) ≤ Real.log ((L + 4 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity)
      (max_le (by exact_mod_cast he_le) (by exact_mod_cast (by omega : 4 ≤ L + 4)))
  have hsq_le : (Real.log (max (e : ℝ) 4)) ^ 2 ≤ (Real.log ((L + 4 : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith [le_max_right (e : ℝ) 4])) hlog_mono 2
  have hval_r : ((s.b_top - v_Δ : ℕ) : ℝ) ≤ (padicValNat 2 ((3 : ℤ) ^ e * b' - (Δ_odd : ℤ)).natAbs : ℝ) := by
    exact_mod_cast hval_ge
  have hred : ((s.b_top - v_Δ : ℕ) : ℝ) ≤
      ((C_2log : ℝ) * (Real.log ((L + 4 : ℕ) : ℝ)) ^ 2) * ((K_eff : ℝ) + (s.a_bot : ℝ)) := by
    calc ((s.b_top - v_Δ : ℕ) : ℝ)
        ≤ (padicValNat 2 ((3 : ℤ) ^ e * b' - (Δ_odd : ℤ)).natAbs : ℝ) := hval_r
      _ ≤ (C_2log : ℝ) * (H : ℝ) * (Real.log (max (e : ℝ) 4)) ^ 2 := h2log
      _ ≤ (C_2log : ℝ) * (H : ℝ) * (Real.log ((L + 4 : ℕ) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = ((C_2log : ℝ) * (Real.log ((L + 4 : ℕ) : ℝ)) ^ 2) * ((K_eff : ℝ) + (s.a_bot : ℝ)) := by
          dsimp only [H]; push_cast; ring
  have hsb_split : (s.b_top : ℝ) = ((s.b_top - v_Δ : ℕ) : ℝ) + (v_Δ : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hle_v.le).symm
  rw [hsb_split]
  have hvr : (v_Δ : ℝ) ≤ ((C_2log : ℝ) * (Real.log ((L + 4 : ℕ) : ℝ)) ^ 2) * (v_Δ : ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) hF1
  have hpush : ((K_eff + v_Δ : ℕ) : ℝ) = (K_eff : ℝ) + (v_Δ : ℝ) := Nat.cast_add _ _
  rw [hpush]; nlinarith only [hred, hvr]

private lemma telescope_Q_streaks {L q₀ K_q K_Δ v_Δ Δ_odd Δ : ℕ}
    (hL4 : 4 ≤ L) (hq : 1 ≤ q₀) (hq_lt : q₀ < 2 ^ K_q)
    (hΔ_odd : Odd Δ_odd) (hΔ_lt : Δ_odd < 2 ^ K_Δ) (hΔ_fac : Δ = 2 ^ v_Δ * Δ_odd)
    (l : List QStreakRec) (hval : IsValidQStreaks L q₀ (max K_Δ (K_q + 1)) Δ l) :
    let K_tot := max K_Δ (K_q + 1) + v_Δ
    let F : ℝ := (C_2log : ℝ) * (Real.log ((L + 4 : ℕ) : ℝ)) ^ 2
    (K_tot : ℝ) + (topOfQQ l : ℝ) ≤ (3 * F) ^ l.length * ((K_tot : ℝ) + (gapBelowQQ l : ℝ)) := by
  intro K_tot F
  have hF1 : (1 : ℝ) ≤ F := by
    have hlogL : (1 : ℝ) ≤ Real.log ((L + 4 : ℕ) : ℝ) :=
      log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ L + 4)))
    have hC1 : (1 : ℝ) ≤ (C_2log : ℝ) := by unfold C_2log; norm_num
    dsimp only [F]; nlinarith
  induction l with
  | nil => simp [topOfQQ, gapBelowQQ]
  | cons s rest ih =>
      have hval_r : IsValidQStreaks L q₀ (max K_Δ (K_q + 1)) Δ rest :=
        ⟨fun x hx => hval.1 x (List.mem_cons_of_mem s hx), (List.pairwise_cons.mp hval.2).2⟩
      have hih := ih hval_r
      have hs := hval.1 s (List.mem_cons_self ..)
      have hb_le : (s.b_top : ℝ) ≤ F * ((K_tot : ℝ) + (s.a_bot : ℝ)) :=
        streakQ_b_top_le_F hL4 hq hq_lt hΔ_odd hΔ_lt hΔ_fac
          hs.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2
      have ha_le : (s.a_bot : ℝ) ≤ (gapBelowQQ (s :: rest) : ℝ) + (topOfQQ rest : ℝ) := by
        exact_mod_cast a_bot_le_gap_add_topQQ hval
      have hg_le : (gapBelowQQ rest : ℝ) ≤ (gapBelowQQ (s :: rest) : ℝ) := by
        exact_mod_cast gapBelowQQ_tail_le hval
      have hpow_ge1 : (1 : ℝ) ≤ (3 * F) ^ rest.length := one_le_pow₀ (by linarith)
      have hih' : (K_tot : ℝ) + (topOfQQ rest : ℝ) ≤
          (3 * F) ^ rest.length * ((K_tot : ℝ) + (gapBelowQQ (s :: rest) : ℝ)) :=
        hih.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      change (K_tot : ℝ) + (s.b_top : ℝ) ≤
        (3 * F) ^ (rest.length + 1) * ((K_tot : ℝ) + (gapBelowQQ (s :: rest) : ℝ))
      rw [pow_succ']
      have hg_nn : (0 : ℝ) ≤ (gapBelowQQ (s :: rest) : ℝ) := Nat.cast_nonneg _
      have hK_nn : (0 : ℝ) ≤ (K_tot : ℝ) := Nat.cast_nonneg _
      calc (K_tot : ℝ) + (s.b_top : ℝ)
          ≤ (K_tot : ℝ) + F * ((K_tot : ℝ) + (gapBelowQQ (s :: rest) : ℝ) + (topOfQQ rest : ℝ)) := by nlinarith
        _ = (K_tot : ℝ) + F * (gapBelowQQ (s :: rest) : ℝ) + F * ((K_tot : ℝ) + (topOfQQ rest : ℝ)) := by ring
        _ ≤ (2 * F) * ((K_tot : ℝ) + (gapBelowQQ (s :: rest) : ℝ)) +
            F * ((3 * F) ^ rest.length * ((K_tot : ℝ) + (gapBelowQQ (s :: rest) : ℝ))) := by nlinarith
        _ ≤ (2 * F * (3 * F) ^ rest.length) * ((K_tot : ℝ) + (gapBelowQQ (s :: rest) : ℝ)) +
            (F * (3 * F) ^ rest.length) * ((K_tot : ℝ) + (gapBelowQQ (s :: rest) : ℝ)) := by
              have : 2 * F ≤ 2 * F * (3 * F) ^ rest.length := le_mul_of_one_le_right (by linarith) hpow_ge1
              nlinarith
        _ = 3 * F * (3 * F) ^ rest.length * ((K_tot : ℝ) + (gapBelowQQ (s :: rest) : ℝ)) := by ring

private lemma twistedQAdaptU2Stop_le_of_depth_bound (L q₀ t_stop Δ T_lo : ℕ) (M : ℝ)
    (htstop_L : t_stop ≤ L) (hT : T_lo + 16 ≤ t_stop)
    (hdep : ∀ t m : ℕ, T_lo ≤ t → t ≤ T_lo + 4 → 2 ^ t ≤ 3 ^ m → m ≤ t →
      twistedQAdaptU2Stop L q₀ t_stop t m Δ ≤ M) :
    ∀ (gap t m : ℕ), T_lo - t ≤ gap → t ≤ T_lo + 4 → 2 ^ t ≤ 3 ^ m → m ≤ t →
      twistedQAdaptU2Stop L q₀ t_stop t m Δ ≤ M := by
  intro gap
  induction gap with
  | zero => intro t m hg ht hle hmt; exact hdep t m (by omega) ht hle hmt
  | succ gap ih =>
      intro t m hg ht hle hmt
      by_cases hge : T_lo ≤ t
      · exact hdep t m hge ht hle hmt
      · unfold twistedQAdaptU2Stop
        simp only [show t + 16 ≤ t_stop by omega, htstop_L, and_self, ↓reduceDIte]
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
          exact_mod_cast ballotCount_pos_of_ge (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : t₁ < t₁ + 1)) hint.le).le
        set w0 : ℝ := ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
        set w1 : ℝ := (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
        set w2 : ℝ := (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) / (ballotCount t₁ m₁ (L - t₁) : ℝ)
        have hsum_one : w0 + 2 * w1 + w2 = 1 := by
          have hcr : (ballotCount t₁ m₁ (L - t₁) : ℝ) =
              ((if 2 ^ t₂ < 3 ^ m₁ then ballotCount t₂ m₁ (L - t₂) else 0 : ℕ) : ℝ) +
              2 * (ballotCount t₂ (m₁ + 1) (L - t₂) : ℝ) + (ballotCount t₂ (m₁ + 2) (L - t₂) : ℝ) := by
            exact_mod_cast hcnt_eq
          dsimp only [w0, w1, w2]; field_simp [ne_of_gt hcnt_pos]; linarith
        have h0_bd : w0 * twistedQAdaptU2Stop L q₀ t_stop t₂ m₁ Δ ≤ w0 * M := by
          dsimp only [w0]; split_ifs with ha
          · exact mul_le_mul_of_nonneg_left (ih t₂ m₁ (by omega) (by omega) ha.le (by omega)) (by positivity)
          · simp
        have hcos := Real.abs_cos_le_one (Real.pi * (nodeUQ (L - t₁) q₀ m₁ Δ : ℝ) / ((q₀ * 2 ^ (L - t₁) : ℕ) : ℝ))
        have hu1_nn := twistedQAdaptU2Stop_nonneg L q₀ t_stop t₂ (m₁ + 1) Δ
        have hm1 : (2 * w1 * |Real.cos (Real.pi * (nodeUQ (L - t₁) q₀ m₁ Δ : ℝ) / ((q₀ * 2 ^ (L - t₁) : ℕ) : ℝ))|) *
            twistedQAdaptU2Stop L q₀ t_stop t₂ (m₁ + 1) Δ ≤ 2 * w1 * M := by
          calc _ ≤ (2 * w1 * 1) * twistedQAdaptU2Stop L q₀ t_stop t₂ (m₁ + 1) Δ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (by positivity)) hu1_nn
            _ ≤ 2 * w1 * M := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hih1 (by positivity)
        calc _ ≤ w0 * M + 2 * w1 * M + w2 * M := by
                linarith [mul_le_mul_of_nonneg_left hih2 (by dsimp only [w2]; positivity : 0 ≤ w2)]
          _ = M := by linear_combination M * hsum_one

/-- **Theorem 2B-ii (`0` Axioms):** Unconditional vanishing for fixed `Δ : ℕ` with `¬ (q₀ ∣ Δ)`. -/
theorem twistedQNu_nat_tendsto_zero {q₀ : ℕ} (hq : 1 ≤ q₀) (h3 : ¬ (3 ∣ q₀))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {Δ : ℕ} (hΔ : ¬ (q₀ ∣ Δ)) :
    Filter.Tendsto (fun L : ℕ => ‖twistedQNu q₀ ζ 0 0 L (Δ : ZMod (q₀ * 2 ^ L))‖)
      Filter.atTop (nhds 0) := by
  have hΔ_ne0 : Δ ≠ 0 := fun h0 => hΔ (by rw [h0]; exact dvd_zero q₀)
  obtain ⟨v_Δ, Δ_odd, hΔ_odd, hΔ_fac⟩ := nat_factor_two_pow_odd hΔ_ne0
  let K_q : ℕ := q₀ + 1
  let K_Δ : ℕ := Δ_odd + 1
  let K_eff : ℕ := max K_Δ (K_q + 1)
  let K_tot : ℕ := K_eff + v_Δ
  have hq_lt : q₀ < 2 ^ K_q := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hΔ_lt : Δ_odd < 2 ^ K_Δ := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hlog_inv_pos : 0 < Real.log (1 / lamBal) :=
    Real.log_pos (one_lt_one_div lamBal_pos lamBal_lt_one)
  have hquot_top : Filter.Tendsto
      (fun L : ℕ =>
        Real.log (((L - K_eff - 4 : ℕ) : ℝ) / ((K_tot : ℝ) + 37)) /
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ))) - 2)
      Filter.atTop Filter.atTop := by
    have hlow : ∀ᶠ L : ℕ in Filter.atTop,
        (1 / 16 : ℝ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) - 2 ≤
          Real.log (((L - K_eff - 4 : ℕ) : ℝ) / ((K_tot : ℝ) + 37)) /
            (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ))) - 2 := by
      have hll_ev : ∀ᶠ L : ℕ in Filter.atTop,
          Real.log (6 * (C_2log : ℝ)) ≤ 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ)) :=
        ((tendsto_log_log_atTop.comp (Filter.tendsto_add_atTop_nat 4)).eventually_ge_atTop
          (Real.log (6 * (C_2log : ℝ)) / 2)).mono fun L hL => by
            dsimp only [Function.comp_apply] at hL; linarith
      have hll_pos := tendsto_log_log_atTop.eventually_gt_atTop 0
      have hsqrt_top := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      filter_upwards [Filter.eventually_ge_atTop (2 * K_eff + 100), hll_ev, hll_pos,
        hsqrt_top.eventually_ge_atTop (2 * ((K_tot : ℝ) + 37))] with L hL hll hllp hsq
      have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hnum_ge : Real.sqrt (L : ℝ) ≤ ((L - K_eff - 4 : ℕ) : ℝ) / ((K_tot : ℝ) + 37) := by
        rw [le_div_iff₀ (by positivity)]
        have hhalf : (L : ℝ) / 2 ≤ ((L - K_eff - 4 : ℕ) : ℝ) := by
          have : (L : ℝ) ≤ 2 * ((L - K_eff - 4 : ℕ) : ℝ) := by exact_mod_cast (show L ≤ 2 * (L - K_eff - 4) by omega)
          linarith
        have hsq2 : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hLp.le
        have hmul_le : Real.sqrt (L : ℝ) * ((K_tot : ℝ) + 37) ≤ Real.sqrt (L : ℝ) * (Real.sqrt (L : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (by
            have hsq' : 2 * ((K_tot : ℝ) + 37) ≤ Real.sqrt (L : ℝ) := hsq
            linarith) (Real.sqrt_nonneg _)
        calc Real.sqrt (L : ℝ) * ((K_tot : ℝ) + 37)
            ≤ Real.sqrt (L : ℝ) * (Real.sqrt (L : ℝ) / 2) := hmul_le
          _ = (L : ℝ) / 2 := by rw [← mul_div_assoc, hsq2]
          _ ≤ ((L - K_eff - 4 : ℕ) : ℝ) := hhalf
      have hlog_num := Real.log_le_log (Real.sqrt_pos.mpr hLp) hnum_ge
      rw [Real.log_sqrt hLp.le] at hlog_num
      have hden_le : Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ)) ≤
          8 * Real.log (Real.log (L : ℝ)) := by
        have hsq_ge : (L + 4 : ℕ) ≤ L ^ 2 := by nlinarith
        have hlogL_ge : (4 : ℝ) ≤ Real.log (L : ℝ) := by
          have h64_le : (64 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 64 ≤ L by omega)
          have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 64) h64_le
          have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
            rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
          linarith [Real.log_two_gt_d9]
        have h1 : Real.log ((L + 4 : ℕ) : ℝ) ≤ 2 * Real.log (L : ℝ) := by
          calc Real.log ((L + 4 : ℕ) : ℝ) ≤ Real.log ((L ^ 2 : ℕ) : ℝ) :=
                Real.log_le_log (by positivity) (by exact_mod_cast hsq_ge)
            _ = 2 * Real.log (L : ℝ) := by push_cast; rw [Real.log_pow]; norm_num
        have h2 := Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < L + 4))) h1
        rw [Real.log_mul (by norm_num) (by linarith)] at h2
        have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ Real.log (L : ℝ))
        linarith
      have hden_pos : 0 < Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ)) := by
        have hL_le4 : (L : ℝ) ≤ ((L + 4 : ℕ) : ℝ) := by exact_mod_cast (show L ≤ L + 4 by omega)
        have hl4 := Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < L)))
          (Real.log_le_log hLp hL_le4)
        linarith [Real.log_pos (by unfold C_2log; norm_num : (1 : ℝ) < 6 * (C_2log : ℝ))]
      have hdiv := div_le_div₀ (by linarith [Real.log_pos (by exact_mod_cast (by omega : 1 < L) : (1 : ℝ) < (L : ℝ))])
        hlog_num hden_pos hden_le
      simpa [show (Real.log (L : ℝ) / 2) / (8 * Real.log (Real.log (L : ℝ))) =
        (1 / 16 : ℝ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) by ring] using hdiv
    exact Filter.tendsto_atTop_mono' Filter.atTop hlow
      (Filter.tendsto_atTop_add_const_right _ (-2) (tendsto_log_div_log_log_atTop.const_mul_atTop (by norm_num)))
  have hbound_zero : Filter.Tendsto
      (fun L : ℕ => Real.exp (-(Real.log (1 / lamBal)) *
        (Real.log (((L - K_eff - 4 : ℕ) : ℝ) / ((K_tot : ℝ) + 37)) /
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ))) - 2)))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (hquot_top.const_mul_atTop_of_neg (neg_lt_zero.mpr hlog_inv_pos))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound_zero
  filter_upwards [Filter.eventually_ge_atTop (K_eff + 42)] with L hL
  have hnu_bd := norm_twistedQNu_le_twistedQAdaptU2Stop (L := L) (q₀ := q₀) (t_stop := L - 14)
    hq h3 hζ (by omega) 0 0 Δ (by decide)
  rw [Nat.sub_zero] at hnu_bd
  have hdep : ∀ t m : ℕ, K_eff ≤ t → t ≤ K_eff + 4 → 2 ^ t ≤ 3 ^ m → m ≤ t →
      twistedQAdaptU2Stop L q₀ (L - 14) t m Δ ≤
        Real.exp (-(Real.log (1 / lamBal)) *
          (Real.log (((L - K_eff - 4 : ℕ) : ℝ) / ((K_tot : ℝ) + 37)) /
            (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ))) - 2)) := by
    intro t m hKt ht_hi hle hmt
    have hu := twistedQAdaptU2Stop_le_lamBal_pow_minLoudQ L q₀ (L - 14) Δ hq (by omega) t m hle
    obtain ⟨streaks, hval, htop, hlen, hcov⟩ :=
      exists_quietQ_streak_decomp_with_top_bound L q₀ (L - 14) K_eff Δ hq h3 hΔ (by omega) t m hKt hle hmt
    have htel := telescope_Q_streaks (by omega : 4 ≤ L) hq hq_lt hΔ_odd hΔ_lt hΔ_fac streaks hval
    set M := minLoudQ L q₀ (L - 14) Δ t m
    set F : ℝ := (C_2log : ℝ) * (Real.log ((L + 4 : ℕ) : ℝ)) ^ 2
    have hF1 : (1 : ℝ) ≤ F := by
      have hl : (1 : ℝ) ≤ Real.log ((L + 4 : ℕ) : ℝ) :=
        log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ L + 4)))
      have hC1 : (1 : ℝ) ≤ (C_2log : ℝ) := by unfold C_2log; norm_num
      dsimp only [F]; nlinarith
    have htop_le : topOfQQ streaks ≤ L - t := by
      cases streaks with
      | nil => simp [topOfQQ]
      | cons s rs => exact htop s (List.mem_cons_self ..)
    have hsp_le : spanSumQ streaks ≤ topOfQQ streaks := spanSumQ_le_topOfQQ hval
    have htop_eq : topOfQQ streaks = gapBelowQQ streaks + spanSumQ streaks := topOfQQ_eq_gap_add_span hval
    have hgap_le : gapBelowQQ streaks ≤ 8 * M + 37 := by omega
    have hlen_pow : (3 * F) ^ streaks.length ≤ (3 * F) ^ (M + 1) :=
      pow_le_pow_right₀ (by linarith) hlen
    have hLt_le : ((L - t : ℕ) : ℝ) ≤ ((K_tot : ℝ) + 37) * (6 * F) ^ (M + 2) := by
      have hsum_bd : ((L - t : ℕ) : ℝ) ≤ (8 * (M : ℝ) + 37) + (topOfQQ streaks : ℝ) := by
        exact_mod_cast (show L - t ≤ (8 * M + 37) + topOfQQ streaks by omega)
      have hK_bd : (K_tot : ℝ) + (gapBelowQQ streaks : ℝ) ≤ (K_tot : ℝ) + 37 + 8 * (M : ℝ) := by
        have : (gapBelowQQ streaks : ℝ) ≤ 8 * (M : ℝ) + 37 := by exact_mod_cast hgap_le
        linarith
      have h1 : (K_tot : ℝ) + (topOfQQ streaks : ℝ) ≤ (3 * F) ^ (M + 1) * ((K_tot : ℝ) + 37 + 8 * (M : ℝ)) :=
        htel.trans (mul_le_mul hlen_pow hK_bd (by positivity) (by positivity))
      have h2 : (8 * (M : ℝ) + 37) ≤ (3 * F) ^ (M + 1) * ((K_tot : ℝ) + 37 + 8 * (M : ℝ)) := by
        have hp1 : (1 : ℝ) ≤ (3 * F) ^ (M + 1) := one_le_pow₀ (by linarith)
        nlinarith [Nat.cast_nonneg (α := ℝ) K_tot]
      have h3 : (K_tot : ℝ) + 37 + 8 * (M : ℝ) ≤ ((K_tot : ℝ) + 37) * (2 : ℝ) ^ (M + 1) := by
        have hM_le : (M : ℝ) + 1 ≤ (2 : ℝ) ^ (M + 1) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := M + 1)).le
        nlinarith [Nat.cast_nonneg (α := ℝ) K_tot]
      have h4 : 2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1) ≤ (6 * F) ^ (M + 2) := by
        rw [mul_assoc, ← mul_pow, show (3 * F) * 2 = 6 * F by ring, pow_succ' (6 * F) (M + 1)]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc ((L - t : ℕ) : ℝ)
          ≤ (8 * (M : ℝ) + 37) + ((K_tot : ℝ) + (topOfQQ streaks : ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) K_tot]
        _ ≤ 2 * (3 * F) ^ (M + 1) * ((K_tot : ℝ) + 37 + 8 * (M : ℝ)) := by linarith
        _ ≤ 2 * (3 * F) ^ (M + 1) * (((K_tot : ℝ) + 37) * (2 : ℝ) ^ (M + 1)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = ((K_tot : ℝ) + 37) * (2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1)) := by ring
        _ ≤ ((K_tot : ℝ) + 37) * (6 * F) ^ (M + 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hLsub : ((L - K_eff - 4 : ℕ) : ℝ) ≤ ((L - t : ℕ) : ℝ) := by exact_mod_cast (by omega : L - K_eff - 4 ≤ L - t)
    have hdiv : ((L - K_eff - 4 : ℕ) : ℝ) / ((K_tot : ℝ) + 37) ≤ (6 * F) ^ (M + 2) :=
      (div_le_iff₀ (by positivity)).mpr (hLsub.trans (by linarith))
    have hlog := Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < L - K_eff - 4)) (by positivity)) hdiv
    rw [Real.log_pow] at hlog
    have hlog6F : Real.log (6 * F) =
        Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ)) := by
      have h4_le : (4 : ℝ) ≤ ((L + 4 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ L + 4 by omega)
      have hl_pos : 0 < Real.log ((L + 4 : ℕ) : ℝ) := by
        have := log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4_le)
        linarith
      rw [show 6 * F = (6 * (C_2log : ℝ)) * (Real.log ((L + 4 : ℕ) : ℝ)) ^ 2 by dsimp only [F]; ring,
          Real.log_mul (by unfold C_2log; norm_num) (pow_pos hl_pos 2).ne', Real.log_pow]
      push_cast; ring
    have hden_pos : 0 < Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ)) := by
      rw [← hlog6F]; exact Real.log_pos (by nlinarith)
    have hM_ge : Real.log (((L - K_eff - 4 : ℕ) : ℝ) / ((K_tot : ℝ) + 37)) /
        (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ))) - 2 ≤ (M : ℝ) := by
      have hlog' : Real.log (((L - K_eff - 4 : ℕ) : ℝ) / ((K_tot : ℝ) + 37)) ≤
          ((M : ℝ) + 2) * (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ))) := by
        rw [hlog6F] at hlog; exact_mod_cast hlog
      linarith [(div_le_iff₀ hden_pos).mpr hlog']
    have hlam_eq : lamBal ^ M = Real.exp (-(Real.log (1 / lamBal)) * (M : ℝ)) := by
      rw [show Real.log (1 / lamBal) = -Real.log lamBal by rw [one_div, Real.log_inv],
          neg_neg, Real.exp_mul, Real.exp_log lamBal_pos, Real.rpow_natCast]
    exact hu.trans (by rw [hlam_eq]; exact Real.exp_le_exp.mpr (by nlinarith only [hlog_inv_pos, hM_ge]))
  exact hnu_bd.trans (twistedQAdaptU2Stop_le_of_depth_bound L q₀ (L - 14) Δ K_eff _
    (by omega) (by omega) hdep K_eff 0 0 le_rfl (by omega) (by decide) (by omega))

private lemma twistedQNu_neg_eq {L q₀ : ℕ} (hq : 1 ≤ q₀) {ζ : ℂ} (Δ : ZMod (q₀ * 2 ^ L)) :
    ‖twistedQNu q₀ ζ 0 0 L (-Δ)‖ = ‖twistedQNu q₀ (starRingEnd ℂ ζ) 0 0 L Δ‖ := by
  unfold twistedQNu twistedQSum
  rw [norm_div, norm_div]
  refine congrArg (· / ‖((ballotCount 0 0 L : ℝ) : ℂ)‖) ?_
  have hconj : ∑ w ∈ ballotFinset 0 0 L,
      ζ ^ finOnes L w * addCharQ L q₀ (-(3 : ZMod (q₀ * 2 ^ L))⁻¹ ^ (0 + finOnes L w) *
        ((finWordC L w : ℕ) : ZMod (q₀ * 2 ^ L)) * (-Δ)) =
      starRingEnd ℂ (∑ w ∈ ballotFinset 0 0 L,
        (starRingEnd ℂ ζ) ^ finOnes L w * addCharQ L q₀ (-(3 : ZMod (q₀ * 2 ^ L))⁻¹ ^ (0 + finOnes L w) *
          ((finWordC L w : ℕ) : ZMod (q₀ * 2 ^ L)) * Δ)) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, map_pow, Complex.conj_conj]
    refine congrArg (ζ ^ finOnes L w * ·) ?_
    set x := -(3 : ZMod (q₀ * 2 ^ L))⁻¹ ^ (0 + finOnes L w) *
      ((finWordC L w : ℕ) : ZMod (q₀ * 2 ^ L)) * Δ
    rw [show -(3 : ZMod (q₀ * 2 ^ L))⁻¹ ^ (0 + finOnes L w) *
        ((finWordC L w : ℕ) : ZMod (q₀ * 2 ^ L)) * (-Δ) = -x by dsimp only [x]; ring]
    have : NeZero (q₀ * 2 ^ L) := ⟨by positivity⟩
    have h1 := addCharQ_intCast hq (n := L) (-(x.val : ℤ))
    have hcast : ((-(x.val : ℤ) : ℤ) : ZMod (q₀ * 2 ^ L)) = -x := by
      rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcast] at h1
    rw [h1]; unfold addCharQ
    dsimp only [CollatzAnalytic.AdelicTwoThreeBallotDualityBase.eReal]
    rw [← Complex.exp_conj]; congr 1
    simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
  rw [hconj, Complex.norm_conj]

/-- **Theorem 2B (`0` Axioms):** Unconditional twisted `ZMod (q₀ * 2^L)` ballot Fourier vanishing
for every odd `q₀ ≥ 1` coprime to `3`, unit-modulus twist `‖ζ‖ = 1`, and fixed `Δ : ℤ` with
`¬ ((q₀ : ℤ) ∣ Δ)`. -/
theorem twistedQNu_int_tendsto_zero {q₀ : ℕ} (hq : 1 ≤ q₀) (h3 : ¬ (3 ∣ q₀))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {Δ : ℤ} (hΔ : ¬ ((q₀ : ℤ) ∣ Δ)) :
    Filter.Tendsto (fun L : ℕ => ‖twistedQNu q₀ ζ 0 0 L (Δ : ZMod (q₀ * 2 ^ L))‖)
      Filter.atTop (nhds 0) := by
  have hna : ¬ (q₀ ∣ Δ.natAbs) := fun hd =>
    hΔ (Int.natCast_dvd.mpr hd)
  by_cases hnn : 0 ≤ Δ
  · have heq : Δ = (Δ.natAbs : ℤ) := (Int.natAbs_of_nonneg hnn).symm
    rw [heq]; simpa only [Int.cast_natCast] using twistedQNu_nat_tendsto_zero hq h3 hζ hna
  · have heq : Δ = -(Δ.natAbs : ℤ) := by omega
    rw [heq]
    have hvan := twistedQNu_nat_tendsto_zero hq h3 (by rw [Complex.norm_conj]; exact hζ) hna
    refine hvan.congr fun L => ?_
    rw [Int.cast_neg, Int.cast_natCast, twistedQNu_neg_eq hq]

end

end CollatzAnalytic.TwistedModQBallotVanishingBase

/- APAF Bioinformatics | TwistedModQBallotVanishingBase.lean | Approved | 2026-12-20 -/
