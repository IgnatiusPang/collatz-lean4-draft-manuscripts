/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.LocalizedDefectFoundations
import CollatzAnalytic.TwoLogPadeBeukersSharp

/-!
# Campaign 15 Track 15A-1: Arbitrary Polynomial-Width Localised Christoffel Defects (`W = O(S^{1/14})`)

Combines `LocalizedDefectFoundations` (`fixed_weight_wordC_injective_and_window_bound`,
`noncoprime_localized_christoffel_defect_exclusion`, and `localizedDefect_Y_and_YTilde2_ne_zero`)
with `κ = 13` Beukers-Rhin (`TwoLogPadeBeukersSharp`) and the 4-corner Bezout-Padé pinch to prove
`localized_christoffel_defect_effective_finiteness` across all widths `W ≤ c₁₃ * S^{1/14}` (and
explicitly beyond `S₀(W)` for every fixed `W ≥ 1`).
-/

namespace CollatzAnalytic.LocalizedChristoffelDefectFiniteness

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ChristoffelClosedFormModD
open CollatzAnalytic.AdjacentSwapChristoffelReduction
open CollatzAnalytic.SturmianSwapTwoThreeValuationSieve
open CollatzAnalytic.RunTranspositionChristoffelReduction
open CollatzAnalytic.AdjacentSwapEffectiveFiniteness

/-! ## 1. Scale-`L` Valuation & `κ = 13` Bezout Helpers -/

private lemma locDefect_eight_c30_lt : 8 * (30 * 10 ^ 55) < 2 ^ 192 := by
  have h10 : 10 ^ 54 ≤ 2 ^ 180 := by
    calc 10 ^ 54 = (10 ^ 3) ^ 18 := by norm_num
      _ ≤ (2 ^ 10) ^ 18 := Nat.pow_le_pow_left (by decide : 10 ^ 3 ≤ 2 ^ 10) 18
      _ = 2 ^ 180 := by norm_num
  have h240 : 2400 < 2 ^ 12 := by decide
  calc 8 * (30 * 10 ^ 55) = 2400 * 10 ^ 54 := by ring
    _ ≤ 2400 * 2 ^ 180 := Nat.mul_le_mul_left _ h10
    _ < 2 ^ 12 * 2 ^ 180 := Nat.mul_lt_mul_of_pos_right h240 (Nat.pow_pos (by decide))
    _ = 2 ^ 192 := by norm_num

private lemma locDefect_scale_le_L (A S W m : ℕ)
    (hA : 2 ≤ A) (hAS : A < S) (hlt : 3 ^ A < 2 ^ S)
    (h2m : (2 : ℝ) ^ m * ((2 ^ S - 3 ^ A : ℕ) : ℝ) ≤ (8 * (3 : ℝ) ^ W) * (2 : ℝ) ^ S) :
    m ≤ 14 * Nat.log 2 S + 211 + 2 * W := by
  have hp := pow2_le_pade_scale A S m (8 * (3 : ℝ) ^ W) (by positivity) hA hAS hlt h2m
  set C30 : ℕ := 30 * 10 ^ 55
  have hC30_eq : (30 * 10 ^ 55 : ℝ) = (C30 : ℝ) := by dsimp [C30]; norm_num
  rw [hC30_eq] at hp
  have hR : (2 : ℝ) ^ m ≤ ((8 * C30 : ℕ) : ℝ) * (3 : ℝ) ^ W * (S : ℝ) ^ 14 := by push_cast; linarith [hp]
  have hN1 : 2 ^ m ≤ (8 * C30) * 3 ^ W * S ^ 14 := by exact_mod_cast hR
  have h3W_4 : 3 ^ W ≤ 2 ^ (2 * W) :=
    (Nat.pow_le_pow_left (by decide : 3 ≤ 4) W).trans_eq
      (by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm])
  have hnat : 2 ^ m ≤ (8 * C30) * 2 ^ (2 * W) * S ^ 14 :=
    hN1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3W_4))
  have h14 : S ^ 14 < 2 ^ (14 * Nat.log 2 S + 14) := by
    calc S ^ 14 < (2 ^ (Nat.log 2 S + 1)) ^ 14 :=
          Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) S) (by decide)
      _ = 2 ^ (14 * Nat.log 2 S + 14) := by rw [← pow_mul]; congr 1; ring
  have h240 : 8 * C30 < 2 ^ 192 := locDefect_eight_c30_lt
  have htot : 2 ^ m < 2 ^ (14 * Nat.log 2 S + 211 + 2 * W) := by
    have h2W_pos : 0 < 2 ^ (2 * W) := Nat.pow_pos (by decide)
    have hS14_pos : 0 < S ^ 14 := Nat.pow_pos (by omega)
    calc 2 ^ m ≤ (8 * C30) * 2 ^ (2 * W) * S ^ 14 := hnat
      _ < 2 ^ 192 * 2 ^ (2 * W) * 2 ^ (14 * Nat.log 2 S + 14) :=
          lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h240 h2W_pos) hS14_pos)
            (Nat.mul_lt_mul_of_pos_left h14 (Nat.mul_pos (Nat.pow_pos (by decide)) h2W_pos))
      _ = 2 ^ (14 * Nat.log 2 S + 206 + 2 * W) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (14 * Nat.log 2 S + 211 + 2 * W) := Nat.pow_le_pow_right (by decide) (by omega)
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp htot)

private lemma locDefect_bezout_kappa13_contradiction (C₁₃ : ℝ) (h13 : HasTwoLogMeasure 13 C₁₃)
    (A S r_st A_st : ℕ) (sign : ℤ)
    (_hAS : A < S) (hlt : 3 ^ A < 2 ^ S) (hsub : 2 ^ S < 2 * 3 ^ A)
    (hr1 : 1 ≤ r_st) (hAr_le : A_st ≤ r_st) (hsign : sign = 1 ∨ sign = -1)
    (hbez : (r_st : ℤ) * (A : ℤ) = (A_st : ℤ) * (S : ℤ) + sign)
    (hS_big : C₁₃ * ((r_st + 2 : ℕ) : ℝ) ^ 14 < (S : ℝ)) :
    False := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hC_pos : 0 < C₁₃ := h13.2.1
  have hgap_pos : 0 < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 :=
    CollatzAnalytic.linear_form_pos A S hlt
  have hgap_lt : (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 < 1 := by
    have h2 : (2 : ℝ) ^ S / (3 : ℝ) ^ A < 2 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ A)]; exact_mod_cast hsub
    have hexp : Real.exp ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) = (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    have hlog2 := Real.log_lt_log (div_pos (by positivity) (by positivity)) h2
    rw [← hexp, Real.log_exp] at hlog2
    exact hlog2.trans (by linarith [Real.log_two_lt_d9])
  have hbezR : (r_st : ℝ) * (A : ℝ) = (A_st : ℝ) * (S : ℝ) + (sign : ℝ) := by exact_mod_cast hbez
  have hS_lin : (S : ℝ) * ((r_st : ℝ) * Real.log 2 - (A_st : ℝ) * Real.log 3) =
      (r_st : ℝ) * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) + (sign : ℝ) * Real.log 3 := by
    calc (S : ℝ) * ((r_st : ℝ) * Real.log 2 - (A_st : ℝ) * Real.log 3)
        = (r_st : ℝ) * (S : ℝ) * Real.log 2 - ((A_st : ℝ) * (S : ℝ)) * Real.log 3 := by ring
      _ = (r_st : ℝ) * (S : ℝ) * Real.log 2 - ((r_st : ℝ) * (A : ℝ) - (sign : ℝ)) * Real.log 3 := by
          rw [show (A_st : ℝ) * (S : ℝ) = (r_st : ℝ) * (A : ℝ) - (sign : ℝ) by linarith]
      _ = (r_st : ℝ) * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) + (sign : ℝ) * Real.log 3 := by ring
  have hS_abs : (S : ℝ) * |(r_st : ℝ) * Real.log 2 - (A_st : ℝ) * Real.log 3| < (r_st : ℝ) + 2 := by
    have htri := abs_add_le ((r_st : ℝ) * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3))
      ((sign : ℝ) * Real.log 3)
    have hsign_abs : |(sign : ℝ)| = 1 := by rcases hsign with rfl | rfl <;> simp
    have h1 : |(r_st : ℝ) * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3)| < (r_st : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hgap_pos]
      have : (0 : ℝ) < (r_st : ℝ) := by exact_mod_cast hr1
      nlinarith
    have h3e : (3 : ℝ) < Real.exp 2 := by
      have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      calc (3 : ℝ) < 2 ^ 2 := by norm_num
        _ < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ h2e (by positivity) (by decide)
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hl3_2 : Real.log 3 < 2 := (Real.log_lt_log (by norm_num) h3e).trans_eq (Real.log_exp 2)
    have h2 : |(sign : ℝ) * Real.log 3| < 2 := by
      rw [abs_mul, hsign_abs, one_mul, abs_of_pos (Real.log_pos (by norm_num))]; exact hl3_2
    have hLHS : (S : ℝ) * |(r_st : ℝ) * Real.log 2 - (A_st : ℝ) * Real.log 3| =
        |(r_st : ℝ) * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) + (sign : ℝ) * Real.log 3| := by
      rw [← hS_lin, abs_mul, abs_of_pos hS_pos]
    linarith
  have hpade : 1 ≤ |(r_st : ℝ) * Real.log 2 - (A_st : ℝ) * Real.log 3| * (C₁₃ * (r_st : ℝ) ^ 13) := by
    have hm := h13.2.2 r_st A_st hr1 hAr_le
    rwa [show (r_st : ℝ) ^ (13 : ℝ) = (r_st : ℝ) ^ (13 : ℕ) by norm_cast] at hm
  have hr2_le : (r_st : ℝ) ^ 13 * ((r_st : ℝ) + 2) ≤ ((r_st + 2 : ℕ) : ℝ) ^ 14 := by
    have h2 : (r_st : ℝ) ^ 13 ≤ ((r_st : ℝ) + 2) ^ 13 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 13
    calc (r_st : ℝ) ^ 13 * ((r_st : ℝ) + 2) ≤ ((r_st : ℝ) + 2) ^ 13 * ((r_st : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ((r_st + 2 : ℕ) : ℝ) ^ 14 := by push_cast; ring
  have hpos_coef : 0 < C₁₃ * (r_st : ℝ) ^ 13 := by
    have : (0 : ℝ) < (r_st : ℝ) := by exact_mod_cast hr1
    positivity
  have hS_lt_R : (S : ℝ) < C₁₃ * ((r_st + 2 : ℕ) : ℝ) ^ 14 := by
    calc (S : ℝ) = (S : ℝ) * 1 := (mul_one _).symm
      _ ≤ (S : ℝ) * (|(r_st : ℝ) * Real.log 2 - (A_st : ℝ) * Real.log 3| * (C₁₃ * (r_st : ℝ) ^ 13)) :=
          mul_le_mul_of_nonneg_left hpade hS_pos.le
      _ = ((S : ℝ) * |(r_st : ℝ) * Real.log 2 - (A_st : ℝ) * Real.log 3|) * (C₁₃ * (r_st : ℝ) ^ 13) := by ring
      _ < ((r_st : ℝ) + 2) * (C₁₃ * (r_st : ℝ) ^ 13) := mul_lt_mul_of_pos_right hS_abs hpos_coef
      _ = C₁₃ * ((r_st : ℝ) ^ 13 * ((r_st : ℝ) + 2)) := by ring
      _ ≤ C₁₃ * ((r_st + 2 : ℕ) : ℝ) ^ 14 := mul_le_mul_of_nonneg_left hr2_le hC_pos.le
  linarith

private lemma locDefect_bezout_pair_kappa13 (C₁₃ : ℝ) (h13 : HasTwoLogMeasure 13 C₁₃)
    (A S r A_r B : ℕ) (hAS : A < S) (hlt : 3 ^ A < 2 ^ S) (hsub : 2 ^ S < 2 * 3 ^ A)
    (hr_pos : 1 ≤ r) (hr : r < S) (hAr_le : A_r ≤ A) (hSAr : S * A_r = r * A + 1)
    (hsmall : r ≤ B ∨ S - r ≤ B)
    (hS_big : C₁₃ * ((B + 2 : ℕ) : ℝ) ^ 14 < (S : ℝ)) : False := by
  rcases hsmall with hrB | hSrB
  · have hAr_le_r : A_r ≤ r := by
      have hmul : A_r * S ≤ r * S := by
        calc A_r * S = S * A_r := mul_comm A_r S
          _ = r * A + 1 := hSAr
          _ ≤ r * (S - 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left r (by omega)) 1
          _ = r * S - r + 1 := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          _ ≤ r * S := by have : r ≤ r * S := Nat.le_mul_of_pos_right r (by omega); omega
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    have hbezZ : (r : ℤ) * (A : ℤ) = (A_r : ℤ) * (S : ℤ) + (-1 : ℤ) := by
      have hZ : (S : ℤ) * (A_r : ℤ) = (r : ℤ) * (A : ℤ) + 1 := by exact_mod_cast hSAr
      linarith
    have hpow : ((r + 2 : ℕ) : ℝ) ^ 14 ≤ ((B + 2 : ℕ) : ℝ) ^ 14 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : r + 2 ≤ B + 2)) 14
    exact locDefect_bezout_kappa13_contradiction C₁₃ h13 A S r A_r (-1) hAS hlt hsub hr_pos
      hAr_le_r (Or.inr rfl) hbezZ (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow h13.2.1.le) hS_big)
  · set r'' := S - r
    set A'' := A - A_r
    have hbezZ : (r'' : ℤ) * (A : ℤ) = (A'' : ℤ) * (S : ℤ) + 1 := by
      have h1Z : (S : ℤ) * (A_r : ℤ) = (r : ℤ) * (A : ℤ) + 1 := by exact_mod_cast hSAr
      dsimp only [r'', A'']; rw [Int.ofNat_sub hr.le, Int.ofNat_sub hAr_le]; linarith
    have hA''_le : A'' ≤ r'' := by
      have hbez_nat : r'' * A = A'' * S + 1 := by exact_mod_cast hbezZ
      exact Nat.le_of_mul_le_mul_right
        ((by omega : A'' * S ≤ r'' * A).trans (Nat.mul_le_mul_left r'' hAS.le)) (by omega)
    have hpow : ((r'' + 2 : ℕ) : ℝ) ^ 14 ≤ ((B + 2 : ℕ) : ℝ) ^ 14 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : r'' + 2 ≤ B + 2)) 14
    exact locDefect_bezout_kappa13_contradiction C₁₃ h13 A S r'' A'' 1 hAS hlt hsub (by omega)
      hA''_le (Or.inl rfl) hbezZ (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow h13.2.1.le) hS_big)

/-! ## 2. Coprime Localised Defects (`W ≤ c₁₃ * S^{1/14}` & Explicit `S₀(W)`) -/

private lemma locDefect_core_contradiction (C₁₃ : ℝ) (h13 : HasTwoLogMeasure 13 C₁₃)
    (A S c W : ℕ) (hA : 2 ≤ A) (hAS : A < S) (hc : c ≤ S - 2)
    (hcop : Nat.Coprime A S) (hlt : 3 ^ A < 2 ^ S) (hsub : 2 ^ S < 2 * 3 ^ A)
    (hWS : W ≤ S)
    (hS_k13 : C₁₃ * ((28 * Nat.log 2 S + 424 + 4 * W : ℕ) : ℝ) ^ 14 < (S : ℝ))
    (hS_lin : 3 * (14 * Nat.log 2 S + 211 + 2 * W) + 3 < S)
    (w : ℕ → Bool)
    (htail : ∀ k < S - W, w (k + W) = decide (isMechOne A S c ((k + W) % S)))
    (honesW : onesTotal W w = onesTotal W (fun k => decide (isMechOne A S c (k % S))))
    (hneW : ∃ k < W, w k ≠ decide (isMechOne A S c (k % S)))
    (hdvd : (2 ^ S - 3 ^ A) ∣ wordC S w) :
    False := by
  let wc : ℕ → Bool := fun k => decide (isMechOne A S c (k % S))
  have hS_le_2A : S ≤ 2 * A := by
    have h34 : 3 ^ A < 4 ^ A := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2S : 2 ^ S < 2 ^ (2 * A + 1) := by
      calc 2 ^ S < 2 * 3 ^ A := hsub
        _ < 2 * 4 ^ A := by omega
        _ = 2 ^ (2 * A + 1) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm 2 A, pow_succ']
    have hltS : S < 2 * A + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2S
    omega
  obtain ⟨r, hr, hrm, hSAr, hr_pos, _, hAr_le, _, hpow_fn⟩ :=
    stern_brocot_parent_bezout_and_power_bound A S (by omega) hAS hcop
  obtain ⟨⟨jStar, hjStar, hjStar_mod, _⟩, _⟩ :=
    christoffelC_general_shift_add_monomial A S c (by omega) hAS hc hcop
  set A_r := (r * A + 1) / S
  set L := 14 * Nat.log 2 S + 211 + 2 * W
  have h2L_eq : 2 * L + 2 = 28 * Nat.log 2 S + 424 + 4 * W := by dsimp [L]; omega
  by_cases hr_small : r ≤ 2 * L ∨ S - r ≤ 2 * L
  · exact locDefect_bezout_pair_kappa13 C₁₃ h13 A S r A_r (2 * L) hAS hlt hsub hr_pos hr hAr_le
      hSAr hr_small (by rw [h2L_eq]; exact hS_k13)
  · push Not at hr_small
    have hr4 : 4 ≤ r := by dsimp [L] at hr_small; omega
    have hSr4 : 4 ≤ S - r := by dsimp [L] at hr_small; omega
    set b := onesTotal W wc
    have hb_pos : 1 ≤ b := by
      by_contra hb0
      have h0_wc : ∀ k < W, wc k = false := fun k hk => by
        by_contra htr
        have : 0 < b := Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hk, Bool.eq_true_of_not_eq_false htr⟩⟩; omega
      have h0_w : ∀ k < W, w k = false := fun k hk => by
        by_contra htr
        have : 0 < onesTotal W w := Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hk, Bool.eq_true_of_not_eq_false htr⟩⟩; omega
      rcases hneW with ⟨k, hk, hne⟩
      exact hne ((h0_w k hk).trans (h0_wc k hk).symm)
    have hones_wc : onesTotal S wc = A := by
      have hcongr : ∀ k < S, wc k = decide (S ≤ (k * A + (S - 1 - c)) % S + A) := fun k hk => by
        simp only [wc, Nat.mod_eq_of_lt hk, decide_eq_decide]
        exact isMechOne_iff_mod (by omega) hAS.le (by omega) hk
      rw [onesTotal_congr hcongr, onesTotal_mod_eq_div A S (by omega) hAS S (S - 1 - c) (by omega),
        Nat.mul_add_div (by omega : 0 < S), Nat.div_eq_of_lt (by omega : S - 1 - c < S), add_zero]
    have hsplit : W + (S - W) = S := Nat.add_sub_cancel' hWS
    have ho_wc_split := onesTotal_append W (S - W) wc
    rw [hsplit, hones_wc] at ho_wc_split
    have hb_le_A : b ≤ A := by dsimp [b]; omega
    have hb_le_W : b ≤ W := (Finset.card_filter_le _ _).trans_eq (Finset.card_range W)
    have htail_cnt : onesTotal (S - W) (fun k => wc (k + W)) = A - b := by dsimp [b]; omega
    have hc_w := wordC_append W (S - W) w
    have hc_wc := wordC_append W (S - W) wc
    rw [hsplit, onesTotal_congr htail, htail_cnt, wordC_congr htail] at hc_w
    rw [hsplit, htail_cnt, wordC_isMechOne_eq_christoffelC A S c (by omega) hAS.le (by omega)] at hc_wc
    set Δ : ℤ := (wordC W w : ℤ) - (wordC W wc : ℤ)
    obtain ⟨_, hΔ_lt3W⟩ := (fixed_weight_wordC_injective_and_window_bound).2 W w wc honesW hneW
    have hdiffZ : (wordC S w : ℤ) - (christoffelC A S c : ℤ) = (3 : ℤ) ^ (A - b) * Δ := by
      have h1 : (wordC S w : ℤ) = (3 : ℤ) ^ (A - b) * (wordC W w : ℤ) +
          (2 : ℤ) ^ W * (wordC (S - W) (fun k => wc (k + W)) : ℤ) := by exact_mod_cast hc_w
      have h2 : (christoffelC A S c : ℤ) = (3 : ℤ) ^ (A - b) * (wordC W wc : ℤ) +
          (2 : ℤ) ^ W * (wordC (S - W) (fun k => wc (k + W)) : ℤ) := by exact_mod_cast hc_wc
      dsimp [Δ]; linarith
    set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ A
    have hgen := (one_swap_and_adjacent_swap_christoffel_three_term_iff A S c r jStar hA hAS hc hcop hlt
      hr hrm hjStar hjStar_mod).1 w
    have hD_split : (2 : ℤ) ^ S = D + (3 : ℤ) ^ A := by dsimp [D]; ring
    have h2S_r : (2 : ℤ) ^ (S - r) * (2 : ℤ) ^ r = (2 : ℤ) ^ S := by rw [← pow_add, Nat.sub_add_cancel hr.le]
    have h3Ab : (3 : ℤ) ^ (A - b) * (3 : ℤ) ^ (A + b - 1 - jStar) =
        (3 : ℤ) ^ (A - 1 - jStar) * (3 : ℤ) ^ A := by rw [← pow_add, ← pow_add]; congr 1; omega
    have hcongY : (2 : ℤ) ^ (S - r) *
        ((3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ (r + mechPos A S c jStar) +
          ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * ((wordC S w : ℤ) - (christoffelC A S c : ℤ))) ≡
        (3 : ℤ) ^ (A - b) * localizedDefectY A S c r A_r jStar b Δ [ZMOD D] := by
      dsimp only [localizedDefectY]; rw [hdiffZ, Int.modEq_iff_dvd]
      refine ⟨(3 : ℤ) ^ (A - b) * Δ - (3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar, ?_⟩
      calc (3 : ℤ) ^ (A - b) * ((3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar +
              ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * Δ) -
            (2 : ℤ) ^ (S - r) * ((3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ (r + mechPos A S c jStar) +
              ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * ((3 : ℤ) ^ (A - b) * Δ))
          = ((3 : ℤ) ^ (A - b) * (3 : ℤ) ^ (A + b - 1 - jStar)) * (2 : ℤ) ^ mechPos A S c jStar -
              (3 : ℤ) ^ (A - b) * (3 : ℤ) ^ A * Δ -
              (3 : ℤ) ^ (A - 1 - jStar) * ((2 : ℤ) ^ (S - r) * (2 : ℤ) ^ r) * (2 : ℤ) ^ mechPos A S c jStar +
              (3 : ℤ) ^ (A - b) * ((2 : ℤ) ^ (S - r) * (2 : ℤ) ^ r) * Δ := by rw [pow_add]; ring
        _ = (3 : ℤ) ^ (A - 1 - jStar) * (3 : ℤ) ^ A * (2 : ℤ) ^ mechPos A S c jStar -
              (3 : ℤ) ^ (A - b) * (3 : ℤ) ^ A * Δ -
              (3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ S * (2 : ℤ) ^ mechPos A S c jStar +
              (3 : ℤ) ^ (A - b) * (2 : ℤ) ^ S * Δ := by rw [h2S_r, h3Ab]
        _ = D * ((3 : ℤ) ^ (A - b) * Δ - (3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar) := by
            rw [hD_split]; ring
    have hD_cast : ((2 ^ S - 3 ^ A : ℕ) : ℤ) = D := by dsimp [D]; zify [hlt.le]
    have hcop3_D : IsCoprime ((3 : ℤ) ^ (A - b)) D := by
      have hc_n := (coprime_diff_smooth (by omega) (by omega) hlt (A - b) 0).symm
      rw [pow_zero, mul_one] at hc_n
      simpa [hD_cast] using (hc_n.isCoprime : IsCoprime ((3 ^ (A - b) : ℕ) : ℤ) ((2 ^ S - 3 ^ A : ℕ) : ℤ))
    have hdvd_Y : D ∣ localizedDefectY A S c r A_r jStar b Δ :=
      hcop3_D.symm.dvd_of_dvd_mul_left ((Int.ModEq.dvd_iff hcongY).mp (dvd_mul_of_dvd_right (hgen.mp hdvd) _))
    obtain ⟨hneY, hneY2⟩ := localizedDefect_Y_and_YTilde2_ne_zero A S c r A_r jStar b Δ hA hS_le_2A hSAr hr4 hSr4
    set m2 := min (mechPos A S c jStar) (S - r)
    have hm2_le_S : m2 ≤ S := le_trans (min_le_right _ _) (Nat.sub_le S r)
    have heq2 := localizedDefect_ytilde2_eq A S c r A_r jStar b hr.le Δ
    have hdvd_Y2 : D ∣ localizedDefectYTilde2 A S c r A_r jStar b Δ :=
      (smooth_strip_two_sub_three_dvd_iff A S m2 hlt _ _ Δ heq2).mp hdvd_Y
    obtain ⟨h2Sr_Ar, _⟩ := hpow_fn hlt
    have ht1_W : (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar ≤
        (3 : ℤ) ^ W * (4 * (2 : ℤ) ^ S) := by
      rw [show A + b - 1 - jStar = (b - 1) + (A - jStar) by omega, pow_add, mul_assoc]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega : b - 1 ≤ W))
        (run_mechTerm_lt_four_pow2 A S c jStar hA hAS hc hlt hjStar).le (by positivity) (by positivity)
    have hdiff_2S : |(2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A| < 2 * (2 : ℤ) ^ S := by
      have h1 : (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r < 2 * (2 : ℤ) ^ S := by
        have : ((2 ^ (S - r) * 3 ^ A_r : ℕ) : ℤ) < ((2 ^ (S + 1) : ℕ) : ℤ) := Int.ofNat_lt.mpr h2Sr_Ar
        simpa [pow_succ'] using this
      have h2 : (3 : ℤ) ^ A < (2 : ℤ) ^ S := by exact_mod_cast hlt
      rw [abs_lt]; constructor <;> linarith [show (0 : ℤ) < (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r by positivity,
        show (0 : ℤ) < (3 : ℤ) ^ A by positivity]
    have hY_abs : |localizedDefectY A S c r A_r jStar b Δ| < 6 * (3 : ℤ) ^ W * (2 : ℤ) ^ S := by
      set t1 : ℤ := (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar
      have ht1_nn : (0 : ℤ) ≤ t1 := by dsimp [t1]; positivity
      have htri := abs_add_le t1 (((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * Δ)
      rw [abs_of_nonneg ht1_nn, abs_mul] at htri
      have hmul_del : |(2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A| * |Δ| <
          (2 * (2 : ℤ) ^ S) * (3 : ℤ) ^ W :=
        mul_lt_mul'' hdiff_2S hΔ_lt3W (abs_nonneg _) (abs_nonneg _)
      dsimp only [localizedDefectY]; dsimp only [t1] at htri ht1_W; linarith
    have hY2_abs : |localizedDefectYTilde2 A S c r A_r jStar b Δ| < 8 * (3 : ℤ) ^ W * (2 : ℤ) ^ (S - m2) := by
      have hD_lt : |D| < (2 : ℤ) ^ S := by
        have h1 : (0 : ℤ) < (3 : ℤ) ^ A := by positivity
        have h2 : (3 : ℤ) ^ A < (2 : ℤ) ^ S := by exact_mod_cast hlt
        dsimp [D]; rw [abs_of_pos (by linarith)]; linarith
      have htri2 := abs_sub (localizedDefectY A S c r A_r jStar b Δ) (Δ * D)
      dsimp only at heq2
      rw [heq2, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ m2), abs_mul] at htri2
      have hdelD := mul_lt_mul'' hΔ_lt3W hD_lt (abs_nonneg _) (abs_nonneg _)
      have h2S_eq : (2 : ℤ) ^ m2 * (8 * (3 : ℤ) ^ W * (2 : ℤ) ^ (S - m2)) =
          8 * (3 : ℤ) ^ W * (2 : ℤ) ^ S := by
        calc (2 : ℤ) ^ m2 * (8 * (3 : ℤ) ^ W * (2 : ℤ) ^ (S - m2))
            = 8 * (3 : ℤ) ^ W * ((2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - m2)) := by ring
          _ = 8 * (3 : ℤ) ^ W * (2 : ℤ) ^ S := by rw [← pow_add, Nat.add_sub_cancel' hm2_le_S]
      have hlt_mul : (2 : ℤ) ^ m2 * |localizedDefectYTilde2 A S c r A_r jStar b Δ| <
          (2 : ℤ) ^ m2 * (8 * (3 : ℤ) ^ W * (2 : ℤ) ^ (S - m2)) := by
        have : (0 : ℤ) < (3 : ℤ) ^ W * (2 : ℤ) ^ S := by positivity
        linarith
      exact lt_of_mul_lt_mul_left hlt_mul (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ m2)
    set m3 := min (A - jStar) A_r
    have hm3_le_L : m3 ≤ L := by
      have h3m_dvd : (3 : ℤ) ^ m3 ∣ localizedDefectY A S c r A_r jStar b Δ := by
        dsimp only [localizedDefectY]
        exact dvd_add
          (dvd_mul_of_dvd_left (pow_dvd_pow 3 (le_trans (min_le_left _ _) (by omega))) _)
          (dvd_mul_of_dvd_left (dvd_sub
            (dvd_mul_of_dvd_right (pow_dvd_pow 3 (min_le_right _ _)) _)
            (pow_dvd_pow 3 (le_trans (min_le_right _ _) hAr_le))) _)
      have hcop3 := coprime_diff_smooth (by omega) (by omega) hlt m3 0
      rw [pow_zero, mul_one] at hcop3
      have hle_abs := Nat.le_of_dvd (Int.natAbs_pos.mpr hneY)
        (hcop3.symm.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h3m_dvd) (Int.natCast_dvd.mp (by rwa [hD_cast])))
      have hleZ : (3 : ℤ) ^ m3 * D ≤ |localizedDefectY A S c r A_r jStar b Δ| := by
        have hR : ((3 ^ m3 * (2 ^ S - 3 ^ A) : ℕ) : ℤ) ≤ ((localizedDefectY A S c r A_r jStar b Δ).natAbs : ℤ) := by
          exact_mod_cast hle_abs
        rw [Int.natCast_natAbs] at hR; simpa [hD_cast] using hR
      have h2m3_R : (2 : ℝ) ^ m3 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) ≤ (8 * (3 : ℝ) ^ W) * (2 : ℝ) ^ S := by
        have h23 : (2 : ℤ) ^ m3 ≤ (3 : ℤ) ^ m3 := pow_le_pow_left₀ (by norm_num) (by norm_num) m3
        have h32Z : (3 : ℤ) ^ A < (2 : ℤ) ^ S := by exact_mod_cast hlt
        have hD_posZ : (0 : ℤ) < D := by dsimp [D]; linarith
        have h68 : 6 * (3 : ℤ) ^ W * (2 : ℤ) ^ S ≤ 8 * (3 : ℤ) ^ W * (2 : ℤ) ^ S := by
          have hw2 : (0 : ℤ) ≤ (3 : ℤ) ^ W * (2 : ℤ) ^ S := by positivity
          calc 6 * (3 : ℤ) ^ W * (2 : ℤ) ^ S = 6 * ((3 : ℤ) ^ W * (2 : ℤ) ^ S) := by ring
            _ ≤ 8 * ((3 : ℤ) ^ W * (2 : ℤ) ^ S) := by linarith
            _ = 8 * (3 : ℤ) ^ W * (2 : ℤ) ^ S := by ring
        have hDR : ((2 ^ S - 3 ^ A : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast hD_cast
        rw [hDR]
        exact_mod_cast (mul_le_mul_of_nonneg_right h23 hD_posZ.le).trans (hleZ.trans (hY_abs.le.trans h68))
      exact locDefect_scale_le_L A S W m3 hA hAS hlt h2m3_R
    have hm2_le_L : m2 ≤ L := by
      have hle_D := Int.le_abs_of_dvd hneY2 hdvd_Y2
      have h2m2_D : (2 : ℤ) ^ m2 * D ≤ 8 * (3 : ℤ) ^ W * (2 : ℤ) ^ S := by
        have hmul := mul_le_mul_of_nonneg_left (le_trans hle_D hY2_abs.le) (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ m2)
        have hpow : (2 : ℤ) ^ m2 * (8 * (3 : ℤ) ^ W * (2 : ℤ) ^ (S - m2)) = 8 * (3 : ℤ) ^ W * (2 : ℤ) ^ S := by
          calc (2 : ℤ) ^ m2 * (8 * (3 : ℤ) ^ W * (2 : ℤ) ^ (S - m2))
              = 8 * (3 : ℤ) ^ W * ((2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - m2)) := by ring
            _ = 8 * (3 : ℤ) ^ W * (2 : ℤ) ^ S := by rw [← pow_add, Nat.add_sub_cancel' hm2_le_S]
        linarith
      have hDR : ((2 ^ S - 3 ^ A : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast hD_cast
      exact locDefect_scale_le_L A S W m2 hA hAS hlt (by rw [hDR]; exact_mod_cast h2m2_D)
    have hAr_gt_L : L < A_r := by
      by_contra hAr_L
      have hmul : r * A < 2 * L * A := by
        calc r * A < S * A_r := by omega
          _ ≤ (2 * A) * L := Nat.mul_le_mul hS_le_2A (Nat.not_lt.mp hAr_L)
          _ = 2 * L * A := by ring
      have hr_lt : r < 2 * L := Nat.lt_of_mul_lt_mul_right hmul
      omega
    dsimp only [m3] at hm3_le_L
    dsimp only [m2] at hm2_le_L
    have hAj_L : A - jStar ≤ L := by
      rcases min_cases (A - jStar) A_r with ⟨heq_m, _⟩ | ⟨heq_m, _⟩ <;> omega
    have hsj_L : mechPos A S c jStar ≤ L := by
      rcases min_cases (mechPos A S c jStar) (S - r) with ⟨heq_m, _⟩ | ⟨heq_m, _⟩ <;> omega
    have hdm : A * mechPos A S c jStar + (jStar * S + c) % A = jStar * S + c := Nat.div_add_mod _ _
    rw [hjStar_mod] at hdm
    have hjs_ub : jStar * S ≤ A * (L + 1) := by
      have := Nat.mul_le_mul_left A hsj_L; rw [mul_add, mul_one]; omega
    have hj_mul : (A - L) * S ≤ jStar * S := Nat.mul_le_mul_right S (by omega)
    have hAS_sub : A * S - L * S = (A - L) * S := (Nat.sub_mul A L S).symm
    have hLS : L * S ≤ 2 * L * A := by
      calc L * S ≤ L * (2 * A) := Nat.mul_le_mul_left L hS_le_2A
        _ = 2 * L * A := by ring
    have hAS_fin : S * A ≤ (3 * L + 1) * A := by
      calc S * A = A * S := mul_comm S A
        _ ≤ 2 * L * A + A * (L + 1) := by omega
        _ = (3 * L + 1) * A := by ring
    have := Nat.le_of_mul_le_mul_right hAS_fin (by omega)
    omega

private lemma locDefect_asymptotic_bounds (M_c u : ℝ) (S W L2 : ℕ)
    (hMc1 : 1 < M_c) (hu1 : 1 ≤ u) (hu_big : 16000 * M_c ≤ u)
    (hu_pow : (u * u) ^ (14 : ℕ) = (S : ℝ))
    (hlog_u : (Nat.log 2 S : ℝ) ≤ 56 * u)
    (hW : 16 * M_c * (W : ℝ) ≤ u * u)
    (hL2 : L2 = 28 * Nat.log 2 S + 424 + 4 * W) :
    M_c * (L2 : ℝ) ^ (14 : ℕ) < (S : ℝ) ∧
      W ≤ S ∧ 3 * (14 * Nat.log 2 S + 211 + 2 * W) + 3 < S := by
  have hMc_pos : 0 < M_c := by linarith
  have hu_pos : 0 < u := by linarith
  have h1 : 28 * (Nat.log 2 S : ℝ) + 424 ≤ 2000 * u := by linarith [hlog_u, hu1]
  have h2 : 8 * M_c * (2000 * u) ≤ u * u := by
    have hm := mul_le_mul_of_nonneg_right hu_big hu_pos.le
    linarith
  have h3 : 8 * M_c * (4 * (W : ℝ)) ≤ 2 * (u * u) := by linarith [hW]
  have hL2_cast : (L2 : ℝ) = 28 * (Nat.log 2 S : ℝ) + 424 + 4 * (W : ℝ) := by subst hL2; push_cast; ring
  have h8 : 8 * M_c * (L2 : ℝ) ≤ 3 * (u * u) := by
    have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * M_c)
    rw [hL2_cast]; linarith
  have h2M : 2 * M_c * (L2 : ℝ) ≤ u * u := by
    have : 0 ≤ u * u := by positivity
    linarith
  have hL2_pos : (1 : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ L2)
  have hpow14 : (2 * M_c) ^ (14 : ℕ) * (L2 : ℝ) ^ (14 : ℕ) ≤ (S : ℝ) := by
    calc (2 * M_c) ^ (14 : ℕ) * (L2 : ℝ) ^ (14 : ℕ)
        = (2 * M_c * (L2 : ℝ)) ^ (14 : ℕ) := (mul_pow _ _ 14).symm
      _ ≤ (u * u) ^ (14 : ℕ) := pow_le_pow_left₀ (by positivity) h2M 14
      _ = (S : ℝ) := hu_pow
  have hMc_pow : M_c < (2 * M_c) ^ (14 : ℕ) := by
    have hM14 : M_c ^ (1 : ℕ) ≤ M_c ^ (14 : ℕ) := pow_le_pow_right₀ hMc1.le (by decide)
    rw [pow_one] at hM14
    have h2_14 : M_c ^ (14 : ℕ) < (2 * M_c) ^ (14 : ℕ) :=
      pow_lt_pow_left₀ (by linarith) hMc_pos.le (by decide)
    linarith
  have hS_gt : M_c * (L2 : ℝ) ^ (14 : ℕ) < (S : ℝ) :=
    (mul_lt_mul_of_pos_right hMc_pow (by positivity)).trans_le hpow14
  have huu_le_S : u * u ≤ (S : ℝ) := by
    have huu1 : 1 ≤ u * u := by nlinarith
    have hp := pow_le_pow_right₀ huu1 (by decide : 1 ≤ 14)
    rwa [pow_one, hu_pow] at hp
  have h2L2_lt : 2 * (L2 : ℝ) < (S : ℝ) := by
    have hlt2 : 2 * (L2 : ℝ) < 2 * M_c * (L2 : ℝ) := by nlinarith
    exact (hlt2.trans_le h2M).trans_le huu_le_S
  have hWS : W ≤ S := by
    have hWR : (W : ℝ) < (S : ℝ) := by
      have : (W : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast (by omega : W ≤ L2)
      linarith
    exact le_of_lt (by exact_mod_cast hWR)
  have hlin : 3 * (14 * Nat.log 2 S + 211 + 2 * W) + 3 < S := by
    have hle_2L2 : 3 * (14 * Nat.log 2 S + 211 + 2 * W) + 3 ≤ 2 * L2 := by omega
    have hR : ((3 * (14 * Nat.log 2 S + 211 + 2 * W) + 3 : ℕ) : ℝ) < (S : ℝ) := by
      calc ((3 * (14 * Nat.log 2 S + 211 + 2 * W) + 3 : ℕ) : ℝ)
          ≤ ((2 * L2 : ℕ) : ℝ) := by exact_mod_cast hle_2L2
        _ = 2 * (L2 : ℝ) := by push_cast; ring
        _ < (S : ℝ) := h2L2_lt
    exact_mod_cast hR
  exact ⟨hS_gt, hWS, hlin⟩

/-- **Principal Declaration 3 (`localized_christoffel_defect_effective_finiteness`):**
1. **Universal Non-Vanishing (`4 ≤ r ∧ 4 ≤ S - r`):** `localizedDefectY ≠ 0` and
   `localizedDefectYTilde2 ≠ 0` for *every* integer `Δ` (even when `6 ∣ Δ` or `Δ < 0`).
2. **Polynomial-Width `κ = 13` Exclusion (`W ≤ c₁₃ * S^{1/14}`):** There exist `c₁₃ > 0` and `S₁₃ : ℕ`
   such that for all `S ≥ S₁₃`, every coprime mechanical triple `(A, S, c)` (`2^S < 2 * 3^A`), and
   every window width `W` with `(W : ℝ) ≤ c₁₃ * (S : ℝ) ^ (1 / 14 : ℝ)`, no non-trivial equal-weight
   window-`W` perturbation `w` of `wc` satisfies `(2^S - 3^A) ∣ wordC S w`.
3. **Fixed-`W` Effective Finiteness (`∀ W ≥ 1, ∃ S₀`):** Immediate universal corollary for every fixed `W ≥ 1`. -/
theorem localized_christoffel_defect_effective_finiteness :
    (∀ (A S c r A_r jStar b : ℕ) (Δ : ℤ),
      2 ≤ A → S ≤ 2 * A → S * A_r = r * A + 1 → 4 ≤ r → 4 ≤ S - r →
      localizedDefectY A S c r A_r jStar b Δ ≠ 0 ∧
        localizedDefectYTilde2 A S c r A_r jStar b Δ ≠ 0) ∧
    (∃ (c₁₃ : ℝ) (S₁₃ : ℕ), 0 < c₁₃ ∧
      ∀ (A S c W : ℕ) (w : ℕ → Bool),
        S₁₃ ≤ S → 2 ≤ A → A < S → c ≤ S - 2 → Nat.Coprime A S →
        3 ^ A < 2 ^ S → 2 ^ S < 2 * 3 ^ A →
        (W : ℝ) ≤ c₁₃ * (S : ℝ) ^ (1 / 14 : ℝ) →
        (∀ k < S - W, w (k + W) = decide (isMechOne A S c ((k + W) % S))) →
        onesTotal W w = onesTotal W (fun k => decide (isMechOne A S c (k % S))) →
        (∃ k < W, w k ≠ decide (isMechOne A S c (k % S))) →
        ¬ ((2 ^ S - 3 ^ A) ∣ wordC S w)) ∧
    (∀ W : ℕ, 1 ≤ W → ∃ S₀ : ℕ,
      ∀ (A S c : ℕ) (w : ℕ → Bool),
        S₀ ≤ S → 2 ≤ A → A < S → c ≤ S - 2 → Nat.Coprime A S →
        3 ^ A < 2 ^ S → 2 ^ S < 2 * 3 ^ A →
        (∀ k < S - W, w (k + W) = decide (isMechOne A S c ((k + W) % S))) →
        onesTotal W w = onesTotal W (fun k => decide (isMechOne A S c (k % S))) →
        (∃ k < W, w k ≠ decide (isMechOne A S c (k % S))) →
        ¬ ((2 ^ S - 3 ^ A) ∣ wordC S w)) := by
  have hpoly : ∃ (c₁₃ : ℝ) (S₁₃ : ℕ), 0 < c₁₃ ∧
      ∀ (A S c W : ℕ) (w : ℕ → Bool),
        S₁₃ ≤ S → 2 ≤ A → A < S → c ≤ S - 2 → Nat.Coprime A S →
        3 ^ A < 2 ^ S → 2 ^ S < 2 * 3 ^ A →
        (W : ℝ) ≤ c₁₃ * (S : ℝ) ^ (1 / 14 : ℝ) →
        (∀ k < S - W, w (k + W) = decide (isMechOne A S c ((k + W) % S))) →
        onesTotal W w = onesTotal W (fun k => decide (isMechOne A S c (k % S))) →
        (∃ k < W, w k ≠ decide (isMechOne A S c (k % S))) →
        ¬ ((2 ^ S - 3 ^ A) ∣ wordC S w) := by
    rcases CollatzAnalytic.linear_form_two_log_kappa13_unconditional with ⟨C₁₃, h13⟩
    have hC_pos : 0 < C₁₃ := h13.2.1
    obtain ⟨M_nat, hM_ge⟩ := exists_nat_ge (C₁₃ + 2)
    set M_c : ℝ := (M_nat : ℝ)
    have hMc_gtC : C₁₃ < M_c := by dsimp [M_c]; linarith
    have hMc1 : 1 < M_c := by dsimp [M_c]; linarith
    have hMc_pos : 0 < M_c := by linarith
    obtain ⟨S₁₃_0, hS13_ge⟩ := exists_nat_ge ((16000 * M_c) ^ (28 : ℕ))
    refine ⟨1 / (16 * M_c), max S₁₃_0 4, by positivity, ?_⟩
    intro A S c W w hS13 hA hAS hc hcop hlt hsub hW_cap htail honesW hneW hdvd
    have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
    have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
    have hu_big : 16000 * M_c ≤ (S : ℝ) ^ (1 / 28 : ℝ) := by
      have hS_ge_R : (16000 * M_c) ^ (28 : ℕ) ≤ (S : ℝ) :=
        le_trans hS13_ge (by exact_mod_cast le_trans (le_max_left _ _) hS13)
      have hrp := Real.rpow_le_rpow (by positivity) hS_ge_R (by norm_num : (0 : ℝ) ≤ 1 / 28)
      rw [← Real.rpow_natCast (16000 * M_c) 28, ← Real.rpow_mul (by positivity)] at hrp
      norm_num at hrp; exact hrp
    clear hS13_ge
    generalize hu_def : (S : ℝ) ^ (1 / 28 : ℝ) = u at hu_big
    have hu1 : 1 ≤ u := by rw [← hu_def]; exact Real.one_le_rpow hS_ge1 (by norm_num)
    have hu_pos : 0 < u := by linarith
    have hu_sq : u * u = (S : ℝ) ^ (1 / 14 : ℝ) := by
      rw [← hu_def, ← Real.rpow_add hS_posR]; norm_num
    have hu_pow : (u * u) ^ (14 : ℕ) = (S : ℝ) := by
      rw [hu_sq, ← Real.rpow_natCast _ 14, ← Real.rpow_mul hS_posR.le]; norm_num
    have hlog_u : (Nat.log 2 S : ℝ) ≤ 56 * u := by
      have h2k : (2 : ℝ) ^ Nat.log 2 S ≤ (S : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hl1 := Real.log_le_log (by positivity) h2k; rw [Real.log_pow] at hl1
      have hl_u : Real.log (S : ℝ) ≤ 28 * u := by
        have h := Real.log_le_sub_one_of_pos hu_pos
        rw [← hu_def, Real.log_rpow hS_posR, hu_def] at h; linarith
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hW_u : 16 * M_c * (W : ℝ) ≤ u * u := by
      have hm := mul_le_mul_of_nonneg_left hW_cap (by positivity : (0 : ℝ) ≤ 16 * M_c)
      rw [← mul_assoc, mul_one_div_cancel (by positivity : (16 * M_c : ℝ) ≠ 0), one_mul, ← hu_sq] at hm
      exact hm
    obtain ⟨hM_gt, hWS, hS_lin⟩ :=
      locDefect_asymptotic_bounds M_c u S W (28 * Nat.log 2 S + 424 + 4 * W)
        hMc1 hu1 hu_big hu_pow hlog_u hW_u rfl
    have hS_k13 : C₁₃ * ((28 * Nat.log 2 S + 424 + 4 * W : ℕ) : ℝ) ^ 14 < (S : ℝ) :=
      (mul_lt_mul_of_pos_right hMc_gtC (by positivity)).trans hM_gt
    exact locDefect_core_contradiction C₁₃ h13 A S c W hA hAS hc hcop hlt hsub hWS
      hS_k13 hS_lin w htail honesW hneW hdvd
  refine ⟨fun A S c r A_r jStar b Δ hA hS2A hSAr hr4 hSr4 =>
    localizedDefect_Y_and_YTilde2_ne_zero A S c r A_r jStar b Δ hA hS2A hSAr hr4 hSr4, hpoly, ?_⟩
  intro W _hW
  obtain ⟨c₁₃, S₁₃, hc13_pos, hmain⟩ := hpoly
  obtain ⟨S_W, hSW_ge⟩ := exists_nat_ge (((W : ℝ) / c₁₃) ^ (14 : ℕ) + 1)
  refine ⟨max S₁₃ S_W, fun A S c w hS0 hA hAS hc hcop hlt hsub htail honesW hneW => ?_⟩
  have hSW : ((W : ℝ) / c₁₃) ^ (14 : ℕ) ≤ (S : ℝ) := by
    have h1 : ((W : ℝ) / c₁₃) ^ (14 : ℕ) + 1 ≤ (S : ℝ) :=
      le_trans hSW_ge (by exact_mod_cast le_trans (le_max_right _ _) hS0)
    linarith
  have hW_cap : (W : ℝ) ≤ c₁₃ * (S : ℝ) ^ (1 / 14 : ℝ) := by
    have hrp := Real.rpow_le_rpow (by positivity) hSW (by norm_num : (0 : ℝ) ≤ 1 / 14)
    rw [← Real.rpow_natCast ((W : ℝ) / c₁₃) 14, ← Real.rpow_mul (by positivity)] at hrp
    norm_num at hrp
    rwa [div_le_iff₀ hc13_pos, mul_comm] at hrp
  exact hmain A S c W w (le_trans (le_max_left _ _) hS0) hA hAS hc hcop hlt hsub hW_cap htail honesW hneW

end CollatzAnalytic.LocalizedChristoffelDefectFiniteness

/- APAF Bioinformatics | LocalizedChristoffelDefectFiniteness.lean | Approved | 2026-12-07 -/
