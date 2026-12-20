/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.TwoAdicLaurentZeroGridBase
import CollatzAnalytic.TwoAdicLaurentDetValuationBase
import CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
import CollatzAnalytic.ThreeAdicLteAndMultDepBase
import CollatzAnalytic.ThreeAdicLaurentDetValuationBase

/-!
# Unconditional `3`-Adic Bugeaud-Laurent Height-Ratio Theorem (`#607` Base 2C, `0` Axioms)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`) the exact
`3`-adic Bugeaud-Laurent height-ratio two-logarithm theorem with `C_BL3 = 345,600`:
- **Theorem 2 (`unconditional_bugeaud_laurent_three_adic_ratio_bound`):**
  `v_3(|2^e * b - a|) ≤ C_BL3 * H * (log (max (e / H) 4))^2`.
- **Corollary 2B (`unconditional_bugeaud_laurent_three_adic_run_pair_cap`):**
  `v_3(|2^(r + u) * q - (2^r - 1)|) ≤ C_BL3 * H * (log (max ((r + u) / H) 4))^2`.
-/

namespace CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase

noncomputable section

open scoped BigOperators Classical
open Polynomial Matrix
open CollatzAnalytic.PadicTwoLogUnconditional
open CollatzAnalytic.TwoAdicLaurentZeroGridBase
open CollatzAnalytic.TwoAdicLaurentDetValuationBase
open CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
open CollatzAnalytic.ThreeAdicLteAndMultDepBase
open CollatzAnalytic.ThreeAdicLaurentDetValuationBase

/-- Explicit unconditional `3`-adic Bugeaud-Laurent constant `12 * 200 * 12^2 = 345600`. -/
def C_BL3 : ℕ := 345600

/-! ## 3. Parameter Inequalities, Theorem 2, & Corollary 2B (`0` Axioms) -/

private lemma log_three_range_bl3 : (1.09 : ℝ) < Real.log 3 ∧ Real.log 3 < (1.11 : ℝ) := by
  have hlo : (1.09 : ℝ) < Real.log 3 := by
    have h1 := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (19 : ℕ) < (3 : ℝ) ^ (12 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
  have hhi : Real.log 3 < (1.11 : ℝ) := by
    have h1 := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ (10 : ℕ) < (2 : ℝ) ^ (16 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_lt_d9]
  exact ⟨hlo, hhi⟩

private lemma R_param_upper_bl3 {e H : ℕ} :
    let X : ℝ := max ((e : ℝ) / (H : ℝ)) 4
    let R : ℕ := max 16 (Nat.ceil (10 * Real.log X / Real.log 3))
    (R : ℝ) ≤ 12 * Real.log X := by
  dsimp only
  set X : ℝ := max ((e : ℝ) / (H : ℝ)) 4
  have ⟨hl3_lo, _⟩ := log_three_range_bl3
  have hl4 : (1.38 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_gt_d9]
  have hLX : (1.38 : ℝ) < Real.log X := lt_of_lt_of_le hl4 (Real.log_le_log (by norm_num) (le_max_right _ _))
  rw [Nat.cast_max]
  refine max_le (by push_cast; linarith) ?_
  have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * Real.log X / Real.log 3)).le
  have hdiv : 10 * Real.log X / Real.log 3 ≤ 10 * Real.log X := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

private lemma rectZeroBound_param_lt_bl3 {H R : ℕ} (_hH : 1 ≤ H) (hR : 16 ≤ R) :
    let L₂ := 200 * R; let L₁ := H * L₂; let K := 12 * H * L₂
    rectZeroBound L₁ L₂ (K - 1) (R - 1) < (L₁ + 1) * (L₂ + 1) := by
  dsimp only
  set L₂ := 200 * R; set L₁ := H * L₂; set K := 12 * H * L₂; set M_g := (L₁ + 1) * (L₂ + 1)
  have hMg_eq : 200 * H * L₂ * R + L₁ + L₂ + 1 = M_g := by dsimp only [M_g, L₁, L₂]; ring
  have hL2_ge : 3200 ≤ L₂ := by dsimp only [L₂]; omega
  have hK_le : 16 * K ≤ M_g := by
    have : 16 * K = 192 * H * L₂ := by dsimp only [K]; ring
    nlinarith
  have hR_le : 20 * R ≤ M_g := by dsimp only [L₂] at hMg_eq; omega
  have hsq_le : 8 * M_g * (K - 1) * (R - 1) ≤ (4 * M_g / 5) ^ 2 := by
    have h1 : 8 * M_g * (K - 1) * (R - 1) ≤ 8 * M_g * K * R :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
    have h2 : 8 * M_g * K * R = 96 * M_g * (H * L₂ * R) := by dsimp only [K]; ring
    have h3 : 200 * (H * L₂ * R) + L₂ ≤ M_g := by
      have : 200 * H * L₂ * R = 200 * (H * L₂ * R) := by ring
      omega
    have h4 : 25 * (8 * M_g * K * R) + 40 * M_g ≤ 16 * M_g ^ 2 := by
      have hsub : 16 * M_g * (200 * (H * L₂ * R) + L₂) ≤ 16 * M_g * M_g := Nat.mul_le_mul_left _ h3
      have h25_le : 25 * (96 * M_g * (H * L₂ * R)) ≤ 16 * M_g * (200 * (H * L₂ * R)) := by
        have : 25 * 96 ≤ 16 * 200 := by norm_num
        nlinarith only [this, show 0 ≤ M_g * (H * L₂ * R) by positivity]
      have heq2 : 16 * M_g * M_g = 16 * M_g ^ 2 := by rw [sq]; ring
      nlinarith only [hsub, h25_le, h2, heq2, hL2_ge]
    let q : ℕ := 4 * M_g / 5
    have hq_lo : 4 * M_g ≤ 5 * q + 4 := by dsimp only [q]; omega
    have hq_hi : 5 * q ≤ 4 * M_g := by dsimp only [q]; omega
    have h25 : 16 * M_g ^ 2 ≤ 25 * q ^ 2 + 40 * M_g := by
      have h1000 : 1000 ≤ M_g := by dsimp only [M_g]; nlinarith
      nlinarith only [hq_lo, hq_hi, h1000]
    exact h1.trans (Nat.le_of_mul_le_mul_left
      (by nlinarith only [h4, h25] : 25 * (8 * M_g * K * R) ≤ 25 * q ^ 2)
      (by norm_num : 0 < 25))
  have hsqrt_le : Nat.sqrt (8 * M_g * (K - 1) * (R - 1)) ≤ 4 * M_g / 5 := by
    by_contra hgt; push Not at hgt
    have hs := Nat.le_sqrt.mp (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_eq_add_one] at hs; rw [sq] at hsq_le
    exact absurd (hs.trans hsq_le) (not_le_of_gt (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self _) (Nat.lt_succ_self _)))
  unfold rectZeroBound
  rw [show 8 * (L₁ + 1) * (L₂ + 1) * (K - 1) * (R - 1) = 8 * M_g * (K - 1) * (R - 1) by dsimp only [M_g]; ring]
  omega

private lemma padicValNat_three_small_e {e H : ℕ} {b a : ℤ}
    (hb_lt : b.natAbs < 3 ^ H) (ha_lt : a.natAbs < 3 ^ H) (hne : (2 : ℤ) ^ e * b ≠ a) :
    padicValNat 3 ((2 : ℤ) ^ e * b - a).natAbs ≤ e + H + 1 := by
  have hd_pos : 0 < ((2 : ℤ) ^ e * b - a).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hd_lt : ((2 : ℤ) ^ e * b - a).natAbs < 3 ^ (e + H + 1) := by
    have h2 : 2 ^ e ≤ 3 ^ e := Nat.pow_le_pow_left (by decide) e
    have h1 : ((2 : ℤ) ^ e * b).natAbs < 3 ^ (e + H) := by
      rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by decide]
      exact (Nat.mul_le_mul_right _ h2).trans_lt ((Nat.mul_lt_mul_of_pos_left hb_lt (by positivity)).trans_eq (pow_add 3 e H).symm)
    have h3 : a.natAbs < 3 ^ (e + H) := lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have htri : ((2 : ℤ) ^ e * b - a).natAbs ≤ ((2 : ℤ) ^ e * b).natAbs + a.natAbs := by
      simpa [sub_eq_add_neg] using Int.natAbs_add_le ((2 : ℤ) ^ e * b) (-a)
    have hp : 3 ^ (e + H + 1) = 3 * 3 ^ (e + H) := by rw [pow_succ']
    omega
  have hle := Nat.le_of_dvd hd_pos (pow_three_padicValNat_dvd _)
  by_contra hgt; push Not at hgt
  exact absurd (hle.trans' (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hgt.le)) (not_le_of_gt hd_lt)

private lemma det_arch_lt_val_bound_bl3 {e H R : ℕ} {b a : ℤ}
    (hH : 1 ≤ H) (hR : 16 ≤ R)
    (hR_log : 10 * Real.log (max ((e : ℝ) / (H : ℝ)) 4) / Real.log 3 ≤ (R : ℝ))
    (hb_lt : b.natAbs < 3 ^ H) (ha_lt : a.natAbs < 3 ^ H)
    (rows : Fin (12 * H * (200 * R) * R) → ℕ × ℕ)
    (hrows : ∀ idx, (rows idx).1 ≤ H * (200 * R) ∧ (rows idx).2 ≤ 200 * R) :
    (threeAdicLaurentMatrix e b a (12 * H * (200 * R)) R rows).det.natAbs <
      3 ^ ((12 * H * (200 * R) * (R - 1)) * (12 * H * (200 * R) * (R - 1) + 1) / 2) := by
  let L₂ := 200 * R; let L₁ := H * L₂; let K := 12 * H * L₂; let M_cnt := K * (R - 1)
  set X : ℝ := max ((e : ℝ) / (H : ℝ)) 4
  have harch := threeAdicLaurentMatrix_arch_upper_real (e := e) (K := K) (R := R) (L₁ := L₁) (L₂ := L₂)
    (H := H) (by dsimp only [K, L₂]; nlinarith) (by omega) hb_lt ha_lt rows hrows
  set detNat := (threeAdicLaurentMatrix e b a K R rows).det.natAbs
  by_contra hge; push Not at hge
  have hdet_pos : 0 < detNat := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hge
  have ⟨hl3_lo, hl3_hi⟩ := log_three_range_bl3
  have hl3_pos : 0 < Real.log 3 := by linarith
  have hKR_pos : (0 : ℝ) < (K * R : ℝ) := by dsimp only [K, L₂]; positivity
  have hR_r : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hH_r : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hL2_r : (L₂ : ℝ) = 200 * (R : ℝ) := by dsimp only [L₂]; push_cast; ring
  have hL1_r : (L₁ : ℝ) = (H : ℝ) * (L₂ : ℝ) := by dsimp only [L₁]; push_cast; ring
  have hK_r : (K : ℝ) = 12 * (H : ℝ) * (L₂ : ℝ) := by dsimp only [K]; push_cast; ring
  have hRm1_r : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ R)]; simp
  have hMc_r : (M_cnt : ℝ) = (K : ℝ) * ((R : ℝ) - 1) := by dsimp only [M_cnt]; push_cast; rw [hRm1_r]
  have h3max_le : 3 * max (((L₁ + L₂ * e : ℕ) : ℝ) / (K : ℝ)) 1 ≤ X := by
    have hX4 : (4 : ℝ) ≤ X := le_max_right _ _
    have heH : (e : ℝ) / (H : ℝ) ≤ X := le_max_left _ _
    have hfrac : ((L₁ + L₂ * e : ℕ) : ℝ) / (K : ℝ) ≤ X / 3 := by
      have hL2_pos : (0 : ℝ) < (L₂ : ℝ) := by positivity
      have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
      push_cast; rw [hL1_r, hK_r]
      have : ((H : ℝ) * (L₂ : ℝ) + (L₂ : ℝ) * (e : ℝ)) / (12 * (H : ℝ) * (L₂ : ℝ)) = (1 + (e : ℝ) / (H : ℝ)) / 12 := by
        field_simp [hH_pos.ne', hL2_pos.ne']
      rw [this]; linarith
    exact (mul_le_mul_of_nonneg_left (max_le hfrac (by linarith)) (by norm_num)).trans_eq (by ring)
  have hfac_le : ((K * R).factorial : ℝ) ≤ ((K : ℝ) * (R : ℝ)) ^ (K * R) := by
    simpa [Nat.cast_mul] using (show ((K * R).factorial : ℝ) ≤ ((K * R : ℕ) : ℝ) ^ (K * R) by
      exact_mod_cast Nat.factorial_le_pow (K * R))
  have hrhs_log : Real.log (detNat : ℝ) ≤
      (K * R : ℝ) * (Real.log (K * R : ℝ) + (K : ℝ) * Real.log X +
        (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 4 +
        2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 3) := by
    have h1 : (detNat : ℝ) ≤ ((K * R : ℝ) * (X ^ K * (4 : ℝ) ^ (L₁ * (R - 1)) *
        ((3 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1)))) ^ (K * R) := by
      rw [mul_pow]
      exact harch.trans (mul_le_mul hfac_le
        (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3max_le K) (by positivity))
            (by positivity)) (K * R)) (by positivity) (by positivity))
    have hlog := Real.log_le_log (by exact_mod_cast hdet_pos) h1
    rw [Real.log_pow] at hlog; push_cast at hlog
    have hlp : Real.log ((K * R : ℝ) * (X ^ K * (4 : ℝ) ^ (L₁ * (R - 1)) * ((3 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1)))) =
        Real.log (K * R : ℝ) + (K : ℝ) * Real.log X + (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 4 +
          2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 3 := by
      have hp1 : Real.log (X ^ K * (4 : ℝ) ^ (L₁ * (R - 1))) =
          (K : ℝ) * Real.log X + (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 4 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; rw [hRm1_r]
      have hp2 : Real.log (((3 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1))) =
          2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 3 := by
        rw [Real.log_pow, Real.log_pow]; push_cast; rw [hRm1_r]; ring
      calc Real.log ((K * R : ℝ) * (X ^ K * (4 : ℝ) ^ (L₁ * (R - 1)) * ((3 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1))))
          = Real.log (K * R : ℝ) + Real.log (X ^ K * (4 : ℝ) ^ (L₁ * (R - 1)) * ((3 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1))) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log (K * R : ℝ) + (Real.log (X ^ K * (4 : ℝ) ^ (L₁ * (R - 1))) + Real.log (((3 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1)))) :=
            congrArg (Real.log (K * R : ℝ) + ·) (Real.log_mul (by positivity) (by positivity))
        _ = _ := by rw [hp1, hp2]; ring
    rw [hlp] at hlog; exact hlog
  have hlhs_log : ((M_cnt : ℝ) * (M_cnt : ℝ) / 2) * Real.log 3 ≤ Real.log (detNat : ℝ) := by
    have hlog := Real.log_le_log (by positivity) (by exact_mod_cast hge : (3 : ℝ) ^ (M_cnt * (M_cnt + 1) / 2) ≤ (detNat : ℝ))
    rw [Real.log_pow] at hlog
    have hev : 2 ∣ M_cnt * (M_cnt + 1) := by
      rcases Nat.even_or_odd M_cnt with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨q * (M_cnt + 1), by rw [hq]; ring⟩
      · exact ⟨M_cnt * (q + 1), by rw [hq]; ring⟩
    have hm_r : 2 * ((M_cnt * (M_cnt + 1) / 2 : ℕ) : ℝ) = (M_cnt : ℝ) * ((M_cnt : ℝ) + 1) := by
      exact_mod_cast Nat.mul_div_cancel' hev
    exact (mul_le_mul_of_nonneg_right (by nlinarith only [hm_r, show (0 : ℝ) ≤ (M_cnt : ℝ) by positivity]) hl3_pos.le).trans hlog
  set S : ℝ := (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 3
  have hR_sub_pos : (0 : ℝ) < (R : ℝ) - 1 := by linarith only [hR_r]
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hper_KR : (11 / 2 : ℝ) * S ≤
      Real.log (K * R : ℝ) + (K : ℝ) * Real.log X +
        (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 4 +
        2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 3 := by
    have hdiv : ((M_cnt : ℝ) * (M_cnt : ℝ) / 2) * Real.log 3 / (K * R : ℝ) ≤
        Real.log (K * R : ℝ) + (K : ℝ) * Real.log X +
          (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 4 +
          2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 3 :=
      (div_le_iff₀ hKR_pos).mpr (by linarith only [hlhs_log.trans hrhs_log])
    have hlhs_ge : (11 / 2 : ℝ) * S ≤ ((M_cnt : ℝ) * (M_cnt : ℝ) / 2) * Real.log 3 / (K * R : ℝ) := by
      rw [le_div_iff₀ hKR_pos, hMc_r, hK_r]; dsimp only [S]
      have hrat : 11 * (R : ℝ) ≤ 12 * ((R : ℝ) - 1) := by linarith only [hR_r]
      have hf : 0 ≤ (H : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((R : ℝ) - 1) * Real.log 3 := by positivity
      have hm := mul_le_mul_of_nonneg_right hrat hf
      have h1 : (11 / 2 : ℝ) * ((H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 3) * (12 * (H : ℝ) * (L₂ : ℝ) * (R : ℝ)) =
          6 * (11 * (R : ℝ) * ((H : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((R : ℝ) - 1) * Real.log 3)) := by ring
      have h2 : 12 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * (12 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1)) / 2 * Real.log 3 =
          6 * (12 * ((R : ℝ) - 1) * ((H : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((R : ℝ) - 1) * Real.log 3)) := by ring
      rw [h1, h2]; linarith only [hm]
    exact hlhs_ge.trans hdiv
  have ht1 : Real.log (K * R : ℝ) ≤ (1 / 2 : ℝ) * S := by
    have hsqrt_le : Real.log (K * R : ℝ) ≤ 2 * Real.sqrt (K * R : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hKR_pos)
      have h2 : Real.log (K * R : ℝ) = 2 * Real.log (Real.sqrt (K * R : ℝ)) := by
        calc Real.log (K * R : ℝ) = Real.log (Real.sqrt (K * R : ℝ) ^ 2) := by rw [Real.sq_sqrt hKR_pos.le]
          _ = 2 * Real.log (Real.sqrt (K * R : ℝ)) := by rw [Real.log_pow]; norm_num
      linarith
    have hKR_val : (K * R : ℝ) = 2400 * (H : ℝ) * (R : ℝ) ^ 2 := by rw [hK_r, hL2_r]; ring
    have hS_ge : 200 * (H : ℝ) * (R : ℝ) ^ 2 ≤ S := by
      have hs : 200 * (R : ℝ) ≤ 200 * ((R : ℝ) - 1) * Real.log 3 := by nlinarith only [hR_r, hl3_lo]
      calc 200 * (H : ℝ) * (R : ℝ) ^ 2 = (H : ℝ) * (R : ℝ) * (200 * (R : ℝ)) := by ring
        _ ≤ (H : ℝ) * (R : ℝ) * (200 * ((R : ℝ) - 1) * Real.log 3) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = S := by dsimp only [S]; rw [hL2_r]; ring
    have h200 : (200 : ℝ) ≤ S := by nlinarith only [hS_ge, hH_r, show (1 : ℝ) ≤ (R : ℝ) ^ 2 by nlinarith only [hR_r]]
    have hsq : (2 * Real.sqrt (K * R : ℝ)) ^ 2 ≤ ((1 / 2 : ℝ) * S) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hKR_pos.le, hKR_val]
      nlinarith only [hS_ge, h200]
    exact hsqrt_le.trans (by nlinarith only [hsq, Real.sqrt_nonneg (K * R : ℝ), hS_pos])
  have ht2 : (K : ℝ) * Real.log X ≤ (13 / 10 : ℝ) * S := by
    have hlogX : Real.log X ≤ (R : ℝ) / 10 * Real.log 3 := by
      rw [div_le_iff₀ hl3_pos] at hR_log; linarith only [hR_log]
    have hrat : (12 / 10 : ℝ) * (R : ℝ) ≤ (13 / 10 : ℝ) * ((R : ℝ) - 1) := by linarith only [hR_r]
    rw [hK_r]; dsimp only [S]
    calc 12 * (H : ℝ) * (L₂ : ℝ) * Real.log X
        ≤ 12 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) / 10 * Real.log 3) := mul_le_mul_of_nonneg_left hlogX (by positivity)
      _ = (H : ℝ) * (L₂ : ℝ) * ((12 / 10 : ℝ) * (R : ℝ)) * Real.log 3 := by ring
      _ ≤ (H : ℝ) * (L₂ : ℝ) * ((13 / 10 : ℝ) * ((R : ℝ) - 1)) * Real.log 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by positivity)) hl3_pos.le
      _ = _ := by ring
  have ht3 : (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 4 ≤ (13 / 10 : ℝ) * S := by
    have hl4 : Real.log (4 : ℝ) ≤ (13 / 10 : ℝ) * Real.log 3 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith only [Real.log_two_lt_d9, hl3_lo]
    rw [hL1_r]; dsimp only [S]
    calc (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 4
        ≤ (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * ((13 / 10 : ℝ) * Real.log 3) :=
          mul_le_mul_of_nonneg_left hl4 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hR_sub_pos.le)
      _ = _ := by ring
  have ht4 : 2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 3 = 2 * S := by dsimp only [S]; ring
  linarith only [hper_KR, ht1, ht2, ht3, ht4, hS_pos]

/-- **Theorem 2 (`0` Axioms, Unconditional `3`-Adic Bugeaud-Laurent Height-Ratio Bound):**
For all `e, H : ℕ` and `b, a : ℤ` with `3 ∤ b`, `3 ∤ a`, `1 ≤ H`, `|b|, |a| < 3^H`, `2^e * b ≠ a`:
`v_3(|2^e * b - a|) ≤ 345600 * H * (log (max (e / H) 4))^2`. -/
theorem unconditional_bugeaud_laurent_three_adic_ratio_bound {e H : ℕ} {b a : ℤ}
    (hb3 : ¬ ((3 : ℤ) ∣ b)) (ha3 : ¬ ((3 : ℤ) ∣ a)) (hH : 1 ≤ H)
    (hb_lt : b.natAbs < 3 ^ H) (ha_lt : a.natAbs < 3 ^ H)
    (hne : (2 : ℤ) ^ e * b ≠ a) :
    (padicValNat 3 ((2 : ℤ) ^ e * b - a).natAbs : ℝ) ≤
      (C_BL3 : ℝ) * (H : ℝ) * (Real.log (max ((e : ℝ) / (H : ℝ)) 4)) ^ 2 := by
  have hb0 : b ≠ 0 := fun h => hb3 (h ▸ dvd_zero _)
  have ha0 : a ≠ 0 := fun h => ha3 (h ▸ dvd_zero _)
  set X : ℝ := max ((e : ℝ) / (H : ℝ)) 4
  have hLX1 : (1 : ℝ) < Real.log X := by
    have hl4 : (1 : ℝ) < Real.log 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_gt_d9]
    exact lt_of_lt_of_le hl4 (Real.log_le_log (by norm_num) (le_max_right _ _))
  have hH_r : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hC_r : (C_BL3 : ℝ) = 345600 := by unfold C_BL3; norm_num
  set R : ℕ := max 16 (Nat.ceil (10 * Real.log X / Real.log 3))
  have hR16 : 16 ≤ R := le_max_left _ _
  have hR_log : 10 * Real.log X / Real.log 3 ≤ (R : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [R]; exact_mod_cast le_max_right 16 _)
  have hR_up : (R : ℝ) ≤ 12 * Real.log X := R_param_upper_bl3
  let L₂ : ℕ := 200 * R; let L₁ : ℕ := H * L₂; let K : ℕ := 12 * H * L₂
  by_cases hLe : L₁ < e
  · by_cases hinj : Function.Injective
        (fun xy : ℕ × ℕ => (4 : ℚ) ^ xy.1 * (((a : ℚ) ^ 2) / ((b : ℚ) ^ 2)) ^ xy.2)
    · obtain ⟨rows, hrows, hdet_ne⟩ := exists_nonvanishing_threeAdic_minor (e := e) (K := K) (R := R)
        (L₁ := L₁) (L₂ := L₂) hb0 ha0 hLe (by dsimp only [K, L₂]; nlinarith only [hH, hR16]) (by omega) hinj
        (rectZeroBound_param_lt_bl3 hH hR16)
      let M_cnt : ℕ := K * (R - 1)
      have hv_lt : padicValNat 3 ((2 : ℤ) ^ e * b - a).natAbs < M_cnt := by
        by_contra hge; push Not at hge
        have hdvd : (3 : ℤ) ^ M_cnt ∣ ((2 : ℤ) ^ e * b - a) :=
          Int.natCast_dvd.mpr (by simpa using (Nat.pow_dvd_pow 3 hge).trans (pow_three_padicValNat_dvd _))
        have hv_lo := threeAdicLaurentMatrix_val_lower (e := e) (K := K) (R := R) (E := M_cnt)
          (by dsimp only [K, L₂]; nlinarith only [hH, hR16]) (by omega) le_rfl hdvd rows hdet_ne
        have hle_det := Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_ne)
          ((Nat.pow_dvd_pow 3 hv_lo).trans (pow_three_padicValNat_dvd _))
        exact absurd hle_det (not_le_of_gt (det_arch_lt_val_bound_bl3 hH hR16 hR_log hb_lt ha_lt rows hrows))
      have hv_r : (padicValNat 3 ((2 : ℤ) ^ e * b - a).natAbs : ℝ) ≤ 2400 * (H : ℝ) * (R : ℝ) ^ 2 := by
        have hn : padicValNat 3 ((2 : ℤ) ^ e * b - a).natAbs ≤ 2400 * H * R ^ 2 := by
          calc _ ≤ M_cnt := hv_lt.le
            _ ≤ K * R := Nat.mul_le_mul_left K (Nat.sub_le R 1)
            _ = 2400 * H * R ^ 2 := by dsimp only [K, L₂]; ring
        exact_mod_cast hn
      calc (padicValNat 3 ((2 : ℤ) ^ e * b - a).natAbs : ℝ)
          ≤ 2400 * (H : ℝ) * (R : ℝ) ^ 2 := hv_r
        _ ≤ 2400 * (H : ℝ) * (12 * Real.log X) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = (C_BL3 : ℝ) * (H : ℝ) * (Real.log X) ^ 2 := by rw [hC_r]; ring
    · have hcases := mult_dep_four_sq_ratio_implies_pow_two hb0 ha0 hinj
      have hv_dep := padicValNat_three_two_pow_mul_sub_of_dep hb3 ha3 hne hcases
      have ⟨hl3_lo, _⟩ := log_three_range_bl3
      have hlog_b : Nat.log 2 b.natAbs ≤ 2 * H := by
        have h1 : b.natAbs < 2 ^ (2 * H) := hb_lt.trans_le (by
          rw [pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ≤ 4) H)
        have := Nat.log_mono_right (b := 2) h1.le; rwa [Nat.log_pow (by decide : 1 < 2)] at this
      have hlog_a : Nat.log 2 a.natAbs ≤ 2 * H := by
        have h1 : a.natAbs < 2 ^ (2 * H) := ha_lt.trans_le (by
          rw [pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ≤ 4) H)
        have := Nat.log_mono_right (b := 2) h1.le; rwa [Nat.log_pow (by decide : 1 < 2)] at this
      have harg_bd : (e + 2 * H + 1 : ℝ) ≤ (3 : ℝ) ^ H * (2 * X) := by
        have he_le : (e : ℝ) ≤ (H : ℝ) * X := by
          have := mul_le_mul_of_nonneg_left (le_max_left ((e : ℝ) / (H : ℝ)) 4) (by positivity : 0 ≤ (H : ℝ))
          rwa [mul_div_cancel₀ _ (by positivity : (H : ℝ) ≠ 0)] at this
        have hH1 : 2 * (H : ℝ) + 1 ≤ (3 : ℝ) ^ H := by
          have haux : ∀ n : ℕ, 2 * n + 1 ≤ 3 ^ n := fun n => by
            induction n with
            | zero => norm_num
            | succ k ih =>
                rw [pow_succ']
                have h1p : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
                calc 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
                  _ ≤ 3 ^ k + 2 * 3 ^ k := Nat.add_le_add ih (by linarith only [h1p])
                  _ = 3 * 3 ^ k := by ring
          exact_mod_cast haux H
        have h3H : (3 : ℝ) ≤ (3 : ℝ) ^ H := by exact_mod_cast Nat.le_self_pow (by omega) 3
        have hX4 : (4 : ℝ) ≤ X := le_max_right _ _
        nlinarith only [he_le, hH1, h3H, hX4, hH_r]
      have hpow_le : 3 ^ Nat.log 3 (e + max (Nat.log 2 b.natAbs) (Nat.log 2 a.natAbs) + 1) ≤ e + 2 * H + 1 :=
        (Nat.pow_log_le_self 3 (by omega)).trans (by omega)
      have hlr := Real.log_le_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ _)
        (by exact_mod_cast hpow_le : (3 : ℝ) ^ _ ≤ (e + 2 * H + 1 : ℝ))
      rw [Real.log_pow] at hlr
      have hlog_s : Real.log (e + 2 * H + 1 : ℝ) ≤ (H : ℝ) * Real.log 3 + Real.log 2 + Real.log X := by
        have h1 := Real.log_le_log (by positivity) harg_bd
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
        linarith
      have hdiv : (Nat.log 3 (e + max (Nat.log 2 b.natAbs) (Nat.log 2 a.natAbs) + 1) : ℝ) ≤
          (H : ℝ) + 1 + Real.log X := by
        have : (Nat.log 3 (e + max (Nat.log 2 b.natAbs) (Nat.log 2 a.natAbs) + 1) : ℝ) * Real.log 3 ≤
            ((H : ℝ) + 1 + Real.log X) * Real.log 3 := by
          nlinarith only [hlr, hlog_s, hl3_lo, Real.log_two_lt_d9, hLX1]
        exact le_of_mul_le_mul_right this (by linarith)
      have hvc : (padicValNat 3 ((2 : ℤ) ^ e * b - a).natAbs : ℝ) ≤
          1 + (Nat.log 3 (e + max (Nat.log 2 b.natAbs) (Nat.log 2 a.natAbs) + 1) : ℝ) := by
        exact_mod_cast hv_dep
      have hlin_bd : 2 + (H : ℝ) + Real.log X ≤ 4 * (H : ℝ) * (Real.log X) ^ 2 := by
        have hsq : Real.log X ≤ (Real.log X) ^ 2 := by nlinarith only [hLX1]
        have hXsq : Real.log X ≤ (H : ℝ) * (Real.log X) ^ 2 := by nlinarith only [hH_r, hLX1, hsq]
        have hLXsq : (1 : ℝ) ≤ (Real.log X) ^ 2 := by nlinarith only [hLX1]
        have hHsq : (H : ℝ) ≤ (H : ℝ) * (Real.log X) ^ 2 := by nlinarith only [hH_r, hLXsq]
        have h2sq : (2 : ℝ) ≤ 2 * (H : ℝ) * (Real.log X) ^ 2 := by nlinarith only [hH_r, hLXsq]
        linarith only [hXsq, hHsq, h2sq]
      rw [hC_r]; nlinarith
  · have hv_sm := padicValNat_three_small_e hb_lt ha_lt hne
    have hsm_r : (padicValNat 3 ((2 : ℤ) ^ e * b - a).natAbs : ℝ) ≤ 202 * (H : ℝ) * (R : ℝ) := by
      have hn : padicValNat 3 ((2 : ℤ) ^ e * b - a).natAbs ≤ 202 * H * R := by
        dsimp only [L₁, L₂] at hLe; nlinarith
      exact_mod_cast hn
    have hLL : Real.log X ≤ (Real.log X) ^ 2 := by nlinarith
    calc (padicValNat 3 ((2 : ℤ) ^ e * b - a).natAbs : ℝ)
        ≤ 202 * (H : ℝ) * (R : ℝ) := hsm_r
      _ ≤ 202 * (H : ℝ) * (12 * Real.log X) := mul_le_mul_of_nonneg_left hR_up (by positivity)
      _ ≤ 202 * (H : ℝ) * (12 * (Real.log X) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLL (by norm_num)) (by positivity)
      _ ≤ (C_BL3 : ℝ) * (H : ℝ) * (Real.log X) ^ 2 := by rw [hC_r]; nlinarith

/-- **Corollary 2B (`0` Axioms, Backward `3`-Adic Run-Pair Transition Cap):**
For all `u, r, H, q : ℕ` with `3 ∤ q`, `1 ≤ H`, `q < 3^H`, `2^r < 3^H`, `1 ≤ r`, `2^(r+u) * q ≠ 2^r - 1`,
`v_3(|2^(r+u) * q - (2^r - 1)|) ≤ C_BL3 * H * (log (max ((r+u)/H) 4))^2`. -/
theorem unconditional_bugeaud_laurent_three_adic_run_pair_cap {u r H q : ℕ}
    (hq3 : ¬ (3 ∣ q)) (hH : 1 ≤ H) (hq_lt : q < 3 ^ H) (hr_lt : 2 ^ r < 3 ^ H)
    (hr1 : 1 ≤ r) (hne : 2 ^ (r + u) * q ≠ 2 ^ r - 1) :
    (padicValNat 3 ((2 : ℤ) ^ (r + u) * (q : ℤ) - ((2 ^ r - 1 : ℕ) : ℤ)).natAbs : ℝ) ≤
      (C_BL3 : ℝ) * (H : ℝ) * (Real.log (max (((r + u : ℕ) : ℝ) / (H : ℝ)) 4)) ^ 2 := by
  by_cases hev : 2 ∣ r
  · have h3_dvd : 3 ∣ (2 ^ r - 1) := by
      obtain ⟨k, rfl⟩ := hev
      have hm : (2 ^ (2 * k)) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
      omega
    have hnd : ¬ (3 ∣ ((2 : ℤ) ^ (r + u) * (q : ℤ) - ((2 ^ r - 1 : ℕ) : ℤ)).natAbs) := by
      intro hd
      have hdz : (3 : ℤ) ∣ ((2 : ℤ) ^ (r + u) * (q : ℤ) - ((2 ^ r - 1 : ℕ) : ℤ)) := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
      have h3q : (3 : ℤ) ∣ ((2 : ℤ) ^ (r + u) * (q : ℤ)) := by
        simpa using dvd_add hdz (Int.natCast_dvd_natCast.mpr h3_dvd)
      have hnat : 3 ∣ 2 ^ (r + u) * q := Int.natCast_dvd_natCast.mp (by simpa using h3q)
      rcases Nat.prime_three.dvd_mul.mp hnat with h2 | hq'
      · have := Nat.prime_three.dvd_of_dvd_pow h2; norm_num at this
      · exact hq3 hq'
    rw [padicValNat_three_eq_zero_of_not_dvd hnd]; simp only [Nat.cast_zero]; positivity
  · have ho : Odd r := Nat.not_even_iff_odd.mp fun ⟨t, ht⟩ => hev ⟨t, by omega⟩
    have ha3 : ¬ ((3 : ℤ) ∣ ((2 ^ r - 1 : ℕ) : ℤ)) := fun hd => by
      have hn : 3 ∣ (2 ^ r - 1) := Int.natCast_dvd_natCast.mp hd
      rcases ho with ⟨t, rfl⟩
      have hm : (2 ^ (2 * t + 1)) % 3 = 2 := by rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      have hpos : 2 ≤ 2 ^ (2 * t + 1) := Nat.le_self_pow (by omega) 2
      have hm0 : (2 ^ (2 * t + 1) - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hn
      generalize 2 ^ (2 * t + 1) = x at hm hm0 hpos
      omega
    exact unconditional_bugeaud_laurent_three_adic_ratio_bound (e := r + u) (H := H)
      (b := (q : ℤ)) (a := ((2 ^ r - 1 : ℕ) : ℤ))
      (fun h => hq3 (Int.natCast_dvd_natCast.mp h)) ha3 hH
      (by simpa using hq_lt) (by rw [Int.natAbs_natCast]; exact lt_of_le_of_lt (Nat.sub_le _ _) hr_lt)
      (by intro heq; apply hne; exact_mod_cast heq)

end

end CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase

/- APAF Bioinformatics | BugeaudLaurentThreeAdicRatioBase.lean | Approved | 2026-12-20 -/
