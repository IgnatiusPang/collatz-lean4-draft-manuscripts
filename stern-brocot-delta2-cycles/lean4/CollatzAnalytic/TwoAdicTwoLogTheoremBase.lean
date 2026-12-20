/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.PadicTwoLogParamBound
import CollatzAnalytic.TwoAdicLteAndMultDepBase
import CollatzAnalytic.TwoAdicLaurentZeroGridBase
import CollatzAnalytic.TwoAdicLaurentDetValuationBase

/-!
# Unconditional Effective `2`-Adic Two-Logarithm Theorem (`#605` Base, `0` Axioms)

Proves the first fully unconditional (`0`-axiom) effective `2`-adic two-logarithm lower bound
for `v_2(3^e * b - r)` in Lean 4, with explicit constant `C_2log = 94080000`:
- `unconditional_two_adic_two_log_three_pow_mul_sub_bound`:
  For all `e : ℕ`, `b : ℤ`, `r H : ℕ` with `Odd b`, `Odd r`, `1 ≤ H`, `b.natAbs < 2^H`,
  `r < 2^H`, and `3^e * b ≠ r`:
  `v_2(|3^e * b - r|) ≤ 94080000 * H * (Real.log (max e 4))^2`.
- `unconditional_two_adic_two_log_run_pair_cap`:
  Run-pair transition corollary bounding `v_2(3^u * q + (2^r - 1))` directly on Collatz steps.
-/

namespace CollatzAnalytic.TwoAdicTwoLogTheoremBase

noncomputable section

open scoped Classical
open CollatzAnalytic.PadicTwoLogUnconditional
open CollatzAnalytic.TwoAdicLteAndMultDepBase
open CollatzAnalytic.TwoAdicLaurentZeroGridBase
open CollatzAnalytic.TwoAdicLaurentDetValuationBase

/-- Explicit unconditional `2`-adic two-logarithm constant `19200 * 70^2 = 94080000`. -/
def C_2log : ℕ := 94080000

/-! ## 1. Elementary Growth & Parameter Inequalities -/

private lemma pow_two_padicValNat_dvd (n : ℕ) : 2 ^ padicValNat 2 n ∣ n := by
  rw [Nat.padicValNat_def]
  exact pow_multiplicity_dvd 2 n

private lemma padicValNat_two_odd_eq_zero {n : ℕ} (hn : Odd n) : padicValNat 2 n = 0 := by
  by_contra hne
  have h1 : 1 ≤ padicValNat 2 n := Nat.pos_of_ne_zero hne
  have hdvd : 2 ∣ n := by
    have := pow_two_padicValNat_dvd n
    have h2 : 2 ^ 1 ∣ 2 ^ padicValNat 2 n := Nat.pow_dvd_pow 2 h1
    simpa using h2.trans this
  rcases hn with ⟨k, rfl⟩; omega

private lemma pow_four_321_le_two_pow (n : ℕ) : (321 * (n + 64)) ^ 4 ≤ 2 ^ (n + 64) := by
  induction n with
  | zero => decide
  | succ k ih =>
      have hstep : (321 * (k + 1 + 64)) ^ 4 ≤ 2 * (321 * (k + 64)) ^ 4 := by
        have hlin : (k + 65) ^ 4 ≤ 2 * (k + 64) ^ 4 := by
          have hk : 64 ≤ k + 64 := by omega
          nlinarith [sq_nonneg (k + 64), sq_nonneg ((k + 64) ^ 2)]
        have hmul : (321 * (k + 1 + 64)) ^ 4 = 321 ^ 4 * (k + 65) ^ 4 := by ring
        have hmul2 : 2 * (321 * (k + 64)) ^ 4 = 321 ^ 4 * (2 * (k + 64) ^ 4) := by ring
        rw [hmul, hmul2]
        exact Nat.mul_le_mul_left _ hlin
      calc (321 * (k + 1 + 64)) ^ 4
          ≤ 2 * (321 * (k + 64)) ^ 4 := hstep
        _ ≤ 2 * 2 ^ (k + 64) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1 + 64) := by rw [← pow_succ']

private lemma log_321_mul_le (R : ℕ) (hR : 64 ≤ R) :
    Real.log (321 * (R : ℝ)) ≤ (R : ℝ) / 4 * Real.log 2 := by
  have hnat : (321 * R) ^ 4 ≤ 2 ^ R := by
    have := pow_four_321_le_two_pow (R - 64)
    rwa [show R - 64 + 64 = R by omega] at this
  have hreal : ((321 * (R : ℝ)) ^ 4) ≤ (2 : ℝ) ^ R := by exact_mod_cast hnat
  have hlog : Real.log ((321 * (R : ℝ)) ^ 4) ≤ Real.log ((2 : ℝ) ^ R) :=
    Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_four_gt_one : (1 : ℝ) < Real.log 4 := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]; push_cast; linarith

private lemma log_max_e_four_ge_log_four (e : ℕ) : Real.log 4 ≤ Real.log (max (e : ℝ) 4) :=
  Real.log_le_log (by norm_num) (le_max_right (e : ℝ) 4)

private lemma log_max_e_four_gt_one (e : ℕ) : (1 : ℝ) < Real.log (max (e : ℝ) 4) :=
  lt_of_lt_of_le log_four_gt_one (log_max_e_four_ge_log_four e)

private lemma R_param_upper {e : ℕ} :
    let R := max 64 (Nat.ceil (16 * Real.log (max (e : ℝ) 4) / Real.log 2))
    (R : ℝ) ≤ 70 * Real.log (max (e : ℝ) 4) := by
  dsimp only
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hL : Real.log 4 ≤ Real.log (max (e : ℝ) 4) := log_max_e_four_ge_log_four e
  have hL1 : (1 : ℝ) < Real.log (max (e : ℝ) 4) := log_max_e_four_gt_one e
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · push_cast; nlinarith
  · have harg_nn : 0 ≤ 16 * Real.log (max (e : ℝ) 4) / Real.log 2 := by positivity
    have hceil := (Nat.ceil_lt_add_one harg_nn).le
    have hdiv : 16 * Real.log (max (e : ℝ) 4) / Real.log 2 ≤ 24 * Real.log (max (e : ℝ) 4) := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith
    linarith

private lemma padicValNat_two_three_pow_mul_sub_small_e {e H r : ℕ} {b : ℤ}
    (hb_lt : b.natAbs < 2 ^ H) (hr_lt : r < 2 ^ H) (hne : (3 : ℤ) ^ e * b ≠ (r : ℤ)) :
    padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs ≤ 2 * e + H + 1 := by
  have hd_pos : 0 < ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hd_lt : ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs < 2 ^ (2 * e + H + 1) := by
    have h3 : 3 ^ e ≤ 4 ^ e := Nat.pow_le_pow_left (by decide) e
    have h4 : 4 ^ e = 2 ^ (2 * e) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have h1 : ((3 : ℤ) ^ e * b).natAbs < 2 ^ (2 * e + H) := by
      rw [Int.natAbs_mul, Int.natAbs_pow, show (3 : ℤ).natAbs = 3 by decide]
      calc 3 ^ e * b.natAbs ≤ 2 ^ (2 * e) * b.natAbs := Nat.mul_le_mul_right _ (h3.trans_eq h4)
        _ < 2 ^ (2 * e) * 2 ^ H := Nat.mul_lt_mul_of_pos_left hb_lt (by positivity)
        _ = 2 ^ (2 * e + H) := (pow_add 2 (2 * e) H).symm
    have h2 : (r : ℤ).natAbs < 2 ^ (2 * e + H) := by
      rw [Int.natAbs_natCast]
      exact lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have htri : ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs ≤
        ((3 : ℤ) ^ e * b).natAbs + (r : ℤ).natAbs := by
      simpa [sub_eq_add_neg] using Int.natAbs_add_le ((3 : ℤ) ^ e * b) (-(r : ℤ))
    have hpow : 2 ^ (2 * e + H + 1) = 2 ^ (2 * e + H) + 2 ^ (2 * e + H) := by rw [pow_succ]; ring
    omega
  have hdvd : 2 ^ padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs ∣
      ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs := pow_two_padicValNat_dvd _
  have hle := Nat.le_of_dvd hd_pos hdvd
  by_contra hgt; push Not at hgt
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt
  omega

private lemma rectZeroBound_param_lt {H R : ℕ} (hH : 1 ≤ H) (hR : 64 ≤ R) :
    let L₂ := 320 * R
    let L₁ := H * L₂
    let K := 20 * H * L₂
    rectZeroBound L₁ L₂ (K - 1) (R - 1) < (L₁ + 1) * (L₂ + 1) := by
  dsimp only
  set L₂ := 320 * R
  set L₁ := H * L₂
  set K := 20 * H * L₂
  set M_g := (L₁ + 1) * (L₂ + 1)
  have hMg_ge : 320 * H * L₂ * R ≤ M_g := by
    have h1 : L₁ * L₂ ≤ M_g := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    have h2 : L₁ * L₂ = 320 * H * L₂ * R := by dsimp only [L₁, L₂]; ring
    omega
  have hK_le : 10 * K ≤ M_g := by
    have h1 : 10 * K = 200 * H * L₂ := by dsimp only [K]; ring
    nlinarith
  have hR_le : 20 * R ≤ M_g := by
    have hL2_ge : 320 * 64 ≤ L₂ := by dsimp only [L₂]; omega
    have hHL : 1 * (320 * 64) ≤ H * L₂ := Nat.mul_le_mul hH hL2_ge
    nlinarith
  have hsq_le : 8 * M_g * (K - 1) * (R - 1) ≤ (4 * M_g / 5) ^ 2 := by
    have h1 : 8 * M_g * (K - 1) * (R - 1) ≤ 8 * M_g * K * R :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
    have h2 : 8 * M_g * K * R = 160 * M_g * (H * L₂ * R) := by dsimp only [K]; ring
    have h3' : 320 * (H * L₂ * R) ≤ M_g := by
      have : 320 * H * L₂ * R = 320 * (H * L₂ * R) := by ring
      omega
    have h4 : 2 * (8 * M_g * K * R) ≤ M_g ^ 2 := by
      calc 2 * (8 * M_g * K * R) = M_g * (320 * (H * L₂ * R)) := by rw [h2]; ring
        _ ≤ M_g * M_g := Nat.mul_le_mul_left M_g h3'
        _ = M_g ^ 2 := (sq M_g).symm
    have hMg_big : 100 ≤ M_g := by omega
    let q : ℕ := 4 * M_g / 5
    have hq : 4 * M_g ≤ 5 * q + 4 := by dsimp only [q]; omega
    have hq5 : 5 * q ≤ 4 * M_g := by dsimp only [q]; omega
    have h25 : 15 * M_g ^ 2 ≤ 25 * q ^ 2 := by nlinarith only [hq, hq5, hMg_big]
    have h6 : 6 * (8 * M_g * K * R) ≤ 3 * M_g ^ 2 := by nlinarith only [h4]
    have hq_eq : 8 * M_g * K * R ≤ q ^ 2 := by
      have : 5 * (8 * M_g * K * R) ≤ 5 * q ^ 2 := by nlinarith only [h6, h25]
      omega
    exact h1.trans hq_eq
  have hsqrt_le : Nat.sqrt (8 * M_g * (K - 1) * (R - 1)) ≤ 4 * M_g / 5 := by
    by_contra hgt; push Not at hgt
    have hs := Nat.le_sqrt.mp (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_eq_add_one] at hs
    rw [sq] at hsq_le
    have hprod_le := hs.trans hsq_le
    have hgt_p : 4 * M_g / 5 * (4 * M_g / 5) < (4 * M_g / 5 + 1) * (4 * M_g / 5 + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    exact absurd hprod_le (not_le_of_gt hgt_p)
  unfold rectZeroBound
  have hMg_pos : 10 ≤ M_g := by omega
  have hsum_kr : K - 1 + 2 * (R - 1) < M_g / 5 := by omega
  have hsum_all : (K - 1) + 2 * (R - 1) + Nat.sqrt (8 * M_g * (K - 1) * (R - 1)) <
      M_g / 5 + 4 * M_g / 5 := by omega
  have hsq_assoc : 8 * (L₁ + 1) * (L₂ + 1) * (K - 1) * (R - 1) =
      8 * M_g * (K - 1) * (R - 1) := by dsimp only [M_g]; ring
  rw [hsq_assoc]
  exact lt_of_lt_of_le hsum_all (by omega)

private lemma det_arch_lt_val_bound {e H R : ℕ} {b r : ℤ}
    (hH : 1 ≤ H) (hR : 64 ≤ R)
    (hR_log : 16 * Real.log (max (e : ℝ) 4) / Real.log 2 ≤ (R : ℝ))
    (hLe : H * (320 * R) < e)
    (hb_lt : b.natAbs < 2 ^ H) (hr_lt : r.natAbs < 2 ^ H)
    (rows : Fin (20 * H * (320 * R) * R) → ℕ × ℕ)
    (hrows : ∀ idx, (rows idx).1 ≤ H * (320 * R) ∧ (rows idx).2 ≤ 320 * R) :
    (twoAdicLaurentMatrix e b r (20 * H * (320 * R)) R rows).det.natAbs <
      2 ^ (3 * (20 * H * (320 * R) * (R - 1)) * (20 * H * (320 * R) * (R - 1) + 1) / 2) := by
  let L₂ := 320 * R
  let L₁ := H * L₂
  let K := 20 * H * L₂
  let M_cnt := K * (R - 1)
  have hL_pos : 1 ≤ L₁ + L₂ * e := by dsimp only [L₁, L₂]; nlinarith
  have harch := twoAdicLaurentMatrix_arch_upper (e := e) (K := K) (R := R) (L₁ := L₁) (L₂ := L₂)
    (H := H) hb_lt hr_lt hL_pos rows hrows
  set detNat := (twoAdicLaurentMatrix e b r K R rows).det.natAbs
  by_contra hge; push Not at hge
  have hdet_pos : 0 < detNat := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hge
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hKR_pos : (0 : ℝ) < (K * R : ℝ) := by
    dsimp only [K, L₂]; positivity
  have hR_r : (64 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hH_r : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hL2_r : (L₂ : ℝ) = 320 * (R : ℝ) := by dsimp only [L₂]; push_cast; ring
  have hL1_r : (L₁ : ℝ) = (H : ℝ) * (L₂ : ℝ) := by dsimp only [L₁]; push_cast; ring
  have hK_r : (K : ℝ) = 20 * (H : ℝ) * (L₂ : ℝ) := by dsimp only [K]; push_cast; ring
  have hRm1_r : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ R)]; simp
  have hMc_r : (M_cnt : ℝ) = (K : ℝ) * ((R : ℝ) - 1) := by
    dsimp only [M_cnt]; push_cast; rw [hRm1_r]
  have hfac_le : ((K * R).factorial : ℝ) ≤ ((K : ℝ) * (R : ℝ)) ^ (K * R) := by
    simpa [Nat.cast_mul] using
      (show ((K * R).factorial : ℝ) ≤ ((K * R : ℕ) : ℝ) ^ (K * R) by
        exact_mod_cast Nat.factorial_le_pow (K * R))
  have hrhs_log : Real.log (detNat : ℝ) ≤
      (K * R : ℝ) * (Real.log (K * R : ℝ) + (K : ℝ) * Real.log (L₁ + L₂ * e : ℝ) +
        (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 9 +
        2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2) := by
    have h1 : (detNat : ℝ) ≤
        ((K * R : ℝ) * ((L₁ + L₂ * e : ℝ) ^ K * (9 : ℝ) ^ (L₁ * (R - 1)) *
          ((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1)))) ^ (K * R) := by
      have hcast : (detNat : ℝ) ≤ ((K * R).factorial : ℝ) *
          ((L₁ + L₂ * e : ℝ) ^ K * (9 : ℝ) ^ (L₁ * (R - 1)) *
            ((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1))) ^ (K * R) := by exact_mod_cast harch
      rw [mul_pow]
      exact hcast.trans (mul_le_mul_of_nonneg_right hfac_le (by positivity))
    have hlog := Real.log_le_log (by exact_mod_cast hdet_pos) h1
    have hlog_pow : Real.log (((K * R : ℝ) * ((L₁ + L₂ * e : ℝ) ^ K * (9 : ℝ) ^ (L₁ * (R - 1)) *
          ((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1)))) ^ (K * R)) =
        (K * R : ℝ) * Real.log ((K * R : ℝ) * ((L₁ + L₂ * e : ℝ) ^ K * (9 : ℝ) ^ (L₁ * (R - 1)) *
          ((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1)))) := by
      rw [Real.log_pow]; push_cast; ring
    rw [hlog_pow] at hlog
    have hlog_prod : Real.log ((K * R : ℝ) * ((L₁ + L₂ * e : ℝ) ^ K * (9 : ℝ) ^ (L₁ * (R - 1)) *
          ((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1)))) =
        Real.log (K * R : ℝ) + (K : ℝ) * Real.log (L₁ + L₂ * e : ℝ) +
          (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 9 +
          2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2 := by
      have hl1 := Real.log_mul (by positivity : ((K : ℝ) * (R : ℝ)) ≠ 0)
        (by positivity : ((L₁ + L₂ * e : ℝ) ^ K * (9 : ℝ) ^ (L₁ * (R - 1)) *
          ((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1))) ≠ 0)
      have hl2 := Real.log_mul (by positivity : ((L₁ + L₂ * e : ℝ) ^ K * (9 : ℝ) ^ (L₁ * (R - 1))) ≠ 0)
        (by positivity : (((2 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1))) ≠ 0)
      have hl3 := Real.log_mul (by positivity : ((L₁ + L₂ * e : ℝ) ^ K) ≠ 0)
        (by positivity : ((9 : ℝ) ^ (L₁ * (R - 1))) ≠ 0)
      rw [hl1, hl2, hl3, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; rw [hRm1_r]; ring
    rw [hlog_prod] at hlog; exact hlog
  have hlhs_log :
      (3 * (M_cnt : ℝ) * (M_cnt : ℝ) / 2) * Real.log 2 ≤ Real.log (detNat : ℝ) := by
    have h2pow : ((2 : ℝ) ^ (3 * M_cnt * (M_cnt + 1) / 2)) ≤ (detNat : ℝ) := by exact_mod_cast hge
    have hlog := Real.log_le_log (by positivity) h2pow
    rw [Real.log_pow] at hlog
    have heven : 2 ∣ 3 * M_cnt * (M_cnt + 1) := by
      rcases Nat.even_or_odd M_cnt with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨3 * k * (M_cnt + 1), by rw [hk]; ring⟩
      · exact ⟨3 * M_cnt * (k + 1), by rw [hk]; ring⟩
    have hdiv_r : ((3 * M_cnt * (M_cnt + 1) / 2 : ℕ) : ℝ) =
        3 * (M_cnt : ℝ) * ((M_cnt : ℝ) + 1) / 2 := by
      have hmul : 2 * (3 * M_cnt * (M_cnt + 1) / 2) = 3 * M_cnt * (M_cnt + 1) :=
        Nat.mul_div_cancel' heven
      have hm_r : 2 * ((3 * M_cnt * (M_cnt + 1) / 2 : ℕ) : ℝ) =
          3 * (M_cnt : ℝ) * ((M_cnt : ℝ) + 1) := by exact_mod_cast hmul
      linarith only [hm_r]
    rw [hdiv_r] at hlog
    have hle : 3 * (M_cnt : ℝ) * (M_cnt : ℝ) / 2 ≤ 3 * (M_cnt : ℝ) * ((M_cnt : ℝ) + 1) / 2 := by
      have : 0 ≤ (M_cnt : ℝ) := Nat.cast_nonneg _
      nlinarith only [this]
    exact (mul_le_mul_of_nonneg_right hle hlog2_pos.le).trans hlog
  set S : ℝ := (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2
  have hR_sub_pos : (0 : ℝ) < (R : ℝ) - 1 := by linarith only [hR_r]
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hdiv_KR : 3 * (M_cnt : ℝ) * (M_cnt : ℝ) / 2 * Real.log 2 ≤
      (K * R : ℝ) * (Real.log (K * R : ℝ) + (K : ℝ) * Real.log (L₁ + L₂ * e : ℝ) +
        (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 9 +
        2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2) := hlhs_log.trans hrhs_log
  have hper_KR : 29 * S ≤
      Real.log (K * R : ℝ) + (K : ℝ) * Real.log (L₁ + L₂ * e : ℝ) +
        (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 9 +
        2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2 := by
    have hdiv : 3 * (M_cnt : ℝ) * (M_cnt : ℝ) / 2 * Real.log 2 / (K * R : ℝ) ≤
        Real.log (K * R : ℝ) + (K : ℝ) * Real.log (L₁ + L₂ * e : ℝ) +
          (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 9 +
          2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2 := by
      rw [div_le_iff₀ hKR_pos]; linarith only [hdiv_KR]
    have hlhs_ge : 29 * S ≤ 3 * (M_cnt : ℝ) * (M_cnt : ℝ) / 2 * Real.log 2 / (K * R : ℝ) := by
      rw [le_div_iff₀ hKR_pos, hMc_r, hK_r]
      dsimp only [S]
      have hrat : 29 * (R : ℝ) ≤ 30 * ((R : ℝ) - 1) := by linarith only [hR_r]
      have hfac_pos : 0 ≤ (H : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((R : ℝ) - 1) * Real.log 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hR_sub_pos.le) hlog2_pos.le
      have hmul_r := mul_le_mul_of_nonneg_right hrat hfac_pos
      have hl : 29 * ((H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2) * (20 * (H : ℝ) * (L₂ : ℝ) * (R : ℝ)) =
          20 * (29 * (R : ℝ) * ((H : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((R : ℝ) - 1) * Real.log 2)) := by ring
      have hr : 3 * (20 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1)) * (20 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1)) / 2 * Real.log 2 =
          20 * (30 * ((R : ℝ) - 1) * ((H : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((R : ℝ) - 1) * Real.log 2)) := by ring
      rw [hl, hr]; exact mul_le_mul_of_nonneg_left hmul_r (by norm_num)
    exact hlhs_ge.trans hdiv
  have ht1 : Real.log (K * R : ℝ) ≤ S := by
    have hsqrt_le : Real.log (K * R : ℝ) ≤ 2 * Real.sqrt (K * R : ℝ) :=
      real_log_le_two_sqrt hKR_pos
    have hKR_val : (K * R : ℝ) = 6400 * (H : ℝ) * (R : ℝ) ^ 2 := by rw [hK_r, hL2_r]; ring
    have hstep : 160 * (R : ℝ) ≤ 320 * ((R : ℝ) - 1) * Real.log 2 := by
      have h1 : (63 : ℝ) * (R : ℝ) ≤ 64 * ((R : ℝ) - 1) := by linarith only [hR_r]
      have h2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [hlog2]
      have h3 : (160 : ℝ) * (R : ℝ) ≤ 320 * (63 / 64 * (R : ℝ)) * 0.69 := by linarith only [hR_r]
      have h4 : (63 / 64 * (R : ℝ)) ≤ (R : ℝ) - 1 := by linarith only [h1]
      calc 160 * (R : ℝ) ≤ 320 * (63 / 64 * (R : ℝ)) * 0.69 := h3
        _ ≤ 320 * ((R : ℝ) - 1) * 0.69 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) (by norm_num)
        _ ≤ 320 * ((R : ℝ) - 1) * Real.log 2 :=
            mul_le_mul_of_nonneg_left h2 (by linarith only [hR_r])
    have hS_ge : 160 * (H : ℝ) * (R : ℝ) ^ 2 ≤ S := by
      calc 160 * (H : ℝ) * (R : ℝ) ^ 2
          = (H : ℝ) * (R : ℝ) * (160 * (R : ℝ)) := by ring
        _ ≤ (H : ℝ) * (R : ℝ) * (320 * ((R : ℝ) - 1) * Real.log 2) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = S := by dsimp only [S]; rw [hL2_r]; ring
    have h160_le : (160 : ℝ) ≤ 160 * (H : ℝ) * (R : ℝ) ^ 2 := by
      have hHR : (1 : ℝ) ≤ (H : ℝ) * (R : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith only [hR_r]
        nlinarith only [hH_r, h1]
      linarith only [hHR]
    have hsq : (2 * Real.sqrt (K * R : ℝ)) ^ 2 ≤ S ^ 2 := by
      calc (2 * Real.sqrt (K * R : ℝ)) ^ 2
          = 4 * (K * R : ℝ) := by rw [mul_pow, Real.sq_sqrt hKR_pos.le]; ring
        _ = (160 * (H : ℝ) * (R : ℝ) ^ 2) * 160 := by rw [hKR_val]; ring
        _ ≤ S * S := mul_le_mul hS_ge (h160_le.trans hS_ge) (by norm_num) hS_pos.le
        _ = S ^ 2 := (sq S).symm
    have hle_S : 2 * Real.sqrt (K * R : ℝ) ≤ S := by
      nlinarith only [hsq, Real.sqrt_nonneg (K * R : ℝ), hS_pos]
    exact hsqrt_le.trans hle_S
  have ht2 : (K : ℝ) * Real.log (L₁ + L₂ * e : ℝ) ≤ 8 * S := by
    have he_pos : (1 : ℝ) ≤ (e : ℝ) := by
      have : 1 ≤ e := by nlinarith only [hH, hR, hLe]
      exact_mod_cast this
    have harg_le : (L₁ + L₂ * e : ℝ) ≤ (321 * (R : ℝ)) * (max (e : ℝ) 4) := by
      have hL1e : (L₁ : ℝ) ≤ (e : ℝ) := by exact_mod_cast hLe.le
      have hmax : (e : ℝ) ≤ max (e : ℝ) 4 := le_max_left (e : ℝ) 4
      rw [hL2_r]
      calc (L₁ : ℝ) + 320 * (R : ℝ) * (e : ℝ)
          ≤ (e : ℝ) + 320 * (R : ℝ) * (e : ℝ) := by linarith only [hL1e]
        _ ≤ (R : ℝ) * (e : ℝ) + 320 * (R : ℝ) * (e : ℝ) := by
            have : (e : ℝ) ≤ (R : ℝ) * (e : ℝ) := by nlinarith only [hR_r, he_pos]
            linarith only [this]
        _ = (321 * (R : ℝ)) * (e : ℝ) := by ring
        _ ≤ (321 * (R : ℝ)) * max (e : ℝ) 4 :=
            mul_le_mul_of_nonneg_left hmax (by linarith only [hR_r])
    have hlog_arg : Real.log (L₁ + L₂ * e : ℝ) ≤
        Real.log (321 * (R : ℝ)) + Real.log (max (e : ℝ) 4) := by
      have := Real.log_le_log (by positivity) harg_le
      rwa [Real.log_mul (by positivity) (by positivity)] at this
    have hlog_321 := log_321_mul_le R hR
    have hlog_e : Real.log (max (e : ℝ) 4) ≤ (R : ℝ) / 16 * Real.log 2 := by
      rw [div_le_iff₀ hlog2_pos] at hR_log; linarith only [hR_log]
    have hcomb : Real.log (L₁ + L₂ * e : ℝ) ≤ (5 / 16 : ℝ) * (R : ℝ) * Real.log 2 := by
      linarith only [hlog_arg, hlog_321, hlog_e]
    have hR_bound : (5 / 16 : ℝ) * (R : ℝ) ≤ (8 / 20 : ℝ) * ((R : ℝ) - 1) := by linarith only [hR_r]
    rw [hK_r]; dsimp only [S]
    calc 20 * (H : ℝ) * (L₂ : ℝ) * Real.log (L₁ + L₂ * e : ℝ)
        ≤ 20 * (H : ℝ) * (L₂ : ℝ) * ((5 / 16 : ℝ) * (R : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ ≤ 20 * (H : ℝ) * (L₂ : ℝ) * (((8 / 20 : ℝ) * ((R : ℝ) - 1)) * Real.log 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR_bound hlog2_pos.le) (by positivity)
      _ = 8 * ((H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2) := by ring
  have ht3 : (L₁ : ℝ) * ((R : ℝ) - 1) * Real.log 9 ≤ 4 * S := by
    have hlog9 : Real.log (9 : ℝ) ≤ 4 * Real.log 2 := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 9) (by norm_num : (9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ))
      rw [Real.log_pow] at this; push_cast at this; exact this
    rw [hL1_r]; dsimp only [S]
    have hp : 0 ≤ (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hR_sub_pos.le
    calc (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 9
        ≤ (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * (4 * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog9 hp
      _ = 4 * ((H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2) := by ring
  have ht4 : 2 * (H : ℝ) * (L₂ : ℝ) * ((R : ℝ) - 1) * Real.log 2 = 2 * S := by
    dsimp only [S]; ring
  linarith only [hper_KR, ht1, ht2, ht3, ht4, hS_pos]

/-! ## 2. Unconditional Effective `2`-Adic Two-Logarithm Theorem (`0` Axioms) -/

/-- **Theorem 1 (`0` Axioms):** Effective unconditional `2`-adic two-logarithm lower bound
`v_2(|3^e * b - r|) ≤ C_2log * H * (log (max e 4))^2` with `C_2log = 94080000`. -/
theorem unconditional_two_adic_two_log_three_pow_mul_sub_bound {e H r : ℕ} {b : ℤ}
    (hb_odd : Odd b) (hr_odd : Odd r) (hH : 1 ≤ H)
    (hb_lt : b.natAbs < 2 ^ H) (hr_lt : r < 2 ^ H)
    (hne : (3 : ℤ) ^ e * b ≠ (r : ℤ)) :
    (padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs : ℝ) ≤
      (C_2log : ℝ) * (H : ℝ) * (Real.log (max e 4 : ℝ)) ^ 2 := by
  have hb0 : b ≠ 0 := by rcases hb_odd with ⟨k, rfl⟩; omega
  have hr0 : r ≠ 0 := by rcases hr_odd with ⟨k, rfl⟩; omega
  have hL1 : (1 : ℝ) < Real.log (max e 4 : ℝ) := log_max_e_four_gt_one e
  have hH_r : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hC_r : (C_2log : ℝ) = 94080000 := by unfold C_2log; norm_num
  set R : ℕ := max 64 (Nat.ceil (16 * Real.log (max e 4 : ℝ) / Real.log 2))
  have hR64 : 64 ≤ R := le_max_left _ _
  have hR_log : 16 * Real.log (max (e : ℝ) 4) / Real.log 2 ≤ (R : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [R]; exact_mod_cast le_max_right 64 _)
  have hR_up : (R : ℝ) ≤ 70 * Real.log (max (e : ℝ) 4) := R_param_upper
  let L₂ : ℕ := 320 * R
  let L₁ : ℕ := H * L₂
  let K : ℕ := 20 * H * L₂
  by_cases hLe : L₁ < e
  · by_cases hinj : Function.Injective
        (fun ab : ℕ × ℕ => (9 : ℚ) ^ ab.1 * (((r : ℚ) ^ 2) / ((b : ℚ) ^ 2)) ^ ab.2)
    · have hgrid := rectZeroBound_param_lt hH hR64
      obtain ⟨rows, hrows, hdet_ne⟩ := exists_nonvanishing_twoAdic_minor (e := e) (K := K) (R := R)
        (L₁ := L₁) (L₂ := L₂) (b := b) (r := (r : ℤ)) hb0 (by exact_mod_cast hr0)
        hLe (by dsimp only [K, L₂]; nlinarith only [hH, hR64]) (by omega) hinj hgrid
      let M_cnt : ℕ := K * (R - 1)
      have hv_lt : padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs < 3 * M_cnt := by
        by_contra hge; push Not at hge
        have hdvd : (2 : ℤ) ^ (3 * M_cnt) ∣ ((3 : ℤ) ^ e * b - (r : ℤ)) := by
          have hn : 2 ^ (3 * M_cnt) ∣ ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs :=
            (Nat.pow_dvd_pow 2 hge).trans (pow_two_padicValNat_dvd _)
          exact Int.natCast_dvd.mpr (by simpa using hn)
        have hv_lo := twoAdicLaurentMatrix_val_lower (e := e) (K := K) (R := R)
          (E := 3 * M_cnt) hb_odd (by exact_mod_cast hr_odd)
          (by dsimp only [K, L₂]; nlinarith only [hH, hR64]) (by omega) le_rfl hdvd rows hdet_ne
        have hdet_pos : 0 < (twoAdicLaurentMatrix e b (r : ℤ) K R rows).det.natAbs :=
          Int.natAbs_pos.mpr hdet_ne
        have hdvd_det : 2 ^ (3 * M_cnt * (M_cnt + 1) / 2) ∣
            (twoAdicLaurentMatrix e b (r : ℤ) K R rows).det.natAbs :=
          (Nat.pow_dvd_pow 2 hv_lo).trans (pow_two_padicValNat_dvd _)
        have hle_det := Nat.le_of_dvd hdet_pos hdvd_det
        have hlt_det := det_arch_lt_val_bound hH hR64 hR_log hLe hb_lt
          (by rw [Int.natAbs_natCast]; exact hr_lt) rows hrows
        exact absurd hle_det (not_le_of_gt hlt_det)
      have hv_r : (padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs : ℝ) ≤
          19200 * (H : ℝ) * (R : ℝ) ^ 2 := by
        have hn : padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs ≤ 19200 * H * R ^ 2 := by
          calc _ ≤ 3 * M_cnt := hv_lt.le
            _ ≤ 3 * (K * R) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left K (Nat.sub_le R 1))
            _ = 19200 * H * R ^ 2 := by dsimp only [K, L₂]; ring
        exact_mod_cast hn
      have hR_sq : (R : ℝ) ^ 2 ≤ (70 * Real.log (max (e : ℝ) 4)) ^ 2 := by nlinarith
      calc (padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs : ℝ)
          ≤ 19200 * (H : ℝ) * (R : ℝ) ^ 2 := hv_r
        _ ≤ 19200 * (H : ℝ) * (70 * Real.log (max (e : ℝ) 4)) ^ 2 :=
            mul_le_mul_of_nonneg_left hR_sq (by positivity)
        _ = (C_2log : ℝ) * (H : ℝ) * (Real.log (max (e : ℝ) 4)) ^ 2 := by rw [hC_r]; ring
    · have hcases := mult_dep_nine_sq_ratio_implies_pow_three hb0 (by omega : 1 ≤ r) hinj
      have hv_dep := padicValNat_two_three_pow_mul_sub_of_dep hb_odd hr_odd hne hcases
      have hb_log : Nat.log 2 b.natAbs ≤ H := by
        have := Nat.log_mono_right (b := 2) hb_lt.le
        rwa [Nat.log_pow (by decide : 1 < 2)] at this
      have hr_log : Nat.log 2 r ≤ H := by
        have := Nat.log_mono_right (b := 2) hr_lt.le
        rwa [Nat.log_pow (by decide : 1 < 2)] at this
      have hv_tight : (padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs : ℝ) ≤
          2 + Real.log (e + H + 1 : ℝ) / Real.log 2 := by
        have hpos_arg : 1 ≤ e + max (Nat.log 2 b.natAbs) (Nat.log 2 r) + 1 := by omega
        have hpow_le : 2 ^ Nat.log 2 (e + max (Nat.log 2 b.natAbs) (Nat.log 2 r) + 1) ≤
            e + H + 1 := (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
        have hlr := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ _)
          (by exact_mod_cast hpow_le : (2 : ℝ) ^ _ ≤ (e + H + 1 : ℝ))
        rw [Real.log_pow] at hlr
        have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hlog_le : (Nat.log 2 (e + max (Nat.log 2 b.natAbs) (Nat.log 2 r) + 1) : ℝ) ≤
            Real.log (e + H + 1 : ℝ) / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hlr
        have hvc : (padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs : ℝ) ≤
            2 + (Nat.log 2 (e + max (Nat.log 2 b.natAbs) (Nat.log 2 r) + 1) : ℝ) := by
          exact_mod_cast hv_dep
        linarith
      have harg_bd : (e + H + 1 : ℝ) ≤ (2 : ℝ) ^ H * (max (e : ℝ) 4) := by
        have h1 : (H : ℝ) + 1 ≤ (2 : ℝ) ^ H := by
          exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
        have h2 : (e : ℝ) ≤ max (e : ℝ) 4 := le_max_left (e : ℝ) 4
        have h3 : (1 : ℝ) ≤ max (e : ℝ) 4 := by
          have : (4 : ℝ) ≤ max (e : ℝ) 4 := le_max_right _ _; linarith
        have h4 : (2 : ℝ) ≤ (2 : ℝ) ^ H := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hH
        have h5 : (2 : ℝ) ^ H * max (e : ℝ) 4 =
            ((2 : ℝ) ^ H - 1) * max (e : ℝ) 4 + max (e : ℝ) 4 := by ring
        have hmax4 : (4 : ℝ) ≤ max (e : ℝ) 4 := le_max_right _ _
        have h6 : (H : ℝ) + 1 ≤ ((2 : ℝ) ^ H - 1) * max (e : ℝ) 4 := by nlinarith only [h1, h4, hmax4]
        nlinarith only [h2, h5, h6]
      have hlog_split : Real.log (e + H + 1 : ℝ) ≤
          (H : ℝ) * Real.log 2 + Real.log (max (e : ℝ) 4) := by
        have := Real.log_le_log (by positivity) harg_bd
        rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hlog_div : Real.log (e + H + 1 : ℝ) / Real.log 2 ≤
          (H : ℝ) + 2 * Real.log (max (e : ℝ) 4) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hLsq : (1 : ℝ) ≤ (Real.log (max (e : ℝ) 4)) ^ 2 := by nlinarith
      have hLL : Real.log (max (e : ℝ) 4) ≤ (Real.log (max (e : ℝ) 4)) ^ 2 := by nlinarith
      have hlin_bd : 2 + (H : ℝ) + 2 * Real.log (max (e : ℝ) 4) ≤
          5 * (H : ℝ) * (Real.log (max (e : ℝ) 4)) ^ 2 := by nlinarith
      have h5C : 5 * (H : ℝ) * (Real.log (max (e : ℝ) 4)) ^ 2 ≤
          (C_2log : ℝ) * (H : ℝ) * (Real.log (max (e : ℝ) 4)) ^ 2 := by
        rw [hC_r]; nlinarith
      linarith
  · have hv_sm := padicValNat_two_three_pow_mul_sub_small_e hb_lt hr_lt hne
    have hsm_r : (padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs : ℝ) ≤
        642 * (H : ℝ) * (R : ℝ) := by
      have hn : padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs ≤ 642 * H * R := by
        dsimp only [L₁, L₂] at hLe; nlinarith
      exact_mod_cast hn
    have hLL : Real.log (max (e : ℝ) 4) ≤ (Real.log (max (e : ℝ) 4)) ^ 2 := by nlinarith
    calc (padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs : ℝ)
        ≤ 642 * (H : ℝ) * (R : ℝ) := hsm_r
      _ ≤ 642 * (H : ℝ) * (70 * Real.log (max (e : ℝ) 4)) :=
          mul_le_mul_of_nonneg_left hR_up (by positivity)
      _ ≤ 642 * (H : ℝ) * (70 * (Real.log (max (e : ℝ) 4)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLL (by norm_num)) (by positivity)
      _ ≤ (C_2log : ℝ) * (H : ℝ) * (Real.log (max (e : ℝ) 4)) ^ 2 := by
          rw [hC_r]; nlinarith

/-- **Run-Pair Transition Cap (`0` Axioms):**
Every odd run-pair transition `3^u * q + (2^r - 1)` obeys the unconditional effective
`2`-adic two-logarithm upper bound. -/
theorem unconditional_two_adic_two_log_run_pair_cap {u r H : ℕ} {q : ℕ}
    (hq_odd : Odd q) (hH : 1 ≤ H) (hq_lt : q < 2 ^ H) (hr_le : r ≤ H) :
    (padicValNat 2 (3 ^ u * q + (2 ^ r - 1)) : ℝ) ≤
      (C_2log : ℝ) * (H : ℝ) * (Real.log (max u 4 : ℝ)) ^ 2 := by
  have hr_ne : 2 ^ r - 1 ≠ 0 → Odd (2 ^ r - 1) := fun hne => by
    have hr1 : 1 ≤ r := by
      by_contra h0; push Not at h0
      have : r = 0 := by omega
      subst this; exact hne (by decide)
    have hev : Even (2 ^ r) := ⟨2 ^ (r - 1), by
      have : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', show r - 1 + 1 = r by omega]
      omega⟩
    rcases hev with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  by_cases hr0 : r = 0
  · subst hr0
    have hodd : Odd (3 ^ u * q) := (Odd.pow (by decide : Odd 3)).mul hq_odd
    simp only [pow_zero, Nat.sub_self, add_zero]
    have hv0 : padicValNat 2 (3 ^ u * q) = 0 := padicValNat_two_odd_eq_zero hodd
    rw [hv0]; simp only [Nat.cast_zero]; positivity
  · have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h2r_lt : 2 ^ r - 1 < 2 ^ H := by
      have : 2 ^ r ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) hr_le
      omega
    have hsub : ((3 : ℤ) ^ u * (-(q : ℤ)) - ((2 ^ r - 1 : ℕ) : ℤ)).natAbs =
        3 ^ u * q + (2 ^ r - 1) := by
      have : (3 : ℤ) ^ u * (-(q : ℤ)) - ((2 ^ r - 1 : ℕ) : ℤ) =
          - ((3 ^ u * q + (2 ^ r - 1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
    have hne : (3 : ℤ) ^ u * (-(q : ℤ)) ≠ ((2 ^ r - 1 : ℕ) : ℤ) := by
      intro heq
      have h0 : 3 ^ u * q + (2 ^ r - 1) = 0 := by
        rw [← hsub, heq, sub_self, Int.natAbs_zero]
      have : 1 ≤ 3 ^ u * q := by
        have hqp : 1 ≤ q := by rcases hq_odd with ⟨k, rfl⟩; omega
        nlinarith [Nat.one_le_pow u 3 (by decide)]
      omega
    have hbd := unconditional_two_adic_two_log_three_pow_mul_sub_bound (e := u) (H := H)
      (r := 2 ^ r - 1) (b := -(q : ℤ)) (Odd.neg (by exact_mod_cast hq_odd))
      (hr_ne (by
        have : 2 ≤ 2 ^ r := Nat.le_self_pow hr0 2
        omega)) hH (by simpa [Int.natAbs_neg, Int.natAbs_natCast] using hq_lt) h2r_lt hne
    rwa [hsub] at hbd

end

end CollatzAnalytic.TwoAdicTwoLogTheoremBase

/- APAF Bioinformatics | TwoAdicTwoLogTheoremBase.lean | Approved | 2026-12-20 -/
