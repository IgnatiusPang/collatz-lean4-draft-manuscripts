/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.TwistedProposition117
import CollatzSynthesis.StationaryL2PolyBound
import CollatzSynthesis.SuperOrliczStepDecay

/-!
# `CollatzSynthesis.DoubleExpStationaryLp`

Tracks the double-exponential bound `exp(exp(c₀ * A))` from
`CollatzAnalytic.tao_twisted_proposition_1_17_double_exp` through:
1. `twisted_liftDiffC_l1_double_exp_decay` (`exp(exp(c₁ * p_deg)) / (j + 1)^p_deg`)
2. `stationary_lp_uniform_double_exp` (`≤ exp(exp(c₂ / (2 - q₁)))` uniformly in `s ≥ 1`)
3. `unconditional_stationary_lp_double_exp` & `unconditional_stationary_lp_uniform_bound`
   (unconditional corollaries using `tao_twisted_proposition_1_17_double_exp`).
-/

namespace CollatzSynthesis.Tier3BClosure

open scoped BigOperators Classical
open Complex Real CollatzLean CollatzAnalytic CollatzSynthesis

noncomputable section

/-! ## 1. Elementary Double-Exponential & `poly * r^n` Calculus Helpers -/

lemma de_poly_mul_geom_bound (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (p_deg n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ p_deg * r ^ n ≤ (2 * (1 + (p_deg : ℝ) / (1 - r))) ^ p_deg := by
  let μ : ℝ := 1 - r
  have hμ : 0 < μ := sub_pos.mpr hr1
  by_cases hp0 : p_deg = 0
  · subst hp0; simp [pow_le_one₀ hr0.le hr1.le]
  · have hp1 : 1 ≤ p_deg := Nat.pos_of_ne_zero hp0
    have hp_pos : (0 : ℝ) < (p_deg : ℝ) := by exact_mod_cast hp1
    by_cases hn0 : n = 0
    · subst hn0
      have hge1 : (1 : ℝ) ≤ 2 * (1 + (p_deg : ℝ) / μ) := by
        have : 0 ≤ (p_deg : ℝ) / μ := by positivity
        linarith
      simpa using one_le_pow₀ hge1 (n := p_deg)
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hr_exp : r ≤ Real.exp (-μ) := by
        linarith [Real.add_one_le_exp (-μ), show (-μ) + 1 = r by dsimp [μ]; ring]
      have hrn_exp : r ^ n ≤ Real.exp (-(μ * (n : ℝ))) := by
        calc r ^ n ≤ (Real.exp (-μ)) ^ n := pow_le_pow_left₀ hr0.le hr_exp n
          _ = Real.exp ((n : ℝ) * (-μ)) := (Real.exp_nat_mul (-μ) n).symm
          _ = Real.exp (-(μ * (n : ℝ))) := by congr 1; ring
      have hlin_exp : (μ * (n : ℝ) / (p_deg : ℝ)) ≤ Real.exp (μ * (n : ℝ) / (p_deg : ℝ)) := by
        linarith [Real.add_one_le_exp (μ * (n : ℝ) / (p_deg : ℝ))]
      have hpow_exp : (μ * (n : ℝ) / (p_deg : ℝ)) ^ p_deg ≤ Real.exp (μ * (n : ℝ)) := by
        calc (μ * (n : ℝ) / (p_deg : ℝ)) ^ p_deg
            ≤ (Real.exp (μ * (n : ℝ) / (p_deg : ℝ))) ^ p_deg :=
              pow_le_pow_left₀ (by positivity) hlin_exp p_deg
          _ = Real.exp ((p_deg : ℝ) * (μ * (n : ℝ) / (p_deg : ℝ))) :=
              (Real.exp_nat_mul _ p_deg).symm
          _ = Real.exp (μ * (n : ℝ)) := by congr 1; field_simp [hp_pos.ne']
      have hn_r_le : (n : ℝ) ^ p_deg * r ^ n ≤ ((p_deg : ℝ) / μ) ^ p_deg := by
        have hmul := mul_le_mul hpow_exp hrn_exp (by positivity) (Real.exp_nonneg _)
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        have hrew : (μ * (n : ℝ) / (p_deg : ℝ)) ^ p_deg = (μ / (p_deg : ℝ)) ^ p_deg * (n : ℝ) ^ p_deg := by
          rw [← mul_pow]; congr 1; ring
        rw [hrew, mul_assoc] at hmul
        have hdiv : (n : ℝ) ^ p_deg * r ^ n ≤ 1 / (μ / (p_deg : ℝ)) ^ p_deg :=
          (le_div_iff₀' (by positivity)).mpr hmul
        refine hdiv.trans_eq ?_
        rw [one_div, ← inv_pow, inv_div]
      have hn1_2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
      calc ((n + 1 : ℕ) : ℝ) ^ p_deg * r ^ n
          ≤ (2 * (n : ℝ)) ^ p_deg * r ^ n :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn1_2n p_deg) (by positivity)
        _ = (2 : ℝ) ^ p_deg * ((n : ℝ) ^ p_deg * r ^ n) := by rw [mul_pow]; ring
        _ ≤ (2 : ℝ) ^ p_deg * ((p_deg : ℝ) / μ) ^ p_deg :=
            mul_le_mul_of_nonneg_left hn_r_le (by positivity)
        _ = (2 * ((p_deg : ℝ) / μ)) ^ p_deg := (mul_pow _ _ _).symm
        _ ≤ (2 * (1 + (p_deg : ℝ) / μ)) ^ p_deg :=
            pow_le_pow_left₀ (by positivity) (by linarith) p_deg

lemma de_two_mul_exp_le {u : ℝ} (hu : 0 ≤ u) :
    2 * Real.exp (Real.exp u) ≤ Real.exp (Real.exp (u + 1)) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_add : 1 + Real.exp u ≤ Real.exp (u + 1) := by
    rw [Real.exp_add]
    have hmul : 2 * Real.exp u ≤ Real.exp u * Real.exp 1 :=
      (mul_le_mul_of_nonneg_right h2e (Real.exp_nonneg u)).trans_eq (mul_comm _ _)
    linarith [Real.one_le_exp hu]
  calc 2 * Real.exp (Real.exp u)
      ≤ Real.exp 1 * Real.exp (Real.exp u) :=
        mul_le_mul_of_nonneg_right h2e (Real.exp_nonneg _)
    _ = Real.exp (1 + Real.exp u) := (Real.exp_add 1 _).symm
    _ ≤ Real.exp (Real.exp (u + 1)) := Real.exp_le_exp.mpr hexp_add

lemma de_add_le {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    Real.exp (Real.exp a) + Real.exp (Real.exp b) ≤ Real.exp (Real.exp (max a b + 1)) := by
  have hmax_nn : 0 ≤ max a b := le_trans ha (le_max_left a b)
  calc Real.exp (Real.exp a) + Real.exp (Real.exp b)
      ≤ Real.exp (Real.exp (max a b)) + Real.exp (Real.exp (max a b)) :=
        add_le_add (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left a b)))
          (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_right a b)))
    _ = 2 * Real.exp (Real.exp (max a b)) := by ring
    _ ≤ Real.exp (Real.exp (max a b + 1)) := de_two_mul_exp_le hmax_nn

lemma de_mul_le {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    Real.exp (Real.exp a) * Real.exp (Real.exp b) ≤ Real.exp (Real.exp (max a b + 1)) := by
  have hsum : Real.exp a + Real.exp b ≤ 2 * Real.exp (max a b) := by
    have h1 := Real.exp_le_exp.mpr (le_max_left a b)
    have h2 := Real.exp_le_exp.mpr (le_max_right a b)
    linarith
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc Real.exp (Real.exp a) * Real.exp (Real.exp b)
      = Real.exp (Real.exp a + Real.exp b) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 * Real.exp (max a b)) := Real.exp_le_exp.mpr hsum
    _ ≤ Real.exp (Real.exp 1 * Real.exp (max a b)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2e (Real.exp_nonneg _))
    _ = Real.exp (Real.exp (max a b + 1)) := by rw [← Real.exp_add, add_comm 1 (max a b)]

lemma de_coeff_mul_p_pow_le {M : ℝ} (hM1 : 1 ≤ M) (p_deg : ℕ) (hp1 : 1 ≤ p_deg) :
    (M * (p_deg : ℝ)) ^ p_deg ≤ Real.exp (Real.exp ((M + 2) * (p_deg : ℝ))) := by
  have hp_ge1 : (1 : ℝ) ≤ (p_deg : ℝ) := by exact_mod_cast hp1
  have hM_e : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
  have hp_e : (p_deg : ℝ) ≤ Real.exp (p_deg : ℝ) := by linarith [Real.add_one_le_exp (p_deg : ℝ)]
  have hMp_e : M + (p_deg : ℝ) ≤ Real.exp (M + (p_deg : ℝ)) := by
    linarith [Real.add_one_le_exp (M + (p_deg : ℝ))]
  have hlin : M + 2 * (p_deg : ℝ) ≤ (M + 2) * (p_deg : ℝ) := by nlinarith
  calc (M * (p_deg : ℝ)) ^ p_deg
      ≤ (Real.exp M * Real.exp (p_deg : ℝ)) ^ p_deg :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul hM_e hp_e (by positivity) (by positivity)) p_deg
    _ = (Real.exp (M + (p_deg : ℝ))) ^ p_deg := by rw [← Real.exp_add]
    _ = Real.exp ((p_deg : ℝ) * (M + (p_deg : ℝ))) := (Real.exp_nat_mul _ p_deg).symm
    _ ≤ Real.exp (Real.exp (p_deg : ℝ) * Real.exp (M + (p_deg : ℝ))) :=
        Real.exp_le_exp.mpr (mul_le_mul hp_e hMp_e (by positivity) (by positivity))
    _ = Real.exp (Real.exp (M + 2 * (p_deg : ℝ))) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (Real.exp ((M + 2) * (p_deg : ℝ))) := Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hlin)

lemma de_const_pow_le {B : ℝ} (hB1 : 1 ≤ B) (p_deg : ℕ) (hp1 : 1 ≤ p_deg) :
    B ^ p_deg ≤ Real.exp (Real.exp ((B + 2) * (p_deg : ℝ))) := by
  have hp_ge1 : (1 : ℝ) ≤ (p_deg : ℝ) := by exact_mod_cast hp1
  exact (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hp_ge1) p_deg).trans
    (de_coeff_mul_p_pow_le hB1 p_deg hp1)

lemma de_const_le_self {B : ℝ} (_hB0 : 0 ≤ B) :
    B ≤ Real.exp (Real.exp B) := by
  have h1 : B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
  exact h1.trans (by linarith [Real.add_one_le_exp (Real.exp B)])

lemma de_mul_const_le {K u : ℝ} (hK : 1 ≤ K) (hu : 0 ≤ u) :
    K * Real.exp (Real.exp u) ≤ Real.exp (Real.exp (u + K + 1)) := by
  have hKe : K ≤ Real.exp (Real.exp K) := de_const_le_self (by positivity)
  have hmax : max K u + 1 ≤ u + K + 1 := by
    rcases max_cases K u with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  calc K * Real.exp (Real.exp u)
      ≤ Real.exp (Real.exp K) * Real.exp (Real.exp u) :=
        mul_le_mul_of_nonneg_right hKe (Real.exp_nonneg _)
    _ ≤ Real.exp (Real.exp (max K u + 1)) := de_mul_le (by positivity) hu
    _ ≤ Real.exp (Real.exp (u + K + 1)) := Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hmax)

lemma de_mono {a b : ℝ} (hab : a ≤ b) : Real.exp (Real.exp a) ≤ Real.exp (Real.exp b) :=
  Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hab)

/-! ## 2. Double-Exponential Twisted `liftDiffC` Step Decay -/

private lemma de_chi_term_bound (p_deg : ℕ) (hp1 : 1 ≤ p_deg)
    (c₀ M_base C_dec C_exp1 C_exp2 : ℝ)
    (hc0 : 0 ≤ c₀) (hMb9c : 9 * c₀ ≤ M_base) (hMb_big : (40 : ℝ) ^ 9 + 200 ≤ M_base)
    (_hCdec_nn : 0 ≤ C_dec) (_hCe1_nn : 0 ≤ C_exp1) (_hCe2_nn : 0 ≤ C_exp2)
    (hCdec : C_dec ≤ Real.exp (Real.exp (c₀ * ((4 * p_deg + 5 : ℕ) : ℝ))))
    (hCe1 : C_exp1 ≤ Real.exp (Real.exp (40 * (p_deg : ℝ))))
    (hCe2 : C_exp2 ≤ Real.exp (Real.exp (54 * (p_deg : ℝ)))) :
    let A : ℕ := 4 * p_deg + 5
    max (2 * (60 : ℝ) ^ p_deg) ((40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec +
      (2 + 2 * (8 : ℝ) ^ p_deg * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2)) ≤
      Real.exp (Real.exp ((M_base + 5) * (p_deg : ℝ))) := by
  intro A
  have hp_ge1 : (1 : ℝ) ≤ (p_deg : ℝ) := by exact_mod_cast hp1
  have hMb_pos : 0 ≤ M_base := le_trans (by positivity) hMb_big
  have hCdec_le : C_dec ≤ Real.exp (Real.exp (M_base * (p_deg : ℝ))) := by
    refine hCdec.trans (de_mono ?_)
    have hA9 : ((4 * p_deg + 5 : ℕ) : ℝ) ≤ 9 * (p_deg : ℝ) := by push_cast; linarith
    calc c₀ * ((4 * p_deg + 5 : ℕ) : ℝ) ≤ c₀ * (9 * (p_deg : ℝ)) :=
          mul_le_mul_of_nonneg_left hA9 hc0
      _ = (9 * c₀) * (p_deg : ℝ) := by ring
      _ ≤ M_base * (p_deg : ℝ) := mul_le_mul_of_nonneg_right hMb9c (by positivity)
  have h40A : (40 : ℝ) ^ A ≤ Real.exp (Real.exp (M_base * (p_deg : ℝ))) := by
    have hA_le : A ≤ 9 * p_deg := by omega
    have h40_2 : (40 : ℝ) ^ 9 + 2 ≤ M_base := by linarith
    calc (40 : ℝ) ^ A ≤ (40 : ℝ) ^ (9 * p_deg) := pow_le_pow_right₀ (by norm_num) hA_le
      _ = ((40 : ℝ) ^ 9) ^ p_deg := by rw [pow_mul]
      _ ≤ Real.exp (Real.exp (((40 : ℝ) ^ 9 + 2) * (p_deg : ℝ))) :=
          de_const_pow_le (B := (40 : ℝ) ^ 9) (by norm_num) p_deg hp1
      _ ≤ Real.exp (Real.exp (M_base * (p_deg : ℝ))) :=
          de_mono (mul_le_mul_of_nonneg_right h40_2 (by positivity))
  have h4pow : (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 ≤ Real.exp (Real.exp (M_base * (p_deg : ℝ))) := by
    have h16_4 : (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 ≤ ((4 : ℝ) ^ 8) ^ p_deg := by
      have hexp : 3 * (p_deg + 1) + 2 ≤ 8 * p_deg := by omega
      calc (4 : ℝ) ^ (3 * (p_deg + 1)) * 16
          = (4 : ℝ) ^ (3 * (p_deg + 1) + 2) := by rw [pow_add]; norm_num
        _ ≤ (4 : ℝ) ^ (8 * p_deg) := pow_le_pow_right₀ (by norm_num) hexp
        _ = ((4 : ℝ) ^ 8) ^ p_deg := by rw [pow_mul]
    have hM8 : (4 : ℝ) ^ 8 + 2 ≤ M_base := by linarith [show (4 : ℝ) ^ 8 + 2 ≤ (40 : ℝ) ^ 9 + 200 by norm_num]
    exact h16_4.trans ((de_const_pow_le (B := (4 : ℝ) ^ 8) (by norm_num) p_deg hp1).trans
      (de_mono (mul_le_mul_of_nonneg_right hM8 (by positivity))))
  have hMb122 : 122 ≤ M_base := by linarith [show (122 : ℝ) ≤ (40 : ℝ) ^ 9 + 200 by norm_num]
  have hgood_bd : (40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec ≤
      Real.exp (Real.exp (M_base * (p_deg : ℝ) + 2)) := by
    have h1 : (40 : ℝ) ^ A * ((4 : ℝ) ^ (3 * (p_deg + 1)) * 16) ≤
        Real.exp (Real.exp (M_base * (p_deg : ℝ) + 1)) := by
      calc _ ≤ Real.exp (Real.exp (M_base * (p_deg : ℝ))) * Real.exp (Real.exp (M_base * (p_deg : ℝ))) :=
            mul_le_mul h40A h4pow (by positivity) (by positivity)
        _ ≤ Real.exp (Real.exp (max (M_base * (p_deg : ℝ)) (M_base * (p_deg : ℝ)) + 1)) :=
            de_mul_le (by positivity) (by positivity)
        _ = Real.exp (Real.exp (M_base * (p_deg : ℝ) + 1)) := by simp only [max_self]
    have h2 : (40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec ≤
        Real.exp (Real.exp (M_base * (p_deg : ℝ) + 1)) * Real.exp (Real.exp (M_base * (p_deg : ℝ))) := by
      rw [mul_assoc ((40 : ℝ) ^ A)]; exact mul_le_mul h1 hCdec_le _hCdec_nn (by positivity)
    refine h2.trans ((de_mul_le (by positivity) (by positivity)).trans (de_mono ?_))
    rw [max_eq_left (by linarith)]; linarith
  have hterm60 : 2 * (60 : ℝ) ^ p_deg ≤ Real.exp (Real.exp (M_base * (p_deg : ℝ) + 1)) := by
    have h60 : (60 : ℝ) ^ p_deg ≤ Real.exp (Real.exp (62 * (p_deg : ℝ))) :=
      (de_const_pow_le (B := 60) (by norm_num) p_deg hp1).trans (de_mono (by linarith))
    calc 2 * (60 : ℝ) ^ p_deg ≤ 2 * Real.exp (Real.exp (62 * (p_deg : ℝ))) :=
          mul_le_mul_of_nonneg_left h60 (by norm_num)
      _ ≤ Real.exp (Real.exp (62 * (p_deg : ℝ) + 1)) := de_two_mul_exp_le (by positivity)
      _ ≤ Real.exp (Real.exp (M_base * (p_deg : ℝ) + 1)) := de_mono (by nlinarith)
  have hbad_bd : 2 + 2 * (8 : ℝ) ^ p_deg * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2 ≤
      Real.exp (Real.exp (M_base * (p_deg : ℝ) + 3)) := by
    have h10e : 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2 ≤
        Real.exp (Real.exp (M_base * (p_deg : ℝ) + 2)) := by
      have h54_4 : 2 * (5 / 4 : ℝ) ^ 4 ≤ (10 : ℝ) ^ p_deg := by
        have h5 : (2 : ℝ) * (5 / 4 : ℝ) ^ 4 ≤ 10 := by norm_num
        exact h5.trans (le_self_pow₀ (by norm_num) (by omega))
      have h10_2 : (10 : ℝ) ^ (2 * p_deg) ≤ Real.exp (Real.exp (M_base * (p_deg : ℝ))) := by
        calc (10 : ℝ) ^ (2 * p_deg) = (100 : ℝ) ^ p_deg := by rw [pow_mul]; norm_num
          _ ≤ Real.exp (Real.exp ((100 + 2 : ℝ) * (p_deg : ℝ))) :=
              de_const_pow_le (B := 100) (by norm_num) p_deg hp1
          _ ≤ Real.exp (Real.exp (M_base * (p_deg : ℝ))) := de_mono (by nlinarith)
      have hm1 : (2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg) * C_exp2 ≤
          Real.exp (Real.exp (M_base * (p_deg : ℝ))) * Real.exp (Real.exp (M_base * (p_deg : ℝ))) := by
        refine mul_le_mul ?_ (hCe2.trans (de_mono (by nlinarith))) _hCe2_nn (by positivity)
        calc 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg
            ≤ (10 : ℝ) ^ p_deg * (10 : ℝ) ^ p_deg := mul_le_mul_of_nonneg_right h54_4 (by positivity)
          _ = (10 : ℝ) ^ (2 * p_deg) := by rw [← pow_add]; congr 1; ring
          _ ≤ Real.exp (Real.exp (M_base * (p_deg : ℝ))) := h10_2
      calc 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2
          ≤ Real.exp (Real.exp (M_base * (p_deg : ℝ) + 1)) :=
            hm1.trans ((de_mul_le (by positivity) (by positivity)).trans_eq (by simp only [max_self]))
        _ ≤ Real.exp (Real.exp (M_base * (p_deg : ℝ) + 2)) := de_mono (by linarith)
    have h2_le : (2 : ℝ) ≤ Real.exp (Real.exp (M_base * (p_deg : ℝ) + 1)) := by
      have : (2 : ℝ) ≤ 2 * (60 : ℝ) ^ p_deg := by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 60) (n := p_deg)]
      exact this.trans hterm60
    have h12 : 2 + 2 * (8 : ℝ) ^ p_deg * C_exp1 ≤ Real.exp (Real.exp (M_base * (p_deg : ℝ) + 2)) := by
      have h8c : 2 * (8 : ℝ) ^ p_deg * C_exp1 ≤ Real.exp (Real.exp (40 * (p_deg : ℝ) + 2)) := by
        have h8p : (8 : ℝ) ^ p_deg ≤ Real.exp (Real.exp (40 * (p_deg : ℝ))) :=
          (de_const_pow_le (B := 8) (by norm_num) p_deg hp1).trans (de_mono (by nlinarith))
        have hm : (8 : ℝ) ^ p_deg * C_exp1 ≤ Real.exp (Real.exp (40 * (p_deg : ℝ) + 1)) :=
          (mul_le_mul h8p hCe1 _hCe1_nn (by positivity)).trans
            ((de_mul_le (by positivity) (by positivity)).trans_eq (by simp only [max_self]))
        calc 2 * (8 : ℝ) ^ p_deg * C_exp1 = 2 * ((8 : ℝ) ^ p_deg * C_exp1) := by ring
          _ ≤ 2 * Real.exp (Real.exp (40 * (p_deg : ℝ) + 1)) := mul_le_mul_of_nonneg_left hm (by norm_num)
          _ ≤ Real.exp (Real.exp (40 * (p_deg : ℝ) + 1 + 1)) := de_two_mul_exp_le (by positivity)
          _ ≤ Real.exp (Real.exp (40 * (p_deg : ℝ) + 2)) := de_mono (by linarith)
      have hle_m : Real.exp (Real.exp (40 * (p_deg : ℝ) + 2)) ≤
          Real.exp (Real.exp (M_base * (p_deg : ℝ) + 1)) := de_mono (by nlinarith)
      exact (add_le_add h2_le (h8c.trans hle_m)).trans
        ((de_add_le (by positivity) (by positivity)).trans (de_mono (by simp only [max_self]; linarith)))
    exact (add_le_add h12 h10e).trans
      ((de_add_le (by positivity) (by positivity)).trans (de_mono (by simp only [max_self]; linarith)))
  have hchi : (40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec +
      (2 + 2 * (8 : ℝ) ^ p_deg * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2) ≤
      Real.exp (Real.exp (M_base * (p_deg : ℝ) + 4)) := by
    have hgood3 := hgood_bd.trans (de_mono (by linarith : M_base * (p_deg : ℝ) + 2 ≤ M_base * (p_deg : ℝ) + 3))
    exact (add_le_add hgood3 hbad_bd).trans
      ((de_add_le (by positivity) (by positivity)).trans (de_mono (by simp only [max_self]; linarith)))
  exact max_le (hterm60.trans (de_mono (by nlinarith))) (hchi.trans (de_mono (by nlinarith)))

theorem twisted_liftDiffC_l1_double_exp_decay
    (hdec2 : DoubleExpTwistedFourierDecay) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ p_deg : ℕ, 1 ≤ p_deg →
      ∀ (θ : ℝ) (j : ℕ),
        ∑ w : ZMod (3 ^ (j + 1)),
          ‖syrTwistedDist (j + 1) θ w -
            (1 / 3 : ℂ) * twistedStepChar θ *
              syrTwistedDist j θ (projMod3Pow (j + 1) j (Nat.le_succ j) w)‖ ≤
          Real.exp (Real.exp (c₁ * (p_deg : ℝ))) / (((j + 1 : ℕ) : ℝ) ^ p_deg) := by
  obtain ⟨c₀, hc0_pos, hdec⟩ := hdec2
  let M_base : ℝ := max (9 * c₀) ((40 : ℝ) ^ 9 + 200)
  let c₁ : ℝ := M_base + 5
  refine ⟨c₁, by positivity, fun p_deg hp1 θ j => ?_⟩
  let A : ℕ := 4 * p_deg + 5
  have hA1 : 1 ≤ A := by omega
  let r₁ : ℝ := 78125 / 82944
  let r₂ : ℝ := (9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5
  let C_exp1 : ℝ := (2 * (1 + (p_deg : ℝ) / (1 - r₁))) ^ p_deg
  let C_exp2 : ℝ := (2 * (1 + (p_deg : ℝ) / (1 - r₂))) ^ p_deg
  have hC1 : ∀ n, ((n + 1 : ℕ) : ℝ) ^ p_deg * r₁ ^ n ≤ C_exp1 :=
    de_poly_mul_geom_bound r₁ (by norm_num) (by norm_num) p_deg
  have hC2 : ∀ n, ((n + 1 : ℕ) : ℝ) ^ p_deg * r₂ ^ n ≤ C_exp2 :=
    de_poly_mul_geom_bound r₂ (by norm_num) (by norm_num) p_deg
  let C_dec : ℝ := Real.exp (Real.exp (c₀ * (A : ℝ)))
  have hstep := twisted_liftDiffC_l1_inv_pow_decay_of_explicit p_deg C_dec (by positivity)
    (fun N m hN1 hNm ξ hξ φ => hdec A hA1 N m hN1 hNm ξ hξ φ)
    C_exp1 C_exp2 (by positivity) (by positivity) hC1 hC2 θ j
  refine hstep.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hCe1_bd : C_exp1 ≤ Real.exp (Real.exp (40 * (p_deg : ℝ))) := by
    have hdiv : (p_deg : ℝ) / (1 - r₁) ≤ 18 * (p_deg : ℝ) := by
      rw [div_eq_mul_inv, ← one_div]; linarith [show 1 / (1 - r₁) ≤ 18 by dsimp [r₁]; norm_num]
    have hbase : 2 * (1 + (p_deg : ℝ) / (1 - r₁)) ≤ 38 * (p_deg : ℝ) := by
      have : (1 : ℝ) ≤ (p_deg : ℝ) := by exact_mod_cast hp1
      linarith
    exact (pow_le_pow_left₀ (by positivity) hbase p_deg).trans
      ((de_coeff_mul_p_pow_le (M := 38) (by norm_num) p_deg hp1).trans (de_mono (le_of_eq (by ring))))
  have hCe2_bd : C_exp2 ≤ Real.exp (Real.exp (54 * (p_deg : ℝ))) := by
    have hdiv : (p_deg : ℝ) / (1 - r₂) ≤ 25 * (p_deg : ℝ) := by
      rw [div_eq_mul_inv, ← one_div]; linarith [show 1 / (1 - r₂) ≤ 25 by dsimp [r₂]; norm_num]
    have hbase : 2 * (1 + (p_deg : ℝ) / (1 - r₂)) ≤ 52 * (p_deg : ℝ) := by
      have : (1 : ℝ) ≤ (p_deg : ℝ) := by exact_mod_cast hp1
      linarith
    exact (pow_le_pow_left₀ (by positivity) hbase p_deg).trans
      ((de_coeff_mul_p_pow_le (M := 52) (by norm_num) p_deg hp1).trans (de_mono (le_of_eq (by ring))))
  exact de_chi_term_bound p_deg hp1 c₀ M_base C_dec C_exp1 C_exp2 hc0_pos.le
    (le_max_left _ _) (le_max_right _ _) (by positivity) (by positivity) (by positivity)
    le_rfl hCe1_bd hCe2_bd

/-! ## 3. Double-Exponential Stationary `L^{q₁}` Bounds as `q₁ ↑ 2` -/

private lemma de_syrTwistedDist_zero (s : ℕ) (w : ZMod (3 ^ s)) :
    syrTwistedDist s 0 w = (syracIterDist s s w : ℂ) := by
  have htake : syracIterDist s s w =
      geomRealTupleExpect s (fun l => if syracIterOffset (halfMod3Pow s) l = w then 1 else 0) :=
    rfl
  rw [htake]
  unfold syrTwistedDist
  rw [← geomTupleExpect_ofReal s 1 (by norm_num) _
    (fun _ _ _ => by split_ifs <;> norm_num)]
  refine geomTupleExpect_congr_len s _ _ fun l _ => ?_
  split_ifs <;> simp

theorem stationary_lp_uniform_double_exp
    (hdec2 : DoubleExpTwistedFourierDecay) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ q₁ : ℝ, 3 / 2 ≤ q₁ → q₁ < 2 → ∀ s : ℕ, 1 ≤ s →
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * syracIterDist s s w) ^ q₁ ≤
        Real.exp (Real.exp (c₂ / (2 - q₁))) := by
  obtain ⟨c₁, hc1_pos, hstep_de⟩ := twisted_liftDiffC_l1_double_exp_decay hdec2
  obtain ⟨C_2, hC2_pos, hL2⟩ := stationary_l2_poly_bound
  let K_m : ℝ := (5 + 132 * C_2) ^ 2
  let c₂ : ℝ := 10 * c₁ + K_m + 10
  refine ⟨c₂, by positivity, fun q₁ hq_lo hq_hi s hs => ?_⟩
  have hq1 : 1 < q₁ := by linarith
  have hq1_pos : 0 < q₁ := by linarith
  have h2mq_pos : 0 < 2 - q₁ := sub_pos.mpr hq_hi
  let x : ℝ := 1 / (2 - q₁)
  have hx2 : 2 ≤ x := by
    dsimp [x]; rw [le_div_iff₀ h2mq_pos]; linarith
  let p_deg : ℕ := Nat.ceil (9 * x) + 1
  have hp_ge1 : 1 ≤ p_deg := by omega
  have hp_le_10x : (p_deg : ℝ) ≤ 10 * x := by
    have hc : (Nat.ceil (9 * x) : ℝ) < 9 * x + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp [p_deg]; push_cast; linarith
  let β : ℝ := 2 * (q₁ - 1) / (q₁ * (2 - 1))
  have h1mβ : 1 - β = (2 - q₁) / q₁ := by dsimp [β]; field_simp [hq1_pos.ne']; ring
  have hexp_le : (5 / 2 : ℝ) * β - (p_deg : ℝ) * (1 - β) ≤ -2 := by
    have hce : 9 * x ≤ (p_deg : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hp_lo : 9 ≤ (p_deg : ℝ) * (2 - q₁) := by
      have : 9 / (2 - q₁) ≤ (p_deg : ℝ) := by simpa [x, div_eq_mul_inv] using hce
      exact (div_le_iff₀ h2mq_pos).mp this
    rw [h1mβ]; dsimp [β]
    rw [show 2 * (q₁ - 1) / (q₁ * (2 - 1)) = 2 * (q₁ - 1) / q₁ by ring]
    have hnum : 5 * (q₁ - 1) / q₁ + 2 ≤ (p_deg : ℝ) * ((2 - q₁) / q₁) := by
      have h1 : 5 * (q₁ - 1) + 2 * q₁ ≤ 9 := by linarith
      have h2 := le_trans h1 hp_lo
      have h3 : (5 * (q₁ - 1) + 2 * q₁) / q₁ ≤ ((p_deg : ℝ) * (2 - q₁)) / q₁ :=
        div_le_div_of_nonneg_right h2 hq1_pos.le
      calc 5 * (q₁ - 1) / q₁ + 2 = (5 * (q₁ - 1) + 2 * q₁) / q₁ := by field_simp [hq1_pos.ne']
        _ ≤ (p_deg : ℝ) * (2 - q₁) / q₁ := h3
        _ = (p_deg : ℝ) * ((2 - q₁) / q₁) := by ring
    have h52 : (5 / 2 : ℝ) * (2 * (q₁ - 1) / q₁) = 5 * (q₁ - 1) / q₁ := by ring
    linarith
  let C_step : ℝ := Real.exp (Real.exp (c₁ * (p_deg : ℝ)))
  have hCs_ge1 : 1 ≤ C_step := Real.one_le_exp (Real.exp_nonneg _)
  let C_m2 : ℝ := Real.sqrt (66 * C_2)
  have hCm2_pos : 0 < C_m2 := Real.sqrt_pos.mpr (by positivity)
  let C_diff : ℝ := C_m2 ^ β * C_step ^ (1 - β)
  have hstep_k : ∀ k : ℕ, 1 ≤ k →
      ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)),
        ((3 : ℝ) ^ (k + 1) * syracIterDist (k + 1) (k + 1) w) ^ q₁) ^ (1 / q₁) ≤
        ((1 / (3 : ℝ) ^ k) * ∑ u : ZMod (3 ^ k),
          ((3 : ℝ) ^ k * syracIterDist k k u) ^ q₁) ^ (1 / q₁) +
          C_diff / ((k + 1 : ℕ) : ℝ) ^ 2 := fun k hk => by
    have := neZero_three_pow (k + 1); have := neZero_three_pow k
    have hk1_nn := syracIterDist_nonneg (k + 1) (k + 1)
    have hk_nn := syracIterDist_nonneg k k
    let u : ZMod (3 ^ (k + 1)) → ℝ := fun w => (3 : ℝ) ^ (k + 1) * syracIterDist (k + 1) (k + 1) w
    let v : ZMod (3 ^ (k + 1)) → ℝ := fun w =>
      (3 : ℝ) ^ k * syracIterDist k k (projMod3Pow (k + 1) k (Nat.le_succ k) w)
    let Δ : ZMod (3 ^ (k + 1)) → ℝ := fun w => |u w - v w|
    have hu_nn : ∀ w, 0 ≤ u w := fun w => mul_nonneg (by positivity) (hk1_nn w)
    have hv_nn : ∀ w, 0 ≤ v w := fun w => mul_nonneg (by positivity) (hk_nn _)
    have hΔ_nn : ∀ w, 0 ≤ Δ w := fun _ => abs_nonneg _
    have hL1 : (1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), Δ w ≤
        C_step / (((k + 1 : ℕ) : ℝ) ^ p_deg) := by
      have h0 := hstep_de p_deg hp_ge1 0 k
      rw [twistedStepChar_zero, mul_one] at h0
      have hpt : ∀ w : ZMod (3 ^ (k + 1)), (1 / (3 : ℝ) ^ (k + 1)) * Δ w =
          ‖syrTwistedDist (k + 1) 0 w -
            (1 / 3 : ℂ) * syrTwistedDist k 0 (projMod3Pow (k + 1) k (Nat.le_succ k) w)‖ := fun w => by
        rw [de_syrTwistedDist_zero (k + 1) w, de_syrTwistedDist_zero k _]
        have hreal : (syracIterDist (k + 1) (k + 1) w : ℂ) -
            (1 / 3 : ℂ) * (syracIterDist k k (projMod3Pow (k + 1) k (Nat.le_succ k) w) : ℂ) =
            (((syracIterDist (k + 1) (k + 1) w - (1 / 3 : ℝ) *
              syracIterDist k k (projMod3Pow (k + 1) k (Nat.le_succ k) w) : ℝ) : ℂ)) := by
          push_cast; rfl
        rw [hreal, Complex.norm_real, Real.norm_eq_abs]
        have heq_in : (1 / (3 : ℝ) ^ (k + 1)) * (u w - v w) =
            syracIterDist (k + 1) (k + 1) w -
              (1 / 3 : ℝ) * syracIterDist k k (projMod3Pow (k + 1) k (Nat.le_succ k) w) := by
          dsimp [u, v]; rw [pow_succ]; field_simp [show (3 : ℝ) ^ k ≠ 0 by positivity]
        rw [← heq_in, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (3 : ℝ) ^ (k + 1))]
      rw [Finset.mul_sum]; exact (Finset.sum_congr rfl fun w _ => hpt w).trans_le h0
    let M₂ : ℝ := C_m2 * ((k + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)
    have hM2_pos : 0 < M₂ := by positivity
    have hLp2_Δ : (1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (Δ w) ^ (2 : ℝ) ≤ M₂ ^ (2 : ℝ) := by
      have hsq_Δ : ∀ w, (Δ w) ^ (2 : ℝ) ≤ 2 * (u w) ^ 2 + 2 * (v w) ^ 2 := fun w => by
        rw [Real.rpow_two, show Δ w ^ 2 = (u w - v w) ^ 2 by dsimp [Δ]; exact sq_abs _]
        nlinarith [sq_nonneg (u w + v w)]
      have havg_v : (1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (v w) ^ 2 =
          (1 / (3 : ℝ) ^ k) * ∑ x : ZMod (3 ^ k), ((3 : ℝ) ^ k * syracIterDist k k x) ^ 2 :=
        projMod3Pow_succ_avg k (fun x => ((3 : ℝ) ^ k * syracIterDist k k x) ^ 2)
      have h2_u := hL2 (k + 1) (by omega)
      have h2_v := hL2 k hk
      have hk2_le : ((k + 2 : ℕ) : ℝ) ^ 5 ≤ 32 * ((k + 1 : ℕ) : ℝ) ^ 5 := by
        have h1 : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact (pow_le_pow_left₀ (by positivity) h1 5).trans_eq (by ring)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hM2_eq : M₂ ^ (2 : ℝ) = 66 * C_2 * ((k + 1 : ℕ) : ℝ) ^ 5 := by
        dsimp [M₂, C_m2]
        rw [Real.rpow_two, mul_pow, Real.sq_sqrt (by positivity),
          ← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) 2,
          ← Real.rpow_mul hk1_pos.le,
          show (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc (1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (Δ w) ^ (2 : ℝ)
          ≤ (1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (2 * (u w) ^ 2 + 2 * (v w) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hsq_Δ w) (by positivity)
        _ = 2 * ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (u w) ^ 2) +
              2 * ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (v w) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ ≤ 2 * (C_2 * ((k + 2 : ℕ) : ℝ) ^ 5) + 2 * (C_2 * ((k + 1 : ℕ) : ℝ) ^ 5) := by
            rw [havg_v]; exact add_le_add (mul_le_mul_of_nonneg_left h2_u (by norm_num))
              (mul_le_mul_of_nonneg_left h2_v (by norm_num))
        _ ≤ 2 * (C_2 * (32 * ((k + 1 : ℕ) : ℝ) ^ 5)) + 2 * (C_2 * ((k + 1 : ℕ) : ℝ) ^ 5) := by gcongr
        _ = M₂ ^ (2 : ℝ) := by rw [hM2_eq]; ring
    have hJ_card : ((Finset.univ : Finset (ZMod (3 ^ (k + 1)))).card : ℝ) = (3 : ℝ) ^ (k + 1) := by
      rw [Finset.card_univ, ZMod.card]; push_cast; rfl
    have hinterp := finset_lp_holder_interp_l1_lp (Finset.univ : Finset (ZMod (3 ^ (k + 1))))
      Finset.univ_nonempty Δ (fun w _ => hΔ_nn w) q₁ 2 (C_step / (((k + 1 : ℕ) : ℝ) ^ p_deg)) M₂
      hq1 (by linarith) (by positivity) hM2_pos (by rw [hJ_card]; exact hL1) (by rw [hJ_card]; exact hLp2_Δ)
    have hLq_Δ : ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (Δ w) ^ q₁) ^ (1 / q₁) ≤
        C_diff / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hrew_int : M₂ ^ β * (C_step / (((k + 1 : ℕ) : ℝ) ^ p_deg)) ^ (1 - β) =
          C_diff * ((k + 1 : ℕ) : ℝ) ^ ((5 / 2 : ℝ) * β - (p_deg : ℝ) * (1 - β)) := by
        dsimp [M₂, C_diff]
        rw [Real.mul_rpow hCm2_pos.le (by positivity), Real.div_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hk1_pos.le (5 / 2 : ℝ) β,
          show (((k + 1 : ℕ) : ℝ) ^ p_deg) = ((k + 1 : ℕ) : ℝ) ^ (p_deg : ℝ) by norm_cast,
          ← Real.rpow_mul hk1_pos.le (p_deg : ℝ) (1 - β),
          Real.rpow_sub hk1_pos ((5 / 2 : ℝ) * β) ((p_deg : ℝ) * (1 - β))]
        ring
      have hpow_le : ((k + 1 : ℕ) : ℝ) ^ ((5 / 2 : ℝ) * β - (p_deg : ℝ) * (1 - β)) ≤
          1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
        calc _ ≤ ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1_ge1 hexp_le
          _ = 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by rw [Real.rpow_neg hk1_pos.le, one_div]; norm_cast
      rw [hJ_card] at hinterp
      have h1mβ2 : (2 - q₁) / (q₁ * (2 - 1)) = 1 - β := by rw [h1mβ]; ring
      have hinterp' : ((1 / (3 : ℝ) ^ (k + 1)) * ∑ x : ZMod (3 ^ (k + 1)), (Δ x) ^ q₁) ^ (1 / q₁) ≤
          M₂ ^ β * (C_step / (((k + 1 : ℕ) : ℝ) ^ p_deg)) ^ (1 - β) := by
        simpa [β, h1mβ2] using hinterp
      calc _ ≤ C_diff * ((k + 1 : ℕ) : ℝ) ^ ((5 / 2 : ℝ) * β - (p_deg : ℝ) * (1 - β)) :=
            hinterp'.trans_eq hrew_int
        _ ≤ C_diff * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = C_diff / ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
    have hu_le_vΔ : ∀ w, u w ≤ v w + Δ w := fun w => by linarith [le_abs_self (u w - v w)]
    have hmink_q := finset_lp_minkowski_add (Finset.univ : Finset (ZMod (3 ^ (k + 1))))
      v Δ q₁ hq1.le (fun w _ => hv_nn w) (fun w _ => hΔ_nn w)
    have hpow_u : (∑ w : ZMod (3 ^ (k + 1)), (u w) ^ q₁) ^ (1 / q₁) ≤
        (∑ w : ZMod (3 ^ (k + 1)), (v w) ^ q₁) ^ (1 / q₁) +
          (∑ w : ZMod (3 ^ (k + 1)), (Δ w) ^ q₁) ^ (1 / q₁) :=
      (Real.rpow_le_rpow (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (hu_nn w) q₁)
        (Finset.sum_le_sum fun w _ => Real.rpow_le_rpow (hu_nn w) (hu_le_vΔ w) (by positivity))
        (by positivity)).trans hmink_q
    have hnorm_scale : ∀ f : ZMod (3 ^ (k + 1)) → ℝ, (∀ w, 0 ≤ f w) →
        ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (f w) ^ q₁) ^ (1 / q₁) =
          (1 / (3 : ℝ) ^ (k + 1)) ^ (1 / q₁) * (∑ w : ZMod (3 ^ (k + 1)), (f w) ^ q₁) ^ (1 / q₁) :=
      fun f hf => Real.mul_rpow (by positivity) (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (hf w) _)
    have hscaled : ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (u w) ^ q₁) ^ (1 / q₁) ≤
        ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (v w) ^ q₁) ^ (1 / q₁) +
          ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (Δ w) ^ q₁) ^ (1 / q₁) := by
      rw [hnorm_scale u hu_nn, hnorm_scale v hv_nn, hnorm_scale Δ hΔ_nn, ← mul_add]
      exact mul_le_mul_of_nonneg_left hpow_u (by positivity)
    rw [projMod3Pow_succ_avg k (fun x => ((3 : ℝ) ^ k * syracIterDist k k x) ^ q₁)] at hscaled
    exact hscaled.trans (add_le_add le_rfl hLq_Δ)
  let Φ : ℕ → ℝ := fun n =>
    ((1 / (3 : ℝ) ^ n) * ∑ w : ZMod (3 ^ n), ((3 : ℝ) ^ n * syracIterDist n n w) ^ q₁) ^ (1 / q₁)
  have htele : ∀ n : ℕ, 1 ≤ n →
      Φ n ≤ 3 + C_diff * ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := fun n hn => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction d with
    | zero =>
      simp only [Nat.zero_add, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
      have := neZero_three_pow 1
      have hnn1 := syracIterDist_nonneg 1 1
      have hsum1 := syracIterDist_sum_eq_one 1 1
      have hpt1 : ∀ w : ZMod (3 ^ 1), ((3 : ℝ) ^ 1 * syracIterDist 1 1 w) ^ q₁ ≤ (3 : ℝ) ^ q₁ := fun w => by
        have hw1 : syracIterDist 1 1 w ≤ 1 := syracIterDist_le_one 1 1 w
        exact Real.rpow_le_rpow (mul_nonneg (by positivity) (hnn1 w))
          (by calc (3 : ℝ) ^ 1 * syracIterDist 1 1 w ≤ 3 * 1 := by nlinarith
            _ = 3 := by ring) hq1_pos.le
      have hcard1 : (Finset.univ : Finset (ZMod (3 ^ 1))).card = 3 := by rw [Finset.card_univ, ZMod.card]; norm_num
      have havg1 : (1 / (3 : ℝ) ^ 1) * ∑ w : ZMod (3 ^ 1), ((3 : ℝ) ^ 1 * syracIterDist 1 1 w) ^ q₁ ≤
          (3 : ℝ) ^ q₁ := by
        calc _ ≤ (1 / (3 : ℝ) ^ 1) * ∑ _w : ZMod (3 ^ 1), (3 : ℝ) ^ q₁ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hpt1 w) (by positivity)
          _ = (1 / (3 : ℝ) ^ 1) * (((Finset.univ : Finset (ZMod (3 ^ 1))).card : ℝ) * (3 : ℝ) ^ q₁) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (3 : ℝ) ^ q₁ := by rw [hcard1]; norm_num; ring
      have hnn_a : 0 ≤ (1 / (3 : ℝ) ^ 1) * ∑ w : ZMod (3 ^ 1),
          ((3 : ℝ) ^ 1 * syracIterDist 1 1 w) ^ q₁ :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (mul_nonneg (by positivity) (hnn1 w)) q₁)
      calc Φ (0 + 1) ≤ ((3 : ℝ) ^ q₁) ^ (1 / q₁) := Real.rpow_le_rpow hnn_a havg1 (by positivity)
        _ = 3 := by rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hq1_pos.ne', Real.rpow_one]
    | succ d ih =>
      have hd1 : 1 ≤ d + 1 := Nat.succ_pos d
      have hih := ih hd1
      have hsplit : Finset.Ico 1 (d + 1 + 1) = insert (d + 1) (Finset.Ico 1 (d + 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), mul_add]
      have hst : Φ (d + 1 + 1) ≤ Φ (d + 1) + C_diff * ((1 : ℝ) / ((d + 1 + 1 : ℕ) : ℝ) ^ 2) := by
        rw [← div_eq_mul_one_div]; simpa [Φ] using hstep_k (d + 1) hd1
      linarith
  have hsum_inv : ∑ k ∈ Finset.Ico 1 s, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
    have hle : ∀ k ∈ Finset.Ico 1 s, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (1 : ℝ) / (k : ℝ) ^ 2 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hsq : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
        have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact pow_le_pow_left₀ hk_pos.le this 2
      exact one_div_le_one_div_of_le (pow_pos hk_pos 2) hsq
    exact (Finset.sum_le_sum hle).trans (sum_inv_sq_ico_le_two s)
  have hnorm_bd : Φ s ≤ 3 + 2 * C_diff := by
    calc Φ s ≤ 3 + C_diff * ∑ k ∈ Finset.Ico 1 s, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := htele s hs
      _ ≤ 3 + C_diff * 2 := by gcongr
      _ = 3 + 2 * C_diff := by ring
  have havg_nn : 0 ≤ (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
      ((3 : ℝ) ^ s * syracIterDist s s w) ^ q₁ := by
    have := neZero_three_pow s; have hnn := syracIterDist_nonneg s s
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (mul_nonneg (by positivity) (hnn w)) q₁)
  have hr_pow : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
      ((3 : ℝ) ^ s * syracIterDist s s w) ^ q₁ ≤ (3 + 2 * C_diff) ^ 2 := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg havg_nn (1 / q₁)) hnorm_bd hq1_pos.le
    rw [← Real.rpow_mul havg_nn (1 / q₁) q₁, one_div_mul_cancel hq1_pos.ne', Real.rpow_one] at hr
    have hge1 : 1 ≤ 3 + 2 * C_diff := by
      have : 0 ≤ C_diff := by positivity
      linarith
    calc _ ≤ (3 + 2 * C_diff) ^ q₁ := hr
      _ ≤ (3 + 2 * C_diff) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hq_hi.le
      _ = (3 + 2 * C_diff) ^ 2 := Real.rpow_two _
  refine hr_pow.trans ?_
  have hβ_nn : 0 ≤ β := by dsimp [β]; exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
  have hβ_le1 : β ≤ 1 := by dsimp [β]; rw [div_le_one (by positivity)]; linarith
  have hCm_pow : C_m2 ^ β ≤ max 1 C_m2 := by
    by_cases h1 : 1 ≤ C_m2
    · exact (Real.rpow_le_rpow_of_exponent_le h1 hβ_le1).trans_eq (Real.rpow_one _) |>.trans (le_max_right _ _)
    · have hle1 : C_m2 ≤ 1 := le_of_not_ge h1
      exact (Real.rpow_le_one hCm2_pos.le hle1 hβ_nn).trans (le_max_left _ _)
  have hCs_pow : C_step ^ (1 - β) ≤ C_step :=
    (Real.rpow_le_rpow_of_exponent_le hCs_ge1 (by linarith)).trans_eq (Real.rpow_one _)
  have hCd_le : 3 + 2 * C_diff ≤ (3 + 2 * max 1 C_m2) * C_step := by
    have h1 : C_diff ≤ max 1 C_m2 * C_step := mul_le_mul hCm_pow hCs_pow (by positivity) (by positivity)
    have h3 : 3 ≤ 3 * C_step := by linarith [hCs_ge1]
    linarith
  have hsq_le : (3 + 2 * C_diff) ^ 2 ≤ K_m * C_step ^ 2 := by
    have hC2m : C_m2 ≤ 1 + 66 * C_2 := by
      have : C_m2 ^ 2 = 66 * C_2 := Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg (C_m2 - 1)]
    have h1 : 3 + 2 * max 1 C_m2 ≤ 5 + 132 * C_2 := by
      linarith [max_le (by linarith : (1 : ℝ) ≤ 1 + 66 * C_2) hC2m]
    calc (3 + 2 * C_diff) ^ 2 ≤ ((3 + 2 * max 1 C_m2) * C_step) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hCd_le 2
      _ = (3 + 2 * max 1 C_m2) ^ 2 * C_step ^ 2 := mul_pow _ _ _
      _ ≤ K_m * C_step ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [K_m]; exact pow_le_pow_left₀ (by positivity) h1 2
  have hKm_ge1 : 1 ≤ K_m := by
    have h5 : (5 : ℝ) ≤ 5 + 132 * C_2 := by linarith
    calc (1 : ℝ) ≤ 25 := by norm_num
      _ ≤ K_m := by dsimp [K_m]; nlinarith
  have hCs2 : C_step ^ 2 ≤ Real.exp (Real.exp (c₁ * (p_deg : ℝ) + 1)) := by
    calc C_step ^ 2 = C_step * C_step := sq C_step
      _ ≤ Real.exp (Real.exp (max (c₁ * (p_deg : ℝ)) (c₁ * (p_deg : ℝ)) + 1)) :=
          de_mul_le (by positivity) (by positivity)
      _ = Real.exp (Real.exp (c₁ * (p_deg : ℝ) + 1)) := by simp only [max_self]
  calc (3 + 2 * C_diff) ^ 2
      ≤ K_m * Real.exp (Real.exp (c₁ * (p_deg : ℝ) + 1)) :=
        hsq_le.trans (mul_le_mul_of_nonneg_left hCs2 (by positivity))
    _ ≤ Real.exp (Real.exp ((c₁ * (p_deg : ℝ) + 1) + K_m + 1)) :=
        de_mul_const_le hKm_ge1 (by positivity)
    _ ≤ Real.exp (Real.exp (c₂ / (2 - q₁))) := by
        apply de_mono
        have hpx : c₁ * (p_deg : ℝ) ≤ 10 * c₁ * x := by
          calc c₁ * (p_deg : ℝ) ≤ c₁ * (10 * x) := mul_le_mul_of_nonneg_left hp_le_10x hc1_pos.le
            _ = 10 * c₁ * x := by ring
        have hx1 : 1 ≤ x := by linarith
        have hce : c₂ / (2 - q₁) = c₂ * x := by dsimp [x]; ring
        rw [hce]; dsimp [c₂]; nlinarith

/-- Unconditional double-exponential stationary `L^{q₁}` bound using
    `CollatzAnalytic.tao_twisted_proposition_1_17_double_exp`. -/
theorem unconditional_stationary_lp_double_exp :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ q₁ : ℝ, 3 / 2 ≤ q₁ → q₁ < 2 → ∀ s : ℕ, 1 ≤ s →
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * syracIterDist s s w) ^ q₁ ≤
        Real.exp (Real.exp (c₂ / (2 - q₁))) :=
  stationary_lp_uniform_double_exp CollatzAnalytic.tao_twisted_proposition_1_17_double_exp

/-- Unconditional uniform stationary `L^{q₁}` bound across the entire subcritical range
    `1 < q₁ < 2`. -/
theorem unconditional_stationary_lp_uniform_bound
    (q₁ : ℝ) (hq1 : 1 < q₁) (hq2 : q₁ < 2) :
    ∃ C_stat : ℝ, 0 < C_stat ∧ ∀ s : ℕ, 1 ≤ s →
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * syracIterDist s s w) ^ q₁ ≤ C_stat := by
  obtain ⟨c₂, hc2_pos, hde⟩ := unconditional_stationary_lp_double_exp
  let q' : ℝ := max (3 / 2) q₁
  have hq'_lo : 3 / 2 ≤ q' := le_max_left _ _
  have hq'_hi : q' < 2 := max_lt (by norm_num) hq2
  have hq_le : q₁ ≤ q' := le_max_right _ _
  have hq1_nn : 0 ≤ q₁ := by linarith
  refine ⟨1 + Real.exp (Real.exp (c₂ / (2 - q'))), by positivity, fun s hs => ?_⟩
  have := neZero_three_pow s
  have hnn := syracIterDist_nonneg s s
  have hpt : ∀ w : ZMod (3 ^ s),
      ((3 : ℝ) ^ s * syracIterDist s s w) ^ q₁ ≤ 1 + ((3 : ℝ) ^ s * syracIterDist s s w) ^ q' := fun w => by
    let u : ℝ := (3 : ℝ) ^ s * syracIterDist s s w
    have hu : 0 ≤ u := mul_nonneg (by positivity) (hnn w)
    by_cases h1 : u ≤ 1
    · exact (Real.rpow_le_one hu h1 hq1_nn).trans (le_add_of_nonneg_right (Real.rpow_nonneg hu q'))
    · have hu1 : 1 ≤ u := le_of_not_ge h1
      exact (Real.rpow_le_rpow_of_exponent_le hu1 hq_le).trans (le_add_of_nonneg_left zero_le_one)
  have hsum_le : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * syracIterDist s s w) ^ q₁ ≤
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (1 + ((3 : ℝ) ^ s * syracIterDist s s w) ^ q') :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hpt w) (by positivity)
  have hcard : (1 / (3 : ℝ) ^ s) * ∑ _w : ZMod (3 ^ s), (1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    push_cast; exact one_div_mul_cancel (by positivity)
  rw [Finset.sum_add_distrib, mul_add, hcard] at hsum_le
  exact hsum_le.trans (add_le_add le_rfl (hde q' hq'_lo hq'_hi s hs))

end
end CollatzSynthesis.Tier3BClosure

/- APAF Bioinformatics | DoubleExpStationaryLp.lean | Approved | 2026-12-10 -/
