/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7SubDoubleExpProp117
import CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsCore
import CollatzSynthesis.DoubleExpStationaryLp

/-!
# `CollatzSynthesis.SubDoubleExpStepAbsorption`

Log-domain `L¹` step absorption (retiring `DoubleExpStationaryLp.lean`'s `40^9 + 205`
floor) and exact saddle-point stretched-logarithmic optimisation (`exp(-c_s (log(M+2))^(5/3))`)
supporting `CollatzSynthesis.SubDoubleExpStationaryChi2` (`SB #726`).

Zero `MeasureTheory`, zero `sorryAx`, zero `native_decide`, zero `maxHeartbeats`,
and zero direct legacy hub imports (`#613`/`#614`/`#689`).
-/

namespace CollatzSynthesis.SubDoubleExpStepAbsorption

noncomputable section

open scoped BigOperators Classical
open Complex Real CollatzLean CollatzAnalytic CollatzSynthesis
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovAllAlphaTreeDoublingBase
open CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsBase
open CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsCore
open CollatzAnalytic.KirchhoffOperatorNilpotencyBase
open CollatzAnalytic.KirchhoffOperatorNilpotencyCore
open CollatzAnalytic.TowerSyracIterDistEquivalenceAndLpMomentCore
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase
open CollatzSynthesis.Tier3BClosure

/-! ## 1. Direct Log-Domain Absorption (Retiring `40^9 + 205`) -/

private lemma sde_e_gt_two : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma sde_exp_two_gt_seven : (7 : ℝ) ≤ Real.exp 2 := by
  have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (7 : ℝ) ≤ 2.71 ^ 2 := by norm_num
    _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he.le 2
    _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num

private lemma sde_exp_three_gt_sixteen : (16 : ℝ) ≤ Real.exp 3 := by
  have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (16 : ℝ) ≤ 2.71 ^ 3 := by norm_num
    _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
    _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num

private lemma sde_exp_four_gt_fiftytwo : (52 : ℝ) ≤ Real.exp 4 := by
  have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (52 : ℝ) ≤ 2.71 ^ 4 := by norm_num
    _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he.le 4
    _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num

private lemma sde_exp_five_gt_sixty : (60 : ℝ) ≤ Real.exp 5 := by
  have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (60 : ℝ) ≤ 2.71 ^ 5 := by norm_num
    _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he.le 5
    _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num

private lemma sde_p_le_rpow52 {p : ℕ} (hp : 1 ≤ p) :
    (p : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 2) ∧
    (p : ℝ) ^ 2 ≤ (p : ℝ) ^ ((5 : ℝ) / 2) ∧
    (1 : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 2) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 := Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num : (1 : ℝ) ≤ 5 / 2)
  have h2 := Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num : (2 : ℝ) ≤ 5 / 2)
  rw [Real.rpow_one] at h1; rw [Real.rpow_two] at h2
  exact ⟨h1, h2, le_trans hp1 h1⟩

/-- Direct log-domain absorption for twisted `liftDiffC` step differences:
`c₁ = 243 * c₀ + 50`, completely removing `DoubleExpStationaryLp.lean`'s `40^9 + 205` floor. -/
theorem twisted_liftDiffC_l1_subdouble_exp_decay_aux (hdec : SubDoubleExpTwistedFourierDecay) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ p_deg : ℕ, 1 ≤ p_deg → ∀ (θ : ℝ) (j : ℕ),
      ∑ w : ZMod (3 ^ (j + 1)),
        ‖syrTwistedDist (j + 1) θ w -
          (1 / 3 : ℂ) * twistedStepChar θ *
            syrTwistedDist j θ (projMod3Pow (j + 1) j (Nat.le_succ j) w)‖ ≤
        Real.exp (c₁ * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) / (((j + 1 : ℕ) : ℝ) ^ p_deg) := by
  obtain ⟨c₀, hc0_pos, hdec0⟩ := hdec
  let c₁ : ℝ := 243 * c₀ + 50
  refine ⟨c₁, by dsimp [c₁]; positivity, fun p_deg hp1 θ j => ?_⟩
  let A : ℕ := 4 * p_deg + 5
  have hA1 : 1 ≤ A := by omega
  let r₁ : ℝ := 78125 / 82944
  let r₂ : ℝ := (9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5
  let C_exp1 : ℝ := (2 * (1 + (p_deg : ℝ) / (1 - r₁))) ^ p_deg
  let C_exp2 : ℝ := (2 * (1 + (p_deg : ℝ) / (1 - r₂))) ^ p_deg
  let C_dec : ℝ := Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2))
  have hstep := twisted_liftDiffC_l1_inv_pow_decay_of_explicit p_deg C_dec (by positivity)
    (fun N m hN1 hNm ξ hξ φ => hdec0 A hA1 N m hN1 hNm ξ hξ φ)
    C_exp1 C_exp2 (by positivity) (by positivity)
    (de_poly_mul_geom_bound r₁ (by norm_num) (by norm_num) p_deg)
    (de_poly_mul_geom_bound r₂ (by norm_num) (by norm_num) p_deg) θ j
  refine hstep.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have ⟨hp_52, hp2_52, h1_52⟩ := sde_p_le_rpow52 hp1
  have hp_r1 : (1 : ℝ) ≤ (p_deg : ℝ) := by exact_mod_cast hp1
  have h60_bd : 2 * (60 : ℝ) ^ p_deg ≤ Real.exp (c₁ * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) := by
    calc 2 * (60 : ℝ) ^ p_deg ≤ Real.exp 1 * (Real.exp 5) ^ p_deg :=
          mul_le_mul sde_e_gt_two
            (pow_le_pow_left₀ (by norm_num) sde_exp_five_gt_sixty p_deg) (by positivity) (by positivity)
      _ = Real.exp (1 + 5 * (p_deg : ℝ)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (c₁ * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) :=
          Real.exp_le_exp.mpr (by dsimp [c₁]; nlinarith)
  have hgood_bd : (40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec ≤
      Real.exp (243 * c₀ * (p_deg : ℝ) ^ ((5 : ℝ) / 2) + 48 * (p_deg : ℝ)) := by
    have h40 : (40 : ℝ) ^ A ≤ Real.exp (36 * (p_deg : ℝ)) := by
      calc (40 : ℝ) ^ A ≤ (40 : ℝ) ^ (9 * p_deg) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (Real.exp 4) ^ (9 * p_deg) :=
            pow_le_pow_left₀ (by norm_num) (by linarith [sde_exp_four_gt_fiftytwo]) _
        _ = Real.exp (36 * (p_deg : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have h4p : (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 ≤ Real.exp (12 * (p_deg : ℝ)) := by
      calc (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 = (4 : ℝ) ^ (3 * (p_deg + 1) + 2) := by
            rw [pow_add]; norm_num
        _ ≤ (4 : ℝ) ^ (8 * p_deg) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = (16 : ℝ) ^ (4 * p_deg) := by rw [show 8 * p_deg = 2 * (4 * p_deg) by ring, pow_mul]; norm_num
        _ ≤ (Real.exp 3) ^ (4 * p_deg) := pow_le_pow_left₀ (by norm_num) sde_exp_three_gt_sixteen _
        _ = Real.exp (12 * (p_deg : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have hA9 : (A : ℝ) ^ ((5 : ℝ) / 2) ≤ 243 * (p_deg : ℝ) ^ ((5 : ℝ) / 2) := by
      calc (A : ℝ) ^ ((5 : ℝ) / 2) ≤ (9 * (p_deg : ℝ)) ^ ((5 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) (by dsimp [A]; push_cast; linarith) (by norm_num)
        _ = (9 : ℝ) ^ ((5 : ℝ) / 2) * (p_deg : ℝ) ^ ((5 : ℝ) / 2) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = 243 * (p_deg : ℝ) ^ ((5 : ℝ) / 2) := by
            congr 1; rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have hCd : C_dec ≤ Real.exp (243 * c₀ * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [hA9, hc0_pos])
    calc (40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec
        = ((40 : ℝ) ^ A * ((4 : ℝ) ^ (3 * (p_deg + 1)) * 16)) * C_dec := by ring
      _ ≤ (Real.exp (36 * (p_deg : ℝ)) * Real.exp (12 * (p_deg : ℝ))) *
            Real.exp (243 * c₀ * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) :=
          mul_le_mul (mul_le_mul h40 h4p (by positivity) (by positivity)) hCd (by positivity) (by positivity)
      _ = Real.exp (243 * c₀ * (p_deg : ℝ) ^ ((5 : ℝ) / 2) + 48 * (p_deg : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hCe_bd : C_exp1 ≤ Real.exp ((p_deg : ℝ) ^ 2 + 4 * (p_deg : ℝ)) ∧
      C_exp2 ≤ Real.exp ((p_deg : ℝ) ^ 2 + 4 * (p_deg : ℝ)) := by
    have hpow52 : (52 * (p_deg : ℝ)) ^ p_deg ≤ Real.exp ((p_deg : ℝ) ^ 2 + 4 * (p_deg : ℝ)) := by
      have hp_e : (p_deg : ℝ) ≤ Real.exp (p_deg : ℝ) := by linarith [Real.add_one_le_exp (p_deg : ℝ)]
      calc (52 * (p_deg : ℝ)) ^ p_deg ≤ (Real.exp 4 * Real.exp (p_deg : ℝ)) ^ p_deg :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul sde_exp_four_gt_fiftytwo hp_e (by positivity) (by positivity)) _
        _ = (Real.exp (4 + (p_deg : ℝ))) ^ p_deg := by rw [← Real.exp_add]
        _ = Real.exp ((p_deg : ℝ) ^ 2 + 4 * (p_deg : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    refine ⟨(pow_le_pow_left₀ (by positivity) ?_ p_deg).trans hpow52,
            (pow_le_pow_left₀ (by positivity) ?_ p_deg).trans hpow52⟩
    · have : 1 / (1 - r₁) ≤ 18 := by dsimp [r₁]; norm_num
      have hd : (p_deg : ℝ) / (1 - r₁) ≤ 18 * (p_deg : ℝ) := by rw [div_eq_mul_inv, ← one_div]; nlinarith
      linarith
    · have : 1 / (1 - r₂) ≤ 25 := by dsimp [r₂]; norm_num
      have hd : (p_deg : ℝ) / (1 - r₂) ≤ 25 * (p_deg : ℝ) := by rw [div_eq_mul_inv, ← one_div]; nlinarith
      linarith
  have hbad_bd : 2 + 2 * (8 : ℝ) ^ p_deg * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2 ≤
      Real.exp ((p_deg : ℝ) ^ 2 + 7 * (p_deg : ℝ) + 4) := by
    have h2 : (2 : ℝ) ≤ Real.exp ((p_deg : ℝ) ^ 2 + 7 * (p_deg : ℝ) + 2) :=
      sde_e_gt_two.trans (Real.exp_le_exp.mpr (by nlinarith))
    have hb1 : 2 * (8 : ℝ) ^ p_deg * C_exp1 ≤ Real.exp ((p_deg : ℝ) ^ 2 + 7 * (p_deg : ℝ) + 2) := by
      have h8 : (8 : ℝ) ^ p_deg ≤ Real.exp (3 * (p_deg : ℝ)) := by
        calc (8 : ℝ) ^ p_deg ≤ (Real.exp 3) ^ p_deg :=
              pow_le_pow_left₀ (by norm_num) (by linarith [sde_exp_three_gt_sixteen]) _
          _ = Real.exp (3 * (p_deg : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      calc 2 * (8 : ℝ) ^ p_deg * C_exp1 ≤ Real.exp 1 * Real.exp (3 * (p_deg : ℝ)) *
              Real.exp ((p_deg : ℝ) ^ 2 + 4 * (p_deg : ℝ)) :=
            mul_le_mul (mul_le_mul sde_e_gt_two h8 (by positivity) (by positivity))
              hCe_bd.1 (by positivity) (by positivity)
        _ = Real.exp ((p_deg : ℝ) ^ 2 + 7 * (p_deg : ℝ) + 1) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp ((p_deg : ℝ) ^ 2 + 7 * (p_deg : ℝ) + 2) := Real.exp_le_exp.mpr (by linarith)
    have hb2 : 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2 ≤
        Real.exp ((p_deg : ℝ) ^ 2 + 7 * (p_deg : ℝ) + 2) := by
      have h10 : (10 : ℝ) ^ p_deg ≤ Real.exp (3 * (p_deg : ℝ)) := by
        calc (10 : ℝ) ^ p_deg ≤ (Real.exp 3) ^ p_deg :=
              pow_le_pow_left₀ (by norm_num) (by linarith [sde_exp_three_gt_sixteen]) _
          _ = Real.exp (3 * (p_deg : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      calc 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2
          ≤ Real.exp 2 * Real.exp (3 * (p_deg : ℝ)) * Real.exp ((p_deg : ℝ) ^ 2 + 4 * (p_deg : ℝ)) :=
            mul_le_mul (mul_le_mul (by linarith [sde_exp_two_gt_seven] : 2 * (5 / 4 : ℝ) ^ 4 ≤ Real.exp 2)
              h10 (by positivity) (by positivity)) hCe_bd.2 (by positivity) (by positivity)
        _ = Real.exp ((p_deg : ℝ) ^ 2 + 7 * (p_deg : ℝ) + 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc 2 + 2 * (8 : ℝ) ^ p_deg * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2
        ≤ 3 * Real.exp ((p_deg : ℝ) ^ 2 + 7 * (p_deg : ℝ) + 2) := by linarith
      _ ≤ Real.exp 2 * Real.exp ((p_deg : ℝ) ^ 2 + 7 * (p_deg : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right (by linarith [sde_exp_two_gt_seven]) (by positivity)
      _ = Real.exp ((p_deg : ℝ) ^ 2 + 7 * (p_deg : ℝ) + 4) := by rw [← Real.exp_add]; ring_nf
  have hchi : (40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec +
      (2 + 2 * (8 : ℝ) ^ p_deg * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2) ≤
      Real.exp (c₁ * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) := by
    let U : ℝ := (243 * c₀ + 49) * (p_deg : ℝ) ^ ((5 : ℝ) / 2)
    have hgood_U : (40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec ≤ Real.exp U :=
      hgood_bd.trans (Real.exp_le_exp.mpr (by dsimp [U]; nlinarith))
    have hbad_U : 2 + 2 * (8 : ℝ) ^ p_deg * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2 ≤
        Real.exp U :=
      hbad_bd.trans (Real.exp_le_exp.mpr (by dsimp [U]; nlinarith))
    calc _ ≤ Real.exp U + Real.exp U := add_le_add hgood_U hbad_U
      _ = 2 * Real.exp U := by ring
      _ ≤ Real.exp 1 * Real.exp U := mul_le_mul_of_nonneg_right sde_e_gt_two (by positivity)
      _ = Real.exp (U + 1) := by rw [← Real.exp_add, add_comm]
      _ ≤ Real.exp (c₁ * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) :=
          Real.exp_le_exp.mpr (by dsimp [U, c₁]; nlinarith)
  exact max_le h60_bd hchi

/-! ## 2. Exact Saddle-Point Optimisation -/

lemma sde_saddle_bound {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ C c_s : ℝ, 0 < C ∧ 0 < c_s ∧ ∀ (M : ℕ) (f : ℝ),
      (∀ p_deg : ℕ, 1 ≤ p_deg →
        f ≤ Real.exp (c₁ * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) / (((M + 1 : ℕ) : ℝ) ^ p_deg)) →
      f ≤ C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)) := by
  let c_raw : ℝ := (3 / 10 : ℝ) * (2 / (5 * c₁)) ^ ((2 : ℝ) / 3)
  let c_s : ℝ := c_raw / (2 : ℝ) ^ ((5 : ℝ) / 3)
  let t₀ : ℝ := max 1 ((10 / 3 : ℝ) ^ ((3 : ℝ) / 2) * ((5 / 2 : ℝ) * c₁))
  let C : ℝ := max 1 (Real.exp (c₁ + c_s * (t₀ + 1) ^ ((5 : ℝ) / 3)))
  have hc_raw_pos : 0 < c_raw := by dsimp [c_raw]; positivity
  have hc_s_pos : 0 < c_s := by dsimp [c_s]; positivity
  refine ⟨C, c_s, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hc_s_pos, fun M f hf => ?_⟩
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  let t : ℝ := Real.log ((M + 1 : ℕ) : ℝ)
  have ht_nn : 0 ≤ t := Real.log_nonneg (by exact_mod_cast Nat.succ_pos M)
  by_cases ht_ge : t₀ ≤ t
  · have hM1_ge1 : 1 ≤ M := by
      by_contra hnot
      have hM0 : M = 0 := by omega
      subst hM0
      have : t = 0 := by dsimp [t]; simp
      linarith [le_max_left (1 : ℝ) ((10 / 3 : ℝ) ^ ((3 : ℝ) / 2) * ((5 / 2 : ℝ) * c₁))]
    let p_star : ℝ := (2 * t / (5 * c₁)) ^ ((2 : ℝ) / 3)
    have hbase_ge : (10 / 3 : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 * t / (5 * c₁) := by
      have ht_big := (le_max_right (1 : ℝ) ((10 / 3 : ℝ) ^ ((3 : ℝ) / 2) * ((5 / 2 : ℝ) * c₁))).trans ht_ge
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 5 * c₁)]; linarith
    have hp_star_ge : (10 / 3 : ℝ) ≤ p_star := by
      calc (10 / 3 : ℝ) = ((10 / 3 : ℝ) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ p_star := Real.rpow_le_rpow (by positivity) hbase_ge (by norm_num)
    let p : ℕ := Nat.floor p_star
    have hp_ge1 : 1 ≤ p := Nat.le_floor (by rw [Nat.cast_one]; linarith)
    have hp_le : (p : ℝ) ≤ p_star := Nat.floor_le (by linarith)
    have hp_lo : (7 / 10 : ℝ) * p_star ≤ (p : ℝ) := by linarith [Nat.lt_floor_add_one p_star, hp_star_ge]
    have hp_pow32 : p_star ^ ((3 : ℝ) / 2) = 2 * t / (5 * c₁) := by
      dsimp [p_star]; rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * t / (5 * c₁))]; norm_num
    have hexp_opt : c₁ * (p : ℝ) ^ ((5 : ℝ) / 2) - (p : ℝ) * t ≤ -c_raw * t ^ ((5 : ℝ) / 3) := by
      have h1 : (p : ℝ) ^ ((5 : ℝ) / 2) ≤ p_star ^ ((5 : ℝ) / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg p) hp_le (by norm_num)
      have h2 : p_star ^ ((5 : ℝ) / 2) = p_star * p_star ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_one_add' (by linarith : 0 ≤ p_star) (by norm_num)]; norm_num
      have h3 : c₁ * p_star ^ ((5 : ℝ) / 2) = (2 / 5 : ℝ) * p_star * t := by
        rw [h2, hp_pow32]; field_simp [hc₁.ne']
      have h4 : p_star * t = (2 / (5 * c₁)) ^ ((2 : ℝ) / 3) * t ^ ((5 : ℝ) / 3) := by
        dsimp [p_star]
        rw [show 2 * t / (5 * c₁) = (2 / (5 * c₁)) * t by ring,
          Real.mul_rpow (by positivity) ht_nn, mul_assoc,
          ← Real.rpow_add_one (by linarith [le_max_left (1 : ℝ) ((10 / 3 : ℝ) ^ ((3 : ℝ) / 2) * ((5 / 2 : ℝ) * c₁))] : t ≠ 0)]
        congr 1; norm_num
      have ht_pos : 0 < t := by linarith [le_max_left (1 : ℝ) ((10 / 3 : ℝ) ^ ((3 : ℝ) / 2) * ((5 / 2 : ℝ) * c₁))]
      calc c₁ * (p : ℝ) ^ ((5 : ℝ) / 2) - (p : ℝ) * t
          ≤ c₁ * p_star ^ ((5 : ℝ) / 2) - (p : ℝ) * t := by nlinarith
        _ = (2 / 5 : ℝ) * p_star * t - (p : ℝ) * t := by rw [h3]
        _ ≤ -(3 / 10 : ℝ) * (p_star * t) := by nlinarith
        _ = -c_raw * t ^ ((5 : ℝ) / 3) := by rw [h4]; dsimp [c_raw]; ring
    have hlog2 : Real.log ((M + 2 : ℕ) : ℝ) ≤ 2 * t := by
      have hsq : ((M + 2 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : M + 2 ≤ (M + 1) ^ 2)
      calc Real.log ((M + 2 : ℕ) : ℝ) ≤ Real.log (((M + 1 : ℕ) : ℝ) ^ 2) := Real.log_le_log (by positivity) hsq
        _ = 2 * t := by simp only [Real.log_pow, Nat.cast_ofNat, t]
    have h53_le : c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3) ≤ c_raw * t ^ ((5 : ℝ) / 3) := by
      have hlog_nn : 0 ≤ Real.log ((M + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M + 2))
      have hp53 := Real.rpow_le_rpow hlog_nn hlog2 (by norm_num : (0 : ℝ) ≤ 5 / 3)
      rw [Real.mul_rpow (by norm_num) ht_nn] at hp53
      calc c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)
          ≤ c_s * ((2 : ℝ) ^ ((5 : ℝ) / 3) * t ^ ((5 : ℝ) / 3)) := mul_le_mul_of_nonneg_left hp53 hc_s_pos.le
        _ = c_raw * t ^ ((5 : ℝ) / 3) := by dsimp [c_s]; field_simp [show (2 : ℝ) ^ ((5 : ℝ) / 3) ≠ 0 by positivity]
    have hrew : Real.exp (c₁ * (p : ℝ) ^ ((5 : ℝ) / 2)) / (((M + 1 : ℕ) : ℝ) ^ p) =
        Real.exp (c₁ * (p : ℝ) ^ ((5 : ℝ) / 2) - (p : ℝ) * t) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hM1_pos]
    calc f ≤ Real.exp (c₁ * (p : ℝ) ^ ((5 : ℝ) / 2)) / (((M + 1 : ℕ) : ℝ) ^ p) := hf p hp_ge1
      _ = Real.exp (c₁ * (p : ℝ) ^ ((5 : ℝ) / 2) - (p : ℝ) * t) := hrew
      _ ≤ Real.exp (-c_raw * t ^ ((5 : ℝ) / 3)) := Real.exp_le_exp.mpr hexp_opt
      _ ≤ Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)) :=
          le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)
  · have ht_lt : t < t₀ := lt_of_not_ge ht_ge
    have hlog_bd : Real.log ((M + 2 : ℕ) : ℝ) ≤ t₀ + 1 := by
      have hM2_le : ((M + 2 : ℕ) : ℝ) ≤ 2 * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M + 2 ≤ 2 * (M + 1))
      have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by rw [Real.log_le_iff_le_exp (by norm_num)]; exact sde_e_gt_two
      calc Real.log ((M + 2 : ℕ) : ℝ) ≤ Real.log (2 * ((M + 1 : ℕ) : ℝ)) := Real.log_le_log (by positivity) hM2_le
        _ = Real.log 2 + t := Real.log_mul (by norm_num) hM1_pos.ne'
        _ ≤ t₀ + 1 := by linarith
    have hlog_nn : 0 ≤ Real.log ((M + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M + 2))
    have hpow_bd : (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3) ≤ (t₀ + 1) ^ ((5 : ℝ) / 3) :=
      Real.rpow_le_rpow hlog_nn hlog_bd (by norm_num)
    have hdiv_le : Real.exp (c₁ * ((1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2)) / (((M + 1 : ℕ) : ℝ) ^ 1) ≤ Real.exp c₁ := by
      simp only [Nat.cast_one, Real.one_rpow, mul_one, pow_one]
      exact div_le_self (Real.exp_pos _).le (by exact_mod_cast Nat.succ_pos M)
    calc f ≤ Real.exp c₁ := (hf 1 le_rfl).trans hdiv_le
      _ = Real.exp (c₁ + c_s * (t₀ + 1) ^ ((5 : ℝ) / 3)) * Real.exp (-c_s * (t₀ + 1) ^ ((5 : ℝ) / 3)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)) :=
          mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by nlinarith))
            (Real.exp_pos _).le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le

/-! ## 3. `coprimeModP 3` Lifting, `L¹` Step Bound, and `tangentChi2` Helpers -/

lemma sde_fib_mem_coprimeModP {p M x₀ j : ℕ}
    (hx₀ : x₀ ∈ coprimeModP p (1 + M)) (hj : j < p) :
    x₀ + j * p ^ (1 + M) ∈ coprimeModP p (1 + (M + 1)) := by
  have hx := coprimeModP_mem_iff.mp hx₀
  have hpow : p ^ (1 + (M + 1)) = p * p ^ (1 + M) := by
    rw [show 1 + (M + 1) = (1 + M) + 1 by omega, pow_succ']
  refine coprimeModP_mem_iff.mpr ⟨by
    calc x₀ + j * p ^ (1 + M) < p ^ (1 + M) + j * p ^ (1 + M) := Nat.add_lt_add_right hx.1 _
      _ = (j + 1) * p ^ (1 + M) := by ring
      _ ≤ p * p ^ (1 + M) := Nat.mul_le_mul_right _ hj
      _ = p ^ (1 + (M + 1)) := hpow.symm, ?_⟩
  rw [show x₀ + j * p ^ (1 + M) = x₀ + p * (j * p ^ M) by
    rw [show p ^ (1 + M) = p * p ^ M by rw [show 1 + M = M + 1 by omega, pow_succ']]; ring,
    Nat.add_mul_mod_self_left]
  exact hx.2

lemma sde_coprimeModP_sum_lift {p M : ℕ} (hp : p.Prime) (f : ℕ → ℝ) :
    ∑ r ∈ coprimeModP p (1 + (M + 1)), f r =
      ∑ x₀ ∈ coprimeModP p (1 + M), ∑ j ∈ Finset.range p, f (x₀ + j * p ^ (1 + M)) := by
  have hpart : coprimeModP p (1 + (M + 1)) =
      (coprimeModP p (1 + M)).biUnion (fun x₀ => (Finset.range p).image (fun j => x₀ + j * p ^ (1 + M))) := by
    ext r; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hr
      have hpow : p ^ (1 + (M + 1)) = p * p ^ (1 + M) := by
        rw [show 1 + (M + 1) = (1 + M) + 1 by omega, pow_succ']
      exact ⟨r % p ^ (1 + M), mod_pow_mem_coprimeModP hp (by omega) hr, r / p ^ (1 + M),
        (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by rw [← hpow]; exact (coprimeModP_mem_iff.mp hr).1),
        by rw [mul_comm, Nat.mod_add_div]⟩
    · rintro ⟨x₀, hx₀, j, hj, rfl⟩; exact sde_fib_mem_coprimeModP hx₀ hj
  have hdisj : Set.PairwiseDisjoint (coprimeModP p (1 + M) : Set ℕ)
      (fun x₀ => (Finset.range p).image (fun j => x₀ + j * p ^ (1 + M))) := fun x₁ hx₁ x₂ hx₂ hne => by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro r h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j₂, _, heq⟩
    have hm := congrArg (· % p ^ (1 + M)) heq
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hx₁).1,
      Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hx₂).1] at hm
    exact hne hm.symm
  rw [hpart, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_image fun _ _ _ _ heq =>
    Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (Nat.add_left_cancel heq)

lemma sde_card_three (M : ℕ) :
    ((coprimeModP 3 (1 + M)).card : ℝ) = 2 * (3 : ℝ) ^ M := by
  have hp : Nat.Prime 3 := by decide
  induction M with
  | zero =>
    have h1 : (coprimeModP 3 1).card = 2 := by decide
    simp [h1]
  | succ M ih =>
    rw [show 1 + (M + 1) = (1 + M) + 1 by omega,
      coprimeModP_card_succ_eq hp (by omega : 1 ≤ 1 + M), ih, pow_succ']; norm_num; ring

lemma sde_p3_step_l1_subde :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ p_deg : ℕ, 1 ≤ p_deg → ∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ M : ℕ,
      (∑ x₀ ∈ coprimeModP 3 (1 + M), ∑ j ∈ Finset.range 3,
        |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
          statSyracuseDensity 3 c 1 M x₀|) /
        ((coprimeModP 3 (1 + (M + 1))).card : ℝ) ≤
        Real.exp (c₁ * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) / (((M + 1 : ℕ) : ℝ) ^ p_deg) := by
  obtain ⟨c₁, hc1_pos, hstep_de⟩ :=
    twisted_liftDiffC_l1_subdouble_exp_decay_aux CollatzAnalytic.tao_twisted_proposition_1_17_subdouble_exp
  refine ⟨c₁, hc1_pos, fun p_deg hp1 {c} hc M => ?_⟩
  have hp : Nat.Prime 3 := by decide
  have hlift_abs : ∑ x₀ ∈ coprimeModP 3 (1 + M), ∑ j ∈ Finset.range 3,
        |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) - statSyracuseDensity 3 c 1 M x₀| =
      ∑ r ∈ coprimeModP 3 (1 + (M + 1)),
        |statSyracuseDensity 3 c 1 (M + 1) r - statSyracuseDensity 3 c 1 M (r % 3 ^ (1 + M))| := by
    rw [sde_coprimeModP_sum_lift hp]
    refine Finset.sum_congr rfl fun x₀ hx₀ => Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hx₀).1]
  rw [hlift_abs]
  have hsum_c : ∑ r ∈ coprimeModP 3 (1 + (M + 1)),
        |statSyracuseDensity 3 c 1 (M + 1) r - statSyracuseDensity 3 c 1 M (r % 3 ^ (1 + M))| =
      ∑ y ∈ coprimeModP 3 (1 + (M + 1)),
        |statSyracuseDensity 3 1 1 (M + 1) y - statSyracuseDensity 3 1 1 M (y % 3 ^ (1 + M))| := by
    have ⟨hmem, hinj, hsurj⟩ := mulModP_mem_and_bij hp hc (by omega : 1 ≤ 1 + (M + 1))
    have himg : (coprimeModP 3 (1 + (M + 1))).image (mulModP 3 c (1 + (M + 1))) =
        coprimeModP 3 (1 + (M + 1)) :=
      Finset.eq_of_subset_of_card_le
        (fun _ hx => by rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩; exact hmem y hy)
        (Finset.card_le_card fun r hr => by
          obtain ⟨y, hy, hmy⟩ := hsurj r hr; exact Finset.mem_image.mpr ⟨y, hy, hmy⟩)
    conv_lhs => rw [← himg]
    rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun y hy => ?_
    rw [statSyracuseDensity_mulModP_eq hp (by decide) hc one_pos (M + 1) y hy,
      mulModP_mod_dvd hp (by omega : 1 + M ≤ 1 + (M + 1)),
      statSyracuseDensity_mulModP_eq hp (by decide) hc one_pos M (y % 3 ^ (1 + M))
        (mod_pow_mem_coprimeModP hp (by omega) hy)]
  rw [hsum_c]
  have hd_eq : ∀ (k r : ℕ), r ∈ coprimeModP 3 (1 + k) →
      statSyracuseDensity 3 1 1 k r =
        ((coprimeModP 3 (1 + k)).card : ℝ) * syracIterDist (1 + k) (1 + k) (r : ZMod (3 ^ (1 + k))) := by
    intro k r hr
    rw [statSyracuseDensity_three_one_eq_kirchhoffWeight (by decide) hr,
      kirchhoffWeight_pos_one_eq_two_div_21_towerEigVec (1 + k) (by omega) r,
      towerEigVec_eq_seven_mul_three_pow_syracIterDist (by omega) r,
      sde_card_three k, show 1 + k = k + 1 by omega, pow_succ']; ring
  have hrew : (∑ y ∈ coprimeModP 3 (1 + (M + 1)),
        |statSyracuseDensity 3 1 1 (M + 1) y - statSyracuseDensity 3 1 1 M (y % 3 ^ (1 + M))|) /
        ((coprimeModP 3 (1 + (M + 1))).card : ℝ) =
      ∑ y ∈ coprimeModP 3 (1 + (M + 1)),
        |syracIterDist (1 + M + 1) (1 + M + 1) (y : ZMod (3 ^ (1 + M + 1))) -
          (1 / 3 : ℝ) * syracIterDist (1 + M) (1 + M)
            (projMod3Pow (1 + M + 1) (1 + M) (Nat.le_succ _) (y : ZMod (3 ^ (1 + M + 1))))| := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y hy => ?_
    rw [hd_eq (M + 1) y hy, hd_eq M (y % 3 ^ (1 + M)) (mod_pow_mem_coprimeModP hp (by omega) hy),
      show 1 + (M + 1) = (1 + M) + 1 by omega, coprimeModP_card_succ_eq hp (by omega : 1 ≤ 1 + M)]
    have hproj : projMod3Pow (1 + M + 1) (1 + M) (Nat.le_succ _) (y : ZMod (3 ^ (1 + M + 1))) =
        ((y % 3 ^ (1 + M) : ℕ) : ZMod (3 ^ (1 + M))) := by
      rw [map_natCast]; conv_lhs => rw [← Nat.div_add_mod y (3 ^ (1 + M))]
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    rw [hproj]
    have hpos_c : (0 : ℝ) < ((coprimeModP 3 (1 + M)).card : ℝ) := by
      exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)).card_pos
    rw [show ((3 : ℕ) : ℝ) * ((coprimeModP 3 (1 + M)).card : ℝ) *
          syracIterDist (1 + M + 1) (1 + M + 1) (y : ZMod (3 ^ (1 + M + 1))) -
        ((coprimeModP 3 (1 + M)).card : ℝ) *
          syracIterDist (1 + M) (1 + M) ((y % 3 ^ (1 + M) : ℕ) : ZMod (3 ^ (1 + M))) =
      (3 * ((coprimeModP 3 (1 + M)).card : ℝ)) *
        (syracIterDist (1 + M + 1) (1 + M + 1) (y : ZMod (3 ^ (1 + M + 1))) -
          (1 / 3 : ℝ) * syracIterDist (1 + M) (1 + M)
            ((y % 3 ^ (1 + M) : ℕ) : ZMod (3 ^ (1 + M)))) by push_cast; ring,
      abs_mul, abs_of_pos (by linarith), show ((3 : ℕ) : ℝ) = 3 by norm_num,
      mul_div_cancel_left₀ _ (by linarith)]
  rw [hrew]
  have hinj_z : Set.InjOn (fun y : ℕ => (y : ZMod (3 ^ (1 + M + 1))))
      (coprimeModP 3 (1 + (M + 1)) : Set ℕ) := fun _ h1 _ h2 heq => by
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by rw [show 1 + M + 1 = 1 + (M + 1) by omega]; exact (coprimeModP_mem_iff.mp h1).1),
      Nat.mod_eq_of_lt (by rw [show 1 + M + 1 = 1 + (M + 1) by omega]; exact (coprimeModP_mem_iff.mp h2).1)] at hv
  let g : ZMod (3 ^ (1 + M + 1)) → ℝ := fun w =>
    |syracIterDist (1 + M + 1) (1 + M + 1) w -
      (1 / 3 : ℝ) * syracIterDist (1 + M) (1 + M) (projMod3Pow (1 + M + 1) (1 + M) (Nat.le_succ _) w)|
  have hle_univ : ∑ y ∈ coprimeModP 3 (1 + (M + 1)), g (y : ZMod (3 ^ (1 + M + 1))) ≤
      ∑ w : ZMod (3 ^ (1 + M + 1)), g w :=
    (Finset.sum_image (f := g) hinj_z).symm.le.trans (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
  have ht := hstep_de p_deg hp1 0 (1 + M)
  have hsd0 : ∀ k : ℕ, ∀ u : ZMod (3 ^ k), syrTwistedDist k 0 u = (syracIterDist k k u : ℂ) := fun k u => by
    unfold syrTwistedDist syracIterDist
    rw [← geomTupleExpect_ofReal k 1 (by norm_num) _ (fun _ _ _ => by split_ifs <;> norm_num)]
    exact geomTupleExpect_congr_len k _ _ fun _ _ => by split_ifs <;> simp
  simp_rw [show twistedStepChar 0 = 1 by simp [twistedStepChar]; norm_num, mul_one, hsd0] at ht
  have hnorm_eq : ∀ w : ZMod (3 ^ (1 + M + 1)),
      ‖(syracIterDist (1 + M + 1) (1 + M + 1) w : ℂ) -
        (1 / 3 : ℂ) * (syracIterDist (1 + M) (1 + M)
          (projMod3Pow (1 + M + 1) (1 + M) (Nat.le_succ _) w) : ℂ)‖ = g w := fun w => by
    rw [show (syracIterDist (1 + M + 1) (1 + M + 1) w : ℂ) -
          (1 / 3 : ℂ) * (syracIterDist (1 + M) (1 + M)
            (projMod3Pow (1 + M + 1) (1 + M) (Nat.le_succ _) w) : ℂ) =
        ((syracIterDist (1 + M + 1) (1 + M + 1) w -
          (1 / 3 : ℝ) * syracIterDist (1 + M) (1 + M)
            (projMod3Pow (1 + M + 1) (1 + M) (Nat.le_succ _) w) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hnorm_eq] at ht
  exact hle_univ.trans (ht.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : M + 1 ≤ 1 + M + 1)) p_deg)))

lemma sde_tangentChi2_bounds {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (M x₀ : ℕ)
    (hx₀ : x₀ ∈ coprimeModP 3 (1 + M)) :
    tangentChi2 3 c 1 M x₀ ≤ (5 / 7 : ℝ) * (statSyracuseDensity 3 c 1 M x₀)⁻¹ *
      ((∑ j ∈ Finset.range 3, |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
        statSyracuseDensity 3 c 1 M x₀|) / 3) ∧
    tangentChi2 3 c 1 M x₀ ≤ (25 / 49 : ℝ) := by
  have hx_pos := statSyracuseDensity_three_one_pos hc hx₀
  have htd := statSyracuseDensity_three_one_tree_doubling_sandwich hc
  have hpt : ∀ j ∈ Finset.range 3,
      |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) /
        statSyracuseDensity 3 c 1 M x₀ - 1| ≤ 5 / 7 := fun j hj => by
    have hmem_fib : x₀ + j * 3 ^ (1 + M) ∈ coprimeModP 3 (1 + M + 1) := by
      simpa [show 1 + M + 1 = 1 + (M + 1) by omega] using
        sde_fib_mem_coprimeModP hx₀ (Finset.mem_range.mp hj)
    have ⟨hl, hh⟩ := htd M (x₀ + j * 3 ^ (1 + M)) hmem_fib
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hx₀).1] at hl hh
    exact abs_le.mpr ⟨by linarith [(le_div_iff₀ hx_pos).mpr hl], by linarith [(div_le_iff₀ hx_pos).mpr hh]⟩
  refine ⟨?_, ?_⟩
  · unfold tangentChi2; norm_num
    have hle : ∑ j ∈ Finset.range 3,
        (statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) /
          statSyracuseDensity 3 c 1 M x₀ - 1) ^ 2 ≤
        ∑ j ∈ Finset.range 3, (5 / 7 : ℝ) * (statSyracuseDensity 3 c 1 M x₀)⁻¹ *
          |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
            statSyracuseDensity 3 c 1 M x₀| :=
      Finset.sum_le_sum fun j hj => by
        have h := hpt j hj
        have hsq : (statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) /
            statSyracuseDensity 3 c 1 M x₀ - 1) ^ 2 ≤
            (5 / 7 : ℝ) * |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) /
              statSyracuseDensity 3 c 1 M x₀ - 1| := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) /
            statSyracuseDensity 3 c 1 M x₀ - 1)]
        refine hsq.trans_eq ?_
        rw [show statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) /
              statSyracuseDensity 3 c 1 M x₀ - 1 =
            (statSyracuseDensity 3 c 1 M x₀)⁻¹ *
              (statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
                statSyracuseDensity 3 c 1 M x₀) by field_simp [hx_pos.ne'],
          abs_mul, abs_of_pos (inv_pos.mpr hx_pos)]; ring
    rw [← Finset.mul_sum] at hle
    exact (div_le_div_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring)
  · unfold tangentChi2; norm_num
    have hle : ∑ j ∈ Finset.range 3,
        (statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) /
          statSyracuseDensity 3 c 1 M x₀ - 1) ^ 2 ≤
        ∑ _j ∈ Finset.range 3, (25 / 49 : ℝ) :=
      Finset.sum_le_sum fun j hj => by
        have := hpt j hj; rw [← sq_abs]
        nlinarith [abs_nonneg (statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) /
          statSyracuseDensity 3 c 1 M x₀ - 1)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle; linarith

end
end CollatzSynthesis.SubDoubleExpStepAbsorption

/- APAF Bioinformatics | SubDoubleExpStepAbsorption.lean | Approved | 2026-12-28 -/
