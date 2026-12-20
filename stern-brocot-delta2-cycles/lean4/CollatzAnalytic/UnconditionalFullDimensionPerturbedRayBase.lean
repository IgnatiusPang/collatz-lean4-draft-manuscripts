/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.BallotShellParsevalBase
import CollatzAnalytic.BallotSlackConcentrationBase
import CollatzAnalytic.UnconditionalArbitraryNodeMinLoud3Base
import CollatzAnalytic.UnconditionalHighRayBallotVanishingBase

/-!
# Unconditional Full-Dimension `2^{\lfloor (1 - ε) L \rfloor}` Perturbed-Ray Core (`#608` Base 4)

Combines exact prefix-suffix adelic splitting (Theorem 3A), arbitrary-node `minLoud3` ratio
decay (Theorem 3B), and Raney + exponential-tilt ballot-slack concentration (Theorems 2A-2B)
to prove unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`) on the
actual unweighted Collatz strict-ballot tree `C_L`:
- **Theorem 4A (`unconditional_perturbed_smooth_ray_sublinear_vanishing`):**
  Uniform `o(1)` vanishing for `r_base + 2^{L - t₀} * b` (sublinear `K(L) = o(L)`, arbitrary `b`).
- **Theorem 4B (`unconditional_perturbed_smooth_ray_linear_cofactor_gap`):**
  Uniform spectral gap `< 1` for `0 < δ₃ ≤ ε^2 * deltaBL3 / 32` (arbitrary `b`).
- **Theorem 4C (`unconditional_full_dimension_zero_collision_ballot_vanishing`):**
  Explicit zero-collision `Finset (ZMod (2^L))` witness of cardinality `2^{\lfloor (1 - ε) L \rfloor}`
  on which `‖ballotNu 0 0 L r‖ < η` (and fixed nonzero shift `c * r`).
-/

namespace CollatzAnalytic.UnconditionalFullDimensionPerturbedRayBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.ThreeAdicBallotTransferAndForcingBase
open CollatzAnalytic.AdelicPrefixSuffixSplittingBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.BallotSlackConcentrationBase
open CollatzAnalytic.UnconditionalMinLoud3RatioBase
open CollatzAnalytic.UnconditionalArbitraryNodeMinLoud3Base
open CollatzAnalytic.UnconditionalHighRayBallotVanishingBase

/-! ## 1. Helper Lemmas: Slack Tail Vanishing & Split Assembly -/

private lemma exp_neg_rpow_poly_tendsto_zero {c : ℝ} (hc : 0 < c) {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ L : ℕ in Filter.atTop,
      (L : ℝ) ^ d * Real.exp (-c * (L : ℝ) ^ (1 / 3 : ℝ)) < 1 := by
  -- Use x^(3d + 3) / (3d + 3)! ≤ exp x for x = c * L^(1/3)
  set n : ℕ := 3 * d + 3
  have hn_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  let M : ℝ := (n.factorial : ℝ) / c ^ n + 1
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (M ^ 3) + 1)] with L hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  set s : ℝ := (L : ℝ) ^ (1 / 3 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hL_pos _
  have hs_cube : s ^ 3 = (L : ℝ) := by
    dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hM_lt_s : M < s := by
    have h1 : M ^ 3 < (L : ℝ) := by
      have hc1 : M ^ 3 ≤ (Nat.ceil (M ^ 3) : ℝ) := Nat.le_ceil _
      have hLr : (Nat.ceil (M ^ 3) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    by_contra hge; push Not at hge
    have : s ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hs_pos.le hge 3
    linarith
  set x : ℝ := c * s
  have hx_pos : 0 < x := by positivity
  have hpow_le : x ^ n / (n.factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx_pos.le n
  have h1 : (L : ℝ) ^ d < x ^ n / (n.factorial : ℝ) := by
    have hL_eq : (L : ℝ) ^ d = s ^ (3 * d) := by
      rw [← hs_cube, ← pow_mul]
    rw [hL_eq, lt_div_iff₀ hn_pos]
    have hxn : x ^ n = c ^ n * s ^ (3 * d) * s ^ 3 := by
      dsimp only [x, n]; rw [mul_pow, pow_add]; ring
    rw [hxn]
    have hs3 : (n.factorial : ℝ) / c ^ n < s ^ 3 := by
      have hM_ge1 : 1 ≤ M := by dsimp only [M]; linarith [div_nonneg hn_pos.le (pow_nonneg hc.le n)]
      have hM_lt : (n.factorial : ℝ) / c ^ n < M := by dsimp only [M]; linarith
      have hM_le_cube : M ≤ M ^ 3 := by
        have hM2 : M ≤ M * M := by nlinarith only [hM_ge1]
        have : M * M ≤ M * M * M := by nlinarith only [hM_ge1, hM2]
        nlinarith only [hM2, this]
      have hcube : M ^ 3 < s ^ 3 := pow_lt_pow_left₀ hM_lt_s (by linarith) (by decide)
      linarith
    have hcs : (n.factorial : ℝ) < c ^ n * s ^ 3 := by
      rwa [div_lt_iff₀ (pow_pos hc n), mul_comm] at hs3
    have hsd_pos : 0 < s ^ (3 * d) := pow_pos hs_pos _
    nlinarith only [hcs, hsd_pos]
  have h2 : (L : ℝ) ^ d < Real.exp x := h1.trans_le hpow_le
  rw [show -c * (L : ℝ) ^ (1 / 3 : ℝ) = -x by dsimp only [x, s]; ring,
    Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos x)]
  exact h2

lemma slack_tail_lt_of_rpow23 {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in Filter.atTop,
      ∀ (t₀ G : ℕ), t₀ ≤ L → Nat.ceil ((L : ℝ) ^ (2 / 3 : ℝ)) ≤ G →
        (L : ℝ) * ((L : ℝ) + 1) * (3 / 5 : ℝ) ^ (G / 2) +
        (L : ℝ) * ((L : ℝ) + 1) ^ 3 *
          Real.exp (-(min 1 ((G : ℝ) / (L : ℝ))) * ((G : ℝ) / 2 - 1) +
            (min 1 ((G : ℝ) / (L : ℝ))) ^ 2 * (t₀ : ℝ) / 4) < η := by
  have h1 := exp_neg_rpow_poly_tendsto_zero (c := (1 / 4 : ℝ)) (by norm_num) (d := 5) (by decide)
  let C1 : ℝ := 32 * Real.exp 1 / η + 1
  have h2 := exp_neg_rpow_poly_tendsto_zero (c := (1 / 8 : ℝ)) (by norm_num) (d := 6) (by decide)
  filter_upwards [h1, h2, Filter.eventually_ge_atTop (max 64 (Nat.ceil C1 + 1))] with L hL1 hL2 hL64
  intro t₀ G ht₀ hG
  have hL_ge64 : (64 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hL64)
  have hL_geC : C1 < (L : ℝ) := by
    have : Nat.ceil C1 + 1 ≤ L := le_trans (le_max_right _ _) hL64
    have hc : C1 ≤ (Nat.ceil C1 : ℝ) := Nat.le_ceil _
    have hr : (Nat.ceil C1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast this
    linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hL13_ge4 : (4 : ℝ) ≤ (L : ℝ) ^ (1 / 3 : ℝ) := by
    have h64 : (64 : ℝ) ^ (1 / 3 : ℝ) = 4 := by
      rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
    rw [← h64]; exact Real.rpow_le_rpow (by norm_num) hL_ge64 (by norm_num)
  have hL23_eq : (L : ℝ) ^ (2 / 3 : ℝ) = ((L : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hG_ge : (L : ℝ) ^ (2 / 3 : ℝ) ≤ (G : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hG)
  have hG_ge16 : (16 : ℝ) ≤ (G : ℝ) := by nlinarith [hL23_eq, hL13_ge4]
  have hG_div2 : (G : ℝ) / 2 - 1 ≤ ((G / 2 : ℕ) : ℝ) := by
    have : G ≤ 2 * (G / 2) + 1 := by omega
    have : (G : ℝ) ≤ 2 * ((G / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have h35_le : (3 / 5 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have : Real.exp (1 / 2 : ℝ) ≤ (5 / 3 : ℝ) := by
      have ht := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (by decide : 0 < 3)
      have hup := (abs_le.mp ht).2
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hup
      norm_num [Nat.factorial] at hup; linarith
    rw [Real.exp_neg]
    calc (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ := by norm_num
      _ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := inv_anti₀ (Real.exp_pos _) this
  have hterm1 : (L : ℝ) * ((L : ℝ) + 1) * (3 / 5 : ℝ) ^ (G / 2) < η / 2 := by
    have hp : (3 / 5 : ℝ) ^ (G / 2) ≤ Real.exp (-(1 / 4 : ℝ) * (L : ℝ) ^ (1 / 3 : ℝ)) := by
      calc (3 / 5 : ℝ) ^ (G / 2)
          ≤ (Real.exp (-(1 / 2 : ℝ))) ^ (G / 2) := pow_le_pow_left₀ (by norm_num) h35_le _
        _ = Real.exp (((G / 2 : ℕ) : ℝ) * (-(1 / 2 : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (-(1 / 4 : ℝ) * (L : ℝ) ^ (1 / 3 : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have h16 : (L : ℝ) ^ (1 / 3 : ℝ) ≤ (L : ℝ) ^ (2 / 3 : ℝ) := by
              rw [hL23_eq]; nlinarith
            nlinarith [hG_div2, hG_ge, hG_ge16]
    have hcoeff : (L : ℝ) * ((L : ℝ) + 1) ≤ (2 / C1) * (L : ℝ) ^ 5 := by
      have hL1p : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by linarith
      have hC1_pos : 0 < C1 := by dsimp only [C1]; positivity
      have hL5 : C1 * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 5 := by
        have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_ge64]
        have hL3 : C1 ≤ (L : ℝ) ^ 3 := by
          have : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_ge64]
          nlinarith only [hL_ge64, hL_geC, this]
        calc C1 * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 * (L : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hL3 (sq_nonneg _)
          _ = (L : ℝ) ^ 5 := by ring
      rw [div_mul_eq_mul_div, le_div_iff₀ hC1_pos]
      have hmul := mul_le_mul_of_nonneg_left hL1p hL_pos.le
      calc (L : ℝ) * ((L : ℝ) + 1) * C1 ≤ 2 * (C1 * (L : ℝ) ^ 2) := by
            nlinarith only [hmul, hC1_pos]
        _ ≤ 2 * (L : ℝ) ^ 5 := by linarith
    have hC1_bd : (2 / C1) < η / 2 := by
      have hC1_pos : 0 < C1 := by dsimp only [C1]; positivity
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      rw [div_lt_div_iff₀ hC1_pos (by norm_num)]
      dsimp only [C1]
      have : (32 * Real.exp 1 / η) * η = 32 * Real.exp 1 := div_mul_cancel₀ _ hη.ne'
      nlinarith only [this, he1, hη]
    calc (L : ℝ) * ((L : ℝ) + 1) * (3 / 5 : ℝ) ^ (G / 2)
        ≤ ((2 / C1) * (L : ℝ) ^ 5) * Real.exp (-(1 / 4 : ℝ) * (L : ℝ) ^ (1 / 3 : ℝ)) :=
            mul_le_mul hcoeff hp (by positivity) (by positivity)
      _ = (2 / C1) * ((L : ℝ) ^ 5 * Real.exp (-(1 / 4 : ℝ) * (L : ℝ) ^ (1 / 3 : ℝ))) := by ring
      _ < (2 / C1) * 1 := mul_lt_mul_of_pos_left hL1 (by dsimp only [C1]; positivity)
      _ < η / 2 := by linarith
  have hterm2 : (L : ℝ) * ((L : ℝ) + 1) ^ 3 *
      Real.exp (-(min 1 ((G : ℝ) / (L : ℝ))) * ((G : ℝ) / 2 - 1) +
        (min 1 ((G : ℝ) / (L : ℝ))) ^ 2 * (t₀ : ℝ) / 4) < η / 2 := by
    set t_eta : ℝ := min 1 ((G : ℝ) / (L : ℝ))
    have ht_nn : 0 ≤ t_eta := le_min (by norm_num) (by positivity)
    have ht_le1 : t_eta ≤ 1 := min_le_left _ _
    have ht_leGL : t_eta ≤ (G : ℝ) / (L : ℝ) := min_le_right _ _
    have ht0_r : (t₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast ht₀
    have hexp_le : -t_eta * ((G : ℝ) / 2 - 1) + t_eta ^ 2 * (t₀ : ℝ) / 4 ≤
        1 - (1 / 8 : ℝ) * (L : ℝ) ^ (1 / 3 : ℝ) := by
      have hquad : t_eta ^ 2 * (t₀ : ℝ) / 4 ≤ t_eta * (G : ℝ) / 4 := by
        have h1 : t_eta * (L : ℝ) ≤ (G : ℝ) := (le_div_iff₀ hL_pos).mp ht_leGL
        have h2 : t_eta ^ 2 * (t₀ : ℝ) ≤ t_eta ^ 2 * (L : ℝ) :=
          mul_le_mul_of_nonneg_left ht0_r (sq_nonneg t_eta)
        have h3 : t_eta ^ 2 * (L : ℝ) ≤ t_eta * (G : ℝ) := by
          rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 ht_nn
        linarith
      have hlin : -t_eta * ((G : ℝ) / 2 - 1) + t_eta * (G : ℝ) / 4 =
          t_eta - t_eta * (G : ℝ) / 4 := by ring
      have hprod : (1 / 2 : ℝ) * (L : ℝ) ^ (1 / 3 : ℝ) ≤ t_eta * (G : ℝ) := by
        by_cases hGL : (G : ℝ) / (L : ℝ) ≤ 1
        · have ht_eq : t_eta = (G : ℝ) / (L : ℝ) := min_eq_right hGL
          rw [ht_eq]
          have hsq : (L : ℝ) ^ (4 / 3 : ℝ) ≤ (G : ℝ) ^ 2 := by
            have h := pow_le_pow_left₀ (by positivity) hG_ge 2
            rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le,
              show (2 / 3 : ℝ) * (2 : ℕ) = 4 / 3 by norm_num] at h
            exact h
          have hdiv : (L : ℝ) ^ (1 / 3 : ℝ) ≤ (G : ℝ) ^ 2 / (L : ℝ) := by
            rw [le_div_iff₀ hL_pos]
            have hmul : (L : ℝ) ^ (1 / 3 : ℝ) * (L : ℝ) = (L : ℝ) ^ (4 / 3 : ℝ) := by
              rw [show (L : ℝ) ^ (1 / 3 : ℝ) * (L : ℝ) = (L : ℝ) ^ (1 / 3 : ℝ) * (L : ℝ) ^ (1 : ℝ) by
                rw [Real.rpow_one], ← Real.rpow_add hL_pos]; norm_num
            linarith
          have heq_g : ((G : ℝ) / (L : ℝ)) * (G : ℝ) = (G : ℝ) ^ 2 / (L : ℝ) := by ring
          linarith [Real.rpow_pos_of_pos hL_pos (1 / 3 : ℝ)]
        · push Not at hGL
          have ht_eq : t_eta = 1 := min_eq_left hGL.le
          rw [ht_eq, one_mul]
          have h13L : (L : ℝ) ^ (1 / 3 : ℝ) ≤ (L : ℝ) := by
            have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (L : ℝ))
              (by norm_num : (1 / 3 : ℝ) ≤ 1)
            rwa [Real.rpow_one] at this
          have hGL' : (L : ℝ) < (G : ℝ) := by linarith [(lt_div_iff₀ hL_pos).mp hGL]
          linarith [Real.rpow_pos_of_pos hL_pos (1 / 3 : ℝ)]
      linarith
    have hcoeff : (L : ℝ) * ((L : ℝ) + 1) ^ 3 ≤ (16 / C1) * (L : ℝ) ^ 6 := by
      have hL1_le : ((L : ℝ) + 1) ^ 3 ≤ 8 * (L : ℝ) ^ 3 := by
        have : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by linarith
        calc ((L : ℝ) + 1) ^ 3 ≤ (2 * (L : ℝ)) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
          _ = 8 * (L : ℝ) ^ 3 := by ring
      have hC1_pos : 0 < C1 := by dsimp only [C1]; positivity
      have hL6 : C1 * (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 6 := by
        have hL2 : C1 ≤ (L : ℝ) ^ 2 := by
          have : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_ge64]
          linarith
        calc C1 * (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 2 * (L : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_right hL2 (pow_nonneg hL_pos.le 4)
          _ = (L : ℝ) ^ 6 := by ring
      rw [div_mul_eq_mul_div, le_div_iff₀ hC1_pos]
      have hmul := mul_le_mul_of_nonneg_left hL1_le hL_pos.le
      calc (L : ℝ) * ((L : ℝ) + 1) ^ 3 * C1
          ≤ (L : ℝ) * (8 * (L : ℝ) ^ 3) * C1 := mul_le_mul_of_nonneg_right hmul hC1_pos.le
        _ = 8 * (C1 * (L : ℝ) ^ 4) := by ring
        _ ≤ 8 * (L : ℝ) ^ 6 := by linarith
        _ ≤ 16 * (L : ℝ) ^ 6 := by linarith [pow_nonneg hL_pos.le 6]
    have hC1_bd : (16 / C1) * Real.exp 1 < η / 2 := by
      have hC1_pos : 0 < C1 := by dsimp only [C1]; positivity
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hC1_pos (by norm_num)]
      dsimp only [C1]
      have hmul : (32 * Real.exp 1 / η) * η = 32 * Real.exp 1 := div_mul_cancel₀ _ hη.ne'
      calc 16 * Real.exp 1 * 2 = 32 * Real.exp 1 := by ring
        _ = (32 * Real.exp 1 / η) * η := hmul.symm
        _ < (32 * Real.exp 1 / η + 1) * η := by nlinarith only [hη]
        _ = η * (32 * Real.exp 1 / η + 1) := by ring
    calc (L : ℝ) * ((L : ℝ) + 1) ^ 3 * Real.exp (-t_eta * ((G : ℝ) / 2 - 1) + t_eta ^ 2 * (t₀ : ℝ) / 4)
        ≤ ((16 / C1) * (L : ℝ) ^ 6) * Real.exp (1 - (1 / 8 : ℝ) * (L : ℝ) ^ (1 / 3 : ℝ)) :=
            mul_le_mul hcoeff (Real.exp_le_exp.mpr hexp_le) (by positivity) (by positivity)
      _ = ((16 / C1) * Real.exp 1) * ((L : ℝ) ^ 6 * Real.exp (-(1 / 8 : ℝ) * (L : ℝ) ^ (1 / 3 : ℝ))) := by
            rw [show 1 - (1 / 8 : ℝ) * (L : ℝ) ^ (1 / 3 : ℝ) =
              1 + (-(1 / 8 : ℝ) * (L : ℝ) ^ (1 / 3 : ℝ)) by ring, Real.exp_add]; ring
      _ < ((16 / C1) * Real.exp 1) * 1 := mul_lt_mul_of_pos_left hL2 (by dsimp only [C1]; positivity)
      _ < η / 2 := by linarith
  linarith

/-- Split assembly combining Theorem 3A, Theorem 3B (`node_le_exp`), and Theorem 2B (slack tail). -/
lemma norm_ballotNu_perturbed_split_bound
    {L t₀ u v a K_a G D_3 : ℕ} {r_base b : ℤ} {ε M_ratio η_tilt : ℝ}
    (hL : 1 ≤ L) (ht₀ : t₀ ≤ L) (hu : u ≤ L) (ht₀_stop : t₀ ≤ L - u)
    (hv : 3 ^ v ≤ 2 ^ L) (hr_eq : r_base.natAbs = 2 ^ u * a * 3 ^ v)
    (hr_bd : (r_base.natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)))
    (hε_pos : 0 < ε) (ha_odd : Odd a) (ha3 : ¬ (3 ∣ a)) (ha_lt : a < 3 ^ K_a)
    (hG8 : 8 ≤ G) (hv_lo : ballotMinM t₀ ≤ v + G)
    (hD5 : 5 ≤ D_3) (hdepth : 3 ^ (v + D_3 + 11) ≤ 2 ^ (L - u))
    (hMR_pos : 1 ≤ M_ratio) (htD : ((L - u : ℕ) : ℝ) ≤ M_ratio * (D_3 : ℝ))
    (hQ_ge : Real.exp (Real.exp 17) ≤ (D_3 : ℝ) / ((K_a : ℝ) + 4 * (G : ℝ) + 37))
    (hMR_le : 8 * M_ratio * ((D_3 : ℝ) / ((K_a : ℝ) + 4 * (G : ℝ) + 37)) ≤
      16 * ((D_3 : ℝ) / ((K_a : ℝ) + 4 * (G : ℝ) + 37)) ^ 2)
    (hη0 : 0 ≤ η_tilt) (hη1 : η_tilt ≤ 1) :
    let Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 4 * (G : ℝ) + 37)
    ‖ballotNu 0 0 L (((r_base + (2 : ℤ) ^ (L - t₀) * b : ℤ) : ZMod (2 ^ L)))‖ ≤
      2 * Real.pi * (L : ℝ) / (3 * (2 : ℝ) ^ ((ε / 2) * (L : ℝ))) +
      Real.exp (-(2 * cRatioBL3) * (Real.log Q / Real.log (Real.log Q))) +
      ((L : ℝ) * ((L : ℝ) + 1) * (3 / 5 : ℝ) ^ (G / 2) +
        (L : ℝ) * ((L : ℝ) + 1) ^ 3 *
          Real.exp (-η_tilt * ((G : ℝ) / 2 - 1) + η_tilt ^ 2 * (t₀ : ℝ) / 4)) := by
  dsimp only
  set Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 4 * (G : ℝ) + 37)
  set E_node : ℝ := Real.exp (-(2 * cRatioBL3) * (Real.log Q / Real.log (Real.log Q)))
  set s : ℕ := L - t₀
  have hLs : t₀ + s = L := by omega
  have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (by simp : 2 ^ 0 ≤ 3 ^ 0)
  have hsplit := norm_ballotNu_perturbed_ray_le_prefix_suffix_split hL ht₀ hu hv hr_eq b
  have htr_err : 2 * Real.pi * (r_base.natAbs : ℝ) * (L : ℝ) / (3 * (2 : ℝ) ^ L) ≤
      2 * Real.pi * (L : ℝ) / (3 * (2 : ℝ) ^ ((ε / 2) * (L : ℝ))) := by
    have h2e : (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) * (2 : ℝ) ^ ((ε / 2) * (L : ℝ)) = (2 : ℝ) ^ L := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (1 - ε / 2) * (L : ℝ) + (ε / 2) * (L : ℝ) = (L : ℝ) by ring, Real.rpow_natCast]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpiL_nn : 0 ≤ 2 * Real.pi * (L : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hr_bd (by positivity : 0 ≤ (2 : ℝ) ^ ((ε / 2) * (L : ℝ))),
      mul_le_mul_of_nonneg_left h2e.le hpiL_nn]
  have hpart := (Finset.sum_filter_add_sum_filter_not (ballotFinset 0 0 t₀)
    (fun w_top => ballotMinM t₀ + G ≤ finOnes t₀ w_top)
    (fun w_top => ‖ballotFourierSum3 (L - u) v a t₀ (finOnes t₀ w_top) s‖)).symm
  have hgood_bd :
      ∑ w_top ∈ (ballotFinset 0 0 t₀).filter (fun w => ¬ (ballotMinM t₀ + G ≤ finOnes t₀ w)),
        ‖ballotFourierSum3 (L - u) v a t₀ (finOnes t₀ w_top) s‖ ≤
      E_node * (ballotCount 0 0 L : ℝ) := by
    calc _ ≤ ∑ w_top ∈ (ballotFinset 0 0 t₀).filter (fun w => ¬ (ballotMinM t₀ + G ≤ finOnes t₀ w)),
            (ballotCount t₀ (finOnes t₀ w_top) s : ℝ) * E_node := by
            refine Finset.sum_le_sum fun w_top hw => ?_
            have hgood : finOnes t₀ w_top < ballotMinM t₀ + G := by
              have := (Finset.mem_filter.mp hw).2; omega
            have hw_bal := (Finset.mem_filter.mp hw).1
            have hle₀ : 2 ^ t₀ ≤ 3 ^ finOnes t₀ w_top := by
              by_cases ht0z : t₀ = 0
              · subst ht0z; exact Nat.one_le_pow _ 3 (by decide)
              · simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and,
                  IsShiftedStrictBallot, zero_add] at hw_bal
                have hlast := hw_bal ⟨t₀ - 1, by omega⟩
                have hlt_w : 2 ^ t₀ < 3 ^ finOnes t₀ w_top := by
                  have := by simpa [show t₀ - 1 + 1 = t₀ by omega] using hlast
                  exact this
                exact hlt_w.le
            have hm_hi : finOnes t₀ w_top ≤ v + 2 * G := by omega
            have hQ_rw : (D_3 : ℝ) / ((K_a : ℝ) + 2 * ((2 * G : ℕ) : ℝ) + 37) = Q := by
              dsimp only [Q]; push_cast; ring
            have hb := norm_ballotFourierSum3_node_le_exp (L := L) (u := u) (v := v) (a := a)
              (K_a := K_a) (G := 2 * G) (D_3 := D_3) (t₀ := t₀) (m₀ := finOnes t₀ w_top)
              (M_ratio := M_ratio) hu ht₀_stop hle₀ ha_odd ha3 ha_lt (by omega) hm_hi hD5 hdepth
              hMR_pos htD (by rwa [hQ_rw]) (by rwa [hQ_rw])
            dsimp only at hb; rwa [hQ_rw] at hb
      _ ≤ ∑ w_top ∈ ballotFinset 0 0 t₀, (ballotCount t₀ (finOnes t₀ w_top) s : ℝ) * E_node :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (∑ w_top ∈ ballotFinset 0 0 t₀, ballotCount t₀ (finOnes t₀ w_top) s : ℕ) * E_node := by
            rw [← Finset.sum_mul]; norm_cast
      _ = (ballotCount 0 0 L : ℝ) * E_node := by
            congr 1; exact_mod_cast (by
              have hsum := ballotSum_append 0 0 t₀ s (fun _ => (1 : ℕ))
              simp only [zero_add, Finset.sum_const, smul_eq_mul, mul_one] at hsum
              rw [show t₀ + s = L by omega] at hsum
              simpa [ballotCount] using hsum.symm)
      _ = E_node * (ballotCount 0 0 L : ℝ) := mul_comm _ _
  have hbad_bd :
      (∑ w_top ∈ (ballotFinset 0 0 t₀).filter (fun w => ballotMinM t₀ + G ≤ finOnes t₀ w),
        ‖ballotFourierSum3 (L - u) v a t₀ (finOnes t₀ w_top) s‖) /
        (ballotCount 0 0 L : ℝ) ≤
      (L : ℝ) * ((L : ℝ) + 1) * (3 / 5 : ℝ) ^ (G / 2) +
      (L : ℝ) * ((L : ℝ) + 1) ^ 3 *
        Real.exp (-η_tilt * ((G : ℝ) / 2 - 1) + η_tilt ^ 2 * (t₀ : ℝ) / 4) := by
    have h1 : ∑ w_top ∈ (ballotFinset 0 0 t₀).filter (fun w => ballotMinM t₀ + G ≤ finOnes t₀ w),
          ‖ballotFourierSum3 (L - u) v a t₀ (finOnes t₀ w_top) s‖ ≤
        (((ballotFinset 0 0 L).filter
          (fun w => ballotMinM t₀ + G ≤ onesTotal t₀ (extWord L w))).card : ℝ) := by
      have hcard_eq :
          (((ballotFinset 0 0 L).filter
            (fun w => ballotMinM t₀ + G ≤ onesTotal t₀ (extWord L w))).card : ℕ) =
          ∑ w_top ∈ (ballotFinset 0 0 t₀).filter (fun w => ballotMinM t₀ + G ≤ finOnes t₀ w),
            ballotCount t₀ (finOnes t₀ w_top) s := by
        have haux : ∀ (t₁ s₁ : ℕ),
            (((ballotFinset 0 0 (t₁ + s₁)).filter
              (fun w => ballotMinM t₁ + G ≤ onesTotal t₁ (extWord (t₁ + s₁) w))).card : ℕ) =
            ∑ w_top ∈ (ballotFinset 0 0 t₁).filter (fun w => ballotMinM t₁ + G ≤ finOnes t₁ w),
              ballotCount t₁ (finOnes t₁ w_top) s₁ := by
          intro t₁ s₁
          have hsum := ballotSum_append 0 0 t₁ s₁
            (fun w => if ballotMinM t₁ + G ≤ onesTotal t₁ (extWord (t₁ + s₁) w) then (1 : ℕ) else 0)
          simp only [zero_add] at hsum
          rw [Finset.sum_boole] at hsum
          rw [show ((ballotFinset 0 0 (t₁ + s₁)).filter _).card = _ from by exact_mod_cast hsum]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          have hcongr : ∀ w₂ : Fin s₁ → Bool,
              onesTotal t₁ (extWord (t₁ + s₁) (appendWord w₁ w₂)) = finOnes t₁ w₁ := fun w₂ => by
            simpa [finOnes] using onesTotal_appendWord_left w₁ w₂ le_rfl
          simp_rw [hcongr]
          split_ifs <;> simp [ballotCount]
        have hx := haux t₀ s
        rw [hLs] at hx
        exact hx
      rw [hcard_eq]; push_cast
      exact Finset.sum_le_sum fun w_top _ => norm_ballotFourierSum3_le_count _ _ _ _ _ _
    refine (div_le_div_of_nonneg_right h1 hcnt_pos.le).trans ?_
    exact actual_ballot_slack_tail_concentration_bound hL ht₀ (by omega) hη0 hη1
  have hsum_div :
      (∑ w_top ∈ ballotFinset 0 0 t₀,
        ‖ballotFourierSum3 (L - u) v a t₀ (finOnes t₀ w_top) s‖) / (ballotCount 0 0 L : ℝ) ≤
      E_node +
      ((L : ℝ) * ((L : ℝ) + 1) * (3 / 5 : ℝ) ^ (G / 2) +
        (L : ℝ) * ((L : ℝ) + 1) ^ 3 *
          Real.exp (-η_tilt * ((G : ℝ) / 2 - 1) + η_tilt ^ 2 * (t₀ : ℝ) / 4)) := by
    rw [hpart, add_div, add_comm]
    exact add_le_add ((div_le_iff₀ hcnt_pos).mpr hgood_bd) hbad_bd
  linarith

lemma smooth_ray_depth_extract_half {L u v a D_3 : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 2) (ha_pos : 1 ≤ a)
    (hr_bd : ((2 ^ u * a * 3 ^ v : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)))
    (hD_bd : (D_3 : ℝ) + 11 ≤ ε * (L : ℝ) / 4) :
    u ≤ L ∧ 3 ^ v ≤ 2 ^ L ∧ 3 ^ (v + D_3 + 11) ≤ 2 ^ (L - u) := by
  have h2u_le : (2 : ℝ) ^ u ≤ (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) := by
    have h1 : (2 ^ u : ℕ) ≤ 2 ^ u * a * 3 ^ v :=
      (Nat.le_mul_of_pos_right _ ha_pos).trans (Nat.le_mul_of_pos_right _ (by positivity))
    exact (by exact_mod_cast h1 : (2 : ℝ) ^ u ≤ _).trans hr_bd
  have hu_le : u ≤ L := by
    have h1 : (2 : ℝ) ^ u ≤ (2 : ℝ) ^ L :=
      h2u_le.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by exact_mod_cast h1)
  have h3v_le_2L : 3 ^ v ≤ 2 ^ L := by
    have h1 : (3 ^ v : ℕ) ≤ 2 ^ u * a * 3 ^ v := by
      calc 3 ^ v = 1 * 3 ^ v := (one_mul _).symm
        _ ≤ (2 ^ u * a) * 3 ^ v := Nat.mul_le_mul_right _ (Nat.mul_pos (by positivity) ha_pos)
    have h2 : (3 : ℝ) ^ v ≤ (2 : ℝ) ^ L :=
      ((by exact_mod_cast h1 : (3 : ℝ) ^ v ≤ _).trans hr_bd).trans
        (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    exact_mod_cast h2
  have h3_le_4 : (3 : ℝ) ^ (D_3 + 11) ≤ (2 : ℝ) ^ ((ε / 2) * (L : ℝ)) := by
    calc (3 : ℝ) ^ (D_3 + 11) ≤ (4 : ℝ) ^ (D_3 + 11) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (2 : ℝ) ^ (2 * ((D_3 : ℝ) + 11)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast]
          push_cast; rfl
      _ ≤ (2 : ℝ) ^ ((ε / 2) * (L : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2u3v : (2 : ℝ) ^ u * (3 : ℝ) ^ v ≤ (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) :=
    (by exact_mod_cast Nat.mul_le_mul_right (3 ^ v) (Nat.le_mul_of_pos_right (2 ^ u) ha_pos) :
      (2 : ℝ) ^ u * (3 : ℝ) ^ v ≤ _).trans hr_bd
  have hmul : (2 : ℝ) ^ u * (3 : ℝ) ^ (v + D_3 + 11) ≤ (2 : ℝ) ^ L := by
    calc (2 : ℝ) ^ u * (3 : ℝ) ^ (v + D_3 + 11)
        = ((2 : ℝ) ^ u * (3 : ℝ) ^ v) * (3 : ℝ) ^ (D_3 + 11) := by
            rw [show v + D_3 + 11 = v + (D_3 + 11) by omega, pow_add]; ring
      _ ≤ (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) * (2 : ℝ) ^ ((ε / 2) * (L : ℝ)) :=
          mul_le_mul h2u3v h3_le_4 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ L := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            show (1 - ε / 2) * (L : ℝ) + (ε / 2) * (L : ℝ) = (L : ℝ) by ring, Real.rpow_natCast]
  have hnat : 2 ^ u * 3 ^ (v + D_3 + 11) ≤ 2 ^ u * 2 ^ (L - u) := by
    rw [← pow_add, show u + (L - u) = L by omega]; exact_mod_cast hmul
  exact ⟨hu_le, h3v_le_2L, Nat.le_of_mul_le_mul_left hnat (by positivity)⟩

/-! ## 2. Theorems 4A, 4B, & 4C: Full-Dimension Unconditional Perturbed-Ray Vanishing -/

/-- **Theorem 4A (`0` Axioms, Sublinear-Cofactor Perturbed-Ray Vanishing):**
For every `0 < ε ≤ 1 / 2`, every `K(L) = o(L)`, and every `η > 0`, `‖ballotNu 0 0 L (r_base + 2^{L - t₀} * b)‖ < η`
uniformly for all `t₀ ≤ ⌊(1 - ε) L⌋`, all smooth `r_base = ± 2^u * a * 3^v` (`u ≤ ⌊ε L / 4⌋`,
`a < 3^{K L}`, `ballotMinM t₀ ≤ v + K L`, `|r_base| ≤ 2^{(1 - ε / 2) L}`), and **all arbitrary `b : ℤ`**. -/
theorem unconditional_perturbed_smooth_ray_sublinear_vanishing
    (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (K : ℕ → ℕ) (_hK1 : ∀ L, 1 ≤ K L)
    (hsub : Filter.Tendsto (fun L : ℕ => (K L : ℝ) / (L : ℝ)) Filter.atTop (nhds 0)) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ (t₀ u v a : ℕ) (r_base b : ℤ),
        t₀ ≤ Nat.floor ((1 - ε) * (L : ℝ)) →
        u ≤ Nat.floor (ε * (L : ℝ) / 4) →
        r_base.natAbs = 2 ^ u * a * 3 ^ v →
        (r_base.natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) →
        Odd a → ¬ (3 ∣ a) → a < 3 ^ (K L) →
        ballotMinM t₀ ≤ v + K L →
        ‖ballotNu 0 0 L (((r_base + (2 : ℤ) ^ (L - t₀) * b : ℤ) : ZMod (2 ^ L)))‖ < η := by
  intro η hη
  let U : ℝ := max 18 (4 * max (Real.log (3 / η) / cRatioBL3) 1)
  let T : ℝ := max (Real.exp (Real.exp U)) (3 / ε)
  have hK_small : ∀ᶠ L : ℕ in Filter.atTop, (K L : ℝ) / (L : ℝ) < ε / (60 * T) :=
    hsub.eventually (gt_mem_nhds (by positivity))
  have hL23_small : ∀ᶠ L : ℕ in Filter.atTop,
      (L : ℝ) ^ (2 / 3 : ℝ) + 46 ≤ (ε / (60 * T)) * (L : ℝ) := by
    have h1 : ∀ᶠ L : ℕ in Filter.atTop, (L : ℝ) ^ (2 / 3 : ℝ) ≤ (ε / (120 * T)) * (L : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ((120 * T / ε) ^ 3) + 1)] with L hL
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have h120 : (120 * T / ε) ^ 3 ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ L))
      have hL13 : 120 * T / ε ≤ (L : ℝ) ^ (1 / 3 : ℝ) := by
        have hT_pos : 0 < T := by dsimp only [T]; positivity
        have h := Real.rpow_le_rpow (by positivity) h120 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 120 * T / ε),
          show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h
        exact h
      have hmul : (L : ℝ) ^ (2 / 3 : ℝ) * (L : ℝ) ^ (1 / 3 : ℝ) = (L : ℝ) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have h2 := mul_le_mul_of_nonneg_left hL13 (Real.rpow_nonneg hL_pos.le (2 / 3 : ℝ))
      rw [hmul] at h2
      have hT_pos : 0 < T := by dsimp only [T]; positivity
      have hcancel : (ε / (120 * T)) * (120 * T / ε) = 1 := by field_simp [hε_pos.ne', hT_pos.ne']
      calc (L : ℝ) ^ (2 / 3 : ℝ)
          = (L : ℝ) ^ (2 / 3 : ℝ) * (120 * T / ε) * (ε / (120 * T)) := by
              rw [mul_assoc, mul_comm (120 * T / ε), hcancel, mul_one]
        _ ≤ (L : ℝ) * (ε / (120 * T)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (ε / (120 * T)) * (L : ℝ) := by ring
    filter_upwards [h1, Filter.eventually_ge_atTop (Nat.ceil (46 * 120 * T / ε) + 1)] with L hL1 hL2
    have h46 : 46 ≤ (ε / (120 * T)) * (L : ℝ) := by
      have hT_pos : 0 < T := by dsimp only [T]; positivity
      have hle_nat : Nat.ceil (46 * 120 * T / ε) ≤ L := by omega
      have hc : 46 * 120 * T / ε ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hle_nat)
      have hmul : 46 * 120 * T ≤ (L : ℝ) * ε := (div_le_iff₀ hε_pos).mp hc
      have heq : (ε / (120 * T)) * (L : ℝ) = ((L : ℝ) * ε) / (120 * T) := by ring
      rw [heq, le_div_iff₀ (by positivity)]
      linarith
    have hsum : (ε / (120 * T)) * (L : ℝ) + (ε / (120 * T)) * (L : ℝ) = (ε / (60 * T)) * (L : ℝ) := by
      ring
    linarith
  have htr_small := tail_err_lt_half (ε := ε / 2) (η := η / 3) (by positivity) (by positivity)
  have hsl_small := slack_tail_lt_of_rpow23 (η := η / 3) (by positivity)
  have hall : ∀ᶠ L : ℕ in Filter.atTop,
      ∀ (t₀ u v a : ℕ) (r_base b : ℤ),
        t₀ ≤ Nat.floor ((1 - ε) * (L : ℝ)) →
        u ≤ Nat.floor (ε * (L : ℝ) / 4) →
        r_base.natAbs = 2 ^ u * a * 3 ^ v →
        (r_base.natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) →
        Odd a → ¬ (3 ∣ a) → a < 3 ^ (K L) → ballotMinM t₀ ≤ v + K L →
        ‖ballotNu 0 0 L (((r_base + (2 : ℤ) ^ (L - t₀) * b : ℤ) : ZMod (2 ^ L)))‖ < η := by
    filter_upwards [hK_small, hL23_small, htr_small, hsl_small,
      Filter.eventually_ge_atTop (max 64 (Nat.ceil (240 / ε) + 1))] with L hKL hL23 htr hsl hLbig
    intro t₀ u v a r_base b ht₀_fl hu_fl hr_eq hr_bd ha_odd ha3 ha_lt hv_lo
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hL_ge240 : 240 / ε ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (240 / ε) ≤ L))
    have heL_ge : 240 ≤ ε * (L : ℝ) := by
      have := (div_le_iff₀ hε_pos).mp hL_ge240; linarith
    set D_3 : ℕ := Nat.floor (ε * (L : ℝ) / 4 - 11)
    have hD_le : (D_3 : ℝ) + 11 ≤ ε * (L : ℝ) / 4 := by
      linarith [Nat.floor_le (by linarith : 0 ≤ ε * (L : ℝ) / 4 - 11)]
    have hD_ge : ε * (L : ℝ) / 5 ≤ (D_3 : ℝ) := by
      have : ε * (L : ℝ) / 4 - 12 < (D_3 : ℝ) := by
        linarith [Nat.lt_floor_add_one (ε * (L : ℝ) / 4 - 11)]
      have : 12 ≤ ε * (L : ℝ) / 20 := by linarith
      linarith
    have hD5 : 5 ≤ D_3 := by
      have : (5 : ℝ) ≤ (D_3 : ℝ) := by linarith
      exact_mod_cast this
    have ha_pos : 1 ≤ a := by rcases ha_odd with ⟨q, rfl⟩; omega
    have hr_bd' : ((2 ^ u * a * 3 ^ v : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) := by rwa [← hr_eq]
    obtain ⟨hu_le, hv_le, hdepth⟩ := smooth_ray_depth_extract_half hε_pos hε_le ha_pos hr_bd' hD_le
    have ht₀_r : (t₀ : ℝ) ≤ (1 - ε) * (L : ℝ) := by
      have hf : (t₀ : ℝ) ≤ (Nat.floor ((1 - ε) * (L : ℝ)) : ℝ) := by exact_mod_cast ht₀_fl
      exact hf.trans (Nat.floor_le (by nlinarith only [hε_le, hL_pos]))
    have hu_r : (u : ℝ) ≤ ε * (L : ℝ) / 4 := by
      have hf : (u : ℝ) ≤ (Nat.floor (ε * (L : ℝ) / 4) : ℝ) := by exact_mod_cast hu_fl
      exact hf.trans (Nat.floor_le (by positivity))
    have ht₀_le : t₀ ≤ L := by exact_mod_cast (by nlinarith : (t₀ : ℝ) ≤ (L : ℝ))
    have ht₀_stop : t₀ ≤ L - u := by
      have : (t₀ : ℝ) + (u : ℝ) ≤ (L : ℝ) := by nlinarith
      have : t₀ + u ≤ L := by exact_mod_cast this
      omega
    set G : ℕ := max (K L) (max 8 (Nat.ceil ((L : ℝ) ^ (2 / 3 : ℝ))))
    have hG8 : 8 ≤ G := le_trans (le_max_left _ _) (le_max_right _ _)
    have hG_ge23 : Nat.ceil ((L : ℝ) ^ (2 / 3 : ℝ)) ≤ G := le_trans (le_max_right _ _) (le_max_right _ _)
    have hK_leG : K L ≤ G := le_max_left _ _
    have hden_le : (K L : ℝ) + 4 * (G : ℝ) + 37 ≤ (ε / (5 * T)) * (L : ℝ) := by
      have hK_r : (K L : ℝ) < (ε / (60 * T)) * (L : ℝ) := (div_lt_iff₀ hL_pos).mp hKL
      have hG_r : (G : ℝ) ≤ (K L : ℝ) + (L : ℝ) ^ (2 / 3 : ℝ) + 9 := by
        have hc : (Nat.ceil ((L : ℝ) ^ (2 / 3 : ℝ)) : ℝ) ≤ (L : ℝ) ^ (2 / 3 : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have : (G : ℝ) = max (K L : ℝ) (max (8 : ℝ) (Nat.ceil ((L : ℝ) ^ (2 / 3 : ℝ)) : ℝ)) := by
          exact_mod_cast rfl
        rw [this]
        refine max_le (by linarith [Real.rpow_nonneg hL_pos.le (2 / 3 : ℝ)])
          (max_le (by linarith [Nat.cast_nonneg (α := ℝ) (K L), Real.rpow_nonneg hL_pos.le (2 / 3 : ℝ)])
            (by linarith [Nat.cast_nonneg (α := ℝ) (K L)]))
      have hT_pos : 0 < T := by dsimp only [T]; positivity
      have hU_ge18 : (18 : ℝ) ≤ U := le_max_left 18 _
      have hG_bound : (K L : ℝ) + 4 * (G : ℝ) + 37 ≤ 5 * (K L : ℝ) + 4 * ((L : ℝ) ^ (2 / 3 : ℝ) + 46) := by
        linarith only [hG_r]
      have hstep : 5 * (K L : ℝ) + 4 * ((L : ℝ) ^ (2 / 3 : ℝ) + 46) ≤ 9 * ((ε / (60 * T)) * (L : ℝ)) := by
        linarith only [hK_r, hL23]
      have hfrac : 9 * (ε / (60 * T)) ≤ ε / (5 * T) := by
        have : 9 * ε / (60 * T) = 3 * ε / (20 * T) := by ring
        rw [show 9 * (ε / (60 * T)) = 3 * ε / (20 * T) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hε_pos, hT_pos]
      calc (K L : ℝ) + 4 * (G : ℝ) + 37
          ≤ 5 * (K L : ℝ) + 4 * ((L : ℝ) ^ (2 / 3 : ℝ) + 46) := hG_bound
        _ ≤ 9 * ((ε / (60 * T)) * (L : ℝ)) := hstep
        _ = (9 * (ε / (60 * T))) * (L : ℝ) := by ring
        _ ≤ (ε / (5 * T)) * (L : ℝ) := mul_le_mul_of_nonneg_right hfrac hL_pos.le
    set Q : ℝ := (D_3 : ℝ) / ((K L : ℝ) + 4 * (G : ℝ) + 37)
    have hQ_geT : T ≤ Q := by
      dsimp only [Q]
      rw [le_div_iff₀ (by positivity)]
      have hT_pos : 0 < T := by dsimp only [T]; positivity
      have hmul : T * ((ε / (5 * T)) * (L : ℝ)) = ε * (L : ℝ) / 5 := by field_simp [hT_pos.ne']
      nlinarith only [hden_le, hD_ge, hmul]
    have hQ_ge_expU : Real.exp (Real.exp U) ≤ Q := (le_max_left _ _).trans hQ_geT
    have hQ_ge_17 : Real.exp (Real.exp 17) ≤ Q :=
      (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by
        have : (18 : ℝ) ≤ U := le_max_left 18 _
        linarith))).trans hQ_ge_expU
    set M_ratio : ℝ := 6 / ε
    have hMR_pos : 1 ≤ M_ratio := by dsimp only [M_ratio]; rw [one_le_div hε_pos]; linarith
    have htD : ((L - u : ℕ) : ℝ) ≤ M_ratio * (D_3 : ℝ) := by
      have : ((L - u : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L u
      have hM_mul : M_ratio * (ε * (L : ℝ) / 5) = (6 / 5 : ℝ) * (L : ℝ) := by
        dsimp only [M_ratio]; field_simp [hε_pos.ne']
      nlinarith only [this, hD_ge, hM_mul, show (0 : ℝ) < M_ratio by positivity]
    have hMR_le : 8 * M_ratio * Q ≤ 16 * Q ^ 2 := by
      have hQ_3e : 3 / ε ≤ Q := (le_max_right _ _).trans hQ_geT
      have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hQ_3e
      have : 8 * M_ratio = 16 * (3 / ε) := by dsimp only [M_ratio]; ring
      nlinarith only [this, hQ_3e, hQ_pos]
    have hsplit := norm_ballotNu_perturbed_split_bound (L := L) (t₀ := t₀) (u := u) (v := v) (a := a)
      (K_a := K L) (G := G) (D_3 := D_3) (r_base := r_base) (b := b) (ε := ε) (M_ratio := M_ratio)
      (η_tilt := min 1 ((G : ℝ) / (L : ℝ))) (by omega) ht₀_le hu_le ht₀_stop hv_le hr_eq hr_bd
      hε_pos ha_odd ha3 ha_lt hG8 (by omega) hD5 hdepth hMR_pos htD hQ_ge_17 hMR_le
      (le_min (by norm_num) (by positivity)) (min_le_left _ _)
    have hmid_lt : Real.exp (-(2 * cRatioBL3) * (Real.log Q / Real.log (Real.log Q))) < η / 3 := by
      have hlogQ_ge : Real.exp U ≤ Real.log Q := by
        have := Real.log_le_log (Real.exp_pos _) hQ_ge_expU; rwa [Real.log_exp] at this
      have hlogQ_pos : 0 < Real.log Q := lt_of_lt_of_le (Real.exp_pos U) hlogQ_ge
      have hll_ge : U ≤ Real.log (Real.log Q) := by
        have := Real.log_le_log (Real.exp_pos _) hlogQ_ge; rwa [Real.log_exp] at this
      have hll_pos : 0 < Real.log (Real.log Q) :=
        lt_of_lt_of_le (by norm_num : (0 : ℝ) < 18) ((le_max_left 18 _).trans hll_ge)
      have hratio_ge : U / 2 ≤ Real.log Q / Real.log (Real.log Q) := by
        rw [le_div_iff₀ hll_pos]
        have ht := Real.sum_le_exp_of_nonneg hll_pos.le 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at ht
        have hU_ge18 : 18 ≤ Real.log (Real.log Q) := (le_max_left 18 _).trans hll_ge
        have h2 : (Real.log (Real.log Q)) ^ 2 / 2 ≤ Real.exp (Real.log (Real.log Q)) := by
          nlinarith only [ht, hU_ge18]
        rw [Real.exp_log hlogQ_pos] at h2
        nlinarith only [h2, hll_ge, hll_pos]
      have hc_pos := cRatioBL3_pos
      have hU_ge : 4 * (Real.log (3 / η) / cRatioBL3) ≤ U := by
        dsimp only [U]
        exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans (le_max_right _ _)
      have hexp_lt : -(2 * cRatioBL3) * (Real.log Q / Real.log (Real.log Q)) < Real.log (η / 3) := by
        have hmul : 4 * Real.log (3 / η) ≤ cRatioBL3 * U := by
          have := (div_le_iff₀ hc_pos).mp (by linarith : Real.log (3 / η) / cRatioBL3 ≤ U / 4)
          linarith
        have hneg : Real.log (η / 3) = -Real.log (3 / η) := by
          rw [show η / 3 = (3 / η)⁻¹ by field_simp [hη.ne'], Real.log_inv]
        rw [hneg]
        have hstep : cRatioBL3 * U ≤ 2 * cRatioBL3 * (Real.log Q / Real.log (Real.log Q)) := by
          nlinarith only [hc_pos, hratio_ge]
        by_cases hlog3 : 0 ≤ Real.log (3 / η)
        · have hU_pos : 0 < U := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 18) (le_max_left 18 _)
          have hpos_rhs : 0 < cRatioBL3 * U := mul_pos hc_pos hU_pos
          linarith
        · push Not at hlog3
          have hU_pos : 0 < U := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 18) (le_max_left 18 _)
          have : 0 < cRatioBL3 * U := mul_pos hc_pos hU_pos
          linarith
      exact (Real.exp_lt_exp.mpr hexp_lt).trans_eq (Real.exp_log (by positivity))
    have hsl_L := hsl t₀ G ht₀_le hG_ge23
    linarith

  exact Filter.eventually_atTop.mp hall

end

end CollatzAnalytic.UnconditionalFullDimensionPerturbedRayBase

/- APAF Bioinformatics | UnconditionalFullDimensionPerturbedRayBase.lean | Approved | 2026-12-20 -/
