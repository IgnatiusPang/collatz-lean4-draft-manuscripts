/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase

/-!
# Unconditional Sub-`(log₂ 3)²` Run-Pair Altitude Contraction (`#606` Base C, `0` Axioms)

Applies Corollary 1B (`C_BL = 345,600`) to consecutive positive `3x + 1` run-pair transitions
`2^(r_j + u_{j+1}) * q_{j+1} = 3^{u_j} * q_j + (2^{r_j} - 1)` to prove unconditionally (`0` axioms)
a strict contraction below the elementary `(log₂ 3)²` two-step altitude-explosion ceiling:
- **Theorem 4A:** `unconditional_two_step_run_pair_altitude_contraction`
  (`A₂ ≤ gammaBL ^ 2 * A₀ + 6`, where `gammaBL < log 3 / log 2`).
- **Theorem 4B:** `unconditional_sub_log23_run_pair_chain_and_zero_run_floor`
  (iterated `2m`-pair ceiling and Wu-horizon zero-run lower floor strictly beating `1 / log(log₂ 3)`).
-/

namespace CollatzAnalytic.UnconditionalSubLog23RunPairAltitudeBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase

/-! ## 1. Explicit Constants & Calculus-Free Monotonicity -/

/-- Explicit height-fraction threshold `η_BL = 1 / 500,000,000`. -/
def etaRunBL : ℝ := 1 / 500000000

/-- Explicit strict sub-`(log₂ 3)²` saving `ε_BL = 3 / 2,000,000,000`. -/
def epsRunBL : ℝ := (3 : ℝ) / 2000000000

/-- Unconditional two-step run-pair growth base `gammaBL < log 3 / log 2`. -/
noncomputable def gammaBL : ℝ := Real.sqrt ((Real.log 3 / Real.log 2) ^ 2 - epsRunBL)

lemma log2_3_bounds_bl :
    (3 / 2 : ℝ) < Real.log 3 / Real.log 2 ∧ Real.log 3 / Real.log 2 < (8 / 5 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
    have h := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  · rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
    have h := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

lemma gammaBL_sq_eq : gammaBL ^ 2 = (Real.log 3 / Real.log 2) ^ 2 - epsRunBL := by
  unfold gammaBL
  have hα := log2_3_bounds_bl.1
  exact Real.sq_sqrt (by unfold epsRunBL; nlinarith)

lemma gammaBL_bounds : (3 / 2 : ℝ) - (1 / 100 : ℝ) < gammaBL ∧ gammaBL < Real.log 3 / Real.log 2 := by
  have hα := log2_3_bounds_bl.1
  have hsq := gammaBL_sq_eq
  have hnn : 0 ≤ gammaBL := Real.sqrt_nonneg _
  have heps : (0 : ℝ) < epsRunBL ∧ epsRunBL < 1 / 100 := by unfold epsRunBL; norm_num
  exact ⟨by nlinarith only [hα, hsq, hnn, heps], by nlinarith only [hα, hsq, hnn, heps]⟩

lemma gammaBL_sq_gt_two : (2 : ℝ) < gammaBL ^ 2 := by
  rw [gammaBL_sq_eq]; unfold epsRunBL; nlinarith only [log2_3_bounds_bl.1]

/-- Calculus-free monotonicity of `x ↦ x * (log (1 / x))^2` on `(0, 1/16]`. -/
lemma mul_log_inv_sq_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 16) :
    x * (Real.log (1 / x)) ^ 2 ≤ y * (Real.log (1 / y)) ^ 2 := by
  have hy_pos : 0 < y := lt_of_lt_of_le hx hxy
  set u : ℝ := Real.log (1 / y)
  set v : ℝ := Real.log (1 / x)
  set w : ℝ := v - u
  have hw_nn : 0 ≤ w := by
    have : 1 / y ≤ 1 / x := one_div_le_one_div_of_le hx hxy
    linarith [Real.log_le_log (one_div_pos.mpr hy_pos) this]
  have hu_ge2 : (2 : ℝ) ≤ u := by
    have h1 : (16 : ℝ) ≤ 1 / y := by rw [le_div_iff₀ hy_pos]; linarith
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 16) h1
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have hlog2 := Real.log_two_gt_d9
    rw [h16] at hl
    change Real.log (1 / y) ≥ 2
    linarith
  have hexp_w : (1 + w + w ^ 2 / 2) ≤ Real.exp w := by
    have h := Real.sum_le_exp_of_nonneg hw_nn 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    have hrw : w ^ 2 / 2 = w ^ 2 * 2⁻¹ := div_eq_mul_inv _ _
    linarith
  have hpoly : (u + w) ^ 2 ≤ u ^ 2 * (1 + w + w ^ 2 / 2) := by
    have h2u : 2 * u ≤ u ^ 2 := by nlinarith only [hu_ge2]
    have h2 : (2 : ℝ) ≤ u ^ 2 := by nlinarith only [hu_ge2]
    nlinarith only [mul_le_mul_of_nonneg_right h2u hw_nn,
      mul_le_mul_of_nonneg_right h2 (sq_nonneg w)]
  have hcomb : v ^ 2 ≤ u ^ 2 * Real.exp w := by
    rw [show v = u + w by dsimp only [w]; ring]
    exact hpoly.trans (mul_le_mul_of_nonneg_left hexp_w (sq_nonneg u))
  have hexp_eq : Real.exp w = y / x := by
    dsimp only [w, u, v]
    rw [Real.exp_sub, Real.exp_log (one_div_pos.mpr hx), Real.exp_log (one_div_pos.mpr hy_pos)]
    field_simp [hx.ne', hy_pos.ne']
  rw [hexp_eq] at hcomb
  have := mul_le_mul_of_nonneg_left hcomb hx.le
  have hrhs : x * (u ^ 2 * (y / x)) = y * u ^ 2 := by field_simp [hx.ne']
  linarith

private lemma cbl_etaRunBL_bound :
    (C_BL : ℝ) * etaRunBL * (Real.log (1 / etaRunBL)) ^ 2 ≤ 1 / 2 := by
  have hlog : Real.log (1 / etaRunBL) ≤ 29 * Real.log 2 := by
    have h1 : 1 / etaRunBL ≤ (2 : ℝ) ^ (29 : ℕ) := by unfold etaRunBL; norm_num
    have h2 := Real.log_le_log (by unfold etaRunBL; norm_num) h1
    rw [Real.log_pow] at h2; push_cast at h2; exact h2
  have hlog_nn : 0 ≤ Real.log (1 / etaRunBL) := Real.log_nonneg (by unfold etaRunBL; norm_num)
  have hsq : (Real.log (1 / etaRunBL)) ^ 2 ≤ (29 * 0.694 : ℝ) ^ 2 := by
    have : Real.log (1 / etaRunBL) ≤ 29 * 0.694 := hlog.trans (by linarith [Real.log_two_lt_d9])
    nlinarith only [hlog_nn, this]
  calc (C_BL : ℝ) * etaRunBL * (Real.log (1 / etaRunBL)) ^ 2
      ≤ (C_BL : ℝ) * etaRunBL * (29 * 0.694 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by unfold C_BL etaRunBL; positivity)
    _ ≤ 1 / 2 := by unfold C_BL etaRunBL; norm_num

/-! ## 2. Exact One-Step & Two-Step Run-Pair Altitude Contraction (`0` Axioms) -/

private lemma one_step_altitude_bound {u₀ r₀ u₁ q₀ q₁ : ℕ}
    (hu₀ : 1 ≤ u₀) (hr₀ : 1 ≤ r₀) (hq₀ : Odd q₀) (hq₁ : Odd q₁)
    (hrec : 2 ^ (r₀ + u₁) * q₁ = 3 ^ u₀ * q₀ + (2 ^ r₀ - 1)) :
    let A₀ : ℝ := Real.log ((2 ^ u₀ * q₀ : ℕ) : ℝ) / Real.log 2
    let A₁ : ℝ := Real.log ((2 ^ u₁ * q₁ : ℕ) : ℝ) / Real.log 2
    let α : ℝ := Real.log 3 / Real.log 2
    A₁ ≤ α * A₀ - (α - 1) * (A₀ - (u₀ : ℝ)) - (r₀ : ℝ) + 1 := by
  dsimp only
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0_pos : 1 ≤ q₀ := by rcases hq₀ with ⟨k, rfl⟩; omega
  have hq1_pos : 1 ≤ q₁ := by rcases hq₁ with ⟨k, rfl⟩; omega
  have h2r_le : 2 ^ r₀ ≤ 3 ^ u₀ * q₀ := by
    have hpos3 : 1 ≤ 3 ^ u₀ * q₀ := by nlinarith [Nat.one_le_pow u₀ 3 (by decide)]
    have hne3 : 3 ^ u₀ * q₀ - 1 ≠ 0 := by
      have h3 : 3 ≤ 3 ^ u₀ := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hu₀
      have h3q : 3 ≤ 3 ^ u₀ * q₀ := by nlinarith only [h3, hq0_pos]
      omega
    have hdvd : 2 ^ r₀ ∣ 3 ^ u₀ * q₀ - 1 := by
      refine ⟨2 ^ u₁ * q₁ - 1, ?_⟩
      have hpos_m : 1 ≤ 2 ^ u₁ * q₁ := by nlinarith [Nat.one_le_two_pow (n := u₁)]
      have h1 : 2 ^ r₀ * (2 ^ u₁ * q₁) = 3 ^ u₀ * q₀ + (2 ^ r₀ - 1) := by
        rw [← mul_assoc, ← pow_add, hrec]
      have h2 : 2 ^ r₀ * (2 ^ u₁ * q₁ - 1) + 2 ^ r₀ = 2 ^ r₀ * (2 ^ u₁ * q₁) := by
        calc 2 ^ r₀ * (2 ^ u₁ * q₁ - 1) + 2 ^ r₀ = 2 ^ r₀ * (2 ^ u₁ * q₁ - 1 + 1) := by ring
          _ = 2 ^ r₀ * (2 ^ u₁ * q₁) := by congr 1; omega
      have h2r_1 : 1 ≤ 2 ^ r₀ := Nat.one_le_two_pow
      have hsub : 2 ^ r₀ * (2 ^ u₁ * q₁ - 1) + 2 ^ r₀ = 3 ^ u₀ * q₀ + 2 ^ r₀ - 1 := by
        calc 2 ^ r₀ * (2 ^ u₁ * q₁ - 1) + 2 ^ r₀ = 2 ^ r₀ * (2 ^ u₁ * q₁) := h2
          _ = 3 ^ u₀ * q₀ + (2 ^ r₀ - 1) := h1
          _ = 3 ^ u₀ * q₀ + 2 ^ r₀ - 1 := by omega
      omega
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hne3) hdvd).trans (Nat.sub_le _ _)
  have hsum_le : 2 ^ (r₀ + u₁) * q₁ ≤ 2 * (3 ^ u₀ * q₀) := by
    have h2r_1 : 1 ≤ 2 ^ r₀ := Nat.one_le_two_pow
    have hpos3 : 1 ≤ 3 ^ u₀ * q₀ := by nlinarith [Nat.one_le_pow u₀ 3 (by decide)]
    rw [hrec]; omega
  have hreal : (2 : ℝ) ^ r₀ * ((2 ^ u₁ * q₁ : ℕ) : ℝ) ≤ 2 * (3 : ℝ) ^ u₀ * (q₀ : ℝ) := by
    have h1 : ((2 ^ (r₀ + u₁) * q₁ : ℕ) : ℝ) ≤ ((2 * (3 ^ u₀ * q₀) : ℕ) : ℝ) := by
      exact_mod_cast hsum_le
    push_cast at h1 ⊢; rw [pow_add] at h1; linarith
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  have hA0_eq : Real.log ((2 ^ u₀ * q₀ : ℕ) : ℝ) = (u₀ : ℝ) * Real.log 2 + Real.log (q₀ : ℝ) := by
    push_cast; rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hdiv := (div_le_div_iff_of_pos_right hlog2_pos).mpr hlog
  rw [show (Real.log 2 + (u₀ : ℝ) * Real.log 3 + Real.log (q₀ : ℝ)) / Real.log 2 =
      1 + (u₀ : ℝ) * (Real.log 3 / Real.log 2) + Real.log (q₀ : ℝ) / Real.log 2 by
      field_simp [hlog2_pos.ne'],
    show ((r₀ : ℝ) * Real.log 2 + Real.log ((2 ^ u₁ * q₁ : ℕ) : ℝ)) / Real.log 2 =
      (r₀ : ℝ) + Real.log ((2 ^ u₁ * q₁ : ℕ) : ℝ) / Real.log 2 by
      field_simp [hlog2_pos.ne']] at hdiv
  have hq0_eq : Real.log (q₀ : ℝ) / Real.log 2 =
      Real.log ((2 ^ u₀ * q₀ : ℕ) : ℝ) / Real.log 2 - (u₀ : ℝ) := by
    rw [hA0_eq]; field_simp [hlog2_pos.ne']; ring
  rw [hq0_eq] at hdiv
  linarith

/-- **Theorem 4A (`0` Axioms, Strict Sub-`(log₂ 3)²` Two-Step Altitude Contraction):**
For every two consecutive positive `3x + 1` run-pair transitions,
`A₂ ≤ gammaBL ^ 2 * A₀ + 6`. -/
theorem unconditional_two_step_run_pair_altitude_contraction
    {u₀ u₁ u₂ r₀ r₁ q₀ q₁ q₂ : ℕ}
    (hu₀ : 1 ≤ u₀) (hu₁ : 1 ≤ u₁) (_hu₂ : 1 ≤ u₂)
    (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁)
    (hq₀ : Odd q₀) (hq₁ : Odd q₁) (hq₂ : Odd q₂)
    (hrec₀ : 2 ^ (r₀ + u₁) * q₁ = 3 ^ u₀ * q₀ + (2 ^ r₀ - 1))
    (hrec₁ : 2 ^ (r₁ + u₂) * q₂ = 3 ^ u₁ * q₁ + (2 ^ r₁ - 1)) :
    let A₀ : ℝ := Real.log ((2 ^ u₀ * q₀ : ℕ) : ℝ) / Real.log 2
    let A₂ : ℝ := Real.log ((2 ^ u₂ * q₂ : ℕ) : ℝ) / Real.log 2
    A₂ ≤ gammaBL ^ 2 * A₀ + 6 := by
  dsimp only
  set A₀ : ℝ := Real.log ((2 ^ u₀ * q₀ : ℕ) : ℝ) / Real.log 2
  set A₁ : ℝ := Real.log ((2 ^ u₁ * q₁ : ℕ) : ℝ) / Real.log 2
  set A₂ : ℝ := Real.log ((2 ^ u₂ * q₂ : ℕ) : ℝ) / Real.log 2
  set α : ℝ := Real.log 3 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨hα_lo, hα_hi⟩ := log2_3_bounds_bl
  have hq0_pos : 1 ≤ q₀ := by rcases hq₀ with ⟨k, rfl⟩; omega
  have hq1_pos : 1 ≤ q₁ := by rcases hq₁ with ⟨k, rfl⟩; omega
  have hA0_nn : 0 ≤ A₀ := div_nonneg (Real.log_nonneg (by
    exact_mod_cast (by nlinarith [Nat.one_le_two_pow (n := u₀)] : 1 ≤ 2 ^ u₀ * q₀))) hlog2_pos.le
  have hs0 : A₁ ≤ α * A₀ - (α - 1) * (A₀ - (u₀ : ℝ)) - (r₀ : ℝ) + 1 :=
    one_step_altitude_bound hu₀ hr₀ hq₀ hq₁ hrec₀
  have hs1 : A₂ ≤ α * A₁ - (α - 1) * (A₁ - (u₁ : ℝ)) - (r₁ : ℝ) + 1 :=
    one_step_altitude_bound hu₁ hr₁ hq₁ hq₂ hrec₁
  have hq0_nn : (0 : ℝ) ≤ A₀ - (u₀ : ℝ) := by
    have hmul : (2 : ℝ) ^ u₀ ≤ ((2 ^ u₀ * q₀ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right (2 ^ u₀) hq0_pos
    have hl := Real.log_le_log (by positivity) hmul
    rw [Real.log_pow] at hl; linarith [(le_div_iff₀ hlog2_pos).mpr hl]
  have hq1_nn : (0 : ℝ) ≤ A₁ - (u₁ : ℝ) := by
    have hmul : (2 : ℝ) ^ u₁ ≤ ((2 ^ u₁ * q₁ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right (2 ^ u₁) hq1_pos
    have hl := Real.log_le_log (by positivity) hmul
    rw [Real.log_pow] at hl; linarith [(le_div_iff₀ hlog2_pos).mpr hl]
  have hA1_plain : A₁ ≤ α * A₀ + 1 := by
    nlinarith only [hs0, hα_lo, hq0_nn, show (0 : ℝ) ≤ (r₀ : ℝ) by positivity]
  have hA2_plain : A₂ ≤ α * A₁ + 1 := by
    nlinarith only [hs1, hα_lo, hq1_nn, show (0 : ℝ) ≤ (r₁ : ℝ) by positivity]
  set H₀ : ℕ := max (Nat.log 2 q₀ + 1) r₀
  have hH0_1 : 1 ≤ H₀ := by dsimp only [H₀]; omega
  have hq0_log : (Nat.log 2 q₀ : ℝ) ≤ A₀ - (u₀ : ℝ) := by
    have hp := Nat.pow_log_le_self 2 (by omega : q₀ ≠ 0)
    have hmul : (2 : ℝ) ^ (u₀ + Nat.log 2 q₀) ≤ ((2 ^ u₀ * q₀ : ℕ) : ℝ) := by
      exact_mod_cast (by rw [pow_add]; exact Nat.mul_le_mul_left _ hp : 2 ^ (u₀ + Nat.log 2 q₀) ≤ 2 ^ u₀ * q₀)
    have hl := Real.log_le_log (by positivity) hmul
    rw [Real.log_pow] at hl; push_cast at hl
    have hd : (u₀ : ℝ) + (Nat.log 2 q₀ : ℝ) ≤ A₀ := by
      dsimp only [A₀]; push_cast; exact (le_div_iff₀ hlog2_pos).mpr hl
    linarith
  have hH0_le : (H₀ : ℝ) ≤ (A₀ - (u₀ : ℝ)) + (r₀ : ℝ) + 1 := by
    rw [show (H₀ : ℝ) = max ((Nat.log 2 q₀ : ℝ) + 1) (r₀ : ℝ) by dsimp only [H₀]; push_cast; rfl]
    exact max_le (by linarith only [hq0_log, show (0 : ℝ) ≤ (r₀ : ℝ) by positivity])
      (by linarith only [hq0_nn])
  rw [gammaBL_sq_eq]
  by_cases hH_big : etaRunBL * A₀ ≤ (H₀ : ℝ)
  · have hs0' : A₁ ≤ (α - (α - 1) * etaRunBL) * A₀ + 2 := by
      have hterm : (α - 1) * (etaRunBL * A₀ - 1) ≤ (α - 1) * (A₀ - (u₀ : ℝ)) + (r₀ : ℝ) := by
        have h1 : etaRunBL * A₀ - 1 ≤ (A₀ - (u₀ : ℝ)) + (r₀ : ℝ) := by linarith only [hH0_le, hH_big]
        nlinarith only [hα_lo, hα_hi, h1, show (0 : ℝ) ≤ (r₀ : ℝ) by positivity]
      nlinarith only [hs0, hterm, hα_hi]
    have hcoeff : epsRunBL ≤ α * (α - 1) * etaRunBL := by
      unfold epsRunBL etaRunBL; nlinarith only [hα_lo]
    nlinarith only [hs0', hA2_plain, hcoeff, hα_lo, hα_hi, hA0_nn]
  · push Not at hH_big
    have hH0_pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast hH0_1
    have hA0_big : 1 / etaRunBL ≤ A₀ := by
      have hH1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH0_1
      rw [div_le_iff₀ (by unfold etaRunBL; norm_num : 0 < etaRunBL)]; linarith
    have hA0_pos : 0 < A₀ := lt_of_lt_of_le (by unfold etaRunBL; norm_num) hA0_big
    have hr_u1_ge : r₀ + u₁ ≤ padicValNat 2 (3 ^ u₀ * q₀ + (2 ^ r₀ - 1)) := by
      have hdvd : 2 ^ (r₀ + u₁) ∣ 3 ^ u₀ * q₀ + (2 ^ r₀ - 1) := ⟨q₁, by rw [← hrec₀]⟩
      have hne : 3 ^ u₀ * q₀ + (2 ^ r₀ - 1) ≠ 0 := by
        have : 1 ≤ 3 ^ u₀ * q₀ := by nlinarith [Nat.one_le_pow u₀ 3 (by decide)]
        omega
      rw [Nat.padicValNat_def]
      have hfac := (Nat.factorization_le_iff_dvd (by positivity) hne).mpr hdvd 2
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self (by decide : Nat.Prime 2), mul_one] at hfac
      simpa [Nat.factorization_def _ (by decide : Nat.Prime 2)] using hfac
    have hru_bd : ((r₀ + u₁ : ℕ) : ℝ) ≤
        (C_BL : ℝ) * (H₀ : ℝ) * (Real.log (max ((u₀ : ℝ) / (H₀ : ℝ)) 4)) ^ 2 :=
      (by exact_mod_cast hr_u1_ge : ((r₀ + u₁ : ℕ) : ℝ) ≤ _).trans
        (unconditional_bugeaud_laurent_run_pair_cap (u := u₀) (r := r₀) (H := H₀)
          hq₀ hH0_1 (lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q₀)
            (Nat.pow_le_pow_right (by decide) (le_max_left _ _))) (le_max_right _ _))
    have hru_le_half : ((r₀ + u₁ : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * A₀ := by
      by_cases hu_big : 4 * (H₀ : ℝ) ≤ (u₀ : ℝ)
      · rw [max_eq_left ((le_div_iff₀ hH0_pos).mpr hu_big)] at hru_bd
        set x : ℝ := (H₀ : ℝ) / A₀
        have hx_pos : 0 < x := div_pos hH0_pos hA0_pos
        have hx_le : x ≤ etaRunBL := (div_le_iff₀ hA0_pos).mpr hH_big.le
        have hrat_le : (u₀ : ℝ) / (H₀ : ℝ) ≤ 1 / x := by
          dsimp only [x]; rw [one_div_div]
          exact div_le_div_of_nonneg_right (by linarith only [hq0_nn]) hH0_pos.le
        have hlog_le : Real.log ((u₀ : ℝ) / (H₀ : ℝ)) ≤ Real.log (1 / x) :=
          Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < u₀)) hH0_pos) hrat_le
        have hlog_nn : 0 ≤ Real.log ((u₀ : ℝ) / (H₀ : ℝ)) :=
          Real.log_nonneg ((one_le_div hH0_pos).mpr (by linarith))
        have hmono := mul_log_inv_sq_mono hx_pos hx_le (by unfold etaRunBL; norm_num)
        have hx_eq : (H₀ : ℝ) = x * A₀ := by dsimp only [x]; field_simp [hA0_pos.ne']
        calc ((r₀ + u₁ : ℕ) : ℝ)
            ≤ (C_BL : ℝ) * (H₀ : ℝ) * (Real.log ((u₀ : ℝ) / (H₀ : ℝ))) ^ 2 := hru_bd
          _ ≤ (C_BL : ℝ) * (H₀ : ℝ) * (Real.log (1 / x)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 2) (by unfold C_BL; positivity)
          _ = ((C_BL : ℝ) * x * (Real.log (1 / x)) ^ 2) * A₀ := by rw [hx_eq]; ring
          _ ≤ ((C_BL : ℝ) * etaRunBL * (Real.log (1 / etaRunBL)) ^ 2) * A₀ :=
              mul_le_mul_of_nonneg_right (by nlinarith only [hmono, show (0 : ℝ) ≤ (C_BL : ℝ) by positivity]) hA0_nn
          _ ≤ (1 / 2 : ℝ) * A₀ := mul_le_mul_of_nonneg_right cbl_etaRunBL_bound hA0_nn
      · push Not at hu_big
        rw [max_eq_right ((div_le_iff₀ hH0_pos).mpr hu_big.le)] at hru_bd
        have h4_le : (Real.log 4) ^ 2 ≤ (Real.log (1 / etaRunBL)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by norm_num))
            (Real.log_le_log (by norm_num) (by unfold etaRunBL; norm_num)) 2
        calc ((r₀ + u₁ : ℕ) : ℝ)
            ≤ (C_BL : ℝ) * (etaRunBL * A₀) * (Real.log (1 / etaRunBL)) ^ 2 :=
              hru_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hH_big.le (by unfold C_BL; positivity))
                h4_le (sq_nonneg _) (by unfold C_BL etaRunBL; positivity))
          _ = ((C_BL : ℝ) * etaRunBL * (Real.log (1 / etaRunBL)) ^ 2) * A₀ := by ring
          _ ≤ (1 / 2 : ℝ) * A₀ := mul_le_mul_of_nonneg_right cbl_etaRunBL_bound hA0_nn
    have hu1_le : (u₁ : ℝ) ≤ (1 / 2 : ℝ) * A₀ := by
      have : (u₁ : ℝ) ≤ ((r₀ + u₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left u₁ r₀
      linarith
    have heps_small : epsRunBL ≤ (α - 1) / 4 := by unfold epsRunBL; nlinarith only [hα_lo]
    by_cases hA1_sm : A₁ ≤ (3 / 4 : ℝ) * A₀
    · have : (3 / 4 : ℝ) * α ≤ α ^ 2 - epsRunBL := by nlinarith only [hα_lo, heps_small]
      nlinarith only [hA2_plain, hA1_sm, this, hA0_nn, hα_lo]
    · push Not at hA1_sm
      have hdiff_ge : (1 / 4 : ℝ) * A₀ ≤ A₁ - (u₁ : ℝ) := by linarith
      nlinarith only [hs1, hA1_plain, hdiff_ge, heps_small, hα_lo, hα_hi, hA0_nn,
        show (0 : ℝ) ≤ (r₁ : ℝ) by positivity]

/-! ## 3. Theorem 4B: Iterated `2m`-Pair Chain & Wu-Horizon Zero-Run Floor (`0` Axioms) -/

/-- **Theorem 4B (`0` Axioms, Iterated Sub-`(log₂ 3)²` Chain & Wu-Horizon Zero-Run Floor):**
Inducts Theorem 4A along any positive `3x + 1` run-pair chain to bound `A (2m)` and total steps
`S (2m)` with base `gammaBL < log 3 / log 2`, yielding a Wu-horizon zero-run lower bound strictly
beating the elementary `1 / log (log₂ 3)` ceiling. -/
theorem unconditional_sub_log23_run_pair_chain_and_zero_run_floor
    {u r q : ℕ → ℕ}
    (hu : ∀ j : ℕ, 1 ≤ u j) (hr : ∀ j : ℕ, 1 ≤ r j) (hq : ∀ j : ℕ, Odd (q j))
    (hrec : ∀ j : ℕ, 2 ^ (r j + u (j + 1)) * q (j + 1) = 3 ^ u j * q j + (2 ^ r j - 1)) :
    let A : ℕ → ℝ := fun j => Real.log ((2 ^ u j * q j : ℕ) : ℝ) / Real.log 2
    (∀ m : ℕ, A (2 * m) ≤ gammaBL ^ (2 * m) * (A 0 + 12)) ∧
    (∀ m : ℕ,
      (∑ j ∈ Finset.range (2 * m), ((r j + u (j + 1) : ℕ) : ℝ)) ≤
        12 * gammaBL ^ (2 * m) * (A 0 + 12)) ∧
    (∀ (L m : ℕ), 1 ≤ L →
      A 0 ≤ 11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) →
      (L : ℝ) ≤ ∑ j ∈ Finset.range (2 * m), ((r j + u (j + 1) : ℕ) : ℝ) →
      Real.log (L : ℝ) -
          Real.log (12 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) ≤
        ((2 * m : ℕ) : ℝ) * Real.log gammaBL) := by
  dsimp only
  set A : ℕ → ℝ := fun j => Real.log ((2 ^ u j * q j : ℕ) : ℝ) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨hα_lo, hα_hi⟩ := log2_3_bounds_bl
  have hg_sq_gt2 : (2 : ℝ) < gammaBL ^ 2 := gammaBL_sq_gt_two
  have hA_nn : ∀ j : ℕ, 0 ≤ A j := fun j => div_nonneg (Real.log_nonneg (by
    have hqj : 1 ≤ q j := by rcases hq j with ⟨k, hk⟩; omega
    exact_mod_cast (by nlinarith [Nat.one_le_two_pow (n := u j)] : 1 ≤ 2 ^ u j * q j))) hlog2_pos.le
  have hstep1 : ∀ j : ℕ, (r j + u (j + 1) : ℝ) ≤ 2 * A j + 1 := fun j => by
    have hs := one_step_altitude_bound (hu j) (hr j) (hq j) (hq (j + 1)) (hrec j)
    have hqj : 1 ≤ q j := by rcases hq j with ⟨k, hk⟩; omega
    have hqj1 : 1 ≤ q (j + 1) := by rcases hq (j + 1) with ⟨k, hk⟩; omega
    have hq_nn : 0 ≤ A j - (u j : ℝ) := by
      have hm : (2 : ℝ) ^ u j ≤ ((2 ^ u j * q j : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right (2 ^ u j) hqj
      have hl := Real.log_le_log (by positivity) hm; rw [Real.log_pow] at hl
      linarith [(le_div_iff₀ hlog2_pos).mpr hl]
    have hu1_le : (u (j + 1) : ℝ) ≤ A (j + 1) := by
      have hm : (2 : ℝ) ^ u (j + 1) ≤ ((2 ^ u (j + 1) * q (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right (2 ^ u (j + 1)) hqj1
      have hl := Real.log_le_log (by positivity) hm; rw [Real.log_pow] at hl
      exact (le_div_iff₀ hlog2_pos).mpr hl
    nlinarith only [hs, hu1_le, hq_nn, hα_lo, hα_hi]
  have hA1_bd : ∀ j : ℕ, A (j + 1) ≤ 2 * A j + 1 := fun j => by
    have hs := one_step_altitude_bound (hu j) (hr j) (hq j) (hq (j + 1)) (hrec j)
    have hqj : 1 ≤ q j := by rcases hq j with ⟨k, hk⟩; omega
    have hq_nn : 0 ≤ A j - (u j : ℝ) := by
      have hm : (2 : ℝ) ^ u j ≤ ((2 ^ u j * q j : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right (2 ^ u j) hqj
      have hl := Real.log_le_log (by positivity) hm; rw [Real.log_pow] at hl
      linarith [(le_div_iff₀ hlog2_pos).mpr hl]
    nlinarith only [hs, hq_nn, hα_lo, hα_hi, show (0 : ℝ) ≤ (r j : ℝ) by positivity]
  have hA_even : ∀ m : ℕ, A (2 * m) ≤ gammaBL ^ (2 * m) * (A 0 + 6) - 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have h2 := unconditional_two_step_run_pair_altitude_contraction
          (hu (2 * m)) (hu (2 * m + 1)) (hu (2 * m + 2))
          (hr (2 * m)) (hr (2 * m + 1)) (hq (2 * m)) (hq (2 * m + 1)) (hq (2 * m + 2))
          (hrec (2 * m)) (hrec (2 * m + 1))
        change A (2 * m + 2) ≤ gammaBL ^ 2 * A (2 * m) + 6 at h2
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
        nlinarith only [h2, ih, hg_sq_gt2]
  have hA_even_le : ∀ m : ℕ, A (2 * m) ≤ gammaBL ^ (2 * m) * (A 0 + 12) := fun m => by
    have h1 := hA_even m
    have hp : (1 : ℝ) ≤ gammaBL ^ (2 * m) := one_le_pow₀ (by linarith [gammaBL_bounds.1])
    nlinarith only [h1, hp]
  have hS_bd : ∀ m : ℕ,
      (∑ j ∈ Finset.range (2 * m), ((r j + u (j + 1) : ℕ) : ℝ)) ≤
        12 * gammaBL ^ (2 * m) * (A 0 + 12) := by
    intro m
    induction m with
    | zero => simp only [mul_zero, Finset.range_zero, Finset.sum_empty]; positivity
    | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
        have hs0 : ((r (2 * m) + u (2 * m + 1) : ℕ) : ℝ) ≤ 2 * A (2 * m) + 1 := by
          push_cast; exact hstep1 (2 * m)
        have hs1 : ((r (2 * m + 1) + u (2 * m + 2) : ℕ) : ℝ) ≤ 2 * A (2 * m + 1) + 1 := by
          push_cast; exact hstep1 (2 * m + 1)
        have ha1 : A (2 * m + 1) ≤ 2 * A (2 * m) + 1 := hA1_bd (2 * m)
        have hev := hA_even_le m
        have hpair : ((r (2 * m) + u (2 * m + 1) : ℕ) : ℝ) +
            ((r (2 * m + 1) + u (2 * m + 2) : ℕ) : ℝ) ≤
            6 * gammaBL ^ (2 * m) * (A 0 + 12) + 4 := by linarith
        have hp_ge1 : (1 : ℝ) ≤ gammaBL ^ (2 * m) := one_le_pow₀ (by linarith [gammaBL_bounds.1])
        have h4 : (4 : ℝ) ≤ 4 * gammaBL ^ (2 * m) := by linarith
        rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega]
        have hsum_le' : (∑ x ∈ Finset.range (2 * m), ((r x + u (x + 1) : ℕ) : ℝ)) +
            ((r (2 * m) + u (2 * m + 1) : ℕ) : ℝ) + ((r (2 * m + 1) + u (2 * m + 2) : ℕ) : ℝ) ≤
            18 * gammaBL ^ (2 * m) * (A 0 + 12) + 4 := by
          linarith only [ih, hpair]
        rw [pow_add]
        have h19 : 18 * gammaBL ^ (2 * m) * (A 0 + 12) + 4 ≤
            24 * gammaBL ^ (2 * m) * (A 0 + 12) := by
          nlinarith only [hp_ge1, hA_nn 0]
        have h24 : 24 * gammaBL ^ (2 * m) * (A 0 + 12) ≤
            12 * (gammaBL ^ (2 * m) * gammaBL ^ 2) * (A 0 + 12) := by
          have hmul : 24 * gammaBL ^ (2 * m) ≤ 12 * (gammaBL ^ (2 * m) * gammaBL ^ 2) := by
            nlinarith only [hg_sq_gt2, hp_ge1]
          exact mul_le_mul_of_nonneg_right hmul (by linarith [hA_nn 0])
        exact hsum_le'.trans (h19.trans h24)
  refine ⟨hA_even_le, hS_bd, fun L m hL hA0 hLS => ?_⟩
  set B_bd : ℝ := 12 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)
  have hB_pos : 0 < B_bd := by
    have hln : 0 ≤ Real.log ((L + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L + 2))
    dsimp only [B_bd]; positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hchain : (L : ℝ) ≤ B_bd * gammaBL ^ (2 * m) := by
    have h1 := hLS.trans (hS_bd m)
    have hp : (0 : ℝ) ≤ gammaBL ^ (2 * m) := pow_nonneg (by linarith [gammaBL_bounds.1]) _
    nlinarith only [h1, hA0, hp]
  have hg_pos : 0 < gammaBL := by linarith [gammaBL_bounds.1]
  have hlog := Real.log_le_log hL_pos hchain
  rw [Real.log_mul hB_pos.ne' (pow_ne_zero _ hg_pos.ne'), Real.log_pow] at hlog
  dsimp only [B_bd] at hlog; linarith

end

end CollatzAnalytic.UnconditionalSubLog23RunPairAltitudeBase

/- APAF Bioinformatics | UnconditionalSubLog23RunPairAltitudeBase.lean | Approved | 2026-12-20 -/
