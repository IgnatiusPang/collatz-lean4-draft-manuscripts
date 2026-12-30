/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import PostTaoBridge.OddCLundbergRuinAndExcursionDualityCore

/-!
# Discrete Overshoot Identities, Drift Brackets, & Chernoff Contraction (`PT #318` Base)

Foundational module for `OddCTwoBarrierRuinWaldAndOccupationCore` (`PT #318`):

1. **Exact upward overshoot (all odd `p ≥ 3`)**: if `0 < r < B ≤ r * p / 2^v` with `v ≥ 1`, then
   `B ≤ r * p / 2^v < (p / 2) * B` (and `0 ≤ log_2((r * p / 2^v) / B) < log_2(p / 2)`).
2. **Exact downward threshold `k_* ≥ 2` and memoryless `Geom_0(1/2)` overshoot**:
   - `kStar p r A = min {v ≥ 1 : r * p / 2^v ≤ A}` satisfies `kStar ≥ 2` and `1/2 < r_0 ≤ 1`;
   - infinite-depth `Geom_0(1/2)` exact `tsum` identities (`mass = 1`, `E[2^(-w)] = 2/3`,
     `E[w] = 1`, and for all odd `p ≥ 5` the exact Lundberg-root cancellation identity
     `1 / (2 - 2^(thetaMinusP p)) = (p / 2)^(thetaMinusP p)`);
   - finite-depth `D ≥ 1` exact truncation formulae for `p = 3` (`(2/3)(1 + 2^(-D))`,
     `(2/3)(1 - 4^(-D))`) and all odd `p ≥ 5` (`(1 - 2^(-(1 - θ) D))`);
   - exact expectation brackets `A / 3 < E[R_τ | R_τ ≤ A] ≤ 2 * A / 3`,
     `(p / 2)^θ * A^(-θ) ≤ E[R_τ^(-θ) | R_τ ≤ A] < p^θ * A^(-θ)`, and
     `1 ≤ E[log_2(A / R_τ) | R_τ ≤ A] < 2`.
3. **Exact drift brackets and optimal Chernoff contraction factors**:
   - `2 / 5 < 2 - log_2 3 < 5 / 12` and `0 < log_2 p - 2` for all odd `p ≥ 5`;
   - `0 < rhoStarUp3 ≤ phiUp 3 (1 / 2) < 1` with `947 / 1000 < phiUp 3 (1 / 2) < 948 / 1000`;
   - `0 < rhoStarDown p < 1` for all odd `p ≥ 5`.
4. **Shared threshold helpers** (`kLo`, `kHi`, `mem_kLo`, `mem_kHi`) reused by downstream modules.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCTwoBarrierOvershootBase

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCLundbergRuinBase

/-! ## 1. Drift Definitions and Rational Brackets -/

/-- Exact negative log-2 drift `2 - log_2 3` for `p = 3`. -/
noncomputable def negMu3 : ℝ := 2 - Real.logb 2 3

/-- Exact positive log-2 drift `log_2 p - 2` for odd `p ≥ 5`. -/
noncomputable def muP (p : ℕ) : ℝ := Real.logb 2 (p : ℝ) - 2

/-- Optimal upward Chernoff contraction factor `inf_{α ∈ (0, 1)} phiUp 3 α`. -/
noncomputable def rhoStarUp3 : ℝ := sInf ((phiUp 3) '' Set.Ioo (0 : ℝ) 1)

/-- Optimal downward Chernoff contraction factor `inf_{α ∈ (0, θ_-(p))} phiDown p α`. -/
noncomputable def rhoStarDown (p : ℕ) : ℝ := sInf ((phiDown p) '' Set.Ioo (0 : ℝ) (thetaMinusP p))

/-- Exact rational drift bracket `2 / 5 < 2 - log_2 3 < 5 / 12` from `3^5 < 2^8` and `2^19 < 3^12`. -/
theorem p3_neg_mu_rational_bracket : (2 : ℝ) / 5 < negMu3 ∧ negMu3 < 5 / 12 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hup : Real.logb 2 3 < 8 / 5 := by
    rw [Real.logb, div_lt_iff₀ hlog2_pos]
    have hpow : (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8 := by norm_num
    have hl := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl; linarith
  have hlo : (19 : ℝ) / 12 < Real.logb 2 3 := by
    rw [Real.logb, lt_div_iff₀ hlog2_pos]
    have hpow : (2 : ℝ) ^ 19 < (3 : ℝ) ^ 12 := by norm_num
    have hl := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl; linarith
  unfold negMu3
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of `negMu3`. -/
lemma negMu3_pos : 0 < negMu3 := by linarith [p3_neg_mu_rational_bracket.1]

/-- Strict positivity of `muP p = log_2 p - 2` for all `p ≥ 5`. -/
theorem muP_pos {p : ℕ} (hp5 : 5 ≤ p) : 0 < muP p := by
  unfold muP
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4p : (4 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 4 < p)
  have hgt : (2 : ℝ) < Real.logb 2 (p : ℝ) := by
    rw [Real.logb, lt_div_iff₀ hlog2_pos]
    have hl := Real.log_lt_log (by positivity) h4p
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hl
    push_cast at hl; linarith
  linarith

/-! ## 2. Optimal Chernoff Contraction Factors `rhoStarUp3` and `rhoStarDown p` -/

/-- Exact value `phiUp 3 (1 / 2) = √3 / (2 √2 - 1)` and sharp bracket `(947/1000, 948/1000)`. -/
theorem phiUp_three_half_exact_and_bracket :
    phiUp 3 (1 / 2) = Real.sqrt 3 / (2 * Real.sqrt 2 - 1) ∧
    (947 : ℝ) / 1000 < phiUp 3 (1 / 2) ∧ phiUp 3 (1 / 2) < 948 / 1000 := by
  have heq : phiUp 3 (1 / 2) = Real.sqrt 3 / (2 * Real.sqrt 2 - 1) := by
    unfold phiUp
    rw [show (3 : ℕ) = (3 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
      show (1 : ℝ) / 2 + 1 = 1 + 1 / 2 by ring, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hs2_lo : (1.41421 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (1.41422 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_lo : (1.73205 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < (1.73206 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden_pos : 0 < 2 * Real.sqrt 2 - 1 := by linarith
  refine ⟨heq, ?_, ?_⟩
  · rw [heq, lt_div_iff₀ hden_pos]; linarith
  · rw [heq, div_lt_iff₀ hden_pos]; linarith

/-- Uniform positivity and strict contraction of `phiUp 3 α` on `(0, 1)` and `rhoStarUp3`. -/
theorem phiUp_three_rhoStar_bounds :
    (∀ α : ℝ, 0 < α → α < 1 → 0 < phiUp 3 α ∧ phiUp 3 α < 1) ∧
    (∀ α : ℝ, 0 < α → α < 1 → rhoStarUp3 ≤ phiUp 3 α) ∧
    (0 < rhoStarUp3 ∧ rhoStarUp3 ≤ phiUp 3 (1 / 2) ∧ rhoStarUp3 < 1) := by
  have hpos : ∀ α : ℝ, 0 < α → α < 1 → 0 < phiUp 3 α := fun α h0 _ => by
    unfold phiUp
    have hden : 0 < (2 : ℝ) ^ (α + 1) - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (α + 1) := by
        simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          (by linarith : (0 : ℝ) < α + 1)
      linarith
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) α) hden
  have hbdd : BddBelow ((phiUp 3) '' Set.Ioo (0 : ℝ) 1) :=
    ⟨0, by rintro _ ⟨α, hα, rfl⟩; exact (hpos α hα.1 hα.2).le⟩
  have hle : ∀ α : ℝ, 0 < α → α < 1 → rhoStarUp3 ≤ phiUp 3 α := fun α h0 h1 =>
    csInf_le hbdd ⟨α, ⟨h0, h1⟩, rfl⟩
  have hhalf_le : rhoStarUp3 ≤ phiUp 3 (1 / 2) := hle (1 / 2) (by norm_num) (by norm_num)
  have hhalf_lt : phiUp 3 (1 / 2) < 1 := phiUp_three_root_unique.2.1 (1 / 2) (by norm_num) (by norm_num)
  have hrho_pos : 0 < rhoStarUp3 := by
    have hlb : (1 : ℝ) / 3 ≤ rhoStarUp3 := by
      refine le_csInf ⟨phiUp 3 (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
      rintro _ ⟨α, ⟨h0, h1⟩, rfl⟩
      unfold phiUp
      have hnum : (1 : ℝ) ≤ ((3 : ℕ) : ℝ) ^ α :=
        Real.one_le_rpow (by norm_num) h0.le
      have hden_pos : 0 < (2 : ℝ) ^ (α + 1) - 1 := by
        have : (1 : ℝ) < (2 : ℝ) ^ (α + 1) := by
          simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
            (by linarith : (0 : ℝ) < α + 1)
        linarith
      have hden_le : (2 : ℝ) ^ (α + 1) - 1 ≤ 3 := by
        have : (2 : ℝ) ^ (α + 1) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        linarith
      exact (le_div_iff₀ hden_pos).mpr (le_trans (by linarith : (1 : ℝ) / 3 * ((2 : ℝ) ^ (α + 1) - 1) ≤ 1) hnum)
    linarith
  exact ⟨fun α h0 h1 => ⟨hpos α h0 h1, phiUp_three_root_unique.2.1 α h0 h1⟩, hle,
    hrho_pos, hhalf_le, lt_of_le_of_lt hhalf_le hhalf_lt⟩

/-- Exact relation between `phiDown p α` and `qDown p α`, plus strict contraction on `(0, θ_-(p))`. -/
theorem phiDown_lt_one_and_rhoStar_bounds {p : ℕ} (hp5 : 5 ≤ p) :
    (∀ α : ℝ, 0 < α → α < thetaMinusP p → 0 < phiDown p α ∧ phiDown p α < 1) ∧
    (∀ α : ℝ, 0 < α → α < thetaMinusP p → rhoStarDown p ≤ phiDown p α) ∧
    (0 < rhoStarDown p ∧ rhoStarDown p < 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨hθ0, hθ1, _, hq_pos, _⟩ := qDown_sign_of_root hp5
  have hden_pos : ∀ α : ℝ, α < 1 → 0 < (2 : ℝ) ^ (1 - α) - 1 := fun α h1 => by
    have : (1 : ℝ) < (2 : ℝ) ^ (1 - α) := by
      simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : (0 : ℝ) < 1 - α)
    linarith
  have hpos : ∀ α : ℝ, 0 < α → α < thetaMinusP p → 0 < phiDown p α := fun α _ hlt => by
    unfold phiDown
    exact div_pos (Real.rpow_pos_of_pos hp_pos (-α)) (hden_pos α (lt_trans hlt hθ1))
  have hlt1 : ∀ α : ℝ, 0 < α → α < thetaMinusP p → phiDown p α < 1 := fun α h0 hlt => by
    have hd := hden_pos α (lt_trans hlt hθ1)
    unfold phiDown
    rw [div_lt_one hd]
    have hqp := hq_pos α h0 hlt
    have hrel : ((p : ℝ) / 2) ^ α * qDown p α = (p : ℝ) ^ α * ((2 : ℝ) ^ (1 - α) - 1) - 1 := by
      unfold qDown
      have h1 : ((p : ℝ) / 2) ^ α * (2 / (p : ℝ)) ^ α = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        field_simp [hp_pos.ne']; norm_num
      have h2 : ((p : ℝ) / 2) ^ α * (2 : ℝ) ^ α = (p : ℝ) ^ α := by
        rw [← Real.mul_rpow (by positivity) (by norm_num)]; congr 1; ring
      have h3 : ((p : ℝ) / 2) ^ α * 2 = (p : ℝ) ^ α * (2 : ℝ) ^ (1 - α) := by
        rw [Real.div_rpow hp_pos.le (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α).ne']
      linarith
    have hprod_gt : 1 < (p : ℝ) ^ α * ((2 : ℝ) ^ (1 - α) - 1) := by
      have hm := mul_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (p : ℝ) / 2) α) hqp
      linarith
    rw [Real.rpow_neg hp_pos.le]
    have := mul_lt_mul_of_pos_left hprod_gt (inv_pos.mpr (Real.rpow_pos_of_pos hp_pos α))
    rw [mul_one, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hp_pos α).ne', one_mul] at this
    exact this
  have hbdd : BddBelow ((phiDown p) '' Set.Ioo (0 : ℝ) (thetaMinusP p)) :=
    ⟨0, by rintro _ ⟨α, hα, rfl⟩; exact (hpos α hα.1 hα.2).le⟩
  have hle : ∀ α : ℝ, 0 < α → α < thetaMinusP p → rhoStarDown p ≤ phiDown p α := fun α h0 hlt =>
    csInf_le hbdd ⟨α, ⟨h0, hlt⟩, rfl⟩
  have hmid_lt : phiDown p (thetaMinusP p / 2) < 1 :=
    hlt1 (thetaMinusP p / 2) (by linarith) (by linarith)
  have hrho_pos : 0 < rhoStarDown p := by
    have hlb : (p : ℝ) ^ (-1 : ℝ) ≤ rhoStarDown p := by
      refine le_csInf ⟨phiDown p (thetaMinusP p / 2), thetaMinusP p / 2,
        ⟨by linarith, by linarith⟩, rfl⟩ ?_
      rintro _ ⟨α, ⟨h0, hlt⟩, rfl⟩
      unfold phiDown
      have hα1 : α < 1 := lt_trans hlt hθ1
      have hd := hden_pos α hα1
      have hd_le1 : (2 : ℝ) ^ (1 - α) - 1 ≤ 1 := by
        have : (2 : ℝ) ^ (1 - α) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [Real.rpow_one] at this; linarith
      have hp_mono : (p : ℝ) ^ (-1 : ℝ) ≤ (p : ℝ) ^ (-α) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p)) (by linarith)
      exact le_trans hp_mono ((le_div_iff₀ hd).mpr (by nlinarith [Real.rpow_pos_of_pos hp_pos (-α)]))
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hp_pos (-1 : ℝ)) hlb
  exact ⟨fun α h0 hlt => ⟨hpos α h0 hlt, hlt1 α h0 hlt⟩, hle,
    hrho_pos, lt_of_le_of_lt (hle _ (by linarith) (by linarith)) hmid_lt⟩

/-- Key identity powering overflow absorption for all odd `p ≥ 5`: `p^α * phiDown p α > 1`. -/
lemma p_rpow_mul_phiDown_gt_one {p : ℕ} (hp5 : 5 ≤ p) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    1 < (p : ℝ) ^ α * phiDown p α := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h2_gt1 : (1 : ℝ) < (2 : ℝ) ^ (1 - α) := by
    simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : (0 : ℝ) < 1 - α)
  have h2_lt2 : (2 : ℝ) ^ (1 - α) < 2 := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : 1 - α < (1 : ℝ))
  unfold phiDown
  rw [mul_div_assoc', ← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero,
    one_lt_div (by linarith)]
  linarith

/-! ## 3. Exact Upward Overshoot & Downward `Geom_0(1/2)` Threshold -/

/-- Exact bounded upward overshoot for all `p ≥ 3`:
if `0 < r < B ≤ r * p / 2^v` with `v ≥ 1`, then `B ≤ r * p / 2^v < (p / 2) * B`
and `0 ≤ log_2((r * p / 2^v) / B) < log_2(p / 2)`. -/
theorem upward_overshoot_bounds {p v : ℕ} {r B : ℝ}
    (hp3 : 3 ≤ p) (hv : 1 ≤ v) (hB : 0 < B) (hr_lt : r < B)
    (hcross : B ≤ r * (p : ℝ) / (2 : ℝ) ^ v) :
    B ≤ r * (p : ℝ) / (2 : ℝ) ^ v ∧
    r * (p : ℝ) / (2 : ℝ) ^ v < ((p : ℝ) / 2) * B ∧
    0 ≤ Real.logb 2 ((r * (p : ℝ) / (2 : ℝ) ^ v) / B) ∧
    Real.logb 2 ((r * (p : ℝ) / (2 : ℝ) ^ v) / B) < Real.logb 2 ((p : ℝ) / 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h2v_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ v := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ v := pow_le_pow_right₀ (by norm_num) hv
  have hr_nn : 0 ≤ r := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ v)).mp hcross
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) v]
  have hup_lt : r * (p : ℝ) / (2 : ℝ) ^ v < ((p : ℝ) / 2) * B := by
    have hdiv : r * (p : ℝ) / (2 : ℝ) ^ v ≤ r * (p : ℝ) / 2 :=
      div_le_div_of_nonneg_left (mul_nonneg hr_nn hp_pos.le) (by norm_num) h2v_ge2
    linarith [mul_lt_mul_of_pos_right hr_lt (div_pos hp_pos (by norm_num : (0 : ℝ) < 2))]
  have hrB_ge1 : (1 : ℝ) ≤ (r * (p : ℝ) / (2 : ℝ) ^ v) / B := (one_le_div hB).mpr hcross
  have hrB_lt : (r * (p : ℝ) / (2 : ℝ) ^ v) / B < (p : ℝ) / 2 := (div_lt_iff₀ hB).mpr hup_lt
  exact ⟨hcross, hup_lt,
    Real.logb_nonneg (by norm_num) hrB_ge1,
    Real.logb_lt_logb (by norm_num) (by linarith) hrB_lt⟩

/-- Smallest integer `v ≥ 1` with `r * p / 2^v ≤ A` (returns `1` if `r * p ≤ 0` or `A ≤ 0`). -/
noncomputable def kLo (p : ℕ) (r A : ℝ) : ℕ :=
  if h : ∃ v : ℕ, 1 ≤ v ∧ r * (p : ℝ) / (2 : ℝ) ^ v ≤ A then Nat.find h else 1

private lemma exists_kLo {p : ℕ} {r A : ℝ} (hA : 0 < A) :
    ∃ v : ℕ, 1 ≤ v ∧ r * (p : ℝ) / (2 : ℝ) ^ v ≤ A := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hA (show 0 < max (r * (p : ℝ)) 1 by positivity))
    (by norm_num : (1 : ℝ) / 2 < 1)
  refine ⟨n + 1, by omega, ?_⟩
  have h1 : r * (p : ℝ) / (2 : ℝ) ^ (n + 1) ≤ max (r * (p : ℝ)) 1 / (2 : ℝ) ^ n := by
    calc r * (p : ℝ) / (2 : ℝ) ^ (n + 1)
        ≤ max (r * (p : ℝ)) 1 / (2 : ℝ) ^ (n + 1) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max (r * (p : ℝ)) 1 / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  have h2 : max (r * (p : ℝ)) 1 * ((1 : ℝ) / 2) ^ n < A := by
    rw [lt_div_iff₀ (by positivity)] at hn; linarith
  rw [one_div, inv_pow, ← div_eq_mul_inv] at h2
  linarith

/-- Exact specification of `kLo p r A`: `kLo ≥ 2`, lands in `(A/2, A]`, and minimality. -/
theorem kLo_spec {p : ℕ} {r A : ℝ} (hp3 : 3 ≤ p) (hA : 0 < A) (hAr : A < r) :
    2 ≤ kLo p r A ∧
    r * (p : ℝ) / (2 : ℝ) ^ kLo p r A ≤ A ∧
    A / 2 < r * (p : ℝ) / (2 : ℝ) ^ kLo p r A ∧
    (∀ v : ℕ, 1 ≤ v → v < kLo p r A → A < r * (p : ℝ) / (2 : ℝ) ^ v) ∧
    (∀ v : ℕ, kLo p r A ≤ v → r * (p : ℝ) / (2 : ℝ) ^ v ≤ A) := by
  have hex : ∃ v : ℕ, 1 ≤ v ∧ r * (p : ℝ) / (2 : ℝ) ^ v ≤ A := exists_kLo hA
  have hk_eq : kLo p r A = Nat.find hex := by unfold kLo; simp [hex]
  obtain ⟨hk1, hkle⟩ := hk_eq ▸ Nat.find_spec hex
  have hmin : ∀ v : ℕ, 1 ≤ v → v < kLo p r A → A < r * (p : ℝ) / (2 : ℝ) ^ v := fun v hv1 hvlt => by
    by_contra hle; push Not at hle
    exact Nat.find_min hex (hk_eq ▸ hvlt) ⟨hv1, hle⟩
  have hk2 : 2 ≤ kLo p r A := by
    by_contra hlt
    have heq1 : kLo p r A = 1 := by omega
    rw [heq1, pow_one] at hkle
    have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    nlinarith
  have hprev := hmin (kLo p r A - 1) (by omega) (by omega)
  have hgt_half : A / 2 < r * (p : ℝ) / (2 : ℝ) ^ kLo p r A := by
    have hpow : (2 : ℝ) ^ kLo p r A = 2 * (2 : ℝ) ^ (kLo p r A - 1) := by
      conv_lhs => rw [show kLo p r A = (kLo p r A - 1) + 1 by omega, pow_succ']
    rw [hpow, ← div_div, div_right_comm]; linarith
  have hall_ge : ∀ v : ℕ, kLo p r A ≤ v → r * (p : ℝ) / (2 : ℝ) ^ v ≤ A := fun v hv => by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    exact le_trans (div_le_div_of_nonneg_left (mul_nonneg (by linarith) hp_pos.le)
      (by positivity) (pow_le_pow_right₀ (by norm_num) hv)) hkle
  exact ⟨hk2, hkle, hgt_half, hmin, hall_ge⟩

/-- Largest integer `v : ℕ` with `B ≤ r * p / 2^v`, computed cleanly via `Nat.log 2`. -/
noncomputable def kHiNat (p : ℕ) (r B : ℝ) : ℕ :=
  if r * (p : ℝ) / B < 2 then 0 else Nat.log 2 (Nat.floor (r * (p : ℝ) / B))

/-- Exact specification of `kHiNat p r B`: `1 ≤ v ≤ kHiNat` iff `B ≤ r * p / 2^v`. -/
theorem kHiNat_spec {p : ℕ} {r B : ℝ} (hr : 0 < r) (hB : 0 < B) (hp3 : 3 ≤ p) :
    ∀ v : ℕ, 1 ≤ v → (B ≤ r * (p : ℝ) / (2 : ℝ) ^ v ↔ v ≤ kHiNat p r B) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_pos : 0 < r * (p : ℝ) / B := by positivity
  intro v hv
  unfold kHiNat
  by_cases hlt2 : r * (p : ℝ) / B < 2
  · simp only [hlt2, ↓reduceIte]
    constructor
    · intro hle
      have h2v_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ v :=
        le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) hv)
      have h2v_le : (2 : ℝ) ^ v ≤ r * (p : ℝ) / B := by
        rw [le_div_iff₀ hB]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ v)).mp hle
        linarith
      linarith
    · intro h0; omega
  · push Not at hlt2
    simp only [not_lt.mpr hlt2, ↓reduceIte]
    set m := Nat.floor (r * (p : ℝ) / B)
    have hm_ge2 : 2 ≤ m := Nat.le_floor hlt2
    have hiff_nat : 2 ^ v ≤ m ↔ B ≤ r * (p : ℝ) / (2 : ℝ) ^ v := by
      constructor
      · intro hle
        have h2r : (2 : ℝ) ^ v ≤ r * (p : ℝ) / B :=
          le_trans (by exact_mod_cast hle) (Nat.floor_le hq_pos.le)
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ v)]
        have := (le_div_iff₀ hB).mp h2r; linarith
      · intro hle
        have h2r : (2 : ℝ) ^ v ≤ r * (p : ℝ) / B := by
          rw [le_div_iff₀ hB]
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ v)).mp hle; linarith
        exact Nat.le_floor (by exact_mod_cast h2r)
    rw [← hiff_nat, Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : m ≠ 0)]

/-- Ordering `kHiNat p r B < kLo p r A` whenever `0 < A < r < B`. -/
lemma kHiNat_lt_kLo {p : ℕ} {r A B : ℝ} (hp3 : 3 ≤ p) (hA : 0 < A) (hAr : A < r) (hrB : r < B) :
    kHiNat p r B < kLo p r A := by
  by_cases h0 : kHiNat p r B = 0
  · rw [h0]; have := (kLo_spec hp3 hA hAr).1; omega
  · have hk_ge1 : 1 ≤ kHiNat p r B := by omega
    have hB_le : B ≤ r * (p : ℝ) / (2 : ℝ) ^ kHiNat p r B :=
      (kHiNat_spec (by linarith) (by linarith) hp3 _ hk_ge1).mpr le_rfl
    have hA_ge : r * (p : ℝ) / (2 : ℝ) ^ kLo p r A ≤ A := (kLo_spec hp3 hA hAr).2.1
    by_contra hge; push Not at hge
    have hmono : r * (p : ℝ) / (2 : ℝ) ^ kHiNat p r B ≤ r * (p : ℝ) / (2 : ℝ) ^ kLo p r A :=
      div_le_div_of_nonneg_left (by have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
                                    nlinarith) (by positivity) (pow_le_pow_right₀ (by norm_num) hge)
    linarith

/-! ## 4. Exact Infinite-Depth & Finite-Depth `Geom_0(1/2)` Overshoot Identities -/

/-- Exact infinite geometric sums for `Geom_0(1/2)` (`w ∈ ℕ`, weight `2^(-(w + 1))`):
total mass `1`, `E[2^(-w)] = 2 / 3`, and `E[w] = 1`. -/
theorem geom0_mass_value_and_log_tsum :
    (∑' w : ℕ, (1 : ℝ) / (2 : ℝ) ^ (w + 1)) = 1 ∧
    (∑' w : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * ((1 : ℝ) / (2 : ℝ) ^ w)) = 2 / 3 ∧
    (∑' w : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ)) = 1 := by
  have hmass : (∑' w : ℕ, (1 : ℝ) / (2 : ℝ) ^ (w + 1)) = 1 := by
    have heq : (fun w : ℕ => (1 : ℝ) / (2 : ℝ) ^ (w + 1)) = fun w : ℕ => (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ w) :=
      funext fun w => by rw [pow_succ', one_div_pow]; ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hval : (∑' w : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * ((1 : ℝ) / (2 : ℝ) ^ w)) = 2 / 3 := by
    have heq : (fun w : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * ((1 : ℝ) / (2 : ℝ) ^ w)) =
        fun w : ℕ => (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ w) := funext fun w => by
      rw [pow_succ', one_div_pow, show (4 : ℝ) ^ w = (2 : ℝ) ^ w * (2 : ℝ) ^ w by
        rw [← mul_pow]; norm_num]
      field_simp [(by positivity : (2 : ℝ) ^ w ≠ 0)]
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hlog : (∑' w : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ)) = 1 := by
    have heq : (fun w : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ)) =
        fun w : ℕ => (1 / 2 : ℝ) * ((w : ℝ) * ((1 / 2 : ℝ) ^ w)) := funext fun w => by
      rw [pow_succ', one_div_pow]; ring
    rw [heq, tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
    norm_num
  exact ⟨hmass, hval, hlog⟩

/-- Exact finite-depth `D ≥ 1` downward overshoot identities for `p = 3` (`θ = 1`). -/
theorem p3_finite_depth_overshoot_exact {D : ℕ} (hD : 1 ≤ D) :
    (∑ w ∈ Finset.range D, (1 : ℝ) / (2 : ℝ) ^ (w + 1)) = 1 - 1 / (2 : ℝ) ^ D ∧
    (∑ w ∈ Finset.range D, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * ((1 : ℝ) / (2 : ℝ) ^ w)) =
      (2 / 3 : ℝ) * (1 - 1 / (4 : ℝ) ^ D) ∧
    (∑ w ∈ Finset.range D, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * ((1 : ℝ) / (2 : ℝ) ^ w)) /
      (∑ w ∈ Finset.range D, (1 : ℝ) / (2 : ℝ) ^ (w + 1)) =
      (2 / 3 : ℝ) * (1 + 1 / (2 : ℝ) ^ D) ∧
    (2 / 3 : ℝ) * (1 - 1 / (4 : ℝ) ^ D) ≤ 2 / 3 := by
  have hm : ∑ w ∈ Finset.range D, (1 : ℝ) / (2 : ℝ) ^ (w + 1) = 1 - 1 / (2 : ℝ) ^ D := by
    have heq : ∑ w ∈ Finset.range D, (1 : ℝ) / (2 : ℝ) ^ (w + 1) =
        (1 / 2 : ℝ) * ∑ w ∈ Finset.range D, ((1 / 2 : ℝ) ^ w) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
      rw [pow_succ', one_div_pow]; ring
    rw [heq, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1), one_div_pow]
    field_simp [(by positivity : (2 : ℝ) ^ D ≠ 0)]; ring
  have hv : ∑ w ∈ Finset.range D, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * ((1 : ℝ) / (2 : ℝ) ^ w) =
      (2 / 3 : ℝ) * (1 - 1 / (4 : ℝ) ^ D) := by
    have heq : ∑ w ∈ Finset.range D, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * ((1 : ℝ) / (2 : ℝ) ^ w) =
        (1 / 2 : ℝ) * ∑ w ∈ Finset.range D, ((1 / 4 : ℝ) ^ w) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
      rw [pow_succ', one_div_pow, show (4 : ℝ) ^ w = (2 : ℝ) ^ w * (2 : ℝ) ^ w by
        rw [← mul_pow]; norm_num]
      field_simp [(by positivity : (2 : ℝ) ^ w ≠ 0)]
    rw [heq, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1), one_div_pow]
    field_simp [(by positivity : (4 : ℝ) ^ D ≠ 0)]; ring
  have hden_pos : 0 < 1 - 1 / (2 : ℝ) ^ D := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ D :=
      le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) hD)
    have : 1 / (2 : ℝ) ^ D ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
    linarith
  have hratio : (2 / 3 : ℝ) * (1 - 1 / (4 : ℝ) ^ D) / (1 - 1 / (2 : ℝ) ^ D) =
      (2 / 3 : ℝ) * (1 + 1 / (2 : ℝ) ^ D) := by
    have h4 : (4 : ℝ) ^ D = (2 : ℝ) ^ D * (2 : ℝ) ^ D := by rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
    rw [h4, show 1 - 1 / ((2 : ℝ) ^ D * (2 : ℝ) ^ D) =
        (1 - 1 / (2 : ℝ) ^ D) * (1 + 1 / (2 : ℝ) ^ D) by ring]
    field_simp [hden_pos.ne']
    exact div_self (by have : (2 : ℝ) ≤ (2 : ℝ) ^ D := le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1)
                        (pow_le_pow_right₀ (by norm_num) hD); linarith)
  refine ⟨hm, hv, by rw [hm, hv, hratio], ?_⟩
  linarith [show (0 : ℝ) ≤ 1 / (4 : ℝ) ^ D by positivity]

/-- Exact Lundberg-root downward overshoot cancellation identity for all odd `p ≥ 5`:
`1 / (2 - 2^θ) = (p / 2)^θ`, plus infinite-depth `tsum` and finite-depth `D` formula. -/
theorem p_ge5_lundberg_overshoot_exact {p : ℕ} (hp5 : 5 ≤ p) (D : ℕ) :
    let θ := thetaMinusP p
    1 / (2 - (2 : ℝ) ^ θ) = ((p : ℝ) / 2) ^ θ ∧
    (∑' w : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (θ * (w : ℝ))) = ((p : ℝ) / 2) ^ θ ∧
    (∑ w ∈ Finset.range D, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (θ * (w : ℝ))) =
      ((p : ℝ) / 2) ^ θ * (1 - (2 : ℝ) ^ (-(1 - θ) * (D : ℝ))) := by
  intro θ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have ⟨hθ0, hθ1, hdef, _, _⟩ := thetaMinusP_char_mono_tendsto_and_duality.1 p hp5
  have h2θ_lt2 : (2 : ℝ) ^ θ < 2 := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hθ1
  have hcancel : 1 / (2 - (2 : ℝ) ^ θ) = ((p : ℝ) / 2) ^ θ := by
    have hfac : 2 - (2 : ℝ) ^ θ = (2 : ℝ) ^ θ * ((2 : ℝ) ^ (1 - θ) - 1) := by
      rw [mul_sub, mul_one, ← Real.rpow_add (by norm_num),
        show θ + (1 - θ) = 1 by ring, Real.rpow_one]
    rw [hfac, Real.div_rpow hp_pos.le (by norm_num)]
    have hinv : 1 / ((2 : ℝ) ^ (1 - θ) - 1) = (p : ℝ) ^ θ := by
      have hne : (2 : ℝ) ^ (1 - θ) - 1 ≠ 0 := by
        have : (1 : ℝ) < (2 : ℝ) ^ (1 - θ) := by
          simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
            (by linarith : (0 : ℝ) < 1 - θ)
        linarith
      exact (div_eq_iff hne).mpr hdef.symm
    rw [div_mul_eq_div_div_swap, hinv]
  set q : ℝ := (2 : ℝ) ^ (-(1 - θ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := by
    dsimp [q]
    simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : -(1 - θ) < 0)
  have hterm : ∀ w : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (θ * (w : ℝ)) = (1 / 2 : ℝ) * q ^ w := by
    intro w
    dsimp [q]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 - θ))) w, ← Real.rpow_mul (by norm_num),
      pow_succ', one_div, mul_inv, ← Real.rpow_natCast (2 : ℝ) w, ← Real.rpow_neg (by norm_num)]
    calc (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(w : ℝ)) * (2 : ℝ) ^ (θ * (w : ℝ))
        = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(w : ℝ)) * (2 : ℝ) ^ (θ * (w : ℝ))) := by ring
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 - θ) * (w : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 2; ring
  have hgeom_den : (1 / 2 : ℝ) / (1 - q) = 1 / (2 - (2 : ℝ) ^ θ) := by
    have h2q : 2 * q = (2 : ℝ) ^ θ := by
      dsimp [q]; rw [show (2 : ℝ) * (2 : ℝ) ^ (-(1 - θ)) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(1 - θ)) by
        rw [Real.rpow_one], ← Real.rpow_add (by norm_num)]; congr 1; ring
    field_simp [show 1 - q ≠ 0 by linarith, show 2 - (2 : ℝ) ^ θ ≠ 0 by linarith]; linarith
  have htsum : (∑' w : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (θ * (w : ℝ))) = ((p : ℝ) / 2) ^ θ := by
    rw [funext hterm, tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1]
    rw [show (1 / 2 : ℝ) * (1 - q)⁻¹ = (1 / 2 : ℝ) / (1 - q) by ring, hgeom_den, hcancel]
  have hfin : (∑ w ∈ Finset.range D, ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (2 : ℝ) ^ (θ * (w : ℝ))) =
      ((p : ℝ) / 2) ^ θ * (1 - (2 : ℝ) ^ (-(1 - θ) * (D : ℝ))) := by
    rw [Finset.sum_congr rfl fun w _ => hterm w, ← Finset.mul_sum, geom_sum_eq hq_lt1.ne]
    have hqD : q ^ D = (2 : ℝ) ^ (-(1 - θ) * (D : ℝ)) := by
      dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [hqD, show (1 / 2 : ℝ) * (((2 : ℝ) ^ (-(1 - θ) * (D : ℝ)) - 1) / (q - 1)) =
      ((1 / 2 : ℝ) / (1 - q)) * (1 - (2 : ℝ) ^ (-(1 - θ) * (D : ℝ))) by
      field_simp [show 1 - q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]; ring, hgeom_den, hcancel]
  exact ⟨hcancel, htsum, hfin⟩

/-- Exact downward overshoot expectation brackets for `p = 3`, all odd `p ≥ 5`, and `log_2(A/R_τ)`. -/
theorem downward_overshoot_brackets {r A : ℝ} (hA : 0 < A) (hAr : A < r) :
    let r0_3 := (r * 3 / (2 : ℝ) ^ kLo 3 r A) / A
    (A / 3 < r0_3 * A * (2 / 3 : ℝ) ∧ r0_3 * A * (2 / 3 : ℝ) ≤ 2 * A / 3) ∧
    (∀ p : ℕ, 5 ≤ p →
      let θ := thetaMinusP p
      let r0_p := (r * (p : ℝ) / (2 : ℝ) ^ kLo p r A) / A
      ((p : ℝ) / 2) ^ θ * A ^ (-θ) ≤ (r0_p * A) ^ (-θ) * ((p : ℝ) / 2) ^ θ ∧
      (r0_p * A) ^ (-θ) * ((p : ℝ) / 2) ^ θ < (p : ℝ) ^ θ * A ^ (-θ)) ∧
    (∀ p : ℕ, 3 ≤ p →
      let r0_p := (r * (p : ℝ) / (2 : ℝ) ^ kLo p r A) / A
      1 ≤ Real.logb 2 (1 / r0_p) + 1 ∧ Real.logb 2 (1 / r0_p) + 1 < 2) := by
  intro r0_3
  have hk3 := kLo_spec (p := 3) (by decide) hA hAr
  have hr0_3_le : r0_3 ≤ 1 := (div_le_one hA).mpr hk3.2.1
  have hr0_3_gt : 1 / 2 < r0_3 := (lt_div_iff₀ hA).mpr (by linarith [hk3.2.2.1])
  refine ⟨⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
  · intro p hp5 θ r0_p
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hθ0 : 0 < θ := (qDown_sign_of_root hp5).1
    have hkp := kLo_spec (p := p) (by omega) hA hAr
    have hr0_le : r0_p ≤ 1 := (div_le_one hA).mpr hkp.2.1
    have hr0_gt : 1 / 2 < r0_p := (lt_div_iff₀ hA).mpr (by linarith [hkp.2.2.1])
    have hval_pos : 0 < r0_p * A := mul_pos (by linarith) hA
    have hpow_lo : A ^ (-θ) ≤ (r0_p * A) ^ (-θ) :=
      Real.rpow_le_rpow_of_nonpos hval_pos (by nlinarith : r0_p * A ≤ A) (by linarith)
    have hpow_hi : (r0_p * A) ^ (-θ) < (A / 2) ^ (-θ) :=
      Real.rpow_lt_rpow_of_neg (by linarith : (0 : ℝ) < A / 2) (by nlinarith : A / 2 < r0_p * A) (by linarith)
    have hcomb : (A / 2) ^ (-θ) * ((p : ℝ) / 2) ^ θ = (p : ℝ) ^ θ * A ^ (-θ) := by
      have h2ne : (2 : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) θ).ne'
      have h1 : (A / 2) ^ (-θ) = A ^ (-θ) * (2 : ℝ) ^ θ := by
        rw [Real.div_rpow hA.le (by norm_num : (0 : ℝ) ≤ 2) (-θ),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      have h2 : ((p : ℝ) / 2) ^ θ = (p : ℝ) ^ θ / (2 : ℝ) ^ θ :=
        Real.div_rpow hp_pos.le (by norm_num : (0 : ℝ) ≤ 2) θ
      rw [h1, h2]; field_simp [h2ne]
    exact ⟨by nlinarith [Real.rpow_pos_of_pos (div_pos hp_pos (by norm_num : (0 : ℝ) < 2)) θ],
      by have := mul_lt_mul_of_pos_right hpow_hi
          (Real.rpow_pos_of_pos (div_pos hp_pos (by norm_num : (0 : ℝ) < 2)) θ)
         linarith [hcomb]⟩
  · intro p hp3 r0_p
    have hkp := kLo_spec (p := p) hp3 hA hAr
    have hr0_le : r0_p ≤ 1 := (div_le_one hA).mpr hkp.2.1
    have hr0_gt : 1 / 2 < r0_p := (lt_div_iff₀ hA).mpr (by linarith [hkp.2.2.1])
    have hinv_ge1 : (1 : ℝ) ≤ 1 / r0_p := (one_le_div (by linarith)).mpr hr0_le
    have hinv_lt2 : 1 / r0_p < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have hl_nn : 0 ≤ Real.logb 2 (1 / r0_p) := Real.logb_nonneg (by norm_num) hinv_ge1
    have hl_lt1 : Real.logb 2 (1 / r0_p) < 1 := by
      calc Real.logb 2 (1 / r0_p) < Real.logb 2 2 :=
            Real.logb_lt_logb (by norm_num) (by linarith) hinv_lt2
        _ = 1 := Real.logb_self_eq_one (by norm_num)
    exact ⟨by linarith, by linarith⟩

end PostTaoBridge.OddCTwoBarrierOvershootBase

/- APAF Bioinformatics | OddCTwoBarrierOvershootBase.lean | Approved | 2026-12-28 -/
