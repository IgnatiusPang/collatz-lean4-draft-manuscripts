/-
Verbatim OpenAI CurvePeriodApproximation Simultaneous & Polynomial Adapters,
0-Premise Dirichlet Simultaneous Upper Bound, and d = 1 Equivalence with
TwoThreeLogIrrationalityExponentTwo
-/

import Mathlib.Algebra.Polynomial.Eval.Defs
import CollatzAnalytic.OpenAIComparatorExactCutoffERealExponentAndCurvePeriodCore

namespace CollatzAnalytic.OpenAICurvePeriodSimultaneousBase

open scoped BigOperators
open Filter Polynomial
open CollatzAnalytic
open CollatzAnalytic.ConstantBandSliceExtinctionCore

/-- Coefficient supremum norm of a polynomial `P : ℤ[X]`, matching `P.supNorm` in
`CurvePeriodApproximation.lean`. -/
noncomputable def oaiPolySupNorm (P : ℤ[X]) : ℝ :=
  ((P.support.sup (fun k => (P.coeff k).natAbs) : ℕ) : ℝ)

/-- Verbatim lower-bound half of OpenAI `CurvePeriodApproximation.simultaneous_approximation`. -/
def oaiSimultaneousApproxLower (ξ : ℝ) (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℝ in atTop,
    ∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
      H ^ (-(1 / (d : ℝ)) - ε) ≤ ‖fun i : Fin d => (q : ℝ) * ξ ^ (i.val + 1) - (p i : ℝ)‖

/-- Verbatim upper-bound half of OpenAI `CurvePeriodApproximation.simultaneous_approximation`. -/
def oaiSimultaneousApproxUpper (ξ : ℝ) (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℝ in atTop,
    ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
      ‖fun i : Fin d => (q : ℝ) * ξ ^ (i.val + 1) - (p i : ℝ)‖ ≤ H ^ (-(1 / (d : ℝ)) + ε)

/-- Verbatim lower-bound half of OpenAI `CurvePeriodApproximation.polynomial_approximation`. -/
def oaiPolynomialApproxLower (ξ : ℝ) (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℝ in atTop,
    ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ d → oaiPolySupNorm P ≤ H →
      H ^ (-(d : ℝ) - ε) ≤ |aeval ξ P|

private lemma dirichlet_ordered_pair_approx (ξ : ℝ) (d B : ℕ) (_hd : 1 ≤ d) (hB : 1 ≤ B)
    (a b : Fin (B ^ d + 1)) (hab : a.val < b.val)
    (hfrac : ∀ i : Fin d,
      ⌊(B : ℝ) * Int.fract ((a.val : ℝ) * ξ ^ (i.val + 1))⌋ =
        ⌊(B : ℝ) * Int.fract ((b.val : ℝ) * ξ ^ (i.val + 1))⌋) :
    ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ q ≤ (B ^ d : ℕ) ∧
      ‖fun i : Fin d => (q : ℝ) * ξ ^ (i.val + 1) - (p i : ℝ)‖ ≤ 1 / (B : ℝ) := by
  let q : ℤ := (b.val : ℤ) - (a.val : ℤ)
  let p : Fin d → ℤ := fun i =>
    ⌊(b.val : ℝ) * ξ ^ (i.val + 1)⌋ - ⌊(a.val : ℝ) * ξ ^ (i.val + 1)⌋
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  refine ⟨q, p, by omega, by omega, ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  have hid : (q : ℝ) * ξ ^ (i.val + 1) - (p i : ℝ) =
      Int.fract ((b.val : ℝ) * ξ ^ (i.val + 1)) - Int.fract ((a.val : ℝ) * ξ ^ (i.val + 1)) := by
    dsimp [q, p]
    simp only [Int.fract, Int.cast_sub]
    push_cast
    ring
  rw [hid]
  have ha_lo : ((⌊(B : ℝ) * Int.fract ((a.val : ℝ) * ξ ^ (i.val + 1))⌋ : ℤ) : ℝ) ≤
      (B : ℝ) * Int.fract ((a.val : ℝ) * ξ ^ (i.val + 1)) := Int.floor_le _
  have ha_hi : (B : ℝ) * Int.fract ((a.val : ℝ) * ξ ^ (i.val + 1)) <
      ((⌊(B : ℝ) * Int.fract ((a.val : ℝ) * ξ ^ (i.val + 1))⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hb_lo : ((⌊(B : ℝ) * Int.fract ((b.val : ℝ) * ξ ^ (i.val + 1))⌋ : ℤ) : ℝ) ≤
      (B : ℝ) * Int.fract ((b.val : ℝ) * ξ ^ (i.val + 1)) := Int.floor_le _
  have hb_hi : (B : ℝ) * Int.fract ((b.val : ℝ) * ξ ^ (i.val + 1)) <
      ((⌊(B : ℝ) * Int.fract ((b.val : ℝ) * ξ ^ (i.val + 1))⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  rw [← hfrac i] at hb_lo hb_hi
  have hBabs : |(B : ℝ) * (Int.fract ((b.val : ℝ) * ξ ^ (i.val + 1)) -
      Int.fract ((a.val : ℝ) * ξ ^ (i.val + 1)))| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  calc |Int.fract ((b.val : ℝ) * ξ ^ (i.val + 1)) - Int.fract ((a.val : ℝ) * ξ ^ (i.val + 1))|
      = |(B : ℝ) * (Int.fract ((b.val : ℝ) * ξ ^ (i.val + 1)) -
          Int.fract ((a.val : ℝ) * ξ ^ (i.val + 1)))| / (B : ℝ) := by
        rw [abs_mul, abs_of_pos hB_pos, mul_div_cancel_left₀ _ hB_pos.ne']
    _ ≤ 1 / (B : ℝ) := div_le_div_of_nonneg_right hBabs hB_pos.le

/-- **Dirichlet Grid-Horizon Simultaneous Approximation (`0` Premises):**
For all `ξ : ℝ` and `d, B ≥ 1`, there exist `1 ≤ q ≤ B ^ d` and `p : Fin d → ℤ` with
`‖(q * ξ^(i+1) - p_i)_{i < d}‖ ≤ 1 / B`. -/
theorem dirichlet_simultaneous_grid_upper_bound (ξ : ℝ) (d B : ℕ) (hd : 1 ≤ d) (hB : 1 ≤ B) :
    ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ q ≤ (B ^ d : ℕ) ∧
      ‖fun i : Fin d => (q : ℝ) * ξ ^ (i.val + 1) - (p i : ℝ)‖ ≤ 1 / (B : ℝ) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  let box : Fin (B ^ d + 1) → (Fin d → Fin B) := fun k i =>
    ⟨Int.toNat ⌊(B : ℝ) * Int.fract ((k.val : ℝ) * ξ ^ (i.val + 1))⌋, by
      have h0 : 0 ≤ (B : ℝ) * Int.fract ((k.val : ℝ) * ξ ^ (i.val + 1)) :=
        mul_nonneg hB_pos.le (Int.fract_nonneg _)
      have hlt : (B : ℝ) * Int.fract ((k.val : ℝ) * ξ ^ (i.val + 1)) < (B : ℝ) := by
        calc (B : ℝ) * Int.fract ((k.val : ℝ) * ξ ^ (i.val + 1))
            < (B : ℝ) * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one _) hB_pos
          _ = (B : ℝ) := mul_one _
      have hfl_lt : ⌊(B : ℝ) * Int.fract ((k.val : ℝ) * ξ ^ (i.val + 1))⌋ < (B : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hlt)
      have hfl_nn : 0 ≤ ⌊(B : ℝ) * Int.fract ((k.val : ℝ) * ξ ^ (i.val + 1))⌋ :=
        Int.floor_nonneg.mpr h0
      omega⟩
  have hcard : Fintype.card (Fin d → Fin B) < Fintype.card (Fin (B ^ d + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    omega
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hval_eq : ∀ i : Fin d,
      ⌊(B : ℝ) * Int.fract ((k₁.val : ℝ) * ξ ^ (i.val + 1))⌋ =
        ⌊(B : ℝ) * Int.fract ((k₂.val : ℝ) * ξ ^ (i.val + 1))⌋ := by
    intro i
    have hi := congr_arg (fun f => (f i).val) heq
    dsimp [box] at hi
    have h1 : 0 ≤ ⌊(B : ℝ) * Int.fract ((k₁.val : ℝ) * ξ ^ (i.val + 1))⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hB_pos.le (Int.fract_nonneg _))
    have h2 : 0 ≤ ⌊(B : ℝ) * Int.fract ((k₂.val : ℝ) * ξ ^ (i.val + 1))⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hB_pos.le (Int.fract_nonneg _))
    omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact dirichlet_ordered_pair_approx ξ d B hd hB k₁ k₂ hlt hval_eq
  · exact dirichlet_ordered_pair_approx ξ d B hd hB k₂ k₁ hgt (fun i => (hval_eq i).symm)

/-- **`0`-Premise OpenAI `simultaneous_approximation` Upper Bound:**
For every `ξ : ℝ` and `d ≥ 1`, `oaiSimultaneousApproxUpper ξ d` holds unconditionally with
error `≤ H ^ (-1 / d + ε)`. -/
theorem openai_simultaneous_dirichlet_upper_bound (ξ : ℝ) (d : ℕ) (hd : 1 ≤ d) :
    oaiSimultaneousApproxUpper ξ d := by
  intro ε hε
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine eventually_atTop.mpr ⟨max ((2 : ℝ) ^ d) ((2 : ℝ) ^ (1 / ε)), fun H hH => ?_⟩
  have hH2d : (2 : ℝ) ^ d ≤ H := le_trans (le_max_left _ _) hH
  have hH2ε : (2 : ℝ) ^ (1 / ε) ≤ H := le_trans (le_max_right _ _) hH
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) hH2d
  let x : ℝ := H ^ (1 / (d : ℝ))
  have hx2 : 2 ≤ x := by
    dsimp [x]
    calc (2 : ℝ) = ((2 : ℝ) ^ (d : ℝ)) ^ (1 / (d : ℝ)) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hd_pos.ne', Real.rpow_one]
      _ ≤ H ^ (1 / (d : ℝ)) := by
          apply Real.rpow_le_rpow (by positivity) _ (by positivity)
          simpa [Real.rpow_natCast] using hH2d
  let B : ℕ := Nat.floor x
  have hB2 : 2 ≤ B := Nat.le_floor hx2
  have hB1 : 1 ≤ B := by omega
  have hBd_le_H : ((B ^ d : ℕ) : ℝ) ≤ H := by
    have hBx : (B : ℝ) ≤ x := Nat.floor_le (by linarith)
    calc ((B ^ d : ℕ) : ℝ) = (B : ℝ) ^ (d : ℝ) := by push_cast; rw [Real.rpow_natCast]
      _ ≤ x ^ (d : ℝ) := Real.rpow_le_rpow (by positivity) hBx hd_pos.le
      _ = H := by
          dsimp [x]
          rw [← Real.rpow_mul hH_pos.le, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  obtain ⟨q, p, hq1, hqBd, hnorm⟩ := dirichlet_simultaneous_grid_upper_bound ξ d B hd hB1
  have hqH : (q : ℝ) ≤ H := (by exact_mod_cast hqBd : (q : ℝ) ≤ ((B ^ d : ℕ) : ℝ)).trans hBd_le_H
  have hx_lt : x - 1 < (B : ℝ) := Nat.sub_one_lt_floor x
  have hx_half : (1 / 2 : ℝ) * x ≤ (B : ℝ) := by linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
  have h1B_le : 1 / (B : ℝ) ≤ 2 * H ^ (-(1 / (d : ℝ))) := by
    have hdiv : 1 / (B : ℝ) ≤ 1 / ((1 / 2 : ℝ) * x) :=
      one_div_le_one_div_of_le (by linarith) hx_half
    have heq : 1 / ((1 / 2 : ℝ) * x) = 2 * H ^ (-(1 / (d : ℝ))) := by
      dsimp [x]
      rw [Real.rpow_neg hH_pos.le]
      ring
    exact hdiv.trans_eq heq
  have h2_le_Hε : (2 : ℝ) ≤ H ^ ε := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one]
      _ ≤ H ^ ε := Real.rpow_le_rpow (by positivity) hH2ε hε.le
  have herr : 1 / (B : ℝ) ≤ H ^ (-(1 / (d : ℝ)) + ε) := by
    calc 1 / (B : ℝ) ≤ 2 * H ^ (-(1 / (d : ℝ))) := h1B_le
      _ ≤ H ^ ε * H ^ (-(1 / (d : ℝ))) := mul_le_mul_of_nonneg_right h2_le_Hε (by positivity)
      _ = H ^ (ε + -(1 / (d : ℝ))) := (Real.rpow_add hH_pos _ _).symm
      _ = H ^ (-(1 / (d : ℝ)) + ε) := by rw [add_comm]
  exact ⟨q, p, hq1, hqH, hnorm.trans herr⟩

private lemma supNorm_coeff_le {P : ℤ[X]} (k : ℕ) :
    ((P.coeff k).natAbs : ℝ) ≤ oaiPolySupNorm P := by
  unfold oaiPolySupNorm
  by_cases hk : k ∈ P.support
  · exact_mod_cast (Finset.le_sup (f := fun j => (P.coeff j).natAbs) hk)
  · rw [Polynomial.notMem_support_iff] at hk
    simp [hk]

/-- **`0`-Premise `d = 1` Equivalence Between OpenAI Simultaneous and Polynomial
Lower Approximations on `[0, 1]`:** -/
theorem openai_d1_simultaneous_iff_polynomial_lower {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    oaiSimultaneousApproxLower ξ 1 ↔ oaiPolynomialApproxLower ξ 1 := by
  have hpi : ∀ f : Fin 1 → ℝ, ‖f‖ = |f 0| := by
    intro f
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro i; rw [Fin.eq_zero i, Real.norm_eq_abs]
    · exact (Real.norm_eq_abs (f 0)).symm.trans_le (norm_le_pi_norm f 0)
  constructor
  · intro hsim ε hε
    obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp (hsim ε hε)
    refine eventually_atTop.mpr ⟨max H₀ 1, fun H hH P hP0 hdeg hsup => ?_⟩
    have hH1 : 1 ≤ H := le_trans (le_max_right _ _) hH
    have hcoeff0 : ∀ k : ℕ, 2 ≤ k → P.coeff k = 0 := fun k hk =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hP_eq : P = C (P.coeff 0) + C (P.coeff 1) * X := by
      ext k
      rcases k with _ | _ | k
      · rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_zero, mul_zero, add_zero]
      · rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by omega),
          Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]; ring
      · rw [hcoeff0 (k + 2) (by omega), Polynomial.coeff_add,
          Polynomial.coeff_C_of_ne_zero (by omega), Polynomial.coeff_C_mul,
          Polynomial.coeff_X_of_ne_one (by omega), mul_zero, add_zero]
    have haev : |aeval ξ P| = |(P.coeff 1 : ℝ) * ξ + (P.coeff 0 : ℝ)| := by
      conv_lhs => rw [hP_eq]
      simp [add_comm]
    by_cases h1 : P.coeff 1 = 0
    · have h0 : P.coeff 0 ≠ 0 := by
        intro hc; apply hP0; rw [hP_eq, h1, hc]; simp
      have hge1 : 1 ≤ |(P.coeff 0 : ℝ)| := by exact_mod_cast (Int.one_le_abs h0)
      have hpow_le : H ^ (-((1 : ℕ) : ℝ) - ε) ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos hH1; norm_num; linarith
      rw [haev, h1, Int.cast_zero, zero_mul, zero_add]
      exact hpow_le.trans hge1
    · have hle_H : ∀ k : ℕ, ((P.coeff k).natAbs : ℝ) ≤ H := fun k =>
        (supNorm_coeff_le k).trans hsup
      rcases lt_or_gt_of_ne h1 with hneg | hpos
      · let q : ℤ := -P.coeff 1
        let p : Fin 1 → ℤ := fun _ => P.coeff 0
        have hq1 : 1 ≤ q := by omega
        have hqH : (q : ℝ) ≤ H := by
          have habs : (q : ℝ) = ((P.coeff 1).natAbs : ℝ) := by
            have hq_nat : q = ((P.coeff 1).natAbs : ℤ) := by omega
            calc (q : ℝ) = (((P.coeff 1).natAbs : ℤ) : ℝ) := by rw [hq_nat]
              _ = ((P.coeff 1).natAbs : ℝ) := Int.cast_natCast _
          rw [habs]; exact hle_H 1
        have hbd := hH₀ H (le_trans (le_max_left _ _) hH) q hq1 hqH p
        rw [hpi] at hbd
        have heq_abs : |(q : ℝ) * ξ ^ (((0 : Fin 1) : ℕ) + 1) - (p 0 : ℝ)| = |aeval ξ P| := by
          rw [haev]; dsimp [q, p]; rw [← abs_neg]; congr 1; simp; ring
        rw [heq_abs, show -(1 / ((1 : ℕ) : ℝ)) - ε = -((1 : ℕ) : ℝ) - ε by push_cast; ring] at hbd
        exact hbd
      · let q : ℤ := P.coeff 1
        let p : Fin 1 → ℤ := fun _ => -P.coeff 0
        have hq1 : 1 ≤ q := by omega
        have hqH : (q : ℝ) ≤ H := by
          have habs : (q : ℝ) = ((P.coeff 1).natAbs : ℝ) := by
            have hq_nat : q = ((P.coeff 1).natAbs : ℤ) := by omega
            calc (q : ℝ) = (((P.coeff 1).natAbs : ℤ) : ℝ) := by rw [hq_nat]
              _ = ((P.coeff 1).natAbs : ℝ) := Int.cast_natCast _
          rw [habs]; exact hle_H 1
        have hbd := hH₀ H (le_trans (le_max_left _ _) hH) q hq1 hqH p
        rw [hpi] at hbd
        have heq_abs : |(q : ℝ) * ξ ^ (((0 : Fin 1) : ℕ) + 1) - (p 0 : ℝ)| = |aeval ξ P| := by
          rw [haev]; dsimp [q, p]; simp
        rw [heq_abs, show -(1 / ((1 : ℕ) : ℝ)) - ε = -((1 : ℕ) : ℝ) - ε by push_cast; ring] at hbd
        exact hbd
  · intro hpol ε hε
    obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp (hpol ε hε)
    refine eventually_atTop.mpr ⟨max H₀ 1, fun H hH q hq1 hqH p => ?_⟩
    have hH1 : 1 ≤ H := le_trans (le_max_right _ _) hH
    rw [hpi]
    rw [show (((0 : Fin 1) : ℕ) + 1) = 1 by rfl, pow_one]
    by_cases hp_big : H < ((p 0).natAbs : ℝ)
    · have hp_gt_q : q.natAbs < (p 0).natAbs := by
        have hq_r : (q.natAbs : ℝ) = (q : ℝ) := by
          calc (q.natAbs : ℝ) = ((q.natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
            _ = (q : ℝ) := by rw [Int.natAbs_of_nonneg (by omega)]
        by_contra hnot
        have hle : ((p 0).natAbs : ℝ) ≤ (q.natAbs : ℝ) := by
          exact_mod_cast (by omega : (p 0).natAbs ≤ q.natAbs)
        linarith
      have hqξ_le : |(q : ℝ) * ξ| ≤ (q : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ q)), abs_of_nonneg hξ0]
        nlinarith [show (0 : ℝ) ≤ (q : ℝ) by exact_mod_cast (by omega : 0 ≤ q)]
      have hp_ge_q1 : (q : ℝ) + 1 ≤ |(p 0 : ℝ)| := by
        have h1_nat : q.natAbs + 1 ≤ (p 0).natAbs := by omega
        have h1_r : (q.natAbs : ℝ) + 1 ≤ ((p 0).natAbs : ℝ) := by exact_mod_cast h1_nat
        have hq_r : (q.natAbs : ℝ) = (q : ℝ) := by
          calc (q.natAbs : ℝ) = ((q.natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
            _ = (q : ℝ) := by rw [Int.natAbs_of_nonneg (by omega)]
        have hp_r : ((p 0).natAbs : ℝ) = |(p 0 : ℝ)| := by
          rcases le_total 0 (p 0) with hp | hp
          · calc ((p 0).natAbs : ℝ) = (((p 0).natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
              _ = (p 0 : ℝ) := by rw [Int.natAbs_of_nonneg hp]
              _ = |(p 0 : ℝ)| := (abs_of_nonneg (by exact_mod_cast hp)).symm
          · calc ((p 0).natAbs : ℝ) = (((p 0).natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
              _ = (-(p 0) : ℝ) := by
                have hneg_nat : ((p 0).natAbs : ℤ) = -(p 0) := by omega
                rw [hneg_nat, Int.cast_neg]
              _ = |(p 0 : ℝ)| := (abs_of_nonpos (by exact_mod_cast hp)).symm
        linarith
      have hge1 : 1 ≤ |(q : ℝ) * ξ - (p 0 : ℝ)| := by
        have htri : |(p 0 : ℝ)| - |(q : ℝ) * ξ| ≤ |(q : ℝ) * ξ - (p 0 : ℝ)| := by
          have := abs_sub_abs_le_abs_sub (p 0 : ℝ) ((q : ℝ) * ξ)
          rwa [abs_sub_comm] at this
        linarith
      have hpow_le : H ^ (-(1 / ((1 : ℕ) : ℝ)) - ε) ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos hH1; norm_num; linarith
      exact hpow_le.trans hge1
    · have hp_le_H : ((p 0).natAbs : ℝ) ≤ H := not_lt.mp hp_big
      let P : ℤ[X] := C (p 0) - C q * X
      have hP0 : P ≠ 0 := by
        intro h0
        have hc := congr_arg (fun f : ℤ[X] => f.coeff 1) h0
        dsimp [P] at hc
        rw [Polynomial.coeff_C_of_ne_zero (by omega), Polynomial.coeff_C_mul,
          Polynomial.coeff_X_one, mul_one] at hc
        omega
      have hdeg : P.natDegree ≤ 1 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
        rcases k with _ | _ | k
        · omega
        · omega
        · dsimp [P]
          rw [Polynomial.coeff_C_of_ne_zero (by omega), Polynomial.coeff_C_mul,
            Polynomial.coeff_X_of_ne_one (by omega), mul_zero, sub_zero]
      have hsup : oaiPolySupNorm P ≤ H := by
        unfold oaiPolySupNorm
        have hsup_nat : ∀ k ∈ P.support, ((P.coeff k).natAbs : ℝ) ≤ H := by
          intro k _
          rcases k with _ | _ | k
          · dsimp [P]
            rw [Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_zero, mul_zero, sub_zero]
            exact hp_le_H
          · dsimp [P]
            rw [Polynomial.coeff_C_of_ne_zero (by omega), Polynomial.coeff_C_mul,
              Polynomial.coeff_X_one, mul_one, zero_sub, Int.natAbs_neg]
            have hq_r : (q.natAbs : ℝ) = (q : ℝ) := by
              calc (q.natAbs : ℝ) = ((q.natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
                _ = (q : ℝ) := by rw [Int.natAbs_of_nonneg (by omega)]
            linarith
          · dsimp [P]
            rw [Polynomial.coeff_C_of_ne_zero (by omega), Polynomial.coeff_C_mul,
              Polynomial.coeff_X_of_ne_one (by omega), mul_zero, sub_zero,
              Int.natAbs_zero, Nat.cast_zero]
            linarith
        have hfin : (P.support.sup (fun k => (P.coeff k).natAbs) : ℕ) ≤ Nat.floor H := by
          refine Finset.sup_le (fun k hk => ?_)
          exact Nat.le_floor (hsup_nat k hk)
        calc ((P.support.sup (fun k => (P.coeff k).natAbs) : ℕ) : ℝ)
            ≤ ((Nat.floor H : ℕ) : ℝ) := by exact_mod_cast hfin
          _ ≤ H := Nat.floor_le (by linarith)
      have hbd := hH₀ H (le_trans (le_max_left _ _) hH) P hP0 hdeg hsup
      have haev : |aeval ξ P| = |(q : ℝ) * ξ - (p 0 : ℝ)| := by
        dsimp [P]; simp; rw [abs_sub_comm]
      rw [haev, show -((1 : ℕ) : ℝ) - ε = -(1 / ((1 : ℕ) : ℝ)) - ε by push_cast; norm_num] at hbd
      exact hbd

/-- **`0`-Premise Equivalence with `TwoThreeLogIrrationalityExponentTwo`:**
OpenAI's `simultaneous_approximation` lower bound at `d = 1, ξ = log 2 / log 3` is
equivalent to `TwoThreeLogIrrationalityExponentTwo` (`#444`). -/
theorem openai_d1_log2_div_log3_iff_two_three_irrationality_exponent_two :
    oaiSimultaneousApproxLower (Real.log 2 / Real.log 3) 1 ↔
      TwoThreeLogIrrationalityExponentTwo := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hpi : ∀ f : Fin 1 → ℝ, ‖f‖ = |f 0| := by
    intro f
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro i; rw [Fin.eq_zero i, Real.norm_eq_abs]
    · exact (Real.norm_eq_abs (f 0)).symm.trans_le (norm_le_pi_norm f 0)
  constructor
  · intro hsim ε hε
    obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp (hsim (ε / 2) (by linarith))
    let N₀ : ℕ := max (Nat.ceil H₀) 2
    let S_pairs := (Finset.Icc 1 N₀) ×ˢ (Finset.Icc 0 N₀)
    have h10_mem : (1, 0) ∈ S_pairs := by simp [S_pairs, N₀]
    have hne0 : ∀ pm ∈ S_pairs, |((pm.1 : ℝ) * Real.log 2 - (pm.2 : ℝ) * Real.log 3)| ≠ 0 := by
      rintro ⟨P, m⟩ hpm hzero
      simp only [S_pairs, Finset.mem_product, Finset.mem_Icc] at hpm
      have hlog_eq : Real.log ((2 : ℝ) ^ P) = Real.log ((3 : ℝ) ^ m) := by
        rw [Real.log_pow, Real.log_pow]; linarith [abs_eq_zero.mp hzero]
      have hpow_eq : (2 : ℝ) ^ P = (3 : ℝ) ^ m :=
        Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hlog_eq
      have hpow_nat : 2 ^ P = 3 ^ m := by exact_mod_cast hpow_eq
      have hdvd2 : 2 ∣ 2 ^ P := dvd_pow_self 2 (by omega)
      rw [hpow_nat] at hdvd2
      have hodd : 3 ^ m % 2 = 1 := by simp [Nat.pow_mod]
      omega
    let f_pair : ℕ × ℕ → ℝ := fun pm => 1 / |((pm.1 : ℝ) * Real.log 2 - (pm.2 : ℝ) * Real.log 3)|
    let C_fin : ℝ := S_pairs.sup' ⟨(1, 0), h10_mem⟩ f_pair
    let C : ℝ := max C_fin (1 / Real.log 3) + 1
    refine ⟨C, ?_, fun P m hP1 hmP => ?_⟩
    · have h10_pos : 0 ≤ f_pair (1, 0) := by dsimp [f_pair]; positivity
      have hCfin : 0 ≤ C_fin := h10_pos.trans (Finset.le_sup' f_pair h10_mem)
      have hle_max : C_fin ≤ max C_fin (1 / Real.log 3) := le_max_left _ _
      dsimp [C]; linarith
    · by_cases hPN : P ≤ N₀
      · have hmem : (P, m) ∈ S_pairs := by
          simp only [S_pairs, Finset.mem_product, Finset.mem_Icc]; omega
        have hle_fin : f_pair (P, m) ≤ C_fin := Finset.le_sup' f_pair hmem
        have hpos_abs : 0 < |((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)| :=
          lt_of_le_of_ne (abs_nonneg _) (hne0 (P, m) hmem).symm
        have h1P : (1 : ℝ) ≤ (P : ℝ) ^ (1 + ε) :=
          Real.one_le_rpow (by exact_mod_cast hP1) (by linarith)
        have hinv : 1 ≤ |((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)| * C := by
          have hc1 : 1 / |((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)| ≤ C := by
            have hle_max : C_fin ≤ max C_fin (1 / Real.log 3) := le_max_left _ _
            have hfp : f_pair (P, m) = 1 / |((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)| := rfl
            dsimp [C]; linarith [hle_fin]
          have hm := mul_le_mul_of_nonneg_left hc1 hpos_abs.le
          rwa [mul_one_div_cancel hpos_abs.ne'] at hm
        calc 1 ≤ |((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)| * C := hinv
          _ ≤ (|((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)| * C) * (P : ℝ) ^ (1 + ε) :=
              le_mul_of_one_le_right (mul_nonneg (abs_nonneg _)
                (by have : 0 < 1 / Real.log 3 := div_pos one_pos hlog3
                    have : 1 / Real.log 3 ≤ max C_fin (1 / Real.log 3) := le_max_right _ _
                    dsimp [C]; linarith)) h1P
          _ = |((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)| * (C * (P : ℝ) ^ (1 + ε)) := by ring
      · have hP_gt : N₀ < P := by omega
        have hH0_le : H₀ ≤ (P : ℝ) := by
          have hceil : H₀ ≤ (Nat.ceil H₀ : ℝ) := Nat.le_ceil H₀
          have hN : (Nat.ceil H₀ : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : Nat.ceil H₀ ≤ P)
          exact hceil.trans hN
        have hbd := hH₀ (P : ℝ) hH0_le (P : ℤ) (by omega) le_rfl (fun _ => (m : ℤ))
        rw [hpi] at hbd
        rw [show (((0 : Fin 1) : ℕ) + 1) = 1 by rfl, pow_one] at hbd
        have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
        have hdiff_eq : |(P : ℝ) * (Real.log 2 / Real.log 3) - (m : ℝ)| * Real.log 3 =
            |(P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| := by
          conv_lhs => rhs; rw [← abs_of_pos hlog3]
          rw [← abs_mul]
          congr 1; field_simp [hlog3.ne']
        have hP_pow_pos : 0 < (P : ℝ) ^ (1 + ε / 2) := by positivity
        have heq_neg : -(1 / ((1 : ℕ) : ℝ)) - ε / 2 = -(1 + ε / 2) := by push_cast; ring
        rw [heq_neg, Real.rpow_neg hP_pos.le] at hbd
        have h1_mul : 1 ≤ |(P : ℝ) * (Real.log 2 / Real.log 3) - (m : ℝ)| * (P : ℝ) ^ (1 + ε / 2) := by
          have hm := mul_le_mul_of_nonneg_right hbd hP_pow_pos.le
          rwa [inv_mul_cancel₀ hP_pow_pos.ne'] at hm
        have h1_log3 : 1 ≤ |((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)| *
            ((1 / Real.log 3) * (P : ℝ) ^ (1 + ε / 2)) := by
          calc 1 = (1 / Real.log 3) * Real.log 3 := by field_simp [hlog3.ne']
            _ ≤ (1 / Real.log 3) * ((|(P : ℝ) * (Real.log 2 / Real.log 3) - (m : ℝ)| *
                  (P : ℝ) ^ (1 + ε / 2)) * Real.log 3) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact le_mul_of_one_le_left hlog3.le h1_mul
            _ = (|(P : ℝ) * (Real.log 2 / Real.log 3) - (m : ℝ)| * Real.log 3) *
                  ((1 / Real.log 3) * (P : ℝ) ^ (1 + ε / 2)) := by ring
            _ = |((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)| *
                  ((1 / Real.log 3) * (P : ℝ) ^ (1 + ε / 2)) := by rw [hdiff_eq]
        have hP1r : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
        have hpow_le : (P : ℝ) ^ (1 + ε / 2) ≤ (P : ℝ) ^ (1 + ε) :=
          Real.rpow_le_rpow_of_exponent_le hP1r (by linarith)
        have hc_le : 1 / Real.log 3 ≤ C := by dsimp [C]; linarith [le_max_right C_fin (1 / Real.log 3)]
        have hC_pos : 0 < C := by
          have : 0 < 1 / Real.log 3 := div_pos one_pos hlog3
          linarith
        have hfac_le : (1 / Real.log 3) * (P : ℝ) ^ (1 + ε / 2) ≤ C * (P : ℝ) ^ (1 + ε) :=
          mul_le_mul hc_le hpow_le (by positivity) hC_pos.le
        exact h1_log3.trans (mul_le_mul_of_nonneg_left hfac_le (abs_nonneg _))
  · intro htt ε hε
    obtain ⟨C, hC, hbd⟩ := htt (ε / 2) (by linarith)
    let K_cut : ℝ := max (C * Real.log 3) 1
    let H₀ : ℝ := max (K_cut ^ (2 / ε)) (max (Real.log 3 / Real.log 2) 1)
    refine eventually_atTop.mpr ⟨H₀, fun H hH q hq1 hqH p => ?_⟩
    have hH1 : 1 ≤ H := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH)
    have hHK : K_cut ^ (2 / ε) ≤ H := le_trans (le_max_left _ _) hH
    have hH_rat : Real.log 3 / Real.log 2 ≤ H :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hH)
    have hK_le_Hε : K_cut ≤ H ^ (ε / 2) := by
      calc K_cut = (K_cut ^ (2 / ε)) ^ (ε / 2) := by
            rw [← Real.rpow_mul (by dsimp [K_cut]; positivity),
              show (2 / ε) * (ε / 2) = 1 by field_simp, Real.rpow_one]
        _ ≤ H ^ (ε / 2) := Real.rpow_le_rpow (by dsimp [K_cut]; positivity) hHK (by positivity)
    rw [hpi]
    rw [show (((0 : Fin 1) : ℕ) + 1) = 1 by rfl, pow_one]
    have hpow_le_inv : H ^ (-(1 / ((1 : ℕ) : ℝ)) - ε) ≤ H⁻¹ := by
      rw [show -(1 / ((1 : ℕ) : ℝ)) - ε = -(1 + ε) by push_cast; ring, Real.rpow_neg (by linarith)]
      apply inv_anti₀ (by linarith)
      calc H = H ^ (1 : ℝ) := (Real.rpow_one H).symm
        _ ≤ H ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
    have hpow_le_one : H ^ (-(1 / ((1 : ℕ) : ℝ)) - ε) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hH1; norm_num; linarith
    by_cases hp0 : p 0 ≤ 0
    · have hge_pos : Real.log 2 / Real.log 3 ≤ |(q : ℝ) * (Real.log 2 / Real.log 3) - (p 0 : ℝ)| := by
        have h1q : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hp_r : (p 0 : ℝ) ≤ 0 := by exact_mod_cast hp0
        have hξ_pos : 0 < Real.log 2 / Real.log 3 := div_pos hlog2 hlog3
        have hval : 0 ≤ (q : ℝ) * (Real.log 2 / Real.log 3) - (p 0 : ℝ) := by nlinarith
        rw [abs_of_nonneg hval]
        nlinarith
      have hinv_le_rat : H⁻¹ ≤ Real.log 2 / Real.log 3 := by
        calc H⁻¹ ≤ (Real.log 3 / Real.log 2)⁻¹ :=
              inv_anti₀ (div_pos hlog3 hlog2) hH_rat
          _ = Real.log 2 / Real.log 3 := by rw [inv_div]
      exact (hpow_le_inv.trans hinv_le_rat).trans hge_pos
    · by_cases hpq : q < p 0
      · have hle1 : (q : ℝ) + 1 ≤ (p 0 : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ p 0)
        have hξ1 : Real.log 2 / Real.log 3 ≤ 1 := (div_le_one hlog3).mpr hlt23.le
        have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 0 ≤ q)
        have hge1 : 1 ≤ |(q : ℝ) * (Real.log 2 / Real.log 3) - (p 0 : ℝ)| := by
          rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
          nlinarith
        exact hpow_le_one.trans hge1
      · have hq_nn : 0 ≤ q := by omega
        have hp_nn : 0 ≤ p 0 := by omega
        have hq_nat1 : 1 ≤ q.toNat := by omega
        have hp_le_q : (p 0).toNat ≤ q.toNat := by omega
        have hlog_bd := hbd q.toNat (p 0).toNat hq_nat1 hp_le_q
        have hq_cast : (q.toNat : ℝ) = (q : ℝ) := by
          have : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq_nn
          exact_mod_cast this
        have hp_cast : ((p 0).toNat : ℝ) = (p 0 : ℝ) := by
          have : ((p 0).toNat : ℤ) = p 0 := Int.toNat_of_nonneg hp_nn
          exact_mod_cast this
        rw [hq_cast, hp_cast] at hlog_bd
        have hdiff_eq : |(q : ℝ) * Real.log 2 - (p 0 : ℝ) * Real.log 3| =
            |(q : ℝ) * (Real.log 2 / Real.log 3) - (p 0 : ℝ)| * Real.log 3 := by
          conv_rhs => rhs; rw [← abs_of_pos hlog3]
          rw [← abs_mul]
          congr 1; field_simp [hlog3.ne']
        rw [hdiff_eq] at hlog_bd
        have hq_pow : (q : ℝ) ^ (1 + ε / 2) ≤ H ^ (1 + ε / 2) :=
          Real.rpow_le_rpow (by positivity) hqH (by linarith)
        have hC_le_K : C * Real.log 3 ≤ K_cut := le_max_left _ _
        have hfac : (C * Real.log 3) * (q : ℝ) ^ (1 + ε / 2) ≤ H ^ (1 + ε) := by
          calc (C * Real.log 3) * (q : ℝ) ^ (1 + ε / 2)
              ≤ K_cut * H ^ (1 + ε / 2) := mul_le_mul hC_le_K hq_pow (by positivity)
                (by dsimp [K_cut]; positivity)
            _ ≤ H ^ (ε / 2) * H ^ (1 + ε / 2) :=
                mul_le_mul_of_nonneg_right hK_le_Hε (by positivity)
            _ = H ^ (ε / 2 + (1 + ε / 2)) := (Real.rpow_add (by linarith) _ _).symm
            _ = H ^ (1 + ε) := by ring_nf
        have h1_le : 1 ≤ |(q : ℝ) * (Real.log 2 / Real.log 3) - (p 0 : ℝ)| * H ^ (1 + ε) := by
          calc 1 ≤ |(q : ℝ) * (Real.log 2 / Real.log 3) - (p 0 : ℝ)| *
                  ((C * Real.log 3) * (q : ℝ) ^ (1 + ε / 2)) := by
                linarith [show |(q : ℝ) * (Real.log 2 / Real.log 3) - (p 0 : ℝ)| * Real.log 3 *
                    (C * (q : ℝ) ^ (1 + ε / 2)) =
                    |(q : ℝ) * (Real.log 2 / Real.log 3) - (p 0 : ℝ)| *
                      ((C * Real.log 3) * (q : ℝ) ^ (1 + ε / 2)) by ring]
            _ ≤ |(q : ℝ) * (Real.log 2 / Real.log 3) - (p 0 : ℝ)| * H ^ (1 + ε) :=
                mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
        have hHpow_pos : 0 < H ^ (1 + ε) := by positivity
        rw [show -(1 / ((1 : ℕ) : ℝ)) - ε = -(1 + ε) by push_cast; ring, Real.rpow_neg (by linarith),
          inv_le_iff_one_le_mul₀ hHpow_pos]
        exact h1_le

end CollatzAnalytic.OpenAICurvePeriodSimultaneousBase

-- APAF Bioinformatics | OpenAICurvePeriodSimultaneousBase.lean | Approved | 2026-12-16
